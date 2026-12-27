import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofG25663x419
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F662_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def j6:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def j7:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def j8:=m 4 (a (s v3 v4) v7)
def j9:=a (a (a (a (a (a (a (m 30000003000 (s v0 v1)) (m 30000003000 v1)) (m 3170897401 v2)) (m 16907702575 v3)) (m 30000008000 (s v4 v5))) (m (-13092305425) v6)) (m (-2250475156) (s v7 v5))) (m 5688234143 v8)
def ja:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)
def jb:=m 2 (k 256)
def jc:=a (a j6 (k 21)) (m 15 v15)
def jd:=m 3 (k 256)
def je:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def jf:=a (a j6 (k 31)) (m 15 v15)
def jg:=m 4 (a (s v4 v7) v5)
def jh:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def ji:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def jj:=s (a (m 3 v6) v2) (m 2 v0)
def jk:=s v10 (m 2 v5)
def jl:=m 6 (k 256)
def jm:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def jn:=m 4 (a (s v0 v1) v2)
def jo:=s (m 8 v3) (m 4 v7)
def jp:=s (s (s (a ja (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def jq:=m 2 (k 85)
def jr:=s v4 v6
def js:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def jt:=m (-6) (k 256)
def ju:=m (-4) (k 256)
def jv:=m (-2) (k 256)
def jw:=m 4 v11
def jx:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def jy:=n (k 256)
def jz:=a v4 v0
def jA:=m 2 v11
def jB:=m 2 (a (k 85) z1)
def fO:=L (k 2) v0
def cO:=L v0 z0
def hp:=L jb v0
def i3:=E v0 (k 256)
def eD:=L (k 256) v0
def eE:=L (m 4 v0) v1
def iD:=L v1 (k 256)
def iM:=L v1 jb
def iT:=L v1 jd
def iX:=L (k 2) v1
def gA:=L (s v1 (m 2 v0)) (m 4 z0)
def b3:=L z0 v0
def gU:=L v1 (k 355)
def h5:=L (m 4 (a (k 88) z1)) (s v1 (m 2 v0))
def hb:=L (a (s v0 (m 2 v1)) z1) v2
def hi:=L v2 (s v0 (m 2 v1))
def hj:=L jb jn
def hk:=L jn (k 256)
def fZ:=E jn jb
def g0:=L jd jn
def ct:=L v0 z1
def hr:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def hu:=L v1 z0
def hw:=L (a z0 z1) v2
def hz:=L (k 256) v1
def hE:=E v2 (s (a (m 2 v1) v0) v3)
def hH:=L z0 (s (a (s (m 2 v3) v2) v4) v0)
def hN:=L (m 2 (a (k 84) z1)) (s v3 v4)
def hT:=L v3 (k 170)
def hY:=L (a (a v1 v2) v0) z1
def i4:=L z0 (a (a v3 v4) v2)
def i7:=L (m 4 (a (s v3 v5) v4)) jy
def ig:=L (s v5 v1) (m 2 (k 31))
def cW:=L (a v1 v0) z1
def b:=L z0 v2
def eC:=L (k 256) v3
def ij:=L (a v1 v0) v4
def ik:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def il:=L v5 (k 170)
def z:=L z0 v1
def cI:=L (a v2 v1) z1
def im:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def io:=L (s v4 v0) jq
def ip:=L (k 3) v5
def cn:=L z0 v3
def gr:=L (k 256) v4
def iq:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def ir:=L (s v5 v0) (m 2 (k 84))
def it:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def iu:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def iv:=E v4 z1
def iw:=E v5 z1
def ix:=L (s v1 v2) v1
def iy:=L jz v5
def iz:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def iA:=L jB (s v6 v5)
def iB:=L (m 2 (a z1 z1)) (s v1 v2)
def iC:=L v6 (k 172)
def eF:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def eG:=L (s (m 2 v5) (m 2 v2)) v6
def eH:=L v5 (a v7 v2)
def iE:=E jg (k 256)
def eI:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def iF:=E jg jb
def iG:=L jd jg
def iH:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def iI:=E v3 (s v5 v4)
def iJ:=L (s (m 4 v6) (m 2 (a v5 v1))) v7
def iK:=L v7 (s (m 4 v6) (k 256))
def iL:=L v3 (k 41)
def eJ:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def dM:=L (k 256) v6
def gs:=L (a v7 z1) v5
def eK:=E v5 (s (a (m 2 v6) v2) v7)
def iN:=E jg (m 0 (k 256))
def iO:=E jg (m 1 (k 256))
def iP:=E jg (m 5 (k 256))
def iQ:=L v4 (k 165)
def iR:=L (a v1 v0) v2
def iS:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def iU:=E v6 (s (a (m 2 v4) v5) v3)
def gu:=E v4 (k 256)
def iV:=E (m 4 (a (s v7 v3) v6)) jl
def iW:=L v7 (k 212)
def gv:=L (a (a (s (s (s (m 8 v0) (m 4 v1)) (k 34)) (m 31 v2)) v3) v4) v5
def gw:=E v1 (s (a (m 2 v6) v3) v7)
def gx:=L (m 5 v1) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v2)) (k 2))
def eL:=E v6 (k 256)
def gy:=E (m 4 (a (s v0 v7) v1)) jl
def gz:=L (s v7 v4) jq
def iY:=L v5 (k 283)
def iZ:=L (a (k 212) z1) v0
def eM:=L v2 z0
def j0:=L (a (k 170) z1) v7
def j1:=L v5 (k 286)
def j:=L z0 v4
def j2:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def j3:=L (k 256) v7
def j4:=E v6 (s (a (m 2 v7) v3) v8)
def j5:=E (m 4 (a (s v5 v8) v6)) jd
def gB:=L (s v8 v0) (m 2 (k 114))
def gC:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def gD:=L (a v3 v0) v7
def gE:=E v5 (s (a (m 2 v6) v1) v8)
def gF:=E (m 4 (a (s v4 v8) v5)) jd
def gG:=L v8 (k 230)
def gH:=L (m 2 (a (k 114) z1)) (s v8 v7)
def gI:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def gJ:=E v6 (s (a (m 2 v4) v2) v8)
def gK:=E (m 4 (a (s v5 v8) v6)) (m 5 (k 256))
def gL:=L (s v8 v0) (m 2 (k 89))
def gM:=L v7 z0
def gN:=L v1 (a z1 (s v1 v2))
def gO:=L (a v3 v0) v4
def gP:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def gQ:=E v7 (s (a (m 2 v6) v1) v5)
def gR:=E (m 4 (a (s v8 v5) v7)) jl
def gS:=L jB (s v5 v4)
def fP:=L v8 (k 213)
def gT:=L (s v1 v2) (m 2 z1)
def gV:=E v3 (s (a (m 2 v4) v5) v6)
def gW:=E (m 4 (a (s v7 v6) v3)) jl
def gX:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def gY:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def gZ:=L (s v6 v0) jq
def h0:=L v8 (k 798)
def h1:=E v2 (s (a (m 2 v3) v4) v5)
def h2:=E v3 (k 256)
def h3:=E (m 4 (a (s v6 v5) v2)) jl
def h4:=L (s (a (a (s (m 5 (a (a (s (m 8 v6) (m 4 v2)) v4) v0)) (m 4 v7)) (m 10 v1)) (m 48 v8)) (k 28)) v9
def h6:=L (s v5 v0) jq
def h7:=L v7 (k 352)
def h8:=L v9 (k 286)
def h9:=L (a z0 z1) v8
def ha:=L (a (k 212) z1) v6
def fQ:=L (a v2 v0) v3
def fR:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def fS:=E v7 (s (a (m 2 v5) v6) v4)
def fT:=E v5 (k 256)
def fU:=E (m 4 (a (s v8 v4) v7)) jl
def fV:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def hc:=L (s v4 v3) jq
def hd:=L v10 (k 283)
def bO:=L (a (k 170) z1) v4
def he:=L (s v9 (m 2 v1)) (m 4 (k 88))
def hf:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def hg:=L v10 (k 304)
def hh:=L v9 (k 340)
def h:=T (a (a (a (a (a (a j9 (m 1286050621 v9)) (m 1894456756 v10)) (m 3974721965 v11)) (m 2113182254 v12)) (m 2960351439 v13)) (m 573472789 v14)) z0
def c:=L z0 v8
def cF:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def t:=L z0 v11
def w:=L z0 v9
def b7:=L z0 v10
def cP:=L (m 2 v5) jz
def fW:=L (a v6 v5) jz
def bL:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def cG:=L z0 (a (a v3 v7) v0)
def f:=L z0 v12
def b4:=L z0 v13
def bM:=L z0 v14
def b1:=L (k 256) v11
def b5:=L jt v14
def l:=L jy v12
def r:=L (a v0 v2) z1
def bd:=L v5 z1
def e:=L (m 2 v5) v10
def du:=L v5 (a v3 v0)
def b8:=L (a (a v6 v0) v2) z1
def fX:=L j8 jy
def W:=L jy v13
def b2:=L ju v14
def o:=L jv v13
def d:=L z0 v6
def b0:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def i:=L v10 z0
def fY:=L (m 2 (a (k 31) z1)) jr
def em:=L (k 2) v10
def bn:=L v5 z0
def hl:=L j8 jv
def hm:=L (a jt (m 0 j8)) v14
def ci:=L (a v2 (m 3 v5)) v15
def M:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def x:=E j8 (k 256)
def cj:=L (s (a (a (s (m 5 (a (a jo v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def hn:=L jk (m 4 (k 130))
def dv:=L (a (a (s (s jo (k 34)) (m 31 v0)) v15) v6) v9
def ho:=L (m 4 (a (k 130) z1)) jk
def bA:=L (s (a (s (m 5 (a (a jo v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def ba:=L v15 (a (a (m 2 v4) v0) z1)
def dw:=L v3 (s v15 (m 2 v7))
def cQ:=L (a v4 (m 2 v7)) (m 2 v15)
def dx:=L (s j7 (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bP:=L v15 z1
def g1:=L z0 (a jc jx)
def g2:=L z0 (a jc (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def cR:=L z0 (a jc jm)
def g3:=L z0 (a (m 6 jc) jh)
def g4:=L z0 (a (m 12 jc) ji)
def d4:=L v6 v4
def d5:=L (s j7 (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def g5:=L v7 jz
def dy:=L (s j7 (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def bQ:=L (s j7 (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def g6:=L z0 (a jf jx)
def g7:=L z0 (a jf js)
def hq:=L z0 (a jc js)
def g8:=L z0 (a jf jm)
def g9:=L z0 (a (m 6 jf) jh)
def ga:=L z0 (a (m 12 jf) ji)
def bR:=L (s j7 (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def ck:=E j8 jb
def cl:=L jd j8
def hs:=L z1 v5
def ht:=L (k 3) v15
def g:=T (a (a (a (a (a (a (a (a j9 (m 30000005000 v6)) (m 1286050621 v9)) (m 1894456756 v10)) (m (-25935869165) v11)) (m 3974721965 v12)) (m 2113182254 v13)) (m 2960351439 v14)) (m 573472789 v15)) z0
def y:=L jv v14
def bH:=L (s v11 (k 256)) v8
def q:=L (a v0 v2) v6
def d6:=L (s jA v0) v4
def gb:=L (a jt (m 0 j8)) v15
def N:=L jt v15
def d7:=L jb v11
def dz:=E v8 v11
def dA:=E v11 jd
def dB:=L jA (m 3 v8)
def en:=L (m 4 (k 256)) v11
def dC:=L (m 4 (k 256)) v8
def dD:=L v11 v4
def hv:=L jb j8
def bo:=E v3 (s v4 v7)
def U:=E v11 (k 256)
def cm:=L jb v13
def cH:=L (k 256) v14
def cu:=L jd v15
def dE:=L (m 2 (a (k 63) z1)) jr
def hx:=L v3 (k 42)
def eo:=L (a (k 42) z1) v3
def gc:=L (m 4 (a z0 z1)) jk
def hy:=L (m 4 (k 256)) v13
def hA:=L jd v14
def gd:=L (m 15 (k 256)) v15
def ep:=E j8 jd
def d8:=L (m 0 (k 256)) v15
def hB:=L (a (k 230) z1) v4
def hC:=L jr (m 2 (k 115))
def hD:=L (m 2 (a (k 115) z1)) jr
def cS:=E j8 (m 5 (k 256))
def cv:=L jv v15
def gf:=L (m 2 (a (k 89) z1)) jr
def bl:=L z0 v16
def bb:=L (a v2 (m 3 v5)) v16
def hF:=L j8 z0
def d9:=L (a jA v16) (a v7 v4)
def bx:=L (a (a (s (s jo (k 34)) (m 31 v0)) v16) v6) v9
def er:=L v7 v4
def hG:=L (m 5 (k 256)) j8
def da:=L (m 7 (k 256)) j8
def es:=L jy v14
def db:=L (s jw (m 2 jz)) v16
def hI:=L v16 (k 256)
def hJ:=L v16 jb
def gg:=L v16 (s jw (k 256))
def gh:=L (a (k 41) z1) v3
def gi:=L jr (m 2 (k 63))
def hK:=L (a (s ja (m 18 v10)) (m 10 v5)) v9
def hL:=L jk (m 4 z0)
def hM:=L (s v16 (k 256)) v13
def dF:=L (s v16 jb) v14
def dG:=L (a ju (m 2 v16)) v15
def et:=L jw v13
def gj:=L jw v16
def hO:=L (a v4 z1) v7
def V:=E v7 (s (a jA v16) v4)
def eu:=L (k 3) v16
def hP:=E j8 (m 4 (k 256))
def hQ:=L (a (k 165) z1) v3
def dH:=L (a z0 z1) v0
def hR:=L v16 z1
def hS:=L (k 2) v16
def dI:=L v6 z1
def hU:=L je jj
def br:=G (m 2 (s (m 3 v4) jA)) (a (m 3 (s v16 v0)) v6)
def bj:=E j8 jl
def bI:=L (s (a (a (s ja (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def cT:=L jr jq
def hV:=L jk (m 4 (k 87))
def hW:=L (a (k 212) z1) v3
def gk:=L (m 4 (a (k 87) z1)) jk
def hX:=L (a (k 286) z1) v9
def gl:=L (a (k 352) z1) v10
def hZ:=L (a (k 283) z1) v9
def gm:=L v9 (k 304)
def i0:=L v10 (k 340)
def dc:=L (a (k 213) z1) v3
def ev:=L (m 5 v7) (a (a (s (a jw (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cU:=L jB jr
def dJ:=L v3 (k 213)
def i1:=L (a (k 304) z1) v9
def i2:=L (a (k 172) z1) v4
def dK:=L jj je
def i5:=L (a (k 798) z1) v9
def dd:=L (s jp (m 20 je)) (m 2 v9)
def i6:=L v9 (k 825)
def gn:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def go:=L (a (k 825) z1) v9
def ew:=L (k 2) jj
def ey:=L (s jp (m 20 jj)) (m 2 v9)
def ez:=L je z0
def eA:=L (s (s (a ja (m 35 v6)) (k 25)) (m 21 v0)) v9
def cV:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def dL:=L (m 8 (k 256)) j8
def i8:=E v11 jb
def eB:=L ju v15
def de:=L (m 4 (s (s (a v16 jA) v7) v4)) v17
def i9:=L v17 (k 256)
def ia:=L v17 jb
def ib:=L v17 jd
def ic:=L (s jw (m 2 jz)) v17
def ie:=L v17 (s jw (k 256))
def ih:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def gp:=L (s v17 (k 256)) v13
def gq:=L (s v17 jb) v14
def ii:=L (a ju (m 2 v17)) v15
def A:Int:=22752936572
def B:Int:=11841405756
def D:Int:=15898887860
def I:Int:=2293891156
def J:Int:=8452729016
def b6:Int:=47921238664
def b9:Int:=55499065688
def bc:Int:=2572101242
def be:Int:=25358187048
def bf:Int:=35524217268
def bg:Int:=47696663580
def bh:Int:=6881673468
def bi:Int:=76632710924
def bk:Int:=792790659672
def bm:Int:=68258809716
def bp:=-42628714995
def bq:Int:=5144202484
def bs:Int:=15432607452
def bt:Int:=1894456756
def bu:Int:=22733481072
def bv:Int:=7716303726
def bw:Int:=77163037260
def bz:Int:=554990656880
def bB:Int:=25721012420
def bC:Int:=12679093524
def bD:Int:=1286050621
def bE:Int:=17762108634
def bF:Int:=23848331790
def bG:Int:=3440836734
def bJ:Int:=141823988348
def bK:Int:=19158177731
def bN:Int:=110998131376
def bS:Int:=113667405360
def bT:Int:=177621086340
def bU:Int:=2113182254
def bV:Int:=238483317900
def bW:Int:=287527431984
def bX:Int:=2960351439
def bY:Int:=34129404858
def bZ:Int:=34408367340
def ca:Int:=3974721965
def cb:Int:=409627105052
def cc:Int:=436090175484
def cd:Int:=4494778938644
def ce:Int:=5688234143
def cf:Int:=573472789
def cg:Int:=578371799016
def ch:Int:=673890658276
def co:Int:=11366740536
def cp:Int:=113764682860
def cq:Int:=126790935240
def cr:Int:=143763715992
def cs:Int:=83248598532
def cw:Int:=102406776263
def cx:Int:=11469455780
def cy:Int:=3249745728
def cz:Int:=332994394128
def cA:Int:=341294048580
def cB:Int:=38316355462
def cC:Int:=42263645080
def cD:Int:=59207028780
def cE:Int:=79494439300
def cJ:=-12406752263
def cK:=-24813504526
def cL:Int:=202892394900
def cM:Int:=264263553224
def cN:Int:=307220328789
def cX:Int:=101446215450
def cY:Int:=12722029508
def cZ:Int:=142779791211
def d0:Int:=166497197064
def d1:Int:=25190686084
def d2:Int:=47593263737
def d3:Int:=7577827024
def df:=-213143574975
def dg:Int:=1228881315156
def dh:Int:=153795748184
def di:Int:=20974587906
def dj:Int:=230958785444
def dk:Int:=239606193320
def dl:Int:=277495328440
def dm:Int:=3858151863
def dn:Int:=38581518630
def dp:Int:=462099074320
def dq:Int:=564983124000
def dr:Int:=709119941740
def ds:Int:=8114081696
def dt:Int:=901610480412
def dN:Int:=101446197450
def dO:Int:=1083248576
def dP:Int:=11376468286
def dQ:Int:=114287032694
def dR:Int:=12406752263
def dS:Int:=1242904528992
def dT:Int:=12683589604
def dU:Int:=127886144985
def dV:Int:=130101903228
def dW:Int:=138363140732
def dX:Int:=145103212124
def dY:Int:=153446925280
def dZ:Int:=224205693442
def e0:Int:=2250475156
def e1:Int:=225259599082
def e2:Int:=230693622276
def e3:Int:=255295030844
def e4:Int:=25935869165
def e5:Int:=269275140906
def e6:Int:=27749532844
def e7:Int:=308924404188
def e8:Int:=344581612508
def e9:Int:=51442024840
def ea:Int:=571119164844
def eb:Int:=59556106536
def ec:Int:=624106814332
def ed:Int:=654035787796
def ee:Int:=65693326340
def ef:Int:=668818418
def eg:Int:=708988402392
def eh:Int:=71881857996
def ei:Int:=7445263278
def ej:Int:=74657235419
def ek:Int:=76632806924
def el:Int:=89334159804
def eN:=-118401351509
def eO:=-409627105052
def eP:=-46684755895
def eQ:=-468915864945
def eR:=-68349727415
def eS:=-74440513578
def eT:Int:=0x944265324f6
def eU:Int:=0xa5febbb5d82
def eV:Int:=106222173413
def eW:Int:=1109981313760
def eX:Int:=119105246300
def eY:Int:=1191122130720
def eZ:Int:=1192416589500
def f0:Int:=130255463316
def f1:Int:=1313262760588
def f2:Int:=134637570453
def f3:Int:=145363391828
def f4:Int:=1482900834568
def f5:Int:=159558686872
def f6:Int:=1614590192764
def f7:Int:=163367257076
def f8:Int:=169054580320
def f9:Int:=1706470242900
def fa:Int:=172041836700
def fb:Int:=174887766460
def fc:Int:=192790599672
def fd:Int:=216593610474
def fe:Int:=2166624093125
def ff:Int:=229297065020
def fg:Int:=2310495371600
def fh:Int:=236828115120
def fi:Int:=250282302292
def fj:Int:=297780532680
def fk:Int:=300536826804
def fl:Int:=3060270366245
def fm:Int:=3075914963680
def fo:Int:=311230429980
def fp:Int:=312053407166
def fq:Int:=317977757200
def fr:Int:=3221408252820
def fs:Int:=333274058302
def ft:Int:=355190662172
def fu:Int:=3594092899800
def fv:Int:=4162429926600
def fw:Int:=444840966500
def fx:Int:=4466707990200
def fy:Int:=455058731440
def fz:Int:=466704300780
def fA:Int:=479387890384
def fB:Int:=4851600705740
def fC:Int:=527133625304
def fD:Int:=610489722568
def fE:Int:=612519499952
def fF:Int:=633954676200
def fG:Int:=641952163549
def fH:Int:=655117171896
def fI:Int:=656992470744
def fJ:Int:=7395553509265
def fK:Int:=768978740920
def fL:Int:=801112367615
def fM:Int:=888105431700
def fN:Int:=958424773280
@[reducible] def c0:List FQ.C:=[p [fO,cO] [1,1],p [cO,fO] [1,1],p [hp,i3] [1,1]]
@[reducible] def c1:List FQ.C:=[p [eD,eE,iD] [4,1,1],p [eD,eE,iM] [4,1,1],p [eD,eE,iT] [4,1,1],p [cO,iX,gA] [2,1,1],p [b3,gU,h5] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [hb,hi] [1,1],p [hj,hk] [1,1],p [fZ,g0] [1,1],p [g0,fZ] [1,1],p [ct,hr,hu,hw] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [b3,hz,hE,hH,hN,hT] [2,2,-1,1,1,4]]
@[reducible] def c4:List FQ.C:=[p [b3,hY,i4,i7,ig] [4,4,4,1,4],p [b3,cW,b,eC,ij,ik,il] [3,2,3,4,1,1,6],p [ct,z,cI,eC,im,io,ip] [5,3,3,4,1,6,3],p [ct,z,cI,cn,gr,iq,ir] [5,3,3,3,4,1,6],p [ct,z,it,iu,iv,iw] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [b3,ix,eC,iy,iz,iA,iB,iC] [3,3,4,3,1,2,3,8]]
@[reducible] def c6:List FQ.C:=[p [b3,z,cI,cn,eF,eG,eH,iE,eI] [1,51,43,2,2,1,4,-1,1],p [b3,z,cI,cn,eF,eG,eH,iF,eI] [1,51,43,2,2,1,4,-1,1],p [b3,z,cI,cn,eF,eG,eH,iG,eI] [1,51,43,2,2,1,4,1,1],p [b3,cW,b,iH,iI,iJ,iK,iL] [16,8,2,2,-2,1,1,6],p [b3,cW,b,cn,eJ,dM,gs,eK,iN] [14,6,1,2,2,2,5,-1,1],p [b3,cW,b,cn,eJ,dM,gs,eK,iO] [14,6,1,2,2,2,5,-1,1],p [b3,cW,b,cn,eJ,dM,eK,iP,iQ] [56,24,4,8,8,8,-4,-1,20],p [b3,cW,iR,iS,iU,gu,iV,iW] [12,8,4,4,12,8,-3,12],p [gv,gw,gx,eL,gy,gz,iY,iZ,eM] [3,3,1,10,1,5,3,28,98],p [gv,gw,gx,eL,gy,gz,j0,j1,eM] [5,5,11,54,-10,27,28,5,210]]
@[reducible] def c7:List FQ.C:=[p [ct,z,cI,cn,j,j2,j3,j4,j5,gB] [10,14,6,6,2,2,12,-6,1,10],p [b3,z,b,gC,dM,gD,gE,gF,gG,gH] [14,6,2,2,12,6,-6,1,16,6],p [ct,z,b,cn,gr,gI,gJ,gK,gL,gM] [8,8,4,4,12,2,-6,1,10,8],p [b3,gN,gO,gP,gQ,eL,gR,gS,fP,gT] [3,1,3,1,4,4,-1,2,4,1],p [ct,z,cI,gV,gu,gW,gX,gY,gZ,h0] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c8:List FQ.C:=[p [ct,z,h1,h2,h3,h4,h6,h7,h8,h9,ha] [20,40,20,40,15,4,40,16,4,192,220]]
@[reducible] def c9:List FQ.C:=[p [b3,z,fQ,fR,fS,fT,fU,fV,hc,hd,bO,he] [21,6,21,55,180,140,-30,3,49,3,19,12],p [b3,z,fQ,fR,fS,hf,fT,fU,fV,hg,hh,fP] [292,80,292,92,316,80,584,-139,8,8,32,236]]
@[reducible] def c10:List FQ.C:=[p [h,c,b,j,cF,t,w,b7,cP,fW,bL,cG,f,b4,bM] [18,102388214574,386228424094,197237134105,57474533193,71544995370,23148911178,34100221608,49626979052,71085362212,164576135438,74440513578,38037280572,53286325902,10322510202],p [h,c,b,j,cF,w,b7,cP,fW,bL,cG,f,b4,b1,b5] [18,102388214574,386228424094,197237134105,57474533193,23148911178,34100221608,49626979052,71085362212,164576135438,74440513578,38037280572,53286325902,71544995370,10322510202],p [h,c,l,b,r,t,w,bd,e,du,b8,cG,fX,W,b2] [1,ce,bU,20078604976,3815402150,ca,bD,4802441601,bt,bK,13092305425,e6,7500002000,bX,cf],p [h,c,l,o,d,b3,b,z,b0,w,e,cG,b1,b5,i,fY] [3,17064702429,6339546762,8881054317,50723107725,20118723544,86145403127,bK,bK,dm,41624299266,dR,11924165895,1720418367,35940928998,90000024000],p [h,c,l,o,d,b3,b,z,b0,w,cG,b1,b5,em,bn,fY] [3,17064702429,6339546762,8881054317,50723107725,20118723544,86145403127,bK,bK,dm,dR,11924165895,1720418367,5683370268,cs,90000024000],p [h,c,l,o,b,r,t,w,bd,e,du,b8,cG,hl,hm] [1,ce,bU,bX,20078604976,3815402150,ca,bD,4802441601,bt,bK,13092305425,e6,7500002000,cf]]
@[reducible] def c11:List FQ.C:=[p [h,c,l,o,d,b,r,j,t,ci,bL,M,x,cj,b2,hn] [4,A,J,B,362832168234,835728485784,18363128732,3918564146,D,bB,4195517550,385284859964,eR,bq,I,12998982912],p [h,c,l,o,d,b,r,j,t,dv,ci,bL,M,x,b2,ho] [4,A,J,B,131343056454,552797349164,177833405736,50216386502,D,bq,bq,40204934938,dW,-27196107543,I,d3],p [h,c,l,o,d,b,r,j,dv,ci,bL,M,x,cj,b1,b5] [4,A,J,B,fd,fI,eX,33166275698,cy,cY,26943737646,ff,-42351761591,bt,D,I],p [h,c,l,o,d,b,r,j,t,ci,bL,M,x,bA,cj,b2] [4,A,J,B,e1,eg,dX,ef,D,bB,ei,e3,eP,dO,bt,I],p [h,c,l,o,d,b,r,j,ci,bL,M,x,bA,cj,b1,b5] [4,A,J,B,e1,eg,dX,ef,bB,ei,e3,eP,dO,bt,D,I],p [h,c,l,o,b,r,j,t,ba,e,b8,x,bA,i,dw,b2] [6,bY,bC,bE,e7,dZ,el,bF,e2,cs,ee,eN,bc,eh,e5,bG],p [h,c,l,o,b,r,j,ba,e,b8,x,bA,i,dw,b1,b5] [6,bY,bC,bE,e7,dZ,el,e2,cs,ee,eN,bc,eh,e5,bF,bG],p [h,c,l,o,d,b,j,t,e,M,x,i,cQ,dx,b2,bP] [4,A,J,B,75347094026,190953183796,233710570428,D,b9,114855809516,bp,b6,58051487964,bc,I,bJ],p [h,c,l,o,d,b,r,j,t,ba,e,M,x,i,b2,g1] [4,A,J,B,307194625844,dq,bJ,ds,D,bB,b9,dj,bp,b6,I,bc],p [h,c,l,o,d,b,j,t,ba,e,b8,M,x,i,b2,g2] [4,A,J,B,140366465152,dY,bN,D,bw,b9,90381963508,d1,bp,b6,I,bc],p [h,c,l,o,d,b,r,j,t,e,M,x,i,cQ,b2,cR] [4,A,J,B,230031588584,dp,bJ,di,D,b9,dh,bp,b6,dn,I,bc],p [h,c,l,o,d,b,r,j,t,ba,e,M,x,i,b2,g3] [12,bm,be,bf,484326666392,1231971148440,425471965044,178668319608,bg,e9,d0,384224207292,-127886144985,cr,bh,bD],p [h,c,l,o,d,b,r,j,t,ba,e,M,x,i,b2,g4] [24,136517619432,50716374096,71048434536,0xf97c9ae440,2669710396240,850943930088,357336639216,95393327160,e9,cz,871332464264,-255772289970,bW,13763346936,bD],p [h,c,l,o,d,b,j,ba,e,b8,M,x,i,dx,b1,b5] [4,A,J,B,fs,dq,ds,bB,b9,bJ,dj,bp,b6,bc,D,I],p [h,c,l,o,b,j,t,d4,e,b8,M,x,i,d5,b2,bP] [4,A,J,B,76283888020,264225102738,D,1099103158,b9,13218926248,d1,bp,b6,bc,I,bw],p [h,c,l,o,d,b,j,t,ba,e,b8,M,x,i,b2,g1] [4,A,J,B,449018614192,dq,ds,D,bB,b9,bJ,dj,bp,b6,I,bc]]
@[reducible] def c12:List FQ.C:=[p [h,c,l,o,d,b,r,j,t,ba,e,g5,x,i,b2,g2] [4,A,J,B,24793815560,103065553112,90381963508,bN,D,bw,b9,d1,bp,b6,I,bc],p [h,c,l,o,d,b,r,j,t,e,g5,x,i,d5,b2,cR] [4,A,J,B,18363562455,128786565532,116102975928,85277118956,D,b9,128074735764,bp,b6,bD,I,bD],p [h,c,l,o,b,r,j,ba,e,b8,M,x,i,d5,b1,b5] [4,A,J,B,dY,76063934102,bN,bw,b9,14318029406,d1,bp,b6,bc,D,I],p [h,c,l,o,d,b,r,j,t,e,M,x,i,cQ,dy,b2] [4,A,J,B,dQ,dp,bJ,di,D,b9,dh,bp,b6,dn,bc,I],p [h,c,l,o,d,b,r,j,e,M,x,i,cQ,dy,b1,b5] [4,A,J,B,dQ,dp,bJ,di,b9,dh,bp,b6,dn,bc,D,I],p [h,c,l,o,d,b,j,t,e,M,x,i,bQ,b2,g6,bP] [40,227529365720,84527290160,118414057560,677322379925,0xf1dae46124,2917620583920,158988878600,bz,568043215520,-426287149950,479212386640,14512871991,22938911560,11208140429,1273111163570],p [h,c,l,o,d,b,j,t,e,b8,M,x,i,bQ,b2,cR] [44,fi,92980019176,f0,3588851604062,fB,fH,fb,fD,f4,f6,eQ,fC,bv,25232802716,20576809936],p [h,c,l,o,d,b,j,t,ba,e,b8,M,x,i,b2,g3] [12,bm,be,bf,909798631436,1231971148440,178668319608,bg,e9,d0,425471965044,384224207292,-127886144985,cr,bh,bD],p [h,c,l,o,d,b,j,t,ba,e,b8,M,x,i,b2,g4] [24,136517619432,50716374096,71048434536,1922481312552,2669710396240,357336639216,95393327160,e9,cz,850943930088,871332464264,-255772289970,bW,13763346936,bD],p [h,c,l,o,d,b,j,t,e,M,x,i,bQ,b2,g7,bP] [40,227529365720,84527290160,118414057560,4833954185,366271092760,3141783392500,158988878600,bz,119717598360,-426287149950,479212386640,14512871991,22938911560,11208140429,1273111163570],p [h,c,l,o,d,b,r,j,t,ba,e,M,x,i,b2,hq] [4,A,J,B,152868551324,410657049480,bJ,eb,D,bB,b9,128074735764,bp,b6,I,bc],p [h,c,l,o,d,b,r,j,t,e,M,x,i,bQ,b2,cR] [44,fi,92980019176,f0,2105950769494,fB,f4,fH,fb,fD,f6,eQ,fC,bv,25232802716,20576809936],p [h,c,l,o,d,b,r,j,t,e,M,x,i,bQ,b2,g8] [44,fi,92980019176,f0,2105950769494,fB,f4,fH,fb,fD,f6,eQ,fC,bv,25232802716,20576809936],p [h,c,l,o,b,j,t,d4,e,M,x,i,bQ,b2,g9,bP] [500,2844117071500,0xf601bd21d8,1480175719500,3681737425180,39080533673910,1987360982500,79677328050,6937383211000,0xf40a45bb64,-5328589374375,5990154833000,187014970102,286736394500,22416280858,0xe6c317278f0],p [h,c,l,o,d,b,j,t,e,M,x,i,bQ,b2,ga,bP] [520,2957881754360,0xffd8d92d70,1539382748280,230963510840,4761524205880,40619021293920,2066855421800,7214878539440,1556328778680,-5541732949350,6229761026320,199875476312,298205850280,11208140429,0xef35ad49188],p [h,c,l,o,b,r,j,ba,e,b8,x,bA,i,bQ,b1,b5] [300,f9,fF,fM,eU,fJ,fx,eT,fv,fl,-3002920215635,38846681798,fu,f2,eZ,fa]]
@[reducible] def c13:List FQ.C:=[p [h,c,l,o,d,b,j,t,e,M,x,i,bR,b2,g6,bP] [20,cp,cC,cD,133062170090,374251039340,1652315251840,cE,dl,187269127820,df,dk,9675247994,cx,3185258216,dr],p [h,c,l,o,d,b,j,t,e,b8,M,x,i,bR,b2,cR] [20,cp,cC,cD,1685661050825,fg,fj,cE,dl,dr,fK,df,dk,dm,cx,9002354347],p [h,c,l,o,b,j,t,d4,e,M,x,i,bR,b2,g7,bP] [20,cp,cC,cD,183135546380,1657967093290,cE,58053322870,dl,59858799180,df,dk,9675247994,cx,3185258216,dr],p [h,c,l,o,d,b,r,j,t,e,M,x,i,bR,b2,cR] [20,cp,cC,cD,976541109085,fg,dr,fj,cE,dl,fK,df,dk,dm,cx,9002354347],p [h,c,l,o,d,b,r,j,t,e,M,x,i,bR,b2,g8] [20,cp,cC,cD,976541109085,fg,dr,fj,cE,dl,fK,df,dk,dm,cx,9002354347],p [h,c,l,o,b,j,t,d4,e,M,x,i,bR,b2,g9,bP] [380,2161528974340,803009256520,1124933546820,3097344395300,31421743317110,1510394346700,1182644589930,5272411240360,946201691460,-4049727924525,4552517673080,187014970102,217919659820,9555774648,0xc40fe009c04],p [h,c,l,o,b,j,t,d4,e,M,x,i,bR,b2,ga,bP] [100,568823414300,211318225400,296035143900,915677731900,8297798611990,397472196500,282303468810,1387476642200,299293995900,-0xf821bc40bb,1198030966600,49968869078,57347278900,1194471831,3545599708700],p [h,c,l,o,b,r,j,ba,e,b8,x,bA,i,bR,b1,b5] [80,fy,f8,fh,fr,fe,eY,fm,eW,fL,-830698184270,4375223126,fN,44879190151,fq,45877823120],p [h,c,l,o,d,b,r,j,t,dv,ci,bL,M,ck,cj,b5] [4,A,J,B,fd,fI,eX,33166275698,D,cy,cY,26943737646,ff,-42351761591,bt,I],p [h,c,l,o,d,b,r,j,t,ci,bL,M,ck,bA,cj,b5] [4,A,J,B,e1,eg,dX,ef,D,bB,ei,e3,eP,dO,bt,I],p [h,c,l,o,b,r,j,t,ba,e,b8,ck,bA,i,dw,b5] [6,bY,bC,bE,e7,dZ,el,bF,e2,cs,ee,eN,bc,eh,e5,bG],p [h,c,l,o,d,b,j,t,ba,e,b8,M,ck,i,dx,b5] [4,A,J,B,fs,dq,ds,D,bB,b9,bJ,dj,bp,b6,bc,I],p [h,c,l,o,b,r,j,t,ba,e,b8,M,ck,i,d5,b5] [4,A,J,B,dY,76063934102,bN,D,bw,b9,14318029406,d1,bp,b6,bc,I],p [h,c,l,o,d,b,r,j,t,e,M,ck,i,cQ,dy,b5] [4,A,J,B,dQ,dp,bJ,di,D,b9,dh,bp,b6,dn,bc,I],p [h,c,l,o,b,r,j,t,ba,e,b8,ck,bA,i,bQ,b5] [300,f9,fF,fM,eU,fJ,fx,eZ,eT,fv,fl,-3002920215635,38846681798,fu,f2,fa],p [h,c,l,o,b,r,j,t,ba,e,b8,ck,bA,i,bR,b5] [80,fy,f8,fh,fr,fe,eY,fq,fm,eW,fL,-830698184270,4375223126,fN,44879190151,45877823120]]
@[reducible] def c14:List FQ.C:=[p [h,c,l,o,d,b,r,j,t,dv,ci,bL,M,cl,cj,b5] [4,A,J,B,fd,fI,eX,33166275698,D,cy,cY,26943737646,ff,42351761591,bt,I],p [h,c,l,o,d,b,r,j,t,ci,bL,M,cl,bA,cj,b5] [4,A,J,B,e1,eg,dX,ef,D,bB,ei,e3,46684755895,dO,bt,I],p [h,c,l,o,b,r,j,t,ba,e,b8,cl,bA,i,dw,b5] [6,bY,bC,bE,e7,dZ,el,bF,e2,cs,ee,118401351509,bc,eh,e5,bG],p [h,c,l,o,d,b,j,t,ba,e,b8,M,cl,i,dx,b5] [4,A,J,B,fs,dq,ds,D,bB,b9,bJ,dj,42628714995,b6,bc,I],p [h,c,l,o,b,r,j,t,ba,e,b8,M,cl,i,d5,b5] [4,A,J,B,dY,76063934102,bN,D,bw,b9,14318029406,d1,42628714995,b6,bc,I],p [h,c,l,o,d,b,r,j,t,e,M,cl,i,cQ,dy,b5] [4,A,J,B,dQ,dp,bJ,di,D,b9,dh,42628714995,b6,dn,bc,I],p [h,c,l,o,b,r,j,t,ba,e,b8,cl,bA,i,bQ,b5] [300,f9,fF,fM,eU,fJ,fx,eZ,eT,fv,fl,3002920215635,38846681798,fu,f2,fa],p [h,c,l,o,b,r,j,t,ba,e,b8,cl,bA,i,bR,b5] [80,fy,f8,fh,fr,fe,eY,fq,fm,eW,fL,830698184270,4375223126,fN,44879190151,45877823120],p [h,c,l,o,b,r,w,du,b8,cG,fX,b1,b5,cj,hs,ht] [1,ce,bU,bX,16289691464,2394559583,812436432,47575029071,10724234480,18277249064,7500002000,ca,cf,473614189,24561638117,2368070945],p [g,W,y,b,r,z,b0,f,w,bd,e,du,bH,b1,q,d6,gb] [1,bU,bX,31330980756,2250483156,e0,e0,ca,bD,11553867069,bt,dR,ce,39752380978,16907699575,30000008000,cf],p [g,W,b,r,z,b0,f,w,bd,e,bH,b1,q,x,d6,bM,N] [12,be,ec,ek,bi,bi,bg,bs,bW,bu,bm,576282589840,cL,cJ,cb,bf,bh],p [g,W,y,b,r,z,b0,f,w,bd,e,q,x,d6,d7,dz,N] [12,be,bf,ec,ek,bi,bi,bg,bs,bW,bu,cL,cJ,cb,576282589840,-68258809716,bh],p [g,W,y,b,r,z,b0,f,w,bd,e,q,x,d6,dA,dB,N] [12,be,bf,ec,ek,bi,bi,bg,bs,bW,bu,cL,cJ,cb,-553529653268,A,bh],p [g,W,y,b,r,z,b0,f,w,bd,e,q,x,d6,en,dC,N] [12,be,bf,ec,ek,bi,bi,bg,bs,bW,bu,cL,cJ,cb,508023780124,bm,bh],p [g,y,d,b3,b,z,b0,f,w,bd,e,bH,b1,dD,hv,b4,N] [12,bf,cL,dV,e8,bi,bi,bg,bs,bW,bu,bm,166655484788,cb,dR,be,bh],p [g,c,b,z,b0,f,w,bd,e,q,bo,U,cm,cH,cu,dE,hx] [2,dP,468942436735,ej,ej,7949443930,bc,b6,3788913512,163971700257,-70156285107,51871738330,4226364508,5920702878,1146945578,130156301107,185655350795]]
@[reducible] def c15:List FQ.C:=[p [g,c,d,b3,b,f,w,e,bo,U,cm,cH,cu,dE,eo,i] [1,ce,44657232419,30000003000,3170897401,ca,bD,13874766422,e0,e4,bU,bX,cf,e6,bK,11980309666],p [g,c,d,b3,b,f,w,bd,bo,U,cm,cH,cu,dE,eo,gc] [1,ce,44657232419,30000003000,3170897401,ca,bD,23960619332,e0,e4,bU,bX,cf,e6,bK,bt],p [g,c,d,b,j,cF,f,w,b7,cP,q,bo,U,hy,hA,gd] [6,bY,83248550532,37223031324,cw,bK,bF,bv,co,cs,18197646918,cK,155615214990,bC,bE,bG],p [g,c,W,y,b3,b,z,b0,f,w,b7,U,ep,d8,hB,bn,hC] [12,bm,be,bf,dV,e8,bi,bi,bg,bs,bu,fo,cJ,bh,fE,cz,cL],p [g,c,W,y,d,b3,b,z,b0,f,w,b7,U,ep,d8,bn,hD] [12,bm,be,bf,fE,dV,e8,bi,bi,bg,bs,bu,fo,cJ,bh,cz,cb],p [g,c,W,d,b3,b,z,b0,f,w,U,cS,bM,cv,gf,bn,gc] [12,bm,be,fE,dV,e8,bi,bi,bg,bs,fo,cJ,bf,bh,cb,bW,bu]]
@[reducible] def c16:List FQ.C:=[p [g,W,y,d,b,bl,z,b0,f,w,b7,bb,bH,b1,q,hF,d9,gb] [60,cq,bT,cc,cd,ch,bk,bk,bV,bw,bS,bz,cA,dS,cg,cZ,dg,bZ],p [g,W,d,b,bl,z,b0,f,w,b7,bb,bH,b1,q,x,d9,bM,N] [60,cq,cc,cd,ch,bk,bk,bV,bw,bS,bz,cA,dS,cg,cZ,dg,bT,bZ],p [g,W,y,d,b,bl,z,b0,f,w,b7,bb,q,x,d9,d7,dz,N] [60,cq,bT,cc,cd,ch,bk,bk,bV,bw,bS,bz,cg,cZ,dg,dS,-341294048580,bZ],p [g,W,y,d,b,bl,z,b0,f,w,b7,bb,q,x,d9,dA,dB,N] [60,cq,bT,cc,cd,ch,bk,bk,bV,bw,bS,bz,cg,cZ,dg,-1129139846132,cp,bZ],p [g,W,y,d,b,bl,z,b0,f,w,b7,bb,q,x,d9,en,dC,N] [60,cq,bT,cc,cd,ch,bk,bk,bV,bw,bS,bz,cg,cZ,dg,dt,cA,bZ],p [g,W,y,d,b,f,bx,bd,e,bb,bH,b1,q,dD,er,cl,N] [4,J,B,33304735780,57298057092,D,bq,80409869876,d3,bq,A,9430781352,39470265004,90421321440,dW,27196107543,I],p [g,W,y,d,b,f,bx,bd,e,bb,bH,b1,q,dD,er,hG,N] [4,J,B,33304735780,57298057092,D,bq,80409869876,d3,bq,A,9430781352,39470265004,90421321440,dW,27196107543,I],p [g,W,y,d,b,f,bx,bd,e,bb,bH,b1,q,dD,er,da,N] [4,J,B,33304735780,57298057092,D,bq,80409869876,d3,bq,A,9430781352,39470265004,90421321440,dW,27196107543,I],p [g,c,b,r,z,b0,f,w,bd,e,b1,q,bo,b4,es,db,hI,cv] [6,bY,fp,38316403462,cB,cB,bF,bv,cr,co,254011890062,dN,cK,bC,bE,cw,cw,bG],p [g,c,b,r,z,b0,f,w,bd,e,b1,q,bo,cm,bM,db,hJ,d8] [6,bY,fp,38316403462,cB,cB,bF,bv,cr,co,254011890062,dN,cK,bC,bE,cw,cw,bG],p [g,c,b,f,w,e,q,bo,U,cm,cH,db,gg,cu,gh,gi,i] [4,A,41998048442,D,bq,b9,29314458838,9001900624,103743476660,J,B,ej,ej,I,bi,38316339462,b6],p [g,c,d,b3,b,f,bd,bb,bo,U,cm,cH,cu,dE,eo,hK,hL] [1,ce,25366473104,30000003000,9601150506,ca,38107176163,6430253105,27971487576,e4,bU,bX,cf,2028520424,96321214991,bD,21254454422],p [g,b,r,z,b0,f,w,bd,e,bH,q,bo,hM,dF,d7,dG,db,gg] [6,fp,38316403462,cB,cB,bF,bv,cr,co,bY,dN,cK,bC,bE,27805692372,bG,cw,65083900637],p [g,d,b,j,cF,f,w,b7,cP,q,bo,dF,d7,dG,et,gj,dz] [6,83248550532,37223031324,cw,bK,bF,bv,co,cs,18197646918,cK,bE,27805692372,bG,bC,24643782102,-34129404858],p [g,d,b,j,cF,f,w,b7,cP,q,bo,dF,dG,et,gj,dA,dB] [6,83248550532,37223031324,cw,bK,bF,bv,co,cs,18197646918,cK,bE,bG,bC,24643782102,-16429224086,dP],p [g,d,b,j,cF,f,w,b7,cP,bH,q,bo,dF,dG,db,et,dC] [6,33960986328,86510595528,53119212059,bK,bF,bv,co,cs,6323712486,67485211122,cK,bE,bG,24643782102,bC,27805692372]]
@[reducible] def c17:List FQ.C:=[p [g,c,y,b,bl,z,b0,f,w,b7,bb,b1,q,hO,V,ck,b4,N] [12,bm,bf,1102464536288,149314470838,187630810300,187630810300,bg,bs,bu,bN,209394774448,cL,72681695914,-260312602214,43092297425,be,bh],p [g,c,W,y,d,b,z,b0,f,w,bd,b1,q,V,ep,d8,em,eu] [20,cp,cC,cD,f3,f1,cM,cM,cE,bB,bz,fk,fc,eO,d2,cx,37889135120,cb],p [g,c,d,b,bl,z,b0,f,w,b7,bb,b1,q,V,hP,b4,es,cu] [60,cA,cc,cd,ch,bk,bk,bV,bw,bS,bz,dt,cg,-1228881315156,cZ,cq,bT,bZ],p [g,c,W,b,bl,f,w,e,bb,b1,q,V,cS,bM,cv,hQ,dH] [6,bY,bC,168392820520,35327359868,bF,bv,co,b6,10881982074,dN,-83248598532,24187862367,bE,bG,198197664918,281446215450],p [g,c,W,d,b3,b,f,w,b7,V,U,cS,bM,cv,gf,bn,hR] [4,A,J,331894351524,120000012000,dT,D,bq,d3,bi,257008898508,-16907702575,B,I,cM,bN,bi],p [g,c,W,d,b,z,b0,f,w,b7,b1,q,V,cS,bM,cv,bn,hS] [20,cp,cC,f3,f1,cM,cM,cE,bB,37889135120,fk,fc,eO,d2,cD,cx,bz,cb],p [g,c,W,dI,b,r,z,b0,f,b7,bx,b1,V,cS,bM,cv,bn,hU] [4,A,J,797921234160,0xfd7451bc98,172689203252,334638391064,334638391064,D,d3,bq,756664353316,-430203914988,140123087989,B,I,bN,435348117472],p [g,c,W,d,b,z,b0,f,w,bd,b1,q,V,cS,bM,cv,em,eu] [20,cp,cC,f3,f1,cM,cM,cE,bB,bz,fk,fc,eO,d2,cD,cx,37889135120,cb],p [g,c,y,b,r,f,bb,br,V,U,bj,b4,bI,N,cT,hV,bO] [4,A,B,62361754156,21160140432,D,28518024120,129360623888,385284859964,356870701036,eR,J,bq,I,222712434608,12998982912,225232492904],p [g,c,y,b,f,bx,q,V,U,bj,b4,bI,N,bO,bn,hW,dH] [4,A,B,93036417412,D,cy,80352827808,cY,129187535676,11791997287,J,bt,I,85554072360,92053563816,216575035512,190544646528],p [g,c,y,b,f,bx,br,V,U,bj,b4,N,cT,gk,bO,bn,cO] [12,bm,bf,38050768812,bg,bs,133218938248,415089422196,608533521380,-81588322629,be,bh,351543940600,bu,653673119824,bW,518067609756],p [g,c,y,b,f,q,br,V,U,bj,b4,N,gk,bO,bn,hX,dH] [12,bm,bf,317575874636,bg,279525105824,bi,229898132772,464495851828,-50723107725,be,bh,bu,cz,bW,bs,409627009052],p [g,c,y,b,f,bx,br,V,U,bj,b4,N,cT,bO,bn,gl,cO] [12,bm,bf,38050768812,bg,bs,133218938248,415089422196,608533521380,-81588322629,be,bh,351543940600,653673119824,cz,bu,518067609756],p [g,c,y,b,f,q,br,V,U,bj,b4,N,hZ,bO,bn,gl,dH] [12,bm,bf,317575874636,bg,279525105824,bi,229898132772,464495851828,-50723107725,be,bh,bs,cz,cz,bu,409627009052],p [g,c,y,b,f,bx,q,V,U,bj,b4,bI,N,bn,gm,i0,dc] [406,2309423062058,1201902684234,0xc8995ef4804,1613737117790,1939802266482,0xb5dd7d91f1e,5633155167332,21796273215654,4453289603833,857951995124,738670580170,232829952334,3879604532964,2156336294526,2185532877744,69742926999438],p [g,c,y,b,f,bx,q,V,ev,U,bj,b4,bI,N,cU,bn,dJ] [2,dP,5920702878,296369284052,7949443930,1624872864,290027489250,6361014754,69024679722,340692486726,-80384851009,4226364508,947228378,1146945578,111801715902,46026781908,236835880854]]
@[reducible] def c18:List FQ.C:=[p [g,c,y,b,f,bx,q,V,U,bj,b4,bI,N,cU,bn,gm,dc] [64,364046985152,189462492096,2719398476908,254382205760,190045291092,2516461043244,341601831572,2343099289704,292208976175,135243664256,30311308096,36702258496,0xfe6df495d8,1472857021056,138049359444,4983743522076],p [g,c,y,b,f,q,V,ev,U,bj,b4,bI,N,cU,bn,i1,dJ] [2,dP,5920702878,375988054388,7949443930,369646259586,4736141890,95022645546,441434604294,-114100962937,4226364508,947228378,1146945578,141049427454,46026781908,1624872864,384699311478],p [g,c,y,d,b3,b,f,bx,V,U,bj,b4,bI,N,cU,bn,dc] [4,A,B,165906900168,110191818720,dT,D,cy,cY,129187535676,11791997287,J,bt,I,85554072360,92053563816,216575035512],p [g,c,y,b,f,bx,bd,q,V,ev,U,bj,b4,bI,N,dJ,i2] [4,A,B,220066181764,D,cy,92053563816,207382592160,cY,63514882176,383247064380,-67601605433,J,bt,I,100999375368,149068954536],p [g,c,y,d,b3,b,f,bx,bd,V,U,bj,b4,bI,N,eu,dc] [1,ce,bX,20088206952,27547954680,3170897401,ca,812436432,23013390954,-7513751668,10908365829,5621564083,bU,473614189,cf,10694259045,64838017923],p [g,c,y,b,f,e,V,U,bj,b4,i,dK,N,bO,cT,i5,dJ] [1,ce,bX,18170898901,ca,13874766422,15000001500,55935872165,-6937381961,bU,11980309666,15000001500,cf,89657236919,46907702575,bD,10841825269],p [g,c,y,b,bl,f,e,U,b4,i,dd,bj,N,bO,i6,cT,dc] [7,39817639001,20722460073,22196281807,50000005000,27823053755,97123364954,181551084155,14792275778,83862167662,5000000500,3938331523,4014309523,112600606933,997646653,118353897025,334107264117],p [g,c,y,d,b3,b,f,e,V,U,bj,b4,i,gn,dd,N,cU] [4,A,B,127186904836,11971759836,dT,D,b9,102618886512,308981249684,bp,J,b6,76897874092,bc,I,136453980628],p [g,y,b,f,e,bH,V,U,bj,b4,i,dK,dd,N,bO,go,cT] [72,213145303608,0xfb9a5a24cf,286179981480,998983182384,409552858296,960740030041,3379309781666,-412756899040,152149122288,862582295952,852321777351,10841825269,41290040808,5555449560841,70911994174,2921997924102],p [g,c,y,d,b3,b,f,e,V,U,bj,b4,i,gn,N,go,cU] [4,A,B,178628929676,120000012000,dT,D,b9,cB,180376187584,-16907702575,J,b6,cB,I,bq,149314486838],p [g,c,y,bl,f,e,br,V,U,bj,b4,i,ew,ey,N,eM,cO] [36,204776429148,106572651804,36513367632,143089990740,499491591192,782210516136,2078629068996,1962107363388,-383658434955,76074561144,431291147976,154977084572,23148911178,20645020404,503803001696,0xe985f96374],p [g,c,y,d,b,f,e,q,br,V,U,bj,b4,i,ez,eA,N] [4,A,B,25809390288,fA,D,b9,fz,f5,fw,ft,eR,J,b6,eb,bq,I],p [g,c,W,y,d,b,f,bx,bb,q,br,V,cV,U,da,bI,N] [4,A,J,B,17643265400,277175968204,D,cy,30684521272,137067738064,74358175656,205112035204,24185029816,216534844444,42351761591,bt,I],p [g,c,W,y,b,r,f,e,q,V,cV,U,da,i,dK,dd,N] [12,bm,be,bf,1649394220528,34100286848,bg,d0,391371678196,171402678908,272907961256,ed,dU,cr,94239641648,bv,bh],p [g,c,W,y,dI,f,e,q,br,V,cV,U,da,i,ew,ey,N] [12,bm,be,bf,418187882912,bg,d0,154428205252,248565716168,668534111244,24342245088,ed,dU,cr,135521879896,bv,bh],p [g,c,W,y,d,b,f,e,q,br,V,U,da,i,ez,eA,N] [4,A,J,B,25809390288,fA,D,b9,fz,f5,fw,ft,68349727415,b6,eb,bq,I]]
@[reducible] def c19:List FQ.C:=[p [g,c,W,y,d,b,f,bx,bb,q,br,V,cV,U,dL,bI,N] [4,A,J,B,17643265400,277175968204,D,cy,30684521272,137067738064,74358175656,205112035204,24185029816,216534844444,42351761591,bt,I],p [g,c,W,y,b,r,f,e,q,V,cV,U,dL,i,dK,dd,N] [12,bm,be,bf,1649394220528,34100286848,bg,d0,391371678196,171402678908,272907961256,ed,dU,cr,94239641648,bv,bh],p [g,c,W,y,dI,f,e,q,br,V,cV,U,dL,i,ew,ey,N] [12,bm,be,bf,418187882912,bg,d0,154428205252,248565716168,668534111244,24342245088,ed,dU,cr,135521879896,bv,bh],p [g,c,W,y,d,b,f,e,q,br,V,U,dL,i,ez,eA,N] [4,A,J,B,25809390288,fA,D,b9,fz,f5,fw,ft,68349727415,b6,eb,bq,I],p [g,W,y,d,b,bl,z,b0,f,w,b7,bb,q,br,V,i8,dz,eB] [12,be,bf,f7,fG,eV,cX,cX,bg,bs,bu,bN,87118401561,d2,eS,-96282461840,-68258809716,bh],p [g,W,y,d,b,bl,z,b0,f,w,b7,bb,q,br,V,dA,dB,eB] [12,be,bf,f7,fG,eV,cX,cX,bg,bs,bu,bN,87118401561,d2,eS,-73529525268,A,bh],p [g,W,y,d,b,bl,z,b0,f,w,b7,bb,q,br,V,en,dC,eB] [12,be,bf,f7,fG,eV,cX,cX,bg,bs,bu,bN,87118401561,d2,eS,28023652124,bm,bh]]
@[reducible] def c20:List FQ.C:=[p [g,c,d,b,bl,z,b0,f,w,b7,bb,b1,q,bo,b4,es,de,i9,cv] [60,cA,cc,cd,ch,bk,bk,bV,bw,bS,bz,dt,cg,ea,cq,bT,cN,cN,bZ],p [g,c,d,b,bl,z,b0,f,w,b7,bb,b1,q,bo,cm,bM,de,ia,d8] [60,cA,cc,cd,ch,bk,bk,bV,bw,bS,bz,dt,cg,ea,cq,bT,cN,cN,bZ],p [g,c,d,b,bl,z,b0,f,w,b7,bb,b1,q,bo,cm,cH,de,ib,cu] [60,cA,cc,cd,ch,bk,bk,bV,bw,bS,bz,dt,cg,ea,cq,bT,cN,cN,bZ],p [g,c,dI,b,f,w,bd,bb,bo,U,cm,cH,ic,ie,cu,gh,gi,bI] [1,ce,15180464488,5538968346,ca,812436432,15909178119,2368070945,11722758936,e4,bU,bX,26366742036,26366742036,cf,47575029071,34456235008,473614189],p [g,c,d,b,bl,cF,z,b0,f,w,b7,bb,b1,q,ih,gp,gq,de,gd] [6,bY,44732340432,431879168688,66265742944,1872204806,46978698113,46978698113,bF,bv,co,b9,87914402274,56713857018,28181517281,bC,bE,30441202158,bG],p [g,d,b,bl,z,b0,f,w,b7,bb,bH,q,bo,b4,gp,gq,d7,ii,de] [60,cc,cd,ch,bk,bk,bV,bw,bS,bz,cA,cg,ea,66008427471,60782507769,bT,dS,bZ,cN]]
end _F662_0
private theorem _k0:FQ.allOk 1 _F662_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F662_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F662_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F662_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F662_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F662_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F662_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F662_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 10 _F662_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _F662_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 15 _F662_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 16 _F662_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _F662_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 16 _F662_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _F662_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F662_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 17 _F662_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 17 _F662_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 17 _F662_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 17 _F662_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 18 _F662_0.c20=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x419:MixRules62 .aux 256 ⟨30000003000,30000003000,3170897401,16907702575,30000008000,-13092305425,-2250475156,0,5688234143,30000005000,1286050621,1894456756,-25935869165,3974721965,2113182254,2960351439,0⟩ 573472789:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.pay.floor;have m9:=h.pay.pos;have x0:=h.q.he.1;have x2:=h.q.hv.1;have x3:=h.q.hv.2;have x4:=h.q.hc;have x5:=h.q.hL;have x7:=h.q.hr;have x9:=h.q.hX;have u1:=h.limit;have u2:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,y0,o7,t9⟩|⟨q4,y0⟩|⟨q4,y0⟩|⟨q4,y0⟩|⟨q4,y0⟩
  ·have fee73:=pickZero73_0 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩
   ·exact FQ.g15 _k10 0 x4 x2 x7 h.q.hs u2 m9 h.pay.pole.1 ur ue ezr kwz y0 o7 y8
   ·exact FQ.g15 _k10 1 x4 x2 x7 h.q.hs m9 h.pay.pole.1 ur ue ezr kwz y0 o7 y8 o6
  ·have fee73:=pickZero73_1 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f8 _k6 0 x0 x2 x3 h.b0 h.so az hz.hw q4 q3)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k0 0 q3 q0)
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases splitGap53 h.modT (by decide) (130) with q5|q5
      ·exact FQ.g16 _k11 0 x4 x5 x9 x0 x2 x3 x7 u2 av ezr erz q4 q7 q1 q5
      ·exact FQ.g16 _k11 1 x4 x5 x9 x0 x2 x3 x7 u2 m8 av ezr erz q4 q1 q5
     ·exact FQ.g16 _k11 2 x4 x5 x9 x0 x2 x3 x7 m8 av ezr erz q4 q7 q1 y5
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q6)
     ·rcases fee73 with ⟨q5,y9⟩|⟨q5,y9,o0⟩
      ·exact FQ.g16 _k11 3 x4 x5 x9 x0 x2 x3 x7 u2 av ezr erz q4 q3 q1 y9
      ·exact FQ.g16 _k11 4 x4 x5 x9 x0 x2 x3 x7 av ezr erz q4 q3 q1 y9 o0
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·exact FQ.g16 _k11 5 x4 x5 x9 x2 x3 x7 u2 u1 ut ez q4 q3 q0 q7 q1
     ·exact FQ.g16 _k11 6 x4 x5 x9 x2 x3 x7 u1 ut ez q4 q3 q0 q7 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k0 1 q0 q5)
      ·exact False.elim (FQ.f3 _k2 0 q7 q5)
      ·exact FQ.g16 _k11 7 x4 x5 x9 x0 x2 x7 u2 ut erz q4 q0 y4 q9 q1 q5
      ·exact FQ.g16 _k11 8 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q5
      ·exact FQ.g16 _k11 9 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q1 q5
      ·exact FQ.g16 _k11 10 x4 x5 x9 x0 x2 x3 x7 u2 ut erz q4 q0 y4 q1 q5
      ·exact FQ.g16 _k11 11 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q5
      ·exact FQ.g16 _k11 12 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q5
     ·exact FQ.g16 _k11 13 x4 x5 x9 x0 x2 x7 u1 ut ez erz q4 q0 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k0 1 q0 q5)
      ·exact False.elim (FQ.f3 _k2 0 q7 q5)
      ·exact FQ.g16 _k11 14 x4 x5 x9 x2 x7 u2 re ut ez erz q4 q0 q9 q1 q5
      ·exact FQ.g16 _k11 15 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q1 q5
      ·exact FQ.g16 _k12 0 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut hz.hw q4 q0 q1 q5
      ·exact FQ.g16 _k12 1 x4 x5 x9 x0 x2 x3 x7 u2 ut hz.hw q4 q0 q9 q1 q5
      ·exact FQ.g16 _k11 11 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q5
      ·exact FQ.g16 _k11 12 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q5
     ·exact FQ.g16 _k12 2 x4 x5 x9 x2 x3 x7 u1 ut ez erz q4 q0 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·exact FQ.g16 _k12 3 x4 x5 x9 x0 x2 x3 x7 u2 ut erz q4 q0 y4 q9 q1
     ·exact FQ.g16 _k12 4 x4 x5 x9 x0 x2 x3 x7 ut erz q4 q0 y4 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k0 1 q0 q5)
      ·exact False.elim (FQ.f3 _k2 0 q7 q5)
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k0 1 q0 q2)
       ·exact False.elim (FQ.f3 _k2 0 q7 q2)
       ·exact FQ.g16 _k12 5 x4 x5 x9 x0 x2 x7 u2 ut erz q4 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k11 15 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k11 9 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k12 6 x4 x5 x9 x0 x2 x7 u2 ut ez erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k12 7 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k12 8 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k0 1 q0 q2)
       ·exact False.elim (FQ.f3 _k2 0 q7 q2)
       ·exact FQ.g16 _k12 9 x4 x5 x9 x0 x2 x7 u2 ut erz q4 q0 q9 q1 y9 q2
       ·exact FQ.g16 _k11 15 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k12 10 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 o1
       ·exact FQ.g16 _k12 11 x4 x5 x9 x0 x2 x3 x7 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k11 11 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k11 12 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q2
      ·exact FQ.g16 _k12 12 x4 x5 x9 x0 x2 x3 x7 u2 ut erz q4 q0 q9 q1 q5
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k0 1 q0 q2)
       ·exact False.elim (FQ.f3 _k2 0 q7 q2)
       ·exact FQ.g16 _k12 13 x4 x5 x9 x2 x7 u2 re ut erz q4 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k11 15 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k12 10 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 o1
       ·exact FQ.g16 _k12 11 x4 x5 x9 x0 x2 x3 x7 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k11 11 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k11 12 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k0 1 q0 q2)
       ·exact False.elim (FQ.f3 _k2 0 q7 q2)
       ·exact FQ.g16 _k12 14 x4 x5 x9 x0 x2 x7 u2 ut erz q4 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k11 15 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k12 10 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 o1
       ·exact FQ.g16 _k12 11 x4 x5 x9 x0 x2 x3 x7 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k11 11 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k11 12 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q2
     ·exact FQ.g16 _k12 15 x4 x5 x9 x2 x3 x7 u1 ut ez q4 q3 q0 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k0 1 q0 q5)
      ·exact False.elim (FQ.f3 _k2 0 q7 q5)
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k0 1 q0 q2)
       ·exact False.elim (FQ.f3 _k2 0 q7 q2)
       ·exact FQ.g16 _k13 0 x4 x5 x9 x0 x2 x7 u2 ut erz q4 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k11 8 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k11 9 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k13 1 x4 x5 x9 x0 x2 x7 u2 ut ez erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k12 7 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k12 8 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k0 1 q0 q2)
       ·exact False.elim (FQ.f3 _k2 0 q7 q2)
       ·exact FQ.g16 _k13 2 x4 x5 x9 x2 x7 u2 re ut erz q4 q0 q9 q1 y9 q2
       ·exact FQ.g16 _k11 15 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k12 10 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 o1
       ·exact FQ.g16 _k13 3 x4 x5 x9 x0 x2 x3 x7 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k11 11 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k11 12 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q2
      ·exact FQ.g16 _k13 4 x4 x5 x9 x0 x2 x3 x7 u2 ut erz q4 q0 q9 q1 q5
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k0 1 q0 q2)
       ·exact False.elim (FQ.f3 _k2 0 q7 q2)
       ·exact FQ.g16 _k13 5 x4 x5 x9 x2 x7 u2 re ut erz q4 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k11 15 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k12 10 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 o1
       ·exact FQ.g16 _k13 3 x4 x5 x9 x0 x2 x3 x7 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k11 11 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k11 12 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k0 1 q0 q2)
       ·exact False.elim (FQ.f3 _k2 0 q7 q2)
       ·exact FQ.g16 _k13 6 x4 x5 x9 x2 x7 u2 re ut erz q4 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k11 15 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k12 10 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 o1
       ·exact FQ.g16 _k13 3 x4 x5 x9 x0 x2 x3 x7 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k11 11 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k11 12 x4 x5 x9 x0 x2 x3 x7 u2 u1 ut erz q4 q0 q1 q2
     ·exact FQ.g16 _k13 7 x4 x5 x9 x2 x3 x7 u1 ut ez q4 q3 q0 q9 q1 y5
  ·have fee73:=pickZero73_2 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f8 _k6 1 x0 x2 x3 h.b0 h.so az hz.hw q4 q3)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k0 0 q3 q0)
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k13 8 x4 x5 x9 x0 x2 x3 x7 u2 m8 av ezr erz q4 q7 q1
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q6)
     ·rcases fee73 with ⟨q5,y9⟩
      ·exact FQ.g16 _k13 9 x4 x5 x9 x0 x2 x3 x7 u2 av ezr erz q4 q3 q1 y9
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k13 10 x4 x5 x9 x2 x3 x7 u2 u1 ut ez q4 q3 q0 q7 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k13 11 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k13 12 x4 x5 x9 x2 x3 x7 u2 u1 ut ez erz q4 q0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k13 13 x4 x5 x9 x0 x2 x3 x7 u2 ut erz q4 q0 y4 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k13 14 x4 x5 x9 x2 x3 x7 u2 u1 ut ez q4 q3 q0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k13 15 x4 x5 x9 x2 x3 x7 u2 u1 ut ez q4 q3 q0 q9 q1
  ·have fee73:=pickZero73_3 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f8 _k6 2 x0 x2 x3 h.b0 h.so az hz.hw q4 q3)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k0 0 q3 q0)
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k14 0 x4 x5 x9 x0 x2 x3 x7 u2 m8 av ezr erz q4 q7 q1
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q6)
     ·rcases fee73 with ⟨q5,y9⟩
      ·exact FQ.g16 _k14 1 x4 x5 x9 x0 x2 x3 x7 u2 av ezr erz q4 q3 q1 y9
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k14 2 x4 x5 x9 x2 x3 x7 u2 u1 ut ez q4 q3 q0 q7 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k14 3 x4 x5 x9 x0 x2 x7 u2 u1 ut ez erz q4 q0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k14 4 x4 x5 x9 x2 x3 x7 u2 u1 ut ez erz q4 q0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k14 5 x4 x5 x9 x0 x2 x3 x7 u2 ut erz q4 q0 y4 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k14 6 x4 x5 x9 x2 x3 x7 u2 u1 ut ez q4 q3 q0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k14 7 x4 x5 x9 x2 x3 x7 u2 u1 ut ez q4 q3 q0 q9 q1
  ·have fee73:=pickZero73_4 (by decide) q4 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q3,y1,y6⟩|⟨q3,y1,y6⟩|⟨q3,y1⟩
   ·exact FQ.g15 _k10 2 x4 x5 x2 x3 u2 m9 um ut uk ez kwz q4 y1 y6
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q6|q6
     ·exact False.elim (FQ.f6 _k4 0 x2 ez kwz q4 q6)
     ·exact FQ.g15 _k10 3 x4 x5 x9 x0 h.q.hi x2 h.b0 h.so m9 ut kwz y1 y6 q0 q6
    ·rcases h.uCases with q6|⟨q6,q1,y5,o8,t5⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q5|q5
      ·exact False.elim (FQ.f6 _k4 0 x2 ez kwz q4 q5)
      ·exact FQ.g15 _k10 4 x4 x5 x9 x0 h.q.hi x2 h.b0 h.so m9 kwz y1 y6 q0 q6 q5
     ·exact FQ.g16 _k14 8 x4 x5 x9 x2 x3 m9 uk ez kwz q4 y1 y6 q7 q6 y5
   ·exact FQ.g15 _k10 5 x4 x5 x9 x2 x3 u2 m9 um ut uk ez kwz q3 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m8:=h.pay.floor;have m9:=h.pay.pos;have x0:=h.q.he.1;have x2:=h.q.hv.1;have x3:=h.q.hv.2;have x5:=h.q.hL;have x8:=h.q.ha;have x9:=h.q.hX;have u2:=h.cz;have u4:=h.b0;have u5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,y0⟩|⟨q4,y0⟩|⟨q4,y0,o7⟩|⟨q4,y0,o7⟩|⟨q4,y0⟩
  ·have fee73:=LocalBands73.low mix q4
   rcases hf with q3|q3
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g16 _k14 9 x5 x9 x2 x3 u4 u5 u2 m9 um ut uk cm hg ie q3 q7
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g17 _k16 0 x5 x9 x0 x2 x8 u4 u5 u2 m9 m6 av cm hg ie q4 q3 q7
  ·have fee73:=LocalBands73.one mix q4 (by decide)
   rcases hf with q3|q3
   ·rcases h.far1 hg more q4 with q0|q0
    ·rcases fee73 with ⟨q6,q1,y5⟩
     ·exact FQ.g16 _k14 10 x5 x2 x3 u4 u5 u2 m9 um ut cm hg ie q4 q3 q0 y5
    ·rcases h.bucket hg with q6|⟨q6,q1⟩|⟨q6,q1⟩|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k0 2 q0 q6)
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g16 _k14 11 x5 x9 x2 x3 u4 u5 u2 m9 um ut ie q4 q3 q0 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g16 _k14 12 x5 x9 x2 x3 u4 u5 u2 m9 um ut ie q4 q3 q6 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g16 _k14 13 x5 x9 x2 x3 u4 u5 u2 m9 um ut ie q4 q3 q6 q1 o0
   ·rcases h.far1 hg more q4 with q0|q0
    ·rcases fee73 with ⟨q6,q1,y5⟩
     ·exact FQ.g17 _k16 1 x5 x0 x2 x8 u4 u5 u2 m9 m6 av cm hg ie q4 q3 q0 y5
    ·rcases h.bucket hg with q6|⟨q6,q1⟩|⟨q6,q1⟩|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k0 2 q0 q6)
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g17 _k16 2 x5 x9 x0 x2 x8 u4 u5 u2 m9 m6 av ie q4 q3 q0 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g17 _k16 3 x5 x9 x0 x2 x8 u4 u5 u2 m9 m6 av ie q4 q3 q6 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g17 _k16 4 x5 x9 x0 x2 x8 u4 u5 u2 m9 m6 av ie q4 q3 q6 q1 o0
  ·have fee73:=LocalBands73.middle mix q4 (by decide) hp
   rcases id hp with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f3 _k2 1 q4 q3)
   ·rcases fee73 with ⟨q0,q7,y4⟩|⟨q0,q7⟩
    ·exact FQ.g16 _k14 14 x9 x0 h.q.hi x2 u4 u5 u2 m9 um ut cm hg gr q4 y1 y4
    ·exact False.elim (FQ.f3 _k2 2 q3 q0)
   ·rcases fee73 with ⟨q0,q7,y4⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k2 3 q3 q0)
    ·exact FQ.g17 _k16 5 x5 x9 x0 x2 u2 m8 um ut av cm hg ie gr hw q3 q7
  ·have fee73:=LocalBands73.high mix q4 (by decide) (by decide)
   rcases fee73 with ⟨q3,y1⟩
   ·exact FQ.g17 _k16 6 x5 x9 x0 x2 u2 m8 um ut av cm hg ie gr hw q4 y1
  ·have fee73:=LocalBands73.high mix q4 (by decide) (by decide)
   rcases fee73 with ⟨q3,y1⟩
   ·exact FQ.g17 _k16 7 x5 x9 x0 x2 u2 m8 um ut av cm hg ie gr hw q4 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m9:=h.pay.pos;have x0:=h.q.he.1;have x2:=h.q.hv.1;have x3:=h.q.hv.2;have x4:=h.q.hc;have x7:=h.q.hr;have x8:=h.q.ha;have u2:=h.cz;have u4:=h.b0;have u5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=x7;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q8|q8
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) q8 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1⟩:=mixCell
     exact FQ.g18 _k20 0 x4 x0 x2 x8 u4 u5 u2 m9 m6 av hg ie hk hL hX q3 q6 q1
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q3
      obtain ⟨q5,y9⟩:=mixCell
      exact FQ.g17 _k16 8 x4 x2 x3 u4 u5 u2 m9 um ut hg ie hk hL hX q3 q5 y9
     ·have q6:=q3
      obtain ⟨q5,y9⟩:=mixCell
      exact False.elim (FQ.f2 _k1 0 hg q7 q5)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1,y5,o8⟩:=mixCell
     exact FQ.g18 _k20 1 x4 x0 x2 x8 u4 u5 u2 m9 m6 av hg ie hk wax1 wax2 q3 q6 o8
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact FQ.g17 _k16 9 x4 x2 x3 u4 u5 u2 m9 um ut hg ie hk wax1 wax2 q3 q5 o5
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact False.elim (FQ.f2 _k1 1 hg q7 q5)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1,y5,o8⟩:=mixCell
     exact FQ.g18 _k20 2 x4 x0 x2 x8 u4 u5 u2 m9 m6 av hg ie hk wax1 wax2 q3 q6 o8
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      rcases step53 k (41) with q2|q2
      ·exact False.elim (FQ.f8 _k6 3 x2 x3 u4 u5 hk q3 q0 q2)
      ·rcases splitGap53 h.q.hp (by decide) (63) with y3|y3
       ·rcases h.cash67 with o2|⟨o2,w4⟩
        ·exact FQ.g17 _k16 10 x4 x2 u2 m9 ut ie hk q8 wax1 wax2 q3 q0 o5 q2 y3 o2
        ·exact FQ.g18 _k20 3 x4 h.q.he.2 x2 u2 m9 um av hk q8 wax1 wax2 q3 q0 o5 q2 y3 w4
       ·rcases step53 k (42) with o2|o2
        ·exact FQ.g16 _k14 15 x4 x2 u4 u5 u2 m9 um ut ie hk q8 wax1 wax2 o5 y3 o2
        ·rcases h.fix with o4|⟨o4,w9,w6⟩
         ·exact FQ.g16 _k15 0 x4 x0 h.q.hi x2 u2 m9 ut hk q8 wax1 wax2 o5 y3 o2 o4
         ·rcases h.cash67 with t0|⟨t0,m5⟩
          ·exact False.elim (FQ.f1 _k0 0 o4 t0)
          ·rcases splitGap53 h.modT (by decide) (0) with o9|o9
           ·exact FQ.g17 _k16 11 x4 x0 h.q.hi x2 u2 um av hk q8 wax1 wax2 o5 y3 o2 w6 o9
           ·exact FQ.g16 _k15 1 x4 x0 h.q.hi x2 u2 m9 um hk q8 wax1 wax2 o5 y3 o2 o9
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact False.elim (FQ.f2 _k1 2 hg q7 q5)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1,y5⟩:=mixCell
     exact FQ.g18 _k20 4 x4 x0 x2 x8 h.q.hs u4 u5 u2 m9 m6 av hg ie hs lmu xmu q3 y5
    ·have q0:=q3
     obtain ⟨q6,q1,y5⟩:=mixCell
     exact FQ.g16 _k15 2 x4 x0 x2 x7 h.q.hs u2 m9 m6 ur ie hk q8 wax0 wax1 y5
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·exact FQ.g18 _k20 5 x0 x2 x8 u4 u5 u2 m9 m6 av cm ie hk hL lmu2 xmu2 q8 y2 q3
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
    ·exact FQ.g17 _k16 12 x2 x3 u4 u5 u2 m9 um ut cm ie hk lmu2 xmu2 q8 y2 q3 q0
    ·rcases h.bucket hg with q6|⟨q6,q1⟩|⟨q6,q1⟩|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k0 2 q8 q6)
     ·exact FQ.g17 _k16 13 x0 x2 x7 h.q.hs u2 m9 m6 ur ie hk xmu2 q8 y2 q0 q7 q1
     ·exact FQ.g17 _k16 14 x0 x2 x7 h.q.hs u2 m9 m6 ur ie hk xmu2 y2 q0 q7 q6 q1
     ·exact FQ.g17 _k16 15 x0 x2 x7 h.q.hs u2 m9 m6 ur cm ie hk xmu2 y2 q3 q0 q1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m8:=h.pay.floor;have m9:=h.pay.pos;have x0:=h.q.he.1;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x3:=h.q.hv.2;have x4:=h.q.hc;have x5:=h.q.hL;have x6:=h.q.hi;have x8:=h.q.ha;have x9:=h.q.hX;have u2:=h.cz;have u4:=h.b0;have u5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,o3⟩|⟨q8,o3⟩|⟨q8,o3⟩
  ·have both73:=mainBands73 (by decide) (one q8) (mainY q8) (mainY q8)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k6 4 x2 x3 x8 u4 u5 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k6 5 x2 x3 x8 u4 u5 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q3,y1,y6⟩
    ·exact FQ.g17 _k17 0 x4 x9 x2 x8 u4 u5 u2 m9 m6 av hg ie hw high.eq wax0 wax1 y6
   ·rcases fee73 with ⟨q3,y1⟩
    ·rcases step53 r (230) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (114) with q6|q6
      ·exact False.elim (FQ.f9 _k7 0 x1 x2 x3 x8 u4 u5 hg high.eq wax0 q6)
      ·exact False.elim (FQ.f9 _k7 1 x2 x8 u4 u5 hg ie high.eq wax0 q0 q6)
     ·rcases h.uCases with q6|⟨q6,q1,y5,o8,t5⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with q5|q5
       ·exact FQ.g16 _k15 3 x4 x5 x9 x6 x2 u4 u5 u2 m9 m6 q8 wax0 y1 q0 q6 q5
       ·exact FQ.g16 _k15 4 x4 x5 x9 x0 x6 x2 u4 u5 u2 m9 m6 q8 wax0 y1 q6 q5
      ·exact FQ.g17 _k17 1 x4 x5 x9 x0 x2 u4 u5 u2 m9 um hg ie high.eq wax0 y1 q1 y5
   ·rcases fee73 with ⟨q3,y1,y6,y8⟩
    ·exact FQ.g17 _k17 2 x4 x0 x2 x8 u4 u5 u2 m9 m6 av hg ie high.eq wax0 wax1 wax2 y8
   ·rcases fee73 with ⟨q3,y1,y6⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
     ·rcases step53 k (165) with q6|q6
      ·exact False.elim (FQ.f8 _k6 6 x2 x3 x8 u4 u5 hg high.eq wax0 q6)
      ·rcases step53 i (0) with q5|q5
       ·exact False.elim (FQ.f9 _k7 2 x1 x2 x8 u4 hg la high.eq wax0 q0 q5)
       ·exact FQ.g17 _k17 3 x4 x5 x2 x8 u2 m9 ut av hg ie high.eq wax0 wax1 y6 q6 q5
     ·rcases h.uCases with q6|⟨q6,q1,y5,o8,t5⟩
      ·rcases h.highCash64 high with ⟨q5,y9⟩|q5|⟨q5,y9,o0,o5⟩|⟨q5,y9,o0,o5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
        ·exact False.elim (FQ.f2 _k1 3 q6 q5 q2)
        ·exact FQ.g16 _k15 5 x4 x5 x0 x6 x2 u4 u5 u2 m9 q8 wax0 wax1 y6 q0 q6 q2
       ·exact FQ.g17 _k17 4 x4 x5 x0 x6 x2 u2 m9 m6 high.eq q8 wax0 wax1 y6 q0 q6 q5
       ·exact FQ.g17 _k17 5 x4 x5 x0 x2 u4 u5 u2 m9 m6 hg ie high.eq wax0 wax1 y6 q6 y9
       ·exact FQ.g17 _k17 6 x4 x5 x1 x2 x3 u4 u5 u2 m6 m8 hg high.eq wax0 wax1 y6 q6 o0
      ·exact FQ.g17 _k17 7 x4 x5 x0 x2 u4 u5 u2 m9 um hg ie high.eq wax0 wax1 y6 q1 y5
   ·rcases h.mains60 high with ⟨q3,y1⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩|⟨q3,y1,y6,y8,o6⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exact False.elim (FQ.f1 _k0 0 q3 q0)
     ·rcases fee73 with ⟨q6,q1,y5,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with q5|q5
       ·rcases splitGap53 h.modT (by decide) (87) with q2|q2
        ·rcases step53 r (170) with y3|y3
         ·exact False.elim (FQ.f6 _k4 1 x2 x3 x8 hg ie lm y3)
         ·exact FQ.g17 _k17 8 x4 x9 x2 x3 u2 av lm high.eq q8 wax0 wax1 q7 y5 q5 q2 y3
        ·rcases step53 p (283) with y3|y3
         ·rcases step53 r (170) with o2|o2
          ·exact False.elim (FQ.f6 _k4 1 x2 x3 x8 hg ie lm o2)
          ·rcases h.uCases with o4|⟨o4,w9,w6,m1,m2⟩
           ·rcases step53 T (355) with t0|t0
            ·rcases splitGap53 h.modT (by decide) (88) with o9|o9
             ·exact False.elim (FQ.f11 _k9 0 x2 un ie lm high.eq q8 wax0 q7 q5 y3 o2 o9)
             ·exact False.elim (FQ.f2 _k1 4 un t0 o9)
            ·rcases step53 k (212) with o9|o9
             ·exact False.elim (FQ.f8 _k6 7 x2 x3 ie lm high.eq q8 wax0 o9)
             ·rcases step53 i (0) with t3|t3
              ·exact False.elim (FQ.f8 _k6 8 m8 high.eq high.w5 q8 wax0 q5 y3 o9 t3)
              ·exact FQ.g17 _k17 9 x4 x9 x2 u2 m8 ie high.eq q8 wax0 wax1 q7 y5 o2 o4 o9 t3
           ·exact False.elim (FQ.f6 _k4 2 x1 x2 x3 hg lm q5 w6)
         ·rcases step53 r (170) with o2|o2
          ·exact False.elim (FQ.f6 _k4 1 x2 x3 x8 hg ie lm o2)
          ·rcases h.uCases with o4|⟨o4,w9,w6,m1,m2⟩
           ·rcases step53 T (352) with t0|t0
            ·rcases step53 p (286) with o9|o9
             ·rcases step53 i (0) with t3|t3
              ·exact False.elim (FQ.f8 _k6 9 m8 high.eq high.w5 q8 wax0 q5 o2 o9 t3)
              ·rcases step53 k (212) with w3|w3
               ·exact False.elim (FQ.f8 _k6 7 x2 x3 ie lm high.eq q8 wax0 w3)
               ·exact False.elim (FQ.f10 _k8 0 x1 un high.eq q8 wax0 q7 q5 t0 o9 t3 w3)
             ·rcases step53 i (0) with t3|t3
              ·exact FQ.g17 _k17 10 x4 x9 x2 u2 m8 lm high.eq q8 wax0 wax1 y5 q5 q2 o2 o4 t3
              ·exact FQ.g17 _k17 11 x4 x9 x2 u2 ie lm high.eq q8 wax0 wax1 y5 q2 o2 o4 o9 t3
            ·rcases step53 i (0) with o9|o9
             ·exact FQ.g17 _k17 12 x4 x9 x2 u2 m8 lm high.eq q8 wax0 wax1 y5 q5 o2 o4 t0 o9
             ·exact FQ.g17 _k17 13 x4 x9 x2 u2 ie lm high.eq q8 wax0 wax1 y5 y3 o2 o4 t0 o9
           ·exact False.elim (FQ.f6 _k4 2 x1 x2 x3 hg lm q5 w6)
       ·rcases h.uCases with q2|⟨q2,o1,t6,w0,w7⟩
        ·rcases step53 p (304) with y3|y3
         ·rcases step53 T (340) with o2|o2
          ·rcases step53 k (213) with o4|o4
           ·exact False.elim (FQ.f11 _k9 1 x2 un ie lm high.eq high.w5 q8 wax0 q7 y3 o2 o4)
           ·exact FQ.g17 _k17 14 x4 x9 x2 u2 m8 ie high.eq q8 wax0 wax1 q7 y5 q2 y3 o2 o4
          ·rcases step53 k (213) with o4|o4
           ·exact FQ.g17 _k17 15 x4 x9 x2 u2 m8 ie high.eq high.w5 q8 wax0 wax1 q7 y5 q5 q2 o4
           ·exact FQ.g17 _k18 0 x4 x9 x2 u2 m8 ie high.eq q8 wax0 wax1 q7 y5 q5 q2 y3 o4
         ·rcases step53 k (213) with o2|o2
          ·exact FQ.g17 _k18 1 x4 x9 x2 u2 ie high.eq high.w5 q8 wax0 wax1 q7 y5 q5 q2 y3 o2
          ·exact FQ.g17 _k18 2 x4 x9 x0 x6 x2 u2 m8 high.eq q8 wax0 wax1 q7 y5 q5 q2 o2
        ·rcases step53 k (213) with y3|y3
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o2|o2
          ·exact False.elim (FQ.f9 _k7 3 x2 ay ie lm high.eq q8 wax0 q5 y3 o2)
          ·rcases step53 r (172) with o4|o4
           ·exact False.elim (FQ.f7 _k5 0 x2 ya hg ie lm q5 o2 o4)
           ·exact FQ.g17 _k18 3 x4 x9 x2 u2 m8 um ie high.eq high.w5 q8 wax0 wax1 q7 y5 y3 o4
         ·exact FQ.g17 _k18 4 x4 x9 x0 x6 x2 u2 m8 um high.eq q8 wax0 wax1 q7 y5 t6 y3
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with q6|q6
      ·exact False.elim (FQ.f6 _k4 3 x1 x2 x3 x8 hg lm q6)
      ·rcases step53 r (170) with q5|q5
       ·exact False.elim (FQ.f5 _k3 0 x8 hg high.eq y1 q6 q5)
       ·rcases step53 p (825) with q2|q2
        ·rcases splitGap53 h.q.hp (by decide) (85) with y3|y3
         ·rcases step53 p (798) with o2|o2
          ·exact False.elim (FQ.f9 _k7 4 x1 x2 x3 high.eq q8 wax0 y1 y8 y3 o2)
          ·rcases step53 k (213) with o4|o4
           ·exact FQ.g17 _k18 5 x4 x9 x2 u2 ut high.eq q8 wax0 wax1 q3 y6 y4 q5 y3 o2 o4
           ·exact FQ.g17 _k18 6 x4 x9 x2 x8 u2 ut q8 wax1 q3 y8 q0 y4 q5 q2 y3 o4
         ·exact FQ.g17 _k18 7 x4 x9 x0 x6 x2 u2 ut high.eq q8 wax0 wax1 q3 y1 y8 y4 y3
        ·rcases splitGap53 h.q.hp (by decide) (85) with y3|y3
         ·exact FQ.g17 _k18 8 x9 x2 u2 ut cm high.eq q8 wax0 wax1 q3 y6 y8 y4 q5 q2 y3
         ·exact FQ.g17 _k18 9 x4 x9 x0 x6 x2 u2 ut high.eq q8 wax0 wax1 q3 y1 y4 q2 y3
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·rcases h.vCases with q6|⟨q6,q1,y5,o8,t5,t8⟩
      ·rcases step53 i (0) with q5|q5
       ·exact FQ.g17 _k18 10 x4 x9 x8 u2 ut lm high.eq q8 wax0 wax1 q3 y1 y8 y4 q6 q5
       ·exact False.elim (FQ.f3 _k2 4 x1 y1 q6 q5)
      ·exact False.elim (FQ.f6 _k4 4 x1 x6 high.w2 y6 q6 q1)
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·exact FQ.g17 _k18 11 x4 x9 x0 x2 u2 ut ie lm high.eq q8 wax0 wax1 q3 y1 y8 y4
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·exact FQ.g17 _k18 11 x4 x9 x0 x2 u2 ut ie lm high.eq q8 wax0 wax1 q3 y1 y8 y4
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,y1⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩|⟨q3,y1,y6,y8,o6⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k0 0 q3 q0)
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g17 _k18 12 x4 x5 x9 x0 x2 u2 m8 av ie lm high.eq high.w2 q8 wax0 q7 q1
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k18 13 x4 x5 x9 x2 x3 u2 ut ie high.eq high.w2 q8 wax0 q3 y6 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k18 14 x4 x5 x9 x1 u2 ut ie lm high.eq high.w2 q8 wax0 q3 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k18 15 x4 x5 x9 x0 x2 u2 ut ie lm high.eq q8 wax0 q3 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k18 15 x4 x5 x9 x0 x2 u2 ut ie lm high.eq q8 wax0 q3 y1 y8 q7
    ·rcases h.mains60 high with ⟨q3,y1⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩|⟨q3,y1,y6,y8,o6⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k0 0 q3 q0)
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g17 _k19 0 x4 x5 x9 x0 x2 u2 m8 av ie lm high.eq high.w2 q8 ge8 q7 q1
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k19 1 x4 x5 x9 x2 x3 u2 ut ie high.eq high.w2 q8 ge8 q3 y6 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k19 2 x4 x5 x9 x1 u2 ut ie lm high.eq high.w2 q8 ge8 q3 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k19 3 x4 x5 x9 x0 x2 u2 ut ie lm high.eq q8 ge8 q3 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k19 3 x4 x5 x9 x0 x2 u2 ut ie lm high.eq q8 ge8 q3 y1 y8 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k19 4 x5 x9 x0 x2 x8 u4 u5 u2 m9 m6 av ie lm high.eq q8 o3 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k19 5 x5 x9 x0 x2 x8 u4 u5 u2 m9 m6 av ie lm high.eq q8 o3 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k19 6 x5 x9 x0 x2 x8 u4 u5 u2 m9 m6 av ie lm high.eq q8 o3 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x419
section ProofsLocalPay71PriceProofG25663x145
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F662_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def iD:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def iE:=m 4 (a (s v3 v4) v7)
def iF:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def iG:=a (a (a (a (a (a (a (m 29193516806 (s v0 v1)) (m 26897773430 v1)) (m (-29999997000) v2)) (m 5606015307 v3)) (m 18855862764 (s v4 v5))) (m (-24461862071) v6)) (m (-4393040352) (s v7 v5))) (m 601955569 v8)
def iH:=s (m 8 v3) (m 4 v7)
def iI:=m 2 (k 256)
def iJ:=a (a iD (k 21)) (m 15 v15)
def iK:=a (a iD (k 31)) (m 15 v15)
def iL:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def iM:=m 4 (a (s v4 v7) v5)
def iN:=m 3 (k 256)
def iO:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def iP:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def iQ:=s (a (m 3 v6) v2) (m 2 v0)
def iR:=s (s (s (a (m 5 (a (a iH v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def iS:=m (-2) (k 256)
def iT:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def iU:=m 4 (a (s v0 v1) v2)
def iV:=s (m 4 v11) (m 2 (a v4 v0))
def iW:=m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))
def iX:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def iY:=m (-6) (k 256)
def iZ:=m (-3) (k 256)
def j0:=m 2 v11
def j1:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def gl:=L (k 2) v0
def fo:=L v0 z0
def h7:=L iI v0
def hJ:=E v0 (k 256)
def fD:=L (k 256) v0
def fH:=L (m 4 v0) v1
def i0:=L v1 (k 256)
def ia:=L v1 iI
def im:=L v1 iN
def iz:=L (k 2) v1
def gR:=L (s v1 (m 2 v0)) (m 4 z0)
def gT:=L (a (s v0 (m 2 v1)) z1) v2
def gV:=L v2 (s v0 (m 2 v1))
def gY:=L iI iU
def gZ:=L iU (k 256)
def gp:=E iU iI
def gq:=L iN iU
def ct:=L v0 z1
def h1:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def gv:=L v1 z0
def h8:=L (a z0 z1) v2
def hb:=L v1 v2
def hg:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def gD:=L v3 z0
def ho:=L (a z0 z1) v1
def f:=L z0 v0
def gI:=L (k 256) v1
def hB:=E v2 (s (a (m 2 v1) v0) v3)
def hH:=L z0 (s (a (s (m 2 v3) v2) v4) v0)
def hI:=L (m 2 (a (k 84) z1)) (s v3 v4)
def hK:=L v3 (k 170)
def hL:=E v2 (s (a (m 2 v1) v3) v4)
def hM:=E (m 4 (a (s v5 v4) v2)) iN
def hN:=E v3 z1
def hO:=L (k 4) (s (m 2 v5) v2)
def hP:=L (s v4 v0) (m 2 (k 115))
def U:=L z0 v1
def cP:=L (a v2 v1) z1
def cj:=L z0 v3
def gO:=L (k 256) v4
def hQ:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def hR:=L (s v5 v0) (m 2 (k 84))
def hS:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def hT:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def hU:=E v4 z1
def hV:=E v5 z1
def fE:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fF:=L (s (m 2 v5) (m 2 v2)) v6
def fG:=L v5 (a v7 v2)
def hW:=E iM (k 256)
def fI:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def hX:=E iM iI
def hY:=L iN iM
def fJ:=L (a v1 v0) z1
def e:=L z0 v2
def fK:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def e8:=L (k 256) v6
def gP:=L (a v7 z1) v5
def fL:=E v5 (s (a (m 2 v6) v2) v7)
def hZ:=E iM (m 0 (k 256))
def i1:=E iM (m 1 (k 256))
def i2:=E iM (m 5 (k 256))
def i3:=L v4 (k 165)
def i4:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def i5:=E v5 (s (a (m 2 v1) v2) v0)
def i6:=E v1 (k 256)
def i7:=E (m 4 (a (s v6 v0) v5)) (m 6 (k 256))
def i8:=L (k 2) (s (a (m 3 v4) v7) (m 2 v3))
def gQ:=L v7 z0
def i9:=L v6 (k 213)
def B:=L z0 v4
def ib:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def ic:=L (k 256) v7
def ie:=E v6 (s (a (m 2 v7) v3) v8)
def ig:=E (m 4 (a (s v5 v8) v6)) iN
def ih:=L (s v8 v0) (m 2 (k 114))
def ii:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def ij:=L (a v3 v0) v7
def ik:=E v5 (s (a (m 2 v6) v1) v8)
def il:=E (m 4 (a (s v4 v8) v5)) iN
def io:=L v8 (k 230)
def ip:=L (m 2 (a (k 114) z1)) (s v8 v7)
def iq:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def ir:=E v6 (s (a (m 2 v4) v2) v8)
def it:=E (m 4 (a (s v5 v8) v6)) (m 5 (k 256))
def iu:=L (s v8 v0) (m 2 (k 89))
def iv:=E v3 (s (a (m 2 v4) v5) v6)
def iw:=E v4 (k 256)
def ix:=E (m 4 (a (s v7 v6) v3)) (m 6 (k 256))
def iy:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def iA:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def iB:=L (s v6 v0) (m 2 (k 85))
def iC:=L v8 (k 798)
def g:=T (a (a (a (a (a (a iG (m 545120589 v9)) (m 1217960179 v10)) (m 100 v11)) (m 1024314306 v12)) (m 56661004 v13)) (m 928193603 v14)) z0
def b:=L z0 v8
def e9:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def c:=L v1 v0
def l:=L z0 v11
def M:=L z0 v9
def I:=L z0 v10
def be:=L z0 v5
def cN:=L (a v6 v5) (a v4 v0)
def b3:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def q:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def gm:=E (a (s v3 v4) v7) z0
def i:=L z0 v12
def bj:=L z0 v13
def gS:=L z0 v14
def bb:=L (k 256) v11
def bn:=L (m 0 (k 256)) v14
def h:=L (n (k 256)) v12
def d:=L (m 2 v5) v10
def bg:=L (a v2 v5) z1
def d6:=L v5 (a v3 v0)
def bc:=L (a (a v6 v0) v2) z1
def fp:=L (m 2 v2) (a v3 v0)
def fq:=L z0 (a (a v3 v7) v0)
def gn:=L iE (n (k 256))
def fr:=L (m 3 iE) v13
def gU:=L iS v14
def gW:=L iE iS
def gX:=L (a iY (m 1 iE)) v14
def dL:=L (a (a (s (s iH (k 34)) (m 31 v0)) v15) v6) v9
def ce:=L (m 2 v5) (a v4 v0)
def co:=L (s (m 2 v7) (m 2 v0)) v15
def bD:=L v7 (a v4 v0)
def r:=E iE (k 256)
def D:=L (m (-4) (k 256)) v13
def cp:=L (s (a (a (s (m 5 (a (a iH v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def A:=L iZ v14
def bw:=L (s (a (s (m 5 (a (a iH v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def N:=L v6 z1
def b4:=L v15 (a (a (m 2 v4) v0) z1)
def dM:=L v3 (s v15 (m 2 v7))
def b0:=L z0 v6
def t:=L v10 z0
def cE:=L (a v4 (m 2 v7)) (m 2 v15)
def dN:=L (s iF (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bE:=L v15 z1
def fs:=L z0 (a iJ j1)
def d7:=L z0 (a iJ iW)
def cF:=L z0 (a iJ iX)
def b9:=L (a v0 v2) z1
def cG:=L z0 (a iJ iT)
def ft:=L z0 (a (m 6 iJ) iO)
def go:=L z0 (a (m 12 iJ) iP)
def bL:=L (s iF (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dO:=L z0 (a iK j1)
def cq:=L v6 z0
def dP:=L z0 (a iK iX)
def dQ:=L z0 (a iK iT)
def dR:=L z0 (a (m 6 iK) iO)
def dS:=L z0 (a (m 12 iK) iP)
def d8:=L v15 (m 2 v4)
def h0:=L z0 (a iK iW)
def bV:=L v6 v4
def dT:=L (s iF (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def bN:=L (s iF (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def bW:=L (s iF (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cf:=E iE iI
def cr:=L (m (-8) (k 256)) v13
def bk:=L iY v14
def cg:=L iN iE
def cs:=L (m (-12) (k 256)) v13
def j:=T (a (a (a (a (a (a (a (a iG (m 22025958712 v6)) (m 545120589 v9)) (m 1217960179 v10)) (m (-10176361884) v11)) (m 100 v12)) (m 1024314306 v13)) (m 56661004 v14)) (m 928193603 v15)) z0
def V:=L (n (k 256)) v13
def W:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bx:=L (s v11 (k 256)) v8
def gr:=L (a (m (-12) (k 256)) (m 3 iE)) v14
def d9:=L (s j0 v0) v4
def gs:=L (a iY (m 1 iE)) v15
def bf:=L (a v0 v2) v6
def bF:=L (m (-12) (k 256)) v14
def bh:=L iY v15
def cu:=L iI v11
def cv:=E v8 v11
def da:=E v11 iN
def db:=L j0 (m 3 v8)
def fu:=L (m 4 (k 256)) v11
def fv:=L (m 4 (k 256)) v8
def h2:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dU:=L v11 v4
def dV:=L (a (k 256) v6) v4
def h3:=L iI iE
def gu:=L (s (m 3 iE) (m 15 (k 256))) v14
def bz:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def dW:=L (m 2 v2) v4
def bd:=E v11 (k 256)
def h4:=L (m 4 (k 256)) v13
def dX:=L (m 9 (k 256)) v14
def gw:=L (m 6 (k 256)) v15
def fw:=E iE iN
def dc:=L (m (-4) (k 256)) v15
def h5:=L (a (k 230) z1) v4
def bA:=L v2 z0
def cw:=L v5 z0
def cH:=E iE (m 5 (k 256))
def bO:=L (m 0 (k 256)) v15
def dY:=L (m 2 (a (k 89) z1)) (s v4 v6)
def h6:=L (m 4 (a z0 z1)) (s v10 (m 2 v5))
def bl:=L z0 v16
def b7:=L (a v2 (m 3 v5)) v16
def h9:=L iE z0
def dd:=L (a j0 v16) (a v7 v4)
def bX:=L (a (a (s (s iH (k 34)) (m 31 v0)) v16) v6) v9
def fx:=L v7 v4
def ha:=L (m 5 (k 256)) iE
def bY:=L (m (-4) (k 256)) v14
def de:=L (m 7 (k 256)) iE
def gx:=L (m (-5) (k 256)) v14
def df:=L iV v16
def hc:=L v16 (k 256)
def dZ:=L iI v13
def gy:=L iI v14
def hd:=L v16 iI
def gz:=L v16 (s (m 4 v11) (k 256))
def cI:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def he:=L (a v4 z1) v7
def b1:=E v7 (s (a j0 v16) v4)
def hf:=L (m (-9) (k 256)) v14
def gA:=L v5 z1
def gB:=L (k 2) v10
def gC:=L (k 3) v16
def fy:=E v2 z1
def fz:=E v16 z1
def hh:=L (m 2 (a (k 115) z1)) (s v4 v6)
def hi:=E iE (m 4 (k 256))
def bP:=L iS v15
def hj:=L (a (k 165) z1) v3
def hk:=L (a z0 z1) v0
def hl:=L v16 z1
def hm:=L (k 2) v16
def hn:=L iL iQ
def bB:=G (m 2 (s (m 3 v4) j0)) (a (m 3 (s v16 v0)) v6)
def bQ:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ch:=E iE (m 6 (k 256))
def e0:=L (s (a (a (s (m 5 (a (a iH v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def ci:=L iZ v15
def dg:=L iQ iL
def gE:=L (a (k 170) z1) v4
def fA:=L (s v4 v6) (m 2 (k 85))
def hp:=L (a (k 798) z1) v9
def hq:=L v3 (k 213)
def cJ:=L (s iR (m 20 iL)) (m 2 v9)
def hr:=L v9 (k 825)
def gF:=L (a (k 213) z1) v3
def dh:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def gG:=L (m 2 (a (k 85) z1)) (s v4 v6)
def gH:=L (a (k 825) z1) v9
def e1:=L (s iR (m 20 iQ)) (m 2 v9)
def e2:=L iL z0
def e3:=L (s (s (a (m 5 (a (a iH v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def e4:=L (m (-8) (k 256)) v14
def fB:=L (k 2) iQ
def e5:=L (m 8 (k 256)) iE
def cO:=E v11 iI
def hs:=L iE (m 9 (k 256))
def ht:=E iE (m 10 (k 256))
def e6:=L (m 11 (k 256)) iE
def hu:=L iE (m 15 (k 256))
def hv:=E iE (m 16 (k 256))
def hw:=L (m 17 (k 256)) iE
def cx:=L (m 4 (s (s (a v16 j0) v7) v4)) v17
def hx:=L v17 (k 256)
def hy:=L v17 iI
def hz:=L v17 iN
def di:=L (s v17 (k 256)) v13
def hA:=L (s v16 (k 256)) v13
def gJ:=L (a iS (m 2 v16)) v15
def e7:=L (a iZ (m 3 v17)) v14
def gK:=L iV v17
def hC:=L (m 4 v11) v13
def hD:=L (m 4 v11) v16
def gL:=L (a iS (m 2 v17)) v15
def gM:=L (a iZ (m 3 v18)) v14
def hE:=L (m 4 (s (s (a v16 j0) v7) v4)) v18
def hF:=L (s v18 (k 256)) v13
def fC:=L iV v18
def gN:=L (a iS (m 2 v18)) v15
def hG:=L v18 (s (m 4 v11) (k 256))
def o:Int:=400
def w:Int:=226644016
def x:Int:=3712774412
def y:Int:=4097257224
def z:Int:=2407822276
def J:Int:=9182973504
def b2:Int:=1090241178
def b5:Int:=2180482356
def b6:Int:=24053804108
def b8:Int:=28925644824
def ba:Int:=4871840716
def bi:=-16508427087
def bm:Int:=57851289648
def bo:Int:=10902493732
def bp:Int:=1133220080
def bq:Int:=12039111380
def br:Int:=18563872060
def bs:Int:=2000
def bt:Int:=20486286120
def bu:=-82542135435
def bv:Int:=45914867520
def bC:Int:=2048628612
def bG:Int:=113322008
def bH:Int:=1203911138
def bI:Int:=1856387206
def bJ:Int:=679932048
def bK:Int:=9743613436
def bM:Int:=48107608216
def bR:Int:=11138323236
def bS:Int:=1200
def bT:Int:=12291771672
def bU:Int:=2435920358
def bZ:Int:=120269020540
def ca:Int:=1217960179
def cb:Int:=144628224120
def cc:Int:=34067826272
def cd:Int:=545120589
def ck:Int:=1060021799
def cl:Int:=10902411780
def cm:Int:=16508427087
def cn:Int:=36046466088
def cy:Int:=105410693316
def cz:Int:=19283763216
def cA:Int:=23426255100
def cB:Int:=7120821264
def cC:Int:=9558763152
def cD:Int:=962522177
def cK:Int:=14615522148
def cL:Int:=32707235340
def cM:Int:=6541447068
def cQ:Int:=1024314306
def cR:Int:=10677504579
def cS:Int:=14241642528
def cT:Int:=16353617670
def cU:Int:=17795840965
def cV:Int:=181706863
def cW:Int:=18385773480
def cX:Int:=20901467439
def cY:Int:=27568746984
def cZ:Int:=42710018316
def d0:Int:=44714589096
def d1:Int:=56661004
def d2:Int:=601955569
def d3:Int:=61801046196
def d4:Int:=7223466828
def d5:Int:=928193603
def dj:=-2407822276
def dk:Int:=1014528555
def dl:Int:=102431430600
def dm:Int:=11212030614
def dn:Int:=13332074212
def dp:Int:=2029057110
def dq:Int:=2295743376
def dr:Int:=229574337600
def ds:Int:=24535074555
def dt:Int:=309004821220
def du:Int:=3270723534
def dv:Int:=36351728988
def dw:Int:=3653880537
def dx:Int:=39996222636
def dy:Int:=4149100708
def dz:Int:=4591486752
def dA:Int:=4871806718
def dB:Int:=5606015307
def dC:Int:=5666100400
def dD:Int:=60195556900
def dE:Int:=71183363860
def dF:Int:=7268274520
def dG:Int:=72703457976
def dH:Int:=79919068804
def dI:Int:=8178358185
def dJ:Int:=86948265688
def dK:Int:=92819360300
def ea:=-128130054948
def eb:=-181592697957
def ec:Int:=0xf05111eada
def ed:Int:=0xfefabb0317
def ee:Int:=100244909124
def ef:Int:=101012708544
def eg:Int:=10902557732
def eh:Int:=110625945048
def ei:Int:=11244948604
def ej:Int:=11590895325
def ek:Int:=11672153727
def el:Int:=117933406846
def em:Int:=129957321804
def en:Int:=135179767172
def eo:Int:=14462822412
def ep:Int:=14504598124
def er:Int:=1635361767
def es:Int:=16356716370
def et:Int:=170214720148
def eu:Int:=18009702440
def ev:Int:=18023233044
def ew:Int:=180920698564
def ey:Int:=18932608024
def ez:Int:=20645988208
def eA:Int:=206871630084
def eB:Int:=20910799575
def eC:Int:=213624953222
def eD:Int:=22181032084
def eE:Int:=23121409076
def eF:Int:=23953527912
def eG:Int:=247940284608
def eH:Int:=2493084176
def eI:Int:=25988098779
def eJ:Int:=264591845188
def eK:Int:=26486045036
def eL:Int:=2683794220
def eM:Int:=27548920512
def eN:Int:=2797240364
def eO:Int:=2919143478800
def eP:Int:=30969276748
def eQ:Int:=318182093064
def eR:Int:=32884924833
def eS:Int:=33335845576
def eT:Int:=363413726
def eU:Int:=367726083454
def eV:Int:=39631866477
def eW:Int:=396511126968
def eX:Int:=40840518532
def eY:Int:=41802934878
def eZ:Int:=4410200752
def f0:Int:=445707207700
def f1:Int:=45069829464
def f2:Int:=47122411372
def f3:Int:=50214732148
def f4:Int:=50791606424
def f5:Int:=5129894556
def f6:Int:=5451195646
def f7:Int:=54512263780
def f8:Int:=55691616180
def f9:Int:=56835378060
def fa:Int:=6119388432
def fb:Int:=61590262424
def fc:Int:=66162010908
def fd:Int:=7052323072
def fe:Int:=7599869266
def ff:Int:=77338561464
def fg:Int:=79550176608
def fh:Int:=80022446732
def fi:Int:=8194514448
def fj:Int:=8721929424
def fk:Int:=87220195712
def fl:Int:=8790290686
def fm:Int:=959487439942
def fM:=-16887878633
def fN:=-19710661451
def fO:=-247626406305
def fP:=-33016854174
def fQ:=-5606015307
def fR:=-62982073061
def fS:Int:=0xea781c9586
def fT:Int:=116249485180
def fU:Int:=1197676395600
def fV:Int:=119999988000
def fW:Int:=121796017900
def fX:Int:=128100121484
def fY:Int:=137744602560
def fZ:Int:=143158960142
def g0:Int:=145094461848
def g1:Int:=1454069159520
def g2:Int:=150816469058
def g3:Int:=1608571775010
def g4:Int:=170360003175
def g5:Int:=180232330440
def g6:Int:=181547108420
def g7:Int:=183659470080
def g8:Int:=221658948735
def g9:Int:=2808724921992
def ga:Int:=284832850560
def gb:Int:=356041063200
def gc:Int:=360807061620
def gd:Int:=363517289880
def gf:Int:=433884672360
def gg:Int:=532187859177
def gh:Int:=720929321760
def gi:Int:=722024119420
def gj:Int:=901161652200
def gk:Int:=958141116480
@[reducible] def c0:List FQ.C:=[p [gl,fo] [1,1],p [fo,gl] [1,1],p [h7,hJ] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fD,fH,i0] [4,1,1],p [fD,fH,ia] [4,1,1],p [fD,fH,im] [4,1,1],p [fo,iz,gR] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [gT,gV] [1,1],p [gY,gZ] [1,1],p [gp,gq] [1,1],p [gq,gp] [1,1],p [ct,h1,gv,h8] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [ct,hb,hg,gD,ho] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [f,gI,hB,hH,hI,hK] [2,2,-1,1,1,4]]
@[reducible] def c5:List FQ.C:=[p [ct,gI,hL,hM,hN,hO,hP] [10,12,-6,1,-6,2,10],p [ct,U,cP,cj,gO,hQ,hR] [5,3,3,3,4,1,6],p [ct,U,hS,hT,hU,hV] [2,1,1,1,-3,1]]
@[reducible] def c6:List FQ.C:=[p [f,U,cP,cj,fE,fF,fG,hW,fI] [1,51,43,2,2,1,4,-1,1],p [f,U,cP,cj,fE,fF,fG,hX,fI] [1,51,43,2,2,1,4,-1,1],p [f,U,cP,cj,fE,fF,fG,hY,fI] [1,51,43,2,2,1,4,1,1],p [f,fJ,e,cj,fK,e8,gP,fL,hZ] [14,6,1,2,2,2,5,-1,1],p [f,fJ,e,cj,fK,e8,gP,fL,i1] [14,6,1,2,2,2,5,-1,1],p [f,fJ,e,cj,fK,e8,fL,i2,i3] [56,24,4,8,8,8,-4,-1,20],p [i4,i5,i6,i7,i8,gQ,gD,i9] [12,36,24,-9,4,4,28,36]]
@[reducible] def c7:List FQ.C:=[p [ct,U,cP,cj,B,ib,ic,ie,ig,ih] [10,14,6,6,2,2,12,-6,1,10],p [f,U,e,ii,e8,ij,ik,il,io,ip] [14,6,2,2,12,6,-6,1,16,6],p [ct,U,e,cj,gO,iq,ir,it,iu,gQ] [8,8,4,4,12,2,-6,1,10,8],p [ct,U,cP,iv,iw,ix,iy,iA,iB,iC] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c8:List FQ.C:=[p [g,b,f,e9,c,l,M,I,be,cN,b3,q,gm,i,bj,gS] [1,d2,7436854200,3200,dq,100,cd,ca,5000965241,9461863571,5000962041,9999036459,-5606002507,cQ,d1,d5],p [g,b,f,e9,c,M,I,be,cN,b3,q,gm,i,bj,bb,bn] [1,d2,7436854200,3200,dq,cd,ca,5000965241,9461863571,5000962041,9999036459,-5606002507,cQ,d1,100,d5],p [g,b,h,f,c,l,M,d,bg,d6,bc,fp,fq,gn,fr,gU] [1,d2,cQ,26897757430,dq,100,cd,ca,3197942573,8828959481,24461862071,1170096178,eo,4543982679,d1,d5],p [g,b,h,f,c,M,d,bg,d6,bc,fp,fq,gn,fr,bb,bn] [1,d2,cQ,26897757430,dq,cd,ca,3197942573,8828959481,24461862071,1170096178,eo,4543982679,d1,100,d5],p [g,b,h,f,c,l,M,d,bg,d6,bc,fp,fq,fr,gW,gX] [1,d2,cQ,26897757430,dq,100,cd,ca,3197942573,8828959481,24461862071,1170096178,eo,d1,3615789076,d5]]
@[reducible] def c9:List FQ.C:=[p [g,b,h,e,B,c,l,dL,ce,b3,q,co,bD,r,D,cp,A] [4,z,y,fb,eB,J,o,cD,ej,ei,fg,fd,eP,fN,w,ca,x],p [g,b,h,e,B,c,dL,ce,b3,q,co,bD,r,D,cp,bb,bn] [4,z,y,fb,eB,J,cD,ej,ei,fg,fd,eP,fN,w,ca,o,x],p [g,b,h,e,B,c,l,ce,b3,q,co,bD,r,D,bw,cp,A] [12,d4,bT,ew,eV,eM,bS,ek,f9,eC,cL,el,fR,bJ,cD,dw,bR],p [g,b,h,e,B,c,ce,b3,q,co,bD,r,D,bw,cp,bb,bn] [12,d4,bT,ew,eV,eM,ek,f9,eC,cL,el,fR,bJ,cD,dw,bS,bR],p [g,b,h,N,f,c,l,b4,I,be,bc,b3,r,D,bw,dM,A] [2,bH,bC,f5,fe,dz,200,dv,bU,cB,eF,ev,fM,bG,eT,eY,bI],p [g,b,h,N,f,c,b4,I,be,bc,b3,r,D,bw,dM,bb,bn] [2,bH,bC,f5,fe,dz,dv,bU,cB,eF,ev,fM,bG,eT,eY,200,bI],p [g,b,h,b0,e,B,c,l,d,q,r,D,t,cE,dN,A,bE] [4,z,y,13014368970,69016411168,36046589016,J,o,b8,105410611364,bi,w,b6,40976,b2,x,bo],p [g,b,h,b0,e,B,c,l,b4,d,bc,q,r,D,t,A,fs] [4,z,y,72977797664,dH,cS,J,o,cl,b8,bo,cy,bi,w,b6,x,b2],p [g,b,h,e,B,c,l,b4,I,d,b3,q,r,D,A,d7,cF] [20,bq,bt,51402189440,109024028040,bv,bs,109024527560,5451750520,18907453060,125720771060,199980293660,bu,bp,br,2725623433,2725582457],p [g,b,h,b0,e,b9,B,c,l,d,q,r,D,t,cE,A,cG] [4,z,y,29368068592,36309421684,bo,19692848418,J,o,b8,dG,bi,w,b6,cT,x,b2],p [g,b,h,b0,e,b9,B,c,l,b4,d,q,r,D,t,A,ft] [4,z,y,294970512,ep,bo,cn,J,o,dF,b8,d3,bi,w,b6,x,cV],p [g,b,h,b0,e,b9,B,c,l,b4,d,q,r,D,t,A,go] [8,4815644552,fi,15126490064,58082294328,21804987464,72092932176,18365947008,800,dF,bm,138138641432,fP,453288032,bM,7425548824,cV],p [g,b,h,b0,e,b9,B,c,b4,d,q,r,D,t,dN,bb,bn] [4,z,y,13014450922,dH,bo,cS,J,cl,b8,cy,bi,w,b6,b2,o,x],p [g,b,h,b0,B,c,l,d,q,bD,r,D,t,bL,A,dO,bE] [20,bq,bt,137834518560,180233149960,bv,bs,cb,354511926460,172540720600,bu,bp,bZ,10244,br,f6,f7],p [g,b,h,b0,b9,B,c,l,b4,d,q,bD,r,D,t,A,fs] [4,z,y,22115769530,bo,cS,J,o,cl,b8,65451158914,39959534402,bi,w,b6,x,b2],p [g,b,h,B,c,l,b4,d,b3,q,r,D,t,A,cq,d7,cF] [20,bq,bt,134725122760,bv,bs,109024527560,44608547780,100019676340,199980293660,bu,bp,20249344200,br,25701094720,2725623433,2725582457]]
@[reducible] def c10:List FQ.C:=[p [g,b,h,e,b9,B,c,l,d,q,r,D,t,bL,A,cq,cG] [4,z,y,3602186344,81952,46948877868,J,o,b8,d3,bi,w,b6,cd,x,6064769693,cd],p [g,b,h,e,B,c,l,d,q,r,D,t,bL,A,cq,dP,bE] [20,bq,bt,eu,289257062880,bv,bs,cb,dt,bu,bp,bZ,10244,br,16696499600,f6,f7],p [g,b,h,b0,e,b9,B,c,l,b4,d,q,r,D,t,A,fs] [4,z,y,62075303932,dH,bo,cS,J,o,cl,b8,cy,bi,w,b6,x,b2],p [g,b,h,b9,B,c,l,b4,d,q,r,D,t,A,cq,d7,cF] [100,dD,dl,200039352680,973684642820,dr,10000,345083285120,723141120600,1399980173660,-412710677175,dC,601345102700,dK,228525149940,3626149531,23629879919],p [g,b,h,e,b9,B,c,l,d,q,r,D,t,bL,A,cq,dQ] [4,z,y,3602186344,81952,46948877868,J,o,b8,d3,bi,w,b6,cd,x,6064769693,cd],p [g,b,h,B,c,l,d,b3,q,r,D,t,bL,A,cq,dR,bE] [20,bq,bt,273102549580,bv,bs,136860165660,7768058460,292231911540,bu,bp,112500962080,419332986,br,19411509690,838645484,46125808940],p [g,b,h,e,B,c,l,d,q,r,D,t,bL,A,cq,dS,bE] [140,84273779660,143404002840,126067917080,1915775527240,321404072640,14000,0xebb798f348,2163033748540,-577794948045,7932540560,841883143780,5451267354,129947104420,144131475430,2725597823,272561933540],p [g,b,h,e,b9,B,c,l,b4,d,q,r,D,t,A,cq,cF] [4,z,y,ep,bo,cn,J,o,cl,b8,d3,bi,w,b6,x,3339166748,b2],p [g,b,h,b0,e,B,c,l,d,q,r,D,t,bL,A,d8,dO] [20,bq,bt,310375239160,345081441200,71208622400,bv,bs,cb,527052647060,bu,bp,bZ,10244,br,f7,f6],p [g,b,h,b0,e,c,l,I,be,b3,q,r,D,A,d8,h0,dP] [20,bq,bt,163536291820,378474773080,bv,bs,24359203580,71208622400,180232535320,dt,bu,bp,br,f7,10244,f6],p [g,b,h,e,B,c,l,bV,d,q,r,D,t,bL,A,d8,dQ] [20,bq,bt,eu,204420003065,bv,bs,30324488715,cb,dt,bu,bp,bZ,2725608067,br,307320,2725597823],p [g,b,h,b0,e,c,l,I,be,b3,q,r,D,bL,A,d8,dR] [20,bq,bt,161439422010,361701863400,bv,bs,24359203580,87981532080,188618990160,292231911540,bu,bp,419332986,br,46125808940,838645484],p [g,b,h,b0,e,B,c,l,d,q,r,D,t,cE,A,d8,dS] [8,4815644552,fi,589777120,7203880976,64824575704,18365947008,800,bm,123601928488,fP,453288032,bM,7268356472,7425548824,21804987464,cV],p [g,b,h,N,f,e,c,b4,I,be,b3,q,r,D,bL,bb,bn] [4,z,y,16353553670,10902329828,32085389448,J,cL,ba,bm,bm,18191399076,bi,w,b2,o,x],p [g,b,h,e,B,c,l,d,bc,b3,q,r,D,t,cE,dT,A] [4,z,y,53890003056,eg,J,o,20135354138,bo,fl,dG,bi,w,15263513422,cT,b2,x],p [g,b,h,e,B,c,d,bc,b3,q,r,D,t,cE,dT,bb,bn] [4,z,y,53890003056,eg,J,20135354138,bo,fl,dG,bi,w,15263513422,cT,b2,o,x]]
@[reducible] def c11:List FQ.C:=[p [g,b,h,b0,e,B,c,l,d,q,r,D,t,bN,A,dO,bE] [20,bq,bt,310375674530,345081748520,180233149960,bv,bs,cb,527052851940,bu,bp,bZ,5122,br,5451200768,54512417440],p [g,b,h,b0,e,B,c,l,d,bc,q,r,D,t,bN,A,cG] [44,eK,f1,230379155854,301281932504,eW,ef,4400,eQ,fk,767030802396,eb,eH,eJ,du,eX,fj],p [g,b,h,b0,e,B,c,l,b4,d,bc,q,r,D,t,A,ft] [4,z,y,11197464244,ep,cn,J,o,dF,b8,bo,d3,bi,w,b6,x,cV],p [g,b,h,b0,e,B,c,l,b4,d,bc,q,r,D,t,A,go] [8,4815644552,fi,36931477528,58082294328,72092932176,18365947008,800,dF,bm,21804987464,138138641432,fP,453288032,bM,7425548824,cV],p [g,b,h,e,B,c,l,bV,d,q,r,D,t,bN,A,dP,bE] [20,bq,bt,eu,272560793770,bv,bs,16696371550,cb,dt,bu,bp,bZ,5122,br,5451200768,54512417440],p [g,b,h,e,B,c,l,b4,d,bc,q,r,D,t,A,d7,cF] [60,36117334140,61458858360,28485797260,578513626240,fY,6000,201352811620,gf,125720771060,851382423100,fO,3399660240,gc,f8,1890831746,14462785924],p [g,b,h,b0,e,b9,B,c,l,d,q,r,D,t,bN,A,cG] [44,eK,f1,fZ,301281932504,fk,eW,ef,4400,eQ,767030802396,eb,eH,eJ,du,eX,fj],p [g,b,h,e,b9,B,c,l,d,q,bD,r,D,t,bN,A,dQ] [44,eK,f1,14964012220,fk,eW,ef,4400,eQ,623871842254,fZ,eb,eH,eJ,du,eX,fj],p [g,b,h,B,c,l,bV,d,b3,q,r,D,t,bN,A,dR,bE] [500,300977784500,512157153000,6568715809690,1147871688000,50000,342714527010,3404730822060,210974780940,7289024469060,-2063553385875,28330502000,2795750732560,5451328818,464096801500,21804803072,1308298428320],p [g,b,h,e,b9,B,c,l,d,q,bD,r,D,t,bN,A,cG] [44,eK,f1,14964012220,fk,eW,ef,4400,eQ,623871842254,fZ,eb,eH,eJ,du,eX,fj],p [g,b,h,e,b9,B,c,l,b4,d,q,bD,r,D,t,A,ft] [4,z,y,13914657100,bo,cn,J,o,dF,b8,61506075684,294970512,bi,w,b6,x,cV],p [g,b,h,e,B,c,l,bV,d,q,r,D,t,bN,A,dS,bE] [20,bq,bt,eu,270464178090,bv,bs,10406524510,cb,dt,bu,bp,bZ,419328258,br,419323136,50319186080],p [g,b,h,B,c,l,b4,bV,d,bc,q,r,D,t,A,d7,cF] [100,dD,dl,945198845560,dr,10000,345083285120,28485797260,723141120600,200039352680,1399980173660,-412710677175,dC,601345102700,dK,3626149531,23629879919],p [g,b,h,N,f,c,b4,I,be,bc,b3,r,D,bw,bN,bb,bn] [100,dD,dl,g8,fS,dr,g3,fW,gb,fU,gj,-391528803805,dC,4236374674,cX,10000,dK],p [g,b,h,b0,e,B,c,l,d,q,r,D,t,bW,A,dO,bE] [60,36117334140,61458858360,931126588220,0xf109682400,540699859640,fY,6000,gf,1581158350940,fO,3399660240,gc,20488,f8,16353597182,163537405980],p [g,b,h,b0,e,B,c,l,d,bc,q,r,D,t,bW,A,cG] [20,bq,bt,127761532105,g6,g5,bv,bs,cb,54512468660,gd,bu,bp,bZ,er,br,3815844123]]
@[reducible] def c12:List FQ.C:=[p [g,b,h,e,B,c,l,bV,d,q,r,D,t,bW,A,dP,bE] [60,36117334140,61458858360,54029107320,817682560580,fY,6000,50089242700,gf,927014463660,fO,3399660240,gc,20488,f8,16353597182,163537405980],p [g,b,h,e,b9,B,c,l,b4,d,bc,q,r,D,t,A,cF] [4,z,y,ep,7563326984,cn,J,o,cl,b8,3339166748,d3,bi,w,b6,x,b2],p [g,b,h,b0,e,b9,B,c,l,d,q,r,D,t,bW,A,cG] [20,bq,bt,73249063445,g6,54512468660,g5,bv,bs,cb,gd,bu,bp,bZ,er,br,3815844123],p [g,b,h,b0,e,b9,B,c,l,d,q,r,D,t,bW,A,dQ] [20,bq,bt,73249063445,g6,54512468660,g5,bv,bs,cb,gd,bu,bp,bZ,er,br,3815844123],p [g,b,h,B,c,l,bV,d,b3,q,r,D,t,bW,A,dR,bE] [380,228743116220,389239436280,5042376240490,872382482880,38000,297532076490,2591956487820,155979770460,5544019659540,-1568300573265,21531181520,2129131619800,5451328818,352713569140,16353597182,0xf126baf35c],p [g,b,h,e,B,c,l,bV,d,q,r,D,t,bW,A,dS,bE] [o,240782227600,409725722400,360194048800,5505729061140,918297350400,40000,279416294060,2892564482400,6180096424400,-1650842708700,22664401600,2405380410800,10902534708,371277441200,8176798591,0xfdd7ed3610],p [g,b,h,N,f,c,b4,I,be,bc,b3,r,D,bw,bW,bb,bn] [80,48156445520,81945144480,g4,gi,g7,g1,97436814320,ga,gk,gh,-327157354670,4532880320,602237414,cX,8000,74255488240],p [g,b,h,e,B,c,l,dL,ce,b3,q,co,bD,cf,cr,cp,bk] [4,z,y,fb,eB,J,o,cD,ej,ei,fg,fd,eP,fN,w,ca,x],p [g,b,h,e,B,c,l,ce,b3,q,co,bD,cf,cr,bw,cp,bk] [12,d4,bT,ew,eV,eM,bS,ek,f9,eC,cL,el,fR,bJ,cD,dw,bR],p [g,b,h,N,f,c,l,b4,I,be,bc,b3,cf,cr,bw,dM,bk] [2,bH,bC,f5,fe,dz,200,dv,bU,cB,eF,ev,fM,bG,eT,eY,bI],p [g,b,h,b0,e,b9,B,c,l,b4,d,q,cf,cr,t,dN,bk] [4,z,y,13014450922,dH,bo,cS,J,o,cl,b8,cy,bi,w,b6,b2,x],p [g,b,h,N,f,e,c,l,b4,I,be,b3,q,cf,cr,bL,bk] [4,z,y,16353553670,10902329828,32085389448,J,o,cL,ba,bm,bm,18191399076,bi,w,b2,x],p [g,b,h,e,B,c,l,d,bc,b3,q,cf,cr,t,cE,dT,bk] [4,z,y,53890003056,eg,J,o,20135354138,bo,fl,dG,bi,w,15263513422,cT,b2,x],p [g,b,h,N,f,c,l,b4,I,be,bc,b3,cf,cr,bw,bN,bk] [100,dD,dl,g8,fS,dr,10000,g3,fW,gb,fU,gj,-391528803805,dC,4236374674,cX,dK],p [g,b,h,N,f,c,l,b4,I,be,bc,b3,cf,cr,bw,bW,bk] [80,48156445520,81945144480,g4,gi,g7,8000,g1,97436814320,ga,gk,gh,-327157354670,4532880320,602237414,cX,74255488240],p [g,b,h,e,B,c,l,dL,ce,b3,q,co,bD,cg,cs,cp,bk] [4,z,y,fb,eB,J,o,cD,ej,ei,fg,fd,eP,19710661451,w,ca,x]]
@[reducible] def c13:List FQ.C:=[p [g,b,h,e,B,c,l,ce,b3,q,co,bD,cg,cs,bw,cp,bk] [12,d4,bT,ew,eV,eM,bS,ek,f9,eC,cL,el,62982073061,bJ,cD,dw,bR],p [g,b,h,N,f,c,l,b4,I,be,bc,b3,cg,cs,bw,dM,bk] [2,bH,bC,f5,fe,dz,200,dv,bU,cB,eF,ev,16887878633,bG,eT,eY,bI],p [g,b,h,b0,e,b9,B,c,l,b4,d,q,cg,cs,t,dN,bk] [4,z,y,13014450922,dH,bo,cS,J,o,cl,b8,cy,cm,w,b6,b2,x],p [g,b,h,N,f,e,c,l,b4,I,be,b3,q,cg,cs,bL,bk] [4,z,y,16353553670,10902329828,32085389448,J,o,cL,ba,bm,bm,18191399076,cm,w,b2,x],p [g,b,h,e,B,c,l,bV,d,bc,q,cg,cs,t,cE,dT,bk] [4,z,y,36309421684,eg,J,o,fl,b8,bo,dG,cm,w,b6,cT,b2,x],p [g,b,h,N,f,c,l,b4,I,be,bc,b3,cg,cs,bw,bN,bk] [100,dD,dl,g8,fS,dr,10000,g3,fW,gb,fU,gj,391528803805,dC,4236374674,cX,dK],p [g,b,h,N,f,c,l,b4,I,be,bc,b3,cg,cs,bw,bW,bk] [80,48156445520,81945144480,g4,gi,g7,8000,g1,97436814320,ga,gk,gh,327157354670,4532880320,602237414,cX,74255488240],p [j,V,N,f,c,W,i,M,I,be,bg,d6,bx,bb,gr,d9,gs] [1,cQ,2435903359,2435895359,2295409484,333892,100,cd,ca,25533893003,29998661432,9998053983,d2,19351906293,d1,14463156304,d5],p [j,V,N,f,U,W,i,M,d,bg,bx,bb,bf,r,bF,d9,bh] [4,y,28307696372,24158563664,dy,dn,o,b5,ba,bM,z,104069102460,18564082936,ck,w,dE,x],p [j,V,N,f,b9,U,W,i,M,d,bg,r,bF,d9,cu,cv,bh] [4,y,bK,24158563664,18564082936,dy,dn,o,b5,ba,bM,ck,w,dE,104069102460,dj,x],p [j,V,N,f,b9,U,W,i,M,d,bg,r,bF,d9,da,db,bh] [12,bT,29230840308,72475690992,55692248808,12447302124,dx,bS,cM,cK,144322824648,3180065397,bJ,213550091580,-309799485104,z,bR],p [j,V,N,f,U,W,i,M,d,bg,bf,r,bF,d9,fu,fv,bh] [4,y,28307696372,24158563664,dy,dn,o,b5,ba,bM,18564082936,ck,w,dE,101661280184,z,x],p [j,f,U,W,i,M,d,bg,bx,bf,h2,dU,dV,h3,gu,bj,bh] [2,52249005990,930039797,2087994878,200,b2,bU,b6,bH,13860083696,3433531671,19148812630,15298358743,382210403,bG,bC,bI],p [j,b,f,c,W,i,M,d,d6,ce,cN,bz,dW,bd,h4,dX,gw] [3,1805866707,37410968154,5169637761,1717592367,300,er,dw,13382861187,7695067449,7307710077,3820509563,33923791640,30529085652,3072942918,169983012,2784580809],p [j,b,V,N,f,U,W,i,M,I,bd,fw,bk,dc,h5,bA,cw] [4,z,y,bK,76777844588,dy,dn,o,b5,ba,40705447536,ck,w,x,dE,66671691152,bm],p [j,b,V,b0,f,U,W,i,M,bd,cH,bn,bO,dY,cw,bA,h6] [4,z,y,61439750424,76777844588,dy,dn,o,b5,40705447536,ck,w,x,dE,bM,66671691152,ba]]
@[reducible] def c14:List FQ.C:=[p [j,V,N,f,e,bl,U,W,i,M,I,b7,bx,bb,h9,gr,dd,gs] [4,y,bK,cc,cC,cA,cW,cY,o,b5,ba,cz,z,f2,3785651725,w,cZ,x],p [j,V,N,f,e,bl,U,W,i,M,I,b7,bx,bb,r,bF,dd,bh] [4,y,bK,cc,cC,cA,cW,cY,o,b5,ba,cz,z,f2,dI,w,cZ,x],p [j,V,N,f,e,bl,U,W,i,M,I,b7,r,bF,dd,cu,cv,bh] [4,y,bK,cc,cC,cA,cW,cY,o,b5,ba,cz,dI,w,cZ,f2,dj,x],p [j,V,N,f,e,bl,U,W,i,M,I,b7,r,bF,dd,da,db,bh] [12,bT,29230840308,102203478816,28676289456,70278765300,55157320440,82706240952,bS,cM,cK,bm,ds,bJ,128130054948,-138959411840,z,bR],p [j,V,N,f,e,bl,U,W,i,M,I,b7,r,bF,dd,fu,fv,bh] [4,y,bK,cc,cC,cA,cW,cY,o,b5,ba,cz,dI,w,cZ,d0,z,x],p [j,V,f,b9,c,i,bX,d,bg,b7,bx,bf,dU,dV,fx,gu,cg,bh] [4,y,fT,72984740612,J,o,b5,ba,41566161148,b5,z,3268603884,38297625260,10831734964,fc,w,10646912067,x],p [j,V,f,b9,c,i,bX,d,bg,b7,bx,bf,dU,dV,fx,ha,bY,bh] [4,y,fT,72984740612,J,o,b5,ba,41566161148,b5,z,3268603884,38297625260,10831734964,fc,9966980019,w,x],p [j,V,f,b9,c,i,bX,d,bg,b7,bx,bf,dU,dV,fx,de,bF,bh] [4,y,fT,72984740612,J,o,b5,ba,41566161148,b5,z,3268603884,38297625260,10831734964,fc,9966980019,w,x],p [j,b,N,f,U,W,i,M,I,be,bg,bb,bz,bj,gx,df,hc,dc] [2,bH,dA,eN,dk,dB,200,b2,bU,eZ,eS,50830640092,ck,bC,bG,cU,cU,bI],p [j,b,N,f,U,W,i,M,I,be,bg,bb,bz,dZ,gy,df,hd,bO] [2,bH,dA,eN,dk,dB,200,b2,bU,eZ,eS,50830640092,ck,bC,bG,cU,cU,bI],p [j,b,N,f,U,W,i,M,I,be,bg,bz,bd,dZ,dX,df,gz,bO] [2,bH,dA,eN,dk,dB,200,b2,bU,eZ,eS,ck,20352723768,bC,bG,cU,cU,bI],p [j,b,e,U,W,i,M,d,b7,bb,bf,cI,he,b1,cf,bj,hf,bh] [12,d4,179183172210,171666086426,14845900638,bS,cM,cK,bM,158467980124,62953712842,92184553150,60810532090,-140292161366,36697180973,bT,bJ,bR],p [j,b,V,N,f,U,W,i,M,gA,bb,b1,fw,bk,dc,bA,gB,gC] [4,z,y,bK,cc,cW,cY,o,b5,bm,d0,-42710018316,dI,w,x,9725000064,ba,cZ],p [j,b,V,f,c,i,I,bX,bf,b1,bd,fw,bk,dc,fy,fz,cw,hh] [4,z,y,213886391644,J,o,ba,b5,173890250960,fc,173029469352,-9966980019,w,x,-53890262960,63981528552,bm,181453382040],p [j,b,b0,f,e,U,W,i,M,d,b7,bb,cI,b1,hi,bj,A,bP] [12,d4,f4,eD,ey,en,eL,bS,cM,cK,bM,134143767288,fh,ea,ds,bT,bJ,bR],p [j,b,V,N,b9,bl,c,i,M,d,b7,bb,b1,cH,bn,bO,hj,hk] [6,3611733414,6145885836,14615420154,155946177892,19334663128,13774460256,600,du,7307761074,b6,25718763168,-43388467236,17436677337,339966024,5569161618,103382801190,317332818472]]
@[reducible] def c15:List FQ.C:=[p [j,b,V,b0,f,c,i,M,I,b1,bd,cH,bn,bO,dY,cw,bA,hl] [4,z,y,fX,107591093720,J,o,b5,ba,dx,120697892808,fQ,w,x,137843734920,bm,fV,dx],p [j,b,V,f,U,W,i,M,I,bb,b1,cH,bn,bO,dY,cw,bA,hm] [20,bq,bt,199569971668,82185253964,fX,bs,cl,24359203580,165111264864,-184319251272,36019984207,bp,br,48718067180,289256448240,87599454064,184319251272],p [j,b,V,N,e,b9,U,W,i,I,bX,bb,b1,cH,bn,bO,cw,hn] [4,z,y,456468137800,354198636700,14802414364,161779204920,170962178424,o,ba,b5,403838594472,-222272021004,75514109193,w,x,bm,224452503360],p [j,b,V,f,c,i,M,I,bf,b1,bd,cH,bn,bO,dY,cw,fy,fz] [4,z,y,235691215204,J,o,b5,ba,fX,dx,120697892808,fQ,w,x,137843734920,bm,-8100133484,dx],p [j,b,V,N,f,U,W,i,M,gA,bg,bb,b1,cH,bn,bO,gB,gC] [4,z,y,bK,cc,cW,cY,o,b5,48126289584,9725000064,d0,-42710018316,dI,w,x,ba,cZ],p [j,b,f,c,i,bX,bg,b7,bf,bB,b1,bQ,bd,ch,bj,bY,e0,ci] [108,65011201452,ed,eG,10800,eI,em,eU,fm,ec,eO,f0,g9,-532187859177,eh,fa,eR,ee],p [j,b,c,i,d,b1,bd,ch,bj,bY,t,dg,ci,gE,bA,fA,hp,hq] [2,bH,dz,200,eo,26897773430,74148270628,-11252366539,bC,bG,12026902054,26897773430,bI,104747158396,33102220570,48923740142,b2,33797435542],p [j,b,N,bl,c,i,d,bd,bj,bY,t,cJ,ch,ci,bA,hr,fA,gF] [21,12641066949,285390168487,134488867150,48210610896,2100,151859635326,213703599564,21510600426,1189881084,126282471567,13448886715,23063461848,19492065663,629999937000,15450241061,234236197948,747935637439],p [j,b,b0,f,c,i,d,b1,bd,ch,bj,bY,t,dh,cJ,ci,bA,gG] [4,z,26302852652,61800964244,J,o,b8,47254140768,135213729072,bi,y,w,b6,dv,b2,x,fV,72398195076],p [j,b,c,i,d,b1,bd,ch,bj,bY,t,dg,cJ,ci,gE,bA,gH,fA] [72,43340800968,165293523072,7200,520661606832,782433947999,2297565951646,-269895453236,73750630032,4079592288,432968473944,613446770289,16898717771,66829939416,2368304127263,1546553013711,5451246866,0xf4d2ca612a],p [j,b,b0,f,c,i,d,b1,bd,ch,bj,bY,t,dh,ci,bA,gH,gG] [4,z,48107676212,107591093720,J,o,b8,19998111318,80701670172,fQ,y,w,b6,19998111318,x,fV,b5,77849400966],p [j,b,N,f,c,i,I,b1,bQ,bd,ch,bj,bY,cJ,ci,fy,fz,cw] [4,z,bK,1316503564,J,o,ba,eE,60484460680,dJ,bi,y,w,b2,x,-121937854720,12218997296,bm],p [j,b,N,f,bl,i,d,b1,bd,ch,bj,bY,t,e1,bA,ci,gv,gF] [4,z,53353260556,114593584868,cB,o,b8,-18023233044,4658981448,14350054503,y,w,b6,b2,141804811560,x,J,123433926360],p [j,b,b0,e,c,i,d,bf,bB,b1,bd,ch,bj,bY,t,e2,e3,ci] [4,z,ez,f3,J,o,b8,et,ff,eA,g0,-27410838867,y,w,b6,cn,b5,x],p [j,b,V,f,c,i,bX,bg,b7,bf,bB,b1,bQ,bd,de,e4,e0,bh] [108,65011201452,eh,ed,eG,10800,eI,em,eU,fm,ec,eO,f0,g9,gg,fa,eR,ee],p [j,b,V,e,c,i,d,bf,b1,bQ,bd,de,e4,t,dh,dg,cJ,bh] [4,z,y,84807694292,J,o,b8,3318718884,eE,48265463384,dJ,cm,w,b6,3791887424,8427109872,b2,x]]
@[reducible] def c16:List FQ.C:=[p [j,b,V,N,bl,c,i,d,bB,b1,bd,de,e4,t,fB,e1,bA,bh] [4,z,y,39243590930,cB,J,o,b8,41144642120,cy,dJ,cm,w,b6,9011657498,b2,g2,x],p [j,b,V,b0,e,c,i,d,bf,bB,b1,bd,de,e4,t,e2,e3,bh] [4,z,y,ez,f3,J,o,b8,et,ff,eA,g0,27410838867,w,b6,cn,b5,x],p [j,b,V,f,c,i,bX,bg,b7,bf,bB,b1,bQ,bd,bF,e5,e0,bh] [108,65011201452,eh,ed,eG,10800,eI,em,eU,fm,ec,eO,f0,g9,fa,gg,eR,ee],p [j,b,V,e,c,i,d,bf,b1,bQ,bd,bF,e5,t,dh,dg,cJ,bh] [4,z,y,84807694292,J,o,b8,3318718884,eE,48265463384,dJ,w,cm,b6,3791887424,8427109872,b2,x],p [j,b,V,N,bl,c,i,d,bB,b1,bd,bF,e5,t,fB,e1,bA,bh] [4,z,y,39243590930,cB,J,o,b8,41144642120,cy,dJ,w,cm,b6,9011657498,b2,g2,x],p [j,b,V,b0,e,c,i,d,bf,bB,b1,bd,bF,e5,t,e2,e3,bh] [4,z,y,ez,f3,J,o,b8,et,ff,eA,g0,w,27410838867,b6,cn,b5,x],p [j,V,b0,f,e,U,W,i,M,d,b7,cI,b1,cO,cv,A,bP,hs] [12,bT,f4,eD,ey,en,eL,bS,cM,cK,bM,fh,ea,-141367234116,-7223466828,bJ,bR,ds],p [j,b0,f,e,U,W,i,M,d,b7,cI,b1,cO,cv,A,bP,ht,bj] [12,f4,eD,ey,en,eL,bS,cM,cK,bM,fh,ea,-141367234116,-7223466828,bJ,bR,ds,bT],p [j,V,f,c,i,bX,bg,b7,bf,bB,b1,bQ,cO,cv,A,bP,e6,e0] [108,eh,ed,eG,10800,eI,em,eU,fm,ec,eO,f0,2743713720540,-65011201452,fa,ee,gg,eR],p [j,V,e,c,i,d,bf,b1,bQ,cO,cv,A,bP,e6,t,dh,dg,cJ] [4,y,84807694292,J,o,b8,3318718884,eE,48265463384,84540443412,dj,w,x,cm,b6,3791887424,8427109872,b2],p [j,V,N,bl,c,i,d,bB,b1,cO,cv,A,bP,e6,t,fB,e1,bA] [4,y,39243590930,cB,J,o,b8,41144642120,cy,84540443412,dj,w,x,cm,b6,9011657498,b2,g2],p [j,V,b0,e,c,i,d,bf,bB,b1,cO,cv,A,bP,e6,t,e2,e3] [4,y,ez,f3,J,o,b8,et,ff,eA,142686639572,dj,w,x,27410838867,b6,cn,b5],p [j,V,b0,f,e,U,W,i,M,d,b7,cI,b1,da,db,A,bP,hu] [12,bT,f4,eD,ey,en,eL,bS,cM,cK,bM,fh,ea,-138959411840,z,bJ,bR,ds],p [j,f,U,W,i,M,I,be,b7,bB,cI,bQ,da,db,A,bP,hv,bj] [96,1213113008856,5252090994,153658548954,9600,52331576544,116924177184,284280113808,557570355120,197854269396,35992453068,390956337198,146988506864,19262578208,5439456384,89106585888,-39718866357,98334173376],p [j,V,b9,bl,c,i,I,bX,b7,bf,bB,b1,bQ,da,db,A,bP,hw] [84,86042401704,589080472596,6732360948,192842443584,8400,102308655036,45790129476,404959027536,326304061116,485129813796,0xfdaa8e5c6c,299914046688,0xf6b2d0fec0,16854755932,4759524336,77968262652,209306580399],p [j,V,b0,f,U,W,i,M,I,b7,bB,cI,b1,bQ,fu,fv,A,bP] [2,bC,2583927436,20482656562,5146720617,1473823245,200,b2,bU,9641881608,3323542092,4132192062,-3803447394,6983512791,548339388,bH,bG,bI]]
@[reducible] def c17:List FQ.C:=[p [j,b,N,f,e,bl,U,W,i,M,I,b7,bb,bz,bj,gx,cx,hx,dc] [4,z,bK,cc,cC,cA,dp,dm,o,b5,ba,cz,d0,es,y,w,cR,cR,x],p [j,b,N,f,e,bl,U,W,i,M,I,b7,bb,bz,dZ,gy,cx,hy,bO] [4,z,bK,cc,cC,cA,dp,dm,o,b5,ba,cz,d0,es,y,w,cR,cR,x],p [j,b,N,f,e,bl,U,W,i,M,I,b7,bb,bz,dZ,dX,cx,hz,bO] [4,z,bK,cc,cC,cA,dp,dm,o,b5,ba,cz,d0,es,y,w,cR,cR,x],p [j,b,f,e9,c,W,i,M,I,bV,b7,cN,bz,dW,di,bd,dX,cx,gw] [2,bH,22884956841,1990939040,2967349525,1624137227,200,b2,bU,529705238,fi,4342101480,3791526615,15071412092,bC,3963694872,bG,bC,bI],p [j,N,f,U,W,i,M,I,be,bg,bx,bz,hA,cu,gJ,e7,df,gz,gK] [2,dA,eN,dk,dB,200,b2,bU,eZ,eS,bH,ck,bC,5256663562,bI,bG,17455874941,11694471917,339966024],p [j,f,U,W,i,M,I,cN,bx,bf,bz,dW,cu,gJ,e7,df,hC,hD,gK] [4,62984164410,dp,dm,o,b5,ba,bm,z,48107676212,2120043598,9282007470,10513327124,x,w,1345101323,y,6080447501,bJ]]
@[reducible] def c18:List FQ.C:=[p [j,N,f,e,bl,U,W,i,M,I,b7,bx,bz,bj,di,cu,gL,gM,cx,hE] [4,bK,cc,cC,cA,dp,dm,o,b5,ba,cz,z,es,1525233517,2572023707,f2,x,w,9997572531,bJ],p [j,N,f,e,bl,U,W,i,M,I,b7,bx,bz,di,hF,cu,gL,gM,cx,fC] [14,34102647026,113136457884,21253802896,72840491748,7101699885,39242107149,1400,7631688246,17051442506,67493171256,8427377966,54198040261,9093994867,5246405417,177130307938,12994710442,793254056,35083415751,7626167585],p [j,N,f,b9,U,W,i,M,I,d,b7,bx,bz,di,cu,gN,e7,fC,hG,cx] [2,dA,20209121700,11042295640,dk,dB,200,b2,2304665762,131254596,9554378544,bH,4244814647,bC,14811042106,bI,bG,9833858845,6121084433,2388594636],p [j,f,bl,e9,U,W,i,M,I,b7,cN,bx,bz,dW,di,cu,gN,e7,fC,cx] [30,248057823120,23046487630,3242994221,8731939883,77604241163,3000,cT,36538805370,120269190530,73077100770,18058667070,63672219705,107312437999,30729429180,222165631590,27845808090,1699830120,f8,35828919540]]
end _F662_1
private theorem _k21:FQ.allOk 1 _F662_1.c0=true:=by decide +kernel
private theorem _k22:FQ.allOk 2 _F662_1.c1=true:=by decide +kernel
private theorem _k23:FQ.allOk 3 _F662_1.c2=true:=by decide +kernel
private theorem _k24:FQ.allOk 4 _F662_1.c3=true:=by decide +kernel
private theorem _k25:FQ.allOk 5 _F662_1.c4=true:=by decide +kernel
private theorem _k26:FQ.allOk 6 _F662_1.c5=true:=by decide +kernel
private theorem _k27:FQ.allOk 8 _F662_1.c6=true:=by decide +kernel
private theorem _k28:FQ.allOk 9 _F662_1.c7=true:=by decide +kernel
private theorem _k29:FQ.allOk 15 _F662_1.c8=true:=by decide +kernel
private theorem _k30:FQ.allOk 16 _F662_1.c9=true:=by decide +kernel
private theorem _k31:FQ.allOk 16 _F662_1.c10=true:=by decide +kernel
private theorem _k32:FQ.allOk 16 _F662_1.c11=true:=by decide +kernel
private theorem _k33:FQ.allOk 16 _F662_1.c12=true:=by decide +kernel
private theorem _k34:FQ.allOk 16 _F662_1.c13=true:=by decide +kernel
private theorem _k35:FQ.allOk 17 _F662_1.c14=true:=by decide +kernel
private theorem _k36:FQ.allOk 17 _F662_1.c15=true:=by decide +kernel
private theorem _k37:FQ.allOk 17 _F662_1.c16=true:=by decide +kernel
private theorem _k38:FQ.allOk 18 _F662_1.c17=true:=by decide +kernel
private theorem _k39:FQ.allOk 19 _F662_1.c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x145:MixRules62 .psi 256 ⟨29193516806,26897773430,-29999997000,5606015307,18855862764,-24461862071,-4393040352,0,601955569,22025958712,545120589,1217960179,-10176361884,100,1024314306,0,56661004⟩ 928193603:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m8:=h.pay.floor;have m9:=h.pay.pos;have x0:=h.q.he.1;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x3:=h.q.hv.2;have x4:=h.q.hc;have x5:=h.q.hL;have x6:=h.q.hi;have x7:=h.q.hr;have u1:=h.limit;have u2:=h.cz;have u3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,y0,o7,t9⟩|⟨q4,y0⟩|⟨q4,y0⟩|⟨q4,y0⟩|⟨q4,y0⟩
  ·have fee73:=pickZero73_0 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩
   ·exact FQ.g15 _k29 0 x4 x6 h.q.hs u3 u2 m9 m6 un ue ezr erz q4 y0 t9 y8
   ·exact FQ.g15 _k29 1 x4 x6 h.q.hs u3 m9 m6 un ue ezr erz q4 y0 t9 y8 o6
  ·have fee73:=pickZero73_1 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f8 _k27 0 x0 x2 x3 h.b0 h.so az hz.hw q4 q3)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k21 0 q3 q0)
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·exact FQ.g16 _k30 0 x4 x5 x2 x7 u3 u2 m8 ur ezr erz az hz.hw q4 y0 q7 q1
     ·exact FQ.g16 _k30 1 x4 x5 x2 x7 u3 m8 ur ezr erz az hz.hw q4 y0 q7 q1 y5
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k21 0 q0 q6)
     ·rcases fee73 with ⟨q5,y9⟩|⟨q5,y9,o0⟩
      ·exact FQ.g16 _k30 2 x4 x5 x2 x7 u3 u2 ur ezr erz az hz.hw q4 y0 q3 q1 y9
      ·exact FQ.g16 _k30 3 x4 x5 x2 x7 u3 ur ezr erz az hz.hw q4 y0 q3 q1 y9 o0
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·exact FQ.g16 _k30 4 x4 x5 x1 x6 u3 u2 u1 m6 un ez ezr q4 y0 q3 q7 q1
     ·exact FQ.g16 _k30 5 x4 x5 x1 x6 u3 u1 m6 un ez ezr q4 y0 q3 q7 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k21 1 q0 q5)
      ·exact False.elim (FQ.f3 _k23 0 q7 q5)
      ·exact FQ.g16 _k30 6 x4 x5 x0 x2 x7 u3 u2 ut erz q4 y0 q0 y4 q9 q1 q5
      ·exact FQ.g16 _k30 7 x4 x5 x0 x2 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 q5
      ·exact FQ.g16 _k30 8 x4 x5 x2 x7 u3 u2 u1 m6 ut ezr erz q4 y0 q1 q5 y9
      ·exact FQ.g16 _k30 9 x4 x5 x0 x2 x3 x7 u3 u2 ut erz q4 y0 q0 y4 q1 q5
      ·exact FQ.g16 _k30 10 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 q5
      ·exact FQ.g16 _k30 11 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 q5
     ·exact FQ.g16 _k30 12 x4 x5 x0 x2 x3 x7 u3 u1 ut erz q4 y0 q0 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero66 with q5|q5|q5|q5
      ·exact False.elim (FQ.f1 _k21 1 q0 q5)
      ·exact False.elim (FQ.f3 _k23 0 q7 q5)
      ·rcases h.zero67 with q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k21 1 q0 q2)
       ·exact False.elim (FQ.f3 _k23 0 q7 q2)
       ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,t1⟩|y3|y3|y3
        ·exact False.elim (FQ.f1 _k21 1 q0 y3)
        ·exact False.elim (FQ.f3 _k23 0 q7 y3)
        ·exact FQ.g16 _k30 13 x4 x5 x0 x7 u3 u2 ut erz hz.hw q4 y0 q0 q9 q1 q2 y3
        ·exact FQ.g16 _k30 14 x4 x5 x0 x3 x7 u3 u2 u1 ut erz hz.hw q4 y0 q0 q1 y3
        ·exact FQ.g16 _k30 15 x4 x5 x7 u3 u2 u1 ut ezr erz q4 y0 q0 q1 q5 y3 t1
        ·exact FQ.g16 _k31 0 x4 x5 x2 x3 x7 u3 u2 ut erz q4 y0 q0 q9 q1 q5 y3
        ·exact FQ.g16 _k30 10 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 y3
        ·exact FQ.g16 _k30 11 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 y3
       ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,t1⟩|y3|y3|y3
        ·exact False.elim (FQ.f1 _k21 1 q0 y3)
        ·exact False.elim (FQ.f3 _k23 0 q7 y3)
        ·exact FQ.g16 _k31 1 x4 x5 x2 x7 u3 u2 ut erz q4 y0 q0 q9 q1 q5 o1 y3
        ·exact FQ.g16 _k31 2 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 y3
        ·exact FQ.g16 _k31 3 x4 x5 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 q5 y3 t1
        ·exact FQ.g16 _k31 0 x4 x5 x2 x3 x7 u3 u2 ut erz q4 y0 q0 q9 q1 q5 y3
        ·exact FQ.g16 _k30 10 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 y3
        ·exact FQ.g16 _k30 11 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 y3
       ·exact FQ.g16 _k31 4 x4 x5 x2 x3 x7 u3 u2 ut erz q4 y0 q0 q9 q1 q5 q2
       ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,t1⟩|y3|y3|y3
        ·exact False.elim (FQ.f1 _k21 1 q0 y3)
        ·exact False.elim (FQ.f3 _k23 0 q7 y3)
        ·exact FQ.g16 _k31 5 x4 x5 x7 u3 u2 ut ezr erz q4 y0 q0 q9 q1 q5 q2 y3
        ·exact FQ.g16 _k31 2 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 y3
        ·exact FQ.g16 _k31 3 x4 x5 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 q5 y3 t1
        ·exact FQ.g16 _k31 0 x4 x5 x2 x3 x7 u3 u2 ut erz q4 y0 q0 q9 q1 q5 y3
        ·exact FQ.g16 _k30 10 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 y3
        ·exact FQ.g16 _k30 11 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 y3
       ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,t1⟩|y3|y3|y3
        ·exact False.elim (FQ.f1 _k21 1 q0 y3)
        ·exact False.elim (FQ.f3 _k23 0 q7 y3)
        ·exact FQ.g16 _k31 6 x4 x5 x2 x7 u3 u2 ut erz q4 y0 q0 q9 q1 q5 q2 y3
        ·exact FQ.g16 _k31 2 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 y3
        ·exact FQ.g16 _k31 7 x4 x5 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 q5 t1
        ·exact FQ.g16 _k31 0 x4 x5 x2 x3 x7 u3 u2 ut erz q4 y0 q0 q9 q1 q5 y3
        ·exact FQ.g16 _k30 10 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 y3
        ·exact FQ.g16 _k30 11 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 y3
      ·rcases h.zero67 with q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k21 1 q0 q2)
       ·exact False.elim (FQ.f3 _k23 0 q7 q2)
       ·exact FQ.g16 _k31 8 x4 x5 x0 x2 x7 u3 u2 ut erz q4 y0 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k31 9 x4 x5 x0 x2 u3 u2 m6 un ezr erz q4 y0 q1 q5 q2 o1
       ·exact FQ.g16 _k31 10 x4 x5 x2 x7 u3 u2 re ut erz q4 y0 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k31 11 x4 x5 x0 x2 u3 u2 m6 un ezr erz q4 y0 q9 q1 q5 q2
       ·exact FQ.g16 _k31 12 x4 x5 x0 x2 x7 u3 u2 ut erz q4 y0 q0 y4 q1 q5 q2
     ·exact FQ.g16 _k31 13 x4 x5 x1 x6 x2 u3 u1 m6 un ezr erz q4 y0 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·exact FQ.g16 _k31 14 x4 x5 x2 x7 u3 u2 ut ez ezr erz q4 y0 q0 y4 q9 q1
     ·exact FQ.g16 _k31 15 x4 x5 x2 x7 u3 ut ez ezr erz q4 y0 q0 y4 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k21 1 q0 q5)
      ·exact False.elim (FQ.f3 _k23 0 q7 q5)
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k21 1 q0 q2)
       ·exact False.elim (FQ.f3 _k23 0 q7 q2)
       ·exact FQ.g16 _k32 0 x4 x5 x0 x2 x7 u3 u2 ut erz q4 y0 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k30 7 x4 x5 x0 x2 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k30 8 x4 x5 x2 x7 u3 u2 u1 m6 ut ezr erz q4 y0 q1 q2 o1
       ·exact FQ.g16 _k32 1 x4 x5 x0 x2 x7 u3 u2 ut ez erz q4 y0 q0 q9 q1 q2
       ·exact FQ.g16 _k32 2 x4 x5 x0 x2 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k32 3 x4 x5 x0 x2 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k21 1 q0 q2)
       ·exact False.elim (FQ.f3 _k23 0 q7 q2)
       ·exact FQ.g16 _k32 4 x4 x5 x2 x7 u3 u2 re ut erz q4 y0 q0 q9 q1 y9 q2
       ·exact FQ.g16 _k31 2 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k32 5 x4 x5 x2 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 q2 o1
       ·exact FQ.g16 _k32 6 x4 x5 x0 x2 x3 x7 u3 u2 ut erz q4 y0 q0 q9 q1 q2
       ·exact FQ.g16 _k32 2 x4 x5 x0 x2 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k32 3 x4 x5 x0 x2 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 q2
      ·exact FQ.g16 _k32 7 x4 x5 x2 x3 x7 u3 u2 ut erz hz.hw q4 y0 q0 q9 q1 q5
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k21 1 q0 q2)
       ·exact False.elim (FQ.f3 _k23 0 q7 q2)
       ·exact FQ.g16 _k32 8 x4 x5 x7 u3 u2 re ut ezr erz q4 y0 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k30 7 x4 x5 x0 x2 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k32 5 x4 x5 x2 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 q2 o1
       ·exact FQ.g16 _k32 9 x4 x5 x2 x3 x7 u3 u2 ut erz hz.hw q4 y0 q0 q9 q1 q2
       ·exact FQ.g16 _k32 10 x4 x5 x2 x3 x7 u3 u2 u1 ut erz hz.hw q4 y0 q0 q1 q2
       ·exact FQ.g16 _k30 11 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k21 1 q0 q2)
       ·exact False.elim (FQ.f3 _k23 0 q7 q2)
       ·exact FQ.g16 _k32 11 x4 x5 x2 x7 u3 u2 re ut erz q4 y0 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k30 7 x4 x5 x0 x2 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k32 12 x4 x5 x7 u3 u2 u1 re ut ez erz q4 y0 q0 q1 q2 o1
       ·exact FQ.g16 _k32 6 x4 x5 x0 x2 x3 x7 u3 u2 ut erz q4 y0 q0 q9 q1 q2
       ·exact FQ.g16 _k30 10 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k30 11 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 q2
     ·exact FQ.g16 _k32 13 x4 x5 x1 x6 u3 u1 m6 un ez ezr q4 y0 q3 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k21 1 q0 q5)
      ·exact False.elim (FQ.f3 _k23 0 q7 q5)
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k21 1 q0 q2)
       ·exact False.elim (FQ.f3 _k23 0 q7 q2)
       ·exact FQ.g16 _k32 14 x4 x5 x0 x2 x7 u3 u2 ut erz q4 y0 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k30 7 x4 x5 x0 x2 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k30 8 x4 x5 x2 x7 u3 u2 u1 m6 ut ezr erz q4 y0 q1 q2 o1
       ·exact FQ.g16 _k32 15 x4 x5 x0 x2 x7 u3 u2 ut ez erz q4 y0 q0 q9 q1 q2
       ·exact FQ.g16 _k32 2 x4 x5 x0 x2 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k32 3 x4 x5 x0 x2 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k21 1 q0 q2)
       ·exact False.elim (FQ.f3 _k23 0 q7 q2)
       ·exact FQ.g16 _k33 0 x4 x5 x2 x7 u3 u2 re ut erz q4 y0 q0 q9 q1 y9 q2
       ·exact FQ.g16 _k31 2 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k33 1 x4 x5 x2 x3 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 o1
       ·exact FQ.g16 _k33 2 x4 x5 x0 x2 x3 x7 u3 u2 ut erz q4 y0 q0 q9 q1 q2
       ·exact FQ.g16 _k30 10 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k30 11 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 q2
      ·exact FQ.g16 _k33 3 x4 x5 x0 x2 x3 x7 u3 u2 ut erz q4 y0 q0 q9 q1 q5
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k21 1 q0 q2)
       ·exact False.elim (FQ.f3 _k23 0 q7 q2)
       ·exact FQ.g16 _k33 4 x4 x5 x7 u3 u2 re ut ezr erz q4 y0 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k30 7 x4 x5 x0 x2 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k33 1 x4 x5 x2 x3 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 o1
       ·exact FQ.g16 _k33 2 x4 x5 x0 x2 x3 x7 u3 u2 ut erz q4 y0 q0 q9 q1 q2
       ·exact FQ.g16 _k30 10 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k30 11 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k21 1 q0 q2)
       ·exact False.elim (FQ.f3 _k23 0 q7 q2)
       ·exact FQ.g16 _k33 5 x4 x5 x2 x7 u3 u2 re ut erz q4 y0 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k30 7 x4 x5 x0 x2 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k33 1 x4 x5 x2 x3 x7 u3 u2 u1 ut ez erz q4 y0 q0 q1 o1
       ·exact FQ.g16 _k33 2 x4 x5 x0 x2 x3 x7 u3 u2 ut erz q4 y0 q0 q9 q1 q2
       ·exact FQ.g16 _k30 10 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k30 11 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q1 q2
     ·exact FQ.g16 _k33 6 x4 x5 x1 x6 u3 u1 m6 un ez ezr q4 y0 q3 q9 q1 y5
  ·have fee73:=pickZero73_2 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f8 _k27 1 x0 x2 x3 h.b0 h.so az hz.hw q4 q3)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k21 0 q3 q0)
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k33 7 x4 x5 x2 x7 u3 u2 m8 ur ezr erz az hz.hw q4 y0 q7 q1
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k21 0 q0 q6)
     ·rcases fee73 with ⟨q5,y9⟩
      ·exact FQ.g16 _k33 8 x4 x5 x2 x7 u3 u2 ur ezr erz az hz.hw q4 y0 q3 q1 y9
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k33 9 x4 x5 x1 x6 u3 u2 u1 m6 un ez ezr q4 y0 q3 q7 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k33 10 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k33 11 x4 x5 x1 x6 x2 u3 u2 u1 m6 un ezr erz q4 y0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k33 12 x4 x5 x2 x7 u3 u2 ut ez ezr erz q4 y0 q0 y4 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k33 13 x4 x5 x1 x6 u3 u2 u1 m6 un ez ezr q4 y0 q3 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k33 14 x4 x5 x1 x6 u3 u2 u1 m6 un ez ezr q4 y0 q3 q9 q1
  ·have fee73:=pickZero73_3 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f8 _k27 2 x0 x2 x3 h.b0 h.so az hz.hw q4 q3)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k21 0 q3 q0)
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k33 15 x4 x5 x2 x7 u3 u2 m8 ur ezr erz az hz.hw q4 y0 q7 q1
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k21 0 q0 q6)
     ·rcases fee73 with ⟨q5,y9⟩
      ·exact FQ.g16 _k34 0 x4 x5 x2 x7 u3 u2 ur ezr erz az hz.hw q4 y0 q3 q1 y9
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k34 1 x4 x5 x1 x6 u3 u2 u1 m6 un ez ezr q4 y0 q3 q7 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k34 2 x4 x5 x0 x2 x3 x7 u3 u2 u1 ut erz q4 y0 q0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k34 3 x4 x5 x1 x6 x2 u3 u2 u1 m6 un ezr erz q4 y0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k34 4 x4 x5 x2 x7 u3 u2 re ut ez erz q4 y0 q0 y4 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k34 5 x4 x5 x1 x6 u3 u2 u1 m6 un ez ezr q4 y0 q3 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k34 6 x4 x5 x1 x6 u3 u2 u1 m6 un ez ezr q4 y0 q3 q9 q1
  ·have fee73:=pickZero73_4 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q3,y1,y6⟩|⟨q3,y1,y6⟩|⟨q3,y1⟩
   ·exact FQ.g15 _k29 2 x4 x5 x6 u3 u2 m9 ut uv uk ez kz kwz q4 y0 y6
   ·exact FQ.g15 _k29 3 x4 x5 x6 u3 m9 ut uv uk ez kz kwz q4 y0 y1 y6
   ·exact FQ.g15 _k29 4 x4 x5 x6 u3 u2 m9 ut uv uk ez kz kwz y0 q3 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m8:=h.pay.floor;have m9:=h.pay.pos;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x3:=h.q.hv.2;have x5:=h.q.hL;have x6:=h.q.hi;have x8:=h.q.ha;have u2:=h.cz;have u4:=h.b0;have u5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,y0⟩|⟨q4,y0⟩|⟨q4,y0,o7⟩|⟨q4,y0,o7⟩|⟨q4,y0⟩
  ·have fee73:=LocalBands73.low mix q4
   rcases hf with q3|q3
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g16 _k34 7 x5 x1 x6 h.bi u5 u2 m9 m6 un uv uk cm hg y0 q3 q7
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g17 _k35 0 x5 x1 x6 x2 x8 u4 u5 u2 m9 m6 av cm hg q4 y0 q3 q7
  ·have fee73:=LocalBands73.one mix q4 (by decide)
   rcases hf with q3|q3
   ·rcases h.far1 hg more q4 with q0|q0
    ·rcases fee73 with ⟨q6,q1,y5⟩
     ·exact FQ.g16 _k34 8 x5 x1 x6 u4 u5 u2 m9 ut uv cm hg ie q4 y0 q3 y5
    ·rcases h.bucket hg with q6|⟨q6,q1⟩|⟨q6,q1⟩|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k21 2 q0 q6)
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g16 _k34 9 x5 x1 x6 x3 u4 u5 u2 m9 ut uv q4 y0 q3 q0 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g16 _k34 10 x5 x1 x6 x3 u4 u5 u2 m9 ut uv q4 y0 q3 q6 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g16 _k34 11 x5 x1 x6 u4 u5 u2 m9 ut uv ie q4 y0 q3 q6 q1 o0
   ·rcases h.far1 hg more q4 with q0|q0
    ·rcases fee73 with ⟨q6,q1,y5⟩
     ·exact FQ.g17 _k35 1 x5 x1 x6 x2 x8 u4 u5 u2 m9 m6 av cm hg q4 y0 q3 y5
    ·rcases h.bucket hg with q6|⟨q6,q1⟩|⟨q6,q1⟩|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k21 2 q0 q6)
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g17 _k35 2 x5 x1 x6 x2 x8 u4 u5 u2 m9 m6 av q4 y0 q3 q0 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g17 _k35 3 x5 x1 x6 x2 x8 u4 u5 u2 m9 m6 av q4 y0 q3 q6 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g17 _k35 4 x5 x1 x6 x2 x8 u4 u5 u2 m9 m6 av q4 y0 q3 q6 q1 o0
  ·have fee73:=LocalBands73.middle mix q4 (by decide) hp
   rcases id hp with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f3 _k23 1 q4 q3)
   ·rcases fee73 with ⟨q0,q7,y4⟩|⟨q0,q7⟩
    ·exact FQ.g16 _k34 12 x6 u4 u5 u2 m9 ut uv cm ie ef gr her q4 o7 y1 y4
    ·exact False.elim (FQ.f3 _k23 2 q3 q0)
   ·rcases fee73 with ⟨q0,q7,y4⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k23 3 q3 q0)
    ·exact FQ.g17 _k35 5 x5 x6 x3 h.bi u2 m8 ut uv av cm ie gr her hw o7 q3 q7
  ·have fee73:=LocalBands73.high mix q4 (by decide) (by decide)
   rcases fee73 with ⟨q3,y1⟩
   ·exact FQ.g17 _k35 6 x5 x6 x3 h.bi u2 m8 ut uv av cm ie gr her hw q4 o7 y1
  ·have fee73:=LocalBands73.high mix q4 (by decide) (by decide)
   rcases fee73 with ⟨q3,y1⟩
   ·exact FQ.g17 _k35 7 x5 x6 x3 h.bi u2 m8 ut uv av cm ie gr her hw q4 y0 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m9:=h.pay.pos;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x4:=h.q.hc;have x6:=h.q.hi;have x8:=h.q.ha;have u2:=h.cz;have u4:=h.b0;have u5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q8|q8
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) q8 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1⟩:=mixCell
     exact FQ.g18 _k38 0 x4 x1 x6 x2 x8 u4 u5 u2 m9 m6 av hg hs hL wax1 q3 q6 q1
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q3
      obtain ⟨q5,y9⟩:=mixCell
      exact FQ.g17 _k35 8 x4 x1 x6 u4 u5 u2 m9 m6 un uv hg hs hL wax1 q3 q5 y9
     ·have q6:=q3
      obtain ⟨q5,y9⟩:=mixCell
      exact False.elim (FQ.f2 _k22 0 hg q7 q5)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1,y5,o8⟩:=mixCell
     exact FQ.g18 _k38 1 x4 x1 x6 x2 x8 u4 u5 u2 m9 m6 av hg hs wax1 wax3 q3 q6 o8
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact FQ.g17 _k35 9 x4 x1 x6 u4 u5 u2 m9 m6 un uv hg hs wax1 wax3 q3 q5 o5
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact False.elim (FQ.f2 _k22 1 hg q7 q5)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1,y5,o8⟩:=mixCell
     exact FQ.g18 _k38 2 x4 x1 x6 x2 x8 u4 u5 u2 m9 m6 av hg hs wax1 wax3 q3 q6 o8
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact FQ.g17 _k35 10 x4 x1 x6 u4 u5 u2 m9 m6 un uv hs q8 wax1 wax3 q3 q0 o5
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact False.elim (FQ.f2 _k22 2 hg q7 q5)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1,y5⟩:=mixCell
     exact FQ.g18 _k38 3 x4 x6 h.q.hs h.bi u5 u2 m9 m6 re av ue hs rv lmu q8 wax2 q3 y5
    ·have q0:=q3
     obtain ⟨q6,q1,y5⟩:=mixCell
     exact FQ.g16 _k34 13 x4 x6 h.bi u5 u2 m9 ut uk ur ue hs rv q8 wax0 wax2 y5
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k39 0 x1 x6 x2 x8 u4 u5 u2 m9 m6 av cm hs hL lmu2 q8 y2 y q3 q0
    ·exact FQ.g19 _k39 1 x1 x6 x2 x8 u4 u5 u2 m9 m6 av cm hs lmu2 lmu q8 y2 y q3 q0
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
    ·rcases nu with q6|q6
     ·exact FQ.g19 _k39 2 x1 x6 h.q.hv.2 u4 u5 u2 m9 m6 ut av cm hs lmu q8 y2 y q3 q0 q6
     ·exact FQ.g18 _k38 4 x1 x6 u4 u5 u2 m9 m6 un uv cm hs lmu2 q8 y2 y q3 q0 q6
    ·rcases nu with q6|q6
     ·exact FQ.g19 _k39 3 x6 x8 h.q.hs u4 u5 u2 m9 m6 av ue cm hs rv lmu q8 y2 y q3 q6
     ·exact FQ.g18 _k38 5 x6 u4 u5 u2 m9 m6 ue cm ie hs rv q8 y2 y q3 q0 q7 q6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m8:=h.pay.floor;have m9:=h.pay.pos;have x0:=h.q.he.1;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x3:=h.q.hv.2;have x4:=h.q.hc;have x5:=h.q.hL;have x6:=h.q.hi;have x8:=h.q.ha;have u2:=h.cz;have u3:=h.bi;have u4:=h.b0;have u5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,o3⟩|⟨q8,o3⟩|⟨q8,o3⟩
  ·have both73:=mainBands73 (by decide) (one q8) (mainY q8) (mainY q8)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k27 3 x2 x3 x8 u4 u5 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k27 4 x2 x3 x8 u4 u5 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q3,y1,y6⟩
    ·exact FQ.g17 _k35 11 x4 x2 u4 u5 u2 m9 ut av hg ie la hw high.eq wax0 wax1 wax2 y6
   ·rcases fee73 with ⟨q3,y1⟩
    ·rcases step53 r (230) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (114) with q6|q6
      ·exact False.elim (FQ.f9 _k28 0 x1 x2 x3 x8 u4 u5 hg high.eq wax0 q6)
      ·exact False.elim (FQ.f9 _k28 1 x2 x8 u4 u5 hg ie high.eq wax0 q0 q6)
     ·rcases h.vCases with q6|⟨q6,q1,y5,o8,t5,t8⟩
      ·rcases h.uCases with q5|⟨q5,y9,o0,o5,t4⟩
       ·exact FQ.g16 _k34 14 x4 x5 x1 x6 u4 u5 u2 m9 m6 q8 wax0 wax1 y1 q0 q6 q5
       ·exact FQ.g17 _k35 12 x4 x5 x1 x6 u4 u5 u2 m9 um hg high.eq wax0 wax1 y1 q6 y9 o0
      ·rcases splitGap53 h.q.hp (by decide) (115) with q5|q5
       ·exact False.elim (FQ.f6 _k26 0 x1 hg high.eq wax0 q1 o8 q5)
       ·exact FQ.g17 _k35 13 x4 x5 x6 u3 u2 m6 m8 ie high.eq q8 wax0 wax1 y1 q6 q1 t8 q5
   ·rcases fee73 with ⟨q3,y1,y6,y8⟩
    ·exact FQ.g17 _k35 14 x4 x0 x6 x2 u4 u5 u2 m9 ut av hg la high.eq wax0 wax1 wax3 y8
   ·rcases fee73 with ⟨q3,y1,y6⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
     ·rcases step53 k (165) with q6|q6
      ·exact False.elim (FQ.f8 _k27 5 x2 x3 x8 u4 u5 hg high.eq wax0 q6)
      ·rcases step53 i (0) with q5|q5
       ·exact False.elim (FQ.f9 _k28 2 x1 x2 x8 u4 hg la high.eq wax0 q0 q5)
       ·exact FQ.g17 _k35 15 x4 x5 x1 x3 x8 u3 u2 m9 ut av hg high.eq wax0 wax2 y6 q6 q5
     ·rcases h.uCases with q6|⟨q6,q1,y5,o8,t5⟩
      ·rcases h.vCases with q5|⟨q5,y9,o0,o5,t4,t2⟩
       ·rcases h.highCash64 high with ⟨q2,o1⟩|q2|⟨q2,o1,t6,w0⟩|⟨q2,o1,t6,w0⟩
        ·rcases splitGap53 h.modT (by decide) (0) with y3|y3
         ·exact False.elim (FQ.f2 _k22 3 q6 q2 y3)
         ·exact FQ.g16 _k34 15 x4 x5 x0 x6 u4 u5 u2 m9 q8 wax0 wax2 y6 q0 q6 q5 y3
        ·exact FQ.g17 _k36 0 x4 x5 x0 x6 u3 u2 m9 m6 high.eq q8 wax0 wax2 y6 q0 q6 q5 q2
        ·exact FQ.g17 _k36 1 x4 x5 x6 u4 u5 u2 m9 m6 hg high.eq wax0 wax2 y6 q0 q6 q5 o1
        ·exact FQ.g17 _k36 2 x4 x5 x1 x2 x3 u4 u5 u2 m6 m8 hg high.eq wax0 wax2 y6 q6 t6
       ·exact FQ.g17 _k36 3 x4 x5 x6 u3 u2 m9 m6 ie high.eq q8 wax0 wax2 y6 q0 q6 q5 y9
      ·exact FQ.g17 _k36 4 x4 x5 x1 x6 u4 u5 u2 m9 um uv hg high.eq wax0 wax2 y6 q1 y5
   ·rcases h.mains60 high with ⟨q3,y1⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩|⟨q3,y1,y6,y8,o6⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exact False.elim (FQ.f1 _k21 0 q3 q0)
     ·rcases fee73 with ⟨q6,q1,y5,_⟩
      ·exact FQ.g17 _k36 5 x4 x6 u3 u2 m8 uv av ie lm high.eq high.w2 q8 wax0 wax1 wax2 q7 y5
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with q6|q6
      ·exact False.elim (FQ.f6 _k26 1 x1 x2 x3 x8 hg lm q6)
      ·rcases step53 r (170) with q5|q5
       ·exact False.elim (FQ.f5 _k25 0 x8 hg high.eq y1 q6 q5)
       ·rcases h.vCases with q2|⟨q2,o1,t6,w0,w7,m3⟩
        ·rcases step53 p (825) with y3|y3
         ·rcases splitGap53 h.q.hp (by decide) (85) with o2|o2
          ·rcases step53 p (798) with o4|o4
           ·exact False.elim (FQ.f9 _k28 3 x1 x2 x3 high.eq q8 wax0 y1 y8 o2 o4)
           ·rcases step53 k (213) with t0|t0
            ·exact FQ.g17 _k36 6 x4 u3 u2 ut high.eq q8 wax0 wax1 wax2 q3 y6 y4 q5 q2 o2 o4 t0
            ·exact FQ.g17 _k36 7 x4 x1 x8 u3 u2 ut q8 wax1 wax2 q3 y8 q0 y4 q2 y3 o2 t0
          ·exact FQ.g17 _k36 8 x4 x0 x6 u3 u2 ut high.eq q8 wax0 wax1 wax2 q3 y1 y8 y4 q2 o2
         ·rcases splitGap53 h.q.hp (by decide) (85) with o2|o2
          ·exact FQ.g17 _k36 9 x4 u3 u2 ut high.eq q8 wax0 wax1 wax2 q3 y6 y8 y4 q5 q2 y3 o2
          ·exact FQ.g17 _k36 10 x4 x0 x6 u3 u2 ut high.eq q8 wax0 wax1 wax2 q3 y1 y4 q2 y3 o2
        ·exact FQ.g17 _k36 11 x4 x1 x6 u3 u2 m6 high.eq high.w2 q8 wax0 wax1 wax2 y8 y4 q2 o1 m3
    ·rcases h.vCases with q0|⟨q0,q7,y4,q9,t7,w8⟩
     ·rcases fee73 with ⟨q6,q1,y5,_⟩
      ·rcases step53 b (0) with q5|q5
       ·rcases step53 i (0) with q2|q2
        ·rcases step53 k (213) with y3|y3
         ·exact False.elim (FQ.f8 _k27 6 lm high.eq q8 wax0 y1 q0 q2 y3)
         ·exact FQ.g17 _k36 12 x4 x1 x6 x8 u2 ut high.eq q8 wax0 wax1 wax2 q3 y8 q0 y5 q5 y3
        ·exact False.elim (FQ.f3 _k23 4 x1 y1 q0 q2)
       ·exact False.elim (FQ.f4 _k24 0 x1 u3 y1 q0 q5)
     ·exact False.elim (FQ.f6 _k26 2 x1 x6 high.w2 y6 q0 q7)
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·exact FQ.g17 _k36 13 x4 x0 x2 u3 u2 ut ie lm high.eq q8 wax0 wax1 wax2 q3 y1 y8 y4
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·exact FQ.g17 _k36 13 x4 x0 x2 u3 u2 ut ie lm high.eq q8 wax0 wax1 wax2 q3 y1 y8 y4
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,y1⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩|⟨q3,y1,y6,y8,o6⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k21 0 q3 q0)
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g17 _k36 14 x4 x5 x6 u3 u2 m8 uv av ie lm high.eq high.w2 q8 wax0 y7 q7 q1
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k36 15 x4 x5 x2 u3 u2 ut ie high.eq high.w2 q8 wax0 y7 q3 y1 y6 y8 q7
     ·rcases h.vCases with q0|⟨q0,q7,y4,q9,t7,w8⟩
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g17 _k37 0 x4 x5 x1 x8 u3 u2 ut lm high.eq q8 wax0 y7 q3 y1 y8 q0 q1
      ·exact False.elim (FQ.f6 _k26 2 x1 x6 high.w2 y6 q0 q7)
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k37 1 x4 x5 x0 x2 u3 u2 ut ie lm high.eq q8 wax0 y7 q3 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k37 1 x4 x5 x0 x2 u3 u2 ut ie lm high.eq q8 wax0 y7 q3 y1 y8 q7
    ·rcases h.mains60 high with ⟨q3,y1⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩|⟨q3,y1,y6,y8,o6⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k21 0 q3 q0)
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g17 _k37 2 x4 x5 x6 u3 u2 m8 uv av ie lm high.eq high.w2 q8 wax1 ge8 q7 q1
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k37 3 x4 x5 x2 u3 u2 ut ie high.eq high.w2 q8 wax1 ge8 q3 y1 y6 y8 q7
     ·rcases h.vCases with q0|⟨q0,q7,y4,q9,t7,w8⟩
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g17 _k37 4 x4 x5 x1 x8 u3 u2 ut lm high.eq q8 wax1 ge8 q3 y1 y8 q0 q1
      ·exact False.elim (FQ.f6 _k26 2 x1 x6 high.w2 y6 q0 q7)
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k37 5 x4 x5 x0 x2 u3 u2 ut ie lm high.eq q8 wax1 ge8 q3 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k37 5 x4 x5 x0 x2 u3 u2 ut ie lm high.eq q8 wax1 ge8 q3 y1 y8 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q8 with q3|⟨q3,y1⟩|q3
   ·exact FQ.g17 _k37 6 x5 x0 x6 x2 u4 u5 u2 m9 ut av la high.eq q8 o3 y y2 q3
   ·exact FQ.g17 _k37 7 x0 x6 x2 u4 u5 u2 m9 ut av la high.eq q8 o3 y y2 q3 y1
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9,t7⟩|⟨q0,q7,y4,q9,t7⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k21 0 q0 q6)
     ·exact FQ.g17 _k37 8 x5 x6 u3 u2 m8 uv av ie lm high.eq high.w2 q8 o3 y y2 q3 q1
    ·exact FQ.g17 _k37 9 x5 x2 u3 u2 ut ie high.eq high.w2 q8 o3 y y2 q3 q0 q7 y4 q9
    ·rcases h.vCases with q6|⟨q6,q1,y5,o8,t5,t8⟩
     ·exact FQ.g17 _k37 10 x5 x1 x8 u3 u2 ut lm high.eq q8 o3 y y2 q3 q0 q7 q9 q6
     ·exact False.elim (FQ.f6 _k26 2 x1 x6 high.w2 y4 q6 q1)
    ·exact FQ.g17 _k37 11 x5 x0 x2 u3 u2 ut ie lm high.eq q8 o3 y y2 q3 q0 q7 q9
    ·exact FQ.g17 _k37 11 x5 x0 x2 u3 u2 ut ie lm high.eq q8 o3 y y2 q3 q0 q7 q9
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q8 with q3|⟨q3,y1,y6⟩|q3
   ·exact FQ.g17 _k37 12 x5 x0 x6 x2 u4 u5 u2 m9 ut av la high.eq q8 o3 y y2 q3
   ·exact FQ.g17 _k37 13 x6 u4 u5 u2 m9 m6 un av lm la high.w2 q8 o3 y y2 q3 y1
   ·exact FQ.g17 _k37 14 x5 x3 x8 u3 u2 m6 m8 av ie lm high.eq high.w2 q8 o3 y y2 q3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k37 15 x5 x0 x6 u4 u5 u2 m9 m6 av lm la high.eq high.w2 q8 o3 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x145
section ProofsLocalPay72PriceProofG25663x262tr1
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F662_2
open ProximityPrize.SubmissionBinaryLower.FQ.S
def iA:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def iB:=m 4 (a (s v3 v4) v7)
def iC:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def iD:=a (a (a (a (a (a (a (m 36480065633 (s v0 v1)) (m 32301767353 v1)) (m (-39999997000) v2)) (m 6728575764 v3)) (m 25641875379 (s v4 v5))) (m (-32370450744) v6)) (m (-5376913569) (s v7 v5))) (m 698020635 v8)
def iE:=m 2 (k 512)
def iF:=s (m 8 v3) (m 4 v7)
def iG:=a (a iA (k 21)) (m 15 v15)
def iH:=a (a iA (k 31)) (m 15 v15)
def iI:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def iJ:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def iK:=m 4 (a (s v4 v7) v5)
def iL:=m 3 (k 512)
def iM:=s (s (s (a (m 5 (a (a iF v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def iN:=m (-2) (k 512)
def iO:=s v10 (m 2 v5)
def iP:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def iQ:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def iR:=m 4 (a (s v0 v1) v2)
def iS:=s (a (m 3 v6) v2) (m 2 v0)
def iT:=m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))
def iU:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def iV:=m 5 (k 512)
def iW:=m (-6) (k 512)
def iX:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def iY:=m 11 (k 512)
def iZ:=a z0 z1
def j0:=m 2 v11
def gf:=L (k 2) v0
def gg:=L v0 z0
def h0:=L iE v0
def hG:=E v0 (k 512)
def fA:=L (k 512) v0
def fD:=L (m 4 v0) v1
def hY:=L v1 (k 512)
def i8:=L v1 iE
def il:=L v1 iL
def cv:=L v0 z1
def gF:=L (k 2) v1
def gG:=L (s v1 v0) (m 2 z0)
def o:=L z0 v0
def gJ:=L v1 (k 355)
def gN:=L (m 4 (a (k 88) z1)) (s v1 (m 2 v0))
def gO:=L (a (s v0 (m 2 v1)) z1) v2
def gQ:=L v2 (s v0 (m 2 v1))
def gS:=L iE iR
def gT:=L iR (k 512)
def gl:=E iR iE
def gn:=L iL iR
def h4:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def d1:=L v1 z0
def hc:=L iZ v2
def hh:=L v1 v2
def hm:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def fy:=L v3 z0
def fz:=L iZ v1
def hE:=L (k 512) v1
def hF:=E v2 (s (a (m 2 v1) v3) v4)
def hH:=E (m 4 (a (s v5 v4) v2)) iV
def hI:=E v3 z1
def hJ:=L (k 4) (s (m 2 v5) v2)
def hK:=L (s v4 v0) (m 2 (k 179))
def b8:=L z0 v1
def hL:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def hM:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def hN:=E v4 z1
def hO:=E v5 z1
def d2:=L (a v2 v1) z1
def cH:=L z0 v3
def hP:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def hQ:=E v5 iE
def hR:=L (s v4 v0) (m 2 (k 340))
def hS:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v2)) v0)
def gz:=E v4 iE
def hT:=L (k 3) v5
def hU:=L (s v3 v0) (m 2 (k 341))
def fB:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fC:=L (s (m 2 v5) (m 2 v2)) v6
def fE:=L v5 (a v7 v2)
def hV:=E iK (k 512)
def fF:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def hW:=E iK iE
def hX:=L iL iK
def fG:=L (a v1 v0) z1
def g:=L z0 v2
def gA:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def fH:=L (k 512) v6
def gB:=L (a v7 z1) v5
def gC:=E v5 (s (a (m 2 v6) v2) v7)
def hZ:=E iK (m 0 (k 512))
def i0:=E iK (m 1 (k 512))
def i1:=L (a (a (s (s (s (m 8 v1) (m 4 v2)) (k 34)) (m 31 v3)) v4) v0) v5
def i2:=G (m 2 (s (m 3 v6) (m 2 v7))) (a (m 3 (s v4 v3)) v0)
def i3:=E v2 (s (a (m 2 v7) v4) v6)
def i4:=L (m 5 v2) (a (a (s (a (m 4 v7) (m 4 v6)) (m 2 v0)) (m 5 v3)) (k 2))
def i5:=E v7 iE
def i6:=L iY (m 4 (a (s v1 v6) v2))
def i7:=L v5 (k 286)
def i9:=L (a v1 v0) v2
def ia:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def ib:=E v6 (s (a (m 2 v4) v5) v3)
def ic:=L iY (m 4 (a (s v7 v3) v6))
def ie:=L v7 (k 724)
def ig:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def ih:=E v5 (s (a (m 2 v1) v2) v0)
def ii:=E v1 iE
def ij:=L iY (m 4 (a (s v6 v0) v5))
def ik:=L (k 2) (s (a (m 3 v4) v7) (m 2 v3))
def gD:=L v7 z0
def im:=L v6 (k 725)
def y:=L z0 v4
def io:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def ip:=L (k 512) v7
def iq:=E v6 (s (a (m 2 v7) v3) v8)
def ir:=E (m 4 (a (s v5 v8) v6)) iV
def it:=L (s v8 v0) (m 2 (k 178))
def iu:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def iv:=L (a v3 v0) v7
def iw:=E v5 (s (a (m 2 v6) v1) v8)
def ix:=E (m 4 (a (s v4 v8) v5)) iV
def iy:=L v8 (k 358)
def iz:=L (m 2 (a (k 178) z1)) (s v8 v7)
def i:=T (a (a (a (a (a (a iD (m 794500052 v9)) (m 1182670270 v10)) (m 10 v11)) (m 1403691385 v12)) (m 71441665 v13)) (m 1344228392 v14)) z0
def c:=L z0 v8
def gE:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def b:=L v1 v0
def q:=L z0 v11
def I:=L z0 v9
def J:=L z0 v10
def bh:=L z0 v5
def dc:=L (a v6 v5) (a v4 v0)
def M:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def t:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def gh:=E (a (s v3 v4) v7) z0
def f:=L z0 v12
def bm:=L z0 v13
def cn:=L z0 v14
def b7:=L (k 512) v11
def bZ:=L (m 0 (k 512)) v14
def j:=L (n (k 512)) v12
def d:=L (m 2 v5) v10
def bf:=L (a v2 v5) z1
def cU:=L v5 (a v3 v0)
def N:=L (a (a v6 v0) v2) z1
def fe:=L (m 2 v2) (a v3 v0)
def ff:=L z0 (a (a v3 v7) v0)
def gi:=L iB (n (k 512))
def z:=L (n (k 512)) v13
def x:=L iN v14
def l:=L iN v13
def gH:=L iB iN
def gI:=L (a iW (m 1 iB)) v14
def dd:=L (a (a (s (s iF (k 34)) (m 31 v0)) v15) v6) v9
def co:=L (s (m 2 v7) (m 2 v0)) v15
def bJ:=L v7 (a v4 v0)
def w:=E iB (k 512)
def cp:=L (s (a (a (s (m 5 (a (a iF v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def D:=L (m (-3) (k 512)) v14
def gK:=L iO (m 4 (k 258))
def gL:=L z0 v15
def gM:=L (m 4 (a (k 258) z1)) iO
def bC:=L (s (a (s (m 5 (a (a iF v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def e:=L v6 z1
def b2:=L v15 (a (a (m 2 v4) v0) z1)
def dO:=L v3 (s v15 (m 2 v7))
def bb:=L z0 v6
def r:=L v10 z0
def cV:=L (a v4 (m 2 v7)) (m 2 v15)
def dP:=L (s iC (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bD:=L v15 z1
def fg:=L z0 (a iG iX)
def A:=L (a v0 v2) z1
def gj:=L z0 (a iG iT)
def cD:=L z0 (a iG iQ)
def fh:=L z0 (a (m 6 iG) iI)
def gk:=L z0 (a (m 12 iG) iJ)
def ca:=L (s iC (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def fi:=L z0 (a iH iX)
def cW:=L v6 z0
def fj:=L z0 (a iH iU)
def fk:=L z0 (a iH iQ)
def fl:=L z0 (a (m 6 iH) iI)
def fm:=L z0 (a (m 12 iH) iJ)
def fo:=L z0 (a iG iU)
def gP:=L v15 (m 2 v4)
def dQ:=L (s iC (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def cb:=L (s iC (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def cq:=L v6 v4
def gR:=L z0 (a iH iT)
def cc:=L (s iC (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cd:=E iB iE
def bs:=L iW v14
def ci:=L iL iB
def h:=T (a (a (a (a (a (a (a (a iD (m 120 v6)) (m 794500052 v9)) (m 1182670270 v10)) (m (-13894460690) v11)) (m 10 v12)) (m 1403691385 v13)) (m 71441665 v14)) (m 1344228392 v15)) z0
def U:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def ce:=L (s v11 (k 512)) v8
def de:=L (s j0 v0) v4
def b9:=L iW v15
def dR:=L iE v11
def bi:=E v8 v11
def df:=E v11 iL
def dg:=L j0 (m 3 v8)
def fp:=L (m 4 (k 512)) v11
def fq:=L (m 4 (k 512)) v8
def dS:=L v11 v4
def dT:=L (a (k 512) v6) v4
def dU:=E v3 (s v4 v7)
def b3:=E v11 (k 512)
def cX:=L (m 4 (k 512)) v13
def cY:=L iL v14
def cE:=L (m 6 (k 512)) v15
def bg:=L v2 z0
def bQ:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def gU:=L iZ v7
def bx:=L v5 z0
def gV:=L (m 2 v5) (a v4 v0)
def gW:=L z1 v5
def fr:=L (k 2) v10
def dh:=E v2 z1
def gX:=L (m 2 iZ) (s v4 v6)
def fs:=E iB iV
def cF:=L (m 0 (k 512)) v15
def gY:=L (a (k 358) z1) v4
def bE:=L (a (a (s (s iF (k 34)) (m 31 v0)) v16) v6) v9
def b4:=L (a v2 (m 3 v5)) v16
def gm:=L (a iW (m 1 iB)) v15
def gZ:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def bt:=L z0 v16
def h1:=L iB z0
def di:=L (a j0 v16) (a v7 v4)
def ft:=L v7 v4
def h2:=L iV iB
def cZ:=L (m 7 (k 512)) iB
def bK:=L (a v0 v2) v6
def dj:=L (n (k 512)) v14
def d0:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def h3:=L v16 (k 512)
def dV:=L (m (-4) (k 512)) v15
def dW:=L iE v13
def h5:=L v16 iE
def go:=L (k 512) v14
def fu:=L v16 (s (m 4 v11) (k 512))
def dX:=L v5 z1
def gp:=L (m 2 v2) v4
def h6:=L (s v16 (k 512)) v13
def h7:=L (s v16 iE) v14
def h8:=L (a iN (m 2 v16)) v15
def cr:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def h9:=L (a v4 z1) v7
def B:=E v7 (s (a j0 v16) v4)
def gq:=E iB iL
def gr:=L (k 3) v16
def ha:=E iB (m 4 (k 512))
def ba:=L iN v15
def fv:=E v16 z1
def hb:=L (m 2 (a (k 179) z1)) (s v4 v6)
def b6:=G (m 2 (s (m 3 v4) j0)) (a (m 3 (s v16 v0)) v6)
def cs:=E iB (m 6 (k 512))
def bV:=L (s (a (a (s (m 5 (a (a iF v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def ct:=L (m (-3) (k 512)) v15
def hd:=L iO (m 4 (k 174))
def bR:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def he:=L (m 4 (a (k 174) z1)) iO
def gs:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def cG:=L iS iP
def cj:=L (s iM (m 20 iP)) (m 2 v9)
def hf:=L v9 (k 1653)
def hg:=L (a (k 1653) z1) v9
def hi:=L v3 (k 426)
def hj:=L (a (k 426) z1) v3
def hk:=L (k 2) iS
def dY:=L (s iM (m 20 iS)) (m 2 v9)
def dk:=L iP z0
def dl:=L (s (s (a (m 5 (a (a iF v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def fw:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dZ:=L (m 8 (k 512)) iB
def bn:=E v11 iE
def hl:=L iB (m 9 (k 512))
def hn:=E iB (m 10 (k 512))
def bS:=L iY iB
def cu:=L (m 2 (a (k 340) z1)) (s v4 v6)
def gu:=L iO (m 4 (k 88))
def ho:=L iZ v0
def hp:=L iO (m 4 (k 86))
def gv:=L (a (k 286) z1) v9
def gw:=L v3 (k 725)
def fx:=L (a (k 725) z1) v3
def hq:=L (a (k 355) z1) v10
def hr:=L (a (k 724) z1) v3
def hs:=L (m 2 (a (k 341) z1)) (s v4 v6)
def ht:=L v16 z0
def hu:=L v9 (k 798)
def gx:=L iZ v16
def hv:=L (a (k 798) z1) v9
def hw:=L iB (m 15 (k 512))
def hx:=E iB (m 16 (k 512))
def hy:=L (m 17 (k 512)) iB
def dm:=L (m 4 (s (s (a v16 j0) v7) v4)) v17
def hz:=L v17 (k 512)
def hA:=L v17 iE
def hB:=L v17 iL
def gy:=L (s v17 (k 512)) v13
def hC:=L (s v17 iE) v14
def hD:=L (a iN (m 2 v17)) v15
def V:Int:=698020635
def W:Int:=1344228392
def b0:Int:=1403691385
def b1:Int:=71441665
def b5:Int:=4178298280
def bc:Int:=214324995
def bd:Int:=4032685176
def be:Int:=4211074155
def bj:Int:=12534894840
def bk:Int:=397250026
def bl:Int:=3972500260
def bo:=-5654644201
def bp:Int:=357208325
def bq:Int:=6721141960
def br:Int:=7018456925
def bu:Int:=142883330
def bv:Int:=2688456784
def bw:Int:=2807382770
def bz:Int:=2094061905
def bA:Int:=3490103175
def bB:Int:=8949810635
def bF:Int:=10132480905
def bG:Int:=1182670270
def bH:Int:=1589000104
def bI:Int:=72900374763
def bL:Int:=1396041270
def bM:Int:=2365340540
def bN:Int:=26849431905
def bO:Int:=30397442715
def bP:Int:=794500052
def bT:Int:=20264961810
def bU:Int:=2383500156
def bW:Int:=1191750078
def bX:Int:=24300124921
def bY:Int:=3178000208
def cf:Int:=35799242540
def cg:Int:=36959883870
def ch:Int:=5913351350
def ck:Int:=11917500780
def cl:Int:=20891491400
def cm:Int:=8405723852
def cw:Int:=11919446572
def cx:Int:=428649990
def cy:Int:=44475940476
def cz:Int:=670875229
def cA:Int:=8065370352
def cB:Int:=8422148310
def cC:Int:=997664969
def cI:Int:=13827250533
def cJ:Int:=161852253120
def cK:Int:=198625013
def cL:Int:=23584449076
def cM:Int:=25069789680
def cN:Int:=25217171556
def cO:Int:=286270338
def cP:Int:=4188123810
def cQ:Int:=48972506737
def cR:Int:=64740901248
def cS:Int:=8070326222
def cT:Int:=89498106350
def d3:=-28273221005
def d4:Int:=1071624975
def d5:Int:=20163425880
def d6:Int:=21055370775
def d7:Int:=28881433383
def d8:Int:=3548010810
def d9:Int:=35940490893
def da:Int:=4374960770
def db:Int:=8376247620
def dn:=-2094061905
def dp:Int:=11678713254
def dq:Int:=14192043240
def dr:Int:=1432097181
def ds:Int:=16130740704
def dt:Int:=16451707078
def du:Int:=16844296620
def dv:Int:=16963932603
def dw:Int:=17714502272
def dx:Int:=1774005405
def dy:Int:=216286361229
def dz:Int:=24022990113
def dA:Int:=32341708118
def dB:Int:=33774936350
def dC:Int:=39125438413
def dD:Int:=4160488813
def dE:Int:=48600249842
def dF:Int:=5958750390
def dG:Int:=60794885430
def dH:Int:=6361210900
def dI:Int:=74476954536
def dJ:Int:=78845492525
def dK:Int:=7945000520
def dL:Int:=80442914773
def dM:Int:=857299980
def dN:Int:=88924441276
def e0:=-16963932603
def e1:=-218701124289
def e2:=-62201086211
def e3:Int:=110618004264
def e4:Int:=111457289955
def e5:Int:=115576798126
def e6:Int:=11703028823
def e7:Int:=11782078992
def e8:Int:=11887799424
def e9:Int:=129203017939
def ea:Int:=1341750458
def eb:Int:=13442283920
def ec:Int:=135099745400
def ed:Int:=135519574190
def ee:Int:=13960412700
def ef:Int:=14036913850
def eg:Int:=1428833300
def eh:Int:=147839535480
def ei:Int:=14786512312
def ej:Int:=152484445436
def ek:Int:=15440605235
def el:Int:=156501753652
def em:Int:=15890001040
def en:Int:=1628020796
def eo:Int:=16280207960
def ep:Int:=16713193120
def er:Int:=17740054050
def es:Int:=179609818988
def et:Int:=194476945536
def eu:Int:=196208692464
def ev:Int:=199956365167
def ew:Int:=2044513351
def ey:Int:=21639489957
def ez:Int:=21994909335
def eA:Int:=23209437062
def eB:Int:=23620529603
def eC:Int:=23653405400
def eD:Int:=23835001560
def eE:Int:=26884567840
def eF:Int:=27788921380
def eG:Int:=28507179944
def eH:Int:=285766660
def eI:Int:=288275881356
def eJ:Int:=335945884476
def eK:Int:=356353741421
def eL:Int:=41481751599
def eM:Int:=41782982800
def eN:Int:=4224803489
def eO:Int:=44749053175
def eP:Int:=45961281080
def eQ:Int:=460723332
def eR:Int:=46714853016
def eS:Int:=50139579360
def eT:Int:=50662404525
def eU:Int:=51924858405
def eV:Int:=52499529240
def eW:Int:=52753136997
def eX:Int:=5376913568
def eY:Int:=554152949
def eZ:Int:=5614765540
def f0:Int:=591335135
def f1:Int:=6361210501
def f2:Int:=647409012480
def f3:Int:=6728575764
def f4:Int:=67285757640
def f5:Int:=67975586191
def f6:Int:=714416650
def f7:Int:=75686357192
def f8:Int:=76328446076
def f9:Int:=7678226985
def fa:Int:=785858315
def fb:Int:=80545461592
def fc:Int:=8356596560
def fd:Int:=98447916985
def fI:=-135952200491
def fJ:=-33927865206
def fK:=-37809567386
def fL:=-72900374763
def fM:Int:=0xe97b094d80
def fN:Int:=0xf47850d9e0
def fO:Int:=101324809050
def fP:Int:=118267027000
def fQ:Int:=120114950565
def fR:Int:=1231996129000
def fS:Int:=129207067816
def fT:Int:=129481802976
def fU:Int:=134422839200
def fV:Int:=140369138500
def fW:Int:=143196970160
def fX:Int:=1441973433900
def fY:Int:=1536007442000
def fZ:Int:=162119694480
def g0:Int:=167524952400
def g1:Int:=2122344107570
def g2:Int:=283840864800
def g3:Int:=289965677445
def g4:Int:=2956790709600
def g5:Int:=305313784304
def g6:Int:=322614814080
def g7:Int:=336885932400
def g8:Int:=3686417860800
def g9:Int:=417829828000
def ga:Int:=437496077000
def gb:Int:=5765517627120
def gc:Int:=667922135495
def gd:Int:=740799715990
@[reducible] def c0:List FQ.C:=[p [gf,gg] [1,1],p [gg,gf] [1,1],p [h0,hG] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fA,fD,hY] [4,1,1],p [fA,fD,i8] [4,1,1],p [fA,fD,il] [4,1,1],p [cv,gF,gG] [1,1,1],p [o,gJ,gN] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [gO,gQ] [1,1],p [gS,gT] [1,1],p [gl,gn] [1,1],p [gn,gl] [1,1],p [cv,h4,d1,hc] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [cv,hh,hm,fy,fz] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [cv,hE,hF,hH,hI,hJ,hK] [10,12,-6,1,-6,2,10],p [cv,b8,hL,hM,hN,hO] [2,1,1,1,-3,1],p [cv,b8,d2,cH,hP,hQ,hR] [5,3,3,3,1,-4,6],p [cv,b8,d2,hS,gz,hT,hU] [5,3,3,1,-4,3,6]]
@[reducible] def c5:List FQ.C:=[p [o,b8,d2,cH,fB,fC,fE,hV,fF] [1,51,43,2,2,1,4,-1,1],p [o,b8,d2,cH,fB,fC,fE,hW,fF] [1,51,43,2,2,1,4,-1,1],p [o,b8,d2,cH,fB,fC,fE,hX,fF] [1,51,43,2,2,1,4,1,1],p [o,fG,g,cH,gA,fH,gB,gC,hZ] [14,6,1,2,2,2,5,-1,1],p [o,fG,g,cH,gA,fH,gB,gC,i0] [14,6,1,2,2,2,5,-1,1],p [o,i1,i2,i3,i4,i5,i6,i7,fy] [16,3,1,6,6,32,6,3,126],p [o,fG,i9,ia,ib,gz,ic,ie] [12,8,4,4,12,8,3,12],p [ig,ih,ii,ij,ik,gD,fy,im] [12,36,24,9,4,4,28,36]]
@[reducible] def c6:List FQ.C:=[p [cv,b8,d2,cH,y,io,ip,iq,ir,it] [10,14,6,6,2,2,12,-6,1,10],p [o,b8,g,iu,fH,iv,iw,ix,iy,iz] [14,6,2,2,12,6,-6,1,16,6]]
@[reducible] def c7:List FQ.C:=[p [i,c,o,gE,b,q,I,J,bh,dc,M,t,gh,f,bm,cn] [5,bA,39129128880,399,cl,50,bl,ch,39472548628,61852261220,39472548229,60527444271,-33642877224,br,bp,bq],p [i,c,o,gE,b,I,J,bh,dc,M,t,gh,f,bm,b7,bZ] [5,bA,39129128880,399,cl,bl,ch,39472548628,61852261220,39472548229,60527444271,-33642877224,br,bp,50,bq],p [i,c,j,o,b,q,I,d,bf,cU,N,fe,ff,gi,z,x] [4,2792082540,eZ,fS,ep,40,bY,4730681080,25623746840,45974738240,fT,2447219092,81059847240,25641875379,eH,eX],p [i,c,j,l,o,b,I,d,bf,cU,N,fe,ff,gi,b7,bZ] [4,2792082540,eZ,eH,fS,ep,bY,4730681080,25623746840,45974738240,fT,2447219092,81059847240,25641875379,40,eX],p [i,c,j,l,o,b,q,I,d,bf,cU,N,fe,ff,gH,gI] [4,2792082540,eZ,eH,fS,ep,40,bY,4730681080,25623746840,45974738240,fT,2447219092,81059847240,20264961811,eX]]
@[reducible] def c8:List FQ.C:=[p [i,c,j,l,g,y,b,q,dd,M,t,co,bJ,w,cp,D,gK] [31,21638639685,43514432935,2214691615,605971242176,203740113689,129527246680,310,10662277396,263476905469,659508669119,80498398476,520745484964,-213143259123,13967224216,41671080152,19206118494],p [i,c,j,l,g,y,gL,b,q,dd,N,M,t,bJ,w,D,gM] [1,V,b0,b1,9184680168,8137150967,bP,b5,10,bP,13967224216,bB,8658915841,12980574116,-3271144045,W,bG],p [i,c,j,l,g,y,b,dd,N,M,t,co,bJ,w,cp,b7,bZ] [2,bL,bw,bu,31970068441,15312956197,fc,cC,9603059247,17308286135,33875215462,3954340644,29879169644,-11272969170,f0,20,bv],p [i,c,j,l,g,y,b,q,N,M,t,co,bJ,w,bC,cp,D] [6,cP,cB,cx,f5,ez,cM,60,eW,eU,f7,eD,e5,fK,cC,dx,cA],p [i,c,j,l,g,y,b,N,M,t,co,bJ,w,bC,cp,b7,bZ] [6,cP,cB,cx,f5,ez,cM,eW,eU,f7,eD,e5,fK,cC,dx,60,cA],p [i,c,j,l,e,g,b,q,b2,J,bh,N,M,w,bC,dO,D] [12,db,du,dM,eG,e8,eS,120,eI,dq,eV,eu,eh,fI,bY,eJ,ds],p [i,c,j,l,e,g,b,b2,J,bh,N,M,w,bC,dO,b7,bZ] [12,db,du,dM,eG,e8,eS,eI,dq,eV,eu,eh,fI,bY,eJ,120,ds],p [i,c,j,l,bb,g,y,b,q,d,t,w,r,cV,dP,D,bD] [1,V,b0,b1,1123066687,15069537082,18969796678,b5,10,bF,31507267301,bo,bB,2216611796,bk,W,cm],p [i,c,j,l,bb,g,y,b,q,b2,d,N,t,w,r,D,fg] [1,V,b0,b1,31838265301,dA,da,b5,10,bl,bF,cm,d9,bo,bB,W,bk],p [i,c,j,l,g,A,y,b,q,b2,J,bh,M,t,w,D,gj] [1,V,b0,b1,1366626260,eQ,3972500659,b5,10,ck,bG,12319960492,16292461151,dD,bo,W,bk],p [i,c,j,l,bb,g,A,y,b,q,d,t,w,r,cV,D,cD] [1,V,b0,b1,11515040669,dt,cm,dH,b5,10,bF,dz,bo,bB,dF,W,bk],p [i,c,j,l,bb,g,A,y,b,q,b2,d,t,w,r,D,fh] [3,bz,be,bc,2765119927,25520119674,cN,cg,bj,30,dK,bO,60151469559,e0,bN,bd,cK],p [i,c,j,l,bb,g,A,y,b,q,b2,d,t,w,r,D,gk] [6,cP,cB,cx,21420240894,82820241428,50434343112,73919767740,cM,60,dK,dG,136192940158,fJ,53698863810,cA,cK],p [i,c,j,l,bb,g,A,y,b,b2,d,t,w,r,dP,b7,bZ] [1,V,b0,b1,5556290279,dA,cm,da,b5,bl,bF,d9,bo,bB,bk,10,W],p [i,c,j,l,bb,y,b,q,d,t,bJ,w,r,ca,D,bD,fi] [5,bA,br,bp,26844334385,105932042370,cl,50,eT,114320964310,21049254235,d3,eO,eY,bq,30945560280,dr],p [i,c,j,l,y,b,q,d,M,t,w,r,ca,D,cW,bD,fj] [5,bA,br,bp,112660324795,cl,50,28748743330,21913661195,78086331305,d3,22835391980,eY,bq,16118581045,30945560280,dr]]
@[reducible] def c9:List FQ.C:=[p [i,c,j,l,y,b,q,d,M,t,w,r,ca,D,cW,bD,fk] [10,6980206350,ef,f6,196678705970,eM,100,57497486660,43827322390,156172662610,-56546442010,45670783960,2540403079,eb,39397647995,33249176940,dr],p [i,c,j,l,y,b,q,d,M,t,w,r,ca,D,cW,bD,fl] [65,45371341275,91239940025,4643708225,1378658391475,271589388200,650,316449776050,342161482775,957838419725,-367551873065,239576208500,8636085518,87374845480,188060095870,373650340020,2864194362],p [i,c,j,l,y,b,q,d,M,t,w,r,ca,D,cW,bD,fm] [70,48861444450,98258396950,5000916550,1519960659890,292480879600,700,402482406620,306791256730,0xfe8850033e,-395825094070,319695487720,10622335648,94095987440,239981106440,375953956680,dr],p [i,c,j,l,bb,g,A,y,b,q,b2,d,t,w,r,D,fg] [1,V,b0,b1,23432541449,dA,cm,da,b5,10,bl,bF,d9,bo,bB,W,bk],p [i,c,j,l,A,y,b,q,b2,d,t,w,r,D,cW,gj,fo] [50,34901031750,70184569250,3572083250,335219127020,701065130080,208914914000,500,283692078580,506624045250,832390361490,-282732210050,447490531750,67211419600,190257136710,4253353279,15609148021],p [i,c,j,l,g,A,y,b,q,d,t,w,r,ca,D,cW,cD] [1,V,b0,b1,4534206298,4433223592,16292461550,b5,10,bF,20050489853,bo,bB,cK,W,1395585176,cK],p [i,c,j,l,e,o,g,b,q,J,bh,M,t,w,ca,D,gP] [1,V,b0,b1,5958749991,11456777448,8850904246,b5,10,bG,bT,bT,dD,bo,bk,W,ck],p [i,c,j,l,e,g,b,b2,J,bh,N,M,t,w,ca,b7,bZ] [1,V,b0,b1,5498026659,9311627578,b5,ck,bG,bT,eQ,bT,dD,bo,bk,10,W],p [i,c,j,l,g,A,y,b,q,d,N,t,w,r,cV,dQ,D] [1,V,b0,b1,dt,ew,dH,b5,10,bF,f1,dz,bo,bB,dF,bk,W],p [i,c,j,l,g,A,y,b,d,N,t,w,r,cV,dQ,b7,bZ] [1,V,b0,b1,dt,ew,dH,b5,bF,f1,dz,bo,bB,dF,bk,10,W],p [i,c,j,l,bb,g,y,b,q,d,t,w,r,cb,D,fi,bD] [10,6980206350,ef,f6,142890177905,117446193880,211864084740,eM,100,fO,292906555050,-56546442010,cT,eY,eb,3418347311,78515709030],p [i,c,j,l,bb,g,y,b,q,b2,d,N,t,w,r,D,fo] [1,V,b0,b1,8003263741,8506706558,12319961290,b5,10,bl,bF,cm,20050489853,bo,bB,W,bk],p [i,c,j,l,bb,g,y,b,q,d,N,t,w,r,cb,D,cD] [11,f9,ek,fa,141664654661,145216275518,ed,eP,110,e4,fb,252335390463,e2,fd,bW,ei,bY],p [i,c,j,l,bb,g,y,b,q,b2,d,N,t,w,r,D,fh] [3,bz,be,bc,27982291483,25520119674,cg,bj,30,dK,bO,cN,60151469559,e0,bN,bd,cK],p [i,c,j,l,bb,g,b,q,b2,J,bh,N,M,t,w,D,gk] [6,cP,cB,cx,145774351746,230659776908,cM,60,dK,7096021620,26249764620,50434343112,73919767740,136192940158,fJ,cA,cK],p [i,c,j,l,y,b,q,cq,d,M,t,w,r,D,gR,fj,bD] [5,bA,br,bp,110395567475,cl,50,2264757320,28748743330,21913661195,78086331305,d3,22835391980,bq,eY,dr,30945560280]]
@[reducible] def c10:List FQ.C:=[p [i,c,j,l,g,A,y,b,q,b2,d,N,t,w,r,D,fo] [1,V,b0,b1,8506706558,8003263741,12319961290,b5,10,bl,bF,402460111,20050489853,bo,bB,W,bk],p [i,c,j,l,bb,g,A,y,b,q,d,t,w,r,cb,D,cD] [11,f9,ek,fa,61119193069,145216275518,fb,ed,eP,110,e4,252335390463,e2,fd,bW,ei,bY],p [i,c,j,l,g,A,y,b,q,d,t,bJ,w,r,cb,D,fk] [11,f9,ek,fa,22977889380,fb,ed,eP,110,e4,191216197394,61119193069,e2,fd,bW,ei,bY],p [i,c,j,l,y,b,q,cq,d,M,t,w,r,cb,D,fl,bD] [125,87252579375,175461423125,8930208125,2648341813065,522287285000,1250,135787178510,581984690810,684575422315,1815424390185,-706830525125,434150907060,8636085518,168028549000,6836694622,964354626320],p [i,c,j,l,g,A,y,b,q,d,t,bJ,w,r,cb,D,cD] [11,f9,ek,fa,22977889380,fb,ed,eP,110,e4,191216197394,61119193069,e2,fd,bW,ei,bY],p [i,c,j,l,g,A,y,b,q,b2,d,t,bJ,w,r,D,fh] [3,bz,be,bc,19989879820,cN,cg,bj,30,dK,bO,57386349632,2765119927,e0,bN,bd,cK],p [i,c,j,l,y,b,q,cq,d,M,t,w,r,cb,D,fm,bD] [130,90742682550,182479880050,9287416450,2817173076110,543178776400,1300,187708189080,747467326580,569755191070,2030244613930,-735103746130,593720191480,10622335648,174749690960,3418347311,986520744280],p [i,c,j,l,bb,g,b,q,b2,d,N,M,t,w,r,D,fg] [1,V,b0,b1,36213226071,41091629658,b5,10,bl,5757520135,cm,da,d9,bo,4574849865,W,bk],p [i,c,j,l,e,o,b,b2,J,bh,N,M,w,bC,cb,b7,bZ] [100,69802063500,fV,7144166500,g3,gd,g9,g1,fP,ga,fY,fR,-526366046010,7819674818,27995490373,1000,fU],p [i,c,j,l,bb,g,y,b,q,d,t,w,r,cc,D,fi,bD] [15,10470309525,d6,d4,190783766525,159544702350,339962245070,62674474200,150,151987213575,428276773595,-84819663015,134247159525,1108305898,d5,4850444492,126085857780],p [i,c,j,l,bb,g,y,b,q,d,N,t,w,r,cc,D,cD] [5,bA,br,bp,72789445850,82258535390,61599806450,cl,50,eT,42028619260,fQ,d3,eO,595875039,bq,1390375091],p [i,c,j,l,y,b,q,cq,d,M,t,w,r,cc,D,fj,bD] [15,10470309525,d6,d4,336728231915,62674474200,150,34501919410,86246229990,65740983585,234258993915,-84819663015,68506175940,1108305898,d5,4850444492,126085857780],p [i,c,j,l,bb,g,A,y,b,q,d,t,w,r,cc,D,cD] [5,bA,br,bp,30760826590,82258535390,42028619260,61599806450,cl,50,eT,fQ,d3,eO,595875039,bq,1390375091],p [i,c,j,l,bb,g,A,y,b,q,d,t,w,r,cc,D,fk] [5,bA,br,bp,30760826590,82258535390,42028619260,61599806450,cl,50,eT,fQ,d3,eO,595875039,bq,1390375091],p [i,c,j,l,y,b,q,cq,d,M,t,w,r,cc,D,fl,bD] [95,66311960325,133350681575,6786958175,2092191764695,396938336600,950,161923637190,449217233430,513368452545,1386631404955,-537191199095,336863557780,8636085518,127701697240,4850444492,798543765940],p [i,c,j,l,y,b,q,cq,d,M,t,w,r,cc,D,fm,bD] [50,34901031750,70184569250,3572083250,1130511513870,208914914000,500,106922323880,287487433300,219136611950,780863313050,-282732210050,228353919800,5311167824,67211419600,1212611123,420286192600]]
@[reducible] def c11:List FQ.C:=[p [i,c,j,l,e,o,b,b2,J,bh,N,M,w,bC,cc,b7,bZ] [240,g0,g7,17145999600,gc,fX,fM,gb,g2,fN,g8,g4,-1319269491170,7569023414,83986471119,2400,g6],p [i,c,j,l,g,y,b,q,dd,N,M,t,co,bJ,cd,cp,bs] [2,bL,bw,bu,31970068441,15312956197,fc,20,cC,9603059247,17308286135,33875215462,3954340644,29879169644,-11272969170,f0,bv],p [i,c,j,l,g,y,b,q,N,M,t,co,bJ,cd,bC,cp,bs] [6,cP,cB,cx,f5,ez,cM,60,eW,eU,f7,eD,e5,fK,cC,dx,cA],p [i,c,j,l,e,g,b,q,b2,J,bh,N,M,cd,bC,dO,bs] [12,db,du,dM,eG,e8,eS,120,eI,dq,eV,eu,eh,fI,bY,eJ,ds],p [i,c,j,l,bb,g,A,y,b,q,b2,d,t,cd,r,dP,bs] [1,V,b0,b1,5556290279,dA,cm,da,b5,10,bl,bF,d9,bo,bB,bk,W],p [i,c,j,l,e,g,b,q,b2,J,bh,N,M,t,cd,ca,bs] [1,V,b0,b1,5498026659,9311627578,b5,10,ck,bG,bT,eQ,bT,dD,bo,bk,W],p [i,c,j,l,g,A,y,b,q,d,N,t,cd,r,cV,dQ,bs] [1,V,b0,b1,dt,ew,dH,b5,10,bF,f1,dz,bo,bB,dF,bk,W],p [i,c,j,l,e,o,b,q,b2,J,bh,N,M,cd,bC,cb,bs] [100,69802063500,fV,7144166500,g3,gd,g9,1000,g1,fP,ga,fY,fR,-526366046010,7819674818,27995490373,fU],p [i,c,j,l,e,o,b,q,b2,J,bh,N,M,cd,bC,cc,bs] [240,g0,g7,17145999600,gc,fX,fM,2400,gb,g2,fN,g8,g4,-1319269491170,7569023414,83986471119,g6],p [i,c,j,l,g,y,b,q,dd,N,M,t,co,bJ,ci,cp,bs] [2,bL,bw,bu,31970068441,15312956197,fc,20,cC,9603059247,17308286135,33875215462,3954340644,29879169644,11272969170,f0,bv],p [i,c,j,l,g,y,b,q,N,M,t,co,bJ,ci,bC,cp,bs] [6,cP,cB,cx,f5,ez,cM,60,eW,eU,f7,eD,e5,37809567386,cC,dx,cA],p [i,c,j,l,e,g,b,q,b2,J,bh,N,M,ci,bC,dO,bs] [12,db,du,dM,eG,e8,eS,120,eI,dq,eV,eu,eh,135952200491,bY,eJ,ds],p [i,c,j,l,bb,g,A,y,b,q,b2,d,t,ci,r,dP,bs] [1,V,b0,b1,5556290279,dA,cm,da,b5,10,bl,bF,d9,5654644201,bB,bk,W],p [i,c,j,l,e,g,b,q,b2,J,bh,N,M,t,ci,ca,bs] [1,V,b0,b1,5498026659,9311627578,b5,10,ck,bG,bT,eQ,bT,dD,5654644201,bk,W],p [i,c,j,l,g,A,y,b,q,d,N,t,ci,r,cV,dQ,bs] [1,V,b0,b1,dt,ew,dH,b5,10,bF,f1,dz,5654644201,bB,dF,bk,W],p [i,c,j,l,e,o,b,q,b2,J,bh,N,M,ci,bC,cb,bs] [100,69802063500,fV,7144166500,g3,gd,g9,1000,g1,fP,ga,fY,fR,526366046010,7819674818,27995490373,fU]]
@[reducible] def c12:List FQ.C:=[p [i,c,j,l,e,o,b,q,b2,J,bh,N,M,ci,bC,cc,bs] [240,g0,g7,17145999600,gc,fX,fM,2400,gb,g2,fN,g8,g4,1319269491170,7569023414,83986471119,g6],p [h,z,e,o,A,b,U,f,I,d,bf,ce,b7,w,de,cn,b9] [2,bw,cR,e7,cw,cO,cS,20,bH,bM,cf,bL,70807619574,cz,dE,bu,bv],p [h,z,x,e,o,A,b,U,f,I,d,bf,w,de,dR,bi,b9] [2,bw,bu,cR,e7,cw,cO,cS,20,bH,bM,cf,cz,dE,70807619574,-1396041270,bv],p [h,z,x,e,o,A,b,U,f,I,d,bf,w,de,df,dg,b9] [2,bw,bu,cR,e7,cw,cO,cS,20,bH,bM,cf,cz,dE,-70342272484,465347090,bv],p [h,z,x,e,o,A,b,U,f,I,d,bf,w,de,fp,fq,b9] [2,bw,bu,cR,e7,cw,cO,cS,20,bH,bM,cf,cz,dE,69411578304,bL,bv],p [h,x,e,o,A,b,U,f,I,d,bf,ce,dS,dT,cd,bm,b9] [2,bu,42533531516,60382328834,cw,cO,cS,20,bH,bM,cf,bL,26392880110,22207369732,cz,bw,bv],p [h,c,o,b,f,I,J,cq,cU,dc,dU,b3,cX,cY,cE,bg,gD] [1,V,12036805543,b5,10,bP,bG,12105489333,519,20264961291,-6728575245,13894460690,b0,b1,W,39999997000,12105488814],p [h,c,e,g,U,f,I,J,cq,dU,bQ,b3,cX,cY,cE,gU,bx] [3,bz,72960129709,25920271532,bj,30,bU,d8,24151222163,4884062388,23945170793,41683382070,be,bc,bd,73123728900,dG],p [h,c,e,A,b,f,I,cU,gV,dU,b3,cX,cY,cE,bg,gW,fr] [1,V,32370450624,68683790,b5,10,bP,12105489333,bT,5376913569,13894460690,b0,b1,W,39931313210,32370451143,bG],p [h,c,e,o,b,U,f,I,J,bQ,b3,cX,cY,cE,dh,bx,gX] [1,V,8070325703,23560565902,814010398,3364287882,10,bP,bG,cz,13894460690,b0,b1,W,23859344556,bT,bX],p [h,c,z,e,o,b,U,f,I,J,b3,fs,cn,cF,bx,gY,bg] [2,bL,bw,cR,48462882262,cO,cS,20,bH,bM,eF,cz,bu,bv,40529923620,dE,47718689112]]
@[reducible] def c13:List FQ.C:=[p [h,z,x,e,o,A,b,f,bE,d,bf,b4,cU,ce,b7,de,gm,gZ] [2,bw,bu,59973900935,3125358274,65233729910,5178596351,20,bH,bM,465263150,bH,30566979078,bL,48310966716,37351923413,bv,3178000209],p [h,z,x,e,o,g,bt,b8,U,f,I,J,b4,ce,b7,h1,di,gm] [5,br,bp,cJ,cQ,dp,dC,cL,cy,50,bl,ch,dB,bA,79818549251,7106108573,bI,bq],p [h,z,e,o,g,bt,b8,U,f,I,J,b4,ce,b7,w,di,cn,b9] [5,br,cJ,cQ,dp,dC,cL,cy,50,bl,ch,dB,bA,79818549251,cI,bI,bp,bq],p [h,z,x,e,o,g,bt,b8,U,f,I,J,b4,w,di,dR,bi,b9] [5,br,bp,cJ,cQ,dp,dC,cL,cy,50,bl,ch,dB,cI,bI,79818549251,-3490103175,bq],p [h,z,x,e,o,g,bt,b8,U,f,I,J,b4,w,di,df,dg,b9] [5,br,bp,cJ,cQ,dp,dC,cL,cy,50,bl,ch,dB,cI,bI,-78655181526,1163367725,bq],p [h,z,x,e,o,g,bt,b8,U,f,I,J,b4,w,di,fp,fq,b9] [5,br,bp,cJ,cQ,dp,dC,cL,cy,50,bl,ch,dB,cI,bI,f8,bA,bq],p [h,z,x,e,o,A,b,f,bE,d,bf,b4,ce,dS,dT,ft,ci,b9] [1,b0,b1,27685429025,31361641575,23689375834,b5,10,bP,bG,15516121114,bP,V,13196440055,3890521547,ey,3271144045,W],p [h,z,x,e,o,A,b,f,bE,d,bf,b4,ce,dS,dT,ft,h2,b9] [1,b0,b1,27685429025,31361641575,23689375834,b5,10,bP,bG,15516121114,bP,V,13196440055,3890521547,ey,3271144045,W],p [h,z,x,e,o,A,b,f,bE,d,bf,b4,ce,dS,dT,ft,cZ,b9] [1,b0,b1,27685429025,31361641575,23689375834,b5,10,bP,bG,15516121114,bP,V,13196440055,3890521547,ey,3271144045,W],p [h,c,e,o,b,U,f,I,d,bf,b7,bK,bQ,bm,dj,d0,h3,dV] [2,bL,76660347820,10440328534,en,f3,20,bH,bM,cf,69411578304,cw,ea,bw,bu,bX,bX,bv],p [h,c,e,o,b,U,f,I,d,bf,b7,bK,bQ,dW,cn,d0,h5,cF] [2,bL,76660347820,10440328534,en,f3,20,bH,bM,cf,69411578304,cw,ea,bw,bu,bX,bX,bv],p [h,c,e,o,b,U,f,I,d,bf,bK,bQ,b3,dW,go,d0,fu,cF] [2,bL,76660347820,10440328534,en,f3,20,bH,bM,cf,cw,ea,eF,bw,bu,bX,bX,bv],p [h,c,e,A,b,U,f,I,dX,d,dU,b3,cX,cY,d0,cE,bg,fu] [2,bL,cR,137367580,cO,cS,20,bH,cf,bM,2683500916,eF,bw,bu,bX,bv,47581321532,bX],p [h,c,e,A,b,U,f,I,J,bQ,b3,cX,cY,d0,cE,dh,bx,fu] [2,bL,cR,1479118038,en,f3,20,bH,bM,ea,eF,bw,bu,bX,bv,46239571074,40529923620,bX],p [h,e,o,b,U,f,I,d,bf,dc,ce,bQ,gp,h6,h7,dR,h8,d0] [1,23708394884,6571330494,814010398,3364287882,10,bP,bG,9237565530,8662055740,V,cz,7310889513,b0,b1,3457919281,W,4163589834],p [h,c,x,e,g,b8,U,f,I,d,b4,b7,cr,h9,B,cd,bm,b9] [21,14658433335,1500274965,495352337535,60836415522,290567612597,9457625339,210,16684501092,24836075670,125297348890,327665274428,184427125569,dw,-309724474459,61617352693,29477519085,28228796232]]
@[reducible] def c14:List FQ.C:=[p [h,c,z,x,e,o,bt,b8,f,I,J,b4,b7,cr,B,gq,dV,bx] [5,bA,br,bp,117376312644,4496566261,6328211191,68060389552,50,bl,ch,22096223096,f8,cy,fL,cI,bq,35036139762],p [h,c,z,x,e,o,b8,U,f,I,dX,bf,b7,B,gq,dV,fr,gr] [5,bA,br,bp,cJ,cQ,cL,cy,50,bl,79228585954,22096223096,f8,fL,cI,bq,ch,bI],p [h,c,e,o,g,b8,U,f,I,d,b4,b7,cr,B,ha,bm,dj,ba] [15,10470309525,eK,dw,eA,ev,eN,150,ck,er,cT,228985338228,e9,e1,eL,d6,d4,d5],p [h,c,z,o,b,f,J,bE,bK,B,b3,fs,cn,cF,bx,dh,fv,hb] [1,V,b0,36462256685,b5,10,bG,bP,28789990944,ey,57173440604,-3271144045,b1,W,bT,11210006056,20844989905,60365941516],p [h,c,z,e,o,b8,U,f,I,dX,bf,b7,B,fs,cn,cF,fr,gr] [5,bA,br,cJ,cQ,cL,cy,50,bl,79228585954,22096223096,f8,fL,cI,bp,bq,ch,bI],p [h,c,x,e,bt,b,f,bE,b4,b6,B,b3,cs,bm,bV,ct,bg,hd] [39,27222804765,2786224935,448897898826,56450493367,162953632920,390,8474797011,217687939832,692521353414,1924453949139,1620706451532,-307660257891,54743964015,22510705017,52424907288,1342311943168,43918679538],p [h,c,x,e,g,A,b,f,bE,b4,b6,B,bR,b3,cs,bm,ct,he] [3,bz,bc,74659202247,36231994344,57417793762,bj,30,bU,17899621270,20068649469,44689827293,20228642578,50788438780,-9813432135,be,bd,d8],p [h,c,x,g,A,b,f,d,B,b3,cs,bm,r,gs,cG,cj,ct,hf] [10,6980206350,f6,2661432847696,2670178435296,eM,100,fO,1376412770490,2891770147880,-543175568940,ef,cT,458804258560,391254382400,52635412953,eb,97325825386],p [h,c,x,e,bt,b,f,d,b6,b3,cs,bm,r,cG,ct,hg,bg,hi] [36,25128742860,2571899940,68297847892,630800749956,150418738080,360,364769312580,32912625068,368550084568,-84623496567,50532889860,322193182860,532062874752,48392222112,28602001872,907937017248,96265258764],p [h,c,x,e,bt,b,f,d,B,b3,cs,bm,r,cG,cj,ct,bg,hj] [16,11168330160,1143066640,268050949808,161028755364,66852772480,160,fZ,27469378884,277250128808,-16594222967,22459062160,fW,124938130088,6356000416,21507654272,515061821912,295520336996],p [h,c,x,e,A,b,f,J,B,bR,b3,cs,bm,cj,ct,dh,fv,bx] [3,bz,bc,97111351872,13514142733,bj,30,d8,eB,60365941516,dN,e0,be,bW,bd,-134977917797,e6,dG],p [h,c,x,e,bt,b,f,d,b6,B,b3,cs,bm,r,hk,dY,ct,bg] [6,cP,cx,300700605041,13124882310,cM,60,dG,84200943076,215642945358,177848882552,fJ,cB,53698863810,31779612711,bU,cA,319449597831],p [h,c,x,e,g,b,f,d,bK,b6,B,b3,cs,bm,r,dk,dl,ct] [3,bz,bc,dJ,dI,bj,30,bO,et,dL,dy,ej,-28881433383,be,bN,cg,bU,bd],p [h,c,z,x,e,A,b,f,bE,bf,b4,b6,B,bR,b3,cZ,bV,b9] [18,12564371430,25266444930,1285949970,351066328981,141588733628,75209369040,180,8978984721,39298351827,90750266201,196012716455,532876948960,112090648586,531803324520,101456722530,5322016215,24196111056],p [h,c,z,x,e,g,A,b,f,d,B,bR,b3,cZ,r,cG,cj,b9] [3,bz,be,bc,73705294226,111571860151,cN,bj,30,bO,eB,48662912693,dN,dv,bN,e6,bW,bd],p [h,c,z,x,e,A,b,f,d,b6,B,bR,fw,b3,cZ,r,dY,b9] [3,bz,be,bc,109243324609,cN,bj,30,bO,2478884501,-4480847277,29654455251,16529572941,dN,dv,bN,bW,bd]]
@[reducible] def c15:List FQ.C:=[p [h,c,z,x,e,g,b,f,d,bK,b6,B,b3,cZ,r,dk,dl,b9] [3,bz,be,bc,dJ,dI,bj,30,bO,et,dL,dy,ej,d7,bN,cg,bU,bd],p [h,c,z,x,g,A,b,f,d,bK,b6,B,b3,cZ,r,dk,dl,b9] [3,bz,be,bc,dI,dJ,bj,30,bO,115631453011,dL,dy,ej,d7,bN,cg,bU,bd],p [h,c,z,x,e,A,b,f,bE,bf,b4,b6,B,bR,b3,dZ,bV,b9] [18,12564371430,25266444930,1285949970,351066328981,141588733628,75209369040,180,8978984721,39298351827,90750266201,196012716455,532876948960,112090648586,531803324520,101456722530,5322016215,24196111056],p [h,c,z,x,e,g,A,b,f,d,B,bR,b3,dZ,r,cG,cj,b9] [3,bz,be,bc,73705294226,111571860151,cN,bj,30,bO,eB,48662912693,dN,dv,bN,e6,bW,bd],p [h,c,z,x,e,b,f,d,bK,b6,B,bR,fw,b3,dZ,r,dY,b9] [3,bz,be,bc,134460496165,bj,30,bO,cN,2478884501,-4480847277,29654455251,16529572941,dN,dv,bN,bW,bd],p [h,c,z,x,e,g,b,f,d,bK,b6,B,b3,dZ,r,dk,dl,b9] [3,bz,be,bc,dJ,dI,bj,30,bO,et,dL,dy,ej,d7,bN,cg,bU,bd],p [h,z,x,e,o,g,b8,U,f,I,d,b4,cr,B,bn,bi,ba,hl] [15,d6,d4,eK,dw,eA,ev,eN,150,ck,er,cT,e9,e1,-239455647753,-10470309525,d5,eL],p [h,x,e,o,g,b8,U,f,I,d,b4,cr,B,bn,bi,ba,hn,bm] [15,d4,eK,dw,eA,ev,eN,150,ck,er,cT,e9,e1,-239455647753,-10470309525,d5,eL,d6],p [h,z,x,f,bK,b6,B,bn,bi,ba,bS,bV,bg,cu,bx,gu,d1,ho] [3,be,bc,30,7569024971,55802992193,179326477359,175030306111,dn,bd,d7,bU,112430966029,cg,48931863498,5985989814,bj,64008252779],p [h,z,x,b,f,bK,b6,B,bn,bi,ba,bS,bV,bg,cu,bx,gu,fz] [3,be,bc,64008252779,30,7569024971,55802992193,179326477359,175030306111,dn,bd,d7,bU,112430966029,cg,48931863498,5985989814,51473357939],p [h,z,x,o,bt,f,b6,B,bn,bi,ba,bS,bV,bg,cu,bx,d1,hp] [5,br,bp,86496354709,7569024971,50,95527995312,298877462265,281625143557,-3490103175,bq,48135722305,bl,199999985000,46461756508,81553105830,cl,9976649690],p [h,z,x,f,bE,b6,B,bn,bi,ba,bS,bV,bg,cu,bx,gv,d1,gw] [68,95451014180,4858033220,680,19841257837,943541470139,2950992641204,3025177325592,-47465403180,91407530656,525972398841,20105394590,2719999796000,1137280941506,1176963457180,14079351109,284124283040,683400597116],p [h,z,x,e,o,f,bE,b6,B,bn,bi,ba,bV,bg,cu,bx,d1,fx] [2,bw,bu,20626368582,47799754637,20,cC,7538949690,26571189714,49379460778,-1396041270,bv,f0,79999994000,32621242332,34616572270,fc,45091876680],p [h,z,x,e,b,f,b6,B,bn,bi,ba,bS,bV,bg,cu,bx,gv,fz] [6,cB,cx,24768548818,133829419965,60,56734411091,179073260298,210387516562,-4188123810,cA,27832917696,dx,239999982000,103849716810,103849716810,2992994907,108759630285],p [h,z,x,e,b,f,bE,b6,B,bn,bi,ba,bV,bg,cu,bx,hq,hr] [67,94047322795,4786591555,690983347497,279945984760,670,53143355500,173668498461,574589590803,1338666671447,-46767382545,90063302264,88147984,2679999799000,1250584250430,1356870961430,78886316154,879487339548],p [h,z,x,b,f,bE,dX,bK,b6,B,fw,bn,bi,ba,bS,bV,bg,hs] [8,11229531080,571533320,33426386240,80,3990659876,138466289080,22594874412,34055992875,117985341201,33733384875,340251770842,-5584165080,10753827136,45091876680,bM,297405101588,164218354203]]
@[reducible] def c16:List FQ.C:=[p [h,z,x,b,f,d,b6,B,bR,bn,bi,ba,bS,r,cj,cu,bg,ht] [4,eZ,eH,ep,40,40529923620,18856307891,106081820121,5900141371,189524168898,-2792082540,eX,22618576804,cf,bH,110625494605,136399422516,33622895408],p [h,z,x,e,g,A,b,f,d,B,bn,bi,ba,bS,r,gs,cj,hu] [10,ef,f6,1173763147200,1487669700496,1887669670496,eM,100,fO,1376412770490,2884789941530,-6980206350,eb,543175568940,cT,850058640960,52635412953,97325825386],p [h,z,x,e,b,f,d,B,bn,bi,ba,bS,r,cG,bg,gx,hv,gw] [16,22459062160,1143066640,1098932336,66852772480,160,fZ,-32912625068,145317790744,-11168330160,21507654272,34867724163,fW,258414138824,381585813176,291326763892,12712000832,31813684428],p [h,z,x,e,b,f,d,B,bn,bi,ba,bS,r,cG,cj,bg,gx,fx] [16,22459062160,1143066640,268050949808,66852772480,160,fZ,27469378884,266081798648,-11168330160,21507654272,16594222967,fW,124938130088,6356000416,515061821912,161028755364,295520336996],p [h,z,x,e,A,b,f,J,B,bR,bn,bi,ba,bS,cj,dh,fv,bx] [3,be,bc,97111351872,13514142733,bj,30,d8,eB,60365941516,86830379371,dn,bd,dv,bW,-134977917797,e6,dG],p [h,z,x,e,o,bt,f,d,b6,B,bn,bi,ba,r,dY,bg,d1,fx] [3,be,bc,125299460258,48611012541,6562441155,30,bO,19481894734,39965742267,41593225763,dn,bd,bN,bW,143834992560,bj,67855730412],p [h,z,x,e,g,b,f,d,bK,b6,B,bn,bi,ba,bS,r,dk,dl] [3,be,bc,dJ,dI,bj,30,bO,et,dL,dy,150390383531,dn,bd,d7,bN,cg,bU],p [h,z,x,e,o,g,b8,U,f,I,d,b4,cr,B,df,dg,ba,hw] [15,d6,d4,eK,dw,eA,ev,eN,150,ck,er,cT,e9,e1,-235965544578,bA,d5,eL],p [h,e,o,b8,U,f,I,d,b4,b6,cr,B,df,dg,ba,hx,bm,dj] [36,850607091998,56440467690,459006783045,3176697255,360,28602001872,42576129720,214795455240,11604718531,303124411935,-483105711582,-529182207688,db,48392222112,92593372719,50532889860,2571899940],p [h,z,x,e,g,A,b,f,J,bE,b4,b6,B,bR,df,dg,ba,hy] [3,be,bc,72293861707,22039951104,59783134302,bj,30,d8,bU,bT,22433990009,49420508373,15497961498,49392397510,V,bd,9813432135],p [h,z,x,e,o,b8,U,f,I,d,b4,b6,cr,B,bR,fp,fq,ba] [12,du,dM,324688307430,142271319522,29544430723,1058899085,120,9534000624,dq,71598485080,24444544559,39312555499,-37577406902,61728915146,6199463760,db,ds]]
@[reducible] def c17:List FQ.C:=[p [h,c,e,o,g,bt,b,U,f,I,J,b4,b7,bQ,bm,dj,dm,hz,dV] [20,ee,f2,es,eR,el,eo,f4,200,em,eC,ec,g5,e3,28073827700,eg,bI,bI,eE],p [h,c,e,o,g,bt,b,U,f,I,J,b4,b7,bQ,dW,cn,dm,hA,cF] [20,ee,f2,es,eR,el,eo,f4,200,em,eC,ec,g5,e3,28073827700,eg,bI,bI,eE],p [h,c,e,o,g,bt,b,U,f,I,J,b4,b7,bQ,dW,go,dm,hB,cF] [20,ee,f2,es,eR,el,eo,f4,200,em,eC,ec,g5,e3,28073827700,eg,bI,bI,eE],p [h,c,e,o,b,U,f,I,J,bh,b4,dc,bQ,gp,gy,hC,b3,dm,cE] [3,bz,68850792243,24719541477,2442031194,10092863646,30,bU,d8,20570463999,17701596600,28260559629,7913157887,15137154134,be,bc,6280188870,4425399150,bd],p [h,e,o,g,bt,b,U,f,I,J,b4,ce,bQ,bm,dj,gy,dR,hD,dm] [20,f2,es,eR,el,eo,f4,200,em,eC,ec,ee,e3,8942588617,eg,19131239083,319274197004,eE,bI]]
end _F662_2
private theorem _k40:FQ.allOk 1 _F662_2.c0=true:=by decide +kernel
private theorem _k41:FQ.allOk 2 _F662_2.c1=true:=by decide +kernel
private theorem _k42:FQ.allOk 3 _F662_2.c2=true:=by decide +kernel
private theorem _k43:FQ.allOk 4 _F662_2.c3=true:=by decide +kernel
private theorem _k44:FQ.allOk 6 _F662_2.c4=true:=by decide +kernel
private theorem _k45:FQ.allOk 8 _F662_2.c5=true:=by decide +kernel
private theorem _k46:FQ.allOk 9 _F662_2.c6=true:=by decide +kernel
private theorem _k47:FQ.allOk 15 _F662_2.c7=true:=by decide +kernel
private theorem _k48:FQ.allOk 16 _F662_2.c8=true:=by decide +kernel
private theorem _k49:FQ.allOk 16 _F662_2.c9=true:=by decide +kernel
private theorem _k50:FQ.allOk 16 _F662_2.c10=true:=by decide +kernel
private theorem _k51:FQ.allOk 16 _F662_2.c11=true:=by decide +kernel
private theorem _k52:FQ.allOk 16 _F662_2.c12=true:=by decide +kernel
private theorem _k53:FQ.allOk 17 _F662_2.c13=true:=by decide +kernel
private theorem _k54:FQ.allOk 17 _F662_2.c14=true:=by decide +kernel
private theorem _k55:FQ.allOk 17 _F662_2.c15=true:=by decide +kernel
private theorem _k56:FQ.allOk 17 _F662_2.c16=true:=by decide +kernel
private theorem _k57:FQ.allOk 18 _F662_2.c17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x262tr1:MixRules62 .psi 512 ⟨36480065633,32301767353,-39999997000,6728575764,25641875379,-32370450744,-5376913569,0,698020635,120,794500052,1182670270,-13894460690,10,1403691385,71441665,0⟩ 1344228392:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m8:=h.pay.floor;have m9:=h.pay.pos;have x0:=h.q.he.1;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x3:=h.q.hv.2;have x4:=h.q.hc;have x5:=h.q.hL;have x6:=h.q.hi;have x7:=h.q.hr;have x9:=h.q.hX;have u1:=h.limit;have u2:=h.cz;have u3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,y0,o7,t9⟩|⟨q4,y0⟩|⟨q4,y0⟩|⟨q4,y0⟩|⟨q4,y0⟩
  ·have fee73:=pickZero73_0 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩
   ·exact FQ.g15 _k47 0 x4 x6 h.q.hs u3 u2 m9 m6 un ue ezr erz q4 y0 o7 y8
   ·exact FQ.g15 _k47 1 x4 x6 h.q.hs u3 m9 m6 un ue ezr erz q4 y0 o7 y8 o6
  ·have fee73:=pickZero73_1 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f8 _k45 0 x0 x2 x3 h.b0 h.so az hz.hw q4 q3)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k40 0 q3 q0)
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases splitGap53 h.modT (by decide) (258) with q5|q5
      ·exact FQ.g16 _k48 0 x4 x5 x9 x2 x7 u3 u2 m8 ezr erz az hz.hw q4 q7 q1 q5
      ·exact FQ.g16 _k48 1 x4 x5 x9 x2 x7 h.q.ha u3 u2 m8 ez ezr erz hz.hw q4 q1 q5
     ·exact FQ.g16 _k48 2 x4 x5 x9 x2 x7 u3 m8 ez ezr erz az hz.hw q4 q7 q1 y5
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k40 0 q0 q6)
     ·rcases fee73 with ⟨q5,y9⟩|⟨q5,y9,o0⟩
      ·exact FQ.g16 _k48 3 x4 x5 x9 x2 x7 u3 u2 ez ezr erz az hz.hw q4 q3 q1 y9
      ·exact FQ.g16 _k48 4 x4 x5 x9 x2 x7 u3 ez ezr erz az hz.hw q4 q3 q1 y9 o0
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·exact FQ.g16 _k48 5 x4 x5 x9 x1 x2 u3 u2 u1 m6 un ez ezr q4 q3 q7 q1
     ·exact FQ.g16 _k48 6 x4 x5 x9 x1 x2 u3 u1 m6 un ez ezr q4 q3 q7 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k40 1 q0 q5)
      ·exact False.elim (FQ.f3 _k42 0 q7 q5)
      ·exact FQ.g16 _k48 7 x4 x5 x9 x0 x2 x7 u3 u2 ut erz q4 q0 y4 q9 q1 q5
      ·exact FQ.g16 _k48 8 x4 x5 x9 x0 x2 x7 u3 u2 u1 ut ez erz q4 q0 q1 q5
      ·exact FQ.g16 _k48 9 x4 x5 x9 x2 x3 x7 u3 u2 u1 m6 un ezr erz q4 q1 q5
      ·exact FQ.g16 _k48 10 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 y4 q1 q5
      ·exact FQ.g16 _k48 11 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q5
      ·exact FQ.g16 _k48 12 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q5
     ·exact FQ.g16 _k48 13 x4 x5 x9 x0 x2 x3 x7 u3 u1 ut erz q4 q0 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero66 with q5|q5|q5|q5
      ·exact False.elim (FQ.f1 _k40 1 q0 q5)
      ·exact False.elim (FQ.f3 _k42 0 q7 q5)
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k40 1 q0 q2)
       ·exact False.elim (FQ.f3 _k42 0 q7 q2)
       ·rcases h.zero67 with y3|y3|y3|⟨y3,t1⟩|y3|y3|y3
        ·exact False.elim (FQ.f1 _k40 1 q0 y3)
        ·exact False.elim (FQ.f3 _k42 0 q7 y3)
        ·exact FQ.g16 _k48 14 x4 x5 x9 x0 x7 u3 u2 ut erz hz.hw q4 q0 q9 q1 q2 y3
        ·exact FQ.g16 _k48 15 x4 x5 x9 x7 u3 u2 ut ezr erz q4 q0 q9 q1 q5 q2 t1
        ·exact FQ.g16 _k49 0 x4 x5 x9 x7 u3 u2 ut ezr erz q4 q0 q9 q1 q5 q2 y3
        ·exact FQ.g16 _k49 1 x4 x5 x9 x7 u3 u2 ut ezr erz q4 q0 q9 q1 q5 q2 y3
        ·exact FQ.g16 _k49 2 x4 x5 x9 x7 u3 u2 ut ezr erz q4 q0 q9 q1 q5 q2 y3
       ·exact FQ.g16 _k49 3 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k49 4 x4 x5 x9 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q5 q2 o1
       ·exact FQ.g16 _k49 5 x4 x5 x9 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k48 11 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k48 12 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
      ·exact FQ.g16 _k49 6 x4 x5 x9 x1 x6 x2 u3 u2 m6 un ezr erz q4 q9 q1 q5
     ·exact FQ.g16 _k49 7 x4 x5 x9 x1 x2 u3 u1 m6 un ez ezr erz q4 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·exact FQ.g16 _k49 8 x4 x5 x9 x2 x3 x7 u3 u2 ut ez erz q4 q0 y4 q9 q1
     ·exact FQ.g16 _k49 9 x4 x5 x9 x2 x3 x7 u3 ut ez erz q4 q0 y4 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k40 1 q0 q5)
      ·exact False.elim (FQ.f3 _k42 0 q7 q5)
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k40 1 q0 q2)
       ·exact False.elim (FQ.f3 _k42 0 q7 q2)
       ·exact FQ.g16 _k49 10 x4 x5 x9 x0 x2 x7 u3 u2 ut erz q4 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k48 8 x4 x5 x9 x0 x2 x7 u3 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k49 11 x4 x5 x9 x0 x2 x7 u3 u2 u1 ut ez erz q4 q0 q1 o1
       ·exact FQ.g16 _k49 12 x4 x5 x9 x0 x2 x7 u3 u2 ut ez erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k49 13 x4 x5 x9 x0 x2 x7 u3 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k49 14 x4 x5 x9 x0 x2 u3 u2 u1 m6 un ez ezr erz q4 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k40 1 q0 q2)
       ·exact False.elim (FQ.f3 _k42 0 q7 q2)
       ·exact FQ.g16 _k49 15 x4 x5 x9 x7 u3 u2 re ut ezr erz q4 q0 q1 q5 y9 q2
       ·exact FQ.g16 _k48 8 x4 x5 x9 x0 x2 x7 u3 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k50 0 x4 x5 x9 x2 x3 x7 u3 u2 u1 ut ez erz q4 q0 q1 o1
       ·exact FQ.g16 _k50 1 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k48 11 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k48 12 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
      ·exact FQ.g16 _k50 2 x4 x5 x9 x2 x3 x7 u3 u2 ut erz hz.hw q4 q0 q9 q1 q5
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k40 1 q0 q2)
       ·exact False.elim (FQ.f3 _k42 0 q7 q2)
       ·exact FQ.g16 _k50 3 x4 x5 x9 x7 u3 u2 re ut ezr erz q4 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k48 8 x4 x5 x9 x0 x2 x7 u3 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k50 0 x4 x5 x9 x2 x3 x7 u3 u2 u1 ut ez erz q4 q0 q1 o1
       ·exact FQ.g16 _k50 4 x4 x5 x9 x2 x3 x7 u3 u2 ut erz hz.hw q4 q0 q9 q1 q2
       ·exact FQ.g16 _k50 5 x4 x5 x9 x2 x3 x7 u3 u2 u1 ut erz hz.hw q4 q0 q1 q2
       ·exact FQ.g16 _k48 12 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k40 1 q0 q2)
       ·exact False.elim (FQ.f3 _k42 0 q7 q2)
       ·exact FQ.g16 _k50 6 x4 x5 x9 x7 u3 u2 re ut ezr erz q4 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k50 7 x4 x5 x9 x0 x2 u3 u2 u1 ut ez ezr erz q4 q0 q1 q2
       ·exact FQ.g16 _k50 0 x4 x5 x9 x2 x3 x7 u3 u2 u1 ut ez erz q4 q0 q1 o1
       ·exact FQ.g16 _k50 1 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k48 11 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k48 12 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
     ·exact FQ.g16 _k50 8 x4 x5 x9 x1 x6 u3 u1 m6 un ez ezr q4 q3 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k40 1 q0 q5)
      ·exact False.elim (FQ.f3 _k42 0 q7 q5)
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k40 1 q0 q2)
       ·exact False.elim (FQ.f3 _k42 0 q7 q2)
       ·exact FQ.g16 _k50 9 x4 x5 x9 x0 x2 x7 u3 u2 ut erz q4 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k48 8 x4 x5 x9 x0 x2 x7 u3 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k49 11 x4 x5 x9 x0 x2 x7 u3 u2 u1 ut ez erz q4 q0 q1 o1
       ·exact FQ.g16 _k50 10 x4 x5 x9 x0 x2 x7 u3 u2 ut ez erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k49 13 x4 x5 x9 x0 x2 x7 u3 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k49 14 x4 x5 x9 x0 x2 u3 u2 u1 m6 un ez ezr erz q4 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k40 1 q0 q2)
       ·exact False.elim (FQ.f3 _k42 0 q7 q2)
       ·exact FQ.g16 _k50 11 x4 x5 x9 x7 u3 u2 re ut ezr erz q4 q0 q9 q1 y9 q2
       ·exact FQ.g16 _k48 8 x4 x5 x9 x0 x2 x7 u3 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k50 0 x4 x5 x9 x2 x3 x7 u3 u2 u1 ut ez erz q4 q0 q1 o1
       ·exact FQ.g16 _k50 12 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k48 11 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k48 12 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
      ·exact FQ.g16 _k50 13 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q5
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k40 1 q0 q2)
       ·exact False.elim (FQ.f3 _k42 0 q7 q2)
       ·exact FQ.g16 _k50 14 x4 x5 x9 x7 u3 u2 re ut ezr erz q4 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k48 8 x4 x5 x9 x0 x2 x7 u3 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k50 0 x4 x5 x9 x2 x3 x7 u3 u2 u1 ut ez erz q4 q0 q1 o1
       ·exact FQ.g16 _k50 12 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k48 11 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k48 12 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k40 1 q0 q2)
       ·exact False.elim (FQ.f3 _k42 0 q7 q2)
       ·exact FQ.g16 _k50 15 x4 x5 x9 x7 u3 u2 re ut ezr erz q4 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k50 7 x4 x5 x9 x0 x2 u3 u2 u1 ut ez ezr erz q4 q0 q1 q2
       ·exact FQ.g16 _k50 0 x4 x5 x9 x2 x3 x7 u3 u2 u1 ut ez erz q4 q0 q1 o1
       ·exact FQ.g16 _k50 12 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k48 11 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k48 12 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
     ·exact FQ.g16 _k51 0 x4 x5 x9 x1 x6 u3 u1 m6 un ez ezr q4 q3 q9 q1 y5
  ·have fee73:=pickZero73_2 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f8 _k45 1 x0 x2 x3 h.b0 h.so az hz.hw q4 q3)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k40 0 q3 q0)
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k51 1 x4 x5 x9 x2 x7 u3 u2 m8 ez ezr erz az hz.hw q4 q7 q1
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k40 0 q0 q6)
     ·rcases fee73 with ⟨q5,y9⟩
      ·exact FQ.g16 _k51 2 x4 x5 x9 x2 x7 u3 u2 ez ezr erz az hz.hw q4 q3 q1 y9
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k51 3 x4 x5 x9 x1 x2 u3 u2 u1 m6 un ez ezr q4 q3 q7 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k51 4 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k51 5 x4 x5 x9 x1 x2 u3 u2 u1 m6 un ez ezr erz q4 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k51 6 x4 x5 x9 x2 x3 x7 u3 u2 ut ez erz q4 q0 y4 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k51 7 x4 x5 x9 x1 x6 u3 u2 u1 m6 un ez ezr q4 q3 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k51 8 x4 x5 x9 x1 x6 u3 u2 u1 m6 un ez ezr q4 q3 q9 q1
  ·have fee73:=pickZero73_3 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f8 _k45 2 x0 x2 x3 h.b0 h.so az hz.hw q4 q3)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k40 0 q3 q0)
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k51 9 x4 x5 x9 x2 x7 u3 u2 m8 ez ezr erz az hz.hw q4 q7 q1
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k40 0 q0 q6)
     ·rcases fee73 with ⟨q5,y9⟩
      ·exact FQ.g16 _k51 10 x4 x5 x9 x2 x7 u3 u2 ez ezr erz az hz.hw q4 q3 q1 y9
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k51 11 x4 x5 x9 x1 x2 u3 u2 u1 m6 un ez ezr q4 q3 q7 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k51 12 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k51 13 x4 x5 x9 x1 x2 u3 u2 u1 m6 un ez ezr erz q4 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k51 14 x4 x5 x9 x2 x3 x7 u3 u2 ut ez erz q4 q0 y4 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k51 15 x4 x5 x9 x1 x6 u3 u2 u1 m6 un ez ezr q4 q3 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k52 0 x4 x5 x9 x1 x6 u3 u2 u1 m6 un ez ezr q4 q3 q9 q1
  ·have fee73:=pickZero73_4 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q3,y1,y6⟩|⟨q3,y1,y6⟩|⟨q3,y1⟩
   ·exact FQ.g15 _k47 2 x4 x5 x6 u3 u2 m9 ut uv uk ez kz kwz q4 y1 y6
   ·exact FQ.g15 _k47 3 x4 x5 x9 x6 u3 m9 ut uv uk ez kz kwz q4 y1 y6
   ·exact FQ.g15 _k47 4 x4 x5 x9 x6 u3 u2 m9 ut uv uk ez kz kwz q3 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m8:=h.pay.floor;have m9:=h.pay.pos;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x3:=h.q.hv.2;have x5:=h.q.hL;have x6:=h.q.hi;have x8:=h.q.ha;have x9:=h.q.hX;have u2:=h.cz;have u3:=h.bi;have u5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,y0⟩|⟨q4,y0⟩|⟨q4,y0,o7⟩|⟨q4,y0,o7⟩|⟨q4,y0⟩
  ·have fee73:=LocalBands73.low mix q4
   rcases hf with q3|q3
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g17 _k53 0 x5 x9 x1 x6 x3 u3 u2 m8 ut uv av uk cm hg q3 q7 ef
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g17 _k53 1 x5 x9 x1 x6 x2 x8 h.b0 u5 u2 m9 m6 av cm hg q4 q3 q7
  ·have fee73:=LocalBands73.one mix q4 (by decide)
   rcases hf with q3|q3
   ·rcases h.far1 hg more q4 with q0|q0
    ·rcases fee73 with ⟨q6,q1,y5⟩
     ·exact FQ.g16 _k52 1 x5 x1 x6 x3 u3 u5 u2 m9 ut uv cm hg q4 q3 q0 y5
    ·rcases h.bucket hg with q6|⟨q6,q1⟩|⟨q6,q1⟩|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k40 2 q0 q6)
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g16 _k52 2 x5 x9 x1 x6 x3 u3 u5 u2 m9 ut uv q4 q3 q0 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g16 _k52 3 x5 x9 x1 x6 x3 u3 u5 u2 m9 ut uv q4 q3 q6 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g16 _k52 4 x5 x9 x1 x6 x3 u3 u5 u2 m9 ut uv q4 q3 q6 q1 o0
   ·rcases h.far1 hg more q4 with q0|q0
    ·rcases fee73 with ⟨q6,q1,y5⟩
     ·exact FQ.g17 _k53 2 x5 x1 x6 x2 x8 h.b0 u5 u2 m9 m6 av cm hg q4 q3 q0 y5
    ·rcases h.bucket hg with q6|⟨q6,q1⟩|⟨q6,q1⟩|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k40 2 q0 q6)
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g17 _k53 3 x5 x9 x1 x6 x2 x8 h.b0 u5 u2 m9 m6 av q4 q3 q0 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g17 _k53 4 x5 x9 x1 x6 x2 x8 h.b0 u5 u2 m9 m6 av q4 q3 q6 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g17 _k53 5 x5 x9 x1 x6 x2 x8 h.b0 u5 u2 m9 m6 av q4 q3 q6 q1 o0
  ·have fee73:=LocalBands73.middle mix q4 (by decide) hp
   rcases id hp with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f3 _k42 1 q4 q3)
   ·rcases fee73 with ⟨q0,q7,y4⟩|⟨q0,q7⟩
    ·exact FQ.g16 _k52 5 x9 x1 x6 x3 u3 u5 u2 m9 ut uv cm gr her q3 y1 y4
    ·exact False.elim (FQ.f3 _k42 2 q3 q0)
   ·rcases fee73 with ⟨q0,q7,y4⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k42 3 q3 q0)
    ·exact FQ.g17 _k53 6 x5 x9 x1 x6 x3 u3 u2 m8 ut uv av cm gr her hw q3 q7
  ·have fee73:=LocalBands73.high mix q4 (by decide) (by decide)
   rcases fee73 with ⟨q3,y1⟩
   ·exact FQ.g17 _k53 7 x5 x9 x1 x6 x3 u3 u2 m8 ut uv av cm gr her hw q4 y1
  ·have fee73:=LocalBands73.high mix q4 (by decide) (by decide)
   rcases fee73 with ⟨q3,y1⟩
   ·exact FQ.g17 _k53 8 x5 x9 x1 x6 x3 u3 u2 m8 ut uv av cm gr her hw q4 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m9:=h.pay.pos;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x4:=h.q.hc;have x6:=h.q.hi;have u2:=h.cz;have u3:=h.bi;have u5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q8|q8
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) q8 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1⟩:=mixCell
     exact FQ.g18 _k57 0 x4 x1 x6 x2 h.q.ha u3 u5 u2 m9 m6 av hg hs hL hX q3 q6 q1
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q3
      obtain ⟨q5,y9⟩:=mixCell
      exact FQ.g17 _k53 9 x4 x1 x6 u3 u5 u2 m9 ut uv hg ie hs hL hX q3 q5 y9
     ·have q6:=q3
      obtain ⟨q5,y9⟩:=mixCell
      exact False.elim (FQ.f2 _k41 0 hg q7 q5)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1,y5,o8⟩:=mixCell
     exact FQ.g18 _k57 1 x4 x1 x6 x2 h.q.ha u3 u5 u2 m9 m6 av hg hs wax1 wax2 q3 q6 o8
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact FQ.g17 _k53 10 x4 x1 x6 u3 u5 u2 m9 ut uv hg ie hs wax1 wax2 q3 q5 o5
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact False.elim (FQ.f2 _k41 1 hg q7 q5)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1,y5,o8⟩:=mixCell
     exact FQ.g18 _k57 2 x4 x1 x6 x2 h.q.ha u3 u5 u2 m9 m6 av hg hs wax1 wax2 q3 q6 o8
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact FQ.g17 _k53 11 x4 x1 x6 u3 u5 u2 m9 ut uv ie hs q8 wax1 wax2 q3 q0 o5
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact False.elim (FQ.f2 _k41 2 hg q7 q5)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1,y5⟩:=mixCell
     exact FQ.g18 _k57 3 x4 x1 x6 u3 u5 u2 m9 m6 un av ue hs rv lmu xmu q8 q3 y5
    ·have q0:=q3
     obtain ⟨q6,q1,y5⟩:=mixCell
     rcases h.vCases with q5|⟨q5,y9,o0,o5,t4,t2⟩
     ·rcases nearDiv53 nuq with q2|⟨q2,o1⟩
      ·exact FQ.g17 _k53 12 x4 x1 h.q.hv.2 u3 u5 u2 m9 um ut hk q8 wax0 wax1 q3 y5 q5 q2
      ·have y3:=q2
       have t1:=o1
       rcases step53 w (0) with o2|o2
       ·exact FQ.g16 _k52 6 x4 x6 u3 u2 m9 m6 re uk ue hk q8 wax0 wax1 y5 q5 o2
       ·rcases h.uCases with o4|⟨o4,w9,w6,m1,m2⟩
        ·exact FQ.g16 _k52 7 x4 x1 x2 u5 u2 m9 m6 re hk hs q8 wax0 wax1 y5 o2 o4
        ·exact FQ.g16 _k52 8 x4 x1 h.q.hv.2 u3 u2 m9 uk ur hk q8 wax0 wax1 y5 q5 o4 w9
     ·have vr:=hv q5
      rcases nearDiv53 nuq with q2|⟨q2,o1⟩
      ·exact FQ.g17 _k53 13 x4 x1 h.q.hv.2 u3 u5 u2 m9 m6 hs q8 wax0 wax1 q3 y5 q5 t2 q2
      ·have y3:=q2
       have t1:=o1
       rcases splitGap53 h.q.hp (by decide) (0) with o2|o2
       ·exact False.elim (FQ.f2 _k41 3 x1 vr o2)
       ·exact FQ.g16 _k52 9 x4 x1 x6 u3 u5 u2 m9 m6 hs q8 wax0 wax1 y5 q5 t2 o2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·exact FQ.g18 _k57 4 x1 x6 x2 h.q.ha u3 u5 u2 m9 m6 av cm hs hL hX lmu2 q8 y2 q3
   ·exact FQ.g17 _k53 14 x1 x6 u3 u5 u2 m9 ut uv ue cm hs rv lmu2 xmu2 q8 y2 q3
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m8:=h.pay.floor;have m9:=h.pay.pos;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x3:=h.q.hv.2;have x4:=h.q.hc;have x5:=h.q.hL;have x6:=h.q.hi;have x8:=h.q.ha;have x9:=h.q.hX;have u2:=h.cz;have u3:=h.bi;have u4:=h.b0;have u5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,o3⟩|⟨q8,o3⟩|⟨q8,o3⟩
  ·have both73:=mainBands73 (by decide) (one q8) (mainY q8) (mainY q8)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k45 3 x2 x3 x8 u4 u5 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k45 4 x2 x3 x8 u4 u5 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q3,y1,y6⟩
    ·exact FQ.g17 _k53 15 x4 x9 x1 x2 u4 u5 u2 m9 ut av hg la hw high.eq wax0 wax1 y6
   ·rcases fee73 with ⟨q3,y1⟩
    ·rcases h.uCases with q0|⟨q0,q7,y4,q9,t7⟩
     ·exact FQ.g17 _k54 0 x4 x5 x9 x1 x6 x8 u4 u2 m9 m6 av hg la high.eq wax0 y1 q0
     ·exact FQ.g17 _k54 1 x4 x5 x9 x1 x6 u4 u5 u2 m9 um uv hg high.eq wax0 y1 q7 y4
   ·rcases fee73 with ⟨q3,y1,y6,y8⟩
    ·exact FQ.g17 _k54 2 x4 x1 x6 x2 u4 u5 u2 m9 ut av hg la high.eq wax0 wax1 wax2 y8
   ·rcases fee73 with ⟨q3,y1,y6⟩
    ·rcases h.uCases with q0|⟨q0,q7,y4,q9,t7⟩
     ·rcases step53 r (358) with q6|q6
      ·rcases splitGap53 h.q.hp (by decide) (178) with q5|q5
       ·exact False.elim (FQ.f9 _k46 0 x1 x2 x3 x8 u4 u5 hg high.eq wax0 q5)
       ·exact False.elim (FQ.f9 _k46 1 x2 x8 u4 u5 hg ie high.eq wax0 q6 q5)
      ·rcases h.vCases with q5|⟨q5,y9,o0,o5,t4,t2⟩
       ·exact FQ.g16 _k52 10 x4 x5 x1 x6 u3 u5 u2 m9 m6 q8 wax0 wax1 y6 q0 q6 q5
       ·rcases splitGap53 h.q.hp (by decide) (179) with q2|q2
        ·exact False.elim (FQ.f6 _k44 0 x1 hg high.eq wax0 y9 o5 q2)
        ·exact FQ.g17 _k54 3 x4 x5 x6 u3 u2 m6 m8 ie high.eq q8 wax0 wax1 y6 q0 q5 y9 q2
     ·exact FQ.g17 _k54 4 x4 x5 x1 x6 u4 u5 u2 m9 um uv hg high.eq wax0 wax1 y6 q7 y4
   ·rcases h.mains60 high with ⟨q3,y1⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩|⟨q3,y1,y6,y8,o6⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exact False.elim (FQ.f1 _k40 0 q3 q0)
     ·rcases fee73 with ⟨q6,q1,y5,_⟩
      ·rcases h.vCases with q5|⟨q5,y9,o0,o5,t4,t2⟩
       ·rcases splitGap53 h.modT (by decide) (174) with q2|q2
        ·exact FQ.g17 _k54 5 x4 x9 x1 x8 u3 u2 m8 av lm high.eq q8 wax0 wax1 q7 y5 q5 q2
        ·exact FQ.g17 _k54 6 x4 x9 x1 x2 x3 u3 u2 m8 av lm high.eq high.w2 q8 wax0 wax1 y5 q2
       ·exact False.elim (FQ.f1 _k40 0 q3 t4)
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·rcases step53 p (1653) with q6|q6
      ·exact FQ.g17 _k54 7 x4 x9 x2 x3 u3 u2 ut high.eq q8 wax0 wax1 q3 y1 y6 y8 y4 q6
      ·rcases h.vCases with q5|⟨q5,y9,o0,o5,t4,t2⟩
       ·rcases step53 k (426) with q2|q2
        ·exact FQ.g17 _k54 8 x4 x9 x1 x8 u3 u2 ut lm q8 wax0 wax1 q3 y6 y4 q6 q5 q2
        ·exact FQ.g17 _k54 9 x4 x9 x1 x8 u3 u2 ut high.eq q8 wax0 wax1 q3 y6 y8 y4 q5 q2
       ·exact FQ.g17 _k54 10 x4 x9 x1 x3 u3 u2 m6 high.eq high.w2 q8 wax0 wax1 y8 y4 q5 y9 t2
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·rcases h.vCases with q6|⟨q6,q1,y5,o8,t5,t8⟩
      ·exact FQ.g17 _k54 11 x4 x9 x1 x8 u3 u2 ut lm high.eq q8 wax0 wax1 q3 y1 y8 y4 q6
      ·exact False.elim (FQ.f6 _k44 1 x1 x6 high.w2 y6 q6 q1)
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·exact FQ.g17 _k54 12 x4 x9 x1 x2 u3 u2 ut ie lm high.eq q8 wax0 wax1 q3 y1 y8 y4
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·exact FQ.g17 _k54 12 x4 x9 x1 x2 u3 u2 ut ie lm high.eq q8 wax0 wax1 q3 y1 y8 y4
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,y1⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩|⟨q3,y1,y6,y8,o6⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k40 0 q3 q0)
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g17 _k54 13 x4 x5 x9 x1 x3 u3 u2 m8 uv av lm high.eq high.w2 q8 wax0 q7 q1
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k54 14 x4 x5 x9 x1 x2 x3 u3 u2 ut high.eq high.w2 q8 wax0 q3 y6 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k54 15 x4 x5 x9 x1 x3 u3 u2 ut lm high.eq high.w2 high.w5 q8 wax0 q3 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k55 0 x4 x5 x9 x1 x2 u3 u2 ut ie lm high.eq q8 wax0 q3 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k55 1 x4 x5 x9 x2 x3 u3 u2 ut ie lm high.eq q8 wax0 q3 y1 y8 q7
    ·rcases h.mains60 high with ⟨q3,y1⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩|⟨q3,y1,y6,y8,o6⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k40 0 q3 q0)
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g17 _k55 2 x4 x5 x9 x1 x3 u3 u2 m8 uv av lm high.eq high.w2 q8 ge8 q7 q1
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k55 3 x4 x5 x9 x1 x2 x3 u3 u2 ut high.eq high.w2 q8 ge8 q3 y6 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k55 4 x4 x5 x9 x1 u3 u2 ut ie lm high.eq high.w2 high.w5 q8 ge8 q3 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k55 5 x4 x5 x9 x1 x2 u3 u2 ut ie lm high.eq q8 ge8 q3 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k55 5 x4 x5 x9 x1 x2 u3 u2 ut ie lm high.eq q8 ge8 q3 y1 y8 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q8 with q3|⟨q3,y1⟩|q3
   ·exact FQ.g17 _k55 6 x5 x9 x1 x6 x2 u4 u5 u2 m9 ut av la high.eq q8 o3 y2 q3
   ·exact FQ.g17 _k55 7 x9 x1 x6 x2 u4 u5 u2 m9 ut av la high.eq q8 o3 y2 q3 y1
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9,t7⟩|⟨q0,q7,y4,q9,t7⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k40 0 q0 q6)
     ·rcases h.vCases with q5|⟨q5,y9,o0,o5,t4,t2⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with q2|q2
       ·exact False.elim (FQ.f6 _k44 2 x1 x2 x3 x8 lm q8 q2)
       ·rcases h.uCases with y3|⟨y3,t1,w1,m0,m4⟩
        ·rcases step53 T (355) with o2|o2
         ·rcases splitGap53 h.modT (by decide) (88) with o4|o4
          ·rcases step53 p (286) with t0|t0
           ·rcases step53 b (0) with o9|o9
            ·rcases step53 i (0) with t3|t3
             ·exact False.elim (FQ.f8 _k45 5 h.q.he.1 m8 lm high.eq high.w5 q8 q3 t0 t3)
             ·exact FQ.g17 _k55 8 x5 x9 u2 ie lm high.eq q8 o3 y2 q3 q1 q5 q2 y3 o4 o9 t3
            ·exact FQ.g17 _k55 9 x5 x9 u3 u2 ie lm high.eq q8 o3 y2 q3 q1 q5 q2 y3 o4 o9
           ·rcases step53 b (0) with o9|o9
            ·rcases splitGap53 h.modT (by decide) (86) with t3|t3
             ·exact FQ.g17 _k55 10 x5 x9 x6 x8 u2 lm high.eq q8 o3 y2 q3 q1 q5 q2 y3 o9 t3
             ·rcases step53 k (725) with w3|w3
              ·exact FQ.g17 _k55 11 x5 x9 u2 m8 lm high.eq q8 o3 y2 q3 q1 q5 q2 y3 t0 o9 w3
              ·exact FQ.g17 _k55 12 x5 x9 x1 x6 u2 m8 lm high.eq q8 o3 y2 q1 q5 q2 y3 o9 w3
            ·exact FQ.g17 _k55 13 x5 x9 x1 u3 u2 lm high.eq q8 o3 y2 q3 q1 q5 q2 y3 t0 o9
          ·exact False.elim (FQ.f2 _k41 4 un o2 o4)
         ·rcases step53 k (724) with o4|o4
          ·exact False.elim (FQ.f8 _k45 6 x2 x3 ie lm high.eq q8 q3 o4)
          ·exact FQ.g17 _k55 14 x5 x9 x1 u3 u2 m8 lm high.eq q8 o3 y2 q1 q5 q2 y3 o2 o4
        ·rcases splitGap53 h.q.hp (by decide) (341) with o2|o2
         ·exact False.elim (FQ.f6 _k44 3 x1 x2 x3 lm q8 w1 o2)
         ·exact FQ.g17 _k55 15 x5 x9 u3 u2 m8 um ie lm high.eq high.w5 q8 o3 y2 q3 q1 q5 o2
      ·exact False.elim (FQ.f1 _k40 0 q0 t4)
    ·rcases splitGap53 h.q.hp (by decide) (340) with q6|q6
     ·exact False.elim (FQ.f6 _k44 2 x1 x2 x3 x8 lm q8 q6)
     ·rcases h.vCases with q5|⟨q5,y9,o0,o5,t4,t2⟩
      ·rcases step53 a (0) with q2|q2
       ·exact FQ.g17 _k56 0 x5 x9 u3 u2 ut lm high.eq high.w2 q8 o3 y2 q3 q0 q9 q6 q5 q2
       ·rcases step53 p (798) with y3|y3
        ·exact FQ.g17 _k56 1 x5 x9 x1 x2 x3 u3 u2 ut high.eq q8 o3 y2 q3 q0 q7 q9 y3
        ·rcases step53 k (725) with o2|o2
         ·exact FQ.g17 _k56 2 x5 x9 x1 u3 u2 ut high.eq q8 o3 y2 q3 q0 y4 q5 q2 y3 o2
         ·exact FQ.g17 _k56 3 x5 x9 x1 u3 u2 ut high.eq q8 o3 y2 q3 q0 y4 q9 q5 q2 o2
      ·exact FQ.g17 _k56 4 x5 x9 x1 x3 u3 u2 m6 high.eq high.w2 q8 o3 y2 q3 q9 q5 y9 t2
    ·rcases h.vCases with q6|⟨q6,q1,y5,o8,t5,t8⟩
     ·rcases step53 b (0) with q5|q5
      ·rcases step53 i (0) with q2|q2
       ·rcases step53 k (725) with y3|y3
        ·exact False.elim (FQ.f8 _k45 7 lm high.eq q8 q3 q7 q6 q2 y3)
        ·exact FQ.g17 _k56 5 x5 x9 x1 x6 x8 u2 ut lm high.eq q8 o3 y2 q0 q9 q6 q5 y3
       ·exact False.elim (FQ.f3 _k42 4 x1 q7 q6 q2)
      ·exact False.elim (FQ.f4 _k43 0 x1 u3 q7 q6 q5)
     ·exact False.elim (FQ.f6 _k44 1 x1 x6 high.w2 y4 q6 q1)
    ·exact FQ.g17 _k56 6 x5 x9 x1 x2 u3 u2 ut ie lm high.eq q8 o3 y2 q3 q0 q7 q9
    ·exact FQ.g17 _k56 6 x5 x9 x1 x2 u3 u2 ut ie lm high.eq q8 o3 y2 q3 q0 q7 q9
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q8 with q3|⟨q3,y1,y6⟩|q3
   ·exact FQ.g17 _k56 7 x5 x9 x1 x6 x2 u4 u5 u2 m9 ut av la high.eq q8 o3 y2 q3
   ·exact FQ.g17 _k56 8 x1 x6 u4 u5 u2 m9 ut av lm la high.eq q8 o3 y2 q3 y1 y6
   ·exact FQ.g17 _k56 9 x5 x9 x1 x2 x3 u3 u2 m6 m8 av lm high.eq high.w2 q8 o3 y2 q3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k56 10 x5 x9 x1 x6 u4 u5 u2 m9 ut av lm la high.eq high.w2 q8 o3 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x262tr1
section ProofsLocalPay72PriceProofG25663x236
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F662_3
open ProximityPrize.SubmissionBinaryLower.FQ.S
def iE:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def iF:=m 4 (a (s v3 v4) v7)
def iG:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def iH:=a (a (a (a (a (a (a (m 30000003000 (s v0 v1)) (m 30000003000 v1)) (m (-29999997000) v2)) (m 5415308308 v3)) (m 19436078311 (s v4 v5))) (m (-24851370619) v6)) (m (-4303867928) (s v7 v5))) (m 566291066 v8)
def iI:=s (m 8 v3) (m 4 v7)
def iJ:=a (a iE (k 21)) (m 15 v15)
def iK:=m 2 (k 256)
def iL:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def iM:=a (a iE (k 31)) (m 15 v15)
def iN:=m 4 (a (s v4 v7) v5)
def iO:=m 3 (k 256)
def iP:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def iQ:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def iR:=s (a (m 3 v6) v2) (m 2 v0)
def iS:=s (s (s (a (m 5 (a (a iI v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def iT:=m (-2) (k 256)
def iU:=m 5 (k 256)
def iV:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def iW:=m 4 (a (s v0 v1) v2)
def iX:=s (m 4 v11) (m 2 (a v4 v0))
def iY:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def iZ:=a z0 z1
def j0:=m (-6) (k 256)
def j1:=m (-3) (k 256)
def j2:=m 2 v11
def j3:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def ff:=L (k 2) v0
def dU:=L v0 z0
def h1:=L iK v0
def hN:=E v0 (k 256)
def ed:=L (k 256) v0
def fx:=L (m 4 v0) v1
def i8:=L v1 (k 256)
def ih:=L v1 iK
def il:=L v1 iO
def cL:=L v0 z1
def gD:=L (k 2) v1
def gM:=L (s v1 v0) (m 2 z0)
def gN:=L (a (k 179) z1) v1
def gP:=L (s v1 v0) (m 2 (k 89))
def gT:=L v0 (a z1 (s v0 v1))
def gU:=L (s v0 v1) (m 2 z0)
def gV:=L (a (s v0 (m 2 v1)) z1) v2
def gW:=L v2 (s v0 (m 2 v1))
def gY:=L iK iW
def gZ:=L iW (k 256)
def gb:=E iW iK
def gc:=L iO iW
def h9:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def hc:=L v1 z0
def hh:=L iZ v2
def hl:=E v1 (s (a (m 2 v0) v2) v3)
def hq:=E (m 4 (a (s v4 v3) v1)) iU
def cK:=E v2 z1
def hB:=L (k 4) (s (m 2 v4) v1)
def hI:=L v3 (k 180)
def c:=L z0 v0
def gu:=L (k 256) v1
def hO:=E v2 (s (a (m 2 v1) v0) v3)
def hP:=L z0 (s (a (s (m 2 v3) v2) v4) v0)
def hQ:=L (m 2 (a (k 84) z1)) (s v3 v4)
def hR:=L v3 (k 170)
def hS:=E v0 (s (a (m 2 v1) v2) v3)
def gv:=E v1 (k 256)
def hT:=E (m 4 (a (s v4 v3) v0)) (m 6 (k 256))
def bo:=L v2 z0
def hU:=L v4 (k 213)
def hV:=L (a (k 170) z1) v3
def hW:=E v2 (s (a (m 2 v1) v3) v4)
def hX:=E (m 4 (a (s v5 v4) v2)) iO
def hY:=E v3 z1
def hZ:=L (k 4) (s (m 2 v5) v2)
def i0:=L (s v4 v0) (m 2 (k 115))
def d0:=L (a v1 v0) z1
def e:=L z0 v2
def fw:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def i1:=E (m 4 (a (s v3 v5) v4)) iU
def i2:=L (a (k 178) z1) v5
def i3:=L v3 (k 165)
def A:=L z0 v1
def dv:=L (a v2 v1) z1
def cz:=L z0 v3
def i4:=L (k 256) v4
def i5:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def i6:=L (s v5 v0) (m 2 (k 84))
def i7:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def i9:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def ia:=E v4 z1
def ib:=E v5 z1
def fy:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fz:=L (s (m 2 v5) (m 2 v2)) v6
def fA:=L v5 (a v7 v2)
def ic:=E iN (k 256)
def fB:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def ie:=E iN iK
def ig:=L iO iN
def fC:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def dw:=L (k 256) v6
def gw:=L (a v7 z1) v5
def fD:=E v5 (s (a (m 2 v6) v2) v7)
def ii:=E iN (m 0 (k 256))
def ij:=E iN (m 1 (k 256))
def gx:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def ik:=E v5 (s (a (m 2 v6) v1) v7)
def gy:=E iN iU
def gz:=L v7 (k 179)
def gA:=L v3 z0
def im:=L v7 (k 178)
def io:=L (k 256) v5
def ip:=E v4 (s (a (m 2 v5) v6) v7)
def iq:=E (m 4 (a (s v3 v7) v4)) iU
def ir:=L (k 3) v6
def it:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def iu:=E v5 (s (a (m 2 v1) v2) v0)
def iv:=E (m 4 (a (s v6 v0) v5)) (m 6 (k 256))
def iw:=L (k 2) (s (a (m 3 v4) v7) (m 2 v3))
def gB:=L v7 z0
def ix:=L v6 (k 213)
def W:=L z0 v4
def iy:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def gC:=L (k 256) v7
def iz:=E v6 (s (a (m 2 v7) v3) v8)
def iA:=E (m 4 (a (s v5 v8) v6)) iO
def iB:=L (s v8 v0) (m 2 (k 114))
def iC:=L (a v3 v0) v7
def iD:=E v5 (s (a (m 2 v6) v1) v8)
def gE:=E (m 4 (a (s v4 v8) v5)) iO
def gF:=L v8 (k 230)
def gG:=L (m 2 (a (k 114) z1)) (s v8 v7)
def gH:=L (s v5 v6) v5
def gI:=E v4 (s (a (m 2 v7) v5) v8)
def gJ:=E (m 4 (a (s v3 v8) v4)) iU
def gK:=L v8 (k 179)
def gL:=L (m 2 iZ) (s v5 v6)
def h:=T (a (a (a (a (a (a iH (m 581792947 v9)) (m 2285275428 v10)) (m 100 v11)) (m 1055723594 v12)) (m 23712042 v13)) (m 1004830867 v14)) z0
def b:=L z0 v8
def q:=L z0 v11
def z:=L z0 v9
def i:=L z0 v10
def b4:=L z0 v5
def cH:=L (a v6 v5) (a v4 v0)
def b5:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def r:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dd:=L z0 (a (a v3 v7) v0)
def g6:=E (a (s v3 v4) v7) z0
def f:=L z0 v12
def bj:=L z0 v13
def gO:=L z0 v14
def be:=L (k 256) v11
def bm:=L (m 0 (k 256)) v14
def j:=L (n (k 256)) v12
def o:=L (m 2 v5) v10
def bg:=L (a v2 v5) z1
def de:=L v5 (a v3 v0)
def bd:=L (a (a v6 v0) v2) z1
def fg:=L (m 2 v2) (a v3 v0)
def g7:=L iF (n (k 256))
def fh:=L (m 3 iF) v13
def gQ:=L iT v14
def gR:=L iF iT
def gS:=L (a j0 (m 1 iF)) v14
def U:=L z0 v6
def dV:=L (a (a (s (s iI (k 34)) (m 31 v0)) v15) v6) v9
def cr:=L (a v2 (m 3 v5)) v15
def cf:=L (m 2 v5) (a v4 v0)
def t:=E iF (k 256)
def y:=L (m (-4) (k 256)) v13
def cs:=L (s (a (a (s (m 5 (a (a iI v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def w:=L j1 v14
def bD:=L (s (a (s (m 5 (a (a iI v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def d:=L v6 z1
def b0:=L v15 (a (a (m 2 v4) v0) z1)
def dW:=L v3 (s v15 (m 2 v7))
def x:=L v10 z0
def dX:=L (s iG (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def df:=L v15 z1
def fi:=L z0 (a iJ j3)
def dY:=L z0 (a iJ (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def cR:=L z0 (a iJ iY)
def b1:=L (a v0 v2) z1
def bE:=L v7 (a v4 v0)
def cS:=L (a v4 (m 2 v7)) (m 2 v15)
def cT:=L z0 (a iJ iV)
def dg:=L z0 (a (m 6 iJ) iP)
def g8:=L z0 (a (m 12 iJ) iQ)
def fj:=L z0 (a iM j3)
def dZ:=L v6 z0
def cU:=L (s iG (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def fk:=L z0 (a iM iY)
def e0:=L z0 (a iM iV)
def fl:=L z0 (a (m 6 iM) iP)
def fm:=L z0 (a (m 12 iM) iQ)
def e1:=L v15 (m 2 v4)
def cV:=L v6 v4
def e2:=L (s iG (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def cW:=L (s iG (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def cX:=L (s iG (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bY:=E iF iK
def ct:=L (m (-8) (k 256)) v13
def bk:=L j0 v14
def gX:=L z0 v15
def cg:=L iO iF
def cu:=L (m (-12) (k 256)) v13
def g:=T (a (a (a (a (a (a (a (a iH (m 5000 v6)) (m 581792947 v9)) (m 2285275428 v10)) (m (-10465281951) v11)) (m 100 v12)) (m 1055723594 v13)) (m 23712042 v14)) (m 1004830867 v15)) z0
def B:=L (n (k 256)) v13
def b3:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bF:=L (s v11 (k 256)) v8
def bM:=L (m (-12) (k 256)) v14
def dh:=L (s j2 v0) v4
def bh:=L j0 v15
def cv:=L iK v11
def bU:=E v8 v11
def di:=E v11 iO
def dj:=L j2 (m 3 v8)
def fo:=L (m 4 (k 256)) v11
def fp:=L (m 4 (k 256)) v8
def e3:=L v11 v4
def e4:=L (a (k 256) v6) v4
def g9:=L (s (m 3 iF) (m 15 (k 256))) v14
def ga:=E v3 (s v4 v7)
def b6:=E v11 (k 256)
def dk:=L (m 4 (k 256)) v13
def cw:=L (m 9 (k 256)) v14
def cY:=L (m 6 (k 256)) v15
def br:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def h0:=L iZ v7
def bG:=L v5 z0
def h2:=L z1 v5
def e5:=L (k 2) v10
def h3:=L (m 2 iZ) (s v4 v6)
def fq:=E iF iO
def dl:=L (m (-4) (k 256)) v15
def h4:=L (a (k 230) z1) v4
def cx:=E iF iU
def bR:=L (m 0 (k 256)) v15
def fr:=L iZ v0
def h5:=L (a (k 178) z1) v4
def h6:=L (a (k 165) z1) v3
def gd:=L (m 2 (a (k 89) z1)) (s v4 v6)
def gf:=L (a (k 180) z1) v4
def h7:=L (n v0) v3
def bV:=L (a (a (s (s iI (k 34)) (m 31 v0)) v16) v6) v9
def b7:=L (a v2 (m 3 v5)) v16
def gg:=L (a (m (-12) (k 256)) (m 3 iF)) v14
def gh:=L (a j0 (m 1 iF)) v15
def h8:=L iF z0
def dm:=L (a j2 v16) (a v7 v4)
def bs:=L z0 v16
def fs:=L v7 v4
def ha:=L iU iF
def bZ:=L (m (-4) (k 256)) v14
def dn:=L (m 7 (k 256)) iF
def gi:=L (m (-5) (k 256)) v14
def dp:=L iX v16
def hb:=L v16 (k 256)
def e6:=L iK v13
def gj:=L iK v14
def hd:=L v16 iK
def ft:=L v16 (s (m 4 v11) (k 256))
def cI:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def he:=L (a v4 z1) v7
def V:=E v7 (s (a j2 v16) v4)
def hf:=L (m (-9) (k 256)) v14
def cZ:=L (a v0 v2) v6
def e7:=E v16 z1
def hg:=L (m 2 (a (k 115) z1)) (s v4 v6)
def gk:=L v5 z1
def gl:=L (k 3) v16
def hi:=E iF (m 4 (k 256))
def bH:=L iT v15
def hj:=L v16 z1
def hk:=L iL iR
def bv:=G (m 2 (s (m 3 v4) j2)) (a (m 3 (s v16 v0)) v6)
def ca:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ch:=E iF (m 6 (k 256))
def e8:=L (s (a (a (s (m 5 (a (a iI v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def ci:=L j1 v15
def cj:=L (s iS (m 20 iL)) (m 2 v9)
def gm:=L (a (k 213) z1) v3
def dq:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def hm:=L v9 (k 798)
def dr:=L iR iL
def hn:=L iZ v16
def ho:=L (m 2 (a (k 84) z1)) (s v4 v6)
def hp:=L (a (k 798) z1) v9
def e9:=L (s iS (m 20 iR)) (m 2 v9)
def ds:=L iL z0
def dt:=L (s (s (a (m 5 (a (a iI v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def ea:=L (m (-8) (k 256)) v14
def fu:=L (k 2) iR
def eb:=L (m 8 (k 256)) iF
def ck:=E v11 iK
def hr:=L iF (m 9 (k 256))
def hs:=E iF (m 10 (k 256))
def cJ:=L (m 11 (k 256)) iF
def ht:=L v9 (k 373)
def hu:=L (a (k 373) z1) v9
def hv:=L iF (m 15 (k 256))
def hw:=E iF (m 16 (k 256))
def hx:=L (m 17 (k 256)) iF
def cy:=L (m 4 (s (s (a v16 j2) v7) v4)) v17
def hy:=L v17 (k 256)
def hz:=L v17 iK
def hA:=L v17 iO
def fv:=L (m 2 v2) v4
def du:=L (s v17 (k 256)) v13
def hC:=L (s v16 (k 256)) v13
def gn:=L (a iT (m 2 v16)) v15
def ec:=L (a j1 (m 3 v17)) v14
def go:=L iX v17
def hD:=L (m 4 v11) v13
def hE:=L (m 4 v11) v16
def hF:=L (s v16 v17) v16
def hG:=L (m 2 iZ) (s v16 v17)
def hH:=L v4 (k 180)
def gp:=L (a iT (m 2 v17)) v15
def gq:=L (a j1 (m 3 v18)) v14
def hJ:=L (m 4 (s (s (a v16 j2) v7) v4)) v18
def hK:=L (s v18 (k 256)) v13
def gr:=L iX v18
def gs:=L (a iT (m 2 v18)) v15
def hL:=L v18 (s (m 4 v11) (k 256))
def hM:=L (m 4 v11) v18
def l:Int:=581792947
def D:Int:=2009661734
def I:Int:=1132582132
def J:Int:=200
def M:Int:=2111447188
def N:Int:=47424084
def b2:Int:=15132210383
def b8:Int:=566291066
def b9:Int:=100
def ba:Int:=1004830867
def bb:Int:=1055723594
def bc:Int:=23712042
def bf:Int:=2285275428
def bi:=-8525583624
def bl:Int:=10561659527
def bn:Int:=1163585894
def bp:Int:=142272252
def bq:Int:=6028985202
def bt:Int:=30264420766
def bu:Int:=6334341564
def bw:Int:=1200
def bx:Int:=12057970404
def bz:Int:=12668683128
def bA:Int:=18371935795
def bB:Int:=284544504
def bC:Int:=5817929470
def bI:Int:=1745378841
def bJ:Int:=3239725412
def bK:Int:=4570550856
def bL:Int:=6795492792
def bN:Int:=23271717880
def bO:Int:=3167170782
def bP:Int:=71136126
def bQ:Int:=9719176236
def bS:Int:=1327438656
def bT:Int:=3014492601
def bW:Int:=18628561826
def bX:Int:=3490757682
def cb:Int:=1698873198
def cc:Int:=41484675426
def cd:Int:=5415308308
def ce:Int:=90793262298
def cl:Int:=13828225142
def cm:Int:=24851365619
def cn:Int:=3397746396
def co:Int:=60528841532
def cp:Int:=6992702886
def cq:Int:=8726894205
def cA:=-51153501744
def cB:Int:=10465281951
def cC:Int:=10474090
def cD:Int:=111771370956
def cE:Int:=32491849848
def cF:Int:=49702731238
def cG:Int:=63369957162
def cM:Int:=149108193714
def cN:Int:=20280826764
def cO:Int:=27423305136
def cP:Int:=6855826284
def cQ:Int:=7964631936
def d1:Int:=12619375251
def d2:Int:=13711652568
def d3:Int:=2265164264
def d4:Int:=2327171788
def d5:Int:=266035629
def d6:Int:=2707654154
def d7:Int:=33069484431
def d8:Int:=4019323468
def d9:Int:=4222894376
def da:Int:=4490490814
def db:Int:=54345929292
def dc:Int:=94848168
def dx:=-102307003488
def dy:=-22046322954
def dz:Int:=10048308670
def dA:Int:=10557235940
def dB:Int:=1064142516
def dC:Int:=107882067938
def dD:Int:=13590985584
def dE:Int:=186445268472
def dF:Int:=223542741912
def dG:Int:=237120420
def dH:Int:=24115940808
def dI:Int:=25128004068
def dJ:Int:=25337366256
def dK:Int:=29427831622
def dL:Int:=29999997000
def dM:Int:=3568956641
def dN:Int:=35874548096
def dO:Int:=40230900098
def dP:Int:=4206458417
def dQ:Int:=5662910660
def dR:Int:=569089008
def dS:Int:=8122962462
def dT:Int:=8139507497
def ee:=-3397746396
def ef:=-42627918120
def eg:Int:=10206791607
def eh:Int:=1038191412
def ei:Int:=10489054329
def ej:Int:=111091983444
def ek:Int:=126739914324
def el:Int:=132623368368
def em:Int:=14669359128
def en:Int:=15111726420
def eo:Int:=15929263872
def ep:Int:=16203140470
def er:Int:=16700691600
def es:Int:=17041095352
def et:Int:=1713956571
def eu:Int:=181586524596
def ev:Int:=18263579056
def ew:Int:=183973639941
def ey:Int:=1908884969
def ez:Int:=22046322954
def eA:Int:=22139694492
def eB:Int:=228769121832
def eC:Int:=25893756057
def eD:Int:=27942842739
def eE:Int:=298216387428
def eF:Int:=30144926010
def eG:Int:=31074211412
def eH:Int:=31671707820
def eI:Int:=32406280940
def eJ:Int:=34082190704
def eK:Int:=34114305522
def eL:Int:=3427913142
def eM:Int:=35717367466
def eN:Int:=35974858584
def eO:Int:=36892140882
def eP:Int:=37634274258
def eQ:Int:=3817769938
def eR:Int:=3817781938
def eS:Int:=419433972704
def eT:Int:=44123996736
def eU:Int:=45396631149
def eV:Int:=4587410444
def eW:Int:=50477501004
def eX:Int:=55338211323
def eY:Int:=55545991722
def eZ:Int:=571318857
def f0:Int:=57981282401
def f1:Int:=64065105528
def f2:Int:=66138968862
def f3:Int:=66691409816
def f4:Int:=6981515364
def f5:Int:=711361260
def f6:Int:=71749096192
def f7:Int:=73924501063
def f8:Int:=75771099386
def f9:Int:=84843306303
def fa:Int:=85127998068
def fb:Int:=9141101712
def fc:Int:=9450862917
def fd:Int:=9587998861
def fe:Int:=9898990885
def fE:=-1132582132
def fF:=-21305787841
def fG:=-25895687083
def fH:=-7087963827
def fI:=-71751410282
def fJ:=-85255836240
def fK:=-93781419864
def fL:Int:=104890543290
def fM:Int:=113721474468
def fN:Int:=119999948000
def fO:Int:=127320420410
def fP:Int:=134226426638
def fQ:Int:=134797281280
def fR:Int:=138972492036
def fS:Int:=186285618260
def fT:Int:=204914180086
def fU:Int:=224631931118
def fV:Int:=232857022825
def fW:Int:=279428427390
def fX:Int:=282407423220
def fY:Int:=284285879350
def fZ:Int:=306856355100
def g0:Int:=326075575752
def g1:Int:=341143055220
def g2:Int:=353940385189
def g3:Int:=407764173085
def g4:Int:=444286487937
def g5:Int:=553382113230
@[reducible] def c0:List FQ.C:=[p [ff,dU] [1,1],p [dU,ff] [1,1],p [h1,hN] [1,1]]
@[reducible] def c1:List FQ.C:=[p [ed,fx,i8] [4,1,1],p [ed,fx,ih] [4,1,1],p [ed,fx,il] [4,1,1],p [cL,gD,gM] [1,1,1],p [cL,gN,gP] [1,1,1],p [gT,ff,gU] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [gV,gW] [1,1],p [gY,gZ] [1,1],p [gb,gc] [1,1],p [gc,gb] [1,1],p [cL,h9,hc,hh] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [ed,hl,hq,cK,hB,hI] [12,-6,1,-6,2,10],p [c,gu,hO,hP,hQ,hR] [2,2,-1,1,1,4],p [hS,gv,hT,bo,hU,hV] [4,8,-1,4,4,8]]
@[reducible] def c4:List FQ.C:=[p [cL,gu,hW,hX,hY,hZ,i0] [10,12,-6,1,-6,2,10],p [c,d0,e,fw,i1,i2,i3] [28,12,4,4,-1,4,12],p [cL,A,dv,cz,i4,i5,i6] [5,3,3,3,4,1,6],p [cL,A,i7,i9,ia,ib] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [c,A,dv,cz,fy,fz,fA,ic,fB] [1,51,43,2,2,1,4,-1,1],p [c,A,dv,cz,fy,fz,fA,ie,fB] [1,51,43,2,2,1,4,-1,1],p [c,A,dv,cz,fy,fz,fA,ig,fB] [1,51,43,2,2,1,4,1,1],p [c,d0,e,cz,fC,dw,gw,fD,ii] [14,6,1,2,2,2,5,-1,1],p [c,d0,e,cz,fC,dw,gw,fD,ij] [14,6,1,2,2,2,5,-1,1],p [c,A,e,gx,dw,ik,gy,gz,gA] [8,6,2,2,12,-6,1,10,6],p [c,d0,e,cz,fC,dw,fD,gy,im] [14,6,6,2,2,12,-6,1,10],p [c,d0,e,fw,io,ip,iq,gz,ir] [14,6,2,2,12,-6,1,10,6],p [it,iu,gv,iv,iw,gB,gA,ix] [12,36,24,-9,4,4,28,36]]
@[reducible] def c6:List FQ.C:=[p [cL,A,dv,cz,W,iy,gC,iz,iA,iB] [10,14,6,6,2,2,12,-6,1,10],p [c,A,e,gx,dw,iC,iD,gE,gF,gG] [14,6,2,2,12,6,-6,1,16,6],p [c,d0,e,fw,gH,gC,gI,gJ,gK,gL] [14,6,2,2,6,12,-6,1,10,6]]
@[reducible] def c7:List FQ.C:=[p [h,b,c,q,z,i,b4,cH,b5,r,dd,g6,f,bj,gO] [1,b8,10429438645,b9,l,bf,5280806264,9851372119,5280822264,bQ,16000,-5415292308,bb,bc,ba],p [h,b,c,z,i,b4,cH,b5,r,dd,g6,f,bj,be,bm] [1,b8,10429438645,l,bf,5280806264,9851372119,5280822264,bQ,16000,-5415292308,bb,bc,b9,ba],p [h,b,j,c,q,z,o,bg,de,bd,fg,dd,g7,fh,gQ] [4,d3,d9,fN,400,d4,fb,9111457284,33135180824,99405482476,5741524120,co,19151533807,dc,d8],p [h,b,j,c,z,o,bg,de,bd,fg,dd,g7,fh,be,bm] [4,d3,d9,fN,d4,fb,9111457284,33135180824,99405482476,5741524120,co,19151533807,dc,400,d8],p [h,b,j,c,q,z,o,bg,de,bd,fg,dd,fh,gR,gS] [4,d3,d9,fN,400,d4,fb,9111457284,33135180824,99405482476,5741524120,co,dc,15132210339,d8]]
@[reducible] def c8:List FQ.C:=[p [h,b,j,U,c,e,W,q,dV,cr,cf,r,t,y,cs,w] [1,b8,bb,eA,12565706266,61115064847,3255028539,b9,cC,2867068375,408908344,eT,fH,bc,eZ,ba],p [h,b,j,U,c,e,W,dV,cr,cf,r,t,y,cs,be,bm] [1,b8,bb,eA,12565706266,61115064847,3255028539,cC,2867068375,408908344,eT,fH,bc,eZ,b9,ba],p [h,b,j,U,c,e,W,q,cr,cf,r,t,y,bD,cs,w] [3,cb,bO,f3,eP,ew,fc,300,cq,eh,el,fF,bP,cC,et,bT],p [h,b,j,U,c,e,W,cr,cf,r,t,y,bD,cs,be,bm] [3,cb,bO,f3,eP,ew,fc,cq,eh,el,fF,bP,cC,et,300,bT],p [h,b,j,d,c,q,b0,i,b4,bd,b5,t,y,bD,dW,w] [3,cb,bO,fd,em,300,eX,cP,ei,eK,eD,fG,bP,l,f1,bT],p [h,b,j,d,c,b0,i,b4,bd,b5,t,y,bD,dW,be,bm] [3,cb,bO,fd,em,eX,cP,ei,eK,eD,fG,bP,l,f1,300,bT],p [h,b,j,U,c,e,W,q,o,r,t,y,x,dX,w,df] [2,I,M,7552152789,da,37056005644,bW,J,b2,db,bi,N,bl,l,D,bC],p [h,b,j,U,e,W,q,b0,o,bd,r,t,y,x,w,fi] [2,I,M,35060274060,38383444300,cp,J,bC,b2,bS,db,bi,N,bl,D,l],p [h,b,j,U,e,q,b0,i,b4,b5,r,t,y,w,dY,cR] [10,dQ,dA,80631908770,183753375820,1000,35726840630,22852754280,48237900990,99780002410,142096670500,ef,dG,dz,331859664,2577105071],p [h,b,j,U,b1,W,q,o,r,bE,t,y,x,cS,w,cT] [2,I,M,8723183784,bS,9901667621,J,b2,29336277672,7555863210,bi,N,bl,cq,D,l],p [h,b,j,U,e,b1,q,b0,i,b4,b5,r,t,y,w,dg] [12,bL,bz,116358781400,244397946792,cQ,bw,bN,cO,41956217316,cD,dE,cA,bB,bx,l],p [h,b,j,U,e,b1,W,q,b0,o,r,t,y,x,w,g8] [24,dD,dJ,55718256648,fQ,eo,dF,2400,bN,eu,eS,dx,dR,ek,dH,l],p [h,b,j,U,e,b1,b0,o,b5,r,t,y,x,dX,be,bm] [2,I,M,14544855675,52368850072,bS,bC,dT,cp,db,bi,N,dM,l,J,D],p [h,b,j,U,c,W,q,o,r,bE,t,y,x,w,fj,df] [2,I,M,15204832582,da,bW,J,b2,35817926470,18528002822,bi,N,bl,D,l,bC],p [h,b,j,U,b1,W,q,b0,o,r,bE,t,y,x,w,fi] [2,I,M,14541113254,bS,cp,J,bC,b2,35154207142,19191722150,bi,N,bl,D,l],p [h,b,j,W,q,b0,o,b5,r,t,y,x,w,dZ,dY,cR] [10,dQ,dA,91876687910,1000,35726840630,67757737415,7903314500,142096670500,ef,dG,44904983135,dz,11244779140,331859664,2577105071]]
@[reducible] def c9:List FQ.C:=[p [h,b,j,U,e,W,q,o,r,t,y,x,cS,cU,w,cT] [10,dQ,dA,59824356810,55647052260,66101321305,1000,75661051915,177823511130,ef,dG,52808297635,33678681105,331859664,dz,2577105071],p [h,b,j,U,e,b1,W,q,b0,o,r,t,y,x,w,dg] [12,bL,bz,eV,20855204880,cQ,cD,bw,bN,ce,dE,cA,bB,cG,bx,l],p [h,b,j,c,e,W,q,o,r,t,y,x,w,dZ,fk,df] [2,I,M,da,2148428824,bt,J,b2,eG,bi,N,bl,D,1174741416,l,bC],p [h,b,j,b1,W,q,b0,o,r,t,y,x,w,dZ,dY,cR] [10,dQ,dA,3161325800,96618676610,1000,32565514830,75661051915,148419322100,ef,dG,52808297635,dz,12825442040,173793374,2735171361],p [h,b,j,c,e,W,q,o,r,t,y,x,cU,w,dZ,e0] [4,d3,d9,8980981628,4296857648,48892982592,400,bt,62148422824,-17051167248,dc,21123319054,l,d8,5258447567,l],p [h,b,j,U,e,b1,W,q,b0,o,r,t,y,x,w,fl] [12,bL,bz,eV,20855204880,cQ,cD,bw,bN,ce,dE,cA,bB,cG,bx,l],p [h,b,j,U,e,b1,W,q,b0,o,r,t,y,x,w,fm] [24,dD,dJ,55718256648,fQ,eo,dF,2400,bN,eu,eS,dx,dR,ek,dH,l],p [h,b,j,U,c,q,o,b5,r,bE,t,y,x,w,e1,fj] [2,I,M,15204832582,da,J,dT,cp,28825223584,25520705708,bi,N,dM,D,bC,l],p [h,b,j,U,c,e,q,i,b4,b5,r,t,y,w,e1,fk] [2,I,M,17453820410,da,39405552476,J,bK,cp,bW,eG,bi,N,D,bC,l],p [h,b,j,c,e,q,i,b4,b5,r,bE,t,y,cU,w,e0] [4,d3,d9,8980981628,14813752782,400,fb,37257123652,48892982592,18513887799,43634535025,-17051167248,dc,l,d8,l],p [h,b,j,U,c,e,q,i,b4,b5,r,t,y,w,e1,fl] [12,bL,bz,116358781400,15307085944,236433314856,bw,cO,41956217316,cD,dE,cA,bB,bx,bN,l],p [h,b,j,U,c,e,W,q,o,r,t,y,x,w,e1,fm] [24,dD,dJ,55718256648,7342454008,118868017408,dF,2400,eu,eS,dx,dR,ek,dH,bN,l],p [h,b,j,d,c,e,b0,i,b4,b5,r,t,y,cU,be,bm] [2,I,M,8726862205,10308420284,16133834596,17453788410,bK,bt,bt,7802493532,bi,N,l,J,D],p [h,b,j,e,W,q,cV,o,bd,r,t,y,x,cS,e2,w] [2,I,M,en,1327470656,J,8574196965,b2,bS,eO,bi,N,bl,cq,l,D],p [h,b,j,e,W,cV,o,bd,r,t,y,x,cS,e2,be,bm] [2,I,M,en,1327470656,8574196965,b2,bS,eO,bi,N,bl,cq,l,J,D],p [h,b,j,U,c,e,W,q,o,r,t,y,x,w,fj,df] [2,I,M,33732835404,da,37056005644,bW,J,b2,db,bi,N,bl,D,l,bC]]
@[reducible] def c10:List FQ.C:=[p [h,b,j,e,q,b0,i,b4,bd,b5,r,bE,t,y,w,cR] [2,I,M,3170473000,J,bC,bK,cp,bS,bW,12292952346,18781259066,bi,N,D,l],p [h,b,j,U,c,q,i,b4,b5,r,bE,t,y,cW,w,cT] [22,12458403452,23225919068,24713886387,2851963194,2200,50276059416,76919731746,fT,125085786914,263273974378,fK,521664924,bI,22106279074,4654343576],p [h,b,j,U,q,b0,i,b4,bd,b5,r,bE,t,y,w,dg] [12,bL,bz,2124439940,bw,bN,cO,41956217316,cQ,cD,64246295076,122198973396,cA,bB,bx,l],p [h,b,j,U,q,b0,i,b4,bd,b5,r,bE,t,y,w,g8] [24,dD,dJ,4248879880,2400,bN,54846610272,83912434632,eo,dF,128492590152,290941382552,dx,dR,dH,l],p [h,b,j,c,e,W,q,o,cH,r,t,y,x,w,fk,df] [2,I,M,3315749398,2148428824,29089679350,J,14544839675,1174741416,eG,bi,N,9974288819,D,l,bC],p [h,b,j,U,q,b0,o,bd,b5,r,bE,t,y,x,w,fi] [2,I,M,15868551910,J,bC,dT,bS,cp,28161504256,26184425036,bi,N,dM,D,l],p [h,b,j,e,W,q,b0,o,bd,r,t,y,x,w,dY,cR] [2,I,M,3221372080,18679460906,J,5868828550,b2,1276539576,30972413252,bi,N,bl,D,2544954,579247993],p [h,b,j,U,c,e,W,q,o,r,t,y,x,cW,w,cT] [22,12458403452,23225919068,83073680679,2851963194,116719588584,fT,2200,166454314213,388359761292,fK,521664924,116178254797,bI,22106279074,4654343576],p [h,b,j,U,e,W,q,b0,o,bd,r,t,y,x,w,dg] [12,bL,bz,12552042380,20855204880,cD,bw,bN,ce,cQ,dE,cA,bB,cG,bx,l],p [h,b,j,U,c,W,q,o,r,bE,t,y,x,cW,w,e0] [22,12458403452,23225919068,24713886387,2851963194,fT,2200,166454314213,329999967000,58359794292,fK,521664924,116178254797,bI,22106279074,4654343576],p [h,b,j,e,b1,W,q,b0,o,r,bE,t,y,x,w,fl] [12,bL,bz,11680383992,cQ,cD,bw,bN,ce,181857858028,eV,cA,bB,cG,bx,l],p [h,b,j,U,e,W,q,b0,o,bd,r,t,y,x,w,fm] [24,dD,dJ,71647520520,fQ,dF,2400,bN,eu,eo,eS,dx,dR,ek,dH,l],p [h,b,j,d,c,b0,i,b4,bd,b5,t,y,bD,cW,be,bm] [25,14157276650,26393089850,71002059185,fX,g3,57131885700,87408786075,fY,fV,-100124285155,592801050,1289102029,5338758794,2500,25120771675],p [h,b,j,U,q,i,b4,bd,b5,r,bE,t,y,cX,w,cT] [20,11325821320,21114471880,21964176555,2000,45705508560,69927028860,13274386560,fS,107077158460,261844250360,fJ,474240840,bI,20096617340,4072550629],p [h,b,j,e,b1,W,q,b0,o,bd,r,t,y,x,w,cR] [2,I,M,3475867480,152697240,bW,J,bC,b2,1174741416,eG,bi,N,bl,D,l],p [h,b,j,U,e,b1,W,q,o,r,t,y,x,cX,w,cT] [20,11325821320,21114471880,84248422095,151117264200,13274386560,fS,2000,151322103830,368921408820,fJ,474240840,105616595270,bI,20096617340,4072550629]]
@[reducible] def c11:List FQ.C:=[p [h,b,j,e,b1,W,q,b0,o,r,bE,t,y,x,w,dg] [12,bL,bz,11680383992,cQ,cD,bw,bN,ce,181857858028,eV,cA,bB,cG,bx,l],p [h,b,j,U,e,b1,W,q,o,r,t,y,x,cX,w,e0] [20,11325821320,21114471880,84248422095,151117264200,13274386560,fS,2000,151322103830,368921408820,fJ,474240840,105616595270,bI,20096617340,4072550629],p [h,b,j,d,c,b0,i,b4,bd,b5,t,y,bD,cX,be,bm] [30,16988731980,eH,82533091625,fZ,g5,68558262840,fL,g1,fW,-125487900980,f5,479170676,8008138191,3000,eF],p [h,b,j,U,c,e,W,q,dV,cr,cf,r,bY,ct,cs,bk] [1,b8,bb,eA,12565706266,61115064847,3255028539,b9,cC,2867068375,408908344,eT,fH,bc,eZ,ba],p [h,b,j,U,c,e,W,q,cr,cf,r,bY,ct,bD,cs,bk] [3,cb,bO,f3,eP,ew,fc,300,cq,eh,el,fF,bP,cC,et,bT],p [h,b,j,d,c,q,b0,i,b4,bd,b5,bY,ct,bD,dW,bk] [3,cb,bO,fd,em,300,eX,cP,ei,eK,eD,fG,bP,l,f1,bT],p [h,b,j,U,e,b1,q,b0,o,b5,r,bY,ct,x,dX,bk] [2,I,M,14544855675,52368850072,bS,J,bC,dT,cp,db,bi,N,dM,l,D],p [h,b,j,d,c,e,q,b0,i,b4,b5,r,bY,ct,cU,bk] [2,I,M,8726862205,10308420284,16133834596,J,17453788410,bK,bt,bt,7802493532,bi,N,l,D],p [h,b,j,e,W,q,cV,o,bd,r,bY,ct,x,cS,e2,bk] [2,I,M,en,1327470656,J,8574196965,b2,bS,eO,bi,N,bl,cq,l,D],p [h,b,j,d,c,q,b0,i,b4,bd,b5,bY,ct,bD,cW,bk] [25,14157276650,26393089850,71002059185,fX,2500,g3,57131885700,87408786075,fY,fV,-100124285155,592801050,1289102029,5338758794,25120771675],p [h,b,j,d,c,q,b0,i,b4,bd,b5,bY,ct,bD,cX,bk] [30,16988731980,eH,82533091625,fZ,3000,g5,68558262840,fL,g1,fW,-125487900980,f5,479170676,8008138191,eF],p [h,b,j,U,c,e,gX,q,dV,cr,cf,r,cg,cu,cs,bk] [1,b8,bb,eA,9310677727,58945045821,2170019026,b9,cC,697049349,3663936883,eT,7087963827,bc,eZ,ba],p [h,b,j,U,c,e,W,q,cr,cf,r,cg,cu,bD,cs,bk] [3,cb,bO,f3,eP,ew,fc,300,cq,eh,el,21305787841,bP,cC,et,bT],p [h,b,j,d,c,q,b0,i,b4,bd,b5,cg,cu,bD,dW,bk] [3,cb,bO,fd,em,300,eX,cP,ei,eK,eD,25895687083,bP,l,f1,bT],p [h,b,j,U,e,b1,q,b0,o,b5,r,cg,cu,x,dX,bk] [2,I,M,14544855675,52368850072,bS,J,bC,dT,cp,db,8525583624,N,dM,l,D],p [h,b,j,d,c,e,q,b0,i,b4,b5,r,cg,cu,cU,bk] [2,I,M,8726862205,10308420284,16133834596,J,17453788410,bK,bt,bt,7802493532,8525583624,N,l,D]]
@[reducible] def c12:List FQ.C:=[p [h,b,j,e,b1,W,q,cV,o,r,cg,cu,x,cS,e2,bk] [2,I,M,en,bS,32000,J,9901635621,b2,eO,8525583624,N,bl,cq,l,D],p [h,b,j,d,c,q,b0,i,b4,bd,b5,cg,cu,bD,cW,bk] [25,14157276650,26393089850,71002059185,fX,2500,g3,57131885700,87408786075,fY,fV,100124285155,592801050,1289102029,5338758794,25120771675],p [h,b,j,d,c,q,b0,i,b4,bd,b5,cg,cu,bD,cX,bk] [30,16988731980,eH,82533091625,fZ,3000,g5,68558262840,fL,g1,fW,125487900980,f5,479170676,8008138191,eF],p [g,B,d,c,b1,A,b3,f,z,i,bg,bF,be,t,bM,dh,bh] [1,bb,cm,3817775938,ey,bJ,bJ,b9,l,bf,b2,b8,26844880705,d5,bc,bA,ba],p [g,B,d,c,b1,A,b3,f,z,i,bg,t,bM,dh,cv,bU,bh] [1,bb,cm,3817775938,ey,bJ,bJ,b9,l,bf,b2,d5,bc,bA,26844880705,-566291066,ba],p [g,B,d,c,b1,A,b3,f,z,i,bg,t,bM,dh,di,dj,bh] [3,bO,74554096857,11453327814,5726654907,bQ,bQ,300,bI,cP,eU,798106887,bP,55115807385,-79968351049,b8,bT],p [g,B,d,c,b1,A,b3,f,z,i,bg,t,bM,dh,fo,fp,bh] [1,bb,cm,3817775938,ey,bJ,bJ,b9,l,bf,b2,d5,bc,bA,26278589639,b8,ba],p [g,d,c,b1,A,b3,f,z,i,bg,bF,e3,e4,g9,bY,bj,bh] [1,16378420709,22189711733,ey,bJ,bJ,b9,l,bf,b2,b8,fe,8472944910,bc,194899503,bb,ba],p [g,b,c,f,z,i,cV,de,cH,ga,b6,dk,cw,cY,bo,gB] [1,b8,14867792617,b9,l,bf,bQ,21000,15132189383,-5415287308,cB,bb,bc,ba,dL,9719155236],p [g,b,d,e,A,b3,f,z,i,cV,br,b6,dk,cw,cY,h0,bG] [1,b8,19999981000,10000007000,d6,d6,b9,l,bf,4851384619,7292346846,cB,bb,bc,ba,cN,b2],p [g,b,d,c,f,z,de,cf,ga,b6,dk,cw,cY,bo,h2,e5] [1,b8,cm,5148616381,b9,l,bQ,b2,4303867928,cB,bb,bc,ba,dL,24851386619,bf],p [g,b,d,c,A,b3,f,z,i,br,b6,dk,cw,cY,cK,bG,h3] [1,b8,6479429824,cN,d6,d6,b9,l,bf,532071258,cB,bb,bc,ba,es,b2,bA],p [g,b,B,d,c,A,b3,f,z,i,b6,fq,bk,dl,h4,bG,bo] [1,b8,bb,cm,cN,bJ,bJ,b9,l,bf,cB,d5,bc,ba,bA,b2,es],p [g,b,B,d,b1,f,z,i,b6,bm,cx,bR,fr,h5,bG,h6] [1,b8,bb,cm,dL,b9,l,bf,cB,bc,1075966982,ba,60000000000,b2,b2,bQ],p [g,b,B,d,c,A,b3,f,z,b6,cx,bm,bR,bo,bG,e5,gd] [1,b8,bb,6479429824,cN,bJ,bJ,b9,l,cB,d5,bc,ba,es,b2,bf,bA],p [g,b,B,d,c,A,b3,f,z,i,b6,cx,bm,bR,bo,bG,gf] [1,b8,bb,cm,cN,bJ,bJ,b9,l,bf,cB,d5,bc,ba,es,b2,bA]]
@[reducible] def c13:List FQ.C:=[p [g,B,d,c,b1,h7,f,z,bV,o,bg,b7,bF,be,gg,dh,gh] [1,bb,24851365608,24586953447,19438337495,9719176368,b9,581792936,11,bf,10561659494,11,b8,20365429793,bc,15132210339,ba],p [g,B,d,c,e,A,b3,f,z,i,b4,b7,bF,be,h8,gg,dm,gh] [2,M,cF,18515330574,17359229522,cl,cl,J,bn,bK,dN,ez,I,24294664138,2054524431,N,ez,D],p [g,B,d,c,e,bs,A,b3,f,z,i,b7,bF,be,t,bM,dm,bh] [6,bu,cM,eY,ep,dN,cc,cc,600,bX,d2,bt,cn,72883992414,d1,bp,f2,bq],p [g,B,d,c,e,bs,A,b3,f,z,i,b7,t,bM,dm,cv,bU,bh] [6,bu,cM,eY,ep,dN,cc,cc,600,bX,d2,bt,d1,bp,f2,72883992414,ee,bq],p [g,B,d,c,e,bs,A,b3,f,z,i,b7,t,bM,dm,di,dj,bh] [6,bu,cM,eY,ep,dN,cc,cc,600,bX,d2,bt,d1,bp,f2,fI,I,bq],p [g,B,d,c,e,bs,A,b3,f,z,i,b7,t,bM,dm,fo,fp,bh] [6,bu,cM,eY,ep,dN,cc,cc,600,bX,d2,bt,d1,bp,f2,69486246018,cn,bq],p [g,B,d,c,b1,f,i,bV,bg,b7,bF,e3,e4,fs,g9,cg,bh] [1,bb,21363524962,27995794154,16031372511,b9,bf,l,13386831542,l,b8,fe,2906047710,er,bc,2588549097,ba],p [g,B,d,c,b1,f,i,bV,bg,b7,bF,e3,e4,fs,ha,bZ,bh] [1,bb,21363524962,27995794154,16031372511,b9,bf,l,13386831542,l,b8,fe,2906047710,er,2517412971,bc,ba],p [g,B,d,c,b1,f,i,bV,bg,b7,bF,e3,e4,fs,dn,bM,bh] [1,bb,21363524962,27995794154,16031372511,b9,bf,l,13386831542,l,b8,fe,2906047710,er,2517412971,bc,ba],p [g,b,d,c,A,b3,f,z,i,b4,bg,be,br,bj,gi,dp,hb,dl] [2,I,cF,eR,cd,cd,J,bn,bK,eQ,eJ,52557179278,dB,M,N,bA,bA,D],p [g,b,d,c,A,b3,f,z,i,b4,bg,be,br,e6,gj,dp,hd,bR] [2,I,cF,eR,cd,cd,J,bn,bK,eQ,eJ,52557179278,dB,M,N,bA,bA,D],p [g,b,d,c,A,b3,f,z,i,b4,bg,br,b6,e6,cw,dp,ft,bR] [2,I,cF,eR,cd,cd,J,bn,bK,eQ,eJ,dB,20930563902,M,N,bA,bA,D],p [g,b,d,c,A,b3,f,z,i,br,b6,dk,cw,dp,cY,cK,bG,ft] [2,I,cF,eR,cd,cd,J,bn,bK,dB,20930563902,M,N,bA,D,eJ,bt,bA],p [g,b,d,e,A,f,z,i,o,b7,be,cI,he,V,bY,bj,hf,bh] [4,d3,69405459476,15264443266,60000006000,400,d4,1773309845,7367791867,15264419266,48667716728,30000003000,5858881790,-45264422266,9584693192,d9,dc,d8],p [g,b,B,c,f,i,bV,cZ,V,b6,fq,bk,dl,bG,cK,e7,hg] [1,b8,bb,33901270766,b9,bf,l,21936849123,er,43866665151,-2517412971,bc,ba,b2,8063147877,16118898653,46206421795],p [g,b,B,d,c,A,b3,f,z,gk,bg,be,V,fq,bk,dl,e5,gl] [2,I,M,cF,18515330574,cl,cl,J,bn,25577327334,4687093432,23162082006,dy,dP,N,D,bK,ez]]
@[reducible] def c14:List FQ.C:=[p [g,b,d,c,e,A,f,z,i,o,b7,be,cI,V,hi,bj,w,bH] [2,I,35874506096,4687105432,3531004380,27656450284,J,bn,1765487191,2805063665,8218097812,23162082006,cl,dy,dP,M,N,D],p [g,b,B,U,c,f,z,i,V,b6,cx,bm,bR,bo,bG,hj,gd] [1,b8,bb,9719197236,30000003000,b9,l,bf,bQ,29903634423,-1353827077,bc,ba,dL,b2,bQ,34570562855],p [g,b,B,d,e,b1,A,b3,f,i,bV,be,V,cx,bm,bR,bG,hk] [2,I,M,280638233824,184708596828,8308954020,88112295262,88112295262,J,bK,bn,208841352790,-114885958346,39021321689,N,D,bt,116049544240],p [g,b,B,d,c,A,b3,f,z,gk,be,V,cx,bm,bR,bo,e5,gl] [2,I,M,cF,18515330574,cl,cl,J,bn,bt,23162082006,dy,dP,N,D,4687093432,bK,ez],p [g,b,B,d,c,f,z,i,V,b6,cx,bm,bR,cK,e7,bG,gf] [1,b8,bb,cm,30000003000,b9,l,bf,bQ,29903634423,-1353827077,bc,ba,dL,bQ,b2,34570562855],p [g,b,d,c,f,bV,bg,b7,bv,V,ca,b6,ch,bj,bZ,e8,ci] [6,cn,f0,f9,600,62844540,eC,eg,f7,eB,eN,fU,-42527782962,bu,bp,eL,bq],p [g,b,d,c,bs,f,o,V,b6,ch,bj,bZ,x,cj,ci,bo,gm] [8,4530328528,198810924952,142258808904,37257123652,800,co,-13985405772,55751444064,12104087299,8445788752,189696336,42246638108,d4,8038646936,239999976000,184825687180],p [g,b,d,e,b1,f,o,V,b6,ch,bj,bZ,x,dq,cj,ci,hm] [10,dQ,896863492400,0xfb4bf40324,1379311044084,1000,75661051915,0xf40cbe1d96,2201024431970,-413374240790,dA,dG,52808297635,648349836210,39983597002,dz,74149264534],p [g,b,f,o,V,b6,ch,bj,bZ,x,dq,dr,cj,ci,bo,hn,dU] [18,10193239188,1800,136189893447,107152102398,402679279914,-76730252616,19003024692,426816756,95054935743,35717493466,241521037304,5236136523,18086955606,298478908696,222447793602,162959754574],p [g,b,d,f,o,V,b6,ch,bj,bZ,x,dq,ci,ho,bo,hp,fr] [2,I,19438310472,J,b2,bQ,40368916374,-2707654154,M,N,bl,bQ,D,39983597002,59999994000,bn,60000006000],p [g,b,d,c,f,i,V,ca,b6,ch,bj,bZ,cj,ci,cK,e7,bG] [6,cn,cM,14281263088,600,d2,eM,92412843590,fP,-25576750872,bu,bp,bI,bq,-189651392360,ev,ce],p [g,b,d,c,bs,f,o,V,b6,ch,bj,bZ,x,e9,bo,ci,gm] [8,4530328528,291897796472,235345680424,13985405772,800,co,-37257123652,9208008304,29557875709,8445788752,189696336,42246638108,d4,286543411760,8038646936,254640840820],p [g,b,d,e,f,o,cZ,bv,V,b6,ch,bj,bZ,x,ds,dt,ci] [2,I,dK,dI,J,b2,fa,dO,dC,f8,-14343513094,M,N,bl,bW,bn,D],p [g,b,e,b1,f,o,cZ,bv,V,b6,ch,bj,bZ,x,ds,dt,ci] [2,I,dI,dK,J,b2,55700166446,dO,dC,f8,-14343513094,M,N,bl,bW,bn,D],p [g,b,B,d,c,f,bV,bg,b7,bv,V,ca,b6,dn,ea,e8,bh] [6,cn,bu,f0,f9,600,62844540,eC,eg,f7,eB,eN,fU,42527782962,bp,eL,bq],p [g,b,B,d,e,b1,f,o,V,ca,b6,dn,ea,x,dr,cj,bh] [6,cn,bu,112581035602,138842971160,3982315968,600,eU,eM,74149264534,fP,25576750872,bp,31684978581,ev,bI,bq]]
@[reducible] def c15:List FQ.C:=[p [g,b,B,d,bs,f,o,bv,V,b6,dn,ea,x,fu,e9,bo,bh] [12,bL,bz,g2,20978108658,bw,ce,fO,g0,268452853276,51153501744,bB,cG,14471370297,bX,g4,bx],p [g,b,B,d,e,f,o,cZ,bv,V,b6,dn,ea,x,ds,dt,bh] [2,I,M,dK,dI,J,b2,fa,dO,dC,f8,14343513094,N,bl,bW,bn,D],p [g,b,B,d,c,f,bV,bg,b7,bv,V,ca,b6,bM,eb,e8,bh] [6,cn,bu,f0,f9,600,62844540,eC,eg,f7,eB,eN,fU,bp,42527782962,eL,bq],p [g,b,B,d,e,b1,f,o,V,ca,b6,bM,eb,x,dr,cj,bh] [6,cn,bu,112581035602,138842971160,3982315968,600,eU,eM,74149264534,fP,bp,25576750872,31684978581,ev,bI,bq],p [g,b,B,d,bs,f,o,bv,V,b6,bM,eb,x,fu,e9,bo,bh] [12,bL,bz,g2,20978108658,bw,ce,fO,g0,268452853276,bB,51153501744,cG,14471370297,bX,g4,bx],p [g,b,B,d,e,f,o,cZ,bv,V,b6,bM,eb,x,ds,dt,bh] [2,I,M,dK,dI,J,b2,fa,dO,dC,f8,N,14343513094,bl,bW,bn,D],p [g,B,d,c,e,A,f,z,i,o,b7,cI,V,ck,bU,w,bH,hr] [2,M,35874506096,4687105432,3531004380,27656450284,J,bn,1765487191,2805063665,8218097812,cl,dy,-24294664138,fE,N,D,dP],p [g,d,c,e,A,f,z,i,o,b7,cI,V,ck,bU,w,bH,hs,bj] [2,35874506096,4687105432,3531004380,27656450284,J,bn,1765487191,2805063665,8218097812,cl,dy,-24294664138,fE,N,D,dP,M],p [g,B,d,c,f,bV,bg,b7,bv,V,ca,ck,bU,w,bH,cJ,e8] [6,bu,f0,f9,600,62844540,eC,eg,f7,eB,eN,221234184722,ee,bp,bq,42527782962,eL],p [g,B,e,b1,f,o,V,ck,bU,w,bH,cJ,x,dq,dr,cj,ht] [30,eH,5928523699452,5931660117052,3000,226983155745,3144557418690,6586084563930,-16988731980,f5,eF,1240122722370,158424892905,0xf40cc151e6,896863492400,119950791006,222447793602],p [g,B,bs,f,o,bv,V,ck,bU,w,bH,cJ,x,dr,cj,bo,dU] [18,19003024692,186730300136,1800,136189893447,35717493466,178587089330,392486040726,-10193239188,426816756,18086955606,76730252616,95054935743,205803543838,5236136523,334196402162,198677248040],p [g,B,d,bs,f,o,V,ck,bU,w,bH,cJ,x,dq,hu,bo,fr] [6,bu,218249319424,79967194004,600,eU,-10826068294,37741808722,ee,bp,bq,dS,31684978581,69141125710,bX,179999982000,180000018000],p [g,B,d,c,f,i,V,ca,ck,bU,w,bH,cJ,cj,cK,e7,bG] [6,bu,cM,14281263088,600,d2,eM,92412843590,130828680242,ee,bp,bq,25576750872,bI,-189651392360,ev,ce],p [g,B,d,bs,f,o,bv,V,ck,bU,w,bH,cJ,x,fu,e9,bo] [12,bz,g2,20978108658,bw,ce,fO,g0,261657360484,-6795492792,bB,bx,51153501744,cG,14471370297,bX,g4],p [g,B,d,e,f,o,cZ,bv,V,ck,bU,w,bH,cJ,x,ds,dt] [2,M,dK,dI,J,b2,fa,dO,dC,74638517254,fE,N,D,14343513094,bl,bW,bn],p [g,B,d,c,e,A,f,z,i,o,b7,cI,V,di,dj,w,bH,hv] [6,bu,107623518288,14061316296,10593013140,82969350852,600,bX,5296461573,8415190995,24654293436,cc,-66138968862,fI,I,bp,bq,d1]]
@[reducible] def c16:List FQ.C:=[p [g,d,c,e,A,f,z,i,o,b7,cI,V,di,dj,w,bH,hw,bj] [6,107623518288,14061316296,10593013140,82969350852,600,bX,5296461573,8415190995,24654293436,cc,-66138968862,fI,I,bp,bq,d1,bu],p [g,B,d,b1,f,i,bV,o,b7,bv,V,ca,di,dj,w,bH,hx] [3,bO,55643954869,27477920013,300,6679244184,bI,176582100,15014488983,17164763147,38225179299,11876895501,38054569731,b8,bP,bT,7552238913],p [g,B,d,c,A,f,z,i,o,b7,bv,cI,V,ca,fo,fp,w,bH] [42,44340390948,860552450552,441178707960,227442948936,4200,24435303774,52964750721,43016817255,183173067192,69483430978,fM,-88444248726,155485227234,15280379422,23784224772,995905764,42202896414]]
@[reducible] def c17:List FQ.C:=[p [g,b,d,c,e,bs,A,b3,f,z,i,b7,be,br,bj,gi,cy,hy,dl] [12,bL,eE,ej,eI,f6,cE,cE,bw,f4,cO,co,fR,eW,bz,bB,d7,d7,bx],p [g,b,d,c,e,bs,A,b3,f,z,i,b7,be,br,e6,gj,cy,hz,bR] [12,bL,eE,ej,eI,f6,cE,cE,bw,f4,cO,co,fR,eW,bz,bB,d7,d7,bx],p [g,b,d,c,e,bs,A,b3,f,z,i,b7,be,br,e6,cw,cy,hA,bR] [12,bL,eE,ej,eI,f6,cE,cE,bw,f4,cO,co,fR,eW,bz,bB,d7,d7,bx],p [g,b,d,c,A,b3,f,z,i,b4,b7,cH,br,fv,du,b6,cw,cy,cY] [3,cb,51334274064,24953974371,dS,dS,300,bI,cP,15829241028,bz,23219822793,5819108150,10781512712,bO,6058479597,bP,bO,bT],p [g,d,c,b1,A,b3,f,z,i,bg,bF,br,hC,cv,gn,ec,dp,ft,go] [2,cF,7635551876,eQ,cd,cd,J,bn,bK,bt,I,dB,M,5294189862,D,N,18229663543,12098892887,bp],p [g,d,c,A,b3,f,z,o,bg,cH,bF,br,fv,cv,gn,ec,hD,hE,go] [1,14858068532,10145257425,d6,d6,b9,l,bf,568362440,9993297087,b8,532071258,8236366456,2647094931,ba,bc,bb,D,bP],p [g,b,B,d,e,A,b3,f,z,i,hF,be,V,cx,bm,bR,bG,hG,hH] [1,b8,bb,cm,10000007000,10000001000,10000001000,b9,l,bf,cN,30096371577,-20280826764,3646173423,bc,ba,b2,cN,15429442145]]
@[reducible] def c18:List FQ.C:=[p [g,d,c,e,bs,A,b3,f,z,i,b7,bF,br,bj,du,cv,gp,gq,cy,hJ] [12,eE,ej,eI,f6,cE,cE,bw,f4,cO,co,bL,eW,4568773017,8099910111,145767984828,bx,bB,32215850919,853633512],p [g,d,c,e,bs,A,b3,f,z,i,b7,bF,br,du,hK,cv,gp,gq,cy,gr] [42,0xf304c953de,370546849986,76871799154,223709198570,fM,fM,4200,24435303774,95981567976,211850945362,23784224772,167533707480,24484243155,19856147793,546738131034,42202896414,995905764,108890035983,22843865085],p [g,d,c,b1,A,b3,f,z,i,o,b7,bF,br,du,cv,gs,ec,gr,hL,cy] [6,cM,68625529126,39142427792,16245924924,16245924924,600,bX,8881971339,4829681229,27044633280,cn,12207305308,bu,42927202866,bq,bp,32578612985,20520642581,6761158320],p [g,d,c,A,b3,f,z,i,b4,b7,cH,bF,br,fv,du,cv,gs,ec,hM,cy] [3,51761090820,24527157615,dS,dS,300,bI,cP,17963324808,13522316640,22793006037,cb,6103652654,9785606948,bO,21463601433,bT,bP,bq,3380579160]]
end _F662_3
private theorem _k58:FQ.allOk 1 _F662_3.c0=true:=by decide +kernel
private theorem _k59:FQ.allOk 2 _F662_3.c1=true:=by decide +kernel
private theorem _k60:FQ.allOk 3 _F662_3.c2=true:=by decide +kernel
private theorem _k61:FQ.allOk 5 _F662_3.c3=true:=by decide +kernel
private theorem _k62:FQ.allOk 6 _F662_3.c4=true:=by decide +kernel
private theorem _k63:FQ.allOk 8 _F662_3.c5=true:=by decide +kernel
private theorem _k64:FQ.allOk 9 _F662_3.c6=true:=by decide +kernel
private theorem _k65:FQ.allOk 15 _F662_3.c7=true:=by decide +kernel
private theorem _k66:FQ.allOk 16 _F662_3.c8=true:=by decide +kernel
private theorem _k67:FQ.allOk 16 _F662_3.c9=true:=by decide +kernel
private theorem _k68:FQ.allOk 16 _F662_3.c10=true:=by decide +kernel
private theorem _k69:FQ.allOk 16 _F662_3.c11=true:=by decide +kernel
private theorem _k70:FQ.allOk 16 _F662_3.c12=true:=by decide +kernel
private theorem _k71:FQ.allOk 17 _F662_3.c13=true:=by decide +kernel
private theorem _k72:FQ.allOk 17 _F662_3.c14=true:=by decide +kernel
private theorem _k73:FQ.allOk 17 _F662_3.c15=true:=by decide +kernel
private theorem _k74:FQ.allOk 17 _F662_3.c16=true:=by decide +kernel
private theorem _k75:FQ.allOk 18 _F662_3.c17=true:=by decide +kernel
private theorem _k76:FQ.allOk 19 _F662_3.c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x236:MixRules62 .psi 256 ⟨30000003000,30000003000,-29999997000,5415308308,19436078311,-24851370619,-4303867928,0,566291066,5000,581792947,2285275428,-10465281951,100,1055723594,0,23712042⟩ 1004830867:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m8:=h.pay.floor;have m9:=h.pay.pos;have x0:=h.q.he.1;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x3:=h.q.hv.2;have x4:=h.q.hc;have x5:=h.q.hL;have x6:=h.q.hi;have x7:=h.q.hr;have u1:=h.limit;have u2:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,y0,o7,t9⟩|⟨q4,y0⟩|⟨q4,y0⟩|⟨q4,y0⟩|⟨q4,y0⟩
  ·have fee73:=pickZero73_0 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩
   ·exact FQ.g15 _k65 0 x4 x6 u2 m9 m6 un ue ezr erz kwz q4 y0 t9 y8
   ·exact FQ.g15 _k65 1 x4 x6 m9 m6 un ue ezr erz kwz q4 y0 t9 y8 o6
  ·have fee73:=pickZero73_1 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f8 _k63 0 x0 x2 x3 h.b0 h.so az hz.hw q4 q3)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k58 0 q3 q0)
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·exact FQ.g16 _k66 0 x4 x5 x0 x6 x2 x7 u2 m8 av ur erz q4 y0 q7 q1
     ·exact FQ.g16 _k66 1 x4 x5 x0 x6 x2 x7 m8 av ur erz q4 y0 q7 q1 y5
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k58 0 q0 q6)
     ·rcases fee73 with ⟨q5,y9⟩|⟨q5,y9,o0⟩
      ·exact FQ.g16 _k66 2 x4 x5 x0 x6 x2 x7 u2 av ur erz q4 y0 q3 q1 y9
      ·exact FQ.g16 _k66 3 x4 x5 x0 x6 x2 x7 av ur erz q4 y0 q3 q1 y9 o0
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·exact FQ.g16 _k66 4 x4 x5 x1 x6 u2 u1 m6 un ez ezr q4 y0 q3 q7 q1
     ·exact FQ.g16 _k66 5 x4 x5 x1 x6 u1 m6 un ez ezr q4 y0 q3 q7 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k58 1 q0 q5)
      ·exact False.elim (FQ.f3 _k60 0 q7 q5)
      ·exact FQ.g16 _k66 6 x4 x5 x0 x6 x2 x7 u2 ut erz q4 y0 q0 q9 q1 q5
      ·exact FQ.g16 _k66 7 x4 x5 x0 x2 x7 u2 u1 ut ez erz q4 y0 q0 q1 q5
      ·exact FQ.g16 _k66 8 x4 x5 x0 x2 u2 u1 m6 un ezr erz q4 y0 q1 q5 y9
      ·exact FQ.g16 _k66 9 x4 x5 x0 x3 x7 u2 ut erz hz.hw q4 y0 q0 y4 q1 q5
      ·exact FQ.g16 _k66 10 x4 x5 x0 x2 x3 u2 u1 m6 un ezr erz q4 y0 q1 q5
      ·exact FQ.g16 _k66 11 x4 x5 x0 x2 x3 x7 u2 u1 ut erz q4 y0 q0 q1 q5
     ·exact FQ.g16 _k66 12 x4 x5 x0 x2 x3 u1 ut ezr erz q4 y0 q0 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero66 with q5|q5|q5|q5
      ·exact False.elim (FQ.f1 _k58 1 q0 q5)
      ·exact False.elim (FQ.f3 _k60 0 q7 q5)
      ·rcases h.zero67 with q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k58 1 q0 q2)
       ·exact False.elim (FQ.f3 _k60 0 q7 q2)
       ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,t1⟩|y3|y3|y3
        ·exact False.elim (FQ.f1 _k58 1 q0 y3)
        ·exact False.elim (FQ.f3 _k60 0 q7 y3)
        ·exact FQ.g16 _k66 13 x4 x5 x0 x6 x7 u2 ut erz hz.hw q4 y0 q0 q1 q2 y3
        ·exact FQ.g16 _k66 14 x4 x5 x0 x3 x7 u2 u1 ut erz hz.hw q4 y0 q0 q1 y3
        ·exact FQ.g16 _k66 15 x4 x5 x7 u2 u1 ut ezr erz q4 y0 q0 q1 q5 y3 t1
        ·exact FQ.g16 _k67 0 x4 x5 x0 x2 x7 u2 ut erz q4 y0 q0 y4 q9 q1 y3
        ·exact FQ.g16 _k67 1 x4 x5 x0 x2 x3 x7 u2 u1 ut erz q4 y0 q0 q1 y3
        ·exact FQ.g16 _k66 11 x4 x5 x0 x2 x3 x7 u2 u1 ut erz q4 y0 q0 q1 y3
       ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,t1⟩|y3|y3|y3
        ·exact False.elim (FQ.f1 _k58 1 q0 y3)
        ·exact False.elim (FQ.f3 _k60 0 q7 y3)
        ·exact FQ.g16 _k67 2 x4 x5 x6 x2 x7 u2 ut erz q4 y0 q0 q1 q5 o1 y3
        ·exact FQ.g16 _k66 14 x4 x5 x0 x3 x7 u2 u1 ut erz hz.hw q4 y0 q0 q1 y3
        ·exact FQ.g16 _k67 3 x4 x5 x3 x7 u2 u1 ut erz q4 y0 q0 q1 q5 y3 t1
        ·exact FQ.g16 _k67 0 x4 x5 x0 x2 x7 u2 ut erz q4 y0 q0 y4 q9 q1 y3
        ·exact FQ.g16 _k67 1 x4 x5 x0 x2 x3 x7 u2 u1 ut erz q4 y0 q0 q1 y3
        ·exact FQ.g16 _k66 11 x4 x5 x0 x2 x3 x7 u2 u1 ut erz q4 y0 q0 q1 y3
       ·exact FQ.g16 _k67 4 x4 x5 x6 x2 x7 u2 ut erz q4 y0 q0 q9 q1 q5 q2
       ·exact FQ.g16 _k67 5 x4 x5 x0 x2 x3 x7 u2 u1 ut erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k67 6 x4 x5 x0 x2 x3 x7 u2 u1 ut erz q4 y0 q0 q1 q2
      ·rcases h.zero67 with q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k58 1 q0 q2)
       ·exact False.elim (FQ.f3 _k60 0 q7 q2)
       ·exact FQ.g16 _k67 7 x4 x5 x0 x6 u2 ut ezr erz hz.hw q4 y0 q0 q1 q5 q2
       ·exact FQ.g16 _k67 8 x4 x5 x0 x6 x2 u2 m6 un ezr erz q4 y0 q1 q5 o1
       ·exact FQ.g16 _k67 9 x4 x5 x6 x2 u2 m6 un ezr erz hz.hw q4 y0 q9 q1 q2
       ·exact FQ.g16 _k67 10 x4 x5 x0 x6 x2 u2 m6 un ezr erz q4 y0 q1 q5 q2
       ·exact FQ.g16 _k67 11 x4 x5 x0 x6 x2 x7 u2 ut erz q4 y0 q0 q1 q5 q2
     ·exact FQ.g16 _k67 12 x4 x5 x1 x6 x2 u1 m6 un ezr erz q4 y0 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·exact FQ.g16 _k67 13 x4 x5 x2 x7 u2 re ut ez erz q4 y0 q0 y4 q9 q1
     ·exact FQ.g16 _k67 14 x4 x5 x2 x7 re ut ez erz q4 y0 q0 y4 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k58 1 q0 q5)
      ·exact False.elim (FQ.f3 _k60 0 q7 q5)
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k58 1 q0 q2)
       ·exact False.elim (FQ.f3 _k60 0 q7 q2)
       ·exact FQ.g16 _k67 15 x4 x5 x0 x6 x2 x7 u2 ut erz q4 y0 q0 q1 q5 q2
       ·exact FQ.g16 _k66 7 x4 x5 x0 x2 x7 u2 u1 ut ez erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k68 0 x4 x5 x2 u2 u1 m6 un ez ezr erz hz.hw q4 y0 q1 o1
       ·exact FQ.g16 _k68 1 x4 x5 x0 x6 u2 m6 un ezr erz hz.hw q4 y0 q9 q1 q2
       ·exact FQ.g16 _k68 2 x4 x5 x0 u2 u1 m6 un ez ezr erz hz.hw q4 y0 q1 q2
       ·exact FQ.g16 _k68 3 x4 x5 x0 u2 u1 m6 un ez ezr erz hz.hw q4 y0 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k58 1 q0 q2)
       ·exact False.elim (FQ.f3 _k60 0 q7 q2)
       ·exact FQ.g16 _k68 4 x4 x5 x6 x2 x7 u2 ut ue erz q4 y0 q0 q1 y9 q2
       ·exact FQ.g16 _k68 5 x4 x5 x0 u2 u1 ut ez ezr erz hz.hw q4 y0 q0 q1 q2
       ·exact FQ.g16 _k68 6 x4 x5 x2 x7 u2 u1 ut ez erz q4 y0 q0 q1 q2 o1
       ·exact FQ.g16 _k68 7 x4 x5 x0 x6 x2 x7 u2 ut erz q4 y0 q0 q9 q1 q2
       ·exact FQ.g16 _k68 8 x4 x5 x0 x2 x7 u2 u1 ut ez erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k66 11 x4 x5 x0 x2 x3 x7 u2 u1 ut erz q4 y0 q0 q1 q2
      ·exact FQ.g16 _k68 9 x4 x5 x0 x6 x7 u2 ut erz hz.hw q4 y0 q0 q9 q1 q5
      ·exact FQ.g16 _k68 10 x4 x5 x2 x3 x7 u2 u1 ut erz hz.hw q4 y0 q0 q1 q5
      ·exact FQ.g16 _k68 11 x4 x5 x0 x2 x7 u2 u1 ut ez erz q4 y0 q0 q1 q5
     ·exact FQ.g16 _k68 12 x4 x5 x1 x6 u1 m6 un ez ezr q4 y0 q3 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k58 1 q0 q5)
      ·exact False.elim (FQ.f3 _k60 0 q7 q5)
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k58 1 q0 q2)
       ·exact False.elim (FQ.f3 _k60 0 q7 q2)
       ·exact FQ.g16 _k67 15 x4 x5 x0 x6 x2 x7 u2 ut erz q4 y0 q0 q1 q5 q2
       ·exact FQ.g16 _k66 7 x4 x5 x0 x2 x7 u2 u1 ut ez erz q4 y0 q0 q1 q2
       ·exact FQ.g16 _k68 0 x4 x5 x2 u2 u1 m6 un ez ezr erz hz.hw q4 y0 q1 o1
       ·exact FQ.g16 _k68 13 x4 x5 x0 u2 m6 un ez ezr erz hz.hw q4 y0 q9 q1 q2
       ·exact FQ.g16 _k68 2 x4 x5 x0 u2 u1 m6 un ez ezr erz hz.hw q4 y0 q1 q2
       ·exact FQ.g16 _k68 3 x4 x5 x0 u2 u1 m6 un ez ezr erz hz.hw q4 y0 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k58 1 q0 q2)
       ·exact False.elim (FQ.f3 _k60 0 q7 q2)
       ·exact FQ.g16 _k68 4 x4 x5 x6 x2 x7 u2 ut ue erz q4 y0 q0 q1 y9 q2
       ·exact FQ.g16 _k68 5 x4 x5 x0 u2 u1 ut ez ezr erz hz.hw q4 y0 q0 q1 q2
       ·exact FQ.g16 _k68 14 x4 x5 x2 x3 x7 u2 u1 ut ez erz q4 y0 q0 q1 o1
       ·exact FQ.g16 _k68 15 x4 x5 x0 x2 x3 x7 u2 ut erz q4 y0 q0 q9 q1 q2
       ·exact FQ.g16 _k69 0 x4 x5 x2 x3 x7 u2 u1 ut erz hz.hw q4 y0 q0 q1 q2
       ·exact FQ.g16 _k66 11 x4 x5 x0 x2 x3 x7 u2 u1 ut erz q4 y0 q0 q1 q2
      ·exact FQ.g16 _k69 1 x4 x5 x0 x2 x3 x7 u2 ut erz q4 y0 q0 q9 q1 q5
      ·exact FQ.g16 _k68 10 x4 x5 x2 x3 x7 u2 u1 ut erz hz.hw q4 y0 q0 q1 q5
      ·exact FQ.g16 _k67 6 x4 x5 x0 x2 x3 x7 u2 u1 ut erz q4 y0 q0 q1 q5
     ·exact FQ.g16 _k69 2 x4 x5 x1 x6 u1 m6 un ez ezr q4 y0 q3 q9 q1 y5
  ·have fee73:=pickZero73_2 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f8 _k63 1 x0 x2 x3 h.b0 h.so az hz.hw q4 q3)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k58 0 q3 q0)
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k69 3 x4 x5 x0 x6 x2 x7 u2 m8 av ur erz q4 y0 q7 q1
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k58 0 q0 q6)
     ·rcases fee73 with ⟨q5,y9⟩
      ·exact FQ.g16 _k69 4 x4 x5 x0 x6 x2 x7 u2 av ur erz q4 y0 q3 q1 y9
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k69 5 x4 x5 x1 x6 u2 u1 m6 un ez ezr q4 y0 q3 q7 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k69 6 x4 x5 x0 x2 x3 u2 u1 ut ezr erz q4 y0 q0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k69 7 x4 x5 x1 x6 x2 u2 u1 m6 un ezr erz q4 y0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k69 8 x4 x5 x2 x7 u2 re ut ez erz q4 y0 q0 y4 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k69 9 x4 x5 x1 x6 u2 u1 m6 un ez ezr q4 y0 q3 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k69 10 x4 x5 x1 x6 u2 u1 m6 un ez ezr q4 y0 q3 q9 q1
  ·have fee73:=pickZero73_3 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f8 _k63 2 x0 x2 x3 h.b0 h.so az hz.hw q4 q3)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k58 0 q3 q0)
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k69 11 x4 x5 x0 x6 x2 h.q.ha u2 m8 av ur erz q4 y0 q7 q1
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k58 0 q0 q6)
     ·rcases fee73 with ⟨q5,y9⟩
      ·exact FQ.g16 _k69 12 x4 x5 x0 x6 x2 x7 u2 av ur erz q4 y0 q3 q1 y9
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k69 13 x4 x5 x1 x6 u2 u1 m6 un ez ezr q4 y0 q3 q7 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k69 14 x4 x5 x0 x2 x3 u2 u1 ut ezr erz q4 y0 q0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k69 15 x4 x5 x1 x6 x2 u2 u1 m6 un ezr erz q4 y0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k70 0 x4 x5 x2 x3 x7 u2 re ut erz q4 y0 q0 y4 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k70 1 x4 x5 x1 x6 u2 u1 m6 un ez ezr q4 y0 q3 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k70 2 x4 x5 x1 x6 u2 u1 m6 un ez ezr q4 y0 q3 q9 q1
  ·have fee73:=pickZero73_4 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q3,y1,y6⟩|⟨q3,y1,y6⟩|⟨q3,y1⟩
   ·exact FQ.g15 _k65 2 x4 x5 x6 u2 m9 ut uv uk ez kz kwz q4 y0 y6
   ·exact FQ.g15 _k65 3 x4 x5 x6 m9 ut uv uk ez kz kwz q4 y0 y1 y6
   ·exact FQ.g15 _k65 4 x4 x5 x6 u2 m9 ut uv uk ez kz kwz y0 q3 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m8:=h.pay.floor;have m9:=h.pay.pos;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x3:=h.q.hv.2;have x5:=h.q.hL;have x6:=h.q.hi;have u2:=h.cz;have u4:=h.b0;have u5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,y0⟩|⟨q4,y0⟩|⟨q4,y0,o7⟩|⟨q4,y0,o7⟩|⟨q4,y0⟩
  ·have fee73:=LocalBands73.low mix q4
   rcases hf with q3|q3
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g17 _k71 0 x5 x1 x6 x3 h.q.hK u2 m9 m8 ut uv av cm hg y0 q3 q7
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g17 _k71 1 x5 x1 x6 x2 u4 u5 u2 m9 m6 un av cm hg q4 y0 q3 q7
  ·have fee73:=LocalBands73.one mix q4 (by decide)
   rcases hf with q3|q3
   ·rcases h.far1 hg more q4 with q0|q0
    ·rcases fee73 with ⟨q6,q1,y5⟩
     ·exact FQ.g16 _k70 3 x5 x1 x6 x3 u4 u5 u2 m9 m6 uv cm hg q4 y0 q3 y5
    ·rcases h.bucket hg with q6|⟨q6,q1⟩|⟨q6,q1⟩|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k58 2 q0 q6)
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g16 _k70 4 x5 x1 x6 x3 u4 u5 u2 m9 m6 uv q4 y0 q3 q0 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g16 _k70 5 x5 x1 x6 x3 u4 u5 u2 m9 m6 uv q4 y0 q3 q6 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g16 _k70 6 x5 x1 x6 x3 u4 u5 u2 m9 m6 uv q4 y0 q3 q6 q1 o0
   ·rcases h.far1 hg more q4 with q0|q0
    ·rcases fee73 with ⟨q6,q1,y5⟩
     ·exact FQ.g17 _k71 2 x5 x1 x6 x2 h.q.ha u4 u5 u2 m9 m6 av cm hg q4 y0 q3 y5
    ·rcases h.bucket hg with q6|⟨q6,q1⟩|⟨q6,q1⟩|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k58 2 q0 q6)
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g17 _k71 3 x5 x1 x6 x2 h.q.ha u4 u5 u2 m9 m6 av q4 y0 q3 q0 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g17 _k71 4 x5 x1 x6 x2 h.q.ha u4 u5 u2 m9 m6 av q4 y0 q3 q6 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g17 _k71 5 x5 x1 x6 x2 h.q.ha u4 u5 u2 m9 m6 av q4 y0 q3 q6 q1 o0
  ·have fee73:=LocalBands73.middle mix q4 (by decide) hp
   rcases id hp with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f3 _k60 1 q4 q3)
   ·rcases fee73 with ⟨q0,q7,y4⟩|⟨q0,q7⟩
    ·exact FQ.g16 _k70 7 x1 x6 x3 u4 u5 u2 m9 m6 uv cm gr her o7 q3 y1 y4
    ·exact False.elim (FQ.f3 _k60 2 q3 q0)
   ·rcases fee73 with ⟨q0,q7,y4⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k60 3 q3 q0)
    ·exact FQ.g17 _k71 6 x5 x1 x6 x3 u2 m6 m8 uv av cm gr her hw o7 q3 q7
  ·have fee73:=LocalBands73.high mix q4 (by decide) (by decide)
   rcases fee73 with ⟨q3,y1⟩
   ·exact FQ.g17 _k71 7 x5 x1 x6 x3 u2 m6 m8 uv av cm gr her hw q4 o7 y1
  ·have fee73:=LocalBands73.high mix q4 (by decide) (by decide)
   rcases fee73 with ⟨q3,y1⟩
   ·exact FQ.g17 _k71 8 x5 x1 x6 x3 u2 m6 m8 uv av cm gr her hw q4 y0 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m9:=h.pay.pos;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x4:=h.q.hc;have x6:=h.q.hi;have x8:=h.q.ha;have u2:=h.cz;have u4:=h.b0;have u5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q8|q8
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) q8 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1⟩:=mixCell
     exact FQ.g18 _k75 0 x4 x1 x6 x2 x8 u4 u5 u2 m9 m6 av hg hs hL wax1 q3 q6 q1
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q3
      obtain ⟨q5,y9⟩:=mixCell
      exact FQ.g17 _k71 9 x4 x1 x6 u4 u5 u2 m9 m6 un uv hg hs hL wax1 q3 q5 y9
     ·have q6:=q3
      obtain ⟨q5,y9⟩:=mixCell
      exact False.elim (FQ.f2 _k59 0 hg q7 q5)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1,y5,o8⟩:=mixCell
     exact FQ.g18 _k75 1 x4 x1 x6 x2 x8 u4 u5 u2 m9 m6 av hg hs wax1 wax3 q3 q6 o8
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact FQ.g17 _k71 10 x4 x1 x6 u4 u5 u2 m9 m6 un uv hg hs wax1 wax3 q3 q5 o5
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact False.elim (FQ.f2 _k59 1 hg q7 q5)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1,y5,o8⟩:=mixCell
     exact FQ.g18 _k75 2 x4 x1 x6 x2 x8 u4 u5 u2 m9 m6 av hg hs wax1 wax3 q3 q6 o8
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact FQ.g17 _k71 11 x4 x1 x6 u4 u5 u2 m9 m6 un uv hs q8 wax1 wax3 q3 q0 o5
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact False.elim (FQ.f2 _k59 2 hg q7 q5)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1,y5⟩:=mixCell
     exact FQ.g18 _k75 3 x4 x1 x6 u4 u5 u2 m9 m6 un av ue hs rv lmu q8 wax2 q3 y5
    ·have q0:=q3
     obtain ⟨q6,q1,y5⟩:=mixCell
     rcases h.vCases with q5|⟨q5,y9,o0,o5,t4,t2⟩
     ·rcases step53 w (0) with q2|q2
      ·exact FQ.g16 _k70 8 x4 x6 u2 m9 m6 re uk ue hk q8 wax0 wax2 y5 q5 q2
      ·rcases h.uCases with y3|⟨y3,t1,w1,m0,m4⟩
       ·exact FQ.g16 _k70 9 x4 x1 x2 u4 u5 u2 m9 m6 re hs q8 wax0 wax2 y5 q2 y3
       ·exact FQ.g16 _k70 10 x4 x1 x6 u2 m9 uk ur hk q8 wax0 wax2 y5 q5 y3 t1
     ·have vr:=hv q5
      rcases nearDiv53 nuq with q2|⟨q2,o1⟩
      ·exact FQ.g17 _k71 12 x4 x1 x6 u4 u5 u2 m9 m6 hs q8 wax0 wax2 q3 y5 q5 t2 q2
      ·rcases splitGap53 h.q.hp (by decide) (0) with y3|y3
       ·exact False.elim (FQ.f2 _k59 3 x1 vr y3)
       ·exact FQ.g16 _k70 11 x4 x1 x6 u4 u5 u2 m9 m6 hs q8 wax0 wax2 y5 q5 t2 y3
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k76 0 x1 x6 x2 x8 u4 u5 u2 m9 m6 av cm hs hL lmu2 q8 y2 y q3 q0
    ·exact FQ.g19 _k76 1 x1 x6 x2 x8 u4 u5 u2 m9 m6 av cm hs lmu2 lmu q8 y2 y q3 q0
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
    ·rcases nu with q6|q6
     ·exact FQ.g19 _k76 2 x1 x6 h.q.hv.2 u4 u5 u2 m9 m6 ut av cm hs lmu q8 y2 y q3 q0 q6
     ·exact FQ.g18 _k75 4 x1 x6 h.q.hv.2 u4 u5 u2 m9 m6 uv cm hs lmu2 q8 y2 y q3 q0 q6
    ·rcases nu with q6|q6
     ·exact FQ.g19 _k76 3 x1 x6 u4 u5 u2 m9 m6 un av ue cm hs rv lmu q8 y2 y q7 q6
     ·exact FQ.g18 _k75 5 x1 x6 u4 u5 u2 m9 ut uv ue cm hs rv q8 y2 y q0 q7 q6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m8:=h.pay.floor;have m9:=h.pay.pos;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x3:=h.q.hv.2;have x4:=h.q.hc;have x5:=h.q.hL;have x6:=h.q.hi;have x8:=h.q.ha;have u2:=h.cz;have u4:=h.b0;have u5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,o3⟩|⟨q8,o3⟩|⟨q8,o3⟩
  ·have both73:=mainBands73 (by decide) (one q8) (mainY q8) (mainY q8)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k63 3 x2 x3 x8 u4 u5 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k63 4 x2 x3 x8 u4 u5 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q3,y1,y6⟩
    ·exact FQ.g17 _k71 13 x4 x1 x2 u4 u2 m9 m6 ut av hg la hw high.eq wax0 wax1 wax2 y6
   ·rcases fee73 with ⟨q3,y1⟩
    ·rcases step53 r (230) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (114) with q6|q6
      ·exact False.elim (FQ.f9 _k64 0 x1 x2 x3 x8 u4 u5 hg high.eq wax0 q6)
      ·exact False.elim (FQ.f9 _k64 1 x2 x8 u4 u5 hg ie high.eq wax0 q0 q6)
     ·rcases h.uCases with q6|⟨q6,q1,y5,o8,t5⟩
      ·rcases h.vCases with q5|⟨q5,y9,o0,o5,t4,t2⟩
       ·exact FQ.g16 _k70 12 x4 x5 x1 x6 u4 u5 u2 m9 m6 q8 wax0 wax1 y1 q0 q6 q5
       ·rcases splitGap53 h.q.hp (by decide) (115) with q2|q2
        ·exact False.elim (FQ.f6 _k62 0 x1 hg high.eq wax0 y9 o5 q2)
        ·exact FQ.g17 _k71 14 x4 x5 x6 u2 m6 m8 ie high.eq q8 wax0 wax1 y1 q6 q5 y9 q2
      ·exact FQ.g17 _k71 15 x4 x5 x1 x6 u4 u5 u2 m9 um uv hg high.eq wax0 wax1 y1 q1 y5
   ·rcases fee73 with ⟨q3,y1,y6,y8⟩
    ·exact FQ.g17 _k72 0 x4 x1 x6 x2 u4 u2 m9 m6 ut av hg la high.eq wax0 wax1 wax3 y8
   ·rcases fee73 with ⟨q3,y1,y6⟩
    ·rcases step53 r (179) with q0|q0
     ·rcases step53 i (0) with q6|q6
      ·exact False.elim (FQ.f8 _k63 5 x2 x8 u4 u5 hg high.eq wax0 q0 q6)
      ·rcases step53 r (178) with q5|q5
       ·exact False.elim (FQ.f8 _k63 6 x2 x3 x8 u4 u5 hg high.eq wax0 q5)
       ·rcases h.uCases with q2|⟨q2,o1,t6,w0,w7⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y3|y3
         ·rcases step53 k (165) with o2|o2
          ·exact False.elim (FQ.f6 _k62 1 x2 x3 u4 u5 wax0 q5 o2)
          ·exact FQ.g16 _k70 13 x4 x5 x1 x3 u2 m9 m6 q8 wax2 q3 y6 q6 q5 q2 o2
         ·exact False.elim (FQ.f9 _k64 2 x2 x3 u4 u5 ya hg high.eq wax0 q0 y3)
        ·exact False.elim (FQ.f8 _k63 7 x2 x3 u4 u5 hg high.eq wax0 q0 t6)
     ·rcases h.vCases with q6|⟨q6,q1,y5,o8,t5,t8⟩
      ·rcases h.uCases with q5|⟨q5,y9,o0,o5,t4⟩
       ·rcases h.highCash64 high with ⟨q2,o1⟩|q2|⟨q2,o1,t6,w0⟩|⟨q2,o1,t6,w0⟩
        ·rcases splitGap53 h.q.hp (by decide) (89) with y3|y3
         ·exact False.elim (FQ.f2 _k59 4 x1 q0 y3)
         ·exact FQ.g16 _k70 14 x4 x5 x1 x6 u4 u5 u2 m9 q8 wax0 wax2 y6 q6 q5 q2 y3
        ·rcases splitGap53 h.q.hp (by decide) (89) with y3|y3
         ·exact False.elim (FQ.f2 _k59 4 x1 q0 y3)
         ·exact FQ.g17 _k72 1 x4 x5 h.q.he.1 x6 u2 m9 m6 high.eq q8 wax0 wax2 y6 q6 q5 q2 y3
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y3|y3
         ·exact False.elim (FQ.f2 _k59 5 ay o1 y3)
         ·rcases step53 r (180) with o2|o2
          ·exact FQ.g18 _k75 6 x4 x5 x1 x2 u4 u5 u2 m9 m6 ya hg high.eq wax0 wax2 y6 q5 y3 o2
          ·exact FQ.g16 _k70 15 x4 x5 x1 x6 u4 u5 u2 m9 m6 q8 wax0 wax2 y6 q6 q5 o2
        ·exact FQ.g17 _k72 2 x4 x5 x1 x2 x3 u4 u5 u2 m6 m8 hg high.eq wax0 wax2 y6 q5 t6
       ·exact FQ.g17 _k72 3 x4 x5 x1 x6 u4 u5 u2 m9 um hg high.eq wax0 wax2 y6 q6 y9 o0
      ·rcases step53 r (180) with q5|q5
       ·exact False.elim (FQ.f5 _k61 0 hg high.eq wax0 q1 o8 q5)
       ·exact FQ.g17 _k72 4 x4 x5 x1 x6 u2 m9 m6 high.eq q8 wax0 wax2 y6 q6 q1 t8 q5
   ·rcases h.mains60 high with ⟨q3,y1⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩|⟨q3,y1,y6,y8,o6⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exact False.elim (FQ.f1 _k58 0 q3 q0)
     ·rcases fee73 with ⟨q6,q1,y5,_⟩
      ·exact FQ.g17 _k72 5 x4 x1 x6 u2 m8 uv av lm high.eq high.w2 q8 wax0 wax1 wax2 q7 y5
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with q6|q6
      ·exact False.elim (FQ.f6 _k62 2 x1 x2 x3 x8 hg lm q6)
      ·rcases h.vCases with q5|⟨q5,y9,o0,o5,t4,t2⟩
       ·rcases step53 a (0) with q2|q2
        ·rcases step53 k (213) with y3|y3
         ·rcases step53 r (170) with o2|o2
          ·exact False.elim (FQ.f5 _k61 1 x8 hg high.eq y1 q6 o2)
          ·exact False.elim (FQ.f5 _k61 2 high.eq q8 wax0 q2 y3 o2)
         ·exact FQ.g17 _k72 6 x4 x1 x6 x8 u2 ut high.eq q8 wax0 wax1 wax2 q3 y8 y4 q5 y3
        ·rcases step53 p (798) with y3|y3
         ·exact FQ.g17 _k72 7 x4 x1 x2 x3 u2 ut high.eq q8 wax0 wax1 wax2 q3 y1 y8 y4 y3
         ·rcases step53 i (0) with o2|o2
          ·exact FQ.g17 _k72 8 x4 u2 ut high.eq q8 wax0 wax1 wax2 q3 y1 y6 y8 y4 q5 q2 o2
          ·exact FQ.g17 _k72 9 x4 x1 u2 ut high.eq q8 wax0 wax1 wax2 q3 y1 y4 q6 q5 y3 o2
       ·exact FQ.g17 _k72 10 x4 x1 x6 u2 m6 high.eq high.w2 q8 wax0 wax1 wax2 y8 y4 q5 y9 t2
    ·rcases h.vCases with q0|⟨q0,q7,y4,q9,t7,w8⟩
     ·rcases fee73 with ⟨q6,q1,y5,_⟩
      ·rcases step53 i (0) with q5|q5
       ·rcases step53 k (213) with q2|q2
        ·exact False.elim (FQ.f8 _k63 8 lm high.eq q8 wax0 y1 q0 q5 q2)
        ·exact FQ.g17 _k72 11 x4 x1 x6 x8 u2 ut high.eq q8 wax0 wax1 wax2 q3 y8 q0 y5 q2
       ·exact False.elim (FQ.f3 _k60 4 x1 y1 q0 q5)
     ·exact False.elim (FQ.f6 _k62 3 x1 x6 high.w2 y6 q0 q7)
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·exact FQ.g17 _k72 12 x4 x1 x2 u2 ut ie lm high.eq q8 wax0 wax1 wax2 q3 y1 y8 y4
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·exact FQ.g17 _k72 13 x4 x2 x3 u2 ut ie lm high.eq q8 wax0 wax1 wax2 q3 y1 y8 y4
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,y1⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩|⟨q3,y1,y6,y8,o6⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k58 0 q3 q0)
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g17 _k72 14 x4 x5 x1 x6 u2 m8 uv av lm high.eq high.w2 q8 wax0 y7 q7 q1
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k72 15 x4 x5 x1 x2 x3 u2 ut high.eq high.w2 q8 wax0 y7 q3 y6 y8 q7
     ·rcases h.vCases with q0|⟨q0,q7,y4,q9,t7,w8⟩
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g17 _k73 0 x4 x5 x1 x8 u2 ut lm high.eq q8 wax0 y7 q3 y1 y8 q0 q1
      ·exact False.elim (FQ.f6 _k62 3 x1 x6 high.w2 y6 q0 q7)
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k73 1 x4 x5 x1 x2 u2 ut ie lm high.eq q8 wax0 y7 q3 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k73 1 x4 x5 x1 x2 u2 ut ie lm high.eq q8 wax0 y7 q3 y1 y8 q7
    ·rcases h.mains60 high with ⟨q3,y1⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩|⟨q3,y1,y6,y8,o6⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k58 0 q3 q0)
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g17 _k73 2 x4 x5 x1 x6 u2 m8 uv av lm high.eq high.w2 q8 wax1 ge8 q7 q1
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k73 3 x4 x5 x1 x2 x3 u2 ut high.eq high.w2 q8 wax1 ge8 q3 y6 y8 q7
     ·rcases h.vCases with q0|⟨q0,q7,y4,q9,t7,w8⟩
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g17 _k73 4 x4 x5 x1 x8 u2 ut lm high.eq q8 wax1 ge8 q3 y1 y8 q0 q1
      ·exact False.elim (FQ.f6 _k62 3 x1 x6 high.w2 y6 q0 q7)
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k73 5 x4 x5 x1 x2 u2 ut ie lm high.eq q8 wax1 ge8 q3 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k73 5 x4 x5 x1 x2 u2 ut ie lm high.eq q8 wax1 ge8 q3 y1 y8 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q8 with q3|⟨q3,y1⟩|q3
   ·exact FQ.g17 _k73 6 x5 x1 x6 x2 u4 u2 m9 m6 ut av la high.eq q8 o3 y y2 q3
   ·exact FQ.g17 _k73 7 x1 x6 x2 u4 u2 m9 m6 ut av la high.eq q8 o3 y y2 q3 y1
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9,t7⟩|⟨q0,q7,y4,q9,t7⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k58 0 q0 q6)
     ·exact FQ.g17 _k73 8 x5 x1 x6 u2 m8 uv av lm high.eq high.w2 q8 o3 y y2 q3 q1
    ·rcases step53 p (373) with q6|q6
     ·exact FQ.g17 _k73 9 x5 x2 x3 u2 ut high.eq q8 o3 y y2 q3 q0 q7 y4 q9 q6
     ·rcases h.vCases with q5|⟨q5,y9,o0,o5,t4,t2⟩
      ·rcases step53 i (0) with q2|q2
       ·exact FQ.g17 _k73 10 x5 x8 u2 ut lm high.eq q8 o3 y y2 q3 q0 y4 q9 q5 q2
       ·exact FQ.g17 _k73 11 x5 x1 x8 u2 ut high.eq q8 o3 y y2 q3 q0 q7 q6 q5 q2
      ·exact FQ.g17 _k73 12 x5 x1 x6 u2 m6 high.eq high.w2 q8 o3 y y2 q3 q9 q5 y9 t2
    ·rcases h.vCases with q6|⟨q6,q1,y5,o8,t5,t8⟩
     ·exact FQ.g17 _k73 13 x5 x1 x8 u2 ut lm high.eq q8 o3 y y2 q3 q0 q7 q9 q6
     ·exact False.elim (FQ.f6 _k62 3 x1 x6 high.w2 y4 q6 q1)
    ·exact FQ.g17 _k73 14 x5 x1 x2 u2 ut ie lm high.eq q8 o3 y y2 q3 q0 q7 q9
    ·exact FQ.g17 _k73 14 x5 x1 x2 u2 ut ie lm high.eq q8 o3 y y2 q3 q0 q7 q9
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q8 with q3|⟨q3,y1,y6⟩|q3
   ·exact FQ.g17 _k73 15 x5 x1 x6 x2 u4 u2 m9 m6 ut av la high.eq q8 o3 y y2 q3
   ·exact FQ.g17 _k74 0 x1 x6 x2 u4 u2 m9 m6 ut av la high.eq q8 o3 y y2 q3 y1
   ·exact FQ.g17 _k74 1 x5 x1 x3 u2 m6 m8 ut av lm high.eq high.w2 q8 o3 y y2 q3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k74 2 x5 x1 x6 u4 u2 m9 m6 ut av lm la high.eq high.w2 q8 o3 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x236
section ProofsLocalPay72PriceProofG25663x257tr12
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F662_4
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hi:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def hj:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def hk:=m 4 (a (s v3 v4) v7)
def hl:=a (a (a (a (a (a (a (m 21968531141 (s v0 v1)) (m 3000 v1)) (m (-39999997000) v2)) (m 3835223824 v3)) (m 16164776576 (s v4 v5))) (m (-20000000000) v6)) (m (-3200028652) (s v7 v5))) (m 40000000000 v8)
def hm:=s (m 8 v3) (m 4 v7)
def hn:=m 2 (k 512)
def ho:=a (a hi (k 21)) (m 15 v15)
def hp:=m 3 (k 512)
def hq:=a (a hi (k 31)) (m 15 v15)
def hr:=m 4 (a (s v4 v7) v5)
def hs:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def ht:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def hu:=s (s (s (a (m 5 (a (a hm v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def hv:=s v10 (m 2 v5)
def hw:=m (-2) (k 512)
def hx:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def hy:=m 5 (k 512)
def hz:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def hA:=m 4 (a (s v0 v1) v2)
def hB:=s (a (m 3 v6) v2) (m 2 v0)
def hC:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def hD:=m (-6) (k 512)
def hE:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def hF:=s (m 2 v4) v5
def hG:=m 2 v11
def hH:=s v4 v6
def eV:=L (k 2) v0
def e4:=L v0 z0
def fX:=L hn v0
def gJ:=E v0 (k 512)
def dw:=L (k 512) v0
def es:=L (m 4 v0) v1
def gX:=L v1 (k 512)
def h5:=L v1 hn
def he:=L v1 hp
def hg:=L (k 2) v1
def fx:=L (s v1 (m 2 v0)) (m 4 z0)
def fy:=L (a (s v0 (m 2 v1)) z1) v2
def fz:=L v2 (s v0 (m 2 v1))
def fF:=L hn hA
def fG:=L hA (k 512)
def f3:=E hA hn
def fa:=L hp hA
def fL:=E v1 (s (a (m 2 v0) v2) v3)
def fM:=E (m 4 (a (s v4 v3) v1)) hy
def fP:=L (k 3) v2
def fY:=L (a (k 333) z1) v4
def g1:=L v3 (k 360)
def cF:=L v0 z1
def gf:=L (k 512) v1
def gl:=E v2 (s (a (m 2 v1) v3) v4)
def gs:=E (m 4 (a (s v5 v4) v2)) hy
def gy:=E v3 z1
def gH:=L (k 4) (s (m 2 v5) v2)
def gI:=L (s v4 v0) (m 2 (k 179))
def bG:=L z0 v1
def gK:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def gL:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def gM:=E v4 z1
def gN:=E v5 z1
def b2:=L z0 v0
def cG:=L (a v2 v1) z1
def cd:=L z0 v3
def cT:=L (a (s (m 4 v1) (m 3 v2)) v3) hF
def el:=L (s (m 2 v5) (m 2 v2)) v6
def em:=L v5 (a v7 v2)
def gO:=E hr (k 512)
def en:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def gP:=E hr hn
def gQ:=L hp hr
def eo:=L (a v1 v0) z1
def f:=L z0 v2
def ep:=L (a (s (m 4 v0) (m 3 v1)) v3) hF
def cs:=L (k 512) v6
def fo:=L (a v7 z1) v5
def er:=E v5 (s (a (m 2 v6) v2) v7)
def gR:=E hr (m 0 (k 512))
def gS:=E hr (m 1 (k 512))
def gT:=E hr hp
def gU:=L v7 (k 460)
def et:=E v5 (s (a (m 2 v6) v7) v8)
def gV:=E (m 4 (a (s v4 v8) v5)) hp
def gW:=L (s v8 v0) (m 2 (k 230))
def dx:=L (k 3) v7
def fp:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def fq:=L (k 512) v5
def fr:=L (a v2 v0) v6
def fs:=E v4 (s (a (m 2 v5) v7) v8)
def gY:=E (m 4 (a (s v3 v8) v4)) hp
def gZ:=L (m 2 (a (k 230) z1)) (s v8 v6)
def h0:=L v8 (k 462)
def N:=L z0 v4
def h1:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def h2:=L (k 512) v7
def h3:=E v6 (s (a (m 2 v7) v3) v8)
def h4:=E (m 4 (a (s v5 v8) v6)) hy
def h6:=L (s v8 v0) (m 2 (k 178))
def h7:=L (a (s (m 4 v0) (m 3 v3)) v2) hF
def h8:=L (a v3 v0) v7
def h9:=E v5 (s (a (m 2 v6) v1) v8)
def eu:=E (m 4 (a (s v4 v8) v5)) hy
def ha:=L v8 (k 358)
def hb:=L (m 2 (a (k 178) z1)) (s v8 v7)
def hc:=L (a (s (m 4 v1) (m 3 v3)) v2) hF
def ft:=L (s v8 v0) (m 2 (k 179))
def hd:=L (s (a (a (s (m 2 v8) v5) z1) v0) v7) (s (a (m 3 v0) v1) (m 2 v3))
def hf:=E (m 4 (a (s v3 v8) v4)) hy
def fu:=L v3 (k 333)
def fv:=L v6 z0
def e:=T (a (a (a (a (a (a hl (m 540378508 v9)) (m 804392200 v10)) (m 40000000010 v11)) (m 900545850 v12)) (m 134144495 v13)) (m 800007090 v14)) z0
def c:=L z0 v8
def b:=L v1 v0
def U:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def g:=L z0 v11
def A:=L z0 v9
def B:=L (a (a v6 v0) v2) z1
def b0:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def M:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def bD:=E (a (s v3 v4) v7) z0
def d:=L z0 v12
def be:=L z0 v13
def bg:=L z0 v14
def fw:=L (k 2) v10
def hh:=L hv (m 4 z0)
def y:=L z0 v6
def cU:=L (m 4 (a z0 z1)) hv
def eW:=L v3 (n z1)
def dc:=L v6 v4
def b3:=L z0 v5
def eX:=L v4 z0
def eY:=L (a (n z1) z1) v3
def eZ:=L (a z0 z1) v4
def x:=L (m 2 v5) v10
def V:=L v10 z0
def z:=L z0 v10
def cq:=L v6 z1
def bX:=L v2 z0
def bd:=L (k 512) v11
def bJ:=L (m 0 (k 512)) v14
def i:=L (n (k 512)) v12
def br:=L (a v2 v5) z1
def e5:=L v5 (a v3 v0)
def e6:=L (m 2 v2) (a v3 v0)
def e7:=L z0 (a (a v3 v7) v0)
def f0:=L hk (n (k 512))
def W:=L (n (k 512)) v13
def b1:=L hw v14
def j:=L hw v13
def fA:=L hk hw
def fB:=L (a hD (m 1 hk)) v14
def cN:=L v3 (s v15 (m 2 v7))
def f1:=E v2 z1
def fC:=E v15 z1
def bH:=L v5 z0
def fD:=E v6 z0
def fE:=L (k 2) v4
def f2:=L (a v2 (m 3 v5)) v15
def dd:=L (a (s v15 (m 2 v7)) z1) v3
def bK:=L (a v4 (m 2 v7)) (m 2 v15)
def o:=L (a v0 v2) z1
def bL:=L (s hj (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def bM:=L (s hj (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def de:=L z0 v15
def cr:=L (s (m 2 v7) (m 2 v0)) v15
def bC:=L v7 (a v4 v0)
def D:=E hk (k 512)
def cl:=L (s (a (a (s (m 5 (a (a hm v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def b9:=L (m (-3) (k 512)) v14
def fH:=L hv (m 4 (k 258))
def df:=L (a (a (s (s hm (k 34)) (m 31 v0)) v15) v6) v9
def fI:=L (m 4 (a (k 258) z1)) hv
def bx:=L (s (a (s (m 5 (a (a hm v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bf:=L v15 (a (a (m 2 v4) v0) z1)
def dg:=L (s hj (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bN:=L v15 z1
def e8:=L z0 (a ho hE)
def e9:=L z0 (a ho hC)
def dh:=L z0 (a ho hz)
def f4:=L z0 (a (m 6 ho) hs)
def f5:=L z0 (a (m 12 ho) ht)
def cO:=L (s hj (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def di:=L (s hj (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def f6:=L z0 (a hq hE)
def f7:=L z0 (a hq hC)
def f8:=L z0 (a hq hz)
def f9:=L z0 (a (m 6 hq) hs)
def fb:=L z0 (a (m 12 hq) ht)
def fJ:=L z0 (a ho (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def bO:=E hk hn
def bt:=L hD v14
def bY:=L hp hk
def h:=T (a (a (a (a (a (a (a (a hl (m 40000000120 v6)) (m 540378508 v9)) (m 804392200 v10)) (m (-8804659230) v11)) (m 40000000010 v12)) (m 900545850 v13)) (m 134144495 v14)) (m 800007090 v15)) z0
def fK:=L (n v0) v3
def bP:=L (s v11 (k 512)) v8
def J:=L (a v0 v2) v6
def cP:=L (s hG v0) v4
def fc:=L (a hD (m 1 hk)) v15
def bz:=L v5 z1
def bk:=L hD v15
def dj:=L hn v11
def ea:=E v8 v11
def eb:=E v11 hp
def ec:=L hG (m 3 v8)
def ed:=L (m 4 (k 512)) v11
def ee:=L (m 4 (k 512)) v8
def fd:=L v11 v4
def dk:=L (a (k 512) v6) v4
def fe:=L (a v6 v5) (a v4 v0)
def bZ:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def bb:=E v11 (k 512)
def fN:=L (m 4 (k 512)) v13
def fO:=L hp v14
def ff:=L (m 6 (k 512)) v15
def dl:=E hk hp
def cE:=L (m (-4) (k 512)) v15
def fg:=L hH (m 2 (k 230))
def fQ:=L v3 (k 281)
def fR:=L (a (k 460) z1) v4
def fS:=L (m 2 (a (k 230) z1)) hH
def fT:=L z1 v5
def fU:=L (a (k 462) z1) v4
def bQ:=E hk hy
def bA:=L (m 0 (k 512)) v15
def dm:=L (m 2 (a (k 179) z1)) hH
def fV:=L v7 (k 666)
def fW:=L (a (k 666) z1) v7
def bi:=L (a v2 (m 3 v5)) v16
def fZ:=L hk z0
def cQ:=L (a hG v16) (a v7 v4)
def bm:=L z0 v16
def ca:=L (a (a (s (s hm (k 34)) (m 31 v0)) v16) v6) v9
def ef:=L v7 v4
def g0:=L hy hk
def cR:=L (m 7 (k 512)) hk
def dn:=E v3 (s v4 v7)
def dp:=L (n (k 512)) v14
def dq:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def g2:=L v16 (k 512)
def dr:=L hn v13
def g3:=L v16 hn
def fh:=L (k 512) v14
def g4:=L v16 (s (m 4 v11) (k 512))
def g5:=L (m 2 v5) (a v4 v0)
def g6:=L (m 2 v2) v4
def g7:=L (s v16 (k 512)) v13
def g8:=L (s v16 hn) v14
def g9:=L (a hw (m 2 v16)) v15
def fi:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def ga:=L (a v4 z1) v7
def ba:=E v7 (s (a hG v16) v4)
def gb:=L (a (k 281) z1) v3
def gc:=E hk (m 4 (k 512))
def ds:=L hw v15
def fj:=L (a (k 358) z1) v4
def dt:=L hH (m 2 (k 179))
def gd:=L v16 z1
def gg:=L (k 2) v16
def eg:=L (a z0 z1) v6
def cm:=L (s (a (a (s (m 5 (a (a hm v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def gh:=L v10 (k 2)
def gi:=L (a (k 333) z1) v3
def gj:=L (a (k 360) z1) v4
def gk:=E v16 z1
def bE:=G (m 2 (s (m 3 v4) hG)) (a (m 3 (s v16 v0)) v6)
def bF:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cb:=E hk (m 6 (k 512))
def cc:=L (m (-3) (k 512)) v15
def fk:=L hH (m 2 (k 170))
def gm:=L hv (m 4 (k 174))
def gn:=L (m 4 (a (k 174) z1)) hv
def go:=L (m 2 (a (k 170) z1)) hH
def gp:=L (k 3) v16
def eh:=L hB hx
def du:=L (s hu (m 20 hx)) (m 2 v9)
def gq:=L v9 (k 1653)
def gr:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def gu:=L (a (k 1653) z1) v9
def gv:=L (k 2) hB
def ei:=L (s hu (m 20 hB)) (m 2 v9)
def ej:=L hx z0
def ek:=L (s (s (a (m 5 (a (a hm v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def fl:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dv:=L (m 8 (k 512)) hk
def gw:=E v11 hn
def cS:=L (m 4 (s (s (a v16 hG) v7) v4)) v17
def gx:=L v17 (k 512)
def gz:=L v17 hn
def gA:=L v17 hp
def fm:=L (s v17 (k 512)) v13
def gB:=L (s v17 hn) v14
def gC:=L (a hw (m 2 v17)) v15
def gD:=L v16 (a z1 (s v16 v17))
def gE:=L (s v16 v17) (m 2 z0)
def gF:=L (s v16 v17) v16
def gG:=L (m 2 (a z0 z1)) (s v16 v17)
def l:Int:=40000000000
def q:Int:=134144495
def r:Int:=40000000010
def t:Int:=800007090
def w:Int:=900545850
def I:Int:=21968528141
def b4:Int:=120000000030
def b5:Int:=2400021270
def b6:Int:=2701637550
def b7:Int:=402433485
def b8:Int:=540378508
def bc:Int:=120000000000
def bh:Int:=2413176600
def bj:Int:=804392200
def bl:Int:=5677981762
def bn:Int:=1621135524
def bo:Int:=6482373962
def bp:Int:=7035252476
def bq:Int:=270189254
def bs:=-3660698496
def bu:Int:=12964747924
def bv:Int:=65905584423
def bw:Int:=2701892540
def bB:Int:=8105677620
def bI:Int:=26488875764
def bR:Int:=17033945286
def bS:Int:=19447121886
def bT:Int:=201098050
def bU:Int:=58870331947
def bV:Int:=72964749124
def bW:Int:=810567762
def ce:Int:=12000106350
def cf:Int:=12065883000
def cg:Int:=2012167425
def ch:Int:=45929496248
def ci:Int:=600000000150
def cj:Int:=60000000360
def ck:Int:=64823739620
def cn:Int:=13508187750
def co:Int:=200000000000
def cp:Int:=31858980736
def ct:Int:=200000000050
def cu:Int:=2208909836
def cv:Int:=22964748124
def cw:Int:=34447122186
def cx:Int:=38894243772
def cy:Int:=4000035450
def cz:Int:=4502729250
def cA:Int:=600000000000
def cB:Int:=641208370
def cC:Int:=670722475
def cD:Int:=7560962844
def cH:Int:=135094627
def cI:Int:=2157177764
def cJ:Int:=22682888532
def cK:Int:=339280458
def cL:Int:=5476883712
def cM:Int:=57785267434
def cV:=-10982095488
def cW:Int:=13519794572
def cX:Int:=143507089038
def cY:Int:=15140930096
def cZ:Int:=1631467396
def d0:Int:=16770738956
def d1:Int:=210753180868
def d2:Int:=23246607716
def d3:Int:=248422163487
def d4:Int:=26170789974
def d5:Int:=26413977690
def d6:Int:=27578309116
def d7:Int:=3508124034
def d8:Int:=4052838810
def d9:Int:=48541708612
def da:Int:=81105758628
def db:Int:=89246820932
def dy:=-3648347372
def dz:Int:=10982095488
def dA:Int:=109842640705
def dB:Int:=113093486
def dC:Int:=137788488744
def dD:Int:=16000141800
def dE:Int:=16087844000
def dF:Int:=18010917000
def dG:Int:=21043768596
def dH:Int:=214553052204
def dI:Int:=2294025691
def dJ:Int:=2682889900
def dK:Int:=28764178680
def dL:Int:=300763743435
def dM:Int:=30262855784
def dN:Int:=34615218928
def dO:Int:=3799871336
def dP:Int:=39999997000
def dQ:Int:=4021961000
def dR:Int:=439370562820
def dS:Int:=45422790288
def dT:Int:=52341579948
def dU:Int:=53528467908
def dV:Int:=5403785080
def dW:Int:=5752835736
def dX:Int:=60152748687
def dY:Int:=61062763604
def dZ:Int:=6471533292
def e0:Int:=79466627292
def e1:Int:=800000000000
def e2:Int:=800000000200
def e3:Int:=85446949596
def ev:=-13599943096
def ew:=-18303492480
def ey:=-21662319925
def ez:=-4100721316
def eA:=-958805956
def eB:Int:=0xe93cde63a6
def eC:Int:=1147409109085
def eD:Int:=117740663894
def eE:Int:=124630705590
def eF:Int:=151219256880
def eG:Int:=153779696987
def eH:Int:=161788332300
def eI:Int:=1647639610575
def eJ:Int:=223333616755
def eK:Int:=240000000000
def eL:Int:=240000000060
def eM:Int:=280000000000
def eN:Int:=280000000070
def eO:Int:=3000000000000
def eP:Int:=3000000000750
def eQ:Int:=302818601920
def eR:Int:=325305486945
def eS:Int:=567072213300
def eT:Int:=743507089038
def eU:Int:=843076944905
@[reducible] def c0:List FQ.C:=[p [eV,e4] [1,1],p [e4,eV] [1,1],p [fX,gJ] [1,1]]
@[reducible] def c1:List FQ.C:=[p [dw,es,gX] [4,1,1],p [dw,es,h5] [4,1,1],p [dw,es,he] [4,1,1],p [e4,hg,fx] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [fy,fz] [1,1],p [fF,fG] [1,1],p [f3,fa] [1,1],p [fa,f3] [1,1]]
@[reducible] def c3:List FQ.C:=[p [dw,fL,fM,fP,fY,g1] [8,-4,1,4,4,8]]
@[reducible] def c4:List FQ.C:=[p [cF,gf,gl,gs,gy,gH,gI] [10,12,-6,1,-6,2,10],p [cF,bG,gK,gL,gM,gN] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [b2,bG,cG,cd,cT,el,em,gO,en] [1,51,43,2,2,1,4,-1,1],p [b2,bG,cG,cd,cT,el,em,gP,en] [1,51,43,2,2,1,4,-1,1],p [b2,bG,cG,cd,cT,el,em,gQ,en] [1,51,43,2,2,1,4,1,1],p [b2,eo,f,cd,ep,cs,fo,er,gR] [14,6,1,2,2,2,5,-1,1],p [b2,eo,f,cd,ep,cs,fo,er,gS] [14,6,1,2,2,2,5,-1,1],p [b2,eo,f,cd,ep,cs,er,gT,gU] [14,6,6,2,2,12,-6,1,10]]
@[reducible] def c6:List FQ.C:=[p [cF,bG,cG,cd,cT,cs,et,gV,gW,dx] [10,14,6,2,2,12,-6,1,10,6],p [b2,bG,fp,fq,fr,fs,gY,gZ,dx,h0] [14,2,2,12,6,-6,1,6,6,16],p [cF,bG,cG,cd,N,h1,h2,h3,h4,h6] [10,14,6,6,2,2,12,-6,1,10],p [b2,bG,f,h7,cs,h8,h9,eu,ha,hb] [14,6,2,2,12,6,-6,1,16,6],p [cF,bG,f,hc,cs,et,eu,ft,hd] [7,5,2,2,6,-3,1,1,3],p [b2,bG,fp,fq,fr,fs,hf,dx,fu,fv] [56,8,8,8,24,-4,-1,4,20,24],p [cF,bG,cG,cd,cT,cs,et,eu,dx,ft] [10,14,6,2,2,12,-6,1,6,10]]
@[reducible] def c7:List FQ.C:=[p [e,c,f,b,U,g,A,B,b0,M,bD,d,be,bg,fw,hh] [1,l,4690169984,19623444849,2345083292,r,b8,4690166184,15309831216,2600,854942760,w,q,t,9631849454,8827457254],p [e,c,y,f,N,U,g,A,B,b0,d,be,bD,bg,cU,eW] [1,l,29615035044,103167132370,29255294303,I,r,b8,43937053282,bl,w,q,-18768499489,t,bj,bU],p [e,c,b2,b,g,A,dc,b3,b0,bD,d,be,bg,cU,eX,eY] [1,l,3000,I,r,b8,1500,28644033476,19999998500,3200028652,w,q,t,bj,7035252076,bp],p [e,c,b,U,g,A,b3,B,b0,M,bD,d,be,bg,cU,eZ] [5,co,102807394229,7035246476,ct,bw,58797134668,28141000904,57788476144,14070522952,-5105626168,cz,cC,cy,dQ,14070509952],p [e,c,y,f,N,U,g,A,x,B,d,be,bD,bg,V,eW] [1,l,23937053282,91811168846,34933276065,I,r,b8,bo,43937053282,w,q,-18768499489,t,bl,bU],p [e,c,b2,b,g,A,z,dc,b3,b0,bD,d,be,bg,eX,eY] [1,l,3000,I,r,b8,bj,1500,27035249076,19999998500,3200028652,w,q,t,7035252076,bp],p [e,c,cq,b,g,A,x,B,M,bD,d,be,bg,V,eZ,bX] [1,l,5929498048,I,r,b8,bo,7035249476,bp,-3835223824,w,q,t,bl,bu,18894242572],p [e,c,b,U,A,z,dc,b3,B,b0,M,bD,d,be,bd,bJ] [1,l,19623444849,2345083292,b8,bj,2345084992,12964744524,4690166184,12964746224,2600,854942760,w,q,r,t],p [e,c,i,b2,b,g,A,x,br,e5,B,e6,e7,f0,W,b1] [3,bc,b6,7800,bv,b4,bn,bh,28641419096,5426471476,60000000000,15679285952,cx,12123582432,b7,b5],p [e,c,i,j,b2,b,A,x,br,e5,B,e6,e7,f0,bd,bJ] [3,bc,b6,b7,7800,bv,bn,bh,28641419096,5426471476,60000000000,15679285952,cx,12123582432,b4,b5],p [e,c,i,j,bG,b,g,A,x,br,e5,B,e6,e7,fA,fB] [3,bc,b6,b7,7800,65905592223,b4,bn,bh,28641419096,5426471476,60000000000,15679285952,cx,9723561162,b5]]
@[reducible] def c8:List FQ.C:=[p [e,c,b2,b,g,A,z,bD,d,be,bg,cN,f1,fC,bH,fD,fE] [1,l,3000,I,r,b8,bj,-10870476300,w,q,t,bp,dP,bp,bu,20000000000,27035252876],p [e,c,b,g,A,z,b3,br,f2,B,M,bD,d,be,bg,dd,bK] [1,l,I,r,b8,bj,2964745624,7035246476,2964749024,9999998500,10000001500,13200024952,w,q,t,17035248776,7035249876],p [e,c,b,U,g,A,z,b3,B,b0,M,bD,d,be,bg,dd,bK] [5,co,102807394229,7035246476,ct,bw,dQ,50753212668,28141000904,57788476144,14070522952,23035393736,cz,cC,cy,28141019904,14070509952],p [e,c,o,b,U,g,x,B,M,bD,d,be,bg,V,dd,bK,bL] [3,bc,18070655806,57240523087,8665061336,b4,bS,44625232530,11321928660,100943061416,b6,b7,b5,bR,127541320696,31347949868,bW],p [e,c,o,b,U,g,A,x,B,bD,d,be,bg,V,dd,bK,bM] [51,2040000000000,87836515292,871148167859,249246767332,2040000000510,1629808860,330601072062,955176262380,1994147467312,45927838350,6841369245,40800361590,289577069862,2209840248632,651153960976,12964747524],p [e,c,i,j,f,o,de,b,g,b0,M,cr,bC,D,cl,b9,fH] [1,l,w,q,8116009492,13519791572,1211679795,I,r,5137603254,12160504206,1490212745,24317033260,-6362591036,b8,t,1357121832],p [e,c,i,j,f,o,N,de,b,g,df,b3,b0,M,D,b9,fI] [1,l,w,q,29190771304,30271525320,4863406972,b8,I,r,b8,523690316,5939826920,cW,-2039562972,t,bj],p [e,c,i,j,y,N,b,df,B,b0,M,cr,bC,D,cl,bd,bJ] [1,l,w,q,13363512093,4798322796,I,cK,24037485770,cL,2504371903,1344770708,17978587653,dy,bT,r,t],p [e,c,i,j,f,o,de,b,g,b0,M,cr,bC,D,bx,cl,b9] [1,l,w,q,23609817074,26751729434,1042039566,I,r,cL,12952158608,1659852974,9614880080,ez,dB,bT,t],p [e,c,i,j,f,o,de,b,b0,M,cr,bC,D,bx,cl,bd,bJ] [1,l,w,q,23609817074,26751729434,1042039566,I,cL,12952158608,1659852974,9614880080,ez,dB,bT,r,t],p [e,c,i,j,f,o,b,g,bf,z,b3,B,b0,D,bx,cN,b9] [3,bc,b6,b7,dG,dY,bv,b4,dS,bh,dZ,dN,cJ,ey,b8,dU,b5],p [e,c,i,j,f,o,b,bf,z,b3,B,b0,D,bx,cN,bd,bJ] [3,bc,b6,b7,dG,dY,bv,dS,bh,dZ,dN,cJ,ey,b8,dU,b4,b5],p [e,c,i,j,y,N,b,g,x,B,M,D,V,bK,dg,b9,bN] [3,bc,b6,b7,35400778478,59997513396,bv,b4,bS,46484533096,44863406572,cV,bR,12438208288,bW,b5,32982094196],p [e,c,i,j,y,f,N,b,g,bf,x,B,M,D,V,b9,e8] [1,l,w,q,43244946180,d6,cI,I,r,bw,bo,bI,d2,bs,bl,t,bq],p [e,c,i,j,f,o,N,b,g,bf,x,M,bC,D,V,b9,e9] [1,l,w,q,10277523524,bI,cD,I,r,bw,bo,11894322380,544715176,bs,bl,t,bq],p [e,c,i,j,y,f,o,N,b,g,x,M,D,V,bK,b9,dh] [1,l,w,q,8650392796,d0,bI,d7,I,r,bo,cY,bs,bl,d8,t,bq]]
@[reducible] def c9:List FQ.C:=[p [e,c,i,j,y,f,o,N,b,g,bf,x,M,D,V,b9,f4] [3,bc,b6,b7,4336038068,34100861628,e0,cJ,bv,b4,dV,bS,37317112668,cV,bR,b5,cH],p [e,c,i,j,y,f,o,N,b,g,bf,x,M,D,V,b9,f5] [6,eK,5403275100,804866970,19479646296,89816863576,158933254584,45365777064,131811168846,eL,dV,cx,85441795496,-21964190976,34067890572,4800042540,cH],p [e,c,i,j,y,f,o,N,b,bf,x,M,D,V,dg,bd,bJ] [1,l,w,q,4597553986,d6,bI,cI,I,bw,bo,d2,bs,bl,bq,r,t],p [e,c,i,j,f,o,N,b,g,z,b3,b0,M,D,cO,b9,bN] [1,l,w,q,10277523524,12979413064,12158516830,I,r,bj,21070424744,17017586334,cZ,bs,bq,t,bB],p [e,c,i,j,y,f,o,N,b,g,bf,x,M,D,V,b9,e8] [1,l,w,q,16756070416,d6,bI,cI,I,r,bw,bo,d2,bs,bl,t,bq],p [e,c,i,j,y,N,b,g,x,B,M,bC,D,V,cO,b9,dh] [1,l,w,q,19323694597,10262855384,I,r,bo,23786983224,8106506888,4332530668,bs,bl,cH,t,cH],p [e,c,i,j,f,o,N,b,g,bf,x,M,bC,D,V,b9,f4] [3,bc,b6,b7,25428785492,e0,cJ,bv,b4,dV,bS,32981074600,4336038068,cV,bR,b5,cH],p [e,c,i,j,y,N,b,g,bf,x,B,M,bC,D,V,b9,f5] [6,eK,5403275100,804866970,133504469092,45365777064,131811168846,eL,dV,cx,158933254584,40533363708,44908431788,-21964190976,34067890572,4800042540,cH],p [e,c,i,j,f,o,b,bf,z,b3,B,b0,M,D,cO,bd,bJ] [1,l,w,q,10277524324,17032252274,I,bB,bj,bu,4052838410,bu,cZ,bs,bq,r,t],p [e,c,i,j,f,o,N,b,g,x,B,M,D,V,bK,di,b9] [1,l,w,q,d0,22980752130,d7,I,r,bo,3508123634,cY,bs,bl,d8,bq,t],p [e,c,i,j,f,o,N,b,x,B,M,D,V,bK,di,bd,bJ] [1,l,w,q,d0,22980752130,d7,I,bo,3508123634,cY,bs,bl,d8,bq,r,t],p [e,c,i,j,y,N,b,g,z,b3,B,b0,D,bL,b9,f6,bN] [30,1200000000000,27016375500,4024334850,291038427305,658091653250,659055844230,1200000000300,24131766000,608260643700,248677342400,498601540710,-109820954880,5811651929,24000212700,dI,487872411230],p [e,c,i,j,y,f,N,b,g,bf,x,B,M,D,V,b9,e9] [1,l,w,q,27033590940,11366953876,cD,I,r,bw,bo,bI,12439037556,bs,bl,t,bq],p [e,c,i,j,y,f,o,N,b,g,x,M,D,V,bL,b9,dh] [11,440000000000,9906004350,1475589445,50573093846,160161095656,283271955784,83170591284,241653809551,440000000110,71306113582,158444553436,-40267683456,62457799382,bW,8800077990,2161514032],p [e,c,i,j,o,N,b,g,z,b3,B,b0,D,bL,b9,f7,bN] [20,e1,dF,dJ,197848994355,408140759620,dR,e2,dE,313746068160,29109919005,286520513320,-73213969920,3109759389,dD,dI,271721008030],p [e,c,i,j,y,f,o,N,b,g,bf,x,M,D,V,b9,e9] [1,l,w,q,544715176,11366953876,bI,cD,I,r,bw,bo,12439037556,bs,bl,t,bq]]
@[reducible] def c10:List FQ.C:=[p [e,c,i,j,y,f,o,N,b,g,x,M,D,V,bL,b9,f8] [11,440000000000,9906004350,1475589445,50573093846,160161095656,283271955784,83170591284,241653809551,440000000110,71306113582,158444553436,-40267683456,62457799382,bW,8800077990,2161514032],p [e,c,i,j,o,N,b,g,z,b3,B,b0,D,bL,b9,f9,bN] [120,4800000000000,108065502000,16097339400,1255914736860,2380023786990,2636223376920,4800000001200,96527064000,1836595895140,151719257120,1696182823010,-439283819520,18658556334,96000850800,dI,1584445534360],p [e,c,i,j,o,N,b,g,z,b3,B,b0,D,bL,b9,fb,bN] [260,0x975704e4000,234141921000,34877568700,2606447311980,5259949361240,5711817316660,0x975704e4a28,209141972000,4078698886080,344018561700,3724766673160,-951781608960,42720897748,208001843400,dI,3509432847480],p [e,c,i,j,f,o,b,bf,z,b3,B,b0,D,bx,bL,bd,bJ] [75,eO,67540938750,10060837125,eE,eC,eI,eB,60329415000,eH,eU,eS,-251612130290,4588051382,13382116977,eP,60000531750],p [e,c,i,j,y,N,b,g,z,b3,B,b0,D,bM,b9,f6,bN] [25,0xe8d4a51000,22513646250,3353612375,208630719835,616212316880,549213203525,0xe8d4a510fa,20109805000,448767350460,245975464860,386443024280,-91517462400,5811651929,20000177250,943079421,416246429240],p [e,c,i,j,y,N,b,g,bf,z,b3,B,b0,M,D,b9,fJ] [1,l,w,q,18648221462,5138762162,I,r,bB,bj,2687223600,21085090684,7825985762,cZ,bs,t,bq],p [e,c,i,j,y,f,o,N,b,g,x,M,D,V,bM,b9,dh] [5,co,cz,cC,25014189335,83853694780,132444378820,37804814220,dA,ct,32411869810,75704650480,ew,28389908810,405283881,cy,945662389],p [e,c,i,j,o,N,b,g,z,b3,B,b0,D,bM,b9,f7,bN] [5,co,cz,cC,42983583195,117583986850,dA,ct,dQ,78436517040,13756145145,71630128330,ew,1036586463,cy,314359807,75704650480],p [e,c,i,j,y,N,b,g,bf,x,B,M,bC,D,V,b9,e8] [1,l,w,q,29455791622,cI,I,r,bw,bo,bI,9457453158,13789154558,bs,bl,t,bq],p [e,c,i,j,y,f,o,N,b,g,x,M,D,V,bM,b9,f8] [5,co,cz,cC,25014189335,83853694780,132444378820,37804814220,dA,ct,32411869810,75704650480,ew,28389908810,405283881,cy,945662389],p [e,c,i,j,o,N,b,g,z,b3,B,b0,D,bM,b9,f9,bN] [30,1200000000000,27016375500,4024334850,267332293380,696073126890,659055844230,1200000000300,24131766000,464331906100,79393272800,426637171910,-109820954880,6219518778,24000212700,314359807,447940706740],p [e,c,i,j,o,N,b,g,z,b3,B,b0,D,bM,b9,fb,bN] [200,8000000000000,180109170000,26828899000,1725630523940,4703359474000,4393705628200,8000000002000,160878440000,3137460681600,543958609660,2865205133200,-732139699200,42720897748,160001418000,943079421,3028186019200],p [e,c,i,j,f,o,b,bf,z,b3,B,b0,D,bx,bM,bd,bJ] [20,e1,dF,dJ,51077677460,eR,dR,eQ,dE,43143555280,eJ,eF,-70070371850,628719614,4460705659,e2,dD],p [e,c,i,j,y,N,b,g,df,f2,B,b0,M,bC,bO,cl,bt] [1,l,w,q,12691126739,4125937442,I,r,cK,1344770708,24037485770,3459727650,3849142611,19323358361,dy,bT,t],p [e,c,i,j,o,N,b,g,B,b0,M,cr,bC,bO,bx,cl,bt] [1,l,w,q,14946820897,2084079132,I,r,11804908537,cL,1147250071,bw,19335709485,ez,dB,bT,t],p [e,c,i,j,f,o,b,g,bf,z,b3,B,b0,bO,bx,cN,bt] [3,bc,b6,b7,dG,dY,bv,b4,dS,bh,dZ,dN,cJ,ey,b8,dU,b5]]
@[reducible] def c11:List FQ.C:=[p [e,c,i,j,y,f,o,N,b,g,bf,x,M,bO,V,dg,bt] [1,l,w,q,4597553986,d6,bI,cI,I,r,bw,bo,d2,bs,bl,bq,t],p [e,c,i,j,f,o,b,g,bf,z,b3,B,b0,M,bO,cO,bt] [1,l,w,q,10277524324,17032252274,I,r,bB,bj,bu,4052838410,bu,cZ,bs,bq,t],p [e,c,i,j,f,o,N,b,g,x,B,M,bO,V,bK,di,bt] [1,l,w,q,d0,22980752130,d7,I,r,bo,3508123634,cY,bs,bl,d8,bq,t],p [e,c,i,j,f,o,b,g,bf,z,b3,B,b0,bO,bx,bL,bt] [75,eO,67540938750,10060837125,eE,eC,eI,eP,eB,60329415000,eH,eU,eS,-251612130290,4588051382,13382116977,60000531750],p [e,c,i,j,f,o,b,g,bf,z,b3,B,b0,bO,bx,bM,bt] [20,e1,dF,dJ,51077677460,eR,dR,e2,eQ,dE,43143555280,eJ,eF,-70070371850,628719614,4460705659,dD],p [e,c,i,j,y,N,b,g,df,B,b0,M,cr,bC,bY,cl,bt] [1,l,w,q,13363512093,4798322796,I,r,cK,24037485770,cL,2504371903,1344770708,17978587653,3648347372,bT,t],p [e,c,i,j,o,N,b,g,B,b0,M,cr,bC,bY,bx,cl,bt] [1,l,w,q,14946820897,2084079132,I,r,11804908537,cL,1147250071,bw,19335709485,4100721316,dB,bT,t],p [e,c,i,j,f,o,b,g,bf,z,b3,B,b0,bY,bx,cN,bt] [3,bc,b6,b7,dG,dY,bv,b4,dS,bh,dZ,dN,cJ,21662319925,b8,dU,b5],p [e,c,i,j,y,f,o,N,b,g,bf,x,M,bY,V,dg,bt] [1,l,w,q,4597553986,d6,bI,cI,I,r,bw,bo,d2,3660698496,bl,bq,t],p [e,c,i,j,f,o,b,g,bf,z,b3,B,b0,M,bY,cO,bt] [1,l,w,q,10277524324,17032252274,I,r,bB,bj,bu,4052838410,bu,cZ,3660698496,bq,t],p [e,c,i,j,y,f,o,b,g,dc,x,M,bY,V,bK,di,bt] [1,l,w,q,400,d0,bI,I,r,d7,bo,cY,3660698496,bl,d8,bq,t],p [e,c,i,j,f,o,b,g,bf,z,b3,B,b0,bY,bx,bL,bt] [75,eO,67540938750,10060837125,eE,eC,eI,eP,eB,60329415000,eH,eU,eS,251612130290,4588051382,13382116977,60000531750],p [e,c,i,j,f,o,b,g,bf,z,b3,B,b0,bY,bx,bM,bt] [20,e1,dF,dJ,51077677460,eR,dR,e2,eQ,dE,43143555280,eJ,eF,70070371850,628719614,4460705659,dD],p [h,W,b1,b2,o,fK,b,U,d,A,z,br,bP,bd,J,cP,fc] [1,w,q,7035250508,7035247788,7035251600,21968527849,292,r,b8,bj,bu,l,57124837202,20000000120,12964748216,t],p [h,W,b2,b,U,d,A,bz,x,br,bP,bd,J,D,cP,bg,bk] [3,b6,8160,bU,bp,b4,bn,cu,bh,cp,bc,185445014806,cj,cB,ch,b7,b5],p [h,W,b1,b2,b,U,d,A,bz,x,br,J,D,cP,dj,ea,bk] [3,b6,b7,8160,bU,bp,b4,bn,cu,bh,cp,cj,cB,ch,185445014806,-120000000000,b5]]
@[reducible] def c12:List FQ.C:=[p [h,W,b1,b2,b,U,d,A,bz,x,br,J,D,cP,eb,ec,bk] [3,b6,b7,8160,bU,bp,b4,bn,cu,bh,cp,cj,cB,ch,-145445014806,l,b5],p [h,W,b1,b2,b,U,d,A,bz,x,br,J,D,cP,ed,ee,bk] [3,b6,b7,8160,bU,bp,b4,bn,cu,bh,cp,cj,cB,ch,65445014806,bc,b5],p [h,b1,b2,b,U,d,A,bz,x,bP,bd,J,fd,dk,bO,be,bk] [3,b7,77788485144,bU,bp,b4,bn,34067890572,bh,bc,107656537822,91858981096,14070515512,cp,cB,b6,b5],p [h,c,y,b2,b,U,d,A,z,b3,fe,J,bZ,bb,fN,fO,ff] [3,bc,14070515512,30576572156,dX,dW,b4,bn,bh,bp,ch,91858981096,1282416740,d5,b6,b7,b5],p [h,c,W,b1,o,b,U,d,A,z,bb,dl,cE,fg,fQ,fR,bH] [3,bc,b6,b7,39999991000,45905584423,20000000000,b4,bn,bh,d5,-2599978511,b5,cj,38894242572,118894244132,cx],p [h,c,W,b1,y,b2,b,U,d,A,z,J,bb,dl,cE,fS,bH] [3,bc,b6,b7,14070515512,77788485144,bU,bp,b4,bn,bh,91858981096,d5,cB,b5,ch,cx],p [h,c,W,b1,y,b,U,d,A,br,J,bb,dl,cE,fT,fw,fU] [3,bc,b6,b7,45929504408,bU,bp,b4,bn,77788485144,14070495952,d5,cB,b5,38894241372,bh,ch],p [h,c,W,y,b2,b,d,A,z,bb,bQ,bg,bA,bX,bH,dm,fV] [1,l,w,40000000520,3000,I,r,b8,bj,8804659230,eA,q,t,dP,bu,20000000400,bp],p [h,c,W,y,f,b,U,d,A,z,J,bb,bQ,bg,bA,bH,fW] [1,l,w,2720,20000001200,11968527941,10000000200,r,b8,bj,19999997400,8804659230,4041194144,q,t,bu,cv]]
@[reducible] def c13:List FQ.C:=[p [h,W,b1,y,f,b,U,d,A,z,b3,bi,bP,bd,J,fZ,cQ,fc] [5,cz,cC,45929509848,8141013504,82807387829,27035252876,ct,bw,dQ,bV,ch,co,247835696346,54070490752,4723561208,ch,cy],p [h,W,y,b2,bm,b,U,d,A,z,bi,bP,bd,J,D,cQ,bg,bk] [15,cn,db,d9,bV,d3,da,ci,bB,cf,ck,cA,eT,d1,d4,dC,cg,ce],p [h,W,b1,y,b2,bm,b,U,d,A,z,bi,J,D,cQ,dj,ea,bk] [15,cn,cg,db,d9,bV,d3,da,ci,bB,cf,ck,d1,d4,dC,eT,-600000000000,ce],p [h,W,b1,y,b2,bm,b,U,d,A,z,bi,J,D,cQ,eb,ec,bk] [15,cn,cg,db,d9,bV,d3,da,ci,bB,cf,ck,d1,d4,dC,-543507089038,co,ce],p [h,W,b1,y,b2,bm,b,U,d,A,z,bi,J,D,cQ,ed,ee,bk] [15,cn,cg,db,d9,bV,d3,da,ci,bB,cf,ck,d1,d4,dC,cX,cA,ce],p [h,W,b1,b2,b,d,ca,bz,x,br,bi,bP,bd,J,dk,ef,bY,bk] [1,w,q,14591881772,I,r,b8,1618822028,bj,8116005972,b8,l,31195340770,31343612520,10803233892,cW,2039562972,t],p [h,W,b1,b2,b,d,ca,bz,x,br,bi,bP,bd,J,dk,ef,g0,bk] [1,w,q,14591881772,I,r,b8,1618822028,bj,8116005972,b8,l,31195340770,31343612520,10803233892,cW,2039562972,t],p [h,W,b1,b2,b,d,ca,x,br,bi,bP,bd,J,fd,dk,ef,cR,bk] [1,w,q,12973059744,I,r,b8,bj,9734828000,b8,l,32814162798,29724790492,1618822028,9184411864,cW,2039562972,t],p [h,c,b,U,d,A,bz,x,br,bd,J,dn,bZ,be,dp,dq,g2,cE] [3,bc,58870340107,7035244316,b4,bn,cu,bh,cp,65445014806,cj,2564817160,8160,b6,b7,cv,cv,b5],p [h,c,b,U,d,A,bz,x,br,bd,J,dn,bZ,dr,bg,dq,g3,bA] [3,bc,58870340107,7035244316,b4,bn,cu,bh,cp,65445014806,cj,2564817160,8160,b6,b7,cv,cv,b5],p [h,c,b,U,d,A,bz,x,br,J,dn,bZ,bb,dr,fh,dq,g4,bA] [3,bc,58870340107,7035244316,b4,bn,cu,bh,cp,cj,2564817160,8160,d5,b6,b7,cv,cv,b5],p [h,b2,b,U,d,A,x,br,g5,bP,J,dn,g6,g7,g8,dj,g9,dq] [3,14508415250,bU,bp,b4,bn,bh,2842166556,15612862008,bc,cj,2564833480,14508407090,b6,b7,125202476610,b5,7904113575],p [h,c,b1,f,bm,U,d,A,z,bi,bd,J,fi,ga,ba,bO,be,bk] [6,eK,804866970,289551870980,7059172861,36062956198,eL,3242271048,4826353200,25929495848,108897594686,167874107044,47874106324,128736897677,-80862775033,36215695525,5403275100,4800042540],p [h,c,W,b1,cq,b,d,A,z,b3,bi,bd,fi,ba,dl,cE,fg,gb] [1,l,w,q,47035233956,21968525141,r,b8,bj,107035225076,39999991000,71195325770,1500,-39999992500,10800004913,t,67035235576,47035240476],p [h,c,y,b2,bm,b,U,d,A,z,bi,bd,J,ba,gc,be,dp,ds] [15,cA,db,d9,bV,d3,da,ci,bB,cf,ck,cX,d1,-137788488744,d4,cn,cg,ce],p [h,c,W,b2,b,d,A,z,ba,bb,bQ,bg,bA,fj,bX,bH,dt,gd] [1,l,w,3000,I,r,b8,bj,bp,22875164182,eA,q,t,47035252996,dP,bu,20000000120,bp]]
@[reducible] def c14:List FQ.C:=[p [h,c,W,cq,f,o,U,d,A,z,bd,ba,bQ,bg,bA,bH,dt,gg] [2,80000000000,1801091700,125614775418,183622337692,87874106564,43937056282,80000000020,1080757016,1608784400,217872009328,-117740663894,20050916229,268288990,1600014180,25929495848,165614775658,eD],p [h,c,W,f,b,U,d,bz,ba,bb,bQ,bg,bA,fu,eg,cm,gh,dm] [1,l,w,11876345768,8999442449,12969085692,r,cD,bw,14208444310,-415844855,q,t,2151186660,43231941196,b8,1357121832,20530048536],p [h,c,W,o,b,U,d,A,bz,ba,bb,bQ,bg,bA,bX,eg,cm,dm] [1,l,w,2411054084,15936646399,6031881742,r,cK,10953767424,1005490250,10815639730,46154415,q,t,13461415948,37991139536,bT,16985649166],p [h,c,W,y,b2,b,d,A,bz,ba,bb,bQ,bg,bA,bX,gi,cm,gj] [2,80000000000,1801091700,42010980740,19305418800,43937056282,80000000020,678560916,21907534848,2010980500,21631279460,3108249701,268288990,1600014180,79999994000,36191290452,402196100,21907534848],p [h,c,W,b2,b,d,z,ca,J,ba,bb,bQ,bg,bA,f1,gk,bH,dm] [1,l,w,41631470916,I,r,bj,b8,58383201664,cW,35844248374,-2039562972,q,t,-18383204664,12979416064,bu,37842823036],p [h,c,b1,bm,b,d,bi,J,bE,ba,bF,bb,cb,be,cm,cc,fk,gm] [7,eM,939011465,45358428848,eG,eN,23975481852,145059203924,99628360102,248464417386,27741323306,160048008974,-44538137252,6303820950,3782649556,5600049630,113482404798,9499852824],p [h,c,b1,f,o,b,d,ca,b3,bi,bd,ba,bF,cb,be,cc,fk,gn] [3,bc,b7,241616163036,108638393908,bv,b4,bn,24266969844,19444953472,9233658206,-17823817948,58383201664,-6118688916,b6,b5,61621135884,bh],p [h,c,b1,y,b,d,ca,J,bE,ba,bb,cb,be,cm,cc,go,bX,bH] [1,l,q,16203172362,I,r,cK,22692715062,7275910088,23172500972,26046020822,dy,w,bT,t,10275206508,17307281938,10953767424],p [h,c,b1,y,b,d,ca,bz,J,bE,ba,bb,cb,be,cm,cc,bX,gp] [1,l,q,2502897018,I,r,cK,10953767424,27830318316,8988444506,23172500972,19195883150,dy,w,bT,t,12169678684,5137603254],p [h,c,b1,f,o,b,d,x,J,ba,bb,cb,be,V,eh,du,cc,gq] [5,co,cC,1286730945664,592259699204,dA,ct,32411869810,629647487840,429647485240,903318266630,-169617771400,cz,28389908810,264823743620,16482374162,cy,dM],p [h,c,b1,b2,bm,b,d,x,J,ba,bb,cb,be,V,gr,du,cc,fv] [3,bc,b7,85956153996,dM,bv,b4,bS,119999991000,15685644872,cM,cV,b6,bR,37842823036,bW,b5,97842813676],p [h,c,b1,o,bm,b,d,x,bE,ba,bF,bb,cb,be,V,cc,gu,eg] [21,840000000000,2817034395,204422971512,56682732516,461339090961,840000000210,136129853202,15176264380,-11153939376,158894241372,101884907558,-20134925076,18911462850,119237617002,16800148890,11347948668,435176266900],p [h,c,b1,cq,bm,b,d,x,bE,ba,bb,cb,be,V,gv,ei,cc,bX] [3,bc,b7,69449211889,3235766646,bv,b4,bS,27027089138,69739823148,cM,cV,b6,bR,41351196969,bW,b5,177562543209],p [h,c,b1,y,f,b,d,x,J,bE,ba,bb,cb,be,V,ej,ek,cc] [1,l,q,3242826880,23225944772,I,r,bo,63225941772,17292665368,47018925800,33671849358,-6362591036,w,bl,cD,b8,t],p [h,c,W,b1,y,bm,b,d,ca,bi,J,bE,ba,bF,bb,cR,cm,bk] [7,eM,6303820950,939011465,17520279126,1886009246,eG,eN,2374963206,25558790656,186293805336,54400688666,145170661052,17036845752,134371182050,25538431604,1407686350,5600049630],p [h,c,W,b1,f,o,b,d,x,J,ba,bF,bb,cR,V,eh,du,bk] [3,bc,b6,b7,88098026680,4306692428,bv,b4,bS,75159934864,15685644872,dM,cM,dz,bR,7579967252,bW,b5]]
@[reducible] def c15:List FQ.C:=[p [h,c,W,b1,cq,b,d,x,J,bE,ba,bF,fl,bb,cR,V,ei,bk] [3,bc,b6,b7,28098014920,bv,b4,bS,e0,8362029602,16980411186,14186179737,7714646445,cM,dz,bR,bW,b5],p [h,c,W,b1,y,f,b,d,x,J,bE,ba,bb,cR,V,ej,ek,bk] [1,l,w,q,3242826880,23225944772,I,r,bo,63225941772,17292665368,47018925800,33671849358,6362591036,bl,cD,b8,t],p [h,c,W,b1,y,bm,b,d,ca,bi,J,bE,ba,bF,bb,dv,cm,bk] [7,eM,6303820950,939011465,17520279126,1886009246,eG,eN,2374963206,25558790656,186293805336,54400688666,145170661052,17036845752,134371182050,25538431604,1407686350,5600049630],p [h,c,W,b1,f,o,b,d,x,J,ba,bF,bb,dv,V,eh,du,bk] [3,bc,b6,b7,88098026680,4306692428,bv,b4,bS,75159934864,15685644872,dM,cM,dz,bR,7579967252,bW,b5],p [h,c,W,b1,cq,b,d,x,J,bE,ba,bF,fl,bb,dv,V,ei,bk] [3,bc,b6,b7,28098014920,bv,b4,bS,e0,8362029602,16980411186,14186179737,7714646445,cM,dz,bR,bW,b5],p [h,c,W,b1,y,f,b,d,x,J,bE,ba,bb,dv,V,ej,ek,bk] [1,l,w,q,3242826880,23225944772,I,r,bo,63225941772,17292665368,47018925800,33671849358,6362591036,bl,cD,b8,t],p [h,W,b1,y,f,bm,b,U,d,A,z,bi,J,ba,bF,gw,ea,ds] [3,b6,b7,31047144572,14717728920,635195172,dX,dW,b4,bn,bh,bu,28952855788,ev,17447193316,-120785908502,-120000000000,b5],p [h,W,b1,y,f,bm,b,U,d,A,z,bi,J,ba,bF,eb,ec,ds] [3,b6,b7,31047144572,14717728920,635195172,dX,dW,b4,bn,bh,bu,28952855788,ev,17447193316,-80785908502,l,b5],p [h,W,b1,y,f,bm,b,U,d,A,z,bi,J,ba,bF,ed,ee,ds] [3,b6,b7,31047144572,14717728920,635195172,dX,dW,b4,bn,bh,bu,28952855788,ev,17447193316,785908502,bc,b5]]
@[reducible] def c16:List FQ.C:=[p [h,c,y,f,bm,b,U,d,A,z,bi,bd,J,bZ,be,dp,cS,gx,cE] [15,cA,e3,dO,bV,dL,dK,ci,bB,cf,ck,cX,dH,dT,cn,cg,cw,cw,ce],p [h,c,y,f,bm,b,U,d,A,z,bi,bd,J,bZ,dr,bg,cS,gz,bA] [15,cA,e3,dO,bV,dL,dK,ci,bB,cf,ck,cX,dH,dT,cn,cg,cw,cw,ce],p [h,c,y,f,bm,b,U,d,A,z,bi,bd,J,bZ,dr,fh,cS,gA,bA] [15,cA,e3,dO,bV,dL,dK,ci,bB,cf,ck,cX,dH,dT,cn,cg,cw,cw,ce],p [h,c,y,b2,bm,b,U,d,A,z,bi,fe,J,bZ,fm,gB,bb,cS,ff] [9,360000000000,43453816820,53238593764,23590297996,180458246061,17258507208,360000000090,4863406572,7239529800,13658554424,75707068044,212253252304,16263534360,8104912650,1207300455,4744228230,9312213105,7200063810],p [h,y,f,bm,b,U,d,A,z,bi,bP,J,bZ,be,dp,fm,dj,gC,cS] [15,e3,dO,bV,dL,dK,ci,bB,cf,ck,cA,dH,dT,3061278264,cg,10446909486,eT,ce,cw],p [h,c,W,b2,b,d,A,gD,ba,bb,bQ,bg,bA,fj,bX,bH,dt,cU,gE] [1,l,w,3000,I,r,b8,bp,bp,22875164182,eA,q,t,47035252996,dP,11355963524,20000000120,bj,bp],p [h,c,W,cq,f,o,U,d,A,gF,bd,ba,bQ,bg,bA,bH,dt,cU,gG] [2,80000000000,1801091700,125614775418,183622337692,87874106564,43937056282,80000000020,1080757016,eD,217872009328,-117740663894,20050916229,268288990,1600014180,22711927048,165614775658,1608784400,eD]]
end _F662_4
private theorem _k77:FQ.allOk 1 _F662_4.c0=true:=by decide +kernel
private theorem _k78:FQ.allOk 2 _F662_4.c1=true:=by decide +kernel
private theorem _k79:FQ.allOk 3 _F662_4.c2=true:=by decide +kernel
private theorem _k80:FQ.allOk 5 _F662_4.c3=true:=by decide +kernel
private theorem _k81:FQ.allOk 6 _F662_4.c4=true:=by decide +kernel
private theorem _k82:FQ.allOk 8 _F662_4.c5=true:=by decide +kernel
private theorem _k83:FQ.allOk 9 _F662_4.c6=true:=by decide +kernel
private theorem _k84:FQ.allOk 15 _F662_4.c7=true:=by decide +kernel
private theorem _k85:FQ.allOk 16 _F662_4.c8=true:=by decide +kernel
private theorem _k86:FQ.allOk 16 _F662_4.c9=true:=by decide +kernel
private theorem _k87:FQ.allOk 16 _F662_4.c10=true:=by decide +kernel
private theorem _k88:FQ.allOk 16 _F662_4.c11=true:=by decide +kernel
private theorem _k89:FQ.allOk 16 _F662_4.c12=true:=by decide +kernel
private theorem _k90:FQ.allOk 17 _F662_4.c13=true:=by decide +kernel
private theorem _k91:FQ.allOk 17 _F662_4.c14=true:=by decide +kernel
private theorem _k92:FQ.allOk 17 _F662_4.c15=true:=by decide +kernel
private theorem _k93:FQ.allOk 18 _F662_4.c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x257tr12:MixRules62 .psi 512 ⟨21968531141,3000,-39999997000,3835223824,16164776576,-20000000000,-3200028652,0,40000000000,40000000120,540378508,804392200,-8804659230,40000000010,900545850,134144495,0⟩ 800007090:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m8:=h.pay.floor;have m9:=h.pay.pos;have x0:=h.q.he.1;have x2:=h.q.hv.1;have x3:=h.q.hv.2;have x4:=h.q.hc;have x5:=h.q.hL;have x6:=h.q.hi;have x7:=h.q.hr;have x9:=h.q.hX;have u1:=h.limit;have u2:=h.cz;have u3:=h.bi;have u5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,y0,o7,t9⟩|⟨q4,y0⟩|⟨q4,y0⟩|⟨q4,y0⟩|⟨q4,y0⟩
  ·have fee73:=pickZero73_0 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
     ·exact FQ.g15 _k84 0 x4 x2 u3 u5 u2 m9 ez ezr erz q4 y0 o7 y8 q0 q6
     ·rcases step53 r (0) with q5|q5
      ·rcases step53 k (-1) with q2|q2
       ·exact FQ.g15 _k84 1 x4 x0 x2 x7 u5 u2 m9 ez ezr y0 o7 q3 y8 q6 q2
       ·exact FQ.g15 _k84 2 x4 x6 u3 u2 m9 re un ezr q4 y0 o7 y8 q6 q5 q2
      ·exact FQ.g15 _k84 3 x4 u3 u5 u2 m9 un ez ezr erz q4 y0 o7 y8 q6 q5
    ·rcases step53 r (0) with q6|q6
     ·rcases step53 k (-1) with q5|q5
      ·exact FQ.g15 _k84 4 x4 x0 x2 x7 u5 u2 m9 ut ez y0 o7 q3 y8 q0 q5
      ·exact FQ.g15 _k84 5 x4 x6 u3 u2 m9 m6 re un ezr q4 y0 o7 y8 q6 q5
     ·rcases h.vCases with q5|⟨q5,y9,o0,o5,t4,t2⟩
      ·exact FQ.g15 _k84 6 x4 h.q.he.2 u3 u2 m9 ut ez erz q4 y0 o7 y8 q0 q6 q5
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       exact FQ.g16 _k85 0 x4 x6 u3 u2 m9 m6 q4 y0 o7 y8 q7 q5 y9 t2 ve vr
    ·exact FQ.g16 _k85 1 x4 u3 u2 m9 m6 un uv av ez erz q4 y0 o7 y8 q7 y4
    ·exact FQ.g16 _k85 2 x4 u3 u5 u2 m9 m6 un ez ezr erz q4 y0 o7 y8 q7 y4
    ·exact FQ.g16 _k85 2 x4 u3 u5 u2 m9 m6 un ez ezr erz q4 y0 o7 y8 q7 y4
    ·exact FQ.g16 _k85 3 x4 x3 u3 u5 u2 ut ez erz q4 y0 o7 y8 q0 q7 y4 q9
    ·exact FQ.g16 _k85 4 x4 x3 u3 u5 u2 m9 ut ez q4 y0 o7 y8 q0 q7 y4 q9
   ·exact FQ.g15 _k84 7 x4 u3 u5 m9 m6 re un ez ezr erz q4 y0 o7 y8 o6
  ·have fee73:=pickZero73_1 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f8 _k82 0 x0 x2 x3 h.b0 u5 az hz.hw q4 q3)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k77 0 q3 q0)
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases splitGap53 h.modT (by decide) (258) with q5|q5
      ·exact FQ.g16 _k85 5 x4 x5 x9 x2 x3 h.q.ha u3 u2 ezr erz az hz.hw q4 q7 q1 q5
      ·exact FQ.g16 _k85 6 x4 x5 x9 x2 x3 x7 h.q.ha u3 u2 m8 un ezr erz q4 q1 q5
     ·exact FQ.g16 _k85 7 x4 x5 x9 x0 x7 u3 m8 ez ezr erz az hz.hw q4 q7 q1 y5
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k77 0 q0 q6)
     ·rcases fee73 with ⟨q5,y9⟩|⟨q5,y9,o0⟩
      ·exact FQ.g16 _k85 8 x4 x5 x9 x2 x3 h.q.ha u3 u2 ezr erz az hz.hw q4 q3 q1 y9
      ·exact FQ.g16 _k85 9 x4 x5 x9 x2 x3 h.q.ha u3 ezr erz az hz.hw q4 q3 q1 y9 o0
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·exact FQ.g16 _k85 10 x4 x5 x9 x2 x3 u3 u2 u1 m6 un ez ezr q4 q3 q7 q1
     ·exact FQ.g16 _k85 11 x4 x5 x9 x2 x3 u3 u1 m6 un ez ezr q4 q3 q7 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k77 1 q0 q5)
      ·exact False.elim (FQ.f3 _k79 0 q7 q5)
      ·exact FQ.g16 _k85 12 x4 x5 x9 x0 x7 u3 u2 ut ez erz q4 q0 y4 q9 q1 q5
      ·exact FQ.g16 _k85 13 x4 x5 x9 x0 x2 x7 u3 u2 u1 ut ez erz q4 q0 q1 q5
      ·exact FQ.g16 _k85 14 x4 x5 x9 x2 x3 x7 u3 u2 u1 ut erz hz.hw q4 q0 q1 y9
      ·exact FQ.g16 _k85 15 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 y4 q1 q5
      ·exact FQ.g16 _k86 0 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q5
      ·exact FQ.g16 _k86 1 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q5
     ·exact FQ.g16 _k86 2 x4 x5 x9 x0 x2 x3 x7 u3 u1 ut erz q4 q0 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k77 1 q0 q5)
      ·exact False.elim (FQ.f3 _k79 0 q7 q5)
      ·exact FQ.g16 _k86 3 x4 x5 x9 x2 x3 x7 u3 u2 m6 un ezr erz q4 q9 q1 q5
      ·exact FQ.g16 _k86 4 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q5
      ·exact FQ.g16 _k85 14 x4 x5 x9 x2 x3 x7 u3 u2 u1 ut erz hz.hw q4 q0 q1 y9
      ·exact FQ.g16 _k86 5 x4 x5 x9 x0 x7 u3 u2 ut ez erz hz.hw q4 q0 q9 q1 q5
      ·exact FQ.g16 _k86 6 x4 x5 x9 x2 x3 x7 u3 u2 u1 ut erz hz.hw q4 q0 q1 q5
      ·exact FQ.g16 _k86 7 x4 x5 x9 x0 x7 u3 u2 u1 ut ez erz hz.hw q4 q0 q1 q5
     ·exact FQ.g16 _k86 8 x4 x5 x9 x2 x3 u3 u1 m6 un ez ezr erz q4 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·exact FQ.g16 _k86 9 x4 x5 x9 x2 x3 x7 u3 u2 ut ez erz q4 q0 y4 q9 q1
     ·exact FQ.g16 _k86 10 x4 x5 x9 x2 x3 x7 u3 ut ez erz q4 q0 y4 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k77 1 q0 q5)
      ·exact False.elim (FQ.f3 _k79 0 q7 q5)
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k77 1 q0 q2)
       ·exact False.elim (FQ.f3 _k79 0 q7 q2)
       ·exact FQ.g16 _k86 11 x4 x5 x9 x0 x7 u3 u2 m6 un ez ezr q4 q9 q1 q5 q2
       ·exact FQ.g16 _k86 4 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k86 12 x4 x5 x9 x0 x2 x7 u3 u2 u1 ut ez erz q4 q0 q1 o1
       ·exact FQ.g16 _k86 13 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k86 0 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k86 1 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k77 1 q0 q2)
       ·exact False.elim (FQ.f3 _k79 0 q7 q2)
       ·exact FQ.g16 _k86 14 x4 x5 x9 x3 x7 u3 u2 m6 un ez ezr q4 q9 q1 y9 q2
       ·exact FQ.g16 _k85 13 x4 x5 x9 x0 x2 x7 u3 u2 u1 ut ez erz q4 q0 q1 q2
       ·exact FQ.g16 _k86 15 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 o1
       ·exact FQ.g16 _k86 13 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k86 0 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k86 1 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
      ·exact FQ.g16 _k87 0 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q5
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k77 1 q0 q2)
       ·exact False.elim (FQ.f3 _k79 0 q7 q2)
       ·exact FQ.g16 _k87 1 x4 x5 x9 x3 x7 u3 u2 m6 un ez ezr q4 q9 q1 q5 q2
       ·exact FQ.g16 _k86 4 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k86 15 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 o1
       ·exact FQ.g16 _k86 13 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k86 0 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k86 1 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k77 1 q0 q2)
       ·exact False.elim (FQ.f3 _k79 0 q7 q2)
       ·exact FQ.g16 _k87 2 x4 x5 x9 x3 x7 u3 u2 m6 un ez ezr q4 q9 q1 q5 q2
       ·exact FQ.g16 _k86 4 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k86 15 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 o1
       ·exact FQ.g16 _k86 13 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k86 0 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k86 1 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
     ·exact FQ.g16 _k87 3 x4 x5 x9 x2 x3 u3 u1 m6 un ez ezr q4 q3 q9 q1 y5
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,y5⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k77 1 q0 q5)
      ·exact False.elim (FQ.f3 _k79 0 q7 q5)
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k77 1 q0 q2)
       ·exact False.elim (FQ.f3 _k79 0 q7 q2)
       ·exact FQ.g16 _k87 4 x4 x5 x9 x0 x7 u3 u2 m6 un ez ezr q4 q9 q1 q5 q2
       ·exact FQ.g16 _k86 4 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k87 5 x4 x5 x9 x0 x7 u3 u2 u1 m6 un ez ezr erz q4 q1 q2
       ·exact FQ.g16 _k87 6 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k86 0 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k86 1 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k77 1 q0 q2)
       ·exact False.elim (FQ.f3 _k79 0 q7 q2)
       ·exact FQ.g16 _k87 7 x4 x5 x9 x3 x7 u3 u2 m6 un ez ezr q4 q9 q1 y9 q2
       ·exact FQ.g16 _k87 8 x4 x5 x9 x0 x7 u3 u2 u1 ut ez erz hz.hw q4 q0 q1 q2
       ·exact FQ.g16 _k86 15 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 o1
       ·exact FQ.g16 _k87 6 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k86 0 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k86 1 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
      ·exact FQ.g16 _k87 9 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q5
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k77 1 q0 q2)
       ·exact False.elim (FQ.f3 _k79 0 q7 q2)
       ·exact FQ.g16 _k87 10 x4 x5 x9 x3 x7 u3 u2 m6 un ez ezr q4 q9 q1 q5 q2
       ·exact FQ.g16 _k86 4 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k86 15 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 o1
       ·exact FQ.g16 _k87 6 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k86 0 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k86 1 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,o1⟩|q2|q2|q2
       ·exact False.elim (FQ.f1 _k77 1 q0 q2)
       ·exact False.elim (FQ.f3 _k79 0 q7 q2)
       ·exact FQ.g16 _k87 11 x4 x5 x9 x3 x7 u3 u2 m6 un ez ezr q4 q9 q1 q5 q2
       ·exact FQ.g16 _k86 4 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k86 15 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 o1
       ·exact FQ.g16 _k87 6 x4 x5 x9 x0 x2 x3 x7 u3 u2 ut erz q4 q0 q9 q1 q2
       ·exact FQ.g16 _k86 0 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
       ·exact FQ.g16 _k86 1 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q1 q2
     ·exact FQ.g16 _k87 12 x4 x5 x9 x2 x3 u3 u1 m6 un ez ezr q4 q3 q9 q1 y5
  ·have fee73:=pickZero73_2 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f8 _k82 1 x0 x2 x3 h.b0 u5 az hz.hw q4 q3)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k77 0 q3 q0)
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k87 13 x4 x5 x9 x0 x7 u3 u2 m8 av ez ezr erz hz.hw q4 q7 q1
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k77 0 q0 q6)
     ·rcases fee73 with ⟨q5,y9⟩
      ·exact FQ.g16 _k87 14 x4 x5 x9 x3 x7 u3 u2 ez ezr erz az hz.hw q4 q3 q1 y9
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k87 15 x4 x5 x9 x2 x3 u3 u2 u1 m6 un ez ezr q4 q3 q7 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k88 0 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k88 1 x4 x5 x9 x2 x3 u3 u2 u1 m6 un ez ezr erz q4 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k88 2 x4 x5 x9 x2 x3 x7 u3 u2 ut ez erz q4 q0 y4 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k88 3 x4 x5 x9 x2 x3 u3 u2 u1 m6 un ez ezr q4 q3 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k88 4 x4 x5 x9 x2 x3 u3 u2 u1 m6 un ez ezr q4 q3 q9 q1
  ·have fee73:=pickZero73_3 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f8 _k82 2 x0 x2 x3 h.b0 u5 az hz.hw q4 q3)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k77 0 q3 q0)
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k88 5 x4 x5 x9 x0 x7 u3 u2 m8 ez ezr erz az hz.hw q4 q7 q1
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩|⟨q0,q7,y4,q9⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k77 0 q0 q6)
     ·rcases fee73 with ⟨q5,y9⟩
      ·exact FQ.g16 _k88 6 x4 x5 x9 x3 x7 u3 u2 ez ezr erz az hz.hw q4 q3 q1 y9
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k88 7 x4 x5 x9 x2 x3 u3 u2 u1 m6 un ez ezr q4 q3 q7 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k88 8 x4 x5 x9 x0 x2 x3 x7 u3 u2 u1 ut erz q4 q0 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k88 9 x4 x5 x9 x2 x3 u3 u2 u1 m6 un ez ezr erz q4 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k88 10 x4 x5 x9 x0 x2 x3 u3 u2 re ut erz q4 q0 y4 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k88 11 x4 x5 x9 x2 x3 u3 u2 u1 m6 un ez ezr q4 q3 q9 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k88 12 x4 x5 x9 x2 x3 u3 u2 u1 m6 un ez ezr q4 q3 q9 q1
  ·have fee73:=pickZero73_4 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q3,y1,y6⟩|⟨q3,y1,y6⟩|⟨q3,y1⟩
   ·exact FQ.g15 _k84 8 x4 x5 x6 u3 u2 m9 ut uv uk ez kz kwz q4 y1 y6
   ·exact FQ.g15 _k84 9 x4 x5 x9 x6 u3 m9 ut uv uk ez kz kwz q4 y1 y6
   ·exact FQ.g15 _k84 10 x4 x5 x9 h.b0 u3 u2 m9 ut uv uk ez kz kwz q3 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m8:=h.pay.floor;have m9:=h.pay.pos;have x0:=h.q.he.1;have x5:=h.q.hL;have x6:=h.q.hi;have x9:=h.q.hX;have u2:=h.cz;have u3:=h.bi;have u5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,y0⟩|⟨q4,y0⟩|⟨q4,y0,o7⟩|⟨q4,y0,o7⟩|⟨q4,y0⟩
  ·have fee73:=LocalBands73.low mix q4
   rcases hf with q3|q3
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g16 _k88 13 x5 x9 x6 h.q.hv.2 h.q.hK u3 u5 u2 m9 m6 uv cm hg ie q3 q7
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g17 _k90 0 x5 x9 x0 h.q.hv.1 u3 u5 u2 m9 m6 un av cm hg ie q4 q3 q7
  ·have fee73:=LocalBands73.one mix q4 (by decide)
   rcases hf with q3|q3
   ·rcases h.far1 hg more q4 with q0|q0
    ·rcases fee73 with ⟨q6,q1,y5⟩
     ·exact FQ.g16 _k88 14 x5 x6 u3 u5 u2 m9 um ut uv cm hg ie q4 q3 q0 y5
    ·rcases h.bucket hg with q6|⟨q6,q1⟩|⟨q6,q1⟩|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k77 2 q0 q6)
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g16 _k88 15 x5 x9 x6 u3 u5 u2 m9 um ut uv ie q4 q3 q0 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g16 _k89 0 x5 x9 x6 u3 u5 u2 m9 um ut uv ie q4 q3 q6 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g16 _k89 1 x5 x9 x6 u3 u5 u2 m9 um ut uv ie q4 q3 q6 q1 o0
   ·rcases h.far1 hg more q4 with q0|q0
    ·rcases fee73 with ⟨q6,q1,y5⟩
     ·exact FQ.g17 _k90 1 x5 x0 x6 h.q.ha u3 u5 u2 m9 m6 av cm hg ie q4 q3 q0 y5
    ·rcases h.bucket hg with q6|⟨q6,q1⟩|⟨q6,q1⟩|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k77 2 q0 q6)
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g17 _k90 2 x5 x9 x0 x6 h.q.ha u3 u5 u2 m9 m6 av ie q4 q3 q0 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g17 _k90 3 x5 x9 x0 x6 h.q.ha u3 u5 u2 m9 m6 av ie q4 q3 q6 q1 o0
     ·rcases fee73 with ⟨q5,y9,o0⟩
      ·exact FQ.g17 _k90 4 x5 x9 x0 x6 h.q.ha u3 u5 u2 m9 m6 av ie q4 q3 q6 q1 o0
  ·have fee73:=LocalBands73.middle mix q4 (by decide) hp
   rcases id hp with q3|⟨q3,y1⟩|q3
   ·exact False.elim (FQ.f3 _k79 1 q4 q3)
   ·rcases fee73 with ⟨q0,q7,y4⟩|⟨q0,q7⟩
    ·exact FQ.g16 _k89 2 x9 x6 u3 u5 u2 m9 um ut cm hg ie gr her q3 y1 y4
    ·exact False.elim (FQ.f3 _k79 2 q3 q0)
   ·rcases fee73 with ⟨q0,q7,y4⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k79 3 q3 q0)
    ·exact FQ.g17 _k90 5 x5 x9 x6 u3 u2 m8 um ut uv av cm hg ie her hw q3 q7
  ·have fee73:=LocalBands73.high mix q4 (by decide) (by decide)
   rcases fee73 with ⟨q3,y1⟩
   ·exact FQ.g17 _k90 6 x5 x9 x6 u3 u2 m8 um ut uv av cm hg ie her hw q4 y1
  ·have fee73:=LocalBands73.high mix q4 (by decide) (by decide)
   rcases fee73 with ⟨q3,y1⟩
   ·exact FQ.g17 _k90 7 x5 x9 x6 u3 u2 m8 ut uv av cm hg ie gr her hw q4 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m9:=h.pay.pos;have x0:=h.q.he.1;have x2:=h.q.hv.1;have x4:=h.q.hc;have x8:=h.q.ha;have u2:=h.cz;have u3:=h.bi;have u5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q8|q8
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) q8 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1⟩:=mixCell
     exact FQ.g18 _k93 0 x4 x0 x2 x8 u3 u5 u2 m9 m6 av hg ie hs hL hX q3 q6 q1
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q3
      obtain ⟨q5,y9⟩:=mixCell
      exact FQ.g17 _k90 8 x4 u3 u5 u2 m9 um ut uv hg ie hk hs hL hX q3 q5 y9
     ·have q6:=q3
      obtain ⟨q5,y9⟩:=mixCell
      exact False.elim (FQ.f2 _k78 0 hg q7 q5)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1,y5,o8⟩:=mixCell
     exact FQ.g18 _k93 1 x4 x0 x2 x8 u3 u5 u2 m9 m6 av hg ie hs wax1 wax2 q3 q6 o8
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact FQ.g17 _k90 9 x4 u3 u5 u2 m9 um ut uv hg ie hk hs wax1 wax2 q3 q5 o5
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact False.elim (FQ.f2 _k78 1 hg q7 q5)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1,y5,o8⟩:=mixCell
     exact FQ.g18 _k93 2 x4 x0 x2 x8 u3 u5 u2 m9 m6 av hg ie hs wax1 wax2 q3 q6 o8
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact FQ.g17 _k90 10 x4 u3 u5 u2 m9 um ut uv ie hk hs q8 wax1 wax2 q3 q0 o5
     ·have q6:=q3
      obtain ⟨q5,y9,o0,o5⟩:=mixCell
      exact False.elim (FQ.f2 _k78 2 hg q7 q5)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q6,q1,y5⟩:=mixCell
     exact FQ.g18 _k93 3 x4 x0 h.q.hi x8 u3 u5 u2 m9 m6 av ue ie hs lmu xmu q8 q3 y5
    ·have q0:=q3
     obtain ⟨q6,q1,y5⟩:=mixCell
     exact FQ.g16 _k89 3 x4 x0 h.q.hi u3 u5 u2 m9 m6 un ue ie hs q8 wax0 wax1 y5
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·exact FQ.g18 _k93 4 x0 x2 x8 u3 u5 u2 m9 m6 av cm ie hs hL hX lmu2 q8 y2 q3
   ·exact FQ.g17 _k90 11 h.q.hi u3 u5 u2 m9 ut uv ur cm ie hk rv lmu2 xmu2 q8 y2 q3
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m8:=h.pay.floor;have m9:=h.pay.pos;have x0:=h.q.he.1;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x3:=h.q.hv.2;have x4:=h.q.hc;have x5:=h.q.hL;have x6:=h.q.hi;have x8:=h.q.ha;have x9:=h.q.hX;have u2:=h.cz;have u3:=h.bi;have u4:=h.b0;have u5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,o3⟩|⟨q8,o3⟩|⟨q8,o3⟩
  ·have both73:=mainBands73 (by decide) (one q8) (mainY q8) (mainY q8)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k82 3 x2 x3 x8 u4 u5 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k82 4 x2 x3 x8 u4 u5 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q3,y1,y6⟩
    ·exact FQ.g17 _k90 12 x4 x9 x2 x8 u5 u2 m9 m6 av hg ie la hw high.eq wax0 wax1 y6
   ·rcases fee73 with ⟨q3,y1⟩
    ·rcases splitGap53 h.q.hp (by decide) (230) with q0|q0
     ·rcases step53 k (281) with q6|q6
      ·rcases step53 r (460) with q5|q5
       ·exact False.elim (FQ.f8 _k82 5 x2 x3 x8 u4 u5 hg high.eq wax0 q5)
       ·rcases h.uCases with q2|⟨q2,o1,t6,w0,w7⟩
        ·exact FQ.g16 _k89 4 x4 x5 x9 x3 u3 u5 u2 m9 m6 q8 wax0 y1 q0 q6 q5 q2
        ·exact False.elim (FQ.f9 _k83 0 x1 x2 x3 u4 u5 hg high.eq wax0 q0 t6)
      ·exact FQ.g17 _k90 13 x4 x5 x9 x1 u3 u2 m9 m6 un av hg la high.eq wax0 y1 q0 q6
     ·rcases h.uCases with q6|⟨q6,q1,y5,o8,t5⟩
      ·exact FQ.g16 _k89 5 x4 x5 x9 x0 x6 u3 u5 u2 m9 m6 ie q8 wax0 y1 q0 q6
      ·rcases step53 r (462) with q5|q5
       ·exact False.elim (FQ.f9 _k83 1 x2 u4 u5 hg ie high.eq wax0 q0 y5 q5)
       ·exact FQ.g16 _k89 6 x4 x5 x9 x0 u3 u5 u2 m9 uv ie q8 wax0 y1 q6 q1 q5
   ·rcases fee73 with ⟨q3,y1,y6,y8⟩
    ·exact FQ.g17 _k90 14 x4 x0 x6 x8 u3 u5 u2 m9 m6 av hg ie high.eq wax0 wax1 wax2 y8
   ·rcases fee73 with ⟨q3,y1,y6⟩
    ·rcases step53 r (358) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (178) with q6|q6
      ·exact False.elim (FQ.f9 _k83 2 x1 x2 x3 x8 u4 u5 hg high.eq wax0 q6)
      ·exact False.elim (FQ.f9 _k83 3 x2 x8 u4 u5 hg ie high.eq wax0 q0 q6)
     ·rcases h.vCases with q6|⟨q6,q1,y5,o8,t5,t8⟩
      ·rcases h.uCases with q5|⟨q5,y9,o0,o5,t4⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with q2|q2
        ·rcases h.highCash64 high with ⟨y3,t1⟩|y3|⟨y3,t1,w1,m0⟩|⟨y3,t1,w1,m0⟩
         ·rcases splitGap53 h.modT (by decide) (0) with o2|o2
          ·exact False.elim (FQ.f2 _k78 3 q5 y3 o2)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o4|o4
           ·exact FQ.g18 _k93 5 x4 x5 x6 u3 u2 m9 ay high.eq q8 wax0 wax1 y6 q0 q6 q5 q2 o2 o4
           ·exact FQ.g18 _k93 6 x4 x5 x1 x2 x3 u5 u2 m9 ya hg high.eq wax0 wax1 y6 q5 q2 o2 o4
         ·exact FQ.g17 _k90 15 x4 x5 x6 u3 u2 m9 m6 high.eq q8 wax0 wax1 y6 q0 q6 q5 q2 y3
         ·exact FQ.g17 _k91 0 x4 x5 x1 x2 x3 u5 u2 m9 m6 hg high.eq wax0 wax1 y6 q5 q2 t1
         ·exact False.elim (FQ.f9 _k83 4 x1 x2 u4 u5 hg high.eq wax0 q2 w1)
        ·rcases step53 w (666) with y3|y3
         ·exact FQ.g16 _k89 7 x4 x5 x0 x6 u3 u2 m9 m6 q8 wax0 wax1 y6 q6 q5 q2 y3
         ·exact FQ.g16 _k89 8 x4 x5 x0 x2 u3 u5 u2 m9 m6 ie q8 wax0 wax1 y6 q5 y3
       ·rcases step53 k (333) with q2|q2
        ·rcases step53 e (0) with y3|y3
         ·exact False.elim (FQ.f9 _k83 5 x2 u4 u5 hg ie high.eq wax0 o0 q2 y3)
         ·rcases h.cash67 with o2|⟨o2,w4⟩
          ·exact False.elim (FQ.f1 _k77 0 y9 o2)
          ·rcases step53 T (2) with o4|o4
           ·rcases splitGap53 h.q.hp (by decide) (179) with t0|t0
            ·exact False.elim (FQ.f9 _k83 6 x1 x2 x3 u4 u5 hg high.eq wax0 o0 t0)
            ·exact FQ.g17 _k91 1 x4 x5 x2 u3 u5 u2 um high.eq q8 wax0 wax1 y6 q2 y3 w4 o4 t0
           ·rcases splitGap53 h.q.hp (by decide) (179) with t0|t0
            ·exact False.elim (FQ.f9 _k83 6 x1 x2 x3 u4 u5 hg high.eq wax0 o0 t0)
            ·exact FQ.g17 _k91 2 x4 x5 x3 u3 u5 u2 m9 um high.eq q8 wax0 wax1 y6 q6 y3 w4 t0
        ·rcases h.fix with y3|⟨y3,t1,w1⟩
         ·exact False.elim (FQ.f1 _k77 0 y9 y3)
         ·rcases h.cash67 with o2|⟨o2,w4⟩
          ·exact False.elim (FQ.f1 _k77 0 y9 o2)
          ·rcases step53 r (360) with o4|o4
           ·exact False.elim (FQ.f5 _k80 0 hg high.eq wax0 o0 q2 o4)
           ·exact FQ.g17 _k91 3 x4 x5 x0 x6 u3 u2 m9 um high.eq q8 wax0 wax1 y6 q6 q2 w4 o4
      ·rcases splitGap53 h.q.hp (by decide) (179) with q5|q5
       ·exact False.elim (FQ.f6 _k81 0 x1 hg high.eq wax0 q1 o8 q5)
       ·exact FQ.g17 _k91 4 x4 x5 x6 u3 u2 m6 m8 ie high.eq q8 wax0 wax1 y6 q6 q1 t8 q5
   ·rcases h.mains60 high with ⟨q3,y1⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩|⟨q3,y1,y6,y8,o6⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exact False.elim (FQ.f1 _k77 0 q3 q0)
     ·rcases fee73 with ⟨q6,q1,y5,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with q5|q5
       ·rcases splitGap53 h.modT (by decide) (174) with q2|q2
        ·exact FQ.g17 _k91 5 x4 x9 x8 u3 u2 av ie lm high.eq high.w2 q8 wax0 wax1 q7 y5 q5 q2
        ·exact FQ.g17 _k91 6 x4 x9 x2 x3 u3 u2 m8 un av hg high.eq high.w2 wax0 wax1 y5 q5 q2
       ·rcases h.vCases with q2|⟨q2,o1,t6,w0,w7,m3⟩
        ·rcases h.uCases with y3|⟨y3,t1,w1,m0,m4⟩
         ·exact FQ.g17 _k91 7 x4 x9 x0 u3 u2 m8 ie lm high.eq q8 wax0 wax1 q7 y5 q5 q2 y3
         ·exact FQ.g17 _k91 8 x4 x9 x0 u3 u2 m8 um ie lm high.eq q8 wax0 wax1 q7 y5 q2 w1
        ·exact False.elim (FQ.f1 _k77 0 q3 w7)
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·rcases step53 p (1653) with q6|q6
      ·exact FQ.g17 _k91 9 x4 x9 x2 x3 u3 u2 ut ie high.eq q8 wax0 wax1 q3 y6 y8 y4 q6
      ·rcases step53 e (0) with q5|q5
       ·exact FQ.g17 _k91 10 x4 x9 x6 x8 u3 u2 ut ie high.eq q8 wax0 wax1 q3 y1 y8 y4 q5
       ·exact FQ.g17 _k91 11 x4 x9 x3 x8 u3 u2 ut lm high.eq high.w2 q8 wax0 wax1 q3 y4 q6 q5
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·rcases h.vCases with q6|⟨q6,q1,y5,o8,t5,t8⟩
      ·exact FQ.g17 _k91 12 x4 x9 x1 x8 u3 u2 ut lm high.eq q8 wax0 wax1 q3 y1 y8 y4 q6
      ·exact False.elim (FQ.f6 _k81 1 x1 x6 high.w2 y6 q6 q1)
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·exact FQ.g17 _k91 13 x4 x9 x0 x2 u3 u2 ut ie lm high.eq q8 wax0 wax1 q3 y1 y8 y4
    ·rcases fee73 with ⟨q0,q7,y4,_⟩
     ·exact FQ.g17 _k91 13 x4 x9 x0 x2 u3 u2 ut ie lm high.eq q8 wax0 wax1 q3 y1 y8 y4
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,y1⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩|⟨q3,y1,y6,y8,o6⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k77 0 q3 q0)
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g17 _k91 14 x4 x5 x9 x0 x8 u3 u2 m8 av ie lm high.eq high.w2 q8 wax0 q7 q1
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k91 15 x4 x5 x9 x2 x3 u3 u2 ut ie high.eq high.w2 q8 wax0 q3 y6 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k92 0 x4 x5 x9 x1 u3 u2 ut ie lm high.eq high.w2 high.w5 q8 wax0 q3 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k92 1 x4 x5 x9 x0 x2 u3 u2 ut ie lm high.eq q8 wax0 q3 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k92 1 x4 x5 x9 x0 x2 u3 u2 ut ie lm high.eq q8 wax0 q3 y1 y8 q7
    ·rcases h.mains60 high with ⟨q3,y1⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8⟩|⟨q3,y1,y6,y8,o6⟩|⟨q3,y1,y6,y8,o6⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k77 0 q3 q0)
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g17 _k92 2 x4 x5 x9 x0 x8 u3 u2 m8 av ie lm high.eq high.w2 q8 ge8 q7 q1
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k92 3 x4 x5 x9 x2 x3 u3 u2 ut ie high.eq high.w2 q8 ge8 q3 y6 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k92 4 x4 x5 x9 x1 u3 u2 ut ie lm high.eq high.w2 high.w5 q8 ge8 q3 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k92 5 x4 x5 x9 x0 x2 u3 u2 ut ie lm high.eq q8 ge8 q3 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k92 5 x4 x5 x9 x0 x2 u3 u2 ut ie lm high.eq q8 ge8 q3 y1 y8 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k92 6 x5 x9 x0 x2 x8 u3 u5 u2 m9 m6 av ie high.eq high.w2 q8 o3 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k92 7 x5 x9 x0 x2 x8 u3 u5 u2 m9 m6 av ie high.eq high.w2 q8 o3 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k92 8 x5 x9 x0 x2 x8 u3 u5 u2 m9 m6 av ie high.eq high.w2 q8 o3 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x257tr12

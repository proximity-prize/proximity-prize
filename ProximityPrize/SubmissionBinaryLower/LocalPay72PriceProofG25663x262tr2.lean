import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofG25663x262tr2
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F661_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def jp:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)
def jq:=m 4 (a (s v3 v4) v7)
def jr:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def js:=s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 15 v6)) (m 42 v0)
def jt:=a (a (a (a (a (a (a (m 23185061633 (s v0 v1)) (m 40000003000 v1)) (m (-39999997000) v2)) (m 4274678692 v3)) (m 15725321708 (s v4 v5))) (m (-20000000000) v6)) (m (-3388694928) (s v7 v5))) (m 411555816 v8)
def ju:=m 2 (k 512)
def jv:=a (a jp (k 21)) (m 15 v14)
def jw:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def jx:=a (a jp (k 31)) (m 15 v14)
def jy:=s (a (m 3 v6) v2) (m 2 v0)
def jz:=s (m 8 v3) (m 4 v7)
def jA:=m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def jB:=m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def jC:=m 11 (k 512)
def jD:=m 4 (a (s v4 v7) v5)
def jE:=m 3 (k 512)
def jF:=m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)
def jG:=m 4 (a (s v0 v1) v2)
def jH:=m (-2) (k 512)
def jI:=s v10 (m 2 v5)
def jJ:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def jK:=m 5 (k 512)
def jL:=m (-6) (k 512)
def jM:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def jN:=m 5 (a (a (s (m 8 v8) (m 4 v4)) v6) v3)
def jO:=m 2 (a (k 340) z1)
def jP:=a z0 z1
def jQ:=m 2 v11
def jR:=s v4 v6
def g7:=L (k 2) v0
def dy:=L v0 z0
def hL:=L ju v0
def ik:=E v0 (k 512)
def fE:=L (k 512) v0
def fF:=L (m 4 v0) v1
def j3:=L v1 (k 512)
def jb:=L v1 ju
def jh:=L v1 jE
def ce:=L v0 z1
def gN:=L (k 2) v1
def gY:=L (s v1 v0) (m 2 z0)
def h7:=L (a (s v0 (m 2 v1)) z1) v2
def hh:=L v2 (s v0 (m 2 v1))
def hq:=L ju jG
def hA:=L jG (k 512)
def gc:=E jG ju
def gf:=L jE jG
def hE:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def gi:=L v1 z0
def gj:=L jP v2
def d:=L z0 v0
def hN:=E v1 (s (a (m 2 v2) v0) v3)
def el:=E v2 ju
def hP:=L z0 (s (a (s (m 2 v3) v1) v4) v0)
def hU:=L jO (s v3 v4)
def hY:=L v3 (k 682)
def i3:=E v0 (s (a (m 2 v1) v2) v3)
def fD:=E v1 ju
def ib:=L jC (m 4 (a (s v4 v3) v0))
def t:=L v2 z0
def io:=L v4 (k 725)
def iw:=L (a (k 682) z1) v3
def iF:=L (a v0 v1) v2
def iN:=E v3 (s v4 v5)
def iO:=E v1 z1
def iP:=L (k 4) (s (m 2 v3) v5)
def iQ:=L (m 2 jP) (s v4 v2)
def iR:=L v3 (k 2)
def gy:=L (k 512) v1
def gz:=E v2 (s (a (m 2 v1) v3) v4)
def iS:=E (m 4 (a (s v5 v4) v2)) jE
def iT:=L (s v4 v0) (m 2 (k 230))
def gA:=E v3 z1
def gB:=L (k 4) (s (m 2 v5) v2)
def iU:=E (m 4 (a (s v5 v4) v2)) jK
def iV:=L (s v4 v0) (m 2 (k 179))
def b:=L z0 v1
def iW:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def iX:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def iY:=E v4 z1
def gC:=E v5 z1
def cT:=L (a v2 v1) z1
def cE:=L z0 v3
def iZ:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def fG:=E v5 ju
def j0:=L (s v4 v0) (m 2 (k 340))
def j1:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v2)) v0)
def fH:=E v4 ju
def j2:=L (k 3) v5
def j4:=L (s v3 v0) (m 2 (k 341))
def j5:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def j6:=E v5 (s (a (m 2 v2) v3) v1)
def j7:=L jC (m 4 (a (s v6 v1) v5))
def gD:=L v6 (k 725)
def fI:=L v4 z0
def j8:=L (a v1 v2) z1
def j9:=E v3 (s (a (m 2 v4) v5) v6)
def ja:=L v3 (s (a (m 2 v6) v1) (m 4 v2))
def b9:=E v2 z1
def jc:=L (s v6 v0) (m 2 (k 341))
def gE:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def gF:=E v5 (s (a (m 2 v1) v2) v0)
def gG:=L (k 2) (s (a (m 3 v4) v6) (m 2 v3))
def df:=L v6 z0
def fJ:=L v3 z0
def jd:=L (a (k 1365) z1) v5
def je:=L v2 z1
def jf:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v0 v3)) v4)
def jg:=E v5 (s (a (m 2 v2) v0) v1)
def ji:=L v5 (s (a (m 2 v1) v3) (m 4 v6))
def jj:=L v1 (k 682)
def ew:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fK:=L (s (m 2 v5) (m 2 v2)) v6
def fL:=L v5 (a v7 v2)
def jk:=E jD (k 512)
def fM:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def jl:=E jD ju
def jm:=L jE jD
def fN:=L (a v1 v0) z1
def bH:=L z0 v2
def gH:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def ey:=L (k 512) v6
def gI:=L (a v7 z1) v5
def gJ:=E v5 (s (a (m 2 v6) v2) v7)
def jn:=E jD (m 0 (k 512))
def jo:=E jD (m 1 (k 512))
def gK:=L (a (a (s (s (s (m 8 v2) (m 4 v3)) (k 34)) (m 31 v4)) v1) v0) v5
def gL:=E v3 (s (a (m 2 v6) v1) v7)
def gM:=L (m 5 v3) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v0)) (m 5 v4)) (k 2))
def gO:=E v6 (k 512)
def gP:=E (m 4 (a (s v2 v7) v3)) (m 6 (k 512))
def gQ:=L v5 (k 621)
def gR:=E v6 ju
def gS:=L jC (m 4 (a (s v2 v7) v3))
def gT:=L v5 (k 283)
def gU:=L (a v1 v0) v2
def gV:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def gW:=E v6 (s (a (m 2 v4) v5) v3)
def gX:=L jC (m 4 (a (s v7 v3) v6))
def gZ:=L v7 (k 724)
def h0:=L jC (m 4 (a (s v6 v0) v5))
def h1:=L (k 2) (s (a (m 3 v4) v7) (m 2 v3))
def cP:=L v7 z0
def b0:=L z0 v4
def h2:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def h3:=L (k 512) v7
def h4:=E v6 (s (a (m 2 v7) v3) v8)
def h5:=E (m 4 (a (s v5 v8) v6)) jK
def h6:=L (s v8 v0) (m 2 (k 178))
def h8:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def h9:=L (a v3 v0) v7
def ha:=E v5 (s (a (m 2 v6) v1) v8)
def g8:=E (m 4 (a (s v4 v8) v5)) jK
def hb:=L v8 (k 358)
def hc:=L (m 2 (a (k 178) z1)) (s v8 v7)
def hd:=E v5 (s (a (m 2 v6) v7) v8)
def he:=L (s v8 v0) (m 2 (k 179))
def hf:=L (k 3) v7
def hg:=E v1 (s (a (m 2 v2) v3) v4)
def hi:=L jC (m 4 (a (s v5 v4) v1))
def hj:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v5) (m 4 v1)) v3) v0)) (m 15 v0)) (m 42 v6)) (k 31)) (m 15 v3)) (m 20 (s (a (m 3 v0) v7) (m 2 v6)))) (m 2 v8)
def hk:=L (a (k 725) z1) v5
def hl:=L v8 (k 832)
def hm:=L v1 (k 1365)
def hn:=L (a v2 v0) v3
def g9:=E v4 (s (a (m 2 v5) v6) v7)
def ga:=L jC (m 4 (a (s v8 v7) v4))
def ho:=L (s (a (a (s jN (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def hp:=L jO (s v7 v3)
def hr:=L v9 (k 355)
def hs:=L v10 (k 271)
def l:=L v6 z1
def ht:=L (a v1 v2) v3
def hu:=L (m 5 v4) (a (a (s (a (m 4 v5) (m 4 v7)) (m 2 v3)) (m 5 v1)) (k 2))
def hv:=L v9 z0
def hw:=L (k 2) (s (a (m 3 v3) v2) (m 2 v1))
def hx:=L (a (k 725) z1) v8
def hy:=L v10 (k 832)
def hz:=L (a (s jN (m 18 v9)) (m 10 v0)) v10
def e:=T (a (a (a (a (a jt (m 473576905 v9)) (m 704953242 v10)) (m 40000000010 v11)) (m 855262846 v12)) (m 847172738 v13)) z0
def c:=L z0 v8
def gb:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def o:=L z0 v11
def U:=L z0 v9
def w:=L z0 v10
def bE:=L z0 v5
def bC:=L (a v6 v5) (a v4 v0)
def bt:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def x:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def gd:=E (a (s v3 v4) v7) z0
def g:=L z0 v12
def bA:=L z0 v13
def bd:=L (k 512) v11
def bI:=L (m 0 (k 512)) v13
def f:=L (n (k 512)) v12
def j:=L (m 2 v5) v10
def bu:=L (a v2 v5) z1
def dz:=L v5 (a v3 v0)
def bi:=L (a (a v6 v0) v2) z1
def fv:=L (m 2 v2) (a v3 v0)
def fw:=L z0 (a (a v3 v7) v0)
def gg:=L jq (n (k 512))
def hB:=L jH v13
def hC:=L jq jH
def hD:=L (a jL (m 1 jq)) v13
def b7:=L z0 v6
def eb:=L (s (m 2 v7) (m 2 v0)) v14
def cj:=L v7 (a v4 v0)
def q:=E jq (k 512)
def bX:=L (s (a (a (s (m 5 (a (a jz v14) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def z:=L (m (-3) (k 512)) v13
def hF:=L v10 (k 1025)
def d8:=L (a (a (s (s jz (k 34)) (m 31 v0)) v14) v6) v9
def hG:=L (a (k 1025) z1) v10
def hH:=L jI (m 4 (k 256))
def gh:=L z0 v14
def hI:=L v3 (k 127)
def bY:=L (a v2 (m 3 v5)) v14
def hJ:=L (m 4 (a (k 256) z1)) jI
def hK:=L (a (k 127) z1) v3
def ec:=L (m 2 v5) (a v4 v0)
def y:=L (a v0 v2) z1
def bS:=L v6 v4
def bj:=L (s (a (s (m 5 (a (a jz v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bb:=L v14 (a (a (m 2 v4) v0) z1)
def r:=L v10 z0
def cC:=L v3 (s v14 (m 2 v7))
def bk:=E v14 z1
def b1:=L v5 z0
def bl:=E v6 z0
def bm:=L (k 2) v4
def dA:=L (s jr (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def dB:=L v14 z1
def ed:=L z0 (a jv jM)
def ee:=L z0 (a jv jJ)
def cQ:=L (a v4 (m 2 v7)) (m 2 v14)
def ef:=L z0 (a jv jF)
def gk:=L z0 (a (m 6 jv) jA)
def gl:=L z0 (a (m 12 jv) jB)
def eg:=L z0 (a jx jM)
def ck:=L (s jr (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def dC:=L z0 (a jx jJ)
def hM:=L z0 (a jv (m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v7))))
def d9:=L z0 (a jx jF)
def eh:=L z0 (a (m 6 jx) jA)
def ei:=L z0 (a (m 12 jx) jB)
def ej:=L v14 (m 2 v4)
def ek:=L (s jr (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def bN:=L (s jr (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def bO:=L (s jr (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bJ:=E jq ju
def bn:=L jL v13
def bP:=L jE jq
def h:=T (a (a (a (a (a (a (a jt (m 120 v6)) (m 473576905 v9)) (m 704953242 v10)) (m (-8504087613) v11)) (m 40000000010 v12)) (m 855262846 v13)) (m 847172738 v14)) z0
def A:=L (n (k 512)) v13
def hO:=L (n v0) v3
def b6:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def cl:=L (s v11 (k 512)) v8
def dD:=L (s jQ v0) v4
def gm:=L (a jL (m 1 jq)) v14
def bD:=L (a v0 v2) v6
def bw:=L jL v14
def em:=L ju v11
def bp:=E v8 v11
def dE:=E v11 jE
def dF:=L jQ (m 3 v8)
def fx:=L (m 4 (k 512)) v11
def fy:=L (m 4 (k 512)) v8
def en:=L v11 v4
def eo:=L (a (k 512) v6) v4
def ep:=E v3 (s v4 v7)
def b8:=E v11 (k 512)
def dG:=L (m 4 (k 512)) v13
def da:=L (m 6 (k 512)) v14
def bZ:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def hQ:=L jP v7
def hR:=L z1 v5
def hS:=L (k 2) v10
def hT:=L (m 2 jP) jR
def hV:=L (a (k 2) z1) v3
def fz:=L v5 z1
def fA:=E jq jE
def dH:=L (m (-4) (k 512)) v14
def gn:=L (m 2 (a (k 230) z1)) jR
def go:=E jq jK
def db:=L (m 0 (k 512)) v14
def hW:=L (a (k 358) z1) v4
def hX:=L (m 2 (a (k 179) z1)) jR
def bc:=L (a v2 (m 3 v5)) v15
def hZ:=L jq z0
def dI:=L (a jQ v15) (a v7 v4)
def bQ:=L (a (a (s (s jz (k 34)) (m 31 v0)) v15) v6) v9
def fB:=L v7 v4
def i0:=L jK jq
def dJ:=L (m 7 (k 512)) jq
def dK:=L (s (m 4 v11) (m 2 (a v4 v0))) v15
def i1:=L v15 (k 512)
def er:=L ju v13
def i2:=L v15 ju
def gp:=L v15 (s (m 4 v11) (k 512))
def gq:=L (m 2 v2) v4
def i4:=L (s v15 (k 512)) v13
def i5:=L (a jH (m 2 v15)) v14
def cR:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def i6:=L (a v4 z1) v7
def B:=E v7 (s (a jQ v15) v4)
def i7:=L jR (m 2 (k 230))
def fC:=E v15 z1
def i8:=E jq (m 4 (k 512))
def be:=L jH v14
def cS:=L z0 v15
def bf:=G (m 2 (s (m 3 v4) jQ)) (a (m 3 (s v15 v0)) v6)
def ca:=E jq (m 6 (k 512))
def bK:=L (s (a (a (s (m 5 (a (a jz v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def cb:=L (m (-3) (k 512)) v14
def i9:=L jI (m 4 (k 174))
def dc:=L jP v0
def ia:=L (k 3) v15
def cc:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ic:=L (a (k 621) z1) v9
def ie:=L v3 (k 426)
def ig:=L (a (k 426) z1) v3
def ih:=L (m 4 (a (k 174) z1)) jI
def cD:=L jy jw
def cp:=L (s (s (s js (k 31)) (m 15 v15)) (m 20 jw)) (m 2 v9)
def ii:=L v9 (k 1653)
def es:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def ij:=L (a (k 1653) z1) v9
def et:=L (k 2) jy
def eu:=L (s (s (s js (k 31)) (m 15 v15)) (m 20 jy)) (m 2 v9)
def dL:=L jw z0
def dM:=L jy z1
def dN:=L (s (s (a (m 5 (a (a jz v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def ev:=L (m 8 (k 512)) jq
def bx:=E v11 ju
def il:=L jq (m 9 (k 512))
def im:=E jq (m 10 (k 512))
def cd:=L jC jq
def dd:=L jO jR
def gr:=L jI (m 4 (k 86))
def ip:=L v3 (k 725)
def de:=L (a (k 725) z1) v3
def iq:=L (a z1 z1) v15
def ir:=L v9 (k 283)
def it:=L v10 (k 355)
def gs:=L (a (k 724) z1) v3
def iu:=L (a (k 283) z1) v9
def iv:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def gu:=L (m 2 (a (k 341) z1)) jR
def ix:=L v9 (k 798)
def gv:=L jP v15
def iy:=L (a (k 798) z1) v9
def gw:=L (a (k 1365) z1) v7
def iz:=L (s (s (s js (k 21)) (m 15 v15)) (m 20 jw)) (m 2 v9)
def iA:=L (k 2) v15
def iB:=L (s (s (s js (k 21)) (m 15 v15)) (m 20 jy)) (m 2 v9)
def iC:=L (a (k 682) z1) v4
def iD:=L v7 (k 1365)
def iE:=L (a (k 832) z1) v9
def iG:=L jq (m 15 (k 512))
def iH:=E jq (m 16 (k 512))
def iI:=L (m 17 (k 512)) jq
def dO:=L (m 4 (s (s (a v15 jQ) v7) v4)) v16
def iJ:=L v16 (k 512)
def iK:=L v16 ju
def iL:=L v16 jE
def gx:=L (s v16 (k 512)) v13
def iM:=L (a jH (m 2 v16)) v14
def i:Int:=473576905
def D:Int:=1694345476
def I:Int:=1710525692
def J:Int:=33629882734
def M:Int:=80000000020
def N:Int:=2565788538
def V:Int:=120000000030
def W:Int:=2541518214
def b2:Int:=1420730715
def b3:Int:=823111632
def b4:Int:=1234667448
def b5:Int:=2114859726
def ba:Int:=12336626780
def bg:Int:=40000000010
def bh:Int:=847172738
def bo:Int:=855262846
def bq:=-6873108396
def br:Int:=37009880340
def bs:Int:=50444824101
def bv:Int:=411555816
def bz:Int:=10926720296
def bB:Int:=704953242
def bF:Int:=4735769050
def bG:Int:=7663373620
def bL:Int:=16814941367
def bM:Int:=8934650792
def bR:Int:=14467325596
def bT:Int:=100889648202
def bU:Int:=240000000060
def bV:Int:=5083036428
def bW:Int:=5131577076
def cf:Int:=19999999880
def cg:Int:=3054161134
def ch:Int:=43741361540
def ci:Int:=654393353
def cm:Int:=10263154152
def cn:Int:=24673253560
def co:Int:=594677189
def cq:=-823111632
def cr:Int:=10166072856
def cs:Int:=15521684213
def ct:Int:=201779296404
def cu:Int:=2469334896
def cv:Int:=352476621
def cw:Int:=480000000120
def cx:Int:=4938669792
def cy:Int:=52336616180
def cz:Int:=5730177360
def cA:Int:=59999999640
def cB:Int:=8934646992
def cF:Int:=1409906484
def cG:Int:=14207307150
def cH:Int:=16390080444
def cI:Int:=18504940170
def cJ:Int:=22336626980
def cK:Int:=44301081585
def cL:Int:=51404735160
def cM:Int:=58108197721
def cN:Int:=625677791
def cO:Int:=6873108396
def cU:=-1234667448
def cV:Int:=119999991000
def cW:Int:=12707591070
def cX:Int:=12828942690
def cY:Int:=18943076200
def cZ:Int:=2233662698
def d0:Int:=44673253960
def d1:Int:=54228426259
def d2:Int:=600000000150
def d3:Int:=6173337240
def d4:Int:=74019760680
def d5:Int:=79999994000
def d6:Int:=88602163170
def d7:Int:=90408224
def dg:=-20792961859
def dh:=-41238650376
def di:Int:=1285118379
def dj:Int:=160000000040
def dk:Int:=1646223264
def dl:Int:=195803040345
def dm:Int:=252224120505
def dn:Int:=25512262839
def dp:Int:=2570236758
def dq:Int:=28414614300
def dr:Int:=3388690952
def ds:Int:=3421051384
def dt:Int:=36034605946
def du:Int:=39999997000
def dv:Int:=56856842139
def dw:Int:=6412018038
def dx:Int:=67259765468
def dP:=-13746216792
def dQ:Int:=1065352114
def dR:Int:=1189354378
def dS:Int:=123366267800
def dT:Int:=131036536950
def dU:Int:=148039521360
def dV:Int:=168149413670
def dW:Int:=21148487350
def dX:Int:=22347616171
def dY:Int:=22802573190
def dZ:Int:=239999982000
def e0:Int:=24798285340
def e1:Int:=34143870903
def e2:Int:=400000000100
def e3:Int:=4115558160
def e4:Int:=4328124773
def e5:Int:=46565052639
def e6:Int:=48911818855
def e7:Int:=5532674804
def e8:Int:=8471727380
def e9:Int:=8552628460
def ea:Int:=994407510
def ez:=-20167284068
def eA:=-26803952376
def eB:=-411555816
def eC:=-48276346205
def eD:=-82477300752
def eE:Int:=10484443453
def eF:Int:=10574298630
def eG:Int:=111404736360
def eH:Int:=115671866227
def eI:Int:=1251355582
def eJ:Int:=148789712040
def eK:Int:=15201715460
def eL:Int:=16040993434
def eM:Int:=1681600316
def eN:Int:=1681607916
def eO:Int:=1697667729
def eP:Int:=17413316169
def eQ:Int:=18952280713
def eR:Int:=20332145712
def eS:Int:=20526308304
def eT:Int:=2130698816
def eU:Int:=2137339346
def eV:Int:=2187068077
def eW:Int:=222809472720
def eX:Int:=25512532734
def eY:Int:=26479893256
def eZ:Int:=2828658411
def f0:Int:=2865088680
def f1:Int:=31215654706
def f2:Int:=32780160888
def f3:Int:=3395335458
def f4:Int:=34829542285
def f5:Int:=37632115475
def f6:Int:=3894962092
def f7:Int:=403558592808
def f8:Int:=41271266572
def f9:Int:=4229719452
def fa:Int:=4238564895
def fb:Int:=5093003187
def fc:Int:=5575661411
def fd:Int:=57632115475
def fe:Int:=5855209140
def ff:Int:=58943077000
def fg:Int:=6262853417
def fh:Int:=6761579756
def fi:Int:=8092531797
def fj:Int:=81510174109
def fk:Int:=8369583727
def fl:Int:=840799358
def fm:Int:=85170448715
def fo:Int:=91938061319
def fp:Int:=9365213971
def fq:Int:=947153810
def fr:Int:=960000000240
def fs:Int:=9776769787
def ft:Int:=9877339584
def fu:Int:=9979566486
def fO:=-2469334896
def fP:=-34365541980
def fQ:=-45866177116
def fR:=-6851459934
def fS:Int:=113122366985
def fT:Int:=114012865950
def fU:Int:=122371845890
def fV:Int:=130848507465
def fW:Int:=131120643552
def fX:Int:=178967398830
def fY:Int:=182520105498
def fZ:Int:=185049401700
def g0:Int:=194424494055
def g1:Int:=283876849445
def g2:Int:=320000000080
def g3:Int:=335465576480
def g4:Int:=469151447535
def g5:Int:=505618946640
def g6:Int:=599999955000
@[reducible] def c0:List FQ.C:=[p [g7,dy] [1,1],p [dy,g7] [1,1],p [hL,ik] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fE,fF,j3] [4,1,1],p [fE,fF,jb] [4,1,1],p [fE,fF,jh] [4,1,1],p [ce,gN,gY] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [h7,hh] [1,1],p [hq,hA] [1,1],p [gc,gf] [1,1],p [gf,gc] [1,1],p [ce,hE,gi,gj] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [d,hN,el,hP,hU,hY] [2,-1,-2,1,1,4],p [i3,fD,ib,t,io,iw] [4,8,1,4,4,8]]
@[reducible] def c4:List FQ.C:=[p [d,iF,iN,iO,iP,iQ,iR] [1,1,-1,-1,1,1,3],p [ce,gy,gz,iS,iT,gA,gB] [10,12,-6,1,10,-6,2],p [ce,gy,gz,iU,iV,gA,gB] [10,12,-6,1,10,-6,2],p [ce,b,iW,iX,iY,gC] [2,1,1,1,-3,1],p [ce,b,cT,cE,iZ,fG,j0] [5,3,3,3,1,-4,6],p [ce,b,cT,j1,fH,j2,j4] [5,3,3,1,-4,3,6]]
@[reducible] def c5:List FQ.C:=[p [d,j5,j6,el,j7,gD,fI] [4,4,12,8,3,12,12],p [ce,j8,j9,ja,fH,b9,gC,jc] [3,1,-1,1,-2,-5,-1,3],p [gE,gF,fD,gG,df,fJ,jd,je] [3,18,24,1,1,7,18,9],p [d,jf,jg,ji,el,gG,fJ,jj] [37,12,-1,1,-50,4,29,75]]
@[reducible] def c6:List FQ.C:=[p [d,b,cT,cE,ew,fK,fL,jk,fM] [1,51,43,2,2,1,4,-1,1],p [d,b,cT,cE,ew,fK,fL,jl,fM] [1,51,43,2,2,1,4,-1,1],p [d,b,cT,cE,ew,fK,fL,jm,fM] [1,51,43,2,2,1,4,1,1],p [d,fN,bH,cE,gH,ey,gI,gJ,jn] [14,6,1,2,2,2,5,-1,1],p [d,fN,bH,cE,gH,ey,gI,gJ,jo] [14,6,1,2,2,2,5,-1,1],p [d,b,gK,gL,gM,gO,gP,gQ,fI] [49,1,9,8,20,96,-18,9,379],p [d,b,gK,gL,gM,gR,gS,gT,fI] [49,1,9,8,20,96,18,9,379],p [d,fN,gU,gV,gW,fH,gX,gZ] [12,8,4,4,12,8,3,12],p [gE,gF,fD,h0,h1,cP,fJ,gD] [12,36,24,9,4,4,28,36]]
@[reducible] def c7:List FQ.C:=[p [ce,b,cT,cE,b0,h2,h3,h4,h5,h6] [10,14,6,6,2,2,12,-6,1,10],p [d,b,bH,h8,ey,h9,ha,g8,hb,hc] [14,6,2,2,12,6,-6,1,16,6],p [ce,b,cT,cE,ew,ey,hd,g8,he,hf] [10,14,6,2,2,12,-6,1,10,6],p [ce,hg,el,hi,hj,cP,df,hk,hl,hm] [80,-20,-40,5,2,40,4,60,4,80]]
@[reducible] def c8:List FQ.C:=[p [d,b,hn,g9,fG,ga,ho,hp,gj,hr,hs,l] [105,10,105,60,120,10,1,100,153,4,1,55],p [d,ht,g9,hu,fG,ga,hv,hw,gi,hx,hy,hz] [40,25,20,40,200,35,72,25,125,20,4,4]]
@[reducible] def c9:List FQ.C:=[p [e,c,d,gb,b,o,U,w,bE,bC,bt,x,gd,g,bA] [1,bv,15521686513,80,bL,bg,i,bB,12336625440,1500,12336625360,7663373140,-4274678372,bo,bh],p [e,c,d,gb,b,U,w,bE,bC,bt,x,gd,g,bd,bI] [1,bv,15521686513,80,bL,i,bB,12336625440,1500,12336625360,7663373140,-4274678372,bo,bg,bh],p [e,c,f,d,b,o,U,j,bu,dz,bi,fv,fw,gg,hB] [3,b4,N,69555183699,bs,V,b2,b5,26526690352,6253470536,60000000000,16736650324,br,11793991281,W],p [e,c,f,d,b,U,j,bu,dz,bi,fv,fw,gg,bd,bI] [3,b4,N,69555183699,bs,b2,b5,26526690352,6253470536,60000000000,16736650324,br,11793991281,V,W],p [e,c,f,d,b,o,U,j,bu,dz,bi,fv,fw,hC,hD] [3,b4,N,69555183699,bs,V,b2,b5,26526690352,6253470536,60000000000,16736650324,br,9252473067,W]]
@[reducible] def c10:List FQ.C:=[p [e,c,f,b7,d,b,o,bE,bt,x,eb,cj,q,bX,z,hF] [1,bv,bo,2367883025,9838765153,bL,bg,7600857730,7600857730,12399140770,2367884525,18943078100,-5804438723,i,bh,dR],p [e,c,f,b7,bH,b,o,d8,bt,x,eb,q,bX,z,hG,hH] [31,12758230296,26513148226,306444249367,544789872408,521263182377,1240000000310,9838765153,314336710854,578058178850,34049359663,-101227479189,4842118902,26262354878,149814665168,147329590274],p [e,c,f,b7,bH,b0,gh,b,o,d8,bt,x,q,bX,z,hI] [8,3292446528,6842102768,71141248736,123426039120,18683074836,9428241176,134519530936,g2,2378708756,42296974700,179416032860,-28648377183,cF,6777381904,4970149788],p [e,c,f,b7,b,o,d8,bE,bY,bt,x,q,bX,z,hJ,hK] [520,214009024320,444736679920,136196628252,8743769510840,20800000005200,239726284124,5799290627712,272394816504,5325466659584,4938335152164,-521658630897,6533706476,440529823760,340440859936,2315356928284],p [e,c,f,b7,b0,b,d8,bY,ec,bt,x,cj,q,bX,bd,bI] [2,b3,I,1178527147,8206359150,J,co,2357060294,1242537447,5796115787,33025351066,10586119702,fR,cv,M,D],p [e,c,f,y,b0,b,o,bS,bY,bt,x,cj,q,bj,bX,z] [12,cx,cm,21089280390,5326628735,ct,cw,8230894825,dq,20823540600,g0,95788835625,fQ,dR,b5,cr],p [e,c,f,y,b0,b,bS,bY,bt,x,cj,q,bj,bX,bd,bI] [12,cx,cm,21089280390,5326628735,ct,8230894825,dq,20823540600,g0,95788835625,fQ,dR,b5,cw,cr],p [e,c,f,b,o,bb,bS,j,bC,bi,q,bj,r,cC,t,z] [3,b4,N,bs,V,cK,fh,eE,eL,f4,dg,i,fk,cL,fm,W],p [e,c,f,b,bb,bS,j,bC,bi,q,bj,r,cC,t,bd,bI] [3,b4,N,bs,cK,fh,eE,eL,f4,dg,i,fk,cL,fm,V,W],p [e,c,f,d,b,o,w,q,bj,cC,b9,bk,b1,bl,bm,z] [3,b4,N,eX,bs,V,b5,dg,i,cL,cV,cK,br,fd,eG,W],p [e,c,f,d,b,w,q,bj,cC,b9,bk,b1,bl,bm,bd,bI] [3,b4,N,eX,bs,b5,dg,i,cL,cV,cK,br,fd,eG,V,W],p [e,c,f,b7,d,b0,b,o,j,bt,x,q,r,dA,z,dB] [2,b3,I,7103650575,eN,14207310950,J,M,11342222270,994404510,ch,bq,9932315786,i,D,bF],p [e,c,f,b7,bH,b0,b,o,bb,j,bi,x,q,r,z,ed] [2,b3,I,30474367924,dQ,cz,J,M,bF,ba,cg,ch,bq,bz,D,i],p [e,c,f,b7,y,b,o,bb,w,bE,bt,x,cj,q,z,ee] [2,b3,I,12680223583,cg,J,M,bF,cF,cz,eK,23271200973,1527084367,bq,D,i],p [e,c,f,b7,y,b,o,j,bt,x,q,r,cQ,dA,z,ef] [30,12346674480,25657885380,317562422480,45812417010,504448241010,1200000000300,63578473425,121470928275,459826819010,-103096625940,42429876165,98146802045,420400079,25415182140,6683253496],p [e,c,f,b7,y,b0,b,o,bb,w,bE,bt,x,q,z,gk] [12,cx,cm,85552879598,18324966804,9162506202,ct,cw,cY,8459438904,16056051756,82047786558,eJ,dh,cr,i]]
@[reducible] def c11:List FQ.C:=[p [e,c,f,b7,y,b0,b,o,bb,j,bt,x,q,r,z,gl] [24,ft,eS,171105759196,36649933608,56211164804,f7,fr,cY,21830100644,126209420716,g3,eD,4911222836,eR,i],p [e,c,f,b7,bH,y,b0,b,bb,j,x,q,r,dA,bd,bI] [2,b3,I,6109246065,dQ,cg,cz,J,bF,ba,ch,bq,bz,i,M,D],p [e,c,f,b7,d,b0,b,o,j,x,q,r,t,z,eg,dB] [2,b3,I,27420206790,eN,eK,J,M,ba,ch,bq,bz,1988809020,D,i,bF],p [e,c,f,b7,bH,y,b0,b,o,bb,j,x,q,r,z,ed] [2,b3,I,27420206790,dQ,cg,cz,J,M,bF,ba,ch,bq,bz,D,i],p [e,c,f,y,b0,b,o,bb,j,x,q,r,t,z,df,ee] [2,b3,I,cg,eK,J,M,bF,ba,e0,bq,bz,27349262186,D,ea,i],p [e,c,f,b7,b0,b,o,j,x,q,r,cQ,ck,t,z,ef] [20,8231116320,17105256920,32868759545,157334647200,336298827340,800000000200,dS,264798932560,-68731083960,109267202960,25224118740,1527080567,270402074880,16943454760,3208688483],p [e,c,f,b7,y,b0,b,o,bb,j,x,q,r,t,z,gk] [12,cx,cm,3505093040,18324966804,91210292760,ct,cw,cY,d4,eJ,dh,65560321776,164095573116,cr,i],p [e,c,f,b7,y,b0,b,o,bb,j,x,q,r,t,z,gl] [24,ft,eS,44896338480,36649933608,182420585520,f7,fr,cY,dU,g3,eD,fW,252418841432,eR,i],p [e,c,f,d,b0,b,o,j,x,q,r,t,z,df,dC,dB] [2,b3,I,eN,cn,J,M,ba,e0,bq,bz,30403423320,D,ea,i,bF],p [e,c,f,b0,b,o,bb,j,x,q,r,t,z,df,hM,ee] [20,8231116320,17105256920,182558765940,336298827340,800000000200,77899301840,dS,186899630720,-68731083960,109267202960,426200678560,16943454760,71027297780,1527080567,3208688483],p [e,c,f,d,b0,b,o,j,x,q,r,ck,t,z,df,d9] [4,dk,ds,3363215832,39874969020,dx,dj,cn,49596570680,dP,21853440592,i,60806846640,dr,4356699545,i],p [e,c,f,b7,d,b0,b,o,j,x,q,r,t,z,eh,dB] [12,cx,cm,3505093040,618109396,129096445160,ct,cw,d4,eJ,dh,65560321776,182420539920,cr,i,cY],p [e,c,f,b7,y,b0,b,o,bb,j,x,q,r,t,z,ei] [24,ft,eS,44896338480,36649933608,182420585520,f7,fr,cY,dU,g3,eD,fW,252418841432,eR,i],p [e,c,f,b7,d,b0,b,o,j,x,q,r,t,z,ej,eg] [2,b3,I,27420206790,eN,cz,J,M,ba,ch,bq,bz,1988809020,D,bF,i],p [e,c,f,d,b0,b,o,j,bC,x,q,r,t,z,ej,dC] [2,b3,I,687200406,14207307950,J,M,11839423025,ea,e0,bq,10429516541,30403423320,D,bF,i],p [e,c,f,d,b0,gh,b,o,j,x,q,r,ck,t,z,d9] [50,20577790800,42763142300,7186601540,437443319120,26140197270,840747068350,2000000000500,308415669500,654810729860,-171827709900,273168007400,5484041358,690378390280,42358636900,6355381267]]
@[reducible] def c12:List FQ.C:=[p [e,c,f,b7,d,b0,b,o,j,x,q,r,t,z,ej,eh] [12,cx,cm,3505093040,618109396,91210292760,ct,cw,d4,eJ,dh,65560321776,182420539920,cr,cY,i],p [e,c,f,b0,b,o,j,x,eb,q,r,cQ,t,z,ej,ei] [24,ft,eS,173567156816,f7,fr,dU,290569238000,13594740536,eD,fW,8853428704,378861452000,eR,50244674144,i],p [e,c,f,b,bb,bS,j,bC,bi,x,q,r,ck,t,bd,bI] [4,dk,ds,dx,dq,22304447638,11152223819,27042059482,14207305550,11710418280,dP,8332410851,fq,fU,dj,dr],p [e,c,f,d,b,o,w,q,ck,b9,bk,b1,bl,bm,cP,z] [2,b3,I,eY,J,M,cF,bq,i,d5,cG,cn,f5,ff,fe,D],p [e,c,f,d,b,w,q,ck,b9,bk,b1,bl,bm,cP,bd,bI] [2,b3,I,eY,J,cF,bq,i,d5,cG,cn,f5,ff,fe,M,D],p [e,c,f,y,b,o,j,bY,bi,bt,x,q,r,cQ,ek,z] [2,b3,I,f6,J,M,fa,eM,fl,fc,f1,bq,eZ,fg,i,D],p [e,c,f,y,b,j,bY,bi,bt,x,q,r,cQ,ek,bd,bI] [2,b3,I,f6,J,fa,eM,fl,fc,f1,bq,eZ,fg,i,M,D],p [e,c,f,b0,b,o,bb,j,bi,x,cj,q,r,t,z,ed] [2,b3,I,cz,J,M,bF,ba,cg,13266993616,30474367924,bq,bz,59883383734,D,i],p [e,c,f,y,b0,b,o,bb,j,bi,x,q,r,t,z,ee] [2,b3,I,2059753624,eK,J,M,bF,ba,ea,e0,bq,bz,27349262186,D,i],p [e,c,f,b7,y,b0,b,o,j,x,q,r,bN,t,z,ef] [22,9054227952,18815782612,67201706715,19388465324,167218870060,369928710074,880000000220,135702894580,310667291140,-75604192356,120193923256,b2,239276886396,18637800236,3788615240],p [e,c,f,d,b0,b,o,j,bC,x,q,r,t,z,dC,dB] [2,b3,I,687200406,23678846050,J,M,11839423025,ea,e0,bq,10429516541,30403423320,D,i,bF],p [e,c,f,b7,y,b0,b,o,j,x,q,r,bN,t,z,d9] [22,9054227952,18815782612,67201706715,19388465324,167218870060,369928710074,880000000220,135702894580,310667291140,-75604192356,120193923256,b2,239276886396,18637800236,3788615240],p [e,c,f,l,b,bb,j,bC,bi,q,bj,r,bN,t,bd,bI] [15,d3,cX,39015476030,dm,dl,35518267875,fT,fV,eC,ci,24943969245,dp,g4,d2,cW],p [e,c,f,d,b,o,w,q,bN,b9,bk,b1,bl,bm,z,eg] [12,cx,cm,185055093656,ct,cw,8459438904,dh,eV,493087831060,181509379690,dU,196344991965,441141185080,cr,ci],p [e,c,f,d,b,o,w,q,bN,b9,bk,b1,bl,bm,z,dC] [8,3292446528,6842102768,105919573024,134519530936,g2,5639625936,-27492433584,1239914267,319999976000,105737074890,98693014240,134168628075,272281011620,6777381904,ci],p [e,c,f,d,b,o,w,q,bN,b9,bk,b1,bl,bm,z,d9] [12,cx,cm,158879359536,ct,cw,8459438904,dh,eV,479999964000,155333645570,dU,196344991965,401877583900,cr,ci]]
@[reducible] def c13:List FQ.C:=[p [e,c,f,d,b,o,w,q,bN,b9,bk,b1,bl,bm,z,eh] [48,19754679168,41052616608,622429571084,807117185616,1920000000480,33837755616,-164954601504,7439485602,1919999856000,621334582280,592158085440,791923901390,1607510335600,40664291424,ci],p [e,c,f,d,b,o,w,q,bN,b9,bk,b1,bl,bm,z,ei] [104,42801804864,88947335984,1376954449312,1748753902168,4160000001040,73315137168,-357401636592,16773278824,4159999688000,1368038040040,1283009185120,1734376264680,3526565284000,88105964752,ci],p [e,c,f,d,b,w,q,bj,bN,b9,bk,b1,bl,bm,bd,bI] [15,d3,cX,fX,dm,eF,eC,ci,dp,g6,dl,fZ,g1,g5,d2,cW],p [e,c,f,b,o,bb,bS,j,bi,x,cj,q,r,t,z,ed] [2,b3,I,J,M,bF,cz,ba,cg,7536816256,36204545284,bq,bz,71343738454,D,i],p [e,c,f,b7,y,b0,b,o,j,x,q,r,bO,t,z,ef] [4,dk,ds,13639222845,6108322268,30403430920,dx,dj,cn,59068108780,dP,21853440592,284146143,35755448172,dr,663007667],p [e,c,f,b7,y,b0,b,o,j,x,q,r,bO,t,z,d9] [4,dk,ds,13639222845,6108322268,30403430920,dx,dj,cn,59068108780,dP,21853440592,284146143,35755448172,dr,663007667],p [e,c,f,l,b,bb,j,bC,bi,q,bj,r,bO,t,bd,bI] [6,cu,bW,10037344103,bT,d6,cG,45605146380,57479876502,ez,d7,9977587698,di,fY,bU,bV],p [e,c,f,d,b,o,w,q,bO,b9,bk,b1,bl,bm,z,eg] [10,e3,e9,139632124200,dV,e2,7049532420,fP,eV,403616298960,154902929870,dS,180023837215,382198108080,e8,180816448],p [e,c,f,d,b,o,w,q,bO,b9,bk,b1,bl,bm,z,dC] [6,cu,bW,79439679768,bT,bU,f9,-20619325188,1239914267,dZ,d6,d4,108375935225,eW,bV,180816448],p [e,c,f,d,b,o,w,q,bO,b9,bk,b1,bl,bm,z,d9] [10,e3,e9,132399466280,dV,e2,7049532420,fP,eV,399999970000,147670271950,dS,180023837215,371349121200,e8,180816448],p [e,c,f,d,b,o,w,q,bO,b9,bk,b1,bl,bm,z,eh] [18,7408004688,15394731228,236510874824,302668944606,720000000180,12689158356,-61857975564,3719742801,719999946000,263998325030,222059282040,323319641195,664812089200,15249109284,d7],p [e,c,f,d,b,o,w,q,bO,b9,bk,b1,bl,bm,z,ei] [10,e3,e9,132399466280,dV,e2,7049532420,fP,2096659853,399999970000,147670271950,dS,180475878335,371349121200,e8,22602056],p [e,c,f,d,b,w,q,bj,bO,b9,bk,b1,bl,bm,bd,bI] [6,cu,bW,76727433048,bT,f9,ez,d7,di,dZ,d6,d4,fS,eW,bU,bV],p [e,c,f,b7,b0,b,o,d8,bY,ec,bt,x,cj,bJ,bX,bn] [2,b3,I,1178527147,8206359150,J,M,co,2357060294,1242537447,5796115787,33025351066,10586119702,fR,cv,D],p [e,c,f,y,b0,b,o,bS,bY,bt,x,cj,bJ,bj,bX,bn] [12,cx,cm,21089280390,5326628735,ct,cw,8230894825,dq,20823540600,g0,95788835625,fQ,dR,b5,cr],p [e,c,f,b,o,bb,bS,j,bC,bi,bJ,bj,r,cC,t,bn] [3,b4,N,bs,V,cK,fh,eE,eL,f4,dg,i,fk,cL,fm,W]]
@[reducible] def c14:List FQ.C:=[p [e,c,f,d,b,o,w,bJ,bj,cC,b9,bk,b1,bl,bm,bn] [3,b4,N,eX,bs,V,b5,dg,i,cL,cV,cK,br,fd,eG,W],p [e,c,f,b7,bH,y,b0,b,o,bb,j,x,bJ,r,dA,bn] [2,b3,I,6109246065,dQ,cg,cz,J,M,bF,ba,ch,bq,bz,i,D],p [e,c,f,b,o,bb,bS,j,bC,bi,x,bJ,r,ck,t,bn] [4,dk,ds,dx,dj,dq,22304447638,11152223819,27042059482,14207305550,11710418280,dP,8332410851,fq,fU,dr],p [e,c,f,d,b,o,w,bJ,ck,b9,bk,b1,bl,bm,cP,bn] [2,b3,I,eY,J,M,cF,bq,i,d5,cG,cn,f5,ff,fe,D],p [e,c,f,y,b,o,j,bY,bi,bt,x,bJ,r,cQ,ek,bn] [2,b3,I,f6,J,M,fa,eM,fl,fc,f1,bq,eZ,fg,i,D],p [e,c,f,l,b,o,bb,j,bC,bi,bJ,bj,r,bN,t,bn] [15,d3,cX,39015476030,dm,d2,dl,35518267875,fT,fV,eC,ci,24943969245,dp,g4,cW],p [e,c,f,d,b,o,w,bJ,bj,bN,b9,bk,b1,bl,bm,bn] [15,d3,cX,fX,dm,d2,eF,eC,ci,dp,g6,dl,fZ,g1,g5,cW],p [e,c,f,l,b,o,bb,j,bC,bi,bJ,bj,r,bO,t,bn] [6,cu,bW,10037344103,bT,bU,d6,cG,45605146380,57479876502,ez,d7,9977587698,di,fY,bV],p [e,c,f,d,b,o,w,bJ,bj,bO,b9,bk,b1,bl,bm,bn] [6,cu,bW,76727433048,bT,bU,f9,ez,d7,di,dZ,d6,d4,fS,eW,bV],p [e,c,f,b7,b0,b,o,d8,bY,ec,bt,x,cj,bP,bX,bn] [2,b3,I,1178527147,8206359150,J,M,co,2357060294,1242537447,5796115787,33025351066,10586119702,6851459934,cv,D],p [e,c,f,b7,bH,y,b0,b,o,bt,x,eb,bP,bj,bX,bn] [6,cu,bW,36675316825,67374221325,10544640195,13882415355,bT,bU,31722731025,116692050540,cG,22933088558,co,1057429863,bV],p [e,c,f,b,o,bb,bS,j,bC,bi,bP,bj,r,cC,t,bn] [3,b4,N,bs,V,cK,fh,eE,eL,f4,20792961859,i,fk,cL,fm,W],p [e,c,f,d,b,o,w,bP,bj,cC,b9,bk,b1,bl,bm,bn] [3,b4,N,eX,bs,V,b5,20792961859,i,cL,cV,cK,br,fd,eG,W],p [e,c,f,b7,bH,y,b0,b,o,bb,j,x,bP,r,dA,bn] [2,b3,I,6109246065,dQ,cg,cz,J,M,bF,ba,ch,cO,bz,i,D],p [e,c,f,b,o,bb,bS,j,bC,bi,x,bP,r,ck,t,bn] [4,dk,ds,dx,dj,dq,22304447638,11152223819,27042059482,14207305550,11710418280,13746216792,8332410851,fq,fU,dr],p [e,c,f,d,b,o,w,bP,ck,b9,bk,b1,bl,bm,cP,bn] [2,b3,I,eY,J,M,cF,cO,i,d5,cG,cn,f5,ff,fe,D]]
@[reducible] def c15:List FQ.C:=[p [e,c,f,y,b,o,j,bY,bi,bt,x,bP,r,cQ,ek,bn] [2,b3,I,f6,J,M,fa,eM,fl,fc,f1,cO,eZ,fg,i,D],p [e,c,f,l,b,o,bb,j,bC,bi,bP,bj,r,bN,t,bn] [15,d3,cX,39015476030,dm,d2,dl,35518267875,fT,fV,48276346205,ci,24943969245,dp,g4,cW],p [e,c,f,d,b,o,w,bP,bj,bN,b9,bk,b1,bl,bm,bn] [15,d3,cX,fX,dm,d2,eF,48276346205,ci,dp,g6,dl,fZ,g1,g5,cW],p [e,c,f,l,b,o,bb,j,bC,bi,bP,bj,r,bO,t,bn] [6,cu,bW,10037344103,bT,bU,d6,cG,45605146380,57479876502,20167284068,d7,9977587698,di,fY,bV],p [e,c,f,d,b,o,w,bP,bj,bO,b9,bk,b1,bl,bm,bn] [6,cu,bW,76727433048,bT,bU,f9,20167284068,d7,di,dZ,d6,d4,fS,eW,bV],p [h,A,l,d,y,hO,b,b6,g,U,w,bu,cl,bd,dD,gm] [1,bo,cf,30848411573,27663354316,7663361692,16814945343,3976,bg,i,bB,ba,bv,16580729715,12336630756,bh],p [h,A,l,d,b,b6,g,U,w,bu,cl,bd,bD,q,dD,bw] [3,N,112336615820,d1,cM,bG,V,b2,b5,br,b4,65068912529,cy,cN,d0,W],p [h,A,l,d,y,b,b6,g,U,w,bu,q,dD,em,bp,bw] [3,N,cA,d1,cy,cM,bG,V,b2,b5,br,cN,d0,65068912529,cU,W],p [h,A,l,d,y,b,b6,g,U,w,bu,q,dD,dE,dF,bw] [3,N,cA,d1,cy,cM,bG,V,b2,b5,br,cN,d0,-64657356713,bv,W],p [h,A,l,d,y,b,b6,g,U,w,bu,q,dD,fx,fy,bw] [3,N,cA,d1,cy,cM,bG,V,b2,b5,br,cN,d0,63834245081,b4,W],p [h,l,d,y,b,b6,g,U,w,bu,cl,en,eo,bJ,bA,bw] [3,39604341071,98901680219,cy,cM,bG,V,b2,b5,br,b4,24277595391,20395658569,cN,N,W],p [h,c,d,b,g,U,w,bE,dz,bC,ep,b8,dG,da,t,cP] [1,bv,3185061233,bL,bg,i,bB,bG,520,cf,-4274678172,8504087613,bo,bh,du,7663373100],p [h,c,l,b,b6,g,U,w,bS,bZ,b8,dG,da,t,hQ,b1] [3,b4,46370121706,dv,dw,V,b2,b5,13629877934,16773043595,dn,N,W,27259744468,46565064039,br],p [h,c,l,d,b,g,U,dz,ec,ep,b8,dG,da,t,hR,hS] [1,bv,cf,3185061233,bL,bg,i,bG,ba,3388694928,8504087613,bo,bh,du,20000000400,bB],p [h,c,l,d,b,g,U,w,ep,b8,dG,da,b9,b1,hT,hV] [1,bv,7663373100,23185061633,bL,bg,i,bB,3388694928,8504087613,bo,bh,du,ba,ba,bG],p [h,c,A,l,d,b,b6,g,U,fz,j,b8,fA,dH,gn,t] [3,b4,N,15326745680,46565064039,cM,bG,V,b2,f2,b5,dn,cN,W,d0,89346496520]]
@[reducible] def c16:List FQ.C:=[p [h,c,A,l,d,b,b6,g,U,w,b8,go,db,t,b1,hW] [3,b4,N,cA,46565064039,cM,bG,V,b2,b5,dn,cN,W,89346496520,br,d0],p [h,c,A,l,d,b,b6,g,U,w,bu,bD,b8,go,db,hX] [3,b4,N,67663361860,98901680219,cM,bG,V,b2,b5,br,cy,dn,cN,W,d0]]
@[reducible] def c17:List FQ.C:=[p [h,A,l,d,y,b,b6,g,U,w,bE,bc,cl,bd,hZ,dI,gm] [1,bo,cf,cs,cB,dX,e7,bg,i,bB,bR,bM,bv,fs,850494991,bM,bh],p [h,A,l,d,b,b6,g,U,w,bE,bc,cl,bd,bD,q,dI,bw] [1,bo,28934646872,cs,dX,e7,bg,i,bB,bR,bM,bv,fs,cB,eO,bM,bh],p [h,A,l,d,y,b,b6,g,U,w,bE,bc,q,dI,em,bp,bw] [1,bo,cf,cs,cB,dX,e7,bg,i,bB,bR,bM,eO,bM,fs,eB,bh],p [h,A,l,d,y,b,b6,g,U,w,bE,bc,q,dI,dE,dF,bw] [1,bo,cf,cs,cB,dX,e7,bg,i,bB,bR,bM,eO,bM,-9639584515,137185272,bh],p [h,A,l,d,b,b6,g,U,w,bE,bc,bD,q,dI,fx,fy,bw] [1,bo,28934646872,cs,dX,e7,bg,i,bB,bR,bM,cB,eO,bM,fp,bv,bh],p [h,A,l,d,y,b,g,w,bQ,bu,bc,cl,en,eo,fB,bP,bw] [1,bo,17176635612,37114701608,28610524030,bL,bg,bB,i,10915896065,i,bv,fi,2349787363,13346296480,2015823483,bh],p [h,A,l,d,y,b,g,w,bQ,bu,bc,cl,en,eo,fB,i0,bw] [1,bo,17176635612,37114701608,28610524030,bL,bg,bB,i,10915896065,i,bv,fi,2349787363,13346296480,2015823483,bh],p [h,A,l,d,y,b,g,w,bQ,bu,bc,cl,en,eo,fB,dJ,bw] [1,bo,17176635612,37114701608,28610524030,bL,bg,bB,i,10915896065,i,bv,fi,2349787363,13346296480,2015823483,bh],p [h,c,l,d,y,b,b6,g,U,w,bu,bd,bZ,bA,dK,i1,dH] [3,b4,cA,d1,cy,dv,dw,V,b2,b5,br,63834245081,eI,N,cJ,cJ,W],p [h,c,l,d,y,b,b6,g,U,w,bu,bd,bZ,er,dK,i2,db] [3,b4,cA,d1,cy,dv,dw,V,b2,b5,br,63834245081,eI,N,cJ,cJ,W],p [h,c,l,d,y,b,b6,g,U,w,bu,bZ,b8,er,dK,gp,db] [3,b4,cA,d1,cy,dv,dw,V,b2,b5,br,eI,dn,N,cJ,cJ,W],p [h,c,l,d,b,b6,g,U,w,bZ,b8,dG,dK,da,b9,b1,gp] [3,b4,cA,1891810079,dv,dw,V,b2,b5,eI,dn,N,cJ,W,89346496520,br,cJ],p [h,l,d,b,g,U,j,bu,bC,cl,ep,bZ,gq,i4,em,i5,dK] [3,59271708832,30539123299,bs,V,b2,b5,32051870080,728290808,b4,-12824036076,bG,28647313220,N,6317704473,W,7648824966],p [h,c,l,b,b6,g,U,w,bc,bd,bD,cR,i6,B,bJ,bA,bw] [15,d3,294324545163,454115923184,26175178293,d2,7103653575,eF,61683133900,171521577991,82182859156,87858312193,77608421065,-149541446093,40986700148,cX,cW],p [h,c,A,l,b,g,U,w,j,bc,bd,cR,B,fA,dH,i7,t] [8,3292446528,6842102768,124173499944,227259777468,g2,3788615240,3443005174,2196620762,31433257572,87574060772,46370123266,-77803380838,14635704249,6777381904,10543624170,103086225364],p [h,c,A,d,b,g,U,w,bD,B,b8,fA,dH,gn,b9,fC,b1] [1,bv,bo,30848435773,bL,bg,i,bB,7663374140,bG,23830834853,-1068669673,bh,27663374020,32336622860,bG,ba]]
@[reducible] def c18:List FQ.C:=[p [h,c,l,d,b,b6,g,U,w,bc,bd,bD,cR,B,i8,bA,be] [3,b4,86803940616,e5,fj,eT,V,b2,b5,ba,28095641913,f8,bR,eA,fb,N,W],p [h,c,l,cS,b,g,bf,B,b8,ca,bA,bK,cb,t,i9,b1,dc] [3,b4,15385813805,11401286595,bs,V,37510532260,108233963760,fo,-17413316169,N,b2,W,cV,3568063134,29938699458,25218662439],p [h,c,l,y,b,g,bQ,fz,bf,B,b8,ca,bA,bK,cb,t,ia] [2,b3,20564947146,6379968745,J,M,co,dW,17077992320,43611470768,35919147482,fR,I,cv,D,73620025255,fu],p [h,c,l,b,g,bc,bf,B,cc,b8,ca,bA,bK,cb,t,ic,ie] [72,29632018752,701680136092,1210675778424,2880000000720,253781848200,674874063488,1834286134044,253781848200,1581370322272,-397574695077,61578924912,12689158356,60996437136,1611090543000,21408378804,774955580244],p [h,c,l,d,b,g,bQ,bE,bc,B,b8,ca,bA,bK,cb,t,ig] [2,b3,37642939466,44854008215,J,M,co,8790212108,fu,-7622506192,1763162842,5957034306,I,cv,D,70020427514,51233976960],p [h,c,l,y,b,g,bQ,bc,bf,B,cc,b8,ca,bA,cb,t,ih] [3,b4,46169302024,24032346287,bs,V,b2,bz,12409966901,27723911122,12314978318,31320217479,-6047470449,N,W,35781011145,b5],p [h,c,l,bH,b,g,j,bD,B,b8,ca,bA,r,cD,cp,cb,ii] [1,bv,132628772403,229638658263,bL,bg,6168313390,217302027683,84673254760,177850597133,-33405296853,bo,5463360148,52336627580,3233662718,bh,5993748531],p [h,c,cS,b,g,j,bf,B,b8,ca,bA,r,cD,cp,cb,t,dy] [6,cu,50424268910,bT,bU,br,9513216400,47566078880,108103817838,-20619325188,bW,f2,55243391440,b2,bV,184756590560,59586752312],p [h,c,l,cS,b,g,j,B,b8,ca,bA,r,es,cb,ij,t,dc] [3,b4,87663373660,32336627180,bs,V,cI,-4673253160,16165756519,-3206009019,N,cH,27663374020,W,b2,cV,69555184899],p [h,c,l,d,b,g,w,B,cc,b8,ca,bA,cp,cb,b9,fC,b1] [2,b3,39999999760,1723285176,J,M,cF,9513215360,24756608080,dt,bq,I,i,D,-19026438320,4777446310,cn],p [h,c,l,cS,b,g,j,bf,B,b8,ca,bA,r,et,eu,t,cb] [2,b3,50707877591,f0,J,M,ba,17114073090,ch,dt,bq,I,bz,2959624907,i,92431157007,D],p [h,c,l,b,g,j,bD,bf,B,b8,ca,bA,r,dL,dM,dN,cb] [3,b4,e1,bs,V,cI,eH,e6,dT,fo,-17413316169,N,cH,dY,e4,b2,W],p [h,c,A,l,d,b,g,bQ,bu,bc,bf,B,cc,b8,dJ,bK,bw] [10,e3,e9,142230055541,7505476086,dV,e2,2973385945,74264898893,10492512619,45984641789,139246714218,78810639622,179595737410,34257299670,1762383105,e8],p [h,c,A,l,bH,y,b,g,j,B,cc,b8,dJ,r,cD,cp,bw] [2,b3,I,30445107140,7748260524,cg,J,M,ba,9513215360,19979161770,dt,cO,bz,4777446310,i,D],p [h,c,A,l,cS,b,g,j,bf,B,b8,dJ,r,et,eu,t,bw] [2,b3,I,50707877591,f0,J,M,ba,17114073090,ch,dt,cO,bz,2959624907,i,92431157007,D],p [h,c,A,l,b,g,j,bD,bf,B,b8,dJ,r,dL,dM,dN,bw] [3,b4,N,e1,bs,V,cI,eH,e6,dT,fo,eP,cH,dY,e4,b2,W]]
@[reducible] def c19:List FQ.C:=[p [h,c,A,l,d,b,g,bQ,bu,bc,bf,B,cc,b8,ev,bK,bw] [10,e3,e9,142230055541,7505476086,dV,e2,2973385945,74264898893,10492512619,45984641789,139246714218,78810639622,179595737410,34257299670,1762383105,e8],p [h,c,A,l,bH,y,b,g,j,B,cc,b8,ev,r,cD,cp,bw] [2,b3,I,30445107140,7748260524,cg,J,M,ba,9513215360,19979161770,dt,cO,bz,4777446310,i,D],p [h,c,A,l,cS,b,g,j,bf,B,b8,ev,r,et,eu,t,bw] [2,b3,I,50707877591,f0,J,M,ba,17114073090,ch,dt,cO,bz,2959624907,i,92431157007,D],p [h,c,A,l,b,g,j,bD,bf,B,b8,ev,r,dL,dM,dN,bw] [3,b4,N,e1,bs,V,cI,eH,e6,dT,fo,eP,cH,dY,e4,b2,W],p [h,A,l,d,b,b6,g,U,w,bc,bD,cR,B,bx,bp,be,il] [3,N,86803940616,e5,fj,eT,V,b2,b5,ba,f8,bR,eA,-29330309361,cU,W,fb],p [h,l,d,b,b6,g,U,w,bc,bD,cR,B,bx,bp,be,im,bA] [3,86803940616,e5,fj,eT,V,b2,b5,ba,f8,bR,eA,-29330309361,cU,W,fb,N],p [h,A,b,g,bf,B,cc,bx,bp,be,cd,bK,t,dd,b1,gr,ip] [2,I,J,M,27974005349,88657785097,7911490099,81604612392,cq,D,17712202285,fq,48354033604,7290225361,19959132972,2378708756,24413299356],p [h,A,l,d,b,g,bf,B,bx,bp,be,bK,t,dd,b1,gr,de] [1,bo,6533808124,35424404570,bL,bg,3497449501,12860233028,19823199849,eB,bh,i,du,7600857730,fu,dR,23217754892],p [h,A,l,y,b,g,bQ,bf,B,bx,bp,be,cd,bK,t,b1,iq] [2,I,20564947146,6379968745,J,M,co,17077992320,43611470768,35096035850,cq,D,6851459934,cv,73620025255,dW,fu],p [h,A,l,b,g,bf,B,bx,bp,be,bK,t,ir,dc,it,gs] [1,bo,6533808124,bL,bg,7297878366,28061948488,35024915309,eB,bh,1233662678,du,760085773,60507235079,4229697470,53621185812],p [h,A,l,b,g,bQ,bf,B,bx,bp,be,bK,t,dd,b1,dc,gs] [2,I,13067616248,J,M,co,4616190246,16205631032,30131564674,cq,D,cv,d5,19959132972,dW,31005437477,27405839736],p [h,A,l,b,g,bf,B,bx,bp,be,cd,bK,t,dd,b1,iu,dc] [6,bW,16554426520,bT,bU,34712961395,109426033500,128555412202,fO,bV,16986316668,1057429863,dZ,63445462050,63445462050,1784031567,85728119037],p [h,A,l,d,b,g,bQ,bf,B,bx,bp,be,bK,t,dd,b1,de] [2,I,13067616248,31005437477,J,M,co,4616190246,16205631032,30131564674,cq,D,cv,d5,19959132972,dW,27405839736],p [h,A,d,b,g,bQ,fz,bf,B,iv,bx,bp,be,cd,bK,t,gu] [2,I,3599597741,J,M,co,dW,8836049738,28865209508,2949252252,50368292666,cq,D,6851459934,cv,d5,22908385224],p [h,A,l,d,cS,b,g,j,B,bx,bp,be,r,cD,cp,t,de] [2,I,27143361712,13623255208,10815017242,J,M,ba,349070832,16883205258,cq,D,bz,6428319024,i,73571674976,27492433584],p [h,A,bH,y,b,g,j,B,bx,bp,be,cd,r,es,cD,cp,ix] [3,N,434896208949,482559572489,bs,V,cI,254019764280,532317123951,cU,W,100215890559,cH,84673255280,72336627460,9700988154,17981245593]]
@[reducible] def c20:List FQ.C:=[p [h,A,b,g,j,B,bx,bp,be,cd,r,es,cD,cp,t,gv,dy] [6,bW,bT,bU,br,28539646080,105634482942,fO,bV,20619325188,f2,9513216400,64756607840,b2,175243374160,59937485310,50073535912],p [h,A,l,b,g,j,bx,bp,be,cd,r,es,dd,t,gv,iy,dc] [1,bo,22990120340,bL,bg,6168313390,fi,eB,bh,1068669673,5463360148,bG,4673253160,du,bG,i,23185061633],p [h,A,d,b,g,w,bD,B,bx,bp,be,cd,cp,b9,fC,b1,gu] [2,I,60749717736,J,M,cF,34269824480,34269823440,84724710474,cq,D,cO,i,45730169520,29534054390,cn,74269824240],p [h,A,b,g,j,B,bx,bp,be,cd,r,et,t,dy,gw,cD,iz] [6,bW,bT,bU,br,148414616700,345384424182,fO,bV,20619325188,f2,49471539940,155264212390,90031859452,179812455930,134207309550,b2],p [h,A,l,d,b,g,j,bf,B,bx,bp,be,r,t,de,iA,iB] [2,I,50993147398,21573183770,J,M,ba,7949928562,16248927956,16883205258,cq,D,bz,89471532100,27492433584,f0,i],p [h,A,l,d,b,g,j,B,bx,bp,be,r,eu,t,de,iC,iD] [2,I,58943075960,45422969456,J,M,ba,-4735769050,6713525494,cq,D,bz,i,89471532100,27492433584,26714874366,20984697006],p [h,A,l,d,b,g,j,bf,B,bx,bp,be,r,t,de,iE,gw] [3,N,44274677932,22379219775,bs,V,cI,15725321708,47175965124,55728238807,cU,W,cH,cV,12824036076,b2,br],p [h,A,y,b,g,j,bD,bf,B,bx,bp,be,cd,r,dL,dM,dN] [3,N,e1,bs,V,cI,81527995324,e6,dT,90703393871,cU,W,eP,cH,dY,e4,b2],p [h,A,l,b,g,j,bD,bf,B,bx,bp,be,cd,r,dL,dM,dN] [3,N,e1,bs,V,cI,eH,e6,dT,90703393871,cU,W,eP,cH,dY,e4,b2],p [h,A,l,d,y,b,b6,g,U,w,bc,cR,B,dE,dF,be,iG] [3,N,45532674044,e5,f8,fj,eT,V,b2,b5,ba,bR,eA,-28918753545,bv,W,fb],p [h,l,d,b,b6,g,U,j,bu,bc,B,cc,dE,dF,be,iH,bA] [1,cf,12790006989,17695388845,880447478,bg,i,bB,2731677224,2731681024,-2731681024,7753712210,2766355021,137185272,bh,-628445934,bo],p [h,A,l,b,g,bQ,j,bu,bc,bD,bf,B,cc,dE,dF,be,iI] [3,N,70201648311,bs,V,b2,b5,11927003715,6951052391,20056678382,8434298996,19772575312,20266314128,30497105847,bv,W,6047470449],p [h,A,l,d,b,b6,g,U,w,bc,bD,cR,B,cc,fx,fy,be] [3,N,73222598784,e5,57742825903,5526034274,V,b2,b5,ba,14108582908,885983764,-13222610544,16976677290,932958249,b4,W]]
@[reducible] def c21:List FQ.C:=[p [h,c,l,d,y,b,b6,g,U,w,bE,bc,bd,bZ,bA,dO,iJ,dH] [1,bv,cf,cs,cB,eQ,eU,bg,i,bB,bR,bM,fp,f3,bo,cZ,cZ,bh],p [h,c,l,d,y,b,b6,g,U,w,bE,bc,bd,bZ,er,dO,iK,db] [1,bv,cf,cs,cB,eQ,eU,bg,i,bB,bR,bM,fp,f3,bo,cZ,cZ,bh],p [h,c,l,d,y,b,b6,g,U,w,bE,bc,bd,bZ,er,dO,iL,db] [1,bv,cf,cs,cB,eQ,eU,bg,i,bB,bR,bM,fp,f3,bo,cZ,cZ,bh],p [h,c,l,d,y,b,b6,g,U,w,bu,bc,bZ,gq,gx,b8,dO,da] [3,b4,cA,40344634755,4042724868,dv,dw,V,b2,b5,6220417884,cm,4672406966,27567997040,N,4985954535,N,W],p [h,l,d,y,b,b6,g,U,w,bE,bc,cl,bZ,bA,gx,em,iM,dO] [1,cf,cs,cB,eQ,eU,bg,i,bB,bR,bM,bv,f3,315945624,539317222,fs,bh,cZ]]
end _F661_0
private theorem _k0:FQ.allOk 1 _F661_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F661_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F661_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F661_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F661_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F661_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F661_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F661_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 11 _F661_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 14 _F661_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 15 _F661_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _F661_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 15 _F661_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 15 _F661_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 15 _F661_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 15 _F661_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 15 _F661_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F661_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _F661_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _F661_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _F661_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 17 _F661_0.c21=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x262tr2:MixRules62 .psi 512 ⟨23185061633,40000003000,-39999997000,4274678692,15725321708,-20000000000,-3388694928,0,411555816,120,473576905,704953242,-8504087613,40000000010,855262846,0,0⟩ 847172738:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u7:=h.q.hr;have k1:=h.limit;have k2:=h.cz;have k4:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q8,t1,w1⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
  ·have fee73:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0,t2⟩
   ·exact FQ.g14 _k9 0 u4 u6 h.q.hs k4 k2 x9 x6 un ue ezr erz q3 q8 o0
   ·exact FQ.g14 _k9 1 u4 u6 h.q.hs k4 x9 x6 un ue ezr erz q3 q8 o0 t2
  ·have fee73:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y4⟩|q4
   ·exact False.elim (FQ.f8 _k6 0 u0 u2 u3 k4 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k0 0 q4 q0)
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·rcases step53 T (1025) with q6|q6
      ·exact FQ.g15 _k10 0 u4 u5 u0 u6 k4 k2 un ezr erz az hz.hw q3 q7 q2 q6
      ·rcases splitGap53 h.modT (by decide) (256) with q1|q1
       ·exact FQ.g15 _k10 1 u4 u5 u0 u2 k4 k2 x8 ezr erz az q3 q7 q2 q6 q1
       ·rcases step53 k (127) with q9|q9
        ·exact FQ.g15 _k10 2 u4 u5 u0 u2 u7 h.q.ha k4 k2 x8 ezr erz q3 q7 q2 q9
        ·exact FQ.g15 _k10 3 u4 u5 u0 k4 k2 x8 un av ezr erz q3 q7 q2 q1 q9
     ·exact FQ.g15 _k10 4 u4 u5 u0 u7 k4 x8 av ur ezr erz hz.hw q3 q7 q2 y6
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩
    ·rcases h.cash67 with q5|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q5)
     ·rcases fee73 with ⟨q6,y3⟩|⟨q6,y3,o2⟩
      ·exact FQ.g15 _k10 5 u4 u5 u3 u7 k4 k2 re av ezr erz hz.hw q3 q4 q2 y3
      ·exact FQ.g15 _k10 6 u4 u5 u3 u7 k4 re av ezr erz hz.hw q3 q4 q2 y3 o2
    ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
     ·rcases fee73 with ⟨q6,y3⟩|⟨q6,y3,o2⟩
      ·exact FQ.g15 _k10 7 u4 u5 k4 k2 k1 re ut ue ez q3 q4 q0 q7 q5 y3
      ·exact FQ.g15 _k10 8 u4 u5 k4 k1 re ut ue ez q3 q4 q0 q7 q5 y3 o2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q6,y3⟩|⟨q6,y3,o2⟩
      ·exact FQ.g15 _k10 9 u4 u5 u6 k4 k2 x6 q3 q4 q7 q5 q2 o6 ve vr y3
      ·exact FQ.g15 _k10 10 u4 u5 u6 k4 x6 q3 q4 q7 q5 q2 o6 ve vr y3 o2
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,y3⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k0 1 q0 q6)
      ·exact False.elim (FQ.f3 _k2 0 q7 q6)
      ·exact FQ.g15 _k10 11 u4 u5 u0 u6 u7 k4 k2 ut ezr erz q3 q0 y1 q2 q6
      ·exact FQ.g15 _k10 12 u4 u5 u0 u2 u7 k4 k2 k1 ut ez erz q3 q0 q2 q6
      ·exact FQ.g15 _k10 13 u4 u5 u0 u3 k4 k2 k1 x6 un ezr erz hz.hw q3 q2 y3
      ·exact FQ.g15 _k10 14 u4 u5 u0 u3 k4 k2 ut ezr erz q3 q0 y5 y1 q2 q6
      ·exact FQ.g15 _k10 15 u4 u5 u0 u3 u7 k4 k2 k1 x6 un ezr erz q3 q2 q6
      ·exact FQ.g15 _k11 0 u4 u5 u0 u3 u7 k4 k2 k1 ut ezr erz q3 q0 q2 q6
     ·exact FQ.g15 _k11 1 u4 u5 u0 u2 u3 u7 k4 k1 ut erz q3 q0 y1 q2 y6
    ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
     ·rcases fee73 with ⟨q6,y3⟩|⟨q6,y3,o2⟩
      ·rcases h.zero66 with q1|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q7 q1)
       ·rcases h.zero67 with q9|q9|q9|⟨q9,o8⟩|q9|q9|q9
        ·exact False.elim (FQ.f1 _k0 1 q0 q9)
        ·exact False.elim (FQ.f3 _k2 0 q7 q9)
        ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,t9⟩|y8|y8|y8
         ·exact False.elim (FQ.f1 _k0 1 q0 y8)
         ·exact False.elim (FQ.f3 _k2 0 q7 y8)
         ·exact FQ.g15 _k11 2 u4 u5 u0 u6 u7 k4 k2 ut erz q3 q0 q5 y3 q9 y8
         ·exact FQ.g15 _k11 3 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 y3 y8
         ·exact FQ.g15 _k11 4 u4 u5 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q1 t9
         ·exact FQ.g15 _k11 5 u4 u5 u0 u7 k4 k2 ut erz q3 q0 y5 y1 q5 y3 y8
         ·exact FQ.g15 _k11 6 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 y8
         ·exact FQ.g15 _k11 7 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 y8
        ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,t9⟩|y8|y8|y8
         ·exact False.elim (FQ.f1 _k0 1 q0 y8)
         ·exact False.elim (FQ.f3 _k2 0 q7 y8)
         ·exact FQ.g15 _k11 8 u4 u5 u6 u7 k4 k2 ut erz q3 q0 q5 y3 q1 o8 y8
         ·exact FQ.g15 _k11 3 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 y3 y8
         ·exact FQ.g15 _k11 9 u4 u5 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q1 y8 t9
         ·exact FQ.g15 _k11 5 u4 u5 u0 u7 k4 k2 ut erz q3 q0 y5 y1 q5 y3 y8
         ·exact FQ.g15 _k11 6 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 y8
         ·exact FQ.g15 _k11 7 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 y8
        ·exact FQ.g15 _k11 10 u4 u5 u6 u7 k4 k2 ut erz q3 q0 y1 q5 y3 q1 q9
        ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,t9⟩|y8|y8|y8
         ·exact False.elim (FQ.f1 _k0 1 q0 y8)
         ·exact False.elim (FQ.f3 _k2 0 q7 y8)
         ·exact FQ.g15 _k11 11 u4 u5 u0 u6 u7 k4 k2 ut erz q3 q0 q5 y3 q9 y8
         ·exact FQ.g15 _k11 3 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 y3 y8
         ·exact FQ.g15 _k11 9 u4 u5 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q1 y8 t9
         ·exact FQ.g15 _k11 5 u4 u5 u0 u7 k4 k2 ut erz q3 q0 y5 y1 q5 y3 y8
         ·exact FQ.g15 _k11 6 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 y8
         ·exact FQ.g15 _k11 7 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 y8
        ·exact FQ.g15 _k11 12 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q9
       ·rcases h.zero67 with q9|q9|q9|⟨q9,o8⟩|q9|q9|q9
        ·exact False.elim (FQ.f1 _k0 1 q0 q9)
        ·exact False.elim (FQ.f3 _k2 0 q7 q9)
        ·exact FQ.g15 _k11 13 u4 u5 u0 u6 u7 k4 k2 ut erz q3 q0 q5 y3 q1 q9
        ·exact FQ.g15 _k11 14 u4 u5 u6 u7 k4 k2 ut ue erz q3 q0 q5 y3 q1 o8
        ·exact FQ.g15 _k11 15 u4 u5 u6 u7 h.q.ha k4 k2 ut erz q3 q0 y1 q5 y3 q9
        ·exact FQ.g15 _k12 0 u4 u5 u0 u6 u7 k4 k2 ut erz q3 q0 q5 y3 q1 q9
        ·exact FQ.g15 _k12 1 u4 u5 u7 k4 k2 ut erz az q3 q0 y5 q5 y3 q1 q9
      ·exact FQ.g15 _k12 2 u4 u5 k4 k1 re ut ue ez erz q3 q0 y1 q5 y3 o2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q6,y3⟩|⟨q6,y3,o2⟩
      ·exact FQ.g15 _k12 3 u4 u5 u6 k4 k2 x6 q3 y1 q5 q2 o6 ve vr vw y3
      ·exact FQ.g15 _k12 4 u4 u5 u6 k4 x6 q3 y1 q5 q2 o6 ve vr vw y3 o2
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·exact FQ.g15 _k12 5 u4 u5 u3 k4 k2 ut av ez ezr erz q3 q0 y5 y1 q2
     ·exact FQ.g15 _k12 6 u4 u5 u3 k4 ut av ez ezr erz q3 q0 y5 y1 q2 y6
    ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
     ·rcases fee73 with ⟨q6,y3⟩|⟨q6,y3,o2⟩
      ·rcases h.zero67 with q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q7 q1)
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,o8⟩|q9|q9|q9
        ·exact False.elim (FQ.f1 _k0 1 q0 q9)
        ·exact False.elim (FQ.f3 _k2 0 q7 q9)
        ·exact FQ.g15 _k11 2 u4 u5 u0 u6 u7 k4 k2 ut erz q3 q0 q5 y3 q1 q9
        ·exact FQ.g15 _k12 7 u4 u5 u7 k4 k2 k1 ut ez erz hz.hw q3 q0 q5 y3 q9
        ·exact FQ.g15 _k12 8 u4 u5 u3 u7 k4 k2 k1 ut ez erz q3 q0 q5 y3 o8
        ·exact FQ.g15 _k12 9 u4 u5 u0 u3 u7 k4 k2 ut erz q3 q0 y1 q5 y3 q9
        ·exact FQ.g15 _k11 6 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q9
        ·exact FQ.g15 _k11 7 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q9
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,o8⟩|q9|q9|q9
        ·exact False.elim (FQ.f1 _k0 1 q0 q9)
        ·exact False.elim (FQ.f3 _k2 0 q7 q9)
        ·exact FQ.g15 _k12 10 u4 u5 u6 u7 k4 k2 ut ue erz q3 q0 q5 y3 o1 q9
        ·exact FQ.g15 _k11 3 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 y3 q9
        ·exact FQ.g15 _k12 8 u4 u5 u3 u7 k4 k2 k1 ut ez erz q3 q0 q5 y3 o8
        ·exact FQ.g15 _k12 9 u4 u5 u0 u3 u7 k4 k2 ut erz q3 q0 y1 q5 y3 q9
        ·exact FQ.g15 _k11 6 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q9
        ·exact FQ.g15 _k11 7 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q9
       ·exact FQ.g15 _k12 11 u4 u5 u0 u3 u7 k4 k2 ut erz q3 q0 y1 q5 y3 q1
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,o8⟩|q9|q9|q9
        ·exact False.elim (FQ.f1 _k0 1 q0 q9)
        ·exact False.elim (FQ.f3 _k2 0 q7 q9)
        ·exact FQ.g15 _k11 11 u4 u5 u0 u6 u7 k4 k2 ut erz q3 q0 q5 y3 q1 q9
        ·exact FQ.g15 _k11 3 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 y3 q9
        ·exact FQ.g15 _k12 8 u4 u5 u3 u7 k4 k2 k1 ut ez erz q3 q0 q5 y3 o8
        ·exact FQ.g15 _k12 9 u4 u5 u0 u3 u7 k4 k2 ut erz q3 q0 y1 q5 y3 q9
        ·exact FQ.g15 _k11 6 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q9
        ·exact FQ.g15 _k11 7 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q9
       ·exact FQ.g15 _k11 12 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q1
      ·exact FQ.g15 _k12 12 u4 u5 u1 k4 k1 ut ue ez q3 q4 q0 y1 q5 y3 o2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q6,y3⟩|⟨q6,y3,o2⟩
      ·rcases h.zero67 with q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q7 q1)
       ·exact FQ.g15 _k12 13 u4 u5 u6 k4 k2 x6 q3 y1 q5 q2 o6 ve vr y3 q1
       ·exact FQ.g15 _k12 14 u4 u5 u6 k4 k2 x6 q3 y1 q5 q2 o6 ve vr y3 o1
       ·exact FQ.g15 _k12 15 u4 u5 u6 k4 k2 x6 q3 y1 q5 q2 o6 ve vr y3 q1
       ·exact FQ.g15 _k13 0 u4 u5 u6 k4 k2 x6 q3 y1 q5 q2 o6 ve vr y3 q1
       ·exact FQ.g15 _k13 1 u4 u5 u6 k4 k2 x6 q3 y1 q5 q2 o6 ve vr y3 q1
      ·exact FQ.g15 _k13 2 u4 u5 u6 k4 x6 q3 q4 y1 q5 q2 o6 ve vr y3 o2
    ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
     ·rcases fee73 with ⟨q6,y3⟩|⟨q6,y3,o2⟩
      ·rcases h.zero67 with q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q7 q1)
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,o8⟩|q9|q9|q9
        ·exact False.elim (FQ.f1 _k0 1 q0 q9)
        ·exact False.elim (FQ.f3 _k2 0 q7 q9)
        ·exact FQ.g15 _k11 2 u4 u5 u0 u6 u7 k4 k2 ut erz q3 q0 q5 y3 q1 q9
        ·exact FQ.g15 _k13 3 u4 u5 k4 k2 k1 re ut ez erz hz.hw q3 q0 q5 y3 q9
        ·exact FQ.g15 _k12 8 u4 u5 u3 u7 k4 k2 k1 ut ez erz q3 q0 q5 y3 o8
        ·exact FQ.g15 _k13 4 u4 u5 u0 u3 u7 k4 k2 ut erz q3 q0 y1 q5 y3 q9
        ·exact FQ.g15 _k11 6 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q9
        ·exact FQ.g15 _k11 7 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q9
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,o8⟩|q9|q9|q9
        ·exact False.elim (FQ.f1 _k0 1 q0 q9)
        ·exact False.elim (FQ.f3 _k2 0 q7 q9)
        ·exact FQ.g15 _k12 10 u4 u5 u6 u7 k4 k2 ut ue erz q3 q0 q5 y3 o1 q9
        ·exact FQ.g15 _k11 3 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 y3 q9
        ·exact FQ.g15 _k12 8 u4 u5 u3 u7 k4 k2 k1 ut ez erz q3 q0 q5 y3 o8
        ·exact FQ.g15 _k13 4 u4 u5 u0 u3 u7 k4 k2 ut erz q3 q0 y1 q5 y3 q9
        ·exact FQ.g15 _k11 6 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q9
        ·exact FQ.g15 _k11 7 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q9
       ·exact FQ.g15 _k13 5 u4 u5 u0 u3 u7 k4 k2 ut erz q3 q0 y1 q5 y3 q1
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,o8⟩|q9|q9|q9
        ·exact False.elim (FQ.f1 _k0 1 q0 q9)
        ·exact False.elim (FQ.f3 _k2 0 q7 q9)
        ·exact FQ.g15 _k11 11 u4 u5 u0 u6 u7 k4 k2 ut erz q3 q0 q5 y3 q1 q9
        ·exact FQ.g15 _k11 3 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 y3 q9
        ·exact FQ.g15 _k12 8 u4 u5 u3 u7 k4 k2 k1 ut ez erz q3 q0 q5 y3 o8
        ·exact FQ.g15 _k13 4 u4 u5 u0 u3 u7 k4 k2 ut erz q3 q0 y1 q5 y3 q9
        ·exact FQ.g15 _k11 6 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q9
        ·exact FQ.g15 _k11 7 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q9
       ·exact FQ.g15 _k11 12 u4 u5 u0 u3 u7 k4 k2 k1 ut erz q3 q0 q5 y3 q1
      ·exact FQ.g15 _k13 6 u4 u5 u1 k4 k1 ut ue ez q3 q4 q0 y1 q5 y3 o2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q6,y3⟩|⟨q6,y3,o2⟩
      ·rcases h.zero67 with q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q7 q1)
       ·exact FQ.g15 _k13 7 u4 u5 u6 k4 k2 x6 q3 y1 q5 q2 o6 ve vr y3 q1
       ·exact FQ.g15 _k13 8 u4 u5 u6 k4 k2 x6 q3 y1 q5 q2 o6 ve vr y3 o1
       ·exact FQ.g15 _k13 9 u4 u5 u6 k4 k2 x6 q3 y1 q5 q2 o6 ve vr y3 q1
       ·exact FQ.g15 _k13 10 u4 u5 u6 k4 k2 x6 q3 y1 q5 q2 o6 ve vr y3 q1
       ·exact FQ.g15 _k13 11 u4 u5 u6 k4 k2 x6 q3 y1 q5 q2 o6 ve vr y3 q1
      ·exact FQ.g15 _k13 12 u4 u5 u6 k4 x6 q3 q4 y1 q5 q2 o6 ve vr y3 o2
  ·have fee73:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y4⟩|q4
   ·exact False.elim (FQ.f8 _k6 1 u0 u2 u3 k4 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k0 0 q4 q0)
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k13 13 u4 u5 u0 u7 k4 k2 x8 av ur ezr erz hz.hw q3 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩
    ·rcases h.cash67 with q5|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q5)
     ·rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k13 14 u4 u5 u3 u7 k4 k2 re av ezr erz hz.hw q3 q4 q2 y3
    ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
     ·rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k13 15 u4 u5 k4 k2 k1 re ut ue ez q3 q4 q0 q7 q5 y3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k14 0 u4 u5 u6 k4 k2 x6 q3 q4 q7 q5 q2 o6 ve vr y3
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k14 1 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 y1 q2
    ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
     ·rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k14 2 u4 u5 k4 k2 k1 re ut ue ez erz q3 q0 y1 q5 y3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k14 3 u4 u5 u6 k4 k2 x6 q3 y1 q5 q2 o6 ve vr vw y3
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k14 4 u4 u5 u3 k4 k2 ut av ez ezr erz q3 q0 y5 y1 q2
    ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
     ·rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k14 5 u4 u5 u1 k4 k2 k1 ut ue ez q3 q4 q0 y1 q5 y3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k14 6 u4 u5 u6 k4 k2 x6 q3 q4 y1 q5 q2 o6 ve vr y3
    ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
     ·rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k14 7 u4 u5 u1 k4 k2 k1 ut ue ez q3 q4 q0 y1 q5 y3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k14 8 u4 u5 u6 k4 k2 x6 q3 q4 y1 q5 q2 o6 ve vr y3
  ·have fee73:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y4⟩|q4
   ·exact False.elim (FQ.f8 _k6 2 u0 u2 u3 k4 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k0 0 q4 q0)
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k14 9 u4 u5 u0 u7 k4 k2 x8 av ur ezr erz hz.hw q3 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩
    ·rcases h.cash67 with q5|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q5)
     ·rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k14 10 u4 u5 u0 u2 u3 u7 k4 k2 ezr erz az q3 q4 q2 y3
    ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
     ·rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k14 11 u4 u5 k4 k2 k1 re ut ue ez q3 q4 q0 q7 q5 y3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k14 12 u4 u5 u6 k4 k2 x6 q3 q4 q7 q5 q2 o6 ve vr y3
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k14 13 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 y1 q2
    ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
     ·rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k14 14 u4 u5 k4 k2 k1 re ut ue ez erz q3 q0 y1 q5 y3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k14 15 u4 u5 u6 k4 k2 x6 q3 y1 q5 q2 o6 ve vr vw y3
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k15 0 u4 u5 u3 k4 k2 ut av ez ezr erz q3 q0 y5 y1 q2
    ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
     ·rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k15 1 u4 u5 u1 k4 k2 k1 ut ue ez q3 q4 q0 y1 q5 y3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k15 2 u4 u5 u6 k4 k2 x6 q3 q4 y1 q5 q2 o6 ve vr y3
    ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
     ·rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k15 3 u4 u5 u1 k4 k2 k1 ut ue ez q3 q4 q0 y1 q5 y3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k15 4 u4 u5 u6 k4 k2 x6 q3 q4 y1 q5 q2 o6 ve vr y3
  ·have fee73:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,y4,y9⟩|⟨q4,y4,y9⟩|⟨q4,y4⟩
   ·exact FQ.g14 _k9 2 u4 u5 u6 k4 k2 x9 ut uv uk ez kz kwz q3 y9
   ·exact FQ.g14 _k9 3 u4 u5 u6 k4 x9 ut uv uk ez kz kwz q3 y4 y9
   ·exact FQ.g14 _k9 4 u4 u5 u6 k4 k2 x9 ut uv uk ez kz kwz q4 y4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u1:=h.q.he.2;have u3:=h.q.hv.2;have u5:=h.q.hL;have u6:=h.q.hi;have k2:=h.cz;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,t1⟩|⟨q3,q8,t1⟩|⟨q3,q8⟩
  ·have fee73:=LocalBands73.low mix q3
   rcases hf with q4|q4
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g15 _k15 5 u5 u1 u6 u3 h.q.hK k4 k5 k2 x9 x6 uv cm hg q4 q7
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g16 _k17 0 u5 u1 u6 u3 k4 k5 k2 x9 x6 un av cm hg q3 q4 q7
  ·have fee73:=LocalBands73.one mix q3 (by decide)
   rcases hf with q4|q4
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q5,q2,y6⟩
     ·exact FQ.g15 _k15 6 u5 u1 u6 k4 k5 k2 x9 x6 uv cm hg ie q3 q4 y6
    ·rcases h.bucket hg with q5|⟨q5,q2⟩|⟨q5,q2⟩|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k0 2 q0 q5)
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g15 _k15 7 u5 u1 u6 u3 k4 k5 k2 x9 x6 uv q3 q4 q0 q2 o2
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g15 _k15 8 u5 u1 u6 u3 k4 k5 k2 x9 x6 uv q3 q4 q5 q2 o2
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g15 _k15 9 u5 u1 u6 u3 k4 k5 k2 x9 x6 uv q3 q4 q5 q2 o2
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q5,q2,y6⟩
     ·exact FQ.g16 _k17 1 u5 u1 u6 k4 k5 k2 x9 x6 un av cm hg ie q3 q4 y6
    ·rcases h.bucket hg with q5|⟨q5,q2⟩|⟨q5,q2⟩|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k0 2 q0 q5)
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g16 _k17 2 u5 u1 u6 u3 k4 k5 k2 x9 x6 un av q3 q4 q0 q2 o2
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g16 _k17 3 u5 u1 u6 u3 k4 k5 k2 x9 x6 un av q3 q4 q5 q2 o2
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g16 _k17 4 u5 u1 u6 k4 k5 k2 x9 x6 un av ie q3 q4 q5 q2 o2
  ·have fee73:=LocalBands73.middle mix q3 (by decide) hp
   rcases id hp with q4|⟨q4,y4⟩|q4
   ·exact False.elim (FQ.f3 _k2 1 q3 q4)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·exact FQ.g15 _k15 10 u1 u6 u3 k4 k5 k2 x9 x6 uv cm gr her q4 y4 y5
    ·exact False.elim (FQ.f3 _k2 2 q4 q0)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k2 3 q4 q0)
    ·exact FQ.g16 _k17 5 u5 u1 u6 u3 k4 k2 x6 x8 uv av cm gr her hw q4 q7
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y4⟩
   ·exact FQ.g16 _k17 6 u5 u1 u6 u3 k4 k2 x6 x8 uv av cm gr her hw q3 y4
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y4⟩
   ·exact FQ.g16 _k17 7 u5 u1 u6 u3 k4 k2 x6 x8 uv av cm gr her hw q3 y4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x9:=h.pay.pos;have u1:=h.q.he.2;have u3:=h.q.hv.2;have u4:=h.q.hc;have u6:=h.q.hi;have k2:=h.cz;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q5,q2⟩:=mixCell
     exact FQ.g17 _k21 0 u4 u1 u6 u3 k4 k5 k2 x9 x6 un av hg hs hL q4 q5 q2
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q5:=q4
      obtain ⟨q6,y3⟩:=mixCell
      exact FQ.g16 _k17 8 u4 u1 u6 u3 k4 k5 k2 x9 x6 uv hg hs hL q4 q6 y3
     ·have q5:=q4
      obtain ⟨q6,y3⟩:=mixCell
      exact False.elim (FQ.f2 _k1 0 hg q7 q6)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q5,q2,y6,o7⟩:=mixCell
     exact FQ.g17 _k21 1 u4 u1 u6 u3 k4 k5 k2 x9 x6 un av hg hs wax1 q4 q5 o7
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q5:=q4
      obtain ⟨q6,y3,o2,o9⟩:=mixCell
      exact FQ.g16 _k17 9 u4 u1 u6 u3 k4 k5 k2 x9 x6 uv hg hs wax1 q4 q6 o9
     ·have q5:=q4
      obtain ⟨q6,y3,o2,o9⟩:=mixCell
      exact False.elim (FQ.f2 _k1 1 hg q7 q6)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q5,q2,y6,o7⟩:=mixCell
     exact FQ.g17 _k21 2 u4 u1 u6 u3 k4 k5 k2 x9 x6 un av hg hs wax1 q4 q5 o7
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q5:=q4
      obtain ⟨q6,y3,o2,o9⟩:=mixCell
      exact FQ.g16 _k17 10 u4 u1 u6 u3 k4 k5 k2 x9 x6 uv hs y0 wax1 q4 q0 o9
     ·have q5:=q4
      obtain ⟨q6,y3,o2,o9⟩:=mixCell
      exact False.elim (FQ.f2 _k1 2 hg q7 q6)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q5,q2,y6⟩:=mixCell
     exact FQ.g17 _k21 3 u4 u1 u6 u3 k4 k5 k2 x9 x6 uv av hs rv lmu y0 q4 y6
    ·have q0:=q4
     obtain ⟨q5,q2,y6⟩:=mixCell
     rcases h.vCases with q6|⟨q6,y3,o2,o9,w3,t7⟩
     ·rcases step53 w (0) with q1|q1
      ·exact FQ.g15 _k15 11 u4 u6 k4 k2 x9 x6 un uk ue hk y0 wax0 y6 q6 q1
      ·rcases h.uCases with q9|⟨q9,o8,m6,m8,m9⟩
       ·exact FQ.g15 _k15 12 u4 u1 k4 k5 k2 x9 x6 re hs y0 wax0 y6 q6 q1 q9
       ·exact FQ.g15 _k15 13 u4 u1 u6 k4 k2 x9 uk ur hk y0 wax0 y6 q6 q9 o8
     ·have vr:=hv q6
      rcases nearDiv53 nuq with q1|⟨q1,o1⟩
      ·exact FQ.g16 _k17 11 u4 u1 u6 k4 k5 k2 x9 x6 hs y0 wax0 q4 y6 q6 t7 q1
      ·rcases splitGap53 h.q.hp (by decide) (0) with q9|q9
       ·exact False.elim (FQ.f2 _k1 3 u1 vr q9)
       ·rcases step53 k (2) with y8|y8
        ·exact False.elim (FQ.f6 _k4 0 u6 ie hk q6 o9 q9 y8)
        ·exact FQ.g15 _k15 14 u4 u1 u6 k4 k2 x9 x6 hk y0 wax0 y6 q6 t7 q9 y8
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·exact FQ.g17 _k21 4 u1 u6 u3 k4 k5 k2 x9 x6 un av cm hs hL lmu2 y0 y2 q4
   ·exact FQ.g16 _k17 12 u1 u6 k4 k2 x9 ut uv ue cm hk hs rv lmu2 y0 y2 q4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have k2:=h.cz;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,o4⟩|⟨y0,o4⟩|⟨y0,o4⟩
  ·have both73:=mainBands73 (by decide) (one y0) (mainY y0) (mainY y0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k6 3 u2 u3 u8 k4 k5 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k6 4 u2 u3 u8 k4 k5 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q4,y4,y9⟩
    ·exact FQ.g16 _k17 13 u4 u1 k4 k5 k2 x9 x6 av hg ie la hw high.eq wax0 wax1 y9
   ·rcases fee73 with ⟨q4,y4⟩
    ·rcases splitGap53 h.q.hp (by decide) (230) with q0|q0
     ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
      ·exact FQ.g16 _k17 14 u4 u5 u1 k4 k2 x9 x6 ut av hg la high.eq wax0 y4 q0 q5
      ·exact False.elim (FQ.f6 _k4 1 u1 hg high.eq wax0 q0 q2 o7)
     ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
      ·exact FQ.g15 _k15 15 u4 u5 u1 u6 k4 k5 k2 x9 um ut y0 wax0 y4 q0 q5
      ·exact FQ.g16 _k17 15 u4 u5 u6 k4 k2 x9 x6 ie high.eq y0 wax0 y4 q0 q5 q2 o6
   ·rcases fee73 with ⟨q4,y4,y9,o0⟩
    ·exact FQ.g16 _k18 0 u4 u1 u6 k4 k5 k2 x9 x6 av hg ie la high.eq wax0 wax1 o0
   ·rcases fee73 with ⟨q4,y4,y9⟩
    ·rcases splitGap53 h.q.hp (by decide) (179) with q0|q0
     ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
      ·rcases h.uCases with q6|⟨q6,y3,o2,o9,w3⟩
       ·rcases step53 r (358) with q1|q1
        ·rcases splitGap53 h.q.hp (by decide) (178) with q9|q9
         ·exact False.elim (FQ.f9 _k7 0 u1 u2 u3 u8 k4 k5 hg high.eq wax0 q9)
         ·exact False.elim (FQ.f9 _k7 1 u2 u8 k4 k5 hg ie high.eq wax0 q1 q9)
        ·exact FQ.g15 _k16 0 u4 u5 u1 u6 k4 k5 k2 x9 x6 y0 wax0 y9 q5 q6 q1
       ·exact False.elim (FQ.f9 _k7 2 u1 u2 u3 k4 k5 hg high.eq wax0 q0 o2)
      ·exact False.elim (FQ.f6 _k4 2 u1 hg high.eq wax0 q0 q2 o7)
     ·exact FQ.g15 _k16 1 u4 u5 u1 u6 k4 k5 k2 x9 x6 uv ie y0 wax0 y9 q0
   ·rcases h.mains60 high with ⟨q4,y4⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0,t2⟩|⟨q4,y4,y9,o0,t2⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exact False.elim (FQ.f1 _k0 0 q4 q0)
     ·rcases fee73 with ⟨q5,q2,y6,_⟩
      ·rcases h.vCases with q6|⟨q6,y3,o2,o9,w3,t7⟩
       ·rcases splitGap53 h.modT (by decide) (174) with q1|q1
        ·rcases step53 p (621) with q9|q9
         ·rcases h.uCases with y8|⟨y8,t9,m3,m4,m2⟩
          ·rcases step53 i (0) with o3|o3
           ·exact False.elim (FQ.f8 _k6 5 h.q.he.1 u8 x8 high.eq high.w5 y0 wax0 q9 o3)
           ·exact FQ.g16 _k18 1 u4 u1 u8 k4 k2 lm high.eq y0 wax0 wax1 q7 y6 q6 q1 y8 o3
          ·exact FQ.g16 _k18 2 u4 u1 u3 k4 k2 x8 um lm high.eq y0 wax0 wax1 q7 y6 q6 m3
         ·rcases step53 k (426) with y8|y8
          ·exact FQ.g16 _k18 3 u4 u1 k4 k2 av lm high.eq high.w2 y0 wax0 wax1 q7 y6 q6 q9 y8
          ·exact FQ.g16 _k18 4 u4 u1 u6 k4 k2 x8 un av high.eq y0 wax0 wax1 q7 y6 q6 y8
        ·exact FQ.g16 _k18 5 u4 u1 u3 k4 k2 x8 av lm high.eq high.w2 y0 wax0 wax1 y6 q6 q1
       ·exact False.elim (FQ.f1 _k0 0 q4 w3)
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases step53 p (1653) with q5|q5
      ·exact FQ.g16 _k18 6 u4 u1 u2 k4 k2 ut ie high.eq y0 wax0 wax1 q4 y9 o0 y5 q5
      ·rcases h.vCases with q6|⟨q6,y3,o2,o9,w3,t7⟩
       ·rcases step53 i (0) with q1|q1
        ·exact FQ.g16 _k18 7 u4 u8 k4 k2 ut lm high.eq y0 wax0 wax1 q4 y9 o0 y5 q6 q1
        ·exact FQ.g16 _k18 8 u4 u1 u8 k4 k2 ut high.eq y0 wax0 wax1 q4 y4 y5 q5 q6 q1
       ·exact FQ.g16 _k18 9 u4 u1 u6 k4 k2 x6 high.eq high.w2 y0 wax0 wax1 o0 y5 q6 y3 t7
    ·rcases h.vCases with q0|⟨q0,q7,y5,y1,m1,x0⟩
     ·rcases fee73 with ⟨q5,q2,y6,_⟩
      ·exact FQ.g16 _k18 10 u4 u1 u8 k4 k2 ut lm high.eq y0 wax0 wax1 q4 y4 o0 q0 y6
     ·exact False.elim (FQ.f6 _k4 3 u1 u6 high.w2 y9 q0 q7)
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g16 _k18 11 u4 u1 k4 k2 ut ie lm high.eq y0 wax0 wax1 q4 y4 y9 o0 y5
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g16 _k18 11 u4 u1 k4 k2 ut ie lm high.eq y0 wax0 wax1 q4 y4 y9 o0 y5
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,y4⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0,t2⟩|⟨q4,y4,y9,o0,t2⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k0 0 q4 q0)
      ·rcases fee73 with ⟨q5,q2⟩
       ·exact FQ.g16 _k18 12 u4 u5 u1 u6 k4 k2 x8 uv av lm high.eq high.w2 y0 wax0 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k18 13 u4 u5 u1 u2 u3 k4 k2 ut high.eq high.w2 y0 wax0 q4 y9 o0 q7
     ·rcases h.vCases with q0|⟨q0,q7,y5,y1,m1,x0⟩
      ·rcases fee73 with ⟨q5,q2⟩
       ·exact FQ.g16 _k18 14 u4 u5 u1 u8 k4 k2 ut lm high.eq y0 wax0 q4 y4 o0 q0 q2
      ·exact False.elim (FQ.f6 _k4 3 u1 u6 high.w2 y9 q0 q7)
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k18 15 u4 u5 u1 k4 k2 ut ie lm high.eq y0 wax0 q4 y4 y9 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k18 15 u4 u5 u1 k4 k2 ut ie lm high.eq y0 wax0 q4 y4 y9 o0 q7
    ·rcases h.mains60 high with ⟨q4,y4⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0,t2⟩|⟨q4,y4,y9,o0,t2⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k0 0 q4 q0)
      ·rcases fee73 with ⟨q5,q2⟩
       ·exact FQ.g16 _k19 0 u4 u5 u1 u6 k4 k2 x8 uv av lm high.eq high.w2 y0 ge8 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k19 1 u4 u5 u1 u2 u3 k4 k2 ut high.eq high.w2 y0 ge8 q4 y9 o0 q7
     ·rcases h.vCases with q0|⟨q0,q7,y5,y1,m1,x0⟩
      ·rcases fee73 with ⟨q5,q2⟩
       ·exact FQ.g16 _k19 2 u4 u5 u1 u8 k4 k2 ut lm high.eq y0 ge8 q4 y4 o0 q0 q2
      ·exact False.elim (FQ.f6 _k4 3 u1 u6 high.w2 y9 q0 q7)
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k19 3 u4 u5 u1 k4 k2 ut ie lm high.eq y0 ge8 q4 y4 y9 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k19 3 u4 u5 u1 k4 k2 ut ie lm high.eq y0 ge8 q4 y4 y9 o0 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 y0 with q4|⟨q4,y4⟩|q4
   ·exact FQ.g16 _k19 4 u5 u1 u6 k4 k5 k2 x9 x6 av ie la high.eq y0 o4 y2 q4
   ·exact FQ.g16 _k19 5 u1 u6 k4 k5 k2 x9 x6 av ie la high.eq y0 o4 y2 q4 y4
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1,m1⟩|⟨q0,q7,y5,y1,m1⟩
    ·rcases h.cash67 with q5|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q5)
     ·rcases h.vCases with q6|⟨q6,y3,o2,o9,w3,t7⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with q1|q1
       ·exact False.elim (FQ.f6 _k4 4 u1 u2 u3 u8 lm y0 q1)
       ·rcases h.uCases with q9|⟨q9,o8,m6,m8,m9⟩
        ·rcases splitGap53 h.modT (by decide) (86) with y8|y8
         ·rcases step53 k (725) with o3|o3
          ·exact FQ.g16 _k19 6 u5 k4 k2 lm high.eq high.w2 y0 o4 y2 q4 q2 q6 q1 q9 y8 o3
          ·exact FQ.g16 _k19 7 u5 u1 u6 k4 k2 lm high.eq y0 o4 y2 q2 q6 q1 q9 y8 o3
         ·rcases step53 k (725) with o3|o3
          ·rcases step53 p (283) with t0|t0
           ·rcases step53 i (0) with o5|o5
            ·exact False.elim (FQ.f8 _k6 6 h.q.he.1 u8 x8 high.eq high.w5 y0 q4 t0 o5)
            ·rcases step53 T (355) with t3|t3
             ·rcases step53 p (271) with t5|t5
              ·rcases step53 a (1) with w7|w7
               ·exact False.elim (FQ.f11 _k8 0 u2 un ie high.eq y0 q4 q2 q1 o5 t3 t5 w7)
               ·exact FQ.g16 _k19 8 u5 u1 u3 k4 k2 x8 lm high.eq y0 o4 y2 q4 q2 q6 q9 w7
              ·rcases step53 k (724) with w7|w7
               ·exact False.elim (FQ.f8 _k6 7 u2 u3 ie lm high.eq y0 q4 w7)
               ·exact FQ.g16 _k19 9 u5 u1 k4 k2 lm high.eq y0 o4 y2 q2 q6 t0 o5 t3 w7
             ·rcases step53 k (724) with t5|t5
              ·exact False.elim (FQ.f8 _k6 7 u2 u3 ie lm high.eq y0 q4 t5)
              ·exact FQ.g16 _k19 10 u5 u1 k4 k2 x8 lm high.eq y0 o4 y2 q2 q6 q1 q9 o5 t5
           ·rcases step53 i (0) with o5|o5
            ·exact False.elim (FQ.f7 _k5 0 h.q.he.1 lm high.eq y0 q4 o3 o5)
            ·exact FQ.g16 _k19 11 u5 u1 k4 k2 lm high.eq y0 o4 y2 q4 q2 q6 q1 q9 t0 o5
          ·exact FQ.g16 _k19 12 u5 u1 u6 k4 k2 x8 lm high.eq y0 o4 y2 q2 q6 q1 q9 o3
        ·rcases splitGap53 h.q.hp (by decide) (341) with y8|y8
         ·exact False.elim (FQ.f6 _k4 5 u1 u2 u3 lm y0 m6 y8)
         ·exact FQ.g16 _k19 13 u5 u6 k4 k2 x8 um lm high.eq high.w5 y0 o4 y2 q4 q2 q6 y8
      ·exact False.elim (FQ.f1 _k0 0 q0 w3)
    ·rcases splitGap53 h.q.hp (by decide) (340) with q5|q5
     ·exact False.elim (FQ.f6 _k4 4 u1 u2 u3 u8 lm y0 q5)
     ·rcases h.vCases with q6|⟨q6,y3,o2,o9,w3,t7⟩
      ·rcases step53 a (0) with q1|q1
       ·rcases step53 k (725) with q9|q9
        ·rcases step53 r (682) with y8|y8
         ·exact False.elim (FQ.f5 _k3 0 u8 high.eq y0 q7 q5 y8)
         ·exact False.elim (FQ.f5 _k3 1 high.eq y0 q4 q1 q9 y8)
        ·exact FQ.g16 _k19 14 u5 u1 u6 u8 k4 k2 ut high.eq y0 o4 y2 q0 y5 y1 q6 q9
       ·rcases step53 p (798) with q9|q9
        ·exact FQ.g16 _k19 15 u5 u2 u3 k4 k2 ut high.eq y0 o4 y2 q4 q0 q7 y5 y1 q9
        ·rcases step53 i (0) with y8|y8
         ·exact FQ.g16 _k20 0 u5 k4 k2 ut high.eq y0 o4 y2 q4 q0 q7 y5 y1 q6 q1 y8
         ·exact FQ.g16 _k20 1 u5 u1 k4 k2 ut y0 o4 y2 q4 q0 q7 q5 q6 q1 q9 y8
      ·rcases splitGap53 h.q.hp (by decide) (341) with q1|q1
       ·exact False.elim (FQ.f7 _k5 1 u1 u3 high.eq high.w2 y0 q6 y3 q1)
       ·exact FQ.g16 _k20 2 u5 u6 k4 k2 x6 ie high.eq y0 o4 y2 q4 y1 q6 y3 t7 q1
    ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
     ·rcases step53 i (0) with q6|q6
      ·rcases step53 k (725) with q1|q1
       ·exact False.elim (FQ.f8 _k6 8 lm high.eq y0 q4 q7 q5 q6 q1)
       ·rcases step53 p (832) with q9|q9
        ·rcases step53 w (1365) with y8|y8
         ·exact False.elim (FQ.f9 _k7 3 u1 high.eq y0 q4 y1 q5 q6 q1 q9 y8)
         ·rcases h.highCash64 high with ⟨o3,w6⟩|o3|⟨o3,w6,w0,w8⟩|⟨o3,w6,w0,w8⟩
          ·exact False.elim (FQ.f11 _k8 1 un ie high.eq high.w5 y0 q4 q0 q7 q6 q1 q9 w6)
          ·exact False.elim (FQ.f7 _k5 2 lm high.eq y0 q7 q5 q6 y8 o3)
          ·exact FQ.g16 _k20 3 u5 k4 k2 ut high.eq y0 o4 y2 q4 q0 q7 q5 q6 y8 w0 w8
          ·exact FQ.g16 _k20 4 u5 u1 u6 k4 k2 ut lm high.eq y0 o4 y2 q0 q5 q1 w6 w8
        ·rcases step53 r (682) with y8|y8
         ·exact False.elim (FQ.f7 _k5 3 u8 lm high.eq high.w2 y0 q7 q6 y8)
         ·rcases step53 w (1365) with o3|o3
          ·exact FQ.g16 _k20 5 u5 u1 u6 k4 k2 ut high.eq y0 o4 y2 q0 y1 q5 q1 y8 o3
          ·exact FQ.g16 _k20 6 u5 u1 u6 k4 k2 ut lm high.eq y0 o4 y2 q0 q5 q1 q9 o3
      ·exact False.elim (FQ.f3 _k2 4 u1 q7 q5 q6)
     ·exact False.elim (FQ.f6 _k4 3 u1 u6 high.w2 y5 q5 q2)
    ·exact FQ.g16 _k20 7 u5 u3 k4 k2 ut ie lm high.eq y0 o4 y2 q4 q0 q7 y5 y1
    ·exact FQ.g16 _k20 8 u5 u1 k4 k2 ut ie lm high.eq y0 o4 y2 q4 q0 q7 y5 y1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 y0 with q4|⟨q4,y4,y9⟩|q4
   ·exact FQ.g16 _k20 9 u5 u1 u6 u3 k4 k5 k2 x9 x6 av la high.eq y0 o4 y2 q4
   ·exact FQ.g16 _k20 10 u1 u6 k4 k5 k2 x9 ut uv av high.eq high.w2 y0 o4 y2 q4 y4
   ·exact FQ.g16 _k20 11 u5 u1 k4 k2 x8 ut uv av ie lm high.eq high.w2 y0 o4 y2 q4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k20 12 u5 u1 u6 k4 k5 k2 x9 x6 av ie la high.eq high.w2 y0 o4 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x262tr2
section ProofsLocalPay71PriceProofG25663x142
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F661_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def jA:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)
def jB:=m 4 (a (s v3 v4) v7)
def jC:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def jD:=s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 15 v6)) (m 42 v0)
def jE:=a (a (a (a (a (a (a (m 21223826706 (s v0 v1)) (m 24838620075 v1)) (m (-22008419001) v2)) (m 3917844281 v3)) (m 14641846895 (s v4 v5))) (m (-18559675175) v6)) (m (-3201514070) (s v7 v5))) (m 508032173 v8)
def jF:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def jG:=a (a jA (k 21)) (m 15 v14)
def jH:=a (a jA (k 31)) (m 15 v14)
def jI:=m 2 (k 256)
def jJ:=s (a (m 3 v6) v2) (m 2 v0)
def jK:=m 4 (a (s v4 v7) v5)
def jL:=m 3 (k 256)
def jM:=m 6 (k 256)
def jN:=s (m 8 v3) (m 4 v7)
def jO:=m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def jP:=m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def jQ:=s v10 (m 2 v5)
def jR:=m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)
def jS:=m 4 (a (s v0 v1) v2)
def jT:=m (-2) (k 256)
def jU:=m 2 (k 85)
def jV:=s v4 v6
def jW:=m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v7))
def jX:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def jY:=m (-6) (k 256)
def jZ:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def l0:=m 2 v11
def l1:=m 2 (a (k 85) z1)
def fc:=L (k 2) v0
def dI:=L v0 z0
def hB:=L jI v0
def ie:=E v0 (k 256)
def e9:=L (k 256) v0
def fl:=L (m 4 v0) v1
def j6:=L v1 (k 256)
def ja:=L v1 jI
def jh:=L v1 jL
def jq:=L (k 2) v1
def gL:=L (s v1 (m 2 v0)) (m 4 z0)
def d:=L z0 v0
def h5:=L (m 4 (a (k 87) z1)) (s v1 (m 2 v0))
def hf:=L v1 z0
def hm:=L v0 (a z1 (s v0 v1))
def ht:=L (s v0 v1) (m 2 z0)
def hu:=L (a (s v0 (m 2 v1)) z1) v2
def hv:=L v2 (s v0 (m 2 v1))
def hz:=L jI jS
def hA:=L jS (k 256)
def gn:=E jS jI
def go:=L jL jS
def hE:=E v1 (s (a (m 2 v0) v2) v3)
def hG:=E (m 4 (a (s v4 v3) v1)) jM
def hK:=L (k 3) v2
def hO:=L (a (k 213) z1) v4
def hT:=L v3 (k 172)
def cs:=L v0 z1
def i4:=L (k 256) v1
def i7:=E v2 (s (a (m 2 v1) v3) v4)
def ig:=E (m 4 (a (s v5 v4) v2)) jL
def io:=E v3 z1
def iw:=L (k 4) (s (m 2 v5) v2)
def iD:=L (s v4 v0) (m 2 (k 115))
def cT:=L (a v1 v0) z1
def h:=L z0 v2
def dn:=L (k 256) v3
def iM:=L (a v1 v0) v4
def iN:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def iO:=L v5 (k 170)
def b:=L z0 v1
def cU:=L (a v2 v1) z1
def iP:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def iQ:=L (s v4 v0) jU
def iR:=L (k 3) v5
def iS:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def iT:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def iU:=E v4 z1
def gG:=E v5 z1
def iV:=L (s v1 v2) v1
def iW:=L (a v4 v0) v5
def iX:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def iY:=L l1 (s v6 v5)
def iZ:=L (m 2 (a z1 z1)) (s v1 v2)
def j0:=L v6 (k 172)
def j1:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def j2:=E v6 (s (a (m 2 v3) v2) v4)
def j3:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def j4:=L v4 (k 170)
def j5:=L (a v1 v2) z1
def j7:=E v4 (s (a (m 2 v3) v5) v6)
def j8:=L v4 (s (a (m 2 v6) v1) (m 4 v2))
def gH:=L (s v6 v0) jU
def fm:=E v2 z1
def cD:=L z0 v3
def fo:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fp:=L (s (m 2 v5) (m 2 v2)) v6
def fq:=L v5 (a v7 v2)
def j9:=E jK (k 256)
def fr:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def jb:=E jK jI
def jc:=L jL jK
def fs:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def ea:=L (k 256) v6
def gI:=L (a v7 z1) v5
def ft:=E v5 (s (a (m 2 v6) v2) v7)
def jd:=E jK (m 0 (k 256))
def je:=E jK (m 1 (k 256))
def jf:=E jK (m 5 (k 256))
def jg:=L v4 (k 165)
def ji:=L (a (a (s (s (s (m 8 v0) (m 4 v1)) (k 34)) (m 31 v2)) v3) v4) v5
def jj:=E v1 (s (a (m 2 v6) v3) v7)
def jk:=L (m 5 v1) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v2)) (k 2))
def gJ:=E v6 (k 256)
def jl:=E (m 4 (a (s v0 v7) v1)) jM
def jm:=L (s v7 v4) jU
def jn:=L (a (k 170) z1) v7
def jo:=L v5 (k 286)
def bg:=L v2 z0
def jp:=L (a v1 v0) v2
def jr:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def js:=E v6 (s (a (m 2 v4) v5) v3)
def gK:=E v4 (k 256)
def jt:=E (m 4 (a (s v7 v3) v6)) jM
def ju:=L v7 (k 212)
def jv:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def jw:=E v5 (s (a (m 2 v2) v3) v1)
def jx:=E v2 (k 256)
def jy:=E (m 4 (a (s v6 v1) v5)) jM
def jz:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def gM:=L v7 z0
def gN:=L v6 (k 213)
def J:=L z0 v4
def gO:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def gP:=L (k 256) v7
def gQ:=E v6 (s (a (m 2 v7) v3) v8)
def gR:=E (m 4 (a (s v5 v8) v6)) jL
def gS:=L (s v8 v0) (m 2 (k 114))
def gT:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def gU:=L (a v3 v0) v7
def gV:=E v5 (s (a (m 2 v6) v1) v8)
def gW:=E (m 4 (a (s v4 v8) v5)) jL
def gX:=L v8 (k 230)
def gY:=L (m 2 (a (k 114) z1)) (s v8 v7)
def gZ:=L v1 (a z1 (s v1 v2))
def h0:=L (a v3 v0) v4
def h1:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def h2:=E v7 (s (a (m 2 v6) v1) v5)
def h3:=E (m 4 (a (s v8 v5) v7)) jM
def h4:=L l1 (s v5 v4)
def gd:=L v8 (k 213)
def h6:=L (s v1 v2) (m 2 z1)
def h7:=E v3 (s (a (m 2 v4) v5) v6)
def h8:=E (m 4 (a (s v7 v6) v3)) jM
def h9:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def ha:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def hb:=L v8 (k 798)
def hc:=E v2 (s (a (m 2 v3) v4) v5)
def hd:=E v3 (k 256)
def he:=E (m 4 (a (s v6 v5) v2)) jM
def hg:=L (s (a (a (s (m 5 (a (a (s (m 8 v6) (m 4 v2)) v4) v0)) (m 4 v7)) (m 10 v1)) (m 48 v8)) (k 28)) v9
def hh:=L (s v5 v0) jU
def hi:=L v9 (k 286)
def hj:=L (a z0 z1) v8
def hk:=L v7 (k 355)
def hl:=L (a (k 212) z1) v6
def gf:=L (a v2 v0) v3
def gg:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def gh:=E v7 (s (a (m 2 v5) v6) v4)
def gi:=E v5 (k 256)
def gj:=E (m 4 (a (s v8 v4) v7)) jM
def gk:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def hn:=L (s v4 v3) jU
def bS:=L (a (k 170) z1) v4
def ho:=L v9 (k 355)
def hp:=L v10 (k 271)
def hq:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def hr:=L v10 (k 304)
def hs:=L v9 (k 340)
def i:=T (a (a (a (a (a jE (m 454983511 v9)) (m 677250827 v10)) (m 100 v11)) (m 776815704 v12)) (m 800378499 v13)) z0
def c:=L z0 v8
def o:=L z0 v11
def V:=L z0 v9
def w:=L z0 v10
def b6:=L z0 v5
def dJ:=L (a v6 v5) (a v4 v0)
def W:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def q:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dd:=L z0 (a (a v3 v7) v0)
def gl:=E (a (s v3 v4) v7) z0
def e:=L z0 v12
def b0:=L z0 v13
def b3:=L (k 256) v11
def bW:=L (m 0 (k 256)) v13
def j:=L (n (k 256)) v12
def l:=L (m 2 v5) v10
def bq:=L (a v2 v5) z1
def dK:=L v5 (a v3 v0)
def b4:=L (a (a v6 v0) v2) z1
def fd:=L (m 2 v2) (a v3 v0)
def gm:=L jB (n (k 256))
def hw:=L jT v13
def hx:=L jB jT
def hy:=L (a jY (m 1 jB)) v13
def g:=L z0 v6
def cN:=L z0 v14
def dL:=L (a (a (s (s jN (k 34)) (m 31 v0)) v14) v6) v9
def r:=E jB (k 256)
def cn:=L (s (a (a (s (m 5 (a (a jN v14) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def D:=L (m (-3) (k 256)) v13
def b7:=L (a v0 v2) z1
def de:=L (a v2 (m 3 v5)) v14
def bF:=L (s (a (s (m 5 (a (a jN v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bB:=L v6 z1
def b1:=L v14 (a (a (m 2 v4) v0) z1)
def dM:=L v3 (s v14 (m 2 v7))
def t:=L v10 z0
def dN:=L (s jC (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bI:=L v14 z1
def dO:=L z0 (a jG jZ)
def dP:=L z0 (a jG jW)
def cz:=L z0 (a jG jX)
def cO:=L (a v4 (m 2 v7)) (m 2 v14)
def cA:=L z0 (a jG jR)
def dQ:=L z0 (a (m 6 jG) jO)
def fe:=L z0 (a (m 12 jG) jP)
def bG:=L v7 (a v4 v0)
def bJ:=L (s jC (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def dR:=L z0 (a jH jZ)
def co:=L v6 z0
def dS:=L z0 (a jH jX)
def dT:=L z0 (a jH jR)
def dU:=L z0 (a (m 6 jH) jO)
def dV:=L z0 (a (m 12 jH) jP)
def df:=L v14 (m 2 v4)
def cp:=L v6 v4
def dW:=L (s jC (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def bX:=L (s jC (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def hC:=L z0 (a jH jW)
def bY:=L (s jC (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def ch:=E jB jI
def bz:=L jY v13
def ci:=L jL jB
def f:=T (a (a (a (a (a (a (a jE (m 30000005000 v6)) (m 454983511 v9)) (m 677250827 v10)) (m (-7909527807) v11)) (m 100 v12)) (m 776815704 v13)) (m 800378499 v14)) z0
def M:=L (n (k 256)) v13
def hD:=L (n v0) v3
def b2:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bZ:=L (s v11 (k 256)) v8
def N:=L (a v0 v2) v6
def dg:=L (s l0 v0) v4
def gp:=L (a jY (m 1 jB)) v14
def bC:=L v5 z1
def b8:=L jY v14
def dX:=L jI v11
def cq:=E v8 v11
def dh:=E v11 jL
def di:=L l0 (m 3 v8)
def ff:=L (m 4 (k 256)) v11
def fg:=L (m 4 (k 256)) v8
def hF:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dY:=L v11 v4
def dZ:=L (a (k 256) v6) v4
def hH:=L jI jB
def ca:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def U:=E v11 (k 256)
def hI:=L (m 4 (k 256)) v13
def gq:=L jM v14
def dj:=E jB jL
def cB:=L (m (-4) (k 256)) v14
def hJ:=L (a (k 230) z1) v4
def bf:=L v5 z0
def hL:=L jV (m 2 (k 115))
def gr:=L (m 2 (a (k 115) z1)) jV
def cP:=E jB (m 5 (k 256))
def cb:=L (m 0 (k 256)) v14
def gs:=L (m 2 (a (k 89) z1)) jV
def hM:=L (m 4 (a z0 z1)) jQ
def b9:=L (a v2 (m 3 v5)) v15
def hN:=L jB z0
def dk:=L (a l0 v15) (a v7 v4)
def bA:=L z0 v15
def bj:=L (a (a (s (s jN (k 34)) (m 31 v0)) v15) v6) v9
def fh:=L v7 v4
def hP:=L (m 5 (k 256)) jB
def cj:=L (m 7 (k 256)) jB
def e0:=L (s (m 4 v11) (m 2 (a v4 v0))) v15
def hQ:=L v15 (k 256)
def e1:=L jI v13
def hR:=L v15 jI
def hS:=L v15 (s (m 4 v11) (k 256))
def hU:=L (m 2 v5) (a v4 v0)
def hV:=L (m 2 v2) v4
def hW:=L (s v15 (k 256)) v13
def hX:=L (a jT (m 2 v15)) v14
def cr:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def hY:=L (a v4 z1) v7
def x:=E v7 (s (a l0 v15) v4)
def gu:=E v15 z1
def fi:=L (k 2) v10
def e2:=L (k 3) v15
def hZ:=L v3 (k 141)
def e3:=L z1 v5
def i0:=L (a (k 141) z1) v3
def i1:=E jB (m 4 (k 256))
def bT:=L jT v14
def i2:=L jV (m 2 (k 89))
def i3:=L (a (k 165) z1) v3
def gv:=L v15 z1
def gw:=L (k 2) v15
def fj:=L jF jJ
def bl:=G (m 2 (s (m 3 v4) l0)) (a (m 3 (s v15 v0)) v6)
def ba:=E jB jM
def bm:=L (s (a (a (s (m 5 (a (a jN v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bb:=L (m (-3) (k 256)) v14
def bU:=L jV jU
def gx:=L jQ (m 4 (k 86))
def i5:=L v9 (k 322)
def i6:=L (a (k 322) z1) v9
def dl:=L v3 (k 213)
def ct:=L (a (k 213) z1) v3
def gy:=L jQ (m 4 (k 87))
def i8:=L v15 z0
def i9:=L (a z0 z1) v15
def gz:=L (a z0 z1) v0
def ia:=L (a (k 212) z1) v3
def gA:=L (m 4 (a (k 87) z1)) jQ
def ib:=L (a (k 286) z1) v9
def cQ:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def bL:=L l1 jV
def ic:=L v9 (k 304)
def ih:=L (a (k 304) z1) v9
def gB:=L (a (k 172) z1) v4
def ii:=L jV (m 2 (k 86))
def ij:=L (m 2 (a (k 86) z1)) jV
def gC:=L jJ jF
def ik:=L (a (k 798) z1) v9
def cC:=L (s (s (s jD (k 31)) (m 15 v15)) (m 20 jF)) (m 2 v9)
def cR:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def il:=L (s (s (s jD (k 21)) (m 15 v15)) (m 20 jF)) (m 2 v9)
def im:=L v9 (k 829)
def ip:=L (a (k 829) z1) v9
def iq:=L (s (s (s jD (k 21)) (m 15 v15)) (m 20 jJ)) (m 2 v9)
def e4:=L (s (s (s jD (k 31)) (m 15 v15)) (m 20 jJ)) (m 2 v9)
def e5:=L jF z0
def e6:=L (s (s (a (m 5 (a (a jN v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def bM:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ir:=L jQ (m 4 (k 215))
def it:=L (m 4 (a (k 215) z1)) jQ
def iu:=L v3 (k 277)
def iv:=E jB (m 7 (k 256))
def ix:=L (a (k 277) z1) v3
def fk:=L (k 2) jJ
def e7:=L (m 8 (k 256)) jB
def cS:=E v11 jI
def iy:=L jB (m 9 (k 256))
def iz:=E jB (m 10 (k 256))
def e8:=L (m 11 (k 256)) jB
def iA:=L jB (m 15 (k 256))
def iB:=E jB (m 16 (k 256))
def iC:=L (m 17 (k 256)) jB
def dm:=L (m 4 (s (s (a v15 l0) v7) v4)) v16
def iE:=L v16 (k 256)
def iF:=L v16 jI
def iG:=L v16 jL
def gD:=L (s v16 (k 256)) v13
def iH:=L (a jT (m 2 v16)) v14
def iI:=L v15 (a z1 (s v15 v16))
def iJ:=L (s v15 v16) (m 2 z0)
def gE:=L (s v15 v16) v15
def gF:=L (m 2 (a z0 z1)) (s v15 v16)
def iK:=L v10 (k 347)
def iL:=L (a (k 347) z1) v10
def y:Int:=2032128692
def z:Int:=3107262816
def A:Int:=3201513996
def B:Int:=400
def I:Int:=14459173476
def b5:Int:=909967022
def bc:Int:=1200
def bd:Int:=9321788448
def be:Int:=9604541988
def bh:Int:=1819934044
def bi:Int:=9099670220
def bk:Int:=22880665650
def bn:=-13017514501
def bo:Int:=20171662342
def bp:Int:=6096386076
def br:Int:=15536314080
def bs:Int:=16007569980
def bt:Int:=2000
def bu:Int:=2709003308
def bv:Int:=43377520428
def bw:Int:=10160643460
def bx:Int:=454983511
def bD:Int:=2729901066
def bE:Int:=45761331300
def bH:Int:=9099752164
def bK:Int:=165761427304
def bN:Int:=1142683217
def bO:Int:=13545016540
def bP:Int:=2485183859
def bQ:Int:=31768877649
def bR:Int:=8127009924
def bV:Int:=2031752481
def cc:=-65087572505
def cd:Int:=28477433404
def ce:Int:=48657085713
def cf:Int:=5459802132
def cg:Int:=72295867380
def ck:Int:=102716198108
def cl:Int:=677250827
def cm:Int:=68641996950
def cu:Int:=27561990860
def cv:Int:=4549835110
def cw:Int:=60514987026
def cx:Int:=88033676004
def cy:Int:=9362650420
def cE:Int:=1016064346
def cF:Int:=1553631408
def cG:Int:=1600756998
def cH:Int:=18199340440
def cI:Int:=20720178413
def cJ:Int:=4528937352
def cK:Int:=4660894224
def cL:Int:=55776444064
def cM:Int:=71854953832
def cV:Int:=11753532843
def cW:Int:=137283993900
def cX:Int:=175012065488
def cY:Int:=18643576896
def cZ:Int:=27299010660
def d0:Int:=3048193038
def d1:Int:=33442293057
def d2:Int:=4063504962
def d3:Int:=41440356826
def d4:Int:=4549824867
def d5:Int:=46965297912
def d6:Int:=4802270994
def d7:Int:=5418006616
def d8:Int:=7229586738
def d9:Int:=76268885500
def da:Int:=78295744276
def db:Int:=83075454724
def dc:Int:=89492541804
def dp:=-165761427304
def dq:=-39052543503
def dr:Int:=100858311710
def ds:Int:=114403328250
def dt:Int:=116327939796
def du:Int:=121029974052
def dv:Int:=13017514501
def dw:Int:=13649505330
def dx:Int:=137283957900
def dy:Int:=19209083976
def dz:Int:=228806596500
def dA:Int:=228806656500
def dB:Int:=28087951260
def dC:Int:=32618964288
def dD:Int:=36703456596
def dE:Int:=4064257384
def dF:Int:=45498555960
def dG:Int:=50316641932
def dH:Int:=82824681628
def eb:=-12975718985
def ec:=-143192659511
def ed:=-6096386076
def ee:=-78105087006
def ef:Int:=10809011922
def eg:Int:=108122637556
def eh:Int:=10844380107
def ei:Int:=114403298250
def ej:Int:=12192772152
def ek:Int:=12907336496
def el:Int:=13518015230
def em:Int:=1354501654
def en:Int:=137021095644
def eo:Int:=139114878988
def ep:Int:=140776150856
def er:Int:=14238716702
def es:Int:=1524096519
def et:Int:=159050908236
def eu:Int:=165235466904
def ev:Int:=173332298468
def ew:Int:=19589221405
def ey:Int:=20671493145
def ez:Int:=22353415612
def eA:Int:=2330447112
def eB:Int:=23482648956
def eC:Int:=2401135497
def eD:Int:=24682270713
def eE:Int:=27299256492
def eF:Int:=275898442092
def eG:Int:=29957941713
def eH:Int:=303181899460
def eI:Int:=34179890976
def eJ:Int:=35216653956
def eK:Int:=3639868088
def eL:Int:=38134442750
def eM:Int:=38988823030
def eN:Int:=39052543503
def eO:Int:=41832333048
def eP:Int:=4207951260
def eQ:Int:=44746270902
def eR:Int:=4549958026
def eS:Int:=46608942240
def eT:Int:=48022709940
def eU:Int:=48987419640
def eV:Int:=5080321730
def eW:Int:=54598512984
def eX:Int:=55737155095
def eY:Int:=58163969898
def eZ:Int:=61232595848
def f0:Int:=6214525632
def f1:Int:=6403027992
def f2:Int:=6772508270
def f3:Int:=7021987815
def f4:Int:=70332172124
def f5:Int:=7279736176
def f6:Int:=72798263144
def f7:Int:=8003784990
def f8:Int:=8050344112
def f9:Int:=82685972580
def fa:Int:=844514835
def fb:Int:=86755040856
def fu:=-10160643460
def fv:=-130175145010
def fw:=-19652489749
def fx:=-22117184721
def fy:=-43497889823
def fz:Int:=0xfc7d8adb4c
def fA:Int:=115673387808
def fB:Int:=117178661644
def fC:Int:=117449025117
def fD:Int:=121927721520
def fE:Int:=1309777815060
def fF:Int:=137809954300
def fG:Int:=144591734760
def fH:Int:=150191294396
def fI:Int:=152409651900
def fJ:Int:=162540198480
def fK:Int:=165371945160
def fL:Int:=1653719451600
def fM:Int:=176067352008
def fN:Int:=183492941928
def fO:Int:=186435768960
def fP:Int:=1880507697390
def fQ:Int:=192090839760
def fR:Int:=1974581657040
def fS:Int:=203175248100
def fT:Int:=2067149314500
def fU:Int:=221888285762
def fV:Int:=233044711200
def fW:Int:=233383459500
def fX:Int:=240113549700
def fY:Int:=2468227071300
def fZ:Int:=251687322150
def g0:Int:=264504607292
def g1:Int:=268477625412
def g2:Int:=311910584240
def g3:Int:=318299138304
def g4:Int:=3346586643840
def g5:Int:=3696662447670
def g6:Int:=394093222595
def g7:Int:=561759025200
def g8:Int:=562932386105
def g9:Int:=702198781500
def ga:Int:=723939268345
def gb:Int:=867550408560
def gc:Int:=969523172932
@[reducible] def c0:List FQ.C:=[p [fc,dI] [1,1],p [dI,fc] [1,1],p [hB,ie] [1,1]]
@[reducible] def c1:List FQ.C:=[p [e9,fl,j6] [4,1,1],p [e9,fl,ja] [4,1,1],p [e9,fl,jh] [4,1,1],p [dI,jq,gL] [2,1,1],p [d,h5,hf] [2,1,1],p [hm,fc,ht] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [hu,hv] [1,1],p [hz,hA] [1,1],p [gn,go] [1,1],p [go,gn] [1,1]]
@[reducible] def c3:List FQ.C:=[p [e9,hE,hG,hK,hO,hT] [8,-4,1,4,4,8]]
@[reducible] def c4:List FQ.C:=[p [cs,i4,i7,ig,io,iw,iD] [10,12,-6,1,-6,2,10],p [d,cT,h,dn,iM,iN,iO] [3,2,3,4,1,1,6],p [cs,b,cU,dn,iP,iQ,iR] [5,3,3,4,1,6,3],p [cs,b,iS,iT,iU,gG] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [d,iV,dn,iW,iX,iY,iZ,j0] [3,3,4,3,1,2,3,8],p [d,cT,h,dn,j1,j2,j3,j4] [3,3,5,6,1,-1,1,9],p [cs,j5,dn,j7,j8,gH,fm,gG] [3,1,2,-1,1,3,-5,-1]]
@[reducible] def c6:List FQ.C:=[p [d,b,cU,cD,fo,fp,fq,j9,fr] [1,51,43,2,2,1,4,-1,1],p [d,b,cU,cD,fo,fp,fq,jb,fr] [1,51,43,2,2,1,4,-1,1],p [d,b,cU,cD,fo,fp,fq,jc,fr] [1,51,43,2,2,1,4,1,1],p [d,cT,h,cD,fs,ea,gI,ft,jd] [14,6,1,2,2,2,5,-1,1],p [d,cT,h,cD,fs,ea,gI,ft,je] [14,6,1,2,2,2,5,-1,1],p [d,cT,h,cD,fs,ea,ft,jf,jg] [56,24,4,8,8,8,-4,-1,20],p [ji,jj,jk,gJ,jl,jm,jn,jo,bg] [5,5,11,54,-10,27,28,5,210],p [d,cT,jp,jr,js,gK,jt,ju] [12,8,4,4,12,8,-3,12],p [cs,jv,jw,jx,jy,jz,gM,gN] [14,4,12,8,-3,6,6,12]]
@[reducible] def c7:List FQ.C:=[p [cs,b,cU,cD,J,gO,gP,gQ,gR,gS] [10,14,6,6,2,2,12,-6,1,10],p [d,b,h,gT,ea,gU,gV,gW,gX,gY] [14,6,2,2,12,6,-6,1,16,6],p [d,gZ,h0,h1,h2,gJ,h3,h4,gd,h6] [3,1,3,1,4,4,-1,2,4,1],p [cs,b,cU,h7,gK,h8,h9,ha,gH,hb] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c8:List FQ.C:=[p [cs,b,hc,hd,he,hg,hh,hi,hj,hk,hl] [20,40,20,40,15,4,40,4,192,16,220]]
@[reducible] def c9:List FQ.C:=[p [d,b,gf,gg,gh,gi,gj,gk,hn,bS,ho,hp] [21,30,21,55,180,140,-30,3,49,19,12,3],p [d,b,gf,gg,gh,hq,gi,gj,gk,hr,hs,gd] [292,80,292,92,316,80,584,-139,8,8,32,236]]
@[reducible] def c10:List FQ.C:=[p [i,c,d,b,o,V,w,b6,dJ,W,q,dd,gl,e,b0] [2,cE,13097973359,d8,200,b5,em,7769670297,15110931349,7769702299,er,32002,-7835656560,cF,cG],p [i,c,d,b,V,w,b6,dJ,W,q,dd,gl,e,b3,bW] [2,cE,13097973359,d8,b5,em,7769670297,15110931349,7769702299,er,32002,-7835656560,cF,200,cG],p [i,c,j,d,b,o,V,l,bq,dK,b4,fd,dd,gm,hw] [4,y,z,84895242820,I,B,bh,bu,12508919288,27834405396,74238700700,643028008,bE,14641846895,A],p [i,c,j,d,b,V,l,bq,dK,b4,fd,dd,gm,b3,bW] [4,y,z,84895242820,I,bh,bu,12508919288,27834405396,74238700700,643028008,bE,14641846895,B,A],p [i,c,j,d,b,o,V,l,bq,dK,b4,fd,dd,hx,hy] [4,y,z,84895242820,I,B,bh,bu,12508919288,27834405396,74238700700,643028008,bE,11440332899,A]]
@[reducible] def c11:List FQ.C:=[p [i,c,j,g,h,J,cN,b,o,dL,b4,W,q,r,cn,D] [4,y,z,33453844630,fC,8151170377,cJ,I,B,bN,fa,19494411515,dH,eb,cl,A],p [i,c,j,g,h,J,cN,b,dL,b4,W,q,r,cn,b3,bW] [4,y,z,33453844630,fC,8151170377,cJ,I,bN,fa,19494411515,dH,eb,cl,B,A],p [i,c,j,g,h,b7,cN,b,o,de,W,q,r,bF,cn,D] [12,bp,bd,97142469742,g6,eG,7035488470,bv,bc,20263522190,dB,eF,fy,bN,bV,be],p [i,c,j,g,h,b7,cN,b,de,W,q,r,bF,cn,b3,bW] [12,bp,bd,97142469742,g6,eG,7035488470,bv,20263522190,dB,eF,fy,bN,bV,bc,be],p [i,c,j,bB,d,b,o,b1,w,b6,b4,W,r,bF,dM,D] [3,es,eA,f8,eP,eh,300,eO,bV,f3,eD,ey,fw,bx,ce,eC],p [i,c,j,bB,d,b,b1,w,b6,b4,W,r,bF,dM,b3,bW] [3,es,eA,f8,eP,eh,eO,bV,f3,eD,ey,fw,bx,ce,300,eC],p [i,c,j,g,h,b7,J,b,o,l,q,r,t,dN,D,bI] [4,y,z,13386589134,59917974948,81944,cu,I,B,bk,db,bn,bo,b5,A,bi],p [i,c,j,g,h,J,b,o,b1,l,b4,q,r,t,D,dO] [4,y,z,63434857288,69017645168,cy,I,B,bi,bk,bH,db,bn,bo,A,b5],p [i,c,j,g,h,b,o,b1,w,b6,W,q,r,D,dP,cz] [20,bw,br,90996612500,211221745380,cg,bt,90997111920,bO,137810773740,183308715120,142386347580,cc,bs,2274938041,2274897069],p [i,c,j,g,h,b7,J,b,o,l,q,r,t,cO,D,cA] [4,y,z,27036094464,dC,bH,13912485530,I,B,bk,cL,bn,bo,dw,A,b5],p [i,c,j,g,h,b7,b,o,b1,w,b6,W,q,r,D,dQ] [12,bp,bd,90996894212,208630816704,eE,bv,bc,cH,bR,dB,f9,140030321532,dq,be,bx],p [i,c,j,g,h,b7,J,b,o,b1,l,q,r,t,D,fe] [24,ej,cY,53020524144,159315104848,eW,fK,fb,2400,cH,cW,316459323944,ee,du,dy,bx],p [i,c,j,g,h,b7,b,b1,l,W,q,r,t,dN,b3,bW] [4,y,z,22749239554,87742946008,bH,I,bi,el,cy,db,bn,ef,b5,B,A],p [i,c,j,g,J,b,o,l,q,bG,r,t,bJ,D,dR,bI] [20,bw,br,121880229745,137810773740,cg,bt,ds,265582438680,149794015500,cc,dr,10243,bs,d4,dF],p [i,c,j,g,b7,J,b,o,b1,l,q,bG,r,t,D,dO] [4,y,z,19826282540,bH,cy,I,B,bi,bk,48566632140,34508822584,bn,bo,A,b5],p [i,c,j,J,b,o,b1,l,W,q,r,t,D,co,dP,cz] [20,bw,br,105610872690,cg,bt,90997111920,36705485820,77697842430,142386347580,cc,23160469280,bs,14614260190,2274938041,2274897069]]
@[reducible] def c12:List FQ.C:=[p [i,c,j,h,b7,J,b,o,l,q,r,t,bJ,D,co,cA] [4,y,z,5319953628,81944,36661661080,I,B,bk,46676773844,bn,bo,bx,A,2537833751,bx],p [i,c,j,g,h,b7,J,b,o,b1,l,q,r,t,D,dQ] [12,bp,bd,8310921632,43258871544,eE,f9,bv,bc,cH,cm,140030321532,dq,cw,be,bx],p [i,c,j,h,J,b,o,l,q,r,t,bJ,D,co,dS,bI] [20,bw,br,26598538980,228807271080,cg,bt,ds,fW,cc,dr,10243,bs,1315246775,d4,dF],p [i,c,j,g,h,b7,J,b,o,b1,l,q,r,t,D,dO] [4,y,z,54335105124,69017645168,bH,cy,I,B,bi,bk,db,bn,bo,A,b5],p [i,c,j,b7,J,b,o,b1,l,q,r,t,D,co,dP,cz] [100,50803217300,77681570400,155395684860,761147890740,361479336900,10000,299589874740,572016641250,0xee1f0c2b24,-325437862525,504291558550,80037849900,150769143380,3604905962,19144269588],p [i,c,j,b7,J,b,o,l,q,bG,r,t,bJ,D,co,dT] [4,y,z,81944,36661661080,I,B,bk,44016797030,2659976814,bn,bo,bx,A,5197810565,bx],p [i,c,j,J,b,o,l,W,q,r,t,bJ,D,co,dU,bI] [260,132088364980,201972083040,2874395535390,939846275940,26000,1478140775940,9102491310,2851991978820,-846138442565,1302055560920,eR,208098409740,121741338440,9099649734,500484730140],p [i,c,j,h,J,b,o,l,q,r,t,bJ,D,co,dV,bI] [40,20321286920,31072628160,53197077960,431615542920,fG,4000,dA,466766919000,fv,201716623420,1299970448,32015139960,9130243360,649974981,64998112680],p [i,c,j,h,b7,J,b,o,b1,l,q,r,t,D,co,cz] [4,y,z,14419623848,bH,cu,I,B,bi,bk,46676773844,bn,bo,A,262916196,b5],p [i,c,j,g,b,o,l,W,q,bG,r,t,bJ,D,df,dR] [20,bw,br,121880229745,cg,bt,67589666430,46813661820,218768776860,196607677320,cc,54044649890,10243,bs,dF,d4],p [i,c,j,g,h,b,o,w,b6,W,q,r,bJ,D,df,dS] [20,bw,br,136494912385,302218857300,cg,bt,bO,46813661820,137810159160,fW,cc,10243,bs,dF,d4],p [i,c,j,h,b,o,w,b6,W,q,bG,r,bJ,D,df,dT] [40,20321286920,31072628160,103956313730,fG,4000,27090033080,275620318320,366616815660,125529721225,341237197775,fv,4549845353,32015139960,614580,d4],p [i,c,j,g,h,b,o,w,b6,W,q,r,bJ,D,df,dU] [260,132088364980,201972083040,1751684736670,3746852150220,939846275940,26000,176085215020,790570598340,1882528566420,2851991978820,-846138442565,eR,208098409740,500484730140,9099649734],p [i,c,j,g,h,J,b,o,l,q,r,t,cO,D,df,dV] [24,ej,cY,16621351600,31918246776,147172358888,fb,2400,cW,280060151400,ee,du,18199586272,dy,eW,bx],p [i,c,j,bB,d,h,b,b1,w,b6,W,q,r,bJ,b3,bW] [4,y,z,13649441326,9099588276,24045172524,I,cZ,bu,bE,bE,10278092964,bn,b5,B,A],p [i,c,j,h,J,b,o,cp,l,b4,q,r,t,cO,dW,D] [4,y,z,dC,9099816168,I,B,4812669362,bk,bH,cL,bn,bo,dw,b5,A]]
@[reducible] def c13:List FQ.C:=[p [i,c,j,h,J,b,cp,l,b4,q,r,t,cO,dW,b3,bW] [4,y,z,dC,9099816168,I,4812669362,bk,bH,cL,bn,bo,dw,b5,B,A],p [i,c,j,g,h,J,b,o,l,q,r,t,bX,D,dR,bI] [40,20321286920,31072628160,543349361145,599176676580,275621547480,fG,4000,dA,830753318080,fv,201716623420,10243,32015139960,9099659977,90997419210],p [i,c,j,g,b,o,b1,w,b6,b4,W,q,bG,r,D,cz] [4,y,z,1627024044,I,B,bi,bu,cy,bH,cu,11904971060,34771802784,bn,A,b5],p [i,c,j,g,b,o,w,b6,b4,W,q,bG,r,bX,D,cA] [44,ez,eI,81594956024,et,4400,29799036388,102989154620,f6,eH,144604186990,441637687054,ec,bD,eJ,f5],p [i,c,j,g,b,o,b1,w,b6,b4,W,q,bG,r,D,dQ] [12,bp,bd,13980742352,bv,bc,cH,bR,dB,eE,f9,35714913180,104315408352,dq,be,bx],p [i,c,j,g,b,o,b1,w,b6,b4,W,q,bG,r,D,fe] [24,ej,cY,27961484704,fb,2400,cH,16254019848,56175902520,eW,fK,71429826360,245029497584,ee,dy,bx],p [i,c,j,h,J,b,o,cp,l,q,r,t,D,hC,dS,bI] [20,bw,br,26598538980,227492280380,cg,bt,1314990700,ds,fW,cc,dr,bs,10243,d4,dF],p [i,c,j,g,b,o,b1,l,b4,W,q,bG,r,t,D,dO] [4,y,z,28926034704,I,B,bi,el,bH,cy,39203981720,43871473004,bn,ef,A,b5],p [i,c,j,h,b7,J,b,o,b1,l,b4,q,r,t,D,cz] [4,y,z,14419623848,8836835968,cu,I,B,bi,bk,262916196,46676773844,bn,bo,A,b5],p [i,c,j,g,b7,J,b,o,l,q,bG,r,t,bX,D,cA] [44,ez,eI,8796692880,f6,eH,et,4400,fZ,447786086450,138455787594,ec,fU,bD,eJ,f5],p [i,c,j,h,b7,J,b,o,b1,l,q,bG,r,t,D,dQ] [12,bp,bd,26637028280,eE,f9,bv,bc,cH,cm,131719399900,8310921632,dq,cw,be,bx],p [i,c,j,g,h,J,b,o,b1,l,b4,q,r,t,D,fe] [24,ej,cY,107619037128,159315104848,fK,fb,2400,cH,cW,eW,316459323944,ee,du,dy,bx],p [i,c,j,g,b7,J,b,o,l,q,bG,r,t,bX,D,dT] [44,ez,eI,8796692880,f6,eH,et,4400,fZ,447786086450,138455787594,ec,fU,bD,eJ,f5],p [i,c,j,J,b,o,cp,l,W,q,r,t,bX,D,dU,bI] [500,254016086500,388407852000,5482564019830,1807396684500,50000,115119056320,2828578544420,31504661830,5470600088420,-1627189312625,2489953130920,eR,400189249500,18199319954,0xfe3e7359f0],p [i,c,j,g,h,J,b,o,l,q,r,t,bX,D,dV,bI] [520,264176729960,403944166080,102301812480,691562013480,5766998511720,1879692551880,52000,2974486534500,6067969947000,-1692276885130,2622316104460,9099793136,416196819480,9099659977,0xfe3e799a68],p [i,c,j,g,J,b,o,b1,l,b4,q,r,t,D,dP,cz] [100,50803217300,77681570400,4626541480,761147890740,361479336900,10000,299589874740,572016641250,155395684860,0xee1f0c2b24,-325437862525,504291558550,80037849900,3604905962,19144269588]]
@[reducible] def c14:List FQ.C:=[p [i,c,j,g,h,b7,J,b,o,l,q,r,t,bX,D,cA] [44,ez,eI,147252480474,276911575188,f6,eH,et,4400,fZ,586241874044,ec,fU,bD,eJ,f5],p [i,c,j,bB,d,b,b1,w,b6,b4,W,r,bF,bX,b3,bW] [300,fI,fV,ga,fP,fz,g5,fS,g9,fY,fT,-911012117785,13060293958,ce,30000,fX],p [i,c,j,g,h,J,b,o,l,q,r,t,bY,D,dR,bI] [60,30481930380,eS,815023606390,898764707580,413432730940,216887602140,6000,343209984750,1246129772260,-195262717515,302574935130,20486,eT,13649484844,136496282460],p [i,c,j,g,b,o,w,b6,b4,W,q,bG,r,bY,D,cA] [20,bw,br,37709048435,cg,bt,bO,46813252100,45498760820,fF,59524855300,219357365020,cc,1364950533,bs,3184884577],p [i,c,j,h,J,b,o,cp,l,q,r,t,bY,D,dS,bI] [60,30481930380,eS,79795616940,682476943570,216887602140,6000,3945484250,343209984750,700150378500,-195262717515,302574935130,20486,eT,13649484844,136496282460],p [i,c,j,g,h,b7,J,b,o,l,q,r,t,bY,D,cA] [20,bw,br,73757698335,163094821440,45498760820,fF,cg,bt,ds,278882220320,cc,dr,1364950533,bs,3184884577],p [i,c,j,g,h,b7,J,b,o,l,q,r,t,bY,D,dT] [20,bw,br,73757698335,163094821440,45498760820,fF,cg,bt,ds,278882220320,cc,dr,1364950533,bs,3184884577],p [i,c,j,J,b,o,cp,l,W,q,r,t,bY,D,dU,bI] [380,193052225740,295189967520,4208608268910,1373621480220,38000,118430197380,2153359660180,20303576570,4161296033620,-1236663877595,1896004345920,eR,304143829620,13649484844,864476455580],p [i,c,j,g,h,J,b,o,l,q,r,t,bY,D,dV,bI] [200,101606434600,155363140800,9597527240,265985389800,2288074759400,722958673800,20000,1144033282500,2333834595000,-650875725050,0xead43d092c,4549896568,160075699800,3412371211,454987608200],p [i,c,j,bB,d,b,b1,w,b6,b4,W,r,bF,bY,b3,bW] [240,fD,fO,g8,fE,gb,g4,fJ,g7,fR,fL,-761247751370,3960623738,ce,24000,fQ],p [i,c,j,g,h,J,b,o,dL,de,b4,W,q,ch,cn,bz] [4,y,z,26660438602,108391150413,14944576405,I,B,bN,cJ,fa,12701005487,dH,eb,cl,A],p [i,c,j,g,h,b7,J,b,o,de,W,q,ch,bF,cn,bz] [12,bp,bd,86589237037,380022245655,eG,10553232705,bv,bc,cZ,17534718555,eF,fy,bN,bV,be],p [i,c,j,bB,d,b,o,b1,w,b6,b4,W,ch,bF,dM,bz] [3,es,eA,f8,eP,eh,300,eO,bV,f3,eD,ey,fw,bx,ce,eC],p [i,c,j,g,h,b7,b,o,b1,l,W,q,ch,t,dN,bz] [4,y,z,22749239554,87742946008,bH,I,B,bi,el,cy,db,bn,ef,b5,A],p [i,c,j,bB,d,h,b,o,b1,w,b6,W,q,ch,bJ,bz] [4,y,z,13649441326,9099588276,24045172524,I,B,cZ,bu,bE,bE,10278092964,bn,b5,A],p [i,c,j,h,J,b,o,cp,l,b4,q,ch,t,cO,dW,bz] [4,y,z,dC,9099816168,I,B,4812669362,bk,bH,cL,bn,bo,dw,b5,A]]
@[reducible] def c15:List FQ.C:=[p [i,c,j,bB,d,b,o,b1,w,b6,b4,W,ch,bF,bX,bz] [300,fI,fV,ga,fP,fz,30000,g5,fS,g9,fY,fT,-911012117785,13060293958,ce,fX],p [i,c,j,bB,d,b,o,b1,w,b6,b4,W,ch,bF,bY,bz] [240,fD,fO,g8,fE,gb,24000,g4,fJ,g7,fR,fL,-761247751370,3960623738,ce,fQ],p [i,c,j,g,h,J,cN,b,o,dL,b4,W,q,ci,cn,bz] [4,y,z,33453844630,fC,8151170377,cJ,I,B,bN,fa,19494411515,dH,12975718985,cl,A],p [i,c,j,g,h,b7,cN,b,o,de,W,q,ci,bF,cn,bz] [12,bp,bd,97142469742,g6,eG,7035488470,bv,bc,20263522190,dB,eF,43497889823,bN,bV,be],p [i,c,j,bB,d,b,o,b1,w,b6,b4,W,ci,bF,dM,bz] [3,es,eA,f8,eP,eh,300,eO,bV,f3,eD,ey,19652489749,bx,ce,eC],p [i,c,j,g,h,b7,b,o,b1,l,W,q,ci,t,dN,bz] [4,y,z,22749239554,87742946008,bH,I,B,bi,el,cy,db,dv,ef,b5,A],p [i,c,j,bB,d,h,b,o,b1,w,b6,W,q,ci,bJ,bz] [4,y,z,13649441326,9099588276,24045172524,I,B,cZ,bu,bE,bE,10278092964,dv,b5,A],p [i,c,j,h,b7,J,b,o,cp,l,q,ci,t,cO,dW,bz] [4,y,z,dC,bH,64004,I,B,13912421526,bk,cL,dv,bo,dw,b5,A],p [i,c,j,bB,d,b,o,b1,w,b6,b4,W,ci,bF,bX,bz] [300,fI,fV,ga,fP,fz,30000,g5,fS,g9,fY,fT,911012117785,13060293958,ce,fX],p [i,c,j,bB,d,b,o,b1,w,b6,b4,W,ci,bF,bY,bz] [240,fD,fO,g8,fE,gb,24000,g4,fJ,g7,fR,fL,761247751370,3960623738,ce,fQ],p [f,M,d,hD,b,b2,e,V,w,bq,dK,bZ,b3,N,dg,gp] [1,776815704,14104465281,6247114184,3614793443,74,100,bx,cl,10568088880,872243945,508032173,15479170164,11440329825,11440332899,800378499],p [f,M,d,b,b2,e,V,bC,l,bq,bZ,b3,N,r,dg,b8] [12,bd,ep,cM,cd,bc,cf,eg,bR,ek,bp,242704907000,dx,bP,bK,be],p [f,M,d,b,b2,e,V,bC,l,bq,N,r,dg,dX,cq,b8] [12,bd,ep,cM,cd,bc,cf,eg,bR,ek,dx,bP,bK,242704907000,ed,be],p [f,M,d,b,b2,e,V,bC,l,bq,N,r,dg,dh,di,b8] [12,bd,ep,cM,cd,bc,cf,eg,bR,ek,dx,bP,bK,-240672778308,y,be],p [f,M,d,b,b2,e,V,bC,l,bq,N,r,dg,ff,fg,b8] [12,bd,ep,cM,cd,bc,cf,eg,bR,ek,dx,bP,bK,236608520924,bp,be],p [f,d,b,e,V,bC,l,bZ,b3,N,hF,dY,dZ,hH,b0,b8] [8,231948232040,43157063654,800,eK,80686649368,d7,dE,33198284332,119112485200,er,92410249404,13351129898,716330211,f0,f1]]
@[reducible] def c16:List FQ.C:=[p [f,c,g,d,J,b,b2,e,V,w,dJ,N,ca,U,hI,gq] [6,d0,62188328702,91080460378,er,d1,cV,600,bD,d2,cm,75095647198,bP,47457166842,cK,d6],p [f,c,M,d,b,b2,e,V,w,U,dj,cB,hJ,bf,bg,hL] [12,bp,bd,169253620260,cM,cd,bc,cf,bR,94914333684,bP,be,303045385204,cW,fH,dx],p [f,c,M,g,d,b,b2,e,V,w,U,dj,cB,bf,bg,gr] [12,bp,bd,303045385204,169253620260,cM,cd,bc,cf,bR,94914333684,bP,be,cW,fH,bK],p [f,c,M,g,d,b,b2,e,V,N,U,cP,cb,gs,bf,hM] [12,bp,bd,152854090808,319444914656,cM,cd,bc,cf,fH,94914333684,bP,be,bK,du,bR]]
@[reducible] def c17:List FQ.C:=[p [f,M,g,d,h,b,b2,e,V,w,b6,b9,bZ,b3,hN,dk,gp] [20,br,dz,dt,136457839716,cX,ck,bt,bi,bO,g1,bK,bw,fN,15761307669,bK,bs],p [f,M,g,d,h,bA,b,b2,e,V,w,b9,bZ,b3,r,dk,b8] [20,br,dz,dt,d5,dc,cX,ck,bt,bi,bO,d9,bw,fN,bQ,bK,bs],p [f,M,g,d,h,bA,b,b2,e,V,w,b9,r,dk,dX,cq,b8] [20,br,dz,dt,d5,dc,cX,ck,bt,bi,bO,d9,bQ,bK,fN,fu,bs],p [f,M,g,d,h,bA,b,b2,e,V,w,b9,r,dk,dh,di,b8] [60,eS,686419789500,348983819388,140895893736,g1,525036196464,308148594324,6000,cZ,40635049620,dA,95306632947,497284281912,-540318182324,bw,eT],p [f,M,g,d,h,bA,b,b2,e,V,w,b9,r,dk,ff,fg,b8] [20,br,dz,dt,d5,dc,cX,ck,bt,bi,bO,d9,bQ,bK,ev,bw,bs],p [f,M,d,b,e,bj,bC,l,bq,b9,bZ,N,dY,dZ,fh,ci,b8] [4,z,84934217392,I,B,bh,5126646524,bu,29756876028,bh,y,56456865932,29605982536,8875612588,dG,7557712369,A],p [f,M,d,b,e,bj,bC,l,bq,b9,bZ,N,dY,dZ,fh,hP,b8] [4,z,84934217392,I,B,bh,5126646524,bu,29756876028,bh,y,56456865932,29605982536,8875612588,dG,7557712369,A],p [f,M,d,b,e,bj,bC,l,bq,b9,bZ,N,dY,dZ,fh,cj,b8] [4,z,84934217392,I,B,bh,5126646524,bu,29756876028,bh,y,56456865932,29605982536,8875612588,dG,7557712369,A],p [f,c,d,b,b2,e,V,bC,l,bq,b3,N,ca,b0,e0,hQ,cB] [6,d0,70388075428,d1,cV,600,bD,54061318778,d2,6453668248,118304260462,68641978950,bP,cK,d3,d3,d6],p [f,c,d,b,b2,e,V,bC,l,bq,b3,N,ca,e1,e0,hR,cb] [6,d0,70388075428,d1,cV,600,bD,54061318778,d2,6453668248,118304260462,68641978950,bP,cK,d3,d3,d6],p [f,c,d,b,b2,e,V,bC,l,bq,N,ca,U,e1,e0,hS,cb] [6,d0,70388075428,d1,cV,600,bD,54061318778,d2,6453668248,68641978950,bP,47457166842,cK,d3,d3,d6],p [f,g,d,b,b2,e,V,w,hU,bZ,N,ca,hV,hW,dX,hX,e0] [6,33604017258,56812900923,d1,cV,600,bD,d2,34320998475,d0,35037961692,bP,20028842753,cK,12652771044,d6,14265436212],p [f,c,h,b,b2,e,V,w,b9,b3,N,cr,hY,x,ch,b0,b8] [4,y,176593248132,87414375088,14149215804,B,bh,bu,15253777100,57675428780,75164312204,29402992904,57522422716,-44656770004,17858260073,z,A],p [f,c,M,d,b,e,w,bj,N,x,U,dj,cB,bf,fm,gu,gr] [4,y,z,215173483792,I,B,bu,bh,186696132332,dG,132271395092,-7557712369,A,bE,-98662456328,48496707888,eo],p [f,c,M,h,b,b2,e,V,bC,b3,N,x,dj,cB,fi,e2,hZ] [2,cE,cF,65968239064,29005691092,21776104354,200,b5,bk,28837714390,22880659650,-22328385002,1738827197,cG,em,22328385002,28761211358],p [f,c,M,g,d,b,e,V,bq,b3,x,dj,cB,e3,fi,e2,i0] [8,dE,f0,91522638600,169790613648,28918346952,800,eK,fM,28246440144,-45761331300,17843360965,f1,84544689408,d7,bE,ck]]
@[reducible] def c18:List FQ.C:=[p [f,c,g,d,h,b,b2,e,V,w,b9,b3,cr,x,i1,b0,bT] [20,bw,g3,26835397992,d5,g0,13223656304,bt,bi,bO,d9,ev,dc,dp,bQ,br,bs],p [f,c,M,h,b,e,V,w,b6,b9,b3,cr,x,cP,cb,i2,i3] [4,y,z,42622956120,56906826888,B,bh,bu,91522644600,45761325300,102332192784,21223826706,-66985152006,14641845395,A,66985146006,31791105292],p [f,c,M,g,d,b,e,V,w,N,x,U,cP,cb,gs,bf,gv] [4,y,z,60443841404,172928982828,I,B,bh,bu,cx,cd,88592978036,-3917844281,A,ck,bE,cd],p [f,c,M,g,d,b,b2,e,V,w,b3,N,x,cP,cb,bf,gw] [20,bw,br,199503008912,145631527384,cX,ck,bt,bi,bO,ev,29303587588,dp,bQ,bs,dA,bK],p [f,c,M,bB,h,b,b2,e,w,bj,b3,N,x,cP,cb,bf,fj] [4,y,z,322160298132,288083120148,147198807788,132739634312,B,bu,bh,314444215732,20019356428,-173041163480,58812104787,A,bE,174861097524],p [f,c,M,g,d,b,b2,e,V,bC,bq,b3,x,cP,cb,fi,e2] [20,bw,br,dz,dt,cX,ck,bt,bi,199503068912,29303587588,ev,dp,bQ,bs,bO,bK],p [f,c,b,e,bl,x,U,ba,b0,bm,bb,bU,bS,bg,bf,gx,i5] [28,14224900844,101214214332,2800,1100775023976,3584414439028,2987195560748,-591603644167,21750839712,56417873420,22410597972,1703193626176,1459344211076,616235732028,169567525948,206708470524,43678335112],p [f,c,b,e,bl,x,U,ba,b0,bm,bb,bU,bS,bg,bf,i6,dl] [16,8128514768,57836693904,1600,156537795360,483158402620,466718068712,-94438527835,12429051264,bu,12806055984,353128089100,509083381220,352134704016,155955292120,4570732868,206708470524],p [f,c,d,bA,b,e,U,b0,bm,ba,bb,bU,bS,bg,bf,gx,ct] [2,cE,86126070468,cv,d8,200,15819055614,cF,b5,6150592145,cG,27430494760,32111819970,44016838002,18351728298,2285366434,68836738022],p [f,c,d,b,e,x,U,b0,bm,ba,bb,bU,gy,bS,bg,bf,i8] [4,y,172252140936,I,B,137673476044,306985063316,z,bh,fx,A,54860989520,4570732868,339570592028,cx,dD,128573805824],p [f,c,b,e,bl,x,U,ba,b0,bm,bb,bU,gy,bS,bg,bf,i9] [4,y,I,B,57417380312,137673476044,77315542068,fx,z,bh,A,112278369832,4570732868,52483690468,cx,dD,43678335112],p [f,c,b,e,bj,N,x,U,ba,b0,bm,bb,bS,bg,bf,gz,ia] [4,y,I,B,bN,50290256652,cJ,40695985932,6598217084,z,cl,A,dD,37743419352,eM,132270423445,da],p [f,c,b,e,bj,bl,x,U,ba,b0,bb,bU,gA,bS,bg,bf,dI] [4,y,I,B,bh,16165569296,dG,67609117908,-7557712369,z,A,63746822640,bu,105868285852,cx,40343324684,20019356428],p [f,c,b,e,N,bl,x,U,ba,b0,bb,gA,bS,bg,bf,ib,gz] [12,bp,bv,bc,165761391304,cd,85432300212,151869200492,-11753532843,bd,be,bR,cW,98339636708,du,cf,335015011564],p [f,c,h,b,e,bj,N,x,cQ,U,ba,b0,bm,bb,bL,bf,dl] [32,16257029536,2019366858444,fA,3200,9141465736,2723636266476,36231498816,675895520164,3029149968112,-792083663533,24858102528,d7,25612111968,gc,g2,2753111646612],p [f,c,bB,b,e,bj,N,x,U,ba,b0,bm,bb,bL,bf,ic,ct] [496,251983957808,809010752932,1792937511024,49600,821748090096,0x9ed9ec84670,1241643602836,6406412997944,1328220446807,385300589184,83979102548,396987735504,3191117875528,4834614055720,680055371188,0xfa231029c6c]]
@[reducible] def c19:List FQ.C:=[p [f,c,h,b,e,N,x,cQ,U,ba,b0,bm,bb,bL,bf,ih,dl] [32,16257029536,2467298679508,fA,3200,3171568087540,27090033080,822158971940,3595920843744,-981769077555,24858102528,d7,25612111968,1134069556180,g2,9141465736,3584985028588],p [f,c,h,b,e,bj,bC,N,x,cQ,U,ba,b0,bm,bb,dl,gB] [48,24385544304,605242355336,173510081712,4800,13712198604,467865876360,1661646467384,54347248224,529081693780,2604678606304,-582173512217,37287153792,bR,38418167952,1705859537588,gc],p [f,c,d,b,e,bj,bq,x,U,ba,b0,bm,bb,e3,ct,gB,ii] [4,y,81980166793,I,B,bN,cx,cJ,40695985932,6598217084,z,cl,A,49044852974,da,86993713248,50290256652],p [f,c,g,d,b,e,bj,bq,x,U,ba,b0,bm,bb,e3,ct,ij] [4,y,86993713248,81980166793,I,B,bN,cx,cJ,40695985932,6598217084,z,cl,A,49044852974,da,dD],p [f,c,b,e,l,x,U,ba,b0,t,gC,bb,bU,bS,bg,ik,dl] [2,cE,d8,200,11440332825,21223826706,58266709026,-9011156318,cF,10085831171,21223826706,cG,65328313062,109432805418,22793011296,b5,28208936710],p [f,c,d,bA,b,e,l,U,b0,t,cC,ba,bb,bU,bS,bg,ct] [2,cE,23338345950,cv,d8,200,11440332825,15819055614,cF,10085831171,bx,1600757035,cG,22880659650,27561984860,44016838002,32438057142],p [f,c,g,d,b,e,l,x,U,ba,b0,t,cC,bb,bL,bg,gv] [4,y,184876198288,46676691900,I,B,bk,64876114284,161390339796,bn,z,bo,b5,A,eo,cx,cL],p [f,c,b,e,l,N,x,U,ba,b0,t,cR,bb,bL,bg,il,im] [124,62995989452,448234377756,12400,709300635150,0xf9d5216d38,2646624685562,6274030819192,-0xe9a7d256d7,96325147296,625321532602,1764534898442,99246933876,1418956594502,1656021361764,88208978712,120000002060],p [f,c,g,d,b,e,l,x,U,ba,b0,t,cR,bb,bg,gw,ip] [12,bp,34567759792,254685920472,bv,bc,cm,-17283897896,60346537892,-11753532843,bd,cw,ck,be,264101028012,120000096004,cf],p [f,c,d,b,e,l,x,U,ba,b0,t,cR,bb,bL,bg,fj,iq] [12,bp,286676696020,bv,bc,cm,110963676756,316841687196,dq,bd,cw,156987976256,be,166350638676,337424338172,18725288840,bD],p [f,c,d,b,e,w,N,x,U,ba,b0,cC,bb,bL,fm,gu,bf] [4,y,231552890188,I,B,bu,184876198288,64876114284,161390339796,bn,z,b5,A,eo,-96842522284,cL,bE],p [f,c,d,bA,b,e,l,b3,x,ba,b0,t,fj,e4,bb,bg,ct] [16,8128514768,369752044800,9362662420,57836693904,1600,91522662600,2420795368,-64486620140,51808370965,12429051264,80686649368,18725276840,eK,12806055984,443657342616,415513715876],p [f,c,g,h,b,e,l,N,bl,x,U,ba,b0,t,e5,e6,bb] [4,y,f4,eU,I,B,bk,en,eZ,eu,fB,fx,z,bo,cu,bh,A],p [f,c,M,bA,b,e,b9,N,bl,x,bM,U,cj,bm,b8,bU,ir] [28,14224900844,21750839712,301758827992,101214214332,2800,85641398724,81651880932,391727084797,851478719215,112235613093,357515877838,154820293047,12739538308,22410597972,694102130505,31995130076],p [f,c,M,bA,b,e,bj,b9,N,bl,x,bM,U,cj,b8,bU,it] [84,42674702532,65252519136,326537457984,303642642996,8400,38218614924,282403272788,0xefa9e00990,497710806512,922410303688,134239176884,518377717116,158711959749,67231793916,467569910976,56889069468],p [f,c,M,g,d,b,e,bj,N,bl,x,U,cj,bm,b8,bL,bf] [12,bp,bd,75175856008,275154295563,bv,bc,3428049651,264101028012,da,248474044884,278679446348,38927156955,bV,be,110110369788,116966469090]]
@[reducible] def c20:List FQ.C:=[p [f,c,M,h,b,e,bj,bC,N,x,cQ,U,cj,bm,b8,bL,iu] [32,16257029536,24858102528,2019366858444,fA,3200,9141465736,g2,2723636266476,36231498816,675895520164,3029149968112,792083663533,d7,25612111968,gc,2753111646612],p [f,c,M,g,d,b,e,bj,bq,x,U,iv,bm,b8,e3,e2,ix] [8,dE,f0,100580513304,163960333586,28918346952,800,2285366434,fM,-27645581892,7985058672,22372298317,em,f1,98089705948,dD,193294945148],p [f,c,M,h,bA,b,e,l,N,x,bM,U,cj,t,cC,b8,bU] [4,y,z,154730744831,2111778483,I,B,bk,11211530647,6987891737,57888222547,45613894702,dv,bo,b5,A,34549788653],p [f,c,M,d,b,e,l,N,x,U,cj,t,cR,gC,cC,b8,bL] [4,y,z,123677593521,I,B,bk,84356084543,36987892252,105613895732,dv,bo,24210630571,3677591461,b5,A,55450212892],p [f,c,M,d,bA,b,e,l,bl,x,U,cj,t,fk,e4,b8,bg] [36,18289158228,27965365344,125859034462,42131926890,130132561284,3600,205925990850,290569350462,747679092516,617823784236,117157630509,181544961078,124944365414,8189703198,28813625964,0xfbb3186bc2],p [f,c,M,g,h,b,e,l,N,bl,x,U,cj,t,e5,e6,b8] [4,y,z,f4,eU,I,B,bk,en,eZ,eu,fB,22117184721,bo,cu,bh,A],p [f,c,M,g,d,b,e,bj,b9,N,bl,x,bM,U,e7,bm,b8] [12,bp,bd,134870570596,68645754591,bv,bc,3428049651,eM,96581310070,80581110710,216341321156,32132723728,205272533156,38927156955,bV,be],p [f,c,M,g,d,h,b,e,l,x,bM,U,e7,t,cR,cC,b8] [12,bp,bd,109069504696,29129649916,179500675124,bv,bc,cm,55513463864,110900425784,205941261412,eN,cw,28214453204,bD,be],p [f,c,M,d,b,e,l,N,bl,bM,cQ,U,e7,t,fk,e4,b8] [12,bp,bd,70606444767,bv,bc,cm,71916324209,bi,64944353412,36856402152,205941261412,eN,cw,12994688525,bD,be],p [f,c,M,g,h,b,e,l,N,bl,x,U,e7,t,e5,e6,b8] [4,y,z,f4,eU,I,B,bk,en,eZ,eu,fB,22117184721,bo,cu,bh,A],p [f,M,g,d,h,b,b2,e,V,w,b9,cr,x,cS,cq,bT,iy] [20,br,g3,26835397992,d5,g0,13223656304,bt,bi,bO,d9,dc,dp,-183492941928,fu,bs,bQ],p [f,g,d,h,b,b2,e,V,w,b9,cr,x,cS,cq,bT,iz,b0] [20,g3,26835397992,d5,g0,13223656304,bt,bi,bO,d9,dc,dp,-183492941928,fu,bs,bQ,br],p [f,M,g,d,b,e,bj,b9,N,bl,x,bM,cS,cq,bT,e8,bm] [12,bd,134870570596,68645754591,bv,bc,3428049651,eM,96581310070,80581110710,216341321156,32132723728,199176147080,ed,be,38927156955,bV],p [f,M,g,d,h,b,e,l,x,bM,cS,cq,bT,e8,t,cR,cC] [12,bd,109069504696,29129649916,179500675124,bv,bc,cm,55513463864,110900425784,199844875336,ed,be,eN,cw,28214453204,bD],p [f,M,d,b,e,l,N,bl,bM,cQ,cS,cq,bT,e8,t,fk,e4] [12,bd,70606444767,bv,bc,cm,71916324209,bi,64944353412,36856402152,199844875336,ed,be,eN,cw,12994688525,bD],p [f,M,g,h,b,e,l,N,bl,x,cS,cq,bT,e8,t,e5,e6] [4,z,f4,eU,I,B,bk,en,eZ,eu,115146532952,-2032128692,A,22117184721,bo,cu,bh]]
@[reducible] def c21:List FQ.C:=[p [f,M,g,d,h,b,b2,e,V,w,b9,cr,x,dh,di,bT,iA] [60,eS,954897414912,80506193976,140895893736,793513821876,39670968912,6000,cZ,40635049620,dA,g1,-497284281912,-540318182324,bw,eT,95306632947],p [f,g,d,b,b2,e,V,w,b9,bl,cr,bM,dh,di,bT,iB,b0] [24,334440514208,202937011608,139626200046,8823592878,2400,10919604264,16254019848,91522662600,37848815252,22023783156,78322472322,30304891592,dE,dy,-8083377669,cY],p [f,M,g,bA,b,e,w,bj,b9,N,bl,x,bM,dh,di,bT,iC] [12,bd,89060935424,3835230288,bv,bc,bR,cf,bE,109654630872,55971806264,123778659336,27171266460,114520169916,y,be,22673137107],p [f,M,g,d,b,b2,e,V,w,b9,bl,cr,x,bM,ff,fg,bT] [4,z,57536391850,28433916822,28659951787,1470598813,B,bh,bu,15253777100,5409982801,6365089749,-5388918446,10359286164,779656868,y,A]]
@[reducible] def c22:List FQ.C:=[p [f,c,g,d,h,bA,b,b2,e,V,w,b9,b3,ca,b0,dm,iE,cB] [10,eV,ei,eY,eB,eQ,eX,ew,1000,cv,f2,eL,86666149234,bQ,7768157040,cI,cI,f7],p [f,c,g,d,h,bA,b,b2,e,V,w,b9,b3,ca,e1,dm,iF,cb] [10,eV,ei,eY,eB,eQ,eX,ew,1000,cv,f2,eL,86666149234,bQ,7768157040,cI,cI,f7],p [f,c,g,d,h,bA,b,b2,e,V,w,b9,b3,ca,e1,dm,iG,cb] [10,eV,ei,eY,eB,eQ,eX,ew,1000,cv,f2,eL,86666149234,bQ,7768157040,cI,cI,f7],p [f,c,g,d,b,b2,e,V,w,b6,b9,dJ,N,ca,gD,U,dm,gq] [6,d0,88856096668,45769115516,d1,cV,600,bD,d2,39096819230,cY,51808085492,31593967774,8699709491,cK,10170013050,cK,d6],p [f,g,d,h,bA,b,b2,e,V,w,b9,bZ,ca,b0,gD,dX,iH,dm] [10,ei,eY,eB,eQ,eX,ew,1000,cv,f2,eL,eV,bQ,3055548607,4712608433,91746470964,f7,cI],p [f,c,g,d,b,e,bj,iI,x,U,ba,b0,bm,bb,bL,bf,bg,iJ] [4,y,243585201800,81980166793,I,B,bN,da,dH,197287474484,eb,z,cl,A,193294945148,eM,cx,da],p [f,c,g,d,b,e,gE,U,ba,b0,bm,bb,bL,bf,ct,bg,gF,iK] [2,cE,32111819970,86126070468,d8,200,cv,15819055614,6150592145,cF,b5,cG,4681325210,13780995430,68836738022,44016838002,cv,2285366434],p [f,c,g,d,b,e,bj,gE,b3,x,ba,b0,bb,bf,ct,bg,gF,iL] [8,dE,95162506688,56954702920,28918346952,800,eK,42121463212,13686967792,-38481595124,19663295009,f0,f1,91522662600,eo,fM,42121463212,d7]]
end _F661_1
private theorem _k22:FQ.allOk 1 _F661_1.c0=true:=by decide +kernel
private theorem _k23:FQ.allOk 2 _F661_1.c1=true:=by decide +kernel
private theorem _k24:FQ.allOk 3 _F661_1.c2=true:=by decide +kernel
private theorem _k25:FQ.allOk 5 _F661_1.c3=true:=by decide +kernel
private theorem _k26:FQ.allOk 6 _F661_1.c4=true:=by decide +kernel
private theorem _k27:FQ.allOk 7 _F661_1.c5=true:=by decide +kernel
private theorem _k28:FQ.allOk 8 _F661_1.c6=true:=by decide +kernel
private theorem _k29:FQ.allOk 9 _F661_1.c7=true:=by decide +kernel
private theorem _k30:FQ.allOk 10 _F661_1.c8=true:=by decide +kernel
private theorem _k31:FQ.allOk 11 _F661_1.c9=true:=by decide +kernel
private theorem _k32:FQ.allOk 14 _F661_1.c10=true:=by decide +kernel
private theorem _k33:FQ.allOk 15 _F661_1.c11=true:=by decide +kernel
private theorem _k34:FQ.allOk 15 _F661_1.c12=true:=by decide +kernel
private theorem _k35:FQ.allOk 15 _F661_1.c13=true:=by decide +kernel
private theorem _k36:FQ.allOk 15 _F661_1.c14=true:=by decide +kernel
private theorem _k37:FQ.allOk 15 _F661_1.c15=true:=by decide +kernel
private theorem _k38:FQ.allOk 15 _F661_1.c16=true:=by decide +kernel
private theorem _k39:FQ.allOk 16 _F661_1.c17=true:=by decide +kernel
private theorem _k40:FQ.allOk 16 _F661_1.c18=true:=by decide +kernel
private theorem _k41:FQ.allOk 16 _F661_1.c19=true:=by decide +kernel
private theorem _k42:FQ.allOk 16 _F661_1.c20=true:=by decide +kernel
private theorem _k43:FQ.allOk 16 _F661_1.c21=true:=by decide +kernel
private theorem _k44:FQ.allOk 17 _F661_1.c22=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x142:MixRules62 .psi 256 ⟨21223826706,24838620075,-22008419001,3917844281,14641846895,-18559675175,-3201514070,0,508032173,30000005000,454983511,677250827,-7909527807,100,776815704,0,0⟩ 800378499:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u7:=h.q.hr;have u8:=h.q.ha;have k1:=h.limit;have k2:=h.cz;have k4:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q8,t1,w1⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
  ·have fee73:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0,t2⟩
   ·exact FQ.g14 _k32 0 u4 u6 k4 k2 x9 x6 un ue ezr erz kwz q3 q8 o0
   ·exact FQ.g14 _k32 1 u4 u6 k4 x9 x6 un ue ezr erz kwz q3 q8 o0 t2
  ·have fee73:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y4⟩|q4
   ·exact False.elim (FQ.f8 _k28 0 u0 u2 u3 k4 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k22 0 q4 q0)
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·exact FQ.g15 _k33 0 u4 u5 u0 u2 u7 u8 k4 k2 x8 ez ezr erz q3 q7 q2
     ·exact FQ.g15 _k33 1 u4 u5 u0 u2 u7 u8 k4 x8 ez ezr erz q3 q7 q2 y6
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩
    ·rcases h.cash67 with q5|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k22 0 q0 q5)
     ·rcases fee73 with ⟨q6,y3⟩|⟨q6,y3,o2⟩
      ·exact FQ.g15 _k33 2 u4 u5 u0 u2 u3 u8 k4 k2 av ezr erz q3 q4 q2 y3
      ·exact FQ.g15 _k33 3 u4 u5 u0 u2 u3 u8 k4 av ezr erz q3 q4 q2 y3 o2
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·exact FQ.g15 _k33 4 u4 u5 u1 u6 k4 k2 k1 x6 un ez ezr q3 q4 q7 q2
     ·exact FQ.g15 _k33 5 u4 u5 u1 u6 k4 k1 x6 un ez ezr q3 q4 q7 q2 y6
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,y3⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k22 1 q0 q6)
      ·exact False.elim (FQ.f3 _k24 0 q7 q6)
      ·exact FQ.g15 _k33 6 u4 u5 u0 u2 u3 u7 k4 k2 ut erz q3 q0 y1 q2 q6
      ·exact FQ.g15 _k33 7 u4 u5 u0 u2 u7 k4 k2 k1 ut ez erz q3 q0 q2 q6
      ·exact FQ.g15 _k33 8 u4 u5 u0 u2 k4 k2 k1 x6 un ezr erz q3 q2 q6 y3
      ·exact FQ.g15 _k33 9 u4 u5 u0 u2 u3 u7 k4 k2 ut erz q3 q0 y5 q2 q6
      ·exact FQ.g15 _k33 10 u4 u5 u0 u2 u3 k4 k2 k1 x6 un ezr erz q3 q2 q6
      ·exact FQ.g15 _k33 11 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q6
     ·exact FQ.g15 _k33 12 u4 u5 u0 u2 u3 k4 k1 ut ezr erz q3 q0 y1 q2 y6
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·rcases h.zero66 with q6|q6|q6|q6
      ·exact False.elim (FQ.f1 _k22 1 q0 q6)
      ·exact False.elim (FQ.f3 _k24 0 q7 q6)
      ·rcases h.zero67 with q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k22 1 q0 q1)
       ·exact False.elim (FQ.f3 _k24 0 q7 q1)
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,o8⟩|q9|q9|q9
        ·exact False.elim (FQ.f1 _k22 1 q0 q9)
        ·exact False.elim (FQ.f3 _k24 0 q7 q9)
        ·exact FQ.g15 _k33 13 u4 u5 u0 u7 k4 k2 ut erz hz.hw q3 q0 y1 q2 q1 q9
        ·exact FQ.g15 _k33 14 u4 u5 u0 u3 u7 k4 k2 k1 ut erz hz.hw q3 q0 q2 q9
        ·exact FQ.g15 _k33 15 u4 u5 u7 k4 k2 k1 ut ezr erz q3 q0 q2 q6 q9 o8
        ·exact FQ.g15 _k34 0 u4 u5 u2 u3 u7 k4 k2 ut erz q3 q0 y1 q2 q6 q9
        ·exact FQ.g15 _k34 1 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q9
        ·exact FQ.g15 _k33 11 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q9
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,o8⟩|q9|q9|q9
        ·exact False.elim (FQ.f1 _k22 1 q0 q9)
        ·exact False.elim (FQ.f3 _k24 0 q7 q9)
        ·exact FQ.g15 _k34 2 u4 u5 u2 u7 k4 k2 ut erz q3 q0 y1 q2 q6 o1 q9
        ·exact FQ.g15 _k34 3 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q9
        ·exact FQ.g15 _k34 4 u4 u5 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q6 q9 o8
        ·exact FQ.g15 _k34 0 u4 u5 u2 u3 u7 k4 k2 ut erz q3 q0 y1 q2 q6 q9
        ·exact FQ.g15 _k34 1 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q9
        ·exact FQ.g15 _k33 11 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q9
       ·exact FQ.g15 _k34 5 u4 u5 u3 u7 k4 k2 ut erz hz.hw q3 q0 y1 q2 q6 q1
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,o8⟩|q9|q9|q9
        ·exact False.elim (FQ.f1 _k22 1 q0 q9)
        ·exact False.elim (FQ.f3 _k24 0 q7 q9)
        ·exact FQ.g15 _k34 6 u4 u5 u7 k4 k2 ut ezr erz q3 q0 y1 q2 q6 q1 q9
        ·exact FQ.g15 _k34 3 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q9
        ·exact FQ.g15 _k34 4 u4 u5 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q6 q9 o8
        ·exact FQ.g15 _k34 0 u4 u5 u2 u3 u7 k4 k2 ut erz q3 q0 y1 q2 q6 q9
        ·exact FQ.g15 _k34 1 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q9
        ·exact FQ.g15 _k33 11 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q9
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,o8⟩|q9|q9|q9
        ·exact False.elim (FQ.f1 _k22 1 q0 q9)
        ·exact False.elim (FQ.f3 _k24 0 q7 q9)
        ·exact FQ.g15 _k34 7 u4 u5 u2 u7 k4 k2 ut erz q3 q0 y1 q2 q6 q1 q9
        ·exact FQ.g15 _k34 3 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q9
        ·exact FQ.g15 _k34 8 u4 u5 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q6 o8
        ·exact FQ.g15 _k34 0 u4 u5 u2 u3 u7 k4 k2 ut erz q3 q0 y1 q2 q6 q9
        ·exact FQ.g15 _k34 1 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q9
        ·exact FQ.g15 _k33 11 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q9
      ·rcases h.zero67 with q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k22 1 q0 q1)
       ·exact False.elim (FQ.f3 _k24 0 q7 q1)
       ·exact FQ.g15 _k34 9 u4 u5 u0 k4 k2 ut ezr erz hz.hw q3 q0 y1 q2 q6 q1
       ·exact FQ.g15 _k34 10 u4 u5 u0 u2 k4 k2 x6 un ezr erz q3 y1 q2 q6 o1
       ·exact FQ.g15 _k34 11 u4 u5 u2 k4 k2 x6 un ezr erz hz.hw q3 y1 q2 q6 q1
       ·exact FQ.g15 _k34 12 u4 u5 u0 u2 k4 k2 x6 un ezr erz q3 y1 q2 q6 q1
       ·exact FQ.g15 _k34 13 u4 u5 u0 u2 u7 k4 k2 ut erz q3 q0 y5 q2 q6 q1
     ·exact FQ.g15 _k34 14 u4 u5 u1 u6 u2 k4 k1 x6 un ezr erz q3 y1 q2 y6
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·exact FQ.g15 _k34 15 u4 u5 u2 u7 k4 k2 re ut ez erz q3 q0 y5 y1 q2
     ·exact FQ.g15 _k35 0 u4 u5 u2 u7 k4 re ut ez erz q3 q0 y5 y1 q2 y6
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,y3⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k22 1 q0 q6)
      ·exact False.elim (FQ.f3 _k24 0 q7 q6)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k22 1 q0 q1)
       ·exact False.elim (FQ.f3 _k24 0 q7 q1)
       ·exact FQ.g15 _k35 1 u4 u5 u0 u2 u7 k4 k2 ut erz q3 q0 y1 q2 q6 q1
       ·exact FQ.g15 _k33 7 u4 u5 u0 u2 u7 k4 k2 k1 ut ez erz q3 q0 q2 q1
       ·exact FQ.g15 _k35 2 u4 u5 u0 k4 k2 k1 x6 un ez ezr erz hz.hw q3 q2 o1
       ·exact FQ.g15 _k35 3 u4 u5 u0 k4 k2 x6 un ez ezr erz hz.hw q3 y1 q2 q1
       ·exact FQ.g15 _k35 4 u4 u5 u0 k4 k2 k1 x6 un ez ezr erz hz.hw q3 q2 q1
       ·exact FQ.g15 _k35 5 u4 u5 u0 k4 k2 k1 x6 un ez ezr erz hz.hw q3 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k22 1 q0 q1)
       ·exact False.elim (FQ.f3 _k24 0 q7 q1)
       ·exact FQ.g15 _k35 6 u4 u5 u2 u7 k4 k2 re ut erz q3 q0 q2 q6 y3 q1
       ·exact FQ.g15 _k35 7 u4 u5 u0 k4 k2 k1 ut ez ezr erz hz.hw q3 q0 q2 q1
       ·exact FQ.g15 _k35 8 u4 u5 u2 u3 u7 k4 k2 k1 ut ez erz q3 q0 q2 o1
       ·exact FQ.g15 _k35 9 u4 u5 u0 u3 u7 k4 k2 ut erz hz.hw q3 q0 y1 q2 q1
       ·exact FQ.g15 _k35 10 u4 u5 u2 u3 u7 k4 k2 k1 ut erz hz.hw q3 q0 q2 q1
       ·exact FQ.g15 _k35 11 u4 u5 u0 u2 u7 k4 k2 k1 ut ez erz q3 q0 q2 q1
      ·exact FQ.g15 _k35 12 u4 u5 u0 u3 u7 k4 k2 ut erz hz.hw q3 q0 y1 q2 q6
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k22 1 q0 q1)
       ·exact False.elim (FQ.f3 _k24 0 q7 q1)
       ·exact FQ.g15 _k35 13 u4 u5 u7 k4 k2 re ut ezr erz q3 q0 y1 q2 q6 q1
       ·exact FQ.g15 _k35 7 u4 u5 u0 k4 k2 k1 ut ez ezr erz hz.hw q3 q0 q2 q1
       ·exact FQ.g15 _k35 8 u4 u5 u2 u3 u7 k4 k2 k1 ut ez erz q3 q0 q2 o1
       ·exact FQ.g15 _k35 9 u4 u5 u0 u3 u7 k4 k2 ut erz hz.hw q3 q0 y1 q2 q1
       ·exact FQ.g15 _k35 10 u4 u5 u2 u3 u7 k4 k2 k1 ut erz hz.hw q3 q0 q2 q1
       ·exact FQ.g15 _k33 11 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k22 1 q0 q1)
       ·exact False.elim (FQ.f3 _k24 0 q7 q1)
       ·exact FQ.g15 _k35 14 u4 u5 u0 u2 u7 k4 k2 ut erz q3 q0 y1 q2 q6 q1
       ·exact FQ.g15 _k35 7 u4 u5 u0 k4 k2 k1 ut ez ezr erz hz.hw q3 q0 q2 q1
       ·exact FQ.g15 _k35 15 u4 u5 u0 u7 k4 k2 k1 ut ez erz q3 q0 q2 q1 o1
       ·exact FQ.g15 _k36 0 u4 u5 u0 u2 u3 u7 k4 k2 ut erz q3 q0 y1 q2 q1
       ·exact FQ.g15 _k34 1 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g15 _k33 11 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
     ·exact FQ.g15 _k36 1 u4 u5 u1 u6 k4 k1 x6 un ez ezr q3 q4 y1 q2 y6
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,y3⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k22 1 q0 q6)
      ·exact False.elim (FQ.f3 _k24 0 q7 q6)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k22 1 q0 q1)
       ·exact False.elim (FQ.f3 _k24 0 q7 q1)
       ·exact FQ.g15 _k36 2 u4 u5 u0 u2 u7 k4 k2 ut erz q3 q0 y1 q2 q6 q1
       ·exact FQ.g15 _k33 7 u4 u5 u0 u2 u7 k4 k2 k1 ut ez erz q3 q0 q2 q1
       ·exact FQ.g15 _k35 2 u4 u5 u0 k4 k2 k1 x6 un ez ezr erz hz.hw q3 q2 o1
       ·exact FQ.g15 _k36 3 u4 u5 u0 k4 k2 x6 un ez ezr erz hz.hw q3 y1 q2 q1
       ·exact FQ.g15 _k35 4 u4 u5 u0 k4 k2 k1 x6 un ez ezr erz hz.hw q3 q2 q1
       ·exact FQ.g15 _k35 5 u4 u5 u0 k4 k2 k1 x6 un ez ezr erz hz.hw q3 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k22 1 q0 q1)
       ·exact False.elim (FQ.f3 _k24 0 q7 q1)
       ·exact FQ.g15 _k36 4 u4 u5 u2 u7 k4 k2 re ut erz q3 q0 y1 q2 y3 q1
       ·exact FQ.g15 _k35 7 u4 u5 u0 k4 k2 k1 ut ez ezr erz hz.hw q3 q0 q2 q1
       ·exact FQ.g15 _k35 8 u4 u5 u2 u3 u7 k4 k2 k1 ut ez erz q3 q0 q2 o1
       ·exact FQ.g15 _k36 5 u4 u5 u0 u2 u3 u7 k4 k2 ut erz q3 q0 y1 q2 q1
       ·exact FQ.g15 _k35 10 u4 u5 u2 u3 u7 k4 k2 k1 ut erz hz.hw q3 q0 q2 q1
       ·exact FQ.g15 _k33 11 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
      ·exact FQ.g15 _k36 6 u4 u5 u0 u2 u3 u7 k4 k2 ut erz q3 q0 y1 q2 q6
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k22 1 q0 q1)
       ·exact False.elim (FQ.f3 _k24 0 q7 q1)
       ·exact FQ.g15 _k36 7 u4 u5 u7 k4 k2 re ut ezr erz q3 q0 y1 q2 q6 q1
       ·exact FQ.g15 _k35 7 u4 u5 u0 k4 k2 k1 ut ez ezr erz hz.hw q3 q0 q2 q1
       ·exact FQ.g15 _k35 8 u4 u5 u2 u3 u7 k4 k2 k1 ut ez erz q3 q0 q2 o1
       ·exact FQ.g15 _k36 5 u4 u5 u0 u2 u3 u7 k4 k2 ut erz q3 q0 y1 q2 q1
       ·exact FQ.g15 _k35 10 u4 u5 u2 u3 u7 k4 k2 k1 ut erz hz.hw q3 q0 q2 q1
       ·exact FQ.g15 _k33 11 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k22 1 q0 q1)
       ·exact False.elim (FQ.f3 _k24 0 q7 q1)
       ·exact FQ.g15 _k36 8 u4 u5 u0 u2 u7 k4 k2 ut erz q3 q0 y1 q2 q6 q1
       ·exact FQ.g15 _k35 7 u4 u5 u0 k4 k2 k1 ut ez ezr erz hz.hw q3 q0 q2 q1
       ·exact FQ.g15 _k35 8 u4 u5 u2 u3 u7 k4 k2 k1 ut ez erz q3 q0 q2 o1
       ·exact FQ.g15 _k36 5 u4 u5 u0 u2 u3 u7 k4 k2 ut erz q3 q0 y1 q2 q1
       ·exact FQ.g15 _k34 1 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g15 _k33 11 u4 u5 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
     ·exact FQ.g15 _k36 9 u4 u5 u1 u6 k4 k1 x6 un ez ezr q3 q4 y1 q2 y6
  ·have fee73:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y4⟩|q4
   ·exact False.elim (FQ.f8 _k28 1 u0 u2 u3 k4 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k22 0 q4 q0)
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k36 10 u4 u5 u0 u2 u7 k4 k2 x8 av ez ezr erz q3 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩
    ·rcases h.cash67 with q5|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k22 0 q0 q5)
     ·rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k36 11 u4 u5 u0 u2 u3 u7 k4 k2 av ezr erz q3 q4 q2 y3
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k36 12 u4 u5 u1 u6 k4 k2 k1 x6 un ez ezr q3 q4 q7 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k36 13 u4 u5 u0 u2 u3 k4 k2 k1 ut ezr erz q3 q0 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k36 14 u4 u5 u1 u6 u2 k4 k2 k1 x6 un ezr erz q3 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k36 15 u4 u5 u2 u7 k4 k2 re ut ez erz q3 q0 y5 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k37 0 u4 u5 u1 u6 k4 k2 k1 x6 un ez ezr q3 q4 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k37 1 u4 u5 u1 u6 k4 k2 k1 x6 un ez ezr q3 q4 y1 q2
  ·have fee73:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y4⟩|q4
   ·exact False.elim (FQ.f8 _k28 2 u0 u2 u3 k4 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k22 0 q4 q0)
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k37 2 u4 u5 u0 u2 u7 u8 k4 k2 x8 ez ezr erz q3 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩
    ·rcases h.cash67 with q5|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k22 0 q0 q5)
     ·rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g15 _k37 3 u4 u5 u0 u2 u3 u8 k4 k2 av ezr erz q3 q4 q2 y3
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k37 4 u4 u5 u1 u6 k4 k2 k1 x6 un ez ezr q3 q4 q7 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k37 5 u4 u5 u0 u2 u3 k4 k2 k1 ut ezr erz q3 q0 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k37 6 u4 u5 u1 u6 u2 k4 k2 k1 x6 un ezr erz q3 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k37 7 u4 u5 u2 u3 u7 k4 k2 re ut erz q3 q0 y5 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k37 8 u4 u5 u1 u6 k4 k2 k1 x6 un ez ezr q3 q4 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g15 _k37 9 u4 u5 u1 u6 k4 k2 k1 x6 un ez ezr q3 q4 y1 q2
  ·have fee73:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,y4,y9⟩|⟨q4,y4,y9⟩|⟨q4,y4⟩
   ·exact FQ.g14 _k32 2 u4 u5 u6 k4 k2 x9 ut uv uk ez kz kwz q3 y9
   ·exact FQ.g14 _k32 3 u4 u5 u6 k4 x9 ut uv uk ez kz kwz q3 y4 y9
   ·exact FQ.g14 _k32 4 u4 u5 u6 k4 k2 x9 ut uv uk ez kz kwz q4 y4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u2:=h.q.hv.1;have u5:=h.q.hL;have u6:=h.q.hi;have k2:=h.cz;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,t1⟩|⟨q3,q8,t1⟩|⟨q3,q8⟩
  ·have fee73:=LocalBands73.low mix q3
   rcases hf with q4|q4
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g15 _k37 10 u5 u6 h.q.hK k4 k5 k2 x9 x6 uv uk cm hg ie q4 q7
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g16 _k39 0 u5 u0 u6 u2 k4 k5 k2 x9 x6 un av cm hg q3 q4 q7
  ·have fee73:=LocalBands73.one mix q3 (by decide)
   rcases hf with q4|q4
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q5,q2,y6⟩
     ·exact FQ.g15 _k37 11 u5 u6 k4 k5 k2 x9 um ut uv cm hg ie q3 q4 y6
    ·rcases h.bucket hg with q5|⟨q5,q2⟩|⟨q5,q2⟩|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k22 2 q0 q5)
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g15 _k37 12 u5 u6 k4 k5 k2 x9 um ut uv ie q3 q4 q0 q2 o2
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g15 _k37 13 u5 u6 k4 k5 k2 x9 um ut uv ie q3 q4 q5 q2 o2
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g15 _k37 14 u5 u6 k4 k5 k2 x9 um ut uv ie q3 q4 q5 q2 o2
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q5,q2,y6⟩
     ·exact FQ.g16 _k39 1 u5 u0 u6 u2 h.q.ha k4 k5 k2 x9 x6 av cm hg q3 q4 y6
    ·rcases h.bucket hg with q5|⟨q5,q2⟩|⟨q5,q2⟩|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k22 2 q0 q5)
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g16 _k39 2 u5 u0 u6 u2 h.q.ha k4 k5 k2 x9 x6 av q3 q4 q0 q2 o2
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g16 _k39 3 u5 u0 u6 u2 h.q.ha k4 k5 k2 x9 x6 av q3 q4 q5 q2 o2
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g16 _k39 4 u5 u0 u6 u2 h.q.ha k4 k5 k2 x9 x6 av q3 q4 q5 q2 o2
  ·have fee73:=LocalBands73.middle mix q3 (by decide) hp
   rcases id hp with q4|⟨q4,y4⟩|q4
   ·exact False.elim (FQ.f3 _k24 1 q3 q4)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·exact FQ.g15 _k37 15 u6 k4 k2 x9 um ut cm hg ie ef gr her q3 y4 y5
    ·exact False.elim (FQ.f3 _k24 2 q4 q0)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k24 3 q4 q0)
    ·exact FQ.g16 _k39 5 u5 u6 k4 k2 x8 um ut uv av cm ie gr her hw q4 q7
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y4⟩
   ·exact FQ.g16 _k39 6 u5 u6 k4 k2 x8 um ut uv av cm ie gr her hw q3 y4
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y4⟩
   ·exact FQ.g16 _k39 7 u5 u6 k4 k2 x8 um ut uv av cm ie gr her hw q3 y4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x9:=h.pay.pos;have u0:=h.q.he.1;have u2:=h.q.hv.1;have u4:=h.q.hc;have u6:=h.q.hi;have k2:=h.cz;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q5,q2⟩:=mixCell
     exact FQ.g17 _k44 0 u4 u0 u6 u2 h.q.ha k4 k5 k2 x9 x6 av hg hs hL q4 q5 q2
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q5:=q4
      obtain ⟨q6,y3⟩:=mixCell
      exact FQ.g16 _k39 8 u4 u6 k4 k5 k2 x9 um ut uv hg ie hs hL q4 q6 y3
     ·have q5:=q4
      obtain ⟨q6,y3⟩:=mixCell
      exact False.elim (FQ.f2 _k23 0 hg q7 q6)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q5,q2,y6,o7⟩:=mixCell
     exact FQ.g17 _k44 1 u4 u0 u6 u2 h.q.ha k4 k5 k2 x9 x6 av hg hs wax1 q4 q5 o7
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q5:=q4
      obtain ⟨q6,y3,o2,o9⟩:=mixCell
      exact FQ.g16 _k39 9 u4 u6 k4 k5 k2 x9 um ut uv hg ie hs wax1 q4 q6 o9
     ·have q5:=q4
      obtain ⟨q6,y3,o2,o9⟩:=mixCell
      exact False.elim (FQ.f2 _k23 1 hg q7 q6)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q5,q2,y6,o7⟩:=mixCell
     exact FQ.g17 _k44 2 u4 u0 u6 u2 h.q.ha k4 k5 k2 x9 x6 av hg hs wax1 q4 q5 o7
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q5:=q4
      obtain ⟨q6,y3,o2,o9⟩:=mixCell
      exact FQ.g16 _k39 10 u4 u6 k4 k5 k2 x9 um ut uv ie hs y0 wax1 q4 q0 o9
     ·have q5:=q4
      obtain ⟨q6,y3,o2,o9⟩:=mixCell
      exact False.elim (FQ.f2 _k23 2 hg q7 q6)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q5,q2,y6⟩:=mixCell
     exact FQ.g17 _k44 3 u4 u0 u6 k4 k5 k2 x9 x6 un av ue ie hs lmu y0 q4 y6
    ·have q0:=q4
     obtain ⟨q5,q2,y6⟩:=mixCell
     exact FQ.g15 _k38 0 u4 u0 u6 h.q.hr k4 k5 k2 x9 x6 ue ie hs y0 wax0 y6
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·exact FQ.g17 _k44 4 u0 u6 u2 h.q.ha k4 k5 k2 x9 x6 av cm hs hL lmu2 y0 y2 q4
   ·exact FQ.g16 _k39 11 u0 u6 k4 k5 k2 x9 x6 ur cm ie hs rv lmu2 y0 y2 q4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have k2:=h.cz;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,o4⟩|⟨y0,o4⟩|⟨y0,o4⟩
  ·have both73:=mainBands73 (by decide) (one y0) (mainY y0) (mainY y0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k28 3 u2 u3 u8 k4 k5 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k28 4 u2 u3 u8 k4 k5 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q4,y4,y9⟩
    ·exact FQ.g16 _k39 12 u4 u2 k4 k5 k2 x9 x6 av hg ie la hw high.eq wax0 wax1 y9
   ·rcases fee73 with ⟨q4,y4⟩
    ·rcases step53 r (230) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (114) with q5|q5
      ·exact False.elim (FQ.f9 _k29 0 u1 u2 u3 u8 k4 k5 hg high.eq wax0 q5)
      ·exact False.elim (FQ.f9 _k29 1 u2 u8 k4 k5 hg ie high.eq wax0 q0 q5)
     ·rcases h.uCases with q5|⟨q5,q2,y6,o7,t4⟩
      ·rcases h.vCases with q6|⟨q6,y3,o2,o9,w3,t7⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with q1|q1
        ·exact FQ.g15 _k38 1 u4 u5 u6 k4 k5 k2 x9 x6 y0 wax0 y4 q0 q5 q6 q1
        ·exact FQ.g15 _k38 2 u4 u5 u0 u6 k4 k5 k2 x9 x6 y0 wax0 y4 q5 q6 q1
       ·rcases splitGap53 h.q.hp (by decide) (115) with q1|q1
        ·exact False.elim (FQ.f6 _k26 0 u1 hg high.eq wax0 y3 o9 q1)
        ·exact FQ.g16 _k39 13 u4 u5 u6 k4 k2 x6 x8 ie high.eq y0 wax0 y4 q5 q6 y3 q1
      ·rcases step53 k (141) with q6|q6
       ·exact FQ.g16 _k39 14 u4 u5 u2 k4 k5 k2 x9 um hg ie high.eq wax0 y4 q2 y6 q6
       ·exact FQ.g16 _k39 15 u4 u5 u0 u6 k4 k2 x9 uv hg high.eq wax0 y4 q5 q2 y6 q6
   ·rcases fee73 with ⟨q4,y4,y9,o0⟩
    ·exact FQ.g16 _k40 0 u4 u0 u6 u2 k4 k5 k2 x9 x6 av hg la high.eq wax0 wax1 o0
   ·rcases fee73 with ⟨q4,y4,y9⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
     ·rcases step53 k (165) with q5|q5
      ·exact False.elim (FQ.f8 _k28 5 u2 u3 u8 k4 k5 hg high.eq wax0 q5)
      ·exact FQ.g16 _k40 1 u4 u5 u2 k4 k2 x9 x6 un av hg la high.eq wax0 y9 q0 q5
     ·rcases h.uCases with q5|⟨q5,q2,y6,o7,t4⟩
      ·rcases h.highCash64 high with ⟨q6,y3⟩|q6|⟨q6,y3,o2,o9⟩|⟨q6,y3,o2,o9⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
        ·exact False.elim (FQ.f2 _k23 3 q5 q6 q1)
        ·exact FQ.g15 _k38 3 u4 u5 u0 u6 k4 k5 k2 x9 ie y0 wax0 y9 q0 q5 q1
       ·exact FQ.g16 _k40 2 u4 u5 u0 u6 k4 k2 x9 x6 ie high.eq y0 wax0 y9 q0 q5 q6
       ·exact FQ.g16 _k40 3 u4 u5 u0 u6 k4 k5 k2 x9 x6 hg ie high.eq wax0 y9 q5 y3
       ·exact FQ.g16 _k40 4 u4 u5 u1 u2 k4 k5 k2 x6 x8 hg ie high.eq wax0 y9 q5 o2
      ·exact FQ.g16 _k40 5 u4 u5 u0 u6 k4 k5 k2 x9 um uv hg high.eq wax0 y9 q2 y6
   ·rcases h.mains60 high with ⟨q4,y4⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0,t2⟩|⟨q4,y4,y9,o0,t2⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exact False.elim (FQ.f1 _k22 0 q4 q0)
     ·rcases fee73 with ⟨q5,q2,y6,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with q6|q6
       ·rcases splitGap53 h.modT (by decide) (87) with q1|q1
        ·rcases step53 r (170) with q9|q9
         ·exact False.elim (FQ.f6 _k26 1 u2 u3 u8 hg ie lm q9)
         ·rcases h.vCases with y8|⟨y8,t9,m3,m4,m2,m5⟩
          ·rcases h.uCases with o3|⟨o3,w6,w0,w8,m0⟩
           ·rcases splitGap53 h.modT (by decide) (86) with t0|t0
            ·rcases step53 p (322) with o5|o5
             ·exact FQ.g16 _k40 6 u4 k4 k2 lm high.eq y0 wax0 wax1 q7 y6 q6 q9 y8 o3 t0 o5
             ·rcases step53 k (213) with t3|t3
              ·exact FQ.g16 _k40 7 u4 k4 k2 lm high.eq y0 wax0 wax1 q7 y6 q6 q9 y8 o3 o5 t3
              ·exact FQ.g16 _k40 8 u4 u6 u8 k4 k2 y0 wax1 q7 q5 y6 q6 q9 y8 o3 t0 t3
            ·rcases step53 a (0) with o5|o5
             ·exact FQ.g16 _k40 9 u4 u6 k4 k2 high.eq y0 wax1 q7 q5 y6 q6 q1 q9 y8 o3 o5
             ·exact FQ.g16 _k40 10 u4 k4 k2 lm high.eq y0 wax0 wax1 q7 y6 q6 q1 q9 y8 o3 o5
           ·exact False.elim (FQ.f6 _k26 2 u1 u2 u3 hg lm q6 w0)
          ·exact False.elim (FQ.f1 _k22 0 q4 m2)
        ·rcases step53 r (170) with q9|q9
         ·exact False.elim (FQ.f6 _k26 1 u2 u3 u8 hg ie lm q9)
         ·rcases h.vCases with y8|⟨y8,t9,m3,m4,m2,m5⟩
          ·rcases h.uCases with o3|⟨o3,w6,w0,w8,m0⟩
           ·rcases step53 p (286) with t0|t0
            ·rcases step53 i (0) with o5|o5
             ·exact False.elim (FQ.f8 _k28 6 x8 high.eq high.w5 y0 wax0 q6 q9 t0 o5)
             ·rcases step53 T (355) with t3|t3
              ·rcases step53 p (271) with t5|t5
               ·exact False.elim (FQ.f11 _k31 0 u2 un ie lm high.eq y0 wax0 q7 q6 q9 t3 t5)
               ·rcases step53 k (212) with w7|w7
                ·exact False.elim (FQ.f8 _k28 7 u2 u3 ie lm high.eq y0 wax0 w7)
                ·exact False.elim (FQ.f10 _k30 0 u1 un high.eq y0 wax0 q7 q6 t0 o5 t3 w7)
              ·rcases step53 k (212) with t5|t5
               ·exact False.elim (FQ.f8 _k28 7 u2 u3 ie lm high.eq y0 wax0 t5)
               ·exact FQ.g16 _k40 11 u4 k4 k2 x8 ie high.eq y0 wax0 wax1 q7 y6 q9 y8 o3 o5 t5
            ·rcases step53 i (0) with o5|o5
             ·exact FQ.g16 _k40 12 u4 k4 k2 x8 lm high.eq y0 wax0 wax1 y6 q6 q1 q9 y8 o3 o5
             ·exact FQ.g16 _k40 13 u4 k4 k2 ie lm high.eq y0 wax0 wax1 y6 q1 q9 y8 o3 t0 o5
           ·exact False.elim (FQ.f6 _k26 2 u1 u2 u3 hg lm q6 w0)
          ·exact False.elim (FQ.f2 _k23 4 un q1 m2)
       ·rcases h.uCases with q1|⟨q1,o1,t6,t8,w4⟩
        ·rcases step53 p (304) with q9|q9
         ·rcases step53 T (340) with y8|y8
          ·rcases step53 k (213) with o3|o3
           ·exact False.elim (FQ.f11 _k31 1 u2 un ie lm high.eq high.w5 y0 wax0 q7 q9 y8 o3)
           ·linarith only[u4,k4,k2,x8,ie,high.eq,high.w5,y0,wax0,wax1,q7,y6,q1,q9,y8,o3]
          ·rcases step53 k (213) with o3|o3
           ·exact FQ.g16 _k40 14 u4 u2 k4 k2 x8 ie high.eq high.w5 y0 wax0 wax1 q7 y6 q6 q1 o3
           ·exact FQ.g16 _k40 15 u4 u1 k4 k2 x8 ie high.eq y0 wax0 wax1 q7 y6 q6 q1 q9 o3
         ·rcases step53 k (213) with y8|y8
          ·exact FQ.g16 _k41 0 u4 u2 k4 k2 ie high.eq high.w5 y0 wax0 wax1 q7 y6 q6 q1 q9 y8
          ·rcases h.vCases with o3|⟨o3,w6,w0,w8,m0,x1⟩
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with t0|t0
            ·exact FQ.g17 _k44 5 u4 u0 u6 k4 k2 x8 ay high.eq y0 wax0 wax1 q7 y6 q6 q1 o3 t0
            ·rcases step53 T (347) with o5|o5
             ·exact FQ.g17 _k44 6 u4 u0 u6 k4 k2 ya y0 wax0 wax1 q7 y6 q6 q1 y8 o3 t0 o5
             ·exact FQ.g17 _k44 7 u4 u0 u6 k4 k2 x8 ya hg high.eq wax0 wax1 y6 q1 y8 o3 t0 o5
           ·exact False.elim (FQ.f1 _k22 0 q4 m0)
        ·rcases step53 k (213) with q9|q9
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with y8|y8
          ·exact False.elim (FQ.f9 _k29 2 u2 ay ie lm high.eq y0 wax0 q6 q9 y8)
          ·rcases step53 r (172) with o3|o3
           ·exact False.elim (FQ.f7 _k27 0 u2 ya hg ie lm q6 y8 o3)
           ·exact FQ.g16 _k41 1 u4 u2 k4 k2 x8 um ie high.eq high.w5 y0 wax0 wax1 q7 y6 q9 o3
         ·rcases step53 r (172) with y8|y8
          ·exact False.elim (FQ.f5 _k25 0 hg high.eq wax0 t6 q9 y8)
          ·rcases splitGap53 h.q.hp (by decide) (86) with o3|o3
           ·exact FQ.g16 _k41 2 u4 u6 k4 k2 x8 uv high.eq y0 wax0 wax1 q7 y6 q1 q9 y8 o3
           ·exact FQ.g16 _k41 3 u4 u0 u6 k4 k2 x8 uv high.eq y0 wax0 wax1 q7 y6 q1 q9 o3
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (85) with q5|q5
      ·rcases step53 r (170) with q6|q6
       ·exact False.elim (FQ.f7 _k27 1 u2 u3 u8 hg lm high.eq y4 q6)
       ·rcases h.vCases with q1|⟨q1,o1,t6,t8,w4,w9⟩
        ·rcases step53 p (798) with q9|q9
         ·exact False.elim (FQ.f9 _k29 3 u1 u2 u3 high.eq y0 wax0 y4 o0 q5 q9)
         ·rcases step53 k (213) with y8|y8
          ·exact FQ.g16 _k41 4 u4 k4 k2 ut high.eq y0 wax0 wax1 q4 y9 y5 q5 q6 q1 q9 y8
          ·exact FQ.g16 _k41 5 u4 u6 u8 k4 k2 ut y0 wax1 q4 o0 q0 y5 q5 q6 q1 y8
        ·exact False.elim (FQ.f7 _k27 2 u1 u3 hg high.eq high.w2 q5 q1 o1)
      ·rcases h.vCases with q6|⟨q6,y3,o2,o9,w3,t7⟩
       ·rcases h.highCash64 high with ⟨q1,o1⟩|q1|⟨q1,o1,t6,t8⟩|⟨q1,o1,t6,t8⟩
        ·exact False.elim (FQ.f1 _k22 1 q4 q1)
        ·exact FQ.g16 _k41 6 u4 u0 u6 k4 k2 ut high.eq y0 wax0 wax1 q4 o0 y5 q5 q6 q1
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
         ·exact False.elim (FQ.f2 _k23 5 ay o1 q9)
         ·rcases step53 p (829) with y8|y8
          ·exact FQ.g16 _k41 7 u4 k4 k2 ut ie high.eq y0 wax0 wax1 q4 y4 y5 q5 q6 t8 y8
          ·exact FQ.g16 _k41 8 u4 u0 u6 k4 k2 ut high.eq y0 wax0 wax1 q4 y4 y5 q6 o1 y8
        ·exact FQ.g16 _k41 9 u4 u6 k4 k2 ut high.eq y0 wax0 wax1 q4 y4 y5 q5 q6 t6 t8
       ·exact FQ.g16 _k41 10 u4 u6 k4 k2 x6 ie high.eq y0 wax0 wax1 o0 y5 q5 q6 y3 t7
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
      ·rcases step53 k (213) with q6|q6
       ·exact False.elim (FQ.f8 _k28 8 u1 lm high.eq y0 wax0 y4 q5 q6)
       ·exact FQ.g16 _k41 11 u4 u6 u8 k4 k2 ut hg high.eq wax0 wax1 q4 y9 o0 y5 q5 q6
      ·exact False.elim (FQ.f6 _k26 3 u1 u6 high.w2 y9 q5 q2)
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g16 _k41 12 u4 u0 u2 k4 k2 ut ie lm high.eq y0 wax0 wax1 q4 y4 o0 y5
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g16 _k41 12 u4 u0 u2 k4 k2 ut ie lm high.eq y0 wax0 wax1 q4 y4 o0 y5
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,y4⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0,t2⟩|⟨q4,y4,y9,o0,t2⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k22 0 q4 q0)
      ·rcases fee73 with ⟨q5,q2⟩
       ·rcases splitGap53 h.q.hp (by decide) (85) with q6|q6
        ·rcases splitGap53 h.modT (by decide) (215) with q1|q1
         ·exact FQ.g16 _k41 13 u4 u5 u8 k4 k2 av ie lm high.eq high.w2 y0 wax0 q7 q2 q6 q1
         ·exact FQ.g16 _k41 14 u4 u5 u8 k4 k2 x8 av ie lm high.eq high.w2 y0 wax0 q2 q6 q1
        ·rcases h.uCases with q1|⟨q1,o1,t6,t8,w4⟩
         ·exact FQ.g16 _k41 15 u4 u5 u0 u6 k4 k2 x8 ie lm high.eq y0 wax0 q7 q2 q6 q1
         ·rcases step53 k (277) with q9|q9
          ·exact FQ.g16 _k42 0 u4 u5 u2 k4 k2 x8 um ie high.eq high.w5 y0 wax0 q7 q2 q6 q9
          ·exact FQ.g16 _k42 1 u4 u5 u0 u6 k4 k2 x8 uv high.eq y0 eq7 q7 q2 q1 t6 q9
     ·rcases fee73 with ⟨q0,q7⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with q5|q5
       ·exact FQ.g16 _k42 2 u4 u5 u2 u8 k4 k2 ut ie high.eq high.w2 y0 wax0 q4 o0 q7 q5
       ·exact FQ.g16 _k42 3 u4 u5 u6 k4 k2 ut ie high.eq y0 wax0 q4 y4 y9 o0 q7 q5
     ·rcases fee73 with ⟨q0,q7⟩
      ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
       ·exact FQ.g16 _k42 4 u4 u5 u6 u8 k4 k2 ut lm high.eq y0 wax0 q4 y4 o0 q7 q5
       ·exact False.elim (FQ.f6 _k26 3 u1 u6 high.w2 y9 q5 q2)
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k42 5 u4 u5 u0 u2 k4 k2 ut ie lm high.eq y0 wax0 q4 y4 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k42 5 u4 u5 u0 u2 k4 k2 ut ie lm high.eq y0 wax0 q4 y4 o0 q7
    ·rcases h.mains60 high with ⟨q4,y4⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0,t2⟩|⟨q4,y4,y9,o0,t2⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k22 0 q4 q0)
      ·rcases fee73 with ⟨q5,q2⟩
       ·exact FQ.g16 _k42 6 u4 u5 u0 u6 k4 k2 x8 av ie lm high.eq high.w2 y0 ge8 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k42 7 u4 u5 u0 u6 u2 k4 k2 ut high.eq high.w2 y0 ge8 q4 y4 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k42 8 u4 u5 u6 k4 k2 ut ie lm high.w2 high.w5 y0 ge8 q4 y4 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k42 9 u4 u5 u0 u2 k4 k2 ut ie lm high.eq y0 ge8 q4 y4 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k42 9 u4 u5 u0 u2 k4 k2 ut ie lm high.eq y0 ge8 q4 y4 o0 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 y0 with q4|⟨q4,y4⟩|q4
   ·exact FQ.g16 _k42 10 u5 u0 u6 u2 k4 k5 k2 x9 x6 av la high.eq y0 o4 y2 q4
   ·exact FQ.g16 _k42 11 u0 u6 u2 k4 k5 k2 x9 x6 av la high.eq y0 o4 y2 q4 y4
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1,m1⟩|⟨q0,q7,y5,y1,m1⟩
    ·rcases h.cash67 with q5|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k22 0 q0 q5)
     ·exact FQ.g16 _k42 12 u5 u0 u6 k4 k2 x8 av ie lm high.eq high.w2 y0 o4 y2 q4 q2
    ·exact FQ.g16 _k42 13 u5 u0 u6 u2 k4 k2 ut high.eq high.w2 y0 o4 y2 q4 q0 q7 y1
    ·exact FQ.g16 _k42 14 u5 u6 k4 k2 ut ie lm high.w2 high.w5 y0 o4 y2 q4 q0 q7 y1
    ·exact FQ.g16 _k42 15 u5 u0 u2 k4 k2 ut ie lm high.eq y0 o4 y2 q4 q0 q7 y1
    ·exact FQ.g16 _k42 15 u5 u0 u2 k4 k2 ut ie lm high.eq y0 o4 y2 q4 q0 q7 y1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 y0 with q4|⟨q4,y4,y9⟩|q4
   ·exact FQ.g16 _k43 0 u5 u0 u6 u2 k4 k5 k2 x9 x6 av la high.eq y0 o4 y2 q4
   ·exact FQ.g16 _k43 1 u0 u6 k4 k5 k2 x9 x6 av lm la high.w2 y0 o4 y2 q4 y4
   ·exact FQ.g16 _k43 2 u5 u0 u8 k4 k2 x6 x8 av ie lm high.eq high.w2 y0 o4 y2 q4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k43 3 u5 u0 u6 k4 k5 k2 x9 x6 av lm la high.eq high.w2 y0 o4 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x142
section ProofsLocalPay71PriceProofG25663x70
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F661_2
open ProximityPrize.SubmissionBinaryLower.FQ.S
def j6:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def j7:=m 4 (a (s v3 v4) v7)
def j8:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def j9:=a (a (a (a (a (a (a (m 30000003000 (s v0 v1)) (m 30000003000 v1)) (m (-29999997000) v2)) (m (-1574756684) v3)) (m 27771392263 (s v4 v5))) (m (-26196619579) v6)) (m (-1574764684) (s v7 v5))) (m 919057829 v8)
def ja:=s (m 8 v3) (m 4 v7)
def jb:=m 2 (k 256)
def jc:=a (a j6 (k 21)) (m 15 v15)
def jd:=a (a j6 (k 31)) (m 15 v15)
def je:=m 4 (a (s v4 v7) v5)
def jf:=m 3 (k 256)
def jg:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def jh:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def ji:=m 5 (a (a ja v16) v6)
def jj:=m (-2) (k 256)
def jk:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def jl:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def jm:=m 4 (a (s v0 v1) v2)
def jn:=m 6 (k 256)
def jo:=s (m 4 v11) (m 2 (a v4 v0))
def jp:=s (s (s (a ji (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def jq:=s (a (m 3 v6) v2) (m 2 v0)
def jr:=s (s ja (k 34)) (m 31 v0)
def js:=s v4 v6
def jt:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def ju:=m (-6) (k 256)
def jv:=m (-3) (k 256)
def jw:=s v10 (m 2 v5)
def jx:=m 2 v11
def jy:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def jz:=m 2 (a (k 85) z1)
def fR:=L (k 2) v0
def d2:=L v0 z0
def hf:=L jb v0
def hN:=E v0 (k 256)
def fh:=L (k 256) v0
def fi:=L (m 4 v0) v1
def iE:=L v1 (k 256)
def iL:=L v1 jb
def iS:=L v1 jf
def l:=L z0 v0
def gr:=L v1 (k 355)
def gC:=L (m 4 (a (k 88) z1)) (s v1 (m 2 v0))
def gN:=L (m 4 (a (k 87) z1)) (s v1 (m 2 v0))
def fS:=L v1 z0
def h3:=L (a (s v0 (m 2 v1)) z1) v2
def h5:=L v2 (s v0 (m 2 v1))
def h6:=L jb jm
def ha:=L jm (k 256)
def fY:=E jm jb
def fZ:=L jf jm
def cN:=L v0 z1
def hh:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def hj:=L (a z0 z1) v2
def g0:=L (k 256) v1
def hn:=E v2 (s (a (m 2 v1) v0) v3)
def hr:=L z0 (s (a (s (m 2 v3) v2) v4) v0)
def hu:=L (m 2 (a (k 84) z1)) (s v3 v4)
def hy:=L v3 (k 170)
def hD:=E v2 (s (a (m 2 v1) v3) v4)
def hG:=E (m 4 (a (s v5 v4) v2)) jf
def hO:=E v3 z1
def hT:=L (k 4) (s (m 2 v5) v2)
def i0:=L (s v4 v0) (m 2 (k 115))
def cP:=L (a v1 v0) z1
def g:=L z0 v2
def fg:=L (k 256) v3
def ii:=L (a v1 v0) v4
def ij:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def ik:=L v5 (k 170)
def b3:=L z0 v1
def da:=L (a v2 v1) z1
def il:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def im:=L (s v4 v0) (m 2 (k 85))
def io:=L (k 3) v5
def cA:=L z0 v3
def gk:=L (k 256) v4
def ip:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def iq:=L (s v5 v0) (m 2 (k 84))
def ir:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def it:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def iu:=E v4 z1
def iv:=E v5 z1
def iw:=L (n v1) v3
def ix:=L (a (a (s (s (s (m 8 v3) (m 4 v4)) (k 34)) (m 31 v1)) v2) v5) v6
def iy:=L (a v1 v0) v5
def iz:=L v6 (k 10189)
def iA:=L v4 (n (k 2566))
def iB:=L (s v1 v2) v1
def iC:=L (a v4 v0) v5
def iD:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def iF:=L jz (s v6 v5)
def iG:=L (m 2 (a z1 z1)) (s v1 v2)
def iH:=L v6 (k 172)
def fj:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fk:=L (s (m 2 v5) (m 2 v2)) v6
def fl:=L v5 (a v7 v2)
def iI:=E je (k 256)
def fm:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def iJ:=E je jb
def iK:=L jf je
def iM:=L (m 2 v2) v3
def iN:=L (a (s (m 5 (s (s (s (m 8 v4) (m 4 v5)) (k 34)) (m 31 v1))) (m 40 v6)) (k 66)) (m 3 (a (a v7 (m 8 v3)) (m 4 v2)))
def iO:=L v3 z0
def iP:=L v5 (n (k 2566))
def iQ:=L v7 (k 10193)
def iR:=L (m 256 (a (n (k 49)) z1)) (m 4 (a js v5))
def fo:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def ef:=L (k 256) v6
def gl:=L (a v7 z1) v5
def fp:=E v5 (s (a (m 2 v6) v2) v7)
def iT:=E je (m 0 (k 256))
def iU:=E je (m 1 (k 256))
def iV:=E je (m 5 (k 256))
def iW:=L v4 (k 165)
def iX:=L (a v1 v0) v2
def iY:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def iZ:=E v6 (s (a (m 2 v4) v5) v3)
def j0:=E v4 (k 256)
def j1:=E (m 4 (a (s v7 v3) v6)) jn
def j2:=L v7 (k 212)
def gm:=L (a (a (s (s (s (m 8 v0) (m 4 v1)) (k 34)) (m 31 v2)) v3) v4) v5
def gn:=E v1 (s (a (m 2 v6) v3) v7)
def go:=L (m 5 v1) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v2)) (k 2))
def fq:=E v6 (k 256)
def gp:=E (m 4 (a (s v0 v7) v1)) jn
def gq:=L (s v7 v4) (m 2 (k 85))
def j3:=L v5 (k 283)
def j4:=L (a (k 212) z1) v0
def bo:=L v2 z0
def j5:=L (a (k 170) z1) v7
def gs:=L v5 (k 286)
def t:=L z0 v4
def gu:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def gv:=L (k 256) v7
def gw:=E v6 (s (a (m 2 v7) v3) v8)
def gx:=E (m 4 (a (s v5 v8) v6)) jf
def gy:=L (s v8 v0) (m 2 (k 114))
def gz:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def gA:=L (a v3 v0) v7
def gB:=E v5 (s (a (m 2 v6) v1) v8)
def gD:=E (m 4 (a (s v4 v8) v5)) jf
def gE:=L v8 (k 230)
def gF:=L (m 2 (a (k 114) z1)) (s v8 v7)
def gG:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def gH:=E v6 (s (a (m 2 v4) v2) v8)
def gI:=E (m 4 (a (s v5 v8) v6)) (m 5 (k 256))
def gJ:=L (s v8 v0) (m 2 (k 89))
def gK:=L v7 z0
def gL:=L v1 (a z1 (s v1 v2))
def gM:=L (a v3 v0) v4
def gO:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def gP:=E v7 (s (a (m 2 v6) v1) v5)
def gQ:=E (m 4 (a (s v8 v5) v7)) jn
def gR:=L jz (s v5 v4)
def gS:=L v8 (k 213)
def gT:=L (s v1 v2) (m 2 z1)
def gU:=L (a v2 v0) v3
def gV:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def gW:=E v7 (s (a (m 2 v5) v6) v4)
def gX:=E v5 (k 256)
def gY:=E (m 4 (a (s v8 v4) v7)) jn
def gZ:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def h0:=L (s v4 v3) (m 2 (k 85))
def h1:=L v10 (k 283)
def cm:=L (a (k 170) z1) v4
def h2:=L (s v9 (m 2 v1)) (m 4 (k 88))
def h:=T (a (a (a (a (a (a j9 (m 1296757304 v9)) (m 1910228523 v10)) (m 100 v11)) (m 1483879326 v12)) (m 334531139 v13)) (m 1003477568 v14)) z0
def b:=L z0 v8
def o:=L z0 v11
def D:=L z0 v9
def x:=L z0 v10
def bc:=L z0 v5
def cM:=L (m 2 v5) (a v4 v0)
def fT:=L (a v6 v5) (a v4 v0)
def J:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def fU:=L (m 2 v2) (a v3 v0)
def fV:=E (a (s v3 v4) v7) z0
def d:=L z0 v12
def be:=L z0 v13
def h4:=L z0 v14
def V:=L (k 256) v11
def bY:=L (m 0 (k 256)) v14
def i:=L (n (k 256)) v12
def bT:=L v6 z1
def c:=L (m 2 v5) v10
def bp:=L (a v2 v5) z1
def dn:=L v5 (a v3 v0)
def M:=L (a (a v6 v0) v2) z1
def f4:=L z0 (a (a v3 v7) v0)
def fW:=L j7 (n (k 256))
def f5:=L (m 3 j7) v13
def h7:=L jj v14
def h8:=L j7 jj
def h9:=L (a ju (m 1 j7)) v14
def f:=L z0 v6
def cE:=L (a v2 (m 3 v5)) v15
def z:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def w:=E j7 (k 256)
def A:=L (m (-4) (k 256)) v13
def ct:=L (s (a (a (s (m 5 (a (a ja v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def q:=L jv v14
def hb:=L jw (m 4 (k 130))
def hc:=L v3 (k 63)
def dp:=L (a (a jr v15) v6) v9
def hd:=L (a (k 63) z1) v3
def he:=L (m 4 (a (k 130) z1)) jw
def I:=L (a v0 v2) z1
def fX:=L z0 v15
def dK:=L (s (m 2 v7) (m 2 v0)) v15
def bP:=L (s (a (s (m 5 (a (a ja v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def b2:=L v15 (a (a (m 2 v4) v0) z1)
def j:=L v10 z0
def dL:=L v3 (s v15 (m 2 v7))
def d3:=L (a v4 (m 2 v7)) (m 2 v15)
def dM:=L (s j8 (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bZ:=L v15 z1
def f6:=L z0 (a jc jy)
def dN:=L z0 (a jc jt)
def dO:=L z0 (a jc jl)
def f7:=L z0 (a (m 6 jc) jg)
def f8:=L z0 (a (m 12 jc) jh)
def cu:=L (s j8 (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dP:=L z0 (a jd jy)
def dq:=L v7 (a v4 v0)
def dQ:=L z0 (a jd jt)
def dr:=L z0 (a jd jl)
def dR:=L z0 (a (m 6 jd) jg)
def dS:=L z0 (a (m 12 jd) jh)
def dT:=L (s j8 (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def cv:=L (s j8 (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def hg:=L z0 (a jc (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def cw:=L (s j8 (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def ca:=E j7 jb
def ch:=L (m (-8) (k 256)) v13
def bi:=L ju v14
def cx:=L jf j7
def cF:=L (m (-12) (k 256)) v13
def e:=T (a (a (a (a (a (a (a (a j9 (m 30000005000 v6)) (m 1296757304 v9)) (m 1910228523 v10)) (m (-14967156960) v11)) (m 100 v12)) (m 1483879326 v13)) (m 334531139 v14)) (m 1003477568 v15)) z0
def y:=L (n (k 256)) v13
def cy:=L (n v0) v3
def r:=L (a v0 v2) v6
def d4:=L (a (s (m 5 jr) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def cb:=L (a (m (-12) (k 256)) (m 3 j7)) v14
def bU:=L (s jx v0) v4
def cc:=L (a ju (m 1 j7)) v15
def N:=E v11 (k 256)
def dU:=L j7 (m 256 (n (k 49)))
def hi:=L v7 (n (k 2566))
def f9:=L (m 256 (a (n (k 49)) z1)) j7
def bw:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bH:=L (s v11 (k 256)) v8
def cd:=L (m (-12) (k 256)) v14
def bn:=L ju v15
def cG:=L jb v11
def bQ:=E v8 v11
def d5:=E v11 jf
def d6:=L jx (m 3 v8)
def dV:=L (m 4 (k 256)) v11
def dW:=L (m 4 (k 256)) v8
def hk:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dX:=L v11 v4
def dY:=L (a (k 256) v6) v4
def hl:=L jb j7
def g1:=L (s (m 3 j7) (m 15 (k 256))) v14
def bV:=E v3 (s v4 v7)
def ce:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def dZ:=L (m 2 v2) v4
def hm:=L (m 4 (k 256)) v13
def e0:=L (m 9 (k 256)) v14
def g2:=L jn v15
def e1:=E j7 jf
def d7:=L (m (-4) (k 256)) v15
def ho:=L (a (k 230) z1) v4
def bB:=L v5 z0
def hp:=L js (m 2 (k 115))
def g3:=L (m 2 (a (k 115) z1)) js
def fa:=E j7 (m 5 (k 256))
def cO:=L (m 0 (k 256)) v15
def hq:=L (m 2 (a (k 89) z1)) js
def U:=L z0 v16
def bf:=L (a (a jr v16) v6) v9
def g4:=L (a (n (k 2566)) z1) v7
def hs:=L v9 (k 10193)
def g5:=L (a (k 10189) z1) v9
def e2:=E v2 z1
def e3:=E v16 z1
def cf:=E v11 jb
def ds:=L v5 z1
def bb:=L (a v2 (m 3 v5)) v16
def ht:=L (a (s ji (m 18 v10)) (m 10 v5)) v9
def hv:=L j7 z0
def dt:=L (a jx v16) (a v7 v4)
def fb:=L v7 v4
def hw:=L (m 5 (k 256)) j7
def bx:=L (m (-4) (k 256)) v14
def du:=L (m 7 (k 256)) j7
def g6:=L (m (-5) (k 256)) v14
def e4:=L jo v16
def hx:=L v16 (k 256)
def e5:=L jb v13
def g7:=L jb v14
def hz:=L v16 jb
def g8:=L v16 (s (m 4 v11) (k 256))
def fc:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def hA:=L (a v4 z1) v7
def B:=E v7 (s (a jx v16) v4)
def hB:=L (m (-9) (k 256)) v14
def g9:=L (k 2) v10
def e6:=L (k 3) v16
def hC:=E j7 (m 4 (k 256))
def bC:=L jj v15
def hE:=L (a (k 165) z1) v3
def d8:=L (a z0 z1) v0
def cn:=L (s (a (a (s ji (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bD:=E j7 jn
def bE:=L jv v15
def e7:=L js (m 2 (k 85))
def ga:=L jw (m 4 (k 87))
def hF:=L v16 z0
def bj:=G (m 2 (s (m 3 v4) jx)) (a (m 3 (s v16 v0)) v6)
def hH:=L (a z0 z1) v16
def hI:=L (a (k 212) z1) v3
def fd:=L (m 4 (a (k 87) z1)) jw
def gb:=L (a (k 283) z1) v9
def hJ:=L (a (k 286) z1) v9
def gc:=L (a (k 352) z1) v10
def hK:=L jz js
def fe:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def hL:=L v3 (k 213)
def hM:=L (a (k 172) z1) v4
def hP:=L z1 v5
def hQ:=L (a (k 213) z1) v3
def d9:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def e8:=L jq jk
def cz:=L (s jp (m 20 jk)) (m 2 v9)
def hR:=L v9 (k 798)
def hS:=L (a (k 798) z1) v9
def co:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def e9:=L (s jp (m 20 jq)) (m 2 v9)
def ea:=L jk z0
def eb:=L (s (s (a ji (m 35 v6)) (k 25)) (m 21 v0)) v9
def ec:=L (m (-8) (k 256)) v14
def ed:=L (m 8 (k 256)) j7
def hU:=L j7 (m 9 (k 256))
def hV:=E j7 (m 10 (k 256))
def cq:=L (m 11 (k 256)) j7
def hW:=L js (m 2 (k 170))
def hX:=L (m 2 (a (k 170) z1)) js
def hY:=L v9 (k 373)
def hZ:=L v6 z0
def i1:=L (a (k 373) z1) v9
def gd:=L (a z0 z1) v6
def i2:=L v3 (k 362)
def i3:=L (a (k 362) z1) v3
def i4:=L (k 2) jq
def i5:=L j7 (m 15 (k 256))
def i6:=E j7 (m 16 (k 256))
def i7:=L (m 17 (k 256)) j7
def cH:=L (m 4 (s (s (a v16 jx) v7) v4)) v17
def i8:=L v17 (k 256)
def i9:=L v17 jb
def ia:=L v17 jf
def dv:=L (s v17 (k 256)) v13
def ib:=L (s v16 (k 256)) v13
def gf:=L (a jj (m 2 v16)) v15
def ee:=L (a jv (m 3 v17)) v14
def gg:=L jo v17
def ic:=L (m 4 v11) v13
def ie:=L (m 4 v11) v16
def gh:=L (a jj (m 2 v17)) v15
def gi:=L (a jv (m 3 v18)) v14
def ig:=L (m 4 (s (s (a v16 jx) v7) v4)) v18
def ff:=L jo v18
def gj:=L (a jj (m 2 v18)) v15
def ih:=L v18 (s (m 4 v11) (k 256))
def W:Int:=1296757304
def b0:Int:=6020865408
def b1:Int:=8903275956
def b4:Int:=2007186834
def b5:Int:=600
def b6:Int:=1838115658
def b7:Int:=200
def b8:Int:=2006955136
def b9:Int:=2967758652
def ba:Int:=669062278
def bd:Int:=5514346974
def bg:Int:=26196627579
def bh:Int:=12967573040
def bk:Int:=22376170533
def bl:Int:=8000
def bm:Int:=78589882737
def bq:Int:=1910228523
def br:Int:=3890271912
def bs:Int:=1000
def bt:Int:=10034775680
def bu:Int:=14838793260
def bv:Int:=3345311390
def bz:=-12180194698
def bA:Int:=78589890737
def bF:Int:=919057829
def bG:Int:=9190578290
def bI:Int:=1003477568
def bJ:Int:=1003593417
def bK:Int:=1483879326
def bL:Int:=2593514608
def bM:Int:=334531139
def bN:Int:=52393287158
def bO:Int:=5730685569
def bR:Int:=3010432704
def bS:Int:=4451637978
def bW:Int:=33366535888
def bX:Int:=67128511599
def cg:Int:=3276800693
def ci:Int:=1338124556
def cj:Int:=2757173487
def ck:Int:=4013910272
def cl:Int:=5935517304
def cp:Int:=3676231316
def cr:Int:=100099607664
def cs:Int:=7780543824
def cB:=-36540584094
def cC:Int:=19102285230
def cD:Int:=90426821368
def cI:=-60900973490
def cJ:Int:=25935146080
def cK:Int:=30133535289
def cL:Int:=648378652
def cQ:Int:=10374058432
def cR:Int:=104786510316
def cS:Int:=104786574316
def cT:Int:=111880852665
def cU:Int:=11410156263
def cV:Int:=1181071513
def cW:Int:=130983137895
def cX:Int:=142820168526
def cY:Int:=26458109078
def cZ:Int:=38033854210
def d0:Int:=522962998
def d1:Int:=9314188314
def db:Int:=103042304288
def dc:Int:=12041730816
def dd:Int:=155610924480
def de:Int:=15561095648
def df:Int:=157179781474
def dg:Int:=17806551912
def dh:Int:=22820312526
def di:Int:=25935162080
def dj:Int:=4014373668
def dk:Int:=77805454240
def dl:Int:=79374327234
def dm:Int:=9448540104
def dw:=-157179781474
def dx:Int:=11461371138
def dy:Int:=11871034608
def dz:Int:=12827943308
def dA:Int:=153935351696
def dB:Int:=192497632084
def dC:Int:=1945135956
def dD:Int:=19451359560
def dE:Int:=2676249112
def dF:Int:=36540584094
def dG:Int:=66752960106
def dH:Int:=7006749518
def dI:Int:=8027820544
def dJ:Int:=91818953276
def eg:=-9190578290
def eh:Int:=10035934170
def ei:Int:=103740632320
def ej:Int:=1047468048
def ek:Int:=11028693948
def el:Int:=11461291138
def em:Int:=116708205360
def en:Int:=12968638408
def eo:Int:=130023344364
def ep:Int:=157179605474
def er:Int:=157179861474
def es:Int:=1643647078
def et:Int:=164687993348
def eu:Int:=17360804562
def ev:Int:=177905045904
def ew:Int:=182069001558
def ey:Int:=18381156580
def ez:Int:=18485898621
def eA:Int:=190023338364
def eB:Int:=20069551360
def eC:Int:=210118792857
def eD:Int:=22820250526
def eE:Int:=29999997000
def eF:Int:=30104327040
def eG:Int:=31495133680
def eH:Int:=324189326
def eI:Int:=34740369518
def eJ:Int:=37859387112
def eK:Int:=38204570460
def eL:Int:=38902735120
def eM:Int:=44516379780
def eN:Int:=45640501052
def eO:Int:=484383838927
def eP:Int:=505727662596
def eQ:Int:=51172012128
def eR:Int:=5187029216
def eS:Int:=52131789659
def eT:Int:=5730645569
def eU:Int:=60444633678
def eV:Int:=65186512532
def eW:Int:=66081043551
def eX:Int:=6690622780
def eY:Int:=77542414689
def eZ:Int:=77805486240
def f0:Int:=78326859186
def f1:Int:=78589802737
def f2:Int:=79130623700
def f3:Int:=997737561951
def fr:=-133982141678
def fs:=-2199825437
def ft:=-24081129932
def fu:=-62475742174
def fv:=-85350592568
def fw:Int:=101410149263
def fx:Int:=127580890304
def fy:Int:=132290545390
def fz:Int:=133326266908
def fA:Int:=133505920212
def fB:Int:=166832679440
def fC:Int:=169205687790
def fD:Int:=173878571638
def fE:Int:=180853642736
def fF:Int:=194513675600
def fG:Int:=246137875863
def fH:Int:=255860060640
def fI:Int:=285640337052
def fJ:Int:=288162903369
def fK:Int:=291039199858
def fL:Int:=328129175648
def fM:Int:=329375986696
def fN:Int:=350856017622
def fO:Int:=371766453541
def fP:Int:=389027367200
def fQ:Int:=446183976048
@[reducible] def c0:List FQ.C:=[p [fR,d2] [1,1],p [d2,fR] [1,1],p [hf,hN] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fh,fi,iE] [4,1,1],p [fh,fi,iL] [4,1,1],p [fh,fi,iS] [4,1,1],p [l,gr,gC] [2,1,1],p [l,gN,fS] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [h3,h5] [1,1],p [h6,ha] [1,1],p [fY,fZ] [1,1],p [fZ,fY] [1,1],p [cN,hh,fS,hj] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [l,g0,hn,hr,hu,hy] [2,2,-1,1,1,4]]
@[reducible] def c4:List FQ.C:=[p [cN,g0,hD,hG,hO,hT,i0] [10,12,-6,1,-6,2,10],p [l,cP,g,fg,ii,ij,ik] [3,2,3,4,1,1,6],p [cN,b3,da,fg,il,im,io] [5,3,3,4,1,6,3],p [cN,b3,da,cA,gk,ip,iq] [5,3,3,3,4,1,6],p [cN,b3,ir,it,iu,iv] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [l,cP,g,iw,ix,iy,iz,iA] [39,38,1,8,1,1,1,4],p [l,iB,fg,iC,iD,iF,iG,iH] [3,3,4,3,1,2,3,8]]
@[reducible] def c6:List FQ.C:=[p [l,b3,da,cA,fj,fk,fl,iI,fm] [1,51,43,2,2,1,4,-1,1],p [l,b3,da,cA,fj,fk,fl,iJ,fm] [1,51,43,2,2,1,4,-1,1],p [l,b3,da,cA,fj,fk,fl,iK,fm] [1,51,43,2,2,1,4,1,1],p [l,cP,iM,iN,iO,iP,iQ,iR] [155,155,6,1,30,60,3,10],p [l,cP,g,cA,fo,ef,gl,fp,iT] [14,6,1,2,2,2,5,-1,1],p [l,cP,g,cA,fo,ef,gl,fp,iU] [14,6,1,2,2,2,5,-1,1],p [l,cP,g,cA,fo,ef,fp,iV,iW] [56,24,4,8,8,8,-4,-1,20],p [l,cP,iX,iY,iZ,j0,j1,j2] [12,8,4,4,12,8,-3,12],p [gm,gn,go,fq,gp,gq,j3,j4,bo] [3,3,1,10,1,5,3,28,98],p [gm,gn,go,fq,gp,gq,j5,gs,bo] [5,5,11,54,-10,27,28,5,210]]
@[reducible] def c7:List FQ.C:=[p [cN,b3,da,cA,t,gu,gv,gw,gx,gy] [10,14,6,6,2,2,12,-6,1,10],p [l,b3,g,gz,ef,gA,gB,gD,gE,gF] [14,6,2,2,12,6,-6,1,16,6],p [cN,b3,g,cA,gk,gG,gH,gI,gJ,gK] [8,8,4,4,12,2,-6,1,10,8],p [l,gL,gM,gO,gP,fq,gQ,gR,gS,gT] [3,1,3,1,4,4,-1,2,4,1]]
@[reducible] def c8:List FQ.C:=[p [l,b3,gU,gV,gW,gX,gY,gZ,h0,h1,cm,h2] [21,6,21,55,180,140,-30,3,49,3,19,12]]
@[reducible] def c9:List FQ.C:=[p [h,b,l,o,D,x,bc,cM,fT,J,fU,fV,d,be,h4] [1,bF,18803357921,100,W,bq,14999998500,bl,11196629079,14999990500,bl,1574764684,bK,bM,bI],p [h,b,l,D,x,bc,cM,fT,J,fU,fV,d,be,V,bY] [1,bF,18803357921,W,bq,14999998500,bl,11196629079,14999990500,bl,1574764684,bK,bM,100,bI],p [h,b,i,bT,l,o,D,c,bp,dn,M,f4,fW,f5,h7] [4,cp,cl,74291140448,45708807552,400,eR,7640914092,89504650132,32000,30495337868,cR,23757018595,ci,ck],p [h,b,i,bT,l,D,c,bp,dn,M,f4,fW,f5,V,bY] [4,cp,cl,74291140448,45708807552,eR,7640914092,89504650132,32000,30495337868,cR,23757018595,ci,400,ck],p [h,b,i,bT,l,o,D,c,bp,dn,M,f4,f5,h8,h9] [4,cp,cl,74291140448,45708807552,400,eR,7640914092,89504650132,32000,30495337868,cR,ci,19743108323,ck]]
@[reducible] def c10:List FQ.C:=[p [h,b,i,f,g,t,o,cE,J,z,w,A,ct,q,hb,hc] [2,b6,b9,145394337431,322607586138,191666633,b7,bh,331296365,184488707184,-32367221414,ba,bL,b8,6553601386,28877814704],p [h,b,i,l,g,o,dp,bc,cE,J,z,w,A,ct,q,hd] [4,cp,cl,71626361697,76745025324,400,cg,59749079006,dz,53474737084,38483797924,4781758511,ci,bq,ck,115451553772],p [h,b,i,f,g,t,o,dp,cE,M,J,z,w,A,q,he] [2,b6,b9,51329503511,93330838586,23533298105,b7,bL,bL,51521138144,ez,31122191296,-4399650874,ba,b8,3820457046],p [h,b,i,f,g,I,t,fX,dp,J,z,w,A,ct,V,bY] [4,cp,cl,104818929231,317380132553,43825192075,10632624541,dz,cg,42842112543,dA,ft,ci,bq,400,ck],p [h,b,i,f,g,o,cE,M,J,z,dK,w,A,bP,ct,q] [12,ek,dg,eO,f3,1200,eU,eC,eJ,eP,eu,fv,dj,cg,bO,dc],p [h,b,i,f,g,cE,M,J,z,dK,w,A,bP,ct,V,bY] [12,ek,dg,eO,f3,eU,eC,eJ,eP,eu,fv,dj,cg,bO,1200,dc],p [h,b,i,f,t,o,b2,c,M,J,w,A,bP,j,dL,q] [6,bd,b1,eI,f0,b5,em,eY,ev,ej,fu,b4,bL,eW,dd,b0],p [h,b,i,f,t,b2,c,M,J,w,A,bP,j,dL,V,bY] [6,bd,b1,eI,f0,em,eY,ev,ej,fu,b4,bL,eW,dd,b5,b0],p [h,b,i,f,g,t,o,c,z,w,A,j,d3,dM,q,bZ] [2,b6,b9,11497038754,28877842704,57056553350,b7,bg,57406491392,bz,ba,bk,10199481424,W,b8,bW],p [h,b,i,f,g,t,o,b2,c,M,z,w,A,j,q,f6] [2,b6,b9,123616616170,db,d0,b7,bh,bg,bW,dk,bz,ba,bk,b8,W],p [h,b,i,f,g,t,o,b2,c,M,z,w,A,j,q,dN] [2,b6,b9,45811177930,25236866048,cY,b7,bh,bg,bW,di,bz,ba,bk,b8,W],p [h,b,i,f,g,I,t,o,c,z,w,A,j,d3,q,dO] [2,b6,b9,51347361162,eQ,bW,dH,b7,bg,eL,bz,ba,bk,dD,b8,W],p [h,b,i,f,g,t,o,b2,c,M,z,w,A,j,q,f7] [6,bd,b1,150401106830,75710598144,dl,b5,cJ,bm,cr,eZ,cB,b4,bX,b0,cL],p [h,b,i,f,g,t,o,b2,c,M,z,w,A,j,q,f8] [6,bd,b1,176336252910,fx,dl,b5,bh,bm,cr,ei,cB,b4,bX,b0,eH],p [h,b,i,f,g,t,b2,c,M,z,w,A,j,dM,V,bY] [2,b6,b9,65262537490,db,d0,bh,bg,bW,dk,bz,ba,bk,W,b7,b8],p [h,b,i,f,t,o,c,J,z,w,A,j,cu,q,dP,bZ] [10,bG,bu,136818110830,331978669950,bs,126681633975,4301503920,185037642720,cI,bv,107579348745,2549870356,bt,3933916164,115835272320]]
@[reducible] def c11:List FQ.C:=[p [h,b,i,f,t,o,b2,c,M,J,dq,w,A,j,q,dN] [2,b6,b9,33192744906,13141380022,b7,bh,12879898523,bW,13316729056,di,bz,ba,9059441477,b8,W],p [h,b,i,f,g,t,o,c,M,z,w,A,j,cu,q,dO] [2,b6,b9,29601711630,12269293008,39425682118,b7,bg,20398962848,di,bz,ba,bk,cL,b8,cL],p [h,b,i,f,t,o,b2,c,M,J,dq,w,A,j,q,f7] [6,bd,b1,112545807758,39424140066,b5,cJ,38639695569,cr,39950187168,eZ,cB,b4,27178324431,b0,cL],p [h,b,i,f,t,o,b2,c,M,J,dq,w,A,j,q,f8] [6,bd,b1,112545807758,39424140066,b5,bh,38639695569,cr,39950187168,ei,cB,b4,27178324431,b0,eH],p [h,b,i,f,t,o,x,c,J,z,w,A,cu,q,dQ,bZ] [10,bG,bu,18800625910,292639508310,bs,10438136175,8664149055,122318988840,27680996160,cI,bv,2549870356,bt,3933916164,115835272320],p [h,b,i,f,o,b2,c,M,J,z,dq,w,A,j,q,f6] [2,b6,b9,72095464026,b7,bh,25673664581,bW,d0,25761339098,52044115142,bz,ba,21853207535,b8,W],p [h,b,i,f,g,I,t,o,c,z,w,A,j,cu,q,dr] [2,b6,b9,9202748782,12269293008,20398962848,39425682118,b7,bg,di,bz,ba,bk,cL,b8,cL],p [h,b,i,f,t,o,x,bc,J,z,w,A,cu,q,dR,bZ] [65,59738758885,96452156190,151708439645,1784139319095,6500,124164853995,44722708845,873751750740,101248151760,-395856327685,21744524035,18541115396,65226041920,3933916164,713590108440],p [h,b,i,f,t,o,x,c,J,z,w,A,cu,q,dS,bZ] [70,64334048030,103871552820,111934800550,1969798234890,7000,73066953225,60649043385,856232921880,193766973120,-426306814430,23417179730,21783008656,70243429760,1966958082,732168582960],p [h,b,i,g,I,b2,x,bc,M,J,w,A,bP,cu,V,bY] [1,bF,bK,26108953062,10919907704,10806316200,bq,17551584219,1440830560,21874105899,-5369677069,bM,144084056,432252568,100,bI],p [h,b,i,g,I,t,o,c,M,z,w,A,j,d3,dT,q] [2,b6,b9,eQ,26359818370,dH,b7,bg,7006717518,eL,bz,ba,bk,dD,W,b8],p [h,b,i,g,I,t,c,M,z,w,A,j,d3,dT,V,bY] [2,b6,b9,eQ,26359818370,dH,bg,7006717518,eL,bz,ba,bk,dD,W,b7,b8],p [h,b,i,f,g,t,o,c,z,w,A,j,cv,q,dP,bZ] [10,bG,bu,240886097040,67893102840,336280173870,bs,cW,236035049840,cI,bv,cT,1274935178,bt,5208851342,154083327660],p [h,b,i,f,g,I,t,o,b2,c,z,w,A,j,q,f6] [2,b6,b9,90250080282,db,bW,d0,b7,bh,bg,dk,bz,ba,bk,b8,W],p [h,b,i,f,t,o,b2,c,M,J,w,A,j,q,hg,dN] [2,b6,b9,26708954386,19625170542,b7,25935154080,6396108003,20398954848,19800519576,bz,ba,2575650957,b8,648379052,648378252],p [h,b,i,f,g,I,t,o,c,z,w,A,j,cv,q,dO] [22,20219272238,32645345172,fN,fQ,fL,fK,2200,fJ,fP,fr,7359685058,fG,br,22076506496,cQ]]
@[reducible] def c12:List FQ.C:=[p [h,b,i,f,t,o,x,c,J,z,w,A,cv,q,dQ,bZ] [10,bG,bu,50674005360,318138211870,bs,10438136175,8664149055,122318988840,27680996160,cI,bv,1274935178,bt,5208851342,154083327660],p [h,b,i,f,g,I,t,o,b2,c,z,w,A,j,q,dN] [2,b6,b9,12444642042,25236866048,bW,cY,b7,bh,bg,di,bz,ba,bk,b8,W],p [h,b,i,f,g,I,t,o,b2,c,z,w,A,j,q,f7] [6,bd,b1,50301499166,75710598144,cr,dl,b5,cJ,bm,eZ,cB,b4,bX,b0,cL],p [h,b,i,f,g,I,t,o,b2,c,z,w,A,j,q,f8] [6,bd,b1,76236645246,fx,cr,dl,b5,bh,bm,ei,cB,b4,bX,b0,eH],p [h,b,i,f,g,I,t,o,c,z,w,A,j,cv,q,dr] [22,20219272238,32645345172,fN,fQ,fL,fK,2200,fJ,fP,fr,7359685058,fG,br,22076506496,cQ],p [h,b,i,f,t,o,x,bc,J,z,w,A,cv,q,dR,bZ] [125,114882228625,185484915750,776668478905,3716285081275,12500,238778565375,200104380985,1737341414180,137658398320,-761262168625,41816392375,18541115396,125434696000,10417702684,1899997339040],p [h,b,i,f,t,o,x,c,J,z,w,A,cv,q,dS,bZ] [130,119477517770,192904312380,736894839810,4031619727470,13000,135695770275,112633937715,1590146854920,359852950080,-791712655370,43489048070,21783008656,130452083840,5208851342,1950994746160],p [h,b,i,g,I,b2,x,bc,M,J,w,A,bP,cv,V,bY] [15,13785867435,22258189890,274926102570,172443666920,252867782280,28653427845,3922222485,155610754480,198435818085,-71900104675,5017967085,3890271112,3890273112,1500,15052163520],p [h,b,i,f,g,t,o,c,z,w,A,j,cw,q,dP,bZ] [30,27571734870,eM,614288800990,127183197840,1110835335850,3000,392949413685,657107742400,-182702920470,eh,335642557995,5099740712,eF,14351618848,500498038320],p [h,b,i,f,g,I,t,o,c,z,w,A,j,cw,q,dO] [10,bG,bu,fC,fH,fB,fy,bs,cW,fF,cI,bv,cT,dC,bt,4538650564],p [h,b,i,f,t,o,x,c,J,z,w,A,cw,q,dQ,bZ] [30,27571734870,eM,120148636630,0xf007119eb2,3000,31314408525,25992447165,366956966520,83042988480,-182702920470,eh,5099740712,eF,14351618848,500498038320],p [h,b,i,f,g,I,t,o,c,z,w,A,j,cw,q,dr] [10,bG,bu,fC,fH,fB,fy,bs,cW,fF,cI,bv,cT,dC,bt,4538650564],p [h,b,i,f,t,o,x,bc,J,z,w,A,cw,q,dR,bZ] [95,87310493755,140968535970,464188459275,3121034508105,9500,181471709685,122413544915,1305546582460,119453275040,-578559248155,31780458205,18541115396,95330368960,7175809424,1584910454680],p [h,b,i,f,t,o,x,c,J,z,w,A,cw,q,dS,bZ] [50,45952891450,74193966300,212207410090,1718184577150,5000,52190680875,43320745275,611594944200,138404980800,-304504867450,16726556950,10891504328,50173878400,1793952356,834163397200],p [h,b,i,g,I,b2,x,bc,M,J,w,A,bP,cw,V,bY] [3,cj,bS,58875493626,38703195922,58354102680,bO,784444497,30797961470,39687163617,-15028399787,bJ,648378452,972568278,300,bR],p [h,b,i,f,g,t,fX,o,dp,M,J,z,ca,ch,ct,bi] [4,cp,cl,148644121306,317380132553,10632624541,dz,400,cg,43825192075,42842112543,dA,ft,ci,bq,ck]]
@[reducible] def c13:List FQ.C:=[p [h,b,i,f,g,o,cE,M,J,z,dK,ca,ch,bP,ct,bi] [12,ek,dg,eO,f3,1200,eU,eC,eJ,eP,eu,fv,dj,cg,bO,dc],p [h,b,i,f,t,o,b2,c,M,J,ca,ch,bP,j,dL,bi] [6,bd,b1,eI,f0,b5,em,eY,ev,ej,fu,b4,bL,eW,dd,b0],p [h,b,i,f,g,t,o,b2,c,M,z,ca,ch,j,dM,bi] [2,b6,b9,65262537490,db,d0,b7,bh,bg,bW,dk,bz,ba,bk,W,b8],p [h,b,i,g,I,o,b2,x,bc,M,J,ca,ch,bP,cu,bi] [1,bF,bK,26108953062,10919907704,100,10806316200,bq,17551584219,1440830560,21874105899,-5369677069,bM,144084056,432252568,bI],p [h,b,i,g,I,t,o,c,M,z,ca,ch,j,d3,dT,bi] [2,b6,b9,eQ,26359818370,dH,b7,bg,7006717518,eL,bz,ba,bk,dD,W,b8],p [h,b,i,f,g,I,t,o,b2,c,z,ca,ch,j,bi,dP] [2,b6,b9,90250080282,db,bW,d0,b7,bh,bg,dk,bz,ba,bk,b8,W],p [h,b,i,f,g,I,t,o,b2,c,z,ca,ch,j,bi,dQ] [2,b6,b9,12444642042,25236866048,bW,cY,b7,bh,bg,di,bz,ba,bk,b8,W],p [h,b,i,f,g,I,t,o,c,z,ca,ch,j,cv,bi,dr] [22,20219272238,32645345172,fN,fQ,fL,fK,2200,fJ,fP,fr,7359685058,fG,br,22076506496,cQ],p [h,b,i,f,g,I,t,o,b2,c,z,ca,ch,j,bi,dR] [6,bd,b1,50301499166,75710598144,cr,dl,b5,cJ,bm,eZ,cB,b4,bX,b0,cL],p [h,b,i,f,g,I,t,o,b2,c,z,ca,ch,j,bi,dS] [6,bd,b1,76236645246,fx,cr,dl,b5,bh,bm,ei,cB,b4,bX,b0,eH],p [h,b,i,f,g,I,t,o,c,z,ca,ch,j,cw,bi,dr] [10,bG,bu,fC,fH,fB,fy,bs,cW,fF,cI,bv,cT,dC,bt,4538650564],p [h,b,i,f,g,I,t,o,dp,cE,J,z,cx,cF,ct,bi] [4,cp,cl,85577014269,291724245937,43825192075,29874539503,400,cg,dz,23600197581,dA,24081129932,ci,bq,ck],p [h,b,i,f,g,o,cE,M,J,z,dK,cx,cF,bP,ct,bi] [12,ek,dg,eO,f3,1200,eU,eC,eJ,eP,eu,85350592568,dj,cg,bO,dc],p [h,b,i,f,t,o,b2,c,M,J,cx,cF,bP,j,dL,bi] [6,bd,b1,eI,f0,b5,em,eY,ev,ej,62475742174,b4,bL,eW,dd,b0],p [h,b,i,f,g,t,o,b2,c,M,z,cx,cF,j,dM,bi] [2,b6,b9,65262537490,db,d0,b7,bh,bg,bW,dk,12180194698,ba,bk,W,b8],p [h,b,i,g,I,o,b2,x,bc,M,J,cx,cF,bP,cu,bi] [1,bF,bK,26108953062,10919907704,100,10806316200,bq,17551584219,1440830560,21874105899,5369677069,bM,144084056,432252568,bI]]
@[reducible] def c14:List FQ.C:=[p [h,b,i,g,I,o,c,J,z,dq,cx,cF,j,d3,dT,bi] [2,b6,b9,65185447164,bW,b7,19189878061,dH,38902703120,32000,12180194698,ba,15369421015,dD,W,b8],p [h,b,i,g,I,o,b2,x,bc,M,J,cx,cF,bP,cv,bi] [15,13785867435,22258189890,274926102570,172443666920,1500,252867782280,28653427845,3922222485,155610754480,198435818085,71900104675,5017967085,3890271112,3890273112,15052163520],p [h,b,i,g,I,o,b2,x,bc,M,J,cx,cF,bP,cw,bi] [3,cj,bS,58875493626,38703195922,300,58354102680,bO,784444497,30797961470,39687163617,15028399787,bJ,648378452,972568278,bR],p [e,b,y,bT,g,cy,d,c,r,d4,cb,bU,cc,j,N,dU] [6,bd,b1,356354247188,199174577714,dd,b5,94150970385,379174559714,bL,b4,1568888994,b0,144933949839,86665163772,3287294156],p [e,b,y,bT,g,d,c,V,r,d4,cb,bU,cc,j,hi,f9] [6,bd,b1,356354247188,199174577714,b5,94150970385,224556685188,379174559714,bL,b4,157179813474,b0,144933949839,dd,35615436964],p [e,y,l,b3,bw,d,D,x,c,bp,bH,V,r,w,cd,bU,bn] [3,bS,eD,bl,bl,300,br,eT,40000,f1,cj,115035484081,cU,cV,bJ,bA,bR],p [e,y,l,b3,bw,d,D,x,c,bp,r,w,cd,bU,cG,bQ,bn] [3,bS,eD,bl,bl,300,br,eT,40000,f1,cU,cV,bJ,bA,115035484081,-2757173487,bR],p [e,y,l,b3,bw,d,D,x,c,bp,r,w,cd,bU,d5,d6,bn] [3,bS,eD,bl,bl,300,br,eT,40000,f1,cU,cV,bJ,bA,-114116426252,bF,bR],p [e,y,l,b3,bw,d,D,x,c,bp,r,w,cd,bU,dV,dW,bn] [3,bS,eD,bl,bl,300,br,eT,40000,f1,cU,cV,bJ,bA,112278310594,cj,bR],p [e,l,b3,d,D,c,bp,bH,V,r,hk,dX,dY,hl,g1,be,bn] [1,37623813467,2000,100,W,bq,bk,bF,8328099402,7623818467,2000,22376198533,3820431046,609903246,bM,bK,bI],p [e,b,f,l,d,D,x,cM,r,bV,ce,dZ,N,hm,e0,g2] [6,bd,192000,124230207789,b5,cs,dx,bm,22820120526,dm,16000,78589898737,89802941760,b1,b4,b0],p [e,b,y,l,b3,bw,d,D,x,N,e1,bi,d7,ho,bo,bB,hp] [3,cj,bS,89999985000,bl,bl,300,br,bO,44901470880,cV,bJ,bR,90000047000,89999959000,bm,cU],p [e,b,y,f,l,b3,bw,d,D,x,N,e1,bi,d7,bo,bB,g3] [3,cj,bS,90000047000,89999985000,bl,bl,300,br,bO,44901470880,cV,bJ,bR,89999959000,bm,bA],p [e,b,y,l,g,b3,bw,d,D,x,r,N,fa,bY,cO,hq,bB] [3,cj,bS,180000032000,88000,bl,bl,300,br,bO,90000047000,44901470880,cV,bJ,bR,bA,bm]]
@[reducible] def c15:List FQ.C:=[p [e,y,bT,g,U,cy,d,bf,c,bH,r,cb,bU,cc,j,g4,dU] [8,dy,333360197680,134161363480,cQ,236373155564,800,cQ,cR,7352462632,374161339480,dE,56192396524,dI,89504682132,111884390380,25438117515],p [e,y,bT,g,U,cy,d,bf,c,bH,V,r,cb,bU,cc,j,f9] [2,b9,83340049420,33540340870,bL,31122191296,b7,bL,bg,b6,55942195190,93540334870,ba,42019196726,b8,bk,633245020],p [e,b,y,bT,g,U,cy,d,bf,c,r,cb,cc,j,N,hs,dU] [4,cp,cl,965044836634,886455017897,bg,314359562948,400,bg,52393255158,0xea5564a2c9,ci,ck,44752341066,59868627840,21009598363,19743108323],p [e,b,y,U,cy,d,bf,c,r,cb,cc,j,g5,N,g4,bo,dU] [76,69848395004,112774828776,15213505684,2112652349476,7600,15213505684,995471848002,304270797680,25424366564,76264295168,850294480254,83340049420,1137503928960,1930089673268,1975728974320,375119058137],p [e,b,y,U,cy,d,bf,c,V,r,cb,bU,cc,j,g5,bo,f9] [38,34924197502,56387414388,7606752842,91281338104,3800,7606752842,497735924001,1361337708788,152135398840,12712183282,965044836634,38132147584,425147240127,41670024710,987864487160,53701680090],p [e,b,y,I,d,bf,dn,V,r,d4,cb,bU,cc,j,e2,e3,bB] [1,bF,bK,48160786165,100,821823539,19360565768,11854159286,4625208960,158311255,bM,13410658123,bI,1889241597,-22785998125,-821823539,8735796871],p [e,y,g,I,U,cy,d,bf,c,r,d4,cb,bU,cc,j,cf,bQ] [2,b9,45571996250,96321572330,es,38721131536,b7,es,28096362639,9250417920,316622510,ba,26821316246,b8,31874845833,-25546434230,-1838115658],p [e,y,g,I,U,cy,d,bf,c,r,d4,cb,bU,cc,j,d5,d6] [6,b1,136715988750,288964716990,4930941234,116163394608,b5,4930941234,84289087917,27751253760,949867530,b4,80463948738,b0,95624537499,-74801187032,b6],p [e,y,bT,g,U,cy,d,bf,c,r,d4,cb,bU,cc,j,dV,dW] [2,b9,96321572330,45571996250,es,38721131536,b7,es,28096362639,105571990250,316622510,ba,26821316246,b8,31874845833,23708318572,b6],p [e,y,g,I,d,D,bf,ds,bb,dn,bH,V,r,cb,bU,cc,ht] [6,b1,85695828479,223514940185,b5,647236304,6496564679,5608105804,9680278884,116163394608,bd,152628705090,32500591410,b4,118458649938,b0,636742841],p [e,y,f,l,U,b3,bw,d,D,x,bc,bb,bH,V,hv,cb,dt,cc] [10,bu,cZ,cX,dG,bN,bN,bs,bh,cC,d1,cD,bG,fD,10062825439,bv,df,bt],p [e,y,f,l,U,b3,bw,d,D,x,bc,bb,bH,V,w,cd,dt,bn] [10,bu,cZ,cX,dG,bN,bN,bs,bh,cC,d1,cD,bG,fD,cK,bv,df,bt],p [e,y,f,l,U,b3,bw,d,D,x,bc,bb,w,cd,dt,cG,bQ,bn] [10,bu,cZ,cX,dG,bN,bN,bs,bh,cC,d1,cD,cK,bv,df,fD,eg,bt],p [e,y,f,l,U,b3,bw,d,D,x,bc,bb,w,cd,dt,d5,d6,bn] [30,eM,114101562630,428460505578,200258880318,er,er,3000,38902719120,57306855690,27942564942,271280464104,90400605867,eh,471539344422,-512445136624,bG,eF],p [e,y,f,l,U,b3,bw,d,D,x,bc,bb,w,cd,dt,dV,dW,bn] [10,bu,cZ,cX,dG,bN,bN,bs,bh,cC,d1,cD,cK,bv,df,et,bG,bt],p [e,y,l,d,bf,c,bp,bb,bH,V,r,dX,dY,fb,g1,cx,bn] [1,bK,17867651,100,W,bq,ez,W,bF,1844300882,10217341075,15892400013,5117198350,de,bM,3203418854,bI]]
@[reducible] def c16:List FQ.C:=[p [e,y,l,d,bf,c,bp,bb,bH,V,r,dX,dY,fb,hw,bx,bn] [1,bK,17867651,100,W,bq,ez,W,bF,1844300882,10217341075,15892400013,5117198350,de,2199825437,bM,bI],p [e,y,l,d,bf,c,bp,bb,bH,V,r,dX,dY,fb,du,cd,bn] [1,bK,17867651,100,W,bq,ez,W,bF,1844300882,10217341075,15892400013,5117198350,de,2199825437,bM,bI],p [e,b,l,d,D,x,c,bp,V,r,bV,ce,be,g6,e4,hx,d7] [6,bd,eN,b5,cs,el,80000,ep,224556621188,dh,dm,16000,b1,b4,bA,bA,b0],p [e,b,l,d,D,x,c,bp,V,r,bV,ce,e5,g7,e4,hz,cO] [6,bd,eN,b5,cs,el,80000,ep,224556621188,dh,dm,16000,b1,b4,bA,bA,b0],p [e,b,l,d,D,x,c,bp,r,bV,ce,N,e5,e0,e4,g8,cO] [6,bd,eN,b5,cs,el,80000,ep,dh,dm,16000,89802941760,b1,b4,bA,bA,b0],p [e,b,g,b3,bw,d,D,x,bb,V,r,fc,hA,B,ca,be,hB,bn] [6,bd,225640709052,127606792842,7606760842,b5,cs,dx,52393255158,134983600556,82820328526,60000016000,90427011368,-112393271158,36165523447,b1,b4,b0],p [e,b,y,f,l,b3,bw,d,D,ds,V,B,e1,bi,d7,bo,g9,e6] [10,bG,bu,cZ,cX,bN,bN,bs,bh,261966275790,et,dw,cK,bv,bt,cD,cC,df],p [e,b,y,l,d,x,bf,r,B,N,e1,bi,d7,e2,e3,bB,g3] [1,bF,bK,47032458960,100,bq,W,57231932384,de,46089348256,fs,bM,bI,-27231935384,14264338344,bg,eS],p [e,b,f,l,U,b3,d,D,x,bc,bb,V,fc,B,hC,be,q,bC] [10,bG,90427141368,90426881368,14359672948,cS,bs,bh,cC,d1,cD,et,bN,dw,cK,bu,bv,bt],p [e,b,y,I,U,d,D,c,bb,V,r,B,fa,bY,cO,hE,d8] [8,7352462632,dy,149903104544,45116722228,800,cQ,15281828184,59669788088,89835764952,30427083368,-104786510316,29346156947,dE,dI,cS,420330211912],p [e,b,y,f,l,b3,bw,d,D,ds,bp,V,B,fa,bY,cO,g9,e6] [10,bG,bu,cZ,cX,bN,bN,bs,bh,171539454422,cD,et,dw,cK,bv,bt,cC,df],p [e,b,l,d,B,N,be,bx,cn,bD,bE,e7,ga,cm,bo,bB,hF] [1,bF,92244353592,100,77805446240,170578049440,bK,bM,W,-12573883869,bI,10287171941,cg,166159545920,eE,19782655925,71321659720],p [e,b,d,bj,B,N,bD,be,bx,cn,bE,e7,ga,cm,bo,bB,hH] [1,bF,100,30748117864,77805446240,47585577984,-12573883869,bK,bM,W,bI,41035289805,cg,12418956600,eE,19782655925,20922693872],p [e,b,d,bf,r,B,N,bD,be,bx,cn,bE,cm,bo,bB,hI,d8] [4,cp,400,cg,28041484992,dz,85524514456,11195722165,cl,ci,bq,ck,f2,91958503008,85684225086,141107408388,138151644613],p [e,b,d,r,bj,B,N,bD,be,bx,bE,fd,gb,cm,bo,bB,d8] [3,cj,300,11410164263,bl,24000,44901486880,1181067513,bS,bJ,bR,bO,br,bm,78589826737,bX,fw],p [e,b,d,bf,bj,B,N,bD,be,bx,bE,e7,fd,cm,bo,bB,d2] [1,bF,100,W,4754779448,de,27070230464,fs,bK,bM,bI,9854922173,bq,33458035144,eE,bk,24463811768]]
@[reducible] def c17:List FQ.C:=[p [e,b,d,r,bj,B,N,bD,be,bx,bE,fd,cm,bo,bB,hJ,d8] [3,cj,300,11410164263,bl,24000,44901486880,1181067513,bS,bJ,bR,bO,bm,78589826737,bX,br,fw],p [e,b,d,bf,bj,B,N,bD,be,bx,bE,e7,cm,bo,bB,gc,d2] [1,bF,100,W,4754779448,de,27070230464,fs,bK,bM,bI,9854922173,33458035144,eE,bg,bq,24463811768],p [e,b,d,r,bj,B,N,bD,be,bx,bE,gb,cm,bo,bB,gc,d8] [3,cj,300,11410164263,bl,24000,44901486880,1181067513,bS,bJ,bR,br,bm,78589826737,bm,bO,fw],p [e,b,f,l,d,bf,r,bj,B,N,bD,be,bx,cn,bE,hK,bB] [4,cp,34207923488,89002739233,400,cg,119999988000,47035802796,dA,179596120048,ft,cl,ci,bq,ck,f2,85684225086],p [e,b,g,d,bf,ds,r,B,fe,N,bD,be,bx,cn,bE,hL,hM] [48,44114775792,1711120808,4800,39321608316,0xef662232e8,1441710976808,153935319696,552606578452,3236720487280,-556409557085,71226207648,16057494672,22922742276,48166923264,0xf911b5eb34,1502174062852],p [e,b,f,l,d,bf,bp,B,N,bD,be,bx,cn,bE,hP,e6,hQ] [8,7352462632,56082969984,220220319242,800,6553601386,239999976000,-53474737084,12787781512,42174100255,dy,dE,3820457046,dI,68631525828,f2,361345440476],p [e,b,g,I,d,c,B,N,bD,be,bx,j,d9,e8,cz,bE,hR] [10,bG,2348382185796,2399093778076,bs,cW,1309831618950,2769334807500,-519995739870,bu,bv,cT,536610609650,249288377720,52393263158,bt,dJ],p [e,b,d,c,bj,B,N,bD,be,bx,j,d9,cz,bE,cm,bo,d2] [10,bG,bs,cW,23689193436,197628493154,450171782164,cI,bu,bv,cT,61723047646,6483786520,bt,194013593036,299999970000,43386584148],p [e,b,d,c,r,B,N,bD,be,bx,j,d9,bE,cm,bo,hS,d8] [2,b6,b7,bg,7606762842,bl,29934329920,787378342,b9,ba,bk,bl,b8,52393263158,52393231158,bL,67606768842],p [e,b,I,d,x,r,B,co,N,bD,be,bx,cz,bE,e2,e3,bB] [3,cj,32417334548,300,bO,cU,25673672581,eS,96248816042,-18270292047,bS,bJ,dC,bR,-162354658447,6222313021,bm],p [e,b,bT,U,d,c,bj,B,N,bD,be,bx,j,e9,bE,bo,d2] [6,bd,41756055175,784444497,b5,bm,91034508779,233416362720,dB,cB,b1,b4,bX,br,b0,257805420240,100884052161],p [e,b,f,g,d,c,r,bj,B,N,bD,be,bx,j,ea,eb,bE] [2,b6,en,eo,b7,bg,eA,eV,ew,fz,-25147767738,b9,ba,bk,cY,bL,b8],p [e,b,y,f,U,d,bf,bb,r,bj,B,co,N,du,ec,cn,bn] [84,77200857636,124645863384,fO,168453916185,8400,68812814553,599789575602,1419185715894,1202080984603,3107386271490,125256114126,2663689789208,505703728572,28100615676,40114798983,84292115712],p [e,b,y,g,I,d,c,r,B,co,N,du,ec,j,e8,cz,bn] [6,bd,b1,299820064810,52390043054,b5,bm,47709564610,51347345162,dJ,dB,dF,b4,bX,12444626042,br,b0],p [e,b,y,bT,d,c,r,bj,B,co,fe,N,du,ec,j,e9,bn] [6,bd,b1,142640107336,b5,bm,cr,14534935982,4702088826,39426453144,37857564150,dB,dF,b4,bX,br,b0],p [e,b,y,f,g,d,c,r,bj,B,N,du,ec,j,ea,eb,bn] [2,b6,b9,en,eo,b7,bg,eA,eV,ew,fz,25147767738,ba,bk,cY,bL,b8]]
@[reducible] def c18:List FQ.C:=[p [e,b,y,f,U,d,bf,bb,r,bj,B,co,N,cd,ed,cn,bn] [84,77200857636,124645863384,fO,168453916185,8400,68812814553,599789575602,1419185715894,1202080984603,3107386271490,125256114126,2663689789208,28100615676,505703728572,40114798983,84292115712],p [e,b,y,g,I,d,c,r,B,co,N,cd,ed,j,d9,cz,bn] [6,bd,b1,262486186684,64834669096,b5,bm,10375686484,51347345162,dJ,dB,b4,dF,bX,12444626042,br,b0],p [e,b,y,bT,d,c,r,bj,B,co,fe,N,cd,ed,j,e9,bn] [6,bd,b1,142640107336,b5,bm,cr,14534935982,4702088826,39426453144,37857564150,dB,b4,dF,bX,br,b0],p [e,b,y,f,g,d,c,r,bj,B,N,cd,ed,j,ea,eb,bn] [2,b6,b9,en,eo,b7,bg,eA,eV,ew,fz,ba,25147767738,bk,cY,bL,b8],p [e,y,f,l,U,b3,bw,d,D,x,bc,bb,B,cf,bQ,q,bC,hU] [10,bu,cZ,cX,dG,bN,bN,bs,bh,cC,d1,cD,dw,-173878571638,eg,bv,bt,cK],p [e,f,l,U,b3,d,D,x,bc,bb,fc,B,cf,bQ,q,bC,hV,be] [10,90427141368,90426881368,14359672948,cS,bs,bh,cC,d1,cD,bN,dw,-173878571638,eg,bv,bt,cK,bu],p [e,y,U,d,bf,bb,r,bj,B,co,cf,bQ,q,bC,cq,cn,hW] [112,166194484512,437043195032,11200,91750419404,799719434136,2104685594644,1691290468409,4196291188683,113898658805,3200807606402,-102934476848,37467487568,112389487616,674271638096,53486398644,fO],p [e,y,f,l,d,bf,r,bj,B,cf,bQ,q,bC,cq,cn,hX,bB] [4,cl,34207923488,89002739233,400,cg,119999988000,47035802796,dA,175919888732,-3676231316,ci,ck,24081129932,bq,f2,85684225086],p [e,y,f,d,bf,ds,bp,r,bj,B,cf,bQ,q,bC,cq,cn,e6] [12,dg,53109493363,1200,9830402079,108740393109,148312282149,211687681851,180672720238,461806055088,369498418796,-11028693948,dj,dc,72243389796,bO,118695935550],p [e,y,g,I,d,c,B,cf,bQ,q,bC,cq,j,d9,e8,cz,hY] [10,bu,2348382185796,2399093778076,bs,cW,1309831618950,2760144229210,eg,bv,bt,519995739870,cT,536610609650,249288377720,52393263158,dJ],p [e,y,l,U,d,c,r,B,cf,bQ,q,bC,cq,j,d9,cz,hZ] [6,b1,196608579696,dJ,b5,bm,179999982000,51347345162,186983285110,-5514346974,b4,b0,dF,bX,104263579318,br,261443248792],p [e,y,U,d,c,bj,B,cf,bQ,q,bC,cq,j,i1,gd,bo,i2] [8,dy,cR,800,cR,80000008000,135213513684,62811788416,-7352462632,dE,dI,30653849053,89504682132,cQ,110427091368,239999976000,135213449684],p [e,y,U,d,c,B,cf,bQ,q,bC,cq,j,e8,cz,gd,bo,i3] [8,dy,58452417388,800,cR,4490273236,121365339520,-7352462632,dE,dI,741138557,89504682132,11072398464,eR,52571880296,228927577536,191918560940],p [e,y,bT,d,x,r,B,co,cf,bQ,q,bC,cq,cz,e2,e3,bB] [3,bS,32417334548,300,bO,43827490811,25673672581,eS,93491642555,-2757173487,bJ,bR,18270292047,dC,-162354658447,6222313021,bm],p [e,y,bT,U,d,c,bj,B,cf,bQ,q,bC,cq,j,i4,e9,bo] [12,dg,386164266833,1568888994,1200,157179765474,182069017558,466832725440,373966570220,-11028693948,dj,dc,73081168188,134257023198,100884052161,cs,616494892641],p [e,y,f,g,d,c,r,bj,B,cf,bQ,q,bC,cq,j,ea,eb] [2,b9,en,eo,b7,bg,eA,eV,ew,131488151250,-1838115658,ba,b8,25147767738,bk,cY,bL]]
@[reducible] def c19:List FQ.C:=[p [e,y,f,l,U,b3,bw,d,D,x,bc,bb,B,d5,d6,q,bC,i5] [30,eM,114101562630,428460505578,200258880318,er,er,3000,38902719120,57306855690,27942564942,271280464104,-471539344422,-512445136624,bG,eh,eF,90400605867],p [e,f,l,d,D,x,bc,bb,bj,B,co,d5,d6,q,bC,i6,be] [21,120854296736,405640355052,2100,27231903384,40114798983,122949440685,224359539948,40983202895,-101409931263,101410099263,-65309187552,6433404803,7025153919,21073028928,8267472591,31161465846],p [e,y,g,I,U,d,x,bf,bb,r,bj,B,d5,d6,q,bC,i7] [6,b1,89985482679,134859563512,18416083755,b5,dx,cs,52393255158,82732646009,eS,93366573888,64332699584,b6,b4,b0,13198952622],p [e,y,f,l,g,d,D,x,bf,c,bb,B,co,dV,dW,q,bC] [4,cl,16000920026,55413236346,72229053498,400,4399650874,2522938869,787378342,5117975223,31516853290,-30729474948,40178047052,1590322056,cp,ci,ck]]
@[reducible] def c20:List FQ.C:=[p [e,b,f,l,U,d,D,x,bc,bb,V,bV,ce,be,g6,cH,i8,d7] [20,ey,76067708420,fI,fA,2000,cJ,eK,18628376628,fE,fM,eG,cS,29677586520,eX,bA,bA,eB],p [e,b,f,l,U,d,D,x,bc,bb,V,bV,ce,e5,g7,cH,i9,cO] [20,ey,76067708420,fI,fA,2000,cJ,eK,18628376628,fE,fM,eG,cS,29677586520,eX,bA,bA,eB],p [e,b,f,l,U,d,D,x,bc,bb,V,bV,ce,e5,e0,cH,ia,cO] [20,ey,76067708420,fI,fA,2000,cJ,eK,18628376628,fE,fM,eG,cS,29677586520,eX,bA,bA,eB],p [e,b,f,l,t,d,D,x,bb,cM,bV,ce,dZ,dv,N,e0,cH,g2] [6,bd,dh,119216639175,24203043561,b5,cs,dx,35613103824,25170227001,dm,11871050608,48451337872,b1,18576734112,b4,b1,b0],p [e,l,b3,bw,d,D,x,c,bp,bH,r,bV,ib,cG,gf,ee,e4,g8,gg] [6,eN,16000,16000,b5,cs,el,80000,ep,bd,dh,9448572104,b1,23577674310,b0,b4,72568330235,51623323463,6021560502],p [e,l,d,D,c,bp,cM,bH,r,bV,ce,dZ,cG,gf,ee,ic,ie,gg] [3,61969738428,300,br,bO,290826933,33418842333,cj,cU,4724270052,bl,39149487902,11788837155,bR,bJ,bS,b0,3010780251]]
@[reducible] def c21:List FQ.C:=[p [e,f,l,U,d,D,x,bb,bH,r,bV,ce,be,dv,cG,gh,gi,cH,ig] [20,69858249544,291849795928,139715379088,2000,cJ,eK,174644183860,ey,6209458876,eG,cS,11298666843,18378919677,347757143276,eB,eX,58518022397,20071868340],p [e,f,l,U,d,D,x,bc,bb,cM,bH,bV,ce,dv,cG,gh,gi,cH,ff] [1,3803385421,13112256653,2581135312,100,W,bq,9784407359,11382202536,917213665,bF,1574756684,4654448616,bK,17892950233,bI,bM,3490834462,bJ],p [e,l,d,D,x,bc,bp,bb,bH,r,bV,ce,dv,cG,gj,ee,ff,ih,cH] [6,85440064940,b5,cs,dx,39799403888,17881131866,59699345832,bd,dh,dm,19899797944,b1,83277020142,b0,b4,28840435877,16798705061,14924836458],p [e,f,l,U,d,D,x,bb,cM,bH,bV,ce,dZ,dv,cG,gj,ee,ff,cH] [24,91281250104,356087722377,48411647874,2400,31122175296,45845484552,190385735454,28780927767,22057387896,37794160416,79599191776,105608712721,35613103824,333108080568,24083461632,8028747336,48166923264,59699345832]]
end _F661_2
private theorem _k45:FQ.allOk 1 _F661_2.c0=true:=by decide +kernel
private theorem _k46:FQ.allOk 2 _F661_2.c1=true:=by decide +kernel
private theorem _k47:FQ.allOk 3 _F661_2.c2=true:=by decide +kernel
private theorem _k48:FQ.allOk 5 _F661_2.c3=true:=by decide +kernel
private theorem _k49:FQ.allOk 6 _F661_2.c4=true:=by decide +kernel
private theorem _k50:FQ.allOk 7 _F661_2.c5=true:=by decide +kernel
private theorem _k51:FQ.allOk 8 _F661_2.c6=true:=by decide +kernel
private theorem _k52:FQ.allOk 9 _F661_2.c7=true:=by decide +kernel
private theorem _k53:FQ.allOk 11 _F661_2.c8=true:=by decide +kernel
private theorem _k54:FQ.allOk 15 _F661_2.c9=true:=by decide +kernel
private theorem _k55:FQ.allOk 16 _F661_2.c10=true:=by decide +kernel
private theorem _k56:FQ.allOk 16 _F661_2.c11=true:=by decide +kernel
private theorem _k57:FQ.allOk 16 _F661_2.c12=true:=by decide +kernel
private theorem _k58:FQ.allOk 16 _F661_2.c13=true:=by decide +kernel
private theorem _k59:FQ.allOk 16 _F661_2.c14=true:=by decide +kernel
private theorem _k60:FQ.allOk 17 _F661_2.c15=true:=by decide +kernel
private theorem _k61:FQ.allOk 17 _F661_2.c16=true:=by decide +kernel
private theorem _k62:FQ.allOk 17 _F661_2.c17=true:=by decide +kernel
private theorem _k63:FQ.allOk 17 _F661_2.c18=true:=by decide +kernel
private theorem _k64:FQ.allOk 17 _F661_2.c19=true:=by decide +kernel
private theorem _k65:FQ.allOk 18 _F661_2.c20=true:=by decide +kernel
private theorem _k66:FQ.allOk 19 _F661_2.c21=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x70:MixRules62 .psi 256 ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u7:=h.q.hr;have k1:=h.limit;have k2:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q8,t1,w1⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
  ·have fee73:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0,t2⟩
   ·exact FQ.g15 _k54 0 u4 u6 k2 x9 x6 un ur ue ezr kz q3 q8 w1 o0
   ·exact FQ.g15 _k54 1 u4 u6 x9 x6 un ur ue ezr kz q3 q8 w1 o0 t2
  ·have fee73:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y4⟩|q4
   ·exact False.elim (FQ.f8 _k51 0 u0 u2 u3 h.b0 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k45 0 q4 q0)
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·rcases splitGap53 h.modT (by decide) (130) with q6|q6
      ·rcases step53 k (63) with q1|q1
       ·exact FQ.g16 _k55 0 u4 u5 u0 u2 u7 k2 av ezr erz q3 q8 q7 q2 q6 q1
       ·exact FQ.g16 _k55 1 u4 u5 u6 u2 k2 x8 un av ezr erz q3 q8 q7 q2 q1
      ·exact FQ.g16 _k55 2 u4 u5 u0 u2 u7 k2 x8 av ez ezr erz q3 q8 q2 q6
     ·exact FQ.g16 _k55 3 u4 u5 u0 u2 u3 u7 h.q.ha x8 ezr erz q3 q8 q7 q2 y6
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩
    ·rcases h.cash67 with q5|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k45 0 q0 q5)
     ·rcases fee73 with ⟨q6,y3⟩|⟨q6,y3,o2⟩
      ·exact FQ.g16 _k55 4 u4 u5 u0 u2 k2 av ez ezr erz az q3 q8 q4 q2 y3
      ·exact FQ.g16 _k55 5 u4 u5 u0 u2 av ez ezr erz az q3 q8 q4 q2 y3 o2
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·exact FQ.g16 _k55 6 u4 u5 u0 u7 k2 k1 ut ez ezr q3 q8 q4 q0 q7 q2
     ·exact FQ.g16 _k55 7 u4 u5 u0 u7 k1 ut ez ezr q3 q8 q4 q0 q7 q2 y6
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,y3⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k45 1 q0 q6)
      ·exact False.elim (FQ.f3 _k47 0 q7 q6)
      ·exact FQ.g16 _k55 8 u4 u5 u0 u2 u7 k2 ut erz q3 q8 q0 y5 y1 q2 q6
      ·exact FQ.g16 _k55 9 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q6
      ·exact FQ.g16 _k55 10 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 y3
      ·exact FQ.g16 _k55 11 u4 u5 u0 u2 u3 u7 k2 ut erz q3 q8 q0 y5 q2 q6
      ·exact FQ.g16 _k55 12 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q6
      ·exact FQ.g16 _k55 13 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q6
     ·exact FQ.g16 _k55 14 u4 u5 u0 u2 u7 k1 ut ez erz q3 q8 q0 y1 q2 y6
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,y3⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k45 1 q0 q6)
      ·exact False.elim (FQ.f3 _k47 0 q7 q6)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k45 1 q0 q1)
       ·exact False.elim (FQ.f3 _k47 0 q7 q1)
       ·exact FQ.g16 _k55 15 u4 u5 u0 u7 k2 ut ezr erz q3 q8 q0 y1 q2 q6 q1
       ·exact FQ.g16 _k55 9 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k56 0 u4 u5 u0 u7 k2 k1 ut ez ezr hz.hw q3 q8 q0 q2 o1
       ·exact FQ.g16 _k56 1 u4 u5 u0 u2 u7 k2 ut ez erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g16 _k56 2 u4 u5 u0 u7 k2 k1 ut ez ezr hz.hw q3 q8 q0 q2 q1
       ·exact FQ.g16 _k56 3 u4 u5 u0 u7 k2 k1 ut ez ezr hz.hw q3 q8 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k45 1 q0 q1)
       ·exact False.elim (FQ.f3 _k47 0 q7 q1)
       ·exact FQ.g16 _k56 4 u4 u5 u0 u7 k2 x6 ut ezr erz q3 q8 y1 q2 y3 q1
       ·exact FQ.g16 _k56 5 u4 u5 u0 k2 k1 ut ez ezr erz hz.hw q3 q8 q0 q2 q1
       ·exact FQ.g16 _k55 10 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 o1
       ·exact FQ.g16 _k56 1 u4 u5 u0 u2 u7 k2 ut ez erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g16 _k55 12 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k55 13 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q1
      ·exact FQ.g16 _k56 6 u4 u5 u0 u2 u3 u7 k2 ut erz q3 q8 q0 y1 q2 q6
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k45 1 q0 q1)
       ·exact False.elim (FQ.f3 _k47 0 q7 q1)
       ·exact FQ.g16 _k56 7 u4 u5 u0 u7 k2 x6 un ezr erz q3 q8 y1 q2 q6 q1
       ·exact FQ.g16 _k56 5 u4 u5 u0 k2 k1 ut ez ezr erz hz.hw q3 q8 q0 q2 q1
       ·exact FQ.g16 _k55 10 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 o1
       ·exact FQ.g16 _k56 1 u4 u5 u0 u2 u7 k2 ut ez erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g16 _k55 12 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k55 13 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k45 1 q0 q1)
       ·exact False.elim (FQ.f3 _k47 0 q7 q1)
       ·exact FQ.g16 _k56 8 u4 u5 u0 u7 k2 x6 ut ezr erz q3 q8 y1 q2 q6 q1
       ·exact FQ.g16 _k56 5 u4 u5 u0 k2 k1 ut ez ezr erz hz.hw q3 q8 q0 q2 q1
       ·exact FQ.g16 _k55 10 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 o1
       ·exact FQ.g16 _k56 1 u4 u5 u0 u2 u7 k2 ut ez erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g16 _k55 12 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k55 13 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q1
     ·exact FQ.g16 _k56 9 u4 u5 u2 u3 k1 x6 un ez ezr q3 q8 q4 y1 q2 y6
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·exact FQ.g16 _k56 10 u4 u5 u2 u3 u7 k2 ut ez erz q3 q8 q0 y5 y1 q2
     ·exact FQ.g16 _k56 11 u4 u5 u2 u3 u7 ut ez erz q3 q8 q0 y5 y1 q2 y6
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,y3⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k45 1 q0 q6)
      ·exact False.elim (FQ.f3 _k47 0 q7 q6)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k45 1 q0 q1)
       ·exact False.elim (FQ.f3 _k47 0 q7 q1)
       ·exact FQ.g16 _k56 12 u4 u5 u0 u2 u7 k2 ut erz q3 q8 q0 y1 q2 q6 q1
       ·exact FQ.g16 _k56 13 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k56 14 u4 u5 u0 u7 k2 k1 ut ez ezr q3 q8 q0 q2 q1 o1
       ·exact FQ.g16 _k56 15 u4 u5 u0 u2 u3 u7 k2 ut erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g16 _k55 12 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k55 13 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k45 1 q0 q1)
       ·exact False.elim (FQ.f3 _k47 0 q7 q1)
       ·exact FQ.g16 _k57 0 u4 u5 u0 u7 k2 x6 ut ezr erz q3 q8 y1 q2 y3 q1
       ·exact FQ.g16 _k56 5 u4 u5 u0 k2 k1 ut ez ezr erz hz.hw q3 q8 q0 q2 q1
       ·exact FQ.g16 _k57 1 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 o1
       ·exact FQ.g16 _k56 15 u4 u5 u0 u2 u3 u7 k2 ut erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g16 _k57 2 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k57 3 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q1
      ·exact FQ.g16 _k57 4 u4 u5 u0 u2 u3 u7 k2 ut erz q3 q8 q0 y1 q2 q6
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k45 1 q0 q1)
       ·exact False.elim (FQ.f3 _k47 0 q7 q1)
       ·exact FQ.g16 _k57 5 u4 u5 u0 u7 k2 x6 un ezr erz q3 q8 y1 q2 q6 q1
       ·exact FQ.g16 _k55 9 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k57 1 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 o1
       ·exact FQ.g16 _k56 15 u4 u5 u0 u2 u3 u7 k2 ut erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g16 _k57 2 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k57 3 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k45 1 q0 q1)
       ·exact False.elim (FQ.f3 _k47 0 q7 q1)
       ·exact FQ.g16 _k57 6 u4 u5 u0 u7 k2 x6 ut ezr erz q3 q8 y1 q2 q6 q1
       ·exact FQ.g16 _k55 9 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k57 1 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 o1
       ·exact FQ.g16 _k56 15 u4 u5 u0 u2 u3 u7 k2 ut erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g16 _k57 2 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k57 3 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q1
     ·exact FQ.g16 _k57 7 u4 u5 u2 u3 k1 x6 un ez ezr q3 q8 q4 y1 q2 y6
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,y3⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k45 1 q0 q6)
      ·exact False.elim (FQ.f3 _k47 0 q7 q6)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k45 1 q0 q1)
       ·exact False.elim (FQ.f3 _k47 0 q7 q1)
       ·exact FQ.g16 _k57 8 u4 u5 u0 u2 u7 k2 ut erz q3 q8 q0 y1 q2 q6 q1
       ·exact FQ.g16 _k56 13 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k55 10 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 o1
       ·exact FQ.g16 _k57 9 u4 u5 u0 u2 u3 u7 k2 ut erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g16 _k55 12 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k55 13 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k45 1 q0 q1)
       ·exact False.elim (FQ.f3 _k47 0 q7 q1)
       ·exact FQ.g16 _k57 10 u4 u5 u0 u7 k2 x6 ut ezr erz q3 q8 y1 q2 y3 q1
       ·exact FQ.g16 _k55 9 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k57 1 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 o1
       ·exact FQ.g16 _k57 9 u4 u5 u0 u2 u3 u7 k2 ut erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g16 _k57 2 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k57 3 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q1
      ·exact FQ.g16 _k57 11 u4 u5 u0 u2 u3 u7 k2 ut erz q3 q8 q0 y1 q2 q6
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k45 1 q0 q1)
       ·exact False.elim (FQ.f3 _k47 0 q7 q1)
       ·exact FQ.g16 _k57 12 u4 u5 u0 u7 k2 x6 un ezr erz q3 q8 y1 q2 q6 q1
       ·exact FQ.g16 _k55 9 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k57 1 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 o1
       ·exact FQ.g16 _k57 9 u4 u5 u0 u2 u3 u7 k2 ut erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g16 _k57 2 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k57 3 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k45 1 q0 q1)
       ·exact False.elim (FQ.f3 _k47 0 q7 q1)
       ·exact FQ.g16 _k57 13 u4 u5 u0 u7 k2 x6 ut ezr erz q3 q8 y1 q2 q6 q1
       ·exact FQ.g16 _k55 9 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k57 1 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 o1
       ·exact FQ.g16 _k57 9 u4 u5 u0 u2 u3 u7 k2 ut erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g16 _k57 2 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q1
       ·exact FQ.g16 _k57 3 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q1
     ·exact FQ.g16 _k57 14 u4 u5 u2 u3 k1 x6 un ez ezr q3 q8 q4 y1 q2 y6
  ·have fee73:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y4⟩|q4
   ·exact False.elim (FQ.f8 _k51 1 u0 u2 u3 h.b0 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k45 0 q4 q0)
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g16 _k57 15 u4 u5 u0 u2 u7 h.q.ha k2 x8 ez ezr erz q3 q8 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩
    ·rcases h.cash67 with q5|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k45 0 q0 q5)
     ·rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g16 _k58 0 u4 u5 u0 u2 k2 av ez ezr erz az q3 q8 q4 q2 y3
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g16 _k58 1 u4 u5 u0 u7 k2 k1 ut ez ezr q3 q8 q4 q0 q7 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g16 _k58 2 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g16 _k58 3 u4 u5 u2 u3 k2 k1 x6 un ez ezr q3 q8 q4 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g16 _k58 4 u4 u5 u2 u3 u7 k2 ut ez erz q3 q8 q0 y5 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,y3⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k45 1 q0 q6)
      ·exact False.elim (FQ.f3 _k47 0 q7 q6)
      ·exact FQ.g16 _k58 5 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q6
      ·exact FQ.g16 _k58 6 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 y3
      ·exact FQ.g16 _k58 7 u4 u5 u0 u2 u3 u7 k2 ut erz q3 q8 q0 y1 q2 q6
      ·exact FQ.g16 _k58 8 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q6
      ·exact FQ.g16 _k58 9 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q6
    ·rcases fee73 with ⟨q5,q2⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,y3⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k45 1 q0 q6)
      ·exact False.elim (FQ.f3 _k47 0 q7 q6)
      ·exact FQ.g16 _k58 5 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q6
      ·exact FQ.g16 _k58 6 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 y3
      ·exact FQ.g16 _k58 10 u4 u5 u0 u2 u3 u7 k2 ut erz q3 q8 q0 y1 q2 q6
      ·exact FQ.g16 _k58 8 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q6
      ·exact FQ.g16 _k58 9 u4 u5 u0 u2 u3 u7 k2 k1 ut erz q3 q8 q0 q2 q6
  ·have fee73:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y4⟩|q4
   ·exact False.elim (FQ.f8 _k51 2 u0 u2 u3 h.b0 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k45 0 q4 q0)
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g16 _k58 11 u4 u5 u0 u2 u3 u7 k2 x8 av ezr erz q3 q8 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩
    ·rcases h.cash67 with q5|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k45 0 q0 q5)
     ·rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g16 _k58 12 u4 u5 u0 u2 k2 av ez ezr erz az q3 q8 q4 q2 y3
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g16 _k58 13 u4 u5 u0 u7 k2 k1 ut ez ezr q3 q8 q4 q0 q7 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g16 _k58 14 u4 u5 u0 u2 u7 k2 k1 ut ez erz q3 q8 q0 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g16 _k58 15 u4 u5 u2 u3 k2 k1 x6 un ez ezr q3 q8 q4 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g16 _k59 0 u4 u5 u2 u3 k2 ut ezr erz hz.hw q3 q8 q0 y5 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g16 _k59 1 u4 u5 u2 u3 k2 k1 x6 un ez ezr q3 q8 q4 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g16 _k59 2 u4 u5 u2 u3 k2 k1 x6 un ez ezr q3 q8 q4 y1 q2
  ·have fee73:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,y4,y9⟩|⟨q4,y4,y9⟩|⟨q4,y4⟩
   ·exact FQ.g15 _k54 2 u4 u5 h.q.he.2 u6 k2 x9 ut uv uk ez kwz q3 q8 y9
   ·exact FQ.g15 _k54 3 u4 u5 h.q.he.2 u6 x9 ut uv uk ez kwz q3 q8 y4 y9
   ·exact FQ.g15 _k54 4 u4 u5 h.q.he.2 u6 k2 x9 ut uv uk ez kwz q8 q4 y4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have k2:=h.cz;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,t1⟩|⟨q3,q8,t1⟩|⟨q3,q8⟩
  ·have fee73:=LocalBands73.low mix q3
   rcases hf with q4|q4
   ·rcases fee73 with ⟨q0,q7⟩
    ·rcases h.fix with q5|⟨q5,q2,y6⟩
     ·rcases step53 p (10189) with q6|q6
      ·rcases step53 w (-2566) with q1|q1
       ·exact False.elim (FQ.f7 _k50 0 u2 u3 u8 h.q.hK x8 ie q6 q1)
       ·rcases splitMultiple53 hb0 (by decide) (-49) with q9|q9
        ·exact FQ.g17 _k60 0 u5 u1 u2 u8 h.q.hK k2 x8 ut cm ie q8 q4 q7 q5 q1 q9
        ·exact FQ.g17 _k60 1 u5 u1 u2 u8 h.q.hK k2 x8 ut cm hg ie q8 q4 q7 q5 q9
      ·rcases h.bucket hg with q1|⟨q1,o1⟩|⟨q1,o1⟩|⟨q1,o1⟩
       ·rcases step53 w (-2566) with q9|q9
        ·rcases step53 p (10193) with y8|y8
         ·rcases splitMultiple53 hb0 (by decide) (-49) with o3|o3
          ·exact FQ.g17 _k60 2 u4 u5 u1 u2 u8 h.q.hK k2 x8 ut ie q8 q7 q5 q1 y8 o3
          ·exact False.elim (FQ.f8 _k51 3 u2 u3 ut lf q5 q9 y8 o3)
         ·rcases splitMultiple53 hb0 (by decide) (-49) with o3|o3
          ·exact FQ.g16 _k59 3 u4 u5 u1 u2 h.q.hK k2 ut ie lf q8 q4 q7 q5 q1 o3
          ·exact FQ.g16 _k59 4 u4 u5 u1 u2 k2 ut hg ie lf q8 q4 q7 q5 q9 o3
        ·rcases h.vCases with y8|⟨y8,t9,m3,m4,m2,m5⟩
         ·rcases splitMultiple53 hb0 (by decide) (-49) with o3|o3
          ·exact FQ.g17 _k60 3 u4 u5 u8 h.q.hK k2 x8 ut ie q8 q7 q5 q6 q1 q9 y8 o3
          ·exact FQ.g17 _k60 4 u4 u5 u8 h.q.hK k2 x8 ut hg ie q8 q4 q7 q5 q6 y8 o3
         ·exact FQ.g17 _k60 5 u4 u5 u3 k2 x8 uk hg ie lf q8 q4 q7 q5 y8 t9 m5
       ·exact FQ.g17 _k60 6 u5 u2 u3 u8 h.q.hK k2 x8 ut ie lf q8 q4 q7 q5 q1 o1
       ·exact FQ.g17 _k60 7 u5 u2 u3 u8 h.q.hK k2 x8 ut ie lf q8 q4 q7 q5 q1 o1
       ·exact FQ.g17 _k60 8 u5 u1 u2 u8 h.q.hK k2 x8 ut ie lf q8 q4 q7 q5 q1 o1
     ·exact FQ.g17 _k60 9 u5 u2 u3 k2 x9 x8 um av uk cm hg ie q8 q4 q7 y6
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g17 _k60 10 u5 u0 u6 u8 k4 k5 k2 x9 x6 un av cm hg q3 q8 q4 q7
  ·have fee73:=LocalBands73.one mix q3 (by decide)
   rcases hf with q4|q4
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q5,q2,y6⟩
     ·exact FQ.g16 _k59 5 u5 u6 k4 k5 k2 x9 x6 ut uv cm hg ie q3 q8 q4 y6
    ·rcases h.bucket hg with q5|⟨q5,q2⟩|⟨q5,q2⟩|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k45 2 q0 q5)
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g16 _k59 6 u5 u6 k4 k5 k2 x9 x6 ut uv ie q3 q8 q4 q0 q2 o2
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g16 _k59 7 u5 u6 k4 k5 k2 x9 x6 ut uv ie q3 q8 q4 q5 q2 o2
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g16 _k59 8 u5 u6 k4 k5 k2 x9 x6 ut uv ie q3 q8 q4 q5 q2 o2
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q5,q2,y6⟩
     ·exact FQ.g17 _k60 11 u5 u0 u6 u8 k4 k5 k2 x9 x6 un av cm hg q3 q8 q4 y6
    ·rcases h.bucket hg with q5|⟨q5,q2⟩|⟨q5,q2⟩|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k45 2 q0 q5)
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g17 _k60 12 u5 u0 u6 u8 k4 k5 k2 x9 x6 un av q3 q8 q4 q0 q2 o2
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g17 _k60 13 u5 u0 u6 u8 k4 k5 k2 x9 x6 un av q3 q8 q4 q5 q2 o2
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g17 _k60 14 u5 u0 u6 u8 k4 k5 k2 x9 x6 un av q3 q8 q4 q5 q2 o2
  ·have fee73:=LocalBands73.middle mix q3 (by decide) hp
   rcases id hp with q4|⟨q4,y4⟩|q4
   ·exact False.elim (FQ.f3 _k47 1 q3 q4)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·exact FQ.g16 _k59 9 u6 k4 k2 x9 ut uv cm hg ie ef gr her q3 t1 y4 y5
    ·exact False.elim (FQ.f3 _k47 2 q4 q0)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k47 3 q4 q0)
    ·exact FQ.g17 _k60 15 u5 u6 k2 x8 ut uv av cm hg ie gr her hw t1 q4 q7
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y4⟩
   ·exact FQ.g17 _k61 0 u5 u6 k2 x8 ut uv av cm hg ie gr her hw q3 t1 y4
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y4⟩
   ·exact FQ.g17 _k61 1 u5 u6 k2 x8 ut uv av cm hg ie gr her hw q3 q8 y4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x9:=h.pay.pos;have u0:=h.q.he.1;have u4:=h.q.hc;have u6:=h.q.hi;have u8:=h.q.ha;have k2:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q5,q2⟩:=mixCell
     exact FQ.g18 _k65 0 u4 u0 u6 u8 k2 x9 x6 un av hg hk hs hL wax1 q4 q5 q2
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q5:=q4
      obtain ⟨q6,y3⟩:=mixCell
      exact FQ.g17 _k61 2 u4 u6 k2 x9 x6 ut uv hg ie hk hs hL wax1 q4 q6 y3
     ·have q5:=q4
      obtain ⟨q6,y3⟩:=mixCell
      exact False.elim (FQ.f2 _k46 0 hg q7 q6)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q5,q2,y6,o7⟩:=mixCell
     exact FQ.g18 _k65 1 u4 u0 u6 u8 k2 x9 x6 un av hg hk hs wax1 wax3 q4 q5 o7
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q5:=q4
      obtain ⟨q6,y3,o2,o9⟩:=mixCell
      exact FQ.g17 _k61 3 u4 u6 k2 x9 x6 ut uv hg ie hk hs wax1 wax3 q4 q6 o9
     ·have q5:=q4
      obtain ⟨q6,y3,o2,o9⟩:=mixCell
      exact False.elim (FQ.f2 _k46 1 hg q7 q6)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q5,q2,y6,o7⟩:=mixCell
     exact FQ.g18 _k65 2 u4 u0 u6 u8 k2 x9 x6 un av hg hk hs wax1 wax3 q4 q5 o7
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q5:=q4
      obtain ⟨q6,y3,o2,o9⟩:=mixCell
      exact FQ.g17 _k61 4 u4 u6 k2 x9 x6 ut uv ie hk hs y0 wax1 wax3 q4 q0 o9
     ·have q5:=q4
      obtain ⟨q6,y3,o2,o9⟩:=mixCell
      exact False.elim (FQ.f2 _k46 2 hg q7 q6)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q5,q2,y6⟩:=mixCell
     exact FQ.g18 _k65 3 u4 u0 u6 h.q.hr k2 x9 x6 av ur hk hs rv lmu y0 wax2 q4 y6
    ·have q0:=q4
     obtain ⟨q5,q2,y6⟩:=mixCell
     exact FQ.g16 _k59 10 u4 u0 u6 k2 x9 x6 ur ie hk hs rv y0 wax0 wax2 y6
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k66 0 u0 u6 u8 k2 x9 x6 av cm ie hk hs hL lmu2 y0 y2 y q4 q0
    ·exact FQ.g19 _k66 1 u0 u6 u8 k2 x9 x6 un av ur cm hk hs lmu2 y0 y2 y q4 q0
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
    ·rcases nu with q5|q5
     ·exact FQ.g19 _k66 2 u6 k2 x9 x6 un uv av cm ie hk hs lmu y0 y2 y q4 q0 q5
     ·exact FQ.g18 _k65 4 u6 h.b0 h.so k2 x9 x6 ut uv cm ie hk lmu2 y0 y2 y q4 q0 q5
    ·rcases nu with q5|q5
     ·exact FQ.g19 _k66 3 u0 u6 u8 k2 x9 x6 av ur cm hk hs rv lmu y0 y2 y q4 q5
     ·exact FQ.g18 _k65 5 u6 k2 x9 ut uv ur cm ie hk hs rv y0 y2 y q0 q7 q5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have k2:=h.cz;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,o4⟩|⟨y0,o4⟩|⟨y0,o4⟩
  ·have both73:=mainBands73 (by decide) (one y0) (mainY y0) (mainY y0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k51 4 u2 u3 u8 k4 k5 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k51 5 u2 u3 u8 k4 k5 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q4,y4,y9⟩
    ·exact FQ.g17 _k61 5 u4 u2 k4 k5 k2 x9 x6 av hg ie la hw high.eq wax0 wax1 wax2 y9
   ·rcases fee73 with ⟨q4,y4⟩
    ·rcases step53 r (230) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (114) with q5|q5
      ·exact False.elim (FQ.f9 _k52 0 u1 u2 u3 u8 k4 k5 hg high.eq wax0 q5)
      ·exact False.elim (FQ.f9 _k52 1 u2 u8 k4 k5 hg ie high.eq wax0 q0 q5)
     ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
      ·rcases h.uCases with q6|⟨q6,y3,o2,o9,w3⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with q1|q1
        ·exact FQ.g16 _k59 11 u4 u5 u6 k4 k5 k2 x9 x6 y0 wax0 wax1 y4 q0 q5 q6 q1
        ·exact FQ.g16 _k59 12 u4 u5 u0 u6 k4 k5 k2 x9 x6 y0 wax0 wax1 y4 q5 q6 q1
       ·exact FQ.g17 _k61 6 u4 u5 u0 u6 k4 k5 k2 x9 um hg high.eq wax0 wax1 y4 q5 y3 o2
      ·rcases splitGap53 h.q.hp (by decide) (115) with q6|q6
       ·exact False.elim (FQ.f6 _k49 0 u1 hg high.eq wax0 q2 o7 q6)
       ·exact FQ.g17 _k61 7 u4 u5 u6 k2 x6 x8 ie high.eq y0 wax0 wax1 y4 q5 q2 o6 q6
   ·rcases fee73 with ⟨q4,y4,y9,o0⟩
    ·exact FQ.g17 _k61 8 u4 u0 u6 u8 k4 k2 x9 x6 un av hg la high.eq wax0 wax1 wax3 o0
   ·rcases fee73 with ⟨q4,y4,y9⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
     ·rcases step53 k (165) with q5|q5
      ·exact False.elim (FQ.f8 _k51 6 u2 u3 u8 k4 k5 hg high.eq wax0 q5)
      ·rcases step53 i (0) with q6|q6
       ·exact False.elim (FQ.f9 _k52 2 u1 u2 u8 k4 hg la high.eq wax0 q0 q6)
       ·exact FQ.g17 _k61 9 u4 u5 u3 u8 k2 x9 ut av hg ie high.eq wax0 wax2 y9 q5 q6
     ·rcases h.uCases with q5|⟨q5,q2,y6,o7,t4⟩
      ·exact FQ.g16 _k59 13 u4 u5 u6 u2 k4 k5 k2 x9 x6 ie y0 wax0 wax2 y9 q0 q5
      ·exact FQ.g17 _k61 10 u4 u5 u0 u6 k4 k5 k2 x9 um uv hg high.eq wax0 wax2 y9 q2 y6
   ·rcases h.mains60 high with ⟨q4,y4⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0,t2⟩|⟨q4,y4,y9,o0,t2⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exact False.elim (FQ.f1 _k45 0 q4 q0)
     ·rcases fee73 with ⟨q5,q2,y6,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with q6|q6
       ·rcases splitGap53 h.modT (by decide) (87) with q1|q1
        ·rcases step53 r (170) with q9|q9
         ·exact False.elim (FQ.f6 _k49 1 u2 u3 u8 hg ie lm q9)
         ·rcases h.vCases with y8|⟨y8,t9,m3,m4,m2,m5⟩
          ·rcases h.uCases with o3|⟨o3,w6,w0,w8,m0⟩
           ·rcases step53 a (0) with t0|t0
            ·exact FQ.g17 _k61 11 u4 u6 k2 high.eq y0 wax1 wax2 q7 q5 y6 q6 q1 q9 y8 o3 t0
            ·exact FQ.g17 _k61 12 u4 k2 lm high.eq y0 wax0 wax1 wax2 q7 y6 q6 q1 q9 y8 o3 t0
           ·exact False.elim (FQ.f6 _k49 2 u1 u2 u3 hg lm q6 w0)
          ·exact False.elim (FQ.f1 _k45 0 q4 m2)
        ·rcases step53 p (283) with q9|q9
         ·rcases step53 r (170) with y8|y8
          ·exact False.elim (FQ.f6 _k49 1 u2 u3 u8 hg ie lm y8)
          ·rcases h.vCases with o3|⟨o3,w6,w0,w8,m0,x1⟩
           ·rcases h.uCases with t0|⟨t0,x2,m7,x3,x4⟩
            ·rcases step53 T (355) with o5|o5
             ·rcases splitGap53 h.modT (by decide) (88) with t3|t3
              ·exact False.elim (FQ.f11 _k53 0 u2 un ie lm high.eq y0 wax0 q7 q6 q9 y8 t3)
              ·exact False.elim (FQ.f2 _k46 3 un o5 t3)
             ·rcases step53 k (212) with t3|t3
              ·exact False.elim (FQ.f8 _k51 7 u2 u3 ie lm high.eq y0 wax0 t3)
              ·rcases step53 i (0) with t5|t5
               ·exact False.elim (FQ.f8 _k51 8 x8 high.eq high.w5 y0 wax0 q6 q9 t3 t5)
               ·exact FQ.g17 _k61 13 u4 k2 x8 ie high.eq y0 wax0 wax1 wax2 q7 y6 y8 o3 t0 t3 t5
            ·exact False.elim (FQ.f6 _k49 2 u1 u2 u3 hg lm q6 m7)
           ·exact False.elim (FQ.f2 _k46 4 un q1 m0)
         ·rcases step53 r (170) with y8|y8
          ·exact False.elim (FQ.f6 _k49 1 u2 u3 u8 hg ie lm y8)
          ·rcases h.vCases with o3|⟨o3,w6,w0,w8,m0,x1⟩
           ·rcases h.uCases with t0|⟨t0,x2,m7,x3,x4⟩
            ·rcases step53 T (352) with o5|o5
             ·rcases step53 p (286) with t3|t3
              ·rcases step53 i (0) with t5|t5
               ·exact False.elim (FQ.f8 _k51 9 x8 high.eq high.w5 y0 wax0 q6 y8 t3 t5)
               ·exact FQ.g17 _k61 14 u4 k2 ie lm high.eq y0 wax0 wax1 wax2 y6 q1 q9 y8 o3 t0 t5
              ·rcases step53 i (0) with t5|t5
               ·exact FQ.g17 _k61 15 u4 k2 x8 lm high.eq y0 wax0 wax1 wax2 y6 q6 q1 y8 o3 t0 t5
               ·exact FQ.g17 _k62 0 u4 k2 ie lm high.eq y0 wax0 wax1 wax2 y6 q1 y8 o3 t0 t3 t5
             ·rcases step53 i (0) with t3|t3
              ·exact FQ.g17 _k62 1 u4 k2 x8 lm high.eq y0 wax0 wax1 wax2 y6 q6 y8 o3 t0 o5 t3
              ·exact FQ.g17 _k62 2 u4 k2 ie lm high.eq y0 wax0 wax1 wax2 y6 q9 y8 o3 t0 o5 t3
            ·exact False.elim (FQ.f6 _k49 2 u1 u2 u3 hg lm q6 m7)
           ·exact False.elim (FQ.f2 _k46 4 un q1 m0)
       ·rcases h.uCases with q1|⟨q1,o1,t6,t8,w4⟩
        ·exact FQ.g17 _k62 3 u4 u0 u6 k2 x8 ie lm high.eq y0 wax0 wax1 wax2 q7 y6 q6 q1
        ·rcases step53 k (213) with q9|q9
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with y8|y8
          ·exact False.elim (FQ.f9 _k52 3 u2 ay ie lm high.eq y0 wax0 q6 q9 y8)
          ·rcases step53 r (172) with o3|o3
           ·exact False.elim (FQ.f7 _k50 1 u2 ya hg ie lm q6 y8 o3)
           ·exact FQ.g17 _k62 4 u4 u2 k2 x8 um ie high.eq high.w5 y0 wax0 wax1 wax2 q7 y6 q9 o3
         ·exact FQ.g17 _k62 5 u4 u0 u6 k2 x8 uv high.eq y0 wax0 wax1 wax2 q7 y6 q1 t6 q9
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with q5|q5
      ·exact False.elim (FQ.f6 _k49 3 u1 u2 u3 u8 hg lm q5)
      ·rcases step53 r (170) with q6|q6
       ·exact False.elim (FQ.f5 _k48 0 u8 hg high.eq y4 q5 q6)
       ·rcases h.vCases with q1|⟨q1,o1,t6,t8,w4,w9⟩
        ·rcases step53 p (798) with q9|q9
         ·exact FQ.g17 _k62 6 u4 u2 u3 k2 ut high.eq y0 wax0 wax1 wax2 q4 y4 y9 o0 y5 q9
         ·rcases step53 i (0) with y8|y8
          ·exact FQ.g17 _k62 7 u4 k2 ut lm high.eq y0 wax0 wax1 wax2 q4 y4 o0 y5 q6 q1 y8
          ·exact FQ.g17 _k62 8 u4 k2 ut ie high.eq y0 wax0 wax1 wax2 q4 y4 y5 q6 q1 q9 y8
        ·exact FQ.g17 _k62 9 u4 u3 k2 x6 ie high.eq high.w2 y0 wax0 wax1 wax2 o0 y5 q1 o1 w9
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
      ·rcases step53 i (0) with q6|q6
       ·exact FQ.g17 _k62 10 u4 u1 u8 k2 ut lm high.eq y0 wax0 wax1 wax2 q4 o0 y5 q5 q6
       ·exact False.elim (FQ.f3 _k47 4 u1 y4 q5 q6)
      ·exact False.elim (FQ.f6 _k49 4 u1 u6 high.w2 y9 q5 q2)
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g17 _k62 11 u4 u0 u2 k2 ut ie lm high.eq y0 wax0 wax1 wax2 q4 y4 o0 y5
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g17 _k62 11 u4 u0 u2 k2 ut ie lm high.eq y0 wax0 wax1 wax2 q4 y4 o0 y5
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,y4⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0,t2⟩|⟨q4,y4,y9,o0,t2⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k45 0 q4 q0)
      ·rcases fee73 with ⟨q5,q2⟩
       ·exact FQ.g17 _k62 12 u4 u5 u0 u8 k2 x8 av ie lm high.eq high.w2 y0 wax0 y7 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k62 13 u4 u5 u2 u3 k2 ut ie high.eq high.w2 y0 wax0 y7 q4 y9 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k62 14 u4 u5 u1 k2 ut ie lm high.eq high.w2 high.w5 y0 wax0 y7 q4 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k62 15 u4 u5 u0 u2 k2 ut ie lm high.eq y0 wax0 y7 q4 y4 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k62 15 u4 u5 u0 u2 k2 ut ie lm high.eq y0 wax0 y7 q4 y4 o0 q7
    ·rcases h.mains60 high with ⟨q4,y4⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0,t2⟩|⟨q4,y4,y9,o0,t2⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k45 0 q4 q0)
      ·rcases fee73 with ⟨q5,q2⟩
       ·exact FQ.g17 _k63 0 u4 u5 u0 u8 k2 x8 av ie lm high.eq high.w2 y0 wax1 ge8 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k63 1 u4 u5 u2 u3 k2 ut ie high.eq high.w2 y0 wax1 ge8 q4 y4 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k63 2 u4 u5 u1 k2 ut ie lm high.eq high.w2 high.w5 y0 wax1 ge8 q4 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k63 3 u4 u5 u0 u2 k2 ut ie lm high.eq y0 wax1 ge8 q4 y4 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k63 3 u4 u5 u0 u2 k2 ut ie lm high.eq y0 wax1 ge8 q4 y4 o0 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 y0 with q4|⟨q4,y4⟩|q4
   ·exact FQ.g17 _k63 4 u5 u0 u6 u8 k4 k5 k2 x9 x6 un av high.eq y0 o4 y y2 q4
   ·exact FQ.g17 _k63 5 u0 u6 u8 k4 k2 x9 x6 un av la high.eq y0 o4 y y2 q4 y4
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1,m1⟩|⟨q0,q7,y5,y1,m1⟩
    ·rcases h.cash67 with q5|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k45 0 q0 q5)
     ·rcases splitGap53 h.q.hp (by decide) (170) with q6|q6
      ·exact FQ.g17 _k63 6 u5 u8 k2 x8 av ie lm high.eq high.w2 y0 o4 y y2 q4 q2 q6
      ·rcases h.uCases with q1|⟨q1,o1,t6,t8,w4⟩
       ·exact FQ.g17 _k63 7 u5 u0 u6 k2 x8 ie lm high.eq y0 o4 y y2 q4 q2 q6 q1
       ·exact FQ.g17 _k63 8 u5 u0 k2 x8 um uv ie lm high.eq y0 o4 y y2 q4 q2 t6
    ·rcases step53 p (373) with q5|q5
     ·exact FQ.g17 _k63 9 u5 u2 u3 k2 ut high.eq y0 o4 y y2 q4 q0 q7 y5 y1 q5
     ·rcases step53 e (0) with q6|q6
      ·exact FQ.g17 _k63 10 u5 u6 u8 k2 ut ie high.eq y0 o4 y y2 q4 q0 q7 y1 q6
      ·rcases h.vCases with q1|⟨q1,o1,t6,t8,w4,w9⟩
       ·rcases step53 k (362) with q9|q9
        ·exact FQ.g17 _k63 11 u5 u8 k2 ut lm high.eq y0 o4 y y2 q4 q0 q5 q6 q1 q9
        ·exact FQ.g17 _k63 12 u5 u8 k2 ut high.eq y0 o4 y y2 q4 q0 y5 y1 q6 q1 q9
       ·exact FQ.g17 _k63 13 u5 u1 k2 x6 ie high.eq high.w2 y0 o4 y y2 q4 y1 q1 o1 w9
    ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
     ·exact FQ.g17 _k63 14 u5 u1 u8 k2 ut lm high.eq y0 o4 y y2 q4 q0 q7 y1 q5
     ·exact False.elim (FQ.f6 _k49 4 u1 u6 high.w2 y5 q5 q2)
    ·exact FQ.g17 _k63 15 u5 u0 u2 k2 ut ie lm high.eq y0 o4 y y2 q4 q0 q7 y1
    ·exact FQ.g17 _k63 15 u5 u0 u2 k2 ut ie lm high.eq y0 o4 y y2 q4 q0 q7 y1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 y0 with q4|⟨q4,y4,y9⟩|q4
   ·exact FQ.g17 _k64 0 u5 u0 u6 u8 k4 k5 k2 x9 x6 un av high.eq y0 o4 y y2 q4
   ·exact FQ.g17 _k64 1 u0 u6 k2 x9 x6 un av lm high.eq high.w2 y0 o4 y y2 q4 y4
   ·exact FQ.g17 _k64 2 u5 u2 u3 u8 k2 x6 x8 av ie lm high.eq y0 o4 y y2 q4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k64 3 u5 u0 u6 u2 k2 x9 x6 x8 ut av high.eq high.w2 y0 o4 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x70
section ProofsLocalPay71PriceProofG25663x262
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F661_3
open ProximityPrize.SubmissionBinaryLower.FQ.S
def iQ:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)
def iR:=m 4 (a (s v3 v4) v7)
def iS:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)
def iT:=a (a (a (a (a (a (a (m 30000003000 (s v0 v1)) (m 3000 v1)) (m (-29999997000) v2)) (m 4629935420 v3)) (m 30000008000 (s v4 v5))) (m (-30000000000) v6)) (m 4629927420 (s v7 v5))) (m 7047605905 v8)
def iU:=m 2 (k 1024)
def iV:=s (m 8 v3) (m 4 v7)
def iW:=a (a iQ (k 21)) (m 15 v16)
def iX:=a (a iQ (k 31)) (m 15 v16)
def iY:=m 4 (a (s v4 v7) v5)
def iZ:=m 3 (k 1024)
def j0:=m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def j1:=m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def j2:=m (-4) (k 1024)
def j3:=s (s (s (a (m 5 (a (a iV v17) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)
def j4:=m 4 v11
def j5:=s (a (a (s (m 2 v4) v7) z1) v6) v17
def j6:=m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 (s z1 v6))) v6) z1)
def j7:=m 4 (a (s v0 v1) v2)
def j8:=s (a (m 3 v6) v2) (m 2 v0)
def j9:=n (k 1024)
def ja:=s (s iV (k 34)) (m 31 v0)
def jb:=m 20 (s (a (a v16 (m 3 (s z1 v6))) v6) (m 4 v7))
def jc:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def jd:=m (-6) (k 1024)
def je:=m (-2) (k 1024)
def jf:=m (-3) (k 1024)
def jg:=s v10 (m 2 v5)
def jh:=m 2 v11
def ji:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def jj:=s j4 (m 2 (a v4 v0))
def jk:=s (m 2 v3) v7
def jl:=m 4 (k 1024)
def gX:=L (k 2) v0
def gY:=L v0 z0
def hL:=L iU v0
def ig:=E v0 (k 1024)
def e6:=L (k 1024) v0
def g6:=L (m 4 v0) v1
def iz:=L v1 (k 1024)
def iK:=L v1 iU
def iM:=L v1 iZ
def iN:=L z1 v0
def hq:=L v1 (k 7)
def hs:=L (m 4 (a z1 z1)) (s v1 (m 2 v0))
def eu:=L v0 z1
def hy:=L (a (k 7) z1) v1
def hz:=L (s v1 (m 2 v0)) (m 4 z1)
def hA:=L (a (s v0 (m 2 v1)) z1) v2
def hC:=L v2 (s v0 (m 2 v1))
def hD:=L iU j7
def hF:=L j7 (k 1024)
def h9:=E j7 iU
def hc:=L iZ j7
def hN:=L v1 v2
def hQ:=L (a (m 2 v0) v3) (a v1 v2)
def hU:=L (k 3) v3
def hi:=L v2 (k 1025)
def i1:=E (m 4 (a (s v1 v2) v3)) iU
def i5:=L (a (m 2 v0) v4) (a v3 v2)
def hm:=E v4 z1
def ie:=L (k 4) (s (m 2 v1) v3)
def bN:=L z0 v0
def ih:=L (a (a v1 v2) v0) z1
def ii:=L z0 (a (a v3 v4) v2)
def ij:=L (m 4 (a (s v3 v5) v4)) j9
def ik:=L (s v5 v1) (m 2 (k 127))
def dw:=L z0 v1
def e5:=L (a v2 v1) z1
def cN:=L z0 v3
def il:=L (k 1024) v4
def im:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def io:=L (s v5 v0) (m 2 (k 340))
def ip:=L (k 1024) v3
def iq:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def ir:=L (k 3) v5
def it:=L (s v4 v0) (m 2 (k 341))
def iu:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def iv:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def iw:=E v5 z1
def g3:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def g4:=L (s (m 2 v5) (m 2 v2)) v6
def g5:=L v5 (a v7 v2)
def ix:=E iY (k 1024)
def g7:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def ho:=E iY iU
def iy:=L iZ iY
def e7:=L (a v1 v0) z1
def c:=L z0 v2
def eP:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def eQ:=L (k 1024) v6
def hp:=L (a v7 z1) v5
def eR:=E v5 (s (a (m 2 v6) v2) v7)
def iA:=E iY (m 0 (k 1024))
def iB:=E iY (m 1 (k 1024))
def iC:=L v7 (k 1023)
def iD:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def iE:=L (k 1024) v5
def iF:=L (a v6 z1) v4
def iG:=E v4 (s (a (m 2 v5) v7) v6)
def iH:=E (m 4 (a (s v3 v6) v4)) iU
def iI:=L (k 3) v7
def iJ:=E iY (m 5 (k 1024))
def iL:=L v7 (k 716)
def g:=T (a (a (a (a (a (a (a iT (m 1731496871 v9)) (m 2597250556 v10)) (m 4210821647 v11)) (m 2001197222 v12)) (m 1940062516 v13)) (m 250324856 v14)) (m 701803591 v15)) z0
def d:=L z0 v8
def e:=L (a v0 v2) z1
def J:=L z0 v4
def b:=L v1 v0
def b2:=L (a (s (m 4 v2) (m 3 v0)) v1) jk
def o:=L z0 v11
def r:=L z0 v9
def eS:=L z0 v5
def bO:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def db:=E (a (s v3 v4) v7) z0
def h:=L z0 v12
def bh:=L z0 v13
def bQ:=L z0 v14
def dx:=L z0 v15
def e8:=L (k 2) v10
def f:=L (m 2 v5) v10
def U:=L (a (a v6 v0) v2) z1
def i:=L v10 z0
def iO:=L v3 (n z1)
def b8:=L z0 v10
def g8:=L z0 (a (a v3 v7) v0)
def iP:=L (a (n z1) z1) v3
def bo:=L (k 1024) v11
def bl:=L jd v15
def j:=L j9 v12
def W:=L z0 v6
def ct:=L (m 3 iR) v14
def eT:=E iR j9
def b4:=L j9 v13
def t:=L j2 v15
def et:=L (m 2 (a (k 127) z1)) (s v4 v6)
def bR:=L v2 z0
def dQ:=L iR j9
def gZ:=L z0 v7
def cq:=E v2 z1
def hr:=L (k 4) jk
def bt:=L v5 z0
def h0:=E v6 z0
def h1:=L v7 (n z1)
def ht:=L (m 2 v2) (a v3 v0)
def hu:=L v2 (a v3 v7)
def ch:=L v5 (a v3 v0)
def d7:=L z1 v5
def hv:=L (m 4 (a (k 2) z1)) jg
def q:=L je v13
def bu:=L v5 z1
def hw:=L iR je
def hx:=L (a jd (m 0 iR)) v15
def b7:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def fM:=L (a (s v16 (m 2 v7)) z1) v3
def cx:=L (a v4 (m 2 v7)) (m 2 v16)
def bS:=L (s iS (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def bX:=L (s iS (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def dR:=L (a (a ja v16) v6) v9
def cE:=L (a v2 (m 3 v5)) v16
def y:=E iR (k 1024)
def M:=L j2 v14
def cr:=L (s (a (a (s (m 5 (a (a iV v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def ev:=L (s (m 2 v7) (m 2 v0)) v16
def bv:=L (s (a (s (m 5 (a (a iV v16) v6)) (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def b9:=L v16 (a (a (m 2 v4) v0) z1)
def bT:=L v6 v4
def ew:=L v3 (s v16 (m 2 v7))
def ey:=L (s iS (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bU:=L v16 z1
def d8:=L z0 (a iW ji)
def fN:=L z0 (a iW jb)
def dS:=L z0 (a iW jc)
def cF:=L z0 (a iW j6)
def ez:=L z0 (a (m 6 iW) j0)
def h2:=L z0 (a (m 12 iW) j1)
def cs:=L (s iS (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def fO:=L z0 (a iX ji)
def dj:=L v7 (a v4 v0)
def h3:=L z0 (a iX jb)
def fP:=L z0 (a iX jc)
def fQ:=L z0 (a iX j6)
def eA:=L z0 (a (m 6 iX) j0)
def eB:=L z0 (a (m 12 iX) j1)
def eC:=L (s iS (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def bK:=E iR iU
def cG:=L (m (-8) (k 1024)) v14
def cy:=L iZ iR
def cH:=L (m (-12) (k 1024)) v14
def w:=L v6 z1
def h4:=L (a v2 v5) z1
def h5:=L (k 3) v16
def hB:=L jg (m 4 (k 2))
def l:=T (a (a (a (a (a (a (a (a (a iT (m 5000 v6)) (m 1731496871 v9)) (m 2597250556 v10)) (m (-26601014847) v11)) (m 4210821647 v12)) (m 2001197222 v13)) (m 1940062516 v14)) (m 250324856 v15)) (m 701803591 v16)) z0
def bL:=L (s v11 (k 1024)) v8
def bP:=L (m (-12) (k 1024)) v15
def dk:=L (s jh v0) v4
def b3:=L jd v16
def b1:=L je v14
def cI:=L iU v11
def dl:=E v8 v11
def ci:=E v11 iZ
def cj:=L jh (m 3 v8)
def dT:=L jl v11
def dm:=L jl v8
def eD:=L iU iR
def ck:=L (s (m 3 iR) (m 15 (k 1024))) v15
def bz:=L (a v0 v2) v6
def hE:=L v6 (s (a (s (s (a jk (m 4 v0)) (m 4 v2)) v1) v4) v7)
def eE:=L v11 v4
def eF:=L (a (k 1024) v6) v4
def bg:=E v11 (k 1024)
def h6:=L (a (k 1025) z1) v4
def eG:=L (n v0) v3
def bn:=E v3 (s v4 v7)
def dn:=L jl v13
def dp:=L iZ v14
def cz:=L (m 9 (k 1024)) v15
def d9:=L (m 15 (k 1024)) v16
def eH:=L (m 2 v5) (a v4 v0)
def h7:=L (m 4 (a z1 z1)) jg
def h8:=L (k 2) v4
def hG:=L (a v4 z1) v7
def hH:=L (m (-9) (k 1024)) v15
def hI:=L (a (k 1023) z1) v4
def cJ:=L (a (a ja v17) v6) v9
def bp:=L (a v2 (m 3 v5)) v17
def hJ:=L (a (s (m 5 ja) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def ha:=L (a (m (-12) (k 1024)) (m 3 iR)) v15
def hb:=L (a jd (m 0 iR)) v16
def bs:=L z0 v17
def hK:=L iR z0
def bY:=L (a jh v17) (a v7 v4)
def fR:=E v11 iU
def fS:=L (k 3) v17
def dq:=L (s (a (a (s (m 5 (a (a iV v17) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def dU:=E v17 z1
def fT:=L v7 v4
def hM:=L (m 5 (k 1024)) iR
def dr:=L (m 7 (k 1024)) iR
def eI:=L j9 v14
def hd:=L (m (-5) (k 1024)) v15
def dV:=L jj v17
def hO:=L v17 (k 1024)
def dW:=L je v16
def eJ:=L iU v13
def he:=L iU v15
def hP:=L v17 iU
def fU:=L (m 0 (k 1024)) v16
def hf:=L (k 1024) v14
def fV:=L v17 (s j4 (k 1024))
def fW:=L iZ v16
def hg:=L jg (m 4 z1)
def ds:=L (a v6 v1) (a (a (s (s (a jk (m 3 v0)) (m 4 v2)) v1) v17) v0)
def bk:=E v7 (s (a jh v17) v4)
def hR:=E iR iZ
def hS:=E iR jl
def eK:=L jf v15
def fX:=E iR (m 5 (k 1024))
def fY:=L (m 0 (k 1024)) v15
def hT:=L (a (k 716) z1) v4
def bM:=G (m 2 (s (m 3 v4) jh)) (a (m 3 (s v17 v0)) v6)
def cA:=E iR (m 6 (k 1024))
def hh:=L (m 2 (a (k 340) z1)) (s v4 v6)
def eL:=L (m 5 v7) (a (a (s (a j4 (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def hV:=L (m 2 (a (k 341) z1)) (s v4 v6)
def fZ:=L z0 (s (a (s (m 2 v4) v7) v6) v17)
def eM:=L j8 j5
def dX:=L (s j3 (m 20 j5)) (m 2 v9)
def hW:=L v9 (k 3358)
def hX:=L v17 z0
def hY:=L (a (k 3358) z1) v9
def hZ:=L (a z0 z1) v17
def dY:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def g0:=L (k 2) j8
def g1:=L (s j3 (m 20 j8)) (m 2 v9)
def dt:=L j5 z0
def du:=L (s (s (a (m 5 (a (a iV v17) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def dZ:=L (m (-8) (k 1024)) v15
def e0:=L (m 8 (k 1024)) iR
def g2:=L j2 v16
def cK:=L (m 4 (s (s (a v17 jh) v7) v4)) v18
def i0:=L v18 (k 1024)
def i2:=L v18 iU
def i3:=L v18 iZ
def e1:=L (s v18 (k 1024)) v13
def e2:=L (s v18 iU) v14
def i4:=L (s v17 (k 1024)) v13
def cB:=L (s v17 iU) v14
def eN:=L (a j2 (m 2 v17)) v16
def dv:=L (a jf (m 3 v18)) v15
def eO:=L jj v18
def hj:=L (a v6 v5) (a v4 v0)
def cL:=L j4 v13
def cM:=L j4 v17
def i6:=L v18 (s j4 (k 1024))
def da:=L (a j2 (m 2 v18)) v16
def e3:=L (a jf (m 3 v17)) v15
def e4:=L j4 v18
def hk:=L (a jf (m 3 v19)) v15
def i7:=L (m 4 (s (s (a v17 jh) v7) v4)) v19
def i8:=L (s v19 (k 1024)) v13
def hl:=L jj v19
def hn:=L (a j2 (m 2 v19)) v16
def i9:=L v19 (s j4 (k 1024))
def ia:=L j4 v19
def ib:=L (s (a (a (s (m 5 (a (a iV v19) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def ic:=L (k 3) v19
def x:Int:=750974568
def z:Int:=12632464941
def A:Int:=2105410773
def B:Int:=6003591666
def D:Int:=5820187548
def I:Int:=5194490613
def N:Int:=1731496871
def V:Int:=21142817715
def b0:Int:=34629935420
def b5:Int:=7047605905
def b6:Int:=7791751668
def ba:Int:=1940062516
def bb:Int:=2001197222
def bc:Int:=250324856
def bd:Int:=30000000000
def be:Int:=4210821647
def bf:Int:=701803591
def bi:Int:=8000
def bj:Int:=90000000000
def bm:Int:=89999985000
def bq:Int:=2597250556
def br:Int:=88306302924
def bw:Int:=103889806260
def bx:Int:=89999992000
def bA:Int:=4210821546
def bB:Int:=1403607182
def bC:Int:=14095211810
def bD:Int:=3880125032
def bE:Int:=4002394444
def bF:Int:=500649712
def bG:Int:=8421643294
def bH:Int:=44153151462
def bI:Int:=51944903130
def bJ:Int:=60000000000
def bV:Int:=20777970852
def bW:Int:=41555932704
def bZ:Int:=103889814260
def ca:Int:=103889821260
def cb:Int:=11640375096
def cc:Int:=12007183332
def cd:Int:=1501949136
def ce:Int:=180000000000
def cf:Int:=25264929882
def cg:Int:=42285635430
def cl:=-19629936420
def cm:Int:=13889862260
def cn:Int:=29435434308
def co:Int:=69222029148
def cp:Int:=69297760532
def cu:=-13889790260
def cv:Int:=51944900130
def cw:Int:=51944907130
def cC:Int:=27703953136
def cD:Int:=69259870840
def cO:=-39259872840
def cP:Int:=1001299424
def cQ:Int:=120000000000
def cR:Int:=16843286588
def cS:Int:=207779612520
def cT:Int:=23280750192
def cU:Int:=24014366664
def cV:Int:=2807214364
def cW:Int:=28190423620
def cX:Int:=29999995000
def cY:Int:=3003898272
def cZ:Int:=360000000000
def d0:Int:=50529859764
def d1:Int:=58870868616
def d2:Int:=62333888556
def d3:Int:=7760250064
def d4:Int:=8004788888
def d5:Int:=8421643092
def d6:Int:=84571270860
def dc:Int:=124667784712
def dd:Int:=176612605848
def de:Int:=1947937917
def df:Int:=207779600520
def dg:Int:=20777962852
def dh:Int:=4629943420
def di:Int:=5194489813
def dy:=-7442265125
def dz:Int:=129862269325
def dA:Int:=13851977568
def dB:Int:=15583472139
def dC:Int:=1731496071
def dD:Int:=1731497671
def dE:Int:=199084292873
def dF:Int:=23074009716
def dG:Int:=287582689061
def dH:Int:=298125878762
def dI:Int:=363614360910
def dJ:Int:=408671110848
def dK:Int:=44864732571
def dL:Int:=5194491813
def dM:Int:=6749027432
def dN:Int:=6916533861
def dO:Int:=69259874840
def dP:Int:=6925990284
def e9:=-117779618520
def ea:=-20777962852
def eb:=-4629927420
def ec:=-58889809260
def ed:Int:=1082184232
def ee:Int:=1298625278
def ef:Int:=14717717154
def eg:Int:=168557634972
def eh:Int:=17314967710
def ei:Int:=2164368464
def ej:Int:=25972453065
def ek:Int:=26601014847
def el:Int:=3462992942
def em:Int:=5194490013
def en:Int:=51944922130
def eo:Int:=76110193740
def ep:Int:=8073111252
def er:Int:=8657480355
def es:Int:=89999952000
def eU:=-215929300620
def eV:=-3472447565
def eW:Int:=103889804260
def eX:Int:=103889820260
def eY:Int:=103889836260
def eZ:Int:=103889954248
def f0:Int:=106957957685
def f1:Int:=108651357288
def f2:Int:=12986153790
def f3:Int:=1319400725702
def f4:Int:=13842516145
def f5:Int:=13851974968
def f6:Int:=148946592198
def f7:Int:=14954910857
def f8:Int:=15150566749
def f9:Int:=15439679002
def fa:Int:=155047329910
def fb:Int:=1554536719
def fc:Int:=168821193150
def fd:Int:=1731496771
def fe:Int:=188949457500
def ff:Int:=19479324675
def fg:Int:=19479373170
def fh:Int:=19553408942
def fi:Int:=207779720520
def fj:Int:=209548967683
def fk:Int:=27666135444
def fl:Int:=29397615515
def fm:Int:=295389900136
def fo:Int:=29999997000
def fp:Int:=323789777388
def fq:Int:=374003354136
def fr:Int:=380929267620
def fs:Int:=380929289620
def ft:Int:=42681375352
def fu:Int:=44026338884
def fv:Int:=4629940420
def fw:Int:=482043533550
def fx:Int:=519449237300
def fy:Int:=5507146832
def fz:Int:=55417357695
def fA:Int:=577165357
def fB:Int:=58889809260
def fC:Int:=602406485
def fD:Int:=6493079895
def fE:Int:=660000000000
def fF:Int:=66007550286
def fG:Int:=67698015851
def fH:Int:=69259890840
def fI:Int:=77917383195
def fJ:Int:=79803044541
def fK:Int:=8657494854
def fL:Int:=92638076234
def g9:=-11555941704
def ga:=-13889782260
def gb:=-196299364200
def gc:=-19629957418
def gd:=-20834685390
def gf:=-21142817715
def gg:=-33773673055
def gh:=-46759879340
def gi:=-58959944381
def gj:=-62333888556
def gk:=-7047605905
def gl:=-78519745680
def gm:Int:=105714088575
def gn:Int:=121204776970
def go:Int:=124667782712
def gp:Int:=1246677847120
def gq:Int:=127976583979
def gr:Int:=140952118100
def gs:Int:=149119401694
def gu:Int:=150000000000
def gv:Int:=157641924845
def gw:Int:=1685576349720
def gx:Int:=214705632004
def gy:Int:=220765757310
def gz:Int:=240000000000
def gA:Int:=259724500650
def gB:Int:=259724515650
def gC:Int:=294354343080
def gD:Int:=299586808975
def gE:Int:=311669424780
def gF:Int:=311669472780
def gG:Int:=311669532780
def gH:Int:=316712576225
def gI:Int:=337641997845
def gJ:Int:=346299334200
def gK:Int:=346299354200
def gL:Int:=374003366136
def gM:Int:=398055091870
def gN:Int:=450000000000
def gO:Int:=491896532532
def gP:Int:=498671101848
def gQ:Int:=519449221300
def gR:Int:=535183920307
def gS:Int:=588898206600
def gT:Int:=600000000000
def gU:Int:=640843069730
def gV:Int:=713452529436
def gW:Int:=748006708272
@[reducible] def c0:List FQ.C:=[p [gX,gY] [1,1],p [gY,gX] [1,1],p [hL,ig] [1,1]]
@[reducible] def c1:List FQ.C:=[p [e6,g6,iz] [4,1,1],p [e6,g6,iK] [4,1,1],p [e6,g6,iM] [4,1,1],p [iN,hq,hs] [2,1,1],p [eu,hy,hz] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [hA,hC] [1,1],p [hD,hF] [1,1],p [h9,hc] [1,1],p [hc,h9] [1,1]]
@[reducible] def c3:List FQ.C:=[p [e6,hN,hQ,hU,hi] [2,1,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [e6,i1,i5,hm,ie,hi] [12,1,6,-6,2,10]]
@[reducible] def c5:List FQ.C:=[p [bN,ih,ii,ij,ik] [4,4,4,1,4],p [eu,dw,e5,cN,il,im,io] [5,3,3,3,4,1,6],p [eu,dw,e5,ip,iq,ir,it] [5,3,3,4,1,3,6],p [eu,dw,iu,iv,hm,iw] [2,1,1,1,-3,1]]
@[reducible] def c6:List FQ.C:=[p [bN,dw,e5,cN,g3,g4,g5,ix,g7] [1,51,43,2,2,1,4,-1,1],p [bN,dw,e5,cN,g3,g4,g5,ho,g7] [1,51,43,2,2,1,4,-1,1],p [bN,dw,e5,cN,g3,g4,g5,iy,g7] [1,51,43,2,2,1,4,1,1],p [bN,e7,c,cN,eP,eQ,hp,eR,iA] [14,6,1,2,2,2,5,-1,1],p [bN,e7,c,cN,eP,eQ,hp,eR,iB] [14,6,1,2,2,2,5,-1,1],p [bN,e7,c,cN,eP,eQ,eR,ho,iC] [14,6,6,2,2,12,-6,1,10],p [bN,e7,c,iD,iE,iF,iG,iH,iI] [14,6,2,2,2,5,-1,1,1],p [bN,e7,c,cN,eP,eQ,eR,iJ,iL] [14,6,6,2,2,12,-6,1,10]]
@[reducible] def c7:List FQ.C:=[p [g,d,c,e,J,b,b2,o,r,eS,bO,db,h,bh,bQ,dx,e8] [3,V,90000048000,7000,13889814260,bx,bi,z,I,eo,bj,cu,B,D,x,A,b6],p [g,d,c,e,J,b2,o,r,f,U,db,h,bh,bQ,dx,i,iO] [1,b5,gu,fo,64629935420,bd,be,N,eh,bd,-34629927420,bb,ba,bc,bf,ef,bx],p [g,d,c,J,b,o,r,b8,eS,bO,g8,db,h,bh,bQ,dx,iP] [1,b5,30000003000,4629932420,bd,be,N,bq,25370064580,bd,3000,-4629924420,bb,ba,bc,bf,bi],p [g,d,c,e,J,b,b2,r,b8,eS,bO,db,h,bh,bQ,bo,bl] [3,V,90000048000,7000,13889814260,bx,bi,I,b6,eo,bj,cu,B,D,x,z,A],p [g,d,j,W,e,b,b2,o,r,f,ct,eT,b4,t,i,et,bR] [3,V,B,13889814260,7000,bx,bi,z,I,bI,x,-5725371269,D,A,bH,bZ,es],p [g,d,j,bN,b,o,r,b8,dQ,ct,b4,t,gZ,cq,hr,bt,h0] [1,b5,bb,3000,bd,be,N,bq,dM,bc,ba,bf,cw,fo,17314971710,b0,bd],p [g,d,j,W,bN,b,o,r,f,ct,eT,b4,t,i,et,h1,bR] [1,b5,bb,dh,3000,bd,be,N,eh,bc,-1908458423,ba,bf,ef,34629943420,bi,fo],p [g,d,j,e,b,o,r,b8,ht,dQ,ct,b4,t,hu,cq,bt,h0] [1,b5,bb,5000,bd,be,N,bq,bi,dM,bc,ba,bf,b0,-4629959420,b0,bd],p [g,d,j,W,b,b2,o,r,U,ct,eT,b4,t,e8,bt,et,bR] [3,V,B,13889821260,bx,bi,z,I,7000,x,-5725371269,D,A,b6,bw,bZ,es],p [g,d,j,c,e,b,o,r,ch,U,dQ,ct,b4,t,d7,gZ,hv] [1,b5,bb,dh,fv,bd,be,N,34629943420,bd,dM,bc,ba,bf,5194509112,b0,bq],p [g,d,j,q,c,e,b,r,bu,f,ch,U,g8,dQ,ct,bo,bl] [1,b5,bb,ba,dh,fv,bd,N,29435426308,bq,bi,bd,b0,dM,bc,be,bf],p [g,d,j,q,c,e,b,o,r,bu,f,ch,U,g8,ct,hw,hx] [1,b5,bb,ba,dh,fv,bd,be,N,29435426308,bq,bi,bd,b0,bc,dM,bf]]
@[reducible] def c8:List FQ.C:=[p [g,d,bN,c,b,o,r,f,U,b7,db,h,bh,bQ,dx,i,fM,cx] [1,b5,29999987000,11000,bd,be,N,eh,29999992000,bi,64629935420,bb,ba,bc,bf,ef,cD,b0],p [g,d,c,b,o,r,f,U,b7,db,h,bh,bQ,dx,i,fM,cx,bS] [87,613141713735,450000762000,2610000000000,366341483289,90640253777,1506402190770,1859999629000,600000436000,5622804381540,174104158314,168785438892,21778262472,61056912417,1280441392398,7225608243080,2412804641540,29999987000],p [g,d,c,b,b2,o,r,f,U,db,h,bh,bQ,dx,i,fM,cx,bX] [201,1416568786905,3150002502000,5129999534000,900000466000,846375151047,168030885071,3480308509710,5580000035000,0xe4541c4decc,402240641622,389952565716,50315296056,141062521791,2958261147954,18421234760840,6060617625420,89999993000],p [g,d,j,q,W,c,e,J,b,o,dR,cE,bO,b7,y,M,cr,t] [2,bC,bE,bD,fG,fm,f1,ff,bJ,bG,ei,fK,f8,eZ,gc,bF,ee,bB],p [g,d,j,q,W,c,e,J,b,dR,cE,bO,b7,y,M,cr,bo,bl] [2,bC,bE,bD,fG,fm,f1,ff,bJ,ei,fK,f8,eZ,gc,bF,ee,bG,bB],p [g,d,j,q,W,c,e,b,o,cE,bO,b7,ev,y,M,bv,cr,t] [3,V,B,D,f0,fw,fe,bj,z,fg,f2,fc,fD,gg,x,ed,de,A],p [g,d,j,q,W,c,e,b,cE,bO,b7,ev,y,M,bv,cr,bo,bl] [3,V,B,D,f0,fw,fe,bj,fg,f2,fc,fD,gg,x,ed,de,z,A],p [g,d,j,q,c,e,b,o,b9,bT,f,U,y,M,bv,i,ew,t] [3,V,B,D,f6,fj,bj,z,fI,cv,bI,fl,gh,x,N,bH,eY,A],p [g,d,j,q,c,e,b,b9,bT,f,U,y,M,bv,i,ew,bo,bl] [3,V,B,D,f6,fj,bj,fI,cv,bI,fl,gh,x,N,bH,eY,z,A],p [g,d,j,q,c,e,J,b,o,b8,eS,bO,y,M,cx,ey,t,bU] [2,bC,bE,bD,11518087612,3462987742,139122160165,bJ,bG,5194501112,33425160450,51342515645,cl,bF,51944914130,N,bB,121204796970],p [g,d,j,q,W,c,b,o,b9,dR,f,U,b7,y,M,i,t,d8] [18,126856906290,36021549996,34921125288,2296192036698,2140357548308,540000000000,75794789646,155834706390,2000,311669418780,1122010074408,935008418340,-176669421780,4505847408,264918908772,12632464638,15583470839],p [g,d,j,q,c,e,J,b,o,b9,bT,f,y,M,i,t,fN,dS] [4,cW,d4,d3,94705628004,214705616004,87779632520,cQ,cR,fH,16110187740,cD,cO,cP,d1,cV,dD,dC],p [g,d,j,q,W,c,e,J,b,o,f,b7,y,M,i,cx,t,cF] [2,bC,bE,bD,78519765680,eg,dc,er,bJ,bG,b0,en,cl,bF,cn,ej,bB,N],p [g,d,j,q,W,c,e,J,b,o,b9,f,b7,y,M,i,t,ez] [12,d6,cU,cT,194079094720,803566185312,gW,df,cZ,d0,dO,cS,fi,e9,cY,dd,d5,N],p [g,d,j,q,W,c,e,J,b,o,b9,f,b7,y,M,i,t,h2] [24,169142541720,48028733328,46561500384,526677939120,1884171869984,1496013416544,415559201040,720000000000,101059719528,dO,415559225040,554079190720,-235559237040,6007796544,353225211696,16843286184,N],p [g,d,j,q,W,c,e,b,b9,f,b7,y,M,bv,i,ey,bo,bl] [6,cg,cc,cb,gv,gV,gL,ce,51944894130,bw,gF,-58889807260,cd,400,br,em,cf,bA]]
@[reducible] def c9:List FQ.C:=[p [g,d,j,q,W,J,b,o,f,U,bO,y,M,i,cs,t,fO,bU] [8,56380847240,16009577776,15520500128,120678013069,527579901754,gz,33686573176,112020596714,221631607488,26499144966,gl,2002598848,91242592266,5194491413,5614428728,dC,173149703100],p [g,d,j,q,W,c,b,o,b9,f,U,b7,y,M,i,cs,t,d8] [2,bC,bE,bD,255132442022,237817493812,bJ,bG,17314970710,b0,go,eX,cl,bF,cn,100,bB,fd],p [g,d,j,q,W,c,J,b,o,b9,f,U,y,M,i,t,fN,dS] [4,cW,d4,d3,198595428264,94705628004,eX,cQ,cR,fH,cD,214705616004,cO,cP,d1,cV,dD,dC],p [g,d,j,q,W,c,J,b,o,f,U,dj,y,M,i,cs,t,cF] [4,cW,d4,d3,189937959909,94705644004,eW,cQ,cR,cD,gx,69259906840,cO,cP,d1,N,cV,N],p [g,d,j,q,W,c,J,b,o,b9,f,U,dj,y,M,i,t,ez] [12,d6,cU,cT,734306082472,388006744272,df,cZ,d0,dO,cS,gW,fi,e9,cY,dd,d5,N],p [g,d,j,q,W,c,J,b,o,b9,f,U,b7,y,M,i,t,h2] [24,169142541720,48028733328,46561500384,2022691355664,1884171869984,415559201040,720000000000,101059719528,dO,415559225040,1496013416544,554079190720,-235559237040,6007796544,353225211696,16843286184,N],p [g,d,j,q,c,e,J,b,o,f,U,y,M,i,t,h3,fP,bU] [4,cW,d4,d3,25445737164,129335537424,242409601940,cQ,cR,cD,16110187740,cO,cP,d1,cV,dD,dC,fH],p [g,d,j,q,W,c,b,o,b9,f,U,b7,y,M,i,t,h3,d8] [2,bC,bE,bD,255132444522,237817493812,bJ,bG,17314970710,b0,go,eX,cl,bF,cn,bB,100,fd],p [g,d,j,q,W,c,e,J,b,o,b9,f,b7,y,M,i,t,dS] [2,bC,bE,bD,26574859550,133927697552,dc,34629933420,bJ,bG,17314968710,b0,34629953420,cl,bF,cn,bB,N],p [g,d,j,q,W,c,e,J,b,o,f,b7,y,M,i,cs,t,cF] [4,cW,d4,d3,44492234745,233225457684,gx,eW,cQ,cR,cD,69259906840,cO,cP,d1,N,cV,N],p [g,d,j,q,W,c,e,J,b,o,f,b7,y,M,i,cs,t,fQ] [4,cW,d4,d3,44492234745,233225457684,gx,eW,cQ,cR,cD,69259906840,cO,cP,d1,N,cV,N],p [g,d,j,q,c,e,J,b,o,f,U,y,M,i,cs,t,eA,bU] [8,56380847240,16009577776,15520500128,62434781468,195182805578,461732589600,gz,33686573176,138519741680,107251951890,gl,2002598848,117741737232,3462995342,5614428728,fA,126976474540],p [g,d,j,q,c,e,J,b,o,f,U,y,M,i,cs,t,eB,bU] [56,394665930680,112067044432,108643500896,356240320296,1187358378376,3324474584320,1680000000000,235806012232,969638191760,848881773920,-549638219760,14018191936,824192160624,27703959536,39301001096,dC,900378628920],p [g,d,j,q,W,c,b,o,b9,f,U,b7,y,M,i,t,eB,d8] [6,cg,cc,cb,765397339566,713452501436,ce,cf,51944902130,bw,fq,311669464780,ec,cd,br,bA,50,em],p [g,d,j,q,c,e,J,b,b9,f,U,y,M,bv,i,cs,bo,bl] [3,V,B,D,79686701358,91230005498,86574845550,bj,43287437775,bI,78456686860,-26559077845,x,fA,bH,1731497271,z,A],p [g,d,j,q,W,c,e,J,b,o,f,b7,y,M,i,cx,eC,t] [2,bC,bE,bD,fC,eg,dc,er,bJ,bG,b0,en,cl,bF,cn,ej,N,bB]]
@[reducible] def c10:List FQ.C:=[p [g,d,j,q,W,c,e,J,b,f,b7,y,M,i,cx,eC,bo,bl] [2,bC,bE,bD,fC,eg,dc,er,bJ,b0,en,cl,bF,cn,ej,N,bG,bB],p [g,d,j,q,W,J,b,o,f,U,bO,y,M,i,bS,t,fO,bU] [12,d6,cU,cT,271920619331,921232137956,cZ,d0,90113523876,228557582972,117666088644,e9,cY,58946517204,5194491413,d5,di,467504211170],p [g,d,j,q,W,c,b,o,b9,f,U,b7,y,M,i,bS,t,d8] [2,bC,bE,bD,255132421522,237817463812,bJ,bG,17314982710,b0,go,eW,cl,bF,cn,200,bB,1731496671],p [g,d,j,q,W,c,J,b,o,f,U,b7,y,M,i,bS,t,cF] [22,fa,fu,ft,1897421164467,1698299266302,fr,fE,fL,fs,f3,fx,eU,fy,fp,I,f9,f5],p [g,d,j,q,W,c,J,b,o,b9,f,U,b7,y,M,i,t,ez] [12,d6,cU,cT,942085802992,803566185312,df,cZ,d0,dO,cS,gW,fi,e9,cY,dd,d5,N],p [g,d,j,q,c,e,J,b,o,f,U,y,M,i,bS,t,fP,bU] [8,56380847240,16009577776,15520500128,50891474328,215383633073,519449157300,gz,33686573176,138519741680,75507817255,gl,2002598848,117741737232,dD,5614428728,di,190464711810],p [g,d,j,q,c,e,J,b,o,b9,f,U,dj,y,M,i,t,dS] [2,bC,bE,bD,64667790712,116612690842,34629933420,bJ,bG,17314968710,b0,8055093870,34629953420,cl,bF,cn,bB,N],p [g,d,j,q,W,c,e,J,b,o,f,dj,y,M,i,bS,t,cF] [22,fa,fu,ft,58571201465,659400791702,f3,fr,fE,fL,fs,fx,eU,fy,fp,I,f9,f5],p [g,d,j,q,c,e,J,b,o,b9,f,U,dj,y,M,i,t,ez] [12,d6,cU,cT,388006744272,734306082472,df,cZ,d0,dO,cS,13700625800,fi,e9,cY,dd,d5,N],p [g,d,j,q,W,c,e,J,b,o,f,dj,y,M,i,bS,t,fQ] [22,fa,fu,ft,58571201465,659400791702,f3,fr,fE,fL,fs,fx,eU,fy,fp,I,f9,f5],p [g,d,j,q,c,e,J,b,o,f,U,y,M,i,bS,t,eA,bU] [48,338285083440,96057466656,93123000768,409238642228,1500081390958,2908915351280,1440000000000,202119439056,831118450080,349157107270,-471118474080,12015593088,706450423392,10388986026,33686572368,di,0xf1e32cae68],p [g,d,j,q,W,c,b,o,b9,f,U,b7,y,M,i,t,eA,d8] [6,cg,cc,cb,765397335566,713452493436,ce,cf,51944904130,bw,fq,311669460780,ec,cd,br,bA,100,em],p [g,d,j,q,c,e,J,b,o,f,U,y,M,i,bS,t,eB,bU] [104,732951014120,208124511088,201766501664,661589166264,2877904577144,6648949248640,3120000000000,437925451288,1800756641840,903684277120,-0xeda9d71350,26033785024,1530642584016,27703959536,72987573464,di,2424096355400],p [g,d,j,q,c,e,J,b,o,b9,f,U,y,M,i,t,fN,dS] [4,cW,d4,d3,94705628004,198595428264,eX,cQ,cR,fH,cD,16110187740,cO,cP,d1,cV,dD,dC],p [g,d,j,q,W,c,e,J,b,o,f,b7,y,M,i,bS,t,cF] [22,fa,fu,ft,578020438765,1698299266302,f3,fr,fE,fL,fs,fx,eU,fy,fp,I,f9,f5],p [g,d,j,q,c,e,J,b,b9,f,U,y,M,bv,i,bS,bo,bl] [15,gm,30017958330,29100937740,gS,gU,gA,gN,gI,gB,gM,-121252074085,3754872840,di,gy,dL,63162324705,10527053865]]
@[reducible] def c11:List FQ.C:=[p [g,d,j,q,W,J,b,o,f,U,bO,y,M,i,bX,t,fO,bU] [10,70476059050,20011972220,19400625160,196299316200,828295848115,300000000000,42108216470,101067060295,225094595230,72082616805,-98149682100,2503248560,75094554735,5194491413,7018035910,el,398244328330],p [g,d,j,q,W,c,b,o,b9,f,U,b7,y,M,i,bX,t,d8] [2,bC,bE,bD,255132427522,237817473812,bJ,bG,17314980710,b0,dc,103889808260,cl,bF,cn,200,bB,1731496671],p [g,d,j,q,W,c,J,b,o,f,U,b7,y,M,i,bX,t,cF] [20,gr,40023944440,38801250320,1798123426335,gw,gJ,gT,84216432940,gK,gp,gQ,gb,5006497120,gC,I,14036071820,12120478097],p [g,d,j,q,c,e,J,b,o,f,U,y,M,i,bX,t,fP,bU] [6,cg,cc,cb,38168605746,150715864361,415559333040,ce,cf,bw,67452723385,ec,cd,br,dD,bA,el,155834766390],p [g,d,j,q,W,c,e,J,b,o,f,b7,y,M,i,bX,t,cF] [20,gr,40023944440,38801250320,551445579215,gw,gp,gJ,gT,84216432940,gK,gQ,gb,5006497120,gC,I,14036071820,12120478097],p [g,d,j,q,W,c,e,J,b,o,f,b7,y,M,i,bX,t,fQ] [20,gr,40023944440,38801250320,551445579215,gw,gp,gJ,gT,84216432940,gK,gQ,gb,5006497120,gC,I,14036071820,12120478097],p [g,d,j,q,c,e,J,b,o,f,U,y,M,i,bX,t,eA,bU] [18,126856906290,36021549996,34921125288,149135746658,521407451923,1177418140280,540000000000,75794789646,311669418780,167728240735,-176669427780,4505847408,264918908772,5194493013,12632464638,1731496471,432874369750],p [g,d,j,q,c,e,J,b,o,f,U,y,M,i,bX,t,eB,bU] [40,281904236200,80047888880,77602500640,254457371640,0xeca1237b00,2770395553600,1200000000000,168432865880,692598708400,438141512760,-392598728400,10012994240,588708686160,13851979768,28072143640,1731496471,0xf1e32c3168],p [g,d,j,q,c,e,J,b,b9,f,U,y,M,bv,i,bX,bo,bl] [12,d6,cU,cT,gO,gR,df,cZ,gG,cS,gH,-100464653810,cY,el,dd,dL,d0,d5],p [g,d,j,q,W,c,e,J,b,o,dR,cE,bO,b7,bK,cG,cr,bl] [2,bC,bE,bD,fG,fm,f1,ff,bJ,bG,ei,fK,f8,eZ,gc,bF,ee,bB],p [g,d,j,q,W,c,e,b,o,cE,bO,b7,ev,bK,cG,bv,cr,bl] [3,V,B,D,f0,fw,fe,bj,z,fg,f2,fc,fD,gg,x,ed,de,A],p [g,d,j,q,c,e,b,o,b9,bT,f,U,bK,cG,bv,i,ew,bl] [3,V,B,D,f6,fj,bj,z,fI,cv,bI,fl,gh,x,N,bH,eY,A],p [g,d,j,q,W,c,e,b,o,b9,f,b7,bK,cG,bv,i,ey,bl] [6,cg,cc,cb,gv,gV,gL,ce,cf,51944894130,bw,gF,-58889807260,cd,400,br,em,bA],p [g,d,j,q,c,e,J,b,o,b9,f,U,bK,cG,bv,i,cs,bl] [3,V,B,D,79686701358,91230005498,86574845550,bj,z,43287437775,bI,78456686860,-26559077845,x,fA,bH,1731497271,A],p [g,d,j,q,W,c,e,J,b,o,f,b7,bK,cG,i,cx,eC,bl] [2,bC,bE,bD,fC,eg,dc,er,bJ,bG,b0,en,cl,bF,cn,ej,N,bB],p [g,d,j,q,c,e,J,b,o,b9,f,U,bK,cG,bv,i,bS,bl] [15,gm,30017958330,29100937740,gS,gU,gA,gN,63162324705,gI,gB,gM,-121252074085,3754872840,di,gy,dL,10527053865]]
@[reducible] def c12:List FQ.C:=[p [g,d,j,q,c,e,J,b,o,b9,f,U,bK,cG,bv,i,bX,bl] [12,d6,cU,cT,gO,gR,df,cZ,d0,gG,cS,gH,-100464653810,cY,el,dd,dL,d5],p [g,d,j,q,W,c,e,J,b,o,dR,cE,bO,b7,cy,cH,cr,bl] [2,bC,bE,bD,fG,fm,f1,ff,bJ,bG,ei,fK,f8,eZ,19629957418,bF,ee,bB],p [g,d,j,q,W,c,e,b,o,cE,bO,b7,ev,cy,cH,bv,cr,bl] [3,V,B,D,f0,fw,fe,bj,z,fg,f2,fc,fD,33773673055,x,ed,de,A],p [g,d,j,q,c,e,b,o,b9,bT,f,U,cy,cH,bv,i,ew,bl] [3,V,B,D,f6,fj,bj,z,fI,cv,bI,fl,46759879340,x,N,bH,eY,A],p [g,d,j,q,W,c,e,b,o,b9,f,b7,cy,cH,bv,i,ey,bl] [6,cg,cc,cb,gv,gV,gL,ce,cf,51944894130,bw,gF,58889807260,cd,400,br,em,bA],p [g,d,j,q,c,e,J,b,o,b9,f,U,cy,cH,bv,i,cs,bl] [3,V,B,D,79686701358,91230005498,86574845550,bj,z,43287437775,bI,78456686860,26559077845,x,fA,bH,1731497271,A],p [g,d,j,q,W,c,e,J,b,o,f,b7,cy,cH,i,cx,eC,bl] [2,bC,bE,bD,fC,eg,dc,er,bJ,bG,b0,en,19629936420,bF,cn,ej,N,bB],p [g,d,j,q,c,e,J,b,o,b9,f,U,cy,cH,bv,i,bS,bl] [15,gm,30017958330,29100937740,gS,gU,gA,gN,63162324705,gI,gB,gM,121252074085,3754872840,di,gy,dL,10527053865],p [g,d,j,q,c,e,J,b,o,b9,f,U,cy,cH,bv,i,bX,bl] [12,d6,cU,cT,gO,gR,df,cZ,d0,gG,cS,gH,100464653810,cY,el,dd,dL,d5],p [g,d,j,w,b,o,r,h4,ch,U,dQ,ct,b4,t,cr,d7,h5,hB] [1,b5,bb,564549893,bd,be,100,9222030748,bZ,20777966252,dM,bc,ba,bf,fd,87139404242,8657483855,4328736528],p [g,d,j,W,bN,b,o,r,h4,ct,eT,b4,t,cr,d7,h5,h1,et] [1,b5,bb,33849012175,31167009672,bd,be,ed,fo,bc,-8401584813,ba,bf,649312639,1863187970,3246563195,38958766340,60602448980],p [l,b4,w,c,e,b,b2,h,r,bu,f,bL,bo,y,bP,dk,bQ,b3] [3,B,bm,cm,ca,bx,bi,z,I,br,b6,V,gs,eV,x,bZ,D,A],p [l,b4,b1,w,c,e,b,b2,h,r,bu,f,y,bP,dk,cI,dl,b3] [3,B,D,bm,cm,ca,bx,bi,z,I,br,b6,eV,x,bZ,gs,gf,A],p [l,b4,b1,w,c,e,b,b2,h,r,bu,f,y,bP,dk,ci,cj,b3] [3,B,D,bm,cm,ca,bx,bi,z,I,br,b6,eV,x,bZ,-142071795789,b5,A],p [l,b4,b1,w,c,e,b,b2,h,r,bu,f,y,bP,dk,dT,dm,b3] [3,B,D,bm,cm,ca,bx,bi,z,I,br,b6,eV,x,bZ,gq,V,A],p [l,b1,w,c,e,b,b2,h,r,bu,f,bL,bo,eD,ck,bh,b3,dk] [3,D,bm,cm,ca,bx,bi,z,I,br,b6,V,gs,5725371269,x,B,A,bZ]]
@[reducible] def c13:List FQ.C:=[p [l,d,b1,b,h,r,b8,bz,hE,eE,eF,eD,ck,bh,b3,bR,bt,bg] [1,b5,ba,29999998000,be,N,bq,3000,2000,4629941420,29999996000,1908457423,bc,bb,bf,29999986000,b0,21971073427],p [l,d,b1,w,e,b,b2,h,r,b8,eD,ck,bh,b3,cq,bt,h6,bg] [3,V,D,bm,7000,bx,bi,z,I,b6,5725371269,x,B,A,es,bw,bZ,fJ],p [l,d,J,eG,b,h,r,bT,f,bz,bn,bg,dn,dp,cz,d9,bR,i] [1,b5,4629935420,bi,bd,be,N,bd,eh,5000,eb,ek,bb,ba,bc,bf,29999992000,ef],p [l,d,bN,eG,b,h,r,bT,bz,bn,bg,dn,dp,cz,d9,bR,e8,bt] [1,b5,4629935420,bi,bd,be,N,b0,fv,eb,ek,bb,ba,bc,bf,25370056580,bq,b0],p [l,d,w,c,e,b,h,r,ch,eH,bn,bg,dn,dp,cz,d9,d7,h7] [1,b5,cX,dh,34629940420,bd,be,N,bi,b0,eb,ek,bb,ba,bc,bf,39824444532,bq],p [l,d,w,e,b,b2,h,r,b8,bn,bg,dn,dp,cz,d9,cq,bt,h8] [3,V,bm,7000,bx,bi,z,I,b6,cu,fJ,B,D,x,A,es,bw,bZ],p [l,d,b1,w,c,e,b2,h,r,b8,hG,bg,bK,bh,hH,b3,hI,bt] [1,b5,ba,cX,gu,59999997000,bd,be,N,bq,bx,ek,f4,bb,bc,bf,64629935420,b0]]
@[reducible] def c14:List FQ.C:=[p [l,b4,b1,w,c,e,b,h,cJ,bu,f,bp,ch,bL,bo,hJ,ha,dk,hb] [1,bb,ba,28533937457,76986610420,105520549877,bd,be,1466057543,7444563163,473735932,1466057543,22901485076,b5,27360428434,88479776,bc,23456918688,bf],p [l,b4,b1,w,c,e,bs,b,b2,h,r,b8,bp,bL,bo,hK,ha,bY,hb] [3,B,D,bm,cp,bW,cC,co,bV,z,I,b6,b0,V,fF,4663610157,x,d2,A],p [l,b4,w,c,e,bs,b,b2,h,r,b8,bp,bL,bo,y,bP,bY,bQ,b3] [3,B,bm,cp,bW,cC,co,bV,z,I,b6,b0,V,fF,dN,x,d2,D,A],p [l,b4,b1,w,c,e,bs,b,b2,h,r,b8,bp,y,bP,bY,cI,dl,b3] [3,B,D,bm,cp,bW,cC,co,bV,z,I,b6,b0,dN,x,d2,fF,gf,A],p [l,b4,b1,w,c,e,bs,b,b2,h,r,b8,bp,y,bP,bY,ci,cj,b3] [3,B,D,bm,cp,bW,cC,co,bV,z,I,b6,b0,dN,x,d2,gi,b5,A],p [l,b4,b1,w,c,e,bs,b,b2,h,r,b8,bp,y,bP,bY,dT,dm,b3] [3,B,D,bm,cp,bW,cC,co,bV,z,I,b6,b0,dN,x,d2,dK,V,A],p [l,b1,w,c,e,bs,b,b2,h,r,b8,ck,bK,bh,b3,bY,bt,fR,dl] [1,ba,cX,11555941704,dA,dg,dF,dP,be,N,bq,bc,fb,bb,bf,dg,b0,-22002516762,gk],p [l,b1,w,c,e,bs,b,b2,h,r,b8,ck,bK,bh,b3,bY,bt,ci,cj] [3,D,bm,34667825112,bW,d2,co,bV,z,I,b6,x,4663610157,B,A,d2,bw,gi,b5],p [l,b1,w,c,e,bs,b,b2,h,r,b8,ck,bK,bh,b3,bY,bt,dT,dm] [1,ba,cX,11555941704,dA,dg,dF,dP,be,N,bq,bc,fb,bb,bf,dg,b0,f7,b5],p [l,b1,w,c,e,b,b2,h,r,bu,bL,eD,ck,bh,b3,bY,fS,dq,h6] [2,bD,53506863610,72607869900,2646608404,27509686126,32490313874,bG,ei,56273618060,bC,558012689,bF,bE,bB,fh,26046535332,ee,36670861270],p [l,b1,w,e,b,b2,h,r,b8,ck,bK,bh,b3,bY,cq,dU,bt,fR,dl] [1,ba,cX,dA,dF,dP,be,N,bq,bc,fb,bb,bf,dg,g9,ea,b0,-22002516762,gk],p [l,b1,w,e,b,b2,h,r,b8,ck,bK,bh,b3,bY,cq,dU,bt,ci,cj] [3,D,bm,bW,co,bV,z,I,b6,x,4663610157,B,A,d2,-34667825112,gj,bw,gi,b5],p [l,b1,w,e,b,b2,h,r,b8,ck,bK,bh,b3,bY,cq,dU,bt,dT,dm] [1,ba,cX,dA,dF,dP,be,N,bq,bc,fb,bb,bf,dg,g9,ea,b0,f7,b5],p [l,b4,b1,w,c,e,b,h,cJ,bu,f,bp,bL,eE,eF,fT,ck,cy,b3] [1,bb,ba,20117959135,25407899872,53676400001,bd,be,N,24240943695,bq,N,b5,fh,8150538994,20777970452,bc,5371452165,bf],p [l,b4,b1,w,c,e,b,h,cJ,bu,f,bp,bL,eE,eF,fT,hM,t,b3] [1,bb,ba,20117959135,25407899872,53676400001,bd,be,N,24240943695,bq,N,b5,fh,8150538994,20777970452,4620477597,bc,bf],p [l,b4,b1,w,c,e,b,h,cJ,bu,f,bp,bL,eE,eF,fT,dr,bP,b3] [1,bb,ba,20117959135,25407899872,53676400001,bd,be,N,24240943695,bq,N,b5,fh,8150538994,20777970452,4620477597,bc,bf]]
@[reducible] def c15:List FQ.C:=[p [l,d,w,c,e,b,b2,h,r,bu,f,bo,bn,bh,eI,hd,dV,hO,dW] [3,V,bm,cm,ca,bx,bi,z,I,br,b6,gq,cu,B,D,x,cw,cw,A],p [l,d,w,c,e,b,b2,h,r,bu,f,bo,bn,eJ,bQ,he,dV,hP,fU] [3,V,bm,cm,ca,bx,bi,z,I,br,b6,gq,cu,B,D,x,cw,cw,A],p [l,d,w,c,e,b,b2,h,r,bu,f,bn,bg,eJ,hf,cz,dV,fV,fW] [3,V,bm,cm,ca,bx,bi,z,I,br,b6,cu,fJ,B,D,x,cw,cw,A],p [l,d,w,c,e,b,b2,h,r,bu,f,bn,bg,dn,dp,cz,dV,d9,fV] [3,V,bm,cm,ca,bx,bi,z,I,br,b6,cu,fJ,B,D,x,cw,A,cw],p [l,d,w,e,b,h,r,ch,bn,bg,dn,dp,cz,d9,bR,dq,d7,fS,hg] [1,b5,21342511145,20777966252,bd,be,100,bZ,30000008000,ek,bb,ba,bc,bf,9222030748,fd,77917373494,8657483855,4328736528],p [l,d,b4,b1,w,c,e,bs,b,h,r,b8,bp,bo,ds,bk,hR,bl,fU] [3,V,B,D,69222014148,cp,bW,6925982284,48444058296,z,I,b6,b0,dK,bV,gj,dN,x,A],p [l,d,w,c,e,bs,b,h,r,b8,bp,bo,ds,bk,hS,bh,eI,eK,fW] [3,V,69222014148,cp,bW,6925982284,48444058296,z,I,b6,b0,dK,bV,gj,dN,B,D,x,A],p [l,d,b4,w,b,h,r,b8,bz,ds,bk,bg,fX,bQ,fY,dW,hT,bt,bR] [1,b5,bb,29999996000,29999992000,be,N,bq,5000,4000,-4000,26601006847,-1157481855,ba,bc,bf,34629931420,b0,29999976000],p [l,d,b4,w,e,b,b2,h,r,b8,bo,bk,fX,bQ,fY,dW,bt,cq,dU] [1,b5,bb,cX,dA,dF,dP,be,N,bq,f7,ea,2305511287,ba,bc,bf,b0,g9,ea],p [l,d,b4,w,c,e,b,b2,h,r,bu,bo,bk,fX,bQ,fY,dW,e8,fS] [1,b5,bb,cX,11555941704,dA,dF,dP,be,N,b0,f7,ea,2305511287,ba,bc,bf,bq,dg],p [l,d,b1,c,e,b,h,cJ,bz,bM,bk,bg,cA,bh,t,dq,b3,hh,bt] [3,V,D,59990802651,101470984975,bj,z,3246552696,48519808676,47616229697,155834931372,201007988497,-29444936127,B,x,de,A,77917321698,84410427090],p [l,d,b1,c,e,b,h,cJ,bu,bz,bk,eL,bg,cA,bh,t,dq,b3,hV] [5,35238029525,9700312580,99984671085,105630002029,gu,21054108235,5410921160,140684045150,144354654056,21643737135,47616229697,366757467293,-49074893545,10005986110,1251624280,3246563195,3509017955,177478432527],p [l,d,b1,c,e,b,h,f,bk,bg,cA,bh,t,i,fZ,eM,dX,b3,hW] [3,V,D,1184343925164,1140454098904,bj,z,bI,519449103300,1118701251141,-211252088085,B,x,bH,177779649520,133889817260,20777963652,A,36361436691],p [l,d,b1,c,b,h,f,bz,bk,bg,cA,bh,t,i,fZ,dX,b3,hh,hX] [4,cW,d3,25445737164,cQ,cR,cD,145445725164,135621319131,377646697650,cO,d4,cP,d1,2898462549,3462993742,cV,268344167713,98092919162],p [l,d,b1,w,b,h,f,bk,bg,cA,bh,t,i,fZ,eM,b3,hY,bR,hZ] [1,b5,ba,41543307640,bd,be,eh,-11543309140,3514396567,-1157483855,bb,bc,ef,11543315640,1500,bf,N,29999995500,23086626280],p [l,d,b1,w,e,b,h,b8,bk,dY,bg,cA,bh,t,dX,b3,cq,dU,bt] [6,cg,cb,179999970000,356688365426,ce,cf,15583503336,69259894840,138519777680,dH,ec,cc,cd,I,bA,-730767494146,17314988710,cS]]
@[reducible] def c16:List FQ.C:=[p [l,d,b1,w,b,h,f,bM,bk,eL,bg,cA,bh,t,i,g0,g1,b3,bR] [6,cg,cb,827579824754,ce,cf,bw,gn,gE,12000,dH,ec,cc,cd,br,187001677068,I,bA,470891471328],p [l,d,b1,c,e,b,h,f,bz,bM,bk,bg,cA,bh,t,i,dt,du,b3] [3,V,D,dJ,dE,bj,z,bI,gD,dz,dI,dG,-55417357695,B,x,bH,cv,I,A],p [l,d,b1,w,c,b,h,f,bz,bM,bk,bg,cA,bh,t,i,dt,du,b3] [3,V,D,dE,dJ,bj,z,bI,gP,dz,dI,dG,-55417357695,B,x,bH,cv,I,A],p [l,d,b4,b1,w,c,e,b,h,cJ,bp,bM,bk,dY,bg,dr,dZ,dq,b3] [3,V,B,D,27233144558,202839235263,178127602681,bj,z,3246552696,28136809030,49780598161,134191227734,21643703638,149063107365,29444936127,x,de,A],p [l,d,b4,b1,w,c,e,b,h,f,bk,dY,bg,dr,dZ,i,eM,dX,b3] [6,cg,cc,cb,145369992580,696137516726,fq,ce,cf,bw,69259894840,121204788970,dH,fB,cd,br,17314988710,I,bA],p [l,d,b4,b1,w,b,h,f,bz,bM,bk,eL,bg,dr,dZ,i,g0,g1,b3] [6,cg,cc,cb,670616000978,ce,cf,bw,313927647552,gn,gE,12000,dH,fB,cd,br,30037853292,I,bA],p [l,d,b4,b1,c,e,b,h,f,bz,bM,bk,bg,dr,dZ,i,dt,du,b3] [3,V,B,D,dJ,dE,bj,z,bI,gD,dz,dI,dG,fz,x,bH,cv,I,A],p [l,d,b4,b1,w,c,b,h,f,bz,bM,bk,bg,dr,dZ,i,dt,du,b3] [3,V,B,D,dE,dJ,bj,z,bI,gP,dz,dI,dG,fz,x,bH,cv,I,A],p [l,d,b4,b1,w,c,e,b,h,cJ,bp,bM,bk,dY,bg,bP,e0,dq,b3] [3,V,B,D,27233144558,202839235263,178127602681,bj,z,3246552696,28136809030,49780598161,134191227734,21643703638,149063107365,x,29444936127,de,A],p [l,d,b4,b1,w,c,e,b,h,f,bk,dY,bg,bP,e0,i,eM,dX,b3] [6,cg,cc,cb,145369992580,696137516726,fq,ce,cf,bw,69259894840,121204788970,dH,cd,fB,br,17314988710,I,bA],p [l,d,b4,b1,w,b,h,f,bz,bM,bk,eL,bg,bP,e0,i,g0,g1,b3] [6,cg,cc,cb,670616000978,ce,cf,bw,313927647552,gn,gE,12000,dH,cd,fB,br,30037853292,I,bA],p [l,d,b4,b1,c,e,b,h,f,bz,bM,bk,bg,bP,e0,i,dt,du,b3] [3,V,B,D,dJ,dE,bj,z,bI,gD,dz,dI,dG,x,fz,bH,cv,I,A],p [l,d,b4,b1,w,c,b,h,f,bz,bM,bk,bg,bP,e0,i,dt,du,b3] [3,V,B,D,dE,dJ,bj,z,bI,gP,dz,dI,dG,x,fz,bH,cv,I,A],p [l,b4,b1,w,c,e,bs,b,h,r,b8,bp,bM,ds,bk,fR,dl,eK,g2] [3,B,D,71527525435,20882023505,48472466565,f4,eo,z,I,b6,b0,11527556435,6944903130,gd,-29119369694,gf,x,A],p [l,b4,b1,w,c,e,bs,b,h,r,b8,bp,bM,ds,bk,ci,cj,eK,g2] [3,B,D,71527525435,20882023505,48472466565,f4,eo,z,I,b6,b0,11527556435,6944903130,gd,-22071763789,b5,x,A],p [l,b4,b1,w,c,e,bs,b,h,r,b8,bp,bM,ds,bk,dT,dm,eK,g2] [3,B,D,71527525435,20882023505,48472466565,f4,eo,z,I,b6,b0,11527556435,6944903130,gd,7976551979,V,x,A]]
@[reducible] def c17:List FQ.C:=[p [l,d,w,c,e,bs,b,b2,h,r,b8,bp,bo,bn,bh,eI,hd,cK,i0,dW] [3,V,bm,cp,bW,cC,co,bV,z,I,b6,b0,dK,fk,B,D,x,dB,dB,A],p [l,d,w,c,e,bs,b,b2,h,r,b8,bp,bo,bn,eJ,bQ,he,cK,i2,fU] [3,V,bm,cp,bW,cC,co,bV,z,I,b6,b0,dK,fk,B,D,x,dB,dB,A],p [l,d,w,c,e,bs,b,b2,h,r,b8,bp,bo,bn,eJ,hf,cz,cK,i3,fW] [3,V,bm,cp,bW,cC,co,bV,z,I,b6,b0,dK,fk,B,D,x,dB,dB,A],p [l,d,w,c,e,bs,b,b2,h,r,b8,bT,bp,bo,bn,e1,e2,cz,cK,d9] [3,V,64935365500,39220217132,31530084904,12665181436,74234953048,15765046952,z,I,b6,25064619500,b0,14787189171,17640287644,B,D,x,11823779214,A],p [l,w,c,e,b,b2,h,r,bu,f,bL,bn,i4,cB,cI,eN,dv,dV,fV,eO] [3,bm,cm,ca,bx,bi,z,I,br,b6,V,cu,B,D,14489871030,A,x,49691983426,33657382666,2252923704],p [l,e,b,h,r,bT,f,ch,eH,hj,bz,bn,cB,cI,eN,dv,cL,cM,eO,dl] [1,27809389160,bd,be,N,dh,bq,bi,937383444,27560659420,2190607840,eb,ba,4829957010,bf,bc,bb,3343669698,x,gk],p [l,w,c,e,b,b2,h,r,bu,f,bn,cB,eN,dv,cL,cM,eO,ci,cj,i6] [3,bm,cm,ca,bx,bi,z,I,br,b6,cu,D,A,x,B,10031009094,cw,dy,b5,49691983426],p [l,J,eG,b,h,r,bT,f,bz,bn,cB,da,e3,e4,ci,cj,cL,cM,bR,i] [3,13889806260,24000,bj,z,I,bj,bI,15000,ga,D,A,x,bA,dy,b5,B,ep,89999976000,bH],p [l,bN,eG,b,h,r,bT,bz,bn,cB,da,e3,e4,ci,cj,cL,cM,bR,e8,bt] [3,13889806260,24000,bj,z,I,bw,13889821260,ga,D,A,x,bA,dy,b5,B,ep,76110169740,b6,bw],p [l,w,c,e,b,h,r,ch,eH,bn,cB,da,e3,e4,ci,cj,cL,cM,d7,h7] [3,bm,13889830260,ca,bj,z,I,24000,bw,ga,D,A,x,bA,dy,b5,B,ep,119473333596,b6],p [l,w,e,b,b2,h,r,b8,bn,cB,da,e3,e4,ci,cj,cL,cM,cq,bt,h8] [3,bm,7000,bx,bi,z,I,b6,cu,D,A,x,bA,dy,b5,B,ep,es,bw,bZ],p [l,e,b,h,r,bT,f,ch,eH,hj,bL,bz,bn,cB,eN,dv,cL,cM,eO,dm] [1,27809389160,bd,be,N,dh,bq,bi,937383444,27560659420,2217648895,2190607840,eb,ba,bf,bc,bb,3343669698,x,4829957010]]
@[reducible] def c18:List FQ.C:=[p [l,w,c,e,bs,b,b2,h,r,b8,bp,bL,bn,eI,e1,e2,cI,da,hk,cK,i7] [3,bm,cp,bW,cC,co,bV,z,I,b6,b0,V,fk,2704052325,B,3116135223,fF,A,x,13330548435,2252923704],p [l,w,c,e,bs,b,b2,h,r,b8,bp,bL,bn,e1,e2,i8,cI,da,hk,cK,hl] [21,629999895000,474268114424,323340156828,161479044052,495370413336,134629586664,88427254587,36361434291,54542261676,242409547940,147999724005,172030529508,30755084340,40741312836,11270057322,505317689202,14737875411,5256821976,100972147998,27040523250],p [l,w,c,e,bs,b,b2,h,r,b8,bp,bL,bn,e1,e2,cI,hn,dv,hl,i9,cK] [3,bm,67288734904,47583009588,21676876252,71231054776,18768945224,z,I,b6,b0,V,23648084188,B,D,70796682702,A,x,5022564070,811742524,14076702918],p [l,w,c,e,bs,b,b2,h,r,b8,bT,bp,bL,bn,e1,e2,cI,hn,dv,ia,cK] [3,79954856860,57243606764,37537881448,21676876252,71231054776,18768945224,z,I,b6,10045128140,b0,V,23648084188,B,D,70796682702,A,x,bA,14076702918],p [l,w,e,b,h,r,ch,bn,cB,da,e3,e4,ci,cj,cL,cM,bR,ib,d7,ic,hg] [3,64027533435,62333898756,bj,z,300,311669442780,90000024000,D,A,x,bA,dy,b5,B,ep,27666092244,5194490313,233752120482,25972451565,12986209584]]
end _F661_3
private theorem _k67:FQ.allOk 1 _F661_3.c0=true:=by decide +kernel
private theorem _k68:FQ.allOk 2 _F661_3.c1=true:=by decide +kernel
private theorem _k69:FQ.allOk 3 _F661_3.c2=true:=by decide +kernel
private theorem _k70:FQ.allOk 4 _F661_3.c3=true:=by decide +kernel
private theorem _k71:FQ.allOk 5 _F661_3.c4=true:=by decide +kernel
private theorem _k72:FQ.allOk 6 _F661_3.c5=true:=by decide +kernel
private theorem _k73:FQ.allOk 8 _F661_3.c6=true:=by decide +kernel
private theorem _k74:FQ.allOk 16 _F661_3.c7=true:=by decide +kernel
private theorem _k75:FQ.allOk 17 _F661_3.c8=true:=by decide +kernel
private theorem _k76:FQ.allOk 17 _F661_3.c9=true:=by decide +kernel
private theorem _k77:FQ.allOk 17 _F661_3.c10=true:=by decide +kernel
private theorem _k78:FQ.allOk 17 _F661_3.c11=true:=by decide +kernel
private theorem _k79:FQ.allOk 17 _F661_3.c12=true:=by decide +kernel
private theorem _k80:FQ.allOk 17 _F661_3.c13=true:=by decide +kernel
private theorem _k81:FQ.allOk 18 _F661_3.c14=true:=by decide +kernel
private theorem _k82:FQ.allOk 18 _F661_3.c15=true:=by decide +kernel
private theorem _k83:FQ.allOk 18 _F661_3.c16=true:=by decide +kernel
private theorem _k84:FQ.allOk 19 _F661_3.c17=true:=by decide +kernel
private theorem _k85:FQ.allOk 20 _F661_3.c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x262:MixRules62 .aux 1024 ⟨30000003000,3000,-29999997000,4629935420,30000008000,-30000000000,4629927420,0,7047605905,5000,1731496871,2597250556,-26601014847,4210821647,2001197222,1940062516,250324856⟩ 701803591:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u7:=h.q.hr;have u9:=h.q.hX;have k1:=h.limit;have k2:=h.cz;have k3:=h.bi;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q8,t1,w1⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
  ·have fee73:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0,t2⟩
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩
    ·exact FQ.g16 _k74 0 u4 u2 u3 u7 k3 k5 k2 x9 un ezr q3 q8 t1 w1 o0 q0
    ·rcases step53 k (-1) with q5|q5
     ·exact FQ.g16 _k74 1 u4 u2 u3 u7 k5 k2 x9 ut ez q3 q8 t1 w1 o0 q0 q5
     ·exact FQ.g16 _k74 2 u4 u2 u7 k3 k2 x9 x6 un ezr kwz q3 q8 t1 w1 o0 q5
    ·exact FQ.g17 _k75 0 u4 u6 u2 k3 k2 x9 ut ez erz q3 q8 t1 w1 o0 q0 q7 y5
    ·exact FQ.g17 _k75 0 u4 u6 u2 k3 k2 x9 ut ez erz q3 q8 t1 w1 o0 q0 q7 y5
    ·exact FQ.g17 _k75 0 u4 u6 u2 k3 k2 x9 ut ez erz q3 q8 t1 w1 o0 q0 q7 y5
    ·exact FQ.g17 _k75 1 u4 u2 k3 k2 x9 ut ez erz q3 q8 t1 w1 o0 q0 q7 y5 y1
    ·exact FQ.g17 _k75 2 u4 u2 k3 k5 k2 x9 ut ez q3 q8 t1 w1 o0 q0 q7 y5 y1
   ·exact FQ.g16 _k74 3 u4 u2 u3 u7 k3 k5 x9 x6 un ezr q3 q8 t1 w1 o0 t2
  ·have fee73:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y4⟩|q4
   ·exact False.elim (FQ.f8 _k73 0 u0 u2 u3 h.b0 k5 az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k67 0 q4 q0)
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·exact FQ.g17 _k75 3 u4 u5 u9 u0 u2 u3 u7 k3 k2 x8 av ezr erz q3 q8 q7 q2
     ·exact FQ.g17 _k75 4 u4 u5 u9 u0 u2 u3 u7 k3 x8 av ezr erz q3 q8 q7 q2 y6
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩
    ·rcases h.cash67 with q5|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k67 0 q0 q5)
     ·rcases fee73 with ⟨q6,y3⟩|⟨q6,y3,o2⟩
      ·exact FQ.g17 _k75 5 u4 u5 u9 u0 u2 u3 k3 k2 av ezr erz az q3 q8 q4 q2 y3
      ·exact FQ.g17 _k75 6 u4 u5 u9 u0 u2 u3 k3 av ezr erz az q3 q8 q4 q2 y3 o2
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·exact FQ.g17 _k75 7 u4 u5 u9 u2 u3 k3 k2 k1 re ut ez q3 q8 q4 q0 q7 q2
     ·exact FQ.g17 _k75 8 u4 u5 u9 u2 u3 k3 k1 re ut ez q3 q8 q4 q0 q7 q2 y6
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,y3⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k67 1 q0 q6)
      ·exact False.elim (FQ.f3 _k69 0 q7 q6)
      ·exact FQ.g17 _k75 9 u4 u5 u9 u2 u3 u7 k3 k2 x6 un ezr q3 q8 y5 y1 q2 q6
      ·exact FQ.g17 _k75 10 u4 u5 u9 u0 u2 k3 k2 k1 x8 ut ez erz q3 q8 q0 q2 q6
      ·exact FQ.g17 _k75 11 u4 u5 u9 u2 u3 u7 k3 k2 k1 re ut q3 q8 q0 q2 q6 y3
      ·exact FQ.g17 _k75 12 u4 u5 u9 u0 u2 u3 u7 k3 k2 ut erz q3 q8 q0 y5 q2 q6
      ·exact FQ.g17 _k75 13 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q6
      ·exact FQ.g17 _k75 14 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q6
     ·exact FQ.g17 _k75 15 u4 u5 u9 u0 u2 u3 k3 k1 ut erz q3 q8 q4 q0 y1 q2 y6
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,y3⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k67 1 q0 q6)
      ·exact False.elim (FQ.f3 _k69 0 q7 q6)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k67 1 q0 q1)
       ·exact False.elim (FQ.f3 _k69 0 q7 q1)
       ·exact FQ.g17 _k76 0 u4 u5 u9 u0 u7 k3 k2 ut ez ezr q3 q8 q0 y1 q2 q6 q1
       ·exact FQ.g17 _k76 1 u4 u5 u9 u0 u2 k3 k2 k1 ut ez erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g17 _k76 2 u4 u5 u9 u0 u2 u7 k3 k2 k1 ut ez q3 q8 q0 q2 q1 o1
       ·exact FQ.g17 _k76 3 u4 u5 u9 u0 u2 u7 k3 k2 ut ez hz.hw q3 q8 q0 y1 q2 q1
       ·exact FQ.g17 _k76 4 u4 u5 u9 u0 u2 u7 k3 k2 k1 ut ez hz.hw q3 q8 q0 q2 q1
       ·exact FQ.g17 _k76 5 u4 u5 u9 u0 u2 u7 k3 k2 k1 ut ez erz q3 q8 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k67 1 q0 q1)
       ·exact False.elim (FQ.f3 _k69 0 q7 q1)
       ·exact FQ.g17 _k76 6 u4 u5 u9 u2 u3 u7 k3 k2 ut ez q3 q8 q0 q2 q6 y3 q1
       ·exact FQ.g17 _k76 7 u4 u5 u9 u0 u2 k3 k2 k1 ut ez erz q3 q8 q0 q2 q6 q1
       ·exact FQ.g17 _k76 8 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 o1
       ·exact FQ.g17 _k76 9 u4 u5 u9 u0 u2 u3 u7 k3 k2 ut erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g17 _k75 13 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q1
       ·exact FQ.g17 _k75 14 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q1
      ·exact FQ.g17 _k76 10 u4 u5 u9 u0 u2 u3 u7 k3 k2 ut erz q3 q8 q0 y1 q2 q6
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k67 1 q0 q1)
       ·exact False.elim (FQ.f3 _k69 0 q7 q1)
       ·exact FQ.g17 _k76 11 u4 u5 u9 u2 u3 u7 k3 k2 ut ez q3 q8 q0 y1 q2 q6 q1
       ·exact FQ.g17 _k76 1 u4 u5 u9 u0 u2 k3 k2 k1 ut ez erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g17 _k76 8 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 o1
       ·exact FQ.g17 _k76 9 u4 u5 u9 u0 u2 u3 u7 k3 k2 ut erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g17 _k75 13 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q1
       ·exact FQ.g17 _k75 14 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k67 1 q0 q1)
       ·exact False.elim (FQ.f3 _k69 0 q7 q1)
       ·exact FQ.g17 _k76 12 u4 u5 u9 u2 u3 u7 k3 k2 ut ez q3 q8 q0 y1 q2 q6 q1
       ·exact FQ.g17 _k76 13 u4 u5 u9 u0 u2 k3 k2 k1 ut ez erz q3 q8 q0 q2 q6 q1
       ·exact FQ.g17 _k76 8 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 o1
       ·exact FQ.g17 _k76 9 u4 u5 u9 u0 u2 u3 u7 k3 k2 ut erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g17 _k75 13 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q1
       ·exact FQ.g17 _k75 14 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q1
     ·exact FQ.g17 _k76 14 u4 u5 u9 u2 u3 u7 k3 k1 ut ez q3 q8 q4 q0 y1 q2 y6
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·exact FQ.g17 _k76 15 u4 u5 u9 u0 u2 u3 u7 k3 k2 ut erz q3 q8 q0 y5 y1 q2
     ·exact FQ.g17 _k77 0 u4 u5 u9 u0 u2 u3 u7 k3 ut erz q3 q8 q0 y5 y1 q2 y6
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,y3⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k67 1 q0 q6)
      ·exact False.elim (FQ.f3 _k69 0 q7 q6)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k67 1 q0 q1)
       ·exact False.elim (FQ.f3 _k69 0 q7 q1)
       ·exact FQ.g17 _k77 1 u4 u5 u9 u0 u7 k3 k2 ut ez ezr q3 q8 q0 y1 q2 q6 q1
       ·exact FQ.g17 _k77 2 u4 u5 u9 u0 u2 k3 k2 k1 ut ez erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g17 _k76 2 u4 u5 u9 u0 u2 u7 k3 k2 k1 ut ez q3 q8 q0 q2 q1 o1
       ·exact FQ.g17 _k77 3 u4 u5 u9 u0 u2 u7 k3 k2 ut ez erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g17 _k77 4 u4 u5 u9 u0 u2 u7 k3 k2 k1 ut ez erz q3 q8 q0 q2 q1
       ·exact FQ.g17 _k76 5 u4 u5 u9 u0 u2 u7 k3 k2 k1 ut ez erz q3 q8 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k67 1 q0 q1)
       ·exact False.elim (FQ.f3 _k69 0 q7 q1)
       ·exact FQ.g17 _k77 5 u4 u5 u9 u2 u3 u7 k3 k2 ut ez q3 q8 q0 y1 q2 y3 q1
       ·exact FQ.g17 _k76 7 u4 u5 u9 u0 u2 k3 k2 k1 ut ez erz q3 q8 q0 q2 q6 q1
       ·exact FQ.g17 _k77 6 u4 u5 u9 u2 u3 u7 k3 k2 k1 ut ez hz.hw q3 q8 q0 q2 o1
       ·exact FQ.g17 _k77 7 u4 u5 u9 u0 u2 u3 u7 k3 k2 ut hz.hw q3 q8 q0 y1 q2 q1
       ·exact FQ.g17 _k77 8 u4 u5 u9 u2 u3 u7 k3 k2 k1 ut ez hz.hw q3 q8 q0 q2 q1
       ·exact FQ.g17 _k75 14 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q1
      ·exact FQ.g17 _k77 9 u4 u5 u9 u0 u2 u3 u7 k3 k2 ut hz.hw q3 q8 q0 y1 q2 q6
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k67 1 q0 q1)
       ·exact False.elim (FQ.f3 _k69 0 q7 q1)
       ·exact FQ.g17 _k77 10 u4 u5 u9 u2 u3 u7 k3 k2 ut ez q3 q8 q0 y1 q2 q6 q1
       ·exact FQ.g17 _k77 11 u4 u5 u9 u0 u2 k3 k2 k1 ut ez erz q3 q8 q0 q2 q6 q1
       ·exact FQ.g17 _k77 6 u4 u5 u9 u2 u3 u7 k3 k2 k1 ut ez hz.hw q3 q8 q0 q2 o1
       ·exact FQ.g17 _k77 7 u4 u5 u9 u0 u2 u3 u7 k3 k2 ut hz.hw q3 q8 q0 y1 q2 q1
       ·exact FQ.g17 _k77 8 u4 u5 u9 u2 u3 u7 k3 k2 k1 ut ez hz.hw q3 q8 q0 q2 q1
       ·exact FQ.g17 _k75 14 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k67 1 q0 q1)
       ·exact False.elim (FQ.f3 _k69 0 q7 q1)
       ·exact FQ.g17 _k77 12 u4 u5 u9 u2 u3 u7 k3 k2 ut ez q3 q8 q0 y1 q2 q6 q1
       ·exact FQ.g17 _k76 13 u4 u5 u9 u0 u2 k3 k2 k1 ut ez erz q3 q8 q0 q2 q6 q1
       ·exact FQ.g17 _k77 13 u4 u5 u9 u2 u3 u7 k3 k2 k1 ut ez q3 q8 q0 q2 q1 o1
       ·exact FQ.g17 _k77 14 u4 u5 u9 u0 u2 u3 u7 k3 k2 ut erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g17 _k75 13 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q1
       ·exact FQ.g17 _k75 14 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q1
     ·exact FQ.g17 _k77 15 u4 u5 u9 u2 u3 u7 k3 k1 ut ez q3 q8 q4 q0 y1 q2 y6
    ·rcases fee73 with ⟨q5,q2⟩|⟨q5,q2,y6⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,y3⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k67 1 q0 q6)
      ·exact False.elim (FQ.f3 _k69 0 q7 q6)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k67 1 q0 q1)
       ·exact False.elim (FQ.f3 _k69 0 q7 q1)
       ·exact FQ.g17 _k78 0 u4 u5 u9 u0 u7 k3 k2 ut ez ezr q3 q8 q0 y1 q2 q6 q1
       ·exact FQ.g17 _k78 1 u4 u5 u9 u0 u2 k3 k2 k1 ut ez erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g17 _k76 2 u4 u5 u9 u0 u2 u7 k3 k2 k1 ut ez q3 q8 q0 q2 q1 o1
       ·exact FQ.g17 _k78 2 u4 u5 u9 u0 u2 u7 k3 k2 ut ez erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g17 _k77 4 u4 u5 u9 u0 u2 u7 k3 k2 k1 ut ez erz q3 q8 q0 q2 q1
       ·exact FQ.g17 _k76 5 u4 u5 u9 u0 u2 u7 k3 k2 k1 ut ez erz q3 q8 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k67 1 q0 q1)
       ·exact False.elim (FQ.f3 _k69 0 q7 q1)
       ·exact FQ.g17 _k78 3 u4 u5 u9 u2 u3 u7 k3 k2 ut ez q3 q8 q0 y1 q2 y3 q1
       ·exact FQ.g17 _k76 7 u4 u5 u9 u0 u2 k3 k2 k1 ut ez erz q3 q8 q0 q2 q6 q1
       ·exact FQ.g17 _k77 13 u4 u5 u9 u2 u3 u7 k3 k2 k1 ut ez q3 q8 q0 q2 q1 o1
       ·exact FQ.g17 _k78 4 u4 u5 u9 u0 u2 u3 u7 k3 k2 ut erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g17 _k75 13 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q1
       ·exact FQ.g17 _k75 14 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q1
      ·exact FQ.g17 _k78 5 u4 u5 u9 u0 u2 u3 u7 k3 k2 ut erz q3 q8 q0 y1 q2 q6
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k67 1 q0 q1)
       ·exact False.elim (FQ.f3 _k69 0 q7 q1)
       ·exact FQ.g17 _k78 6 u4 u5 u9 u2 u3 u7 k3 k2 ut ez q3 q8 q0 y1 q2 q6 q1
       ·exact FQ.g17 _k77 11 u4 u5 u9 u0 u2 k3 k2 k1 ut ez erz q3 q8 q0 q2 q6 q1
       ·exact FQ.g17 _k77 13 u4 u5 u9 u2 u3 u7 k3 k2 k1 ut ez q3 q8 q0 q2 q1 o1
       ·exact FQ.g17 _k78 4 u4 u5 u9 u0 u2 u3 u7 k3 k2 ut erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g17 _k77 8 u4 u5 u9 u2 u3 u7 k3 k2 k1 ut ez hz.hw q3 q8 q0 q2 q1
       ·exact FQ.g17 _k75 14 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o1⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k67 1 q0 q1)
       ·exact False.elim (FQ.f3 _k69 0 q7 q1)
       ·exact FQ.g17 _k78 7 u4 u5 u9 u2 u3 u7 k3 k2 ut ez q3 q8 q0 y1 q2 q6 q1
       ·exact FQ.g17 _k76 13 u4 u5 u9 u0 u2 k3 k2 k1 ut ez erz q3 q8 q0 q2 q6 q1
       ·exact FQ.g17 _k77 13 u4 u5 u9 u2 u3 u7 k3 k2 k1 ut ez q3 q8 q0 q2 q1 o1
       ·exact FQ.g17 _k78 4 u4 u5 u9 u0 u2 u3 u7 k3 k2 ut erz q3 q8 q0 y1 q2 q1
       ·exact FQ.g17 _k75 13 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q1
       ·exact FQ.g17 _k75 14 u4 u5 u9 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q8 q0 q2 q1
     ·exact FQ.g17 _k78 8 u4 u5 u9 u2 u3 u7 k3 k1 ut ez q3 q8 q4 q0 y1 q2 y6
  ·have fee73:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y4⟩|q4
   ·exact False.elim (FQ.f8 _k73 1 u0 u2 u3 h.b0 k5 az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k67 0 q4 q0)
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g17 _k78 9 u4 u5 u9 u0 u2 u3 u7 k3 k2 x8 av ezr erz q3 q8 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩
    ·rcases h.cash67 with q5|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k67 0 q0 q5)
     ·rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g17 _k78 10 u4 u5 u9 u0 u2 u3 k3 k2 av ezr erz az q3 q8 q4 q2 y3
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g17 _k78 11 u4 u5 u9 u2 u3 k3 k2 k1 re ut ez q3 q8 q4 q0 q7 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g17 _k78 12 u4 u5 u9 u0 u2 u3 k3 k2 k1 ut erz q3 q8 q4 q0 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g17 _k78 13 u4 u5 u9 u2 u3 u7 k3 k2 k1 ut ez q3 q8 q4 q0 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g17 _k78 14 u4 u5 u9 u0 u2 u3 u7 k3 k2 ut erz q3 q8 q0 y5 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g17 _k78 15 u4 u5 u9 u2 u3 u7 k3 k2 k1 ut ez q3 q8 q4 q0 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g17 _k79 0 u4 u5 u9 u2 u3 u7 k3 k2 k1 ut ez q3 q8 q4 q0 y1 q2
  ·have fee73:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y4⟩|q4
   ·exact False.elim (FQ.f8 _k73 2 u0 u2 u3 h.b0 k5 az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k67 0 q4 q0)
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g17 _k79 1 u4 u5 u9 u0 u2 u3 u7 k3 k2 x8 av ezr erz q3 q8 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩|⟨q0,q7,y5,y1⟩
    ·rcases h.cash67 with q5|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k67 0 q0 q5)
     ·rcases fee73 with ⟨q6,y3⟩
      ·exact FQ.g17 _k79 2 u4 u5 u9 u0 u2 u3 k3 k2 av ezr erz az q3 q8 q4 q2 y3
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g17 _k79 3 u4 u5 u9 u2 u3 k3 k2 k1 re ut ez q3 q8 q4 q0 q7 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g17 _k79 4 u4 u5 u9 u0 u2 u3 k3 k2 k1 ut erz q3 q8 q4 q0 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g17 _k79 5 u4 u5 u9 u2 u3 u7 k3 k2 k1 ut ez q3 q8 q4 q0 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g17 _k79 6 u4 u5 u9 u0 u2 u3 u7 k3 k2 ut erz q3 q8 q0 y5 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g17 _k79 7 u4 u5 u9 u2 u3 u7 k3 k2 k1 ut ez q3 q8 q4 q0 y1 q2
    ·rcases fee73 with ⟨q5,q2⟩
     ·exact FQ.g17 _k79 8 u4 u5 u9 u2 u3 u7 k3 k2 k1 ut ez q3 q8 q4 q0 y1 q2
  ·have fee73:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q4,y4,y9⟩|⟨q4,y4,y9⟩|⟨q4,y4⟩
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with q5|q5
     ·exact False.elim (FQ.f6 _k72 0 u2 ez kwz q3 q5)
     ·rcases h.neg hz with q6|⟨q6,y3⟩
      ·rcases h.vCases with q1|⟨q1,o1,t6,t8,w4,w9⟩
       ·exact FQ.g16 _k74 4 u4 u5 u0 u3 k3 k5 k2 x9 ut q8 q4 y4 y9 q0 q5 q1
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
        exact FQ.g16 _k74 5 u4 u5 u6 k3 k2 x9 x6 q3 q8 y4 y9 q6 q1 t8 w9 ve
      ·rcases h.vCases with q1|⟨q1,o1,t6,t8,w4,w9⟩
       ·exact FQ.g16 _k74 6 u4 u5 u0 u6 k3 k2 x9 ut q8 q4 y4 y9 q0 q5 q6 q1
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
        exact FQ.g16 _k74 7 u4 u5 u3 k3 k2 x9 x6 kz q3 q8 y4 y9 y3 q1 w9 ve
    ·rcases h.uCases with q5|⟨q5,q2,y6,o7,t4⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with q6|q6
      ·exact False.elim (FQ.f6 _k72 0 u2 ez kwz q3 q6)
      ·rcases h.vCases with q1|⟨q1,o1,t6,t8,w4,w9⟩
       ·exact FQ.g16 _k74 8 u4 u5 u0 k3 k5 k2 x9 ez q8 q4 y4 y9 q0 q5 q6 q1
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
        exact False.elim (FQ.f1 _k67 0 q0 w4)
     ·rcases h.neg hz with q6|⟨q6,y3⟩
      ·rcases splitGap53 h.modT (by decide) (2) with q1|q1
       ·exact FQ.g17 _k79 9 u4 u5 h.q.he.2 k3 k2 x9 uv uk ez q3 q8 y4 y9 q7 q5 y6 q1
       ·exact FQ.g16 _k74 9 u4 u5 u2 u3 k3 k2 x9 uk ez q3 q8 y4 y9 q5 q6 q1
      ·rcases splitGap53 h.q.hp (by decide) (127) with q1|q1
       ·exact False.elim (FQ.f6 _k72 0 u2 ez kwz q3 q1)
       ·exact FQ.g17 _k79 10 u4 u5 u0 u6 k3 k2 x9 uv q8 q4 y4 y9 q7 q5 y6 q6 q1
   ·exact FQ.g16 _k74 10 u4 u5 u9 u2 u3 k3 x9 um ut uk ez kwz q3 q8 y4 y9
   ·exact FQ.g16 _k74 11 u4 u5 u9 u2 u3 k3 k2 x9 um ut uk ez kwz q8 q4 y4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u5:=h.q.hL;have u8:=h.q.ha;have u9:=h.q.hX;have k2:=h.cz;have k3:=h.bi;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,t1⟩|⟨q3,q8,t1⟩|⟨q3,q8⟩
  ·have fee73:=LocalBands73.low mix q3
   rcases hf with q4|q4
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g18 _k81 0 u5 u9 u1 u2 u3 k3 k2 x8 um ut av uk cm hg lf q8 q4 q7
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g18 _k81 1 u5 u9 u1 u2 u3 u8 k3 k5 k2 x9 x6 av cm hg q3 q8 q4 q7
  ·have fee73:=LocalBands73.one mix q3 (by decide)
   rcases hf with q4|q4
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q5,q2,y6⟩
     ·exact FQ.g17 _k79 11 u5 u1 u2 u3 k3 k5 k2 x9 um ut cm hg q3 q8 q4 q0 y6
    ·rcases h.bucket hg with q5|⟨q5,q2⟩|⟨q5,q2⟩|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k67 2 q0 q5)
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g17 _k79 12 u5 u9 u1 u2 u3 k3 k5 k2 x9 um ut q3 q8 q4 q0 q2 o2
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g17 _k79 13 u5 u9 u1 u2 u3 k3 k5 k2 x9 um ut q3 q8 q4 q5 q2 o2
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g17 _k79 14 u5 u9 u1 u2 u3 k3 k5 k2 x9 um ut q3 q8 q4 q5 q2 o2
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q5,q2,y6⟩
     ·exact FQ.g18 _k81 2 u5 u1 u2 u3 u8 k3 k5 k2 x9 x6 av cm hg q3 q8 q4 q0 y6
    ·rcases h.bucket hg with q5|⟨q5,q2⟩|⟨q5,q2⟩|⟨q5,q2⟩
     ·exact False.elim (FQ.f1 _k67 2 q0 q5)
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g18 _k81 3 u5 u9 u1 u2 u3 u8 k3 k5 k2 x9 x6 av q3 q8 q4 q0 q2 o2
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g18 _k81 4 u5 u9 u1 u2 u3 u8 k3 k5 k2 x9 x6 av q3 q8 q4 q5 q2 o2
     ·rcases fee73 with ⟨q6,y3,o2⟩
      ·exact FQ.g18 _k81 5 u5 u9 u1 u2 u3 u8 k3 k5 k2 x9 x6 av q3 q8 q4 q5 q2 o2
  ·have fee73:=LocalBands73.middle mix q3 (by decide) hp
   rcases id hp with q4|⟨q4,y4⟩|q4
   ·exact False.elim (FQ.f3 _k69 1 q3 q4)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·rcases hf with q5|q5
     ·exact FQ.g17 _k79 15 u9 u1 u2 u3 k3 k5 k2 x9 um ut cm hg q3 t1 y4 y5 q5
     ·rcases h.vCases with q6|⟨q6,y3,o2,o9,w3,t7⟩
      ·rcases h.uCases with q1|⟨q1,o1,t6,t8,w4⟩
       ·rcases h.bucket hg with q9|⟨q9,o8⟩|⟨q9,o8⟩|⟨q9,o8⟩
        ·exact FQ.g17 _k80 0 h.q.hc u9 k3 k2 x9 x6 ie ef gr her q3 t1 y4 y5 q6 q1 q9
        ·exact FQ.g18 _k81 6 u9 u1 u2 u3 u8 k3 k5 k2 x9 x6 t1 q4 y4 y5 q5 q1 q9 o8
        ·exact FQ.g18 _k81 7 u9 u1 u2 u3 u8 k3 k5 k2 x9 x6 t1 q4 y4 y5 q5 q1 q9 o8
        ·exact FQ.g18 _k81 8 u9 u1 u2 u3 u8 k3 k5 k2 x9 x6 t1 q4 y4 y5 q5 q1 q9 o8
       ·rcases h.cash67 with q9|⟨q9,o8⟩
        ·exact False.elim (FQ.f1 _k67 0 o1 q9)
        ·rcases step53 r (1025) with y8|y8
         ·exact False.elim (FQ.f4 _k70 0 hg hw q5 t6 y8)
         ·exact FQ.g18 _k81 9 u9 u1 u2 u3 k3 k5 k2 x9 um cm q3 t1 y4 y5 q5 t6 o8 y8
      ·rcases step53 r (1025) with q1|q1
       ·exact False.elim (FQ.f5 _k71 0 hg q4 q5 y3 o9 q1)
       ·rcases h.bucket hg with q9|⟨q9,o8⟩|⟨q9,o8⟩|⟨q9,o8⟩
        ·exact FQ.g17 _k80 1 h.q.hc u9 u1 u3 k3 k5 k2 x9 x6 q3 t1 y4 y5 q6 t7 q1 q9
        ·exact FQ.g18 _k81 10 u9 u1 u3 k3 k5 k2 x9 x6 t1 q4 y4 y5 q5 q6 y3 t7 q9 o8
        ·exact FQ.g18 _k81 11 u9 u1 u3 k3 k5 k2 x9 x6 t1 q4 y4 y5 q5 q6 y3 t7 q9 o8
        ·exact FQ.g18 _k81 12 u9 u1 u3 k3 k5 k2 x9 x6 t1 q4 y4 y5 q5 q6 y3 t7 q9 o8
    ·exact False.elim (FQ.f3 _k69 2 q4 q0)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k69 3 q4 q0)
    ·exact FQ.g18 _k81 13 u5 u9 u1 u2 u3 k3 k2 x8 um ut av cm gr her hw t1 q4 q7
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y4⟩
   ·exact FQ.g18 _k81 14 u5 u9 u1 u2 u3 k3 k2 x8 um ut av cm gr her hw q3 t1 y4
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y4⟩
   ·exact FQ.g18 _k81 15 u5 u9 u1 u2 u3 k3 k2 x8 um ut av cm gr her hw q3 q8 y4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x9:=h.pay.pos;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u8:=h.q.ha;have k2:=h.cz;have k3:=h.bi;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q5,q2⟩:=mixCell
     exact FQ.g19 _k84 0 u4 u1 u2 u3 u8 k3 k5 k2 x9 x6 av hg hk hL hX wax1 q4 q5 q2
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q5:=q4
      obtain ⟨q6,y3⟩:=mixCell
      exact FQ.g18 _k82 0 u4 u1 u2 u3 k3 k5 k2 x9 um ut hg hk hL hX wax1 q4 q6 y3
     ·have q5:=q4
      obtain ⟨q6,y3⟩:=mixCell
      exact False.elim (FQ.f2 _k68 0 hg q7 q6)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q5,q2,y6,o7⟩:=mixCell
     exact FQ.g19 _k84 1 u4 u1 u2 u3 u8 k3 k5 k2 x9 x6 av hg hk wax1 wax2 wax3 q4 q5 o7
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q5:=q4
      obtain ⟨q6,y3,o2,o9⟩:=mixCell
      exact FQ.g18 _k82 1 u4 u1 u2 u3 k3 k5 k2 x9 um ut hg hk wax1 wax2 wax3 q4 q6 o9
     ·have q5:=q4
      obtain ⟨q6,y3,o2,o9⟩:=mixCell
      exact False.elim (FQ.f2 _k68 1 hg q7 q6)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q5,q2,y6,o7⟩:=mixCell
     exact FQ.g19 _k84 2 u4 u1 u2 u3 u8 k3 k5 k2 x9 x6 av hg hk wax1 wax2 wax3 q4 q5 o7
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q5:=q4
      obtain ⟨q6,y3,o2,o9⟩:=mixCell
      exact FQ.g18 _k82 2 u4 u1 u2 u3 k3 k5 k2 x9 um ut hk y0 wax1 wax2 wax3 q4 q0 o9
     ·have q5:=q4
      obtain ⟨q6,y3,o2,o9⟩:=mixCell
      exact False.elim (FQ.f2 _k68 2 hg q7 q6)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q5,q2,y6⟩:=mixCell
     exact FQ.g19 _k84 3 u4 u1 u2 u3 u8 k3 k5 k2 x9 x6 re av hg hk lmu xmu wax2 q4 y6
    ·have q0:=q4
     obtain ⟨q5,q2,y6⟩:=mixCell
     rcases h.vCases with q6|⟨q6,y3,o2,o9,w3,t7⟩
     ·rcases nearDiv53 nuq with q1|⟨q1,o1⟩
      ·exact FQ.g18 _k82 3 u4 u1 u2 u3 k3 k5 k2 x9 um ut hk y0 wax0 wax1 wax2 q4 y6 q1
      ·have q9:=q1
       have o8:=o1
       rcases h.cash67 with y8|⟨y8,t9⟩
       ·exact FQ.g17 _k80 2 u4 h.q.hr h.q.hK k3 k2 x9 re ut ie hk y0 wax0 wax1 wax2 y6 q6 y8
       ·rcases h.uCases with o3|⟨o3,w6,w0,w8,m0⟩
        ·exact FQ.g17 _k80 3 u4 h.q.hi h.q.hK k3 k2 x9 re ie hk y0 wax0 wax1 wax2 y6 q6 y8 o3
        ·rcases step53 T (7) with t0|t0
         ·rcases splitGap53 h.modT (by decide) (1) with o5|o5
          ·exact FQ.g18 _k82 4 u4 u1 u3 k3 k2 x9 uk hk y0 wax0 wax1 wax2 y6 q6 t9 o3 w0 o5
          ·exact False.elim (FQ.f2 _k68 3 o3 t0 o5)
         ·rcases splitGap53 h.modT (by decide) (1) with o5|o5
          ·exact False.elim (FQ.f2 _k68 4 um t0 o5)
          ·exact FQ.g17 _k80 4 u4 u1 u2 u3 k3 k2 x9 uk ur hk y0 wax0 wax1 wax2 y6 o3 o5
     ·have vr:=hv q6
      exact FQ.g17 _k80 5 u4 u1 u3 k3 k5 k2 x9 x6 hk y0 wax0 wax1 wax2 y6 q6 t7 vr
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·rcases nu with q0|q0
    ·exact FQ.g20 _k85 0 u1 u2 u3 u8 k3 k5 k2 x9 x6 av cm hk hX lmu2 xmu2 y0 y2 y q4 q0
    ·exact FQ.g20 _k85 1 u1 u2 u3 u8 k3 k5 k2 x9 x6 av cm hk lmu2 xmu2 lmu y0 y2 y q4 q0
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
    ·rcases nu with q5|q5
     ·exact FQ.g20 _k85 2 u1 u2 u3 u8 k3 k5 k2 x9 x6 av cm hk lmu xmu y0 y2 y q4 q0 q5
     ·exact FQ.g19 _k84 4 u1 u2 u3 k3 k5 k2 x9 um ut cm hk lmu2 xmu2 y0 y2 y q4 q0 q5
    ·rcases nu with q5|q5
     ·exact FQ.g20 _k85 3 u1 u2 u3 u8 k3 k5 k2 x9 x6 re av cm hk lmu xmu y0 y2 y q7 q5
     ·rcases h.bucket hg with q6|⟨q6,y3⟩|⟨q6,y3⟩|⟨q6,y3⟩
      ·exact False.elim (FQ.f1 _k67 2 y0 q6)
      ·exact FQ.g19 _k84 5 u3 k3 k2 x9 re ut uk ur ue ie hk xmu2 y0 y2 y q0 q7 q5 y3
      ·rcases nearDiv53 nuq with q1|⟨q1,o1⟩
       ·exact FQ.g19 _k84 6 u1 u2 u3 k3 k5 k2 x9 um ut hk xmu2 y2 y q0 q7 q5 q6 y3 q1
       ·rcases h.vCases with q9|⟨q9,o8,m6,m8,m9,x5⟩
        ·rcases h.cash67 with y8|⟨y8,t9⟩
         ·exact FQ.g19 _k84 7 h.q.hr h.q.hK k3 k2 x9 re ut ie hk xmu y2 y q7 q6 y3 q1 o1 q9 y8
         ·rcases h.uCases with o3|⟨o3,w6,w0,w8,m0⟩
          ·exact FQ.g19 _k84 8 h.q.hi h.q.hK k3 k2 x9 re ie hk xmu y2 y q7 q6 y3 q1 o1 q9 y8 o3
          ·rcases step53 T (7) with t0|t0
           ·rcases splitGap53 h.modT (by decide) (1) with o5|o5
            ·exact FQ.g20 _k85 4 u1 u3 k3 k2 x9 uk hk xmu y2 y q7 q6 y3 q1 o1 q9 t9 o3 w0 o5
            ·exact False.elim (FQ.f2 _k68 3 o3 t0 o5)
           ·rcases splitGap53 h.modT (by decide) (1) with o5|o5
            ·exact False.elim (FQ.f2 _k68 4 um t0 o5)
            ·exact FQ.g19 _k84 9 u1 u2 u3 k3 k2 x9 uk ur hk xmu y2 y q7 q6 y3 q1 o1 o3 o5
        ·have vr:=hv q9
         exact FQ.g19 _k84 10 u1 u3 k3 k5 k2 x9 x6 hk xmu y2 y q7 q6 y3 q1 o1 q9 x5 vr
      ·exact FQ.g19 _k84 11 u3 k3 k2 x9 re ut uk ur ue cm ie hk xmu2 y2 y q0 q7 q5 y3
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u8:=h.q.ha;have u9:=h.q.hX;have k2:=h.cz;have k3:=h.bi;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,o4⟩|⟨y0,o4⟩|⟨y0,o4⟩
  ·have both73:=mainBands73 (by decide) (one y0) (mainY y0) (mainY y0)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k73 3 u2 u3 u8 h.b0 k5 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k73 4 u2 u3 u8 h.b0 k5 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q4,y4,y9⟩
    ·rcases step53 r (1023) with q0|q0
     ·exact False.elim (FQ.f8 _k73 5 u2 u3 u8 h.b0 k5 hg high.eq wax0 q0)
     ·rcases h.uCases with q5|⟨q5,q2,y6,o7,t4⟩
      ·exact FQ.g17 _k80 6 u4 u9 u1 u2 u3 k5 k2 x9 x6 hw y0 wax0 wax1 wax2 y9 q0 q5
      ·exact False.elim (FQ.f8 _k73 6 u2 u3 h.b0 k5 hg hw high.eq wax0 y6)
   ·rcases fee73 with ⟨q4,y4⟩
    ·exact FQ.g18 _k82 5 u4 u5 u9 u1 u2 u3 u8 k3 k2 x9 x6 av hg la high.eq wax0 wax1 y4
   ·rcases fee73 with ⟨q4,y4,y9,o0⟩
    ·exact FQ.g18 _k82 6 u4 u1 u2 u3 u8 k3 k2 x9 x6 av hg la high.eq wax0 wax1 wax2 wax3 o0
   ·rcases fee73 with ⟨q4,y4,y9⟩
    ·rcases step53 r (716) with q0|q0
     ·exact False.elim (FQ.f8 _k73 7 u2 u3 u8 h.b0 k5 hg high.eq wax0 q0)
     ·rcases h.uCases with q5|⟨q5,q2,y6,o7,t4⟩
      ·rcases h.vCases with q6|⟨q6,y3,o2,o9,w3,t7⟩
       ·exact FQ.g18 _k82 7 u4 u5 u1 k3 k2 x9 x6 ie la high.eq y0 wax0 wax1 wax2 y9 q0 q5 q6
       ·exact FQ.g18 _k82 8 u4 u5 u1 u3 k3 k5 k2 x9 x6 hg high.eq wax0 wax1 wax2 y9 q5 q6 y3
      ·exact FQ.g18 _k82 9 u4 u5 u1 u2 u3 k3 k5 k2 x9 um hg high.eq wax0 wax1 wax2 y9 q2 y6
   ·rcases h.mains60 high with ⟨q4,y4⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0,t2⟩|⟨q4,y4,y9,o0,t2⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exact False.elim (FQ.f1 _k67 0 q4 q0)
     ·rcases fee73 with ⟨q5,q2,y6,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with q6|q6
       ·exact False.elim (FQ.f6 _k72 1 u1 u2 u3 u8 hg lm q6)
       ·rcases h.uCases with q1|⟨q1,o1,t6,t8,w4⟩
        ·exact FQ.g18 _k82 10 u4 u9 u2 u3 k3 k2 x8 ie lm high.eq y0 wax0 wax1 wax2 q7 y6 q6 q1
        ·rcases splitGap53 h.q.hp (by decide) (341) with q9|q9
         ·exact False.elim (FQ.f6 _k72 2 u1 u2 u3 hg lm t6 q9)
         ·exact FQ.g18 _k82 11 u4 u9 u2 u3 k3 k2 x8 um ie high.eq high.w5 y0 wax0 wax1 wax2 q7 y6 q9
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (340) with q5|q5
      ·exact False.elim (FQ.f6 _k72 1 u1 u2 u3 u8 hg lm q5)
      ·rcases step53 p (3358) with q6|q6
       ·exact FQ.g18 _k82 12 u4 u9 u2 u3 k3 k2 ut high.eq y0 wax0 wax1 wax2 q4 y4 y9 o0 y5 q6
       ·rcases h.vCases with q1|⟨q1,o1,t6,t8,w4,w9⟩
        ·rcases step53 a (0) with q9|q9
         ·exact FQ.g18 _k82 13 u4 u9 u2 k3 k2 ut ie high.eq y0 wax0 wax1 wax2 q4 y4 o0 y5 q5 q9
         ·exact FQ.g18 _k82 14 u4 u9 u1 k3 k2 ut high.eq y0 wax0 wax1 wax2 q4 y4 y9 y5 q6 q1 q9
        ·exact FQ.g18 _k82 15 u4 u9 u1 u3 k3 k2 x6 high.eq high.w2 y0 wax0 wax1 wax2 o0 y5 q1 o1 w9
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases h.vCases with q5|⟨q5,q2,y6,o7,t4,o6⟩
      ·exact FQ.g18 _k83 0 u4 u9 u1 k3 k2 ut lm high.eq high.w5 y0 wax0 wax1 wax2 q4 y4 o0 y5 q5
      ·exact False.elim (FQ.f6 _k72 3 u1 h.q.hi high.w2 y9 q5 q2)
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g18 _k83 1 u4 u9 u2 u3 k3 k2 ut ie lm high.eq y0 wax0 wax1 wax2 q4 y4 o0 y5
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g18 _k83 2 u4 u9 u1 u2 k3 k2 ut ie lm high.eq y0 wax0 wax1 wax2 q4 y4 o0 y5
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,y4⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0,t2⟩|⟨q4,y4,y9,o0,t2⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k67 0 q4 q0)
      ·rcases fee73 with ⟨q5,q2⟩
       ·exact FQ.g18 _k83 3 u4 u5 u9 u1 u2 u3 k3 k2 x8 av lm high.eq high.w2 y0 wax0 y7 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k83 4 u4 u5 u9 u1 u2 u3 k3 k2 ut high.eq high.w2 y0 wax0 y7 q4 y9 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k83 5 u4 u5 u9 u1 k3 k2 ut ie lm high.eq high.w5 y0 wax0 y7 q4 y4 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k83 6 u4 u5 u9 u2 u3 k3 k2 ut ie lm high.eq y0 wax0 y7 q4 y4 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k83 7 u4 u5 u9 u1 u2 k3 k2 ut ie lm high.eq y0 wax0 y7 q4 y4 o0 q7
    ·rcases h.mains60 high with ⟨q4,y4⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0⟩|⟨q4,y4,y9,o0,t2⟩|⟨q4,y4,y9,o0,t2⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k67 0 q4 q0)
      ·rcases fee73 with ⟨q5,q2⟩
       ·exact FQ.g18 _k83 8 u4 u5 u9 u1 u2 u3 k3 k2 x8 av lm high.eq high.w2 y0 wax1 ge8 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k83 9 u4 u5 u9 u1 u2 u3 k3 k2 ut high.eq high.w2 y0 wax1 ge8 q4 y9 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k83 10 u4 u5 u9 u1 k3 k2 ut ie lm high.eq high.w5 y0 wax1 ge8 q4 y4 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k83 11 u4 u5 u9 u2 u3 k3 k2 ut ie lm high.eq y0 wax1 ge8 q4 y4 o0 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k83 12 u4 u5 u9 u1 u2 k3 k2 ut ie lm high.eq y0 wax1 ge8 q4 y4 o0 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k83 13 u5 u9 u1 u2 u3 u8 k3 k2 x9 x6 av lm la high.eq y0 o4 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k83 14 u5 u9 u1 u2 u3 u8 k3 k2 x9 x6 av lm la high.eq y0 o4 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k83 15 u5 u9 u1 u2 u3 u8 k3 k2 x9 x6 av lm la high.eq y0 o4 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x262

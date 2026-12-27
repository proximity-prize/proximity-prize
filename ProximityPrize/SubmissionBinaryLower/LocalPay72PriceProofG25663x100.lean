import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofG25663x100
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F660_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def o7:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def o8:=m 4 (a (s v3 v4) v7)
def o9:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def oa:=a (a (a (a (a (a (a (m 28115209978 (s v0 v1)) (m 26841331826 v1)) (m (-29999997000) v2)) (m 5148042627 v3)) (m 19327786522 (s v4 v5))) (m (-24475813149) v6)) (m (-4328251586) (s v7 v5))) (m 710338232 v8)
def ob:=s (m 8 v3) (m 4 v7)
def oc:=m 2 (k 256)
def od:=a (a o7 (k 21)) (m 15 v15)
def oe:=m 6 (k 256)
def og:=s v10 (m 2 v5)
def oh:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def oi:=a (a o7 (k 31)) (m 15 v15)
def oj:=m 4 (a (s v4 v7) v5)
def ol:=m 3 (k 256)
def om:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def oo:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def op:=m 5 (a (a ob v16) v6)
def oq:=m 2 (k 85)
def os:=m (-2) (k 256)
def ot:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def ou:=m 4 (a (s v0 v1) v2)
def ov:=m 4 v11
def ow:=s (s (s (a op (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def ox:=s (a (m 3 v6) v2) (m 2 v0)
def oy:=s (s ob (k 34)) (m 31 v0)
def oz:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def oA:=a v4 v0
def oB:=m (-6) (k 256)
def oC:=m (-3) (k 256)
def oD:=m 2 v11
def oE:=s v4 v6
def oF:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def oG:=s v1 (m 2 v0)
def oH:=m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)
def oI:=a z0 z1
def oJ:=m 2 (a (k 85) z1)
def h0:=L (k 2) v0
def fJ:=L v0 z0
def je:=L oc v0
def jw:=E v0 (k 256)
def d:=L z0 v0
def ls:=L v1 (k 513)
def lD:=L (m 4 (a (k 128) z1)) oG
def eu:=L (k 256) v0
def g1:=L (m 4 v0) v1
def o1:=L v1 (k 256)
def hP:=L v1 oc
def hY:=L v1 ol
def i8:=L (k 2) v1
def ij:=L oG (m 4 z0)
def iw:=L (m 4 (a (k 87) z1)) oG
def d8:=L v1 z0
def iO:=L (m 4 (a (k 215) z1)) oG
def iZ:=L (a (s v0 (m 2 v1)) z1) v2
def j2:=L v2 (s v0 (m 2 v1))
def jd:=L oc ou
def jf:=L ou (k 256)
def hc:=E ou oc
def he:=L ol ou
def bK:=L v0 z1
def hj:=L v1 v2
def jq:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def hl:=L v3 z0
def dH:=L oI v1
def jr:=E v1 (s (a (m 2 v0) v2) v3)
def ju:=E (m 4 (a (s v4 v3) v1)) oe
def jx:=L (k 3) v2
def jA:=L (a (k 213) z1) v4
def jE:=L v3 (k 172)
def N:=L z0 v1
def d1:=L (a v2 v1) z1
def hx:=L (n v2) v3
def jU:=L (s v4 v0) (m 2 (k 255))
def jY:=L (a (n (k 2566)) z1) v5
def l1:=L (m 4 (a (s v3 v4) v5)) (m 256 (n (k 49)))
def la:=L (k 256) v1
def lh:=E v2 (s (a (m 2 v1) v3) v4)
def lm:=E (m 4 (a (s v5 v4) v2)) ol
def ln:=E v3 z1
def lo:=L (k 4) (s (m 2 v5) v2)
def lp:=L (s v4 v0) (m 2 (k 115))
def di:=L (a v1 v0) z1
def h:=L z0 v2
def dM:=L (k 256) v3
def lq:=L (a v1 v0) v4
def lr:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def lu:=L v5 (k 170)
def lv:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def lw:=L (s v4 v0) oq
def lx:=L (k 3) v5
def ly:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def lz:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def lA:=E v4 z1
def hL:=E v5 z1
def lB:=L (n v1) v3
def lC:=L (a (a (s (s (s (m 8 v3) (m 4 v4)) (k 34)) (m 31 v1)) v2) v5) v6
def lE:=L (a v1 v0) v5
def lF:=L v6 (k 10189)
def lG:=L v4 (n (k 2566))
def lH:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def lI:=E v5 (s (a (m 2 v1) v2) v0)
def lJ:=E v1 (k 256)
def lK:=E (m 4 (a (s v6 v0) v5)) oe
def lL:=L (s v0 v4) oq
def lM:=L (a (k 170) z1) v0
def hM:=L v6 (k 213)
def lN:=L (s v1 v2) v1
def lO:=L oA v5
def lP:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def lQ:=L oJ (s v6 v5)
def lR:=L (m 2 (a z1 z1)) (s v1 v2)
def lS:=L v6 (k 172)
def lT:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def lU:=E v6 (s (a (m 2 v3) v2) v4)
def lV:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def lW:=L v4 (k 170)
def lX:=L (a v1 v2) z1
def lY:=E v4 (s (a (m 2 v3) v5) v6)
def lZ:=L v4 (s (a (m 2 v6) v1) (m 4 v2))
def g2:=L (s v6 v0) oq
def hN:=E v2 z1
def cI:=L z0 v3
def g3:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def g4:=L (s (m 2 v5) (m 2 v2)) v6
def g5:=L v5 (a v7 v2)
def o0:=E oj (k 256)
def g6:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def o2:=E oj oc
def o3:=L ol oj
def g7:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def ev:=L (k 256) v6
def hO:=L (a v7 z1) v5
def g8:=E v5 (s (a (m 2 v6) v2) v7)
def o4:=E oj (m 0 (k 256))
def o5:=E oj (m 1 (k 256))
def o6:=E oj (m 5 (k 256))
def hQ:=L v4 (k 165)
def hR:=L (a (a (s (s (s (m 8 v0) (m 4 v1)) (k 34)) (m 31 v2)) v3) v4) v5
def hS:=E v1 (s (a (m 2 v6) v3) v7)
def hT:=L (m 5 v1) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v2)) (k 2))
def h1:=E v6 (k 256)
def hU:=E (m 4 (a (s v0 v7) v1)) oe
def hV:=L (s v7 v4) oq
def hW:=L (a (k 170) z1) v7
def hX:=L v5 (k 286)
def bi:=L v2 z0
def hZ:=L (a v1 v0) v2
def i0:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def i1:=E v6 (s (a (m 2 v4) v5) v3)
def fK:=E v4 (k 256)
def i2:=E (m 4 (a (s v7 v3) v6)) oe
def i3:=L v7 (k 212)
def i4:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def i5:=E v5 (s (a (m 2 v2) v3) v1)
def i6:=E v2 (k 256)
def i7:=E (m 4 (a (s v6 v1) v5)) oe
def i9:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def fL:=L v7 z0
def ia:=L v4 (a v3 v2)
def ib:=L (a (s (m 5 (s (s (s (m 8 v3) (m 4 v5)) (k 34)) (m 31 v2))) (m 40 v6)) (k 66)) (m 3 (a (a v7 (m 8 v8)) (m 4 v4)))
def ic:=L v8 z0
def ie:=L (s v6 v0) (m 2 (k 255))
def ig:=L v5 (n (k 2566))
def ih:=L v7 (k 10193)
def x:=L z0 v4
def ii:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def ik:=L (k 256) v7
def il:=E v6 (s (a (m 2 v7) v3) v8)
def im:=E (m 4 (a (s v5 v8) v6)) ol
def io:=L (s v8 v0) (m 2 (k 114))
def ip:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def iq:=L (a v3 v0) v7
def ir:=E v5 (s (a (m 2 v6) v1) v8)
def it:=E (m 4 (a (s v4 v8) v5)) ol
def iu:=L v8 (k 230)
def iv:=L (m 2 (a (k 114) z1)) (s v8 v7)
def ix:=L (k 256) v4
def iy:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def iz:=E v6 (s (a (m 2 v4) v2) v8)
def iA:=E (m 4 (a (s v5 v8) v6)) (m 5 (k 256))
def iB:=L (s v8 v0) (m 2 (k 89))
def iC:=L v1 (a z1 (s v1 v2))
def iD:=L (a v3 v0) v4
def iE:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def iF:=E v7 (s (a (m 2 v6) v1) v5)
def iG:=E (m 4 (a (s v8 v5) v7)) oe
def iH:=L oJ (s v5 v4)
def h2:=L v8 (k 213)
def iI:=L (s v1 v2) (m 2 z1)
def h3:=E v3 (s (a (m 2 v4) v5) v6)
def h4:=E (m 4 (a (s v7 v6) v3)) oe
def iJ:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def iK:=L (s (s (s (s (a oH (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def iL:=L v8 (k 798)
def iM:=L (s (a (a (s oH (m 4 v8)) (m 10 v2)) (m 48 v1)) (k 28)) v9
def iN:=L (s v8 (m 2 v2)) (m 4 (k 86))
def iP:=L v9 (k 322)
def iQ:=L (a (k 213) z1) v7
def iR:=E v2 (s (a (m 2 v3) v4) v5)
def iS:=E v3 (k 256)
def iT:=E (m 4 (a (s v6 v5) v2)) oe
def iU:=L (s (a (a (s (m 5 (a (a (s (m 8 v6) (m 4 v2)) v4) v0)) (m 4 v7)) (m 10 v1)) (m 48 v8)) (k 28)) v9
def iV:=L (s v5 v0) oq
def iW:=L v9 (k 286)
def iX:=L oI v8
def iY:=L v7 (k 355)
def j0:=L (a (k 212) z1) v6
def h5:=L (a v2 v0) v3
def h6:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def h7:=E v7 (s (a (m 2 v5) v6) v4)
def fM:=E v5 (k 256)
def h8:=E (m 4 (a (s v8 v4) v7)) oe
def h9:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def j1:=L (s v4 v3) oq
def bE:=L (a (k 170) z1) v4
def ha:=L v9 (k 355)
def j3:=L v10 (k 271)
def j4:=E v4 (s (a (m 2 v5) v6) v7)
def j5:=E (m 4 (a (s v8 v7) v4)) oe
def j6:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v4)) v6) v0)) (m 4 v9)) (m 10 v3)) (m 48 v2)) (k 28)) v10
def j7:=L (s v7 v0) oq
def j8:=L v10 (k 286)
def j9:=L (a (k 212) z1) v8
def ja:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def jb:=L v10 (k 304)
def jc:=L v9 (k 340)
def i:=T (a (a (a (a (a (a oa (m 545394527 v9)) (m 802532916 v10)) (m 100 v11)) (m 1000167895 v12)) (m 472781020 v13)) (m 343692553 v14)) z0
def b:=L z0 v8
def fN:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def c:=L v1 v0
def q:=L z0 v11
def W:=L z0 v9
def b3:=L z0 v10
def bF:=L z0 v5
def dF:=L (a v6 v5) oA
def b4:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def r:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def hb:=E (a (s v3 v4) v7) z0
def e:=L z0 v12
def ba:=L z0 v13
def jg:=L z0 v14
def bd:=L (k 256) v11
def bG:=L (m 0 (k 256)) v14
def j:=L (n (k 256)) v12
def g:=L (m 2 v5) v10
def bs:=L (a v2 v5) z1
def d9:=L v5 (a v3 v0)
def bf:=L (a (a v6 v0) v2) z1
def fO:=L (m 2 v2) (a v3 v0)
def fP:=L z0 (a (a v3 v7) v0)
def hd:=L o8 (n (k 256))
def fQ:=L (m 3 o8) v13
def jh:=L os v14
def ji:=L o8 os
def jj:=L (a oB (m 1 o8)) v14
def da:=L (m 2 v5) oA
def cA:=L (s (m 2 v7) (m 2 v0)) v15
def cB:=L v7 oA
def t:=E o8 (k 256)
def y:=L (m (-4) (k 256)) v13
def bW:=L (s (a (a (s (m 5 (a (a ob v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def w:=L oC v14
def hf:=L og (m 4 (k 128))
def l:=L z0 v6
def cT:=L (a (a oy v15) v6) v9
def jk:=L (a (k 513) z1) v10
def hg:=L z0 v15
def cC:=L v6 v4
def hh:=L (m 4 (a (k 128) z1)) og
def hi:=L oI v7
def jl:=L og (m 4 (k 130))
def bj:=L v5 z0
def jm:=L v9 (k 440)
def jn:=L (a (k 440) z1) v9
def jo:=L z1 v5
def jp:=L (m 4 (a (k 130) z1)) og
def b8:=L (a v0 v2) z1
def dG:=L (a v2 (m 3 v5)) v15
def bL:=L (s (a (s (m 5 (a (a ob v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bB:=L v6 z1
def bc:=L v15 (a (a (m 2 v4) v0) z1)
def e6:=L v3 (s v15 (m 2 v7))
def o:=L v10 z0
def e7:=L (s o9 (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def cU:=L v15 z1
def fR:=L z0 (a od oF)
def e8:=L z0 (a od (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def dq:=L z0 (a od oz)
def cD:=L (a v4 (m 2 v7)) (m 2 v15)
def db:=L z0 (a od ot)
def e9:=L z0 (a (m 6 od) om)
def hk:=L z0 (a (m 12 od) oo)
def fS:=L z0 (a oi oF)
def cV:=L v6 z0
def cW:=L (s o9 (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def fT:=L z0 (a oi oz)
def ea:=L z0 (a oi ot)
def eb:=L z0 (a (m 6 oi) om)
def hm:=L z0 (a (m 12 oi) oo)
def ec:=L v15 (m 2 v4)
def ed:=L (s o9 (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def dc:=L (s o9 (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def dd:=L (s o9 (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cE:=E o8 oc
def cX:=L (m (-8) (k 256)) v13
def bt:=L oB v14
def cF:=L ol o8
def cY:=L (m (-12) (k 256)) v13
def f:=T (a (a (a (a (a (a (a (a oa (m 30000005000 v6)) (m 545394527 v9)) (m 802532916 v10)) (m (-10317850084) v11)) (m 100 v12)) (m 1000167895 v13)) (m 472781020 v14)) (m 343692553 v15)) z0
def z:=L (n (k 256)) v13
def cG:=L (n v0) v3
def bA:=L (s v11 (k 256)) v8
def dr:=L (a (s (m 5 oy) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def cg:=L (a (m (-12) (k 256)) (m 3 o8)) v14
def bX:=L (s oD v0) v4
def ch:=L (a oB (m 1 o8)) v15
def ee:=L oE (m 2 (k 255))
def hn:=L o8 (m 256 (n (k 49)))
def js:=L v7 (n (k 2566))
def ef:=L (m 256 (a (n (k 49)) z1)) o8
def V:=L (a v0 v2) v6
def jt:=L (a (k 10189) z1) v9
def ho:=L (m 2 (a (k 255) z1)) oE
def b0:=E v11 (k 256)
def bb:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def ci:=L v5 z1
def bQ:=L (m (-12) (k 256)) v14
def bk:=L oB v15
def cZ:=L oc v11
def cH:=E v8 v11
def ds:=E v11 ol
def dt:=L oD (m 3 v8)
def eg:=L (m 4 (k 256)) v11
def eh:=L (m 4 (k 256)) v8
def jv:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def ei:=L v11 v4
def jy:=L oc o8
def hp:=L (s (m 3 o8) (m 15 (k 256))) v14
def bY:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def fU:=L (m 2 v2) v4
def jz:=L (m 4 (k 256)) v13
def ej:=L (m 9 (k 256)) v14
def hq:=L oe v15
def ek:=E o8 ol
def du:=L (m (-4) (k 256)) v15
def hr:=L (m 2 (a (k 115) z1)) oE
def dv:=E o8 (m 5 (k 256))
def cu:=L (m 0 (k 256)) v15
def hs:=L (m 2 (a (k 89) z1)) oE
def jB:=L (m 4 oI) og
def bg:=L (a (a oy v16) v6) v9
def b9:=L (a v2 (m 3 v5)) v16
def de:=E v11 oc
def bw:=L z0 v16
def jC:=L (a (s op (m 18 v10)) (m 10 v5)) v9
def jD:=L o8 z0
def dI:=L (a oD v16) (a v7 v4)
def fV:=L (a (k 256) v6) v4
def fW:=L v7 v4
def jF:=L (m 5 (k 256)) o8
def bl:=L (m (-4) (k 256)) v14
def d0:=L (m 7 (k 256)) o8
def ht:=L (m (-5) (k 256)) v14
def dJ:=L (s ov (m 2 oA)) v16
def jG:=L v16 (k 256)
def el:=L oc v13
def hu:=L oc v14
def jH:=L v16 oc
def hv:=L v16 (s ov (k 256))
def df:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def jI:=L (a v4 z1) v7
def A:=E v7 (s (a oD v16) v4)
def jJ:=L (m (-9) (k 256)) v14
def jK:=L (a (k 230) z1) v4
def jL:=L oE (m 2 (k 115))
def hw:=L (k 2) v10
def fX:=L (k 3) v16
def jM:=E v16 z1
def jN:=E o8 (m 4 (k 256))
def cj:=L os v15
def jO:=L (a (k 165) z1) v3
def fY:=L oI v0
def jP:=L v16 z1
def jQ:=L (k 2) v16
def jR:=L oh ox
def bu:=G (m 2 (s (m 3 v4) oD)) (a (m 3 (s v16 v0)) v6)
def bo:=E o8 oe
def bq:=L (s (a (a (s op (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bp:=L oC v15
def bR:=L oE oq
def hy:=L og (m 4 (k 86))
def dw:=L v3 (k 213)
def jS:=L (a (k 322) z1) v9
def d2:=L (a (k 213) z1) v3
def fZ:=L og (m 4 (k 87))
def jT:=L v16 z0
def jV:=L oI v16
def hz:=L (a (k 212) z1) v3
def g0:=L (m 4 (a (k 87) z1)) og
def hA:=L (a (k 286) z1) v9
def hB:=L v9 (k 304)
def jW:=L v10 (k 340)
def dg:=L (m 5 v7) (a (a (s (a ov (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dh:=L oJ oE
def jX:=L (a (k 304) z1) v9
def hC:=L (a (k 172) z1) v4
def hD:=L ox oh
def jZ:=L (a (k 798) z1) v9
def dK:=L (s ow (m 20 oh)) (m 2 v9)
def em:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def en:=L (s ow (m 20 ox)) (m 2 v9)
def eo:=L oh z0
def ep:=L (s (s (a op (m 35 v6)) (k 25)) (m 21 v0)) v9
def bZ:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def d3:=L (m (-8) (k 256)) v14
def l0:=L og (m 4 (k 215))
def l2:=L v3 (k 277)
def l3:=E o8 (m 7 (k 256))
def l4:=L (a (k 277) z1) v3
def er:=L (m 8 (k 256)) o8
def l5:=L o8 (m 9 (k 256))
def l6:=E o8 (m 10 (k 256))
def es:=L (m 11 (k 256)) o8
def l7:=L o8 (m 15 (k 256))
def l8:=E o8 (m 16 (k 256))
def l9:=L (m 17 (k 256)) o8
def d4:=L (m 4 (s (s (a v16 oD) v7) v4)) v17
def lb:=L v17 (k 256)
def lc:=L v17 oc
def ld:=L v17 ol
def dL:=L (s v17 (k 256)) v13
def lf:=L (s v16 (k 256)) v13
def hE:=L (a os (m 2 v16)) v15
def et:=L (a oC (m 3 v17)) v14
def hF:=L (s ov (m 2 oA)) v17
def lg:=L ov v13
def li:=L ov v16
def hG:=L (a os (m 2 v17)) v15
def hH:=L (a oC (m 3 v18)) v14
def lj:=L (m 4 (s (s (a v16 oD) v7) v4)) v18
def hI:=E v3 (s v4 v7)
def hJ:=L (s ov (m 2 oA)) v18
def hK:=L (a os (m 2 v18)) v15
def lk:=L v18 (s ov (k 256))
def ll:=L ov v18
def B:Int:=2841352928
def D:Int:=1374770212
def I:Int:=1891124080
def J:Int:=400
def M:Int:=4000671580
def U:Int:=5095512608
def b1:Int:=1090789054
def b2:Int:=4124310636
def b5:Int:=1200
def b6:Int:=12002014740
def b7:Int:=5673372240
def be:Int:=8524058784
def bh:Int:=15286537824
def bm:Int:=26788938208
def bn:Int:=29999069872
def br:=-16055933167
def bv:Int:=32723671620
def bx:Int:=10907890540
def bz:Int:=3272367162
def bC:Int:=545394527
def bD:Int:=80366814624
def bH:Int:=2181578108
def bI:Int:=6544734324
def bJ:Int:=1379045192
def bM:Int:=20621553180
def bN:Int:=28366861200
def bO:Int:=6000
def bP:Int:=89997209616
def bS:Int:=14206764640
def bT:Int:=48151974960
def bU:Int:=60010073700
def bV:Int:=802532916
def ca:Int:=2062155318
def cb:Int:=2407598748
def cc:Int:=2836686120
def cd:Int:=4262029392
def ce:Int:=6001007370
def cf:Int:=9076661436
def ck:Int:=1420676464
def cl:Int:=2000
def cm:Int:=2000335790
def cn:Int:=20003357900
def co:Int:=299990698720
def cp:Int:=3210131664
def cq:Int:=687385106
def cr:Int:=6873851060
def cs:Int:=945562040
def ct:Int:=9455620400
def cv:Int:=2547756304
def cw:Int:=3508460545
def cx:Int:=37905176852
def cy:Int:=51972810584
def cz:Int:=61152554259
def cJ:Int:=129692800096
def cK:Int:=217899596084
def cL:Int:=331451511060
def cM:Int:=353708089532
def cN:Int:=42620293920
def cO:Int:=464636157648
def cP:Int:=4815197496
def cQ:Int:=5391709772
def cR:Int:=59998139744
def cS:Int:=9630394992
def d5:=-80279665835
def d6:Int:=126492100767
def d7:Int:=25477563040
def dj:Int:=103352520092
def dk:Int:=114547075992
def dl:Int:=160733629248
def dm:Int:=16366577584
def dn:Int:=1831229104
def dp:Int:=21815781080
def dx:Int:=119999988000
def dy:Int:=1374108971
def dz:Int:=163424697063
def dA:Int:=179994419232
def dB:Int:=22618639028
def dC:Int:=33145151106
def dD:Int:=48167799501
def dE:Int:=54474899021
def dN:=-48167799501
def dO:=-8524058784
def dP:Int:=133944691040
def dQ:Int:=149995349360
def dR:Int:=15444127881
def dS:Int:=1605065832
def dT:Int:=16361835810
def dU:Int:=330992791224
def dV:Int:=359999964000
def dW:Int:=38182358664
def dX:Int:=407425480344
def dY:Int:=49214720200
def dZ:Int:=59720957932
def e0:Int:=653698788252
def e1:Int:=66290302212
def e2:Int:=688326571464
def e3:Int:=70628848472
def e4:Int:=7643268912
def e5:Int:=7800858969
def ew:=-653698788252
def ey:=-96335599002
def ez:Int:=1000167895
def eA:Int:=1031077659
def eB:Int:=10903212766
def eC:Int:=11346744480
def eD:Int:=12274933188
def eE:Int:=1273878152
def eF:Int:=12743797418
def eG:Int:=135808493448
def eH:Int:=1418343060
def eI:Int:=142088954380
def eJ:Int:=154441278810
def eK:Int:=158113545252
def eL:Int:=158769932032
def eM:Int:=17048117568
def eN:Int:=179162873796
def eO:Int:=18644674868
def eP:Int:=20226024306
def eQ:Int:=20635700168
def eR:Int:=2131014696
def eS:Int:=21616074172
def eT:Int:=2269165359
def eU:Int:=234256690120
def eV:Int:=24004029480
def eW:Int:=24347708192
def eX:Int:=252984201534
def eY:Int:=254154523864
def eZ:Int:=25555767900
def f0:Int:=267889382080
def f1:Int:=269156379
def f2:Int:=2707101614
def f3:Int:=27229984308
def f4:Int:=28636768998
def f5:Int:=28873708446
def f6:Int:=3000503685
def f7:Int:=30334370380
def f8:Int:=30573075648
def f9:Int:=31504647996
def fa:Int:=3184779911
def fb:Int:=32726453004
def fc:Int:=340914166956
def fd:Int:=343692553
def fe:Int:=3821634456
def ff:Int:=385809406172
def fg:Int:=4137135576
def fh:Int:=42164033589
def fi:Int:=443804106420
def fj:Int:=472781020
def fk:Int:=518113509252
def fl:Int:=52054819880
def fm:Int:=52971636354
def fo:Int:=54459968616
def fp:Int:=59999994000
def fq:Int:=620946665988
def fr:Int:=64084114148
def fs:Int:=710338232
def ft:Int:=716802197396
def fu:Int:=717260917232
def fv:Int:=72057695308
def fw:Int:=730946865384
def fx:Int:=73965932540
def fy:Int:=78008589690
def fz:Int:=78826751476
def fA:Int:=8248621272
def fB:Int:=8372033915
def fC:Int:=9076725436
def fD:Int:=9322337434
def fE:Int:=9337244810
def fF:Int:=95011337314
def fG:Int:=9557121117
def fH:Int:=97213984344
def fI:Int:=97591483456
def g9:=-176615264837
def ga:=-217899596084
def gb:=-24603115805
def gc:=-32680563654
def gd:=-42620293920
def gf:=-53310567281
def gg:=-80891471121
def gh:=-9511198843
def gi:Int:=103107765900
def gj:Int:=103136506320
def gk:Int:=110330930408
def gl:Int:=110521673756
def gm:Int:=113467444800
def gn:Int:=1227493318800
def go:Int:=138374660120
def gp:Int:=141834306000
def gq:Int:=146993565800
def gr:Int:=147644160600
def gs:Int:=151671851900
def gu:Int:=155918431752
def gv:Int:=170481175680
def gw:Int:=190911793320
def gx:Int:=192607899840
def gy:Int:=1987620774540
def gz:Int:=213101469600
def gA:Int:=227974299200
def gB:Int:=229094151984
def gC:Int:=2290941519840
def gD:Int:=229442190488
def gE:Int:=235507059320
def gF:Int:=240040294800
def gG:Int:=240759874800
def gH:Int:=2618116240320
def gI:Int:=2790288739470
def gJ:Int:=2863676899800
def gK:Int:=294678320288
def gL:Int:=300050368500
def gM:Int:=305730756480
def gN:Int:=3272645300400
def gO:Int:=329989768592
def gP:Int:=353144242360
def gQ:Int:=382163445600
def gR:Int:=401957309752
def gS:Int:=420005945304
def gT:Int:=4237730908320
def gU:Int:=428680772504
def gV:Int:=4685638092810
def gW:Int:=645058661035
def gX:Int:=744193661572
def gY:Int:=831803557235
def gZ:Int:=981994655040
@[reducible] def c0:List FQ.C:=[p [h0,fJ] [1,1],p [fJ,h0] [1,1],p [je,jw] [1,1]]
@[reducible] def c1:List FQ.C:=[p [d,ls,lD] [2,1,1],p [eu,g1,o1] [4,1,1],p [eu,g1,hP] [4,1,1],p [eu,g1,hY] [4,1,1],p [fJ,i8,ij] [2,1,1],p [d,iw,d8] [2,1,1],p [d,iO,d8] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [iZ,j2] [1,1],p [jd,jf] [1,1],p [hc,he] [1,1],p [he,hc] [1,1]]
@[reducible] def c3:List FQ.C:=[p [bK,hj,jq,hl,dH] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [eu,jr,ju,jx,jA,jE] [8,-4,1,4,4,8]]
@[reducible] def c5:List FQ.C:=[p [bK,N,d1,hx,jU,jY,l1] [4,4,4,4,4,4,1],p [bK,la,lh,lm,ln,lo,lp] [10,12,-6,1,-6,2,10],p [d,di,h,dM,lq,lr,lu] [3,2,3,4,1,1,6],p [bK,N,d1,dM,lv,lw,lx] [5,3,3,4,1,6,3],p [bK,N,ly,lz,lA,hL] [2,1,1,1,-3,1]]
@[reducible] def c6:List FQ.C:=[p [d,di,h,lB,lC,lE,lF,lG] [39,38,1,8,1,1,1,4],p [lH,lI,lJ,lK,lL,lM,hl,hM] [4,12,8,-3,4,4,12,12],p [d,lN,dM,lO,lP,lQ,lR,lS] [3,3,4,3,1,2,3,8],p [d,di,h,dM,lT,lU,lV,lW] [3,3,5,6,1,-1,1,9],p [bK,lX,dM,lY,lZ,g2,hN,hL] [3,1,2,-1,1,3,-5,-1]]
@[reducible] def c7:List FQ.C:=[p [d,N,d1,cI,g3,g4,g5,o0,g6] [1,51,43,2,2,1,4,-1,1],p [d,N,d1,cI,g3,g4,g5,o2,g6] [1,51,43,2,2,1,4,-1,1],p [d,N,d1,cI,g3,g4,g5,o3,g6] [1,51,43,2,2,1,4,1,1],p [d,di,h,cI,g7,ev,hO,g8,o4] [14,6,1,2,2,2,5,-1,1],p [d,di,h,cI,g7,ev,hO,g8,o5] [14,6,1,2,2,2,5,-1,1],p [d,di,h,cI,g7,ev,g8,o6,hQ] [56,24,4,8,8,8,-4,-1,20],p [hR,hS,hT,h1,hU,hV,hW,hX,bi] [5,5,11,54,-10,27,28,5,210],p [d,di,hZ,i0,i1,fK,i2,i3] [12,8,4,4,12,8,-3,12],p [bK,i4,i5,i6,i7,i9,fL,hM] [14,4,12,8,-3,6,6,12]]
@[reducible] def c8:List FQ.C:=[p [bK,N,d1,hx,ia,ib,ic,ie,ig,ih] [40,195,195,28,12,1,24,40,20,3],p [bK,N,d1,cI,x,ii,ik,il,im,io] [10,14,6,6,2,2,12,-6,1,10],p [d,N,h,ip,ev,iq,ir,it,iu,iv] [14,6,2,2,12,6,-6,1,16,6],p [bK,N,h,cI,ix,iy,iz,iA,iB,fL] [8,8,4,4,12,2,-6,1,10,8],p [d,iC,iD,iE,iF,h1,iG,iH,h2,iI] [3,1,3,1,4,4,-1,2,4,1],p [bK,N,d1,h3,fK,h4,iJ,iK,g2,iL] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c9:List FQ.C:=[p [bK,N,h,h3,fK,h4,iM,g2,iN,iP,iQ] [20,192,8,20,40,15,4,40,16,4,220],p [bK,N,iR,iS,iT,iU,iV,iW,iX,iY,j0] [20,40,20,40,15,4,40,4,192,16,220]]
@[reducible] def c10:List FQ.C:=[p [d,N,h5,h6,h7,fM,h8,h9,j1,bE,ha,j3] [21,30,21,55,180,140,-30,3,49,19,12,3],p [bK,hj,cI,j4,fM,j5,j6,j7,j8,dH,ha,j9] [20,192,40,20,40,15,4,40,4,192,16,220],p [d,N,h5,h6,h7,ja,fM,h8,h9,jb,jc,h2] [292,80,292,92,316,80,584,-139,8,8,32,236]]
@[reducible] def c11:List FQ.C:=[p [i,b,d,fN,c,q,W,b3,bF,dF,b4,r,hb,e,ba,jg] [1,fs,7889222964,3200,eE,100,bC,bV,5523726687,9475814649,5523723487,9476275013,-5148029827,ez,fj,fd],p [i,b,d,fN,c,W,b3,bF,dF,b4,r,hb,e,ba,bd,bG] [1,fs,7889222964,3200,eE,bC,bV,5523726687,9475814649,5523723487,9476275013,-5148029827,ez,fj,100,fd],p [i,b,j,d,c,q,W,g,bs,d9,bf,fO,fP,hd,fQ,jh] [2,ck,cm,53682631652,cv,200,b1,dS,8907022422,17881915786,48951626298,1070672640,bn,6827207141,cs,cq],p [i,b,j,d,c,W,g,bs,d9,bf,fO,fP,hd,fQ,bd,bG] [2,ck,cm,53682631652,cv,b1,dS,8907022422,17881915786,48951626298,1070672640,bn,6827207141,cs,200,cq],p [i,b,j,d,c,q,W,g,bs,d9,bf,fO,fP,fQ,ji,jj] [2,ck,cm,53682631652,cv,200,b1,dS,8907022422,17881915786,48951626298,1070672640,bn,cs,6139822035,cq]]
@[reducible] def c12:List FQ.C:=[p [i,b,j,d,h,x,c,q,da,r,cA,cB,t,y,bW,w,hf] [4,B,M,18673853056,53990736112,13574998564,U,J,24607360100,86995362056,bx,59988720196,-26963823707,I,bH,D,5516180768],p [i,b,j,l,h,c,q,cT,b4,r,cA,t,y,bW,w,jk,hf] [124,88081940768,124020818980,1485179771044,4990322066808,157960890848,12400,43281213156,1529902823832,2825258023572,165019754116,-489628829669,58624846480,eW,42617876572,723793447576,721670198760],p [i,b,j,h,x,hg,c,q,cT,cC,b4,r,t,y,w,hh,fL] [4,B,M,13050700328,19634266972,bH,U,J,bH,29196330324,bm,39736405956,gh,I,D,cp,eW],p [i,b,j,l,h,c,q,r,cA,t,y,bW,w,hi,jl,bj,jm] [4,B,M,212895304930,454287073512,U,J,287143530756,23655026770,-52458096167,I,4731005354,D,12688086204,15713889752,44115865708,2549427246],p [i,b,j,l,h,c,q,cT,r,cA,t,y,bW,w,hi,bj,jn] [164,116495470048,164027534780,1551388357904,5866091535368,208916016928,16400,7856944876,5393045521684,172376192656,-555822133019,77536087280,32903849556,56365578692,2115171344192,2130885233944,48683907996],p [i,b,j,l,h,c,q,cT,b4,r,cA,t,y,bW,w,hh,jo] [124,88081940768,124020818980,1485179771044,4990322066808,157960890848,12400,43281213156,1529902823832,2825258023572,165019754116,-489628829669,58624846480,eW,42617876572,2123248816,1447586895152],p [i,b,j,h,x,c,q,cT,bf,b4,r,cA,cB,t,y,w,jp] [4,B,M,47095652784,28846045320,U,J,bH,eW,bm,44585028088,bH,15135929844,gh,I,D,cp],p [i,b,j,h,x,c,cT,da,b4,r,cA,cB,t,y,bW,bd,bG] [4,B,M,65023097648,23228314908,U,bJ,530812204,25455593088,67055949736,cQ,24766324836,-15931462171,I,bV,J,D],p [i,b,j,l,h,b8,x,c,q,dG,b4,r,t,y,bL,bW,w] [12,be,b6,fF,fi,f9,eP,bh,b5,bv,f5,fc,gf,b7,bJ,cb,b2],p [i,b,j,l,h,b8,x,c,dG,b4,r,t,y,bL,bW,bd,bG] [12,be,b6,fF,fi,f9,eP,bh,bv,f5,fc,gf,b7,bJ,cb,b5,b2],p [i,b,j,bB,d,c,q,bc,b3,bF,bf,b4,t,y,bL,e6,w] [3,eR,f6,fE,fG,fe,300,fm,cb,eD,fb,f4,gb,eH,bC,cz,eA],p [i,b,j,bB,d,c,bc,b3,bF,bf,b4,t,y,bL,e6,bd,bG] [3,eR,f6,fE,fG,fe,fm,cb,eD,fb,f4,gb,eH,bC,cz,300,eA],p [i,b,j,l,d,h,x,c,q,g,r,t,y,o,e7,w,cU] [4,B,M,eB,dn,64889271104,dW,U,J,bn,dj,br,I,bm,b1,D,bx],p [i,b,j,l,h,x,c,q,bc,g,bf,r,t,y,o,w,fR] [4,B,M,69065381632,fx,dm,U,J,bx,bn,cf,dj,br,I,bm,D,b1],p [i,b,j,h,x,c,q,bc,g,b4,r,t,y,o,w,e8,dq] [20,bS,cn,51795869760,118235370920,d7,cl,99922759880,31935619780,118059729580,207838175300,d5,ct,15884961460,cr,eT,fa],p [i,b,j,l,h,b8,x,c,q,g,r,t,y,o,cD,w,db] [4,B,M,27265048576,f7,cf,21820522854,U,J,bn,e3,br,I,bm,dT,D,b1]]
@[reducible] def c13:List FQ.C:=[p [i,b,j,h,b8,x,c,q,bc,cC,g,r,t,y,o,w,e9] [12,be,b6,eZ,f3,109079097400,bh,b5,dp,5467978592,bP,eN,dN,b7,bD,b2,bC],p [i,b,j,l,h,b8,x,c,q,bc,g,r,t,y,o,w,hk] [24,eM,eV,32695604976,go,fo,gB,f8,2400,dp,dA,gR,ey,eC,dl,fA,bC],p [i,b,j,l,h,b8,x,c,bc,g,r,t,y,o,e7,bd,bG] [4,B,M,eB,fx,cf,dm,U,bx,bn,dj,br,I,bm,b1,J,D],p [i,b,j,l,d,x,c,q,g,r,cB,t,y,o,w,fS,cU] [4,B,M,27544084644,dn,dW,U,J,bn,70907884540,32444635552,br,I,bm,D,b1,bx],p [i,b,j,l,b8,x,c,q,bc,g,r,cB,t,y,o,w,fR] [4,B,M,23005753926,cf,dm,U,J,bx,bn,66369553822,36982966270,br,I,bm,D,b1],p [i,b,j,x,c,q,bc,g,b4,r,t,y,o,w,cV,e8,dq] [20,bS,cn,144133305800,d7,cl,99922759880,57833554660,92161794700,207838175300,d5,ct,41782896340,cr,25897934880,eT,fa],p [i,b,j,x,c,q,g,r,cB,t,y,o,cD,cW,w,cV,db] [20,bS,cn,222560882220,d7,cl,dQ,299999970000,7760965180,d5,ct,dP,13734218280,eT,cr,18931470635,fa],p [i,b,j,h,b8,x,c,q,bc,g,r,t,y,o,w,cV,e9] [12,be,b6,eZ,f3,dk,bh,b5,dp,bP,eN,dN,b7,bD,b2,5467978592,bC],p [i,b,j,d,x,c,q,g,b4,r,t,y,o,w,cV,fT,cU] [4,B,M,dn,59719103676,U,J,29720033804,279036068,dZ,br,I,26509902140,D,5179586976,b1,bx],p [i,b,j,b8,x,c,q,bc,g,r,t,y,o,w,cV,e8,dq] [4,B,M,7372943576,39886076524,U,J,12611608400,bn,56313522212,br,I,bm,D,8866058764,85185893,1005603161],p [i,b,j,h,x,c,q,g,r,t,y,o,cD,cW,w,cV,db] [20,bS,cn,15521930360,222560882220,d7,cl,dQ,307760935180,d5,ct,dP,13734218280,eT,cr,11170505455,fa],p [i,b,j,d,x,c,q,g,dG,r,t,y,o,cW,w,cV,ea] [220,156274411040,220036936900,89556158000,2680431181460,280253193440,22000,1637392219900,8371082040,3295814128980,-883076324185,104011824400,1460834978380,29857180951,75612361660,432768008095,30136217019],p [i,b,j,x,c,q,g,b4,r,t,y,o,cW,w,cV,eb,cU] [260,184687940320,260043652700,3481255858580,331208319520,26000,1823518132700,126421408980,3773578201020,-0xf2fd8854af,122923065200,1614859574540,f2,89360063780,177036737470,11365697816,535840961060],p [i,b,j,l,h,b8,x,c,q,bc,g,r,t,y,o,w,hm] [24,eM,eV,32695604976,go,fo,gB,f8,2400,dp,dA,gR,ey,eC,dl,fA,bC],p [i,b,j,l,d,h,x,c,q,g,r,t,y,o,w,ec,fS] [4,B,M,59988720196,dn,64889271104,dm,U,J,bn,dj,br,I,bm,D,bx,b1],p [i,b,j,x,c,q,cC,g,dF,b4,r,t,y,o,w,ec,fT] [4,B,M,32723735620,U,J,3348357872,28804419252,dn,279036068,dZ,br,I,25594287588,D,bx,b1]]
@[reducible] def c14:List FQ.C:=[p [i,b,j,h,x,hg,c,q,g,b4,r,t,y,o,cW,w,ea] [20,bS,cn,68764932400,202806490340,6867109140,d7,cl,123373848340,26621501020,307760935180,d5,ct,107323190020,2612520816,cr,2841424454],p [i,b,j,x,c,q,cC,g,b4,r,t,y,o,cD,w,ec,eb] [12,be,b6,100957792558,bh,b5,4630870388,83745898184,6251311432,173748670568,dN,b7,74115503192,f2,b2,f3,bC],p [i,b,j,l,h,x,c,q,g,r,t,y,o,cD,w,ec,hm] [24,eM,eV,51417440,18626316432,212772058216,f8,2400,dA,369313122216,ey,eC,dl,16322093768,fA,fo,bC],p [i,b,j,bB,d,h,c,bc,b3,bF,b4,r,t,y,cW,bd,bG] [4,B,M,16361771810,12739119644,32175083032,U,bv,cp,cR,cR,16089395772,br,I,b1,J,D],p [i,b,j,h,x,c,q,cC,g,bf,r,t,y,o,cD,ed,w] [4,B,M,f7,fC,U,J,eF,bn,cf,e3,br,I,bm,dT,b1,D],p [i,b,j,h,x,c,cC,g,bf,r,t,y,o,cD,ed,bd,bG] [4,B,M,f7,fC,U,eF,bn,cf,e3,br,I,bm,dT,b1,J,D],p [i,b,j,l,d,h,x,c,q,g,r,t,y,o,w,fS,cU] [4,B,M,59988720196,dn,64889271104,dW,U,J,bn,dj,br,I,bm,D,b1,bx],p [i,b,j,l,h,x,c,q,g,bf,r,t,y,o,dc,w,db] [44,31254882208,44007387380,187054944602,gE,gS,56050638688,4400,gO,67119604176,gX,g9,20802364880,gK,bz,15122472332,8726312432],p [i,b,j,l,h,x,c,q,bc,g,bf,r,t,y,o,w,e9] [12,be,b6,21762005716,eZ,dk,bh,b5,dp,bP,f3,eN,dN,b7,bD,b2,bC],p [i,b,j,l,h,x,c,q,bc,g,bf,r,t,y,o,w,hk] [24,eM,eV,87155573592,go,gB,f8,2400,dp,dA,fo,gR,ey,eC,dl,fA,bC],p [i,b,j,d,h,x,c,q,g,b4,r,t,y,o,w,fT,cU] [4,B,M,dn,10359173952,54539516700,U,J,24540446828,5458623044,dZ,br,I,21330315164,D,b1,bx],p [i,b,j,l,x,c,q,bc,g,bf,r,cB,t,y,o,w,fR] [4,B,M,32082415362,dm,U,J,bx,bn,cf,66369553822,36982966270,br,I,bm,D,b1],p [i,b,j,h,x,c,q,bc,g,bf,r,t,y,o,w,e8,dq] [60,cN,bU,37327879700,590825571920,76432689120,bO,181708550060,449986048080,118059729580,859633985060,-240838997505,bN,401834073120,bM,904509598,15457326212],p [i,b,j,l,h,b8,x,c,q,g,r,t,y,o,dc,w,db] [44,31254882208,44007387380,119935340426,gE,67119604176,gS,56050638688,4400,gO,gX,g9,20802364880,gK,bz,15122472332,8726312432],p [i,b,j,l,h,b8,x,c,q,g,r,t,y,o,dc,w,ea] [44,31254882208,44007387380,119935340426,gE,67119604176,gS,56050638688,4400,gO,gX,g9,20802364880,gK,bz,15122472332,8726312432],p [i,b,j,x,c,q,cC,g,b4,r,t,y,o,dc,w,eb,cU] [500,355169116000,500083947500,6466716376870,636939076000,50000,269654145230,3498436096380,251447637620,7248551612380,-2006991645875,236390510000,3097169638380,f2,171846276500,22273588356,1107511663360]]
@[reducible] def c15:List FQ.C:=[p [i,b,j,h,b8,x,c,q,bc,g,bf,r,t,y,o,w,e9] [12,be,b6,eZ,21762005716,dk,bh,b5,dp,bP,5467978592,eN,dN,b7,bD,b2,bC],p [i,b,j,bB,d,c,bc,b3,bF,bf,b4,t,y,bL,dc,bd,bG] [300,gz,gL,gY,gI,gQ,gV,gG,gn,gN,gJ,-1135339571555,gp,13771083194,cz,30000,gi],p [i,b,j,l,h,x,c,q,bc,g,bf,r,t,y,o,w,dq] [4,B,M,3618038392,8518589300,dW,U,J,bx,bn,cf,dZ,br,I,bm,D,b1],p [i,b,j,l,h,x,c,q,g,bf,r,t,y,o,dd,w,db] [20,bS,cn,108080288915,gs,gw,d7,cl,dQ,45383307180,gP,d5,ct,dP,1636183581,cr,3817761689],p [i,b,j,h,b8,x,c,q,bc,g,bf,r,t,y,o,w,dq] [4,B,M,8518589300,3618038392,dW,U,J,bx,bn,5458623044,dZ,br,I,bm,D,b1],p [i,b,j,l,h,b8,x,c,q,g,r,t,y,o,dd,w,db] [20,bS,cn,62696981735,gs,45383307180,gw,d7,cl,dQ,gP,d5,ct,dP,1636183581,cr,3817761689],p [i,b,j,l,h,b8,x,c,q,g,r,t,y,o,dd,w,ea] [20,bS,cn,62696981735,gs,45383307180,gw,d7,cl,dQ,gP,d5,ct,dP,1636183581,cr,3817761689],p [i,b,j,x,c,q,cC,g,b4,r,t,y,o,dd,w,eb,cU] [380,269928528160,380063800100,4939609781270,484073697760,38000,223345441350,2660977114540,188934523300,5511064906700,-1525313650865,179656787600,2356014606460,f2,130603170140,16819643086,862282836420],p [i,b,j,bB,d,c,bc,b3,bF,bf,b4,t,y,bL,dd,bd,bG] [240,gv,gF,gW,gy,gM,gT,gx,gZ,gH,gC,-949040026750,gm,2863192654,cz,24000,82486212720],p [i,b,j,h,x,c,q,cT,da,b4,r,cA,cB,cE,cX,bW,bt] [4,B,M,65023097648,23228314908,U,J,bJ,530812204,25455593088,67055949736,cQ,24766324836,-15931462171,I,bV,D],p [i,b,j,l,h,b8,x,c,q,dG,b4,r,cE,cX,bL,bW,bt] [12,be,b6,fF,fi,f9,eP,bh,b5,bv,f5,fc,gf,b7,bJ,cb,b2],p [i,b,j,bB,d,c,q,bc,b3,bF,bf,b4,cE,cX,bL,e6,bt] [3,eR,f6,fE,fG,fe,300,fm,cb,eD,fb,f4,gb,eH,bC,cz,eA],p [i,b,j,l,h,b8,x,c,q,bc,g,r,cE,cX,o,e7,bt] [4,B,M,eB,fx,cf,dm,U,J,bx,bn,dj,br,I,bm,b1,D],p [i,b,j,bB,d,h,c,q,bc,b3,bF,b4,r,cE,cX,cW,bt] [4,B,M,16361771810,12739119644,32175083032,U,J,bv,cp,cR,cR,16089395772,br,I,b1,D],p [i,b,j,h,x,c,q,g,bf,b4,r,cE,cX,o,cD,ed,bt] [4,B,M,55821965216,fC,U,J,17255272454,cf,eF,e3,br,I,14045140790,dT,b1,D],p [i,b,j,bB,d,c,q,bc,b3,bF,bf,b4,cE,cX,bL,dc,bt] [300,gz,gL,gY,gI,gQ,30000,gV,gG,gn,gN,gJ,-1135339571555,gp,13771083194,cz,gi]]
@[reducible] def c16:List FQ.C:=[p [i,b,j,bB,d,c,q,bc,b3,bF,bf,b4,cE,cX,bL,dd,bt] [240,gv,gF,gW,gy,gM,24000,gT,gx,gZ,gH,gC,-949040026750,gm,2863192654,cz,82486212720],p [i,b,j,h,x,c,q,cT,da,b4,r,cA,cB,cF,cY,bW,bt] [4,B,M,65023097648,23228314908,U,J,bJ,530812204,25455593088,67055949736,cQ,24766324836,15931462171,I,bV,D],p [i,b,j,l,h,b8,x,c,q,dG,b4,r,cF,cY,bL,bW,bt] [12,be,b6,fF,fi,f9,eP,bh,b5,bv,f5,fc,53310567281,b7,bJ,cb,b2],p [i,b,j,bB,d,c,q,bc,b3,bF,bf,b4,cF,cY,bL,e6,bt] [3,eR,f6,fE,fG,fe,300,fm,cb,eD,fb,f4,24603115805,eH,bC,cz,eA],p [i,b,j,l,h,b8,x,c,q,bc,g,r,cF,cY,o,e7,bt] [4,B,M,eB,fx,cf,dm,U,J,bx,bn,dj,16055933167,I,bm,b1,D],p [i,b,j,bB,d,h,c,q,bc,b3,bF,b4,r,cF,cY,cW,bt] [4,B,M,16361771810,12739119644,32175083032,U,J,bv,cp,cR,cR,16089395772,16055933167,I,b1,D],p [i,b,j,h,x,c,q,cC,g,bf,r,cF,cY,o,cD,ed,bt] [4,B,M,f7,fC,U,J,eF,bn,cf,e3,16055933167,I,bm,dT,b1,D],p [i,b,j,bB,d,c,q,bc,b3,bF,bf,b4,cF,cY,bL,dc,bt] [300,gz,gL,gY,gI,gQ,30000,gV,gG,gn,gN,gJ,1135339571555,gp,13771083194,cz,gi],p [i,b,j,bB,d,c,q,bc,b3,bF,bf,b4,cF,cY,bL,dd,bt] [240,gv,gF,gW,gy,gM,24000,gT,gx,gZ,gH,gC,949040026750,gm,2863192654,cz,82486212720],p [f,z,h,b8,cG,c,e,g,bA,bd,dr,cg,bX,ch,o,ee,hn] [6,ce,8024456414,188024438414,122305108518,e4,600,51543339132,cd,57744963852,b1,cc,57695017482,ca,72907078932,dC,dy],p [f,z,h,b8,c,e,g,bA,bd,dr,cg,bX,ch,o,ee,js,ef] [12,b6,16048912828,376048876828,bh,b5,103086678264,be,604710361776,bH,b7,360000252000,b2,145814157864,e1,244610217036,58404336317],p [f,z,bB,cG,c,e,g,bA,bd,V,cg,bX,ch,o,ee,jt,ef] [2,cm,113682609652,18952588426,cv,200,14999534936,ck,170245114748,fp,cs,94730069226,cq,13394469104,64730999354,b1,1359945433],p [f,b,z,b8,cG,c,e,g,bs,V,dr,cg,ch,o,ho,b0,hn] [6,cd,ce,72634403450,122305108518,e4,600,26708058598,49670561068,57695017482,b1,cc,ca,48071798398,24549866376,61907100504,dy],p [f,z,d,N,bb,e,W,ci,g,bs,bA,bd,V,t,bQ,bX,bk] [12,b6,fv,dB,cx,b5,bI,eO,cS,eI,be,320509049944,e1,cw,b7,cK,b2],p [f,z,d,N,bb,e,W,ci,g,bs,V,t,bQ,bX,cZ,cH,bk] [12,b6,fv,dB,cx,b5,bI,eO,cS,eI,e1,cw,b7,cK,320509049944,dO,b2],p [f,z,d,N,bb,e,W,ci,g,bs,V,t,bQ,bX,ds,dt,bk] [12,b6,fv,dB,cx,b5,bI,eO,cS,eI,e1,cw,b7,cK,-317667697016,B,b2]]
@[reducible] def c17:List FQ.C:=[p [f,z,d,N,bb,e,W,ci,g,bs,V,t,bQ,bX,eg,eh,bk] [12,b6,fv,dB,cx,b5,bI,eO,cS,eI,e1,cw,b7,cK,311984991160,be,b2],p [f,l,d,N,e,W,g,bs,bA,bd,V,jv,ei,jy,hp,ba,bk] [8,6112253770,206145195584,8761563210,800,4363156216,6420263328,107155752832,5682705856,62088773098,57033869464,18952588426,138948867914,12166535521,3782248160,8001343160,2749540424],p [f,b,l,d,c,e,W,b3,g,d9,da,bY,fU,b0,jz,ej,hq] [6,cd,dC,78223497546,e4,600,bz,1227448701,3587748795,30888255762,25966728132,8656503172,72686984656,61907100504,ce,cc,ca],p [f,b,z,l,d,N,bb,e,W,b3,b0,ek,bt,du,bi,bj,hr] [12,be,b6,284189898296,223666989180,dB,cx,b5,bI,cS,123814201008,cw,b7,b2,208379256592,dA,cK],p [f,b,z,l,d,N,bb,e,W,V,b0,dv,bG,cu,hs,bj,jB] [12,be,b6,75810641704,432046245772,dB,cx,b5,bI,208379256592,123814201008,cw,b7,b2,cK,dl,cS]]
@[reducible] def c18:List FQ.C:=[p [f,z,bB,b8,cG,c,e,bg,g,b9,bA,bd,cg,bX,ch,o,ee,ef] [2,cm,8960264438,58909204946,32042057074,cv,200,b1,13363351355,b1,ck,74255677996,cs,46735350850,cq,11758285523,21099437194,f1],p [f,b,z,d,cG,c,e,bg,g,bs,b9,V,cg,ch,o,ho,b0,ef] [2,ck,cm,25601232316,32042057074,cv,200,b1,2796292088,21134118534,b1,37775086412,cs,cq,1191226256,25635913656,eQ,f1],p [f,z,b8,cG,c,e,bg,g,bs,b9,V,dr,cg,bX,ch,o,de,cH] [4,M,62376601531,70543867244,U,J,dy,13163644128,32778401123,dy,23470876375,f1,I,38352321120,D,16413265560,-38274594832,-2841352928],p [f,z,b8,cG,c,e,bg,g,bs,b9,V,dr,cg,bX,ch,o,ds,dt] [12,b6,187129804593,211631601732,bh,b5,4122326913,39490932384,98335203369,4122326913,70412629125,807469137,b7,115056963360,b2,49239796680,-111982431568,B],p [f,z,b8,cG,c,e,bg,g,bs,b9,V,dr,cg,bX,ch,o,eg,eh] [4,M,62376601531,70543867244,U,J,dy,13163644128,32778401123,dy,23470876375,f1,I,38352321120,D,16413265560,35433241904,B],p [f,z,b8,bw,cG,c,e,W,bg,d9,bA,bd,V,cg,bX,ch,bi,jC] [2,cm,22077137178,1359945433,6164566990,cv,200,87524917,914093813,29107366632,ck,29903552576,12408329135,cs,24559288140,cq,25514527687,89170324],p [f,z,l,d,h,bw,N,bb,e,W,b3,b9,bA,bd,jD,cg,dI,ch] [60,bU,cL,cO,cJ,cM,dU,dX,bO,bv,bT,co,cN,fw,20769963987,bN,e0,bM],p [f,z,l,d,h,bw,N,bb,e,W,b3,b9,bA,bd,t,bQ,dI,bk] [60,bU,cL,cO,cJ,cM,dU,dX,bO,bv,bT,co,cN,fw,d6,bN,e0,bM],p [f,z,l,d,h,bw,N,bb,e,W,b3,b9,t,bQ,dI,cZ,cH,bk] [60,bU,cL,cO,cJ,cM,dU,dX,bO,bv,bT,co,d6,bN,e0,fw,gd,bM],p [f,z,l,d,h,bw,N,bb,e,W,b3,b9,t,bQ,dI,ds,dt,bk] [60,bU,cL,cO,cJ,cM,dU,dX,bO,bv,bT,co,d6,bN,e0,-716740100744,bS,bM],p [f,z,l,d,h,bw,N,bb,e,W,b3,b9,t,bQ,dI,eg,eh,bk] [60,bU,cL,cO,cJ,cM,dU,dX,bO,bv,bT,co,d6,bN,e0,e2,cN,bM],p [f,z,d,b8,c,e,bg,g,bs,b9,bA,V,ei,fV,fW,hp,cF,bk] [4,M,gl,33665142384,U,J,bH,cp,47033142092,bH,B,37120125416,38430047408,12841779904,fr,I,15184571083,D],p [f,z,d,b8,c,e,bg,g,bs,b9,bA,V,ei,fV,fW,jF,bl,bk] [4,M,gl,33665142384,U,J,bH,cp,47033142092,bH,B,37120125416,38430047408,12841779904,fr,9511198843,I,D],p [f,z,d,b8,c,e,bg,g,bs,b9,bA,V,ei,fV,fW,d0,bQ,bk] [4,M,gl,33665142384,U,J,bH,cp,47033142092,bH,B,37120125416,38430047408,12841779904,fr,9511198843,I,D],p [f,b,l,d,N,bb,e,W,g,bs,bd,V,bY,ba,ht,dJ,jG,du] [6,cd,fD,26706510220,e5,dR,600,bz,cP,bD,155992495580,23822813672,cw,ce,cc,dE,dE,ca],p [f,b,l,d,N,bb,e,W,g,bs,bd,V,bY,el,hu,dJ,jH,cu] [6,cd,fD,26706510220,e5,dR,600,bz,cP,bD,155992495580,23822813672,cw,ce,cc,dE,dE,ca]]
@[reducible] def c19:List FQ.C:=[p [f,b,l,d,N,bb,e,W,g,bs,V,bY,b0,el,ej,dJ,hv,cu] [6,cd,fD,26706510220,e5,dR,600,bz,cP,bD,23822813672,cw,61907100504,ce,cc,dE,dE,ca],p [f,b,h,N,bb,e,W,g,b9,bd,V,df,jI,A,cE,ba,jJ,bk] [12,be,401796780750,222969206350,30859470458,b5,bI,cS,53577876416,190737825540,169988439070,103698136858,132681278118,-157276013274,51834675777,b6,b7,b2],p [f,b,z,d,N,e,W,b3,df,A,b0,ek,bt,du,jK,bi,bj,jL] [2,ck,cm,18325243104,16404832122,200,b1,dS,9476294213,-9476294213,1683111742,2164125793,cs,cq,41047453574,22094817148,bn,20524677915],p [f,b,z,l,d,N,bb,e,W,ci,bd,A,ek,bt,du,bi,hw,fX] [20,bS,cn,110483837020,154878719216,gk,eG,cl,bx,co,gD,ga,fh,ct,cr,56765966208,16050658320,cK],p [f,b,z,d,c,e,b3,bg,V,A,b0,ek,bt,du,hN,jM,bj,hr] [4,B,M,243454807076,U,J,cp,bH,203718401120,fr,169439628632,gh,I,D,-83718413120,61902536040,cR,179440055608],p [f,b,l,d,h,N,bb,e,W,g,b9,bd,df,A,jN,ba,w,cj] [60,cN,fu,fz,fI,ft,eS,bO,bv,bT,f0,e2,ff,ew,d6,bU,bN,bM],p [f,b,z,b8,bw,c,e,W,g,b9,bd,V,A,dv,bG,cu,jO,fY] [6,cd,ce,120065892686,18209666600,e4,600,bz,cP,bm,28090109112,dC,-44998604808,17742028581,cc,ca,101856370086,314259034748],p [f,b,z,l,d,c,e,W,b3,V,A,b0,dv,bG,cu,hs,bj,jP] [4,B,M,37905272852,227365315304,U,J,bH,cp,dx,cx,117081754040,-5148042627,I,D,eG,cR,cx],p [f,b,z,l,d,N,bb,e,W,b3,bd,V,A,dv,bG,cu,bj,jQ] [20,bS,cn,53717870812,211644685424,gk,eG,cl,bx,16050658320,gD,56765966208,ga,fh,ct,cr,co,cK],p [f,b,z,bB,h,b8,N,bb,e,b3,bg,bd,A,dv,bG,cu,bj,jR] [4,B,M,433336627736,360953155236,17070617476,168076990488,173172503096,J,cp,bH,411980416696,-226625908516,77075052705,I,D,cR,228807486624],p [f,b,z,l,d,N,bb,e,W,ci,bs,bd,A,dv,bG,cu,hw,fX] [20,bS,cn,110483837020,154878719216,gk,eG,cl,bx,243224732512,56765966208,gD,ga,fh,ct,cr,16050658320,cK],p [f,b,c,e,bu,A,b0,bo,ba,bl,bq,bp,bR,bE,bi,bj,hy,dw] [12,be,bh,b5,212081076488,668966901084,613423697224,-121533298893,b6,b7,bI,b2,311095050320,425642126312,dV,gr,16548542304,162567311088],p [f,b,c,e,bu,A,b0,bo,ba,bl,bq,bp,bR,bE,bi,bj,jS,dw] [12,be,bh,b5,145886907272,449698715556,439664003032,-87401930391,b6,b7,cb,b2,224215203224,380133634976,dV,gu,fg,191527260120],p [f,b,d,bw,c,e,b0,ba,bl,bq,bo,bp,bR,bE,bi,bj,hy,d2] [2,ck,106040538244,5453945270,cv,200,eQ,cm,cs,b1,7618071063,cq,16502328972,24685617764,fp,24607360100,2758090384,84399931666],p [f,b,d,c,e,A,b0,ba,bl,bq,bo,bp,bR,fZ,bE,bi,bj,jT] [4,B,212081076488,U,J,168799863332,378871127000,M,I,bH,-26963823707,D,33004657944,5516180768,386970962192,dx,dY,157891972792],p [f,b,e,bu,A,b0,bo,ba,bl,bq,bp,bR,fZ,bE,bi,bj,jV,d8] [12,be,b5,217176589096,506399589996,267907024616,gg,b6,b7,bI,b2,316190562928,16548542304,75029941096,dV,gr,177853848912,bh]]
@[reducible] def c20:List FQ.C:=[p [f,b,c,e,bu,A,b0,bo,ba,bl,bq,bp,bR,fZ,bE,bi,bj,dH] [12,be,177853848912,b5,157891972792,506399589996,505045489832,gg,b6,b7,bI,b2,256905946624,16548542304,371453022616,dV,gr,162567311088],p [f,b,e,bg,V,A,b0,bo,ba,bl,bq,bp,bE,bi,bj,d8,fY,hz] [4,B,J,bJ,27488477176,cQ,fl,fB,M,I,bV,D,dY,92511510824,cy,U,135720496104,fH],p [f,b,c,e,bg,A,b0,bo,ba,bl,bq,bp,bR,bE,bi,bj,dH,hz] [4,B,108232018928,J,bJ,cQ,fl,fB,M,I,bV,D,27488477176,76703197376,dx,cy,gj,fH],p [f,b,d,bw,e,bg,b0,ba,bl,bo,bp,bR,g0,bE,bi,bj,d8,d2] [2,ck,22415959282,b1,200,b1,eQ,cm,cs,3254914847,cq,12139172756,dS,37775086412,fp,bm,cv,32042057074],p [f,b,e,V,bu,A,b0,bo,ba,bl,bp,g0,bE,bi,bj,hA,d8,fY] [12,be,b5,104195479064,cx,113715530556,199624554712,-15444127881,b6,b7,b2,cS,dA,255804484936,dl,bI,bh,327862468244],p [f,b,c,e,bu,A,b0,bo,ba,bl,bp,bR,g0,bE,bi,bj,hA,dH] [12,be,223666989180,b5,cx,113715530556,199624554712,-15444127881,b6,b7,b2,104195479064,cS,284189898296,dV,dl,bI,208380451356],p [f,b,c,e,bg,V,A,b0,bo,ba,bl,bq,bp,bi,bj,hB,jW,d2] [406,288397322192,517194529712,40600,1118630588378,5287727483514,3044905592008,0x9593bb2e128,2722996729985,406068165370,191949094120,385255000726,139539176518,6892271298486,2237261176756,1282455411142,1215191639008,37341336962566],p [f,b,h,c,e,bg,V,A,dg,b0,bo,ba,bl,bq,bp,dh,bj,dw] [4,B,226462764920,U,J,bJ,346462752920,cQ,89919851848,411734227272,-104027780895,M,I,bV,D,139134572048,cy,352385274896],p [f,b,c,e,bg,V,A,b0,bo,ba,bl,bq,bp,dh,bi,bj,hB,d2] [32,22730823424,40764100864,3200,55992287460,568665653084,88093604100,506358410888,100696215763,32005372640,15128992640,6420263328,10998161696,303797909752,391334250916,415782484672,44959925924,1272271059916],p [f,b,h,c,e,V,A,dg,b0,bo,ba,bl,bq,bp,dh,bj,jX,dw] [4,B,294035979328,U,J,414035967328,4012664580,111984574920,497235029176,-132642968629,M,I,bV,D,163957385504,cy,bJ,477878387368],p [f,b,l,d,c,e,bg,A,b0,bo,ba,bl,bq,bp,dh,bi,bj,d2] [4,B,76703197376,gj,U,J,bJ,cQ,fl,fB,M,I,bV,D,dY,dx,cy,fH],p [f,b,c,e,bg,ci,V,A,dg,b0,bo,ba,bl,bq,bp,bi,dw,hC] [12,be,bh,b5,fg,gu,343715398520,16175129316,130624983496,678664393624,-138165127625,b6,b7,cb,b2,16284565480,361482964448,278269144096],p [f,b,l,d,c,e,bg,ci,A,b0,bo,ba,bl,bq,bp,bi,d2,hC] [4,B,27488477176,gj,U,J,bJ,cy,cQ,fl,fB,M,I,bV,D,dx,fH,dY],p [f,b,c,e,g,A,b0,bo,ba,bl,o,hD,bp,bR,bE,bi,jZ,dw] [1,fs,eE,100,7499767468,13420665913,37159181910,-5628270060,ez,fj,6697234552,13420665913,fd,32365523677,60785724526,16579331087,bC,17365037613],p [f,b,d,bw,c,e,g,b0,ba,bl,o,dK,bo,bp,bR,bE,bi,d2] [2,ck,30776093518,5453945270,cv,200,14999534936,eQ,cm,cs,13394469104,bC,2164125793,cq,11048383702,19231672494,fp,40768369506],p [f,b,d,c,e,g,V,A,b0,bo,ba,bl,o,em,hD,dK,bp,dh] [4,B,136761528587,U,J,bn,105069772517,46222314776,133716029888,br,M,I,bm,20384208753,14930215483,b1,D,73496782900]]
@[reducible] def c21:List FQ.C:=[p [f,b,bB,d,bw,e,g,A,b0,bo,ba,bl,o,en,bp,bi,d8,d2] [4,B,21534794756,110279261804,8183288792,J,bn,-19091179332,3089041672,14554991689,M,I,bm,b1,D,141815769080,U,122443699424],p [f,b,l,h,c,e,g,V,bu,A,b0,bo,ba,bl,o,eo,ep,bp] [12,be,eL,eK,bh,b5,bP,fk,eU,fq,gU,gg,b6,b7,bD,dk,bI,b2],p [f,b,z,c,e,bg,b9,bu,A,bZ,b0,d0,d3,bq,bk,bR,l0,bE] [428,304024763296,428071859060,545219849056,42800,113352590888,1830893414392,3661848059554,9868384688498,2752276325402,9505416974732,1978308409545,202350276560,120076266668,147100412684,6739936096010,136820978624,5318206045976],p [f,b,z,b8,c,e,bg,b9,bu,A,b0,d0,d3,bq,bk,bR,bE,bi] [36,25572176352,36006044220,102615733968,45859613472,3600,12411406728,gu,343614763616,923451247044,843886042648,143383159539,17020116720,7222796244,12372931908,591011058200,722106676496,821465726280],p [f,b,z,l,d,c,e,bg,bu,A,b0,d0,d3,bq,bk,dh,bi,bj] [4,B,M,109107858824,5922521976,U,J,bJ,32404661448,102605694116,116864142776,15931462171,I,bV,D,dY,dx,cy],p [f,b,z,h,c,e,bg,ci,V,A,dg,b0,d0,d3,bq,bk,dh,l2] [4,B,M,226462764920,U,J,bJ,cy,346462752920,cQ,89919851848,411734227272,104027780895,I,bV,D,139134572048,352385274896],p [f,b,z,l,d,c,e,bg,ci,A,b0,l3,d3,bq,bk,bi,fX,l4] [1,fs,ez,6872119294,25784126580,eE,100,344761298,12993202646,-4803912582,710024920,3630968485,fj,200633229,fd,29999997000,6151840025,30455336111],p [f,b,z,l,d,h,c,e,g,A,bZ,b0,d0,d3,o,em,dK,bk] [12,be,b6,33843812404,37662995308,gA,bh,b5,bP,65170161428,gq,eY,dD,b7,bD,32446489808,bz,b2],p [f,b,z,d,c,e,g,V,bu,A,bZ,dg,b0,d0,d3,o,en,bk] [12,be,b6,6059464472,bh,b5,bP,33289448780,14369322,gc,98039464615,48939731863,eY,dD,b7,bD,bz,b2],p [f,b,z,l,h,c,e,g,V,bu,A,b0,d0,d3,o,eo,ep,bk] [12,be,b6,eL,eK,bh,b5,bP,fk,eU,fq,gU,80891471121,b7,bD,dk,bI,b2],p [f,b,z,l,d,c,e,bg,b9,V,bu,A,bZ,b0,bQ,er,bq,bk] [12,be,b6,49204510568,99027751032,bh,b5,fg,cy,133232995688,99972074728,264118542916,43698539432,252162987928,b7,47794386513,cb,b2],p [f,b,z,l,d,h,c,e,g,A,bZ,b0,bQ,er,o,em,dK,bk] [12,be,b6,33843812404,37662995308,gA,bh,b5,bP,65170161428,gq,eY,b7,dD,bD,32446489808,bz,b2],p [f,b,z,d,c,e,g,V,bu,A,bZ,dg,b0,bQ,er,o,en,bk] [12,be,b6,6059464472,bh,b5,bP,33289448780,14369322,gc,98039464615,48939731863,eY,b7,dD,bD,bz,b2],p [f,b,z,l,h,c,e,g,V,bu,A,b0,bQ,er,o,eo,ep,bk] [12,be,b6,eL,eK,bh,b5,bP,fk,eU,fq,gU,b7,80891471121,bD,dk,bI,b2],p [f,z,l,d,h,N,bb,e,W,g,b9,df,A,de,cH,w,cj,l5] [60,bU,fu,fz,fI,ft,eS,bO,bv,bT,f0,ff,ew,-730946865384,gd,bN,bM,d6],p [f,l,d,h,N,bb,e,W,g,b9,df,A,de,cH,w,cj,l6,ba] [60,fu,fz,fI,ft,eS,bO,bv,bT,f0,ff,ew,-730946865384,gd,bN,bM,d6,bU]]
@[reducible] def c22:List FQ.C:=[p [f,z,l,d,c,e,bg,b9,V,bu,A,bZ,de,cH,w,cj,es,bq] [12,b6,49204510568,99027751032,bh,b5,fg,cy,133232995688,99972074728,264118542916,43698539432,243638929144,dO,b7,b2,47794386513,cb],p [f,z,l,d,h,c,e,g,A,bZ,de,cH,w,cj,es,o,em,dK] [12,b6,33843812404,37662995308,gA,bh,b5,bP,65170161428,gq,245630465080,dO,b7,b2,dD,bD,32446489808,bz],p [f,z,d,c,e,g,V,bu,A,bZ,dg,de,cH,w,cj,es,o,en] [12,b6,6059464472,bh,b5,bP,33289448780,14369322,gc,98039464615,48939731863,245630465080,dO,b7,b2,dD,bD,bz],p [f,z,l,h,c,e,g,V,bu,A,de,cH,w,cj,es,o,eo,ep] [12,b6,eL,eK,bh,b5,bP,fk,eU,fq,420156713720,dO,b7,b2,80891471121,bD,dk,bI],p [f,z,l,d,h,N,bb,e,W,g,b9,df,A,ds,dt,w,cj,l7] [60,bU,fu,fz,fI,ft,eS,bO,bv,bT,f0,ff,ew,-716740100744,bS,bN,bM,d6],p [f,l,d,bb,e,W,b3,bF,b9,bu,A,bZ,ds,dt,w,cj,l8,ba] [84,648977037736,0xfc3f9b6b44,107005764768,8400,45813140268,67412764944,186849111936,482270015520,184944922252,72564751236,402426668352,232270279528,19889470496,39713605680,28870174452,-54606012783,84014103180],p [f,z,l,bw,c,e,b3,bg,b9,V,bu,A,bZ,ds,dt,w,cj,l9] [84,84014103180,88229391572,14129390124,107005764768,8400,67412764944,45813140268,419986978208,899605100096,477989235916,0xf37675b9c4,300101917424,0xea4bb4b6e8,19889470496,39713605680,28870174452,199735175703],p [f,z,l,d,h,N,bb,e,W,g,b9,df,A,bZ,eg,eh,w,cj] [6,ce,37994864852,75345128890,77221602088,12650572715,10594414135,600,bz,cP,bm,4849713746,-31638651954,fh,1370203404,cd,cc,ca]]
@[reducible] def c23:List FQ.C:=[p [f,b,l,d,h,bw,N,bb,e,W,b3,b9,bd,bY,ba,ht,d4,lb,du] [60,cN,cL,cO,cJ,cM,fy,eJ,bO,bv,bT,co,e2,eX,bU,bN,dz,dz,bM],p [f,b,l,d,h,bw,N,bb,e,W,b3,b9,bd,bY,el,hu,d4,lc,cu] [60,cN,cL,cO,cJ,cM,fy,eJ,bO,bv,bT,co,e2,eX,bU,bN,dz,dz,bM],p [f,b,l,d,h,bw,N,bb,e,W,b3,b9,bd,bY,el,ej,d4,ld,cu] [60,cN,cL,cO,cJ,cM,fy,eJ,bO,bv,bT,co,e2,eX,bU,bN,dz,dz,bM],p [f,b,l,d,fN,c,e,W,b3,b9,d9,da,bY,fU,dL,b0,ej,d4,hq] [18,12786088176,99435453318,219080729103,20416280685,22929806736,1800,9817101486,14445592488,72012088440,10999644546,21477859491,36362685206,161268558368,18003022110,41697124632,8510058360,18003022110,6186465954],p [f,d,N,bb,e,W,ci,g,bs,bA,V,bY,lf,cZ,hE,et,dJ,hv,hF] [6,36028847654,e5,dR,600,bz,fD,cP,71044477190,cd,dC,cw,ce,16896434352,ca,cc,45964840661,35839522655,8510058360],p [f,d,c,e,W,g,d9,da,bA,V,bY,fU,cZ,hE,et,dJ,lg,li,hF] [6,94796073099,e4,600,bz,cP,30888255762,24739279431,cd,dC,8656503172,56114409103,16896434352,ca,cc,389953767,ce,3734356869,8510058360]]
@[reducible] def c24:List FQ.C:=[p [f,l,d,h,bw,N,bb,e,W,b3,b9,bA,bY,ba,dL,cZ,hG,hH,d4,lj] [60,cL,cO,cJ,cM,fy,eJ,bO,bv,bT,co,cN,eX,22929066597,37081007103,fw,bM,bN,78324113463,85100583600],p [f,l,d,bw,N,bb,e,W,b3,b9,dF,bA,V,hI,dL,cZ,hG,hH,d4,hJ] [9,43861994353,87323891075,27967083869,37214615283,48679518651,900,4908550743,7222796244,32784824167,36641341923,6393044088,42497074229,51026653659,9001511055,86096559564,3093232977,4255029180,15187977009,12765087540],p [f,l,d,h,bw,N,bb,e,W,b3,b9,bA,hI,dL,cZ,hK,et,hJ,lk,d4] [6,dC,41579871828,3201792136,28045193048,30657407154,38300676066,600,bz,cP,bn,cd,45713096370,ce,74940697272,ca,cc,6104679921,1980369285,14511065730],p [f,l,d,bw,N,bb,e,W,b3,b9,dF,bA,V,bY,dL,cZ,hK,et,ll,d4] [6,44486516470,42447866306,32114979662,e5,dR,600,bz,cP,25929283258,12209359842,cd,867994478,22856548185,ce,74940697272,ca,cc,b2,14511065730]]
end _F660_0
private theorem _k0:FQ.allOk 1 _F660_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F660_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F660_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F660_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F660_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F660_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _F660_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _F660_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _F660_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 10 _F660_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _F660_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _F660_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _F660_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 16 _F660_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _F660_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F660_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F660_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F660_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 17 _F660_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 17 _F660_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 17 _F660_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 17 _F660_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 17 _F660_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 18 _F660_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 19 _F660_0.c24=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x100:MixRules62 .psi 256 ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ 343692553:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u6:=h.pay.pole.1;have u8:=h.pay.floor;have u9:=h.pay.pos;have k0:=h.q.he.1;have k1:=h.q.he.2;have k2:=h.q.hv.1;have k3:=h.q.hv.2;have k4:=h.q.hc;have k5:=h.q.hL;have k6:=h.q.hi;have k7:=h.q.hr;have p1:=h.limit;have p2:=h.cz;have p3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,y1,w9,x4⟩|⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1⟩
  ·have fee73:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1,w4⟩
   ·exact FQ.g15 _k11 0 k4 k6 h.q.hs p3 p2 u9 u6 un ue ezr erz q2 y1 x4 t1
   ·exact FQ.g15 _k11 1 k4 k6 h.q.hs p3 u9 u6 un ue ezr erz q2 y1 x4 t1 w4
  ·have fee73:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y5⟩|q3
   ·exact False.elim (FQ.f8 _k7 0 k0 k2 k3 h.b0 h.so az hz.hw q2 q3)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k0 0 q3 q0)
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·rcases step53 T (513) with q7|q7
      ·rcases splitGap53 h.modT (by decide) (128) with q5|q5
       ·exact FQ.g16 _k12 0 k4 k5 k6 k2 k7 p3 p2 ur erz az hz.hw q2 y1 q8 q4 q5
       ·exact False.elim (FQ.f2 _k1 0 un q7 q5)
      ·rcases splitGap53 h.modT (by decide) (128) with q5|q5
       ·exact FQ.g16 _k12 1 k4 k5 k0 k2 p3 p2 u8 ezr erz az q2 y1 q8 q4 q7 q5
       ·rcases step53 w (0) with q6|q6
        ·exact FQ.g16 _k12 2 k4 k5 k2 k7 h.q.ha p3 p2 u8 re ezr erz q2 y1 q4 q5 q6
        ·rcases splitGap53 h.modT (by decide) (130) with y4|y4
         ·rcases h.uCases with y9|⟨y9,m9,m3,x0,m7⟩
          ·rcases step53 p (440) with t3|t3
           ·exact FQ.g16 _k12 3 k4 k5 k0 k2 p3 p2 erz az q2 y1 q8 q4 q6 y4 y9 t3
           ·exact FQ.g16 _k12 4 k4 k5 k0 k2 p3 p2 u8 erz az q2 y1 q8 q4 q6 y9 t3
          ·exact FQ.g16 _k12 5 k4 k5 k0 k2 p3 p2 u8 ezr erz az q2 y1 q8 q4 q5 y9
         ·exact FQ.g16 _k12 6 k4 k5 k2 k7 p3 p2 u8 ez ezr erz az hz.hw q2 y1 q4 y4
     ·exact FQ.g16 _k12 7 k4 k5 k2 k7 p3 u8 ur ezr erz az hz.hw q2 y1 q8 q4 y6
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q1)
     ·rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·exact FQ.g16 _k12 8 k4 k5 k0 k2 k3 k7 p3 p2 av ezr erz q2 y1 q3 q4 q9
      ·exact FQ.g16 _k12 9 k4 k5 k0 k2 k3 k7 p3 av ezr erz q2 y1 q3 q4 q9 t2
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·exact FQ.g16 _k12 10 k4 k5 k1 k6 p3 p2 p1 u6 un ez ezr q2 y1 q3 q8 q4
     ·exact FQ.g16 _k12 11 k4 k5 k1 k6 p3 p1 u6 un ez ezr q2 y1 q3 q8 q4 y6
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,q9⟩|q7|q7|q7
      ·exact False.elim (FQ.f1 _k0 1 q0 q7)
      ·exact False.elim (FQ.f3 _k2 0 q8 q7)
      ·exact FQ.g16 _k12 12 k4 k5 k0 k6 k2 k7 p3 p2 ut erz q2 y1 q0 y3 q4 q7
      ·exact FQ.g16 _k12 13 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q7
      ·exact FQ.g16 _k12 14 k4 k5 k2 k7 p3 p2 p1 ut ezr erz q2 y1 q0 q4 q7 q9
      ·exact FQ.g16 _k12 15 k4 k5 k0 k2 k3 k7 p3 p2 ut erz q2 y1 q0 y8 q4 q7
      ·exact FQ.g16 _k13 0 k4 k5 k2 k3 k7 p3 p2 p1 re ut erz q2 y1 q0 q4 q7
      ·exact FQ.g16 _k13 1 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q7
     ·exact FQ.g16 _k13 2 k4 k5 k0 k2 k3 k7 p3 p1 ut erz q2 y1 q0 y3 q4 y6
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·rcases h.zero66 with q7|q7|q7|q7
      ·exact False.elim (FQ.f1 _k0 1 q0 q7)
      ·exact False.elim (FQ.f3 _k2 0 q8 q7)
      ·rcases h.zero67 with q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k0 1 q0 q5)
       ·exact False.elim (FQ.f3 _k2 0 q8 q5)
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k0 1 q0 q6)
        ·exact False.elim (FQ.f3 _k2 0 q8 q6)
        ·exact FQ.g16 _k13 3 k4 k5 k0 k6 k7 p3 p2 ut erz hz.hw q2 y1 q0 q4 q5 q6
        ·exact FQ.g16 _k13 4 k4 k5 k0 k3 k7 p3 p2 p1 ut erz hz.hw q2 y1 q0 q4 q6
        ·exact FQ.g16 _k13 5 k4 k5 k7 p3 p2 p1 ut ezr erz q2 y1 q0 q4 q7 q6 t8
        ·exact FQ.g16 _k13 6 k4 k5 k7 p3 p2 ut erz hz.hw q2 y1 q0 y8 y3 q4 q7 q6
        ·exact FQ.g16 _k13 7 k4 k5 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q7 q6
        ·exact FQ.g16 _k13 1 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q6
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k0 1 q0 q6)
        ·exact False.elim (FQ.f3 _k2 0 q8 q6)
        ·exact FQ.g16 _k13 8 k4 k5 k6 k7 p3 p2 ut ezr erz q2 y1 q0 q4 q7 t4 q6
        ·exact FQ.g16 _k13 4 k4 k5 k0 k3 k7 p3 p2 p1 ut erz hz.hw q2 y1 q0 q4 q6
        ·exact FQ.g16 _k13 9 k4 k5 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q7 q6 t8
        ·exact FQ.g16 _k13 10 k4 k5 k2 k7 p3 p2 ut erz q2 y1 q0 y8 y3 q4 q7 q6
        ·exact FQ.g16 _k13 7 k4 k5 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q7 q6
        ·exact FQ.g16 _k13 1 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q6
       ·exact FQ.g16 _k13 11 k4 k5 k6 k7 p3 p2 ut av erz q2 y1 q0 y3 q4 q7 q5
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k0 1 q0 q6)
        ·exact False.elim (FQ.f3 _k2 0 q8 q6)
        ·exact FQ.g16 _k13 12 k4 k5 k7 p3 p2 ut ezr erz q2 y1 q0 y3 q4 q7 q5 q6
        ·exact FQ.g16 _k13 4 k4 k5 k0 k3 k7 p3 p2 p1 ut erz hz.hw q2 y1 q0 q4 q6
        ·exact FQ.g16 _k13 9 k4 k5 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q7 q6 t8
        ·exact FQ.g16 _k13 10 k4 k5 k2 k7 p3 p2 ut erz q2 y1 q0 y8 y3 q4 q7 q6
        ·exact FQ.g16 _k13 7 k4 k5 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q7 q6
        ·exact FQ.g16 _k13 1 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q6
       ·exact FQ.g16 _k13 13 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q5
      ·rcases h.zero67 with q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k0 1 q0 q5)
       ·exact False.elim (FQ.f3 _k2 0 q8 q5)
       ·exact FQ.g16 _k13 14 k4 k5 k0 k6 k2 k7 p3 p2 ut erz q2 y1 q0 q4 q7 q5
       ·exact FQ.g16 _k13 15 k4 k5 k7 p3 p2 re ut ue ezr erz q2 y1 q0 q4 q7 t4
       ·exact FQ.g16 _k14 0 k4 k5 k2 k7 h.q.ha p3 p2 ut ezr erz q2 y1 q0 y3 q4 q5
       ·exact FQ.g16 _k14 1 k4 k5 k7 p3 p2 re ut ezr erz q2 y1 q0 y8 q4 q7 q5
       ·exact FQ.g16 _k14 2 k4 k5 k0 k2 k7 p3 p2 ut erz q2 y1 q0 y8 q4 q7 q5
     ·exact FQ.g16 _k14 3 k4 k5 k1 k6 k2 p3 p1 u6 un ezr erz q2 y1 y3 q4 y6
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·exact FQ.g16 _k14 4 k4 k5 k2 k7 p3 p2 re ut ez erz q2 y1 q0 y8 y3 q4
     ·exact FQ.g16 _k14 5 k4 k5 k2 k7 p3 re ut ez erz q2 y1 q0 y8 y3 q4 y6
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·rcases h.zero67 with q7|q7|q7|⟨q7,q9⟩|q7|q7|q7
      ·exact False.elim (FQ.f1 _k0 1 q0 q7)
      ·exact False.elim (FQ.f3 _k2 0 q8 q7)
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k0 1 q0 q5)
       ·exact False.elim (FQ.f3 _k2 0 q8 q5)
       ·exact FQ.g16 _k14 6 k4 k5 k0 k6 k2 k7 p3 p2 ut erz q2 y1 q0 q4 q7 q5
       ·exact FQ.g16 _k12 13 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k12 14 k4 k5 k2 k7 p3 p2 p1 ut ezr erz q2 y1 q0 q4 q5 t4
       ·exact FQ.g16 _k14 7 k4 k5 k0 k2 k7 p3 p2 ut ez erz q2 y1 q0 y3 q4 q5
       ·exact FQ.g16 _k14 8 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k14 9 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k0 1 q0 q5)
       ·exact False.elim (FQ.f3 _k2 0 q8 q5)
       ·exact FQ.g16 _k14 10 k4 k5 k6 k2 k7 p3 p2 ut ezr erz q2 y1 q0 q4 q9 q5
       ·exact FQ.g16 _k14 11 k4 k5 k0 k7 p3 p2 p1 ut ez erz hz.hw q2 y1 q0 q4 q5
       ·exact FQ.g16 _k14 12 k4 k5 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5 t4
       ·exact FQ.g16 _k14 13 k4 k5 k0 k2 k3 k7 p3 p2 ut erz q2 y1 q0 y3 q4 q5
       ·exact FQ.g16 _k14 8 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k14 9 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
      ·exact FQ.g16 _k14 14 k4 k5 k0 k2 k3 k7 p3 p2 ut erz q2 y1 q0 y3 q4 q7
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k0 1 q0 q5)
       ·exact False.elim (FQ.f3 _k2 0 q8 q5)
       ·exact FQ.g16 _k14 15 k4 k5 k7 p3 p2 re ut ezr erz q2 y1 q0 y3 q4 q7 q5
       ·exact FQ.g16 _k12 13 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k14 12 k4 k5 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5 t4
       ·exact FQ.g16 _k14 13 k4 k5 k0 k2 k3 k7 p3 p2 ut erz q2 y1 q0 y3 q4 q5
       ·exact FQ.g16 _k15 0 k4 k5 k2 k3 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k13 1 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q5
      ·exact FQ.g16 _k13 13 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q7
     ·exact FQ.g16 _k15 1 k4 k5 k1 k6 p3 p1 u6 un ez ezr q2 y1 q3 y3 q4 y6
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·rcases h.zero67 with q7|q7|q7|⟨q7,q9⟩|q7|q7|q7
      ·exact False.elim (FQ.f1 _k0 1 q0 q7)
      ·exact False.elim (FQ.f3 _k2 0 q8 q7)
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k0 1 q0 q5)
       ·exact False.elim (FQ.f3 _k2 0 q8 q5)
       ·exact FQ.g16 _k14 6 k4 k5 k0 k6 k2 k7 p3 p2 ut erz q2 y1 q0 q4 q7 q5
       ·exact FQ.g16 _k12 13 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k15 2 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 t4
       ·exact FQ.g16 _k15 3 k4 k5 k0 k2 k7 p3 p2 ut ez erz q2 y1 q0 y3 q4 q5
       ·exact FQ.g16 _k14 8 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k14 9 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k0 1 q0 q5)
       ·exact False.elim (FQ.f3 _k2 0 q8 q5)
       ·exact FQ.g16 _k14 10 k4 k5 k6 k2 k7 p3 p2 ut ezr erz q2 y1 q0 q4 q9 q5
       ·exact FQ.g16 _k12 13 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k15 4 k4 k5 k2 k3 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 t4
       ·exact FQ.g16 _k15 5 k4 k5 k0 k2 k3 k7 p3 p2 ut erz q2 y1 q0 y3 q4 q5
       ·exact FQ.g16 _k15 0 k4 k5 k2 k3 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k13 1 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q5
      ·exact FQ.g16 _k15 6 k4 k5 k0 k2 k3 k7 p3 p2 ut erz q2 y1 q0 y3 q4 q7
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k0 1 q0 q5)
       ·exact False.elim (FQ.f3 _k2 0 q8 q5)
       ·exact FQ.g16 _k15 7 k4 k5 k7 p3 p2 re ut ezr erz q2 y1 q0 y3 q4 q7 q5
       ·exact FQ.g16 _k12 13 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k15 4 k4 k5 k2 k3 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 t4
       ·exact FQ.g16 _k15 5 k4 k5 k0 k2 k3 k7 p3 p2 ut erz q2 y1 q0 y3 q4 q5
       ·exact FQ.g16 _k15 0 k4 k5 k2 k3 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k13 1 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q5
      ·exact FQ.g16 _k13 13 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q7
     ·exact FQ.g16 _k15 8 k4 k5 k1 k6 p3 p1 u6 un ez ezr q2 y1 q3 y3 q4 y6
  ·have fee73:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y5⟩|q3
   ·exact False.elim (FQ.f8 _k7 1 k0 k2 k3 h.b0 h.so az hz.hw q2 q3)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k0 0 q3 q0)
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k15 9 k4 k5 k2 k7 p3 p2 u8 ur ezr erz az hz.hw q2 y1 q8 q4
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q1)
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k15 10 k4 k5 k0 k2 k3 k7 p3 p2 av ezr erz q2 y1 q3 q4 q9
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k15 11 k4 k5 k1 k6 p3 p2 p1 u6 un ez ezr q2 y1 q3 q8 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k15 12 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k15 13 k4 k5 k1 k6 k2 p3 p2 p1 u6 un ezr erz q2 y1 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k15 14 k4 k5 k2 k7 p3 p2 ut ez ezr erz q2 y1 q0 y8 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k15 15 k4 k5 k1 k6 p3 p2 p1 u6 un ez ezr q2 y1 q3 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k16 0 k4 k5 k1 k6 p3 p2 p1 u6 un ez ezr q2 y1 q3 y3 q4
  ·have fee73:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y5⟩|q3
   ·exact False.elim (FQ.f8 _k7 2 k0 k2 k3 h.b0 h.so az hz.hw q2 q3)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k0 0 q3 q0)
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k16 1 k4 k5 k2 k7 p3 p2 u8 ur ezr erz az hz.hw q2 y1 q8 q4
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q1)
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k16 2 k4 k5 k0 k2 k3 k7 p3 p2 av ezr erz q2 y1 q3 q4 q9
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k16 3 k4 k5 k1 k6 p3 p2 p1 u6 un ez ezr q2 y1 q3 q8 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k16 4 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k16 5 k4 k5 k1 k6 k2 p3 p2 p1 u6 un ezr erz q2 y1 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k16 6 k4 k5 k2 k7 p3 p2 re ut ez erz q2 y1 q0 y8 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k16 7 k4 k5 k1 k6 p3 p2 p1 u6 un ez ezr q2 y1 q3 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k16 8 k4 k5 k1 k6 p3 p2 p1 u6 un ez ezr q2 y1 q3 y3 q4
  ·have fee73:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q3,y5,t0⟩|⟨q3,y5,t0⟩|⟨q3,y5⟩
   ·exact FQ.g15 _k11 2 k4 k5 k6 p3 p2 u9 ut uv uk ez kz kwz q2 y1 t0
   ·exact FQ.g15 _k11 3 k4 k5 k6 p3 u9 ut uv uk ez kz kwz q2 y1 y5 t0
   ·exact FQ.g15 _k11 4 k4 k5 k6 p3 p2 u9 ut uv uk ez kz kwz y1 q3 y5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u6:=h.pay.pole.1;have u8:=h.pay.floor;have u9:=h.pay.pos;have k0:=h.q.he.1;have k1:=h.q.he.2;have k2:=h.q.hv.1;have k3:=h.q.hv.2;have k5:=h.q.hL;have k6:=h.q.hi;have k8:=h.q.ha;have p2:=h.cz;have p3:=h.bi;have p4:=h.b0;have p5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1,w9⟩|⟨q2,y1,w9⟩|⟨q2,y1⟩
  ·have fee73:=LocalBands73.low mix q2
   rcases hf with q3|q3
   ·rcases fee73 with ⟨q0,q8⟩
    ·rcases h.fix with q1|⟨q1,q4,y6⟩
     ·rcases splitGap53 h.q.hp (by decide) (255) with q7|q7
      ·rcases step53 p (10189) with q5|q5
       ·rcases step53 w (-2566) with q6|q6
        ·exact False.elim (FQ.f7 _k6 0 k2 k3 k8 h.q.hK u8 ie q5 q6)
        ·rcases splitMultiple53 hb0 (by decide) (-49) with y4|y4
         ·exact False.elim (FQ.f6 _k5 0 k1 k2 k3 h.q.hK q7 q6 y4)
         ·exact FQ.g17 _k18 0 k5 k1 k3 h.q.hK p3 p2 u8 ut av cm hg y1 q3 q8 q1 q7 y4
       ·rcases step53 w (-2566) with q6|q6
        ·rcases step53 p (10193) with y4|y4
         ·exact False.elim (FQ.f9 _k8 0 k1 k2 k3 h.q.hK uk lf q1 q7 q6 y4)
         ·rcases splitMultiple53 hb0 (by decide) (-49) with y9|y9
          ·exact FQ.g16 _k16 9 k5 k2 k3 h.q.hK p3 p2 ut cm hg lf y1 q3 q8 q1 q7 y9
          ·exact FQ.g16 _k16 10 k5 k2 k3 p3 p2 ut cm hg lf y1 q3 q8 q1 q7 q6 y9
        ·rcases splitMultiple53 hb0 (by decide) (-49) with y4|y4
         ·exact False.elim (FQ.f6 _k5 0 k1 k2 k3 h.q.hK q7 q6 y4)
         ·exact FQ.g16 _k16 11 k5 k1 h.q.hK p3 p2 ut cm hg ie y1 q3 q8 q1 q7 q5 y4
      ·rcases h.bucket hg with q5|⟨q5,t4⟩|⟨q5,t4⟩|⟨q5,t4⟩
       ·rcases splitMultiple53 hb0 (by decide) (-49) with q6|q6
        ·exact FQ.g16 _k16 12 h.q.hc k5 k3 h.q.hK p3 p2 ut uv ie lf y1 q8 q1 q7 q5 q6
        ·exact FQ.g17 _k18 1 h.q.hc k5 k6 h.q.hK p3 p2 u8 ut uv av ie y1 q8 q1 q7 q5 q6
       ·exact FQ.g17 _k18 2 k5 k3 h.q.hK p3 p2 u8 ut uv av ie lf y1 q3 q8 q1 q5 t4
       ·exact FQ.g17 _k18 3 k5 k3 h.q.hK p3 p2 u8 ut uv av ie lf y1 q3 q8 q1 q5 t4
       ·exact FQ.g17 _k18 4 k5 k3 h.q.hK p3 p2 u8 ut uv av ie lf y1 q3 q8 q1 q5 t4
     ·exact FQ.g17 _k18 5 k5 k3 k8 h.q.hK p3 p2 u9 u8 uk cm hg ie y1 q3 q8 q4 y6
   ·rcases fee73 with ⟨q0,q8⟩
    ·exact FQ.g17 _k18 6 k5 k0 k6 k2 k8 p4 p5 p2 u9 u6 av cm hg q2 y1 q3 q8
  ·have fee73:=LocalBands73.one mix q2 (by decide)
   rcases hf with q3|q3
   ·rcases h.far1 hg more q2 with q0|q0
    ·rcases fee73 with ⟨q1,q4,y6⟩
     ·exact FQ.g16 _k16 13 k5 k6 p4 p5 p2 u9 um ut uv cm hg ie q2 y1 q3 y6
    ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k0 2 q0 q1)
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g16 _k16 14 k5 k6 p4 p5 p2 u9 um ut uv ie q2 y1 q3 q0 q4 t2
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g16 _k16 15 k5 k6 p4 p5 p2 u9 um ut uv ie q2 y1 q3 q1 q4 t2
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g16 _k17 0 k5 k6 p4 p5 p2 u9 um ut uv ie q2 y1 q3 q1 q4 t2
   ·rcases h.far1 hg more q2 with q0|q0
    ·rcases fee73 with ⟨q1,q4,y6⟩
     ·exact FQ.g17 _k18 7 k5 k0 k6 k2 k8 p4 p5 p2 u9 u6 av cm hg q2 y1 q3 y6
    ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k0 2 q0 q1)
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g17 _k18 8 k5 k0 k6 k2 k8 p4 p5 p2 u9 u6 av q2 y1 q3 q0 q4 t2
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g17 _k18 9 k5 k0 k6 k2 k8 p4 p5 p2 u9 u6 av q2 y1 q3 q1 q4 t2
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g17 _k18 10 k5 k0 k6 k2 k8 p4 p5 p2 u9 u6 av q2 y1 q3 q1 q4 t2
  ·have fee73:=LocalBands73.middle mix q2 (by decide) hp
   rcases id hp with q3|⟨q3,y5⟩|q3
   ·exact False.elim (FQ.f3 _k2 1 q2 q3)
   ·rcases fee73 with ⟨q0,q8,y8⟩|⟨q0,q8⟩
    ·exact FQ.g16 _k17 1 k0 k6 p4 p2 u9 ut uv cm hg ie ef gr q2 w9 y5 y8
    ·exact False.elim (FQ.f3 _k2 2 q3 q0)
   ·rcases fee73 with ⟨q0,q8,y8⟩|⟨q0,q8⟩
    ·exact False.elim (FQ.f3 _k2 3 q3 q0)
    ·exact FQ.g17 _k18 11 k5 k6 k3 p3 p2 u8 ut uv av cm ie gr her hw w9 q3 q8
  ·have fee73:=LocalBands73.high mix q2 (by decide) (by decide)
   rcases fee73 with ⟨q3,y5⟩
   ·exact FQ.g17 _k18 12 k5 k6 k3 p3 p2 u8 ut uv av cm ie gr her hw q2 w9 y5
  ·have fee73:=LocalBands73.high mix q2 (by decide) (by decide)
   rcases fee73 with ⟨q3,y5⟩
   ·exact FQ.g17 _k18 13 k5 k6 k3 p3 p2 u8 ut uv av cm ie gr her hw q2 y1 y5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u6:=h.pay.pole.1;have u9:=h.pay.pos;have k0:=h.q.he.1;have k2:=h.q.hv.1;have k4:=h.q.hc;have k6:=h.q.hi;have k8:=h.q.ha;have p2:=h.cz;have p4:=h.b0;have p5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q1,q4⟩:=mixCell
     exact FQ.g18 _k23 0 k4 k0 k6 k2 k8 p4 p5 p2 u9 u6 av hg hs hL wax1 q3 q1 q4
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q1:=q3
      obtain ⟨q7,q9⟩:=mixCell
      exact FQ.g17 _k18 14 k4 k0 k6 p4 p5 p2 u9 ut uv hg ie hs hL wax1 q3 q7 q9
     ·have q1:=q3
      obtain ⟨q7,q9⟩:=mixCell
      exact False.elim (FQ.f2 _k1 1 hg q8 q7)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q1,q4,y6,w1⟩:=mixCell
     exact FQ.g18 _k23 1 k4 k0 k6 k2 k8 p4 p5 p2 u9 u6 av hg hs wax1 wax3 q3 q1 w1
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q1:=q3
      obtain ⟨q7,q9,t2,w3⟩:=mixCell
      exact FQ.g17 _k18 15 k4 k0 k6 p4 p5 p2 u9 ut uv hg ie hs wax1 wax3 q3 q7 w3
     ·have q1:=q3
      obtain ⟨q7,q9,t2,w3⟩:=mixCell
      exact False.elim (FQ.f2 _k1 2 hg q8 q7)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q1,q4,y6,w1⟩:=mixCell
     exact FQ.g18 _k23 2 k4 k0 k6 k2 k8 p4 p5 p2 u9 u6 av hg hs wax1 wax3 q3 q1 w1
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q1:=q3
      obtain ⟨q7,q9,t2,w3⟩:=mixCell
      exact FQ.g17 _k19 0 k4 k0 k6 p4 p5 p2 u9 ut uv ie hs y0 wax1 wax3 q3 q0 w3
     ·have q1:=q3
      obtain ⟨q7,q9,t2,w3⟩:=mixCell
      exact False.elim (FQ.f2 _k1 3 hg q8 q7)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q1,q4,y6⟩:=mixCell
     exact FQ.g18 _k23 3 k4 k0 k6 h.q.hs h.bi p2 u9 u6 av uk ur hs rv lmu y0 wax2 q3 y6
    ·have q0:=q3
     obtain ⟨q1,q4,y6⟩:=mixCell
     exact FQ.g16 _k17 2 k4 k0 k6 h.bi p2 u9 u6 ut uk ur hs rv y0 wax0 wax2 y6
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k24 0 k0 k6 k2 k8 p4 p5 p2 u9 u6 av cm hs hL lmu2 y0 y2 y q3 q0
    ·exact FQ.g19 _k24 1 k0 k6 k8 p4 p5 p2 u9 u6 av ue cm ie hk lmu2 y0 y2 y q3 q0
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q8⟩
    ·rcases nu with q1|q1
     ·exact FQ.g19 _k24 2 k0 k6 k2 k8 p4 p5 p2 u9 u6 av cm hk lmu y0 y2 y q3 q0 q1
     ·exact FQ.g18 _k23 4 k6 p4 p5 p2 u9 um ut uv cm ie hs lmu2 y0 y2 y q3 q0 q1
    ·rcases nu with q1|q1
     ·exact FQ.g19 _k24 3 k0 k6 k8 p4 p5 p2 u9 u6 av ue cm ie hs lmu y0 y2 y q8 q1
     ·exact FQ.g18 _k23 5 k6 h.bi p2 u9 ut uk ur cm ie hs rv y0 y2 y q3 q0 q8 q1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u6:=h.pay.pole.1;have u8:=h.pay.floor;have u9:=h.pay.pos;have k0:=h.q.he.1;have k1:=h.q.he.2;have k2:=h.q.hv.1;have k3:=h.q.hv.2;have k4:=h.q.hc;have k5:=h.q.hL;have k6:=h.q.hi;have k8:=h.q.ha;have p2:=h.cz;have p3:=h.bi;have p4:=h.b0;have p5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,t9⟩|⟨y0,t9⟩|⟨y0,t9⟩
  ·have both73:=mainBands73 (by decide) (one y0) (mainY y0) (mainY y0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k7 3 k2 k3 k8 p4 p5 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k7 4 k2 k3 k8 p4 p5 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q3,y5,t0⟩
    ·exact FQ.g17 _k19 1 k4 k2 p4 p5 p2 u9 ut av hg ie la hw high.eq wax0 wax1 wax2 t0
   ·rcases fee73 with ⟨q3,y5⟩
    ·rcases step53 r (230) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (114) with q1|q1
      ·exact False.elim (FQ.f9 _k8 1 k1 k2 k3 k8 p4 p5 hg high.eq wax0 q1)
      ·exact False.elim (FQ.f9 _k8 2 k2 k8 p4 p5 hg ie high.eq wax0 q0 q1)
     ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
      ·rcases h.uCases with q7|⟨q7,q9,t2,w3,x9⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with q5|q5
        ·exact FQ.g17 _k19 2 k4 k5 k6 p4 p2 u9 u6 la high.eq y0 wax0 wax1 y5 q0 q1 q7 q5
        ·exact FQ.g16 _k17 3 k4 k5 k0 k6 p4 p5 p2 u9 u6 y0 wax0 wax1 y5 q1 q7 q5
       ·exact FQ.g17 _k19 3 k4 k5 k0 k6 p4 p5 p2 u9 um hg high.eq wax0 wax1 y5 q1 q9 t2
      ·rcases splitGap53 h.q.hp (by decide) (115) with q7|q7
       ·exact False.elim (FQ.f6 _k5 1 k1 hg high.eq wax0 q4 w1 q7)
       ·exact FQ.g17 _k19 4 k4 k5 k6 p3 p2 u6 u8 ie high.eq y0 wax0 wax1 y5 q1 q4 t6 q7
   ·rcases fee73 with ⟨q3,y5,t0,t1⟩
    ·exact FQ.g17 _k19 5 k4 k0 k6 k2 p4 p5 p2 u9 ut av hg la high.eq wax0 wax1 wax3 t1
   ·rcases fee73 with ⟨q3,y5,t0⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
     ·rcases step53 k (165) with q1|q1
      ·exact False.elim (FQ.f8 _k7 5 k2 k3 k8 p4 p5 hg high.eq wax0 q1)
      ·rcases step53 i (0) with q7|q7
       ·exact False.elim (FQ.f9 _k8 3 k1 k2 k8 p4 hg la high.eq wax0 q0 q7)
       ·exact FQ.g17 _k19 6 k4 k5 k3 k8 p3 p2 u9 ut av hg ie high.eq wax0 wax2 t0 q1 q7
     ·rcases h.uCases with q1|⟨q1,q4,y6,w1,w6⟩
      ·rcases h.highCash64 high with ⟨q7,q9⟩|q7|⟨q7,q9,t2,w3⟩|⟨q7,q9,t2,w3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
        ·exact False.elim (FQ.f2 _k1 4 q1 q7 q5)
        ·exact FQ.g16 _k17 4 k4 k5 k0 k6 p4 p5 p2 u9 ie y0 wax0 wax2 t0 q0 q1 q5
       ·exact FQ.g17 _k19 7 k4 k5 k0 k6 p3 p2 u9 u6 ie high.eq y0 wax0 wax2 t0 q0 q1 q7
       ·exact FQ.g17 _k19 8 k4 k5 k0 k6 p4 p5 p2 u9 u6 hg ie high.eq wax0 wax2 t0 q1 q9
       ·exact FQ.g17 _k19 9 k4 k5 k1 k2 k3 p4 p5 p2 u6 u8 hg high.eq wax0 wax2 t0 q1 t2
      ·exact FQ.g17 _k19 10 k4 k5 k0 k6 p4 p5 p2 u9 um uv hg high.eq wax0 wax2 t0 q4 y6
   ·rcases h.mains60 high with ⟨q3,y5⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1,w4⟩|⟨q3,y5,t0,t1,w4⟩
    ·rcases h.cash67 with q0|⟨q0,q8⟩
     ·exact False.elim (FQ.f1 _k0 0 q3 q0)
     ·rcases fee73 with ⟨q1,q4,y6,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with q7|q7
       ·rcases splitGap53 h.modT (by decide) (87) with q5|q5
        ·rcases step53 r (170) with q6|q6
         ·exact False.elim (FQ.f6 _k5 2 k2 k3 k8 hg ie lm q6)
         ·rcases h.vCases with y4|⟨y4,m5,x1,x2,m4,x3⟩
          ·rcases h.uCases with y9|⟨y9,m9,m3,x0,m7⟩
           ·rcases splitGap53 h.modT (by decide) (86) with t3|t3
            ·rcases step53 p (322) with t7|t7
             ·rcases step53 k (213) with t5|t5
              ·exact FQ.g17 _k19 11 k4 p3 p2 lm high.eq y0 wax0 wax1 wax2 q8 y6 q7 q6 y4 y9 t3 t5
              ·exact False.elim (FQ.f10 _k9 0 k1 k6 un high.eq y0 wax0 q8 q7 t3 t7 t5)
             ·rcases step53 k (213) with t5|t5
              ·exact FQ.g17 _k19 12 k4 p3 p2 lm high.eq y0 wax0 wax1 wax2 q8 y6 q7 q6 y4 y9 t7 t5
              ·exact FQ.g17 _k19 13 k4 k6 k8 p3 p2 y0 wax1 wax2 q8 q1 y6 q7 q6 y4 y9 t3 t5
            ·rcases step53 a (0) with t7|t7
             ·exact FQ.g17 _k19 14 k4 k6 p3 p2 high.eq y0 wax1 wax2 q8 q1 y6 q7 q5 q6 y4 y9 t7
             ·rcases step53 b (0) with t5|t5
              ·exact FQ.g17 _k19 15 k4 p2 lm high.eq y0 wax0 wax1 wax2 q8 y6 q7 q5 q6 y4 y9 t7 t5
              ·exact FQ.g17 _k20 0 k4 p3 p2 lm high.eq y0 wax0 wax1 wax2 q8 y6 q7 q5 q6 y4 y9 t5
           ·exact False.elim (FQ.f6 _k5 3 k1 k2 k3 hg lm q7 m3)
          ·exact False.elim (FQ.f1 _k0 0 q3 m4)
        ·rcases step53 r (170) with q6|q6
         ·exact False.elim (FQ.f6 _k5 2 k2 k3 k8 hg ie lm q6)
         ·rcases h.vCases with y4|⟨y4,m5,x1,x2,m4,x3⟩
          ·rcases h.uCases with y9|⟨y9,m9,m3,x0,m7⟩
           ·rcases step53 p (286) with t3|t3
            ·rcases step53 b (0) with t7|t7
             ·rcases step53 i (0) with t5|t5
              ·exact False.elim (FQ.f8 _k7 6 u8 high.eq high.w5 y0 wax0 q7 q6 t3 t5)
              ·rcases step53 T (355) with w0|w0
               ·rcases step53 p (271) with w7|w7
                ·exact False.elim (FQ.f11 _k10 0 k2 un ie lm high.eq y0 wax0 q8 q7 q6 w0 w7)
                ·rcases step53 k (212) with x5|x5
                 ·exact False.elim (FQ.f8 _k7 7 k2 k3 ie lm high.eq y0 wax0 x5)
                 ·exact False.elim (FQ.f10 _k9 1 k1 un high.eq y0 wax0 q8 q7 t3 t5 w0 x5)
               ·rcases step53 k (212) with w7|w7
                ·exact False.elim (FQ.f8 _k7 7 k2 k3 ie lm high.eq y0 wax0 w7)
                ·exact FQ.g17 _k20 1 k4 p2 u8 ie high.eq y0 wax0 wax1 wax2 q8 y6 q6 y4 y9 t7 t5 w7
             ·rcases step53 T (355) with t5|t5
              ·rcases step53 p (271) with w0|w0
               ·exact False.elim (FQ.f11 _k10 0 k2 un ie lm high.eq y0 wax0 q8 q7 q6 t5 w0)
               ·rcases step53 k (212) with w7|w7
                ·exact False.elim (FQ.f8 _k7 7 k2 k3 ie lm high.eq y0 wax0 w7)
                ·exact False.elim (FQ.f11 _k10 1 k1 p3 un high.eq y0 wax0 q8 q7 t3 t7 t5 w7)
              ·rcases step53 k (212) with w0|w0
               ·exact False.elim (FQ.f8 _k7 7 k2 k3 ie lm high.eq y0 wax0 w0)
               ·exact FQ.g17 _k20 2 k4 p3 p2 u8 high.eq y0 wax0 wax1 wax2 q8 y6 q7 q6 y4 y9 t7 w0
            ·rcases step53 b (0) with t7|t7
             ·rcases step53 i (0) with t5|t5
              ·rcases step53 k (213) with w0|w0
               ·exact False.elim (FQ.f7 _k6 1 lm high.eq y0 wax0 q7 q6 t5 w0)
               ·exact FQ.g17 _k20 3 k4 k6 k8 p2 u8 y0 wax1 wax2 q1 y6 q7 q5 q6 y4 y9 t7 w0
              ·exact FQ.g17 _k20 4 k4 p2 ie lm high.eq y0 wax0 wax1 wax2 y6 q5 q6 y4 y9 t3 t7 t5
             ·exact FQ.g17 _k20 5 k4 p3 p2 lm high.eq y0 wax0 wax1 wax2 y6 q7 q5 q6 y4 y9 t3 t7
           ·exact False.elim (FQ.f6 _k5 3 k1 k2 k3 hg lm q7 m3)
          ·exact False.elim (FQ.f2 _k1 5 un q5 m4)
       ·rcases h.vCases with q5|⟨q5,t4,m0,m1,w8,m6⟩
        ·rcases h.uCases with q6|⟨q6,t8,m2,x6,x7⟩
         ·rcases step53 p (304) with y4|y4
          ·rcases step53 T (340) with y9|y9
           ·rcases step53 k (213) with t3|t3
            ·exact False.elim (FQ.f11 _k10 2 k2 un ie lm high.eq high.w5 y0 wax0 q8 y4 y9 t3)
            ·exact FQ.g17 _k20 6 k4 p3 p2 u8 ie high.eq y0 wax0 wax1 wax2 q8 y6 q5 q6 y4 y9 t3
           ·rcases step53 k (213) with t3|t3
            ·exact FQ.g17 _k20 7 k4 k2 p3 p2 u8 ie high.eq high.w5 y0 wax0 wax1 wax2 q8 y6 q7 q6 t3
            ·exact FQ.g17 _k20 8 k4 p3 p2 u8 ie high.eq y0 wax0 wax1 wax2 q8 y6 q7 q5 q6 y4 t3
          ·rcases step53 k (213) with y9|y9
           ·exact FQ.g17 _k20 9 k4 k2 p3 p2 ie high.eq high.w5 y0 wax0 wax1 wax2 q8 y6 q7 q6 y4 y9
           ·exact FQ.g17 _k20 10 k4 k0 k6 p3 p2 u8 high.eq y0 wax0 wax1 wax2 q8 y6 q7 q5 q6 y9
         ·rcases step53 k (213) with y4|y4
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with y9|y9
           ·exact False.elim (FQ.f9 _k8 4 k2 ay ie lm high.eq y0 wax0 q7 y4 y9)
           ·rcases step53 r (172) with t3|t3
            ·exact False.elim (FQ.f7 _k6 2 k2 ya hg ie lm q7 y9 t3)
            ·exact FQ.g17 _k20 11 k4 p3 p2 u8 um ie high.eq high.w5 y0 wax0 wax1 wax2 q8 y6 q5 y4 t3
          ·rcases step53 r (172) with y9|y9
           ·exact False.elim (FQ.f5 _k4 0 hg high.eq wax0 m2 y4 y9)
           ·exact FQ.g17 _k20 12 k4 k0 k6 p3 p2 u8 um high.eq y0 wax0 wax1 wax2 q8 y6 q5 y4 y9
        ·exact False.elim (FQ.f1 _k0 0 q3 w8)
    ·rcases fee73 with ⟨q0,q8,y8,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
      ·rcases step53 r (170) with q7|q7
       ·exact False.elim (FQ.f7 _k6 3 k2 k3 k8 hg lm high.eq y5 q7)
       ·rcases h.vCases with q5|⟨q5,t4,m0,m1,w8,m6⟩
        ·rcases step53 p (798) with q6|q6
         ·exact False.elim (FQ.f9 _k8 5 k1 k2 k3 high.eq y0 wax0 y5 t1 q1 q6)
         ·rcases step53 k (213) with y4|y4
          ·exact FQ.g17 _k20 13 k4 p3 p2 ut high.eq y0 wax0 wax1 wax2 q3 t0 y8 q1 q7 q5 q6 y4
          ·exact FQ.g17 _k20 14 k4 k6 k8 p3 p2 ut y0 wax1 wax2 q3 t1 q0 y8 q1 q7 q5 y4
        ·exact False.elim (FQ.f7 _k6 4 k1 k3 hg high.eq high.w2 q1 q5 t4)
      ·exact FQ.g17 _k20 15 k4 k6 p3 p2 ut ie high.eq y0 wax0 wax1 wax2 q3 y5 t0 t1 y8 q1
    ·rcases fee73 with ⟨q0,q8,y8,_⟩
     ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
      ·rcases step53 b (0) with q7|q7
       ·rcases step53 k (213) with q5|q5
        ·exact False.elim (FQ.f8 _k7 8 k1 lm high.eq y0 wax0 y5 q1 q5)
        ·exact FQ.g17 _k21 0 k4 k1 k6 k8 p2 ut high.eq y0 wax0 wax1 wax2 q3 t1 y8 q1 q7 q5
       ·exact False.elim (FQ.f4 _k3 0 k1 p3 y5 q1 q7)
      ·exact False.elim (FQ.f6 _k5 4 k1 k6 high.w2 t0 q1 q4)
    ·rcases fee73 with ⟨q0,q8,y8,_⟩
     ·exact FQ.g17 _k21 1 k4 k0 k2 p3 p2 ut ie lm high.eq y0 wax0 wax1 wax2 q3 y5 t1 y8
    ·rcases fee73 with ⟨q0,q8,y8,_⟩
     ·exact FQ.g17 _k21 1 k4 k0 k2 p3 p2 ut ie lm high.eq y0 wax0 wax1 wax2 q3 y5 t1 y8
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,y5⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1,w4⟩|⟨q3,y5,t0,t1,w4⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k0 0 q3 q0)
      ·rcases fee73 with ⟨q1,q4⟩
       ·rcases splitGap53 h.q.hp (by decide) (85) with q7|q7
        ·rcases splitGap53 h.modT (by decide) (215) with q5|q5
         ·rcases step53 r (170) with q6|q6
          ·exact False.elim (FQ.f6 _k5 2 k2 k3 k8 hg ie lm q6)
          ·exact FQ.g17 _k21 2 k4 k5 p3 p2 u8 av lm high.eq high.w2 y0 wax0 y7 q8 q4 q7 q5 q6
         ·rcases step53 r (170) with q6|q6
          ·exact False.elim (FQ.f6 _k5 2 k2 k3 k8 hg ie lm q6)
          ·rcases h.vCases with y4|⟨y4,m5,x1,x2,m4,x3⟩
           ·exact FQ.g17 _k21 3 k4 k5 k3 p3 p2 u8 av lm high.eq y0 wax0 y7 q8 q4 q7 q6 y4
           ·exact False.elim (FQ.f2 _k1 6 un q5 m4)
        ·rcases h.vCases with q5|⟨q5,t4,m0,m1,w8,m6⟩
         ·rcases h.uCases with q6|⟨q6,t8,m2,x6,x7⟩
          ·exact FQ.g17 _k21 4 k4 k5 k0 k6 p3 p2 u8 lm high.eq y0 wax0 y7 q8 q4 q7 q5 q6
          ·rcases step53 k (277) with y4|y4
           ·exact FQ.g17 _k21 5 k4 k5 k2 p3 p2 u8 um ie high.eq high.w5 y0 wax0 y7 q8 q4 q7 y4
           ·exact FQ.g17 _k21 6 k4 k5 k0 k6 p3 p2 u8 um high.eq y0 eq7 y7 q8 q4 q5 m2 y4
         ·exact False.elim (FQ.f1 _k0 0 q3 w8)
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k21 7 k4 k5 k0 k6 k2 p3 p2 ut high.eq high.w2 y0 wax0 y7 q3 y5 t1 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k21 8 k4 k5 k6 p3 p2 ut ie lm high.eq high.w2 high.w5 y0 wax0 y7 q3 t1 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k21 9 k4 k5 k0 k2 p3 p2 ut ie lm high.eq y0 wax0 y7 q3 y5 t1 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k21 9 k4 k5 k0 k2 p3 p2 ut ie lm high.eq y0 wax0 y7 q3 y5 t1 q8
    ·rcases h.mains60 high with ⟨q3,y5⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1,w4⟩|⟨q3,y5,t0,t1,w4⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k0 0 q3 q0)
      ·rcases fee73 with ⟨q1,q4⟩
       ·exact FQ.g17 _k21 10 k4 k5 k0 k6 p3 p2 u8 av ie lm high.eq high.w2 y0 wax1 ge8 q8 q4
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k21 11 k4 k5 k0 k6 k2 p3 p2 ut high.eq high.w2 y0 wax1 ge8 q3 y5 t1 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k21 12 k4 k5 k6 p3 p2 ut ie lm high.eq high.w2 high.w5 y0 wax1 ge8 q3 t1 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k21 13 k4 k5 k0 k2 p3 p2 ut ie lm high.eq y0 wax1 ge8 q3 y5 t1 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k21 13 k4 k5 k0 k2 p3 p2 ut ie lm high.eq y0 wax1 ge8 q3 y5 t1 q8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 y0 with q3|⟨q3,y5⟩|q3
   ·exact FQ.g17 _k21 14 k5 k0 k6 k2 p4 p5 p2 u9 ut av la high.eq y0 t9 y y2 q3
   ·exact FQ.g17 _k21 15 k0 k6 k2 p4 p5 p2 u9 ut av la high.eq y0 t9 y y2 q3 y5
   ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3,m8⟩|⟨q0,q8,y8,y3,m8⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q1)
     ·exact FQ.g17 _k22 0 k5 k0 k6 p3 p2 u8 av ie lm high.eq high.w2 y0 t9 y y2 q3 q4
    ·exact FQ.g17 _k22 1 k5 k0 k6 k2 p3 p2 ut high.eq high.w2 y0 t9 y y2 q3 q0 q8 y3
    ·exact FQ.g17 _k22 2 k5 k6 p3 p2 ut ie lm high.eq high.w2 high.w5 y0 t9 y y2 q3 q0 y3
    ·exact FQ.g17 _k22 3 k5 k0 k2 p3 p2 ut ie lm high.eq y0 t9 y y2 q3 q0 q8 y3
    ·exact FQ.g17 _k22 3 k5 k0 k2 p3 p2 ut ie lm high.eq y0 t9 y y2 q3 q0 q8 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 y0 with q3|⟨q3,y5,t0⟩|q3
   ·exact FQ.g17 _k22 4 k5 k0 k6 k2 p4 p5 p2 u9 ut av la high.eq y0 t9 y y2 q3
   ·exact FQ.g17 _k22 5 k0 k6 p5 p2 u9 u6 un av lm high.eq high.w2 y0 t9 y y2 q3 y5
   ·exact FQ.g17 _k22 6 k5 k0 k8 p3 p2 u6 u8 av ie lm high.eq high.w2 y0 t9 y y2 q3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k22 7 k5 k0 k6 k2 p4 p5 p2 u9 ut av la high.eq high.w2 y0 t9 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x100
section ProofsLocalPay72PriceProofG25663x227tr4
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F660_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def jV:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def jW:=m 4 (a (s v3 v4) v7)
def jX:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def jY:=a (a (a (a (a (a (a (m 18597875479 (s v0 v1)) (m 18597875479 v1)) (m (-39999997000) v2)) (m 2483992511 v3)) (m 17516007889 (s v4 v5))) (m (-20000000000) v6)) (m (-2505942659) (s v7 v5))) (m 800480228 v8)
def jZ:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)
def l0:=m 2 (k 256)
def l1:=a (a jV (k 21)) (m 15 v15)
def l2:=m 3 (k 256)
def l3:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def l4:=a (a jV (k 31)) (m 15 v15)
def l5:=m 4 (a (s v4 v7) v5)
def l6:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def l7:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def l8:=m 6 (k 256)
def l9:=s (a (m 3 v6) v2) (m 2 v0)
def la:=m (-2) (k 256)
def lb:=s v4 v6
def lc:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def ld:=m 4 (a (s v0 v1) v2)
def lf:=s (m 8 v3) (m 4 v7)
def lg:=s v10 (m 2 v5)
def lh:=s (s (s (a jZ (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def li:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def lj:=m (-6) (k 256)
def lk:=m 2 (k 85)
def ll:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def lm:=m 2 v11
def ln:=m 2 (a (k 85) z1)
def gA:=L (k 2) v0
def e6:=L v0 z0
def i9:=L l0 v0
def iK:=E v0 (k 256)
def er:=L (k 256) v0
def fy:=L (m 4 v0) v1
def jx:=L v1 (k 256)
def jB:=L v1 l0
def jI:=L v1 l2
def f:=L z0 v0
def hg:=L v1 (k 355)
def hq:=L (m 4 (a (k 88) z1)) (s v1 (m 2 v0))
def hB:=L (m 4 (a (k 87) z1)) (s v1 (m 2 v0))
def gC:=L v1 z0
def hR:=L (a (s v0 (m 2 v1)) z1) v2
def hW:=L v2 (s v0 (m 2 v1))
def i1:=L l0 ld
def i2:=L ld (k 256)
def gP:=E ld l0
def gQ:=L l2 ld
def cr:=L v0 z1
def ia:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def ib:=L (a z0 z1) v2
def ic:=E v1 (s (a (m 2 v0) v2) v3)
def ie:=E (m 4 (a (s v4 v3) v1)) l8
def ii:=L (k 3) v2
def il:=L (a (k 213) z1) v4
def iq:=L v3 (k 172)
def iy:=L (k 256) v1
def iF:=E v2 (s (a (m 2 v1) v3) v4)
def iL:=E (m 4 (a (s v5 v4) v2)) l2
def iP:=E v3 z1
def iS:=L (k 4) (s (m 2 v5) v2)
def iV:=L (s v4 v0) (m 2 (k 115))
def d6:=L (a v1 v0) z1
def b7:=L z0 v2
def dT:=L (k 256) v3
def jd:=L (a v1 v0) v4
def je:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def jf:=L v5 (k 170)
def W:=L z0 v1
def cF:=L (a v2 v1) z1
def jg:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def jh:=L (s v4 v0) lk
def ji:=L (k 3) v5
def jj:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def jk:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def jl:=E v4 z1
def h7:=E v5 z1
def jm:=L (s v1 v2) v1
def jn:=L (a v4 v0) v5
def jo:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def jp:=L ln (s v6 v5)
def jq:=L (m 2 (a z1 z1)) (s v1 v2)
def jr:=L v6 (k 172)
def js:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def jt:=E v6 (s (a (m 2 v3) v2) v4)
def ju:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def jv:=L v4 (k 170)
def jw:=L (a v1 v2) z1
def jy:=E v4 (s (a (m 2 v3) v5) v6)
def jz:=L v4 (s (a (m 2 v6) v1) (m 4 v2))
def h8:=L (s v6 v0) lk
def be:=E v2 z1
def cG:=L z0 v3
def fz:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fA:=L (s (m 2 v5) (m 2 v2)) v6
def fB:=L v5 (a v7 v2)
def jA:=E l5 (k 256)
def fC:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def jC:=E l5 l0
def jD:=L l2 l5
def fD:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def es:=L (k 256) v6
def h9:=L (a v7 z1) v5
def fE:=E v5 (s (a (m 2 v6) v2) v7)
def jE:=E l5 (m 0 (k 256))
def jF:=E l5 (m 1 (k 256))
def jG:=E l5 (m 5 (k 256))
def jH:=L v4 (k 165)
def jJ:=L (a v1 v0) v2
def jK:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def jL:=E v6 (s (a (m 2 v4) v5) v3)
def ha:=E v4 (k 256)
def jM:=E (m 4 (a (s v7 v3) v6)) l8
def jN:=L v7 (k 212)
def hb:=L (a (a (s (s (s (m 8 v0) (m 4 v1)) (k 34)) (m 31 v2)) v3) v4) v5
def hc:=E v1 (s (a (m 2 v6) v3) v7)
def hd:=L (m 5 v1) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v2)) (k 2))
def fF:=E v6 (k 256)
def he:=E (m 4 (a (s v0 v7) v1)) l8
def hf:=L (s v7 v4) lk
def jO:=L v5 (k 283)
def jP:=L (a (k 212) z1) v0
def o:=L v2 z0
def jQ:=L (a (k 170) z1) v7
def jR:=L v5 (k 286)
def jS:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def jT:=E v5 (s (a (m 2 v1) v2) v0)
def jU:=E v1 (k 256)
def hh:=E (m 4 (a (s v6 v0) v5)) l8
def hi:=L (k 2) (s (a (m 3 v4) v7) (m 2 v3))
def hj:=L v7 z0
def hk:=L v3 z0
def hl:=L v6 (k 213)
def J:=L z0 v4
def hm:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def hn:=L (k 256) v7
def ho:=E v6 (s (a (m 2 v7) v3) v8)
def hp:=E (m 4 (a (s v5 v8) v6)) l2
def hr:=L (s v8 v0) (m 2 (k 114))
def hs:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def ht:=L (a v3 v0) v7
def hu:=E v5 (s (a (m 2 v6) v1) v8)
def hv:=E (m 4 (a (s v4 v8) v5)) l2
def hw:=L v8 (k 230)
def hx:=L (m 2 (a (k 114) z1)) (s v8 v7)
def hy:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def hz:=L (k 256) v5
def hA:=L (a v2 v0) v6
def hC:=E v4 (s (a (m 2 v5) v7) v8)
def hD:=E (m 4 (a (s v3 v8) v4)) l2
def hE:=L (k 3) v7
def gB:=L v3 (k 141)
def hF:=L v6 z0
def hG:=L v1 (a z1 (s v1 v2))
def hH:=L (a v3 v0) v4
def hI:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def hJ:=E v7 (s (a (m 2 v6) v1) v5)
def hK:=E (m 4 (a (s v8 v5) v7)) l8
def hL:=L ln (s v5 v4)
def gD:=L v8 (k 213)
def hM:=L (s v1 v2) (m 2 z1)
def gE:=E v3 (s (a (m 2 v4) v5) v6)
def hN:=E (m 4 (a (s v7 v6) v3)) l8
def gF:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def gG:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def hO:=L v8 (k 798)
def hP:=E v4 l0
def hQ:=L (m 11 (k 256)) (m 4 (a (s v7 v6) v3))
def hS:=L (s v6 v0) (m 2 (k 170))
def hT:=L v8 (k 373)
def gH:=L (a v2 v0) v3
def gI:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def gJ:=E v7 (s (a (m 2 v5) v6) v4)
def gK:=E v5 (k 256)
def gL:=E (m 4 (a (s v8 v4) v7)) l8
def gM:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def hU:=L (s v4 v3) lk
def hV:=L v10 (k 283)
def cg:=L (a (k 170) z1) v4
def hX:=L (s v9 (m 2 v1)) (m 4 (k 88))
def hY:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def hZ:=L v10 (k 304)
def i0:=L v9 (k 340)
def c:=T (a (a (a (a (a (a jY (m 750503256 v9)) (m 1105549220 v10)) (m 10 v11)) (m 996805153 v12)) (m 733194907 v13)) (m 582177676 v14)) z0
def b:=L z0 v8
def fj:=L (n v0) v3
def g:=L z0 v11
def b0:=L z0 v9
def z:=L z0 v10
def br:=L z0 v5
def fk:=L (a v6 v5) (a v4 v0)
def bx:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def U:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def gN:=E (a (s v3 v4) v7) z0
def h:=L z0 v12
def bg:=L z0 v13
def bZ:=L z0 v14
def b8:=L (k 256) v11
def bO:=L (m 0 (k 256)) v14
def d:=L (n (k 256)) v12
def j:=L (m 2 v5) v10
def bJ:=L (a v2 v5) z1
def fl:=L v5 (a v3 v0)
def b5:=L (a (a v6 v0) v2) z1
def fm:=L (m 2 v2) (a v3 v0)
def fo:=L z0 (a (a v3 v7) v0)
def gO:=L jW (n (k 256))
def N:=L (n (k 256)) v13
def A:=L la v14
def e:=L la v13
def i3:=L jW la
def i4:=L (a lj (m 1 jW)) v14
def q:=L z0 v6
def dC:=L (s (m 2 v7) (m 2 v0)) v15
def bF:=L v7 (a v4 v0)
def l:=E jW (k 256)
def cn:=L (s (a (a (s (m 5 (a (a lf v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def B:=L (m (-3) (k 256)) v14
def i5:=L lg (m 4 (k 130))
def i6:=L v3 (k 63)
def dD:=L (a (a (s (s lf (k 34)) (m 31 v0)) v15) v6) v9
def dE:=L (a v2 (m 3 v5)) v15
def i7:=L (a (k 63) z1) v3
def M:=L (a v0 v2) z1
def fp:=L z0 v15
def i8:=L (m 4 (a (k 130) z1)) lg
def bd:=L (s (a (s (m 5 (a (a lf v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def ba:=L v15 (a (a (m 2 v4) v0) z1)
def r:=L v10 z0
def cs:=L v3 (s v15 (m 2 v7))
def bi:=E v15 z1
def bj:=E v6 z0
def bk:=L (k 2) v4
def cX:=L (a v4 (m 2 v7)) (m 2 v15)
def e7:=L (s jX (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bR:=L v15 z1
def e8:=L z0 (a l1 ll)
def cY:=L z0 (a l1 li)
def cZ:=L z0 (a l1 lc)
def e9:=L z0 (a (m 6 l1) l6)
def gR:=L z0 (a (m 12 l1) l7)
def bm:=L v6 v4
def bG:=L (s jX (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def d0:=L z0 (a l4 ll)
def d1:=L z0 (a l4 li)
def d2:=L z0 (a l4 lc)
def d3:=L z0 (a (m 6 l4) l6)
def d4:=L z0 (a (m 12 l4) l7)
def V:=L v5 z0
def ea:=L (s jX (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def bH:=L (s jX (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def gS:=L z0 (a l1 (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def bK:=L (s jX (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bP:=E jW l0
def bp:=L lj v14
def bS:=L l2 jW
def i:=T (a (a (a (a (a (a (a (a jY (m 35010065150 v6)) (m 750503256 v9)) (m 1105549220 v10)) (m (-9679871188) v11)) (m 10 v12)) (m 996805153 v13)) (m 733194907 v14)) (m 582177676 v15)) z0
def bb:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def ch:=L (s v11 (k 256)) v8
def D:=L (a v0 v2) v6
def dF:=L (s lm v0) v4
def gT:=L (a lj (m 1 jW)) v15
def bz:=L lj v15
def eb:=L l0 v11
def bL:=E v8 v11
def dG:=E v11 l2
def dH:=L lm (m 3 v8)
def fq:=L (m 4 (k 256)) v11
def fr:=L (m 4 (k 256)) v8
def ec:=L v11 v4
def ed:=L (a (k 256) v6) v4
def gU:=L (m 2 v5) (a v4 v0)
def ci:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def fs:=L (m 2 v2) v4
def b6:=E v11 (k 256)
def ig:=L (m 4 (k 256)) v13
def ih:=L l2 v14
def gV:=L l8 v15
def dI:=E jW l2
def cB:=L (m (-4) (k 256)) v15
def ij:=L (a (k 230) z1) v4
def ik:=L lb (m 2 (k 115))
def gW:=L (m 2 (a (k 115) z1)) lb
def cC:=E jW (m 5 (k 256))
def ce:=L (m 0 (k 256)) v15
def ft:=L (m 2 (a (k 89) z1)) lb
def fu:=L (k 2) v10
def bn:=L (a v2 (m 3 v5)) v16
def im:=L jW z0
def dJ:=L (a lm v16) (a v7 v4)
def bs:=L (a (a (s (s lf (k 34)) (m 31 v0)) v16) v6) v9
def fv:=L v7 v4
def io:=L (m 5 (k 256)) jW
def dK:=L (m 7 (k 256)) jW
def ee:=L (n (k 256)) v14
def ef:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def ip:=L v16 (k 256)
def eg:=L l0 v13
def ir:=L v16 l0
def gX:=L (k 256) v14
def it:=L v16 (s (m 4 v11) (k 256))
def iu:=L (s v16 (k 256)) v13
def iv:=L (s v16 l0) v14
def iw:=L (a la (m 2 v16)) v15
def ix:=L (a v4 z1) v7
def I:=E v7 (s (a lm v16) v4)
def cD:=L v5 z1
def dL:=L (k 3) v16
def iz:=L (a z0 z1) v6
def iA:=L (a (k 141) z1) v3
def iB:=L (a (s jZ (m 18 v10)) (m 10 v5)) v9
def gY:=E v16 z1
def dM:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def iC:=E jW (m 4 (k 256))
def bB:=L la v15
def dN:=L v6 z1
def iD:=L lb (m 2 (k 89))
def iE:=L (a (k 165) z1) v3
def iG:=L v16 z1
def iH:=L (k 2) v16
def gZ:=L l3 l9
def iI:=L z1 v5
def bt:=G (m 2 (s (m 3 v4) lm)) (a (m 3 (s v16 v0)) v6)
def bC:=E jW l8
def bI:=L (s (a (a (s jZ (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bD:=L (m (-3) (k 256)) v15
def dO:=L lb lk
def iJ:=L lg (m 4 (k 87))
def iM:=L (a (k 212) z1) v3
def eh:=L (a z0 z1) v0
def fw:=L (m 4 (a (k 87) z1)) lg
def h0:=L (a (k 283) z1) v9
def iN:=L (a (k 286) z1) v9
def h1:=L (a (k 352) z1) v10
def h2:=L v9 (k 304)
def iO:=L v10 (k 340)
def d5:=L (a (k 213) z1) v3
def ei:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dP:=L ln lb
def ej:=L v3 (k 213)
def iQ:=L (a (k 304) z1) v9
def h3:=L (a (k 172) z1) v4
def ek:=L l9 l3
def iR:=L (a (k 798) z1) v9
def cE:=L z0 v16
def dQ:=L (s lh (m 20 l3)) (m 2 v9)
def el:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def em:=L (s lh (m 20 l9)) (m 2 v9)
def en:=L l3 z0
def eo:=L (s (s (a jZ (m 35 v6)) (k 25)) (m 21 v0)) v9
def co:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def fx:=L (k 2) l9
def ep:=L (m 8 (k 256)) jW
def bQ:=E v11 l0
def iT:=L jW (m 9 (k 256))
def iU:=E jW (m 10 (k 256))
def cf:=L (m 11 (k 256)) jW
def h4:=L lb (m 2 (k 170))
def iW:=L lg (m 4 (k 42))
def iX:=L v9 (k 146)
def dR:=L (m 2 (a (k 170) z1)) lb
def iY:=L (a (k 146) z1) v9
def iZ:=L v3 (k 362)
def j0:=L (a (k 362) z1) v3
def j1:=L lb (m 2 (k 171))
def j2:=L v10 (k 180)
def j3:=L (a (k 180) z1) v10
def j4:=L (m 2 (a (k 171) z1)) lb
def j5:=L (a (k 373) z1) v9
def j6:=L jW (m 15 (k 256))
def j7:=E jW (m 16 (k 256))
def j8:=L (m 17 (k 256)) jW
def dS:=L (m 4 (s (s (a v16 lm) v7) v4)) v17
def j9:=L v17 (k 256)
def ja:=L v17 l0
def jb:=L v17 l2
def h5:=L (s v17 (k 256)) v13
def h6:=L (s v17 l0) v14
def jc:=L (a la (m 2 v17)) v15
def t:Int:=2328710704
def w:Int:=2932779628
def x:Int:=3987220612
def y:Int:=3201920912
def b1:Int:=120
def b2:Int:=11961661836
def b3:Int:=6986132112
def b4:Int:=8798338884
def b9:Int:=9605762736
def bc:Int:=30020130460
def bf:Int:=25597933580
def bh:=-17494057631
def bl:Int:=4422196880
def bo:Int:=1501006512
def bq:Int:=9006039072
def bu:Int:=13266590640
def bv:Int:=19959740680
def bw:Int:=3002013024
def bA:Int:=180120782760
def bE:Int:=53640707628
def bM:Int:=4503019536
def bN:Int:=19991948456
def bT:Int:=15010065120
def bU:Int:=1896463804
def bV:Int:=2527892807
def bW:Int:=30020130680
def bX:Int:=64989936040
def bY:Int:=90060391380
def ca:Int:=1105549220
def cb:Int:=12000000174
def cc:Int:=7451977533
def cd:Int:=7511981717
def cj:Int:=2483992511
def ck:Int:=40016104688
def cl:Int:=750503256
def cm:Int:=76793800740
def cp:Int:=60040260920
def cq:Int:=80000001160
def ct:Int:=1000671008
def cu:Int:=13972264224
def cv:Int:=159999988000
def cw:Int:=17596677768
def cx:Int:=19211525472
def cy:Int:=23923323672
def cz:Int:=48984768720
def cA:Int:=49979870920
def cH:Int:=1164355352
def cI:Int:=1466389814
def cJ:Int:=153587601480
def cK:Int:=1600960456
def cL:Int:=20024171112
def cM:Int:=2004025990
def cN:Int:=20958396336
def cO:Int:=26395016652
def cP:Int:=28817288208
def cQ:Int:=3316647660
def cR:Int:=3493066056
def cS:Int:=35884985508
def cT:Int:=4399169442
def cU:Int:=5002013086
def cV:Int:=54431746036
def cW:Int:=5980830918
def d7:=-3201920912
def d8:=-32490702881
def d9:Int:=1006038956
def da:Int:=11643553520
def db:Int:=14663898140
def dc:Int:=180120781800
def dd:Int:=1993610306
def de:Int:=19936103060
def df:Int:=200080523440
def dg:Int:=251509739
def dh:Int:=344909420880
def di:Int:=34930660560
def dj:Int:=389939616240
def dk:Int:=43991694420
def dl:Int:=4657421408
def dm:Int:=4802881368
def dn:Int:=48028813680
def dp:Int:=50020130860
def dq:Int:=582177676
def dr:Int:=5865559256
def ds:Int:=59808309180
def dt:Int:=6000000087
def du:Int:=6633295320
def dv:Int:=7010065004
def dw:Int:=733194907
def dx:Int:=7424209904
def dy:Int:=7974441224
def dz:Int:=800480228
def dA:Int:=854849038860
def dB:Int:=996805153
def dU:=-40016104688
def dV:Int:=127989667900
def dW:Int:=150100652300
def dX:Int:=1752516251
def dY:Int:=2211098440
def dZ:Int:=22515097680
def e0:Int:=26533181280
def e1:Int:=27215873018
def e2:Int:=360241565520
def e3:Int:=52482172893
def e4:Int:=55983896968
def e5:Int:=7505033000
def et:=-152416323899
def eu:=-227360539445
def ev:=-52482172893
def ew:=-87470288155
def ey:=-94944215836
def ez:Int:=10006710080
def eA:Int:=10012085556
def eB:Int:=101626049624
def eC:Int:=110020131400
def eD:Int:=120080521840
def eE:Int:=1439999892000
def eF:Int:=15010063730
def eG:Int:=16009604560
def eH:Int:=166663450224
def eI:Int:=174248985236
def eJ:Int:=183254978788
def eK:Int:=18670901828
def eL:Int:=20008044744
def eM:Int:=20008052344
def eN:Int:=20362469613
def eO:Int:=221284505844
def eP:Int:=23620591708
def eQ:Int:=245110718360
def eR:Int:=250167752
def eS:Int:=2750503285
def eT:Int:=276158455696
def eU:Int:=30004026572
def eV:Int:=39799771920
def eW:Int:=39919436720
def eX:Int:=40016089488
def eY:Int:=41312724624
def eZ:Int:=46135676228
def f0:Int:=479999964000
def f1:Int:=5352404493
def f2:Int:=540362348280
def f3:Int:=60008053144
def f4:Int:=6399538532
def f5:Int:=6403841824
def f6:Int:=669859101080
def f7:Int:=690301958400
def f8:Int:=701284469844
def f9:Int:=74996644960
def fa:Int:=76339150132
def fb:Int:=8074100087
def fc:Int:=81288825252
def fd:Int:=8664192908
def fe:Int:=8844393760
def ff:Int:=90060390900
def fg:Int:=90060392040
def fh:Int:=959999928000
def fi:Int:=9657660627
def fG:=-192434633941
def fH:=-34988115262
def fI:=-59583092173
def fJ:=-7451977533
def fK:=-9605762736
def fL:Int:=1104949674110
def fM:Int:=116158454256
def fN:Int:=116352988216
def fO:Int:=1167052358148
def fP:Int:=1200000021360
def fQ:Int:=122105939933
def fR:Int:=125030196740
def fS:Int:=128158909102
def fT:Int:=129979872300
def fU:Int:=142472240960
def fV:Int:=145912057764
def fW:Int:=1505087257200
def fX:Int:=156077935616
def fY:Int:=158731468520
def fZ:Int:=163295283708
def g0:Int:=200080522480
def g1:Int:=214958357316
def g2:Int:=2160000037920
def g3:Int:=223174500948
def g4:Int:=230381402220
def g5:Int:=2359936296060
def g6:Int:=240000000000
def g7:Int:=240264848890
def g8:Int:=268203538140
def g9:Int:=270181174140
def ga:Int:=272947533852
def gb:Int:=279919441520
def gc:Int:=281577269380
def gd:Int:=330060394200
def gf:Int:=330221435060
def gg:Int:=348938475000
def gh:Int:=363375806188
def gi:Int:=380201305240
def gj:Int:=381965025468
def gk:Int:=382022270498
def gl:Int:=383969003700
def gm:Int:=400161001280
def gn:Int:=439979869615
def go:Int:=450301956900
def gp:Int:=450301960200
def gq:Int:=465161786544
def gr:Int:=516319497616
def gs:Int:=545017588548
def gu:Int:=578034902532
def gv:Int:=650521416492
def gw:Int:=654647713910
def gx:Int:=654969804350
def gy:Int:=900603913800
def gz:Int:=960000016560
@[reducible] def c0:List FQ.C:=[p [gA,e6] [1,1],p [e6,gA] [1,1],p [i9,iK] [1,1]]
@[reducible] def c1:List FQ.C:=[p [er,fy,jx] [4,1,1],p [er,fy,jB] [4,1,1],p [er,fy,jI] [4,1,1],p [f,hg,hq] [2,1,1],p [f,hB,gC] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [hR,hW] [1,1],p [i1,i2] [1,1],p [gP,gQ] [1,1],p [gQ,gP] [1,1],p [cr,ia,gC,ib] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [er,ic,ie,ii,il,iq] [8,-4,1,4,4,8]]
@[reducible] def c4:List FQ.C:=[p [cr,iy,iF,iL,iP,iS,iV] [10,12,-6,1,-6,2,10],p [f,d6,b7,dT,jd,je,jf] [3,2,3,4,1,1,6],p [cr,W,cF,dT,jg,jh,ji] [5,3,3,4,1,6,3],p [cr,W,jj,jk,jl,h7] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [f,jm,dT,jn,jo,jp,jq,jr] [3,3,4,3,1,2,3,8],p [f,d6,b7,dT,js,jt,ju,jv] [3,3,5,6,1,-1,1,9],p [cr,jw,dT,jy,jz,h8,be,h7] [3,1,2,-1,1,3,-5,-1]]
@[reducible] def c6:List FQ.C:=[p [f,W,cF,cG,fz,fA,fB,jA,fC] [1,51,43,2,2,1,4,-1,1],p [f,W,cF,cG,fz,fA,fB,jC,fC] [1,51,43,2,2,1,4,-1,1],p [f,W,cF,cG,fz,fA,fB,jD,fC] [1,51,43,2,2,1,4,1,1],p [f,d6,b7,cG,fD,es,h9,fE,jE] [14,6,1,2,2,2,5,-1,1],p [f,d6,b7,cG,fD,es,h9,fE,jF] [14,6,1,2,2,2,5,-1,1],p [f,d6,b7,cG,fD,es,fE,jG,jH] [56,24,4,8,8,8,-4,-1,20],p [f,d6,jJ,jK,jL,ha,jM,jN] [12,8,4,4,12,8,-3,12],p [hb,hc,hd,fF,he,hf,jO,jP,o] [3,3,1,10,1,5,3,28,98],p [hb,hc,hd,fF,he,hf,jQ,jR,o] [5,5,11,54,-10,27,28,5,210],p [jS,jT,jU,hh,hi,hj,hk,hl] [12,36,24,-9,4,4,28,36]]
@[reducible] def c7:List FQ.C:=[p [cr,W,cF,cG,J,hm,hn,ho,hp,hr] [10,14,6,6,2,2,12,-6,1,10],p [f,W,b7,hs,es,ht,hu,hv,hw,hx] [14,6,2,2,12,6,-6,1,16,6],p [f,W,hy,hz,hA,hC,hD,hE,gB,hF] [56,8,8,8,24,-4,-1,4,20,24],p [f,hG,hH,hI,hJ,fF,hK,hL,gD,hM] [3,1,3,1,4,4,-1,2,4,1],p [cr,W,cF,gE,ha,hN,gF,gG,h8,hO] [20,42,42,25,50,-10,15,1,5,2],p [cr,W,cF,gE,hP,hQ,gF,gG,hS,hT] [20,42,42,25,50,10,15,1,5,2]]
@[reducible] def c8:List FQ.C:=[p [f,W,gH,gI,gJ,gK,gL,gM,hU,hV,cg,hX] [21,6,21,55,180,140,-30,3,49,3,19,12],p [f,W,gH,gI,gJ,hY,gK,gL,gM,hZ,i0,gD] [292,80,292,92,316,80,584,-139,8,8,32,236]]
@[reducible] def c9:List FQ.C:=[p [c,b,f,fj,g,b0,z,br,fk,bx,U,gN,h,bg,bZ] [1,dz,13607938809,400,10,cl,ca,eF,1500,eF,4989934770,-2483992111,dB,dw,dq],p [c,b,f,fj,b0,z,br,fk,bx,U,gN,h,bg,b8,bO] [1,dz,13607938809,400,cl,ca,eF,1500,eF,4989934770,-2483992111,dB,dw,10,dq],p [c,b,d,f,g,b0,j,bJ,fl,b5,fm,fo,gO,N,A] [12,b9,b2,g3,b1,bq,bu,fU,11115360520,g6,48763861520,bA,52548023667,b4,b3],p [c,b,d,e,f,b0,j,bJ,fl,b5,fm,fo,gO,b8,bO] [12,b9,b2,b4,g3,bq,bu,fU,11115360520,g6,48763861520,bA,52548023667,b1,b3],p [c,b,d,e,f,g,b0,j,bJ,fl,b5,fm,fo,i3,i4] [12,b9,b2,b4,g3,b1,bq,bu,fU,11115360520,g6,48763861520,bA,45561891555,b3]]
@[reducible] def c10:List FQ.C:=[p [c,b,d,e,q,J,g,bx,U,dC,bF,l,cn,B,i5,i6] [1,dz,dB,dw,3752514780,1856052531,10,5648980139,14351018361,3752516280,32765980846,-9276505997,cl,dq,bU,4601901237],p [c,b,d,e,q,g,dD,br,dE,fk,bx,U,l,cn,B,i7] [1,dz,dB,dw,3768402089,10,474115951,5653298549,1856052476,2840377351,4745477975,14326494287,-1099085431,276387305,dq,12936070595],p [c,b,d,e,q,b7,M,J,fp,g,dD,bx,U,l,B,i8] [4,y,x,w,4583843572,77818471892,74654798796,22434275244,bw,40,bw,bf,e4,-8488018559,t,bl],p [c,b,d,e,q,b7,M,J,fp,dD,bx,U,l,cn,b8,bO] [4,y,x,w,60966853792,147468072752,40382772976,5851036944,dx,bU,24492384360,109050259528,-17332412319,ca,40,t],p [c,b,d,e,q,b7,M,g,dE,bx,U,dC,l,bd,cn,B] [12,b9,b2,b4,fY,gq,eH,b1,33166477920,23727436200,gg,11863717440,fI,bU,cQ,b3],p [c,b,d,e,q,b7,M,dE,bx,U,dC,l,bd,cn,b8,bO] [12,b9,b2,b4,fY,gq,eH,33166477920,23727436200,gg,11863717440,fI,bU,cQ,b1,b3],p [c,b,d,e,M,J,g,ba,j,b5,l,bd,r,cs,o,B] [4,y,x,w,fd,bW,40,bX,bc,f9,d8,ct,bf,cq,fa,t],p [c,b,d,e,M,J,ba,j,b5,l,bd,r,cs,o,b8,bO] [4,y,x,w,fd,bW,bX,bc,f9,d8,ct,bf,cq,fa,40,t],p [c,b,d,e,M,g,z,bx,l,bd,cs,be,bi,bj,bk,B] [4,y,x,w,eK,40,bl,bc,d8,ct,cq,fc,bX,44976514500,fT,t],p [c,b,d,e,M,z,bx,l,bd,cs,be,bi,bj,bk,b8,bO] [4,y,x,w,eK,bl,bc,d8,ct,cq,fc,bX,44976514500,fT,40,t],p [c,b,d,e,q,J,g,j,b5,U,l,r,cX,e7,B,bR] [12,b9,b2,b4,91165845268,193036572642,b1,bY,47241140456,261409607132,ev,cm,34325393534,bM,b3,113680982428],p [c,b,d,e,q,b7,J,g,ba,j,b5,U,l,r,B,e8] [4,y,x,w,158711164628,83660852188,440,40,bT,bc,bE,eC,bh,bf,t,bo],p [c,b,d,e,q,g,ba,z,br,b5,bx,U,bF,l,B,cY] [4,y,x,w,71850543174,40,bT,bl,440,bE,bW,23159509506,26820361414,bh,t,bo],p [c,b,d,e,q,J,g,j,b5,U,bF,l,r,cX,B,cZ] [4,y,x,w,101870673414,e5,40,bc,bE,53179640186,11810295854,bh,bf,dZ,t,bo],p [c,b,d,e,q,g,ba,z,br,b5,bx,U,bF,l,B,e9] [4,y,x,w,76853898214,40,ez,bl,440,bE,bW,23159509506,26820361414,bh,t,eR],p [c,b,d,e,q,g,ba,z,br,b5,bx,U,bF,l,B,gR] [4,y,x,w,76853898214,40,5003355040,bl,440,bE,bW,23159509506,36827071494,bh,t,125083876]]
@[reducible] def c11:List FQ.C:=[p [c,b,d,e,q,ba,j,b5,bx,U,bF,l,r,e7,b8,bO] [4,y,x,w,49335445494,bT,30020130020,bE,440,68189704866,41830426534,bh,25597933140,bo,40,t],p [c,b,d,e,J,g,bm,j,U,l,r,bG,o,B,d0,bR] [40,32019209120,39872206120,29327796280,916311148585,400,156503008375,300201304600,327588463840,-174940576310,255979335800,fi,0xf4e8665a84,23287107040,f1,343253863740],p [c,b,d,e,M,g,ba,bm,j,b5,bF,l,r,o,B,e8] [4,y,x,w,48691033668,40,bT,440,bc,4949673960,eC,bh,bf,136379410612,t,bo],p [c,b,d,e,q,M,J,g,ba,j,U,l,r,o,B,cY] [4,y,x,w,15010066280,bE,bW,40,bT,bc,cA,bh,bf,f4,t,bo],p [c,b,d,e,q,M,J,g,j,U,l,r,bG,o,B,cZ] [4,y,x,w,11257550000,38630642508,45030195800,40,bc,cA,bh,bf,cl,21409603652,t,cl],p [c,b,d,e,q,M,J,g,ba,j,U,l,r,o,B,e9] [4,y,x,w,20013421320,bE,bW,40,ez,bc,cA,bh,bf,f4,t,eR],p [c,b,d,e,q,b7,M,J,g,ba,j,U,l,r,B,gR] [4,y,x,w,30020131400,13613881628,bE,bW,40,5003355040,bc,59986581000,bh,bf,t,125083876],p [c,b,d,e,J,g,bm,j,U,l,r,bG,o,B,d1,bR] [40,32019209120,39872206120,29327796280,702214968865,400,477647277955,300201304600,113492284120,-174940576310,255979335800,fi,1373015311760,23287107040,f1,343253863740],p [c,b,d,e,q,b7,M,J,g,ba,j,U,l,r,B,e8] [4,y,x,w,105070457000,83660852188,bE,440,40,bT,bc,eC,bh,bf,t,bo],p [c,b,d,e,q,J,g,ba,j,b5,U,l,r,o,B,cY] [4,y,x,w,68650773908,bW,40,bT,bc,bE,cA,bh,bf,f4,t,bo],p [c,b,d,e,M,J,g,j,U,bF,l,r,bG,o,B,cZ] [4,y,x,w,38630642508,45030195800,40,bc,38722320920,11257550000,bh,bf,cl,43924703652,t,cl],p [c,b,d,e,q,J,g,ba,j,b5,U,l,r,o,B,e9] [4,y,x,w,73654128948,bW,40,ez,bc,bE,cA,bh,bf,f4,t,eR],p [c,b,d,e,q,M,J,g,j,U,l,r,bG,o,B,d2] [4,y,x,w,11257550000,38630642508,45030195800,40,bc,cA,bh,bf,cl,21409603652,t,cl],p [c,b,d,e,J,g,bm,j,U,l,r,bG,o,B,d3,bR] [260,208124859280,259169339780,190630675820,4443968196530,2600,3171612362870,1951308479900,630651756920,-1137113746015,1663865682700,65450996322,9138695706160,151366195760,f1,2177626069380],p [c,b,d,e,J,g,bm,j,U,l,r,bG,o,B,d4,bR] [560,448268927680,558210885680,410589147920,9563389339460,5600,6740585936300,4202818264400,1588891977680,-2449168068340,3583710701200,fV,19222214364640,326019498560,f1,4591457912640],p [c,b,d,e,J,ba,bm,j,b5,l,bd,r,bG,o,b8,bO] [36,cP,cS,cO,fS,dh,gk,g9,ga,et,d9,g4,cb,fO,360,cN]]
@[reducible] def c12:List FQ.C:=[p [c,b,d,e,f,g,z,l,bG,be,bi,V,bj,bk,B,d0] [8,f5,dy,dr,32758846384,80,fe,fH,eS,325030170780,85030195940,eD,133671996625,280080524160,dl,dg],p [c,b,d,e,f,g,z,l,bG,be,bi,V,bj,bk,B,d1] [4,y,x,w,11349228412,40,bl,bh,1249496773,cv,40000000580,cp,66207223965,135010067300,t,dg],p [c,b,d,e,f,g,z,l,bG,be,bi,V,bj,bk,B,d2] [8,f5,dy,dr,22698456824,80,fe,fH,eS,319999976000,74969806380,eD,133671996625,264989939820,dl,dg],p [c,b,d,e,f,g,z,l,bG,be,bi,V,bj,bk,B,d3] [24,cx,cy,cw,63065175692,240,e0,-104964345786,7496980638,fh,234969808700,e2,392213149010,800000014240,cu,dg],p [c,b,d,e,f,g,z,l,bG,be,bi,V,bj,bk,B,d4] [56,44826892768,55821088568,41058914792,158889197768,560,61910756320,-244916806834,17995974300,2239999832000,549939618560,840563652880,929416232900,1880080552640,32601949856,dg],p [c,b,d,e,f,z,l,bd,bG,be,bi,V,bj,bk,b8,bO] [36,cP,cS,cO,71961887028,eV,et,d9,cb,eE,dh,f2,gx,fP,360,cN],p [c,b,d,e,q,b7,J,g,j,b5,U,l,r,cX,ea,B] [4,y,x,w,eZ,eP,e5,40,bc,bE,bX,bh,bf,dZ,bo,t],p [c,b,d,e,q,b7,J,j,b5,U,l,r,cX,ea,b8,bO] [4,y,x,w,eZ,eP,e5,bc,bE,bX,bh,bf,dZ,bo,40,t],p [c,b,d,e,q,J,g,j,U,l,r,bH,o,B,d0,bR] [80,64038418240,79744412240,58655592560,507895136545,2145628313920,800,600402609200,0xf27d3ecab8,-349881152620,511958671600,fi,1524282446740,46574214080,eN,976237546290],p [c,b,d,e,J,g,ba,bm,j,b5,l,r,o,B,gS,cY] [4,y,x,w,48691033668,40,40000000580,6319032472,bc,28650772168,bh,bf,131349215832,t,1249496773,dg],p [c,b,d,e,q,b7,M,J,g,j,U,l,r,bH,B,cZ] [44,35221130032,43859426732,32260575908,412776803560,124735922708,gs,330221437480,440,gf,f6,fG,gc,bM,25615817744,12008052096],p [c,b,d,e,J,g,bm,j,U,l,r,bH,o,B,d1,bR] [80,64038418240,79744412240,58655592560,1839024665945,800,713853040235,600402609200,226984568240,-349881152620,511958671600,fi,2746030623520,46574214080,eN,976237546290],p [c,b,d,e,M,J,g,ba,j,b5,bF,l,r,o,B,e8] [4,y,x,w,48691033228,440,40,bT,bc,4949674400,eC,bh,bf,136379410612,t,bo],p [c,b,d,e,M,J,g,ba,j,b5,bF,l,r,o,B,cY] [4,y,x,w,18670902988,bW,40,bT,bc,34969804640,cA,bh,bf,106359280372,t,bo],p [c,b,d,e,M,J,g,bm,j,bF,l,r,bH,o,B,cZ] [44,35221130032,43859426732,32260575908,gs,73139139960,440,257082297520,gf,f6,fG,gc,bM,1214982279452,25615817744,12008052096],p [c,b,d,e,M,J,g,ba,bm,j,bF,l,r,o,B,e9] [4,y,x,w,bE,53681080,40,ez,29966449600,bc,cA,bh,bf,106359280372,t,eR]]
@[reducible] def c13:List FQ.C:=[p [c,b,d,e,M,J,g,bm,j,bF,l,r,bH,o,B,d2] [44,35221130032,43859426732,32260575908,gs,73139139960,440,257082297520,gf,f6,fG,gc,bM,1214982279452,25615817744,12008052096],p [c,b,d,e,J,g,bm,j,U,l,r,bH,o,B,d3,bR] [500,400240114000,498402576500,366597453500,0xa3ecbf98b02,5000,4588846936550,3752516307500,0xeb7c62b908,-2186757203875,3199741697500,65450996322,17977190181520,291088838000,eN,6050578490280],p [c,b,d,e,M,g,ba,bm,j,bF,l,r,o,B,gS,cY] [4,y,x,w,48691033668,40,19959739080,34969804640,bc,40080523000,bh,bf,111308954332,t,247483698,1253522814],p [c,b,d,e,J,g,bm,j,U,l,r,bH,o,B,d4,bR] [1040,832499437120,0xf15ec92610,762522703280,23805508309220,10400,8974652478860,7805233919600,2950799387120,-4548454984060,6655462730800,fV,35698398105760,605464783040,eN,0xb5b76d20848],p [c,b,d,e,M,ba,bm,j,b5,l,bd,r,bH,o,b8,bO] [60,dn,ds,dk,g7,dA,gp,go,gw,eu,dv,gl,cb,fW,600,di],p [c,b,d,e,f,g,z,l,bH,be,bi,V,bj,bk,B,d0] [12,b9,b2,b4,104148335276,b1,bu,ev,eS,515050289020,237565425310,bA,138621671025,530140917640,b3,dX],p [c,b,d,e,f,g,z,l,bH,be,bi,V,bj,bk,B,d1] [8,f5,dy,dr,22698456824,80,fe,fH,1249496773,319999976000,117484904350,eD,101177028605,295010070060,dl,dX],p [c,b,d,e,f,g,z,l,bH,be,bi,V,bj,bk,B,d2] [12,b9,b2,b4,34047685236,b1,bu,ev,eS,f0,167464775270,bA,138621671025,424989942580,b3,dX],p [c,b,d,e,f,g,z,l,bH,be,bi,V,bj,bk,B,d3] [48,38423050944,47846647344,35193355536,101140415924,480,53066362560,-209928691572,7496980638,1919999856000,f6,720483131040,572011846610,1699959770320,27944528448,dX],p [c,b,d,e,f,g,z,l,bH,be,bi,V,bj,bk,B,d4] [104,83249943712,103667735912,76252270328,295079938712,1040,114977118880,-454845498406,17995974300,4159999688000,1509778594040,1561046783920,1289013628100,3800080585760,60546478304,dX],p [c,b,d,e,M,z,l,bd,bH,be,bi,V,bj,bk,b8,bO] [60,dn,ds,dk,40063523940,66332953200,eu,dv,cb,g5,dA,gy,fL,g2,600,di],p [c,b,d,e,q,J,g,j,U,l,r,bK,o,B,d0,bR] [20,eG,de,db,58565354695,600791482660,200,dW,228178636100,ew,dV,3219220209,429358914820,da,4285812351,g8],p [c,b,d,e,q,b7,M,J,g,j,U,l,r,bK,B,cZ] [20,eG,de,db,198883368640,118102958540,g8,150100653400,200,dW,324949680200,ew,dV,2251509768,da,5253522792],p [c,b,d,e,J,g,bm,j,U,l,r,bK,o,B,d1,bR] [20,eG,de,db,487924343315,200,198583386365,dW,56746142060,ew,dV,3219220209,686507655880,da,4285812351,g8],p [c,b,d,e,M,J,g,j,b5,bF,l,r,bK,o,B,d2] [20,eG,de,db,142137226580,150100653400,200,dW,126066311560,324949680200,ew,dV,2251509768,531796401860,da,5253522792],p [c,b,d,e,J,g,bm,j,U,l,r,bK,o,B,d3,bR] [380,304182486640,378785958140,278614064660,9163417214210,3800,3880229649710,2851912393700,821027958080,-1661935474945,2431803690100,65450996322,0xc54b45f8060,221227516880,12857437053,5095867224660]]
@[reducible] def c14:List FQ.C:=[p [c,b,d,e,J,g,bm,j,U,l,r,bK,o,B,d4,bR] [800,640384182400,797444122400,586555925600,19602689979620,8000,7857619207580,6004026092000,2269845682400,-3498811526200,5119586716000,fV,27460306235200,465742140800,12857437053,0x9c1d7109260],p [c,b,d,e,J,ba,bm,j,b5,l,bd,r,bK,o,b8,bO] [24,cx,cy,cw,fQ,dj,58014844147,bA,gj,ey,cM,cJ,dt,gu,240,cu],p [c,b,d,e,f,g,z,l,bK,be,bi,V,bj,bk,B,d0] [4,y,x,w,27381436332,40,bl,bh,1100201314,168016091960,81022143960,cp,54458733530,184048314640,t,400805198],p [c,b,d,e,f,g,z,l,bK,be,bi,V,bj,bk,B,d1] [12,b9,b2,b4,34047685236,b1,bu,ev,2498993546,f0,194969808120,bA,167384252570,480000008280,b3,cM],p [c,b,d,e,f,g,z,l,bK,be,bi,V,bj,bk,B,d2] [4,y,x,w,11349228412,40,bl,bh,1100201314,cv,bX,cp,54458733530,160000002760,t,400805198],p [c,b,d,e,f,g,z,l,bK,be,bi,V,bj,bk,B,d3] [36,cP,cS,cO,82102795808,360,eV,-157446518679,7496980638,eE,564869164460,f2,482112497810,1399919505040,cN,1002012995],p [c,b,d,e,f,g,z,l,bK,be,bi,V,bj,bk,B,d4] [16,12807683648,15948882448,11731118512,45396913648,160,17688787520,-69976230524,3599194860,639999952000,259959744160,240161043680,221842986100,640000011040,9314842816,200402599],p [c,b,d,e,f,z,l,bd,bK,be,bi,V,bj,bk,b8,bO] [24,cx,cy,cw,7974590772,e0,ey,cM,dt,fh,dj,e2,gn,gz,240,cu],p [c,b,d,e,q,b7,M,J,fp,g,dD,bx,U,bP,cn,bp] [4,y,x,w,60966853792,147468072752,40382772976,5851036944,dx,40,bU,24492384360,109050259528,-17332412319,ca,t],p [c,b,d,e,q,b7,M,g,dE,bx,U,dC,bP,bd,cn,bp] [12,b9,b2,b4,fY,gq,eH,b1,33166477920,23727436200,gg,11863717440,fI,bU,cQ,b3],p [c,b,d,e,M,J,g,ba,j,b5,bP,bd,r,cs,o,bp] [4,y,x,w,fd,bW,40,bX,bc,f9,d8,ct,bf,cq,fa,t],p [c,b,d,e,M,g,z,bx,bP,bd,cs,be,bi,bj,bk,bp] [4,y,x,w,eK,40,bl,bc,d8,ct,cq,fc,bX,44976514500,fT,t],p [c,b,d,e,q,g,ba,j,b5,bx,U,bF,bP,r,e7,bp] [4,y,x,w,49335445494,40,bT,30020130020,bE,440,68189704866,41830426534,bh,25597933140,bo,t],p [c,b,d,e,J,g,ba,bm,j,b5,bP,bd,r,bG,o,bp] [36,cP,cS,cO,fS,360,dh,gk,g9,ga,et,d9,g4,cb,fO,cN],p [c,b,d,e,f,g,z,bP,bd,bG,be,bi,V,bj,bk,bp] [36,cP,cS,cO,71961887028,360,eV,et,d9,cb,eE,dh,f2,gx,fP,cN],p [c,b,d,e,q,b7,J,g,j,b5,U,bP,r,cX,ea,bp] [4,y,x,w,eZ,eP,e5,40,bc,bE,bX,bh,bf,dZ,bo,t]]
@[reducible] def c15:List FQ.C:=[p [c,b,d,e,M,g,ba,bm,j,b5,bP,bd,r,bH,o,bp] [60,dn,ds,dk,g7,600,dA,gp,go,gw,eu,dv,gl,cb,fW,di],p [c,b,d,e,M,g,z,bP,bd,bH,be,bi,V,bj,bk,bp] [60,dn,ds,dk,40063523940,600,66332953200,eu,dv,cb,g5,dA,gy,fL,g2,di],p [c,b,d,e,J,g,ba,bm,j,b5,bP,bd,r,bK,o,bp] [24,cx,cy,cw,fQ,240,dj,58014844147,bA,gj,ey,cM,cJ,dt,gu,cu],p [c,b,d,e,f,g,z,bP,bd,bK,be,bi,V,bj,bk,bp] [24,cx,cy,cw,7974590772,240,e0,ey,cM,dt,fh,dj,e2,gn,gz,cu],p [c,b,d,e,M,J,g,dD,dE,b5,bx,U,bF,bS,cn,bp] [4,y,x,w,23903485440,16987351800,40,bU,dx,16479287536,13356069504,42740433056,66309826472,17332412319,ca,t],p [c,b,d,e,q,b7,M,J,g,bx,U,dC,bS,bd,cn,bp] [12,b9,b2,b4,142148229560,398828830704,eH,16583238960,b1,73477153080,282605519160,45030195360,59583092173,bU,cQ,b3],p [c,b,d,e,M,J,g,ba,j,b5,bS,bd,r,cs,o,bp] [4,y,x,w,fd,bW,40,bX,bc,f9,32490702881,ct,bf,cq,fa,t],p [c,b,d,e,M,g,z,br,bx,bS,bd,cs,bi,bj,bk,bp] [4,y,x,w,eK,40,bl,fc,70664543086,32490702881,ct,cq,bX,4332101874,89335459674,t],p [c,b,d,e,q,g,ba,j,b5,bx,U,bF,bS,r,e7,bp] [4,y,x,w,49335445494,40,bT,30020130020,bE,440,68189704866,41830426534,17494057631,25597933140,bo,t],p [c,b,d,e,J,g,ba,bm,j,b5,bS,bd,r,bG,o,bp] [36,cP,cS,cO,fS,360,dh,gk,g9,ga,152416323899,d9,g4,cb,fO,cN],p [c,b,d,e,f,g,z,bS,bd,bG,be,bi,V,bj,bk,bp] [36,cP,cS,cO,71961887028,360,eV,152416323899,d9,cb,eE,dh,f2,gx,fP,cN],p [c,b,d,e,q,b7,J,g,j,b5,U,bS,r,cX,ea,bp] [4,y,x,w,eZ,eP,e5,40,bc,bE,bX,17494057631,bf,dZ,bo,t],p [c,b,d,e,M,g,ba,bm,j,b5,bS,bd,r,bH,o,bp] [60,dn,ds,dk,g7,600,dA,gp,go,gw,227360539445,dv,gl,cb,fW,di],p [c,b,d,e,M,g,z,bS,bd,bH,be,bi,V,bj,bk,bp] [60,dn,ds,dk,40063523940,600,66332953200,227360539445,dv,cb,g5,dA,gy,fL,g2,di],p [c,b,d,e,J,g,ba,bm,j,b5,bS,bd,r,bK,o,bp] [24,cx,cy,cw,fQ,240,dj,58014844147,bA,gj,94944215836,cM,cJ,dt,gu,cu],p [c,b,d,e,f,g,z,bS,bd,bK,be,bi,V,bj,bk,bp] [24,cx,cy,cw,7974590772,240,e0,94944215836,cM,dt,fh,dj,e2,gn,gz,cu]]
@[reducible] def c16:List FQ.C:=[p [i,N,A,f,M,fj,W,bb,h,b0,z,bJ,ch,b8,D,dF,gT] [1,dB,dw,22701647074,9270938800,4458239305,177231955,177231955,10,cl,ca,15010065230,dz,21495203410,15010065150,15187297185,dq],p [i,N,f,M,W,bb,h,b0,z,bJ,ch,b8,D,l,dF,bZ,bz] [12,b2,eJ,eW,bv,bv,b1,bq,bu,bA,b9,293608355360,dc,bV,df,b4,b3],p [i,N,A,f,M,W,bb,h,b0,z,bJ,D,l,dF,eb,bL,bz] [12,b2,b4,eJ,eW,bv,bv,b1,bq,bu,bA,dc,bV,df,293608355360,fK,b3],p [i,N,A,f,M,W,bb,h,b0,z,bJ,D,l,dF,dG,dH,bz] [12,b2,b4,eJ,eW,bv,bv,b1,bq,bu,bA,dc,bV,df,-290406434448,y,b3],p [i,N,A,f,M,W,bb,h,b0,z,bJ,D,l,dF,fq,fr,bz] [12,b2,b4,eJ,eW,bv,bv,b1,bq,bu,bA,dc,bV,df,284002592624,b9,b3],p [i,A,f,W,bb,h,b0,j,bJ,ch,b8,D,ec,ed,bP,bg,bz] [12,b4,409868683508,bv,bv,b1,bq,bu,cJ,b9,27075213920,246573399800,133627905440,66452618000,bV,b2,b3],p [i,b,q,f,W,bb,h,b0,j,gU,D,ci,fs,b6,ig,ih,gV] [6,dm,13266612960,120044519424,cc,cc,60,bM,du,38396900370,76793777940,bV,61643361350,58079227128,cW,cT,cR],p [i,b,N,A,f,W,bb,h,b0,z,b6,dI,cB,ij,o,V,ik] [12,b9,b2,b4,fZ,bv,bv,b1,bq,bu,fM,bV,b3,gi,gm,bA,dc],p [i,b,N,A,q,f,W,bb,h,b0,z,b6,dI,cB,o,V,gW] [12,b9,b2,b4,gi,fZ,bv,bv,b1,bq,bu,fM,bV,b3,gm,bA,df],p [i,b,N,q,f,W,bb,h,b0,b6,cC,bZ,ce,ft,V,o,fu] [12,b9,b2,gi,fZ,bv,bv,b1,bq,fM,bV,b4,b3,df,bA,gm,bu]]
@[reducible] def c17:List FQ.C:=[p [i,N,A,q,f,W,bb,h,b0,z,br,bn,ch,b8,D,im,dJ,gT] [4,x,w,cL,cV,bN,bN,40,bw,bl,f3,ck,y,44514645536,eX,5183271013,ck,t],p [i,N,q,f,W,bb,h,b0,z,br,bn,ch,b8,D,l,dJ,bZ,bz] [4,x,cL,cV,bN,bN,40,bw,bl,f3,ck,y,44514645536,eX,cd,ck,w,t],p [i,N,A,q,f,W,bb,h,b0,z,br,bn,D,l,dJ,eb,bL,bz] [4,x,w,cL,cV,bN,bN,40,bw,bl,f3,ck,eX,cd,ck,44514645536,d7,t],p [i,N,A,q,f,W,bb,h,b0,z,br,bn,D,l,dJ,dG,dH,bz] [12,b2,b4,60072513336,163295238108,59975845368,59975845368,b1,bq,bu,180024159432,120048314064,120048268464,22535945151,120048314064,-130342015696,y,b3],p [i,N,A,q,f,W,bb,h,b0,z,br,bn,D,l,dJ,fq,fr,bz] [4,x,w,cL,cV,bN,bN,40,bw,bl,f3,ck,eX,cd,ck,eY,y,t],p [i,N,A,f,M,h,bs,j,bJ,bn,ch,D,ec,ed,fv,bS,bz] [4,x,w,96137245060,39251228280,40,bw,bl,42189828088,bw,y,75556918608,35517563840,12514644984,e4,8488018559,t],p [i,N,A,f,M,h,bs,j,bJ,bn,ch,D,ec,ed,fv,io,bz] [4,x,w,96137245060,39251228280,40,bw,bl,42189828088,bw,y,75556918608,35517563840,12514644984,e4,8488018559,t],p [i,N,A,f,M,h,bs,j,bJ,bn,ch,D,ec,ed,fv,dK,bz] [4,x,w,96137245060,39251228280,40,bw,bl,42189828088,bw,y,75556918608,35517563840,12514644984,e4,8488018559,t],p [i,b,f,M,W,bb,h,b0,z,bJ,b8,D,ci,bg,ee,ef,ip,cB] [6,dm,91627489394,19959718360,cc,cc,60,bM,du,bY,142001296312,ff,bV,cW,cT,dp,dp,cR],p [i,b,f,M,W,bb,h,b0,z,bJ,b8,D,ci,eg,bZ,ef,ir,ce] [6,dm,91627489394,19959718360,cc,cc,60,bM,du,bY,142001296312,ff,bV,cW,cT,dp,dp,cR],p [i,b,f,M,W,bb,h,b0,z,bJ,D,ci,b6,eg,gX,ef,it,ce] [6,dm,91627489394,19959718360,cc,cc,60,bM,du,bY,ff,bV,58079227128,cW,cT,dp,dp,cR],p [i,f,W,bb,h,b0,j,bJ,gU,ch,D,ci,fs,iu,iv,eb,iw,ef] [6,112628346672,cc,cc,60,bM,du,28098958464,24347421138,dm,ff,bV,40960575638,cW,cT,16188184128,cR,17366132472],p [i,b,A,b7,W,bb,h,b0,z,br,bn,b8,D,ix,I,bP,bg,bz] [12,b9,b4,395124140502,134431762516,134431762516,b1,bq,bu,291708035154,157276272638,198394091020,dc,186139792870,-157276272638,59763903725,b2,b3],p [i,b,N,A,W,bb,h,b0,cD,b8,I,dI,cB,o,fu,dL,gB,iz] [24,cx,cy,cw,148783003832,148783003832,240,18012078144,e2,276707660840,-254512284676,41467976165,cu,364867912672,e0,254512284676,72078282740,360241563600],p [i,b,N,A,q,f,h,b0,cD,b8,I,dI,cB,o,dL,iA,iB] [18,14408644104,17942492754,13197508326,275708918800,334761758622,180,12403509388,259125681940,73832508356,-124035094870,47813261783,10479198168,719999946000,129562840970,280186881130,ca],p [i,b,N,A,f,h,z,bs,D,I,b6,dI,cB,be,gY,V,gW] [4,y,x,w,204371374556,40,bl,bw,223042276384,e4,150687278688,-8488018559,t,-63042288384,52981883944,cp,160000002760]]
@[reducible] def c18:List FQ.C:=[p [i,b,q,f,W,h,b0,z,br,bn,b8,D,dM,I,iC,bg,ee,bB] [4,y,cL,cV,39983896912,40,bw,bl,32207776,20024156232,eY,60008037944,bN,dU,cd,x,w,t],p [i,b,N,dN,W,h,b0,z,br,bn,b8,dM,I,cC,bZ,ce,iD,iE] [4,y,x,51136450648,37195750958,40,bw,bl,196785197332,85608486084,169693238374,18597875479,-104206361563,23908064180,w,t,129774586727,68372475806],p [i,b,N,q,f,h,b0,z,I,b6,cC,bZ,ce,ft,V,o,iG] [4,y,x,160000002880,74391501916,40,bw,bl,bv,78638966112,-2483992511,w,t,99959742280,cp,cv,bv],p [i,b,N,q,f,W,bb,h,b0,z,b8,I,cC,bZ,ce,V,o,iH] [4,y,x,60040260600,14415656548,bN,bN,40,bw,bl,eY,dU,cd,w,t,cp,80032194176,ck],p [i,b,N,dN,b7,M,W,bb,h,z,bs,b8,I,cC,bZ,ce,V,gZ] [4,y,x,367138903496,340779623964,71652785772,161054353688,161054353688,40,bl,bw,385457666320,-212088575536,72039158285,w,t,cp,215090588560],p [i,b,N,f,h,b0,z,D,I,b6,cC,bZ,ce,ft,V,be,gY] [4,y,x,234391504796,40,bw,bl,160000002880,bv,78638966112,-2483992511,w,t,99959742280,cp,-14880,bv],p [i,b,N,q,f,W,bb,h,b0,bJ,b8,I,cC,bZ,ce,iI,fu,dL] [4,y,x,60040260600,14415656548,bN,bN,40,bw,80032194176,eY,dU,cd,w,t,19991933256,bl,ck],p [i,b,A,h,bs,bt,I,b6,bC,bg,bI,bD,dO,iJ,cg,o,V] [420,336201695760,307941860940,4200,100253010204,5007088512008,0xebaff52f588,0xef15d2386c0,-2610908807223,418658164260,g1,244514623920,0xb5b3517a630,395502756864,0xef3da124f48,0xf478df50620,4945649337168],p [i,b,A,h,bs,D,I,b6,bC,bg,bI,bD,cg,o,V,iM,eh] [4,y,w,40,bU,67464470504,dx,53567904560,fb,x,ca,t,45191841112,92535517496,cz,eB,136131957056],p [i,b,A,h,D,bt,I,b6,bC,bg,bD,fw,h0,cg,o,V,eh] [12,b9,b4,b1,g0,bv,59879222040,fX,fJ,b2,b3,bu,bq,bA,gb,cJ,gh],p [i,b,A,h,bs,bt,I,b6,bC,bg,bD,dO,fw,cg,o,V,e6] [12,b9,b4,b1,bq,52981883944,167951690904,240134300288,-25464055677,b2,b3,242108704816,bu,404217409432,f0,cJ,g1],p [i,b,A,h,D,bt,I,b6,bC,bg,bD,fw,cg,o,V,iN,eh] [12,b9,b4,b1,g0,bv,59879222040,fX,fJ,b2,b3,bu,bA,gb,cJ,bq,gh],p [i,b,A,h,bs,bt,I,b6,bC,bg,bD,dO,cg,o,V,h1,e6] [12,b9,b4,b1,bq,52981883944,167951690904,240134300288,-25464055677,b2,b3,242108704816,404217409432,f0,bA,bu,g1],p [i,b,A,h,D,bt,I,b6,bC,bg,bD,h0,cg,o,V,h1,eh] [12,b9,b4,b1,g0,bv,59879222040,fX,fJ,b2,b3,bq,bA,gb,bA,bu,gh],p [i,b,A,h,bs,D,I,b6,bC,bg,bI,bD,o,V,h2,iO,d5] [203,162497486284,148838566121,2030,565806431740,4570564846295,1523521620845,5012057092854,1269817805578,202351446059,191543037821,118182068228,3549434544705,1131612863480,604997308593,541745659624,17771694668805],p [i,b,A,b7,h,bs,D,I,ei,b6,bC,bg,bI,bD,dP,V,ej] [1,dz,dw,56160505217,10,474115951,96160502217,1856052476,22665474771,104053875224,-26313318442,dB,276387305,dq,33963435049,12246192180,87920861449]]
@[reducible] def c19:List FQ.C:=[p [i,b,A,h,bs,D,I,b6,bC,bg,bI,bD,dP,o,V,h2,d5] [64,51230734592,46924474048,640,121005319948,1711839086772,209449257548,0xf1c6134998,197182025705,63795529792,17688787520,37259371264,541745659624,848160721228,783756299520,90661899084,2623297683908],p [i,b,A,b7,h,D,I,ei,b6,bC,bg,bI,bD,dP,V,iQ,ej] [4,y,w,317568747264,40,477568735264,5527746100,121005319948,533796256744,-144604897701,x,ca,t,169990088668,cz,bU,524261651960],p [i,b,A,q,f,h,bs,I,b6,bC,bg,bI,bD,dP,o,V,d5] [4,y,w,112656311616,68667486552,40,bU,dx,53567904560,fb,x,ca,t,45191841112,cv,cz,eB],p [i,b,A,h,bs,cD,D,I,ei,b6,bC,bg,bI,bD,o,ej,h3] [12,b9,b4,b1,5689391412,146954306160,474657325624,22272629712,136131957056,705231541904,-145942646059,b2,cQ,b3,5342638376,375781636408,271707480392],p [i,b,A,q,f,h,bs,cD,I,b6,bC,bg,bI,bD,o,d5,h3] [4,y,w,67464470504,68667486552,40,bU,cz,dx,53567904560,fb,x,ca,t,cv,eB,45191841112],p [i,b,A,h,j,I,b6,bC,bg,r,ek,bD,dO,cg,o,iR,ej] [2,cK,cI,20,15010065230,18597875479,56555493334,-8045966410,dd,12798966790,18597875479,cH,67215881258,115833887197,61402118521,bo,27215880618],p [i,b,A,f,cE,h,j,b6,bg,r,dQ,bC,bD,dO,cg,o,d5] [4,y,w,11349228412,bT,40,bc,38719484752,x,bf,bo,2505942659,t,60040260600,60040261040,cv,cq],p [i,b,A,f,h,j,D,I,b6,bC,bg,r,el,ek,dQ,bD,dP] [4,y,w,118894518872,40,bc,142515088820,47505033140,133729551032,bh,x,bf,15010068840,17484899180,bo,t,62515098700],p [i,b,A,f,cE,h,j,I,b6,bC,bg,r,gZ,em,o,bD,d5] [8,f5,dr,142778978024,380,80,cp,-30020130740,17398708024,27526983153,dy,51195867160,b1,bw,380040236600,dl,250060393660],p [i,b,A,q,b7,h,j,D,bt,I,b6,bC,bg,r,en,eo,bD] [12,b9,b4,eI,eO,b1,bY,f8,eQ,f7,gr,-97512368253,b2,cm,fg,bq,b3],p [i,b,N,A,q,f,h,bs,bn,D,bt,I,co,b6,dK,bI,bz] [12,b9,b2,b4,27221137048,132730793760,b1,5689391412,cz,280591251696,105418977232,289544792688,37605985896,273572130704,51997236957,cQ,b3],p [i,b,N,A,q,b7,h,j,D,I,co,b6,dK,r,el,dQ,bz] [12,b9,b2,b4,54168464276,111103337764,b1,bY,90982512164,80000000720,125030197400,eT,e3,cm,34969805360,bM,b3],p [i,b,N,A,dN,cE,h,j,bt,I,b6,dK,r,fx,em,o,bz] [12,b9,b2,b4,fN,660,b1,bY,fR,gd,eT,e3,cm,80461061772,bM,gv,b3],p [i,b,N,A,q,b7,h,j,D,bt,I,b6,dK,r,en,eo,bz] [12,b9,b2,b4,eI,eO,b1,bY,f8,eQ,f7,gr,97512368253,cm,fg,bq,b3],p [i,b,N,A,q,f,h,bs,bn,D,bt,I,co,b6,ep,bI,bz] [12,b9,b2,b4,27221137048,132730793760,b1,5689391412,cz,280591251696,105418977232,289544792688,37605985896,273572130704,51997236957,cQ,b3],p [i,b,N,A,q,b7,h,j,D,I,co,b6,ep,r,el,dQ,bz] [12,b9,b2,b4,54168464276,111103337764,b1,bY,90982512164,80000000720,125030197400,eT,e3,cm,34969805360,bM,b3]]
@[reducible] def c20:List FQ.C:=[p [i,b,N,A,dN,cE,h,j,bt,I,b6,ep,r,fx,em,o,bz] [12,b9,b2,b4,fN,660,b1,bY,fR,gd,eT,e3,cm,80461061772,bM,gv,b3],p [i,b,N,A,q,b7,h,j,D,bt,I,b6,ep,r,en,eo,bz] [12,b9,b2,b4,eI,eO,b1,bY,f8,eQ,f7,gr,97512368253,cm,fg,bq,b3],p [i,N,A,q,f,W,h,b0,z,br,bn,D,dM,I,bQ,bL,bB,iT] [4,x,w,cL,cV,39983896912,40,bw,bl,32207776,20024156232,60008037944,bN,dU,-44514645536,d7,t,cd],p [i,A,q,f,W,h,b0,z,br,bn,D,dM,I,bQ,bL,bB,iU,bg] [4,w,cL,cV,39983896912,40,bw,bl,32207776,20024156232,60008037944,bN,dU,-44514645536,d7,t,cd,x],p [i,N,A,cE,h,bs,bn,D,bt,I,co,bQ,bL,bB,cf,bI,h4] [28,27910544284,20529457396,115708332888,280,13275246628,114297793680,460716068072,268380653458,627105303134,136246513562,429310939316,-22413446384,16300974928,121326886233,7738844540,279915878914],p [i,N,A,q,f,h,bt,I,bQ,bL,bB,cf,bI,o,V,iW,iX] [4,x,w,206787449640,12403578592,40,116727058580,380201306200,329011941920,d7,t,62524253431,6004026092,cv,39187814976,19593907488,3002013068],p [i,N,A,q,f,h,bt,I,bQ,bL,bB,cf,bI,dR,o,V,iY] [4,x,w,141474424680,46692916696,40,26921649260,86292693880,100416354560,d7,t,13539484711,ca,cz,cv,cz,bU],p [i,N,A,b7,h,bs,D,bt,I,bQ,bL,bB,cf,bI,dR,V,iZ] [2,dd,cI,21659111350,20,948231902,101659105350,45330949542,139704953578,115844890908,-1600960456,cH,29961162113,552774610,22595920556,24492384360,85179823814],p [i,N,A,q,f,h,bs,bt,I,bQ,bL,bB,bI,dR,o,V,j0] [3,2990415459,2199584721,92566333799,27278314653,30,1422347853,fb,29790457689,53922687910,-2401440684,1746533028,829161915,33893880834,119999991000,36738576540,51997236957],p [i,N,A,h,cD,D,bt,I,bQ,bL,bB,cf,bI,o,dL,j1,j2] [8,dy,dr,80,60040261360,83298368965,173424874367,400161044240,177657718692,-6403841824,dl,65008245502,6004026048,236701607035,150133709101,240227156842,15171710432],p [i,N,A,h,bs,cD,D,bt,I,bQ,bL,bB,cf,dR,o,dL,j3] [8,dy,dr,80,6004026048,eD,190620334573,51092843639,111967793936,90599340996,-6403841824,dl,16976037118,13442943686,129379641427,47314763029,fe],p [i,N,A,q,h,bs,cD,D,I,ei,bQ,bL,bB,cf,bI,o,j4] [20,de,db,703366891592,200,9482319020,244923843600,164792815360,37121049520,eB,658334116736,-16009604560,da,86662061595,5527746100,635207124640,327585255184],p [i,N,A,b7,cE,h,j,I,co,bQ,bL,bB,cf,r,ek,h4,j5] [20,de,db,245608578244,272158806180,200,dW,-208984303312,245608503844,-240380787424,-16009604560,da,12419962555,dV,63174502868,426550308736,bT],p [i,N,A,f,h,j,D,I,bQ,bL,bB,cf,r,el,ek,dQ,dR] [4,x,w,118894518872,40,bc,142515088820,47505033140,130527630120,d7,t,17494057631,bf,15010068840,17484899180,bo,62515098700],p [i,N,A,dN,cE,h,j,bt,I,bQ,bL,bB,cf,r,fx,em,o] [12,b2,b4,fN,660,b1,bY,fR,gd,266552692960,fK,b3,e3,cm,80461061772,bM,gv],p [i,N,A,q,b7,h,j,D,bt,I,bQ,bL,bB,cf,r,en,eo] [12,b2,b4,eI,eO,b1,bY,f8,eQ,f7,506713734880,fK,b3,97512368253,cm,fg,bq]]
@[reducible] def c21:List FQ.C:=[p [i,N,A,q,f,W,h,b0,z,br,bn,D,dM,I,dG,dH,bB,j6] [12,b2,b4,60072513336,163295238108,119951690736,b1,bq,bu,96623328,60072468696,180024113832,59975845368,-120048314064,-130342015696,y,b3,22535945151],p [i,q,f,W,bb,h,b0,j,bn,D,I,co,dG,dH,bB,j7,bg,ee] [6,64462480120,81647619054,4168255095,4168255095,60,bM,du,bf,25597910780,-25597933580,43032779315,3681439056,cK,cR,-1641861219,cW,cT],p [i,N,A,b7,M,h,bs,j,bn,D,bt,I,co,dG,dH,bB,j8] [12,b2,b4,76218008820,26885887372,b1,bq,bu,51195867160,239268337104,50141516232,108234720608,59716970296,125657988720,y,b3,25464055677],p [i,N,A,q,f,W,bb,h,b0,z,j,bn,D,I,co,fq,fr,bB] [6,cW,cT,60084183536,81647619054,cc,cc,60,bM,6567444876,65850444,29976230164,29976207364,-29976230164,37559908585,1873233200,dm,cR]]
@[reducible] def c22:List FQ.C:=[p [i,b,q,f,W,bb,h,b0,z,br,bn,b8,D,ci,bg,ee,dS,j9,cB] [2,cK,eA,e1,cj,cj,20,bo,dY,eU,eM,20656362312,eL,cd,dd,cI,cU,cU,cH],p [i,b,q,f,W,bb,h,b0,z,br,bn,b8,D,ci,eg,bZ,dS,ja,ce] [2,cK,eA,e1,cj,cj,20,bo,dY,eU,eM,20656362312,eL,cd,dd,cI,cU,cU,cH],p [i,b,q,f,W,bb,h,b0,z,br,bn,b8,D,ci,eg,gX,dS,jb,ce] [2,cK,eA,e1,cj,cj,20,bo,dY,eU,eM,20656362312,eL,cd,dd,cI,cU,cU,cH],p [i,b,q,f,W,bb,h,b0,z,br,bn,b8,D,ci,fs,h5,h6,dS,gV] [2,cK,16180137420,e1,cj,cj,20,bo,dY,11499870980,13840000480,8320258584,13839992880,5455964429,10280086440,dd,cI,3460000120,cH],p [i,q,f,W,bb,h,b0,z,br,bn,ch,D,ci,bg,h5,h6,eb,jc,dS] [2,eA,e1,cj,cj,20,bo,dY,eU,eM,cK,eL,cd,786697738,1206912568,cI,22257322768,cH,cU]]
end _F660_1
private theorem _k25:FQ.allOk 1 _F660_1.c0=true:=by decide +kernel
private theorem _k26:FQ.allOk 2 _F660_1.c1=true:=by decide +kernel
private theorem _k27:FQ.allOk 3 _F660_1.c2=true:=by decide +kernel
private theorem _k28:FQ.allOk 5 _F660_1.c3=true:=by decide +kernel
private theorem _k29:FQ.allOk 6 _F660_1.c4=true:=by decide +kernel
private theorem _k30:FQ.allOk 7 _F660_1.c5=true:=by decide +kernel
private theorem _k31:FQ.allOk 8 _F660_1.c6=true:=by decide +kernel
private theorem _k32:FQ.allOk 9 _F660_1.c7=true:=by decide +kernel
private theorem _k33:FQ.allOk 11 _F660_1.c8=true:=by decide +kernel
private theorem _k34:FQ.allOk 15 _F660_1.c9=true:=by decide +kernel
private theorem _k35:FQ.allOk 16 _F660_1.c10=true:=by decide +kernel
private theorem _k36:FQ.allOk 16 _F660_1.c11=true:=by decide +kernel
private theorem _k37:FQ.allOk 16 _F660_1.c12=true:=by decide +kernel
private theorem _k38:FQ.allOk 16 _F660_1.c13=true:=by decide +kernel
private theorem _k39:FQ.allOk 16 _F660_1.c14=true:=by decide +kernel
private theorem _k40:FQ.allOk 16 _F660_1.c15=true:=by decide +kernel
private theorem _k41:FQ.allOk 16 _F660_1.c16=true:=by decide +kernel
private theorem _k42:FQ.allOk 17 _F660_1.c17=true:=by decide +kernel
private theorem _k43:FQ.allOk 17 _F660_1.c18=true:=by decide +kernel
private theorem _k44:FQ.allOk 17 _F660_1.c19=true:=by decide +kernel
private theorem _k45:FQ.allOk 17 _F660_1.c20=true:=by decide +kernel
private theorem _k46:FQ.allOk 17 _F660_1.c21=true:=by decide +kernel
private theorem _k47:FQ.allOk 18 _F660_1.c22=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x227tr4:MixRules62 .psi 256 ⟨18597875479,18597875479,-39999997000,2483992511,17516007889,-20000000000,-2505942659,0,800480228,35010065150,750503256,1105549220,-9679871188,10,996805153,733194907,0⟩ 582177676:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u6:=h.pay.pole.1;have u8:=h.pay.floor;have u9:=h.pay.pos;have k0:=h.q.he.1;have k2:=h.q.hv.1;have k3:=h.q.hv.2;have k4:=h.q.hc;have k5:=h.q.hL;have k6:=h.q.hi;have k7:=h.q.hr;have k9:=h.q.hX;have p1:=h.limit;have p2:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,y1,w9,x4⟩|⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1⟩
  ·have fee73:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1,w4⟩
   ·exact FQ.g15 _k34 0 k4 k6 h.q.hK p2 u9 u6 un ue ezr erz q2 y1 w9 t1
   ·exact FQ.g15 _k34 1 k4 k6 h.q.hK u9 u6 un ue ezr erz q2 y1 w9 t1 w4
  ·have fee73:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y5⟩|q3
   ·exact False.elim (FQ.f8 _k31 0 k0 k2 k3 h.b0 h.so az hz.hw q2 q3)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k25 0 q3 q0)
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·rcases splitGap53 h.modT (by decide) (130) with q7|q7
      ·rcases step53 k (63) with q5|q5
       ·exact FQ.g16 _k35 0 k4 k5 k9 k0 k7 p2 ezr erz az hz.hw q2 q8 q4 q7 q5
       ·exact FQ.g16 _k35 1 k4 k5 k9 k0 p2 u8 un av ue ezr erz q2 q8 q4 q5
      ·exact FQ.g16 _k35 2 k4 k5 k9 k0 k2 k3 k7 h.q.ha p2 u8 ezr erz q2 q4 q7
     ·exact FQ.g16 _k35 3 k4 k5 k9 k0 k2 k3 k7 h.q.ha u8 ezr erz q2 q8 q4 y6
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k25 0 q0 q1)
     ·rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·exact FQ.g16 _k35 4 k4 k5 k9 k0 k2 k3 p2 av ezr erz az q2 q3 q4 q9
      ·exact FQ.g16 _k35 5 k4 k5 k9 k0 k2 k3 av ezr erz az q2 q3 q4 q9 t2
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·exact FQ.g16 _k35 6 k4 k5 k9 k3 k7 p2 p1 ut ez q2 q3 q0 q8 q1 q9
      ·exact FQ.g16 _k35 7 k4 k5 k9 k3 k7 p1 ut ez q2 q3 q0 q8 q1 q9 t2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·exact FQ.g16 _k35 8 k4 k5 k9 k3 p2 u6 ezr q2 q3 q8 q1 q4 ve vr q9
      ·exact FQ.g16 _k35 9 k4 k5 k9 k3 u6 ezr q2 q3 q8 q1 q4 ve vr q9 t2
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,q9⟩|q7|q7|q7
      ·exact False.elim (FQ.f1 _k25 1 q0 q7)
      ·exact False.elim (FQ.f3 _k27 0 q8 q7)
      ·exact FQ.g16 _k35 10 k4 k5 k9 k0 k7 p2 ut ez erz q2 q0 y8 y3 q4 q7
      ·exact FQ.g16 _k35 11 k4 k5 k9 k0 k2 k7 p2 p1 ut ez erz q2 q0 q4 q7
      ·exact FQ.g16 _k35 12 k4 k5 k9 k0 p2 p1 u6 un ez ezr erz hz.hw q2 q4 q9
      ·exact FQ.g16 _k35 13 k4 k5 k9 k0 k7 p2 ut ez erz hz.hw q2 q0 y8 q4 q7
      ·exact FQ.g16 _k35 14 k4 k5 k9 k0 p2 p1 u6 un ez ezr erz hz.hw q2 q4 q7
      ·exact FQ.g16 _k35 15 k4 k5 k9 k0 p2 p1 u6 un ez ezr erz hz.hw q2 q4 q7
     ·exact FQ.g16 _k36 0 k4 k5 k9 k0 p1 ut ez ezr erz hz.hw q2 q0 y3 q4 y6
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·rcases h.zero67 with q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k25 1 q0 q5)
       ·exact False.elim (FQ.f3 _k27 0 q8 q5)
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k25 1 q0 q6)
        ·exact False.elim (FQ.f3 _k27 0 q8 q6)
        ·exact FQ.g16 _k36 1 k4 k5 k9 k7 p2 re ut erz q2 q0 y3 q1 q9 q5 q6
        ·exact FQ.g16 _k36 2 k4 k5 k9 k3 p2 p1 re ut ez hz.hw q2 q0 q1 q9 q6
        ·exact FQ.g16 _k36 3 k4 k5 k9 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 t8
        ·exact FQ.g16 _k36 4 k4 k5 k9 k0 k3 k7 p2 ut erz q2 q0 y3 q1 q9 q6
        ·exact FQ.g16 _k36 5 k4 k5 k9 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
        ·exact FQ.g16 _k36 6 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k25 1 q0 q6)
        ·exact False.elim (FQ.f3 _k27 0 q8 q6)
        ·exact FQ.g16 _k36 7 k4 k5 k9 k7 p2 re ut erz q2 q0 y3 q1 q9 t4 q6
        ·exact FQ.g16 _k36 8 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
        ·exact FQ.g16 _k36 9 k4 k5 k9 k0 k7 p2 p1 ut ez erz q2 q0 q1 q9 t8
        ·exact FQ.g16 _k36 10 k4 k5 k9 k3 k7 p2 ut erz hz.hw q2 q0 y3 q1 q9 q6
        ·exact FQ.g16 _k36 11 k4 k5 k9 k0 k7 p2 p1 ut ez erz q2 q0 q1 q9 q6
        ·exact FQ.g16 _k36 6 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
       ·exact FQ.g16 _k36 12 k4 k5 k9 k0 k3 k7 p2 ut erz q2 q0 y3 q1 q9 q5
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k25 1 q0 q6)
        ·exact False.elim (FQ.f3 _k27 0 q8 q6)
        ·exact FQ.g16 _k36 13 k4 k5 k9 k7 p2 re ut erz q2 q0 y3 q1 q9 q5 q6
        ·exact FQ.g16 _k36 8 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
        ·exact FQ.g16 _k36 9 k4 k5 k9 k0 k7 p2 p1 ut ez erz q2 q0 q1 q9 t8
        ·exact FQ.g16 _k36 4 k4 k5 k9 k0 k3 k7 p2 ut erz q2 q0 y3 q1 q9 q6
        ·exact FQ.g16 _k36 11 k4 k5 k9 k0 k7 p2 p1 ut ez erz q2 q0 q1 q9 q6
        ·exact FQ.g16 _k36 6 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k25 1 q0 q6)
        ·exact False.elim (FQ.f3 _k27 0 q8 q6)
        ·exact FQ.g16 _k36 14 k4 k5 k9 k7 p2 re ut erz q2 q0 y3 q1 q9 q5 q6
        ·exact FQ.g16 _k36 8 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
        ·exact FQ.g16 _k36 3 k4 k5 k9 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 t8
        ·exact FQ.g16 _k36 4 k4 k5 k9 k0 k3 k7 p2 ut erz q2 q0 y3 q1 q9 q6
        ·exact FQ.g16 _k36 5 k4 k5 k9 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
        ·exact FQ.g16 _k36 6 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
      ·exact FQ.g16 _k36 15 k4 k5 k9 k7 p1 re ut ez q2 q3 q0 y3 q1 q9 t2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·rcases h.zero67 with q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k25 1 q0 q5)
       ·exact False.elim (FQ.f3 _k27 0 q8 q5)
       ·exact FQ.g16 _k37 0 k4 k5 k9 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 q5
       ·exact FQ.g16 _k37 1 k4 k5 k9 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 t4
       ·exact FQ.g16 _k37 2 k4 k5 k9 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 q5
       ·exact FQ.g16 _k37 3 k4 k5 k9 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 q5
       ·exact FQ.g16 _k37 4 k4 k5 k9 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 q5
      ·exact FQ.g16 _k37 5 k4 k5 k9 k6 u6 q2 q3 y3 q1 q4 t6 ve vr q9 t2
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·exact FQ.g16 _k37 6 k4 k5 k9 k0 k2 k7 p2 ut ez erz q2 q0 y8 y3 q4
     ·exact FQ.g16 _k37 7 k4 k5 k9 k0 k2 k7 ut ez erz q2 q0 y8 y3 q4 y6
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·rcases h.zero67 with q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k25 1 q0 q5)
       ·exact False.elim (FQ.f3 _k27 0 q8 q5)
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k25 1 q0 q6)
        ·exact False.elim (FQ.f3 _k27 0 q8 q6)
        ·exact FQ.g16 _k37 8 k4 k5 k9 k0 k7 p2 ut erz q2 q0 y3 q1 q9 q5 q6
        ·exact FQ.g16 _k36 8 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
        ·exact FQ.g16 _k37 9 k4 k5 k9 k7 p2 p1 re ut ez q2 q0 q1 q9 q6 t8
        ·exact FQ.g16 _k37 10 k4 k5 k9 k0 k2 k3 k7 p2 ut erz q2 q0 y3 q9 q6
        ·exact FQ.g16 _k36 5 k4 k5 k9 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
        ·exact FQ.g16 _k36 6 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k25 1 q0 q6)
        ·exact False.elim (FQ.f3 _k27 0 q8 q6)
        ·exact FQ.g16 _k37 11 k4 k5 k9 k7 p2 re ut erz q2 q0 y3 q1 q9 t4 q6
        ·exact FQ.g16 _k37 12 k4 k5 k9 k3 k7 p2 p1 ut ez hz.hw q2 q0 q1 q9 q6
        ·exact FQ.g16 _k37 13 k4 k5 k9 k3 k7 p2 p1 ut ez hz.hw q2 q0 q1 q9 t8
        ·exact FQ.g16 _k37 14 k4 k5 k9 k3 k7 p2 re ut hz.hw q2 q0 y3 q1 q9 q6
        ·exact FQ.g16 _k37 15 k4 k5 k9 k3 k7 p2 p1 re ut hz.hw q2 q0 q1 q9 q6
        ·exact FQ.g16 _k36 6 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
       ·exact FQ.g16 _k38 0 k4 k5 k9 k3 k7 p2 re ut hz.hw q2 q0 y3 q1 q9 q5
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k25 1 q0 q6)
        ·exact False.elim (FQ.f3 _k27 0 q8 q6)
        ·exact FQ.g16 _k38 1 k4 k5 k9 k7 p2 re ut erz q2 q0 y3 q1 q9 q5 q6
        ·exact FQ.g16 _k36 8 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
        ·exact FQ.g16 _k38 2 k4 k5 k9 k3 p2 p1 re ut hz.hw q2 q0 q1 q9 q6 t8
        ·exact FQ.g16 _k37 14 k4 k5 k9 k3 k7 p2 re ut hz.hw q2 q0 y3 q1 q9 q6
        ·exact FQ.g16 _k37 15 k4 k5 k9 k3 k7 p2 p1 re ut hz.hw q2 q0 q1 q9 q6
        ·exact FQ.g16 _k36 6 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k25 1 q0 q6)
        ·exact False.elim (FQ.f3 _k27 0 q8 q6)
        ·exact FQ.g16 _k38 3 k4 k5 k9 k7 p2 re ut erz q2 q0 y3 q1 q9 q5 q6
        ·exact FQ.g16 _k36 8 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
        ·exact FQ.g16 _k36 3 k4 k5 k9 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 t8
        ·exact FQ.g16 _k37 10 k4 k5 k9 k0 k2 k3 k7 p2 ut erz q2 q0 y3 q9 q6
        ·exact FQ.g16 _k36 5 k4 k5 k9 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
        ·exact FQ.g16 _k36 6 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
      ·exact FQ.g16 _k38 4 k4 k5 k9 k3 p1 re ut ez q2 q3 q0 y3 q1 q9 t2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·rcases h.zero67 with q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k25 1 q0 q5)
       ·exact False.elim (FQ.f3 _k27 0 q8 q5)
       ·exact FQ.g16 _k38 5 k4 k5 k9 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 q5
       ·exact FQ.g16 _k38 6 k4 k5 k9 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 t4
       ·exact FQ.g16 _k38 7 k4 k5 k9 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 q5
       ·exact FQ.g16 _k38 8 k4 k5 k9 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 q5
       ·exact FQ.g16 _k38 9 k4 k5 k9 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 q5
      ·exact FQ.g16 _k38 10 k4 k5 k9 k3 u6 q2 q3 y3 q1 q4 t6 ve vr q9 t2
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·rcases h.zero67 with q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k25 1 q0 q5)
       ·exact False.elim (FQ.f3 _k27 0 q8 q5)
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k25 1 q0 q6)
        ·exact False.elim (FQ.f3 _k27 0 q8 q6)
        ·exact FQ.g16 _k38 11 k4 k5 k9 k0 k7 p2 ut erz q2 q0 y3 q1 q9 q5 q6
        ·exact FQ.g16 _k36 8 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
        ·exact FQ.g16 _k36 3 k4 k5 k9 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 t8
        ·exact FQ.g16 _k38 12 k4 k5 k9 k0 k2 k3 k7 p2 ut erz q2 q0 y3 q9 q6
        ·exact FQ.g16 _k36 5 k4 k5 k9 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
        ·exact FQ.g16 _k36 6 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k25 1 q0 q6)
        ·exact False.elim (FQ.f3 _k27 0 q8 q6)
        ·exact FQ.g16 _k38 13 k4 k5 k9 k7 p2 re ut erz q2 q0 y3 q1 q9 t4 q6
        ·exact FQ.g16 _k36 8 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
        ·exact FQ.g16 _k36 3 k4 k5 k9 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 t8
        ·exact FQ.g16 _k38 12 k4 k5 k9 k0 k2 k3 k7 p2 ut erz q2 q0 y3 q9 q6
        ·exact FQ.g16 _k36 5 k4 k5 k9 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
        ·exact FQ.g16 _k36 6 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
       ·exact FQ.g16 _k38 14 k4 k5 k9 k3 k7 p2 ut ez hz.hw q2 q0 y3 q1 q9 q5
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k25 1 q0 q6)
        ·exact False.elim (FQ.f3 _k27 0 q8 q6)
        ·exact FQ.g16 _k38 15 k4 k5 k9 k7 p2 re ut erz q2 q0 y3 q1 q9 q5 q6
        ·exact FQ.g16 _k36 8 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
        ·exact FQ.g16 _k36 3 k4 k5 k9 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 t8
        ·exact FQ.g16 _k38 12 k4 k5 k9 k0 k2 k3 k7 p2 ut erz q2 q0 y3 q9 q6
        ·exact FQ.g16 _k36 5 k4 k5 k9 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
        ·exact FQ.g16 _k36 6 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k25 1 q0 q6)
        ·exact False.elim (FQ.f3 _k27 0 q8 q6)
        ·exact FQ.g16 _k39 0 k4 k5 k9 k7 p2 re ut erz q2 q0 y3 q1 q9 q5 q6
        ·exact FQ.g16 _k36 8 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
        ·exact FQ.g16 _k36 3 k4 k5 k9 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 t8
        ·exact FQ.g16 _k38 12 k4 k5 k9 k0 k2 k3 k7 p2 ut erz q2 q0 y3 q9 q6
        ·exact FQ.g16 _k36 5 k4 k5 k9 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
        ·exact FQ.g16 _k36 6 k4 k5 k9 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
      ·exact FQ.g16 _k39 1 k4 k5 k9 k7 p1 re ut ez q2 q3 q0 y3 q1 q9 t2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·rcases h.zero67 with q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k25 1 q0 q5)
       ·exact False.elim (FQ.f3 _k27 0 q8 q5)
       ·exact FQ.g16 _k39 2 k4 k5 k9 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 q5
       ·exact FQ.g16 _k39 3 k4 k5 k9 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 t4
       ·exact FQ.g16 _k39 4 k4 k5 k9 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 q5
       ·exact FQ.g16 _k39 5 k4 k5 k9 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 q5
       ·exact FQ.g16 _k39 6 k4 k5 k9 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 q5
      ·exact FQ.g16 _k39 7 k4 k5 k9 k6 u6 q2 q3 y3 q1 q4 t6 ve vr q9 t2
  ·have fee73:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y5⟩|q3
   ·exact False.elim (FQ.f8 _k31 1 k0 k2 k3 h.b0 h.so az hz.hw q2 q3)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k25 0 q3 q0)
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k39 8 k4 k5 k9 k0 k2 k3 k7 h.q.ha p2 u8 ezr erz q2 q8 q4
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k25 0 q0 q1)
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k39 9 k4 k5 k9 k0 k2 k3 p2 av ezr erz az q2 q3 q4 q9
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k39 10 k4 k5 k9 k3 k7 p2 p1 ut ez q2 q3 q0 q8 q1 q9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k39 11 k4 k5 k9 k3 p2 u6 ezr q2 q3 q8 q1 q4 ve vr q9
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k39 12 k4 k5 k9 k0 p2 p1 ut ez ezr erz hz.hw q2 q0 y3 q4
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k39 13 k4 k5 k9 k7 p2 p1 re ut ez q2 q3 q0 y3 q1 q9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k39 14 k4 k5 k9 k6 p2 u6 q2 q3 y3 q1 q4 t6 ve vr q9
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k39 15 k4 k5 k9 k0 k2 k7 p2 ut ez erz q2 q0 y8 y3 q4
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k40 0 k4 k5 k9 k3 p2 p1 re ut ez q2 q3 q0 y3 q1 q9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k40 1 k4 k5 k9 k3 p2 u6 q2 q3 y3 q1 q4 t6 ve vr q9
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k40 2 k4 k5 k9 k7 p2 p1 re ut ez q2 q3 q0 y3 q1 q9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k40 3 k4 k5 k9 k6 p2 u6 q2 q3 y3 q1 q4 t6 ve vr q9
  ·have fee73:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y5⟩|q3
   ·exact False.elim (FQ.f8 _k31 2 k0 k2 k3 h.b0 h.so az hz.hw q2 q3)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k25 0 q3 q0)
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k40 4 k4 k5 k9 k3 k7 p2 u8 av ez ezr erz hz.hw q2 q8 q4
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k25 0 q0 q1)
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k40 5 k4 k5 k9 k0 k2 k3 k7 p2 ezr erz az q2 q3 q4 q9
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k40 6 k4 k5 k9 k3 k7 p2 p1 ut ez q2 q3 q0 q8 q1 q9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k40 7 k4 k5 k9 k3 p2 u6 un ezr q2 q3 q8 q4 ve vr q9
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k40 8 k4 k5 k9 k0 p2 p1 ut ez ezr erz hz.hw q2 q0 y3 q4
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k40 9 k4 k5 k9 k7 p2 p1 re ut ez q2 q3 q0 y3 q1 q9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k40 10 k4 k5 k9 k6 p2 u6 q2 q3 y3 q1 q4 t6 ve vr q9
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k40 11 k4 k5 k9 k0 k2 k7 p2 ut ez erz q2 q0 y8 y3 q4
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k40 12 k4 k5 k9 k3 p2 p1 re ut ez q2 q3 q0 y3 q1 q9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k40 13 k4 k5 k9 k3 p2 u6 q2 q3 y3 q1 q4 t6 ve vr q9
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k40 14 k4 k5 k9 k7 p2 p1 re ut ez q2 q3 q0 y3 q1 q9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k40 15 k4 k5 k9 k6 p2 u6 q2 q3 y3 q1 q4 t6 ve vr q9
  ·have fee73:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q3,y5,t0⟩|⟨q3,y5,t0⟩|⟨q3,y5⟩
   ·exact FQ.g15 _k34 2 k4 k5 k6 p2 u9 ut uv uk ez kz kwz q2 y5 t0
   ·exact FQ.g15 _k34 3 k4 k5 k9 k6 u9 ut uv uk ez kz kwz q2 y5 t0
   ·exact FQ.g15 _k34 4 k4 k5 k9 k6 p2 u9 ut uv uk ez kz kwz q3 y5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u6:=h.pay.pole.1;have u8:=h.pay.floor;have u9:=h.pay.pos;have k0:=h.q.he.1;have k3:=h.q.hv.2;have k5:=h.q.hL;have k6:=h.q.hi;have k9:=h.q.hX;have p2:=h.cz;have p4:=h.b0;have p5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1,w9⟩|⟨q2,y1,w9⟩|⟨q2,y1⟩
  ·have fee73:=LocalBands73.low mix q2
   rcases hf with q3|q3
   ·rcases fee73 with ⟨q0,q8⟩
    ·exact FQ.g16 _k41 0 k5 k9 k6 k3 h.q.hK p4 p5 p2 u9 u6 uv cm hg ie q3 q8
   ·rcases fee73 with ⟨q0,q8⟩
    ·exact FQ.g17 _k42 0 k5 k9 k0 k6 p4 p5 p2 u9 u6 un av cm hg ie q2 q3 q8
  ·have fee73:=LocalBands73.one mix q2 (by decide)
   rcases hf with q3|q3
   ·rcases h.far1 hg more q2 with q0|q0
    ·rcases fee73 with ⟨q1,q4,y6⟩
     ·exact FQ.g16 _k41 1 k5 k6 k3 p4 p5 p2 u9 u6 uv cm hg ie q2 q3 q0 y6
    ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k25 2 q0 q1)
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g16 _k41 2 k5 k9 k6 k3 p4 p5 p2 u9 u6 uv ie q2 q3 q0 q4 t2
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g16 _k41 3 k5 k9 k6 k3 p4 p5 p2 u9 u6 uv ie q2 q3 q1 q4 t2
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g16 _k41 4 k5 k9 k6 k3 p4 p5 p2 u9 u6 uv ie q2 q3 q1 q4 t2
   ·rcases h.far1 hg more q2 with q0|q0
    ·rcases fee73 with ⟨q1,q4,y6⟩
     ·exact FQ.g17 _k42 1 k5 k0 k6 p4 p5 p2 u9 u6 un av cm hg ie q2 q3 q0 y6
    ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k25 2 q0 q1)
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g17 _k42 2 k5 k9 k0 k6 p4 p5 p2 u9 u6 un av ie q2 q3 q0 q4 t2
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g17 _k42 3 k5 k9 k0 k6 p4 p5 p2 u9 u6 un av ie q2 q3 q1 q4 t2
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g17 _k42 4 k5 k9 k0 k6 p4 p5 p2 u9 u6 un av ie q2 q3 q1 q4 t2
  ·have fee73:=LocalBands73.middle mix q2 (by decide) hp
   rcases id hp with q3|⟨q3,y5⟩|q3
   ·exact False.elim (FQ.f3 _k27 1 q2 q3)
   ·rcases fee73 with ⟨q0,q8,y8⟩|⟨q0,q8⟩
    ·exact FQ.g16 _k41 5 k9 k6 p4 p5 p2 u9 ut uv cm hg ie gr her q3 y5 y8
    ·exact False.elim (FQ.f3 _k27 2 q3 q0)
   ·rcases fee73 with ⟨q0,q8,y8⟩|⟨q0,q8⟩
    ·exact False.elim (FQ.f3 _k27 3 q3 q0)
    ·exact FQ.g17 _k42 5 k5 k9 k6 k3 p2 u8 ut uv av cm ie gr her hw q3 q8
  ·have fee73:=LocalBands73.high mix q2 (by decide) (by decide)
   rcases fee73 with ⟨q3,y5⟩
   ·exact FQ.g17 _k42 6 k5 k9 k6 k3 p2 u8 ut uv av cm ie gr her hw q2 y5
  ·have fee73:=LocalBands73.high mix q2 (by decide) (by decide)
   rcases fee73 with ⟨q3,y5⟩
   ·exact FQ.g17 _k42 7 k5 k9 k6 k3 p2 u8 ut uv av cm ie gr her hw q2 y5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u6:=h.pay.pole.1;have u9:=h.pay.pos;have k0:=h.q.he.1;have k4:=h.q.hc;have k6:=h.q.hi;have p2:=h.cz;have p4:=h.b0;have p5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q1,q4⟩:=mixCell
     exact FQ.g18 _k47 0 k4 k0 k6 p4 p5 p2 u9 u6 un av hg ie hs hL hX q3 q1 q4
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q1:=q3
      obtain ⟨q7,q9⟩:=mixCell
      exact FQ.g17 _k42 8 k4 k6 h.q.hv.2 p4 p5 p2 u9 u6 uv hg ie hs hL hX q3 q7 q9
     ·have q1:=q3
      obtain ⟨q7,q9⟩:=mixCell
      exact False.elim (FQ.f2 _k26 0 hg q8 q7)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q1,q4,y6,w1⟩:=mixCell
     exact FQ.g18 _k47 1 k4 k0 k6 p4 p5 p2 u9 u6 un av hg ie hs wax1 wax2 q3 q1 w1
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q1:=q3
      obtain ⟨q7,q9,t2,w3⟩:=mixCell
      exact FQ.g17 _k42 9 k4 k6 h.q.hv.2 p4 p5 p2 u9 u6 uv hg ie hs wax1 wax2 q3 q7 w3
     ·have q1:=q3
      obtain ⟨q7,q9,t2,w3⟩:=mixCell
      exact False.elim (FQ.f2 _k26 1 hg q8 q7)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q1,q4,y6,w1⟩:=mixCell
     exact FQ.g18 _k47 2 k4 k0 k6 p4 p5 p2 u9 u6 un av hg ie hs wax1 wax2 q3 q1 w1
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q1:=q3
      obtain ⟨q7,q9,t2,w3⟩:=mixCell
      exact FQ.g17 _k42 10 k4 k6 h.q.hv.2 p4 p5 p2 u9 u6 uv ie hs y0 wax1 wax2 q3 q0 w3
     ·have q1:=q3
      obtain ⟨q7,q9,t2,w3⟩:=mixCell
      exact False.elim (FQ.f2 _k26 2 hg q8 q7)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q1,q4,y6⟩:=mixCell
     exact FQ.g18 _k47 3 k4 k0 k6 p4 p5 p2 u9 u6 un av hg ie hs rv lmu xmu q3 y6
    ·have q0:=q3
     obtain ⟨q1,q4,y6⟩:=mixCell
     exact FQ.g16 _k41 6 k4 k0 k6 p4 p5 p2 u9 ut ur ie hs rv y0 wax0 wax1 y6
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·exact FQ.g18 _k47 4 k0 k6 p4 p5 p2 u9 u6 un av cm ie hs hL lmu2 xmu2 y0 y2 q3
   ·exact FQ.g17 _k42 11 k6 p4 p5 p2 u9 ut uv ur cm ie hs rv lmu2 xmu2 y0 y2 q3
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u6:=h.pay.pole.1;have u8:=h.pay.floor;have u9:=h.pay.pos;have k0:=h.q.he.1;have k1:=h.q.he.2;have k2:=h.q.hv.1;have k3:=h.q.hv.2;have k4:=h.q.hc;have k5:=h.q.hL;have k6:=h.q.hi;have k8:=h.q.ha;have k9:=h.q.hX;have p2:=h.cz;have p4:=h.b0;have p5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,t9⟩|⟨y0,t9⟩|⟨y0,t9⟩
  ·have both73:=mainBands73 (by decide) (one y0) (mainY y0) (mainY y0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k31 3 k2 k3 k8 p4 p5 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k31 4 k2 k3 k8 p4 p5 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q3,y5,t0⟩
    ·exact FQ.g17 _k42 12 k4 k9 k2 p4 p5 p2 u9 u6 un av hg ie hw high.eq wax0 wax1 t0
   ·rcases fee73 with ⟨q3,y5⟩
    ·rcases step53 r (230) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (114) with q1|q1
      ·exact False.elim (FQ.f9 _k32 0 k1 k2 k3 k8 p4 p5 hg high.eq wax0 q1)
      ·exact False.elim (FQ.f9 _k32 1 k2 k8 p4 p5 hg ie high.eq wax0 q0 q1)
     ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
      ·rcases h.uCases with q7|⟨q7,q9,t2,w3,x9⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with q5|q5
        ·exact FQ.g16 _k41 7 k4 k5 k9 k6 p4 p5 p2 u9 u6 y0 wax0 y5 q0 q1 q7 q5
        ·exact FQ.g16 _k41 8 k4 k5 k9 k0 k6 p4 p5 p2 u9 u6 y0 wax0 y5 q1 q7 q5
       ·rcases step53 k (141) with q5|q5
        ·rcases step53 e (0) with q6|q6
         ·exact False.elim (FQ.f9 _k32 2 k2 p4 p5 hg ie high.eq wax0 t2 q5 q6)
         ·exact FQ.g17 _k42 13 k4 k5 k9 p4 p5 p2 u9 um hg high.eq wax0 y5 q1 q9 t2 q5 q6
        ·rcases h.fix with q6|⟨q6,t8,m2⟩
         ·exact False.elim (FQ.f1 _k25 0 q9 q6)
         ·exact FQ.g17 _k42 14 k4 k5 k9 k0 k6 p2 u9 um hg high.eq wax0 y5 q1 t2 q5 m2
      ·rcases splitGap53 h.q.hp (by decide) (115) with q7|q7
       ·exact False.elim (FQ.f6 _k29 0 k1 hg high.eq wax0 q4 w1 q7)
       ·exact FQ.g17 _k42 15 k4 k5 k9 k6 p2 u6 u8 ie high.eq y0 wax0 y5 q1 q4 t6 q7
   ·rcases fee73 with ⟨q3,y5,t0,t1⟩
    ·exact FQ.g17 _k43 0 k4 k0 k6 p4 p2 u9 u6 un av hg ie la high.eq wax0 wax1 wax2 t1
   ·rcases fee73 with ⟨q3,y5,t0⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
     ·rcases step53 k (165) with q1|q1
      ·exact False.elim (FQ.f8 _k31 5 k2 k3 k8 p4 p5 hg high.eq wax0 q1)
      ·exact FQ.g17 _k43 1 k4 k5 k1 p4 p2 u9 u6 un av hg la high.eq wax0 wax1 t0 q0 q1
     ·rcases h.uCases with q1|⟨q1,q4,y6,w1,w6⟩
      ·rcases h.vCases with q7|⟨q7,q9,t2,w3,x9,u1⟩
       ·rcases h.highCash64 high with ⟨q5,t4⟩|q5|⟨q5,t4,m0,m1⟩|⟨q5,t4,m0,m1⟩
        ·exact FQ.g16 _k41 9 k4 k5 k0 k6 p4 p5 p2 u9 y0 wax0 wax1 t0 q0 q1 q7 q5
        ·exact FQ.g17 _k43 2 k4 k5 k0 k6 p2 u9 u6 high.eq y0 wax0 wax1 t0 q0 q1 q7 q5
        ·exact FQ.g17 _k43 3 k4 k5 k0 k6 p4 p5 p2 u9 u6 hg high.eq wax0 wax1 t0 q1 q7 t4
        ·exact FQ.g17 _k43 4 k4 k5 k1 k2 k3 p4 p5 p2 u6 u8 hg high.eq wax0 wax1 t0 q1 m0
       ·exact FQ.g17 _k43 5 k4 k5 k6 p2 u9 u6 ie high.eq y0 wax0 wax1 t0 q0 q1 q7 q9
      ·exact FQ.g17 _k43 6 k4 k5 k0 k6 p4 p5 p2 u9 uv hg high.eq wax0 wax1 t0 q1 q4 y6
   ·rcases h.mains60 high with ⟨q3,y5⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1,w4⟩|⟨q3,y5,t0,t1,w4⟩
    ·rcases h.cash67 with q0|⟨q0,q8⟩
     ·exact False.elim (FQ.f1 _k25 0 q3 q0)
     ·rcases fee73 with ⟨q1,q4,y6,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with q7|q7
       ·rcases splitGap53 h.modT (by decide) (87) with q5|q5
        ·rcases step53 r (170) with q6|q6
         ·exact False.elim (FQ.f6 _k29 1 k2 k3 k8 hg ie lm q6)
         ·rcases h.vCases with y4|⟨y4,m5,x1,x2,m4,x3⟩
          ·rcases h.uCases with y9|⟨y9,m9,m3,x0,m7⟩
           ·exact FQ.g17 _k43 7 k4 k9 p2 u8 lm high.eq y0 wax0 wax1 q8 y6 q7 q5 q6 y4 y9
           ·exact False.elim (FQ.f6 _k29 2 k1 k2 k3 hg lm q7 m3)
          ·exact False.elim (FQ.f1 _k25 0 q3 m4)
        ·rcases step53 p (283) with q6|q6
         ·rcases step53 r (170) with y4|y4
          ·exact False.elim (FQ.f6 _k29 1 k2 k3 k8 hg ie lm y4)
          ·rcases h.vCases with y9|⟨y9,m9,m3,x0,m7,u2⟩
           ·rcases h.uCases with t3|⟨t3,u3,u0,u4,u5⟩
            ·rcases step53 T (355) with t7|t7
             ·rcases splitGap53 h.modT (by decide) (88) with t5|t5
              ·exact False.elim (FQ.f11 _k33 0 k2 un ie lm high.eq y0 wax0 q8 q7 q6 y4 t5)
              ·exact False.elim (FQ.f2 _k26 3 un t7 t5)
             ·rcases step53 k (212) with t5|t5
              ·exact False.elim (FQ.f8 _k31 6 k2 k3 ie lm high.eq y0 wax0 t5)
              ·rcases step53 i (0) with w0|w0
               ·exact False.elim (FQ.f8 _k31 7 u8 high.eq high.w5 y0 wax0 q7 q6 t5 w0)
               ·exact FQ.g17 _k43 8 k4 k9 p2 u8 ie high.eq y0 wax0 wax1 q8 y6 y4 y9 t3 t5 w0
            ·exact False.elim (FQ.f6 _k29 2 k1 k2 k3 hg lm q7 u0)
           ·exact False.elim (FQ.f2 _k26 4 un q5 m7)
         ·rcases step53 r (170) with y4|y4
          ·exact False.elim (FQ.f6 _k29 1 k2 k3 k8 hg ie lm y4)
          ·rcases h.vCases with y9|⟨y9,m9,m3,x0,m7,u2⟩
           ·rcases h.uCases with t3|⟨t3,u3,u0,u4,u5⟩
            ·rcases step53 T (352) with t7|t7
             ·rcases step53 p (286) with t5|t5
              ·rcases step53 i (0) with w0|w0
               ·exact False.elim (FQ.f8 _k31 8 u8 high.eq high.w5 y0 wax0 q7 y4 t5 w0)
               ·exact FQ.g17 _k43 9 k4 k9 p2 ie lm high.eq y0 wax0 wax1 y6 q5 q6 y4 y9 t3 w0
              ·rcases step53 i (0) with w0|w0
               ·exact FQ.g17 _k43 10 k4 k9 p2 u8 lm high.eq y0 wax0 wax1 y6 q7 q5 y4 y9 t3 w0
               ·exact FQ.g17 _k43 11 k4 k9 p2 ie lm high.eq y0 wax0 wax1 y6 q5 y4 y9 t3 t5 w0
             ·rcases step53 i (0) with t5|t5
              ·exact FQ.g17 _k43 12 k4 k9 p2 u8 lm high.eq y0 wax0 wax1 y6 q7 y4 y9 t3 t7 t5
              ·exact FQ.g17 _k43 13 k4 k9 p2 ie lm high.eq y0 wax0 wax1 y6 q6 y4 y9 t3 t7 t5
            ·exact False.elim (FQ.f6 _k29 2 k1 k2 k3 hg lm q7 u0)
           ·exact False.elim (FQ.f2 _k26 4 un q5 m7)
       ·rcases h.vCases with q5|⟨q5,t4,m0,m1,w8,m6⟩
        ·rcases h.uCases with q6|⟨q6,t8,m2,x6,x7⟩
         ·rcases step53 p (304) with y4|y4
          ·rcases step53 T (340) with y9|y9
           ·rcases step53 k (213) with t3|t3
            ·exact False.elim (FQ.f11 _k33 1 k2 un ie lm high.eq high.w5 y0 wax0 q8 y4 y9 t3)
            ·exact FQ.g17 _k43 14 k4 k9 p2 u8 ie high.eq y0 wax0 wax1 q8 y6 q5 q6 y4 y9 t3
           ·rcases step53 k (213) with t3|t3
            ·exact FQ.g17 _k43 15 k4 k9 k2 p2 u8 ie high.eq high.w5 y0 wax0 wax1 q8 y6 q7 q6 t3
            ·exact FQ.g17 _k44 0 k4 k9 p2 u8 ie high.eq y0 wax0 wax1 q8 y6 q7 q5 q6 y4 t3
          ·rcases step53 k (213) with y9|y9
           ·exact FQ.g17 _k44 1 k4 k9 k2 p2 ie high.eq high.w5 y0 wax0 wax1 q8 y6 q7 q6 y4 y9
           ·exact FQ.g17 _k44 2 k4 k9 k0 k6 p2 u8 high.eq y0 wax0 wax1 q8 y6 q7 q5 q6 y9
         ·rcases step53 k (213) with y4|y4
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with y9|y9
           ·exact False.elim (FQ.f9 _k32 3 k2 ay ie lm high.eq y0 wax0 q7 y4 y9)
           ·rcases step53 r (172) with t3|t3
            ·exact False.elim (FQ.f7 _k30 0 k2 ya hg ie lm q7 y9 t3)
            ·exact FQ.g17 _k44 3 k4 k9 p2 u8 um ie high.eq high.w5 y0 wax0 wax1 q8 y6 q5 y4 t3
          ·rcases step53 r (172) with y9|y9
           ·exact False.elim (FQ.f5 _k28 0 hg high.eq wax0 m2 y4 y9)
           ·exact FQ.g17 _k44 4 k4 k9 k0 k6 p2 u8 um high.eq y0 wax0 wax1 q8 y6 q5 y4 y9
        ·exact False.elim (FQ.f1 _k25 0 q3 w8)
    ·rcases fee73 with ⟨q0,q8,y8,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
      ·rcases step53 r (170) with q7|q7
       ·exact False.elim (FQ.f7 _k30 1 k2 k3 k8 hg lm high.eq y5 q7)
       ·rcases h.vCases with q5|⟨q5,t4,m0,m1,w8,m6⟩
        ·rcases step53 p (798) with q6|q6
         ·exact False.elim (FQ.f9 _k32 4 k1 k2 k3 high.eq y0 wax0 y5 t1 q1 q6)
         ·rcases step53 k (213) with y4|y4
          ·exact FQ.g17 _k44 5 k4 k9 p2 ut high.eq y0 wax0 wax1 q3 t0 y8 q1 q7 q5 q6 y4
          ·exact FQ.g17 _k44 6 k4 k9 k6 k8 p2 ut y0 wax1 q3 t1 q0 y8 q1 q7 q5 y4
        ·exact False.elim (FQ.f7 _k30 2 k1 k3 hg high.eq high.w2 q1 q5 t4)
      ·exact FQ.g17 _k44 7 k4 k9 k6 p2 ut ie high.eq y0 wax0 wax1 q3 y5 t0 t1 y8 q1
    ·rcases h.vCases with q0|⟨q0,q8,y8,y3,m8,x8⟩
     ·rcases fee73 with ⟨q1,q4,y6,_⟩
      ·rcases step53 i (0) with q7|q7
       ·rcases step53 k (213) with q5|q5
        ·exact False.elim (FQ.f8 _k31 9 lm high.eq y0 wax0 y5 q0 q7 q5)
        ·exact FQ.g17 _k44 8 k4 k9 k6 k8 p2 ut high.eq y0 wax0 wax1 q3 t0 t1 q0 y6 q5
       ·exact False.elim (FQ.f3 _k27 4 k1 y5 q0 q7)
     ·exact False.elim (FQ.f6 _k29 3 k1 k6 high.w2 t0 q0 q8)
    ·rcases fee73 with ⟨q0,q8,y8,_⟩
     ·exact FQ.g17 _k44 9 k4 k9 k0 k2 p2 ut ie lm high.eq y0 wax0 wax1 q3 y5 t1 y8
    ·rcases fee73 with ⟨q0,q8,y8,_⟩
     ·exact FQ.g17 _k44 9 k4 k9 k0 k2 p2 ut ie lm high.eq y0 wax0 wax1 q3 y5 t1 y8
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,y5⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1,w4⟩|⟨q3,y5,t0,t1,w4⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k25 0 q3 q0)
      ·rcases fee73 with ⟨q1,q4⟩
       ·exact FQ.g17 _k44 10 k4 k5 k9 k0 k6 p2 u8 av ie lm high.eq high.w2 y0 wax0 q8 q4
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k44 11 k4 k5 k9 k0 k2 p2 ut ie high.eq high.w2 y0 wax0 q3 y5 t1 q8
     ·rcases h.vCases with q0|⟨q0,q8,y8,y3,m8,x8⟩
      ·rcases fee73 with ⟨q1,q4⟩
       ·exact FQ.g17 _k44 12 k4 k5 k9 k1 k8 p2 ut lm high.eq y0 wax0 q3 y5 t1 q0 q4
      ·exact False.elim (FQ.f6 _k29 3 k1 k6 high.w2 t0 q0 q8)
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k44 13 k4 k5 k9 k0 k2 p2 ut ie lm high.eq y0 wax0 q3 y5 t1 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k44 13 k4 k5 k9 k0 k2 p2 ut ie lm high.eq y0 wax0 q3 y5 t1 q8
    ·rcases h.mains60 high with ⟨q3,y5⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1,w4⟩|⟨q3,y5,t0,t1,w4⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k25 0 q3 q0)
      ·rcases fee73 with ⟨q1,q4⟩
       ·exact FQ.g17 _k44 14 k4 k5 k9 k0 k6 p2 u8 av ie lm high.eq high.w2 y0 ge8 q8 q4
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k44 15 k4 k5 k9 k0 k2 p2 ut ie high.eq high.w2 y0 ge8 q3 y5 t1 q8
     ·rcases h.vCases with q0|⟨q0,q8,y8,y3,m8,x8⟩
      ·rcases fee73 with ⟨q1,q4⟩
       ·exact FQ.g17 _k45 0 k4 k5 k9 k1 k8 p2 ut lm high.eq y0 ge8 q3 y5 t1 q0 q4
      ·exact False.elim (FQ.f6 _k29 3 k1 k6 high.w2 t0 q0 q8)
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k45 1 k4 k5 k9 k0 k2 p2 ut ie lm high.eq y0 ge8 q3 y5 t1 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k45 1 k4 k5 k9 k0 k2 p2 ut ie lm high.eq y0 ge8 q3 y5 t1 q8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 y0 with q3|⟨q3,y5⟩|q3
   ·exact FQ.g17 _k45 2 k5 k9 k0 k6 p4 p2 u9 u6 un av ie la high.eq y0 t9 y2 q3
   ·exact FQ.g17 _k45 3 k9 k0 k6 p4 p2 u9 u6 un av ie la high.eq y0 t9 y2 q3 y5
   ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3,m8⟩|⟨q0,q8,y8,y3,m8⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k25 0 q0 q1)
     ·rcases splitGap53 h.q.hp (by decide) (170) with q7|q7
      ·exact FQ.g17 _k45 4 k5 k9 k8 p2 u8 av ie lm high.eq high.w2 y0 t9 y2 q3 q4 q7
      ·rcases h.vCases with q5|⟨q5,t4,m0,m1,w8,m6⟩
       ·rcases h.uCases with q6|⟨q6,t8,m2,x6,x7⟩
        ·rcases splitGap53 h.modT (by decide) (42) with y4|y4
         ·rcases step53 p (146) with y9|y9
          ·exact FQ.g17 _k45 5 k5 k9 k0 k6 p2 lm high.eq y0 t9 y2 q3 q4 q5 q6 y4 y9
          ·exact FQ.g17 _k45 6 k5 k9 k0 k6 p2 lm high.eq y0 t9 y2 q3 q4 q7 q5 q6 y9
         ·rcases step53 k (362) with y9|y9
          ·exact FQ.g17 _k45 7 k5 k9 k2 p2 u8 ie lm high.eq y0 t9 y2 q3 q4 q7 q6 y9
          ·exact FQ.g17 _k45 8 k5 k9 k0 k6 p2 u8 lm high.eq y0 t9 y2 q4 q7 q5 q6 y9
        ·rcases splitGap53 h.q.hp (by decide) (171) with y4|y4
         ·rcases step53 T (180) with y9|y9
          ·exact FQ.g17 _k45 9 k5 k9 p2 um ie lm high.eq y0 t9 y2 q3 q4 q5 m2 y4 y9
          ·exact FQ.g17 _k45 10 k5 k9 p2 u8 um ie lm high.eq y0 t9 y2 q3 q7 q5 m2 y9
         ·exact FQ.g17 _k45 11 k5 k9 k0 p2 u8 um ie high.eq high.w5 y0 t9 y2 q3 q4 q5 y4
       ·exact False.elim (FQ.f1 _k25 0 q0 w8)
    ·rcases splitGap53 h.q.hp (by decide) (170) with q1|q1
     ·rcases step53 p (373) with q7|q7
      ·exact False.elim (FQ.f9 _k32 5 k1 k2 k3 high.eq y0 q3 q8 y3 q1 q7)
      ·exact FQ.g17 _k45 12 k5 k9 k2 k8 p2 ut high.eq high.w2 y0 t9 y2 q3 q0 y8 q1 q7
     ·exact FQ.g17 _k45 13 k5 k9 k6 p2 ut ie high.eq y0 t9 y2 q3 q0 q8 y8 y3 q1
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·exact FQ.g17 _k45 14 k5 k9 k1 k8 p2 ut lm high.eq y0 t9 y2 q3 q0 q8 y3 q1
     ·exact False.elim (FQ.f6 _k29 3 k1 k6 high.w2 y8 q1 q4)
    ·exact FQ.g17 _k45 15 k5 k9 k0 k2 p2 ut ie lm high.eq y0 t9 y2 q3 q0 q8 y3
    ·exact FQ.g17 _k45 15 k5 k9 k0 k2 p2 ut ie lm high.eq y0 t9 y2 q3 q0 q8 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 y0 with q3|⟨q3,y5,t0⟩|q3
   ·exact FQ.g17 _k46 0 k5 k9 k0 k6 p4 p2 u9 u6 un av ie la high.eq y0 t9 y2 q3
   ·exact FQ.g17 _k46 1 k0 k6 p4 p5 p2 u9 ut av ie high.eq high.w2 y0 t9 y2 q3 y5 t0
   ·exact FQ.g17 _k46 2 k5 k9 k2 k3 p2 u8 ut av ie lm high.eq high.w2 y0 t9 y2 q3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k46 3 k5 k9 k0 k6 p4 p5 p2 u9 u6 ut av ie high.eq high.w2 y0 t9 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x227tr4
section ProofsLocalPay72PriceProofG25663x217tr1
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F660_2
open ProximityPrize.SubmissionBinaryLower.FQ.S
def ju:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)
def jv:=m 4 (a (s v3 v4) v7)
def jw:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def jx:=s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 15 v6)) (m 42 v0)
def jy:=a (a (a (a (a (a (a (m 28035890869 (s v0 v1)) (m 28035890869 v1)) (m (-39999997000) v2)) (m 5226569087 v3)) (m 19443186744 (s v4 v5))) (m (-24669755431) v6)) (m (-4263350467) (s v7 v5))) (m 675026912 v8)
def jz:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def jA:=a (a ju (k 21)) (m 15 v14)
def jB:=a (a ju (k 31)) (m 15 v14)
def jC:=m 2 (k 256)
def jD:=s (a (m 3 v6) v2) (m 2 v0)
def jE:=m 4 (a (s v4 v7) v5)
def jF:=m 3 (k 256)
def jG:=m 6 (k 256)
def jH:=s (m 8 v3) (m 4 v7)
def jI:=m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def jJ:=m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def jK:=s v10 (m 2 v5)
def jL:=m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)
def jM:=m 4 (a (s v0 v1) v2)
def jN:=m (-2) (k 256)
def jO:=m 2 (k 85)
def jP:=s v4 v6
def jQ:=m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v7))
def jR:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def jS:=m (-6) (k 256)
def jT:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def jU:=m 2 v11
def jV:=m 2 (a (k 85) z1)
def f9:=L (k 2) v0
def e9:=L v0 z0
def hw:=L jC v0
def i6:=E v0 (k 256)
def er:=L (k 256) v0
def fo:=L (m 4 v0) v1
def j0:=L v1 (k 256)
def j4:=L v1 jC
def jb:=L v1 jF
def jk:=L (k 2) v1
def gH:=L (s v1 (m 2 v0)) (m 4 z0)
def c:=L z0 v0
def h0:=L (m 4 (a (k 87) z1)) (s v1 (m 2 v0))
def ha:=L v1 z0
def hh:=L v0 (a z1 (s v0 v1))
def ho:=L (s v0 v1) (m 2 z0)
def hp:=L (a (s v0 (m 2 v1)) z1) v2
def hq:=L v2 (s v0 (m 2 v1))
def hu:=L jC jM
def hv:=L jM (k 256)
def gh:=E jM jC
def gj:=L jF jM
def hz:=E v1 (s (a (m 2 v0) v2) v3)
def hA:=E (m 4 (a (s v4 v3) v1)) jG
def hD:=L (k 3) v2
def hH:=L (a (k 213) z1) v4
def hL:=L v3 (k 172)
def cy:=L v0 z1
def hY:=L (k 256) v1
def i0:=E v2 (s (a (m 2 v1) v3) v4)
def i7:=E (m 4 (a (s v5 v4) v2)) jF
def ig:=E v3 z1
def im:=L (k 4) (s (m 2 v5) v2)
def iu:=L (s v4 v0) (m 2 (k 115))
def da:=L (a v1 v0) z1
def J:=L z0 v2
def dL:=L (k 256) v3
def iG:=L (a v1 v0) v4
def iH:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def iI:=L v5 (k 170)
def N:=L z0 v1
def db:=L (a v2 v1) z1
def iJ:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def iK:=L (s v4 v0) jO
def iL:=L (k 3) v5
def iM:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def iN:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def iO:=E v4 z1
def gC:=E v5 z1
def iP:=L (s v1 v2) v1
def iQ:=L (a v4 v0) v5
def iR:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def iS:=L jV (s v6 v5)
def iT:=L (m 2 (a z1 z1)) (s v1 v2)
def iU:=L v6 (k 172)
def iV:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def iW:=E v6 (s (a (m 2 v3) v2) v4)
def iX:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def iY:=L v4 (k 170)
def iZ:=L (a v1 v2) z1
def j1:=E v4 (s (a (m 2 v3) v5) v6)
def j2:=L v4 (s (a (m 2 v6) v1) (m 4 v2))
def gD:=L (s v6 v0) jO
def bp:=E v2 z1
def cP:=L z0 v3
def fp:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fq:=L (s (m 2 v5) (m 2 v2)) v6
def fr:=L v5 (a v7 v2)
def j3:=E jE (k 256)
def fs:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def j5:=E jE jC
def j6:=L jF jE
def ft:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def es:=L (k 256) v6
def gE:=L (a v7 z1) v5
def fu:=E v5 (s (a (m 2 v6) v2) v7)
def j7:=E jE (m 0 (k 256))
def j8:=E jE (m 1 (k 256))
def j9:=E jE (m 5 (k 256))
def ja:=L v4 (k 165)
def jc:=L (a (a (s (s (s (m 8 v0) (m 4 v1)) (k 34)) (m 31 v2)) v3) v4) v5
def jd:=E v1 (s (a (m 2 v6) v3) v7)
def je:=L (m 5 v1) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v2)) (k 2))
def gF:=E v6 (k 256)
def jf:=E (m 4 (a (s v0 v7) v1)) jG
def jg:=L (s v7 v4) jO
def jh:=L (a (k 170) z1) v7
def ji:=L v5 (k 286)
def x:=L v2 z0
def jj:=L (a v1 v0) v2
def jl:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def jm:=E v6 (s (a (m 2 v4) v5) v3)
def gG:=E v4 (k 256)
def jn:=E (m 4 (a (s v7 v3) v6)) jG
def jo:=L v7 (k 212)
def jp:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def jq:=E v5 (s (a (m 2 v2) v3) v1)
def jr:=E v2 (k 256)
def js:=E (m 4 (a (s v6 v1) v5)) jG
def jt:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def g6:=L v7 z0
def gI:=L v6 (k 213)
def I:=L z0 v4
def gJ:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def gK:=L (k 256) v7
def gL:=E v6 (s (a (m 2 v7) v3) v8)
def gM:=E (m 4 (a (s v5 v8) v6)) jF
def gN:=L (s v8 v0) (m 2 (k 114))
def gO:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def gP:=L (a v3 v0) v7
def gQ:=E v5 (s (a (m 2 v6) v1) v8)
def gR:=E (m 4 (a (s v4 v8) v5)) jF
def gS:=L v8 (k 230)
def gT:=L (m 2 (a (k 114) z1)) (s v8 v7)
def gU:=L v1 (a z1 (s v1 v2))
def gV:=L (a v3 v0) v4
def gW:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def gX:=E v7 (s (a (m 2 v6) v1) v5)
def gY:=E (m 4 (a (s v8 v5) v7)) jG
def gZ:=L jV (s v5 v4)
def g7:=L v8 (k 213)
def h1:=L (s v1 v2) (m 2 z1)
def h2:=E v3 (s (a (m 2 v4) v5) v6)
def h3:=E (m 4 (a (s v7 v6) v3)) jG
def h4:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def h5:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def h6:=L v8 (k 798)
def h7:=E v2 (s (a (m 2 v3) v4) v5)
def h8:=E v3 (k 256)
def h9:=E (m 4 (a (s v6 v5) v2)) jG
def hb:=L (s (a (a (s (m 5 (a (a (s (m 8 v6) (m 4 v2)) v4) v0)) (m 4 v7)) (m 10 v1)) (m 48 v8)) (k 28)) v9
def hc:=L (s v5 v0) jO
def hd:=L v9 (k 286)
def he:=L (a z0 z1) v8
def hf:=L v7 (k 355)
def hg:=L (a (k 212) z1) v6
def g8:=L (a v2 v0) v3
def g9:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def ga:=E v7 (s (a (m 2 v5) v6) v4)
def gb:=E v5 (k 256)
def gc:=E (m 4 (a (s v8 v4) v7)) jG
def gd:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def hi:=L (s v4 v3) jO
def bY:=L (a (k 170) z1) v4
def hj:=L v9 (k 355)
def hk:=L v10 (k 271)
def hl:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def hm:=L v10 (k 304)
def hn:=L v9 (k 340)
def d:=T (a (a (a (a (a jy (m 603108941 v9)) (m 897731317 v10)) (m 1695472548 v11)) (m 1031410637 v12)) (m 1062961759 v13)) z0
def b:=L z0 v8
def j:=L z0 v11
def V:=L z0 v9
def B:=L z0 v10
def bA:=L z0 v5
def bS:=L (a v6 v5) (a v4 v0)
def bg:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def y:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dw:=L z0 (a (a v3 v7) v0)
def gf:=E (a (s v3 v4) v7) z0
def e:=L z0 v12
def b2:=L z0 v13
def b8:=L (k 256) v11
def bK:=L (m 0 (k 256)) v13
def f:=L (n (k 256)) v12
def g:=L (m 2 v5) v10
def bw:=L (a v2 v5) z1
def ea:=L v5 (a v3 v0)
def b6:=L (a (a v6 v0) v2) z1
def fa:=L (m 2 v2) (a v3 v0)
def gg:=L jv (n (k 256))
def hr:=L jN v13
def hs:=L jv jN
def ht:=L (a jS (m 1 jv)) v13
def i:=L z0 v6
def bo:=L (a v0 v2) z1
def eb:=L (a (a (s (s jH (k 34)) (m 31 v0)) v14) v6) v9
def cK:=L (a v2 (m 3 v5)) v14
def o:=E jv (k 256)
def cv:=L (s (a (a (s (m 5 (a (a jH v14) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def D:=L (m (-3) (k 256)) v13
def bh:=L (s (a (s (m 5 (a (a jH v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def b9:=L v14 (a (a (m 2 v4) v0) z1)
def bZ:=L v6 v4
def l:=L v10 z0
def cw:=L v3 (s v14 (m 2 v7))
def bB:=E v14 z1
def W:=L v5 z0
def bD:=E v6 z0
def bC:=L (k 2) v4
def cL:=L (a v4 (m 2 v7)) (m 2 v14)
def ec:=L (s jw (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bL:=L v14 z1
def fb:=L z0 (a jA jT)
def fc:=L z0 (a jA jQ)
def d6:=L z0 (a jA jR)
def ed:=L z0 (a jA jL)
def fd:=L z0 (a (m 6 jA) jI)
def fe:=L z0 (a (m 12 jA) jJ)
def bH:=L (s jw (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def dx:=L z0 (a jB jT)
def cM:=L v6 z0
def dy:=L z0 (a jB jR)
def dz:=L z0 (a jB jL)
def dA:=L z0 (a (m 6 jB) jI)
def dB:=L z0 (a (m 12 jB) jJ)
def gi:=L v7 (a v4 v0)
def dC:=L v14 (m 2 v4)
def bM:=L v6 z1
def ee:=L (s jw (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def bE:=L (s jw (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def hx:=L z0 (a jB jQ)
def bN:=L (s jw (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def ff:=L z0 v14
def bT:=E jv jC
def bj:=L jS v13
def bU:=L jF jv
def h:=T (a (a (a (a (a (a (a jy (m 40000000120 v6)) (m 603108941 v9)) (m 897731317 v10)) (m (-10503412900) v11)) (m 1695472548 v12)) (m 1031410637 v13)) (m 1062961759 v14)) z0
def U:=L (n (k 256)) v13
def hy:=L (n v0) v3
def b7:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def cf:=L (s v11 (k 256)) v8
def A:=L (a v0 v2) v6
def dD:=L (s jU v0) v4
def gk:=L (a jS (m 1 jv)) v14
def bO:=L v5 z1
def be:=L jS v14
def ef:=L jC v11
def cx:=E v8 v11
def dE:=E v11 jF
def dF:=L jU (m 3 v8)
def fg:=L (m 4 (k 256)) v11
def fh:=L (m 4 (k 256)) v8
def hB:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def eg:=L v11 v4
def eh:=L (a (k 256) v6) v4
def hC:=L jC jv
def fi:=L (m 2 v5) (a v4 v0)
def cg:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def fj:=L (m 2 v2) v4
def M:=E v11 (k 256)
def hE:=L (m 4 (k 256)) v13
def gl:=L jG v14
def dG:=E jv jF
def cN:=L (m (-4) (k 256)) v14
def hF:=L (a (k 230) z1) v4
def hG:=L jP (m 2 (k 115))
def gm:=L (m 2 (a (k 115) z1)) jP
def d7:=E jv (m 5 (k 256))
def ch:=L (m 0 (k 256)) v14
def gn:=L (m 2 (a (k 89) z1)) jP
def hI:=L (m 4 (a z0 z1)) jK
def bf:=L (a v2 (m 3 v5)) v15
def hJ:=L jv z0
def dH:=L (a jU v15) (a v7 v4)
def bV:=L z0 v15
def bk:=L (a (a (s (s jH (k 34)) (m 31 v0)) v15) v6) v9
def fk:=L v7 v4
def hK:=L (m 5 (k 256)) jv
def cn:=L (m 7 (k 256)) jv
def ei:=L (s (m 4 v11) (m 2 (a v4 v0))) v15
def hM:=L v15 (k 256)
def ej:=L jC v13
def hN:=L v15 jC
def hO:=L v15 (s (m 4 v11) (k 256))
def hP:=E v3 (s v4 v7)
def hQ:=L (s v15 (k 256)) v13
def hR:=L (a jN (m 2 v15)) v14
def hS:=L (a v4 z1) v7
def z:=E v7 (s (a jU v15) v4)
def fl:=L (k 2) v10
def ek:=L (k 3) v15
def hT:=L v3 (k 141)
def hU:=L (a (k 141) z1) v3
def go:=E v15 z1
def hV:=E jv (m 4 (k 256))
def ca:=L jN v14
def gp:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def hW:=L jP (m 2 (k 89))
def hX:=L (a (k 165) z1) v3
def gq:=L v15 z1
def gr:=L (k 2) v15
def fm:=L jz jD
def bx:=G (m 2 (s (m 3 v4) jU)) (a (m 3 (s v15 v0)) v6)
def bc:=E jv jG
def bm:=L (s (a (a (s (m 5 (a (a jH v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bd:=L (m (-3) (k 256)) v14
def cb:=L jP jO
def gs:=L jK (m 4 (k 86))
def hZ:=L v9 (k 322)
def i1:=L (a (k 322) z1) v9
def dI:=L v3 (k 213)
def co:=L (a (k 213) z1) v3
def gu:=L jK (m 4 (k 87))
def i2:=L v15 z0
def i3:=L (a z0 z1) v15
def gv:=L (a z0 z1) v0
def i4:=L (a (k 212) z1) v3
def gw:=L (m 4 (a (k 87) z1)) jK
def i5:=L (a (k 286) z1) v9
def gx:=L v9 (k 304)
def i8:=L v10 (k 340)
def dJ:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def bP:=L jV jP
def i9:=L (a (k 304) z1) v9
def ia:=L v10 (k 347)
def ib:=L (a (k 347) z1) v10
def gy:=L (a (k 172) z1) v4
def ic:=L jP (m 2 (k 86))
def ie:=L (m 2 (a (k 86) z1)) jP
def gz:=L jD jz
def ih:=L (a (k 798) z1) v9
def cO:=L (s (s (s jx (k 31)) (m 15 v15)) (m 20 jz)) (m 2 v9)
def d8:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def ii:=L (s (s (s jx (k 21)) (m 15 v15)) (m 20 jz)) (m 2 v9)
def ij:=L v9 (k 829)
def ik:=L (a (k 829) z1) v9
def il:=L (s (s (s jx (k 21)) (m 15 v15)) (m 20 jD)) (m 2 v9)
def el:=L (s (s (s jx (k 31)) (m 15 v15)) (m 20 jD)) (m 2 v9)
def em:=L jz z0
def en:=L (s (s (a (m 5 (a (a jH v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def cc:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def io:=L jK (m 4 (k 215))
def ip:=L (m 4 (a (k 215) z1)) jK
def iq:=L v3 (k 277)
def ir:=E jv (m 7 (k 256))
def it:=L (a (k 277) z1) v3
def gA:=L (k 2) jD
def eo:=L (m 8 (k 256)) jv
def d9:=E v11 jC
def iv:=L jv (m 9 (k 256))
def iw:=E jv (m 10 (k 256))
def ep:=L (m 11 (k 256)) jv
def ix:=L jv (m 15 (k 256))
def iy:=E jv (m 16 (k 256))
def iz:=L (m 17 (k 256)) jv
def dK:=L (m 4 (s (s (a v15 jU) v7) v4)) v16
def iA:=L v16 (k 256)
def iB:=L v16 jC
def iC:=L v16 jF
def gB:=L (s v16 (k 256)) v13
def iD:=L (a jN (m 2 v16)) v14
def iE:=L v15 (a z1 (s v15 v16))
def iF:=L (s v15 v16) (m 2 z0)
def q:Int:=4125642548
def r:Int:=4251847036
def t:Int:=6781890192
def w:Int:=2700107648
def b0:Int:=1206217882
def b1:Int:=2412435764
def b3:Int:=12376927644
def b4:Int:=12755541108
def b5:Int:=20345670576
def ba:Int:=3590925268
def bb:Int:=8100322944
def bi:Int:=26768747286
def bl:Int:=30359672554
def bn:=-17288747907
def bq:Int:=60719345108
def br:=-86443739535
def bs:Int:=13500538240
def bt:Int:=20628212740
def bu:Int:=21259235180
def bv:Int:=33909450960
def bz:Int:=603108941
def bF:Int:=7237307292
def bG:Int:=897731317
def bI:Int:=10772775804
def bJ:Int:=12663802244
def bQ:Int:=12653226072
def bR:Int:=1514704447
def bW:Int:=27327740308
def bX:Int:=71351283016
def cd:Int:=12062178820
def ce:Int:=44023542708
def ci:Int:=1100043949
def cj:Int:=133843736430
def ck:Int:=151798362770
def cl:Int:=159999988000
def cm:Int:=81983220924
def cp:Int:=1350053824
def cq:Int:=2062821274
def cr:Int:=2125923518
def cs:Int:=3390945096
def ct:Int:=80306241858
def cu:Int:=91079017662
def cz:Int:=1031410637
def cA:Int:=10453138174
def cB:Int:=17288747907
def cC:Int:=1795462634
def cD:Int:=222438644028
def cE:Int:=258625180488
def cF:Int:=307412062160
def cG:Int:=36825826612
def cH:Int:=5226569087
def cI:Int:=54655494696
def cJ:Int:=6665484060
def cQ:Int:=1062961759
def cR:Int:=11005885677
def cS:Int:=123769276440
def cT:Int:=127555411080
def cU:Int:=1695472548
def cV:Int:=203456705760
def cW:Int:=2224386440280
def cX:Int:=2572259266
def cY:Int:=32328147561
def cZ:Int:=479999964000
def d0:Int:=48712623044
def d1:Int:=51742031938
def d2:Int:=6003361032
def d3:Int:=675026912
def d4:Int:=74146214676
def d5:Int:=81003229440
def dc:=-104460360023
def dd:Int:=103141063700
def de:Int:=106296175900
def df:Int:=109784962404
def dg:Int:=110000010600
def dh:Int:=12470629828
def di:Int:=15179836277
def dj:Int:=1638134383160
def dk:Int:=169547254800
def dl:Int:=182158035324
def dm:Int:=18343142795
def dn:Int:=21552098374
def dp:Int:=24124357640
def dq:Int:=2693193951
def dr:Int:=36186536460
def ds:Int:=46033433816
def dt:Int:=5735565784
def du:Int:=61320978756
def dv:Int:=67502691200
def dM:=-2700107648
def dN:=-44023542708
def dO:=-505801140880
def dP:Int:=103996649568
def dQ:Int:=110332751136
def dR:Int:=132070628124
def dS:Int:=16200645888
def dT:Int:=17954626340
def dU:Int:=18093268230
def dV:Int:=24753855288
def dW:Int:=25311903201
def dX:Int:=25511082216
def dY:Int:=3618653646
def dZ:Int:=37959678216
def e0:Int:=40691341152
def e1:Int:=42013651600
def e2:Int:=49204958876
def e3:Int:=5955886482
def e4:Int:=61814952660
def e5:Int:=62084035856
def e6:Int:=73372571180
def e7:Int:=75202928
def e8:Int:=8437301067
def et:=-103732487442
def eu:=-17233291151
def ev:=-403540868755
def ew:Int:=107727758040
def ey:Int:=112074164376
def ez:Int:=12632074384
def eA:Int:=12663803844
def eB:Int:=13835320576
def eC:Int:=16874602134
def eD:Int:=1721181765
def eE:Int:=174189923948
def eF:Int:=1767304594980
def eG:Int:=181828762852
def eH:Int:=1821580353240
def eI:Int:=20930831892
def eJ:Int:=243833620172
def eK:Int:=24521757160
def eL:Int:=2785868617585
def eM:Int:=280020187304
def eN:Int:=283974886352
def eO:Int:=303596725540
def eP:Int:=305810040052
def eQ:Int:=366352938528
def eR:Int:=41516452023
def eS:Int:=45959518108
def eT:Int:=4799999640000
def eU:Int:=48393519710
def eV:Int:=547053623220
def eW:Int:=554662250460
def eX:Int:=5546622504600
def eY:Int:=5837915394
def eZ:Int:=59166295514
def f0:Int:=63825444296
def f1:Int:=657902434572
def f2:Int:=66908907384
def f3:Int:=67053659220
def f4:Int:=7181850536
def f5:Int:=75982813464
def f6:Int:=88052780181
def f7:Int:=91347735196
def f8:Int:=92615201072
def fv:=-51866243721
def fw:=-57758691241
def fx:=-8100322944
def fy:Int:=0xff9cefd5e8
def fz:Int:=101456524839
def fA:Int:=104105514420
def fB:Int:=108278828835
def fC:Int:=109387083712
def fD:Int:=1188015732580
def fE:Int:=133087524205
def fF:Int:=1364993337280
def fG:Int:=136638701540
def fH:Int:=141463569212
def fI:Int:=1517983627700
def fJ:Int:=1554931469340
def fK:Int:=160612483716
def fL:Int:=184887416820
def fM:Int:=185175815680
def fN:Int:=186252107568
def fO:Int:=188991171580
def fP:Int:=211781338800
def fQ:Int:=227646803030
def fR:Int:=227940480148
def fS:Int:=2330537222310
def fT:Int:=254137606560
def fU:Int:=2811983967420
def fV:Int:=301554470500
def fW:Int:=3245068170660
def fX:Int:=361865364600
def fY:Int:=3999999700000
def fZ:Int:=413936255504
def g0:Int:=4191143453020
def g1:Int:=420752930416
def g2:Int:=466511343256
def g3:Int:=799999940000
def g4:Int:=897263166668
def g5:Int:=914874686700
@[reducible] def c0:List FQ.C:=[p [f9,e9] [1,1],p [e9,f9] [1,1],p [hw,i6] [1,1]]
@[reducible] def c1:List FQ.C:=[p [er,fo,j0] [4,1,1],p [er,fo,j4] [4,1,1],p [er,fo,jb] [4,1,1],p [e9,jk,gH] [2,1,1],p [c,h0,ha] [2,1,1],p [hh,f9,ho] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [hp,hq] [1,1],p [hu,hv] [1,1],p [gh,gj] [1,1],p [gj,gh] [1,1]]
@[reducible] def c3:List FQ.C:=[p [er,hz,hA,hD,hH,hL] [8,-4,1,4,4,8]]
@[reducible] def c4:List FQ.C:=[p [cy,hY,i0,i7,ig,im,iu] [10,12,-6,1,-6,2,10],p [c,da,J,dL,iG,iH,iI] [3,2,3,4,1,1,6],p [cy,N,db,dL,iJ,iK,iL] [5,3,3,4,1,6,3],p [cy,N,iM,iN,iO,gC] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [c,iP,dL,iQ,iR,iS,iT,iU] [3,3,4,3,1,2,3,8],p [c,da,J,dL,iV,iW,iX,iY] [3,3,5,6,1,-1,1,9],p [cy,iZ,dL,j1,j2,gD,bp,gC] [3,1,2,-1,1,3,-5,-1]]
@[reducible] def c6:List FQ.C:=[p [c,N,db,cP,fp,fq,fr,j3,fs] [1,51,43,2,2,1,4,-1,1],p [c,N,db,cP,fp,fq,fr,j5,fs] [1,51,43,2,2,1,4,-1,1],p [c,N,db,cP,fp,fq,fr,j6,fs] [1,51,43,2,2,1,4,1,1],p [c,da,J,cP,ft,es,gE,fu,j7] [14,6,1,2,2,2,5,-1,1],p [c,da,J,cP,ft,es,gE,fu,j8] [14,6,1,2,2,2,5,-1,1],p [c,da,J,cP,ft,es,fu,j9,ja] [56,24,4,8,8,8,-4,-1,20],p [jc,jd,je,gF,jf,jg,jh,ji,x] [5,5,11,54,-10,27,28,5,210],p [c,da,jj,jl,jm,gG,jn,jo] [12,8,4,4,12,8,-3,12],p [cy,jp,jq,jr,js,jt,g6,gI] [14,4,12,8,-3,6,6,12]]
@[reducible] def c7:List FQ.C:=[p [cy,N,db,cP,I,gJ,gK,gL,gM,gN] [10,14,6,6,2,2,12,-6,1,10],p [c,N,J,gO,es,gP,gQ,gR,gS,gT] [14,6,2,2,12,6,-6,1,16,6],p [c,gU,gV,gW,gX,gF,gY,gZ,g7,h1] [3,1,3,1,4,4,-1,2,4,1],p [cy,N,db,h2,gG,h3,h4,h5,gD,h6] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c8:List FQ.C:=[p [cy,N,h7,h8,h9,hb,hc,hd,he,hf,hg] [20,40,20,40,15,4,40,4,192,16,220]]
@[reducible] def c9:List FQ.C:=[p [c,N,g8,g9,ga,gb,gc,gd,hi,bY,hj,hk] [21,30,21,55,180,140,-30,3,49,19,12,3],p [c,N,g8,g9,ga,hl,gb,gc,gd,hm,hn,g7] [292,80,292,92,316,80,584,-139,8,8,32,236]]
@[reducible] def c10:List FQ.C:=[p [d,b,c,j,V,B,bA,bS,bg,y,dw,gf,e,b2] [1,d3,13876213984,cU,bz,bG,10510078546,4669756931,10510078946,9489919554,400,-5226568687,cz,cQ],p [d,b,c,V,B,bA,bS,bg,y,dw,gf,e,b8,bK] [1,d3,13876213984,bz,bG,10510078546,4669756931,10510078946,9489919554,400,-5226568687,cz,cU,cQ],p [d,b,f,c,j,V,g,bw,ea,b6,fa,dw,gg,hr] [1,d3,cz,28035890469,cU,bz,bG,7706383249,5677990394,24669755431,3811929160,di,4860796686,cQ],p [d,b,f,c,V,g,bw,ea,b6,fa,dw,gg,b8,bK] [1,d3,cz,28035890469,bz,bG,7706383249,5677990394,24669755431,3811929160,di,4860796686,cU,cQ],p [d,b,f,c,j,V,g,bw,ea,b6,fa,dw,hs,ht] [1,d3,cz,28035890469,cU,bz,bG,7706383249,5677990394,24669755431,3811929160,di,3797834927,cQ]]
@[reducible] def c11:List FQ.C:=[p [d,b,f,i,J,bo,I,j,eb,cK,bg,y,o,cv,D] [4,w,q,34190324329,fz,eD,19839926559,t,bR,d2,16865974421,dg,eu,bG,r],p [d,b,f,i,J,bo,I,eb,cK,bg,y,o,cv,b8,bK] [4,w,q,34190324329,fz,eD,19839926559,bR,d2,16865974421,dg,eu,bG,t,r],p [d,b,f,i,J,bo,I,j,cK,bg,y,o,bh,cv,D] [12,bb,b3,114688608563,377075387973,eR,14078646267,b5,dr,23333243217,eQ,fw,bR,dq,b4],p [d,b,f,i,J,bo,I,cK,bg,y,o,bh,cv,b8,bK] [12,bb,b3,114688608563,377075387973,eR,14078646267,dr,23333243217,eQ,fw,bR,dq,b5,b4],p [d,b,f,j,b9,bZ,g,bS,b6,o,bh,l,cw,x,D] [12,bb,b3,b5,cD,eS,eZ,f0,eE,dc,b1,eU,cE,eP,b4],p [d,b,f,b9,bZ,g,bS,b6,o,bh,l,cw,x,b8,bK] [12,bb,b3,cD,eS,eZ,f0,eE,dc,b1,eU,cE,eP,b5,b4],p [d,b,f,c,j,B,o,bh,cw,bp,bB,W,bD,bC,D] [12,bb,b3,ey,b5,bI,dc,b1,cE,cZ,cD,dl,eN,eW,b4],p [d,b,f,c,B,o,bh,cw,bp,bB,W,bD,bC,b8,bK] [12,bb,b3,ey,bI,dc,b1,cE,cZ,cD,dl,eN,eW,b5,b4],p [d,b,f,i,J,I,j,g,y,o,l,cL,ec,D,bL] [4,w,q,17083195398,35337909784,37497422604,t,bl,109731127712,bn,bi,300811712,b0,r,bJ],p [d,b,f,i,J,I,j,b9,g,b6,y,o,l,D,fb] [4,w,q,84628425756,e2,dh,t,cd,bl,bJ,dQ,bn,bi,r,b0],p [d,b,f,i,J,j,b9,B,bA,bg,y,o,D,fc,d6] [20,bs,bt,117613679080,60152270800,bv,123629905320,dT,fO,246293948560,183782156840,br,bu,3165950561,2865138849],p [d,b,f,i,J,bo,I,j,g,y,o,l,cL,D,ed] [4,w,q,35778087052,956243596,bJ,18501719238,t,bl,d4,bn,bi,dU,r,b0],p [d,b,f,i,bo,I,j,b9,g,bg,y,o,l,D,fd] [12,bb,b3,45589001662,37991406732,75032791338,b5,dp,56326846596,34752171066,fN,fv,45554070792,b4,bz],p [d,b,f,i,bo,I,j,b9,g,bg,y,o,l,D,fe] [24,dS,dV,91178003324,f5,198314297956,e0,dp,160902408472,21255626852,g1,et,139356856864,dX,bz],p [d,b,f,i,J,bo,I,b9,g,y,o,l,ec,b8,bK] [4,w,q,17684818822,e2,bJ,dh,cd,bl,dQ,bn,bi,b0,t,r],p [d,b,f,i,J,I,j,g,y,o,l,bH,D,dx,bL] [20,bs,bt,350422751560,172177373240,fO,bv,ck,545647521440,br,cj,e7,bu,e3,e4]]
@[reducible] def c12:List FQ.C:=[p [d,b,f,i,I,j,b9,g,b6,y,o,l,D,x,d6] [4,w,q,12255352836,36594987468,t,cd,bl,bJ,e5,bn,bi,r,23168114044,b0],p [d,b,f,I,j,g,b6,y,o,l,bH,D,cM,x,ed] [4,w,q,48657166288,t,bl,601623424,e5,bn,bi,bz,r,2822370689,35230292864,bz],p [d,b,f,i,I,j,b9,g,b6,y,o,l,D,x,fd] [12,bb,b3,48828237328,df,b5,dp,cu,37991406732,fN,fv,ct,b4,69504342132,bz],p [d,b,f,i,I,j,b9,g,b6,y,o,l,D,x,fe] [24,dS,dV,145905189936,219569924808,e0,dp,dl,f5,g1,et,fK,dX,42511253704,bz],p [d,b,f,I,j,g,y,o,l,bH,D,cM,x,dy,bL] [20,bs,bt,308108901220,bv,ck,cF,br,cj,e7,bu,6930437360,fM,e3,e4],p [d,b,f,I,j,b9,g,y,o,l,D,cM,x,fc,d6] [20,bs,bt,246293948560,bv,123629905320,ck,183782156840,br,cj,bu,128680269480,432435626320,3165950561,2865138849],p [d,b,f,I,j,g,b6,y,o,l,bH,D,cM,x,dz] [4,w,q,48657166288,t,bl,601623424,e5,bn,bi,bz,r,2822370689,35230292864,bz],p [d,b,f,I,j,g,y,o,l,bH,D,cM,x,dA,bL] [20,bs,bt,298945998940,bv,ck,289086257600,br,cj,533348042,bu,18384065210,221827424800,916290228,52652050380],p [d,b,f,I,j,g,y,o,l,bH,D,cM,x,dB,bL] [20,bs,bt,291092082700,bv,ck,cF,br,cj,926043854,bu,11184641990,fM,425420463,44798134140],p [d,b,f,c,j,B,o,bH,D,cM,bp,bB,W,bC,g6] [4,w,q,61482412432,t,ba,bn,b0,r,92647932314,cl,dr,bq,146927738604,eB],p [d,b,f,i,j,g,bg,y,gi,o,l,bH,D,dC,dx] [20,bs,bt,264334064940,bv,86437096510,65361266260,394197568560,151449952880,br,68482470170,e7,bu,e4,e3],p [d,b,f,i,I,j,g,bg,y,o,l,bH,D,dC,dy] [20,bs,bt,85657470480,91891088060,bv,59210454930,92587907840,cF,br,41255828590,e7,bu,e4,e3],p [d,b,f,i,I,j,g,bg,y,o,l,bH,D,dC,dz] [20,bs,bt,70767754275,151449952880,bv,59210454930,92587907840,cF,br,41255828590,3053146169,bu,2256087840,2977943241],p [d,b,f,i,I,j,g,bg,y,o,l,bH,D,dC,dA] [20,bs,bt,92529647190,82728185780,bv,40884650370,110913712400,289086257600,br,22930024030,533348042,bu,52652050380,916290228],p [d,b,f,i,I,j,g,bg,y,o,l,cL,D,dC,dB] [24,dS,dV,129169410056,82535207488,e0,71052545916,111105489408,368894474592,et,49506994308,25929227912,dX,f5,bz],p [d,b,f,bM,c,b9,B,bA,b6,bg,y,o,bH,b8,bK] [4,w,q,7202609998,22351212028,dr,ba,bq,10890656632,bq,eB,bn,b0,t,r]]
@[reducible] def c13:List FQ.C:=[p [d,b,f,J,I,j,g,b6,bg,y,o,l,cL,ee,D] [4,w,q,ez,eA,t,eK,bJ,eY,d4,bn,eI,dU,b0,r],p [d,b,f,J,I,g,b6,bg,y,o,l,cL,ee,b8,bK] [4,w,q,ez,eA,eK,bJ,eY,d4,bn,eI,dU,b0,t,r],p [d,b,f,i,J,I,j,g,y,o,l,bE,D,dx,bL] [20,bs,bt,353618876000,174433461080,fO,bv,ck,547151580000,br,cj,37601464,bu,5993487946,62942996580],p [d,b,f,j,b9,bZ,g,b6,y,gi,o,l,x,D,fb] [4,w,q,t,cd,dh,bl,bJ,13233695552,97099055584,bn,bi,144993152292,r,b0],p [d,b,f,bo,I,j,b9,bZ,g,y,o,l,x,D,d6] [4,w,q,bJ,36186538060,t,cd,408449408,bl,e5,bn,bi,23168114044,r,b0],p [d,b,f,i,bo,I,j,g,y,o,l,bE,x,D,ed] [44,29701184128,45382068028,194533007042,103115288224,402544862148,74600792112,333956398094,779421824976,-190176226977,294456220146,dY,98040929824,46770317396,9649743056],p [d,b,f,i,bo,I,j,b9,g,y,o,l,x,D,fd] [12,bb,b3,10836830596,37991406732,df,b5,dp,cu,fN,fv,ct,69504342132,b4,bz],p [d,b,f,i,bo,I,j,b9,g,y,o,l,x,D,fe] [24,dS,dV,69922376472,f5,219569924808,e0,dp,dl,g1,et,fK,42511253704,dX,bz],p [d,b,f,I,j,bZ,g,y,o,l,x,D,hx,dy,bL] [20,bs,bt,303058537060,bv,5050364160,ck,cF,br,cj,fM,bu,e7,e3,e4],p [d,b,f,i,J,bo,I,j,b9,g,y,o,l,D,fb] [4,w,q,71964623512,e2,bJ,dh,t,cd,bl,dQ,bn,bi,r,b0],p [d,b,f,I,j,b9,g,b6,y,o,l,x,D,fc,d6] [20,bs,bt,203400525400,bv,80736482160,ck,42893423160,269569003160,br,cj,217968510520,bu,1021279403,5009810007],p [d,b,f,i,bo,I,j,g,y,o,l,bE,x,D,dz] [44,29701184128,45382068028,194533007042,103115288224,402544862148,74600792112,333956398094,779421824976,-190176226977,294456220146,dY,98040929824,46770317396,9649743056],p [d,b,f,I,j,bZ,g,y,o,l,bE,x,D,dA,bL] [500,337513456000,515705318500,7302056285930,847736274000,299597217650,3794959069250,7205822518320,-2161093488375,3346093410750,6933524546,5588353463360,531480879500,23973951784,1513640035040],p [d,b,f,i,I,j,g,y,o,l,bE,x,D,dB,bL] [260,175506997120,268166765620,12027109310,3895322337580,440822862480,1973378716010,3996356808080,-1123768613955,1739968573590,6482306978,2407285603840,276370057340,5993487946,758324076080],p [d,b,f,bo,I,j,b9,g,b6,y,o,l,x,D,d6] [4,w,q,12255352836,36594987468,t,cd,bl,408449408,e5,bn,bi,23168114044,r,b0],p [d,b,f,bM,b9,g,bS,b6,o,bh,l,bE,x,b8,bK] [100,dv,dd,fQ,dj,fV,g5,fD,ev,dt,fP,dn,fU,dk,de]]
@[reducible] def c14:List FQ.C:=[p [d,b,f,c,j,B,o,bE,bp,bB,W,bD,bC,D,dx] [20,bs,bt,364767720000,bv,dT,br,4597197964,828677768920,382114751580,eO,398714546500,918526611580,bu,1433891446],p [d,b,f,c,j,B,o,bE,bp,bB,W,bD,bC,D,dy] [20,bs,bt,cF,bv,dT,br,3880252241,g3,331928550970,eO,409468732345,846832039280,bu,2150837169],p [d,b,f,c,j,B,o,bE,bp,bB,W,bD,bC,D,dz] [20,bs,bt,cF,bv,dT,br,4597197964,g3,324759093740,eO,398714546500,832493124820,bu,1433891446],p [d,b,f,c,j,B,o,bE,bp,bB,W,bD,bC,D,dA] [40,27001076480,41256425480,600485209860,67818901920,35909252680,-172887479070,7760504482,1599999880000,649518187480,607193451080,804598550230,1664986249640,42518470360,716945723],p [d,b,f,c,j,B,o,bE,bp,bB,W,bD,bC,D,dB] [20,bs,bt,cF,bv,dT,br,4045701254,g3,330274060840,eO,406986997150,843523059020,bu,165449013],p [d,b,f,c,B,o,bh,bE,bp,bB,W,bD,bC,b8,bK] [100,dv,dd,fF,89773131700,ev,dt,dn,fY,dj,fI,fS,g0,dk,de],p [d,b,f,i,J,I,j,g,y,o,l,bN,D,dx,bL] [60,40501614720,61884638220,0xf6417a8608,521044295400,569981631860,101728352880,455395088310,1639950681440,-259331218605,401531209290,150405856,63777705540,17942862374,189957033660],p [d,b,f,i,J,bo,I,j,g,y,o,l,bN,D,ed] [20,bs,bt,97470728225,4781217980,63319011220,182974937340,bv,ck,370731073380,br,cj,1809326823,bu,4221762587],p [d,b,f,I,j,bZ,g,y,o,l,bN,x,D,dy,bL] [60,40501614720,61884638220,909927640460,101728352880,18911238880,455395088310,922236186480,-259331218605,401531209290,150405856,555527447040,63777705540,17942862374,189957033660],p [d,b,f,i,J,bo,I,j,g,y,o,l,bN,D,dz] [20,bs,bt,97470728225,4781217980,63319011220,182974937340,bv,ck,370731073380,br,cj,1809326823,bu,4221762587],p [d,b,f,I,j,bZ,g,y,o,l,bN,x,D,dA,bL] [380,256510226560,391936042060,5613351203130,644279568240,269295032690,2884168892630,5481971933560,-1642431051165,2543030992170,6933524546,4236054992880,403925468420,17942862374,1203061213180],p [d,b,f,I,j,bZ,g,y,o,l,bN,x,D,dB,bL] [400,270010764800,412564254800,6125993810980,678189019200,66265384620,3035967255400,6148241243200,-1728874790700,2676874728600,12964613956,3703516313600,425184703600,8971431187,1266380224400],p [d,b,f,bM,b9,g,bS,b6,o,bh,l,bN,x,b8,bK] [120,d5,cS,fE,cW,fX,fy,fJ,dO,cX,fT,cY,fW,cV,cT],p [d,b,f,c,j,B,o,bh,bN,bp,bB,W,bD,bC,D] [120,d5,cS,eF,cV,ew,dO,cX,cY,eT,cW,eH,eL,eX,cT],p [d,b,f,c,B,o,bh,bN,bp,bB,W,bD,bC,b8,bK] [120,d5,cS,eF,ew,dO,cX,cY,eT,cW,eH,eL,eX,cV,cT],p [d,b,f,i,J,I,ff,j,eb,b6,bg,y,bT,cv,bj] [4,w,q,44916547642,113463246903,10834885011,d2,t,bR,eD,25871015969,dg,eu,bG,r]]
@[reducible] def c15:List FQ.C:=[p [d,b,f,i,J,ff,j,cK,b6,bg,y,bT,bh,cv,bj] [12,bb,b3,170283706853,395846916329,9385764178,b5,26800772282,eR,37411889484,eQ,fw,bR,dq,b4],p [d,b,f,j,b9,bZ,g,bS,b6,bT,bh,l,cw,x,bj] [12,bb,b3,b5,cD,eS,eZ,f0,eE,dc,b1,eU,cE,eP,b4],p [d,b,f,c,j,B,bT,bh,cw,bp,bB,W,bD,bC,bj] [12,bb,b3,ey,b5,bI,dc,b1,cE,cZ,cD,dl,eN,eW,b4],p [d,b,f,i,J,bo,I,j,b9,g,y,bT,l,ec,bj] [4,w,q,17684818822,e2,bJ,dh,t,cd,bl,dQ,bn,bi,b0,r],p [d,b,f,bM,c,j,b9,B,bA,b6,bg,y,bT,bH,bj] [4,w,q,7202609998,22351212028,t,dr,ba,bq,10890656632,bq,eB,bn,b0,r],p [d,b,f,J,I,j,g,b6,bg,y,bT,l,cL,ee,bj] [4,w,q,ez,eA,t,eK,bJ,eY,d4,bn,eI,dU,b0,r],p [d,b,f,bM,j,b9,g,bS,b6,bT,bh,l,bE,x,bj] [100,dv,dd,fQ,dk,dj,fV,g5,fD,ev,dt,fP,dn,fU,de],p [d,b,f,c,j,B,bT,bh,bE,bp,bB,W,bD,bC,bj] [100,dv,dd,fF,dk,89773131700,ev,dt,dn,fY,dj,fI,fS,g0,de],p [d,b,f,bM,j,b9,g,bS,b6,bT,bh,l,bN,x,bj] [120,d5,cS,fE,cV,cW,fX,fy,fJ,dO,cX,fT,cY,fW,cT],p [d,b,f,c,j,B,bT,bh,bN,bp,bB,W,bD,bC,bj] [120,d5,cS,eF,cV,ew,dO,cX,cY,eT,cW,eH,eL,eX,cT],p [d,b,f,i,J,I,j,eb,cK,b6,bg,y,bU,cv,bj] [4,w,q,35911506094,fz,19839926559,t,bR,d2,eD,16865974421,dg,17233291151,bG,r],p [d,b,f,i,J,ff,j,cK,b6,bg,y,bU,bh,cv,bj] [12,bb,b3,170283706853,395846916329,9385764178,b5,26800772282,eR,37411889484,eQ,57758691241,bR,dq,b4],p [d,b,f,j,b9,bZ,g,bS,b6,bU,bh,l,cw,x,bj] [12,bb,b3,b5,cD,eS,eZ,f0,eE,104460360023,b1,eU,cE,eP,b4],p [d,b,f,c,j,B,bU,bh,cw,bp,bB,W,bD,bC,bj] [12,bb,b3,ey,b5,bI,104460360023,b1,cE,cZ,cD,dl,eN,eW,b4],p [d,b,f,i,J,bo,I,j,b9,g,y,bU,l,ec,bj] [4,w,q,17684818822,e2,bJ,dh,t,cd,bl,dQ,cB,bi,b0,r],p [d,b,f,bM,c,j,b9,B,bA,b6,bg,y,bU,bH,bj] [4,w,q,7202609998,22351212028,t,dr,ba,bq,10890656632,bq,eB,cB,b0,r]]
@[reducible] def c16:List FQ.C:=[p [d,b,f,J,I,j,g,b6,bg,y,bU,l,cL,ee,bj] [4,w,q,ez,eA,t,eK,bJ,eY,d4,cB,eI,dU,b0,r],p [d,b,f,bM,j,b9,g,bS,b6,bU,bh,l,bE,x,bj] [100,dv,dd,fQ,dk,dj,fV,g5,fD,403540868755,dt,fP,dn,fU,de],p [d,b,f,c,j,B,bU,bh,bE,bp,bB,W,bD,bC,bj] [100,dv,dd,fF,dk,89773131700,403540868755,dt,dn,fY,dj,fI,fS,g0,de],p [d,b,f,bM,j,b9,g,bS,b6,bU,bh,l,bN,x,bj] [120,d5,cS,fE,cV,cW,fX,fy,fJ,505801140880,cX,fT,cY,fW,cT],p [d,b,f,c,j,B,bU,bh,bN,bp,bB,W,bD,bC,bj] [120,d5,cS,eF,cV,ew,505801140880,cX,cY,eT,cW,eH,eL,eX,cT],p [h,U,c,bo,hy,N,b7,e,V,B,bw,cf,b8,A,dD,gk] [1,cz,28128778606,9443902310,9455409261,11503431,11503431,cU,bz,bG,di,d3,20554293428,15330244689,15191339708,cQ],p [h,U,c,N,b7,e,V,bO,g,bw,cf,b8,A,o,dD,be] [4,q,62132292836,bQ,bQ,t,b1,5471389616,ba,48066104956,w,107431598408,du,ci,e6,r],p [h,U,c,N,b7,e,V,bO,g,bw,A,o,dD,ef,cx,be] [4,q,62132292836,bQ,bQ,t,b1,5471389616,ba,48066104956,du,ci,e6,107431598408,dM,r],p [h,U,c,N,b7,e,V,bO,g,bw,A,o,dD,dE,dF,be] [12,b3,186396878508,dZ,dZ,b5,bF,16414168848,bI,144198314868,183962936268,3300131847,220117713540,-319594687576,w,b4],p [h,U,c,N,b7,e,V,bO,g,bw,A,o,dD,fg,fh,be] [4,q,62132292836,bQ,bQ,t,b1,5471389616,ba,48066104956,du,ci,e6,104731490760,w,r],p [h,c,N,e,V,bO,g,bw,cf,A,hB,eg,eh,hC,b2,be] [2,87945252140,4744959777,cs,b0,16601901904,cC,10166845382,cp,50853309510,4744959777,19656771976,15447860355,240804655,cq,cr],p [h,b,i,c,N,b7,e,V,B,fi,A,cg,fj,M,hE,gl] [2,cp,18979846148,33592749583,cH,cH,cs,b0,cC,di,11680643230,ci,21506449313,21006825800,cq,cr],p [h,b,U,c,N,b7,e,V,B,M,dG,cN,hF,x,W,hG] [4,w,q,74183885260,bQ,bQ,t,b1,ba,e1,ci,r,134693549936,fC,bq,du],p [h,b,U,i,c,N,b7,e,V,B,M,dG,cN,x,W,gm] [4,w,q,134693549936,74183885260,bQ,bQ,t,b1,ba,e1,ci,r,fC,bq,e6],p [h,b,U,i,c,N,b7,e,V,A,M,d7,ch,gn,W,hI] [4,w,q,25306466224,183570968972,bQ,bQ,t,b1,fC,e1,ci,r,e6,53537494572,ba]]
@[reducible] def c17:List FQ.C:=[p [h,U,i,c,N,b7,e,V,B,bA,bf,cf,b8,A,hJ,dH,gk] [4,q,cI,cG,bW,bW,t,b1,ba,bX,ce,w,48733541464,cJ,4185454031,ce,r],p [h,U,i,c,bV,N,b7,e,V,B,bf,cf,b8,A,o,dH,be] [12,b3,f8,eG,bX,cm,cm,b5,bF,bI,bq,bb,146200624392,f7,dW,dR,b4],p [h,U,i,c,bV,N,b7,e,V,B,bf,A,o,dH,ef,cx,be] [12,b3,f8,eG,bX,cm,cm,b5,bF,bI,bq,f7,dW,dR,146200624392,fx,b4],p [h,U,i,c,bV,N,b7,e,V,B,bf,A,o,dH,dE,dF,be] [12,b3,f8,eG,bX,cm,cm,b5,bF,bI,bq,f7,dW,dR,-143500516744,w,b4],p [h,U,i,c,bV,N,b7,e,V,B,bf,A,o,dH,fg,fh,be] [12,b3,f8,eG,bX,cm,cm,b5,bF,bI,bq,f7,dW,dR,138100301448,bb,b4],p [h,U,bM,c,e,B,bk,bw,bf,cf,A,eg,eh,fk,bU,be] [4,q,28616041800,fH,t,ba,b1,53482037816,b1,w,fA,39313543952,11756058100,f2,10051440615,r],p [h,U,bM,c,e,B,bk,bw,bf,cf,A,eg,eh,fk,hK,be] [4,q,28616041800,fH,t,ba,b1,53482037816,b1,w,fA,39313543952,11756058100,f2,10051440615,r],p [h,U,bM,c,e,B,bk,bw,bf,cf,A,eg,eh,fk,cn,be] [4,q,28616041800,fH,t,ba,b1,53482037816,b1,w,fA,39313543952,11756058100,f2,10051440615,r],p [h,b,i,c,N,b7,e,V,g,bw,b8,A,cg,b2,ei,hM,cN] [2,cp,2735694808,28330451610,cH,cH,cs,b0,cC,bi,52365745380,27924794570,ci,cq,dm,dm,cr],p [h,b,i,c,N,b7,e,V,g,bw,b8,A,cg,ej,ei,hN,ch] [2,cp,2735694808,28330451610,cH,cH,cs,b0,cC,bi,52365745380,27924794570,ci,cq,dm,dm,cr],p [h,b,i,c,N,b7,e,V,g,bw,A,cg,M,ej,ei,hO,ch] [2,cp,2735694808,28330451610,cH,cH,cs,b0,cC,bi,27924794570,ci,21006825800,cq,dm,dm,cr],p [h,c,e,V,g,bw,fi,cf,A,hP,cg,fj,hQ,ef,hR,ei] [2,42410697201,cs,b0,cC,1343950912,12712398187,cp,30660489378,-10453138174,6326613036,11344550783,cq,5601901264,cr,6314668310],p [h,b,J,N,b7,e,V,B,bA,bf,b8,A,hS,z,bT,b2,be] [12,bb,575632429974,173464542232,173464542232,b5,bF,bI,351275831010,177811288778,229581622756,183962936268,228703303270,-177811288778,71052563855,b3,b4],p [h,b,U,J,N,b7,e,V,bO,b8,A,z,dG,cN,fl,ek,hT] [24,dS,dV,795642282392,346929084464,346929084464,e0,14474614584,364316070648,459163245512,367925872536,-355622577556,27753476075,dX,21545551608,355622577556,457406606540],p [h,b,U,i,c,e,V,bO,b8,z,dG,cN,x,fl,ek,hU] [8,5400215296,8251285096,122641957512,224287126952,13563780384,4824871528,121438690216,37411387016,-60719345108,23706537211,8503694072,319999976000,f4,bq,fG],p [h,b,U,c,e,B,bk,A,z,M,dG,cN,bp,go,W,gm] [4,w,q,285978886132,t,ba,b1,248620831340,f2,175831466368,-10051440615,r,-88620843340,64496471620,bq,fL]]
@[reducible] def c18:List FQ.C:=[p [h,b,i,c,N,b7,e,V,B,bA,bf,b8,A,z,hV,b2,ca] [4,w,cI,cG,bW,bW,t,b1,ba,bX,ce,ds,cJ,dN,e8,q,r],p [h,b,U,J,N,e,V,B,bA,bf,b8,gp,z,d7,ch,hW,hX] [4,w,q,13163737408,56071781738,t,b1,ba,122341140688,61020161932,136098454002,28035890869,-89056052801,19518390950,r,89356869625,42908058410],p [h,b,U,i,c,e,V,B,A,z,M,d7,ch,gn,W,gq] [4,w,q,37959692296,272143551476,t,b1,ba,cl,dZ,117933008032,-5226569087,r,fG,bq,dZ],p [h,b,U,i,c,N,b7,e,V,B,b8,A,z,d7,ch,W,gr] [4,w,q,10631951988,80849369320,bW,bW,t,b1,ba,ds,50689026768,dN,e8,r,bq,ce],p [h,b,U,bM,J,N,b7,e,B,bk,b8,A,z,d7,ch,W,fm] [4,w,q,427764787028,340100211588,176285418780,176285418780,t,ba,b1,417521261592,27138416828,-229767456596,78091268775,r,bq,232179892360],p [h,b,U,i,c,N,b7,e,V,bO,bw,b8,z,d7,ch,fl,ek] [4,w,q,du,30160342552,bW,bW,t,b1,10030318340,50689026768,ds,dN,e8,r,ba,ce],p [h,b,e,bx,z,M,bc,b2,bm,bd,cb,bY,x,W,gs,hZ] [84,56702260608,142419694032,4345831436812,0xcde9cc77118,0xabb46fc7fd0,-2335274508627,86638493508,222551655780,89288787756,6746330269588,5795919959056,3359999748000,679184074452,814797192492,171890504736],p [h,b,e,bx,z,M,bc,b2,bm,bd,cb,bY,x,W,i1,dI] [48,32401291776,81382682304,620938666768,1916679879324,1853768910776,-374145885207,49507710576,bI,51022164432,1410654290860,2031558674116,1919999856000,620904383256,18176453364,814797192492],p [h,b,c,bV,e,M,b2,bm,bc,bd,cb,bY,x,W,gs,co] [4,w,fR,cd,t,e1,q,b1,16325529287,r,73383157576,85853787404,cl,d0,6058817788,182705824056],p [h,b,c,e,z,M,b2,bm,bc,bd,cb,gu,bY,x,W,i2] [4,w,fR,t,182705824056,407425299712,q,b1,-29350926727,r,73383157576,6058817788,451265435516,cl,d0,170643645236],p [h,b,e,bx,z,M,bc,b2,bm,bd,cb,gu,bY,x,W,i3] [12,bb,b5,fR,548117472168,310513978544,-88052780181,b3,bF,b4,448089952876,18176453364,214093905808,cZ,146137869132,171890504736],p [h,b,e,bk,A,z,M,bc,b2,bm,bd,bY,x,W,gv,i4] [4,w,t,bR,67324339788,d2,54020373664,8765871241,q,bG,r,d0,92675648212,d1,175603168623,dP],p [h,b,e,bk,bx,z,M,bc,b2,bd,cb,gw,bY,x,W,e9] [12,bb,b5,bF,64496471620,200726722152,269508512624,-30154321845,b3,b4,255696715180,bI,423380135920,cZ,fK,81415250484],p [h,b,e,A,bx,z,M,bc,b2,bd,gw,bY,x,W,i5,gv] [4,w,t,73974204828,bQ,dZ,67320103744,-5226569087,q,r,ba,bq,86025783172,53537494572,b1,148158090088],p [h,b,e,bk,A,z,M,bc,b2,bm,bd,x,W,gx,i8,co] [232,156606243584,393349631136,707538673292,5317477775980,1760861008132,5958513809064,1567920083185,239287267784,210664466968,246607128088,3962521528020,1415077346584,778281865948,634384202328,21571132425980],p [h,b,J,e,bk,A,z,dJ,M,bc,b2,bm,bd,bP,W,dI] [32,21600861184,2340085298660,54255121536,12117635576,3620085202660,48026888256,g4,4021215655984,-0xf4cf6c19b7,33005140384,f4,34014776288,1286964151020,fZ,3654342636796]]
@[reducible] def c19:List FQ.C:=[p [h,b,e,bk,A,z,M,bc,b2,bm,bd,bP,x,W,gx,co] [512,345613778944,868081944576,0xfe0d54844c,0xcb142b7a334,1665693378764,8709134162328,1794978893849,528082246144,114909608576,544236420608,4440689416296,6524530388172,6622980088064,g4,23181465978052],p [h,b,J,e,A,z,dJ,M,bc,b2,bm,bd,bP,W,i9,dI] [32,21600861184,2933849441884,54255121536,4213849345884,35909252680,0xfe0d54844c,4772509061696,-1302892926609,33005140384,f4,34014776288,1505081591388,fZ,12117635576,4757047474212],p [h,b,i,c,e,z,M,bc,b2,bm,bd,bP,x,W,co,ia] [2,cp,54989072522,113970240074,cs,6031089410,33069004620,6654992291,cq,b0,cr,18297493734,79999994000,18297493734,85321822618,3029408894],p [h,b,i,c,e,bk,z,M,bc,b2,bd,bP,x,W,co,ib] [2,cp,59813944050,18679027396,cs,b0,b0,23419261564,3036338645,cq,cr,27947236790,79999994000,bl,32248235810,cC],p [h,b,J,e,bk,bO,A,z,dJ,M,bc,b2,bm,bd,dI,gy] [16,10800430592,97572523480,27127560768,6058817788,206968127752,737572475480,24013444128,234137558164,1152631727312,-257608462741,16502570192,ba,17007388144,754701192548,428988050340],p [h,b,c,e,bk,bO,z,M,bc,b2,bm,bd,x,co,gy,ic] [4,w,fB,t,bR,d1,d2,54020373664,8765871241,q,bG,r,cl,dP,116036962832,67324339788],p [h,b,i,c,e,bk,bO,z,M,bc,b2,bm,bd,x,co,ie] [4,w,116036962832,fB,t,bR,d1,d2,54020373664,8765871241,q,bG,r,cl,dP,d0],p [h,b,e,g,z,M,bc,b2,l,gz,bd,cb,bY,x,ih,dI] [2,cp,cs,di,28035890869,77078607538,-11886270201,cq,13384373643,28035890869,cr,86732271116,145127834539,51964103131,b0,37091942630],p [h,b,c,bV,e,g,M,b2,l,cO,bc,bd,cb,bY,x,co] [4,w,61482412432,cd,t,bl,e1,q,bi,b0,4263350467,r,du,73791608584,cl,86208393496],p [h,b,i,c,e,g,z,M,bc,b2,l,cO,bd,bP,x,gq] [4,w,246208395576,61482412432,t,bl,86208393496,214430438592,bn,q,bi,b0,r,fL,cl,d4],p [h,b,e,g,A,z,M,bc,b2,l,d8,bd,bP,x,ii,ij] [124,83703337088,210238595952,941149849174,1441411166384,3515673604098,8333770407796,-1332943078397,127894918988,829831165866,2344754167398,131807258116,1885214992346,3518588461616,117091943670,159398378656],p [h,b,i,c,e,g,z,M,bc,b2,l,d8,bd,x,gr,ik] [12,bb,47324234728,336430690428,b5,cu,-22759666892,80521621016,-15679707261,b3,ct,fG,b4,cZ,159398368432,bF],p [h,b,c,e,g,z,M,bc,b2,l,d8,bd,bP,x,fm,il] [4,w,126759723248,t,bl,49135286158,140284223916,bn,q,bi,69711762746,r,73668094806,192638643408,8514297768,b0],p [h,b,c,e,B,A,z,M,bc,b2,cO,bd,bP,bp,go,W] [4,w,307690808008,t,ba,246208395576,86208393496,214430438592,bn,q,b0,r,fL,-86208407576,d4,bq],p [h,b,c,bV,e,g,b8,z,bc,b2,l,fm,el,x,bd,co] [16,10800430592,491213564752,11868996180,27127560768,121438690216,4469870424,-86262238412,69279450849,16502570192,107074989144,26144526952,4824871528,762641909512,17007388144,553737769908],p [h,b,i,J,e,g,A,bx,z,M,bc,b2,l,em,en,bd] [12,bb,eM,f3,b5,cu,eV,eJ,f1,g2,-88052780181,b3,ct,df,bF,b4]]
@[reducible] def c20:List FQ.C:=[p [h,b,U,J,bV,e,bf,bx,z,cc,M,cn,bm,be,cb,io] [12,bb,b3,210994376468,123177881692,b5,d0,174417003696,387547042812,160570429356,203467025640,f6,bF,b4,394566476424,18176453364],p [h,b,U,bV,e,bk,bf,A,bx,z,cc,M,cn,be,cb,ip] [28,18900753536,28879497836,102028325120,47473231344,16887050348,124920820668,416918063584,177961396397,323822093751,144540257937,229894163114,70360084305,29762929252,207177234453,25136476876],p [h,b,U,i,c,e,bk,bx,z,M,cn,bm,be,bP,x,W] [4,w,q,150702512688,4282179267,t,bR,34665549856,dg,123351473376,17233291151,bG,r,d0,cl,d1],p [h,b,U,J,e,bk,bO,A,z,dJ,M,cn,bm,be,bP,iq] [32,21600861184,33005140384,2340085298660,54255121536,12117635576,fZ,3620085202660,48026888256,g4,4021215655984,0xf4cf6c19b7,f4,34014776288,1286964151020,3654342636796],p [h,b,U,i,c,e,bk,bO,z,M,ir,bm,be,x,ek,it] [8,5400215296,8251285096,134648679576,216557657670,13563780384,3029408894,103484063876,-36705900980,10615501240,29709898243,cC,8503694072,319999976000,d0,256705922180],p [h,b,U,J,bV,e,g,A,z,cc,M,cn,l,cO,be,cb] [4,w,q,163131109578,2776487326,t,bl,15440289570,9285691494,76922702002,60585034588,cB,bi,b0,r,45880689186],p [h,b,U,c,e,g,A,z,M,cn,l,d8,gz,cO,be,bP] [4,w,q,174919384100,t,bl,144478982556,49135286158,140284223916,cB,bi,21552101894,15521005444,b0,r,73668094806],p [h,b,U,c,bV,e,g,bx,z,M,cn,l,gA,el,x,be] [12,bb,b3,55200672058,18705944742,b5,cu,128630244870,330998253408,273516482136,51866243721,ct,55949011766,dY,608322048686,b4],p [h,b,U,i,J,e,g,A,bx,z,M,cn,l,em,en,be] [12,bb,b3,eM,f3,b5,cu,eV,eJ,f1,g2,f6,ct,df,bF,b4],p [h,b,U,i,c,e,bk,bf,A,bx,z,cc,M,eo,bm,be] [12,bb,b3,51356366788,218747216901,b5,4544113341,d1,257642711038,107026058462,287346226544,42653805256,272629174040,51699873453,dq,b4],p [h,b,U,i,c,J,e,g,z,cc,M,eo,l,d8,cO,be] [4,w,q,48803903020,12370349228,36448264816,t,bl,24579254556,49112063204,91172160712,cB,bi,12517075736,b0,r],p [h,b,U,c,bV,e,g,bx,z,M,eo,l,gA,el,x,be] [12,bb,b3,55200672058,18705944742,b5,cu,128630244870,330998253408,273516482136,51866243721,ct,55949011766,dY,608322048686,b4],p [h,b,U,i,J,e,g,A,bx,z,M,eo,l,em,en,be] [12,bb,b3,eM,f3,b5,cu,eV,eJ,f1,g2,f6,ct,df,bF,b4],p [h,U,i,c,N,b7,e,V,B,bA,bf,A,z,d9,cx,ca,iv] [4,q,cI,cG,bW,bW,t,b1,ba,bX,ce,cJ,dN,-48733541464,dM,r,e8],p [h,i,c,N,b7,e,V,B,bA,bf,A,z,d9,cx,ca,iw,b2] [4,cI,cG,bW,bW,t,b1,ba,bX,ce,cJ,dN,-48733541464,dM,r,e8,q],p [h,U,i,c,e,bk,bf,A,bx,z,cc,d9,cx,ca,ep,bm] [12,b3,51356366788,218747216901,b5,4544113341,d1,257642711038,107026058462,287346226544,42653805256,264528851096,fx,b4,51699873453,dq]]
@[reducible] def c21:List FQ.C:=[p [h,U,i,c,J,e,g,z,cc,d9,cx,ca,ep,l,d8,cO] [4,q,48803903020,12370349228,36448264816,t,bl,24579254556,49112063204,88472053064,dM,r,cB,bi,12517075736,b0],p [h,U,c,e,g,bw,A,z,cc,dJ,d9,cx,ca,ep,l,el] [4,q,37049894608,t,24737041192,11245262724,49713696852,-12062178820,30791346516,18320716688,88472053064,dM,r,cB,21146115924,b0],p [h,U,i,J,e,g,A,bx,z,d9,cx,ca,ep,l,em,en] [12,b3,eM,f3,b5,cu,eV,eJ,f1,458411020312,fx,b4,f6,ct,df,bF],p [h,U,i,c,N,b7,e,V,B,bA,bf,A,z,dE,dF,ca,ix] [12,b3,163966484088,110477479836,cm,cm,b5,bF,bI,214053849048,dR,19996452180,-132070628124,-143500516744,w,b4,dW],p [h,i,c,N,b7,e,V,B,bf,bx,z,cc,dE,dF,ca,iy,b2] [144,2310264896888,1941987728064,264604857690,264604857690,244148046912,86847687504,129273309648,728632141296,102709661672,-420503156280,993236998986,195843914800,32401291776,153066493296,-55854058287,148523131728],p [h,U,i,c,e,bk,g,bf,A,bx,z,cc,dE,dF,ca,iz] [12,b3,69310993128,49075997988,b5,bF,bI,53537494572,184028743044,62139492612,140118290556,60608431596,152319350168,w,b4,30154321845],p [h,U,i,c,J,N,b7,e,V,B,bf,gp,z,cc,fg,fh,ca] [6,6188463822,93907905374,77063280856,21824540938,17606144501,13753270021,10172835288,dY,5386387902,bl,1926437240,-32286109794,42186505335,1551742188,4050161472,6377770554]]
@[reducible] def c22:List FQ.C:=[p [h,b,i,c,N,b7,e,V,B,bA,bf,b8,A,cg,b2,dK,iA,cN] [4,w,cI,cG,cA,cA,t,b1,ba,bX,ce,ds,cJ,eC,q,cR,cR,r],p [h,b,i,c,N,b7,e,V,B,bA,bf,b8,A,cg,ej,dK,iB,ch] [4,w,cI,cG,cA,cA,t,b1,ba,bX,ce,ds,cJ,eC,q,cR,cR,r],p [h,b,i,c,N,b7,e,V,B,bA,bf,b8,A,cg,ej,dK,iC,ch] [4,w,cI,cG,cA,cA,t,b1,ba,bX,ce,ds,cJ,eC,q,cR,cR,r],p [h,b,i,c,N,b7,e,V,B,bf,ea,fi,cg,fj,gB,M,dK,gl] [1,d3,15330244689,14224356191,1407802803,1407802803,cU,bz,bG,q,2410963481,195972576,2327063404,10467444812,cz,2252127804,cz,cQ],p [h,i,c,N,b7,e,V,B,bA,bf,cf,A,cg,b2,gB,ef,iD,dK] [4,cI,cG,cA,cA,t,b1,ba,bX,ce,w,cJ,eC,1623450943,2502191605,48733541464,r,cR],p [h,b,i,c,e,bk,iE,z,M,bc,b2,bm,bd,bP,x,W,iF] [4,w,324030261968,fB,t,bR,dP,dg,262013672800,eu,q,bG,r,256705922180,cl,d1,dP]]
end _F660_2
private theorem _k48:FQ.allOk 1 _F660_2.c0=true:=by decide +kernel
private theorem _k49:FQ.allOk 2 _F660_2.c1=true:=by decide +kernel
private theorem _k50:FQ.allOk 3 _F660_2.c2=true:=by decide +kernel
private theorem _k51:FQ.allOk 5 _F660_2.c3=true:=by decide +kernel
private theorem _k52:FQ.allOk 6 _F660_2.c4=true:=by decide +kernel
private theorem _k53:FQ.allOk 7 _F660_2.c5=true:=by decide +kernel
private theorem _k54:FQ.allOk 8 _F660_2.c6=true:=by decide +kernel
private theorem _k55:FQ.allOk 9 _F660_2.c7=true:=by decide +kernel
private theorem _k56:FQ.allOk 10 _F660_2.c8=true:=by decide +kernel
private theorem _k57:FQ.allOk 11 _F660_2.c9=true:=by decide +kernel
private theorem _k58:FQ.allOk 14 _F660_2.c10=true:=by decide +kernel
private theorem _k59:FQ.allOk 15 _F660_2.c11=true:=by decide +kernel
private theorem _k60:FQ.allOk 15 _F660_2.c12=true:=by decide +kernel
private theorem _k61:FQ.allOk 15 _F660_2.c13=true:=by decide +kernel
private theorem _k62:FQ.allOk 15 _F660_2.c14=true:=by decide +kernel
private theorem _k63:FQ.allOk 15 _F660_2.c15=true:=by decide +kernel
private theorem _k64:FQ.allOk 15 _F660_2.c16=true:=by decide +kernel
private theorem _k65:FQ.allOk 16 _F660_2.c17=true:=by decide +kernel
private theorem _k66:FQ.allOk 16 _F660_2.c18=true:=by decide +kernel
private theorem _k67:FQ.allOk 16 _F660_2.c19=true:=by decide +kernel
private theorem _k68:FQ.allOk 16 _F660_2.c20=true:=by decide +kernel
private theorem _k69:FQ.allOk 16 _F660_2.c21=true:=by decide +kernel
private theorem _k70:FQ.allOk 17 _F660_2.c22=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x217tr1:MixRules62 .psi 256 ⟨28035890869,28035890869,-39999997000,5226569087,19443186744,-24669755431,-4263350467,0,675026912,40000000120,603108941,897731317,-10503412900,1695472548,1031410637,0,0⟩ 1062961759:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u6:=h.pay.pole.1;have u8:=h.pay.floor;have u9:=h.pay.pos;have k0:=h.q.he.1;have k1:=h.q.he.2;have k2:=h.q.hv.1;have k3:=h.q.hv.2;have k4:=h.q.hc;have k5:=h.q.hL;have k6:=h.q.hi;have k7:=h.q.hr;have p1:=h.limit;have p2:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,y1,w9,x4⟩|⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1⟩
  ·have fee73:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1,w4⟩
   ·exact FQ.g14 _k58 0 k4 k6 p2 u9 u6 un ue ezr erz kwz q2 y1 t1
   ·exact FQ.g14 _k58 1 k4 k6 u9 u6 un ue ezr erz kwz q2 y1 t1 w4
  ·have fee73:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y5⟩|q3
   ·exact False.elim (FQ.f8 _k54 0 k0 k2 k3 h.b0 h.so az hz.hw q2 q3)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k48 0 q3 q0)
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·exact FQ.g15 _k59 0 k4 k5 k0 k2 k3 k7 p2 u8 av ezr erz q2 q8 q4
     ·exact FQ.g15 _k59 1 k4 k5 k0 k2 k3 k7 u8 av ezr erz q2 q8 q4 y6
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k48 0 q0 q1)
     ·rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·exact FQ.g15 _k59 2 k4 k5 k0 k2 k3 k7 p2 av ezr erz q2 q3 q4 q9
      ·exact FQ.g15 _k59 3 k4 k5 k0 k2 k3 k7 av ezr erz q2 q3 q4 q9 t2
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·exact FQ.g15 _k59 4 k4 k5 p2 p1 re ut ue ez q2 q3 q0 q8 q1 q9
      ·exact FQ.g15 _k59 5 k4 k5 p1 re ut ue ez q2 q3 q0 q8 q1 q9 t2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·exact FQ.g15 _k59 6 k4 k5 k6 p2 u6 q2 q3 q8 q1 q4 t6 ve vr q9
      ·exact FQ.g15 _k59 7 k4 k5 k6 u6 q2 q3 q8 q1 q4 t6 ve vr q9 t2
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,q9⟩|q7|q7|q7
      ·exact False.elim (FQ.f1 _k48 1 q0 q7)
      ·exact False.elim (FQ.f3 _k50 0 q8 q7)
      ·exact FQ.g15 _k59 8 k4 k5 k0 k2 k7 p2 ut erz q2 q0 y8 y3 q4 q7
      ·exact FQ.g15 _k59 9 k4 k5 k0 k2 k7 p2 p1 ut ez erz q2 q0 q4 q7
      ·exact FQ.g15 _k59 10 k4 k5 k0 k2 p2 p1 u6 un ezr erz q2 q4 q7 q9
      ·exact FQ.g15 _k59 11 k4 k5 k0 k2 k3 k7 p2 ut erz q2 q0 y8 q4 q7
      ·exact FQ.g15 _k59 12 k4 k5 k0 k3 k7 p2 p1 ut ezr erz q2 q0 q4 q7
      ·exact FQ.g15 _k59 13 k4 k5 k0 k3 k7 p2 p1 ut ezr erz q2 q0 q4 q7
     ·exact FQ.g15 _k59 14 k4 k5 k0 k2 k3 k7 p1 ut erz q2 q0 y3 q4 y6
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·rcases h.zero66 with q7|q7|q7|q7
      ·exact False.elim (FQ.f1 _k48 1 q0 q7)
      ·exact False.elim (FQ.f3 _k50 0 q8 q7)
      ·rcases h.vCases with q5|⟨q5,t4,m0,m1,w8,m6⟩
       ·rcases h.zero67 with q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k48 1 q0 q6)
        ·exact False.elim (FQ.f3 _k50 0 q8 q6)
        ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,m5⟩|y4|y4|y4
         ·exact False.elim (FQ.f1 _k48 1 q0 y4)
         ·exact False.elim (FQ.f3 _k50 0 q8 y4)
         ·exact FQ.g15 _k59 15 k4 k5 k0 k2 k7 p2 ut erz q2 q0 y3 q4 q6 y4
         ·exact FQ.g15 _k59 9 k4 k5 k0 k2 k7 p2 p1 ut ez erz q2 q0 q4 y4
         ·exact FQ.g15 _k60 0 k4 k5 k0 k7 p2 p1 ut ez erz q2 q0 q4 q5 m5
         ·exact FQ.g15 _k60 1 k4 k5 k7 p2 ut ez erz q2 q0 y3 q4 q7 q5 y4
         ·exact FQ.g15 _k60 2 k4 k5 k0 k7 p2 p1 ut ez erz q2 q0 q4 q5 y4
         ·exact FQ.g15 _k60 3 k4 k5 k0 k7 p2 p1 ut ez erz q2 q0 q4 q5 y4
        ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,m5⟩|y4|y4|y4
         ·exact False.elim (FQ.f1 _k48 1 q0 y4)
         ·exact False.elim (FQ.f3 _k50 0 q8 y4)
         ·exact FQ.g15 _k60 4 k4 k5 k7 p2 ut erz q2 q0 y3 q4 q7 q5 t8 y4
         ·exact FQ.g15 _k59 9 k4 k5 k0 k2 k7 p2 p1 ut ez erz q2 q0 q4 y4
         ·exact FQ.g15 _k60 5 k4 k5 k7 p2 p1 ut erz q2 q0 q4 q7 q5 y4 m5
         ·exact FQ.g15 _k60 1 k4 k5 k7 p2 ut ez erz q2 q0 y3 q4 q7 q5 y4
         ·exact FQ.g15 _k60 2 k4 k5 k0 k7 p2 p1 ut ez erz q2 q0 q4 q5 y4
         ·exact FQ.g15 _k60 3 k4 k5 k0 k7 p2 p1 ut ez erz q2 q0 q4 q5 y4
        ·exact FQ.g15 _k60 6 k4 k5 k7 p2 ut ez erz q2 q0 y3 q4 q7 q5 q6
        ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,m5⟩|y4|y4|y4
         ·exact False.elim (FQ.f1 _k48 1 q0 y4)
         ·exact False.elim (FQ.f3 _k50 0 q8 y4)
         ·exact FQ.g15 _k60 7 k4 k5 k7 p2 ut erz q2 q0 y3 q4 q7 q5 q6 y4
         ·exact FQ.g15 _k59 9 k4 k5 k0 k2 k7 p2 p1 ut ez erz q2 q0 q4 y4
         ·exact FQ.g15 _k60 5 k4 k5 k7 p2 p1 ut erz q2 q0 q4 q7 q5 y4 m5
         ·exact FQ.g15 _k60 1 k4 k5 k7 p2 ut ez erz q2 q0 y3 q4 q7 q5 y4
         ·exact FQ.g15 _k60 2 k4 k5 k0 k7 p2 p1 ut ez erz q2 q0 q4 q5 y4
         ·exact FQ.g15 _k60 3 k4 k5 k0 k7 p2 p1 ut ez erz q2 q0 q4 q5 y4
        ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,m5⟩|y4|y4|y4
         ·exact False.elim (FQ.f1 _k48 1 q0 y4)
         ·exact False.elim (FQ.f3 _k50 0 q8 y4)
         ·exact FQ.g15 _k60 8 k4 k5 k7 p2 ut erz q2 q0 y3 q4 q7 q5 q6 y4
         ·exact FQ.g15 _k59 9 k4 k5 k0 k2 k7 p2 p1 ut ez erz q2 q0 q4 y4
         ·exact FQ.g15 _k60 0 k4 k5 k0 k7 p2 p1 ut ez erz q2 q0 q4 q5 m5
         ·exact FQ.g15 _k60 1 k4 k5 k7 p2 ut ez erz q2 q0 y3 q4 q7 q5 y4
         ·exact FQ.g15 _k60 2 k4 k5 k0 k7 p2 p1 ut ez erz q2 q0 q4 q5 y4
         ·exact FQ.g15 _k60 3 k4 k5 k0 k7 p2 p1 ut ez erz q2 q0 q4 q5 y4
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
        exact FQ.g15 _k60 9 k4 k5 k6 p2 u6 q2 y3 q4 q7 q5 t4 m6 vr vw
      ·rcases h.zero67 with q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k48 1 q0 q5)
       ·exact False.elim (FQ.f3 _k50 0 q8 q5)
       ·exact FQ.g15 _k60 10 k4 k5 k0 p2 ut ezr erz hz.hw q2 q0 y3 q4 q7 q5
       ·exact FQ.g15 _k60 11 k4 k5 k0 k7 p2 ut ezr erz q2 q0 y3 q4 q7 t4
       ·exact FQ.g15 _k60 12 k4 k5 k0 k7 p2 ut ezr erz q2 q0 y3 q4 q7 q5
       ·exact FQ.g15 _k60 13 k4 k5 k0 k7 p2 ut ezr erz q2 q0 y3 q4 q7 q5
       ·exact FQ.g15 _k60 14 k4 k5 k0 k7 p2 ut ezr erz q2 q0 y8 q4 q7 q5
     ·exact FQ.g15 _k60 15 k4 k5 k1 k6 p1 u6 un ez ezr erz q2 y3 q4 y6
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·exact FQ.g15 _k61 0 k4 k5 k2 k7 p2 ut ez ezr erz q2 q0 y8 y3 q4
     ·exact FQ.g15 _k61 1 k4 k5 k2 k7 ut ez ezr erz q2 q0 y8 y3 q4 y6
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·rcases h.zero67 with q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k48 1 q0 q5)
       ·exact False.elim (FQ.f3 _k50 0 q8 q5)
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k48 1 q0 q6)
        ·exact False.elim (FQ.f3 _k50 0 q8 q6)
        ·exact FQ.g15 _k61 2 k4 k5 k0 k2 k7 p2 ut erz q2 q0 y3 q9 q5 q6
        ·exact FQ.g15 _k61 3 k4 k5 p2 p1 re ut ez erz hz.hw q2 q0 q1 q9 q6
        ·exact FQ.g15 _k61 4 k4 k5 k3 k7 p2 p1 re ut erz q2 q0 q1 q9 t8
        ·exact FQ.g15 _k61 5 k4 k5 k0 k3 k7 p2 ut erz q2 q0 y3 q1 q9 q6
        ·exact FQ.g15 _k61 6 k4 k5 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
        ·exact FQ.g15 _k61 7 k4 k5 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k48 1 q0 q6)
        ·exact False.elim (FQ.f3 _k50 0 q8 q6)
        ·exact FQ.g15 _k61 8 k4 k5 k7 p2 re ut erz q2 q0 q1 q9 q5 t4 q6
        ·exact FQ.g15 _k61 9 k4 k5 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
        ·exact FQ.g15 _k61 10 k4 k5 k7 p2 p1 ut ez erz q2 q0 q1 q9 q6 t8
        ·exact FQ.g15 _k61 5 k4 k5 k0 k3 k7 p2 ut erz q2 q0 y3 q1 q9 q6
        ·exact FQ.g15 _k61 6 k4 k5 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
        ·exact FQ.g15 _k61 7 k4 k5 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
       ·exact FQ.g15 _k61 11 k4 k5 k0 k3 k7 p2 ut erz q2 q0 y3 q1 q9 q5
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k48 1 q0 q6)
        ·exact False.elim (FQ.f3 _k50 0 q8 q6)
        ·exact FQ.g15 _k61 12 k4 k5 k7 p2 re ut erz q2 q0 y3 q1 q9 q5 q6
        ·exact FQ.g15 _k61 9 k4 k5 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
        ·exact FQ.g15 _k61 10 k4 k5 k7 p2 p1 ut ez erz q2 q0 q1 q9 q6 t8
        ·exact FQ.g15 _k61 5 k4 k5 k0 k3 k7 p2 ut erz q2 q0 y3 q1 q9 q6
        ·exact FQ.g15 _k61 6 k4 k5 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
        ·exact FQ.g15 _k61 7 k4 k5 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k48 1 q0 q6)
        ·exact False.elim (FQ.f3 _k50 0 q8 q6)
        ·exact FQ.g15 _k61 13 k4 k5 k0 k7 p2 ut erz q2 q0 y3 q1 q9 q5 q6
        ·exact FQ.g15 _k61 9 k4 k5 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
        ·exact FQ.g15 _k61 14 k4 k5 k3 k7 p2 p1 ut ez erz q2 q0 q1 q9 t8
        ·exact FQ.g15 _k61 5 k4 k5 k0 k3 k7 p2 ut erz q2 q0 y3 q1 q9 q6
        ·exact FQ.g15 _k61 6 k4 k5 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
        ·exact FQ.g15 _k61 7 k4 k5 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
      ·exact FQ.g15 _k61 15 k4 k5 k1 p1 ut ue ez q2 q3 q0 y3 q1 q9 t2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·rcases h.zero67 with q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k48 1 q0 q5)
       ·exact False.elim (FQ.f3 _k50 0 q8 q5)
       ·exact FQ.g15 _k62 0 k4 k5 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 q5
       ·exact FQ.g15 _k62 1 k4 k5 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 t4
       ·exact FQ.g15 _k62 2 k4 k5 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 q5
       ·exact FQ.g15 _k62 3 k4 k5 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 q5
       ·exact FQ.g15 _k62 4 k4 k5 k6 p2 u6 q2 y3 q1 q4 t6 ve vr q9 q5
      ·exact FQ.g15 _k62 5 k4 k5 k6 u6 q2 q3 y3 q1 q4 t6 ve vr q9 t2
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·rcases h.zero67 with q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k48 1 q0 q5)
       ·exact False.elim (FQ.f3 _k50 0 q8 q5)
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k48 1 q0 q6)
        ·exact False.elim (FQ.f3 _k50 0 q8 q6)
        ·exact FQ.g15 _k62 6 k4 k5 k0 k2 k7 p2 ut erz q2 q0 y3 q9 q5 q6
        ·exact FQ.g15 _k61 3 k4 k5 p2 p1 re ut ez erz hz.hw q2 q0 q1 q9 q6
        ·exact FQ.g15 _k61 4 k4 k5 k3 k7 p2 p1 re ut erz q2 q0 q1 q9 t8
        ·exact FQ.g15 _k62 7 k4 k5 k0 k2 k3 k7 p2 ut erz q2 q0 y3 q9 q6
        ·exact FQ.g15 _k61 6 k4 k5 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
        ·exact FQ.g15 _k61 7 k4 k5 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k48 1 q0 q6)
        ·exact False.elim (FQ.f3 _k50 0 q8 q6)
        ·exact FQ.g15 _k62 8 k4 k5 k7 p2 re ut erz q2 q0 y3 q1 q9 t4 q6
        ·exact FQ.g15 _k61 9 k4 k5 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
        ·exact FQ.g15 _k61 14 k4 k5 k3 k7 p2 p1 ut ez erz q2 q0 q1 q9 t8
        ·exact FQ.g15 _k62 7 k4 k5 k0 k2 k3 k7 p2 ut erz q2 q0 y3 q9 q6
        ·exact FQ.g15 _k61 6 k4 k5 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
        ·exact FQ.g15 _k61 7 k4 k5 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
       ·exact FQ.g15 _k62 9 k4 k5 k0 k2 k3 k7 p2 ut erz q2 q0 y3 q9 q5
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k48 1 q0 q6)
        ·exact False.elim (FQ.f3 _k50 0 q8 q6)
        ·exact FQ.g15 _k62 10 k4 k5 k7 p2 re ut erz q2 q0 y3 q1 q9 q5 q6
        ·exact FQ.g15 _k61 9 k4 k5 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
        ·exact FQ.g15 _k61 14 k4 k5 k3 k7 p2 p1 ut ez erz q2 q0 q1 q9 t8
        ·exact FQ.g15 _k62 7 k4 k5 k0 k2 k3 k7 p2 ut erz q2 q0 y3 q9 q6
        ·exact FQ.g15 _k61 6 k4 k5 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
        ·exact FQ.g15 _k61 7 k4 k5 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k48 1 q0 q6)
        ·exact False.elim (FQ.f3 _k50 0 q8 q6)
        ·exact FQ.g15 _k62 11 k4 k5 k7 p2 re ut erz q2 q0 y3 q1 q9 q5 q6
        ·exact FQ.g15 _k61 9 k4 k5 k0 k2 k3 k7 p2 p1 ut erz q2 q0 q9 q6
        ·exact FQ.g15 _k61 14 k4 k5 k3 k7 p2 p1 ut ez erz q2 q0 q1 q9 t8
        ·exact FQ.g15 _k62 7 k4 k5 k0 k2 k3 k7 p2 ut erz q2 q0 y3 q9 q6
        ·exact FQ.g15 _k61 6 k4 k5 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
        ·exact FQ.g15 _k61 7 k4 k5 k0 k3 k7 p2 p1 ut erz q2 q0 q1 q9 q6
      ·exact FQ.g15 _k62 12 k4 k5 k1 p1 ut ue ez q2 q3 q0 y3 q1 q9 t2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·exact FQ.g15 _k62 13 k4 k5 k6 p2 u6 q2 q3 y3 q1 q4 t6 ve vr q9
      ·exact FQ.g15 _k62 14 k4 k5 k6 u6 q2 q3 y3 q1 q4 t6 ve vr q9 t2
  ·have fee73:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y5⟩|q3
   ·exact False.elim (FQ.f8 _k54 1 k0 k2 k3 h.b0 h.so az hz.hw q2 q3)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k48 0 q3 q0)
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g15 _k62 15 k4 k5 k0 k2 k7 h.q.ha p2 u8 ez ezr erz q2 q8 q4
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k48 0 q0 q1)
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g15 _k63 0 k4 k5 k0 k2 h.q.ha p2 av ez ezr erz q2 q3 q4 q9
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g15 _k63 1 k4 k5 p2 p1 re ut ue ez q2 q3 q0 q8 q1 q9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g15 _k63 2 k4 k5 k6 p2 u6 q2 q3 q8 q1 q4 t6 ve vr q9
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g15 _k63 3 k4 k5 k0 k2 k3 k7 p2 p1 ut erz q2 q0 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g15 _k63 4 k4 k5 k1 k6 p2 p1 u6 un ez ezr erz q2 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g15 _k63 5 k4 k5 k2 k7 p2 ut ez ezr erz q2 q0 y8 y3 q4
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g15 _k63 6 k4 k5 k1 p2 p1 ut ue ez q2 q3 q0 y3 q1 q9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g15 _k63 7 k4 k5 k6 p2 u6 q2 q3 y3 q1 q4 t6 ve vr q9
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g15 _k63 8 k4 k5 k1 p2 p1 ut ue ez q2 q3 q0 y3 q1 q9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g15 _k63 9 k4 k5 k6 p2 u6 q2 q3 y3 q1 q4 t6 ve vr q9
  ·have fee73:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y5⟩|q3
   ·exact False.elim (FQ.f8 _k54 2 k0 k2 k3 h.b0 h.so az hz.hw q2 q3)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k48 0 q3 q0)
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g15 _k63 10 k4 k5 k0 k2 k7 p2 u8 av ez ezr erz q2 q8 q4
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k48 0 q0 q1)
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g15 _k63 11 k4 k5 k0 k2 h.q.ha p2 av ez ezr erz q2 q3 q4 q9
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g15 _k63 12 k4 k5 p2 p1 re ut ue ez q2 q3 q0 q8 q1 q9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g15 _k63 13 k4 k5 k6 p2 u6 q2 q3 q8 q1 q4 t6 ve vr q9
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g15 _k63 14 k4 k5 k0 k2 k3 k7 p2 p1 ut erz q2 q0 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g15 _k63 15 k4 k5 k1 k6 p2 p1 u6 un ez ezr erz q2 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g15 _k64 0 k4 k5 k2 k7 p2 ut ez ezr erz q2 q0 y8 y3 q4
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g15 _k64 1 k4 k5 k1 p2 p1 ut ue ez q2 q3 q0 y3 q1 q9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g15 _k64 2 k4 k5 k6 p2 u6 q2 q3 y3 q1 q4 t6 ve vr q9
    ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g15 _k64 3 k4 k5 k1 p2 p1 ut ue ez q2 q3 q0 y3 q1 q9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g15 _k64 4 k4 k5 k6 p2 u6 q2 q3 y3 q1 q4 t6 ve vr q9
  ·have fee73:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q3,y5,t0⟩|⟨q3,y5,t0⟩|⟨q3,y5⟩
   ·exact FQ.g14 _k58 2 k4 k5 k6 p2 u9 ut uv uk ez kz kwz q2 t0
   ·exact FQ.g14 _k58 3 k4 k5 k6 u9 ut uv uk ez kz kwz q2 y5 t0
   ·exact FQ.g14 _k58 4 k4 k5 k6 p2 u9 ut uv uk ez kz kwz q3 y5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u6:=h.pay.pole.1;have u8:=h.pay.floor;have u9:=h.pay.pos;have k0:=h.q.he.1;have k5:=h.q.hL;have k6:=h.q.hi;have p2:=h.cz;have p4:=h.b0;have p5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1,w9⟩|⟨q2,y1,w9⟩|⟨q2,y1⟩
  ·have fee73:=LocalBands73.low mix q2
   rcases hf with q3|q3
   ·rcases fee73 with ⟨q0,q8⟩
    ·exact FQ.g15 _k64 5 k5 k6 h.q.hv.2 h.q.hK p4 p5 p2 u9 u6 uv cm hg ie q3 q8
   ·rcases fee73 with ⟨q0,q8⟩
    ·exact FQ.g16 _k65 0 k5 k0 k6 p4 p5 p2 u9 u6 un av cm hg ie q2 q3 q8
  ·have fee73:=LocalBands73.one mix q2 (by decide)
   rcases hf with q3|q3
   ·rcases h.far1 hg more q2 with q0|q0
    ·rcases fee73 with ⟨q1,q4,y6⟩
     ·exact FQ.g15 _k64 6 k5 k6 p4 p5 p2 u9 um ut uv cm hg ie q2 q3 y6
    ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k48 2 q0 q1)
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g15 _k64 7 k5 k6 p4 p5 p2 u9 um ut uv ie q2 q3 q0 q4 t2
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g15 _k64 8 k5 k6 p4 p5 p2 u9 um ut uv ie q2 q3 q1 q4 t2
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g15 _k64 9 k5 k6 p4 p5 p2 u9 um ut uv ie q2 q3 q1 q4 t2
   ·rcases h.far1 hg more q2 with q0|q0
    ·rcases fee73 with ⟨q1,q4,y6⟩
     ·exact FQ.g16 _k65 1 k5 k0 k6 h.q.ha p4 p5 p2 u9 u6 av cm hg ie q2 q3 y6
    ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k48 2 q0 q1)
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g16 _k65 2 k5 k0 k6 h.q.ha p4 p5 p2 u9 u6 av ie q2 q3 q0 q4 t2
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g16 _k65 3 k5 k0 k6 h.q.ha p4 p5 p2 u9 u6 av ie q2 q3 q1 q4 t2
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g16 _k65 4 k5 k0 k6 h.q.ha p4 p5 p2 u9 u6 av ie q2 q3 q1 q4 t2
  ·have fee73:=LocalBands73.middle mix q2 (by decide) hp
   rcases id hp with q3|⟨q3,y5⟩|q3
   ·exact False.elim (FQ.f3 _k50 1 q2 q3)
   ·rcases fee73 with ⟨q0,q8,y8⟩|⟨q0,q8⟩
    ·exact FQ.g15 _k64 10 k6 p4 p2 u9 um ut uv cm ie ef gr her q2 y5 y8
    ·exact False.elim (FQ.f3 _k50 2 q3 q0)
   ·rcases fee73 with ⟨q0,q8,y8⟩|⟨q0,q8⟩
    ·exact False.elim (FQ.f3 _k50 3 q3 q0)
    ·exact FQ.g16 _k65 5 k5 h.q.he.2 k6 p2 u6 u8 uv av cm ie gr her hw q3 q8
  ·have fee73:=LocalBands73.high mix q2 (by decide) (by decide)
   rcases fee73 with ⟨q3,y5⟩
   ·exact FQ.g16 _k65 6 k5 h.q.he.2 k6 p2 u6 u8 uv av cm ie gr her hw q2 y5
  ·have fee73:=LocalBands73.high mix q2 (by decide) (by decide)
   rcases fee73 with ⟨q3,y5⟩
   ·exact FQ.g16 _k65 7 k5 h.q.he.2 k6 p2 u6 u8 uv av cm ie gr her hw q2 y5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u6:=h.pay.pole.1;have u9:=h.pay.pos;have k0:=h.q.he.1;have k4:=h.q.hc;have k6:=h.q.hi;have p2:=h.cz;have p4:=h.b0;have p5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q1,q4⟩:=mixCell
     exact FQ.g17 _k70 0 k4 k0 k6 p4 p5 p2 u9 u6 un av hg ie hs hL q3 q1 q4
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q1:=q3
      obtain ⟨q7,q9⟩:=mixCell
      exact FQ.g16 _k65 8 k4 k0 k6 p4 p5 p2 u9 ut uv hg ie hs hL q3 q7 q9
     ·have q1:=q3
      obtain ⟨q7,q9⟩:=mixCell
      exact False.elim (FQ.f2 _k49 0 hg q8 q7)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q1,q4,y6,w1⟩:=mixCell
     exact FQ.g17 _k70 1 k4 k0 k6 p4 p5 p2 u9 u6 un av hg ie hs wax1 q3 q1 w1
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q1:=q3
      obtain ⟨q7,q9,t2,w3⟩:=mixCell
      exact FQ.g16 _k65 9 k4 k0 k6 p4 p5 p2 u9 ut uv hg ie hs wax1 q3 q7 w3
     ·have q1:=q3
      obtain ⟨q7,q9,t2,w3⟩:=mixCell
      exact False.elim (FQ.f2 _k49 1 hg q8 q7)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q1,q4,y6,w1⟩:=mixCell
     exact FQ.g17 _k70 2 k4 k0 k6 p4 p5 p2 u9 u6 un av hg ie hs wax1 q3 q1 w1
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q1:=q3
      obtain ⟨q7,q9,t2,w3⟩:=mixCell
      exact FQ.g16 _k65 10 k4 k0 k6 p4 p5 p2 u9 ut uv ie hs y0 wax1 q3 q0 w3
     ·have q1:=q3
      obtain ⟨q7,q9,t2,w3⟩:=mixCell
      exact False.elim (FQ.f2 _k49 2 hg q8 q7)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q1,q4,y6⟩:=mixCell
     exact FQ.g17 _k70 3 k4 k0 k6 p4 p5 p2 u9 u6 av uk ur hs rv lmu y0 q3 y6
    ·have q0:=q3
     obtain ⟨q1,q4,y6⟩:=mixCell
     exact FQ.g15 _k64 11 k4 k0 k6 p4 p5 p2 u9 u6 ur ie hs rv y0 wax0 y6
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·exact FQ.g17 _k70 4 k0 k6 p4 p5 p2 u9 u6 un av cm ie hs hL lmu2 y0 y2 q3
   ·exact FQ.g16 _k65 11 k6 p2 u9 ut uv ur cm ie hk hs rv lmu2 y0 y2 q3
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u6:=h.pay.pole.1;have u8:=h.pay.floor;have u9:=h.pay.pos;have k0:=h.q.he.1;have k1:=h.q.he.2;have k2:=h.q.hv.1;have k3:=h.q.hv.2;have k4:=h.q.hc;have k5:=h.q.hL;have k6:=h.q.hi;have k8:=h.q.ha;have p2:=h.cz;have p4:=h.b0;have p5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,t9⟩|⟨y0,t9⟩|⟨y0,t9⟩
  ·have both73:=mainBands73 (by decide) (one y0) (mainY y0) (mainY y0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k54 3 k2 k3 k8 p4 p5 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k54 4 k2 k3 k8 p4 p5 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q3,y5,t0⟩
    ·exact FQ.g16 _k65 12 k4 k2 p4 p5 p2 u9 u6 un av hg ie hw high.eq wax0 wax1 t0
   ·rcases fee73 with ⟨q3,y5⟩
    ·rcases step53 r (230) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (114) with q1|q1
      ·exact False.elim (FQ.f9 _k55 0 k1 k2 k3 k8 p4 p5 hg high.eq wax0 q1)
      ·exact False.elim (FQ.f9 _k55 1 k2 k8 p4 p5 hg ie high.eq wax0 q0 q1)
     ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
      ·rcases h.uCases with q7|⟨q7,q9,t2,w3,x9⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with q5|q5
        ·exact FQ.g15 _k64 12 k4 k5 k6 p4 p5 p2 u9 u6 y0 wax0 y5 q0 q1 q7 q5
        ·exact FQ.g15 _k64 13 k4 k5 k0 k6 p4 p5 p2 u9 u6 y0 wax0 y5 q1 q7 q5
       ·rcases step53 k (141) with q5|q5
        ·exact FQ.g16 _k65 13 k4 k5 k2 p4 p5 p2 u9 um hg ie high.eq wax0 y5 q9 t2 q5
        ·exact FQ.g16 _k65 14 k4 k5 k0 k6 p2 u9 um hg high.eq wax0 y5 q1 q9 t2 q5
      ·rcases splitGap53 h.q.hp (by decide) (115) with q7|q7
       ·exact False.elim (FQ.f6 _k52 0 k1 hg high.eq wax0 q4 w1 q7)
       ·exact FQ.g16 _k65 15 k4 k5 k6 p2 u6 u8 ie high.eq y0 wax0 y5 q1 q4 t6 q7
   ·rcases fee73 with ⟨q3,y5,t0,t1⟩
    ·exact FQ.g16 _k66 0 k4 k0 k6 p4 p5 p2 u9 u6 un av hg ie high.eq wax0 wax1 t1
   ·rcases fee73 with ⟨q3,y5,t0⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
     ·rcases step53 k (165) with q1|q1
      ·exact False.elim (FQ.f8 _k54 5 k2 k3 k8 p4 p5 hg high.eq wax0 q1)
      ·exact FQ.g16 _k66 1 k4 k5 k2 p4 p2 u9 u6 un av hg la high.eq wax0 t0 q0 q1
     ·rcases h.uCases with q1|⟨q1,q4,y6,w1,w6⟩
      ·rcases h.highCash64 high with ⟨q7,q9⟩|q7|⟨q7,q9,t2,w3⟩|⟨q7,q9,t2,w3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
        ·exact False.elim (FQ.f2 _k49 3 q1 q7 q5)
        ·exact FQ.g15 _k64 14 k4 k5 k0 k6 p4 p5 p2 u9 ie y0 wax0 t0 q0 q1 q5
       ·exact FQ.g16 _k66 2 k4 k5 k0 k6 p2 u9 u6 ie high.eq y0 wax0 t0 q0 q1 q7
       ·exact FQ.g16 _k66 3 k4 k5 k0 k6 p4 p5 p2 u9 u6 hg ie high.eq wax0 t0 q1 q9
       ·exact FQ.g16 _k66 4 k4 k5 k1 k2 p4 p5 p2 u6 u8 hg ie high.eq wax0 t0 q1 t2
      ·exact FQ.g16 _k66 5 k4 k5 k0 k6 p4 p5 p2 u9 um uv hg high.eq wax0 t0 q4 y6
   ·rcases h.mains60 high with ⟨q3,y5⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1,w4⟩|⟨q3,y5,t0,t1,w4⟩
    ·rcases h.cash67 with q0|⟨q0,q8⟩
     ·exact False.elim (FQ.f1 _k48 0 q3 q0)
     ·rcases fee73 with ⟨q1,q4,y6,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with q7|q7
       ·rcases splitGap53 h.modT (by decide) (87) with q5|q5
        ·rcases step53 r (170) with q6|q6
         ·exact False.elim (FQ.f6 _k52 1 k2 k3 k8 hg ie lm q6)
         ·rcases h.vCases with y4|⟨y4,m5,x1,x2,m4,x3⟩
          ·rcases h.uCases with y9|⟨y9,m9,m3,x0,m7⟩
           ·rcases splitGap53 h.modT (by decide) (86) with t3|t3
            ·rcases step53 p (322) with t7|t7
             ·exact FQ.g16 _k66 6 k4 p2 lm high.eq y0 wax0 wax1 q8 y6 q7 q6 y4 y9 t3 t7
             ·rcases step53 k (213) with t5|t5
              ·exact FQ.g16 _k66 7 k4 p2 lm high.eq y0 wax0 wax1 q8 y6 q7 q6 y4 y9 t7 t5
              ·exact FQ.g16 _k66 8 k4 k6 k8 p2 y0 wax1 q8 q1 y6 q7 q6 y4 y9 t3 t5
            ·rcases step53 a (0) with t7|t7
             ·exact FQ.g16 _k66 9 k4 k6 p2 high.eq y0 wax1 q8 q1 y6 q7 q5 q6 y4 y9 t7
             ·exact FQ.g16 _k66 10 k4 p2 lm high.eq y0 wax0 wax1 q8 y6 q7 q5 q6 y4 y9 t7
           ·exact False.elim (FQ.f6 _k52 2 k1 k2 k3 hg lm q7 m3)
          ·exact False.elim (FQ.f1 _k48 0 q3 m4)
        ·rcases step53 r (170) with q6|q6
         ·exact False.elim (FQ.f6 _k52 1 k2 k3 k8 hg ie lm q6)
         ·rcases h.vCases with y4|⟨y4,m5,x1,x2,m4,x3⟩
          ·rcases h.uCases with y9|⟨y9,m9,m3,x0,m7⟩
           ·rcases step53 p (286) with t3|t3
            ·rcases step53 i (0) with t7|t7
             ·exact False.elim (FQ.f8 _k54 6 u8 high.eq high.w5 y0 wax0 q7 q6 t3 t7)
             ·rcases step53 T (355) with t5|t5
              ·rcases step53 p (271) with w0|w0
               ·exact False.elim (FQ.f11 _k57 0 k2 un ie lm high.eq y0 wax0 q8 q7 q6 t5 w0)
               ·rcases step53 k (212) with w7|w7
                ·exact False.elim (FQ.f8 _k54 7 k2 k3 ie lm high.eq y0 wax0 w7)
                ·exact False.elim (FQ.f10 _k56 0 k1 un high.eq y0 wax0 q8 q7 t3 t7 t5 w7)
              ·rcases step53 k (212) with w0|w0
               ·exact False.elim (FQ.f8 _k54 7 k2 k3 ie lm high.eq y0 wax0 w0)
               ·exact FQ.g16 _k66 11 k4 p2 u8 ie high.eq y0 wax0 wax1 q8 y6 q6 y4 y9 t7 w0
            ·rcases step53 i (0) with t7|t7
             ·exact FQ.g16 _k66 12 k4 p2 u8 lm high.eq y0 wax0 wax1 y6 q7 q5 q6 y4 y9 t7
             ·exact FQ.g16 _k66 13 k4 p2 ie lm high.eq y0 wax0 wax1 y6 q5 q6 y4 y9 t3 t7
           ·exact False.elim (FQ.f6 _k52 2 k1 k2 k3 hg lm q7 m3)
          ·exact False.elim (FQ.f2 _k49 4 un q5 m4)
       ·rcases h.vCases with q5|⟨q5,t4,m0,m1,w8,m6⟩
        ·rcases h.uCases with q6|⟨q6,t8,m2,x6,x7⟩
         ·rcases step53 p (304) with y4|y4
          ·rcases step53 T (340) with y9|y9
           ·rcases step53 k (213) with t3|t3
            ·exact False.elim (FQ.f11 _k57 1 k2 un ie lm high.eq high.w5 y0 wax0 q8 y4 y9 t3)
            ·exact FQ.g16 _k66 14 k4 p2 u8 ie high.eq y0 wax0 wax1 q8 y6 q5 q6 y4 y9 t3
           ·rcases step53 k (213) with t3|t3
            ·exact FQ.g16 _k66 15 k4 k2 p2 u8 ie high.eq high.w5 y0 wax0 wax1 q8 y6 q7 q6 t3
            ·exact FQ.g16 _k67 0 k4 p2 u8 ie high.eq y0 wax0 wax1 q8 y6 q7 q5 q6 y4 t3
          ·rcases step53 k (213) with y9|y9
           ·exact FQ.g16 _k67 1 k4 k2 p2 ie high.eq high.w5 y0 wax0 wax1 q8 y6 q7 q6 y4 y9
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with t3|t3
            ·exact FQ.g17 _k70 5 k4 k0 k6 p2 u8 ay high.eq y0 wax0 wax1 q8 y6 q7 q5 q6 t3
            ·rcases step53 T (347) with t7|t7
             ·exact FQ.g16 _k67 2 k4 k0 k6 p2 high.eq y0 wax0 wax1 q8 y6 q7 q5 q6 y9 t7
             ·exact FQ.g16 _k67 3 k4 k0 k6 p2 u8 high.eq y0 wax0 wax1 y6 q7 q5 q6 y9 t7
         ·rcases step53 k (213) with y4|y4
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with y9|y9
           ·exact False.elim (FQ.f9 _k55 2 k2 ay ie lm high.eq y0 wax0 q7 y4 y9)
           ·rcases step53 r (172) with t3|t3
            ·exact False.elim (FQ.f7 _k53 0 k2 ya hg ie lm q7 y9 t3)
            ·exact FQ.g16 _k67 4 k4 k2 p2 u8 um ie high.eq high.w5 y0 wax0 wax1 q8 y6 y4 t3
          ·rcases step53 r (172) with y9|y9
           ·exact False.elim (FQ.f5 _k51 0 hg high.eq wax0 m2 y4 y9)
           ·rcases splitGap53 h.q.hp (by decide) (86) with t3|t3
            ·exact FQ.g16 _k67 5 k4 k6 p2 u8 um high.eq y0 wax0 wax1 q8 y6 q5 y4 y9 t3
            ·exact FQ.g16 _k67 6 k4 k0 k6 p2 u8 um high.eq y0 wax0 wax1 q8 y6 q5 y4 t3
        ·exact False.elim (FQ.f1 _k48 0 q3 w8)
    ·rcases fee73 with ⟨q0,q8,y8,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
      ·rcases step53 r (170) with q7|q7
       ·exact False.elim (FQ.f7 _k53 1 k2 k3 k8 hg lm high.eq y5 q7)
       ·rcases h.vCases with q5|⟨q5,t4,m0,m1,w8,m6⟩
        ·rcases step53 p (798) with q6|q6
         ·exact False.elim (FQ.f9 _k55 3 k1 k2 k3 high.eq y0 wax0 y5 t1 q1 q6)
         ·rcases step53 k (213) with y4|y4
          ·exact FQ.g16 _k67 7 k4 p2 ut high.eq y0 wax0 wax1 q3 t0 y8 q1 q7 q5 q6 y4
          ·exact FQ.g16 _k67 8 k4 k6 k8 p2 ut y0 wax1 q3 t1 q0 y8 q1 q7 q5 y4
        ·exact False.elim (FQ.f7 _k53 2 k1 k3 hg high.eq high.w2 q1 q5 t4)
      ·rcases h.vCases with q7|⟨q7,q9,t2,w3,x9,u1⟩
       ·rcases h.highCash64 high with ⟨q5,t4⟩|q5|⟨q5,t4,m0,m1⟩|⟨q5,t4,m0,m1⟩
        ·exact False.elim (FQ.f1 _k48 1 q3 q5)
        ·exact FQ.g16 _k67 9 k4 k0 k6 p2 ut high.eq y0 wax0 wax1 q3 t1 y8 q1 q7 q5
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
         ·exact False.elim (FQ.f2 _k49 5 ay t4 q6)
         ·rcases step53 p (829) with y4|y4
          ·exact FQ.g16 _k67 10 k4 p2 ut ie high.eq y0 wax0 wax1 q3 y5 y8 q1 q7 m1 y4
          ·exact FQ.g16 _k67 11 k4 k0 k6 p2 ut high.eq y0 wax0 wax1 q3 y5 y8 q7 t4 y4
        ·exact FQ.g16 _k67 12 k4 k6 p2 ut high.eq y0 wax0 wax1 q3 y5 y8 q1 q7 m0 m1
       ·exact FQ.g16 _k67 13 k4 k6 p2 u6 ie high.eq y0 wax0 wax1 t1 y8 q1 q7 q9 u1
    ·rcases h.vCases with q0|⟨q0,q8,y8,y3,m8,x8⟩
     ·rcases fee73 with ⟨q1,q4,y6,_⟩
      ·rcases step53 k (213) with q7|q7
       ·exact False.elim (FQ.f8 _k54 8 k1 lm high.eq y0 wax0 y5 q0 q7)
       ·exact FQ.g16 _k67 14 k4 k6 k8 p2 ut hg high.eq wax0 wax1 q3 t0 t1 q0 y6 q7
     ·exact False.elim (FQ.f6 _k52 3 k1 k6 high.w2 t0 q0 q8)
    ·rcases fee73 with ⟨q0,q8,y8,_⟩
     ·exact FQ.g16 _k67 15 k4 k0 k2 p2 ut ie lm high.eq y0 wax0 wax1 q3 y5 t1 y8
    ·rcases fee73 with ⟨q0,q8,y8,_⟩
     ·exact FQ.g16 _k67 15 k4 k0 k2 p2 ut ie lm high.eq y0 wax0 wax1 q3 y5 t1 y8
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,y5⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1,w4⟩|⟨q3,y5,t0,t1,w4⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k48 0 q3 q0)
      ·rcases fee73 with ⟨q1,q4⟩
       ·rcases splitGap53 h.q.hp (by decide) (85) with q7|q7
        ·rcases splitGap53 h.modT (by decide) (215) with q5|q5
         ·exact FQ.g16 _k68 0 k4 k5 k2 k8 p2 av lm high.eq high.w2 y0 wax0 q8 q4 q7 q5
         ·exact FQ.g16 _k68 1 k4 k5 k8 p2 u8 av ie lm high.eq high.w2 y0 wax0 q4 q7 q5
        ·rcases h.vCases with q5|⟨q5,t4,m0,m1,w8,m6⟩
         ·rcases h.uCases with q6|⟨q6,t8,m2,x6,x7⟩
          ·exact FQ.g16 _k68 2 k4 k5 k0 k6 p2 u8 lm high.eq y0 wax0 q8 q4 q7 q5 q6
          ·rcases step53 k (277) with y4|y4
           ·exact FQ.g16 _k68 3 k4 k5 k2 p2 u8 um ie high.eq high.w5 y0 wax0 q8 q4 q7 y4
           ·exact FQ.g16 _k68 4 k4 k5 k0 k6 p2 u8 um high.eq y0 eq7 q8 q4 q5 m2 y4
         ·exact False.elim (FQ.f1 _k48 0 q3 w8)
     ·rcases fee73 with ⟨q0,q8⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
       ·exact FQ.g16 _k68 5 k4 k5 k2 k8 p2 ut ie high.eq high.w2 y0 wax0 q3 t1 q8 q1
       ·exact FQ.g16 _k68 6 k4 k5 k6 p2 ut ie high.eq y0 wax0 q3 y5 t0 t1 q8 q1
     ·rcases h.vCases with q0|⟨q0,q8,y8,y3,m8,x8⟩
      ·rcases fee73 with ⟨q1,q4⟩
       ·exact FQ.g16 _k68 7 k4 k5 k6 k8 p2 ut lm high.eq y0 wax0 q3 y5 t1 q0 q4
      ·exact False.elim (FQ.f6 _k52 3 k1 k6 high.w2 t0 q0 q8)
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g16 _k68 8 k4 k5 k0 k2 p2 ut ie lm high.eq y0 wax0 q3 y5 t1 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g16 _k68 8 k4 k5 k0 k2 p2 ut ie lm high.eq y0 wax0 q3 y5 t1 q8
    ·rcases h.mains60 high with ⟨q3,y5⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1,w4⟩|⟨q3,y5,t0,t1,w4⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k48 0 q3 q0)
      ·rcases fee73 with ⟨q1,q4⟩
       ·exact FQ.g16 _k68 9 k4 k5 k0 k6 p2 u8 av ie lm high.eq high.w2 y0 ge8 q8 q4
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g16 _k68 10 k4 k5 k0 k6 k2 p2 ut high.eq high.w2 y0 ge8 q3 y5 t1 q8
     ·rcases h.vCases with q0|⟨q0,q8,y8,y3,m8,x8⟩
      ·rcases fee73 with ⟨q1,q4⟩
       ·exact FQ.g16 _k68 11 k4 k5 k6 k8 p2 ut lm high.eq y0 ge8 q3 y5 t1 q0 q4
      ·exact False.elim (FQ.f6 _k52 3 k1 k6 high.w2 t0 q0 q8)
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g16 _k68 12 k4 k5 k0 k2 p2 ut ie lm high.eq y0 ge8 q3 y5 t1 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g16 _k68 12 k4 k5 k0 k2 p2 ut ie lm high.eq y0 ge8 q3 y5 t1 q8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 y0 with q3|⟨q3,y5⟩|q3
   ·exact FQ.g16 _k68 13 k5 k0 k6 p4 p5 p2 u9 u6 un av ie high.eq y0 t9 y2 q3
   ·exact FQ.g16 _k68 14 k0 k6 p4 p5 p2 u9 u6 un av ie high.eq y0 t9 y2 q3 y5
   ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3,m8⟩|⟨q0,q8,y8,y3,m8⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k48 0 q0 q1)
     ·exact FQ.g16 _k68 15 k5 k0 k6 p2 u8 av ie lm high.eq high.w2 y0 t9 y2 q3 q4
    ·exact FQ.g16 _k69 0 k5 k0 k6 k2 p2 ut high.eq high.w2 y0 t9 y2 q3 q0 q8 y3
    ·exact FQ.g16 _k69 1 k5 k6 p2 ut uv ie high.eq high.w2 high.w5 y0 t9 y2 q3 q0 y3
    ·exact FQ.g16 _k69 2 k5 k0 k2 p2 ut ie lm high.eq y0 t9 y2 q3 q0 q8 y3
    ·exact FQ.g16 _k69 2 k5 k0 k2 p2 ut ie lm high.eq y0 t9 y2 q3 q0 q8 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 y0 with q3|⟨q3,y5,t0⟩|q3
   ·exact FQ.g16 _k69 3 k5 k0 k6 p4 p5 p2 u9 u6 un av ie high.eq y0 t9 y2 q3
   ·exact FQ.g16 _k69 4 k0 k6 p4 p5 p2 u9 u6 av lm high.eq high.w2 y0 t9 y2 q3 y5
   ·exact FQ.g16 _k69 5 k5 k0 k6 p2 u8 ut av ie lm high.eq high.w2 y0 t9 y2 q3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k69 6 k5 k0 k6 k2 p4 p5 p2 u9 u6 av la high.eq high.w2 y0 t9 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x217tr1
section ProofsLocalPay72PriceProofG25663x162
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F660_3
open ProximityPrize.SubmissionBinaryLower.FQ.S
def ls:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def lu:=m 4 (a (s v3 v4) v7)
def lv:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def lw:=a (a (a (a (a (a (a (m 27946993183 (s v0 v1)) (m 26847897382 v1)) (m (-29999997000) v2)) (m 5015298822 v3)) (m 19460820723 (s v4 v5))) (m (-24476103545) v6)) (m (-4227591501) (s v7 v5))) (m 30000000000 v8)
def lx:=s (m 8 v3) (m 4 v7)
def ly:=m 2 (k 1024)
def lz:=m 6 (k 1024)
def lA:=a (a ls (k 21)) (m 15 v15)
def lB:=a (a ls (k 31)) (m 15 v15)
def lC:=m 4 (a (s v4 v7) v5)
def lD:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def lE:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def lF:=s v10 (m 2 v5)
def lG:=m 5 (a (a lx v16) v6)
def lH:=m 2 (k 341)
def lI:=m (-2) (k 1024)
def lJ:=m 3 (k 1024)
def lK:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def lL:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def lM:=m 4 (a (s v0 v1) v2)
def lN:=m 4 v11
def lO:=s (s (s (a lG (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def lP:=s (s lx (k 34)) (m 31 v0)
def lQ:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def lR:=m (-6) (k 1024)
def lS:=m (-3) (k 1024)
def lT:=a v4 v0
def lU:=m 2 v11
def lV:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def lW:=m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)
def lX:=m 2 (a (k 341) z1)
def lY:=m 4 (k 1024)
def lZ:=s v4 v6
def gT:=L (k 2) v0
def gU:=L v0 z0
def iS:=L ly v0
def je:=E v0 (k 1024)
def d:=L z0 v0
def jT:=L v1 (k 2049)
def l0:=L (m 4 (a (k 512) z1)) (s v1 (m 2 v0))
def ep:=L (k 1024) v0
def fQ:=L (m 4 v0) v1
def lj:=L v1 (k 1024)
def hN:=L v1 ly
def hW:=L v1 lJ
def i2:=L (m 4 (a (k 343) z1)) (s v1 (m 2 v0))
def cN:=L v1 z0
def im:=L (m 4 (a (k 855) z1)) (s v1 (m 2 v0))
def iz:=L (a (s v0 (m 2 v1)) z1) v2
def iC:=L v2 (s v0 (m 2 v1))
def iM:=L ly lM
def iN:=L lM (k 1024)
def ha:=E lM ly
def hc:=L lJ lM
def bJ:=L v0 z1
def hh:=L v1 v2
def iZ:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def fw:=L v3 z0
def dE:=L (a z0 z1) v1
def j0:=E v1 (s (a (m 2 v0) v2) v3)
def j5:=E (m 4 (a (s v4 v3) v1)) lz
def j7:=L (k 3) v2
def ja:=L (a (k 853) z1) v4
def jf:=L v3 (k 684)
def z:=L z0 v1
def cj:=L (a v2 v1) z1
def dI:=L (n v2) v3
def fI:=L (s v4 v0) (m 2 (k 1023))
def jv:=L (a (n (k 10246)) z1) v5
def fN:=L (m 4 (a (s v3 v4) v5)) (m 1024 (n (k 49)))
def jG:=L (a (n (k 10248)) z1) v5
def jK:=L (a (n (k 10247)) z1) v5
def cW:=L (a v1 v0) z1
def f:=L z0 v2
def dK:=L (k 1024) v3
def jL:=L (a v1 v0) v4
def jM:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def jN:=L v5 (k 682)
def jO:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def jP:=L (s v4 v0) lH
def jQ:=L (k 3) v5
def jR:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def jS:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def jU:=E v4 z1
def hE:=E v5 z1
def jV:=L (n v1) v3
def jW:=L (a (a (s (s (s (m 8 v3) (m 4 v4)) (k 34)) (m 31 v1)) v2) v5) v6
def jX:=L (a v1 v0) v5
def jY:=L v6 (k 40909)
def jZ:=L v4 (n (k 10246))
def hF:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def hG:=E v5 (s (a (m 2 v1) v2) v0)
def hH:=E v1 (k 1024)
def hI:=E (m 4 (a (s v6 v0) v5)) lz
def hJ:=L (s v0 v4) lH
def hK:=L (a (k 682) z1) v0
def fO:=L v6 (k 853)
def l1:=L (s v1 v2) v1
def l2:=L lT v5
def l3:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def l4:=L lX (s v6 v5)
def l5:=L (m 2 (a z1 z1)) (s v1 v2)
def l6:=L v6 (k 684)
def l7:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def l8:=E v6 (s (a (m 2 v3) v2) v4)
def l9:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def la:=L v4 (k 682)
def lb:=L (a v1 v2) z1
def lc:=E v4 (s (a (m 2 v3) v5) v6)
def ld:=L v4 (s (a (m 2 v6) v1) (m 4 v2))
def fP:=L (s v6 v0) lH
def lf:=E v2 z1
def cX:=L z0 v3
def fR:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fS:=L (s (m 2 v5) (m 2 v2)) v6
def fT:=L v5 (a v7 v2)
def lg:=E lC (k 1024)
def fU:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def lh:=E lC ly
def li:=L lJ lC
def fV:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def fW:=L (k 1024) v6
def hL:=L (a v7 z1) v5
def fX:=E v5 (s (a (m 2 v6) v2) v7)
def lk:=E lC (m 0 (k 1024))
def ll:=E lC (m 1 (k 1024))
def lm:=E lC (m 5 (k 1024))
def ln:=L v7 (k 716)
def lo:=L (a (a (s (s (s (m 8 v0) (m 4 v1)) (k 34)) (m 31 v2)) v3) v4) v5
def lp:=E v1 (s (a (m 2 v6) v3) v7)
def lq:=L (m 5 v1) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v2)) (k 2))
def hM:=E v6 (k 1024)
def lr:=E (m 4 (a (s v0 v7) v1)) lz
def hO:=L (s v7 v4) lH
def hP:=L (a (k 682) z1) v7
def hQ:=L v5 (k 1310)
def bd:=L v2 z0
def hR:=L (a v1 v0) v2
def hS:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def hT:=E v6 (s (a (m 2 v4) v5) v3)
def fm:=E v4 (k 1024)
def hU:=E (m 4 (a (s v7 v3) v6)) lz
def hV:=L v7 (k 852)
def hX:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def hY:=E v5 (s (a (m 2 v2) v3) v1)
def hZ:=E v2 (k 1024)
def i0:=E (m 4 (a (s v6 v1) v5)) lz
def i1:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def gV:=L v7 z0
def gW:=L v4 (a v3 v2)
def gX:=L (a (s (m 5 (s (s (s (m 8 v3) (m 4 v5)) (k 34)) (m 31 v2))) (m 40 v6)) (k 66)) (m 3 (a (a v7 (m 8 v8)) (m 4 v4)))
def gY:=L v8 z0
def gZ:=L (s v6 v0) (m 2 (k 1023))
def i3:=L v5 (n (k 10246))
def i4:=L v7 (k 40913)
def i5:=L v5 (n (k 10247))
def i6:=L v7 (k 40920)
def i7:=L v1 (a z1 (s v1 v2))
def i8:=L (a v3 v0) v4
def i9:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def ia:=E v7 (s (a (m 2 v6) v1) v5)
def ib:=E (m 4 (a (s v8 v5) v7)) lz
def ic:=L lX (s v5 v4)
def h0:=L v8 (k 853)
def ie:=L (s v1 v2) (m 2 z1)
def h1:=E v3 (s (a (m 2 v4) v5) v6)
def h2:=E (m 4 (a (s v7 v6) v3)) lz
def ig:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def ih:=L (s (s (s (s (a lW (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def ii:=L v8 (k 3358)
def ij:=L (s (a (a (s lW (m 4 v8)) (m 10 v2)) (m 48 v1)) (k 28)) v9
def ik:=L (s v8 (m 2 v2)) (m 4 (k 342))
def il:=L v9 (k 1346)
def io:=L (a (k 853) z1) v7
def ip:=E v2 (s (a (m 2 v3) v4) v5)
def iq:=E v3 (k 1024)
def ir:=E (m 4 (a (s v6 v5) v2)) lz
def it:=L (s (a (a (s (m 5 (a (a (s (m 8 v6) (m 4 v2)) v4) v0)) (m 4 v7)) (m 10 v1)) (m 48 v8)) (k 28)) v9
def iu:=L (s v5 v0) lH
def iv:=L v9 (k 1310)
def iw:=L (a z0 z1) v8
def ix:=L v7 (k 1379)
def iy:=L (a (k 852) z1) v6
def h3:=L (a v2 v0) v3
def h4:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def h5:=E v7 (s (a (m 2 v5) v6) v4)
def fo:=E v5 (k 1024)
def h6:=E (m 4 (a (s v8 v4) v7)) lz
def h7:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def iA:=L (s v4 v3) lH
def bI:=L (a (k 682) z1) v4
def h8:=L v9 (k 1379)
def iB:=L v10 (k 1295)
def iD:=E v4 (s (a (m 2 v5) v6) v7)
def iE:=E (m 4 (a (s v8 v7) v4)) lz
def iF:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v4)) v6) v0)) (m 4 v9)) (m 10 v3)) (m 48 v2)) (k 28)) v10
def iG:=L (s v7 v0) lH
def iH:=L v10 (k 1310)
def iI:=L (a (k 852) z1) v8
def iJ:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def iK:=L v10 (k 1328)
def iL:=L v9 (k 1364)
def i:=T (a (a (a (a (a (a lw (m 545261953 v9)) (m 813912350 v10)) (m 100 v11)) (m 1008593595 v12)) (m 458371876 v13)) (m 371717383 v14)) z0
def b:=L z0 v8
def fp:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def c:=L v1 v0
def l:=L z0 v11
def M:=L z0 v9
def b5:=L z0 v10
def bz:=L z0 v5
def cn:=L (a v6 v5) lT
def b0:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def q:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def h9:=E (a (s v3 v4) v7) z0
def g:=L z0 v12
def b6:=L z0 v13
def iO:=L z0 v14
def b2:=L (k 1024) v11
def bT:=L (m 0 (k 1024)) v14
def j:=L (n (k 1024)) v12
def e:=L (m 2 v5) v10
def bu:=L (a v2 v5) z1
def cO:=L v5 (a v3 v0)
def b7:=L (a (a v6 v0) v2) z1
def fq:=L (m 2 v2) (a v3 v0)
def fr:=L z0 (a (a v3 v7) v0)
def hb:=L lu (n (k 1024))
def fs:=L (m 3 lu) v13
def iP:=L lI v14
def iQ:=L lu lI
def iR:=L (a lR (m 1 lu)) v14
def x:=L z0 v4
def co:=L (s (m 2 v7) (m 2 v0)) v15
def cp:=L v7 lT
def r:=E lu (k 1024)
def w:=L (m (-4) (k 1024)) v13
def bU:=L (s (a (a (s (m 5 (a (a lx v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def y:=L lS v14
def hd:=L lF (m 4 (k 512))
def o:=L z0 v6
def cu:=L (a (a lP v15) v6) v9
def iT:=L (a (k 2049) z1) v10
def he:=L z0 v15
def cP:=L v6 v4
def hf:=L (m 4 (a (k 512) z1)) lF
def hg:=L (a z0 z1) v7
def iU:=L lF (m 4 (k 514))
def bn:=L v5 z0
def iV:=L v9 (k 1976)
def iW:=L (a (k 1976) z1) v9
def iX:=L z1 v5
def iY:=L (m 4 (a (k 514) z1)) lF
def ba:=L (a v0 v2) z1
def dD:=L (a v2 (m 3 v5)) v15
def bK:=L (s (a (s (m 5 (a (a lx v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bA:=L v6 z1
def b4:=L v15 (a (a (m 2 v4) v0) z1)
def e7:=L v3 (s v15 (m 2 v7))
def t:=L v10 z0
def e8:=L (s lv (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def cv:=L v15 z1
def ft:=L z0 (a lA lV)
def e9:=L z0 (a lA (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def dg:=L z0 (a lA lQ)
def cq:=L (a v4 (m 2 v7)) (m 2 v15)
def cQ:=L z0 (a lA lL)
def ea:=L z0 (a (m 6 lA) lD)
def hi:=L z0 (a (m 12 lA) lE)
def fu:=L z0 (a lB lV)
def cw:=L v6 z0
def cx:=L (s lv (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def fv:=L z0 (a lB lQ)
def eb:=L z0 (a lB lL)
def ec:=L z0 (a (m 6 lB) lD)
def hj:=L z0 (a (m 12 lB) lE)
def ed:=L v15 (m 2 v4)
def ee:=L (s lv (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def cR:=L (s lv (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def cS:=L (s lv (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cr:=E lu ly
def cy:=L (m (-8) (k 1024)) v13
def bo:=L lR v14
def cs:=L lJ lu
def cz:=L (m (-12) (k 1024)) v13
def h:=T (a (a (a (a (a (a (a (a lw (m 30000005000 v6)) (m 545261953 v9)) (m 813912350 v10)) (m (-10390019563) v11)) (m 100 v12)) (m 1008593595 v13)) (m 458371876 v14)) (m 371717383 v15)) z0
def N:=L (n (k 1024)) v13
def dh:=L (n v0) v3
def bf:=L (s v11 (k 1024)) v8
def dF:=L (a (s (m 5 lP) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def ch:=L (a (m (-12) (k 1024)) (m 3 lu)) v14
def ce:=L (s lU v0) v4
def ci:=L (a lR (m 1 lu)) v15
def di:=L lZ (m 2 (k 1023))
def hk:=L lu (m 1024 (n (k 49)))
def j1:=L v7 (n (k 10248))
def dj:=L (m 1024 (a (n (k 49)) z1)) lu
def j2:=L v7 (n (k 10247))
def j3:=L v7 (n (k 10246))
def b1:=L (a v0 v2) v6
def j4:=L (a (k 40909) z1) v9
def hl:=L (m 2 (a (k 1023) z1)) lZ
def b8:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def ct:=L v5 z1
def bO:=L (m (-12) (k 1024)) v14
def bb:=L lR v15
def cA:=L ly v11
def fx:=E v8 v11
def fy:=E v11 lJ
def fz:=L lU (m 3 v8)
def fA:=L lY v11
def fB:=L lY v8
def j6:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def ef:=L v11 v4
def j8:=L ly lu
def hm:=L (s (m 3 lu) (m 15 (k 1024))) v14
def eg:=L (m 2 v5) lT
def bL:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def eh:=L (m 2 v2) v4
def W:=E v11 (k 1024)
def j9:=L lY v13
def ei:=L (m 9 (k 1024)) v14
def hn:=L lz v15
def bp:=L (a (a lP v16) v6) v9
def b9:=L (a v2 (m 3 v5)) v16
def bk:=L z0 v16
def jb:=L (a (s lG (m 18 v10)) (m 10 v5)) v9
def jc:=L lu z0
def dG:=L (a lU v16) (a v7 v4)
def fC:=L (a (k 1024) v6) v4
def fD:=L v7 v4
def jd:=L (m 5 (k 1024)) lu
def be:=L (m (-4) (k 1024)) v14
def cT:=L (m 7 (k 1024)) lu
def ho:=L (m (-5) (k 1024)) v14
def ej:=L (s lN (m 2 lT)) v16
def jg:=L v16 (k 1024)
def dH:=L (m (-4) (k 1024)) v15
def ek:=L ly v13
def hp:=L ly v14
def jh:=L v16 ly
def dk:=L (m 0 (k 1024)) v15
def hq:=L v16 (s lN (k 1024))
def dl:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def ji:=L (a v4 z1) v7
def V:=E v7 (s (a lU v16) v4)
def jj:=L (m (-9) (k 1024)) v14
def fE:=E lu lJ
def jk:=L v7 (k 1126)
def jl:=L (a (k 1126) z1) v7
def jm:=L (k 2) v10
def hr:=L (k 3) v16
def jn:=E lu lY
def el:=L lI v15
def hs:=E lu (m 5 (k 1024))
def jo:=L lZ (m 2 (k 358))
def jp:=L (a (k 716) z1) v4
def jq:=L (m 2 (a (k 358) z1)) lZ
def bM:=G (m 2 (s (m 3 v4) lU)) (a (m 3 (s v16 v0)) v6)
def bg:=E lu lz
def bq:=L (s (a (a (s lG (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bh:=L lS v15
def cf:=L lZ lH
def ht:=L lF (m 4 (k 342))
def dm:=L v3 (k 853)
def jr:=L (a (k 1346) z1) v9
def cB:=L (a (k 853) z1) v3
def fF:=L lF (m 4 (k 343))
def fG:=L (a z0 z1) v0
def hu:=L (a (k 852) z1) v3
def fH:=L (m 4 (a (k 343) z1)) lF
def hv:=L (a (k 1310) z1) v9
def dn:=L (m 5 v7) (a (a (s (a lN (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cU:=L lX lZ
def js:=L v9 (k 1328)
def jt:=L (a (k 1328) z1) v9
def hw:=L (a (k 684) z1) v4
def hx:=L (s (a (m 3 v6) v2) (m 2 v0)) lK
def ju:=L (a (k 3358) z1) v9
def em:=L (s lO (m 20 lK)) (m 2 v9)
def fJ:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def fK:=L (s lO (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def fL:=L lK z0
def fM:=L (s (s (a lG (m 35 v6)) (k 25)) (m 21 v0)) v9
def cV:=L (m (-8) (k 1024)) v14
def jw:=L v3 (k 1109)
def jx:=E lu (m 7 (k 1024))
def jy:=L (a (k 1109) z1) v3
def cC:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def en:=L (m 8 (k 1024)) lu
def jz:=E v11 ly
def cD:=L (m 4 (s (s (a v16 lU) v7) v4)) v17
def jA:=L v17 (k 1024)
def jB:=L v17 ly
def jC:=L v17 lJ
def dJ:=L (s v17 (k 1024)) v13
def jD:=L (s v16 (k 1024)) v13
def hy:=L (a lI (m 2 v16)) v15
def eo:=L (a lS (m 3 v17)) v14
def hz:=L (s lN (m 2 lT)) v17
def jE:=L lN v13
def jF:=L lN v16
def hA:=L (a lI (m 2 v17)) v15
def hB:=L (a lS (m 3 v18)) v14
def jH:=L (m 4 (s (s (a v16 lU) v7) v4)) v18
def hC:=L (s lN (m 2 lT)) v18
def hD:=L (a lI (m 2 v18)) v15
def jI:=L v18 (s lN (k 1024))
def jJ:=L lN v18
def A:Int:=743434766
def B:Int:=200
def D:Int:=2017187190
def I:Int:=60000000000
def J:Int:=916743752
def U:Int:=545261953
def b3:Int:=2198191602
def bc:Int:=1090523906
def bi:Int:=5452619530
def bj:Int:=13605404522
def bl:=-7960268941
def bm:Int:=2750231256
def br:Int:=180000000000
def bs:Int:=2230304298
def bt:Int:=6051561570
def bv:Int:=12103123140
def bw:Int:=15233229222
def bx:Int:=1627824700
def bB:Int:=1200
def bC:Int:=13189149612
def bD:Int:=2181047812
def bE:Int:=360000000000
def bF:Int:=4460608596
def bG:Int:=5500462512
def bH:Int:=6594574806
def bN:Int:=1486869532
def bP:Int:=120000000000
def bQ:Int:=1833487504
def bR:Int:=4034374380
def bS:Int:=4396383204
def bV:Int:=1635785859
def bW:Int:=2000
def bX:Int:=27210809044
def bY:Int:=30466458444
def bZ:Int:=3271571718
def ca:Int:=4048846498
def cb:Int:=600000000000
def cc:Int:=7434347660
def cd:Int:=9167437520
def cg:Int:=20171871900
def ck:Int:=18314192663
def cl:Int:=683567731
def cm:Int:=813912350
def cE:=-79602689410
def cF:Int:=1008593595
def cG:Int:=16357858590
def cH:Int:=21180762813
def cI:Int:=21981916020
def cJ:Int:=371717383
def cK:Int:=458371876
def cL:Int:=5015298822
def cM:Int:=8655980324
def cY:Int:=10085935950
def cZ:Int:=10905239060
def d0:Int:=11000925024
def d1:Int:=117367316304
def d2:Int:=136054045220
def d3:Int:=1403773032
def d4:Int:=182798750664
def d5:Int:=21810478120
def d6:Int:=24206246280
def d7:Int:=26396896694
def d8:Int:=30000000000
def d9:Int:=3717173830
def da:Int:=4583718760
def db:Int:=51201497826
def dc:Int:=67438019736
def dd:Int:=720000000000
def de:Int:=8921217192
def df:Int:=9766948200
def dp:Int:=109885155978
def dq:Int:=152332292220
def dr:Int:=241777552596
def ds:Int:=26378299224
def dt:Int:=2817107220
def du:Int:=406956175
def dv:Int:=40816213566
def dw:Int:=54942577989
def dx:Int:=55239014550
def dy:Int:=56447061726
def dz:Int:=59999994000
def dA:Int:=77155872622
def dB:Int:=8139123500
def dC:Int:=91399375332
def dL:=-47761613646
def dM:Int:=119999988000
def dN:Int:=1220868525
def dO:Int:=13736130970
def dP:Int:=1375115628
def dQ:Int:=16278247000
def dR:Int:=19561219384
def dS:Int:=20529539684
def dT:Int:=29391019706
def dU:Int:=300000000000
def dV:Int:=3025780785
def dW:Int:=34843639236
def dX:Int:=45699687666
def dY:Int:=4883474100
def dZ:Int:=50777430740
def e0:Int:=51935881944
def e1:Int:=5468541848
def e2:Int:=5523901455
def e3:Int:=59107725238
def e4:Int:=81632427132
def e5:Int:=8178929295
def e6:Int:=8202812772
def er:=-95523227292
def es:Int:=101554861480
def et:Int:=10909383816
def eu:Int:=1099095801
def ev:Int:=110478029100
def ew:Int:=1115152149
def ey:Int:=1146628060
def ez:Int:=118215450476
def eA:Int:=12152241781
def eB:Int:=125265331392
def eC:Int:=13606242789
def eD:Int:=13766151516
def eE:Int:=1453162741
def eF:Int:=15058557156
def eG:Int:=154311745244
def eH:Int:=163264854264
def eI:Int:=169723517298
def eJ:Int:=176346118236
def eK:Int:=1981867640
def eL:Int:=2024423249
def eM:Int:=209061835416
def eN:Int:=219528268287
def eO:Int:=23939237326
def eP:Int:=24293078988
def eQ:Int:=2441737050
def eR:Int:=25029761232
def eS:Int:=26216736338
def eT:Int:=2718348606
def eU:Int:=28171072200
def eV:Int:=286657015
def eW:Int:=2906325482
def eX:Int:=3080963441
def eY:Int:=3255649400
def eZ:Int:=3272456868
def f0:Int:=33143408730
def f1:Int:=3428196281
def f2:Int:=35540818044
def f3:Int:=35546609090
def f4:Int:=40175355784
def f5:Int:=4048878498
def f6:Int:=41059079368
def f7:Int:=4152557205
def f8:Int:=41560078252
def f9:Int:=4362095624
def fa:Int:=47447634464
def fb:Int:=48387615312
def fc:Int:=48586157976
def fd:Int:=4975600501
def fe:Int:=50152988220
def ff:Int:=52039091503
def fg:Int:=58683658152
def fh:Int:=5913811652
def fi:Int:=7333411591
def fj:Int:=8141477428
def fk:Int:=84723051252
def fl:Int:=8921297822
def fY:=-16020936543
def fZ:=-2507649411
def g0:=-26567310793
def g1:=-40238665413
def g2:=-87562958351
def g3:=-97300762735
def g4:Int:=0xf1d86558e0
def g5:Int:=0xf30bf69240
def g6:Int:=100859359500
def g7:Int:=102023864900
def g8:Int:=106269166852
def g9:Int:=109909580100
def ga:Int:=110009250240
def gb:Int:=117587034244
def gc:Int:=120888776298
def gd:Int:=121212615400
def gf:Int:=137361309700
def gg:Int:=149659449742
def gh:Int:=1540700667970
def gi:Int:=167565521442
def gj:Int:=180000126000
def gk:Int:=187943947138
def gl:Int:=1919704123860
def gm:Int:=195338964000
def gn:Int:=195612193840
def go:Int:=211175173552
def gp:Int:=212862586742
def gq:Int:=215173413224
def gr:Int:=231740232652
def gs:Int:=234734632608
def gu:Int:=2347346326080
def gv:Int:=242062462800
def gw:Int:=2505306627840
def gx:Int:=260376724518
def gy:Int:=263782992240
def gz:Int:=293713242540
def gA:Int:=3000000000000
def gB:Int:=301214415895
def gC:Int:=310435303170
def gD:Int:=322174576584
def gE:Int:=348436392360
def gF:Int:=363340017004
def gG:Int:=366922173006
def gH:Int:=396313192712
def gI:Int:=415870116326
def gJ:Int:=4181236708320
def gK:Int:=432799016200
def gL:Int:=477660134622
def gM:Int:=480000000000
def gN:Int:=563578106860
def gO:Int:=660000000000
def gP:Int:=702766468765
def gQ:Int:=7200000000000
def gR:Int:=900617365190
def gS:Int:=978060969200
@[reducible] def c0:List FQ.C:=[p [gT,gU] [1,1],p [gU,gT] [1,1],p [iS,je] [1,1]]
@[reducible] def c1:List FQ.C:=[p [d,jT,l0] [2,1,1],p [ep,fQ,lj] [4,1,1],p [ep,fQ,hN] [4,1,1],p [ep,fQ,hW] [4,1,1],p [d,i2,cN] [2,1,1],p [d,im,cN] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [iz,iC] [1,1],p [iM,iN] [1,1],p [ha,hc] [1,1],p [hc,ha] [1,1]]
@[reducible] def c3:List FQ.C:=[p [bJ,hh,iZ,fw,dE] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [ep,j0,j5,j7,ja,jf] [8,-4,1,4,4,8]]
@[reducible] def c5:List FQ.C:=[p [bJ,z,cj,dI,fI,jv,fN] [4,4,4,4,4,4,1],p [bJ,z,cj,dI,fI,jG,fN] [4,4,4,4,4,4,1],p [bJ,z,cj,dI,fI,jK,fN] [4,4,4,4,4,4,1],p [d,cW,f,dK,jL,jM,jN] [3,2,3,4,1,1,6],p [bJ,z,cj,dK,jO,jP,jQ] [5,3,3,4,1,6,3],p [bJ,z,jR,jS,jU,hE] [2,1,1,1,-3,1]]
@[reducible] def c6:List FQ.C:=[p [d,cW,f,jV,jW,jX,jY,jZ] [39,38,1,8,1,1,1,4],p [hF,hG,hH,hI,hJ,hK,fO,fw] [4,12,8,-3,4,4,12,12],p [hF,hG,hH,hI,hJ,hK,fw,fO] [4,12,8,-3,4,4,12,12],p [d,l1,dK,l2,l3,l4,l5,l6] [3,3,4,3,1,2,3,8],p [d,cW,f,dK,l7,l8,l9,la] [3,3,5,6,1,-1,1,9],p [bJ,lb,dK,lc,ld,fP,lf,hE] [3,1,2,-1,1,3,-5,-1]]
@[reducible] def c7:List FQ.C:=[p [d,z,cj,cX,fR,fS,fT,lg,fU] [1,51,43,2,2,1,4,-1,1],p [d,z,cj,cX,fR,fS,fT,lh,fU] [1,51,43,2,2,1,4,-1,1],p [d,z,cj,cX,fR,fS,fT,li,fU] [1,51,43,2,2,1,4,1,1],p [d,cW,f,cX,fV,fW,hL,fX,lk] [14,6,1,2,2,2,5,-1,1],p [d,cW,f,cX,fV,fW,hL,fX,ll] [14,6,1,2,2,2,5,-1,1],p [d,cW,f,cX,fV,fW,fX,lm,ln] [14,6,6,2,2,12,-6,1,10],p [lo,lp,lq,hM,lr,hO,hP,hQ,bd] [5,5,11,54,-10,27,28,5,210],p [d,cW,hR,hS,hT,fm,hU,hV] [12,8,4,4,12,8,-3,12],p [bJ,hX,hY,hZ,i0,i1,gV,fO] [14,4,12,8,-3,6,6,12]]
@[reducible] def c8:List FQ.C:=[p [bJ,z,cj,dI,gW,gX,gY,gZ,i3,i4] [40,195,195,28,12,1,24,40,20,3],p [bJ,z,cj,dI,gW,gX,gY,gZ,i5,i6] [40,195,195,28,12,1,24,40,20,3],p [d,i7,i8,i9,ia,hM,ib,ic,h0,ie] [3,1,3,1,4,4,-1,2,4,1],p [bJ,z,cj,h1,fm,h2,ig,ih,fP,ii] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c9:List FQ.C:=[p [bJ,z,f,h1,fm,h2,ij,fP,ik,il,io] [20,192,8,20,40,15,4,40,16,4,220],p [bJ,z,ip,iq,ir,it,iu,iv,iw,ix,iy] [20,40,20,40,15,4,40,4,192,16,220]]
@[reducible] def c10:List FQ.C:=[p [d,z,h3,h4,h5,fo,h6,h7,iA,bI,h8,iB] [21,30,21,55,180,140,-30,3,49,19,12,3],p [bJ,hh,cX,iD,fo,iE,iF,iG,iH,dE,h8,iI] [20,192,40,20,40,15,4,40,4,192,16,220],p [d,z,h3,h4,h5,iJ,fo,h6,h7,iK,iL,h0] [292,80,292,92,316,80,584,-139,8,8,32,236]]
@[reducible] def c11:List FQ.C:=[p [i,b,d,fp,c,l,M,b5,bz,cn,b0,q,h9,g,b6,iO] [1,d8,8128902014,3200,eu,100,U,cm,5757130577,9476105045,5757127377,9242871123,-5015286022,cF,cK,cJ],p [i,b,d,fp,c,M,b5,bz,cn,b0,q,h9,g,b6,b2,bT] [1,d8,8128902014,3200,eu,U,cm,5757130577,9476105045,5757127377,9242871123,-5015286022,cF,cK,100,cJ],p [i,b,j,d,c,l,M,e,bu,cO,b7,fq,fr,hb,fs,iP] [12,bE,bv,gD,bC,bB,6543143436,df,56995687412,g8,gz,4645517024,d4,41881074633,bG,bF],p [i,b,j,d,c,M,e,bu,cO,b7,fq,fr,hb,fs,b2,bT] [12,bE,bv,gD,bC,6543143436,df,56995687412,g8,gz,4645517024,d4,41881074633,bG,bB,bF],p [i,b,j,d,c,l,M,e,bu,cO,b7,fq,fr,fs,iQ,iR] [12,bE,bv,gD,bC,bB,6543143436,df,56995687412,g8,gz,4645517024,d4,bG,37420466037,bF]]
@[reducible] def c12:List FQ.C:=[p [i,b,j,d,x,c,l,cn,b0,q,co,cp,r,w,bU,y,hd] [2,I,D,8624136686,296543488,b3,B,13499590560,5765085336,24234911664,bi,48777064282,-13412888471,J,bc,A,2734270924],p [i,b,j,o,f,c,l,cu,b0,q,co,r,w,bU,y,iT,hd] [62,1860000000000,62532802890,724827660014,2463619752716,68143939662,6200,22123727246,783387618872,1378422164486,80536296446,-238809724633,28419056312,11682513840,23046477746,373302592530,369570082190],p [i,b,j,x,he,c,l,cu,cP,cn,b0,q,r,w,y,hf,gV] [6,br,bt,29444241462,bZ,bH,600,bZ,46595136152,6989922400,37321252366,52678738634,-14066091669,bm,bs,dY,42037463920],p [i,b,j,o,f,c,l,q,co,r,w,bU,y,hg,iU,bn,iV] [2,I,D,106730034665,227646711140,b3,B,143823352570,11858889185,-26225427781,J,2371777837,A,6748680074,7859286648,22467253370,1281253931],p [i,b,j,o,f,c,l,cu,q,co,r,w,bU,y,hg,bn,iW] [82,2460000000000,82704674790,786202244791,2951774398564,90125855682,8200,3929643324,2705887076282,87355659199,-277524944249,37586493832,16685203175,30480825406,0xfa28089fae,0xfbfc7bd226,24096633647],p [i,b,j,o,f,c,l,cu,b0,q,co,r,w,bU,y,hf,iX] [62,1860000000000,62532802890,724827660014,2463619752716,68143939662,6200,22123727246,783387618872,1378422164486,80536296446,-238809724633,28419056312,11682513840,23046477746,3732510340,746605185060],p [i,b,j,f,x,c,l,cu,b7,b0,q,co,cp,r,w,y,iY] [2,I,D,24040858528,14680006110,b3,B,bc,11682513840,bj,22573764822,bc,6817254884,-4688697223,J,A,bx],p [i,b,j,f,x,c,cu,cn,b0,q,co,cp,r,w,bU,b2,bT] [4,bP,bR,61202935596,22729498185,bS,1367135462,1866255170,25463769109,65137692689,5436697212,26200840723,-15888693246,bQ,cm,400,bN],p [i,b,j,o,f,ba,x,c,l,dD,b0,q,r,w,bK,bU,y] [6,br,bt,fa,eN,eC,et,bH,600,cG,eF,eI,g0,bm,cl,dN,bs],p [i,b,j,o,f,ba,x,c,dD,b0,q,r,w,bK,bU,b2,bT] [6,br,bt,fa,eN,eC,et,bH,cG,eF,eI,g0,bm,cl,dN,600,bs],p [i,b,j,bA,d,c,l,b4,b5,bz,b7,b0,r,w,bK,e7,y] [12,bE,bv,f4,f2,bC,bB,eM,df,e0,eB,d1,g3,bG,bD,dr,bF],p [i,b,j,bA,d,c,b4,b5,bz,b7,b0,r,w,bK,e7,b2,bT] [12,bE,bv,f4,f2,bC,eM,df,e0,eB,d1,g3,bG,bD,dr,bB,bF],p [i,b,j,o,d,f,x,c,l,e,q,r,w,t,e8,y,cv] [2,I,D,fd,d3,31497762592,dR,b3,B,bw,db,bl,J,bj,U,A,bi],p [i,b,j,o,f,x,c,l,b4,e,b7,q,r,w,t,y,ft] [2,I,D,33561234884,f3,cM,b3,B,bi,bw,ca,db,bl,J,bj,A,U],p [i,b,j,f,x,c,l,b4,e,b0,q,r,w,t,y,e9,dg] [20,cb,cg,51887030000,123090440920,cI,bW,95014660280,39322074320,113010217900,212933267100,cE,cd,23043827320,cc,eL,f1],p [i,b,j,o,f,ba,x,c,l,e,q,r,w,t,cq,y,cQ] [2,I,D,13154529796,dO,ca,11382290089,b3,B,bw,dW,bl,J,bj,e5,A,U]]
@[reducible] def c13:List FQ.C:=[p [i,b,j,f,ba,x,c,l,b4,e,b0,q,r,w,t,y,ea] [12,bE,bv,33614818868,eP,109052582600,bC,bB,d5,83084641628,8314733704,eJ,dL,bG,73317693428,bF,U],p [i,b,j,o,f,ba,x,c,l,b4,e,q,r,w,t,y,hi] [24,dd,d6,26991488832,gd,fc,gs,ds,2400,d5,d4,gH,er,d0,eH,de,U],p [i,b,j,o,f,ba,x,c,b4,e,q,r,w,t,e8,b2,bT] [2,I,D,fd,f3,ca,cM,b3,bi,bw,db,bl,J,bj,U,B,A],p [i,b,j,o,d,x,c,l,e,q,cp,r,w,t,y,fu,cv] [2,I,D,13763507090,d3,dR,b3,B,bw,35452616530,15748881296,bl,J,bj,A,U,bi],p [i,b,j,o,ba,x,c,l,b4,e,q,cp,r,w,t,y,ft] [2,I,D,11739083841,ca,cM,b3,B,bi,bw,33428193281,17773304545,bl,J,bj,A,U],p [i,b,j,x,c,l,b4,e,b0,q,r,w,t,y,cw,e9,dg] [20,cb,cg,149033955920,cI,bW,95014660280,65265589320,87066702900,212933267100,cE,cd,48987342320,cc,25943515000,eL,f1],p [i,b,j,x,c,l,e,q,cp,r,w,t,cq,cx,y,cw,cQ] [20,cb,cg,215044063340,cI,bW,dq,299999970000,7947957380,cE,cd,d2,21056595480,eL,cc,7990170605,f1],p [i,b,j,f,ba,x,c,l,b4,e,q,r,w,t,y,cw,ea] [12,bE,bv,16985351460,eP,d1,bC,bB,d5,dC,eJ,dL,bG,e4,bF,8314733704,U],p [i,b,j,d,x,c,l,e,b0,q,r,w,t,y,cw,fv,cv] [2,I,D,d3,29857481150,b3,B,14624251928,608977294,dT,bl,J,12996427228,A,2594351500,U,bi],p [i,b,j,ba,x,c,l,b4,e,q,r,w,t,y,cw,e9,dg] [20,cb,cg,34826681160,201273977660,cI,bW,60187979120,dq,282586629420,cE,cd,d2,cc,43356855580,283089191,5169530339],p [i,b,j,f,x,c,l,e,q,r,w,t,cq,cx,y,cw,cQ] [20,cb,cg,15895914760,215044063340,cI,bW,dq,307947927380,cE,cd,d2,21056595480,eL,cc,42213225,f1],p [i,b,j,d,x,c,l,e,dD,q,r,w,t,cx,y,cw,eb] [220,6600000000000,221890590900,105696850000,2666265459380,241801076220,22000,1620847257960,36538637640,3281730351180,-875629583510,100841812720,1441786540960,29380430121,81777824260,426191042665,30598384709],p [i,b,j,x,c,l,e,b0,q,r,w,t,cx,y,cw,ec,cv] [130,3900000000000,131117167350,1721006767570,142882454130,13000,925750366640,64409532790,1885590272210,-517417481165,59588343880,819941761140,620650217,48323259790,68077847165,5803562788,250762018030],p [i,b,j,o,f,ba,x,c,l,b4,e,q,r,w,t,y,hj] [24,dd,d6,26991488832,gd,fc,gs,ds,2400,d5,d4,gH,er,d0,eH,de,U],p [i,b,j,o,d,f,x,c,l,e,q,r,w,t,y,ed,fu] [2,I,D,29512388386,d3,31497762592,cM,b3,B,bw,db,bl,J,bj,A,bi,U],p [i,b,j,f,x,c,l,e,cn,b0,q,r,w,t,y,ed,fv] [2,I,D,2381156936,16357890590,b3,B,12731786944,d3,1799555762,dT,bl,J,11103962244,A,bi,U]]
@[reducible] def c14:List FQ.C:=[p [i,b,j,f,x,he,c,l,cP,e,q,r,w,t,cx,y,eb] [10,dU,cY,7947957380,100920738970,5264148870,10990958010,1000,11865441570,76166146110,153973963690,-39801344705,da,68027022610,1275419068,d9,1450890697],p [i,b,j,x,c,l,cP,e,b0,q,r,w,t,cq,y,ed,ec] [12,bE,bv,105328681298,bC,bB,4660869940,85262910700,6136464632,173863517368,dL,bG,75495962500,1241300434,bF,eP,U],p [i,b,j,o,f,x,c,l,e,q,r,w,t,cq,y,ed,hj] [24,dd,d6,215808976,19075097712,221346792680,ds,2400,d4,369537512856,er,d0,eH,13387839928,de,fc,U],p [i,b,j,bA,d,f,c,b4,b5,bz,b0,q,r,w,cx,b2,bT] [2,I,D,8178897295,6856392562,16094006060,b3,cG,bx,bY,bY,7580541586,bl,J,U,B,A],p [i,b,j,f,x,c,l,cP,e,b7,q,r,w,t,cq,ee,y] [2,I,D,dO,f5,b3,B,fi,bw,ca,dW,bl,J,bj,e5,U,A],p [i,b,j,f,x,c,cP,e,b7,q,r,w,t,cq,ee,b2,bT] [2,I,D,dO,f5,b3,fi,bw,ca,dW,bl,J,bj,e5,U,B,A],p [i,b,j,o,d,f,x,c,l,e,q,r,w,t,y,fu,cv] [2,I,D,29512388386,d3,31497762592,dR,b3,B,bw,db,bl,J,bj,A,U,bi],p [i,b,j,o,f,x,c,l,e,b7,q,r,w,t,cR,y,cQ] [22,gO,22189059090,82911058399,g7,gq,24180107622,2200,gi,28179452888,gG,g2,10084181272,gg,bV,8177782426,f9],p [i,b,j,o,f,x,c,l,b4,e,b7,q,r,w,t,y,ea] [12,bE,bv,15978345284,16985351460,d1,bC,bB,d5,dC,eP,eJ,dL,bG,e4,bF,U],p [i,b,j,o,f,x,c,l,b4,e,b7,q,r,w,t,y,hi] [24,dd,d6,75577646808,gd,gs,ds,2400,d5,d4,fc,gH,er,d0,eH,de,U],p [i,b,j,d,f,x,c,l,e,b0,q,r,w,t,y,fv,cv] [2,I,D,d3,5188703000,27263129650,b3,B,12029900428,3203328794,dT,bl,J,10402075728,A,U,bi],p [i,b,j,o,x,c,l,b4,e,b7,q,cp,r,w,t,y,ft] [2,I,D,15787930339,cM,b3,B,bi,bw,ca,33428193281,17773304545,bl,J,bj,A,U],p [i,b,j,f,x,c,l,b4,e,b7,q,r,w,t,y,e9,dg] [30,900000000000,30257807850,21325436050,297645879280,32972874030,3000,86016881470,228498438330,56505108950,432410118550,-119404034115,13751156280,204081067830,11151521490,211379426,7967549869],p [i,b,j,o,f,ba,x,c,l,e,q,r,w,t,cR,y,cQ] [22,gO,22189059090,54731605511,g7,28179452888,gq,24180107622,2200,gi,gG,g2,10084181272,gg,bV,8177782426,f9],p [i,b,j,o,f,x,c,l,e,b7,q,r,w,t,cR,y,eb] [22,gO,22189059090,82911058399,g7,gq,24180107622,2200,gi,28179452888,gG,g2,10084181272,gg,bV,8177782426,f9],p [i,b,j,f,x,c,l,e,b0,q,r,w,t,cR,y,ec,cv] [250,7500000000000,252148398750,229373093130,3204490317485,274773950250,25000,1663692927075,240460725675,3624225445890,-995033617625,114592969000,1460214839575,620650217,92929345750,11256182318,499899310080]]
@[reducible] def c15:List FQ.C:=[p [i,b,j,f,ba,x,c,l,b4,e,b7,q,r,w,t,y,ea] [12,bE,bv,16985351460,15978345284,d1,bC,bB,d5,dC,8314733704,eJ,dL,bG,e4,bF,U],p [i,b,j,bA,d,c,b4,b5,bz,b7,b0,r,w,bK,cR,b2,bT] [100,gA,g6,gB,gR,g9,gh,81391235000,gK,g5,gS,-374296886160,45837187600,4743312178,20148129383,10000,37171738300],p [i,b,j,o,f,x,c,l,b4,e,b7,q,r,w,t,y,dg] [2,I,D,845517704,2830891910,dR,b3,B,bi,bw,ca,dT,bl,J,bj,A,U],p [i,b,j,o,f,x,c,l,e,b7,q,r,w,t,cS,y,cQ] [20,cb,cg,98423399285,gf,gn,cI,bW,dq,40488464980,gE,cE,cd,d2,bV,cc,3816833671],p [i,b,j,f,ba,x,c,l,b4,e,b7,q,r,w,t,y,dg] [2,I,D,2830891910,845517704,dR,b3,B,bi,bw,3203328794,dT,bl,J,bj,A,U],p [i,b,j,o,f,ba,x,c,l,e,q,r,w,t,cS,y,cQ] [20,cb,cg,57934934305,gf,40488464980,gn,cI,bW,dq,gE,cE,cd,d2,bV,cc,3816833671],p [i,b,j,o,f,ba,x,c,l,e,q,r,w,t,cS,y,eb] [20,cb,cg,57934934305,gf,40488464980,gn,cI,bW,dq,gE,cE,cd,d2,bV,cc,3816833671],p [i,b,j,f,x,c,l,e,b0,q,r,w,t,cS,y,ec,cv] [190,5700000000000,191632783050,182764393730,2441122623285,208828202190,19000,1260682723275,186474052815,2754907859050,-756225549395,87090656440,1106039376775,620650217,70626302770,8529872553,384640417310],p [i,b,j,bA,d,c,b4,b5,bz,b7,b0,r,w,bK,cS,b2,bT] [240,gQ,gv,gP,gl,gy,gJ,gm,g4,gw,gu,-938608785550,ga,3324697474,60444388149,24000,89212171920],p [i,b,j,f,x,c,l,cu,cn,b0,q,co,cp,cr,cy,bU,bo] [4,bP,bR,61202935596,22729498185,bS,400,1367135462,1866255170,25463769109,65137692689,5436697212,26200840723,-15888693246,bQ,cm,bN],p [i,b,j,o,f,ba,x,c,l,dD,b0,q,cr,cy,bK,bU,bo] [6,br,bt,fa,eN,eC,et,bH,600,cG,eF,eI,g0,bm,cl,dN,bs],p [i,b,j,bA,d,c,l,b4,b5,bz,b7,b0,cr,cy,bK,e7,bo] [12,bE,bv,f4,f2,bC,bB,eM,df,e0,eB,d1,g3,bG,bD,dr,bF],p [i,b,j,o,f,ba,x,c,l,b4,e,q,cr,cy,t,e8,bo] [2,I,D,fd,f3,ca,cM,b3,B,bi,bw,db,bl,J,bj,U,A],p [i,b,j,bA,d,f,c,l,b4,b5,bz,b0,q,cr,cy,cx,bo] [2,I,D,8178897295,6856392562,16094006060,b3,B,cG,bx,bY,bY,7580541586,bl,J,U,A],p [i,b,j,f,x,c,l,cP,e,b7,q,cr,cy,t,cq,ee,bo] [2,I,D,dO,f5,b3,B,fi,bw,ca,dW,bl,J,bj,e5,U,A],p [i,b,j,bA,d,c,l,b4,b5,bz,b7,b0,cr,cy,bK,cR,bo] [100,gA,g6,gB,gR,g9,10000,gh,81391235000,gK,g5,gS,-374296886160,45837187600,4743312178,20148129383,37171738300]]
@[reducible] def c16:List FQ.C:=[p [i,b,j,bA,d,c,l,b4,b5,bz,b7,b0,cr,cy,bK,cS,bo] [240,gQ,gv,gP,gl,gy,24000,gJ,gm,g4,gw,gu,-938608785550,ga,3324697474,60444388149,89212171920],p [i,b,j,f,x,c,l,cu,cn,b0,q,co,cp,cs,cz,bU,bo] [4,bP,bR,61202935596,22729498185,bS,400,1367135462,1866255170,25463769109,65137692689,5436697212,26200840723,15888693246,bQ,cm,bN],p [i,b,j,o,f,ba,x,c,l,dD,b0,q,cs,cz,bK,bU,bo] [6,br,bt,fa,eN,eC,et,bH,600,cG,eF,eI,26567310793,bm,cl,dN,bs],p [i,b,j,bA,d,c,l,b4,b5,bz,b7,b0,cs,cz,bK,e7,bo] [12,bE,bv,f4,f2,bC,bB,eM,df,e0,eB,d1,97300762735,bG,bD,dr,bF],p [i,b,j,o,f,ba,x,c,l,b4,e,q,cs,cz,t,e8,bo] [2,I,D,fd,f3,ca,cM,b3,B,bi,bw,db,7960268941,J,bj,U,A],p [i,b,j,bA,d,f,c,l,b4,b5,bz,b0,q,cs,cz,cx,bo] [2,I,D,8178897295,6856392562,16094006060,b3,B,cG,bx,bY,bY,7580541586,7960268941,J,U,A],p [i,b,j,f,x,c,l,cP,e,b7,q,cs,cz,t,cq,ee,bo] [2,I,D,dO,f5,b3,B,fi,bw,ca,dW,7960268941,J,bj,e5,U,A],p [i,b,j,bA,d,c,l,b4,b5,bz,b7,b0,cs,cz,bK,cR,bo] [100,gA,g6,gB,gR,g9,10000,gh,81391235000,gK,g5,gS,374296886160,45837187600,4743312178,20148129383,37171738300],p [i,b,j,bA,d,c,l,b4,b5,bz,b7,b0,cs,cz,bK,cS,bo] [240,gQ,gv,gP,gl,gy,24000,gJ,gm,g4,gw,gu,938608785550,ga,3324697474,60444388149,89212171920],p [h,N,f,ba,dh,c,g,e,bf,b2,dF,ch,ce,ci,t,di,hk] [12,bv,15887930276,375887894276,dr,bC,bB,104485662204,bE,471765164052,bD,bG,118222699404,bF,147063861492,66286817460,2626017431],p [h,N,f,ba,c,g,e,bf,b2,dF,ch,ce,ci,t,di,j1,dj] [6,bt,7943965138,gk,bH,600,52242831102,br,gL,bc,bm,gj,bs,73531930746,f0,gc,28909185359],p [h,N,f,ba,c,g,e,bf,b2,dF,ch,ce,ci,t,di,j2,dj] [6,bt,7943965138,gk,bH,600,52242831102,br,gL,bc,bm,gj,bs,73531930746,f0,gc,28909185359],p [h,N,f,ba,c,g,e,bf,b2,dF,ch,ce,ci,t,di,j3,dj] [6,bt,7943965138,gk,bH,600,52242831102,br,gL,bc,bm,gj,bs,73531930746,f0,gc,28909185359],p [h,N,bA,dh,c,g,e,bf,b2,b1,ch,ce,ci,t,di,j4,dj] [4,bR,227391481528,36971561292,bS,400,bY,bP,459279954220,dM,bQ,190420016236,bN,bX,129487099348,bD,2759740543],p [h,N,ba,dh,c,g,e,bu,bf,b2,b1,dF,ch,ci,t,hl,hk] [12,bv,139442495468,dr,bC,bB,53318277640,102334769128,bE,235319765244,118222699404,bD,bG,bF,95896476928,e0,2626017431],p [h,N,d,z,b8,g,M,ct,e,bu,bf,b2,b1,r,bO,ce,bb] [1,cF,fh,eK,eX,100,U,eE,cm,eA,d8,56238365763,e2,eV,cK,ck,cJ]]
@[reducible] def c17:List FQ.C:=[p [h,N,d,z,b8,g,M,ct,e,bu,b1,r,bO,ce,cA,fx,bb] [1,cF,fh,eK,eX,100,U,eE,cm,eA,e2,eV,cK,ck,56238365763,-30000000000,cJ],p [h,N,d,z,b8,g,M,ct,e,bu,b1,r,bO,ce,fy,fz,bb] [1,cF,fh,eK,eX,100,U,eE,cm,eA,e2,eV,cK,ck,-46238365763,10000000000,cJ],p [h,N,d,z,b8,g,M,ct,e,bu,b1,r,bO,ce,fA,fB,bb] [1,cF,fh,eK,eX,100,U,eE,cm,eA,e2,eV,cK,ck,26238365763,d8,cJ],p [h,o,d,z,g,M,e,bu,bf,b2,b1,j6,ef,j8,hm,b6,bb] [8,5463375046,206846440120,9693014238,800,f9,6511298800,108843236176,240000000000,297231457918,57213617240,18485780646,140351614422,11788632345,3666975008,8068748760,2973739064],p [h,b,o,d,c,g,M,b5,e,cO,eg,bL,eh,W,j9,ei,hn] [1,d8,e2,13144184836,eu,100,U,165769373,648142977,cL,4460822223,1409197167,12181604166,10390019563,cF,cK,cJ]]
@[reducible] def c18:List FQ.C:=[p [h,N,bA,ba,dh,c,g,bp,e,b9,bf,b2,ch,ce,ci,t,di,dj] [4,bR,17968533236,117818940188,63144135036,bS,400,bD,27194886726,bD,bP,267347746764,bQ,94453912508,bN,eO,42245186868,578692731],p [h,N,d,dh,c,g,bp,e,bu,b9,bf,b2,b1,ch,ci,t,hl,dj] [4,bR,53120351592,63144135036,bS,400,bD,6528106268,41333560916,bD,bP,78439921748,76485379272,bQ,bN,eZ,52208725640,578692731],p [h,N,ba,bk,dh,c,g,M,bp,cO,bf,b2,b1,ch,ce,ci,bd,jb] [36,36309369420,407273982694,24837664887,98678025280,39567448836,3600,1303064221,16698541387,532118004992,0xfb75043000,1604050480620,223698117267,16501387536,449045592444,13381825788,449027792039,bx],p [h,N,o,d,f,bk,z,b8,g,M,b5,b9,bf,b2,jc,ch,dG,ci] [10,cY,dx,dA,dS,e3,dy,dc,1000,bi,dB,dZ,dU,gI,3712432703,da,dp,d9],p [h,N,o,d,f,bk,z,b8,g,M,b5,b9,bf,b2,r,bO,dG,bb] [10,cY,dx,dA,dS,e3,dy,dc,1000,bi,dB,dZ,dU,gI,cH,da,dp,d9],p [h,N,o,d,f,bk,z,b8,g,M,b5,b9,r,bO,dG,cA,fx,bb] [10,cY,dx,dA,dS,e3,dy,dc,1000,bi,dB,dZ,cH,da,dp,gI,-300000000000,d9],p [h,N,o,d,f,bk,z,b8,g,M,b5,b9,r,bO,dG,fy,fz,bb] [10,cY,dx,dA,dS,e3,dy,dc,1000,bi,dB,dZ,cH,da,dp,-315870116326,100000000000,d9],p [h,N,o,d,f,bk,z,b8,g,M,b5,b9,r,bO,dG,fA,fB,bb] [10,cY,dx,dA,dS,e3,dy,dc,1000,bi,dB,dZ,cH,da,dp,115870116326,dU,d9],p [h,N,d,c,g,bp,e,bu,b9,bf,b2,b1,ef,fC,fD,hm,cs,bb] [2,D,54859786446,b3,B,bc,bx,eO,bc,I,42492417742,34970232768,eZ,22831905952,31572067518,J,7438928479,A],p [h,N,d,c,g,bp,e,bu,b9,bf,b2,b1,ef,fC,fD,jd,be,bb] [2,D,54859786446,b3,B,bc,bx,eO,bc,I,42492417742,34970232768,eZ,22831905952,31572067518,4688697223,J,A],p [h,N,d,c,g,bp,e,bu,b9,bf,b2,b1,ef,fC,fD,cT,bO,bb] [2,D,54859786446,b3,B,bc,bx,eO,bc,I,42492417742,34970232768,eZ,22831905952,31572067518,4688697223,J,A],p [h,b,o,d,z,b8,g,M,e,bu,b2,b1,bL,b6,ho,ej,jg,dH] [2,I,eW,fl,dt,cL,B,bc,bx,bX,52476731526,fj,ey,D,J,ck,ck,A],p [h,b,o,d,z,b8,g,M,e,bu,b2,b1,bL,ek,hp,ej,jh,dk] [2,I,eW,fl,dt,cL,B,bc,bx,bX,52476731526,fj,ey,D,J,ck,ck,A],p [h,b,o,d,z,b8,g,M,e,bu,b1,bL,W,ek,ei,ej,hq,dk] [2,I,eW,fl,dt,cL,B,bc,bx,bX,fj,ey,20780039126,D,J,ck,ck,A],p [h,b,f,z,b8,g,M,e,b9,b2,b1,dl,ji,V,cr,b6,jj,bb] [6,br,200081166138,112306987730,14982016016,600,bZ,dY,bX,96001047230,85103181990,51959773260,66197443586,-79170582304,25947946405,bt,bm,bs],p [h,b,N,o,d,c,g,M,b5,bz,b9,b2,b1,V,fE,bo,dH,jk] [2,I,D,48000,64743549674,b3,B,bc,bx,116390258826,48952239090,77124439054,11047754910,-48952239090,fZ,J,A,dc]]
@[reducible] def c19:List FQ.C:=[p [h,b,N,f,bk,z,b8,g,M,b5,b1,V,W,fE,bo,dH,jl,bn] [6,br,bt,120910583834,12973138718,60347214470,66941789276,600,bZ,dY,f0,-12973138718,36393839942,25947946405,bm,bs,132394887172,dC],p [h,b,N,o,d,z,b8,g,M,ct,bu,b2,V,fE,bo,dH,jm,hr] [10,dU,cY,dx,dA,dy,dc,1000,bi,122084401164,30247891056,115870116326,-109885155978,cH,da,d9,dB,dp],p [h,b,o,d,f,z,b8,g,M,e,b9,b2,dl,V,jn,b6,y,el] [30,900000000000,359318466364,37866195152,45310372052,362942607892,8712636494,3000,cG,24417370500,d2,347610348978,193601422714,-329655467934,63542288439,30257807850,13751156280,11151521490],p [h,b,N,f,bk,z,g,M,e,b9,b2,dl,V,hs,bT,dk,jo,jp] [24,dd,d6,59571144568,4691314268,308985618972,2400,13086286872,19533896400,108843236176,313072549572,167681959098,-281216509542,53749186617,d0,de,300255594018,271102035360],p [h,b,N,o,d,z,b8,g,M,e,b9,b1,V,W,hs,bT,dk,jq] [9,270000000000,9077342355,82668366982,191368169644,31442213282,41334075491,900,4907357577,7325211150,dv,63847457470,-40816213566,11877748935,9382615396,4125346884,3345456447,96800711357],p [h,b,c,g,bM,V,W,bg,b6,be,bq,bh,cf,bI,bd,bn,ht,dm] [6,br,bH,600,106040942252,334480685346,307137719062,-60920925495,bt,bm,bZ,bs,155542209572,214225867724,179999982000,75089283696,e6,82729040328],p [h,b,c,g,bM,V,W,bg,b6,be,bq,bh,cf,bI,bd,bn,jr,dm] [24,dd,ds,2400,292918764656,903173664468,884032739824,-176010496611,d6,d0,dY,de,449909770076,766672530404,719999928000,316762760328,e6,388335850716],p [h,b,d,bk,c,g,W,b6,be,bq,bg,bh,cf,bI,bd,bn,ht,cB] [4,bP,212081884504,cZ,bS,400,f8,bR,bQ,bD,15132830561,bN,33000844880,50312805528,dM,50059522464,e1,167834430012],p [h,b,g,b1,bM,V,W,bg,b6,be,bq,bh,fF,bI,bd,bn,cN,fG] [6,br,600,127965862796,78464595476,251751645018,251985025510,g1,bt,bm,bZ,bs,e6,fg,52034119204,75089283696,bH,217289477930],p [h,b,c,g,bM,V,W,bg,b6,be,bq,bh,cf,fF,bI,bd,bn,dE] [6,br,89323615134,600,78464595476,251751645018,251985025510,g1,bt,bm,bZ,bs,127965862796,e6,186649520948,179999982000,75089283696,82729040328],p [h,b,d,bk,c,g,W,b6,be,bq,bg,bh,cf,fF,bI,bd,bn,cB] [4,bP,212081884504,cZ,bS,400,f8,bR,bQ,bD,15132830561,bN,33000844880,e1,50312805528,dM,50059522464,167834430012],p [h,b,g,bp,b1,V,W,bg,b6,be,bq,bh,bI,bd,bn,cN,fG,hu] [2,I,B,cl,eD,eT,eS,f7,D,J,du,A,eR,46233842484,d7,b3,68003434621,fb],p [h,b,c,g,bp,V,W,bg,b6,be,bq,bh,cf,bI,bd,bn,dE,hu] [2,I,54237283105,B,cl,eT,eS,f7,D,J,du,A,eD,38795912748,dz,d7,ff,fb],p [h,b,d,bk,g,bp,W,b6,be,bg,bh,cf,fH,bI,bd,bn,cN,cB] [4,bP,44175490560,bD,400,bD,f8,bR,bQ,6408639313,bN,24276653632,eY,76485379272,dM,54421618088,bS,63144135036],p [h,b,g,b1,bM,V,W,bg,b6,be,bh,fH,bI,bd,bn,hv,cN,fG] [2,I,B,17209729792,6161926882,18485780646,33103892890,fZ,D,J,A,bx,bY,42790264208,bX,bc,b3,54617935512],p [h,b,c,g,bM,V,W,bg,b6,be,bh,cf,fH,bI,bd,bn,hv,dE] [2,I,37408205720,B,6161926882,18485780646,33103892890,fZ,D,J,A,17209729792,bx,47676188236,dz,bX,bc,35210014118]]
@[reducible] def c20:List FQ.C:=[p [h,b,f,c,g,bp,b1,V,dn,W,bg,b6,be,bq,bh,cU,bn,dm] [16,gM,920387400996,17585532816,1600,e1,1400387352996,21746788848,gF,1663093958720,-420954563615,16137497520,7333950016,eY,5947478128,gN,go,1429599162524],p [h,b,c,g,bp,b1,V,W,bg,b6,be,bq,bh,cU,bd,bn,js,cB] [256,7680000000000,281368525056,25600,450836686572,4602536814740,711288638572,4082422285272,804032334993,258199960320,117343200256,52090390400,95159650048,2477129403688,3077462417260,3378802776832,gF,0x944a07c9ba4],p [h,b,f,c,g,b1,V,dn,W,bg,b6,be,bq,bh,cU,bn,jt,dm] [16,gM,1188345951548,17585532816,1600,1668345903548,dQ,450836686572,2002143553296,-534426806961,16137497520,7333950016,eY,5947478128,662011860124,go,e1,1927236470692],p [h,b,o,d,c,g,bp,V,W,bg,b6,be,bq,bh,cU,bd,bn,cB] [2,I,38795912748,ff,b3,B,cl,eT,eS,f7,D,J,du,A,eR,dz,d7,fb],p [h,b,c,g,bp,ct,b1,V,dn,W,bg,b6,be,bq,bh,bd,dm,hw] [24,dd,ds,2400,e6,316762760328,691635762344,32620183272,263220972076,1367484724360,-279195528635,d6,d0,dY,de,28364165656,735453476636,gN],p [h,b,o,d,c,g,bp,ct,V,W,bg,b6,be,bq,bh,bd,cB,hw] [2,I,eD,ff,b3,B,cl,d7,eT,eS,f7,D,J,du,A,dz,fb,eR],p [h,b,c,g,e,V,W,bg,b6,be,t,hx,bh,cf,bI,bd,ju,dm] [4,bP,bS,400,bY,53695794764,148951667780,-22620305881,bR,bQ,bX,53695794764,bN,129487195348,244115907000,66304193236,bD,70420028236],p [h,b,d,bk,c,g,e,W,b6,be,t,em,bg,bh,cf,bI,bd,cB] [4,bP,61589585476,cZ,bS,400,bY,f8,bR,bQ,bX,bc,4227591501,bN,22095605820,39407566468,dM,80592517532],p [h,b,d,c,g,e,b1,V,W,bg,b6,be,t,fJ,hx,em,bh,cU] [4,bP,137503115917,bS,400,bY,105304502147,45748878296,133057834844,-15920537882,bR,bQ,bX,20148153383,14695485853,bc,bN,73966078004],p [h,b,bA,d,bk,g,e,V,W,bg,b6,be,t,fK,bh,bd,cN,cB] [4,bP,21525350420,109606924920,cM,400,bY,-19561219384,2437639484,14570515877,bR,bQ,bX,bc,bN,141810466120,bS,121964215036],p [h,b,o,f,c,g,e,b1,bM,V,W,bg,b6,be,t,fL,fM,bh] [6,br,79900245328,80376742518,bH,600,dX,gx,gb,gC,gp,g1,bt,bm,dv,fg,bZ,bs],p [h,b,N,ba,c,g,bp,b9,bM,V,W,cT,cV,bq,bb,cf,bI,bd] [18,540000000000,18154684710,46327404363,19783724418,1800,6152109579,79190690082,171559742630,459953675262,420688732138,71499119607,8250693768,3662605575,6690912894,295455106274,362341577198,414481851555],p [h,b,N,o,d,c,g,bp,bM,V,W,cT,cV,bq,bb,cU,bd,bn] [2,I,D,54925117852,3651476191,b3,B,cl,16129205104,51105963918,58475146546,7944346623,J,du,A,eR,dz,d7],p [h,b,N,f,c,g,bp,ct,b1,V,dn,W,cT,cV,bq,bb,cU,jw] [16,gM,16137497520,920387400996,17585532816,1600,e1,go,1400387352996,21746788848,gF,1663093958720,420954563615,7333950016,eY,5947478128,gN,1429599162524],p [h,b,N,o,d,c,g,bp,ct,V,W,jx,cV,bq,bb,bd,hr,jy] [2,I,D,eD,ff,b3,B,cl,d7,-9796532010,1186975106,7281277359,J,du,A,dz,12514880616,60902495928],p [h,b,N,o,d,f,c,g,e,V,cC,W,cT,cV,t,fJ,em,bb] [6,br,bt,17860988878,18418300210,115864330016,bH,600,dX,31640278442,73966078004,125620674262,23880806823,bm,dv,15282419852,bV,bs]]
@[reducible] def c21:List FQ.C:=[p [h,b,N,d,c,g,e,b1,bM,V,cC,dn,W,cT,cV,t,fK,bb] [12,bE,bv,7127143816,bC,bB,dC,31420222804,2862450174,-24128366658,98502793889,46566911945,251241348524,47761613646,bG,e4,bZ,bF],p [h,b,N,o,f,c,g,e,b1,bM,V,W,cT,cV,t,fL,fM,bb] [6,br,bt,79900245328,80376742518,bH,600,dX,gx,gb,gC,gp,40238665413,bm,dv,fg,bZ,bs],p [h,b,N,o,d,c,g,bp,b9,b1,bM,V,cC,W,bO,en,bq,bb] [6,br,bt,26632081248,48978655953,bH,600,2050703193,d7,64421124074,49754750774,131022401446,22295490308,125365917174,bm,23833039869,dN,bs],p [h,b,N,o,d,f,c,g,e,V,cC,W,bO,en,t,fJ,em,bb] [6,br,bt,17860988878,18418300210,115864330016,bH,600,dX,31640278442,73966078004,125620674262,bm,23880806823,dv,15282419852,bV,bs],p [h,b,N,d,c,g,e,b1,bM,V,cC,dn,W,bO,en,t,fK,bb] [12,bE,bv,7127143816,bC,bB,dC,31420222804,2862450174,-24128366658,98502793889,46566911945,251241348524,bG,47761613646,e4,bZ,bF],p [h,b,N,o,f,c,g,e,b1,bM,V,W,bO,en,t,fL,fM,bb] [6,br,bt,79900245328,80376742518,bH,600,dX,gx,gb,gC,gp,bm,40238665413,dv,fg,bZ,bs],p [h,N,o,d,f,z,b8,g,M,e,b9,dl,V,cC,jz,fx,y,el] [3,dV,18987236386,37675840016,38420257706,6641192851,5107416212,300,bV,eQ,bj,2415532021,fY,cH,-90871814397,-90000000000,dP,ew],p [h,N,o,d,f,z,b8,g,M,e,b9,dl,V,cC,fy,fz,y,el] [3,dV,18987236386,37675840016,38420257706,6641192851,5107416212,300,bV,eQ,bj,2415532021,fY,cH,-60871814397,d8,dP,ew],p [h,N,o,d,f,z,b8,g,M,e,b9,dl,V,cC,fA,fB,y,el] [3,dV,18987236386,37675840016,38420257706,6641192851,5107416212,300,bV,eQ,bj,2415532021,fY,cH,871814397,90000000000,dP,ew]]
@[reducible] def c22:List FQ.C:=[p [h,b,o,d,f,bk,z,b8,g,M,b5,b9,b2,bL,b6,ho,cD,jA,dH] [20,cb,ev,eG,f6,ez,eU,fe,bW,cZ,dQ,es,gr,fk,cg,cd,dw,dw,cc],p [h,b,o,d,f,bk,z,b8,g,M,b5,b9,b2,bL,ek,hp,cD,jB,dk] [20,cb,ev,eG,f6,ez,eU,fe,bW,cZ,dQ,es,gr,fk,cg,cd,dw,dw,cc],p [h,b,o,d,f,bk,z,b8,g,M,b5,b9,b2,bL,ek,ei,cD,jC,dk] [20,cb,ev,eG,f6,ez,eU,fe,bW,cZ,dQ,es,gr,fk,cg,cd,dw,dw,cc],p [h,b,o,d,fp,c,g,M,b5,b9,cO,eg,bL,eh,dJ,W,ei,cD,hn] [3,90000000000,16571704365,36767224341,3386231403,3297287403,300,bV,eQ,bv,1500970854,3944673696,6004478279,26939477372,dV,6963812409,dP,dV,ew],p [h,o,d,z,b8,g,M,e,bu,bf,b1,bL,jD,cA,hy,eo,ej,hq,hz] [2,eW,fl,dt,cL,B,bc,bx,bX,I,fj,ey,D,64237112786,A,J,15563961407,12059904685,bm],p [h,o,d,c,g,M,e,cO,eg,bf,b1,bL,eh,cA,hy,eo,jE,jF,hz] [1,354977689,15728646719,eu,100,U,cm,cL,4295052850,d8,5168923766,1409197167,9597142283,32118556393,cJ,cK,cF,A,dP]]
@[reducible] def c23:List FQ.C:=[p [h,o,d,f,bk,z,b8,g,M,b5,b9,bf,bL,b6,dJ,cA,hA,hB,cD,jH] [20,ev,eG,f6,ez,eU,fe,bW,cZ,dQ,es,cb,fk,7600301791,12571570109,831740232652,cc,cd,27440265429,27502312560],p [h,o,d,bk,z,b8,g,M,b5,b9,cn,bf,b1,bL,dJ,cA,hA,hB,cD,hC] [9,43729506967,86497429568,29024650331,12676982490,22568844699,900,4907357577,7325211150,34048370665,34953951003,270000000000,40939557131,26184166602,9077342355,352140028533,3345456447,4125346884,15768255249,12376040652],p [h,o,d,f,bk,z,b8,g,M,b5,b9,bf,bL,dJ,cA,hD,eo,hC,jI,cD] [2,11047802910,13492936250,229431388,8914187636,dt,cL,B,bc,bx,10155486148,I,7503185988,D,83306786570,A,J,2422797843,935928311,4767418446],p [h,o,d,bk,z,b8,g,M,b5,b9,eg,bf,bL,eh,dJ,cA,hD,eo,jJ,cD] [2,11047802910,14618298401,11394343326,dt,cL,B,bc,bx,7675330458,3720233535,I,7503185988,1125362151,D,83306786570,A,J,bN,4767418446]]
end _F660_3
private theorem _k71:FQ.allOk 1 _F660_3.c0=true:=by decide +kernel
private theorem _k72:FQ.allOk 2 _F660_3.c1=true:=by decide +kernel
private theorem _k73:FQ.allOk 3 _F660_3.c2=true:=by decide +kernel
private theorem _k74:FQ.allOk 4 _F660_3.c3=true:=by decide +kernel
private theorem _k75:FQ.allOk 5 _F660_3.c4=true:=by decide +kernel
private theorem _k76:FQ.allOk 6 _F660_3.c5=true:=by decide +kernel
private theorem _k77:FQ.allOk 7 _F660_3.c6=true:=by decide +kernel
private theorem _k78:FQ.allOk 8 _F660_3.c7=true:=by decide +kernel
private theorem _k79:FQ.allOk 9 _F660_3.c8=true:=by decide +kernel
private theorem _k80:FQ.allOk 10 _F660_3.c9=true:=by decide +kernel
private theorem _k81:FQ.allOk 11 _F660_3.c10=true:=by decide +kernel
private theorem _k82:FQ.allOk 15 _F660_3.c11=true:=by decide +kernel
private theorem _k83:FQ.allOk 16 _F660_3.c12=true:=by decide +kernel
private theorem _k84:FQ.allOk 16 _F660_3.c13=true:=by decide +kernel
private theorem _k85:FQ.allOk 16 _F660_3.c14=true:=by decide +kernel
private theorem _k86:FQ.allOk 16 _F660_3.c15=true:=by decide +kernel
private theorem _k87:FQ.allOk 16 _F660_3.c16=true:=by decide +kernel
private theorem _k88:FQ.allOk 16 _F660_3.c17=true:=by decide +kernel
private theorem _k89:FQ.allOk 17 _F660_3.c18=true:=by decide +kernel
private theorem _k90:FQ.allOk 17 _F660_3.c19=true:=by decide +kernel
private theorem _k91:FQ.allOk 17 _F660_3.c20=true:=by decide +kernel
private theorem _k92:FQ.allOk 17 _F660_3.c21=true:=by decide +kernel
private theorem _k93:FQ.allOk 18 _F660_3.c22=true:=by decide +kernel
private theorem _k94:FQ.allOk 19 _F660_3.c23=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x162:MixRules62 .psi 1024 ⟨27946993183,26847897382,-29999997000,5015298822,19460820723,-24476103545,-4227591501,0,30000000000,30000005000,545261953,813912350,-10390019563,100,1008593595,0,458371876⟩ 371717383:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u6:=h.pay.pole.1;have u8:=h.pay.floor;have u9:=h.pay.pos;have k0:=h.q.he.1;have k1:=h.q.he.2;have k2:=h.q.hv.1;have k3:=h.q.hv.2;have k4:=h.q.hc;have k5:=h.q.hL;have k6:=h.q.hi;have k7:=h.q.hr;have p1:=h.limit;have p2:=h.cz;have p3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,y1,w9,x4⟩|⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1⟩
  ·have fee73:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1,w4⟩
   ·exact FQ.g15 _k82 0 k4 k6 h.q.hs p3 p2 u9 u6 un ue ezr erz q2 y1 x4 t1
   ·exact FQ.g15 _k82 1 k4 k6 h.q.hs p3 u9 u6 un ue ezr erz q2 y1 x4 t1 w4
  ·have fee73:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y5⟩|q3
   ·exact False.elim (FQ.f8 _k78 0 k0 k2 k3 h.b0 h.so az hz.hw q2 q3)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k71 0 q3 q0)
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·rcases step53 T (2049) with q7|q7
      ·rcases splitGap53 h.modT (by decide) (512) with q5|q5
       ·exact FQ.g16 _k83 0 k4 k5 k6 k7 p3 p2 ue ezr erz az hz.hw q2 y1 q8 q4 q5
       ·exact False.elim (FQ.f2 _k72 0 un q7 q5)
      ·rcases splitGap53 h.modT (by decide) (512) with q5|q5
       ·exact FQ.g16 _k83 1 k4 k5 k0 k2 p3 p2 u8 ezr erz az q2 y1 q8 q4 q7 q5
       ·rcases step53 w (0) with q6|q6
        ·exact FQ.g16 _k83 2 k4 k5 k7 h.q.ha p3 p2 u8 re ue ezr erz q2 y1 q4 q5 q6
        ·rcases splitGap53 h.modT (by decide) (514) with y4|y4
         ·rcases h.uCases with y9|⟨y9,m9,m3,x0,m7⟩
          ·rcases step53 p (1976) with t3|t3
           ·exact FQ.g16 _k83 3 k4 k5 k0 k2 p3 p2 erz az q2 y1 q8 q4 q6 y4 y9 t3
           ·exact FQ.g16 _k83 4 k4 k5 k0 k2 p3 p2 u8 erz az q2 y1 q8 q4 q6 y9 t3
          ·exact FQ.g16 _k83 5 k4 k5 k0 k2 p3 p2 u8 ezr erz az q2 y1 q8 q4 q5 y9
         ·exact FQ.g16 _k83 6 k4 k5 k2 k7 p3 p2 u8 ez ezr erz az hz.hw q2 y1 q4 y4
     ·exact FQ.g16 _k83 7 k4 k5 k2 k7 p3 u8 ue ezr erz az hz.hw q2 y1 q8 q4 y6
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k71 0 q0 q1)
     ·rcases fee73 with ⟨q7,q9⟩|⟨q7,q9,t2⟩
      ·exact FQ.g16 _k83 8 k4 k5 k0 k2 k3 k7 p3 p2 av ezr erz q2 y1 q3 q4 q9
      ·exact FQ.g16 _k83 9 k4 k5 k0 k2 k3 k7 p3 av ezr erz q2 y1 q3 q4 q9 t2
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·exact FQ.g16 _k83 10 k4 k5 k1 k6 p3 p2 p1 u6 un ez ezr q2 y1 q3 q8 q4
     ·exact FQ.g16 _k83 11 k4 k5 k1 k6 p3 p1 u6 un ez ezr q2 y1 q3 q8 q4 y6
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,q9⟩|q7|q7|q7
      ·exact False.elim (FQ.f1 _k71 1 q0 q7)
      ·exact False.elim (FQ.f3 _k73 0 q8 q7)
      ·exact FQ.g16 _k83 12 k4 k5 k0 k6 k2 k7 p3 p2 ut erz q2 y1 q0 y3 q4 q7
      ·exact FQ.g16 _k83 13 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q7
      ·exact FQ.g16 _k83 14 k4 k5 k2 k7 p3 p2 p1 ut ezr erz q2 y1 q0 q4 q7 q9
      ·exact FQ.g16 _k83 15 k4 k5 k0 k2 k3 k7 p3 p2 ut erz q2 y1 q0 y8 q4 q7
      ·exact FQ.g16 _k84 0 k4 k5 k2 k3 k7 p3 p2 p1 ut ezr erz q2 y1 q0 q4 q7
      ·exact FQ.g16 _k84 1 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q7
     ·exact FQ.g16 _k84 2 k4 k5 k0 k2 k3 k7 p3 p1 ut erz q2 y1 q0 y3 q4 y6
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·rcases h.zero66 with q7|q7|q7|q7
      ·exact False.elim (FQ.f1 _k71 1 q0 q7)
      ·exact False.elim (FQ.f3 _k73 0 q8 q7)
      ·rcases h.zero67 with q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k71 1 q0 q5)
       ·exact False.elim (FQ.f3 _k73 0 q8 q5)
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k71 1 q0 q6)
        ·exact False.elim (FQ.f3 _k73 0 q8 q6)
        ·exact FQ.g16 _k84 3 k4 k5 k0 k6 k7 p3 p2 ut erz hz.hw q2 y1 q0 q4 q5 q6
        ·exact FQ.g16 _k84 4 k4 k5 k0 k3 k7 p3 p2 p1 ut erz hz.hw q2 y1 q0 q4 q6
        ·exact FQ.g16 _k84 5 k4 k5 k7 p3 p2 p1 ut ezr erz q2 y1 q0 q4 q7 q6 t8
        ·exact FQ.g16 _k84 6 k4 k5 k7 p3 p2 ut erz hz.hw q2 y1 q0 y8 y3 q4 q7 q6
        ·exact FQ.g16 _k84 7 k4 k5 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q7 q6
        ·exact FQ.g16 _k84 1 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q6
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k71 1 q0 q6)
        ·exact False.elim (FQ.f3 _k73 0 q8 q6)
        ·exact FQ.g16 _k84 8 k4 k5 k6 k7 p3 p2 ut ezr erz q2 y1 q0 q4 q7 t4 q6
        ·exact FQ.g16 _k84 4 k4 k5 k0 k3 k7 p3 p2 p1 ut erz hz.hw q2 y1 q0 q4 q6
        ·exact FQ.g16 _k84 9 k4 k5 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q7 q6 t8
        ·exact FQ.g16 _k84 10 k4 k5 k2 k7 p3 p2 ut erz q2 y1 q0 y8 y3 q4 q7 q6
        ·exact FQ.g16 _k84 7 k4 k5 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q7 q6
        ·exact FQ.g16 _k84 1 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q6
       ·exact FQ.g16 _k84 11 k4 k5 k6 k7 p3 p2 ut av erz q2 y1 q0 y3 q4 q7 q5
       ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,t8⟩|q6|q6|q6
        ·exact False.elim (FQ.f1 _k71 1 q0 q6)
        ·exact False.elim (FQ.f3 _k73 0 q8 q6)
        ·exact FQ.g16 _k84 12 k4 k5 k7 p3 p2 ut ezr erz q2 y1 q0 y3 q4 q7 q5 q6
        ·exact FQ.g16 _k84 4 k4 k5 k0 k3 k7 p3 p2 p1 ut erz hz.hw q2 y1 q0 q4 q6
        ·exact FQ.g16 _k84 9 k4 k5 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q7 q6 t8
        ·exact FQ.g16 _k84 10 k4 k5 k2 k7 p3 p2 ut erz q2 y1 q0 y8 y3 q4 q7 q6
        ·exact FQ.g16 _k84 7 k4 k5 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q7 q6
        ·exact FQ.g16 _k84 1 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q6
       ·exact FQ.g16 _k84 13 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q5
      ·rcases h.zero67 with q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k71 1 q0 q5)
       ·exact False.elim (FQ.f3 _k73 0 q8 q5)
       ·exact FQ.g16 _k84 14 k4 k5 k0 k6 k2 k7 p3 p2 ut erz q2 y1 q0 q4 q7 q5
       ·exact FQ.g16 _k84 15 k4 k5 k2 k7 p3 p2 ut ue ezr erz q2 y1 q0 q4 q7 t4
       ·exact FQ.g16 _k85 0 k4 k5 k2 k7 h.q.ha p3 p2 re ut erz q2 y1 q0 y3 q4 q5
       ·exact FQ.g16 _k85 1 k4 k5 k7 p3 p2 re ut ezr erz q2 y1 q0 y8 q4 q7 q5
       ·exact FQ.g16 _k85 2 k4 k5 k0 k2 k7 p3 p2 ut erz q2 y1 q0 y8 q4 q7 q5
     ·exact FQ.g16 _k85 3 k4 k5 k1 k6 k2 p3 p1 u6 un ezr erz q2 y1 y3 q4 y6
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·exact FQ.g16 _k85 4 k4 k5 k2 k7 p3 p2 re ut ez erz q2 y1 q0 y8 y3 q4
     ·exact FQ.g16 _k85 5 k4 k5 k2 k7 p3 re ut ez erz q2 y1 q0 y8 y3 q4 y6
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·rcases h.zero67 with q7|q7|q7|⟨q7,q9⟩|q7|q7|q7
      ·exact False.elim (FQ.f1 _k71 1 q0 q7)
      ·exact False.elim (FQ.f3 _k73 0 q8 q7)
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k71 1 q0 q5)
       ·exact False.elim (FQ.f3 _k73 0 q8 q5)
       ·exact FQ.g16 _k85 6 k4 k5 k0 k6 k2 k7 p3 p2 ut erz q2 y1 q0 q4 q7 q5
       ·exact FQ.g16 _k83 13 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k83 14 k4 k5 k2 k7 p3 p2 p1 ut ezr erz q2 y1 q0 q4 q5 t4
       ·exact FQ.g16 _k85 7 k4 k5 k0 k2 k7 p3 p2 ut ez erz q2 y1 q0 y3 q4 q5
       ·exact FQ.g16 _k85 8 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k85 9 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k71 1 q0 q5)
       ·exact False.elim (FQ.f3 _k73 0 q8 q5)
       ·exact FQ.g16 _k85 10 k4 k5 k6 k2 k7 p3 p2 ut ezr erz q2 y1 q0 q4 q9 q5
       ·exact FQ.g16 _k85 11 k4 k5 k0 k7 p3 p2 p1 ut ez erz hz.hw q2 y1 q0 q4 q5
       ·exact FQ.g16 _k85 12 k4 k5 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5 t4
       ·exact FQ.g16 _k85 13 k4 k5 k0 k2 k3 k7 p3 p2 ut erz q2 y1 q0 y3 q4 q5
       ·exact FQ.g16 _k85 8 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k85 9 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
      ·exact FQ.g16 _k85 14 k4 k5 k0 k2 k7 p3 p2 ut ez erz q2 y1 q0 y3 q4 q7
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k71 1 q0 q5)
       ·exact False.elim (FQ.f3 _k73 0 q8 q5)
       ·exact FQ.g16 _k85 15 k4 k5 k2 k7 p3 p2 ut ezr erz q2 y1 q0 y3 q4 q7 q5
       ·exact FQ.g16 _k83 13 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k85 12 k4 k5 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5 t4
       ·exact FQ.g16 _k85 13 k4 k5 k0 k2 k3 k7 p3 p2 ut erz q2 y1 q0 y3 q4 q5
       ·exact FQ.g16 _k86 0 k4 k5 k2 k3 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k84 1 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q5
      ·exact FQ.g16 _k84 13 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q7
     ·exact FQ.g16 _k86 1 k4 k5 k1 k6 p3 p1 u6 un ez ezr q2 y1 q3 y3 q4 y6
    ·rcases fee73 with ⟨q1,q4⟩|⟨q1,q4,y6⟩
     ·rcases h.zero67 with q7|q7|q7|⟨q7,q9⟩|q7|q7|q7
      ·exact False.elim (FQ.f1 _k71 1 q0 q7)
      ·exact False.elim (FQ.f3 _k73 0 q8 q7)
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k71 1 q0 q5)
       ·exact False.elim (FQ.f3 _k73 0 q8 q5)
       ·exact FQ.g16 _k85 6 k4 k5 k0 k6 k2 k7 p3 p2 ut erz q2 y1 q0 q4 q7 q5
       ·exact FQ.g16 _k83 13 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k86 2 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 t4
       ·exact FQ.g16 _k86 3 k4 k5 k0 k2 k7 p3 p2 ut ez erz q2 y1 q0 y3 q4 q5
       ·exact FQ.g16 _k85 8 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k85 9 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k71 1 q0 q5)
       ·exact False.elim (FQ.f3 _k73 0 q8 q5)
       ·exact FQ.g16 _k85 10 k4 k5 k6 k2 k7 p3 p2 ut ezr erz q2 y1 q0 q4 q9 q5
       ·exact FQ.g16 _k83 13 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k86 4 k4 k5 k2 k3 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 t4
       ·exact FQ.g16 _k86 5 k4 k5 k0 k2 k3 k7 p3 p2 ut erz q2 y1 q0 y3 q4 q5
       ·exact FQ.g16 _k86 0 k4 k5 k2 k3 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k84 1 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q5
      ·exact FQ.g16 _k86 6 k4 k5 k0 k2 k3 k7 p3 p2 ut erz q2 y1 q0 y3 q4 q7
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,t4⟩|q5|q5|q5
       ·exact False.elim (FQ.f1 _k71 1 q0 q5)
       ·exact False.elim (FQ.f3 _k73 0 q8 q5)
       ·exact FQ.g16 _k86 7 k4 k5 k2 k7 p3 p2 ut ezr erz q2 y1 q0 y3 q4 q7 q5
       ·exact FQ.g16 _k83 13 k4 k5 k0 k2 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k86 4 k4 k5 k2 k3 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 t4
       ·exact FQ.g16 _k86 5 k4 k5 k0 k2 k3 k7 p3 p2 ut erz q2 y1 q0 y3 q4 q5
       ·exact FQ.g16 _k86 0 k4 k5 k2 k3 k7 p3 p2 p1 ut ez erz q2 y1 q0 q4 q5
       ·exact FQ.g16 _k84 1 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q5
      ·exact FQ.g16 _k84 13 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 q4 q7
     ·exact FQ.g16 _k86 8 k4 k5 k1 k6 p3 p1 u6 un ez ezr q2 y1 q3 y3 q4 y6
  ·have fee73:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y5⟩|q3
   ·exact False.elim (FQ.f8 _k78 1 k0 k2 k3 h.b0 h.so az hz.hw q2 q3)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k71 0 q3 q0)
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k86 9 k4 k5 k2 k7 p3 p2 u8 ue ezr erz az hz.hw q2 y1 q8 q4
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k71 0 q0 q1)
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k86 10 k4 k5 k0 k2 k3 k7 p3 p2 av ezr erz q2 y1 q3 q4 q9
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k86 11 k4 k5 k1 k6 p3 p2 p1 u6 un ez ezr q2 y1 q3 q8 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k86 12 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k86 13 k4 k5 k1 k6 k2 p3 p2 p1 u6 un ezr erz q2 y1 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k86 14 k4 k5 k2 k7 p3 p2 re ut ez erz q2 y1 q0 y8 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k86 15 k4 k5 k1 k6 p3 p2 p1 u6 un ez ezr q2 y1 q3 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k87 0 k4 k5 k1 k6 p3 p2 p1 u6 un ez ezr q2 y1 q3 y3 q4
  ·have fee73:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q3|⟨q3,y5⟩|q3
   ·exact False.elim (FQ.f8 _k78 2 k0 k2 k3 h.b0 h.so az hz.hw q2 q3)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k71 0 q3 q0)
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k87 1 k4 k5 k2 k7 p3 p2 u8 ue ezr erz az hz.hw q2 y1 q8 q4
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩|⟨q0,q8,y8,y3⟩
    ·rcases h.cash67 with q1|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k71 0 q0 q1)
     ·rcases fee73 with ⟨q7,q9⟩
      ·exact FQ.g16 _k87 2 k4 k5 k0 k2 k3 k7 p3 p2 av ezr erz q2 y1 q3 q4 q9
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k87 3 k4 k5 k1 k6 p3 p2 p1 u6 un ez ezr q2 y1 q3 q8 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k87 4 k4 k5 k0 k2 k3 k7 p3 p2 p1 ut erz q2 y1 q0 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k87 5 k4 k5 k1 k6 k2 p3 p2 p1 u6 un ezr erz q2 y1 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k87 6 k4 k5 k2 k7 p3 p2 re ut ez erz q2 y1 q0 y8 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k87 7 k4 k5 k1 k6 p3 p2 p1 u6 un ez ezr q2 y1 q3 y3 q4
    ·rcases fee73 with ⟨q1,q4⟩
     ·exact FQ.g16 _k87 8 k4 k5 k1 k6 p3 p2 p1 u6 un ez ezr q2 y1 q3 y3 q4
  ·have fee73:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q3,y5,t0⟩|⟨q3,y5,t0⟩|⟨q3,y5⟩
   ·exact FQ.g15 _k82 2 k4 k5 k6 p3 p2 u9 ut uv uk ez kz kwz q2 y1 t0
   ·exact FQ.g15 _k82 3 k4 k5 k6 p3 u9 ut uv uk ez kz kwz q2 y1 y5 t0
   ·exact FQ.g15 _k82 4 k4 k5 k6 p3 p2 u9 ut uv uk ez kz kwz y1 q3 y5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u6:=h.pay.pole.1;have u8:=h.pay.floor;have u9:=h.pay.pos;have k0:=h.q.he.1;have k1:=h.q.he.2;have k2:=h.q.hv.1;have k3:=h.q.hv.2;have k5:=h.q.hL;have k6:=h.q.hi;have k8:=h.q.ha;have p2:=h.cz;have p3:=h.bi;have p4:=h.b0;have p5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1,w9⟩|⟨q2,y1,w9⟩|⟨q2,y1⟩
  ·have fee73:=LocalBands73.low mix q2
   rcases hf with q3|q3
   ·rcases fee73 with ⟨q0,q8⟩
    ·rcases h.fix with q1|⟨q1,q4,y6⟩
     ·rcases splitGap53 h.q.hp (by decide) (1023) with q7|q7
      ·rcases step53 p (40909) with q5|q5
       ·rcases step53 w (-10246) with q6|q6
        ·exact False.elim (FQ.f7 _k77 0 k2 k3 k8 h.q.hK u8 ie q5 q6)
        ·rcases splitMultiple53 hb0 (by decide) (-49) with y4|y4
         ·exact False.elim (FQ.f6 _k76 0 k1 k2 k3 h.q.hK q7 q6 y4)
         ·exact FQ.g17 _k89 0 k5 k1 k3 h.q.hK p3 p2 u8 ut av cm hg y1 q3 q8 q1 q7 y4
       ·rcases step53 w (-10246) with q6|q6
        ·rcases step53 p (40913) with y4|y4
         ·exact False.elim (FQ.f9 _k79 0 k1 k2 k3 h.q.hK uk lf q1 q7 q6 y4)
         ·rcases step53 w (-10247) with y9|y9
          ·rcases step53 p (40920) with t3|t3
           ·exact False.elim (FQ.f9 _k79 1 k1 k2 k3 h.q.hK uk lf q1 q7 y9 t3)
           ·rcases step53 w (-10248) with t7|t7
            ·rcases splitMultiple53 hb0 (by decide) (-49) with t5|t5
             ·exact FQ.g16 _k87 9 k5 k2 k3 h.q.hK p3 p2 ut cm hg lf y1 q3 q8 q1 q7 t5
             ·exact FQ.g16 _k87 10 k5 k2 k3 p3 p2 ut cm hg lf y1 q3 q8 q1 q7 t7 t5
            ·rcases splitMultiple53 hb0 (by decide) (-49) with t5|t5
             ·exact False.elim (FQ.f6 _k76 1 k1 k2 k3 h.q.hK q7 t7 t5)
             ·exact FQ.g16 _k87 11 k5 k2 k3 p3 p2 ut cm hg lf y1 q3 q8 q1 q7 y9 t5
          ·rcases splitMultiple53 hb0 (by decide) (-49) with t3|t3
           ·exact False.elim (FQ.f6 _k76 2 k1 k2 k3 h.q.hK q7 y9 t3)
           ·exact FQ.g16 _k87 12 k5 k2 k3 p3 p2 ut cm hg lf y1 q3 q8 q1 q7 q6 t3
        ·rcases splitMultiple53 hb0 (by decide) (-49) with y4|y4
         ·exact False.elim (FQ.f6 _k76 0 k1 k2 k3 h.q.hK q7 q6 y4)
         ·exact FQ.g16 _k87 13 k5 k1 h.q.hK p3 p2 ut cm hg ie y1 q3 q8 q1 q7 q5 y4
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q5|q5
       ·exact FQ.g16 _k87 14 k5 k3 h.q.hK p3 p2 ut uv cm hg ie lf y1 q8 q1 q7 q5
       ·exact FQ.g17 _k89 1 k5 k6 h.q.hK p3 p2 u8 ut uv av cm hg ie y1 q8 q1 q7 q5
     ·exact FQ.g17 _k89 2 k5 k3 k8 h.q.hK p3 p2 u9 u8 uk cm hg ie y1 q3 q8 q4 y6
   ·rcases fee73 with ⟨q0,q8⟩
    ·exact FQ.g17 _k89 3 k5 k0 k6 k2 k8 p4 p5 p2 u9 u6 av cm hg q2 y1 q3 q8
  ·have fee73:=LocalBands73.one mix q2 (by decide)
   rcases hf with q3|q3
   ·rcases h.far1 hg more q2 with q0|q0
    ·rcases fee73 with ⟨q1,q4,y6⟩
     ·exact FQ.g16 _k87 15 k5 k6 p4 p5 p2 u9 um ut uv cm hg ie q2 y1 q3 y6
    ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k71 2 q0 q1)
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g16 _k88 0 k5 k6 p4 p5 p2 u9 um ut uv ie q2 y1 q3 q0 q4 t2
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g16 _k88 1 k5 k6 p4 p5 p2 u9 um ut uv ie q2 y1 q3 q1 q4 t2
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g16 _k88 2 k5 k6 p4 p5 p2 u9 um ut uv ie q2 y1 q3 q1 q4 t2
   ·rcases h.far1 hg more q2 with q0|q0
    ·rcases fee73 with ⟨q1,q4,y6⟩
     ·exact FQ.g17 _k89 4 k5 k0 k6 k2 k8 p4 p5 p2 u9 u6 av cm hg q2 y1 q3 y6
    ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
     ·exact False.elim (FQ.f1 _k71 2 q0 q1)
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g17 _k89 5 k5 k0 k6 k2 k8 p4 p5 p2 u9 u6 av q2 y1 q3 q0 q4 t2
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g17 _k89 6 k5 k0 k6 k2 k8 p4 p5 p2 u9 u6 av q2 y1 q3 q1 q4 t2
     ·rcases fee73 with ⟨q7,q9,t2⟩
      ·exact FQ.g17 _k89 7 k5 k0 k6 k2 k8 p4 p5 p2 u9 u6 av q2 y1 q3 q1 q4 t2
  ·have fee73:=LocalBands73.middle mix q2 (by decide) hp
   rcases id hp with q3|⟨q3,y5⟩|q3
   ·exact False.elim (FQ.f3 _k73 1 q2 q3)
   ·rcases fee73 with ⟨q0,q8,y8⟩|⟨q0,q8⟩
    ·exact FQ.g16 _k88 3 k0 k6 p4 p2 u9 ut uv cm hg ie ef gr q2 w9 y5 y8
    ·exact False.elim (FQ.f3 _k73 2 q3 q0)
   ·rcases fee73 with ⟨q0,q8,y8⟩|⟨q0,q8⟩
    ·exact False.elim (FQ.f3 _k73 3 q3 q0)
    ·exact FQ.g17 _k89 8 k5 k6 p3 p2 u8 ut uv av cm hg ie gr her hw w9 q3 q8
  ·have fee73:=LocalBands73.high mix q2 (by decide) (by decide)
   rcases fee73 with ⟨q3,y5⟩
   ·exact FQ.g17 _k89 9 k5 k6 p3 p2 u8 ut uv av cm hg ie gr her hw q2 w9 y5
  ·have fee73:=LocalBands73.high mix q2 (by decide) (by decide)
   rcases fee73 with ⟨q3,y5⟩
   ·exact FQ.g17 _k89 10 k5 k6 p3 p2 u8 ut uv av cm hg ie gr her hw q2 y1 y5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u6:=h.pay.pole.1;have u9:=h.pay.pos;have k0:=h.q.he.1;have k2:=h.q.hv.1;have k4:=h.q.hc;have k6:=h.q.hi;have k8:=h.q.ha;have p2:=h.cz;have p4:=h.b0;have p5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q1,q4⟩:=mixCell
     exact FQ.g18 _k93 0 k4 k0 k6 k2 k8 p4 p5 p2 u9 u6 av hg hs hL wax1 q3 q1 q4
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q1:=q3
      obtain ⟨q7,q9⟩:=mixCell
      exact FQ.g17 _k89 11 k4 k0 k6 p4 p5 p2 u9 ut uv hg ie hs hL wax1 q3 q7 q9
     ·have q1:=q3
      obtain ⟨q7,q9⟩:=mixCell
      exact False.elim (FQ.f2 _k72 1 hg q8 q7)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q1,q4,y6,w1⟩:=mixCell
     exact FQ.g18 _k93 1 k4 k0 k6 k2 k8 p4 p5 p2 u9 u6 av hg hs wax1 wax3 q3 q1 w1
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q1:=q3
      obtain ⟨q7,q9,t2,w3⟩:=mixCell
      exact FQ.g17 _k89 12 k4 k0 k6 p4 p5 p2 u9 ut uv hg ie hs wax1 wax3 q3 q7 w3
     ·have q1:=q3
      obtain ⟨q7,q9,t2,w3⟩:=mixCell
      exact False.elim (FQ.f2 _k72 2 hg q8 q7)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q1,q4,y6,w1⟩:=mixCell
     exact FQ.g18 _k93 2 k4 k0 k6 k2 k8 p4 p5 p2 u9 u6 av hg hs wax1 wax3 q3 q1 w1
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q1:=q3
      obtain ⟨q7,q9,t2,w3⟩:=mixCell
      exact FQ.g17 _k89 13 k4 k0 k6 p4 p5 p2 u9 ut uv ie hs y0 wax1 wax3 q3 q0 w3
     ·have q1:=q3
      obtain ⟨q7,q9,t2,w3⟩:=mixCell
      exact False.elim (FQ.f2 _k72 3 hg q8 q7)
   ·rcases nu with q3|q3
    ·have q0:=q3
     obtain ⟨q1,q4,y6⟩:=mixCell
     exact FQ.g18 _k93 3 k4 k0 k6 h.q.hs h.bi p2 u9 u6 av uk ur hs rv lmu y0 wax2 q3 y6
    ·have q0:=q3
     obtain ⟨q1,q4,y6⟩:=mixCell
     exact FQ.g16 _k88 4 k4 k0 k6 h.bi p2 u9 u6 ut uk ur hs rv y0 wax0 wax2 y6
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k94 0 k0 k6 k2 k8 p4 p5 p2 u9 u6 av cm hs hL lmu2 y0 y2 y q3 q0
    ·exact FQ.g19 _k94 1 k0 k6 k8 p4 p5 p2 u9 u6 av ue cm ie hs lmu2 y0 y2 y q3 q0
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q8⟩
    ·rcases nu with q1|q1
     ·exact FQ.g19 _k94 2 k0 k6 k2 k8 p4 p5 p2 u9 u6 av cm hs lmu y0 y2 y q3 q0 q1
     ·exact FQ.g18 _k93 4 k0 k6 p4 p5 p2 u9 ut uv cm ie hs lmu2 y0 y2 y q3 q0 q1
    ·rcases nu with q1|q1
     ·exact FQ.g19 _k94 3 k0 k6 k8 p4 p5 p2 u9 u6 av ur cm hs rv lmu y0 y2 y q8 q1
     ·exact FQ.g18 _k93 5 k0 k6 h.bi p2 u9 ut uk ur cm ie hs rv y0 y2 y q0 q8 q1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u8:=h.pay.floor;have u9:=h.pay.pos;have k0:=h.q.he.1;have k1:=h.q.he.2;have k2:=h.q.hv.1;have k3:=h.q.hv.2;have k4:=h.q.hc;have k5:=h.q.hL;have k6:=h.q.hi;have k8:=h.q.ha;have p2:=h.cz;have p3:=h.bi;have p4:=h.b0;have p5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,t9⟩|⟨y0,t9⟩|⟨y0,t9⟩
  ·have both73:=mainBands73 (by decide) (one y0) (mainY y0) (mainY y0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k78 3 k2 k3 k8 p4 p5 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k78 4 k2 k3 k8 p4 p5 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q3,y5,t0⟩
    ·exact FQ.g17 _k89 14 k4 k2 p4 p5 p2 u9 ut av hg ie la hw high.eq wax0 wax1 wax2 t0
   ·rcases fee73 with ⟨q3,y5⟩
    ·rcases step53 w (1126) with q0|q0
     ·exact FQ.g17 _k89 15 k4 k5 k0 k6 p3 p2 u9 h.pay.pole.1 un av hg ie high.eq wax0 wax1 y5 q0
     ·rcases h.uCases with q1|⟨q1,q4,y6,w1,w6⟩
      ·exact FQ.g17 _k90 0 k4 k5 k2 k8 p4 p5 p2 u9 h.pay.pole.1 ie high.eq y0 wax0 wax1 y5 q0 q1
      ·exact FQ.g17 _k90 1 k4 k5 k0 k6 p4 p5 p2 u9 um uv hg high.eq wax0 wax1 y5 q4 y6
   ·rcases fee73 with ⟨q3,y5,t0,t1⟩
    ·exact FQ.g17 _k90 2 k4 k0 k6 k2 p4 p5 p2 u9 ut av hg la high.eq wax0 wax1 wax3 t1
   ·rcases fee73 with ⟨q3,y5,t0⟩
    ·rcases splitGap53 h.q.hp (by decide) (358) with q0|q0
     ·rcases step53 r (716) with q1|q1
      ·exact False.elim (FQ.f8 _k78 5 k2 k3 k8 p4 p5 hg high.eq wax0 q1)
      ·exact FQ.g17 _k90 3 k4 k5 k2 k8 p4 p2 u9 ut av hg la high.eq wax0 wax2 t0 q0 q1
     ·exact FQ.g17 _k90 4 k4 k5 k0 k6 p4 p5 p2 u9 ut av ie high.eq y0 wax0 wax2 t0 q0
   ·rcases h.mains60 high with ⟨q3,y5⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1,w4⟩|⟨q3,y5,t0,t1,w4⟩
    ·rcases h.cash67 with q0|⟨q0,q8⟩
     ·exact False.elim (FQ.f1 _k71 0 q3 q0)
     ·rcases fee73 with ⟨q1,q4,y6,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (341) with q7|q7
       ·rcases splitGap53 h.modT (by decide) (343) with q5|q5
        ·rcases step53 r (682) with q6|q6
         ·exact False.elim (FQ.f6 _k76 3 k2 k3 k8 hg ie lm q6)
         ·rcases h.vCases with y4|⟨y4,m5,x1,x2,m4,x3⟩
          ·rcases h.uCases with y9|⟨y9,m9,m3,x0,m7⟩
           ·rcases splitGap53 h.modT (by decide) (342) with t3|t3
            ·rcases step53 p (1346) with t7|t7
             ·rcases step53 k (853) with t5|t5
              ·exact FQ.g17 _k90 5 k4 p3 p2 lm high.eq y0 wax0 wax1 wax2 q8 y6 q7 q6 y4 y9 t3 t5
              ·exact False.elim (FQ.f10 _k80 0 k1 k6 un high.eq y0 wax0 q8 q7 t3 t7 t5)
             ·rcases step53 k (853) with t5|t5
              ·exact FQ.g17 _k90 6 k4 p3 p2 lm high.eq y0 wax0 wax1 wax2 q8 y6 q7 q6 y4 y9 t7 t5
              ·exact FQ.g17 _k90 7 k4 k6 k8 p3 p2 y0 wax1 wax2 q8 q1 y6 q7 q6 y4 y9 t3 t5
            ·rcases step53 k (853) with t7|t7
             ·rcases step53 b (0) with t5|t5
              ·rcases step53 i (0) with w0|w0
               ·exact False.elim (FQ.f7 _k77 1 lm high.eq y0 wax0 q7 q6 t7 w0)
               ·exact FQ.g17 _k90 8 k4 p2 ie lm high.eq y0 wax0 wax1 wax2 q8 y6 q5 q6 y4 y9 t5 w0
              ·exact FQ.g17 _k90 9 k4 p3 p2 lm high.eq y0 wax0 wax1 wax2 q8 y6 q7 q5 q6 y4 y9 t5
             ·exact FQ.g17 _k90 10 k4 k6 k8 p3 p2 y0 wax1 wax2 q8 q1 y6 q7 q5 q6 y4 y9 t7
           ·exact False.elim (FQ.f6 _k76 4 k1 k2 k3 hg lm q7 m3)
          ·exact False.elim (FQ.f1 _k71 0 q3 m4)
        ·rcases step53 r (682) with q6|q6
         ·exact False.elim (FQ.f6 _k76 3 k2 k3 k8 hg ie lm q6)
         ·rcases h.vCases with y4|⟨y4,m5,x1,x2,m4,x3⟩
          ·rcases h.uCases with y9|⟨y9,m9,m3,x0,m7⟩
           ·rcases step53 p (1310) with t3|t3
            ·rcases step53 b (0) with t7|t7
             ·rcases step53 i (0) with t5|t5
              ·exact False.elim (FQ.f8 _k78 6 u8 high.eq high.w5 y0 wax0 q7 q6 t3 t5)
              ·rcases step53 T (1379) with w0|w0
               ·rcases step53 p (1295) with w7|w7
                ·exact False.elim (FQ.f11 _k81 0 k2 un ie lm high.eq y0 wax0 q8 q7 q6 w0 w7)
                ·rcases step53 k (852) with x5|x5
                 ·exact False.elim (FQ.f8 _k78 7 k2 k3 ie lm high.eq y0 wax0 x5)
                 ·exact False.elim (FQ.f10 _k80 1 k1 un high.eq y0 wax0 q8 q7 t3 t5 w0 x5)
               ·rcases step53 k (852) with w7|w7
                ·exact False.elim (FQ.f8 _k78 7 k2 k3 ie lm high.eq y0 wax0 w7)
                ·exact FQ.g17 _k90 11 k4 p2 u8 ie high.eq y0 wax0 wax1 wax2 q8 y6 q6 y4 y9 t7 t5 w7
             ·rcases step53 T (1379) with t5|t5
              ·rcases step53 p (1295) with w0|w0
               ·exact False.elim (FQ.f11 _k81 0 k2 un ie lm high.eq y0 wax0 q8 q7 q6 t5 w0)
               ·rcases step53 k (852) with w7|w7
                ·exact False.elim (FQ.f8 _k78 7 k2 k3 ie lm high.eq y0 wax0 w7)
                ·exact False.elim (FQ.f11 _k81 1 k1 p3 un high.eq y0 wax0 q8 q7 t3 t7 t5 w7)
              ·rcases step53 k (852) with w0|w0
               ·exact False.elim (FQ.f8 _k78 7 k2 k3 ie lm high.eq y0 wax0 w0)
               ·exact FQ.g17 _k90 12 k4 p3 p2 u8 high.eq y0 wax0 wax1 wax2 q8 y6 q7 q6 y4 y9 t7 w0
            ·rcases step53 b (0) with t7|t7
             ·rcases step53 i (0) with t5|t5
              ·rcases step53 k (853) with w0|w0
               ·exact False.elim (FQ.f7 _k77 2 lm high.eq y0 wax0 q7 q6 t5 w0)
               ·exact FQ.g17 _k90 13 k4 k6 k8 p2 u8 y0 wax1 wax2 q1 y6 q7 q5 q6 y4 y9 t7 w0
              ·exact FQ.g17 _k90 14 k4 p2 ie lm high.eq y0 wax0 wax1 wax2 y6 q5 q6 y4 y9 t3 t7 t5
             ·exact FQ.g17 _k90 15 k4 p3 p2 lm high.eq y0 wax0 wax1 wax2 y6 q7 q5 q6 y4 y9 t3 t7
           ·exact False.elim (FQ.f6 _k76 4 k1 k2 k3 hg lm q7 m3)
          ·exact False.elim (FQ.f2 _k72 4 un q5 m4)
       ·rcases h.vCases with q5|⟨q5,t4,m0,m1,w8,m6⟩
        ·rcases h.uCases with q6|⟨q6,t8,m2,x6,x7⟩
         ·rcases step53 p (1328) with y4|y4
          ·rcases step53 T (1364) with y9|y9
           ·rcases step53 k (853) with t3|t3
            ·exact False.elim (FQ.f11 _k81 2 k2 un ie lm high.eq high.w5 y0 wax0 q8 y4 y9 t3)
            ·linarith only[k4,p3,p2,u8,ie,high.eq,y0,wax0,wax1,wax2,q8,y6,q5,q6,y4,y9,t3]
           ·rcases step53 k (853) with t3|t3
            ·exact FQ.g17 _k91 0 k4 k2 p3 p2 u8 ie high.eq high.w5 y0 wax0 wax1 wax2 q8 y6 q7 q6 t3
            ·exact FQ.g17 _k91 1 k4 p3 p2 u8 ie high.eq y0 wax0 wax1 wax2 q8 y6 q7 q5 q6 y4 t3
          ·rcases step53 k (853) with y9|y9
           ·exact FQ.g17 _k91 2 k4 k2 p3 p2 ie high.eq high.w5 y0 wax0 wax1 wax2 q8 y6 q7 q6 y4 y9
           ·exact FQ.g17 _k91 3 k4 k0 k6 p3 p2 u8 high.eq y0 wax0 wax1 wax2 q8 y6 q7 q5 q6 y9
         ·rcases step53 k (853) with y4|y4
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with y9|y9
           ·exact False.elim (FQ.f9 _k79 2 k2 ay ie lm high.eq y0 wax0 q7 y4 y9)
           ·rcases step53 r (684) with t3|t3
            ·exact False.elim (FQ.f7 _k77 3 k2 ya hg ie lm q7 y9 t3)
            ·exact FQ.g17 _k91 4 k4 p3 p2 u8 um ie high.eq high.w5 y0 wax0 wax1 wax2 q8 y6 q5 y4 t3
          ·rcases step53 r (684) with y9|y9
           ·exact False.elim (FQ.f5 _k75 0 hg high.eq wax0 m2 y4 y9)
           ·exact FQ.g17 _k91 5 k4 k0 k6 p3 p2 u8 um high.eq y0 wax0 wax1 wax2 q8 y6 q5 y4 y9
        ·exact False.elim (FQ.f1 _k71 0 q3 w8)
    ·rcases fee73 with ⟨q0,q8,y8,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (341) with q1|q1
      ·rcases step53 r (682) with q7|q7
       ·exact False.elim (FQ.f7 _k77 4 k2 k3 k8 hg lm high.eq y5 q7)
       ·rcases h.vCases with q5|⟨q5,t4,m0,m1,w8,m6⟩
        ·rcases step53 p (3358) with q6|q6
         ·exact False.elim (FQ.f9 _k79 3 k1 k2 k3 high.eq y0 wax0 y5 t1 q1 q6)
         ·rcases step53 k (853) with y4|y4
          ·exact FQ.g17 _k91 6 k4 p3 p2 ut high.eq y0 wax0 wax1 wax2 q3 t0 y8 q1 q7 q5 q6 y4
          ·exact FQ.g17 _k91 7 k4 k6 k8 p3 p2 ut y0 wax1 wax2 q3 t1 q0 y8 q1 q7 q5 y4
        ·exact False.elim (FQ.f7 _k77 5 k1 k3 hg high.eq high.w2 q1 q5 t4)
      ·exact FQ.g17 _k91 8 k4 k6 p3 p2 ut ie high.eq y0 wax0 wax1 wax2 q3 y5 t0 t1 y8 q1
    ·rcases fee73 with ⟨q0,q8,y8,_⟩
     ·rcases h.vCases with q1|⟨q1,q4,y6,w1,w6,t6⟩
      ·rcases step53 b (0) with q7|q7
       ·rcases step53 k (853) with q5|q5
        ·exact False.elim (FQ.f8 _k78 8 k1 lm high.eq y0 wax0 y5 q1 q5)
        ·exact FQ.g17 _k91 9 k4 k1 k6 k8 p2 ut high.eq y0 wax0 wax1 wax2 q3 t1 y8 q1 q7 q5
       ·exact False.elim (FQ.f4 _k74 0 k1 p3 y5 q1 q7)
      ·exact False.elim (FQ.f6 _k76 5 k1 k6 high.w2 t0 q1 q4)
    ·rcases fee73 with ⟨q0,q8,y8,_⟩
     ·exact FQ.g17 _k91 10 k4 k0 k2 p3 p2 ut ie lm high.eq y0 wax0 wax1 wax2 q3 y5 t1 y8
    ·rcases fee73 with ⟨q0,q8,y8,_⟩
     ·exact FQ.g17 _k91 10 k4 k0 k2 p3 p2 ut ie lm high.eq y0 wax0 wax1 wax2 q3 y5 t1 y8
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,y5⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1,w4⟩|⟨q3,y5,t0,t1,w4⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k71 0 q3 q0)
      ·rcases fee73 with ⟨q1,q4⟩
       ·rcases splitGap53 h.q.hp (by decide) (341) with q7|q7
        ·rcases splitGap53 h.modT (by decide) (855) with q5|q5
         ·rcases step53 r (682) with q6|q6
          ·exact False.elim (FQ.f6 _k76 3 k2 k3 k8 hg ie lm q6)
          ·linarith only[k4,k5,p3,p2,u8,av,lm,high.eq,high.w2,y0,wax0,y7,q8,q4,q7,q5,q6]
         ·rcases step53 r (682) with q6|q6
          ·exact False.elim (FQ.f6 _k76 3 k2 k3 k8 hg ie lm q6)
          ·rcases h.vCases with y4|⟨y4,m5,x1,x2,m4,x3⟩
           ·exact FQ.g17 _k91 11 k4 k5 k3 p3 p2 u8 av lm high.eq y0 wax0 y7 q8 q4 q7 q6 y4
           ·exact False.elim (FQ.f2 _k72 5 un q5 m4)
        ·rcases h.vCases with q5|⟨q5,t4,m0,m1,w8,m6⟩
         ·rcases h.uCases with q6|⟨q6,t8,m2,x6,x7⟩
          ·exact FQ.g17 _k91 12 k4 k5 k0 k6 p3 p2 u8 lm high.eq y0 wax0 y7 q8 q4 q7 q5 q6
          ·rcases step53 k (1109) with y4|y4
           ·exact FQ.g17 _k91 13 k4 k5 k2 p3 p2 u8 um ie high.eq high.w5 y0 wax0 y7 q8 q4 q7 y4
           ·exact FQ.g17 _k91 14 k4 k5 k0 k6 p3 p2 u8 um high.eq y0 eq7 y7 q8 q4 q5 m2 y4
         ·exact False.elim (FQ.f1 _k71 0 q3 w8)
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k91 15 k4 k5 k0 k6 k2 p3 p2 ut high.eq high.w2 y0 wax0 y7 q3 y5 t1 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k92 0 k4 k5 k6 p3 p2 ut ie lm high.eq high.w2 high.w5 y0 wax0 y7 q3 t1 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k92 1 k4 k5 k0 k2 p3 p2 ut ie lm high.eq y0 wax0 y7 q3 y5 t1 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k92 1 k4 k5 k0 k2 p3 p2 ut ie lm high.eq y0 wax0 y7 q3 y5 t1 q8
    ·rcases h.mains60 high with ⟨q3,y5⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1⟩|⟨q3,y5,t0,t1,w4⟩|⟨q3,y5,t0,t1,w4⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k71 0 q3 q0)
      ·rcases fee73 with ⟨q1,q4⟩
       ·exact FQ.g17 _k92 2 k4 k5 k0 k6 p3 p2 u8 av ie lm high.eq high.w2 y0 wax1 ge8 q8 q4
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k92 3 k4 k5 k0 k6 k2 p3 p2 ut high.eq high.w2 y0 wax1 ge8 q3 y5 t1 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k92 4 k4 k5 k6 p3 p2 ut ie lm high.eq high.w2 high.w5 y0 wax1 ge8 q3 t1 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k92 5 k4 k5 k0 k2 p3 p2 ut ie lm high.eq y0 wax1 ge8 q3 y5 t1 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k92 5 k4 k5 k0 k2 p3 p2 ut ie lm high.eq y0 wax1 ge8 q3 y5 t1 q8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k92 6 k5 k0 k6 k2 p4 p5 p2 u9 ut av la high.eq high.w2 y0 t9 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k92 7 k5 k0 k6 k2 p4 p5 p2 u9 ut av la high.eq high.w2 y0 t9 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k92 8 k5 k0 k6 k2 p4 p5 p2 u9 ut av la high.eq high.w2 y0 t9 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x162

import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F551_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def lL:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def lM:=m 4 (a (s v3 v4) v7)
def lN:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def lO:=s (m 8 v3) (m 4 v7)
def lP:=a (a (a (a (a (a (a (m 30000003000 (s v0 v1)) (m 17654439558 v1)) (m (-27686573758) v2)) (m 6678901266 v3)) (m 15995940347 (s v4 v5))) (m (-22674825613) v6)) (m (-5658032266) (s v7 v5))) (m 1346192221 v8)
def lQ:=a (a (a (a (a (a (a (m 802483345 (s v0 v1)) (m 455048475 v1)) (m (-115135576) v2)) (m 119442856 v3)) (m 427444500 (s v4 v5))) (m (-546871355) v6)) (m (-119851577) (s v7 v5))) (m 30497403 v8)
def lR:=m 2 (k 128)
def lS:=m 4 (a (s v4 v7) v5)
def lT:=a (a lL (k 21)) (m 15 v15)
def lU:=a (a lL (k 31)) (m 15 v15)
def lV:=m 2 (k 64)
def lW:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def lX:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def lY:=m 5 (a (a lO v16) v6)
def lZ:=m (-2) (k 64)
def o0:=m 3 (k 128)
def o1:=m (-2) (k 128)
def o2:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def o3:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def o4:=s v4 v6
def o5:=m 4 (k 128)
def o6:=s (s (s (a lY (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def o7:=s (a (m 3 v6) v2) (m 2 v0)
def o8:=s (s lO (k 34)) (m 31 v0)
def o9:=m 3 (k 64)
def oa:=a z0 z1
def ob:=m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))
def oc:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def od:=a (a lO v15) v6
def oe:=m (-6) (k 128)
def og:=s v10 (m 2 v5)
def oh:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def oi:=m (-6) (k 64)
def oj:=m 2 v11
def fq:=L v0 z0
def fr:=L (k 2) v0
def cA:=L v0 z1
def jh:=L (a (k 129) z1) v1
def l7:=L (s v1 v0) lV
def i4:=L (k 2) v1
def lk:=L (s v1 v0) (m 2 z0)
def lu:=L (a (k 127) z1) v1
def ly:=L (s v1 v0) (m 2 (k 63))
def lG:=L (s v1 (m 2 v0)) (m 4 z0)
def ic:=L v0 (a z1 (s v0 v1))
def iq:=L (s v0 v1) (m 2 z0)
def iv:=L (s v0 v1) v0
def iw:=L (m 2 oa) (s v0 v1)
def ix:=E v0 z1
def dY:=L v1 z0
def iA:=L (s v0 (m 2 v1)) (m 4 z0)
def iD:=L (a (k 10) z1) v1
def iE:=L (s v1 (m 2 v0)) (m 4 (k 2))
def iG:=L (a (s v0 (m 2 v1)) z1) v2
def iJ:=L v2 (s v0 (m 2 v1))
def iL:=L (k 128) v1
def iO:=L v2 v3
def iS:=L (a (m 2 v1) v4) (a v2 v3)
def iU:=L (k 3) v4
def iW:=L (s v3 v0) lV
def j0:=L (k 128) v0
def j3:=E (m 4 (a (s v1 v2) v3)) lR
def j6:=L (a (m 2 v0) v4) (a v3 v2)
def hO:=E v4 z1
def ji:=L (k 4) (s (m 2 v1) v3)
def jo:=L v2 (k 129)
def j:=L z0 v0
def hS:=L (a (a v1 v2) v0) z1
def hX:=L z0 (a (a v3 v4) v2)
def jK:=L (m 4 (a (s v3 v5) v4)) o1
def jQ:=L (s v5 v1) (m 2 (k 31))
def bP:=L z0 v1
def l5:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def l6:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def i2:=E v5 z1
def dG:=L (a v2 v1) z1
def cD:=L z0 v3
def l8:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def gV:=E v5 o0
def l9:=L (s v4 v0) (m 2 (k 127))
def la:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v2)) v0)
def i3:=E v4 o0
def lb:=L (k 3) v5
def lc:=L (s v3 v0) lR
def ld:=L (m 4 (a (s v3 v5) v4)) lZ
def lf:=L (s v5 v1) (m 2 (k 15))
def lg:=L (k 64) v4
def lh:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def li:=L (s v5 v0) (m 2 (k 20))
def dH:=L (a v1 v0) z1
def d:=L z0 v2
def i5:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def lj:=L (a v1 v0) v5
def i6:=L (a v6 z1) v4
def i7:=E (m 4 (a (s v3 v6) v4)) lR
def ll:=L (m 2 (a (k 63) z1)) (s v6 v5)
def lm:=L (a v1 v0) v2
def ln:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def lo:=E v6 (s (a (m 2 v4) v5) v3)
def bG:=L v5 z1
def lp:=L (s (a (a (s (m 2 v3) v6) z1) v2) v5) z0
def lq:=L (a v1 v2) z1
def lr:=E v3 (s (a (m 2 v4) v5) v6)
def ls:=L v3 (s (a (m 2 v6) v1) (m 4 v2))
def cS:=E v2 z1
def lv:=L (s v6 v0) lR
def gW:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def gX:=L (s (m 2 v5) (m 2 v2)) v6
def gY:=L v5 (a v7 v2)
def lw:=E lS (k 128)
def gZ:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def lx:=L lR lS
def eO:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def fP:=L (k 128) v6
def fQ:=L (a v7 z1) v5
def eP:=E v5 (s (a (m 2 v6) v2) v7)
def lz:=E lS (m 0 (k 128))
def lA:=E lS (m 1 (k 128))
def lB:=E lS lR
def lC:=L v7 (k 127)
def lD:=L (k 128) v5
def lE:=E v4 (s (a (m 2 v5) v7) v6)
def lF:=L (k 3) v7
def i8:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def i9:=E v4 (s (a (m 2 v5) v6) v7)
def ia:=E (m 4 (a (s v3 v7) v4)) (m 16 (k 128))
def lH:=L (k 2) v6
def h0:=L v3 (k 256)
def b1:=L v2 z0
def lI:=L lV lS
def ib:=L (k 64) v6
def lJ:=E lS (m 0 (k 64))
def lK:=E lS (m 1 (k 64))
def w:=L z0 v4
def ie:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def ig:=L (k 128) v7
def ih:=E v6 (s (a (m 2 v7) v3) v8)
def ii:=E (m 4 (a (s v5 v8) v6)) o5
def ij:=L (s v8 v0) (m 2 (k 50))
def ik:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def il:=L (a v3 v0) v7
def im:=E v5 (s (a (m 2 v6) v1) v8)
def io:=E (m 4 (a (s v4 v8) v5)) o5
def ip:=L v8 (k 102)
def ir:=L (m 2 (a (k 50) z1)) (s v8 v7)
def it:=L (m 2 (a (k 127) z1)) (s v7 v8)
def g:=L v6 z1
def iu:=L (k 2) (s (a (m 3 v8) v0) (m 2 v2))
def J:=T (a (a (a (a (a (a lP (m 476659045 v9)) (m 706405376 v10)) (m 100 v11)) (m 323664057 v12)) (m 532872265 v13)) (m 809860763 v14)) z0
def c:=L z0 v8
def hp:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def b:=L v1 v0
def i:=L z0 v11
def h:=L z0 v9
def r:=L z0 v10
def bf:=L v6 v4
def bU:=L (a v6 v5) (a v4 v0)
def b7:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def q:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def fs:=E (a (s v3 v4) v7) z0
def f:=L z0 v12
def I:=L z0 v13
def cy:=L z0 v14
def bH:=L (k 128) v11
def gI:=L (m 0 (k 128)) v14
def M:=L (n (k 128)) v12
def e:=L (m 2 v5) v10
def cR:=L v5 (a v3 v0)
def D:=L (a (a v6 v0) v2) z1
def ft:=L (m 2 v2) (a v3 v0)
def di:=L z0 (a (a v3 v7) v0)
def hq:=E lM (n (k 128))
def bj:=L (n (k 128)) v13
def b0:=L o1 v14
def N:=L o1 v13
def t:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def ck:=L (a v2 v5) z1
def iy:=L (a oe (m 1 lM)) v14
def iz:=L (m 2 (a (k 31) z1)) o4
def x:=T (a (a (a (a (a (a lQ (m 15379746 v9)) (m 27688643 v10)) (m 470732 v11)) (m 13176759 v12)) (m 3171287 v13)) (m 24274865 v14)) z0
def bM:=L (k 64) v11
def gJ:=L (m 0 (k 64)) v14
def y:=L (n (k 64)) v12
def hr:=E lM (n (k 64))
def br:=L (n (k 64)) v13
def bh:=L lZ v14
def z:=L lZ v13
def ca:=L (a oi (m 1 lM)) v14
def l:=L v10 z0
def hs:=L lM (m 64 (n (k 3)))
def ev:=L (m 2 (a (k 15) z1)) o4
def ht:=L (m 64 (a (n (k 3)) z1)) lM
def hu:=L v7 z0
def d3:=L lM lZ
def b4:=L v5 z0
def hv:=E v6 z0
def gK:=L oa v7
def iB:=L (n v0) v3
def d4:=L (m 4 oa) og
def iC:=L (m 4 (a (k 2) z1)) og
def B:=L (a v0 v2) z1
def V:=L v15 (a (a (m 2 v4) v0) z1)
def fu:=L (s (m 5 o8) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def b8:=E lM (k 128)
def ba:=L (m (-3) (k 128)) v14
def ew:=L v3 (s v15 (m 2 v7))
def cz:=L (a v4 (m 2 v7)) (m 2 v15)
def fv:=L (s lN (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bI:=L v15 z1
def b2:=L z0 v6
def dZ:=L z0 (a lT oh)
def ey:=L z0 (a lT oc)
def fw:=L z0 (a lT o3)
def e0:=L z0 (a (m 6 lT) lW)
def fx:=L z0 (a (m 12 lT) lX)
def bQ:=L z0 v5
def dj:=L (s lN (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def ez:=L z0 (a lT ob)
def fy:=L (s lN (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def cb:=L (s lN (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def eA:=L z0 (a lU oh)
def iF:=L z0 (a lU ob)
def eB:=L z0 (a lU oc)
def dk:=L v7 (a v4 v0)
def eC:=L z0 (a lU o3)
def eD:=L z0 (a (m 6 lU) lW)
def eE:=L z0 (a (m 12 lU) lX)
def iH:=E v15 z1
def iI:=L (k 2) v4
def cc:=L (s lN (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def dl:=L (a (a o8 v15) v6) v9
def e1:=L (a v2 (m 3 v5)) v15
def eF:=L (s (a (a (s (m 5 od) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def hw:=L z0 v15
def dm:=L lR lM
def dn:=L oe v14
def hx:=L (s (m 2 v7) (m 2 v0)) v15
def dp:=L (s (a (s (m 5 od) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def iK:=L (a (s (m 5 od) (m 18 v10)) (m 10 v5)) v9
def o:=T (a (a (a (a (a (a (a (a lP (m 5000 v6)) (m 476659045 v9)) (m 706405376 v10)) (m (-7752431604) v11)) (m 100 v12)) (m 323664057 v13)) (m 532872265 v14)) (m 809860763 v15)) z0
def d5:=L (s v11 (k 128)) v8
def hy:=L (a oe (m 1 lM)) v15
def fz:=L (s oj v0) v4
def hz:=L lM (k 128)
def bu:=L oe v15
def cr:=E lM lR
def hA:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def fA:=L (a (k 128) v6) v4
def bE:=E v11 (k 128)
def iM:=L v3 (k 64)
def gL:=L v7 v4
def fB:=L oa v1
def iN:=L (a (k 64) z1) v3
def eG:=L (k 2) v10
def hB:=L (m 2 (a (k 64) z1)) o4
def bR:=E v3 (s v4 v7)
def e2:=L o5 v13
def e3:=L o0 v14
def dq:=L (m 6 (k 128)) v15
def iP:=L v3 z0
def cs:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def hC:=L oa v0
def iQ:=L oa v3
def iR:=L (m 2 oa) o4
def gM:=E lM o5
def bF:=L (n (k 128)) v14
def bi:=L o1 v15
def iT:=L (a (k 102) z1) v4
def bJ:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bL:=E v11 o0
def bw:=L oj (m 3 v8)
def bV:=E lM (m 16 (k 128))
def e4:=L (m 2 (a (k 127) z1)) o4
def hD:=L v4 (k 256)
def gN:=L (a (k 256) z1) v3
def hE:=L (m 2 (a (k 128) z1)) o4
def b3:=E lM (k 64)
def b5:=L (m (-3) (k 64)) v14
def iV:=L od (s (a (k 34) (m 31 v0)) z1)
def eH:=L v7 (n z1)
def dB:=L lV lM
def dC:=L oi v14
def fC:=L (a (s v15 (m 2 v7)) z1) v3
def hF:=L z1 v5
def iX:=L (k 3) v15
def iY:=L v10 (k 10)
def W:=T (a (a (a (a (a (a (a (a lQ (m 390648797 v6)) (m 15379746 v9)) (m 27688643 v10)) (m (-207864084) v11)) (m 470732 v12)) (m 13176759 v13)) (m 3171287 v14)) (m 24274865 v15)) z0
def dr:=L (s v11 (k 64)) v8
def hG:=L (a oi (m 1 lM)) v15
def fD:=L v11 v4
def gO:=L (a (k 64) v6) v4
def iZ:=L lM (k 64)
def cl:=L oi v15
def hH:=E lM lV
def hI:=L (m 2 v5) (a v4 v0)
def cB:=E v11 (k 64)
def j1:=L (m 4 (k 64)) v13
def j2:=L o9 v14
def gP:=L (m 6 (k 64)) v15
def bt:=L z0 v16
def U:=L (a v2 (m 3 v5)) v16
def hJ:=L lM z0
def d6:=L (a oj v16) (a v7 v4)
def ds:=E v11 lR
def cd:=E v8 v11
def hK:=L o5 v11
def gQ:=L o5 v8
def eI:=E v16 z1
def ct:=L (a (a o8 v16) v6) v9
def bx:=L (a v0 v2) v6
def j4:=L o0 lM
def j5:=L v16 (k 128)
def hL:=L (m (-4) (k 128)) v15
def dt:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def j7:=L v16 lR
def fE:=L lR v13
def hM:=L (m 1 (k 128)) v15
def j8:=L v16 o0
def hN:=L (k 128) v14
def fF:=L (k 3) v16
def j9:=L (k 2) (a v4 v0)
def fG:=L (s (a (a (s lY (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def ja:=L (m 2 v2) v4
def jb:=L (s v16 (k 128)) v13
def jc:=L (s v16 lR) v14
def hP:=L lR v11
def jd:=L (a o1 (m 2 v16)) v15
def bS:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def A:=E v7 (s (a oj v16) v4)
def je:=E lM o0
def jf:=L (m (-3) (k 128)) v15
def gR:=E lM (m 5 (k 128))
def fH:=L (m 0 (k 128)) v15
def jg:=L o4 (m 2 (k 44))
def jj:=L (m 2 (a (k 44) z1)) o4
def bg:=G (m 2 (s (m 3 v4) oj)) (a (m 3 (s v16 v0)) v6)
def jk:=E lM (m 6 (k 128))
def dD:=L (m 7 (k 128)) lM
def jl:=L og (m 4 (k 110))
def jm:=L (m 4 (a (k 110) z1)) og
def fI:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def eJ:=L (s o6 (m 20 o2)) (m 2 v9)
def jn:=L v9 (k 1013)
def eK:=L o7 o2
def jp:=L (a (k 1013) z1) v9
def fJ:=L (k 2) o7
def eL:=L (s o6 (m 20 o7)) (m 2 v9)
def dE:=L o2 z0
def dF:=L (s (s (a lY (m 35 v6)) (k 25)) (m 21 v0)) v9
def jq:=L (m 8 (k 128)) lM
def jr:=L lM (m 9 (k 128))
def js:=E lM (m 10 (k 128))
def fK:=L (m 11 (k 128)) lM
def fL:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def jt:=L lM (m 15 (k 128))
def hQ:=L v16 z1
def gS:=L (a (k 256) z1) v4
def hR:=L (k 2) v16
def ju:=L (m 17 (k 128)) lM
def jv:=L v15 (a z1 (s v15 v16))
def jw:=L (s v15 v16) (m 2 z0)
def jx:=L o9 lM
def eM:=L (n (k 64)) v14
def jy:=L v16 (k 64)
def hT:=L (m (-4) (k 64)) v15
def jz:=L v16 lV
def fM:=L lV v13
def hU:=L (m 1 (k 64)) v15
def jA:=L v16 o9
def hV:=L (k 64) v14
def jB:=L (s v16 (k 64)) v13
def jC:=L (s v16 lV) v14
def hW:=L lV v11
def jD:=L (a lZ (m 2 v16)) v15
def jE:=L (a v4 z1) v7
def jF:=E lM o9
def jG:=L (m (-3) (k 64)) v15
def jH:=E lM (m 4 (k 64))
def cC:=L lZ v15
def hY:=E lM (m 5 (k 64))
def gT:=L (m 0 (k 64)) v15
def jI:=E lM (m 6 (k 64))
def eN:=L (m 7 (k 64)) lM
def jJ:=L (m 2 (a (k 20) z1)) o4
def fN:=L (m 8 (k 64)) lM
def hZ:=L (a (s lY (m 18 v10)) (m 10 v5)) v9
def e5:=E v11 lV
def jL:=L lM (m 9 (k 64))
def jM:=E lM (m 10 (k 64))
def fO:=L (m 11 (k 64)) lM
def gU:=E v11 o9
def jN:=L lM (m 15 (k 64))
def jO:=E lM (m 16 (k 64))
def jP:=L (m 17 (k 64)) lM
def jR:=L (m 4 (k 64)) v8
def jS:=L v17 (k 128)
def du:=L (m 4 (s (s (a v16 oj) v7) v4)) v17
def jT:=L v17 lR
def jU:=L v17 o0
def jV:=L (s v17 (k 128)) v13
def jW:=L (s v17 lR) v14
def jX:=L (a o1 (m 2 v17)) v15
def jY:=L v16 (a z1 (s v16 v17))
def jZ:=L (s v16 v17) (m 2 z0)
def i0:=L (s v16 v17) v16
def i1:=L (m 2 oa) (s v16 v17)
def l0:=L v17 (k 64)
def l1:=L v17 lV
def l2:=L v17 o9
def l3:=L (s v17 (k 64)) v13
def l4:=L (a lZ (m 2 v17)) v15
def b6:Int:=2692384442
def b9:Int:=476659045
def bb:Int:=1941984342
def bc:Int:=3197233590
def bd:Int:=4859164578
def be:Int:=600
def bk:Int:=26353518
def bl:Int:=2859954270
def bm:Int:=307592923
def bn:Int:=48549730
def bo:Int:=60994806
def bp:Int:=6342574
def bq:Int:=941464
def bs:Int:=252215637
def bv:Int:=200
def bz:Int:=1065744530
def bA:Int:=15379746
def bB:Int:=1619721526
def bC:Int:=4238432256
def bD:Int:=647328114
def bK:Int:=10337908081
def bN:Int:=24691126884
def bO:Int:=74073380652
def bT:Int:=694869740
def bW:Int:=27688643
def bX:Int:=30497403
def bY:Int:=62027448486
def bZ:Int:=8077153326
def ce:Int:=13176759
def cf:Int:=1429977135
def cg:Int:=24274865
def ch:Int:=24673867064
def ci:Int:=3171287
def cj:Int:=470732
def cm:Int:=1346192221
def cn:Int:=26010394665
def co:Int:=323664057
def cp:Int:=532872265
def cq:Int:=809860763
def cu:Int:=1412810752
def cv:Int:=2119216128
def cw:Int:=706405376
def cx:Int:=953318090
def cE:Int:=121989612
def cF:Int:=12685148
def cG:Int:=136048923678
def cH:Int:=1389739480
def cI:Int:=1598616795
def cJ:Int:=1882928
def cK:Int:=20675816162
def cL:Int:=2429582289
def cM:Int:=3075929230
def cN:Int:=30759492
def cO:Int:=52707036
def cP:Int:=970992171
def cQ:Int:=97099460
def cT:=-213518888
def cU:Int:=131767590
def cV:Int:=2318581633
def cW:Int:=242748650
def cX:Int:=31712870
def cY:Int:=3883968684
def cZ:Int:=4707320
def d0:Int:=49399513588
def d1:Int:=74021601192
def d2:Int:=9718329156
def d7:=-8670131555
def d8:Int:=145649190
def d9:Int:=153797460
def da:Int:=16154306652
def db:Int:=19027722
def dc:Int:=2824392
def dd:Int:=31013724243
def de:Int:=43350657775
def df:Int:=6394467180
def dg:Int:=79060554
def dh:Int:=8925097329
def dv:Int:=1831452198
def dw:Int:=347434870
def dx:Int:=504431274
def dy:Int:=53550583974
def dz:Int:=86701315550
def dA:Int:=91838881
def dI:=-2324146404
def dJ:=-8106041083
def dK:Int:=1405757594
def dL:Int:=1743109803
def dM:Int:=2084609220
def dN:Int:=22674820613
def dO:Int:=276886430
def dP:Int:=304974030
def dQ:Int:=4038576663
def dR:Int:=41129820740
def dS:Int:=41351632324
def dT:Int:=461392380
def dU:Int:=487574649
def dV:Int:=55377286
def dW:Int:=756646911
def dX:Int:=922778769
def e6:=-10018351899
def e7:Int:=102531640
def e8:Int:=10949188500
def e9:Int:=14121960
def ea:Int:=16029625239
def eb:Int:=182984418
def ec:Int:=19066361800
def ed:Int:=193678867
def ee:Int:=21007065087
def ef:Int:=23684439188
def eg:Int:=2563291
def eh:Int:=46139238
def ei:Int:=5494356594
def ej:Int:=615185846
def ek:Int:=67423974292
def el:Int:=675833628
def em:Int:=68024461839
def en:Int:=728245950
def eo:Int:=7689873
def ep:Int:=8476864512
def er:Int:=88935964
def es:Int:=914922090
def et:Int:=92278476
def eu:Int:=95138610
def eQ:Int:=11306447155
def eR:Int:=124054896972
def eS:Int:=148146761304
def eT:Int:=1483427614
def eU:Int:=15672486584
def eV:Int:=16249022012
def eW:Int:=18490224886
def eX:Int:=230696190
def eY:Int:=263535180
def eZ:Int:=26775291987
def f0:Int:=30122412330
def f1:Int:=3649729500
def f2:Int:=37301561962
def f3:Int:=3896509982
def f4:Int:=395302770
def f5:Int:=418557508
def f6:Int:=4686676740
def f7:Int:=485497300
def f8:Int:=49347608128
def f9:Int:=5343208413
def fa:Int:=5384768884
def fb:Int:=56578903220
def fc:Int:=5719908540
def fd:Int:=5978817342
def fe:Int:=609948060
def ff:Int:=63425740
def fg:Int:=6948697400
def fh:Int:=7002355029
def fi:Int:=786183786
def fj:Int:=78797966
def fk:Int:=83065929
def fl:Int:=830659290
def fm:Int:=840718790
def fo:Int:=9414640
def fp:Int:=9587831506
def fR:=-2135188880
def fS:=-48636246498
def fT:Int:=105926637348
def fU:Int:=10635012052
def fV:Int:=107915254956
def fW:Int:=1101949044
def fX:Int:=1102066232
def fY:Int:=110754572
def fZ:Int:=12336912532
def g0:Int:=12788934360
def g1:Int:=1291824888
def g2:Int:=1294656228
def g3:Int:=142106635128
def g4:Int:=1537964615
def g5:Int:=156222558
def g6:Int:=1609454362
def g7:Int:=166119442548
def g8:Int:=1791642840
def g9:Int:=19436658312
def ga:Int:=2131489060
def gb:Int:=24673804064
def gc:Int:=2522156370
def gd:Int:=2569651968
def gf:Int:=272097847356
def gg:Int:=2785542778
def gh:Int:=2925447894
def gi:Int:=296293522608
def gj:Int:=307590926
def gk:Int:=316197504
def gl:Int:=3239443052
def gm:Int:=33427905786
def gn:Int:=38617894599
def go:Int:=40231506348
def gp:Int:=43796754000
def gq:Int:=45225788620
def gr:Int:=4766590450
def gs:Int:=4840846981
def gu:Int:=49382253768
def gv:Int:=62689946336
def gw:Int:=66855811572
def gx:Int:=6873372024
def gy:Int:=7752431604
def gz:Int:=7767937368
def gA:Int:=7895247936
def gB:Int:=8106041083
def gC:Int:=8631403260
def gD:Int:=8670131555
def gE:Int:=922772778
def gF:Int:=9274326532
def gG:Int:=9458924369
def gH:Int:=957177732
def h1:=-106759444
def h2:=-1067594440
def h3:=-10934023727
def h4:=-1346192221
def h5:=-31455878960
def h6:=-322846358
def h7:=-427037776
def h8:=-8077153326
def h9:Int:=105978416808
def ha:Int:=107101167948
def hb:Int:=115053978072
def hc:Int:=126888041476
def hd:Int:=131220686592
def he:Int:=141138514490
def hf:Int:=1435075785640
def hg:Int:=144730713134
def hh:Int:=189173023124
def hi:Int:=207041585828
def hj:Int:=210070650870
def hk:Int:=279046763178
def hl:Int:=282737879086
def hm:Int:=518513664564
def hn:Int:=700233740566
def ho:Int:=785490878870
@[reducible] def c0:List FQ.C:=[p [fq,fr] [1,1],p [fr,fq] [1,1]]
@[reducible] def c1:List FQ.C:=[p [cA,jh,l7] [1,1,1],p [cA,i4,lk] [1,1,1],p [cA,lu,ly] [1,1,1],p [fq,i4,lG] [2,1,1],p [ic,fr,iq] [1,1,1],p [iv,iw,ix] [1,1,1],p [fr,dY,iA] [1,2,1],p [cA,iD,iE] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [iG,iJ] [1,1]]
@[reducible] def c3:List FQ.C:=[p [cA,iL,iO,iS,iU,iW] [2,2,1,1,1,2],p [j0,j3,j6,hO,ji,jo] [12,1,6,-6,2,10]]
@[reducible] def c4:List FQ.C:=[p [j,hS,hX,jK,jQ] [4,4,4,1,4],p [cA,bP,l5,l6,hO,i2] [2,1,1,1,-3,1],p [cA,bP,dG,cD,l8,gV,l9] [5,3,3,3,1,-4,6],p [cA,bP,dG,la,i3,lb,lc] [5,3,3,1,-4,3,6],p [j,hS,hX,ld,lf] [4,4,4,1,4],p [cA,bP,dG,cD,lg,lh,li] [5,3,3,3,4,1,6]]
@[reducible] def c5:List FQ.C:=[p [j,dH,d,i5,lj,i6,i7,ll] [14,4,2,2,2,6,1,2],p [j,lm,ln,lo,bG,lp] [3,3,1,2,1,2],p [cA,lq,lr,ls,i3,cS,i2,lv] [3,1,-1,1,-2,-5,-1,3]]
@[reducible] def c6:List FQ.C:=[p [j,bP,dG,cD,gW,gX,gY,lw,gZ] [1,51,43,2,2,1,4,-1,1],p [j,bP,dG,cD,gW,gX,gY,lx,gZ] [1,51,43,2,2,1,4,1,1],p [j,dH,d,cD,eO,fP,fQ,eP,lz] [14,6,1,2,2,2,5,-1,1],p [j,dH,d,cD,eO,fP,fQ,eP,lA] [14,6,1,2,2,2,5,-1,1],p [j,dH,d,cD,eO,fP,eP,lB,lC] [14,6,6,2,2,12,-6,1,10],p [j,dH,d,i5,lD,i6,lE,i7,lF] [14,6,2,2,2,5,-1,1,1],p [j,bP,i8,i9,gV,ia,lH,h0,b1] [32,8,8,-4,-8,-1,4,20,24],p [j,bP,dG,cD,gW,gX,gY,lI,gZ] [1,51,43,2,2,1,4,1,1],p [j,dH,d,cD,eO,ib,fQ,eP,lJ] [14,6,1,2,2,2,5,-1,1],p [j,dH,d,cD,eO,ib,fQ,eP,lK] [14,6,1,2,2,2,5,-1,1]]
@[reducible] def c7:List FQ.C:=[p [cA,bP,dG,cD,w,ie,ig,ih,ii,ij] [10,14,6,6,2,2,12,-6,1,10],p [j,bP,d,ik,fP,il,im,io,ip,ir] [14,6,2,2,12,6,-6,1,16,6],p [j,bP,i8,i9,gV,ia,it,g,iu,h0] [40,16,16,28,56,-11,72,28,24,76]]
@[reducible] def c8:List FQ.C:=[p [J,c,d,hp,b,i,h,r,bf,bU,b7,q,fs,f,I,cy] [2,b6,4015313922,6400,bN,bv,cx,cu,5020408455,fU,5020402055,24673828664,-13357776932,bD,bz,bB],p [J,c,d,hp,b,h,r,bf,bU,b7,q,fs,f,I,bH,gI] [2,b6,4015313922,6400,bN,cx,cu,5020408455,fU,5020402055,24673828664,-13357776932,bD,bz,bv,bB],p [J,c,M,g,j,b,i,h,e,cR,D,ft,di,hq,bj,b0] [4,fa,g2,7247697044,63369997188,gu,400,1906636180,2825621504,35700389316,83451605408,13647344812,dS,15995940347,ga,gl],p [J,c,M,N,g,j,b,h,e,cR,D,ft,di,hq,bH,gI] [4,fa,g2,ga,7247697044,63369997188,gu,1906636180,2825621504,35700389316,83451605408,13647344812,dS,15995940347,400,gl],p [J,c,M,N,j,b,t,i,h,e,ck,cR,D,ft,iy,iz] [3,dQ,cP,cI,52963270674,29780922684,7255767642,300,cf,cv,15781751462,10993540525,29754984954,4249957145,cL,38269491885],p [x,c,d,w,b,i,h,r,bf,bU,b7,q,fs,f,I,cy] [2,bo,910584342,32002,bT,bq,cN,dV,91806879,431508084,dA,478588866,-238885712,bk,bp,bn],p [x,c,d,w,b,h,r,bf,bU,b7,q,fs,f,I,bM,gJ] [2,bo,910584342,32002,bT,cN,dV,91806879,431508084,dA,478588866,-238885712,bk,bp,bq,bn],p [x,c,y,g,j,b,i,h,bG,e,cR,D,di,hr,br,bh] [1,bX,ce,431735779,23296695,dw,cj,bA,12921204,bW,239294433,115135576,bm,106861125,ci,cg],p [x,c,y,z,g,j,b,h,bG,e,cR,D,di,hr,bM,gJ] [1,bX,ce,ci,431735779,23296695,dw,bA,12921204,bW,239294433,115135576,bm,106861125,cj,cg],p [x,c,y,z,g,d,b,t,i,h,e,D,di,ca,l,hs] [2,bo,bk,bp,910064948,591525098,535340118,159529622,bq,cN,bm,183677762,774715468,bn,bs,165172520],p [x,c,y,z,j,b,i,h,e,di,ca,l,ev,ht,hu,b1] [4,cE,cO,cF,1820129896,cH,cJ,61518984,ej,64004,cQ,dx,2187485420,216526315,gH,460542304],p [x,c,y,z,j,b,i,h,r,ft,d3,ca,ev,cS,b4,hv] [4,cE,cO,cF,863016168,cH,cJ,61518984,fY,gH,22752117,cQ,1230371692,-1453813160,1230371692,957113728],p [x,c,y,z,g,d,b,t,i,h,e,D,d3,ca,l,gK] [2,bo,bk,bp,910064948,2140956034,147982384,546887356,bq,cN,bm,183677762,165172520,bn,bs,1162073202],p [x,c,y,z,g,iB,b,i,h,D,di,ca,b1,b4,d4,hs] [1,bX,ce,ci,455032474,239294433,dw,cj,bA,dA,bm,cg,23296695,bs,bW,82586260],p [x,c,y,z,j,b,i,h,di,ca,b1,b4,ev,d4,ht,hu] [4,cE,cO,cF,1820129896,cH,cJ,61518984,64004,cQ,460542304,1008862548,2187485420,fY,216526315,gH],p [x,c,y,z,g,d,b,t,i,h,D,d3,ca,b4,d4,gK] [1,bX,ce,ci,455032474,1070478017,73991192,273443678,cj,bA,dA,82586260,cg,bs,bW,581036601],p [x,c,y,z,g,j,b,i,h,bG,cR,d3,ca,b1,ev,iC] [4,cE,cO,cF,957113728,863016168,cH,cJ,61518984,51684816,gH,22752117,cQ,460542304,1230371692,fY]]
@[reducible] def c9:List FQ.C:=[p [J,c,M,N,d,B,w,b,i,V,e,fu,D,b8,ba,l,ew] [6,bZ,bb,bc,6938910646,37009399516,4828363086,bO,be,hd,36733632783,cx,136048953678,-52356704447,bd,55374834687,hd],p [J,c,M,N,d,w,b,i,e,D,q,b8,ba,l,cz,fv,bI] [8,10769537768,2589312456,4262978120,66883944394,132245248551,98764507536,800,dS,17221589950,154643834054,-32424164332,6478886104,35700389316,29224902501,1906636180,77516166802],p [J,c,M,N,b2,d,w,b,i,V,e,D,q,b8,ba,l,dZ] [2,b6,bD,bz,55441149976,65324930300,g6,bN,bv,gr,bK,ef,53273409764,dJ,bB,dh,b9],p [J,c,M,N,b2,d,B,w,b,i,V,e,q,b8,ba,l,ey] [2,b6,bD,bz,3157168088,36725387600,ef,11142635262,bN,bv,gr,bK,34207047964,dJ,bB,dh,b9],p [J,c,M,N,b2,d,B,w,b,i,e,q,b8,ba,l,cz,fw] [2,b6,bD,bz,17456939438,46258568500,ef,3992749587,bN,bv,bK,38973638414,dJ,bB,dh,7149885675,b9],p [J,c,M,N,b2,d,B,w,b,i,V,e,q,b8,ba,l,e0] [12,da,cY,df,28476189428,220352325600,g3,gw,eS,1200,ec,bY,205242287784,fS,d2,dy,b9],p [J,c,M,N,b2,d,B,w,b,i,V,e,q,b8,ba,l,fx] [24,32308613304,gz,g0,95085102456,516970098400,284213270256,133711623144,gi,2400,ec,eR,448617299168,-97272492996,g9,ha,b9],p [J,c,M,N,j,d,w,b,i,r,bQ,b7,q,b8,ba,dj,bI] [2,b6,bD,bz,148513062,30559564486,21449689025,bN,bv,cu,34975523512,27825669837,15140686164,dJ,bB,b9,14299771350],p [J,c,M,N,b2,d,B,b,i,V,r,bQ,b7,q,b8,ba,ez] [2,b6,bD,bz,4766622450,30411115424,14151258288,bN,bv,14299771350,cu,cK,cK,15140686164,dJ,bB,b9],p [J,c,M,N,b2,d,B,b,i,r,bQ,b7,q,b8,ba,dj,fw] [4,fa,g2,ga,35749492375,127554497148,37835697476,gu,400,2825621504,22285270524,31818451424,68414095928,-16212082166,gl,b9,b9],p [J,c,M,N,b2,d,B,b,i,V,r,bQ,b7,q,b8,ba,e0] [12,da,cY,df,95332001000,354063948744,g3,eS,1200,ec,ep,9656726172,gw,205242287784,fS,d2,b9],p [J,c,M,N,d,B,w,b,i,e,D,q,b8,ba,l,cz,fy] [2,b6,bD,bz,46258568500,19691721601,3992749587,bN,bv,bK,3992717587,38973638414,dJ,bB,dh,7149885675,b9],p [J,c,M,N,w,b,i,bf,e,q,b8,ba,l,cb,b1,eA,bI] [80,107695377680,25893124560,42629781200,1668679220155,987645075360,8000,290454089365,413516323240,995865466280,-324241643320,64788861040,357003893160,gG,415343716700,9607437431,852788323830],p [J,c,M,N,b2,d,B,w,b,i,V,e,q,b8,ba,l,dZ] [2,b6,bD,bz,31756710788,65324930300,ef,g6,bN,bv,gr,bK,53273409764,dJ,bB,dh,b9],p [J,c,M,N,w,b,i,bf,e,q,b8,ba,l,b1,iF,eB,bI] [40,53847688840,12946562280,21314890600,665838172380,493822537680,4000,315213613000,206758161620,305783984520,-162120821660,32394430520,178501946580,495894981280,gG,74256531,284510296380],p [J,c,M,N,w,b,i,V,e,D,q,b8,ba,l,b1,ez,ey] [30,40385766630,9709921710,15986167950,301347565310,370366903260,3000,205706893130,155068621215,221058551440,244689646700,-121590616245,24295822890,133876459935,120159367900,6710401819,439483856],p [J,c,M,N,w,b,i,e,D,q,dk,b8,ba,l,cb,b1,eC] [22,29616228862,7120609254,11723189830,122568987882,271602395724,2200,113716988891,246229059718,54803600093,359606651111,-89166451913,17816936786,98176070619,cf,253268362772,3813272360],p [J,c,M,N,w,b,i,bf,e,q,b8,ba,l,cb,b1,eD,bI] [500,673096110500,161832028500,266436132500,7919302097120,6172781721000,50000,5478173579100,2584477020250,3630151057880,-2026510270750,404930381500,2231274332250,61520136664,6582984763240,9607437431,5305908430360],p [J,c,M,N,w,b,i,V,e,D,q,dk,b8,ba,l,b1,e0] [12,da,cY,df,gw,eS,1200,ec,bY,g3,34659463228,170582824556,fS,d2,dy,120813323512,b9],p [J,c,M,N,w,b,i,bf,e,q,b8,ba,l,cb,b1,eE,bI] [1040,1400039909840,336610619280,554187155600,0xf246145e874,0xbad670a5b20,104000,0xa1e6101ad2c,5375712202120,7950383597520,-4215141363160,842255193520,4641050611080,132573454228,0xbb9f2bfd440,9607437431,0x9fed96850d8],p [J,c,M,N,w,b,i,V,e,D,q,dk,b8,ba,l,b1,fx] [24,32308613304,gz,g0,133711623144,gi,2400,ec,eR,284213270256,69318926456,379298372712,-97272492996,g9,ha,241626647024,b9],p [J,c,M,N,j,b,i,r,fu,b8,ba,cb,cS,iH,b4,hv,iI] [150,201928833150,48549608550,79930839750,966108862694,1851834516300,15000,58852698768,1962837818,-598138892135,121479114450,32805171648,4152986063700,2624413731840,1574240265966,3237197983710,6025639973790],p [J,c,M,N,w,b,i,bf,e,b7,q,b8,ba,l,cc,eA,bI] [60,80771533260,19419843420,31972335900,1239685759655,740733806520,6000,192146883335,83441415900,226695826530,652309856020,-243181232490,48591645780,41057093340,gG,gs,710533175640],p [J,c,M,N,w,b,i,r,bf,bQ,b7,q,b8,ba,cc,eB,bI] [60,80771533260,19419843420,31972335900,0xf38d8cfddf,740733806520,6000,42384322560,337372292765,123567987060,371921235960,458675976780,-243181232490,48591645780,gG,gs,710533175640],p [J,c,M,N,d,B,w,b,i,V,e,q,b8,ba,l,ez,ey] [10,13461922210,3236640570,5328722650,144162336900,110529275720,63606096530,123455634420,1000,31725872470,51689540405,155249399380,-40530205415,8098607630,44625486645,394646011,1988649214],p [J,c,M,N,d,B,w,b,i,e,q,dk,b8,ba,l,cc,eC] [4,fa,g2,ga,48428967678,47368878376,22285270524,gu,400,cK,55903192167,22044084661,-16212082166,gl,17850194658,285995427,667322663],p [J,c,M,N,w,b,i,r,bf,bQ,b7,q,b8,ba,cc,eD,bI] [380,511553043980,122992341660,202491460700,6584654851120,4691314107960,38000,268434042880,2080214639400,976231130620,2452318100700,2808130913320,-1540147805770,307747089940,61520136664,gs,4500043445720],p [J,c,M,N,d,B,w,b,i,V,e,q,dk,b8,ba,l,e0] [12,da,cY,df,163399946744,g3,gw,eS,1200,ec,bY,176766098356,28476189428,fS,d2,dy,b9],p [J,c,M,N,w,b,i,r,bf,bQ,b7,q,b8,ba,cc,eE,bI] [800,0xfabf7282a0,258931245600,426297812000,0xcb6e2ec4f14,9876450753600,80000,565124300800,4466024923660,1647573160800,4958949812800,6115679690400,-3242416433200,647888610400,132573454228,gs,9473775675200],p [J,c,M,N,b2,d,B,w,b,i,dl,e1,b7,q,b8,ba,eF] [2,b6,bD,bz,15106592162,82581592908,19408382490,6188599416,bN,bv,600115402,2366128842,5022701378,53067413168,-8071708317,bB,353202688],p [J,c,M,N,b2,d,w,b,dl,e1,fu,D,b7,q,b8,bH,gI] [6,bZ,bb,bc,113699501236,224786604004,13532659944,bO,2330150238,2330150238,176601344,106260713038,28578106950,112579484688,-16444665815,be,bd],p [J,c,M,N,d,w,hw,b,i,dl,D,b7,q,dk,dm,dn,eF] [2,b6,bD,bz,11185514762,2639406153,2366128842,bN,bv,600115402,19408382490,8571894641,15003245253,38064167915,8071708317,bB,353202688]]
@[reducible] def c10:List FQ.C:=[p [J,c,M,N,b2,d,b,i,e1,D,b7,q,hx,dm,dn,dp,iK] [54,72694379934,17477859078,28775102310,1179379506608,2232639260244,666660425868,5400,64647429054,0xf339ca912e,171556293966,1137653798256,64050513096,190091902711,43732481202,7873457434,cv],p [J,c,M,N,d,B,b,i,V,r,bQ,D,b7,dm,dn,dp,ew] [6,bZ,bb,bc,389229288,1798402822,bO,be,116920915242,bC,4828363086,97854457442,gm,52356704447,bd,cx,hd],p [J,c,M,N,b2,d,B,w,b,i,V,e,q,dm,dn,l,fv] [2,b6,bD,bz,10307053763,65324930300,ef,g6,bN,bv,gr,bK,53273409764,gB,bB,dh,b9],p [J,c,M,N,d,B,b,i,V,r,bQ,D,b7,q,dm,dn,dj] [2,b6,bD,bz,30411115424,7001404613,bN,bv,14299771350,cu,cK,7149853675,cK,15140686164,gB,bB,b9],p [J,c,M,N,d,B,w,b,i,e,D,q,dm,dn,l,cz,fy] [2,b6,bD,bz,46258568500,19691721601,3992749587,bN,bv,bK,3992717587,38973638414,gB,bB,dh,7149885675,b9],p [J,c,M,N,j,b,i,V,r,bQ,ck,D,b7,dm,dn,dp,cb] [150,201928833150,48549608550,79930839750,884519792810,1851834516300,15000,2594971164570,105960806400,210613701580,89904624430,2391686149970,835697644650,598138892135,121479114450,1962837818,32805171648],p [J,c,M,N,g,d,b,i,V,r,bQ,D,b7,q,dm,dn,cc] [2,b6,bD,bz,2531776287,1811572724,bN,bv,33366133150,cu,g6,ef,11142635262,5607505264,gB,bB,b9],p [o,bj,b0,g,j,B,b,t,f,h,r,ck,cR,d5,bH,hy,fz] [1,co,cp,dN,7735072656,12755474711,9926974228,2418589214,100,b9,cw,5256742191,5081165890,cm,19106755207,cq,12756497295],p [o,bj,b0,g,B,b,t,f,h,bG,e,ck,d5,bH,hz,bu,fz] [6,bb,bc,cG,f0,d0,ch,be,bl,eV,bC,f2,bZ,134965194802,cV,bd,dz],p [o,b0,g,B,b,t,f,h,bG,e,ck,d5,bH,cr,I,bu,fz] [6,bc,cG,f0,d0,ch,be,bl,eV,bC,f2,bZ,134965194802,cV,bb,bd,dz],p [o,c,b0,j,f,h,r,hA,fA,cr,I,bu,b1,bE,b4,iM,dY] [2,b6,bz,10652355872,bv,cx,cu,fZ,33012728694,-3339440133,bD,bB,6025497388,15504863208,cK,24673783064,12354214352],p [o,c,b0,g,b,f,h,r,fA,gL,cr,I,bu,b1,bE,b4,fB] [2,b6,bz,24673825064,60000006000,bv,cx,cu,cK,ch,-3339450633,bD,bB,55373147516,15504863208,cK,35308879116],p [o,c,b0,g,j,b,f,h,r,fA,cr,I,bu,b1,bE,b4,iN] [2,b6,bz,24673825064,35308879116,bN,bv,cx,cu,cK,2829016133,bD,bB,55373147516,15504863208,cK,ch],p [o,c,b0,g,j,b,f,h,bG,hA,cr,I,bu,b1,bE,eG,hB] [1,cm,cp,6168445766,8401739409,9261330059,100,b9,bK,3084233383,-127608625,co,cq,15349640226,gy,cw,13422141464],p [o,c,b0,g,j,b,t,f,h,r,cr,I,bu,cS,b4,bE,hB] [6,bZ,bc,f8,fb,d0,ch,be,bl,bC,cV,bb,bd,ek,bY,46514589624,dz],p [o,c,d,t,f,h,r,bQ,bU,bR,bE,e2,e3,dq,iP,dY,fq] [1,cm,21661076370,fZ,100,b9,cw,fZ,dN,-6678880266,gy,co,cp,cq,gb,8650910,29685555209],p [o,c,g,t,f,h,r,bf,cs,bE,e2,e3,dq,b1,b4,dY,hC] [3,dQ,gb,10018351899,300,cf,cv,de,cV,23257294812,cP,cI,cL,33711987146,dd,27018338427,52989208404],p [o,c,g,b,t,f,h,r,bf,bR,bE,e2,e3,dq,b1,b4,fB] [3,dQ,gb,52989208404,12336933532,300,cf,cv,de,4637163266,23257294812,cP,cI,cL,33711987146,dd,28289451610],p [o,c,g,j,b,f,h,r,bU,bR,bE,e2,e3,dq,b1,iQ] [1,cm,fZ,7316531477,12345563442,100,b9,cw,bK,5658032266,gy,co,cp,cq,27686573758,12336933532],p [o,c,g,j,b,t,f,h,r,cs,bE,e2,e3,dq,cS,b4,iR] [3,dQ,gb,25970869977,27018338427,10018351899,300,cf,cv,cV,23257294812,cP,cI,cL,33711987146,dd,de],p [o,c,g,j,b,t,f,h,r,bE,gM,I,bF,bi,b4,iT,b1] [6,bZ,cG,fb,d0,ch,be,bl,bC,46514589624,cV,bb,bc,bd,bY,dz,ek],p [o,j,d,b,f,h,bJ,bL,bw,bi,bV,I,bF,b4,e4,d4,hD] [6,31905036156,129966962220,bO,be,bl,d1,dR,b6,bd,e6,bb,bc,dy,cG,bC,148043076384],p [o,g,b,t,f,h,bL,bw,bi,bV,I,bF,b1,b4,e4,d4,fB] [6,f8,h9,ch,be,bl,dR,b6,bd,cV,bb,bc,ek,dy,dz,bC,fb],p [o,j,d,b,f,h,r,bJ,bL,bw,bi,bV,I,bF,b4,e4,hD] [6,31905036156,129966962220,bO,be,bl,bC,d1,dR,b6,bd,e6,bb,bc,bY,cG,148043076384],p [o,g,j,b,f,h,r,bL,bw,bi,bV,I,bF,b1,b4,e4,gN] [6,74021475192,fT,bO,be,bl,bC,dR,b6,bd,8487048399,bb,bc,g7,bY,bY,d1],p [o,g,t,f,h,r,bL,bw,bi,bV,I,bF,b1,b4,e4,dY,hC] [6,f8,ch,be,bl,bC,dR,b6,bd,cV,bb,bc,ek,bY,dz,d0,h9],p [o,g,b,t,f,h,r,bL,bw,bi,bV,I,bF,b1,b4,e4,fB] [6,f8,h9,ch,be,bl,bC,dR,b6,bd,cV,bb,bc,ek,bY,dz,fb],p [o,g,j,b,t,f,h,bG,bL,bw,bi,bV,I,bF,b1,eG,hE] [6,f8,fb,d0,ch,be,bl,bY,dR,b6,bd,cV,bb,bc,ek,bC,dz],p [x,c,y,z,b2,d,b,i,h,e,D,q,hx,b3,b5,l,iV] [2,bo,bk,bp,15563355914,19673752645,bT,bq,cN,bm,12794987605,3554518096,bm,-674907274,bn,bs,bm],p [x,c,y,z,d,w,b,i,V,bf,e,D,b3,b5,l,dp,ew] [4,cE,cO,cF,1506314792,497085168,cH,cJ,1879962492,118096684,ej,1966857096,-871395489,cQ,dx,20506328,2187557412],p [x,c,y,z,b2,d,B,w,b,i,e,q,b3,b5,l,fv,bI] [2,bo,bk,bp,384529646,2786917348,522036168,gj,bT,bq,bm,1401373626,cT,bn,bs,bA,d9],p [x,c,y,z,b2,d,b,i,V,dl,e,D,q,b3,b5,l,dZ] [36,1097906508,474363324,114166332,31543989408,52932786664,12507655320,16946352,2768330316,3994,5536672614,12165029268,25224653376,-3843328002,873895140,4539881466,276833431]]
@[reducible] def c11:List FQ.C:=[p [x,c,y,z,d,B,w,b,i,V,bf,e,q,b3,b5,l,ez] [2,bo,bk,bp,479955448,368238708,153829462,bT,bq,dT,461356384,bm,170993946,cT,bn,bs,bA],p [x,c,y,z,b2,d,B,w,b,i,e,q,b3,b5,l,cz,fw] [2,bo,bk,bp,615225836,2325524968,el,76894736,bT,bq,bm,939981246,cT,bn,bs,eX,bA],p [x,c,y,z,b2,d,B,w,b,i,V,e,q,b3,b5,l,e0] [2,bo,bk,bp,205099276,2017930048,el,gj,bT,bq,e7,bm,fi,cT,bn,bs,eg],p [x,c,y,z,b2,d,B,w,b,i,V,e,q,b3,b5,l,fx] [4,cE,cO,cF,615261832,4445986656,1351667256,615181852,cH,cJ,e7,ej,1777430852,h7,cQ,dx,eg],p [x,c,y,z,d,w,b,i,bf,e,bU,q,b3,b5,l,dj,bI] [2,bo,bk,bp,111716740,692120572,bT,bq,752696362,261016087,93153672,170993946,cT,bn,205638801,bA,dT],p [x,c,y,z,b2,d,b,i,V,e,D,dk,b3,b5,l,dj,dZ] [40,1219896120,527070360,126851480,7021434555,2759351120,13897394800,18829280,3075989140,6151858460,13516632620,28027312760,-4270377760,970994600,5044312740,1997,bm],p [x,c,y,z,b2,d,w,b,i,V,e,D,q,b3,b5,l,ey] [2,bo,bk,bp,829667084,2017930048,gj,bT,bq,d9,bm,el,fi,cT,bn,bs,bA],p [x,c,y,z,b2,d,w,b,i,e,D,q,b3,b5,l,dj,fw] [2,bo,bk,bp,637420259,1864132588,461388386,bT,bq,bm,522036168,fi,cT,bn,bs,eo,eo],p [x,c,y,z,b2,d,w,b,i,V,e,D,q,b3,b5,l,e0] [2,bo,bk,bp,880932904,2017930048,gj,bT,bq,e7,bm,el,fi,cT,bn,bs,eg],p [x,c,y,z,b2,d,w,b,i,V,e,D,q,b3,b5,l,fx] [4,cE,cO,cF,1966929088,4445986656,615181852,cH,cJ,e7,ej,1351667256,1777430852,h7,cQ,dx,eg],p [x,c,y,z,b2,d,w,b,i,e,D,q,b3,b5,l,cz,fy] [2,bo,bk,bp,598970894,2325524968,76894736,bT,bq,bm,el,939981246,cT,bn,bs,eX,bA],p [x,c,y,z,d,w,b,i,bf,e,q,b3,b5,l,cb,eA,bI] [20,fe,eY,ff,8292817180,13515818815,fg,fo,813805,cM,6183193740,fR,f7,gc,65254521,88542939,6105791070],p [x,c,y,z,b2,d,B,b,i,V,e,q,b3,b5,l,cb,dZ] [20,fe,eY,ff,10765852655,29406688770,6758316310,fg,fo,1538114390,cM,14013496620,fR,f7,gc,1997,153795463],p [x,c,y,z,d,w,b,i,bf,e,q,b3,b5,l,cb,eB,bI] [20,fe,eY,ff,2980240840,9974101255,fg,fo,5313390145,cM,2641476180,fR,f7,gc,65254521,88542939,6105791070],p [x,c,y,z,d,w,b,i,V,e,D,q,b3,b5,l,ez,ey] [30,es,f4,eu,9527273620,8762199310,10423046100,e9,6455297320,4613893845,5989169000,3496085950,-3202783320,en,3783234555,207416771,23279419],p [x,c,y,z,b2,d,w,b,i,e,D,q,b3,b5,l,cb,eC] [22,670942866,289888698,69768314,11202603634,24196597508,3383500186,7643567140,10356104,3383522153,6972777528,9878401326,-2348707768,534047030,2774372007,eh,123037968],p [x,c,y,z,d,w,b,i,bf,e,q,b3,b5,l,cb,eD,bI] [250,7624350750,3294189750,792821750,30169575380,122684049560,86858717500,117683000,67524163550,38449115375,29476734690,-26689861000,6068716250,31526954625,859952982,177085878,75879673680],p [x,c,y,z,d,w,b,i,bf,e,q,b3,b5,l,cb,eE,bI] [260,7929324780,3425957340,824534620,38743130920,129220601620,90333066200,122390320,67745927800,39987079990,34339190340,-27757455440,6311464900,32788032810,936851712,88542939,78489854520],p [x,c,y,z,j,d,w,b,i,V,r,bQ,b7,b3,b5,eH,eA] [1,bX,ce,ci,362769999,55822374,538307111,dw,cj,76898730,bW,17162487,162377705,h1,cg,700686813,eo],p [x,c,y,z,d,w,b,i,V,r,bQ,bU,b7,b3,b5,eH,eB] [1,bX,ce,ci,406864596,230712191,dw,cj,76898730,bW,269582328,55175079,261000086,h1,cg,393091893,eo],p [x,c,y,z,b2,w,hw,b,i,e,bU,b7,b3,b5,l,eH,eC] [1,bX,ce,ci,27263892,203448299,eX,dw,cj,30191769,132073809,57567788,h1,cg,2503126,700686813,eo],p [x,c,y,z,w,b,i,V,bf,e,bU,b7,b3,b5,l,eH,eD] [2,bo,bk,bp,512690202,bT,bq,e7,355598776,137282268,110350158,115135576,cT,bn,81904982,fi,eg],p [x,c,y,z,d,w,b,i,V,r,bQ,bU,b7,b3,b5,eH,eE] [4,cE,cO,cF,1012268544,1230443684,cH,cJ,e7,fY,668202752,425763596,736405424,h7,cQ,1777430852,eg],p [x,c,y,z,d,w,b,i,bf,e,q,b3,b5,l,cc,eA,bI] [10,dP,cU,cX,3493863380,6703530640,3474348700,cZ,924845950,g4,2656566730,h2,cW,1261078185,43503014,33395716,3379168140],p [x,c,y,z,b2,d,b,i,V,e,D,dk,b3,b5,l,cc,dZ] [20,fe,eY,ff,3510692315,1379715500,fg,fo,1538094420,cM,6758336280,14013536560,fR,f7,gc,1997,153795463],p [x,c,y,z,d,w,b,i,bf,e,q,b3,b5,l,cc,eB,bI] [10,dP,cU,cX,1490120420,5367702000,3474348700,cZ,2928588910,g4,1320738090,h2,cW,1261078185,43503014,33395716,3379168140],p [x,c,y,z,b2,d,w,b,i,e,D,q,b3,b5,l,cc,eC] [10,dP,cU,cX,5417164465,11627624840,1537954630,3474348700,cZ,g4,3379168140,4699906230,h2,cW,1261078185,23069619,53829111],p [x,c,y,z,d,w,b,i,bf,e,q,b3,b5,l,cc,eD,bI] [190,5794506570,2503584210,602544530,24304802060,101151445100,66012625300,89439080,56478082190,29221327685,23090280750,-20284294360,4612224350,23960485515,859952982,100187148,64204194660],p [x,c,y,z,d,w,b,i,bf,e,q,b3,b5,l,cc,eE,bI] [100,3049740300,1317675900,317128700,14901204200,53843998580,34743487000,47073200,29118910520,15379646150,13207380900,-10675944400,2427486500,12610781850,468425856,25046787,33791681400],p [x,c,y,z,b2,d,B,w,b,i,dl,e1,b7,q,b3,b5,eF] [4,cE,cO,cF,1227580837,7121268865,923952211,322945171,cH,cJ,33830341,172273556,218332297,3024460404,-463989968,cQ,bW],p [x,c,y,z,b2,d,w,b,dl,e1,fu,D,b7,q,b3,bM,gJ] [48,1463875344,632484432,152221776,29002590521,78256179200,2297089401,16676873760,572095950,572095950,dV,26150048324,6856349943,21673921344,-3131279032,22595136,1165193520],p [x,c,y,z,d,w,b,i,V,bf,e,D,dB,dC,l,dp,ew] [4,cE,cO,cF,1506314792,497085168,cH,cJ,1879962492,118096684,ej,1966857096,871395489,cQ,dx,20506328,2187557412]]
@[reducible] def c12:List FQ.C:=[p [x,c,y,z,b2,d,B,b,i,V,e,q,dB,dC,l,dp,fv] [60,1829844180,790605540,190277220,11535759575,88221444240,20275128660,20846092200,28243920,4613803980,9227787690,42041088960,6405546670,1456491900,7566469110,3994,461386389],p [x,c,y,z,d,w,b,i,V,r,bQ,D,b7,q,dB,dC,dj] [1,bX,ce,ci,717589050,68787260,dw,cj,eX,bW,170018403,184119354,238805663,85496973,106759444,cg,eo],p [x,c,y,z,b2,d,w,b,i,e,D,q,dB,dC,l,cz,fy] [2,bo,bk,bp,598970894,2325524968,76894736,bT,bq,bm,el,939981246,213518888,bn,bs,eX,bA],p [x,c,y,z,d,b,i,V,r,e,bU,D,b7,dB,dC,dp,cb] [bv,6099480600,2635351800,634257400,97884425350,69486974000,94146400,83060337540,2469459765,3068268835,6136138270,71665631890,24622954330,19871235820,4854973000,296130596,1093778706],p [x,c,y,z,d,b,i,V,r,e,bU,D,b7,dB,dC,dp,cc] [160,4879584480,2108281440,507405920,87422362830,55589579200,75317120,75198499680,4345421675,84761205,169202890,56967912610,24438071190,16626174460,3883978400,91067316,1093778706],p [x,c,y,z,b2,d,B,w,b,i,dl,e1,b7,q,dB,dC,eF] [4,cE,cO,cF,1227580837,7121268865,923952211,322945171,cH,cJ,33830341,172273556,218332297,3024460404,463989968,cQ,bW],p [x,c,y,z,g,d,b,t,i,dl,e,D,d3,ca,l,fC,cz] [2,bo,bk,bp,474907064,1447062706,422555314,272314426,bq,cN,bm,588076154,371667842,bn,bs,1621203084,825981288],p [x,c,y,z,g,d,b,t,i,e,D,d3,ca,l,fC,cz,dj] [2,bo,bk,bp,859400714,770353882,484074298,210795442,bq,bm,157443266,371667842,bn,bs,2113354956,825981288,bA],p [x,c,y,z,g,d,b,t,i,e,D,d3,ca,l,fC,cz,cb] [2,bo,bk,bp,756869074,1077948802,432808478,262061262,bq,bm,259974906,461383027,bn,bs,2369684056,569652188,bA],p [x,c,y,z,g,d,b,t,i,e,D,d3,ca,l,fC,cz,cc] [2,bo,bk,bp,654337434,1385543722,381542658,313327082,bq,bm,362506546,474199482,bn,bs,2318418236,620918008,bA],p [x,c,y,z,g,j,b,i,h,cR,d3,ca,b1,hF,iX,eF,iY] [20,fe,eY,ff,9399462485,623965764,fg,fo,1997,23241464040,1651725200,f7,2302711520,20165534810,g4,bm,676598832],p [W,br,bh,g,d,B,b,t,f,h,bG,e,cR,dr,bM,hG,fz] [1,ce,ci,g5,67711773,dA,324682753,22752117,cj,bA,81177555,bW,171038082,bX,483323399,cg,330345040],p [W,br,bh,j,d,b,t,f,h,bG,e,dr,bM,fD,gO,iZ,cl] [2,bk,bp,591037706,407847336,535340118,159529622,bq,cN,dx,dV,bo,107536990,462270352,312445116,20043383,bn],p [W,bh,j,d,b,t,f,h,bG,e,dr,bM,fD,gO,hH,I,cl] [2,bp,591037706,407847336,535340118,159529622,bq,cN,dx,dV,bo,107536990,462270352,312445116,20043383,bk,bn],p [W,c,j,d,w,b,t,f,h,r,bf,hI,cs,cB,j1,j2,gP] [2,bo,243358017,407847336,154677429,575426884,119442856,bq,cN,dV,312445116,bm,40086766,415728168,bk,bp,bn]]
@[reducible] def c13:List FQ.C:=[p [o,bj,b0,g,j,d,bt,b,t,f,h,r,U,d5,bH,hJ,hy,d6] [3,cP,cI,em,e8,eQ,eU,ea,ee,300,cf,cv,bK,dQ,32802071181,3064774305,cL,cn],p [o,bj,b0,g,j,d,bt,b,t,f,h,r,U,d5,bH,hz,bu,d6] [3,cP,cI,em,e8,eQ,eU,ea,ee,300,cf,cv,bK,dQ,32802071181,ei,cL,cn],p [o,b0,g,j,d,bt,b,t,f,h,r,U,cr,I,bu,d6,ds,cd] [3,cI,em,e8,eQ,eU,ea,ee,300,cf,cv,bK,ei,cP,cL,cn,-32802071181,-4038576663],p [o,b0,g,j,d,bt,b,t,f,h,r,U,cr,I,bu,d6,bL,bw] [3,cI,em,e8,eQ,eU,ea,ee,300,cf,cv,bK,ei,cP,cL,cn,h5,cm],p [o,b0,g,j,d,bt,b,t,f,h,r,U,cr,I,bu,d6,hK,gQ] [3,cI,em,e8,eQ,eU,ea,ee,300,cf,cv,bK,ei,cP,cL,cn,28763494518,dQ],p [o,b0,g,j,b,t,f,h,r,cr,I,bu,d6,cS,eI,b4,ds,cd] [1,cp,dN,f1,f9,fh,100,b9,cw,dv,co,cq,gD,h6,d7,bK,h3,h4],p [o,b0,g,j,b,t,f,h,r,cr,I,bu,d6,cS,eI,b4,bL,bw] [3,cI,em,e8,ea,ee,300,cf,cv,ei,cP,cL,cn,-968539074,-26010394665,dd,h5,cm],p [o,b0,g,j,b,t,f,h,r,cr,I,bu,d6,cS,eI,b4,hK,gQ] [1,cp,dN,f1,f9,fh,100,b9,cw,dv,co,cq,gD,h6,d7,bK,fp,cm],p [o,bj,b0,g,j,b,f,r,ct,ck,U,d5,bx,fD,fA,gL,j4,bu] [2,bD,bz,76950225634,42359985860,bN,bv,cu,cx,17815861892,cx,b6,36603967534,12812478766,4050065036,36113684144,5246086813,bB],p [o,c,g,B,b,t,f,h,bG,e,ck,bH,bR,I,bF,j5,hL,dt] [6,bZ,cG,f0,d0,ch,be,bl,eV,bC,f2,hc,gF,bb,bc,de,bd,de],p [o,c,g,B,b,t,f,h,bG,e,ck,bH,bR,j7,fE,cy,hM,dt] [6,bZ,cG,f0,d0,ch,be,bl,eV,bC,f2,hc,gF,de,bb,bc,bd,de],p [o,c,g,B,b,t,f,h,bG,e,ck,bH,bR,j8,fE,hN,dq,dt] [6,bZ,cG,f0,d0,ch,be,bl,eV,bC,f2,hc,gF,de,bb,bc,bd,de],p [o,c,g,B,b,f,h,cR,bR,bE,e2,e3,dq,b1,hF,fF,j9,fG] [1,cm,21791813893,3607591303,12345563442,100,300057701,22933014172,9190059146,gy,co,cp,cq,24078982455,14361119531,883006720,6805881201,176601344],p [o,g,b,t,f,h,e,ck,bU,d5,bx,bR,ja,jb,jc,hP,jd,dt] [6,109185114634,d0,ch,be,bl,bC,16932962281,36617621693,bZ,9753812649,gF,20368599681,bb,bc,20992752054,bd,14857547088],p [o,c,bj,b0,g,j,d,bP,t,f,h,e,U,bH,bS,A,je,jf] [1,cm,co,cp,16979721501,3297838801,3297878801,351890699,1307255917,100,b9,cw,2975032443,fp,5695099112,d7,dv,cq],p [o,c,g,j,b,t,f,h,r,bH,A,gM,I,bF,bi,b4,cS,eI] [1,cm,dN,f1,f9,fh,100,b9,cw,fp,d7,dv,co,cp,cq,bK,h6,d7],p [o,c,g,j,d,b,t,f,h,bG,bH,A,gM,I,bF,bi,eG,fF] [1,cm,dN,f1,322846358,f9,fh,100,b9,bK,fp,d7,dv,co,cp,cq,cw,gD],p [o,c,bj,g,d,bt,bP,f,h,r,bH,bS,A,gR,cy,fH,b4,jg] [2,b6,bD,35326096936,4626858484,5326135936,5308876116,bv,cx,cu,25147411664,15000001500,-20326137436,4160550117,bz,bB,cK,4976457210],p [o,c,bj,g,j,b,f,h,r,ck,bH,bS,A,gR,cy,fH,b4,jj] [2,b6,bD,24673825064,fU,17259820,bv,cx,cu,6025413388,9169003856,12336933532,-12336933532,2829016133,bz,bB,14650402774,8338882630],p [o,c,bj,g,j,d,b,t,f,h,bG,bH,A,gR,cy,fH,eG,fF] [1,cm,co,dN,f1,322846358,f9,fh,100,b9,bK,fp,d7,dv,cp,cq,cw,gD],p [o,c,b0,g,bt,b,f,r,ct,U,bx,bg,A,bJ,bE,jk,I,fH] [42,56540073282,22380635130,hf,23268863448,hm,4200,29669025792,20019679890,hg,ho,hl,hn,58153626458,595118092156,-110167823073,13593890394,34014152046],p [o,c,bj,b0,g,B,b,f,U,bg,A,bJ,bE,dD,bu,fG,b1,jl] [6,bZ,bb,bc,39841867098,4058202212,bO,be,15943558478,81907285230,244078068562,1540788830,hi,gn,bd,bl,139954526538,7201384824],p [o,c,bj,b0,g,d,B,b,f,ct,U,bg,A,bJ,bE,dD,bu,jm] [6,bZ,bb,bc,98947588678,40222592472,106063237842,bO,be,bl,17850194658,34241380730,87733901802,20607150630,85016870308,15738260439,bd,bC],p [o,c,bj,b0,g,d,B,b,f,e,A,bE,dD,bu,l,fI,eJ,jn] [10,13461922210,3236640570,5328722650,783624119200,933125353988,1209991091568,123455634420,1000,51689540405,887003410010,1851531136060,346824750105,8098607630,44625486645,556875913070,33012749694,61258908938],p [o,c,bj,b0,g,d,bt,b,f,e,A,bJ,bE,dD,bu,l,eK,jp] [2,b6,bD,bz,21414249854,2088499146,fU,bN,bv,bK,1332683634,11373487744,18170230476,3339450633,bB,dh,11967695686,cx],p [o,c,bj,b0,g,bt,b,f,e,bg,A,bE,dD,bu,l,fJ,eL,b1] [12,da,cY,df,489209060687,4828363086,eS,1200,bY,117689454790,319640458584,261552277256,48636246498,d2,dy,73467499107,bl,462905469603],p [o,c,bj,b0,d,B,b,f,e,bx,bg,A,bE,dD,bu,l,dE,dF] [6,bZ,bb,bc,86187857388,he,bO,be,dd,111168785446,99391632538,hk,hi,gn,bd,eZ,gm,bl],p [o,c,bj,b0,g,d,b,f,e,bx,bg,A,bE,dD,bu,l,dE,dF] [6,bZ,bb,bc,he,86187857388,bO,be,dd,252307299936,99391632538,hk,hi,gn,bd,eZ,gm,bl],p [o,c,bj,b0,g,bt,b,f,r,ct,U,bx,bg,A,bJ,bE,bu,jq] [42,56540073282,13593890394,22380635130,hf,23268863448,hm,4200,29669025792,20019679890,hg,ho,hl,hn,58153626458,595118092156,34014152046,110167823073],p [o,bj,b0,g,j,d,bP,t,f,h,e,U,bS,A,ds,cd,bi,jr] [1,co,cp,16979721501,3297838801,3297878801,351890699,1307255917,100,b9,cw,2975032443,5695099112,d7,h3,h4,cq,dv],p [o,b0,g,j,d,bP,t,f,h,e,U,bS,A,ds,cd,bi,js,I] [1,cp,16979721501,3297838801,3297878801,351890699,1307255917,100,b9,cw,2975032443,5695099112,d7,h3,h4,cq,dv,co],p [o,bj,b0,g,b,f,ct,ck,U,bx,bg,A,bJ,ds,cd,bi,fK,fG] [18,5825953026,9591700770,435958716744,222220141956,1800,5401038618,26532715560,42587129326,195967412158,146860306870,419288950862,58317767650,366448983138,-24231459978,14577493734,72645374853,3178824192]]
@[reducible] def c14:List FQ.C:=[p [o,bj,b0,g,d,B,b,f,e,A,bJ,ds,cd,bi,fK,l,eK,eJ] [6,bb,bc,80386917374,177800513920,71053317564,bO,be,dd,42130774502,61258908938,122698985302,h8,bd,24318123249,eZ,27831003152,cf],p [o,bj,b0,g,b,f,e,bx,bg,A,bJ,fL,ds,cd,bi,fK,l,eL] [6,bb,bc,207870780790,bO,be,dd,71053317564,4254438182,-1536456804,30916416921,26088053835,122698985302,h8,bd,24318123249,eZ,cf],p [o,bj,b0,d,B,b,f,e,bx,bg,A,ds,cd,bi,fK,l,dE,dF] [6,bb,bc,86187857388,he,bO,be,dd,111168785446,99391632538,hk,198964432502,h8,bd,gn,eZ,gm,bl],p [o,bj,b0,g,j,d,bP,t,f,h,e,U,bS,A,bL,bw,bi,jt] [3,cP,cI,50939164503,9893516403,9893636403,1055672097,3921767751,300,cf,cv,dh,17085297336,-26010394665,h5,cm,cL,ei],p [o,g,j,b,f,h,A,bL,bw,bi,bV,I,bF,b1,b4,hQ,d4,gS] [6,cG,fT,bO,be,bl,d1,hh,b6,bd,e6,bb,bc,g7,dy,d1,bC,hj],p [o,g,j,b,f,h,r,A,bL,bw,bi,bV,I,bF,b1,b4,hQ,gS] [6,cG,fT,bO,be,bl,bC,d1,hh,b6,bd,e6,bb,bc,g7,bY,d1,hj],p [o,B,b,f,h,r,bx,A,bL,bw,bi,bV,I,bF,b1,b4,hR,eK] [6,30122286330,bO,be,bl,bC,3998176902,3998050902,49125922544,b6,bd,e6,bb,bc,61975429026,bY,66025499388,70023550290],p [o,g,j,b,f,h,r,A,bL,bw,bi,bV,I,bF,b1,b4,hR,gN] [24,544195694712,423706549392,gi,2400,11439817080,16953729024,-124054896972,-83590510984,10769537768,g9,64961917839,gz,g0,664477770192,248109793944,eR,420141301740],p [o,j,b,f,r,ct,bx,A,bL,bw,bi,bV,I,bF,cS,eI,b4,hE] [6,151348821840,bO,be,bC,bl,134080766862,108341052432,257811925604,b6,bd,-15738260439,bb,bc,32038675686,105481098162,bY,267269736270],p [o,bj,b0,g,bt,b,f,r,ct,U,bx,bg,A,bJ,bL,bw,bi,ju] [42,13593890394,22380635130,hf,23268863448,hm,4200,29669025792,20019679890,hg,ho,hl,hn,58153626458,557424709968,18846691094,34014152046,110167823073],p [o,bj,b0,g,j,b,t,f,h,e,U,d5,bg,bS,A,bJ,gQ,bi] [8,2589312456,4262978120,148777504518,25899957199,52493465943,7160168535,800,3813272360,5651243008,23800259544,1439308400,13065623857,19555436529,-4158824502,22707477566,9330229368,6478886104],p [x,c,y,z,b2,d,t,i,h,e,jv,D,ca,l,ev,ew,jw,gK] [2,bo,bk,bp,46589900,3028850338,bT,bq,cN,bm,956654848,479642530,bn,bs,660690080,956654848,956654848,2562675202],p [W,br,bh,g,j,d,bt,b,t,f,h,r,U,dr,bM,hJ,hG,d6] [30,f4,eu,f6,4217272782,eW,f3,5705955366,4717090734,e9,dT,fl,cM,es,8623877994,734477997,en,6972439212],p [W,br,bh,g,B,b,f,ct,bG,e,ck,U,dr,fD,gO,gL,jx,cl] [1,ce,ci,72135554,21723651,dw,cj,bA,128044220,bW,78032179,bA,bX,177366681,68707258,423851385,60620206,cg],p [W,c,g,d,B,b,t,f,h,bG,e,bM,bR,I,eM,jy,hT,dt] [1,bX,g5,295762549,dA,267670059,79764811,cj,bA,bs,bW,566851384,40086766,ce,ci,ed,cg,ed],p [W,c,g,d,B,b,t,f,h,bG,e,bM,bR,jz,fM,cy,hU,dt] [1,bX,g5,295762549,dA,267670059,79764811,cj,bA,bs,bW,566851384,40086766,ed,ce,ci,cg,ed],p [W,c,g,d,B,b,t,f,h,bG,e,bM,bR,jA,fM,hV,gP,dt] [1,bX,g5,295762549,dA,267670059,79764811,cj,bA,bs,bW,566851384,40086766,ed,ce,ci,cg,ed],p [W,d,b,t,f,h,bf,e,hI,bU,dr,bR,cs,jB,jC,hW,jD,dt] [1,203923668,282517347,64917523,cj,bA,106686169,bW,101339624,49536389,bX,10392190,14847288,ce,ci,82224423,cg,64897776],p [W,c,bh,d,bt,bP,t,f,h,r,U,bM,bS,jE,A,hH,I,cl] [6,eb,db,5094458686,16518362,145247702,355186226,dc,et,166131858,ej,1890894608,937335348,872758568,-1569039556,467096503,dg,d8],p [W,c,br,bh,g,j,d,b,t,f,h,e,U,bM,bS,A,jF,jG] [10,dP,cU,cX,fj,dK,fd,f5,er,cZ,d9,dO,fm,gd,eT,dI,dU,cW],p [W,c,g,j,d,b,t,f,h,e,U,bM,bS,A,jH,I,eM,cC] [10,dP,fj,dK,fd,f5,er,cZ,d9,dO,fm,gd,eT,dI,dU,cU,cX,cW],p [W,c,br,j,d,bt,b,t,f,h,r,bM,bS,A,hY,cy,gT,b4] [10,dP,cU,dK,5138098552,761920824,339759542,10137998,cZ,d9,dO,gd,1562225580,dI,dU,cX,cW,cM],p [W,c,br,g,j,d,b,t,f,h,bG,bM,A,hY,cy,gT,eG,fF] [10,dP,cU,1562225580,dK,5138098552,1901985122,1572363578,cZ,d9,cM,gd,dI,dU,cX,cW,dO,2324146404],p [W,c,bh,g,d,B,b,f,ct,e,U,bg,A,bJ,cB,jI,I,gT] [3,91492209,9513861,38674591,2753886492,1542801507,1042304610,1412196,eh,fk,bs,383853845,945485136,326069019,979147144,-181860618,39530277,72824595],p [W,c,br,bh,d,B,b,f,ct,U,bx,bg,A,bJ,cB,eN,cl,fG] [12,365968836,158121108,38055444,5782392441,1646523725,4169218440,5648784,101491023,953485262,1561997502,2919847530,8322877996,750503216,7460734880,1391969904,291298380,fk],p [W,c,br,bh,b,f,e,bx,bg,A,bJ,cB,eN,cl,l,fI,eJ,jJ] [2,bo,bk,bp,bT,bq,bm,19313896,76907400,712779526,52739314,1533657620,213518888,bn,bs,328259866,bA,583111478],p [W,c,br,bh,g,b,f,e,bg,A,fL,cB,eN,cl,l,fJ,eL,b1] [6,eb,dg,db,4268981114,dM,dc,dX,1555151116,4204060968,11982,3434749904,640556664,d8,dW,1013750442,eh,2627348658],p [W,c,br,bh,d,B,b,f,e,bx,bg,A,cB,eN,cl,l,dE,dF] [6,eb,dg,db,gx,fX,dM,dc,dX,6462119248,gg,gA,5895509264,fW,d8,dW,gE,et],p [W,c,br,bh,g,d,b,f,e,bx,bg,A,cB,eN,cl,l,dE,dF] [6,eb,dg,db,fX,gx,dM,dc,dX,7564185480,gg,gA,5895509264,fW,d8,dW,gE,et],p [W,c,br,bh,d,B,b,f,ct,U,bx,bg,A,bJ,cB,cl,fN,hZ] [54,1646859762,711544986,171249498,43672275897,27774353689,18761482980,25419528,747440355,5259786184,1795835232,9069083364,23110233908,3764905474,21168794896,1310842710,3938018556,fk],p [W,c,br,bh,d,B,b,f,e,A,bJ,cB,cl,fN,l,fI,eK,eJ] [18,548953254,237181662,57083166,23586854544,5427612068,6253827660,8473176,2768336307,3281348100,4665489294,10304249712,436947570,1921669992,2269940733,327445292,1569725668,138417714],p [W,c,br,bh,g,b,f,e,bx,bg,A,fL,cB,cl,fN,l,fJ,eL] [6,eb,dg,db,3393198228,dM,dc,dX,1751565772,1555151116,4204060968,11982,3434749904,d8,640556664,dW,137967556,eh]]
@[reducible] def c15:List FQ.C:=[p [W,c,br,bh,d,B,b,f,e,bx,bg,A,cB,cl,fN,l,dE,dF] [6,eb,dg,db,gx,fX,dM,dc,dX,6462119248,gg,gA,5895509264,d8,fW,dW,gE,et],p [W,br,bh,g,j,d,b,t,f,h,e,U,bS,A,e5,cd,cC,jL] [10,cU,cX,fj,dK,fd,f5,er,cZ,d9,dO,fm,eT,dI,-2874625998,-304974030,cW,dU],p [W,bh,g,j,d,b,t,f,h,e,U,bS,A,e5,cd,cC,jM,I] [10,cX,fj,dK,fd,f5,er,cZ,d9,dO,fm,eT,dI,-2874625998,-304974030,cW,dU,cU],p [W,br,bh,g,d,bt,b,f,h,U,bg,A,bJ,e5,cd,cC,fO,hZ] [54,711544986,171249498,368207339,5503161904,1822305989,18761482980,25419528,747440355,5259786184,7652481148,16290680916,1615174206,11549238014,-1646859762,1310842710,2443137846,fk],p [W,br,bh,d,B,b,f,e,A,bJ,e5,cd,cC,fO,l,fI,eK,eJ] [18,237181662,57083166,23586854544,5427612068,6253827660,8473176,2768336307,3281348100,4665489294,9755296458,-548953254,436947570,1921669992,2269940733,327445292,1569725668,138417714],p [W,br,bh,g,b,f,e,bx,bg,A,fL,e5,cd,cC,fO,l,fJ,eL] [6,dg,db,3393198228,dM,dc,dX,1751565772,1555151116,4204060968,11982,3251765486,-182984418,d8,640556664,dW,137967556,eh],p [W,br,bh,d,B,b,f,e,bx,bg,A,e5,cd,cC,fO,l,dE,dF] [6,dg,db,gx,fX,dM,dc,dX,6462119248,gg,gA,5712524846,-182984418,d8,fW,dW,gE,et],p [W,br,bh,g,j,d,b,t,f,h,e,U,bS,A,gU,bw,cC,jN] [10,cU,cX,fj,dK,fd,f5,er,cZ,d9,dO,fm,eT,dI,-2772967988,101658010,cW,dU],p [W,g,j,d,b,f,h,e,U,bg,bS,A,gU,bw,cC,jO,I,eM] [6,11704394,790092978,3160397778,411219240,dc,et,166131858,dx,er,836694990,-1074318372,-1379185708,bo,d8,239183211,dg,db],p [W,br,bh,g,d,b,f,ct,e,U,bx,bg,A,bJ,gU,bw,cC,jP] [3,39530277,9513861,1581476098,2753886492,1042304610,1412196,eh,fk,bs,1542801507,383853845,945485136,326069019,918152338,bX,72824595,181860618],p [W,br,bh,g,j,d,bt,b,f,h,e,U,dr,bg,bS,A,jR,cC] [2,bk,bp,30477377,183636589,415644030,79727737,455984028,bq,cN,dV,168143758,6149232,162524883,119442856,120260298,54845574,bn]]
@[reducible] def c16:List FQ.C:=[p [o,c,g,d,bt,b,t,f,h,r,U,bH,bR,cs,I,bF,jS,hL,du] [12,da,gf,gq,gv,fV,go,1200,fc,ep,dS,hb,gk,gp,cY,df,cn,d2,cn],p [o,c,g,d,bt,b,t,f,h,r,U,bH,bR,cs,jT,fE,cy,hM,du] [12,da,gf,gq,gv,fV,go,1200,fc,ep,dS,hb,gk,gp,cn,cY,df,d2,cn],p [o,c,g,d,bt,b,t,f,h,r,U,bH,bR,cs,jU,fE,hN,dq,du] [12,da,gf,gq,gv,fV,go,1200,fc,ep,dS,hb,gk,gp,cn,cY,df,d2,cn],p [o,g,d,bt,b,t,f,h,r,U,d5,bR,cs,bF,jV,jW,hP,jX,du] [12,gf,gq,gv,fV,go,1200,fc,ep,dS,da,gk,gp,3704699511,cY,2689767669,131208284724,d2,cn],p [o,g,j,b,f,h,jY,A,bL,bw,bi,bV,I,bF,b1,b4,d4,jZ,gS] [6,cG,fT,bO,be,bl,d1,d1,hh,b6,bd,e6,bb,bc,g7,dy,bC,d1,hj],p [o,g,d,t,f,h,i0,bg,bL,bw,bi,bV,I,bF,b4,d4,i1,h0,dY] [12,237232860360,8301214920,85135025004,1200,fc,104594960988,34864986996,-57200306504,fa,d2,-4309659453,cY,df,ha,ep,104594960988,107361872628,63011736300],p [o,g,j,b,f,h,i0,A,bL,bw,bi,bV,I,bF,b1,b4,d4,i1,gN] [24,544195694712,423706549392,gi,2400,11439817080,eR,-124054896972,-83590510984,10769537768,g9,64961917839,gz,g0,664477770192,214202335896,16953729024,eR,420141301740],p [W,c,g,j,d,bt,b,t,f,h,r,U,bM,cs,I,eM,l0,hT,du] [30,es,f6,g1,eW,f3,gC,g8,e9,dT,fl,cM,7708955904,gh,f4,eu,dL,en,dL],p [W,c,g,j,d,bt,b,t,f,h,r,U,bM,cs,l1,fM,cy,hU,du] [30,es,f6,g1,eW,f3,gC,g8,e9,dT,fl,cM,7708955904,gh,dL,f4,eu,en,dL],p [W,c,g,j,d,bt,b,t,f,h,r,U,bM,cs,l2,fM,hV,gP,du] [30,es,f6,g1,eW,f3,gC,g8,e9,dT,fl,cM,7708955904,gh,dL,f4,eu,en,dL],p [W,g,j,d,bt,b,t,f,h,r,U,dr,cs,I,eM,l3,hW,l4,du] [30,f6,g1,eW,f3,gC,g8,e9,dT,fl,cM,es,gh,108684867,eu,286617903,8623877994,en,dL]]
end _F551_0
private theorem _k0:FQ.allOk 1 _F551_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F551_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F551_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F551_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F551_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F551_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F551_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F551_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 15 _F551_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 16 _F551_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 16 _F551_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 16 _F551_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _F551_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 17 _F551_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 17 _F551_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 17 _F551_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 18 _F551_0.c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71PX143plainx0q3:Rules53 .p 128 ⟨30000003000,17654439558,-27686573758,6678901266,15995940347,-22674825613,-5658032266,0,1346192221,5000,476659045,706405376,-7752431604,100,323664057,532872265,809860763⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x0:=h.pay.pole.1;have x2:=h.pay.floor;have x3:=h.pay.pos;have x4:=h.q.he.1;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have x9:=h.q.hL;have u0:=h.q.hi;have u1:=h.q.hr;have u3:=h.q.hX;have u5:=h.limit;have u6:=h.cz;have u7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q4,q3,y4,w1⟩|⟨q4,q3,y4,w1,w6⟩|⟨q4,q3⟩|⟨q4,q3,y4⟩|⟨q4,q3⟩|⟨q4,q3,y4⟩|⟨q4,q3,y4⟩|⟨q4,q3⟩
  ·exact FQ.g15 _k8 0 x8 x6 h.q.hs u7 u6 x3 x0 re ue ezr erz q4 q3 y4 w1
  ·exact FQ.g15 _k8 1 x8 x6 h.q.hs u7 x3 x0 re ue ezr erz q4 q3 y4 w1 w6
  ·rcases h.fix with q0|⟨q0,q8,y1⟩
   ·rcases h.zeros60 with ⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩
    ·exact False.elim (FQ.f1 _k0 0 q0 q1)
    ·exact FQ.g16 _k9 0 x8 x9 u3 x6 x7 u1 u7 u6 u5 ut rb ez q4 q3 q0 q9
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,y3⟩|q2|q2|q2
     ·exact False.elim (FQ.f1 _k0 0 q0 q2)
     ·exact False.elim (FQ.f3 _k2 0 q9 q2)
     ·exact FQ.g16 _k9 1 x8 x9 u3 x6 u1 u7 u6 ut ez erz q4 q3 q0 y8 y0 q2
     ·exact FQ.g16 _k9 2 x8 x9 u3 x4 x6 u1 u7 u6 u5 ut ez erz q4 q3 q0 q2
     ·exact FQ.g16 _k9 3 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q0 y3
     ·exact FQ.g16 _k9 4 x8 x9 u3 x4 x6 x7 u1 u7 u6 ut erz q4 q3 q0 y8 q2
     ·exact FQ.g16 _k9 5 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q0 q2
     ·exact FQ.g16 _k9 6 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q0 q2
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,y3⟩|q2|q2|q2
     ·exact False.elim (FQ.f1 _k0 0 q0 q2)
     ·exact False.elim (FQ.f3 _k2 0 q9 q2)
     ·exact FQ.g16 _k9 7 x8 x9 u3 u0 x6 u1 u7 u6 x0 un ezr erz q4 q3 y0 q2
     ·exact FQ.g16 _k9 2 x8 x9 u3 x4 x6 u1 u7 u6 u5 ut ez erz q4 q3 q0 q2
     ·exact FQ.g16 _k9 8 x8 x9 u3 x4 x6 x7 u7 u6 u5 x0 un ezr erz q4 q3 q2
     ·exact FQ.g16 _k9 9 x8 x9 u3 x4 x6 x7 u7 u6 x0 un ezr erz q4 q3 y0 q2
     ·exact FQ.g16 _k9 10 x8 x9 u3 x4 x6 x7 u7 u6 u5 x0 un ezr erz q4 q3 q2
     ·exact FQ.g16 _k9 6 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q0 q2
    ·exact FQ.g16 _k9 11 x8 x9 u3 x6 x7 u1 u7 u6 ut ez erz q4 q3 q0 y8 y0
    ·rcases h.vCases with q2|⟨q2,y3,t2,t1,t9,t8⟩
     ·rcases h.noGPay with q5|⟨q5,y9⟩|q5
      ·exact False.elim (FQ.f8 _k6 0 x4 x6 x7 h.b0 h.so az hz.hw q4 q5)
      ·exact False.elim (FQ.f1 _k0 0 q0 q5)
      ·rcases h.alignedZero73 q1 q9 with ⟨q7,alignedPay⟩|⟨⟨q7,t4⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
       ·rcases alignedPay with y2|y2
        ·exact FQ.g16 _k9 12 x8 x9 u3 u1 u7 u6 re ut erz q4 q3 q0 y0 q2 q7 y2
        ·exact FQ.g16 _k9 13 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q0 y2
       ·rcases alignedPay with y2|⟨y2,t7⟩
        ·exact FQ.g16 _k9 14 x8 x9 u3 u1 u7 u6 re ut erz q4 q3 q0 q2 q7 t4 y2
        ·exact FQ.g16 _k9 15 x8 x9 u3 u1 u7 u6 u5 ut ez erz q4 q3 q0 q2 y2 t7
       ·exact FQ.g16 _k9 16 x8 x9 u3 u1 u7 u6 ut ez erz hz.hw q4 q3 q0 y0 q2 q7
       ·rcases alignedPay with y2|y2
        ·exact FQ.g16 _k9 17 x8 x9 u3 u1 u7 u6 re ut erz q4 q3 q0 y0 q2 q7 y2
        ·exact FQ.g16 _k9 18 x8 x9 u3 u1 u7 u6 u5 ut ez erz hz.hw q4 q3 q0 q2 y2
       ·rcases alignedPay with y2|y2
        ·exact FQ.g16 _k9 19 x8 x9 u3 u1 u7 u6 re ut erz q4 q3 q0 y0 q2 q7 y2
        ·exact FQ.g16 _k9 20 x8 x9 u3 u1 u7 u6 u5 ut ez erz hz.hw q4 q3 q0 q2 y2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact FQ.g16 _k9 21 x8 x9 u3 u0 u7 u6 x0 rb q4 q3 y0 q2 y3 t8 ve vr
    ·rcases h.alignedZero73 q1 q9 with ⟨q2,alignedPay⟩|⟨⟨q2,y3⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
     ·rcases alignedPay with q5|q5
      ·exact FQ.g16 _k9 22 x8 x9 u3 u1 u7 u6 re ut ezr erz q4 q3 q0 y0 q2 q5
      ·exact FQ.g16 _k9 2 x8 x9 u3 x4 x6 u1 u7 u6 u5 ut ez erz q4 q3 q0 q5
     ·rcases alignedPay with q5|⟨q5,y9⟩
      ·exact FQ.g16 _k9 23 x8 x9 u3 u1 u7 u6 x0 re un ezr erz q4 q3 y0 y3 q5
      ·exact FQ.g16 _k9 24 x8 x9 u3 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q0 q5 y9
     ·exact FQ.g16 _k9 25 x8 x9 u3 x6 x7 u1 u7 u6 ut erz hz.hw q4 q3 q0 y0 q2
     ·rcases alignedPay with q5|q5
      ·exact FQ.g16 _k9 26 x8 x9 u3 u1 u7 u6 x0 re un ezr erz q4 q3 y0 q2 q5
      ·exact FQ.g16 _k9 27 x8 x9 u3 x6 x7 u1 u7 u6 u5 ut erz hz.hw q4 q3 q0 q5
     ·rcases alignedPay with q5|q5
      ·exact FQ.g16 _k9 28 x8 x9 u3 u1 u7 u6 x0 re un ezr erz q4 q3 y0 q2 q5
      ·exact FQ.g16 _k9 6 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q0 q5
   ·rcases h.cash67 with q1|⟨q1,q9⟩
    ·exact False.elim (FQ.f1 _k0 1 q0 q1)
    ·exact FQ.g16 _k9 29 x8 x9 u3 x4 x6 x7 u1 u7 u6 x2 av ezr erz q4 q3 q9
  ·exact FQ.g16 _k9 30 x8 x9 u3 x4 x6 u1 u7 x2 av rb ez ezr erz q4 q3 y4
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·exact False.elim (FQ.f8 _k6 1 x4 x6 x7 h.b0 h.so az hz.hw q4 q0)
   ·rcases h.cash67 with q1|⟨q1,q9⟩
    ·exact False.elim (FQ.f1 _k0 1 q0 q1)
    ·exact FQ.g16 _k9 31 x8 x9 u3 x6 u1 h.q.ha u7 u6 x2 ez ezr erz hz.hw q4 q3 q9
   ·rcases h.zeros60 with ⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩
    ·exact FQ.g16 _k10 0 x8 x9 u3 x4 x6 u7 u6 av ez ezr erz az q4 q3 q0 q9
    ·exact FQ.g16 _k10 1 x8 x9 u3 x6 x7 u7 u6 u5 x0 un ez ezr q4 q3 q0 q9
    ·exact FQ.g16 _k10 2 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 y0
    ·exact FQ.g16 _k10 3 x8 x9 u3 x6 x7 u7 u6 u5 x0 un ez ezr erz q4 q3 y0
    ·exact FQ.g16 _k10 4 x8 x9 u3 x6 x7 u1 u7 u6 ut ez erz q4 q3 q1 y8 y0
    ·exact FQ.g16 _k10 5 x8 x9 u3 u0 u7 u6 u5 x0 un uv ez ezr q4 q3 q0 y0
    ·exact FQ.g16 _k10 6 x8 x9 u3 h.q.he.2 x6 u7 u6 u5 x0 un ez ezr erz q4 q3 y0
  ·exact FQ.g15 _k8 2 x8 x9 h.q.he.2 u0 u7 u6 x3 ut uk ez kz kwz q4 q3 y4
  ·exact FQ.g15 _k8 3 x8 x9 u3 h.q.he.2 u0 u7 x3 ut uk ez kz kwz q4 q3 y4
  ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
   ·exact False.elim (FQ.f6 _k4 0 x6 ez kwz q4 q0)
   ·exact FQ.g15 _k8 4 x8 x9 u3 u0 u7 h.so u6 x3 ut uv uk ez kz q3 q0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x0:=h.pay.pole.1;have x3:=h.pay.pos;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x8:=h.q.hc;have x9:=h.q.hL;have u0:=h.q.hi;have u2:=h.q.ha;have u3:=h.q.hX;have u6:=h.cz;have u7:=h.bi;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q4,q3⟩|⟨q4,q3,y4⟩|⟨q4,q3,y4⟩|⟨q4,q3⟩
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k10 7 x9 u3 x5 u0 h.q.hv.2 u7 u9 u6 x3 x0 uv uk cm hg q3 q0
   ·exact FQ.g17 _k13 0 x9 u3 x5 u0 x6 u2 u7 u9 u6 x3 x0 av cm hg q4 q3 q0
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k10 8 x9 u3 x5 h.q.hv.2 u7 u9 u6 x3 um ut uv cm hg q3 y4 q0
   ·exact FQ.g17 _k13 1 x9 u3 x5 u0 x6 u2 u7 u9 u6 x3 x0 av cm hg q3 y4 q0
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k10 9 u3 x5 h.q.hv.2 u7 u9 u6 x3 um ut uv cm hg q4 q3 y4 q0
   ·rcases h.vCases with q1|⟨q1,q9,y8,y0,w3,t6⟩
    ·rcases h.bucket hg with q2|⟨q2,y3⟩|⟨q2,y3⟩|⟨q2,y3⟩
     ·rcases h.uCases with q5|⟨q5,y9,w0,w4,m6⟩
      ·rcases step53 k (64) with q7|q7
       ·rcases step53 b (0) with y2|y2
        ·exact FQ.g16 _k10 10 x8 u3 u0 u6 x3 x0 ef her q4 q3 y4 q1 q2 q5 q7 y2
        ·exact FQ.g16 _k10 11 x8 u3 x5 u7 u6 x3 x0 her hw q4 q3 y4 q1 q2 q5 y2
       ·exact FQ.g16 _k10 12 x8 u3 x5 u0 u7 u6 x3 x0 her q4 q3 y4 q1 q2 q5 q7
      ·rcases splitGap53 h.q.hp (by decide) (64) with q7|q7
       ·exact False.elim (FQ.f5 _k3 0 x5 hg hw q0 w0 q7)
       ·exact FQ.g16 _k10 13 x8 u3 x5 u0 u7 u6 x3 um ef q4 q3 y4 q1 q2 y9 q7
     ·exact FQ.g17 _k13 2 u3 x5 u0 x6 u2 u7 u9 u6 x3 x0 av q4 q3 y4 q0 q2 y3
     ·exact FQ.g17 _k13 3 u3 x5 u0 x6 u2 u7 u9 u6 x3 x0 av q4 q3 y4 q0 q2 y3
     ·exact FQ.g17 _k13 4 u3 x5 u0 x6 u2 u7 u9 u6 x3 x0 av q4 q3 y4 q0 q2 y3
    ·rcases step53 r (129) with q2|q2
     ·exact False.elim (FQ.f5 _k3 1 hg q4 q0 q9 y0 q2)
     ·rcases h.bucket hg with q5|⟨q5,y9⟩|⟨q5,y9⟩|⟨q5,y9⟩
      ·rcases splitGap53 h.q.hp (by decide) (64) with q7|q7
       ·exact False.elim (FQ.f2 _k1 0 x5 q2 q7)
       ·exact FQ.g16 _k10 14 x8 u3 x5 u0 u7 u9 u6 x3 x0 q4 q3 y4 q1 t6 q5 q7
      ·exact FQ.g17 _k13 5 u3 x5 u0 u7 u9 u6 x3 x0 q4 q3 y4 q0 q1 q9 t6 q5 y9
      ·exact FQ.g17 _k13 6 u3 x5 u0 u7 u9 u6 x3 x0 q4 q3 y4 q0 q1 q9 t6 q5 y9
      ·exact FQ.g17 _k13 7 u3 x5 u0 u7 u9 u6 x3 x0 q4 q3 y4 q0 q1 q9 t6 q5 y9
  ·exact FQ.g17 _k13 8 x9 u3 x5 u0 u7 u6 x0 h.pay.floor uv av cm ie gr her hw q4 q3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x0:=h.pay.pole.1;have x3:=h.pay.pos;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have u6:=h.cz;have u7:=h.bi;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k16 0 x8 x5 x6 h.q.ha u7 u9 u6 x3 x0 av hg hk hs hL hX wax0 wax1 q0
    ·exact FQ.g17 _k13 9 x8 x5 x7 u7 u9 u6 x3 um ut uv hg hk hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k16 1 x8 x5 x6 h.q.ha u7 u9 u6 x3 x0 av hg hk hs wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k13 10 x8 x5 x7 u7 u9 u6 x3 um ut uv hg hk wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k16 2 x8 x5 x6 h.q.ha u7 u9 u6 x3 x0 av hg hk hs wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k13 11 x8 x5 x7 u7 u9 u6 x3 um ut uv hg hk wax0 wax1 wax2 wax3 q0
   ·rcases h.vCases with q0|⟨q0,q8,y1,y6,t5,m0⟩
    ·rcases step53 k (0) with q1|q1
     ·rcases h.uCases with q2|⟨q2,y3,t2,t1,t9⟩
      ·rcases step53 b (0) with q5|q5
       ·rcases step53 i (0) with q7|q7
        ·exact FQ.g16 _k10 15 x8 x6 u9 u6 x3 x0 un ue hk q6 wax0 wax1 wax2 q1 q5 q7
        ·exact FQ.g16 _k10 16 x8 x5 u9 u6 x3 x0 re hs q6 wax0 wax1 wax2 q0 q2 q5 q7
       ·exact FQ.g16 _k10 17 x8 x5 u7 u9 u6 x3 x0 re hk q6 wax0 wax1 wax2 q0 q2 q5
      ·rcases h.cash67 with q5|⟨q5,y9⟩
       ·exact False.elim (FQ.f1 _k0 1 y3 q5)
       ·exact FQ.g17 _k13 12 x8 x5 x7 u7 u6 x3 uk hk q6 wax0 wax1 wax2 q0 q2 t2 t1 y9
     ·exact FQ.g16 _k10 18 x8 x5 h.q.hi u7 u6 x3 x0 ue hk q6 wax0 wax1 wax2 q0 q1
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exact False.elim (FQ.f2 _k1 1 x5 vr q1)
     ·exact FQ.g16 _k10 19 x8 x5 h.q.hi u7 u9 u6 x3 x0 hs q6 wax0 wax1 wax2 q0 m0 q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g18 _k16 3 x5 x6 h.q.ha u7 u9 u6 x3 x0 av cm hk hs hX lmu xmu q6 y q0
   ·exact FQ.g17 _k13 13 x5 u7 u9 u6 x3 ut uv ue cm ie hk rv lmu xmu q6 y q0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x0:=h.pay.pole.1;have x2:=h.pay.floor;have x3:=h.pay.pos;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have x9:=h.q.hL;have u0:=h.q.hi;have u2:=h.q.ha;have u3:=h.q.hX;have u6:=h.cz;have u7:=h.bi;have u8:=h.b0;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,y5⟩|⟨q6,y5⟩|⟨q6,y5⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k6 2 x6 x7 u2 u8 u9 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k6 3 x6 x7 u2 u8 u9 hg hw high.eq wax0)
   ·rcases h.uCases with q0|⟨q0,q8,y1,y6,t5⟩
    ·rcases step53 r (127) with q1|q1
     ·exact False.elim (FQ.f8 _k6 4 x6 x7 u2 u8 u9 hg high.eq wax0 q1)
     ·rcases splitGap53 h.q.hp (by decide) (63) with q2|q2
      ·exact False.elim (FQ.f2 _k1 2 x5 q1 q2)
      ·exact False.elim (FQ.f7 _k5 0 x6 x7 u8 u9 ie hw wax0 q2)
    ·exact False.elim (FQ.f8 _k6 5 x6 x7 u8 u9 hg hw high.eq wax0 y1)
   ·exact FQ.g17 _k13 14 x8 x9 u3 x5 u0 x6 u8 u9 u6 x3 ut av hg la high.eq wax0 wax1
   ·rcases h.uCases with q0|⟨q0,q8,y1,y6,t5⟩
    ·rcases step53 r (102) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (50) with q2|q2
      ·exact False.elim (FQ.f9 _k7 0 x5 x6 x7 u2 u8 u9 hg high.eq wax0 q2)
      ·exact False.elim (FQ.f9 _k7 1 x6 u2 u8 u9 hg ie high.eq wax0 q1 q2)
     ·rcases h.vCases with q2|⟨q2,y3,t2,t1,t9,t8⟩
      ·exact FQ.g16 _k10 20 x8 x5 u0 u7 u9 u6 x3 x0 q6 wax0 wax1 wax2 wax3 q0 q1 q2
      ·exact FQ.g17 _k13 15 x8 x5 u0 u7 u9 u6 x3 x0 hg high.eq wax0 wax1 wax2 wax3 q0 q2 y3
    ·exact FQ.g17 _k13 16 x8 x5 u0 x6 u7 u9 u6 x3 um hg high.eq wax0 wax1 wax2 wax3 q8 y1
   ·rcases h.uCases with q0|⟨q0,q8,y1,y6,t5⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with q1|q1
     ·exact FQ.g17 _k13 17 x8 x9 x5 x6 u2 u8 u6 x3 x0 hg la high.eq wax0 wax1 wax2 q0 q1
     ·exact FQ.g17 _k13 18 x8 x9 x5 u0 u7 u6 x3 x0 uv hg la high.eq wax0 wax1 wax2 q0 q1
    ·exact FQ.g17 _k13 19 x8 x9 x5 u0 x6 u7 u9 u6 x3 um hg high.eq wax0 wax1 wax2 q8 y1
   ·exact FQ.g17 _k13 20 x8 u3 x5 u2 u7 u6 x0 x2 av ie lm high.eq high.w2 q6 wax0 wax1 wax2
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,y1,y6⟩|⟨q0,q8,y1,y6⟩|⟨q0,q8,y1,y6,t5⟩|⟨q0,q8,y1,y6,t5⟩
     ·rcases h.cash67 with q1|⟨q1,q9⟩
      ·exact False.elim (FQ.f1 _k0 1 q0 q1)
      ·rcases h.vCases with q2|⟨q2,y3,t2,t1,t9,t8⟩
       ·rcases splitGap53 h.modT (by decide) (110) with q5|q5
        ·exact FQ.g17 _k13 21 x8 x9 u3 x5 x7 u7 u6 av lm high.eq high.w2 q6 wax0 wax1 q9 q2 q5
        ·exact FQ.g17 _k13 22 x8 x9 u3 x5 x6 x7 u7 u6 x2 av lm high.eq high.w2 q6 wax0 wax1 q5
       ·exact False.elim (FQ.f1 _k0 1 q0 t9)
     ·rcases step53 p (1013) with q1|q1
      ·exact FQ.g17 _k13 23 x8 x9 u3 x5 x6 x7 u7 u6 ut high.eq q6 wax0 wax1 q0 q8 y6 q1
      ·exact FQ.g17 _k13 24 x8 x9 u3 x5 x6 u2 u7 u6 ut high.eq high.w2 q6 wax0 wax1 q0 y1 q1
     ·rcases h.vCases with q1|⟨q1,q9,y8,y0,w3,t6⟩
      ·exact FQ.g17 _k13 25 x8 x9 u3 x5 u2 u7 u6 ut lm high.eq q6 wax0 wax1 q0 q8 y6 q1
      ·exact False.elim (FQ.f6 _k4 1 x5 u0 high.w2 y1 q1 q9)
     ·exact FQ.g17 _k13 26 x8 x9 u3 x6 x7 u7 u6 ut ie lm high.eq q6 wax0 wax1 q0 q8 y6
     ·exact FQ.g17 _k13 27 x8 x9 u3 x5 x6 u7 u6 ut ie lm high.eq q6 wax0 wax1 q0 q8 y6
    ·exact FQ.g17 _k13 28 x8 x9 u3 x5 u2 u7 u6 x0 x2 av ie lm high.eq high.w2 q6 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q6 with q0|⟨q0,q8⟩|q0
   ·exact FQ.g17 _k13 29 x9 u3 x5 u0 x6 u8 u9 u6 x3 ut av la high.eq q6 y5 y q0
   ·exact FQ.g17 _k13 30 u3 x5 u0 x6 u8 u9 u6 x3 ut av la high.eq q6 y5 y q0 q8
   ·rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0,w3⟩|⟨q1,q9,y8,y0,w3⟩
    ·rcases h.cash67 with q2|⟨q2,y3⟩
     ·exact False.elim (FQ.f1 _k0 1 q1 q2)
     ·exact FQ.g17 _k13 31 x9 u3 x5 u7 u6 x2 uv av ie lm high.eq high.w2 q6 y5 y q0 y3
    ·exact FQ.g17 _k14 0 x9 u3 x5 x6 x7 u7 u6 ut high.eq high.w2 q6 y5 y q0 q1 y8 y0
    ·exact FQ.g17 _k14 1 x9 u3 x5 u7 u6 ut ie lm high.eq high.w2 high.w5 q6 y5 y q0 q1 y0
    ·exact FQ.g17 _k14 2 x9 u3 x6 x7 u7 u6 ut ie lm high.eq q6 y5 y q0 q1 q9 y0
    ·exact FQ.g17 _k14 2 x9 u3 x6 x7 u7 u6 ut ie lm high.eq q6 y5 y q0 q1 q9 y0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q6 with q0|⟨q0,q8,y1⟩|q0
   ·exact FQ.g17 _k14 3 x9 u3 x5 u0 x6 u8 u9 u6 x3 ut av la high.eq q6 y5 y q0
   ·rcases h.vCases with q1|⟨q1,q9,y8,y0,w3,t6⟩
    ·rcases h.uCases with q2|⟨q2,y3,t2,t1,t9⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with q5|q5
      ·exact False.elim (FQ.f6 _k4 2 x5 x6 x7 u2 lm q6 q5)
      ·rcases h.highCash64 high with ⟨q7,t4⟩|q7|⟨q7,t4,m1,m2⟩|⟨q7,t4,m1,m2⟩
       ·rcases splitGap53 h.modT (by decide) (0) with y2|y2
        ·exact False.elim (FQ.f2 _k1 3 q2 q7 y2)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with t0|t0
         ·rcases step53 r (256) with t3|t3
          ·exact FQ.g16 _k10 21 u0 x6 u7 u6 x3 high.w2 q6 y5 y q0 q8 y1 q2 q5 y2 t3
          ·exact FQ.g18 _k16 4 x5 u0 u7 u6 x3 ay high.eq q6 y5 y q0 q8 y1 q1 q2 y2 t0 t3
         ·rcases step53 k (256) with t3|t3
          ·rcases step53 b (0) with w7|w7
           ·exact FQ.g18 _k16 5 x5 x6 u9 u6 x3 ya lm q6 y5 y q0 q8 y1 q2 y2 t0 t3 w7
           ·exact FQ.g16 _k10 22 x5 u7 u9 u6 x3 q6 y5 y q0 q8 y1 q1 q2 q5 y2 w7
          ·exact FQ.g18 _k16 6 x5 u0 u7 u6 x3 ya high.eq q6 y5 y q0 q8 y1 q1 q2 y2 t0 t3
       ·rcases h.mains60 high with ⟨y2,t7⟩|⟨y2,t7,w8,w9⟩|⟨y2,t7,w8,w9⟩|⟨y2,t7,w8,w9,m3⟩|⟨y2,t7,w8,w9,m3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with t0|t0
         ·exact False.elim (FQ.f2 _k1 3 q2 y2 t0)
         ·rcases step53 r (256) with t3|t3
          ·exact FQ.g16 _k10 21 u0 x6 u7 u6 x3 high.w2 q6 y5 y q0 q8 y1 q2 q5 t0 t3
          ·exact FQ.g17 _k14 4 x5 u0 u7 u6 x3 high.eq q6 y5 y q0 q8 y1 q1 q2 q7 t0 t3
        ·rcases step53 r (256) with t0|t0
         ·exact FQ.g16 _k10 23 u0 x6 u7 u6 x3 x0 high.w2 q6 y5 y q0 q8 y1 q2 q5 t0
         ·exact FQ.g17 _k14 5 x5 u0 u7 u6 x3 x0 high.eq q6 y5 y q0 q8 y1 q1 q2 q7 t0
        ·rcases step53 k (256) with t0|t0
         ·exact False.elim (FQ.f9 _k7 2 x6 u8 u9 high.eq q6 q0 q5 q7 t7 t0)
         ·exact FQ.g16 _k10 24 x5 u0 u7 u6 x3 x0 q6 y5 y q0 q8 y1 q1 q2 q5 t0
        ·exact False.elim (FQ.f7 _k5 1 x6 ie lm high.eq q7 t7)
        ·exact False.elim (FQ.f7 _k5 1 x6 ie lm high.eq q7 t7)
       ·exact FQ.g17 _k14 6 x7 u7 u6 x3 x0 ie high.eq q6 y5 y q0 q8 y1 q1 q2 t4 m1
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y2|y2
        ·exact False.elim (FQ.f2 _k1 4 ay t4 y2)
        ·rcases step53 k (256) with t0|t0
         ·rcases step53 b (0) with t3|t3
          ·rcases step53 i (0) with w7|w7
           ·exact False.elim (FQ.f8 _k6 6 x6 u8 u9 high.eq q6 q0 t4 t0 w7)
           ·exact FQ.g16 _k10 25 x5 u9 u6 x3 x0 q6 y5 y q0 q8 y1 q1 q2 q5 t3 w7
          ·exact FQ.g16 _k10 26 x5 u7 u9 u6 x3 x0 q6 y5 y q0 q8 y1 q1 q2 q5 t3
         ·exact FQ.g17 _k14 7 x5 u0 u7 u6 x3 x0 high.eq q6 y5 y q0 q8 y1 q1 q2 t4 t0
     ·rcases splitGap53 h.q.hp (by decide) (128) with q5|q5
      ·exact False.elim (FQ.f6 _k4 3 x5 x6 x7 lm q6 t2 q5)
      ·exact FQ.g16 _k10 27 x5 u0 u7 u9 u6 x3 um q6 y5 y q0 q8 y1 q1 y3 q5
    ·rcases splitGap53 h.q.hp (by decide) (128) with q2|q2
     ·exact False.elim (FQ.f7 _k5 2 x5 x7 high.eq high.w2 q6 q1 q9 q2)
     ·exact FQ.g17 _k14 8 u0 u7 u6 x0 x2 ie high.eq q6 y5 y q0 q8 y1 q1 q9 t6 q2
   ·exact FQ.g17 _k14 9 x9 u3 x5 u2 u7 u6 x0 x2 av ie lm high.eq high.w2 q6 y5 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k14 10 x9 u3 x5 u0 u7 u9 u6 x3 ut av cm lm la high.eq high.w2 y5 y
theorem pay71PX213plainx0q3:Rules53 .p 64 ⟨802483345,455048475,-115135576,119442856,427444500,-546871355,-119851577,0,30497403,390648797,15379746,27688643,-207864084,470732,13176759,3171287,24274865⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x0:=h.pay.pole.1;have x2:=h.pay.floor;have x3:=h.pay.pos;have x4:=h.q.he.1;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have x9:=h.q.hL;have u0:=h.q.hi;have u1:=h.q.hr;have u3:=h.q.hX;have u5:=h.limit;have u6:=h.cz;have u7:=h.bi;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q4,q3,y4,w1⟩|⟨q4,q3,y4,w1,w6⟩|⟨q4,q3⟩|⟨q4,q3,y4⟩|⟨q4,q3⟩|⟨q4,q3,y4⟩|⟨q4,q3,y4⟩|⟨q4,q3⟩
  ·exact FQ.g15 _k8 5 x8 x6 u1 u7 u6 x3 x0 re ue ezr erz q4 q3 y4 w1
  ·exact FQ.g15 _k8 6 x8 x6 u1 u7 x3 x0 re ue ezr erz q4 q3 y4 w1 w6
  ·rcases h.fix with q0|⟨q0,q8,y1⟩
   ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
    ·exact FQ.g16 _k10 28 x8 x9 u3 x4 x6 u7 u6 x3 ut ez erz az q4 q3 q0 q1
    ·exact False.elim (FQ.f1 _k0 0 q0 q1)
    ·rcases h.zeros60 with ⟨q2,y3⟩|⟨q2,y3⟩|⟨q2,y3,t2,t1⟩|⟨q2,y3,t2,t1⟩|⟨q2,y3,t2,t1⟩|⟨q2,y3,t2,t1⟩|⟨q2,y3,t2,t1⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q2)
     ·exact FQ.g16 _k10 29 x8 x9 u3 x6 u1 u7 u6 u5 re ut ez q4 q3 q0 q1 y3
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k0 0 q0 q5)
      ·exact False.elim (FQ.f3 _k2 0 y3 q5)
      ·exact FQ.g16 _k10 30 x8 x9 u3 x4 x6 x7 u1 u7 u6 ut erz q4 q3 q0 t1 q5
      ·exact FQ.g16 _k10 31 x8 x9 u3 x4 x6 u7 u6 u5 x2 ut ez erz q4 q3 q0 q5
      ·exact FQ.g16 _k11 0 x8 x9 u3 x6 x7 u1 u7 u6 u5 re ut erz q4 q3 q0 q5
      ·exact FQ.g16 _k11 1 x8 x9 u3 x4 x6 x7 u1 u7 u6 ut erz q4 q3 q0 t2 q5
      ·exact FQ.g16 _k11 2 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q0 q5
      ·exact FQ.g16 _k11 3 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q0 q5
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k0 0 q0 q5)
      ·exact False.elim (FQ.f3 _k2 0 y3 q5)
      ·exact FQ.g16 _k11 4 x8 x9 u3 x6 u1 u7 u6 re ut ue erz q4 q3 q0 t1 q5
      ·exact FQ.g16 _k11 5 x8 x9 u3 x4 x6 u7 u6 u5 ut ez hz.hw q4 q3 q0 t1 q5
      ·exact FQ.g16 _k11 6 x8 x9 u3 x4 x6 u1 u7 u6 u5 ut ez erz q4 q3 q0 y9
      ·exact FQ.g16 _k11 7 x8 x9 u3 x4 x6 u1 u7 u6 ut ez erz q4 q3 q0 t1 q5
      ·exact FQ.g16 _k11 8 x8 x9 u3 x4 x6 u1 u7 u6 u5 ut ez erz q4 q3 q0 q5
      ·exact FQ.g16 _k11 9 x8 x9 u3 x4 x6 u1 u7 u6 u5 ut ez erz q4 q3 q0 q5
     ·exact FQ.g16 _k11 10 x8 x9 u3 x4 x6 u1 u7 u6 ut ez erz q4 q3 q0 t2 t1
     ·rcases h.neg hz with q5|⟨q5,y9⟩
      ·rcases h.alignedZero73 q2 y3 with ⟨q7,alignedPay⟩|⟨⟨q7,t4⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
       ·rcases alignedPay with y2|y2
        ·exact FQ.g16 _k11 11 x8 x9 u3 x6 u1 u7 u6 re ut erz q4 q3 q0 t1 q7 y2
        ·exact FQ.g16 _k11 12 x8 x9 u3 x4 x6 x7 u7 u6 u5 ut erz q4 q3 q0 t1 y2
       ·rcases alignedPay with y2|⟨y2,t7⟩
        ·exact FQ.g16 _k11 13 x8 x9 u3 x6 u1 u7 u6 re ut erz q4 q3 q0 t1 t4 y2
        ·exact FQ.g16 _k11 14 x8 x9 u3 x6 u1 u7 u6 u5 ut ez erz q4 q3 q0 y2 t7
       ·exact FQ.g16 _k11 15 x8 x9 u3 x4 x6 u1 u7 u6 ut ez erz q4 q3 q0 t1 q7
       ·rcases alignedPay with y2|y2
        ·exact FQ.g16 _k11 16 x8 x9 u3 x6 u1 u7 u6 re ut erz q4 q3 q0 t1 q7 y2
        ·exact FQ.g16 _k11 8 x8 x9 u3 x4 x6 u1 u7 u6 u5 ut ez erz q4 q3 q0 y2
       ·rcases alignedPay with y2|y2
        ·exact FQ.g16 _k11 17 x8 x9 u3 x6 u1 u7 u6 re ut erz q4 q3 q0 t1 q7 y2
        ·exact FQ.g16 _k11 9 x8 x9 u3 x4 x6 u1 u7 u6 u5 ut ez erz q4 q3 q0 y2
      ·rcases h.zero67 with q7|q7|q7|⟨q7,t4⟩|q7|q7|q7
       ·exact False.elim (FQ.f1 _k0 0 q0 q7)
       ·exact False.elim (FQ.f3 _k2 0 y3 q7)
       ·exact FQ.g16 _k11 18 x8 x9 u3 u0 x6 u1 u7 u6 u5 x0 un ezr q4 q3 q5 q7
       ·exact FQ.g16 _k11 19 x8 x9 u3 x6 u1 u7 u6 u5 x0 un ue ezr q4 q3 q5 t4
       ·exact FQ.g16 _k11 20 x8 x9 u3 x4 u1 h.q.ha u7 u6 ut ue ezr q4 q3 q0 q5 q7
       ·exact FQ.g16 _k11 21 x8 x9 u3 u1 u7 u6 u5 re ut ue ezr q4 q3 q0 q5 q7
       ·exact FQ.g16 _k11 22 x8 x9 u3 x6 u1 u7 u6 u5 x0 un ue ezr q4 q3 q5 q7
     ·rcases h.alignedZero73 q2 y3 with ⟨q5,alignedPay⟩|⟨⟨q5,y9⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k11 23 x8 x9 u3 x6 u1 u7 u6 re ut erz q4 q3 q0 t1 q5 q7
       ·exact FQ.g16 _k11 24 x8 x9 u3 x4 x6 u7 u6 u5 ut ez hz.hw q4 q3 q0 t1 q7
      ·rcases alignedPay with q7|⟨q7,t4⟩
       ·exact FQ.g16 _k11 25 x8 x9 u3 x6 u1 u7 u6 re ut erz q4 q3 q0 t1 y9 q7
       ·exact FQ.g16 _k11 14 x8 x9 u3 x6 u1 u7 u6 u5 ut ez erz q4 q3 q0 q7 t4
      ·exact FQ.g16 _k11 26 x8 x9 u3 x4 x6 u1 u7 u6 ut ez erz q4 q3 q0 t1 q5
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k11 27 x8 x9 u3 x6 u1 u7 u6 re ut erz q4 q3 q0 t1 q5 q7
       ·exact FQ.g16 _k11 8 x8 x9 u3 x4 x6 u1 u7 u6 u5 ut ez erz q4 q3 q0 q7
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k11 28 x8 x9 u3 x6 u1 u7 u6 re ut erz q4 q3 q0 t1 q5 q7
       ·exact FQ.g16 _k11 9 x8 x9 u3 x4 x6 u1 u7 u6 u5 ut ez erz q4 q3 q0 q7
   ·rcases h.cash67 with q1|⟨q1,q9⟩
    ·exact False.elim (FQ.f1 _k0 1 q0 q1)
    ·exact FQ.g16 _k11 29 x8 x9 u3 x4 x6 x7 u1 u7 u6 x2 av ezr erz q4 q3 q9
  ·exact FQ.g16 _k11 30 x8 x9 u3 x4 x6 u1 u7 x2 av rb ez ezr erz q4 q3 y4
  ·rcases h.fix with q0|⟨q0,q8,y1⟩
   ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
    ·exact False.elim (FQ.f8 _k6 7 x4 x6 x7 h.b0 u9 az hz.hw q4 q1)
    ·exact False.elim (FQ.f1 _k0 0 q0 q1)
    ·rcases h.zeros60 with ⟨q2,y3⟩|⟨q2,y3⟩|⟨q2,y3,t2,t1⟩|⟨q2,y3,t2,t1⟩|⟨q2,y3,t2,t1⟩|⟨q2,y3,t2,t1⟩|⟨q2,y3,t2,t1⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q2)
     ·exact FQ.g16 _k11 31 x8 x9 u3 x6 u1 u7 u6 u5 re ut ez q4 q3 q0 q1 y3
     ·exact FQ.g16 _k12 0 x8 x9 u3 x4 x6 x7 u7 u6 u5 ut erz q4 q3 q0 q1 t1
     ·exact FQ.g16 _k12 1 x8 x9 u3 x6 u1 u7 u6 u5 x0 un ez ezr erz q4 q3 t1
     ·exact FQ.g16 _k12 2 x8 x9 u3 x4 x6 u1 u7 u6 ut ez erz q4 q3 q0 t2 t1
     ·exact FQ.g16 _k12 3 x8 x9 u3 x6 u7 u6 u5 x0 ut ue ez ezr q4 q3 q1 t1
     ·exact FQ.g16 _k12 4 x8 x9 u3 x6 u7 u6 u5 x0 ut ue ez ezr q4 q3 q1 t1
   ·rcases h.cash67 with q1|⟨q1,q9⟩
    ·exact False.elim (FQ.f1 _k0 1 q0 q1)
    ·exact FQ.g16 _k12 5 x8 x9 u3 x4 x6 x7 u1 u7 u6 x2 av ezr erz q4 q3 q9
  ·exact FQ.g15 _k8 7 x8 x9 x5 u0 u7 u6 x3 um ut uk ez kwz q4 q3 y4
  ·exact FQ.g15 _k8 8 x8 x9 u3 x5 u0 u7 x3 um ut uk ez kwz q4 q3 y4
  ·rcases h.fix with q0|⟨q0,q8,y1⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
    ·exact False.elim (FQ.f6 _k4 4 x6 ez kwz q4 q1)
    ·rcases splitMultiple53 hb0 (by decide) (-3) with q2|q2
     ·exact FQ.g15 _k8 9 x8 x9 u3 x5 x6 u7 u9 u6 x3 ut ez kwz q3 q0 q2
     ·rcases h.zeros60 with ⟨q5,y9⟩|⟨q5,y9⟩|⟨q5,y9,w0,w4⟩|⟨q5,y9,w0,w4⟩|⟨q5,y9,w0,w4⟩|⟨q5,y9,w0,w4⟩|⟨q5,y9,w0,w4⟩
      ·exact False.elim (FQ.f1 _k0 0 q0 q5)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·rcases step53 w (0) with y2|y2
        ·rcases h.vCases with t0|⟨t0,m4,m7,m8,m9,m5⟩
         ·exact FQ.g15 _k8 10 x8 x9 u3 u0 u7 u6 x3 ut kwz q3 q0 q1 q2 y2 t0
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv t0
          exact FQ.g15 _k8 11 x8 x9 u3 u0 u7 u6 x3 x0 kz q4 q3 q1 t0 m5 ve
        ·exact FQ.g17 _k14 11 x8 x9 u3 x4 x6 u9 u6 x3 ut ay ez q3 q0 q1 y9 q7 y2
       ·rcases step53 w (0) with y2|y2
        ·rcases h.vCases with t0|⟨t0,m4,m7,m8,m9,m5⟩
         ·exact FQ.g15 _k8 10 x8 x9 u3 u0 u7 u6 x3 ut kwz q3 q0 q1 q2 y2 t0
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv t0
          exact False.elim (FQ.f2 _k1 5 ya q7 m4)
        ·exact FQ.g15 _k8 12 x8 x9 u3 x5 x6 u7 u9 u6 x3 ut ez q4 q3 q0 y2
      ·exact FQ.g16 _k12 6 x8 x9 u3 x5 x6 u7 u9 u6 x2 ut ez q4 q3 q0 y9 w0
      ·exact FQ.g16 _k12 7 x8 x9 u3 x5 x6 u7 u9 u6 ut ez q4 q3 q0 y9 w0 w4
      ·exact FQ.g16 _k12 6 x8 x9 u3 x5 x6 u7 u9 u6 x2 ut ez q4 q3 q0 y9 w0
      ·exact FQ.g16 _k12 8 x8 x9 u3 x5 x6 u7 u9 u6 ut ez q4 q3 q0 y9 w0 w4
      ·exact FQ.g16 _k12 9 x8 x9 u3 x5 x6 u7 u9 u6 ut ez q4 q3 q0 y9 w0 w4
   ·rcases h.uCases with q1|⟨q1,q9,y8,y0,w3⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·exact False.elim (FQ.f6 _k4 4 x6 ez kwz q4 q2)
     ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
      ·exact False.elim (FQ.f2 _k1 6 q0 q1 q5)
      ·rcases splitMultiple53 hb0 (by decide) (-3) with q7|q7
       ·exact FQ.g15 _k8 13 x8 x9 u3 x5 h.q.hK u7 u6 x3 ez kwz q3 q8 q1 q5 q7
       ·rcases step53 w (0) with y2|y2
        ·exact FQ.g15 _k8 14 x8 x9 u3 u0 u7 u6 x3 kwz q3 q8 q1 q2 q5 q7 y2
        ·exact FQ.g15 _k8 15 x8 x9 u3 x5 x6 u7 u9 u6 x3 ez q4 q3 q1 q5 y2
    ·rcases h.cash67 with q2|⟨q2,y3⟩
     ·exact False.elim (FQ.f1 _k0 1 q0 q2)
     ·rcases splitGap53 h.q.hp (by decide) (15) with q5|q5
      ·exact False.elim (FQ.f6 _k4 4 x6 ez kwz q4 q5)
      ·rcases step53 T (10) with q7|q7
       ·exact FQ.g16 _k12 10 x8 x9 u3 x5 u0 u7 u6 x3 uk q4 q3 q8 q1 y8 y3 q7
       ·rcases splitGap53 h.modT (by decide) (2) with y2|y2
        ·exact False.elim (FQ.f2 _k1 7 um q7 y2)
        ·exact FQ.g15 _k8 16 x8 x9 u3 x5 u0 u7 u6 x3 um uk q4 q3 q8 q5 y2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x3:=h.pay.pos;have x6:=h.q.hv.1;have u3:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q4,q3⟩|⟨q4,q3,y4⟩|⟨q4,q3,y4⟩|⟨q4,q3⟩
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k12 11 h.q.hL u3 h.q.he.2 x6 h.q.hv.2 h.bi h.so h.cz x3 um ut uk cm hg q3 q0
   ·exact FQ.g17 _k14 12 h.q.hL u3 h.q.he.2 h.q.hi x6 h.q.ha h.bi h.so h.cz x3 h.pay.pole.1 av cm hg q4 q3 q0
  ·exact FQ.g16 _k12 12 h.q.hL u3 h.q.hi x6 h.bi h.so h.cz x3 um ut cm hg gr her q3 y4
  ·exact FQ.g16 _k12 13 u3 h.q.hi x6 h.bi h.so h.cz x3 um ut cm hg gr her q4 q3 y4
  ·exact FQ.g17 _k14 13 h.q.hL u3 h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor um ut uv av cm gr her hw q4 q3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x0:=h.pay.pole.1;have x3:=h.pay.pos;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x8:=h.q.hc;have u0:=h.q.hi;have u6:=h.cz;have u7:=h.bi;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k16 7 x8 x5 u0 x6 h.q.ha u7 u9 u6 x3 x0 av hg hs hL hX wax0 wax1 q0
    ·exact FQ.g17 _k14 14 x8 x5 x6 h.q.hv.2 u7 u9 u6 x3 um ut hg hk hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k16 8 x8 x5 u0 x6 h.q.ha u7 u9 u6 x3 x0 av hg hs wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k14 15 x8 x5 x6 h.q.hv.2 u7 u9 u6 x3 um ut hg hk wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k16 9 x8 x5 u0 x6 h.q.ha u7 u9 u6 x3 x0 av hg hs wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k14 16 x8 x5 x6 h.q.hv.2 u7 u9 u6 x3 um ut hg hk wax0 wax1 wax2 wax3 q0
   ·exact FQ.g16 _k12 14 x8 u0 x6 h.q.hr u7 u9 u6 x3 x0 re ur hs q6 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g18 _k16 10 x5 u0 x6 h.q.ha u7 u9 u6 x3 x0 av cm hs hL hX lmu q6 y q0
   ·exact FQ.g17 _k14 17 x6 u7 u9 u6 x3 re ut ur ue cm hk hs lmu xmu q6 y q0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x2:=h.pay.floor;have x3:=h.pay.pos;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have x9:=h.q.hL;have u0:=h.q.hi;have u2:=h.q.ha;have u3:=h.q.hX;have u6:=h.cz;have u7:=h.bi;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,y5⟩|⟨q6,y5⟩|⟨q6,y5⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k6 8 x6 x7 u2 h.b0 u9 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k6 9 x6 x7 u2 h.b0 u9 hg hw high.eq wax0)
   ·exact FQ.g17 _k14 18 x8 u3 x6 u2 h.b0 u9 u6 x3 h.pay.pole.1 av hg la hw high.eq wax0 wax1 wax2
   ·exact FQ.g17 _k14 19 x8 x9 u3 x5 u0 x6 u7 u9 u6 x3 ut av hg la high.eq wax0 wax1
   ·exact FQ.g17 _k14 20 x8 x5 u0 x6 u7 u9 u6 x3 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases h.uCases with q0|⟨q0,q8,y1,y6,t5⟩
    ·exact FQ.g17 _k14 21 x8 x9 u0 x6 u2 u7 u9 u6 x3 h.pay.pole.1 hg la high.eq wax0 wax1 wax2 q0
    ·exact FQ.g17 _k14 22 x8 x9 x5 u0 x6 u7 u9 u6 x3 um hg high.eq wax0 wax1 wax2 q8 y1
   ·exact FQ.g17 _k14 23 x8 u3 x5 x6 x7 u7 u6 x2 ut av lm high.eq high.w2 q6 wax0 wax1 wax2
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,y1,y6⟩|⟨q0,q8,y1,y6⟩|⟨q0,q8,y1,y6,t5⟩|⟨q0,q8,y1,y6,t5⟩
     ·rcases h.cash67 with q1|⟨q1,q9⟩
      ·exact False.elim (FQ.f1 _k0 1 q0 q1)
      ·exact FQ.g17 _k14 24 x8 x9 u3 x6 x7 u7 u6 x2 av ie lm high.eq high.w2 q6 wax0 wax1 q9
     ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
      ·exact False.elim (FQ.f6 _k4 5 x5 x6 x7 u2 hg lm q1)
      ·exact FQ.g17 _k14 25 x8 x9 u3 u7 u6 ut ie lm high.eq high.w2 q6 wax0 wax1 q0 q8 y6 q1
     ·rcases h.vCases with q1|⟨q1,q9,y8,y0,w3,t6⟩
      ·exact FQ.g17 _k14 26 x8 x9 u3 x5 u7 u6 ut lm high.eq high.w5 q6 wax0 wax1 q0 q8 y6 q1
      ·exact False.elim (FQ.f6 _k4 1 x5 u0 high.w2 y1 q1 q9)
     ·exact FQ.g17 _k14 27 x8 x9 u3 x6 x7 u7 u6 ut ie lm high.eq q6 wax0 wax1 q0 q8 y6
     ·exact FQ.g17 _k14 28 x8 x9 u3 x5 x6 u7 u6 ut ie lm high.eq q6 wax0 wax1 q0 q8 y6
    ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,y1,y6⟩|⟨q0,q8,y1,y6⟩|⟨q0,q8,y1,y6,t5⟩|⟨q0,q8,y1,y6,t5⟩
     ·exact FQ.g17 _k14 29 x8 x9 u3 x6 x7 u7 u6 x2 av ie lm high.eq high.w2 q6 wax1 ge8 q8
     ·exact FQ.g17 _k14 30 x8 x9 u3 x6 x7 u7 u6 ut high.eq high.w2 q6 wax1 ge8 q0 q8 y1 y6
     ·exact FQ.g17 _k14 31 x8 x9 u3 x5 u7 u6 ut ie lm high.eq high.w5 q6 wax1 ge8 q0 q8 y6
     ·exact FQ.g17 _k15 0 x8 x9 u3 x6 x7 u7 u6 ut ie lm high.eq q6 wax1 ge8 q0 q8 y6
     ·exact FQ.g17 _k15 0 x8 x9 u3 x6 x7 u7 u6 ut ie lm high.eq q6 wax1 ge8 q0 q8 y6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q6 with q0|⟨q0,q8⟩|q0
   ·exact FQ.g17 _k15 1 x9 u3 x5 u0 x6 u7 u9 u6 x3 ut av la high.eq q6 y5 y q0
   ·exact FQ.g17 _k15 2 u3 x5 u0 x6 u7 u9 u6 x3 ut av la high.eq q6 y5 y q0 q8
   ·rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0,w3⟩|⟨q1,q9,y8,y0,w3⟩
    ·exact FQ.g17 _k15 3 x9 u3 x5 x6 u2 u7 u6 x3 av lm high.eq high.w2 q6 y5 y q0 q9
    ·exact FQ.g17 _k15 4 x9 u3 x6 x7 u7 u6 ut high.eq high.w2 q6 y5 y q0 q1 q9 y8 y0
    ·exact FQ.g17 _k15 5 x9 u3 x5 u7 u6 ut ie lm high.eq high.w5 q6 y5 y q0 q1 q9 y0
    ·exact FQ.g17 _k15 6 x9 u3 x6 x7 u7 u6 ut ie lm high.eq q6 y5 y q0 q1 q9 y0
    ·exact FQ.g17 _k15 6 x9 u3 x6 x7 u7 u6 ut ie lm high.eq q6 y5 y q0 q1 q9 y0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q6 with q0|⟨q0,q8,y1⟩|q0
   ·exact FQ.g17 _k15 7 x9 u3 x5 u0 x6 u7 u9 u6 x3 ut av la high.eq q6 y5 y q0
   ·exact FQ.g17 _k15 8 x5 u0 x6 u7 u6 x3 ut av lm la high.eq q6 y5 y q0 q8 y1
   ·exact FQ.g17 _k15 9 x9 u3 x5 x6 u7 u6 x2 ut av ie lm high.eq high.w2 q6 y5 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k15 10 x9 u3 x5 u0 x6 u2 u7 u6 x3 ut av cm lm la high.eq y5 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F551_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def lL:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def lM:=m 4 (a (s v3 v4) v7)
def lN:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def lO:=m 4 (a (s v4 v7) v5)
def lP:=a (a (a (a (a (a (a (m 1615291687 (s v0 v1)) (m 1417633487 v1)) (m (-1586429013) v2)) (m 346573513 v3)) (m 947435034 (s v4 v5))) (m (-1293992548) v6)) (m (-314124744) (s v7 v5))) (m 87405177 v8)
def lQ:=a (a (a (a (a (a (a (m 1639042483 (s v0 v1)) (m 1409712351 v1)) (m (-1578935326) v2)) (m 345170709 v3)) (m 942671349 (s v4 v5))) (m (-510021932) v6)) (m (-316055226) (s v7 v5))) (m 90760301 v8)
def lR:=s (m 8 v3) (m 4 v7)
def lS:=m 2 (k 256)
def lT:=m 2 (k 512)
def lU:=a (a lL (k 21)) (m 15 v15)
def lV:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def lW:=a (a lL (k 31)) (m 15 v15)
def lX:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def lY:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def lZ:=m 5 (a (a lR v16) v6)
def o0:=s (a (m 3 v6) v2) (m 2 v0)
def o1:=m 3 (k 512)
def o2:=m (-2) (k 256)
def o3:=m (-2) (k 512)
def o4:=m 3 (k 256)
def o5:=a z0 z1
def o6:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def o7:=s v4 v6
def o8:=s (s (s (a lZ (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def o9:=s (s lR (k 34)) (m 31 v0)
def oa:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def ob:=m (-6) (k 256)
def oc:=m (-6) (k 512)
def od:=m 5 (a (a lR v15) v6)
def oe:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def og:=m 2 v11
def gq:=L (k 2) v0
def gr:=L v0 z0
def ci:=L v0 z1
def iS:=L (a (k 179) z1) v1
def jP:=L (s v1 v0) (m 2 (k 89))
def l9:=L (a (k 513) z1) v1
def lf:=L (s v1 v0) lS
def hE:=L (k 2) v1
def lx:=L (s v1 v0) (m 2 z0)
def lF:=L (a (k 511) z1) v1
def hH:=L (s v1 v0) (m 2 (k 255))
def hO:=L (s v1 (m 2 v0)) (m 4 z0)
def hW:=L v0 (a z1 (s v0 v1))
def i5:=L (s v0 v1) (m 2 z0)
def ic:=L (a (s v0 (m 2 v1)) z1) v2
def io:=L v2 (s v0 (m 2 v1))
def ip:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def gY:=L v1 z0
def it:=L o5 v2
def iw:=L v1 v2
def ix:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def fw:=L v3 z0
def iy:=L o5 v1
def h3:=L (k 256) v0
def iB:=E (m 4 (a (s v1 v2) v3)) lS
def h8:=L (a (m 2 v0) v4) (a v3 v2)
def gB:=E v4 z1
def hc:=L (k 4) (s (m 2 v1) v3)
def iM:=L v2 (k 257)
def iR:=E v1 (s (a (m 2 v0) v2) v3)
def iT:=E (m 4 (a (s v4 v3) v1)) (m 5 (k 256))
def bI:=E v2 z1
def j2:=L (k 4) (s (m 2 v4) v1)
def j6:=L v3 (k 180)
def d:=L z0 v0
def je:=L (k 256) v1
def jk:=E v2 (s (a (m 2 v1) v0) v3)
def jq:=L z0 (s (a (s (m 2 v3) v2) v4) v0)
def jx:=L (m 2 (a (k 84) z1)) (s v3 v4)
def jH:=L v3 (k 170)
def hz:=L (k 512) v1
def l0:=L v2 v3
def l3:=L (a (m 2 v1) v4) (a v2 v3)
def l4:=L (k 3) v4
def l5:=L (s v3 v0) lS
def l6:=L (k 512) v0
def l7:=E (m 4 (a (s v1 v2) v3)) lT
def l8:=L v2 (k 513)
def z:=L z0 v1
def gM:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def la:=L o5 v4
def b2:=L v2 z0
def cJ:=L (a v1 v0) z1
def h:=L z0 v2
def fI:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def lb:=E (m 4 (a (s v3 v5) v4)) (m 5 (k 256))
def lc:=L v5 (k 179)
def ld:=L (a (k 333) z1) v4
def cW:=L (a v2 v1) z1
def ck:=L z0 v3
def lg:=L (k 256) v4
def lh:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def li:=L (s v5 v0) (m 2 (k 84))
def lj:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def lk:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def hC:=E v5 z1
def hD:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def ll:=E v5 o4
def lm:=L (s v4 v0) (m 2 (k 255))
def ln:=E v2 (s (a (m 2 v1) v3) v4)
def lo:=E (m 4 (a (s v5 v4) v2)) (m 5 (k 512))
def lp:=E v3 z1
def lq:=L (k 4) (s (m 2 v5) v2)
def lr:=L (s v4 v0) (m 2 (k 179))
def gN:=E v5 o1
def ls:=L (s v4 v0) (m 2 (k 511))
def lu:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v2)) v0)
def hF:=E v4 o1
def lv:=L (k 3) v5
def lw:=L (s v3 v0) lT
def ly:=L (a v1 v0) v5
def gO:=L (a v6 z1) v4
def hG:=E (m 4 (a (s v3 v6) v4)) lT
def lz:=L (m 2 (a (k 255) z1)) (s v6 v5)
def lA:=L (a v1 v0) v2
def lB:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def lC:=E v6 (s (a (m 2 v4) v5) v3)
def dk:=L v5 z1
def lD:=L (s (a (a (s (m 2 v3) v6) z1) v2) v5) z0
def lE:=L (a v1 v2) z1
def lG:=E v3 (s (a (m 2 v4) v5) v6)
def lH:=L v3 (s (a (m 2 v6) v1) (m 4 v2))
def lI:=L (s v6 v0) lT
def fJ:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fK:=L (s (m 2 v5) (m 2 v2)) v6
def fL:=L v5 (a v7 v2)
def lJ:=E lO (k 256)
def fM:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def lK:=L lS lO
def dN:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def eB:=L (k 256) v6
def fp:=L (a v7 z1) v5
def dC:=E v5 (s (a (m 2 v6) v2) v7)
def hI:=E lO (m 0 (k 256))
def hJ:=E lO (m 1 (k 256))
def hK:=E lO lS
def hL:=L v7 (k 255)
def hM:=L (k 256) v5
def gS:=E v4 (s (a (m 2 v5) v7) v6)
def hN:=E (m 4 (a (s v3 v6) v4)) lS
def gT:=L (k 3) v7
def gU:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def hP:=E v5 (s (a (m 2 v6) v1) v7)
def gV:=E lO (m 5 (k 256))
def hQ:=L v7 (k 179)
def hR:=L v7 (k 178)
def hS:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def hT:=E v5 (s (a (m 2 v1) v2) v0)
def hU:=E v1 (k 256)
def hV:=L (m 7 (k 256)) (m 4 (a (s v6 v0) v5))
def hX:=L (k 2) (s (a (m 3 v4) v7) (m 2 v3))
def gs:=L v7 z0
def hY:=L v6 (k 277)
def hZ:=E lO (k 512)
def i0:=L lT lO
def fq:=L (k 512) v6
def i1:=E lO (m 0 (k 512))
def i2:=E lO (m 1 (k 512))
def i3:=E lO lT
def i4:=L v7 (k 511)
def i6:=L (k 512) v5
def gW:=E v4 (s (a (m 2 v5) v6) v7)
def gX:=E (m 4 (a (s v3 v7) v4)) (m 16 (k 512))
def i7:=L (k 2) v6
def gu:=L v3 (k 1024)
def w:=L z0 v4
def i8:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def i9:=L (k 512) v7
def ia:=E v6 (s (a (m 2 v7) v3) v8)
def ib:=E (m 4 (a (s v5 v8) v6)) (m 5 (k 512))
def ie:=L (s v8 v0) (m 2 (k 178))
def ig:=L (a v3 v0) v7
def ih:=E v5 (s (a (m 2 v6) v1) v8)
def ii:=E (m 4 (a (s v4 v8) v5)) (m 5 (k 512))
def ij:=L v8 (k 358)
def ik:=L (m 2 (a (k 178) z1)) (s v8 v7)
def il:=L (m 2 (a (k 511) z1)) (s v7 v8)
def g:=L v6 z1
def im:=L (k 2) (s (a (m 3 v8) v0) (m 2 v2))
def I:=T (a (a (a (a (a (a lQ (m 28859784 v9)) (m 60947646 v10)) (m 100 v11)) (m 19610343 v12)) (m 33828512 v13)) (m 45967128 v14)) z0
def c:=L z0 v8
def b:=L v1 v0
def r:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def i:=L z0 v11
def j:=L z0 v9
def l:=L z0 v10
def bo:=L z0 v5
def b8:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def fr:=E (a (s v3 v4) v7) z0
def e:=L z0 v12
def J:=L z0 v13
def cf:=L z0 v14
def bN:=L (k 256) v11
def gv:=L (m 0 (k 256)) v14
def N:=L (n (k 256)) v12
def f:=L (m 2 v5) v10
def b9:=L (a v2 v5) z1
def cM:=L v5 (a v3 v0)
def bg:=L (a (a v6 v0) v2) z1
def e7:=L (m 2 v2) (a v3 v0)
def e8:=L z0 (a (a v3 v7) v0)
def gZ:=E lM (n (k 256))
def bh:=L (n (k 256)) v13
def bn:=L o2 v14
def V:=L o2 v13
def iq:=L lM o2
def ir:=L (a ob (m 1 lM)) v14
def D:=T (a (a (a (a (a (a lP (m 28971902 v9)) (m 43328664 v10)) (m 3130431077 v11)) (m 19063073 v12)) (m 36191002 v13)) (m 45781479 v14)) z0
def eC:=L (a v6 v5) (a v4 v0)
def o:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cc:=L (k 512) v11
def gw:=L (m 0 (k 512)) v14
def M:=L (n (k 512)) v12
def h0:=E lM (n (k 512))
def bs:=L (n (k 512)) v13
def bc:=L o3 v14
def U:=L o3 v13
def iu:=L lM o3
def iv:=L (a oc (m 1 lM)) v14
def A:=L z0 v6
def y:=L (a v0 v2) z1
def e9:=L (a (a o9 v15) v6) v9
def eD:=L (s (m 2 v7) (m 2 v0)) v15
def bq:=L v7 (a v4 v0)
def ba:=E lM (k 256)
def bd:=L (m (-3) (k 256)) v14
def ea:=L (s (a (a (s od (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def eb:=L (a v2 (m 3 v5)) v15
def cG:=L (s (a (s od (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bf:=L v15 (a (a (m 2 v4) v0) z1)
def fs:=L v3 (s v15 (m 2 v7))
def q:=L v10 z0
def d6:=L (a v4 (m 2 v7)) (m 2 v15)
def ft:=L (s lN (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bp:=L v15 z1
def fu:=L z0 (a lU oe)
def fv:=L z0 (a lU (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def gx:=L z0 (a lU o6)
def ec:=L z0 (a (m 6 lU) lX)
def gy:=L z0 (a (m 12 lU) lY)
def cr:=L (s lN (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dD:=L z0 (a lW oe)
def dE:=L z0 (a lW oa)
def dF:=L z0 (a lW o6)
def dG:=L z0 (a (m 6 lW) lX)
def dH:=L z0 (a (m 12 lW) lY)
def eE:=L z0 (a lU oa)
def fx:=L (s lN (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def ca:=L (s lN (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def dI:=E v15 z1
def W:=L v5 z0
def dJ:=E v6 z0
def d7:=L (k 2) v4
def cv:=L (s lN (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cb:=L v6 v4
def h1:=L (s (m 5 o9) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def d8:=L lS lM
def d9:=L ob v14
def h2:=L (a (s od (m 18 v10)) (m 10 v5)) v9
def B:=T (a (a (a (a (a (a (a (a lQ (m 5000 v6)) (m 28859784 v9)) (m 60947646 v10)) (m (-455723682) v11)) (m 100 v12)) (m 19610343 v13)) (m 33828512 v14)) (m 45967128 v15)) z0
def cN:=L (s v11 (k 256)) v8
def cj:=L (a v0 v2) v6
def h4:=L (a ob (m 1 lM)) v15
def fy:=L (s og v0) v4
def fz:=L v11 v4
def gz:=L (a (k 256) v6) v4
def iz:=L lM (k 256)
def bO:=L ob v15
def fA:=E lM lS
def iA:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def h5:=L (m 2 v5) (a v4 v0)
def bK:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def bH:=E v11 (k 256)
def h6:=L (m 4 (k 256)) v13
def h7:=L o4 v14
def fB:=L (m 6 (k 256)) v15
def iC:=L (a v4 z1) v7
def iD:=L (a (k 255) z1) v4
def dK:=E lM (m 5 (k 256))
def da:=L (m 0 (k 256)) v15
def gA:=L o5 v0
def iE:=L (a (k 178) z1) v4
def iF:=L v7 (k 333)
def h9:=L (a (k 179) z1) v4
def cU:=L (k 2) v10
def ha:=L (m 2 (a (k 89) z1)) o7
def b7:=E lM (k 512)
def bb:=L (m (-3) (k 512)) v14
def eF:=L v6 z0
def iG:=L v15 (m 2 v4)
def db:=L lT lM
def dc:=L oc v14
def t:=T (a (a (a (a (a (a (a (a lP (m 5000 v6)) (m 28971902 v9)) (m 43328664 v10)) (m (-459508171) v11)) (m 3130431077 v12)) (m 19063073 v13)) (m 36191002 v14)) (m 45781479 v15)) z0
def iH:=L (n v0) v3
def dd:=L (s v11 (k 512)) v8
def hb:=L (a oc (m 1 lM)) v15
def fC:=L (a (k 512) v6) v4
def iI:=L lM (k 512)
def bu:=L oc v15
def cH:=E lM lT
def hd:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def bv:=E v11 (k 512)
def iJ:=L v3 (k 256)
def iK:=L (a (k 256) z1) v3
def he:=L (m 2 (a (k 256) z1)) o7
def de:=E v3 (s v4 v7)
def eG:=L (m 4 (k 512)) v13
def eH:=L o1 v14
def dL:=L (m 6 (k 512)) v15
def iL:=L o5 v7
def iN:=L o5 v3
def iO:=L z1 v5
def iP:=L (m 2 o5) o7
def gC:=E lM (m 5 (k 512))
def fD:=L (m 0 (k 512)) v15
def iQ:=L (a (k 358) z1) v4
def bC:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cd:=E v11 o1
def bD:=L og (m 3 v8)
def bE:=L o3 v15
def cw:=E lM (m 16 (k 512))
def bP:=L (n (k 512)) v14
def fE:=L (m 2 (a (k 511) z1)) o7
def eI:=L (m 4 o5) (s v10 (m 2 v5))
def hf:=L v4 (k 1024)
def gD:=L (a (k 1024) z1) v3
def hg:=L (m 2 (a (k 512) z1)) o7
def bL:=L z0 v16
def b1:=L (a v2 (m 3 v5)) v16
def hh:=L lM z0
def cO:=L (a og v16) (a v7 v4)
def cV:=E v16 z1
def iU:=L (a (k 257) z1) v4
def cg:=L (a (a o9 v16) v6) v9
def hi:=L v7 v4
def iV:=L o4 lM
def df:=L (n (k 256)) v14
def iW:=L v16 (k 256)
def hj:=L (m (-4) (k 256)) v15
def dg:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def iX:=L v16 lS
def fF:=L lS v13
def hk:=L (m 1 (k 256)) v15
def iY:=L v16 o4
def hl:=L (k 256) v14
def hm:=L (m 2 v2) v4
def iZ:=L (s v16 (k 256)) v13
def j0:=L (s v16 lS) v14
def hn:=L lS v11
def j1:=L (a o2 (m 2 v16)) v15
def cA:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def x:=E v7 (s (a og v16) v4)
def j3:=E lM o4
def j4:=L (m (-3) (k 256)) v15
def ho:=E lM (m 4 (k 256))
def cI:=L o2 v15
def eJ:=L (k 3) v16
def gE:=L v16 z1
def gF:=L (k 2) v16
def j5:=L lV o0
def j7:=L (a (k 180) z1) v4
def bJ:=G (m 2 (s (m 3 v4) og)) (a (m 3 (s v16 v0)) v6)
def j8:=E lM (m 6 (k 256))
def ed:=L (m 7 (k 256)) lM
def hp:=L (s (a (a (s lZ (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def gG:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def dh:=L (s o8 (m 20 lV)) (m 2 v9)
def gH:=L (a (k 170) z1) v4
def j9:=L v9 (k 2078)
def dM:=L o0 lV
def ja:=L o5 v6
def jb:=L (a (k 2078) z1) v9
def jc:=L v3 (k 277)
def hq:=L (a (k 277) z1) v3
def jd:=E lM (m 7 (k 256))
def fG:=L (s o8 (m 20 o0)) (m 2 v9)
def ee:=L lV z0
def ef:=L (s (s (a lZ (m 35 v6)) (k 25)) (m 21 v0)) v9
def eK:=L (m 8 (k 256)) lM
def hr:=L (a (s lZ (m 18 v10)) (m 10 v5)) v9
def hs:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def gI:=E v11 lS
def di:=E v8 v11
def jf:=L lM (m 9 (k 256))
def jg:=E lM (m 10 (k 256))
def jh:=L (m 11 (k 256)) lM
def eL:=E v11 o4
def ji:=L lM (m 15 (k 256))
def jj:=L (m 2 (a (k 255) z1)) o7
def ht:=E lM (m 16 (k 256))
def jl:=L (m 17 (k 256)) lM
def jm:=L (m 4 (k 256)) v8
def eM:=E v11 lT
def hu:=L (m 4 (k 512)) v11
def gJ:=L (m 4 (k 512)) v8
def jn:=L o1 lM
def jo:=L v16 (k 512)
def hv:=L (m (-4) (k 512)) v15
def jp:=L v16 lT
def fH:=L lT v13
def hw:=L (m 1 (k 512)) v15
def jr:=L v16 o1
def hx:=L (k 512) v14
def js:=L (s v16 (k 512)) v13
def jt:=L (s v16 lT) v14
def hy:=L lT v11
def ju:=L (a o3 (m 2 v16)) v15
def jv:=E lM o1
def jw:=L (m (-3) (k 512)) v15
def gK:=E lM (m 4 (k 512))
def jy:=L o7 (m 2 (k 204))
def jz:=L (m 2 (a (k 204) z1)) o7
def jA:=L (m 2 (a (k 179) z1)) o7
def jB:=E lM (m 6 (k 512))
def eg:=L (m 7 (k 512)) lM
def jC:=L (s v10 (m 2 v5)) (m 4 (k 430))
def jD:=L (m 4 (a (k 430) z1)) (s v10 (m 2 v5))
def jE:=L v9 (k 4213)
def jF:=L (a (k 4213) z1) v9
def jG:=L (k 2) o0
def eN:=L (m 8 (k 512)) lM
def jI:=L lM (m 9 (k 512))
def jJ:=E lM (m 10 (k 512))
def jK:=L (m 11 (k 512)) lM
def jL:=L lM (m 15 (k 512))
def gL:=L (a (k 1024) z1) v4
def jM:=L (m 17 (k 512)) lM
def jN:=L v17 (k 256)
def dj:=L (m 4 (s (s (a v16 og) v7) v4)) v17
def jO:=L v17 lS
def jQ:=L v17 o4
def jR:=L (s v17 (k 256)) v13
def jS:=L (s v17 lS) v14
def jT:=L (a o2 (m 2 v17)) v15
def jU:=L v17 (k 512)
def jV:=L v17 lT
def jW:=L v17 o1
def jX:=L (s v17 (k 512)) v13
def jY:=L (s v17 lT) v14
def jZ:=L (a o3 (m 2 v17)) v15
def l1:=L v16 (a z1 (s v16 v17))
def l2:=L (s v16 v17) (m 2 z0)
def hA:=L (s v16 v17) v16
def hB:=L (m 2 o5) (s v16 v17)
def b0:Int:=363041204
def b3:Int:=135314048
def b4:Int:=183868512
def b5:Int:=400
def b6:Int:=78441372
def be:Int:=917320528
def bi:Int:=12521724308
def bj:Int:=144764008
def bk:Int:=183125916
def bl:Int:=76252292
def bm:Int:=790632800
def br:Int:=349620708
def bt:Int:=579438040
def bw:Int:=381261460
def bx:Int:=57719568
def bz:Int:=57943804
def bA:Int:=62608621540
def bB:Int:=915629580
def bF:Int:=1009441662
def bG:Int:=723820040
def bM:Int:=1253232246
def bQ:Int:=1815206020
def bR:Int:=2000
def bS:Int:=228756876
def bT:Int:=37565172924
def bU:Int:=392206860
def bV:Int:=434292024
def bW:Int:=549377748
def bX:Int:=676570240
def bY:Int:=866573280
def bZ:Int:=919342560
def ce:Int:=1266620580
def ch:Int:=2642793028
def cl:=-922366389
def cm:Int:=10242516508
def cn:Int:=1048862124
def co:Int:=1161863232
def cp:Int:=173314656
def cq:Int:=1748103540
def cs:Int:=115439136
def ct:Int:=243790584
def cu:Int:=2560629127
def cx:Int:=25879750960
def cy:Int:=347662824
def cz:Int:=577195680
def cB:Int:=115887608
def cC:Int:=2176546043
def cD:Int:=2371898400
def cE:Int:=281675975
def cF:Int:=7818827216
def cK:Int:=1144212968
def cL:Int:=4586602640
def cP:Int:=1093305924
def cQ:Int:=1218952920
def cR:Int:=2506464492
def cS:Int:=28971902
def cT:Int:=95646581
def cX:=-10242516508
def cY:=-926011553
def cZ:Int:=1352073132
def d0:Int:=2533241160
def d1:Int:=3865663216
def d2:Int:=5047208310
def d3:Int:=519943968
def d4:Int:=6266161230
def d5:Int:=8849352092
def dl:=-4611831945
def dm:Int:=11294869596
def dn:Int:=116540236
def dp:Int:=181520602
def dq:Int:=235324116
def dr:Int:=346317408
def ds:Int:=3768797204
def dt:Int:=405942144
def du:Int:=4222068600
def dv:Int:=43328664
def dw:Int:=551605536
def dx:Int:=6020447908
def dy:Int:=60947646
def dz:Int:=633310290
def dA:Int:=8465976044
def dB:Int:=922366389
def dO:=-10164297216
def dP:Int:=114378438
def dQ:Int:=121895292
def dR:Int:=18782586462
def dS:Int:=217146012
def dT:Int:=2172282441
def dU:Int:=259971984
def dV:Int:=270894628
def dW:Int:=274688874
def dX:Int:=2751961584
def dY:Int:=39220686
def dZ:Int:=4123095240
def e0:Int:=5175950192
def e1:Int:=524431062
def e2:Int:=635268576
def e3:Int:=67657024
def e4:Int:=7796271972
def e5:Int:=91934256
def e6:Int:=926011553
def eh:Int:=11455121160
def ei:Int:=146228661
def ej:Int:=173831412
def ek:Int:=174810354
def el:Int:=19063073
def em:Int:=28859784
def en:Int:=3130431077
def eo:Int:=36191002
def ep:Int:=3799861740
def er:Int:=38126146
def es:Int:=45781479
def et:Int:=6260862154
def eu:Int:=72382004
def ev:Int:=847024768
def ew:Int:=86657328
def ey:Int:=87405177
def ez:Int:=91562958
def eA:Int:=9619928
def eO:=-346573513
def eP:=-4630057765
def eQ:Int:=1039720539
def eR:Int:=1089123612
def eS:Int:=11214120792
def eT:Int:=113489555
def eU:Int:=1146650660
def eV:Int:=144298920
def eW:Int:=1586429013
def eX:Int:=1731587040
def eY:Int:=19610343
def eZ:Int:=197658200
def f0:Int:=197681772
def f1:Int:=2040067728
def f2:Int:=208458803
def f3:Int:=215489000
def f4:Int:=229835640
def f5:Int:=2550084660
def f6:Int:=2644903740
def f7:Int:=304738230
def f8:Int:=3279917772
def f9:Int:=33828512
def fa:Int:=345170709
def fb:Int:=3799295100
def fc:Int:=3953164000
def fd:Int:=453271396
def fe:Int:=453801505
def ff:Int:=45967128
def fg:Int:=5670533948
def fh:Int:=6315741304
def fi:Int:=6345716052
def fj:Int:=731371752
def fk:Int:=7519393476
def fl:Int:=7599723480
def fm:Int:=90760301
def fo:Int:=98051715
def fN:=-13042973136
def fO:=-1748103540
def fP:=-2778034659
def fQ:Int:=10164297216
def fR:Int:=1020033864
def fS:Int:=10200338640
def fT:Int:=1044360205
def fU:Int:=10463826644
def fV:Int:=1220663788
def fW:Int:=12666205800
def fX:Int:=1496714099
def fY:Int:=169142560
def fZ:Int:=19281587532
def g0:Int:=2186611848
def g1:Int:=2251188664
def g2:Int:=2348008436
def g3:Int:=3191081684
def g4:Int:=3209669332
def g5:Int:=3432638904
def g6:Int:=3465735130
def g7:Int:=3644353080
def g8:Int:=384797120
def g9:Int:=393618632
def ga:Int:=4232988022
def gb:Int:=4353092086
def gc:Int:=459508171
def gd:Int:=487428870
def gf:Int:=5285334068
def gg:Int:=5466529620
def gh:Int:=567447775
def gi:Int:=582701180
def gj:Int:=6333102900
def gk:Int:=6598163428
def gl:Int:=660698257
def gm:Int:=802417333
def gn:Int:=8361923222
def go:Int:=9392033744
def gp:Int:=945955547
def gP:=-12460271956
def gQ:=-345170709
def gR:Int:=187825864620
@[reducible] def c0:List FQ.C:=[p [gq,gr] [1,1],p [gr,gq] [1,1]]
@[reducible] def c1:List FQ.C:=[p [ci,iS,jP] [1,1,1],p [ci,l9,lf] [1,1,1],p [ci,hE,lx] [1,1,1],p [ci,lF,hH] [1,1,1],p [gr,hE,hO] [2,1,1],p [hW,gq,i5] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [ic,io] [1,1],p [ci,ip,gY,it] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [ci,iw,ix,fw,iy] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [h3,iB,h8,gB,hc,iM] [12,1,6,-6,2,10],p [h3,iR,iT,bI,j2,j6] [12,-6,1,-6,2,10],p [d,je,jk,jq,jx,jH] [2,2,-1,1,1,4],p [ci,hz,l0,l3,l4,l5] [2,2,1,1,1,2],p [l6,l7,h8,gB,hc,l8] [12,1,6,-6,2,10],p [d,z,gM,la,b2,fw] [4,1,1,1,3,2]]
@[reducible] def c5:List FQ.C:=[p [d,cJ,h,fI,lb,lc,ld] [14,6,2,2,1,4,6],p [ci,z,cW,ck,lg,lh,li] [5,3,3,3,4,1,6],p [ci,z,lj,lk,gB,hC] [2,1,1,1,-3,1],p [ci,z,cW,ck,hD,ll,lm] [5,3,3,3,1,-4,6],p [ci,hz,ln,lo,lp,lq,lr] [10,12,-6,1,-6,2,10],p [ci,z,cW,ck,hD,gN,ls] [5,3,3,3,1,-4,6],p [ci,z,cW,lu,hF,lv,lw] [5,3,3,1,-4,3,6]]
@[reducible] def c6:List FQ.C:=[p [d,cJ,h,fI,ly,gO,hG,lz] [14,4,2,2,2,6,1,2],p [d,lA,lB,lC,dk,lD] [3,3,1,2,1,2],p [ci,lE,lG,lH,hF,bI,hC,lI] [3,1,-1,1,-2,-5,-1,3]]
@[reducible] def c7:List FQ.C:=[p [d,z,cW,ck,fJ,fK,fL,lJ,fM] [1,51,43,2,2,1,4,-1,1],p [d,z,cW,ck,fJ,fK,fL,lK,fM] [1,51,43,2,2,1,4,1,1],p [d,cJ,h,ck,dN,eB,fp,dC,hI] [14,6,1,2,2,2,5,-1,1],p [d,cJ,h,ck,dN,eB,fp,dC,hJ] [14,6,1,2,2,2,5,-1,1],p [d,cJ,h,ck,dN,eB,dC,hK,hL] [14,6,6,2,2,12,-6,1,10],p [d,cJ,h,fI,hM,gO,gS,hN,gT] [14,6,2,2,2,5,-1,1,1],p [d,z,h,gU,eB,hP,gV,hQ,fw] [8,6,2,2,12,-6,1,10,6],p [d,cJ,h,ck,dN,eB,dC,gV,hR] [14,6,6,2,2,12,-6,1,10],p [hS,hT,hU,hV,hX,gs,fw,hY] [12,36,24,9,4,4,28,36],p [d,z,cW,ck,fJ,fK,fL,hZ,fM] [1,51,43,2,2,1,4,-1,1],p [d,z,cW,ck,fJ,fK,fL,i0,fM] [1,51,43,2,2,1,4,1,1],p [d,cJ,h,ck,dN,fq,fp,dC,i1] [14,6,1,2,2,2,5,-1,1],p [d,cJ,h,ck,dN,fq,fp,dC,i2] [14,6,1,2,2,2,5,-1,1],p [d,cJ,h,ck,dN,fq,dC,i3,i4] [14,6,6,2,2,12,-6,1,10],p [d,cJ,h,fI,i6,gO,gS,hG,gT] [14,6,2,2,2,5,-1,1,1],p [d,z,gM,gW,gN,gX,i7,gu,b2] [32,8,8,-4,-8,-1,4,20,24]]
@[reducible] def c8:List FQ.C:=[p [ci,z,cW,ck,w,i8,i9,ia,ib,ie] [10,14,6,6,2,2,12,-6,1,10],p [d,z,h,gU,fq,ig,ih,ii,ij,ik] [14,6,2,2,12,6,-6,1,16,6],p [d,z,gM,gW,gN,gX,il,g,im,gu] [40,16,16,28,56,-11,72,28,24,76]]
@[reducible] def c9:List FQ.C:=[p [I,c,d,h,w,b,r,i,j,l,bo,b8,fr,e,J,cf] [1,fm,968895061,322743118,337002836,8921487,220408645,100,em,dy,393427741,510021932,cT,eY,f9,ff],p [I,c,d,h,w,b,r,j,l,bo,b8,fr,e,J,bN,gv] [1,fm,968895061,322743118,337002836,8921487,220408645,em,dy,393427741,510021932,cT,eY,f9,100,ff],p [I,c,N,d,b,i,j,f,b9,cM,bg,e7,e8,gZ,bh,bn] [12,eR,dq,7582706700,dX,1200,dr,fj,3023612744,3033037228,6120263184,4901673992,fk,2828014047,dt,dw],p [I,c,N,V,d,b,j,f,b9,cM,bg,e7,e8,gZ,bN,gv] [12,eR,dq,dt,7582706700,dX,dr,fj,3023612744,3033037228,6120263184,4901673992,fk,2828014047,1200,dw],p [I,c,N,V,d,b,i,j,f,b9,cM,bg,e7,e8,iq,ir] [12,eR,dq,dt,7582706700,dX,1200,dr,fj,3023612744,3033037228,6120263184,4901673992,fk,2276408511,dw],p [D,c,d,b,r,i,j,l,bo,eC,b8,o,fr,e,J,cf] [2,ek,512298378,395300401,15999,et,bz,ew,265064497,1001588081,265048498,1321348517,-693115028,er,eu,ez],p [D,c,d,b,r,j,l,bo,eC,b8,o,fr,e,J,cc,gw] [2,ek,512298378,395300401,15999,bz,ew,265064497,1001588081,265048498,1321348517,-693115028,er,eu,et,ez],p [D,c,M,d,b,i,j,f,b9,cM,bg,e7,e8,h0,bs,bc] [2,ek,er,2835234976,395316400,et,bz,ew,42897250,1050408674,2587985096,270987840,ce,473717517,eu,ez],p [D,c,M,U,d,b,j,f,b9,cM,bg,e7,e8,h0,cc,gw] [2,ek,er,eu,2835234976,395316400,bz,ew,42897250,1050408674,2587985096,270987840,ce,473717517,et,ez],p [D,c,M,U,d,b,i,j,f,b9,cM,bg,e7,e8,iu,iv] [2,ek,er,eu,2835234976,395316400,et,bz,ew,42897250,1050408674,2587985096,270987840,ce,382154559,ez]]
@[reducible] def c10:List FQ.C:=[p [I,c,N,V,A,y,w,b,i,e9,b8,o,eD,bq,ba,bd,ea] [4,b0,b6,b3,1436732565,80560158,839511036,be,b5,54491490,948494016,2169096557,359229720,4068104383,-1063630149,b4,dy],p [I,c,N,V,A,y,w,b,i,eb,b8,o,bq,ba,bd,cG,ea] [4,b0,b6,b3,966496425,516492078,114981276,be,b5,cz,82700496,2528326277,4863266023,-1136285469,b4,18163830,dy],p [I,c,N,V,A,b,i,bf,l,bo,b9,bg,b8,ba,bd,cG,fs] [1,fm,eY,f9,455159639,229330132,100,1094122695,dy,373255555,323835112,579063648,338018283,-492097361,ff,eA,1238421615],p [I,c,N,V,A,h,w,b,i,f,o,ba,bd,q,d6,ft,bp] [4,b0,b6,b3,3771920380,3576687872,2229074460,be,b5,bM,5523410268,cl,b4,bF,292333776,bx,co],p [I,c,N,V,A,h,w,b,i,bf,f,bg,o,ba,bd,q,fu] [4,b0,b6,b3,8115831724,5907886208,f0,be,b5,cz,bM,co,6108077820,cl,b4,bF,bx],p [I,c,N,V,A,y,b,i,bf,l,bo,b8,o,bq,ba,bd,fv] [4,b0,b6,b3,2845634028,7471872,be,b5,eX,ct,cR,cR,647670224,842842156,cl,b4,bx],p [I,c,N,V,A,y,b,i,f,b8,o,bq,ba,bd,q,d6,gx] [4,b0,b6,b3,3422829708,co,be,b5,766952634,486279612,2090659424,2285831356,cl,b4,523162050,865793520,bx],p [I,c,N,V,A,y,b,i,bf,l,bo,b8,o,bq,ba,bd,ec] [4,b0,b6,b3,2460836908,co,be,b5,g8,ct,f0,cZ,1224865904,2574429196,cl,b4,eA],p [I,c,N,V,A,h,y,w,b,i,bf,f,o,ba,bd,q,gy] [4,b0,b6,b3,4067990092,3214306368,co,cZ,be,b5,192398560,bM,4184092220,cl,b4,bF,4809964],p [I,c,N,V,A,h,w,b,i,f,o,ba,bd,q,cr,bp,dD] [20,bQ,bU,bX,25634411960,13498432720,12607041180,cL,bR,d4,24693713580,dl,bZ,d2,73083444,4347647280,215514396],p [I,c,N,V,A,w,b,i,f,o,bq,ba,bd,q,cr,bp,dE] [20,bQ,bU,bX,12419763720,16917329100,cL,bR,d4,15789353260,283784480,dl,bZ,d2,73083444,4347647280,215514396],p [I,c,N,V,A,w,b,i,f,o,bq,ba,bd,q,cr,bp,dF] [20,bQ,bU,bX,11880977730,14762185140,cL,bR,d4,15789353260,283784480,dl,bZ,d2,180840642,2192503320,107757198],p [I,c,N,V,A,w,b,i,f,b8,o,ba,bd,q,cr,bp,dG] [260,23597678260,5098689180,8795413120,164689644300,210683612780,59625834320,26000,76528718390,4931377600,200330214780,-59953815285,11951453280,60682330430,1165599168,52209126720,431028792],p [I,c,N,V,A,h,w,b,i,f,o,ba,bd,q,cr,bp,dH] [140,12706442140,2745448020,4735991680,87847265420,3972982720,114111015780,32106218480,14000,43863128610,112511964180,-32282823615,6435397920,35330458170,727098504,26123243040,107757198],p [I,c,N,V,A,h,y,w,b,i,bf,f,o,ba,bd,q,fu] [4,b0,b6,b3,6953968492,5907886208,co,f0,be,b5,cz,bM,6108077820,cl,b4,bF,bx],p [I,c,N,V,A,w,b,i,bf,f,bg,o,ba,bd,q,fv,eE] [100,9076030100,1961034300,3382851200,79645759180,46025388940,22933013200,10000,26653452640,31330806150,16823020160,70535256220,-23059159725,4596712800,25236041550,611178032,831811168],p [I,c,N,V,A,h,w,b,i,f,bg,o,ba,bd,q,cr,gx] [4,b0,b6,b3,3931163044,1867516448,1929268812,be,b5,bM,584667552,fb,cl,b4,bF,em,em],p [I,c,N,V,A,h,w,b,i,bf,f,bg,o,ba,bd,q,ec] [4,b0,b6,b3,4845056204,2444712128,cZ,be,b5,g8,bM,co,fb,cl,b4,bF,eA],p [I,c,N,V,A,h,w,b,i,f,bg,o,ba,bd,q,d6,fx] [4,b0,b6,b3,3786864124,3599103488,486279612,be,b5,bM,co,4376490780,cl,b4,bF,865793520,bx],p [I,c,N,V,A,h,w,b,i,f,o,ba,bd,q,ca,dD,bp] [20,bQ,bU,bX,28740458330,15690936040,12607041180,cL,bR,d4,26155382460,dl,bZ,d2,36541722,252056118,5443898940],p [I,c,N,V,w,b,i,f,o,bq,ba,bd,q,ca,b2,dE,bp] [20,bQ,bU,bX,17648163540,cL,bR,d4,2456046490,13617091250,dl,bZ,d2,36541722,26666613540,252056118,5443898940],p [I,c,N,V,A,h,y,w,b,i,bf,f,o,ba,bd,q,eE] [4,b0,b6,b3,3490794412,2444712128,co,cZ,be,b5,cz,bM,fb,cl,b4,bF,bx],p [I,c,N,V,A,h,y,w,b,i,f,o,ba,bd,q,ca,dF] [44,3993453244,862855092,1488454528,47922467252,34395377248,11048908512,14872804452,10090525808,4400,13785554706,46409811540,-10146030279,2022553632,11103858282,173158704,461756544],p [I,c,N,V,w,b,i,f,o,bq,ba,bd,q,ca,b2,dG,bp] [500,45380150500,9805171500,16914256000,436162966140,114665066000,50000,156654030750,47538075760,334125878300,-115295798625,22983564000,126180207750,1165599168,694391511480,1008224472,133576912320],p [I,c,N,V,A,h,y,w,b,i,bf,f,o,ba,bd,q,ec] [4,b0,b6,b3,3683192972,2444712128,co,cZ,be,b5,g8,bM,fb,cl,b4,bF,eA],p [I,c,N,V,A,h,w,b,i,f,o,ba,bd,q,ca,dH,bp] [260,23597678260,5098689180,8795413120,180803028020,7378396480,224385003660,59625834320,26000,81460095990,208950790620,-59953815285,11951453280,65613708030,727098504,252056118,68250125040],p [I,c,N,V,d,b,i,l,ba,bd,cG,ca,bI,dI,W,dJ,d7] [20,bQ,bU,bX,15254867400,cL,bR,cQ,-4475453555,bZ,27275678,247684323,31578706520,19405610670,12532322460,8825638635,45571587000],p [I,c,N,V,A,h,w,b,i,f,o,ba,bd,q,cv,dD,bp] [20,bQ,bU,bX,27705109540,14960101600,13581487100,cL,bR,d4,25668159500,dl,bZ,d2,48722296,239875544,5809316160],p [I,c,N,V,w,b,i,cb,f,bq,ba,bd,q,cv,b2,dE,bp] [20,bQ,bU,bX,15618437140,cL,bR,2760560840,d4,16073137740,dl,bZ,d2,48722296,31578706520,239875544,5809316160],p [I,c,N,V,y,w,b,i,bf,cb,f,bq,ba,bd,q,b2,fv] [4,b0,b6,b3,7471872,2197963804,be,b5,eX,308500688,bM,1490512380,cl,b4,bF,6308269432,bx],p [I,c,N,V,A,y,w,b,i,f,bq,ba,bd,q,cv,b2,dF] [20,bQ,bU,bX,333382520,5809316160,6760365660,cL,bR,d4,21882453900,dl,bZ,d2,86579352,25769390360,202018488],p [I,c,N,V,w,b,i,cb,f,bq,ba,bd,q,cv,b2,dG,bp] [380,34488914380,7451930340,12854834560,305145949700,87145450160,38000,44055011920,119057063370,290997084420,-87624806955,17467508640,95896957890,1165599168,599995423880,719626632,110377007040]]
@[reducible] def c11:List FQ.C:=[p [I,c,N,V,y,w,b,i,bf,cb,f,bq,ba,bd,q,b2,ec] [4,b0,b6,b3,co,1235971004,be,b5,g8,116102128,bM,fb,cl,b4,bF,5153878072,eA],p [I,c,N,V,A,h,w,b,i,f,o,ba,bd,q,cv,dH,bp] [100,9076030100,1961034300,3382851200,67162573360,2837844800,91894989900,22933013200,10000,31330806150,80365688700,-23059159725,4596712800,25236041550,363549252,89953329,29046580800],p [I,c,N,V,d,b,i,l,ba,bd,cv,bI,dI,W,dJ,d7,gs] [4,b0,b6,b3,3214627548,be,b5,ct,cl,b4,bx,fh,4040369760,cR,1751489888,9768933672,336121020],p [I,c,N,V,y,w,b,e9,cb,h1,b8,o,eD,bq,ba,bN,gv] [4,b0,b6,b3,2843520110,193865696,be,84965313,219011818,10157941,1314179892,421930705,84965313,3682102625,-616680745,b5,b4],p [I,c,N,V,A,y,w,b,i,e9,b8,o,eD,bq,d8,d9,ea] [4,b0,b6,b3,1436732565,80560158,839511036,be,b5,54491490,948494016,2169096557,359229720,4068104383,1063630149,b4,dy],p [I,c,N,V,y,w,b,i,cb,b8,o,eD,bq,d8,d9,cG,h2] [36,3267370836,705972348,1217826432,27138110076,127940392,8255884752,3600,1371104042,10669613754,4182167076,5194761120,34887300504,7382345741,1654816608,305685644,dQ],p [I,c,N,V,A,b,i,bf,l,bo,b9,bg,b8,d8,d9,cG,fs] [1,fm,eY,f9,455159639,229330132,100,1094122695,dy,373255555,323835112,579063648,338018283,492097361,ff,eA,1238421615],p [I,c,N,V,A,h,y,w,b,i,bf,f,o,d8,d9,q,ft] [4,b0,b6,b3,4356587932,5907886208,co,f0,be,b5,cz,bM,6108077820,dB,b4,bF,bx],p [I,c,N,V,A,w,b,i,bf,l,bo,bg,b8,o,d8,d9,cr] [4,b0,b6,b3,1410116700,842842156,be,b5,eX,ct,820780180,7471872,1663622336,1490512380,dB,b4,bx],p [I,c,N,V,A,h,w,b,i,f,bg,o,d8,d9,q,d6,fx] [4,b0,b6,b3,3786864124,3599103488,486279612,be,b5,bM,co,4376490780,dB,b4,bF,865793520,bx],p [I,c,N,V,y,b,i,bf,l,bo,b9,bg,b8,d8,d9,cG,ca] [20,bQ,bU,bX,2085470295,cL,bR,19405610670,cQ,14895640790,13907231930,2065272975,6760365660,4475453555,bZ,27275678,247684323],p [I,c,N,V,y,b,i,bf,l,bo,b9,bg,b8,o,d8,d9,cv] [4,b0,b6,b3,1098567496,be,b5,4040369760,ct,1975171540,1777489768,63295736,cZ,336121020,dB,b4,bx],p [B,bh,bn,g,d,b,r,e,j,f,b9,cM,cN,bN,cj,h4,fy] [1,eY,f9,1320150364,932003725,97143418,132186714,100,em,dy,240055038,264665793,fm,1152642293,810133432,ff,758802837],p [B,bh,bn,g,d,y,b,r,e,j,f,b9,cN,fz,gz,iz,bO] [4,b6,b3,111822180,4645899904,770319660,35685948,881634580,b5,cs,ct,2018883324,b0,1459853524,1928245548,cT,b4],p [B,bn,g,d,b,r,e,j,f,b9,cN,bN,cj,fA,J,bO,fy] [4,b3,2810387388,1257800832,35685948,881634580,b5,cs,ct,2018883324,b0,5316344620,770319660,cT,b6,b4,3388099072],p [B,c,d,iA,b,e,j,l,cb,cM,h5,bK,bH,h6,h7,fB,b2] [5,fe,2551449189,243684678,eU,500,eV,f7,f5,751114833,1190982891,364302258,2278618410,fo,fY,f4,6437467598],p [B,c,g,d,b,r,e,j,l,bK,bH,h6,h7,fB,bI,W,d7] [2,dp,fR,1842143541,eT,fa,200,bx,dQ,cT,911447364,dY,e3,e5,1394601492,bM,1694049536],p [B,c,bn,g,h,z,r,e,j,l,iC,bH,fA,J,bO,W,iD] [12,eR,dt,6120203184,7277455816,3804208348,6556169932,1200,dr,fj,11733798576,5468684184,2242572839,dq,dw,fk,14075563408],p [B,c,bh,g,y,b,e,j,l,bH,dK,cf,da,W,gA,iE,iF] [4,b0,b6,f1,fh,be,b5,cs,ct,1822894728,gQ,b3,b4,cR,11954590708,5151368232,f6],p [B,c,bh,d,b,r,e,j,bH,dK,cf,da,W,h9,b2,cU,ha] [4,b0,b6,3875580244,35685948,881634580,b5,cs,1822894728,cT,b3,b4,cR,1348031344,2789202984,ct,f1],p [D,c,M,U,h,b,i,e9,cb,eb,bg,b8,o,bq,b7,bb,ea] [4,br,bl,bj,1584267948,bm,bi,72558944,760258240,289202264,612237640,616173864,2898098184,3215122012,-924978041,bk,dv],p [D,c,M,U,h,b,i,cb,eb,bg,b8,o,bq,b7,bb,cG,ea] [12,cn,bS,bV,7945397380,cD,bT,104006400,1738314120,3578127576,542460600,10290591320,9790483924,-3065169899,bW,72558944,129985992],p [D,c,M,U,g,d,b,i,bf,l,bo,bg,b8,b7,bb,cG,fs] [6,e1,dP,dS,17209810,1940845266,1185949200,dR,6571660722,dU,323233500,5395478838,2061547620,-2959502755,dW,bz,7440817782],p [D,c,M,U,A,h,w,b,i,f,o,b7,bb,q,d6,ft,bp] [4,br,bl,bj,668395168,3604700548,2221527472,bm,bi,ce,5554646340,cY,bk,cP,282387464,bz,cK],p [D,c,M,U,A,h,w,b,i,bf,f,bg,o,b7,bb,q,fu] [4,br,bl,bj,4984854244,5878463372,f3,bm,bi,bt,ce,cK,6119421268,cY,bk,cP,bz],p [D,c,M,U,A,b,i,bf,l,bo,bg,b8,o,bq,b7,bb,eE] [4,br,bl,bj,307308438,bm,bi,bt,cp,f3,cK,1374365080,1226386462,2575282646,cY,bk,bz],p [D,c,M,U,A,w,b,i,f,bg,o,bq,b7,bb,q,d6,gx] [4,br,bl,bj,1466184518,505208020,bm,bi,ce,cK,2600751542,1780355606,cY,bk,cP,869157060,bz],p [D,c,M,U,A,b,i,bf,l,bo,bg,b8,o,bq,b7,bb,ec] [12,cn,bS,bV,1501363354,cD,bT,1158876080,d3,646467000,g5,dZ,3679159386,7725847938,fP,bW,cS],p [D,c,M,U,A,b,i,bf,l,bo,bg,b8,o,bq,b7,bb,gy] [12,cn,bS,bV,1501363354,cD,bT,bt,d3,646467000,g5,dZ,3679159386,8884724018,fP,bW,14485951],p [D,c,M,U,A,h,w,b,i,f,o,b7,bb,q,cr,dD,bp] [20,cq,bw,bG,10378598130,13787690780,12519574680,fc,bA,gj,24949357060,eP,bB,gg,70596866,219122154,4309127520],p [D,c,M,U,A,h,y,w,b,i,bf,f,o,b7,bb,q,fu] [4,br,bl,bj,3840641276,5878463372,cK,f3,bm,bi,bt,ce,6119421268,cY,bk,cP,bz],p [D,c,M,U,h,w,b,i,f,o,b7,bb,q,cr,eF,dE,bp] [20,cq,bw,bG,640361540,16902017760,fc,bA,gj,16184470900,eP,bB,gg,70596866,2768731110,219122154,4309127520]]
@[reducible] def c12:List FQ.C:=[p [D,c,M,U,y,w,b,i,bf,f,o,b7,bb,q,eF,fv,eE] [100,8740517700,1906307300,3619100200,16596148540,46368302660,19765820000,313043107700,26495126660,31665514500,71023376380,-23150288825,4578147900,27332648100,14918025420,600458783,848136317],p [D,c,M,U,A,h,y,w,b,i,f,o,b7,bb,q,cr,dF] [4,br,bl,bj,219153526,1822397092,564774928,1953803120,bm,bi,ce,3801669108,cY,bk,cP,cS,cS],p [D,c,M,U,w,b,i,f,b8,o,b7,bb,q,cr,eF,dG,bp] [260,22725346020,4956398980,9409660520,210741251650,51391132000,813912080020,77727801550,4602536150,201633235540,-60190750945,11903184540,66462348910,1136881412,36869022130,438244308,51636214680],p [D,c,M,U,A,h,y,w,b,i,bf,f,o,b7,bb,q,ec] [12,cn,bS,bV,1671477148,7205505396,g5,dZ,cD,bT,1158876080,ep,11405007324,fP,bW,f8,cS],p [D,c,M,U,h,w,b,i,f,o,b7,bb,q,cr,eF,dH,bp] [140,12236724780,2668830220,5066740280,4482530780,113931681240,27672148000,438260350780,44331720300,113291296300,-32410404355,6409407060,38265707340,713300216,20476728540,109561077,25781449560],p [D,c,M,U,A,h,y,w,b,i,bf,f,o,b7,bb,q,gy] [12,cn,bS,bV,2830353228,9523257556,g5,dZ,cD,bT,bt,ep,12563883404,fP,bW,f8,14485951],p [D,c,M,U,g,d,h,b,i,l,bo,b8,o,b7,bb,cr,iG] [4,br,bl,bj,869093064,1752977232,1688600164,bm,bi,cp,d0,d0,1483916948,cY,bk,bz,1738314120],p [D,c,M,U,A,h,w,b,i,f,bg,o,b7,bb,q,d6,fx] [4,br,bl,bj,639068944,3560711212,505208020,bm,bi,ce,cK,4381107148,cY,bk,cP,869157060,bz],p [D,c,M,U,A,h,w,b,i,f,o,b7,bb,q,ca,dD,bp] [20,cq,bw,bG,13378964935,15905596760,12519574680,fc,bA,gj,26361294380,eP,bB,gg,35298433,254420587,5368080510],p [D,c,M,U,h,w,b,i,cb,f,o,b7,bb,q,ca,dE,bp] [20,cq,bw,bG,640361540,15721716135,fc,bA,1886270285,gj,16184470900,eP,bB,gg,35298433,254420587,5368080510],p [D,c,M,U,A,h,y,w,b,i,bf,f,o,b7,bb,q,eE] [4,br,bl,bj,364013036,2401835132,cK,1374365080,bm,bi,bt,ce,3801669108,cY,bk,cP,bz],p [D,c,M,U,A,h,y,w,b,i,f,o,b7,bb,q,ca,dF] [44,3845827788,838775212,1592404088,13564871056,33952880972,10848028528,15118015880,8696960800,137738967388,13932826380,46453864508,-10186127083,2014385076,12026365164,ej,463550432],p [D,c,M,U,w,b,i,cb,f,o,b7,bb,q,ca,b2,dG,bp] [500,43702588500,9531536500,18095501000,381593976960,98829100000,1565215538500,53517271800,158327572500,384258125540,-115751444125,22890739500,136663240500,1136881412,24698255420,1017682348,131657806880],p [D,c,M,U,h,w,b,i,cb,f,o,b7,bb,q,ca,dH,bp] [260,22725346020,4956398980,9409660520,8324700020,203110206820,51391132000,813912080020,20705204900,82330337700,210398121700,-60190750945,11903184540,71064885060,713300216,254420587,67240840760],p [D,c,M,U,d,b,i,l,b7,bb,ca,bI,dI,W,dJ,d7,dD] [120,10488621240,2287568760,4342920240,105445177520,23718984000,375651729240,5199439680,-27780346590,5493777480,1529855317,194540657620,124473013390,75997234800,137206889025,286007803120,f2],p [D,c,M,U,d,b,i,l,b7,bb,ca,bI,dI,W,dJ,d7,dE] [80,6992414160,1525045840,2895280160,64737883600,15812656000,250434486160,3466293120,-18520231060,3662518320,950417277,126914321040,78117970190,50664823200,92513553365,183723241980,f2],p [D,c,M,U,d,b,i,l,b7,bb,ca,bI,dI,W,dJ,d7,dF] [120,10488621240,2287568760,4342920240,97106825400,23718984000,375651729240,5199439680,-27780346590,5493777480,1529855317,190371481560,116134661270,75997234800,137206889025,273500274940,f2],p [D,c,M,U,d,b,i,l,b7,bb,ca,bI,dI,W,dJ,d7,dG] [480,41954484960,9150275040,17371680960,384258125540,94875936000,1502606916960,20797758720,-111121386360,21975109920,5702503662,761485926240,464538645080,303988939200,550912144130,0xfeb78c03f0,f2],p [D,c,M,U,d,b,i,l,b7,bb,ca,bI,dI,W,dJ,d7,dH] [1040,90901384080,19825595920,37638642080,841592486800,205564528000,3255648320080,45061810560,-240763003780,47612738160,12563883404,1649886173520,0xebf644e3b8,658642701600,1199549311700,2384232969680,f2],p [D,c,M,U,A,h,w,b,i,f,o,b7,bb,q,cv,dD,bp] [60,5244310620,1143784380,2171460120,37136528000,45598884300,40382598680,11859492000,gR,18999308700,77671945820,-13890173295,2746888740,16399588860,141193732,727963328,17163194520],p [D,c,M,U,h,w,b,i,cb,f,o,b7,bb,q,cv,dE,bp] [60,5244310620,1143784380,2171460120,1921084620,48400593560,11859492000,gR,6541271680,18999308700,48553412700,-13890173295,2746888740,16399588860,141193732,727963328,17163194520],p [D,c,M,U,A,h,y,b,i,l,bo,b8,o,b7,bb,cv,dF] [20,cq,bw,bG,13472254410,31547206860,5721064840,fc,bA,bY,1077445000,6871825400,21905535740,eP,bB,86915706,202803314],p [D,c,M,U,w,b,i,cb,f,b8,o,b7,bb,q,cv,dG,bp] [380,33213967260,7243967740,13752580760,300470731480,75110116000,1189563809260,39018583110,111853123170,8475831930,292945680540,-87971097535,17396962020,95388230850,1136881412,727963328,108700231960],p [D,c,M,U,h,w,b,i,cb,f,o,b7,bb,q,cv,dH,bp] [100,8740517700,1906307300,3619100200,3201807700,81274292040,19765820000,313043107700,10295483360,31665514500,80922354500,-23150288825,4578147900,27332648100,356650108,90995416,28605324200],p [D,c,M,U,A,h,y,w,b,e9,eb,h1,b8,o,b7,cc,gw] [4,br,bl,bj,293626394,7075724252,2576470408,554447086,bm,94223276,94223276,7221444,1168614330,4206758980,-607234505,bi,bk],p [D,c,M,U,h,y,b,i,e9,cb,eb,b8,o,bq,db,dc,ea] [4,br,bl,bj,2808743228,612237640,bm,bi,72558944,760258240,289202264,616173864,3510335824,2602884372,924978041,bk,dv],p [D,c,M,U,h,y,b,i,eb,b8,o,eD,bq,db,dc,cG,h2] [4,br,bl,bj,6836701028,2969184416,bm,bi,311774920,750815240,4199913632,267663120,610448996,797056153,bk,35419672,9628592],p [D,c,M,U,g,d,b,i,bf,l,bo,bg,b8,db,dc,cG,fs] [6,e1,dP,dS,17209810,1940845266,1185949200,dR,6571660722,dU,323233500,5395478838,2061547620,2959502755,dW,bz,7440817782],p [D,c,M,U,h,b,i,bf,f,bg,b8,o,bq,db,dc,q,ft] [4,br,bl,bj,1123697244,bm,bi,bt,1051131580,cK,f3,3526549204,2592872064,e6,bk,877816924,bz],p [D,c,M,U,g,d,h,b,i,bf,l,bo,b8,o,db,dc,cr] [4,br,bl,bj,869093064,14663112,1688600164,bm,bi,1738314120,cp,d0,d0,1483916948,e6,bk,bz],p [D,c,M,U,A,h,w,b,i,f,bg,o,db,dc,q,d6,fx] [4,br,bl,bj,639068944,3560711212,505208020,bm,bi,ce,cK,4381107148,e6,bk,cP,869157060,bz],p [D,c,M,U,d,b,i,bf,l,bo,b9,bg,b8,db,dc,cG,ca] [300,26221553100,5718921900,10857300600,203314339045,59297460000,939129323100,291378947190,12998599200,21501865985,5340190985,264433750915,103077381000,67366278445,13734443700,416917606,3720408891]]
@[reducible] def c13:List FQ.C:=[p [D,c,M,U,g,d,b,i,bf,l,bo,bg,b8,o,db,dc,cv] [4,br,bl,bj,239941068,1802691188,bm,bi,4056066280,cp,f3,2946904156,1374365080,325040868,e6,bk,bz],p [t,bs,bc,g,d,iH,b,r,e,j,l,b9,dd,cc,cj,hb,fy] [1,el,eo,1723110959,552748351,267701773,66659372,130998828,en,cS,dv,dz,ey,1156515242,429123411,es,764309118],p [t,bs,bc,g,d,z,r,e,j,l,bo,b9,dd,fz,fC,iI,bu] [12,bS,bV,9750569996,eh,dV,ch,bT,cy,d3,866252564,dA,cn,4465235928,5777280580,cE,bW],p [t,bc,g,d,z,r,e,j,l,bo,b9,dd,cc,cH,J,bu,fy] [12,bV,15527850576,1212604652,dV,ch,bT,cy,d3,866252564,dA,cn,16019797088,cE,bS,bW,cm],p [t,c,bc,h,z,r,e,j,l,hd,fC,cH,J,bu,bv,W,iJ] [2,ek,eu,645599690,559298029,587874342,et,bz,ew,366740087,2221235009,-173276257,er,ez,919016342,ce,1909186860],p [t,c,bc,g,d,b,e,j,l,fC,cH,J,bu,b2,bv,W,iK] [1,ey,eo,660677258,1417633487,eZ,en,cS,dv,dz,78531186,el,es,eW,gc,dz,gl],p [t,c,bc,g,d,z,r,e,j,dk,cH,J,bu,b2,bv,cU,he] [12,cn,bV,gf,eh,dV,ch,bT,cy,fl,cE,bS,bW,dA,5514098052,d3,cm],p [t,c,bc,g,d,z,r,e,j,l,cH,J,bu,bI,W,bv,he] [12,cn,bV,gf,eh,dV,ch,bT,cy,d3,cE,bS,bW,dA,fl,5514098052,cm],p [t,c,d,b,e,j,l,cb,cM,eC,de,bv,eG,eH,dL,b2,gs] [1,ey,784323197,eZ,en,cS,dv,gl,20999,633289291,-346552514,gc,el,eo,es,eW,660677258],p [t,c,g,d,b,e,j,l,de,bv,eG,eH,dL,b2,iL,W,iN] [1,ey,1293987548,1417633487,eZ,en,cS,dv,947435034,gc,el,eo,es,eW,dz,dz,1294008547],p [t,c,g,r,e,j,l,cb,de,bK,bv,eG,eH,dL,b2,W,gA] [3,262215531,1321333517,592974600,9391293231,86915706,129985992,cu,ei,67723657,1378524513,57189219,108573006,137344437,2116494011,1899930870,2863780290],p [t,c,g,d,b,e,j,cM,h5,de,bv,eG,eH,dL,b2,iO,cU] [1,ey,1293987548,123624940,eZ,en,cS,gl,dz,314124744,gc,el,eo,es,eW,1294008547,dv],p [t,c,g,d,b,r,e,j,l,bK,bv,eG,eH,dL,bI,W,iP] [6,e1,2642667034,5581331919,ei,eQ,dR,ej,dU,cE,2757049026,dP,dS,dW,ga,ep,5121258254],p [t,c,bs,g,d,z,r,e,j,l,bv,gC,cf,fD,W,iQ,b2] [12,cn,bS,15527850576,eh,dV,ch,bT,cy,d3,5514098052,cE,bV,bW,fl,cm,dA],p [t,d,h,b,e,j,bC,cd,bD,bE,cw,J,bP,W,fE,eI,hf] [4,3027740920,4225456060,bm,bi,cB,ch,1604952212,dn,bk,eO,bl,bj,g0,e0,cp,5285502060],p [t,d,h,b,e,j,l,bC,cd,bD,bE,cw,J,bP,W,fE,hf] [4,3027740920,4225456060,bm,bi,cB,cp,ch,1604952212,dn,bk,eO,bl,bj,d0,e0,5285502060],p [t,g,d,b,e,j,l,cd,bD,bE,cw,J,bP,b2,W,fE,gD] [1,660677258,1417633487,eZ,en,cS,dv,401238053,29135059,es,78531186,el,eo,eW,dz,dz,gl],p [t,g,z,r,e,j,l,cd,bD,bE,cw,J,bP,b2,W,fE,gA] [12,gf,dV,ch,bT,cy,d3,4814856636,br,bW,cE,bS,bV,dA,fl,cm,eh],p [t,g,d,z,r,e,j,dk,cd,bD,bE,cw,J,bP,b2,cU,hg] [12,gf,eh,dV,ch,bT,cy,fl,4814856636,br,bW,cE,bS,bV,dA,d3,cm]]
@[reducible] def c14:List FQ.C:=[p [B,bh,bn,g,d,h,bL,z,r,e,j,l,b1,cN,bN,hh,h4,cO] [20,bU,bX,fS,go,3783822188,5986856396,g4,e4,bR,cz,cQ,4177440820,bQ,13029326812,1252939881,bZ,fQ],p [B,bn,d,bL,z,e,j,f,b1,cN,bN,hd,gz,fA,J,bO,cO,b2] [2,e3,1359350218,259802324,21023423,200,bx,dQ,336480554,dp,462638994,479683687,540350177,67256489,dY,e5,596282878,902655350],p [B,bn,g,d,z,r,e,j,l,cN,fA,J,bO,cO,bI,cV,W,iU] [6,202971072,3060101592,4772009145,311434459,1687415251,600,173158704,365685876,544561806,325951562,117662058,275802768,1094890143,2723950952,-1094890143,3759696738,3257331703],p [B,bh,bn,g,d,y,b,e,cg,f,b9,b1,cN,fz,gz,hi,iV,bO] [4,b6,b3,1339774168,6587972440,4527736252,be,b5,cs,ct,1672565916,cs,b0,1459853524,584854424,4030173372,576048981,b4],p [B,c,g,d,y,b,r,e,j,f,b9,bN,bK,J,df,iW,hj,dg] [2,dp,fR,533253835,385159830,eT,fa,200,bx,dQ,bF,2476651708,cT,dY,e3,ev,e5,ev],p [B,c,g,d,y,b,r,e,j,f,b9,bN,bK,iX,fF,cf,hk,dg] [2,dp,fR,533253835,385159830,eT,fa,200,bx,dQ,bF,2476651708,cT,ev,dY,e3,e5,ev],p [B,c,g,d,y,b,r,e,j,f,b9,bN,bK,iY,fF,hl,fB,dg] [2,dp,fR,533253835,385159830,eT,fa,200,bx,dQ,bF,2476651708,cT,ev,dY,e3,e5,ev],p [B,g,d,b,r,e,j,f,b9,eC,cN,bK,hm,iZ,j0,hn,j1,dg] [2,406715746,647332979,eT,fa,200,bx,dQ,396123544,613318118,dp,cT,499238974,dY,e3,433058126,e5,290746222],p [B,c,bh,bn,g,d,h,z,r,e,j,f,b1,bN,cA,x,j3,j4] [20,bQ,bU,bX,3400846964,2592542068,2971186908,10009161008,996780296,bR,cz,cQ,3364805540,eS,6799491676,dO,dT,bZ],p [B,c,g,d,bL,z,e,j,l,b1,bN,cA,x,ho,J,df,cI,W] [20,bQ,2404066668,1595761772,1974406612,11005941304,bR,cz,cQ,g9,eS,e4,dO,dT,bU,bX,bZ,11351466564],p [B,c,g,d,z,r,e,j,dk,b9,bN,x,ho,J,df,cI,cU,eJ] [20,bQ,fS,go,g4,e4,bR,cz,12138703828,g9,eS,dO,dT,bU,bX,bZ,cQ,fQ],p [B,c,bh,d,b,e,j,l,x,bH,dK,cf,da,W,h9,b2,gE,ha] [4,b0,b6,5638849404,be,b5,cs,ct,f6,7112702208,gQ,b3,b4,cR,5756204244,fh,f6,f1],p [B,c,bh,g,d,z,r,e,j,l,bN,x,dK,cf,da,W,b2,gF] [20,bQ,bU,fS,go,g4,e4,bR,cz,cQ,eS,dO,dT,bX,bZ,12532322460,g9,fQ],p [B,c,bh,g,h,y,z,r,e,l,cg,bN,x,dK,cf,da,W,j5] [4,b0,b6,23407614384,17743570024,937177520,7548586148,8465906676,b5,ct,cs,19429212792,-10626053760,3656904357,b3,b4,cR,10741492896],p [B,c,bh,g,d,b,e,j,l,x,bH,dK,cf,da,W,bI,cV,j7] [4,b0,b6,f1,5638849404,be,b5,cs,ct,f6,7112702208,gQ,b3,b4,cR,fh,f6,e4],p [B,c,bh,g,d,z,r,e,j,dk,b9,bN,x,dK,cf,da,cU,eJ] [20,bQ,bU,fS,go,g4,e4,bR,cz,12138703828,g9,eS,dO,dT,bX,bZ,cQ,fQ],p [B,c,bn,g,y,b,e,l,cg,f,b1,bJ,x,bC,bH,j8,J,da] [12,eR,dt,1814186948,7884044956,dX,1200,452501232,dr,278870520,2320550812,3959698828,9904863080,2185657036,9439615032,-1728146943,dq,dw],p [B,c,bh,bn,d,b,e,cg,b9,b1,cj,bJ,x,bC,bH,ed,bO,hp] [36,3267370836,705972348,1217826432,1805760810,8255884752,3600,490423410,9107179896,2655237464,1952972216,17080514288,51819372880,10781570540,51722741160,9572671341,1654816608,548528814],p [B,c,bh,bn,d,b,e,f,x,bH,ed,bO,q,gG,dh,b2,gH,eF] [4,b0,b6,b3,3214627548,be,b5,bM,2765441070,7353776868,dB,b4,bF,2188245390,bx,fh,3540318522,4228313118],p [B,c,bh,bn,g,h,y,b,e,f,x,bH,ed,bO,q,gG,dh,j9] [20,bQ,bU,bX,74246343420,101041533664,132620240184,cL,bR,d4,102335168400,213784810440,40015017165,bZ,d2,64046004780,3828916362,7080637044],p [B,c,bh,bn,b,e,f,x,bH,ed,bO,q,dM,b2,gH,ja,jb,jc] [4,b0,b6,b3,be,b5,bM,2819424702,7461744132,1093657125,b4,bF,2819424702,3496316602,5325889194,3598781676,cs,2993945664],p [B,c,bh,bn,g,d,b,e,f,x,bH,bO,q,dM,dh,b2,gH,hq] [2,dp,dY,e3,676521252,1263801162,458660264,200,626616123,460354146,1832155656,e5,504720831,171756306,em,2986114346,847792872,1844732778],p [B,c,bh,bn,g,y,b,e,l,x,bC,bH,ed,bO,dh,bI,cV,W] [4,b0,b6,b3,f1,153724016,be,b5,ct,1585334896,3368351564,4993564520,dB,b4,bx,-7311388968,1008139216,cR],p [B,c,bh,bn,g,d,bL,e,f,x,bH,bO,jd,q,fG,b2,gY,hq] [8,726082408,156882744,270628096,8697700896,12881461592,f0,800,cR,-1352073132,941643192,367737024,1547324415,2018883324,cs,14940265328,1834641056,13568228772],p [B,c,bh,bn,h,y,b,e,f,cj,bJ,x,bH,ed,bO,q,ee,ef] [4,b0,b6,b3,2167833632,654603264,be,b5,bM,7828971672,3899400828,10923325032,8071941480,1499562069,b4,bF,cZ,cs],p [B,c,bh,bn,g,y,b,e,cg,b9,b1,bJ,x,bC,bH,bO,eK,hr] [108,9802112508,2117917044,3653479296,9146963960,75089740876,24767654256,10800,2751170796,3224550948,20264377192,41355264520,108381016544,17986586548,100559132664,4964449824,18478809495,365685876],p [B,c,bh,bn,g,h,y,b,e,f,x,bC,bH,bO,eK,q,dM,dh] [4,b0,b6,b3,23789296,5295110536,co,be,b5,bM,1585334896,2360212348,4993564520,b4,dB,bF,1008139216,bx],p [B,c,bh,bn,g,b,e,f,b9,cj,x,bC,hs,bH,bO,eK,q,fG] [4,b0,b6,b3,3348183104,be,b5,656991650,1192481192,co,-577195680,1278947060,1081265288,4993564520,b4,dB,413201066,bx],p [B,c,bh,bn,h,y,b,e,f,cj,bJ,x,bH,bO,eK,q,ee,ef] [4,b0,b6,b3,2167833632,654603264,be,b5,bM,7828971672,3899400828,10923325032,8071941480,b4,1499562069,bF,cZ,cs],p [B,c,bh,bn,g,h,b,e,f,cj,bJ,x,bH,bO,eK,q,ee,ef] [4,b0,b6,b3,654603264,2167833632,be,b5,bM,8483574936,3899400828,10923325032,8071941480,b4,1499562069,bF,cZ,cs],p [B,bh,bn,g,d,h,z,r,e,j,f,b1,cA,x,gI,di,cI,jf] [20,bU,bX,3400846964,2592542068,2971186908,10009161008,996780296,bR,cz,cQ,3364805540,6799491676,dO,-13029326812,-1815206020,bZ,dT],p [B,bn,g,d,h,z,r,e,j,f,b1,cA,x,gI,di,cI,jg,J] [20,bX,3400846964,2592542068,2971186908,10009161008,996780296,bR,cz,cQ,3364805540,6799491676,dO,-13029326812,-1815206020,bZ,dT,bU]]
@[reducible] def c15:List FQ.C:=[p [B,bh,bn,g,y,b,e,l,cg,f,b1,bJ,x,bC,gI,di,cI,jh] [12,dq,dt,1814186948,7884044956,dX,1200,452501232,dr,278870520,2320550812,3959698828,9904863080,2185657036,8350491420,-1089123612,dw,1728146943],p [B,bh,bn,g,d,h,z,r,e,j,f,b1,cA,x,eL,bD,cI,ji] [60,1176620580,2029710720,10202540892,7777626204,8913560724,30027483024,2990340888,6000,eX,3656858760,10094416620,20398475028,-30492891648,-37272774416,bQ,2758027680,6516847323],p [B,d,bL,b,r,e,j,l,x,bC,eL,bD,cI,J,df,b2,W,jj] [6,5235001275,291429348,340468665,1035512127,600,173158704,365685876,-291429348,1152248577,1788442192,dp,275802768,117662058,202971072,722569140,3759696738,3060101592],p [B,g,d,z,r,e,j,dk,x,eL,bD,cI,ht,J,df,b2,cU,eJ] [60,30601015920,28176101232,9629007996,23388815916,6000,eX,37596967380,-30492891648,-37272774416,bQ,2758027680,6516847323,1176620580,2029710720,1180855896,3656858760,30492891648],p [B,g,d,b,e,j,l,x,bC,eL,bD,cI,ht,J,df,bI,cV,W] [12,6120203184,9120276240,dX,1200,dr,fj,138439248,e4,5019480272,b0,dw,-1035512127,dq,dt,-12237863976,138439248,fk],p [B,bh,bn,g,y,b,e,l,cg,f,b1,bJ,x,bC,eL,bD,cI,jl] [12,dq,dt,1814186948,7884044956,dX,1200,452501232,dr,278870520,2320550812,3959698828,9904863080,2185657036,8713532624,b0,dw,1728146943],p [B,bh,bn,g,d,z,r,e,j,f,b1,cN,bJ,cA,x,bC,jm,cI] [8,156882744,270628096,2221770730,4215550042,676571843,250152773,800,230878272,487581168,1345922216,148554224,727834663,1130530063,-292948290,1440707262,577528184,367737024],p [t,bs,bc,g,d,h,bL,z,r,e,j,l,b1,dd,cc,hh,hb,cO] [20,bw,bG,cx,d5,ds,dx,d1,cF,bA,bt,bY,du,cq,13042973136,1260916463,bB,cm],p [t,bc,g,d,h,bL,z,r,e,j,l,b1,cH,J,bu,cO,eM,di] [20,bG,cx,d5,ds,dx,d1,cF,bA,bt,bY,du,cC,bw,bB,cm,fN,fO],p [t,bc,g,d,h,bL,z,r,e,j,l,b1,cH,J,bu,cO,cd,bD] [20,bG,cx,d5,ds,dx,d1,cF,bA,bt,bY,du,cC,bw,bB,cm,gP,gi],p [t,bc,g,d,h,bL,z,r,e,j,l,b1,cH,J,bu,cO,hu,gJ] [20,bG,cx,d5,ds,dx,d1,cF,bA,bt,bY,du,cC,bw,bB,cm,dm,cq],p [t,bc,g,d,z,r,e,j,l,cH,J,bu,cO,bI,cV,W,eM,di] [20,bG,cx,d5,d1,cF,bA,bt,bY,cC,bw,bB,cm,fd,cX,fW,fN,fO],p [t,bc,g,d,z,r,e,j,l,cH,J,bu,cO,bI,cV,W,cd,bD] [20,bG,cx,d5,d1,cF,bA,bt,bY,cC,bw,bB,cm,fd,cX,fW,gP,gi],p [t,bc,g,d,z,r,e,j,l,cH,J,bu,cO,bI,cV,W,hu,gJ] [20,bG,cx,d5,d1,cF,bA,bt,bY,cC,bw,bB,cm,fd,cX,fW,dm,cq],p [t,bs,bc,g,d,b,e,l,cg,b9,b1,dd,cj,fz,fC,hi,jn,bu] [4,bl,bj,8523033940,6122268208,bm,bi,cp,cB,2185578336,cB,br,4044250108,1488411976,581278752,4033444324,578348729,bk],p [t,c,g,d,b,r,e,j,l,bo,b9,cc,bK,J,bP,jo,hv,dg] [6,e1,7763925288,460073665,ei,eQ,dR,ej,dU,433126282,ga,7485467482,cE,dP,dS,cu,dW,cu],p [t,c,g,d,b,r,e,j,l,bo,b9,cc,bK,jp,fH,cf,hw,dg] [6,e1,7763925288,460073665,ei,eQ,dR,ej,dU,433126282,ga,7485467482,cE,cu,dP,dS,dW,cu],p [t,c,g,d,b,r,e,j,l,bo,b9,cc,bK,jr,fH,hx,dL,dg] [6,e1,7763925288,460073665,ei,eQ,dR,ej,dU,433126282,ga,7485467482,cE,cu,dP,dS,dW,cu],p [t,g,d,b,r,e,j,f,b9,eC,dd,bK,hm,js,jt,hy,ju,dg] [6,5841979466,1897581701,ei,eQ,dR,ej,dU,1357971950,1921945822,e1,cE,1437508036,dP,dS,1290990828,dW,880902198],p [t,c,bs,bc,g,d,h,z,r,e,j,f,b1,cc,cA,x,jv,jw] [20,cq,bw,bG,fZ,g1,g3,fU,fV,bA,bt,bY,g7,dm,gk,cX,cC,bB],p [t,c,g,h,bL,z,e,j,l,cc,cA,x,gK,J,bP,bE,W,jy] [8,699241416,7636579448,230901392,1175580692,4879901148,25043448616,231775216,346629312,5136262764,3230583374,-4406164066,922144661,152504584,289528016,366251832,5066482320,515262438],p [t,c,g,d,z,r,e,j,l,bo,b1,cc,x,gK,J,bP,bE,jz] [28,2447344956,26442406232,18262639996,3454079480,8988509080,87652070156,811213256,1213202592,7665240012,dA,4065723300,-8465976044,2068239949,533766044,1013348056,1281881412,9789245112],p [t,c,g,d,z,r,e,j,dk,b9,cc,x,gK,J,bP,bE,cU,eJ] [20,cq,cx,d5,d1,cF,bA,bt,12212934404,fd,dm,cX,cC,bw,bG,bB,bY,cm],p [t,c,bs,d,b,e,l,cg,cj,x,bv,gC,cf,fD,W,bI,cV,jA] [4,br,bl,7154534892,bm,bi,cp,cB,5076516792,4033444324,9904921332,-578348729,bj,bk,d0,1269199260,3917556716,10136579376],p [t,c,bs,g,d,z,r,e,j,dk,b9,cc,x,gC,cf,fD,cU,eJ] [20,cq,bw,cx,d5,d1,cF,bA,bt,12212934404,fd,dm,cX,cC,bG,bB,bY,cm],p [t,c,bc,g,y,b,e,l,cg,f,b1,bJ,x,bC,bv,jB,J,fD] [12,cn,bV,11214253810,7868459018,cD,bT,244846983,cy,275096985,2349843170,3965933942,9895621480,2204711492,9441605244,-1735046187,bS,bW],p [t,c,bs,bc,g,bL,b,e,cg,b1,bJ,x,bv,eg,bu,hp,b2,jC] [156,13635207612,2973839388,5645796312,79623300640,6485059924,30834679200,488347248012,1529345124,26432439632,105758053784,300837364860,250325789260,46477773135,7141910724,2990271588,221050486396,5201814768],p [t,c,bs,bc,g,h,y,b,e,cg,b1,bJ,x,bC,bv,eg,bu,jD] [4,br,bl,bj,3792495044,326462644,2568409232,bm,bi,cB,728870616,1267567540,3189719612,843724712,3147201748,578348729,bk,cp],p [t,c,bs,bc,h,y,b,e,f,x,bv,eg,bu,q,gG,dM,dh,jE] [60,5244310620,1143784380,2171460120,576359492844,581238934984,11859492000,gR,18999308700,308918773260,645408036780,120837732915,2746888740,16399588860,102973344400,90306298640,11563913022,21389511924],p [t,c,bs,bc,g,b,e,l,bo,b1,x,bC,bv,eg,bu,dM,dh,jF] [884,77266176468,16851756532,31992845768,135700233592,174729848800,2767301072068,38302538976,771796368672,443880888344,91496193156,113607494932,589197609476,107877448453,40470827436,504092379420,3128470208,19354220952],p [t,c,bs,bc,g,bL,b,e,f,bJ,x,bv,eg,bu,q,jG,fG,b2] [4,br,bl,bj,7102770618,107744500,bm,bi,ce,2268867936,6119421268,5001403476,e6,bk,cP,625978734,bz,8130570866],p [t,c,bs,bc,h,y,b,e,f,cj,bJ,x,bv,eg,bu,q,ee,ef] [12,cn,bS,bV,6548194188,11318243092,cD,bT,ep,14267099252,11765341628,32911243764,24275219068,4516348779,bW,f8,dZ,cy]]
@[reducible] def c16:List FQ.C:=[p [t,c,bs,bc,g,y,b,e,cg,b9,b1,bJ,x,bC,bv,bu,eN,hr] [12,cn,bS,bV,10629967648,8212030380,cD,bT,318777048,357167388,2317899444,4434677000,11449337484,2037512736,10674065020,bW,1966132395,28885776],p [t,c,bs,bc,g,h,y,b,e,f,x,bC,bv,bu,eN,q,dM,dh] [4,br,bl,bj,3171455480,5307194016,cK,bm,bi,ce,1581685396,2376612436,5001403476,bk,e6,cP,1002247356,bz],p [t,c,bs,bc,g,b,e,f,b9,cj,x,bC,hs,bv,bu,eN,q,fG] [4,br,bl,bj,6476791884,bm,bi,678532434,1176176292,cK,-579438040,1296050718,1080561718,5001403476,bk,e6,505217778,bz],p [t,c,bs,bc,h,y,b,e,f,cj,bJ,x,bv,bu,eN,q,ee,ef] [12,cn,bS,bV,6548194188,11318243092,cD,bT,ep,14267099252,11765341628,32911243764,24275219068,bW,4516348779,f8,dZ,cy],p [t,c,bs,bc,g,h,b,e,f,cj,bJ,x,bv,bu,eN,q,ee,ef] [12,cn,bS,bV,11318243092,6548194188,cD,bT,ep,25585342344,11765341628,32911243764,24275219068,bW,4516348779,f8,dZ,cy],p [t,bs,bc,g,d,h,z,r,e,j,f,b1,cA,x,eM,di,bE,jI] [20,bw,bG,fZ,g1,g3,fU,fV,bA,bt,bY,g7,gk,cX,fN,fO,bB,cC],p [t,bc,g,d,h,z,r,e,j,f,b1,cA,x,eM,di,bE,jJ,J] [20,bG,fZ,g1,g3,fU,fV,bA,bt,bY,g7,gk,cX,fN,fO,bB,cC,bw],p [t,bs,bc,g,y,b,e,l,cg,f,b1,bJ,x,bC,eM,di,bE,jK] [12,bS,bV,11214253810,7868459018,cD,bT,244846983,cy,275096985,2349843170,3965933942,9895621480,2204711492,8392743120,-1048862124,bW,1735046187],p [t,bs,bc,g,d,h,z,r,e,j,f,b1,cA,x,cd,bD,bE,jL] [20,bw,bG,fZ,g1,g3,fU,fV,bA,bt,bY,g7,gk,cX,gP,gi,bB,cC],p [t,g,d,b,e,j,x,cd,bD,bE,cw,J,bP,b2,W,gE,eI,gL] [4,e0,fg,bm,bi,cB,ch,6890538268,dn,bk,eO,bl,bj,fi,g0,ch,cp,cF],p [t,g,d,b,e,j,l,x,cd,bD,bE,cw,J,bP,b2,W,gE,gL] [4,e0,fg,bm,bi,cB,cp,ch,6890538268,dn,bk,eO,bl,bj,fi,d0,ch,cF],p [t,d,b,r,e,j,l,x,cd,bD,bE,cw,J,bP,b2,W,gF,dM] [20,2363114924,3898262072,54901928,bA,bt,bY,109383876,8243528812,gi,bB,-1705416601,bw,bG,18569097068,fW,12830491604,12939875480],p [t,g,d,b,e,j,l,x,cd,bD,bE,cw,J,bP,b2,W,gF,gD] [4,e0,fg,bm,bi,cB,cp,-1266620580,-928288948,dn,bk,630779889,bl,bj,fi,d0,ce,3909413608],p [t,d,b,e,l,cg,cj,x,cd,bD,bE,cw,J,bP,bI,cV,W,hg] [4,7154534892,bm,bi,cp,cB,5076516792,4033444324,9671840860,dn,bk,-578348729,bl,bj,1269199260,3917556716,d0,10136579376],p [t,bs,bc,g,y,b,e,l,cg,f,b1,bJ,x,bC,cd,bD,bE,jM] [12,bS,bV,11214253810,7868459018,cD,bT,244846983,cy,275096985,2349843170,3965933942,9895621480,2204711492,8742363828,br,bW,1735046187],p [t,bs,bc,g,d,z,r,e,j,f,b1,dd,bJ,cA,x,bC,gJ,bE] [24,457513752,868584048,25663054202,12191522898,2587833219,986134293,75130345848,695325648,1039887936,4373223696,376051160,2219899087,3172747863,-886274298,4266385998,1721673088,1098755496]]
@[reducible] def c17:List FQ.C:=[p [B,c,g,d,h,bL,r,e,j,l,b1,bN,de,bK,J,df,jN,hj,dj] [5,fe,f5,g2,gp,fX,eU,500,eV,f7,fT,2803530198,gh,gm,fo,fY,e2,f4,e2],p [B,c,g,d,h,bL,r,e,j,l,b1,bN,de,bK,jO,fF,cf,hk,dj] [5,fe,f5,g2,gp,fX,eU,500,eV,f7,fT,2803530198,gh,gm,e2,fo,fY,f4,e2],p [B,c,g,d,h,bL,r,e,j,l,b1,bN,de,bK,jQ,fF,hl,fB,dj] [5,fe,f5,g2,gp,fX,eU,500,eV,f7,fT,2803530198,gh,gm,e2,fo,fY,f4,e2],p [B,g,d,h,bL,r,e,j,l,b1,cN,de,bK,df,jR,jS,hn,jT,dj] [5,f5,g2,gp,fX,eU,500,eV,f7,fT,fe,gh,gm,91596979,fo,77545581,3257331703,f4,e2],p [t,c,g,d,h,bL,b,r,e,j,l,b1,cc,bK,J,bP,jU,hv,dj] [20,cq,cx,gn,ds,dx,gd,g6,bA,bt,bY,du,dm,gb,bw,bG,cu,bB,cu],p [t,c,g,d,h,bL,b,r,e,j,l,b1,cc,bK,jV,fH,cf,hw,dj] [20,cq,cx,gn,ds,dx,gd,g6,bA,bt,bY,du,dm,gb,cu,bw,bG,bB,cu],p [t,c,g,d,h,bL,b,r,e,j,l,b1,cc,bK,jW,fH,hx,dL,dj] [20,cq,cx,gn,ds,dx,gd,g6,bA,bt,bY,du,dm,gb,cu,bw,bG,bB,cu],p [t,g,d,h,bL,b,r,e,j,l,b1,dd,bK,bP,jX,jY,hy,jZ,dj] [20,cx,gn,ds,dx,gd,g6,bA,bt,bY,du,cq,gb,375711533,bw,348108507,13042973136,bB,cu],p [t,g,d,b,e,j,l1,x,cd,bD,bE,cw,J,bP,b2,W,eI,l2,gL] [4,e0,fg,bm,bi,cB,ch,ch,6890538268,dn,bk,eO,bl,bj,fi,g0,cp,ch,cF],p [t,g,z,r,e,j,hA,bJ,cd,bD,bE,cw,J,bP,b2,W,eI,hB,gu] [3,3379787993,520142436,1113117036,9391293231,86915706,1506523953,502174651,-804984445,ey,137344437,-42685701,57189219,108573006,306818895,1639958886,129985992,1506523953,1357256337],p [t,g,d,b,e,j,hA,x,cd,bD,bE,cw,J,bP,b2,W,eI,hB,gD] [4,e0,fg,bm,bi,cB,ce,-1266620580,-928288948,dn,bk,630779889,bl,bj,fi,g0,cp,ce,3909413608]]
end _F551_1
private theorem _k17:FQ.allOk 1 _F551_1.c0=true:=by decide +kernel
private theorem _k18:FQ.allOk 2 _F551_1.c1=true:=by decide +kernel
private theorem _k19:FQ.allOk 3 _F551_1.c2=true:=by decide +kernel
private theorem _k20:FQ.allOk 4 _F551_1.c3=true:=by decide +kernel
private theorem _k21:FQ.allOk 5 _F551_1.c4=true:=by decide +kernel
private theorem _k22:FQ.allOk 6 _F551_1.c5=true:=by decide +kernel
private theorem _k23:FQ.allOk 7 _F551_1.c6=true:=by decide +kernel
private theorem _k24:FQ.allOk 8 _F551_1.c7=true:=by decide +kernel
private theorem _k25:FQ.allOk 9 _F551_1.c8=true:=by decide +kernel
private theorem _k26:FQ.allOk 15 _F551_1.c9=true:=by decide +kernel
private theorem _k27:FQ.allOk 16 _F551_1.c10=true:=by decide +kernel
private theorem _k28:FQ.allOk 16 _F551_1.c11=true:=by decide +kernel
private theorem _k29:FQ.allOk 16 _F551_1.c12=true:=by decide +kernel
private theorem _k30:FQ.allOk 16 _F551_1.c13=true:=by decide +kernel
private theorem _k31:FQ.allOk 17 _F551_1.c14=true:=by decide +kernel
private theorem _k32:FQ.allOk 17 _F551_1.c15=true:=by decide +kernel
private theorem _k33:FQ.allOk 17 _F551_1.c16=true:=by decide +kernel
private theorem _k34:FQ.allOk 18 _F551_1.c17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71PX248plainx0q3:Rules53 .p 256 ⟨1639042483,1409712351,-1578935326,345170709,942671349,-510021932,-316055226,0,90760301,5000,28859784,60947646,-455723682,100,19610343,33828512,45967128⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x0:=h.pay.pole.1;have x2:=h.pay.floor;have x3:=h.pay.pos;have x4:=h.q.he.1;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have x9:=h.q.hL;have u0:=h.q.hi;have u1:=h.q.hr;have u3:=h.q.hX;have u5:=h.limit;have u6:=h.cz;have u7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q4,q3,y4,w1⟩|⟨q4,q3,y4,w1,w6⟩|⟨q4,q3⟩|⟨q4,q3,y4⟩|⟨q4,q3⟩|⟨q4,q3,y4⟩|⟨q4,q3,y4⟩|⟨q4,q3⟩
  ·exact FQ.g15 _k26 0 x8 u0 x6 u1 u7 h.so u6 x3 x0 un ezr q4 q3 y4 w1
  ·exact FQ.g15 _k26 1 x8 u0 x6 u1 u7 h.so x3 x0 un ezr q4 q3 y4 w1 w6
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·exact False.elim (FQ.f8 _k24 0 x4 x6 x7 h.b0 h.so az hz.hw q4 q0)
   ·rcases h.cash67 with q1|⟨q1,q9⟩
    ·exact False.elim (FQ.f1 _k17 0 q0 q1)
    ·exact FQ.g16 _k27 0 x8 x9 u3 x4 x7 u1 u7 u6 x2 ezr erz az hz.hw q4 q3 q9
   ·rcases h.zeros60 with ⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩
    ·rcases h.cash67 with q2|⟨q2,y3⟩
     ·exact False.elim (FQ.f1 _k17 0 q1 q2)
     ·exact FQ.g16 _k27 1 x8 x9 u3 x4 x7 u1 u7 u6 av ezr erz hz.hw q4 q3 q0 y3
    ·exact FQ.g16 _k27 2 x8 x9 u3 x4 u7 u6 u5 x0 un uv ez ezr q4 q3 q0 q9
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,y3⟩|q2|q2|q2
     ·exact False.elim (FQ.f1 _k17 1 q1 q2)
     ·exact False.elim (FQ.f3 _k19 0 q9 q2)
     ·exact FQ.g16 _k27 3 x8 x9 u3 x4 x6 u1 u7 u6 ut erz q4 q3 q1 y8 y0 q2
     ·exact FQ.g16 _k27 4 x8 x9 u3 x4 x6 u1 u7 u6 u5 ut ez erz q4 q3 q1 q2
     ·exact FQ.g16 _k27 5 x8 x9 u3 x4 x7 u7 u6 u5 x0 un ezr erz hz.hw q4 q3 q2
     ·exact FQ.g16 _k27 6 x8 x9 u3 x4 x7 u7 u6 ut ezr erz hz.hw q4 q3 q1 y8 q2
     ·exact FQ.g16 _k27 7 x8 x9 u3 x4 x7 u7 u6 u5 x0 un ezr erz hz.hw q4 q3 q2
     ·exact FQ.g16 _k27 8 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q2
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,y3⟩|q2|q2|q2
     ·exact False.elim (FQ.f1 _k17 1 q1 q2)
     ·exact False.elim (FQ.f3 _k19 0 q9 q2)
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k17 1 q1 q5)
      ·exact False.elim (FQ.f3 _k19 0 q9 q5)
      ·exact FQ.g16 _k27 9 x8 x9 u3 x4 x6 u1 u7 u6 ut erz q4 q3 q1 y0 q2 q5
      ·exact FQ.g16 _k27 10 x8 x9 u3 x4 u1 u7 u6 ut erz hz.hw q4 q3 q1 y0 q2 y9
      ·exact FQ.g16 _k27 11 x8 x9 u3 x4 u1 u7 u6 ut erz hz.hw q4 q3 q1 y0 q2 q5
      ·exact FQ.g16 _k27 12 x8 x9 u3 x4 u1 u7 u6 ut ezr erz q4 q3 q1 y0 q2 q5
      ·exact FQ.g16 _k27 13 x8 x9 u3 x4 x6 u1 u7 u6 ut erz q4 q3 q1 y0 q2 q5
     ·exact FQ.g16 _k27 14 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q2
     ·exact FQ.g16 _k27 15 x8 x9 u3 x4 u1 u7 u6 u5 ut ez erz q4 q3 q1 q2 y3
     ·exact FQ.g16 _k27 16 x8 x9 u3 x4 x6 u1 u7 u6 ut ez erz q4 q3 q1 y0 q2
     ·exact FQ.g16 _k27 17 x8 x9 u3 x4 x6 u1 u7 u6 u5 ut ez erz q4 q3 q1 q2
     ·exact FQ.g16 _k27 8 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q2
    ·exact FQ.g16 _k27 18 x8 x9 u3 x4 x6 u1 u7 u6 ut ez erz q4 q3 q1 y8 y0
    ·rcases h.vCases with q2|⟨q2,y3,t2,t1,t9,t8⟩
     ·rcases h.alignedZero73 q1 q9 with ⟨q5,alignedPay⟩|⟨⟨q5,y9⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k27 19 x8 x9 u3 x4 x6 u1 u7 u6 ut erz q4 q3 q1 y0 q5 q7
       ·exact FQ.g16 _k27 14 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q7
      ·rcases alignedPay with q7|⟨q7,t4⟩
       ·exact FQ.g16 _k27 20 x8 x9 u3 u1 u7 u6 ut erz hz.hw q4 q3 q1 y0 q2 y9 q7
       ·exact FQ.g16 _k27 21 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 t4
      ·exact FQ.g16 _k27 22 x8 x9 u3 x4 x6 x7 u1 u7 u6 ut erz q4 q3 q1 y0 q5
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k27 23 x8 x9 u3 u1 u7 u6 ut erz hz.hw q4 q3 q1 y0 q2 q5 q7
       ·exact FQ.g16 _k27 24 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q7
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k27 25 x8 x9 u3 x4 x6 u1 u7 u6 ut erz q4 q3 q1 y0 q5 q7
       ·exact FQ.g16 _k27 8 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q7
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact FQ.g16 _k27 26 x8 x9 u3 u0 u7 u6 x0 q4 q3 q0 y0 q2 y3 t8 ve vr
    ·rcases h.vCases with q2|⟨q2,y3,t2,t1,t9,t8⟩
     ·rcases h.alignedZero73 q1 q9 with ⟨q5,alignedPay⟩|⟨⟨q5,y9⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k27 27 x8 x9 u3 x4 x6 u1 u7 u6 ut erz q4 q3 q1 y0 q5 q7
       ·exact FQ.g16 _k27 14 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q7
      ·rcases alignedPay with q7|⟨q7,t4⟩
       ·exact FQ.g16 _k27 28 x8 x9 u3 u1 u7 u6 re ut hz.hw q4 q3 q1 y0 q2 y9 q7
       ·exact FQ.g16 _k27 29 x8 x9 u3 x7 u1 u7 u6 u5 re ut hz.hw q4 q3 q1 q2 q7
      ·exact FQ.g16 _k27 30 x8 x9 u3 x4 x7 u1 u7 u6 ut hz.hw q4 q3 q1 y0 q2 q5
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k27 31 x8 x9 u3 u1 u7 u6 re ut hz.hw q4 q3 q1 y0 q2 q5 q7
       ·exact FQ.g16 _k28 0 x8 x9 u3 x7 u1 u7 u6 u5 re ut hz.hw q4 q3 q1 q2 q7
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k28 1 x8 x9 u3 x4 x6 u1 u7 u6 ut erz q4 q3 q1 y0 q5 q7
       ·exact FQ.g16 _k27 8 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q7
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact FQ.g16 _k28 2 x8 x9 u3 u0 u7 u6 x0 q4 q3 y0 q2 y3 t8 ve vr vw
  ·exact FQ.g16 _k28 3 x8 x9 u3 x7 u1 u7 x2 re rb ezr erz az hz.hw q4 q3 y4
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·exact False.elim (FQ.f8 _k24 1 x4 x6 x7 h.b0 h.so az hz.hw q4 q0)
   ·rcases h.cash67 with q1|⟨q1,q9⟩
    ·exact False.elim (FQ.f1 _k17 0 q0 q1)
    ·exact FQ.g16 _k28 4 x8 x9 u3 x4 x7 u1 u7 u6 x2 ezr erz az hz.hw q4 q3 q9
   ·rcases h.zeros60 with ⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩
    ·exact FQ.g16 _k28 5 x8 x9 u3 x7 u1 u7 u6 re ezr erz az hz.hw q4 q3 q0 q9
    ·exact FQ.g16 _k28 6 x8 x9 u3 x4 u7 u6 u5 x0 un uv ez ezr q4 q3 q0 q9
    ·exact FQ.g16 _k28 7 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 y0
    ·exact FQ.g16 _k28 8 x8 x9 u3 x4 u1 u7 u6 u5 x0 un ez ezr erz q4 q3 y0
    ·exact FQ.g16 _k28 9 x8 x9 u3 x4 x6 u1 u7 u6 ut ez erz q4 q3 q1 y8 y0
    ·exact FQ.g16 _k28 10 x8 x9 u3 x7 u7 u6 u5 x0 un uv ez ezr q4 q3 q0 y0
    ·exact FQ.g16 _k28 11 x8 x9 u3 x7 u7 u6 u5 x0 un uv ez ezr erz q4 q3 y0
  ·exact FQ.g15 _k26 2 x8 x9 u0 u7 u6 x3 ut uv uk ez kz kwz q4 q3 y4
  ·exact FQ.g15 _k26 3 x8 x9 u3 u0 u7 x3 ut uv uk ez kz kwz q4 q3 y4
  ·exact FQ.g15 _k26 4 x8 x9 u3 u0 u7 u6 x3 ut uv uk ez kz kwz q4 q3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x3:=h.pay.pos;have x5:=h.q.he.2;have u0:=h.q.hi;have u3:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q4,q3⟩|⟨q4,q3,y4⟩|⟨q4,q3,y4⟩|⟨q4,q3⟩
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k28 12 h.q.hL u3 x5 u0 h.bi h.so h.cz x3 ut uv uk cm hg ie q3 q0
   ·exact FQ.g17 _k31 0 h.q.hL u3 x5 u0 h.q.hv.1 h.q.ha h.b0 h.so h.cz x3 h.pay.pole.1 av cm hg q4 q3 q0
  ·exact FQ.g16 _k28 13 h.q.hL u3 x5 u0 h.q.hv.2 h.bi h.so h.cz x3 ut uv cm gr her q3 y4
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k28 14 u3 x5 u0 h.bi h.so h.cz x3 ut uv cm hg ie q4 q3 y4 q0
   ·rcases h.vCases with q1|⟨q1,q9,y8,y0,w3,t6⟩
    ·exact FQ.g17 _k31 1 u3 u0 h.q.ha h.b0 h.cz x3 ut av cm hg ef her q4 q3 y4 q0 q1
    ·rcases step53 r (257) with q2|q2
     ·exact False.elim (FQ.f5 _k21 0 hg q4 q0 q9 y0 q2)
     ·exact FQ.g17 _k31 2 u3 x5 u0 h.b0 h.so h.cz x3 h.pay.pole.1 cm q4 q3 y4 q0 q1 q9 t6 q2
  ·exact FQ.g17 _k31 3 h.q.hL u3 x5 u0 h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw q4 q3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x0:=h.pay.pole.1;have x3:=h.pay.pos;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x8:=h.q.hc;have u0:=h.q.hi;have u6:=h.cz;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k34 0 x8 x5 u0 x6 h.q.ha u9 u6 x3 x0 av hg hk hs hL hX wax0 wax1 q0
    ·exact FQ.g17 _k31 4 x8 x5 u0 h.q.hv.2 h.bi u9 u6 x3 ut uv hg hs hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k34 1 x8 x5 u0 x6 h.q.ha u9 u6 x3 x0 av hg hk hs wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k31 5 x8 x5 u0 h.q.hv.2 h.bi u9 u6 x3 ut uv hg hs wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k34 2 x8 x5 u0 x6 h.q.ha u9 u6 x3 x0 av hg hk hs wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k31 6 x8 x5 u0 h.q.hv.2 h.bi u9 u6 x3 ut uv hg hs wax0 wax1 wax2 wax3 q0
   ·rcases h.vCases with q0|⟨q0,q8,y1,y6,t5,m0⟩
    ·exact FQ.g16 _k28 15 x8 u0 h.q.hs h.bi u6 x3 x0 re uk ur hs q6 wax0 wax1 wax2 q0
    ·have vr:=hv q0
     exact FQ.g16 _k28 16 x8 x5 u0 h.bi u9 u6 x3 x0 hs q6 wax0 wax1 wax2 q0 m0 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g18 _k34 3 x5 u0 x6 h.q.ha u9 u6 x3 x0 av cm hk hs hX lmu xmu q6 y q0
   ·exact FQ.g17 _k31 7 x5 u0 h.bi u9 u6 x3 ut uv ue cm hs rv lmu xmu q6 y q0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x0:=h.pay.pole.1;have x2:=h.pay.floor;have x3:=h.pay.pos;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have x9:=h.q.hL;have u0:=h.q.hi;have u2:=h.q.ha;have u3:=h.q.hX;have u6:=h.cz;have u7:=h.bi;have u8:=h.b0;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,y5⟩|⟨q6,y5⟩|⟨q6,y5⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k24 2 x6 x7 u2 u8 u9 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k24 3 x6 x7 u2 u8 u9 hg hw high.eq wax0)
   ·rcases h.uCases with q0|⟨q0,q8,y1,y6,t5⟩
    ·rcases step53 r (255) with q1|q1
     ·exact False.elim (FQ.f8 _k24 4 x6 x7 u2 u8 u9 hg high.eq wax0 q1)
     ·exact FQ.g16 _k28 17 x8 u3 x5 x6 u8 u9 u6 x3 x0 hw q6 wax0 wax1 wax2 q0 q1
    ·exact False.elim (FQ.f8 _k24 5 x6 x7 u8 u9 hg hw high.eq wax0 y1)
   ·exact FQ.g17 _k31 8 x8 x9 u3 x5 u0 x6 u8 u9 u6 x3 ut av hg la high.eq wax0 wax1
   ·rcases h.uCases with q0|⟨q0,q8,y1,y6,t5⟩
    ·exact FQ.g17 _k31 9 x8 x5 u0 u2 u8 u6 x3 x0 av hg la high.eq wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k31 10 x8 x5 u0 u8 u9 u6 x3 um uv hg high.eq wax0 wax1 wax2 wax3 q8 y1
   ·rcases h.uCases with q0|⟨q0,q8,y1,y6,t5⟩
    ·rcases step53 r (179) with q1|q1
     ·rcases step53 i (0) with q2|q2
      ·exact False.elim (FQ.f8 _k24 6 x6 u2 u8 u9 hg high.eq wax0 q1 q2)
      ·rcases step53 r (178) with q5|q5
       ·exact False.elim (FQ.f8 _k24 7 x6 x7 u2 u8 u9 hg high.eq wax0 q5)
       ·rcases step53 w (333) with q7|q7
        ·exact FQ.g16 _k28 18 x8 x9 x5 x7 u7 u6 x3 x0 q6 wax0 wax1 wax2 q0 q2 q5 q7
        ·exact False.elim (FQ.f6 _k22 0 x6 x7 u8 u9 wax0 q1 q7)
     ·rcases h.vCases with q2|⟨q2,y3,t2,t1,t9,t8⟩
      ·rcases h.highCash64 high with ⟨q5,y9⟩|q5|⟨q5,y9,w0,w4⟩|⟨q5,y9,w0,w4⟩
       ·rcases splitGap53 h.q.hp (by decide) (89) with q7|q7
        ·exact False.elim (FQ.f2 _k18 0 x5 q1 q7)
        ·exact FQ.g16 _k28 19 x8 x9 u0 u7 u9 u6 x3 q6 wax0 wax1 wax2 q0 q1 q2 q5 q7
       ·rcases splitGap53 h.q.hp (by decide) (89) with q7|q7
        ·exact False.elim (FQ.f2 _k18 0 x5 q1 q7)
        ·exact FQ.g17 _k31 11 x8 x9 u0 u7 u6 x3 x0 high.eq q6 wax0 wax1 wax2 q0 q1 q2 q5 q7
       ·exact FQ.g17 _k31 12 x8 x9 x5 u0 u8 u9 u6 x3 x0 hg high.eq wax0 wax1 wax2 q0 q2 y9
       ·exact FQ.g17 _k31 13 x8 x9 x5 x6 x7 u8 u9 u6 x0 x2 hg high.eq wax0 wax1 wax2 q0 w0
      ·rcases step53 r (180) with q5|q5
       ·exact False.elim (FQ.f5 _k21 1 hg high.eq wax0 y3 t1 q5)
       ·exact FQ.g17 _k31 14 x8 x9 x5 u0 u7 u6 x3 x0 high.eq q6 wax0 wax1 wax2 q0 q2 y3 q5
    ·exact FQ.g17 _k31 15 x8 x9 x5 u0 u8 u9 u6 x3 um uv hg high.eq wax0 wax1 wax2 q8 y1
   ·exact FQ.g17 _k31 16 x8 u3 x5 x7 u7 u6 x0 x2 ut av lm high.eq high.w2 q6 wax0 wax1 wax2
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,y1,y6⟩|⟨q0,q8,y1,y6⟩|⟨q0,q8,y1,y6,t5⟩|⟨q0,q8,y1,y6,t5⟩
     ·rcases h.cash67 with q1|⟨q1,q9⟩
      ·exact False.elim (FQ.f1 _k17 0 q0 q1)
      ·exact FQ.g17 _k31 17 x8 x9 u3 u0 u7 u6 x2 uv av ie lm high.eq high.w2 q6 wax0 wax1 q9
     ·rcases splitGap53 h.q.hp (by decide) (84) with q1|q1
      ·exact False.elim (FQ.f6 _k22 1 x5 x6 x7 u2 hg lm q1)
      ·rcases h.vCases with q2|⟨q2,y3,t2,t1,t9,t8⟩
       ·rcases step53 r (170) with q5|q5
        ·exact False.elim (FQ.f5 _k21 2 u2 hg high.eq q8 q1 q5)
        ·rcases step53 e (0) with q7|q7
         ·exact FQ.g17 _k31 18 x8 x9 u3 u0 u7 u6 ut high.eq q6 wax0 wax1 q0 q8 y6 q2 q5 q7
         ·rcases step53 p (2078) with y2|y2
          ·exact FQ.g17 _k31 19 x8 x9 u3 x5 x6 x7 u7 u6 ut high.eq q6 wax0 wax1 q0 q8 y6 y2
          ·rcases step53 k (277) with t0|t0
           ·exact FQ.g17 _k31 20 x8 x9 u3 u7 u6 ut high.eq q6 wax0 wax1 q0 y1 q2 q5 q7 y2 t0
           ·exact FQ.g17 _k31 21 x8 x9 u3 x5 u0 u7 u6 ut high.eq q6 wax1 q0 y1 y6 q2 q5 t0
       ·exact FQ.g17 _k31 22 x8 x9 u3 x5 x7 u7 u6 x0 high.eq high.w2 q6 wax0 wax1 y6 q2 y3 t8
     ·rcases h.vCases with q1|⟨q1,q9,y8,y0,w3,t6⟩
      ·rcases step53 b (0) with q2|q2
       ·rcases step53 i (0) with q5|q5
        ·rcases step53 k (277) with q7|q7
         ·exact False.elim (FQ.f8 _k24 8 lm high.eq q6 wax0 q8 q1 q5 q7)
         ·exact FQ.g17 _k31 23 x8 x9 u3 x5 u0 u2 u6 ut high.eq q6 wax1 eq7 q0 y6 q1 q2 q7
        ·exact False.elim (FQ.f3 _k19 1 x5 q8 q1 q5)
       ·exact False.elim (FQ.f4 _k20 0 x5 u7 q8 q1 q2)
      ·exact False.elim (FQ.f6 _k22 2 x5 u0 high.w2 y1 q1 q9)
     ·exact FQ.g17 _k31 24 x8 x9 u3 x6 x7 u7 u6 ut ie lm high.eq q6 wax0 wax1 q0 q8 y6
     ·exact FQ.g17 _k31 24 x8 x9 u3 x6 x7 u7 u6 ut ie lm high.eq q6 wax0 wax1 q0 q8 y6
    ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,y1,y6⟩|⟨q0,q8,y1,y6⟩|⟨q0,q8,y1,y6,t5⟩|⟨q0,q8,y1,y6,t5⟩
     ·exact FQ.g17 _k31 25 x8 x9 u3 x5 x7 u7 u6 x2 uv av lm high.eq high.w2 q6 wax1 ge8 q8
     ·exact FQ.g17 _k31 26 x8 x9 u3 x5 x6 x7 u7 u6 ut high.eq high.w2 q6 wax1 ge8 q0 y1 y6
     ·exact FQ.g17 _k31 27 x8 x9 u3 x5 u7 u6 ut uv ie high.eq high.w2 high.w5 q6 wax1 ge8 q0 y6
     ·exact FQ.g17 _k31 28 x8 x9 u3 x6 x7 u7 u6 ut ie lm high.eq q6 wax1 ge8 q0 q8 y6
     ·exact FQ.g17 _k31 29 x8 x9 u3 x5 x6 u7 u6 ut ie lm high.eq q6 wax1 ge8 q0 q8 y6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q6 with q0|⟨q0,q8⟩|q0
   ·exact FQ.g17 _k31 30 x9 u3 x5 u0 x6 u8 u9 u6 x3 ut av la high.eq q6 y5 y q0
   ·exact FQ.g17 _k31 31 u3 x5 u0 x6 u8 u9 u6 x3 ut av la high.eq q6 y5 y q0 q8
   ·exact FQ.g17 _k32 0 x9 u3 x5 x7 u7 u6 x0 x2 ut av lm high.eq high.w2 q6 y5 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q6 with q0|⟨q0,q8,y1⟩|q0
   ·exact FQ.g17 _k32 1 x9 u3 x5 u0 x6 u8 u9 u6 x3 ut av la high.eq q6 y5 y q0
   ·rcases h.vCases with q1|⟨q1,q9,y8,y0,w3,t6⟩
    ·rcases h.uCases with q2|⟨q2,y3,t2,t1,t9⟩
     ·rcases splitGap53 h.q.hp (by decide) (255) with q5|q5
      ·exact False.elim (FQ.f6 _k22 3 x5 x6 x7 u2 lm q6 q5)
      ·exact FQ.g17 _k32 2 u0 u2 u7 u9 u6 x3 x0 high.eq high.w2 q6 y5 y q8 y1 q1 q2 q5
     ·exact FQ.g17 _k32 3 x5 u0 u8 u9 u6 x3 um high.eq q6 y5 y q0 q8 y1 q1 y3 t2
    ·exact FQ.g17 _k32 4 x5 u0 u7 u6 x3 x0 high.eq high.w2 q6 y5 y q0 q8 y1 q1 q9 t6
   ·exact FQ.g17 _k32 5 x9 u3 x5 x7 u7 u6 x0 x2 ut av lm high.eq high.w2 q6 y5 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k32 6 x9 u3 x5 u0 u8 u9 u6 x3 ut av cm lm la high.eq high.w2 y5 y
theorem pay71PX176plainx0q3:Rules53 .p 512 ⟨1615291687,1417633487,-1586429013,346573513,947435034,-1293992548,-314124744,0,87405177,5000,28971902,43328664,-459508171,3130431077,19063073,36191002,45781479⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x0:=h.pay.pole.1;have x2:=h.pay.floor;have x3:=h.pay.pos;have x4:=h.q.he.1;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have x9:=h.q.hL;have u0:=h.q.hi;have u1:=h.q.hr;have u3:=h.q.hX;have u5:=h.limit;have u6:=h.cz;have u7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q4,q3,y4,w1⟩|⟨q4,q3,y4,w1,w6⟩|⟨q4,q3⟩|⟨q4,q3,y4⟩|⟨q4,q3⟩|⟨q4,q3,y4⟩|⟨q4,q3,y4⟩|⟨q4,q3⟩
  ·exact FQ.g15 _k26 5 x8 u0 u7 h.so u6 x3 x0 un ue ezr erz q4 q3 y4 w1
  ·exact FQ.g15 _k26 6 x8 u0 u7 h.so x3 x0 un ue ezr erz q4 q3 y4 w1 w6
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·exact False.elim (FQ.f8 _k24 9 x4 x6 x7 h.b0 h.so az hz.hw q4 q0)
   ·rcases h.cash67 with q1|⟨q1,q9⟩
    ·exact False.elim (FQ.f1 _k17 0 q0 q1)
    ·exact FQ.g16 _k28 20 x8 x9 u3 x6 u7 u6 x2 re av ez ezr erz hz.hw q4 q3 q9
   ·rcases h.zeros60 with ⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩
    ·rcases h.cash67 with q2|⟨q2,y3⟩
     ·exact False.elim (FQ.f1 _k17 0 q1 q2)
     ·exact FQ.g16 _k28 21 x8 x9 u3 x6 u7 u6 re av ez ezr erz hz.hw q4 q3 q0 y3
    ·exact FQ.g16 _k28 22 x8 x9 u3 x5 u0 u7 u6 u5 x0 un ez ezr q4 q3 q0 q9
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,y3⟩|q2|q2|q2
     ·exact False.elim (FQ.f1 _k17 1 q1 q2)
     ·exact False.elim (FQ.f3 _k19 0 q9 q2)
     ·exact FQ.g16 _k28 23 x8 x9 u3 x4 x6 u1 u7 u6 ut erz q4 q3 q1 y8 y0 q2
     ·exact FQ.g16 _k28 24 x8 x9 u3 x4 x6 u1 u7 u6 u5 ut ez erz q4 q3 q1 q2
     ·exact FQ.g16 _k28 25 x8 x9 u3 x4 u7 u6 u5 x0 un ez ezr erz hz.hw q4 q3 y3
     ·exact FQ.g16 _k28 26 x8 x9 u3 x4 u1 u7 u6 ut ez erz hz.hw q4 q3 q1 y8 q2
     ·exact FQ.g16 _k28 27 x8 x9 u3 x4 u7 u6 u5 x0 un ez ezr erz hz.hw q4 q3 q2
     ·exact FQ.g16 _k28 28 x8 x9 u3 x4 u7 u6 u5 x0 un ez ezr erz hz.hw q4 q3 q2
    ·rcases h.zero66 with q2|q2|q2|q2
     ·exact False.elim (FQ.f1 _k17 1 q1 q2)
     ·exact False.elim (FQ.f3 _k19 0 q9 q2)
     ·rcases h.alignedZero73 q1 q9 with ⟨q5,alignedPay⟩|⟨⟨q5,y9⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k28 29 x8 x9 u3 x4 x6 u1 u7 u6 ut erz q4 q3 q1 y0 q5 q7
       ·exact FQ.g16 _k28 30 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q7
      ·rcases alignedPay with q7|⟨q7,t4⟩
       ·exact FQ.g16 _k28 31 x8 x9 u3 x6 u1 u7 u6 ut erz q4 q3 q1 y0 q2 y9 q7
       ·exact FQ.g16 _k29 0 x8 x9 u3 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q2 q7 t4
      ·exact FQ.g16 _k29 1 x8 x9 u3 x4 x6 x7 u1 u7 u6 ut erz q4 q3 q1 y0 q5
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k29 2 x8 x9 u3 u1 u7 u6 ut ezr erz q4 q3 q1 y0 q2 q5 q7
       ·exact FQ.g16 _k29 3 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q7
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k29 4 x8 x9 u3 x6 u1 u7 u6 ut erz q4 q3 q1 y0 q2 q5 q7
       ·exact FQ.g16 _k29 5 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q7
     ·exact FQ.g16 _k29 6 x8 x9 u3 x5 u0 x6 u7 u6 x0 un ezr erz q4 q3 y0 q2
    ·exact FQ.g16 _k29 7 x8 x9 u3 x4 x6 u1 u7 u6 ut ez erz q4 q3 q1 y8 y0
    ·rcases h.vCases with q2|⟨q2,y3,t2,t1,t9,t8⟩
     ·rcases h.alignedZero73 q1 q9 with ⟨q5,alignedPay⟩|⟨⟨q5,y9⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k29 8 x8 x9 u3 x4 x6 u1 u7 u6 ut erz q4 q3 q1 y0 q5 q7
       ·exact FQ.g16 _k28 30 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q7
      ·rcases alignedPay with q7|⟨q7,t4⟩
       ·exact FQ.g16 _k29 9 x8 x9 u3 x6 u1 u7 u6 re ut erz q4 q3 q1 y0 y9 q7
       ·exact FQ.g16 _k29 10 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 t4
      ·exact FQ.g16 _k29 11 x8 x9 u3 x4 x6 x7 u1 u7 u6 ut erz q4 q3 q1 y0 q5
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k29 12 x8 x9 u3 u1 u7 u6 re ut erz q4 q3 q1 y0 q2 q5 q7
       ·exact FQ.g16 _k29 3 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q7
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k29 13 x8 x9 u3 x6 u1 u7 u6 re ut erz q4 q3 q1 y0 q5 q7
       ·exact FQ.g16 _k29 5 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q7
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      rcases h.zero67 with q5|q5|q5|⟨q5,y9⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k17 1 q1 q5)
      ·exact False.elim (FQ.f3 _k19 0 q9 q5)
      ·exact FQ.g16 _k29 14 x8 x9 u3 u0 u7 u6 x0 q4 q3 y0 q2 y3 t8 ve vr q5
      ·exact FQ.g16 _k29 15 x8 x9 u3 u0 u7 u6 x0 q4 q3 y0 q2 y3 t8 ve vr y9
      ·exact FQ.g16 _k29 16 x8 x9 u3 u0 u7 u6 x0 q4 q3 y0 q2 y3 t8 ve vr q5
      ·exact FQ.g16 _k29 17 x8 x9 u3 u0 u7 u6 x0 q4 q3 y0 q2 y3 t8 ve vr q5
      ·exact FQ.g16 _k29 18 x8 x9 u3 u0 u7 u6 x0 q4 q3 y0 q2 y3 t8 ve vr q5
    ·rcases h.alignedZero73 q1 q9 with ⟨q2,alignedPay⟩|⟨⟨q2,y3⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
     ·rcases alignedPay with q5|q5
      ·exact FQ.g16 _k29 19 x8 x9 u3 x4 x6 u1 u7 u6 ut erz q4 q3 q1 y0 q2 q5
      ·exact FQ.g16 _k28 24 x8 x9 u3 x4 x6 u1 u7 u6 u5 ut ez erz q4 q3 q1 q5
     ·rcases alignedPay with q5|⟨q5,y9⟩
      ·exact FQ.g16 _k29 20 x8 x9 u3 x6 u1 u7 u6 re ut erz q4 q3 q1 y0 y3 q5
      ·exact FQ.g16 _k29 10 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 y9
     ·exact FQ.g16 _k29 21 x8 x9 u3 x4 x6 x7 u7 u6 x0 un ezr erz q4 q3 y0 q2
     ·rcases alignedPay with q5|q5
      ·exact FQ.g16 _k29 22 x8 x9 u3 u1 u7 u6 re ut ezr erz q4 q3 q1 y0 q2 q5
      ·exact FQ.g16 _k29 3 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q5
     ·rcases alignedPay with q5|q5
      ·exact FQ.g16 _k29 23 x8 x9 u3 x6 u1 u7 u6 re ut erz q4 q3 q1 y0 q2 q5
      ·exact FQ.g16 _k29 5 x8 x9 u3 x4 x6 x7 u1 u7 u6 u5 ut erz q4 q3 q1 q5
  ·exact FQ.g16 _k29 24 x8 x9 u3 x4 x6 x7 u1 u7 x2 av rb ezr erz q4 q3 y4
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·exact False.elim (FQ.f8 _k24 10 x4 x6 x7 h.b0 h.so az hz.hw q4 q0)
   ·rcases h.cash67 with q1|⟨q1,q9⟩
    ·exact False.elim (FQ.f1 _k17 0 q0 q1)
    ·exact FQ.g16 _k29 25 x8 x9 u3 x6 x7 u7 u6 x2 re av ezr erz hz.hw q4 q3 q9
   ·rcases h.zeros60 with ⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩|⟨q1,q9,y8,y0⟩
    ·exact FQ.g16 _k29 26 x8 x9 u3 x6 x7 u7 u6 av ezr erz az hz.hw q4 q3 q0 q9
    ·exact FQ.g16 _k29 27 x8 x9 u3 x5 u0 u7 u6 u5 x0 un ez ezr q4 q3 q0 q9
    ·exact FQ.g16 _k29 28 x8 x9 u3 x6 u7 u6 u5 ut ez ezr erz hz.hw q4 q3 q1 y0
    ·exact FQ.g16 _k29 29 x8 x9 u3 x5 u0 x6 u7 u6 u5 x0 un ezr erz q4 q3 y0
    ·exact FQ.g16 _k29 30 x8 x9 u3 x4 x6 u1 u7 u6 ut ez erz q4 q3 q1 y8 y0
    ·exact FQ.g16 _k29 31 x8 x9 u3 u0 u7 u6 u5 x0 un uv ez ezr q4 q3 q0 y0
    ·exact FQ.g16 _k30 0 x8 x9 u3 x5 u0 u7 u6 u5 x0 un ez ezr erz q4 q3 y0
  ·exact FQ.g15 _k26 7 x8 x9 u0 u7 u6 x3 ut uv uk ez kz kwz q4 q3 y4
  ·exact FQ.g15 _k26 8 x8 x9 u3 u0 u7 x3 ut uv uk ez kz kwz q4 q3 y4
  ·exact FQ.g15 _k26 9 x8 x9 u3 u0 u7 u6 x3 ut uv uk ez kz kwz q4 q3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x0:=h.pay.pole.1;have x3:=h.pay.pos;have x5:=h.q.he.2;have x6:=h.q.hv.1;have u0:=h.q.hi;have u3:=h.q.hX;have u6:=h.cz;have u8:=h.b0;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q4,q3⟩|⟨q4,q3,y4⟩|⟨q4,q3,y4⟩|⟨q4,q3⟩
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k30 1 h.q.hL u3 x5 u0 h.q.hK h.bi u9 u6 x3 x0 uv cm hg ie q3 q0
   ·exact FQ.g17 _k32 7 h.q.hL u3 x5 u0 x6 h.q.ha u8 u9 u6 x3 x0 av cm hg q4 q3 q0
  ·exact FQ.g16 _k30 2 h.q.hL u3 x5 u0 u8 u9 u6 x3 x0 un uv cm gr her q3 y4
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k30 3 u3 x5 u0 u8 u9 u6 x3 x0 un uv cm hg q4 q3 y4 q0
   ·rcases h.vCases with q1|⟨q1,q9,y8,y0,w3,t6⟩
    ·rcases h.bucket hg with q2|⟨q2,y3⟩|⟨q2,y3⟩|⟨q2,y3⟩
     ·rcases h.uCases with q5|⟨q5,y9,w0,w4,m6⟩
      ·rcases step53 k (256) with q7|q7
       ·exact FQ.g16 _k30 4 h.q.hc u3 x6 u8 u9 u6 x3 x0 ef her q4 q3 y4 q2 q5 q7
       ·exact FQ.g16 _k30 5 h.q.hc u3 x5 u0 h.bi u6 x3 x0 her q4 q3 y4 q1 q2 q5 q7
      ·rcases splitGap53 h.q.hp (by decide) (256) with q7|q7
       ·exact False.elim (FQ.f5 _k21 3 x5 hg hw q0 w0 q7)
       ·exact FQ.g16 _k30 6 h.q.hc u3 x5 u0 u8 u9 u6 x3 um q4 q3 y4 q1 q2 y9 q7
     ·exact FQ.g17 _k32 8 u3 x5 u0 x6 h.q.ha u8 u9 u6 x3 x0 av q4 q3 y4 q0 q2 y3
     ·exact FQ.g17 _k32 9 u3 x5 u0 x6 h.q.ha u8 u9 u6 x3 x0 av q4 q3 y4 q0 q2 y3
     ·exact FQ.g17 _k32 10 u3 x5 u0 x6 h.q.ha u8 u9 u6 x3 x0 av q4 q3 y4 q0 q2 y3
    ·rcases step53 r (513) with q2|q2
     ·exact False.elim (FQ.f5 _k21 4 hg q4 q0 q9 y0 q2)
     ·rcases h.bucket hg with q5|⟨q5,y9⟩|⟨q5,y9⟩|⟨q5,y9⟩
      ·rcases splitGap53 h.q.hp (by decide) (256) with q7|q7
       ·exact False.elim (FQ.f2 _k18 1 x5 q2 q7)
       ·exact FQ.g16 _k30 7 h.q.hc u3 x5 u0 u8 u9 u6 x3 x0 q4 q3 y4 q1 t6 q5 q7
      ·exact FQ.g17 _k32 11 u3 x5 u0 u8 u9 u6 x3 x0 q4 q3 y4 q0 q1 q9 t6 q5 y9
      ·exact FQ.g17 _k32 12 u3 x5 u0 u8 u9 u6 x3 x0 q4 q3 y4 q0 q1 q9 t6 q5 y9
      ·exact FQ.g17 _k32 13 u3 x5 u0 u8 u9 u6 x3 x0 q4 q3 y4 q0 q1 q9 t6 q5 y9
  ·exact FQ.g17 _k32 14 h.q.hL u3 x5 u0 h.bi u6 x0 h.pay.floor uv av cm ie gr her hw q4 q3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x0:=h.pay.pole.1;have x3:=h.pay.pos;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x8:=h.q.hc;have u0:=h.q.hi;have u6:=h.cz;have u7:=h.bi;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k34 4 x8 x5 u0 x6 h.q.ha u7 u9 u6 x3 x0 av hg hs hL hX wax0 wax1 q0
    ·exact FQ.g17 _k32 15 x8 x5 u0 u7 u9 u6 x3 x0 un uv hg hs hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k34 5 x8 x5 u0 x6 h.q.ha u7 u9 u6 x3 x0 av hg hs wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k32 16 x8 x5 u0 u7 u9 u6 x3 x0 un uv hg hs wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k34 6 x8 x5 u0 x6 h.q.ha u7 u9 u6 x3 x0 av hg hs wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k32 17 x8 x5 u0 u7 u9 u6 x3 x0 un uv hg hs wax0 wax1 wax2 wax3 q0
   ·rcases h.vCases with q0|⟨q0,q8,y1,y6,t5,m0⟩
    ·rcases step53 w (0) with q1|q1
     ·exact FQ.g16 _k30 8 x8 u0 u7 u6 x3 x0 re uk ue hk q6 wax0 wax1 wax2 q0 q1
     ·rcases h.uCases with q2|⟨q2,y3,t2,t1,t9⟩
      ·rcases step53 i (0) with q5|q5
       ·rcases step53 k (0) with q7|q7
        ·exact False.elim (FQ.f5 _k21 5 x6 h.b0 u9 q1 q5 q7)
        ·exact FQ.g16 _k30 9 x8 x5 u0 u7 u6 x3 x0 hk q6 wax0 wax1 wax2 q0 q1 q2 q7
       ·exact FQ.g16 _k30 10 x8 x5 u9 u6 x3 x0 re hk hs q6 wax0 wax1 wax2 q0 q2 q5
      ·exact FQ.g16 _k30 11 x8 x5 u0 u7 u6 x3 uk ur hk q6 wax0 wax1 wax2 q0 q2 y3
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exact False.elim (FQ.f2 _k18 2 x5 vr q1)
     ·exact FQ.g16 _k30 12 x8 x5 u0 u7 u9 u6 x3 x0 hs q6 wax0 wax1 wax2 q0 m0 q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g18 _k34 7 x5 u0 x6 h.q.ha u7 u9 u6 x3 x0 av cm hs hX lmu xmu q6 y q0
   ·exact FQ.g17 _k32 18 x5 u0 u7 u9 u6 x3 ut uv ue cm hs rv lmu xmu q6 y q0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x0:=h.pay.pole.1;have x2:=h.pay.floor;have x3:=h.pay.pos;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have x9:=h.q.hL;have u0:=h.q.hi;have u2:=h.q.ha;have u3:=h.q.hX;have u6:=h.cz;have u7:=h.bi;have u8:=h.b0;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,y5⟩|⟨q6,y5⟩|⟨q6,y5⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k24 11 x6 x7 u2 u8 u9 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k24 12 x6 x7 u2 u8 u9 hg hw high.eq wax0)
   ·rcases h.uCases with q0|⟨q0,q8,y1,y6,t5⟩
    ·rcases step53 r (511) with q1|q1
     ·exact False.elim (FQ.f8 _k24 13 x6 x7 u2 u8 u9 hg high.eq wax0 q1)
     ·rcases splitGap53 h.q.hp (by decide) (255) with q2|q2
      ·exact False.elim (FQ.f2 _k18 3 x5 q1 q2)
      ·exact False.elim (FQ.f7 _k23 0 x6 x7 u8 u9 ie hw wax0 q2)
    ·exact False.elim (FQ.f8 _k24 14 x6 x7 u8 u9 hg hw high.eq wax0 y1)
   ·exact FQ.g17 _k32 19 x8 x9 u3 x5 u0 x6 u8 u9 u6 x3 ut av hg la high.eq wax0 wax1
   ·rcases h.uCases with q0|⟨q0,q8,y1,y6,t5⟩
    ·rcases splitGap53 h.q.hp (by decide) (204) with q1|q1
     ·exact FQ.g17 _k32 20 x8 x5 x6 u2 u8 u6 x3 x0 hg la high.eq wax0 wax1 wax2 wax3 q0 q1
     ·exact FQ.g17 _k32 21 x8 x5 u0 u8 u9 u6 x3 x0 un av hg high.eq wax0 wax1 wax2 wax3 q1
    ·exact FQ.g17 _k32 22 x8 x5 u0 u8 u9 u6 x3 um uv hg high.eq wax0 wax1 wax2 wax3 q8 y1
   ·rcases h.uCases with q0|⟨q0,q8,y1,y6,t5⟩
    ·rcases step53 r (358) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (178) with q2|q2
      ·exact False.elim (FQ.f9 _k25 0 x5 x6 x7 u2 u8 u9 hg high.eq wax0 q2)
      ·exact False.elim (FQ.f9 _k25 1 x6 u2 u8 u9 hg ie high.eq wax0 q1 q2)
     ·rcases h.vCases with q2|⟨q2,y3,t2,t1,t9,t8⟩
      ·exact FQ.g16 _k30 13 x8 x9 x5 u0 u8 u9 u6 x3 x0 q6 wax0 wax1 wax2 q0 q1 q2
      ·rcases splitGap53 h.q.hp (by decide) (179) with q5|q5
       ·exact False.elim (FQ.f6 _k22 4 x5 hg high.eq wax0 y3 t1 q5)
       ·exact FQ.g17 _k32 23 x8 x9 u0 u7 u6 x0 x2 ie high.eq q6 wax0 wax1 wax2 q0 q2 y3 q5
    ·exact FQ.g17 _k32 24 x8 x9 x5 u0 u8 u9 u6 x3 um uv hg high.eq wax0 wax1 wax2 q8 y1
   ·exact FQ.g17 _k32 25 x8 u3 x5 x7 u7 u6 x0 x2 ut av lm high.eq high.w2 q6 wax0 wax1 wax2
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,y1,y6⟩|⟨q0,q8,y1,y6⟩|⟨q0,q8,y1,y6,t5⟩|⟨q0,q8,y1,y6,t5⟩
     ·rcases h.cash67 with q1|⟨q1,q9⟩
      ·exact False.elim (FQ.f1 _k17 0 q0 q1)
      ·rcases h.vCases with q2|⟨q2,y3,t2,t1,t9,t8⟩
       ·rcases splitGap53 h.modT (by decide) (430) with q5|q5
        ·exact FQ.g17 _k32 26 x8 x9 u3 x5 u2 u7 u6 x2 av lm high.eq q6 wax0 wax1 q9 q2 q5
        ·exact FQ.g17 _k32 27 x8 x9 u3 x5 x6 x7 u7 u6 x2 av lm high.eq high.w2 q6 wax0 wax1 q5
       ·exact False.elim (FQ.f1 _k17 0 q0 t9)
     ·rcases step53 p (4213) with q1|q1
      ·exact FQ.g17 _k32 28 x8 x9 u3 x6 x7 u7 u6 ut high.eq q6 wax0 wax1 q0 q8 y1 y6 q1
      ·exact FQ.g17 _k32 29 x8 x9 u3 x5 u7 u6 x0 un av high.eq high.w2 q6 wax0 wax1 y1 y6 q1
     ·rcases h.vCases with q1|⟨q1,q9,y8,y0,w3,t6⟩
      ·exact FQ.g17 _k32 30 x8 x9 u3 x5 u2 u7 u6 ut lm high.eq q6 wax0 wax1 q0 q8 y6 q1
      ·exact False.elim (FQ.f6 _k22 2 x5 u0 high.w2 y1 q1 q9)
     ·exact FQ.g17 _k32 31 x8 x9 u3 x6 x7 u7 u6 ut ie lm high.eq q6 wax0 wax1 q0 q8 y6
     ·exact FQ.g17 _k32 31 x8 x9 u3 x6 x7 u7 u6 ut ie lm high.eq q6 wax0 wax1 q0 q8 y6
    ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,y1,y6⟩|⟨q0,q8,y1,y6⟩|⟨q0,q8,y1,y6,t5⟩|⟨q0,q8,y1,y6,t5⟩
     ·exact FQ.g17 _k33 0 x8 x9 u3 x5 x7 u7 u6 x2 uv av lm high.eq high.w2 q6 wax1 ge8 q8
     ·exact FQ.g17 _k33 1 x8 x9 u3 x5 x6 x7 u7 u6 ut high.eq high.w2 q6 wax1 ge8 q0 y1 y6
     ·exact FQ.g17 _k33 2 x8 x9 u3 x5 u7 u6 ut uv ie high.eq high.w2 high.w5 q6 wax1 ge8 q0 y6
     ·exact FQ.g17 _k33 3 x8 x9 u3 x6 x7 u7 u6 ut ie lm high.eq q6 wax1 ge8 q0 q8 y6
     ·exact FQ.g17 _k33 4 x8 x9 u3 x5 x6 u7 u6 ut ie lm high.eq q6 wax1 ge8 q0 q8 y6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q6 with q0|⟨q0,q8⟩|q0
   ·exact FQ.g17 _k33 5 x9 u3 x5 u0 x6 u8 u9 u6 x3 ut av la high.eq q6 y5 y q0
   ·exact FQ.g17 _k33 6 u3 x5 u0 x6 u8 u9 u6 x3 ut av la high.eq q6 y5 y q0 q8
   ·exact FQ.g17 _k33 7 x9 u3 x5 x7 u7 u6 x0 x2 ut av lm high.eq high.w2 q6 y5 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q6 with q0|⟨q0,q8,y1⟩|q0
   ·exact FQ.g17 _k33 8 x9 u3 x5 u0 x6 u8 u9 u6 x3 ut av la high.eq q6 y5 y q0
   ·rcases h.vCases with q1|⟨q1,q9,y8,y0,w3,t6⟩
    ·rcases h.uCases with q2|⟨q2,y3,t2,t1,t9⟩
     ·rcases splitGap53 h.q.hp (by decide) (511) with q5|q5
      ·exact False.elim (FQ.f6 _k22 5 x5 x6 x7 u2 lm q6 q5)
      ·rcases h.highCash64 high with ⟨q7,t4⟩|q7|⟨q7,t4,m1,m2⟩|⟨q7,t4,m1,m2⟩
       ·rcases splitGap53 h.modT (by decide) (0) with y2|y2
        ·exact False.elim (FQ.f2 _k18 4 q2 q7 y2)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with t0|t0
         ·rcases step53 r (1024) with t3|t3
          ·exact FQ.g16 _k30 14 u0 x6 u7 u6 x3 high.w2 q6 y5 y q0 q8 y1 q2 q5 y2 t3
          ·exact FQ.g18 _k34 8 x5 u0 u7 u6 x3 ay high.eq q6 y5 y q0 q8 y1 q1 q2 y2 t0 t3
         ·rcases step53 k (1024) with t3|t3
          ·exact FQ.g18 _k34 9 x5 u8 u9 u6 x3 ya lm q6 y5 y q0 q8 y1 q1 q2 y2 t0 t3
          ·exact FQ.g18 _k34 10 x5 u0 u7 u6 x3 ya high.eq q6 y5 y q0 q8 y1 q1 q2 y2 t0 t3
       ·rcases h.mains60 high with ⟨y2,t7⟩|⟨y2,t7,w8,w9⟩|⟨y2,t7,w8,w9⟩|⟨y2,t7,w8,w9,m3⟩|⟨y2,t7,w8,w9,m3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with t0|t0
         ·exact False.elim (FQ.f2 _k18 4 q2 y2 t0)
         ·rcases step53 r (1024) with t3|t3
          ·exact FQ.g16 _k30 14 u0 x6 u7 u6 x3 high.w2 q6 y5 y q0 q8 y1 q2 q5 t0 t3
          ·exact FQ.g17 _k33 9 x5 u0 u7 u6 x3 high.eq q6 y5 y q0 q8 y1 q1 q2 q7 t0 t3
        ·rcases step53 r (1024) with t0|t0
         ·exact FQ.g16 _k30 15 u0 x6 u7 u6 x3 x0 high.w2 q6 y5 y q0 q8 y1 q2 q5 t0
         ·exact FQ.g17 _k33 10 x5 u0 u7 u6 x3 x0 high.eq q6 y5 y q0 q8 y1 q1 q2 q7 t0
        ·rcases step53 k (1024) with t0|t0
         ·exact False.elim (FQ.f9 _k25 2 x6 u8 u9 high.eq q6 q0 q5 q7 t7 t0)
         ·exact FQ.g16 _k30 16 x5 u0 u7 u6 x3 x0 q6 y5 y q0 q8 y1 q1 q2 q5 t0
        ·exact False.elim (FQ.f7 _k23 1 x6 ie lm high.eq q7 t7)
        ·exact False.elim (FQ.f7 _k23 1 x6 ie lm high.eq q7 t7)
       ·exact FQ.g17 _k33 11 u0 u7 u9 u6 x3 x0 high.eq q6 y5 y q0 q8 y1 q1 q2 t4 m1
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y2|y2
        ·exact False.elim (FQ.f2 _k18 5 ay t4 y2)
        ·rcases step53 k (1024) with t0|t0
         ·rcases step53 i (0) with t3|t3
          ·exact False.elim (FQ.f8 _k24 15 x6 u8 u9 high.eq q6 q0 t4 t0 t3)
          ·exact FQ.g16 _k30 17 x5 u8 u9 u6 x3 x0 q6 y5 y q0 q8 y1 q1 q2 q5 t3
         ·exact FQ.g17 _k33 12 x5 u0 u7 u6 x3 x0 high.eq q6 y5 y q0 q8 y1 q1 q2 t4 t0
     ·rcases splitGap53 h.q.hp (by decide) (512) with q5|q5
      ·exact False.elim (FQ.f6 _k22 6 x5 x6 x7 lm q6 t2 q5)
      ·exact FQ.g16 _k30 18 x5 u0 u8 u9 u6 x3 um q6 y5 y q0 q8 y1 q1 y3 q5
    ·rcases splitGap53 h.q.hp (by decide) (512) with q2|q2
     ·exact False.elim (FQ.f7 _k23 2 x5 x7 high.eq high.w2 q6 q1 q9 q2)
     ·exact FQ.g17 _k33 13 u0 u7 u6 x0 x2 ie high.eq q6 y5 y q0 q8 y1 q1 q9 t6 q2
   ·exact FQ.g17 _k33 14 x9 u3 x5 x7 u7 u6 x0 x2 ut av lm high.eq high.w2 q6 y5 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k33 15 x9 u3 x5 u0 u8 u9 u6 x3 ut av cm lm la high.eq high.w2 y5 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F115_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def lz:=s (m 8 v3) (m 4 v7)
def lA:=a (s (s (m 2 v9) (m 5 (a (a lz v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def lB:=a (s (s (m 2 v12) (m 5 (a (a lz v8) v6))) (m 15 (s z1 v6))) (m 42 v0)
def lC:=m 4 (a (s v3 v4) v7)
def lD:=a (a (a (a (a (a (a (a (m 40000003000 (s v0 v1)) (m 40000003000 v1)) (m (-30861891746) v2)) (m 5084580538 v3)) (m 24392237421 (s v4 v5))) (m 31073967591 v6)) (m (-10885502214) (s v7 v5))) (m 798575016 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 4881713837 v11)
def lE:=s (s (s (m 5 (a (a lz v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def lF:=s (s (s (m 5 (a (a lz v8) v6)) (m 42 v0)) (k 16)) (m 15 v8)
def lG:=a (a (a (a (a (a (a (m 40000003000 (s v0 v1)) (m 16341214572 v1)) (m (-39999997000) v2)) (m 9689104149 v3)) (m 21744602718 (s v4 v5))) (m 31433706467 v6)) (m 206204487 (s v7 v5))) (m 9476556034 v8)
def lH:=s z1 v6
def lI:=m 4 (a (s v0 v1) v2)
def lJ:=m 2 (k 32)
def lK:=a (a lA (k 21)) (m 15 v15)
def lL:=a (a lB (k 21)) (m 15 v8)
def lM:=m 20 (s (a (a (m 2 lH) v4) z1) (m 2 v7))
def lN:=a (a lA (k 31)) (m 15 v15)
def lO:=s (s lz (k 34)) (m 31 v0)
def lP:=m 5 (a (a lz v8) v6)
def lQ:=a (a lB (k 31)) (m 15 v8)
def lR:=m 20 (s (a (m 3 lH) v2) (m 2 v0))
def lS:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 lH)) (m 3 v6)) v0) (k 8))
def lT:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 lH)) (m 7 v6)) (k 16))
def lU:=m 20 (a (a (s (a (a (s (n v8) (m 12 v7)) (m 8 v4)) (m 10 lH)) (m 3 v6)) v0) (k 8))
def lV:=m 20 (a (s (a (a (s (m (-4) v8) (m 20 v7)) (m 16 v4)) (m 19 lH)) (m 7 v6)) (k 16))
def lW:=a (a (s (m 2 v4) v7) z1) v6
def lX:=m 3 (k 32)
def lY:=m (-4) (k 32)
def lZ:=s (s (s (a (m 5 (a (a lz v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def o0:=m (-12) (k 32)
def o1:=s v4 v6
def o2:=a (k 10) z1
def o3:=m 5 (k 32)
def o4:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 lH)) v6) z1)
def o5:=s (m 4 v11) (m 2 (a v4 v0))
def o6:=m 20 (a (s (a (s (m 3 v4) (m 2 v8)) (m 2 lH)) v6) z1)
def o7:=s (s (s (a lP (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v8)
def o8:=m (-6) (k 32)
def o9:=s (m 2 v3) v7
def oa:=m (-3) (k 32)
def ob:=s (a (m 3 v6) v2) (m 2 v0)
def oc:=a (a lz v15) v6
def od:=m 2 v11
def oe:=m 2 v12
def og:=m (-8) (k 32)
def oh:=m 10 v5
def oi:=s v8 v9
def hc:=L (k 2) v0
def hd:=L v0 z0
def iH:=L lJ v0
def j6:=E v0 (k 32)
def jI:=L v0 (k 9)
def jS:=L z1 v1
def l2:=L (m 4 (a z1 z1)) (s v0 (m 2 v1))
def j:=L z0 v0
def lf:=L v1 (k 3)
def lo:=L (m 2 (a z1 z1)) (s v1 v0)
def ip:=L (a (s v0 (m 2 v1)) z1) v2
def iu:=L v2 (s v0 (m 2 v1))
def dx:=L lI z0
def eH:=E lI lJ
def hi:=L lX lI
def fQ:=E lI (k 32)
def hn:=L lJ lI
def fU:=L lI (k 32)
def fX:=L o3 lI
def fY:=L (m 7 (k 32)) lI
def g1:=L (a v1 v0) z1
def iL:=L v2 (a (a (m 2 v3) v1) z1)
def iM:=L o2 v2
def iN:=L v3 (k 4)
def hE:=L (a (a v1 v2) v0) z1
def iO:=L z0 (a (a v3 v4) v2)
def iT:=L (m 4 (a (s v3 v5) v4)) (n (k 32))
def iZ:=L (s v5 v1) (m 2 (k 3))
def ee:=L v0 z1
def hU:=L (a v1 v2) z1
def j7:=L (k 32) v3
def ja:=L (s (m 4 v3) (m 2 (a v4 v1))) v5
def jc:=L v5 lX
def df:=E v2 z1
def jm:=L (s v4 v0) (m 2 (k 7))
def bd:=L z0 v1
def i6:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def jz:=L (a v2 v0) v5
def jE:=L o2 v4
def jH:=L v3 (k 5)
def W:=L v5 z0
def jJ:=L (k 32) v1
def jK:=E v2 (s (a (m 2 v1) v3) v4)
def jL:=E (m 4 (a (s v5 v4) v2)) o3
def jM:=L (s v4 v0) (m 2 (k 11))
def jN:=E v3 z1
def jO:=L (k 4) (s (m 2 v5) v2)
def jP:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def jQ:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def jR:=E v4 z1
def ih:=E v5 z1
def jT:=L (a v1 (m 2 v0)) (a (s v3 v4) v2)
def jU:=E (m 4 (a (s v5 v3) v4)) (k 32)
def jV:=L (a (a (s (m 8 v5) (m 4 v4)) v6) v1) (s (a (k 34) (m 31 v2)) z1)
def jW:=L o2 v6
def jX:=L (a (k 4) z1) v3
def jY:=L (s v3 v1) (m 2 (k 2))
def jZ:=E (m 4 (a (s v3 v4) v5)) (k 32)
def l0:=L (a (a (s (m 8 v3) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v1)) z1)
def l1:=L (a v4 (m 2 v5)) (m 2 v6)
def gu:=L (k 2) v4
def f:=L z0 v2
def gv:=L z0 v3
def ii:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def gw:=L (k 32) v6
def ij:=L (a v7 z1) v5
def ik:=E v5 (s (a (m 2 v6) v2) v7)
def l3:=E (m 4 (a (s v4 v7) v5)) (m 0 (k 32))
def l4:=E (m 4 (a (s v4 v7) v5)) (m 1 (k 32))
def il:=L (a v2 v1) z1
def q:=L z0 v4
def l5:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def l6:=L (k 32) v7
def l7:=E v6 (s (a (m 2 v7) v3) v8)
def l8:=E (m 4 (a (s v5 v8) v6)) o3
def l9:=L (s v8 v0) (m 2 (k 10))
def la:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def lb:=L (a v3 v0) v7
def lc:=E v5 (s (a (m 2 v6) v1) v8)
def ld:=E (m 4 (a (s v4 v8) v5)) o3
def lg:=L v8 (k 22)
def lh:=L (m 2 o2) (s v8 v7)
def li:=L (k 32) v5
def lj:=L (a v2 v0) v6
def lk:=E v4 (s (a (m 2 v5) v7) v8)
def ll:=E (m 4 (a (s v3 v8) v4)) o3
def lm:=L (k 3) v7
def gx:=L v3 (k 21)
def ln:=L v6 z0
def im:=E v3 (s (a (m 2 v4) v5) v6)
def io:=E v4 (k 32)
def lp:=E (m 4 (a (s v7 v6) v3)) (m 6 (k 32))
def lq:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def lr:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def ls:=L (s v6 v0) (m 2 (k 10))
def lu:=L v8 (k 53)
def lv:=L (a v0 v1) z1
def lw:=L (a v0 v1) v2
def lx:=L (m 7 (k 32)) (m 4 (a (s v7 v6) v3))
def ly:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v2)) (m 15 v2)) (m 42 v0)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v2) v5))) (m 2 v8)
def iq:=L (m 2 o2) (s v6 v2)
def ir:=L v8 (k 239)
def it:=E v1 z1
def M:=T (a (a (a (a (a (a lG (m 1097540355 v9)) (m 2195080901 v10)) (m 4845650084 v11)) (m 1531073502 v12)) (m 206182762 v13)) (m 807608346 v14)) z0
def i:=L z0 v8
def b:=L z0 v6
def d:=L v1 v0
def c:=L z0 v11
def y:=L z0 v9
def e:=L z0 v10
def cb:=L v5 (a v3 v0)
def b7:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def dw:=L (m 2 v2) (a v3 v0)
def he:=E (a (s v3 v4) v7) z0
def h:=L z0 v12
def r:=L z0 v13
def b5:=L z0 v14
def bf:=L (k 32) v11
def cF:=L o8 v14
def N:=L (n (k 32)) v12
def b9:=L z0 v5
def hf:=L (s (m 5 lO) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def ce:=L v7 (a v4 v0)
def g:=E lC (k 32)
def b8:=L lY v13
def w:=L (a v0 v2) z1
def o:=L (m 2 v5) v10
def t:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def eG:=L lX lC
def hg:=L o0 v13
def D:=L v10 z0
def A:=L (a (s (m 4 v2) (m 3 v0)) v1) o9
def d7:=L z0 (a (a v3 v7) v0)
def d8:=L (m 3 lC) v13
def U:=L lY v14
def bU:=L v2 z0
def hh:=L (m 2 (a (k 3) z1)) o1
def dY:=L (k 2) v10
def dZ:=L lC (n (k 32))
def iv:=L (k 4) o9
def iw:=L z0 v7
def ix:=L v2 (a v3 v7)
def bV:=L (a v2 v5) z1
def iy:=L lC (m (-2) (k 32))
def iz:=L (a o8 (m 0 lC)) v14
def fP:=L (a v2 (m 3 v5)) v15
def eI:=L oc (s (a (k 34) (m 31 v0)) z1)
def e0:=L (s (a (a (s (m 5 oc) (m 4 v10)) oh) (m 48 v0)) (k 28)) v9
def bR:=L v15 (a (a (m 2 v4) v0) z1)
def hj:=L v3 (s v15 (m 2 v7))
def fR:=L (a v4 (m 2 v7)) (m 2 v15)
def iA:=L (s lE (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bW:=L v15 z1
def hk:=L z0 (a lK lR)
def fS:=L z0 (a lK lM)
def iB:=L z0 (a lK o4)
def hl:=L z0 (a (m 6 lK) lS)
def hm:=L z0 (a (m 12 lK) lT)
def e1:=L (s lE (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def e2:=L z0 (a lN lR)
def eJ:=L z0 (a lN lM)
def eK:=L z0 (a lN o4)
def eL:=L z0 (a (m 6 lN) lS)
def eM:=L z0 (a (m 12 lN) lT)
def iC:=L (s lE (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def dy:=L (s lE (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def ho:=L z0 (a lK (m 20 (s (a (a v15 (m 3 lH)) v6) (m 4 v7))))
def e3:=L (s lE (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def fT:=L (a (a lO v15) v6) v9
def hp:=L (s (m 2 v7) (m 2 v0)) v15
def fV:=L (s (a (s (m 5 oc) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def e4:=L v7 (n z1)
def bX:=L z0 v15
def cQ:=E lC lJ
def fW:=L og v13
def iD:=L (a (s (m 5 oc) (m 18 v10)) oh) v9
def hq:=L z1 v5
def iE:=L (k 3) v15
def x:=T (a (a (a (a (a (a (a (a lG (m 120 v6)) (m 1097540355 v9)) (m 2195080901 v10)) (m (-20094063849) v11)) (m 4845650084 v12)) (m 1531073502 v13)) (m 206182762 v14)) (m 807608346 v15)) z0
def ba:=L (n (k 32)) v13
def bk:=L v5 z1
def bN:=L (s v11 (k 32)) v8
def l:=L (a v0 v2) v6
def eN:=L (a o0 (m 3 lC)) v14
def d9:=L (s od v0) v4
def iF:=L z0 lC
def bc:=L o8 v15
def bK:=L o0 v14
def iG:=L (m 2 (a (k 17) z1)) o1
def bz:=E v11 (k 32)
def dz:=L lJ v11
def e5:=E v8 v11
def dA:=E v11 lX
def dB:=L od (m 3 v8)
def e6:=L (m 4 (k 32)) v11
def e7:=L (m 4 (k 32)) v8
def fZ:=L lJ lC
def g0:=L (s (m 3 lC) (m 15 (k 32))) v14
def bY:=E v3 (s v4 v7)
def cf:=L lJ v13
def cw:=L (m 9 (k 32)) v14
def cx:=L lX v15
def e8:=L v7 (k 10)
def iI:=L (m 2 (a (k 7) z1)) o1
def hr:=L o2 v7
def g2:=L (a z0 z1) v6
def iJ:=L (a (k 5) z1) v3
def eO:=L (a v6 v5) (a v4 v0)
def iK:=L (m 4 (k 32)) v13
def hs:=L (m 15 (k 32)) v15
def cg:=E lC o3
def e9:=L (m 0 (k 32)) v14
def bi:=L (m (-2) (k 32)) v15
def eP:=L (m 2 (a (k 11) z1)) o1
def ht:=L v7 (k 42)
def hu:=L (a (k 42) z1) v7
def z:=T (a (a (a (a (a lD (m 775158632 v12)) (m 200 v10)) (m 10 v13)) (m 1122967437 v14)) (m 464845986 v15)) z0
def hv:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def ea:=L (m 2 v5) (a v4 v0)
def V:=L z0 oi
def B:=L (m (-2) (k 32)) v14
def da:=L (s (m 2 v7) (m 2 v0)) v8
def I:=L lY v15
def cy:=L (a (a lz v8) v6) (s (a (k 34) (m 31 v0)) z1)
def db:=L (s (a (a (s lP (m 4 v10)) oh) (m 48 v0)) (k 28)) v12
def bv:=L v8 (a (a (m 2 v4) v0) z1)
def J:=L v8 (a z1 oi)
def hw:=L v3 (s v8 (m 2 v7))
def hx:=L (s lF (m 20 (s (a (k 3) v2) (m 2 v0)))) oe
def co:=L v8 z1
def g3:=L (a (a v6 v0) v2) z1
def cc:=L z0 (a lL lR)
def hy:=L o1 (m 2 z1)
def hz:=L oi (m 2 (k 4))
def hA:=L (a (k 3) z1) v4
def hB:=L v8 (k 10)
def hC:=L (m 2 (a (k 4) z1)) oi
def hD:=L (m 2 (a (k 2) z1)) o1
def eb:=L z0 (a lL lM)
def eQ:=L (a v4 (m 2 v7)) (m 2 v8)
def hF:=L z0 (a lL o6)
def hG:=L z0 (a (m 6 lL) lU)
def hH:=L z0 (a (m 12 lL) lV)
def dC:=L (s lF (m 20 (s (a v8 (k 3)) (m 4 v7)))) oe
def g4:=L z0 (a lL (m 20 (s (a (a v8 (m 3 lH)) v6) (m 4 v7))))
def dD:=L z0 (a lQ o6)
def hI:=L z0 (a (m 12 lQ) lV)
def hJ:=L (s lF (m 20 (a (s (m 3 v4) (m 2 v8)) (k 3)))) oe
def dc:=L (s lF (m 10 (a (s (s (m 7 v8) (m 12 v7)) (m 4 v4)) (k 3)))) oe
def dd:=L (s lF (m 20 (a (s (s (m 3 v8) (m 5 v7)) (m 2 v4)) z1))) oe
def cG:=L (a (a lO v8) v6) v12
def bn:=L (a v2 (m 3 v5)) v8
def ec:=L (s (a (s lP (m 40 v4)) (m 10 v8)) (k 2)) (m 3 (a (a v12 (k 34)) (m 31 v0)))
def iP:=L v8 (a (a (m 2 v4) z1) v0)
def iQ:=L (a (k 4) z1) v4
def iR:=L o1 (m 2 (k 2))
def hK:=L z0 (a lQ lR)
def iS:=L z0 (a lQ lM)
def g5:=L z0 (a (m 6 lQ) lU)
def hL:=E v8 z1
def iU:=L v7 z0
def g6:=L og v15
def iV:=L (a (s lP (m 18 v10)) oh) v12
def iW:=L (s (m 5 lO) (m 40 v4)) (m 3 (a (a v12 (m 8 v10)) (m 4 v5)))
def iX:=L o0 v15
def iY:=L (m 3 lC) v15
def de:=L (a (a lO v16) v6) v9
def bl:=L (a v2 (m 3 v5)) v16
def hM:=L (a o8 (m 0 lC)) v15
def bw:=L z0 v16
def hN:=L lC z0
def cp:=L (a od v16) (a v7 v4)
def j0:=L o1 (m 2 (k 17))
def hO:=E v11 lJ
def g7:=L (k 3) v16
def hP:=L v6 (s (a (s (s (a o9 (m 4 v0)) (m 4 v2)) v1) v4) v7)
def g8:=L v11 v4
def ed:=L v7 v4
def hQ:=L o3 lC
def ch:=L (m 7 (k 32)) lC
def hR:=L (m (-5) (k 32)) v14
def cR:=L o5 v16
def j1:=L v16 (k 32)
def hS:=L lJ v14
def j2:=L v16 lJ
def g9:=L (m 0 (k 32)) v15
def ga:=L v16 lX
def j3:=L (a (k 9) z1) v10
def hT:=L (a v4 z1) v7
def bA:=E v7 (s (a od v16) v4)
def j4:=L (m (-9) (k 32)) v14
def hV:=E lC lX
def dE:=E lC (m 4 (k 32))
def eR:=L oa v14
def j5:=L (a v6 v1) (a (a (s (s (a o9 (m 3 v0)) (m 4 v2)) v1) v16) v0)
def hW:=L (a (k 22) z1) v4
def hX:=L o1 (m 2 (k 11))
def gb:=L (a (k 21) z1) v3
def ef:=L (s (a (a (s (m 5 (a (a lz v16) v6)) (m 4 v10)) oh) (m 48 v0)) (k 28)) v9
def bS:=G (m 2 (s (m 3 v4) od)) (a (m 3 (s v16 v0)) v6)
def eg:=E lC (m 6 (k 32))
def bZ:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def hY:=L o1 (m 2 (k 10))
def j8:=L (a (k 53) z1) v9
def j9:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def gc:=L (s lZ (m 20 (s lW v16))) (m 2 v9)
def gd:=L (m 2 o2) o1
def hZ:=L v6 z1
def gf:=L (k 2) ob
def gg:=L (s lZ (m 20 ob)) (m 2 v9)
def gh:=L (s lW v16) z0
def gi:=L (s (s (a (m 5 (a (a lz v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def eS:=L og v14
def i0:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cS:=L (m 8 (k 32)) lC
def b6:=T (a (a (a (a (a (a (a lD (m 120 v6)) (m 775158632 v12)) (m 200 v10)) (m (-7552515981) v13)) (m 10 v14)) (m 1122967437 v15)) (m 464845986 v16)) z0
def cT:=L (s v13 (k 32)) v11
def bL:=L (k 32) v13
def eh:=L v13 v4
def jb:=L (a o0 (m 3 lC)) v16
def dF:=L o0 v16
def jd:=L (s (m 3 lC) (m 15 (k 32))) v16
def je:=L lY v16
def bO:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def bM:=E v13 (k 32)
def gj:=L (m 9 (k 32)) v16
def ei:=L (a v6 v1) (a (a (s (s (a o9 (m 3 v0)) (m 4 v2)) v1) v8) v0)
def bs:=E v7 (s (a (m 2 v13) v8) v4)
def jf:=L (m (-9) (k 32)) v16
def jg:=L o8 v16
def cU:=L (n (k 32)) v15
def cz:=L oa v16
def jh:=L v4 (k 25)
def i1:=L (a (k 25) z1) v4
def ji:=L v8 z0
def jj:=L v3 (k 19)
def jk:=L (a z0 z1) v8
def jl:=L (a (k 19) z1) v3
def gk:=L (k 3) v8
def dg:=L (m 0 (k 32)) v16
def jn:=L oi (m 2 z0)
def jo:=L (m 2 (a z0 z1)) oi
def cA:=G (m 2 (s (m 3 v4) (m 2 v13))) (a (m 3 (s v8 v0)) v6)
def dG:=L og v16
def gl:=L (s o7 (m 20 (s lW v8))) oe
def gm:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def jp:=L v12 (k 239)
def jq:=L (a (k 239) z1) v12
def i2:=L (m 5 v7) (a (a (s (a (m 4 v13) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def i3:=L (s o7 (m 20 ob)) oe
def i4:=L (s lW v8) z0
def i5:=L (s (s (a lP (m 35 v6)) (k 25)) (m 21 v0)) v12
def jr:=E v13 lJ
def js:=E v11 v13
def gn:=E v13 lX
def go:=L (m 2 v13) (m 3 v11)
def jt:=L lC (m 15 (k 32))
def ju:=E lC (m 16 (k 32))
def jv:=L (m 17 (k 32)) lC
def dh:=L (m 4 (s (s (a v16 od) v7) v4)) v17
def gp:=L v17 (k 32)
def gq:=L v17 lJ
def eT:=L v17 lX
def ej:=L o5 v17
def jw:=L (s (a (a (s (m 5 (a (a lz v17) v6)) (m 4 v10)) oh) (m 48 v0)) (k 28)) v9
def jx:=L (k 3) v17
def jy:=L (s v10 (m 2 v5)) (m 4 z1)
def eU:=L (s v17 (k 32)) v13
def gr:=L (s v16 (k 32)) v13
def eV:=L (a lY (m 2 v16)) v15
def ek:=L (a oa (m 3 v17)) v14
def jA:=L v16 (s (m 4 v11) (k 32))
def jB:=L (m 4 v11) v13
def jC:=L (m 4 v11) v16
def jD:=L (n v0) v3
def i7:=L (m (-5) (k 32)) v16
def eW:=L (m 4 (s (s (a v8 (m 2 v13)) v7) v4)) v17
def eX:=L (s (m 4 v13) (m 2 (a v4 v0))) v17
def i8:=L lJ v16
def i9:=L (k 32) v15
def ia:=L (s v17 lJ) v15
def ib:=L (a oa (m 3 v17)) v16
def gs:=L (m 2 v2) v4
def ic:=L (a lY (m 2 v17)) v15
def ie:=L (a oa (m 3 v18)) v14
def jF:=L (m 4 (s (s (a v16 od) v7) v4)) v18
def ig:=L o5 v18
def jG:=L (a lY (m 2 v18)) v15
def b0:Int:=6124294008
def b1:Int:=19382600336
def b2:Int:=3230433384
def b3:Int:=37906224136
def b4:Int:=824731048
def bb:Int:=94635153712
def be:Int:=9763427674
def bg:Int:=2245934874
def bh:Int:=929691972
def bj:Int:=1597150032
def bm:Int:=43901614410
def bo:Int:=2195080710
def bp:Int:=2789075916
def bq:Int:=4791450096
def br:Int:=6737804622
def bt:Int:=29290283022
def bu:Int:=4390161420
def bx:Int:=35121290806
def bB:Int:=8780323604
def bC:Int:=16152166920
def bD:Int:=189531120680
def bE:Int:=30621470040
def bF:Int:=4123655240
def bG:Int:=96913001680
def bH:Int:=21950807100
def bI:Int:=3194300464
def bJ:Int:=43901618020
def bP:=-31639911249
def bQ:Int:=775158632
def bT:Int:=15103885239
def ca:=-10293876589
def cd:Int:=30207770478
def ci:Int:=1550317264
def cj:Int:=18953112068
def ck:Int:=301341285108
def cl:Int:=45311655717
def cm:Int:=56490288373
def cn:Int:=9582901392
def cq:Int:=1615216692
def cr:Int:=163666426116
def cs:Int:=2195080901
def ct:Int:=3062147004
def cu:Int:=412365524
def cv:Int:=9691300168
def cB:=-30881629767
def cC:Int:=130612551480
def cD:Int:=309509342444
def cE:Int:=35728754325
def cH:Int:=1097540355
def cI:Int:=146338714700
def cJ:Int:=155002570408
def cK:Int:=31433706867
def cL:Int:=4390161802
def cM:Int:=44113793514
def cN:Int:=4650951792
def cO:Int:=628165570948
def cP:Int:=75335321277
def cV:Int:=11909584775
def cW:Int:=15253741614
def cX:Int:=1531073502
def cY:Int:=200801293236
def cZ:Int:=2325475896
def d0:Int:=33387692313
def d1:Int:=39976754796
def d2:Int:=419827389982
def d3:Int:=43901614620
def d4:Int:=508560792
def d5:Int:=78449683424
def d6:Int:=96575199582
def di:=-158199556245
def dj:Int:=15971500320
def dk:Int:=206182762
def dl:Int:=22459348740
def dm:Int:=2474193144
def dn:Int:=473175768560
def dp:Int:=4845650084
def dq:Int:=6154436288
def dr:Int:=6585242703
def ds:Int:=68677451376
def dt:Int:=807608346
def du:Int:=9296919720
def dv:Int:=97634276740
def dH:Int:=100447095036
def dI:Int:=12643866216
def dJ:Int:=14633871400
def dK:Int:=1513039956
def dL:Int:=18372882024
def dM:Int:=18463292928
def dN:Int:=21950807205
def dO:Int:=31940165504
def dP:Int:=365846785
def dQ:Int:=399287401
def dR:Int:=50845805380
def dS:Int:=58147801008
def dT:Int:=65852419810
def dU:Int:=81833212848
def dV:Int:=81991287496
def dW:Int:=9476556034
def dX:Int:=9691300152
def el:Int:=10229151606
def em:Int:=125734827048
def en:Int:=159999988000
def eo:Int:=164199473148
def ep:Int:=16686423890
def er:Int:=18965799324
def es:Int:=2195080519
def et:Int:=23658788428
def eu:Int:=3194300064
def ev:Int:=31943004640
def ew:Int:=33331821176
def ey:Int:=47317576856
def ez:Int:=49054553956
def eA:Int:=6154430976
def eB:Int:=61723783492
def eC:Int:=618548286
def eD:Int:=6460866768
def eE:Int:=7751586320
def eF:Int:=90623311434
def eY:=-102938765890
def eZ:=-206204487
def f0:=-3367171041
def f1:Int:=103784019948
def f2:Int:=11156303664
def f3:Int:=113718672408
def f4:Int:=11510297774
def f5:Int:=120831081912
def f6:Int:=12248588016
def f7:Int:=1237096572
def f8:Int:=133824567902
def f9:Int:=144825674744
def fa:Int:=148958316596
def fb:Int:=157833187072
def fc:Int:=158424158812
def fd:Int:=1649462096
def fe:Int:=169636441248
def ff:Int:=179355550206
def fg:Int:=18603807168
def fh:Int:=189270307424
def fi:Int:=19165800384
def fj:Int:=19378208298
def fk:Int:=193789658
def fl:Int:=23020579612
def fm:Int:=234163412
def fo:Int:=25111773759
def fp:Int:=254637251468
def fq:Int:=26951218488
def fr:Int:=283905461136
def fs:Int:=2960136224
def ft:Int:=30184984590
def fu:Int:=31639911249
def fv:Int:=34999220146
def fw:Int:=38331605568
def fx:Int:=387579316
def fy:Int:=38765200672
def fz:Int:=390332413916
def fA:Int:=421792855818
def fB:Int:=4557286684
def fC:Int:=47443338144
def fD:Int:=4845650076
def fE:Int:=512112145325
def fF:Int:=52619238364
def fG:Int:=57083158362
def fH:Int:=60415540956
def fI:Int:=649467065277
def fJ:Int:=6585242130
def fK:Int:=7352298919
def fL:Int:=75519426195
def fM:Int:=75812448272
def fN:Int:=87803228820
def fO:Int:=9482899662
def gy:=-20203026246
def gz:=-2542290269
def gA:=-301341285108
def gB:=-51469382945
def gC:=-618613461
def gD:=-63279822498
def gE:Int:=100692568260
def gF:Int:=104295144070
def gG:Int:=109424523136
def gH:Int:=122397901996
def gI:Int:=125268585232
def gJ:Int:=130941797464
def gK:Int:=131704854060
def gL:Int:=132846032286
def gM:Int:=134142657660
def gN:Int:=135678202352
def gO:Int:=141723789492
def gP:Int:=151038852390
def gQ:Int:=178180603376
def gR:Int:=180646057606
def gS:Int:=184711406380
def gT:Int:=192934168496
def gU:Int:=210605144716
def gV:Int:=226841138240
def gW:Int:=234022249520
def gX:Int:=265343568952
def gY:Int:=281270444348
def gZ:Int:=290739005040
def h0:Int:=300871987364
def h1:Int:=302077704780
def h2:Int:=314337067620
def h3:Int:=332928641170
def h4:Int:=345242898468
def h5:Int:=376284727070
def h6:Int:=394022237520
def h7:Int:=439016144100
def h8:Int:=561390186322
def h9:Int:=562841026612
def ha:Int:=621479354220
def hb:Int:=904023855324
@[reducible] def c0:List FQ.C:=[p [hc,hd] [1,1],p [hd,hc] [1,1],p [iH,j6] [1,1]]
@[reducible] def c1:List FQ.C:=[p [jI,jS,l2] [1,2,1],p [j,lf,lo] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [ip,iu] [1,1],p [dx,eH] [1,-1],p [dx,hi] [1,1],p [fQ,dx] [-1,1],p [fQ,eH] [1,-1],p [fQ,hi] [1,1],p [hn,dx] [1,1],p [hn,fU] [1,1],p [fX,dx] [1,1],p [fX,fU] [1,1],p [fX,eH] [1,1],p [fY,dx] [1,1],p [fY,fU] [1,1],p [fY,eH] [1,1]]
@[reducible] def c3:List FQ.C:=[p [j,g1,iL,iM,iN] [1,1,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [j,hE,iO,iT,iZ] [4,4,4,1,4],p [ee,hU,j7,ja,jc,df,jm] [2,2,4,1,1,-2,2],p [j,bd,i6,jz,jE,jH,W] [7,1,1,3,1,2,3],p [ee,jJ,jK,jL,jM,jN,jO] [10,12,-6,1,10,-6,2],p [ee,bd,jP,jQ,jR,ih] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [j,hE,jT,jU,jV,jW,jX,jY] [67,43,12,-2,1,1,52,56],p [j,hU,jZ,l0,l1,df,gu,W] [2,62,-4,2,1,-62,17,22]]
@[reducible] def c6:List FQ.C:=[p [j,g1,f,gv,ii,gw,ij,ik,l3] [14,6,1,2,2,2,5,-1,1],p [j,g1,f,gv,ii,gw,ij,ik,l4] [14,6,1,2,2,2,5,-1,1]]
@[reducible] def c7:List FQ.C:=[p [ee,bd,il,gv,q,l5,l6,l7,l8,l9] [10,14,6,6,2,2,12,-6,1,10],p [j,bd,f,la,gw,lb,lc,ld,lg,lh] [14,6,2,2,12,6,-6,1,16,6],p [j,bd,i6,li,lj,lk,ll,lm,gx,ln] [56,8,8,8,24,-4,-1,4,20,24],p [ee,bd,il,im,io,lp,lq,lr,ls,lu] [20,42,42,25,50,-10,15,1,5,2],p [lv,lw,im,io,lx,ly,iq,ir,it,ih] [2,40,40,80,10,1,40,2,-42,30]]
@[reducible] def c8:List FQ.C:=[p [M,i,b,j,q,d,c,y,e,cb,b7,dw,he,h,r,b5] [3,28429668102,126769025444,20574944730,33384515572,70976365284,14536950252,3292621065,dr,916609529,32467906043,27532089457,gC,4593220506,eC,2422825038],p [M,i,b,j,q,d,y,e,cb,b7,dw,he,h,r,bf,cF] [3,28429668102,126769025444,20574944730,33384515572,70976365284,3292621065,dr,916609529,32467906043,27532089457,gC,4593220506,eC,14536950252,2422825038],p [M,i,N,b,q,d,y,e,b9,hf,b7,ce,g,b8,bf,cF] [172,1629967637848,263344642344,8846597254324,6339981580,4069311609616,172316985276,245874268700,3038620821604,5486651928,3439999742000,1960257857544,-471497997687,35463435064,833451814448,138908635512],p [M,i,N,b,f,w,q,d,c,o,hf,t,eG,hg,D,cF] [4,b3,b0,251469652916,378664641556,287194975460,420,bb,b1,52681937250,1463387140,em,24322975549,b4,79022905006,b2],p [M,i,N,b,j,d,A,c,y,o,d7,d8,U,bU,D,hh] [2,cj,ct,101408232082,8355834558,40995643748,6321933108,cv,bo,dN,11682728370,cu,cq,54712261568,17560645403,38540819148],p [M,i,N,b,j,d,A,c,y,d7,d8,U,bU,dY,W,hh] [1,dW,cX,50704116041,4177917279,20497821874,3160966554,dp,cH,5841364185,dk,dt,27356130784,cs,dN,19270409574],p [M,i,N,b,j,d,c,y,e,dZ,d8,U,df,iv,W,iw] [2,cj,ct,62867412934,32682429144,ey,cv,bo,cL,9635204787,cu,cq,79999994000,cK,bm,cP],p [M,i,N,b,j,d,c,y,e,dw,dZ,d8,U,df,W,ix] [2,cj,ct,62867412934,13716629820,ey,cv,bo,cL,er,9635204787,cu,cq,-1833219058,bm,bm],p [M,i,N,b,w,d,y,o,bV,cb,dw,d7,dZ,d8,bf,cF] [6,56859336204,9186441012,188602238802,90554953770,141952730568,fJ,13170485406,82125992374,23237880044,33659517928,131704843230,28905614361,f7,29073900504,fD],p [M,i,N,b,w,d,c,y,o,bV,cb,dw,d7,d8,iy,iz] [6,56859336204,9186441012,188602238802,90554953770,141952730568,29073900504,fJ,13170485406,82125992374,23237880044,33659517928,131704843230,f7,28905614361,fD]]
@[reducible] def c9:List FQ.C:=[p [M,i,N,b,f,q,d,c,y,fP,b7,t,g,b8,U,eI,e0] [344,3259935275696,526689284688,27786764258695,19241070135008,2354250213975,8138623219232,1666903628896,188776924634,946069365086,1412550004201,0xd4acee52538,-2725401686986,70926870128,277817271024,2184577656,188776957486],p [M,i,N,b,f,w,A,c,bR,y,o,g,b8,U,eI,D,hj] [4,b3,b0,216954017134,3927678246668,3709137619820,bb,b1,757437241438,bu,bm,-356974018001,b4,b2,91219191266,bx,848656432704],p [M,i,N,b,q,d,c,e,b9,b7,ce,g,b8,U,fR,iA,bW] [4,b3,b0,238661030518,104943430090,bb,b1,bB,116098373380,101950801100,60974696868,bP,b4,b2,54330872190,bo,cC],p [M,i,N,b,f,w,q,d,c,bR,o,t,g,b8,U,D,hk] [4,b3,b0,405125302616,265983831776,cC,420,bb,b1,bH,bm,fe,bP,b4,b2,bx,bo],p [M,i,N,b,f,w,q,d,c,bR,o,t,g,b8,U,D,fS] [4,b3,b0,273420460016,134278989176,cC,d3,bb,b1,bH,bm,dU,bP,b4,b2,bx,bo],p [M,i,N,b,f,w,q,d,c,o,t,g,b8,U,D,fR,iB] [4,b3,b0,339272881316,gQ,cC,10975403970,bb,b1,bm,f1,bP,b4,b2,bx,32926210650,bo],p [M,i,N,b,f,w,q,d,c,bR,o,t,g,b8,U,D,hl] [4,b3,b0,280737395716,134278989176,cC,d3,bb,b1,dJ,bm,dU,bP,b4,b2,bx,dP],p [M,i,N,b,f,w,q,d,c,bR,o,t,g,b8,U,D,hm] [8,fM,f6,590742534232,327093463952,261225102960,87803229240,fh,fy,dJ,fN,gT,gD,fd,eD,70242581612,dP],p [M,i,N,b,w,q,d,c,e,b9,b7,g,b8,U,e1,e2,bW] [20,bD,bE,0xf32eeb7680,119217618780,723567859010,dn,bG,bJ,249228696560,344122420330,di,bF,bC,10602277578,373125972,321799587060],p [M,i,N,b,w,d,c,bR,o,b7,t,ce,g,b8,U,D,hk] [4,b3,b0,272133386728,cC,bb,b1,bH,43901613990,420,36644524940,132991916308,bP,b4,b2,35121290386,bo],p [M,i,N,b,w,q,d,c,e,b9,b7,g,b8,U,e1,eJ,bW] [20,bD,bE,0xf102eb334c,gM,719836599290,dn,bG,bJ,gV,h3,di,bF,bC,el,746251944,h2],p [M,i,N,b,f,w,q,d,c,o,t,g,b8,U,D,e1,eK] [4,b3,b0,267932758241,112328182076,108661744380,65852421720,bb,b1,bm,dU,bP,b4,b2,bx,cH,cH],p [M,i,N,b,w,q,d,c,e,b9,b7,g,b8,U,e1,eL,bW] [20,bD,bE,0xf14d0d5e64,136630164140,716105339570,dn,bG,bJ,224353631760,331684887930,di,bF,bC,el,124375324,311849561140],p [M,i,N,b,w,q,d,c,e,b9,b7,g,b8,U,e1,eM,bW] [140,1326717844760,214350290280,7242221348300,938998603620,5023931156150,3312230379920,678391011760,307311326140,1587887967680,2330500488190,-1107396893715,28865586680,113065168440,72350313186,373125972,2185434434460],p [M,i,N,b,f,w,q,d,c,o,t,g,b8,U,D,fR,iC] [4,b3,b0,240494249366,gQ,cC,10975403970,bb,b1,bm,f1,bP,b4,b2,bx,32926210650,bo],p [M,i,N,b,q,d,c,e,b9,b7,g,b8,U,eI,dy,e2,bW] [700,6633589223800,0xf9895d5308,45346027336630,32184992494780,0xf0ff19377d0,3391955058800,1536556630700,0xdf02cb91a84,0xdf4dfe276d8,-5581276633095,144327933400,565325842200,22146082260,249601085046,134538039204,21291321113460],p [M,i,N,b,w,q,d,c,e,b9,b7,g,b8,U,dy,eJ,bW] [20,bD,bE,1163000481935,gM,822128115350,dn,bG,bJ,gV,h3,di,bF,bC,5114575803,5860827747,467774341710],p [M,i,N,b,f,w,d,c,bR,e,b9,b7,g,b8,U,ho,fS] [20,bD,bE,1382027341060,496661995720,448479725280,dn,bG,h2,bJ,409166066340,424091105220,di,bF,bC,el,746251944],p [M,i,N,b,f,w,d,c,e,b9,b7,ce,g,b8,U,dy,eK] [44,416968465496,67367234088,2776959340018,576721298620,1370885644980,0xf25fa45510,213208603696,96583559644,4620,482917760820,0xfa78fef270,-348039023739,9072041528,35534767224,fJ,17560645680],p [M,i,N,b,w,q,d,c,e,b9,b7,g,b8,U,dy,eL,bW] [40,379062241360,61242940080,2345537056360,307357500300,1585647953230,946351537120,193826003360,87803236040,414610091500,646321189850,-316399112490,8247310480,32304333840,el,1953609249,896476498440],p [M,i,N,b,f,w,d,c,bR,e,b9,b7,ce,g,b8,U,hl] [4,b3,b0,242805797488,58415792720,cC,bb,b1,dJ,bB,420,d3,dU,bP,b4,b2,dP],p [M,i,N,b,w,q,d,c,e,b9,b7,g,b8,U,dy,eM,bW] [260,2463904568840,398079110520,0xdd4a2fc7310,1743854549580,0x99d1fdabde2,6151284991280,1259869021840,570721034260,2948934797120,4328072335210,-2056594231185,53607518120,209978169960,72350313186,5860827747,6022458164760],p [M,i,N,b,f,w,d,c,bR,e,b9,b7,t,g,b8,U,hm] [8,fM,f6,678545763472,502699922432,261225102960,fh,fy,dJ,17560647208,840,87803229240,gT,gD,fd,eD,dP],p [M,i,N,b,w,q,d,c,e,b9,b7,g,b8,U,e3,e2,bW] [100,947655603400,153107350200,6017491999150,171996990780,4996135380190,2365878842800,484565008400,219508090100,1882280137480,2038680428990,-790997781225,20618276200,80760834600,42409110312,12467907438,3093316796220],p [M,i,N,b,w,q,d,c,e,b9,b7,g,b8,U,e3,eJ,bW] [20,bD,bE,1120379016910,gM,924419631410,dn,bG,bJ,gV,h3,di,bF,bC,6819434404,4155969146,518920099740],p [M,i,N,b,f,w,q,d,c,o,t,g,b8,U,D,e3,eK] [4,b3,b0,309639291731,gQ,cC,d3,bb,b1,bm,f1,bP,b4,b2,bx,658524213,1536556497],p [M,i,N,b,w,q,d,c,e,b9,b7,g,b8,U,e3,eL,bW] [60,568593362040,91864410120,3381916896460,443987664440,2710919357040,1419527305680,gZ,gK,638963723260,978006077780,-474598668735,12370965720,48456500760,20458303212,2077984573,1515200607760],p [M,i,N,b,w,q,d,c,e,b9,b7,g,b8,U,e3,eM,bW] [400,3790622413600,612429400800,22449140029660,2682853153200,18488392628200,9463515371200,1938260033600,878032360400,4536822764800,6658572823400,-3163991124900,82473104800,323043338400,144700626372,6233953719,0x97068f6d830],p [M,i,N,b,f,q,d,c,y,fT,fP,b7,t,g,b8,U,e0] [344,3259935275696,526689284688,27786764258695,19241070135008,2354250213975,8138623219232,1666903628896,186592346978,2184577656,946069365086,1412550004201,0xd4acee52538,-2725401686986,70926870128,277817271024,188776957486],p [M,i,N,b,f,w,q,d,c,fP,t,hp,g,b8,U,fV,e0] [12,f3,dL,0xf73375cbbe,1199651281301,332570452923,4240,fr,dS,dT,640614186284,1490,-116870544667,dm,dX,es,dr],p [M,i,N,b,f,w,q,d,c,bR,o,g,b8,U,fV,D,hj] [4,b3,b0,133051761568,14514177680,174514165680,d3,bb,b1,f1,bm,-55756682311,b4,b2,1463387140,bx,em],p [M,i,N,b,w,q,d,c,bR,e,o,b7,g,b8,U,ho,fS] [20,bD,bE,1133696343200,448479725280,248330997860,dn,bG,h2,153653330,43747964690,175760107360,di,bF,bC,el,746251944]]
@[reducible] def c10:List FQ.C:=[p [M,i,N,b,j,q,d,c,bR,e,b9,b7,g,b8,U,e4,e2] [4,b3,b0,337439662468,39023889768,67685640568,bb,b1,bH,bB,116098373380,101950801100,bP,b4,b2,fe,bo],p [M,i,N,b,w,q,d,c,bR,e,b9,b7,g,b8,U,e4,eJ] [4,b3,b0,247197571852,48779338632,70124502784,bb,b1,bH,bB,23417420548,55610324684,bP,b4,b2,dU,bo],p [M,i,N,b,w,q,bX,d,c,e,b9,b7,g,b8,U,e4,eK] [4,b3,b0,302074589602,26828531532,15247485034,65852421300,bb,b1,bB,45368227648,66585728234,bP,b4,b2,fe,bo],p [M,i,N,b,w,q,d,c,bR,e,b9,b7,g,b8,U,e4,eL] [4,b3,b0,254514507552,48779338632,70124502784,bb,b1,dJ,bB,23417420548,55610324684,bP,b4,b2,dU,dP],p [M,i,N,b,w,q,d,c,bR,e,b9,b7,g,b8,U,e4,eM] [8,fM,f6,523662886504,68290934464,154882876968,fh,fy,dJ,17560647208,76102583896,125854520768,gD,fd,eD,gT,dP],p [M,i,N,b,q,d,c,e,b9,b7,ce,g,b8,U,dy,e2,bW] [16,151624896544,24497176032,0xf4b0d645db,691428081310,378540614848,77530401344,35121294416,355731749140,353472332210,26575298712,-126559644996,3298924192,12921733536,5433087219,3347235621,468119333730],p [M,i,N,b,f,w,d,c,y,o,t,hp,cQ,fW,cF,D,eI] [4,b3,b0,646584183026,2654231657486,1860336159990,bb,b1,bu,bm,476947742748,bm,-97492332969,b4,b2,bx,bm],p [M,i,N,b,f,w,q,bX,d,c,o,t,cQ,fW,cF,D,fV] [4,b3,b0,258786588616,287934638876,196464972780,420,bH,bb,b1,bm,em,-24322975549,b4,b2,bx,1463387140],p [M,i,N,b,f,w,q,bX,d,c,fT,b7,t,cQ,fW,cF,iD] [36,341156017224,55118646072,2588098841168,2885552608150,1526725883414,188776938748,57072099988,851716383408,174443403024,35121290978,373163720680,0xeef13dfbe8,-201346137317,7422579432,29073900456,cL],p [M,i,N,b,f,w,q,bX,d,c,fT,b7,t,eG,hg,e0,cF] [4,b3,b0,367808939733,391103443171,93296173489,2195078819,13170485024,bb,b1,es,32926209905,195977418936,36030074197,b4,cs,b2],p [M,i,N,b,w,d,c,y,cb,d7,dZ,d8,U,bU,e0,hq,iE] [4,b3,b0,136710230373,42809321972,bb,b1,es,169636452708,43901610800,19270409574,b4,b2,117190666028,cs,103784032898,10975404505],p [x,ba,b,j,d,A,h,y,bk,o,bN,bf,l,eN,d9,iF,bc] [4,b0,16310303212,ez,dV,dI,b1,bu,70242581612,bB,b3,fc,gG,b4,dH,5841364185,b2],p [x,ba,b,j,d,A,h,y,bk,o,bN,bf,l,g,bK,bc,d9] [4,b0,16310303212,ez,dV,dI,b1,bu,70242581612,bB,b3,fc,gG,f0,b4,b2,dH],p [x,i,ba,b,j,d,A,h,y,e,l,g,bK,bc,iG,W,bz] [4,b3,b0,116757398248,149501648992,dV,dI,b1,bu,bB,gG,f0,b4,b2,dH,fN,80376255396],p [x,ba,b,d,A,h,y,bk,o,bV,l,g,bK,dz,d9,e5,bc] [4,b0,65364857168,dV,dI,b1,bu,21188027656,bB,ez,60369969180,f0,b4,fc,dH,-37906224136,b2],p [x,ba,b,d,A,h,y,bk,o,bV,l,g,bK,d9,dA,dB,bc] [12,dL,196094571504,245973862488,37931598648,dS,13170484260,63564082968,26340970812,147163661868,181109907540,-10101513123,dm,ck,-437366252300,b3,dX],p [x,ba,b,d,A,h,y,bk,o,bV,l,g,bK,d9,e6,e7,bc] [4,b0,65364857168,dV,dI,b1,bu,21188027656,bB,ez,60369969180,f0,b4,dH,120517934676,b3,b2],p [x,b,d,A,h,y,bk,o,bV,bN,bf,l,fZ,g0,r,bc,d9] [4,65364857168,dV,dI,b1,bu,21188027656,bB,ez,b3,fc,60369969180,5841364185,b4,b0,b2,dH],p [x,i,j,d,h,y,e,l,bY,bz,cf,cw,cx,e8,df,W,iI] [1,dW,79208628026,et,dp,cH,cs,62867413454,-9689104149,20094063849,cX,dk,dt,fO,-22867416454,dN,cK],p [x,i,f,w,d,A,h,y,bk,o,bY,bz,cf,cw,cx,hr,g2] [2,cj,75919818058,ft,15883869989,cK,cv,bo,bx,cL,43489205436,40188127698,ct,cu,cq,cP,62867413174],p [x,i,j,d,h,y,bk,o,bV,l,bY,bz,cf,cw,cx,hr,iJ] [1,dW,47774921159,et,dp,cH,8994354990,cs,8566290413,31433706587,21744602718,20094063849,cX,dk,dt,dN,cK],p [x,i,b,j,d,h,y,e,b9,cb,eO,l,bY,bz,iK,cw,hs] [1,dW,13384516792,24907504705,et,dp,cH,cs,fO,fO,dN,39999997000,eZ,20094063849,cX,dk,dt],p [x,i,ba,b,j,d,h,y,e,l,bz,cg,e9,bi,W,eP,ht] [4,b3,b0,91469665816,225364846288,bb,b1,bu,bB,en,80376255396,-9689104149,b4,b2,fN,125734827468,37931598648],p [x,i,ba,b,f,d,A,h,y,e,l,bz,cg,e9,bi,W,hu] [2,cj,ct,32682428584,75919818058,15883869989,cK,cv,bo,cL,ft,40188127698,10872301359,cu,cq,bm,cP],p [z,c,b,j,q,hv,r,h,e,ea,V,t,d7,b5,bX] [2,be,93009826928,23505643353,2638985564,179712293,20,ci,bI,bT,bj,30861891746,9450311904,bg,bh],p [z,c,B,b,f,q,r,h,V,b7,t,da,g,I,cy,db] [86,d2,d6,6835438224319,5251690154742,263464634377,860,32324912364,ds,477773415337,3475133007112,210170589044,-529659659655,d1,38476939104,34338729988],p [z,c,B,b,f,w,r,bv,h,o,J,g,I,cy,D,hw] [2,be,bg,77251820421,522982406018,584706189510,20,196485753101,ci,bT,bj,-86046757840,bh,bT,cV,213186788372],p [z,c,B,b,f,q,r,o,V,t,g,I,cy,D,hx,co] [86,d2,d6,6212356774994,3425913788276,494942783034,860,fI,ds,3373336450976,-442636703951,d1,5312,fE,ew,333318206448],p [z,c,B,b,f,r,bv,o,J,g3,t,g,I,D,cc,hy] [2,be,bg,gS,85826841692,20,dq,bT,bj,eA,d5,ca,bh,cV,bQ,798574802],p [z,c,B,b,f,r,o,J,t,g,I,cy,D,cc,hz,hA] [86,d2,d6,7712288727914,3425913788276,860,fI,333318206448,3373336450976,-442636703951,d1,5312,fE,ew,264640755072,494942783034],p [z,c,B,b,f,w,r,bv,o,t,g,I,D,cc,hB,hC] [2,be,bg,ff,85427554291,5755143575,20,5755148887,bT,d5,ca,bh,cV,bQ,1996437433,bj],p [z,c,B,b,f,r,h,o,J,t,da,g,I,cy,D,hD] [86,d2,d6,5639906121764,779218547604,860,66663642352,fI,ds,1716670618880,116737291872,-205438162559,d1,48059840496,fE,1202814449562]]
@[reducible] def c11:List FQ.C:=[p [z,c,B,b,f,w,q,r,bv,o,J,t,g,I,D,eb] [2,be,bg,gL,39317323772,eA,14704597838,20,dq,bT,bj,fC,ca,bh,cV,bQ],p [z,c,B,b,f,w,r,o,V,J,t,g,I,D,eQ,hF] [6,bt,br,468068210326,168550449096,fl,60,cl,fB,fm,165350609980,cB,bp,cE,fv,cZ],p [z,c,B,b,f,w,q,r,bv,o,J,t,g,I,D,hG] [6,bt,br,406289683178,117951971316,dM,cM,60,10711722544,cl,bq,142330014432,cB,bp,cE,fx],p [z,c,B,b,f,w,q,r,bv,o,J,t,g,I,D,hH] [6,bt,br,fA,fa,dM,cM,60,fs,cl,bq,fb,cB,bp,cE,fk],p [z,c,B,b,q,r,o,V,b7,t,g,I,cy,D,dC,co] [86,d2,d6,4197088014376,2789268651172,860,401272620455,ds,248194444822,0xfb317a7520,-504649394511,d1,31006350592,263917700503,ew,968948284688],p [z,c,B,b,w,r,bv,o,J,t,ce,g,I,D,dC,cc] [40,195268553480,44918697480,2710874654155,115102871500,400,131074473780,h1,31943000640,710725251560,826325424840,-205877531780,18593839440,238191695500,dQ,bT],p [z,c,B,b,q,r,bv,o,J,t,ce,g,I,D,g4,eb] [10,48817138370,11229674370,581322929440,gF,100,61544336320,fL,7985750160,154309458730,21362922230,gB,4648459860,59547923875,1538607744,2337185416],p [z,c,B,b,q,r,o,V,t,ce,g,I,cy,D,dC,dD] [1250,6102142296250,1403709296250,71454180837420,0xaf2f9176f1e,12500,9439928274375,998218770000,19288682341250,0x96ceb108e1e,-6433673027485,581057482500,79680,7443490484375,242237073828,242237071172],p [z,c,B,b,f,w,q,r,bv,o,J,t,g,I,D,hI] [6,bt,br,fA,fa,dM,cM,60,fs,cl,bq,fb,cB,bp,cE,fk],p [z,c,B,b,w,r,o,V,J,t,ce,g,I,D,eQ,hJ] [6,bt,br,279146570458,fl,60,cl,fB,fm,81075385432,84275224548,cB,bp,cE,fv,cZ],p [z,c,B,b,q,r,e,b9,V,b7,t,g,I,cy,dc,co] [86,d2,d6,4228094359656,4370592260452,860,137354919952,1119848166450,ds,1209391148502,117670196576,-566662085071,d1,62012695872,ew,2604532998208],p [z,c,B,b,f,w,r,bv,o,J,t,g,I,D,dc,cc] [20,dv,dl,1727673080895,766432314690,57551435750,200,89494480950,gP,dj,736582346120,eY,du,119095847750,dQ,fK],p [z,c,B,b,f,w,q,r,o,J,t,g,I,D,dc,dD] [110,536988522070,123526418070,7814272769490,2466662164260,214234158720,808752881090,1100,830713688145,87843251760,2823618048800,-566163212395,51133058460,655027162625,12425954496,30207770264],p [z,c,B,b,q,r,o,V,t,g,I,cy,D,dd,bU,co] [86,d2,d6,3483798390354,4975359675994,860,fI,ds,598268548416,-535655739791,d1,46509523232,fE,ew,1457585593324,2286717959088],p [z,c,B,b,f,w,r,bv,o,J,t,g,I,D,dd,cc] [20,dv,dl,1735658828915,786396684740,61544309760,200,85501606940,gP,dj,744568094140,eY,du,119095847750,dQ,fK],p [z,c,B,b,f,q,r,bv,o,J,t,g,I,D,g4,eb] [10,48817138370,11229674370,602685851670,42725844460,gF,100,61544336320,fL,7985750160,175672380960,gB,4648459860,59547923875,1538607744,2337185416],p [z,c,B,b,f,w,q,r,o,J,t,g,I,D,dd,dD] [50,244085691850,56148371850,3583007054190,1290654908700,153860774400,367614945950,500,377597130975,39928750800,1339944360800,-257346914725,23242299300,297739619375,6212977248,13165988552],p [z,c,B,b,j,f,q,r,cG,bn,ea,V,t,g,I,db] [2,be,bg,155768131150,2157943673,120771990716,4040916435,20,751742148,4744617728,3994083067,bj,88875578240,-12031525725,bh,798575116],p [z,c,B,b,j,f,i,r,V,t,da,g,I,ec,W,db] [2,be,bg,158290354900,138089556,120069497624,5755148887,20,bj,90896640558,1996437433,-13033848589,bh,250580716,22222019318,798575116],p [z,c,B,b,w,r,bv,e,b9,bV,J,b7,g,I,ec,hw] [6,bt,br,238309185380,64972810848,60,160793323296,cn,29575228194,31970952600,bq,cM,-70339926535,bp,ci,188839532352],p [z,c,B,b,j,f,q,r,e,V,t,g,I,W,hx,co] [2,be,bg,144473411766,5312,79672410716,f4,20,bI,bj,d5,ca,bh,cd,bQ,eE],p [z,c,B,b,f,r,bv,e,J,g3,t,g,I,W,cc,hy] [2,be,bg,gS,85826841692,20,dq,bI,bj,eA,d5,ca,bh,cd,bQ,798574802],p [z,c,B,b,j,f,r,e,J,t,g,I,W,cc,hz,hA] [2,be,bg,ff,5312,79672410716,20,bI,eE,d5,ca,bh,cd,bQ,dq,f4],p [z,c,B,b,f,w,r,bv,e,t,g,I,W,cc,hB,hC] [2,be,bg,ff,85427554291,5755143575,20,5755148887,bI,d5,ca,bh,cd,bQ,1996437433,bj],p [z,c,B,f,r,e,J,g3,t,iP,g,I,W,cc,iQ,iR] [2,be,bg,85826841692,20,bI,bj,eA,d5,dq,ca,bh,cd,bQ,gS,185509981182],p [z,c,B,b,f,r,h,e,cG,J,t,da,g,I,W,hD] [86,d2,d6,5639906121764,779218547604,860,18603801856,137354919952,48059840496,ds,1716670618880,116737291872,-205438162559,d1,1298934130554,1202814449562],p [z,c,B,b,f,w,q,r,bv,e,J,t,g,I,W,eb] [2,be,bg,gL,39317323772,eA,14704597838,20,dq,bI,bj,fC,ca,bh,cd,bQ],p [z,c,B,b,f,w,r,e,V,J,t,g,I,W,eQ,hF] [6,bt,br,468068210326,168550449096,fl,60,cn,fB,fm,165350609980,cB,bp,eF,fv,cZ],p [z,c,B,b,f,w,q,r,bv,e,J,t,g,I,W,hG] [6,bt,br,406289683178,117951971316,dM,cM,60,10711722544,cn,bq,142330014432,cB,bp,eF,fx],p [z,c,B,b,f,w,q,r,bv,e,J,t,g,I,W,hH] [6,bt,br,fA,fa,dM,cM,60,fs,cn,bq,fb,cB,bp,eF,fk],p [z,c,B,b,j,q,r,e,V,t,ce,g,I,W,hK,co] [2,be,bg,139519344848,5312,f4,20,bI,bj,38613478066,39836205358,ca,bh,cd,bQ,eE],p [z,c,B,b,f,w,r,bv,e,J,t,g,I,W,dC,cc] [40,195268553480,44918697480,3537200078995,1652650849680,115102871500,400,131074473780,63886009280,31943000640,1537050676400,-205877531780,18593839440,604155409560,dQ,bT]]
@[reducible] def c12:List FQ.C:=[p [z,c,B,b,j,f,q,r,e,V,t,g,I,W,iS,co] [2,be,bg,gL,5312,33162892796,27013470414,20,bI,bj,fC,ca,bh,cd,bQ,eE],p [z,c,B,b,f,q,r,bv,e,J,t,g,I,W,g4,eb] [10,48817138370,11229674370,602685851670,42725844460,gF,100,61544336320,15971502320,7985750160,175672380960,gB,4648459860,gP,1538607744,2337185416],p [z,c,B,b,j,f,q,r,e,V,t,g,I,W,dC,dD] [2,be,bg,130908135706,5312,33162892796,19261884094,20,bI,bj,fC,ca,bh,cd,fx,fx],p [z,c,B,b,f,q,r,e,V,t,g,I,W,dC,g5,co] [130,634622798810,145985766810,8538097814070,1845525216380,1678359182510,1300,207629530160,103814752080,2928785571680,-669101978285,60429978180,1963505081070,3875785192,7751587648,426337061680],p [z,c,B,b,f,w,q,r,bv,e,J,t,g,I,W,hI] [6,bt,br,fA,fa,dM,cM,60,fs,cn,bq,fb,cB,bp,eF,fk],p [z,c,B,b,w,r,e,V,J,t,ce,g,I,W,eQ,hJ] [6,bt,br,279146570458,fl,60,cn,fB,fm,81075385432,84275224548,cB,bp,eF,fv,cZ],p [z,c,B,b,j,f,q,r,e,V,t,g,I,W,hK,co] [2,be,bg,ff,5312,79672410716,f4,20,bI,bj,d5,ca,bh,cd,bQ,eE],p [z,c,B,b,f,w,r,bv,e,J,t,g,I,W,dc,cc] [20,dv,dl,1727673080895,766432314690,57551435750,200,89494480950,ev,dj,736582346120,eY,du,h1,dQ,fK],p [z,c,B,b,f,w,q,r,e,J,t,g,I,W,dc,dD] [110,536988522070,123526418070,7814272769490,2466662164260,214234158720,808752881090,1100,175686525520,87843251760,2823618048800,-566163212395,51133058460,1661427376290,12425954496,30207770264],p [z,c,B,b,f,q,r,e,V,t,g,I,W,dc,g5,co] [250,1220428459250,280741859250,0xf03c4bd783e,3525235968780,3299166769910,2500,399287558000,199643754000,5620354452640,-1286734573625,116211496500,3775971309750,3875785192,15503173968,930189774080],p [z,c,B,b,j,r,e,V,g,I,ec,W,dc,df,hL,gu] [150,732257075550,168445115550,4933567935130,3339710472960,1500,239572534800,119786252400,-735617363135,69726897900,7284676208,2265582785850,47209883088,4629283761900,3667520503920,8198313340890],p [z,c,B,b,f,w,r,bv,e,J,t,g,I,W,dd,cc] [20,dv,dl,1735658828915,786396684740,61544309760,200,85501606940,ev,dj,744568094140,eY,du,h1,dQ,fK],p [z,c,B,b,f,w,q,r,e,J,t,g,I,W,dd,dD] [50,244085691850,56148371850,3583007054190,1290654908700,153860774400,367614945950,500,79857511600,39928750800,1339944360800,-257346914725,23242299300,755194261950,6212977248,13165988552],p [z,c,B,b,f,q,r,e,V,t,g,I,W,dd,g5,co] [190,927525629030,213363813030,0xb63d983813a,2685380592580,2566278680050,1900,303458544080,151729253040,4274570012160,-977918275955,88320737340,2869738195410,3875785192,11627380808,736400195760],p [z,c,B,b,j,r,e,V,g,I,W,dd,df,hL,gu,iU] [2,be,bg,66023728342,47443343456,20,bI,bj,ca,bh,cd,bQ,eB,54261104240,120966326478,933820224],p [z,c,B,b,j,f,r,J,b7,t,da,g,I,ec,hq,db] [2,be,bg,158290354900,138089556,120069497624,20,bj,14704597838,76192042720,9348736352,-13033848589,bh,250580716,7187176358,798575116],p [z,c,B,b,f,w,r,h,o,J,t,da,cQ,g6,D,cy] [2,be,bg,257036538251,899252876949,601407224781,20,ci,bT,bj,179784717830,16701035271,-32750060747,bh,cV,bT],p [z,c,B,b,f,w,i,r,o,V,t,da,cQ,g6,D,ec] [6,bt,br,371056299620,261569484936,93019019904,17265446661,60,cl,bq,176860907754,5989312299,-23130043447,bp,cE,ci],p [z,c,B,b,f,w,q,i,r,cG,V,b7,t,cQ,g6,iV] [18,87870849066,20213413866,1239181054117,958088081570,194585770648,33806192519,20341456304,180,12355705144,14374350288,127949215991,531558965184,-63563525029,8367227748,1597150232],p [z,c,B,b,f,w,q,r,cG,bn,V,iW,b7,t,eG,iX] [6,bt,br,393639461460,315917007790,90150135556,743053902,60,3453089118,3453089118,bq,399287558,42527747388,161214819408,18525924623,bp],p [z,c,B,b,j,r,h,o,bV,bn,cb,J,dw,d7,dZ,iY] [12,58580566044,13475609244,372887611092,126278220492,120,9301903584,19165802784,68603482720,9582900192,45562834004,9582900192,146078159020,162080822484,56442256767,5578151832]]
@[reducible] def c13:List FQ.C:=[p [x,ba,f,w,d,h,y,e,de,o,bl,cb,bN,bf,l,eN,d9,hM] [8,f6,15171772840,72980505620,fh,fy,3419527578,7894981501,5360795262,9665665707,5360795262,140192740440,fM,223386490664,256830447958,fd,154163276592,eD],p [x,ba,b,f,bw,d,A,h,y,e,bl,bN,bf,l,hN,eN,cp,hM] [20,bE,cO,dK,cJ,cD,cr,bG,bH,bJ,cI,bD,fz,d4,21016726593,bF,ck,bC],p [x,ba,b,f,bw,d,A,h,y,e,bl,bN,bf,l,hN,eN,cp,bc] [20,bE,cO,dK,cJ,cD,cr,bG,bH,bJ,cI,bD,fz,d4,21016726593,bF,ck,bC],p [x,ba,f,d,A,h,y,e,b9,bl,bN,bf,l,g,bK,bc,cp,j0] [28,42870058056,1349819882216,307679965232,354766110752,gN,30731129940,61462265228,1781708823420,798777141720,gX,1300264064620,251978213488,109559326333,5773117336,22613033688,798777141720,cO],p [x,ba,b,j,bw,d,A,h,y,e,l,g,bK,bc,cp,W,hO,e5] [20,bE,483339896204,f9,ck,cD,cr,bG,bH,bJ,145334235536,d0,bF,bC,ck,h7,-390332413916,-189531120680],p [x,ba,b,j,bw,d,A,h,y,e,l,g,bK,bc,cp,W,dA,dB] [60,91864410120,1450019688612,434477024232,hb,928528027332,490999278348,gZ,65852421300,gK,436002706608,100163076939,12370965720,48456500760,hb,1317048432300,-981466121068,bD],p [x,ba,b,j,bw,d,A,h,y,e,l,g,bK,bc,cp,W,e6,e7] [20,bE,483339896204,f9,ck,cD,cr,bG,bH,bJ,145334235536,d0,bF,bC,ck,h7,cY,bD],p [x,ba,b,d,A,h,y,bk,bV,bN,bf,l,g,bK,bc,cp,dY,g7] [20,bE,cO,cD,cr,bG,bH,294190469356,f9,bD,fz,d4,d0,bF,bC,ck,bJ,ck],p [x,ba,b,f,bw,d,A,h,y,e,bl,l,g,bK,dz,cp,e5,bc] [20,bE,cO,dK,cJ,cD,cr,bG,bH,bJ,cI,d4,d0,bF,fz,ck,-189531120680,bC],p [x,ba,b,f,bw,d,A,h,y,e,bl,l,g,bK,cp,dA,dB,bc] [60,91864410120,1884496712844,4539119868,465007711224,928528027332,490999278348,gZ,65852421300,gK,h7,1525682376,100163076939,12370965720,hb,-981466121068,bD,48456500760],p [x,ba,b,f,bw,d,A,h,y,e,bl,l,g,bK,cp,e6,e7,bc] [20,bE,cO,dK,cJ,cD,cr,bG,bH,bJ,cI,d4,d0,bF,ck,cY,bD,bC],p [x,b,j,d,h,y,e,b9,bl,bN,bf,l,hP,fZ,g0,r,bc,cp] [28,967620512944,42744427276,498779649868,gN,30731129940,61462265228,552810940044,389144513928,gX,480998809036,76189697608,cr,3309867993,5773117336,42870058056,22613033688,389144513928],p [x,ba,b,j,d,h,de,o,bV,bl,bN,bf,l,g8,ed,g0,eG,bc] [4,b0,31587258540,27807583496,bb,b1,bu,bB,57072097352,bu,b3,27772551880,98537729228,70242583140,90613535688,b4,20943620133,b2],p [x,ba,b,j,d,h,de,o,bV,bl,bN,bf,l,g8,ed,hQ,U,bc] [4,b0,31587258540,27807583496,bb,b1,bu,bB,57072097352,bu,b3,27772551880,98537729228,70242583140,90613535688,18469426989,b4,b2],p [x,ba,b,j,d,h,de,o,bV,bl,bN,bf,l,g8,ed,ch,bK,bc] [4,b0,31587258540,27807583496,bb,b1,bu,bB,57072097352,bu,b3,27772551880,98537729228,70242583140,90613535688,18469426989,b4,b2],p [x,i,b,j,d,A,h,y,bk,o,bf,l,bY,r,hR,cR,j1,bi] [2,cj,8155151606,24527276978,40995643748,6321933108,cv,bo,bx,cL,60258967338,54712261568,-6734342082,ct,cu,fo,fo,cq],p [x,i,b,j,d,A,h,y,bk,o,bf,l,bY,cf,hS,cR,j2,g9] [2,cj,8155151606,24527276978,40995643748,6321933108,cv,bo,bx,cL,60258967338,54712261568,-6734342082,ct,cu,fo,fo,cq],p [x,i,b,d,h,y,o,bf,l,bY,cf,cw,cR,ga,cx,e8,D,bU] [2,cj,32682428584,ey,cv,bo,dN,85546699770,ft,-19378208298,ct,cu,cK,cK,cq,er,17560645403,49815009410],p [x,i,b,d,h,y,bk,bf,l,bY,cf,cw,cR,ga,cx,e8,bU,j3] [2,cj,32682428584,ey,cv,bo,bm,85546699770,ft,-19378208298,ct,cu,cK,cK,cq,er,49815009410,cL],p [x,i,f,bw,bd,A,h,y,e,bl,bf,l,hT,bA,cQ,r,j4,bc] [4,b3,375982365752,62256344528,609792404,95244946116,b1,bu,bB,29267742940,102671919540,125734826348,156279152232,-91524087468,37933368909,b0,b4,b2],p [x,i,ba,b,f,bw,d,A,h,y,e,bl,bf,l,bA,hV,cF,g9] [20,bD,bE,cO,dK,cJ,cD,cr,bG,bH,bJ,cI,cY,d4,gA,d0,bF,bC],p [x,i,b,f,bw,d,A,h,y,e,bl,bf,l,bA,dE,r,eR,cx] [20,bD,cO,dK,cJ,cD,cr,bG,bH,bJ,cI,cY,d4,gA,d0,bE,bF,bC],p [x,i,ba,j,d,h,y,e,j5,bA,bz,cg,e9,bi,hW,W,hX,bU] [4,b3,b0,27433259640,56703555064,b1,bu,bB,er,-18965799324,42444656748,eZ,b4,b2,213538055168,fN,144700625672,84136790704],p [x,i,ba,d,A,h,y,bk,bV,bf,l,bA,cg,e9,bi,dY,g7,g2] [20,bD,bE,cD,cr,bG,bH,294190469356,f9,cY,d4,gA,d0,bF,bC,bJ,ck,cO],p [x,i,ba,b,j,d,h,y,bk,bA,bz,cg,e9,bi,g7,gb,bU,ef] [4,b3,b0,136710230853,170728741536,bb,b1,es,dT,-21950805400,36474644596,16256901368,b4,b2,32926209905,191587258108,en,cs],p [x,i,b,j,bw,d,h,de,bl,l,bS,bA,bz,eg,r,U,bc,ef] [12,f3,216106453224,81577090637,26340968348,fr,dS,6585241557,dT,414147544190,213538063298,587932256808,h9,-108090222591,dL,dm,dX,dr],p [x,i,bw,d,h,o,bf,l,bS,bA,bZ,eg,r,U,bc,D,hY,j8] [28,gX,573412295432,662446075984,gN,307311300870,148005218788,381379477952,218092792152,80866081024,184655109512,-67823729043,42870058056,5773117336,22613033688,245849035642,716857098636,30731129940],p [x,i,b,j,d,h,o,l,bA,bz,eg,r,U,bc,D,j9,gc,gd] [4,b3,9636452968,133171456468,bb,b1,bm,en,73842817074,228061889544,bP,b0,b4,b2,bx,51892009974,bo,95793624594],p [x,i,hZ,bw,d,h,o,bS,bA,bz,eg,r,U,bc,D,gf,gg,bU] [4,b3,94124813401,210,bb,b1,bm,63862416186,fe,eo,bP,b0,b4,b2,bx,65306275845,bo,269207878045],p [x,i,b,f,d,h,o,l,bS,bA,bz,eg,r,U,bc,D,gh,gi] [4,b3,73618562244,gW,bb,b1,bm,h6,gH,h4,gY,-53590718349,b0,b4,b2,bx,d3,bu],p [x,i,ba,b,j,bw,d,h,de,bl,l,bS,bA,bz,ch,eS,ef,bc] [12,f3,dL,216106453224,81577090637,26340968348,fr,dS,6585241557,dT,414147544190,213538063298,587932256808,h9,108090222591,dm,dr,dX],p [x,i,ba,b,j,bw,d,h,o,l,bS,bA,bz,ch,eS,D,gc,bc] [4,b3,b0,7646447434,7436629210,21950807310,bb,b1,bm,en,41911609086,em,eo,fu,b4,bx,bo,b2]]
@[reducible] def c14:List FQ.C:=[p [x,i,ba,w,d,h,o,l,bS,bA,bZ,i0,bz,ch,eS,D,gg,bc] [4,b3,b0,28818537556,bb,b1,bm,101794013924,27217891456,59702867268,18322262680,18322262260,eo,fu,b4,bx,bo,b2],p [x,i,ba,b,f,d,h,o,l,bS,bA,bz,ch,eS,D,gh,gi,bc] [4,b3,b0,73618562244,gW,bb,b1,bm,h6,gH,h4,gY,53590718349,b4,bx,d3,bu,b2],p [x,i,ba,b,f,d,h,de,bl,l,bS,bA,bZ,bz,bK,cS,ef,bc] [12,f3,dL,297683543861,102809687799,fr,dS,6585241557,dT,306229485205,187197094950,535250320112,52681936696,h9,dm,108090222591,dr,dX],p [x,i,ba,b,j,bw,d,h,o,l,bS,bA,bz,bK,cS,D,gc,bc] [4,b3,b0,7646447434,7436629210,21950807310,bb,b1,bm,en,41911609086,em,eo,b4,fu,bx,bo,b2],p [x,i,ba,hZ,d,h,o,l,bS,bA,bZ,i0,bz,bK,cS,D,gg,bc] [4,b3,b0,28818537556,bb,b1,bm,cC,27217891456,59702867268,18322262680,18322262260,eo,b4,fu,bx,bo,b2],p [x,i,ba,b,f,d,h,o,l,bS,bA,bz,bK,cS,D,gh,gi,bc] [4,b3,b0,73618562244,gW,bb,b1,bm,h6,gH,h4,gY,b4,53590718349,bx,d3,bu,b2],p [x,ba,b,j,d,A,h,y,e,b9,bl,l,bS,bA,hO,e5,eR,I] [4,b0,107967620870,22117185628,75256945414,fj,b1,bu,bB,72968926857,53590718559,28896436249,11129230771,gy,-42452944316,-37906224136,b4,b2],p [x,ba,b,d,A,h,y,e,b9,bl,l,bS,bA,bZ,dA,dB,eR,I] [12,dL,390254419494,225770836242,58134624894,dS,13170484260,26340970812,185731002129,149713562863,9279159049,22329099499,-82726264366,22117185628,-89452608812,b3,dm,dX],p [x,ba,b,bd,d,A,h,y,e,b9,bl,l,bS,bA,e6,e7,eR,I] [4,b0,107967620870,22117185628,97374131042,fj,b1,bu,bB,72968926857,53590718559,28896436249,11129230771,gy,4546720180,b3,b4,b2],p [b6,bi,b,j,bd,A,b5,h,bk,o,bn,cb,J,cT,bL,l,eh,jb] [1,1122967437,22240052509,32863835450,5307350382,5307350382,10,bQ,9465828121,1597150232,798575016,48031606,798575016,4881713837,16143283445,8833915202,18814085589,464845986],p [b6,bi,b,j,bd,A,b5,h,bk,o,bn,J,cT,bL,l,eh,g,dF] [6,br,f8,196798759852,dO,dO,60,cN,fG,cn,bq,bq,bt,96955763882,fF,112980576746,8343211945,bp],p [b6,bi,b,j,bd,b5,h,bk,o,bn,J,cT,bL,l,hP,eh,fZ,jd] [2,bg,41946508842,76246308452,7985041376,20,ci,19027719454,bI,bj,bj,be,29656907502,28186467956,7985041376,34998511790,1338845497,bh],p [b6,bi,b,j,b5,cG,bk,o,bn,J,cT,bL,l,eh,ed,hQ,je] [2,bg,5121936490,90516487012,20,ci,14376767662,bI,3147467296,bj,be,15470597070,58576316196,20812201358,50543972672,5642924797,bh],p [b6,bi,b,j,b5,cG,bk,o,bn,J,cT,bL,l,eh,ed,ch,dF] [2,bg,5121936490,90516487012,20,ci,14376767662,bI,3147467296,bj,be,15470597070,58576316196,20812201358,50543972672,5642924797,bh],p [b6,c,b,j,q,hv,b5,h,e,ea,V,l,bO,bM,cx,gj] [6,bt,68018151350,217293520687,60042050222,7626870807,60,cN,cn,cl,bq,118425654916,ep,45315095886,br,bp],p [b6,c,bi,f,bd,A,b5,h,e,bn,V,bL,l,ei,hT,bs,cQ,jf] [3,14645141511,3368902311,340729198905,111767173638,30380767784,30,cZ,4791450696,bT,2395725048,88936628389,133915106060,40693202927,109514575711,-55797088166,31723549952,1394537958],p [b6,c,bi,b,j,f,bd,A,b5,h,e,bn,V,bL,ei,bs,hV,jg] [5,24408569185,5614837185,186686984863,32342166559,52651286179,76764047019,14129754403,50,3875793160,7985751160,25173142065,3992875080,75217996841,31317146308,-56490288373,16367724683,2324229930],p [b6,c,f,i,bd,A,b5,h,e,bn,V,bL,l,bs,dE,cU,cz,jh] [3,14645141511,300035995978,150207778638,71073970711,71073970711,30,cZ,4791450696,bT,2395725048,307965779811,93221903133,-165311663877,31723549952,3368902311,1394537958,219029151422],p [b6,c,b,j,b5,h,e,b9,bn,V,bs,bM,dE,cU,cz,i1,ji] [2,be,62147935422,80000006000,20,ci,bI,154963579998,eB,bj,dO,78985362970,gz,bg,bh,90893801422,93663948996],p [b6,c,f,bd,A,b5,h,e,V,l,bM,dE,cU,cz,i1,W,jj] [12,58580566044,1139728442956,284295882844,284295882844,120,9301903584,19165802784,9582900192,372887612532,90630191772,-38417464069,13475609244,5578151832,446376705328,181246622868,661246655508],p [b6,c,b,j,b5,h,e,V,bL,l,bs,dE,cU,cz,W,jk,jl] [8,39053710696,1696607720,566895157968,80,6201269056,12777201856,6388600128,47633753808,246895133968,-54026940828,35277739635,8983739496,3718767888,f5,54026940828,181787602844],p [b6,c,b,j,f,bd,A,b5,h,bk,J,bL,bs,dE,cU,cz,dY,gk] [5,24408569185,155369838555,63659312867,27478144114,45446900711,45446900711,50,3875793160,fL,3992875080,75217996841,-56490288373,16367724683,5614837185,2324229930,7985751160,60483163453],p [b6,c,j,bd,A,b5,h,e,V,bL,ei,bs,cg,bX,dg,hW,W,hX] [4,19526855348,38708992532,59567235976,2156547516,40,3100634528,6388600928,eu,27200624536,28705344230,-28705344230,10346365335,4491869748,1859383944,180479359188,fH,153001215074],p [b6,c,b,j,b5,h,e,J,l,bs,bM,cg,bX,dg,W,eP,jn] [2,be,91317953352,gO,20,ci,bI,dO,eB,dO,78985362970,gz,bg,bh,cd,90893801422,30343015472],p [b6,c,b,j,b5,h,e,l,bM,cg,bX,dg,W,eP,ht,jo] [2,be,59377787848,gO,20,ci,bI,eB,15105031962,gz,bg,bh,cd,58953635918,dO,bj],p [b6,c,f,bd,A,b5,h,e,J,l,bs,bM,cg,bX,dg,W,eP,gx] [4,19526855348,923042404316,172355711900,172355711900,40,3100634528,6388600928,eu,357067123700,eu,36598664052,-33002000777,4491869748,1859383944,fH,232771252856,456381104756],p [b6,c,b,j,b5,h,e,J,l,bs,bM,cg,bX,dg,W,hu,gb] [4,19526855348,848303860,283447578984,40,3100634528,6388600928,eu,123447566984,eu,36598664052,25190812437,4491869748,1859383944,fH,fH,121101571900],p [b6,c,f,bd,A,b5,h,bk,J,bL,bs,cg,bX,dg,dY,gk,gx,g2] [24,117161132088,539314694096,320000024000,320000024000,240,fg,362493245736,fi,462901285424,-322080834484,65833215905,fq,f2,fw,341246634868,fp,745775225064],p [b6,c,b,j,b5,h,bk,J,bs,bM,cg,bX,dg,gk,gb,bU,db] [8,39053710696,264563244008,473326446272,80,3006968592,88888077272,6388600128,-22083936188,16252255472,43263490795,8983739496,3718767888,44444038636,341502626044,246895133968,bI],p [b6,c,bi,b,j,b5,cG,bn,V,l,cA,bs,bZ,bM,ch,dG,db] [6,bt,br,159071738116,140902580292,60,2255226444,22222019318,bq,130434666206,88828744872,258498068482,8128666238,206996253362,36094577175,bp,2395725348],p [b6,c,bi,f,i,b5,o,V,l,bs,bZ,bM,ch,dG,D,gl,hY] [2,be,bg,180197155027,2677931931,20,bT,bj,10429512939,5073654389,57872856395,25252340740,10293876589,bh,cV,bQ,51718422483],p [b6,c,bi,b5,o,J,l,bs,bM,ch,dG,D,gm,gl,gd,jp,bU] [62,302666257894,69623981094,620,468220442409,49511650992,1139469763900,2674274789558,5816805569938,940589557839,28820451132,369197128025,1762984579066,86177855950,975868344884,124295876716,773967524352]]
@[reducible] def c15:List FQ.C:=[p [b6,c,bi,b,j,b5,o,V,l,bs,bM,ch,dG,D,gm,gd,jq] [2,be,bg,27437622344,gO,20,bT,bj,eB,15970082752,47045197466,2542290269,bh,cV,15970082752,42983553166,ci],p [b6,c,bi,j,b5,o,J,cA,bs,i2,bM,ch,dG,D,gf,i3,bU] [6,bt,br,100755017032,60,cl,bq,80611245702,223370428242,2395724406,179193867186,30881629767,bp,cE,59609154980,cZ,291290023376],p [b6,c,bi,b,f,b5,o,J,l,cA,bs,bM,ch,dG,D,i4,i5] [6,bt,br,268886380492,107557601160,60,cl,bq,292728951636,145019660668,418991397546,303219248306,54136388727,bp,cE,cM,cN],p [b6,c,bi,b,j,b5,cG,bn,V,l,cA,bs,bZ,bM,dF,cS,db] [6,bt,br,159071738116,140902580292,60,2255226444,22222019318,bq,130434666206,88828744872,258498068482,8128666238,206996253362,bp,36094577175,2395725348],p [b6,c,bi,b,j,f,b5,o,V,bs,bZ,bM,dF,cS,D,gm,gl] [2,be,bg,47586393192,21371503452,42563576524,20,bT,bj,22313128550,26071840004,59731289062,bh,10293876589,cV,14561542230,bQ],p [b6,c,bi,j,b5,o,J,l,cA,bZ,i2,bM,dF,cS,D,gf,i3] [6,bt,br,136349118169,60,cl,bq,106782303411,dq,37228404707,39624129113,179193867186,bp,30881629767,cE,24015053843,cZ],p [b6,c,bi,b,f,b5,o,J,l,cA,bs,bM,dF,cS,D,i4,i5] [6,bt,br,268886380492,107557601160,60,cl,bq,292728951636,145019660668,418991397546,303219248306,bp,54136388727,cE,cM,cN],p [b6,bi,b,j,bd,A,b5,h,e,bn,V,cA,ei,bs,bZ,jr,js,cz] [24,fq,854525632786,406321169982,85797883485,36232049427,240,fg,fw,f5,fi,83967490693,24782917029,106288473138,93948613542,-59193765040,-117161132088,f2],p [b6,bi,b,j,f,i,bd,A,b5,h,e,bn,V,bs,gn,go,cz,jt] [15,16844511555,466109515665,190977938601,157953858537,93951438924,136340702133,136340702133,150,11627379480,23957253480,fL,11978625240,-169470865119,-274471128893,24408569185,6972689790,49103174049],p [b6,b,j,f,bd,A,b5,h,e,bn,V,cA,bZ,gn,go,cz,ju,cU] [24,786052252368,455887004040,311708614392,75195626226,75195626226,240,fg,fw,f5,fi,40277027304,157695107370,-57955147064,39053710696,f2,7090329885,fq],p [b6,bi,b,b5,e,cG,o,bn,V,l,cA,bs,bZ,gn,go,cz,jv] [6,br,165015123804,60,2507029158,cN,7075872234,25490522322,bq,76650976098,50571341844,130874455002,20757463014,85251783166,be,bp,16928774391],p [b6,bi,b,j,bd,A,b5,h,e,bn,V,cT,cA,ei,bs,bZ,e6,cz] [24,fq,854525632786,406321169982,85797883485,36232049427,240,fg,fw,f5,fi,57967367048,83967490693,24782917029,106288473138,93948613542,59193765040,f2]]
@[reducible] def c16:List FQ.C:=[p [x,i,b,f,bw,d,A,h,y,e,bl,bf,l,bO,r,hR,dh,gp,bi] [20,bD,h8,68288424582,cJ,h5,96891041490,bG,bH,bJ,cI,cY,67283945418,66775384626,bE,bF,cP,cP,bC],p [x,i,b,f,bw,d,A,h,y,e,bl,bf,l,bO,cf,hS,dh,gq,g9] [20,bD,h8,68288424582,cJ,h5,96891041490,bG,bH,bJ,cI,cY,67283945418,66775384626,bE,bF,cP,cP,bC],p [x,i,b,f,bw,d,A,h,y,e,bl,bf,l,bO,cf,cw,dh,eT,cx] [20,bD,h8,68288424582,cJ,h5,96891041490,bG,bH,bJ,cI,cY,67283945418,66775384626,bE,bF,cP,cP,bC],p [x,i,b,bw,d,h,y,bf,l,bY,cf,cw,ej,eT,cx,e8,bU,ef,W] [4,b3,93900908881,10975404505,bb,b1,es,346699871620,42809321972,-126559652636,b0,b4,106769031754,106769031754,b2,169636452708,117190666028,cs,dT],p [x,i,b,d,h,bk,bf,l,bY,cf,cw,cR,ga,cx,e8,bU,jw,jx,jy] [2,cj,61218477814,ey,cv,30731129386,261153156570,12624338910,-107181436698,ct,cu,75335321067,75335321067,cq,150670641924,67375655090,bo,10975403550,4390161038],p [x,i,b,j,q,d,h,y,e,b9,bl,cb,l,bO,eU,bz,cw,dh,hs] [1,dW,5448789623,26718937866,11674915696,et,dp,cH,cs,6111178968,b0,9689104149,25984916964,1972696507,cX,7845475833,dk,cX,dt],p [x,b,j,d,h,y,e,b9,cb,eO,l,bY,gr,dz,eV,ek,cR,ej,e5] [1,5854839832,24907504705,et,dp,cH,cs,1953222702,fO,14421130245,39999997000,eZ,cX,4441846105,dt,dk,3146290194,eC,-9476556034],p [x,b,bd,d,A,h,y,bk,o,l,bY,gr,eV,ek,cR,ej,dA,dB,jA] [6,24465454818,73581830934,196568762178,er,29073900504,fJ,105363872418,13170485406,164136784704,gy,9186441012,fD,f7,71624031561,3711289716,-7697964562,cj,52746290397],p [x,b,j,d,h,y,e,b9,cb,eO,l,bY,eV,ek,ej,dA,dB,jB,jC] [3,36442260660,74722514115,70976365284,14536950252,3292621065,dr,24737409270,28448698986,62141131899,119999991000,gC,2422825038,eC,1855644858,-3848982281,dW,4593220506,fD],p [x,b,jD,bd,d,h,y,e,cb,eO,bN,l,bY,gr,eV,ek,cR,ej,e7] [1,5854839832,1953222702,24907504705,48566293133,dp,cH,cs,7529676960,14421130245,5034709929,39999997000,eZ,cX,dt,dk,3146290194,eC,4441846105],p [b6,c,b,j,f,i,bd,A,b5,h,e,bn,V,bL,bO,cU,gp,i7,eW] [20,dv,ha,fp,gU,gI,dR,dR,200,15503172640,ev,gE,dj,h0,gJ,dl,cm,du,cm],p [b6,c,b,j,bd,A,b5,h,bk,o,bn,J,bL,l,bO,cU,gp,i7,eX] [6,bt,f8,83818183106,cW,cW,60,cN,fG,cn,bq,bq,gR,fF,ep,br,cm,bp,cm],p [b6,c,b,j,f,i,bd,A,b5,h,e,bn,V,bL,bO,gq,bX,i8,eW] [20,dv,ha,fp,gU,gI,dR,dR,200,15503172640,ev,gE,dj,h0,gJ,cm,dl,du,cm],p [b6,c,b,j,bd,A,b5,h,bk,o,bn,J,bL,l,bO,gq,bX,i8,eX] [6,bt,f8,83818183106,cW,cW,60,cN,fG,cn,bq,bq,gR,fF,ep,cm,br,bp,cm],p [b6,c,b,j,f,i,bd,A,b5,h,e,bn,V,bL,bO,eT,i9,gj,eW] [20,dv,ha,fp,gU,gI,dR,dR,200,15503172640,ev,gE,dj,h0,gJ,cm,dl,du,cm],p [b6,c,b,j,bd,A,b5,h,bk,o,bn,J,bL,l,bO,eT,i9,gj,eX] [6,bt,f8,83818183106,cW,cW,60,cN,fG,cn,bq,bq,gR,fF,ep,cm,br,bp,cm],p [b6,b,j,f,i,bd,A,b5,h,e,bn,ea,V,cT,bO,ia,cf,ib,eW] [9,279665709399,107218546593,67755521041,57598899449,22880612421,22880612421,90,6976427688,14374352088,33031294771,18420541419,7187175144,43935424533,55239700575,10106706933,157223169144,4183613874,22657548555],p [b6,b,j,q,bd,A,b5,h,e,ea,V,cT,bO,gs,ia,cf,ib,eX] [6,186443806266,68657801031,8753512059,cW,cW,60,cN,cn,cl,bq,bt,ep,28705344230,br,44395316616,bp,15105032370]]
@[reducible] def c17:List FQ.C:=[p [x,b,f,q,bw,d,A,h,y,e,bl,bN,l,bO,eU,dz,ic,ie,dh,jF] [2,56154439303,6792860893,25701118,15484836370,37628472707,9689104149,cv,bo,cL,14633871470,cj,6712973871,6672398239,ct,39002400050,cq,cu,6292580388,f7],p [x,b,q,bw,d,A,h,y,e,bl,bN,l,bO,gs,eU,dz,ic,ie,dh,ig] [4,117257264894,9318456273,21072900164,75256945414,fj,b1,bu,bB,29267742940,b3,8477561454,10045872286,2279180635,b0,68108027524,b2,b4,12585160776,dm],p [x,b,q,d,A,h,y,e,b9,bl,bN,l,bO,gs,eU,dz,jG,ek,ig,dh] [4,125230612142,15868232731,75256945414,fj,b1,bu,bB,15378617004,34393948608,b3,504214206,4730307454,14333881089,b0,52161333028,b2,b4,eD,8598487152]]
end _F115_0
private theorem _k0:FQ.allOk 1 _F115_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F115_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F115_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F115_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F115_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F115_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F115_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F115_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 15 _F115_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 16 _F115_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 16 _F115_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 16 _F115_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _F115_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 17 _F115_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 17 _F115_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 17 _F115_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 18 _F115_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 19 _F115_0.c17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payCase72x32x170r11:MixRules62 .aux 32 ⟨40000003000,16341214572,-39999997000,9689104149,21744602718,31433706467,206204487,0,9476556034,120,1097540355,2195080901,-20094063849,4845650084,1531073502,0,206182762⟩ 807608346:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q3:=h.q.hr;have Q7:=h.limit;have Q8:=h.cz;have Q9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y6,x5,u7⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩
  ·have mixZ:=pickZero73_0 (by decide) y4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩
   ·exact FQ.g15 _k8 0 Q0 n6 Q2 Q3 Q9 Q8 n5 n2 uk ezr kz y4 y6 u7 m8
   ·exact FQ.g15 _k8 1 Q0 n6 Q2 Q3 Q9 n5 n2 uk ezr kz y4 y6 u7 m8 x7
  ·have mixZ:=pickZero73_1 (by decide) y4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨y1,y9⟩|⟨y1,y9,m5⟩
   ·rcases h.noGPay with y0|⟨y0,m1⟩|y0
    ·rcases h.zeros60 with ⟨y3,m3⟩|⟨y3,m3⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩
     ·rcases h.cash67 with y5|⟨y5,m7⟩
      ·exact False.elim (FQ.f1 _k0 0 y3 y5)
      ·exact FQ.g16 _k9 0 Q0 Q1 n6 n8 Q3 Q9 Q8 n5 av ezr erz y4 y6 y9 y0 m7
     ·exact FQ.g16 _k9 1 Q0 Q1 n6 n8 n9 h.so Q8 Q7 n5 ut y4 y6 y9 y0 y3 m3
     ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,m7⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k0 1 y3 y5)
      ·exact False.elim (FQ.f3 _k2 0 m3 y5)
      ·exact FQ.g16 _k9 2 Q0 Q1 n6 Q3 Q9 Q8 n2 un ezr hz.hw y4 y6 y9 x3 m9 y5
      ·exact FQ.g16 _k9 3 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 y5
      ·exact FQ.g16 _k9 4 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 m7
      ·exact FQ.g16 _k9 5 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 ut erz y4 y6 y9 y3 x3 y5
      ·exact FQ.g16 _k9 6 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 y5
      ·exact FQ.g16 _k9 7 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 y5
     ·rcases h.alignedZero73 y3 m3 with ⟨y5,alignedPay⟩|⟨⟨y5,m7⟩,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k9 8 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 y5 y8
       ·exact FQ.g16 _k9 9 Q0 Q1 n6 n9 Q9 Q8 Q7 ut ezr erz hz.hw y4 y6 y9 y3 y8
      ·rcases alignedPay with y8|⟨y8,x2⟩
       ·exact FQ.g16 _k9 10 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 m7 y8
       ·exact FQ.g16 _k9 4 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 x2
      ·exact FQ.g16 _k9 11 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 ut erz y4 y6 y9 y3 m9 y5
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k9 12 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 y5 y8
       ·exact FQ.g16 _k9 6 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 y8
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k9 13 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 y5 y8
       ·exact FQ.g16 _k9 7 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 y8
     ·exact FQ.g16 _k9 14 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 ut erz y4 y6 y9 y3 x3 m9
     ·rcases h.alignedZero73 y3 m3 with ⟨y5,alignedPay⟩|⟨⟨y5,m7⟩,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k9 15 Q0 Q1 n6 Q3 Q9 Q8 n2 un ezr y4 y6 y9 y0 m9 y5 y8
       ·exact FQ.g16 _k9 3 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 y8
      ·rcases alignedPay with y8|⟨y8,x2⟩
       ·exact FQ.g16 _k9 16 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 m7 y8
       ·exact FQ.g16 _k9 17 Q0 Q1 n6 n8 n9 Q9 Q8 Q7 n2 un ezr y4 y6 y9 y8 x2
      ·exact FQ.g16 _k9 18 Q0 Q1 n6 n8 n9 Q9 Q8 n2 un ezr hz.hw y4 y6 y9 m9 y5
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k9 19 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 y5 y8
       ·exact FQ.g16 _k9 20 Q0 Q1 n6 n8 n9 Q9 Q8 Q7 n2 un ezr hz.hw y4 y6 y9 y8
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k9 21 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 y5 y8
       ·exact FQ.g16 _k9 22 Q0 Q1 n6 n8 n9 Q9 Q8 Q7 n2 un ezr erz y4 y6 y9 y8
     ·rcases h.alignedZero73 y3 m3 with ⟨y5,alignedPay⟩|⟨⟨y5,m7⟩,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k9 23 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 y5 y8
       ·exact FQ.g16 _k9 3 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 y8
      ·rcases alignedPay with y8|⟨y8,x2⟩
       ·exact FQ.g16 _k9 24 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 m7 y8
       ·exact FQ.g16 _k9 4 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 x2
      ·exact FQ.g16 _k9 25 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 ut erz y4 y6 y9 y3 m9 y5
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k9 26 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 y5 y8
       ·exact FQ.g16 _k9 6 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 y8
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k9 27 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 y5 y8
       ·exact FQ.g16 _k9 7 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 y8
    ·rcases h.cash67 with y3|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y3)
     ·exact FQ.g16 _k9 28 Q0 Q1 n6 n8 Q3 Q9 Q8 n5 n4 av ezr erz y4 y6 y9 m3
    ·rcases h.zeros60 with ⟨y3,m3⟩|⟨y3,m3⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩
     ·rcases h.cash67 with y5|⟨y5,m7⟩
      ·exact False.elim (FQ.f1 _k0 0 y3 y5)
      ·exact FQ.g16 _k9 29 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 av erz az y4 y6 y9 y0 m7
     ·exact FQ.g16 _k9 30 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut y4 y6 y9 y0 y3 m3
     ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,m7⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k0 1 y3 y5)
      ·exact False.elim (FQ.f3 _k2 0 m3 y5)
      ·exact FQ.g16 _k9 2 Q0 Q1 n6 Q3 Q9 Q8 n2 un ezr hz.hw y4 y6 y9 x3 m9 y5
      ·exact FQ.g16 _k9 3 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 y5
      ·exact FQ.g16 _k9 31 Q0 Q1 n6 n9 Q3 Q9 Q8 Q7 n2 ut ezr y4 y6 y9 y5 m7
      ·exact FQ.g16 _k9 5 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 ut erz y4 y6 y9 y3 x3 y5
      ·exact FQ.g16 _k9 6 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 y5
      ·exact FQ.g16 _k9 7 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 y5
     ·rcases h.neg hz with y5|⟨y5,m7⟩
      ·rcases h.alignedZero73 y3 m3 with ⟨y8,alignedPay⟩|⟨⟨y8,x2⟩,alignedPay⟩|⟨y8,alignedPay⟩|⟨y8,alignedPay⟩|⟨y8,alignedPay⟩
       ·rcases alignedPay with m2|m2
        ·exact FQ.g16 _k9 8 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 y8 m2
        ·exact FQ.g16 _k9 9 Q0 Q1 n6 n9 Q9 Q8 Q7 ut ezr erz hz.hw y4 y6 y9 y3 m2
       ·rcases alignedPay with m2|⟨m2,u1⟩
        ·exact FQ.g16 _k9 10 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 x2 m2
        ·exact FQ.g16 _k9 4 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 u1
       ·exact FQ.g16 _k9 11 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 ut erz y4 y6 y9 y3 m9 y8
       ·rcases alignedPay with m2|m2
        ·exact FQ.g16 _k9 12 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 y8 m2
        ·exact FQ.g16 _k9 6 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 m2
       ·rcases alignedPay with m2|m2
        ·exact FQ.g16 _k9 13 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 y8 m2
        ·exact FQ.g16 _k9 7 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 m2
      ·rcases h.zero67 with y8|y8|y8|⟨y8,x2⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 1 y3 y8)
       ·exact False.elim (FQ.f3 _k2 0 m3 y8)
       ·exact FQ.g16 _k10 0 Q0 Q1 n6 Q2 Q3 Q9 Q8 Q7 n2 un ezr y4 y6 y9 y5 y8
       ·exact FQ.g16 _k10 1 Q0 Q1 n6 n9 Q3 Q9 Q8 Q7 n2 un ezr y4 y6 y9 y5 x2
       ·exact FQ.g16 _k10 2 Q0 Q1 n6 n9 Q3 h.q.ha Q9 Q8 n2 un ezr y4 y6 y9 y5 y8
       ·exact FQ.g16 _k10 3 Q0 Q1 n6 n9 Q3 Q9 Q8 Q7 n2 un ezr y4 y6 y9 y5 y8
       ·exact FQ.g16 _k10 4 Q0 Q1 n6 n9 Q3 Q9 Q8 Q7 n2 un ezr y4 y6 y9 y5 y8
     ·exact FQ.g16 _k9 14 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 ut erz y4 y6 y9 y3 x3 m9
     ·rcases h.alignedZero73 y3 m3 with ⟨y5,alignedPay⟩|⟨⟨y5,m7⟩,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k10 5 Q0 Q1 n6 Q3 Q9 Q8 n2 un ezr hz.hw y4 y6 y9 m9 y5 y8
       ·exact FQ.g16 _k9 3 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 y8
      ·rcases alignedPay with y8|⟨y8,x2⟩
       ·exact FQ.g16 _k9 16 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 m7 y8
       ·exact FQ.g16 _k9 17 Q0 Q1 n6 n8 n9 Q9 Q8 Q7 n2 un ezr y4 y6 y9 y8 x2
      ·exact FQ.g16 _k9 18 Q0 Q1 n6 n8 n9 Q9 Q8 n2 un ezr hz.hw y4 y6 y9 m9 y5
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k9 19 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 y5 y8
       ·exact FQ.g16 _k9 20 Q0 Q1 n6 n8 n9 Q9 Q8 Q7 n2 un ezr hz.hw y4 y6 y9 y8
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k9 21 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 y5 y8
       ·exact FQ.g16 _k9 22 Q0 Q1 n6 n8 n9 Q9 Q8 Q7 n2 un ezr erz y4 y6 y9 y8
     ·rcases h.alignedZero73 y3 m3 with ⟨y5,alignedPay⟩|⟨⟨y5,m7⟩,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k9 23 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 y5 y8
       ·exact FQ.g16 _k9 3 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 y8
      ·rcases alignedPay with y8|⟨y8,x2⟩
       ·exact FQ.g16 _k9 24 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 m7 y8
       ·exact FQ.g16 _k9 4 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 x2
      ·exact FQ.g16 _k9 25 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 ut erz y4 y6 y9 y3 m9 y5
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k9 26 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 y5 y8
       ·exact FQ.g16 _k9 6 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 y8
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k9 27 Q0 Q1 n6 n9 Q3 Q9 Q8 n2 un ezr y4 y6 y9 m9 y5 y8
       ·exact FQ.g16 _k9 7 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y9 y3 y8
   ·exact FQ.g15 _k8 2 Q0 Q1 n6 Q3 Q9 n5 n2 un rb ezr hz.hw y4 y6 y9 m5
  ·have mixZ:=pickZero73_2 (by decide) y4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨y1,y9⟩
   ·rcases h.fix with y0|⟨y0,m1,m6⟩
    ·rcases h.noGPay with y3|⟨y3,m3⟩|y3
     ·exact FQ.g16 _k10 6 Q0 Q1 n6 n8 n9 Q9 Q8 n5 ut erz az y4 y6 y9 y0 y3
     ·exact False.elim (FQ.f1 _k0 1 y0 y3)
     ·exact FQ.g16 _k10 7 Q0 Q1 n6 n8 n9 Q3 h.q.ha Q9 Q8 ut erz y4 y6 y9 y0 y3
    ·exact FQ.g16 _k10 8 Q0 Q1 n6 n8 n9 Q3 h.q.ha Q9 Q8 n4 ezr erz y4 y6 y9 m6
  ·rcases h.fix with y1|⟨y1,y9,m5⟩
   ·have mixZ:=pickZero73_3 (by decide) y4 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨y0,m1⟩
    ·exact FQ.g15 _k8 3 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 ut rb erz y4 y6 y1 m1
   ·rcases h.cash67 with y0|⟨y0,m1⟩
    ·exact False.elim (FQ.f1 _k0 0 y1 y0)
    ·have mixZ:=pickZero73_3 (by decide) y4 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨y3,m3⟩
     ·exact FQ.g16 _k10 9 Q0 Q1 n6 n8 n9 Q3 h.q.ha Q9 Q8 n4 ezr erz y4 y6 m1 m3
  ·have mixZ:=pickZero73_4 (by decide) y4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨y1,y9,m5⟩|⟨y1,y9,m5⟩|⟨y1,y9⟩
   ·rcases h.vCases with y0|⟨y0,m1,m6,m4,x8,u8⟩
    ·rcases h.cash67 with y3|⟨y3,m3⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with y5|y5
      ·exact False.elim (FQ.f6 _k4 0 n8 ez kwz y4 y5)
      ·exact FQ.g15 _k8 4 Q0 Q1 n6 Q2 Q9 h.so Q8 n5 ut kwz y6 m5 y0 y3 y5
     ·rcases h.uCases with y5|⟨y5,m7,x4,u2,u6⟩
      ·rcases splitGap53 h.q.hp (by decide) (3) with y8|y8
       ·exact False.elim (FQ.f6 _k4 0 n8 ez kwz y4 y8)
       ·exact FQ.g15 _k8 5 Q0 Q1 n6 Q2 Q9 h.so Q8 n5 kwz y6 m5 y0 y3 y5 y8
      ·exact FQ.g16 _k10 10 Q0 Q1 n6 n9 Q9 Q8 n5 uk kwz y4 y6 m5 y0 m3 y5 x4
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y0
     rcases h.neg hz with y3|⟨y3,m3⟩
     ·exact FQ.g15 _k8 6 Q0 Q1 n6 Q2 Q9 Q8 n5 n2 y4 y6 m5 y0 m4 u8 y3
     ·exact FQ.g15 _k8 7 Q0 Q1 n6 Q2 Q9 Q8 n5 n2 kz y4 y6 m5 y0 u8 m3
   ·exact FQ.g15 _k8 8 Q0 Q1 n6 n9 Q9 n5 ut uv uk kz kwz y4 y6 y9 m5
   ·exact FQ.g15 _k8 9 Q0 Q1 n6 n9 Q9 Q8 n5 ut uv uk kz kwz y6 y1 y9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have n8:=h.q.hv.1;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q4:=h.q.ha;have Q8:=h.cz;have Q9:=h.bi;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6,x5⟩|⟨y4,y6,x5⟩|⟨y4,y6⟩
  ·rcases hf with y1|y1
   ·rcases costs53 mix hp with ⟨y0,m1⟩|⟨y0,m1,m6⟩|⟨y0,m1,m6⟩|⟨y0,m1⟩
    ·exact FQ.g17 _k13 0 Q1 n8 h.q.hv.2 Q9 Q8 n5 n2 n4 ut av uk cm hg ie y6 y1 m1
    ·exact FQ.g16 _k10 11 Q1 n6 Q2 Q9 J1 Q8 n5 um ut cm hg ie y6 y1 y0 m6
    ·exact False.elim (FQ.f3 _k2 1 y4 y0)
    ·exact False.elim (FQ.f3 _k2 2 y4 y0)
   ·rcases costs53 mix hp with ⟨y0,m1⟩|⟨y0,m1,m6⟩|⟨y0,m1,m6⟩|⟨y0,m1⟩
    ·exact FQ.g17 _k13 1 Q1 n6 n8 Q4 Q9 J1 Q8 n5 n2 av cm hg ie y4 y6 y1 m1
    ·exact FQ.g17 _k13 2 Q1 n6 n8 Q4 Q9 J1 Q8 n5 n2 av cm hg ie y4 y6 y1 m6
    ·exact False.elim (FQ.f3 _k2 1 y4 y0)
    ·exact False.elim (FQ.f3 _k2 2 y4 y0)
  ·rcases h.far1 hg more y4 with y1|y1
   ·rcases costs53 mix hp with ⟨y0,m1⟩|⟨y0,m1,m6⟩|⟨y0,m1,m6⟩|⟨y0,m1⟩
    ·exact False.elim (FQ.f3 _k2 3 y4 y0)
    ·rcases hf with y3|y3
     ·exact FQ.g16 _k10 12 Q1 n6 Q2 Q9 J1 Q8 n5 um ut cm hg ie y4 y6 m6 y3
     ·rcases splitGap53 h.q.hp (by decide) (17) with y5|y5
      ·exact FQ.g17 _k13 3 Q1 n8 Q9 J1 Q8 n5 n2 un av cm hg ie y4 y6 m6 y3 y5
      ·rcases h.uCases with y8|⟨y8,x2,x9,u3,k0⟩
       ·rcases h.bucket hg with m2|⟨m2,u1⟩|⟨m2,u1⟩|⟨m2,u1⟩
        ·exact FQ.g16 _k10 13 h.q.hc Q1 n6 Q2 Q9 J1 Q8 n5 n2 ie y4 y6 m6 y5 y8 m2
        ·exact FQ.g17 _k13 4 Q1 n6 Q2 Q4 Q9 J1 Q8 n5 n2 ie y4 y6 m6 y3 y8 m2 u1
        ·exact FQ.g17 _k13 5 Q1 n6 Q2 Q4 Q9 J1 Q8 n5 n2 ie y4 y6 m6 y3 y8 m2 u1
        ·exact FQ.g17 _k13 6 Q1 n6 Q2 Q4 Q9 J1 Q8 n5 n2 ie y4 y6 m6 y3 y8 m2 u1
       ·exact FQ.g17 _k13 7 Q1 n6 Q9 J1 Q8 n5 um uv cm hg ie y4 y6 m6 y3 x2 x9
    ·exact False.elim (FQ.f3 _k2 4 y4 y0)
    ·exact False.elim (FQ.f3 _k2 5 y4 y0)
   ·rcases hf with y0|y0
    ·rcases h.bucket hg with y3|⟨y3,m3⟩|⟨y3,m3⟩|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k0 2 y1 y3)
     ·rcases costs53 mix hp with ⟨y5,m7⟩|⟨y5,m7,x4⟩|⟨y5,m7,x4⟩|⟨y5,m7⟩
      ·exact False.elim (FQ.f3 _k2 3 y4 y5)
      ·exact FQ.g16 _k10 14 Q1 n6 Q9 J1 Q8 n5 um ut uv ie y4 y6 y1 y0 m3 x4
      ·exact False.elim (FQ.f3 _k2 4 y4 y5)
      ·exact False.elim (FQ.f3 _k2 5 y4 y5)
     ·rcases costs53 mix hp with ⟨y5,m7⟩|⟨y5,m7,x4⟩|⟨y5,m7,x4⟩|⟨y5,m7⟩
      ·exact False.elim (FQ.f3 _k2 3 y4 y5)
      ·exact FQ.g16 _k10 15 Q1 n6 Q9 J1 Q8 n5 um ut uv ie y4 y6 y0 y3 m3 x4
      ·exact False.elim (FQ.f3 _k2 4 y4 y5)
      ·exact False.elim (FQ.f3 _k2 5 y4 y5)
     ·rcases costs53 mix hp with ⟨y5,m7⟩|⟨y5,m7,x4⟩|⟨y5,m7,x4⟩|⟨y5,m7⟩
      ·exact False.elim (FQ.f3 _k2 3 y4 y5)
      ·exact FQ.g16 _k10 16 Q1 n6 Q9 J1 Q8 n5 um ut uv ie y4 y6 y0 y3 m3 x4
      ·exact False.elim (FQ.f3 _k2 4 y4 y5)
      ·exact False.elim (FQ.f3 _k2 5 y4 y5)
    ·rcases h.bucket hg with y3|⟨y3,m3⟩|⟨y3,m3⟩|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k0 2 y1 y3)
     ·rcases costs53 mix hp with ⟨y5,m7⟩|⟨y5,m7,x4⟩|⟨y5,m7,x4⟩|⟨y5,m7⟩
      ·exact False.elim (FQ.f3 _k2 3 y4 y5)
      ·exact FQ.g17 _k13 8 Q1 n6 n8 Q4 Q9 J1 Q8 n5 n2 av ie y4 y6 y1 y0 m3 x4
      ·exact False.elim (FQ.f3 _k2 4 y4 y5)
      ·exact False.elim (FQ.f3 _k2 5 y4 y5)
     ·rcases costs53 mix hp with ⟨y5,m7⟩|⟨y5,m7,x4⟩|⟨y5,m7,x4⟩|⟨y5,m7⟩
      ·exact False.elim (FQ.f3 _k2 3 y4 y5)
      ·exact FQ.g17 _k13 9 Q1 n6 n8 Q4 Q9 J1 Q8 n5 n2 av ie y4 y6 y0 y3 m3 x4
      ·exact False.elim (FQ.f3 _k2 4 y4 y5)
      ·exact False.elim (FQ.f3 _k2 5 y4 y5)
     ·rcases costs53 mix hp with ⟨y5,m7⟩|⟨y5,m7,x4⟩|⟨y5,m7,x4⟩|⟨y5,m7⟩
      ·exact False.elim (FQ.f3 _k2 3 y4 y5)
      ·exact FQ.g17 _k13 10 Q1 n6 n8 Q4 Q9 J1 Q8 n5 n2 av ie y4 y6 y0 y3 m3 x4
      ·exact False.elim (FQ.f3 _k2 4 y4 y5)
      ·exact False.elim (FQ.f3 _k2 5 y4 y5)
  ·rcases costs53 mix hp with ⟨y1,y9⟩|⟨y1,y9,m5⟩|⟨y1,y9,m5⟩|⟨y1,y9⟩
   ·exact False.elim (FQ.f3 _k2 6 y4 y1)
   ·exact False.elim (FQ.f3 _k2 7 y4 y9)
   ·rcases hf with y0|y0
    ·exact FQ.g16 _k10 17 n6 Q9 J1 Q8 n5 um ut uv cm hg ie y4 x5 y9 m5 y0
    ·exact FQ.g17 _k13 11 n6 Q2 Q9 Q8 n5 n2 un av cm hg ie ef y4 x5 y9 m5 y0
   ·exact FQ.g17 _k13 12 Q1 n6 Q2 Q9 Q8 n4 ut uv av cm hg ie gr hw x5 y1 y9
  ·rcases costs53 mix hp with ⟨y1,y9⟩|⟨y1,y9,m5⟩|⟨y1,y9,m5⟩|⟨y1,y9⟩
   ·exact False.elim (FQ.f3 _k2 8 y4 y1)
   ·exact False.elim (FQ.f3 _k2 9 y4 y9)
   ·exact False.elim (FQ.f3 _k2 10 y4 y1)
   ·exact FQ.g17 _k13 13 Q1 n6 Q2 Q9 Q8 n4 ut uv av cm hg ie gr hw y4 x5 y9
  ·rcases costs53 mix hp with ⟨y1,y9⟩|⟨y1,y9,m5⟩|⟨y1,y9,m5⟩|⟨y1,y9⟩
   ·exact False.elim (FQ.f3 _k2 11 y4 y1)
   ·exact False.elim (FQ.f3 _k2 12 y4 y9)
   ·exact False.elim (FQ.f3 _k2 13 y4 y1)
   ·exact FQ.g17 _k13 14 Q1 n6 Q2 Q9 Q8 n4 ut uv av cm hg ie gr hw y4 y6 y9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n5:=h.pay.pos;have n6:=h.q.he.1;have n8:=h.q.hv.1;have Q0:=h.q.hc;have Q2:=h.q.hi;have Q3:=h.q.hr;have Q4:=h.q.ha;have Q8:=h.cz;have Q9:=h.bi;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=Q3;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with m0|m0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) m0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with y1|y1
    ·have y0:=y1
     obtain ⟨y3,m3⟩:=mixCell
     exact FQ.g18 _k16 0 Q0 n6 n8 Q4 Q9 J1 Q8 n5 n2 av hg ie hs hL wax1 y1 y3 m3
    ·have y0:=y1
     obtain ⟨y3,m3⟩:=mixCell
     exact FQ.g17 _k13 15 Q0 n6 Q2 Q9 J1 Q8 n5 um ut hg ie hk hL wax1 y1 y3 m3
   ·rcases nu with y1|y1
    ·have y0:=y1
     obtain ⟨y3,m3,x3,m9⟩:=mixCell
     exact FQ.g18 _k16 1 Q0 n6 n8 Q4 Q9 J1 Q8 n5 n2 av hg ie hs wax1 wax3 y1 y3 m9
    ·have y0:=y1
     obtain ⟨y3,m3,x3,m9⟩:=mixCell
     exact FQ.g17 _k13 16 Q0 n6 Q2 Q9 J1 Q8 n5 um ut hg ie hk wax1 wax3 y1 y3 m9
   ·rcases nu with y1|y1
    ·have y0:=y1
     obtain ⟨y3,m3,x3,m9⟩:=mixCell
     exact FQ.g18 _k16 2 Q0 n6 n8 Q4 Q9 J1 Q8 n5 n2 av hg ie hs wax1 wax3 y1 y3 m9
    ·have y0:=y1
     obtain ⟨y3,m3,x3,m9⟩:=mixCell
     rcases step53 w (10) with y5|y5
     ·rcases h.fix with y8|⟨y8,x2,x9⟩
      ·rcases h.vCases with m2|⟨m2,u1,k4,k7,k8,p1⟩
       ·exact FQ.g17 _k13 17 Q0 n6 Q9 Q8 n5 ut hg ie hk wax1 wax3 y1 y3 m9 y5 y8 m2
       ·have vr:=hv m2
        rcases splitGap53 h.q.hp (by decide) (7) with x0|x0
        ·exact False.elim (FQ.f6 _k4 1 h.q.he.2 h.q.hv.2 hg y1 y3 m2 x0)
        ·exact FQ.g16 _k10 18 Q0 Q2 Q9 Q8 n5 n2 ie hk m0 wax1 wax3 m9 y5 m2 p1 x0
      ·rcases h.cash67 with m2|⟨m2,u1⟩
       ·exact False.elim (FQ.f1 _k0 0 y8 m2)
       ·rcases step53 T (9) with x0|x0
        ·rcases h.uCases with x6|⟨x6,p2,k5,p7,p8⟩
         ·exact FQ.g18 _k16 3 Q0 n6 Q4 Q9 Q8 n5 hg ie hk wax1 wax3 y1 y3 m9 y5 x2 u1 x6
         ·rcases splitGap53 h.modT (by decide) (1) with u0|u0
          ·exact FQ.g18 _k16 4 Q0 n6 Q9 Q8 um hg ie hk wax1 wax3 y1 y3 m9 y5 x2 u1 k5 u0
          ·exact False.elim (FQ.f2 _k1 0 x0 x6 u0)
        ·exact FQ.g17 _k13 18 Q0 n6 Q9 Q8 n5 um hg ie hk wax1 wax3 y1 y3 m9 y5 x2 x0
     ·rcases step53 k (5) with y8|y8
      ·rcases step53 e (0) with m2|m2
       ·exact False.elim (FQ.f6 _k4 2 n8 h.b0 J1 ie y5 y8 m2)
       ·exact FQ.g16 _k10 19 Q0 n8 h.q.hv.2 Q9 J1 Q8 n5 um ut hk m0 wax1 wax3 m9 y5 m2
      ·exact FQ.g16 _k10 20 Q0 Q2 Q9 Q8 n5 um ut uv ie hk m0 wax1 wax3 m9 y5 y8
   ·rcases nu with y1|y1
    ·have y0:=y1
     obtain ⟨y3,m3,x3⟩:=mixCell
     exact FQ.g18 _k16 5 Q0 n6 Q2 Q3 Q9 Q8 n5 n2 un av uk ie hs lmu m0 wax2 y1 x3
    ·have y0:=y1
     obtain ⟨y3,m3,x3⟩:=mixCell
     exact FQ.g16 _k10 21 Q0 n6 Q2 Q9 Q8 n5 n2 un uk ue ie hk m0 wax0 wax2 x3
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y1|y1
   ·rcases nu with y0|y0
    ·exact FQ.g19 _k17 0 n6 n8 Q3 Q4 Q9 J1 Q8 n5 n2 av cm ie hs lmu2 m0 y2 y y1 y0
    ·exact FQ.g19 _k17 1 n6 Q3 Q4 Q9 J1 Q8 n5 n2 av cm ie hs rv lmu2 m0 y2 y y1 y0
   ·rcases nu with y0|y0
    ·exact FQ.g19 _k17 2 n6 Q3 Q9 J1 Q8 n5 n2 un av cm ie hs rv lmu m0 y2 y y1 y0
    ·rcases h.bucket hg with y3|⟨y3,m3⟩|⟨y3,m3⟩|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k0 2 m0 y3)
     ·exact FQ.g18 _k16 6 n6 Q2 Q9 Q8 n5 n2 un uk ue ie hk lmu2 m0 y2 y y1 y0 m3
     ·rcases nearDiv53 nuq2 with y5|⟨y5,m7⟩
      ·exact FQ.g18 _k16 7 n6 h.b0 Q9 J1 Q8 n5 um ut ie hk lmu2 y2 y y1 y0 y3 m3 y5
      ·exact FQ.g18 _k16 8 n6 Q2 Q9 Q8 n5 n2 un uk ue ie hk y2 y y0 y3 m3 y5 m7
     ·exact FQ.g18 _k16 9 n6 h.q.hK h.b0 Q9 Q8 n5 n2 uk ue cm ie hk lmu2 y2 y y1 y0 m3
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have n7:=h.q.he.2;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q4:=h.q.ha;have Q8:=h.cz;have Q9:=h.bi;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m0|⟨m0,x1⟩|⟨m0,x1⟩|⟨m0,x1⟩
  ·have oneAll:=mainBands73 (by decide) (one m0) (mainY m0) (mainY m0)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (FQ.f8 _k6 0 n8 n9 Q4 h.b0 J1 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k6 1 n8 n9 Q4 h.b0 J1 hg hw high.eq wax0)
   ·obtain ⟨y1,y9,m5⟩:=mixCell
    exact FQ.g17 _k13 19 Q0 n8 Q4 h.b0 J1 Q8 n5 n2 av hg ie hw high.eq wax0 wax1 wax2 m5
   ·obtain ⟨y1,y9⟩:=mixCell
    exact FQ.g17 _k13 20 Q0 Q1 n6 n8 Q4 Q9 J1 Q8 n5 n2 av hg ie high.eq wax0 wax1 y9
   ·obtain ⟨y1,y9,m5,m8⟩:=mixCell
    exact FQ.g17 _k13 21 Q0 n6 n8 Q4 Q9 J1 Q8 n5 n2 av hg ie high.eq wax0 wax1 wax3 m8
   ·obtain ⟨y1,y9,m5⟩:=mixCell
    rcases step53 r (22) with y0|y0
    ·rcases splitGap53 h.q.hp (by decide) (10) with y3|y3
     ·exact False.elim (FQ.f9 _k7 0 n7 n8 n9 Q4 h.b0 J1 hg high.eq wax0 y3)
     ·exact False.elim (FQ.f9 _k7 1 n8 Q4 h.b0 J1 hg ie high.eq wax0 y0 y3)
    ·rcases h.uCases with y3|⟨y3,m3,x3,m9,u5⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with y5|y5
      ·rcases h.vCases with y8|⟨y8,x2,x9,u3,k0,k2⟩
       ·exact FQ.g17 _k13 22 Q0 Q1 Q2 Q9 Q8 n5 n2 la high.eq m0 wax0 wax2 m5 y0 y3 y5 y8
       ·exact False.elim (FQ.f6 _k4 3 n7 hg high.eq wax0 y5 x2 u3)
      ·rcases step53 w (42) with y8|y8
       ·exact FQ.g16 _k10 22 Q0 Q1 n6 Q2 Q9 Q8 n5 n2 ie m0 wax0 wax2 m5 y3 y5 y8
       ·exact FQ.g16 _k10 23 Q0 Q1 n6 n8 Q9 J1 Q8 n5 n2 ie m0 wax0 wax2 m5 y3 y8
     ·rcases step53 k (21) with y5|y5
      ·rcases step53 e (0) with y8|y8
       ·exact False.elim (FQ.f9 _k7 2 n8 h.b0 J1 hg ie high.eq wax0 x3 y5 y8)
       ·exact FQ.g17 _k13 23 Q0 Q1 Q9 J1 Q8 n5 um uv hg ie high.eq wax0 wax2 m5 m3 x3 y8
      ·rcases h.fix with y8|⟨y8,x2,x9⟩
       ·exact False.elim (FQ.f1 _k0 0 m3 y8)
       ·rcases h.cash67 with m2|⟨m2,u1⟩
        ·exact False.elim (FQ.f1 _k0 0 m3 m2)
        ·exact FQ.g17 _k13 24 Q0 Q1 n6 Q2 Q9 Q8 n5 um high.eq m0 wax0 wax2 m5 x3 y5 x2 u1
   ·obtain ⟨y1,y9,m5,_⟩:=mixCell
    rcases h.mains60 high with ⟨y0,m1⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4,x8⟩|⟨y0,m1,m6,m4,x8⟩
    ·rcases h.cash67 with y3|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y3)
     ·exact FQ.g17 _k13 25 Q0 n6 Q2 Q4 Q9 Q8 n4 av ie lm high.eq m0 wax0 wax1 wax2 m5 m3
    ·rcases splitGap53 h.q.hp (by decide) (10) with y3|y3
     ·rcases step53 p (53) with y5|y5
      ·exact False.elim (FQ.f9 _k7 3 n7 n8 n9 high.eq m0 wax0 m1 m4 y3 y5)
      ·exact FQ.g17 _k13 26 Q0 Q4 Q9 Q8 ut hg ie lm high.eq high.w2 wax0 wax1 wax2 m5 y0 y3 y5
     ·exact FQ.g17 _k13 27 Q0 n6 Q2 Q9 Q8 ut ie high.eq m0 wax0 wax1 wax2 m5 y0 m1 m4 y3
    ·rcases h.vCases with y3|⟨y3,m3,x3,m9,u5,u4⟩
     ·exact FQ.g17 _k13 28 Q0 n7 Q4 Q9 Q8 ut lm high.eq m0 wax0 wax1 wax2 m5 y0 m1 m4 y3
     ·exact False.elim (FQ.f6 _k4 4 n7 Q2 high.w2 m6 y3 m3)
    ·exact FQ.g17 _k13 29 Q0 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax0 wax1 wax2 m5 y0 m1 m4
    ·exact FQ.g17 _k13 29 Q0 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax0 wax1 wax2 m5 y0 m1 m4
   ·rcases se m0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
     ·rcases h.cash67 with y0|⟨y0,m1⟩
      ·exact False.elim (FQ.f1 _k0 0 y1 y0)
      ·obtain ⟨y3,m3⟩:=mixCell
       exact FQ.g17 _k13 30 Q0 Q1 n6 Q2 Q4 Q9 Q8 n4 av ie lm high.eq m0 wax0 y7 m1 m3
     ·obtain ⟨y0,m1⟩:=mixCell
      exact FQ.g17 _k13 31 Q0 Q1 n6 Q2 Q4 Q9 Q8 ut ie lm high.eq m0 wax0 y7 y1 m8 m1
     ·obtain ⟨y0,m1⟩:=mixCell
      exact FQ.g17 _k14 0 Q0 Q1 n9 Q9 Q8 ut ie lm high.eq high.w2 high.w5 m0 wax0 y7 y1 m8 m1
     ·obtain ⟨y0,m1⟩:=mixCell
      exact FQ.g17 _k14 1 Q0 Q1 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax0 y7 y1 y9 m8 m1
     ·obtain ⟨y0,m1⟩:=mixCell
      exact FQ.g17 _k14 1 Q0 Q1 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax0 y7 y1 y9 m8 m1
    ·rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
     ·rcases h.cash67 with y0|⟨y0,m1⟩
      ·exact False.elim (FQ.f1 _k0 0 y1 y0)
      ·obtain ⟨y3,m3⟩:=mixCell
       exact FQ.g17 _k14 2 Q0 Q1 n6 n8 Q9 Q8 n4 av ie lm high.eq high.w2 m0 wax1 ge8 m1 m3
     ·obtain ⟨y0,m1⟩:=mixCell
      exact FQ.g17 _k14 3 Q0 Q1 n6 Q2 Q4 Q9 Q8 ut ie lm high.eq m0 wax1 ge8 y1 m8 m1
     ·obtain ⟨y0,m1⟩:=mixCell
      exact FQ.g17 _k14 4 Q0 Q1 n7 Q9 Q8 ut ie lm high.eq high.w2 high.w5 m0 wax1 ge8 y1 m8 m1
     ·obtain ⟨y0,m1⟩:=mixCell
      exact FQ.g17 _k14 5 Q0 Q1 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax1 ge8 y1 y9 m8 m1
     ·obtain ⟨y0,m1⟩:=mixCell
      exact FQ.g17 _k14 5 Q0 Q1 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax1 ge8 y1 y9 m8 m1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k14 6 Q1 n6 Q2 Q9 J1 Q8 n5 n2 un av ie lm high.eq m0 x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k14 7 Q1 n6 Q9 J1 Q8 n5 n2 un av ie lm high.eq high.w2 m0 x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k14 8 Q1 n6 h.b0 Q9 J1 Q8 n5 n2 un av ie lm high.eq m0 x1 y y2
theorem payCase72x32x214r1:MixRules62 .skip 32 ⟨40000003000,40000003000,-30861891746,5084580538,24392237421,31073967591,-10885502214,798575016,4881713837,120,775158632,200,-7552515981,10,0,1122967437,464845986⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q2:=h.q.hi;have Q3:=h.q.hr;have Q5:=h.q.hX;have Q7:=h.limit;have Q8:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y6,x5,u7⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩
  ·exact FQ.g16 _k10 24 Q0 n6 Q2 Q3 h.q.hs Q8 n5 n2 ur yn erz kwz x5 u7
  ·rcases h.noGPay with y1|⟨y1,y9⟩|y1
   ·rcases h.zeros60 with ⟨y0,m1⟩|⟨y0,m1⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩
    ·rcases h.cash67 with y3|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y3)
     ·exact FQ.g16 _k10 25 Q0 Q5 n6 n8 Q3 Q8 n5 yn ezr erz az y4 y6 y1 m3
    ·exact FQ.g16 _k10 26 Q0 Q5 n6 n8 n9 Q8 Q7 n5 ut ay y4 y6 y1 y0 m1
    ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,m3⟩|y3|y3|y3
     ·exact False.elim (FQ.f1 _k0 1 y0 y3)
     ·exact False.elim (FQ.f3 _k2 0 m1 y3)
     ·exact FQ.g16 _k10 27 Q0 Q5 n6 n8 Q3 Q8 ut yn erz y4 y6 y1 y0 m4 y3
     ·rcases step53 a (10) with y5|y5
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with y8|y8
       ·rcases step53 r (3) with m2|m2
        ·rcases splitGap53 h.q.hp (by decide) (1) with x0|x0
         ·exact FQ.g16 _k10 28 Q0 Q5 n6 n8 Q8 Q7 ut ay ez erz y4 y6 y0 y3 x0
         ·exact False.elim (FQ.f2 _k1 1 n6 m2 x0)
        ·exact FQ.g16 _k10 29 Q0 Q5 n6 n8 Q8 ut ay erz y4 y6 y1 y0 y3 y8 m2
       ·exact FQ.g16 _k10 30 Q0 Q5 n6 n8 n9 Q8 Q7 ut erz y4 y6 y0 y3 y5 y8
      ·rcases step53 r (4) with y8|y8
       ·exact False.elim (FQ.f4 _k3 0 n8 n9 Q7 y5 y8)
       ·rcases splitGap53 h.q.hp (by decide) (2) with m2|m2
        ·exact False.elim (FQ.f7 _k5 0 n8 ez erz y4 y1 y5 y8 m2)
        ·exact FQ.g16 _k10 31 Q0 Q5 n6 n8 Q8 n5 ut ay erz az y4 y6 y1 y0 m2
     ·exact FQ.g16 _k11 0 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 ut ay erz y4 y6 y0 m3
     ·exact FQ.g16 _k11 1 Q0 Q5 n6 n8 n9 Q8 ut yn ay erz y4 y6 y0 m6 y3
     ·exact FQ.g16 _k11 2 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 ut ay erz y4 y6 y0 y3
     ·exact FQ.g16 _k11 3 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 ut ay erz y4 y6 y0 y3
    ·rcases h.alignedZero73 y0 m1 with ⟨y3,alignedPay⟩|⟨⟨y3,m3⟩,alignedPay⟩|⟨y3,alignedPay⟩|⟨y3,alignedPay⟩|⟨y3,alignedPay⟩
     ·rcases alignedPay with y5|y5
      ·exact FQ.g16 _k11 4 Q0 Q5 n6 Q3 Q8 ut yn ezr erz y4 y6 y1 y0 m4 y5
      ·exact FQ.g16 _k11 5 Q0 Q5 n6 n9 Q8 Q7 ut ay erz hz.hw y4 y6 y0 m4 y5
     ·rcases alignedPay with y5|⟨y5,m7⟩
      ·exact FQ.g16 _k11 4 Q0 Q5 n6 Q3 Q8 ut yn ezr erz y4 y6 y1 y0 m4 y5
      ·exact FQ.g16 _k11 6 Q0 Q5 n6 Q3 Q8 Q7 ut ay erz hz.hw y4 y6 y0 y5 m7
     ·exact FQ.g16 _k11 7 Q0 Q5 n6 Q3 Q8 ut yn erz hz.hw y4 y6 y1 y0 m4 y3
     ·rcases alignedPay with y5|y5
      ·exact FQ.g16 _k11 4 Q0 Q5 n6 Q3 Q8 ut yn ezr erz y4 y6 y1 y0 m4 y5
      ·exact FQ.g16 _k11 2 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 ut ay erz y4 y6 y0 y5
     ·exact FQ.g16 _k11 8 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 ut ay erz y4 y6 y0 y3
    ·exact FQ.g16 _k11 9 Q0 Q5 n6 n9 Q8 ut yn ay erz hz.hw y4 y6 y0 m6 m4
    ·rcases h.alignedZero73 y0 m1 with ⟨y3,alignedPay⟩|⟨⟨y3,m3⟩,alignedPay⟩|⟨y3,alignedPay⟩|⟨y3,alignedPay⟩|⟨y3,alignedPay⟩
     ·rcases alignedPay with y5|y5
      ·exact FQ.g16 _k11 10 Q0 Q5 n6 Q3 Q8 n2 un yn ezr erz y4 y6 y1 m4 y5
      ·exact FQ.g16 _k11 11 Q0 Q5 n6 n8 n9 Q8 Q7 ut ay erz y4 y6 y0 m4 y5
     ·rcases alignedPay with y5|⟨y5,m7⟩
      ·exact FQ.g16 _k11 10 Q0 Q5 n6 Q3 Q8 n2 un yn ezr erz y4 y6 y1 m4 y5
      ·exact FQ.g16 _k11 6 Q0 Q5 n6 Q3 Q8 Q7 ut ay erz hz.hw y4 y6 y0 y5 m7
     ·exact FQ.g16 _k11 12 Q0 Q5 n6 n8 n9 Q3 Q8 ut ay erz y4 y6 y0 m4 y3
     ·rcases alignedPay with y5|y5
      ·exact FQ.g16 _k11 10 Q0 Q5 n6 Q3 Q8 n2 un yn ezr erz y4 y6 y1 m4 y5
      ·exact FQ.g16 _k11 2 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 ut ay erz y4 y6 y0 y5
     ·exact FQ.g16 _k11 8 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 ut ay erz y4 y6 y0 y3
    ·rcases h.vCases with y3|⟨y3,m3,x3,m9,u5,u4⟩
     ·rcases h.alignedZero73 y0 m1 with ⟨y5,alignedPay⟩|⟨⟨y5,m7⟩,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k11 13 Q0 Q5 n6 Q3 Q8 ut yn erz y4 y6 y1 y0 m4 y3 y8
       ·exact FQ.g16 _k11 14 Q0 Q5 n6 n8 n9 Q8 Q7 ut ay erz y4 y6 y0 m4 y8
      ·rcases alignedPay with y8|⟨y8,x2⟩
       ·exact FQ.g16 _k11 13 Q0 Q5 n6 Q3 Q8 ut yn erz y4 y6 y1 y0 m4 y3 y8
       ·exact FQ.g16 _k11 15 Q0 Q5 n6 n8 Q3 Q8 Q7 ut ay erz y4 y6 y0 y8 x2
      ·exact FQ.g16 _k11 16 Q0 Q5 n6 n8 n9 Q3 Q8 ut ay erz y4 y6 y0 m4 y5
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k11 13 Q0 Q5 n6 Q3 Q8 ut yn erz y4 y6 y1 y0 m4 y3 y8
       ·exact FQ.g16 _k11 2 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 ut ay erz y4 y6 y0 y8
      ·exact FQ.g16 _k11 8 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 ut ay erz y4 y6 y0 y5
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y3
      exact False.elim (FQ.f7 _k5 1 n6 n9 y4 y1 m6 y3 vr vw)
   ·rcases h.cash67 with y0|⟨y0,m1⟩
    ·exact False.elim (FQ.f1 _k0 0 y1 y0)
    ·exact FQ.g16 _k11 17 Q0 Q5 n6 Q2 n8 Q3 Q8 n4 av ur yn erz y4 y6 m1
   ·rcases h.uCases with y0|⟨y0,m1,m6,m4,x8⟩
    ·rcases h.zeros60 with ⟨y3,m3⟩|⟨y3,m3⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩
     ·rcases h.cash67 with y5|⟨y5,m7⟩
      ·exact False.elim (FQ.f1 _k0 0 y3 y5)
      ·exact FQ.g16 _k11 18 Q0 Q5 n6 Q2 n8 h.q.ha Q8 yn erz az y4 y6 y1 y0 m7
     ·exact FQ.g16 _k11 19 Q0 Q5 n6 n9 Q8 Q7 n2 un uv ay ezr y4 y6 y1 m3
     ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,m7⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k0 1 y3 y5)
      ·exact False.elim (FQ.f3 _k2 0 m3 y5)
      ·exact FQ.g16 _k11 20 Q0 Q5 n6 Q2 n8 Q3 Q8 n2 yn erz y4 y6 y0 m9 y5
      ·rcases step53 a (10) with y8|y8
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with m2|m2
        ·rcases step53 r (3) with x0|x0
         ·rcases splitGap53 h.q.hp (by decide) (1) with x6|x6
          ·exact FQ.g16 _k11 21 Q0 Q5 n6 n8 Q8 Q7 n2 ay ez erz y4 y6 y0 y5 x6
          ·exact False.elim (FQ.f2 _k1 1 n6 x0 x6)
         ·exact FQ.g16 _k11 22 Q0 Q5 n6 Q2 n8 Q8 n2 ay erz y4 y6 y0 y5 m2 x0
        ·exact FQ.g16 _k11 23 Q0 Q5 n6 n8 n9 Q8 Q7 n2 erz y4 y6 y0 y5 y8 m2
       ·rcases step53 r (4) with m2|m2
        ·exact False.elim (FQ.f4 _k3 0 n8 n9 Q7 y8 m2)
        ·rcases splitGap53 h.q.hp (by decide) (2) with x0|x0
         ·exact FQ.g16 _k11 24 Q0 Q5 n8 Q8 n2 ay ez erz ar y4 y6 y0 y5 m2 x0
         ·exact FQ.g16 _k11 25 Q0 Q5 n6 n8 Q8 n5 n2 n4 ay erz az y4 y6 y0 x0
      ·exact FQ.g16 _k11 26 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 n2 ay erz y4 y6 y0 m7
      ·exact FQ.g16 _k11 27 Q0 Q5 n6 n8 n9 Q8 n2 yn ay erz y4 y6 y0 x3 y5
      ·exact FQ.g16 _k11 28 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 n2 ay erz y4 y6 y0 y5
      ·exact FQ.g16 _k11 29 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 n2 ay erz y4 y6 y0 y5
     ·rcases h.alignedZero73 y3 m3 with ⟨y5,alignedPay⟩|⟨⟨y5,m7⟩,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k11 30 Q0 Q5 n6 Q2 Q3 Q8 n2 yn erz hz.hw y4 y6 y0 y5 y8
       ·exact FQ.g16 _k11 31 Q0 Q5 n6 n8 n9 Q8 Q7 n2 ay erz y4 y6 y0 m9 y8
      ·rcases alignedPay with y8|⟨y8,x2⟩
       ·exact FQ.g16 _k12 0 Q0 Q5 n6 Q2 n8 Q3 Q8 n2 yn erz y4 y6 y0 m7 y8
       ·exact FQ.g16 _k12 1 Q0 Q5 n6 n8 Q3 Q8 Q7 n2 ay erz y4 y6 y0 y8 x2
      ·exact FQ.g16 _k12 2 Q0 Q5 n6 Q2 n8 Q3 Q8 n2 yn erz y4 y6 y0 m9 y5
      ·rcases alignedPay with y8|y8
       ·exact FQ.g16 _k12 3 Q0 Q5 n6 n8 Q3 Q8 n2 yn erz y4 y6 y0 m9 y5 y8
       ·exact FQ.g16 _k11 28 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 n2 ay erz y4 y6 y0 y8
      ·exact FQ.g16 _k12 4 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 n2 ay erz y4 y6 y0 y5
     ·exact FQ.g16 _k12 5 Q0 Q5 n6 n9 Q8 n2 yn ay erz hz.hw y4 y6 y0 x3 m9
     ·rcases h.vCases with y5|⟨y5,m7,x4,u2,u6,u9⟩
      ·rcases h.alignedZero73 y3 m3 with ⟨y8,alignedPay⟩|⟨⟨y8,x2⟩,alignedPay⟩|⟨y8,alignedPay⟩|⟨y8,alignedPay⟩|⟨y8,alignedPay⟩
       ·rcases alignedPay with m2|m2
        ·exact FQ.g16 _k12 6 Q0 Q5 n6 Q2 n8 Q3 Q8 n2 yn erz y4 y6 y0 y8 m2
        ·exact FQ.g16 _k12 7 Q0 Q5 n6 n8 n9 Q8 Q7 n2 ay erz y4 y6 y0 m9 m2
       ·rcases alignedPay with m2|⟨m2,u1⟩
        ·exact FQ.g16 _k12 0 Q0 Q5 n6 Q2 n8 Q3 Q8 n2 yn erz y4 y6 y0 x2 m2
        ·exact FQ.g16 _k12 1 Q0 Q5 n6 n8 Q3 Q8 Q7 n2 ay erz y4 y6 y0 m2 u1
       ·exact FQ.g16 _k12 8 Q0 Q5 n6 n8 n9 Q3 Q8 n2 ay erz y4 y6 y0 m9 y8
       ·rcases alignedPay with m2|m2
        ·exact FQ.g16 _k12 9 Q0 Q5 n6 n8 Q3 Q8 n2 yn erz y4 y6 y0 m9 y8 m2
        ·exact FQ.g16 _k11 28 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 n2 ay erz y4 y6 y0 m2
       ·exact FQ.g16 _k12 4 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 n2 ay erz y4 y6 y0 y8
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
       exact FQ.g16 _k12 10 Q0 Q5 n6 Q2 Q8 n2 yn y4 y6 y1 y0 m9 y5 m7 vr
     ·rcases h.vCases with y5|⟨y5,m7,x4,u2,u6,u9⟩
      ·rcases h.alignedZero73 y3 m3 with ⟨y8,alignedPay⟩|⟨⟨y8,x2⟩,alignedPay⟩|⟨y8,alignedPay⟩|⟨y8,alignedPay⟩|⟨y8,alignedPay⟩
       ·rcases alignedPay with m2|m2
        ·exact FQ.g16 _k12 6 Q0 Q5 n6 Q2 n8 Q3 Q8 n2 yn erz y4 y6 y0 y8 m2
        ·exact FQ.g16 _k12 11 Q0 Q5 n6 n8 n9 Q8 Q7 n2 ay erz y4 y6 y0 m9 m2
       ·rcases alignedPay with m2|⟨m2,u1⟩
        ·exact FQ.g16 _k12 0 Q0 Q5 n6 Q2 n8 Q3 Q8 n2 yn erz y4 y6 y0 x2 m2
        ·exact FQ.g16 _k12 1 Q0 Q5 n6 n8 Q3 Q8 Q7 n2 ay erz y4 y6 y0 m2 u1
       ·exact FQ.g16 _k12 12 Q0 Q5 n6 n8 n9 Q3 Q8 n2 ay erz y4 y6 y0 m9 y8
       ·rcases alignedPay with m2|m2
        ·exact FQ.g16 _k12 13 Q0 Q5 n6 n8 Q3 Q8 n2 yn erz y4 y6 y0 m9 y8 m2
        ·exact FQ.g16 _k11 28 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 n2 ay erz y4 y6 y0 m2
       ·exact FQ.g16 _k12 4 Q0 Q5 n6 n8 n9 Q3 Q8 Q7 n2 ay erz y4 y6 y0 y8
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
       exact FQ.g16 _k12 14 Q0 Q5 n6 Q2 Q8 n2 yn y4 y6 y0 m9 y5 m7 vr vw
    ·rcases h.fix with y3|⟨y3,m3,x3⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 y3)
     ·rcases h.cash67 with y5|⟨y5,m7⟩
      ·exact False.elim (FQ.f1 _k0 0 m1 y5)
      ·exact FQ.g16 _k12 15 Q0 Q5 n6 Q2 n8 Q8 ay ezr erz az y4 y6 y1 y0 m7
  ·rcases h.fix with y1|⟨y1,y9,m5⟩
   ·rcases h.noGPay with y0|⟨y0,m1⟩|y0
    ·exact FQ.g16 _k12 16 Q0 Q5 n6 n8 n9 Q8 n5 ut ay erz az y4 y6 y1 y0
    ·exact False.elim (FQ.f1 _k0 1 y1 y0)
    ·exact FQ.g16 _k12 17 Q0 Q5 n6 n8 n9 h.q.ha Q8 ut yn erz az y4 y6 y1 y0
   ·exact FQ.g16 _k12 18 Q0 Q5 n6 n8 n9 Q3 h.q.ha Q8 n4 yn ezr erz y4 y6 m5
  ·exact FQ.g16 _k12 19 Q0 Q5 n6 n8 n9 Q3 Q8 n4 av yn rb ezr erz y4 y6
  ·exact FQ.g16 _k12 20 Q0 Q5 n6 Q2 Q8 n5 ut uv av uk ay kz kwz y4 y6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n5:=h.pay.pos;have n6:=h.q.he.1;have Q2:=h.q.hi;have Q5:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6,x5⟩|⟨y4,y6,x5⟩|⟨y4,y6⟩
  ·exact FQ.g17 _k14 9 Q5 n6 Q2 h.b0 h.so h.cz n5 um ut av uk ay cm hg ie gr y6
  ·exact FQ.g17 _k14 10 Q5 n6 Q2 h.b0 h.so h.cz n5 um ut av ay cm hg ie gr y4 y6
  ·exact FQ.g17 _k14 11 Q5 n6 Q2 h.b0 h.cz n5 um ut av ay cm hg ie ef gr y4 x5
  ·exact FQ.g17 _k14 12 Q5 n6 Q2 h.cz h.pay.floor um ut av ay cm hg ie gr hw y4 x5
  ·exact FQ.g17 _k14 13 Q5 n6 Q2 h.cz h.pay.floor um ut av ay cm hg ie gr hw y4 y6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n5:=h.pay.pos;have n6:=h.q.he.1;have n8:=h.q.hv.1;have Q0:=h.q.hc;have Q2:=h.q.hi;have Q8:=h.cz;have J0:=h.b0;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m0|m0
  ·specialize eqn m0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with y1|y1
    ·exact FQ.g18 _k16 10 Q0 n6 Q2 n8 h.q.ha J0 J1 Q8 n5 n2 av yn hg hs hX wax0 wax1 y1
    ·exact FQ.g18 _k16 11 Q0 n6 Q2 J0 J1 Q8 n5 um ut av ay hg ie hs hX wax0 wax1 y1
   ·rcases nu with y1|y1
    ·exact FQ.g18 _k16 12 Q0 n6 Q2 n8 h.q.ha J0 J1 Q8 n5 n2 av yn hg hs wax0 wax2 wax3 y1
    ·exact FQ.g18 _k16 13 Q0 n6 Q2 J0 J1 Q8 n5 um ut av ay hg ie hs wax0 wax2 wax3 y1
   ·rcases nu with y1|y1
    ·exact FQ.g18 _k16 14 Q0 n6 Q2 n8 h.q.ha J0 J1 Q8 n5 n2 av yn hg hs wax0 wax2 wax3 y1
    ·exact FQ.g18 _k16 15 Q0 n6 Q2 J0 J1 Q8 n5 um ut av ay hg ie hs wax0 wax2 wax3 y1
   ·exact FQ.g17 _k14 14 Q0 n6 Q2 h.q.hr h.q.hs Q8 n5 n2 ur yn ie hs m0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with y1|y1
   ·exact FQ.g18 _k16 16 n6 Q2 n8 h.q.ha J0 J1 Q8 n5 n2 av ur yn cm hs xmu m0 y y1
   ·exact FQ.g18 _k16 17 n6 Q2 h.q.hr J0 J1 Q8 n5 n2 ur yn cm hs rv xmu m0 y y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q2:=h.q.hi;have Q4:=h.q.ha;have Q5:=h.q.hX;have Q8:=h.cz;have J0:=h.b0;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m0|⟨m0,x1⟩|⟨m0,x1⟩|⟨m0,x1⟩
  ·have extra:=mainY m0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one m0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k6 0 n8 n9 Q4 J0 J1 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k6 1 n8 n9 Q4 J0 J1 hg hw high.eq wax0)
   ·exact FQ.g17 _k14 15 Q0 Q5 n8 J0 J1 Q8 n5 n2 av yn hg ie la hw high.eq wax0 wax2
   ·exact FQ.g17 _k14 16 Q0 Q5 n6 Q2 n8 J0 J1 Q8 n5 n2 av yn hg la high.eq wax0 wax1
   ·rcases step53 r (25) with y1|y1
    ·exact FQ.g17 _k14 17 Q0 n8 Q4 J0 J1 Q8 n5 n2 av yn hg ie high.eq wax0 wax2 wax3 y1
    ·rcases h.uCases with y0|⟨y0,m1,m6,m4,x8⟩
     ·rcases step53 a (0) with y3|y3
      ·exact FQ.g17 _k14 18 Q0 n6 Q2 Q8 n5 n2 un av yn high.eq m0 wax0 wax2 wax3 y1 y3
      ·rcases step53 k (19) with y5|y5
       ·exact FQ.g17 _k14 19 Q0 n8 J0 J1 Q8 n5 n2 yn ie m0 wax0 wax2 wax3 y1 y0 y5
       ·exact FQ.g17 _k14 20 Q0 n6 Q2 Q8 n5 n2 yn hg ie high.eq wax0 wax2 wax3 y0 y3 y5
     ·exact FQ.g17 _k14 21 Q0 n6 Q2 n8 J0 J1 Q8 n5 um ay hg high.eq wax0 wax2 wax3 m1 m6
   ·rcases step53 r (22) with y1|y1
    ·rcases splitGap53 h.q.hp (by decide) (10) with y0|y0
     ·exact False.elim (FQ.f9 _k7 0 h.q.he.2 n8 n9 Q4 J0 J1 hg high.eq wax0 y0)
     ·exact False.elim (FQ.f9 _k7 1 n8 Q4 J0 J1 hg ie high.eq wax0 y1 y0)
    ·rcases h.uCases with y0|⟨y0,m1,m6,m4,x8⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with y3|y3
      ·exact FQ.g17 _k14 22 Q0 Q2 J0 J1 Q8 n5 n2 yn hg la high.eq wax0 wax1 wax2 y1 y0 y3
      ·rcases step53 w (42) with y5|y5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y8|y8
        ·exact FQ.g17 _k14 23 Q0 n6 Q2 Q8 n5 n2 ay ie high.eq m0 wax0 wax1 wax2 y0 y3 y8
        ·exact FQ.g17 _k14 24 Q0 n6 Q2 Q8 n5 n2 ie m0 wax0 wax1 wax2 y0 y3 y5 y8
       ·rcases step53 k (21) with y8|y8
        ·exact FQ.g17 _k14 25 Q0 n8 J0 J1 Q8 n5 n2 ay ie high.eq m0 wax0 wax1 wax2 y0 y3 y8
        ·exact FQ.g17 _k14 26 Q0 n6 Q2 Q8 n5 n2 ay ie high.eq m0 wax0 wax1 wax2 y0 y5 y8
     ·rcases step53 k (21) with y3|y3
      ·rcases step53 e (0) with y5|y5
       ·exact False.elim (FQ.f9 _k7 2 n8 J0 J1 hg ie high.eq wax0 m6 y3 y5)
       ·exact FQ.g17 _k14 27 Q0 n8 J0 J1 Q8 n5 um ay hg high.eq wax0 wax1 wax2 m1 m6 y3 y5
      ·rcases h.fix with y5|⟨y5,m7,x4⟩
       ·exact False.elim (FQ.f1 _k0 0 m1 y5)
       ·rcases h.cash67 with y8|⟨y8,x2⟩
        ·exact False.elim (FQ.f1 _k0 0 m1 y8)
        ·exact FQ.g17 _k14 28 Q0 n6 Q2 Q8 n5 um ay high.eq m0 wax0 wax1 wax2 m6 y3 m7 x2
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se m0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
     ·rcases h.cash67 with y0|⟨y0,m1⟩
      ·exact False.elim (FQ.f1 _k0 0 y1 y0)
      ·exact FQ.g17 _k14 29 Q0 Q5 n6 Q2 Q8 n4 av yn ie lm high.eq high.w2 m0 wax0 y7 m1
     ·rcases splitGap53 h.q.hp (by decide) (10) with y0|y0
      ·exact FQ.g17 _k14 30 Q0 Q5 n8 Q4 Q8 ut yn ie high.eq high.w2 m0 wax0 y7 y1 m8 y0
      ·rcases step53 p (239) with y3|y3
       ·rcases h.vCases with y5|⟨y5,m7,x4,u2,u6,u9⟩
        ·exact FQ.g17 _k14 31 Q0 Q5 Q8 ut ay ie high.eq m0 wax0 y7 y1 y9 m8 y0 y3 y5
        ·exact False.elim (FQ.f9 _k7 4 n9 ie high.eq m0 wax0 m8 y0 y3 y5 m7)
       ·exact FQ.g17 _k15 0 Q0 Q5 n6 Q2 Q8 ut yn ie high.eq m0 wax0 y7 y1 y9 y0 y3
     ·rcases h.vCases with y0|⟨y0,m1,m6,m4,x8,u8⟩
      ·exact FQ.g17 _k15 1 Q0 Q5 Q2 Q8 ut ay lm high.eq high.w5 m0 wax0 y7 y1 y9 m8 y0
      ·exact False.elim (FQ.f6 _k4 4 h.q.he.2 Q2 high.w2 m5 y0 m1)
     ·exact FQ.g17 _k15 2 Q0 Q5 n6 n8 Q8 ut ay ie lm high.eq m0 wax0 y7 y1 y9 m8
     ·exact FQ.g17 _k15 2 Q0 Q5 n6 n8 Q8 ut ay ie lm high.eq m0 wax0 y7 y1 y9 m8
    ·rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
     ·rcases h.cash67 with y0|⟨y0,m1⟩
      ·exact False.elim (FQ.f1 _k0 0 y1 y0)
      ·exact FQ.g17 _k15 3 Q0 Q5 n6 Q2 Q8 n4 av yn ie lm high.eq high.w2 m0 wax1 ge8 m1
     ·exact FQ.g17 _k15 4 Q0 Q5 n6 Q2 n8 Q8 ut yn high.eq high.w2 m0 wax1 ge8 y1 y9 m8
     ·exact FQ.g17 _k15 5 Q0 Q5 Q2 Q8 ut ay ie lm high.w2 high.w5 m0 wax1 ge8 y1 y9 m8
     ·exact FQ.g17 _k15 6 Q0 Q5 n6 n8 Q8 ut ay ie lm high.eq m0 wax1 ge8 y1 y9 m8
     ·exact FQ.g17 _k15 6 Q0 Q5 n6 n8 Q8 ut ay ie lm high.eq m0 wax1 ge8 y1 y9 m8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k15 7 Q5 n6 Q2 J0 J1 Q8 n5 n2 av yn lm la high.eq high.w2 m0 x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m0 with y1|⟨y1,y9,m5⟩|y1
   ·exact FQ.g17 _k15 8 Q5 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av yn high.eq m0 x1 y y1
   ·exact FQ.g17 _k15 9 n6 Q2 n8 J0 J1 Q8 n5 n2 av yn lm high.w2 m0 x1 y y1 m5
   ·exact FQ.g17 _k15 10 Q5 n6 Q8 n2 n4 ut av yn ie lm high.eq high.w2 m0 x1 y y1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k15 11 Q5 n6 Q2 J0 J1 Q8 n5 n2 av yn cm lm la high.eq high.w2 x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end
section
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F115_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def w4:=s (m 8 v3) (m 4 v7)
def w5:=m 4 (a (s v3 v4) v7)
def w6:=a (s (s (m 2 v9) (m 5 (a (a w4 v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def w7:=a (s (s (m 2 v9) (m 5 (a (a w4 v16) v6))) (m 15 (s z1 v6))) (m 42 v0)
def w8:=m 5 (a (a w4 v16) v6)
def w9:=s (s (s (m 5 (a (a w4 v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def wa:=m 2 (k 64)
def wb:=a (a (s (m 2 v4) v7) z1) v6
def wc:=a (a (a (a (a (a (a (m 40000003000 (s v0 v1)) (m 40000003000 v1)) (m (-34095855828) v2)) (m 11492019193 v3)) (m 19004005358 (s v4 v5))) (m (-30496024150) v6)) (m (-1724049067) (s v7 v5))) (m 3884337939 v8)
def wd:=a (a (a (a (a (a (a (m 40000003000 (s v0 v1)) (m 40000003000 v1)) (m (-24517687453) v2)) (m 1880243640 v3)) (m 23138535163 (s v4 v5))) (m (-25018778403) v6)) (m (-5433454893) (s v7 v5))) (m 2127584560 v8)
def wf:=a (a (a (a (a (a (a (m 5363929265 (s v0 v1)) (m 4681386669 v1)) (m (-4504313605) v2)) (m 1623270798 v3)) (m 2062961360 (s v4 v5))) (m (-1339835878) v6)) (m (-1013427609) (s v7 v5))) (m 77711688 v8)
def wg:=s (s (s w8 (m 42 v0)) (k 16)) (m 15 v16)
def wh:=s (a (m 3 v6) v2) (m 2 v0)
def wi:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def wj:=m 3 (k 64)
def wk:=m 4 (a (s v0 v1) v2)
def wl:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def wm:=a (a w6 (k 21)) (m 15 v15)
def wn:=a (a w6 (k 31)) (m 15 v15)
def wo:=m 15 v16
def wp:=m 4 (a (s v4 v7) v5)
def wq:=s (s w4 (k 34)) (m 31 v0)
def wr:=s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1
def ws:=m (-3) (k 64)
def wt:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def wu:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def wv:=m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def ww:=m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def wx:=s (a w8 (m 15 v6)) (m 42 v0)
def wy:=m 5 (a (a w4 v17) v6)
def wz:=s (m 4 v11) (m 2 (a v4 v0))
def wA:=m (-4) (k 64)
def wB:=a (a w7 (k 21)) wo
def wC:=a (a w7 (k 31)) wo
def wD:=m 7 (k 64)
def wE:=s v4 v6
def wF:=m 2 v11
def wG:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def wH:=m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 (s z1 v6))) v6) z1)
def wI:=m (-12) (k 64)
def wJ:=s (s (s (a wy (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)
def wK:=m (-2) (k 64)
def wL:=m (-6) (k 64)
def wM:=m 4 (k 64)
def wN:=n (k 64)
def wO:=s v16 v17
def wP:=m 6 (k 64)
def wQ:=a (s (m 2 v4) v7) v6
def wR:=a (m 2 v4) v0
def wS:=a (m 3 v0) v6
def wT:=m 2 v10
def wU:=m 2 (a (k 21) z1)
def lE:=L (k 2) v0
def iV:=L v0 z0
def qT:=L wa v0
def rj:=E v0 (k 64)
def rN:=L (k 2) v1
def tj:=L (s v1 (m 2 v0)) (m 4 z0)
def jG:=L (k 64) v0
def jH:=L (m 4 v0) v1
def tQ:=L v1 (k 64)
def tX:=L v1 wa
def oN:=L v1 wj
def oX:=L (a (s v0 (m 2 v1)) z1) v2
def q5:=L v2 (s v0 (m 2 v1))
def en:=L wk z0
def f4:=E wk wa
def f5:=L wj wk
def iY:=E wk (k 64)
def lM:=L wa wk
def h0:=L wk (k 64)
def iZ:=L (m 5 (k 64)) wk
def j0:=L wD wk
def cb:=L v0 z1
def qV:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def qY:=L v1 z0
def r1:=L (a z0 z1) v2
def c:=L z0 v0
def j7:=L (k 64) v1
def r5:=E v2 (s (a (m 2 v1) v0) v3)
def r9:=L z0 (s (a (s (m 2 v3) v2) v4) v0)
def rg:=L (m 2 (a (k 20) z1)) (s v3 v4)
def rk:=L v3 (k 42)
def rl:=L (a (a v1 v2) v0) z1
def rp:=L z0 (a (a v3 v4) v2)
def rq:=L (m 4 (a (s v3 v5) v4)) wN
def ru:=L (s v5 v1) (m 2 (k 7))
def o:=L z0 v1
def rC:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def rF:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def rG:=E v4 z1
def jl:=E v5 z1
def de:=L (a v2 v1) z1
def rO:=L (n v2) v3
def og:=L (s v4 v0) (m 2 (k 63))
def rT:=L (a (n (k 646)) z1) v5
def rW:=L (m 4 (a (s v3 v4) v5)) (m 64 (n (k 49)))
def dz:=L z0 v3
def t4:=L (k 64) v4
def t8:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def t9:=L (s v5 v0) (m 2 (k 20))
def td:=G (m 2 (s (m 3 v2) (m 2 v1))) (a (m 3 (s v3 v4)) v0)
def tk:=L (k 2) (s (a (m 3 v0) v5) (m 2 v4))
def b0:=L v5 z0
def ts:=L (k 2) v3
def tw:=L (s v2 v0) (m 2 (k 21))
def tx:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def ty:=E v5 wj
def fk:=L (a v1 v0) z1
def g:=L z0 v2
def jF:=L (k 64) v3
def tz:=L (a v1 v0) v4
def tA:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def tB:=L v5 (k 42)
def tC:=L (a v0 v1) v2
def tD:=L v3 (s wR (m 4 v1))
def tE:=L (s (a (a (s (m 2 v4) v3) z1) v2) v5) z0
def tF:=E v1 z1
def tG:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def tH:=E v6 (s (a (m 2 v3) v2) v4)
def tI:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def tJ:=L v4 (k 42)
def tK:=L (a v1 v2) z1
def tL:=E v4 (s (a (m 2 v3) v5) v6)
def tM:=L v4 (s (a (m 2 v6) v1) (m 4 v2))
def jI:=L (s v6 v0) (m 2 (k 21))
def bS:=E v2 z1
def tN:=E v2 (s (a (m 2 v3) v4) v5)
def oH:=E v3 (k 64)
def tO:=L (s (a (a (s (m 2 v5) v2) z1) v0) v4) (s wS (m 2 v1))
def jJ:=L v6 z0
def tP:=L v4 z1
def tR:=L (a (k 43) z1) v5
def tS:=L (m 5 v1) (a (a (s (a (m 4 v2) (m 4 v3)) (m 2 v0)) (m 5 v4)) (k 2))
def jK:=E v2 (k 64)
def tT:=L wD (m 4 (a (s v5 v3) v1))
def tU:=L (k 2) (s wS (m 2 v4))
def tV:=L wU (s v3 v0)
def tW:=L v5 (k 69)
def oI:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def oJ:=L (s (m 2 v5) (m 2 v2)) v6
def oK:=L v5 (a v7 v2)
def tY:=L wj wp
def oL:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def tZ:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def w0:=E v3 (s v5 v4)
def w1:=L (s (m 4 v6) (m 2 (a v5 v1))) v7
def w2:=L v7 (s (m 4 v6) (k 64))
def w3:=L v3 (k 9)
def jL:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def hE:=L (k 64) v6
def oM:=L (a v7 z1) v5
def iW:=E v5 (s (a (m 2 v6) v2) v7)
def oO:=E wp (m 0 (k 64))
def oP:=E wp (m 1 (k 64))
def oQ:=E wp (m 5 (k 64))
def oR:=L v7 (k 44)
def oS:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def oT:=E v5 (s (a (m 2 v1) v2) v0)
def oU:=E v1 (k 64)
def oV:=E (m 4 (a (s v6 v0) v5)) wP
def oW:=L (k 2) (s (a (m 3 v4) v7) (m 2 v3))
def g2:=L v7 z0
def oY:=L v3 z0
def lF:=L v6 (k 53)
def oZ:=E wp wa
def q0:=L (n v2) v4
def q1:=L (a (a (s (s (s (m 8 v4) (m 4 v5)) (k 34)) (m 31 v2)) v3) v0) v6
def q2:=L (s v7 v0) (m 2 (k 63))
def q3:=L v6 (k 2509)
def q4:=L wp (m 64 (n (k 49)))
def lG:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def lH:=E v5 (s (a (m 2 v2) v3) v1)
def q6:=L wD (m 4 (a (s v6 v1) v5))
def lI:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def q7:=L v6 (k 69)
def q8:=L (a v1 (m 3 v3)) v4
def q9:=L (k 64) v5
def qa:=G (m 2 (s (m 3 v6) (m 2 v5))) (a (m 3 (s v4 v2)) v0)
def qb:=L (k 2) v7
def qc:=L (s v7 (m 2 v3)) (m 4 z0)
def qd:=L (a v1 v0) v2
def qe:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def qf:=E v6 (s (a (m 2 v4) v5) v3)
def iX:=E v4 (k 64)
def qg:=E (m 4 (a (s v7 v3) v6)) wP
def qh:=L v7 (k 53)
def N:=L v2 z0
def qi:=E (m 4 (a (s v6 v1) v5)) wP
def lJ:=E v3 (s (a (m 2 v4) v5) v6)
def qj:=E (m 4 (a (s v7 v6) v3)) wP
def lK:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def lL:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def qk:=L v8 (k 158)
def ql:=L wD (m 4 (a (s v7 v6) v3))
def qm:=L v7 (k 69)
def qn:=L v8 (k 478)
def qo:=E v2 (s (a (m 2 v1) v3) v4)
def qp:=E (m 4 (a (s v5 v4) v2)) wD
def qq:=L (s (a (a (s (m 2 v4) v2) z1) v0) v3) (s wS (m 2 v7))
def qr:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v5) (m 4 v2)) v3) v0)) (m 15 v0)) (m 42 v7)) (k 31)) (m 15 v3)) (m 20 (s wS (m 2 v7)))) (m 2 v8)
def qs:=L (a (k 69) z1) v5
def qt:=L v4 (k 43)
def qu:=L v8 (k 514)
def J:=L z0 v4
def qv:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def qw:=L (k 64) v7
def qx:=E (m 4 (a (s v5 v8) v6)) (k 64)
def qy:=L (a (m 2 v7) v3) (a v6 v8)
def qz:=L (s v8 v0) (m 2 (k 34))
def qA:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def qB:=L (a v3 v0) v7
def qC:=E (m 4 (a (s v4 v8) v5)) (k 64)
def qD:=L (a (m 2 v6) v1) (a v5 v8)
def qE:=L v8 (k 70)
def qF:=L (m 2 (a (k 34) z1)) (s v8 v7)
def qG:=L v0 (a z1 (s v0 v1))
def qH:=E v2 (s (a (m 2 v3) v0) v4)
def qI:=L (m 5 v2) (a (a (s (a (m 4 v3) (m 4 v4)) (m 2 v5)) (m 5 v6)) (k 2))
def qJ:=L wD (m 4 (a (s v7 v4) v2))
def qK:=L (k 2) (s (a (m 3 v5) v8) (m 2 v6))
def qL:=L v8 z0
def qM:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v2)) v0) v5)) (m 15 v5)) (m 42 v6)) (k 21)) (m 15 v0)) (m 20 (s (a (m 3 v5) v8) (m 2 v6)))) (m 2 v9)
def qN:=L wU (s v4 v5)
def qO:=L v9 (k 472)
def qP:=L (s v0 v1) (m 2 z1)
def g3:=T (a (a (a (a (a wf (m 200 v9)) (m 10 v10)) (m 98795781 v11)) (m 2807386 v12)) (m 75351774 v13)) z0
def b:=L z0 v8
def eo:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def t:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def e:=L z0 v10
def ep:=L v6 v4
def bi:=L z0 v5
def b8:=L (m 2 v5) v9
def bc:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def h1:=E (a (s v3 v4) v7) z0
def d:=L z0 v11
def h:=L z0 v12
def bb:=L z0 v13
def h2:=L wN v11
def h3:=L wK v12
def q:=L z0 v6
def bn:=L v1 v0
def A:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cA:=L v7 (a v4 v0)
def x:=E w5 (k 64)
def qQ:=L wA v13
def cl:=E w5 wa
def qR:=L (m (-8) (k 64)) v13
def dT:=L (m 2 v5) (a v4 v0)
def cB:=L wj w5
def qS:=L wI v13
def dt:=L v5 (a v3 v0)
def bo:=L (a (a v6 v0) v2) z1
def g4:=L (m 2 v2) (a v3 v0)
def j1:=L z0 (a (a v3 v7) v0)
def bO:=L w5 wN
def qU:=L (m 3 w5) v13
def W:=T (a (a (a (a (a (a wd (m 907952829 v9)) (m 10733784433 v10)) (m 10 v11)) (m 365224648 v12)) (m 416612178 v13)) (m 800336294 v14)) z0
def f:=L wN v12
def i:=L wK v13
def l:=L v6 z1
def r:=L z0 v9
def j:=L (m 2 v5) v10
def bu:=L (m 3 w5) v14
def I:=T (a (a (a (a (a (a (a wf (m 120 v6)) (m 200 v9)) (m (-1081771049) v10)) (m 10 v11)) (m 98795781 v12)) (m 2807386 v13)) (m 75351774 v14)) z0
def bd:=L (a v0 v2) z1
def f6:=L (n v0) v3
def bp:=L (a v2 v5) z1
def d7:=L (s v10 (k 64)) v8
def cc:=L (k 64) v10
def lN:=L (a wI (m 3 w5)) v14
def lO:=L (s wT v0) v4
def bV:=L v5 z1
def bP:=L wI v14
def qW:=L (a (k 70) z1) v4
def bQ:=E v10 (k 64)
def g5:=L v10 v4
def j2:=L wa v10
def qX:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def cY:=L (a (k 64) v6) v4
def j3:=L wa w5
def lP:=L (s (m 3 w5) (m 15 (k 64))) v14
def dU:=L v7 v4
def j4:=L (m 5 (k 64)) w5
def y:=L wA v14
def bW:=L wD w5
def cm:=L (a v6 v5) (a v4 v0)
def bj:=E v3 (s v4 v7)
def dV:=L (m 2 v2) v4
def qZ:=L wM v12
def r0:=L wj v13
def j5:=L (m 9 (k 64)) v14
def f7:=E w5 (m 5 (k 64))
def j6:=L (m 0 (k 64)) v14
def r2:=L (a (k 83) z1) v7
def b7:=L (a v0 v2) v6
def r3:=L (m 5 v7) (a (a (s (a (m 4 v10) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cx:=E w5 wP
def er:=L (k 2) v9
def g6:=L wU wE
def h4:=L v3 (k 53)
def g7:=L (a (k 53) z1) v3
def B:=T (a (a (a (a (a (a (a wc (m 863997810 v9)) (m 4293873037 v10)) (m 2615101080 v11)) (m 1270249949 v12)) (m 1833483167 v13)) (m 28010790 v14)) (m 390808951 v15)) z0
def cC:=L z0 v14
def bK:=L z0 v15
def V:=L (k 64) v11
def bs:=L wL v15
def r4:=L (s (m 5 wq) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def cd:=L (m (-8) (k 64)) v14
def ba:=L v10 z0
def f8:=E w5 wN
def w:=L wN v13
def M:=L wA v15
def dW:=L (m 2 (a (k 7) z1)) wE
def lQ:=L (m 4 (a z0 z1)) (s v10 (m 2 v5))
def lR:=L v4 (k 16)
def lS:=L (a z0 z1) v7
def lT:=L (k 4) (s (m 2 v3) v7)
def f9:=E v6 z0
def h5:=L z0 v7
def lU:=L v2 (a v3 v7)
def r6:=L w5 wK
def r7:=L (a wL (m 0 w5)) v15
def h6:=L (s (m 2 v7) (m 2 v0)) v15
def r8:=L (a (a w4 v15) v6) (s (a (k 34) (m 31 v0)) z1)
def g8:=L (a (a wq v15) v6) v9
def bk:=L (a v2 (m 3 v5)) v15
def fa:=L (a (s (m 5 (a (a w4 v15) v6)) (m 18 v10)) (m 10 v5)) v9
def cn:=L (s (a (s (m 5 (a (a w4 v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bq:=L v15 (a wR z1)
def j8:=L v3 (s v15 (m 2 v7))
def j9:=L (s w9 (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def lV:=L v15 z1
def g9:=L z0 (a wm wl)
def ra:=L v4 (k 10)
def rb:=L v15 (k 23)
def rc:=L (a (k 10) z1) v4
def rd:=L (a (k 23) z1) v15
def re:=L z0 (a wm wi)
def h7:=L (a v4 (m 2 v7)) (m 2 v15)
def rf:=L z0 (a wm wG)
def rh:=L z0 (a (m 6 wm) wt)
def ri:=L z0 (a (m 12 wm) wu)
def lW:=L z0 (a wn wl)
def h8:=L (s w9 (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def lX:=L z0 (a wn wi)
def h9:=L z0 (a wn wG)
def ja:=L z0 (a (m 6 wn) wt)
def jb:=L z0 (a (m 12 wn) wu)
def ga:=L (s w9 (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def dX:=E v15 z1
def lY:=L (k 2) v4
def d8:=L v7 (n z1)
def ha:=L (s w9 (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def U:=T (a (a (a (a (a (a (a (a wd (m 13646367242 v6)) (m 907952829 v9)) (m 10733784433 v10)) (m (-9913761565) v11)) (m 10 v12)) (m 365224648 v13)) (m 416612178 v14)) (m 800336294 v15)) z0
def z:=L wK v14
def bg:=L (s v11 (k 64)) v8
def jc:=L (a (s (m 5 wq) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def d9:=L (a wI (m 3 w5)) v15
def cI:=L (s wF v0) v4
def jd:=L wE (m 2 (k 63))
def rm:=L w5 (m 64 (n (k 49)))
def rn:=L v7 (n (k 646))
def je:=L (m 64 (a (n (k 49)) z1)) w5
def ro:=L (a (k 2509) z1) v9
def bR:=L wI v15
def du:=L v11 v4
def cZ:=L wa v11
def hb:=L (s (m 3 w5) (m 15 (k 64))) v15
def da:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def b9:=E v11 (k 64)
def lZ:=L wM v13
def o0:=L wj v14
def cJ:=L (m 9 (k 64)) v15
def hc:=L w5 z0
def fb:=L (a wT v15) (a v7 v4)
def hd:=L (k 3) v15
def es:=E v10 wa
def et:=E v8 v10
def fc:=E v10 wj
def fd:=L wT (m 3 v8)
def o1:=L wM v10
def eu:=L wM v8
def rr:=L v15 (k 64)
def o2:=L (m (-5) (k 64)) v14
def he:=L (s (m 4 v10) (m 2 (a v4 v0))) v15
def rs:=L v15 wa
def hf:=L wa v12
def o3:=L wa v14
def rt:=L v15 wj
def o4:=L (k 64) v13
def rv:=L (s v15 (k 64)) v12
def rw:=L (s v15 wa) v13
def rx:=L (a ws (m 3 v15)) v14
def dY:=L (a v6 v1) (a (a wr v15) v0)
def jf:=L (a v4 z1) v7
def bf:=E v7 (s (a wT v15) v4)
def ry:=L (m (-9) (k 64)) v14
def db:=E w5 wj
def jg:=L wL v14
def o5:=L wE (m 2 (k 28))
def o6:=L (m 2 (a (k 28) z1)) wE
def jh:=E w5 wM
def cD:=L ws v14
def rz:=L v7 (k 83)
def d0:=G (m 2 (s (m 3 v4) wT)) (a (m 3 (s v15 v0)) v6)
def hg:=L (m 4 (a z0 z1)) (s v9 (m 2 v5))
def rA:=L (a z0 z1) v6
def fe:=L (a (k 42) z1) v4
def ff:=L v9 z0
def rB:=L z0 (s wQ v15)
def rD:=L wh (s wb v15)
def o7:=L (s wb v15) z0
def bt:=L v7 (s wR (m 4 v2))
def rE:=L (s v9 (m 2 v5)) (m 4 z0)
def ji:=L v3 (k 69)
def gb:=E w5 wD
def ev:=L (a (k 69) z1) v3
def dv:=L (m 8 (k 64)) w5
def hh:=L w5 (m 9 (k 64))
def hi:=E w5 (m 10 (k 64))
def fg:=L (m 11 (k 64)) w5
def o8:=L w5 (m 15 (k 64))
def hj:=E w5 (m 16 (k 64))
def jj:=L (m 2 (a (k 63) z1)) wE
def o9:=L (m 17 (k 64)) w5
def gc:=L (s (m 2 v7) (m 2 v0)) v16
def oa:=L (a (a w4 v16) v6) (s (a (k 34) (m 31 v0)) z1)
def bI:=L (a v2 (m 3 v5)) v16
def hk:=L (s (a (s w8 (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def ew:=L (a (s w8 (m 18 v10)) (m 10 v5)) v9
def dc:=L v16 (a wR z1)
def jk:=L v3 (s v16 (m 2 v7))
def rH:=L (s wg (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def dd:=L v16 z1
def ob:=L z0 (a wB wl)
def rI:=L z0 (a wB wi)
def d1:=L (a v4 (m 2 v7)) (m 2 v16)
def rJ:=L z0 (a wB wH)
def rK:=L z0 (a (m 6 wB) wv)
def rL:=L z0 (a (m 12 wB) ww)
def hl:=L z0 (a wC wl)
def jm:=L z0 (a wC wi)
def ey:=L (s wg (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def gd:=L z0 (a (m 6 wC) wv)
def gf:=L z0 (a (m 12 wC) ww)
def hm:=L v16 (m 2 v4)
def gg:=L z0 (a wC wH)
def rM:=L (s wg (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def fh:=L (s wg (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def gh:=E v16 z1
def bZ:=L z0 v16
def gi:=L (s wg (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def dw:=L (a (a wq v16) v6) v9
def dZ:=L (a (s v16 (m 2 v7)) z1) v3
def oc:=L z1 v5
def hn:=L (k 2) v10
def od:=L (k 3) v16
def gj:=L (s (a (a (s w8 (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def D:=T (a (a (a (a (a (a (a (a (a wc (m 35590172436 v6)) (m 863997810 v9)) (m 4293873037 v10)) (m (-16695680471) v11)) (m 2615101080 v12)) (m 1270249949 v13)) (m 1833483167 v14)) (m 28010790 v15)) (m 390808951 v16)) z0
def oe:=L (a wL (m 0 w5)) v16
def rP:=L z0 w5
def bl:=L wL v16
def cK:=E v8 v11
def ez:=E v11 wj
def eA:=L wF (m 3 v8)
def jn:=L wM v11
def cE:=L wa v13
def dx:=L (k 64) v14
def e0:=L wj v16
def gk:=L (m 2 (a (k 15) z1)) wE
def rQ:=L v3 (k 10)
def jo:=L (a (k 10) z1) v3
def oh:=L (m 15 (k 64)) v16
def eB:=L (m 0 (k 64)) v16
def oi:=L (a (k 57) z1) v4
def rR:=L v3 (k 35)
def rS:=L (a (k 35) z1) v3
def gl:=L (s v15 v16) (a (m 2 v4) (m 2 v0))
def ho:=L z0 (s v15 v16)
def jp:=L (s w9 (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def rU:=L v15 (a z1 (s v15 v16))
def oj:=L (a wF v16) (a v7 v4)
def e1:=L wN v14
def ol:=L v16 (k 64)
def hp:=L (m (-5) (k 64)) v15
def hq:=L wz v16
def om:=L v16 wa
def hr:=L wa v15
def oo:=L v16 wj
def rV:=L (s v16 (k 64)) v13
def rX:=L (s v16 wa) v14
def rY:=L (a ws (m 3 v16)) v15
def df:=L (a v6 v1) (a (a wr v16) v0)
def bh:=E v7 (s (a wF v16) v4)
def op:=L (m (-9) (k 64)) v15
def ce:=L ws v15
def jq:=L (m 0 (k 64)) v15
def dy:=G (m 2 (s (m 3 v4) wF)) (a (m 3 (s v16 v0)) v6)
def co:=L (m (-8) (k 64)) v15
def rZ:=L z0 (s wQ v16)
def fi:=L wh (s wb v16)
def t0:=L (a (k 478) z1) v9
def hs:=L (s (s (s wx (k 31)) wo) (m 20 (s wb v16))) (m 2 v9)
def t1:=L v9 (k 514)
def oq:=L (a (k 514) z1) v9
def ht:=L (k 2) wh
def t2:=L (k 2) v16
def t3:=L (s (s (s wx (k 21)) wo) (m 20 (s wb v16))) (m 2 v9)
def jr:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def js:=L (s (s (s wx (k 21)) wo) (m 20 wh)) (m 2 v9)
def t5:=L (a (k 472) z1) v9
def jt:=L (s wb v16) z0
def ju:=L (s (s (a w8 (m 35 v6)) (k 25)) (m 21 v0)) v9
def os:=L (s (s (s wx (k 31)) wo) (m 20 wh)) (m 2 v9)
def dA:=E v11 wa
def hu:=L (m 4 (s (s (a v15 wT) v7) v4)) v16
def t6:=L (s v16 (k 64)) v12
def t7:=L (a ws (m 3 v16)) v14
def hv:=L wO (a (m 2 v4) (m 2 v0))
def gm:=L z0 wO
def jv:=L v16 (a z1 wO)
def ot:=L wO (m 2 z0)
def ou:=L (a (k 16) z1) v4
def bX:=L z0 v17
def br:=L (a v2 (m 3 v5)) v17
def fj:=L (a wF v17) (a v7 v4)
def jw:=L (a (a wq v17) v6) v9
def gn:=L wz v17
def ov:=L v17 (k 64)
def hw:=L wK v16
def ow:=L v17 wa
def ox:=L v17 (s (m 4 v11) (k 64))
def ta:=L wE (m 2 (k 15))
def tb:=L (a (k 9) z1) v3
def hx:=L (a (s wy (m 18 v10)) (m 10 v5)) v9
def hy:=L (s (a (a (s wy (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def oy:=L (k 3) v17
def bJ:=E v7 (s (a wF v17) v4)
def go:=L (a v6 v1) (a (a wr v17) v0)
def tc:=L v4 (k 57)
def te:=E v17 z1
def tf:=L wE (m 2 (k 22))
def tg:=L (a (k 44) z1) v4
def th:=L (m 2 (a (k 22) z1)) wE
def cF:=G (m 2 (s (m 3 v4) wF)) (a (m 3 (s v17 v0)) v6)
def oz:=L wh (s wb v17)
def oA:=L wE (m 2 (k 21))
def ti:=L (a (k 158) z1) v9
def hz:=L (s wJ (m 20 (s wb v17))) (m 2 v9)
def jx:=L z0 (s wQ v17)
def jy:=L (s wJ (m 20 wh)) (m 2 v9)
def jz:=L (s wb v17) z0
def jA:=L (s (s (a wy (m 35 v6)) (k 25)) (m 21 v0)) v9
def jB:=L wA v16
def hA:=L (m 4 (s (s (a v16 wF) v7) v4)) v17
def tl:=L v17 wj
def oB:=L (s v17 (k 64)) v13
def gp:=L (s v17 wa) v14
def oC:=L (a ws (m 3 v17)) v15
def tm:=L wO (m 2 z1)
def tn:=L wO v16
def eC:=L (m 4 (s (s (a v17 wF) v7) v4)) v18
def tp:=L v18 (k 64)
def tq:=L v18 wa
def tr:=L v18 wj
def hB:=L (s v18 (k 64)) v13
def gq:=L (s v18 wa) v14
def jC:=L (a wA (m 2 v17)) v16
def hC:=L (a ws (m 3 v18)) v15
def gr:=L wz v18
def jD:=L (m 4 v11) v13
def oD:=L (m 4 v11) v17
def hD:=L (a wA (m 2 v18)) v16
def jE:=L (a ws (m 3 v19)) v15
def oE:=L (m 4 (s (s (a v17 wF) v7) v4)) v19
def oF:=L (s v19 wa) v14
def oG:=L wz v19
def tt:=L (s v19 (k 64)) v13
def tu:=L (a wA (m 2 v19)) v16
def tv:=L (m 4 v11) v19
def b1:Int:=15537351756
def b2:Int:=10460404320
def b3:Int:=112043160
def b4:Int:=1563235804
def b5:Int:=5080999796
def b6:Int:=7333932668
def be:Int:=34559912582
def bm:Int:=52864273040
def bv:Int:=1600672588
def bw:Int:=1727995620
def bx:Int:=4255169120
def bz:Int:=730449296
def bA:Int:=833224356
def bB:Int:=4689707412
def bC:=-28771975393
def bD:Int:=15242999388
def bE:Int:=17384420434
def bF:Int:=22001798004
def bG:Int:=31381212960
def bH:Int:=336129480
def bL:Int:=46612055268
def bM:Int:=17175492148
def bN:Int:=907952829
def bT:Int:=524545113732
def bU:Int:=600
def bY:Int:=3455991240
def ca:Int:=17279956200
def cf:Int:=5183986860
def cg:Int:=1049533351
def ch:Int:=17705080270
def ci:Int:=2807386
def cj:Int:=75351774
def ck:Int:=98795781
def cp:Int:=1339835758
def cq:Int:=1460898592
def cr:Int:=1666448712
def cs:Int:=3201345176
def ct:Int:=3762488596
def cu:Int:=51526476444
def cv:Int:=77711688
def cw:Int:=8510338240
def cy:Int:=10367973720
def cz:Int:=155423376
def cG:=-10019650110
def cH:Int:=2723858487
def cL:Int:=150703548
def cM:Int:=16844316
def cN:Int:=1815905658
def cO:Int:=197591562
def cP:Int:=226055322
def cQ:Int:=2421646445
def cR:Int:=2711625892
def cS:Int:=345599125820
def cT:Int:=452110644
def cU:Int:=5614772
def cV:Int:=592774686
def cW:Int:=8422158
def cX:Int:=87424185440
def d2:Int:=1049533751
def d3:Int:=26432136520
def d4:Int:=296387343
def d5:Int:=51839868600
def d6:Int:=69119825164
def dg:Int:=110008990020
def dh:Int:=1365085192
def di:Int:=156906064800
def dj:Int:=1680647400
def dk:Int:=23448537060
def dl:Int:=257632382220
def dm:Int:=260223748532
def dn:Int:=305648897160
def dp:Int:=398028231068
def dq:Int:=4095255576
def dr:Int:=435072119776
def ds:Int:=826364838804
def dB:Int:=136383423312
def dC:Int:=17279945680
def dD:Int:=181286818029
def dE:Int:=1880243640
def dF:Int:=241919389348
def dG:Int:=2540499898
def dH:Int:=302650943
def dI:Int:=32201353299
def dJ:Int:=3666966334
def dK:Int:=52153261302
def dL:Int:=5230202160
def dM:Int:=56021580
def dN:Int:=65055937133
def dO:Int:=76214996940
def dP:Int:=7768675878
def dQ:Int:=781617902
def dR:Int:=8587746074
def dS:Int:=863997810
def e2:=-1157059932
def e3:Int:=104704141640
def e4:Int:=1095673944
def e5:Int:=12106037720
def e6:Int:=1249836534
def e7:Int:=1746130551
def e8:Int:=196356873
def e9:Int:=207359475492
def ea:Int:=21913478880
def eb:Int:=233060276340
def ec:Int:=2401008882
def ed:Int:=3174329312
def ee:Int:=34559912764
def ef:Int:=3793758339
def eg:Int:=4019507274
def eh:Int:=4198135004
def ei:Int:=466270128
def ej:Int:=4710512778
def ek:Int:=48020177640
def el:Int:=56407309200
def em:Int:=9079528290
def eD:Int:=103679737746
def eE:Int:=114889566240
def eF:Int:=1264586113
def eG:Int:=127655073600
def eH:Int:=1570170926
def eI:Int:=19722130992
def eJ:Int:=2127584560
def eK:Int:=2191347888
def eL:Int:=22497057612
def eM:Int:=226475357
def eN:Int:=233135064
def eO:Int:=2499673068
def eP:Int:=24996730680
def eQ:Int:=25472755113
def eR:Int:=29532178818
def eS:Int:=35410160540
def eT:Int:=43218159876
def eU:Int:=4802017764
def eV:Int:=582043517
def eW:Int:=6297202506
def eX:Int:=679426071
def eY:Int:=68191711656
def eZ:Int:=867794949
def f0:Int:=878899469
def f1:Int:=8852540135
def f2:Int:=9333937939
def f3:Int:=988715729
def fl:=-20039300220
def fm:=-60428939343
def fo:Int:=104306522604
def fp:Int:=106700995716
def fq:Int:=11000899002
def fr:Int:=1157059932
def fs:Int:=154012586028
def ft:Int:=156544010240
def fu:Int:=15690606480
def fv:Int:=168064740
def fw:Int:=17020676480
def fx:Int:=174848371244
def fy:Int:=195167811399
def fz:Int:=197693177776
def fA:Int:=20142979781
def fB:Int:=2099066702
def fC:Int:=219668490720
def fD:Int:=22744822322
def fE:Int:=2344853706
def fF:Int:=2352906360
def fG:Int:=2434906197
def fH:Int:=26557620405
def fI:Int:=2921797184
def fJ:Int:=30496024551
def fK:Int:=32332477336
def fL:Int:=326284386876
def fM:Int:=32827951884
def fN:Int:=3332897424
def fO:Int:=3631811316
def fP:Int:=365224648
def fQ:Int:=416612178
def fR:Int:=4875799022
def fS:Int:=5027290782
def fT:Int:=5643732894
def fU:Int:=6402690352
def fV:Int:=644027065980
def fW:Int:=67548525258
def fX:Int:=7524977192
def fY:Int:=7621499694
def fZ:Int:=80000006000
def g0:Int:=800336294
def g1:Int:=964216610
def gs:=-8043921059
def gu:Int:=1270249949
def gv:Int:=12765507360
def gw:Int:=12839284918
def gx:Int:=13619292435
def gy:Int:=17279956291
def gz:Int:=1833483167
def gA:Int:=211353600530
def gB:Int:=21467568866
def gC:Int:=22459088
def gD:Int:=23306027634
def gE:Int:=25763238222
def gF:Int:=25919934300
def gG:Int:=2615101080
def gH:Int:=28010790
def gI:Int:=30058950330
def gJ:Int:=30564889716
def gK:Int:=34502207920
def gL:Int:=3697046445
def gM:Int:=3884337939
def gN:Int:=390808951
def gO:Int:=4293873037
def gP:Int:=45397631
def gQ:Int:=53115240810
def gR:Int:=54477169740
def gS:Int:=559601662932
def gT:Int:=602814192
def gU:Int:=60817622
def gV:Int:=621693504
def gW:Int:=6382753680
def gX:Int:=69104566806
def gY:Int:=780671245596
def gZ:Int:=790366248
def hF:=-10637922800
def hG:=-16087842118
def hH:=-23557562890
def hI:=-3471179796
def hJ:=-40078600440
def hK:=-4198135004
def hL:=-81926993661
def hM:Int:=10718686064
def hN:Int:=11287465788
def hO:Int:=1151997080
def hP:Int:=1210603772
def hQ:Int:=121984096600
def hR:Int:=1232348815
def hS:Int:=1236030995904
def hT:Int:=12645861130
def hU:Int:=13216068260
def hV:Int:=134528140
def hW:Int:=1372111894
def hX:Int:=13815934118
def hY:Int:=1387919587
def hZ:Int:=15442458884
def i0:Int:=15572354010
def i1:Int:=1597860829
def i2:Int:=16128437870
def i3:Int:=16828099467
def i4:Int:=1724049067
def i5:Int:=17251103960
def i6:Int:=1727992464
def i7:Int:=1826123240
def i8:Int:=1881244298
def i9:Int:=2083060890
def ia:Int:=2288866333
def ib:Int:=25291722260
def ic:Int:=257898384
def ie:Int:=2717704284
def ig:Int:=2995555382
def ih:Int:=3076388969
def ii:Int:=321407216880
def ij:Int:=331582418832
def ik:Int:=340032355500
def il:Int:=34095855828
def im:Int:=3471179796
def io:Int:=354101605400
def ip:Int:=359569075884
def iq:Int:=371045666716
def ir:Int:=37451093352
def it:Int:=38464947568
def iu:Int:=4001681470
def iv:Int:=4167776996
def iw:Int:=4198133404
def ix:Int:=434999270348
def iy:Int:=444316360604
def iz:Int:=4539764145
def iA:Int:=5460340768
def iB:Int:=54618828190
def iC:Int:=554030847
def iD:Int:=5609366489
def iE:Int:=60992048300
def iF:Int:=61129779432
def iG:Int:=64664954672
def iH:Int:=65572907292
def iI:Int:=682344669660
def iJ:Int:=70144229240
def iK:Int:=70820321080
def iL:Int:=76480037582
def iM:Int:=792661939272
def iN:Int:=798797638
def iO:Int:=8039014548
def iP:Int:=86315926179
def iQ:Int:=87424195960
def iR:Int:=88525401350
def iS:Int:=89892268971
def iT:Int:=907952620
def iU:Int:=96997432008
def jM:=-128638044778
def jN:=-233135064
def jO:=-2434906197
def jP:=-260223748532
def jQ:=-3930181509
def jR:=-554030847
def jS:=-80439210590
def jT:=-967090563453
def jU:Int:=0xeeb5e3eba3
def jV:Int:=101891020452
def jW:Int:=103052952888
def jX:Int:=103679738292
def jY:Int:=107135738960
def jZ:Int:=1137630760500
def l0:Int:=120959690852
def l1:Int:=120959694640
def l2:Int:=121984097840
def l3:Int:=122016444287
def l4:Int:=128816191110
def l5:Int:=138239650328
def l6:Int:=1477107752500
def l7:Int:=152824448580
def l8:Int:=154570123520
def l9:Int:=155357890024
def la:Int:=160000012000
def lb:Int:=160707643491
def lc:Int:=161390848484
def ld:Int:=163189495082
def lf:Int:=1654454942812
def lg:Int:=1700606538680
def lh:Int:=180376605144
def li:Int:=211249260759
def lj:Int:=217673820868
def lk:Int:=259199344365
def ll:Int:=259920674603
def lm:Int:=260541894858
def ln:Int:=2639068187322
def lo:Int:=264767992488
def lp:Int:=288148686430
def lq:Int:=2913045401808
def lr:Int:=312063616768
def ls:Int:=3265911747840
def lu:Int:=366711386680
def lv:Int:=5045569618628
def lw:Int:=5190788682251
def lx:Int:=5222779306892
def ly:Int:=673918262424
def lz:Int:=720795659804
def lA:Int:=836939132092
def lB:Int:=855468850332
def lC:Int:=884350980612
def lD:Int:=967090563453
@[reducible] def c0:List FQ.C:=[p [lE,iV] [1,1],p [iV,lE] [1,1],p [qT,rj] [1,1]]
@[reducible] def c1:List FQ.C:=[p [iV,rN,tj] [2,1,1],p [jG,jH,tQ] [4,1,1],p [jG,jH,tX] [4,1,1],p [jG,jH,oN] [4,1,1]]
@[reducible] def c2:List FQ.C:=[p [oX,q5] [1,1],p [en,f4] [1,-1],p [en,f5] [1,1],p [iY,en] [-1,1],p [iY,f4] [1,-1],p [iY,f5] [1,1],p [lM,h0] [1,1],p [lM,en] [1,1],p [f4,f5] [1,1],p [f5,en] [1,1],p [f5,h0] [1,1],p [f5,f4] [1,1],p [iZ,en] [1,1],p [iZ,h0] [1,1],p [iZ,f4] [1,1],p [j0,en] [1,1],p [j0,h0] [1,1],p [j0,f4] [1,1],p [cb,qV,qY,r1] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [c,j7,r5,r9,rg,rk] [2,2,-1,1,1,4]]
@[reducible] def c4:List FQ.C:=[p [c,rl,rp,rq,ru] [4,4,4,1,4],p [cb,o,rC,rF,rG,jl] [2,1,1,1,-3,1],p [cb,o,de,rO,og,rT,rW] [4,4,4,4,4,4,1],p [cb,o,de,dz,t4,t8,t9] [5,3,3,3,4,1,6],p [cb,j7,td,tk,b0,ts,tw] [19,8,2,3,3,6,12],p [cb,o,de,dz,tx,ty,og] [5,3,3,3,1,-4,6],p [c,fk,g,jF,tz,tA,tB] [3,2,3,4,1,1,6],p [tC,tD,tE,tF,jl] [1,1,1,-5,1]]
@[reducible] def c5:List FQ.C:=[p [c,fk,g,jF,tG,tH,tI,tJ] [3,3,5,6,1,-1,1,9],p [cb,tK,jF,tL,tM,jI,bS,jl] [3,1,2,-1,1,3,-5,-1],p [cb,o,tN,oH,tO,jJ,tP,tR] [2,2,1,2,1,1,2,3],p [cb,tS,jK,tT,tU,jJ,tV,tW] [18,4,16,5,10,10,4,20]]
@[reducible] def c6:List FQ.C:=[p [c,o,de,dz,oI,oJ,oK,tY,oL] [1,51,43,2,2,1,4,1,1],p [c,fk,g,tZ,w0,w1,w2,w3] [16,8,2,2,-2,1,1,6],p [c,fk,g,dz,jL,hE,oM,iW,oO] [14,6,1,2,2,2,5,-1,1],p [c,fk,g,dz,jL,hE,oM,iW,oP] [14,6,1,2,2,2,5,-1,1],p [c,fk,g,dz,jL,hE,iW,oQ,oR] [14,6,6,2,2,12,-6,1,10],p [oS,oT,oU,oV,oW,g2,oY,lF] [12,36,24,-9,4,4,28,36],p [c,o,de,dz,oI,oJ,oK,oZ,oL] [1,51,43,2,2,1,4,-1,1],p [cb,o,de,dz,q0,q1,q2,q3,q4] [3,43,43,1,12,1,4,1,1],p [cb,lG,lH,jK,q6,lI,g2,q7] [14,4,12,8,3,6,6,12],p [cb,o,de,q8,q9,qa,qb,qc,jI] [10,12,6,6,8,2,9,9,12],p [c,qd,qe,qf,iX,qg,qh,N] [12,12,4,12,8,-3,12,8],p [cb,lG,lH,jK,qi,g2,lI,lF] [14,4,12,8,-3,6,6,12]]
@[reducible] def c7:List FQ.C:=[p [cb,o,de,lJ,iX,qj,lK,lL,jI,qk] [20,42,42,25,50,-10,15,1,5,2],p [cb,o,de,lJ,iX,ql,lK,lL,qm,qn] [40,84,84,60,120,25,40,2,20,4],p [cb,j7,qo,qp,qq,qr,jJ,qs,qt,qu] [42,22,-11,8,1,1,21,72,41,2],p [cb,o,de,dz,J,qv,qw,qx,qy,qz] [10,14,6,6,2,2,12,1,6,10],p [c,o,g,qA,hE,qB,qC,qD,qE,qF] [14,6,2,2,12,6,1,6,16,6]]
@[reducible] def c8:List FQ.C:=[p [qG,qH,qI,oH,qJ,qK,qL,qM,qN,qO,qP] [1460,1170,114,2796,290,314,894,29,1874,58,1460]]
@[reducible] def c9:List FQ.C:=[p [g3,b,c,J,eo,t,e,ep,bi,b8,bc,h1,d,h,bb] [2,cz,5454461716,980837811,e8,dh,20,905528535,1449219740,400,1774143221,269056280,cO,cU,cL],p [g3,b,h2,h3,q,c,bn,e,bi,b8,bc,A,cA,x,qQ] [2,cz,cO,cU,1824641849,4089376524,dh,20,2099068302,400,2099067502,2405246103,2868150711,-811635399,cL],p [g3,b,h2,h3,q,c,bn,e,bi,b8,bc,A,cA,cl,qR] [2,cz,cO,cU,1824641849,4089376524,dh,20,2099068302,400,2099067502,2405246103,2868150711,-811635399,cL],p [g3,b,h2,h3,q,c,J,bn,e,b8,dT,A,cA,cB,qS] [2,cz,cO,cU,1824641849,3039843173,1049534151,dh,20,400,cg,4504313605,769083209,811635399,cL],p [g3,b,h2,h3,c,bn,t,e,b8,dt,bo,g4,j1,bO,qU] [2,cz,cO,cU,4669980778,1355232807,9852385,20,400,fB,2679671756,3144772957,2108919887,579370036,cL]]
@[reducible] def c10:List FQ.C:=[p [W,b,f,i,l,c,d,r,e,j,bo,g4,j1,bO,bu] [4,cw,cq,cr,60513952064,99486058336,40,fO,fX,eS,39561161548,29254794132,iK,13534499635,cs],p [I,f,i,l,c,bd,f6,bn,t,d,b8,bp,d7,cc,lN,lO] [1,ck,ci,cp,4013109481,3017954970,2309079444,573336275,109206321,10,200,cg,cv,1313420783,cj,1158740072],p [I,f,l,c,o,t,d,bV,b8,bp,d7,cc,x,bP,bb,lO] [1,ck,cp,iN,e8,f0,10,gU,200,f3,cv,2852807079,33632035,cj,ci,1928433220],p [I,b,f,l,c,o,t,d,r,x,bP,bb,qW,bQ,N,b0] [1,cv,ck,cp,2727230858,e8,f0,10,200,33632035,cj,ci,1928433220,1081771049,f3,d2],p [I,f,i,l,c,o,t,d,bV,b8,bp,d7,g5,x,bP,j2] [1,ck,ci,cp,2727230858,e8,f0,10,gU,200,f3,cv,1928433220,33632035,cj,924373859],p [I,i,l,c,o,t,d,b8,bp,d7,qX,g5,cY,j3,lP,h] [4,11229544,1540212352,10908923432,724609870,3272327388,40,800,iw,310846752,182452866,4016237444,3636677814,800101959,301407096,395183124],p [I,f,i,l,c,bn,d,bi,b8,bp,d7,g5,cY,dU,lP,cB] [2,cO,cU,2588722736,9362773338,dh,20,6909560508,400,9008627210,cz,2008118722,90948780,5273396814,cL,1263746043],p [I,f,i,l,c,bd,bn,d,b8,bp,d7,g5,cY,dU,j4,y] [2,cO,cU,2588722736,16272333846,6909560508,dh,20,400,fB,cz,2008118722,90948780,5273396814,811635399,cL],p [I,f,i,l,c,bd,bn,d,b8,bp,d7,g5,cY,dU,bW,bP] [2,cO,cU,2588722736,16272333846,6909560508,dh,20,400,fB,cz,2008118722,90948780,5273396814,811635399,cL],p [I,b,c,o,t,d,ep,b8,dT,cm,bj,dV,bQ,qZ,r0,j5] [2,cz,3543874209,392713746,1757798938,20,957563204,400,188479195,1722108312,269056280,f3,2163542098,cO,cU,cL],p [I,b,f,l,g,bd,o,t,d,r,bQ,f7,bb,j6,b0,r2] [1,cv,ck,cp,3033569683,165418972,1160573483,1843116079,10,200,1081771049,515740340,ci,cj,d2,2892649830],p [I,b,i,g,bn,d,bV,b7,r3,bQ,cx,h,y,er,g6,h4] [2,cz,cU,3584022762,dh,20,2099067502,12592649972,4391084662,19727880746,-4982142023,cO,cL,400,6490152164,16682026496],p [I,b,i,l,c,bn,d,bV,bQ,cx,h,y,N,er,g6,g7] [4,310846752,11229544,1161208028,18725546676,2730170384,40,eh,4327084196,1013427609,395183124,301407096,18017254420,800,eh,10546793628]]
@[reducible] def c11:List FQ.C:=[p [B,b,c,eo,d,r,e,bi,cm,bc,A,h1,h,bb,cC,bK] [5,19421689695,66679192520,401,13075505400,4319989050,21469365185,19159301077,67240481180,19159300676,66080338894,-57460094361,6351249745,9167415835,140053950,1954044755],p [B,b,c,eo,r,e,bi,cm,bc,A,h1,h,bb,cC,V,bs] [5,19421689695,66679192520,401,4319989050,21469365185,19159301077,67240481180,19159300676,66080338894,-57460094361,6351249745,9167415835,140053950,13075505400,1954044755],p [B,b,f,i,q,g,bd,d,ep,j,r4,A,cl,cd,ba,bs] [4,b1,b5,b6,1604,248128405608,140543633240,b2,364,41471895062,hO,l2,-23011989993,b3,51944332834,b4],p [B,b,f,l,c,o,t,d,r,bu,f8,w,M,dW,N,b0,lQ] [12,bL,bD,105728541268,ii,bm,bm,bG,cy,bH,-9052309499,bF,bB,dm,fz,fo,cu],p [B,b,f,c,f6,d,r,e,bO,bu,w,M,dW,N,b0,lR] [4,b1,b5,jY,bm,b2,bY,bM,hY,b3,b6,b4,hQ,dB,d6,52864271436],p [B,b,f,c,f6,d,r,e,bu,f8,w,M,dW,N,b0,g2] [1,gM,gu,40000002599,401,gG,dS,gO,gH,-2957037068,gz,gN,30496024150,il,gy,13216067859],p [B,b,f,l,g,o,t,d,r,e,bo,bO,bu,w,M,b0,lS] [2,dP,dG,49503980647,65280454201,fJ,fJ,dL,bw,dR,11488067653,f2,dM,dJ,dQ,be,dN],p [B,b,f,c,d,r,e,bO,bu,w,M,bS,lT,b0,f9,h5] [2,dP,dG,fZ,dL,bw,dR,f2,dM,dJ,dQ,eY,fJ,be,iE,dN],p [B,b,f,c,d,r,e,g4,bO,bu,w,M,bS,b0,f9,lU] [2,dP,dG,53567869480,dL,bw,dR,d3,f2,dM,dJ,dQ,-19232473966,be,iE,be],p [B,b,f,i,l,c,o,t,r,bu,f8,V,bs,dW,N,b0,lQ] [12,bL,bD,bF,105728541268,ii,bm,bm,cy,bH,-9052309499,bG,bB,dm,fz,fo,cu],p [B,b,f,i,c,f6,r,e,bO,bu,V,bs,dW,N,b0,lR] [4,b1,b5,b6,jY,bm,bY,bM,hY,b3,b2,b4,hQ,dB,d6,52864271436],p [B,b,f,i,c,f6,r,e,bu,f8,V,bs,dW,N,b0,g2] [1,gM,gu,gz,40000002599,401,dS,gO,gH,-2957037068,gG,gN,30496024150,il,gy,13216067859],p [B,b,f,i,l,g,o,t,r,e,bo,bO,bu,V,bs,b0,lS] [2,dP,dG,dJ,49503980647,65280454201,fJ,fJ,bw,dR,11488067653,f2,dM,dL,dQ,be,dN],p [B,b,f,i,c,r,e,bO,bu,V,bs,bS,lT,b0,f9,h5] [2,dP,dG,dJ,fZ,bw,dR,f2,dM,dL,dQ,eY,fJ,be,iE,dN],p [B,b,f,i,c,r,e,g4,bO,bu,V,bs,bS,b0,f9,lU] [2,dP,dG,dJ,53567869480,bw,dR,d3,f2,dM,dL,dQ,-19232473966,be,iE,be],p [B,b,f,i,l,c,d,r,j,dt,bo,g4,j1,bu,r6,r7] [2,dP,dG,dJ,10895768816,69104236382,dL,bw,dR,bE,50096279484,9047716086,be,dM,f2,dQ],p [W,b,f,i,q,g,d,r,e,j,bo,A,h6,x,y,r8] [1,eJ,fP,fQ,427645782953,515133433651,10,bN,i8,f1,347972921338,95839099883,f1,-18175141180,g0,f1],p [W,b,f,i,q,g,bK,d,g8,bk,bo,bc,A,x,y,fa] [54,eE,eI,eL,2491142849061,5162256897499,129637845920,540,i3,48197020042,890629033803,244734870732,2528958112326,-381053021064,eT,dI],p [W,b,f,i,q,g,bd,bK,d,bk,A,h6,x,y,cn,fa] [54,eE,eI,eL,l6,lw,jU,21536302930,540,gA,ln,12257360370,-403490487020,eT,iD,dI],p [W,b,f,i,l,g,d,bq,e,j,bo,bc,x,y,cn,j8] [4,cw,cq,cr,23201784164,7251768696,40,83731963872,42027185112,iT,36318102668,gK,-39459036473,cs,hP,jV],p [W,b,f,i,q,c,g,J,d,e,j,A,x,y,j9,lV] [2,bx,bz,bA,23606774145,9079533536,71014702126,i5,20,ct,ch,gX,cG,bv,bN,em],p [W,b,f,i,q,g,d,bq,e,j,A,x,y,cn,g9,ra] [60,eG,ea,eP,1933939018900,2130440906400,bU,272385691320,112874657880,531152408100,2073136846800,-300589477070,ek,5246,27238577001,27238421220],p [W,b,f,i,q,g,d,e,g8,j,A,x,y,g9,rb,rc] [6,gv,eK,eO,98058852222,154027138394,60,hN,2269883384,gQ,166455799506,-23249300178,eU,1588916795,13619284566,65372612184],p [W,b,f,i,q,g,d,bq,e,g8,j,bo,A,x,y,rd] [1,eJ,fP,fQ,7490608564,25292879166,10,7036634477,i8,bN,f1,13392301657,18209132481,-2285966568,g0,7944587306],p [W,b,f,i,q,c,g,J,d,bq,e,j,A,x,y,re] [2,bx,bz,bA,9987481710,5246,16537532386,i5,20,em,ct,ch,32786453646,cG,bv,bN],p [W,b,f,i,q,g,J,bK,d,e,j,A,x,y,h7,rf] [2,bx,bz,bA,37226071826,34696599458,3631803656,5246,20,ct,ch,41865987182,cG,bv,13619289812,bN],p [W,b,f,i,q,c,g,J,d,bq,e,j,A,x,y,rh] [4,cw,cq,cr,26027982280,10492,33075064772,gK,40,e5,fX,eS,iH,fl,cs,dH],p [W,b,f,i,q,c,g,J,d,bq,e,j,A,x,y,ri] [8,fw,fI,fN,76268040000,20984,114574280424,69004415840,80,e5,15049954384,iK,l9,hJ,fU,dH],p [W,b,f,i,q,c,g,J,d,e,j,A,x,y,lW,lV] [2,bx,bz,bA,64464651450,9079533536,71014702126,i5,20,ct,ch,gX,cG,bv,bN,em],p [W,b,f,i,q,c,g,d,bq,e,j,A,x,y,h8,g9] [4,cw,cq,cr,123254599025,907963112,135673735912,40,19067009200,fX,eS,134577323132,fl,cs,gP,1770508027],p [W,b,f,i,q,c,g,J,d,bq,e,j,A,x,y,lX] [2,bx,bz,bA,9987481710,5246,16537532386,i5,20,em,ct,ch,32786453646,cG,bv,bN],p [W,b,f,i,q,c,g,J,d,e,j,A,x,y,h8,h9] [4,cw,cq,cr,15435199275,18159067072,33075064772,52661264500,40,fX,eS,iH,fl,cs,bN,bN]]
@[reducible] def c12:List FQ.C:=[p [W,b,f,i,q,c,g,J,d,bq,e,j,A,x,y,ja] [4,cw,cq,cr,26027982280,10492,33075064772,gK,40,e5,fX,eS,iH,fl,cs,dH],p [W,b,f,i,q,c,g,J,d,bq,e,j,A,x,y,jb] [8,fw,fI,fN,76268040000,20984,114574280424,69004415840,80,e5,15049954384,iK,l9,hJ,fU,dH],p [W,b,f,i,q,c,g,d,bq,e,j,A,x,y,ga,g9] [2,bx,bz,bA,56974042335,453981556,61027223306,20,12257362460,ct,ch,63656851086,cG,bv,gP,862555198],p [W,b,f,i,J,d,e,j,cm,A,cA,x,y,ga,N,h9] [22,46806860320,8034942256,9165467916,162523500984,220,55006695844,181136561682,27238642576,146374058255,286913158171,-110216151210,17607398468,cH,246641007456,7263622632],p [W,b,f,i,J,d,bq,e,j,cm,A,cA,x,y,N,ja] [4,cw,cq,cr,34502197428,40,e5,7524982438,35410155294,10492,39544914520,26027992772,fl,cs,18980920772,dH],p [W,b,f,i,J,d,bq,e,j,cm,A,cA,x,y,N,jb] [8,fw,fI,fN,69004394856,80,e5,15049964876,70820310588,20984,79089829040,76268060984,hJ,fU,37961841544,dH],p [W,b,f,i,c,d,e,x,y,ga,h5,bS,dX,b0,f9,lY] [2,bx,bz,bA,41865987182,20,gB,cG,bv,bN,39849772674,49035374906,72636226320,eS,45497792661,122673783926],p [W,b,f,i,q,c,J,d,bq,e,bi,bc,x,y,d8,lW] [2,bx,bz,bA,28957300387,69104572052,34599398443,20,em,gB,31784270946,33597215743,cG,bv,gX,bN],p [W,b,f,i,q,c,J,d,bq,e,bi,bc,x,y,d8,lX] [2,bx,bz,bA,1718715517,32786458892,25519870153,20,em,gB,13625214366,24517687453,cG,bv,32786453646,bN],p [W,b,f,i,q,c,J,bK,d,e,bi,bc,x,y,d8,h9] [2,bx,bz,bA,19877772097,41865987182,7360813573,27238584870,20,gB,13625214366,24517687453,cG,bv,gX,bN],p [W,b,f,i,q,c,J,d,bq,e,bi,bc,x,y,d8,ja] [4,cw,cq,cr,9490449894,65572917784,51039740306,40,e5,42935137732,27250428732,49035374906,fl,cs,iH,dH],p [W,b,f,i,q,c,J,d,bq,e,bi,bc,x,y,d8,jb] [8,fw,fI,fN,18980899788,155357911008,126291556052,80,e5,85870275464,54500857464,98070749812,hJ,fU,l9,dH],p [W,b,f,i,q,c,g,J,d,e,j,A,x,y,ha,h9] [20,42551691200,7304492960,8332243560,249687033885,52460,346965889660,172511039600,200,37624885960,177050802700,418659819360,-100196501100,16006725880,cH,6355669803],p [W,b,f,i,q,g,bK,d,g8,bk,bo,bc,A,cl,cd,fa] [54,eE,eI,eL,2491142849061,5162256897499,129637845920,540,i3,48197020042,890629033803,244734870732,2528958112326,-381053021064,eT,dI],p [W,b,f,i,q,g,bd,bK,d,bk,A,h6,cl,cd,cn,fa] [54,eE,eI,eL,l6,lw,jU,21536302930,540,gA,ln,12257360370,-403490487020,eT,iD,dI],p [W,b,f,i,l,g,d,bq,e,j,bo,bc,cl,cd,cn,j8] [4,cw,cq,cr,23201784164,7251768696,40,83731963872,42027185112,iT,36318102668,gK,-39459036473,cs,hP,jV],p [W,b,f,i,q,g,bd,d,bq,e,j,A,cl,cd,cn,j9] [3,gW,e4,e6,33934738210,106522045320,1361921061,30,12257363505,fT,fH,102294921279,-14802487010,ec,gP,1293832797],p [W,b,f,i,l,c,g,d,bq,e,bi,bc,cl,cd,cn,h8] [60,eG,ea,eP,340888608365,474138664500,582915194940,bU,746524355820,fV,991671625920,0xef1d44a284,-294703404110,ek,1177219838,eQ],p [W,b,f,i,l,c,d,bq,e,j,bo,bc,cl,cd,cn,ga] [100,212758456000,36522464800,41661217800,718884229645,582888435990,1000,1838571545670,0xf4a162d018,22698815500,726658349300,862555198000,-434566217710,80033629400,13283257558,eQ],p [W,b,f,i,l,c,d,bq,e,j,bo,bc,cl,cd,cn,ha] [80,170206764800,29217971840,33328974240,566616465345,364419728340,800,1674639277440,840543702240,18159052400,581326679440,690044158400,-364634810910,64026903520,7230238698,eQ],p [W,b,f,i,q,g,J,d,g8,bk,bo,bc,A,cB,bP,fa] [18,38296522080,6574043664,7499019204,765562026727,1634327068553,64818922960,180,iD,59278288654,296876344601,16759367284,842986037442,127017673688,14406053292,10733784433],p [W,b,f,i,q,g,bd,bK,d,bk,A,h6,cB,bP,cn,fa] [54,eE,eI,eL,l6,lw,jU,21536302930,540,gA,ln,12257360370,403490487020,eT,iD,dI],p [W,b,f,i,l,g,d,bq,e,j,bo,bc,cB,bP,cn,j8] [4,cw,cq,cr,23201784164,7251768696,40,83731963872,42027185112,iT,36318102668,gK,39459036473,cs,hP,jV],p [W,b,f,i,q,g,bd,d,bq,e,j,A,cB,bP,cn,j9] [3,gW,e4,e6,33934738210,106522045320,1361921061,30,12257363505,fT,fH,102294921279,14802487010,ec,gP,1293832797],p [W,b,f,i,l,c,g,d,bq,e,bi,bc,cB,bP,cn,h8] [60,eG,ea,eP,340888608365,474138664500,582915194940,bU,746524355820,fV,991671625920,0xef1d44a284,294703404110,ek,1177219838,eQ],p [W,b,f,i,l,c,d,bq,e,j,bo,bc,cB,bP,cn,ga] [100,212758456000,36522464800,41661217800,718884229645,582888435990,1000,1838571545670,0xf4a162d018,22698815500,726658349300,862555198000,434566217710,80033629400,13283257558,eQ],p [W,b,f,i,l,c,d,bq,e,j,bo,bc,cB,bP,cn,ha] [80,170206764800,29217971840,33328974240,566616465345,364419728340,800,1674639277440,840543702240,18159052400,581326679440,690044158400,364634810910,64026903520,7230238698,eQ],p [U,w,z,l,g,f6,h,j,dt,bg,b7,jc,d9,cI,jd,rm] [4,cq,cr,207984851016,47036197310,44304748516,40,13880647204,57586271936,cw,145106947122,hP,cs,i0,17388259250,1882438225],p [U,w,z,l,g,h,bV,j,bg,V,b7,jc,d9,cI,rn,je] [1,fP,fQ,43302083129,7411984515,10,14396567984,3470161801,eJ,42251380601,31929671968,dH,g0,25018778803,eQ,5897579222],p [U,w,z,l,h,e,j,dt,bg,V,b7,d9,cI,jd,ro,je] [4,cq,cr,301556041056,40,22152374258,20782763474,29254794132,cw,426487227340,98070749812,cs,228815967680,157995646600,fO,4170580635],p [U,w,l,c,bd,o,t,h,r,e,j,bg,V,x,bR,cC,cI] [2,bz,fD,iB,eR,fR,fR,20,cN,ct,ch,bx,64999565114,1497777691,bv,bA,40285959562],p [U,w,z,l,c,bd,o,t,h,r,e,j,bg,du,x,bR,cZ] [2,bz,bA,fD,94904787752,eR,fR,fR,20,cN,ct,ch,bx,40285959562,1497777691,bv,24713605552]]
@[reducible] def c13:List FQ.C:=[p [U,w,z,l,c,o,t,h,r,e,j,bg,b7,du,cY,j3,hb] [2,bz,bA,27563395588,94904787752,fR,fR,20,cN,ct,ch,bx,eR,i0,24713605552,3304240073,bv],p [U,b,c,o,t,h,r,e,j,dT,cm,da,dV,b9,lZ,o0,cJ] [2,bx,39852738781,dE,dE,20,cN,17909947588,3557621278,2775047831,fD,ig,14766089409,19827523130,bz,bA,bv],p [I,f,i,l,c,g,bK,o,t,d,b8,bk,d7,cc,hc,lN,fb] [3,d4,cW,eg,ej,cR,cQ,e7,ef,30,bU,cg,eN,3930181509,1260105,cP,im],p [I,b,f,l,c,g,o,t,d,bV,cc,x,bP,bb,fb,er,hd] [1,cv,ck,cp,eH,iC,eV,eF,10,d2,hR,eM,cj,ci,fr,200,fr],p [I,b,f,l,c,o,t,d,r,cc,x,bP,bb,fb,bS,dX,b0] [1,cv,ck,cp,eH,eV,eF,10,200,hR,eM,cj,ci,fr,jR,e2,d2],p [I,f,l,c,g,bK,o,t,d,b8,bk,x,bP,bb,fb,es,et] [3,d4,eg,ej,cR,cQ,e7,ef,30,bU,cg,eX,cP,cW,im,jQ,jN],p [I,f,l,c,g,bK,o,t,d,b8,bk,x,bP,bb,fb,fc,fd] [3,d4,eg,ej,cR,cQ,e7,ef,30,bU,cg,eX,cP,cW,im,-3852469821,cv],p [I,f,l,c,g,bK,o,t,d,b8,bk,x,bP,bb,fb,o1,eu] [3,d4,eg,ej,cR,cQ,e7,ef,30,bU,cg,eX,cP,cW,im,gL,eN],p [I,b,l,c,o,t,d,bV,b8,bp,cc,bj,h,w,rr,o2,he] [1,cv,cp,iN,e8,f0,10,gU,200,f3,2775095391,hV,ck,ci,g1,cj,g1],p [I,b,l,c,o,t,d,bV,b8,bp,cc,bj,rs,hf,bb,o3,he] [1,cv,cp,iN,e8,f0,10,gU,200,f3,2775095391,hV,g1,ck,ci,cj,g1],p [I,b,l,c,o,t,d,bV,b8,bp,cc,bj,rt,hf,o4,j5,he] [1,cv,cp,iN,e8,f0,10,gU,200,f3,2775095391,hV,g1,ck,ci,cj,g1],p [I,l,c,o,t,d,b8,bp,cm,d7,bj,dV,rv,rw,j2,rx,he] [1,470819056,1202897178,e8,f0,10,200,180516649,869016702,cv,hV,404099540,ck,ci,306574595,cj,327658489],p [I,b,i,l,g,o,t,d,b8,bk,cc,dY,jf,bf,cl,h,ry] [21,1631945448,58955106,8896159470,37292311908,36041037971,11893649591,210,4200,7346733457,30457057781,19240391448,11444331665,-26587124905,7044848830,2074711401,1582387254],p [I,b,f,i,l,g,bK,o,d,r,cc,dY,bf,db,jg,b0,o5] [8,gV,gZ,gC,3046675664,6876925280,362129804,15995376292,80,1600,13525808276,10727858530,-11089988334,2117387669,gT,8396270008,3055848130],p [I,b,f,i,c,o,t,d,r,bi,bp,bk,bf,bQ,db,jg,o6] [5,388558440,493978905,14036930,11870361904,1570381827,4983094807,50,1000,873104814,823396411,1765792386,-1765792386,1877270473,462458906,376758870,6699178790],p [I,b,f,i,l,c,g,o,t,d,bV,cc,bf,db,jg,er,hd] [1,cv,ck,ci,cp,eH,iC,eV,eF,10,d2,hR,e2,eM,cj,200,fr],p [I,b,l,c,g,o,t,d,b8,bk,cc,dY,bf,jh,h,w,cD] [3,eN,i1,ia,cR,iv,hW,30,bU,cg,gL,cQ,hI,eX,d4,cW,cP],p [I,b,f,l,c,g,o,d,r,cc,dY,bf,f7,bb,j6,b0,rz] [6,ei,cV,666550232,2693718326,2463975634,10649673056,60,1200,8254302338,7372464316,-7372464316,1251325961,cM,cT,eW,1075261810],p [I,b,f,l,c,g,o,t,d,bV,cc,bf,f7,bb,j6,er,hd] [1,cv,ck,cp,eH,iC,eV,eF,10,d2,hR,e2,eM,ci,cj,200,fr],p [I,b,i,bn,d,bk,d0,bf,bQ,cx,h,y,N,hg,h4,rA,fe] [12,932540256,33688632,8190511152,120,iw,18725546676,51978506624,42036079132,-9954343829,1185549372,904221288,49853629856,2400,20338125740,2647517580,4198138204],p [I,b,i,l,c,bn,d,bi,bk,bf,bQ,cx,h,y,N,hg,g7] [8,gV,gC,hM,ir,iA,80,4198138204,eh,hK,ic,ih,gZ,gT,31836373836,1600,ib],p [I,b,i,bn,d,b8,bf,bQ,cx,h,y,N,ff,rB,rD,h4,fe] [2,cz,cU,dh,20,d2,11364488491,24892519080,-5175530441,cO,cL,4327240541,cg,6683101822,4681386669,17455580168,13463555993],p [I,b,i,l,c,bK,bn,d,b8,bf,bQ,cx,h,y,N,ff,g7] [8,gV,gC,hM,ir,eh,iA,80,eh,hK,ic,ih,gZ,gT,36034508840,iw,ib],p [I,b,i,q,bn,d,b8,b7,d0,bf,bQ,cx,h,y,N,ff,o7] [6,ei,cM,7403444336,dq,60,3148601253,326275440,9471531818,22117392948,gw,jO,cV,cT,26699606190,3148600053,eW],p [I,b,i,l,c,bn,d,r,bf,bt,bQ,cx,h,y,bS,dX,b0] [6,ei,cM,iO,hZ,dq,60,1200,ed,hT,gw,jO,cV,cT,hH,ed,eW],p [I,b,f,i,c,bn,d,bk,d0,bf,bQ,bW,cd,er,N,rE,g6] [10,777116880,987957810,28073860,16915297848,6825425960,100,3531584772,9966189614,26366984070,23686920174,4058176995,753517740,49710403,41511551278,49708403,3432167966],p [I,b,f,i,bn,d,bk,b7,d0,bf,bt,bQ,bW,cd,N,hg,ji] [6,ei,cV,cM,dq,60,fB,936103634,8975118182,24826287844,2099069102,20242729254,5211197823,cT,15594434886,1200,11105166504],p [I,b,f,i,l,c,bn,d,bi,bk,bf,bQ,gb,cd,N,hg,ev] [8,gV,gZ,gC,hM,ir,iA,80,4198138204,eh,hK,ic,ih,gT,31836373836,1600,ib],p [I,b,f,i,bK,bn,d,b8,d0,bf,bt,bQ,bW,cd,ff,N,ji] [2,cz,cO,cU,387654356,dh,20,d2,2679671516,7651360192,1323758790,6747576418,1737065941,cL,cg,3713592050,3701722168],p [I,b,f,i,l,c,bK,bn,d,b8,bf,bQ,gb,cd,ff,N,ev] [8,gV,gZ,gC,hM,ir,eh,iA,80,eh,hK,ic,ih,gT,iw,36034508840,ib],p [I,b,f,i,l,c,bn,d,r,bf,bt,bQ,bW,cd,bS,dX,b0] [6,ei,cV,cM,iO,hZ,dq,60,1200,ed,hT,gw,fG,cT,hH,ed,eW],p [I,b,f,i,q,bn,d,b8,b7,d0,bf,bQ,bW,cd,ff,o7,N] [6,ei,cV,cM,7403444336,dq,60,3148601253,326275440,9471531818,22117392948,gw,fG,cT,3148600053,eW,26699606190]]
@[reducible] def c14:List FQ.C:=[p [I,b,f,i,l,c,bn,d,b8,bp,bk,d0,bf,bt,bQ,bP,dv] [6,ei,cV,cM,4418672386,11822116722,dq,60,1200,4959161556,446012850,3620342162,10415013636,5405176806,gw,cT,fG],p [I,f,i,l,c,g,o,t,d,b8,bk,dY,bf,es,et,cD,hh] [3,d4,cW,i1,ia,cR,iv,hW,30,bU,cg,cQ,hI,jQ,jN,cP,eX],p [I,i,l,c,g,o,t,d,b8,bk,dY,bf,es,et,cD,hi,h] [3,cW,i1,ia,cR,iv,hW,30,bU,cg,cQ,hI,jQ,jN,cP,eX,d4],p [I,f,i,l,c,bK,bn,d,b8,bk,d0,bf,es,et,cD,N,fg] [6,cV,cM,1716083983,9119528319,1049534551,dq,60,1200,fB,6322930565,15820190442,12373014790,-466270128,cT,24926814928,fG],p [I,f,i,l,c,o,t,d,r,bf,es,et,cD,bS,dX,b0,hh] [1,ck,ci,cp,eH,eV,eF,10,200,e2,-1310060503,-77711688,cj,jR,e2,d2,eM],p [I,i,l,c,o,t,d,r,bf,es,et,cD,bS,dX,b0,hi,h] [1,ci,cp,eH,eV,eF,10,200,e2,-1310060503,-77711688,cj,jR,e2,d2,eM,ck],p [I,f,i,l,c,bn,d,r,bf,bt,es,et,cD,bS,dX,b0,fg] [6,cV,cM,iO,hZ,dq,60,1200,ed,hT,12373014790,-466270128,cT,hH,ed,eW,fG],p [I,f,i,l,c,g,o,t,d,b8,bk,dY,bf,fc,fd,cD,o8] [3,d4,cW,i1,ia,cR,iv,hW,30,bU,cg,cQ,hI,-3852469821,cv,cP,eX],p [I,c,bK,o,t,d,r,d0,fc,fd,cD,hj,h,w,N,b0,jj] [5,11870361904,1765792386,981784365,4394497345,50,1000,588597462,2795426437,129519480,376758870,168160175,493978905,14036930,4943578645,5247668755,6110581328],p [I,l,c,g,o,t,d,bV,bf,fc,fd,cD,hj,h,w,er,hd] [1,cp,eH,iC,eV,eF,10,d2,e2,-1284156607,25903896,cj,eM,ck,ci,200,fr],p [I,l,c,bn,d,r,bf,bt,fc,fd,cD,hj,h,w,bS,dX,b0] [6,iO,hZ,dq,60,1200,ed,hT,12528438166,cz,cT,jO,cV,cM,hH,ed,eW],p [I,f,i,l,c,bn,d,b8,bp,bk,d0,bf,bt,fc,fd,cD,o9] [6,cV,cM,4418672386,11822116722,dq,60,1200,4959161556,446012850,3620342162,10415013636,5405176806,12528438166,cz,cT,fG],p [I,f,i,l,c,o,t,d,b8,bk,d0,dY,bf,bt,o1,eu,cD] [6,cV,cM,3651711568,8657328288,3578051897,2066317315,60,1200,fB,1583807901,2803495079,-151138078,1361891338,146881466,ei,cT]]
@[reducible] def c15:List FQ.C:=[p [B,b,f,i,q,g,d,r,bV,j,bo,gc,cA,x,y,M,oa] [4,b1,b5,b6,1291516318048,1242557078754,b2,bY,34768840868,bM,1378940502066,be,398463398860,-80611844357,b3,b4,be],p [B,b,f,i,q,g,d,bI,bo,bc,A,gc,x,y,M,hk,ew] [108,419508497412,137186994492,198016182036,3370030768286,7321584452958,282430916640,257632392048,2098104129558,417852860532,3906247319856,208926425352,-793078651291,3025165320,42207366708,22516175086,gE],p [B,b,f,i,l,c,d,dc,e,bi,bo,bc,x,y,M,hk,jk] [4,b1,b5,b6,14400600652,15423739704,b2,e3,bM,364,67263597784,ee,-53508014453,b3,b4,hO,l2],p [B,b,f,i,g,d,e,j,cm,bc,A,cA,x,y,M,rH,dd] [4,b1,b5,b6,55744880248,b2,17175487070,5078,10520,34559902244,78784205736,77759804504,bC,b3,b4,bw,ca],p [B,b,f,i,q,g,bd,J,d,dc,j,A,x,y,M,ba,ob] [4,b1,b5,b6,l1,159424630448,dC,364,b2,ca,be,ft,bC,b3,b4,bE,bw],p [B,b,f,i,q,g,bd,J,d,dc,j,A,x,y,M,ba,rI] [4,b1,b5,b6,17279957440,55744893248,dC,ee,b2,ca,be,cX,bC,b3,b4,bE,bw],p [B,b,f,i,q,g,bd,J,d,j,A,x,y,M,ba,d1,rJ] [4,b1,b5,b6,69119826040,90304805648,dC,8639978464,b2,be,e3,bC,b3,b4,bE,gF,bw],p [B,b,f,i,q,g,bd,J,d,dc,j,A,x,y,M,ba,rK] [4,b1,b5,b6,23039942840,55744893248,dC,ee,b2,11519970800,be,cX,bC,b3,b4,bE,287999270],p [B,b,f,i,q,g,bd,J,d,dc,j,A,x,y,M,ba,rL] [4,b1,b5,b6,34559913640,78784834848,dC,ee,b2,5759985400,be,98944156240,bC,b3,b4,bE,143999635],p [B,b,f,i,q,c,J,d,j,A,cA,x,y,M,ba,hl,dd] [4,b1,b5,b6,49887352256,10520,ee,b2,be,85471667856,71072342384,bC,b3,b4,bE,bw,ca],p [B,b,f,i,q,c,g,J,d,j,A,x,y,M,ba,jm,dd] [4,b1,b5,b6,17279957440,10520,it,d6,b2,be,cX,bC,b3,b4,bE,bw,ca],p [B,b,f,i,q,g,J,d,j,A,x,y,M,ba,ey,gd,dd] [52,201985572828,66052997348,95341124684,181439771880,361804921264,863997604332,135985256160,449278863566,0xf885aec260,-374035680109,1456561080,20322065452,225997465642,i6,3455991766,190079444560],p [B,b,f,i,q,g,J,d,j,A,x,y,M,ba,ey,gf,dd] [56,217522924584,71133997144,102675057352,224639684660,538509560512,898557496056,146445660480,483838776148,1223938743440,-402807655502,1568604240,21885301256,243381886076,3455988084,1727995883,172799477840],p [B,b,f,i,q,c,g,J,d,j,A,x,y,M,ba,hm,hl] [4,b1,b5,b6,l1,10520,142144684768,364,b2,be,ft,bC,b3,b4,bE,ca,bw],p [B,b,f,i,q,c,g,J,d,j,A,x,y,M,ba,hm,jm] [4,b1,b5,b6,17279957440,10520,it,ee,b2,be,cX,bC,b3,b4,bE,ca,bw],p [B,b,f,i,q,c,g,J,d,j,A,x,y,M,ba,ey,gg] [4,b1,b5,b6,12959968390,10520,it,51839868964,b2,be,cX,bC,b3,b4,bE,dS,dS],p [B,b,f,i,q,g,J,d,j,A,x,y,M,ba,ey,hm,gd] [52,201985572828,66052997348,95341124684,181439771880,361804921264,483838715212,135985256160,449278863566,0xf885aec260,-374035680109,1456561080,20322065452,225997465642,i6,190079444560,3455991766],p [B,b,f,i,q,g,J,d,j,A,x,y,M,ba,d1,hm,gf] [4,b1,b5,b6,23039953360,38464968608,28799932624,b2,be,iQ,bC,b3,b4,bE,5759980140,dC,143999635],p [B,b,f,i,q,g,J,d,j,bo,A,x,y,M,ba,d1,rM] [4,b1,b5,b6,8639968820,90304805648,8639978464,b2,be,dC,e3,bC,b3,b4,bE,gF,bw],p [B,b,f,i,q,c,g,J,d,j,A,x,y,M,ba,hl,dd] [4,b1,b5,b6,l1,10520,142144684768,ee,b2,be,ft,bC,b3,b4,bE,bw,ca],p [B,b,f,i,q,g,bd,J,d,j,A,x,y,M,ba,fh,gg] [44,170910869316,55890997756,80673259348,475198809140,837833256328,138239533880,380159040404,115064447520,380159038402,1099905689440,-316491729323,1232474760,17195593844,191228624774,cf,13823964960],p [B,b,f,i,q,g,J,d,j,A,x,y,M,ba,fh,gd,dd] [100,388433793900,127024994900,183348316700,388799387400,685144894960,1693435253820,261510108000,863997814550,2047365238880,-719299384825,2801079000,39080895100,434610510850,i6,6911983006,414718717360],p [B,b,f,i,q,g,J,d,j,A,x,y,M,ba,fh,gf,dd] [104,403971145656,132105994696,190682249368,501119124980,0xe8d9f5e640,1727995145544,271970512320,898557727132,2273029094960,-748071360218,2913122160,40644130904,451994931284,3455988084,3455991503,414718706840],p [B,b,f,i,c,d,e,y,x,M,fh,h5,bS,gh,b0,f9,lY] [4,b1,b5,b6,iQ,b2,bM,b3,bC,b4,bw,50815464160,dB,138239649600,d6,113344118500,260223747804],p [B,b,f,i,q,c,J,d,dc,e,bi,bc,x,y,M,d8,hl] [4,b1,b5,b6,49887352256,139264064560,71072342748,b2,ca,bM,101823510548,85471667856,bC,b3,b4,ft,bw],p [B,b,f,i,c,J,d,dc,e,bi,cm,bc,x,y,M,d8,jm] [4,b1,b5,b6,68191723416,51839870204,b2,ca,bM,69216114492,1952516344,eY,bC,b3,b4,cX,bw],p [B,b,f,i,q,c,J,bZ,d,e,bi,bc,x,y,M,d8,gg] [4,b1,b5,b6,32607396056,iQ,19232474148,d5,b2,bM,67263598148,eY,bC,b3,b4,ft,bw],p [B,b,f,i,q,c,J,d,dc,e,bi,bc,x,y,M,d8,gd] [4,b1,b5,b6,3807469056,70144239760,53792386548,b2,11519970800,bM,67263598148,eY,bC,b3,b4,cX,287999270],p [B,b,f,i,q,c,J,d,dc,e,bi,bc,x,y,M,d8,gf] [4,b1,b5,b6,3807469056,81664210560,65312357348,b2,5759985400,bM,67263598148,eY,bC,b3,b4,98944156240,143999635],p [B,b,f,i,q,g,J,d,dc,j,bo,A,x,y,M,ba,ob] [4,b1,b5,b6,138239640320,159424630448,364,b2,ca,be,dC,ft,bC,b3,b4,bE,bw],p [B,b,f,i,q,g,bd,J,d,j,A,x,y,M,ba,gi,gg] [4,b1,b5,b6,45791885170,90304805648,dC,ee,b2,be,e3,bC,b3,b4,bE,518398686,1209596934],p [B,b,f,i,q,g,J,d,j,A,x,y,M,ba,gi,gd,dd] [76,295209683364,96538996124,139344720692,285119579640,523474908112,1313276278356,198747682080,656638339058,1557379975520,-546667532467,2128820040,29701480276,330303988246,i6,5183987386,328318967920]]
@[reducible] def c16:List FQ.C:=[p [B,b,f,i,q,g,J,d,j,A,x,y,M,ba,gi,gf,dd] [80,310747035120,101619995920,146678653360,362879404820,769299372160,1382396082480,209208086400,691198251640,1748483919200,-575439507860,2240863200,31264716080,347688408680,3455988084,2591993693,345598913600],p [B,b,f,i,q,g,r,bV,j,bo,gc,cA,x,y,V,bs,oa] [4,b1,b5,b6,1291516318048,1242557078754,bY,34768840868,bM,1378940502066,be,398463398860,-80611844357,b3,b2,b4,be],p [B,b,f,i,q,g,J,bZ,dw,bo,bc,A,x,y,V,bs,ew] [36,139836165804,45728998164,66005394012,0xec98b81b1e,2350463444090,92158321784,65454905456,22516175086,519238642498,268100482868,1261237322832,-234337983649,1008388440,94143638880,14069122236,dR],p [B,b,f,i,J,ep,j,bo,bc,A,gc,cA,x,y,V,bs,hk] [4,b1,b5,b6,3702999926,13472492404,bM,69119814280,bE,16247384082,ca,71176801358,-23011989993,b3,b2,b4,hO],p [B,b,f,i,J,d,ep,j,bo,bc,A,gc,cA,cB,bP,hk,bs] [4,b1,b5,b6,3702999926,b2,13472492404,bM,69119814280,bE,16247384082,ca,71176801358,23011989993,b3,hO,b4],p [B,b,f,l,c,o,t,d,r,e,bO,bu,w,M,N,b0,dZ,d1] [12,bL,bD,365952289800,ii,bm,bm,bG,cy,cu,121059564767,bH,bF,bB,fz,e9,520447497064,dm],p [B,b,f,l,c,o,t,d,e,bO,bu,w,M,N,b0,dZ,d1,ey] [12,bL,bD,ik,51839900160,iJ,iJ,bG,cu,125379553817,bH,bF,bB,128573352976,e9,710527015264,277503704732,cf],p [B,b,f,l,c,o,t,d,e,bO,bu,w,M,N,b0,dZ,d1,fh] [12,bL,bD,ik,31560,cX,cX,bG,cu,155619477167,bH,bF,bB,59453528176,e9,796926796264,191103923732,cf],p [B,b,f,l,g,o,t,d,e,bo,bO,bu,w,M,b0,dZ,d1,gi] [12,bL,bD,288192518460,61506133664,e3,e3,bG,cu,51839837040,159939466217,bH,bF,bB,e9,779646840064,208383879932,cf],p [B,b,f,l,c,d,dt,bO,bu,w,M,dW,N,oc,hn,od,gj] [4,b1,b5,104704140036,65663844080,b2,260223747440,18667875787,b3,b6,b4,364,dB,225663834676,3351527188,ca,bY],p [B,b,f,i,l,c,o,t,r,e,bO,bu,V,bs,N,b0,dZ,d1] [12,bL,bD,bF,365952289800,ii,bm,bm,cy,cu,121059564767,bH,bG,bB,fz,e9,520447497064,dm],p [B,b,f,i,l,c,o,t,e,bO,bu,V,bs,N,b0,dZ,d1,ey] [12,bL,bD,bF,ik,51839900160,iJ,iJ,cu,125379553817,bH,bG,bB,128573352976,e9,710527015264,277503704732,cf],p [B,b,f,i,l,c,o,t,e,bO,bu,V,bs,N,b0,dZ,d1,fh] [12,bL,bD,bF,ik,31560,cX,cX,cu,155619477167,bH,bG,bB,59453528176,e9,796926796264,191103923732,cf],p [B,b,f,i,l,g,o,t,e,bo,bO,bu,V,bs,b0,dZ,d1,gi] [12,bL,bD,bF,288192518460,61506133664,e3,e3,cu,51839837040,159939466217,bH,bG,bB,e9,779646840064,208383879932,cf],p [B,b,f,i,l,c,dt,bO,bu,V,bs,dW,N,oc,hn,od,gj] [4,b1,b5,b6,104704140036,65663844080,260223747440,18667875787,b3,b2,b4,364,dB,225663834676,3351527188,ca,bY],p [D,w,z,c,o,t,h,r,e,bi,bp,dt,bg,V,b7,d9,cI,oe] [1,gu,gz,13210207148,hY,hY,gG,dS,gO,15222382402,23450029194,9052309499,gM,24524409224,5094148286,gH,18667875878,gN],p [D,w,z,c,o,t,h,r,e,j,bp,bg,V,b7,d9,cI,rP,bl] [12,bD,bF,122313247780,bm,bm,bG,cy,i2,35398038574,136563398344,bL,lu,iF,bH,dm,9052309499,bB],p [D,w,c,o,t,h,r,bV,j,bp,bg,b7,du,cY,x,bR,cC,bl] [12,bD,489024634460,bm,bm,bG,cy,74230762408,cu,30075760196,bL,167617417580,153736110384,106487638148,gs,bH,bF,bB],p [D,w,z,l,c,o,t,h,r,j,bp,b7,x,bR,cZ,cI,cK,bl] [12,bD,bF,32256875740,l8,bm,bm,bG,cy,cu,fo,93386655172,gs,bH,lu,dm,-46612055268,bB],p [D,w,z,l,c,o,t,h,r,j,bp,b7,x,bR,cI,ez,eA,bl] [12,bD,bF,32256875740,l8,bm,bm,bG,cy,cu,fo,93386655172,gs,bH,dm,-351174034924,b1,bB],p [D,w,z,c,bd,o,t,h,r,j,bp,b7,x,bR,cI,jn,eu,bl] [12,bD,bF,l8,32256875740,bm,bm,bG,cy,cu,fo,iF,gs,bH,dm,320099331412,bL,bB],p [D,z,c,o,t,h,r,e,j,bp,bg,V,b7,j3,hb,bb,bl,cI] [12,bF,122313247780,bm,bm,bG,cy,i2,35398038574,136563398344,bL,lu,iF,9052309499,bH,bD,bB,dm],p [D,b,g,o,t,h,r,bV,j,b7,bj,b9,cE,dx,cJ,e0,gk,rQ] [2,dP,288427035383,62374107577,62374107577,dL,bw,bE,dR,107122316731,-58926009443,33391360942,dG,dJ,dM,dQ,96934020159,160690186211],p [D,b,q,c,h,r,j,bj,b9,cE,dx,cJ,e0,gk,jo,N,ba] [2,dP,44748209154,fZ,dL,bw,gy,3448098134,33391360942,dG,dJ,dM,dQ,be,d3,eY,8692210217],p [D,b,q,c,h,r,bj,b9,cE,dx,cJ,e0,gk,jo,N,hn,b0] [1,gM,22374104577,40000003000,gG,dS,i4,16695680471,gu,gz,gH,gN,gy,hU,il,gO,gy],p [D,b,c,o,t,h,r,e,b7,bj,b9,cE,dx,cJ,e0,gk,bS,b0] [3,11653013817,160690186211,hU,hU,7845303240,2591993430,12881619111,80338381991,gs,50087041413,3810749847,5500449501,84032370,1172426853,dN,-30915087547,51839868873],p [D,b,q,c,eo,o,t,h,r,e,dT,bj,dV,b9,lZ,o0,cJ,oh] [30,116530138170,l7,544318697835,28848710949,74463260702,74463260702,78453032400,gF,l4,lk,jS,362511316016,500870414130,38107498470,55004495010,840323700,11724268530],p [D,b,w,z,g,o,t,h,r,e,b7,b9,db,bs,eB,oi,b0,rR] [4,b1,b5,b6,124495310024,60125535048,60125535048,b2,bY,bM,20376593144,66782721884,-13307334695,b3,b4,129245360212,d6,127512332104],p [D,b,w,z,q,c,h,r,e,b9,db,bs,eB,oi,N,b0,rS] [4,b1,b5,b6,20376593144,la,b2,bY,bM,66782721884,i4,b3,b4,d6,dB,d6,bm],p [W,b,c,d,r,e,gl,bi,cm,ho,bc,A,h1,h,bb,cC] [2,bx,39852738781,20,cN,gB,400,9890289587,25519869353,400,9890290387,14627397066,-3760487280,bz,bA,bv],p [W,b,f,i,g,d,e,gl,ep,j,cm,ho,A,x,y,h7,jp] [2,bx,bz,bA,34696588966,20,3762490819,400,3631806279,17705078047,4446,400,41865981936,cG,bv,gx,bN],p [W,b,f,i,q,g,d,bq,e,gl,j,rU,A,x,y,ha,g9] [2,bx,bz,bA,57881994955,62843128546,20,11803380904,ct,5246,ch,5246,64564803706,cG,bv,gP,862555198]]
@[reducible] def c17:List FQ.C:=[p [W,b,f,i,g,d,e,gl,j,cm,ho,bc,A,cl,cd,h7,jp] [2,bx,bz,bA,41960201524,20,7394297098,400,14073271768,4446,400,3631806279,41865981936,cG,bv,gx,bN],p [W,b,f,i,g,d,e,gl,ep,j,cm,ho,A,cB,bP,h7,jp] [2,bx,bz,bA,34696588966,20,3762490819,400,3631806279,17705078047,4446,400,41865981936,10019650110,bv,gx,bN],p [U,w,z,l,bZ,h,e,dw,bi,dt,bg,V,b7,d9,cI,jd,je] [4,cq,cr,156283588416,fO,40,42935137732,fO,2016208844,72836529924,cw,114151454164,98070749812,cs,72648081092,16355005276,538769319],p [U,w,z,l,c,bd,h,e,dw,bi,bI,dt,bg,jc,d9,cI,jj] [8,fI,fN,29751458313,62169978055,190494184949,80,72939811808,5647314675,27439593541,5647314675,158603523504,fw,538769319,fU,31144708020,55580516300],p [U,w,z,l,c,g,bZ,o,t,h,r,e,bI,bg,V,hc,d9,oj] [15,5478369720,6249182670,170586167415,309007748976,108749817587,92761416679,iU,iU,150,gx,161006766495,iR,31913768400,245780980983,5432669124,12005044410,dD],p [U,w,l,c,g,bZ,o,t,h,r,e,bI,bg,V,x,bR,cC,oj] [15,5478369720,170586167415,309007748976,108749817587,92761416679,iU,iU,150,gx,161006766495,iR,31913768400,245780980983,41447802354,12005044410,6249182670,dD],p [U,w,z,l,c,bd,h,e,dw,j,bI,bg,du,cY,dU,j4,M] [2,bz,bA,8354732766,70926399850,47219469248,20,6486347083,cN,14981221783,cN,bx,i0,12574183898,36418264962,4571933136,bv],p [U,w,z,l,c,bd,h,e,dw,j,bI,bg,du,cY,dU,bW,bR] [2,bz,bA,8354732766,70926399850,47219469248,20,6486347083,cN,14981221783,cN,bx,i0,12574183898,36418264962,4571933136,bv],p [U,b,l,c,bd,o,t,h,r,e,j,V,da,bb,e1,ol,hp,hq] [2,bx,fD,iB,eR,dE,dE,20,cN,ct,ch,60744395994,ig,bz,bA,fA,bv,fA],p [U,b,l,c,bd,o,t,h,r,e,j,V,da,om,cE,cC,hr,hq] [2,bx,fD,iB,eR,dE,dE,20,cN,ct,ch,60744395994,ig,fA,bz,bA,bv,fA],p [U,b,l,c,bd,o,t,h,r,e,j,V,da,oo,cE,dx,cJ,hq] [2,bx,fD,iB,eR,dE,dE,20,cN,ct,ch,60744395994,ig,fA,bz,bA,bv,fA],p [U,l,c,o,t,h,r,e,j,cm,bg,da,dV,rV,rX,cZ,rY,hq] [4,19912670002,79705477562,3760487280,3760487280,40,fO,20313464513,22621673219,25576974642,cw,5991110764,eR,cq,cr,19780823308,cs,12731382832],p [U,b,z,l,g,o,h,r,e,j,bI,V,df,jf,bh,cl,bb,op] [1,eJ,fQ,1372410411,19334855307,20000001500,10,bN,7660053938,3073730495,3852539760,17791319455,10000000750,8833763207,-13852540510,4529939465,fP,g0],p [U,b,w,z,l,g,bZ,o,h,r,e,bI,V,df,bh,db,bs,o5] [3,gW,e4,e6,57119810475,64152026911,20353828631,60000004500,30,cH,dI,ch,106376537607,30000002250,-68058911151,13589818395,ec,53002579242],p [U,b,w,z,l,c,o,h,r,e,j,bI,V,df,bh,db,bs,o6] [6,gv,eK,eO,1565146894,112674474056,63662771972,60,5447716974,40958336949,23444369649,19780580774,43741364130,31831385986,-51611966760,13095327533,eU,34837934086],p [U,b,l,c,g,o,h,r,e,j,bI,V,df,bh,jh,bb,e1,ce] [10,21275845600,49059156938,141340211312,69675868172,129329909344,100,em,103101829001,4236015329,56192924014,142578141722,iG,-120857878686,27631868236,3652246480,4166121780,8003362940],p [U,b,w,l,c,g,o,h,r,e,j,bI,V,df,bh,f7,cC,jq] [10,21275845600,3652246480,49059156938,141340211312,69675868172,129329909344,100,em,103101829001,4236015329,56192924014,142578141722,iG,-120857878686,27631868236,4166121780,8003362940],p [U,b,w,z,g,bd,h,dw,bI,b7,dy,bh,bt,b9,bW,co,ew] [54,eE,eI,eL,522335852823,565496623337,540,i3,gA,358651145034,794926481766,2351260710730,177697401596,2058158618906,381053021064,eT,dI],p [U,b,w,z,h,e,j,bh,b9,bW,co,rZ,fi,N,fe,ji,t0] [4,cw,cq,cr,40,fX,eS,194510373356,428675792972,91821731785,cs,114510367356,fZ,18070743812,265330694436,359765952580,fO],p [U,b,w,z,l,h,e,j,bh,b9,bW,co,fi,hs,N,ev,t1] [164,348923867840,59896842272,68324397192,1639528675764,1640,308524064872,1451816582140,1620976648120,4867810192900,210665855747,131255152216,112773377320,150820327080,3908127364972,5498509617172,152736390204],p [U,b,w,z,l,c,bZ,h,e,j,b9,co,fi,N,fe,ev,oq] [1,eJ,fP,fQ,505501375,29133093214,5433454893,10,i8,f1,9913761565,g0,5433454893,19084232560,12271625377,dE,bN],p [U,b,w,z,l,c,h,e,bh,bt,b9,bW,co,hs,bS,gh,b0] [6,gv,eK,eO,68234466966,24614893714,60,64402706598,51853462846,100983067832,ld,gI,eU,cH,-256826146610,24614877976,106230481620],p [U,b,w,z,l,c,bZ,h,e,j,V,bh,gb,co,N,ev,oq] [1,eJ,fP,fQ,11372411161,40000003000,f1,10,i8,f1,7791318705,-8852540135,3571498757,g0,24517687453,16166238668,bN],p [U,b,w,z,c,h,e,j,bh,b9,bW,co,ht,N,t2,fi,t3] [18,38296522080,6574043664,7499019204,38358815042,180,33862397364,159345722430,155560388538,489568485246,90176850990,14406053292,133731668698,272100839356,229104569568,302949203496,8171575461],p [U,b,w,z,l,c,h,e,j,bh,jr,b9,gb,co,N,js,ev] [2,bx,bz,bA,57247030242,73644337242,20,ct,ch,-9079528290,iT,5300277030,8391432889,bv,67194431486,bN,73644331996],p [U,b,w,z,l,c,h,e,j,bh,b9,gb,co,N,js,t5,ev] [8,fw,fI,fN,232619931448,312917991892,80,15049954384,iK,-35410160540,8489771440,37424530191,fU,266961820704,3541016054,181590524,306380712044],p [U,b,w,z,q,g,h,e,j,b7,dy,bh,b9,bW,co,jt,ju] [3,gW,e4,e6,14508326534,87154581132,30,fT,fH,lb,74502208088,li,154230973861,28648767600,ec,25876655940,cH],p [U,b,w,z,g,bd,h,dw,bI,b7,dy,bh,bt,b9,bR,dv,ew] [54,eE,eI,eL,522335852823,565496623337,540,i3,gA,358651145034,794926481766,2351260710730,177697401596,2058158618906,eT,381053021064,dI],p [U,b,w,z,l,g,bZ,h,e,j,bh,bt,b9,bR,dv,fi,hs] [6,gv,eK,eO,19004679538,182981465468,15738,60,hN,gQ,51853462846,76368174118,ld,eU,gI,24614893714,cH],p [U,b,w,z,l,c,h,e,j,bp,bh,bt,jr,b9,bR,dv,os] [6,gv,eK,eO,98096758730,15738,60,38434781021,25967925577,54294630466,-27238584870,36822165998,39546023858,ld,eU,gI,cH],p [U,b,w,z,q,g,h,e,j,b7,dy,bh,b9,bR,dv,jt,ju] [3,gW,e4,e6,14508326534,87154581132,30,fT,fH,lb,74502208088,li,154230973861,ec,28648767600,25876655940,cH],p [U,w,z,l,c,g,bZ,o,h,r,e,j,df,bh,dA,cK,ce,hh] [5,i7,i9,24529578469,70670105656,6741472079,28096462007,iG,50,iz,9406221490,44262700675,fK,fm,hL,hF,iu,hX]]
@[reducible] def c18:List FQ.C:=[p [U,z,l,c,g,bZ,o,h,r,e,j,df,bh,dA,cK,ce,hi,bb] [5,i9,24529578469,70670105656,6741472079,28096462007,iG,50,iz,9406221490,44262700675,fK,fm,hL,hF,iu,hX,i7],p [U,w,z,l,c,h,e,j,dy,bh,jr,dA,cK,ce,N,fg,os] [6,eK,eO,98096758730,15738,60,hN,gQ,73644331996,193694411118,2723857860,150423987722,-12765507360,eU,201583294458,gI,cH],p [U,w,z,q,g,h,e,j,b7,dy,bh,dA,cK,ce,fg,jt,ju] [3,e4,e6,14508326534,87154581132,30,fT,fH,lb,74502208088,li,147848220181,-6382753680,ec,28648767600,25876655940,cH],p [U,w,z,l,c,o,t,h,r,e,bh,dA,cK,ce,bS,gh,b0,hh] [5,i7,i9,56862055805,103002582992,fK,fK,50,iz,53668922165,fm,hL,hF,iu,-6741472079,fm,iR,hX],p [U,z,l,c,o,t,h,r,e,bh,dA,cK,ce,bS,gh,b0,hi,bb] [5,i9,56862055805,103002582992,fK,fK,50,iz,53668922165,fm,hL,hF,iu,-6741472079,fm,iR,hX,i7],p [U,w,z,l,bd,h,e,dw,bh,bt,dA,cK,ce,bS,gh,b0,fg] [3,e4,e6,31393374996,14931138013,30,dI,cH,4135863527,50491533916,31630258069,-6382753680,ec,-143344211318,1412005040,gQ,6857899704],p [U,w,z,l,c,g,o,h,r,e,j,bI,df,bh,ez,eA,ce,o8] [30,10956739440,12498365340,147177470814,424020633936,209027604516,387989728032,300,27238584870,309305487003,12708045987,168578772042,193994864016,-362573636058,-470286116366,21275845600,24010088820,82895604708],p [U,c,o,h,r,e,j,bI,dy,df,bt,ez,eA,ce,hj,bb,e1,jj] [60,1830555766300,82969780492,bU,gR,184353739722,459673326258,47652721228,29712537158,41484890246,314367241242,390872162868,42551691200,ek,-7461209477,ea,eP,611147242256],p [U,w,z,l,g,bd,h,e,dw,j,dy,bh,bt,ez,eA,ce,o9] [3,e4,e6,29981369956,133460176038,16343143053,30,fT,cH,fH,1412005040,6959873607,47667523836,33757842629,eJ,ec,6857899704],p [U,w,z,l,c,o,h,r,e,bi,bI,bg,dy,df,bh,bt,eu,ce] [21,7669717608,8748855738,159490700179,508019376486,39485116440,210,19067009409,225409473093,44917016973,138907900881,10062826627,59587375982,19742558220,20111668845,74248325688,34616449133,16807062174],p [I,b,l,c,g,bK,o,t,d,b8,bk,cc,bj,h,w,ol,o2,hu] [3,eN,eg,ej,cR,cQ,e7,ef,30,bU,cg,gL,ie,d4,cW,eZ,cP,eZ],p [I,b,l,c,g,bK,o,t,d,b8,bk,cc,bj,om,hf,bb,o3,hu] [3,eN,eg,ej,cR,cQ,e7,ef,30,bU,cg,gL,ie,eZ,d4,cW,cP,eZ],p [I,b,l,c,g,bK,o,t,d,b8,bk,cc,bj,oo,hf,o4,j5,hu] [3,eN,eg,ej,cR,cQ,e7,ef,30,bU,cg,gL,ie,eZ,d4,cW,cP,eZ],p [I,l,c,g,bK,o,t,d,b8,bk,d7,bj,h,w,t6,j2,t7,hu] [3,eg,ej,cR,cQ,e7,ef,30,bU,cg,eN,ie,106758360,cW,189628983,3930181509,cP,eZ]]
@[reducible] def c19:List FQ.C:=[p [B,b,f,i,q,c,g,bZ,d,hv,bI,gm,A,x,y,M,ew,gj] [84,fL,fp,fs,ls,jZ,8307264892276,l0,fC,3822,dF,3822,5464698696240,jT,fF,fM,fS,fW],p [B,b,f,i,q,g,J,d,hv,j,gm,A,x,y,M,ba,ey,gg] [4,b1,b5,b6,12959968390,it,51839858444,b2,5260,be,5260,cX,bC,b3,b4,bE,dS,dS],p [B,b,f,i,q,c,g,bZ,d,hv,bI,gm,A,cl,cd,ew,gj,bs] [84,fL,fp,fs,ls,jZ,8307264892276,l0,fC,3822,dF,3822,5464698696240,jT,fF,fS,fW,fM],p [B,b,f,i,c,g,bZ,d,hv,bI,gm,A,cA,cB,bP,ew,gj,bs] [84,fL,fp,fs,jZ,1775441396596,l0,fC,3822,dF,3822,2198786948400,ls,lD,fF,fS,fW,fM],p [B,b,f,l,c,d,r,e,jv,bu,f8,w,M,N,b0,jk,ot,ou] [4,b1,b5,hQ,la,b2,bY,bM,bm,b3,-25044216933,b6,b4,dB,d6,bm,bm,fx],p [B,b,f,i,l,c,r,e,jv,bu,f8,V,bs,N,b0,jk,ot,ou] [4,b1,b5,b6,hQ,la,bY,bM,bm,b3,-25044216933,b2,b4,dB,d6,bm,bm,fx],p [D,w,z,q,c,g,bX,o,t,h,r,e,br,bg,V,hc,d9,fj,oe] [60,dO,dg,dn,ds,dp,dr,bT,bT,di,d5,dl,cS,eb,iM,84850326771,dj,gY,dk],p [D,w,z,q,c,g,bX,o,t,h,r,e,br,bg,V,hc,d9,fj,bl] [60,dO,dg,dn,ds,dp,dr,bT,bT,di,d5,dl,cS,eb,iM,84850326771,dj,gY,dk],p [D,w,z,q,c,g,bX,o,t,h,r,e,br,x,bR,cZ,fj,cK,bl] [60,dO,dg,dn,ds,dp,dr,bT,bT,di,d5,dl,cS,iS,dj,iM,gY,-233060276340,dk],p [D,w,z,q,c,g,bX,o,t,h,r,e,br,x,bR,fj,ez,eA,bl] [60,dO,dg,dn,ds,dp,dr,bT,bT,di,d5,dl,cS,iS,dj,gY,-714975180492,77686758780,dk],p [D,w,z,q,c,g,bX,o,t,h,r,e,br,x,bR,fj,jn,eu,bl] [60,dO,dg,dn,ds,dp,dr,bT,bT,di,d5,dl,cS,iS,dj,gY,gS,eb,dk],p [D,z,q,c,o,t,h,r,e,bi,br,bg,V,du,hb,cl,bb,bl,fj] [28,51337528676,142636152008,552256994944,189247696352,189247696352,73222830240,24191938680,120228445036,109240757180,fz,108761462292,314368881604,277700116948,784302120,11826807465,35566998572,10942650628,fz],p [D,w,z,c,bd,h,jw,j,bp,br,bg,b7,du,cY,dU,hb,cB,bl] [4,b5,b6,lc,80643490464,b2,bY,bM,24400867148,bY,b1,27883074460,51245370128,4050490076,94336167920,b3,18740131153,b4],p [D,w,z,l,c,h,jw,j,bp,br,bg,b7,du,cY,dU,j4,M,bl] [4,b5,b6,80643490464,lc,b2,bY,bM,24400867148,bY,b1,108526564924,51245370128,4050490076,94336167920,18404001673,b3,b4],p [D,w,z,l,c,h,jw,j,bp,br,bg,b7,du,cY,dU,bW,bR,bl] [4,b5,b6,80643490464,lc,b2,bY,bM,24400867148,bY,b1,108526564924,51245370128,4050490076,94336167920,18404001673,b3,b4],p [D,b,c,bd,o,t,h,r,j,bp,V,b7,bj,bb,e1,hp,gn,ov,hw] [6,gD,77285061760,i2,d3,d3,fu,cf,gE,dK,160049665706,gJ,hG,fY,fq,fv,dN,dN,fE],p [D,b,c,bd,o,t,h,r,j,bp,V,b7,bj,cE,cC,hr,gn,ow,eB] [6,gD,77285061760,i2,d3,d3,fu,cf,gE,dK,160049665706,gJ,hG,fY,fq,fv,dN,dN,fE],p [D,b,l,bd,h,r,bV,j,bj,b9,cE,dx,cJ,gn,ox,e0,ta,tb] [1,gM,51721754251,il,gG,dS,8692210217,gO,i4,16695680471,gu,gz,gH,37047929414,37047929414,gN,56815902537,hU],p [D,b,q,c,h,bV,bj,b9,cE,dx,cJ,e0,gk,jo,N,hx,hy,oy] [14,54380731146,131797923978,1100388244064,36611415120,120959694674,266056073738,233739526594,17783499286,25668764338,392151060,5471325314,1274,910783116040,477341981592,837881797,11258087543,60479846700],p [D,b,z,g,bX,o,t,h,r,e,br,V,b7,jf,bJ,cl,bb,op,bl] [12,bL,bF,442605755236,124748215154,lh,lh,bG,cy,cu,d6,187387914984,iF,188668955994,-193868040318,55712244993,bD,bH,bB],p [D,b,w,z,g,o,h,r,e,bi,br,V,b7,go,bJ,db,bs,eB,tc] [4,b1,b5,b6,252007642128,120251070096,b2,bY,bM,133040566004,67386797056,188241942324,80502128192,60125535048,-127512332104,18570748331,b3,b4,125779303996],p [D,b,w,z,q,c,g,o,t,h,r,bV,V,bJ,db,bs,eB,hn,oy] [20,77686758780,25404998980,36669663340,101882965720,275454946268,17476368416,fx,fx,52302021600,ca,cS,186533887644,jP,29964089657,560215800,7816179020,85877460740,dm],p [D,b,w,z,c,o,t,h,r,e,V,b7,bJ,db,bs,eB,bS,te,b0] [20,77686758780,25404998980,36669663340,377337911988,fx,fx,52302021600,ca,85877460740,186533887644,101882965720,jP,29964089657,560215800,7816179020,-119359334136,jP,cS],p [D,b,q,c,g,bX,o,t,h,r,e,br,V,bJ,jh,bb,e1,ce,e0] [60,eb,dn,ds,dp,dr,bT,bT,di,d5,dl,cS,gS,-780671245596,iS,dO,dg,dj,dk],p [D,b,w,c,g,o,h,r,j,br,V,go,bJ,f7,cC,jq,hw,tf,tg] [6,gD,fY,46638358012,6170945454,96680829994,fu,cf,gE,bE,31275588036,48340414997,-65724835431,6932178709,fq,fv,fE,78905304713,99475786594],p [D,b,w,q,c,o,t,h,r,j,br,b7,bJ,b9,f7,cC,jq,hw,th] [36,139836165804,45728998164,440518732300,1209612775288,193361659988,193361659988,94143638880,31103921160,154579429332,fo,349697647252,-104306522604,392431451748,-6747342743,66005394012,1008388440,14069122236,606827041256],p [D,b,z,q,c,h,br,b7,cF,bJ,bt,b9,cx,bb,M,bl,hx,hy] [84,fL,fs,lA,lq,fC,dF,lf,lg,lx,dF,lv,jT,fp,fF,fM,fS,fW],p [D,b,z,h,j,bJ,b9,cx,bb,M,bl,ba,oz,oA,fe,N,ti,h4] [4,b1,b6,b2,be,fZ,226782733884,-38275953933,b5,b3,b4,bE,fZ,lh,329496436308,56383417312,bY,jY],p [D,b,z,c,bX,h,j,b9,bb,M,cx,bl,ba,hz,oA,fe,N,g7] [4,b1,b6,iQ,ca,b2,be,66782721884,b5,b3,i4,b4,bE,bw,20376593144,20376593508,dB,l2],p [D,b,z,c,h,j,b7,bJ,b9,cx,bb,M,bl,ba,jx,oz,hz,g6] [4,b1,b6,162722431219,b2,be,116021693961,69632027020,206046775924,bC,b5,b3,b4,bE,31990341469,20361729351,bw,86911983584],p [D,b,z,l,c,bX,h,j,bJ,b9,cx,bb,M,bl,ba,jy,N,g7] [8,31074703512,14667865336,97486463312,313088041520,364,20920808640,d6,-34559912764,64445618240,29368032525,10161999592,224086320,3126471608,34768840868,bY,341886671424,347647933244],p [D,b,z,q,g,h,j,b7,cF,bJ,b9,cx,bb,M,bl,ba,jz,jA] [12,bL,bF,lj,lo,bG,eD,ly,lr,lC,lz,-138155794779,bD,bH,bB,dK,jX,cy]]
@[reducible] def c20:List FQ.C:=[p [D,b,w,z,q,c,h,br,b7,cF,bJ,bt,b9,bW,co,hx,hy,bl] [84,fL,fp,fs,lA,lq,fC,dF,lf,lg,lx,dF,lv,lD,fF,fS,fW,fM],p [D,b,w,z,c,g,h,j,cF,bJ,bt,b9,bW,co,ba,jx,hz,bl] [12,bL,bD,bF,79434171268,268116699848,bG,eD,4507224722,130998546920,169316742446,iy,iP,bH,dK,65637004154,cf,bB],p [D,b,w,z,l,bX,h,j,cF,bJ,b9,bW,co,ba,ht,jy,N,bl] [12,bL,bD,bF,50165484725,546,bG,eD,173823966622,469632030720,iy,iP,bH,dK,25919918793,cf,538749925929,bB],p [D,b,w,z,q,g,h,j,b7,cF,bJ,b9,bW,co,ba,jz,jA,bl] [12,bL,bD,bF,lj,lo,bG,eD,ly,lr,lC,lz,138155794779,bH,dK,jX,cy,bB],p [D,b,w,z,q,c,h,br,b7,cF,bJ,bt,b9,bR,dv,hx,hy,bl] [84,fL,fp,fs,lA,lq,fC,dF,lf,lg,lx,dF,lv,fF,lD,fS,fW,fM],p [D,b,w,z,c,g,h,j,cF,bJ,bt,b9,bR,dv,ba,jx,hz,bl] [12,bL,bD,bF,79434171268,268116699848,bG,eD,4507224722,130998546920,169316742446,iy,bH,iP,dK,65637004154,cf,bB],p [D,b,w,z,l,bX,h,j,cF,bJ,b9,bR,dv,ba,ht,jy,N,bl] [12,bL,bD,bF,50165484725,546,bG,eD,173823966622,469632030720,iy,bH,iP,dK,25919918793,cf,538749925929,bB],p [D,b,w,z,q,g,h,j,b7,cF,bJ,b9,bR,dv,ba,jz,jA,bl] [12,bL,bD,bF,lj,lo,bG,eD,ly,lr,lC,lz,bH,138155794779,dK,jX,cy,bB],p [D,w,z,q,c,o,t,h,r,e,br,cF,go,bJ,bt,dA,cK,ce,jB] [24,30485998776,44003596008,lp,lm,ll,15887786029,62762425920,20735947440,jW,l5,43872683279,l3,jM,32110992070,-125294601904,-93224110536,672258960,9379414824],p [D,w,z,q,c,o,t,h,r,e,br,cF,go,bJ,bt,ez,eA,ce,jB] [24,30485998776,44003596008,lp,lm,ll,15887786029,62762425920,20735947440,jW,l5,43872683279,l3,jM,32110992070,-94219898392,31074703512,672258960,9379414824],p [D,w,z,q,c,o,t,h,r,e,br,cF,go,bJ,bt,jn,eu,ce,jB] [24,30485998776,44003596008,lp,lm,ll,15887786029,62762425920,20735947440,jW,l5,43872683279,l3,jM,32110992070,32070491368,93224110536,672258960,9379414824],p [U,b,l,c,g,bZ,o,t,h,r,e,bI,V,da,bb,e1,ov,hp,hA] [60,eG,iI,hS,ix,iq,el,el,bU,gR,fV,io,lB,ij,ea,eP,dD,ek,dD],p [U,b,l,c,g,bZ,o,t,h,r,e,bI,V,da,ow,cE,cC,hr,hA] [60,eG,iI,hS,ix,iq,el,el,bU,gR,fV,io,lB,ij,dD,ea,eP,ek,dD],p [U,b,l,c,g,bZ,o,t,h,r,e,bI,V,da,tl,cE,dx,cJ,hA] [60,eG,iI,hS,ix,iq,el,el,bU,gR,fV,io,lB,ij,dD,ea,eP,ek,dD],p [U,l,c,g,bZ,o,t,h,r,e,bI,bg,da,e1,oB,gp,cZ,oC,hA] [60,iI,hS,ix,iq,el,el,bU,gR,fV,io,eG,ij,9683924451,ea,15312806229,983123923932,ek,dD],p [U,b,w,z,c,h,e,j,jv,bh,b9,bW,co,ht,N,js,g6,tm] [2,bx,bz,bA,142448968402,20,ct,ch,78184095096,gX,158036656742,10019650110,bv,32132434030,99326865516,bN,155460237572,78184095096],p [U,w,z,l,g,h,e,j,gm,tn,bh,bt,dA,cK,ce,fg,fi,hs] [6,eK,eO,19004679538,182981465468,60,hN,gQ,15738,15738,51853462846,76368174118,150423987722,-12765507360,eU,gI,24614893714,cH]]
@[reducible] def c21:List FQ.C:=[p [D,b,q,c,g,bX,o,t,h,r,e,br,V,bj,bb,e1,hp,eC,tp,hw] [60,eb,dn,ds,dp,dr,bT,bT,di,d5,dl,cS,gS,ip,dO,dg,dj,fy,fy,dk],p [D,b,q,c,g,bX,o,t,h,r,e,br,V,bj,cE,cC,hr,eC,tq,eB] [60,eb,dn,ds,dp,dr,bT,bT,di,d5,dl,cS,gS,ip,dO,dg,dj,fy,fy,dk],p [D,b,q,c,g,bX,o,t,h,r,e,br,V,bj,cE,dx,cJ,eC,tr,e0] [60,eb,dn,ds,dp,dr,bT,bT,di,d5,dl,cS,gS,ip,dO,dg,dj,fy,fy,dk],p [D,b,q,c,bX,eo,o,t,h,r,j,br,dT,V,bj,hB,gq,cJ,eC,oh] [22,85455434658,112071262292,301196497197,219333341200,6941129087,174078413802,174078413802,57532223760,19007951820,94465206814,53795173008,14921552875,178952058054,123096921706,27945498878,40336629674,616237380,68282128552,8597796922],p [D,c,o,t,h,r,e,j,bp,bg,b7,bj,oB,gp,cZ,jC,hC,gn,ox,gr] [6,61156623890,d3,d3,fu,cf,8064218935,17699019287,68281699172,gD,gJ,hG,fY,fq,18397146120,fE,fv,64551742913,41239636805,504194220],p [D,q,c,eo,o,t,h,r,e,dT,bj,dV,gp,cZ,jC,hC,jD,oD,gr,cK] [30,l7,539276755635,27840322509,iL,iL,78453032400,gF,l4,lk,jS,358477762256,55004495010,91985730600,11724268530,840323700,38107498470,78453032070,2520971100,-116530138170],p [D,q,c,eo,o,t,h,r,e,dT,bj,dV,gp,jC,hC,jD,oD,gr,ez,eA] [30,l7,539276755635,27840322509,iL,iL,78453032400,gF,l4,lk,jS,358477762256,55004495010,11724268530,840323700,38107498470,78453032070,2520971100,-53142351210,38843379390],p [D,q,c,o,t,h,r,e,j,dT,bg,bj,dV,gp,hD,oC,gr,jD,gn,eu] [6,gJ,80015028618,d3,d3,fu,cf,22222347903,3540890319,48298978554,4908881514,hG,49423294444,fq,fE,fv,bB,fY,11505093222,18397146120]]
@[reducible] def c22:List FQ.C:=[p [D,q,c,g,bX,o,t,h,r,e,br,bg,bj,bb,hB,gq,cZ,hD,jE,eC,oE] [60,dn,ds,dp,dr,bT,bT,di,d5,dl,cS,eb,ip,42995191881,33219805059,dg,iM,dk,dj,190125869199,5041942200],p [D,q,c,g,bX,o,t,h,r,e,br,bg,bj,hB,gq,oF,cZ,hD,jE,eC,oG] [42,213954228012,544059233658,209827454738,252956253586,349983502860,349983502860,109834245360,36287908020,180342667554,241919388074,163142193438,217302199614,53350497858,37540460673,39465832341,623655664500,16413975942,1176453180,123718910415,42995191881],p [D,q,c,g,bX,o,t,h,r,e,br,bg,da,gq,tt,oF,cZ,hD,jE,gr,oE] [42,213954228012,544059233658,209827454738,252956253586,241332403053,241332403053,109834245360,36287908020,180342667554,241919388074,163142193438,108651099807,10167239997,53350497858,66839053017,623655664500,16413975942,1176453180,42995191881,123718910415],p [D,q,c,g,bX,o,t,h,r,e,br,bg,bj,hB,gq,cZ,tu,hC,oG,tv,eC] [6,gJ,81595981950,37721819246,41946459082,51934260408,51934260408,fu,cf,gE,be,gD,34916405658,fY,fq,94903517784,fE,fv,1300627413,3389079999,19126592916]]
end _F115_1
private theorem _k18:FQ.allOk 1 _F115_1.c0=true:=by decide +kernel
private theorem _k19:FQ.allOk 2 _F115_1.c1=true:=by decide +kernel
private theorem _k20:FQ.allOk 3 _F115_1.c2=true:=by decide +kernel
private theorem _k21:FQ.allOk 5 _F115_1.c3=true:=by decide +kernel
private theorem _k22:FQ.allOk 6 _F115_1.c4=true:=by decide +kernel
private theorem _k23:FQ.allOk 7 _F115_1.c5=true:=by decide +kernel
private theorem _k24:FQ.allOk 8 _F115_1.c6=true:=by decide +kernel
private theorem _k25:FQ.allOk 9 _F115_1.c7=true:=by decide +kernel
private theorem _k26:FQ.allOk 10 _F115_1.c8=true:=by decide +kernel
private theorem _k27:FQ.allOk 14 _F115_1.c9=true:=by decide +kernel
private theorem _k28:FQ.allOk 15 _F115_1.c10=true:=by decide +kernel
private theorem _k29:FQ.allOk 16 _F115_1.c11=true:=by decide +kernel
private theorem _k30:FQ.allOk 16 _F115_1.c12=true:=by decide +kernel
private theorem _k31:FQ.allOk 16 _F115_1.c13=true:=by decide +kernel
private theorem _k32:FQ.allOk 16 _F115_1.c14=true:=by decide +kernel
private theorem _k33:FQ.allOk 17 _F115_1.c15=true:=by decide +kernel
private theorem _k34:FQ.allOk 17 _F115_1.c16=true:=by decide +kernel
private theorem _k35:FQ.allOk 17 _F115_1.c17=true:=by decide +kernel
private theorem _k36:FQ.allOk 17 _F115_1.c18=true:=by decide +kernel
private theorem _k37:FQ.allOk 18 _F115_1.c19=true:=by decide +kernel
private theorem _k38:FQ.allOk 18 _F115_1.c20=true:=by decide +kernel
private theorem _k39:FQ.allOk 19 _F115_1.c21=true:=by decide +kernel
private theorem _k40:FQ.allOk 20 _F115_1.c22=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payCase72x64x272r1:MixRules62 .aux 64 ⟨40000003000,40000003000,-34095855828,11492019193,19004005358,-30496024150,-1724049067,0,3884337939,35590172436,863997810,4293873037,-16695680471,2615101080,1270249949,1833483167,28010790⟩ 390808951:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n5:=h.pay.pos;have n6:=h.q.he.1;have n7:=h.q.he.2;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q3:=h.q.hr;have Q4:=h.q.ha;have Q5:=h.q.hX;have Q6:=h.oddLimit;have Q7:=h.limit;have Q8:=h.cz;have J0:=h.b0;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y6,x5,u7⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩
  ·have mixZ:=pickZero73_0 (by decide) y4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩
   ·exact FQ.g16 _k29 0 Q0 Q2 h.q.hs Q8 n5 n2 un ue ezr erz y4 y6 x5 u7 m8
   ·exact FQ.g16 _k29 1 Q0 Q2 h.q.hs n5 n2 un ue ezr erz y4 y6 x5 u7 m8 x7
  ·have mixZ:=pickZero73_1 (by decide) y4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨y1,y9⟩|⟨y1,y9,m5⟩
   ·rcases h.noGPay with y0|⟨y0,m1⟩|y0
    ·exact FQ.g17 _k33 0 Q0 Q1 Q5 n6 n8 Q8 n5 um ut ez az hz.hw y4 y6 y9 y0
    ·rcases h.cash67 with y3|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k18 0 y0 y3)
     ·exact FQ.g18 _k37 0 Q0 Q1 Q5 n6 Q2 n8 Q4 Q8 Q6 av yn erz y4 y6 y9 m1 m3
    ·rcases h.zeros60 with ⟨y3,m3⟩|⟨y3,m3⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩
     ·exact FQ.g17 _k33 1 Q0 Q1 Q5 n6 n8 Q8 av ez ezr erz az y4 y6 y9 y0 m3
     ·exact FQ.g17 _k33 2 Q0 Q1 Q5 n7 Q2 Q8 Q7 n2 un ez ezr y4 y6 y9 y0 m3
     ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,m7⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k18 1 y3 y5)
      ·exact False.elim (FQ.f3 _k20 0 m3 y5)
      ·exact FQ.g17 _k33 3 Q0 Q1 Q5 n8 Q8 n2 ut ue ezr erz hz.hw y4 y6 y9 m9 y5
      ·exact FQ.g17 _k33 4 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 Q7 ut erz y4 y6 y9 y3 y5
      ·exact FQ.g17 _k33 5 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 Q7 ut erz y4 y6 y9 y3 m7
      ·exact FQ.g17 _k33 6 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 ut erz y4 y6 y9 y3 x3 y5
      ·exact FQ.g17 _k33 7 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 Q7 ut erz y4 y6 y9 y3 y5
      ·exact FQ.g17 _k33 8 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 Q7 ut erz y4 y6 y9 y3 y5
     ·rcases h.zero66 with y5|y5|y5|y5
      ·exact False.elim (FQ.f1 _k18 1 y3 y5)
      ·exact False.elim (FQ.f3 _k20 0 m3 y5)
      ·rcases h.alignedZero73 y3 m3 with ⟨y8,alignedPay⟩|⟨⟨y8,x2⟩,alignedPay⟩|⟨y8,alignedPay⟩|⟨y8,alignedPay⟩|⟨y8,alignedPay⟩
       ·rcases alignedPay with m2|m2
        ·exact FQ.g17 _k33 9 Q0 Q1 Q5 n6 Q2 Q3 Q8 ut erz hz.hw y4 y6 y9 y3 y8 m2
        ·exact FQ.g17 _k33 4 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 Q7 ut erz y4 y6 y9 y3 m2
       ·rcases alignedPay with m2|⟨m2,u1⟩
        ·exact FQ.g17 _k33 10 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 ut erz y4 y6 y9 y3 x2 m2
        ·exact FQ.g17 _k33 5 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 Q7 ut erz y4 y6 y9 y3 u1
       ·exact FQ.g18 _k37 1 Q0 Q1 Q5 n6 n8 Q3 Q8 Q6 ut yn erz y4 y6 y9 y3 m9 y8
       ·rcases alignedPay with m2|m2
        ·exact FQ.g17 _k33 11 Q0 Q1 Q5 n6 n8 Q3 Q8 ut erz y4 y6 y9 y3 m9 y8 m2
        ·exact FQ.g17 _k33 7 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 Q7 ut erz y4 y6 y9 y3 m2
       ·rcases alignedPay with m2|m2
        ·exact FQ.g17 _k33 12 Q0 Q1 Q5 n6 n8 Q3 Q8 ut erz y4 y6 y9 y3 m9 y8 m2
        ·exact FQ.g17 _k33 8 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 Q7 ut erz y4 y6 y9 y3 m2
      ·rcases h.zero67 with y8|y8|y8|⟨y8,x2⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k18 1 y3 y8)
       ·exact False.elim (FQ.f3 _k20 0 m3 y8)
       ·exact FQ.g17 _k33 13 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 ut erz y4 y6 y9 y3 y5 y8
       ·exact FQ.g17 _k33 14 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 ut erz y4 y6 y9 y3 y5 x2
       ·exact FQ.g17 _k33 15 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 ut erz y4 y6 y9 y3 m9 y8
       ·exact FQ.g17 _k33 16 Q0 Q1 Q5 n6 n8 Q3 Q8 ut erz y4 y6 y9 y3 m9 y5 y8
       ·exact FQ.g17 _k33 17 Q0 Q1 Q5 n6 n8 Q3 Q8 ut erz y4 y6 y9 y3 x3 y5 y8
     ·exact FQ.g17 _k33 18 Q0 Q1 Q5 n6 n8 Q3 Q8 ut ez erz y4 y6 y9 y3 x3 m9
     ·rcases h.neg hz with y5|⟨y5,m7⟩
      ·rcases h.vCases with y8|⟨y8,x2,x9,u3,k0,k2⟩
       ·rcases h.alignedZero73 y3 m3 with ⟨m2,alignedPay⟩|⟨⟨m2,u1⟩,alignedPay⟩|⟨m2,alignedPay⟩|⟨m2,alignedPay⟩|⟨m2,alignedPay⟩
        ·rcases alignedPay with x0|x0
         ·exact FQ.g17 _k33 19 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 ut erz y4 y6 y9 y3 m2 x0
         ·exact FQ.g17 _k33 4 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 Q7 ut erz y4 y6 y9 y3 x0
        ·rcases alignedPay with x0|⟨x0,k6⟩
         ·exact FQ.g17 _k33 10 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 ut erz y4 y6 y9 y3 u1 x0
         ·exact FQ.g17 _k33 5 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 Q7 ut erz y4 y6 y9 y3 k6
        ·exact FQ.g17 _k33 20 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 ut erz y4 y6 y9 y3 m9 m2
        ·rcases alignedPay with x0|x0
         ·exact FQ.g17 _k33 21 Q0 Q1 Q5 n6 n8 Q3 Q8 ut erz y4 y6 y9 y3 m9 m2 x0
         ·exact FQ.g17 _k33 7 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 Q7 ut erz y4 y6 y9 y3 x0
        ·rcases alignedPay with x0|x0
         ·exact FQ.g17 _k33 22 Q0 Q1 Q5 n6 n8 Q3 Q8 ut erz y4 y6 y9 y3 m9 m2 x0
         ·exact FQ.g17 _k33 8 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 Q7 ut erz y4 y6 y9 y3 x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y8
        exact FQ.g17 _k33 23 Q0 Q1 Q5 Q2 Q8 n2 y6 y1 y9 m9 y5 y8 x2 k2 ve vr
      ·rcases h.zero67 with y8|y8|y8|⟨y8,x2⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k18 1 y3 y8)
       ·exact False.elim (FQ.f3 _k20 0 m3 y8)
       ·exact FQ.g17 _k33 24 Q0 Q1 Q5 n6 Q2 Q3 Q8 Q7 n2 un ezr y4 y6 y9 y5 y8
       ·exact FQ.g17 _k33 25 Q0 Q1 Q5 Q2 Q3 Q8 Q7 n2 un ue ezr y4 y6 y9 y5 x2
       ·exact FQ.g17 _k33 26 Q0 Q1 Q5 n6 Q2 Q3 Q4 Q8 n2 un ezr y4 y6 y9 y5 y8
       ·exact FQ.g17 _k33 27 Q0 Q1 Q5 n6 Q2 Q3 Q8 Q7 n2 un ezr y4 y6 y9 y5 y8
       ·exact FQ.g17 _k33 28 Q0 Q1 Q5 n6 Q2 Q3 Q8 Q7 n2 un ezr y4 y6 y9 y5 y8
     ·rcases h.alignedZero73 y3 m3 with ⟨y5,alignedPay⟩|⟨⟨y5,m7⟩,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩
      ·rcases alignedPay with y8|y8
       ·exact FQ.g17 _k33 19 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 ut erz y4 y6 y9 y3 y5 y8
       ·exact FQ.g17 _k33 29 Q0 Q1 Q5 n6 n8 Q3 Q8 Q7 ut ez erz y4 y6 y9 y3 y8
      ·rcases alignedPay with y8|⟨y8,x2⟩
       ·exact FQ.g17 _k33 10 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 ut erz y4 y6 y9 y3 m7 y8
       ·exact FQ.g17 _k33 5 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 Q7 ut erz y4 y6 y9 y3 x2
      ·exact FQ.g17 _k33 30 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 ut erz y4 y6 y9 y3 m9 y5
      ·rcases alignedPay with y8|y8
       ·exact FQ.g17 _k33 31 Q0 Q1 Q5 n6 n8 Q3 Q8 ut erz y4 y6 y9 y3 m9 y5 y8
       ·exact FQ.g17 _k33 7 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 Q7 ut erz y4 y6 y9 y3 y8
      ·rcases alignedPay with y8|y8
       ·exact FQ.g17 _k34 0 Q0 Q1 Q5 n6 n8 Q3 Q8 ut erz y4 y6 y9 y3 m9 y5 y8
       ·exact FQ.g17 _k33 8 Q0 Q1 Q5 n6 n8 n9 Q3 Q8 Q7 ut erz y4 y6 y9 y3 y8
   ·rcases h.noGPay with y0|⟨y0,m1⟩|y0
    ·exact FQ.g17 _k34 1 Q0 Q1 Q5 n6 n8 n5 um ut ez az hz.hw y4 y6 y9 m5 y0
    ·exact FQ.g17 _k34 2 Q0 Q1 Q5 n6 n8 Q3 Q4 h.pay.floor ez ezr erz y4 y6 y9 m5 m1
    ·exact FQ.g17 _k34 3 Q0 Q1 Q5 Q3 re ut ez ezr erz az hz.hw y4 y6 y9 m5 y0
  ·rcases h.fix with y1|⟨y1,y9,m5⟩
   ·have mixZ:=pickZero73_2 (by decide) y4 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨y0,m1⟩
    ·exact FQ.g16 _k29 2 Q0 Q1 Q5 n6 n8 n9 Q8 re ut rb erz y4 y6 y1 m1
   ·rcases h.cash67 with y0|⟨y0,m1⟩
    ·exact False.elim (FQ.f1 _k18 0 y1 y0)
    ·have mixZ:=pickZero73_2 (by decide) y4 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨y3,m3⟩
     ·exact FQ.g18 _k37 2 Q0 Q1 Q5 n6 Q2 n8 Q4 Q8 Q6 av yn erz y4 y6 m5 m1 m3
  ·rcases h.noGPay with y1|⟨y1,y9⟩|y1
   ·exact False.elim (FQ.f8 _k24 0 n6 n8 n9 J0 J1 az hz.hw y4 y1)
   ·rcases h.cash67 with y0|⟨y0,m1⟩
    ·exact False.elim (FQ.f1 _k18 0 y1 y0)
    ·have mixZ:=pickZero73_3 (by decide) y4 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨y3,m3⟩
     ·exact FQ.g18 _k37 3 Q0 Q1 Q5 Q2 n8 Q4 Q8 Q6 av yn erz hz.hw y4 y6 y9 m1 m3
   ·have mixZ:=pickZero73_3 (by decide) y4 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨y0,m1⟩
    ·exact FQ.g17 _k34 4 Q0 Q1 Q5 Q3 Q8 re ut ez ezr erz az hz.hw y4 y6 y1 m1
  ·have mixZ:=pickZero73_4 (by decide) y4 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨y1,y9,m5⟩|⟨y1,y9,m5⟩|⟨y1,y9⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with y0|y0
    ·exact False.elim (FQ.f6 _k22 0 n8 ez kwz y4 y0)
    ·rcases h.vCases with y3|⟨y3,m3,x3,m9,u5,u4⟩
     ·rcases h.uCases with y5|⟨y5,m7,x4,u2,u6⟩
      ·rcases h.zeros60 with ⟨y8,x2⟩|⟨y8,x2⟩|⟨y8,x2,x9,u3⟩|⟨y8,x2,x9,u3⟩|⟨y8,x2,x9,u3⟩|⟨y8,x2,x9,u3⟩|⟨y8,x2,x9,u3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with m2|m2
        ·exact False.elim (FQ.f2 _k19 0 y5 y8 m2)
        ·exact FQ.g16 _k29 3 Q0 Q1 n7 Q2 J0 J1 Q8 n5 y6 y1 y9 m5 y0 y3 y5 m2
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
        ·rcases step53 r (16) with x0|x0
         ·exact FQ.g16 _k29 4 Q0 Q1 Q2 h.q.hK Q8 n5 n2 y4 y6 y9 m5 y0 y3 y5 x0
         ·exact FQ.g18 _k37 4 Q0 Q1 n7 Q2 Q8 n5 n2 ay y6 y1 y9 m5 y3 y5 x2 m2 x0
        ·rcases step53 w (0) with x0|x0
         ·exact FQ.g16 _k29 5 Q0 Q1 Q2 h.q.hK Q8 n5 n2 y6 y1 y9 m5 y0 y3 y5 x0
         ·exact FQ.g16 _k29 6 Q0 Q1 n7 n8 J0 J1 Q8 n5 n2 ez y4 y6 y9 m5 y5 x0
       ·exact FQ.g17 _k34 5 Q0 Q1 n7 Q2 J0 J1 Q8 n5 n2 y4 y6 y9 m5 y3 y5 x2 x9
       ·exact FQ.g17 _k34 6 Q0 Q1 n7 Q2 J0 J1 Q8 n2 y4 y6 y9 m5 y3 y5 x2 x9 u3
       ·exact FQ.g17 _k34 5 Q0 Q1 n7 Q2 J0 J1 Q8 n5 n2 y4 y6 y9 m5 y3 y5 x2 x9
       ·exact FQ.g17 _k34 7 Q0 Q1 n7 Q2 J0 J1 Q8 n2 y4 y6 y9 m5 y3 y5 x2 x9 u3
       ·exact FQ.g17 _k34 8 Q0 Q1 n7 n8 J0 J1 Q8 n2 ez y4 y6 y9 m5 y5 x2 x9 u3
      ·rcases h.fix with y8|⟨y8,x2,x9⟩
       ·exact False.elim (FQ.f1 _k18 0 m7 y8)
       ·rcases h.cash67 with m2|⟨m2,u1⟩
        ·exact False.elim (FQ.f1 _k18 0 m7 m2)
        ·exact FQ.g17 _k34 9 Q0 Q1 n7 Q2 Q8 uk y4 y6 y9 m5 y0 y3 y5 m7 x4 u1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y3
      rcases h.neg hz with y5|⟨y5,m7⟩
      ·exact FQ.g16 _k29 7 Q0 Q1 Q2 Q8 n5 n2 y4 y6 y9 m5 y3 m9 u4 ve y5
      ·exact FQ.g16 _k29 8 Q0 Q1 Q2 Q8 n5 n2 kz y4 y6 y9 m5 y3 u4 ve m7
   ·rcases splitGap53 h.q.hp (by decide) (7) with y0|y0
    ·exact False.elim (FQ.f6 _k22 0 n8 ez kwz y4 y0)
    ·rcases h.vCases with y3|⟨y3,m3,x3,m9,u5,u4⟩
     ·rcases h.uCases with y5|⟨y5,m7,x4,u2,u6⟩
      ·rcases h.zeros60 with ⟨y8,x2⟩|⟨y8,x2⟩|⟨y8,x2,x9,u3⟩|⟨y8,x2,x9,u3⟩|⟨y8,x2,x9,u3⟩|⟨y8,x2,x9,u3⟩|⟨y8,x2,x9,u3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with m2|m2
        ·exact False.elim (FQ.f2 _k19 0 y5 y8 m2)
        ·exact FQ.g16 _k29 9 Q0 Q1 Q5 n7 Q2 J0 J1 n5 y6 y1 y9 m5 y0 y3 y5 m2
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
        ·rcases step53 r (16) with x0|x0
         ·exact FQ.g16 _k29 10 Q0 Q1 Q5 Q2 h.q.hK n5 n2 y4 y6 y9 m5 y0 y3 y5 x0
         ·exact FQ.g18 _k37 5 Q0 Q1 Q5 n7 Q2 n5 n2 ay y6 y1 y9 m5 y3 y5 x2 m2 x0
        ·rcases step53 w (0) with x0|x0
         ·exact FQ.g16 _k29 11 Q0 Q1 Q5 Q2 h.q.hK n5 n2 y6 y1 y9 m5 y0 y3 y5 x0
         ·exact FQ.g16 _k29 12 Q0 Q1 Q5 n7 n8 J0 J1 n5 n2 ez y4 y6 y9 m5 y5 x0
       ·exact FQ.g17 _k34 10 Q0 Q1 Q5 n7 Q2 J0 J1 n5 n2 y4 y6 y9 m5 y3 y5 x2 x9
       ·exact FQ.g17 _k34 11 Q0 Q1 Q5 n7 Q2 J0 J1 n2 y4 y6 y9 m5 y3 y5 x2 x9 u3
       ·exact FQ.g17 _k34 10 Q0 Q1 Q5 n7 Q2 J0 J1 n5 n2 y4 y6 y9 m5 y3 y5 x2 x9
       ·exact FQ.g17 _k34 12 Q0 Q1 Q5 n7 Q2 J0 J1 n2 y4 y6 y9 m5 y3 y5 x2 x9 u3
       ·exact FQ.g17 _k34 13 Q0 Q1 Q5 n7 n8 J0 J1 n2 ez y4 y6 y9 m5 y5 x2 x9 u3
      ·rcases h.fix with y8|⟨y8,x2,x9⟩
       ·exact False.elim (FQ.f1 _k18 0 m7 y8)
       ·rcases h.cash67 with m2|⟨m2,u1⟩
        ·exact False.elim (FQ.f1 _k18 0 m7 m2)
        ·exact FQ.g17 _k34 14 Q0 Q1 Q5 n7 Q2 uk y4 y6 y9 m5 y0 y3 y5 m7 x4 u1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y3
      rcases h.neg hz with y5|⟨y5,m7⟩
      ·exact FQ.g16 _k29 13 Q0 Q1 Q5 Q2 n5 n2 y4 y6 y9 m5 y3 m9 u4 ve y5
      ·exact FQ.g16 _k29 14 Q0 Q1 Q5 Q2 n5 n2 kz y4 y6 y9 m5 y3 u4 ve m7
   ·exact FQ.g16 _k29 15 Q0 Q1 Q5 n7 Q2 Q8 n5 ut uk ez kz kwz y6 y1 y9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have n7:=h.q.he.2;have n8:=h.q.hv.1;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q4:=h.q.ha;have Q5:=h.q.hX;have Q8:=h.cz;have J0:=h.b0;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6,x5⟩|⟨y4,y6,x5⟩|⟨y4,y6⟩
  ·rcases hf with y1|y1
   ·rcases costs53 mix hp with ⟨y0,m1⟩|⟨y0,m1,m6⟩|⟨y0,m1,m6⟩|⟨y0,m1⟩
    ·exact FQ.g17 _k34 15 Q1 Q5 Q2 J0 J1 Q8 n5 n2 un uv uk cm hg ie y6 y1 m1
    ·exact FQ.g17 _k34 16 Q1 Q5 Q2 J0 J1 Q8 n5 n2 ut uv cm hg ie y6 y1 y0 m6
    ·exact False.elim (FQ.f3 _k20 1 y4 y0)
    ·exact False.elim (FQ.f3 _k20 2 y4 y0)
   ·rcases costs53 mix hp with ⟨y0,m1⟩|⟨y0,m1,m6⟩|⟨y0,m1,m6⟩|⟨y0,m1⟩
    ·exact FQ.g18 _k37 6 Q1 Q5 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av cm hg y4 y6 y1 m1
    ·exact FQ.g18 _k37 7 Q1 Q5 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av cm hg y4 y6 y1 m6
    ·exact False.elim (FQ.f3 _k20 1 y4 y0)
    ·exact False.elim (FQ.f3 _k20 2 y4 y0)
  ·rcases h.far1 hg more y4 with y1|y1
   ·rcases costs53 mix hp with ⟨y0,m1⟩|⟨y0,m1,m6⟩|⟨y0,m1,m6⟩|⟨y0,m1⟩
    ·exact False.elim (FQ.f3 _k20 3 y4 y0)
    ·exact FQ.g17 _k34 17 Q1 Q2 J0 J1 Q8 n5 um ut uv cm ie gr her y4 y6 y1 m6
    ·exact False.elim (FQ.f3 _k20 4 y4 y0)
    ·exact False.elim (FQ.f3 _k20 5 y4 y0)
   ·rcases hf with y0|y0
    ·rcases h.bucket hg with y3|⟨y3,m3⟩|⟨y3,m3⟩|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k18 2 y1 y3)
     ·rcases costs53 mix hp with ⟨y5,m7⟩|⟨y5,m7,x4⟩|⟨y5,m7,x4⟩|⟨y5,m7⟩
      ·exact False.elim (FQ.f3 _k20 3 y4 y5)
      ·exact FQ.g17 _k34 18 Q1 Q5 n7 Q2 J0 J1 Q8 n5 ut uv ie y4 y6 y1 y0 m3 x4
      ·exact False.elim (FQ.f3 _k20 4 y4 y5)
      ·exact False.elim (FQ.f3 _k20 5 y4 y5)
     ·rcases costs53 mix hp with ⟨y5,m7⟩|⟨y5,m7,x4⟩|⟨y5,m7,x4⟩|⟨y5,m7⟩
      ·exact False.elim (FQ.f3 _k20 3 y4 y5)
      ·exact FQ.g17 _k34 19 Q1 Q5 n7 Q2 J0 J1 Q8 n5 ut uv ie y4 y6 y0 y3 m3 x4
      ·exact False.elim (FQ.f3 _k20 4 y4 y5)
      ·exact False.elim (FQ.f3 _k20 5 y4 y5)
     ·rcases costs53 mix hp with ⟨y5,m7⟩|⟨y5,m7,x4⟩|⟨y5,m7,x4⟩|⟨y5,m7⟩
      ·exact False.elim (FQ.f3 _k20 3 y4 y5)
      ·exact FQ.g17 _k34 20 Q1 Q5 Q2 h.q.hv.2 J0 J1 Q8 n5 ut uv ie y4 y6 y0 y3 m3 x4
      ·exact False.elim (FQ.f3 _k20 4 y4 y5)
      ·exact False.elim (FQ.f3 _k20 5 y4 y5)
    ·rcases h.bucket hg with y3|⟨y3,m3⟩|⟨y3,m3⟩|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k18 2 y1 y3)
     ·rcases costs53 mix hp with ⟨y5,m7⟩|⟨y5,m7,x4⟩|⟨y5,m7,x4⟩|⟨y5,m7⟩
      ·exact False.elim (FQ.f3 _k20 3 y4 y5)
      ·exact FQ.g18 _k37 8 Q1 Q5 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av y4 y6 y1 y0 m3 x4
      ·exact False.elim (FQ.f3 _k20 4 y4 y5)
      ·exact False.elim (FQ.f3 _k20 5 y4 y5)
     ·rcases costs53 mix hp with ⟨y5,m7⟩|⟨y5,m7,x4⟩|⟨y5,m7,x4⟩|⟨y5,m7⟩
      ·exact False.elim (FQ.f3 _k20 3 y4 y5)
      ·exact FQ.g18 _k37 9 Q1 Q5 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av y4 y6 y0 y3 m3 x4
      ·exact False.elim (FQ.f3 _k20 4 y4 y5)
      ·exact False.elim (FQ.f3 _k20 5 y4 y5)
     ·rcases costs53 mix hp with ⟨y5,m7⟩|⟨y5,m7,x4⟩|⟨y5,m7,x4⟩|⟨y5,m7⟩
      ·exact False.elim (FQ.f3 _k20 3 y4 y5)
      ·exact FQ.g18 _k37 10 Q1 Q5 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av y4 y6 y0 y3 m3 x4
      ·exact False.elim (FQ.f3 _k20 4 y4 y5)
      ·exact False.elim (FQ.f3 _k20 5 y4 y5)
  ·rcases id hp with y1|⟨y1,y9⟩|y1
   ·exact False.elim (FQ.f3 _k20 6 y4 y1)
   ·rcases costs53 mix hp with ⟨y0,m1⟩|⟨y0,m1,m6⟩|⟨y0,m1,m6⟩|⟨y0,m1⟩
    ·exact False.elim (FQ.f3 _k20 7 y4 y0)
    ·exact False.elim (FQ.f3 _k20 6 y4 m1)
    ·rcases hf with y3|y3
     ·exact FQ.g17 _k34 21 Q5 Q2 J0 J1 Q8 n5 n2 ut uv cm hg ie y4 x5 y9 m6 y3
     ·exact FQ.g18 _k37 11 Q5 n6 Q2 J0 J1 Q8 n5 n2 un av cm hg gr x5 y1 y9 m6 y3
    ·exact False.elim (FQ.f3 _k20 8 y1 y0)
   ·rcases costs53 mix hp with ⟨y0,m1⟩|⟨y0,m1,m6⟩|⟨y0,m1,m6⟩|⟨y0,m1⟩
    ·exact False.elim (FQ.f3 _k20 9 y1 y0)
    ·exact False.elim (FQ.f3 _k20 10 y1 m1)
    ·exact False.elim (FQ.f3 _k20 11 y1 y0)
    ·exact FQ.g18 _k37 12 Q1 Q5 Q2 h.q.hv.2 Q8 n4 ut uv av cm ie gr her hw x5 y1 m1
  ·rcases costs53 mix hp with ⟨y1,y9⟩|⟨y1,y9,m5⟩|⟨y1,y9,m5⟩|⟨y1,y9⟩
   ·exact False.elim (FQ.f3 _k20 12 y4 y1)
   ·exact False.elim (FQ.f3 _k20 13 y4 y9)
   ·exact False.elim (FQ.f3 _k20 14 y4 y1)
   ·exact FQ.g18 _k37 13 Q1 Q5 n7 Q2 Q8 n4 ut uv av cm ie gr her hw y4 x5 y9
  ·rcases costs53 mix hp with ⟨y1,y9⟩|⟨y1,y9,m5⟩|⟨y1,y9,m5⟩|⟨y1,y9⟩
   ·exact False.elim (FQ.f3 _k20 15 y4 y1)
   ·exact False.elim (FQ.f3 _k20 16 y4 y9)
   ·exact False.elim (FQ.f3 _k20 17 y4 y1)
   ·exact FQ.g18 _k37 14 Q1 Q5 n7 Q2 Q8 n4 ut uv av cm ie gr her hw y4 y6 y9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n5:=h.pay.pos;have n6:=h.q.he.1;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q2:=h.q.hi;have Q4:=h.q.ha;have Q8:=h.cz;have J0:=h.b0;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with m0|m0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) m0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with y1|y1
    ·have y0:=y1
     obtain ⟨y3,m3⟩:=mixCell
     exact FQ.g19 _k39 0 Q0 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av hg hk hL hX wax1 y1 y3 m3
    ·rcases nearDiv53 nuq with y0|⟨y0,m1⟩
     ·have y3:=y1
      obtain ⟨y5,m7⟩:=mixCell
      exact FQ.g18 _k37 15 Q0 Q2 n9 J0 J1 Q8 n5 ut uv hg ie hk hL hX wax1 y1 y5 m7
     ·have y3:=y1
      obtain ⟨y5,m7⟩:=mixCell
      exact False.elim (FQ.f2 _k19 1 hg m1 y5)
   ·rcases nu with y1|y1
    ·have y0:=y1
     obtain ⟨y3,m3,x3,m9⟩:=mixCell
     exact FQ.g19 _k39 1 Q0 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av hg hk wax1 wax2 wax3 y1 y3 m9
    ·rcases nearDiv53 nuq with y0|⟨y0,m1⟩
     ·have y3:=y1
      obtain ⟨y5,m7,x4,u2⟩:=mixCell
      exact FQ.g18 _k37 16 Q0 Q2 n9 J0 J1 Q8 n5 ut uv hg ie hk wax1 wax2 wax3 y1 y5 u2
     ·have y3:=y1
      obtain ⟨y5,m7,x4,u2⟩:=mixCell
      exact False.elim (FQ.f2 _k19 2 hg m1 y5)
   ·rcases nu with y1|y1
    ·have y0:=y1
     obtain ⟨y3,m3,x3,m9⟩:=mixCell
     exact FQ.g19 _k39 2 Q0 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av hg hk wax1 wax2 wax3 y1 y3 m9
    ·rcases nearDiv53 nuq with y0|⟨y0,m1⟩
     ·have y3:=y1
      obtain ⟨y5,m7,x4,u2⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (15) with y8|y8
      ·rcases step53 k (9) with m2|m2
       ·exact False.elim (FQ.f8 _k24 1 n8 n9 J0 J1 hk y1 y0 m2)
       ·exact FQ.g18 _k37 17 Q0 h.q.he.2 n9 Q8 n5 um ut hk m0 wax1 wax2 wax3 y1 y0 u2 y8 m2
      ·rcases step53 k (10) with m2|m2
       ·exact FQ.g17 _k34 22 Q0 n8 J0 J1 Q8 n5 um ut ie hk m0 wax1 wax2 wax3 u2 y8 m2
       ·rcases h.vCases with x0|⟨x0,k6,p3,p4,k9,p0⟩
        ·rcases h.fix with x6|⟨x6,p2,k5⟩
         ·exact FQ.g17 _k34 23 Q0 n6 Q2 Q8 n5 ut hk m0 wax1 wax2 wax3 u2 y8 m2 x0 x6
         ·rcases h.cash67 with u0|⟨u0,p5⟩
          ·exact False.elim (FQ.f1 _k18 0 x6 u0)
          ·rcases h.uCases with k3|⟨k3,p9,p6,n0,n1⟩
           ·exact FQ.g17 _k34 24 Q0 n6 Q2 Q8 n5 hk m0 wax1 wax2 wax3 u2 y8 m2 x0 x6 k3
           ·exact FQ.g18 _k37 18 Q0 n6 Q2 Q8 um hk m0 wax1 wax2 wax3 u2 y8 m2 x0 k5 p5 p6
        ·have vr:=hv x0
         exact FQ.g17 _k34 25 Q0 Q2 J0 J1 Q8 n5 n2 ie hk m0 wax1 wax2 wax3 u2 y8 x0 p0
     ·have y3:=y1
      obtain ⟨y5,m7,x4,u2⟩:=mixCell
      exact False.elim (FQ.f2 _k19 3 hg m1 y5)
   ·rcases nu with y1|y1
    ·have y0:=y1
     obtain ⟨y3,m3,x3⟩:=mixCell
     exact FQ.g19 _k39 3 Q0 n6 Q2 Q4 h.q.hs J0 J1 Q8 n5 ut av ur hg hk lmu xmu wax2 y1 x3
    ·have y0:=y1
     obtain ⟨y3,m3,x3⟩:=mixCell
     exact FQ.g17 _k34 26 Q0 n6 Q2 h.q.hs J0 J1 Q8 n5 n2 ur hk rv m0 wax0 wax1 wax2 x3
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y1|y1
   ·rcases nu with y0|y0
    ·exact FQ.g20 _k40 0 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av cm hk hL lmu2 xmu2 m0 y2 y y1 y0
    ·exact FQ.g20 _k40 1 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av cm hk lmu2 xmu2 xmu m0 y2 y y1 y0
   ·rcases nearDiv53 nuq2 with y0|⟨y0,m1⟩
    ·rcases nu with y3|y3
     ·exact FQ.g20 _k40 2 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av cm hs xmu2 lmu xmu m0 y2 y y1 y3
     ·exact FQ.g19 _k39 4 Q2 J0 J1 Q8 n5 n2 ut uv cm ie hk lmu2 xmu2 m0 y2 y y1 y0 y3
    ·rcases nu with y3|y3
     ·exact FQ.g20 _k40 3 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av cm hk lmu xmu m0 y2 y y1 m1 y3
     ·rcases h.bucket hg with y5|⟨y5,m7⟩|⟨y5,m7⟩|⟨y5,m7⟩
      ·exact False.elim (FQ.f1 _k18 2 m0 y5)
      ·exact FQ.g19 _k39 5 n6 Q2 h.q.hs J0 J1 Q8 n5 n2 ur hk rv xmu2 m0 y2 y y0 m1 y3 m7
      ·exact FQ.g19 _k39 6 n6 Q2 h.q.hs J0 J1 Q8 n5 n2 ur hk rv xmu2 y2 y y0 m1 y3 y5 m7
      ·exact FQ.g19 _k39 7 n6 Q2 J0 J1 Q8 n5 n2 ut ur cm hk rv xmu y2 y y1 y0 y3 m7
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n5:=h.pay.pos;have n6:=h.q.he.1;have n7:=h.q.he.2;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q4:=h.q.ha;have Q5:=h.q.hX;have Q8:=h.cz;have J0:=h.b0;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m0|⟨m0,x1⟩|⟨m0,x1⟩|⟨m0,x1⟩
  ·have oneAll:=mainBands73 (by decide) (one m0) (mainY m0) (mainY m0)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (FQ.f8 _k24 2 n8 n9 Q4 J0 J1 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k24 3 n8 n9 Q4 J0 J1 hg hw high.eq wax0)
   ·obtain ⟨y1,y9,m5⟩:=mixCell
    exact FQ.g18 _k37 19 Q0 Q5 n8 Q4 J0 J1 Q8 n5 n2 av hg ie hw high.eq wax0 wax1 wax2 m5
   ·obtain ⟨y1,y9⟩:=mixCell
    rcases step53 r (57) with y0|y0
    ·exact FQ.g18 _k37 20 Q0 Q1 Q5 n8 J0 Q8 n5 n2 un av hg ie la high.eq wax0 wax1 y9 y0
    ·rcases h.vCases with y3|⟨y3,m3,x3,m9,u5,u4⟩
     ·rcases h.uCases with y5|⟨y5,m7,x4,u2,u6⟩
      ·rcases step53 k (35) with y8|y8
       ·exact FQ.g17 _k34 27 Q0 Q1 Q5 n8 J0 J1 Q8 n5 n2 ie m0 wax0 wax1 y9 y0 y5 y8
       ·exact FQ.g17 _k34 28 Q0 Q1 Q5 n6 Q2 Q8 n5 n2 m0 wax0 wax1 y9 y0 y3 y5 y8
      ·exact FQ.g18 _k37 21 Q0 Q1 Q5 n6 Q2 n8 J0 J1 Q8 n5 um hg high.eq wax0 wax1 y9 m7 x4
     ·exact FQ.g18 _k37 22 Q0 Q1 Q5 Q2 J0 J1 Q8 n5 n2 hg ie high.eq wax0 wax1 y9 y3 m3 u4
   ·obtain ⟨y1,y9,m5,m8⟩:=mixCell
    exact FQ.g18 _k37 23 Q0 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av hg high.eq wax0 wax1 wax2 wax3 m8
   ·obtain ⟨y1,y9,m5⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with y0|y0
    ·rcases step53 r (44) with y3|y3
     ·exact False.elim (FQ.f8 _k24 4 n8 n9 Q4 J0 J1 hg high.eq wax0 y3)
     ·exact FQ.g18 _k37 24 Q0 Q1 Q2 n8 J0 Q8 n5 ut av hg la high.eq wax0 wax1 wax2 m5 y0 y3
    ·exact FQ.g18 _k37 25 Q0 Q1 n6 Q2 J0 J1 Q8 n5 ut av ie high.eq m0 wax0 wax1 wax2 m5 y0
   ·obtain ⟨y1,y9,m5,_⟩:=mixCell
    rcases h.mains60 high with ⟨y0,m1⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4,x8⟩|⟨y0,m1,m6,m4,x8⟩
    ·rcases h.cash67 with y3|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k18 0 y0 y3)
     ·exact FQ.g18 _k37 26 Q0 Q5 n6 Q2 Q8 av ie lm high.eq high.w2 m0 wax0 wax1 wax2 m5 m1 m3
    ·rcases splitGap53 h.q.hp (by decide) (21) with y3|y3
     ·rcases step53 r (42) with y5|y5
      ·exact False.elim (FQ.f7 _k23 0 n8 n9 Q4 hg lm high.eq m1 y5)
      ·rcases h.vCases with y8|⟨y8,x2,x9,u3,k0,k2⟩
       ·rcases step53 p (158) with m2|m2
        ·exact False.elim (FQ.f9 _k25 0 n7 n8 n9 high.eq m0 wax0 m1 m4 y3 m2)
        ·rcases step53 k (53) with x0|x0
         ·exact FQ.g18 _k37 27 Q0 Q5 Q8 ut high.eq m0 wax0 wax1 wax2 m5 y0 m6 y3 y5 y8 m2 x0
         ·exact FQ.g18 _k37 28 Q0 Q5 Q2 Q4 Q8 ut m0 wax1 wax2 y1 m5 y0 m4 y3 y5 y8 x0
       ·exact False.elim (FQ.f7 _k23 1 n7 n9 hg high.eq high.w2 y3 y8 x2)
     ·exact FQ.g18 _k37 29 Q0 Q5 Q2 Q8 ut ie high.eq m0 wax0 wax1 wax2 m5 y0 m1 m6 m4 y3
    ·rcases h.vCases with y3|⟨y3,m3,x3,m9,u5,u4⟩
     ·rcases step53 i (0) with y5|y5
      ·rcases step53 k (53) with y8|y8
       ·exact False.elim (FQ.f8 _k24 5 lm high.eq m0 wax0 m1 y3 y5 y8)
       ·exact FQ.g18 _k37 30 Q0 Q5 n7 Q2 Q4 Q8 ut high.eq m0 wax0 wax1 wax2 m5 y0 m4 y3 y8
      ·exact False.elim (FQ.f3 _k20 18 n7 m1 y3 y5)
     ·exact False.elim (FQ.f6 _k22 1 n7 Q2 high.w2 m6 y3 m3)
    ·exact FQ.g18 _k37 31 Q0 Q5 n6 n8 Q8 ut ie lm high.eq m0 wax0 wax1 wax2 m5 y0 m1 m4
    ·exact FQ.g18 _k37 31 Q0 Q5 n6 n8 Q8 ut ie lm high.eq m0 wax0 wax1 wax2 m5 y0 m1 m4
   ·rcases se m0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
     ·rcases h.cash67 with y0|⟨y0,m1⟩
      ·exact False.elim (FQ.f1 _k18 0 y1 y0)
      ·obtain ⟨y3,m3⟩:=mixCell
       exact FQ.g18 _k38 0 Q0 Q1 Q5 n6 Q2 Q8 av ie lm high.eq high.w2 m0 wax0 y7 y9 m1 m3
     ·obtain ⟨y0,m1⟩:=mixCell
      exact FQ.g18 _k38 1 Q0 Q1 Q5 Q2 n8 Q8 ut lm high.eq high.w2 m0 wax0 y7 y1 y9 m8 m1
     ·rcases h.vCases with y0|⟨y0,m1,m6,m4,x8,u8⟩
      ·obtain ⟨y3,m3⟩:=mixCell
       exact FQ.g18 _k38 2 Q0 Q1 Q5 n7 Q4 Q8 ut lm high.eq m0 wax0 y7 y1 y9 m8 y0 m3
      ·exact False.elim (FQ.f6 _k22 1 n7 Q2 high.w2 m5 y0 m1)
     ·obtain ⟨y0,m1⟩:=mixCell
      exact FQ.g18 _k38 3 Q0 Q1 Q5 n6 n8 Q8 ut ie lm high.eq m0 wax0 y7 y1 y9 m8 m1
     ·obtain ⟨y0,m1⟩:=mixCell
      exact FQ.g18 _k38 3 Q0 Q1 Q5 n6 n8 Q8 ut ie lm high.eq m0 wax0 y7 y1 y9 m8 m1
    ·rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
     ·rcases h.cash67 with y0|⟨y0,m1⟩
      ·exact False.elim (FQ.f1 _k18 0 y1 y0)
      ·obtain ⟨y3,m3⟩:=mixCell
       exact FQ.g18 _k38 4 Q0 Q1 Q5 n6 Q2 Q8 av ie lm high.eq high.w2 m0 wax1 ge8 y9 m1 m3
     ·obtain ⟨y0,m1⟩:=mixCell
      exact FQ.g18 _k38 5 Q0 Q1 Q5 Q2 n8 Q8 ut lm high.eq high.w2 m0 wax1 ge8 y1 y9 m8 m1
     ·rcases h.vCases with y0|⟨y0,m1,m6,m4,x8,u8⟩
      ·obtain ⟨y3,m3⟩:=mixCell
       exact FQ.g18 _k38 6 Q0 Q1 Q5 n7 Q4 Q8 ut lm high.eq m0 wax1 ge8 y1 y9 m8 y0 m3
      ·exact False.elim (FQ.f6 _k22 1 n7 Q2 high.w2 m5 y0 m1)
     ·obtain ⟨y0,m1⟩:=mixCell
      exact FQ.g18 _k38 7 Q0 Q1 Q5 n6 n8 Q8 ut ie lm high.eq m0 wax1 ge8 y1 y9 m8 m1
     ·obtain ⟨y0,m1⟩:=mixCell
      exact FQ.g18 _k38 7 Q0 Q1 Q5 n6 n8 Q8 ut ie lm high.eq m0 wax1 ge8 y1 y9 m8 m1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k38 8 Q1 Q5 n6 Q2 J0 J1 Q8 n5 n2 av lm la high.eq high.w2 m0 x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k38 9 Q1 Q5 n6 Q2 J0 J1 Q8 n5 n2 av lm la high.eq high.w2 m0 x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k38 10 Q1 Q5 n6 Q2 J0 J1 Q8 n5 n2 av lm la high.eq high.w2 m0 x1 y y2
theorem payCase72x64x288r9:MixRules62 .skip 64 ⟨40000003000,40000003000,-24517687453,1880243640,23138535163,-25018778403,-5433454893,0,2127584560,13646367242,907952829,10733784433,-9913761565,10,365224648,416612178,800336294⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have n7:=h.q.he.2;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q3:=h.q.hr;have Q4:=h.q.ha;have Q5:=h.q.hX;have Q6:=h.oddLimit;have Q7:=h.limit;have Q8:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y6,x5,u7⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩
  ·exact FQ.g17 _k34 29 Q0 Q2 Q8 n5 n2 Q6 un ue yn ezr erz y4 y6 x5 u7
  ·rcases h.noGPay with y1|⟨y1,y9⟩|y1
   ·exact FQ.g16 _k29 16 Q0 Q1 Q5 n6 n8 Q8 n5 n2 ut ez erz az y4 y6 y1
   ·exact FQ.g16 _k29 17 Q0 Q1 Q5 n6 n8 Q4 Q8 n4 av ez ezr erz y4 y6 y9
   ·rcases h.zeros60 with ⟨y0,m1⟩|⟨y0,m1⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩
    ·exact FQ.g16 _k29 18 Q0 Q1 Q5 n6 n8 n9 Q4 Q8 av erz az y4 y6 y1 m1
    ·exact FQ.g16 _k29 19 Q0 Q1 Q5 n7 n8 Q8 Q7 n2 ut ez ezr y4 y6 y1 m1
    ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,m3⟩|y3|y3|y3
     ·exact False.elim (FQ.f1 _k18 1 y0 y3)
     ·exact False.elim (FQ.f3 _k20 0 m1 y3)
     ·exact FQ.g16 _k29 20 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 n2 ut erz y4 y6 m4 y3
     ·rcases step53 a (23) with y5|y5
      ·rcases step53 r (10) with y8|y8
       ·exact FQ.g16 _k29 21 Q0 Q1 Q5 n6 n8 Q8 Q7 n2 ut erz y4 y6 y1 y3 y8
       ·exact FQ.g16 _k29 22 Q0 Q1 Q5 n6 n8 Q8 n2 n4 ut erz y4 y6 y3 y5 y8
      ·exact FQ.g16 _k29 23 Q0 Q1 Q5 n6 n8 Q8 Q7 n2 n4 ut ez erz y4 y6 y5
     ·exact FQ.g16 _k29 24 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 Q7 n2 ut erz y4 y6 m3
     ·exact FQ.g16 _k29 25 Q0 Q1 Q5 n6 n8 Q3 Q4 Q8 n2 ut erz y4 y6 m6 y3
     ·exact FQ.g16 _k29 26 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 Q7 n2 ut erz y4 y6 y3
     ·exact FQ.g16 _k29 27 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 Q7 n2 ut erz y4 y6 y3
    ·rcases h.alignedZero73 y0 m1 with ⟨y3,alignedPay⟩|⟨⟨y3,m3⟩,alignedPay⟩|⟨y3,alignedPay⟩|⟨y3,alignedPay⟩|⟨y3,alignedPay⟩
     ·rcases alignedPay with y5|y5
      ·exact FQ.g16 _k29 28 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 n2 ut erz y4 y6 y3 y5
      ·exact FQ.g16 _k29 29 Q0 Q1 Q5 n6 Q2 n8 Q8 Q7 n2 ut erz y4 y6 m4 y5
     ·exact FQ.g16 _k29 30 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 Q7 n2 ut erz y4 y6 m3
     ·exact FQ.g16 _k29 31 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 n2 ut erz y4 y6 m4 y3
     ·exact FQ.g16 _k30 0 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 Q7 n2 ut erz y4 y6 y3
     ·exact FQ.g16 _k30 1 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 Q7 n2 ut erz y4 y6 y3
    ·exact FQ.g17 _k34 30 Q0 Q1 Q5 n8 Q8 n2 Q6 re ut ue yn erz y4 y6 m6 m4
    ·rcases h.neg hz with y3|⟨y3,m3⟩
     ·rcases h.vCases with y5|⟨y5,m7,x4,u2,u6,u9⟩
      ·rcases h.alignedZero73 y0 m1 with ⟨y8,alignedPay⟩|⟨⟨y8,x2⟩,alignedPay⟩|⟨y8,alignedPay⟩|⟨y8,alignedPay⟩|⟨y8,alignedPay⟩
       ·rcases alignedPay with m2|m2
        ·exact FQ.g16 _k29 28 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 n2 ut erz y4 y6 y8 m2
        ·exact FQ.g16 _k30 2 Q0 Q1 Q5 n6 Q2 n8 Q8 Q7 n2 ut erz y4 y6 m4 m2
       ·exact FQ.g16 _k29 30 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 Q7 n2 ut erz y4 y6 x2
       ·exact FQ.g16 _k30 3 Q0 Q1 Q5 Q3 Q8 n2 ut ue erz hz.hw y4 y6 m4 y5 y8
       ·exact FQ.g16 _k30 4 Q0 Q1 Q5 Q3 Q8 Q7 n2 ut ue erz hz.hw y4 y6 y5 y8
       ·exact FQ.g16 _k30 5 Q0 Q1 Q5 Q3 Q8 Q7 n2 ut ue erz hz.hw y4 y6 y5 y8
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
       exact FQ.g16 _k30 6 Q0 Q1 Q5 Q2 Q8 n2 y4 y6 m4 y3 y5 m7 u9 ve vr
     ·rcases h.zero67 with y5|y5|y5|⟨y5,m7⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k18 1 y0 y5)
      ·exact False.elim (FQ.f3 _k20 0 m1 y5)
      ·exact FQ.g16 _k30 7 Q0 Q1 Q5 n6 Q2 Q3 Q8 Q7 n2 un ezr y4 y6 y3 y5
      ·exact FQ.g16 _k30 8 Q0 Q1 Q5 n6 Q2 Q3 Q8 Q7 n2 un ezr y4 y6 y3 m7
      ·exact FQ.g16 _k30 9 Q0 Q1 Q5 n6 Q2 Q3 Q4 Q8 n2 un ezr y4 y6 y3 y5
      ·exact FQ.g16 _k30 10 Q0 Q1 Q5 n6 Q2 Q3 Q8 Q7 n2 un ezr y4 y6 y3 y5
      ·exact FQ.g16 _k30 11 Q0 Q1 Q5 n6 Q2 Q3 Q8 Q7 n2 un ezr y4 y6 y3 y5
    ·rcases h.alignedZero73 y0 m1 with ⟨y3,alignedPay⟩|⟨⟨y3,m3⟩,alignedPay⟩|⟨y3,alignedPay⟩|⟨y3,alignedPay⟩|⟨y3,alignedPay⟩
     ·rcases alignedPay with y5|y5
      ·exact FQ.g16 _k29 28 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 n2 ut erz y4 y6 y3 y5
      ·exact FQ.g17 _k34 31 Q0 Q1 Q5 n6 n8 Q8 Q7 n2 Q6 ut ay erz y4 y6 m4 y5
     ·exact FQ.g16 _k29 30 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 Q7 n2 ut erz y4 y6 m3
     ·exact FQ.g16 _k30 12 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 n2 ut erz y4 y6 m4 y3
     ·exact FQ.g16 _k30 0 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 Q7 n2 ut erz y4 y6 y3
     ·exact FQ.g16 _k30 1 Q0 Q1 Q5 n6 Q2 n8 Q3 Q8 Q7 n2 ut erz y4 y6 y3
  ·rcases h.noGPay with y1|⟨y1,y9⟩|y1
   ·exact False.elim (FQ.f8 _k24 6 n6 n8 n9 h.b0 h.so az hz.hw y4 y1)
   ·exact FQ.g16 _k30 13 Q0 Q1 Q5 n6 n8 Q4 Q8 n4 av ez ezr erz y4 y6 y9
   ·rcases h.zeros60 with ⟨y0,m1⟩|⟨y0,m1⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩
    ·exact FQ.g16 _k30 14 Q0 Q1 Q5 n6 n8 n9 Q4 Q8 av erz az y4 y6 y1 m1
    ·exact FQ.g16 _k30 15 Q0 Q1 Q5 n7 n8 Q8 Q7 n2 ut ez ezr y4 y6 y1 m1
    ·exact FQ.g16 _k30 16 Q0 Q1 Q5 n6 n8 n9 Q8 Q7 n2 ut erz y4 y6 y1 m4
    ·exact FQ.g16 _k30 17 Q0 Q1 Q5 n7 Q2 n8 Q8 Q7 n2 un ezr y4 y6 y1 m4
    ·exact FQ.g17 _k35 0 Q0 Q1 Q5 n8 Q8 n2 Q6 ut ue yn ezr erz y4 y6 m6 m4
    ·exact FQ.g16 _k30 18 Q0 Q1 Q5 n7 Q2 Q8 Q7 n2 ut ez ezr y4 y6 y1 m4
    ·exact FQ.g16 _k30 19 Q0 Q1 Q5 n7 Q2 Q8 Q7 n2 ut ez ezr y4 y6 y1 m4
  ·rcases h.noGPay with y1|⟨y1,y9⟩|y1
   ·exact False.elim (FQ.f8 _k24 0 n6 n8 n9 h.b0 h.so az hz.hw y4 y1)
   ·exact FQ.g16 _k30 20 Q0 Q1 Q5 n6 n8 Q3 Q8 n4 av ez ezr erz y4 y6 y9
   ·rcases h.zeros60 with ⟨y0,m1⟩|⟨y0,m1⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩
    ·exact FQ.g16 _k30 21 Q0 Q1 Q5 n6 n8 n9 Q4 Q8 av erz az y4 y6 y1 m1
    ·exact FQ.g16 _k30 22 Q0 Q1 Q5 n7 n8 Q8 Q7 n2 ut ez ezr y4 y6 y1 m1
    ·exact FQ.g16 _k30 23 Q0 Q1 Q5 n6 n8 n9 Q8 Q7 n2 ut erz y4 y6 y1 m4
    ·exact FQ.g16 _k30 24 Q0 Q1 Q5 n7 Q2 n8 Q8 Q7 n2 un ezr y4 y6 y1 m4
    ·exact FQ.g17 _k35 1 Q0 Q1 Q5 n8 Q8 n2 Q6 re ut ue yn erz y4 y6 m6 m4
    ·exact FQ.g16 _k30 25 Q0 Q1 Q5 n7 Q2 Q8 Q7 n2 ut ez ezr y4 y6 y1 m4
    ·exact FQ.g16 _k30 26 Q0 Q1 Q5 n7 Q2 Q8 Q7 n2 ut ez ezr y4 y6 y1 m4
  ·exact FQ.g15 _k28 0 Q0 Q1 Q5 n7 Q2 Q8 n5 n2 ut ez kz kwz y4 y6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n7:=h.q.he.2;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q5:=h.q.hX;have Q8:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6,x5⟩|⟨y4,y6,x5⟩|⟨y4,y6⟩
  ·rcases hf with y1|y1
   ·rcases splitGap53 h.q.hp (by decide) (63) with y0|y0
    ·rcases step53 p (2509) with y3|y3
     ·rcases splitMultiple53 hb0 (by decide) (-49) with y5|y5
      ·exact False.elim (FQ.f8 _k24 7 n7 n8 n9 h.q.ha h.q.hK n4 y0 y3 y5)
      ·exact FQ.g17 _k35 2 Q1 Q5 n7 h.q.ha Q8 n2 n4 un uk cm hg ie y6 y1 y0 y5
     ·rcases step53 w (-646) with y5|y5
      ·rcases splitMultiple53 hb0 (by decide) (-49) with y8|y8
       ·exact FQ.g16 _k30 27 Q1 Q5 n7 n8 h.q.hK Q8 ut uk cm ie lf y6 y1 y0 y8
       ·exact FQ.g16 _k30 28 Q1 Q5 n7 n8 Q8 um ut cm hg ie lf y6 y1 y5 y8
      ·rcases splitMultiple53 hb0 (by decide) (-49) with y8|y8
       ·exact False.elim (FQ.f6 _k22 2 n7 n8 n9 h.q.hK y0 y5 y8)
       ·exact FQ.g16 _k30 29 Q1 Q5 n7 Q8 n2 ut uk cm hg ie y6 y1 y0 y3 y8
    ·exact FQ.g17 _k35 3 Q1 Q5 n7 Q2 n9 Q8 n2 n4 un av uk cm lf y6 y1 y0
   ·exact FQ.g17 _k35 4 Q1 Q5 n7 Q2 n8 h.q.ha h.b0 h.so Q8 n5 n2 av cm hg y4 y6 y1
  ·rcases h.far1 hg more y4 with y1|y1
   ·rcases hf with y0|y0
    ·exact FQ.g16 _k30 30 Q1 n7 Q2 n9 h.b0 h.so Q8 n5 n2 ut cm hg y4 y6 y1 y0
    ·exact FQ.g17 _k35 5 Q1 n7 Q2 n8 h.q.ha h.b0 h.so Q8 n5 n2 av cm hg y4 y6 y1 y0
   ·exact FQ.g16 _k30 31 Q1 Q5 n7 Q2 n9 h.b0 h.so Q8 n5 n2 ut cm gr y4 y6 y1
  ·exact FQ.g16 _k31 0 Q1 Q5 n7 Q2 h.b0 h.so Q8 n5 n2 ut cm ie gr her y4 x5
  ·exact FQ.g17 _k35 6 Q1 Q5 n7 Q2 n9 Q8 n2 n4 ut av cm gr her hw y4 x5
  ·exact FQ.g17 _k35 7 Q1 Q5 n7 Q2 n9 Q8 n2 n4 ut av cm gr her hw y4 y6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n5:=h.pay.pos;have n7:=h.q.he.2;have n8:=h.q.hv.1;have Q0:=h.q.hc;have Q2:=h.q.hi;have Q8:=h.cz;have J0:=h.b0;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m0|m0
  ·specialize eqn m0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with y1|y1
    ·exact FQ.g18 _k38 11 Q0 n7 Q2 n8 h.q.ha J0 J1 Q8 n5 n2 av hg hs hL hX wax0 wax1 y1
    ·exact FQ.g17 _k35 8 Q0 n7 Q2 h.q.hv.2 J0 J1 Q8 n5 n2 ut hg hs hL hX wax0 wax1 y1
   ·rcases nu with y1|y1
    ·exact FQ.g18 _k38 12 Q0 n7 Q2 n8 h.q.ha J0 J1 Q8 n5 n2 av hg hs wax0 wax1 wax2 wax3 y1
    ·exact FQ.g17 _k35 9 Q0 n7 Q2 h.q.hv.2 J0 J1 Q8 n5 n2 ut hg hs wax0 wax1 wax2 wax3 y1
   ·rcases nu with y1|y1
    ·exact FQ.g18 _k38 13 Q0 n7 Q2 n8 h.q.ha J0 J1 Q8 n5 n2 av hg hs wax0 wax1 wax2 wax3 y1
    ·exact FQ.g17 _k35 10 Q0 n7 Q2 h.q.hv.2 J0 J1 Q8 n5 n2 ut hg hs wax0 wax1 wax2 wax3 y1
   ·exact FQ.g16 _k31 1 Q0 Q2 J0 J1 Q8 n5 n2 ut ur ue hs rv m0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with y1|y1
   ·exact FQ.g18 _k38 14 n7 Q2 n8 h.q.ha J0 J1 Q8 n5 n2 av cm hs hX lmu xmu m0 y y1
   ·exact FQ.g17 _k35 11 n7 Q2 J0 J1 Q8 n5 n2 ut ue cm hs rv lmu xmu m0 y y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have n7:=h.q.he.2;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q4:=h.q.ha;have Q5:=h.q.hX;have Q8:=h.cz;have J0:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m0|⟨m0,x1⟩|⟨m0,x1⟩|⟨m0,x1⟩
  ·have extra:=mainY m0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one m0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k24 2 n8 n9 Q4 J0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k24 3 n8 n9 Q4 J0 h.so hg hw high.eq wax0)
   ·exact FQ.g17 _k35 12 Q0 Q5 n7 n8 J0 Q8 n5 n2 ut av hg la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (28) with y1|y1
    ·exact FQ.g17 _k35 13 Q0 Q1 Q5 n7 n8 Q4 J0 Q8 n5 n2 av hg la high.eq wax0 wax1 y1
    ·exact FQ.g17 _k35 14 Q0 Q1 Q5 n7 Q2 J0 Q8 n5 n2 ut av hg la high.eq wax0 wax1 y1
   ·exact FQ.g17 _k35 15 Q0 n7 Q2 n8 J0 Q8 n5 n2 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·exact FQ.g17 _k35 16 Q0 Q1 n7 Q2 n8 J0 Q8 n5 n2 ut av hg la high.eq wax0 wax1 wax2
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se m0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
     ·exact FQ.g17 _k35 17 Q0 Q1 Q5 n8 n9 Q8 n4 av ie lm high.eq high.w2 m0 wax0 y7 y9
     ·rcases splitGap53 h.q.hp (by decide) (20) with y0|y0
      ·exact False.elim (FQ.f6 _k22 3 n7 n8 n9 Q4 hg lm y0)
      ·rcases h.vCases with y3|⟨y3,m3,x3,m9,u5,u4⟩
       ·rcases step53 r (42) with y5|y5
        ·exact False.elim (FQ.f5 _k21 0 Q4 hg high.eq y9 y0 y5)
        ·rcases step53 k (69) with y8|y8
         ·rcases step53 p (478) with m2|m2
          ·exact False.elim (FQ.f9 _k25 1 n7 n8 n9 high.eq m0 wax0 y9 m8 y8 m2)
          ·exact FQ.g17 _k35 18 Q0 Q1 Q5 Q8 n2 ut high.eq m0 wax0 y7 y9 m5 y3 y5 y8 m2
         ·rcases step53 p (514) with m2|m2
          ·exact FQ.g17 _k35 19 Q0 Q1 Q5 n7 Q8 n2 ut high.eq m0 wax0 y7 m5 m8 y3 y8 m2
          ·exact FQ.g17 _k35 20 Q0 Q1 Q5 n7 Q2 Q4 Q8 n2 ut m0 y7 m5 y3 y5 y8 m2
       ·exact FQ.g17 _k35 21 Q0 Q1 Q5 n7 Q2 Q8 n2 high.eq high.w2 m0 wax0 y7 m8 y3 m3 u4
     ·rcases h.vCases with y0|⟨y0,m1,m6,m4,x8,u8⟩
      ·rcases h.highCash64 high with ⟨y3,m3⟩|y3|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩
       ·exact False.elim (FQ.f1 _k18 1 y1 y3)
       ·rcases step53 k (69) with y5|y5
        ·exact False.elim (FQ.f8 _k24 8 n7 lm high.eq m0 wax0 y9 y0 y5)
        ·rcases step53 r (43) with y8|y8
         ·rcases step53 p (514) with m2|m2
          ·exact False.elim (FQ.f9 _k25 2 n7 hg high.eq eq7 m5 m8 y0 y5 y8 m2)
          ·exact FQ.g17 _k35 22 Q0 Q1 Q5 n7 Q2 Q4 Q8 n2 ut hg high.eq eq7 y7 y0 y5 m2
         ·exact False.elim (FQ.f7 _k23 2 n7 Q2 high.eq m0 m5 y0 y3 y8)
       ·exact FQ.g17 _k35 23 Q0 Q1 Q5 Q2 Q8 n2 ut high.eq m0 wax0 y7 y9 y0 m3 x3 m9
       ·rcases splitGap53 h.q.hp (by decide) (21) with y5|y5
        ·exact False.elim (FQ.f6 _k22 4 n7 hg lm y9 y0 m3 y5)
        ·rcases step53 p (472) with y8|y8
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m2|m2
          ·exact False.elim (FQ.f10 _k26 0 ay high.eq high.w5 m0 wax0 y9 y0 m9 y5 y8 m2)
          ·rcases step53 k (69) with x0|x0
           ·exact False.elim (FQ.f7 _k23 3 n7 high.w5 m0 wax0 y9 y0 y5 x0)
           ·exact FQ.g17 _k35 24 Q0 Q1 Q5 n7 Q2 Q8 n2 ut high.eq high.w5 m0 eq7 y7 y0 m9 x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m2|m2
          ·exact FQ.g18 _k38 15 Q0 Q1 Q5 Q2 Q8 n2 ut ay high.eq m0 wax0 y7 y9 y0 m9 y5 m2
          ·rcases step53 k (69) with x0|x0
           ·exact False.elim (FQ.f7 _k23 3 n7 high.w5 m0 wax0 y9 y0 y5 x0)
           ·exact FQ.g17 _k35 25 Q0 Q1 Q5 n7 Q2 Q8 n2 ut high.eq m0 eq7 y7 y0 m9 y8 x0
      ·exact False.elim (FQ.f6 _k22 1 n7 Q2 high.w2 m5 y0 m1)
     ·exact FQ.g17 _k35 26 Q0 Q1 Q5 n6 n8 Q8 n2 ut ie lm high.eq m0 wax0 y7 y9 m8
     ·exact FQ.g17 _k35 26 Q0 Q1 Q5 n6 n8 Q8 n2 ut ie lm high.eq m0 wax0 y7 y9 m8
    ·rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
     ·exact FQ.g17 _k35 27 Q0 Q1 Q5 n8 n9 Q8 n4 av ie lm high.eq high.w2 m0 wax1 ge8 y9
     ·exact FQ.g17 _k35 28 Q0 Q1 Q5 n7 n8 Q4 Q8 n2 ut high.eq high.w2 m0 wax1 ge8 m5 m8
     ·exact FQ.g17 _k35 29 Q0 Q1 Q5 n7 Q2 Q8 n2 ut uv high.eq high.w2 high.w5 m0 wax1 ge8 m8
     ·exact FQ.g17 _k35 30 Q0 Q1 Q5 n6 n8 Q8 n2 ut ie lm high.eq m0 wax1 ge8 y9 m8
     ·exact FQ.g17 _k35 30 Q0 Q1 Q5 n6 n8 Q8 n2 ut ie lm high.eq m0 wax1 ge8 y9 m8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with y1|⟨y1,y9,m5,m8,x7,k1⟩
   ·rcases hb2 m0 with y0|⟨y0,m1⟩|y0
    ·exact FQ.g17 _k35 31 Q1 Q5 n7 Q2 n8 Q4 J0 Q8 n5 n2 ut la high.eq m0 x1 y y0
    ·exact FQ.g17 _k36 0 Q5 n7 Q2 n8 Q4 J0 Q8 n5 n2 ut la high.eq m0 x1 y y0 m1
    ·rcases h.mains60 high with ⟨y3,m3⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9⟩|⟨y3,m3,x3,m9,u5⟩|⟨y3,m3,x3,m9,u5⟩
     ·linarith only[Q1,Q5,Q8,n5,n4,av,ie,lm,high.eq,high.w2,m0,x1,y,y1,y0,m3]
     ·exact FQ.g18 _k38 16 Q1 Q5 n7 n8 Q8 n2 ut yn ya high.eq high.w2 m0 x1 y y0 x3 m9
     ·exact FQ.g17 _k36 1 Q1 Q5 n7 Q2 Q8 n2 ut lm high.eq high.w5 m0 x1 y y1 y0 m9
     ·exact FQ.g17 _k36 2 Q1 Q5 n6 n8 Q8 n2 ut ie lm high.eq m0 x1 y y0 m3 m9
     ·exact FQ.g17 _k36 2 Q1 Q5 n6 n8 Q8 n2 ut ie lm high.eq m0 x1 y y0 m3 m9
   ·rcases hb2 m0 with y0|⟨y0,m1⟩|y0
    ·exact FQ.g17 _k36 3 Q1 Q5 n7 Q2 J0 h.so Q8 n5 n2 high.eq m0 x1 y y1 y9 k1 y0
    ·exact FQ.g17 _k36 4 Q5 n7 Q2 J0 h.so Q8 n5 n2 high.eq m0 x1 y y1 y9 k1 y0 m1
    ·exact FQ.g17 _k36 5 Q1 Q5 n7 n9 Q8 n2 n4 high.eq high.w2 m0 x1 y y1 y9 k1 y0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m0 with y1|⟨y1,y9,m5⟩|y1
   ·exact FQ.g17 _k36 6 Q1 Q5 n7 Q2 n8 J0 Q8 n5 n2 ut av la high.eq m0 x1 y y1
   ·rcases splitGap53 h.q.hp (by decide) (63) with y0|y0
    ·exact False.elim (FQ.f6 _k22 5 n7 n8 n9 Q4 lm m0 y0)
    ·exact FQ.g17 _k36 7 Q2 J0 Q8 n5 n2 ut av lm la high.w2 m0 x1 y y1 y9 m5 y0
   ·exact FQ.g17 _k36 8 Q1 Q5 n7 n8 n9 Q8 n2 n4 ut lm high.eq high.w2 m0 x1 y y1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k36 9 Q1 Q5 n7 Q2 J0 Q8 n5 n2 un av cm lm la high.eq high.w2 x1 y
theorem payCase72x64x48r1:Rules53 .g 64 ⟨5363929265,4681386669,-4504313605,1623270798,2062961360,-1339835878,-1013427609,0,77711688,120,0,200,-1081771049,10,98795781,2807386,75351774⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y6,x5,u7⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩
  ·exact FQ.g14 _k27 0 h.q.hc h.q.hi h.q.hr h.q.hs h.so h.cz re un ut ezr y4 y6 x5 u7
  ·exact FQ.g14 _k27 1 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut ezr erz hz.hw y4 y6
  ·exact FQ.g14 _k27 2 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut ezr erz hz.hw y4 y6
  ·exact FQ.g14 _k27 3 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut ur erz hz.hw y4 y6
  ·exact FQ.g14 _k27 4 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz ut uk ez kz kwz y4 y6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.q.he.2;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q4:=h.q.ha;have Q5:=h.q.hX;have Q8:=h.cz;have J0:=h.b0;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6,x5⟩|⟨y4,y6,x5⟩|⟨y4,y6⟩
  ·rcases hf with y1|y1
   ·exact FQ.g15 _k28 1 Q1 Q5 n7 Q2 n9 h.q.hK h.bi J1 Q8 ut uv cm hg y6 y1
   ·exact FQ.g16 _k31 2 Q1 Q5 n7 Q2 n8 Q4 J0 J1 Q8 ut av cm hg y4 y6 y1
  ·rcases h.far1 hg more y4 with y1|y1
   ·rcases hf with y0|y0
    ·exact FQ.g15 _k28 2 Q1 n7 Q2 J0 J1 Q8 um ut uv cm hg y4 y6 y1 y0
    ·rcases step53 r (70) with y3|y3
     ·rcases splitGap53 h.q.hp (by decide) (34) with y5|y5
      ·exact False.elim (FQ.f9 _k25 3 n7 n8 n9 Q4 J0 J1 hg y4 y0 y5)
      ·exact False.elim (FQ.f9 _k25 4 n8 Q4 J0 J1 hg ie y4 y0 y3 y5)
     ·rcases h.bucket hg with y5|⟨y5,m7⟩|⟨y5,m7⟩|⟨y5,m7⟩
      ·rcases h.vCases with y8|⟨y8,x2,x9,u3,k0,k2⟩
       ·rcases h.uCases with m2|⟨m2,u1,k4,k7,k8⟩
        ·exact FQ.g15 _k28 3 h.q.hc Q1 n7 Q2 J0 J1 Q8 h.pay.pole.1 y4 y6 y1 y3 y5 y8 m2
        ·exact FQ.g16 _k31 3 h.q.hc Q1 n7 Q2 n8 J0 J1 Q8 um hg y4 y6 y1 y0 u1 k4
       ·exact FQ.g16 _k31 4 h.q.hc Q1 n7 Q2 J0 J1 Q8 h.pay.pole.1 hg y4 y6 y1 y0 y8 x2 k2
      ·exact FQ.g16 _k31 5 Q1 n7 Q2 n8 Q4 J0 J1 Q8 ut av y4 y6 y1 y0 y5 m7
      ·exact FQ.g16 _k31 6 Q1 n7 Q2 n8 Q4 J0 J1 Q8 ut av y4 y6 y1 y0 y5 m7
      ·exact FQ.g16 _k31 7 Q1 n7 Q2 n8 Q4 J0 J1 Q8 ut av y4 y6 y1 y0 y5 m7
   ·exact FQ.g15 _k28 4 Q1 Q5 n7 Q2 J0 J1 Q8 um ut uv cm gr y4 y6 y1
  ·rcases id hp with y1|⟨y1,y9⟩|y1
   ·exact False.elim (FQ.f3 _k20 6 y4 y1)
   ·exact FQ.g15 _k28 5 Q5 n7 Q2 J0 J1 Q8 ut uv cm ef gr her y4 x5 y9
   ·exact FQ.g15 _k28 6 Q1 Q5 n7 Q2 h.bi Q8 un ut uv cm gr her hw x5 y1
  ·exact FQ.g15 _k28 7 Q1 Q5 n7 Q2 n9 h.bi Q8 ut uv cm gr her hw y4 x5
  ·exact FQ.g15 _k28 8 Q1 Q5 n7 Q2 n9 h.bi Q8 ut uv cm gr her hw y4 y6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.q.he.2;have n8:=h.q.hv.1;have Q0:=h.q.hc;have Q2:=h.q.hi;have Q8:=h.cz;have J0:=h.b0;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m0|m0
  ·specialize eqn m0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with y1|y1
    ·exact FQ.g17 _k36 10 Q0 n7 Q2 n8 h.q.ha J0 J1 Q8 ut av hg hk hL hX wax0 wax1 y1
    ·exact FQ.g16 _k31 8 Q0 n7 Q2 J0 J1 Q8 um ut uv hg hk hL hX wax0 wax1 y1
   ·rcases nu with y1|y1
    ·exact FQ.g17 _k36 11 Q0 n7 Q2 n8 h.q.ha J0 J1 Q8 ut av hg hk wax0 wax1 wax2 wax3 y1
    ·exact FQ.g16 _k31 9 Q0 n7 Q2 J0 J1 Q8 um ut uv hg hk wax0 wax1 wax2 wax3 y1
   ·rcases nu with y1|y1
    ·exact FQ.g17 _k36 12 Q0 n7 Q2 n8 h.q.ha J0 J1 Q8 ut av hg hk wax0 wax1 wax2 wax3 y1
    ·exact FQ.g16 _k31 10 Q0 n7 Q2 J0 J1 Q8 um ut uv hg hk wax0 wax1 wax2 wax3 y1
   ·exact FQ.g15 _k28 9 Q0 Q2 J0 J1 Q8 re ut ur ue hk rv m0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with y1|y1
   ·exact FQ.g17 _k36 13 n7 Q2 n8 h.q.ha J0 J1 Q8 ut av cm hk hL hX lmu m0 y y1
   ·exact FQ.g16 _k31 11 n7 Q2 J0 J1 Q8 ut uv ue cm hk rv lmu xmu m0 y y1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n6:=h.q.he.1;have n7:=h.q.he.2;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q4:=h.q.ha;have Q5:=h.q.hX;have Q8:=h.cz;have Q9:=h.bi;have J0:=h.b0;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m0|⟨m0,x1⟩|⟨m0,x1⟩|⟨m0,x1⟩
  ·specialize one m0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k24 2 n8 n9 Q4 J0 J1 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k24 3 n8 n9 Q4 J0 J1 hg hw high.eq wax0)
   ·exact FQ.g16 _k31 12 Q0 Q5 n7 n8 J0 J1 Q8 ut av hg la hw high.eq wax0 wax1 wax2
   ·rcases h.uCases with y1|⟨y1,y9,m5,m8,x7⟩
    ·rcases splitGap53 h.q.hp (by decide) (28) with y0|y0
     ·exact FQ.g16 _k31 13 Q0 Q1 Q5 n7 n8 Q4 J0 Q8 n2 hg la high.eq wax0 wax1 y1 y0
     ·exact FQ.g16 _k31 14 Q0 Q1 Q5 Q2 J0 J1 Q8 n2 un uv av high.eq m0 wax0 wax1 y0
    ·exact FQ.g16 _k31 15 Q0 Q1 Q5 n7 Q2 n8 J0 J1 Q8 um hg high.eq wax0 wax1 y9 m5
   ·exact FQ.g16 _k31 16 Q0 n7 Q2 n8 J0 J1 Q8 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases h.uCases with y1|⟨y1,y9,m5,m8,x7⟩
    ·rcases step53 w (83) with y0|y0
     ·exact FQ.g16 _k31 17 Q0 Q1 n7 Q2 n8 J0 Q8 n2 hg la high.eq wax0 wax1 wax2 y1 y0
     ·exact FQ.g15 _k28 10 Q0 Q1 n7 n8 n9 J0 J1 Q8 n2 m0 wax0 wax1 wax2 y1 y0
    ·exact FQ.g16 _k31 18 Q0 Q1 n7 Q2 n8 J0 J1 Q8 um hg high.eq wax0 wax1 wax2 y9 m5
   ·rcases h.vCases with y1|⟨y1,y9,m5,m8,x7,k1⟩
    ·rcases h.mains60 high with ⟨y0,m1⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4,x8⟩|⟨y0,m1,m6,m4,x8⟩
     ·rcases splitGap53 h.modT (by decide) (0) with y3|y3
      ·rcases splitGap53 h.q.hp (by decide) (21) with y5|y5
       ·exact False.elim (FQ.f8 _k24 9 n7 n8 n9 av hg lm y0 y3 y5)
       ·rcases step53 k (53) with y8|y8
        ·exact FQ.g15 _k28 11 Q0 Q5 n8 Q9 Q8 um ie high.w5 m0 wax0 wax1 wax2 y0 y5 y8
        ·exact FQ.g15 _k28 12 Q0 Q5 n7 Q2 Q9 Q8 um m0 wax0 wax1 wax2 y1 y0 y5 y8
      ·rcases h.cash67 with y5|⟨y5,m7⟩
       ·exact False.elim (FQ.f1 _k18 0 y0 y5)
       ·rcases step53 k (53) with y8|y8
        ·rcases step53 e (0) with m2|m2
         ·exact False.elim (FQ.f8 _k24 10 n8 ie lm high.eq m0 wax0 y8 m2)
         ·rcases step53 r (42) with x0|x0
          ·exact False.elim (FQ.f6 _k22 6 n8 n9 Q4 hg ie lm x0)
          ·exact FQ.g16 _k31 19 Q0 Q5 Q9 Q8 av lm high.eq m0 wax0 wax1 wax2 y1 y3 y8 m2 x0
        ·exact FQ.g16 _k31 20 Q0 Q5 n7 Q2 Q9 Q8 un av high.eq m0 wax0 wax1 wax2 y1 y3 y8
     ·rcases step53 k (53) with y3|y3
      ·rcases step53 r (42) with y5|y5
       ·exact False.elim (FQ.f7 _k23 0 n8 n9 Q4 hg lm high.eq m1 y5)
       ·exact FQ.g16 _k31 21 Q0 Q5 Q9 Q8 ut high.eq m0 wax0 wax1 wax2 y1 y0 m1 m6 y3 y5
      ·exact FQ.g16 _k31 22 Q0 Q5 n7 Q2 Q4 Q9 Q8 ut high.eq m0 wax0 wax1 wax2 y1 y0 y3
     ·rcases step53 k (53) with y3|y3
      ·exact False.elim (FQ.f8 _k24 11 n7 lm high.eq m0 wax0 y1 m1 y3)
      ·exact FQ.g16 _k31 22 Q0 Q5 n7 Q2 Q4 Q9 Q8 ut high.eq m0 wax0 wax1 wax2 y1 y0 y3
     ·exact FQ.g16 _k31 23 Q0 Q5 n6 Q9 Q8 ut ie lm high.eq m0 wax0 wax1 wax2 y1 y0 m1
     ·exact FQ.g16 _k31 23 Q0 Q5 n6 Q9 Q8 ut ie lm high.eq m0 wax0 wax1 wax2 y1 y0 m1
    ·exact FQ.g16 _k31 24 Q0 Q5 n7 Q2 Q9 Q8 n2 high.eq high.w2 m0 wax0 wax1 wax2 y1 y9 k1
   ·rcases se m0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
     ·rcases h.vCases with y0|⟨y0,m1,m6,m4,x8,u8⟩
      ·rcases splitGap53 h.modT (by decide) (0) with y3|y3
       ·rcases splitGap53 h.q.hp (by decide) (21) with y5|y5
        ·exact False.elim (FQ.f8 _k24 9 n7 n8 n9 av hg lm y1 y3 y5)
        ·exact FQ.g16 _k31 25 Q0 Q1 Q5 Q2 Q9 Q8 av lm high.eq m0 wax0 y7 y1 y0 y3 y5
       ·rcases h.cash67 with y5|⟨y5,m7⟩
        ·exact False.elim (FQ.f1 _k18 0 y1 y5)
        ·rcases step53 k (69) with y8|y8
         ·exact FQ.g16 _k31 26 Q0 Q1 Q5 Q9 Q8 av ie lm high.eq high.w2 m0 wax0 y7 y0 y3 y8
         ·exact FQ.g16 _k31 27 Q0 Q1 Q5 n7 Q2 Q9 Q8 un av high.eq m0 eq7 y7 y0 y3 y8
      ·exact False.elim (FQ.f1 _k18 0 y1 x8)
     ·rcases h.vCases with y0|⟨y0,m1,m6,m4,x8,u8⟩
      ·rcases step53 k (69) with y3|y3
       ·exact FQ.g16 _k31 28 Q0 Q1 Q5 Q4 Q9 Q8 ut lm high.eq high.w2 m0 wax0 y7 y1 y0 y3
       ·exact FQ.g16 _k31 29 Q0 Q1 Q5 n7 Q2 Q4 Q9 Q8 ut high.eq m0 eq7 y7 y1 y0 y3
      ·exact FQ.g16 _k31 30 Q0 Q1 Q5 n7 Q2 Q9 Q8 n2 high.eq high.w2 m0 wax0 y7 y0 m1 u8
     ·rcases h.vCases with y0|⟨y0,m1,m6,m4,x8,u8⟩
      ·rcases step53 k (69) with y3|y3
       ·exact False.elim (FQ.f8 _k24 8 n7 lm high.eq m0 wax0 y9 y0 y3)
       ·exact FQ.g16 _k31 29 Q0 Q1 Q5 n7 Q2 Q4 Q9 Q8 ut high.eq m0 eq7 y7 y1 y0 y3
      ·exact False.elim (FQ.f6 _k22 1 n7 Q2 high.w2 m5 y0 m1)
     ·rcases h.vCases with y0|⟨y0,m1,m6,m4,x8,u8⟩
      ·exact FQ.g16 _k31 31 Q0 Q1 Q5 n6 Q9 Q8 ut ie lm high.eq m0 wax0 y7 y1 y9 y0
      ·exact False.elim (FQ.f6 _k22 7 ie high.w2 y9 y0 m1)
     ·rcases h.vCases with y0|⟨y0,m1,m6,m4,x8,u8⟩
      ·exact FQ.g16 _k31 31 Q0 Q1 Q5 n6 Q9 Q8 ut ie lm high.eq m0 wax0 y7 y1 y9 y0
      ·exact False.elim (FQ.f6 _k22 7 ie high.w2 y9 y0 m1)
    ·exact FQ.g16 _k32 0 Q0 Q1 Q5 n7 Q2 Q9 Q8 ut uv av lm high.eq high.w2 m0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with y1|⟨y1,y9,m5,m8,x7,k1⟩
   ·rcases hb2 m0 with y0|⟨y0,m1⟩|y0
    ·exact FQ.g16 _k32 1 Q1 Q5 n7 Q2 n8 J0 J1 Q8 ut av la high.eq m0 x1 y y0
    ·exact FQ.g16 _k32 2 Q5 n7 Q2 n8 J0 J1 Q8 ut av la high.eq m0 x1 y y0 m1
    ·exact FQ.g16 _k32 3 Q1 Q5 n7 Q2 Q4 Q9 Q8 ut av lm high.eq m0 x1 y y1 y0
   ·rcases hb2 m0 with y0|⟨y0,m1⟩|y0
    ·exact FQ.g16 _k32 4 Q1 Q5 n7 Q2 J0 J1 Q8 n2 high.eq m0 x1 y y1 y9 k1 y0
    ·exact FQ.g16 _k32 5 Q5 n7 Q2 J0 J1 Q8 n2 high.eq m0 x1 y y1 y9 k1 y0 m1
    ·exact FQ.g16 _k32 6 Q1 Q5 n7 Q2 Q9 Q8 n2 high.eq high.w2 m0 x1 y y1 y9 k1 y0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m0 with y1|⟨y1,y9,m5⟩|y1
   ·exact FQ.g16 _k32 7 Q1 Q5 n7 Q2 n8 J0 J1 Q8 ut av la high.eq m0 x1 y y1
   ·rcases h.vCases with y0|⟨y0,m1,m6,m4,x8,u8⟩
    ·rcases h.uCases with y3|⟨y3,m3,x3,m9,u5⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with y5|y5
      ·exact False.elim (FQ.f6 _k22 5 n7 n8 n9 Q4 lm m0 y5)
      ·exact FQ.g16 _k32 8 Q2 Q4 J0 J1 Q8 n2 lm m0 x1 y y1 y9 m5 y0 y3 y5
     ·exact FQ.g16 _k32 9 n7 Q2 n8 J0 J1 Q8 um high.eq m0 x1 y y1 y9 m5 m3 x3
    ·exact FQ.g16 _k32 10 n7 Q2 Q9 Q8 n2 high.eq high.w2 m0 x1 y y1 y9 m5 y0 m1 u8
   ·exact FQ.g16 _k32 11 Q1 Q5 n7 Q2 Q9 Q8 ut uv av lm high.eq high.w2 m0 x1 y y1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k32 12 Q1 Q5 n7 Q2 J0 J1 Q8 ut av lm la high.eq high.w2 m0 x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end
section
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F115_2
open ProximityPrize.SubmissionBinaryLower.FQ.S
def o9:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)
def oa:=s (m 8 v3) (m 4 v7)
def ob:=m 4 (a (s v3 v4) v7)
def oc:=a (a (a (s (s (m 2 v9) (m 5 (a (a oa v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)
def od:=s (s (s (m 5 (a (a oa v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def oe:=s (s (s (m 5 (a (a oa v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def og:=a (a (m 10000003000 (s v0 v1)) (m 9790651988 v1)) (m (-9398112841) v2)
def oh:=a (a (a (a (a (a (a (m 10000003000 (s v0 v1)) (m 8267581509 v1)) (m (-9398112841) v2)) (m 2296733890 v3)) (m 5379470278 (s v4 v5))) (m (-7676203768) v6)) (m (-1644257240) (s v7 v5))) (m 432558877 v8)
def oi:=a (a o9 (k 21)) (m 15 v14)
def oj:=a (a (a (a (a og (m 2517571290 v3)) (m 5158632878 (s v4 v5))) (m (-7676203768) v6)) (m (-1687599160) (s v7 v5))) (m 373366108 v8)
def ol:=a (a (a (a (a og (m 2258771929 v3)) (m 5417432239 (s v4 v5))) (m 7676203768 v6)) (m (-1636806762) (s v7 v5))) (m 486840934 v8)
def om:=m 2 (k 32)
def oo:=a (a (s (m 2 v4) v7) z1) v6
def op:=s z1 v6
def oq:=m 5 (a (a oa v15) v6)
def os:=a (a o9 (k 31)) (m 15 v14)
def ot:=s (s oa (k 34)) (m 31 v0)
def ou:=m 3 (k 32)
def ov:=m 5 (a (a oa v16) v6)
def ow:=m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 op)) (m 3 v6)) v0) (k 8))
def ox:=m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 op)) (m 7 v6)) (k 16))
def oy:=m 20 (s (a (a (m 2 op) v4) z1) (m 2 v7))
def oz:=s (a (m 3 v6) v2) (m 2 v0)
def oA:=s v4 v6
def oB:=m 200628253 v10
def oC:=m 139567346 v9
def oD:=m 20 (s (a (m 3 op) v2) (m 2 v0))
def oE:=m (-3) (k 32)
def oF:=m 2 v11
def oG:=m 5 (k 32)
def oH:=m (-12) (k 32)
def oI:=m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 op)) v6) z1)
def oJ:=s (s (s (a oq (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def oK:=s (s (s (a ov (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def oL:=m 2 (a (k 10) z1)
def oM:=s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1
def oN:=a (a oa v14) v6
def oO:=m 4 (a (s v4 v7) v5)
def oP:=m 10 v5
def iK:=L (k 2) v0
def hI:=L v0 z0
def jI:=L v0 (a z1 (s v0 v1))
def l2:=L (a z1 z1) v0
def lr:=L (s v0 v1) (m 2 z0)
def d:=L z0 v0
def lA:=L v1 (k 46)
def lJ:=L (m 4 (a (k 11) z1)) (s v1 (m 2 v0))
def lQ:=L (a (k 46) z1) v1
def o0:=L (s v1 (m 2 v0)) (m 4 (k 11))
def jq:=L (m 4 (a (k 10) z1)) (s v1 (m 2 v0))
def ju:=L v1 z0
def jv:=L (a (s v0 (m 2 v1)) z1) v2
def jw:=L v2 (s v0 (m 2 v1))
def jx:=L om (m 4 (a (s v0 v1) v2))
def jy:=L (m 4 (a (s v0 v1) v2)) (k 32)
def jA:=L (k 32) v0
def jC:=E v1 (s (a (m 2 v0) v2) v3)
def jD:=E (m 4 (a (s v4 v3) v1)) oG
def jE:=L (k 3) v2
def jJ:=L (a (k 21) z1) v4
def jL:=L v3 (k 24)
def go:=L v0 z1
def jR:=L (k 32) v1
def jS:=E v2 (s (a (m 2 v1) v3) v4)
def jT:=E (m 4 (a (s v5 v4) v2)) oG
def jW:=L (s v4 v0) (m 2 (k 11))
def jX:=E v3 z1
def jY:=L (k 4) (s (m 2 v5) v2)
def B:=L z0 v1
def l3:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def l5:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def l7:=E v4 z1
def jb:=E v5 z1
def lb:=L (a v1 v2) z1
def ld:=E (m 4 (a (s v3 v4) v5)) (k 32)
def ln:=L (a (a (s (m 8 v3) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v1)) z1)
def lq:=L (a v4 (m 2 v5)) (m 2 v6)
def ed:=E v2 z1
def iq:=L (k 2) v4
def be:=L v5 z0
def ir:=L (a v1 v0) z1
def g:=L z0 v2
def fA:=L z0 v3
def it:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def fB:=L (k 32) v6
def jh:=L (a v7 z1) v5
def iu:=E v5 (s (a (m 2 v6) v2) v7)
def ls:=E oO (m 0 (k 32))
def lu:=E oO (m 1 (k 32))
def lv:=E oO ou
def lw:=L v7 (k 28)
def ji:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def jj:=L (k 32) v5
def jk:=L (a v2 v0) v6
def jl:=E v4 (s (a (m 2 v5) v7) v8)
def lx:=E (m 4 (a (s v3 v8) v4)) ou
def ly:=L (m 2 (a (k 14) z1)) (s v8 v6)
def iv:=L (k 3) v7
def lz:=L v8 (k 30)
def jm:=L (a v2 v1) z1
def x:=L z0 v4
def lB:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def lC:=L (k 32) v7
def lD:=E v6 (s (a (m 2 v7) v3) v8)
def lE:=E (m 4 (a (s v5 v8) v6)) oG
def lF:=L (s v8 v0) (m 2 (k 10))
def lG:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def lH:=L (a v3 v0) v7
def lI:=E v5 (s (a (m 2 v6) v1) v8)
def lK:=E (m 4 (a (s v4 v8) v5)) oG
def lL:=L v8 (k 22)
def lM:=L oL (s v8 v7)
def lN:=E (m 4 (a (s v3 v8) v4)) oG
def fC:=L v3 (k 21)
def cD:=L v6 z0
def lO:=L (a v0 v1) z1
def lP:=L (a v0 v1) v2
def jn:=E v3 (s (a (m 2 v4) v5) v6)
def jo:=E v4 (k 32)
def jp:=E (m 4 (a (s v7 v6) v3)) (m 6 (k 32))
def lR:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v2)) (m 15 v2)) (m 42 v0)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v2) v5))) (m 2 v8)
def lS:=L oL (s v6 v2)
def lT:=L v8 (k 79)
def lU:=E v1 z1
def lV:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def lW:=E v5 (s (a (m 2 v6) v7) v8)
def lX:=E (m 4 (a (s v4 v8) v5)) ou
def lY:=L (s v8 v0) (m 2 (k 14))
def lZ:=L (s (a (a (s (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 4 v8)) (m 10 v2)) (m 48 v1)) (k 28)) v9
def o1:=L oL (s v6 v0)
def o2:=L (s v8 (m 2 v2)) (m 4 (k 10))
def gB:=L v9 (k 18)
def bv:=L v5 z1
def o3:=L (a v2 v0) v3
def o4:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def o5:=E v7 (s (a (m 2 v5) v6) v4)
def o6:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def o7:=E v5 (k 32)
def o8:=E (m 4 (a (s v8 v4) v7)) (m 6 (k 32))
def jr:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def js:=L (s v9 (m 2 v1)) (m 4 (k 10))
def iL:=L v10 (k 18)
def jt:=L v8 (k 26)
def bk:=T (a (a (a (a (a ol oC) oB) (m 10 v11)) (m 381437151 v12)) (m 173387218 v13)) z0
def c:=L z0 v8
def e:=L z0 v6
def eE:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def b:=L v1 v0
def z:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def l:=L z0 v11
def j:=L z0 v9
def y:=L z0 v10
def bV:=L z0 v5
def bo:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def hJ:=E (a (s v3 v4) v7) z0
def f:=L z0 v12
def J:=L z0 v13
def o:=L (n (k 32)) v12
def bd:=L (a v0 v2) z1
def h:=L (m 2 v5) v10
def gg:=L (s (m 5 ot) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def t:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dB:=L ou ob
def gh:=L oH v13
def i:=L v10 z0
def bl:=L (a v2 v5) z1
def cG:=L v5 (a v3 v0)
def hK:=L (m 2 v2) (a v3 v0)
def hL:=L z0 (a (a v3 v7) v0)
def hM:=L ob (n (k 32))
def iM:=L (m 3 ob) v13
def b0:=T (a (a (a (a (a oh oC) oB) (m 10 v11)) (m 334871661 v12)) (m 187401213 v13)) z0
def e7:=L (a v6 v5) (a v4 v0)
def bp:=L (a (a v6 v0) v2) z1
def fs:=L (a v2 (m 3 v5)) v14
def d3:=L v7 (a v4 v0)
def q:=E ob (k 32)
def D:=L (m (-4) (k 32)) v13
def bE:=L oN (s (a (k 34) (m 31 v0)) z1)
def dC:=L (s (a (a (s (m 5 oN) (m 4 v10)) oP) (m 48 v0)) (k 28)) v9
def bq:=L v14 (a (a (m 2 v4) v0) z1)
def gi:=L v3 (s v14 (m 2 v7))
def gj:=L (s od (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def d4:=L (s od (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def de:=L (a v4 (m 2 v7)) (m 2 v14)
def gk:=L (s od (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def ft:=L z0 (a os oD)
def eF:=L z0 (a os oy)
def d5:=L (s od (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def cH:=L z0 (a os oI)
def eG:=L z0 (a (m 6 os) ow)
def eH:=L z0 (a (m 12 os) ox)
def df:=L (s od (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def eI:=L (a (a ot v14) v6) v9
def eJ:=L (m 2 v5) (a v4 v0)
def e8:=L (s (m 2 v7) (m 2 v0)) v14
def dD:=L (s (a (s (m 5 oN) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bm:=L v2 z0
def jz:=L v7 (n z1)
def iN:=E v14 z1
def jB:=L v7 z0
def cQ:=E ob om
def eK:=L (m (-8) (k 32)) v13
def ci:=L z0 v14
def iO:=L (a (s (m 5 oN) (m 18 v10)) oP) v9
def U:=T (a (a (a (a (a (a (a ol (m 120 v6)) oC) oB) (m (-3086233367) v11)) (m 10 v12)) (m 381437151 v13)) (m 173387218 v14)) z0
def r:=L (n (k 32)) v13
def bf:=L (s v11 (k 32)) v8
def W:=L (k 32) v11
def w:=L (a v0 v2) v6
def bB:=L oH v14
def dg:=L (s oF v0) v4
def co:=L v11 v4
def dh:=L om v11
def iP:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def hN:=L om ob
def gl:=L (s (m 3 ob) (m 15 (k 32))) v14
def bs:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def A:=E v11 (k 32)
def hO:=L (m 4 (k 32)) v13
def eL:=L (m 9 (k 32)) v14
def di:=E ob ou
def eM:=L (m (-6) (k 32)) v14
def hP:=L (m 2 (a (k 14) z1)) oA
def dj:=L z1 v5
def dk:=L (k 2) v10
def hQ:=L (a (k 30) z1) v4
def cp:=E ob oG
def d6:=L (m 0 (k 32)) v14
def e9:=L (m 2 (a (k 11) z1)) oA
def jF:=L v7 (k 42)
def jG:=L (a (k 42) z1) v7
def gm:=L (a (k 21) z1) v3
def cq:=L v14 z1
def hR:=L z0 (a oi oD)
def gn:=L z0 (a oi oy)
def jH:=L z0 (a oi oI)
def hS:=L z0 (a (m 6 oi) ow)
def iQ:=L z0 (a (m 12 oi) ox)
def ea:=L v14 (m 2 v4)
def cR:=L v6 z1
def dl:=L v6 v4
def jK:=L z0 (a oi (m 20 (s (a (a v14 (m 3 op)) v6) (m 4 v7))))
def I:=T (a (a (a (a (a (a (a oh (m 12326803876 v6)) oC) oB) (m (-3026097363) v11)) (m 10 v12)) (m 334871661 v13)) (m 187401213 v14)) z0
def eN:=L (a (s (m 5 ot) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def d7:=L (a oH (m 3 ob)) v14
def hT:=L (m 2 (a (k 31) z1)) oA
def iR:=L ob (m 32 (n (k 49)))
def hU:=L (m 2 (a (k 17) z1)) oA
def jM:=L v3 (k 14)
def jN:=L (a (k 14) z1) v3
def bg:=T (a (a (a (a (a (a oj oC) oB) (m 10 v11)) (m 320568737 v12)) (m 128292037 v13)) (m 140633263 v14)) z0
def bi:=L (m (-2) (k 32)) v13
def d8:=L (m (-8) (k 32)) v14
def jO:=L (m 3 ob) v14
def jP:=L (s v14 v15) (a (m 2 v4) (m 2 v0))
def jQ:=L v14 (a z1 (s v14 v15))
def bt:=L (a (a ot v15) v6) v9
def b1:=L (a v2 (m 3 v5)) v15
def bc:=L z0 v15
def hV:=L ob z0
def dm:=L (a oF v15) (a v7 v4)
def iS:=L oA (m 2 (k 17))
def dE:=L (a (k 32) v6) v4
def dn:=L v7 v4
def hW:=L oG ob
def V:=L (m (-4) (k 32)) v14
def cr:=L (m 7 (k 32)) ob
def iT:=L v15 (k 32)
def gp:=L (m (-5) (k 32)) v14
def dF:=L (s (m 4 v11) (m 2 (a v4 v0))) v15
def iU:=L v15 om
def cI:=L om v13
def gq:=L om v14
def iV:=L v15 ou
def iW:=E v3 (s v4 v7)
def gr:=L (m 2 v2) v4
def iX:=L (s v15 (k 32)) v13
def iY:=L (a oE (m 3 v15)) v14
def cS:=L (a v6 v1) (a (a oM v15) v0)
def hX:=L (a v4 z1) v7
def M:=E v7 (s (a oF v15) v4)
def iZ:=L (m (-9) (k 32)) v14
def hY:=L oA (m 2 (k 14))
def hZ:=L (a (k 28) z1) v4
def i0:=E ob (m 4 (k 32))
def bK:=L oE v14
def i1:=L (a (k 22) z1) v4
def eO:=L oA (m 2 (k 11))
def eP:=L (k 3) v15
def jU:=L (a z0 z1) v6
def bu:=L (s (a (a (s oq (m 4 v10)) oP) (m 48 v0)) (k 28)) v9
def jV:=L (a (k 24) z1) v4
def b7:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def b5:=E ob (m 6 (k 32))
def eQ:=L oA (m 2 (k 10))
def dp:=L (s v10 (m 2 v5)) (m 4 (k 10))
def cJ:=L (a (k 26) z1) v3
def ce:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def bF:=L oL oA
def eR:=L v3 (k 26)
def i2:=L (s v10 (m 2 v5)) (m 4 (k 11))
def i3:=L (m 4 (a (k 11) z1)) (s v10 (m 2 v5))
def bn:=G (m 2 (s (m 3 v4) oF)) (a (m 3 (s v15 v0)) v6)
def cK:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def cT:=L (s oJ (m 20 (s oo v15))) (m 2 v9)
def i4:=L v9 (k 79)
def i5:=L (a (k 79) z1) v9
def cL:=L (k 2) oz
def dG:=L (s oJ (m 20 oz)) (m 2 v9)
def dH:=L (s oo v15) z0
def dI:=L (s (s (a oq (m 35 v6)) (k 25)) (m 21 v0)) v9
def cM:=L (m 8 (k 32)) ob
def bw:=E v11 om
def bx:=E v8 v11
def i6:=L ob (m 9 (k 32))
def i7:=E ob (m 10 (k 32))
def cj:=L (m 11 (k 32)) ob
def cU:=E v11 ou
def cV:=L oF (m 3 v8)
def i8:=L ob (m 15 (k 32))
def j0:=E ob (m 16 (k 32))
def i9:=L (m 17 (k 32)) ob
def fu:=L (m 4 (k 32)) v8
def jZ:=L oA (m 2 (k 31))
def gs:=L (n v0) v3
def l0:=L (m 32 (a (n (k 49)) z1)) ob
def j1:=L (m 4 (k 32)) v11
def l1:=E v15 z1
def cu:=L (a (a oa v15) v6) (s (a (k 34) (m 31 v0)) z1)
def cC:=L v15 (a (a (m 2 v4) v0) z1)
def j2:=L v3 (s v15 (m 2 v7))
def j3:=L (s oe (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def gu:=L (s oe (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def fv:=L (a v4 (m 2 v7)) (m 2 v15)
def eb:=L v15 (m 2 v4)
def j4:=L (s oe (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def ia:=L z0 (a oc oD)
def ib:=L z0 (a oc oy)
def ic:=L (s oe (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def eS:=L z0 (a oc (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 op)) v6) z1)))
def ie:=L z0 (a (m 6 oc) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 op)) (m 3 v6)) v0) (k 8))))
def ig:=L z0 (a (m 12 oc) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 op)) (m 7 v6)) (k 16))))
def ih:=L (s oe (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def j5:=L (s (a (s oq (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def l4:=L (a (s oq (m 18 v10)) oP) v9
def N:=T (a (a (a (a (a (a (a (a oj (m 11147237406 v6)) oC) oB) (m (-2932850228) v11)) (m 10 v12)) (m 320568737 v13)) (m 128292037 v14)) (m 140633263 v15)) z0
def b3:=L (m (-2) (k 32)) v14
def j6:=L (a oH (m 3 ob)) v15
def dJ:=L oH v15
def j7:=L (s (m 3 ob) (m 15 (k 32))) v15
def l6:=L ou v14
def ii:=L (m 9 (k 32)) v15
def ij:=L (m (-6) (k 32)) v15
def fw:=L (m 0 (k 32)) v15
def ik:=L v16 (k 32)
def dK:=L (m 4 (s (s (a v15 oF) v7) v4)) v16
def il:=L v16 om
def im:=L v16 ou
def io:=L (s v16 (k 32)) v13
def j8:=L (a oE (m 3 v16)) v14
def ck:=L z0 v16
def bQ:=L (a v2 (m 3 v5)) v16
def j9:=L (a oF v16) (a v7 v4)
def dL:=L (a (a ot v16) v6) v9
def cl:=L (m (-4) (k 32)) v15
def fx:=L (n (k 32)) v14
def ja:=L (m (-5) (k 32)) v15
def gv:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def jc:=L om v15
def jd:=L (k 32) v14
def l8:=L (s v16 om) v14
def l9:=L (a oE (m 3 v16)) v15
def b8:=E v7 (s (a oF v16) v4)
def la:=L (m (-9) (k 32)) v15
def cm:=L oE v15
def je:=L (a v6 v1) (a (a oM v16) v0)
def jf:=E v16 z1
def fy:=L (k 3) v16
def bW:=G (m 2 (s (m 3 v4) oF)) (a (m 3 (s v16 v0)) v6)
def cv:=L (s (a (a (s ov (m 4 v10)) oP) (m 48 v0)) (k 28)) v9
def ec:=L (s oK (m 20 (s oo v16))) (m 2 v9)
def fz:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def gw:=L (s oK (m 20 oz)) (m 2 v9)
def gx:=L (s oo v16) z0
def gy:=L (s (s (a ov (m 35 v6)) (k 25)) (m 21 v0)) v9
def gz:=L (m (-8) (k 32)) v15
def lc:=L (a (s ov (m 18 v10)) oP) v9
def jg:=L oA (m 2 (k 21))
def ip:=L (m 2 (a (k 21) z1)) oA
def lf:=L v3 (k 45)
def lg:=L (a (k 45) z1) v3
def lh:=L oz (s oo v16)
def li:=L v17 (k 32)
def gA:=L (m 4 (s (s (a v16 oF) v7) v4)) v17
def lj:=L v17 om
def lk:=L v17 ou
def ll:=L (s v17 (k 32)) v13
def lm:=L (a oE (m 3 v17)) v15
def lo:=L z0 (s v16 v17)
def lp:=L (s v16 v17) v16
def b2:Int:=139567346
def b4:Int:=279134692
def b6:Int:=120
def b9:Int:=374802426
def ba:Int:=669743322
def bb:Int:=865117754
def bh:Int:=837404076
def bj:Int:=3464842982
def br:Int:=837404048
def bz:Int:=2512212144
def bA:Int:=401256506
def bC:Int:=200628253
def bD:Int:=3735213038
def bG:Int:=1395673460
def bH:Int:=1947363736
def bI:Int:=2791346920
def bJ:Int:=3333956532
def bL:Int:=1525748604
def bM:Int:=2080646616
def bN:Int:=4577245812
def bO:Int:=558269384
def bP:Int:=693548872
def bR:Int:=601884759
def bS:Int:=300
def bT:Int:=418702024
def bU:Int:=4187020380
def bX:Int:=256584074
def bY:Int:=281266526
def bZ:Int:=6018847590
def ca:Int:=641137474
def cb:Int:=746732216
def cc:=-2544040405
def cd:Int:=5842091208
def cf:Int:=1923412422
def cg:Int:=769752222
def ch:Int:=843799578
def cn:Int:=1203769518
def cs:Int:=20276213826
def ct:Int:=69783673
def cw:Int:=1124407278
def cx:Int:=2009229966
def cy:Int:=2240196648
def cz:Int:=357641131
def cA:Int:=7561250954
def cB:Int:=802513012
def cE:Int:=1674808152
def cF:Int:=418702038
def cN:Int:=10394528946
def cO:Int:=22683752862
def cP:Int:=3471033718
def cW:Int:=1256106072
def cX:Int:=2093510190
def cY:Int:=2248814556
def cZ:Int:=2595353262
def d0:Int:=4018459932
def d1:Int:=7470426076
def d2:Int:=9209331636
def d9:Int:=1605026024
def da:Int:=17626081719
def db:Int:=18796225682
def dc:Int:=20789057892
def dd:Int:=5190706524
def dq:=-2654459105
def dr:Int:=1539504444
def ds:Int:=165296765
def dt:Int:=16762339179
def du:Int:=1687599156
def dv:Int:=2407539036
def dw:Int:=2861129048
def dx:Int:=3069777212
def dy:Int:=3846824844
def dz:Int:=428813515
def dA:Int:=6758737942
def dM:=-5050118849
def dN:Int:=10001869596
def dO:Int:=10046149830
def dP:Int:=10413101154
def dQ:Int:=1072923393
def dR:Int:=1116538768
def dS:Int:=11205639114
def dT:Int:=139518003240
def dU:Int:=1395668154
def dV:Int:=17730527058
def dW:Int:=3009423795
def dX:Int:=34221432302
def dY:Int:=34710337180
def dZ:Int:=35549118219
def e0:Int:=37352130380
def e1:Int:=4679079156
def e2:Int:=53527651084
def e3:Int:=5622036390
def e4:Int:=69703171788
def e5:Int:=87927428808
def e6:Int:=90890574636
def ee:Int:=1014841595
def ef:Int:=104131009140
def eg:Int:=10673329180
def eh:Int:=10963703703
def ei:Int:=11359972683
def ej:Int:=12452161548
def ek:Int:=1282274948
def el:Int:=1339486644
def em:Int:=14037237468
def en:Int:=1493464432
def eo:Int:=1730235508
def ep:Int:=17585485008
def er:Int:=187401213
def es:Int:=22856182683
def et:Int:=244418743
def eu:Int:=334871661
def ev:Int:=3848761110
def ew:Int:=4218997890
def ey:Int:=432558877
def ez:Int:=513168148
def eA:Int:=562533052
def eB:Int:=749604852
def eC:Int:=8374040760
def eD:Int:=9617062110
def eT:=-109535091193
def eU:Int:=10097753496
def eV:Int:=1040323308
def eW:Int:=11025820334
def eX:Int:=1122114164
def eY:Int:=141933496782
def eZ:Int:=14564526312
def f0:Int:=15122501908
def f1:Int:=15237455122
def f2:Int:=158786270034
def f3:Int:=1741297682
def f4:Int:=18676065190
def f5:Int:=20826202308
def f6:Int:=2288622906
def f7:Int:=2524438374
def f8:Int:=2627327420
def f9:Int:=28619424204
def fa:Int:=32040720684
def fb:Int:=37919942782
def fc:Int:=384876111
def fd:Int:=40894638456
def fe:Int:=421899789
def ff:Int:=4480393296
def fg:Int:=488485711
def fh:Int:=52999292444
def fi:Int:=65007717348
def fj:Int:=6667913064
def fk:Int:=6942067436
def fl:Int:=71288247708
def fm:Int:=7309135802
def fo:Int:=75612509540
def fp:Int:=837515562
def fq:Int:=86135346876
def fr:Int:=961706211
def fD:=-56865755369
def fE:Int:=10403233080
def fF:Int:=107236951924
def fG:Int:=1120098324
def fH:Int:=1148366945
def fI:Int:=12037695180
def fJ:Int:=12934569622
def fK:Int:=13463886954
def fL:Int:=15150356547
def fM:Int:=15582314764
def fN:Int:=15681376536
def fO:Int:=16256023020
def fP:Int:=17355168590
def fQ:Int:=18418663272
def fR:Int:=1887732236
def fS:Int:=20003739192
def fT:Int:=209351012
def fU:Int:=22411278228
def fV:Int:=22886229060
def fW:Int:=2747731545
def fX:Int:=2921045604
def fY:Int:=29236543208
def fZ:Int:=3148303899
def g0:Int:=37592451364
def g1:Int:=3776356935
def g2:Int:=37806254770
def g3:Int:=4150720516
def g4:Int:=4325588770
def g5:Int:=5388265554
def g6:Int:=561057082
def g7:Int:=56388677046
def g8:Int:=5906597046
def g9:Int:=6699232384
def ga:Int:=6929685964
def gb:Int:=7154234828
def gc:Int:=8286916002
def gd:Int:=8410340900
def gf:Int:=8792742504
def gC:=-182849461464
def gD:=-7632121215
def gE:=-87709629624
def gF:=-90879781464
def gG:Int:=1006034304
def gH:Int:=11200983240
def gI:Int:=113783388396
def gJ:Int:=12069002640
def gK:Int:=12150397695
def gL:Int:=123528914
def gM:Int:=13070102620
def gN:Int:=1354533402
def gO:Int:=1360782396
def gP:Int:=139309555564
def gQ:Int:=1395657542
def gR:Int:=1430564524
def gS:Int:=14605228020
def gT:Int:=15741519495
def gU:Int:=17110716151
def gV:Int:=173387218
def gW:Int:=175854857616
def gX:Int:=18881784675
def gY:Int:=18959971391
def gZ:Int:=1924380555
def h0:Int:=2109498945
def h1:Int:=230286116640
def h2:Int:=233537285512
def h3:Int:=26499646222
def h4:Int:=26763825542
def h5:Int:=27601048575
def h6:Int:=2791349573
def h7:Int:=2811018195
def h8:Int:=2930914266
def h9:Int:=31624442384
def ha:Int:=32064189992
def hb:Int:=32592548632
def hc:Int:=33585658156
def hd:Int:=33881578935
def he:Int:=3482595364
def hf:Int:=381437151
def hg:Int:=42271907350
def hh:Int:=42450039362
def hi:Int:=43067673438
def hj:Int:=486840934
def hk:Int:=50448095036
def hl:Int:=5201616540
def hm:Int:=52065504570
def hn:Int:=53618475962
def ho:Int:=5600491620
def hp:Int:=567809185204
def hq:Int:=584054546
def hr:Int:=5861828532
def hs:Int:=6052194726
def ht:Int:=60949820488
def hu:Int:=64465321452
def hv:Int:=6488383155
def hw:Int:=65366747020
def hx:Int:=65757642438
def hy:Int:=67171316312
def hz:Int:=6776315787
def hA:Int:=69759001620
def hB:Int:=72891708078
def hC:Int:=76179045152
def hD:Int:=8025130120
def hE:Int:=82615976836
def hF:Int:=90879781464
def hG:Int:=91707998538
def hH:Int:=9368965392
def iw:=-103953408348
def ix:=-12976766310
def iy:=-15264242430
def iz:=-4980336721
def iA:=-5842091208
def iB:Int:=127277527556
def iC:Int:=148988248226
def iD:Int:=187962256820
def iE:Int:=196853374064
def iF:Int:=242512399748
def iG:Int:=263382566028
def iH:Int:=273722595578
def iI:Int:=274211663722
def iJ:Int:=295081830002
@[reducible] def c0:List FQ.C:=[p [iK,hI] [1,1],p [hI,iK] [1,1]]
@[reducible] def c1:List FQ.C:=[p [jI,l2,lr] [1,1,1],p [d,lA,lJ] [2,1,1],p [hI,lQ,o0] [2,1,1],p [d,jq,ju] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [jv,jw] [1,1],p [jx,jy] [1,1]]
@[reducible] def c3:List FQ.C:=[p [jA,jC,jD,jE,jJ,jL] [8,-4,1,4,4,8]]
@[reducible] def c4:List FQ.C:=[p [go,jR,jS,jT,jW,jX,jY] [10,12,-6,1,10,-6,2],p [go,B,l3,l5,l7,jb] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [d,lb,ld,ln,lq,ed,iq,be] [2,62,-4,2,1,-62,17,22]]
@[reducible] def c6:List FQ.C:=[p [d,ir,g,fA,it,fB,jh,iu,ls] [14,6,1,2,2,2,5,-1,1],p [d,ir,g,fA,it,fB,jh,iu,lu] [14,6,1,2,2,2,5,-1,1],p [d,ir,g,fA,it,fB,iu,lv,lw] [14,6,6,2,2,12,-6,1,10]]
@[reducible] def c7:List FQ.C:=[p [d,B,ji,jj,jk,jl,lx,ly,iv,lz] [14,2,2,12,6,-6,1,6,6,16],p [go,B,jm,fA,x,lB,lC,lD,lE,lF] [10,14,6,6,2,2,12,-6,1,10],p [d,B,g,lG,fB,lH,lI,lK,lL,lM] [14,6,2,2,12,6,-6,1,16,6],p [d,B,ji,jj,jk,jl,lN,iv,fC,cD] [56,8,8,8,24,-4,-1,4,20,24],p [lO,lP,jn,jo,jp,lR,lS,lT,lU,jb] [2,40,40,80,-10,1,40,2,-42,30],p [go,B,jm,fA,lV,fB,lW,lX,lY,iv] [10,14,6,2,2,12,-6,1,10,6]]
@[reducible] def c8:List FQ.C:=[p [d,B,g,jn,jo,jp,lZ,o1,o2,gB,bv] [105,48,2,60,b6,-10,1,100,4,1,55]]
@[reducible] def c9:List FQ.C:=[p [d,B,o3,o4,o5,o6,o7,o8,jr,js,iL,jt] [292,16,292,92,316,80,584,-139,8,32,8,236]]
@[reducible] def c10:List FQ.C:=[p [bk,c,e,d,eE,b,z,l,j,y,bV,bo,hJ,f,J] [6,fX,72959555555,36016442570,3572577297,610103284,646002788,60,bh,cn,31120913032,26902332947,2029683190,f6,eV],p [bk,c,o,e,g,bd,x,b,l,h,gg,t,dB,gh,i] [12,cd,bN,172357552548,96995898568,49287037996,11871342684,bz,b6,26033369166,bO,80243107332,12359009627,bM,37024295346],p [bk,c,o,e,d,b,l,j,h,bl,cG,hK,hL,hM,iM] [4,bH,bL,30704815072,8457791280,br,40,bO,cB,11154257868,2363218016,13219096748,f0,3336785623,bP],p [b0,c,d,eE,b,l,j,y,bV,e7,bo,t,hJ,f,J] [2,bb,2698886063,160,bj,20,b4,bA,1516131701,5954294695,1516131541,7881981300,-4593467140,ba,b9],p [b0,c,o,g,bd,x,b,l,h,gg,bp,t,dB,gh,i] [6,cZ,cx,58453796060,28391222198,5663196708,cN,60,12880447266,b4,5663194308,40394028300,6236447755,cw,18375910356],p [b0,c,o,d,b,l,j,h,bl,cG,bp,hK,hL,hM,iM] [2,bb,ba,16535162218,bj,20,b4,bA,338559918,6329353146,15352407536,1552629114,d1,1565327861,b9]]
@[reducible] def c11:List FQ.C:=[p [bk,c,o,e,x,b,l,j,fs,bo,t,d3,q,D,bE,dC] [344,167473281296,131214379944,4321397333391,414998588099,72016748128,3440,30757137266,128615657094,371073947613,1181093632492,1702373322340,-451485700082,59645202992,42345508304,17254029758],p [bk,c,o,e,g,bd,z,l,bq,j,h,q,D,bE,i,gi] [2,973681868,762874302,19342384025,138248746334,155370163920,bT,20,50424792689,b4,3780625477,-22503680225,346774436,3989976489,3379368971,54414769178],p [bk,c,o,e,g,x,b,l,bq,h,t,q,D,bE,i,gj] [84,fd,fa,1375685451002,492989739012,79616803424,ep,840,56876987638,f2,699833894148,eT,eZ,f3,eY,hr],p [bk,c,o,e,x,b,l,bq,h,bo,t,q,D,bE,i,d4] [28,13631546152,10680240228,357787881032,59390095390,5861828336,280,57107403786,9483101780,43445654898,88127924876,-38372595011,4854842104,1510881534,3865510696,1953942844],p [bk,c,o,e,x,b,l,h,t,d3,q,D,bE,i,de,gk] [84,fd,fa,0xf94314d7f0,108055297243,ep,840,f2,394720739322,127517001184,eT,eZ,f3,eY,88798076821,hr],p [bk,c,o,e,g,x,b,l,bq,h,t,q,D,bE,i,ft] [84,fd,fa,1639467734942,492989739012,79616803424,ep,840,56876987638,f2,699833894148,eT,eZ,f3,eY,hr],p [bk,c,o,e,g,x,b,l,bq,h,t,q,D,bE,i,eF] [84,fd,fa,1287758023022,141280027092,iE,ep,840,56876987638,f2,465360752868,eT,eZ,f3,eY,hr],p [bk,c,o,e,g,x,b,l,h,t,q,D,bE,i,d5,cH] [9220,4488673411480,3516850532220,0x8983659b8616,25371360372820,21522431699100,1930216330640,92200,0xfd9ee7c628a,56010980383420,-0xb02f6496269,1598630149960,233412948820,0xe2b3e42ee16,177596153642,465809311418],p [bk,c,o,e,g,x,b,l,bq,h,t,q,D,bE,i,eG] [84,fd,fa,1307297451462,141280027092,iE,ep,840,37337559198,f2,465360752868,eT,eZ,f3,eY,976971422],p [bk,c,o,e,g,x,b,l,bq,h,t,q,D,bE,i,eH] [84,fd,fa,1346376308342,219437740852,iE,ep,840,17798130758,f2,504439609748,eT,eZ,f3,eY,fg],p [bk,c,o,e,g,x,b,l,h,t,q,D,bE,i,df,cH] [4200,2044731922800,1602036034200,69097665608055,0xb98fc8e4b80,9842668703200,879274250400,42000,7939313501700,26111887025300,-5476754559650,728226315600,87064884100,7096674839100,88798076821,204293349779],p [bk,c,o,e,x,b,l,eI,fs,eJ,t,e8,d3,q,D,dC] [4,bH,bL,50607181760,5588186037,br,40,cz,509282780,5794185519,18541584292,851499616,11667119992,iz,bP,bC],p [bk,c,o,e,x,b,l,fs,eJ,t,e8,d3,q,D,dD,dC] [12,cd,bN,149675698494,5320041919,bz,b6,7250106436,8799169413,52763623828,1123934324,49307005216,-16371574687,bM,cz,bR],p [bk,c,o,e,bd,b,l,bq,y,bV,bl,bo,q,D,dD,gi] [3,1460522802,1144311453,30881304085,1575073857,628053036,30,17967266643,bR,15277388235,12309552564,7154856051,-8104946615,520161654,b2,20060776833],p [bk,c,o,e,d,g,x,b,l,bq,h,t,q,D,i,gj] [4,bH,bL,64430884816,he,21485647364,3957114228,br,40,bI,cA,32330396284,dM,bP,dA,b4],p [bk,c,o,e,d,g,x,b,l,bq,h,t,q,D,i,ft] [4,bH,bL,76991945956,he,21485647364,3957114228,br,40,bI,cA,32330396284,dM,bP,dA,b4],p [bk,c,o,e,d,g,x,b,l,bq,h,t,q,D,i,eF] [4,bH,bL,60243864436,he,4737565844,9539808068,br,40,bI,cA,21165008604,dM,bP,dA,b4],p [bk,c,o,e,d,g,x,b,l,h,t,q,D,i,d4,cH] [4,bH,bL,59546027706,6273942284,4737565844,12331154988,br,40,cA,21165008604,dM,bP,dA,b2,b2],p [bk,c,o,e,d,g,x,b,l,bq,h,t,q,D,i,eG] [12,cd,bN,183522940228,10447786092,14212697532,f9,bz,b6,5582693840,cO,63495025812,-15150356547,bM,cs,b2],p [bk,c,o,e,d,g,x,b,l,bq,h,t,q,D,i,eH] [12,cd,bN,189105634068,10447786092,25378085212,f9,bz,b6,bI,cO,69077719652,-15150356547,bM,cs,ct],p [bk,c,o,e,x,b,l,h,t,e8,d3,q,D,i,de,gk] [4,bH,bL,50896714214,7094085370,br,40,cA,db,he,1677534478,dM,bP,dA,2445722698,b4],p [bk,c,o,e,d,g,x,b,l,h,t,q,D,i,d5,cH] [44,21421001096,16783234644,708739732976,46682589764,96774775004,104937888748,9211444528,440,83173760494,255145870004,-55551307339,7629037592,74346117362,bh,2233077536],p [bk,c,o,e,d,x,b,l,h,q,D,dD,i,d5,bm,jz] [108,52578820872,41195212308,855547802684,606867021816,896022376224,22609909296,1080,204153775758,-114022433563,18725819544,4466155072,182485924434,bh,0xec527cb6cc,638447558388],p [bk,c,o,e,d,b,l,y,q,D,dD,d5,ed,iN,be,iq] [bS,146052280200,114431145300,2406079431455,2040434815260,62805303600,3000,60188475900,-375844496785,52016165400,582883378,20060776833,2819433852300,1596118895970,1134187643100,3907723397040],p [bk,c,o,e,d,g,x,b,l,h,t,q,D,i,df,cH] [20,9736818680,7628743020,324247934270,17412976820,51601298420,47699040340,4187020240,200,g2,119781777620,-25250594245,3467744360,33793689710,cF,976971422],p [bk,c,o,e,d,b,l,y,q,D,df,ed,iN,be,iq,jB] [4,bH,bL,32100488532,27438950888,br,40,cB,dM,bP,b4,g0,19539428440,f0,53035592032,4416927084],p [bk,c,o,e,g,bd,b,l,j,h,t,e8,cQ,eK,i,bE] [4,bH,bL,129460890330,446350695078,301553497834,br,40,bO,cA,91194824304,cA,-17381273837,bP,dA,cA],p [bk,c,o,e,g,bd,x,ci,b,l,h,t,cQ,eK,i,dD] [12,cd,bN,175148899468,62383196760,14674336188,11871342684,eC,bz,b6,cO,80243107332,-12359009627,bM,cs,bO],p [bk,c,o,e,g,x,ci,b,l,eI,eJ,bo,t,cQ,eK,dC] [4,bH,bL,64741225154,27758804008,3121262635,gO,br,40,cz,5794185519,763924170,31911703516,iz,bP,bC],p [bk,c,o,e,g,bd,x,b,l,eI,fs,bo,t,dB,gh,iO] [36,17526273624,13731737436,558867825100,230736439666,10648973518,53483914916,7536636432,360,4623167950,6629450480,56100800336,219794238636,33587848321,6241939848,bA],p [U,r,e,d,B,z,f,j,bv,h,bf,W,w,q,bB,dg] [12,bN,41666351620,62751366256,gM,fM,b6,cE,40552427652,dv,cd,90706931780,hk,ee,bM,ht],p [U,r,e,d,B,z,f,j,bv,h,bf,w,co,q,bB,dh] [12,bN,41666351620,123701186744,gM,fM,b6,cE,40552427652,dv,cd,hk,ht,ee,bM,29757111292]]
@[reducible] def c12:List FQ.C:=[p [U,e,d,B,f,j,bv,h,bf,W,w,iP,co,hN,gl,J] [8,25180515286,92855667672,6116349286,80,dR,27034951768,d9,3894727472,17241021734,44020273200,7791157382,38036161198,4783258399,1387097744,3051497208],p [U,c,e,d,x,eE,b,f,j,y,e7,w,bs,A,hO,eL] [12,cd,32823331048,130031995172,8805998977,hz,bz,b6,cE,dv,45367505724,104658621332,2029683190,37034800404,bN,bM],p [U,c,r,e,d,B,z,f,j,y,w,A,di,eM,hP,be] [12,cd,bN,102616172108,123701186744,gM,fM,b6,cE,dv,hk,37034800404,ee,bM,ht,45367505724],p [U,c,r,e,d,B,z,f,j,bl,A,di,eM,dj,dk,hQ] [12,cd,bN,92114446656,73253091708,gM,fM,b6,cE,hk,37034800404,ee,bM,5080589312,dv,ht],p [U,c,r,d,g,b,f,j,y,w,A,cp,d6,be,e9,jF] [4,bH,bL,100572240176,23817180860,br,40,bO,cB,61409632224,12344933468,-2258771929,bP,f0,30704816672,fM],p [U,c,r,g,B,z,f,j,y,w,A,cp,d6,be,e9,fC] [8,3894727472,3051497208,445606379492,84152521364,85827329460,80,dR,d9,177481964380,24689866936,-18183218841,1387097744,30245003816,116072333276,226317358852],p [U,c,r,d,B,z,f,j,y,w,A,cp,d6,be,jG,gm] [4,bH,bL,65539100693,884504905,1721908953,40,bO,cB,30704815552,12344933468,5417432239,bP,f0,16844410861,27260998766],p [b0,c,o,g,b,l,j,bV,bo,t,e8,d3,q,D,bE,dC] [172,74400126844,57597925692,908070893790,297976496452,1720,15378568633,496591203826,526388848786,735884302435,58033896875,522305140675,-214827351020,32233008636,14898822480,8627014879],p [b0,c,o,g,bd,z,l,bq,j,h,bp,q,D,bE,i,gi] [4,eo,el,425171545448,415275706942,ga,40,115262866266,bO,d1,19769546014,-52251962855,eB,10935269058,fj,126198135324],p [b0,c,o,e,g,x,b,l,h,t,q,D,bE,i,gj,cq] [86,37200063422,28798962846,68862514180,469752485178,201200382484,iC,860,160614160634,699009053532,-109393748027,16116504318,5306,143360130876,6001395878,60013953474],p [b0,c,o,e,g,x,b,l,bq,h,bp,t,q,D,i,hR] [2,bb,ba,9277650938,12320141592,fR,bj,20,bG,bD,dU,fO,cc,b9,bJ,b2],p [b0,c,o,e,g,x,b,l,bq,h,bp,t,q,D,i,gn] [2,bb,ba,903610178,3946100832,e1,bj,20,bG,bD,dU,eg,cc,b9,bJ,b2],p [b0,c,o,e,g,bd,x,b,l,h,t,q,D,i,de,jH] [2,bb,ba,3694962404,6737447752,dU,2585568966,bj,20,bD,gJ,cc,b9,bJ,cX,b2],p [b0,c,o,e,g,x,b,l,bq,h,bp,t,q,D,i,hS] [6,cZ,cx,4106503994,11838302496,em,cN,60,bI,dS,4187004462,32019987540,gD,cw,dN,ct],p [b0,c,o,e,g,x,b,l,bq,h,bp,t,q,D,i,iQ] [12,dd,d0,13795701828,34841992672,28074474936,dc,b6,bI,fU,8374008924,69622668920,iy,cY,fS,ct],p [b0,c,o,x,b,l,h,bo,t,q,D,bE,i,d4,cD,cq] [86,37200063422,28798962846,540752134573,iC,860,42385017843,118229142791,285889709372,-120559135707,16116504318,5582699146,25130988085,6001395878,220444993349,174459177194],p [b0,c,o,e,bd,x,b,l,bq,h,t,d3,q,D,i,hR] [2,bb,ba,1721911988,dU,fR,bj,20,bG,bD,10095952224,6160070796,cc,b9,bJ,b2],p [b0,c,o,g,bd,x,b,l,bq,h,t,q,D,i,cD,gn] [2,bb,ba,3946100832,dU,e1,bj,20,bG,bD,eg,cc,b9,bJ,492057976,b2],p [b0,c,o,g,x,b,l,h,t,q,D,bE,i,d4,cD,cH] [2500,0xfbc84ba734,837179152500,3188044243340,7593440504700,4331053727500,25000,4669016297500,0xc2259181938,-3180050824610,468503032500,159180,4167445665000,87229593903,0xf4c1843a17,87229588597],p [b0,c,o,g,bd,x,b,l,bq,h,t,q,D,i,cD,hS] [6,cZ,cx,11838302496,4187004462,em,cN,60,bI,dS,32019987540,gD,cw,dN,80500468,ct],p [b0,c,o,e,g,bd,x,b,l,bq,h,t,q,D,i,iQ] [12,dd,d0,5421692904,34841992672,8374008924,28074474936,dc,b6,bI,fU,69622668920,iy,cY,fS,ct],p [b0,c,o,bd,b,l,h,bp,t,q,D,bE,i,de,d4,ea] [158,68344302566,52909722438,220054704292,iH,1580,iJ,932534641554,166156241516,-319019613203,29609391654,59020210604,iG,472123238796,eW,1216000877008],p [b0,c,o,g,x,b,l,h,bp,bo,t,q,D,i,de,gk] [2,bb,ba,9117247776,1395668954,bj,20,2545313026,dU,1189900012,gJ,cc,b9,2144056520,cX,b2],p [b0,c,o,x,b,l,h,t,q,D,bE,i,d5,cD,bm,cq] [2,bb,ba,25971213308,bj,20,bD,2623865124,-3063361009,b9,259660302,bJ,b2,11771045380,13548495434,10905727378],p [b0,c,o,e,g,x,b,l,h,bp,t,q,D,i,d5,cH] [22,9516295294,7367176542,28781303668,61550864132,51469870716,38113272802,220,41087343418,11165329314,128572008660,-27984444455,4122826686,36673521852,cF,dR],p [b0,c,o,bd,b,l,h,bp,t,q,D,bE,i,de,d5,ea] [158,68344302566,52909722438,220054704292,iH,1580,iJ,932534641554,166156241516,-319019613203,29609391654,59020210604,iG,251606832116,eW,1326259080348],p [b0,c,o,x,b,l,h,t,q,D,bE,i,df,cD,bm,cq] [86,37200063422,28798962846,0xeaab8009fc,iC,860,160614160634,199357954852,-126141829547,16116504318,8374046066,143360130876,6001395878,422414543740,409521794622,411723665394],p [b0,c,o,e,g,x,b,l,h,bp,t,q,D,i,df,cH] [10,g4,3348716610,16032356935,33687238760,23395395780,17324214910,100,f4,6978340770,60345013200,-12720202025,1874012130,16669782660,209351019,fg],p [b0,c,o,bd,b,l,h,bp,t,q,D,bE,i,de,df,ea] [158,68344302566,52909722438,125148909012,iH,1580,iJ,854376927794,252687996036,-302271531683,29609391654,50646169844,iG,268354913636,eW,1257871080808],p [b0,c,o,g,b,l,j,eI,bV,bo,t,e8,d3,q,D,dC] [172,74400126844,57597925692,908070893790,297976496452,1720,479746153,14898822480,496591203826,526388848786,735884302435,58033896875,522305140675,-214827351020,32233008636,8627014879],p [b0,c,o,e,g,x,b,l,fs,bp,bo,t,q,D,dD,dC] [12,dd,d0,34410050090,129027792777,4485600123,dc,b6,eC,10022625603,6840793293,104863446960,-16485460570,cY,cz,bR],p [b0,c,o,cR,d,b,l,bq,y,bV,bp,bo,q,D,dD,gi] [3,1297676631,1004614983,1155054785,7876578444,5197264473,30,18103503960,bR,2831598354,14157101055,7018618734,-8167477415,562203639,b2,20197014150]]
@[reducible] def c13:List FQ.C:=[p [b0,c,o,e,d,g,x,b,l,h,t,q,D,i,gj,cq] [2,bb,ba,1601452214,5306,10924473438,e1,bj,20,bD,fO,cc,b9,bJ,b2,bG],p [b0,c,o,e,d,x,b,l,h,t,d3,q,D,i,ft,cq] [2,bb,ba,2419746065,5306,e1,bj,20,bD,10793786301,5462236719,cc,b9,bJ,b2,bG],p [b0,c,o,e,g,bd,x,b,l,bq,h,t,q,D,i,hR] [2,bb,ba,7881982784,12320141592,dU,fR,bj,20,bG,bD,fO,cc,b9,bJ,b2],p [b0,c,o,d,g,x,b,l,h,t,q,D,i,cD,eF,cq] [2,bb,ba,5306,2550432678,d1,bj,20,bD,eg,cc,b9,bJ,492057976,b2,bG],p [b0,c,o,d,g,x,b,l,h,t,q,D,i,d4,cD,cH] [2,bb,ba,5306,2550432678,6074752616,bj,20,bD,eg,cc,b9,bJ,ct,840976341,ct],p [b0,c,o,g,x,b,l,h,t,q,D,i,d4,cD,eG,cq] [260,112465308020,87066631860,219903644780,943240859480,450429587660,2600,485577694940,1331706491720,-330725252650,48724315380,433414349160,gQ,98858285650,h6,153523709180],p [b0,c,o,g,x,b,l,h,t,q,D,i,d4,cD,eH,cq] [560,242232971120,187528130160,714124121200,1980063089840,970156034960,5600,0xf38217cc50,2988533656080,-712331313400,104944679280,933507828960,5582662004,165687314780,h6,279133843040],p [b0,c,o,e,d,g,x,b,l,h,t,q,D,i,ea,ft] [2,bb,ba,7881982784,5306,10924473438,fR,bj,20,bD,fO,cc,b9,bJ,bG,b2],p [b0,c,o,e,d,g,b,l,y,bV,bo,t,q,D,ea,eF] [2,bb,ba,4187021180,5306,11908590990,bj,20,bA,fR,e1,eg,cc,b9,bG,b2],p [b0,c,o,g,x,ci,b,l,dl,h,t,q,D,i,d4,cH] [80,34604710160,26789732880,102017731600,209351011205,159180,138593719280,800,33638722015,149408521520,426933379440,-101761616200,14992097040,133358261280,2791344267,h6],p [b0,c,o,e,g,b,l,y,bV,bo,t,q,D,d4,ea,eG] [260,112465308020,87066631860,537335155470,1492290527020,450429587660,2600,52163345780,301231492360,636193441120,1331706491720,-330725252650,48724315380,gQ,153523709180,h6],p [b0,c,o,g,x,b,l,dl,h,t,q,D,i,de,ea,eH] [12,dd,d0,15302659740,25122174834,dc,b6,160969100,fU,64040006916,iy,cY,fS,2791331002,8374008924,ct],p [b0,c,o,g,x,b,l,dl,h,bp,t,q,D,i,de,gk] [2,bb,ba,6737447752,1395668954,bj,20,1189900012,bD,dU,gJ,cc,b9,bJ,cX,b2],p [b0,c,o,e,d,g,x,b,l,h,t,q,D,i,ft,cq] [2,bb,ba,7881982784,5306,10924473438,e1,bj,20,bD,fO,cc,b9,bJ,b2,bG],p [b0,c,o,g,x,b,l,dl,h,e7,t,q,D,i,eF,cq] [2,bb,ba,2550432678,6978368100,bj,20,492052670,3735210385,5306,eg,cc,b9,3333953879,b2,bG],p [b0,c,o,g,x,b,l,bq,h,bp,t,q,D,i,jK,gn] [60,25953532620,20092299660,73202516060,149408476460,103945289460,600,50906305580,112056391140,32833942840,302127671840,-76321212150,11244072780,100018695960,451805089,3735215291],p [b0,c,o,g,bd,x,b,l,h,t,d3,q,D,i,d5,cH] [22,9516295294,7367176542,26318915424,11165329314,51469870716,38113272802,220,41087343418,110956034306,17615974354,-27984444455,4122826686,36673521852,cF,dR],p [b0,c,o,g,x,b,l,dl,h,t,q,D,i,d5,eG,cq] [500,216279438500,167435830500,414302962780,1681786109110,866210745500,5000,157904606050,933803259500,2556679691640,-636010101250,93700606500,833489133000,gQ,5582696493,334960463080],p [b0,c,o,g,bd,x,b,l,bq,h,bp,t,q,D,i,hS] [6,cZ,cx,11838302496,4106503994,em,cN,60,bI,dS,80500468,32019987540,gD,cw,dN,ct],p [b0,c,o,g,x,b,l,dl,h,t,q,D,i,d5,eH,cq] [1040,449861232080,348266527440,1326230510800,3600836722420,1801718350640,10400,172126078780,1942310779760,5550133932720,-1322901010600,194897261520,1733657396640,5582662004,5582696493,669920820040],p [b0,c,o,g,bd,x,b,l,bq,h,bp,t,q,D,i,gn] [2,bb,ba,3946100832,903610178,e1,bj,20,bG,bD,492057976,eg,cc,b9,bJ,b2],p [b0,c,o,e,g,bd,x,b,l,h,t,q,D,i,df,cH] [10,g4,3348716610,9054016165,33687238760,6978340770,23395395780,17324214910,100,f4,60345013200,-12720202025,1874012130,16669782660,209351019,fg],p [b0,c,o,g,x,b,l,dl,h,t,q,D,i,df,eG,cq] [380,164372373260,127251231180,317103303780,1290997492310,658320166580,3800,128381445850,709690477220,1944193091680,-483367676950,71212460940,633451741080,gQ,4187023033,265176949260],p [b0,c,o,g,x,b,l,dl,h,t,q,D,i,df,eH,cq] [800,346047101600,267897328800,0xed874e78a0,2819259488820,1385937192800,8000,168906696780,1494085215200,4269333794400,-0xeceea65cd0,149920970400,1333582612800,5582662004,4187023033,558267261600],p [b0,c,o,e,g,bd,b,l,j,h,t,e8,cQ,eK,i,bE] [2,bb,ba,33616918142,223632979474,151960979876,bj,20,b4,bD,45234112640,bD,-8618793021,b9,bJ,bD],p [b0,c,o,g,bd,x,ci,b,l,h,bo,t,cQ,eK,i,dD] [6,cZ,cx,49682486852,16748065602,1395675860,bU,cN,60,6938118266,4267520848,40394028300,-6236447755,cw,5734348748,b4],p [b0,c,o,e,g,bd,x,ci,b,l,eI,bo,t,cQ,eK,dC] [4,eo,el,9216605407,40008570955,479746153,3030437757,gO,ga,40,cz,6467284811,32093353272,-5018298682,eB,bC],p [b0,c,o,e,g,bd,x,ci,b,l,eI,bo,t,dB,gh,iO] [18,7786059786,6027689898,8471376713,151047786739,33557179283,21361157647,3314725240,31183586838,180,2311583975,32613776077,110714543220,16964752985,3373221834,bC],p [I,c,r,bd,b,f,bV,cG,w,eN,d7,hT,A,iR,ed,i] [3,1297676631,1004614983,243809575,5197264473,30,7316566884,20197014150,16783398678,b2,562203639,2831598354,9078292089,et,11167130270,fW],p [I,r,e,d,b,z,f,j,bv,h,bf,W,w,q,bB,dg] [2,ba,1014284214,9469670684,fp,f8,20,b4,fj,bA,bb,15008430020,gc,ds,b9,eU],p [I,c,r,g,B,z,f,j,y,w,q,bB,hU,A,be,jM] [4,eo,el,179808962680,29841946328,36771632292,40,bO,cB,70314884876,-7548650833,eB,51712484444,12104389452,14940852152,94550932356],p [I,c,r,d,b,z,f,j,y,w,q,bB,hU,A,be,jN] [4,eo,el,65803738864,6119846208,809839756,40,bO,cB,34353092340,1441797301,eB,15750691908,12104389452,14940852152,13334445252]]
@[reducible] def c14:List FQ.C:=[p [I,r,e,d,b,z,f,j,bv,h,bf,w,co,q,bB,dh] [2,ba,1014284214,19567424180,fp,f8,20,b4,fj,bA,bb,gc,eU,ds,b9,4910676524],p [I,e,d,b,z,f,j,h,bl,bf,W,w,co,hN,gl,J] [2,7682197278,12899511116,fp,f8,20,b4,bA,fj,bb,4910676524,1619002938,eU,959110513,b9,ba],p [I,c,d,x,eE,b,f,j,y,bV,e7,w,bs,A,hO,eL] [2,bb,17954380974,776735205,fH,bj,20,b4,bA,702225270,8172651346,17473851562,330593530,hs,ba,b9],p [I,c,r,e,d,b,z,f,j,y,w,A,di,eM,hP,be] [2,bb,ba,11112037710,19567424180,fp,f8,20,b4,bA,gc,hs,ds,b9,eU,d1],p [I,c,r,e,d,b,z,f,j,bl,A,di,eM,dj,dk,hQ] [2,bb,ba,9301200216,11280508178,fp,f8,20,b4,gc,hs,ds,b9,816489926,bA,eU],p [I,c,r,e,d,b,z,f,j,y,w,A,cp,d6,be,e9] [2,bb,ba,11112037710,19567424180,fp,f8,20,b4,bA,gc,hs,ds,b9,d1,eU],p [bg,c,d,eE,b,l,j,y,bV,e7,bo,t,hJ,f,J,ci] [2,cb,5216668381,160,bT,20,b4,bA,987773061,5954294695,987772901,8410339940,-5035141940,ca,bX,bY],p [bg,c,o,bi,e,g,x,b,l,h,gg,bp,t,cQ,d8,i] [6,cy,cf,cg,22422951164,54070600946,4078120788,cW,60,12087909306,b4,26501069552,41979104220,-6567703855,ch,17583372396],p [bg,c,o,bi,d,b,l,j,y,h,cG,bp,hK,hL,hM,jO] [4,en,ek,ez,39162606352,br,40,bO,548877403,253635609,13376863654,30704815072,3443818146,13884134872,3471033722,eA]]
@[reducible] def c15:List FQ.C:=[p [bk,c,o,e,d,g,x,b,l,jP,h,jQ,t,q,D,i,eF] [4,bH,bL,60243864436,691248444,4737565844,9539808068,br,40,bI,cA,bI,21165008604,dM,bP,dA,b4],p [U,r,cR,d,b,f,j,y,bt,bV,b1,cG,bf,W,w,d7,dg] [2,762874302,2999978052,14148324242,bT,20,57214765,bA,221919927,3558705333,221919927,10454196506,973681868,8148357626,18574305755,346774436,6673571246],p [U,r,d,g,bc,B,z,f,j,y,b1,bf,W,w,hV,d7,dm] [60,fV,643988230356,527743549592,fF,126300333588,138861394308,600,eC,fI,fo,29210456040,209735376948,460572233280,4339418979,fE,182849461464],p [U,r,g,bc,B,z,f,j,y,b1,bf,W,w,q,bB,dm,iS] [48,18308983248,357796016638,278986030646,165439089906,175487938482,480,6699232608,9630156144,60490007632,23368364832,554181239772,46463671446,60638706093,8322586464,339476038278,321994115178],p [U,r,e,d,bc,B,z,f,j,y,b1,bf,w,q,bB,dm,hU] [6,f6,56269944575,36093595387,236926345,9134443743,10390549815,60,bh,cn,cA,fX,7265226832,1807117014,eV,7798177299,17477948079],p [U,r,d,b,f,bt,bv,h,bl,b1,bf,w,co,dE,dn,gl,dB] [4,bL,55611196624,br,40,bO,8563425328,cB,3279242404,bO,bH,33754939576,10397569732,2491854640,22281547372,bP,5455957313],p [U,r,d,b,f,bt,bv,h,bl,b1,bf,W,w,co,dn,hW,V] [4,bL,53119341984,br,40,bO,6071570688,cB,5771097044,bO,bH,2491854640,31263084936,12889424372,22281547372,3375310697,bP],p [U,r,d,b,f,bt,bv,h,bl,b1,bf,w,co,dE,dn,cr,bB] [4,bL,55611196624,br,40,bO,8563425328,cB,3279242404,bO,bH,33754939576,10397569732,2491854640,22281547372,3375310697,bP],p [U,c,e,d,B,z,f,j,bv,h,W,w,bs,J,iT,gp,dF] [6,fX,20833175810,31375683128,5520209715,hz,60,bh,cs,cn,42432420286,25224047518,ee,f6,f1,eV,f1],p [U,c,e,d,B,z,f,j,bv,h,W,w,bs,iU,cI,gq,dF] [6,fX,20833175810,31375683128,5520209715,hz,60,bh,cs,cn,42432420286,25224047518,ee,f1,f6,eV,f1],p [U,c,e,d,B,z,f,j,bv,h,W,w,bs,iV,cI,eL,dF] [6,fX,20833175810,31375683128,5520209715,hz,60,bh,cs,cn,42432420286,25224047518,ee,f1,f6,eV,f1],p [U,e,d,b,f,j,y,cG,bf,w,iW,bs,gr,iX,dh,iY,dF] [1,2462853209,9305226366,fT,10,b2,bC,3780625477,hj,5213350679,1521853548,38317738,2015745605,hf,1007002787,gV,901598805],p [U,c,g,B,z,f,j,y,b1,W,w,cS,hX,M,cQ,J,iZ] [12,cd,320192569410,111106280138,27791162822,b6,cE,dv,f0,79037532872,135028111386,42913664730,107331371726,-58036166638,28576097989,bN,bM],p [U,c,r,g,B,z,f,j,h,b1,W,cS,M,di,eM,hY,hZ] [36,17526273624,13731737436,62749277728,172199015392,528804352,360,5024424456,7222617108,40552427652,149207301564,89603423736,-130155851388,24737166683,6241939848,365946763704,331869806188],p [U,c,e,d,g,B,z,f,j,y,b1,W,cS,M,i0,J,bK] [60,29210456040,hp,hC,hy,h2,h9,600,eC,fI,fo,180524920908,fF,gC,dZ,fV,fE],p [U,c,r,d,B,f,j,y,W,cS,M,cp,d6,i1,be,eO,bm] [2,973681868,762874302,4417691236,7372455358,20,b4,bA,1618690648,3895578691,-3895578691,818403381,346774436,22913658730,cA,19247986467,3213910918],p [U,c,r,g,B,z,f,j,bv,W,M,cp,d6,dk,eP,fC,jU] [24,11684182416,9154491624,94445387816,74975599712,80000024000,240,3349616304,90735011448,96665434640,-85367517724,11162714003,4161293232,4815078072,85367517724,61138665692,184228893312],p [U,c,r,e,d,b,f,j,bv,M,A,cp,d6,gm,bm,bu,jV] [16,7789454944,6102994416,126831827268,195171056384,3349616192,160,gR,52464877512,4012565060,57404863992,9556650843,2774195488,106467474716,150369805456,cB,52464877512],p [U,c,cR,g,bc,b,f,j,b1,W,M,b7,b5,J,V,bu,eQ] [4,bH,48320378735,161950678146,17803822291,br,40,cz,4372073126,30000574836,-21172754152,48792764096,-4265054459,bL,bP,bC,80028335552],p [U,c,e,d,b,f,w,M,A,b5,J,V,bu,be,dp,gB,cJ] [40,19473637360,6736151420,1493430684744,8374040480,400,375924513640,fo,274674353760,73077449775,15257486040,6935488720,f0,104929755024,52464877512,9539808068,987560752580],p [U,c,g,b,f,w,M,ce,A,b5,J,V,bu,bF,be,dp,eR] [8,3894727472,337873565124,1674808096,80,413058467852,5582693840,108995508924,471837290312,-128783752251,3051497208,1387097744,dR,128075125060,24801874232,dw,452403282852],p [U,c,e,d,b,f,w,M,A,b5,J,V,bu,bF,be,dp,cJ] [1,hj,1360879794,25887997437,fT,10,9398112841,697836730,4481906827,932579238,hf,gV,b2,2384952017,3100234279,cz,11571782721],p [U,c,g,b,f,j,w,M,ce,A,b5,J,V,bu,bF,be,eR] [32,15578909888,1181257082140,g9,320,dw,1481996693052,hD,374467761164,1612680772640,-448971399769,12205988832,5548390976,d9,479397516188,104929755024,1659403856388],p [U,c,e,d,b,f,w,M,A,b5,J,V,bu,bF,be,cJ,i2] [1,hj,1360879794,25887997437,fT,10,9398112841,697836730,4481906827,932579238,hf,gV,b2,2384952017,3100234279,11571782721,cz],p [U,c,e,d,b,f,bt,w,M,A,b5,J,V,bF,be,cJ,i3] [1,hj,1919149178,14862177103,fT,10,b2,9398112841,b2,3365368059,513877200,hf,gV,3501490785,3379368971,5430819497,bC],p [U,c,b,f,j,bl,W,w,bn,M,b5,J,V,bu,dj,eP,eO] [32,15578909888,g9,320,dw,250529690733,46723083748,50209920179,146850677649,220960079552,-34120435672,12205988832,5548390976,d9,145599935709,227617083515,350304412006],p [U,c,e,d,b,f,bt,bl,M,ce,A,b5,J,V,bu,dj,e9] [4,bH,62797087736,7154967915,br,40,cz,g0,gO,6110184224,39507235156,iz,bL,bP,bC,24476231986,18511121340],p [U,c,g,bc,b,f,h,M,b7,A,b5,J,V,i,cK,cT,eQ] [4,bH,72163352188,6402836366,br,40,cA,-2151368945,27438950888,8042195578,dM,bL,bP,dA,1460120501,b4,29244695051],p [U,c,b,f,h,w,M,A,b5,J,V,i,cK,cT,bF,i4,bm] [124,60368275816,25959525488,1240,234398779574,570747587140,1303899946492,2990492830492,-494971556859,47298206724,21500015032,209520876202,878950319432,42494962706,497848624460,67683574508,594618405144],p [U,c,e,d,b,f,h,w,M,A,b5,J,V,i,cK,bF,i5] [4,bH,8234866096,76755059316,br,40,cA,g0,7791157382,27927248232,-2258771929,bL,bP,dA,7791157382,22913659290,bO],p [U,c,d,bc,b,f,h,bn,M,A,b5,J,V,i,cL,dG,bm] [36,17526273624,204973512118,17807014026,7536636432,360,68051258586,111300900954,290973566556,247847930508,-45451069641,13731737436,6241939848,60828641478,95718583934,2512212228,484294890770],p [U,c,e,g,b,f,h,w,bn,M,A,b5,J,V,i,dH,dI] [12,cd,gP,gG,bz,b6,cO,gI,hw,gW,iB,-23524397307,bN,bM,cs,f9,cE]]
@[reducible] def c16:List FQ.C:=[p [U,c,r,e,d,b,f,bt,b1,w,bn,M,b7,A,cr,d8,bu] [4,bH,bL,23894450960,21376109571,br,40,cz,4372073126,18593214782,10422067794,28254912652,3656790864,27166487596,4980336721,bP,bC],p [U,c,r,e,d,g,b,f,h,M,b7,A,cr,d8,i,cK,cT] [12,cd,bN,77697899200,39280881004,59366532548,bz,b6,cO,22790588216,43035971660,hE,fL,bM,cs,14416547456,bh],p [U,c,r,d,b,f,h,w,bn,b7,ce,A,cr,d8,i,cL,dG] [12,cd,bN,84108345727,bz,b6,cO,41415853721,bI,26057983712,14186641028,hE,fL,bM,cs,16122352957,bh],p [U,c,r,e,g,b,f,h,w,bn,M,A,cr,d8,i,dH,dI] [12,cd,bN,gP,gG,bz,b6,cO,gI,hw,gW,iB,23524397307,bM,cs,f9,cE],p [U,c,r,e,d,b,f,bt,b1,w,bn,M,b7,A,bB,cM,bu] [4,bH,bL,23894450960,21376109571,br,40,cz,4372073126,18593214782,10422067794,28254912652,3656790864,27166487596,bP,4980336721,bC],p [U,c,r,e,d,bc,b,f,h,M,b7,A,bB,cM,i,cK,cT] [12,cd,bN,62856266063,54122514141,14841633137,bz,b6,cO,22790588216,28194338523,hE,bM,fL,cs,29258180593,bh],p [U,c,r,d,b,f,h,w,bn,b7,ce,A,bB,cM,i,cL,dG] [12,cd,bN,84108345727,bz,b6,cO,41415853721,bI,26057983712,14186641028,hE,bM,fL,cs,16122352957,bh],p [U,c,r,e,g,b,f,h,w,bn,M,A,bB,cM,i,dH,dI] [12,cd,bN,gP,gG,bz,b6,cO,gI,hw,gW,iB,bM,23524397307,cs,f9,cE],p [U,r,e,d,g,B,z,f,j,y,b1,cS,M,bw,bx,bK,i6] [60,fV,hp,hC,hy,h2,h9,600,eC,fI,fo,fF,gC,-209735376948,-29210456040,fE,dZ],p [U,e,d,g,B,z,f,j,y,b1,cS,M,bw,bx,bK,i7,J] [60,hp,hC,hy,h2,h9,600,eC,fI,fo,fF,gC,-209735376948,-29210456040,fE,dZ,fV],p [U,r,e,d,b,f,j,b1,w,bn,M,b7,bw,bx,bK,cj,bu] [12,bN,74544481928,100607724075,bz,b6,dQ,13116219378,47196257202,26616868679,69743810454,13116219378,64212855388,iA,bM,12795163377,bR],p [U,r,e,d,bc,b,f,h,M,b7,bw,bx,bK,cj,i,cK,cT] [12,bN,62856266063,54122514141,14841633137,bz,b6,cO,22790588216,28194338523,76773885628,iA,bM,fL,cs,29258180593,bh],p [U,r,d,b,f,j,h,bn,M,b7,bw,bx,bK,cj,i,cL,dG] [644,245645525244,6266078455484,134822051728,6440,67180621444,1217361403594,440857028572,1209067338816,1980707819588,2328715290196,-313525561496,111661368392,477166027469,0xfd5b3335d6,1643439114948,11350374690],p [U,r,e,g,b,f,h,w,bn,M,bw,bx,bK,cj,i,dH,dI] [12,bN,gP,gG,bz,b6,cO,gI,hw,gW,121435436348,iA,bM,23524397307,cs,f9,cE],p [U,r,e,d,g,B,z,f,j,y,b1,cS,M,cU,cV,bK,i8] [60,fV,hp,hC,hy,h2,h9,600,eC,fI,fo,fF,gC,-199998558268,9736818680,fE,dZ],p [U,e,d,B,z,f,j,y,b1,bn,cS,b7,cU,cV,bK,j0,J] [72,635099764184,270531418152,91052481198,27873633414,720,10048848912,14445234216,90735011448,43287023924,39126060324,79482584538,25692341896,11684182416,12483879696,-7158047853,27463474872],p [U,r,e,d,b,f,bt,h,b1,w,bn,M,b7,cU,cV,bK,i9] [12,bN,75695917940,26209588896,bz,b6,cE,dv,13517475884,39328127600,21234790732,51861704464,14982937652,51924318932,bH,bM,10125932091],p [U,r,e,d,g,B,z,f,j,y,b1,bf,cS,M,b7,fu,bK] [6,f6,47301153662,26577434232,25676661348,6764140049,5532385453,60,bh,cn,cA,907037626,1243930334,-8805181288,11849706073,2014007978,eV],p [I,r,cR,bc,b,f,y,bt,bV,cG,bf,W,w,eN,d7,dg,jZ] [2,ba,17903598745,et,bj,20,gL,et,3900036284,11509326156,bb,23715771320,db,11571983,b9,14451424146,8652992022],p [I,c,r,e,bc,gs,b,f,bt,cG,w,eN,d7,hT,A,iR,bm] [24,10381413048,8036919864,123529263955,fW,47541608892,41578115784,240,fW,92052651948,57449361734,bC,4497629112,66616491552,72626336712,gL,168105346450],p [I,c,r,d,bd,b,f,y,bt,bV,b1,cG,w,d7,hT,A,l0] [1,ey,eu,7583739996,1291434387,1732421491,10,bC,b2,2299288282,b2,5615799282,7967111108,er,3176943654,3026097363,11571983],p [I,r,cR,d,b,f,y,bt,bV,b1,cG,w,eN,d7,dg,bw,bx] [2,ba,9006187980,8408573279,bj,20,gL,et,4633292513,et,11509326156,18551806939,11571983,b9,5798432124,-6409787276,-865117754],p [I,r,d,bd,gs,b,f,y,bt,b1,cG,w,eN,d7,dg,cU,cV] [6,cx,25225719837,27018563940,13899877539,cN,60,370586742,733256229,733256229,20628100929,28636856877,34715949,cw,17395296372,-18364244074,bb],p [I,r,cR,d,gs,b,f,y,bt,b1,cG,w,eN,d7,dg,j1,fu] [2,ba,9006187980,8408573279,4633292513,bj,20,gL,et,et,6876033643,18551806939,11571983,b9,5798432124,5544669522,bb],p [I,r,e,d,g,bc,B,z,f,j,y,b1,bf,W,hV,d7,dm] [30,dO,dT,e6,dX,e2,dV,e4,bS,bU,bZ,e0,12976766310,103953408348,759972549,e3,hF],p [I,r,cR,g,bc,B,z,f,j,y,b1,bf,W,q,bB,dm,iS] [6,cx,2393257564,31081773030,28883645144,9605477054,20000006000,60,bh,cn,d1,cZ,57146911524,6554902165,cw,36354071220,30296858212],p [I,c,r,e,d,B,z,f,j,bv,bl,W,q,bB,dm,dk,eP] [10,g4,3348716610,46506001080,30296858212,5910175686,23234390596,100,bG,36308564354,1043566026,30325547346,5875360573,1874012130,30293260488,2006282530,30293260488],p [I,r,e,d,g,bc,B,z,f,j,y,b1,q,bB,dm,bw,bx] [30,dO,dT,e6,dX,e2,dV,e4,bS,bU,bZ,e0,da,e3,hF,iw,ix],p [I,r,e,d,g,bc,B,z,f,j,y,b1,q,bB,dm,cU,cV] [30,dO,dT,e6,dX,e2,dV,e4,bS,bU,bZ,e0,da,e3,hF,-99627819578,g4],p [I,r,e,d,g,bc,B,z,f,j,y,b1,q,bB,dm,j1,fu] [30,dO,dT,e6,dX,e2,dV,e4,bS,bU,bZ,e0,da,e3,hF,90976642038,12976766310],p [I,r,d,bd,b,f,y,bt,bl,b1,bf,w,co,dE,dn,gl,dB] [2,ba,19766056556,1136923746,bj,20,bA,b4,6633022000,b4,bb,10747145244,5187076972,1166810336,11231598564,b9,2831043607],p [I,r,d,bd,b,f,y,bt,bl,b1,bf,w,co,dE,dn,hW,V] [2,ba,19766056556,1136923746,bj,20,bA,b4,6633022000,b4,bb,10747145244,5187076972,1166810336,11231598564,1706636329,b9]]
@[reducible] def c17:List FQ.C:=[p [I,r,d,bd,b,f,y,bt,bl,b1,bf,w,co,dE,dn,cr,bB] [2,ba,19766056556,1136923746,bj,20,bA,b4,6633022000,b4,bb,10747145244,5187076972,1166810336,11231598564,1706636329,b9],p [I,c,e,d,b,z,f,j,bv,h,W,w,bs,J,iT,gp,dF] [1,ey,507142107,4569538577,hq,fH,10,b2,bJ,bC,7071656133,4143458001,ds,eu,f7,er,f7],p [I,c,e,d,b,z,f,j,bv,h,W,w,bs,iU,cI,gq,dF] [1,ey,507142107,4569538577,hq,fH,10,b2,bJ,bC,7071656133,4143458001,ds,f7,eu,er,f7],p [I,c,e,d,b,z,f,j,bv,h,W,w,bs,iV,cI,eL,dF] [1,ey,507142107,4569538577,hq,fH,10,b2,bJ,bC,7071656133,4143458001,ds,f7,eu,er,f7],p [I,e,d,b,z,f,j,y,eJ,bf,w,bs,gr,iX,dh,iY,dF] [1,3281381365,3182418948,hq,fH,10,b2,bC,1867606519,ey,1369218743,ds,1387119629,eu,994762714,er,897075300],p [I,c,g,bc,B,z,f,j,y,b1,W,w,hX,M,cQ,J,iZ] [6,cZ,96190174542,18385816146,18906677270,29301206216,60,bh,cn,d1,33555900266,27903600648,38401429646,-25856242222,11205502273,cx,cw],p [I,c,r,g,B,z,f,j,h,b1,W,cS,M,di,eM,hY,hZ] [1,ey,eu,1748081319,3250143851,34872316,10,b2,bC,1111318844,4144233351,2473846513,-3585165357,680175942,er,7124446621,6198047774],p [I,c,e,d,g,bc,B,z,f,j,y,b1,W,M,i0,J,bK] [30,12976766310,dT,e6,dX,e2,dV,e4,bS,bU,bZ,e0,90976642038,gF,da,dO,e3],p [I,c,r,d,B,f,j,y,W,cS,M,cp,d6,i1,be,eO,bm] [1,ey,eu,2118020740,2208569639,10,b2,bC,914893767,1970495565,-1970495565,411064310,er,8385813146,bD,6621095673,1516130581],p [I,c,r,g,B,z,f,j,bv,W,w,M,cp,d6,dk,eP,fC] [12,dd,d0,177439496932,37813354540,58602412432,b6,cE,44822556456,67111800532,55807201296,-51712484444,3210289723,cY,dv,51712484444,76802859292],p [I,c,r,e,d,b,f,j,bl,W,M,cp,d6,dj,dk,eP,gm] [4,eo,el,18602400432,33070326036,ga,40,bO,g0,2836462700,-7470426076,3511863759,eB,22651599212,cB,d1,23234390596],p [I,c,cR,g,bc,b,f,j,b1,W,bn,b7,b5,J,V,bu,eQ] [12,dd,66297605133,233777131930,34771321613,dc,b6,dQ,fJ,23282121564,14898822480,83404979100,-12909049260,d0,cY,bR,140013052704],p [I,c,d,b,f,w,M,ce,A,b5,J,V,bu,be,dp,gB,cJ] [100,43255887700,3536432443528,173242149100,1000,939811284100,244358776180,115196248560,1252112282900,80380202435,33487166100,18740121300,48871755236,235652142728,175424195644,34915020636,2506064408180],p [I,c,g,b,f,w,M,ce,A,b5,J,V,bu,bF,be,dp,eR] [8,3460471016,258176394996,13859371928,80,333361297724,5582693840,90619162132,397850815112,-105798417805,2678973288,1499209704,dR,109335478756,24438574720,dw,360158249380],p [I,c,d,b,f,w,M,b7,A,b5,J,V,bu,bF,be,dp,cJ] [4,eo,86058798332,ga,40,28471723764,bI,2280181900,17687083292,3167721955,el,eB,bO,7077976412,12219287360,gR,44188598740],p [I,c,g,b,f,j,w,M,ce,A,b5,J,V,bu,bF,be,eR] [32,13841884064,862468401628,55437487712,320,dw,1163208012540,hD,300962373996,1316734871840,-357030061985,10715893152,5996838816,d9,404438930972,103476556976,1290423722500],p [I,c,e,d,b,f,M,A,b5,J,V,bu,bF,be,cJ,bm,i2] [2,bb,15375952832,29933628234,bj,20,bG,8843541646,1868883715,ba,b9,b4,e1,6109643680,23234390320,db,715282262],p [I,c,e,d,b,f,bt,M,A,b5,J,V,bF,be,cJ,bm,i3] [2,bb,16492491600,7881987566,bj,20,b4,b4,6610464110,1031479639,ba,b9,6912156692,fj,10952463872,db,bA],p [I,c,b,f,j,bl,w,bn,M,A,b5,J,V,bu,dj,eP,eO] [32,13841884064,55437487712,320,dw,255830577245,44909033667,128837630369,222413277600,26311149340,-34424131360,10715893152,5996838816,d9,152354020269,172124743627,240772930278],p [I,c,e,d,b,f,bt,bl,M,ce,A,b5,J,V,bu,dj,e9] [20,8651177540,253110063568,4405181215,34648429820,200,1788205655,iD,6803911980,30732570876,197060054724,-25091493410,6697433220,3748024260,1003141265,123289408710,91829007676],p [I,c,g,bc,b,f,h,M,b7,A,b5,J,V,i,cK,cT,eQ] [4,eo,47794224524,3306944886,ga,40,d1,2533542631,21346668972,17171474714,-5088080810,el,eB,fj,3049140597,b4,15553259835],p [I,c,b,f,h,w,M,A,b5,J,V,i,cK,cT,bF,bm,i4] [62,26818650374,107410132442,620,115791604178,186852521952,538505591405,1264629219316,-202133321845,20762042982,11618875206,103352652492,371971644855,16653394655,270486960111,395830474190,24653613858],p [I,c,e,d,b,f,h,M,A,b5,J,V,i,cK,bF,bm,i5] [2,bb,16771626292,16535163018,bj,20,bD,3940991130,13934176986,-1148366945,ba,b9,bJ,3940991130,11411417206,db,b4],p [I,c,d,b,f,y,w,M,A,b5,J,V,cT,bF,ed,l1,be] [2,bb,48791619138,bj,20,bA,38118284652,13464676100,32981546926,cc,ba,b9,b2,28817084436,-19322058970,gJ,d1],p [I,c,d,bc,b,f,h,bn,M,A,b5,J,V,i,cL,dG,bm] [6,cZ,12815451668,2831598354,cN,60,dS,18595562598,48768069060,41310471906,gD,cx,cw,dN,9917027242,cF,74679745048],p [I,c,e,g,b,f,h,w,bn,M,A,b5,J,V,i,dH,dI] [6,cZ,hg,hH,cN,60,dS,hx,hb,e5,63641247266,-11819141595,cx,cw,dN,em,bh],p [I,c,r,e,d,b,f,bt,b1,w,bn,M,b7,A,cr,d8,bu] [12,dd,d0,34649508496,46396432233,dc,b6,dQ,fJ,56687893126,31447853138,85491336980,10788722836,81504429764,15054896046,cY,bR],p [I,c,r,e,d,g,b,f,h,M,b7,A,cr,d8,i,cK,cT] [2,bb,ba,6837892388,3530947502,9773322254,bj,20,bD,3858981288,7142386984,13770157302,2544040405,b9,bJ,2463307828,b2],p [I,c,r,d,b,f,h,w,bn,b7,ce,A,cr,d8,i,cL,dG] [12,dd,d0,38691890837,dc,b6,fU,33519765795,bI,25694684200,14368290784,82620943812,15264242430,cY,fS,6773066983,bh],p [I,c,r,e,g,b,f,h,w,bn,M,A,cr,d8,i,dH,dI] [6,cZ,cx,hg,hH,cN,60,dS,hx,hb,e5,63641247266,11819141595,cw,dN,em,bh],p [I,c,r,e,d,b,f,bt,b1,w,bn,M,b7,A,bB,cM,bu] [12,dd,d0,34649508496,46396432233,dc,b6,dQ,fJ,56687893126,31447853138,85491336980,10788722836,81504429764,cY,15054896046,bR],p [I,c,r,e,d,g,b,f,h,M,b7,A,bB,cM,i,cK,cT] [2,bb,ba,6837892388,3530947502,9773322254,bj,20,bD,3858981288,7142386984,13770157302,b9,2544040405,bJ,2463307828,b2]]
@[reducible] def c18:List FQ.C:=[p [I,c,r,d,b,f,h,w,bn,b7,ce,A,bB,cM,i,cL,dG] [12,dd,d0,38691890837,dc,b6,fU,33519765795,bI,25694684200,14368290784,82620943812,cY,15264242430,fS,6773066983,bh],p [I,c,r,e,g,b,f,h,w,bn,M,A,bB,cM,i,dH,dI] [6,cZ,cx,hg,hH,cN,60,dS,hx,hb,e5,63641247266,cw,11819141595,dN,em,bh],p [I,r,e,d,g,bc,B,z,f,j,y,b1,M,bw,bx,bK,i6] [30,dO,dT,e6,dX,e2,dV,e4,bS,bU,bZ,e0,gF,iw,ix,e3,da],p [I,e,d,g,bc,B,z,f,j,y,b1,M,bw,bx,bK,i7,J] [30,dT,e6,dX,e2,dV,e4,bS,bU,bZ,e0,gF,iw,ix,e3,da,dO],p [I,r,e,d,b,f,j,b1,w,bn,M,b7,bw,bx,bK,cj,bu] [12,d0,37510637544,82875827595,dc,b6,dQ,fJ,48104505982,26798518435,70470409478,fJ,64869207048,-5190706524,cY,12909049260,bR],p [I,r,e,d,g,b,f,h,M,b7,bw,bx,bK,cj,i,cK,cT] [2,ba,6837892388,3530947502,9773322254,bj,20,bD,3858981288,7142386984,12905039548,-865117754,b9,2544040405,bJ,2463307828,b2],p [I,r,d,b,f,j,h,bn,M,b7,bw,bx,bK,cj,i,cL,dG] [1610,539143374210,9379334526154,2789198600510,16100,153249276294,3006846495590,1420427006750,3904010266420,4584609975860,6301909468300,-696419791970,301715952930,1281706144555,2683835008260,2492936721770,35727075383],p [I,r,e,g,b,f,h,w,bn,M,bw,bx,bK,cj,i,dH,dI] [6,cx,hg,hH,cN,60,dS,hx,hb,e5,61045894004,-2595353262,cw,11819141595,dN,em,bh],p [I,r,e,d,g,bc,B,z,f,j,y,b1,M,cU,cV,bK,i8] [30,dO,dT,e6,dX,e2,dV,e4,bS,bU,bZ,e0,gF,-99627819578,g4,e3,da],p [I,e,d,bc,b,z,f,j,y,b1,bn,M,b7,cU,cV,bK,J] [24,124437122739,83474738125,18042533347,14017309104,27560806680,240,3349616304,4815078072,29881704304,12822720147,-9456077210,21357444290,-4497640328,3460471016,4497629112,8036919864],p [I,r,e,d,b,f,y,bt,b1,w,bn,M,b7,cU,cV,bK,i9] [6,cx,14515958706,9053924280,cN,60,cn,bh,d1,25735779274,11510733256,27899177768,5795617924,26181771182,bb,cw,5119908987],p [I,r,e,d,g,bc,b,z,f,j,y,b1,bf,M,b7,fu,bK] [3,1004614983,13951800324,12037182284,12822720147,652476650,1752163638,3445100835,30,cF,bR,bD,302912713,-4387689688,5875360573,994763918,562203639],p [bg,c,o,bi,e,g,x,bc,b,l,j,bo,t,q,V,cu,bu] [172,64218970576,55137822764,22066230364,478259094300,1854517953118,89366128099,63069461511,36008374064,1720,15378568633,255373825353,1480122855532,-234394488492,24188921236,19934387116,8627014879],p [bg,c,o,bi,e,g,z,l,cC,j,h,bp,q,V,cu,i,j2] [1,373366108,320568737,128292037,65657235377,62932537987,fT,10,23819233429,b2,1735516859,71493246780,-10619958495,140633263,1840192365,1534888606,25659425794],p [bg,c,o,bi,e,g,x,b,l,cC,h,t,q,V,cu,i,j3] [42,fN,fK,g5,52019770000,265070375046,27424731352,gf,420,28748085578,hB,359204699844,fD,g8,g6,hu,h8],p [bg,c,o,bi,x,b,l,cC,h,bo,t,q,V,cu,i,gu,cD] [14,5227125512,4487962318,1796088518,28663075165,2930914168,140,28656899146,5670326167,18626909859,47159880028,-19885700763,1968865682,652243514,2861530625,976971422,36142962241],p [bg,c,o,bi,bd,b,l,h,bp,t,q,V,cu,i,fv,gu,eb] [158,58991845064,50649860446,20270141846,120470008642,33077459896,1580,iI,836368119508,264031850364,-324324516899,22220055554,57311123802,iF,433801079840,eW,1141065645898],p [bg,c,o,bi,g,x,b,l,h,bo,t,q,V,cu,i,fv,j4] [42,fN,fK,g5,219649120366,5330059079,gf,420,36422993016,36468715062,270716214782,fD,g8,g6,27996606390,44244242531,h8],p [bg,c,o,bi,e,g,x,b,l,cC,h,t,q,V,cu,i,ia] [42,fN,fK,g5,183910911970,265070375046,27424731352,gf,420,28748085578,hB,359204699844,fD,g8,g6,hu,h8],p [bg,c,o,bi,e,g,x,b,l,cC,h,t,q,V,cu,i,ib] [42,fN,fK,g5,8056056010,89215519086,86043016672,gf,420,28748085578,hB,241968129204,fD,g8,g6,hu,h8],p [bg,c,o,bi,e,g,x,b,l,h,t,q,V,cu,i,ic,eS] [4610,1721217757880,1477821877570,591426290570,5859704899050,0xd7537a656c6,9402108027540,965108165320,46100,8000732719990,29061198089900,-6283830998865,648319342430,82651380920,7075836473660,88488485062,233214247468],p [bg,c,o,bi,e,g,x,b,l,cC,h,t,q,V,cu,i,ie] [42,fN,fK,g5,17825770230,89215519086,86043016672,gf,420,18978371358,hB,241968129204,fD,g8,g6,hu,fg],p [bg,c,o,bi,e,g,x,b,l,cC,h,t,q,V,cu,i,ig] [84,31362753072,26927773908,10776531108,74730397340,256588751932,172086033344,ep,840,18417314276,145783416156,523015115288,-113731510738,11813194092,eX,128930642904,fg],p [bg,c,o,bi,bd,b,l,h,bp,t,q,V,cu,i,fv,ic,eb] [158,58991845064,50649860446,20270141846,120470008642,33077459896,1580,iI,836368119508,264031850364,-324324516899,22220055554,57311123802,iF,213284673160,eW,1251323849238],p [bg,c,o,bi,e,g,x,b,l,h,t,q,V,cu,i,ih,eS] [2100,784068826800,673194347700,269413277700,2780130431505,7335584512100,4302150833600,439637125200,21000,3644585403900,0xc4f8d30db9c,-2843287768450,295329852300,28052854100,3223266072600,44244242531,102301470769],p [bg,c,o,bi,bd,b,l,h,bp,t,q,V,cu,i,fv,ih,eb] [158,58991845064,50649860446,20270141846,25564213362,33077459896,1580,iI,758210405748,350563604884,-307576435379,22220055554,48937083042,iF,230032754680,eW,1182935849698],p [bg,c,o,bi,e,d,g,x,bc,b,l,bt,bo,t,q,V,bu] [4,en,ek,ez,9744964047,4555818483,40585542082,2502079117,gO,br,40,cz,5938926171,33150070552,-5239136082,eA,bC],p [bg,c,o,bi,e,g,bc,b,l,b1,e7,bo,t,q,V,j5,bu] [12,ff,dy,dr,28873024610,117569237443,238993367,bz,b6,8135047393,5084068305,3072173271,108033598800,-17147972770,du,cz,bR],p [bg,c,o,bi,cR,d,b,l,cC,y,bV,bp,bo,q,V,j5,j2] [3,fG,fr,fc,362516825,13238327841,628053036,30,18896041920,bR,2039060394,15742176975,6226080774,-8531239955,fe,b2,20989552110],p [bg,c,o,bi,e,d,g,x,b,l,cC,h,t,q,V,i,j3] [2,cb,ca,bX,2129810854,eX,11981190718,1359373596,bT,20,bG,cP,16784381660,dq,bY,dx,b2],p [bg,c,o,bi,e,d,g,x,b,l,cC,h,t,q,V,i,ia] [2,cb,ca,bX,8410341424,eX,11981190718,1359373596,bT,20,bG,cP,16784381660,dq,bY,dx,b2],p [bg,c,o,bi,e,d,g,x,b,l,cC,h,t,q,V,i,ib] [2,cb,ca,bX,36300664,eX,3607149958,g3,bT,20,bG,cP,11201687820,dq,bY,dx,b2]]
@[reducible] def c19:List FQ.C:=[p [bg,c,o,bi,d,g,x,b,l,h,t,q,V,i,gu,cD,eS] [2,cb,ca,bX,2517787624,3607149958,5546393976,bT,20,cP,11201687820,dq,bY,dx,ct,312617701,ct],p [bg,c,o,bi,e,d,g,x,b,l,cC,h,t,q,V,i,ie] [6,cy,cf,cg,1504575452,3366342492,10821449874,ej,cW,60,bI,dP,33605063460,-7963377315,ch,d2,ct],p [bg,c,o,bi,e,d,g,x,b,l,cC,h,t,q,V,i,ig] [12,ff,dy,dr,8591844744,6732684984,32808287428,24904323096,bz,b6,bI,f5,72792820760,-15926754630,du,fQ,ct],p [bg,c,o,bi,e,d,g,x,b,l,h,t,q,V,i,eb,ia] [2,cb,ca,bX,8410341424,2517787624,11981190718,1359373596,bT,20,cP,16784381660,dq,bY,dx,bG,b2],p [bg,c,o,bi,e,d,g,x,b,l,h,t,q,V,i,eb,ib] [2,cb,ca,bX,36300664,2517787624,3607149958,g3,bT,20,cP,11201687820,dq,bY,dx,bG,b2],p [bg,c,o,bi,d,g,x,bc,b,l,h,t,q,V,i,gu,eS] [250,93341527000,80142184250,32073009250,289714036920,500912576910,649532768860,18757062060,52337753000,2500,433879214750,1425220393580,-331807388125,35158315750,383722151500,8410341424,9035576826],p [bg,c,o,bi,e,d,g,x,b,l,h,t,q,V,i,eb,ie] [6,cy,cf,cg,1504575452,6157689412,10821449874,ej,cW,60,dP,33605063460,-7963377315,ch,d2,bI,ct],p [bg,c,o,bi,e,d,g,x,b,l,h,t,q,V,i,eb,ig] [12,ff,dy,dr,8591844744,9524031904,32808287428,24904323096,bz,b6,f5,72792820760,-15926754630,du,fQ,bI,ct],p [bg,c,o,bi,g,bc,b,l,dl,h,e7,t,q,V,i,fv,j4] [2,cb,ca,bX,6398500078,1600,bT,20,935095362,2909977436,1122112564,12597362880,dq,bY,2508720930,2093509390,b2],p [bg,c,o,bi,e,d,g,x,b,l,h,t,q,V,i,ic,eS] [22,8214054376,7052512214,2822424814,23427919394,16530276184,62009424898,45657925676,4605722264,220,38181370898,134383953700,-29199050155,3093931786,33767549332,cF,dR],p [bg,c,o,bi,e,d,g,x,b,l,h,t,q,V,i,ih,eS] [10,3733661080,3205687370,1282920370,11695809365,5610570820,31992484390,20753602580,2093510120,100,fP,62986806400,-13272295525,1406332630,15348886060,209351019,fg],p [bg,c,o,bi,e,g,bd,x,bc,b,l,bt,bo,t,cQ,d8,l4] [18,6720589944,5770237266,2309256666,10848990593,133142973637,10897138421,18983543767,3314725240,3768318216,180,2311583975,30236162197,115469770980,-17958521285,2531398734,bC],p [bg,c,o,bi,e,g,x,bc,b,l,bt,gg,bp,bo,t,dB,bB] [24,8960786592,7693649688,3079008888,34545553685,179262743042,17420013738,fW,5024424288,240,fW,bC,27235973918,42856174134,145934564520,22607173360,3375198312],p [N,r,b3,d,bd,gs,b,z,f,j,y,bl,bf,W,w,j6,dg] [1,320568737,128292037,8041526927,2456045469,4205170438,209351008,4,10,b2,bC,cP,373366108,4382583324,3471033638,140633263,3471033722],p [N,r,e,d,B,z,f,j,h,bl,bf,W,w,q,dJ,ci,dg] [6,cf,16497551654,9861102266,gb,gd,60,bh,cn,fQ,cy,43116181696,4328650174,dz,ch,cg,fY],p [N,r,b3,d,B,z,f,j,bv,h,bl,bf,w,co,q,dJ,dh] [6,cf,cg,55595197128,gb,gd,60,bh,16497551654,cn,1921111618,cy,20826201828,fY,dz,ch,13879638488],p [N,b3,e,d,B,f,j,h,bl,bf,W,w,iP,co,hN,j7,J] [4,ez,9596644286,31671990916,3367766402,40,bO,cB,12279108848,en,7851368842,8492660716,4205170450,18089305322,2102585221,eA,ek],p [N,c,e,d,eE,B,z,f,j,y,eJ,bs,gr,A,hO,l6,ii] [30,gH,ef,121779470730,7449785331,16583468328,22863998688,bS,bU,bZ,52065505770,4288135150,86667424939,87985506840,eD,ev,ew],p [N,c,r,b3,e,d,B,z,f,j,y,w,A,di,ij,hP,be] [6,cy,cf,cg,27315431590,57516308746,gb,gd,60,bh,cn,22747313446,17597101368,dz,ch,fY,f5],p [N,c,r,b3,e,d,B,z,f,j,bl,A,di,ij,dj,dk,hQ] [6,cy,cf,cg,20826201828,34768995300,gb,gd,60,bh,22747313446,17597101368,dz,ch,1921111138,cn,fY],p [N,c,r,e,d,B,z,f,j,y,A,cp,ci,fw,be,bm,e9] [6,cy,cf,50062745036,34768995300,gb,gd,60,bh,cn,17597101368,dz,cg,ch,f5,22747313446,fY]]
@[reducible] def c20:List FQ.C:=[p [U,c,e,d,g,bc,B,z,f,j,y,b1,W,bs,J,ik,gp,dK] [30,gS,h1,hG,hc,hn,h5,hd,bS,bU,bZ,g2,90262460454,dZ,11443114530,es,hl,es],p [U,c,e,d,g,bc,B,z,f,j,y,b1,W,bs,il,cI,gq,dK] [30,gS,h1,hG,hc,hn,h5,hd,bS,bU,bZ,g2,90262460454,dZ,es,11443114530,hl,es],p [U,c,e,d,g,bc,B,z,f,j,y,b1,W,bs,im,cI,eL,dK] [30,gS,h1,hG,hc,hn,h5,hd,bS,bU,bZ,g2,90262460454,dZ,es,11443114530,hl,es],p [U,e,d,g,bc,B,z,f,j,y,b1,bf,bs,J,io,dh,j8,dK] [30,h1,hG,hc,hn,h5,hd,bS,bU,bZ,g2,gS,dZ,4191781467,7251333063,104867688474,hl,es],p [I,c,e,d,g,bc,b,z,f,j,y,b1,W,bs,J,ik,gp,dK] [15,hv,hA,36684469128,gU,h4,8760818190,17225504175,150,cX,dW,f4,45488321019,da,5023074915,ei,h7,ei],p [I,c,e,d,g,bc,b,z,f,j,y,b1,W,bs,il,cI,gq,dK] [15,hv,hA,36684469128,gU,h4,8760818190,17225504175,150,cX,dW,f4,45488321019,da,ei,5023074915,h7,ei],p [I,c,e,d,g,bc,b,z,f,j,y,b1,W,bs,im,cI,eL,dK] [15,hv,hA,36684469128,gU,h4,8760818190,17225504175,150,cX,dW,f4,45488321019,da,ei,5023074915,h7,ei],p [I,e,d,g,bc,B,z,f,j,y,b1,bf,iW,J,io,dh,j8,dK] [15,hA,45445287318,gU,h4,8865263529,34851585894,150,cX,dW,f4,hv,35252163438,2096156817,2926918098,51976704174,h7,ei],p [N,r,b3,e,d,g,ck,B,z,f,j,y,bQ,bf,W,hV,j6,j9] [30,eD,ev,ef,fq,fb,fh,fi,fl,bS,bU,bZ,dY,gH,98634735648,4105345509,ew,87709629624],p [N,r,e,d,g,ck,B,z,f,j,y,bQ,bf,W,q,dJ,ci,j9] [30,eD,ef,fq,fb,fh,fi,fl,bS,bU,bZ,dY,gH,98634735648,dt,ew,ev,87709629624],p [N,r,b3,d,bd,b,f,y,dL,bl,bQ,bf,w,co,dE,dn,j7,dB] [2,ca,bX,23340556154,4484665234,bT,20,bA,b4,6104663360,b4,cb,7927762396,5118968240,706560428,11759957204,bY,2660854607],p [N,r,b3,d,bd,b,f,y,dL,bl,bQ,bf,w,co,dE,dn,hW,cl] [2,ca,bX,23340556154,4484665234,bT,20,bA,b4,6104663360,b4,cb,7927762396,5118968240,706560428,11759957204,1817055029,bY],p [N,r,b3,d,bd,b,f,y,dL,bl,bQ,bf,w,co,dE,dn,cr,dJ] [2,ca,bX,23340556154,4484665234,bT,20,bA,b4,6104663360,b4,cb,7927762396,5118968240,706560428,11759957204,1817055029,bY],p [N,c,e,d,B,z,f,j,h,bl,W,w,bs,J,fx,ik,ja,gv] [3,fG,8248775827,4930551133,fZ,g1,30,cF,bR,d2,20437992524,2164325087,dz,fr,fc,fm,fe,fm],p [N,c,e,d,B,z,f,j,h,bl,W,w,bs,il,cI,ci,jc,gv] [3,fG,8248775827,4930551133,fZ,g1,30,cF,bR,d2,20437992524,2164325087,dz,fm,fr,fc,fe,fm],p [N,c,e,d,B,z,f,j,h,bl,W,w,bs,im,cI,jd,ii,gv] [3,fG,8248775827,4930551133,fZ,g1,30,cF,bR,d2,20437992524,2164325087,dz,fm,fr,fc,fe,fm],p [N,e,d,B,z,f,j,y,eJ,bf,w,bs,gr,io,l8,dh,l9,gv] [3,7413759489,9952725120,fZ,g1,30,cF,bR,5206550577,fG,2999341425,dz,4187157649,fr,fc,2770674396,fe,2612281689],p [N,c,b3,g,ck,B,z,f,j,y,bQ,W,w,hX,b8,cQ,J,la] [6,cy,cg,79147885322,16942070356,25685967204,26942073276,60,bh,cn,fk,30171174216,20826201828,31711059336,-23884137792,9694679703,cf,ch],p [N,c,e,d,g,ck,B,z,f,j,y,bQ,W,b8,i0,J,fx,cm] [30,gH,ef,fq,fb,fh,fi,fl,bS,bU,bZ,dY,87433752408,gE,dt,eD,ev,ew],p [N,c,r,d,B,f,j,y,W,je,b8,cp,ci,fw,i1,be,bm,eO] [1,373366108,320568737,1589662100,3995819438,10,b2,bC,1272320222,2102585225,-2102585225,421899790,128292037,140633263,6942067356,cP,987771941,5573618863],p [N,c,r,d,B,z,f,j,y,W,w,b8,cp,ci,fw,be,ed,jf] [10,3733661080,3205687370,63422118672,21669239116,23762749236,100,bG,2006282530,29144584136,34710336380,-29236543208,5587446393,1282920370,1406332630,dY,-35780204914,-29236543208],p [N,c,r,g,B,z,f,j,bv,W,w,b8,cp,ci,fw,dk,fy,fC] [2,cb,ca,24068605962,8561989068,8980691092,20,b4,fk,10057058072,6942067276,-7961379264,588971623,bX,bY,bA,7961379264,10570353112],p [N,c,r,e,d,b,f,j,bl,W,b8,cp,ci,fw,dj,dk,fy,gm] [4,en,ek,13884134552,39162607952,br,40,bO,g0,2152733960,-6942067436,3423116019,ez,eA,23708316492,cB,fk,23762749236],p [N,c,b3,cR,g,b,f,j,bV,bQ,W,bW,b7,b5,J,cl,cv,eQ] [12,ff,dr,111970529633,296335754811,bz,b6,dQ,152804198403,62812585143,44543345728,19934387116,86575130940,-13571561460,dy,du,bR,176566744200],p [N,c,b3,e,d,b,f,b8,A,b5,J,cl,cv,bm,be,dp,gB,cJ] [20,7467322160,2565840740,104131009940,529032276688,4187020240,200,dY,128077678920,34470748685,6411374740,2812665260,fk,iD,47511409368,23755704684,g3,465917117980],p [N,c,b3,g,b,f,w,b8,ce,A,b5,J,cl,cv,bF,be,dp,eR] [4,en,ez,123789162472,br,40,161381613836,bI,45468230444,199187016528,-53054178705,ek,eA,bO,53769671476,11162570080,gR,179815654300],p [N,c,b3,e,d,b,f,b8,A,b5,J,cl,cv,bF,bm,be,dp,cJ] [2,cb,bX,12488461252,32979769192,bT,20,bG,8657047376,1890554675,ca,bY,b4,g3,db,5581285040,715282262,23762748960],p [N,c,b3,g,b,f,j,w,b8,ce,A,b5,J,cl,cv,bF,be,eR] [32,11947715456,4105345184,820076121420,g9,320,dw,1120815732332,hD,302231569020,1318827743616,-358269820405,10258199584,4500264416,d9,397254387756,95022818736,1288315959380],p [N,c,b3,e,d,b,f,b8,A,b5,J,cl,cv,bF,bm,be,cJ,i2] [2,cb,bX,12488461252,32979769192,bT,20,bG,8657047376,1890554675,ca,bY,b4,g3,db,5581285040,23762748960,715282262],p [N,c,b3,e,d,b,f,dL,b8,A,b5,J,cl,bF,bm,be,cJ,i3] [2,cb,bX,13605000020,10928128524,bT,20,b4,b4,6423969840,1053150599,ca,bY,6383798052,db,6139554424,11480822512,bA],p [N,c,b3,b,f,j,bv,w,bW,b8,A,b5,J,cl,cv,bm,fy,eO] [32,11947715456,4105345184,g9,320,dw,95022818736,3462978287,131268363685,230867015840,30511784236,-36190830560,10258199584,4500264416,d9,297276632625,170963205335,246903591934],p [N,c,b3,e,d,b,f,dL,bv,b8,ce,A,b5,J,cl,cv,bm,e9] [20,7467322160,2565840740,227405299608,29583004395,4187020240,200,1788205655,59389261710,6803911980,31789288156,199421981144,-26195680410,6411374740,2812665260,1003141265,iD,87602138556]]
@[reducible] def c21:List FQ.C:=[p [N,c,b3,cR,g,ck,b,f,h,b8,b7,A,b5,J,cl,i,ec,eQ] [2,cb,bX,4870915980,36081676094,eX,bT,20,cP,273559296,13719475444,6412819048,dq,ca,bY,dx,b2,11812983256],p [N,c,b3,b,f,h,w,b8,A,b5,J,cl,i,fz,ec,bF,bm,i4] [62,23148698696,7954106294,12979762744,620,107602045258,95753789192,548678267550,1279193249236,-206349548435,19875261694,8719262306,95163093572,381351074110,16732719344,261900777746,486929206950,24812263236],p [N,c,b3,e,d,b,f,h,b8,A,b5,J,cl,i,fz,bF,bm,i5] [2,cb,bX,13884134712,19581303976,bT,20,cP,4205170450,14276041356,-1258785645,ca,bY,dx,4205170450,11147237886,db,b4],p [N,c,b3,d,b,f,y,w,b8,A,b5,J,cl,ec,bF,ed,jf,be] [2,cb,bX,50006985796,bT,20,bA,36287510352,13993034740,33851769936,dq,ca,bY,b2,29345443076,-17491284670,12597361280,fk],p [N,c,b3,d,ck,b,f,h,bW,b8,A,b5,J,cl,i,cL,gw,bm] [18,6720589944,2309256666,49857570746,6117181182,3768318216,180,31239303462,56579225754,151059434940,128593270968,-23890131945,5770237266,2531398734,27627994908,22937862226,1256106114,217226015644],p [N,c,b3,e,d,b,f,h,w,bW,b8,A,b5,J,cl,i,gx,gy] [6,cy,cg,hh,gN,cW,60,dP,g7,ha,e5,65195199016,-12150397695,cf,ch,d2,ej,bh],p [N,c,r,b3,e,d,b,f,dL,bQ,w,bW,b8,b7,A,cr,gz,cv] [4,en,ek,ez,5422613912,22614476607,br,40,cz,3959284114,20657159842,10834856806,29906068700,3244001852,28204111088,5239136082,eA,bC],p [N,c,r,b3,e,d,g,b,f,h,b8,b7,A,cr,gz,i,fz,ec] [6,cy,cf,cg,12379561064,20259624020,27206532202,cW,60,dP,12633661144,20898802312,42864423656,7963377315,ch,d2,8446640764,cF],p [N,c,r,b3,d,b,f,h,w,bW,b7,ce,A,cr,gz,i,cL,gw] [12,ff,dy,dr,46880996995,bz,b6,f5,36849728705,bI,23581249640,15425008064,85728847312,15926754630,du,fQ,1649291653,bh],p [N,c,r,b3,e,d,b,f,h,w,bW,b8,A,cr,gz,i,gx,gy] [6,cy,cf,cg,hh,gN,cW,60,dP,g7,ha,e5,65195199016,gK,ch,d2,ej,bh],p [N,c,r,b3,e,d,b,f,dL,bQ,w,bW,b8,b7,A,dJ,cM,lc] [54,20161769832,17310711798,6927769998,53543719018,177394922907,11304954648,540,6934751925,60472324394,260614486844,116778213690,299806492396,46602820544,290874042344,7594196202,53875563855,bR],p [N,c,r,b3,e,d,g,b,f,h,b8,b7,A,dJ,cM,i,fz,ec] [6,cy,cf,cg,12379561064,20259624020,27206532202,cW,60,dP,12633661144,20898802312,42864423656,ch,7963377315,d2,8446640764,cF],p [N,c,r,b3,d,b,f,h,w,bW,b7,ce,A,dJ,cM,i,cL,gw] [12,ff,dy,dr,46880996995,bz,b6,f5,36849728705,bI,23581249640,15425008064,85728847312,du,15926754630,fQ,1649291653,bh],p [N,c,r,b3,e,d,b,f,h,w,bW,b8,A,dJ,cM,i,gx,gy] [6,cy,cf,cg,hh,gN,cW,60,dP,g7,ha,e5,65195199016,ch,gK,d2,ej,bh],p [N,r,b3,e,d,g,ck,B,z,f,j,y,bQ,b8,bw,bx,cm,i6] [30,eD,ev,ef,fq,fb,fh,fi,fl,bS,bU,bZ,dY,gE,-98634735648,-11200983240,ew,dt],p [N,b3,e,d,g,ck,B,z,f,j,y,bQ,b8,bw,bx,cm,i7,J] [30,ev,ef,fq,fb,fh,fi,fl,bS,bU,bZ,dY,gE,-98634735648,-11200983240,ew,dt,eD],p [N,r,b3,d,b,f,j,bV,bQ,bW,b8,b7,bw,bx,cm,cj,cv,jg] [16,5129099792,2052672592,13191944696,3349616192,160,gR,164163097116,70558168828,54008734177,95480598763,19952909157,15878006738,-5973857728,2250132208,18095415280,cB,113557837445],p [N,r,b3,e,d,b,f,j,bW,b8,bw,bx,cm,cj,cv,ip,bm,be] [12,dy,dr,108150620192,62812585143,bz,b6,dQ,27855235715,86575130940,92443128460,-4480393296,du,13571561460,bR,35633557026,112777354092,35633557026],p [N,r,b3,e,d,b,f,bv,bW,b8,bw,bx,cm,cj,cv,bm,fy,iL] [6,cf,cg,50851331426,21424979922,cW,60,ej,25838109218,75475267260,62955002368,-2240196648,ch,gK,bh,g7,6226080774,2145846786],p [N,r,b3,g,b,f,j,bv,w,b8,ce,bw,bx,cm,cj,cv,ip,lf] [32,10258199584,4105345184,820076121420,g9,320,dw,95022818736,1120815732332,hD,302231569020,1306880028160,-11947715456,4500264416,358269820405,d9,397254387756,1288315959380],p [N,r,b3,e,d,b,f,j,bv,bW,b8,bw,bx,cm,cv,bm,fy,lg] [12,dy,dr,60360574057,99282052470,bz,b6,dQ,35633557026,15698746606,32288885100,32496593216,-4480393296,du,bR,112777354092,17816778513,54286245840],p [N,r,b3,g,ck,b,f,h,bW,b8,b7,bw,bx,cm,cj,i,ec,jg] [2,ca,bX,21468928154,eX,bT,20,cP,1217728995,3926746281,10066288459,8101544822,-746732216,bY,2654459105,dx,b2,8159796271],p [N,r,b3,d,b,f,h,w,b8,bw,bx,cm,cj,i,fz,lh,ec,ip] [4,ek,ez,53476245417,br,40,fk,33740732419,15388708200,41015352880,-1493464432,eA,5308918210,6139554424,8745642335,3851718945,b4,20898802312],p [N,r,b3,d,ck,b,f,h,bW,b8,bw,bx,cm,cj,i,cL,gw,bm] [18,5770237266,2309256666,49857570746,6117181182,3768318216,180,31239303462,56579225754,151059434940,121872681024,-6720589944,2531398734,23890131945,27627994908,22937862226,1256106114,217226015644],p [N,r,b3,e,d,b,f,h,w,bW,b8,bw,bx,cm,cj,i,gx,gy] [6,cf,cg,hh,gN,cW,60,dP,g7,ha,e5,62955002368,-2240196648,ch,gK,d2,ej,bh],p [N,r,b3,e,d,g,ck,B,z,f,j,y,bQ,b8,cU,cV,cm,i8] [30,eD,ev,ef,fq,fb,fh,fi,fl,bS,bU,bZ,dY,gE,-94901074568,3733661080,ew,dt],p [N,e,d,B,z,f,j,y,bV,bQ,bW,b7,cU,cV,cm,j0,J,fx] [12,49591464316,45720808620,11598789042,14111001186,b6,cE,dv,29799141324,23817181980,7939060660,8129041842,451031232,en,du,-497213277,dy,dr],p [N,r,b3,e,d,b,f,dL,h,bQ,w,bW,b8,b7,cU,cV,cm,i9] [6,cf,cg,10140203398,14962345002,cW,60,bh,cn,6139554424,22759981390,11236578884,28407586304,6872285308,27972494008,cb,ch,5451165087],p [N,r,b3,e,d,g,ck,B,z,f,j,y,bQ,bf,b8,b7,fu,cm] [3,fr,fc,10413100914,13083491802,12731908507,829972130,fZ,g1,30,cF,bR,cP,196538988,-4301005848,5587446393,923559336,fe]]
@[reducible] def c22:List FQ.C:=[p [N,c,e,d,g,ck,B,z,f,j,y,bQ,W,bs,J,fx,li,ja,gA] [15,ho,hm,hi,gY,h3,gT,gX,150,cX,dW,fP,43716876204,dt,4808531055,gZ,eh,h0,eh],p [N,c,e,d,g,ck,B,z,f,j,y,bQ,W,bs,lj,cI,ci,jc,gA] [15,ho,hm,hi,gY,h3,gT,gX,150,cX,dW,fP,43716876204,dt,eh,4808531055,gZ,h0,eh],p [N,c,e,d,g,ck,B,z,f,j,y,bQ,W,bs,lk,cI,jd,ii,gA] [15,ho,hm,hi,gY,h3,gT,gX,150,cX,dW,fP,43716876204,dt,eh,4808531055,gZ,h0,eh],p [N,e,d,g,ck,B,z,f,j,y,bQ,bf,bs,J,fx,ll,dh,lm,gA] [15,hm,hi,gY,h3,gT,gX,150,cX,dW,fP,ho,dt,173324187,gZ,4635206868,49317367824,h0,eh],p [N,c,r,b3,d,B,f,j,y,lo,lp,W,je,b8,di,ij,hY,hZ,be] [8,2986928864,2564549896,1026336296,4815121272,35917643268,80,dR,d9,3951087764,3951087764,22031825068,db,-22747313446,4362970261,1125066104,46564494786,47634363320,27768269744]]
end _F115_2
private theorem _k41:FQ.allOk 1 _F115_2.c0=true:=by decide +kernel
private theorem _k42:FQ.allOk 2 _F115_2.c1=true:=by decide +kernel
private theorem _k43:FQ.allOk 3 _F115_2.c2=true:=by decide +kernel
private theorem _k44:FQ.allOk 5 _F115_2.c3=true:=by decide +kernel
private theorem _k45:FQ.allOk 6 _F115_2.c4=true:=by decide +kernel
private theorem _k46:FQ.allOk 7 _F115_2.c5=true:=by decide +kernel
private theorem _k47:FQ.allOk 8 _F115_2.c6=true:=by decide +kernel
private theorem _k48:FQ.allOk 9 _F115_2.c7=true:=by decide +kernel
private theorem _k49:FQ.allOk 10 _F115_2.c8=true:=by decide +kernel
private theorem _k50:FQ.allOk 11 _F115_2.c9=true:=by decide +kernel
private theorem _k51:FQ.allOk 14 _F115_2.c10=true:=by decide +kernel
private theorem _k52:FQ.allOk 15 _F115_2.c11=true:=by decide +kernel
private theorem _k53:FQ.allOk 15 _F115_2.c12=true:=by decide +kernel
private theorem _k54:FQ.allOk 15 _F115_2.c13=true:=by decide +kernel
private theorem _k55:FQ.allOk 15 _F115_2.c14=true:=by decide +kernel
private theorem _k56:FQ.allOk 16 _F115_2.c15=true:=by decide +kernel
private theorem _k57:FQ.allOk 16 _F115_2.c16=true:=by decide +kernel
private theorem _k58:FQ.allOk 16 _F115_2.c17=true:=by decide +kernel
private theorem _k59:FQ.allOk 16 _F115_2.c18=true:=by decide +kernel
private theorem _k60:FQ.allOk 16 _F115_2.c19=true:=by decide +kernel
private theorem _k61:FQ.allOk 17 _F115_2.c20=true:=by decide +kernel
private theorem _k62:FQ.allOk 17 _F115_2.c21=true:=by decide +kernel
private theorem _k63:FQ.allOk 18 _F115_2.c22=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payCase72x32x64r3:Rules53 .g 32 ⟨10000003000,9790651988,-9398112841,2258771929,5417432239,7676203768,-1636806762,0,486840934,120,139567346,200628253,-3086233367,10,381437151,0,173387218⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q3:=h.q.hr;have Q7:=h.limit;have Q8:=h.cz;have Q9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y6,x5,u7⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩
  ·exact FQ.g14 _k51 0 Q0 n6 Q2 h.q.hs Q9 h.so Q8 n5 n2 un ezr y4 y6 u7
  ·rcases h.noGPay with y1|⟨y1,y9⟩|y1
   ·rcases h.zeros60 with ⟨y0,m1⟩|⟨y0,m1⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩
    ·rcases h.cash67 with y3|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k41 0 y0 y3)
     ·exact FQ.g15 _k52 0 Q0 Q1 n6 Q3 Q9 Q8 n5 av ezr erz hz.hw y4 y6 y1 m3
    ·exact FQ.g15 _k52 1 Q0 Q1 n6 n8 n9 h.so Q8 Q7 n5 ut y4 y6 y1 y0 m1
    ·exact FQ.g15 _k52 2 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 m4
    ·exact FQ.g15 _k52 3 Q0 Q1 n6 Q3 Q9 Q8 Q7 ut ezr erz y4 y6 y1 y0 m4
    ·exact FQ.g15 _k52 4 Q0 Q1 n6 Q3 Q9 Q8 ut erz hz.hw y4 y6 y1 y0 m6 m4
    ·rcases h.vCases with y3|⟨y3,m3,x3,m9,u5,u4⟩
     ·rcases h.zero67 with y5|y5|y5|⟨y5,m7⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k41 1 y0 y5)
      ·exact False.elim (FQ.f3 _k43 0 m1 y5)
      ·exact FQ.g15 _k52 5 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 y5
      ·exact FQ.g15 _k52 6 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 m7
      ·exact FQ.g15 _k52 7 Q0 Q1 n6 n8 Q3 Q9 Q8 ut erz y4 y6 y1 y0 m4 y5
      ·exact FQ.g15 _k52 8 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 y5
      ·exact FQ.g15 _k52 9 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 y5
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y3
      exact False.elim (FQ.f7 _k46 0 n6 n9 y4 y1 m6 y3 vr vw)
    ·rcases h.vCases with y3|⟨y3,m3,x3,m9,u5,u4⟩
     ·rcases h.zero67 with y5|y5|y5|⟨y5,m7⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k41 1 y0 y5)
      ·exact False.elim (FQ.f3 _k43 0 m1 y5)
      ·exact FQ.g15 _k52 5 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 y5
      ·exact FQ.g15 _k52 6 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 m7
      ·exact FQ.g15 _k52 10 Q0 Q1 n6 n8 Q3 Q9 Q8 ut erz y4 y6 y1 y0 m4 y5
      ·exact FQ.g15 _k52 8 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 y5
      ·exact FQ.g15 _k52 9 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 y5
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y3
      exact False.elim (FQ.f7 _k46 0 n6 n9 y4 y1 m6 y3 vr vw)
   ·rcases h.cash67 with y0|⟨y0,m1⟩
    ·exact False.elim (FQ.f1 _k41 0 y1 y0)
    ·exact FQ.g15 _k52 11 Q0 Q1 n6 Q3 Q9 Q8 n4 av ur erz az hz.hw y4 y6 m1
   ·rcases h.zeros60 with ⟨y0,m1⟩|⟨y0,m1⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩
    ·rcases h.cash67 with y3|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k41 0 y0 y3)
     ·exact FQ.g15 _k52 12 Q0 Q1 n6 Q3 Q9 Q8 av ur erz az hz.hw y4 y6 y1 m3
    ·exact FQ.g15 _k52 13 Q0 Q1 n6 n9 Q9 Q8 Q7 n2 un uv ezr y4 y6 y1 m1
    ·exact FQ.g15 _k52 14 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 m4
    ·rcases h.zero67 with y3|y3|y3|⟨y3,m3⟩|y3|y3|y3
     ·exact False.elim (FQ.f1 _k41 1 y0 y3)
     ·exact False.elim (FQ.f3 _k43 0 m1 y3)
     ·exact FQ.g15 _k52 15 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y3
     ·exact FQ.g15 _k52 16 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 m3
     ·exact FQ.g15 _k52 17 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 ut erz y4 y6 y0 m4 y3
     ·exact FQ.g15 _k52 18 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y3
     ·exact FQ.g15 _k52 19 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y3
    ·exact FQ.g15 _k52 20 Q0 Q1 n6 Q3 Q9 Q8 ut erz az hz.hw y4 y6 y0 m6 m4
    ·rcases h.vCases with y3|⟨y3,m3,x3,m9,u5,u4⟩
     ·rcases h.neg hz with y5|⟨y5,m7⟩
      ·rcases h.zero67 with y8|y8|y8|⟨y8,x2⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k41 1 y0 y8)
       ·exact False.elim (FQ.f3 _k43 0 m1 y8)
       ·exact FQ.g15 _k52 15 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y8
       ·exact FQ.g16 _k56 0 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 h.oddLimit ut ay erz y4 y6 y0 x2
       ·exact FQ.g15 _k52 21 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 ut erz y4 y6 y0 m4 y8
       ·exact FQ.g15 _k52 18 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y8
       ·exact FQ.g15 _k52 19 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y8
      ·exact FQ.g15 _k52 22 Q0 Q1 n6 Q2 Q3 Q9 Q8 ut y4 y6 y1 y0 m4 y3 y5
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y3
      exact FQ.g15 _k52 23 Q0 Q1 n6 Q2 Q9 Q8 n2 y4 y6 y1 m4 y3 m3 u4 vr
    ·rcases h.vCases with y3|⟨y3,m3,x3,m9,u5,u4⟩
     ·rcases h.zero67 with y5|y5|y5|⟨y5,m7⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k41 1 y0 y5)
      ·exact False.elim (FQ.f3 _k43 0 m1 y5)
      ·exact FQ.g15 _k52 15 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y5
      ·exact FQ.g15 _k52 16 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 m7
      ·exact FQ.g15 _k52 24 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 ut erz y4 y6 y0 m4 y5
      ·exact FQ.g15 _k52 18 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y5
      ·exact FQ.g15 _k52 19 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y5
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y3
      exact FQ.g15 _k52 25 Q0 Q1 n6 Q2 Q9 Q8 n2 y4 y6 m4 y3 m3 u4 vr vw
  ·rcases h.fix with y1|⟨y1,y9,m5⟩
   ·rcases h.noGPay with y0|⟨y0,m1⟩|y0
    ·exact FQ.g15 _k52 26 Q0 Q1 n6 n8 n9 Q9 Q8 n5 ut erz az y4 y6 y1 y0
    ·exact False.elim (FQ.f1 _k41 1 y1 y0)
    ·exact FQ.g15 _k52 27 Q0 Q1 n6 n8 n9 Q3 h.q.ha Q9 Q8 ut erz y4 y6 y1 y0
   ·rcases h.cash67 with y0|⟨y0,m1⟩
    ·exact False.elim (FQ.f1 _k41 0 y1 y0)
    ·exact FQ.g15 _k52 28 Q0 Q1 n6 n8 Q3 h.q.ha Q9 Q8 n4 ur ezr erz y4 y6 m1
  ·rcases h.fix with y1|⟨y1,y9,m5⟩
   ·exact FQ.g14 _k51 1 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 ut rb erz y4 y6 y1
   ·exact FQ.g15 _k52 29 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 n4 av ezr erz y4 y6 m5
  ·exact FQ.g14 _k51 2 Q0 Q1 n6 Q2 Q9 Q8 n5 ut uv uk kz kwz y4 y6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q8:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6,x5⟩|⟨y4,y6,x5⟩|⟨y4,y6⟩
  ·rcases hf with y1|y1
   ·exact FQ.g16 _k56 1 Q1 h.q.he.2 Q2 h.bi Q8 n5 n2 n4 un av uk cm hg ie y6 y1
   ·exact FQ.g16 _k56 2 Q1 Q2 h.q.hv.1 h.q.ha h.b0 h.so Q8 n5 n2 av cm hg ie y4 y6 y1
  ·rcases h.far1 hg more y4 with y1|y1
   ·rcases hf with y0|y0
    ·exact FQ.g15 _k52 30 Q1 n6 Q2 h.b0 h.so Q8 n5 um ut cm hg ie y4 y6 y0
    ·rcases splitGap53 h.q.hp (by decide) (17) with y3|y3
     ·exact FQ.g16 _k56 3 Q1 h.q.hv.1 h.q.ha h.b0 h.so Q8 n5 n2 av cm hg ie y4 y6 y0 y3
     ·exact FQ.g16 _k56 4 Q1 n6 Q2 h.q.ha h.b0 h.so Q8 n5 n2 av cm ie y4 y6 y0 y3
   ·exact FQ.g15 _k52 31 Q1 n6 Q2 h.b0 h.so Q8 n5 um ut cm ie gr y4 y6 y1
  ·rcases id hp with y1|⟨y1,y9⟩|y1
   ·exact False.elim (FQ.f3 _k43 1 y4 y1)
   ·exact FQ.g15 _k53 0 n6 Q2 h.b0 Q8 n5 um ut cm hg ie ef gr y4 x5 y9
   ·exact FQ.g16 _k56 5 Q1 Q2 h.bi Q8 n4 um ut uv av cm ie gr her hw x5 y1
  ·exact FQ.g16 _k56 6 Q1 Q2 h.bi Q8 n4 um ut uv av cm hg ie gr hw y4 x5
  ·exact FQ.g16 _k56 7 Q1 Q2 h.bi Q8 n4 um ut uv av cm ie gr her hw y4 y6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n5:=h.pay.pos;have n6:=h.q.he.1;have n8:=h.q.hv.1;have Q0:=h.q.hc;have Q2:=h.q.hi;have Q8:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m0|m0
  ·specialize eqn m0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with y1|y1
    ·exact FQ.g17 _k61 0 Q0 n6 Q2 n8 h.q.ha h.b0 h.so Q8 n5 n2 av hg hs hL wax0 wax1 y1
    ·exact FQ.g16 _k56 8 Q0 n6 Q2 h.b0 h.so Q8 n5 um ut hg ie hs hL wax0 wax1 y1
   ·rcases nu with y1|y1
    ·exact FQ.g17 _k61 1 Q0 n6 Q2 n8 h.q.ha h.b0 h.so Q8 n5 n2 av hg hs wax0 wax1 wax3 y1
    ·exact FQ.g16 _k56 9 Q0 n6 Q2 h.b0 h.so Q8 n5 um ut hg ie hs wax0 wax1 wax3 y1
   ·rcases nu with y1|y1
    ·exact FQ.g17 _k61 2 Q0 n6 Q2 n8 h.q.ha h.b0 h.so Q8 n5 n2 av hg hs wax0 wax1 wax3 y1
    ·exact FQ.g16 _k56 10 Q0 n6 Q2 h.b0 h.so Q8 n5 um ut hg ie hs wax0 wax1 wax3 y1
   ·exact FQ.g15 _k53 1 Q0 n6 Q2 h.q.hr h.q.hs h.bi Q8 n5 n2 ue ie hs m0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with y1|y1
   ·exact FQ.g17 _k61 3 n6 Q2 n8 h.q.ha h.b0 h.so Q8 n5 n2 av cm hs hL lmu m0 y y1
   ·exact FQ.g16 _k56 11 n6 Q2 h.bi Q8 n5 n2 uk cm ie hk hs rv lmu m0 y y1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have n7:=h.q.he.2;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q4:=h.q.ha;have Q8:=h.cz;have Q9:=h.bi;have J0:=h.b0;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m0|⟨m0,x1⟩|⟨m0,x1⟩|⟨m0,x1⟩
  ·specialize one m0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k47 0 n8 n9 Q4 J0 J1 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k47 1 n8 n9 Q4 J0 J1 hg hw high.eq wax0)
   ·exact FQ.g16 _k56 12 Q0 n8 J0 J1 Q8 n5 n2 av hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with y1|y1
    ·rcases step53 r (28) with y0|y0
     ·exact False.elim (FQ.f8 _k47 2 n8 n9 Q4 J0 J1 hg high.eq wax0 y0)
     ·exact FQ.g16 _k56 13 Q0 Q1 n8 J0 J1 Q8 n5 ut av hg la high.eq wax0 wax1 y1 y0
    ·rcases h.uCases with y0|⟨y0,m1,m6,m4,x8⟩
     ·exact FQ.g15 _k53 2 Q0 Q1 n6 Q2 J0 J1 Q8 n5 n2 ie m0 wax0 wax1 y1 y0
     ·rcases step53 r (30) with y3|y3
      ·exact False.elim (FQ.f9 _k48 0 n8 J0 J1 hg ie high.eq wax0 y1 m6 y3)
      ·exact FQ.g15 _k53 3 Q0 Q1 n6 Q2 J0 J1 Q8 n5 uv m0 wax0 wax1 y0 m1 y3
   ·exact FQ.g16 _k56 14 Q0 n6 Q2 n8 J0 J1 Q8 n5 n2 av hg la high.eq wax0 wax1 wax3
   ·rcases step53 r (22) with y1|y1
    ·rcases splitGap53 h.q.hp (by decide) (10) with y0|y0
     ·exact False.elim (FQ.f9 _k48 1 n7 n8 n9 Q4 J0 J1 hg high.eq wax0 y0)
     ·exact False.elim (FQ.f9 _k48 2 n8 Q4 J0 J1 hg ie high.eq wax0 y1 y0)
    ·rcases h.uCases with y0|⟨y0,m1,m6,m4,x8⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with y3|y3
      ·rcases h.vCases with y5|⟨y5,m7,x4,u2,u6,u9⟩
       ·exact FQ.g16 _k56 15 Q0 Q1 Q2 J0 Q8 n5 n2 hg la high.eq wax0 wax2 y1 y0 y3 y5
       ·exact False.elim (FQ.f6 _k45 0 n7 hg high.eq wax0 y3 m7 u2)
      ·rcases step53 w (42) with y5|y5
       ·exact FQ.g15 _k53 4 Q0 Q1 Q2 n8 Q9 Q8 n5 n2 ie m0 wax0 wax2 y0 y3 y5
       ·rcases step53 k (21) with y8|y8
        ·exact FQ.g15 _k53 5 Q0 Q1 n8 J0 J1 Q8 n5 n2 ie m0 wax0 wax2 y0 y3 y8
        ·exact FQ.g15 _k53 6 Q0 Q1 Q2 J0 J1 Q8 n5 n2 ie m0 wax0 wax2 y0 y5 y8
     ·rcases step53 k (21) with y3|y3
      ·rcases step53 e (0) with y5|y5
       ·exact False.elim (FQ.f9 _k48 3 n8 J0 J1 hg ie high.eq wax0 m6 y3 y5)
       ·exact FQ.g16 _k56 16 Q0 Q1 n8 J0 J1 Q8 n5 um hg high.eq wax0 wax2 m1 m6 y3 y5
      ·rcases h.fix with y5|⟨y5,m7,x4⟩
       ·exact False.elim (FQ.f1 _k41 0 m1 y5)
       ·rcases h.cash67 with y8|⟨y8,x2⟩
        ·exact False.elim (FQ.f1 _k41 0 m1 y8)
        ·rcases step53 r (24) with m2|m2
         ·exact False.elim (FQ.f5 _k44 0 hg high.eq wax0 m6 y3 m2)
         ·exact FQ.g16 _k56 17 Q0 Q1 n6 Q2 Q9 Q8 n5 um high.eq m0 wax0 wax2 y3 m7 x2 m2
   ·rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
    ·rcases h.cash67 with y0|⟨y0,m1⟩
     ·exact False.elim (FQ.f1 _k41 0 y1 y0)
     ·rcases splitGap53 h.q.hp (by decide) (10) with y3|y3
      ·exact FQ.g16 _k56 18 Q0 n7 n8 Q4 Q9 Q8 n5 av hg high.eq high.w2 wax0 wax1 wax2 m1 y3
      ·rcases h.uCases with y5|⟨y5,m7,x4,u2,u6⟩
       ·rcases splitGap53 h.modT (by decide) (10) with y8|y8
        ·rcases step53 p (18) with m2|m2
         ·rcases step53 a (1) with x0|x0
          ·exact False.elim (FQ.f10 _k49 0 n6 Q2 un high.eq m0 wax0 m1 y3 y8 m2 x0)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with x6|x6
           ·exact False.elim (FQ.f2 _k42 0 ay x0 x6)
           ·rcases step53 k (26) with u0|u0
            ·exact False.elim (FQ.f11 _k50 0 n8 un ie lm high.eq high.w5 m0 wax0 m1 y8 m2 u0)
            ·exact FQ.g16 _k56 19 Q0 n6 Q2 Q9 Q8 ie high.eq m0 wax0 wax1 wax2 m1 y5 y8 m2 u0
         ·rcases step53 k (26) with x0|x0
          ·exact FQ.g16 _k56 20 Q0 n8 Q9 Q8 ie high.eq high.w5 m0 wax0 wax1 wax2 m1 y3 y5 y8 x0
          ·exact FQ.g16 _k56 21 Q0 n6 Q2 Q9 Q8 ie high.eq m0 wax0 wax1 wax2 m1 y3 y5 y8 x0
        ·rcases step53 k (26) with m2|m2
         ·exact FQ.g16 _k56 22 Q0 n8 Q9 Q8 n5 ie high.eq high.w5 m0 wax0 wax1 wax2 m1 y3 y5 m2
         ·rcases step53 T (46) with x0|x0
          ·rcases splitGap53 h.modT (by decide) (11) with x6|x6
           ·exact FQ.g16 _k56 23 Q0 n6 Q2 Q9 Q8 ie high.eq m0 wax0 wax1 wax2 m1 y3 y5 m2 x6
           ·exact False.elim (FQ.f2 _k42 1 un x0 x6)
          ·rcases splitGap53 h.modT (by decide) (11) with x6|x6
           ·exact False.elim (FQ.f2 _k42 2 y5 x0 x6)
           ·exact FQ.g16 _k56 24 Q0 n6 Q2 Q9 Q8 n4 ie high.eq m0 wax0 wax1 wax2 y3 y5 m2 x6
       ·rcases splitGap53 h.q.hp (by decide) (11) with y8|y8
        ·exact FQ.g16 _k56 25 Q0 Q9 Q8 n5 uv hg ie lm high.eq wax0 wax1 wax2 m1 y5 x4 y8
        ·exact FQ.g16 _k56 26 Q0 n6 Q2 Q9 Q8 n4 uv high.eq high.w5 m0 wax0 wax1 wax2 m1 y5 y8
    ·rcases splitGap53 h.q.hp (by decide) (10) with y0|y0
     ·exact FQ.g16 _k56 27 Q0 n8 Q4 Q9 Q8 ut high.eq high.w2 m0 wax0 wax1 wax2 y1 y9 m8 y0
     ·rcases step53 p (79) with y3|y3
      ·rcases h.vCases with y5|⟨y5,m7,x4,u2,u6,u9⟩
       ·exact FQ.g16 _k56 28 Q0 Q9 Q8 ut ie high.eq m0 wax0 wax1 wax2 y1 y9 m8 y0 y3 y5
       ·exact False.elim (FQ.f9 _k48 4 n9 ie high.eq m0 wax0 m8 y0 y3 y5 m7)
      ·exact FQ.g16 _k56 29 Q0 n6 Q2 Q9 Q8 ut ie high.eq m0 wax0 wax1 wax2 y1 y9 y0 y3
    ·rcases h.vCases with y0|⟨y0,m1,m6,m4,x8,u8⟩
     ·exact FQ.g16 _k56 30 Q0 Q2 Q4 Q9 Q8 ut lm high.eq m0 wax0 wax1 wax2 y1 y9 m8 y0
     ·exact False.elim (FQ.f6 _k45 1 n7 Q2 high.w2 m5 y0 m1)
    ·exact FQ.g16 _k56 31 Q0 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax0 wax1 wax2 y1 y9 m8
    ·exact FQ.g16 _k56 31 Q0 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax0 wax1 wax2 y1 y9 m8
   ·rcases se m0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
     ·rcases h.cash67 with y0|⟨y0,m1⟩
      ·exact False.elim (FQ.f1 _k41 0 y1 y0)
      ·exact FQ.g16 _k57 0 Q0 Q1 n6 Q2 Q9 Q8 n4 av ie lm high.eq high.w2 m0 wax0 y7 m1
     ·exact FQ.g16 _k57 1 Q0 Q1 n6 Q2 n8 Q9 Q8 ut high.eq high.w2 m0 wax0 y7 y1 y9 m8
     ·exact FQ.g16 _k57 2 Q0 Q1 Q2 Q9 Q8 ut ie lm high.w2 high.w5 m0 wax0 y7 y1 y9 m8
     ·exact FQ.g16 _k57 3 Q0 Q1 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax0 y7 y1 y9 m8
     ·exact FQ.g16 _k57 3 Q0 Q1 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax0 y7 y1 y9 m8
    ·rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
     ·rcases h.cash67 with y0|⟨y0,m1⟩
      ·exact False.elim (FQ.f1 _k41 0 y1 y0)
      ·exact FQ.g16 _k57 4 Q0 Q1 n6 Q2 Q9 Q8 n4 av ie lm high.eq high.w2 m0 wax1 ge8 m1
     ·exact FQ.g16 _k57 5 Q0 Q1 n6 Q2 Q4 Q9 Q8 ut high.eq high.w2 m0 wax1 ge8 y1 y9 m8
     ·exact FQ.g16 _k57 6 Q0 Q1 Q2 Q9 Q8 ut ie lm high.w2 high.w5 m0 wax1 ge8 y1 y9 m8
     ·exact FQ.g16 _k57 7 Q0 Q1 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax1 ge8 y1 y9 m8
     ·exact FQ.g16 _k57 7 Q0 Q1 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax1 ge8 y1 y9 m8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m0 with y1|⟨y1,y9⟩|y1
   ·exact FQ.g16 _k57 8 Q1 n6 Q2 n8 J0 J1 Q8 n5 n2 av la high.eq m0 x1 y y1
   ·exact FQ.g16 _k57 9 n6 Q2 n8 J0 J1 Q8 n5 n2 av la high.eq m0 x1 y y1 y9
   ·rcases h.mains60 high with ⟨y0,m1⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4,x8⟩|⟨y0,m1,m6,m4,x8⟩
    ·rcases h.cash67 with y3|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k41 0 y0 y3)
     ·exact FQ.g16 _k57 10 Q1 n6 Q2 Q9 Q8 n5 av ie lm high.eq high.w2 m0 x1 y y1 m3
    ·exact FQ.g16 _k57 11 Q1 n6 Q2 Q4 Q9 Q8 ut high.eq high.w2 m0 x1 y y1 y0 m1 m4
    ·exact FQ.g16 _k57 12 Q1 Q2 Q9 Q8 n5 ut lm high.eq high.w2 m0 x1 y y1 y0 m1 m4
    ·exact FQ.g16 _k57 13 Q1 n6 n8 Q9 Q8 ut ie lm high.eq m0 x1 y y1 y0 m1 m4
    ·exact FQ.g16 _k57 13 Q1 n6 n8 Q9 Q8 ut ie lm high.eq m0 x1 y y1 y0 m1 m4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m0 with y1|⟨y1,y9,m5⟩|y1
   ·exact FQ.g16 _k57 14 Q1 n6 Q2 n8 J0 J1 Q8 n5 n2 av la high.eq m0 x1 y y1
   ·exact FQ.g16 _k57 15 n6 Q2 J0 J1 Q8 n5 n2 av lm la high.w2 m0 x1 y y1 y9
   ·exact FQ.g16 _k57 16 Q1 n6 Q2 Q9 Q8 n4 ut av ie lm high.eq high.w2 m0 x1 y y1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k57 17 Q1 n6 Q2 n8 J0 J1 Q8 n5 n2 av cm la high.eq high.w2 x1 y
theorem payCase72x32x71r1:Rules53 .g 32 ⟨10000003000,8267581509,-9398112841,2296733890,5379470278,-7676203768,-1644257240,0,432558877,12326803876,139567346,200628253,-3026097363,10,334871661,0,187401213⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q3:=h.q.hr;have Q7:=h.limit;have Q8:=h.cz;have Q9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y6,x5,u7⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩
  ·exact FQ.g14 _k51 3 Q0 Q2 h.q.hs Q9 Q8 n5 n2 un ue ezr erz y4 y6 u7
  ·rcases h.noGPay with y1|⟨y1,y9⟩|y1
   ·rcases h.zeros60 with ⟨y0,m1⟩|⟨y0,m1⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩
    ·rcases h.cash67 with y3|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k41 0 y0 y3)
     ·exact FQ.g15 _k53 7 Q0 Q1 n8 Q9 Q8 n5 un ezr erz az hz.hw y4 y6 y1 m3
    ·exact FQ.g15 _k53 8 Q0 Q1 n8 n9 h.so Q8 Q7 n5 ut ez y4 y6 y1 y0 m1
    ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,m3⟩|y3|y3|y3
     ·exact False.elim (FQ.f1 _k41 1 y0 y3)
     ·exact False.elim (FQ.f3 _k43 0 m1 y3)
     ·exact FQ.g15 _k53 9 Q0 Q1 n6 n8 Q3 Q9 Q8 ut erz y4 y6 y1 y0 m4 y3
     ·exact FQ.g15 _k53 10 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 y3
     ·exact FQ.g15 _k53 11 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 m3
     ·exact FQ.g15 _k53 12 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 ut erz y4 y6 y0 m6 y3
     ·exact FQ.g15 _k53 13 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 y3
     ·exact FQ.g15 _k53 14 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 y3
    ·rcases h.zero66 with y3|y3|y3|y3
     ·exact False.elim (FQ.f1 _k41 1 y0 y3)
     ·exact False.elim (FQ.f3 _k43 0 m1 y3)
     ·rcases h.alignedZero73 y0 m1 with ⟨y5,alignedPay⟩|⟨⟨y5,m7⟩,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩
      ·rcases alignedPay with y8|y8
       ·exact FQ.g15 _k53 15 Q0 Q1 Q3 Q9 Q8 ut ezr erz y4 y6 y1 y0 m4 y3 y8
       ·exact FQ.g15 _k53 16 Q0 Q1 n6 n9 Q3 Q9 Q8 Q7 ut erz hz.hw y4 y6 y0 y8
      ·rcases alignedPay with y8|⟨y8,x2⟩
       ·exact FQ.g15 _k53 15 Q0 Q1 Q3 Q9 Q8 ut ezr erz y4 y6 y1 y0 m4 y3 y8
       ·exact FQ.g15 _k53 17 Q0 Q1 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y3 x2
      ·exact FQ.g15 _k53 18 Q0 Q1 n8 Q3 Q9 Q8 ut erz y4 y6 y1 y0 m4 y3 y5
      ·rcases alignedPay with y8|y8
       ·exact FQ.g15 _k53 15 Q0 Q1 Q3 Q9 Q8 ut ezr erz y4 y6 y1 y0 m4 y3 y8
       ·exact FQ.g15 _k53 19 Q0 Q1 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y3 y8
      ·rcases alignedPay with y8|y8
       ·exact FQ.g15 _k53 15 Q0 Q1 Q3 Q9 Q8 ut ezr erz y4 y6 y1 y0 m4 y3 y8
       ·exact FQ.g15 _k53 20 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y8
     ·exact FQ.g15 _k53 21 Q0 Q1 n9 Q9 Q8 ut ez erz y4 y6 y1 y0 m6 m4 y3
    ·exact FQ.g15 _k53 22 Q0 Q1 n8 Q3 Q9 Q8 ut ez ezr erz y4 y6 y0 m6 m4
    ·rcases h.zero66 with y3|y3|y3|y3
     ·exact False.elim (FQ.f1 _k41 1 y0 y3)
     ·exact False.elim (FQ.f3 _k43 0 m1 y3)
     ·rcases h.vCases with y5|⟨y5,m7,x4,u2,u6,u9⟩
      ·rcases h.alignedZero73 y0 m1 with ⟨y8,alignedPay⟩|⟨⟨y8,x2⟩,alignedPay⟩|⟨y8,alignedPay⟩|⟨y8,alignedPay⟩|⟨y8,alignedPay⟩
       ·rcases alignedPay with m2|m2
        ·exact FQ.g15 _k53 23 Q0 Q1 Q3 Q9 Q8 ut erz y4 y6 y1 y0 m4 y3 y5 m2
        ·exact FQ.g15 _k53 10 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 m2
       ·rcases alignedPay with m2|⟨m2,u1⟩
        ·exact FQ.g15 _k53 23 Q0 Q1 Q3 Q9 Q8 ut erz y4 y6 y1 y0 m4 y3 y5 m2
        ·exact FQ.g15 _k53 11 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 u1
       ·exact FQ.g15 _k53 24 Q0 Q1 n6 n8 Q3 Q9 Q8 ut ez erz y4 y6 y0 m4 y8
       ·rcases alignedPay with m2|m2
        ·exact FQ.g15 _k53 23 Q0 Q1 Q3 Q9 Q8 ut erz y4 y6 y1 y0 m4 y3 y5 m2
        ·exact FQ.g15 _k53 13 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 m2
       ·rcases alignedPay with m2|m2
        ·exact FQ.g15 _k53 23 Q0 Q1 Q3 Q9 Q8 ut erz y4 y6 y1 y0 m4 y3 y5 m2
        ·exact FQ.g15 _k53 14 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 m2
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
       exact False.elim (FQ.f7 _k46 0 n6 n9 y4 y1 m6 y5 vr vw)
     ·exact FQ.g15 _k53 25 Q0 Q1 n9 Q9 Q8 ut ez erz y4 y6 y1 y0 m6 m4 y3
    ·rcases h.zero66 with y3|y3|y3|y3
     ·exact False.elim (FQ.f1 _k41 1 y0 y3)
     ·exact False.elim (FQ.f3 _k43 0 m1 y3)
     ·rcases h.vCases with y5|⟨y5,m7,x4,u2,u6,u9⟩
      ·rcases h.alignedZero73 y0 m1 with ⟨y8,alignedPay⟩|⟨⟨y8,x2⟩,alignedPay⟩|⟨y8,alignedPay⟩|⟨y8,alignedPay⟩|⟨y8,alignedPay⟩
       ·rcases alignedPay with m2|m2
        ·exact FQ.g15 _k53 26 Q0 Q1 Q3 Q9 Q8 ut erz y4 y6 y1 y0 m4 y3 y5 m2
        ·exact FQ.g15 _k53 10 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 m2
       ·rcases alignedPay with m2|⟨m2,u1⟩
        ·exact FQ.g15 _k53 26 Q0 Q1 Q3 Q9 Q8 ut erz y4 y6 y1 y0 m4 y3 y5 m2
        ·exact FQ.g15 _k53 11 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 u1
       ·exact FQ.g15 _k53 27 Q0 Q1 n6 n8 Q3 Q9 Q8 ut ez erz y4 y6 y0 m4 y8
       ·rcases alignedPay with m2|m2
        ·exact FQ.g15 _k53 26 Q0 Q1 Q3 Q9 Q8 ut erz y4 y6 y1 y0 m4 y3 y5 m2
        ·exact FQ.g15 _k53 13 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 m2
       ·rcases alignedPay with m2|m2
        ·exact FQ.g15 _k53 26 Q0 Q1 Q3 Q9 Q8 ut erz y4 y6 y1 y0 m4 y3 y5 m2
        ·exact FQ.g15 _k53 14 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 m2
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
       exact False.elim (FQ.f7 _k46 0 n6 n9 y4 y1 m6 y5 vr vw)
     ·exact FQ.g15 _k53 28 Q0 Q1 n9 Q9 Q8 ut ez erz y4 y6 y1 y0 m6 m4 y3
   ·rcases h.cash67 with y0|⟨y0,m1⟩
    ·exact False.elim (FQ.f1 _k41 0 y1 y0)
    ·exact FQ.g15 _k53 29 Q0 Q1 n8 Q9 Q8 n5 n4 un ezr erz az hz.hw y4 y6 m1
   ·rcases h.zeros60 with ⟨y0,m1⟩|⟨y0,m1⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩
    ·rcases h.cash67 with y3|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k41 0 y0 y3)
     ·exact FQ.g15 _k53 30 Q0 Q1 n6 n8 Q3 Q9 Q8 av ez ezr erz y4 y6 y1 m3
    ·exact FQ.g15 _k53 31 Q0 Q1 h.q.he.2 Q2 Q9 Q8 Q7 n2 un ez ezr y4 y6 y1 m1
    ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,m3⟩|y3|y3|y3
     ·exact False.elim (FQ.f1 _k41 1 y0 y3)
     ·exact False.elim (FQ.f3 _k43 0 m1 y3)
     ·exact FQ.g15 _k54 0 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 ut erz y4 y6 y0 m4 y3
     ·exact FQ.g15 _k53 10 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 y3
     ·exact FQ.g15 _k53 11 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 m3
     ·exact FQ.g15 _k53 12 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 ut erz y4 y6 y0 m6 y3
     ·exact FQ.g15 _k53 13 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 y3
     ·exact FQ.g15 _k53 14 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 y3
    ·rcases h.zero66 with y3|y3|y3|y3
     ·exact False.elim (FQ.f1 _k41 1 y0 y3)
     ·exact False.elim (FQ.f3 _k43 0 m1 y3)
     ·rcases h.alignedZero73 y0 m1 with ⟨y5,alignedPay⟩|⟨⟨y5,m7⟩,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩
      ·rcases alignedPay with y8|y8
       ·exact FQ.g15 _k54 1 Q0 Q1 n6 Q2 Q3 Q9 Q8 ut erz hz.hw y4 y6 y0 y5 y8
       ·exact FQ.g15 _k54 2 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y8
      ·rcases alignedPay with y8|⟨y8,x2⟩
       ·exact FQ.g15 _k54 3 Q0 Q1 Q2 n8 Q3 Q9 Q8 ut erz y4 y6 y0 y3 m7 y8
       ·exact FQ.g15 _k53 17 Q0 Q1 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y3 x2
      ·exact FQ.g15 _k54 4 Q0 Q1 Q2 n8 Q3 Q9 Q8 ut erz y4 y6 y0 m4 y3 y5
      ·rcases alignedPay with y8|y8
       ·exact FQ.g15 _k54 5 Q0 Q1 n8 Q3 Q9 Q8 ut erz y4 y6 y0 m4 y3 y5 y8
       ·exact FQ.g15 _k53 19 Q0 Q1 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y3 y8
      ·rcases alignedPay with y8|y8
       ·exact FQ.g15 _k54 6 Q0 Q1 n8 Q3 Q9 Q8 ut erz y4 y6 y0 m4 y3 y5 y8
       ·exact FQ.g15 _k53 20 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y8
     ·rcases h.zero67 with y5|y5|y5|⟨y5,m7⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k41 1 y0 y5)
      ·exact False.elim (FQ.f3 _k43 0 m1 y5)
      ·exact FQ.g15 _k54 7 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 ut erz y4 y6 y0 y3 y5
      ·exact FQ.g15 _k54 8 Q0 Q1 n6 Q2 n8 Q9 Q8 n2 un ezr erz y4 y6 y3 m7
      ·exact FQ.g15 _k54 9 Q0 Q1 n8 Q3 h.q.ha Q9 Q8 re ut erz y4 y6 y0 m4 y5
      ·exact FQ.g15 _k54 10 Q0 Q1 n6 n8 Q9 Q8 n2 un ezr erz y4 y6 m4 y3 y5
      ·exact FQ.g15 _k54 11 Q0 Q1 n8 Q3 Q9 Q8 re ut erz y4 y6 y0 m6 y3 y5
    ·exact FQ.g15 _k54 12 Q0 Q1 n8 Q3 Q9 Q8 re ut ez erz y4 y6 y0 m6 m4
    ·rcases h.alignedZero73 y0 m1 with ⟨y3,alignedPay⟩|⟨⟨y3,m3⟩,alignedPay⟩|⟨y3,alignedPay⟩|⟨y3,alignedPay⟩|⟨y3,alignedPay⟩
     ·rcases alignedPay with y5|y5
      ·exact FQ.g15 _k54 13 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 ut erz y4 y6 y0 y3 y5
      ·exact FQ.g15 _k54 2 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y5
     ·rcases alignedPay with y5|⟨y5,m7⟩
      ·exact FQ.g15 _k54 14 Q0 Q1 n8 Q3 Q9 Q8 re ut ue erz y4 y6 y0 m3 y5
      ·exact FQ.g15 _k54 15 Q0 Q1 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 y5 m7
     ·exact FQ.g15 _k54 16 Q0 Q1 n8 n9 Q3 Q9 Q8 ut erz hz.hw y4 y6 y0 m4 y3
     ·rcases alignedPay with y5|y5
      ·exact FQ.g15 _k54 17 Q0 Q1 n8 Q3 Q9 Q8 re ut erz y4 y6 y0 m4 y3 y5
      ·exact FQ.g15 _k54 18 Q0 Q1 n8 n9 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 y5
     ·rcases alignedPay with y5|y5
      ·exact FQ.g15 _k54 19 Q0 Q1 n8 Q3 Q9 Q8 re ut erz y4 y6 y0 m4 y3 y5
      ·exact FQ.g15 _k53 20 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y5
    ·rcases h.alignedZero73 y0 m1 with ⟨y3,alignedPay⟩|⟨⟨y3,m3⟩,alignedPay⟩|⟨y3,alignedPay⟩|⟨y3,alignedPay⟩|⟨y3,alignedPay⟩
     ·rcases alignedPay with y5|y5
      ·exact FQ.g15 _k54 13 Q0 Q1 n6 Q2 n8 Q3 Q9 Q8 ut erz y4 y6 y0 y3 y5
      ·exact FQ.g15 _k53 10 Q0 Q1 n6 n8 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 y5
     ·rcases alignedPay with y5|⟨y5,m7⟩
      ·exact FQ.g15 _k54 14 Q0 Q1 n8 Q3 Q9 Q8 re ut ue erz y4 y6 y0 m3 y5
      ·exact FQ.g15 _k54 20 Q0 Q1 n8 n9 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 m7
     ·exact FQ.g15 _k54 21 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 ut erz y4 y6 y0 m4 y3
     ·rcases alignedPay with y5|y5
      ·exact FQ.g15 _k54 22 Q0 Q1 n8 Q3 Q9 Q8 re ut erz y4 y6 y0 m4 y3 y5
      ·exact FQ.g15 _k54 18 Q0 Q1 n8 n9 Q3 Q9 Q8 Q7 ut ez erz y4 y6 y0 y5
     ·rcases alignedPay with y5|y5
      ·exact FQ.g15 _k54 23 Q0 Q1 n8 Q3 Q9 Q8 re ut erz y4 y6 y0 m4 y3 y5
      ·exact FQ.g15 _k53 20 Q0 Q1 n6 n8 n9 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y5
  ·rcases h.fix with y1|⟨y1,y9,m5⟩
   ·rcases h.noGPay with y0|⟨y0,m1⟩|y0
    ·exact FQ.g15 _k54 24 Q0 Q1 n6 n8 n9 Q9 Q8 n5 ut erz az y4 y6 y1 y0
    ·exact False.elim (FQ.f1 _k41 1 y1 y0)
    ·exact FQ.g15 _k54 25 Q0 Q1 n8 n9 Q3 h.q.ha Q9 Q8 ut ezr erz y4 y6 y1 y0
   ·rcases h.cash67 with y0|⟨y0,m1⟩
    ·exact False.elim (FQ.f1 _k41 0 y1 y0)
    ·exact FQ.g15 _k54 26 Q0 Q1 n6 n8 n9 Q3 h.q.ha Q9 Q8 n4 ezr erz y4 y6 m1
  ·rcases h.fix with y1|⟨y1,y9,m5⟩
   ·exact FQ.g14 _k51 4 Q0 Q1 n8 n9 Q3 Q9 Q8 ut rb ez erz y4 y6 y1
   ·exact FQ.g15 _k54 27 Q0 Q1 n6 n8 n9 Q3 h.q.ha Q9 Q8 n4 ezr erz y4 y6 m5
  ·exact FQ.g14 _k51 5 Q0 Q1 Q2 Q9 Q8 n5 ut uv uk ez kz kwz y4 y6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have n7:=h.q.he.2;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q4:=h.q.ha;have Q8:=h.cz;have Q9:=h.bi;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6,x5⟩|⟨y4,y6,x5⟩|⟨y4,y6⟩
  ·rcases hf with y1|y1
   ·rcases splitGap53 h.q.hp (by decide) (31) with y0|y0
    ·exact FQ.g16 _k57 18 Q1 n7 Q4 Q9 Q8 n2 n4 un uk cm hg ie lf y6 y1 y0
    ·rcases h.bucket hg with y3|⟨y3,m3⟩|⟨y3,m3⟩|⟨y3,m3⟩
     ·rcases splitMultiple53 hb0 (by decide) (-49) with y5|y5
      ·rcases h.vCases with y8|⟨y8,x2,x9,u3,k0,k2⟩
       ·exact FQ.g16 _k57 19 Q0 Q1 n6 Q4 h.q.hK Q9 Q8 n4 uk ie lf y6 y0 y3 y5 y8
       ·exact FQ.g15 _k54 28 Q0 Q1 n9 Q9 Q8 un uk ie lf y6 y0 y3 y5 y8 k0
      ·exact FQ.g16 _k57 20 Q0 Q1 Q2 n9 Q9 Q8 n2 n4 un av uk ie y6 y0 y3 y5
     ·exact FQ.g16 _k57 21 Q1 n7 Q2 Q9 Q8 n2 n4 un av uk ie lf y6 y1 y3 m3
     ·exact FQ.g16 _k57 22 Q1 Q2 n9 h.q.hK Q9 Q8 n2 n4 av uk ie lf y6 y1 y3 m3
     ·exact FQ.g16 _k57 23 Q1 n7 Q2 h.q.hK Q9 Q8 n2 n4 av uk ie lf y6 y1 y3 m3
   ·exact FQ.g16 _k57 24 Q1 n6 Q2 n8 Q4 h.b0 J1 Q8 n5 n2 av cm hg y4 y6 y1
  ·rcases h.far1 hg more y4 with y1|y1
   ·rcases hf with y0|y0
    ·exact FQ.g15 _k54 29 Q1 n6 Q2 Q9 J1 Q8 n5 um ut cm hg ie y4 y6 y0
    ·rcases splitGap53 h.q.hp (by decide) (17) with y3|y3
     ·exact FQ.g16 _k57 25 Q1 n7 n8 Q4 h.b0 J1 Q8 n5 n2 av cm hg y4 y6 y0 y3
     ·rcases h.bucket hg with y5|⟨y5,m7⟩|⟨y5,m7⟩|⟨y5,m7⟩
      ·rcases h.uCases with y8|⟨y8,x2,x9,u3,k0⟩
       ·rcases step53 k (14) with m2|m2
        ·exact FQ.g15 _k54 30 Q0 Q1 n8 h.b0 J1 Q8 n5 n2 ie y4 y6 y3 y5 y8 m2
        ·exact FQ.g15 _k54 31 Q0 Q1 Q2 Q9 J1 Q8 n5 n2 ie y4 y6 y3 y5 y8 m2
       ·exact FQ.g16 _k57 26 Q0 Q1 n6 Q2 h.b0 J1 Q8 n5 um uv hg y4 y6 y0 x2 x9
      ·exact FQ.g16 _k57 27 Q1 n6 Q2 n8 Q4 h.b0 J1 Q8 n5 n2 av y4 y6 y0 y5 m7
      ·exact FQ.g16 _k57 28 Q1 n6 Q2 n8 Q4 h.b0 J1 Q8 n5 n2 av y4 y6 y0 y5 m7
      ·exact FQ.g16 _k57 29 Q1 n6 Q2 n8 Q4 h.b0 J1 Q8 n5 n2 av y4 y6 y0 y5 m7
   ·exact FQ.g15 _k55 0 Q1 n6 Q2 Q9 J1 Q8 n5 um ut cm ie gr y4 y6 y1
  ·rcases id hp with y1|⟨y1,y9⟩|y1
   ·exact False.elim (FQ.f3 _k43 1 y4 y1)
   ·exact FQ.g15 _k55 1 n6 Q2 Q9 J1 Q8 n5 ut uv cm hg ie gr y4 x5 y9
   ·exact FQ.g16 _k57 30 Q1 Q2 n9 Q9 Q8 n2 n4 uv av cm ie gr her hw x5 y1
  ·exact FQ.g16 _k57 31 Q1 Q2 n9 Q9 Q8 n2 n4 uv av cm ie gr her hw y4 x5
  ·exact FQ.g16 _k58 0 Q1 Q2 n9 Q9 Q8 n2 n4 uv av cm ie gr her hw y4 y6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n5:=h.pay.pos;have n6:=h.q.he.1;have n8:=h.q.hv.1;have Q0:=h.q.hc;have Q2:=h.q.hi;have Q8:=h.cz;have Q9:=h.bi;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m0|m0
  ·specialize eqn m0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with y1|y1
    ·exact FQ.g17 _k61 4 Q0 n6 Q2 n8 h.q.ha Q9 J1 Q8 n5 n2 av hg hs hL wax0 wax1 y1
    ·exact FQ.g16 _k58 1 Q0 n6 Q2 Q9 J1 Q8 n5 um ut hg ie hs hL wax0 wax1 y1
   ·rcases nu with y1|y1
    ·exact FQ.g17 _k61 5 Q0 n6 Q2 n8 h.q.ha Q9 J1 Q8 n5 n2 av hg hs wax0 wax1 wax3 y1
    ·exact FQ.g16 _k58 2 Q0 n6 Q2 Q9 J1 Q8 n5 um ut hg ie hs wax0 wax1 wax3 y1
   ·rcases nu with y1|y1
    ·exact FQ.g17 _k61 6 Q0 n6 Q2 n8 h.q.ha Q9 J1 Q8 n5 n2 av hg hs wax0 wax1 wax3 y1
    ·exact FQ.g16 _k58 3 Q0 n6 Q2 Q9 J1 Q8 n5 um ut hg ie hs wax0 wax1 wax3 y1
   ·exact FQ.g15 _k55 2 Q0 Q2 h.q.hr h.q.hs Q9 Q8 n5 n2 un ue ie hs m0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with y1|y1
   ·exact FQ.g17 _k61 7 n6 Q2 n8 h.q.ha h.b0 J1 Q8 n5 n2 av cm hk hL lmu m0 y y1
   ·exact FQ.g16 _k58 4 n6 Q2 Q9 J1 Q8 n5 n2 ur cm ie hs rv lmu m0 y y1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have n7:=h.q.he.2;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q4:=h.q.ha;have Q8:=h.cz;have Q9:=h.bi;have J0:=h.b0;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m0|⟨m0,x1⟩|⟨m0,x1⟩|⟨m0,x1⟩
  ·specialize one m0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k47 0 n8 n9 Q4 J0 J1 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k47 1 n8 n9 Q4 J0 J1 hg hw high.eq wax0)
   ·exact FQ.g16 _k58 5 Q0 n8 Q4 J0 J1 Q8 n5 n2 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with y1|y1
    ·rcases step53 r (28) with y0|y0
     ·exact False.elim (FQ.f8 _k47 2 n8 n9 Q4 J0 J1 hg high.eq wax0 y0)
     ·exact FQ.g16 _k58 6 Q0 Q1 n8 J0 J1 Q8 n5 ut av hg la high.eq wax0 wax1 y1 y0
    ·rcases h.uCases with y0|⟨y0,m1,m6,m4,x8⟩
     ·exact FQ.g15 _k55 3 Q0 Q1 n6 Q2 Q9 J1 Q8 n5 n2 ie m0 wax0 wax1 y1 y0
     ·rcases step53 r (30) with y3|y3
      ·exact False.elim (FQ.f9 _k48 0 n8 J0 J1 hg ie high.eq wax0 y1 m6 y3)
      ·exact FQ.g15 _k55 4 Q0 Q1 n6 Q2 Q9 J1 Q8 n5 uv m0 wax0 wax1 y0 m1 y3
   ·exact FQ.g16 _k58 7 Q0 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av hg high.eq wax0 wax1 wax3
   ·rcases step53 r (22) with y1|y1
    ·rcases splitGap53 h.q.hp (by decide) (10) with y0|y0
     ·exact False.elim (FQ.f9 _k48 1 n7 n8 n9 Q4 J0 J1 hg high.eq wax0 y0)
     ·exact False.elim (FQ.f9 _k48 2 n8 Q4 J0 J1 hg ie high.eq wax0 y1 y0)
    ·rcases h.uCases with y0|⟨y0,m1,m6,m4,x8⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with y3|y3
      ·rcases h.vCases with y5|⟨y5,m7,x4,u2,u6,u9⟩
       ·exact FQ.g16 _k58 8 Q0 Q1 Q2 J0 Q8 n5 n2 hg la high.eq wax0 wax2 y1 y0 y3 y5
       ·exact False.elim (FQ.f6 _k45 0 n7 hg high.eq wax0 y3 m7 u2)
      ·exact FQ.g15 _k55 5 Q0 Q1 n6 Q2 Q9 J1 Q8 n5 n2 ie m0 wax0 wax2 y0 y3
     ·rcases step53 k (21) with y3|y3
      ·exact FQ.g16 _k58 9 Q0 Q1 n8 J0 J1 Q8 n5 um hg ie high.eq wax0 wax2 m1 m6 y3
      ·exact FQ.g16 _k58 10 Q0 Q1 n6 Q2 Q9 Q8 n5 uv hg high.eq wax0 wax2 y0 m1 m6 y3
   ·rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
    ·rcases h.cash67 with y0|⟨y0,m1⟩
     ·exact False.elim (FQ.f1 _k41 0 y1 y0)
     ·rcases splitGap53 h.q.hp (by decide) (10) with y3|y3
      ·exact FQ.g16 _k58 11 Q0 n7 n8 Q4 Q9 Q8 n5 av hg lm high.w2 wax0 wax1 wax2 m1 y3
      ·rcases h.uCases with y5|⟨y5,m7,x4,u2,u6⟩
       ·rcases splitGap53 h.modT (by decide) (10) with y8|y8
        ·rcases step53 p (18) with m2|m2
         ·rcases step53 a (1) with x0|x0
          ·exact False.elim (FQ.f10 _k49 0 n6 Q2 un high.eq m0 wax0 m1 y3 y8 m2 x0)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with x6|x6
           ·exact False.elim (FQ.f2 _k42 0 ay x0 x6)
           ·rcases step53 k (26) with u0|u0
            ·exact False.elim (FQ.f11 _k50 0 n8 un ie lm high.eq high.w5 m0 wax0 m1 y8 m2 u0)
            ·exact FQ.g16 _k58 12 Q0 Q2 Q9 Q8 ie high.eq high.w5 m0 wax0 wax1 wax2 m1 y5 y8 m2 u0
         ·rcases step53 k (26) with x0|x0
          ·exact FQ.g16 _k58 13 Q0 n8 Q9 Q8 ie high.eq high.w5 m0 wax0 wax1 wax2 m1 y3 y5 y8 x0
          ·exact FQ.g16 _k58 14 Q0 Q2 Q9 Q8 ie high.eq high.w2 m0 wax0 wax1 wax2 m1 y3 y5 y8 x0
        ·rcases step53 k (26) with m2|m2
         ·exact FQ.g16 _k58 15 Q0 n8 Q9 Q8 n5 ie high.eq high.w5 m0 wax0 wax1 wax2 m1 y3 y5 m2
         ·rcases h.vCases with x0|⟨x0,k6,p3,p4,k9,p0⟩
          ·rcases step53 T (46) with x6|x6
           ·rcases splitGap53 h.modT (by decide) (11) with u0|u0
            ·exact FQ.g16 _k58 16 Q0 n6 Q2 Q9 Q8 high.eq m0 wax0 wax1 wax2 m1 y3 y5 m2 x0 u0
            ·exact False.elim (FQ.f2 _k42 1 un x6 u0)
           ·rcases splitGap53 h.modT (by decide) (11) with u0|u0
            ·exact False.elim (FQ.f2 _k42 2 y5 x6 u0)
            ·exact FQ.g16 _k58 17 Q0 n6 Q2 Q9 Q8 n4 high.eq m0 wax0 wax1 wax2 y3 y5 m2 x0 u0
          ·exact False.elim (FQ.f2 _k42 3 un y8 k9)
       ·rcases splitGap53 h.q.hp (by decide) (11) with y8|y8
        ·exact FQ.g16 _k58 18 Q0 Q9 Q8 n5 uv ie lm high.eq m0 wax0 wax1 wax2 m1 y5 x4 y8
        ·exact FQ.g16 _k58 19 Q0 n6 Q2 Q9 Q8 n4 uv high.eq high.w5 m0 wax0 wax1 wax2 m1 y5 y8
    ·rcases splitGap53 h.q.hp (by decide) (10) with y0|y0
     ·exact FQ.g16 _k58 20 Q0 n8 Q4 Q9 Q8 ut high.eq high.w2 m0 wax0 wax1 wax2 y1 y9 m8 y0
     ·rcases h.vCases with y3|⟨y3,m3,x3,m9,u5,u4⟩
      ·rcases step53 p (79) with y5|y5
       ·exact FQ.g16 _k58 21 Q0 Q9 Q8 ut ie high.eq m0 wax0 wax1 wax2 y1 y9 m8 y0 y3 y5
       ·exact FQ.g16 _k58 22 Q0 n6 Q2 Q9 Q8 ut high.eq m0 wax0 wax1 wax2 y1 y9 y0 y3 y5
      ·exact FQ.g16 _k58 23 Q0 Q2 Q9 Q8 n2 ie high.eq m0 wax0 wax1 wax2 m8 y0 y3 m3 u4
    ·rcases h.vCases with y0|⟨y0,m1,m6,m4,x8,u8⟩
     ·exact FQ.g16 _k58 24 Q0 Q2 Q4 Q9 Q8 ut lm high.eq m0 wax0 wax1 wax2 y1 y9 m8 y0
     ·exact False.elim (FQ.f6 _k45 1 n7 Q2 high.w2 m5 y0 m1)
    ·exact FQ.g16 _k58 25 Q0 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax0 wax1 wax2 y1 y9 m8
    ·exact FQ.g16 _k58 25 Q0 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax0 wax1 wax2 y1 y9 m8
   ·rcases se m0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
     ·rcases h.cash67 with y0|⟨y0,m1⟩
      ·exact False.elim (FQ.f1 _k41 0 y1 y0)
      ·exact FQ.g16 _k58 26 Q0 Q1 n6 Q2 Q9 Q8 n4 av ie lm high.eq high.w2 m0 wax0 y7 m1
     ·exact FQ.g16 _k58 27 Q0 Q1 n6 Q2 n8 Q9 Q8 ut high.eq high.w2 m0 wax0 y7 y1 y9 m8
     ·exact FQ.g16 _k58 28 Q0 Q1 Q2 Q9 Q8 ut ie lm high.w2 high.w5 m0 wax0 y7 y1 y9 m8
     ·exact FQ.g16 _k58 29 Q0 Q1 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax0 y7 y1 y9 m8
     ·exact FQ.g16 _k58 29 Q0 Q1 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax0 y7 y1 y9 m8
    ·rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
     ·rcases h.cash67 with y0|⟨y0,m1⟩
      ·exact False.elim (FQ.f1 _k41 0 y1 y0)
      ·exact FQ.g16 _k58 30 Q0 Q1 n6 Q2 Q9 Q8 n4 av ie lm high.eq high.w2 m0 wax1 ge8 m1
     ·exact FQ.g16 _k58 31 Q0 Q1 n6 Q2 n8 Q9 Q8 ut high.eq high.w2 m0 wax1 ge8 y1 y9 m8
     ·exact FQ.g16 _k59 0 Q0 Q1 Q2 Q9 Q8 ut ie lm high.w2 high.w5 m0 wax1 ge8 y1 y9 m8
     ·exact FQ.g16 _k59 1 Q0 Q1 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax1 ge8 y1 y9 m8
     ·exact FQ.g16 _k59 1 Q0 Q1 n6 n8 Q9 Q8 ut ie lm high.eq m0 wax1 ge8 y1 y9 m8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m0 with y1|⟨y1,y9⟩|y1
   ·exact FQ.g16 _k59 2 Q1 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av high.eq m0 x1 y y1
   ·exact FQ.g16 _k59 3 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av high.eq m0 x1 y y1 y9
   ·rcases h.mains60 high with ⟨y0,m1⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4,x8⟩|⟨y0,m1,m6,m4,x8⟩
    ·rcases h.cash67 with y3|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k41 0 y0 y3)
     ·exact FQ.g16 _k59 4 Q1 n6 Q2 Q9 Q8 n5 av ie lm high.eq high.w2 m0 x1 y y1 m3
    ·exact FQ.g16 _k59 5 Q1 n6 Q2 n8 Q9 Q8 ut high.eq high.w2 m0 x1 y y1 y0 m1 m4
    ·exact FQ.g16 _k59 6 Q1 Q2 Q9 Q8 n5 ut lm high.eq high.w2 m0 x1 y y1 y0 m1 m4
    ·exact FQ.g16 _k59 7 Q1 n6 n8 Q9 Q8 ut ie lm high.eq m0 x1 y y1 y0 m1 m4
    ·exact FQ.g16 _k59 7 Q1 n6 n8 Q9 Q8 ut ie lm high.eq m0 x1 y y1 y0 m1 m4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m0 with y1|⟨y1,y9,m5⟩|y1
   ·exact FQ.g16 _k59 8 Q1 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av high.eq m0 x1 y y1
   ·exact FQ.g16 _k59 9 n6 Q2 Q4 Q9 J1 Q8 n5 n2 av lm high.eq high.w2 m0 x1 y y9
   ·exact FQ.g16 _k59 10 Q1 n6 Q2 Q9 Q8 n2 n4 av ie lm high.eq high.w2 m0 x1 y y1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k59 11 Q1 n6 Q2 n8 Q4 Q9 J1 Q8 n5 n2 av cm high.eq high.w2 x1 y
theorem payCase72x32x90r1:Rules53 .g 32 ⟨10000003000,9790651988,-9398112841,2517571290,5158632878,-7676203768,-1687599160,0,373366108,11147237406,139567346,200628253,-2932850228,10,320568737,128292037,140633263⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q3:=h.q.hr;have Q4:=h.q.ha;have Q5:=h.q.hX;have Q7:=h.limit;have Q8:=h.cz;have Q9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y6,x5,u7⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩
  ·exact FQ.g15 _k55 6 Q0 Q2 h.q.hs Q9 Q8 n5 n2 un ue ezr erz y4 y6 x5 u7
  ·rcases h.noGPay with y1|⟨y1,y9⟩|y1
   ·rcases h.zeros60 with ⟨y0,m1⟩|⟨y0,m1⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩
    ·rcases h.cash67 with y3|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k41 0 y0 y3)
     ·exact FQ.g16 _k59 12 Q0 Q1 Q5 n6 n8 Q3 Q4 Q9 Q8 n5 ezr erz y4 y6 y1 m3
    ·exact FQ.g16 _k59 13 Q0 Q1 Q5 n6 n8 h.so Q8 Q7 n5 ut ez y4 y6 y1 y0 m1
    ·exact FQ.g16 _k59 14 Q0 Q1 Q5 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 m4
    ·rcases h.zero66 with y3|y3|y3|y3
     ·exact False.elim (FQ.f1 _k41 1 y0 y3)
     ·exact False.elim (FQ.f3 _k43 0 m1 y3)
     ·exact FQ.g16 _k59 15 Q0 Q1 Q5 Q3 Q9 Q8 Q7 ut ezr erz y4 y6 y1 y0 m4 y3
     ·exact FQ.g16 _k59 16 Q0 Q1 Q5 n9 Q9 Q8 ut ez erz y4 y6 y1 y0 m6 m4 y3
    ·exact FQ.g16 _k59 17 Q0 Q1 Q5 n8 Q3 Q9 Q8 ut ezr erz y4 y6 y1 y0 m6 m4
    ·rcases h.zero66 with y3|y3|y3|y3
     ·exact False.elim (FQ.f1 _k41 1 y0 y3)
     ·exact False.elim (FQ.f3 _k43 0 m1 y3)
     ·rcases h.vCases with y5|⟨y5,m7,x4,u2,u6,u9⟩
      ·rcases h.zero67 with y8|y8|y8|⟨y8,x2⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k41 1 y0 y8)
       ·exact False.elim (FQ.f3 _k43 0 m1 y8)
       ·exact FQ.g16 _k59 18 Q0 Q1 Q5 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 y8
       ·exact FQ.g16 _k59 19 Q0 Q1 Q5 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 x2
       ·exact FQ.g16 _k59 20 Q0 Q1 Q5 n6 n8 Q3 Q9 Q8 ut erz y4 y6 y1 y0 m4 y8
       ·exact FQ.g16 _k59 21 Q0 Q1 Q5 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 y8
       ·exact FQ.g16 _k59 22 Q0 Q1 Q5 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 y8
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
       exact False.elim (FQ.f7 _k46 0 n6 n9 y4 y1 m6 y5 vr vw)
     ·exact FQ.g16 _k59 23 Q0 Q1 Q5 n9 Q9 Q8 ut ez erz y4 y6 y1 y0 m6 m4 y3
    ·rcases h.zero66 with y3|y3|y3|y3
     ·exact False.elim (FQ.f1 _k41 1 y0 y3)
     ·exact False.elim (FQ.f3 _k43 0 m1 y3)
     ·rcases h.vCases with y5|⟨y5,m7,x4,u2,u6,u9⟩
      ·rcases h.zero67 with y8|y8|y8|⟨y8,x2⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k41 1 y0 y8)
       ·exact False.elim (FQ.f3 _k43 0 m1 y8)
       ·exact FQ.g16 _k59 18 Q0 Q1 Q5 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 y8
       ·exact FQ.g16 _k59 19 Q0 Q1 Q5 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 x2
       ·exact FQ.g16 _k59 24 Q0 Q1 Q5 n6 n8 Q3 Q9 Q8 ut erz y4 y6 y1 y0 m4 y8
       ·exact FQ.g16 _k59 21 Q0 Q1 Q5 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 y8
       ·exact FQ.g16 _k59 22 Q0 Q1 Q5 n6 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y1 y0 y8
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
       exact False.elim (FQ.f7 _k46 0 n6 n9 y4 y1 m6 y5 vr vw)
     ·exact FQ.g16 _k59 25 Q0 Q1 Q5 n9 Q9 Q8 ut ez erz y4 y6 y1 y0 m6 m4 y3
   ·rcases h.cash67 with y0|⟨y0,m1⟩
    ·exact False.elim (FQ.f1 _k41 0 y1 y0)
    ·exact FQ.g16 _k59 26 Q0 Q1 Q5 n6 Q2 n8 Q3 Q4 Q9 Q8 n4 ezr erz y4 y6 m1
   ·rcases h.zeros60 with ⟨y0,m1⟩|⟨y0,m1⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩
    ·rcases h.cash67 with y3|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k41 0 y0 y3)
     ·exact FQ.g16 _k59 27 Q0 Q1 Q5 n6 n8 Q4 Q9 Q8 av ue ezr erz y4 y6 y1 m3
    ·exact FQ.g16 _k59 28 Q0 Q1 Q5 h.q.he.2 Q2 Q9 Q8 Q7 n2 un ez ezr y4 y6 y1 m1
    ·exact FQ.g16 _k59 29 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 m4
    ·rcases h.zero66 with y3|y3|y3|y3
     ·exact False.elim (FQ.f1 _k41 1 y0 y3)
     ·exact False.elim (FQ.f3 _k43 0 m1 y3)
     ·rcases h.zero67 with y5|y5|y5|⟨y5,m7⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k41 1 y0 y5)
      ·exact False.elim (FQ.f3 _k43 0 m1 y5)
      ·exact FQ.g16 _k59 30 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y5
      ·exact FQ.g16 _k59 31 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 m7
      ·exact FQ.g16 _k60 0 Q0 Q1 Q5 Q2 n8 Q3 Q9 Q8 ut erz y4 y6 y0 m4 y3 y5
      ·exact FQ.g16 _k60 1 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y5
      ·exact FQ.g16 _k60 2 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y5
     ·rcases h.zero67 with y5|y5|y5|⟨y5,m7⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k41 1 y0 y5)
      ·exact False.elim (FQ.f3 _k43 0 m1 y5)
      ·exact FQ.g16 _k60 3 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 ut erz y4 y6 y0 y3 y5
      ·exact FQ.g16 _k60 4 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 ut erz y4 y6 y0 y3 m7
      ·exact FQ.g16 _k60 5 Q0 Q1 Q5 Q2 n8 Q3 Q4 Q9 Q8 ut erz y4 y6 y0 m4 y5
      ·exact FQ.g16 _k60 6 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 ut erz y4 y6 y0 y3 y5
      ·exact FQ.g16 _k60 7 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 ut erz y4 y6 y0 y3 y5
    ·exact FQ.g16 _k60 8 Q0 Q1 Q5 n8 Q4 Q9 Q8 re ut ue erz y4 y6 y0 m6 m4
    ·rcases h.zero67 with y3|y3|y3|⟨y3,m3⟩|y3|y3|y3
     ·exact False.elim (FQ.f1 _k41 1 y0 y3)
     ·exact False.elim (FQ.f3 _k43 0 m1 y3)
     ·exact FQ.g16 _k59 30 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y3
     ·exact FQ.g16 _k59 31 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 m3
     ·exact FQ.g16 _k60 9 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 ut erz y4 y6 y0 m4 y3
     ·exact FQ.g16 _k60 1 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y3
     ·exact FQ.g16 _k60 2 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y3
    ·rcases h.zero67 with y3|y3|y3|⟨y3,m3⟩|y3|y3|y3
     ·exact False.elim (FQ.f1 _k41 1 y0 y3)
     ·exact False.elim (FQ.f3 _k43 0 m1 y3)
     ·exact FQ.g16 _k59 30 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y3
     ·exact FQ.g16 _k59 31 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 m3
     ·exact FQ.g16 _k60 10 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 ut erz y4 y6 y0 m4 y3
     ·exact FQ.g16 _k60 1 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y3
     ·exact FQ.g16 _k60 2 Q0 Q1 Q5 n6 Q2 n8 Q3 Q9 Q8 Q7 ut erz y4 y6 y0 y3
  ·rcases h.fix with y1|⟨y1,y9,m5⟩
   ·exact FQ.g15 _k55 7 Q0 Q1 Q5 n6 n8 Q3 Q9 Q8 ut rb ez erz y4 y6 y1
   ·exact FQ.g16 _k60 11 Q0 Q1 Q5 n6 n8 n9 Q3 Q4 Q9 Q8 n4 ezr erz y4 y6 m5
  ·exact FQ.g16 _k60 12 Q0 Q1 Q5 n6 n8 Q3 Q4 Q9 Q8 n4 rb ez ezr erz y4 y6
  ·exact FQ.g15 _k55 8 Q0 Q1 Q5 Q2 Q9 Q8 n5 n2 ut uk ez kz kwz y4 y6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have n9:=h.q.hv.2;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q5:=h.q.hX;have Q8:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6,x5⟩|⟨y4,y6,x5⟩|⟨y4,y6⟩
  ·rcases hf with y1|y1
   ·exact FQ.g16 _k60 13 Q1 Q5 Q2 n9 h.q.hK h.bi h.so Q8 n5 n2 uv cm hg ie y6 y1
   ·exact FQ.g17 _k61 8 Q1 Q5 n6 Q2 h.q.hv.1 h.q.ha h.b0 h.so Q8 n5 n2 av cm hg y4 y6 y1
  ·rcases h.far1 hg more y4 with y1|y1
   ·rcases hf with y0|y0
    ·exact FQ.g16 _k60 14 Q1 n6 Q2 h.b0 h.so Q8 n5 ut uv cm hg ie y4 y6 y1 y0
    ·exact FQ.g17 _k61 9 Q1 n6 Q2 h.q.hv.1 h.q.ha h.b0 h.so Q8 n5 n2 av cm hg y4 y6 y1 y0
   ·exact FQ.g16 _k60 15 Q1 Q5 Q2 h.b0 h.so Q8 n5 um ut uv cm ie gr y4 y6 y1
  ·rcases id hp with y1|⟨y1,y9⟩|y1
   ·exact False.elim (FQ.f3 _k43 1 y4 y1)
   ·exact FQ.g16 _k60 16 Q5 n6 Q2 h.b0 Q8 n5 ut uv cm hg ie ef gr y4 x5 y9
   ·exact FQ.g17 _k61 10 Q1 Q5 Q2 n9 h.bi Q8 n2 n4 uv av cm ie gr her hw x5 y1
  ·exact FQ.g17 _k61 11 Q1 Q5 Q2 n9 h.bi Q8 n2 n4 uv av cm ie gr her hw y4 x5
  ·exact FQ.g17 _k61 12 Q1 Q5 Q2 n9 h.bi Q8 n2 n4 uv av cm ie gr her hw y4 y6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n5:=h.pay.pos;have n6:=h.q.he.1;have n8:=h.q.hv.1;have Q0:=h.q.hc;have Q2:=h.q.hi;have Q8:=h.cz;have J0:=h.b0;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m0|m0
  ·specialize eqn m0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with y1|y1
    ·exact FQ.g18 _k63 0 Q0 n6 Q2 n8 h.q.ha J0 J1 Q8 n5 n2 av hg hs hL hX wax0 wax1 y1
    ·exact FQ.g17 _k61 13 Q0 n6 Q2 J0 J1 Q8 n5 ut uv hg ie hs hL hX wax0 wax1 y1
   ·rcases nu with y1|y1
    ·exact FQ.g18 _k63 1 Q0 n6 Q2 n8 h.q.ha J0 J1 Q8 n5 n2 av hg hs wax0 wax1 wax2 wax3 y1
    ·exact FQ.g17 _k61 14 Q0 n6 Q2 J0 J1 Q8 n5 ut uv hg ie hs wax0 wax1 wax2 wax3 y1
   ·rcases nu with y1|y1
    ·exact FQ.g18 _k63 2 Q0 n6 Q2 n8 h.q.ha J0 J1 Q8 n5 n2 av hg hs wax0 wax1 wax2 wax3 y1
    ·exact FQ.g17 _k61 15 Q0 n6 Q2 J0 J1 Q8 n5 ut uv hg ie hs wax0 wax1 wax2 wax3 y1
   ·exact FQ.g16 _k60 17 Q0 n6 Q2 h.q.hs J0 J1 Q8 n5 n2 ur hs rv m0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with y1|y1
   ·exact FQ.g18 _k63 3 n6 Q2 n8 h.q.ha J0 J1 Q8 n5 n2 av cm hs hL hX lmu m0 y y1
   ·exact FQ.g17 _k61 16 n6 Q2 J0 J1 Q8 n5 n2 ur cm ie hs rv lmu xmu m0 y y1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n2:=h.pay.pole.1;have n4:=h.pay.floor;have n5:=h.pay.pos;have n6:=h.q.he.1;have n7:=h.q.he.2;have n8:=h.q.hv.1;have n9:=h.q.hv.2;have Q0:=h.q.hc;have Q1:=h.q.hL;have Q2:=h.q.hi;have Q4:=h.q.ha;have Q5:=h.q.hX;have Q8:=h.cz;have Q9:=h.bi;have J0:=h.b0;have J1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m0|⟨m0,x1⟩|⟨m0,x1⟩|⟨m0,x1⟩
  ·specialize one m0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k47 0 n8 n9 Q4 J0 J1 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k47 1 n8 n9 Q4 J0 J1 hg hw high.eq wax0)
   ·exact FQ.g17 _k61 17 Q0 Q5 n8 Q4 J0 J1 Q8 n5 n2 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with y1|y1
    ·rcases step53 r (28) with y0|y0
     ·exact False.elim (FQ.f8 _k47 2 n8 n9 Q4 J0 J1 hg high.eq wax0 y0)
     ·rcases h.uCases with y3|⟨y3,m3,x3,m9,u5⟩
      ·exact FQ.g18 _k63 4 Q0 Q1 Q5 Q2 J0 Q8 n5 n2 yn ya hg la high.eq wax0 wax1 y1 y0 y3
      ·exact False.elim (FQ.f9 _k48 5 n7 n8 n9 J0 J1 hg high.eq wax0 y1 x3)
    ·rcases h.uCases with y0|⟨y0,m1,m6,m4,x8⟩
     ·exact FQ.g16 _k60 18 Q0 Q1 Q5 n6 Q2 J0 J1 Q8 n5 n2 ie m0 wax0 wax1 y1 y0
     ·rcases step53 r (30) with y3|y3
      ·exact False.elim (FQ.f9 _k48 0 n8 J0 J1 hg ie high.eq wax0 y1 m6 y3)
      ·exact FQ.g16 _k60 19 Q0 Q1 Q5 n6 Q2 J0 J1 Q8 n5 uv m0 wax0 wax1 y0 m1 y3
   ·exact FQ.g17 _k61 18 Q0 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av hg high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (22) with y1|y1
    ·rcases splitGap53 h.q.hp (by decide) (10) with y0|y0
     ·exact False.elim (FQ.f9 _k48 1 n7 n8 n9 Q4 J0 J1 hg high.eq wax0 y0)
     ·exact False.elim (FQ.f9 _k48 2 n8 Q4 J0 J1 hg ie high.eq wax0 y1 y0)
    ·rcases h.uCases with y0|⟨y0,m1,m6,m4,x8⟩
     ·rcases h.vCases with y3|⟨y3,m3,x3,m9,u5,u4⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with y5|y5
       ·exact FQ.g17 _k61 19 Q0 Q1 Q2 J0 Q8 n5 n2 hg la high.eq wax0 wax1 wax2 y1 y0 y3 y5
       ·exact FQ.g16 _k60 20 Q0 Q1 n6 Q2 J0 J1 Q8 n5 n2 m0 wax0 wax1 wax2 y0 y3 y5
      ·exact FQ.g17 _k61 20 Q0 Q1 Q2 J0 J1 Q8 n5 n2 hg ie high.eq wax0 wax1 wax2 y0 y3 m3
     ·rcases step53 k (21) with y3|y3
      ·exact FQ.g17 _k61 21 Q0 Q1 n8 J0 J1 Q8 n5 um hg ie high.eq wax0 wax1 wax2 m1 m6 y3
      ·exact FQ.g17 _k61 22 Q0 Q1 n6 Q2 Q9 Q8 n5 uv hg high.eq wax0 wax1 wax2 y0 m1 m6 y3
   ·rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
    ·rcases h.cash67 with y0|⟨y0,m1⟩
     ·exact False.elim (FQ.f1 _k41 0 y1 y0)
     ·rcases splitGap53 h.q.hp (by decide) (10) with y3|y3
      ·exact FQ.g17 _k61 23 Q0 Q5 n7 n8 Q9 Q8 n5 un av hg lm high.w2 wax0 wax1 wax2 m1 y3
      ·rcases h.vCases with y5|⟨y5,m7,x4,u2,u6,u9⟩
       ·rcases h.uCases with y8|⟨y8,x2,x9,u3,k0⟩
        ·rcases splitGap53 h.modT (by decide) (10) with m2|m2
         ·rcases step53 p (18) with x0|x0
          ·rcases step53 a (1) with x6|x6
           ·exact False.elim (FQ.f10 _k49 0 n6 Q2 un high.eq m0 wax0 m1 y3 m2 x0 x6)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u0|u0
            ·exact False.elim (FQ.f2 _k42 0 ay x6 u0)
            ·rcases step53 k (26) with k3|k3
             ·exact False.elim (FQ.f11 _k50 0 n8 un ie lm high.eq high.w5 m0 wax0 m1 m2 x0 k3)
             ·exact FQ.g17 _k61 24 Q0 Q5 n6 Q2 Q9 Q8 high.eq m0 wax0 wax1 wax2 m1 y5 y8 m2 x0 k3
          ·rcases step53 k (26) with x6|x6
           ·exact FQ.g17 _k61 25 Q0 Q5 n8 Q9 Q8 ie high.eq high.w5 m0 wax0 wax1 wax2 m1 y3 y8 m2 x6
           ·exact FQ.g17 _k61 26 Q0 Q5 n6 Q2 Q9 Q8 high.eq m0 wax0 wax1 wax2 m1 y3 y5 y8 m2 x6
         ·rcases step53 k (26) with x0|x0
          ·exact FQ.g17 _k61 27 Q0 Q5 n8 Q9 Q8 n5 ie high.eq high.w5 m0 wax0 wax1 wax2 m1 y3 y8 x0
          ·rcases step53 T (46) with x6|x6
           ·rcases splitGap53 h.modT (by decide) (11) with u0|u0
            ·exact FQ.g17 _k61 28 Q0 Q5 n6 Q2 Q9 Q8 high.eq m0 wax0 wax1 wax2 m1 y3 y5 y8 x0 u0
            ·exact False.elim (FQ.f2 _k42 1 un x6 u0)
           ·rcases splitGap53 h.modT (by decide) (11) with u0|u0
            ·exact False.elim (FQ.f2 _k42 2 y8 x6 u0)
            ·exact FQ.g17 _k61 29 Q0 Q5 n6 Q2 Q9 Q8 n4 high.eq m0 wax0 wax1 wax2 y3 y5 y8 x0 u0
        ·rcases splitGap53 h.q.hp (by decide) (11) with m2|m2
         ·exact FQ.g17 _k61 30 Q0 Q5 Q9 Q8 n5 um ie lm high.eq m0 wax0 wax1 wax2 m1 y5 x9 m2
         ·exact FQ.g17 _k61 31 Q0 Q5 n6 Q2 Q9 Q8 n4 um high.eq high.w5 m0 wax0 wax1 wax2 m1 y5 m2
       ·exact False.elim (FQ.f1 _k41 0 y1 u6)
    ·rcases splitGap53 h.q.hp (by decide) (10) with y0|y0
     ·exact FQ.g17 _k62 0 Q0 Q5 n7 n8 Q4 Q9 Q8 ut high.eq high.w2 m0 wax0 wax1 wax2 y1 m8 y0
     ·rcases h.vCases with y3|⟨y3,m3,x3,m9,u5,u4⟩
      ·rcases step53 p (79) with y5|y5
       ·exact FQ.g17 _k62 1 Q0 Q5 Q9 Q8 ut ie high.eq m0 wax0 wax1 wax2 y1 y9 m8 y0 y3 y5
       ·exact FQ.g17 _k62 2 Q0 Q5 n6 Q2 Q9 Q8 ut high.eq m0 wax0 wax1 wax2 y1 y9 y0 y3 y5
      ·exact FQ.g17 _k62 3 Q0 Q5 Q2 Q9 Q8 n2 ie high.eq m0 wax0 wax1 wax2 m8 y0 y3 m3 u4
    ·rcases h.vCases with y0|⟨y0,m1,m6,m4,x8,u8⟩
     ·exact FQ.g17 _k62 4 Q0 Q5 Q2 Q4 Q9 Q8 ut lm high.eq m0 wax0 wax1 wax2 y1 y9 m8 y0
     ·exact False.elim (FQ.f6 _k45 1 n7 Q2 high.w2 m5 y0 m1)
    ·exact FQ.g17 _k62 5 Q0 Q5 n6 Q2 Q9 Q8 ut ie lm high.eq m0 wax0 wax1 wax2 y1 y9 m8
    ·exact FQ.g17 _k62 5 Q0 Q5 n6 Q2 Q9 Q8 ut ie lm high.eq m0 wax0 wax1 wax2 y1 y9 m8
   ·rcases se m0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
     ·rcases h.cash67 with y0|⟨y0,m1⟩
      ·exact False.elim (FQ.f1 _k41 0 y1 y0)
      ·exact FQ.g17 _k62 6 Q0 Q1 Q5 n6 Q2 Q9 Q8 n4 av ie lm high.eq high.w2 m0 wax0 y7 m1
     ·exact FQ.g17 _k62 7 Q0 Q1 Q5 n6 Q2 n8 Q9 Q8 ut high.eq high.w2 m0 wax0 y7 y1 y9 m8
     ·exact FQ.g17 _k62 8 Q0 Q1 Q5 Q2 Q9 Q8 ut ie lm high.w2 high.w5 m0 wax0 y7 y1 y9 m8
     ·exact FQ.g17 _k62 9 Q0 Q1 Q5 n6 Q2 Q9 Q8 ut ie lm high.eq m0 wax0 y7 y1 y9 m8
     ·exact FQ.g17 _k62 9 Q0 Q1 Q5 n6 Q2 Q9 Q8 ut ie lm high.eq m0 wax0 y7 y1 y9 m8
    ·rcases h.mains60 high with ⟨y1,y9⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8⟩|⟨y1,y9,m5,m8,x7⟩|⟨y1,y9,m5,m8,x7⟩
     ·exact FQ.g17 _k62 10 Q0 Q1 Q5 n6 Q2 Q9 Q8 n4 av ie lm high.eq high.w2 m0 wax1 ge8 y9
     ·exact FQ.g17 _k62 11 Q0 Q1 Q5 n6 Q2 n8 Q9 Q8 ut high.eq high.w2 m0 wax1 ge8 y1 y9 m8
     ·exact FQ.g17 _k62 12 Q0 Q1 Q5 Q2 Q9 Q8 ut ie lm high.w2 high.w5 m0 wax1 ge8 y1 y9 m8
     ·exact FQ.g17 _k62 13 Q0 Q1 Q5 n6 Q2 Q9 Q8 ut ie lm high.eq m0 wax1 ge8 y1 y9 m8
     ·exact FQ.g17 _k62 13 Q0 Q1 Q5 n6 Q2 Q9 Q8 ut ie lm high.eq m0 wax1 ge8 y1 y9 m8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m0 with y1|⟨y1,y9⟩|y1
   ·exact FQ.g17 _k62 14 Q1 Q5 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av high.eq m0 x1 y y1
   ·exact FQ.g17 _k62 15 Q5 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av high.eq m0 x1 y y1 y9
   ·rcases h.mains60 high with ⟨y0,m1⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4⟩|⟨y0,m1,m6,m4,x8⟩|⟨y0,m1,m6,m4,x8⟩
    ·rcases h.cash67 with y3|⟨y3,m3⟩
     ·exact False.elim (FQ.f1 _k41 0 y0 y3)
     ·rcases splitGap53 h.q.hp (by decide) (21) with y5|y5
      ·exact FQ.g17 _k62 16 Q1 Q5 Q2 Q9 Q8 n5 un av lm high.eq high.w2 m0 x1 y y1 m3 y5
      ·rcases h.vCases with y8|⟨y8,x2,x9,u3,k0,k2⟩
       ·rcases h.uCases with m2|⟨m2,u1,k4,k7,k8⟩
        ·exact FQ.g17 _k62 17 Q1 Q5 n6 Q2 Q9 Q8 n5 lm high.eq m0 x1 y y1 m3 y5 y8 m2
        ·rcases step53 T (18) with x0|x0
         ·exact FQ.g17 _k62 18 Q1 Q5 n6 Q2 Q9 Q8 um lm high.eq m0 x1 y y1 m3 y8 k4 x0
         ·rcases step53 k (45) with x6|x6
          ·exact FQ.g17 _k62 19 Q1 Q5 n8 Q9 Q8 n5 um ie high.eq high.w5 m0 x1 y y1 m3 y5 x6
          ·exact FQ.g17 _k62 20 Q1 Q5 n6 Q2 Q9 Q8 n5 um lm high.eq m0 x1 y m3 y8 k4 x6
       ·exact False.elim (FQ.f1 _k41 0 y0 k0)
    ·rcases splitGap53 h.q.hp (by decide) (21) with y3|y3
     ·exact FQ.g17 _k62 21 Q1 Q5 n8 Q4 Q9 Q8 ut lm high.eq high.w2 m0 x1 y y1 y0 m4 y3
     ·exact FQ.g17 _k62 22 Q1 Q5 Q2 Q9 Q8 ut ie high.eq m0 x1 y y1 y0 m1 m6 m4 y3
    ·rcases h.vCases with y3|⟨y3,m3,x3,m9,u5,u4⟩
     ·exact FQ.g17 _k62 23 Q1 Q5 Q2 Q4 Q9 Q8 ut lm high.eq m0 x1 y y1 y0 m1 m4 y3
     ·exact False.elim (FQ.f6 _k45 1 n7 Q2 high.w2 m6 y3 m3)
    ·exact FQ.g17 _k62 24 Q1 Q5 n6 Q2 Q9 Q8 ut ie lm high.eq m0 x1 y y1 y0 m1 m4
    ·exact FQ.g17 _k62 24 Q1 Q5 n6 Q2 Q9 Q8 ut ie lm high.eq m0 x1 y y1 y0 m1 m4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m0 with y1|⟨y1,y9,m5⟩|y1
   ·exact FQ.g17 _k62 25 Q1 Q5 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av high.eq m0 x1 y y1
   ·exact FQ.g17 _k62 26 n6 Q2 J0 J1 Q8 n5 n2 un av lm high.w2 m0 x1 y y1 y9 m5
   ·exact FQ.g17 _k62 27 Q1 Q5 n6 Q2 Q9 Q8 n4 ut av ie lm high.eq high.w2 m0 x1 y y1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k62 28 Q1 Q5 n6 Q2 n8 Q4 J0 J1 Q8 n5 n2 av cm high.eq high.w2 x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end

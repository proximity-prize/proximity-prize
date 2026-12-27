import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.ZeroJoin73
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F559_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def lL:=a (a v3 v8) (m 2 v6)
def lM:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)
def lN:=m 4 (a (s v3 v4) v7)
def lO:=a (a (a (s (s (m 2 v12) lM) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v8)
def lP:=a (s (s v7 v4) v8) (m 2 v6)
def lQ:=a (a (a (a (a (a (a (a (m 7123476584 (s v0 v1)) (m 3000 v1)) (m (-13146019058) v2)) (m 2847962015 v3)) (m 3891389789 (s v4 v5))) (m (-2049548759) v6)) (m (-2042700728) (s v7 v5))) (m 104939785 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 342562175 v11)
def lR:=a (s (s v1 v4) v3) (m 2 v0)
def lS:=s (s (s lM (m 42 v0)) (k 16)) (m 15 v8)
def lT:=a (s (s v7 (m 2 v4)) v8) (m 3 v6)
def lU:=m 20 (a (s (a (a (s (m (-4) v8) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def lV:=s (a (m 3 v6) v2) (m 2 v0)
def lW:=a (a (a (s (s (m 2 v12) lM) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v8)
def lX:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def lY:=m 20 (a (s (a (s (m 3 v4) (m 2 v8)) (m 2 (s z1 v6))) v6) z1)
def lZ:=s (m 3 v4) (m 2 v13)
def o0:=s (s (s (a lM (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v8)
def o1:=m 2 (a (n z1) z1)
def o2:=m 4 (a (k 64) z1)
def o3:=s (s v4 v13) v6
def o4:=s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)
def o5:=m 2 v12
def o6:=m 4 (a (s v4 v8) v5)
def o7:=a z0 z1
def o8:=m 2 v18
def gk:=L (k 2) v0
def gl:=L v0 z0
def bQ:=L v0 z1
def iA:=L (k 2) v1
def jU:=L (s v1 v0) (m 2 z0)
def l4:=L (a (s v0 (m 2 v1)) z1) v2
def lf:=L v2 (s v0 (m 2 v1))
def lm:=E v1 (m 3 v2)
def ly:=L o1 (s (s (m 3 v3) (m 2 v1)) v0)
def lG:=L (s (s v3 v1) v0) (m 2 (n (k 137)))
def hc:=L v2 (m 16 (k 17))
def hj:=L v1 v2
def hu:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def hC:=L v3 z0
def hD:=L o7 v1
def dE:=L z0 v0
def hE:=L (a (a v1 v2) v0) z1
def hF:=L z0 (a (a v3 v4) v2)
def hG:=L (s (a v3 v4) v1) (m 2 (n z1))
def gv:=L (k 128) v0
def cL:=L v0 v1
def dr:=E (m 4 (a (s v2 v3) v4)) (m 2 v0)
def ds:=L (a (m 2 v1) v5) (a v4 v3)
def d6:=E v5 z1
def dt:=L (k 4) (s (m 2 v2) v4)
def i2:=L v3 (k 129)
def i6:=L (m 16 (a (k 8) z1)) v0
def ic:=L v3 (k 145)
def im:=L (m 16 (a (k 9) z1)) v0
def iv:=L v3 (k 161)
def iB:=L (m 16 (a (k 10) z1)) v0
def iL:=L v3 (k 177)
def iU:=L (m 16 (a (k 11) z1)) v0
def j1:=L v3 (k 193)
def jb:=L (m 16 (a (k 12) z1)) v0
def jl:=L v3 (k 209)
def jw:=L (m 16 (a (k 13) z1)) v0
def jH:=L v3 (k 225)
def jQ:=L (m 16 (a (k 14) z1)) v0
def jS:=L v3 (k 241)
def jV:=L (m 16 (a (k 15) z1)) v0
def jW:=L v3 (k 257)
def jX:=L (a v2 z1) v3
def jY:=E v3 (s (a (m 2 v1) v4) v2)
def jZ:=E (m 4 (a (s v5 v2) v3)) (m 2 v0)
def h6:=E v4 z1
def l0:=L (k 4) (s (m 2 v5) v3)
def l1:=E v0 (s (a (m 2 v1) v2) v3)
def l2:=E v1 v4
def l3:=L (a (s (s v0 (m 2 v3)) v2) (m 3 v5)) (m 2 (n (k 25)))
def l5:=L (m 4 (a (k 13) z1)) (a (s (s v0 v3) v2) (m 2 v5))
def l6:=L v4 (m 16 (k 8))
def l7:=E v2 (s (a (m 2 v1) v3) v4)
def l8:=L (m 2 (a (n (k 25)) z1)) (a (s (s v2 (m 2 v4)) v3) (m 3 v5))
def l9:=L (m 2 (a (n (k 14)) z1)) (s (s v4 v1) v5)
def dQ:=L z0 v1
def la:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def lb:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def lc:=E v2 (s (a (m 2 v3) v1) v4)
def ld:=E v3 (m 3 v5)
def lg:=L z0 (s (a (s (m 2 v4) v2) v0) v1)
def lh:=L o2 (a (s (s v2 v4) v1) (m 2 v0))
def h7:=L v5 (m 16 (k 8))
def du:=E v1 (s (a (m 2 v2) v3) v4)
def dv:=E v2 (m 3 v5)
def li:=L o2 lR
def dw:=L o1 (s (s (m 3 v4) (m 2 v2)) v0)
def lj:=L (m 4 (a (k 72) z1)) lR
def lk:=L v5 (m 16 (k 9))
def ll:=L (m 4 (a (k 80) z1)) lR
def ln:=L v5 (m 16 (k 10))
def lo:=L (m 4 (a (k 88) z1)) lR
def lp:=L v5 (m 16 (k 11))
def lq:=L (m 4 (a (k 96) z1)) lR
def lr:=L v5 (m 16 (k 12))
def ls:=L (m 4 (a (k 104) z1)) lR
def lu:=L v5 (m 16 (k 13))
def lv:=L (m 4 (a (k 112) z1)) lR
def lw:=L v5 (m 16 (k 14))
def lx:=L (m 4 (a (k 120) z1)) lR
def lz:=L v5 (m 16 (k 15))
def lA:=L (m 4 (a (k 128) z1)) lR
def lB:=L v5 (m 16 (k 16))
def fk:=L (a v2 v1) z1
def lC:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v2)) v0)
def lD:=L (k 3) v5
def lE:=L (s (s (m 3 v3) (m 2 v4)) v0) (m 2 z1)
def eu:=L z0 v3
def lF:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def gc:=L (k 128) v6
def lH:=L (s (m 2 v5) (m 2 v2)) v7
def lI:=L v5 (a v8 v2)
def lJ:=E o6 v6
def lK:=L (a (a (s (m 8 v4) (m 4 v5)) v7) v0) (s (a (k 34) (m 31 v2)) z1)
def fl:=L (a v1 v0) z1
def t:=L z0 v2
def h8:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def h9:=L v6 v7
def ha:=L (a v8 z1) v5
def hb:=E v5 (s (a (m 2 v7) v2) v8)
def hd:=E o6 (m 0 v6)
def he:=E o6 (m 1 v6)
def gm:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def gn:=L v5 v6
def hf:=L (a v7 z1) v4
def hg:=E v4 (s (a (m 2 v6) v8) v7)
def hh:=E (m 4 (a (s v3 v7) v4)) (m 2 v5)
def f9:=L (k 3) v8
def bw:=L z0 v4
def hi:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def hk:=L (k 128) v7
def hl:=L v7 v8
def hm:=E v6 (s (a (m 2 v8) v3) v9)
def hn:=E (m 4 (a (s v5 v9) v6)) (m 2 v7)
def ho:=L (m 2 (a (n (k 62)) z1)) (a (s (s v6 (m 2 v9)) v3) (m 3 v0))
def hp:=L (a v1 v0) v7
def hq:=L (a v7 v2) (a (a (s (s (a (s (m 2 v3) v4) (m 3 v1)) (m 4 v0)) v2) v8) v1)
def hr:=L (a v9 z1) v4
def hs:=E v4 (s (a (m 2 v6) v8) v9)
def ht:=E (m 4 (a (s v3 v9) v4)) (m 2 v5)
def hv:=L o7 v2
def hw:=L (a v0 v4) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v2)) (m 4 v1)) v4) v3) v2)
def hx:=E v6 (s (a (m 2 v7) v3) v8)
def hy:=E v7 (m 3 v9)
def hz:=E (m 4 (a (s v5 v8) v6)) (m 16 v9)
def hA:=L (s (s (m 3 v8) (m 2 v7)) v0) (m 2 (n z1))
def hB:=L o7 v4
def A:=T (a (a (a (a (a (a lQ (m 52469897 v12)) (m 200 v10)) (m 10 v13)) (m 66662932 v14)) (m 120275414 v15)) (m 199527900 v16)) z0
def j:=L z0 v11
def b8:=L z0 v6
def e:=L (a v0 v2) z1
def b:=L v1 v0
def h:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def N:=L z0 v13
def d:=L z0 v12
def bb:=L (a v2 (m 3 v5)) v8
def w:=L v8 (a z1 (s v8 v9))
def bh:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bu:=E (a (s v3 v4) v7) z0
def c:=L z0 v14
def i:=L z0 v15
def cm:=L z0 v16
def U:=L (k 2) v10
def go:=L (s v10 (m 2 v5)) (m 4 z0)
def br:=L z0 v5
def f:=L z0 (s v8 v9)
def fa:=L (m 4 o7) (s v10 (m 2 v5))
def fb:=L v3 (n z1)
def bG:=L (a (a v6 v0) v2) z1
def b2:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def fc:=L (a (n z1) z1) v3
def b3:=L v2 z0
def B:=L (m 2 v5) v10
def b9:=L v10 z0
def g0:=L v6 z0
def dq:=L v6 v4
def g1:=L o7 v6
def r:=L z0 v10
def g2:=L v3 (s v8 (m 2 v7))
def bo:=E v2 z1
def bx:=E v8 z1
def l:=L v5 z0
def gp:=E v6 z0
def gq:=L (k 2) v4
def dF:=L (a (s v8 (m 2 v7)) z1) v3
def d4:=L (a v4 (m 2 v7)) (m 2 v8)
def dM:=L (s lS (m 10 (a (s (s (m 7 v8) (m 12 v7)) (m 4 v4)) (k 3)))) o5
def dN:=L (s lS (m 20 (a (s (s (m 3 v8) (m 5 v7)) (m 2 v4)) z1))) o5
def J:=L (k 128) v17
def cw:=L v17 v13
def cx:=L (m 0 v17) v16
def b5:=L (n v17) v14
def ba:=L (m (-2) v17) v15
def gr:=L (s (m 2 v7) (m 2 v0)) v8
def cE:=L v7 (a v4 v0)
def bd:=E lN v17
def bf:=L (m (-3) v17) v16
def fd:=L (s (a (a (s lM (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v12
def d5:=L v8 (a (a (m 2 v4) v0) z1)
def cF:=L (a v2 v5) z1
def hH:=L (s (a (s lM (m 40 v4)) (m 10 v8)) (k 2)) (m 3 (a (a v12 (k 34)) (m 31 v0)))
def hI:=L (s lS (m 20 (s (a (k 3) v2) (m 2 v0)))) o5
def dG:=L v8 z1
def g3:=L z0 (a lO (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def g4:=L z0 (a lO (m 20 (s (a (a v8 (m 3 (s z1 v6))) v6) (m 4 v7))))
def gs:=L z0 (a lO lY)
def g5:=L z0 (a (m 6 lO) (m 20 (a (a (s (a (a (s (n v8) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def gu:=L z0 (a (m 12 lO) lU)
def g6:=L (s lS (m 20 (s (a v8 (k 3)) (m 4 v7)))) o5
def hJ:=L (s lS (m 20 (a (s (m 3 v4) (m 2 v8)) (k 3)))) o5
def gw:=L z0 (a lW lY)
def gx:=L z0 (a (m 12 lW) lU)
def dO:=L (a (a o4 v8) v6) v12
def gy:=L (s (m 5 o4) (m 40 v4)) (m 3 (a (a v12 (m 8 v10)) (m 4 v5)))
def hK:=L (m 2 v17) lN
def hL:=L (m (-6) v17) v16
def el:=L v5 (a v3 v0)
def g7:=L (m 2 v2) (a v3 v0)
def gz:=L z0 (a (a v3 v7) v0)
def gA:=E lN (n v17)
def hM:=L (n v17) v15
def hN:=L (m (-2) v17) v16
def hO:=L lN (m (-2) v17)
def hP:=L (a (m (-6) v17) (m 1 lN)) v16
def hQ:=L o1 (s (a v3 v7) v6)
def g:=T (a (a (a (a (a (a (a (a lQ (m 120 v6)) (m 52469897 v12)) (m 200 v10)) (m (-1820930699) v13)) (m 10 v14)) (m 66662932 v15)) (m 120275414 v16)) (m 199527900 v17)) z0
def bv:=L (n v18) v15
def M:=L (m (-2) v18) v16
def q:=L v6 z1
def hR:=L (n v0) v3
def I:=L (k 128) v18
def bq:=L v18 v13
def gB:=L (a (m (-6) v18) (m 1 lN)) v17
def g8:=L (s (m 2 v13) v0) v4
def be:=L z0 v8
def hS:=L lN z0
def bH:=L (a (m 2 v13) v8) (a v7 v4)
def dH:=L v5 z1
def gC:=L lN v18
def b6:=L (m (-6) v18) v17
def bs:=E lN o8
def D:=L (s v13 v18) v11
def hT:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def gD:=L v13 v4
def gE:=L (a v18 v6) v4
def gF:=L v7 v4
def hU:=L (a (k 129) z1) v4
def em:=L v18 (m 16 (k 8))
def bI:=E v13 v18
def e3:=E v13 o8
def e4:=E v11 v13
def z:=E v13 (m 3 v18)
def bJ:=L (m 2 v13) (m 3 v11)
def g9:=L (m 4 v18) v13
def fe:=L (m 4 v18) v11
def hV:=L (a (k 145) z1) v4
def ga:=L v18 (m 16 (k 9))
def cM:=L (m 16 (a (k 8) z1)) v18
def hW:=L (a (k 161) z1) v4
def gG:=L v18 (m 16 (k 10))
def e5:=L (m 16 (a (k 9) z1)) v18
def hX:=L (a (k 177) z1) v4
def gH:=L v18 (m 16 (k 11))
def hY:=L (a (k 193) z1) v4
def gI:=L v18 (m 16 (k 12))
def hZ:=L (a (k 209) z1) v4
def gJ:=L v18 (m 16 (k 13))
def i0:=L (a (k 225) z1) v4
def gK:=L v18 (m 16 (k 14))
def i1:=L (a (k 241) z1) v4
def gL:=L v18 (m 16 (k 15))
def i3:=L (a (k 257) z1) v4
def gM:=L v18 (m 16 (k 16))
def gb:=L (m 16 (a (k 16) z1)) v18
def i4:=L (m 3 v18) lN
def bg:=L (a v0 v2) v6
def i5:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def en:=L (m 4 v18) v15
def eo:=L (m 3 v18) v16
def dP:=L (m 6 v18) v17
def cG:=E v3 (s v4 v7)
def i7:=L v7 z1
def i8:=L (a z1 z1) v7
def gN:=L (a v6 v5) (a v4 v0)
def i9:=L z1 v5
def ia:=L (m 2 o7) (s v4 v6)
def cp:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def o:=E v7 (s (a (m 2 v13) v8) v4)
def ff:=L v1 z0
def ib:=L lT (m 2 (n (k 62)))
def ie:=E lN (m 3 v18)
def ig:=L (m (-3) v18) v17
def dI:=E lN (m 4 v18)
def y:=L (n v18) v16
def x:=L (m (-2) v18) v17
def ih:=L lT (m 2 (n (k 25)))
def ii:=L lP (m 4 (k 13))
def ij:=L lT (m 2 (n (k 28)))
def ik:=L lL (m 4 (k 22))
def il:=L (m 4 (a (k 22) z1)) lL
def io:=L (m 2 (a (n (k 28)) z1)) lT
def ip:=L (m 2 (a (n (k 25)) z1)) lT
def iq:=L o3 (m 2 (n (k 14)))
def fg:=E lN (m 5 v18)
def ep:=L (m 0 v18) v17
def ir:=L o3 (m 2 (n (k 20)))
def it:=L (m 2 (a (n (k 20)) z1)) o3
def d7:=G (m 2 lZ) (a (m 3 (s v8 v0)) v6)
def b7:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def iu:=E lN (m 6 v18)
def iw:=L (m 5 v7) (a (a (s (a (m 4 v13) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def e6:=L (m 7 v18) lN
def cy:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def fh:=L lV lX
def gO:=L (s o0 (m 20 lX)) o5
def ix:=L v12 (k 1013)
def iy:=L (a (k 1013) z1) v12
def gP:=L (k 2) lV
def iz:=L (s o0 (m 20 lV)) o5
def gQ:=L lX z0
def iC:=L lV z1
def iD:=L (s (s (a lM (m 35 v6)) (k 25)) (m 21 v0)) v12
def iE:=L (m 8 v18) lN
def iF:=L lN (m 9 v18)
def iG:=E lN (m 10 v18)
def iH:=L (m 11 v18) lN
def iI:=L lN (m 15 v18)
def iJ:=L lL (m 4 (k 64))
def b4:=E lN (m 16 v18)
def iK:=L o2 lL
def iM:=L lL (m 4 (k 72))
def iN:=L (m 4 (a (k 72) z1)) lL
def iO:=L lL (m 4 (k 80))
def iP:=L (m 4 (a (k 80) z1)) lL
def gR:=L (m 16 (a (k 10) z1)) v18
def iQ:=L lL (m 4 (k 88))
def iR:=L (m 4 (a (k 88) z1)) lL
def gS:=L (m 16 (a (k 11) z1)) v18
def iS:=L lL (m 4 (k 96))
def iT:=L (m 4 (a (k 96) z1)) lL
def gT:=L (m 16 (a (k 12) z1)) v18
def iV:=L lL (m 4 (k 104))
def iW:=L (m 4 (a (k 104) z1)) lL
def gU:=L (m 16 (a (k 13) z1)) v18
def iX:=L lL (m 4 (k 112))
def iY:=L (m 4 (a (k 112) z1)) lL
def gV:=L (m 16 (a (k 14) z1)) v18
def iZ:=L lL (m 4 (k 120))
def j0:=L (m 4 (a (k 120) z1)) lL
def gW:=L (m 16 (a (k 15) z1)) v18
def j2:=L lL (m 4 (k 128))
def j3:=L (m 4 (a (k 128) z1)) lL
def j4:=L lL (m 4 (k 136))
def j5:=L (m 4 (a (k 136) z1)) lL
def j6:=L v18 (m 16 (k 17))
def gX:=L (m 16 (a (k 17) z1)) v18
def j7:=L lL (m 4 (k 144))
def j8:=L (m 4 (a (k 144) z1)) lL
def j9:=L v18 (m 16 (k 18))
def ja:=L (m 16 (a (k 18) z1)) v18
def jc:=L lL (m 4 (k 152))
def er:=L (a (s lM (m 18 v10)) (m 10 v5)) v12
def jd:=L (m 4 (a (k 152) z1)) lL
def je:=L v18 (m 16 (k 19))
def jf:=L (m 16 (a (k 19) z1)) v18
def jg:=L lL (m 4 (k 160))
def jh:=L (m 4 (a (k 160) z1)) lL
def ji:=L v18 (m 16 (k 20))
def jj:=L (m 16 (a (k 20) z1)) v18
def jk:=L lL (m 4 (k 168))
def jm:=L (m 4 (a (k 168) z1)) lL
def jn:=L v18 (m 16 (k 21))
def jo:=L (m 16 (a (k 21) z1)) v18
def jp:=L lL (m 4 (k 176))
def jq:=L (m 4 (a (k 176) z1)) lL
def jr:=L v18 (m 16 (k 22))
def js:=L (m 16 (a (k 22) z1)) v18
def jt:=L lL (m 4 (k 184))
def ju:=L (m 4 (a (k 184) z1)) lL
def jv:=L v18 (m 16 (k 23))
def jx:=L (m 16 (a (k 23) z1)) v18
def jy:=L lL (m 4 (k 192))
def jz:=L (m 4 (a (k 192) z1)) lL
def jA:=L lP (m 4 (k 64))
def jB:=L (s lZ v6) (m 2 (n z1))
def jC:=L lP (m 4 (k 72))
def jD:=L lP (m 4 (k 80))
def jE:=L lP (m 4 (k 88))
def jF:=L lP (m 4 (k 96))
def jG:=L lP (m 4 (k 104))
def jI:=L lP (m 4 (k 112))
def jJ:=L lP (m 4 (k 120))
def jK:=L lP (m 4 (k 128))
def jL:=L o1 (s lZ v6)
def jM:=L (m 2 (a (n (k 137)) z1)) o3
def jN:=L o2 lP
def jO:=L (m 2 (a z1 z1)) (s lZ v6)
def jP:=L (m 17 v18) lN
def es:=L (s v19 v18) v15
def gY:=L v19 v18
def gZ:=L (m (-4) v18) v17
def fi:=L (m 4 (s (s (a v8 (m 2 v13)) v7) v4)) v19
def et:=L (s v19 o8) v16
def fj:=L (s (m 4 v13) (m 2 (a v4 v0))) v19
def h0:=L v19 o8
def h1:=L o8 v15
def h2:=L (m 1 v18) v17
def h3:=L v19 (m 3 v18)
def jR:=L v18 v16
def h4:=L o8 v13
def h5:=L (a (m (-2) v18) (m 2 v19)) v17
def jT:=L (m 2 v2) v4
def V:Int:=1370248700
def W:Int:=266651728
def b0:Int:=481101656
def b1:Int:=798111600
def bc:Int:=1259277420
def bi:Int:=120
def bj:Int:=1443304968
def bk:Int:=2394334800
def bl:Int:=4110746100
def bm:Int:=799955184
def bn:Int:=419759140
def bp:Int:=104939794
def bt:Int:=839519080
def bz:Int:=1049397940
def bA:Int:=1333258640
def bB:Int:=200
def bC:Int:=2098795700
def bD:Int:=2405508280
def bE:Int:=3990558000
def bF:Int:=629638764
def bK:Int:=209879588
def bL:Int:=28493894336
def bM:Int:=4197595400
def bN:=-41746919704
def bO:Int:=2518557240
def bP:Int:=6851243500
def bR:=-18994305793
def bS:=-27640031918
def bT:=-3897359955
def bU:Int:=103614399563
def bV:Int:=1396695300
def bW:Int:=14409980417
def bX:Int:=1469158390
def bY:Int:=20693815564
def bZ:Int:=2397935225
def ca:Int:=274170115
def cb:Int:=29170499524
def cc:Int:=367289279
def cd:Int:=38405264943
def ce:Int:=4122711365
def cf:Int:=466640524
def cg:Int:=57399570736
def ch:Int:=62463689413
def ci:Int:=734578495
def cj:Int:=76886842031
def ck:Int:=841927898
def cl:Int:=9020219019
def cn:Int:=41171372620
def co:Int:=8234274524
def cq:Int:=24702823572
def cr:Int:=85481683008
def cs:Int:=93040056376
def ct:Int:=314819355
def cu:Int:=41746919704
def cv:Int:=52469897
def cz:Int:=157409691
def cA:Int:=1599910368
def cB:Int:=2886609936
def cC:Int:=43845715404
def cD:Int:=4788669600
def cH:Int:=24594583668
def cI:Int:=2518554840
def cJ:Int:=2740497400
def cK:Int:=4890662743
def cN:=-2847959015
def cO:=-41327160564
def cP:=-44432979152
def cQ:Int:=1237439441
def cR:Int:=1259277528
def cS:Int:=13016548593
def cT:Int:=132677582352
def cU:Int:=136880598144
def cV:Int:=38285783664
def cW:Int:=40990972780
def cX:Int:=46520058188
def cY:Int:=47075225428
def cZ:Int:=49405647144
def d0:Int:=5037114480
def d1:Int:=76571495328
def d2:Int:=85789827408
def d3:Int:=87429789168
def d8:Int:=104939785
def d9:Int:=120275414
def da:Int:=16479758009
def db:Int:=17822259904
def dc:Int:=18042984
def dd:Int:=199527900
def de:Int:=2058568631
def df:Int:=209879770
def dg:Int:=28493888336
def dh:Int:=342562175
def di:Int:=401716156
def dj:Int:=4117137262
def dk:Int:=52584052232
def dl:Int:=66662932
def dm:Int:=8099170260
def dn:Int:=9580458408
def dp:Int:=95949413492
def dx:Int:=1027686525
def dy:Int:=1092848082
def dz:Int:=199988796
def dA:Int:=3277618182
def dB:Int:=360826242
def dC:Int:=598583700
def dD:Int:=8889326482
def dJ:=-16199907968
def dK:Int:=12351411786
def dL:Int:=629638710
def dR:Int:=1197167400
def dS:Int:=133325864
def dT:Int:=2055373050
def dU:Int:=209879570
def dV:Int:=240550828
def dW:Int:=399055800
def dX:Int:=399977592
def dY:Int:=629639310
def dZ:Int:=685124350
def e0:Int:=7123473584
def e1:Int:=721652484
def e2:Int:=9832854546
def e7:=-53926468928
def e8:=-8870211144
def e9:Int:=14246947168
def ea:Int:=1574096910
def eb:Int:=1638809091
def ec:Int:=22519388020
def ed:Int:=22635936576
def ee:Int:=26794980766
def ef:Int:=26963234464
def eg:Int:=2715807965
def eh:Int:=3148193820
def ei:Int:=45038740040
def ej:Int:=62962294988
def ek:Int:=8870211144
def ev:=-263504058604
def ew:=-389746087640
def ey:=-6851243500
def ez:Int:=11971674000
def eA:Int:=122972918340
def eB:Int:=125240759112
def eC:Int:=1254747026840
def eD:Int:=12592786200
def eE:Int:=13222410768
def eF:Int:=139560174564
def eG:Int:=1530436094296
def eH:Int:=1804398229364
def eI:Int:=18406435932
def eJ:Int:=1888916292
def eK:Int:=19562650972
def eL:Int:=20585686310
def eM:Int:=21598789968
def eN:Int:=2399865552
def eO:Int:=247533575136
def eP:Int:=279120169128
def eQ:Int:=287848240476
def eR:Int:=34000490340
def eS:Int:=36996714900
def eT:Int:=3777832260
def eU:Int:=3777835860
def eV:Int:=38969234136
def eW:Int:=3999775920
def eX:Int:=4329914904
def eY:Int:=442635757280
def eZ:Int:=503607211852
def f0:Int:=5218364963
def f1:Int:=629197877844
def f2:Int:=6296387100
def f3:Int:=64647039600
def f4:Int:=65919032036
def f5:Int:=7183004400
def f6:Int:=7216524840
def f7:Int:=881739352420
def f8:Int:=93999263431
def fm:=-11692079865
def fo:=-8543886045
def fp:Int:=10169447016
def fq:Int:=10276865250
def fr:Int:=10925393940
def fs:Int:=12332238300
def ft:Int:=130820820
def fu:Int:=13187044052
def fv:Int:=139560084564
def fw:Int:=14246944168
def fx:Int:=143924120238
def fy:Int:=154774304224
def fz:Int:=15655094889
def fA:Int:=15698532424
def fB:Int:=16199907968
def fC:Int:=17796634804
def fD:Int:=19435995120
def fE:Int:=1999887960
def fF:Int:=2049548759
def fG:Int:=256445049024
def fH:Int:=264807446804
def fI:Int:=27060657057
def fJ:Int:=27125301908
def fK:Int:=30821525764
def fL:Int:=3148193550
def fM:Int:=4099097518
def fN:Int:=42034693246
def fO:Int:=43956550028
def fP:Int:=44885548262
def fQ:Int:=54098199908
def fR:Int:=54121314114
def fS:Int:=5985837000
def fT:Int:=61486459170
def fU:Int:=6296393100
def fV:Int:=65127887728
def fW:Int:=69780087282
def fX:Int:=7555671720
def fY:Int:=822510345
def fZ:Int:=9781316486
def gd:=-125240759112
def gf:=-154928163284
def gg:=-48599723904
def gh:Int:=123514117860
def gi:Int:=168911073114
def gj:Int:=324400082058
@[reducible] def c0:List FQ.C:=[p [gk,gl] [1,1],p [gl,gk] [1,1]]
@[reducible] def c1:List FQ.C:=[p [bQ,iA,jU] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [l4,lf] [1,1]]
@[reducible] def c3:List FQ.C:=[p [bQ,lm,ly,lG,hc] [2,1,1,3,3],p [bQ,hj,hu,hC,hD] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [dE,hE,hF,hG] [1,1,1,1]]
@[reducible] def c5:List FQ.C:=[p [gv,cL,dr,ds,d6,dt,i2] [10,12,1,6,-6,2,10],p [cL,dr,ds,d6,dt,i6,ic] [12,1,6,-6,2,10,10],p [cL,dr,ds,d6,dt,im,iv] [12,1,6,-6,2,10,10],p [cL,dr,ds,d6,dt,iB,iL] [12,1,6,-6,2,10,10],p [cL,dr,ds,d6,dt,iU,j1] [12,1,6,-6,2,10,10],p [cL,dr,ds,d6,dt,jb,jl] [12,1,6,-6,2,10,10],p [cL,dr,ds,d6,dt,jw,jH] [12,1,6,-6,2,10,10],p [cL,dr,ds,d6,dt,jQ,jS] [12,1,6,-6,2,10,10],p [cL,dr,ds,d6,dt,jV,jW] [12,1,6,-6,2,10,10],p [cL,jX,jY,jZ,h6,l0] [2,5,-1,1,-1,2],p [l1,l2,l3,l5,l6] [1,2,2,3,2],p [gv,cL,l7,l8,l9] [1,1,1,1,3],p [bQ,dQ,la,lb,h6,d6] [2,1,1,1,-3,1],p [bQ,dQ,lc,ld,lg,lh,h7] [8,4,1,2,2,3,6],p [bQ,du,dv,li,dw,h7] [4,3,2,3,2,6],p [bQ,du,dv,dw,lj,lk] [4,3,2,2,3,6],p [bQ,du,dv,dw,ll,ln] [4,3,2,2,3,6],p [bQ,du,dv,dw,lo,lp] [4,3,2,2,3,6],p [bQ,du,dv,dw,lq,lr] [4,3,2,2,3,6],p [bQ,du,dv,dw,ls,lu] [4,3,2,2,3,6],p [bQ,du,dv,dw,lv,lw] [4,3,2,2,3,6],p [bQ,du,dv,dw,lx,lz] [4,3,2,2,3,6],p [bQ,du,dv,dw,lA,lB] [4,3,2,2,3,6],p [bQ,dQ,fk,lC,lD,lE] [1,3,3,1,3,2]]
@[reducible] def c6:List FQ.C:=[p [dE,dQ,fk,eu,lF,gc,lH,lI,lJ,lK] [1,51,43,2,2,1,1,4,-1,1],p [dE,fl,t,eu,h8,gc,h9,ha,hb,hd] [14,6,1,2,2,2,2,5,-1,1],p [dE,fl,t,eu,h8,gc,h9,ha,hb,he] [14,6,1,2,2,1,2,5,-1,1],p [dE,fl,t,gm,gn,hf,hg,hh,f9] [14,6,2,2,2,5,-1,1,1]]
@[reducible] def c7:List FQ.C:=[p [bQ,dQ,fk,eu,bw,hi,hk,hl,hm,hn,ho] [30,42,18,18,6,6,10,16,-8,3,10],p [dE,fl,gm,gn,hp,hq,hr,hs,ht,hv] [15,6,1,2,1,1,5,-1,1,3],p [bQ,dQ,fk,eu,hw,hx,hy,hz,hA,hB] [4,48,24,12,6,-18,-16,3,10,12]]
@[reducible] def c8:List FQ.C:=[p [A,j,b8,t,e,b,h,N,d,bb,w,bh,bu,c,i,cm,U,go] [3,dx,4288083649,11094189491,fZ,da,cK,30,cz,ct,ct,10436729926,cQ,dz,dB,dC,8450745322,7821106012],p [A,j,t,e,bw,h,N,d,br,f,bh,bu,c,i,cm,fa,fb] [1,dh,33693916964,fw,6922613886,e0,10,cv,2460288427,d8,fF,-5080772856,dl,d9,dd,df,da],p [A,j,b,N,d,br,f,bG,bh,b2,bu,c,i,cm,fa,fc,b3] [1,dh,e0,10,cv,2058569031,d8,100428349,1848689061,100431349,1942269379,dl,d9,dd,df,4790231394,9147349889],p [A,j,t,e,bw,h,N,d,B,f,bG,bu,c,i,cm,b9,fb] [2,dZ,59189638892,24394790818,17944325290,e9,20,bp,de,dU,fM,-10161545712,dS,dV,dW,eb,32959516018],p [A,j,bw,b,h,N,d,B,f,bu,c,i,cm,b9,fc,b3,g0] [2,dZ,3697381122,fw,3000,20,bp,de,dU,4085398456,dS,dV,dW,eb,fZ,26292026116,fM],p [A,j,t,b,N,d,dq,B,f,bG,b2,bu,c,i,cm,b9,g1] [2,dZ,3051932342,e9,20,bp,3697378122,de,dU,9781319486,9781325486,-5695924030,dS,dV,dW,eb,19160925576],p [A,j,dE,b,N,d,r,f,bu,c,i,cm,g2,bo,bx,l,gp,gq] [1,dh,3000,e0,10,cv,df,d8,-7738624758,dl,d9,dd,cK,13146019058,cK,de,fF,11630014547],p [A,j,e,b,h,N,d,r,br,f,bG,bh,bu,c,i,cm,dF,d4] [3,dx,8679715067,da,cK,30,cz,dY,3918383823,ct,1101601419,5047044858,12016809577,dz,dB,dC,10779370136,5389685068],p [A,j,e,b,h,N,d,B,bb,f,b2,bu,c,i,cm,b9,dF,d4] [9,3083059575,38122891361,54272772491,9838489765,90,472229073,3345393681,3945443439,944458065,18445938831,35162373706,599966388,1082478726,1795751100,1456475751,41117052311,18585804436],p [A,j,e,b,h,N,B,f,bG,b2,bu,c,i,cm,b9,dF,d4,dM] [6,dT,26469838135,34336979668,8403861836,60,6175705893,dL,4229659329,7280584770,38711943986,dX,e1,dR,4916427273,45288380044,16347802382,cz],p [A,j,e,b,h,N,B,f,bG,bh,bu,c,i,cm,b9,dF,d4,dN] [6,dT,19877985190,31385419108,11355422396,60,4109510418,dL,9444048624,2066195475,44811698366,dX,e1,dR,2850231798,45485013304,17233167467,cz]]
@[reducible] def c9:List FQ.C:=[p [A,j,b8,t,e,b,h,d,bb,w,J,bh,bu,c,i,cw,cx,U,go] [3,dx,4288083649,11094189491,fZ,da,cK,cz,ct,ct,30,10436729926,cQ,dz,dB,30,dC,8450745322,7821106012],p [A,j,t,e,bw,h,d,br,f,J,bh,bu,c,i,cw,cx,fa,fb] [1,dh,33693916964,fw,6922613886,e0,cv,2460288427,d8,10,fF,-5080772856,dl,d9,10,dd,df,da],p [A,j,b,d,br,f,J,bG,bh,b2,bu,c,i,cw,cx,fa,fc,b3] [1,dh,e0,cv,2058569031,d8,10,100428349,1848689061,100431349,1942269379,dl,d9,10,dd,df,4790231394,9147349889],p [A,j,t,e,bw,h,d,B,f,J,bG,bu,c,i,cw,cx,b9,fb] [2,dZ,59189638892,24394790818,17944325290,e9,bp,de,dU,20,fM,-10161545712,dS,dV,20,dW,eb,32959516018],p [A,j,bw,b,h,d,B,f,J,bu,c,i,cw,cx,b9,fc,b3,g0] [2,dZ,3697381122,fw,3000,bp,de,dU,20,4085398456,dS,dV,20,dW,eb,fZ,26292026116,fM],p [A,j,t,b,d,dq,B,f,J,bG,b2,bu,c,i,cw,cx,b9,g1] [2,dZ,3051932342,e9,bp,3697378122,de,dU,20,9781319486,9781325486,-5695924030,dS,dV,20,dW,eb,19160925576],p [A,j,dE,b,d,r,f,J,bu,c,i,cw,cx,g2,bo,bx,l,gp,gq] [1,dh,3000,e0,cv,df,d8,10,-7738624758,dl,d9,10,dd,cK,13146019058,cK,de,fF,11630014547],p [A,j,e,b,h,d,r,br,f,J,bG,bh,bu,c,i,cw,cx,dF,d4] [3,dx,8679715067,da,cK,cz,dY,3918383823,ct,30,1101601419,5047044858,12016809577,dz,dB,30,dC,10779370136,5389685068],p [A,j,e,b,h,d,B,bb,f,J,b2,bu,c,i,cw,cx,b9,dF,d4] [9,3083059575,38122891361,54272772491,9838489765,472229073,3345393681,3945443439,944458065,90,18445938831,35162373706,599966388,1082478726,90,1795751100,1456475751,41117052311,18585804436],p [A,j,e,b,h,B,f,J,bG,b2,bu,c,i,cw,cx,b9,dF,d4,dM] [6,dT,26469838135,34336979668,8403861836,6175705893,dL,60,4229659329,7280584770,38711943986,dX,e1,60,dR,4916427273,45288380044,16347802382,cz],p [A,j,e,b,h,B,f,J,bG,bh,bu,c,i,cw,cx,b9,dF,d4,dN] [6,dT,19877985190,31385419108,11355422396,4109510418,dL,60,9444048624,2066195475,44811698366,dX,e1,60,dR,2850231798,45485013304,17233167467,cz],p [A,j,b5,ba,b8,e,b,N,br,f,J,bh,b2,gr,cE,bd,bf,U,fd] [4,V,W,b0,8102644006,22081194028,bL,40,4456442084,bn,1323568055,5295960364,9955480738,bz,20101149634,-4946757895,b1,728,bK],p [A,j,b5,ba,e,b,N,d5,r,br,cF,w,J,bG,bh,bd,bf,hH,g2] [6,dT,dX,e1,40626635702,42740841504,60,33436628478,1259278620,23328691242,17273667096,dL,8796647227,2569375618,9203217966,-14231431987,dR,bp,35640364098],p [A,j,b5,ba,b8,e,b,N,r,br,f,J,bh,b2,cE,bd,bf,hI,dG] [4,V,W,b0,6633486890,26068906200,bL,40,bt,2357646204,bn,ca,5295960364,9011022592,16848016020,bT,b1,bp,bz],p [A,j,b5,ba,b8,t,e,bw,b,N,d5,B,w,J,b2,bd,bf,b9,g3] [4,V,W,b0,22907833276,23733750112,26698545000,4036682764,bL,40,629638800,dj,bn,ca,25859038612,bT,b1,dA,bp],p [A,j,b5,ba,b8,t,bw,b,N,d5,B,w,J,bG,b2,bd,bf,b9,g4] [4,V,W,b0,37013602996,6943383072,co,bL,40,2728434680,dj,bn,ca,24599749120,17463855092,bT,b1,dA,bp],p [A,j,b5,ba,b8,t,e,bw,b,N,B,f,J,b2,bd,bf,b9,d4,gs] [4,V,W,b0,19759639456,19955917492,27118304140,3721863454,bL,40,dj,bn,ca,22710844792,bT,b1,dA,ea,bp],p [A,j,b5,ba,b8,t,e,b,N,d5,r,br,w,J,bh,b2,bd,bf,g5] [12,bl,bm,bj,69290170780,89124959280,80095635000,cr,bi,839518460,bO,12110048292,bc,fY,eI,64984340556,fm,bk,cv],p [A,j,b5,ba,b8,t,e,bw,b,N,B,f,w,J,b2,bd,bf,b9,gu] [24,8221492200,cA,cB,105965061456,113439117312,160611028960,35973353944,170963366016,240,cq,419758960,2098795880,1645020690,134166272872,-23384159730,cD,19665709092,cv],p [A,j,b5,ba,b8,e,b,N,r,br,f,J,bh,b2,cE,bd,bf,g6,dG] [4,V,W,b0,7682884830,21871314440,bL,40,bt,19148013244,bn,ca,13691143884,1665237012,15798618080,bT,b1,bp,eh],p [A,j,b5,ba,b8,t,bw,b,N,d5,B,w,J,bG,b2,bd,bf,b9,g3] [4,V,W,b0,49606378276,23733750112,4036682764,bL,40,629638800,dj,bn,ca,26698545000,25859038612,bT,b1,dA,bp],p [A,j,b5,ba,b8,t,e,bw,b,N,d5,B,w,J,b2,bd,bf,b9,g4] [4,V,W,b0,12413853876,6943383072,24599749120,co,bL,40,2728434680,dj,bn,ca,17463855092,bT,b1,dA,bp],p [A,j,b5,ba,b8,t,e,bw,b,N,B,w,J,b2,bd,bf,b9,g6,gs] [12,bl,bm,bj,46423793828,45386061336,76527682040,21974388892,cr,bi,dK,bc,fY,63305303996,fm,bk,e2,178397648,136421734],p [A,j,b5,ba,b8,t,e,bw,b,N,d5,B,w,J,b2,bd,bf,b9,g5] [12,bl,bm,bj,50883734848,52312087416,80095635000,eI,cr,bi,839518460,dK,bc,fY,64984340556,fm,bk,e2,cv],p [A,j,b5,ba,b8,t,e,b,N,r,br,w,J,bh,b2,bd,bf,g6,gu] [32,10961989600,2133213824,3848813248,189216240620,247321019920,213168601040,227951154688,320,6716152640,33132980032,3358073120,2193360920,49503588112,177908926256,-31178879640,6384892800,20987948,68210867],p [A,j,b5,ba,b8,t,e,bw,b,N,B,f,J,b2,bd,bf,b9,d4,hJ] [4,V,W,b0,15037348726,19955917492,27118304140,3721863454,bL,40,dj,bn,ca,22710844792,bT,b1,dA,ea,bp],p [A,j,b5,ba,b8,t,b,N,r,br,f,J,bG,bh,b2,bd,bf,dM,dG] [4,V,W,b0,45352817350,35794827920,bL,40,bt,35938380284,bn,ca,17673722680,22086327404,13266263332,bT,b1,bp,8395183520],p [A,j,b5,ba,b8,e,b,N,d5,r,B,w,J,bh,b2,cE,bd,bf,g3] [4,V,W,b0,11040958220,26698545000,bL,40,629638800,759064582,80454498,bn,ca,4036682764,9955480792,15903557820,bT,b1,bp],p [A,j,b5,ba,b8,e,b,N,r,dq,br,f,J,bh,b2,bd,bf,dM,dG] [4,V,W,b0,27679094670,17673722680,bL,40,bt,17897413960,143552364,bn,ca,4188913444,13266263332,bT,b1,bp,8395183520],p [A,j,b5,ba,b8,e,bw,b,N,d5,B,w,J,b2,cE,bd,bf,b9,g4] [4,V,W,b0,8942162340,24599749120,co,bL,40,2728434680,dj,bn,ca,13992163556,3471691536,bT,b1,dA,bp],p [A,j,b5,ba,b8,t,e,bw,b,N,B,w,J,b2,bd,bf,b9,dM,gw] [4,V,W,b0,17555903836,17723561992,26374185640,6135478644,bL,40,dj,bn,ca,21966726292,bT,b1,dA,32435936,72503858],p [A,j,b5,ba,b8,e,b,N,r,dq,br,f,J,bh,cE,bd,bf,dM,dG] [4,V,W,b0,14412831338,17673722680,bL,40,bt,4631150628,26676079028,bn,ca,17455176776,13266263332,bT,b1,bp,8395183520]]
@[reducible] def c10:List FQ.C:=[p [A,j,b5,ba,b8,e,bw,b,N,d5,B,w,J,b2,cE,bd,bf,b9,g5] [12,bl,bm,bj,24727691140,80095635000,eI,cr,bi,839518460,dK,bc,fY,38828296848,26156043708,fm,bk,e2,cv],p [A,j,b5,ba,b8,e,b,N,r,br,w,J,bh,b2,cE,bd,bf,dM,gx] [184,63031440200,12265979488,22130676176,378178493240,1227713311040,1310719139456,1840,38617877680,185687407144,19308920440,12611825290,282232017624,313345080192,711625100840,-179278557930,36713133600,41975896,398771219],p [A,j,b5,ba,b8,b,N,dq,B,f,J,bG,bh,b2,bd,bf,b9,dN,dG] [4,V,W,b0,47451613230,bL,40,18946811900,3076417638,bn,ca,19772518560,1040719624,15365059212,bT,b1,2236898558,bp,7345785580],p [A,j,b5,ba,b8,e,b,N,r,dq,br,f,J,bh,cE,bd,bf,dN,dG] [4,V,W,b0,12314035458,19772518560,bL,40,bt,3581752688,24577283148,bn,ca,16405778836,15365059212,bT,b1,bp,7345785580],p [A,j,b5,ba,b8,t,e,bw,b,N,B,w,J,b2,bd,bf,b9,dN,gw] [20,bP,bA,bD,88671507420,93483200360,133492725000,30677393220,142469471680,bB,eL,bC,1370850575,111455428260,-19486799775,bE,16388090910,178397648,346301322],p [A,j,b5,ba,b8,e,b,N,dq,B,f,J,bh,b2,bd,bf,b9,dN,dG] [4,V,W,b0,27679094670,19772518560,bL,40,18946811900,3076417638,bn,ca,1040719624,15365059212,bT,b1,2236898558,bp,7345785580],p [A,j,b5,ba,b8,e,b,N,r,br,w,J,bh,b2,cE,bd,bf,dN,gx] [80,27404974000,5333034560,9622033120,164256615740,533970900000,569877886720,800,16790381600,80733655280,8395182800,5483402300,122709572880,136145739440,309675973600,-77947199100,15962232000,20987948,173150661],p [A,j,b5,ba,b8,e,b,dO,br,f,gy,J,bh,b2,gr,cE,bd,cw,cx] [12,bl,bm,bj,7202741410,94787213878,cr,314819109,4554372636,bc,104939885,6536358113,15258237414,16224269995,314819109,51908267111,-10222923113,bi,bk],p [A,j,b5,ba,b8,e,b,N,dO,br,bb,f,gy,J,bh,b2,cE,hK,hL] [24,8221492200,cA,cB,14090663711,189574427756,170963366016,240,629638218,8479107054,629638218,cI,df,4786544612,29257198392,33392997317,104131353331,20445846226,cD],p [A,j,b5,e,b,h,N,d,B,el,f,J,bG,g7,gz,gA,hM,hN] [4,V,W,18759200180,28299820236,194074100,40,bK,bt,6555236364,bn,1547413205,8198195036,12425192308,7588830344,3891389789,b0,b1],p [A,j,b5,ba,e,b,h,d,B,el,f,J,bG,g7,gz,gA,cw,cx] [4,V,W,b0,18759200180,28299820236,194074100,bK,bt,6555236364,bn,2662534789,8198195036,12425192308,7588830344,3891389789,40,b1],p [A,j,b5,ba,b8,e,b,h,N,d,B,cF,bb,w,J,g7,hO,hP,hQ] [12,bl,bm,bj,9409266392,46868334148,73662100240,11819582768,bi,bF,bO,15887876832,bc,bc,507095214,23229204612,9279834567,bk,34003851500]]
@[reducible] def c11:List FQ.C:=[p [g,j,bv,M,q,e,hR,b,h,c,d,r,cF,el,f,I,bq,gB,g8] [1,dh,dl,d9,2049548639,6739348804,526640470,5878884456,1244589128,10,cv,df,1428313742,630254889,d8,2861244519,4365625679,dd,3093278189],p [g,j,bv,M,q,t,e,be,b,h,c,d,r,bb,f,I,bq,hS,gB,bH] [60,20553730500,eW,f6,eA,89771096524,eP,84069386492,eQ,eF,600,eh,eD,cn,f2,50962806684,141225676284,15088983057,ez,eB],p [g,j,bv,M,q,t,e,b,h,c,d,dH,B,bb,w,I,bq,gC,b6,g8] [12,bl,bm,bj,cH,2629838260,80872185648,f4,eK,bi,bF,15887876832,bO,bc,bc,42352657659,61642671020,cQ,bk,cu],p [g,j,bv,M,q,t,e,be,b,h,c,d,r,bb,f,I,bq,gC,b6,bH] [60,20553730500,eW,f6,eA,89771096524,eP,84069386492,eQ,eF,600,eh,eD,cn,f2,23902149627,141225676284,fI,ez,eB],p [g,j,M,q,t,e,b,h,c,d,dH,B,bb,w,I,bq,bs,i,b6,g8] [12,bl,bj,cH,2629838260,80872185648,f4,eK,bi,bF,15887876832,bO,bc,bc,41915173402,61642671020,cQ,bm,bk,cu],p [g,M,q,b,c,d,B,bb,f,D,I,hT,gD,gE,gF,bs,i,b6,bH,b3] [4,b0,6716904408,28493890336,40,bK,bt,2185078788,bn,V,56084566,4000,1543316520,1481286148,21747713760,-2847960015,W,b1,2185078788,50398981444],p [g,j,M,q,e,b,h,c,d,r,f,bs,i,b6,bo,l,hU,em,bI] [12,bl,bj,cH,39125265944,f4,eK,bi,bF,bO,bc,cQ,bm,bk,40376358864,cq,cu,41578666006,21851168388],p [g,M,q,e,b,h,c,d,r,f,I,bs,i,b6,bH,bo,bx,l,e3,e4] [20,bD,cW,cs,dp,cX,bB,bz,bM,bC,61058135258,cl,bA,bE,cu,dJ,bN,cn,e7,ey],p [g,M,q,e,b,h,c,d,r,f,I,bs,i,b6,bH,bo,bx,l,z,bJ] [60,f6,eA,eP,eQ,eF,600,eh,eD,f2,gj,fI,eW,ez,eB,gg,gd,gh,gf,bP],p [g,M,q,e,b,h,c,d,r,f,I,bs,i,b6,bH,bo,bx,l,g9,fe] [20,bD,cW,cs,dp,cX,bB,bz,bM,bC,gi,cl,bA,bE,cu,dJ,bN,cn,cY,bP],p [g,j,M,q,e,b,h,c,d,r,f,bs,i,b6,bo,l,hV,ga,bI] [12,bl,bj,cH,39125265944,f4,eK,bi,bF,bO,bc,cQ,bm,bk,40376358864,cq,cu,41578666006,21851168388],p [g,M,q,e,b,h,c,d,r,f,bs,i,b6,bH,bo,bx,l,cM,e3,e4] [20,bD,cW,cs,dp,cX,bB,bz,bM,bC,cl,bA,bE,cu,dJ,bN,cn,61058135258,e7,ey],p [g,M,q,e,b,h,c,d,r,f,bs,i,b6,bH,bo,bx,l,cM,z,bJ] [60,f6,eA,eP,eQ,eF,600,eh,eD,f2,fI,eW,ez,eB,gg,gd,gh,gj,gf,bP],p [g,M,q,e,b,h,c,d,r,f,bs,i,b6,bH,bo,bx,l,cM,g9,fe] [20,bD,cW,cs,dp,cX,bB,bz,bM,bC,cl,bA,bE,cu,dJ,bN,cn,gi,cY,bP],p [g,j,M,q,e,b,h,c,d,r,f,bs,i,b6,bo,l,hW,gG,bI] [12,bl,bj,cH,39125265944,f4,eK,bi,bF,bO,bc,cQ,bm,bk,40376358864,cq,cu,41578666006,21851168388],p [g,M,q,e,b,h,c,d,r,f,bs,i,b6,bH,bo,bx,l,e5,e3,e4] [20,bD,cW,cs,dp,cX,bB,bz,bM,bC,cl,bA,bE,cu,dJ,bN,cn,61058135258,e7,ey],p [g,M,q,e,b,h,c,d,r,f,bs,i,b6,bH,bo,bx,l,e5,z,bJ] [60,f6,eA,eP,eQ,eF,600,eh,eD,f2,fI,eW,ez,eB,gg,gd,gh,gj,gf,bP],p [g,M,q,e,b,h,c,d,r,f,bs,i,b6,bH,bo,bx,l,e5,g9,fe] [20,bD,cW,cs,dp,cX,bB,bz,bM,bC,cl,bA,bE,cu,dJ,bN,cn,gi,cY,bP],p [g,M,q,e,b,h,c,d,r,f,D,bs,i,b6,bH,bo,bx,l,hX,gH] [12,bj,cH,ei,ej,ec,bi,bF,bO,bc,bl,eg,bm,bk,ek,ed,e8,cq,ef,ee],p [g,M,q,e,b,h,c,d,r,f,D,bs,i,b6,bH,bo,bx,l,hY,gI] [12,bj,cH,ei,ej,ec,bi,bF,bO,bc,bl,eg,bm,bk,ek,ed,e8,cq,ef,ee],p [g,M,q,e,b,h,c,d,r,f,D,bs,i,b6,bH,bo,bx,l,hZ,gJ] [12,bj,cH,ei,ej,ec,bi,bF,bO,bc,bl,eg,bm,bk,ek,ed,e8,cq,ef,ee],p [g,M,q,e,b,h,c,d,r,f,D,bs,i,b6,bH,bo,bx,l,i0,gK] [12,bj,cH,ei,ej,ec,bi,bF,bO,bc,bl,eg,bm,bk,ek,ed,e8,cq,ef,ee],p [g,M,q,e,b,h,c,d,r,f,D,bs,i,b6,bH,bo,bx,l,i1,gL] [12,bj,cH,ei,ej,ec,bi,bF,bO,bc,bl,eg,bm,bk,ek,ed,e8,cq,ef,ee],p [g,M,q,e,b,h,c,d,r,f,D,bs,i,b6,bH,bo,bx,l,i3,gM] [12,bj,cH,ei,ej,ec,bi,bF,bO,bc,bl,eg,bm,bk,ek,ed,e8,cq,ef,ee],p [g,j,M,q,e,b,h,c,d,r,f,bq,bs,i,b6,bH,bo,bx,l,gb] [20,bP,bD,cW,cs,dp,cX,bB,bz,bM,bC,cY,cl,bA,bE,cu,dJ,bN,cn,280422830],p [g,bv,M,q,e,dQ,b,c,r,dO,cF,bb,f,D,I,gD,gE,gF,i4,b6] [4,W,b0,7346551172,44769560884,38263305656,66757199992,40,bt,bK,7604635760,bK,bn,V,3057154029,5913474096,641763796,22081206028,3267721191,b1],p [g,j,bw,b,c,d,r,br,el,f,I,bg,i5,bI,en,eo,dP,b3,g0] [3,dx,7588767911,21370420752,30,cz,dY,2368180152,8543886045,ct,11144013,14671979229,2042700728,5462792097,dz,dB,dC,16595275033,20820625146],p [g,j,b,h,c,d,r,dq,f,I,cG,bI,en,eo,dP,b3,l,i7,g1] [1,dh,7123472084,1500,10,cv,df,6739348804,d8,3714671,cN,1820930699,dl,d9,dd,13146013058,de,4890658243,4689800165],p [g,j,q,t,e,b,h,c,d,r,f,I,cG,bI,en,eo,dP,l,i8] [1,dh,2049548639,7072033354,6739348804,3753797682,3369675902,10,cv,df,d8,3714671,3891389789,1820930699,dl,d9,dd,de,f0],p [g,j,q,e,b,c,el,gN,w,I,cG,bI,en,eo,dP,b3,i9,U,f9,fd] [1,dh,987908033,6319589628,e0,10,8038856563,799291121,d8,3714671,3092098668,1820930699,dl,d9,dd,6826429430,7304278023,182,367289270,cv],p [g,j,e,b,h,c,d,r,f,I,bg,cG,bI,en,eo,dP,bo,l,ia] [3,dx,5493232477,da,cK,30,cz,dY,ct,11144013,4288084009,cQ,5462792097,dz,dB,dC,10094089716,6175705893,10436729926],p [g,j,M,h,c,d,r,f,bg,cp,o,bI,bs,i,b6,l,ff,b3,ib,em] [2,dZ,dV,1429354240,20,bp,419759540,dU,1027635084,2746631383,-3539998376,-3438135354,664011804,dS,dW,dj,7324330162,8560460540,793366993,765324710]]
@[reducible] def c12:List FQ.C:=[p [g,j,M,q,be,h,c,d,r,f,bq,cp,o,bs,i,b6,l,ff,b3,cM] [20,bP,bD,38081615664,38837562588,43610701072,bB,bz,bM,bC,cY,2909357116,bN,cl,bA,bE,cn,cs,76840148408,280422830],p [g,j,bv,M,q,t,e,b,h,c,d,B,bb,f,I,bq,cp,o,ie,ig] [20,bP,bA,bD,fp,fJ,cs,fV,fA,bB,bz,bM,fr,bC,1898619171,cY,fK,bN,cl,bE],p [g,j,e,b,h,c,d,r,w,bq,bg,o,dI,i,y,x,l,ih,ii,b3] [4,V,6344871976,22112930392,6380963944,40,bK,bt,bn,3447404684,6417043912,-5365563740,342519957,W,b0,b1,co,3044592708,2740730172,14298304568],p [g,j,q,e,b,h,c,d,r,f,I,bq,o,dI,i,y,x,l,bo,bx] [20,bP,cW,cs,dp,cX,bB,bz,bM,bC,607725072,cY,bN,cl,bA,bD,bE,cn,dJ,bN],p [g,j,b,h,c,d,r,f,bq,bg,cp,o,dI,i,y,x,l,cM,ij,ik] [48,16442984400,156005837840,24415458736,480,2518555056,10074228960,5037109680,63106970872,210336208928,80752717728,-75255822212,6185918431,3199820736,5773219872,9577339200,98811294288,13435398876,43393606968,48890502484],p [g,j,q,e,b,h,c,d,r,br,cF,w,o,bI,dI,i,y,x,il,ga] [8,cJ,45626866048,25523831776,44225860784,12761927888,80,419759176,1679038160,12128060088,28596609136,839518280,-13775720188,-12983994784,4338849531,533303456,962203312,1596223200,14615238468,8526053052],p [g,j,t,e,b,h,c,d,r,f,bq,bg,cp,o,dI,i,y,x,l,e5] [20,bP,fB,92284109452,54202493788,4773138484,bB,bz,bM,bC,cY,755946924,cu,bN,cl,bA,bD,bE,cn,607725072],p [g,j,q,t,e,b,c,d,r,f,bq,cp,o,dI,i,y,x,l,cM,io] [6,dT,1205157468,9155797026,29343958458,13396865046,60,314819382,1259278620,dL,16031823022,14671988229,-13478703608,3064051092,dX,e1,dR,dK,659631370,1193284621],p [g,j,q,t,e,be,c,d,r,f,bq,cp,o,dI,i,y,x,l,ip,iq] [4,V,18665925040,32897594776,28493882336,8931243364,40,bK,bt,bn,19179371132,e9,-18356800016,4275511569,W,b0,b1,co,4821390516,10250506104],p [g,j,q,t,e,b,h,c,d,dH,w,I,bq,o,dI,i,y,x,U,f9] [20,bP,cW,fB,cs,dp,cX,bB,bz,cn,bC,607725072,cY,bN,cl,bA,bD,bE,bM,cC],p [g,j,bv,q,t,e,be,c,d,r,f,cp,o,bI,fg,cm,ep,l,ir,em] [4,V,W,18665925040,32897594776,28493882336,8931243364,40,bK,bt,bn,e9,-23178190532,-14357980616,4275511569,b0,b1,co,24714677652,7286228957],p [g,j,bv,t,e,b,h,c,d,r,f,bq,bg,cp,o,fg,cm,ep,l,cM] [20,bP,bA,fB,92284109452,54202493788,4773138484,bB,bz,bM,bC,cY,755946924,cu,bN,cl,bD,bE,cn,640871693],p [g,j,bv,e,b,h,c,d,r,br,cF,bb,f,I,bq,o,fg,cm,ep,it] [20,bP,bA,76643667264,104147608048,38321863632,bB,bz,bM,26122558820,15836923332,17152336036,bC,12938163527,38877030872,-17152336036,4921121741,bD,bE,cW],p [g,j,bv,q,t,e,b,h,c,d,dH,w,I,bq,o,fg,cm,ep,U,f9] [20,bP,bA,cW,fB,cs,dp,cX,bB,bz,cn,bC,640871693,cY,bN,cl,bD,bE,bM,cC],p [g,j,M,q,e,b,c,dO,B,cF,bb,w,I,d7,o,b7,bI,iu,i,ep] [36,fs,eX,fC,fH,fG,360,eJ,fX,fD,fu,eT,9087800526,fQ,fy,fO,158709313980,-29409490719,eN,f5],p [g,j,bv,M,e,b,c,cF,w,I,bg,d7,o,b7,iw,bI,e6,b6,U,fd] [12,bl,bm,bj,58731710164,cr,bi,eI,bc,6061649951,3104400680,22608821432,72233935536,19377420480,970984548,79767691924,14840273685,bk,2184,bF],p [g,j,bv,M,t,e,b,c,B,f,I,o,bI,e6,b6,b9,cy,fh,gO,ix] [12,bl,bm,bj,483608290596,571852754060,cr,bi,dK,bc,167328487851,286985202408,595821573204,111600376425,bk,e2,114420946796,69507765232,10305649038,19981659312],p [g,j,bv,M,q,t,e,b,c,B,f,o,b7,bI,e6,b6,b9,fh,iy,em] [12,bl,bm,bj,258794212,50512236788,58687916916,cr,bi,dK,bc,12167894728,34352163460,46186957844,8543886045,bk,e2,12167894728,bF,4432329449],p [g,j,bv,M,t,e,b,c,B,f,o,b7,bI,e6,b6,b9,cy,fh,gO,cM] [12,bl,bm,bj,63993445044,74531455628,cr,bi,dK,bc,20563078248,33302765520,62977324884,11692079865,bk,e2,3411728396,14003156032,314819382,814660251],p [g,j,bv,M,q,be,b,c,B,f,I,d7,o,bI,e6,b6,b9,gP,iz,b3] [4,V,W,b0,45968776291,1598582242,bL,40,dj,bn,271553417,9502339598,25859038612,20992441628,3897359955,b1,dA,14358443191,bp,69041315303],p [g,j,bv,M,e,b,c,B,w,I,bg,d7,o,bI,e6,b6,b9,gQ,iC,iD] [12,bl,bm,bj,74920037716,cr,bi,dK,bc,6061649951,77612800556,42957226460,114872714688,79767691924,14840273685,bk,e2,eI,5219390424,bF],p [g,j,bv,M,q,e,b,c,dO,B,cF,bb,w,I,d7,o,b7,bI,b6,iE] [36,fs,eN,eX,fC,fH,fG,360,eJ,fX,fD,fu,eT,22408890012,fQ,fy,fO,158709313980,f5,29409490719],p [g,bv,M,q,t,e,b,h,c,d,B,bb,f,I,cp,o,e3,e4,x,iF] [20,bA,bD,fp,fJ,cs,fV,fA,bB,bz,bM,fr,bC,12545575485,fK,bN,e7,ey,bE,cl],p [g,M,q,t,e,b,h,c,d,B,bb,f,I,cp,o,e3,e4,x,iG,i] [20,bD,fp,fJ,cs,fV,fA,bB,bz,bM,fr,bC,4858615106,fK,bN,e7,ey,bE,cl,bA],p [g,bv,M,q,e,b,c,dO,B,cF,bb,w,I,d7,o,b7,e3,e4,x,iH] [36,eN,eX,fC,fH,fG,360,eJ,fX,fD,fu,eT,5324542389,fQ,fy,fO,146377075680,-12332238300,f5,29409490719],p [g,bv,M,q,t,e,b,h,c,d,B,bb,f,D,I,cp,o,z,x,iI] [20,bA,bD,fp,fJ,cs,fV,fA,bB,bz,bM,fr,bC,bP,5499486799,fK,bN,e7,bE,cl],p [g,t,be,b,h,c,d,f,D,I,bg,o,b7,z,x,i,y,l,U,iJ] [7,bU,cg,bY,cb,70,cc,ci,bZ,cj,ch,bR,ce,bS,bV,cf,ck,bW,bX,cd],p [g,q,e,b,h,c,d,w,o,z,bJ,x,b4,i,y,l,U,iK,em,b3] [24,cU,d1,cT,cV,240,cR,cI,cO,cP,cJ,cD,cS,cA,cB,cZ,d0,cC,d3,d2],p [g,t,be,b,h,c,d,f,D,bg,o,b7,z,x,i,y,l,U,cM,iM] [7,bU,cg,bY,cb,70,cc,ci,bZ,ch,bR,ce,bS,bV,cf,ck,bW,bX,cj,cd],p [g,q,e,b,h,c,d,w,o,z,bJ,x,b4,i,y,l,U,iN,ga,b3] [24,cU,d1,cT,cV,240,cR,cI,cO,cP,cJ,cD,cS,cA,cB,cZ,d0,cC,d3,d2],p [g,t,be,b,h,c,d,f,D,bg,o,b7,z,x,i,y,l,U,e5,iO] [7,bU,cg,bY,cb,70,cc,ci,bZ,ch,bR,ce,bS,bV,cf,ck,bW,bX,cj,cd],p [g,q,e,b,h,c,d,w,o,z,bJ,x,b4,i,y,l,U,iP,gG,b3] [24,cU,d1,cT,cV,240,cR,cI,cO,cP,cJ,cD,cS,cA,cB,cZ,d0,cC,d3,d2]]
@[reducible] def c13:List FQ.C:=[p [g,t,be,b,h,c,d,f,D,bg,o,b7,z,x,i,y,l,U,gR,iQ] [7,bU,cg,bY,cb,70,cc,ci,bZ,ch,bR,ce,bS,bV,cf,ck,bW,bX,cj,cd],p [g,q,e,b,h,c,d,w,o,z,bJ,x,b4,i,y,l,U,iR,gH,b3] [24,cU,d1,cT,cV,240,cR,cI,cO,cP,cJ,cD,cS,cA,cB,cZ,d0,cC,d3,d2],p [g,t,be,b,h,c,d,f,D,bg,o,b7,z,x,i,y,l,U,gS,iS] [7,bU,cg,bY,cb,70,cc,ci,bZ,ch,bR,ce,bS,bV,cf,ck,bW,bX,cj,cd],p [g,q,e,b,h,c,d,w,o,z,bJ,x,b4,i,y,l,U,iT,gI,b3] [24,cU,d1,cT,cV,240,cR,cI,cO,cP,cJ,cD,cS,cA,cB,cZ,d0,cC,d3,d2],p [g,t,be,b,h,c,d,f,D,bg,o,b7,z,x,i,y,l,U,gT,iV] [7,bU,cg,bY,cb,70,cc,ci,bZ,ch,bR,ce,bS,bV,cf,ck,bW,bX,cj,cd],p [g,q,e,b,h,c,d,w,o,z,bJ,x,b4,i,y,l,U,iW,gJ,b3] [24,cU,d1,cT,cV,240,cR,cI,cO,cP,cJ,cD,cS,cA,cB,cZ,d0,cC,d3,d2],p [g,t,be,b,h,c,d,f,D,bg,o,b7,z,x,i,y,l,U,gU,iX] [7,bU,cg,bY,cb,70,cc,ci,bZ,ch,bR,ce,bS,bV,cf,ck,bW,bX,cj,cd],p [g,q,e,b,h,c,d,w,o,z,bJ,x,b4,i,y,l,U,iY,gK,b3] [24,cU,d1,cT,cV,240,cR,cI,cO,cP,cJ,cD,cS,cA,cB,cZ,d0,cC,d3,d2],p [g,t,be,b,h,c,d,f,D,bg,o,b7,z,x,i,y,l,U,gV,iZ] [7,bU,cg,bY,cb,70,cc,ci,bZ,ch,bR,ce,bS,bV,cf,ck,bW,bX,cj,cd],p [g,q,e,b,h,c,d,w,o,z,bJ,x,b4,i,y,l,U,j0,gL,b3] [24,cU,d1,cT,cV,240,cR,cI,cO,cP,cJ,cD,cS,cA,cB,cZ,d0,cC,d3,d2],p [g,t,be,b,h,c,d,f,D,bg,o,b7,z,x,i,y,l,U,gW,j2] [7,bU,cg,bY,cb,70,cc,ci,bZ,ch,bR,ce,bS,bV,cf,ck,bW,bX,cj,cd],p [g,q,e,b,h,c,d,w,o,z,bJ,x,b4,i,y,l,U,j3,gM,b3] [24,cU,d1,cT,cV,240,cR,cI,cO,cP,cJ,cD,cS,cA,cB,cZ,d0,cC,d3,d2],p [g,t,be,b,h,c,d,f,D,bg,o,b7,z,x,i,y,l,U,gb,j4] [7,bU,cg,bY,cb,70,cc,ci,bZ,ch,bR,ce,bS,bV,cf,ck,bW,bX,cj,cd],p [g,q,e,b,h,c,d,w,o,z,bJ,x,b4,i,y,l,U,j5,j6,b3] [24,cU,d1,cT,cV,240,cR,cI,cO,cP,cJ,cD,cS,cA,cB,cZ,d0,cC,d3,d2],p [g,t,be,b,h,c,d,f,D,bg,o,b7,z,x,i,y,l,U,gX,j7] [7,bU,cg,bY,cb,70,cc,ci,bZ,ch,bR,ce,bS,bV,cf,ck,bW,bX,cj,cd],p [g,q,e,b,h,c,d,w,o,z,bJ,x,b4,i,y,l,U,j8,j9,b3] [24,cU,d1,cT,cV,240,cR,cI,cO,cP,cJ,cD,cS,cA,cB,cZ,d0,cC,d3,d2],p [g,t,be,b,h,c,d,f,D,bg,o,b7,z,x,i,y,l,U,ja,jc] [7,bU,cg,bY,cb,70,cc,ci,bZ,ch,bR,ce,bS,bV,cf,ck,bW,bX,cj,cd],p [g,q,e,b,h,c,d,w,o,b7,z,bJ,x,b4,i,y,l,er,jd,je] [324,eG,eC,eH,eZ,3240,eE,eR,ew,eO,ev,eS,f3,f8,eM,eV,f1,eU,eY,f7],p [g,t,be,b,h,c,d,f,D,bg,o,b7,z,x,i,y,l,U,jf,jg] [7,bU,cg,bY,cb,70,cc,ci,bZ,ch,bR,ce,bS,bV,cf,ck,bW,bX,cj,cd],p [g,q,e,b,h,c,d,w,o,b7,z,bJ,x,b4,i,y,l,er,jh,ji] [324,eG,eC,eH,eZ,3240,eE,eR,ew,eO,ev,eS,f3,f8,eM,eV,f1,eU,eY,f7],p [g,t,be,b,h,c,d,f,D,bg,o,b7,z,x,i,y,l,U,jj,jk] [7,bU,cg,bY,cb,70,cc,ci,bZ,ch,bR,ce,bS,bV,cf,ck,bW,bX,cj,cd],p [g,q,e,b,h,c,d,w,o,b7,z,bJ,x,b4,i,y,l,er,jm,jn] [324,eG,eC,eH,eZ,3240,eE,eR,ew,eO,ev,eS,f3,f8,eM,eV,f1,eU,eY,f7],p [g,t,be,b,h,c,d,f,D,bg,o,b7,z,x,i,y,l,U,jo,jp] [7,bU,cg,bY,cb,70,cc,ci,bZ,ch,bR,ce,bS,bV,cf,ck,bW,bX,cj,cd],p [g,q,e,b,h,c,d,w,o,b7,z,bJ,x,b4,i,y,l,er,jq,jr] [324,eG,eC,eH,eZ,3240,eE,eR,ew,eO,ev,eS,f3,f8,eM,eV,f1,eU,eY,f7],p [g,t,be,b,h,c,d,f,D,bg,o,b7,z,x,i,y,l,U,js,jt] [7,bU,cg,bY,cb,70,cc,ci,bZ,ch,bR,ce,bS,bV,cf,ck,bW,bX,cj,cd],p [g,q,e,b,h,c,d,w,o,b7,z,bJ,x,b4,i,y,l,er,ju,jv] [324,eG,eC,eH,eZ,3240,eE,eR,ew,eO,ev,eS,f3,f8,eM,eV,f1,eU,eY,f7],p [g,t,be,b,h,c,d,f,D,bg,o,b7,z,x,i,y,l,U,jx,jy] [7,bU,cg,bY,cb,70,cc,ci,bZ,ch,bR,ce,bS,bV,cf,ck,bW,bX,cj,cd],p [g,t,e,b,h,c,d,f,D,bg,cp,o,z,x,b4,i,y,l,U,jz] [40,31876532656,185091502184,108753843096,9720704728,400,2098795880,4197591400,13702487000,814182808,83232197768,-83450232468,-107765723976,7981116000,18051339773,2666517280,4811016560,82342745240,8395190800,218034700],p [g,b,h,c,d,r,f,w,D,I,o,z,x,b4,i,y,l,cy,jA,b3] [4,dg,6000,40,bK,bt,dc,di,V,db,dy,dm,b1,cN,W,b0,co,dn,dD,dk],p [g,q,e,b,c,d,r,w,D,I,o,b7,z,x,b4,i,y,l,bo,bx] [12,cH,46520022188,cr,bi,bF,bO,bc,bl,ft,12167894728,cX,42076211744,bk,fo,bm,bj,cq,-74848026244,10908617308],p [g,q,t,be,c,d,r,f,D,o,b7,z,x,b4,i,y,l,jB,cM,ff] [12,63556244488,184174647336,26793766092,bi,bF,bO,bc,bl,-26793766092,85481719008,42076211744,bk,fo,bm,bj,cq,38961660820,ft,cr],p [g,b,h,c,d,r,f,w,D,o,z,x,b4,i,y,l,cy,b3,cM,jC] [4,dg,6000,40,bK,bt,dc,di,V,dy,dm,b1,cN,W,b0,co,dn,dk,db,dD]]
@[reducible] def c14:List FQ.C:=[p [g,b,h,c,d,r,f,w,D,o,z,x,b4,i,y,l,cy,b3,e5,jD] [4,dg,6000,40,bK,bt,dc,di,V,dy,dm,b1,cN,W,b0,co,dn,dk,db,dD],p [g,b,h,c,d,r,f,w,D,o,z,x,b4,i,y,l,cy,b3,gR,jE] [4,dg,6000,40,bK,bt,dc,di,V,dy,dm,b1,cN,W,b0,co,dn,dk,db,dD],p [g,b,h,c,d,r,f,w,D,o,z,x,b4,i,y,l,cy,b3,gS,jF] [4,dg,6000,40,bK,bt,dc,di,V,dy,dm,b1,cN,W,b0,co,dn,dk,db,dD],p [g,b,h,c,d,r,f,w,D,o,z,x,b4,i,y,l,cy,b3,gT,jG] [4,dg,6000,40,bK,bt,dc,di,V,dy,dm,b1,cN,W,b0,co,dn,dk,db,dD],p [g,b,h,c,d,r,f,w,D,o,z,x,b4,i,y,l,cy,b3,gU,jI] [4,dg,6000,40,bK,bt,dc,di,V,dy,dm,b1,cN,W,b0,co,dn,dk,db,dD],p [g,b,h,c,d,r,f,w,D,o,z,x,b4,i,y,l,cy,b3,gV,jJ] [4,dg,6000,40,bK,bt,dc,di,V,dy,dm,b1,cN,W,b0,co,dn,dk,db,dD],p [g,b,h,c,d,r,f,w,D,o,z,x,b4,i,y,l,cy,b3,gW,jK] [4,dg,6000,40,bK,bt,dc,di,V,dy,dm,b1,cN,W,b0,co,dn,dk,db,dD],p [g,q,b,c,d,r,f,D,o,z,x,b4,i,y,l,cy,fh,jL,b3,gX] [12,36762424396,cr,bi,bF,bO,bc,bl,29343976458,42076211744,bk,fo,bm,bj,cq,29343958458,18000,17176081730,157752210696,ft],p [g,b,h,c,d,r,f,w,D,o,z,x,b4,i,y,l,cy,b3,gb,jM] [4,dg,6000,40,bK,bt,dc,di,V,9982174564,dm,b1,cN,W,b0,co,dn,dk,db,17778652964],p [g,q,e,b,c,d,r,f,D,o,b7,z,x,b4,i,y,l,jN,bo,bx] [12,24725404488,46563629128,cr,bi,bF,bO,bc,bl,12189698198,46563665128,42119818684,bk,fo,bm,bj,cq,65410410,-75066060944,12124287788],p [g,be,c,d,r,f,D,I,d7,cp,o,z,x,b4,i,y,l,gP,b3,ff] [20,9599733404,bB,bz,bM,bC,bP,218034700,23954786480,17774314412,44490311624,22728847808,bE,-5352652869,bA,bD,cn,246042704,192069166216,106920842856],p [g,t,e,h,c,d,r,w,D,I,bg,d7,o,z,x,b4,i,y,l,gQ] [12,376490472984,99608500192,cr,bi,bF,bO,bc,bl,ft,92707469456,7117546544,-87572589528,-185874942944,bk,34196955459,bm,bj,cq,110184506580],p [g,q,e,b,h,c,dH,cF,w,D,I,o,z,x,b4,i,y,U,fd,jO] [36,15246464440,93449525016,164386241508,92058807516,360,43647376788,11571931008,eT,fs,392462460,13222413720,-18519315904,f5,1508582703,eN,eX,6552,eJ,49092705104],p [g,bv,M,q,e,b,c,dO,B,cF,bb,w,D,I,d7,o,b7,z,x,jP] [36,eN,eX,fC,fH,fG,360,eJ,fX,fD,fu,eT,fs,23072172723,fQ,fy,fO,146377075680,f5,29409490719],p [g,bv,M,q,e,b,h,c,d,B,bb,f,D,I,d7,cp,o,b7,fe,x] [14,933281048,1683855796,10112423614,67840569654,68133604472,8276442506,140,734578558,2938316780,7647775758,1469156990,722826538,5681575270,6921965733,11659291599,1458829842,7203246245,4073043912,2793390600]]
@[reducible] def c15:List FQ.C:=[p [g,j,q,t,e,be,b,h,c,d,r,bb,f,I,bq,cG,y,es,gY,gZ,fi] [30,fq,fT,fP,fv,fN,fx,fW,300,ea,fU,eL,fL,27406132833,70612838142,fR,3608262420,fE,13655206929,fS,fz],p [g,j,q,t,e,b,h,c,d,dH,B,bb,w,I,bq,cG,i,et,gY,gZ,fj] [3,dx,6148645917,657459565,20218046412,da,cK,30,cz,3971969208,dY,ct,ct,7437141750,15410667755,cQ,dz,dB,4857538721,dC,f0],p [g,j,q,t,e,be,b,h,c,d,r,bb,f,I,bq,cG,et,h0,h1,h2,fi] [30,fq,fT,fP,fv,fN,fx,fW,300,ea,fU,eL,fL,49288261284,70612838142,fR,3608262420,12046832469,fE,fS,fz],p [g,j,q,t,e,b,h,c,d,dH,B,bb,w,I,bq,cG,h0,h1,cm,h2,fj] [3,dx,6148645917,657459565,20218046412,da,cK,30,cz,3971969208,dY,ct,ct,5972499121,15410667755,cQ,f0,dz,dB,dC,f0],p [g,j,q,t,e,be,b,h,c,d,r,bb,f,I,bq,cG,es,h3,jR,dP,fi] [30,fq,fT,fP,fv,fN,fx,fW,300,ea,fU,eL,fL,67170613815,70612838142,fR,fE,13655206929,3608262420,fS,fz],p [g,j,q,t,e,b,h,c,d,dH,B,bb,w,I,bq,cG,es,et,h3,dP,fj] [3,dx,6148645917,657459565,20218046412,da,cK,30,cz,3971969208,dY,ct,ct,4107878900,15410667755,cQ,dz,dB,4657549925,dC,f0],p [g,q,t,e,be,b,h,c,d,r,bb,f,D,I,cG,y,es,et,h4,h5,fi] [30,fT,fP,fv,fN,fx,fW,300,ea,fU,eL,fL,fq,132239184225,fR,1924729491,fE,1683532929,80889703392,fS,fz],p [g,q,e,b,h,c,d,dq,B,bb,gN,w,D,I,cG,jT,es,et,h4,h5,fj] [6,747098011,34538501140,32959516018,9781325486,60,314819382,3606255407,1259278620,dL,7943938416,dL,dT,4094306310,2474878882,2291336277,dX,e1,5193648360,dR,3515964876]]
end _F559_0
private theorem _k0:FQ.allOk 1 _F559_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F559_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F559_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F559_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F559_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F559_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 9 _F559_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 10 _F559_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 17 _F559_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 18 _F559_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 18 _F559_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 19 _F559_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 19 _F559_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 19 _F559_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 19 _F559_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 20 _F559_0.c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem wide71PriceProofP6463x341r1gen71 {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F0:=h.pay.pole.1;have F3:=h.pay.pos;have F4:=h.q.he.1;have F6:=h.q.hv.1;have F7:=h.q.hv.2;have F8:=h.q.hc;have F9:=h.q.hL;have G1:=h.q.hr;have G3:=h.q.hX;have G5:=h.limit;have G6:=h.cz;have G7:=h.bi;have G9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q5,y8,t4⟩|⟨q3,q5,y8,t4,w7⟩|⟨q3,q5⟩|⟨q3,q5,y8⟩|⟨q3,q5⟩|⟨q3,q5,y8⟩|⟨q3,q5,y8⟩|⟨q3,q5⟩
  ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·exact FQ.g17 _k8 0 F8 F4 F6 F7 G7 G9 G6 F3 av ay ezr q3 q5 y8 t4 q0 q1
    ·rcases step53 k (-1) with q2|q2
     ·exact FQ.g17 _k8 1 F8 F6 F7 G1 G9 G6 F3 un yn ezr q3 q5 y8 t4 q1 q2
     ·rcases h.vCases with q4|⟨q4,o9,t2,t8,x3,m3⟩
      ·exact FQ.g17 _k8 2 F8 G7 G6 F3 un yn ez ezr erz q3 q5 y8 t4 q1 q2 q4
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       exact False.elim (FQ.f1 _k0 0 q0 x3)
   ·rcases step53 k (-1) with q1|q1
    ·exact FQ.g17 _k8 3 F8 F6 F7 G1 G9 G6 F3 ut yn ez q3 q5 y8 t4 q0 q1
    ·rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
     ·rcases step53 e (0) with q4|q4
      ·exact FQ.g17 _k8 4 F8 G1 G7 G9 G6 F3 ut yn q3 q5 y8 t4 q0 q1 q2 q4
      ·exact FQ.g17 _k8 5 F8 F6 G7 G6 F3 re ut yn ez erz q3 q5 y8 t4 q0 q4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact FQ.g17 _k8 6 F8 h.q.hi G7 G6 F3 F0 yn q3 q5 y8 t4 q6 q2 y1 w1 ve vr
   ·exact FQ.g17 _k8 7 F8 F7 G7 G9 G6 F3 F0 un yn ez ezr q3 q5 y8 t4 q6 q9
   ·exact FQ.g17 _k8 8 F8 F7 G7 G9 G6 F3 ut av yn erz q3 q5 y8 t4 q0 q6 q9
   ·exact FQ.g17 _k8 7 F8 F7 G7 G9 G6 F3 F0 un yn ez ezr q3 q5 y8 t4 q6 q9
   ·exact FQ.g17 _k8 9 F8 F7 G7 G9 G6 ut yn ez erz q3 q5 y8 t4 q0 q6 q9 y3
   ·exact FQ.g17 _k8 10 F8 F7 G7 G9 G6 ut yn ez ezr q3 q5 y8 t4 q0 q6 q9 y3
  ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·exact FQ.g18 _k9 0 F8 F4 F6 F7 G7 G9 F3 av ay hmin ezr q3 q5 y8 t4 w7 q0 q1
    ·rcases step53 k (-1) with q2|q2
     ·exact FQ.g18 _k9 1 F8 F6 F7 G1 G9 F3 un yn hmin ezr q3 q5 y8 t4 w7 q1 q2
     ·rcases h.vCases with q4|⟨q4,o9,t2,t8,x3,m3⟩
      ·exact FQ.g18 _k9 2 F8 G7 F3 un yn hmin ez ezr erz q3 q5 y8 t4 w7 q1 q2 q4
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       exact False.elim (FQ.f1 _k0 0 q0 x3)
   ·rcases step53 k (-1) with q1|q1
    ·exact FQ.g18 _k9 3 F8 F6 F7 G1 G9 F3 ut yn hmin ez q3 q5 y8 t4 w7 q0 q1
    ·rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
     ·rcases step53 e (0) with q4|q4
      ·exact FQ.g18 _k9 4 F8 G1 G7 G9 F3 ut yn hmin q3 q5 y8 t4 w7 q0 q1 q2 q4
      ·exact FQ.g18 _k9 5 F8 F6 G7 F3 re ut yn hmin ez erz q3 q5 y8 t4 w7 q0 q4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact FQ.g18 _k9 6 F8 h.q.hi G7 F3 F0 yn hmin q3 q5 y8 t4 w7 q6 q2 y1 w1 ve vr
   ·exact FQ.g18 _k9 7 F8 F7 G7 G9 F3 F0 un yn hmin ez ezr q3 q5 y8 t4 w7 q6 q9
   ·exact FQ.g18 _k9 8 F8 F7 G7 G9 F3 ut av yn hmin erz q3 q5 y8 t4 w7 q0 q6 q9
   ·exact FQ.g18 _k9 7 F8 F7 G7 G9 F3 F0 un yn hmin ez ezr q3 q5 y8 t4 w7 q6 q9
   ·exact FQ.g18 _k9 9 F8 F7 G7 G9 ut yn hmin ez erz q3 q5 y8 t4 w7 q0 q6 q9 y3
   ·exact FQ.g18 _k9 10 F8 F7 G7 G9 ut yn hmin ez ezr q3 q5 y8 t4 w7 q0 q6 q9 y3
  ·rcases h.noGPay with q0|⟨q0,q6⟩|q0
   ·exact False.elim (FQ.f9 _k6 0 F4 F6 F7 h.b0 G9 hmin az hz.hw q3 q0)
   ·rcases h.cash67 with q1|⟨q1,q7⟩
    ·exact False.elim (FQ.f1 _k0 0 q0 q1)
    ·exact FQ.g18 _k9 11 F8 F9 G3 F4 F7 G7 G6 un yn hmin ezr erz az hz.hw q3 q5 q0 q7
   ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩
    ·rcases h.cash67 with q2|⟨q2,y1⟩
     ·exact False.elim (FQ.f1 _k0 0 q1 q2)
     ·exact FQ.g18 _k9 11 F8 F9 G3 F4 F7 G7 G6 un yn hmin ezr erz az hz.hw q3 q5 q1 y1
    ·exact FQ.g18 _k9 12 F8 F9 G3 F7 G7 G6 G5 F0 un uv ay hmin ez ezr q3 q5 q0 q7
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,y1⟩|q2|q2|q2
     ·exact False.elim (FQ.f1 _k0 1 q1 q2)
     ·exact False.elim (FQ.f3 _k2 0 q7 q2)
     ·exact FQ.g18 _k9 13 F8 F9 G3 F4 F7 G7 G6 F0 un yn hmin ezr erz hz.hw q3 q5 y4 q2
     ·exact FQ.g18 _k9 14 F8 F9 G3 F4 F6 F7 G1 G7 G6 G5 ut ay hmin erz q3 q5 q1 q2
     ·exact FQ.g18 _k9 15 F8 F9 G3 F4 F6 G1 G7 G6 G5 ut ay hmin ez erz q3 q5 q1 q2
     ·exact FQ.g18 _k9 16 F8 F9 G3 F4 F6 F7 G1 G7 G6 ut yn hmin erz q3 q5 q1 y6 q2
     ·exact FQ.g18 _k9 17 F8 F9 G3 F4 F6 F7 G7 G6 G5 F0 un ay hmin ezr erz q3 q5 q2
     ·exact FQ.g18 _k9 18 F8 F9 G3 F4 F6 F7 G1 G7 G6 ut yn ay hmin erz q3 q5 q1 q2
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,y1⟩|q2|q2|q2
     ·exact False.elim (FQ.f1 _k0 1 q1 q2)
     ·exact False.elim (FQ.f3 _k2 0 q7 q2)
     ·exact FQ.g18 _k9 19 F8 F9 G3 F4 F7 G7 G6 F0 un yn hmin ezr erz hz.hw q3 q5 y4 q2
     ·exact FQ.g18 _k9 20 F8 F9 G3 F4 F6 G1 G7 G6 G5 ut ay hmin ez erz q3 q5 q1 q2
     ·exact FQ.g18 _k9 21 F8 F9 G3 F4 F6 F7 G1 G7 G6 G5 ut ay hmin erz q3 q5 q1 q2
     ·exact FQ.g18 _k9 22 F8 F9 G3 F4 F6 F7 G1 G7 G6 ut ay hmin erz q3 q5 q1 y4 q2
     ·exact FQ.g18 _k9 23 F8 F9 G3 F4 F6 F7 G1 G7 G6 G5 ut ay hmin erz q3 q5 q1 q2
     ·exact FQ.g18 _k9 24 F8 F9 G3 F4 F6 F7 G7 G6 F0 un ay hmin ezr erz q3 q5 y4 q2
    ·exact FQ.g18 _k9 25 F8 F9 G3 F4 F6 F7 G1 G7 G6 ut yn hmin erz q3 q5 q1 y6 y4
    ·rcases h.alignedZero73 q1 q7 with ⟨q2,alignedPay⟩|⟨⟨q2,y1⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
     ·rcases alignedPay with q4|q4
      ·exact FQ.g18 _k9 26 F8 F9 G3 F4 F6 G7 G6 F0 un yn hmin ez ezr erz q3 q5 y4 q4
      ·exact FQ.g18 _k9 27 F8 F9 G3 F4 F7 G7 G6 G5 F0 ut ay hmin ezr erz hz.hw q3 q5 q4
     ·rcases alignedPay with q4|⟨q4,o9⟩
      ·exact FQ.g18 _k9 28 F8 F9 G3 F4 F7 G7 G6 F0 re un yn hmin ezr erz q3 q5 y4 q4
      ·exact FQ.g18 _k9 29 F8 F9 G3 F4 F7 G1 G7 G6 G5 ut ay hmin erz hz.hw q3 q5 q1 q4
     ·exact FQ.g18 _k9 30 F8 F9 G3 F4 F6 F7 G1 G7 G6 ut ay hmin erz q3 q5 q1 y4 q2
     ·rcases alignedPay with q4|q4
      ·exact FQ.g18 _k9 31 F8 F9 G3 F4 F7 G7 G6 F0 re un yn hmin ezr hz.hw q3 q5 y4 q4
      ·exact FQ.g18 _k10 0 F8 F9 G3 F4 F7 G1 G7 G6 G5 ut ay hmin erz hz.hw q3 q5 q1 q4
     ·exact FQ.g18 _k10 1 F8 F9 G3 F4 F7 G7 G6 F0 un ay hmin ezr erz hz.hw q3 q5 y4 q2
    ·rcases h.alignedZero73 q1 q7 with ⟨q2,alignedPay⟩|⟨⟨q2,y1⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
     ·rcases alignedPay with q4|q4
      ·exact FQ.g18 _k10 2 F8 F9 G3 F4 G7 G6 re ut yn hmin ez ezr erz q3 q5 q1 y4 q4
      ·exact FQ.g18 _k9 14 F8 F9 G3 F4 F6 F7 G1 G7 G6 G5 ut ay hmin erz q3 q5 q1 q4
     ·rcases alignedPay with q4|⟨q4,o9⟩
      ·exact FQ.g18 _k10 3 F8 F9 G3 F4 F7 G7 G6 F0 re un yn hmin ezr hz.hw q3 q5 y4 q4
      ·exact FQ.g18 _k9 29 F8 F9 G3 F4 F7 G1 G7 G6 G5 ut ay hmin erz hz.hw q3 q5 q1 q4
     ·exact FQ.g18 _k10 4 F8 F9 G3 F4 F6 F7 G1 G7 G6 ut ay hmin erz q3 q5 q1 y4 q2
     ·rcases alignedPay with q4|q4
      ·exact FQ.g18 _k10 5 F8 F9 G3 F4 F7 G7 G6 re ut yn hmin ezr erz q3 q5 q1 y4 q4
      ·exact FQ.g18 _k10 0 F8 F9 G3 F4 F7 G1 G7 G6 G5 ut ay hmin erz hz.hw q3 q5 q1 q4
     ·exact FQ.g18 _k10 6 F8 F9 G3 F4 F7 G7 G6 F0 un ay hmin ezr erz hz.hw q3 q5 y4 q2
  ·exact FQ.g18 _k10 7 F8 F9 G3 F4 F7 G7 h.pay.floor un yn rb hmin ezr erz az hz.hw q3 q5 y8
  ·exact FQ.g18 _k10 8 F8 F9 G3 F4 F7 G7 G6 h.pay.floor un av yn rb hmin ezr erz hz.hw q3 q5
  ·exact FQ.g18 _k10 9 F8 F9 F7 G7 G9 G6 F3 ut uk yn hmin ez kz kwz q3 q5 y8
  ·exact FQ.g18 _k10 10 F8 F9 G3 F7 G7 G9 F3 ut uk yn hmin ez kz kwz q3 q5 y8
  ·rcases splitMultiple53 hwke (by decide) (-1) with q0|q0
   ·exact False.elim (FQ.f5 _k4 0 F6 ez kwz q0)
   ·exact FQ.g18 _k10 11 F8 F9 G3 F4 F7 G7 G9 G6 F3 ut uv av ay hmin kz q3 q5 q0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F0:=h.pay.pole.1;have F3:=h.pay.pos;have F5:=h.q.he.2;have F6:=h.q.hv.1;have F7:=h.q.hv.2;have F8:=h.q.hc;have F9:=h.q.hL;have G3:=h.q.hX;have G6:=h.cz;have G7:=h.bi;have G9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q5⟩|⟨q3,q5,y8⟩|⟨q3,q5,y8⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·exact FQ.g19 _k11 0 F8 F9 G3 F5 F7 h.q.hK G7 G9 G6 F3 F0 uv uk yn hmin hg q5 q0
   ·exact FQ.g19 _k11 1 F8 F9 G3 F5 F6 F7 h.q.ha G7 G9 G6 F3 F0 av yn hmin hg q3 q5 q0
  ·rcases hf with q0|q0
   ·exact FQ.g19 _k11 2 F8 F9 G3 F5 F6 F7 G7 G9 G6 F3 um ut av ay hmin hg q5 y8 q0
   ·exact FQ.g19 _k11 3 F8 F9 G3 F5 F6 F7 h.q.ha G7 G9 G6 F3 F0 av yn hmin hg q5 y8 q0
  ·rcases hf with q0|q0
   ·exact FQ.g19 _k11 4 F8 G3 F5 F6 F7 G7 G9 G6 F3 um ut av ay hmin hg q3 q5 y8 q0
   ·rcases h.vCases with q1|⟨q1,q7,y6,y4,w4,t5⟩
    ·exact FQ.g19 _k11 5 G3 F5 G7 G6 F3 ut av yn cm hmin ef gr her hw q3 q5 y8 q0 q1
    ·rcases step53 r (129) with q2|q2
     ·exact False.elim (FQ.f6 _k5 0 hmin hg q3 q0 q7 y4 q2)
     ·rcases splitMultiple53 h.hd (by decide) (8) with q4|q4
      ·rcases h.bucket hg with y0|⟨y0,t9⟩|⟨y0,t9⟩|⟨y0,t9⟩
       ·exact FQ.g19 _k11 6 F8 G3 F5 F7 G7 G9 G6 F3 F0 yn q3 q5 y8 q1 t5 q2 q4 y0
       ·exact FQ.g19 _k11 7 G3 F5 F7 G7 G9 G6 F3 F0 yn hmin q3 q5 y8 q0 q1 q7 t5 y0 t9
       ·exact FQ.g19 _k11 8 G3 F5 F7 G7 G9 G6 F3 F0 yn hmin q3 q5 y8 q0 q1 q7 t5 y0 t9
       ·exact FQ.g19 _k11 9 G3 F5 F7 G7 G9 G6 F3 F0 yn hmin q3 q5 y8 q0 q1 q7 t5 y0 t9
      ·rcases step53 r (145) with y0|y0
       ·exact False.elim (FQ.f6 _k5 1 hg q3 q0 q7 y4 q4 y0)
       ·rcases splitMultiple53 h.hd (by decide) (9) with y5|y5
        ·rcases h.bucket hg with t1|⟨t1,m9⟩|⟨t1,m9⟩|⟨t1,m9⟩
         ·exact FQ.g19 _k11 10 F8 G3 F5 F7 G7 G9 G6 F3 F0 yn q3 q5 y8 q1 t5 y0 y5 t1
         ·exact FQ.g19 _k11 11 G3 F5 F7 G7 G9 G6 F3 F0 yn q3 q5 y8 q0 q1 q7 t5 q4 t1 m9
         ·exact FQ.g19 _k11 12 G3 F5 F7 G7 G9 G6 F3 F0 yn q3 q5 y8 q0 q1 q7 t5 q4 t1 m9
         ·exact FQ.g19 _k11 13 G3 F5 F7 G7 G9 G6 F3 F0 yn q3 q5 y8 q0 q1 q7 t5 q4 t1 m9
        ·rcases step53 r (161) with t1|t1
         ·exact False.elim (FQ.f6 _k5 2 hg q3 q0 q7 y4 y5 t1)
         ·rcases splitMultiple53 h.hd (by decide) (10) with t7|t7
          ·rcases h.bucket hg with t6|⟨t6,x8⟩|⟨t6,x8⟩|⟨t6,x8⟩
           ·exact FQ.g19 _k11 14 F8 G3 F5 F7 G7 G9 G6 F3 F0 yn q3 q5 y8 q1 t5 t1 t7 t6
           ·exact FQ.g19 _k11 15 G3 F5 F7 G7 G9 G6 F3 F0 yn q3 q5 y8 q0 q1 q7 t5 y5 t6 x8
           ·exact FQ.g19 _k11 16 G3 F5 F7 G7 G9 G6 F3 F0 yn q3 q5 y8 q0 q1 q7 t5 y5 t6 x8
           ·exact FQ.g19 _k11 17 G3 F5 F7 G7 G9 G6 F3 F0 yn q3 q5 y8 q0 q1 q7 t5 y5 t6 x8
          ·rcases step53 r (177) with t6|t6
           ·exact False.elim (FQ.f6 _k5 3 hg q3 q0 q7 y4 t7 t6)
           ·rcases splitMultiple53 h.hd (by decide) (11) with w6|w6
            ·exact FQ.g19 _k11 18 G3 F5 F7 G7 G9 G6 F3 F0 yn cm q3 q5 y8 q0 q1 q7 t5 t6 w6
            ·rcases step53 r (193) with m4|m4
             ·exact False.elim (FQ.f6 _k5 4 hg q3 q0 q7 y4 w6 m4)
             ·rcases splitMultiple53 h.hd (by decide) (12) with w8|w8
              ·exact FQ.g19 _k11 19 G3 F5 F7 G7 G9 G6 F3 F0 yn cm q3 q5 y8 q0 q1 q7 t5 m4 w8
              ·rcases step53 r (209) with m5|m5
               ·exact False.elim (FQ.f6 _k5 5 hg q3 q0 q7 y4 w8 m5)
               ·rcases splitMultiple53 h.hd (by decide) (13) with w9|w9
                ·exact FQ.g19 _k11 20 G3 F5 F7 G7 G9 G6 F3 F0 yn cm q3 q5 y8 q0 q1 q7 t5 m5 w9
                ·rcases step53 r (225) with m6|m6
                 ·exact False.elim (FQ.f6 _k5 6 hg q3 q0 q7 y4 w9 m6)
                 ·rcases splitMultiple53 h.hd (by decide) (14) with m0|m0
                  ·exact FQ.g19 _k11 21 G3 F5 F7 G7 G9 G6 F3 F0 yn cm q3 q5 y8 q0 q1 q7 t5 m6 m0
                  ·rcases step53 r (241) with m7|m7
                   ·exact False.elim (FQ.f6 _k5 7 hg q3 q0 q7 y4 m0 m7)
                   ·rcases splitMultiple53 h.hd (by decide) (15) with m1|m1
                    ·exact FQ.g19 _k11 22 G3 F5 F7 G7 G9 G6 F3 F0 yn cm q3 q5 y8 q0 q1 q7 t5 m7 m1
                    ·rcases step53 r (257) with m8|m8
                     ·exact False.elim (FQ.f6 _k5 8 hg q3 q0 q7 y4 m1 m8)
                     ·rcases splitMultiple53 h.hd (by decide) (16) with m2|m2
                      ·exact FQ.g19 _k11 23 G3 F5 F7 G7 G9 G6 F3 F0 yn cm q3 q5 y8 q0 q1 q7 t5 m8 m2
                      ·exact FQ.g19 _k11 24 F8 G3 F5 F7 G7 G9 G6 F3 F0 yn hg q3 q5 y8 q0 q1 q7 t5 m2
  ·exact FQ.g19 _k11 25 F9 G3 F5 F7 h.b0 G7 G6 F0 h.pay.floor uv av yn cm hmin gr her hw q3 q5
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F0:=h.pay.pole.1;have F3:=h.pay.pos;have F5:=h.q.he.2;have F6:=h.q.hv.1;have F7:=h.q.hv.2;have F8:=h.q.hc;have G6:=h.cz;have G7:=h.bi;have G9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q8|q8
  ·specialize eqn q8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g20 _k15 0 F8 F5 F6 F7 h.q.ha G7 G9 G6 F3 F0 av yn hmin hg hk hX lmu wax0 wax1 q0
    ·exact FQ.g20 _k15 1 F8 F5 F6 F7 G7 G9 G6 F3 um ut av ay hmin hg hk hL xmu wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g20 _k15 2 F8 F5 F6 F7 h.q.ha G7 G9 G6 F3 F0 av yn hmin hg hk xmu wax0 wax1 wax3 q0
    ·exact FQ.g20 _k15 3 F8 F5 F6 F7 G7 G9 G6 F3 um ut av ay hmin hg hk wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g20 _k15 4 F8 F5 F6 F7 h.q.ha G7 G9 G6 F3 F0 av yn hmin hg hk lmu wax0 wax2 wax3 q0
    ·exact FQ.g20 _k15 5 F8 F5 F6 F7 G7 G9 G6 F3 um ut av ay hmin hg hk lmu xmu wax0 wax3 q0
   ·rcases h.vCases with q0|⟨q0,q6,q9,y3,w0,x9⟩
    ·rcases h.uCases with q1|⟨q1,q7,y6,y4,w4⟩
     ·rcases step53 w (1) with q2|q2
      ·rcases step53 e (0) with q4|q4
       ·exact FQ.g19 _k11 26 F8 h.q.hr G7 G6 F3 F0 un uk yn hmin ie hs q8 wax0 wax1 wax2 q0 q4
       ·exact FQ.g19 _k11 27 F8 G7 G9 G6 F3 F0 re yn hmin hk q8 wax0 wax1 wax2 q0 q1 q2 q4
      ·exact FQ.g19 _k11 28 F8 F5 F6 F7 G7 G9 G6 F3 F0 yn hmin hk q8 wax0 wax1 wax2 q1 q2
     ·rcases h.cash67 with q2|⟨q2,y1⟩
      ·exact False.elim (FQ.f1 _k0 0 q7 q2)
      ·exact FQ.g19 _k11 29 F8 F5 F7 G7 G6 uk ue ay hmin hk q8 wax0 wax1 wax2 q0 q1 q7 y6 y1
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exact False.elim (FQ.f2 _k1 0 F5 vr q1)
     ·exact FQ.g19 _k11 30 F8 F7 G7 G9 G6 F3 F0 yn hmin ie hk q8 wax0 wax1 wax2 q0 x9 q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g20 _k15 6 F5 F6 F7 h.q.ha G7 G9 G6 F3 F0 av yn cm hmin hk hX lmu xmu q8 y q0
   ·exact FQ.g20 _k15 7 F5 F7 G7 G9 G6 F3 re ut av ue ay cm hmin hk rv lmu xmu q8 y q0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F0:=h.pay.pole.1;have F2:=h.pay.floor;have F3:=h.pay.pos;have F5:=h.q.he.2;have F6:=h.q.hv.1;have F7:=h.q.hv.2;have F8:=h.q.hc;have F9:=h.q.hL;have G2:=h.q.ha;have G3:=h.q.hX;have G6:=h.cz;have G7:=h.bi;have G9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,y9⟩|⟨q8,y9⟩|⟨q8,y9⟩
  ·specialize one q8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f9 _k6 1 F6 F7 G2 h.b0 G9 hmin hg hw high.eq wax0)
   ·exact False.elim (FQ.f9 _k6 2 F6 F7 G2 h.b0 G9 hmin hg hw high.eq wax0)
   ·rcases h.uCases with q0|⟨q0,q6,q9,y3,w0⟩
    ·rcases step53 b (0) with q1|q1
     ·rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
      ·rcases splitMultiple53 hgre (by decide) (-62) with q4|q4
       ·rcases splitMultiple53 h.hd (by decide) (8) with y0|y0
        ·exact FQ.g19 _k11 31 F8 G3 G9 G6 F3 F0 yn ie la high.eq q8 wax0 wax1 wax2 q0 q1 q2 q4 y0
        ·exact FQ.g19 _k12 0 F8 G3 F5 G2 G9 G6 F3 F0 yn hg la high.eq wax0 wax1 wax2 q0 q1 q2 y0
       ·exact False.elim (FQ.f10 _k7 0 F5 F6 F7 G2 h.b0 G9 hmin hg high.eq wax0 q4)
      ·exact False.elim (FQ.f6 _k5 9 hg hw high.eq wax0 y1 t3)
     ·exact False.elim (FQ.f10 _k7 1 F6 F7 G9 hg ie la hw high.eq wax0 q1)
    ·exact False.elim (FQ.f9 _k6 3 F6 F7 h.b0 G9 hg hw high.eq wax0 q9)
   ·exact FQ.g19 _k12 1 F8 F9 G3 F5 F6 F7 G7 G9 G6 F3 ut av yn hmin hg la high.eq wax0 wax1
   ·rcases h.uCases with q0|⟨q0,q6,q9,y3,w0⟩
    ·rcases splitMultiple53 hgre (by decide) (-25) with q1|q1
     ·rcases splitMultiple53 hgap (by decide) (13) with q2|q2
      ·rcases h.vCases with q4|⟨q4,o9,t2,t8,x3,m3⟩
       ·exact FQ.g19 _k12 2 F8 F7 G7 G9 G6 F3 F0 ay hg ie high.eq wax0 wax1 wax2 wax3 q0 q1 q2 q4
       ·exact FQ.g19 _k12 3 F8 F5 F7 G7 G9 G6 F3 F0 yn hmin hg high.eq wax0 wax1 wax2 wax3 q0 q4 o9
      ·rcases splitMultiple53 h.hd (by decide) (8) with q4|q4
       ·exact False.elim (FQ.f6 _k5 10 high.eq q8 q1 q2 q4)
       ·rcases splitMultiple53 hgre (by decide) (-28) with y0|y0
        ·rcases splitMultiple53 hkpe (by decide) (22) with y5|y5
         ·exact FQ.g19 _k12 4 F8 G7 G9 G6 F3 F0 yn hg ie la high.eq wax0 wax1 wax2 wax3 q0 q4 y0 y5
         ·rcases splitMultiple53 h.hd (by decide) (9) with t1|t1
          ·exact FQ.g19 _k12 5 F8 F5 F7 G7 G9 G6 F3 F0 un uv ay high.eq q8 wax0 wax1 wax2 wax3 y5 t1
          ·exact FQ.g19 _k12 6 F8 F6 F7 G7 G9 G6 F3 F0 yn hg ie la high.eq wax0 wax1 wax2 wax3 q0 t1
        ·exact FQ.g19 _k12 7 F8 F5 F6 F7 G7 G6 F3 F0 yn hg la high.eq wax0 wax1 wax2 wax3 q0 q4 y0
     ·rcases splitMultiple53 hrp (by decide) (-14) with q2|q2
      ·exact FQ.g19 _k12 8 F8 F5 F6 F7 G2 G6 F3 F0 yn hg la high.eq wax0 wax1 wax2 wax3 q0 q1 q2
      ·exact False.elim (FQ.f6 _k5 11 hmin hg high.eq q1 q2)
    ·exact FQ.g19 _k12 9 F8 F5 F6 F7 G7 G9 G6 F3 um ay hmin hg high.eq wax0 wax1 wax2 wax3 q6 q9
   ·rcases h.uCases with q0|⟨q0,q6,q9,y3,w0⟩
    ·rcases splitMultiple53 hrp (by decide) (-20) with q1|q1
     ·rcases splitMultiple53 h.hd (by decide) (8) with q2|q2
      ·exact FQ.g19 _k12 10 F8 F9 F5 F6 F7 G2 G6 F3 F0 yn la high.eq q8 wax0 wax1 wax2 q0 q1 q2
      ·exact FQ.g19 _k12 11 F8 F9 F6 F7 G7 G9 G6 F3 F0 yn hg ie la high.eq wax0 wax1 wax2 q0 q2
     ·exact FQ.g19 _k12 12 F8 F9 F7 G7 G9 G6 F3 F0 un uv av yn hmin hg high.eq wax0 wax1 wax2 q1
    ·exact FQ.g19 _k12 13 F8 F9 F5 F6 F7 G7 G9 G6 F3 um ay hmin hg high.eq wax0 wax1 wax2 q6 q9
   ·exact FQ.g19 _k12 14 F8 G3 F5 F7 G7 G6 F2 ut uv av ay hmin lm high.eq high.w2 q8 wax0 wax1 wax2
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3,w0⟩|⟨q0,q6,q9,y3,w0⟩
     ·rcases h.cash67 with q1|⟨q1,q7⟩
      ·exact False.elim (FQ.f1 _k0 0 q0 q1)
      ·exact FQ.g19 _k12 15 F8 F9 G3 F7 G7 G6 uv ay hmin ie lm high.eq high.w2 high.w5 q8 wax0 wax1 q0 q7
     ·rcases step53 p (1013) with q1|q1
      ·exact FQ.g19 _k12 16 F8 F9 G3 F6 F7 G7 G6 ut yn hmin high.eq q8 wax0 wax1 q0 q6 q9 y3 q1
      ·rcases splitMultiple53 h.hd (by decide) (8) with q2|q2
       ·exact FQ.g19 _k12 17 F8 F9 G3 F5 F6 F7 G7 G6 ut yn high.eq high.w2 q8 wax0 y7 q0 q9 q1 q2
       ·exact FQ.g19 _k12 18 F8 F9 G3 F6 F7 G7 G6 ut yn high.eq high.w2 q8 wax0 wax1 q0 q6 q9 y3 q2
     ·rcases h.vCases with q1|⟨q1,q7,y6,y4,w4,t5⟩
      ·exact FQ.g19 _k12 19 F8 F9 G3 F5 G2 G7 G6 ut yn hmin lm high.eq q8 wax0 wax1 q0 q6 y3 q1
      ·exact False.elim (FQ.f6 _k5 12 F5 h.q.hi high.w2 q9 q1 q7)
     ·exact FQ.g19 _k12 20 F8 F9 G3 F7 G7 G6 ut ay hmin ie lm high.eq q8 wax0 wax1 q0 q6 q9 y3
     ·exact FQ.g19 _k12 20 F8 F9 G3 F7 G7 G6 ut ay hmin ie lm high.eq q8 wax0 wax1 q0 q6 q9 y3
    ·exact FQ.g19 _k12 21 F8 F9 G3 F5 F7 G7 G6 F2 ut uv av ay hmin lm high.eq high.w2 q8 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q8 with q0|⟨q0,q6⟩|q0
   ·exact FQ.g19 _k12 22 F9 G3 F5 F6 F7 G7 G9 G6 F3 ut av yn hmin la high.eq q8 y9 y q0
   ·exact FQ.g19 _k12 23 G3 F5 F6 F7 G7 G9 G6 F3 ut av yn hmin la high.eq q8 y9 y q0 q6
   ·exact FQ.g19 _k12 24 F9 G3 F5 F7 G7 G6 F2 ut uv av ay hmin lm high.eq high.w2 q8 y9 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q8 with q0|⟨q0,q6,q9⟩|q0
   ·exact FQ.g19 _k12 25 F9 G3 F5 F6 F7 G7 G9 G6 F3 ut av yn cm hmin la high.eq q8 y q0
   ·rcases h.uCases with q1|⟨q1,q7,y6,y4,w4⟩
    ·rcases h.mains60 high with ⟨q2,y1⟩|⟨q2,y1,t0,t3⟩|⟨q2,y1,t0,t3⟩|⟨q2,y1,t0,t3,w3⟩|⟨q2,y1,t0,t3,w3⟩
     ·rcases splitMultiple53 hkpe (by decide) (64) with q4|q4
      ·exact FQ.g19 _k12 26 F6 G2 G7 G9 G6 F3 yn cm hmin ie high.eq high.w2 q8 y q6 q9 q1 q2 q4
      ·rcases splitMultiple53 h.hd (by decide) (8) with y0|y0
       ·rcases h.vCases with y5|⟨y5,x0,k4,k5,k1,k6⟩
        ·exact FQ.g19 _k12 27 F5 F7 G7 G9 G6 F3 ay high.eq q8 y9 y q0 q6 q9 q1 q2 q4 y0 y5
        ·exact False.elim (FQ.f1 _k0 0 q2 k1)
       ·rcases splitMultiple53 hkpe (by decide) (72) with y5|y5
        ·exact FQ.g19 _k12 28 F6 G2 G7 G9 G6 F3 yn cm ie high.eq high.w2 q8 y q6 q9 q1 q2 y0 y5
        ·rcases splitMultiple53 h.hd (by decide) (9) with t1|t1
         ·rcases h.vCases with t7|⟨t7,p9,r0,r1,k7,r2⟩
          ·exact FQ.g19 _k12 29 F5 F7 G7 G9 G6 F3 ay high.eq q8 y9 y q0 q6 q9 q1 q2 y5 t1 t7
          ·exact False.elim (FQ.f1 _k0 0 q2 k7)
         ·rcases splitMultiple53 hkpe (by decide) (80) with t7|t7
          ·exact FQ.g19 _k12 30 F6 G2 G7 G9 G6 F3 yn cm ie high.eq high.w2 q8 y q6 q9 q1 q2 t1 t7
          ·rcases splitMultiple53 h.hd (by decide) (10) with t6|t6
           ·rcases h.vCases with w6|⟨w6,r3,r4,r5,k8,r6⟩
            ·exact FQ.g19 _k12 31 F5 F7 G7 G9 G6 F3 ay high.eq q8 y9 y q0 q6 q9 q1 q2 t7 t6 w6
            ·exact False.elim (FQ.f1 _k0 0 q2 k8)
           ·rcases splitMultiple53 hkpe (by decide) (88) with w6|w6
            ·exact FQ.g19 _k13 0 F6 G2 G7 G9 G6 F3 yn cm ie high.eq high.w2 q8 y q6 q9 q1 q2 t6 w6
            ·rcases splitMultiple53 h.hd (by decide) (11) with m4|m4
             ·rcases h.vCases with w8|⟨w8,r7,r8,r9,k9,n0⟩
              ·exact FQ.g19 _k13 1 F5 F7 G7 G9 G6 F3 ay high.eq q8 y9 y q0 q6 q9 q1 q2 w6 m4 w8
              ·exact False.elim (FQ.f1 _k0 0 q2 k9)
             ·rcases splitMultiple53 hkpe (by decide) (96) with w8|w8
              ·exact FQ.g19 _k13 2 F6 G2 G7 G9 G6 F3 yn cm ie high.eq high.w2 q8 y q6 q9 q1 q2 m4 w8
              ·rcases splitMultiple53 h.hd (by decide) (12) with m5|m5
               ·rcases h.vCases with w9|⟨w9,n1,n2,n3,p0,n4⟩
                ·exact FQ.g19 _k13 3 F5 F7 G7 G9 G6 F3 ay high.eq q8 y9 y q0 q6 q9 q1 q2 w8 m5 w9
                ·exact False.elim (FQ.f1 _k0 0 q2 p0)
               ·rcases splitMultiple53 hkpe (by decide) (104) with w9|w9
                ·exact FQ.g19 _k13 4 F6 G2 G7 G9 G6 F3 yn cm ie high.eq high.w2 q8 y q6 q9 q1 q2 m5 w9
                ·rcases splitMultiple53 h.hd (by decide) (13) with m6|m6
                 ·rcases h.vCases with m0|⟨m0,n5,n6,n7,p1,n8⟩
                  ·exact FQ.g19 _k13 5 F5 F7 G7 G9 G6 F3 ay high.eq q8 y9 y q0 q6 q9 q1 q2 w9 m6 m0
                  ·exact False.elim (FQ.f1 _k0 0 q2 p1)
                 ·rcases splitMultiple53 hkpe (by decide) (112) with m0|m0
                  ·exact FQ.g19 _k13 6 F6 G2 G7 G9 G6 F3 yn cm ie high.eq high.w2 q8 y q6 q9 q1 q2 m6 m0
                  ·rcases splitMultiple53 h.hd (by decide) (14) with m7|m7
                   ·rcases h.vCases with m1|⟨m1,n9,Q0,Q1,p2,Q2⟩
                    ·exact FQ.g19 _k13 7 F5 F7 G7 G9 G6 F3 ay high.eq q8 y9 y q0 q6 q9 q1 q2 m0 m7 m1
                    ·exact False.elim (FQ.f1 _k0 0 q2 p2)
                   ·rcases splitMultiple53 hkpe (by decide) (120) with m1|m1
                    ·exact FQ.g19 _k13 8 F6 G2 G7 G9 G6 F3 yn cm ie high.eq high.w2 q8 y q6 q9 q1 q2 m7 m1
                    ·rcases splitMultiple53 h.hd (by decide) (15) with m8|m8
                     ·rcases h.vCases with m2|⟨m2,Q3,Q4,Q5,p3,Q6⟩
                      ·exact FQ.g19 _k13 9 F5 F7 G7 G9 G6 F3 ay high.eq q8 y9 y q0 q6 q9 q1 q2 m1 m8 m2
                      ·exact False.elim (FQ.f1 _k0 0 q2 p3)
                     ·rcases splitMultiple53 hkpe (by decide) (128) with m2|m2
                      ·exact FQ.g19 _k13 10 F6 G2 G7 G9 G6 F3 yn cm ie high.eq high.w2 q8 y q6 q9 q1 q2 m8 m2
                      ·rcases splitMultiple53 h.hd (by decide) (16) with x4|x4
                       ·rcases h.vCases with x1|⟨x1,Q7,Q8,Q9,p4,J0⟩
                        ·exact FQ.g19 _k13 11 F5 F7 G7 G9 G6 F3 ay high.eq q8 y9 y q0 q6 q9 q1 q2 m2 x4 x1
                        ·exact False.elim (FQ.f1 _k0 0 q2 p4)
                       ·rcases splitMultiple53 hkpe (by decide) (136) with x1|x1
                        ·exact FQ.g19 _k13 12 F6 G2 G7 G9 G6 F3 yn cm ie high.eq high.w2 q8 y q6 q9 q1 q2 x4 x1
                        ·rcases splitMultiple53 h.hd (by decide) (17) with x5|x5
                         ·rcases h.vCases with x2|⟨x2,J1,J2,J3,p5,J4⟩
                          ·exact FQ.g19 _k13 13 F5 F7 G7 G9 G6 F3 ay high.eq q8 y9 y q0 q6 q9 q1 q2 x1 x5 x2
                          ·exact False.elim (FQ.f1 _k0 0 q2 p5)
                         ·rcases splitMultiple53 hkpe (by decide) (144) with x2|x2
                          ·exact FQ.g19 _k13 14 F6 G2 G7 G9 G6 F3 yn cm ie high.eq high.w2 q8 y q6 q9 q1 q2 x5 x2
                          ·rcases splitMultiple53 h.hd (by decide) (18) with x6|x6
                           ·rcases h.vCases with x7|⟨x7,J5,J6,J7,p6,J8⟩
                            ·exact FQ.g19 _k13 15 F5 F7 G7 G9 G6 F3 ay high.eq q8 y9 y q0 q6 q9 q1 q2 x2 x6 x7
                            ·exact False.elim (FQ.f1 _k0 0 q2 p6)
                           ·rcases splitMultiple53 hkpe (by decide) (152) with x7|x7
                            ·exact FQ.g19 _k13 16 F6 G2 G7 G9 G6 F3 yn cm ie high.eq high.w2 q8 y q6 q9 q1 q2 x6 x7
                            ·rcases splitMultiple53 h.hd (by decide) (19) with u0|u0
                             ·exact FQ.g19 _k13 17 F5 F7 G7 G9 G6 F3 ay high.eq high.w2 q8 y9 y q0 q6 q9 q1 y1 x7 u0
                             ·rcases splitMultiple53 hkpe (by decide) (160) with u1|u1
                              ·exact FQ.g19 _k13 18 F6 G2 G7 G9 G6 F3 yn cm ie high.eq high.w2 q8 y q6 q9 q1 q2 u0 u1
                              ·rcases splitMultiple53 h.hd (by decide) (20) with u2|u2
                               ·exact FQ.g19 _k13 19 F5 F7 G7 G9 G6 F3 ay high.eq high.w2 q8 y9 y q0 q6 q9 q1 y1 u1 u2
                               ·rcases splitMultiple53 hkpe (by decide) (168) with u3|u3
                                ·exact FQ.g19 _k13 20 F6 G2 G7 G9 G6 F3 yn cm ie high.eq high.w2 q8 y q6 q9 q1 q2 u2 u3
                                ·rcases splitMultiple53 h.hd (by decide) (21) with u4|u4
                                 ·exact FQ.g19 _k13 21 F5 F7 G7 G9 G6 F3 ay high.eq high.w2 q8 y9 y q0 q6 q9 q1 y1 u3 u4
                                 ·rcases splitMultiple53 hkpe (by decide) (176) with u5|u5
                                  ·exact FQ.g19 _k13 22 F6 G2 G7 G9 G6 F3 yn cm ie high.eq high.w2 q8 y q6 q9 q1 q2 u4 u5
                                  ·rcases splitMultiple53 h.hd (by decide) (22) with u6|u6
                                   ·exact FQ.g19 _k13 23 F5 F7 G7 G9 G6 F3 ay high.eq high.w2 q8 y9 y q0 q6 q9 q1 y1 u5 u6
                                   ·rcases splitMultiple53 hkpe (by decide) (184) with u7|u7
                                    ·exact FQ.g19 _k13 24 F6 G2 G7 G9 G6 F3 yn cm ie high.eq high.w2 q8 y q6 q9 q1 q2 u6 u7
                                    ·rcases splitMultiple53 h.hd (by decide) (23) with u8|u8
                                     ·exact FQ.g19 _k13 25 F5 F7 G7 G9 G6 F3 ay high.eq high.w2 q8 y9 y q0 q6 q9 q1 y1 u7 u8
                                     ·rcases splitMultiple53 hkpe (by decide) (192) with u9|u9
                                      ·exact FQ.g19 _k13 26 F6 G2 G7 G9 G6 F3 yn cm ie high.eq high.w2 q8 y q6 q9 q1 q2 u8 u9
                                      ·exact FQ.g19 _k13 27 F6 F7 G7 G9 G6 F3 yn cm ie la high.eq q8 y q0 q6 q9 q1 q2 u9
     ·rcases splitMultiple53 hgap (by decide) (64) with q4|q4
      ·rcases h.vCases with y0|⟨y0,t9,k2,p7,p8,J9⟩
       ·exact FQ.g19 _k13 28 G7 G9 G6 F3 F0 yn ay cm hmin high.eq q8 y q0 q6 q9 q1 y1 q4 y0
       ·exact FQ.g19 _k13 29 F5 F7 G7 G6 F3 F0 ay cm hmin high.eq high.w2 q8 y q0 q6 q9 q1 y0 t9
      ·rcases splitMultiple53 htri (by decide) (-1) with y0|y0
       ·rcases splitMultiple53 h.hd (by decide) (8) with y5|y5
        ·exact False.elim (FQ.f6 _k5 13 F5 G2 high.eq q8 y1 q4 y5)
        ·rcases step53 b (0) with t1|t1
         ·exact FQ.g19 _k13 30 F5 F6 G2 G6 F3 F0 yn cm high.eq high.w2 q8 y q0 q6 q9 q1 y0 y5 t1
         ·exact False.elim (FQ.f10 _k7 2 F5 F6 F7 G2 la high.eq q8 q0 y0 t1)
       ·rcases h.vCases with y5|⟨y5,x0,k4,k5,k1,k6⟩
        ·rcases splitMultiple53 h.hd (by decide) (8) with t1|t1
         ·exact False.elim (FQ.f6 _k5 14 F5 high.eq q8 q4 y0 t1)
         ·rcases splitMultiple53 hgap (by decide) (72) with t7|t7
          ·exact FQ.g19 _k13 31 G7 G9 G6 F3 F0 yn ay cm high.eq q8 y q0 q6 q9 q1 y1 y5 t1 t7
          ·rcases splitMultiple53 h.hd (by decide) (9) with t6|t6
           ·exact False.elim (FQ.f6 _k5 15 F5 high.eq q8 y0 t7 t6)
           ·rcases splitMultiple53 hgap (by decide) (80) with w6|w6
            ·exact FQ.g19 _k14 0 G7 G9 G6 F3 F0 yn ay cm high.eq q8 y q0 q6 q9 q1 y1 y5 t6 w6
            ·rcases splitMultiple53 h.hd (by decide) (10) with m4|m4
             ·exact False.elim (FQ.f6 _k5 16 F5 high.eq q8 y0 w6 m4)
             ·rcases splitMultiple53 hgap (by decide) (88) with w8|w8
              ·exact FQ.g19 _k14 1 G7 G9 G6 F3 F0 yn ay cm high.eq q8 y q0 q6 q9 q1 y1 y5 m4 w8
              ·rcases splitMultiple53 h.hd (by decide) (11) with m5|m5
               ·exact False.elim (FQ.f6 _k5 17 F5 high.eq q8 y0 w8 m5)
               ·rcases splitMultiple53 hgap (by decide) (96) with w9|w9
                ·exact FQ.g19 _k14 2 G7 G9 G6 F3 F0 yn ay cm high.eq q8 y q0 q6 q9 q1 y1 y5 m5 w9
                ·rcases splitMultiple53 h.hd (by decide) (12) with m6|m6
                 ·exact False.elim (FQ.f6 _k5 18 F5 high.eq q8 y0 w9 m6)
                 ·rcases splitMultiple53 hgap (by decide) (104) with m0|m0
                  ·exact FQ.g19 _k14 3 G7 G9 G6 F3 F0 yn ay cm high.eq q8 y q0 q6 q9 q1 y1 y5 m6 m0
                  ·rcases splitMultiple53 h.hd (by decide) (13) with m7|m7
                   ·exact False.elim (FQ.f6 _k5 19 F5 high.eq q8 y0 m0 m7)
                   ·rcases splitMultiple53 hgap (by decide) (112) with m1|m1
                    ·exact FQ.g19 _k14 4 G7 G9 G6 F3 F0 yn ay cm high.eq q8 y q0 q6 q9 q1 y1 y5 m7 m1
                    ·rcases splitMultiple53 h.hd (by decide) (14) with m8|m8
                     ·exact False.elim (FQ.f6 _k5 20 F5 high.eq q8 y0 m1 m8)
                     ·rcases splitMultiple53 hgap (by decide) (120) with m2|m2
                      ·exact FQ.g19 _k14 5 G7 G9 G6 F3 F0 yn ay cm high.eq q8 y q0 q6 q9 q1 y1 y5 m8 m2
                      ·rcases splitMultiple53 h.hd (by decide) (15) with x4|x4
                       ·exact False.elim (FQ.f6 _k5 21 F5 high.eq q8 y0 m2 x4)
                       ·rcases splitMultiple53 hgap (by decide) (128) with x1|x1
                        ·exact FQ.g19 _k14 6 G7 G9 G6 F3 F0 yn ay cm high.eq q8 y q0 q6 q9 q1 y1 y5 x4 x1
                        ·rcases splitMultiple53 h.hd (by decide) (16) with x5|x5
                         ·exact False.elim (FQ.f6 _k5 22 F5 high.eq q8 y0 x1 x5)
                         ·rcases splitMultiple53 hrp (by decide) (-137) with x2|x2
                          ·rcases splitMultiple53 h.hd (by decide) (17) with x6|x6
                           ·exact False.elim (FQ.f4 _k3 0 F5 q8 y0 x2 x6)
                           ·exact FQ.g19 _k14 7 F5 G7 G6 F3 F0 yn cm high.eq q8 y q0 q6 q9 q1 y1 t0 y0 y5 x6
                          ·exact FQ.g19 _k14 8 G7 G9 G6 F3 F0 yn ay cm high.eq q8 y q0 q6 q9 q1 y1 y5 x5 x2
        ·exact FQ.g19 _k14 9 F5 F7 G7 G6 F3 F0 yn cm high.eq high.w2 q8 y q0 q6 q9 q1 q4 y5 x0
     ·rcases h.vCases with q4|⟨q4,o9,t2,t8,x3,m3⟩
      ·rcases step53 b (0) with y0|y0
       ·exact FQ.g19 _k14 10 G2 G6 F3 F0 yn cm hmin lm la high.eq q8 y q0 q6 q9 q1 y1 q4 y0
       ·exact False.elim (FQ.f4 _k3 1 F5 G7 y1 q4 y0)
      ·exact False.elim (FQ.f6 _k5 12 F5 h.q.hi high.w2 t0 q4 o9)
     ·exact FQ.g19 _k14 11 F6 F7 G9 G6 F3 F0 ay cm hmin ie lm high.eq q8 y q0 q6 q9 q1 y1
     ·exact FQ.g19 _k14 11 F6 F7 G9 G6 F3 F0 ay cm hmin ie lm high.eq q8 y q0 q6 q9 q1 y1
    ·rcases h.cash67 with q2|⟨q2,y1⟩
     ·exact False.elim (FQ.f1 _k0 0 q7 q2)
     ·rcases splitMultiple53 htri (by decide) (1) with q4|q4
      ·exact False.elim (FQ.f6 _k5 23 F5 F6 F7 lm y6 q4)
      ·exact FQ.g19 _k14 12 F5 F7 G7 G9 G6 um uv ay cm hmin high.eq q8 y q0 q6 q9 q7 y1 q4
   ·exact FQ.g19 _k14 13 F9 G3 F5 F7 G7 G6 F2 ut uv av ay cm hmin lm high.eq high.w2 q8 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g19 _k14 14 F9 G3 F5 F7 G7 G9 G6 F3 ut av yn cm hmin lm la high.eq high.w2 y9 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F559_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def he:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)
def hf:=m 4 (a (s v3 v4) v7)
def hg:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def hh:=a (a (a (a (a (a (a (m 48595782181440 (s v0 v1)) (m 48595782181440 v1)) (m (-81784100749184) v2)) (m 13465480935724 v3)) (m 27426569438868 (s v4 v5))) (m (-40892050374592) v6)) (m (-12067777119508) (s v7 v5))) (m 4561084674908 v8)
def hi:=s (m 8 v3) (m 4 v7)
def hj:=a (a he (k 31)) (m 15 v14)
def hk:=a (a he (k 21)) (m 15 v14)
def hl:=m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def hm:=m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def hn:=m 2 (k 32)
def ho:=s (s (s (a (m 5 (a (a hi v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def hp:=m (-2) (k 32)
def hq:=m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)
def hr:=m 3 (k 32)
def hs:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def ht:=s v10 (m 2 v5)
def hu:=m 5 (k 32)
def hv:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def hw:=s v0 (m 2 v1)
def hx:=m (-6) (k 32)
def hy:=m 2 v11
def hz:=s v4 v6
def hA:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def dU:=L v0 z0
def dV:=L (k 2) v0
def fZ:=L (m 4 (a (k 27) z1)) hw
def b5:=L z0 v1
def gB:=L v0 (k 110)
def gJ:=L (a (k 110) z1) v0
def gT:=L hw (m 4 (k 27))
def h3:=L v1 z0
def hb:=L v0 (s v1 (m 2 v2))
def hc:=L (a (s v1 (m 2 v2)) z1) v0
def fv:=L (a hw z1) v2
def fw:=L v2 hw
def dW:=E v0 (s (a (m 2 v1) v2) v3)
def fA:=L (a (k 21) z1) v4
def f0:=L (k 3) v2
def e6:=L (k 32) v1
def fG:=L v3 (k 24)
def fJ:=E (m 4 (a (s v4 v3) v0)) hu
def cw:=E v2 z1
def fS:=L v4 z1
def g0:=L (k 4) (s (m 2 v5) v0)
def g3:=L (s v3 v4) (m 2 (k 11))
def fh:=E (m 4 (a (s v5 v3) v0)) hu
def l:=L z0 v0
def gh:=L (s (a (a (s (m 2 v1) v2) z1) v3) v4) (s (a (m 3 v3) v5) (m 2 v0))
def gq:=L v2 (s (a (m 2 v1) v0) (m 4 v5))
def fm:=L v3 z1
def el:=E v5 z1
def gr:=E v4 z1
def gs:=L (a (a (s (m 8 v2) (m 4 v3)) v4) v1) (s (a (k 34) (m 31 v5)) z1)
def gu:=L (a v0 (m 2 v3)) (m 2 v4)
def gv:=E v6 z1
def fo:=L (a v5 v6) z1
def gw:=L v3 z0
def gx:=E (m 4 (a (s v2 v0) v3)) (k 32)
def gy:=L (a (a (s (m 8 v2) (m 4 v0)) v3) v1) (s (a (k 34) (m 31 v4)) z1)
def fp:=L (k 2) v6
def gz:=L (a v6 (m 2 v0)) (m 2 v3)
def fq:=L (a v4 v5) z1
def gA:=E (m 4 (a (s v2 v6) v0)) (k 32)
def gC:=L (a (a (s (m 8 v1) (m 4 v2)) v3) v0) (s (a (k 34) (m 31 v4)) z1)
def bc:=L v2 z0
def gD:=L (a v6 (m 2 v2)) (m 2 v3)
def gE:=E (m 4 (a (s v1 v6) v2)) (k 32)
def gF:=L (a v0 z1) v1
def gG:=E v1 (s (a (m 2 v2) v3) v0)
def q:=L z0 v4
def c:=L z0 v6
def gH:=L (a (s (m 4 v6) (m 3 v5)) v4) (s (m 2 v7) v1)
def gI:=L z0 v3
def gK:=E (m 4 (a (s v7 v0) v1)) (m 0 (k 32))
def gL:=L (k 32) v2
def gM:=L (a v1 z1) v2
def gN:=L (a v3 v0) z1
def gO:=L (a (s (m 4 v0) (m 3 v3)) v5) (s (m 2 v6) v2)
def b2:=L z0 v5
def gP:=E (m 4 (a (s v6 v1) v2)) (m 1 (k 32))
def gQ:=E v2 (s (a (m 2 v7) v4) v1)
def gR:=L (k 32) v7
def gS:=L (a v0 v1) z1
def gU:=L (s v2 v3) (m 2 (k 10))
def gV:=E v5 (s (a (m 2 v6) v4) v2)
def fr:=L z0 v7
def gW:=L (k 32) v6
def gX:=L (a (s (m 4 v1) (m 3 v0)) v7) (s (m 2 v8) v5)
def gY:=E (m 4 (a (s v8 v2) v5)) hu
def gZ:=L (a v0 v1) v2
def h0:=E v3 (s (a (m 2 v4) v5) v6)
def h1:=L v6 (k 22)
def h2:=L (a (s (m 4 v1) (m 3 v0)) v7) (s (m 2 v8) v3)
def h4:=L (k 32) v4
def h5:=L (m 2 (a (k 10) z1)) (s v6 v2)
def h6:=E (m 4 (a (s v8 v6) v3)) hu
def h7:=L v4 z0
def h8:=L v5 (k 21)
def h9:=L (a (s (m 4 v6) (m 3 v7)) v8) (s (m 2 v5) v0)
def b:=L z0 v8
def ha:=L (a v7 v6) v4
def e:=T (a (a (a (a (a hh (m 743952391168 v9)) (m 1096001290560 v10)) (m 855670904869 v11)) (m 751417289778 v12)) (m 1242646893238 v13)) z0
def fs:=E (a (s v3 v4) v7) z0
def h:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def y:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def B:=L z0 v9
def U:=L z0 v10
def ft:=L z0 v11
def br:=L z0 v12
def ci:=L z0 v13
def em:=L (m 0 (k 32)) v13
def en:=L (m 2 v2) (a v3 v0)
def dh:=L z0 (a (a v3 v7) v0)
def bC:=L (a (a v6 v0) v2) z1
def cR:=L v5 (a v3 v0)
def d:=L (m 2 v5) v10
def f:=L (n (k 32)) v11
def b3:=L (n (k 32)) v12
def V:=L hp v13
def bk:=L (a v2 v5) z1
def fu:=E hf (n (k 32))
def g:=L hp v12
def hd:=L (n v0) v3
def cM:=L v6 z1
def eX:=L (a hx (m 1 hf)) v13
def eY:=L hf hp
def ba:=L z0 v2
def b8:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bb:=L v14 (a (a (m 2 v4) v0) z1)
def N:=L (a v0 v2) z1
def eZ:=L v3 (s v14 (m 2 v7))
def D:=L v10 z0
def j:=L (m (-3) (k 32)) v13
def bp:=L (a (a hi v14) v6) (s (a (k 34) (m 31 v0)) z1)
def i:=E hf (k 32)
def fx:=L (s hg (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bT:=L v7 (a v4 v0)
def bh:=L v14 z1
def cr:=L z0 (a hk hv)
def cb:=L z0 (a hk hs)
def fy:=L z0 (a hk hq)
def cs:=L (a v4 (m 2 v7)) (m 2 v14)
def ct:=L z0 (a (m 6 hk) hl)
def cu:=L z0 (a (m 12 hk) hm)
def bG:=L (s hg (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def cN:=L z0 (a hj hq)
def cf:=L v14 (m 2 v4)
def fz:=L (s hg (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def bU:=L (s hg (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def cc:=L (s hg (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def dX:=L (s (a (s (m 5 (a (a hi v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def d5:=L (s (m 2 v7) (m 2 v0)) v14
def d6:=L (s (a (a (s (m 5 (a (a hi v14) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def d7:=L (a v2 (m 3 v5)) v14
def dY:=L z0 (a hj hv)
def dZ:=L z0 (a hj hs)
def d8:=L z0 (a (m 6 hj) hl)
def d9:=L z0 (a (m 12 hj) hm)
def cO:=L v6 v4
def fB:=L z0 (a hj (m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v7))))
def e0:=L (k 2) v4
def e1:=E v14 z1
def e2:=L hx v13
def e3:=L hn hf
def fC:=L z0 v14
def e4:=L (a (a (s (s hi (k 34)) (m 31 v0)) v14) v6) v9
def o:=T (a (a (a (a (a (a (a hh (m 81784100749184 v6)) (m 743952391168 v9)) (m 1096001290560 v10)) (m (-13132816848238) v11)) (m 855670904869 v12)) (m 751417289778 v13)) (m 1242646893238 v14)) z0
def e5:=L (s hy v0) v4
def A:=L (a v0 v2) v6
def f1:=L (a hx (m 1 hf)) v14
def bn:=L (k 32) v11
def f2:=L hf (k 32)
def bf:=L hx v14
def e7:=E hf hn
def f3:=L (m 2 v5) (a v4 v0)
def b9:=E v11 (k 32)
def bV:=E v3 (s v4 v7)
def fD:=L hr v13
def b0:=L (s v11 (k 32)) v8
def fE:=L (m 4 (k 32)) v12
def e8:=L (m 6 (k 32)) v14
def bH:=L v5 z0
def fF:=L v3 (k 19)
def f4:=L (a (k 25) z1) v4
def bW:=L (n (k 32)) v13
def bP:=L hp v14
def cP:=E hf (m 4 (k 32))
def fH:=L (a (k 19) z1) v3
def f5:=L hz (m 2 (k 11))
def fI:=L (a (k 22) z1) v4
def bI:=L (m 0 (k 32)) v14
def cv:=E hf hu
def cQ:=L (m 2 (a (k 11) z1)) hz
def f6:=L v3 (k 21)
def f7:=L (a (k 21) z1) v3
def fK:=L hf z0
def e9:=L (a hy v15) (a v7 v4)
def bu:=L z0 v15
def bj:=L (a v2 (m 3 v5)) v15
def fL:=L v7 v4
def bJ:=L (a (a (s (s hi (k 34)) (m 31 v0)) v15) v6) v9
def fM:=L (a (k 32) v6) v4
def fN:=L v11 v4
def fO:=L hr hf
def da:=L (s (m 4 v11) (m 2 (a v4 v0))) v15
def fP:=L v15 (k 32)
def f8:=L (m (-4) (k 32)) v14
def ea:=L (s v15 (k 32)) v12
def f9:=L (m 1 (k 32)) v14
def fQ:=L v15 hn
def eb:=L (s v15 hn) v13
def fa:=L hn v12
def fR:=L v15 hr
def fT:=L (a hp (m 2 v15)) v14
def fU:=L (m 2 v2) v4
def fb:=L hn v11
def fV:=L (a v4 z1) v7
def b1:=E v7 (s (a hy v15) v4)
def fW:=L hz (m 2 (k 14))
def fc:=L (m (-3) (k 32)) v14
def fd:=E hf hr
def fX:=L (m 2 (a (k 14) z1)) hz
def fY:=L v4 (k 25)
def db:=E v15 z1
def fe:=L (k 2) v10
def ec:=L (k 3) v15
def ed:=L z1 v5
def g1:=L (a z0 z1) v6
def g2:=L (a (k 24) z1) v4
def bX:=L (s (a (a (s (m 5 (a (a hi v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bq:=G (m 2 (s (m 3 v4) hy)) (a (m 3 (s v15 v0)) v6)
def cg:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cx:=E hf (m 6 (k 32))
def dc:=L (s ho (m 20 hA)) (m 2 v9)
def dd:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def de:=L (s (s (a (m 5 (a (a hi v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def df:=L hA z0
def ff:=L hz (m 2 (k 10))
def bv:=L (m 7 (k 32)) hf
def fg:=L v3 (k 34)
def ch:=L (m 2 (a (k 10) z1)) hz
def ee:=L ht (m 4 (k 26))
def ef:=E hf (m 7 (k 32))
def eg:=L (a (k 34) z1) v3
def g4:=L ht (m 4 (k 27))
def eh:=L v5 z1
def g5:=L (m 4 (a (k 26) z1)) ht
def fi:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def g6:=L (a (k 239) z1) v9
def g7:=E v8 v11
def g8:=E v11 hn
def fj:=L hy (m 3 v8)
def ei:=E v11 hr
def g9:=L (m 4 (k 32)) v8
def dg:=L (m 4 (s (s (a v15 hy) v7) v4)) v16
def ga:=L v16 (k 32)
def ej:=L (s v16 (k 32)) v12
def gb:=L v16 hn
def ek:=L (s v16 hn) v13
def gc:=L v16 hr
def gd:=L (m 4 (a (k 27) z1)) ht
def gf:=L v15 (a z1 (s v15 v16))
def gg:=L (s v15 v16) (m 2 z0)
def gi:=L (a (k 110) z1) v10
def gj:=L (m 2 (a z0 z1)) (s v15 v16)
def gk:=L (s v15 v16) v15
def fk:=L (s ho (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def fl:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def gl:=L v9 (k 239)
def gm:=L (m 8 (k 32)) hf
def gn:=L hf (m 15 (k 32))
def go:=L (m 17 (k 32)) hf
def gp:=L (a hp (m 2 v16)) v14
def r:Int:=1242646893238
def t:Int:=4561084674908
def w:Int:=751417289778
def x:Int:=855670904869
def z:Int:=3719761955840
def I:Int:=2254251869334
def J:Int:=2567012714607
def M:Int:=3727940679714
def W:Int:=0xc71e17eda14
def b4:Int:=371976195584
def b6:=-7086132189771
def b7:Int:=0xff2ec48140
def bd:Int:=0xa2639452400
def be:Int:=743952391168
def bg:Int:=3288003871680
def bi:Int:=7679396159680
def bl:Int:=2231857173504
def bm:Int:=25533258055232
def bo:Int:=6583394869120
def bs:Int:=32972781966912
def bt:Int:=479744496000
def bw:=-21258396569313
def bx:Int:=0xb2604ac4e074
def bz:Int:=32310943460454
def bA:Int:=36793848909367
def bB:Int:=53433816409234
def bD:Int:=0xbf9a1d33f00
def bE:Int:=0xdf7ff5c4180
def bF:Int:=185988097792
def bK:Int:=0xb53d8abd3a00
def bL:Int:=47128055494080
def bM:Int:=7919268407680
def bN:Int:=0xe8c1ee31a00
def bO:Int:=66425308429824
def bQ:Int:=19750184607360
def bR:Int:=39500369214720
def bS:Int:=81784100749184
def bY:Int:=23757805223040
def bZ:Int:=71609635013312
def ca:Int:=7439523911680
def cd:Int:=22805423374540
def ce:Int:=23038188479040
def cj:Int:=0x6f92c468ff40
def ck:Int:=0x878297724d40
def cl:Int:=31617976624640
def cm:Int:=3757086448890
def cn:Int:=4278354524345
def co:Int:=6213234466190
def cp:Int:=65833948691200
def cq:Int:=92994048896
def cy:Int:=0x60bb5f0c9ac0
def cz:Int:=0xbac6567aa2b
def cA:Int:=0xe2f87e0826c0
def cB:Int:=0xee5f3f25789
def cC:Int:=0xef3bd8392c0
def cD:Int:=18639703398570
def cE:Int:=20198221403586
def cF:Int:=29758095646720
def cG:Int:=363823861388672
def cH:Int:=47851829790272
def cI:Int:=494932818241856
def cJ:Int:=5579642933760
def cK:Int:=89487832556032
def cL:Int:=98918345900736
def cS:Int:=0x5c21020e71c0
def cT:Int:=0x5e54f03d4880
def cU:Int:=0x5e6cab10c536
def cV:Int:=0xa404b68d6ee
def cW:Int:=0xd884c5c3000
def cX:Int:=0xdf2588d1fe80
def cY:Int:=1115928586752
def cZ:Int:=18957250311872
def d0:Int:=22318571735040
def d1:Int:=40892050374592
def d2:Int:=469952068528
def d3:Int:=5480006452800
def d4:Int:=68416270123620
def di:=-334461779806873
def dj:=-364219875453593
def dk:Int:=0x470b90e3fc000
def dl:Int:=0x946d3450100
def dm:Int:=0x962786dddfb6
def dn:Int:=0x9b451edd0fc
def dp:Int:=0x9c448b9d280
def dq:Int:=0xa9f33ca0700
def dr:Int:=0xb2c76f5c1a6c
def ds:Int:=0xb2fb6508fc0
def dt:Int:=0xb7a0a70fe60
def du:Int:=0xbd742d0aa00
def dv:Int:=0xd39babe5cf0e
def dw:Int:=0xd511011c6740
def dx:Int:=1439233488000
def dy:Int:=18598809779200
def dz:Int:=23062524126208
def dA:Int:=239872248000
def dB:Int:=25558589194880
def dC:Int:=274000322640
def dD:Int:=3240017459840
def dE:Int:=464970244480000
def dF:Int:=48595782181440
def dG:Int:=495328659528896
def dH:Int:=53707226259984
def dI:Int:=72645117424256
def dJ:Int:=758831438991360
def dK:Int:=77555185785434
def dL:Int:=801779024054400
def dM:Int:=81304356253184
def dN:Int:=82289176384832
def dO:Int:=8571732173330
def dP:Int:=9011546229760
def dQ:Int:=943129978376320
def dR:Int:=94853929873920
def dS:Int:=956579142053056
def dT:Int:=97403118993792
def eo:=-349340827630233
def ep:=-71609635013312
def er:=-92119718467023
def es:Int:=0x3e603ff8ed400
def et:Int:=0x47cb7f9149880
def eu:Int:=0x5644e6cbb2000
def ev:Int:=0x63cd3327e200
def ew:Int:=0x6a0c80daa3080
def ey:Int:=0x9ee5fc51b40
def ez:Int:=0xa1df17bf9e1
def eA:Int:=0xa2befbd6866
def eB:Int:=0xeb13dd8b33e
def eC:Int:=1572022318080
def eD:Int:=18178162289280
def eE:Int:=1879808274112
def eF:Int:=26038333690880
def eG:Int:=2667518325823
def eH:Int:=33716734358080
def eI:Int:=34460686749248
def eJ:Int:=35804817506656
def eK:Int:=36692543922752
def eL:Int:=37197619558400
def eM:Int:=44637143470080
def eN:Int:=4854275016267
def eO:Int:=4860026189760
def eP:Int:=52423312437696
def eQ:Int:=59294100773804
def eR:Int:=66450639569472
def eS:Int:=6762755608002
def eT:Int:=725953900790976
def eU:Int:=7701038143821
def eV:Int:=78684589622128
def eW:Int:=9768424767114
@[reducible] def c0:List FQ.C:=[p [dU,dV] [1,1],p [dV,dU] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fZ,b5,gB] [1,2,1],p [gJ,gT,h3] [1,1,2]]
@[reducible] def c2:List FQ.C:=[p [hb,hc] [1,1],p [fv,fw] [1,1]]
@[reducible] def c3:List FQ.C:=[p [dW,fA,f0,e6,fG,fJ] [-4,4,4,8,8,1]]
@[reducible] def c4:List FQ.C:=[p [dW,cw,fS,g0,e6,g3,fh] [-6,-6,10,2,12,10,1],p [l,gh,gq,fm,el,gr] [1,1,1,2,-3,1]]
@[reducible] def c5:List FQ.C:=[p [dV,b5,gs,gu,gv,fo,gw,gx] [17,2,2,1,-62,62,22,-4],p [dU,b5,gy,el,fp,gz,fq,gA] [22,2,2,-62,17,1,62,-4],p [l,gC,el,fp,bc,gD,fq,gE] [2,2,-62,17,22,1,62,-4]]
@[reducible] def c6:List FQ.C:=[p [gF,gG,q,fo,c,gH,gI,gK,gL] [5,-1,2,6,14,2,1,1,2],p [l,gM,gN,q,gO,b2,gP,gQ,gR] [14,5,6,1,2,2,1,-1,2]]
@[reducible] def c7:List FQ.C:=[p [gS,b5,gU,q,gV,fm,fr,gW,gX,gY] [6,14,10,6,-6,10,2,12,2,1],p [gZ,h0,b5,h1,b2,h2,fr,h4,h5,h6] [6,-6,14,16,6,2,2,12,6,1],p [dW,h7,h8,c,h9,b,e6,f0,ha,fh] [-4,24,20,56,8,8,8,4,24,-1]]
@[reducible] def c8:List FQ.C:=[p [e,fs,h,y,b,l,B,U,b2,ft,br,ci] [1,-0xc3f2d35392c,bm,bE,t,dz,be,b7,bE,x,w,r],p [e,fs,h,y,b,l,B,U,b2,ft,br,em] [1,-0xc3f2d35392c,bm,bE,t,dz,be,b7,bE,x,w,r],p [e,en,dh,bC,b,l,B,cR,d,f,b3,V,bk,fu] [3,53258518691584,46076376958080,cj,W,0x8497c300e6c0,bl,23341255474112,bg,J,I,M,0xeb2563c0140,20569927079151],p [e,en,dh,bC,b,l,B,cR,d,f,g,em,bk,fu] [3,53258518691584,46076376958080,cj,W,0x8497c300e6c0,bl,23341255474112,bg,J,I,M,0xeb2563c0140,20569927079151],p [e,hd,cM,dh,d,b,l,cR,B,bc,f,g,eX,eY] [1,0xb3f4af37f40,d1,bE,b7,t,7703731806848,bD,be,bS,x,w,r,5613995466479],p [e,d,bC,dh,l,b,en,B,cw,f,g,eX,bk,eY] [1,b7,d1,bE,dF,t,bm,be,-23341255474112,x,w,r,bD,5613995466479]]
@[reducible] def c9:List FQ.C:=[p [e,ba,b8,bb,N,b,b5,eZ,B,D,d,f,g,j,bp,i] [1,0x6ac529f900a00,bO,0xfb15878a8180,0x6050d142f1180,t,bO,316961937260864,be,bo,bi,x,w,r,d1,-0x774e5409cf1b],p [e,fx,y,c,h,b,bT,U,b2,f,g,j,bh,i] [1,b4,bM,cJ,eK,t,bd,b7,bt,x,w,r,z,b6],p [e,cr,h,N,b,bT,c,q,D,d,f,g,j,bb,i] [1,b4,42751931352512,z,t,5099898437760,20458690757120,bt,bo,bi,x,w,r,z,b6],p [e,bb,ba,N,b,y,h,cb,U,b2,f,g,j,c,i] [1,z,z,z,t,bM,bs,b4,b7,bt,x,w,r,bd,b6],p [e,fy,N,y,h,b,c,cs,D,d,f,g,j,i] [1,b4,z,2339625473920,eK,t,0xf3955e7b600,cJ,4243769395200,5339770685760,x,w,r,b6],p [e,ct,h,y,bb,b,c,b2,U,N,f,g,j,ba,i] [3,bF,cL,bY,ca,W,eL,dx,bg,bd,J,I,M,bd,bw],p [e,cu,h,y,bb,b,c,ba,q,d,f,g,j,N,i] [3,cq,cy,bQ,z,W,40629522854400,18023092459520,4007620615680,bg,J,I,M,bd,bw],p [e,cr,bT,bb,q,d,b,N,D,h,f,g,j,c,i] [1,b4,5099898437760,z,bt,bi,t,z,bo,42751931352512,x,w,r,20458690757120,b6],p [e,bb,cb,N,c,b,y,h,U,b2,f,g,j,ba,i] [1,z,b4,z,bd,t,bM,bs,b7,bt,x,w,r,z,b6],p [e,bG,cN,c,q,b,bc,h,D,d,f,g,j,i] [1,bF,bF,2310076970880,0xa95ec453580,t,0xe67b25c5300,bs,bo,bi,x,w,r,b6],p [e,ct,c,h,q,b,bc,bb,D,d,f,g,j,N,i] [3,bF,0xc39335bfb80,cL,bY,W,36356324578560,ca,bQ,ce,J,I,M,bd,bw],p [e,cu,c,bb,q,b,y,h,D,d,f,g,j,N,i] [3,cq,cl,z,du,W,dp,cy,dP,ds,J,I,M,bd,bw],p [e,bG,cf,bC,bp,b,cs,bc,D,d,f,g,j,h,i] [1,b4,34279007041090,25823284110330,1519572693030,t,0xb34642de134,32582191452230,bo,bi,x,w,r,0xaa1a15325a0,-0x9357992ba97],p [e,fz,N,y,b,h,cs,D,d,f,g,j,i] [1,b4,z,2339625473920,t,eK,cJ,4243769395200,5339770685760,x,w,r,b6],p [e,q,cr,c,ba,bb,b,D,h,d,f,g,j,N,i] [1,bt,b4,dB,dl,z,t,bo,cH,bi,x,w,r,z,b6],p [e,h,N,bb,c,b,y,cb,q,ba,f,g,j,d,i] [1,bs,z,z,9823412328960,t,bo,b4,1335873538560,0xf4028df800,x,w,r,b7,b6],p [e,bU,cN,c,y,b,h,N,q,D,d,f,g,j,i] [11,cY,2975809564672,0x7eddcbe04200,42474809014400,50171931423988,392458697282752,cF,eM,29942534545920,41998548742080,9412379953559,8265590187558,0xc6e96cb0dd2,-77947454087481],p [e,ct,y,c,N,b,h,bb,q,D,d,f,g,j,i] [3,bF,eD,cl,bd,W,cL,ca,cJ,eC,eO,J,I,M,bw],p [e,cu,y,N,b,h,bb,q,D,d,f,g,j,c,i] [3,cq,dp,bd,W,cy,z,du,dP,ds,J,I,M,cl,bw],p [e,bU,bC,h,bp,b,bc,cf,cs,D,d,f,g,j,i] [1,b4,25823284110330,0xaa1a15325a0,1519572693030,t,32582191452230,37998768996930,4880123021620,bo,bi,x,w,r,-0x9357992ba97],p [e,q,cr,d,bb,b,D,h,ba,c,f,g,j,N,i] [1,bt,b4,bi,z,t,bo,cH,dl,dB,x,w,r,z,b6],p [e,cb,d,bb,c,b,y,N,q,ba,f,g,j,h,i] [1,b4,b7,z,9823412328960,t,bo,z,1335873538560,0xf4028df800,x,w,r,bs,b6],p [e,cc,cN,c,b,h,N,q,D,d,f,g,j,y,i] [5,557964293376,1301916684544,58586250804480,cd,0xa6dbbe3b6b40,dy,27898214668800,21218846976000,26698853428800,cn,cm,co,0xaa3aeb9f580,-35430660948855],p [e,bb,ct,c,b,h,N,q,D,d,f,g,j,y,i] [3,ca,bF,cl,W,cL,bd,cJ,eC,eO,J,I,M,eD,bw],p [e,bb,cu,c,b,h,N,q,D,d,f,g,j,y,i] [3,z,cq,cl,W,cy,bd,du,dP,ds,J,I,M,dp,bw],p [e,cc,bC,h,bp,b,bc,cf,cs,D,d,f,g,j,i] [1,b4,22336007276730,0xe03b46a31a0,1287087570790,t,28629944374150,35441432652290,5345093266100,bo,bi,x,w,r,-9660307331351],p [e,dX,y,ba,d5,b,bT,d6,h,N,f,g,j,d7,i] [3,d2,4439318888640,9318818523920,1500042700320,W,39339803899040,822000967920,0x65a920602f60,0xb70cd20cb70,J,I,M,9659243167200,-23018641066273],p [e,dX,bb,bC,y,N,b,eZ,U,b2,f,g,j,l,i] [3,be,0x641d7223a6c0,95198583944896,bY,0x5d594bf58ec0,W,0x6e43ab68cac0,bg,dx,J,I,M,0x957bc5ed9980,-47847864022417],p [e,q,h,N,b,U,ba,cb,y,bb,f,g,j,c,i] [1,dA,bs,z,t,b7,dD,b4,bi,z,x,w,r,ey,b6],p [e,ct,N,U,b,c,ba,h,y,b2,f,g,j,bb,i] [3,bF,bd,bg,W,eL,bd,cL,bY,dx,J,I,M,ca,bw],p [e,cu,N,y,U,b,c,ba,bb,b2,f,g,j,h,i] [3,cq,bd,bY,bg,W,eM,eF,z,dx,J,I,M,cy,bw],p [e,q,c,h,b,y,dY,U,ba,f,g,j,bh,i] [1,dA,33237985354560,cH,t,bi,b4,b7,21838827239040,x,w,r,z,b6]]
@[reducible] def c10:List FQ.C:=[p [e,cr,ba,q,c,b,h,bb,D,d,f,g,j,N,i] [1,b4,dl,bt,dB,t,cH,z,bo,bi,x,w,r,z,b6],p [e,dZ,c,q,b,y,h,U,b2,f,g,j,bh,i] [1,b4,bd,ca,t,bM,bs,b7,bt,x,w,r,z,b6],p [e,bb,cb,h,c,b,y,N,D,d,f,g,j,q,i] [1,z,b4,bs,9299404889600,t,6059387429760,z,524007439360,1620008729920,x,w,r,1859880977920,b6],p [e,bG,cN,c,h,b,y,U,b2,f,g,j,q,i] [1,bF,bF,0x94db47f6100,bs,t,bM,b7,bt,x,w,r,z,b6],p [e,d8,q,c,h,b,y,bG,U,b2,f,g,j,bh,i] [13,be,74395239116800,0x890405256600,413767117746496,eQ,0x6b2a53b44b80,b4,0xcf55ffa9040,35994774094720,ez,eW,eB,40917381514240,er],p [e,ct,h,c,N,b,y,bb,D,d,f,g,j,q,i] [3,bF,cL,cl,bd,W,eD,ca,eC,eO,J,I,M,cJ,bw],p [e,d9,c,bG,q,b,y,h,U,b2,f,g,j,bh,i] [1,26569728256,0x9e85c7a5a00,53139456512,6376734781440,t,bM,bs,b7,bt,x,w,r,2656972825600,b6],p [e,cu,c,bb,h,b,y,N,D,d,f,g,j,q,i] [3,cq,cl,z,cy,W,dp,bd,dP,ds,J,I,M,du,bw],p [e,ba,q,c,b,cf,dY,D,d,f,g,j,h,i] [1,6480034919680,bt,dB,t,z,b4,bo,bi,x,w,r,cH,b6],p [e,cO,c,l,cf,h,b,bc,fB,D,d,f,g,j,i] [1,bE,z,cW,bd,18093734143552,t,45596632462080,b4,bo,bi,x,w,r,b6],p [e,bG,cN,c,cO,b,bc,h,D,d,f,g,j,i] [1,bF,bF,0xcafc7966d00,0xa95ec453580,t,0xe67b25c5300,bs,bo,bi,x,w,r,b6],p [e,d8,cf,h,c,b,bc,bG,q,D,d,f,g,j,i] [13,be,40917381514240,413767117746496,32820822088320,eQ,0xd654a7689700,b4,0x64662d863380,85584133298560,99832150075840,ez,eW,eB,er],p [e,d9,cf,l,q,b,bc,cs,D,d,f,g,j,h,i] [3,cq,24599100202880,0xc39335bfb80,0xc1cdec572c0,W,74395239116800,0x97eacc509c0,bQ,ce,J,I,M,85478531565376,bw],p [e,bG,e0,bC,h,b,l,N,bk,d,f,g,j,e1,i] [1,b4,37677364054400,20938435253120,18093734143552,t,47308890547200,0xa738d42a080,bD,b7,x,w,r,bd,b6],p [e,bT,d,c,b,dY,q,D,h,f,g,j,bh,i] [1,dD,bi,d0,t,b4,bM,bo,44611812330432,x,w,r,z,b6],p [e,q,cr,bb,bC,c,b,ba,h,D,d,f,g,j,i] [1,bt,b4,z,z,29278351150720,t,dl,cH,bo,bi,x,w,r,b6],p [e,bh,dZ,q,h,b,y,U,b2,f,g,j,c,i] [1,z,b4,ca,bs,t,bM,b7,bt,x,w,r,bd,b6],p [e,N,cb,bb,q,h,b,y,U,ba,f,g,j,c,i] [1,z,b4,z,dA,bs,t,bi,b7,dD,x,w,r,ey,b6],p [e,bU,d8,c,q,b,y,h,U,b2,f,g,j,bh,i] [25,b4,1487904782336,299440837445120,0x8752fb99e000,0x67b501cbc3fc,0xcf20ce3a6d80,794561453526080,27400032264000,71509803693440,21391772621725,18785432244450,31066172330950,89274286940160,-0xa11eb7ccd153],p [e,bU,d9,U,b2,b,c,h,y,q,f,g,j,bh,i] [13,b4,b4,0xcf55ffa9040,6236678448000,eQ,0x890405256600,428646165569856,0x5da207581b80,89274286940160,ez,eW,eB,eM,er],p [e,bU,h,bC,N,b,l,e0,bk,d,f,g,j,e1,i] [1,b4,3214686320192,35817483076480,26370455294080,t,91946034017280,67435459701120,bD,b7,x,w,r,cF,b6],p [e,dZ,q,c,b,y,h,U,b2,f,g,j,bh,i] [1,b4,ca,bd,t,bM,bs,b7,bt,x,w,r,z,b6],p [e,cb,bb,q,c,b,y,h,U,ba,f,g,j,N,i] [1,b4,z,dA,ey,t,bi,bs,b7,dD,x,w,r,z,b6],p [e,cc,d8,c,q,b,y,h,U,b2,f,g,j,bh,i] [19,b4,cY,0xccad82f25600,0x6c4262e18000,86660608823252,0x9d2590f75c80,604164285636288,20824024520640,53752288894080,0xec94d3f0abf,0xcfc1b4087b6,23610290971522,70675477160960,-0x7a738172b391],p [e,cc,d9,c,q,b,y,h,U,b2,f,g,j,bh,i] [5,bF,139491073344,56726369826560,eL,cd,39596342038400,0x95f15ec82f40,d3,2398722480000,cn,cm,co,dy,-35430660948855],p [e,cc,h,bC,N,b,l,e0,bk,d,f,g,j,e1,i] [1,b4,0x9b0a06a8e40,28377959164800,18930931382400,t,69627462282240,59995935789440,bD,b7,x,w,r,eF,b6],p [e,ba,bC,d5,bT,b,bp,N,B,D,d,f,g,e2,e3] [1,0xccf8706a9cc0,33212654214912,bi,0x5d10e99405c0,t,bi,0xf9255c3bbd40,be,bo,bi,x,w,r,18725162553291],p [e,dX,q,fC,d5,bC,b,h,N,D,d,f,g,e2,e3] [3,be,d0,719616744000,0x97eacc509c0,dy,W,0x5b4651deb740,eF,bQ,ce,J,I,M,0xff3881602e1],p [e,e4,c,y,N,b,h,d6,d7,bT,f,g,e2,q,e3] [1,d2,703267494776,3549464023888,433418692176,t,36205900163752,dC,1839953681728,0xa5fda62b298,x,w,r,4449513568560,7046277597387],p [o,l,e5,A,cR,b8,b,b5,B,bk,d,b3,V,f1,cM,bn] [1,45076784500576,22455981865916,44470242240284,4241689415564,7097189546556,t,7097189546556,be,8925100322676,b7,x,w,r,3578191865692,31779146883594],p [o,b8,f2,A,l,b,b5,e5,B,bk,d,b3,V,bf,c,bn] [3,bm,eG,cT,cS,W,bm,bZ,bl,bR,bg,J,I,M,cZ,cU],p [o,B,b8,e5,A,l,b,b5,bn,bk,d,br,V,bf,c,e7] [3,bl,bm,bZ,cT,cS,W,bm,cU,bR,bg,J,I,M,cZ,eG]]
@[reducible] def c11:List FQ.C:=[p [o,b5,cO,f3,A,b9,bV,b8,l,B,cR,d,fD,b0,fE,e8] [7,38700047793472,0x778c3a8d0940,0xd6e4f92be80,417688514070400,60002125213310,45774392043084,38700047793472,564358750373120,5207666738176,62632663006208,7672009033920,5259921028446,31927592724356,5989696334083,8698528252666],p [o,B,ba,b8,bH,fF,f4,b9,b5,A,b0,d,br,bW,bP,cP] [3,bl,0xd5fb457988c0,cK,bR,0xae7fc115ab40,0x7b4b808d6680,25715196519990,cK,cj,W,bg,J,I,M,-0xc1d90f104b1],p [o,c,f4,l,fH,bH,b9,bc,b0,B,d,br,bW,bP,cP] [1,d1,bE,dF,bm,bD,dO,bS,t,be,b7,x,w,r,3016944279877],p [o,l,B,b8,b0,b9,b5,bc,f5,fI,bH,d,b3,ci,bI,cv] [3,69187572378624,bl,bm,W,25715196519990,bm,0x8241d5b70580,cj,0xb0b3af448200,bR,bg,J,I,M,eG],p [o,b0,bH,B,A,b9,b8,cQ,b5,f6,d,b3,ci,bI,ba,cv] [1,t,bD,be,0x62d6ac69b300,dO,eP,67782104757056,eP,0x77d055f89700,b7,x,w,r,0xd72bd7cd7a80,-0x92d00563b2b],p [o,b0,cQ,B,l,b9,bc,c,bH,d,b3,ci,bI,f7,cv] [1,t,bE,be,dF,dO,bS,56250842693952,bD,b7,x,w,r,bm,3016944279877]]
@[reducible] def c12:List FQ.C:=[p [o,fK,e9,A,b8,bu,b,b5,c,l,B,bj,d,b3,V,f1,bn] [15,30502705737201,0xc362c0928840,cG,bK,ck,d4,bK,cA,cI,bd,cp,cC,cz,cV,cD,dv],p [o,b8,f2,A,c,l,b,b5,bj,e9,B,U,b2,b3,V,bf,bn] [5,bO,cB,bZ,0x78d3b1d37c00,0x68e04fca7400,cd,bO,bZ,bZ,z,d3,0x7d8ac3c540c0,cn,cm,co,dK],p [o,B,b8,e9,A,c,l,b,b5,bj,bn,b2,U,br,V,bf,e7] [5,z,bO,bZ,bZ,0x78d3b1d37c00,0x68e04fca7400,cd,bO,bZ,dK,0x7d8ac3c540c0,d3,cn,cm,co,cB],p [o,fL,bJ,A,cM,fM,fN,bj,b0,l,bk,d,b3,V,bf,fO] [1,eI,be,70105215793280,24657962446162,3811250581358,dO,be,t,95638473848512,0x9f1fcc56b00,b7,x,w,r,eN],p [o,b8,bV,l,da,b,b5,A,B,bk,d,fP,bW,f8,ea,c,bn] [3,bm,dn,cS,eJ,W,bm,cT,bl,bR,bg,33237804792049,I,M,J,cZ,cU],p [o,b8,bV,l,f9,b,b5,A,B,bk,d,bn,fQ,da,eb,c,fa] [3,bm,dn,cS,M,W,bm,cT,bl,bR,bg,cU,33550565637322,eJ,I,cZ,J],p [o,b8,bV,l,fR,b,b5,A,B,bk,d,bn,da,eb,ea,c,e8] [3,bm,dn,cS,30983552922715,W,bm,cT,bl,bR,bg,cU,eJ,I,J,cZ,M],p [o,b8,bV,l,da,A,b5,c,b0,B,d,fT,fU,eb,ea,f3,fb] [3,bm,dn,0x67386d420512,0xb2a7eec3d49,88608952988196,bm,34067198135580,W,bl,bg,M,27305158519214,I,J,bQ,23393387253486],p [o,fV,b1,d,ba,bu,b8,b,b5,bj,bn,A,B,br,V,bf,e7] [3,0x70da00cef800,-67782104757056,bg,0xe1f4e74cc7c0,54615315018816,cK,W,cK,bD,96165758969398,cj,bl,J,I,M,34644805576223],p [o,b8,b1,bu,A,bj,b,b5,fW,bn,B,U,ba,b3,V,fc,fd] [3,58467427869696,-98802509443392,83443717124032,29614937064768,bE,W,58467427869696,93061214059008,0x8fe3564ea236,bl,bg,33491138615360,J,I,M,19134603233055],p [o,fX,b,bj,l,b0,b1,b5,fd,B,c,d,b3,V,fc,b8,A] [9,ck,1855148869470,bR,505552629833344,39194613204702,-39500369214720,89766563903936,0xd440e5bfc3d,6695571520512,0xa348d04ef380,9864011615040,eU,eS,eA,89766563903936,337490281912192],p [o,fY,b1,b5,ba,bu,b,b8,B,bn,A,bj,d,br,bW,bP,cP] [3,0xe1b4019df000,-0xae7fc115ab40,cK,0xe1f4e74cc7c0,0xa2861f426c40,W,cK,bl,344328996460086,cj,bD,bg,J,I,M,34644805576223],p [o,A,b8,l,bH,db,B,b,cw,b5,bn,b1,d,br,bW,bP,cP] [5,0xb9f49caefec0,bO,0xe1b4019df000,cp,ep,z,cd,-61240981846336,bO,dK,ep,d3,cn,cm,co,cB],p [o,l,b8,cP,fe,ec,b,c,bk,bn,b5,b1,ed,br,bW,bP,B] [5,43702985617728,bO,cB,d3,bZ,cd,0xb9f49caefec0,0x8241d5b70580,dK,bO,ep,bO,cn,cm,co,z],p [o,b1,bJ,cw,bk,b0,l,b9,cQ,A,d,b3,ci,bI,db,cv] [1,eI,be,-54323048008000,bD,t,0x870935344800,77493105671826,dM,0x6fd0486d89c0,b7,x,w,r,eH,-4854275016267],p [o,b1,g1,f6,bk,B,b5,b,b8,bn,ec,fe,ed,b3,ci,bI,cv] [1,-0xe59c3671120,d1,7283830936288,0xf73ba7e7c80,be,0xebb8771e0c0,t,0xebb8771e0c0,18424569531602,0xe59c3671120,b7,1630932187904,x,w,r,2911969062237],p [o,B,g2,c,b1,ed,b9,bk,bX,f7,l,b3,ci,bI,b0,cv] [1,d2,dt,42262051987792,1370001613200,69165311656224,0xa49b7f86532,bS,dC,40603275800432,61747797668160,x,w,r,t,4044445489777],p [o,bJ,b0,bc,A,b1,b9,bq,bX,l,cg,bj,br,V,bI,cx] [3,1409856205584,W,18628541567168,0x9f1418d64e60,0x78ff90203f80,0x5f71dd2007b6,46712652691296,822000967920,0x9770827374d0,9799076681792,dt,J,I,M,-21138832792161],p [o,dc,bc,c,dd,bq,b1,b9,b0,bu,D,d,br,V,bI,cx] [3,cY,cX,0x7f97d8019400,bE,bs,0x604bac0c8940,0x6006556d1fb6,W,19558298771200,bQ,ce,J,I,M,bw],p [o,de,l,df,b1,A,b9,bq,b0,c,D,d,br,V,bI,cx] [3,bl,dT,bY,dw,cX,dm,dN,W,dI,bQ,ce,J,I,M,-32417682436833],p [o,de,l,b0,c,b1,b9,A,df,bq,D,d,br,V,bI,cx] [3,bl,dT,W,dI,dw,dm,cX,bY,dN,bQ,ce,J,I,M,-32417682436833],p [o,cw,bJ,l,b1,b9,A,b0,cg,bk,d,br,V,bI,db,cx] [3,-0xde2a5b3649c0,bl,0x6d530a852000,22077703994560,69870604509110,0x719a6976d340,W,dM,bR,bg,J,I,M,19845846821056,-0xd3eac0392e1],p [o,ba,ff,cM,bJ,bq,b,bu,bX,cg,N,bj,b3,V,bf,bv] [6,738936015324175,355877699495262,79786449884985,2819712411168,19699225272357,27366508049448,44899819721519,1644001935840,285676213415808,61698187970127,25237578185920,5134025429214,4508503738668,7455881359428,42277665584322],p [o,ba,b0,b1,fg,A,ch,b9,bq,bX,ee,bH,b3,V,bf,bv] [1,39165268836736,t,0xbe0fb27faf40,0x7e3de0a46100,0x6e00b835c100,bM,0x8b03a8d65192,68418288847808,be,eE,dq,x,w,r,45506950889099],p [o,ee,l,c,ef,ch,b1,b9,bc,bX,eg,bH,b3,V,bf,b0] [1,eE,84305496957504,52531080738112,5806765746757,bM,z,0xe8fe93b3a12,bS,be,eR,dq,x,w,r,t],p [o,bq,bH,b1,bX,b9,b0,fg,A,bJ,ch,b3,V,bf,ba,bv] [1,50795086278008,dt,0x8c445b01e5a8,dC,0x6789dcc53782,t,0x60f6a8cdc868,0x5faf2cc91178,d2,dq,x,w,r,23421874541048,33699405167333],p [o,c,bH,eg,g4,bc,bX,b9,b0,l,b1,ch,b3,V,bf,ef] [1,52531080738112,dq,eR,eE,bS,be,0xe8fe93b3a12,t,84305496957504,z,bM,x,w,r,5806765746757],p [o,b1,b0,A,f5,bq,b9,ec,bX,bJ,eh,b3,V,bf,bc,bv] [1,47612702235968,t,25246592580394,41627370183988,24141958708062,7229301813018,26653127569946,dC,d2,dt,x,w,r,56537508168790,7046277597387],p [o,eh,c,g5,bc,fi,b9,A,b1,bJ,cQ,b3,V,bf,b0,bv] [1,bD,67553454614784,b7,73600624446336,6743346871616,37033024442130,8183476302848,be,be,20614234408640,x,w,r,t,eN],p [o,dc,bj,N,bq,dd,b,bn,cM,U,b2,b3,V,bf,ff,bv] [3,cY,0xd8c3532f3800,7018876421760,35312407440832,0x6e43ab68cac0,W,0x5ca2135b76b6,294920487863936,bg,668923900519296,J,I,M,331672128792768,21258396569313],p [o,b1,c,bc,ch,b9,b0,l,bv,D,d,b3,V,bf,dd,g6] [1,0xb9c76635f20,56250842693952,bS,28125421346976,34104990228562,t,dF,3366370233931,bo,bi,x,w,r,0xb9c76635f20,be],p [o,dc,b1,cg,l,cw,b9,A,b0,bk,d,b3,V,bf,db,bv] [3,cY,39932561382592,dM,0x7f97d8019400,-0xdc22b62875c0,0x6006556d1fb6,cj,W,bR,bg,J,I,M,28773275515072,21258396569313]]
@[reducible] def c13:List FQ.C:=[p [o,de,l,b0,b1,A,df,b9,c,bq,D,d,b3,V,bf,bv] [3,bl,dT,W,dw,cX,bY,dm,dI,dN,bQ,ce,J,I,M,32417682436833],p [o,de,b0,c,df,b1,b9,l,bq,D,d,b3,V,bf,A,bv] [3,bl,W,dI,bY,dw,dm,dT,dN,bQ,ce,J,I,M,cX,32417682436833],p [o,bj,b1,c,g7,l,bq,b5,A,b8,B,U,b2,b3,V,bP,g8] [3,33137299180833,0xe8e7ae4b97a,7634836716658,-0xc71e17eda14,0x9850b45ab936,cB,cE,0x778718a05a57,cE,bl,bg,53335520584419,J,I,M,-7797795751162],p [o,B,fj,l,bj,c,b1,cg,b5,A,ei,U,b8,br,bW,bP,bu] [3,bl,t,70585276194840,bE,0x5f0fe9c55590,-0xf3d6cfff598,32761606090514,cE,18154199951792,-3236711076254,bg,cE,J,I,M,1397703816216],p [o,bj,b1,c,l,g9,bq,b5,A,b8,B,U,b2,b3,V,bP,b0] [3,33137299180833,0xe8e7ae4b97a,7634836716658,0x9850b45ab936,7797795751162,cB,cE,0x778718a05a57,cE,bl,bg,53335520584419,J,I,M,5885458273562]]
@[reducible] def c14:List FQ.C:=[p [o,bV,c,b8,bu,dg,b,b5,A,l,B,bj,d,ga,bW,f8,ej,bn] [15,dr,cA,bK,ck,dH,d4,bK,cG,cI,bd,cp,cC,40872162686949,cV,cD,cz,dv],p [o,bV,c,b8,bu,f9,b,b5,A,l,B,bj,d,bn,gb,dg,ek,fa] [15,dr,cA,bK,ck,cD,d4,bK,cG,cI,bd,cp,cC,dv,42435966913314,dH,cV,cz],p [o,bV,c,b8,bu,gc,b,b5,A,l,B,bj,d,bn,dg,ek,ej,e8] [15,dr,cA,bK,ck,29600903340279,d4,bK,cG,cI,bd,cp,cC,dv,dH,cV,cz,cD],p [o,bc,bJ,c,b0,b1,b9,bH,gd,ch,gf,l,b3,V,bf,gg,bv] [1,bS,be,0x6fd0486d89c0,t,eI,77493105671826,bD,b7,dM,eH,bm,x,w,r,eH,eN],p [o,bc,bJ,eg,gi,gj,b,bH,gk,l,c,b0,b3,V,bf,b1,ef] [1,bS,be,40652178126592,b7,6935443768512,3811250581358,bE,6935443768512,bm,41636002765760,749834093550,x,w,r,-6191491377344,5308769515381]]
@[reducible] def c15:List FQ.C:=[p [e,y,q,c,d5,bp,b,bT,d6,h,f,g,j,B,i] [43,0xf6bfe07d5d10,0xd2c7a5fa9c90,eV,eV,19774520254528,bx,397721791987440,0xab736c06d70,0x54877c9639830,bA,bz,bB,20207938946704,-302123099303289],p [e,bG,q,c,bp,b,y,h,U,b2,f,g,j,bh,i] [43,bN,dJ,dR,cW,bx,dL,dS,bL,dQ,bA,bz,bB,dE,di],p [e,bG,h,c,q,b,y,bp,U,b2,f,g,j,bh,i] [43,bN,dS,dR,dJ,bx,dL,cW,bL,dQ,bA,bz,bB,dE,di],p [e,h,q,c,bp,b,y,bG,U,b2,f,g,j,bh,i] [43,dS,dJ,dR,cW,bx,dL,bN,bL,dQ,bA,bz,bB,dE,di],p [e,h,c,bG,q,b,y,bp,U,b2,f,g,j,bh,i] [43,dS,dR,bN,dJ,bx,dL,cW,bL,dQ,bA,bz,bB,dE,di],p [e,bU,h,cO,bh,b,y,bc,bp,d,f,g,j,q,i] [43,bN,dG,870210549509120,dk,bx,283085979372160,0x6f681c3ad9c00,cF,bL,bA,bz,bB,0x5c81b9fe30200,dj],p [e,bU,bh,bp,h,c,b,y,U,b2,f,g,j,q,i] [43,bN,dk,cF,dG,ev,bx,et,bL,ew,bA,bz,bB,eu,dj],p [e,bU,h,c,q,b,y,bp,U,b2,f,g,j,bh,i] [43,bN,dG,ev,eu,bx,et,cF,bL,ew,bA,bz,bB,dk,dj],p [e,bU,h,U,b2,b,c,bp,y,q,f,g,j,bh,i] [43,bN,dG,bL,ew,bx,ev,cF,et,eu,bA,bz,bB,dk,dj],p [e,cc,h,bh,bc,b,d,cO,bp,y,f,g,j,q,i] [43,bN,eT,es,0x553008483cc00,bx,bL,647024832158720,d0,283085979372160,bA,bz,bB,0x58b3648442a00,eo],p [e,cc,h,q,c,b,y,bp,U,b2,f,g,j,bh,i] [43,bN,eT,0x52e2d3b4a6000,0x5d090cf9ca00,bx,0x3aaf7597fb080,d0,bL,0x4fd46ce806080,bA,bz,bB,es,eo],p [e,cc,h,c,q,b,y,bp,U,b2,f,g,j,bh,i] [43,bN,eT,0x5d090cf9ca00,0x52e2d3b4a6000,bx,0x3aaf7597fb080,d0,bL,0x4fd46ce806080,bA,bz,bB,es,eo],p [e,e4,q,c,y,b,bT,d6,h,B,f,g,j,d7,i] [43,19774520254528,0xaeff8e78dad8,39342294811064,0x8b6799f817e8,bx,476406381609568,0xab736c06d70,0x59007f8671ba0,433418692176,bA,bz,bB,eV,-302123099303289],p [e,q,c,h,e4,b,d7,y,U,b2,B,f,g,em,i] [43,0xb24a213e9200,0xa7cd4c77200,0x4e243b814a4c0,dz,bx,dz,372146518154880,bL,0x8b3352376880,8927428694016,bA,bz,bB,-0xad9a7919ee99]]
@[reducible] def c16:List FQ.C:=[p [o,fk,b1,b0,bu,b9,l,fl,bq,D,d,br,V,bI,bc,cx] [9,3347785760256,430666468112448,41049762074172,2158850232000,316740957855522,0xcbc9052959c0,0x76192b3c8a40,0x8d5de3b85100,59250553822080,69114565437120,eU,eS,eA,932863093595584,-63775189707939],p [o,ee,b0,b1,fi,l,A,b9,bX,c,eh,b3,V,bf,cQ,bv] [5,9399041370560,cd,dy,eR,498194790686080,408920503745920,345858838702938,z,53086818653056,58394424779520,cn,cm,co,0x6072fcab11c0,54029470728055],p [o,dc,gl,bc,b1,A,b9,dd,b0,D,d,b3,V,bf,ch,bv] [31,eP,bS,0x68977be61ecc0,0x60fea2ceda0a0,695309874758592,0xd1180f872616e,0x43320a3c52f20,0x8098c4c97824,0xb99d4c4a5080,0xd883f615f740,26525798050939,23293935983118,38522053690378,609771499567776,628590601628821],p [o,fk,b0,bu,bq,b9,l,fl,bc,D,d,b3,V,bf,b1,bv] [9,3347785760256,41049762074172,2158850232000,0x8d5de3b85100,316740957855522,0xcbc9052959c0,0x76192b3c8a40,932863093595584,59250553822080,69114565437120,eU,eS,eA,430666468112448,63775189707939],p [o,gm,bJ,b1,bq,l,A,b9,b0,cg,bj,d,b3,V,bf,bk] [27,0x77340c2029e9,20086714561536,766629723789632,283965193919296,0x3d7eb5eae2000,0x500b181b08880,628835440581990,0x7000ed75aab4,0x94fbb66f2780,0x5fd14ea96c80,29592034845120,23103114431463,20288266824006,33551466117426,39445605343104],p [o,l,fj,c,gn,bu,b1,b5,A,b8,B,bj,d,b3,V,bP,ei] [15,cI,cd,cA,49142409135771,ck,-0xc362c0928840,bK,cG,bK,bd,cp,cC,cz,cV,cD,-0xfd17463750a6],p [o,go,ei,l,bq,b1,A,bJ,b0,cg,bj,d,b3,V,bP,bk] [27,0x77340c2029e9,628835440581990,0x3d7eb5eae2000,283965193919296,766629723789632,0x500b181b08880,20086714561536,0x7000ed75aab4,0x94fbb66f2780,0x5fd14ea96c80,29592034845120,23103114431463,20288266824006,33551466117426,39445605343104]]
@[reducible] def c17:List FQ.C:=[p [o,bV,c,b8,bu,dg,l,b5,A,b0,B,bj,d,gp,bW,ek,ej,fb] [15,dr,cA,bK,ck,dH,cI,bK,cG,d4,bd,cp,cC,cD,7678503456861,3592755889809,cz,301081827479922]]
end _F559_1
private theorem _k16:FQ.allOk 1 _F559_1.c0=true:=by decide +kernel
private theorem _k17:FQ.allOk 2 _F559_1.c1=true:=by decide +kernel
private theorem _k18:FQ.allOk 3 _F559_1.c2=true:=by decide +kernel
private theorem _k19:FQ.allOk 5 _F559_1.c3=true:=by decide +kernel
private theorem _k20:FQ.allOk 6 _F559_1.c4=true:=by decide +kernel
private theorem _k21:FQ.allOk 7 _F559_1.c5=true:=by decide +kernel
private theorem _k22:FQ.allOk 8 _F559_1.c6=true:=by decide +kernel
private theorem _k23:FQ.allOk 9 _F559_1.c7=true:=by decide +kernel
private theorem _k24:FQ.allOk 14 _F559_1.c8=true:=by decide +kernel
private theorem _k25:FQ.allOk 15 _F559_1.c9=true:=by decide +kernel
private theorem _k26:FQ.allOk 15 _F559_1.c10=true:=by decide +kernel
private theorem _k27:FQ.allOk 15 _F559_1.c11=true:=by decide +kernel
private theorem _k28:FQ.allOk 16 _F559_1.c12=true:=by decide +kernel
private theorem _k29:FQ.allOk 16 _F559_1.c13=true:=by decide +kernel
private theorem _k30:FQ.allOk 17 _F559_1.c14=true:=by decide +kernel
private theorem _k31:W.ok 15 _F559_1.c15=true:=by decide +kernel
private theorem _k32:W.ok 16 _F559_1.c16=true:=by decide +kernel
private theorem _k33:W.ok 17 _F559_1.c17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem SB73P32x1018n0:Rules53 .p 32 ⟨48595782181440,48595782181440,-81784100749184,13465480935724,27426569438868,-40892050374592,-12067777119508,0,4561084674908,81784100749184,743952391168,1096001290560,-13132816848238,0,855670904869,751417289778,1242646893238⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F0:=h.pay.pole.1;have F2:=h.pay.floor;have F3:=h.pay.pos;have F4:=h.q.he.1;have F6:=h.q.hv.1;have F7:=h.q.hv.2;have F8:=h.q.hc;have F9:=h.q.hL;have G0:=h.q.hi;have G1:=h.q.hr;have G3:=h.q.hX;have G5:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q5,y8,t4⟩|⟨q3,q5,y8,t4,w7⟩|⟨q3,q5⟩|⟨q3,q5,y8⟩|⟨q3,q5⟩|⟨q3,q5,y8⟩|⟨q3,q5,y8⟩|⟨q3,q5⟩
  ·exact FQ.g14 _k24 0 q3 erz ezr F8 G0 F3 F0 un q5 y8 t4
  ·exact FQ.g14 _k24 1 q3 erz ezr F8 G0 F3 F0 un q5 y8 w7
  ·rcases h.noGPay with q0|⟨q0,q6⟩|q0
   ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩
    ·rcases h.cash67 with q2|⟨q2,y1⟩
     ·exact False.elim (FQ.f1 _k16 0 q2 q1)
     ·exact W.g15 _k31 0 ezr G1 F4 az q0 F8 hz.hw y1 erz F9 G3 q5 F3 q3
    ·exact FQ.g15 _k25 0 F6 h.so G5 F7 F8 h.b0 q7 F3 q1 ut F9 G3 q5 q0 q3
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,y1⟩|q2|q2|q2
     ·exact False.elim (FQ.f1 _k16 1 q2 q1)
     ·exact False.elim (FQ.f3 _k18 0 q2 q7)
     ·exact FQ.g15 _k25 1 y4 ezr F4 erz F8 hz.hw F0 un F9 G3 q5 q2 q3
     ·exact FQ.g15 _k25 2 q2 erz F7 F8 hz.hw F4 G1 q1 ut F9 G3 q5 G5 q3
     ·exact FQ.g15 _k25 3 G5 F6 F7 F8 ezr erz y1 F0 un F9 G3 q5 F4 q3
     ·exact FQ.g15 _k25 4 q2 F7 ezr erz F8 F4 y6 q1 ut F9 G3 q5 q3
     ·exact FQ.g15 _k25 5 q2 erz ezr G5 F8 F4 un F0 F7 F9 G3 q5 F6 q3
     ·exact FQ.g15 _k25 6 q2 erz ezr G5 F8 F4 F6 G1 ut F9 G3 q5 F7 q3
    ·rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
     ·rcases h.zero66 with q4|q4|q4|q4
      ·exact False.elim (FQ.f1 _k16 1 q4 q1)
      ·exact False.elim (FQ.f3 _k18 1 q7 q4)
      ·rcases h.alignedZero73 q1 q7 with ⟨y0,alignedPay⟩|⟨⟨y0,t9⟩,alignedPay⟩|⟨y0,alignedPay⟩|⟨y0,alignedPay⟩|⟨y0,alignedPay⟩
       ·rcases alignedPay with y5|y5
        ·exact W.g15 _k31 1 y4 G1 F4 q0 F8 ezr erz F0 un F9 G3 q5 y5 q3
        ·exact FQ.g15 _k25 7 y5 hz.hw G5 G1 ut F8 F7 q1 erz F9 G3 q5 F4 q3
       ·rcases alignedPay with y5|⟨y5,x0⟩
        ·exact W.g15 _k31 2 y4 erz F4 G1 F8 ezr q0 F0 un F9 G3 q5 y5 q3
        ·exact FQ.g15 _k25 8 G5 x0 F7 F4 F8 ezr erz F0 un F9 G3 q5 F6 q3
       ·exact FQ.g15 _k25 9 y4 y0 F4 G1 F8 q2 erz q1 ut F9 G3 q5 q3
       ·rcases alignedPay with y5|y5
        ·exact W.g15 _k31 3 erz G1 F4 q0 F8 ezr y4 F0 un F9 G3 q5 y5 q3
        ·exact FQ.g15 _k25 10 y5 F4 erz G1 F8 q2 G5 q1 ut F9 G3 q5 F7 q3
       ·rcases alignedPay with y5|y5
        ·exact W.g15 _k31 4 erz F4 y4 G1 F8 ezr q0 F0 un F9 G3 q5 y5 q3
        ·exact FQ.g15 _k25 11 y5 F4 G5 G1 F8 ezr erz q1 ut F9 G3 q5 F7 q3
      ·exact FQ.g15 _k25 12 y4 q4 ez q0 F8 y6 q2 q1 ut F9 G3 q5 erz q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact False.elim (FQ.f7 _k21 0 vr F4 q0 y6 q2 F7 vw q3)
    ·exact FQ.g15 _k25 13 y4 F7 ezr F8 erz y6 q1 ut F9 G3 q5 q3
    ·rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
     ·rcases h.zero66 with q4|q4|q4|q4
      ·exact False.elim (FQ.f1 _k16 1 q4 q1)
      ·exact False.elim (FQ.f3 _k18 1 q7 q4)
      ·rcases h.alignedZero73 q1 q7 with ⟨y0,alignedPay⟩|⟨⟨y0,t9⟩,alignedPay⟩|⟨y0,alignedPay⟩|⟨y0,alignedPay⟩|⟨y0,alignedPay⟩
       ·rcases alignedPay with y5|y5
        ·exact W.g15 _k31 5 y4 erz re y5 F8 ezr q2 q0 ut F9 G3 q5 G1 q3
        ·exact FQ.g15 _k25 14 G1 y5 F4 F6 G5 F8 q1 erz ut F9 G3 q5 F7 q3
       ·rcases alignedPay with y5|⟨y5,x0⟩
        ·exact W.g15 _k31 6 y4 y5 q0 erz F4 F8 ezr F0 un F9 G3 q5 G1 q3
        ·exact FQ.g15 _k25 15 erz F7 G5 F4 F8 ezr x0 G1 F6 F9 G3 q5 ut q3
       ·exact FQ.g15 _k25 16 y4 y0 F4 ezr F8 erz F7 G1 q1 ut F9 G3 q5 q3
       ·rcases alignedPay with y5|y5
        ·exact W.g15 _k31 7 y4 erz F4 G1 F8 ezr q0 F0 un F9 G3 q5 y5 q3
        ·exact FQ.g15 _k25 17 y5 ezr F4 F7 F8 erz G5 G1 q1 ut F9 G3 q5 q3
       ·rcases alignedPay with y5|y5
        ·exact W.g15 _k31 8 y4 erz F0 un F8 F4 q0 ezr G1 F9 G3 q5 y5 q3
        ·exact FQ.g15 _k25 18 y5 ezr F7 F8 erz G5 G1 q1 ut F9 G3 q5 F4 q3
      ·exact FQ.g15 _k25 19 y4 ez erz q0 F8 q2 q4 y6 q1 ut F9 G3 q5 q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact False.elim (FQ.f7 _k21 1 vw F4 q0 q2 vr y6 F7 q3)
    ·rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
     ·rcases h.zero66 with q4|q4|q4|q4
      ·exact False.elim (FQ.f1 _k16 1 q4 q1)
      ·exact False.elim (FQ.f3 _k18 1 q7 q4)
      ·rcases h.alignedZero73 q1 q7 with ⟨y0,alignedPay⟩|⟨⟨y0,t9⟩,alignedPay⟩|⟨y0,alignedPay⟩|⟨y0,alignedPay⟩|⟨y0,alignedPay⟩
       ·rcases alignedPay with y5|y5
        ·exact W.g15 _k31 9 y4 erz y5 q2 F8 ut re q0 ezr F9 G3 q5 G1 q3
        ·exact FQ.g15 _k25 20 G1 y5 ut G5 F8 q1 erz F6 F4 F9 G3 q5 F7 q3
       ·rcases alignedPay with y5|⟨y5,x0⟩
        ·exact W.g15 _k31 10 y4 erz G1 F4 F8 ezr q0 F0 un F9 G3 q5 y5 q3
        ·exact FQ.g15 _k25 21 x0 ut G5 F4 F8 ezr F7 G1 F6 F9 G3 q5 erz q3
       ·exact FQ.g15 _k25 22 y4 y0 F4 F8 erz F7 G1 q1 ut F9 G3 q5 ezr q3
       ·rcases alignedPay with y5|y5
        ·exact W.g15 _k31 11 y4 erz F4 G1 F8 ezr q0 F0 un F9 G3 q5 y5 q3
        ·exact FQ.g15 _k25 23 G5 y5 F4 F8 erz F7 G1 q1 ut F9 G3 q5 ezr q3
       ·rcases alignedPay with y5|y5
        ·exact W.g15 _k31 11 y4 erz F4 G1 F8 ezr q0 F0 un F9 G3 q5 y5 q3
        ·exact FQ.g15 _k25 24 G5 y5 F4 F8 erz F7 G1 q1 ut F9 G3 q5 ezr q3
      ·exact FQ.g15 _k25 25 y4 ez erz q0 F8 q2 q4 y6 q1 ut F9 G3 q5 q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact False.elim (FQ.f7 _k21 2 F4 q0 q2 vr vw y6 F7 q3)
   ·rcases h.cash67 with q1|⟨q1,q7⟩
    ·exact False.elim (FQ.f1 _k16 0 q1 q0)
    ·exact W.g15 _k31 12 F2 G1 F4 ezr F8 hz.hw q7 erz F3 F9 G3 q5 av q3
   ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩
    ·rcases h.cash67 with q2|⟨q2,y1⟩
     ·exact False.elim (FQ.f1 _k16 0 q2 q1)
     ·exact FQ.g15 _k25 26 q0 ezr F6 az F8 hz.hw y1 erz F7 F9 G3 q5 av q3
    ·exact FQ.g15 _k25 27 q0 G5 ez ezr F7 F8 q7 F0 un F9 G3 q5 G0 q3
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,y1⟩|q2|q2|q2
     ·exact False.elim (FQ.f1 _k16 1 q2 q1)
     ·exact False.elim (FQ.f3 _k18 1 q7 q2)
     ·exact FQ.g15 _k25 1 y4 ezr F4 erz F8 hz.hw F0 un F9 G3 q5 q2 q3
     ·exact FQ.g15 _k25 2 q2 erz F7 F8 hz.hw F4 G1 q1 ut F9 G3 q5 G5 q3
     ·exact FQ.g15 _k25 28 G1 erz F7 F8 F0 F6 y1 ezr G5 F9 G3 q5 F4 q3
     ·exact FQ.g15 _k25 4 q2 F7 ezr erz F8 F4 y6 q1 ut F9 G3 q5 q3
     ·exact FQ.g15 _k25 29 q2 F7 F0 F8 F4 F6 erz ezr un F9 G3 q5 G5 q3
     ·exact FQ.g15 _k25 30 q2 F7 ezr F0 F8 F4 F6 G5 un F9 G3 q5 erz q3
    ·rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
     ·rcases h.zero66 with q4|q4|q4|q4
      ·exact False.elim (FQ.f1 _k16 1 q4 q1)
      ·exact False.elim (FQ.f3 _k18 1 q7 q4)
      ·rcases h.alignedZero73 q1 q7 with ⟨y0,alignedPay⟩|⟨⟨y0,t9⟩,alignedPay⟩|⟨y0,alignedPay⟩|⟨y0,alignedPay⟩|⟨y0,alignedPay⟩
       ·rcases alignedPay with y5|y5
        ·exact FQ.g15 _k25 31 G1 F4 erz F8 ezr y0 F0 F6 F9 G3 q5 y5 q3
        ·exact FQ.g15 _k26 0 y5 F6 G1 F4 F8 erz G5 q1 ut F9 G3 q5 F7 q3
       ·rcases alignedPay with y5|⟨y5,x0⟩
        ·exact FQ.g15 _k26 1 t9 F4 G1 F8 ezr erz F0 un F9 G3 q5 y5 q3
        ·exact FQ.g15 _k26 2 G5 x0 erz F4 F8 ezr F7 q1 ut F9 G3 q5 G1 q3
       ·exact FQ.g15 _k26 3 y4 y0 F4 erz F8 ezr F0 un F9 G3 q5 G1 q3
       ·rcases alignedPay with y5|y5
        ·exact FQ.g15 _k26 4 y0 G1 F4 erz F8 ezr y4 F0 un F9 G3 q5 y5 q3
        ·exact FQ.g15 _k26 5 y5 erz F4 F7 F8 ezr G5 q1 ut F9 G3 q5 G1 q3
       ·rcases alignedPay with y5|y5
        ·exact FQ.g15 _k26 6 y0 F4 y4 G1 F8 ezr erz F0 un F9 G3 q5 y5 q3
        ·exact FQ.g15 _k26 7 y5 F4 G5 erz F8 ezr F7 q1 ut F9 G3 q5 G1 q3
      ·rcases h.zero67 with y0|y0|y0|⟨y0,t9⟩|y0|y0|y0
       ·exact False.elim (FQ.f1 _k16 1 y0 q1)
       ·exact False.elim (FQ.f3 _k18 0 y0 q7)
       ·exact FQ.g15 _k26 8 F6 G1 F4 F8 q4 y0 q1 ut F9 G3 q5 erz q3
       ·exact FQ.g15 _k26 9 re F4 G0 q4 erz F8 q2 y0 q1 ut F9 G3 q5 q3
       ·exact FQ.g15 _k26 10 y4 y0 F4 re F8 q2 erz q1 ut F9 G3 q5 q3
       ·exact FQ.g15 _k26 11 y0 q4 erz F4 F8 q2 y4 G1 q1 ut F9 G3 q5 q3
       ·exact FQ.g15 _k26 12 y0 q4 G0 G1 F8 q2 y6 q1 ut F9 G3 q5 erz q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact FQ.g15 _k26 13 y4 vr ez erz F8 G0 F7 uv ut F9 G3 q5 y1 q3
    ·exact FQ.g15 _k25 13 y4 F7 ezr F8 erz y6 q1 ut F9 G3 q5 q3
    ·rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
     ·rcases h.alignedZero73 q1 q7 with ⟨q4,alignedPay⟩|⟨⟨q4,o9⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with y0|y0
       ·exact FQ.g15 _k26 14 hz.hw ut F4 F8 q4 G1 q1 erz F9 G3 q5 y0 q3
       ·exact FQ.g15 _k26 15 G1 y0 G5 ez F4 F8 F6 erz q1 ut F9 G3 q5 q3
      ·rcases alignedPay with y0|⟨y0,t9⟩
       ·exact FQ.g15 _k26 16 y0 o9 G1 erz F8 ezr F0 un F9 G3 q5 F4 q3
       ·exact FQ.g15 _k26 17 F7 t9 G5 G1 erz F8 ezr F0 F6 F9 G3 q5 F4 q3
      ·exact FQ.g15 _k25 16 y4 q4 F4 ezr F8 erz F7 G1 q1 ut F9 G3 q5 q3
      ·rcases alignedPay with y0|y0
       ·exact FQ.g15 _k26 18 y4 q4 F4 G1 F8 ezr erz F0 un F9 G3 q5 y0 q3
       ·exact FQ.g15 _k25 17 y0 ezr F4 F7 F8 erz G5 G1 q1 ut F9 G3 q5 q3
      ·rcases alignedPay with y0|y0
       ·exact FQ.g15 _k26 19 y4 q4 F0 un F8 F4 erz ezr G1 F9 G3 q5 y0 q3
       ·exact FQ.g15 _k25 18 y0 ezr F7 F8 erz G5 G1 q1 ut F9 G3 q5 F4 q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact FQ.g15 _k26 20 y4 erz ez F7 F8 G0 vr uv ut F9 G3 q5 y1 q3
    ·rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
     ·rcases h.alignedZero73 q1 q7 with ⟨q4,alignedPay⟩|⟨⟨q4,o9⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with y0|y0
       ·exact FQ.g15 _k26 14 hz.hw ut F4 F8 q4 G1 q1 erz F9 G3 q5 y0 q3
       ·exact FQ.g15 _k26 15 G1 y0 G5 ez F4 F8 F6 erz q1 ut F9 G3 q5 q3
      ·rcases alignedPay with y0|⟨y0,t9⟩
       ·exact FQ.g15 _k26 21 o9 G1 F4 F8 ezr erz F0 un F9 G3 q5 y0 q3
       ·exact FQ.g15 _k26 22 t9 G5 G1 F4 F8 ezr erz F0 F6 F9 G3 q5 F7 q3
      ·exact FQ.g15 _k25 22 y4 q4 F4 F8 erz F7 G1 q1 ut F9 G3 q5 ezr q3
      ·rcases alignedPay with y0|y0
       ·exact FQ.g15 _k26 23 y4 q4 F4 G1 F8 ezr erz F0 un F9 G3 q5 y0 q3
       ·exact FQ.g15 _k25 23 G5 y0 F4 F8 erz F7 G1 q1 ut F9 G3 q5 ezr q3
      ·rcases alignedPay with y0|y0
       ·exact FQ.g15 _k26 24 y4 q4 F4 G1 F8 ezr erz F0 un F9 G3 q5 y0 q3
       ·exact FQ.g15 _k25 24 G5 y0 F4 F8 erz F7 G1 q1 ut F9 G3 q5 ezr q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact FQ.g15 _k26 25 y4 erz ez F7 F8 G0 vr uv ut F9 G3 q5 y1 q3
  ·exact W.g15 _k31 13 G1 F4 erz F2 F8 av ezr F0 un F3 F9 G3 y8 q3
  ·rcases h.fix with q0|⟨q0,q6,q9⟩
   ·rcases h.noGPay with q1|⟨q1,q7⟩|q1
    ·exact FQ.g15 _k26 26 F6 ez az hz.hw F8 q1 F7 F3 q0 ut F9 G3 q5 q3
    ·exact False.elim (FQ.f1 _k16 1 q1 q0)
    ·exact FQ.g15 _k26 27 q1 G1 h.q.ha az ez F8 erz F7 q0 ut F9 G3 q5 q3
   ·rcases h.cash67 with q1|⟨q1,q7⟩
    ·exact False.elim (FQ.f1 _k16 1 q0 q1)
    ·exact FQ.g15 _k26 28 F2 F4 ezr F7 F8 erz q7 av hz.hw F9 G3 q5 G1 q3
  ·exact FQ.g14 _k24 2 kz kwz ez F8 G0 F3 uk ut F9 q5 y8 uv q3
  ·exact FQ.g14 _k24 3 kz kwz ez F8 G0 F3 uk ut F9 G3 y8 uv q3
  ·rcases h.vCases with q0|⟨q0,q6,q9,y3,w0,x9⟩
   ·exact FQ.g14 _k24 4 h.q.hK h.q.he.2 kwz ut F8 G0 uk F3 q0 F9 G3 q5 q3
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    exact FQ.g14 _k24 5 ut ez kwz G0 F8 kz F3 q0 F9 G3 q5 uv q3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F3:=h.pay.pos;have F4:=h.q.he.1;have F8:=h.q.hc;have F9:=h.q.hL;have G0:=h.q.hi;have G3:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q5⟩|⟨q3,q5,y8⟩|⟨q3,q5,y8⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·exact FQ.g15 _k26 29 G0 q0 ie uk h.so F8 h.b0 F3 uv ut F9 G3 q5 h.q.he.2 hg
   ·exact FQ.g16 _k28 0 q3 q0 ie h.so h.q.ha F8 h.b0 F4 G0 F3 av ut F9 G3 q5 hg
  ·rcases hf with q0|q0
   ·exact FQ.g15 _k26 30 h.so q5 ie G0 F8 h.b0 q0 F3 uv ut F9 G3 y8 F4 hg
   ·exact FQ.g16 _k28 1 h.so q5 ie F4 G0 F8 h.b0 av q0 F3 h.pay.pole.1 un F9 G3 y8 hg
  ·rcases hf with q0|q0
   ·exact FQ.g15 _k26 31 F3 h.so q0 ie G0 F8 h.b0 hg uv ut q5 G3 y8 F4 q3
   ·exact FQ.g16 _k28 2 F3 h.so q0 ie F4 G0 F8 h.b0 av hg un h.pay.pole.1 q5 G3 y8 q3
  ·exact FQ.g16 _k28 3 hw h.pay.floor ie h.q.he.2 her gr av cm G0 uv ut F9 G3 q5 q3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F3:=h.pay.pos;have F4:=h.q.he.1;have F8:=h.q.hc;have G0:=h.q.hi;have G8:=h.b0;have G9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q8|q8
  ·specialize eqn q8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k30 0 hk F4 G9 h.q.ha q0 F8 G8 ie G0 F3 av ut wax0 hX wax1 lmu hg
    ·exact FQ.g16 _k28 4 G9 hk G0 q0 F8 G8 ie F3 uv ut wax0 hX wax1 lmu F4 hg
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k30 1 hk F4 G9 h.q.ha wax3 F8 G8 ie G0 F3 av ut hg wax0 q0 xmu wax1
    ·exact FQ.g16 _k28 5 G9 hk G0 wax3 F8 G8 ie F3 uv ut hg wax0 q0 xmu F4 wax1
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k30 2 hk F4 G9 h.q.ha wax0 F8 G8 ie G0 F3 av ut hg q0 xmu lmu wax3
    ·exact FQ.g16 _k28 6 G9 hk G0 wax0 F8 G8 ie F3 uv ut hg q0 xmu lmu F4 wax3
   ·exact FQ.g15 _k27 0 G8 re ur ie q8 hk G9 G0 F3 uk ut wax1 cm wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact W.g17 _k33 0 hk F4 G9 h.q.ha q0 G0 G8 ie cm F3 av ut y hX xmu lmu q8
   ·exact FQ.g16 _k28 7 G9 hk G0 q0 ie G8 F4 cm F3 ut y rv xmu lmu ur q8
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F0:=h.pay.pole.1;have F2:=h.pay.floor;have F3:=h.pay.pos;have F4:=h.q.he.1;have F5:=h.q.he.2;have F6:=h.q.hv.1;have F7:=h.q.hv.2;have F8:=h.q.hc;have F9:=h.q.hL;have G0:=h.q.hi;have G2:=h.q.ha;have G3:=h.q.hX;have G8:=h.b0;have G9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,y9⟩|⟨q8,y9⟩|⟨q8,y9⟩
  ·specialize one q8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k22 0 hw high.eq G8 F7 F6 G9 G2 wax0 hg)
   ·exact False.elim (FQ.f8 _k22 1 F6 hw F7 G2 G9 G8 wax0 high.eq hg)
   ·exact FQ.g16 _k28 8 hw high.eq ut F6 G2 G9 F8 G8 av hg ie F3 wax1 G3 wax2 wax0
   ·rcases splitGap53 h.q.hp (by decide) (14) with q0|q0
    ·exact FQ.g16 _k28 9 G9 high.eq G2 ie av F8 G8 q0 hg F3 F0 F6 F9 G3 wax1 wax0
    ·exact FQ.g16 _k28 10 q0 F8 av G0 cm high.eq G8 wax0 F3 F4 ut F9 G3 wax1 G9 ie
   ·rcases step53 r (25) with q0|q0
    ·exact FQ.g16 _k28 11 q0 high.eq G8 F6 G2 F8 G9 F3 hg ie av ut wax1 wax2 wax3 wax0
    ·rcases h.uCases with q1|⟨q1,q7,y6,y4,w4⟩
     ·rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
      ·rcases step53 k (19) with q4|q4
       ·exact FQ.g15 _k27 1 F3 F6 G9 q1 q4 q0 q8 G8 ie cm ut wax1 wax2 wax3 wax0
       ·exact FQ.g15 _k27 2 F4 q0 G0 q4 q1 q8 q2 cm F3 ut wax1 wax2 wax3 wax0
      ·exact FQ.g16 _k28 12 ie G9 G0 q1 y1 F3 F8 q2 G8 hg high.eq ut wax1 wax2 wax3 wax0
     ·exact FQ.g16 _k28 13 G0 G9 wax0 q7 y6 F8 F4 uv hg G8 high.eq q1 wax1 wax2 wax3 F3
   ·rcases step53 r (22) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
     ·exact False.elim (FQ.f9 _k23 0 F7 F6 q1 G2 high.eq F5 G8 hg G9 wax0)
     ·exact False.elim (FQ.f9 _k23 1 ie high.eq F6 q0 G2 G9 G8 hg q1 wax0)
    ·rcases h.uCases with q1|⟨q1,q7,y6,y4,w4⟩
     ·rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q4|q4
       ·exact FQ.g15 _k27 3 G0 F3 G9 cm q8 G8 q2 q4 q0 q1 ut F9 wax1 wax2 wax0
       ·rcases step53 k (21) with y0|y0
        ·exact FQ.g15 _k27 4 cm q1 F3 ie q8 G9 q4 G8 y0 ut F9 wax1 wax2 F6 wax0
        ·exact FQ.g15 _k27 5 cm q4 F3 G0 q8 q2 F4 q1 ut F9 wax1 wax2 y0 wax0
      ·rcases splitGap53 h.q.hp (by decide) (11) with q4|q4
       ·exact False.elim (FQ.f6 _k20 0 high.eq y1 F5 t3 hg q4 wax0)
       ·exact FQ.g16 _k28 14 high.eq F2 q2 uv cm G0 q8 q4 ie ut F9 wax1 wax2 y1 wax0
     ·rcases step53 k (21) with q2|q2
      ·rcases step53 e (0) with q4|q4
       ·exact False.elim (FQ.f9 _k23 2 high.eq q4 q2 F6 G9 G8 hg y6 ie wax0)
       ·exact FQ.g16 _k28 15 high.eq q4 q2 uv F3 G8 F8 G9 hg y6 q7 q1 F9 wax1 wax2 wax0
      ·rcases h.fix with q4|⟨q4,o9,t2⟩
       ·exact False.elim (FQ.f1 _k16 1 q7 q4)
       ·rcases h.cash67 with y0|⟨y0,t9⟩
        ·exact False.elim (FQ.f1 _k16 1 q7 y0)
        ·rcases step53 r (24) with y5|y5
         ·exact False.elim (FQ.f5 _k19 0 high.eq q2 y6 hg y5 wax0)
         ·exact FQ.g16 _k28 16 F3 y5 F4 high.eq q1 q8 uv t9 q2 G0 F9 wax1 wax2 cm wax0
   ·rcases h.vCases with q0|⟨q0,q6,q9,y3,w0,x9⟩
    ·rcases h.mains60 high with ⟨q1,q7⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4,w4⟩|⟨q1,q7,y6,y4,w4⟩
     ·rcases h.cash67 with q2|⟨q2,y1⟩
      ·exact False.elim (FQ.f1 _k16 1 q1 q2)
      ·exact FQ.g16 _k28 17 F2 cm q0 ie high.eq q8 lm y1 G0 high.w2 av wax1 G3 wax2 wax0
     ·exact FQ.g16 _k28 18 y4 q0 F4 q7 lm high.eq q8 cm G2 q1 ut wax1 G3 wax2 wax0
     ·exact W.g16 _k32 0 y4 high.eq cm G2 q8 G0 q7 lm q1 ut wax1 G3 wax2 q0 wax0
     ·exact FQ.g16 _k28 19 y4 G0 q7 high.eq ie q8 lm cm F4 q1 ut wax1 G3 wax2 wax0
     ·exact FQ.g16 _k28 20 y4 G0 cm F4 high.eq q8 ie q7 lm q1 ut wax1 G3 wax2 wax0
    ·exact FQ.g16 _k28 21 q0 F2 G0 high.eq q8 ie cm high.w2 uv ut wax1 G3 wax2 q6 wax0
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3,w0⟩|⟨q0,q6,q9,y3,w0⟩
     ·rcases h.cash67 with q1|⟨q1,q7⟩
      ·exact False.elim (FQ.f1 _k16 1 q0 q1)
      ·rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with q4|q4
        ·exact FQ.g16 _k28 22 F6 q4 F5 F2 lm F8 G2 q7 high.w2 F7 av F9 G3 wax1 wax0
        ·rcases h.uCases with y0|⟨y0,t9,k2,p7,p8⟩
         ·rcases splitGap53 h.modT (by decide) (26) with y5|y5
          ·rcases step53 k (34) with t1|t1
           ·exact FQ.g16 _k28 23 F6 cm high.eq t1 ie q4 q8 lm q7 y5 y0 F9 G3 wax1 wax0
           ·exact FQ.g16 _k28 24 y5 G0 F4 eq7 q4 high.eq q8 q2 q7 t1 y0 F9 G3 wax1 cm
          ·rcases step53 k (34) with t1|t1
           ·exact FQ.g16 _k28 25 lm y0 high.eq q7 q8 cm t1 ie F2 q4 F9 G3 wax1 F6 wax0
           ·rcases step53 T (110) with t7|t7
            ·rcases splitGap53 h.modT (by decide) (27) with t6|t6
             ·exact FQ.g16 _k28 26 F4 y0 t1 t6 q2 q7 q8 cm G0 high.eq q4 F9 G3 wax1 eq7
             ·exact False.elim (FQ.f2 _k17 0 t6 un t7)
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with t6|t6
             ·rcases splitGap53 h.modT (by decide) (27) with w6|w6
              ·exact False.elim (FQ.f2 _k17 1 t7 w6 y0)
              ·exact FQ.g17 _k30 3 q2 F2 F4 cm high.eq q8 y0 w6 q4 ay G0 F9 G3 wax1 t6 wax0
             ·exact FQ.g17 _k30 4 q2 F2 t1 t7 t6 F8 y0 ya G0 F4 cm F9 G3 wax1 high.eq eq7
         ·rcases splitGap53 h.q.hp (by decide) (11) with y5|y5
          ·exact FQ.g16 _k28 27 high.eq cm ie y5 lm q8 k2 q7 F2 um F9 G3 wax1 q2 wax0
          ·rcases splitGap53 h.modT (by decide) (26) with t1|t1
           ·exact W.g16 _k32 1 t1 cm high.eq high.w5 G0 ie q8 q7 F4 um F9 G3 wax1 y5 wax0
           ·exact FQ.g16 _k28 28 um F4 t1 q2 high.w5 q8 ie high.eq F2 y5 F9 G3 wax1 cm wax0
       ·exact False.elim (FQ.f1 _k16 1 q0 w3)
     ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
      ·exact FQ.g16 _k28 29 y3 av F7 lm q6 F8 hg F5 F0 un F9 G3 wax1 q1 wax0
      ·rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
       ·rcases step53 p (239) with q4|q4
        ·exact W.g16 _k32 2 y3 q4 q2 high.eq ie q8 q6 cm q0 ut F9 G3 wax1 q1 wax0
        ·exact FQ.g16 _k28 30 high.eq F4 q2 q1 q8 cm G0 wax0 q0 ut F9 G3 wax1 q6 q4
       ·exact FQ.g16 _k28 31 y3 high.eq high.w2 G0 q2 q8 ie cm uv ut F9 G3 wax1 y1 wax0
     ·rcases h.vCases with q1|⟨q1,q7,y6,y4,w4,t5⟩
      ·exact W.g16 _k32 3 y3 cm G2 lm q8 G0 q6 q1 q0 ut F9 G3 wax1 high.eq wax0
      ·exact False.elim (FQ.f6 _k20 1 G0 q9 high.w2 F5 q1 q7)
     ·exact FQ.g16 _k29 0 y3 G0 cm high.eq ie q6 q8 F4 lm q0 ut F9 G3 wax1 wax0
     ·exact FQ.g16 _k29 1 y3 cm F4 q6 high.eq q8 G0 lm q0 ut F9 G3 wax1 ie wax0
    ·exact W.g16 _k32 4 ge8 F2 high.eq lm G0 ie q8 cm high.w2 av ut F9 G3 wax1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k29 2 av high.eq F4 y9 G0 lm G8 ie G9 F3 F0 un F9 G3 y q8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q8 with q0|⟨q0,q6,q9⟩|q0
   ·exact W.g16 _k32 5 G0 y9 F4 q0 G2 high.eq G8 ie G9 F3 av ut F9 G3 y q8
   ·exact FQ.g16 _k29 3 F3 y9 G0 av F4 high.eq high.w2 G8 ie q8 F0 G9 q6 q9 y G2
   ·exact W.g16 _k32 6 q0 q8 G0 lm high.eq ie F2 cm high.w2 av ut F9 G3 y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k29 4 av high.eq F4 G0 y9 lm G8 ie G9 F3 F0 un F9 G3 y cm
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F559_2
open ProximityPrize.SubmissionBinaryLower.FQ.S
def gp:=m 4 (a (s v3 v4) v7)
def gq:=a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)
def gr:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def gs:=a (a (a (a (a (a (a (m 9604580669 (s v0 v1)) (m 9789476684 v1)) (m (-9507014544) v2)) (m 2132809977 v3)) (m 5586488669 (s v4 v5))) (m (-7719298246) v6)) (m (-1540188945) (s v7 v5))) (m 210620035 v8)
def gu:=m 2 (k 128)
def gv:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)
def gw:=m 3 (k 128)
def gx:=m (-2) (k 128)
def gy:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def gz:=m 4 (a (s v0 v1) v2)
def gA:=m 4 (a (s v4 v7) v5)
def gB:=s (m 4 v11) (m 2 (a v4 v0))
def gC:=s (s (s (a gv (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def gD:=s (a (m 3 v6) v2) (m 2 v0)
def gE:=s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)
def gF:=m (-6) (k 128)
def gG:=m (-3) (k 128)
def gH:=m 2 v11
def f0:=L v0 z0
def f1:=L (k 2) v0
def fw:=L gu v0
def fS:=E v0 (k 128)
def ei:=L (k 128) v0
def ej:=L (m 4 v0) v1
def gg:=L v1 (k 128)
def gi:=L v1 gu
def gk:=L v1 gw
def go:=L (a (s v0 (m 2 v1)) z1) v2
def f2:=L v2 (s v0 (m 2 v1))
def f3:=L gu gz
def f4:=L gz (k 128)
def eG:=E gz gu
def eH:=L gw gz
def cu:=L v0 z1
def b:=L z0 v1
def fd:=L (k 128) v2
def fj:=G (m 2 (s (m 3 v3) (m 2 v2))) (a (m 3 (s v1 v4)) v0)
def fs:=L (k 2) (s (a (m 3 v0) v5) (m 2 v4))
def cC:=L v5 z0
def fA:=L (s v3 v0) (m 2 (k 42))
def fI:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def fN:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def fQ:=E v4 z1
def fR:=E v5 z1
def d:=L z0 v0
def ed:=L (a v2 v1) z1
def ch:=L z0 v3
def eX:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fT:=L (s (m 2 v5) (m 2 v2)) v6
def fU:=L v5 (a v7 v2)
def fV:=E gA (k 128)
def fW:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def ee:=L (a v1 v0) z1
def o:=L z0 v2
def ef:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def db:=L (k 128) v6
def eg:=L (a v7 z1) v5
def eh:=E v5 (s (a (m 2 v6) v2) v7)
def fX:=E gA (m 0 (k 128))
def fY:=E gA (m 1 (k 128))
def eY:=E gA gw
def fZ:=L v4 (k 69)
def g0:=L (k 128) v4
def g1:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def g2:=E v6 (s (a (m 2 v4) v2) v8)
def g3:=E (m 4 (a (s v5 v8) v6)) gw
def g4:=L (s v8 v0) (m 2 (k 57))
def g5:=L v7 z0
def g6:=E v5 (s (a (m 2 v6) v8) v7)
def g7:=L (s (a (a (s (m 2 v7) v5) z1) v0) v8) (s (a (m 3 v0) v1) (m 2 v2))
def g8:=E v3 (s (a (m 2 v4) v5) v6)
def g9:=E v4 (k 128)
def ga:=E (m 4 (a (s v7 v6) v3)) (m 6 (k 128))
def gb:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def gc:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def gd:=L (s v6 v0) (m 2 (k 42))
def gf:=L v8 (k 373)
def x:=T (a (a (a (a (a (a gs (m 140350882 v9)) (m 50000000200 v10)) (m 10 v11)) (m 300356677 v12)) (m 53538136 v13)) (m 224432829 v14)) z0
def f:=L z0 v8
def D:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def y:=L z0 v11
def l:=L z0 v9
def c:=L z0 v10
def bh:=L z0 v5
def bf:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def M:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def gh:=E (a (s v3 v4) v7) z0
def g:=L z0 v12
def bk:=L z0 v13
def gj:=L z0 v14
def z:=L (n (k 128)) v12
def bw:=L v6 z1
def e:=L (m 2 v5) v10
def bx:=L (a (a v6 v0) v2) z1
def ek:=L (m 2 v2) (a v3 v0)
def el:=L z0 (a (a v3 v7) v0)
def eZ:=L gp (n (k 128))
def em:=L (m 3 gp) v13
def gl:=L gx v14
def bg:=L (k 128) v11
def ci:=L (m 0 (k 128)) v14
def gm:=L gp gx
def gn:=L (a gF (m 1 gp)) v14
def en:=L (s (m 2 v7) (m 2 v0)) v15
def cE:=L v7 (a v4 v0)
def U:=E gp (k 128)
def b9:=L (m (-4) (k 128)) v13
def J:=L gG v14
def bX:=L (k 2) v10
def eo:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 18 v10)) (m 10 v5)) v9
def ba:=L v15 (a (a (m 2 v4) v0) z1)
def dc:=L (a v2 v5) z1
def cd:=L (s (m 5 gE) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def cF:=L v3 (s v15 (m 2 v7))
def i:=L z0 v6
def bm:=L z0 v4
def ep:=L (s gr (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def dd:=L z0 (a gq (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def e0:=L v6 z0
def e1:=L z0 (a gq (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def cR:=L (s gr (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def cS:=L z0 (a gq (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def cT:=L z0 (a (m 6 gq) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def eB:=L z0 (a (m 12 gq) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def cU:=L v15 (m 2 v4)
def eC:=L z0 v15
def bZ:=L v6 v4
def e2:=L (a v6 v5) (a v4 v0)
def e3:=L (a v4 (m 2 v7)) (m 2 v15)
def e4:=L (s gr (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def e5:=L (s gr (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def e6:=L (s gr (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bs:=L (a v0 v2) z1
def bI:=E gp gu
def bR:=L (m (-8) (k 128)) v13
def bc:=L gF v14
def ca:=L v2 z0
def cV:=E v2 z1
def eD:=E v15 z1
def eE:=E v6 z0
def eF:=L (k 2) v4
def bJ:=L gw gp
def bS:=L (m (-12) (k 128)) v13
def h:=T (a (a (a (a (a (a (a (a gs (m 9507017664 v6)) (m 140350882 v9)) (m 50000000200 v10)) (m (-3029866705) v11)) (m 10 v12)) (m 300356677 v13)) (m 53538136 v14)) (m 224432829 v15)) z0
def A:=L (n (k 128)) v13
def bn:=L (s v11 (k 128)) v8
def j:=L (a v0 v2) v6
def bt:=L (m (-12) (k 128)) v14
def cr:=L (s gH v0) v4
def b7:=L gF v15
def bT:=L gu v11
def bU:=E v8 v11
def cs:=E v11 gw
def ct:=L gH (m 3 v8)
def e7:=L (m 4 (k 128)) v11
def e8:=L (m 4 (k 128)) v8
def cW:=L v11 v4
def cX:=L (a (k 128) v6) v4
def f5:=L gu gp
def eI:=L (s (m 3 gp) (m 15 (k 128))) v14
def e9:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def f6:=L (m 2 v5) (a v4 v0)
def bo:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def cY:=L (m 2 v2) v4
def b8:=E v11 (k 128)
def f7:=L (m 4 (k 128)) v13
def cZ:=L (m 9 (k 128)) v14
def eJ:=L (m 6 (k 128)) v15
def cv:=E gp (m 5 (k 128))
def bK:=L (m 0 (k 128)) v15
def eK:=L (a (k 89) z1) v4
def f8:=L v3 (k 83)
def f9:=L (n v0) v3
def cw:=L (a (a gE v16) v6) v9
def bi:=L (a v2 (m 3 v5)) v16
def eL:=L (a (m (-12) (k 128)) (m 3 gp)) v14
def eM:=L (a gF (m 1 gp)) v15
def b4:=L z0 v16
def fa:=L gp z0
def cx:=L (a gH v16) (a v7 v4)
def ea:=L v7 v4
def fb:=L (m 5 (k 128)) gp
def bV:=L (m (-4) (k 128)) v14
def cy:=L (m 7 (k 128)) gp
def eN:=L (m (-5) (k 128)) v14
def cz:=L gB v16
def fc:=L v16 (k 128)
def cf:=L (m (-4) (k 128)) v15
def d0:=L gu v13
def eO:=L gu v14
def fe:=L v16 gu
def eP:=L v16 (s (m 4 v11) (k 128))
def ff:=L (a v4 z1) v7
def I:=E v7 (s (a gH v16) v4)
def fg:=L (m (-9) (k 128)) v14
def d1:=E gp gw
def fh:=L (a (k 69) z1) v3
def fi:=L (a z0 z1) v0
def eQ:=L (m 2 (a (k 57) z1)) (s v4 v6)
def fk:=L v16 z1
def fl:=L (k 2) v16
def fm:=E gp (m 4 (k 128))
def bv:=L gx v15
def fo:=L v4 (k 89)
def fp:=L v16 z0
def fq:=L (a z0 z1) v16
def fr:=L (a (k 83) z1) v3
def eR:=E v16 z1
def bj:=G (m 2 (s (m 3 v4) gH)) (a (m 3 (s v16 v0)) v6)
def bp:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cb:=E gp (m 6 (k 128))
def d2:=L (a (s gv (m 18 v10)) (m 10 v5)) v9
def cc:=L gG v15
def ft:=L gD gy
def fu:=L (s v4 v6) (m 2 (k 42))
def fv:=L (a (k 373) z1) v9
def cA:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def cB:=L (s gC (m 20 gy)) (m 2 v9)
def d3:=L (m 2 (a (k 42) z1)) (s v4 v6)
def fx:=L v9 (k 399)
def fy:=L (a (k 399) z1) v9
def fz:=L (k 2) gD
def d4:=L (s gC (m 20 gD)) (m 2 v9)
def d5:=L gy z0
def d6:=L (s (s (a gv (m 35 v6)) (k 25)) (m 21 v0)) v9
def d7:=L (m (-8) (k 128)) v14
def eb:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def d8:=L (m 8 (k 128)) gp
def cg:=E v11 gu
def fB:=L gp (m 9 (k 128))
def fC:=E gp (m 10 (k 128))
def d9:=L (m 11 (k 128)) gp
def fD:=L gp (m 15 (k 128))
def fE:=E gp (m 16 (k 128))
def fF:=L (m 17 (k 128)) gp
def bW:=L (m 4 (s (s (a v16 gH) v7) v4)) v17
def fG:=L v17 (k 128)
def fH:=L v17 gu
def fJ:=L v17 gw
def cD:=L (s v17 (k 128)) v13
def fK:=L (s v16 (k 128)) v13
def eS:=L (a gx (m 2 v16)) v15
def da:=L (a gG (m 3 v17)) v14
def eT:=L gB v17
def fL:=L (m 4 v11) v13
def eU:=L (a gx (m 2 v17)) v15
def eV:=L (a gG (m 3 v18)) v14
def fM:=L (m 4 (s (s (a v16 gH) v7) v4)) v18
def fO:=L (s v18 (k 128)) v13
def ec:=L gB v18
def eW:=L (a gx (m 2 v18)) v15
def fP:=L v18 (s (m 4 v11) (k 128))
def q:Int:=842480140
def r:Int:=1201426708
def t:Int:=214152544
def w:Int:=897731316
def B:Int:=739584060
def N:Int:=561403528
def V:Int:=2693193948
def W:Int:=120
def b0:Int:=3604280124
def b1:Int:=642457632
def b2:Int:=2807017640
def b3:Int:=2218752180
def b5:Int:=280701764
def b6:Int:=8092599448
def bb:Int:=2527440420
def bd:Int:=10571163616
def be:Int:=191907401352
def bl:=-4939827617
def bq:Int:=24277798344
def br:Int:=575722204056
def bu:Int:=12120545251
def bz:Int:=4488656580
def bA:Int:=4957128336
def bB:Int:=1070762720
def bC:Int:=1684210584
def bD:Int:=200000000800
def bE:Int:=45569190272
def bF:Int:=6007133540
def bG:Int:=63247592376
def bH:Int:=77760198744
def bL:Int:=140350882
def bM:Int:=16185198896
def bN:Int:=3515799980
def bO:Int:=4212400700
def bP:Int:=49267110572
def bQ:Int:=842105292
def bY:Int:=7863529792
def ce:Int:=315855971
def cj:=-14819482851
def ck:=-63247592376
def cl:Int:=14691995688
def cm:Int:=14819482851
def cn:Int:=31534101528
def co:Int:=5270632698
def cp:Int:=7150877672
def cq:Int:=7905949047
def cG:Int:=1403508820
def cH:Int:=20231498620
def cI:Int:=2106200350
def cJ:Int:=2132809977
def cK:Int:=2244328290
def cL:Int:=27890858568
def cM:Int:=40462997240
def cN:Int:=479768503380
def cO:Int:=535381360
def cP:Int:=63247572356
def cQ:Int:=959537006760
def de:Int:=10541263394
def df:Int:=10664049885
def dg:Int:=107076272
def dh:Int:=11276986680
def di:Int:=12513010035
def dj:Int:=134557458488
def dk:Int:=13945429284
def dl:Int:=14214519216
def dm:Int:=14871385008
def dn:Int:=19426109600
def dp:Int:=20306030968
def dq:Int:=2054610196
def dr:Int:=21452633016
def ds:Int:=22237172320
def dt:Int:=22332686356
def du:Int:=2502602007
def dv:Int:=29204591676
def dw:Int:=3003566770
def dx:Int:=31623786178
def dy:Int:=31623796188
def dz:Int:=31713490848
def dA:Int:=3575438836
def dB:Int:=35754388360
def dC:Int:=3931764896
def dD:Int:=40082668372
def dE:Int:=4046299724
def dF:Int:=4210524860
def dG:Int:=421240070
def dH:Int:=448865658
def dI:Int:=45569189728
def dJ:Int:=4897331896
def dK:Int:=4939827617
def dL:Int:=5285581808
def dM:Int:=5614035280
def dN:Int:=5636915956
def dO:Int:=5643926460
def dP:Int:=569684211888
def dQ:Int:=58947370984
def dR:Int:=600713354
def dS:Int:=60918092904
def dT:Int:=61228356448
def dU:Int:=6322817620
def dV:Int:=65897850652
def dW:Int:=7746845257
def dX:Int:=78284276284
def dY:Int:=8421052920
def dZ:Int:=95953700676
def er:=-1701572676
def es:=-2527440420
def et:=-31452514897
def eu:=-4212400700
def ev:=-7746845257
def ew:Int:=123196558524
def ey:Int:=136707570816
def ez:Int:=189894737296
def eA:Int:=971332301448
@[reducible] def c0:List FQ.C:=[p [f0,f1] [1,1],p [fw,fS] [1,1]]
@[reducible] def c1:List FQ.C:=[p [ei,ej,gg] [4,1,1],p [ei,ej,gi] [4,1,1],p [ei,ej,gk] [4,1,1]]
@[reducible] def c2:List FQ.C:=[p [go,f2] [1,1],p [f3,f4] [1,1],p [eG,eH] [1,1],p [eH,eG] [1,1]]
@[reducible] def c3:List FQ.C:=[p [cu,b,fd,fj,fs,cC,fA] [19,6,8,2,3,3,12],p [cu,b,fI,fN,fQ,fR] [2,1,1,1,-3,1]]
@[reducible] def c4:List FQ.C:=[p [d,b,ed,ch,eX,fT,fU,fV,fW] [1,51,43,2,2,1,4,-1,1],p [d,ee,o,ch,ef,db,eg,eh,fX] [14,6,1,2,2,2,5,-1,1],p [d,ee,o,ch,ef,db,eg,eh,fY] [14,6,1,2,2,2,5,-1,1],p [d,ee,o,ch,ef,db,eh,eY,fZ] [56,24,4,8,8,8,-4,-1,20]]
@[reducible] def c5:List FQ.C:=[p [cu,b,o,ch,g0,g1,g2,g3,g4,g5] [8,8,4,4,12,2,-6,1,10,8],p [cu,b,ed,ch,eX,db,eg,g6,eY,g7] [4,8,2,2,2,4,2,-2,1,2],p [cu,b,ed,g8,g9,ga,gb,gc,gd,gf] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c6:List FQ.C:=[p [x,f,d,o,b,D,y,l,c,bh,bf,M,gh,g,bk,gj] [1,210620035,5931581747,5931582748,184896215,200,10,bL,50000000200,4046300124,4046299924,3672998322,-2132809577,300356677,53538136,224432829],p [x,f,z,bw,d,b,y,l,c,e,bx,ek,el,eZ,em,gl] [4,q,r,22233126184,16185194892,B,40,N,be,b6,8644066800,cl,bM,4944031037,t,w],p [x,f,z,bw,d,b,l,c,e,bx,ek,el,eZ,em,bg,ci] [4,q,r,22233126184,16185194892,B,N,be,b6,8644066800,cl,bM,4944031037,t,40,w],p [x,f,z,bw,d,b,y,l,c,e,bx,ek,el,em,gm,gn] [4,q,r,22233126184,16185194892,B,40,N,be,b6,8644066800,cl,bM,t,4046299721,w]]
@[reducible] def c7:List FQ.C:=[p [x,f,z,o,b,y,bh,bx,bf,M,en,cE,U,b9,J,bX,eo] [4,q,r,8154407820,B,40,bd,9957884692,bd,7541127036,b2,35221045052,ev,t,w,ez,N],p [x,f,z,d,b,y,ba,c,e,dc,cd,bx,bf,U,b9,J,cF] [12,bb,b0,28237416388,b3,W,bH,577042088508,9484229220,6581210568,N,77760193944,dm,et,b1,V,bH],p [x,f,z,i,d,o,bm,b,y,ba,c,e,M,U,b9,J,ep] [4,q,r,2060417364,bN,dn,bA,B,40,b2,be,b6,cn,bl,t,w,b5],p [x,f,z,i,d,bm,b,y,ba,c,e,M,cE,U,b9,J,dd] [4,q,r,4978941944,bN,bA,B,40,b2,be,b6,21821046728,9713054800,bl,t,w,b5],p [x,f,z,d,o,bm,b,y,ba,c,e,M,U,b9,J,e0,e1] [4,q,r,bN,2584003760,bd,B,40,b2,be,b6,dp,bl,t,w,2150109096,b5],p [x,f,z,d,o,bm,b,y,c,e,M,U,b9,J,cR,e0,cS] [4,q,r,dU,2584003760,13378181256,B,40,be,b6,dp,bl,t,w,bL,2851863506,bL],p [x,f,z,d,o,bm,b,y,ba,c,e,M,U,b9,J,e0,cT] [12,bb,b0,10547399940,7752011280,dz,b3,W,dM,br,bq,dS,cj,b1,V,3643309648,bL],p [x,f,z,i,d,o,bm,b,y,ba,c,e,M,U,b9,J,eB] [12,bb,b0,1970725632,10547399940,18980081840,dz,b3,W,b2,br,bq,66532128184,cj,b1,V,70175441],p [x,f,z,i,d,o,bm,b,y,c,e,M,U,b9,J,cU,dd] [4,q,r,14691996744,dU,dn,bA,B,40,be,b6,cn,bl,t,w,b2,b5],p [x,f,z,i,d,o,b,y,c,bh,bf,M,U,b9,J,cU,e1] [4,q,r,8421054520,dU,23726330992,B,40,bD,bA,bd,dp,bl,t,w,b2,b5],p [x,f,z,i,d,o,b,y,c,bh,bf,M,U,b9,J,cR,cS] [4,q,r,10526317750,dU,29340366272,B,40,bD,bd,13378181256,dp,bl,t,w,bL,bL],p [x,f,z,i,d,o,b,y,c,bh,bf,M,U,b9,J,cU,cT] [12,bb,b0,28070181200,16161435220,71178992976,b3,W,600000002400,dm,dz,dS,cj,b1,V,dM,bL],p [x,f,z,i,d,o,bm,b,y,c,e,M,U,b9,J,cU,eB] [12,bb,b0,1970725632,13354417580,18980081840,dz,b3,W,br,bq,66532128184,cj,b1,V,b2,70175441],p [x,f,z,o,eC,b,y,c,bZ,e,e2,M,U,b9,J,e3,e4] [4,q,r,8198045440,3200,B,40,193665299742,2844835576,6334701058,3515796780,23113051808,bl,t,w,dF,b5],p [x,f,z,i,d,o,bm,b,y,ba,c,e,M,U,b9,J,dd] [4,q,r,14691996744,bN,dn,bA,B,40,b2,be,b6,cn,bl,t,w,b5],p [x,f,z,d,o,b,y,ba,c,bh,bf,M,cE,U,b9,J,e1] [4,q,r,bN,6884221952,B,40,b2,bD,bA,bd,11884976448,8421054520,bl,t,w,b5],p [x,f,z,i,d,o,bm,b,y,c,e,M,U,b9,J,e5,cS] [44,9267281540,13215693788,22664591004,47094852700,73336323600,116282799776,8135424660,440,2110981414872,89018593928,245822481768,-54338103787,2355677984,9875044476,bQ,2245614112],p [x,f,z,d,o,bm,b,y,ba,c,bZ,e,M,U,b9,J,cT] [12,bb,b0,10547399940,7752011280,28070181200,b3,W,dM,br,3643309648,bq,dS,cj,b1,V,bL],p [x,f,z,i,d,o,b,y,ba,c,e,bf,M,U,b9,J,dd] [4,q,r,19649125080,bN,29340366272,B,40,b2,196864529688,3135471112,bA,cn,bl,t,w,b5],p [x,f,z,i,d,o,b,y,c,bh,bf,M,U,b9,J,e6,cS] [20,bO,bF,65263168130,17578999900,146701831360,3697920300,200,0xe8d4a51fa0,24785641680,52855818080,115565243040,-24699138085,bB,bz,421052646,982456174],p [x,f,z,d,o,bm,b,y,ba,c,e,e2,M,U,b9,J,cT] [12,bb,b0,6904090292,7752011280,28070181200,b3,W,dM,577543858880,22456143520,3643309648,dS,cj,b1,V,bL],p [x,f,z,o,bs,b,y,bZ,bf,M,en,cE,bI,bR,bX,eo,bc] [4,q,r,17499013588,9957884692,B,40,dL,dL,17499011728,b2,25263160360,ev,t,ez,N,w],p [x,f,z,bw,b,y,ba,c,bZ,e,cd,bx,bI,bR,cF,ca,bc] [12,bb,b0,28237416388,b3,W,bH,558880098216,dm,27646219512,N,49522777556,et,b1,bH,64561396972,V],p [x,f,z,d,b,y,c,cd,bI,bR,cF,cV,eD,cC,eE,eF,bc] [12,bb,b0,28237421188,b3,W,586526317728,N,et,b1,bH,114084174528,bH,55292439024,92631578952,170391782496,V],p [x,f,z,i,d,o,bm,b,y,ba,c,e,M,bI,bR,ep,bc] [4,q,r,2060417364,bN,dn,bA,B,40,b2,be,b6,cn,bl,t,b5,w],p [x,f,z,bw,d,o,b,y,ba,c,bh,bf,M,bI,bR,cR,bc] [4,q,r,dF,9129835260,12498260432,B,40,dY,bD,bM,bM,9077960408,bl,t,b5,w],p [x,f,z,o,eC,b,y,c,bZ,e,e2,M,bI,bR,e3,e4,bc] [4,q,r,8198045440,3200,B,40,193665299742,2844835576,6334701058,3515796780,23113051808,bl,t,dF,b5,w],p [x,f,z,bw,d,b,y,ba,c,bh,cd,bx,bf,bI,bR,e5,bc] [100,21062003500,30035667700,42356827030,557995909196,18489601500,1000,518401324960,4991399579392,98126886576,358351692,443644375120,253528539640,-121703931965,5353813600,6480016562,22443282900],p [x,f,z,bw,d,b,y,ba,c,bh,bx,bf,M,bI,bR,e6,bc] [4,q,r,5480714732,13473680668,B,40,19649123480,bD,bA,9957880688,bd,3463925128,bl,t,b5,w],p [x,f,z,o,bs,b,y,bZ,bf,M,en,cE,bJ,bS,bX,eo,bc] [4,q,r,17499013588,9957884692,B,40,dL,dL,17499011728,b2,25263160360,dW,t,ez,N,w],p [x,f,z,bw,b,y,ba,c,bZ,e,cd,bx,bJ,bS,cF,ca,bc] [12,bb,b0,28237416388,b3,W,bH,558880098216,dm,27646219512,N,49522777556,31452514897,b1,bH,64561396972,V],p [x,f,z,d,b,y,c,cd,bJ,bS,cF,cV,eD,cC,eE,eF,bc] [12,bb,b0,28237421188,b3,W,586526317728,N,31452514897,b1,bH,114084174528,bH,55292439024,92631578952,170391782496,V]]
@[reducible] def c8:List FQ.C:=[p [x,f,z,i,d,o,b,y,ba,c,e,bf,M,bJ,bS,ep,bc] [4,q,r,7017545700,bN,29340366272,B,40,b2,196864529688,3135471112,bA,cn,dK,t,b5,w],p [x,f,z,bw,d,o,b,y,ba,c,bh,bf,M,bJ,bS,cR,bc] [4,q,r,dF,9129835260,12498260432,B,40,dY,bD,bM,bM,9077960408,dK,t,b5,w],p [x,f,z,d,o,bm,b,y,c,e,bf,M,bJ,bS,e3,e4,bc] [4,q,r,bN,20919310152,1600,B,40,198268036908,1731963892,6360635556,23113048608,dK,t,4210526460,b5,w],p [x,f,z,bw,d,b,y,ba,c,bh,cd,bx,bf,bJ,bS,e5,bc] [100,21062003500,30035667700,42356827030,557995909196,18489601500,1000,518401324960,4991399579392,98126886576,358351692,443644375120,253528539640,121703931965,5353813600,6480016562,22443282900],p [x,f,z,bw,d,b,y,ba,c,bh,bx,bf,M,bJ,bS,e6,bc] [4,q,r,5480714732,13473680668,B,40,19649123480,bD,bA,9957880688,bd,3463925128,dK,t,b5,w],p [h,A,d,bs,b,D,g,l,c,e,bn,bg,j,U,bt,cr,b7] [4,r,21082526788,11287852920,dN,dJ,40,N,be,b6,q,30888074904,cp,ce,t,21082530792,w],p [h,A,d,b,D,g,l,c,e,dc,j,U,bt,cr,bT,bU,b7] [4,r,9794673868,dN,dJ,40,N,197551327812,2448672988,11287852920,cp,ce,t,21082530792,30888074904,-842480140,w],p [h,A,d,b,D,g,l,c,e,dc,j,U,bt,cr,cs,ct,b7] [12,b0,29384021604,16910747868,cl,W,bC,592653983436,7346018964,33863558760,dr,947567913,b1,bG,-91821744572,q,V],p [h,A,d,bs,b,D,g,l,c,e,j,U,bt,cr,e7,e8,b7] [4,r,21082526788,11287852920,dN,dJ,40,N,be,b6,cp,ce,t,21082530792,30045594764,q,w],p [h,d,bs,b,D,g,l,c,e,bn,j,cW,cX,f5,eI,bk,b7] [4,42165057580,1482308808,dN,dJ,40,N,be,b6,q,16956421784,dh,9805544112,326601661,t,r,w],p [h,f,i,d,e9,b,g,l,c,e,f6,bo,cY,b8,f7,cZ,eJ] [4,q,cp,22527211377,cJ,B,40,N,193106516963,6893483837,1199115611,631711942,17750605204,12119466820,r,t,w],p [h,f,A,o,b,D,g,l,bh,e,j,b8,cv,ci,bK,eK,f8] [3,631860105,901070031,22411314970,11946988132,11392300087,30,421052646,287861102028,150000000600,5363158254,9089600115,-1692933313,160614408,673298487,23531199259,23157903495]]
@[reducible] def c9:List FQ.C:=[p [h,A,d,bs,f9,b,g,l,c,cw,e,bi,bn,bg,j,eL,cr,eM] [8,2402853416,91138372296,61754360996,29383991448,1479168120,80,1122807050,383814802713,6,16185198887,6,1684960280,42186822176,14301755350,428305088,32370397768,1795462632],p [h,A,i,d,b4,b,D,g,l,c,e,bn,bg,j,fa,eL,cx,eM] [20,bF,cL,cP,bG,bP,bE,200,b2,cQ,cM,bO,70110251352,bY,4419600511,bB,bG,bz],p [h,A,i,d,b4,b,D,g,l,c,e,bn,bg,j,U,bt,cx,b7] [20,bF,cL,cP,bG,bP,bE,200,b2,cQ,cM,bO,70110251352,bY,bu,bB,bG,bz],p [h,A,i,d,b4,b,D,g,l,c,e,j,U,bt,cx,bT,bU,b7] [20,bF,cL,cP,bG,bP,bE,200,b2,cQ,cM,bY,bu,bB,bG,70110251352,eu,bz],p [h,A,i,d,b4,b,D,g,l,c,e,j,U,bt,cx,cs,ct,b7] [60,18021400620,83672575704,189742717068,189742777128,147801331716,ey,600,dY,2878611020280,121388991720,23590589376,36361635753,3212288160,189742777128,-206118353356,bO,13465969740],p [h,A,i,d,b4,b,D,g,l,c,e,j,U,bt,cx,e7,e8,b7] [20,bF,cL,cP,bG,bP,bE,200,b2,cQ,cM,bY,bu,bB,bG,dV,bO,bz],p [h,A,d,bs,b,g,c,cw,e,bi,bn,j,cW,cX,ea,eI,bJ,b7] [4,r,58481467956,27091775344,B,40,192749506644,N,7250494156,N,q,10374879304,dh,2662598104,21428838024,t,3898074665,w],p [h,A,d,b,g,c,cw,bh,dc,bi,bn,j,cW,cX,ea,fb,bV,b7] [4,r,31389692612,B,40,bD,N,12590787032,27091775344,N,q,10374879304,dh,2662598104,21428838024,3255617033,t,w],p [h,A,d,bs,b,g,c,cw,e,bi,bn,j,cW,cX,ea,cy,bt,b7] [4,r,58481467956,27091775344,B,40,192749506644,N,7250494156,N,q,10374879304,dh,2662598104,21428838024,3255617033,t,w],p [h,f,d,bs,b,D,g,l,c,e,bg,j,bo,bk,eN,cz,fc,cf] [2,dG,de,dO,du,cJ,20,b5,dZ,dE,15022797382,dA,ce,dR,dg,co,co,dH],p [h,f,d,bs,b,D,g,l,c,e,bg,j,bo,d0,eO,cz,fe,bK] [2,dG,de,dO,du,cJ,20,b5,dZ,dE,15022797382,dA,ce,dR,dg,co,co,dH],p [h,f,d,bs,b,D,g,l,c,e,j,bo,b8,d0,cZ,cz,eP,bK] [2,dG,de,dO,du,cJ,20,b5,dZ,dE,dA,ce,6059733410,dR,dg,co,co,dH],p [h,f,o,b4,b,D,g,l,c,e,bg,j,ff,I,bI,bk,fg,b7] [12,bb,89645259880,47062398518,47787952528,45569200348,W,bC,br,bq,57766396576,dr,45569215462,-47062398518,16386170243,b0,b1,V],p [h,f,A,bs,b4,b,g,l,bh,e,bg,j,I,d1,bc,cf,fh,fi] [4,q,r,30877180504,b6,B,40,N,383814802704,bD,4065732076,cp,-8092599448,3563338807,t,w,22784595136,76446380852],p [h,f,A,i,d,b,D,g,l,bi,j,I,b8,d1,bc,cf,eQ,bX] [36,7582321260,10812840372,120522498640,217633529260,66917442500,60261185960,360,5052631752,48555596688,52652183056,-48555596688,11964008004,10935303187,1927372896,8079581844,108816782648,1800000007200],p [h,f,A,i,d,b,g,l,c,e,j,I,b8,d1,bc,cf,eQ,fk] [4,q,r,14692009768,76446380852,B,40,N,be,b6,38028058176,cl,41503458196,-2132809977,t,w,bE,cl],p [h,f,A,i,d,b,D,g,l,c,e,bg,j,I,d1,bc,cf,fl] [20,bO,bF,cL,cP,bP,bE,200,b2,cQ,cM,dV,bY,ck,bu,bB,bz,bG],p [h,f,i,d,b4,b,D,g,l,c,e,bi,bg,I,fm,bk,J,bv] [20,bO,dB,55384042564,55384062584,bP,bE,200,b2,eA,28667702552,bY,dV,ck,bu,bF,bB,bz],p [h,f,A,o,b4,b,D,g,l,c,e,bg,j,I,cv,ci,bK,fo] [12,bb,b0,89645259880,92631613980,47787952528,45569200348,W,bC,br,bq,148904827500,dr,-92631613980,16386170243,b1,V,91138430924],p [h,f,A,i,d,b,g,l,c,bi,I,b8,cv,ci,bK,eK,ca,fp] [12,bb,b0,dr,115254968028,b3,W,bC,600000002400,bM,44075987064,124510374588,-6398429931,b1,V,ey,97898975632,60261185960],p [h,f,A,i,d,b,g,l,c,e,bg,I,cv,ci,bK,ca,fq,fr] [4,q,r,cp,38418322676,B,40,N,be,b6,4065732076,-8092599448,3563338807,t,w,38028058176,b6,22784595136],p [h,f,A,d,b,D,g,l,c,bg,j,I,cv,ci,bK,cV,eR,cC] [20,bO,bF,91138430924,bP,bE,200,b2,0xe8d4a51fa0,dV,dB,ck,bu,bB,bz,-27890858568,ck,80925994480],p [h,f,i,d,b,g,bi,j,bj,I,bp,b8,cb,bk,bV,bX,d2,cc] [12,bb,dl,dv,b3,W,bd,dT,dI,dj,bd,ew,-23240535771,b0,b1,dP,bC,V],p [h,f,b4,b,g,c,e,bg,bj,I,bp,cb,bk,bV,ft,cc,fu,fv] [32,6739841120,189810615904,5916672480,320,1535259210816,64740795584,68505630774,35120465513,-12489751641,58066249421,-17062479816,9611413664,1713220352,71959467724,7181850528,236246422337,4491228224],p [h,f,b,g,c,e,j,I,b8,cb,bk,bV,cA,cB,cc,d3,ca,fx] [124,26116884340,22927105860,1240,5949129441912,250870582888,105874381168,999655923714,2375015318848,-374889105507,37244227948,6638728864,690883927494,30877199622,27829670796,575081100830,0xf9d382d050,44350889876],p [h,f,i,d,b,g,c,e,I,b8,cb,bk,bV,cA,cc,d3,ca,fy] [4,q,23336076568,38418322676,B,40,be,b6,7345997844,26811462508,-2132809977,r,t,7345997844,w,23531196740,38028058176,N],p [h,f,d,b,g,c,j,I,b8,cb,bk,bV,cB,cc,d3,cV,eR,cC] [4,q,90576987092,B,40,bD,63948138504,25920066248,63959599316,bl,r,t,b5,w,56797260832,-25920080328,23113048608,bM],p [h,f,d,b,g,c,e,bj,I,b8,cb,bk,bV,fz,d4,cc,ca,d3] [36,7582321260,105604050844,6656256540,360,1727166612168,72833395032,103023357504,283806913752,264595598868,-44458448553,10812840372,1927372896,36980925512,2526315876,8079581844,429759766616,44614155024],p [h,f,i,o,b,g,c,e,j,bj,I,b8,cb,bk,bV,d5,d6,cc] [4,q,dt,dq,B,40,be,b6,dD,ds,dQ,41065519508,ev,r,t,bd,N,w],p [h,f,A,i,d,b,g,bi,j,bj,I,bp,b8,cy,d7,bX,d2,b7] [12,bb,b0,dl,dv,b3,W,bd,dT,dI,dj,bd,ew,23240535771,b1,dP,bC,V],p [h,f,A,i,d,o,b,g,c,e,I,bp,b8,cy,d7,cA,cB,b7] [12,bb,b0,8910748024,35631169924,62937328832,b3,W,br,bq,20962937912,44255375840,dX,cm,b1,12541884992,bQ,V],p [h,f,A,d,b,g,c,e,j,bj,I,bp,eb,b8,cy,d7,d4,b7] [12,bb,b0,27699812108,b3,W,br,bq,17152412168,2239826748,er,28443467050,13572082042,dX,cm,b1,bQ,V]]
@[reducible] def c10:List FQ.C:=[p [h,f,A,i,o,b,g,c,e,j,bj,I,b8,cy,d7,d5,d6,b7] [4,q,r,dt,dq,B,40,be,b6,dD,ds,dQ,41065519508,dW,t,bd,N,w],p [h,f,A,i,d,b,g,bi,j,bj,I,bp,b8,bt,d8,bX,d2,b7] [12,bb,b0,dl,dv,b3,W,bd,dT,dI,dj,bd,ew,b1,23240535771,dP,bC,V],p [h,f,A,i,d,o,b,g,c,e,I,bp,b8,bt,d8,cA,cB,b7] [12,bb,b0,8910748024,35631169924,62937328832,b3,W,br,bq,20962937912,44255375840,dX,b1,cm,12541884992,bQ,V],p [h,f,A,d,b,g,c,e,j,bj,I,bp,eb,b8,bt,d8,d4,b7] [12,bb,b0,27699812108,b3,W,br,bq,17152412168,2239826748,er,28443467050,13572082042,dX,b1,cm,bQ,V],p [h,f,A,i,o,b,g,c,e,j,bj,I,b8,bt,d8,d5,d6,b7] [4,q,r,dt,dq,B,40,be,b6,dD,ds,dQ,41065519508,t,dW,bd,N,w],p [h,A,i,d,b4,b,D,g,l,c,e,bi,I,cg,bU,J,bv,fB] [20,bF,dB,55384042564,55384062584,bP,bE,200,b2,eA,28667702552,bY,ck,-70110251352,eu,bB,bz,bu],p [h,i,d,b4,b,D,g,l,c,e,bi,I,cg,bU,J,bv,fC,bk] [20,dB,55384042564,55384062584,bP,bE,200,b2,eA,28667702552,bY,ck,-70110251352,eu,bB,bz,bu,bF],p [h,A,i,d,b,g,bi,j,bj,I,bp,cg,bU,J,bv,d9,bX,d2] [12,b0,dl,dv,b3,W,bd,dT,dI,dj,bd,120669118104,es,b1,V,23240535771,dP,bC],p [h,A,i,d,o,b,g,c,e,I,bp,cg,bU,J,bv,d9,cA,cB] [12,b0,8910748024,35631169924,62937328832,b3,W,br,bq,20962937912,44255375840,75756835864,es,b1,V,cm,12541884992,bQ],p [h,A,d,b,g,c,e,j,bj,I,bp,eb,cg,bU,J,bv,d9,d4] [12,b0,27699812108,b3,W,br,bq,17152412168,2239826748,er,28443467050,13572082042,75756835864,es,b1,V,cm,bQ],p [h,A,i,o,b,g,c,e,j,bj,I,cg,bU,J,bv,d9,d5,d6] [4,r,dt,dq,B,40,be,b6,dD,ds,dQ,40223039368,-842480140,t,w,dW,bd,N],p [h,A,i,d,o,b4,b,D,g,l,c,bi,I,cs,ct,J,bv,fD] [60,18021400620,107263165080,166152127692,57335405104,108816782648,147801331716,ey,600,dY,3000000012000,80925994480,-189742777128,-206118353356,bO,3212288160,13465969740,36361635753],p [h,i,d,b4,b,D,g,l,c,e,bj,bp,cs,ct,J,bv,fE,bk] [12,27384215764,53384232720,17794748244,9996223896,7777471716,W,bC,br,bq,5931582748,20743571916,10947109188,q,b1,V,-2509694073,b0],p [h,A,i,d,o,b,g,c,cw,e,bj,I,bp,cs,ct,J,bv,fF] [12,b0,28941886256,442136436,66664527552,b3,W,br,bC,bq,5805042656,19099338552,45187175520,49651946660,q,b1,V,9766851099],p [h,A,i,d,b,D,g,l,c,bh,bi,bj,I,bp,e7,e8,J,bv] [42,12614980434,101395870532,157869887814,52554642147,44789009517,420,5894737044,2100000008400,103825048272,91256545560,26311654976,-12321580632,32220506805,2635379558,8846041470,2248601712,9426178818]]
@[reducible] def c11:List FQ.C:=[p [h,f,i,d,b4,b,D,g,l,c,e,bg,j,bo,bk,eN,bW,fG,cf] [10,cI,dk,dx,dy,di,df,100,cG,cN,cH,32948925326,dC,bu,dw,cO,cq,cq,cK],p [h,f,i,d,b4,b,D,g,l,c,e,bg,j,bo,d0,eO,bW,fH,bK] [10,cI,dk,dx,dy,di,df,100,cG,cN,cH,32948925326,dC,bu,dw,cO,cq,cq,cK],p [h,f,i,d,b4,b,D,g,l,c,e,bg,j,bo,d0,cZ,bW,fJ,bK] [10,cI,dk,dx,dy,di,df,100,cG,cN,cH,32948925326,dC,bu,dw,cO,cq,cq,cK],p [h,f,i,d,b4,e9,b,D,g,l,c,e,bo,cY,cD,b8,cZ,bW,eJ] [30,6318601050,53631582540,141904651170,36042801240,10586187996,16366654113,10819773663,300,4210526460,1439305510140,60694495860,16752106645,87461457544,9010700310,18810398670,1606144080,9010700310,6732984870],p [h,d,bs,b,D,g,l,c,e,bn,j,bo,fK,bT,eS,da,cz,eP,eT] [2,de,dO,du,cJ,20,b5,dZ,dE,dG,dA,ce,dR,1640200604,dH,dg,4949403882,3450959212,321228816],p [h,i,d,e9,b,D,g,l,c,e,bn,bo,cY,bT,eS,da,cz,fL,eT] [10,17877194180,47126216150,3493662484,5525685067,3676724917,100,cG,cN,cH,cI,1579279855,37023063176,8201003020,cK,cO,bz,dw,1606144080]]
@[reducible] def c12:List FQ.C:=[p [h,i,d,b4,b,D,g,l,c,e,bn,j,bo,bk,cD,bT,eU,eV,bW,fM] [10,dk,dx,dy,di,df,100,cG,cN,cH,cI,dC,bu,1192418383,1811148387,35055125676,cK,cO,6299804967,1606144080],p [h,i,d,b4,b,D,g,l,c,e,bn,j,bo,cD,fO,bT,eU,eV,bW,ec] [14,15707862172,46181170062,41411510544,17518214049,14929669839,140,1964912348,671675904732,28324098068,2948680490,9320209680,16014828645,4068758424,136235054,52892914772,3142059606,749533904,10352877636,2384836766],p [h,d,b4,b,D,g,l,c,e,bi,bn,j,bo,cD,bT,eW,da,ec,fP,bW] [6,22067548162,8882601380,7507806021,6398429931,60,bQ,291132159018,8867842182,2180704660,1263720210,10726316508,4635336593,1802140062,15983907852,1346596974,321228816,6592476394,3899282446,2765826510],p [h,i,d,bm,b4,b,D,g,l,c,e,bn,bo,cY,cD,bT,eW,da,ec,bW] [6,10726316508,19139796546,1345054308,11063306040,7507806021,6398429931,60,bQ,287861102028,12138899172,1263720210,4635336593,6453510584,1802140062,15983907852,1346596974,321228816,V,2765826510]]
end _F559_2
private theorem _k34:FQ.allOk 1 _F559_2.c0=true:=by decide +kernel
private theorem _k35:FQ.allOk 2 _F559_2.c1=true:=by decide +kernel
private theorem _k36:FQ.allOk 3 _F559_2.c2=true:=by decide +kernel
private theorem _k37:FQ.allOk 6 _F559_2.c3=true:=by decide +kernel
private theorem _k38:FQ.allOk 8 _F559_2.c4=true:=by decide +kernel
private theorem _k39:FQ.allOk 9 _F559_2.c5=true:=by decide +kernel
private theorem _k40:FQ.allOk 15 _F559_2.c6=true:=by decide +kernel
private theorem _k41:FQ.allOk 16 _F559_2.c7=true:=by decide +kernel
private theorem _k42:FQ.allOk 16 _F559_2.c8=true:=by decide +kernel
private theorem _k43:FQ.allOk 17 _F559_2.c9=true:=by decide +kernel
private theorem _k44:FQ.allOk 17 _F559_2.c10=true:=by decide +kernel
private theorem _k45:FQ.allOk 18 _F559_2.c11=true:=by decide +kernel
private theorem _k46:FQ.allOk 19 _F559_2.c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem unitG128x130p2:MixRules62 .psi 128 ⟨9604580669,9789476684,-9507014544,2132809977,5586488669,-7719298246,-1540188945,0,210620035,9507017664,140350882,50000000200,-3029866705,10,300356677,0,53538136⟩ 224432829:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F0:=h.pay.pole.1;have F3:=h.pay.pos;have F4:=h.q.he.1;have F5:=h.q.he.2;have F6:=h.q.hv.1;have F8:=h.q.hc;have F9:=h.q.hL;have G0:=h.q.hi;have G1:=h.q.hr;have G5:=h.limit;have G6:=h.cz;have G8:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,y8,t4⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·have mixZ:=rootZero73 (by decide) q3 mix (by decide)
   obtain ⟨q0,q6,q9,y3⟩:=mixZ
   exact FQ.g15 _k40 0 F8 G0 F6 G8 h.so G6 F3 F0 un ezr erz q3 q5 t4 y3
  ·have mixZ:=rootOne73 (by decide) q3 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨q0,q6⟩:=mixZ
   rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩
   ·exact FQ.g16 _k41 0 F8 F9 F6 G8 G6 un ez ezr erz az hz.hw q3 q5 q6 q1 q7
   ·exact FQ.g16 _k41 1 F8 F9 G0 G8 G6 G5 F0 ut uv rb ez ezr q3 q5 q6 q7
   ·exact FQ.g16 _k41 2 F8 F9 F4 G0 F6 G1 G8 G6 G5 F0 ut erz q3 q5 q6 y4
   ·rcases h.zero66 with q2|q2|q2|q2
    ·exact False.elim (FQ.f1 _k34 0 q1 q2)
    ·exact False.elim (FQ.f3 _k36 0 q7 q2)
    ·rcases h.zero67 with q4|q4|q4|⟨q4,o9⟩|q4|q4|q4
     ·exact False.elim (FQ.f1 _k34 0 q1 q4)
     ·exact False.elim (FQ.f3 _k36 0 q7 q4)
     ·exact FQ.g16 _k41 3 F8 F9 F4 G0 G1 G8 G6 G5 F0 ut erz hz.hw q3 q5 q6 q4
     ·exact FQ.g16 _k41 4 F8 F9 G0 F6 G1 G8 G6 G5 F0 ut erz q3 q5 q6 q2 o9
     ·exact FQ.g16 _k41 5 F8 F9 G0 F6 G1 G8 G6 F0 ut erz q3 q5 q6 y4 q2 q4
     ·exact FQ.g16 _k41 6 F8 F9 G0 F6 G1 G8 G6 G5 F0 ut erz q3 q5 q6 q2 q4
     ·exact FQ.g16 _k41 7 F8 F9 F4 G0 F6 G1 G8 G6 G5 F0 ut erz q3 q5 q6 q4
    ·rcases h.zero67 with q4|q4|q4|⟨q4,o9⟩|q4|q4|q4
     ·exact False.elim (FQ.f1 _k34 0 q1 q4)
     ·exact False.elim (FQ.f3 _k36 0 q7 q4)
     ·exact FQ.g16 _k41 8 F8 F9 F4 G0 F6 G1 G8 G6 F0 ut erz q3 q5 q6 q2 q4
     ·exact FQ.g16 _k41 9 F8 F9 F4 G0 F6 G8 G6 F0 un ezr erz q3 q5 q6 q2 o9
     ·exact FQ.g16 _k41 10 F8 F9 F4 G0 F6 G8 G6 F0 un ezr erz q3 q5 q6 y4 q4
     ·exact FQ.g16 _k41 11 F8 F9 F4 G0 F6 G8 G6 F0 un ezr erz q3 q5 q6 q2 q4
     ·exact FQ.g16 _k41 12 F8 F9 F4 G0 F6 G1 G8 G6 F0 ut erz q3 q5 q6 q2 q4
   ·exact FQ.g16 _k41 13 F8 F9 F6 h.q.ha G8 G6 F0 re ut ue erz q3 q5 q6 y6 y4
   ·rcases h.noGPay with q2|⟨q2,y1⟩|q2
    ·exact False.elim (FQ.f8 _k38 0 F4 F6 h.q.hv.2 G8 h.so az hz.hw q3 q2)
    ·exact False.elim (FQ.f1 _k34 0 q1 q2)
    ·rcases h.zero67 with q4|q4|q4|⟨q4,o9⟩|q4|q4|q4
     ·exact False.elim (FQ.f1 _k34 0 q1 q4)
     ·exact False.elim (FQ.f3 _k36 0 q7 q4)
     ·exact FQ.g16 _k41 14 F8 F9 F4 G0 F6 G1 G8 G6 G5 F0 ut erz q3 q5 q6 q4
     ·exact FQ.g16 _k41 15 F8 F9 G0 F6 G8 G6 G5 F0 un ezr erz hz.hw q3 q5 q6 o9
     ·exact FQ.g16 _k41 16 F8 F9 F4 G0 F6 G1 G8 G6 F0 ut erz q3 q5 q6 y4 q4
     ·exact FQ.g16 _k41 17 F8 F9 G0 F6 G1 G8 G6 G5 F0 re ut erz q3 q5 q6 q4
     ·exact FQ.g16 _k41 7 F8 F9 F4 G0 F6 G1 G8 G6 G5 F0 ut erz q3 q5 q6 q4
   ·rcases h.zero67 with q2|q2|q2|⟨q2,y1⟩|q2|q2|q2
    ·exact False.elim (FQ.f1 _k34 0 q1 q2)
    ·exact False.elim (FQ.f3 _k36 0 q7 q2)
    ·exact FQ.g16 _k41 18 F8 F9 F4 G0 F6 G8 G6 G5 F0 ut ezr erz q3 q5 q6 q2
    ·exact FQ.g16 _k41 15 F8 F9 G0 F6 G8 G6 G5 F0 un ezr erz hz.hw q3 q5 q6 y1
    ·exact FQ.g16 _k41 19 F8 F9 F4 G0 F6 G8 G6 F0 un ezr erz q3 q5 q6 y4 q2
    ·exact FQ.g16 _k41 20 F8 F9 G0 F6 G1 G8 G6 G5 F0 ut ue erz q3 q5 q6 q2
    ·exact FQ.g16 _k41 7 F8 F9 F4 G0 F6 G1 G8 G6 G5 F0 ut erz q3 q5 q6 q2
  ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩
   ·have mixZ:=pickZero73_2 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k41 21 F8 F9 F6 h.q.hv.2 G8 G6 re ezr erz az hz.hw q3 q5 q0 q6 q7
   ·rcases h.vCases with q1|⟨q1,q7,y6,y4,w4,t5⟩
    ·have mixZ:=pickZero73_2 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,y1⟩
     ·exact FQ.g16 _k41 22 F8 F9 F5 G8 G6 G5 F0 re ut rb ez q3 q5 q6 q1 y1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     have mixZ:=pickZero73_2 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,y1⟩
     ·exact FQ.g16 _k41 23 F8 F9 G0 G8 G6 F0 rb q3 q5 q6 q1 q7 t5 ve vr y1
   ·have mixZ:=pickZero73_2 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k41 24 F8 F9 F4 G0 F6 G1 G8 G6 G5 F0 ut erz q3 q5 y3 q7
   ·have mixZ:=pickZero73_2 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k41 25 F8 F9 F5 G0 F6 G8 G6 G5 F0 un ezr erz q3 q5 y3 q7
   ·have mixZ:=pickZero73_2 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k41 26 F8 F9 F6 h.q.ha G8 G6 F0 re ut ue erz q3 q5 q9 y3 q7
   ·have mixZ:=pickZero73_2 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k41 27 F8 F9 F5 G0 G8 G6 G5 F0 un rb ez ezr q3 q5 y3 q7
   ·have mixZ:=pickZero73_2 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k41 28 F8 F9 F5 G0 G8 G6 G5 F0 un ez ezr erz q3 q5 y3 q7
  ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩
   ·have mixZ:=pickZero73_3 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k41 29 F8 F9 F6 h.q.hv.2 G8 G6 re ezr erz az hz.hw q3 q5 q0 q6 q7
   ·rcases h.vCases with q1|⟨q1,q7,y6,y4,w4,t5⟩
    ·have mixZ:=pickZero73_3 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,y1⟩
     ·exact FQ.g16 _k41 30 F8 F9 F5 G8 G6 G5 F0 re ut rb ez q3 q5 q6 q1 y1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     have mixZ:=pickZero73_3 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,y1⟩
     ·exact FQ.g16 _k41 31 F8 F9 G0 G8 G6 F0 rb q3 q5 q6 q1 q7 t5 ve vr y1
   ·have mixZ:=pickZero73_3 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k42 0 F8 F9 F4 G0 F6 G8 G6 G5 F0 ut ezr erz q3 q5 y3 q7
   ·have mixZ:=pickZero73_3 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k42 1 F8 F9 F5 G0 F6 G8 G6 G5 F0 un ezr erz q3 q5 y3 q7
   ·have mixZ:=pickZero73_3 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k42 2 F8 F9 G0 F6 G1 G8 G6 F0 ut ezr erz q3 q5 q9 y3 q7
   ·have mixZ:=pickZero73_3 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k42 3 F8 F9 F5 G0 G8 G6 G5 F0 un rb ez ezr q3 q5 y3 q7
   ·have mixZ:=pickZero73_3 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k42 4 F8 F9 F5 G0 G8 G6 G5 F0 un ez ezr erz q3 q5 y3 q7
  ·have mixZ:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q0,q6,q9⟩|⟨q0,q6,q9⟩|⟨q0,q6⟩
   ·exact FQ.g15 _k40 1 F8 F9 F5 G0 G8 G6 F3 F0 ut ez kz kwz q3 q5 q9
   ·exact FQ.g15 _k40 2 F8 F9 F5 G0 G8 F3 F0 ut ez kz kwz q3 q5 q6 q9
   ·exact FQ.g15 _k40 3 F8 F9 F5 G0 G8 G6 F3 F0 ut ez kz kwz q5 q0 q6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F0:=h.pay.pole.1;have F2:=h.pay.floor;have F3:=h.pay.pos;have F4:=h.q.he.1;have F7:=h.q.hv.2;have F9:=h.q.hL;have G0:=h.q.hi;have G2:=h.q.ha;have G6:=h.cz;have G8:=h.b0;have G9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,y8⟩|⟨q3,q5,y8⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·obtain ⟨q1,q7⟩:=jointFarLeft73 mix q3
    exact FQ.g17 _k43 0 F9 G0 F7 h.q.hK G8 G6 F3 F0 F2 ut av cm hg ie q5 q0 q7
   ·obtain ⟨q1,q7⟩:=jointFarLeft73 mix q3
    exact FQ.g17 _k43 1 F9 F4 G0 G2 G8 G9 G6 F3 F0 ut cm hg ie q3 q5 q0 q7
  ·rcases hf with q0|q0
   ·rcases h.far1 hg more q3 with q1|q1
    ·obtain ⟨q2,y1,t0⟩:=jointFarOne73 mix q3 (by decide)
     exact FQ.g16 _k42 5 F9 G0 F7 G8 G9 G6 F3 F0 ut cm hg ie q3 q5 q0 t0
    ·rcases h.bucket hg with q2|⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1⟩
     ·exact False.elim (FQ.f1 _k34 1 q1 q2)
     ·obtain ⟨q4,o9,t2⟩:=jointFarOne73 mix q3 (by decide)
      exact FQ.g16 _k42 6 F9 G0 G8 G9 G6 F3 F0 ut uv ie q3 q5 q0 q1 y1 t2
     ·obtain ⟨q4,o9,t2⟩:=jointFarOne73 mix q3 (by decide)
      exact FQ.g16 _k42 7 F9 G0 G8 G9 G6 F3 F0 ut uv ie q3 q5 q0 q2 y1 t2
     ·obtain ⟨q4,o9,t2⟩:=jointFarOne73 mix q3 (by decide)
      exact FQ.g16 _k42 8 F9 G0 F7 G8 G9 G6 F3 F0 ut ie q3 q5 q0 q2 y1 t2
   ·rcases h.far1 hg more q3 with q1|q1
    ·obtain ⟨q2,y1,t0⟩:=jointFarOne73 mix q3 (by decide)
     exact FQ.g17 _k43 2 F9 F4 G0 G2 G8 G9 G6 F3 F0 ut cm hg ie q3 q5 q0 t0
    ·rcases h.bucket hg with q2|⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1⟩
     ·exact False.elim (FQ.f1 _k34 1 q1 q2)
     ·obtain ⟨q4,o9,t2⟩:=jointFarOne73 mix q3 (by decide)
      exact FQ.g17 _k43 3 F9 F4 G0 G2 G8 G9 G6 F3 F0 ut ie q3 q5 q0 q1 y1 t2
     ·obtain ⟨q4,o9,t2⟩:=jointFarOne73 mix q3 (by decide)
      exact FQ.g17 _k43 4 F9 F4 G0 G2 G8 G9 G6 F3 F0 ut ie q3 q5 q0 q2 y1 t2
     ·obtain ⟨q4,o9,t2⟩:=jointFarOne73 mix q3 (by decide)
      exact FQ.g17 _k43 5 F9 F4 G0 G2 G8 G9 G6 F3 F0 ut ie q3 q5 q0 q2 y1 t2
  ·rcases id hp with q0|⟨q0,q6⟩|q0
   ·exact False.elim (FQ.f3 _k36 1 q3 q0)
   ·rcases jointFarTwo73 mix q3 hp (by decide) with ⟨q1,q7,y6⟩|⟨q1,q7⟩
    ·exact FQ.g16 _k42 9 G0 F7 G8 G9 G6 F3 F0 ut cm ie gr her q3 y8 q6 y6
    ·exact False.elim (FQ.f3 _k36 2 q0 q1)
   ·rcases jointFarTwo73 mix q3 hp (by decide) with ⟨q1,q7,y6⟩|⟨q1,q7⟩
    ·exact False.elim (FQ.f3 _k36 3 q0 q1)
    ·exact FQ.g17 _k43 6 F9 G0 F7 G8 G6 F0 F2 ut av cm ie gr her hw y8 q0 q7
  ·obtain ⟨q0,q6⟩:=jointFarRest73 mix q3 (by decide) (by decide)
   exact FQ.g17 _k43 7 F9 G0 G8 G6 F0 F2 un uv av cm ie gr her hw q3 y8 q6
  ·obtain ⟨q0,q6⟩:=jointFarRest73 mix q3 (by decide) (by decide)
   exact FQ.g17 _k43 8 F9 G0 F7 G8 G6 F0 F2 ut av cm ie gr her hw q3 q5 q6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F0:=h.pay.pole.1;have F3:=h.pay.pos;have F4:=h.q.he.1;have F7:=h.q.hv.2;have F8:=h.q.hc;have G0:=h.q.hi;have G2:=h.q.ha;have G6:=h.cz;have G8:=h.b0;have G9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q8|q8
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) q8 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q0|q0
    ·have q1:=q0
     obtain ⟨q2,y1⟩:=mixCell
     exact FQ.g18 _k45 0 F8 F4 G0 G2 G8 G9 G6 F3 F0 ut hg ie hs hL wax1 q0 q2 y1
    ·rcases nearDiv53 nuq with q1|⟨q1,q7⟩
     ·have q2:=q0
      obtain ⟨q4,o9⟩:=mixCell
      exact FQ.g17 _k43 9 F8 G0 F7 G8 G9 G6 F3 F0 ut hg ie hs hL wax1 q0 q4 o9
     ·have q2:=q0
      obtain ⟨q4,o9⟩:=mixCell
      exact False.elim (FQ.f2 _k35 0 hg q7 q4)
   ·rcases nu with q0|q0
    ·have q1:=q0
     obtain ⟨q2,y1,t0,t3⟩:=mixCell
     exact FQ.g18 _k45 1 F8 F4 G0 G2 G8 G9 G6 F3 F0 ut hg ie hs wax1 wax3 q0 q2 t3
    ·rcases nearDiv53 nuq with q1|⟨q1,q7⟩
     ·have q2:=q0
      obtain ⟨q4,o9,t2,t8⟩:=mixCell
      exact FQ.g17 _k43 10 F8 G0 F7 G8 G9 G6 F3 F0 ut hg ie hs wax1 wax3 q0 q4 t8
     ·have q2:=q0
      obtain ⟨q4,o9,t2,t8⟩:=mixCell
      exact False.elim (FQ.f2 _k35 1 hg q7 q4)
   ·rcases nu with q0|q0
    ·have q1:=q0
     obtain ⟨q2,y1,t0,t3⟩:=mixCell
     exact FQ.g18 _k45 2 F8 F4 G0 G2 G8 G9 G6 F3 F0 ut hg ie hs wax1 wax3 q0 q2 t3
    ·rcases nearDiv53 nuq with q1|⟨q1,q7⟩
     ·have q2:=q0
      obtain ⟨q4,o9,t2,t8⟩:=mixCell
      exact FQ.g17 _k43 11 F8 G0 F7 G8 G9 G6 F3 F0 ut ie hs q8 wax1 wax3 q0 q1 t8
     ·have q2:=q0
      obtain ⟨q4,o9,t2,t8⟩:=mixCell
      exact False.elim (FQ.f2 _k35 2 hg q7 q4)
   ·rcases nu with q0|q0
    ·have q1:=q0
     obtain ⟨q2,y1,t0⟩:=mixCell
     exact FQ.g18 _k45 3 F8 F4 G0 G2 h.q.hs G8 G9 G6 F3 F0 ut hs rv lmu q8 wax2 q0 t0
    ·have q1:=q0
     obtain ⟨q2,y1,t0⟩:=mixCell
     exact FQ.g16 _k42 10 F8 F4 G0 h.q.hs G8 G6 F3 F0 ut ur hs rv q8 wax0 wax2 t0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q1|q1
    ·exact FQ.g19 _k46 0 F4 G0 G2 G8 G9 G6 F3 F0 ut cm ie hs hL lmu2 q8 y2 y q0 q1
    ·exact FQ.g19 _k46 1 F4 G0 G2 G8 G9 G6 F3 F0 ut cm ie hs lmu2 lmu q8 y2 y q0 q1
   ·rcases nearDiv53 nuq2 with q1|⟨q1,q7⟩
    ·rcases nu with q2|q2
     ·exact FQ.g19 _k46 2 G0 G2 G8 G9 G6 F3 F0 ut av cm ie hs lmu q8 y2 y q0 q1 q2
     ·exact FQ.g18 _k45 4 G0 F7 G8 G9 G6 F3 F0 ut cm ie hs lmu2 q8 y2 y q0 q1 q2
    ·rcases nu with q2|q2
     ·exact FQ.g19 _k46 3 F4 G0 h.q.hr G2 G8 G9 G6 F3 F0 ut cm hs rv lmu q8 y2 y q0 q2
     ·exact FQ.g18 _k45 5 F4 G0 h.q.hs G8 G9 G6 F3 F0 ut cm hs rv q8 y2 y q0 q1 q2
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F0:=h.pay.pole.1;have F3:=h.pay.pos;have F4:=h.q.he.1;have F5:=h.q.he.2;have F6:=h.q.hv.1;have F7:=h.q.hv.2;have F8:=h.q.hc;have F9:=h.q.hL;have G0:=h.q.hi;have G2:=h.q.ha;have G6:=h.cz;have G8:=h.b0;have G9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,y9⟩|⟨q8,y9⟩|⟨q8,y9⟩
  ·have paired:=mainBands73 (by decide) (one q8) (mainY q8) (mainY q8)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact False.elim (FQ.f8 _k38 1 F6 F7 G2 G8 G9 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k38 2 F6 F7 G2 G8 G9 hg hw high.eq wax0)
   ·obtain ⟨q0,q6,q9⟩:=mixCell
    exact FQ.g17 _k43 12 F8 F6 G2 G8 G9 G6 F3 F0 ut hg ie hw high.eq wax0 wax1 wax2 q9
   ·obtain ⟨q0,q6⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (57) with q1|q1
    ·rcases step53 k (69) with q2|q2
     ·exact False.elim (FQ.f8 _k38 3 F6 F7 G2 G8 G9 hg high.eq wax0 q2)
     ·rcases step53 i (0) with q4|q4
      ·exact False.elim (FQ.f9 _k39 0 F5 F6 G2 G8 hg la high.eq wax0 q1 q4)
      ·exact FQ.g17 _k43 13 F8 F9 F7 G2 G8 G6 F3 un ut hg ie high.eq wax0 wax1 q6 q2 q4
    ·rcases h.highCash64 high with ⟨q2,y1⟩|q2|⟨q2,y1,t0,t3⟩|⟨q2,y1,t0,t3⟩
     ·exact FQ.g17 _k43 14 F8 F9 F4 G0 G8 G9 G6 F3 av ie high.eq q8 wax0 wax1 q6 q1 q2
     ·exact FQ.g17 _k43 15 F8 F9 F4 G0 G8 G6 F3 F0 ut ie high.eq q8 wax0 wax1 q6 q1 q2
     ·exact FQ.g17 _k43 16 F8 F9 F4 G0 G8 G9 G6 F3 F0 ut hg ie high.eq wax0 wax1 q6 y1
     ·exact False.elim (FQ.f9 _k39 1 F5 F6 F7 G8 G9 hg hw high.eq wax0 t0)
   ·obtain ⟨q0,q6,q9,y3⟩:=mixCell
    exact FQ.g17 _k43 17 F8 F4 G0 G2 G8 G9 G6 F3 F0 ut av hg high.eq wax0 wax1 wax3 y3
   ·obtain ⟨q0,q6,q9⟩:=mixCell
    rcases step53 r (89) with q1|q1
    ·exact FQ.g17 _k43 18 F8 F9 F6 G2 G8 G9 G6 F3 F0 ut hg ie high.eq wax0 wax2 q9 q1
    ·rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
     ·rcases step53 a (0) with q4|q4
      ·exact FQ.g17 _k43 19 F8 F9 F4 G0 G8 G6 F3 F0 av high.eq q8 wax0 wax2 q9 q1 q2 q4
      ·rcases step53 k (83) with y0|y0
       ·exact FQ.g16 _k42 11 F8 F9 F6 G8 G9 G6 F3 un ut ie q8 wax0 wax2 q9 q1 y0
       ·exact FQ.g17 _k43 20 F8 F9 F4 G0 G8 G6 F3 F0 ut hg high.eq wax0 wax2 q9 q2 q4 y0
     ·exact FQ.g17 _k43 21 F8 F9 G0 G8 G9 G6 F3 F0 hg ie high.eq wax0 wax2 q9 q2 y1 w1
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3,w0⟩|⟨q0,q6,q9,y3,w0⟩
    ·obtain ⟨q1,q7,y6,_⟩:=mixCell
     exact FQ.g17 _k43 22 F8 F4 G0 G8 G6 av ie lm high.eq high.w2 q8 wax0 wax1 wax2 q0 q6 y6
    ·obtain ⟨q1,q7,y6,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
     ·rcases step53 p (373) with q4|q4
      ·exact False.elim (FQ.f9 _k39 2 F5 F6 F7 high.eq q8 wax0 q6 y3 q2 q4)
      ·exact FQ.g17 _k43 23 F8 G2 G8 G6 F0 ut hg lm high.eq high.w2 wax0 wax1 wax2 q9 y6 q2 q4
     ·rcases h.vCases with q4|⟨q4,o9,t2,t8,x3,m3⟩
      ·rcases step53 p (399) with y0|y0
       ·exact FQ.g17 _k43 24 F8 G8 G6 F0 ut ie high.eq q8 wax0 wax1 wax2 q6 y3 y6 q2 q4 y0
       ·exact FQ.g17 _k43 25 F8 F4 G0 G8 G6 F0 ut high.eq q8 wax0 wax1 wax2 q6 y6 q2 q4 y0
      ·exact FQ.g17 _k43 26 F8 G0 G8 G6 F0 ie high.eq q8 wax0 wax1 wax2 y3 y6 q2 q4 o9 m3
    ·obtain ⟨q1,q7,y6,_⟩:=mixCell
     rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q4|q4
      ·exact False.elim (FQ.f6 _k37 0 F5 G2 hg lm q6 q2 q4)
      ·exact FQ.g17 _k43 27 F8 G0 G8 G6 F0 ut lm high.eq q8 wax0 wax1 wax2 q6 y3 y6 q2 q4
     ·exact False.elim (FQ.f6 _k37 1 F5 G0 high.w2 q9 q2 y1)
    ·obtain ⟨q1,q7,y6,_⟩:=mixCell
     exact FQ.g17 _k43 28 F8 F4 F6 G8 G6 F0 ut ie lm high.eq q8 wax0 wax1 wax2 q6 y3 y6
    ·obtain ⟨q1,q7,y6,_⟩:=mixCell
     exact FQ.g17 _k43 28 F8 F4 F6 G8 G6 F0 ut ie lm high.eq q8 wax0 wax1 wax2 q6 y3 y6
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3,w0⟩|⟨q0,q6,q9,y3,w0⟩
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k43 29 F8 F9 F4 G0 G8 G6 av ie lm high.eq high.w2 q8 wax0 y7 q0 q6 q7
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k43 30 F8 F9 F4 G0 F6 G8 G6 F0 ut high.eq high.w2 q8 wax0 y7 q6 y3 q7
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k43 31 F8 F9 G0 G8 G6 F0 ut ie lm high.eq high.w2 high.w5 q8 wax0 y7 y3 q7
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k44 0 F8 F9 F4 F6 G8 G6 F0 ut ie lm high.eq q8 wax0 y7 q6 y3 q7
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k44 0 F8 F9 F4 F6 G8 G6 F0 ut ie lm high.eq q8 wax0 y7 q6 y3 q7
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3,w0⟩|⟨q0,q6,q9,y3,w0⟩
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k44 1 F8 F9 F4 G0 G8 G6 av ie lm high.eq high.w2 q8 wax1 ge8 q0 q6 q7
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k44 2 F8 F9 F4 G0 F6 G8 G6 F0 ut high.eq high.w2 q8 wax1 ge8 q6 y3 q7
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k44 3 F8 F9 G0 G8 G6 F0 ut ie lm high.eq high.w2 high.w5 q8 wax1 ge8 y3 q7
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k44 4 F8 F9 F4 F6 G8 G6 F0 ut ie lm high.eq q8 wax1 ge8 q6 y3 q7
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k44 4 F8 F9 F4 F6 G8 G6 F0 ut ie lm high.eq q8 wax1 ge8 q6 y3 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q8 with q0|⟨q0,q6⟩|q0
   ·exact FQ.g17 _k44 5 F9 F4 G0 G2 G8 G9 G6 F3 F0 ut av high.eq q8 y9 y y2 q0
   ·exact FQ.g17 _k44 6 F4 G0 G2 G8 G9 G6 F3 F0 ut av high.eq q8 y9 y y2 q0 q6
   ·rcases h.mains60 high with ⟨q1,q7⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4,w4⟩|⟨q1,q7,y6,y4,w4⟩
    ·exact FQ.g17 _k44 7 F9 F4 G0 G8 G6 av ie lm high.eq high.w2 q8 y9 y y2 q0 q1 q7
    ·exact FQ.g17 _k44 8 F9 F4 G0 F6 G8 G6 F0 ut high.eq high.w2 q8 y9 y y2 q0 q7 y4
    ·exact FQ.g17 _k44 9 F9 G0 G8 G6 F0 ut ie lm high.eq high.w2 high.w5 q8 y9 y y2 q0 y4
    ·exact FQ.g17 _k44 10 F9 F4 F6 G8 G6 F0 ut ie lm high.eq q8 y9 y y2 q0 q7 y4
    ·exact FQ.g17 _k44 10 F9 F4 F6 G8 G6 F0 ut ie lm high.eq q8 y9 y y2 q0 q7 y4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q8 with q0|⟨q0,q6,q9⟩|q0
   ·exact FQ.g17 _k44 11 F9 F4 G0 F6 G2 G8 G9 G6 F3 F0 av high.eq q8 y9 y y2 q0
   ·exact FQ.g17 _k44 12 F4 G0 G2 G8 G9 G6 F3 F0 ut lm high.w2 q8 y9 y y2 q0 q6
   ·exact FQ.g17 _k44 13 F9 F4 G0 F6 G8 G6 F0 h.pay.floor ut lm high.eq high.w2 q8 y9 y y2 q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k44 14 F9 F4 G0 G8 G9 G6 F3 F0 un av lm high.eq high.w2 q8 y9 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F559_3
open ProximityPrize.SubmissionBinaryLower.FQ.S
def fZ:=m 4 (a (s v3 v4) v7)
def g0:=a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)
def g1:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def g2:=a (a (a (a (a (a (a (m 10000003000 (s v0 v1)) (m 9789476684 v1)) (m (-9507014544) v2)) (m 2127226428 v3)) (m 5592072218 (s v4 v5))) (m (-7719298246) v6)) (m (-1537714896) (s v7 v5))) (m 210688868 v8)
def g3:=m 2 (k 128)
def g4:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)
def g5:=m 3 (k 128)
def g6:=m (-2) (k 128)
def g7:=m 4 (a (s v0 v1) v2)
def g8:=m 4 (a (s v4 v7) v5)
def g9:=s (m 4 v11) (m 2 (a v4 v0))
def ga:=s (s (s (a g4 (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def gb:=s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)
def gc:=m (-6) (k 128)
def gd:=m (-3) (k 128)
def gf:=m 2 v11
def gg:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def eJ:=L v0 z0
def eK:=L (k 2) v0
def fe:=L g3 v0
def fy:=E v0 (k 128)
def e1:=L (k 128) v0
def e2:=L (m 4 v0) v1
def fO:=L v1 (k 128)
def fR:=L v1 g3
def fV:=L v1 g5
def fW:=L (a (s v0 (m 2 v1)) z1) v2
def eL:=L v2 (s v0 (m 2 v1))
def eM:=L g3 g7
def eN:=L g7 (k 128)
def eo:=E g7 g3
def er:=L g5 g7
def d8:=L v0 z1
def q:=L z0 v1
def eY:=L (k 128) v2
def f6:=G (m 2 (s (m 3 v3) (m 2 v2))) (a (m 3 (s v1 v4)) v0)
def fa:=L (k 2) (s (a (m 3 v0) v5) (m 2 v4))
def cK:=L v5 z0
def fl:=L (s v3 v0) (m 2 (k 42))
def fr:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def fv:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def fw:=E v4 z1
def fx:=E v5 z1
def c:=L z0 v0
def eF:=L (a v2 v1) z1
def co:=L z0 v3
def eG:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fz:=L (s (m 2 v5) (m 2 v2)) v6
def fA:=L v5 (a v7 v2)
def fB:=E g8 (k 128)
def fC:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def dX:=L (a v1 v0) z1
def l:=L z0 v2
def dY:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def dl:=L (k 128) v6
def dZ:=L (a v7 z1) v5
def e0:=E v5 (s (a (m 2 v6) v2) v7)
def fD:=E g8 (m 0 (k 128))
def fE:=E g8 (m 1 (k 128))
def eH:=E g8 g5
def fF:=L v4 (k 69)
def fG:=L (k 128) v4
def fH:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def fI:=E v6 (s (a (m 2 v4) v2) v8)
def fJ:=E (m 4 (a (s v5 v8) v6)) g5
def fK:=L (s v8 v0) (m 2 (k 57))
def fL:=L v7 z0
def fM:=E v5 (s (a (m 2 v6) v8) v7)
def fN:=L (s (a (a (s (m 2 v7) v5) z1) v0) v8) (s (a (m 3 v0) v1) (m 2 v2))
def r:=T (a (a (a (a (a (a g2 (m 140982461 v9)) (m 9746477007 v10)) (m 4024093533 v11)) (m 300685322 v12)) (m 52922790 v13)) (m 225660354 v14)) z0
def e:=L z0 v8
def cM:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def f:=L v1 v0
def w:=L z0 v11
def o:=L z0 v9
def b:=L z0 v10
def bK:=L z0 v5
def bE:=L (a v6 v5) (a v4 v0)
def bD:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def U:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def fP:=E (a (s v3 v4) v7) z0
def g:=L z0 v12
def bo:=L z0 v13
def fQ:=L z0 v14
def x:=L (n (k 128)) v12
def bB:=L v6 z1
def d:=L (m 2 v5) v10
def bF:=L (a (a v6 v0) v2) z1
def e3:=L (m 2 v2) (a v3 v0)
def e4:=L z0 (a (a v3 v7) v0)
def eI:=L fZ (n (k 128))
def e5:=L (m 3 fZ) v13
def fS:=L g6 v14
def bl:=L (k 128) v11
def cp:=L (m 0 (k 128)) v14
def fT:=L fZ g6
def fU:=L (a gc (m 1 fZ)) v14
def j:=L z0 v6
def bm:=L (a v0 v2) z1
def cb:=L z0 v15
def e6:=L (a v2 (m 3 v5)) v15
def V:=E fZ (k 128)
def bg:=L (m (-4) (k 128)) v13
def J:=L gd v14
def bS:=L (k 2) v10
def e7:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 18 v10)) (m 10 v5)) v9
def bh:=L v15 (a (a (m 2 v4) v0) z1)
def fX:=L (a v2 v5) z1
def cc:=L (s (m 5 gb) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def cN:=L v3 (s v15 (m 2 v7))
def bi:=L z0 v4
def e8:=L (s g1 (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def fY:=L v7 (a v4 v0)
def e9:=L z0 (a g0 (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def ea:=L v6 z0
def eb:=L z0 (a g0 (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def dm:=L (s g1 (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def d1:=L z0 (a g0 (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def dM:=L z0 (a (m 6 g0) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def ei:=L z0 (a (m 12 g0) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def d2:=L v15 (m 2 v4)
def dN:=L v6 v4
def dO:=L (a v4 (m 2 v7)) (m 2 v15)
def dP:=L (s g1 (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def dQ:=L (s g1 (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def dR:=L (s g1 (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bH:=E fZ g3
def bM:=L (m (-8) (k 128)) v13
def bf:=L gc v14
def bY:=L v2 z0
def d3:=E v2 z1
def ej:=E v15 z1
def ek:=E v6 z0
def el:=L (k 2) v4
def bI:=L g5 fZ
def bN:=L (m (-12) (k 128)) v13
def h:=T (a (a (a (a (a (a (a (a g2 (m 9507017664 v6)) (m 140982461 v9)) (m 9746477007 v10)) (m (-3033008322) v11)) (m 4024093533 v12)) (m 300685322 v13)) (m 52922790 v14)) (m 225660354 v15)) z0
def t:=L (n (k 128)) v13
def eO:=L v5 (a v3 v0)
def bt:=L (s v11 (k 128)) v8
def y:=L (a v0 v2) v6
def em:=L (a (m (-12) (k 128)) (m 3 fZ)) v14
def cC:=L (s gf v0) v4
def en:=L (a gc (m 1 fZ)) v15
def z:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bA:=L (m (-12) (k 128)) v14
def bd:=L gc v15
def bO:=L g3 v11
def bP:=E v8 v11
def cD:=E v11 g5
def cE:=L gf (m 3 v8)
def dS:=L (m 4 (k 128)) v11
def dT:=L (m 4 (k 128)) v8
def d4:=L v11 v4
def d5:=L (a (k 128) v6) v4
def eP:=L g3 fZ
def ep:=L (s (m 3 fZ) (m 15 (k 128))) v14
def bu:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def d6:=L (m 2 v2) v4
def b8:=E v11 (k 128)
def eQ:=L (m 4 (k 128)) v13
def d7:=L (m 9 (k 128)) v14
def es:=L (m 6 (k 128)) v15
def cF:=E fZ (m 5 (k 128))
def bJ:=L (m 0 (k 128)) v15
def et:=L (a (k 89) z1) v4
def eR:=L v3 (k 83)
def b5:=L z0 v16
def b6:=L (a v2 (m 3 v5)) v16
def eS:=L fZ z0
def cG:=L (a gf v16) (a v7 v4)
def d9:=L (a (a gb v16) v6) v9
def dU:=L v7 v4
def eT:=L (m 5 (k 128)) fZ
def bQ:=L (m (-4) (k 128)) v14
def cH:=L (m 7 (k 128)) fZ
def eu:=L (m (-5) (k 128)) v14
def cI:=L g9 v16
def eU:=L v16 (k 128)
def cl:=L (m (-4) (k 128)) v15
def da:=L g3 v13
def ev:=L g3 v14
def eV:=L v16 g3
def ew:=L v16 (s (m 4 v11) (k 128))
def eW:=L (a v4 z1) v7
def A:=E v7 (s (a gf v16) v4)
def eX:=L (m (-9) (k 128)) v14
def db:=E fZ g5
def eZ:=L (a (k 69) z1) v3
def f0:=L (a z0 z1) v0
def ey:=L (m 2 (a (k 57) z1)) (s v4 v6)
def f1:=L v16 z1
def f2:=L (k 2) v16
def f3:=E fZ (m 4 (k 128))
def bC:=L g6 v15
def f4:=L v4 (k 89)
def f5:=L v16 z0
def f7:=L (a z0 z1) v16
def f8:=L (a (k 83) z1) v3
def ez:=E v16 z1
def bv:=G (m 2 (s (m 3 v4) gf)) (a (m 3 (s v16 v0)) v6)
def bw:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bZ:=E fZ (m 6 (k 128))
def dc:=L (a (s g4 (m 18 v10)) (m 10 v5)) v9
def ca:=L gd v15
def cm:=L (s ga (m 20 gg)) (m 2 v9)
def f9:=L (s v4 v6) (m 2 (k 42))
def cJ:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def dd:=L (m 2 (a (k 42) z1)) (s v4 v6)
def fb:=L v9 (k 399)
def fc:=L (a (k 399) z1) v9
def fd:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def de:=L (s ga (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def df:=L gg z0
def dg:=L (s (s (a g4 (m 35 v6)) (k 25)) (m 21 v0)) v9
def dh:=L (m (-8) (k 128)) v14
def dV:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def di:=L (m 8 (k 128)) fZ
def cn:=E v11 g3
def ff:=L fZ (m 9 (k 128))
def fg:=E fZ (m 10 (k 128))
def dj:=L (m 11 (k 128)) fZ
def fh:=L fZ (m 15 (k 128))
def fi:=E fZ (m 16 (k 128))
def fj:=L (m 17 (k 128)) fZ
def bR:=L (m 4 (s (s (a v16 gf) v7) v4)) v17
def fk:=L v17 (k 128)
def fm:=L v17 g3
def fo:=L v17 g5
def cL:=L (s v17 (k 128)) v13
def fp:=L (s v16 (k 128)) v13
def eA:=L (a g6 (m 2 v16)) v15
def dk:=L (a gd (m 3 v17)) v14
def eB:=L g9 v17
def fq:=L (m 4 v11) v13
def eC:=L (a g6 (m 2 v17)) v15
def eD:=L (a gd (m 3 v18)) v14
def fs:=L (m 4 (s (s (a v16 gf) v7) v4)) v18
def ft:=L (s v18 (k 128)) v13
def dW:=L g9 v18
def eE:=L (a g6 (m 2 v18)) v15
def fu:=L v18 (s (m 4 v11) (k 128))
def i:Int:=140982461
def B:Int:=105845580
def D:Int:=451320708
def I:Int:=8048187066
def M:Int:=421377736
def N:Int:=601370644
def W:Int:=158768370
def b0:Int:=421052632
def b1:Int:=12072280599
def b2:Int:=676981062
def b3:Int:=902055966
def b4:Int:=210688868
def b7:Int:=422947383
def b9:Int:=225660354
def ba:Int:=300685322
def bb:Int:=4024093533
def bc:Int:=52922790
def be:Int:=4054357322
def bj:Int:=631578948
def bk:Int:=632066604
def bn:Int:=1787719418
def bp:Int:=281964922
def bq:Int:=8108714644
def br:Int:=15438596692
def bs:Int:=2027178661
def bx:=-2473437824
def bz:Int:=7719298346
def bG:Int:=19453771632
def bL:Int:=1409824610
def bT:Int:=23157895038
def bU:Int:=2469416204
def bV:Int:=2644532712
def bW:Int:=5363158254
def bX:Int:=6081535983
def cd:Int:=2066321678
def ce:Int:=2098333528
def cf:Int:=21626378127
def cg:Int:=2276847994
def ch:Int:=2473437824
def ci:Int:=2832706694
def cj:Int:=5679483358
def ck:Int:=5824893651
def cq:Int:=1202741288
def cr:Int:=16096374132
def cs:Int:=19492954014
def ct:Int:=211691160
def cu:Int:=2638002215
def cv:Int:=30877193384
def cw:Int:=30877386730
def cx:Int:=3704124306
def cy:Int:=399622568
def cz:Int:=606617390
def cA:Int:=842105264
def cB:Int:=902641416
def cO:Int:=1427744809
def cP:Int:=15788830308
def cQ:Int:=158033894
def cR:Int:=210526316
def cS:Int:=2114736115
def cT:Int:=2765980090
def cU:Int:=2855489618
def cV:Int:=3165602658
def cW:Int:=3169459018
def cX:Int:=5639298440
def cY:Int:=8318732198
def cZ:Int:=842755472
def d0:Int:=9743982308
def dn:=-3165602658
def dp:=-5824893651
def dq:Int:=1011120792
def dr:Int:=1063613214
def ds:Int:=1116547668
def dt:Int:=11418976679
def du:Int:=1221647108
def dv:Int:=15298380072
def dw:Int:=1582801329
def dx:Int:=16708042103
def dy:Int:=17285102513
def dz:Int:=1819852170
def dA:Int:=29239431021
def dB:Int:=29637591300
def dC:Int:=33727134240
def dD:Int:=3598491776
def dE:Int:=3664941324
def dF:Int:=44305265088
def dG:Int:=6198965034
def dH:Int:=6830543982
def dI:Int:=7765347375
def dJ:Int:=7933598136
def dK:Int:=853086898
def dL:Int:=9508377054
def ec:=-14840626944
def ed:=-210688868
def ee:=-632066604
def ef:=-691552366
def eg:=-7868687339
def eh:=-9496807974
@[reducible] def c0:List FQ.C:=[p [eJ,eK] [1,1],p [fe,fy] [1,1]]
@[reducible] def c1:List FQ.C:=[p [e1,e2,fO] [4,1,1],p [e1,e2,fR] [4,1,1],p [e1,e2,fV] [4,1,1]]
@[reducible] def c2:List FQ.C:=[p [fW,eL] [1,1],p [eM,eN] [1,1],p [eo,er] [1,1],p [er,eo] [1,1]]
@[reducible] def c3:List FQ.C:=[p [d8,q,eY,f6,fa,cK,fl] [19,6,8,2,3,3,12],p [d8,q,fr,fv,fw,fx] [2,1,1,1,-3,1]]
@[reducible] def c4:List FQ.C:=[p [c,q,eF,co,eG,fz,fA,fB,fC] [1,51,43,2,2,1,4,-1,1],p [c,dX,l,co,dY,dl,dZ,e0,fD] [14,6,1,2,2,2,5,-1,1],p [c,dX,l,co,dY,dl,dZ,e0,fE] [14,6,1,2,2,2,5,-1,1],p [c,dX,l,co,dY,dl,e0,eH,fF] [56,24,4,8,8,8,-4,-1,20]]
@[reducible] def c5:List FQ.C:=[p [d8,q,l,co,fG,fH,fI,fJ,fK,fL] [8,8,4,4,12,2,-6,1,10,8],p [d8,q,eF,co,eG,dl,dZ,fM,eH,fN] [4,8,2,2,2,4,2,-2,1,2]]
@[reducible] def c6:List FQ.C:=[p [r,e,c,cM,f,w,o,b,bK,bE,bD,U,fP,g,bo,fQ] [1,b4,3158744386,80,cR,bb,i,9746477007,1088566508,2965790974,1088566428,3664940844,-2127226108,ba,bc,b9],p [r,e,x,bB,c,f,w,o,b,d,bF,e3,e4,eI,e5,fS] [2,M,N,11084332700,8494619868,b0,I,bp,br,be,4354263792,7329882648,bq,2478499369,B,D],p [r,e,x,bB,c,f,o,b,d,bF,e3,e4,eI,e5,bl,cp] [2,M,N,11084332700,8494619868,b0,bp,br,be,4354263792,7329882648,bq,2478499369,B,I,D],p [r,e,x,bB,c,f,w,o,b,d,bF,e3,e4,e5,fT,fU] [2,M,N,11084332700,8494619868,b0,I,bp,br,be,4354263792,7329882648,bq,B,bs,D]]
@[reducible] def c7:List FQ.C:=[p [r,e,x,j,l,bm,cb,f,w,e6,bD,U,V,bg,J,bS,e7] [3,bk,b3,19032633435,58808892292,7003236900,1939620407,bj,b1,175116508,cx,36371666952,dp,W,b2,cf,b7],p [r,e,x,c,f,w,bh,b,d,fX,cc,bF,bD,V,bg,J,cN] [3,bk,b3,7516147397,bj,b1,bG,23462057808,2393794149,1659024588,i,19453770432,cx,eg,W,b2,bG],p [r,e,x,j,c,l,bi,f,w,bh,b,d,U,V,bg,J,e8] [2,M,N,1055146121,ce,d0,bU,b0,I,bL,br,be,cP,bx,B,D,i],p [r,e,x,j,c,bi,f,w,bh,b,d,U,fY,V,bg,J,e9] [2,M,N,2527365712,ce,bU,b0,I,bL,br,be,10916839154,4871991154,bx,B,D,i],p [r,e,x,c,l,bi,f,w,bh,b,d,U,V,bg,J,ea,eb] [2,M,N,ce,1285034648,5289065424,b0,I,bL,br,be,10149531868,bx,B,D,1059590794,i],p [r,e,x,c,l,bi,f,w,b,d,U,V,bg,J,dm,ea,d1] [4,cZ,cq,7016316276,2570069296,13397780068,cA,cr,cv,bq,20299063736,-4946875648,ct,cB,i,2824093893,i],p [r,e,x,c,l,bi,f,w,bh,b,d,U,V,bg,J,ea,dM] [12,2528266416,3608223864,12590001168,7710207888,31734392544,2526315792,48289122396,cX,92631580152,24326143932,60897191208,ec,635073480,2707924248,3537895544,i],p [r,e,x,j,c,l,bi,f,w,bh,b,d,U,V,bg,J,ei] [24,5056532832,7216447728,4202805792,25180002336,37977609536,63468785088,5052631584,96578244792,cX,185263160304,48652287864,133072979296,-29681253888,1270146960,5415848496,i],p [r,e,x,j,c,l,bi,f,w,b,d,U,V,bg,J,d2,e9] [2,M,N,7399356866,3508158138,d0,bU,b0,I,br,be,cP,bx,B,D,bL,i],p [r,e,x,c,l,bi,f,w,b,d,bE,U,V,bg,J,d2,eb] [2,M,N,2448567344,1285034648,4229474630,b0,I,15968392089,3524561925,1059590794,10149531868,bx,B,D,bL,i],p [r,e,x,c,l,bi,cb,f,w,b,d,U,V,bg,J,dm,d1] [250,52672217000,75171330500,325556011530,386556842440,639674681740,84722816790,52631579000,0xea3baa98d2,1929824586500,506794665250,1381655239220,-309179728000,13230697500,56415088500,7399356866,10223450759],p [r,e,x,c,l,bi,f,w,b,d,bE,U,V,bg,J,d2,dM] [12,2528266416,3608223864,14691404064,7710207888,28196497000,2526315792,48289122396,94400527924,22557196160,3537895544,60897191208,ec,635073480,2707924248,cX,i],p [r,e,x,j,c,l,bi,f,w,b,d,U,V,bg,J,d2,ei] [24,5056532832,7216447728,4202805792,30819300776,37977609536,63468785088,5052631584,96578244792,185263160304,48652287864,133072979296,-29681253888,1270146960,5415848496,cX,i],p [r,e,x,l,cb,f,w,b,dN,d,bE,U,V,bg,J,dO,dP] [2,M,N,4104687068,1600,b0,I,16487762656,1075994181,3005191358,2098331928,11559358078,bx,B,D,cS,i],p [r,e,x,j,c,l,bi,f,w,bh,b,d,U,V,bg,J,e9] [2,M,N,7399356866,ce,d0,bU,b0,I,bL,br,be,cP,bx,B,D,i],p [r,e,x,c,l,bi,f,w,bh,b,d,bE,U,V,bg,J,eb] [2,M,N,1038742734,1285034648,4229474630,b0,I,bL,15968392089,3524561925,1059590794,10149531868,bx,B,D,i],p [r,e,x,j,c,l,bi,f,w,b,d,U,V,bg,J,dQ,d1] [22,4635155096,6615077084,11606607331,27311142638,36692574888,58179719664,4631578952,88530057726,169824563612,44597930542,122923447428,-27207816064,1164301380,4964527788,b7,1127859688],p [r,e,x,c,l,bi,f,w,bh,b,d,bE,U,V,bg,J,dM] [12,2528266416,3608223864,9052105624,7710207888,28196497000,2526315792,48289122396,cX,94400527924,22557196160,3537895544,60897191208,ec,635073480,2707924248,i],p [r,e,x,j,c,l,bi,f,w,b,d,U,V,bg,J,dR,d1] [20,4213777360,6013706440,12666198125,20983335280,41046838680,52890654240,4210526320,80481870660,154385966920,40543573220,115593564780,-24734378240,1058455800,4513207080,b7,986877227],p [r,e,x,j,l,bm,cb,f,w,e6,bD,U,bH,bM,bS,e7,bf] [3,bk,b3,19032633435,58808892292,7003236900,1939620407,bj,b1,175116508,cx,36371666952,dp,W,cf,b7,b2],p [r,e,x,bB,f,w,bh,b,d,bE,cc,bF,bH,bM,cN,bY,bf] [3,bk,b3,3812023091,bj,b1,bG,20780483361,5075368596,cx,i,15641747341,eg,W,bG,12879296291,b2],p [r,e,x,c,f,w,b,cc,bH,bM,cN,d3,ej,cK,ek,el,bf] [3,bk,b3,7516148597,bj,b1,25855851957,i,eg,W,bG,28521043632,bG,13854861498,23157894738,42611667570,b2],p [r,e,x,j,c,l,bi,f,w,bh,b,d,U,bH,bM,e8,bf] [2,M,N,1055146121,ce,d0,bU,b0,I,bL,br,be,cP,bx,B,i,D],p [r,e,x,bB,c,l,f,w,bh,b,bK,bD,U,bH,bM,dm,bf] [2,M,N,cS,4917982748,6223867056,b0,I,4229473830,cs,bq,bq,4510233428,bx,B,i,D],p [r,e,x,l,cb,f,w,b,dN,d,bE,U,bH,bM,dO,dP,bf] [2,M,N,4104687068,1600,b0,I,16487762656,1075994181,3005191358,2098331928,11559358078,bx,B,cS,i,D],p [r,e,x,bB,c,f,w,bh,b,bK,cc,bF,bD,bH,bM,dQ,bf] [25,5267221700,7517133050,10492009640,143467202163,5263157900,100602338325,129691810880,241403795151,24093312478,94088751,111094053060,63290655270,-30447529045,1323069750,1621147636,5641508850],p [r,e,x,bB,c,f,w,bh,b,bK,bF,bD,U,bH,bM,dR,bf] [2,M,N,2699304731,7153063352,b0,I,9868772270,cs,bU,5054729824,5289065424,1690584208,bx,B,i,D],p [r,e,x,j,l,bm,cb,f,w,e6,bD,U,bI,bN,bS,e7,bf] [3,bk,b3,19032633435,58808892292,7003236900,1939620407,bj,b1,175116508,cx,36371666952,ck,W,cf,b7,b2],p [r,e,x,bB,f,w,bh,b,d,bE,cc,bF,bI,bN,cN,bY,bf] [3,bk,b3,3812023091,bj,b1,bG,20780483361,5075368596,cx,i,15641747341,7868687339,W,bG,12879296291,b2],p [r,e,x,c,f,w,b,cc,bI,bN,cN,d3,ej,cK,ek,el,bf] [3,bk,b3,7516148597,bj,b1,25855851957,i,7868687339,W,bG,28521043632,bG,13854861498,23157894738,42611667570,b2],p [r,e,x,j,c,l,bi,f,w,bh,b,d,U,bI,bN,e8,bf] [2,M,N,1055146121,ce,d0,bU,b0,I,bL,br,be,cP,ch,B,i,D],p [r,e,x,bB,c,l,f,w,bh,b,bK,bD,U,bI,bN,dm,bf] [2,M,N,cS,4917982748,6223867056,b0,I,4229473830,cs,bq,bq,4510233428,ch,B,i,D]]
@[reducible] def c8:List FQ.C:=[p [r,e,x,l,cb,f,w,b,dN,d,bE,U,bI,bN,dO,dP,bf] [2,M,N,4104687068,1600,b0,I,16487762656,1075994181,3005191358,2098331928,11559358078,ch,B,cS,i,D],p [r,e,x,bB,c,f,w,bh,b,bK,cc,bF,bD,bI,bN,dQ,bf] [25,5267221700,7517133050,10492009640,143467202163,5263157900,100602338325,129691810880,241403795151,24093312478,94088751,111094053060,63290655270,30447529045,1323069750,1621147636,5641508850],p [r,e,x,bB,c,f,w,bh,b,bK,bF,bD,U,bI,bN,dR,bf] [2,M,N,2699304731,7153063352,b0,I,9868772270,cs,bU,5054729824,5289065424,1690584208,ch,B,i,D],p [h,t,c,bm,f,g,o,b,d,eO,bt,bl,y,em,cC,en] [1,ba,11577192582,7719295126,cR,bb,i,9551769008,194707999,dE,b4,5286395190,bn,bc,be,b9],p [h,t,c,bm,q,z,g,o,b,d,bt,bl,y,V,bA,cC,bd] [1,ba,cj,ci,dq,du,bb,i,bz,bs,b4,7729689406,bn,79016947,bc,5276004430,b9],p [h,t,c,bm,q,z,g,o,b,d,y,V,bA,cC,bO,bP,bd] [1,ba,cj,ci,dq,du,bb,i,bz,bs,bn,79016947,bc,5276004430,7729689406,ed,b9],p [h,t,c,bm,q,z,g,o,b,d,y,V,bA,cC,cD,cE,bd] [3,b3,17038450074,8498120082,3033362376,dE,b1,b7,bT,bX,bW,237050841,W,15828013290,-22978379350,b4,b2],p [h,t,c,bm,q,z,g,o,b,d,y,V,bA,cC,dS,dT,bd] [1,ba,cj,ci,dq,du,bb,i,bz,bs,bn,79016947,bc,5276004430,7519000538,b4,b9],p [h,c,bm,q,z,g,o,b,d,bt,y,d4,d5,eP,ep,bo,bd] [1,10955487788,379021718,dq,du,bb,i,bz,bs,b4,4241404394,2822319454,2453684976,79751423,bc,ba,b9],p [h,e,j,c,bi,cM,f,g,o,b,d,bu,d6,b8,eQ,d7,es] [1,b4,bn,6124535360,306758339,531806607,cR,bb,i,bz,bs,cQ,4437439484,3033008322,ba,bc,b9],p [h,e,t,l,q,z,g,o,bK,d,y,b8,cF,cp,bJ,et,eR] [2,M,N,15995336196,7437428980,7858481612,I,bp,cv,cs,3575438836,6066016644,-1195762955,B,D,15967196256,16245562188]]
@[reducible] def c9:List FQ.C:=[p [h,t,j,c,b5,q,z,g,o,b,d,b6,bt,bl,eS,em,cG,en] [1,ba,bn,cW,cT,cd,cg,bb,i,cY,cO,cy,b4,3508885862,222188666,bc,cV,b9],p [h,t,j,c,b5,q,z,g,o,b,d,b6,bt,bl,V,bA,cG,bd] [1,ba,bn,cW,cT,cd,cg,bb,i,cY,cO,cy,b4,3508885862,cz,bc,cV,b9],p [h,t,j,c,b5,q,z,g,o,b,d,b6,V,bA,cG,bO,bP,bd] [1,ba,bn,cW,cT,cd,cg,bb,i,cY,cO,cy,cz,bc,cV,3508885862,ed,b9],p [h,t,j,c,b5,q,z,g,o,b,d,b6,V,bA,cG,cD,cE,bd] [3,b3,bW,dL,8297940270,dG,dH,b1,b7,24956196594,4283234427,1198867704,dz,W,9496807974,-10315968718,b4,b2],p [h,t,j,c,b5,q,z,g,o,b,d,b6,V,bA,cG,dS,dT,bd] [1,ba,bn,cW,cT,cd,cg,bb,i,cY,cO,cy,cz,bc,cV,3298196994,b4,b9],p [h,t,c,bm,f,g,b,d9,d,b6,bt,y,d4,d5,dU,ep,bI,bd] [2,N,29570104952,13538444360,b0,I,15861544075,bp,3631409939,bp,M,5193619806,5644638908,1336216048,10713461712,B,1945079798,D],p [h,t,c,bm,f,g,b,d9,d,b6,bt,y,d4,d5,dU,eT,bQ,bd] [2,N,29570104952,13538444360,b0,I,15861544075,bp,3631409939,bp,M,5193619806,5644638908,1336216048,10713461712,1627543058,B,D],p [h,t,c,bm,f,g,b,d9,d,b6,bt,y,d4,d5,dU,cH,bA,bd] [2,N,29570104952,13538444360,b0,I,15861544075,bp,3631409939,bp,M,5193619806,5644638908,1336216048,10713461712,1627543058,B,D],p [h,e,c,bm,q,z,g,o,b,d,bl,y,bu,bo,eu,cI,eU,cl] [1,b4,cj,ci,dK,dr,bb,i,bz,bs,7519000538,bn,cQ,ba,bc,cu,cu,b9],p [h,e,c,bm,q,z,g,o,b,d,bl,y,bu,da,ev,cI,eV,bJ] [1,b4,cj,ci,dK,dr,bb,i,bz,bs,7519000538,bn,cQ,ba,bc,cu,cu,b9],p [h,e,c,bm,q,z,g,o,b,d,y,bu,b8,da,d7,cI,ew,bJ] [1,b4,cj,ci,dK,dr,bb,i,bz,bs,bn,cQ,3033008322,ba,bc,cu,cu,b9],p [h,e,l,b5,q,z,g,o,b,d,bl,y,eW,A,bH,bo,eX,bd] [1,b4,7997668098,3991799064,3718714490,3929240806,bb,i,bz,bs,4950589806,bn,4130982030,-3991799064,1432813796,ba,bc,b9],p [h,e,t,bm,b5,f,g,o,bK,d,bl,y,A,db,bf,cl,eZ,f0] [4,cZ,cq,30877180504,bq,cA,cr,563929844,61754386768,38985908028,4085396000,7150877672,-8108714644,3564893557,ct,cB,22768479940,77185964912],p [h,e,t,j,c,q,z,g,o,b6,y,A,b8,db,bf,cl,ey,bS] [9,1896199812,2706167898,30098394268,58055816872,13154444450,15049181294,36216841797,1268842149,12163071966,13203333754,-12163071966,2970930966,2738331184,476305110,2030943186,27212253260,87718293063],p [h,e,t,j,c,f,g,o,b,d,y,A,b8,db,bf,cl,ey,f1] [1,b4,ba,3664944844,19296491228,cR,bb,i,bz,bs,9507014544,dE,10362890970,-531806607,bc,b9,11384239970,dE],p [h,e,t,j,c,q,z,g,o,b,d,bl,y,A,db,bf,cl,f2] [1,b4,ba,1388096850,3569081586,cd,cg,bb,i,bz,bs,3298196994,cy,dn,cz,bc,b9,cV],p [h,e,j,c,l,b5,q,z,g,o,b,b6,bl,A,f3,bo,J,bC] [3,bk,bW,dL,cU,5442450652,dG,dH,b1,b7,dA,be,9894590982,eh,dz,b3,W,b2],p [h,e,t,l,b5,q,z,g,o,b,d,bl,y,A,cF,cp,bJ,f4] [1,b4,ba,7997668098,8122781094,3718714490,3929240806,bb,i,bz,bs,13212553866,bn,-8122781094,1432813796,bc,b9,8261964060],p [h,e,t,j,c,f,g,o,b,b6,A,b8,cF,cp,bJ,et,bY,f5] [3,bk,b3,bW,29368430052,bj,b1,b7,dA,be,10994823972,31088672910,-1595419821,W,b2,34152719910,24466686310,15049181294],p [h,e,t,j,c,f,g,o,b,d,bl,A,cF,cp,bJ,bY,f7,f8] [4,cZ,cq,7150877672,39157906736,cA,cr,563929844,cv,bq,4085396000,-8108714644,3564893557,ct,cB,38028058176,bq,22768479940],p [h,e,t,c,q,z,g,o,b,bl,y,A,cF,cp,bJ,d3,ez,cK] [1,b4,ba,4957178436,cd,cg,bb,i,9746477007,3298196994,bn,dn,cz,bc,b9,-1388096850,dn,be],p [h,e,j,c,f,g,b6,y,bv,A,bw,b8,bZ,bo,bQ,bS,dc,ca] [3,bk,dD,dI,bj,b1,bV,dv,dt,dC,bV,cw,dp,b3,W,cf,b7,b2],p [h,e,bB,l,b5,f,g,b,d,A,bw,b8,bZ,bo,bQ,cm,ca,f9] [2,M,8989852802,35616730936,ce,b0,I,br,be,-688508918,13657690006,4688998808,bx,N,B,i,D,12565291638],p [h,e,f,g,b,d,y,A,b8,bZ,bo,bQ,cJ,cm,ca,dd,bY,fb] [31,6531354908,6526315796,124746899523,239298248726,62842538491,24788844700,252201008322,598425274626,-94643771937,9321244982,1640606490,174043241202,7815776712,6995470974,143412783944,269928606164,11261097133],p [h,e,j,c,f,g,b,d,A,b8,bZ,bo,bQ,cJ,ca,dd,bY,fc] [1,b4,5842076740,9789476684,cR,bb,bz,bs,1832470662,6697949646,-531806607,ba,bc,1832470662,b9,5886827984,9507014544,i],p [h,e,c,f,g,b,y,A,b8,bZ,bo,bQ,cm,ca,dd,d3,ez,cK] [2,M,45640907222,b0,I,cs,31983217216,12969181088,32004378820,bx,N,B,i,D,28407778380,-12969188128,11559356478,bq],p [h,e,c,f,g,b,d,bv,A,b8,bZ,bo,bQ,fd,de,ca,bY,dd] [18,3792399624,55715651188,3789473688,72433683594,138947370228,36489215898,51595964754,142099472772,132409236324,-22260940416,5412335796,952610220,18415324718,1268842149,4061886372,214918429490,22224745836],p [h,e,j,l,f,g,b,d,y,bv,A,b8,bZ,bo,bQ,df,dg,ca] [3,bk,dy,ds,bj,b1,bT,bX,dB,dx,dF,cw,dp,b3,W,dJ,b7,b2],p [h,e,t,j,c,f,g,b6,y,bv,A,bw,b8,cH,dh,bS,dc,bd] [3,bk,b3,dD,dI,bj,b1,bV,dv,dt,dC,bV,cw,ck,W,cf,b7,b2],p [h,e,t,j,c,l,f,g,b,d,A,bw,b8,cH,dh,cJ,cm,bd] [2,M,N,1485341818,6278527564,10502620680,b0,I,br,be,3499921628,7379162442,13065859900,ch,B,2090097018,i,D],p [h,e,t,c,f,g,b,d,y,bv,A,bw,dV,b8,cH,dh,de,bd] [4,cZ,cq,9888440324,cA,cr,cv,bq,5691773268,709365618,ef,9493895837,4555063429,26131719800,4946875648,ct,bp,cB],p [h,e,t,j,l,f,g,b,d,y,bv,A,b8,cH,dh,df,dg,bd] [3,bk,b3,dy,ds,bj,b1,bT,bX,dB,dx,dF,cw,ck,W,dJ,b7,b2]]
@[reducible] def c10:List FQ.C:=[p [h,e,t,j,c,f,g,b6,y,bv,A,bw,b8,bA,di,bS,dc,bd] [3,bk,b3,dD,dI,bj,b1,bV,dv,dt,dC,bV,cw,W,ck,cf,b7,b2],p [h,e,t,j,c,l,f,g,b,d,A,bw,b8,bA,di,cJ,cm,bd] [2,M,N,1485341818,6278527564,10502620680,b0,I,br,be,3499921628,7379162442,13065859900,B,ch,2090097018,i,D],p [h,e,t,c,f,g,b,d,y,bv,A,bw,dV,b8,bA,di,de,bd] [4,cZ,cq,9888440324,cA,cr,cv,bq,5691773268,709365618,ef,9493895837,4555063429,26131719800,ct,4946875648,bp,cB],p [h,e,t,j,l,f,g,b,d,y,bv,A,b8,bA,di,df,dg,bd] [3,bk,b3,dy,ds,bj,b1,bT,bX,dB,dx,dF,cw,W,ck,dJ,b7,b2],p [h,t,j,c,b5,q,z,g,o,b,d,b6,A,cn,bP,J,bC,ff] [1,ba,bn,cW,cT,cd,cg,bb,i,cY,cO,cy,dn,-3508885862,ed,bc,b9,cz],p [h,j,c,l,b5,q,z,g,o,b,b6,A,cn,bP,J,bC,fg,bo] [3,bW,dL,cU,5442450652,dG,dH,b1,b7,dA,be,eh,-10526657586,ee,W,b2,dz,b3],p [h,t,j,c,f,g,b6,y,bv,A,bw,cn,bP,J,bC,dj,bS,dc] [3,b3,dD,dI,bj,b1,bV,dv,dt,dC,bV,30245320126,ee,W,b2,ck,cf,b7],p [h,t,j,c,l,f,g,b,d,A,bw,cn,bP,J,bC,dj,cJ,cm] [2,N,1485341818,6278527564,10502620680,b0,I,br,be,3499921628,7379162442,12644482164,-421377736,B,D,ch,2090097018,i],p [h,t,c,f,g,b,d,y,bv,A,bw,dV,cn,bP,J,bC,dj,de] [4,cq,9888440324,cA,cr,cv,bq,5691773268,709365618,ef,9493895837,4555063429,25288964328,-842755472,ct,cB,4946875648,bp],p [h,t,j,l,f,g,b,d,y,bv,A,cn,bP,J,bC,dj,df,dg] [3,b3,dy,ds,bj,b1,bT,bX,dB,dx,dF,30245320126,ee,W,b2,ck,dJ,b7],p [h,t,j,c,l,b5,q,z,g,o,b,b6,A,cD,cE,J,bC,fh] [3,b3,bW,dL,cU,5442450652,dG,dH,b1,b7,dA,be,eh,-10315968718,b4,W,b2,dz],p [h,j,c,l,b5,f,g,o,b,d,bv,bw,cD,cE,J,bC,fi,bo] [3,5557866253,17789482083,15458252256,584123997,bj,b1,b7,bT,bX,194707999,10994823972,7898815234,b4,W,b2,-1595419821,b3],p [h,t,j,c,l,f,g,b,d9,d,bv,A,bw,cD,cE,J,bC,fj] [3,b3,7229461632,609815994,16747665168,bj,b1,bT,b7,bX,1443355995,4753015368,11317177200,12410253986,b4,W,b2,2441314587],p [h,t,j,c,l,b5,q,z,g,o,b,d,A,bw,dS,dT,J,bC] [3,b3,bW,14361316174,8507010536,4643868854,2559260694,3190839642,b1,b7,bT,bX,-4643868854,6066173900,188712742,bk,W,b2]]
@[reducible] def c11:List FQ.C:=[p [h,e,j,c,b5,q,z,g,o,b,d,b6,bl,bu,bo,eu,bR,fk,cl] [2,M,3575438836,6338918036,5531960180,1706173796,2127226428,I,bp,16637464396,cU,799245136,6596393988,2426469560,N,B,dw,dw,D],p [h,e,j,c,l,b5,q,z,g,o,b,b6,bl,bu,da,ev,bR,fm,bJ] [6,1264133208,10726316508,19016754108,5710979236,10884901304,5118521388,6381679284,24144561198,845894766,58478862042,bq,19789181964,7279408680,1804111932,317536740,4748403987,4748403987,1353962124],p [h,e,j,c,b5,q,z,g,o,b,d,b6,bl,bu,da,d7,bR,fo,bJ] [2,M,3575438836,6338918036,5531960180,1706173796,2127226428,I,bp,16637464396,cU,799245136,6596393988,2426469560,N,B,dw,dw,D],p [h,e,j,c,b5,cM,q,z,g,o,b,d,bu,d6,cL,b8,d7,bR,es] [15,3160333020,26815791270,76984805820,18041119320,5289150258,2218002954,5375897694,60361402995,2114736915,115789475190,30407679915,8384214850,43782383992,4510279830,9412886190,793841850,4510279830,3384905310],p [h,c,bm,q,z,g,o,b,d,bt,y,bu,fp,bO,eA,dk,cI,ew,eB] [1,cj,ci,dK,dr,bb,i,bz,bs,b4,bn,cQ,ba,820778146,b9,bc,2479233845,1727227815,W],p [h,j,c,cM,q,z,g,o,b,d,bt,bu,d6,bO,eA,dk,cI,fq,eB] [5,8938597090,25574417600,1745613218,774208054,1826839634,20120467665,704912305,38596491730,10135893305,1053444340,790169470,18533518152,4103890730,1128301770,264613950,2256603540,1503426610,793841850]]
@[reducible] def c12:List FQ.C:=[p [h,j,c,b5,q,z,g,o,b,d,bt,y,bu,bo,cL,bO,eC,eD,bR,fs] [2,2776193700,7138163172,6331205316,1706173796,2127226428,I,bp,br,be,M,799245136,2426469560,238747471,362623173,7017771724,D,B,1265264589,317536740],p [h,j,c,b5,q,z,g,o,b,d,bt,y,bu,cL,ft,bO,eC,eD,bR,dW] [7,7806698182,25938560986,20726733780,5971608286,7445292498,28168654731,986877227,54035088422,14190250627,1474822076,4707337744,8015148518,2022438489,82358765,26472180802,1579622478,370459530,5181683445,1193737355],p [h,c,b5,q,z,g,o,b,d,b6,bt,y,bu,cL,bO,eE,dk,dW,fu,bR] [3,12215959528,4366583294,2559260694,3190839642,b1,b7,24878186553,4361244468,1146861010,bk,bW,2311916450,b3,7975778742,b2,W,3319469725,1965507601,1378361076],p [h,j,c,b5,cM,q,z,g,o,b,b6,bt,bu,d6,cL,bO,eE,dk,dW,bR] [15,26815791270,53919082380,7295434910,2703184231,7389935008,10547829748,60361402995,2114736915,146197155105,20271786610,3160333020,11559582250,16951891779,4510279830,39878893710,3384905310,793841850,6769810620,6891805380]]
end _F559_3
private theorem _k47:FQ.allOk 1 _F559_3.c0=true:=by decide +kernel
private theorem _k48:FQ.allOk 2 _F559_3.c1=true:=by decide +kernel
private theorem _k49:FQ.allOk 3 _F559_3.c2=true:=by decide +kernel
private theorem _k50:FQ.allOk 6 _F559_3.c3=true:=by decide +kernel
private theorem _k51:FQ.allOk 8 _F559_3.c4=true:=by decide +kernel
private theorem _k52:FQ.allOk 9 _F559_3.c5=true:=by decide +kernel
private theorem _k53:FQ.allOk 15 _F559_3.c6=true:=by decide +kernel
private theorem _k54:FQ.allOk 16 _F559_3.c7=true:=by decide +kernel
private theorem _k55:FQ.allOk 16 _F559_3.c8=true:=by decide +kernel
private theorem _k56:FQ.allOk 17 _F559_3.c9=true:=by decide +kernel
private theorem _k57:FQ.allOk 17 _F559_3.c10=true:=by decide +kernel
private theorem _k58:FQ.allOk 18 _F559_3.c11=true:=by decide +kernel
private theorem _k59:FQ.allOk 19 _F559_3.c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F559_4
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hf:=m 4 (a (s v3 v4) v7)
def hg:=a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)
def hh:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def hi:=s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)
def hj:=a (a (a (a (a (a (a (m 9789476684 (s v0 v1)) (m 9789476684 v1)) (m (-9507014544) v2)) (m 2167802950 v3)) (m 5551495696 (s v4 v5))) (m (-7719298246) v6)) (m (-1479741330) (s v7 v5))) (m 134337364 v8)
def hk:=m 2 (k 128)
def hl:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def hm:=s (m 8 v3) (m 4 v7)
def hn:=m 3 (k 128)
def ho:=m (-2) (k 128)
def hp:=m 4 (a (s v0 v1) v2)
def hq:=m 4 (a (s v4 v7) v5)
def hr:=s (m 4 v11) (m 2 (a v4 v0))
def hs:=s (a (m 3 v6) v2) (m 2 v0)
def ht:=s (s hm (k 34)) (m 31 v0)
def hu:=m (-6) (k 128)
def hv:=m (-3) (k 128)
def hw:=m 2 v11
def e8:=L v0 z0
def eG:=L (k 2) v0
def fM:=L hk v0
def gz:=E v0 (k 128)
def dI:=L (k 128) v0
def eu:=L (m 4 v0) v1
def gS:=L v1 (k 128)
def gY:=L v1 hk
def h5:=L v1 hn
def bH:=L v0 z1
def fm:=L (k 2) v1
def fq:=L (s v1 v0) (m 2 z0)
def fs:=L (a (k 115) z1) v1
def fw:=L (s v1 v0) (m 2 (k 57))
def fx:=L v0 (a z1 (s v0 v1))
def fy:=L (s v0 v1) (m 2 z0)
def fA:=L (a (s v0 (m 2 v1)) z1) v2
def fD:=L v2 (s v0 (m 2 v1))
def fF:=L hk hp
def fI:=L hp (k 128)
def eT:=E hp hk
def eV:=L hn hp
def fS:=E v1 (s (a (m 2 v0) v2) v3)
def g0:=E (m 4 (a (s v4 v3) v1)) hn
def ct:=E v2 z1
def g7:=L (k 4) (s (m 2 v4) v1)
def gh:=L v3 (k 116)
def l:=L z0 v1
def gv:=L (k 128) v2
def gy:=G (m 2 (s (m 3 v3) (m 2 v2))) (a (m 3 (s v1 v4)) v0)
def gA:=L (k 2) (s (a (m 3 v0) v5) (m 2 v4))
def cv:=L v5 z0
def gB:=L v3 (k 85)
def gC:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def gD:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def gE:=E v4 z1
def gF:=E v5 z1
def et:=L (a v2 v1) z1
def cV:=L z0 v3
def gG:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def gH:=E v5 hk
def gI:=L (s v4 v0) (m 2 (k 84))
def c:=L z0 v0
def gJ:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v0 v3)) v4)
def gK:=E v5 (s (a (m 2 v2) v0) v1)
def df:=E v2 hk
def f7:=L (m 11 (k 128)) (m 4 (a (s v6 v1) v5))
def gL:=L z0 (s (a (s (m 2 v1) v5) v4) v0)
def f8:=L v6 (k 181)
def f9:=L v3 z0
def fa:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def fb:=E v5 (s (a (m 2 v2) v3) v1)
def fc:=L (k 2) (s (a (m 3 v0) v6) (m 2 v4))
def cW:=L v6 z0
def gM:=L (a (k 341) z1) v5
def gN:=L v3 z1
def gO:=G (m 2 (s (m 3 v2) (m 2 v3))) (a (m 3 (s v1 v4)) v0)
def gP:=E v5 (s (a (m 2 v3) v1) v2)
def gQ:=L v5 (s (a (m 2 v2) v4) (m 4 v6))
def gR:=E v3 hk
def gT:=L v2 (k 170)
def fd:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def gU:=L (s (m 2 v5) (m 2 v2)) v6
def gV:=L v5 (a v7 v2)
def gW:=E hq (k 128)
def gX:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def dJ:=L (a v1 v0) z1
def j:=L z0 v2
def ev:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def dg:=L (k 128) v6
def ew:=L (a v7 z1) v5
def ey:=E v5 (s (a (m 2 v6) v2) v7)
def gZ:=E hq (m 0 (k 128))
def h0:=E hq (m 1 (k 128))
def h1:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def h2:=E v5 (s (a (m 2 v6) v1) v7)
def ez:=E hq hn
def fe:=L v7 (k 115)
def h3:=L v7 (k 114)
def h4:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def h6:=L (k 128) v5
def h7:=E v4 (s (a (m 2 v5) v6) v7)
def h8:=E (m 4 (a (s v3 v7) v4)) hn
def h9:=L (a z0 z1) v6
def ha:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def ff:=L v7 z0
def hb:=E v5 (s (a (m 2 v6) v8) v7)
def hc:=L (s (a (a (s (m 2 v7) v5) z1) v0) v8) (s (a (m 3 v0) v1) (m 2 v2))
def fg:=E v1 (s (a (m 2 v2) v3) v4)
def fh:=L (m 11 (k 128)) (m 4 (a (s v5 v4) v1))
def fi:=L (s (a (a (s (m 2 v4) v1) z1) v0) v3) (s (a (m 3 v0) v6) (m 2 v7))
def fj:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v5) (m 4 v1)) v3) v0)) (m 15 v0)) (m 42 v7)) (k 31)) (m 15 v3)) (m 20 (s (a (m 3 v0) v6) (m 2 v7)))) (m 2 v8)
def fk:=L (a (k 181) z1) v5
def hd:=L v8 (k 192)
def fl:=L v1 (k 341)
def he:=L v8 (k 194)
def r:=T (a (a (a (a (a (a hj (m 140350882 v9)) (m 50000000200 v10)) (m 10 v11)) (m 299044001 v12)) (m 42458810 v13)) (m 242558904 v14)) z0
def e:=L z0 v8
def B:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def w:=L z0 v11
def i:=L z0 v9
def b:=L z0 v10
def br:=L v6 v4
def bb:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def J:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def fo:=E (a (s v3 v4) v7) z0
def g:=L z0 v12
def bk:=L z0 v13
def fp:=L z0 v14
def t:=L (n (k 128)) v12
def f:=L v6 z1
def d:=L (m 2 v5) v10
def bP:=L (a (a v6 v0) v2) z1
def e9:=L (m 2 v2) (a v3 v0)
def ea:=L z0 (a (a v3 v7) v0)
def eH:=L hf (n (k 128))
def eb:=L (m 3 hf) v13
def fr:=L ho v14
def bn:=L (k 128) v11
def ec:=L (m 0 (k 128)) v14
def ft:=L hf ho
def fu:=L (a hu (m 1 hf)) v14
def b2:=L (a v0 v2) z1
def fv:=L (a v2 (m 3 v5)) v15
def d4:=L v7 (a v4 v0)
def V:=E hf (k 128)
def b7:=L (m (-4) (k 128)) v13
def x:=L hv v14
def ck:=L (k 2) v10
def ed:=L (a (s (m 5 (a (a hm v15) v6)) (m 18 v10)) (m 10 v5)) v9
def b8:=L v15 (a (a (m 2 v4) v0) z1)
def cl:=L (a v2 v5) z1
def cA:=L (s (m 5 ht) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def d5:=L v3 (s v15 (m 2 v7))
def bs:=L z0 v6
def bt:=L z0 v4
def ee:=L (s hh (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def dw:=L z0 (a hg (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def ef:=L z0 (a hg (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def dx:=L (s hh (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dy:=L z0 (a hg (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def dz:=L z0 (a (m 6 hg) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def eI:=L z0 (a (m 12 hg) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def dA:=L v15 (m 2 v4)
def bc:=L z0 v5
def eJ:=L z0 v15
def eg:=L (a v4 (m 2 v7)) (m 2 v15)
def eh:=L (s hh (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def ei:=L (s hh (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def ej:=L (s hh (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def fz:=L (a v6 v5) (a v4 v0)
def eK:=L (s (m 2 v7) (m 2 v0)) v15
def bW:=E hf hk
def cm:=L (m (-8) (k 128)) v13
def b6:=L hu v14
def bd:=L v2 z0
def eL:=E v15 z1
def eM:=E v6 z0
def eN:=L (k 2) v4
def bX:=L hn hf
def cn:=L (m (-12) (k 128)) v13
def h:=T (a (a (a (a (a (a (a (a hj (m 120 v6)) (m 140350882 v9)) (m 50000000200 v10)) (m (-3033658513) v11)) (m 10 v12)) (m 299044001 v13)) (m 42458810 v14)) (m 242558904 v15)) z0
def o:=L (n (k 128)) v13
def fB:=L (n v0) v3
def bu:=L (s v11 (k 128)) v8
def eO:=L (a (m (-12) (k 128)) (m 3 hf)) v14
def d6:=L (s hw v0) v4
def eP:=L (a hu (m 1 hf)) v15
def fC:=L (a (s (m 5 ht) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bv:=L (m (-12) (k 128)) v14
def b4:=L hu v15
def co:=L hk v11
def bo:=E v8 v11
def d7:=E v11 hn
def d8:=L hw (m 3 v8)
def ek:=L (m 4 (k 128)) v11
def el:=L (m 4 (k 128)) v8
def dB:=L v11 v4
def dC:=L (a (k 128) v6) v4
def fE:=L hk hf
def eQ:=L (s (m 3 hf) (m 15 (k 128))) v14
def fG:=L v5 (a v3 v0)
def em:=E v3 (s v4 v7)
def W:=E v11 (k 128)
def d9:=L (m 4 (k 128)) v13
def cp:=L (m 9 (k 128)) v14
def cQ:=L (m 6 (k 128)) v15
def fH:=L (a z0 z1) v7
def dD:=L (a z0 z1) v0
def bp:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def fJ:=L (m 2 (a z0 z1)) (s v4 v6)
def cR:=E hf hn
def cq:=L (m (-4) (k 128)) v15
def eR:=L (a (k 116) z1) v4
def bC:=E v11 hk
def bf:=L ho v15
def cS:=L (a (k 181) z1) v3
def fK:=L (a (k 170) z1) v4
def fL:=L v7 (k 341)
def eS:=L (a (k 194) z1) v9
def b5:=L z0 v16
def M:=L (a v2 (m 3 v5)) v16
def fN:=L hf z0
def da:=L (a hw v16) (a v7 v4)
def dE:=L (a (a ht v16) v6) v9
def en:=L v7 v4
def fO:=L (m 5 (k 128)) hf
def cr:=L (m (-4) (k 128)) v14
def cT:=L (m 7 (k 128)) hf
def eU:=L (m (-5) (k 128)) v14
def db:=L hr v16
def fP:=L v16 (k 128)
def dF:=L hk v13
def eW:=L hk v14
def fQ:=L v16 hk
def cU:=L (m 0 (k 128)) v15
def eo:=L v16 (s (m 4 v11) (k 128))
def cB:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def fR:=L (a v4 z1) v7
def q:=E v7 (s (a hw v16) v4)
def fT:=L (m (-9) (k 128)) v14
def fU:=L (a (k 114) z1) v4
def fV:=L v16 z0
def eX:=L (a (k 115) z1) v4
def fW:=L v16 z1
def fX:=L (m 2 (a (k 57) z1)) (s v4 v6)
def ep:=E v16 z1
def fY:=E hf (m 4 (k 128))
def eY:=E hf (m 5 (k 128))
def fZ:=L (s v4 v6) (m 2 (k 44))
def g1:=L (m 2 (a (k 44) z1)) (s v4 v6)
def be:=G (m 2 (s (m 3 v4) hw)) (a (m 3 (s v16 v0)) v6)
def bY:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cC:=E hf (m 6 (k 128))
def dG:=L (a (s (m 5 (a (a hm v16) v6)) (m 18 v10)) (m 10 v5)) v9
def cD:=L hv v15
def bZ:=L (a v0 v2) v6
def cE:=L hs hl
def cs:=L (s (s (s hi (k 31)) (m 15 v16)) (m 20 hl)) (m 2 v9)
def g2:=L v9 (k 373)
def eZ:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def g3:=L (a (k 373) z1) v9
def er:=L (s (s (s hi (k 31)) (m 15 v16)) (m 20 hs)) (m 2 v9)
def g4:=L (a (k 85) z1) v4
def cF:=L hl z0
def cG:=L (s (s (a (m 5 (a (a hm v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def dc:=L (m (-8) (k 128)) v14
def dd:=L (m 8 (k 128)) hf
def g5:=L hf (m 9 (k 128))
def g6:=E hf (m 10 (k 128))
def cH:=L (m 11 (k 128)) hf
def g8:=L (m 2 (a (k 84) z1)) (s v4 v6)
def g9:=L v9 (k 194)
def f0:=L (k 2) v16
def ga:=L (s (s (s hi (k 21)) (m 15 v16)) (m 20 hl)) (m 2 v9)
def gb:=L (s (s (s hi (k 21)) (m 15 v16)) (m 20 hs)) (m 2 v9)
def gc:=L (a (k 192) z1) v9
def gd:=L (a (k 341) z1) v7
def gf:=L hf (m 15 (k 128))
def gg:=E hf (m 16 (k 128))
def gi:=L (m 17 (k 128)) hf
def cu:=L (m 4 (s (s (a v16 hw) v7) v4)) v17
def gj:=L v17 (k 128)
def gk:=L v17 hk
def gl:=L v17 hn
def es:=L (m 2 v2) v4
def de:=L (s v17 (k 128)) v13
def gm:=L (s v16 (k 128)) v13
def f1:=L (a ho (m 2 v16)) v15
def dH:=L (a hv (m 3 v17)) v14
def f2:=L hr v17
def gn:=L (m 4 v11) v13
def go:=L (m 4 v11) v16
def gp:=L (s v16 v17) v16
def gq:=L (m 2 (a z0 z1)) (s v16 v17)
def gr:=L v4 (k 116)
def f3:=L (a ho (m 2 v17)) v15
def f4:=L (a hv (m 3 v18)) v14
def gs:=L (m 4 (s (s (a v16 hw) v7) v4)) v18
def gu:=L (s v18 (k 128)) v13
def f5:=L hr v18
def f6:=L (a ho (m 2 v18)) v15
def gw:=L v18 (s (m 4 v11) (k 128))
def gx:=L (m 4 v11) v18
def y:Int:=1455353424
def z:Int:=1794264006
def A:Int:=254752860
def D:Int:=268674728
def I:Int:=485117808
def N:Int:=598088002
def U:Int:=84917620
def b0:Int:=140350882
def b1:Int:=806024184
def b3:Int:=1403508820
def b9:Int:=12215263098
def ba:Int:=842105292
def bg:Int:=280701764
def bh:Int:=287784738102
def bi:Int:=4071754366
def bj:Int:=421052646
def bl:=-2487410295
def bm:Int:=7295088560
def bq:Int:=7931403689
def bw:Int:=1343373640
def bx:Int:=2425589040
def bz:Int:=3251704425
def bA:Int:=424588100
def bB:Int:=95928246034
def bD:Int:=2990440010
def bE:Int:=22733685852
def bF:Int:=2529473452
def bG:Int:=395839855
def bI:Int:=127376430
def bJ:Int:=14155668782
def bK:Int:=299044001
def bL:Int:=4135402032
def bM:Int:=485844333218
def bN:Int:=727676712
def bO:Int:=897132003
def bQ:Int:=2178601304
def bR:Int:=242558904
def bS:Int:=29693709284
def bT:Int:=38727371520
def bU:Int:=42458810
def bV:Int:=70175441
def ca:Int:=100000000400
def cb:Int:=11672757345
def cc:Int:=134337364
def cd:Int:=143892369051
def ce:Int:=16009473276
def cf:Int:=27590212724
def cg:Int:=31725614756
def ch:Int:=46315788756
def ci:Int:=6107631549
def cj:Int:=77192981260
def cw:Int:=10839014750
def cx:Int:=300000001200
def cy:Int:=403012092
def cz:Int:=61417392974
def cI:Int:=13930866512
def cJ:Int:=15716141480
def cK:Int:=19578953368
def cL:Int:=2125267056
def cM:Int:=22382790356
def cN:Int:=27861733024
def cO:Int:=33406667764
def cP:Int:=88421056476
def cX:Int:=1083901475
def cY:Int:=1273764300
def cZ:Int:=2035877183
def d0:Int:=2807017640
def d1:Int:=5336491092
def d2:Int:=5947335551
def d3:Int:=8143508732
def dh:=-7462230885
def di:=-806024184
def dj:Int:=23157894378
def dk:Int:=24430526196
def dl:Int:=2487410295
def dm:Int:=33114644382
def dn:Int:=3647544280
def dp:Int:=38961251854
def dq:Int:=4210526460
def dr:Int:=47964123017
def ds:Int:=68201057556
def dt:Int:=7276767120
def du:Int:=7462230885
def dv:Int:=8971320030
def dK:Int:=10102106200
def dL:Int:=10379650388
def dM:Int:=11894671102
def dN:Int:=13071916164
def dO:Int:=16493856346
def dP:Int:=19014029088
def dQ:Int:=21004914016
def dR:Int:=2105262430
def dS:Int:=21100348280
def dT:Int:=2668245546
def dU:Int:=284842105944
def dV:Int:=30306318600
def dW:Int:=34458018022
def dX:Int:=3582110124
def dY:Int:=3607719528
def dZ:Int:=36784563964
def e0:Int:=36851594424
def e1:Int:=5186314692
def e2:Int:=63617548980
def e3:Int:=7588420356
def e4:Int:=7719298126
def e5:Int:=8794034220
def e6:Int:=9100975539
def e7:Int:=9611236232
def eA:=-102030680426
def eB:=-1083901475
def eC:=-1343373640
def eD:=-15740564945
def eE:=-31725614756
def eF:=-403012092
@[reducible] def c0:List FQ.C:=[p [e8,eG] [1,1],p [fM,gz] [1,1]]
@[reducible] def c1:List FQ.C:=[p [dI,eu,gS] [4,1,1],p [dI,eu,gY] [4,1,1],p [dI,eu,h5] [4,1,1],p [bH,fm,fq] [1,1,1],p [bH,fs,fw] [1,1,1],p [fx,eG,fy] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [fA,fD] [1,1],p [fF,fI] [1,1],p [eT,eV] [1,1],p [eV,eT] [1,1]]
@[reducible] def c3:List FQ.C:=[p [dI,fS,g0,ct,g7,gh] [12,-6,1,-6,2,10]]
@[reducible] def c4:List FQ.C:=[p [bH,l,gv,gy,gA,cv,gB] [7,6,8,2,3,3,12],p [bH,l,gC,gD,gE,gF] [2,1,1,1,-3,1],p [bH,l,et,cV,gG,gH,gI] [5,3,3,3,1,-4,6]]
@[reducible] def c5:List FQ.C:=[p [c,gJ,gK,df,f7,gL,f8,f9] [4,8,28,24,9,8,36,24],p [bH,fa,fb,df,fc,cW,gM,gN] [7,2,12,16,3,3,12,6],p [bH,l,gO,gP,gQ,gR,fc,gT] [29,24,7,-3,3,-34,12,51]]
@[reducible] def c6:List FQ.C:=[p [c,l,et,cV,fd,gU,gV,gW,gX] [1,51,43,2,2,1,4,-1,1],p [c,dJ,j,cV,ev,dg,ew,ey,gZ] [14,6,1,2,2,2,5,-1,1],p [c,dJ,j,cV,ev,dg,ew,ey,h0] [14,6,1,2,2,2,5,-1,1],p [c,l,j,h1,dg,h2,ez,fe,f9] [8,6,2,2,12,-6,1,10,6],p [c,dJ,j,cV,ev,dg,ey,ez,h3] [14,6,6,2,2,12,-6,1,10],p [c,dJ,j,h4,h6,h7,h8,fe,h9] [14,6,2,2,12,-6,1,10,6],p [bH,fa,fb,df,f7,ha,ff,f8] [14,4,12,8,3,6,6,12]]
@[reducible] def c7:List FQ.C:=[p [bH,l,et,cV,fd,dg,ew,hb,ez,hc] [4,8,2,2,2,4,2,-2,1,2],p [bH,fg,df,fh,fi,fj,cW,fk,hd,fl] [168,-44,-88,9,4,4,84,124,8,164],p [bH,fg,df,fh,fi,fj,cW,fk,fl,he] [168,-44,-88,9,4,4,84,124,164,8]]
@[reducible] def c8:List FQ.C:=[p [r,e,c,j,l,B,w,i,b,br,bb,J,fo,g,bk,fp] [1,cc,6141932404,1859827982,200,200,10,b0,50000000200,2035877383,cZ,3647543680,-2167802550,bK,bU,bR],p [r,e,t,f,c,w,i,b,d,bP,e9,ea,eH,eb,fr] [1,cc,bK,5507372262,4282104022,10,b0,dr,cZ,2211925984,dn,bi,1260497494,bU,bR],p [r,e,t,f,c,i,b,d,bP,e9,ea,eH,eb,bn,ec] [1,cc,bK,5507372262,4282104022,b0,dr,cZ,2211925984,dn,bi,1260497494,bU,10,bR],p [r,e,t,f,c,w,i,b,d,bP,e9,ea,eb,ft,fu] [1,cc,bK,5507372262,4282104022,10,b0,dr,cZ,2211925984,dn,bi,bU,1017938590,bR]]
@[reducible] def c9:List FQ.C:=[p [r,e,t,j,b2,w,br,fv,bb,J,d4,V,b7,x,ck,ed] [2,D,N,11084913836,4558241032,20,1966491136,b3,562982316,11505614220,12631580180,-3890919115,U,I,94947368648,bg],p [r,e,t,c,w,b8,b,d,cl,cA,bP,bb,V,b7,x,d5] [6,b1,z,15228084284,60,bT,288521044254,4742114610,3137877432,bg,38727369120,e3,eD,A,y,bT],p [r,e,t,bs,c,j,bt,w,b8,b,d,J,V,b7,x,ee] [2,D,N,979299398,bQ,e7,bF,20,b3,bB,bi,cJ,bl,U,I,b0],p [r,e,t,bs,c,bt,w,b8,b,d,J,d4,V,b7,x,dw] [2,D,N,2489470972,bQ,bF,20,b3,bB,bi,10910523364,4805618116,bl,U,I,b0],p [r,e,t,c,j,bt,w,b8,b,d,J,V,b7,x,cW,ef] [2,D,N,bQ,1190183312,d1,20,b3,bB,bi,dK,bl,U,I,1125963832,b0],p [r,e,t,c,j,bt,w,b,d,J,V,b7,x,dx,cW,dy] [2,D,N,dX,1190183312,6739999912,20,bB,bi,dK,bl,U,I,bV,1476841037,bV],p [r,e,t,c,j,bt,w,b8,b,d,J,V,b7,x,cW,dz] [6,b1,z,6535803912,3570549936,ce,60,d0,bh,b9,dV,dh,A,y,1974382676,bV],p [r,e,t,bs,c,j,bt,w,b8,b,d,J,V,b7,x,eI] [12,1612048368,3588528012,1665269928,13071607824,18369170432,32018946552,120,d0,575569476204,dk,66226672480,-14924461770,509505720,2910706848,bV],p [r,e,t,bs,c,j,bt,w,b,d,J,V,b7,x,dA,dw] [2,D,N,7295089088,dX,e7,bF,20,bB,bi,cJ,bl,U,I,b3,b0],p [r,e,t,bs,c,j,w,b,bc,bb,J,V,b7,x,dA,ef] [2,D,N,4210527260,dX,11863165496,20,ca,bF,d1,dK,bl,U,I,b3,b0],p [r,e,t,bs,c,j,w,b,bc,bb,J,V,b7,x,dx,dy] [2,D,N,5263158875,dX,14670183136,20,ca,d1,6739999912,dK,bl,U,I,bV,bV],p [r,e,t,bs,c,j,w,b,bc,bb,J,V,b7,x,dA,dz] [6,b1,z,14035090600,9342821552,35589496488,60,cx,e3,ce,dV,dh,A,y,d0,bV],p [r,e,t,bs,c,j,bt,w,b,d,J,V,b7,x,dA,eI] [12,1612048368,3588528012,1665269928,15878625464,18369170432,32018946552,120,575569476204,dk,66226672480,-14924461770,509505720,2910706848,d0,bV],p [r,e,t,c,j,eJ,w,b,br,d,J,V,b7,x,eg,eh] [2,D,N,2178599704,3997204152,1600,20,bB,3231225462,bi,11505616620,bl,U,I,dR,b0],p [r,e,t,bs,c,j,bt,w,b8,b,d,J,V,b7,x,dw] [2,D,N,7295089088,bQ,e7,bF,20,b3,bB,bi,cJ,bl,U,I,b0],p [r,e,t,c,j,w,b8,b,bc,bb,J,d4,V,b7,x,ef] [2,D,N,bQ,3442110976,20,b3,ca,bF,d1,5891578940,4210527260,bl,U,I,b0],p [r,e,t,bs,c,j,bt,w,b,d,J,V,b7,x,ei,dy] [22,2955422008,6578968022,10772293378,28175140804,35548157552,58701402012,220,0xf5af7595c6,44789298026,122351238760,-27361513245,934093820,5336295888,bj,1122807056],p [r,e,t,c,j,bt,w,b8,b,br,d,J,V,b7,x,dz] [6,b1,z,6535803912,3570549936,14035090600,60,d0,bh,1974382676,b9,dV,dh,A,y,bV],p [r,e,t,bs,c,j,w,b8,b,d,bb,J,V,b7,x,dw] [2,D,N,9824562540,bQ,14670183136,20,b3,98457719486,1542280914,bF,cJ,bl,U,I,b0],p [r,e,t,bs,c,j,w,b,bc,bb,J,V,b7,x,ej,dy] [10,bw,bD,32631584065,10893006520,73350915680,100,500000002000,12647367260,26682455460,57528075100,-12437051475,bA,bx,210526323,491228087],p [r,e,t,c,j,bt,w,b8,b,d,fz,J,V,b7,x,dz] [6,b1,z,4561421236,3570549936,14035090600,60,d0,288771929440,11228071760,1974382676,dV,dh,A,y,bV],p [r,e,t,j,b2,w,br,bb,J,eK,d4,bW,cm,ck,ed,b6] [2,D,N,8277896196,4558241032,20,dT,dT,8698596580,b3,12631580180,-3890919115,U,94947368648,bg,I],p [r,e,t,f,w,b8,b,br,d,cA,bP,bW,cm,d5,bd,b6] [6,b1,z,15228084284,60,bT,279363685182,e3,13899473682,bg,23499284836,eD,A,bT,33542802428,y],p [r,e,t,c,w,b,cA,bW,cm,d5,ct,eL,cv,eM,eN,b6] [6,b1,z,15228086684,60,293263158864,bg,eD,A,bT,57042087264,bT,27798947364,46315789476,85043163396,y],p [r,e,t,bs,c,j,bt,w,b8,b,d,J,bW,cm,ee,b6] [2,D,N,979299398,bQ,e7,bF,20,b3,bB,bi,cJ,bl,U,b0,I],p [r,e,t,f,c,j,w,b8,b,bc,bb,J,bW,cm,dx,b6] [2,D,N,dR,4985618944,6249130216,20,dq,ca,d3,d3,4488070920,bl,U,b0,I],p [r,e,t,c,j,eJ,w,b,br,d,J,bW,cm,eg,eh,b6] [2,D,N,2178599704,3997204152,1600,20,bB,3231225462,bi,11505616620,bl,U,dR,b0,I],p [r,e,t,f,c,w,b8,b,bc,cA,bP,bb,bW,cm,ei,b6] [30,4030120920,dv,13356141480,171866376388,300,154909486080,1497297691536,29835158388,112596436,131871489720,76669473300,-36748172245,cY,1936368576,dt],p [r,e,t,f,c,w,b8,b,bc,bP,bb,J,bW,cm,ej,b6] [2,D,N,2740357366,7157541648,20,9824561740,ca,bF,4978940344,d1,1681053280,bl,U,b0,I],p [r,e,t,j,b2,w,br,bb,J,eK,d4,bX,cn,ck,ed,b6] [2,D,N,8277896196,4558241032,20,dT,dT,8698596580,b3,12631580180,3890919115,U,94947368648,bg,I],p [r,e,t,f,w,b8,b,br,d,cA,bP,bX,cn,d5,bd,b6] [6,b1,z,15228084284,60,bT,279363685182,e3,13899473682,bg,23499284836,15740564945,A,bT,33542802428,y],p [r,e,t,c,w,b,cA,bX,cn,d5,ct,eL,cv,eM,eN,b6] [6,b1,z,15228086684,60,293263158864,bg,15740564945,A,bT,57042087264,bT,27798947364,46315789476,85043163396,y]]
@[reducible] def c10:List FQ.C:=[p [r,e,t,bs,c,j,w,b8,b,d,bb,J,bX,cn,ee,b6] [2,D,N,3508772850,bQ,14670183136,20,b3,98457719486,1542280914,bF,cJ,dl,U,b0,I],p [r,e,t,f,c,j,w,b8,b,bc,bb,J,bX,cn,dx,b6] [2,D,N,dR,4985618944,6249130216,20,dq,ca,d3,d3,4488070920,dl,U,b0,I],p [r,e,t,c,j,bt,w,b,d,bb,J,bX,cn,eg,eh,b6] [2,D,N,bQ,10459655076,800,20,99159473096,840527304,3231227062,11505615020,dl,U,2105263230,b0,I],p [r,e,t,f,c,w,b8,b,bc,cA,bP,bb,bX,cn,ei,b6] [30,4030120920,dv,13356141480,171866376388,300,154909486080,1497297691536,29835158388,112596436,131871489720,76669473300,36748172245,cY,1936368576,dt],p [r,e,t,f,c,w,b8,b,bc,bP,bb,J,bX,cn,ej,b6] [2,D,N,2740357366,7157541648,20,9824561740,ca,bF,4978940344,d1,1681053280,dl,U,b0,I],p [h,o,f,c,b2,fB,g,i,b,d,bu,bn,eO,d6,eP,fC] [10,bD,cj,115771925355,95070145440,36475442980,100,1403508811,479641230080,20358771848,bw,52441875470,bA,40717543480,bx,3],p [h,o,f,c,b2,l,B,g,i,b,d,bu,bn,V,bv,d6,b4] [6,z,ch,32987712692,cN,bm,bm,60,ba,bh,b9,b1,46055302618,bG,A,cg,y],p [h,o,f,c,l,B,g,i,b,bc,cl,V,bv,d6,co,bo,b4] [6,z,ch,5125979668,bm,bm,60,ba,cx,3431206828,cN,bG,A,cg,46055302618,di,y],p [h,o,f,c,l,B,g,i,b,bc,cl,V,bv,d6,d7,d8,b4] [6,z,ch,5125979668,bm,bm,60,ba,cx,3431206828,cN,bG,A,cg,-45786627890,D,y],p [h,o,f,c,b2,l,B,g,i,b,d,V,bv,d6,ek,el,b4] [6,z,ch,32987712692,cN,bm,bm,60,ba,bh,b9,bG,A,cg,45249278434,b1,y],p [h,f,c,b2,l,B,g,i,b,d,bu,dB,dC,fE,eQ,bk,b4] [6,31986100894,64713327448,cN,bm,bm,60,ba,bh,b9,b1,17395926894,14329687862,368418725,A,z,y],p [h,e,c,g,i,b,br,d,fG,em,W,d9,cp,cQ,bd,ff] [1,cc,9789476164,10,b0,47964123277,e4,2035876923,520,-2167802430,3033658513,bK,bU,bR,9507014544,3647543760],p [h,e,f,j,l,B,g,i,b,d,em,W,d9,cp,cQ,fH,e8] [1,cc,e4,5931582748,3859649323,3859649323,10,b0,dr,cZ,5551495696,3033658513,bK,bU,bR,bq,1789471285],p [h,e,f,l,B,g,i,b,br,d,em,W,d9,cp,cQ,bd,dD] [3,cy,7295087000,dn,dn,30,bj,cd,15862807378,ci,791679710,e6,bO,bI,bN,cI,18425797212],p [h,e,f,c,l,B,g,i,b,bp,W,d9,cp,cQ,ct,cv,fJ] [3,cy,7295087000,18425797212,bz,bz,30,bj,150000000600,bG,e6,bO,bI,bN,cI,b9,15862807378],p [h,e,o,f,c,l,B,g,i,b,d,W,cR,b6,cq,bd,eR] [6,b1,z,ch,e0,bm,bm,60,ba,bh,b9,18201951078,bG,A,y,cN,cg],p [h,o,f,c,g,b,d,bC,bo,x,bf,bd,cS,fK,fL,eS] [1,bK,e4,9789476684,10,dr,cZ,2899321149,-134337364,bU,bR,9507014544,2167802950,5551495696,1479741330,b0]]
@[reducible] def c11:List FQ.C:=[p [h,o,f,c,b5,l,B,g,i,b,d,M,bu,bn,fN,eO,da,eP] [10,bD,cj,bS,cf,bE,bE,100,b3,bM,bJ,bL,bw,dW,2247982211,bA,cg,bx],p [h,o,f,c,b5,l,B,g,i,b,d,M,bu,bn,V,bv,da,b4] [10,bD,cj,bS,cf,bE,bE,100,b3,bM,bJ,bL,bw,dW,d2,bA,cg,bx],p [h,o,f,c,b5,l,B,g,i,b,d,M,V,bv,da,co,bo,b4] [10,bD,cj,bS,cf,bE,bE,100,b3,bM,bJ,bL,d2,bA,cg,dW,eC,bx],p [h,o,f,c,b5,l,B,g,i,b,d,M,V,bv,da,d7,d8,b4] [30,dv,231578943780,89081127852,82770638172,ds,ds,300,dq,1457532999654,42467006346,12406206096,17842006653,cY,95176844268,eA,bw,dt],p [h,o,f,c,b5,l,B,g,i,b,d,M,V,bv,da,ek,el,b4] [10,bD,cj,bS,cf,bE,bE,100,b3,bM,bJ,bL,d2,bA,cg,dm,bw,bx],p [h,o,f,c,b2,g,b,dE,d,M,bu,dB,dC,en,eQ,bX,b4] [2,N,13935835110,29610526008,18733327324,20,96349298680,bg,3650701720,bg,D,5798642298,1222059378,10663509728,U,1900057863,I],p [h,o,f,c,g,b,dE,bc,cl,M,bu,dB,dC,en,fO,cr,b4] [2,N,13935835110,10877198684,20,ca,bg,11431923884,18733327324,bg,D,5798642298,1222059378,10663509728,1645305003,U,I],p [h,o,f,c,b2,g,b,dE,d,M,bu,dB,dC,en,cT,bv,b4] [2,N,13935835110,29610526008,18733327324,20,96349298680,bg,3650701720,bg,D,5798642298,1222059378,10663509728,1645305003,U,I],p [h,e,f,c,b2,l,B,g,i,b,d,bn,bp,bk,eU,db,fP,cq] [3,cy,dj,dO,cI,bz,bz,30,bj,cd,ci,22624639217,bG,bO,bI,bq,bq,bN],p [h,e,f,c,b2,l,B,g,i,b,d,bn,bp,dF,eW,db,fQ,cU] [3,cy,dj,dO,cI,bz,bz,30,bj,cd,ci,22624639217,bG,bO,bI,bq,bq,bN],p [h,e,f,c,b2,l,B,g,i,b,d,bp,W,dF,cp,db,eo,cU] [3,cy,dj,dO,cI,bz,bz,30,bj,cd,ci,bG,e6,bO,bI,bq,bq,bN],p [h,e,f,c,l,B,g,i,b,bp,W,d9,cp,db,cQ,ct,cv,eo] [3,cy,dj,2562989834,bz,bz,30,bj,150000000600,bG,e6,bO,bI,bq,bN,cI,b9,bq],p [h,e,f,j,b5,l,g,i,b,d,bn,cB,fR,q,bW,bk,fT,b4] [2,D,10543857910,564924280,1624385195,9789476684,20,bg,bB,bi,6970930048,4894738342,870002929,-6519123537,1363467696,N,U,I],p [h,e,o,f,b2,g,i,b,M,q,W,b6,cR,cq,dD,fU,fV] [6,b1,z,ch,48898578532,60,ba,cx,d3,21885265680,61972482438,A,-3251704425,y,107635438636,ds,30028774412],p [h,e,o,f,c,l,B,g,i,M,q,W,cR,b6,cq,eX,bd,ck] [18,2418072552,5382792018,138947366268,86124257076,30028774412,30028774412,180,2526315876,dk,-24430526196,5744800842,5259273931,764258580,4366060272,54459300608,26580637948,900000003600],p [h,e,o,c,g,i,b,d,q,W,cR,b6,cq,eX,bd,fW,fX] [2,D,N,cK,20,bg,bB,bi,bm,20657494146,eB,U,I,7295089600,dP,bm,15438596252],p [h,e,o,f,c,g,i,b,q,W,cR,b6,cq,ct,ep,cv,eR] [2,D,N,15438596252,cK,20,bg,ca,bm,20657494146,eB,U,I,dP,bm,d3,bE],p [h,e,f,c,b5,l,g,i,b,d,M,bn,cB,q,fY,bk,x,bf] [10,bw,54459295408,6960023432,4856526872,45467371704,100,b3,bM,bJ,bL,dm,bE,eE,d2,bD,bA,bx],p [h,e,o,f,j,l,B,g,i,b,bc,M,bn,q,eY,ec,cU,fZ] [6,b1,z,76009498040,58125320632,cK,cK,60,ba,cx,86124257076,e0,55501237770,-36851594424,6537772259,A,y,bS],p [h,e,o,f,c,l,B,g,i,b,bc,M,bn,q,eY,ec,cU,g1] [14,1880723096,4186616014,80479961040,58125320632,26309117648,26309117648,140,1964912348,700000002800,26580637948,cN,13252246866,-27861733024,5567248499,594423340,3395824656,cf],p [h,e,f,b2,g,cl,M,be,q,bY,W,cC,bk,cr,ck,dG,cD] [6,b1,dS,dN,60,e1,dY,dQ,e2,e5,cz,-11672757345,z,A,dU,ba,y],p [h,e,j,b2,g,b,d,bZ,q,W,cC,bk,cr,cE,cs,cD,g2] [10,bw,887569863964,474522440924,100,479641230170,20358771830,313014051900,313014046700,656364678530,-123330037495,bD,bA,195103516580,11791053012,bx,22178597204],p [h,e,b5,g,b,d,be,q,W,cC,bk,cr,cE,cs,cD,bd,e8] [18,2418072552,56156138104,180,863354214306,36645789294,10379653508,51898258180,116883755562,-22386692655,5382792018,764258580,64283856380,1263157938,4366060272,106842405412,36548726368],p [h,e,f,b5,g,b,d,q,W,cC,bk,cr,eZ,cD,g3,bd,dD] [2,D,23016491536,7860702008,20,bB,bi,-282806724,5501703578,eB,N,U,7577895284,I,bg,dP,cK],p [h,e,f,c,g,b,q,bY,W,cC,bk,cr,cs,cD,ct,ep,cv] [6,b1,ch,12704927840,60,cx,dL,28347721132,dp,dh,z,A,bj,y,-56348797264,6169123928,dk],p [h,e,f,c,g,b,d,be,q,W,cC,bk,cr,er,bd,cD,g4] [2,D,15346081432,bQ,20,bB,bi,5706550100,cJ,14673399586,bl,N,U,b0,21821046728,I,bF],p [h,e,j,b2,g,b,d,bZ,be,q,W,cC,bk,cr,cF,cG,cD] [6,b1,cL,cM,60,bh,b9,dZ,cO,cP,cz,-11672757345,z,A,ce,ba,y],p [h,e,o,f,b2,g,cl,M,be,q,bY,W,cT,dc,ck,dG,b4] [6,b1,z,dS,dN,60,e1,dY,dQ,e2,e5,cz,cb,A,dU,ba,y],p [h,e,o,f,j,b5,g,b,d,q,bY,W,cT,dc,cE,cs,b4] [6,b1,z,20905933076,18234013744,6535803912,60,bh,b9,dL,15642793292,dp,du,A,12704927840,bj,y],p [h,e,o,f,c,b5,g,b,d,be,q,W,cT,dc,er,bd,b4] [6,b1,z,44773507570,2741593734,3794210178,60,bh,b9,18384387026,47148424440,dp,du,A,bj,65463140184,y],p [h,e,o,j,b2,g,b,d,bZ,be,q,W,cT,dc,cF,cG,b4] [6,b1,z,cL,cM,60,bh,b9,dZ,cO,cP,cz,cb,A,ce,ba,y],p [h,e,o,f,j,g,b,d,bZ,be,q,W,cT,dc,cF,cG,b4] [6,b1,z,cM,cL,60,bh,b9,59167354320,cO,cP,cz,cb,A,ce,ba,y]]
@[reducible] def c12:List FQ.C:=[p [h,e,o,f,b2,g,cl,M,be,q,bY,W,bv,dd,ck,dG,b4] [6,b1,z,dS,dN,60,e1,dY,dQ,e2,e5,cz,A,cb,dU,ba,y],p [h,e,o,f,b5,g,b,bc,M,bZ,q,W,bv,dd,cE,cs,b4] [6,b1,z,5263139784,9127024364,60,cx,14724192324,13051572840,15642793292,dL,dp,A,du,28347721132,bj,y],p [h,e,o,f,c,b5,g,b,d,be,q,W,bv,dd,er,bd,b4] [6,b1,z,44773507570,2741593734,3794210178,60,bh,b9,18384387026,47148424440,dp,A,du,bj,65463140184,y],p [h,e,o,j,b2,g,b,d,bZ,be,q,W,bv,dd,cF,cG,b4] [6,b1,z,cL,cM,60,bh,b9,dZ,cO,cP,cz,A,cb,ce,ba,y],p [h,e,o,f,j,g,b,d,bZ,be,q,W,bv,dd,cF,cG,b4] [6,b1,z,cM,cL,60,bh,b9,59167354320,cO,cP,cz,A,cb,ce,ba,y],p [h,o,f,c,b5,l,g,i,b,d,M,cB,q,bC,bo,x,bf,g5] [10,bD,54459295408,6960023432,4856526872,45467371704,100,b3,bM,bJ,bL,bE,eE,-34458018022,eC,bA,bx,d2],p [h,f,c,b5,l,g,i,b,d,M,cB,q,bC,bo,x,bf,g6,bk] [10,54459295408,6960023432,4856526872,45467371704,100,b3,bM,bJ,bL,bE,eE,-34458018022,eC,bA,bx,d2,bD],p [h,o,f,b2,g,cl,M,be,q,bY,bC,bo,x,bf,cH,ck,dG] [6,z,dS,dN,60,e1,dY,dQ,e2,e5,60611368790,di,A,y,cb,dU,ba],p [h,o,f,g,b,d,q,bC,bo,x,bf,cH,eZ,cs,g8,bd,dD] [2,N,10102105160,20,bB,bi,7156316330,20111274958,-268674728,U,I,dl,5752807510,b0,11089298602,dP,13684216324],p [h,o,f,g,b,d,q,bC,bo,x,bf,cH,cE,cs,bd,cS,g9] [82,24521608082,583430745716,820,3933058087394,166941929006,204105704468,645955743154,-11015663848,3481622420,19889830128,26885691429,24775850308,17932985416,754799342300,787536492824,24357198508],p [h,o,f,c,b5,g,b,d,q,bC,bo,x,bf,cE,bd,cS,eS] [3,bO,9095420326,15305956000,9623250062,30,cd,ci,-2592013036,3513937375,eF,bI,bN,7031237026,21489806606,6503408850,bj],p [h,o,f,c,g,b,q,bY,bC,bo,x,bf,cH,cs,ct,ep,cv] [6,z,ch,12704927840,60,cx,dL,28347721132,38155227670,di,A,y,du,bj,-56348797264,6169123928,dk],p [h,o,f,g,b,d,q,bC,bo,x,bf,cH,bd,cS,f0,cE,ga] [8,2392352008,7017519712,80,383712984136,16287017464,8625269420,40445108032,-1074698912,339670480,1940471232,6038942857,48687683704,15642793292,24357198508,27368432648,561403528],p [h,o,f,c,g,b,d,be,q,bC,bo,x,bf,bd,cS,f0,gb] [3,bO,27361574375,16295258637,30,cd,ci,4217372923,8649750450,9127972655,eF,bI,bN,32731570092,14924461770,1897105089,210526323],p [h,o,f,c,g,b,d,be,q,bC,bo,x,bf,bd,cS,gc,gd] [3,bO,17606398682,12713942964,30,cd,ci,5551495696,16654487088,19800954839,eF,bI,bN,28521043632,6503408850,bj,b9],p [h,o,f,j,g,b,d,bZ,be,q,bC,bo,x,bf,cH,cF,cG] [6,z,cM,cL,60,bh,b9,59167354320,cO,cP,60611368790,di,A,y,cb,ce,ba],p [h,o,j,b2,g,b,d,bZ,be,q,bC,bo,x,bf,cH,cF,cG] [6,z,cL,cM,60,bh,b9,dZ,cO,cP,60611368790,di,A,y,cb,ce,ba],p [h,o,f,c,j,l,g,i,b,d,M,cB,q,d7,d8,x,bf,gf] [30,dv,163377886224,20880070296,14569580616,136402115112,300,dq,1479387370578,20612635422,26975786712,ds,-95176844268,eA,bw,cY,dt,17842006653],p [h,f,c,b5,l,g,i,b,d,M,cB,q,d7,d8,x,bf,gg,bk] [30,163377886224,20880070296,14569580616,136402115112,300,dq,1457532999654,42467006346,12406206096,ds,-95176844268,eA,bw,cY,dt,17842006653,dv],p [h,o,f,j,b5,g,b,dE,d,be,q,bY,d7,d8,x,bf,gi] [6,z,41189808544,22077797904,1483172160,60,bh,ba,b9,4283874920,12210557892,19779971292,24950217726,D,A,y,4935915009],p [h,o,f,c,l,g,i,b,d,M,be,cB,q,bY,ek,el,x,bf] [21,6279924021,129560101838,63116709774,45523861950,210,2947368522,0xf19f1d0111,12243407703,20340008760,9783227833,22761930975,-13752256236,22064893191,2930595031,2821084644,891635010,5093736984]]
@[reducible] def c13:List FQ.C:=[p [h,e,f,c,b5,l,B,g,i,b,d,M,bn,bp,bk,eU,cu,gj,cq] [10,bw,cj,bS,cf,cw,cw,100,b3,bM,bJ,bL,dm,dM,bD,bA,bq,bq,bx],p [h,e,f,c,b5,l,B,g,i,b,d,M,bn,bp,dF,eW,cu,gk,cU] [10,bw,cj,bS,cf,cw,cw,100,b3,bM,bJ,bL,dm,dM,bD,bA,bq,bq,bx],p [h,e,f,c,b5,l,B,g,i,b,d,M,bn,bp,dF,cp,cu,gl,cU] [10,bw,cj,bS,cf,cw,cw,100,b3,bM,bJ,bL,dm,dM,bD,bA,bq,bq,bx],p [h,e,f,c,l,B,g,i,b,br,d,M,bp,es,de,W,cp,cu,cQ] [1,cc,5351594754,4945756400,cX,cX,10,b0,49758387023,2367703372,241613177,1196176004,530671953,926272414,bK,641306505,bU,bK,bR],p [h,f,c,b2,l,B,g,i,b,d,bu,bp,gm,co,f1,dH,db,eo,f2] [3,dj,dO,cI,bz,bz,30,bj,cd,ci,cy,bG,bO,2240495421,bN,bI,7549274399,5196788972,382129290],p [h,f,c,l,B,g,i,b,br,d,bu,bp,es,co,f1,dH,gn,go,f2] [3,15024778836,17661538632,bz,bz,30,bj,cd,8133115542,ci,cy,bG,6965433256,2240495421,bN,bI,bO,y,382129290],p [h,e,o,f,j,l,B,g,i,b,d,gp,bn,q,cR,b6,cq,gq,gr] [6,b1,z,ch,21273726208,cK,cK,60,ba,bh,b9,e0,55501237770,-36851594424,6537772259,A,y,e0,bS]]
@[reducible] def c14:List FQ.C:=[p [h,f,c,b5,l,B,g,i,b,d,M,bu,bp,bk,de,co,f3,f4,cu,gs] [10,cj,bS,cf,cw,cw,100,b3,bM,bJ,bL,bw,dM,1183978701,1806461309,dW,bx,bA,6657639389,cY],p [h,f,c,b5,l,B,g,i,b,d,M,bu,bp,de,gu,co,f3,f4,cu,f5] [7,54035086882,19838413538,15998008544,7587310325,7587310325,70,982456174,342932582135,7067419265,4789147344,940361548,7852678291,1800964316,292343691,26014978537,1697912328,297211670,5196788972,1183978701],p [h,f,c,b2,l,B,g,i,b,bc,M,bu,bp,de,co,f6,dH,f5,gw,cu] [1,e4,2655149242,663698148,cX,cX,10,b0,50000000200,1045290806,1705681724,cc,700507193,bK,2452513531,bR,bU,1222399793,737281985,426420431],p [h,f,c,l,B,g,i,b,br,bc,M,bu,bp,es,de,co,f6,dH,gx,cu] [1,5606347614,4436250680,cX,cX,10,b0,50000000200,2112950512,1045290806,1705681724,cc,700507193,331849074,bK,2452513531,bR,bU,I,426420431]]
end _F559_4
private theorem _k60:FQ.allOk 1 _F559_4.c0=true:=by decide +kernel
private theorem _k61:FQ.allOk 2 _F559_4.c1=true:=by decide +kernel
private theorem _k62:FQ.allOk 3 _F559_4.c2=true:=by decide +kernel
private theorem _k63:FQ.allOk 5 _F559_4.c3=true:=by decide +kernel
private theorem _k64:FQ.allOk 6 _F559_4.c4=true:=by decide +kernel
private theorem _k65:FQ.allOk 7 _F559_4.c5=true:=by decide +kernel
private theorem _k66:FQ.allOk 8 _F559_4.c6=true:=by decide +kernel
private theorem _k67:FQ.allOk 9 _F559_4.c7=true:=by decide +kernel
private theorem _k68:FQ.allOk 15 _F559_4.c8=true:=by decide +kernel
private theorem _k69:FQ.allOk 16 _F559_4.c9=true:=by decide +kernel
private theorem _k70:FQ.allOk 16 _F559_4.c10=true:=by decide +kernel
private theorem _k71:FQ.allOk 17 _F559_4.c11=true:=by decide +kernel
private theorem _k72:FQ.allOk 17 _F559_4.c12=true:=by decide +kernel
private theorem _k73:FQ.allOk 18 _F559_4.c13=true:=by decide +kernel
private theorem _k74:FQ.allOk 19 _F559_4.c14=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem unitG128x132p2:MixRules62 .psi 128 ⟨9789476684,9789476684,-9507014544,2167802950,5551495696,-7719298246,-1479741330,0,134337364,120,140350882,50000000200,-3033658513,10,299044001,0,42458810⟩ 242558904:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F0:=h.pay.pole.1;have F3:=h.pay.pos;have F4:=h.q.he.1;have F5:=h.q.he.2;have F6:=h.q.hv.1;have F7:=h.q.hv.2;have F8:=h.q.hc;have F9:=h.q.hL;have G0:=h.q.hi;have G1:=h.q.hr;have G5:=h.limit;have G6:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,y8,t4⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·have mixZ:=rootZero73 (by decide) q3 mix (by decide)
   obtain ⟨q0,q6,q9,y3⟩:=mixZ
   exact FQ.g15 _k68 0 F8 G0 F6 h.b0 h.so G6 F3 F0 re ezr erz q3 q5 t4 y3
  ·have mixZ:=rootOne73 (by decide) q3 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨q0,q6⟩:=mixZ
   rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩
   ·exact FQ.g16 _k69 0 F8 F9 F6 F7 G6 re av ezr erz hz.hw q3 q5 q6 q1 q7
   ·exact FQ.g16 _k69 1 F8 F9 G0 G6 G5 F0 ut uv rb ez ezr q3 q5 q6 q7
   ·exact FQ.g16 _k69 2 F8 F9 F4 G0 F6 G1 G6 G5 F0 ut erz q3 q5 q6 y4
   ·rcases h.zero66 with q2|q2|q2|q2
    ·exact False.elim (FQ.f1 _k60 0 q1 q2)
    ·exact False.elim (FQ.f3 _k62 0 q7 q2)
    ·rcases h.zero67 with q4|q4|q4|⟨q4,o9⟩|q4|q4|q4
     ·exact False.elim (FQ.f1 _k60 0 q1 q4)
     ·exact False.elim (FQ.f3 _k62 0 q7 q4)
     ·exact FQ.g16 _k69 3 F8 F9 F4 G0 G1 G6 G5 F0 ut erz hz.hw q3 q5 q6 q4
     ·exact FQ.g16 _k69 4 F8 F9 G0 F6 G1 G6 G5 F0 ut erz q3 q5 q6 q2 o9
     ·exact FQ.g16 _k69 5 F8 F9 G0 F6 G1 G6 F0 ut erz q3 q5 q6 y4 q2 q4
     ·exact FQ.g16 _k69 6 F8 F9 G0 F6 G1 G6 G5 F0 ut erz q3 q5 q6 q2 q4
     ·exact FQ.g16 _k69 7 F8 F9 F4 G0 F6 G1 G6 G5 F0 ut erz q3 q5 q6 q4
    ·rcases h.zero67 with q4|q4|q4|⟨q4,o9⟩|q4|q4|q4
     ·exact False.elim (FQ.f1 _k60 0 q1 q4)
     ·exact False.elim (FQ.f3 _k62 0 q7 q4)
     ·exact FQ.g16 _k69 8 F8 F9 F4 G0 F6 G1 G6 F0 ut erz q3 q5 q6 q2 q4
     ·exact FQ.g16 _k69 9 F8 F9 F4 G0 F6 G6 F0 un ezr erz q3 q5 q6 q2 o9
     ·exact FQ.g16 _k69 10 F8 F9 F4 G0 F6 G6 F0 un ezr erz q3 q5 q6 y4 q4
     ·exact FQ.g16 _k69 11 F8 F9 F4 G0 F6 G6 F0 un ezr erz q3 q5 q6 q2 q4
     ·exact FQ.g16 _k69 12 F8 F9 F4 G0 F6 G1 G6 F0 ut erz q3 q5 q6 q2 q4
   ·exact FQ.g16 _k69 13 F8 F9 G0 F6 h.q.ha G6 F0 re ut erz q3 q5 q6 y6 y4
   ·rcases h.noGPay with q2|⟨q2,y1⟩|q2
    ·exact False.elim (FQ.f8 _k66 0 F4 F6 F7 h.b0 h.so az hz.hw q3 q2)
    ·exact False.elim (FQ.f1 _k60 0 q1 q2)
    ·rcases h.zero67 with q4|q4|q4|⟨q4,o9⟩|q4|q4|q4
     ·exact False.elim (FQ.f1 _k60 0 q1 q4)
     ·exact False.elim (FQ.f3 _k62 0 q7 q4)
     ·exact FQ.g16 _k69 14 F8 F9 F4 G0 F6 G1 G6 G5 F0 ut erz q3 q5 q6 q4
     ·exact FQ.g16 _k69 15 F8 F9 G0 F6 G6 G5 F0 un ezr erz hz.hw q3 q5 q6 o9
     ·exact FQ.g16 _k69 16 F8 F9 F4 G0 F6 G1 G6 F0 ut erz q3 q5 q6 y4 q4
     ·exact FQ.g16 _k69 17 F8 F9 G0 F6 G1 G6 G5 F0 re ut erz q3 q5 q6 q4
     ·exact FQ.g16 _k69 7 F8 F9 F4 G0 F6 G1 G6 G5 F0 ut erz q3 q5 q6 q4
   ·rcases h.zero67 with q2|q2|q2|⟨q2,y1⟩|q2|q2|q2
    ·exact False.elim (FQ.f1 _k60 0 q1 q2)
    ·exact False.elim (FQ.f3 _k62 0 q7 q2)
    ·exact FQ.g16 _k69 18 F8 F9 F4 G0 F6 G6 G5 F0 ut ezr erz q3 q5 q6 q2
    ·exact FQ.g16 _k69 15 F8 F9 G0 F6 G6 G5 F0 un ezr erz hz.hw q3 q5 q6 y1
    ·exact FQ.g16 _k69 19 F8 F9 F4 G0 F6 G6 F0 un ezr erz q3 q5 q6 y4 q2
    ·exact FQ.g16 _k69 20 F8 F9 G0 F6 G1 G6 G5 F0 ut ue erz q3 q5 q6 q2
    ·exact FQ.g16 _k69 7 F8 F9 F4 G0 F6 G1 G6 G5 F0 ut erz q3 q5 q6 q2
  ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩
   ·have mixZ:=pickZero73_2 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k69 21 F8 F9 F6 F7 G6 re ezr erz az hz.hw q3 q5 q0 q6 q7
   ·rcases h.vCases with q1|⟨q1,q7,y6,y4,w4,t5⟩
    ·have mixZ:=pickZero73_2 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,y1⟩
     ·exact FQ.g16 _k69 22 F8 F9 F5 G6 G5 F0 re ut rb ez q3 q5 q6 q1 y1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     have mixZ:=pickZero73_2 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,y1⟩
     ·exact FQ.g16 _k69 23 F8 F9 G0 G6 F0 rb q3 q5 q6 q1 q7 t5 ve vr y1
   ·have mixZ:=pickZero73_2 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k69 24 F8 F9 F4 G0 F6 G1 G6 G5 F0 ut erz q3 q5 y3 q7
   ·have mixZ:=pickZero73_2 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k69 25 F8 F9 F5 G0 F6 G6 G5 F0 un ezr erz q3 q5 y3 q7
   ·have mixZ:=pickZero73_2 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k69 26 F8 F9 G0 F6 h.q.ha G6 F0 re ut erz q3 q5 q9 y3 q7
   ·have mixZ:=pickZero73_2 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k69 27 F8 F9 F5 G0 G6 G5 F0 un rb ez ezr q3 q5 y3 q7
   ·have mixZ:=pickZero73_2 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k69 28 F8 F9 F5 G0 G6 G5 F0 un ez ezr erz q3 q5 y3 q7
  ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩
   ·have mixZ:=pickZero73_3 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k69 29 F8 F9 F6 F7 G6 re ezr erz az hz.hw q3 q5 q0 q6 q7
   ·rcases h.vCases with q1|⟨q1,q7,y6,y4,w4,t5⟩
    ·have mixZ:=pickZero73_3 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,y1⟩
     ·exact FQ.g16 _k69 30 F8 F9 F5 G6 G5 F0 re ut rb ez q3 q5 q6 q1 y1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     have mixZ:=pickZero73_3 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,y1⟩
     ·exact FQ.g16 _k69 31 F8 F9 G0 G6 F0 rb q3 q5 q6 q1 q7 t5 ve vr y1
   ·have mixZ:=pickZero73_3 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k70 0 F8 F9 F4 G0 F6 G6 G5 F0 ut ezr erz q3 q5 y3 q7
   ·have mixZ:=pickZero73_3 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k70 1 F8 F9 F5 G0 F6 G6 G5 F0 un ezr erz q3 q5 y3 q7
   ·have mixZ:=pickZero73_3 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k70 2 F8 F9 G0 F6 G1 G6 F0 ut ezr erz q3 q5 q9 y3 q7
   ·have mixZ:=pickZero73_3 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k70 3 F8 F9 F5 G0 G6 G5 F0 un rb ez ezr q3 q5 y3 q7
   ·have mixZ:=pickZero73_3 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q1,q7⟩
    ·exact FQ.g16 _k70 4 F8 F9 F5 G0 G6 G5 F0 un ez ezr erz q3 q5 y3 q7
  ·have mixZ:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q0,q6,q9⟩|⟨q0,q6,q9⟩|⟨q0,q6⟩
   ·exact FQ.g15 _k68 1 F8 F9 F5 G0 G6 F3 F0 ut ez kz kwz q3 q5 q9
   ·exact FQ.g15 _k68 2 F8 F9 F5 G0 F3 F0 ut ez kz kwz q3 q5 q6 q9
   ·exact FQ.g15 _k68 3 F8 F9 F5 G0 G6 F3 F0 ut ez kz kwz q5 q0 q6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F0:=h.pay.pole.1;have F2:=h.pay.floor;have F3:=h.pay.pos;have F5:=h.q.he.2;have F7:=h.q.hv.2;have F9:=h.q.hL;have G0:=h.q.hi;have G2:=h.q.ha;have G6:=h.cz;have G8:=h.b0;have G9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,y8⟩|⟨q3,q5,y8⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·obtain ⟨q1,q7⟩:=jointFarLeft73 mix q3
    exact FQ.g16 _k70 5 F9 F5 G0 F7 h.q.hK G6 F3 F0 ut cm hg q5 q0 q7 lf
   ·obtain ⟨q1,q7⟩:=jointFarLeft73 mix q3
    exact FQ.g17 _k71 0 F9 F5 G0 G2 G8 G9 G6 F3 F0 ut av cm hg q3 q5 q0 q7
  ·rcases hf with q0|q0
   ·rcases h.far1 hg more q3 with q1|q1
    ·obtain ⟨q2,y1,t0⟩:=jointFarOne73 mix q3 (by decide)
     exact FQ.g16 _k70 6 F9 F5 G0 F7 G8 G9 G6 F3 F0 ut cm hg q3 q5 q0 t0
    ·rcases h.bucket hg with q2|⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1⟩
     ·exact False.elim (FQ.f1 _k60 1 q1 q2)
     ·obtain ⟨q4,o9,t2⟩:=jointFarOne73 mix q3 (by decide)
      exact FQ.g16 _k70 7 F9 F5 G0 G8 G9 G6 F3 F0 un uv q3 q5 q0 q1 y1 t2
     ·obtain ⟨q4,o9,t2⟩:=jointFarOne73 mix q3 (by decide)
      exact FQ.g16 _k70 8 F9 F5 G0 G8 G9 G6 F3 F0 un uv q3 q5 q0 q2 y1 t2
     ·obtain ⟨q4,o9,t2⟩:=jointFarOne73 mix q3 (by decide)
      exact FQ.g16 _k70 9 F9 F5 G0 F7 G8 G9 G6 F3 F0 ut q3 q5 q0 q2 y1 t2
   ·rcases h.far1 hg more q3 with q1|q1
    ·obtain ⟨q2,y1,t0⟩:=jointFarOne73 mix q3 (by decide)
     exact FQ.g17 _k71 1 F9 F5 G0 G2 G8 G9 G6 F3 F0 ut av cm hg q3 q5 q0 t0
    ·rcases h.bucket hg with q2|⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1⟩
     ·exact False.elim (FQ.f1 _k60 1 q1 q2)
     ·obtain ⟨q4,o9,t2⟩:=jointFarOne73 mix q3 (by decide)
      exact FQ.g17 _k71 2 F9 F5 G0 G2 G8 G9 G6 F3 F0 ut av q3 q5 q0 q1 y1 t2
     ·obtain ⟨q4,o9,t2⟩:=jointFarOne73 mix q3 (by decide)
      exact FQ.g17 _k71 3 F9 F5 G0 G2 G8 G9 G6 F3 F0 ut av q3 q5 q0 q2 y1 t2
     ·obtain ⟨q4,o9,t2⟩:=jointFarOne73 mix q3 (by decide)
      exact FQ.g17 _k71 4 F9 F5 G0 G2 G8 G9 G6 F3 F0 ut av q3 q5 q0 q2 y1 t2
  ·rcases id hp with q0|⟨q0,q6⟩|q0
   ·exact False.elim (FQ.f3 _k62 1 q3 q0)
   ·rcases jointFarTwo73 mix q3 hp (by decide) with ⟨q1,q7,y6⟩|⟨q1,q7⟩
    ·exact FQ.g16 _k70 10 F5 G0 F7 G8 G9 G6 F3 F0 ut cm gr her q3 y8 q6 y6
    ·exact False.elim (FQ.f3 _k62 2 q0 q1)
   ·rcases jointFarTwo73 mix q3 hp (by decide) with ⟨q1,q7,y6⟩|⟨q1,q7⟩
    ·exact False.elim (FQ.f3 _k62 3 q0 q1)
    ·exact FQ.g17 _k71 5 F9 F5 G0 F7 G6 F0 F2 ut av cm gr her hw y8 q0 q7
  ·obtain ⟨q0,q6⟩:=jointFarRest73 mix q3 (by decide) (by decide)
   exact FQ.g17 _k71 6 F9 F5 G0 G6 F0 F2 un uv av cm gr her hw q3 y8 q6
  ·obtain ⟨q0,q6⟩:=jointFarRest73 mix q3 (by decide) (by decide)
   exact FQ.g17 _k71 7 F9 F5 G0 F7 G6 F0 F2 ut av cm gr her hw q3 q5 q6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F0:=h.pay.pole.1;have F3:=h.pay.pos;have F5:=h.q.he.2;have F7:=h.q.hv.2;have F8:=h.q.hc;have G0:=h.q.hi;have G2:=h.q.ha;have G6:=h.cz;have G8:=h.b0;have G9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q8|q8
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) q8 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q0|q0
    ·have q1:=q0
     obtain ⟨q2,y1⟩:=mixCell
     exact FQ.g18 _k73 0 F8 F5 G0 G2 G8 G9 G6 F3 F0 ut av hg hs hL wax1 q0 q2 y1
    ·rcases nearDiv53 nuq with q1|⟨q1,q7⟩
     ·have q2:=q0
      obtain ⟨q4,o9⟩:=mixCell
      exact FQ.g17 _k71 8 F8 F5 G0 F7 G8 G9 G6 F3 F0 ut hg hs hL wax1 q0 q4 o9
     ·have q2:=q0
      obtain ⟨q4,o9⟩:=mixCell
      exact False.elim (FQ.f2 _k61 0 hg q7 q4)
   ·rcases nu with q0|q0
    ·have q1:=q0
     obtain ⟨q2,y1,t0,t3⟩:=mixCell
     exact FQ.g18 _k73 1 F8 F5 G0 G2 G8 G9 G6 F3 F0 ut av hg hs wax1 wax3 q0 q2 t3
    ·rcases nearDiv53 nuq with q1|⟨q1,q7⟩
     ·have q2:=q0
      obtain ⟨q4,o9,t2,t8⟩:=mixCell
      exact FQ.g17 _k71 9 F8 F5 G0 F7 G8 G9 G6 F3 F0 ut hg hs wax1 wax3 q0 q4 t8
     ·have q2:=q0
      obtain ⟨q4,o9,t2,t8⟩:=mixCell
      exact False.elim (FQ.f2 _k61 1 hg q7 q4)
   ·rcases nu with q0|q0
    ·have q1:=q0
     obtain ⟨q2,y1,t0,t3⟩:=mixCell
     exact FQ.g18 _k73 2 F8 F5 G0 G2 G8 G9 G6 F3 F0 ut av hg hs wax1 wax3 q0 q2 t3
    ·rcases nearDiv53 nuq with q1|⟨q1,q7⟩
     ·have q2:=q0
      obtain ⟨q4,o9,t2,t8⟩:=mixCell
      exact FQ.g17 _k71 10 F8 F5 G0 F7 G8 G9 G6 F3 F0 ut hs q8 wax1 wax3 q0 q1 t8
     ·have q2:=q0
      obtain ⟨q4,o9,t2,t8⟩:=mixCell
      exact False.elim (FQ.f2 _k61 2 hg q7 q4)
   ·rcases nu with q0|q0
    ·have q1:=q0
     obtain ⟨q2,y1,t0⟩:=mixCell
     exact FQ.g18 _k73 3 F8 F5 G0 G8 G9 G6 F3 F0 re ut av hs rv lmu q8 wax2 q0 t0
    ·have q1:=q0
     obtain ⟨q2,y1,t0⟩:=mixCell
     rcases h.vCases with q4|⟨q4,o9,t2,t8,x3,m3⟩
     ·rcases step53 w (0) with y0|y0
      ·exact FQ.g16 _k70 11 F8 G0 G6 F3 F0 re ut uk hk q8 wax0 wax2 t0 q4 y0
      ·rcases step53 i (0) with y5|y5
       ·exact FQ.g16 _k70 12 F8 F5 h.q.hv.1 G8 G9 G6 F3 F0 ut hk q8 wax0 wax2 t0 y0 y5
       ·exact FQ.g16 _k70 13 F8 F5 G8 G9 G6 F3 F0 re ut hk q8 wax0 wax2 t0 q4 y5
     ·have vr:=hv q4
      rcases nearDiv53 nuq with y0|⟨y0,t9⟩
      ·exact FQ.g17 _k71 11 F8 F5 G0 G8 G9 G6 F3 F0 hs q8 wax0 wax2 q0 t0 q4 m3 y0
      ·rcases splitGap53 h.q.hp (by decide) (0) with y5|y5
       ·exact False.elim (FQ.f2 _k61 3 F5 vr y5)
       ·exact FQ.g16 _k70 14 F8 F5 G0 G8 G9 G6 F3 F0 hs q8 wax0 wax2 t0 q4 m3 y5
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q1|q1
    ·exact FQ.g19 _k74 0 F5 G0 G2 G8 G9 G6 F3 F0 ut av cm hs hL lmu2 q8 y2 y q0 q1
    ·exact FQ.g19 _k74 1 F5 G0 G2 G8 G9 G6 F3 F0 ut av cm hs lmu2 lmu q8 y2 y q0 q1
   ·rcases nearDiv53 nuq2 with q1|⟨q1,q7⟩
    ·rcases nu with q2|q2
     ·exact FQ.g19 _k74 2 F5 G0 F7 G8 G9 G6 F3 F0 un av cm hs lmu q8 y2 y q0 q1 q2
     ·exact FQ.g18 _k73 4 F5 G0 F7 G8 G9 G6 F3 F0 ut cm hs lmu2 q8 y2 y q0 q1 q2
    ·rcases nu with q2|q2
     ·exact FQ.g19 _k74 3 F5 G0 G8 G9 G6 F3 F0 re un av cm hs rv lmu q8 y2 y q7 q2
     ·exact FQ.g18 _k73 5 F5 G0 G8 G9 G6 F3 F0 re ut cm hs rv q8 y2 y q1 q7 q2
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F0:=h.pay.pole.1;have F3:=h.pay.pos;have F5:=h.q.he.2;have F6:=h.q.hv.1;have F7:=h.q.hv.2;have F8:=h.q.hc;have F9:=h.q.hL;have G0:=h.q.hi;have G2:=h.q.ha;have G6:=h.cz;have G8:=h.b0;have G9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,y9⟩|⟨q8,y9⟩|⟨q8,y9⟩
  ·have paired:=mainBands73 (by decide) (one q8) (mainY q8) (mainY q8)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact False.elim (FQ.f8 _k66 1 F6 F7 G2 G8 G9 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k66 2 F6 F7 G2 G8 G9 hg hw high.eq wax0)
   ·obtain ⟨q0,q6,q9⟩:=mixCell
    exact FQ.g17 _k71 12 F8 F5 F6 G2 G8 G6 F3 F0 ut hg la hw high.eq wax0 wax1 wax2 q9
   ·obtain ⟨q0,q6⟩:=mixCell
    rcases step53 r (115) with q1|q1
    ·rcases step53 i (0) with q2|q2
     ·exact False.elim (FQ.f8 _k66 3 F6 G2 G8 G9 hg high.eq wax0 q1 q2)
     ·rcases step53 r (114) with q4|q4
      ·exact False.elim (FQ.f8 _k66 4 F6 F7 G2 G8 G9 hg high.eq wax0 q4)
      ·rcases step53 a (0) with y0|y0
       ·exact FQ.g17 _k71 13 F8 F9 F5 F7 G6 F3 F0 av high.eq q8 wax1 q0 q6 q2 q4 y0
       ·exact False.elim (FQ.f8 _k66 5 F6 F7 G8 G9 hg high.eq wax0 q1 y0)
    ·rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
     ·rcases h.highCash64 high with ⟨q4,o9⟩|q4|⟨q4,o9,t2,t8⟩|⟨q4,o9,t2,t8⟩
      ·exact FQ.g17 _k71 14 F8 F9 F5 G0 G8 G9 G6 F3 av high.eq q8 wax0 wax1 q6 q1 q2 q4
      ·rcases splitGap53 h.q.hp (by decide) (57) with y0|y0
       ·exact False.elim (FQ.f2 _k61 4 F5 q1 y0)
       ·exact FQ.g17 _k71 15 F8 F9 G0 G6 F3 F0 ut high.eq q8 wax0 wax1 q6 q1 q2 q4 y0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y0|y0
       ·exact False.elim (FQ.f2 _k61 5 ay o9 y0)
       ·rcases step53 r (116) with y5|y5
        ·exact FQ.g18 _k73 6 F8 F9 F5 F6 G8 G9 G6 F3 F0 ut ya hg high.eq wax0 wax1 q6 y0 y5
        ·exact FQ.g16 _k70 15 F8 F9 F5 G0 G8 G9 G6 F3 F0 ut q8 wax0 wax1 q6 q2 y5
      ·exact False.elim (FQ.f9 _k67 0 F5 F6 F7 G8 G9 hg hw high.eq wax0 t2)
     ·rcases step53 r (116) with q4|q4
      ·exact False.elim (FQ.f5 _k63 0 hg high.eq wax0 y1 t3 q4)
      ·exact FQ.g17 _k71 16 F8 F9 F5 G0 G6 F3 F0 high.eq q8 wax0 wax1 q6 q2 y1 w1 q4
   ·obtain ⟨q0,q6,q9,y3⟩:=mixCell
    exact FQ.g17 _k71 17 F8 F5 G0 G2 G8 G6 F3 F0 ut av hg la high.eq wax0 wax1 wax3 y3
   ·obtain ⟨q0,q6,q9⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (44) with q1|q1
    ·exact FQ.g17 _k71 18 F8 F9 F5 F6 G8 G9 G6 F3 F0 un av hg high.eq wax0 wax2 q9 q1
    ·exact FQ.g17 _k71 19 F8 F9 F5 G0 G8 G9 G6 F3 F0 un av hg high.eq wax0 wax2 q9 q1
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3,w0⟩|⟨q0,q6,q9,y3,w0⟩
    ·obtain ⟨q1,q7,y6,_⟩:=mixCell
     exact FQ.g17 _k71 20 F8 F5 F7 G6 uv av lm high.eq high.w2 q8 wax0 wax1 wax2 q0 q6 y6
    ·obtain ⟨q1,q7,y6,_⟩:=mixCell
     rcases step53 p (373) with q2|q2
     ·exact FQ.g17 _k71 21 F8 F6 F7 G6 F0 ut ie high.eq q8 wax0 wax1 wax2 q9 y3 y6 q2
     ·rcases h.vCases with q4|⟨q4,o9,t2,t8,x3,m3⟩
      ·rcases step53 i (0) with y0|y0
       ·exact FQ.g17 _k71 22 F8 G2 G6 F0 ut lm high.eq q8 wax0 wax1 wax2 q9 y3 y6 q4 y0
       ·exact FQ.g17 _k71 23 F8 F5 G2 G6 F0 ut high.eq q8 wax0 wax1 wax2 q6 y6 q2 q4 y0
      ·exact FQ.g17 _k71 24 F8 F5 G0 G6 F0 high.eq high.w2 q8 wax0 wax1 wax2 y3 y6 q4 o9 m3
    ·rcases h.vCases with q1|⟨q1,q7,y6,y4,w4,t5⟩
     ·obtain ⟨q2,y1,t0,_⟩:=mixCell
      rcases step53 r (85) with q4|q4
      ·exact False.elim (FQ.f6 _k64 0 F5 G2 hg lm q6 q1 q4)
      ·exact FQ.g17 _k71 25 F8 F5 G0 G6 F0 ut lm high.eq q8 wax0 wax1 wax2 y3 q1 t0 q4
     ·exact False.elim (FQ.f6 _k64 1 F5 G0 high.w2 q9 q1 q7)
    ·obtain ⟨q1,q7,y6,_⟩:=mixCell
     exact FQ.g17 _k71 26 F8 F6 F7 G6 F0 ut ie lm high.eq q8 wax0 wax1 wax2 q6 y3 y6
    ·obtain ⟨q1,q7,y6,_⟩:=mixCell
     exact FQ.g17 _k71 26 F8 F6 F7 G6 F0 ut ie lm high.eq q8 wax0 wax1 wax2 q6 y3 y6
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3,w0⟩|⟨q0,q6,q9,y3,w0⟩
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k71 27 F8 F9 F5 F7 G6 uv av lm high.eq high.w2 q8 wax0 y7 q0 q6 q7
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k71 28 F8 F9 F5 F6 G2 G6 F0 ut high.eq high.w2 q8 wax0 y7 q9 y3 q7
     ·rcases h.vCases with q1|⟨q1,q7,y6,y4,w4,t5⟩
      ·obtain ⟨q2,y1⟩:=mixCell
       exact FQ.g17 _k71 29 F8 F9 F5 G0 G2 G6 F0 ut lm high.eq q8 wax0 y7 y3 q1 y1
      ·exact False.elim (FQ.f6 _k64 1 F5 G0 high.w2 q9 q1 q7)
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k71 30 F8 F9 F6 F7 G6 F0 ut ie lm high.eq q8 wax0 y7 q6 y3 q7
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k71 31 F8 F9 F5 F6 G6 F0 ut ie lm high.eq q8 wax0 y7 q6 y3 q7
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3⟩|⟨q0,q6,q9,y3,w0⟩|⟨q0,q6,q9,y3,w0⟩
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k72 0 F8 F9 F5 F7 G6 uv av lm high.eq high.w2 q8 wax1 ge8 q0 q6 q7
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k72 1 F8 F9 F5 G2 G6 F0 un av ie high.eq q8 wax1 ge8 q9 y3 q7
     ·rcases h.vCases with q1|⟨q1,q7,y6,y4,w4,t5⟩
      ·obtain ⟨q2,y1⟩:=mixCell
       exact FQ.g17 _k72 2 F8 F9 F5 G0 G2 G6 F0 ut lm high.eq q8 wax1 ge8 y3 q1 y1
      ·exact False.elim (FQ.f6 _k64 1 F5 G0 high.w2 q9 q1 q7)
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k72 3 F8 F9 F6 F7 G6 F0 ut ie lm high.eq q8 wax1 ge8 q6 y3 q7
     ·obtain ⟨q1,q7⟩:=mixCell
      exact FQ.g17 _k72 4 F8 F9 F5 F6 G6 F0 ut ie lm high.eq q8 wax1 ge8 q6 y3 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q8 with q0|⟨q0,q6⟩|q0
   ·exact FQ.g17 _k72 5 F9 F5 G0 G2 G8 G6 F3 F0 ut av la high.eq q8 y9 y y2 q0
   ·exact FQ.g17 _k72 6 F5 G0 G2 G8 G6 F3 F0 ut av la high.eq q8 y9 y y2 q0 q6
   ·rcases h.mains60 high with ⟨q1,q7⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4⟩|⟨q1,q7,y6,y4,w4⟩|⟨q1,q7,y6,y4,w4⟩
    ·exact FQ.g17 _k72 7 F9 F5 F7 G6 uv av lm high.eq high.w2 q8 y9 y y2 q0 q1 q7
    ·rcases splitGap53 h.q.hp (by decide) (84) with q2|q2
     ·exact False.elim (FQ.f6 _k64 2 F5 F6 F7 G2 lm q8 q2)
     ·rcases h.vCases with q4|⟨q4,o9,t2,t8,x3,m3⟩
      ·rcases step53 k (181) with y0|y0
       ·rcases step53 i (0) with y5|y5
        ·exact False.elim (FQ.f7 _k65 0 G2 lm high.eq q8 q0 q7 y0 y5)
        ·exact FQ.g17 _k72 8 F9 F5 G6 F0 ut high.eq q8 y9 y y2 q0 q7 y4 q2 q4 y5
       ·rcases step53 p (194) with y5|y5
        ·exact FQ.g17 _k72 9 F9 F5 G6 F0 ut high.eq q8 y9 y y2 q0 y6 y4 q4 y0 y5
        ·exact FQ.g17 _k72 10 F9 F5 G0 G2 G6 F0 ut high.eq q8 y9 y y2 y6 q4 y0 y5
      ·exact FQ.g17 _k72 11 F9 F5 G0 G6 F0 high.eq high.w2 q8 y9 y y2 q0 y4 q4 o9 m3
    ·rcases h.vCases with q2|⟨q2,y1,t0,t3,w3,w1⟩
     ·rcases step53 k (181) with q4|q4
      ·exact False.elim (FQ.f8 _k66 6 F5 lm high.eq q8 q0 q7 q2 q4)
      ·rcases step53 p (192) with y0|y0
       ·rcases step53 w (341) with y5|y5
        ·exact False.elim (FQ.f9 _k67 1 F5 high.eq q8 q0 y6 y4 q2 q4 y0 y5)
        ·rcases h.highCash64 high with ⟨t1,m9⟩|t1|⟨t1,m9,k3,k0⟩|⟨t1,m9,k3,k0⟩
         ·exact False.elim (FQ.f1 _k60 0 q1 t1)
         ·exact False.elim (FQ.f7 _k65 1 F5 lm high.eq q8 q7 q2 y5 t1)
         ·exact FQ.g17 _k72 12 F9 F5 G6 F0 ut high.eq q8 y9 y y2 q0 q2 q4 m9 k3 k0
         ·exact FQ.g17 _k72 13 F9 F5 G0 G6 F0 ut lm high.eq q8 y9 y y2 q2 q4 m9 k0
       ·rcases step53 r (170) with y5|y5
        ·exact False.elim (FQ.f7 _k65 2 F5 G2 lm high.eq high.w2 q8 q7 y5)
        ·rcases step53 w (341) with t1|t1
         ·rcases step53 p (194) with t7|t7
          ·exact False.elim (FQ.f9 _k67 2 F5 high.eq q8 q0 y6 y4 q2 q4 t1 t7)
          ·exact FQ.g16 _k70 16 F9 F5 G0 G6 F0 ut q8 y9 y y2 q2 q4 y5 t1 t7
         ·exact FQ.g17 _k72 14 F9 F5 G0 G6 F0 ut lm high.eq q8 y9 y y2 q2 q4 y0 t1
     ·exact False.elim (FQ.f6 _k64 1 F5 G0 high.w2 y6 q2 y1)
    ·exact FQ.g17 _k72 15 F9 F5 F6 G6 F0 ut ie lm high.eq q8 y9 y y2 q0 q7 y4
    ·exact FQ.g17 _k72 16 F9 F6 F7 G6 F0 ut ie lm high.eq q8 y9 y y2 q0 q7 y4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q8 with q0|⟨q0,q6,q9⟩|q0
   ·exact FQ.g17 _k72 17 F9 F5 G0 F6 G8 G6 F3 F0 ut av la high.eq q8 y9 y y2 q0
   ·exact FQ.g17 _k72 18 F5 G0 G2 G8 G6 F3 F0 ut av la high.eq q8 y9 y y2 q0 q6
   ·exact FQ.g17 _k72 19 F9 F5 F6 G2 G6 F0 h.pay.floor ut lm high.eq high.w2 q8 y9 y y2 q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k72 20 F9 F5 G0 G8 G6 F3 F0 ut av lm la high.eq high.w2 q8 y9 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

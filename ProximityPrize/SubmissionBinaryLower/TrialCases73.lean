import ProximityPrize.SubmissionBinaryLower.Narrow73
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F959_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def qu:=m 4 (a (s v3 v4) v7)
def qv:=m 4 (a (s v0 v1) v2)
def qw:=m 2 (k 32)
def qx:=m 3 (k 32)
def qy:=a (a (a (a (a (a (a (m 2495732048 (s v0 v1)) (m 2495732048 v1)) (m (-6722017600) v2)) (m 1800908220 v3)) (m 1560100580 (s v4 v5))) (m (-3361008800) v6)) (m (-694823828) (s v7 v5))) (m 157869042 v8)
def qz:=a (a (a (a (a (a (a (m 2289481344 (s v0 v1)) (m 2289481344 v1)) (m (-6292660160) v2)) (m 1451261700 v3)) (m 1695068380 (s v4 v5))) (m (-3146330080) v6)) (m (-838219644) (s v7 v5))) (m 56720072 v8)
def qA:=m (-2) (k 32)
def qB:=a (a (a (a (a (a (a (m 256862656 (s v0 v1)) (m 256862656 v1)) (m (-610997440) v2)) (m 164655944 v3)) (m 140842776 (s v4 v5))) (m (-305498720) v6)) (m (-92206712) (s v7 v5))) (m 12922858 v8)
def qC:=m (-3) (k 32)
def qD:=s v4 v6
def qE:=s (m 4 v1) (m 3 v0)
def qF:=m (-4) (k 32)
def qG:=s (m 4 v10) (m 2 (a v4 v0))
def qH:=m 4 (k 32)
def qI:=n (k 32)
def qJ:=m 5 (k 32)
def qK:=m (-6) (k 32)
def qL:=m 2 v10
def qM:=m 15 (k 32)
def qN:=s v0 v1
def qO:=m 4 (a (s v3 v5) v4)
def qP:=m (-12) (k 32)
def qQ:=m 4 (s (s (a v15 qL) v7) v4)
def qR:=m 4 (s (s (a v16 qL) v7) v4)
def qS:=m 0 (k 32)
def qT:=m 2 (k 14)
def qU:=m 4 (a (s v2 v3) v4)
def qV:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def qW:=m 4 (s (s (a v15 (m 2 v9)) v7) v4)
def qX:=m 4 (s (s (a v16 (m 2 v9)) v7) v4)
def iW:=E v0 (k 32)
def iX:=L qw v0
def ht:=L (k 2) v0
def hy:=L v0 z0
def oq:=T v0 z0
def gW:=L qH v0
def iQ:=T v0 qH
def q7:=L (s v0 (m 2 v1)) (m 4 z0)
def iU:=L v1 z0
def qn:=L qN (m 2 (k 16))
def e8:=L v1 z1
def j3:=L (a (k 33) z1) v0
def jb:=L qN (m 2 z0)
def jj:=L qN (m 2 (k 15))
def js:=L (a (k 31) z1) v0
def hr:=L v0 v1
def hs:=L v1 (k 36)
def jU:=E v0 qw
def i9:=E v0 qx
def eW:=E (a qN v2) z0
def e9:=E qv (k 32)
def fl:=L qw qv
def eX:=E qv qI
def fm:=L qv qA
def dL:=E qv qw
def g2:=L qx qv
def gy:=L qv qI
def fo:=L qv z0
def hu:=L qv (k 32)
def hv:=L qJ qv
def em:=L (m 7 (k 32)) qv
def f1:=E qv qS
def f2:=E qv (m 1 (k 32))
def eE:=E qv qx
def eH:=E qv qH
def eI:=E qv qJ
def eK:=E qv (m 6 (k 32))
def f5:=L (m 8 (k 32)) qv
def eM:=L (a z0 z1) v0
def ix:=L v2 z1
def os:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def ot:=L qv qC
def ou:=E qv qA
def ov:=L z0 qv
def ow:=L v0 (k 16)
def oy:=L (k 4) (s (m 2 v0) v2)
def oG:=L (a (k 36) z1) v1
def hQ:=L (k 4) (s (m 2 v0) v1)
def oL:=L (a (m 2 v2) v3) (a v1 v4)
def ga:=E v3 z1
def iN:=E (m 4 (a (s v0 v4) v1)) qw
def fH:=L (k 32) v2
def oT:=L v4 (k 33)
def gX:=E v1 (s (a (m 2 v2) v3) v4)
def oU:=L (a v4 z1) v1
def oV:=L (k 32) v0
def oW:=E v1 (s (a (m 2 v0) v2) v3)
def oX:=L (a (k 20) z1) v4
def d5:=L z0 v2
def oY:=L v3 (k 22)
def oZ:=E (m 4 (a (s v4 v3) v1)) qJ
def hU:=E v0 (s (a (m 2 v1) v2) v3)
def q0:=L z0 (s (a (s (m 2 v3) v0) v4) v2)
def q1:=L (m 2 (a (k 20) z1)) (s v3 v4)
def q2:=L v3 (k 42)
def q3:=E v1 qw
def q4:=E (m 4 (a (s v0 v2) v1)) (k 32)
def q5:=L v2 (k 36)
def q6:=L (a (m 2 v4) v3) (a v1 v2)
def iR:=L (k 32) v4
def q8:=L v0 (a v1 v2)
def q9:=L (s v3 v4) (m 2 (k 4))
def qa:=E v4 z0
def hV:=E v0 z1
def qb:=L (m 4 (a (s v1 v3) v2)) qI
def iS:=E v1 z1
def qc:=E v2 (s (a (m 2 v0) v1) v3)
def iT:=L v3 (k 68)
def qd:=L (k 4) (s (m 2 v4) v2)
def qe:=L (m 4 (a (s v4 v3) v2)) qM
def qf:=L qN (m 2 (k 3))
def qg:=L z0 (a (a v3 v4) v5)
def qh:=L (a (a v1 v5) v2) z1
def qi:=L (m 4 (a (s v3 v0) v4)) qI
def i:=L z0 v0
def qj:=L z0 (a (a v1 v2) v3)
def qk:=L (a (a v4 v3) v0) z1
def ql:=L (s v5 v4) (m 2 (k 3))
def qm:=L (m 4 (a (s v1 v5) v2)) qI
def b:=L z0 v1
def iV:=L (a qE v2) (s (m 2 v3) v4)
def qo:=L v3 (k 17)
def qp:=L (a (k 28) z1) v5
def qq:=E qO qx
def gc:=L (a v0 v1) z1
def qr:=L v2 (k 16)
def gd:=L z0 v3
def f9:=L (a (k 28) z1) v4
def qs:=L (a qE v3) (s (m 2 v2) v5)
def qt:=E (m 4 (a (s v2 v4) v5)) qx
def dB:=E v2 z1
def iY:=L (k 4) (s (m 2 v4) v0)
def iZ:=L (s v3 v5) qT
def j0:=L (k 32) v1
def g1:=L v5 z1
def j1:=E (m 4 (a (s v4 v3) v0)) qx
def i1:=L qN (m 2 (k 11))
def hq:=E v2 (s (a (m 2 v3) v4) v0)
def j2:=L (k 3) v4
def i2:=L (k 32) v3
def j4:=L (a (k 20) z1) v5
def j5:=E (m 4 (a (s v5 v0) v2)) qJ
def j6:=E v3 (s (a (m 2 v4) v2) v0)
def j7:=L (k 4) (s (m 2 v5) v3)
def j8:=E (m 4 (a (s v5 v0) v3)) qJ
def i3:=L v0 z1
def i4:=L (a v1 v2) z1
def j9:=L (s v4 v0) (m 2 (k 20))
def i5:=E v5 qw
def ja:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v1)) v0)
def jc:=L (s (a (a (s (m 2 v0) v1) z1) v2) v3) (s (a (m 3 v2) v4) (m 2 v5))
def jd:=L v1 (s (a (m 2 v0) v5) (m 4 v4))
def gw:=E v4 z1
def l:=L z0 v5
def je:=L (s (a (a (s (m 2 v1) v2) z1) v3) v4) z0
def jf:=L (a v5 v0) v3
def jg:=L v2 (s (a (m 2 v1) v5) (m 4 v0))
def i6:=L (a v0 v1) v2
def jh:=L (s (a (a (s (m 2 v3) v4) z1) v2) v5) z0
def ji:=L v4 (s (a (m 2 v3) v0) (m 4 v1))
def jk:=E v5 z1
def jl:=L (s v3 v0) (m 2 (k 31))
def ej:=L z0 v4
def jm:=G (m 2 (s (m 3 v3) (m 2 v5))) (a (m 3 (s v4 v1)) v0)
def jn:=E v5 qx
def gx:=L v3 z0
def jo:=L (a (k 34) z1) v1
def jp:=L (a (s (m 4 v4) (m 3 v3)) v5) (s (m 2 v0) v2)
def jq:=L v0 (k 14)
def jr:=E qU (k 32)
def jt:=L v2 (k 13)
def ju:=L (a qE v5) (s (m 2 v2) v4)
def jv:=L (a (k 34) z1) v3
def jw:=L qN (m 2 (k 22))
def jx:=E v3 qw
def jy:=L (k 4) (s (m 2 v5) v2)
def jz:=E (m 4 (a (s v5 v0) v2)) (m 10 (k 32))
def jA:=L v3 (k 61)
def jB:=L (a (k 66) z1) v4
def jC:=L (a qE v2) (s (m 2 v3) v5)
def jD:=L (m 32 (a (k 14) z1)) (m 4 (a (s v3 v4) v5))
def fj:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def jE:=L (a v1 v0) v5
def jF:=L (m 2 (a (k 15) z1)) (s v6 v5)
def jG:=L (a v6 z1) v4
def fk:=L (a v1 v0) z1
def jH:=E (m 4 (a (s v3 v6) v4)) qw
def jI:=L v2 (s (a (m 2 v3) v4) (m 4 v0))
def jJ:=L (a v4 v0) z1
def jK:=L (s v3 v1) (m 2 (k 21))
def jL:=E v2 (s (a (m 2 v5) v6) v3)
def jM:=E v6 z1
def jN:=L qN qw
def jO:=L (a v2 v3) z1
def jP:=E v5 (s (a (m 2 v6) v4) v0)
def i7:=E v6 qx
def jQ:=L v5 (s (a (m 2 v0) v2) (m 4 v3))
def jR:=L (a (k 8) z1) v5
def jS:=L (a (a v6 v1) v0) z1
def jT:=L (a z0 z1) v6
def jV:=E qO qI
def jW:=L z0 (s (a (s (m 2 v0) v1) v2) v3)
def jX:=L (a v4 v5) z1
def jY:=E v1 (s (a (m 2 v6) v3) v0)
def jZ:=L v0 (k 42)
def l0:=E v6 qw
def l1:=G (m 2 (s (m 3 v0) (m 2 v6))) (a (m 3 (s v3 v4)) v2)
def l2:=L (a v0 z1) v1
def l3:=E v1 (s (a (m 2 v2) v3) v0)
def i8:=L (a v5 v6) z1
def dG:=L z0 v6
def l4:=L (a (s (m 4 v6) (m 3 v5)) v4) (s (m 2 v7) v1)
def l5:=E (m 4 (a (s v7 v0) v1)) qS
def l6:=L (a v1 z1) v2
def l7:=L (a v3 v0) z1
def l8:=L (a (s (m 4 v0) (m 3 v3)) v5) (s (m 2 v6) v2)
def l9:=E (m 4 (a (s v6 v1) v2)) (m 1 (k 32))
def la:=E v2 (s (a (m 2 v7) v4) v1)
def ia:=L (k 32) v7
def ib:=E v4 (s (a (m 2 v5) v6) v7)
def ic:=L (k 32) v5
def lb:=L v7 (k 31)
def ie:=E (m 4 (a (s v3 v7) v4)) qw
def lc:=L (k 3) v5
def ld:=E v4 (s (a (m 2 v6) v5) v7)
def ig:=L (k 32) v6
def lf:=L (a v7 z1) v4
def lg:=E qO (k 32)
def lh:=L v5 (k 34)
def li:=L (a (m 2 v7) v6) (a v4 v5)
def lj:=L qU qM
def lk:=L v3 (k 66)
def ll:=E v4 (s (a (m 2 v6) v5) v3)
def ek:=L z0 v7
def lm:=L (a (s (m 4 v0) (m 3 v1)) v7) (s (m 2 v2) v4)
def ih:=E v1 qx
def ln:=L qU (m 32 (k 14))
def lo:=L (a (s (m 4 v5) (m 3 v6)) v7) (s (m 2 v2) v4)
def lp:=E v4 (s (a (m 2 v1) v0) v3)
def lq:=L (a v6 v5) z1
def lr:=L qN (m 2 (k 13))
def ls:=L (a (s (m 4 v6) (m 3 v5)) v7) (s (m 2 v8) v2)
def lu:=E (m 4 (a (s v8 v0) v2)) qx
def lv:=L (m 2 (a (k 13) z1)) (s v4 v5)
def lw:=L (a v6 v0) v5
def ii:=L (a (s (m 4 v0) (m 3 v6)) v7) (s (m 2 v8) v1)
def lx:=L v4 (k 28)
def ij:=E (m 4 (a (s v8 v4) v1)) qx
def ly:=L (k 2) v3
def lz:=L (a v6 v0) z1
def lA:=L (s v4 v5) qT
def lB:=L (a (s (m 4 v0) (m 3 v5)) v6) (s (m 2 v7) v1)
def ik:=L v8 z1
def lC:=L (s (a (a (s (m 2 v4) v1) z1) v8) v3) (s (a (m 3 v8) v0) (m 2 v5))
def lD:=L (s v4 v8) qT
def lE:=E (m 4 (a (s v7 v4) v1)) qx
def lF:=L qN qT
def lG:=L (a (s (m 4 v2) (m 3 v3)) v4) (s (m 2 v5) v6)
def lH:=E (m 4 (a (s v5 v0) v6)) qx
def lI:=L (a v3 v2) z1
def lJ:=L (k 3) v7
def lK:=L (k 32) v8
def lL:=E v6 (s (a (m 2 v8) v7) v0)
def lM:=L (s v2 v3) (m 2 (k 10))
def lN:=E v5 (s (a (m 2 v6) v4) v2)
def lO:=L v3 z1
def lP:=L (a qE v7) (s (m 2 v8) v5)
def lQ:=E (m 4 (a (s v8 v2) v5)) qJ
def lR:=L (s v7 v8) (m 2 (k 11))
def lS:=L (k 3) v6
def lT:=E (m 4 (a (s v3 v7) v4)) qJ
def lU:=L (s v5 v6) (m 2 (k 21))
def lV:=E v4 (s (a (m 2 v7) v8) v5)
def g:=L z0 v8
def lW:=E v7 qw
def d:=L v6 z1
def lX:=E qO (m 10 (k 32))
def lY:=E v3 (s (a (m 2 v4) v5) v6)
def lZ:=L (a qE v7) (s (m 2 v8) v3)
def o0:=E v4 qw
def o1:=L (m 2 (a (k 21) z1)) (s v6 v2)
def o2:=L v6 (k 44)
def o3:=E (m 4 (a (s v8 v6) v3)) (m 10 (k 32))
def il:=L v6 z0
def o4:=L (a v7 v5) (a (a (s (s (a (s (m 2 v8) v0) (m 3 v6)) (m 4 v4)) v5) v2) v6)
def o5:=L v7 z1
def o6:=L (m 4 (a (s v8 v3) v0)) qM
def o7:=L (s v3 v7) (m 2 (k 33))
def cX:=T (a (a (a (a (a qy (m 134703474 v9)) (m 105031525 v10)) (m 68781715 v11)) (m 29457446 v12)) (m 22450579 v13)) z0
def eC:=E (a (s v3 v4) v7) z0
def d1:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def d2:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def e:=L z0 v9
def J:=L z0 v10
def bI:=L z0 v11
def dq:=L z0 v12
def gz:=L z0 v13
def cx:=L qK v13
def bD:=L (k 32) v9
def bE:=L qI v10
def cT:=L qA v11
def eY:=L qF v12
def bj:=L qF v13
def dH:=E qu (k 32)
def gA:=L (m (-8) (k 32)) v12
def e3:=E qu qw
def fp:=L qP v12
def fq:=L qx qu
def dR:=L (m 2 (a (k 3) z1)) qD
def dM:=L (m 2 v2) (a v3 v0)
def bt:=L v2 z0
def eZ:=L v5 (a v3 v0)
def gB:=L v4 (k 8)
def M:=L qI v11
def cv:=L (m 3 qu) v12
def cO:=L qu qI
def dS:=L v5 z0
def c:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def dy:=L (a (a v6 v0) v2) z1
def gC:=L (a (k 8) z1) v4
def eD:=E qu qI
def hw:=L (a z0 z1) v3
def im:=L z1 (a v3 v0)
def bQ:=L (a v2 v5) z1
def o8:=L v2 (a v3 v7)
def el:=L z0 (a (a v3 v7) v0)
def o9:=L (a qK (m 0 qu)) v13
def hx:=L qu qA
def dI:=T (a (a (a (a (a qz (m 6443684003840 v9)) (m 98322815 v10)) (m 30634288 v11)) (m 39368898 v12)) (m 11924382 v13)) z0
def b4:=L qS v13
def en:=L qS v12
def gD:=L qF v11
def dC:=L qC v12
def di:=L qA v13
def oa:=L (m (-8) (k 32)) v11
def f0:=L qK v12
def ob:=L qP v11
def q:=L (m 2 v5) v9
def g3:=L (m 3 qu) v11
def bg:=L qA v12
def oc:=L (a qK (m 1 qu)) v12
def od:=L (a qF (m 0 qu)) v13
def dj:=T (a (a (a (a (a qB (m 625661378560 v9)) (m 5533356 v10)) (m 10827372 v11)) (m 2674198 v12)) (m 1639547 v13)) z0
def dk:=L qw v13
def g4:=L (k 2) v9
def g5:=L (n v0) v3
def oe:=E v6 z0
def f:=L (a v0 v2) z1
def og:=L (m 2 (a (k 4) z1)) qD
def oh:=L v7 (n z1)
def oi:=L (a qA (m 0 qu)) v13
def fr:=L (a (s v14 (m 2 v7)) z1) v3
def fs:=L (a v4 (m 2 v7)) (m 2 v14)
def b1:=T (a (a (a (a (a (a (a qy (m 2947171680 v6)) (m (-1228346944) v9)) (m 134703474 v10)) (m 105031525 v11)) (m 68781715 v12)) (m 29457446 v13)) (m 22450579 v14)) z0
def gE:=L (s (m 2 v9) v0) v4
def ft:=L (a qP (m 3 qu)) v13
def io:=L (a qK (m 0 qu)) v14
def ip:=L z0 qu
def cH:=L qK v14
def eo:=L qP v13
def gF:=L v9 v4
def cy:=L (s v9 (k 32)) v8
def eF:=L qw v9
def dD:=L (s (m 3 qu) qM) v13
def eG:=L qw qu
def d3:=E v9 (k 32)
def dT:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def iq:=L (a (k 33) z1) v4
def bx:=L (a v0 v2) v6
def ir:=L (m 2 (a (k 16) z1)) qD
def ep:=L v7 v4
def hz:=L qJ qu
def f3:=L (m 7 (k 32)) qu
def hA:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def fu:=L v6 v4
def hB:=L (m 2 v5) (a v4 v0)
def ct:=L qx v12
def D:=L qH v11
def bT:=L (m 9 (k 32)) v13
def dN:=L qM v14
def g6:=L (m 2 (a z0 z1)) qD
def h:=E v3 (s v4 v7)
def oj:=L (a (k 16) z1) v3
def f4:=L (m 2 (a (k 13) z1)) qD
def dr:=L qS v14
def dJ:=E qu qx
def hC:=L v3 (k 20)
def eJ:=L (m 2 (a (k 10) z1)) qD
def z:=L qA v14
def er:=E qu qJ
def hD:=L (a (k 22) z1) v4
def hE:=L (m 2 (a (k 11) z1)) qD
def ds:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def it:=L (m (-8) (k 32)) v13
def iu:=L (m 5 v7) (a (a (s (a (m 4 v9) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def hF:=L (m 8 (k 32)) qu
def j:=T (a (a (a (a (a (a (a qz (m 2527961344 v6)) (m 6443684003840 v9)) (m (-952910768) v10)) (m 98322815 v11)) (m 30634288 v12)) (m 39368898 v13)) (m 11924382 v14)) z0
def fv:=L (s qL v0) v4
def gG:=L (a qP (m 3 qu)) v12
def iv:=L (a qK (m 1 qu)) v13
def bP:=L qF v14
def o:=L (k 32) v10
def hG:=L (s (m 3 qu) qM) v12
def eL:=L v10 v4
def br:=L (s v10 (k 32)) v8
def bZ:=E v10 (k 32)
def cG:=L (m 2 v2) v4
def bu:=L qH v14
def ca:=L (m 6 (k 32)) v13
def bG:=L (m 9 (k 32)) v12
def fw:=L (m 2 (a (k 14) z1)) qD
def g7:=L (m 5 v7) (a (a (s (a (m 4 v10) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dU:=E v10 qx
def ol:=L (m 2 (a (k 31) z1)) qD
def gH:=E qu (m 16 (k 32))
def iw:=L (m 17 (k 32)) qu
def b6:=T (a (a (a (a (a (a (a qB (m 280886656 v6)) (m 625661378560 v9)) (m (-81962416) v10)) (m 5533356 v11)) (m 10827372 v12)) (m 2674198 v13)) (m 1639547 v14)) z0
def hH:=L (a (k 32) v6) v4
def dV:=L qw v10
def bU:=L qw v14
def om:=L (a (k 44) z1) v4
def dt:=E v10 qw
def dl:=E v8 v10
def cI:=L qC v13
def hI:=E qu (m 10 (k 32))
def oo:=L (m 2 (a (k 22) z1)) qD
def gI:=L qu qM
def op:=L (m 2 (a (k 33) z1)) qD
def iy:=L (a (k 68) z1) v4
def iz:=L v14 (a z1 (s v14 v15))
def iA:=L v3 (s v14 (m 2 v7))
def iB:=L (s v14 v15) (m 2 z0)
def g8:=L qu z0
def f6:=L (a (m 2 v9) v15) (a v7 v4)
def x:=L (a v2 (m 3 v5)) v15
def ea:=L z0 v15
def iC:=E v9 qw
def fx:=E v8 v9
def fy:=L (m 2 v9) (m 3 v8)
def fz:=E v9 qx
def f7:=L qH v8
def iD:=L qH v9
def d4:=L (s (m 4 v9) (m 2 (a v4 v0))) v15
def cb:=L v15 (k 32)
def eb:=L qI v12
def dm:=L (m (-5) (k 32)) v13
def cz:=L (s v15 (k 32)) v11
def cm:=L v15 qw
def cY:=L (s v15 qw) v12
def bo:=L qw v11
def dO:=L (k 32) v12
def e4:=L qx v14
def ck:=L v15 qx
def gJ:=L v15 (s (m 4 v9) (k 32))
def dP:=E v7 (s (a (m 2 v9) v15) v4)
def hJ:=L v15 z1
def iE:=L qD qT
def gK:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def hK:=L (a (k 17) z1) v3
def dZ:=E v15 z1
def hL:=E qu qH
def fA:=G (m 2 (s (m 3 v4) (m 2 v9))) (a (m 3 (s v15 v0)) v6)
def iF:=L qD (m 2 (k 10))
def e5:=E qu (m 6 (k 32))
def gL:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def es:=L (a qL v15) (a v7 v4)
def b2:=L qG v15
def bJ:=L (m (-5) (k 32)) v12
def bR:=L qw v12
def g9:=L v15 (s (m 4 v10) (k 32))
def bV:=E v7 (s (a qL v15) v4)
def ox:=L (m (-9) (k 32)) v12
def e0:=G (m 2 (s (m 3 v4) qL)) (a (m 3 (s v15 v0)) v6)
def iG:=L qu (m 9 (k 32))
def dW:=L (m 11 (k 32)) qu
def iH:=L (a (k 42) z1) v4
def hM:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def fB:=L qV z0
def hN:=L (m 2 (a (k 21) z1)) qD
def fC:=L qL (m 3 v8)
def oz:=L (m 2 (a (k 32) z1)) qD
def hO:=L qH v10
def oA:=L qD (m 2 (k 21))
def oB:=L (s (a (m 3 v6) v2) (m 2 v0)) qV
def oC:=L qD (m 2 (k 33))
def oD:=L (a (k 61) z1) v3
def oE:=L qu (m 32 (k 14))
def oF:=L (m 32 (a (k 14) z1)) qu
def du:=L qW v16
def cc:=L v16 (k 32)
def df:=L (s v16 (k 32)) v11
def cu:=L v16 qw
def dE:=L (s v16 qw) v12
def cZ:=L (a v2 (m 3 v5)) v16
def hP:=L qX v15
def dK:=L v16 qx
def eN:=L (a qC (m 3 v16)) v13
def eO:=L (a qF (m 2 v15)) v14
def f8:=L (s (m 4 v9) (m 2 (a v4 v0))) v16
def fD:=L (m 4 v9) v11
def fE:=L (m 4 v9) v15
def iI:=L v16 (s (m 4 v9) (k 32))
def iJ:=L (m 4 v9) v16
def hR:=L (a qF (m 2 v16)) v14
def gM:=L (a qC (m 3 v15)) v13
def oH:=L (k 2) v15
def oI:=E v7 (s (a (m 2 v9) v16) v4)
def oJ:=L (s v15 (m 2 v5)) (m 4 z0)
def oK:=G (m 2 (s (m 3 v4) (m 2 v9))) (a (m 3 (s v16 v0)) v6)
def gN:=L v16 z0
def gO:=L (m 2 v5) v16
def b7:=L qQ v16
def e6:=L qR v15
def fF:=L (a qA (m 0 v15)) v14
def gP:=L qG v16
def gQ:=L (a qC (m 3 v17)) v13
def oM:=L qW v17
def iK:=L qX v17
def eP:=L (s v17 (k 32)) v11
def gR:=L (s v17 qw) v12
def oN:=L (a qF (m 2 v17)) v14
def gS:=L (a qA (m 2 v16)) v13
def gT:=L (a qC (m 3 v17)) v12
def gb:=L qG v17
def iL:=L (a qA (m 0 v16)) v14
def iM:=L qQ v17
def fG:=L qR v17
def gU:=L (a qA (m 0 v17)) v14
def hS:=L (a qA (m 2 v17)) v13
def gV:=L (a qC (m 3 v18)) v12
def oO:=L qQ v18
def oP:=L (a qC (m 3 v15)) v12
def oQ:=L (a qA (m 2 v18)) v13
def hT:=L qR v18
def iO:=L (a qA (m 2 v15)) v13
def oR:=L qG v18
def iP:=L (a qA (m 0 v18)) v14
def oS:=L (a qC (m 3 v16)) v12
def r:Int:=4860027552
def t:Int:=5435811424
def w:Int:=763160448
def y:Int:=2495732048
def A:Int:=810004592
def B:Int:=1215006888
def I:Int:=256862656
def N:Int:=98322815
def U:Int:=11924382
def V:Int:=30634288
def W:Int:=39368898
def b0:Int:=56720072
def b3:Int:=428424368
def b5:Int:=6443255579472
def b8:Int:=402770848
def b9:Int:=153171440
def ba:Int:=196844490
def bb:Int:=59621910
def bc:Int:=10295838976
def bd:Int:=3091843680
def be:Int:=32218420019200
def bf:Int:=491614075
def bh:Int:=1620009184
def bi:Int:=283600360
def bk:Int:=3240018368
def bl:Int:=618368736
def bm:Int:=4955501264
def bn:Int:=5091562304
def bp:Int:=3615314348
def bq:Int:=75059196
def bs:Int:=2287107600
def bv:Int:=88372338
def bw:Int:=5856740848
def bz:Int:=206345145
def bA:Int:=315094575
def bB:Int:=404110422
def bC:Int:=67351737
def bF:Int:=473607126
def bH:Int:=562361376
def bK:Int:=16600068
def bL:Int:=2595830256
def bM:Int:=32482116
def bN:Int:=4918641
def bO:Int:=8022594
def bS:Int:=805541696
def bW:Int:=38768574
def bX:Int:=72954096
def bY:Int:=1876911181584
def cd:Int:=157869042
def ce:Int:=865276752
def cf:Int:=10827372
def cg:Int:=1639547
def ch:Int:=2674198
def ci:Int:=5533356
def cj:Int:=7587294352
def cl:Int:=1241511360
def cn:Int:=105031525
def co:Int:=134703474
def cp:Int:=22450579
def cq:Int:=2545781152
def cr:Int:=29457446
def cs:Int:=68781715
def cw:Int:=294968445
def cA:Int:=12922858
def cB:Int:=73836192
def cC:Int:=201385424
def cD:Int:=24318032
def cE:Int:=1272890576
def cF:Int:=625637060528
def cJ:Int:=100692712
def cK:Int:=112252895
def cL:Int:=147287230
def cM:Int:=525157625
def cN:Int:=673517370
def cP:=-411260564
def cQ:Int:=10948303152
def cR:Int:=2069185600
def cS:Int:=343908575
def cU:Int:=789345210
def cV:Int:=91902864
def cW:Int:=965132224
def d0:Int:=856848736
def d6:Int:=118106694
def d7:Int:=123060320
def d8:Int:=13370990
def d9:Int:=27666780
def da:Int:=3128306892800
def db:Int:=35773146
def dc:Int:=4041389888
def dd:Int:=64614290
def de:Int:=8197735
def dg:Int:=48636064
def dh:Int:=54136860
def dn:Int:=19757480
def dp:Int:=2289481344
def dv:Int:=395729616
def dw:Int:=6498083776
def dx:Int:=2708940596
def dz:Int:=170160216
def dA:Int:=301443032
def dF:Int:=559654448
def dQ:Int:=1855106208
def dX:Int:=207118674
def dY:Int:=896190696
def e1:Int:=19331052011520
def e2:Int:=2682772604
def e7:Int:=1179873780
def ec:Int:=10083026400
def ed:Int:=1285273104
def ee:Int:=19329766738416
def ef:Int:=322305568
def eg:Int:=41163986
def eh:Int:=6443684003840
def ei:Int:=716316304
def et:Int:=1070477902
def eu:Int:=1297915128
def ev:Int:=1432632608
def ew:Int:=196328736
def ey:Int:=305498720
def ez:Int:=4939370
def eA:Int:=5553837304
def eB:Int:=723392813
def eQ:=-450227055
def eR:Int:=10183124608
def eS:Int:=1573165040
def eT:Int:=2085758880
def eU:Int:=3190985008
def eV:Int:=610997440
def fa:=-362815425
def fb:Int:=1088446275
def fc:Int:=1876984135680
def fd:Int:=275708592
def fe:Int:=3361008800
def ff:Int:=422473600
def fg:Int:=4991464096
def fh:Int:=625661378560
def fi:Int:=6472344298
def fI:=-1350681165
def fJ:=-41163986
def fK:Int:=1011760108
def fL:Int:=1971361144
def fM:Int:=20403494
def fN:Int:=205201150
def fO:Int:=207857286
def fP:Int:=2701362330
def fQ:Int:=277635456
def fR:Int:=288425584
def fS:Int:=3211433706
def fT:Int:=3227561700
def fU:Int:=328934656
def fV:Int:=39341960
def fW:Int:=413837120
def fX:Int:=49082184
def fY:Int:=6722017600
def fZ:Int:=85333619
def g0:Int:=969075132
def gf:=-12922858
def gg:Int:=150643304
def gh:Int:=1630455296
def gi:Int:=18764799
def gj:Int:=235373459
def gk:Int:=236213388
def gl:Int:=24612064
def gm:Int:=2570546208
def gn:Int:=265117014
def go:Int:=2893571252
def gp:Int:=328824528
def gq:Int:=3737243408
def gr:Int:=443078016
def gs:Int:=69039558
def gu:Int:=69408864
def gv:Int:=903828587
def gY:=-102815141
def gZ:=-1451261700
def h0:=-38768574
def h1:=-473607126
def h2:=-4860027552
def h3:Int:=1001640448
def h4:Int:=1208312544
def h5:Int:=128431328
def h6:Int:=140532432
def h7:Int:=146770224
def h8:Int:=1615297504
def h9:Int:=1687084128
def ha:Int:=227008094
def hb:Int:=2280664138
def hc:Int:=2997723788
def hd:Int:=3050384060
def he:Int:=3146330080
def hf:Int:=331864231
def hg:Int:=341048619
def hh:Int:=3661446384
def hi:Int:=3925990928
def hj:Int:=476607040
def hk:Int:=486476928
def hl:Int:=521439720
def hm:Int:=5730530432
def hn:Int:=582764870
def ho:Int:=7487196144
def hp:Int:=979245356
def hW:=-1088446275
def hX:=-170160216
def hY:=-1971361144
def hZ:=-283600360
def i0:=-315738084
@[reducible] def c0:List FQ.C:=[p [iW,iX] [1,1],p [ht,hy] [1,1],p [oq,gW] [1,1],p [gW,iQ] [1,1],p [iQ,gW] [1,1]]
@[reducible] def c1:List FQ.C:=[p [q7,iU,ht] [1,2,1],p [qn,e8,j3] [1,1,1],p [ht,e8,jb] [1,1,1],p [jj,e8,js] [1,1,1],p [hr,hs,jU] [1,1,-1],p [hr,hs,i9] [1,1,-1],p [hr,hs,gW] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [eW,e9] [4,-1],p [eW,fl] [4,1],p [eW,eX] [-4,1],p [eW,fm] [-4,1],p [e9,fl] [1,1],p [eX,e9] [1,-1],p [e9,fm] [-1,1],p [eW,dL] [4,-1],p [e9,dL] [1,-1],p [eX,dL] [1,-1],p [fm,dL] [1,-1],p [eW,g2] [4,1],p [e9,g2] [1,1],p [eX,g2] [1,1],p [fm,g2] [1,1],p [eW,gy] [-4,1]]
@[reducible] def c3:List FQ.C:=[p [e9,gy] [-1,1],p [gy,fl] [1,1],p [fo,dL] [1,-1],p [fo,g2] [1,1],p [e9,fo] [-1,1],p [fo,fl] [1,1],p [hu,fl] [1,1],p [fo,hv] [1,1],p [hu,hv] [1,1],p [dL,hv] [1,1],p [fo,em] [1,1],p [hu,em] [1,1],p [dL,em] [1,1],p [f1,dL] [1,-1],p [f2,dL] [1,-1],p [dL,eE] [1,-1]]
@[reducible] def c4:List FQ.C:=[p [dL,eH] [1,-1],p [dL,eI] [1,-1],p [dL,eK] [1,-1],p [f1,eE] [1,-1],p [f2,eE] [1,-1],p [eE,eH] [1,-1],p [eE,eI] [1,-1],p [eE,eK] [1,-1],p [eE,em] [1,1],p [f1,eH] [1,-1],p [f2,eH] [1,-1],p [eH,eI] [1,-1],p [eH,eK] [1,-1],p [eH,em] [1,1],p [f1,eI] [1,-1],p [f2,eI] [1,-1]]
@[reducible] def c5:List FQ.C:=[p [eI,eK] [1,-1],p [eI,em] [1,1],p [f1,eK] [1,-1],p [f2,eK] [1,-1],p [eK,em] [1,1],p [f1,em] [1,1],p [f2,em] [1,1],p [f1,f5] [1,1],p [f2,f5] [1,1],p [dL,f5] [1,1],p [eE,f5] [1,1],p [eH,f5] [1,1],p [eI,f5] [1,1],p [eK,f5] [1,1],p [eX,fm] [-1,1],p [fl,fm] [1,1]]
@[reducible] def c6:List FQ.C:=[p [eM,iU,ix,os] [2,1,3,1],p [eX,ot] [-1,1],p [eX,ou] [-1,1],p [ov,gy] [1,1],p [e9,ow,oy,oG] [-1,12,4,4]]
@[reducible] def c7:List FQ.C:=[p [hQ,oL,ga,iN,fH,oT] [2,6,-6,1,12,10],p [hQ,gX,ga,fH,oU,iN] [2,-1,-1,2,5,1],p [oV,oW,oX,d5,oY,oZ] [8,-4,4,4,8,1],p [hU,q0,d5,q1,q2,q3] [-1,1,2,1,4,-2],p [hQ,q4,q5,ga,q6,iR] [2,1,10,-6,6,12],p [q8,q9,qa,hV,qb] [4,4,4,-4,1],p [i9,iS,qc,iT,qd,qe] [-12,-6,-6,10,2,1]]
@[reducible] def c8:List FQ.C:=[p [qf,d5,qg,qh,qi] [4,4,4,4,1],p [i,qj,qk,ql,qm] [4,4,4,4,1],p [hy,b,iV,qo,qp,d5,qq] [12,16,4,12,4,4,-1],p [gc,qr,b,gd,f9,qs,qt] [12,12,28,4,4,4,-1],p [hU,dB,iY,iZ,j0,g1,j1] [-6,-6,2,10,12,10,1],p [i1,hq,e8,j2,i2,j4,j5] [8,-4,8,4,8,4,1],p [i1,dB,j6,j7,e8,iR,j8] [10,-6,-6,2,10,12,1],p [i3,i4,gd,j9,i5,ja,d5] [5,3,3,6,-4,1,3],p [jc,jd,gw,ix,l,ga] [1,1,-3,2,1,1],p [hV,je,jf,jg,gw] [-5,1,1,1,1],p [i6,jh,iS,ji,jk] [1,1,-5,1,1],p [i3,i4,jl,ej,jm,jn,d5] [5,3,6,3,1,-4,3],p [e9,gx,jo,jp,l,ej,jq] [-1,12,4,4,4,16,12],p [gc,jr,jt,ju,l,b,jv] [12,-1,12,4,4,28,4],p [jw,hq,gw,e8,jx,jy,jz] [10,-6,-6,10,-12,2,1],p [gc,b,d5,jA,jB,jC,jD] [12,28,4,12,4,4,1]]
@[reducible] def c9:List FQ.C:=[p [i,fj,jE,d5,jF,jG,fk,jH] [14,2,2,2,2,6,4,1],p [hV,e8,jI,jJ,jK,jL,jM,i5] [-5,3,1,1,3,-1,-1,-2],p [jN,jO,gw,jP,ga,e8,i7,jQ] [3,1,-1,-1,-5,3,-2,1],p [fj,i,jR,d5,gx,jS,jT,jV] [4,28,4,4,12,12,12,-1],p [jW,jX,gd,jY,jZ,l0,l1,l] [1,3,5,-1,9,-6,1,3]]
@[reducible] def c10:List FQ.C:=[p [l2,l3,ej,i8,dG,l4,gd,l5,fH] [5,-1,2,6,14,2,1,1,2],p [i,l6,l7,ej,l8,l,l9,la,ia] [14,5,6,1,2,2,1,-1,2],p [fj,ib,i,dG,d5,ic,lb,fk,ie] [2,-6,14,6,2,12,10,6,1],p [fj,d5,fk,lc,ld,ig,i,lf,ie] [2,2,6,1,-1,2,14,5,1],p [fj,lg,dG,fk,d5,lh,li,i,ia] [2,1,6,6,2,10,6,14,12],p [i,fk,lj,l,lk,ll,ek,lm,i7] [14,6,1,6,10,-6,2,2,-12],p [i,ih,ln,lo,lp,l,lq,iT,ek] [6,-12,1,2,-6,14,6,10,2]]
@[reducible] def c11:List FQ.C:=[p [lr,hq,i8,dG,ej,ls,ek,e8,i2,lu] [10,-6,6,14,6,2,2,10,12,1],p [i,gX,lv,gd,lw,ii,fH,lx,ek,ij] [14,-6,6,6,6,2,12,16,2,1],p [i,gX,g1,ly,lz,ek,ii,fH,lA,ij] [14,-6,10,6,6,2,2,12,10,1],p [i,gX,lB,ik,dG,lC,fH,lD,lE] [5,-3,2,7,2,3,6,1,1],p [lF,lG,lH,lI,ej,d5,lJ,lK,lL,e8] [10,2,1,6,2,14,6,12,-6,10],p [gc,b,lM,ej,lN,lO,ek,ig,lP,lQ] [6,14,10,6,-6,10,2,12,2,1],p [fj,ib,lR,lS,fk,d5,ic,ik,i,lT] [2,-6,10,6,6,2,12,10,14,1],p [gc,b,iV,lU,lV,g,d5,lW,d,lX] [6,14,2,10,-6,6,2,-12,10,1],p [i6,lY,ek,l,b,lZ,o0,o1,o2,o3] [6,-6,2,6,14,2,-12,6,16,1],p [hU,ej,l,il,o4,o5,o6,o7,d5,ih] [-6,8,4,8,2,8,1,10,4,-12]]
@[reducible] def c12:List FQ.C:=[p [cX,eC,d1,d2,g,l,e,J,bI,dq,gz] [1,-1800908220,y,ce,cd,ce,co,cn,cs,cr,cp],p [cX,eC,d1,d2,g,l,J,bI,dq,cx,bD] [1,-1800908220,y,ce,cd,ce,cn,cs,cr,cp,co],p [cX,d1,g,d2,l,e,bE,cT,eY,bj,dH] [1,y,cd,ce,ce,co,cn,cs,cr,cp,eQ],p [cX,bD,d1,g,d2,l,bE,cT,eY,cx,dH] [1,co,y,cd,ce,ce,cn,cs,cr,cp,eQ],p [cX,l,g,d1,d2,e,bE,cT,gA,cx,e3] [1,ce,cd,y,ce,co,cn,cs,cr,cp,eQ],p [cX,l,g,d1,d2,e,bE,cT,fp,cx,fq] [1,ce,cd,y,ce,co,cn,cs,cr,cp,450227055],p [cX,dR,dM,g,bt,eZ,gB,e,bE,M,cv,bj,cO] [1,fe,gh,cd,3461107008,ce,y,co,cn,cs,cr,cp,fZ],p [cX,dS,c,dy,gC,g,b,d5,gx,e,bE,M,cv,bj,eD] [3,bL,bw,ec,8452571104,bF,bw,13343936992,ec,bB,bA,bz,bv,bC,-1208184355],p [cX,i,d,dR,g,bt,dS,hw,e,bE,M,cv,bj,cO] [1,y,y,ce,cd,fY,ce,y,co,cn,cs,cr,cp,fZ],p [cX,dR,gB,g,bt,eZ,e,bE,M,cv,bj,dM,cO] [1,fe,y,cd,3461107008,ce,co,cn,cs,cr,cp,gh,fZ],p [cX,d5,c,dy,gC,g,b,gx,dS,e,bE,M,cv,bj,eD] [3,13343936992,bw,ec,8452571104,bF,bw,ec,bL,bB,bA,bz,bv,bC,-1208184355],p [cX,i,dR,g,hw,bt,dS,e,bE,M,cv,bj,dy,cO] [1,fg,ce,cd,y,4226285552,ce,co,cn,cs,cr,cp,y,fZ],p [cX,d,dR,g,im,bt,e,bE,M,cv,bj,g1,cO] [1,y,ce,cd,y,fY,co,cn,cs,cr,cp,ce,fZ],p [cX,ek,c,dy,i,g,b,bQ,dB,e,bE,M,cv,bj,cO] [1,cq,1680504400,fe,815227648,cd,1680504400,ce,-4226285552,co,cn,cs,cr,cp,301652807],p [cX,dM,dy,o8,i,g,bQ,dB,e,bE,M,cv,bj,cO] [1,y,fe,ce,fe,cd,ce,-3361008800,co,cn,cs,cr,cp,301652807],p [cX,bD,c,dR,bt,g,b,dS,bE,cT,cv,cx,d,eD] [3,bB,y,bn,eR,bF,y,bL,bA,bz,bv,bC,fg,-367932155]]
@[reducible] def c13:List FQ.C:=[p [cX,bD,d,dR,g,im,bt,bE,cT,cv,cx,g1,cO] [1,co,y,ce,cd,y,fY,cn,cs,cr,cp,ce,fZ],p [cX,bD,dM,dy,i,g,bQ,el,dB,bE,cT,cv,cx,cO] [1,co,y,fe,y,cd,ce,ce,-2495732048,cn,cs,cr,cp,301652807],p [cX,dy,el,g,i,dM,eZ,e,bE,cT,cv,o9,bQ,hx] [3,ec,bL,bF,ho,fg,y,bB,bA,bz,bv,bC,100098208,904958421],p [dI,eC,d1,d2,g,e,l,J,bI,dq,gz] [1,gZ,dp,d0,b0,eh,d0,N,V,W,U],p [dI,eC,d1,d2,g,e,l,J,bI,dq,b4] [1,gZ,dp,d0,b0,eh,d0,N,V,W,U],p [dI,eC,d1,d2,g,e,l,J,bI,en,gz] [1,gZ,dp,d0,b0,eh,d0,N,V,W,U],p [dI,eC,d1,d2,g,e,l,J,bI,en,b4] [1,gZ,dp,d0,b0,eh,d0,N,V,W,U],p [dI,d1,g,d2,e,l,bE,gD,dC,di,dH] [1,dp,b0,d0,eh,d0,N,V,W,U,fa],p [dI,d1,g,d2,e,l,bE,gD,dC,b4,dH] [1,dp,b0,d0,eh,d0,N,V,W,U,fa],p [dI,d1,g,d2,e,l,bE,gD,en,di,dH] [1,dp,b0,d0,eh,d0,N,V,W,U,fa],p [dI,d1,g,d2,e,l,bE,gD,en,b4,dH] [1,dp,b0,d0,eh,d0,N,V,W,U,fa],p [dI,d2,g,d1,e,l,bE,oa,f0,bj,e3] [1,d0,b0,dp,eh,d0,N,V,W,U,fa],p [dI,d2,g,d1,e,l,bE,ob,f0,bj,fq] [1,d0,b0,dp,eh,d0,N,V,W,U,362815425],p [dI,c,dM,el,dy,g,b,i,e,q,bE,g3,bg,bj,cO] [1,ei,h6,eS,he,b0,ei,eS,b5,b3,N,V,W,U,hf],p [dI,c,dM,el,dy,g,b,i,e,q,bE,g3,bg,b4,cO] [1,ei,h6,eS,he,b0,ei,eS,b5,b3,N,V,W,U,hf],p [dI,c,dM,el,dy,g,b,i,e,q,bE,g3,en,bj,cO] [1,ei,h6,eS,he,b0,ei,eS,b5,b3,N,V,W,U,hf]]
@[reducible] def c14:List FQ.C:=[p [dI,c,dM,el,dy,g,b,i,e,q,bE,g3,en,b4,cO] [1,ei,h6,eS,he,b0,ei,eS,b5,b3,N,V,W,U,hf],p [dI,dy,el,d,g,i,dM,e,q,bE,g3,oc,od,hx] [1,1713697472,d0,ev,b0,d0,dp,b5,b3,N,V,W,U,292495333],p [dj,eC,d1,d2,g,e,l,J,bI,dq,gz] [1,-164655944,I,dg,cA,fh,dg,ci,cf,ch,cg],p [dj,eC,d1,d2,g,e,l,J,bI,dq,b4] [1,-164655944,I,dg,cA,fh,dg,ci,cf,ch,cg],p [dj,d1,g,d2,e,l,bE,cT,eY,di,dH] [1,I,cA,dg,fh,dg,ci,cf,ch,cg,fJ],p [dj,d1,g,d2,e,l,bE,cT,eY,b4,dH] [1,I,cA,dg,fh,dg,ci,cf,ch,cg,fJ],p [dj,d2,g,d1,e,l,bE,cT,gA,di,e3] [1,dg,cA,I,fh,dg,ci,cf,ch,cg,fJ],p [dj,d2,g,d1,e,l,bE,cT,fp,di,fq] [1,dg,cA,I,fh,dg,ci,cf,ch,cg,eg],p [dj,c,dM,dR,dy,g,b,i,e,q,bE,M,cv,di,cO] [3,159590528,291816384,ey,eV,bW,159590528,eV,bY,bX,bK,bM,bO,bN,5189620],p [dj,c,d,el,dy,g,b,i,e,q,bE,M,cv,cO,dk] [3,I,110954464,b8,bS,bW,I,b8,bY,bX,bK,bM,bO,81564300,bN],p [dj,d,dR,bt,g,b,g4,c,eZ,bE,cT,cv,b4,eD] [1,187453792,118044928,333361984,cA,gu,fh,gu,dg,ci,cf,ch,cg,-2323132],p [dj,gB,dR,bt,g,g5,e,q,bE,cT,cv,b4,cO] [1,I,ey,eV,cA,I,cF,cD,ci,cf,ch,cg,15029084],p [dj,dR,gB,g,bt,e,q,bE,cT,cv,dM,b4,cO] [1,ey,I,cA,97272128,cF,cD,ci,cf,ch,I,cg,15029084],p [dj,c,il,gC,g,b,e,q,bt,bE,cT,cv,b4,eD] [3,I,916496160,b8,bW,I,bY,bX,bS,bK,bM,bO,bN,-19128412],p [dj,dR,g,hw,bt,e,q,i,bE,cT,cv,dy,b4,cO] [1,dg,cA,I,354134784,cF,cD,513725312,ci,cf,ch,I,cg,15029084],p [dj,dM,oe,g,dB,f,e,q,ek,bE,cT,cv,b4,cO] [1,ey,ey,cA,-48636064,dg,cF,cD,dg,ci,cf,ch,cg,27188100]]
@[reducible] def c15:List FQ.C:=[p [dj,q,og,i,g,oh,dB,e,bE,cT,cv,b4,eD] [1,cD,ey,I,cA,I,eV,cF,ci,cf,ch,cg,-49186580],p [dj,dy,el,d,g,i,dM,e,q,bE,cT,cv,oi,hx] [1,97272128,dg,208226592,cA,dg,I,cF,cD,ci,cf,ch,cg,27188100]]
@[reducible] def c16:List FQ.C:=[p [cX,d,fr,g,b,fs,c,dS,e,bE,M,cv,bj,bt,cO] [3,ec,eR,bF,y,bn,y,bL,bB,bA,bz,bv,bC,eR,2177848997],p [cX,fr,d,c,g,b,fs,dS,e,bE,M,cv,bj,bt,cO] [3,eR,ec,y,bF,y,bn,bL,bB,bA,bz,bv,bC,eR,2177848997],p [cX,d,c,fr,g,b,fs,dS,e,bE,M,cv,bj,bt,cO] [3,ec,y,eR,bF,y,bn,bL,bB,bA,bz,bv,bC,eR,2177848997],p [b1,g5,gE,d,i,c,g,b,f,J,M,bg,ft,io,bQ,bD] [1,1471728620,1206611228,fW,3284791716,341334476,cd,341334476,4491402944,co,cn,cs,cr,cp,ce,1184875512],p [b1,c,ip,d,i,f,g,b,gE,bQ,J,M,bg,ft,cH,bD] [3,y,367932155,cl,y,cj,bF,y,bn,bL,bB,bA,bz,bv,bC,dw],p [b1,c,dH,f,i,g,b,d,gE,bQ,J,M,dq,eo,cH,bD] [3,y,gY,cj,y,bF,y,cl,bn,bL,bB,bA,bz,bv,bC,dw],p [b1,c,dH,f,i,gF,d,b,cy,bQ,J,M,bg,eo,cH,eF] [3,y,gY,cj,cj,bn,cl,y,bF,bL,bB,bA,bz,bv,bC,1880128598],p [b1,c,gE,d,i,g,b,bD,f,bQ,J,bI,bg,dD,cH,eG] [3,y,bn,cl,y,bF,y,dw,cj,bL,bB,bA,bz,bv,bC,367932155],p [b1,cy,c,bt,d3,b,dT,iq,J,bI,bg,dD,cH,g1,eG] [1,cd,280127856,3946157696,et,693964976,fW,1559241728,co,cn,cs,cr,cp,ce,191616905],p [b1,d,cy,bx,i,c,d3,b,ir,bQ,J,bI,bg,dD,cH,eG] [3,gq,bF,cj,cj,y,fS,y,bn,bL,bB,bA,bz,bv,bC,367932155],p [b1,ep,dT,bx,d,gF,b,cy,i,bQ,J,M,bg,dD,cH,fq] [1,1674927448,fN,5035936248,5244572218,et,fN,cd,6710863696,ce,co,cn,cs,cr,cp,435998818],p [b1,ep,dT,bx,d,gF,b,cy,bQ,i,J,M,bg,bj,cH,hz] [1,1674927448,fN,5035936248,5244572218,et,fN,cd,ce,6710863696,co,cn,cs,cr,cp,347626480],p [b1,ep,dT,bx,d,gF,b,bQ,cy,i,J,M,bg,eo,cH,f3] [1,1674927448,fN,5035936248,5244572218,et,fN,ce,cd,6710863696,co,cn,cs,cr,cp,347626480],p [b1,bx,hA,fu,bt,d3,eZ,hB,J,ct,cy,D,bT,ej,dN] [1,ha,347411914,640845214,6495009506,et,411260564,ha,co,cs,cd,cn,cr,344835358,cp],p [b1,g6,bx,i,d3,b,c,bQ,J,ct,cy,D,bT,h,d,dN] [3,bn,cj,cj,fS,y,y,bL,bB,bz,bF,bA,bv,cP,gq,bC],p [b1,eM,oj,cy,d3,f,f9,dS,f4,J,M,bg,cx,dr,dJ] [1,9217749648,y,cd,et,fY,451439632,ce,fW,co,cn,cs,cr,cp,173705957]]
@[reducible] def c17:List FQ.C:=[p [b1,bx,d5,hC,b,d3,c,cy,eJ,dS,J,M,dq,b4,z,er] [1,1925025472,1097351232,1925025472,1473585840,et,1473585840,cd,2338862592,ce,co,cn,cs,cr,cp,-194690503],p [b1,er,c,hD,d3,b,bt,cy,eJ,dS,J,M,dq,b4,z] [3,gY,y,3850050944,fS,y,eR,bF,cl,bL,bB,bA,bz,bv,bC],p [b1,hE,c,i,f,d3,b,bx,cy,bQ,J,M,dq,b4,z,er] [3,bn,y,cj,gq,fS,y,3850050944,bF,bL,bB,bA,bz,bv,bC,gY],p [b1,i,d,bx,d3,cy,ds,bQ,J,M,bg,it,cH,iu,f3] [3,hi,3537046992,hi,fi,bF,3411057904,bL,bB,bA,bz,bv,bC,815227648,1350681165],p [b1,hF,d,i,bx,d3,cy,ds,bQ,J,M,bg,eo,cH,iu] [3,1350681165,3537046992,hi,hi,fi,bF,3411057904,bL,bB,bA,bz,bv,bC,815227648],p [j,i,fv,d,g5,c,g,b,f,e,q,M,gG,iv,bP,o] [1,3870148444,1169981332,bl,1350083556,313132596,b0,313132596,5040129776,b5,b3,N,V,W,U,1387051896],p [j,c,ip,d,i,f,g,b,fv,e,q,M,gG,cx,bP,o] [1,w,73138065,bl,bh,bk,b0,w,bh,b5,b3,N,V,W,U,bs],p [j,c,dH,f,i,g,b,d,fv,e,q,M,fp,cx,bP,o] [1,w,gi,bk,bh,b0,w,bl,bh,b5,b3,N,V,W,U,bs],p [j,c,fv,d,i,g,b,o,f,e,q,bI,hG,cx,bP,eG] [1,w,bh,bl,bh,b0,w,bs,bk,b5,b3,N,V,W,U,73138065],p [j,ep,dT,bx,d,eL,b,br,i,e,q,M,hG,cx,bP,fq] [1,2132113504,fV,6135292320,6714319096,dY,fV,b0,8267405824,b5,b3,N,V,W,U,435047309],p [j,ep,dT,bx,d,eL,b,q,br,e,i,M,eY,cx,bP,hz] [1,2132113504,fV,6135292320,6714319096,dY,fV,b3,b0,b5,8267405824,N,V,W,U,343144445],p [j,ep,dT,bx,d,eL,b,e,br,i,q,M,fp,cx,bP,f3] [1,2132113504,fV,6135292320,6714319096,dY,fV,b5,b0,8267405824,b3,N,V,W,U,343144445],p [j,fu,bt,h,bZ,g5,cG,e,q,bu,br,ca,D,bG] [1,bl,5815700160,838219644,dY,dp,238480000,b5,b3,U,b0,W,N,V],p [j,g6,bx,i,bZ,b,c,e,q,bu,br,ca,D,h,d,bG] [1,bh,bk,bk,dY,w,w,b5,b3,U,b0,W,N,bq,2238377920,V],p [j,fw,dG,dJ,bZ,b,bt,e,q,M,f0,bj,c,z,br] [1,bh,h3,gi,dY,w,bk,b5,b3,N,V,W,w,U,b0],p [j,bx,d5,hC,b,bZ,c,br,eJ,e,q,M,en,b4,dr,er] [1,1502460672,265723200,1502460672,1263980672,dY,1263980672,b0,2120829408,b5,b3,N,V,W,U,-106440257]]
@[reducible] def c18:List FQ.C:=[p [j,c,hD,bZ,b,bt,br,eJ,e,q,M,en,b4,dr,er] [1,w,h3,dY,w,bk,b0,bl,b5,b3,N,V,W,U,gi],p [j,hE,c,i,f,bZ,b,bx,br,e,q,M,en,b4,dr,er] [1,bh,w,bk,2238377920,dY,w,h3,b0,b5,b3,N,V,W,U,gi],p [j,hF,d,f,i,bZ,br,ds,e,q,M,fp,cx,g7,bP] [3,fb,ff,hm,hm,eA,dz,3286862512,ee,ed,cw,cV,d6,ei,db],p [j,dU,c,bt,ol,b,br,dG,e,q,bI,dC,di,z,gH] [1,dY,w,bk,bh,w,b0,h3,b5,b3,N,V,W,U,gi],p [j,iw,dU,i,f,d,br,ds,e,q,M,dC,di,g7,z] [3,fb,eA,hm,hm,ff,dz,3286862512,ee,ed,cw,cV,d6,ei,db],p [dj,d,fr,g,b,fs,c,e,q,bE,cT,cv,bt,b4,cO] [3,916496160,bS,bW,I,b8,I,bY,bX,bK,bM,bO,bS,bN,182257012],p [dj,fr,d,c,g,b,fs,e,q,bE,cT,cv,bt,b4,cO] [3,bS,916496160,I,bW,I,b8,bY,bX,bK,bM,bO,bS,bN,182257012],p [dj,c,dy,fr,g,b,fs,e,q,d,bE,cT,cv,i,b4,cO] [3,I,bS,bS,bW,I,b8,bY,bX,110954464,bK,bM,bO,bS,bN,182257012],p [b6,i,fv,d,g5,c,g,b,f,e,q,M,bg,ft,z,o] [1,261779696,108752400,gl,76513648,60116336,cA,60116336,370532096,cF,cD,ci,cf,ch,cg,135542384],p [b6,c,dH,f,i,hH,eL,b,bx,e,q,M,dq,eo,z,br] [3,I,ez,683725714,bS,195652174,dX,I,121815982,bY,bX,bK,bM,bO,bN,bW],p [b6,c,dH,f,i,eL,d,b,br,e,q,M,bg,eo,z,dV] [3,I,ez,bS,bS,b8,cB,I,bW,bY,bX,bK,bM,bO,bN,195652174],p [b6,c,fv,d,i,g,b,o,f,e,q,bI,bg,dD,z,eG] [3,I,b8,cB,b8,bW,I,dF,bS,bY,bX,bK,bM,bO,bN,19128412],p [b6,br,c,bt,bZ,b,iq,e,q,bI,bg,dD,dT,z,eG] [1,cA,52804800,301329984,gs,77416864,126052928,cF,cD,ci,cf,ch,gl,cg,10478148],p [b6,d,br,bx,i,c,bZ,b,ir,e,q,bI,bg,dD,z,eG] [3,hj,bW,bS,bS,I,dX,I,b8,bY,bX,bK,bM,bO,bN,19128412],p [b6,ep,dT,bx,d,eL,b,br,i,e,q,M,bg,dD,z,fq] [1,175248680,fM,529383464,533592034,gs,fM,cA,704632144,cF,cD,ci,cf,ch,cg,38984833],p [b6,ep,dT,bx,d,eL,b,q,br,e,i,M,bg,bj,z,hz] [1,175248680,fM,529383464,533592034,gs,fM,cD,cA,cF,704632144,ci,cf,ch,cg,30962239]]
@[reducible] def c19:List FQ.C:=[p [b6,ep,dT,bx,d,eL,b,e,br,i,q,M,bg,eo,z,f3] [1,175248680,fM,529383464,533592034,gs,fM,cF,cA,704632144,cD,ci,cf,ch,cg,30962239],p [b6,fu,bt,h,bZ,b,c,cG,e,q,ct,bU,D,br,bT] [3,cB,147672384,dn,dX,I,I,fU,bY,bX,bM,bN,bK,bW,bO],p [b6,g6,bx,i,bZ,b,c,e,q,ct,bU,D,h,br,d,bT] [3,b8,bS,bS,dX,I,I,bY,bX,bM,bN,bK,dn,bW,hj,bO],p [b6,fw,dG,dJ,bZ,b,bt,e,q,M,bg,cx,c,br,bu] [3,b8,fU,ez,dX,I,bS,bY,bX,bK,bM,bO,I,bW,bN],p [b6,bx,d5,hC,b,bZ,c,br,eJ,e,q,M,dq,b4,dr,er] [1,164467328,115243200,164467328,140443328,gs,140443328,cA,189079392,cF,cD,ci,cf,ch,cg,-12059154],p [b6,c,hD,bZ,b,bt,br,eJ,e,q,M,dq,b4,dr,er] [3,I,fU,dX,I,bS,bW,cB,bY,bX,bK,bM,bO,bN,ez],p [b6,hE,c,i,f,bZ,b,bx,br,e,q,M,dq,b4,dr,er] [3,b8,I,bS,hj,dX,I,fU,bW,bY,bX,bK,bM,bO,bN,ez],p [b6,i,d,bx,bZ,br,ds,e,q,M,bg,it,g7,z,f3] [1,fQ,232838656,fQ,fO,cA,83340496,cF,cD,ci,cf,ch,34704432,cg,eg],p [b6,hF,d,i,bx,bZ,br,ds,e,q,M,bg,eo,g7,z] [1,eg,232838656,fQ,fQ,fO,cA,83340496,cF,cD,ci,cf,ch,34704432,cg],p [b6,om,c,d,e,b,bt,dt,dl,q,bI,bg,cI,z,hI] [3,b8,I,cB,bY,I,bS,dX,h0,bX,bK,bM,bO,bN,ez],p [b6,oo,bx,dl,b,dt,e,i,f,q,bI,bg,cI,c,z,hI] [3,b8,fU,h0,I,dX,bY,bS,hj,bX,bK,bM,bO,I,bN,ez],p [b6,dU,q,bt,b,gI,dG,e,br,M,bg,cI,c,z,op] [3,dX,bX,bS,I,ez,fU,bY,bW,bK,bM,bO,I,bN,b8],p [b6,b,dU,d,gI,bt,br,e,q,M,bg,cI,c,z,iy] [3,I,dX,cB,ez,bS,bW,bY,bX,bK,bM,bO,I,bN,b8],p [b6,iw,dU,i,d,bx,br,ds,e,q,M,bg,cI,g7,z] [1,eg,fO,fQ,232838656,fQ,cA,83340496,cF,cD,ci,cf,ch,34704432,cg]]
@[reducible] def c20:List FQ.C:=[p [cX,c,iz,dR,bt,g,b,i,dS,iA,e,bE,M,cv,bj,iB,eD] [5,y,fg,16805044000,23627159808,cU,y,fg,4326383760,fg,cN,cM,cS,cL,cK,fg,-2692996965],p [b1,g8,f6,d,c,g,b,f,x,l,J,M,bg,ft,io,bD] [5,gj,bn,cR,bw,cU,bw,bn,bn,cQ,cN,cM,cS,cL,cK,dc],p [b1,c,g8,d,f,g,b,x,f6,l,J,M,bg,ft,cH,bD] [5,bw,gj,cR,bn,cU,bw,bn,bn,cQ,cN,cM,cS,cL,cK,dc],p [b1,c,dH,d,f,g,b,x,f6,l,J,M,dq,eo,cH,bD] [5,bw,677235149,cR,bn,cU,bw,bn,bn,cQ,cN,cM,cS,cL,cK,dc],p [b1,f6,bx,cy,eG,c,b,bt,hH,dT,x,J,bI,bg,dD,cH,ea] [2,et,et,315738084,138851897,1444833114,1876693778,4289931018,1466291478,431860664,576851168,269406948,210063050,137563430,58914892,44901158,493626734],p [b1,iC,c,x,fx,f,b,d,f6,l,J,bI,bg,dD,cH,e3] [5,-4830735098,bw,bn,-789345210,bn,bw,cR,bn,cQ,cN,cM,cS,cL,cK,gj],p [b1,f6,fy,f,e3,c,b,x,d,l,J,bI,bg,dD,cH,fz] [5,bn,263115070,bn,gj,bw,bw,bn,cR,cQ,cN,cM,cS,cL,cK,-4567620028],p [b1,x,e3,d,f7,f6,b,c,f,l,J,bI,bg,dD,cH,iD] [5,bn,gj,cR,cU,bn,bw,bw,bn,cQ,cN,cM,cS,cL,cK,dc],p [b1,c,h,f,i,d4,g,b,d,bQ,J,cb,eb,dm,z,cz,bD] [3,y,cP,cj,y,cq,bF,y,cl,bL,bB,2230686577,bz,bv,bC,bA,dw],p [b1,c,h,f,i,d4,g,b,d,bQ,J,bD,cm,dm,dr,cY,bo] [3,y,cP,cj,y,cq,bF,y,cl,bL,bB,dw,2339436007,bv,bC,bz,bA],p [b1,c,h,f,i,dO,g,b,d,bQ,J,bD,dm,bo,cb,d4,e4] [3,y,cP,cj,y,bz,bF,y,cl,bL,bB,dw,bv,bA,cq,cq,bC],p [b1,c,h,f,i,g,b,d,bQ,J,ct,bD,dm,D,cb,d4,dN] [3,y,cP,cj,y,bF,y,cl,bL,bB,bz,dw,bv,bA,cq,cq,bC],p [b1,c,h,f,i,d4,g,b,d,bQ,J,dk,dq,bD,z,cb,bo] [3,y,cP,cj,y,cq,bF,y,cl,bL,bB,bv,bz,dw,bC,cq,bA],p [b1,c,h,f,i,d4,g,b,d,bQ,J,dk,cm,bD,dr,cY,bo] [3,y,cP,cj,y,cq,bF,y,cl,bL,bB,bv,2339436007,dw,bC,bz,bA],p [b1,c,h,f,i,dO,g,b,d,bQ,J,dk,bD,bo,cm,d4,e4] [3,y,cP,cj,y,bz,bF,y,cl,bL,bB,bv,dw,bA,cq,cq,bC],p [b1,c,h,f,i,g,b,d,bQ,J,ct,dk,bD,D,cm,d4,dN] [3,y,cP,cj,y,bF,y,cl,bL,bB,bz,bv,dw,bA,cq,cq,bC]]
@[reducible] def c21:List FQ.C:=[p [b1,c,h,f,i,dO,g,b,d,bQ,J,bD,d4,bo,z,cb,bT] [3,y,cP,cj,y,bz,bF,y,cl,bL,bB,dw,cq,bA,bC,cq,bv],p [b1,c,h,f,i,dO,g,b,d,bQ,J,bD,d4,bo,dr,cm,bT] [3,y,cP,cj,y,bz,bF,y,cl,bL,bB,dw,cq,bA,bC,cq,bv],p [b1,c,h,f,i,ck,g,b,d,bQ,J,bD,d4,e4,cY,cz,bT] [3,y,cP,cj,y,2024341432,bF,y,cl,bL,bB,dw,cq,bC,bz,bA,bv],p [b1,c,h,f,i,g,b,d,bQ,J,ct,bD,D,bT,ck,d4,dN] [3,y,cP,cj,y,bF,y,cl,bL,bB,bz,dw,bA,bv,cq,cq,bC],p [b1,c,h,f,i,d4,g,b,d,bQ,J,ct,bD,D,z,cb,bT] [3,y,cP,cj,y,cq,bF,y,cl,bL,bB,bz,dw,bA,bC,cq,bv],p [b1,c,h,f,i,d4,g,b,d,bQ,J,ct,bD,D,dr,cm,bT] [3,y,cP,cj,y,cq,bF,y,cl,bL,bB,bz,dw,bA,bC,cq,bv],p [b1,c,h,f,i,d4,g,b,d,bQ,J,ct,e4,D,bD,ck,bT] [3,y,cP,cj,y,cq,bF,y,cl,bL,bB,bz,bC,bA,dw,cq,bv],p [b1,c,h,f,d4,d3,b,i,d,bQ,J,ct,cy,D,bT,gJ,dN] [3,y,cP,cj,cq,fS,y,y,cl,bL,bB,bz,bF,bA,bv,cq,bC],p [b1,c,f,h,d3,b,i,d,bQ,J,ct,cy,D,bT,gJ,d4,dN] [3,y,cj,cP,fS,y,y,cl,bL,bB,bz,bF,bA,bv,cq,cq,bC],p [b1,f,eM,dS,cy,f9,d3,f4,dP,J,M,bg,cx,dr,hJ,dJ] [1,fY,9217749648,ce,cd,5442903728,6061941998,fW,y,co,cn,cs,cr,cp,y,eQ],p [b1,i,g,x,iE,gK,b,bt,hK,dJ,dP,J,M,bg,cx,dr,d] [1,1192740496,cd,fR,37322304,325747888,651495776,5130600464,2132661856,245812353,-614173472,co,cn,cs,cr,cp,125411536],p [b1,fw,dG,dP,bx,dJ,d3,b,bt,x,J,M,bg,cx,dr,c,cy] [1,1216478128,514215424,-288425584,fR,13799217,493626734,928052544,2432956256,fR,co,cn,cs,cr,cp,928052544,cd],p [b1,dB,bx,dP,i,fw,d3,dJ,bQ,J,M,bg,cx,dr,dZ,cy] [1,fW,5442903728,y,7938635776,bw,6061941998,eQ,ce,co,cn,cs,cr,cp,y,cd],p [b1,x,dP,b,c,f,g,d,e4,l,J,bI,eb,cI,bD,hL] [5,bn,-5091562304,bw,bw,bn,cU,cR,cK,cQ,cN,cM,cS,cL,dc,677235149],p [b1,g,x,ds,d5,f,fA,ea,iF,d,J,bI,bg,bj,cH,e5] [1,cd,fR,y,4470596384,921260208,307086736,632834624,3472975712,3579726096,co,cn,cs,cr,cp,eQ],p [b1,eJ,x,bt,bx,dP,d3,fA,i,cy,J,bI,bg,bj,cH,e5] [1,fR,fR,5630951008,802641008,y,2349731822,928052544,514215424,cd,co,cn,cs,cr,cp,eQ]]
@[reducible] def c22:List FQ.C:=[p [b1,x,f,gL,iF,fA,g,bD,d,l,J,bI,bg,bj,cH,e5] [3,17570222544,bL,ho,25057418688,fe,bF,9758994368,30425117392,50114837376,bB,bA,bz,bv,bC,fI],p [b1,dB,i,dP,d3,d,cy,ds,bQ,J,bI,bg,bj,cH,dZ,e5] [3,-5856740848,gh,gh,fi,cl,bF,bw,bL,bB,bA,bz,bv,bC,gh,fI],p [b1,x,dP,f,fx,ds,b,d,c,l,J,M,bg,cI,bP,iC] [3,fL,hY,fL,h1,1354470298,fP,cl,fP,3318253176,bB,bA,bz,bv,bC,-731288582],p [b1,x,fy,f,ds,dP,b,d,c,l,J,M,bg,cI,bP,fz] [3,fL,cd,fL,1354470298,hY,fP,cl,fP,3318253176,bB,bA,bz,bv,bC,-573419540],p [b1,x,dP,f,ds,f7,b,d,c,l,J,M,bg,cI,bP,iD] [3,fL,hY,fL,1354470298,bF,fP,cl,fP,3318253176,bB,bA,bz,bv,bC,257681456],p [j,g8,es,d,c,g,b,f,x,e,l,M,gG,iv,bP,o] [5,247469777,r,bd,t,bi,t,r,r,be,bc,bf,b9,ba,bb,bm],p [j,c,g8,d,f,g,b,x,es,e,l,M,gG,cx,bP,o] [5,t,444314267,bd,r,bi,t,r,r,be,bc,bf,b9,ba,bb,bm],p [j,c,dH,d,f,g,b,x,es,e,l,M,fp,cx,bP,o] [5,t,gv,bd,r,bi,t,r,r,be,bc,bf,b9,ba,bb,bm],p [j,c,es,d,f,g,b,x,o,l,e,bI,hG,cx,bP,e3] [5,t,r,bd,r,bi,t,r,bm,bc,be,bf,b9,ba,bb,444314267],p [j,c,h,f,i,b2,g,b,d,e,q,cb,bJ,bj,bP,cz,o] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,711681777,V,W,U,N,bs],p [j,c,h,f,i,b2,g,b,d,e,q,o,cm,bJ,bj,z,bo] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,bs,A,V,W,U,N],p [j,c,h,f,i,g,b,d,e,q,o,bJ,bj,cb,z,b2,bo] [1,w,bq,bk,bh,b0,w,bl,b5,b3,bs,V,W,A,U,A,N],p [j,c,h,f,b2,g,b,cb,d,e,q,bu,o,bJ,bj,i,D] [1,w,bq,bk,A,b0,w,A,bl,b5,b3,U,bs,V,W,bh,N],p [j,c,h,f,i,g,b,d,e,q,bu,o,bJ,bj,cb,b2,D] [1,w,bq,bk,bh,b0,w,bl,b5,b3,U,bs,V,W,A,A,N],p [j,c,h,f,i,b2,g,b,d,e,q,o,bJ,b4,bP,cb,bo] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,bs,V,W,U,A,N],p [j,c,h,f,i,b2,g,b,d,e,q,o,cm,bJ,b4,z,bo] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,bs,A,V,W,U,N]]
@[reducible] def c23:List FQ.C:=[p [j,c,h,f,i,g,b,d,e,q,o,bJ,b4,cm,z,b2,bo] [1,w,bq,bk,bh,b0,w,bl,b5,b3,bs,V,W,A,U,A,N],p [j,c,h,f,b2,g,b,d,e,q,bu,o,bJ,b4,i,cm,D] [1,w,bq,bk,A,b0,w,bl,b5,b3,U,bs,V,W,bh,A,N],p [j,c,h,f,i,g,b,d,e,q,bu,o,bJ,b4,cm,b2,D] [1,w,bq,bk,bh,b0,w,bl,b5,b3,U,bs,V,W,A,A,N],p [j,c,h,f,i,g,b,d,e,q,o,b2,bJ,b4,bP,cb,bo] [1,w,bq,bk,bh,b0,w,bl,b5,b3,bs,A,V,W,U,A,N],p [j,c,h,f,i,g,b,d,e,q,o,b2,bJ,b4,z,cm,bo] [1,w,bq,bk,bh,b0,w,bl,b5,b3,bs,A,V,W,U,A,N],p [j,c,h,f,i,g,b,d,e,q,o,bJ,b4,cb,b2,z,bo] [1,w,bq,bk,bh,b0,w,bl,b5,b3,bs,V,W,A,A,U,N],p [j,c,h,f,b2,g,b,d,e,q,bu,o,bJ,b4,i,ck,D] [1,w,bq,bk,A,b0,w,bl,b5,b3,U,bs,V,W,bh,A,N],p [j,c,h,f,i,g,b,d,e,q,bu,o,bJ,b4,ck,b2,D] [1,w,bq,bk,bh,b0,w,bl,b5,b3,U,bs,V,W,A,A,N],p [j,c,h,f,i,b2,g,b,d,e,q,o,bJ,D,bP,cb,ca] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,bs,V,N,U,A,W],p [j,c,h,f,i,b2,g,b,d,e,q,o,bJ,D,z,cm,ca] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,bs,V,N,U,A,W],p [j,c,h,f,i,b2,g,b,d,e,q,o,bJ,D,z,ck,ca] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,bs,V,N,U,A,W],p [j,c,h,f,b2,g,b,cb,d,e,q,bu,o,bJ,D,i,ca] [1,w,bq,bk,A,b0,w,A,bl,b5,b3,U,bs,V,N,bh,W],p [j,c,h,f,g,b,cb,d,e,q,bu,o,bJ,D,i,b2,ca] [1,w,bq,bk,b0,w,A,bl,b5,b3,U,bs,V,N,bh,A,W],p [j,c,h,f,i,g,b,d,e,q,bu,o,bJ,D,cb,b2,ca] [1,w,bq,bk,bh,b0,w,bl,b5,b3,U,bs,V,N,A,A,W],p [j,c,h,f,i,b2,g,b,d,e,q,bR,o,bj,bP,cb,bo] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,V,bs,W,U,A,N],p [j,c,h,f,i,b2,g,b,d,e,q,bR,cm,o,bj,z,bo] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,V,A,bs,W,U,N]]
@[reducible] def c24:List FQ.C:=[p [j,c,h,f,i,g,b,d,e,q,bR,o,bj,cb,z,b2,bo] [1,w,bq,bk,bh,b0,w,bl,b5,b3,V,bs,W,A,U,A,N],p [j,c,h,f,b2,g,b,cb,d,e,q,bu,bR,o,bj,i,D] [1,w,bq,bk,A,b0,w,A,bl,b5,b3,U,V,bs,W,bh,N],p [j,c,h,f,i,g,b,d,e,q,bu,bR,o,bj,cb,b2,D] [1,w,bq,bk,bh,b0,w,bl,b5,b3,U,V,bs,W,A,A,N],p [j,c,h,f,i,b2,g,b,d,e,q,bR,o,b4,bP,cb,bo] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,V,bs,W,U,A,N],p [j,c,h,f,i,b2,g,b,d,e,q,bR,cm,o,b4,z,bo] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,V,A,bs,W,U,N],p [j,c,h,f,i,g,b,d,e,q,bR,o,b4,cm,z,b2,bo] [1,w,bq,bk,bh,b0,w,bl,b5,b3,V,bs,W,A,U,A,N],p [j,c,h,f,b2,g,b,d,e,q,bu,bR,o,b4,i,cm,D] [1,w,bq,bk,A,b0,w,bl,b5,b3,U,V,bs,W,bh,A,N],p [j,c,h,f,i,g,b,d,e,q,bu,bR,o,b4,cm,b2,D] [1,w,bq,bk,bh,b0,w,bl,b5,b3,U,V,bs,W,A,A,N],p [j,c,h,f,i,g,b,d,e,q,bR,b2,o,b4,bP,cb,bo] [1,w,bq,bk,bh,b0,w,bl,b5,b3,V,A,bs,W,U,A,N],p [j,c,h,f,i,g,b,d,e,q,bR,b2,o,b4,z,cm,bo] [1,w,bq,bk,bh,b0,w,bl,b5,b3,V,A,bs,W,U,A,N],p [j,c,h,f,i,g,b,d,e,q,bR,o,b4,cm,b2,z,bo] [1,w,bq,bk,bh,b0,w,bl,b5,b3,V,bs,W,A,A,U,N],p [j,c,h,f,b2,g,b,d,e,q,bu,bR,o,b4,i,ck,D] [1,w,bq,bk,A,b0,w,bl,b5,b3,U,V,bs,W,bh,A,N],p [j,c,h,f,i,g,b,d,e,q,bu,bR,o,b4,ck,b2,D] [1,w,bq,bk,bh,b0,w,bl,b5,b3,U,V,bs,W,A,A,N],p [j,c,h,f,i,b2,g,b,d,e,q,bR,o,D,bP,cb,ca] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,V,bs,N,U,A,W],p [j,c,h,f,i,b2,g,b,d,e,q,bR,o,D,z,cm,ca] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,V,bs,N,U,A,W],p [j,c,h,f,i,b2,g,b,d,e,q,bR,o,D,z,ck,ca] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,V,bs,N,U,A,W]]
@[reducible] def c25:List FQ.C:=[p [j,c,h,f,i,g,b,d,e,q,bu,bR,o,D,cm,b2,ca] [1,w,bq,bk,bh,b0,w,bl,b5,b3,U,V,bs,N,A,A,W],p [j,c,h,f,i,g,b,d,e,q,o,b2,bo,bj,bP,cb,bG] [1,w,bq,bk,bh,b0,w,bl,b5,b3,bs,A,N,W,U,A,V],p [j,c,h,f,i,g,b,d,e,q,o,b2,bo,bj,z,cm,bG] [1,w,bq,bk,bh,b0,w,bl,b5,b3,bs,A,N,W,U,A,V],p [j,c,h,f,i,ck,g,b,d,e,q,o,b2,bj,z,cz,bG] [1,w,bq,bk,bh,711681777,b0,w,bl,b5,b3,bs,A,W,U,N,V],p [j,c,h,f,b2,g,b,cb,d,e,q,bu,o,D,bj,i,bG] [1,w,bq,bk,A,b0,w,A,bl,b5,b3,U,bs,N,W,bh,V],p [j,c,h,f,i,g,b,d,e,q,bu,o,D,bj,cb,b2,bG] [1,w,bq,bk,bh,b0,w,bl,b5,b3,U,bs,N,W,A,A,V],p [j,c,h,f,i,g,b,d,e,q,o,b2,bo,b4,bP,cb,bG] [1,w,bq,bk,bh,b0,w,bl,b5,b3,bs,A,N,W,U,A,V],p [j,c,h,f,i,g,b,d,e,q,o,b2,bo,b4,z,cm,bG] [1,w,bq,bk,bh,b0,w,bl,b5,b3,bs,A,N,W,U,A,V],p [j,c,h,f,i,ck,g,b,d,e,q,o,b2,b4,z,cz,bG] [1,w,bq,bk,bh,711681777,b0,w,bl,b5,b3,bs,A,W,U,N,V],p [j,c,h,f,i,g,b,d,e,q,bu,o,D,b4,cm,b2,bG] [1,w,bq,bk,bh,b0,w,bl,b5,b3,U,bs,N,W,A,A,V],p [j,c,h,f,i,g,b,d,e,q,bu,o,D,b4,ck,b2,bG] [1,w,bq,bk,bh,b0,w,bl,b5,b3,U,bs,N,W,A,A,V],p [j,c,h,f,i,b2,g,b,d,e,q,o,ca,D,bP,cb,bG] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,bs,W,N,U,A,V],p [j,c,h,f,i,b2,g,b,d,e,q,o,ca,D,z,cm,bG] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,bs,W,N,U,A,V],p [j,c,h,f,i,b2,g,b,d,e,q,o,ca,D,z,ck,bG] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,bs,W,N,U,A,V],p [j,c,h,f,i,g,b,d,e,q,bu,o,ca,D,ck,b2,bG] [1,w,bq,bk,bh,b0,w,bl,b5,b3,U,bs,W,N,A,A,V],p [j,c,h,f,i,b2,g,b,d,e,q,o,D,bj,bP,cb,bG] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,bs,N,W,U,A,V]]
@[reducible] def c26:List FQ.C:=[p [j,c,h,f,i,b2,g,b,d,e,q,o,D,bj,z,cm,bG] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,bs,N,W,U,A,V],p [j,c,h,f,i,b2,g,b,d,e,q,o,D,bj,z,ck,bG] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,bs,N,W,U,A,V],p [j,c,h,f,i,b2,g,b,d,e,q,o,D,b4,bP,cb,bG] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,bs,N,W,U,A,V],p [j,c,h,f,i,b2,g,b,d,e,q,o,D,b4,z,cm,bG] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,bs,N,W,U,A,V],p [j,c,h,f,i,b2,g,b,d,e,q,o,D,b4,z,ck,bG] [1,w,bq,bk,bh,A,b0,w,bl,b5,b3,bs,N,W,U,A,V],p [j,c,h,f,i,b2,bZ,b,d,e,q,bu,br,ca,D,g9,bG] [1,w,bq,bk,bh,A,dY,w,bl,b5,b3,U,b0,W,N,A,V],p [j,c,f,h,bZ,b,i,d,e,q,bu,br,ca,D,g9,b2,bG] [1,w,bk,bq,dY,w,bh,bl,b5,b3,U,b0,W,N,A,A,V],p [j,c,f,bZ,b,i,d,e,q,bu,br,ca,D,g9,b2,h,bG] [1,w,bk,dY,w,bh,bl,b5,b3,U,b0,W,N,A,A,bq,V],p [j,bV,c,x,f,l,g,b,e,o,gK,bI,ox,cx,z,e3] [5,h2,2343967744,1768183872,7951871232,1020307936,bi,8527655104,be,bm,bd,bf,b9,ba,bb,gv],p [j,f,c,eM,x,f4,bZ,g4,br,bx,b,M,f0,bj,bV,z,dJ] [9,18431703808,7725292768,20591677952,gm,bc,2924623848,57993156034560,510480648,4730520352,7725292768,884905335,fd,354320082,-2570546208,107319438,597307559],p [j,f,eM,e,br,f9,bZ,f4,bV,q,M,f0,bj,hJ,z,dJ] [1,6292660160,8582141504,b5,b0,4817442688,5475153384,bl,dp,b3,N,V,W,dp,U,fa],p [j,i,g,e,f4,gK,b,bt,hK,dJ,bV,q,M,f0,bj,z,f9] [1,383659808,b0,b5,141913352,476455384,952910768,4386838624,1336570576,209554911,-476455384,b3,N,V,W,U,238480000],p [j,dB,bx,bV,i,fw,bZ,dJ,e,q,M,f0,bj,dZ,z,br] [1,1475217472,4817442688,dp,7106924032,t,5475153384,fa,b5,b3,N,V,W,dp,U,b0],p [j,x,bV,b,c,f,g,d,o,e,l,bI,dC,di,bP,hL] [5,r,h2,t,t,r,bi,bd,bm,be,bc,bf,b9,ba,bb,gv],p [j,d,q,e0,bt,bZ,bV,br,ds,e,bI,eY,cI,z,e5] [3,ff,ed,ev,8595795648,eA,4297897824,dz,gm,ee,cw,cV,d6,db,hW],p [j,dB,i,bV,bZ,d,br,ds,e,q,bI,eY,cI,dZ,z,e5] [3,-2865265216,ev,ev,eA,dQ,dz,t,ee,ed,cw,cV,d6,ev,db,hW]]
@[reducible] def c27:List FQ.C:=[p [j,q,e0,bt,bZ,bV,br,ds,e,d,M,gA,cx,bP,f3] [3,ed,ev,8595795648,eA,4297897824,dz,gm,ee,ff,cw,cV,d6,db,fb],p [j,dB,i,bV,bZ,d,br,ds,e,q,M,gA,cx,dZ,bP,f3] [3,-2865265216,ev,ev,eA,dQ,dz,t,ee,ed,cw,cV,d6,ev,db,fb],p [j,x,bV,f,dl,iG,b,d,c,e,l,M,dC,di,z,dt] [5,r,h2,r,hZ,gv,t,bd,t,be,bc,bf,b9,ba,bb,-5239101624],p [j,c,x,dl,bV,f,b,dt,d,e,l,bI,dC,di,z,hI] [5,t,r,hZ,h2,r,t,-5239101624,bd,be,bc,bf,b9,ba,bb,gv],p [j,dl,f,dt,ea,e0,bt,bx,g4,bV,M,dC,di,x,z,dW] [3,hX,ff,eA,b3,2717905712,16735858640,862799504,e1,6868444032,cw,cV,d6,d0,db,fb],p [j,bV,iH,dl,gL,bt,dt,i,e0,e,q,M,dC,di,z,dW] [5,11013031584,4718618816,hZ,434375136,31463300800,12402141384,868750272,3526218816,32216277897360,2142121840,bf,b9,ba,bb,1814077125],p [j,dl,bV,dt,ea,e0,hy,bt,hM,e,q,M,dC,di,z,dW] [9,-510480648,20605332096,16661511912,3855819312,8153717136,2130220304,57496740944,862799504,57989300215248,3855819312,884905335,fd,354320082,107319438,3265338825],p [j,bt,dt,f,bx,e0,dl,bV,e,q,M,dC,di,fB,z,dW] [3,13736888064,eA,ff,4718618816,4003178816,hX,9438990240,ee,ed,cw,cV,d6,gm,db,fb],p [j,dl,bV,dt,e0,d,bx,fB,bt,e,q,M,dC,di,z,dW] [3,hX,9438990240,eA,4003178816,ff,5141092416,gm,13736888064,ee,ed,cw,cV,d6,db,fb],p [j,bV,f,dl,dt,hN,i,bx,e,q,M,dC,di,dZ,z,dW] [1,dp,1475217472,-56720072,5475153384,t,8582141504,4817442688,b5,b3,N,V,W,dp,U,362815425],p [j,x,fC,f,gI,bV,b,d,c,e,l,M,dC,di,z,dU] [15,14580082656,bi,14580082656,2711485761,-14580082656,16307434272,9275531040,16307434272,96655260057600,30887516928,1474842225,459514320,590533470,178865730,-15433704512],p [j,oz,fC,f,bV,dU,bx,i,e,q,bI,dC,di,dZ,z,gH] [3,16307434272,b0,4425652416,6868444032,16482180224,14452328064,25746424512,ee,ed,cw,cV,d6,6868444032,db,hW],p [j,x,bV,f,ds,f7,b,d,c,e,l,M,dC,di,z,hO] [3,1469890792,-1469890792,1469890792,1807657174,dz,2176892550,dQ,2176892550,e1,1839126168,cw,cV,d6,db,81049280],p [dj,d,gC,iA,g,bt,i,e,q,iz,bE,cT,cv,iB,b4,eD] [1,ey,bH,I,cA,eV,I,cF,cD,I,ci,cf,ch,I,cg,-113402244],p [b6,g8,es,d,c,g,b,f,x,e,l,M,bg,ft,z,o] [5,35247788,b8,d7,bH,dd,bH,b8,b8,da,cW,d9,dh,d8,de,dv],p [b6,es,bx,ea,dT,o,b,bt,c,g,q,e,bI,bg,dD,z,hH] [1,42070168,42070168,42070168,3813344,2177920,98373160,175434632,94559816,cA,cD,cF,ci,cf,ch,cg,62868888]]
@[reducible] def c28:List FQ.C:=[p [b6,dt,c,x,dl,f,b,d,es,e,l,bI,bg,dD,z,e3] [5,-460343906,bH,b8,-64614290,b8,bH,d7,b8,da,cW,d9,dh,d8,de,35247788],p [b6,es,fC,f,e3,c,b,x,d,e,l,bI,bg,dD,z,dU] [15,h4,dd,h4,105743364,h9,h9,h4,369180960,9384920678400,2895396672,83000340,162410580,40112970,24593205,-1316417428],p [b6,x,e3,d,f7,es,b,c,f,e,l,bI,bg,dD,z,hO] [5,b8,35247788,d7,dd,b8,bH,bH,b8,da,cW,d9,dh,d8,de,dv],p [b6,c,h,f,i,b2,g,b,d,e,q,cb,eb,dm,o,cz,bU] [3,I,dn,bS,b8,cC,bW,I,cB,bY,bX,184785356,bM,bO,dF,bK,bN],p [b6,c,h,f,i,b2,g,b,d,e,q,bU,cm,dm,o,cY,bo] [3,I,dn,bS,b8,cC,bW,I,cB,bY,bX,bN,168903308,bO,dF,bM,bK],p [b6,c,h,f,i,dO,g,b,d,e,q,bU,dm,cb,o,b2,bo] [3,I,dn,bS,b8,bM,bW,I,cB,bY,bX,bN,bO,cC,dF,cC,bK],p [b6,c,h,f,i,g,b,d,e,q,ct,bU,dm,cb,o,b2,D] [3,I,dn,bS,b8,bW,I,cB,bY,bX,bM,bN,bO,cC,dF,cC,bK],p [b6,c,h,f,i,b2,g,b,d,e,q,dk,dq,bU,o,cb,bo] [3,I,dn,bS,b8,cC,bW,I,cB,bY,bX,bO,bM,bN,dF,cC,bK],p [b6,c,h,f,i,b2,g,b,d,e,q,dk,cm,bU,o,cY,bo] [3,I,dn,bS,b8,cC,bW,I,cB,bY,bX,bO,168903308,bN,dF,bM,bK],p [b6,c,h,f,i,ck,g,b,d,e,q,dk,b2,bU,o,cz,cY] [3,I,dn,bS,b8,152303240,bW,I,cB,bY,bX,bO,cC,bN,dF,bK,bM],p [b6,c,h,f,i,g,b,d,e,q,ct,dk,bU,cm,o,b2,D] [3,I,dn,bS,b8,bW,I,cB,bY,bX,bM,bO,bN,cC,dF,cC,bK],p [b6,c,h,f,i,dO,g,b,d,e,q,bU,b2,bo,o,cb,bT] [3,I,dn,bS,b8,bM,bW,I,cB,bY,bX,bN,cC,bK,dF,cC,bO],p [b6,c,h,f,i,dO,g,b,d,e,q,bU,b2,bo,o,cm,bT] [3,I,dn,bS,b8,bM,bW,I,cB,bY,bX,bN,cC,bK,dF,cC,bO],p [b6,c,h,f,i,ck,g,b,d,e,q,bU,b2,cY,o,cz,bT] [3,I,dn,bS,b8,152303240,bW,I,cB,bY,bX,bN,cC,bM,dF,bK,bO],p [b6,c,h,f,i,g,b,d,e,q,ct,bU,D,ck,o,b2,bT] [3,I,dn,bS,b8,bW,I,cB,bY,bX,bM,bN,bK,cC,dF,cC,bO],p [b6,c,h,f,i,b2,g,b,d,e,q,ct,bU,D,o,cb,bT] [3,I,dn,bS,b8,cC,bW,I,cB,bY,bX,bM,bN,bK,dF,cC,bO]]
@[reducible] def c29:List FQ.C:=[p [b6,c,h,f,i,b2,g,b,d,e,q,ct,bU,D,o,cm,bT] [3,I,dn,bS,b8,cC,bW,I,cB,bY,bX,bM,bN,bK,dF,cC,bO],p [b6,c,h,f,i,b2,g,b,d,e,q,ct,bU,D,o,ck,bT] [3,I,dn,bS,b8,cC,bW,I,cB,bY,bX,bM,bN,bK,dF,cC,bO],p [b6,c,h,f,i,b2,bZ,b,d,e,q,ct,bU,D,g9,br,bT] [3,I,dn,bS,b8,cC,dX,I,cB,bY,bX,bM,bN,bK,cC,bW,bO],p [b6,c,f,h,bZ,b,i,d,e,q,ct,bU,D,g9,br,b2,bT] [3,I,bS,dn,dX,I,b8,cB,bY,bX,bM,bN,bK,cC,bW,cC,bO],p [b6,f,c,eM,x,f4,bZ,g4,br,bx,b,M,bg,cx,bV,dJ,bu] [9,1332548992,819224032,1930264448,145908192,cW,329539638,5630952407040,116305722,743623648,819224032,49800204,97446348,24067782,-145908192,39136142,14755923],p [b6,f,eM,e,br,f9,bZ,f4,bV,q,M,bg,cx,hJ,dJ,bu] [1,eV,867860096,cF,cA,537749312,hn,gl,I,cD,ci,cf,ch,I,fJ,cg],p [b6,i,f9,e,iE,gK,b,bt,hK,dJ,bV,q,M,bg,cx,g,bu] [1,92937824,24024000,cF,16369144,40981208,81962416,447072608,174900240,23051678,-40981208,cD,ci,cf,ch,cA,cg],p [b6,dB,bx,bV,i,fw,bZ,dJ,e,q,M,bg,cx,dZ,br,bu] [1,73248128,537749312,I,794611968,bH,hn,fJ,cF,cD,ci,cf,ch,I,cA,cg],p [b6,x,bV,b,c,f,g,d,bU,e,l,bI,eb,cI,o,hL] [5,b8,-402770848,bH,bH,b8,dd,d7,de,da,cW,d9,dh,d8,dv,75360758],p [b6,x,bV,f,dl,iG,b,d,c,e,l,M,bg,cI,z,dt] [5,b8,-402770848,b8,-64614290,75360758,bH,d7,bH,da,cW,d9,dh,d8,de,-460343906],p [b6,dl,dG,dt,ea,e0,bt,bx,g4,bV,M,bg,cI,x,z,dW] [3,h0,134390400,623571858,cD,281180688,1711402160,bX,fc,770587968,bK,bM,bO,dg,bN,123491958],p [b6,bV,oA,dl,iH,bt,dt,oB,e,q,M,bg,cI,z,dW] [1,h5,232250592,gf,409317984,482566112,325902214,h5,cF,cD,ci,cf,ch,cg,eg],p [b6,bV,gL,dl,hN,bt,dt,dG,i,e,q,M,bg,cI,z,dW] [1,h5,h5,gf,177067392,eV,325902214,24024000,I,cF,cD,ci,cf,ch,cg,eg],p [b6,dl,dt,i,bt,e0,ea,bV,hM,e,q,M,bg,cI,z,dW] [3,h0,623571858,65275568,1902107152,281180688,bX,770587968,69114832,bY,bX,bK,bM,bO,bN,123491958],p [b6,bt,dt,dG,bx,e0,dl,bV,e,q,M,bg,cI,fB,z,dW] [1,513725312,fO,44796800,97272128,118044928,gf,ey,cF,cD,ci,cf,ch,dg,cg,eg],p [b6,dl,bV,dt,e0,i,bx,fB,bt,e,q,M,bg,cI,z,dW] [1,gf,ey,fO,118044928,44796800,142068928,dg,468928512,cF,cD,ci,cf,ch,cg,eg]]
@[reducible] def c30:List FQ.C:=[p [b6,bV,f,dl,dt,hN,i,bx,e,q,M,bg,cI,dZ,z,dW] [1,I,73248128,gf,hn,bH,867860096,537749312,cF,cD,ci,cf,ch,I,cg,eg],p [b6,bV,fC,bt,oC,eM,oD,ea,gI,e,q,M,bg,cI,d,z] [6,-220041532,25845716,3665984640,148266680,1541175936,1761217468,220041532,193320451,3753822363168,145908192,33200136,64964232,16045188,295939064,9837282],p [b6,fC,x,dZ,f,dU,bV,b,c,dB,e,d,M,bg,cI,z,oE] [15,dd,243180320,-965132224,h4,-1316417428,-1208312544,h9,h9,cW,9384920678400,369180960,83000340,162410580,40112970,24593205,226082274],p [b6,d,dU,i,iy,bV,dB,br,e,q,M,bg,cI,dZ,z,oF] [1,gl,hn,I,bH,I,eV,cA,cF,cD,ci,cf,ch,I,cg,eg],p [b6,dU,e0,bt,ea,bV,bx,b,gH,br,e,q,bI,eb,cI,z,c] [1,118263686,65728896,435490208,41116832,156069856,41116832,33597600,-24365186,cA,cF,cD,ci,cf,ch,cg,33597600],p [b6,dB,dU,i,bV,ds,d,br,e,q,bI,eb,cI,dZ,z,gH] [1,-138817728,fO,gu,gu,187453792,gl,cA,cF,cD,ci,cf,ch,gu,cg,fJ],p [b6,x,bV,f,ds,f7,b,d,c,e,l,M,bg,cI,z,br] [3,121085296,-121085296,121085296,150721516,35051918,246983916,cB,246983916,fc,217347696,bK,bM,bO,bN,3716656]]
@[reducible] def c31:List FQ.C:=[p [b1,h,f,c,du,g,b,d,x,l,J,cc,eb,dm,z,df,bD] [5,dx,bn,bw,cE,cU,bw,cR,bn,cQ,cN,747732951,cS,cL,cK,cM,dc],p [b1,h,f,c,du,g,b,d,x,l,J,bD,cu,dm,dr,dE,bo] [5,dx,bn,bw,cE,cU,bw,cR,bn,cQ,cN,dc,928982001,cL,cK,cS,cM],p [b1,h,f,c,ck,g,b,d,cZ,l,J,bD,hP,dm,cY,cz,e4] [5,dx,bn,bw,403824376,cU,bw,cR,bn,cQ,cN,dc,cE,cL,cS,cM,cK],p [b1,c,h,f,dO,g,b,x,d,l,J,bD,du,dm,bo,cc,e4] [5,bw,dx,bn,cS,cU,bw,bn,cR,cQ,cN,dc,cE,cL,cM,cE,cK],p [b1,h,f,c,cG,du,g,b,d,x,l,J,bD,dm,dE,df,dN] [3,hp,eT,eU,h8,hl,bF,eU,cl,eT,hh,bB,hk,bv,bz,bA,bC],p [b1,c,h,f,du,g,b,x,d,l,J,ct,bD,dm,D,cc,dN] [5,bw,dx,bn,cE,cU,bw,bn,cR,cQ,cN,cS,dc,cL,cM,cE,cK],p [b1,h,f,c,du,g,b,d,x,l,J,dk,dq,bD,z,cc,bo] [5,dx,bn,bw,cE,cU,bw,cR,bn,cQ,cN,cL,cS,dc,cK,cE,cM],p [b1,h,f,c,du,g,b,d,x,l,J,dk,cu,bD,dr,dE,bo] [5,dx,bn,bw,cE,cU,bw,cR,bn,cQ,cN,cL,928982001,dc,cK,cS,cM],p [b1,h,f,c,ck,g,b,d,cZ,l,J,dk,hP,bD,cY,cz,e4] [5,dx,bn,bw,403824376,cU,bw,cR,bn,cQ,cN,cL,cE,dc,cS,cM,cK],p [b1,c,h,f,dO,g,b,x,d,l,J,dk,du,bD,bo,cu,e4] [5,bw,dx,bn,cS,cU,bw,bn,cR,cQ,cN,cL,cE,dc,cM,cE,cK],p [b1,h,f,c,cG,du,g,b,d,x,l,J,dk,bD,dE,df,dN] [3,hp,eT,eU,h8,hl,bF,eU,cl,eT,hh,bB,bv,hk,bz,bA,bC],p [b1,c,h,f,du,g,b,x,d,l,J,ct,dk,bD,D,cu,dN] [5,bw,dx,bn,cE,cU,bw,bn,cR,cQ,cN,cS,cL,dc,cM,cE,cK],p [b1,h,f,c,dO,g,b,d,x,l,J,bD,du,bo,z,cc,bT] [5,dx,bn,bw,cS,cU,bw,cR,bn,cQ,cN,dc,cE,cM,cK,cE,cL],p [b1,h,f,c,dO,g,b,d,x,l,J,bD,du,bo,dr,cu,bT] [5,dx,bn,bw,cS,cU,bw,cR,bn,cQ,cN,dc,cE,cM,cK,cE,cL],p [b1,h,f,c,ck,g,b,d,cZ,l,J,bD,hP,e4,cY,cz,bT] [5,dx,bn,bw,403824376,cU,bw,cR,bn,cQ,cN,dc,cE,cK,cS,cM,cL],p [b1,h,f,c,cG,du,g,b,d,x,l,J,bD,dE,bT,df,dN] [3,hp,eT,eU,h8,hl,bF,eU,cl,eT,hh,bB,hk,bz,bv,bA,bC]]
@[reducible] def c32:List FQ.C:=[p [b1,c,h,f,du,g,b,x,d,l,J,ct,bD,D,bT,dK,dN] [5,bw,dx,bn,cE,cU,bw,bn,cR,cQ,cN,cS,dc,cM,cL,cE,cK],p [b1,h,f,c,du,g,b,d,x,l,J,ct,bD,D,z,cc,bT] [5,dx,bn,bw,cE,cU,bw,cR,bn,cQ,cN,cS,dc,cM,cK,cE,cL],p [b1,h,f,c,du,g,b,d,x,l,J,ct,bD,D,dr,cu,bT] [5,dx,bn,bw,cE,cU,bw,cR,bn,cQ,cN,cS,dc,cM,cK,cE,cL],p [b1,h,f,c,du,g,b,d,x,l,J,ct,e4,D,bD,dK,bT] [5,dx,bn,bw,cE,cU,bw,cR,bn,cQ,cN,cS,cK,cM,dc,cE,cL],p [b1,c,h,f,du,g,b,x,d,l,J,cG,bD,dE,bT,df,dN] [3,eU,hp,eT,hl,bF,eU,eT,cl,hh,bB,h8,hk,bz,bv,bA,bC],p [b1,c,h,f,i,d4,d,b,fx,bQ,J,eN,eO,cY,gJ,cz,f8,eF] [3,y,cP,cj,y,hb,cl,y,h1,bL,bB,bv,bC,bz,1624520944,bA,gn,bF],p [b1,hB,fD,bt,eO,hA,b,fu,eZ,J,fE,fx,c,cY,eN,f8,bx,eF] [1,ha,cn,6249032878,cp,338757920,17307988,817589890,411260564,co,113682873,-157869042,17307988,cs,cr,bv,403752770,cd],p [b1,c,fD,f,eO,h,b,i,d,bQ,J,fE,fx,iI,cY,eN,f8,eF] [3,y,bA,cj,bC,cP,y,y,cl,bL,bB,hg,h1,hb,bz,bv,cq,bF],p [b1,fD,g6,bx,i,fE,h,b,c,bQ,J,iJ,fx,hR,dE,gM,d,eF] [3,bA,bn,cj,cj,gn,cP,y,y,bL,bB,hg,h1,bC,bz,bv,gq,bF],p [b1,c,fy,f,i,d4,h,b,d,bQ,J,eN,eO,cY,gJ,cz,f8,fz] [3,y,cd,cj,y,hb,cP,y,cl,bL,bB,bv,bC,bz,1624520944,bA,gn,i0],p [b1,hB,fD,bt,fy,eO,b,fu,eZ,J,fE,hA,c,cY,eN,f8,bx,fz] [1,ha,cn,6249032878,52623014,cp,17307988,817589890,411260564,co,113682873,338757920,17307988,cs,cr,bv,403752770,-105246028],p [b1,c,fD,f,fy,eO,b,i,d,bQ,J,fE,h,iI,cY,eN,f8,fz] [3,y,bA,cj,cd,bC,y,y,cl,bL,bB,hg,cP,hb,bz,bv,cq,i0],p [b1,fD,g6,bx,i,fE,hR,b,c,bQ,J,iJ,h,fy,dE,gM,d,fz] [3,bA,bn,cj,cj,gn,bC,y,y,bL,bB,hg,cP,cd,bz,bv,gq,i0],p [b1,c,h,f,f7,d4,b,d,bQ,J,eN,eO,cY,cG,cz,f8,fu] [3,y,cP,1842520416,bF,656143194,y,864856440,bL,bB,bv,bC,bz,2872386968,bA,gn,376654920],p [b1,cy,oH,oI,d3,bx,dG,cZ,bt,oJ,J,bI,bg,bj,cH,oK,e5] [3,bF,648957564,ho,fi,eu,388943936,eu,17570222544,648957564,bB,bA,bz,bv,bC,2928370424,fI],p [b1,dP,dG,bt,eJ,d3,cy,i,gN,gO,J,bI,bg,bj,cH,gL,e5] [1,1247866024,451439632,fY,2113142776,3566209950,cd,y,432638376,432638376,co,cn,cs,cr,cp,1247866024,eQ]]
@[reducible] def c33:List FQ.C:=[p [b1,dP,cy,ea,d3,d,hM,fA,gN,gO,J,bI,bg,bj,cH,bt,e5] [3,ho,bF,eu,fi,260013628,648957564,2928370424,eu,eu,bB,bA,bz,bv,bC,20815010364,fI],p [b1,i,fB,dP,bx,d3,fA,cy,bt,gN,gO,J,bI,bg,bj,cH,e5] [3,388943936,bL,ec,5580604448,fi,4226285552,bF,14585448352,eu,eu,bB,bA,bz,bv,bC,fI],p [b1,i,cy,bt,dP,d3,bx,fB,fA,gN,gO,J,bI,bg,bj,cH,e5] [3,388943936,bF,14585448352,ec,fi,5580604448,bL,4226285552,eu,eu,bB,bA,bz,bv,bC,fI],p [j,h,f,c,b7,g,b,d,x,e,l,cc,bJ,bj,bP,df,o] [5,bp,r,t,B,bi,t,bd,r,be,bc,eB,b9,ba,bb,bf,bm],p [j,h,f,c,b7,g,b,d,x,e,l,o,cu,bJ,bj,z,bo] [5,bp,r,t,B,bi,t,bd,r,be,bc,bm,B,b9,ba,bb,bf],p [j,h,f,c,ck,g,b,d,cZ,e,l,o,e6,bJ,bj,z,cz] [5,bp,r,t,eB,bi,t,bd,r,be,bc,bm,B,b9,ba,bb,bf],p [j,c,h,f,g,b,x,d,e,l,o,b7,bJ,bj,cc,z,bo] [5,t,bp,r,bi,t,r,bd,be,bc,bm,B,b9,ba,B,bb,bf],p [j,h,f,c,g,b,d,x,e,l,bu,o,bJ,bj,cc,b7,D] [5,bp,r,t,bi,t,bd,r,be,bc,bb,bm,b9,ba,B,B,bf],p [j,c,h,f,b7,g,b,x,d,e,l,bu,o,bJ,bj,cc,D] [5,t,bp,r,B,bi,t,r,bd,be,bc,bb,bm,b9,ba,B,bf],p [j,h,f,c,b7,g,b,d,x,e,l,o,bJ,b4,bP,cc,bo] [5,bp,r,t,B,bi,t,bd,r,be,bc,bm,b9,ba,bb,B,bf],p [j,h,f,c,b7,g,b,d,x,e,l,o,cu,bJ,b4,z,bo] [5,bp,r,t,B,bi,t,bd,r,be,bc,bm,B,b9,ba,bb,bf],p [j,h,f,c,ck,g,b,d,cZ,e,l,o,e6,bJ,b4,z,cz] [5,bp,r,t,eB,bi,t,bd,r,be,bc,bm,B,b9,ba,bb,bf],p [j,c,h,f,g,b,x,d,e,l,o,b7,bJ,b4,cu,z,bo] [5,t,bp,r,bi,t,r,bd,be,bc,bm,B,b9,ba,B,bb,bf],p [j,h,f,c,g,b,d,x,e,l,bu,o,bJ,b4,cu,b7,D] [5,bp,r,t,bi,t,bd,r,be,bc,bb,bm,b9,ba,B,B,bf],p [j,c,h,f,b7,g,b,x,d,e,l,bu,o,bJ,b4,cu,D] [5,t,bp,r,B,bi,t,r,bd,be,bc,bb,bm,b9,ba,B,bf],p [j,h,f,c,g,b,d,x,e,l,o,b7,bJ,b4,bP,cc,bo] [5,bp,r,t,bi,t,bd,r,be,bc,bm,B,b9,ba,bb,B,bf]]
@[reducible] def c34:List FQ.C:=[p [j,h,f,c,g,b,d,x,e,l,o,b7,bJ,b4,z,cu,bo] [5,bp,r,t,bi,t,bd,r,be,bc,bm,B,b9,ba,bb,B,bf],p [j,c,h,f,ck,g,b,cZ,d,e,l,o,e6,bJ,b4,cz,z] [5,t,bp,r,eB,bi,t,r,bd,be,bc,bm,B,b9,ba,bf,bb],p [j,c,h,f,g,b,x,d,e,l,o,b7,bJ,b4,cc,z,bo] [5,t,bp,r,bi,t,r,bd,be,bc,bm,B,b9,ba,B,bb,bf],p [j,h,f,c,g,b,d,x,e,l,bu,o,bJ,b4,dK,b7,D] [5,bp,r,t,bi,t,bd,r,be,bc,bb,bm,b9,ba,B,B,bf],p [j,c,h,f,b7,g,b,x,d,e,l,bu,o,bJ,b4,dK,D] [5,t,bp,r,B,bi,t,r,bd,be,bc,bb,bm,b9,ba,B,bf],p [j,h,f,c,b7,g,b,d,x,e,l,o,bJ,D,bP,cc,ca] [5,bp,r,t,B,bi,t,bd,r,be,bc,bm,b9,bf,bb,B,ba],p [j,h,f,c,b7,g,b,d,x,e,l,o,bJ,D,z,cu,ca] [5,bp,r,t,B,bi,t,bd,r,be,bc,bm,b9,bf,bb,B,ba],p [j,h,f,c,b7,g,b,d,x,e,l,o,bJ,D,z,dK,ca] [5,bp,r,t,B,bi,t,bd,r,be,bc,bm,b9,bf,bb,B,ba],p [j,h,f,c,g,b,d,x,e,l,bu,o,bJ,D,cc,b7,ca] [5,bp,r,t,bi,t,bd,r,be,bc,bb,bm,b9,bf,B,B,ba],p [j,c,h,f,g,b,x,d,e,l,bu,o,bJ,D,cc,b7,ca] [5,t,bp,r,bi,t,r,bd,be,bc,bb,bm,b9,bf,B,B,ba],p [j,c,h,f,b7,g,b,x,d,e,l,bu,o,bJ,D,cc,ca] [5,t,bp,r,B,bi,t,r,bd,be,bc,bb,bm,b9,bf,B,ba],p [j,h,f,c,b7,g,b,d,x,e,l,bR,o,bj,bP,cc,bo] [5,bp,r,t,B,bi,t,bd,r,be,bc,b9,bm,ba,bb,B,bf],p [j,h,f,c,b7,g,b,d,x,e,l,bR,cu,o,bj,z,bo] [5,bp,r,t,B,bi,t,bd,r,be,bc,b9,B,bm,ba,bb,bf],p [j,h,f,c,ck,g,b,d,cZ,e,l,bR,e6,o,bj,z,cz] [5,bp,r,t,eB,bi,t,bd,r,be,bc,b9,B,bm,ba,bb,bf],p [j,c,h,f,g,b,x,d,e,l,bR,b7,o,bj,cc,z,bo] [5,t,bp,r,bi,t,r,bd,be,bc,b9,B,bm,ba,B,bb,bf],p [j,h,f,c,g,b,d,x,e,l,bu,bR,o,bj,cc,b7,D] [5,bp,r,t,bi,t,bd,r,be,bc,bb,b9,bm,ba,B,B,bf]]
@[reducible] def c35:List FQ.C:=[p [j,c,h,f,b7,g,b,x,d,e,l,bu,bR,o,bj,cc,D] [5,t,bp,r,B,bi,t,r,bd,be,bc,bb,b9,bm,ba,B,bf],p [j,h,f,c,b7,g,b,d,x,e,l,bR,o,b4,bP,cc,bo] [5,bp,r,t,B,bi,t,bd,r,be,bc,b9,bm,ba,bb,B,bf],p [j,h,f,c,b7,g,b,d,x,e,l,bR,cu,o,b4,z,bo] [5,bp,r,t,B,bi,t,bd,r,be,bc,b9,B,bm,ba,bb,bf],p [j,h,f,c,ck,g,b,d,cZ,e,l,bR,e6,o,b4,z,cz] [5,bp,r,t,eB,bi,t,bd,r,be,bc,b9,B,bm,ba,bb,bf],p [j,c,h,f,g,b,x,d,e,l,bR,b7,o,b4,cu,z,bo] [5,t,bp,r,bi,t,r,bd,be,bc,b9,B,bm,ba,B,bb,bf],p [j,h,f,c,g,b,d,x,e,l,bu,bR,o,b4,cu,b7,D] [5,bp,r,t,bi,t,bd,r,be,bc,bb,b9,bm,ba,B,B,bf],p [j,c,h,f,b7,g,b,x,d,e,l,bu,bR,o,b4,cu,D] [5,t,bp,r,B,bi,t,r,bd,be,bc,bb,b9,bm,ba,B,bf],p [j,h,f,c,g,b,d,x,e,l,bR,b7,o,b4,bP,cc,bo] [5,bp,r,t,bi,t,bd,r,be,bc,b9,B,bm,ba,bb,B,bf],p [j,h,f,c,g,b,d,x,e,l,bR,b7,o,b4,z,cu,bo] [5,bp,r,t,bi,t,bd,r,be,bc,b9,B,bm,ba,bb,B,bf],p [j,c,h,f,ck,g,b,cZ,d,e,l,bR,e6,o,b4,cz,z] [5,t,bp,r,eB,bi,t,r,bd,be,bc,b9,B,bm,ba,bf,bb],p [j,h,f,c,g,b,d,x,e,l,bu,bR,o,b4,dK,b7,D] [5,bp,r,t,bi,t,bd,r,be,bc,bb,b9,bm,ba,B,B,bf],p [j,c,h,f,b7,g,b,x,d,e,l,bu,bR,o,b4,dK,D] [5,t,bp,r,B,bi,t,r,bd,be,bc,bb,b9,bm,ba,B,bf],p [j,h,f,c,b7,g,b,d,x,e,l,bR,o,D,bP,cc,ca] [5,bp,r,t,B,bi,t,bd,r,be,bc,b9,bm,bf,bb,B,ba],p [j,h,f,c,b7,g,b,d,x,e,l,bR,o,D,z,cu,ca] [5,bp,r,t,B,bi,t,bd,r,be,bc,b9,bm,bf,bb,B,ba],p [j,h,f,c,b7,g,b,d,x,e,l,bR,o,D,z,dK,ca] [5,bp,r,t,B,bi,t,bd,r,be,bc,b9,bm,bf,bb,B,ba],p [j,h,f,c,cG,b7,bZ,b,d,x,e,l,bu,bR,br,df,ca] [3,fK,e7,e2,go,cw,gp,e2,dQ,e7,e1,g0,db,cV,dz,cw,d6]]
@[reducible] def c36:List FQ.C:=[p [j,c,h,f,b7,bZ,b,x,d,e,l,bu,bR,br,df,cG,ca] [3,e2,fK,e7,cw,gp,e2,e7,dQ,e1,g0,db,cV,dz,cw,go,d6],p [j,c,h,f,b7,g,b,x,d,e,l,bu,bR,o,D,cu,ca] [5,t,bp,r,B,bi,t,r,bd,be,bc,bb,b9,bm,bf,B,ba],p [j,h,f,c,g,b,d,x,e,l,o,b7,bo,bj,bP,cc,bG] [5,bp,r,t,bi,t,bd,r,be,bc,bm,B,bf,ba,bb,B,b9],p [j,h,f,c,g,b,d,x,e,l,o,b7,bo,bj,z,cu,bG] [5,bp,r,t,bi,t,bd,r,be,bc,bm,B,bf,ba,bb,B,b9],p [j,h,f,c,ck,g,b,d,cZ,e,l,o,e6,bj,z,cz,bG] [5,bp,r,t,eB,bi,t,bd,r,be,bc,bm,B,ba,bb,bf,b9],p [j,h,f,c,g,b,d,x,e,l,bu,o,D,bj,cc,b7,bG] [5,bp,r,t,bi,t,bd,r,be,bc,bb,bm,bf,ba,B,B,b9],p [j,c,h,f,b7,g,b,x,d,e,l,bu,o,D,bj,cc,bG] [5,t,bp,r,B,bi,t,r,bd,be,bc,bb,bm,bf,ba,B,b9],p [j,h,f,c,g,b,d,x,e,l,o,b7,bo,b4,bP,cc,bG] [5,bp,r,t,bi,t,bd,r,be,bc,bm,B,bf,ba,bb,B,b9],p [j,h,f,c,g,b,d,x,e,l,o,b7,bo,b4,z,cu,bG] [5,bp,r,t,bi,t,bd,r,be,bc,bm,B,bf,ba,bb,B,b9],p [j,h,f,c,ck,g,b,d,cZ,e,l,o,e6,b4,z,cz,bG] [5,bp,r,t,eB,bi,t,bd,r,be,bc,bm,B,ba,bb,bf,b9],p [j,h,f,c,cG,b7,bZ,b,d,x,e,l,bu,br,b4,df,bG] [3,fK,e7,e2,go,cw,gp,e2,dQ,e7,e1,g0,db,dz,d6,cw,cV],p [j,c,h,f,b7,g,b,x,d,e,l,bu,o,D,b4,cu,bG] [5,t,bp,r,B,bi,t,r,bd,be,bc,bb,bm,bf,ba,B,b9],p [j,c,h,f,b7,g,b,x,d,e,l,bu,o,D,b4,dK,bG] [5,t,bp,r,B,bi,t,r,bd,be,bc,bb,bm,bf,ba,B,b9],p [j,h,f,c,b7,g,b,d,x,e,l,o,ca,D,bP,cc,bG] [5,bp,r,t,B,bi,t,bd,r,be,bc,bm,ba,bf,bb,B,b9],p [j,h,f,c,b7,g,b,d,x,e,l,o,ca,D,z,cu,bG] [5,bp,r,t,B,bi,t,bd,r,be,bc,bm,ba,bf,bb,B,b9],p [j,h,f,c,b7,g,b,d,x,e,l,o,ca,D,z,dK,bG] [5,bp,r,t,B,bi,t,bd,r,be,bc,bm,ba,bf,bb,B,b9]]
@[reducible] def c37:List FQ.C:=[p [j,h,f,c,cG,b7,bZ,b,d,x,e,l,bu,br,ca,df,bG] [3,fK,e7,e2,go,cw,gp,e2,dQ,e7,e1,g0,db,dz,d6,cw,cV],p [j,c,h,f,b7,bZ,b,x,d,e,l,bu,br,ca,df,cG,bG] [3,e2,fK,e7,cw,gp,e2,e7,dQ,e1,g0,db,dz,d6,cw,go,cV],p [j,c,h,f,b7,g,b,x,d,e,l,bu,o,ca,D,dK,bG] [5,t,bp,r,B,bi,t,r,bd,be,bc,bb,bm,ba,bf,B,b9],p [j,h,f,c,b7,g,b,d,x,e,l,o,D,bj,bP,cc,bG] [5,bp,r,t,B,bi,t,bd,r,be,bc,bm,bf,ba,bb,B,b9],p [j,h,f,c,b7,g,b,d,x,e,l,o,D,bj,z,cu,bG] [5,bp,r,t,B,bi,t,bd,r,be,bc,bm,bf,ba,bb,B,b9],p [j,h,f,c,b7,g,b,d,x,e,l,o,D,bj,z,dK,bG] [5,bp,r,t,B,bi,t,bd,r,be,bc,bm,bf,ba,bb,B,b9],p [j,h,f,c,b7,g,b,d,x,e,l,o,D,b4,bP,cc,bG] [5,bp,r,t,B,bi,t,bd,r,be,bc,bm,bf,ba,bb,B,b9],p [j,h,f,c,b7,g,b,d,x,e,l,o,D,b4,z,cu,bG] [5,bp,r,t,B,bi,t,bd,r,be,bc,bm,bf,ba,bb,B,b9],p [j,h,f,c,b7,g,b,d,x,e,l,o,D,b4,z,dK,bG] [5,bp,r,t,B,bi,t,bd,r,be,bc,bm,bf,ba,bb,B,b9],p [b6,h,f,c,b7,g,b,d,x,e,l,cc,eb,dm,o,df,bU] [5,dA,b8,bH,cJ,dd,bH,d7,b8,da,cW,73025932,dh,d8,dv,d9,de],p [b6,h,f,c,b7,g,b,d,x,e,l,bU,cu,dm,o,dE,bo] [5,dA,b8,bH,cJ,dd,bH,d7,b8,da,cW,de,46555852,d8,dv,dh,d9],p [b6,h,f,c,ck,g,b,d,cZ,e,l,bU,e6,dm,o,cz,cY] [5,dA,b8,bH,18889072,dd,bH,d7,b8,da,cW,de,cJ,d8,dv,d9,dh],p [b6,c,h,f,dO,g,b,x,d,e,l,bU,b7,dm,cc,o,bo] [5,bH,dA,b8,dh,dd,bH,b8,d7,da,cW,de,cJ,d8,cJ,dv,d9],p [b6,h,f,c,cG,b7,g,b,d,x,e,l,bU,dm,o,df,dE] [3,gg,ew,ef,75556288,fX,bW,ef,cB,ew,fc,gr,bN,bO,h7,bK,bM],p [b6,c,h,f,b7,g,b,x,d,e,l,ct,bU,dm,cc,o,D] [5,bH,dA,b8,cJ,dd,bH,b8,d7,da,cW,dh,de,d8,cJ,dv,d9],p [b6,h,f,c,b7,g,b,d,x,e,l,dk,dq,bU,o,cc,bo] [5,dA,b8,bH,cJ,dd,bH,d7,b8,da,cW,d8,dh,de,dv,cJ,d9]]
@[reducible] def c38:List FQ.C:=[p [b6,h,f,c,b7,g,b,d,x,e,l,dk,cu,bU,o,dE,bo] [5,dA,b8,bH,cJ,dd,bH,d7,b8,da,cW,d8,46555852,de,dv,dh,d9],p [b6,h,f,c,ck,g,b,d,cZ,e,l,dk,e6,bU,o,cz,cY] [5,dA,b8,bH,18889072,dd,bH,d7,b8,da,cW,d8,cJ,de,dv,d9,dh],p [b6,h,f,c,cG,b7,g,b,d,x,e,l,dk,bU,o,df,dE] [3,gg,ew,ef,75556288,fX,bW,ef,cB,ew,fc,gr,bO,bN,h7,bK,bM],p [b6,c,h,f,b7,g,b,x,d,e,l,ct,dk,bU,cu,o,D] [5,bH,dA,b8,cJ,dd,bH,b8,d7,da,cW,dh,d8,de,cJ,dv,d9],p [b6,h,f,c,dO,g,b,d,x,e,l,bU,b7,bo,o,cc,bT] [5,dA,b8,bH,dh,dd,bH,d7,b8,da,cW,de,cJ,d9,dv,cJ,d8],p [b6,h,f,c,dO,g,b,d,x,e,l,bU,b7,bo,o,cu,bT] [5,dA,b8,bH,dh,dd,bH,d7,b8,da,cW,de,cJ,d9,dv,cJ,d8],p [b6,h,f,c,ck,g,b,d,cZ,e,l,bU,e6,cY,o,cz,bT] [5,dA,b8,bH,18889072,dd,bH,d7,b8,da,cW,de,cJ,dh,dv,d9,d8],p [b6,h,f,c,cG,b7,g,b,d,x,e,l,bU,dE,o,df,bT] [3,gg,ew,ef,75556288,fX,bW,ef,cB,ew,fc,gr,bN,bM,h7,bK,bO],p [b6,c,h,f,b7,g,b,x,d,e,l,ct,bU,D,dK,o,bT] [5,bH,dA,b8,cJ,dd,bH,b8,d7,da,cW,dh,de,d9,cJ,dv,d8],p [b6,h,f,c,b7,g,b,d,x,e,l,ct,bU,D,o,cc,bT] [5,dA,b8,bH,cJ,dd,bH,d7,b8,da,cW,dh,de,d9,dv,cJ,d8],p [b6,h,f,c,b7,g,b,d,x,e,l,ct,bU,D,o,cu,bT] [5,dA,b8,bH,cJ,dd,bH,d7,b8,da,cW,dh,de,d9,dv,cJ,d8],p [b6,h,f,c,b7,g,b,d,x,e,l,ct,bU,D,o,dK,bT] [5,dA,b8,bH,cJ,dd,bH,d7,b8,da,cW,dh,de,d9,dv,cJ,d8],p [b6,c,h,f,b7,g,b,x,d,e,l,cG,bU,dE,df,o,bT] [3,ef,gg,ew,fX,bW,ef,ew,cB,fc,gr,75556288,bN,bM,bK,h7,bO],p [b6,c,h,f,i,b2,d,b,br,e,q,eN,cG,cY,cz,fF,gP,dV] [3,I,dn,292599864,146299932,fX,cB,I,bW,bY,bX,bO,256470916,bM,bK,bN,24067782,85481190]]
@[reducible] def c39:List FQ.C:=[p [b1,h,f,c,du,x,b,d,cy,l,J,gQ,eb,dE,hR,df,oM,eF] [5,dx,bn,bw,831028886,bn,bw,cR,cU,cQ,cN,cL,262543104,81365471,cK,cM,441861690,4830735098],p [b1,cy,h,f,d4,iK,c,b,i,d,l,J,gM,cG,eP,gR,oN,cZ,eF] [1,cd,446151540,1228346944,bv,218714398,1123529880,1123529880,176744676,fW,1759296024,co,cr,62346772,cn,cs,cp,874857592,1032726634],p [b1,cy,h,f,d4,iK,c,b,i,d,l,J,cY,eO,eP,gQ,gR,cZ,eF] [7,1105083294,3372447868,8598428608,525086208,1624520944,7989402704,7989402704,1050172416,2896859840,13437314064,942924318,210778102,157154053,735220675,206202122,270693903,dw,7603167070],p [j,c,h,f,i,b2,d,b,dl,e,q,gS,cG,gT,cz,gb,fF,gP,dV] [1,w,bq,1075853900,537926950,N,bl,w,-56720072,b5,b3,W,1082082234,V,N,cV,U,78737796,179663204],p [j,c,fC,f,i,b2,h,b,d,e,q,gS,cG,gT,cz,gb,fF,gP,dU] [3,dp,b0,fT,1613780850,cw,225177588,dp,dQ,ee,ed,d6,3246246702,cV,cw,fd,db,gk,-482269540],p [j,c,h,f,i,f7,b2,b,d,e,q,gS,cG,gT,cz,gb,fF,gP,hO] [1,w,bq,1075853900,537926950,b0,N,w,bl,b5,b3,W,1082082234,V,N,cV,U,78737796,122943132],p [b6,h,f,c,b7,x,b,d,br,e,l,gQ,eb,dE,df,iL,iM,dV] [5,dA,b8,bH,60579742,b8,bH,d7,dd,da,cW,d8,21223898,32912962,d9,de,40112970,460343906],p [b6,br,h,f,b2,fG,c,b,i,d,e,l,gM,cG,gR,cZ,gU,eP,dV] [3,bW,gg,292599864,24067782,fX,ef,ef,48135564,cB,fc,gr,bO,27420724,bM,ew,bN,bK,281809926],p [b6,br,h,f,b2,fG,c,b,i,d,e,l,cY,eP,gQ,cZ,fF,gR,dV] [7,90460006,388062008,682733016,42447796,128235458,770326808,770326808,84895592,172284448,4379629649920,1198373048,42447796,38733492,18719386,512941832,11476829,33343808,712397942]]
@[reducible] def c40:List FQ.C:=[p [j,h,f,c,b7,x,b,d,br,e,l,hS,bI,gV,df,oO,iL,iM,dV] [5,bp,r,t,361803588,r,t,bd,bi,be,bc,ba,129810487,b9,361803588,459514320,bb,393688980,5239101624],p [j,br,h,f,b2,fG,c,b,i,d,e,l,oP,cG,eP,oQ,cZ,gU,hT,dV] [3,dz,1641662476,fT,fd,cw,hc,hc,551417184,dQ,e1,3803635788,cV,767398148,cw,d6,2124727332,db,gk,2663716944],p [j,br,h,f,b2,fG,c,b,i,d,e,l,iO,eP,cG,gV,cZ,gU,hT,dV] [3,dz,1746983020,fT,gk,cw,hd,hd,472426776,dQ,e1,4277578236,d6,cw,583087196,cV,2282708148,db,fd,2821697760],p [j,br,h,f,b2,fG,c,b,i,d,e,l,iO,cG,gV,oR,cZ,gU,eP,dV] [3,dz,fK,fT,gk,cw,e2,e2,1023843960,dQ,e1,g0,d6,1869727292,cV,fd,e7,db,cw,1718863392],p [j,br,h,f,b2,fG,c,b,i,d,e,l,eP,gV,hS,hT,cZ,fF,cz,dV] [7,397040504,4853743308,7530977300,259620974,979803303,7506287604,7506287604,519241948,4328581152,45105788026880,13479539060,428638731,214440016,275582286,643320048,6492493404,83470674,259620974,7750135832],p [j,br,h,f,b7,c,b,i,d,e,l,gT,cG,df,gS,x,iP,gb,dV] [3,dz,1641662476,fT,531181833,hc,hc,551417184,dQ,e1,3803635788,cV,767398148,cw,d6,2124727332,db,fd,2663716944],p [j,br,h,f,b7,c,b,i,d,e,l,hS,df,cG,oS,x,iP,gb,dV] [3,dz,1746983020,fT,570677037,hd,hd,472426776,dQ,e1,4277578236,d6,cw,583087196,cV,2282708148,db,gk,2821697760]]
end _F959_0
private theorem _k0:FQ.allOk 1 _F959_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F959_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F959_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 3 _F959_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 3 _F959_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 3 _F959_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 3 _F959_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 5 _F959_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 6 _F959_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 7 _F959_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 8 _F959_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 9 _F959_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 14 _F959_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 14 _F959_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 14 _F959_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 14 _F959_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 15 _F959_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 15 _F959_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 15 _F959_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 15 _F959_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _F959_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 16 _F959_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 16 _F959_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 16 _F959_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 16 _F959_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 16 _F959_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 16 _F959_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 16 _F959_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 16 _F959_0.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 16 _F959_0.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 16 _F959_0.c30=true:=by decide +kernel
private theorem _k31:FQ.allOk 17 _F959_0.c31=true:=by decide +kernel
private theorem _k32:FQ.allOk 17 _F959_0.c32=true:=by decide +kernel
private theorem _k33:FQ.allOk 17 _F959_0.c33=true:=by decide +kernel
private theorem _k34:FQ.allOk 17 _F959_0.c34=true:=by decide +kernel
private theorem _k35:FQ.allOk 17 _F959_0.c35=true:=by decide +kernel
private theorem _k36:FQ.allOk 17 _F959_0.c36=true:=by decide +kernel
private theorem _k37:FQ.allOk 17 _F959_0.c37=true:=by decide +kernel
private theorem _k38:FQ.allOk 17 _F959_0.c38=true:=by decide +kernel
private theorem _k39:FQ.allOk 18 _F959_0.c39=true:=by decide +kernel
private theorem _k40:FQ.allOk 19 _F959_0.c40=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem trialCases73aux:MixRules62 .aux 32 ⟨2495732048,2495732048,-6722017600,1800908220,1560100580,-3361008800,-694823828,0,157869042,2947171680,0,0,-1228346944,134703474,105031525,68781715,29457446⟩ 22450579:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k9:=h.q.he.2;have p0:=h.q.hv.1;have p2:=h.q.hc;have p3:=h.q.hL;have p4:=h.q.hi;have p7:=h.q.hX;have r0:=h.cz;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,t6,w1,m5⟩|⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6⟩
  ·rcases (Narrow73.zero0 mix t0 (by decide)) with ⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4,x5⟩
   ·exact FQ.g14 _k12 0 t0 erz ezr p2 un r0 t6 w1 m5 t4
   ·exact FQ.g14 _k12 1 t0 erz ezr p2 un t6 w1 m5 x5 t4
  ·rcases (Narrow73.zero1 mix t0 (by decide)) with ⟨y4,y6⟩|⟨y4,y6,y8⟩
   ·exact FQ.g14 _k12 2 erz p2 ezr un r0 p3 p7 t6 y6 t0
   ·exact FQ.g14 _k12 3 y6 erz p2 ezr un p3 p7 t6 y8 t0
  ·rcases (Narrow73.zero2 mix t0 (by decide)) with ⟨y4,y6⟩
   ·exact FQ.g14 _k12 4 un p2 erz ezr r0 p3 p7 t6 y6 t0
  ·rcases (Narrow73.zero3 mix t0 (by decide)) with ⟨y4,y6⟩
   ·exact FQ.g14 _k12 5 un p2 erz ezr r0 p3 p7 t6 y6 t0
  ·rcases (Narrow73.zero4 mix t0 (by decide)) with ⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with y1|y1
     ·exact False.elim (FQ.f6 _k8 0 y1 p0 kwz ez t0)
     ·rcases h.uCases with y5|⟨y5,w0,w9,w7,m4⟩
      ·rcases h.zeros60 with ⟨t3,m0⟩|⟨t3,m0⟩|⟨t3,m0,m8,x4⟩|⟨t3,m0,m8,x4⟩|⟨t3,m0,m8,x4⟩|⟨t3,m0,m8,x4⟩|⟨t3,m0,m8,x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with t7|t7
        ·exact False.elim (FQ.f2 _k1 0 t7 y5 t3)
        ·rcases step53 k (0) with t8|t8
         ·rcases step53 r (8) with w4|w4
          ·exact FQ.g14 _k12 6 y1 kz p2 y0 uk w4 r0 p3 y6 t6 y8 t0
          ·exact FQ.g14 _k12 7 y5 r3 ez w4 p2 r2 p0 t8 r0 p3 y6 t6 y8 y4
         ·exact FQ.g14 _k12 8 p4 k9 y1 p2 y0 y5 t8 r0 p3 y6 t6 y8 t0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with t7|t7
        ·exact FQ.g16 _k20 0 r3 ay y1 y0 p2 r2 p4 y5 m0 r0 p3 y6 t6 y8 t7 y4
        ·rcases step53 k (0) with t8|t8
         ·rcases step53 r (8) with w4|w4
          ·exact FQ.g14 _k12 9 y1 w4 p2 y0 uk r0 p3 y6 t6 y8 kz t0
          ·exact FQ.g14 _k12 10 p0 r3 ez w4 p2 r2 t8 y5 r0 p3 y6 t6 y8 y4
         ·exact FQ.g14 _k12 11 p4 y1 p2 t8 y0 y5 r0 p3 y6 t6 y8 ez t0
       ·exact FQ.g15 _k16 0 k9 m0 p2 r2 m8 r3 y5 r0 p3 y6 t6 y8 y0 t0
       ·exact FQ.g15 _k16 1 m0 k9 r3 p2 r2 m8 y5 r0 p3 y6 t6 y8 y0 t0
       ·exact FQ.g15 _k16 0 k9 m0 p2 r2 m8 r3 y5 r0 p3 y6 t6 y8 y0 t0
       ·exact FQ.g15 _k16 2 k9 r3 m0 p2 r2 m8 y5 r0 p3 y6 t6 y8 y0 t0
       ·exact FQ.g15 _k16 2 k9 r3 m0 p2 r2 m8 y5 r0 p3 y6 t6 y8 y0 t0
      ·exact FQ.g14 _k12 12 k9 y1 p2 m4 y0 r0 p3 y6 t6 y8 um t0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y0
     rcases h.neg hz with y1|⟨y1,t9⟩
     ·exact FQ.g14 _k12 13 y1 r3 ez p4 p2 r2 uv y0 r0 p3 y6 t6 y8 t0
     ·exact FQ.g14 _k12 14 kz ez t9 p4 p2 uv y0 r0 p3 y6 t6 y8 t0
   ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with y1|y1
     ·exact False.elim (FQ.f6 _k8 1 p0 kwz ez y1 t0)
     ·rcases h.uCases with y5|⟨y5,w0,w9,w7,m4⟩
      ·exact FQ.g14 _k12 15 y6 r3 y1 y0 p2 r2 y5 p3 p7 t6 y8 k9 y4
      ·exact FQ.g14 _k13 0 y6 k9 y1 p2 m4 y0 p3 p7 t6 y8 um t0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y0
     exact FQ.g14 _k13 1 y6 kz ez p4 p2 uv kwz y0 p3 p7 t6 y8 t0
   ·exact FQ.g14 _k13 2 ez kwz p2 p4 kz uk r0 p3 p7 t6 y6 uv y4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k9:=h.q.he.2;have p1:=h.q.hv.2;have p2:=h.q.hc;have p3:=h.q.hL;have p4:=h.q.hi;have p7:=h.q.hX;have r0:=h.cz;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6,w1⟩|⟨t0,t6,w1⟩|⟨t0,t6⟩
  ·rcases costs53 mix hp with ⟨y4,y6⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·rcases hf with y0|y0
    ·exact FQ.g15 _k16 3 h.q.hK y0 k9 p4 r3 p2 r2 p1 r0 p3 p7 t6 y6 uv hg
    ·exact FQ.g16 _k20 1 t0 y0 k9 r3 p2 r2 p1 av un r0 p3 p7 t6 y6 hg
   ·rcases hf with y0|y0
    ·exact FQ.g15 _k16 4 r3 y4 k9 p4 p1 p2 r2 y0 uv r0 p3 p7 t6 y8 hg
    ·exact FQ.g16 _k20 2 r3 t0 k9 p1 p2 r2 av y0 un r0 p3 p7 t6 y8 hg
   ·exact False.elim (FQ.f3 _k3 2 t0 y4)
   ·exact False.elim (FQ.f3 _k3 3 t0 y4)
  ·rcases costs53 mix hp with ⟨y4,y6⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·exact False.elim (FQ.f3 _k3 4 t0 y4)
   ·rcases h.far1 hg more t0 with y0|y0
    ·rcases hf with y1|y1
     ·exact FQ.g15 _k16 5 r3 t0 p1 p4 p2 r2 k9 y1 uv r0 p3 y0 t6 y8 hg
     ·exact FQ.g16 _k20 3 r3 t0 k9 p1 p2 r2 av y1 un r0 p3 y0 t6 y8 hg
    ·exact FQ.g15 _k16 6 r3 t0 p1 p4 gr k9 r2 cm uv r0 p3 p7 t6 y8 y0
   ·exact False.elim (FQ.f3 _k2 8 t0 y4)
   ·exact False.elim (FQ.f3 _k2 12 t0 y4)
  ·rcases costs53 mix hp with ⟨y4,y6⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·exact False.elim (FQ.f3 _k3 5 y4 t0)
   ·exact False.elim (FQ.f3 _k3 6 y6 t0)
   ·rcases hf with y0|y0
    ·exact FQ.g15 _k16 7 r3 y0 k9 p4 p2 r2 hg p1 uv r0 y6 p7 w1 y8 t0
    ·rcases step53 r (33) with y1|y1
     ·rcases h.vCases with y5|⟨y5,w0,w9,w7,m4,m9⟩
      ·exact FQ.g16 _k20 4 y0 ie cm t0 r3 r2 y5 her ef av r0 y6 p7 w1 y8 h.q.ha
      ·exact False.elim (FQ.f5 _k7 0 w7 y0 w0 y4 hg y1)
     ·rcases h.bucket hg with y5|⟨y5,w0⟩|⟨y5,w0⟩|⟨y5,w0⟩
      ·rcases h.vCases with t3|⟨t3,m0,m8,x4,u0,u1⟩
       ·exact FQ.g15 _k16 8 cm r3 t3 y5 r2 ef y1 r0 y6 p7 w1 y8 um t0
       ·rcases splitGap53 h.q.hp (by decide) (16) with t7|t7
        ·exact False.elim (FQ.f2 _k1 1 t7 k9 y1)
        ·exact FQ.g15 _k16 9 k9 cm ie p4 r3 y5 r2 t7 uv r0 y6 p7 w1 y8 t0
      ·exact FQ.g16 _k20 5 y5 r3 av w0 p1 r2 k9 y0 un r0 y6 p7 w1 y8 y4
      ·exact FQ.g16 _k20 6 y0 w0 p1 y4 r3 r2 av k9 un r0 y6 p7 w1 y8 y5
      ·exact FQ.g16 _k20 7 av y4 k9 w0 y0 r2 r3 p1 un r0 y6 p7 w1 y8 y5
   ·exact FQ.g15 _k16 10 hw ef ie k9 gr r2 cm p4 uv r0 p3 p7 w1 y6 y4
  ·rcases costs53 mix hp with ⟨y4,y6⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·exact False.elim (FQ.f3 _k3 7 y4 t0)
   ·exact False.elim (FQ.f3 _k3 8 y6 t0)
   ·exact False.elim (FQ.f3 _k3 9 y4 t0)
   ·exact FQ.g15 _k16 11 hw ef ie k9 gr r2 cm uv p4 r0 p3 p7 w1 y6 t0
  ·rcases costs53 mix hp with ⟨y4,y6⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·exact False.elim (FQ.f3 _k3 10 y4 t0)
   ·exact False.elim (FQ.f3 _k3 11 y6 t0)
   ·exact False.elim (FQ.f3 _k3 12 y4 t0)
   ·exact FQ.g15 _k16 12 hw ef ie k9 gr r2 uv cm p4 r0 p3 p7 t6 y6 t0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k9:=h.q.he.2;have p1:=h.q.hv.2;have p2:=h.q.hc;have p4:=h.q.hi;have r0:=h.cz;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with t2|t2
  ·specialize eqn2 t2
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn t2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn2 with ⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩
    ·rcases nu2 with y0|y0
     ·exact FQ.g17 _k31 0 hk p1 r3 y0 p2 r2 k9 av un r0 y4 hX wax1 y6 lmu2 hg
     ·exact FQ.g16 _k20 8 r3 hk p1 p4 y0 p2 r2 k9 uv r0 y4 hX wax1 y6 lmu2 hg
    ·rcases nu2 with y0|y0
     ·exact FQ.g17 _k31 1 hk p1 r3 y0 p2 r2 k9 av un r0 hg y4 wax1 t4 xmu2 y6
     ·exact FQ.g16 _k20 9 r3 hk p1 p4 y0 p2 r2 k9 uv r0 hg y4 wax1 t4 xmu2 y6
    ·rcases nu2 with y0|y0
     ·exact FQ.g17 _k31 2 hk p1 r3 y4 p2 r2 k9 av un r0 hg y0 wax1 xmu2 lmu2 t4
     ·rcases nu with y1|y1
      ·exact FQ.g17 _k31 3 r3 hk p1 y8 p2 r2 av k9 un r0 hg y1 wax1 y6 wax0 t4
      ·exact FQ.g16 _k20 10 r3 hk p1 p4 y8 p2 r2 k9 uv r0 hg wax1 y6 wax0 y1 t4
    ·rcases nu2 with y0|y0
     ·exact FQ.g17 _k31 4 hk p1 r3 rv y0 p2 r2 k9 av un r0 hg wax1 xmu2 lmu2 y8
     ·rcases nu with y1|y1
      ·exact FQ.g17 _k31 5 r3 hk p1 y1 p2 r2 av k9 un r0 y6 hg wax1 y4 wax0 y8
      ·exact FQ.g16 _k20 11 r3 hk p1 p4 p2 r2 k9 uv r0 y6 hg wax1 y4 wax0 y1 y8
   ·rcases eqn2 with ⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩
    ·rcases nu2 with y0|y0
     ·exact FQ.g17 _k31 6 hk p1 r3 y0 p2 r2 k9 av un r0 wax3 wax2 hg y6 y4 wax1
     ·exact FQ.g16 _k20 12 r3 hk p1 p4 y0 p2 r2 k9 uv r0 wax3 wax2 hg y6 y4 wax1
    ·rcases nu2 with y0|y0
     ·exact FQ.g17 _k31 7 hk p1 r3 y0 p2 r2 k9 av un r0 wax3 y4 hg t4 xmu2 wax1
     ·exact FQ.g16 _k20 13 r3 hk p1 p4 y0 p2 r2 k9 uv r0 wax3 y4 hg t4 xmu2 wax1
    ·rcases nu2 with y0|y0
     ·exact FQ.g17 _k31 8 hk p1 r3 y4 p2 r2 k9 av un r0 wax3 y0 hg xmu2 lmu2 t4
     ·rcases nu with y1|y1
      ·exact FQ.g17 _k31 9 r3 hk p1 y8 p2 r2 av k9 un r0 wax3 y1 hg wax1 wax0 t4
      ·exact FQ.g16 _k20 14 r3 hk p1 p4 y8 p2 r2 k9 uv r0 wax3 hg wax1 wax0 y1 t4
    ·rcases nu2 with y0|y0
     ·exact FQ.g17 _k31 10 hk p1 r3 rv y0 p2 r2 k9 av un r0 wax3 hg xmu2 lmu2 y8
     ·rcases nu with y1|y1
      ·exact FQ.g17 _k31 11 r3 hk p1 y1 p2 r2 av k9 un r0 y6 wax3 hg y4 wax0 y8
      ·exact FQ.g16 _k20 15 r3 hk p1 p4 p2 r2 k9 uv r0 y6 wax3 hg y4 wax0 y1 y8
   ·rcases eqn2 with ⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩
    ·rcases nu2 with y0|y0
     ·exact FQ.g17 _k31 12 hk p1 r3 wax2 p2 r2 k9 av un r0 hg y0 wax1 y6 y4 wax3
     ·exact FQ.g16 _k21 0 r3 hk p1 p4 wax2 p2 r2 k9 uv r0 hg y0 wax1 y6 y4 wax3
    ·rcases nu2 with y0|y0
     ·exact FQ.g17 _k31 13 hk p1 r3 wax2 p2 r2 k9 av un r0 hg y0 wax1 t4 y4 wax3
     ·exact FQ.g16 _k21 1 r3 hk p1 p4 wax2 p2 r2 k9 uv r0 hg y0 wax1 t4 y4 wax3
    ·rcases nu2 with y0|y0
     ·exact FQ.g17 _k31 14 hk p1 r3 y4 p2 r2 k9 av un r0 hg y0 t4 xmu2 lmu2 wax3
     ·exact FQ.g16 _k21 2 r3 hk p1 p4 y4 p2 r2 k9 uv r0 hg y0 t4 xmu2 lmu2 wax3
    ·rcases nu2 with y0|y0
     ·exact FQ.g17 _k31 15 hk p1 r3 rv y0 p2 r2 k9 av un r0 hg xmu2 wax3 lmu2 y8
     ·rcases nu with y1|y1
      ·exact FQ.g17 _k32 0 r3 hk p1 y1 p2 r2 av k9 un r0 y6 hg y4 wax3 wax0 y8
      ·exact FQ.g16 _k21 3 r3 hk p1 p4 p2 r2 k9 uv r0 y6 hg y4 wax3 wax0 y1 y8
   ·rcases eqn2 with ⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩
    ·rcases nu2 with y0|y0
     ·exact FQ.g17 _k32 1 hk p1 r3 y0 p2 r2 k9 av un r0 wax1 hg wax0 y6 y4 wax2
     ·exact FQ.g16 _k21 4 r3 hk p1 p4 y0 p2 r2 k9 uv r0 wax1 hg wax0 y6 y4 wax2
    ·rcases nu2 with y0|y0
     ·exact FQ.g17 _k32 2 hk p1 r3 y0 p2 r2 k9 av un r0 wax1 hg wax0 t4 y4 wax2
     ·exact FQ.g16 _k21 5 r3 hk p1 p4 y0 p2 r2 k9 uv r0 wax1 hg wax0 t4 y4 wax2
    ·rcases nu2 with y0|y0
     ·exact FQ.g17 _k32 3 hk p1 r3 y0 p2 r2 k9 av un r0 wax1 t4 wax0 hg y4 wax2
     ·exact FQ.g16 _k21 6 r3 hk p1 p4 y0 p2 r2 k9 uv r0 wax1 t4 wax0 hg y4 wax2
    ·rcases nu2 with y0|y0
     ·exact FQ.g17 _k31 15 hk p1 r3 rv y0 p2 r2 k9 av un r0 hg xmu2 wax2 lmu2 y8
     ·rcases nu with y1|y1
      ·exact FQ.g17 _k32 4 r3 hk p1 y1 p2 r2 av k9 un r0 rv hg xmu wax2 lmu y8
      ·rcases h.vCases with y5|⟨y5,w0,w9,w7,m4,m9⟩
       ·exact FQ.g15 _k16 13 ie h.q.hs re y5 t2 uk ur r0 wax1 cm wax0 wax2 h.q.hr y8
       ·have vr:=hv y5
        rcases nearDiv53 nuq2 with t3|⟨t3,m0⟩
        ·exact FQ.g16 _k21 7 r3 hk p1 y0 t2 r2 p4 k9 uv r0 wax1 cm wax0 wax2 t3 y8
        ·rcases nearDiv53 nuq with t7|⟨t7,m6⟩
         ·exact FQ.g16 _k21 8 r3 p1 hk t2 r2 p4 k9 uv r0 wax1 cm wax0 wax2 t7 y1 y8
         ·rcases splitGap53 h.q.hp (by decide) (0) with t8|t8
          ·exact False.elim (FQ.f2 _k1 2 vr k9 t8)
          ·exact FQ.g15 _k16 14 t8 ie p4 t2 r2 r3 uv r0 wax1 cm wax0 wax2 hk k9 y8
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y4|y4
   ·rcases nu with y0|y0
    ·exact FQ.g18 _k39 0 hk p1 r3 y4 av r2 k9 cm un r0 y hX xmu2 y2 lmu2 y0 t2
    ·exact FQ.g18 _k39 1 cm hk p1 y0 y4 r3 r2 p4 k9 un r0 y rv lmu2 xmu2 y2 av t2
   ·rcases nu with y0|y0
    ·exact FQ.g18 _k39 2 cm hk p1 y4 y0 r3 r2 p4 k9 un r0 xmu2 y2 lmu y xmu av t2
    ·rcases h.bucket hg with y1|⟨y1,t9⟩|⟨y1,t9⟩|⟨y1,t9⟩
     ·exact False.elim (FQ.f1 _k0 0 y1 t2)
     ·rcases nearDiv53 nuq2 with y5|⟨y5,w0⟩
      ·exact FQ.g17 _k32 5 r3 hk p1 p4 y4 k9 r2 t9 uv r0 y y2 xmu2 y5 lmu2 y0 t2
      ·rcases h.vCases with t3|⟨t3,m0,m8,x4,u0,u1⟩
       ·exact FQ.g17 _k32 6 ur y5 t3 y2 h.q.hs r2 re uk r0 w0 t9 r3 xmu2 y y0 ie t2
       ·have vr:=hv t3
        rcases nearDiv53 nuq with t7|⟨t7,m6⟩
        ·exact FQ.g17 _k32 7 r3 y5 p1 y2 hk r2 p4 k9 uv r0 w0 t9 t7 xmu2 y y0 t2
        ·rcases splitGap53 h.q.hp (by decide) (0) with t8|t8
         ·exact False.elim (FQ.f2 _k1 2 vr k9 t8)
         ·exact FQ.g17 _k32 8 y5 t8 ie p4 m6 hk r2 r3 uv r0 w0 t9 y2 xmu2 y k9 t2
     ·rcases nearDiv53 nuq2 with y5|⟨y5,w0⟩
      ·exact FQ.g17 _k32 9 r3 t9 p1 p4 y4 hk r2 k9 uv r0 y y2 xmu2 y5 lmu2 y0 y1
      ·rcases h.vCases with t3|⟨t3,m0,m8,x4,u0,u1⟩
       ·exact FQ.g17 _k32 10 ur y5 t3 t9 y2 r2 re uk r0 w0 h.q.hs r3 xmu2 y y0 ie y1
       ·have vr:=hv t3
        rcases nearDiv53 nuq with t7|⟨t7,m6⟩
        ·exact FQ.g17 _k32 11 r3 y5 p1 t9 y2 r2 p4 k9 uv r0 w0 hk t7 xmu2 y y0 y1
        ·rcases splitGap53 h.q.hp (by decide) (0) with t8|t8
         ·exact False.elim (FQ.f2 _k1 2 vr k9 t8)
         ·exact FQ.g17 _k32 12 y5 t8 ie p4 m6 y2 r2 r3 uv r0 w0 hk t9 xmu2 y k9 y1
     ·exact FQ.g17 _k32 13 r3 hk p1 t9 y4 r2 k9 uv r0 y y2 xmu2 rv lmu2 y0 re
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k9:=h.q.he.2;have p0:=h.q.hv.1;have p1:=h.q.hv.2;have p3:=h.q.hL;have p4:=h.q.hi;have p6:=h.q.ha;have p7:=h.q.hX;have r0:=h.cz;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with t2|⟨t2,w3⟩|⟨t2,w3⟩|⟨t2,w3⟩
  ·have extra:=mainY t2
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one t2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k10 0 hw high.eq r2 p1 p0 r3 p6 wax0 hg)
   ·exact False.elim (FQ.f8 _k10 1 p0 hw p1 p6 r3 r2 wax0 high.eq hg)
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨y4,y6,y8⟩
    ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
     ·rcases step53 r (31) with y1|y1
      ·exact False.elim (FQ.f8 _k10 2 r3 high.eq p0 p6 r2 hg y1 p1 wax0)
      ·rcases h.uCases with y5|⟨y5,w0,w9,w7,m4⟩
       ·rcases splitGap53 h.q.hp (by decide) (15) with t3|t3
        ·exact False.elim (FQ.f2 _k1 3 t3 k9 y1)
        ·exact False.elim (FQ.f7 _k9 0 p0 r3 ie r2 t3 hw p1 wax0)
       ·exact False.elim (FQ.f8 _k10 3 r3 r2 p1 w9 high.eq hg p0 hw wax0)
     ·exact False.elim (FQ.f5 _k7 1 t5 high.eq y9 hg hw wax0)
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨y4,y6⟩
    ·rcases splitGap53 h.q.hp (by decide) (14) with y0|y0
     ·rcases h.vCases with y1|⟨y1,t9,w8,w6,m3,x2⟩
      ·rcases splitGap53 h.q.hp (by decide) (13) with y5|y5
       ·exact False.elim (FQ.f9 _k11 0 y5 high.eq p1 p0 p6 r3 r2 k9 hg wax0)
       ·rcases step53 r (28) with t3|t3
        ·exact False.elim (FQ.f9 _k11 1 p0 high.eq y5 p6 ie r3 hg t3 r2 wax0)
        ·rcases h.uCases with t7|⟨t7,m6,x7,u4,u5⟩
         ·rcases step53 k (17) with t8|t8
          ·rcases step53 i (0) with w4|w4
           ·exact False.elim (FQ.f6 _k8 2 w4 p0 r3 t8 t3 r2 wax0)
           ·rcases h.highCash64 high with ⟨m1,x0⟩|m1|⟨m1,x0,x6,u2⟩|⟨m1,x0,x6,u2⟩
            ·rcases splitGap53 h.modT (by decide) (0) with x3|x3
             ·exact False.elim (FQ.f2 _k1 0 x3 t7 m1)
             ·rcases step53 k (16) with u6|u6
              ·exact False.elim (FQ.f6 _k8 3 p1 u6 p0 r2 t3 r3 wax0)
              ·exact FQ.g15 _k16 15 w4 u6 cm t2 p1 t3 t7 y5 r0 p3 p7 wax1 y6 wax0
            ·exact FQ.g16 _k21 9 p1 w4 t7 cm t3 t2 y5 high.eq r0 p3 p7 wax1 y6 m1 wax0
            ·exact False.elim (FQ.f9 _k11 2 p0 high.eq k9 x0 p1 r2 r3 hg y0 wax0)
            ·exact False.elim (FQ.f9 _k11 3 p0 high.eq r3 k9 r2 x6 hg y0 wax0)
          ·exact FQ.g16 _k21 10 p4 h.q.hc av y0 la r2 y1 t8 wax0 high.eq r0 p3 p7 wax1 y6 k9
         ·exact False.elim (FQ.f9 _k11 4 y0 r3 wax0 p1 r2 p0 x7 hg high.eq k9)
      ·exact False.elim (FQ.f6 _k8 4 high.eq t9 w6 y0 hg k9 wax0)
     ·rcases h.vCases with y1|⟨y1,t9,w8,w6,m3,x2⟩
      ·exact FQ.g16 _k21 11 y0 h.q.he.1 high.eq ie wax0 t2 r2 y1 av r0 p3 p7 wax1 y6 r3 cm
      ·exact FQ.g16 _k21 12 y1 ie high.eq p4 y0 t2 wax0 uv r0 p3 p7 wax1 y6 t9 cm
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨y4,y6,y8,t4⟩
    ·exact FQ.g16 _k21 13 av high.eq r2 r3 p1 h.q.hc k9 t4 un r0 wax1 wax2 wax3 hg wax0
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨y4,y6,y8⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with y0|y0
     ·rcases h.vCases with y1|⟨y1,t9,w8,w6,m3,x2⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with y5|y5
       ·exact False.elim (FQ.f9 _k11 5 p1 p0 y5 p6 high.eq k9 r2 hg r3 wax0)
       ·rcases step53 k (20) with t3|t3
        ·rcases h.uCases with t7|⟨t7,m6,x7,u4,u5⟩
         ·exact FQ.g15 _k17 0 ie p0 t3 r2 t2 r3 cm y5 t7 r0 p3 wax1 wax2 y8 wax0
         ·exact False.elim (FQ.f9 _k11 6 r3 high.eq y0 x7 p1 r2 hg k9 p0 wax0)
        ·rcases h.uCases with t7|⟨t7,m6,x7,u4,u5⟩
         ·rcases step53 r (22) with t8|t8
          ·exact False.elim (FQ.f5 _k7 2 hg high.eq t3 p6 t8 wax0)
          ·exact FQ.g15 _k17 1 wax0 r3 t8 t2 r2 y1 cm y5 t7 r0 p3 wax1 wax2 y8
         ·exact False.elim (FQ.f6 _k8 5 y0 high.eq k9 x7 hg t3 wax0)
      ·exact False.elim (FQ.f6 _k8 6 y0 t9 high.eq w6 k9 hg wax0)
     ·exact FQ.g15 _k17 2 y0 r3 p4 p1 t2 r2 ie cm uv r0 p3 wax1 wax2 y8 wax0
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨y4,y6,y8,_⟩
    ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
     ·rcases h.mains60 high with ⟨y1,t9⟩|⟨y1,t9,w8,w6⟩|⟨y1,t9,w8,w6⟩|⟨y1,t9,w8,w6,m3⟩|⟨y1,t9,w8,w6,m3⟩
      ·rcases h.cash67 with y5|⟨y5,w0⟩
       ·exact False.elim (FQ.f1 _k0 1 y1 y5)
       ·rcases splitGap53 h.modT (by decide) (0) with t3|t3
        ·exact FQ.g17 _k32 14 cm y1 high.eq t2 ie h.q.he.1 av y0 t3 r0 wax1 p7 wax2 y8 lm wax0
        ·rcases splitGap53 h.q.hp (by decide) (10) with t7|t7
         ·exact FQ.g16 _k21 14 h.q.hc av high.w2 p0 p1 lm p6 t7 k9 r0 wax1 p7 wax2 y8 wax0
         ·exact FQ.g16 _k21 15 t7 av y0 ie high.eq t2 lm p4 cm r0 wax1 p7 wax2 y8 wax0
      ·rcases splitGap53 h.q.hp (by decide) (10) with y5|y5
       ·exact FQ.g16 _k22 0 av p1 t9 y5 lm h.q.hc hg k9 un r0 wax1 p7 wax2 y8 wax0
       ·exact FQ.g17 _k32 15 high.eq h.q.he.1 y0 y5 t2 cm p4 y1 ut r0 wax1 p7 wax2 y8 t9 wax0
      ·exact FQ.g17 _k33 0 high.eq cm p6 t2 k9 t9 lm y1 ut r0 wax1 p7 wax2 y8 y0 wax0
      ·exact FQ.g17 _k33 1 p4 t9 high.eq ie t2 lm cm y0 y1 ut r0 wax1 p7 wax2 y8 wax0
      ·exact FQ.g17 _k33 2 p4 cm y0 high.eq t2 ie t9 lm y1 ut r0 wax1 p7 wax2 y8 wax0
     ·exact FQ.g16 _k22 1 y0 p4 high.eq t2 k9 cm high.w2 uv r0 wax1 p7 wax2 y8 y9 wax0
   ·rcases se t2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8,_⟩|⟨y4,y6⟩
     ·exact False.elim (FQ.f3 _k5 5 y4 wax0)
     ·exact False.elim (FQ.f3 _k5 6 y4 wax0)
     ·exact False.elim (FQ.f3 _k3 12 y4 wax0)
     ·exact False.elim (FQ.f3 _k4 8 y4 wax0)
     ·exact False.elim (FQ.f3 _k4 13 y4 wax0)
     ·exact False.elim (FQ.f3 _k5 1 y4 wax0)
     ·exact False.elim (FQ.f3 _k5 4 y4 wax0)
     ·exact FQ.g15 _k17 3 p4 k9 ie t2 cm high.w2 uv r0 p3 p7 y7 y6 high.w5 wax0
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨y4,y6⟩
     ·exact FQ.g15 _k17 4 ge8 k9 p4 ie t2 cm high.w2 uv r0 p3 p7 wax1 y6 high.w5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g16 _k22 2 av high.eq p1 w3 high.w2 r2 k9 r3 un r0 p3 p7 y y2 t2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g16 _k22 3 av w3 p1 high.w2 high.eq r2 k9 r3 un r0 p3 p7 y y2 t2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g16 _k22 4 av high.eq p1 high.w2 w3 r2 k9 r3 un r0 p3 p7 y y2 t2
theorem trialCases73jpsie:JRules72 .e .psi 32 ⟨2289481344,2289481344,-6292660160,1451261700,1695068380,-3146330080,-838219644,0,56720072,2527961344,0,6443684003840,-952910768,0,98322815,0,30634288⟩ 39368898 11924382:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have p2:=h.q.hc;have p3:=h.q.hL;have p4:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,eSpec] at jetCost
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,t6,w1,m5⟩|⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6⟩
  ·rcases (Narrow73.zero0 mix t0 (by decide)) with ⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4,x5⟩
   ·rcases (Narrow73.zero0 jetCost t0 (by decide)) with ⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5,m2⟩
    ·exact FQ.g14 _k13 3 t0 erz ezr p2 k4 un t6 m5 t4 t5
    ·exact FQ.g14 _k13 4 t0 erz ezr p2 k4 un t6 m5 t4 m2
   ·rcases (Narrow73.zero0 jetCost t0 (by decide)) with ⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5,m2⟩
    ·exact FQ.g14 _k13 5 t0 erz ezr p2 k4 un t6 m5 x5 t5
    ·exact FQ.g14 _k13 6 t0 erz ezr p2 k4 un t6 m5 x5 m2
  ·rcases (Narrow73.zero1 mix t0 (by decide)) with ⟨y4,y6⟩|⟨y4,y6,y8⟩
   ·rcases (Narrow73.zero1 jetCost t0 (by decide)) with ⟨y0,y9⟩|⟨y0,y9,t1⟩
    ·exact FQ.g14 _k13 7 erz p2 ezr k4 un p3 t6 y6 y9 t0
    ·exact FQ.g14 _k13 8 erz p2 ezr k4 un p3 t6 y6 t1 t0
   ·rcases (Narrow73.zero1 jetCost t0 (by decide)) with ⟨y0,y9⟩|⟨y0,y9,t1⟩
    ·exact FQ.g14 _k13 9 erz p2 ezr k4 un p3 t6 y8 y9 t0
    ·exact FQ.g14 _k13 10 erz p2 ezr k4 un p3 t6 y8 t1 t0
  ·rcases (Narrow73.zero2 mix t0 (by decide)) with ⟨y4,y6⟩
   ·rcases (Narrow73.zero2 jetCost t0 (by decide)) with ⟨y0,y9⟩
    ·exact FQ.g14 _k13 11 ezr p2 erz k4 un p3 t6 y6 y9 t0
  ·rcases (Narrow73.zero3 mix t0 (by decide)) with ⟨y4,y6⟩
   ·rcases (Narrow73.zero3 jetCost t0 (by decide)) with ⟨y0,y9⟩
    ·exact FQ.g14 _k13 12 ezr p2 erz k4 un p3 t6 y6 y9 t0
  ·rcases (Narrow73.zero4 mix t0 (by decide)) with ⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·rcases (Narrow73.zero4 jetCost t0 (by decide)) with ⟨y0,y9,t1⟩|⟨y0,y9,t1⟩|⟨y0,y9⟩
    ·exact FQ.g14 _k13 13 h.so kz kwz ez p2 h.b0 p4 k4 ut p3 t6 y8 t1 t0
    ·exact FQ.g14 _k13 14 h.so kz kwz ez p2 h.b0 p4 k4 ut p3 t6 y8 t1 t0
    ·exact False.elim (FQ.f3 _k5 14 y4 y0)
   ·rcases (Narrow73.zero4 jetCost t0 (by decide)) with ⟨y0,y9,t1⟩|⟨y0,y9,t1⟩|⟨y0,y9⟩
    ·exact FQ.g14 _k13 15 h.so kz kwz ez p2 h.b0 p4 k4 ut p3 t6 y8 t1 t0
    ·exact FQ.g14 _k14 0 h.so kz kwz ez p2 h.b0 p4 k4 ut p3 t6 y8 t1 t0
    ·exact False.elim (FQ.f3 _k5 14 y4 y0)
   ·rcases (Narrow73.zero4 jetCost t0 (by decide)) with ⟨y0,y9,t1⟩|⟨y0,y9,t1⟩|⟨y0,y9⟩
    ·exact False.elim (FQ.f3 _k5 14 y0 y4)
    ·exact False.elim (FQ.f3 _k5 14 y0 y4)
    ·exact FQ.g14 _k14 1 ez kwz h.q.he.2 p2 p4 kz k4 ut p3 t6 y6 y9 y4
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have k9:=h.q.he.2;have p1:=h.q.hv.2;have p2:=h.q.hc;have p3:=h.q.hL;have p4:=h.q.hi;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6,w1⟩|⟨t0,t6,w1⟩|⟨t0,t6⟩
  ·rcases costs53 mix hp with ⟨y4,y6⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·rcases hf with y0|y0
    ·exact FQ.g15 _k17 5 p4 y0 k9 h.q.hK r3 p2 r2 p1 k4 ut p3 t6 y6 jetCost hg
    ·exact FQ.g16 _k22 5 t0 y0 k9 r3 p2 r2 p1 av k4 un p3 t6 y6 jetCost hg
   ·rcases hf with y0|y0
    ·exact FQ.g15 _k17 6 r3 y4 k9 p4 p1 p2 r2 y0 k4 ut p3 t6 y8 jetCost hg
    ·exact FQ.g16 _k22 6 r3 t0 k9 p1 p2 r2 av y0 k4 un p3 t6 y8 jetCost hg
   ·exact False.elim (FQ.f3 _k3 2 t0 y4)
   ·exact False.elim (FQ.f3 _k3 3 t0 y4)
  ·rcases costs53 mix hp with ⟨y4,y6⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·exact False.elim (FQ.f3 _k3 4 t0 y4)
   ·rcases hf with y0|y0
    ·exact FQ.g15 _k17 7 r3 t0 p1 p4 p2 r2 k9 y0 k4 ut p3 t6 y8 jetCost hg
    ·exact FQ.g16 _k22 7 r3 t0 k9 p1 p2 r2 av y0 k4 un p3 t6 y8 jetCost hg
   ·exact False.elim (FQ.f3 _k2 8 t0 y4)
   ·exact False.elim (FQ.f3 _k2 12 t0 y4)
  ·rcases costs53 mix hp with ⟨y4,y6⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·exact False.elim (FQ.f3 _k3 5 y4 t0)
   ·exact False.elim (FQ.f3 _k3 6 y6 t0)
   ·rcases hf with y0|y0
    ·exact FQ.g15 _k17 8 r3 y0 k9 p4 p2 r2 hg p1 k4 ut y6 w1 y8 jetCost t0
    ·exact FQ.g16 _k22 8 r3 y0 k9 p1 p2 r2 av hg un k4 y6 w1 y8 jetCost y4
   ·exact FQ.g15 _k17 9 hw ef ie k9 gr r2 cm p4 k4 ut p3 w1 y6 jetCost y4
  ·rcases costs53 mix hp with ⟨y4,y6⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·exact False.elim (FQ.f3 _k3 7 y4 t0)
   ·exact False.elim (FQ.f3 _k3 8 y6 t0)
   ·exact False.elim (FQ.f3 _k3 9 y4 t0)
   ·exact FQ.g15 _k17 10 hw ef ie k9 gr r2 ut cm k4 p4 p3 w1 y6 jetCost t0
  ·rcases costs53 mix hp with ⟨y4,y6⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·exact False.elim (FQ.f3 _k3 10 y4 t0)
   ·exact False.elim (FQ.f3 _k3 11 y6 t0)
   ·exact False.elim (FQ.f3 _k3 12 y4 t0)
   ·exact FQ.g15 _k17 11 hw ef ie k9 gr r2 k4 cm p4 ut p3 t6 y6 jetCost t0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have k9:=h.q.he.2;have p1:=h.q.hv.2;have p2:=h.q.hc;have p4:=h.q.hi;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with t2|t2
  ·specialize eqn2 t2
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 t2
   simp only[JSpec72,eSpec] at eqn3
   specialize eqn t2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn2 with ⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k33 3 hk p1 r3 y1 p2 r2 k9 av k4 un y0 wax1 y6 y9 lmu3 hg
      ·exact FQ.g16 _k22 9 r3 hk p1 p4 y1 p2 r2 k9 k4 ut y0 wax1 y6 y9 lmu3 hg
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k33 4 hk p1 r3 y1 p2 r2 k9 av k4 un hg y0 wax1 y6 t5 y9
      ·exact FQ.g16 _k22 10 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg y0 wax1 y6 t5 y9
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k33 5 hk p1 r3 y0 p2 r2 k9 av k4 un hg y1 wax1 y6 t5 lmu3
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k33 6 r3 hk p1 p2 r2 av k9 k4 un hg y5 wax1 y6 y4 t5 y9
       ·exact FQ.g16 _k22 11 r3 hk p1 p4 p2 r2 k9 k4 ut hg wax1 y6 y4 t5 y5 y9
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k33 7 hk p1 r3 p2 r2 k9 av k4 un t1 hg wax1 y6 y4 y5 y0
       ·exact FQ.g16 _k22 12 r3 hk p1 y5 p2 r2 y4 k9 k4 ut t1 hg wax1 y6 p4 y0
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k33 8 r3 hk p1 y5 p2 r2 av k9 k4 un t1 hg wax1 y6 y4 y0
       ·exact FQ.g16 _k22 13 r3 hk p1 p4 p2 r2 k9 k4 ut t1 hg wax1 y6 y4 y5 y0
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k33 9 hk p1 r3 y1 p2 r2 k9 av k4 un hg wax1 t4 y9 y0 y6
      ·exact FQ.g16 _k22 14 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg wax1 t4 y9 y0 y6
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k33 10 hk p1 r3 y1 p2 r2 k9 av k4 un hg y0 wax1 t4 t5 y6
      ·exact FQ.g16 _k22 15 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg y0 wax1 t4 t5 y6
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k33 11 hk p1 r3 y0 p2 r2 k9 av k4 un hg y1 wax1 t4 t5 lmu3
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k33 12 r3 hk p1 p2 r2 av k9 k4 un hg y5 wax1 t4 y4 t5 y6
       ·exact FQ.g16 _k23 0 r3 hk p1 p4 p2 r2 k9 k4 ut hg wax1 t4 y4 t5 y5 y6
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k33 13 hk p1 r3 p2 r2 k9 av k4 un t1 hg wax1 t4 y4 y5 y0
       ·exact FQ.g16 _k23 1 r3 hk p1 y5 p2 r2 k9 k4 ut t1 hg wax1 t4 p4 y4 y0
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k33 14 r3 hk p1 y5 p2 r2 av k9 k4 un t1 hg wax1 t4 y4 y0
       ·exact FQ.g16 _k23 2 r3 hk p1 p4 p2 r2 k9 k4 ut t1 hg wax1 t4 y4 y5 y0
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k33 15 hk p1 r3 p2 r2 k9 av k4 un hg y1 wax1 t4 y9 y0 y6
      ·exact FQ.g16 _k23 3 r3 hk p1 p4 p2 r2 k9 k4 ut hg y1 wax1 t4 y9 y0 y6
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k34 0 hk p1 r3 p2 r2 k9 av k4 un hg y1 wax1 t4 t5 y0 y6
      ·exact FQ.g16 _k23 4 r3 hk p1 p4 p2 r2 k9 k4 ut hg y1 wax1 t4 t5 y0 y6
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k33 11 hk p1 r3 y0 p2 r2 k9 av k4 un hg y1 wax1 t4 t5 lmu3
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k34 1 r3 hk p1 y4 p2 r2 av k9 k4 un hg y5 wax1 t4 lmu2 t5
       ·rcases nu with t3|t3
        ·exact FQ.g17 _k34 2 r3 hk p1 p2 r2 av k9 k4 un hg t3 wax1 t4 wax0 t5 y6
        ·exact FQ.g16 _k23 5 r3 hk p1 p4 p2 r2 k9 k4 ut hg wax1 t4 wax0 t3 t5 y6
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k34 3 hk p1 r3 p2 r2 k9 av k4 un t1 hg wax1 t4 y4 y5 y0
       ·exact FQ.g16 _k23 6 r3 hk p1 y5 p2 r2 k9 k4 ut t1 hg wax1 t4 p4 y4 y0
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k34 4 r3 hk p1 y5 p2 r2 av k9 k4 un t1 hg wax1 t4 y4 y0
       ·exact FQ.g16 _k23 7 r3 hk p1 p4 p2 r2 k9 k4 ut t1 hg wax1 t4 y4 y5 y0
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k34 5 hk p1 r3 y1 p2 r2 k9 av k4 un hg wax1 y4 y9 y0 y8
      ·exact FQ.g16 _k23 8 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg wax1 y4 y9 y0 y8
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k34 6 hk p1 r3 y1 p2 r2 k9 av k4 un hg wax1 y4 t5 y0 y8
      ·exact FQ.g16 _k23 9 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg wax1 y4 t5 y0 y8
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k34 7 hk p1 r3 y1 p2 r2 k9 av k4 un hg wax1 y4 t5 y0 y8
      ·exact FQ.g16 _k23 10 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg wax1 y4 t5 y0 y8
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·rcases nu with t3|t3
        ·exact FQ.g17 _k34 8 hk p1 r3 p2 r2 k9 av k4 un t1 hg wax1 y4 wax0 t3 y8
        ·exact FQ.g16 _k23 11 r3 hk p1 t3 p2 r2 wax0 k9 k4 ut t1 hg wax1 y4 p4 y8
       ·rcases nu with t3|t3
        ·exact FQ.g17 _k34 9 r3 hk p1 p2 r2 av k9 k4 un t1 hg wax1 y4 wax0 t3 y8
        ·exact FQ.g16 _k23 12 r3 hk p1 p2 r2 wax0 k9 k4 ut t1 hg wax1 y4 p4 t3 y8
      ·rcases nu2 with y5|y5
       ·rcases nu with t3|t3
        ·exact FQ.g17 _k34 9 r3 hk p1 p2 r2 av k9 k4 un t1 hg wax1 y4 wax0 t3 y8
        ·exact FQ.g16 _k23 12 r3 hk p1 p2 r2 wax0 k9 k4 ut t1 hg wax1 y4 p4 t3 y8
       ·rcases nu with t3|t3
        ·exact FQ.g17 _k34 10 r3 hk p1 t3 p2 r2 av k9 k4 un t1 hg wax1 y4 wax0 y8
        ·exact FQ.g16 _k23 13 r3 hk p1 p4 p2 r2 k9 k4 ut t1 hg wax1 y4 wax0 t3 y8
   ·rcases eqn2 with ⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k34 11 hk p1 r3 y1 p2 r2 k9 av k4 un wax3 hg y6 y9 y0 wax1
      ·exact FQ.g16 _k23 14 r3 hk p1 p4 y1 p2 r2 k9 k4 ut wax3 hg y6 y9 y0 wax1
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k34 12 hk p1 r3 y1 p2 r2 k9 av k4 un wax3 y0 hg y6 t5 wax1
      ·exact FQ.g16 _k23 15 r3 hk p1 p4 y1 p2 r2 k9 k4 ut wax3 y0 hg y6 t5 wax1
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k34 13 hk p1 r3 y0 p2 r2 k9 av k4 un wax3 y1 hg y6 t5 lmu3
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k34 14 r3 hk p1 p2 r2 av k9 k4 un wax3 y5 hg y6 y4 t5 wax1
       ·exact FQ.g16 _k24 0 r3 hk p1 p4 p2 r2 k9 k4 ut wax3 hg y6 y4 t5 y5 wax1
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k34 15 hk p1 r3 p2 r2 k9 av k4 un t1 wax3 hg y6 y4 y5 y0
       ·exact FQ.g16 _k24 1 r3 hk p1 y5 p2 r2 y4 k9 k4 ut t1 wax3 hg y6 p4 y0
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k35 0 r3 hk p1 y5 p2 r2 av k9 k4 un t1 wax3 hg y6 y4 y0
       ·exact FQ.g16 _k24 2 r3 hk p1 p4 p2 r2 k9 k4 ut t1 wax3 hg y6 y4 y5 y0
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k35 1 hk p1 r3 y1 p2 r2 k9 av k4 un wax3 hg t4 y9 y0 wax1
      ·exact FQ.g16 _k24 3 r3 hk p1 p4 y1 p2 r2 k9 k4 ut wax3 hg t4 y9 y0 wax1
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k35 2 hk p1 r3 y1 p2 r2 k9 av k4 un wax3 y0 hg t4 t5 wax1
      ·exact FQ.g16 _k24 4 r3 hk p1 p4 y1 p2 r2 k9 k4 ut wax3 y0 hg t4 t5 wax1
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k35 3 hk p1 r3 y0 p2 r2 k9 av k4 un wax3 y1 hg t4 t5 lmu3
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k35 4 r3 hk p1 p2 r2 av k9 k4 un wax3 y5 hg t4 y4 t5 wax1
       ·exact FQ.g16 _k24 5 r3 hk p1 p4 p2 r2 k9 k4 ut wax3 hg t4 y4 t5 y5 wax1
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k35 5 hk p1 r3 p2 r2 k9 av k4 un t1 wax3 hg t4 y4 y5 y0
       ·exact FQ.g16 _k24 6 r3 hk p1 y5 p2 r2 k9 k4 ut t1 wax3 hg t4 p4 y4 y0
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k35 6 r3 hk p1 y5 p2 r2 av k9 k4 un t1 wax3 hg t4 y4 y0
       ·exact FQ.g16 _k24 7 r3 hk p1 p4 p2 r2 k9 k4 ut t1 wax3 hg t4 y4 y5 y0
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k35 7 hk p1 r3 p2 r2 k9 av k4 un wax3 y1 hg t4 y9 y0 wax1
      ·exact FQ.g16 _k24 8 r3 hk p1 p4 p2 r2 k9 k4 ut wax3 y1 hg t4 y9 y0 wax1
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k35 8 hk p1 r3 p2 r2 k9 av k4 un wax3 y1 hg t4 t5 y0 wax1
      ·exact FQ.g16 _k24 9 r3 hk p1 p4 p2 r2 k9 k4 ut wax3 y1 hg t4 t5 y0 wax1
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k35 3 hk p1 r3 y0 p2 r2 k9 av k4 un wax3 y1 hg t4 t5 lmu3
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k35 9 r3 hk p1 y4 p2 r2 av k9 k4 un wax3 y5 hg t4 lmu2 t5
       ·rcases nu with t3|t3
        ·exact FQ.g17 _k35 4 r3 hk p1 p2 r2 av k9 k4 un wax3 t3 hg t4 wax0 t5 wax1
        ·exact FQ.g16 _k24 10 r3 hk p1 p4 p2 r2 k9 k4 ut wax3 hg t4 wax0 t3 t5 wax1
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k35 10 hk p1 r3 p2 r2 k9 av k4 un t1 wax3 hg t4 y4 y5 y0
       ·exact FQ.g16 _k24 11 r3 hk p1 y5 p2 r2 k9 k4 ut t1 wax3 hg t4 p4 y4 y0
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k35 11 r3 hk p1 y5 p2 r2 av k9 k4 un t1 wax3 hg t4 y4 y0
       ·exact FQ.g16 _k24 12 r3 hk p1 p4 p2 r2 k9 k4 ut t1 wax3 hg t4 y4 y5 y0
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k35 12 hk p1 r3 y1 p2 r2 k9 av k4 un wax3 hg y4 y9 y0 y8
      ·exact FQ.g16 _k24 13 r3 hk p1 p4 y1 p2 r2 k9 k4 ut wax3 hg y4 y9 y0 y8
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k35 13 hk p1 r3 y1 p2 r2 k9 av k4 un wax3 hg y4 t5 y0 y8
      ·exact FQ.g16 _k24 14 r3 hk p1 p4 y1 p2 r2 k9 k4 ut wax3 hg y4 t5 y0 y8
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k35 14 hk p1 r3 y1 p2 r2 k9 av k4 un wax3 hg y4 t5 y0 y8
      ·exact FQ.g16 _k24 15 r3 hk p1 p4 y1 p2 r2 k9 k4 ut wax3 hg y4 t5 y0 y8
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k35 15 hk p1 r3 rv y1 t2 r2 k9 av k4 un t1 wax3 cm lmu3 y8
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k36 0 r3 hk p1 y5 t2 r2 av k9 k4 un t1 wax3 cm lmu2 rv y8
       ·rcases nu with t3|t3
        ·exact FQ.g17 _k36 1 r3 hk p1 t3 p2 r2 av k9 k4 un t1 wax3 hg y4 wax0 y8
        ·exact FQ.g16 _k25 0 r3 hk p1 p4 p2 r2 k9 k4 ut t1 wax3 hg y4 wax0 t3 y8
   ·rcases eqn2 with ⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 2 hk p1 r3 p2 r2 k9 av k4 un hg y1 wax1 y6 y9 y0 wax3
      ·exact FQ.g16 _k25 1 r3 hk p1 p4 p2 r2 k9 k4 ut hg y1 wax1 y6 y9 y0 wax3
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 3 hk p1 r3 p2 r2 k9 av k4 un hg y1 wax1 y6 t5 y0 wax3
      ·exact FQ.g16 _k25 2 r3 hk p1 p4 p2 r2 k9 k4 ut hg y1 wax1 y6 t5 y0 wax3
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 4 hk p1 r3 y0 p2 r2 k9 av k4 un hg y1 y6 t5 lmu3 wax3
      ·exact FQ.g16 _k25 3 r3 hk p1 p4 y0 p2 r2 k9 k4 ut hg y1 y6 t5 lmu3 wax3
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k36 5 hk p1 r3 p2 r2 k9 av k4 un t1 hg y0 y6 y4 y5 wax3
       ·exact FQ.g16 _k25 4 r3 hk p1 y5 p2 r2 y4 k9 k4 ut t1 hg y0 y6 p4 wax3
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k36 6 r3 hk p1 y5 p2 r2 av k9 k4 un t1 hg y0 y6 y4 wax3
       ·exact FQ.g16 _k25 5 r3 hk p1 p4 p2 r2 k9 k4 ut t1 hg y0 y6 y4 y5 wax3
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 7 hk p1 r3 p2 r2 k9 av k4 un hg y1 wax1 t4 y9 y0 wax3
      ·exact FQ.g16 _k25 6 r3 hk p1 p4 p2 r2 k9 k4 ut hg y1 wax1 t4 y9 y0 wax3
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 8 hk p1 r3 p2 r2 k9 av k4 un hg y1 wax1 t4 t5 y0 wax3
      ·exact FQ.g16 _k25 7 r3 hk p1 p4 p2 r2 k9 k4 ut hg y1 wax1 t4 t5 y0 wax3
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 9 hk p1 r3 y0 p2 r2 k9 av k4 un hg y1 t4 t5 lmu3 wax3
      ·exact FQ.g16 _k25 8 r3 hk p1 p4 y0 p2 r2 k9 k4 ut hg y1 t4 t5 lmu3 wax3
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 10 hk p1 r3 rv y1 t2 r2 k9 av k4 un t1 cm t4 lmu3 wax3
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k36 11 r3 hk p1 y5 p2 r2 av k9 k4 un t1 hg y0 t4 y4 wax3
       ·exact FQ.g16 _k25 9 r3 hk p1 p4 p2 r2 k9 k4 ut t1 hg y0 t4 y4 y5 wax3
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 7 hk p1 r3 p2 r2 k9 av k4 un hg y1 wax1 t4 y9 y0 wax3
      ·exact FQ.g16 _k25 6 r3 hk p1 p4 p2 r2 k9 k4 ut hg y1 wax1 t4 y9 y0 wax3
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 8 hk p1 r3 p2 r2 k9 av k4 un hg y1 wax1 t4 t5 y0 wax3
      ·exact FQ.g16 _k25 7 r3 hk p1 p4 p2 r2 k9 k4 ut hg y1 wax1 t4 t5 y0 wax3
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 9 hk p1 r3 y0 p2 r2 k9 av k4 un hg y1 t4 t5 lmu3 wax3
      ·exact FQ.g16 _k25 8 r3 hk p1 p4 y0 p2 r2 k9 k4 ut hg y1 t4 t5 lmu3 wax3
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 10 hk p1 r3 rv y1 t2 r2 k9 av k4 un t1 cm t4 lmu3 wax3
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k36 12 r3 hk p1 y5 p2 r2 av k9 k4 un t1 hg y0 t4 y4 wax3
       ·exact FQ.g16 _k25 10 r3 hk p1 p4 p2 r2 k9 k4 ut t1 hg y0 t4 y4 y5 wax3
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 13 hk p1 r3 y1 p2 r2 k9 av k4 un hg y8 y4 y9 y0 wax3
      ·exact FQ.g16 _k25 11 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg y8 y4 y9 y0 wax3
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 14 hk p1 r3 y1 p2 r2 k9 av k4 un hg y8 y4 t5 y0 wax3
      ·exact FQ.g16 _k25 12 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg y8 y4 t5 y0 wax3
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 15 hk p1 r3 y1 p2 r2 k9 av k4 un hg y8 y4 t5 y0 wax3
      ·exact FQ.g16 _k25 13 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg y8 y4 t5 y0 wax3
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k37 0 hk p1 r3 rv y1 t2 r2 k9 av k4 un t1 cm y8 lmu3 wax3
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k37 1 r3 hk p1 y5 t2 r2 av k9 k4 un t1 cm y8 lmu2 rv wax3
       ·rcases nu with t3|t3
        ·exact FQ.g17 _k37 2 r3 hk p1 t3 p2 r2 av k9 k4 un t1 hg y8 y4 wax0 wax3
        ·exact FQ.g16 _k25 14 r3 hk p1 p4 p2 r2 k9 k4 ut t1 hg y8 y4 wax0 t3 wax3
   ·rcases eqn2 with ⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k37 3 hk p1 r3 y1 p2 r2 k9 av k4 un hg wax0 y6 y9 y0 wax2
      ·exact FQ.g16 _k25 15 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg wax0 y6 y9 y0 wax2
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k37 4 hk p1 r3 y1 p2 r2 k9 av k4 un hg wax0 y6 t5 y0 wax2
      ·exact FQ.g16 _k26 0 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg wax0 y6 t5 y0 wax2
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k37 5 hk p1 r3 y1 p2 r2 k9 av k4 un hg wax0 y6 t5 y0 wax2
      ·exact FQ.g16 _k26 1 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg wax0 y6 t5 y0 wax2
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k36 5 hk p1 r3 p2 r2 k9 av k4 un t1 hg wax0 y6 y4 y5 wax2
       ·exact FQ.g16 _k25 4 r3 hk p1 y5 p2 r2 y4 k9 k4 ut t1 hg wax0 y6 p4 wax2
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k36 6 r3 hk p1 y5 p2 r2 av k9 k4 un t1 hg wax0 y6 y4 wax2
       ·exact FQ.g16 _k25 5 r3 hk p1 p4 p2 r2 k9 k4 ut t1 hg wax0 y6 y4 y5 wax2
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k37 6 hk p1 r3 y1 p2 r2 k9 av k4 un hg wax0 t4 y9 y0 wax2
      ·exact FQ.g16 _k26 2 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg wax0 t4 y9 y0 wax2
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k37 7 hk p1 r3 y1 p2 r2 k9 av k4 un hg wax0 t4 t5 y0 wax2
      ·exact FQ.g16 _k26 3 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg wax0 t4 t5 y0 wax2
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k37 8 hk p1 r3 y1 p2 r2 k9 av k4 un hg wax0 t4 t5 y0 wax2
      ·exact FQ.g16 _k26 4 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg wax0 t4 t5 y0 wax2
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 10 hk p1 r3 rv y1 t2 r2 k9 av k4 un t1 cm t4 lmu3 wax2
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k36 11 r3 hk p1 y5 p2 r2 av k9 k4 un t1 hg wax0 t4 y4 wax2
       ·exact FQ.g16 _k25 9 r3 hk p1 p4 p2 r2 k9 k4 ut t1 hg wax0 t4 y4 y5 wax2
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k37 6 hk p1 r3 y1 p2 r2 k9 av k4 un hg wax0 t4 y9 y0 wax2
      ·exact FQ.g16 _k26 2 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg wax0 t4 y9 y0 wax2
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k37 7 hk p1 r3 y1 p2 r2 k9 av k4 un hg wax0 t4 t5 y0 wax2
      ·exact FQ.g16 _k26 3 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg wax0 t4 t5 y0 wax2
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k37 8 hk p1 r3 y1 p2 r2 k9 av k4 un hg wax0 t4 t5 y0 wax2
      ·exact FQ.g16 _k26 4 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg wax0 t4 t5 y0 wax2
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 10 hk p1 r3 rv y1 t2 r2 k9 av k4 un t1 cm t4 lmu3 wax2
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k36 12 r3 hk p1 y5 p2 r2 av k9 k4 un t1 hg wax0 t4 y4 wax2
       ·exact FQ.g16 _k25 10 r3 hk p1 p4 p2 r2 k9 k4 ut t1 hg wax0 t4 y4 y5 wax2
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 13 hk p1 r3 y1 p2 r2 k9 av k4 un hg y8 wax0 y9 y0 wax2
      ·exact FQ.g16 _k25 11 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg y8 wax0 y9 y0 wax2
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 14 hk p1 r3 y1 p2 r2 k9 av k4 un hg y8 wax0 t5 y0 wax2
      ·exact FQ.g16 _k25 12 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg y8 wax0 t5 y0 wax2
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k36 15 hk p1 r3 y1 p2 r2 k9 av k4 un hg y8 wax0 t5 y0 wax2
      ·exact FQ.g16 _k25 13 r3 hk p1 p4 y1 p2 r2 k9 k4 ut hg y8 wax0 t5 y0 wax2
     ·rcases nu3 with y1|y1
      ·exact FQ.g17 _k37 0 hk p1 r3 rv y1 t2 r2 k9 av k4 un t1 cm y8 lmu3 wax2
      ·rcases nu2 with y5|y5
       ·exact FQ.g17 _k37 1 r3 hk p1 y5 t2 r2 av k9 k4 un t1 cm y8 lmu2 rv wax2
       ·rcases nu with t3|t3
        ·exact FQ.g17 _k37 1 r3 hk p1 t3 t2 r2 av k9 k4 un t1 cm y8 lmu rv wax2
        ·rcases nearDiv53 nuq3 with t7|⟨t7,m6⟩
         ·exact FQ.g16 _k26 5 r3 hk p1 p4 y1 t2 r2 k9 k4 ut t1 cm y8 wax0 t7 wax2
         ·rcases h.vCases with t8|⟨t8,x1,x8,u3,u9,k0⟩
          ·exact FQ.g15 _k17 12 re t8 hk t2 h.q.hK rv k4 ut t1 cm y8 wax0 wax2
          ·have vr:=hv t8
           rcases nearDiv53 nuq2 with w4|⟨w4,x9⟩
           ·exact FQ.g16 _k26 6 r3 p1 hk t2 r2 p4 k9 k4 ut t1 cm y8 wax0 w4 y5 wax2
           ·rcases nearDiv53 nuq with m1|⟨m1,x0⟩
            ·exact FQ.g16 _k26 7 r3 p1 t2 r2 p4 k9 k4 ut t1 cm y8 wax0 m1 t3 hk wax2
            ·rcases splitGap53 h.q.hp (by decide) (0) with x3|x3
             ·exact False.elim (FQ.f2 _k1 2 vr k9 x3)
             ·exact FQ.g15 _k17 13 x3 ie p4 t2 r2 r3 k4 ut t1 cm y8 wax0 hk k9 wax2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with y4|y4
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·exact FQ.g19 _k40 0 hk p1 r3 y4 av r2 k9 cm k4 un y2 hL y lmu3 y1 y3 y0 t2
     ·exact FQ.g19 _k40 1 cm hk p1 y1 y4 r3 r2 p4 k9 k4 un y rv lmu3 y2 av y3 y0 t2
    ·rcases nu with y1|y1
     ·exact FQ.g19 _k40 2 cm hk p1 y0 y4 r3 r2 p4 k9 k4 un y2 lmu3 rv y av y3 y1 t2
     ·exact FQ.g19 _k40 3 cm hk p1 y0 y4 r3 r2 p4 k9 k4 un y2 rv y y1 av y3 lmu3 t2
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·exact FQ.g19 _k40 4 cm hk p1 y4 y0 r3 r2 p4 k9 k4 un lmu2 y y2 y1 av y3 lmu3 t2
     ·exact FQ.g19 _k40 5 cm hk p1 y0 r3 r2 p4 k9 k4 un y rv lmu2 y2 av y3 y1 t2
    ·rcases nu with y1|y1
     ·exact FQ.g19 _k40 6 cm hk p1 y1 r3 r2 p4 k9 k4 un y2 lmu rv y av y3 y0 t2
     ·rcases h.bucket hg with y5|⟨y5,w0⟩|⟨y5,w0⟩|⟨y5,w0⟩
      ·exact False.elim (FQ.f1 _k0 0 y5 t2)
      ·exact FQ.g18 _k39 3 r3 hk p1 p4 y4 k9 r2 w0 k4 ut y2 rv y lmu3 y1 y3 y0 t2
      ·exact FQ.g18 _k39 4 r3 w0 p1 p4 y4 hk r2 k9 k4 ut y2 rv y lmu3 y1 y3 y0 y5
      ·exact FQ.g18 _k39 5 r3 hk p1 p4 w0 y4 r2 k9 k4 ut y2 rv y lmu3 y1 y3 y0 y5
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have k9:=h.q.he.2;have p0:=h.q.hv.1;have p1:=h.q.hv.2;have p3:=h.q.hL;have p4:=h.q.hi;have p6:=h.q.ha;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with t2|⟨t2,w3⟩|⟨t2,w3⟩|⟨t2,w3⟩
  ·have extraJ:=mainJ t2
   simp only[Main,JSpec72,eSpec] at extraJ
   have extra:=mainY t2
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one t2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k10 0 hw high.eq r2 p1 p0 r3 p6 wax0 hg)
   ·exact False.elim (FQ.f8 _k10 1 p0 hw p1 p6 r3 r2 wax0 high.eq hg)
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨y4,y6,y8⟩
    ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨y0,y9,t1⟩
     ·exact FQ.g16 _k26 8 high.eq r3 av p1 un h.q.hc r2 k4 hg la wax1 wax2 y8 t1 wax0
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨y4,y6⟩
    ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨y0,y9⟩
     ·rcases splitGap53 h.q.hp (by decide) (14) with y1|y1
      ·rcases h.vCases with y5|⟨y5,w0,w9,w7,m4,m9⟩
       ·rcases splitGap53 h.q.hp (by decide) (13) with t3|t3
        ·exact False.elim (FQ.f9 _k11 0 t3 high.eq p1 p0 p6 r3 r2 k9 hg wax0)
        ·rcases step53 r (28) with t7|t7
         ·exact False.elim (FQ.f9 _k11 1 p0 high.eq t3 p6 ie r3 hg t7 r2 wax0)
         ·rcases step53 k (17) with t8|t8
          ·rcases step53 i (0) with w4|w4
           ·exact False.elim (FQ.f6 _k8 2 w4 p0 r3 t8 t7 r2 wax0)
           ·rcases h.highCash64 high with ⟨m1,x0⟩|m1|⟨m1,x0,x6,u2⟩|⟨m1,x0,x6,u2⟩
            ·exact FQ.g16 _k26 9 p1 r3 w4 av t3 t2 m1 cm ie r2 p3 wax1 y6 high.eq y9 wax0
            ·exact FQ.g16 _k26 10 p1 w4 k4 cm t7 t2 t3 high.eq ut p3 wax1 y6 m1 y9 wax0
            ·exact False.elim (FQ.f9 _k11 2 p0 high.eq k9 x0 p1 r2 r3 hg y1 wax0)
            ·exact False.elim (FQ.f9 _k11 3 p0 high.eq r3 k9 r2 x6 hg y1 wax0)
          ·exact FQ.g16 _k26 11 p4 h.q.hc k4 t3 la r2 y5 t8 wax0 high.eq ut p3 wax1 y6 y9 t7
       ·exact False.elim (FQ.f6 _k8 4 high.eq w0 w7 y1 hg k9 wax0)
      ·rcases h.vCases with y5|⟨y5,w0,w9,w7,m4,m9⟩
       ·exact FQ.g15 _k17 14 y1 h.q.he.1 wax0 t2 r2 y5 k4 ut p3 wax1 y6 r3 y9 cm
       ·exact FQ.g16 _k26 12 y5 ie high.eq p4 y1 t2 wax0 k4 ut p3 wax1 y6 w0 y9 cm
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨y4,y6,y8,t4⟩
    ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨y0,y9,t1,t5⟩
     ·exact FQ.g16 _k26 13 av high.eq r2 r3 p1 h.q.hc k9 hg k4 un wax1 wax3 t4 t5 wax0
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨y4,y6,y8⟩
    ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨y0,y9,t1⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with y1|y1
      ·rcases h.vCases with y5|⟨y5,w0,w9,w7,m4,m9⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with t3|t3
        ·exact False.elim (FQ.f9 _k11 5 p1 p0 t3 p6 high.eq k9 r2 hg r3 wax0)
        ·rcases step53 k (20) with t7|t7
         ·exact FQ.g15 _k17 15 ie p0 t7 r2 t2 r3 cm t3 k4 ut p3 wax2 y8 t1 wax0
         ·rcases step53 r (22) with t8|t8
          ·exact False.elim (FQ.f5 _k7 2 hg high.eq t7 p6 t8 wax0)
          ·exact FQ.g15 _k18 0 r3 t8 t2 r2 y5 cm t3 k4 ut p3 wax2 y8 t1 wax0
       ·exact False.elim (FQ.f6 _k8 6 y1 w0 high.eq w7 k9 hg wax0)
      ·exact FQ.g15 _k18 1 y1 r3 p4 p1 t2 r2 ie cm k4 ut p3 wax2 y8 t1 wax0
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨y4,y6,y8,_⟩
    ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨y0,y9,t1,_⟩
     ·rcases h.vCases with y1|⟨y1,t9,w8,w6,m3,x2⟩
      ·exact FQ.g16 _k26 14 k9 ut lm y1 t2 high.eq cm high.w2 k4 wax1 wax2 y8 t1 wax0
      ·exact FQ.g16 _k26 15 y1 p4 high.eq t2 k9 cm high.w2 k4 ut wax1 wax2 y8 t9 t1 wax0
   ·rcases se t2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8,_⟩|⟨y4,y6⟩
     ·exact False.elim (FQ.f3 _k5 5 y4 wax0)
     ·exact False.elim (FQ.f3 _k5 6 y4 wax0)
     ·exact False.elim (FQ.f3 _k3 12 y4 wax0)
     ·exact False.elim (FQ.f3 _k4 8 y4 wax0)
     ·exact False.elim (FQ.f3 _k4 13 y4 wax0)
     ·exact False.elim (FQ.f3 _k5 1 y4 wax0)
     ·exact False.elim (FQ.f3 _k5 4 y4 wax0)
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨y0,y9⟩
      ·rcases h.vCases with y1|⟨y1,t9,w8,w6,m3,x2⟩
       ·exact FQ.g16 _k27 0 ut lm y1 t2 high.eq cm high.w2 k4 k9 p3 y7 y6 y9 wax0
       ·exact FQ.g16 _k27 1 y1 p4 high.eq t2 k9 cm high.w2 k4 ut p3 y7 y6 t9 y9 wax0
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨y4,y6⟩
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨y0,y9⟩
      ·exact FQ.g15 _k18 2 ge8 k9 p1 p4 t2 cm high.w2 k4 ut p3 wax1 y6 high.w5 y9
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 t2 with y4|⟨y4,y6⟩|y4
   ·exact FQ.g16 _k27 2 av high.eq p1 w3 y4 r2 k9 r3 k4 un p3 y y2 y3 t2
   ·exact FQ.g16 _k27 3 r3 av w3 high.eq p1 r2 t2 k9 k4 un y6 y y2 y3 y4
   ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
    ·rcases h.mains60 high with ⟨y1,t9⟩|⟨y1,t9,w8,w6⟩|⟨y1,t9,w8,w6⟩|⟨y1,t9,w8,w6,m3⟩|⟨y1,t9,w8,w6,m3⟩
     ·exact FQ.g16 _k27 4 w3 p1 t2 p6 lm y0 ie y1 high.eq p3 y y2 av y3 y4
     ·rcases splitGap53 h.q.hp (by decide) (20) with y5|y5
      ·exact False.elim (FQ.f6 _k8 7 k9 p1 p6 y5 t2 lm p0)
      ·rcases step53 r (42) with t3|t3
       ·exact False.elim (FQ.f5 _k7 3 high.eq t9 p6 y5 t3 t2)
       ·exact FQ.g16 _k27 5 high.eq t3 w3 t9 y0 t2 p4 lm k4 ut p3 y y2 y3 y4
     ·rcases step53 i (0) with y5|y5
      ·exact FQ.g16 _k27 6 w3 high.eq t2 p6 lm y5 y0 t9 k4 ut p3 y y2 y3 y4
      ·exact False.elim (FQ.f3 _k6 0 y5 y0 k9 t9)
     ·exact FQ.g16 _k27 7 y0 t2 p1 ie lm w3 high.eq k4 ut p3 y y2 t9 y3 y4
     ·exact FQ.g16 _k27 8 w3 high.eq t2 lm k9 ie t9 y0 k4 ut p3 y y2 y3 y4
    ·rcases h.mains60 high with ⟨y1,t9⟩|⟨y1,t9,w8,w6⟩|⟨y1,t9,w8,w6⟩|⟨y1,t9,w8,w6,m3⟩|⟨y1,t9,w8,w6,m3⟩
     ·exact False.elim (FQ.f1 _k0 1 y1 m2)
     ·rcases splitGap53 h.q.hp (by decide) (21) with y5|y5
      ·exact False.elim (FQ.f7 _k9 1 y0 k9 high.w2 p1 y5 high.eq y9 t2)
      ·exact FQ.g16 _k27 9 high.eq p1 w3 t2 y5 p4 ie k4 ut p3 y y2 y9 y3 y4
     ·exact False.elim (FQ.f6 _k8 8 w8 high.w2 y0 k9 p4 y9)
     ·exact False.elim (FQ.f6 _k8 9 y0 t9 ie high.w2 y9)
     ·exact False.elim (FQ.f6 _k8 10 ie t9 y0 high.w2 y9)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 t2 with y4|⟨y4,y6,y8⟩|y4
   ·exact FQ.g16 _k27 10 av w3 p1 y4 high.eq r2 k9 r3 k4 un p3 y y2 y3 t2
   ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with y1|y1
     ·exact False.elim (FQ.f6 _k8 11 k9 p1 y1 p6 lm t2 p0)
     ·exact FQ.g15 _k18 3 t2 r3 y0 y1 r2 cm h.q.he.1 k4 ut y6 y y2 y3 y4
    ·rcases splitGap53 h.q.hp (by decide) (32) with y1|y1
     ·exact False.elim (FQ.f7 _k9 2 y1 p1 y9 high.eq y0 k9 t2 high.w2)
     ·exact FQ.g16 _k27 11 y1 w3 p1 high.eq t2 ie p4 k4 ut y6 y y2 y9 y3 y4
   ·exact FQ.g15 _k18 4 y4 t2 p4 p1 k9 cm high.w2 k4 ut p3 y y2 high.w5 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k27 12 av high.eq p1 high.w2 w3 r2 k9 r3 k4 un p3 y y2 y3 t2
theorem trialCases73jpsid:JRules72 .d .psi 32 ⟨1322042689929920,1322042689929920,-3530971889092288,862501468938392,902984475607752,-1765485944546144,-459541220991528,0,33260487484900,1476605098510944,0,3615715214430502912,-547689866076844,0,55171435767067,0,16981771367392⟩ 27213778234695 5442755646939:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have p2:=h.q.hc;have p3:=h.q.hL;have p4:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 0<z ∨ 4*(k-r+w)≤ -3*32 ∨ (4*(k-r+w)= -2*32 ∧ 4*32≤yJ) ∨ (4*(k-r+w)= -32 ∧ 2*32≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,t6,w1,m5⟩|⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6⟩
  ·rcases (Narrow73.zero0 mix t0 (by decide)) with ⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4,x5⟩
   ·rcases (Narrow73.zero0 jetCost t0 (by decide)) with ⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5,m2⟩
    ·linarith only[t0,erz,ezr,p2,k4,un,t6,m5,t4,t5]
    ·linarith only[t0,erz,ezr,p2,k4,un,t6,m5,t4,m2]
   ·rcases (Narrow73.zero0 jetCost t0 (by decide)) with ⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5,m2⟩
    ·linarith only[t0,erz,ezr,p2,k4,un,t6,m5,x5,t5]
    ·linarith only[t0,erz,ezr,p2,k4,un,t6,m5,x5,m2]
  ·rcases (Narrow73.zero1 mix t0 (by decide)) with ⟨y4,y6⟩|⟨y4,y6,y8⟩
   ·rcases (Narrow73.zero1 jetCost t0 (by decide)) with ⟨y0,y9⟩|⟨y0,y9,t1⟩
    ·linarith only[erz,p2,ezr,k4,un,p3,t6,y6,y9,t0]
    ·linarith only[erz,p2,ezr,k4,un,p3,t6,y6,t1,t0]
   ·rcases (Narrow73.zero1 jetCost t0 (by decide)) with ⟨y0,y9⟩|⟨y0,y9,t1⟩
    ·linarith only[erz,p2,ezr,k4,un,p3,t6,y8,y9,t0]
    ·linarith only[erz,p2,ezr,k4,un,p3,t6,y8,t1,t0]
  ·rcases (Narrow73.zero2 mix t0 (by decide)) with ⟨y4,y6⟩
   ·rcases (Narrow73.zero2 jetCost t0 (by decide)) with ⟨y0,y9⟩
    ·linarith only[ezr,p2,erz,k4,un,p3,t6,y6,y9,t0]
  ·rcases (Narrow73.zero3 mix t0 (by decide)) with ⟨y4,y6⟩
   ·rcases (Narrow73.zero3 jetCost t0 (by decide)) with ⟨y0,y9⟩
    ·linarith only[ezr,p2,erz,k4,un,p3,t6,y6,y9,t0]
  ·rcases (Narrow73.zero4 mix t0 (by decide)) with ⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·rcases (Narrow73.zero4 jetCost t0 (by decide)) with ⟨y0,y9,t1⟩|⟨y0,y9,t1⟩|⟨y0,y9⟩
    ·rcases cashZ with y1|y1|⟨y1,t9⟩|⟨y1,t9⟩|y1
     ·rcases splitGap53 h.q.hp (by decide) (3) with y5|y5
      ·exact False.elim (FQ.f6 _k8 0 y5 h.q.hv.1 kwz ez t0)
      ·linarith only[h.so,kz,y5,ez,p2,h.b0,p4,k4,ut,p3,t6,y8,t1,t0]
     ·exact False.elim (FQ.f3 _k6 1 y4 y1)
     ·exact False.elim (FQ.f3 _k6 2 y4 y1)
     ·linarith only[h.so,kz,kwz,ez,p2,h.b0,p4,k4,ut,p3,t6,y8,t0,t9]
     ·exact False.elim (FQ.f3 _k6 3 y1 t0)
    ·linarith only[h.so,kz,kwz,ez,p2,h.b0,p4,k4,ut,p3,t6,y8,t1,t0]
    ·exact False.elim (FQ.f3 _k5 14 y4 y0)
   ·rcases (Narrow73.zero4 jetCost t0 (by decide)) with ⟨y0,y9,t1⟩|⟨y0,y9,t1⟩|⟨y0,y9⟩
    ·linarith only[h.so,kz,kwz,ez,p2,h.b0,p4,k4,ut,p3,t6,y8,t1,t0]
    ·linarith only[h.so,kz,kwz,ez,p2,h.b0,p4,k4,ut,p3,t6,y8,t1,t0]
    ·exact False.elim (FQ.f3 _k5 14 y4 y0)
   ·rcases (Narrow73.zero4 jetCost t0 (by decide)) with ⟨y0,y9,t1⟩|⟨y0,y9,t1⟩|⟨y0,y9⟩
    ·exact False.elim (FQ.f3 _k5 14 y0 y4)
    ·exact False.elim (FQ.f3 _k5 14 y0 y4)
    ·linarith only[ez,kwz,h.q.he.2,p2,p4,kz,k4,ut,p3,t6,y6,y9,y4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have k9:=h.q.he.2;have p1:=h.q.hv.2;have p2:=h.q.hc;have p3:=h.q.hL;have p4:=h.q.hi;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6,w1⟩|⟨t0,t6,w1⟩|⟨t0,t6⟩
  ·rcases costs53 mix hp with ⟨y4,y6⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·rcases hf with y0|y0
    ·linarith only[p4,y0,k9,h.q.hK,r3,p2,r2,p1,k4,ut,p3,t6,y6,jetCost,hg]
    ·linarith only[t0,y0,k9,r3,p2,r2,p1,av,k4,un,p3,t6,y6,jetCost,hg]
   ·rcases hf with y0|y0
    ·linarith only[r3,y4,k9,p4,p1,p2,r2,y0,k4,ut,p3,t6,y8,jetCost,hg]
    ·linarith only[r3,t0,k9,p1,p2,r2,av,y0,k4,un,p3,t6,y8,jetCost,hg]
   ·exact False.elim (FQ.f3 _k3 2 t0 y4)
   ·exact False.elim (FQ.f3 _k3 3 t0 y4)
  ·rcases costs53 mix hp with ⟨y4,y6⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·exact False.elim (FQ.f3 _k3 4 t0 y4)
   ·rcases hf with y0|y0
    ·linarith only[r3,t0,p1,p4,p2,r2,k9,y0,k4,ut,p3,t6,y8,jetCost,hg]
    ·rcases step53 r (36) with y1|y1
     ·rcases h.vCases with y5|⟨y5,w0,w9,w7,m4,m9⟩
      ·rcases step53 r (34) with t3|t3
       ·exact False.elim (FQ.f8 _k10 4 r3 t0 h.q.ha p1 r2 t3 y0 h.q.hv.1 hg)
       ·rcases h.bucket hg with t7|⟨t7,m6⟩|⟨t7,m6⟩|⟨t7,m6⟩
        ·rcases step53 i (0) with t8|t8
         ·rcases step53 k (14) with w4|w4
          ·exact False.elim (FQ.f6 _k8 12 t0 t8 t3 r3 r2 h.q.hv.1 w4)
          ·linarith only[cm,t0,k9,p4,y5,t7,av,y0,k4,h.q.ha,p3,t6,y8,jetCost,w4]
         ·rcases step53 k (13) with w4|w4
          ·exact False.elim (FQ.f6 _k8 13 p1 t0 w4 r3 r2 h.q.hv.1 t3)
          ·linarith only[cm,k9,t0,t8,ut,t7,w4,k4,y5,p3,t6,y8,jetCost,t3]
        ·exact False.elim (FQ.f2 _k1 4 gr y1 t7)
        ·exact False.elim (FQ.f2 _k1 5 gr y1 t7)
        ·exact False.elim (FQ.f2 _k1 6 gr y1 t7)
      ·exact False.elim (FQ.f5 _k7 4 w7 t0 y1 w0 y0 hg)
     ·rcases h.bucket hg with y5|⟨y5,w0⟩|⟨y5,w0⟩|⟨y5,w0⟩
      ·rcases h.vCases with t3|⟨t3,m0,m8,x4,u0,u1⟩
       ·linarith only[cm,t0,t3,r3,y5,r2,k9,k4,ut,p3,t6,y8,jetCost,y1]
       ·rcases step53 k (16) with t7|t7
        ·exact False.elim (FQ.f3 _k6 4 t0 t7 x4 y1)
        ·linarith only[cm,t0,p4,k9,ie,y1,y5,t7,k4,ut,p3,t6,y8,jetCost]
      ·linarith only[av,t0,w0,y0,k9,r2,r3,p1,k4,un,p3,t6,y8,jetCost,y5]
      ·linarith only[w0,p1,r3,y0,t0,r2,k9,av,k4,un,p3,t6,y8,jetCost,y5]
      ·linarith only[t0,p1,r3,w0,y0,r2,k9,av,k4,un,p3,t6,y8,jetCost,y5]
   ·exact False.elim (FQ.f3 _k2 8 t0 y4)
   ·exact False.elim (FQ.f3 _k2 12 t0 y4)
  ·rcases costs53 mix hp with ⟨y4,y6⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·exact False.elim (FQ.f3 _k3 5 y4 t0)
   ·exact False.elim (FQ.f3 _k3 6 y6 t0)
   ·rcases hf with y0|y0
    ·linarith only[r3,y0,k9,p4,p2,r2,hg,p1,k4,ut,y6,w1,y8,jetCost,t0]
    ·rcases step53 r (33) with y1|y1
     ·rcases h.vCases with y5|⟨y5,w0,w9,w7,m4,m9⟩
      ·linarith only[y0,ie,cm,ef,r3,r2,y5,her,t0,ut,k4,y6,w1,y8,jetCost,h.q.ha]
      ·exact False.elim (FQ.f5 _k7 0 w7 y0 w0 y4 hg y1)
     ·rcases h.bucket hg with y5|⟨y5,w0⟩|⟨y5,w0⟩|⟨y5,w0⟩
      ·rcases h.vCases with t3|⟨t3,m0,m8,x4,u0,u1⟩
       ·linarith only[cm,r3,t3,y5,r2,y1,k4,ut,y6,w1,y8,ef,jetCost,t0]
       ·rcases splitGap53 h.q.hp (by decide) (16) with t7|t7
        ·exact False.elim (FQ.f2 _k1 1 t7 k9 y1)
        ·linarith only[k9,cm,ie,p4,r3,y5,r2,t7,k4,ut,y6,w1,y8,jetCost,t0]
      ·linarith only[y5,r3,av,w0,p1,r2,k9,y0,k4,un,y6,w1,y8,jetCost,y4]
      ·linarith only[y0,w0,p1,y4,r3,r2,av,k9,k4,un,y6,w1,y8,jetCost,y5]
      ·linarith only[av,y4,k9,w0,y0,r2,r3,p1,k4,un,y6,w1,y8,jetCost,y5]
   ·linarith only[hw,ef,ie,k9,gr,r2,cm,p4,k4,ut,p3,w1,y6,jetCost,y4]
  ·rcases costs53 mix hp with ⟨y4,y6⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·exact False.elim (FQ.f3 _k3 7 y4 t0)
   ·exact False.elim (FQ.f3 _k3 8 y6 t0)
   ·exact False.elim (FQ.f3 _k3 9 y4 t0)
   ·linarith only[hw,ef,ie,k9,gr,r2,ut,cm,k4,p4,p3,w1,y6,jetCost,t0]
  ·rcases costs53 mix hp with ⟨y4,y6⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·exact False.elim (FQ.f3 _k3 10 y4 t0)
   ·exact False.elim (FQ.f3 _k3 11 y6 t0)
   ·exact False.elim (FQ.f3 _k3 12 y4 t0)
   ·linarith only[hw,ef,ie,k9,gr,r2,k4,cm,p4,ut,p3,t6,y6,jetCost,t0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have k9:=h.q.he.2;have p1:=h.q.hv.2;have p2:=h.q.hc;have p4:=h.q.hi;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with t2|t2
  ·specialize eqn2 t2
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 t2
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn t2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn2 with ⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,y0,wax1,y6,hg,lmu3,y9]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,y0,wax1,y6,hg,lmu3,y9]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,t5,y0,wax1,y6,hg,y9]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,t5,y0,wax1,y6,hg,y9]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y0,p2,r2,k9,av,k4,un,t5,y1,wax1,y6,hg,lmu3]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,p2,r2,av,k9,k4,un,t5,y5,wax1,y6,y4,hg,y9]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t5,wax1,y6,y4,hg,y5,y9]
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,t1,wax1,y6,y4,hg,y5,y0]
       ·linarith only[r3,hk,p1,y5,p2,r2,y4,k9,k4,ut,t1,wax1,y6,p4,hg,y0]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y5,p2,r2,av,k9,k4,un,t1,wax1,y6,y4,hg,y0]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t1,wax1,y6,y4,hg,y5,y0]
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,y9,wax1,t4,hg,y0,y6]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,y9,wax1,t4,hg,y0,y6]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,t5,y0,wax1,t4,hg,y6]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,t5,y0,wax1,t4,hg,y6]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y0,p2,r2,k9,av,k4,un,t5,y1,wax1,t4,hg,lmu3]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,p2,r2,av,k9,k4,un,t5,y5,wax1,t4,y4,hg,y6]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t5,wax1,t4,y4,hg,y5,y6]
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,t1,wax1,t4,y4,hg,y5,y0]
       ·linarith only[r3,hk,p1,y5,p2,r2,k9,k4,ut,t1,wax1,t4,p4,hg,y4,y0]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y5,p2,r2,av,k9,k4,un,t1,wax1,t4,y4,hg,y0]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t1,wax1,t4,y4,hg,y5,y0]
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,y9,y1,wax1,t4,hg,y0,y6]
      ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,y9,y1,wax1,t4,hg,y0,y6]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,t5,y1,wax1,t4,hg,y0,y6]
      ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t5,y1,wax1,t4,hg,y0,y6]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y0,p2,r2,k9,av,k4,un,t5,y1,wax1,t4,hg,lmu3]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y4,p2,r2,av,k9,k4,un,t5,y5,wax1,t4,lmu2,hg]
       ·rcases nu with t3|t3
        ·linarith only[r3,hk,p1,p2,r2,av,k9,k4,un,t5,t3,wax1,t4,wax0,hg,y6]
        ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t5,wax1,t4,wax0,t3,hg,y6]
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,t1,wax1,t4,y4,hg,y5,y0]
       ·rcases nu with t3|t3
        ·linarith only[r3,hk,p1,p2,r2,av,k9,k4,un,t1,wax1,t4,wax0,hg,t3,y0]
        ·linarith only[r3,hk,p1,p2,r2,wax0,k9,k4,ut,t1,wax1,t4,p4,t3,hg,y0]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y5,p2,r2,av,k9,k4,un,t1,wax1,t4,y4,hg,y0]
       ·rcases nu with t3|t3
        ·linarith only[r3,hk,p1,t3,p2,r2,av,k9,k4,un,t1,wax1,t4,wax0,hg,y0]
        ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t1,wax1,t4,wax0,t3,hg,y0]
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,y9,wax1,y4,hg,y0,y8]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,y9,wax1,y4,hg,y0,y8]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,t5,wax1,y4,hg,y0,y8]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,t5,wax1,y4,hg,y0,y8]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,t5,wax1,y4,hg,y0,y8]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,t5,wax1,y4,hg,y0,y8]
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·rcases nu with t3|t3
        ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,t1,wax1,y4,wax0,t3,hg,y8]
        ·linarith only[r3,hk,p1,t3,p2,r2,wax0,k9,k4,ut,t1,wax1,y4,p4,hg,y8]
       ·rcases nu with t3|t3
        ·linarith only[r3,hk,p1,p2,r2,av,k9,k4,un,t1,wax1,y4,wax0,hg,t3,y8]
        ·linarith only[r3,hk,p1,p2,r2,wax0,k9,k4,ut,t1,wax1,y4,p4,t3,hg,y8]
      ·rcases nu2 with y5|y5
       ·rcases nu with t3|t3
        ·linarith only[r3,hk,p1,p2,r2,av,k9,k4,un,t1,wax1,y4,wax0,t3,hg,y8]
        ·linarith only[r3,hk,p1,p2,r2,wax0,k9,k4,ut,t1,wax1,y4,p4,hg,t3,y8]
       ·rcases nu with t3|t3
        ·linarith only[r3,hk,p1,t3,p2,r2,av,k9,k4,un,t1,wax1,y4,wax0,hg,y8]
        ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t1,wax1,y4,wax0,t3,hg,y8]
   ·rcases eqn2 with ⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,wax3,y9,y6,hg,y0,wax1]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,wax3,y9,y6,hg,y0,wax1]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,wax3,y0,t5,y6,hg,wax1]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,wax3,y0,t5,y6,hg,wax1]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y0,p2,r2,k9,av,k4,un,wax3,y1,t5,y6,hg,lmu3]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,p2,r2,av,k9,k4,un,wax3,y5,t5,y6,y4,hg,wax1]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,wax3,t5,y6,y4,hg,y5,wax1]
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,wax3,t1,y6,y4,hg,y5,y0]
       ·linarith only[r3,hk,p1,y5,p2,r2,y4,k9,k4,ut,wax3,t1,y6,p4,hg,y0]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y5,p2,r2,av,k9,k4,un,wax3,t1,y6,y4,hg,y0]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,wax3,t1,y6,y4,hg,y5,y0]
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,wax3,y9,t4,hg,y0,wax1]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,wax3,y9,t4,hg,y0,wax1]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,wax3,y0,t5,t4,hg,wax1]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,wax3,y0,t5,t4,hg,wax1]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y0,p2,r2,k9,av,k4,un,wax3,y1,t5,t4,hg,lmu3]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,p2,r2,av,k9,k4,un,wax3,y5,t5,t4,y4,hg,wax1]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,wax3,t5,t4,y4,hg,y5,wax1]
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,wax3,t1,t4,y4,hg,y5,y0]
       ·linarith only[r3,hk,p1,y5,p2,r2,k9,k4,ut,wax3,t1,t4,p4,hg,y4,y0]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y5,p2,r2,av,k9,k4,un,wax3,t1,t4,y4,hg,y0]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,wax3,t1,t4,y4,hg,y5,y0]
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,wax3,y1,y9,t4,hg,y0,wax1]
      ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,wax3,y1,y9,t4,hg,y0,wax1]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,wax3,y1,t5,t4,hg,y0,wax1]
      ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,wax3,y1,t5,t4,hg,y0,wax1]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y0,p2,r2,k9,av,k4,un,wax3,y1,t5,t4,hg,lmu3]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y4,p2,r2,av,k9,k4,un,wax3,y5,t5,t4,lmu2,hg]
       ·rcases nu with t3|t3
        ·linarith only[r3,hk,p1,p2,r2,av,k9,k4,un,wax3,t3,t5,t4,wax0,hg,wax1]
        ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,wax3,t5,t4,wax0,t3,hg,wax1]
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,wax3,t1,t4,y4,hg,y5,y0]
       ·linarith only[r3,hk,p1,y5,p2,r2,k9,k4,ut,wax3,t1,t4,p4,hg,y4,y0]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y5,p2,r2,av,k9,k4,un,wax3,t1,t4,y4,hg,y0]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,wax3,t1,t4,y4,hg,y5,y0]
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,wax3,y9,y4,hg,y0,y8]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,wax3,y9,y4,hg,y0,y8]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,wax3,t5,y4,hg,y0,y8]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,wax3,t5,y4,hg,y0,y8]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,wax3,t5,y4,hg,y0,y8]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,wax3,t5,y4,hg,y0,y8]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,rv,y1,t2,r2,k9,av,k4,un,wax3,t1,cm,lmu3,y8]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y5,t2,r2,av,k9,k4,un,rv,wax3,t1,lmu2,cm,y8]
       ·rcases nu with t3|t3
        ·linarith only[r3,hk,p1,t3,p2,r2,av,k9,k4,un,wax3,t1,y4,wax0,hg,y8]
        ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,wax3,t1,y4,wax0,t3,hg,y8]
   ·rcases eqn2 with ⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,y9,y1,wax1,y6,hg,y0,wax3]
      ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,y9,y1,wax1,y6,hg,y0,wax3]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,t5,y1,wax1,y6,hg,y0,wax3]
      ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t5,y1,wax1,y6,hg,y0,wax3]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y0,p2,r2,k9,av,k4,un,t5,y1,y6,hg,lmu3,wax3]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,p2,r2,av,k9,k4,un,t5,y5,wax1,y6,y4,hg,wax3]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t5,wax1,y6,y4,hg,y5,wax3]
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,t1,y0,y6,y4,hg,y5,wax3]
       ·linarith only[r3,hk,p1,y5,p2,r2,y4,k9,k4,ut,t1,y0,y6,p4,hg,wax3]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y5,p2,r2,av,k9,k4,un,t1,y0,y6,y4,hg,wax3]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t1,y0,y6,y4,hg,y5,wax3]
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,y9,y1,wax1,t4,hg,y0,wax3]
      ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,y9,y1,wax1,t4,hg,y0,wax3]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,t5,y1,wax1,t4,hg,y0,wax3]
      ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t5,y1,wax1,t4,hg,y0,wax3]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y0,p2,r2,k9,av,k4,un,t5,y1,t4,hg,lmu3,wax3]
      ·linarith only[r3,hk,p1,p4,y0,p2,r2,k9,k4,ut,t5,y1,t4,hg,lmu3,wax3]
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,t1,y0,t4,y4,hg,y5,wax3]
       ·linarith only[r3,hk,p1,y5,p2,r2,k9,k4,ut,t1,y0,t4,p4,hg,y4,wax3]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y5,p2,r2,av,k9,k4,un,t1,y0,t4,y4,hg,wax3]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t1,y0,t4,y4,hg,y5,wax3]
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,y9,y1,wax1,t4,hg,y0,wax3]
      ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,y9,y1,wax1,t4,hg,y0,wax3]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,t5,y1,wax1,t4,hg,y0,wax3]
      ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t5,y1,wax1,t4,hg,y0,wax3]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y0,p2,r2,k9,av,k4,un,t5,y1,t4,hg,lmu3,wax3]
      ·linarith only[r3,hk,p1,p4,y0,p2,r2,k9,k4,ut,t5,y1,t4,hg,lmu3,wax3]
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,t1,y0,t4,y4,hg,y5,wax3]
       ·linarith only[r3,hk,p1,y5,p2,r2,k9,k4,ut,t1,y0,t4,p4,hg,y4,wax3]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y5,p2,r2,av,k9,k4,un,t1,y0,t4,y4,hg,wax3]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t1,y0,t4,y4,hg,y5,wax3]
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,y9,y8,y4,hg,y0,wax3]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,y9,y8,y4,hg,y0,wax3]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,t5,y8,y4,hg,y0,wax3]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,t5,y8,y4,hg,y0,wax3]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,t5,y8,y4,hg,y0,wax3]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,t5,y8,y4,hg,y0,wax3]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,rv,y1,t2,r2,k9,av,k4,un,t1,y8,cm,lmu3,wax3]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y5,t2,r2,av,k9,k4,un,rv,t1,y8,lmu2,cm,wax3]
       ·rcases nu with t3|t3
        ·linarith only[r3,hk,p1,t3,p2,r2,av,k9,k4,un,t1,y8,y4,wax0,hg,wax3]
        ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t1,y8,y4,wax0,t3,hg,wax3]
   ·rcases eqn2 with ⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,y9,wax0,y6,hg,y0,wax2]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,y9,wax0,y6,hg,y0,wax2]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,t5,wax0,y6,hg,y0,wax2]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,t5,wax0,y6,hg,y0,wax2]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,t5,wax0,y6,hg,y0,wax2]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,t5,wax0,y6,hg,y0,wax2]
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,t1,wax0,y6,y4,hg,y5,wax2]
       ·linarith only[r3,hk,p1,y5,p2,r2,y4,k9,k4,ut,t1,wax0,y6,p4,hg,wax2]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y5,p2,r2,av,k9,k4,un,t1,wax0,y6,y4,hg,wax2]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t1,wax0,y6,y4,hg,y5,wax2]
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,y9,wax0,t4,hg,y0,wax2]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,y9,wax0,t4,hg,y0,wax2]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,t5,wax0,t4,hg,y0,wax2]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,t5,wax0,t4,hg,y0,wax2]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,t5,wax0,t4,hg,y0,wax2]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,t5,wax0,t4,hg,y0,wax2]
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,t1,wax0,t4,y4,hg,y5,wax2]
       ·linarith only[r3,hk,p1,y5,p2,r2,k9,k4,ut,t1,wax0,t4,p4,hg,y4,wax2]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y5,p2,r2,av,k9,k4,un,t1,wax0,t4,y4,hg,wax2]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t1,wax0,t4,y4,hg,y5,wax2]
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,y9,wax0,t4,hg,y0,wax2]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,y9,wax0,t4,hg,y0,wax2]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,t5,wax0,t4,hg,y0,wax2]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,t5,wax0,t4,hg,y0,wax2]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,t5,wax0,t4,hg,y0,wax2]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,t5,wax0,t4,hg,y0,wax2]
     ·rcases nu3 with y1|y1
      ·rcases nu2 with y5|y5
       ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,t1,wax0,t4,y4,hg,y5,wax2]
       ·linarith only[r3,hk,p1,y5,p2,r2,k9,k4,ut,t1,wax0,t4,p4,hg,y4,wax2]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y5,p2,r2,av,k9,k4,un,t1,wax0,t4,y4,hg,wax2]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,t1,wax0,t4,y4,hg,y5,wax2]
    ·rcases eqn3 with ⟨y0,y9⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1,t5⟩|⟨y0,y9,t1⟩
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,y9,y8,wax0,hg,y0,wax2]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,y9,y8,wax0,hg,y0,wax2]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,t5,y8,wax0,hg,y0,wax2]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,t5,y8,wax0,hg,y0,wax2]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,y1,p2,r2,k9,av,k4,un,t5,y8,wax0,hg,y0,wax2]
      ·linarith only[r3,hk,p1,p4,y1,p2,r2,k9,k4,ut,t5,y8,wax0,hg,y0,wax2]
     ·rcases nu3 with y1|y1
      ·linarith only[hk,p1,r3,rv,y1,t2,r2,k9,av,k4,un,t1,y8,cm,lmu3,wax2]
      ·rcases nu2 with y5|y5
       ·linarith only[r3,hk,p1,y5,t2,r2,av,k9,k4,un,rv,t1,y8,lmu2,cm,wax2]
       ·rcases nu with t3|t3
        ·linarith only[r3,hk,p1,t3,t2,r2,av,k9,k4,un,rv,t1,y8,lmu,cm,wax2]
        ·rcases nearDiv53 nuq3 with t7|⟨t7,m6⟩
         ·linarith only[r3,hk,p1,p4,y1,t2,r2,k9,k4,ut,t1,y8,wax0,t7,cm,wax2]
         ·rcases h.vCases with t8|⟨t8,x1,x8,u3,u9,k0⟩
          ·linarith only[re,t8,hk,t2,h.q.hK,rv,k4,ut,t1,y8,wax0,cm,wax2]
          ·have vr:=hv t8
           rcases nearDiv53 nuq2 with w4|⟨w4,x9⟩
           ·linarith only[r3,p1,hk,t2,r2,p4,k9,k4,ut,t1,y8,wax0,w4,cm,y5,wax2]
           ·rcases nearDiv53 nuq with m1|⟨m1,x0⟩
            ·linarith only[r3,p1,t2,r2,p4,k9,k4,ut,t1,y8,wax0,m1,t3,cm,hk,wax2]
            ·rcases splitGap53 h.q.hp (by decide) (0) with x3|x3
             ·exact False.elim (FQ.f2 _k1 2 vr k9 x3)
             ·linarith only[x3,ie,p4,t2,r2,r3,k4,ut,t1,y8,wax0,hk,k9,cm,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with y4|y4
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·linarith only[hk,p1,r3,y4,av,r2,k9,cm,k4,un,y2,y,hL,lmu3,y1,y3,y0,t2]
     ·linarith only[cm,hk,p1,y1,y4,r3,r2,p4,k9,k4,un,y,rv,lmu3,y2,av,y3,y0,t2]
    ·rcases nu with y1|y1
     ·linarith only[cm,hk,p1,y0,y4,r3,r2,p4,k9,k4,un,y2,lmu3,rv,y,av,y3,y1,t2]
     ·linarith only[cm,hk,p1,y0,y4,r3,r2,p4,k9,k4,un,y2,rv,y,y1,av,y3,lmu3,t2]
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·linarith only[cm,hk,p1,y4,y0,r3,r2,p4,k9,k4,un,lmu2,y,y2,y1,av,y3,lmu3,t2]
     ·linarith only[cm,hk,p1,y0,r3,r2,p4,k9,k4,un,y,rv,lmu2,y2,av,y3,y1,t2]
    ·rcases nu with y1|y1
     ·linarith only[cm,hk,p1,y1,r3,r2,p4,k9,k4,un,y2,lmu,rv,y,av,y3,y0,t2]
     ·linarith only[r3,hk,p1,p4,y4,k9,r2,cm,k4,ut,y2,rv,y,lmu3,y1,y3,y0,t2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have k8:=h.q.he.1;have k9:=h.q.he.2;have p0:=h.q.hv.1;have p1:=h.q.hv.2;have p3:=h.q.hL;have p4:=h.q.hi;have p6:=h.q.ha;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with t2|⟨t2,w3⟩|⟨t2,w3⟩|⟨t2,w3⟩
  ·have extraJ:=mainJ t2
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY t2
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one t2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k10 0 hw high.eq r2 p1 p0 r3 p6 wax0 hg)
   ·exact False.elim (FQ.f8 _k10 1 p0 hw p1 p6 r3 r2 wax0 high.eq hg)
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨y4,y6,y8⟩
    ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨y0,y9,t1⟩
     ·rcases h.vCases with y1|⟨y1,t9,w8,w6,m3,x2⟩
      ·rcases step53 r (31) with y5|y5
       ·exact False.elim (FQ.f8 _k10 2 r3 high.eq p0 p6 r2 hg y5 p1 wax0)
       ·rcases splitGap53 h.q.hp (by decide) (15) with t3|t3
        ·exact False.elim (FQ.f2 _k1 3 t3 k9 y5)
        ·exact False.elim (FQ.f7 _k9 0 p0 r3 ie r2 t3 hw p1 wax0)
      ·exact False.elim (FQ.f5 _k7 1 w6 high.eq t9 hg hw wax0)
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨y4,y6⟩
    ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨y0,y9⟩
     ·rcases splitGap53 h.q.hp (by decide) (14) with y1|y1
      ·rcases h.vCases with y5|⟨y5,w0,w9,w7,m4,m9⟩
       ·rcases splitGap53 h.q.hp (by decide) (13) with t3|t3
        ·exact False.elim (FQ.f9 _k11 0 t3 high.eq p1 p0 p6 r3 r2 k9 hg wax0)
        ·rcases step53 r (28) with t7|t7
         ·exact False.elim (FQ.f9 _k11 1 p0 high.eq t3 p6 ie r3 hg t7 r2 wax0)
         ·rcases step53 k (17) with t8|t8
          ·rcases step53 i (0) with w4|w4
           ·exact False.elim (FQ.f6 _k8 2 w4 p0 r3 t8 t7 r2 wax0)
           ·rcases h.highCash64 high with ⟨m1,x0⟩|m1|⟨m1,x0,x6,u2⟩|⟨m1,x0,x6,u2⟩
            ·linarith only[p1,r3,w4,av,t3,t2,m1,cm,ie,r2,p3,wax1,y6,high.eq,wax0,y9]
            ·linarith only[p1,w4,k4,cm,t7,t2,t3,high.eq,ut,p3,wax1,y6,m1,wax0,y9]
            ·exact False.elim (FQ.f9 _k11 2 p0 high.eq k9 x0 p1 r2 r3 hg y1 wax0)
            ·exact False.elim (FQ.f9 _k11 3 p0 high.eq r3 k9 r2 x6 hg y1 wax0)
          ·linarith only[p4,h.q.hc,k4,k9,la,r2,y5,t8,wax0,high.eq,ut,p3,wax1,y6,t7,y9]
       ·exact False.elim (FQ.f6 _k8 4 high.eq w0 w7 y1 hg k9 wax0)
      ·rcases h.vCases with y5|⟨y5,w0,w9,w7,m4,m9⟩
       ·linarith only[y1,k8,wax0,t2,r2,y5,k4,ut,p3,wax1,y6,r3,cm,y9]
       ·linarith only[y5,ie,high.eq,p4,y1,t2,wax0,k4,ut,p3,wax1,y6,w0,cm,y9]
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨y4,y6,y8,t4⟩
    ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨y0,y9,t1,t5⟩
     ·linarith only[av,high.eq,r2,r3,p1,h.q.hc,k9,t5,k4,un,wax1,wax3,t4,hg,wax0]
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨y4,y6,y8⟩
    ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨y0,y9,t1⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with y1|y1
      ·rcases h.vCases with y5|⟨y5,w0,w9,w7,m4,m9⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with t3|t3
        ·exact False.elim (FQ.f9 _k11 5 p1 p0 t3 p6 high.eq k9 r2 hg r3 wax0)
        ·rcases step53 k (20) with t7|t7
         ·linarith only[ie,p0,t7,r2,t2,r3,cm,t3,k4,ut,p3,wax2,y8,t1,wax0]
         ·rcases step53 r (22) with t8|t8
          ·exact False.elim (FQ.f5 _k7 2 hg high.eq t7 p6 t8 wax0)
          ·linarith only[r3,t8,t2,r2,y5,cm,t3,k4,ut,p3,wax2,y8,t1,wax0]
       ·exact False.elim (FQ.f6 _k8 6 y1 w0 high.eq w7 k9 hg wax0)
      ·linarith only[y1,r3,p4,p1,t2,r2,ie,cm,k4,ut,p3,wax2,y8,t1,wax0]
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨y4,y6,y8,_⟩
    ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨y0,y9,t1,_⟩
     ·rcases h.vCases with y1|⟨y1,t9,w8,w6,m3,x2⟩
      ·rcases h.mains60 high with ⟨y5,w0⟩|⟨y5,w0,w9,w7⟩|⟨y5,w0,w9,w7⟩|⟨y5,w0,w9,w7,m4⟩|⟨y5,w0,w9,w7,m4⟩
       ·linarith only[y1,k8,p6,lm,t2,ie,high.eq,y5,cm,wax1,wax2,y8,av,t1,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with t3|t3
        ·linarith only[av,p1,w0,t3,lm,h.q.hc,hg,k9,k4,un,wax1,wax2,y8,t1,wax0]
        ·linarith only[high.eq,k8,y1,t3,t2,cm,p4,k4,ut,wax1,wax2,y8,w0,t1,wax0]
       ·linarith only[high.eq,cm,p6,t2,k9,w0,lm,k4,ut,wax1,wax2,y8,y1,t1,wax0]
       ·linarith only[p4,w0,high.eq,ie,t2,lm,cm,y1,k4,ut,wax1,wax2,y8,t1,wax0]
       ·linarith only[p4,cm,y1,high.eq,t2,ie,w0,lm,k4,ut,wax1,wax2,y8,t1,wax0]
      ·linarith only[y1,p4,high.eq,t2,k9,cm,high.w2,k4,ut,wax1,wax2,y8,t9,t1,wax0]
   ·rcases se t2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8,_⟩|⟨y4,y6⟩
     ·exact False.elim (FQ.f3 _k5 5 y4 wax0)
     ·exact False.elim (FQ.f3 _k5 6 y4 wax0)
     ·exact False.elim (FQ.f3 _k3 12 y4 wax0)
     ·exact False.elim (FQ.f3 _k4 8 y4 wax0)
     ·exact False.elim (FQ.f3 _k4 13 y4 wax0)
     ·exact False.elim (FQ.f3 _k5 1 y4 wax0)
     ·exact False.elim (FQ.f3 _k5 4 y4 wax0)
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨y0,y9⟩
      ·rcases h.vCases with y1|⟨y1,t9,w8,w6,m3,x2⟩
       ·linarith only[p4,lm,high.eq,ie,t2,y1,cm,high.w2,k4,ut,p3,y7,y6,y9,wax0]
       ·linarith only[y1,p4,high.eq,t2,k9,cm,high.w2,k4,ut,p3,y7,y6,t9,y9,wax0]
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨y4,y6⟩
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨y0,y9⟩
      ·linarith only[ge8,ie,p1,p4,t2,cm,high.w2,k4,ut,p3,wax1,y6,high.w5,y9]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 t2 with y4|⟨y4,y6⟩|y4
   ·linarith only[av,high.eq,p1,w3,y4,r2,k9,r3,k4,un,p3,y,y2,y3,t2]
   ·linarith only[r3,av,w3,high.eq,p1,r2,t2,k9,k4,un,y6,y,y2,y3,y4]
   ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
    ·linarith only[y4,ie,lm,w3,high.eq,y0,av,t2,k8,k4,un,p3,y,y2,y3]
    ·linarith only[y4,p4,w3,high.eq,k9,t2,high.w2,k4,ut,p3,y,y2,y9,y3,y0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 t2 with y4|⟨y4,y6,y8⟩|y4
   ·linarith only[av,w3,p1,y4,high.eq,r2,k9,r3,k4,un,p3,y,y2,y3,t2]
   ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
    ·linarith only[t2,lm,y0,p6,high.eq,k8,ie,cm,k4,ut,y6,y,y2,y3,y4]
    ·linarith only[y0,t2,p4,high.eq,high.w2,k9,cm,k4,ut,y6,y,y2,y9,y3,y4]
   ·linarith only[y4,t2,p4,p1,ie,cm,high.w2,k4,ut,p3,y,y2,high.w5,y3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,p1,high.w2,w3,r2,k9,r3,k4,un,p3,y,y2,y3,t2]
private theorem geFartrialCases73jpsiz {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem trialCases73jpsiz:JRules72 .z .psi 32 ⟨103841877612888,103841877612888,-400429363393032,94641501663204,105573180033312,-200214681696516,-9200375949684,0,38643844461618,160162067312056,0,410039668114464768,-109624970709021,0,15037100272925,0,2155818785719⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have p2:=h.q.hc;have p3:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,zSpec72] at jetCost
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,t6,w1,m5⟩|⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6⟩
  ·linarith only[t0,erz,ezr,p2,k4,un,t6,m5]
  ·linarith only[erz,p2,ezr,k4,un,p3,t6,t0]
  ·linarith only[ezr,p2,erz,k4,un,p3,t6,t0]
  ·linarith only[ezr,p2,erz,k4,un,p3,t6,t0]
  ·rcases splitGap53 h.q.hp (by decide) (3) with y4|y4
   ·exact False.elim (FQ.f6 _k8 0 y4 h.q.hv.1 kwz ez t0)
   ·rcases h.neg hz with y0|⟨y0,y9⟩
    ·linarith only[y0,kz,y4,ez,p2,h.q.hi,k4,ut,p3,t6,t0]
    ·linarith only[ut,y9,y0,p2,h.q.hi,k4,ez,p3,t6,t0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have k9:=h.q.he.2;have p1:=h.q.hv.2;have p2:=h.q.hc;have p3:=h.q.hL;have p4:=h.q.hi;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6,w1⟩|⟨t0,t6,w1⟩|⟨t0,t6⟩
  ·rcases geFartrialCases73jpsiz more with y4|y4|y4
   ·rcases hf with y0|y0
    ·linarith only[r3,y4,k9,p4,p1,p2,r2,y0,k4,ut,p3,t6,hg]
    ·linarith only[r3,t0,k9,p1,p2,r2,av,y0,k4,un,p3,t6,hg]
   ·linarith only[t0,y4,k9,r3,p2,r2,p1,av,k4,un,p3,t6,hg]
   ·linarith only[r3,y4,p1,p4,p2,r2,k9,t0,k4,ut,p3,t6,hg]
  ·rcases hf with y4|y4
   ·linarith only[r3,t0,p1,p4,p2,r2,k9,y4,k4,ut,p3,t6,hg]
   ·rcases step53 r (36) with y0|y0
    ·rcases h.vCases with y1|⟨y1,t9,w8,w6,m3,x2⟩
     ·rcases step53 r (34) with y5|y5
      ·exact False.elim (FQ.f8 _k10 4 r3 t0 h.q.ha p1 r2 y5 y4 h.q.hv.1 hg)
      ·rcases h.bucket hg with t3|⟨t3,m0⟩|⟨t3,m0⟩|⟨t3,m0⟩
       ·rcases step53 i (0) with t7|t7
        ·rcases step53 k (14) with t8|t8
         ·exact False.elim (FQ.f6 _k8 12 t0 t7 y5 r3 r2 h.q.hv.1 t8)
         ·linarith only[cm,t0,k9,p4,y1,p2,av,y4,k4,h.q.ha,p3,t6,t8]
        ·rcases step53 k (13) with t8|t8
         ·exact False.elim (FQ.f6 _k8 13 p1 t0 t8 r3 r2 h.q.hv.1 y5)
         ·linarith only[cm,k9,t0,t7,ut,t3,t8,k4,y1,p3,t6,y5]
       ·exact False.elim (FQ.f2 _k1 4 gr y0 t3)
       ·exact False.elim (FQ.f2 _k1 5 gr y0 t3)
       ·exact False.elim (FQ.f2 _k1 6 gr y0 t3)
     ·exact False.elim (FQ.f5 _k7 4 w6 t0 y0 t9 y4 hg)
    ·rcases h.bucket hg with y1|⟨y1,t9⟩|⟨y1,t9⟩|⟨y1,t9⟩
     ·rcases h.vCases with y5|⟨y5,w0,w9,w7,m4,m9⟩
      ·linarith only[cm,t0,y5,r3,y1,r2,k9,k4,ut,p3,t6,y0]
      ·rcases step53 k (16) with t3|t3
       ·exact False.elim (FQ.f3 _k6 4 t0 t3 w7 y0)
       ·linarith only[cm,t0,p4,k9,ie,y0,y1,t3,k4,ut,p3,t6]
     ·linarith only[av,t0,t9,y4,k9,r2,r3,p1,k4,un,p3,t6,y1]
     ·linarith only[t9,p1,r3,y4,t0,r2,k9,av,k4,un,p3,t6,y1]
     ·linarith only[t0,p1,r3,t9,y4,r2,k9,av,k4,un,p3,t6,y1]
  ·rcases id hp with y4|⟨y4,y6⟩|y4
   ·exact False.elim (FQ.f3 _k3 6 y4 t0)
   ·linarith only[r3,ie,k9,her,gr,r2,cm,p4,k4,ut,y6,w1,t0]
   ·linarith only[hw,ie,k9,her,gr,cm,p4,k4,ut,p3,w1,y4]
  ·linarith only[hw,ie,k9,her,gr,ut,cm,k4,p4,p3,w1,t0]
  ·linarith only[hw,ie,k9,her,gr,k4,cm,p4,ut,p3,t6,t0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have k9:=h.q.he.2;have p1:=h.q.hv.2;have p2:=h.q.hc;have p4:=h.q.hi;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with t2|t2
  ·specialize eqn2 t2
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 t2
   simp only[JSpec72,zSpec72] at eqn3
   have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl t2
     clear * - hh
     omega
   specialize eqn t2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with y4|y4
    ·rcases nu2 with y0|y0
     ·rcases nu with y1|y1
      ·linarith only[hk,p1,r3,y4,p2,r2,k9,av,k4,un,wax0,wax1,lmu3,y1,hg]
      ·linarith only[r3,hk,p1,y1,p2,r2,lmu,k9,k4,ut,wax0,wax1,p4,hg]
     ·rcases nu with y1|y1
      ·linarith only[r3,hk,p1,y0,p2,r2,lmu2,k9,k4,un,av,wax1,wax0,p4,y1,hg]
      ·linarith only[r3,hk,p1,y0,p2,r2,lmu2,k9,k4,ut,wax0,wax1,p4,y1,hg]
    ·rcases nu2 with y0|y0
     ·rcases nu with y1|y1
      ·linarith only[r3,hk,p1,y4,p2,r2,lmu3,k9,k4,un,av,wax1,wax0,y1,p4,hg]
      ·linarith only[r3,hk,p1,y4,p2,r2,lmu3,k9,k4,ut,wax0,wax1,p4,y1,hg]
     ·rcases nu with y1|y1
      ·linarith only[r3,hk,p1,y4,y1,p2,r2,lmu3,k9,k4,un,av,wax1,wax0,p4,hg]
      ·linarith only[r3,hk,p1,p4,y4,p2,r2,k9,k4,ut,wax0,wax1,lmu3,y1,hg]
   ·rcases nu3 with y4|y4
    ·rcases nu2 with y0|y0
     ·rcases nu with y1|y1
      ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,wax3,wax0,hg,y1,wax1]
      ·linarith only[r3,hk,p1,y1,p2,r2,k9,k4,ut,wax3,wax0,hg,p4,wax1]
     ·rcases nu with y1|y1
      ·linarith only[r3,hk,p1,p2,r2,av,k9,k4,un,wax3,wax0,hg,y1,wax1]
      ·linarith only[r3,hk,p1,p2,r2,k9,k4,ut,wax3,wax0,hg,p4,y1,wax1]
    ·rcases nu2 with y0|y0
     ·rcases nu with y1|y1
      ·linarith only[r3,hk,p1,p2,r2,av,k9,k4,un,wax3,wax0,hg,y1,wax1]
      ·linarith only[r3,hk,p1,p2,r2,k9,k4,ut,wax3,wax0,hg,p4,y1,wax1]
     ·rcases nu with y1|y1
      ·linarith only[r3,hk,p1,y1,p2,r2,av,k9,k4,un,wax3,wax0,hg,wax1]
      ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,wax3,wax0,hg,y1,wax1]
   ·rcases nu3 with y4|y4
    ·linarith only[hk,p1,r3,rv,p2,r2,k9,av,k4,un,hg,y4,lmu3,wax3]
    ·rcases nu2 with y0|y0
     ·linarith only[r3,hk,p1,rv,p2,r2,av,k9,k4,un,hg,y0,lmu2,wax3]
     ·rcases nu with y1|y1
      ·linarith only[r3,hk,p1,wax0,p2,r2,av,k9,k4,un,hg,y1,lmu,wax3]
      ·rcases splitGap53 h.q.hp (by decide) (7) with y5|y5
       ·linarith only[r3,hk,k9,lmu3,wax0,p2,r2,y5,k4,ut,hg,y4,p1,y1,wax3]
       ·linarith only[r3,hk,p1,p4,t2,r2,ie,k4,ut,cm,wax1,y5,wax3]
   ·rcases nu3 with y4|y4
    ·linarith only[hk,p1,r3,rv,y4,p2,r2,k9,av,k4,un,hg,lmu3,wax2]
    ·rcases nu2 with y0|y0
     ·linarith only[r3,hk,p1,y0,p2,r2,av,k9,k4,un,rv,hg,lmu2,wax2]
     ·rcases nu with y1|y1
      ·linarith only[r3,hk,p1,y1,p2,r2,av,k9,k4,un,rv,hg,lmu,wax2]
      ·rcases eqn2 with ⟨y5,w0⟩|⟨y5,w0,w9,w7⟩|⟨y5,w0,w9,w7⟩|⟨y5,w0,w9⟩
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,hg,wax0,y5,y0,wax2]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,hg,wax0,y5,y0,wax2]
       ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,hg,wax0,y5,y0,wax2]
       ·rcases nearDiv53 nuq3 with t3|⟨t3,m0⟩
        ·linarith only[r3,hk,p1,p4,y4,t2,r2,k9,k4,ut,cm,wax0,t3,wax2]
        ·rcases h.vCases with t7|⟨t7,m6,x7,u4,u5,k1⟩
         ·rcases jlz with t8|⟨t8,x1⟩|t8
          ·exact False.elim (FQ.f1 _k0 2 t8 wax0)
          ·exact False.elim (FQ.f1 _k0 3 wax0 x1)
          ·linarith only[re,t7,hk,t2,h.q.hK,rv,k4,ut,cm,t8,wax2]
         ·have vr:=hv t7
          rcases nearDiv53 nuq2 with t8|⟨t8,x1⟩
          ·linarith only[r3,p1,hk,t2,r2,p4,k9,k4,ut,cm,wax0,t8,y0,wax2]
          ·rcases nearDiv53 nuq with w4|⟨w4,x9⟩
           ·linarith only[r3,p1,t2,r2,p4,k9,k4,ut,cm,wax0,w4,y1,hk,wax2]
           ·rcases jlz with m1|⟨m1,x0⟩|m1
            ·exact False.elim (FQ.f1 _k0 2 m1 wax0)
            ·exact False.elim (FQ.f1 _k0 4 x0 wax0)
            ·rcases splitGap53 h.q.hp (by decide) (0) with x3|x3
             ·exact False.elim (FQ.f2 _k1 2 vr k9 x3)
             ·linarith only[x3,ie,p4,t2,r2,r3,k4,ut,cm,m1,hk,k9,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with y4|y4
   ·rcases nu with y0|y0
    ·linarith only[hk,p1,r3,y4,av,r2,k9,cm,k4,un,y,hL,lmu3,y0,t2]
    ·linarith only[cm,hk,p1,y0,y4,r3,r2,p4,k9,k4,un,y,rv,av,lmu3,t2]
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·linarith only[cm,hk,p1,y4,y0,r3,r2,p4,k9,k4,un,lmu2,y,y1,av,lmu3,t2]
     ·linarith only[cm,hk,p1,y0,r3,r2,p4,k9,k4,un,y,rv,lmu2,av,y1,t2]
    ·rcases nu with y1|y1
     ·linarith only[cm,hk,p1,y4,y1,r3,r2,p4,k9,k4,un,lmu,y,lmu3,av,t2]
     ·rcases h.bucket hg with y5|⟨y5,w0⟩|⟨y5,w0⟩|⟨y5,w0⟩
      ·exact False.elim (FQ.f1 _k0 0 y5 t2)
      ·linarith only[r3,hk,p1,p4,y4,k9,r2,w0,k4,ut,rv,y,lmu3,y1,t2]
      ·rcases nearDiv53 nuq3 with t3|⟨t3,m0⟩
       ·linarith only[r3,w0,p1,p4,y4,hk,r2,k9,k4,ut,t3,y,lmu3,y1,y5]
       ·rcases nearDiv53 nuq2 with t7|⟨t7,m6⟩
        ·linarith only[r3,t3,p1,p4,w0,r2,k9,k4,ut,hk,t7,y,y1,y0,y5]
        ·rcases nearDiv53 nuq with t8|⟨t8,x1⟩
         ·linarith only[r3,t3,p1,p4,r2,k9,k4,ut,hk,t8,w0,y,y1,y5]
         ·rcases h.vCases with w4|⟨w4,x9,u7,u8,k2,k3⟩
          ·linarith only[t3,re,w4,h.q.hK,rv,k4,ut,w0,y,hk,x1,y5]
          ·have vr:=hv w4
           rcases splitGap53 h.q.hp (by decide) (0) with m1|m1
           ·exact False.elim (FQ.f2 _k1 2 vr k9 m1)
           ·linarith only[t3,m1,ie,p4,r2,r3,k4,ut,hk,w0,y,k9,x1,y5]
      ·linarith only[r3,hk,p1,p4,w0,y4,r2,k9,k4,ut,rv,y,lmu3,y1,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with t2|⟨t2,w3⟩|⟨t2,w3⟩|⟨t2,w3⟩
  ·have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl t2
     clear * - hh
     omega
   have extraJ:=mainJ t2
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY t2
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one t2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k10 0 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (FQ.f8 _k10 1 h.q.hv.1 hw h.q.hv.2 h.q.ha h.so h.b0 wax0 high.eq hg)
   ·linarith only[high.eq,h.so,av,h.q.hv.2,un,h.q.hc,h.b0,h.pay.pole.1,hg,la,wax1,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (14) with y4|y4
    ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
     ·rcases splitGap53 h.q.hp (by decide) (13) with y1|y1
      ·exact False.elim (FQ.f9 _k11 0 y1 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 h.q.he.2 hg wax0)
      ·rcases step53 r (28) with y5|y5
       ·exact False.elim (FQ.f9 _k11 1 h.q.hv.1 high.eq y1 h.q.ha ie h.so hg y5 h.b0 wax0)
       ·rcases step53 k (17) with t3|t3
        ·rcases step53 i (0) with t7|t7
         ·exact False.elim (FQ.f6 _k8 2 t7 h.q.hv.1 h.so t3 y5 h.b0 wax0)
         ·rcases h.highCash64 high with ⟨t8,x1⟩|t8|⟨t8,x1,x8,u3⟩|⟨t8,x1,x8,u3⟩
          ·linarith only[h.q.hv.2,h.so,t7,av,y1,t2,t8,cm,ie,h.b0,h.q.hL,wax1,high.eq,wax0]
          ·linarith only[h.q.hv.2,t7,h.pay.pole.1,cm,y5,t2,y1,high.eq,ut,h.q.hL,wax1,t8,wax0]
          ·exact False.elim (FQ.f9 _k11 2 h.q.hv.1 high.eq h.q.he.2 x1 h.q.hv.2 h.b0 h.so hg y4 wax0)
          ·exact False.elim (FQ.f9 _k11 3 h.q.hv.1 high.eq h.so h.q.he.2 h.b0 x8 hg y4 wax0)
        ·linarith only[cm,y1,h.pay.pole.1,la,t2,h.b0,y0,t3,wax0,high.eq,ut,h.q.hL,wax1,y5]
     ·exact False.elim (FQ.f6 _k8 4 high.eq y9 t5 y4 hg h.q.he.2 wax0)
    ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
     ·linarith only[y4,h.q.he.1,wax0,t2,h.b0,y0,h.pay.pole.1,ut,h.q.hL,wax1,h.so,cm]
     ·linarith only[y0,ie,high.eq,h.q.hi,y4,t2,wax0,h.pay.pole.1,ut,h.q.hL,wax1,y9,cm]
   ·linarith only[av,high.eq,h.b0,h.so,h.q.hv.2,h.q.hc,h.q.he.2,hg,h.pay.pole.1,un,wax1,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (11) with y4|y4
    ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with y1|y1
      ·exact False.elim (FQ.f9 _k11 5 h.q.hv.2 h.q.hv.1 y1 h.q.ha high.eq h.q.he.2 h.b0 hg h.so wax0)
      ·rcases step53 k (20) with y5|y5
       ·linarith only[ie,h.q.hv.1,y5,h.b0,t2,h.so,cm,y1,h.pay.pole.1,ut,h.q.hL,wax2,wax0]
       ·rcases step53 r (22) with t3|t3
        ·exact False.elim (FQ.f5 _k7 2 hg high.eq y5 h.q.ha t3 wax0)
        ·linarith only[wax0,h.so,t3,t2,h.b0,y0,cm,y1,h.pay.pole.1,ut,h.q.hL,wax2]
     ·exact False.elim (FQ.f6 _k8 6 y4 y9 high.eq t5 h.q.he.2 hg wax0)
    ·linarith only[y4,h.so,h.q.hi,h.q.hv.2,t2,h.b0,ie,cm,h.pay.pole.1,ut,h.q.hL,wax2,wax0]
   ·linarith only[h.q.hi,h.q.hv.2,h.q.he.2,t2,cm,high.w2,h.pay.pole.1,ut,wax1,wax2,high.w5,wax0]
   ·rcases se t2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hi,h.q.hv.2,h.q.he.2,t2,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y7,high.w5,wax0]
    ·linarith only[ge8,h.q.he.2,h.q.hv.2,h.q.hi,t2,cm,high.w2,h.pay.pole.1,ut,h.q.hL,wax1,high.w5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,w3,high.w2,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,t2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,w3,h.q.hv.2,high.w2,high.eq,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,t2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,high.w2,w3,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,t2]
theorem trialCases73jskipd:JRules72 .d .skip 32 ⟨256862656,256862656,-610997440,164655944,140842776,-305498720,-92206712,0,12922858,280886656,0,625661378560,-81962416,0,5533356,10827372,2674198⟩ 0 1639547:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have k9:=h.q.he.2;have p2:=h.q.hc;have p3:=h.q.hL;have p4:=h.q.hi;have p7:=h.q.hX;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 0<z ∨ 4*(k-r+w)≤ -3*32 ∨ (4*(k-r+w)= -2*32 ∧ 4*32≤yJ) ∨ (4*(k-r+w)= -32 ∧ 2*32≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,t6,w1,m5⟩|⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6⟩
  ·rcases (Narrow73.zero0 jetCost t0 (by decide)) with ⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4,x5⟩
   ·exact FQ.g14 _k14 2 t0 erz ezr p2 k4 un t6 w1 m5 t4
   ·exact FQ.g14 _k14 3 t0 erz ezr p2 k4 un t6 w1 m5 x5
  ·rcases (Narrow73.zero1 jetCost t0 (by decide)) with ⟨y4,y6⟩|⟨y4,y6,y8⟩
   ·exact FQ.g14 _k14 4 erz p2 ezr k4 un p3 p7 t6 y6 t0
   ·exact FQ.g14 _k14 5 erz p2 ezr k4 un p3 p7 t6 y8 t0
  ·rcases (Narrow73.zero2 jetCost t0 (by decide)) with ⟨y4,y6⟩
   ·exact FQ.g14 _k14 6 ezr p2 erz k4 un p3 p7 t6 y6 t0
  ·rcases (Narrow73.zero3 jetCost t0 (by decide)) with ⟨y4,y6⟩
   ·exact FQ.g14 _k14 7 ezr p2 erz k4 un p3 p7 t6 y6 t0
  ·rcases (Narrow73.zero4 jetCost t0 (by decide)) with ⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩
   ·rcases cashZ with y0|y0|⟨y0,y9⟩|⟨y0,y9⟩|y0
    ·rcases splitGap53 h.q.hp (by decide) (3) with y1|y1
     ·exact False.elim (FQ.f6 _k8 0 y1 h.q.hv.1 kwz ez t0)
     ·exact FQ.g14 _k14 8 r3 kz y1 ez p2 r2 p4 k4 ut p3 y6 t6 y8 t0
    ·exact False.elim (FQ.f3 _k6 1 y4 y0)
    ·exact False.elim (FQ.f3 _k6 2 y4 y0)
    ·exact FQ.g14 _k14 9 r3 k9 kwz ez p2 r2 p4 k4 ut p3 y6 t6 t0 y9
    ·exact False.elim (FQ.f3 _k6 3 y0 t0)
   ·rcases splitGap53 h.q.hp (by decide) (3) with y0|y0
    ·exact False.elim (FQ.f6 _k8 1 h.q.hv.1 kwz ez y0 t0)
    ·rcases h.vCases with y1|⟨y1,t9,w8,w6,m3,x2⟩
     ·rcases h.zeros60 with ⟨y5,w0⟩|⟨y5,w0⟩|⟨y5,w0,w9,w7⟩|⟨y5,w0,w9,w7⟩|⟨y5,w0,w9,w7⟩|⟨y5,w0,w9,w7⟩|⟨y5,w0,w9,w7⟩
      ·exact FQ.g14 _k14 10 k9 y0 y1 p2 r2 y5 r3 uk p3 p7 t6 y8 y4
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with t3|t3
       ·rcases step53 r (8) with t7|t7
        ·exact FQ.g14 _k14 11 t7 y0 y1 p2 h.q.hK k4 ut p3 p7 t6 y8 t0
        ·exact FQ.g16 _k27 13 k9 t7 w0 p2 y1 p4 k4 ut ay p3 p7 t6 t3 y8 y4
       ·rcases step53 k (0) with t7|t7
        ·rcases step53 r (8) with t8|t8
         ·exact FQ.g14 _k14 12 y0 t8 p2 y1 k4 ut p3 p7 t6 kz y8 t0
         ·rcases step53 e (0) with w4|w4
          ·exact FQ.g14 _k14 13 r3 w4 t8 p2 r2 k4 ut y1 p3 p7 t6 y8 y4
          ·exact False.elim (FQ.f7 _k9 3 r3 h.q.hv.1 t8 r2 t7 ez w4 y4)
        ·exact FQ.g14 _k14 14 y0 p2 t7 y1 k4 ut p4 p3 p7 t6 ez y8 t0
      ·exact FQ.g15 _k18 5 k9 w0 p2 r2 w9 r3 k4 ut p3 p7 t6 y1 y8 t0
      ·exact FQ.g15 _k18 6 w0 k9 r3 p2 r2 w9 k4 ut p3 p7 t6 y1 y8 t0
      ·exact FQ.g15 _k18 5 k9 w0 p2 r2 w9 r3 k4 ut p3 p7 t6 y1 y8 t0
      ·exact FQ.g15 _k18 7 r3 ez w0 p2 r2 w9 k4 ut k9 p3 p7 t6 p4 y8 t0
      ·exact FQ.g15 _k18 7 r3 ez w0 p2 r2 w9 k4 ut k9 p3 p7 t6 p4 y8 t0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y1
      rcases h.neg hz with y5|⟨y5,w0⟩
      ·exact FQ.g14 _k14 15 kz ve p2 y1 h.q.hv.2 k4 ut y5 p3 p7 t6 y8 t0
      ·rcases splitGap53 h.q.hp (by decide) (4) with t3|t3
       ·exact False.elim (FQ.f5 _k7 5 w0 t3 ve y1 t0)
       ·exact FQ.g14 _k15 0 ut t3 p4 p2 y5 y1 k4 p3 p7 t6 y8 y4
   ·exact FQ.g14 _k15 1 ez kwz k9 p2 p4 kz k4 ut p3 p7 t6 y6 y4
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have k9:=h.q.he.2;have p1:=h.q.hv.2;have p3:=h.q.hL;have p4:=h.q.hi;have p7:=h.q.hX;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6,w1⟩|⟨t0,t6,w1⟩|⟨t0,t6⟩
  ·rcases hf with y4|y4
   ·exact FQ.g15 _k18 8 p4 y4 k9 h.q.hK r3 h.q.hc r2 p1 k4 ut p3 p7 t6 jetCost hg
   ·exact FQ.g16 _k27 14 t0 y4 k9 r3 h.q.hc r2 p1 av k4 un p3 p7 t6 jetCost hg
  ·rcases h.far1 hg more t0 with y4|y4
   ·exact FQ.g15 _k18 9 r3 t0 p1 p4 her gr r2 ie k4 ut p3 y4 t6 jetCost cm
   ·exact FQ.g15 _k18 10 r3 t0 p1 p4 gr k9 r2 cm k4 ut p3 p7 t6 jetCost y4
  ·rcases id hp with y4|⟨y4,y6⟩|y4
   ·exact False.elim (FQ.f3 _k3 6 y4 t0)
   ·rcases hf with y0|y0
    ·exact FQ.g15 _k18 11 r3 y0 k9 p4 h.q.hc r2 hg p1 k4 ut y6 p7 w1 jetCost t0
    ·rcases step53 r (33) with y1|y1
     ·rcases h.vCases with y5|⟨y5,w0,w9,w7,m4,m9⟩
      ·exact FQ.g16 _k27 15 y0 ie h.q.ha ef hg r2 y5 r3 h.q.hc ut k4 y6 p7 w1 jetCost her
      ·exact False.elim (FQ.f5 _k7 0 w7 y0 w0 y4 hg y1)
     ·rcases h.bucket hg with y5|⟨y5,w0⟩|⟨y5,w0⟩|⟨y5,w0⟩
      ·rcases h.vCases with t3|⟨t3,m0,m8,x4,u0,u1⟩
       ·exact FQ.g15 _k18 12 cm r3 t3 y5 r2 y1 k4 ut y6 p7 w1 ef jetCost t0
       ·rcases splitGap53 h.q.hp (by decide) (16) with t7|t7
        ·exact False.elim (FQ.f2 _k1 1 t7 k9 y1)
        ·exact FQ.g15 _k18 13 k9 cm ie p4 r3 y5 r2 t7 k4 ut y6 p7 w1 jetCost t0
      ·exact FQ.g16 _k28 0 y5 r3 av w0 p1 r2 k9 y0 k4 un y6 p7 w1 jetCost y4
      ·exact FQ.g16 _k28 1 y0 w0 p1 y4 r3 r2 av k9 k4 un y6 p7 w1 jetCost y5
      ·exact FQ.g16 _k28 2 av y4 k9 w0 y0 r2 r3 p1 k4 un y6 p7 w1 jetCost y5
   ·exact FQ.g15 _k18 14 hw ef ie k9 gr r2 cm p4 k4 ut p3 p7 w1 jetCost y4
  ·exact FQ.g15 _k18 15 hw ef ie k9 gr r2 ut cm k4 p4 p3 p7 w1 jetCost t0
  ·exact FQ.g15 _k19 0 hw ef ie k9 gr r2 k4 cm p4 ut p3 p7 t6 jetCost t0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have k9:=h.q.he.2;have p1:=h.q.hv.2;have p2:=h.q.hc;have p4:=h.q.hi;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with t2|t2
  ·specialize eqn3 t2
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn t2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn3 with ⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩
    ·rcases nu3 with y0|y0
     ·exact FQ.g17 _k37 9 hk p1 r3 y0 p2 r2 k9 av k4 un y4 hX wax1 hg lmu3 y6
     ·exact FQ.g16 _k28 3 r3 hk p1 p4 y0 p2 r2 k9 k4 ut y4 hX wax1 hg lmu3 y6
    ·rcases nu3 with y0|y0
     ·exact FQ.g17 _k37 10 hk p1 r3 y0 p2 r2 k9 av k4 un t4 y4 wax1 hg xmu3 y6
     ·exact FQ.g16 _k28 4 r3 hk p1 p4 y0 p2 r2 k9 k4 ut t4 y4 wax1 hg xmu3 y6
    ·rcases nu3 with y0|y0
     ·exact FQ.g17 _k37 11 hk p1 r3 y4 p2 r2 k9 av k4 un t4 y0 wax1 hg lmu3 xmu3
     ·rcases nu with y1|y1
      ·exact FQ.g17 _k37 12 r3 hk p1 y8 p2 r2 av k9 k4 un t4 y1 wax1 wax0 hg y6
      ·exact FQ.g16 _k28 5 r3 hk p1 p4 y8 p2 r2 k9 k4 ut t4 wax1 wax0 hg y1 y6
    ·rcases nu3 with y0|y0
     ·exact FQ.g17 _k37 13 hk p1 r3 rv y0 p2 r2 k9 av k4 un y8 wax1 hg lmu3 xmu3
     ·rcases nu with y1|y1
      ·exact FQ.g17 _k37 14 r3 hk p1 y1 p2 r2 av k9 k4 un y6 y8 wax1 wax0 hg y4
      ·exact FQ.g16 _k28 6 r3 hk p1 p4 p2 r2 k9 k4 ut y6 y8 wax1 wax0 hg y1 y4
   ·rcases eqn3 with ⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩
    ·rcases nu3 with y0|y0
     ·exact FQ.g17 _k37 15 hk p1 r3 y0 p2 r2 k9 av k4 un wax3 wax2 y6 hg y4 wax1
     ·exact FQ.g16 _k28 7 r3 hk p1 p4 y0 p2 r2 k9 k4 ut wax3 wax2 y6 hg y4 wax1
    ·rcases nu3 with y0|y0
     ·exact FQ.g17 _k38 0 hk p1 r3 y0 p2 r2 k9 av k4 un wax3 y4 t4 hg xmu3 wax1
     ·exact FQ.g16 _k28 8 r3 hk p1 p4 y0 p2 r2 k9 k4 ut wax3 y4 t4 hg xmu3 wax1
    ·rcases nu3 with y0|y0
     ·exact FQ.g17 _k38 1 hk p1 r3 y4 p2 r2 k9 av k4 un wax3 y0 t4 hg lmu3 xmu3
     ·exact FQ.g16 _k28 9 r3 hk p1 p4 y4 p2 r2 k9 k4 ut wax3 y0 t4 hg lmu3 xmu3
    ·rcases nu3 with y0|y0
     ·exact FQ.g17 _k38 2 hk p1 r3 rv y0 p2 r2 k9 av k4 un wax3 y8 hg lmu3 xmu3
     ·rcases nu with y1|y1
      ·exact FQ.g17 _k38 3 r3 hk p1 y1 p2 r2 av k9 k4 un y6 wax3 y8 wax0 hg y4
      ·exact FQ.g16 _k28 10 r3 hk p1 p4 p2 r2 k9 k4 ut y6 wax3 y8 wax0 hg y1 y4
   ·rcases eqn3 with ⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩
    ·rcases nu3 with y0|y0
     ·exact FQ.g17 _k38 4 hk p1 r3 wax2 p2 r2 k9 av k4 un y6 y0 wax1 hg y4 wax3
     ·exact FQ.g16 _k28 11 r3 hk p1 p4 wax2 p2 r2 k9 k4 ut y6 y0 wax1 hg y4 wax3
    ·rcases nu3 with y0|y0
     ·exact FQ.g17 _k38 5 hk p1 r3 wax2 p2 r2 k9 av k4 un t4 y0 wax1 hg y4 wax3
     ·exact FQ.g16 _k28 12 r3 hk p1 p4 wax2 p2 r2 k9 k4 ut t4 y0 wax1 hg y4 wax3
    ·rcases nu3 with y0|y0
     ·exact FQ.g17 _k38 6 hk p1 r3 y4 p2 r2 k9 av k4 un t4 y0 xmu3 hg lmu3 wax3
     ·exact FQ.g16 _k28 13 r3 hk p1 p4 y4 p2 r2 k9 k4 ut t4 y0 xmu3 hg lmu3 wax3
    ·rcases nu3 with y0|y0
     ·exact FQ.g17 _k38 7 hk p1 r3 rv y0 p2 r2 k9 av k4 un y8 xmu3 hg lmu3 wax3
     ·rcases nu with y1|y1
      ·exact FQ.g17 _k38 8 r3 hk p1 y1 p2 r2 av k9 k4 un y6 y8 y4 wax0 hg wax3
      ·exact FQ.g16 _k28 14 r3 hk p1 p4 p2 r2 k9 k4 ut y6 y8 y4 wax0 hg y1 wax3
   ·rcases eqn3 with ⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩
    ·rcases nu3 with y0|y0
     ·exact FQ.g17 _k38 9 hk p1 r3 y0 p2 r2 k9 av k4 un wax1 y6 wax0 hg y4 wax2
     ·exact FQ.g16 _k28 15 r3 hk p1 p4 y0 p2 r2 k9 k4 ut wax1 y6 wax0 hg y4 wax2
    ·rcases nu3 with y0|y0
     ·exact FQ.g17 _k38 10 hk p1 r3 y0 p2 r2 k9 av k4 un wax1 t4 wax0 hg y4 wax2
     ·exact FQ.g16 _k29 0 r3 hk p1 p4 y0 p2 r2 k9 k4 ut wax1 t4 wax0 hg y4 wax2
    ·rcases nu3 with y0|y0
     ·exact FQ.g17 _k38 11 hk p1 r3 y0 p2 r2 k9 av k4 un wax1 t4 wax0 hg y4 wax2
     ·exact FQ.g16 _k29 1 r3 hk p1 p4 y0 p2 r2 k9 k4 ut wax1 t4 wax0 hg y4 wax2
    ·rcases nu3 with y0|y0
     ·exact FQ.g17 _k38 7 hk p1 r3 rv y0 p2 r2 k9 av k4 un y8 xmu3 hg lmu3 wax2
     ·rcases nu with y1|y1
      ·exact FQ.g17 _k38 12 r3 hk p1 y1 p2 r2 av k9 k4 un rv y8 xmu lmu hg wax2
      ·rcases nearDiv53 nuq3 with y5|⟨y5,w0⟩
       ·exact FQ.g16 _k29 2 r3 hk p1 p4 y0 t2 r2 k9 k4 ut wax1 y8 wax0 y5 cm wax2
       ·rcases h.vCases with t3|⟨t3,m0,m8,x4,u0,u1⟩
        ·exact FQ.g15 _k19 1 re t3 hk t2 r2 r3 rv k4 ut wax1 y8 wax0 cm wax2
        ·have vr:=hv t3
         rcases nearDiv53 nuq with t7|⟨t7,m6⟩
         ·exact FQ.g16 _k29 3 r3 p1 hk t2 r2 p4 k9 k4 ut wax1 y8 wax0 t7 cm y1 wax2
         ·rcases splitGap53 h.q.hp (by decide) (0) with t8|t8
          ·exact False.elim (FQ.f2 _k1 2 vr k9 t8)
          ·exact FQ.g15 _k19 2 t8 ie p4 t2 r2 r3 k4 ut wax1 y8 wax0 hk cm k9 wax2
  ·have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with y4|y4
   ·rcases nu with y0|y0
    ·exact FQ.g18 _k39 6 hk p1 r3 y4 av r2 k9 cm k4 un y hX xmu3 lmu3 y3 y0 t2
    ·exact FQ.g18 _k39 7 cm hk p1 y0 y4 r3 r2 p4 k9 k4 un y rv xmu3 av y3 lmu3 t2
   ·rcases nu with y0|y0
    ·exact FQ.g18 _k39 8 cm hk p1 y4 y0 r3 r2 p4 k9 k4 un xmu3 lmu y av y3 xmu t2
    ·exact FQ.g17 _k38 13 r3 hk p1 p4 y4 k9 r2 cm k4 ut y rv xmu3 lmu3 y3 y0 t2
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have k8:=h.q.he.1;have k9:=h.q.he.2;have p0:=h.q.hv.1;have p1:=h.q.hv.2;have p3:=h.q.hL;have p4:=h.q.hi;have p6:=h.q.ha;have p7:=h.q.hX;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with t2|⟨t2,w3⟩|⟨t2,w3⟩|⟨t2,w3⟩
  ·have extraJ:=mainJ t2
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY t2
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one t2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k10 0 hw high.eq r2 p1 p0 r3 p6 wax0 hg)
   ·exact False.elim (FQ.f8 _k10 1 p0 hw p1 p6 r3 r2 wax0 high.eq hg)
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨y4,y6,y8⟩
    ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
     ·rcases step53 r (31) with y1|y1
      ·exact False.elim (FQ.f8 _k10 2 r3 high.eq p0 p6 r2 hg y1 p1 wax0)
      ·rcases splitGap53 h.q.hp (by decide) (15) with y5|y5
       ·exact False.elim (FQ.f2 _k1 3 y5 k9 y1)
       ·exact False.elim (FQ.f7 _k9 0 p0 r3 ie r2 y5 hw p1 wax0)
     ·exact False.elim (FQ.f5 _k7 1 t5 high.eq y9 hg hw wax0)
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨y4,y6⟩
    ·rcases splitGap53 h.q.hp (by decide) (14) with y0|y0
     ·rcases h.vCases with y1|⟨y1,t9,w8,w6,m3,x2⟩
      ·rcases splitGap53 h.q.hp (by decide) (13) with y5|y5
       ·exact False.elim (FQ.f9 _k11 0 y5 high.eq p1 p0 p6 r3 r2 k9 hg wax0)
       ·rcases step53 r (28) with t3|t3
        ·exact False.elim (FQ.f9 _k11 1 p0 high.eq y5 p6 ie r3 hg t3 r2 wax0)
        ·rcases step53 k (17) with t7|t7
         ·rcases step53 i (0) with t8|t8
          ·exact False.elim (FQ.f6 _k8 2 t8 p0 r3 t7 t3 r2 wax0)
          ·rcases h.highCash64 high with ⟨w4,x9⟩|w4|⟨w4,x9,u7,u8⟩|⟨w4,x9,u7,u8⟩
           ·exact FQ.g16 _k29 4 p1 r3 t8 av y5 t2 w4 cm ie r2 p3 p7 wax1 high.eq wax0 y6
           ·exact FQ.g16 _k29 5 p1 t8 k4 cm t3 t2 y5 high.eq ut p3 p7 wax1 w4 wax0 y6
           ·exact False.elim (FQ.f9 _k11 2 p0 high.eq k9 x9 p1 r2 r3 hg y0 wax0)
           ·exact False.elim (FQ.f9 _k11 3 p0 high.eq r3 k9 r2 u7 hg y0 wax0)
         ·exact FQ.g16 _k29 6 p4 t3 k4 y0 la r2 y1 t7 wax0 high.eq ut p3 p7 wax1 h.q.hc y6
      ·exact False.elim (FQ.f6 _k8 4 high.eq t9 w6 y0 hg k9 wax0)
     ·rcases h.vCases with y1|⟨y1,t9,w8,w6,m3,x2⟩
      ·exact FQ.g15 _k19 3 y0 k8 wax0 t2 r2 y1 k4 ut p3 p7 wax1 r3 cm y6
      ·exact FQ.g16 _k29 7 y1 ie high.eq p4 y0 t2 wax0 k4 ut p3 p7 wax1 t9 cm y6
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨y4,y6,y8,t4⟩
    ·exact FQ.g16 _k29 8 av high.eq r2 r3 p1 h.q.hc k9 t4 k4 un wax1 wax2 wax3 hg wax0
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨y4,y6,y8⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with y0|y0
     ·rcases h.vCases with y1|⟨y1,t9,w8,w6,m3,x2⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with y5|y5
       ·exact False.elim (FQ.f9 _k11 5 p1 p0 y5 p6 high.eq k9 r2 hg r3 wax0)
       ·rcases step53 k (20) with t3|t3
        ·exact FQ.g15 _k19 4 ie p0 t3 r2 t2 r3 cm y5 k4 ut p3 wax1 wax2 y8 wax0
        ·rcases step53 r (22) with t7|t7
         ·exact False.elim (FQ.f5 _k7 2 hg high.eq t3 p6 t7 wax0)
         ·exact FQ.g15 _k19 5 r3 t7 t2 r2 y1 cm y5 k4 ut p3 wax1 wax2 y8 wax0
      ·exact False.elim (FQ.f6 _k8 6 y0 t9 high.eq w6 k9 hg wax0)
     ·exact FQ.g15 _k19 6 y0 r3 p4 p1 t2 r2 ie cm k4 ut p3 wax1 wax2 y8 wax0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se t2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8⟩|⟨y4,y6⟩|⟨y4,y6,y8,t4⟩|⟨y4,y6,y8⟩|⟨y4,y6,y8,_⟩|⟨y4,y6⟩
     ·exact False.elim (FQ.f3 _k5 5 y4 wax0)
     ·exact False.elim (FQ.f3 _k5 6 y4 wax0)
     ·exact False.elim (FQ.f3 _k3 12 y4 wax0)
     ·exact False.elim (FQ.f3 _k4 8 y4 wax0)
     ·exact False.elim (FQ.f3 _k4 13 y4 wax0)
     ·exact False.elim (FQ.f3 _k5 1 y4 wax0)
     ·exact False.elim (FQ.f3 _k5 4 y4 wax0)
     ·exact FQ.g15 _k19 7 p4 k9 ie t2 cm high.w2 k4 ut p3 p7 y7 high.w5 y6 wax0
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨y4,y6⟩
     ·exact FQ.g15 _k19 8 ge8 k9 p4 ie t2 cm high.w2 k4 ut p3 p7 wax1 high.w5 y6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb2 t2 with y4|⟨y4,y6⟩|y4
   ·exact FQ.g16 _k29 9 av high.eq p1 w3 y4 r2 k9 r3 k4 un p3 p7 y y3 t2
   ·rcases splitGap53 h.q.hp (by decide) (22) with y0|y0
    ·rcases h.vCases with y1|⟨y1,t9,w8,w6,m3,x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with y5|y5
      ·exact False.elim (FQ.f9 _k11 7 p1 p0 r3 y5 high.eq p6 r2 t2 k9 y4)
      ·rcases step53 r (44) with t3|t3
       ·exact False.elim (FQ.f9 _k11 8 ie high.eq r2 p6 p0 r3 t2 y5 t3 y4)
       ·exact FQ.g15 _k19 9 t3 r3 k9 k4 r2 y1 t2 w3 ut y6 p7 y y3 y4
     ·exact False.elim (FQ.f6 _k8 14 y0 high.eq t9 k9 t2 w6 y4)
    ·exact FQ.g15 _k19 10 y0 ie w3 r2 t2 k4 p4 p1 ut y6 p7 y r3 y3 y4
   ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
    ·rcases h.mains60 high with ⟨y1,t9⟩|⟨y1,t9,w8,w6⟩|⟨y1,t9,w8,w6⟩|⟨y1,t9,w8,w6,m3⟩|⟨y1,t9,w8,w6,m3⟩
     ·exact FQ.g16 _k29 10 w3 k8 t2 p6 lm y0 ie y1 high.eq p3 p7 y av y3 y4
     ·rcases splitGap53 h.q.hp (by decide) (21) with y5|y5
      ·rcases step53 r (42) with t3|t3
       ·exact False.elim (FQ.f7 _k9 4 t9 p1 p6 high.eq t3 t2 lm p0)
       ·exact FQ.g16 _k29 11 high.eq y5 w3 t3 y0 t2 w8 k4 ut p3 p7 y y3 y4
      ·exact FQ.g16 _k29 12 high.eq t9 w3 y5 y0 t2 k8 p4 k4 ut p3 p7 y y3 y4
     ·exact FQ.g16 _k29 13 w3 t2 p4 y0 lm p6 high.eq t9 k4 ut p3 p7 y y3 y4
     ·exact FQ.g16 _k29 14 y0 t2 k8 ie lm w3 high.eq k4 ut p3 p7 y t9 y3 y4
     ·exact FQ.g16 _k29 15 w3 high.eq t2 lm p4 ie t9 y0 k4 ut p3 p7 y y3 y4
    ·rcases h.mains60 high with ⟨y1,t9⟩|⟨y1,t9,w8,w6⟩|⟨y1,t9,w8,w6⟩|⟨y1,t9,w8,w6,m3⟩|⟨y1,t9,w8,w6,m3⟩
     ·exact False.elim (FQ.f1 _k0 1 y1 m2)
     ·rcases splitGap53 h.q.hp (by decide) (21) with y5|y5
      ·exact False.elim (FQ.f7 _k9 1 y0 k9 high.w2 p1 y5 high.eq y9 t2)
      ·exact FQ.g16 _k30 0 high.eq p1 w3 t2 y5 p4 ie k4 ut p3 p7 y y9 y3 y4
     ·exact False.elim (FQ.f6 _k8 8 w8 high.w2 y0 k9 p4 y9)
     ·exact False.elim (FQ.f6 _k8 9 y0 t9 ie high.w2 y9)
     ·exact False.elim (FQ.f6 _k8 10 ie t9 y0 high.w2 y9)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb3 t2 with y4|⟨y4,y6,y8⟩|y4
   ·rcases step53 r (66) with y0|y0
    ·exact False.elim (FQ.f8 _k10 5 p0 p1 y4 p6 y0 high.eq r2 r3 t2)
    ·rcases step53 r (68) with y1|y1
     ·rcases h.vCases with y5|⟨y5,w0,w9,w7,m4,m9⟩
      ·rcases step53 k (61) with t3|t3
       ·rcases splitMultiple53 hb0 (by decide) (14) with t7|t7
        ·exact False.elim (FQ.f8 _k10 6 p6 t2 t7 r3 high.eq p0 p1 y1 r2)
        ·exact False.elim (FQ.f6 _k8 15 p1 p0 r2 t3 y0 r3 t7)
       ·rcases splitGap53 h.q.hp (by decide) (33) with t7|t7
        ·rcases step53 i (0) with t8|t8
         ·exact False.elim (FQ.f9 _k11 9 high.eq p0 r2 t8 la k9 y4 t7 p6 t2)
         ·exact FQ.g16 _k30 1 high.eq w3 y5 t7 t8 t3 p6 y4 k4 ut p3 p7 y k9 y3
        ·exact FQ.g15 _k19 11 t2 ut y5 r2 y4 k8 k4 cm p3 p7 y r3 y3 t7
      ·exact False.elim (FQ.f5 _k7 6 t2 w0 high.eq y1 w7 y4)
     ·rcases h.vCases with y5|⟨y5,w0,w9,w7,m4,m9⟩
      ·exact FQ.g15 _k19 12 r2 t2 k9 y4 y5 cm k4 ut p3 p7 y r3 y3 y1
      ·rcases splitMultiple53 hb0 (by decide) (14) with t3|t3
       ·exact FQ.g16 _k30 2 w3 av w0 p1 t2 high.eq r2 r3 y5 k4 k9 p3 p7 y y3 t3
       ·exact FQ.g16 _k30 3 k9 t2 p4 y1 high.eq y5 cm k4 ut p3 p7 y w0 y3 t3
   ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
    ·exact FQ.g16 _k30 4 t2 lm y0 p6 high.eq ie r2 y4 cm k4 ut y6 y8 y y3 r3
    ·exact FQ.g16 _k30 5 y0 t2 p4 high.eq high.w2 k9 cm k4 ut y6 y8 y y9 y3 y4
   ·exact FQ.g15 _k19 13 y4 t2 p4 k9 ie cm high.w2 k4 ut p3 p7 y high.w5 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   exact FQ.g16 _k30 6 av high.eq p1 high.w2 w3 r2 k9 r3 k4 un p3 p7 y y3 cm
private theorem geFartrialCases73jskipz {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem trialCases73jskipz:JRules72 .z .skip 32 ⟨103841877612888,103841877612888,-400429363393032,94641501663204,105573180033312,-200214681696516,-9200375949684,0,38643844461618,160162067312056,0,410039668114464768,-109624970709021,0,15037100272925,0,2155818785719⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have p2:=h.q.hc;have p3:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,zSpec72] at jetCost
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,t6,w1,m5⟩|⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6⟩
  ·linarith only[t0,erz,ezr,p2,k4,un,t6,m5]
  ·linarith only[erz,p2,ezr,k4,un,p3,t6,t0]
  ·linarith only[ezr,p2,erz,k4,un,p3,t6,t0]
  ·linarith only[ezr,p2,erz,k4,un,p3,t6,t0]
  ·rcases splitGap53 h.q.hp (by decide) (3) with y4|y4
   ·exact False.elim (FQ.f6 _k8 0 y4 h.q.hv.1 kwz ez t0)
   ·rcases h.neg hz with y0|⟨y0,y9⟩
    ·linarith only[y0,kz,y4,ez,p2,h.q.hi,k4,ut,p3,t6,t0]
    ·linarith only[ut,y9,y0,p2,h.q.hi,k4,ez,p3,t6,t0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have k9:=h.q.he.2;have p1:=h.q.hv.2;have p2:=h.q.hc;have p3:=h.q.hL;have p4:=h.q.hi;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,zSpec72] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨t0,t6⟩|⟨t0,t6⟩|⟨t0,t6,w1⟩|⟨t0,t6,w1⟩|⟨t0,t6⟩
  ·rcases geFartrialCases73jskipz more with y4|y4|y4
   ·rcases hf with y0|y0
    ·linarith only[r3,y4,k9,p4,p1,p2,r2,y0,k4,ut,p3,t6,hg]
    ·linarith only[r3,t0,k9,p1,p2,r2,av,y0,k4,un,p3,t6,hg]
   ·linarith only[t0,y4,k9,r3,p2,r2,p1,av,k4,un,p3,t6,hg]
   ·linarith only[r3,y4,p1,p4,p2,r2,k9,t0,k4,ut,p3,t6,hg]
  ·rcases hf with y4|y4
   ·linarith only[r3,t0,p1,p4,p2,r2,k9,y4,k4,ut,p3,t6,hg]
   ·rcases step53 r (36) with y0|y0
    ·rcases h.vCases with y1|⟨y1,t9,w8,w6,m3,x2⟩
     ·rcases step53 r (34) with y5|y5
      ·exact False.elim (FQ.f8 _k10 4 r3 t0 h.q.ha p1 r2 y5 y4 h.q.hv.1 hg)
      ·rcases h.bucket hg with t3|⟨t3,m0⟩|⟨t3,m0⟩|⟨t3,m0⟩
       ·rcases step53 i (0) with t7|t7
        ·rcases step53 k (14) with t8|t8
         ·exact False.elim (FQ.f6 _k8 12 t0 t7 y5 r3 r2 h.q.hv.1 t8)
         ·linarith only[cm,t0,k9,p4,y1,p2,av,y4,k4,h.q.ha,p3,t6,t8]
        ·rcases step53 k (13) with t8|t8
         ·exact False.elim (FQ.f6 _k8 13 p1 t0 t8 r3 r2 h.q.hv.1 y5)
         ·linarith only[cm,k9,t0,t7,ut,t3,t8,k4,y1,p3,t6,y5]
       ·exact False.elim (FQ.f2 _k1 4 gr y0 t3)
       ·exact False.elim (FQ.f2 _k1 5 gr y0 t3)
       ·exact False.elim (FQ.f2 _k1 6 gr y0 t3)
     ·exact False.elim (FQ.f5 _k7 4 w6 t0 y0 t9 y4 hg)
    ·rcases h.bucket hg with y1|⟨y1,t9⟩|⟨y1,t9⟩|⟨y1,t9⟩
     ·rcases h.vCases with y5|⟨y5,w0,w9,w7,m4,m9⟩
      ·linarith only[cm,t0,y5,r3,y1,r2,k9,k4,ut,p3,t6,y0]
      ·rcases step53 k (16) with t3|t3
       ·exact False.elim (FQ.f3 _k6 4 t0 t3 w7 y0)
       ·linarith only[cm,t0,p4,k9,ie,y0,y1,t3,k4,ut,p3,t6]
     ·linarith only[av,t0,t9,y4,k9,r2,r3,p1,k4,un,p3,t6,y1]
     ·linarith only[t9,p1,r3,y4,t0,r2,k9,av,k4,un,p3,t6,y1]
     ·linarith only[t0,p1,r3,t9,y4,r2,k9,av,k4,un,p3,t6,y1]
  ·rcases id hp with y4|⟨y4,y6⟩|y4
   ·exact False.elim (FQ.f3 _k3 6 y4 t0)
   ·linarith only[r3,ie,k9,her,gr,r2,cm,p4,k4,ut,y6,w1,t0]
   ·linarith only[hw,ie,k9,her,gr,cm,p4,k4,ut,p3,w1,y4]
  ·linarith only[hw,ie,k9,her,gr,ut,cm,k4,p4,p3,w1,t0]
  ·linarith only[hw,ie,k9,her,gr,k4,cm,p4,ut,p3,t6,t0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k4:=h.pay.pole.1;have k9:=h.q.he.2;have p1:=h.q.hv.2;have p2:=h.q.hc;have p4:=h.q.hi;have r2:=h.b0;have r3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with t2|t2
  ·specialize eqn3 t2
   simp only[JSpec72,zSpec72] at eqn3
   have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl t2
     clear * - hh
     omega
   specialize eqn t2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with y4|y4
    ·rcases nu with y0|y0
     ·linarith only[hk,p1,r3,y4,p2,r2,k9,av,k4,un,wax0,wax1,lmu3,y0,hg]
     ·linarith only[r3,hk,p1,y0,p2,r2,lmu,k9,k4,ut,wax0,wax1,p4,hg]
    ·rcases nu with y0|y0
     ·linarith only[r3,hk,p1,y4,y0,p2,r2,lmu3,k9,k4,un,av,wax1,wax0,p4,hg]
     ·linarith only[r3,hk,p1,p4,y4,p2,r2,k9,k4,ut,wax0,wax1,lmu3,y0,hg]
   ·rcases nu3 with y4|y4
    ·rcases nu with y0|y0
     ·linarith only[hk,p1,r3,p2,r2,k9,av,k4,un,wax3,wax0,hg,y0,wax1]
     ·linarith only[r3,hk,p1,y0,p2,r2,k9,k4,ut,wax3,wax0,hg,p4,wax1]
    ·rcases nu with y0|y0
     ·linarith only[r3,hk,p1,y0,p2,r2,av,k9,k4,un,wax3,wax0,hg,wax1]
     ·linarith only[r3,hk,p1,p4,p2,r2,k9,k4,ut,wax3,wax0,hg,y0,wax1]
   ·rcases nu3 with y4|y4
    ·linarith only[hk,p1,r3,rv,p2,r2,k9,av,k4,un,hg,y4,lmu3,wax3]
    ·rcases nu with y0|y0
     ·linarith only[r3,hk,p1,wax0,p2,r2,av,k9,k4,un,hg,y0,lmu,wax3]
     ·rcases splitGap53 h.q.hp (by decide) (7) with y1|y1
      ·linarith only[r3,hk,k9,lmu3,wax0,p2,r2,y1,k4,ut,hg,y4,p1,y0,wax3]
      ·linarith only[r3,hk,p1,p4,t2,r2,ie,k4,ut,cm,wax1,y1,wax3]
   ·rcases nu3 with y4|y4
    ·linarith only[hk,p1,r3,rv,y4,p2,r2,k9,av,k4,un,hg,lmu3,wax2]
    ·rcases nu with y0|y0
     ·linarith only[r3,hk,p1,y0,p2,r2,av,k9,k4,un,rv,hg,lmu,wax2]
     ·rcases nearDiv53 nuq3 with y1|⟨y1,t9⟩
      ·linarith only[r3,hk,p1,p4,y4,t2,r2,k9,k4,ut,cm,wax0,y1,wax2]
      ·rcases h.vCases with y5|⟨y5,w0,w9,w7,m4,m9⟩
       ·rcases jlz with t3|⟨t3,m0⟩|t3
        ·exact False.elim (FQ.f1 _k0 2 t3 wax0)
        ·exact False.elim (FQ.f1 _k0 3 wax0 m0)
        ·linarith only[re,y5,hk,t2,h.q.hK,rv,k4,ut,cm,t3,wax2]
       ·have vr:=hv y5
        rcases nearDiv53 nuq with t3|⟨t3,m0⟩
        ·linarith only[r3,p1,hk,t2,r2,p4,k9,k4,ut,cm,wax0,t3,y0,wax2]
        ·rcases jlz with t7|⟨t7,m6⟩|t7
         ·exact False.elim (FQ.f1 _k0 2 t7 wax0)
         ·exact False.elim (FQ.f1 _k0 4 m6 wax0)
         ·rcases splitGap53 h.q.hp (by decide) (0) with t8|t8
          ·exact False.elim (FQ.f2 _k1 2 vr k9 t8)
          ·linarith only[t8,ie,p4,t2,r2,r3,k4,ut,cm,t7,hk,k9,wax2]
  ·have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with y4|y4
   ·rcases nu with y0|y0
    ·linarith only[hk,p1,r3,y4,av,r2,k9,cm,k4,un,y,hL,lmu3,y0,t2]
    ·linarith only[cm,hk,p1,y0,y4,r3,r2,p4,k9,k4,un,y,rv,av,lmu3,t2]
   ·rcases nu with y0|y0
    ·linarith only[cm,hk,p1,y4,y0,r3,r2,p4,k9,k4,un,lmu,y,av,lmu3,t2]
    ·rcases h.bucket hg with y1|⟨y1,t9⟩|⟨y1,t9⟩|⟨y1,t9⟩
     ·exact False.elim (FQ.f1 _k0 0 y1 t2)
     ·linarith only[r3,hk,p1,p4,y4,k9,r2,t9,k4,ut,y,rv,lmu3,y0,t2]
     ·rcases nearDiv53 nuq3 with y5|⟨y5,w0⟩
      ·linarith only[r3,t9,p1,p4,y4,hk,r2,k9,k4,ut,y,y5,lmu3,y0,y1]
      ·rcases nearDiv53 nuq with t3|⟨t3,m0⟩
       ·linarith only[r3,y5,p1,p4,t9,r2,k9,k4,ut,hk,t3,y,y0,y1]
       ·rcases h.vCases with t7|⟨t7,m6,x7,u4,u5,k1⟩
        ·linarith only[y5,re,t7,m0,h.q.hK,rv,k4,ut,t9,y,hk,y1]
        ·have vr:=hv t7
         rcases splitGap53 h.q.hp (by decide) (0) with t8|t8
         ·exact False.elim (FQ.f2 _k1 2 vr k9 t8)
         ·linarith only[y5,t8,ie,p4,m0,r2,r3,k4,ut,hk,t9,y,k9,y1]
     ·linarith only[r3,hk,p1,p4,t9,y4,r2,k9,k4,ut,y,rv,lmu3,y0,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with t2|⟨t2,w3⟩|⟨t2,w3⟩|⟨t2,w3⟩
  ·have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl t2
     clear * - hh
     omega
   have extraJ:=mainJ t2
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY t2
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one t2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k10 0 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (FQ.f8 _k10 1 h.q.hv.1 hw h.q.hv.2 h.q.ha h.so h.b0 wax0 high.eq hg)
   ·linarith only[high.eq,h.so,av,h.q.hv.2,un,h.q.hc,h.b0,h.pay.pole.1,hg,la,wax1,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (14) with y4|y4
    ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
     ·rcases splitGap53 h.q.hp (by decide) (13) with y1|y1
      ·exact False.elim (FQ.f9 _k11 0 y1 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 h.q.he.2 hg wax0)
      ·rcases step53 r (28) with y5|y5
       ·exact False.elim (FQ.f9 _k11 1 h.q.hv.1 high.eq y1 h.q.ha ie h.so hg y5 h.b0 wax0)
       ·rcases step53 k (17) with t3|t3
        ·rcases step53 i (0) with t7|t7
         ·exact False.elim (FQ.f6 _k8 2 t7 h.q.hv.1 h.so t3 y5 h.b0 wax0)
         ·rcases h.highCash64 high with ⟨t8,x1⟩|t8|⟨t8,x1,x8,u3⟩|⟨t8,x1,x8,u3⟩
          ·linarith only[h.q.hv.2,h.so,t7,av,y1,t2,t8,cm,ie,h.b0,h.q.hL,wax1,high.eq,wax0]
          ·linarith only[h.q.hv.2,t7,h.pay.pole.1,cm,y5,t2,y1,high.eq,ut,h.q.hL,wax1,t8,wax0]
          ·exact False.elim (FQ.f9 _k11 2 h.q.hv.1 high.eq h.q.he.2 x1 h.q.hv.2 h.b0 h.so hg y4 wax0)
          ·exact False.elim (FQ.f9 _k11 3 h.q.hv.1 high.eq h.so h.q.he.2 h.b0 x8 hg y4 wax0)
        ·linarith only[cm,y1,h.pay.pole.1,la,t2,h.b0,y0,t3,wax0,high.eq,ut,h.q.hL,wax1,y5]
     ·exact False.elim (FQ.f6 _k8 4 high.eq y9 t5 y4 hg h.q.he.2 wax0)
    ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
     ·linarith only[y4,h.q.he.1,wax0,t2,h.b0,y0,h.pay.pole.1,ut,h.q.hL,wax1,h.so,cm]
     ·linarith only[y0,ie,high.eq,h.q.hi,y4,t2,wax0,h.pay.pole.1,ut,h.q.hL,wax1,y9,cm]
   ·linarith only[av,high.eq,h.b0,h.so,h.q.hv.2,h.q.hc,h.q.he.2,hg,h.pay.pole.1,un,wax1,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (11) with y4|y4
    ·rcases h.vCases with y0|⟨y0,y9,t1,t5,m2,m7⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with y1|y1
      ·exact False.elim (FQ.f9 _k11 5 h.q.hv.2 h.q.hv.1 y1 h.q.ha high.eq h.q.he.2 h.b0 hg h.so wax0)
      ·rcases step53 k (20) with y5|y5
       ·linarith only[ie,h.q.hv.1,y5,h.b0,t2,h.so,cm,y1,h.pay.pole.1,ut,h.q.hL,wax2,wax0]
       ·rcases step53 r (22) with t3|t3
        ·exact False.elim (FQ.f5 _k7 2 hg high.eq y5 h.q.ha t3 wax0)
        ·linarith only[wax0,h.so,t3,t2,h.b0,y0,cm,y1,h.pay.pole.1,ut,h.q.hL,wax2]
     ·exact False.elim (FQ.f6 _k8 6 y4 y9 high.eq t5 h.q.he.2 hg wax0)
    ·linarith only[y4,h.so,h.q.hi,h.q.hv.2,t2,h.b0,ie,cm,h.pay.pole.1,ut,h.q.hL,wax2,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se t2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hi,h.q.hv.2,h.q.he.2,t2,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y7,high.w5,wax0]
    ·linarith only[ge8,h.q.he.2,h.q.hv.2,h.q.hi,t2,cm,high.w2,h.pay.pole.1,ut,h.q.hL,wax1,high.w5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,high.eq,h.q.hv.2,w3,high.w2,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,t2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,w3,h.q.hv.2,high.w2,high.eq,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,t2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,high.eq,h.q.hv.2,high.w2,w3,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,t2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

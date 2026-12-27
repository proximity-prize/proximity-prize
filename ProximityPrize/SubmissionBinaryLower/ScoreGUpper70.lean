import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
section _FQCerts
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
namespace _FN54
open ProximityPrize.SubmissionBinaryLower.FQ.S
def c:=L z0 v11
def q:=L z0 v2
def b:=L v1 v0
def h:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def d:=L z0 v5
def d9:=L z0 (s v8 v9)
def bW:=L v8 (a z1 (s v8 v9))
def bh:=L (a (a v6 v0) v2) z1
def b3:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def j7:=L (s (m 2 v7) (m 2 v0)) v8
def bq:=E (a (s v3 v4) v7) z0
def ff:=L (k 2) v10
def dX:=T (a (a (a (a (a (a (a (a (a (m 306479754 (s v0 v1)) (m 143225348 v1)) (m (-153283468) v2)) (m 79442556 v3)) (m 47578645 (s v4 v5))) (m (-121498519) v6)) (m (-74096373) (s v7 v5))) (m 11878518 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 21172144 v11)) (m 5000000000 v10)) z0
def f:=L z0 v0
def y:=L z0 v10
def ba:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bL:=L z0 (a (a v3 v7) v0)
def fg:=L v7 z0
def j8:=L v3 (s v8 (m 2 v7))
def h6:=L (a z0 z1) v7
def qd:=L (s v4 v6) (m 2 z0)
def ex:=L (m 2 (a z0 z1)) (s v4 v6)
def j9:=L v2 z1
def qe:=E (a (s v0 v1) v3) z0
def qf:=L (a (s v4 (m 2 v3)) z1) v0
def qg:=L (a v1 (m 2 v3)) (m 2 v4)
def qh:=L (s v1 v2) (m 2 z0)
def b4:=L z0 v1
def ja:=L (a v4 (m 2 v7)) (m 2 v8)
def h7:=L v7 z1
def fQ:=L (a z1 z1) v7
def ey:=L (s v8 v9) (m 2 z1)
def j:=L v6 z1
def eW:=L (m 2 (a z1 z1)) (s v8 v9)
def o:=L z0 v6
def w:=L (a v0 v2) z1
def W:=L (m 2 v5) v10
def qj:=L (k 32) (m 2 (a (s v3 v4) v7))
def bH:=L (m 2 v2) (a v3 v0)
def qk:=L (m 2 (a (s v3 v4) v7)) (n (k 32))
def bk:=L z0 v4
def dY:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def e8:=L (k 32) v12
def dN:=L v7 (a v4 v0)
def bu:=T (a (a (a (a (a (a (a (a (a (a (a (m 306479754 (s v0 v1)) (m 143225348 v1)) (m (-153283468) v2)) (m 79442556 v3)) (m 47578645 (s v4 v5))) (m (-121498519) v6)) (m (-74096373) (s v7 v5))) (m 11878518 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 21172144 v11)) (m 137540900 v6)) (m 5000000000 v10)) (m 50 v12)) z0
def h8:=L (s v12 (k 32)) v11
def i:=L (a v0 v2) v6
def ez:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def dr:=L (a v4 z1) v7
def b5:=E v7 (s (a (m 2 v12) v8) v4)
def ql:=L (m 2 (a (s v3 v4) v7)) (m 32 z1)
def jb:=L (a v2 (m 3 v5)) v8
def qm:=L v7 (k 38)
def qn:=L (m 32 (a z1 z1)) (m 2 (a (s v3 v4) v7))
def eX:=L (m 2 (a (s v3 v4) v7)) (m 32 (k 2))
def qp:=L (a (k 38) z1) v7
def bR:=E v12 (k 32)
def eY:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v6)
def jc:=L (a v0 v2) v5
def qq:=E v6 (s (a (m 2 v8) v7) v4)
def qr:=L (m 2 (a (s v3 v4) v6)) (m 32 (k 2))
def qs:=L (a (k 38) z1) v6
def qt:=E v8 (k 32)
def br:=L v5 z0
def g:=L z0 v8
def jd:=L (s v4 v6) (m 2 (k 12))
def h9:=E v2 (s (a (m 2 v4) v3) v0)
def qu:=L (a (k 38) z1) v2
def qv:=E v4 (k 32)
def eZ:=L v3 z1
def je:=L (a z0 z1) v1
def qw:=L (m 2 (a (k 12) z1)) (s v0 v1)
def qx:=L v0 (a z1 (s v0 v1))
def fR:=L (k 2) v0
def jf:=L (s v0 v1) (m 2 z0)
def de:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v5)
def qy:=L (k 32) v7
def fh:=E v5 (s (a (m 2 v7) v6) v4)
def ha:=L (m 2 (a (s v3 v4) v5)) (m 32 (k 2))
def jg:=L (k 2) v6
def qz:=L v4 (k 26)
def fj:=L (m 2 (a z0 z1)) (s v8 v9)
def jh:=L (s v4 v6) (m 2 (k 13))
def qA:=L v3 (k 19)
def qB:=L (a (k 26) z1) v4
def qC:=L (a (k 19) z1) v3
def B:=L v2 z0
def jj:=E v0 z1
def qD:=L (m 2 (a (k 13) z1)) (s v4 v6)
def bv:=L (s v8 v9) v8
def qE:=L (s (a (a (s (m 2 v4) v7) z1) v6) v8) (s (a (m 3 v6) v2) (m 2 v0))
def jk:=E v12 (m 2 (k 32))
def fS:=E v11 v12
def dB:=L (a v4 z1) v5
def qF:=E v7 (m 3 (k 32))
def qG:=L (m 4 (k 32)) v7
def ds:=G (m 2 (s (m 3 v4) (m 2 v12))) (a (m 3 (s v8 v0)) v6)
def dt:=L (m 5 v7) (a (a (s (a (m 4 v12) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dj:=L (m 32 (a (k 2) z1)) (m 2 (a (s v3 v4) v7))
def hb:=L v8 z1
def fk:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def qH:=L (s v4 v6) (m 2 (k 10))
def qJ:=L (m 2 (a (k 10) z1)) (s v4 v6)
def dC:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def eA:=L (a v0 v1) v3
def fT:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def hc:=E v4 (s (a (m 2 v6) v5) v2)
def f0:=L v5 z1
def fU:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) z0
def qK:=L v0 z0
def fl:=L (k 2) v8
def fm:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v8)
def fV:=L (a v0 v1) v4
def jl:=E v5 (s (a (m 2 v7) v6) v3)
def jm:=L (m 32 (a (k 2) z1)) (m 2 (a (s v2 v3) v5))
def jn:=E v7 (k 32)
def qL:=L (s (a (m 3 v4) v1) (m 2 v0)) (s (a (a (s (m 2 v3) v5) z1) v4) v6)
def jp:=L v2 (k 26)
def qM:=L (k 32) v4
def qN:=L (k 2) v3
def jq:=L (s (a (a (s (m 2 v0) v2) z1) v1) v3) z0
def jr:=L v2 (k 43)
def fW:=L (a (k 26) z1) v3
def qP:=L (a (k 43) z1) v7
def fp:=L v1 z0
def qQ:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def fX:=L (a z0 z1) v6
def qR:=L (a (k 3) z1) v8
def qS:=L v3 (k 26)
def qT:=L (s (a (a (s (m 2 v4) v7) z1) v6) v8) z0
def js:=L (s v4 v6) (m 2 (k 11))
def qU:=L v5 (a z1 (s v5 v6))
def qV:=E v4 (s (a (m 2 v7) v5) v2)
def jt:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def qW:=L (s v5 v6) (m 2 z1)
def qX:=L (m 2 (a (k 11) z1)) (s v2 v3)
def e9:=L (a v0 v1) z1
def qY:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def qZ:=E v6 (k 32)
def r0:=L (m 2 (a (k 11) z1)) (s v3 v4)
def r1:=L (m 2 (a (k 11) z1)) (s v4 v6)
def r2:=L v7 (k 45)
def r3:=L (a (k 45) z1) v7
def r4:=L (m 2 (a (k 12) z1)) (s v4 v6)
def z:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bs:=E v2 z1
def eB:=E v8 z1
def r5:=E v12 (m 3 (k 32))
def f1:=L (m 2 v12) (m 3 v11)
def r6:=L (m 4 (k 32)) v11
def r:=L z0 v12
def d1:=L (s v8 v9) (a (m 2 v4) (m 2 v0))
def bS:=L v6 v4
def N:=L z0 v13
def b6:=L z0 v14
def fq:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 67687430 (s v0 v1)) (m 28840483 v1)) (m (-38132058) v2)) (m 5780003 v3)) (m 25033018 (s v4 v5))) (m (-10426111) v6)) (m (-11559606) (s v7 v5))) (m (-6204510) (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 1371013 v11)) (m 5000000000 v10)) (m 20 v12)) (m 745277 v13)) (m 76165 v14)) z0
def fr:=E v6 z0
def eC:=L (k 2) v4
def hd:=L (n (k 64)) v13
def fY:=L v8 (a (a (m 2 v4) v0) z1)
def he:=L (k 64) (m 4 (a (s v3 v4) v7))
def ju:=L (m (-9) (m 4 (a (s v3 v4) v7))) v14
def f2:=L (m 4 (a (s v3 v4) v7)) (n (k 64))
def r7:=L (m 11 (m 4 (a (s v3 v4) v7))) v14
def dD:=L (n (k 64)) v14
def l:=L (a v2 v5) z1
def ea:=L (s v12 (k 64)) v11
def d2:=L (k 64) v12
def jv:=L (s (m 11 (m 4 (a (s v3 v4) v7))) (m 15 (k 64))) v15
def jw:=L (s (m 2 v12) v0) v4
def bb:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 67687430 (s v0 v1)) (m 28840483 v1)) (m (-38132058) v2)) (m 5780003 v3)) (m 25033018 (s v4 v5))) (m (-10426111) v6)) (m (-11559606) (s v7 v5))) (m (-6204510) (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 1371013 v11)) (m 50 v6)) (m 5000000000 v10)) (m (-5265997) v12)) (m 20 v13)) (m 745277 v14)) (m 76165 v15)) z0
def jx:=L (a (m 2 v12) v8) (a v7 v4)
def f3:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def bX:=L v7 v4
def hf:=L (m (-15) (k 64)) v15
def jy:=L (a (k 64) v6) v4
def be:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def jz:=L v16 (k 64)
def jA:=L (m (-10) (k 64)) v15
def fZ:=L (m 4 (s (s (a v8 (m 2 v12)) v7) v4)) v16
def A:=E v3 (s v4 v7)
def fs:=L (s (m 4 v12) (m 2 (a v4 v0))) v16
def jB:=L v16 (m 2 (k 64))
def f4:=L (m 2 (k 64)) v14
def hg:=L (m (-2) (k 64)) v15
def hh:=L v16 (m 3 (k 64))
def g0:=L (m 6 (k 64)) v15
def eb:=L (k 64) v6
def r8:=E v3 (s v4 v5)
def r9:=L v7 (m 3 (k 64))
def ra:=L (s (m 4 v6) (m 2 (a v4 v0))) v7
def rb:=L v3 (k 9)
def jC:=L (a (k 9) z1) v3
def rc:=L v7 (k 21)
def dk:=E v12 (k 64)
def rd:=L (a (k 21) z1) v7
def g1:=L (m 4 (k 64)) v14
def g2:=L (m 30 (k 64)) v15
def bM:=L (m 2 v2) v4
def jD:=L (s v16 (k 64)) v14
def ec:=L (m 2 (k 64)) v12
def ed:=L (a (m (-6) (k 64)) (m 5 v16)) v15
def re:=L v16 (s (m 4 v12) (k 64))
def rf:=L (m 2 (k 64)) v0
def rg:=E v0 (k 64)
def f5:=L (m 4 v12) v14
def f6:=L (m 4 v12) v16
def ft:=E v12 (m 3 (k 64))
def jE:=L (m 4 (k 64)) v11
def jF:=L (k 64) v7
def jG:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 64))
def jH:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 64))
def jJ:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 64))
def rh:=L (m 0 (k 64)) v15
def jK:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 64))
def rj:=L (m (-13) (k 64)) v15
def jL:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 64))
def g3:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 64))
def jM:=L (m (-3) (k 64)) v15
def rk:=L (s v8 v9) (m 2 z0)
def du:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 64))
def ee:=L (m (-12) (k 64)) v15
def rl:=L z0 (s (a (s (m 2 v2) v4) v3) v5)
def rm:=L v2 (k 42)
def rn:=L v3 (k 53)
def jN:=L (a (k 42) z1) v4
def rp:=L (a (k 53) z1) v3
def hj:=L v4 z1
def rq:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v6 v0)) v4)
def rr:=E v7 (k 64)
def jP:=E (m 4 (a (s v2 v3) v5)) (m 6 (k 64))
def hk:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def rs:=L v2 (k 53)
def rt:=E v4 (k 64)
def ru:=L (a (k 43) z1) v0
def rv:=L v3 (k 2)
def rw:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v16
def rx:=L v16 (k 391)
def ry:=L (a (k 2) z1) v8
def rz:=L z0 v3
def rA:=L v4 (k 86)
def rB:=L (a (k 86) z1) v7
def rC:=L (s v4 v5) v4
def rD:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v4 v0)) v3)
def rE:=L (m 2 (a z1 z1)) (s v4 v5)
def rF:=L v2 (k 44)
def fu:=L (s (a (m 3 v6) v2) (m 2 v0)) z1
def rG:=L (s v4 v6) (m 2 (k 22))
def jQ:=L (a (k 44) z1) v4
def jR:=L (m 2 (a (k 22) z1)) (s v4 v6)
def jS:=L (m 7 (k 64)) (m 4 (a (s v3 v4) v7))
def rH:=L (m (-9) (k 64)) v15
def jT:=L (m 8 (k 64)) (m 4 (a (s v3 v4) v7))
def rJ:=E v12 (m 2 (k 64))
def hl:=L (m (-6) (k 64)) v15
def d3:=L (k 2) v9
def dE:=T (a (a (a (a (a (a (a (a (a (a (a (m 35266273 (s v0 v1)) (m 2633261 v1)) (m (-30632811) v2)) (m 6980509 v3)) (m 8336497 (s v4 v5))) (m (-15316406) v6)) (m (-2944634) (s v7 v5))) (m 2587473 v8)) (m 5000000000 v9)) (m 20 v10)) (m 337428 v11)) (m 143746 v12)) z0
def D:=L z0 v9
def e:=L (m 2 v5) v9
def jU:=L v3 (n z1)
def rK:=L v4 z0
def g4:=L (a (n z1) z1) v3
def rL:=L v13 (a z1 (s v13 v14))
def hm:=L v3 (s v13 (m 2 v7))
def hn:=L (a z0 z1) v4
def rM:=L (s v13 v14) (m 2 z0)
def hp:=L v6 z0
def jV:=E v13 z1
def rN:=L (a v2 (m 3 v5)) v13
def jW:=L (a (s v13 (m 2 v7)) z1) v3
def jX:=L (a v4 (m 2 v7)) (m 2 v13)
def g5:=L (n (k 64)) v11
def rP:=L (m (-9) (m 4 (a (s v3 v4) v7))) v12
def rQ:=L (a (a v4 v0) v1) z1
def rR:=L z0 (a (a v2 v5) v0)
def rS:=L (m 4 (a (s v2 v3) v5)) (n (k 64))
def rT:=L (s v3 v4) (m 2 (k 7))
def jY:=L v5 (a v3 v0)
def hq:=L (m 11 (m 4 (a (s v3 v4) v7))) v12
def rU:=L (m 4 (a (s v3 v4) v7)) (m 64 (n (k 2)))
def jZ:=L (m 2 (a (k 7) z1)) (s v4 v6)
def rV:=L (m 64 (a (n (k 2)) z1)) (m 4 (a (s v3 v4) v7))
def dF:=L z0 v7
def hr:=L v7 (n z1)
def l0:=L v2 (a v3 v7)
def dG:=L (n (k 64)) v12
def b1:=L (a v2 (m 3 v5)) v14
def eD:=L (s v10 (k 64)) v8
def dl:=L (k 64) v10
def hs:=L (s (m 11 (m 4 (a (s v3 v4) v7))) (m 15 (k 64))) v13
def bN:=L (s (m 2 v10) v0) v4
def l1:=L (a v14 (m 2 v10)) (a v3 (m 2 v7))
def bf:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 35266273 (s v0 v1)) (m 2633261 v1)) (m (-30632811) v2)) (m 6980509 v3)) (m 8336497 (s v4 v5))) (m (-15316406) v6)) (m (-2944634) (s v7 v5))) (m 2587473 v8)) (m 10281452 v6)) (m 5000000000 v9)) (m (-5662033) v10)) (m 20 v11)) (m 337428 v12)) (m 143746 v13)) z0
def rW:=L (s (a (m 2 v10) v4) v0) (a (m 2 v3) (m 2 v7))
def bK:=L v10 v4
def l2:=L z0 (m 4 (a (s v3 v4) v7))
def l3:=L (m (-15) (k 64)) v13
def rX:=L v15 (k 64)
def l4:=L (m (-10) (k 64)) v13
def dH:=L (m 4 (s (s (a v14 (m 2 v10)) v7) v4)) v15
def rY:=L v14 (k 64)
def dJ:=L (s (m 4 v10) (m 2 (a v4 v0))) v14
def rZ:=L v15 (m 2 (k 64))
def ht:=L (m (-2) (k 64)) v13
def t0:=L v14 (m 2 (k 64))
def t1:=L v15 (m 3 (k 64))
def hu:=L (m 6 (k 64)) v13
def t2:=L v14 (m 3 (k 64))
def t3:=L (s v4 v6) (m 2 (k 15))
def dP:=E v10 (k 64)
def t4:=L (m 2 (a (k 15) z1)) (s v4 v6)
def t5:=L (s (s (m 2 v5) v3) (m 6 v0)) (m 4 v2)
def t6:=L v4 v3
def t7:=E v2 (s v3 v5)
def t8:=L v2 (n z1)
def hv:=L (m 4 (k 64)) v12
def hw:=L (m 30 (k 64)) v13
def t9:=L v1 z1
def ta:=L (s v15 (k 64)) v12
def hx:=L (m 2 (k 64)) v10
def tb:=L (a (m (-6) (k 64)) (m 5 v15)) v13
def tc:=L (s v14 (k 64)) v12
def f7:=L (a (m (-6) (k 64)) (m 5 v14)) v13
def td:=L v14 (s (m 4 v10) (k 64))
def dZ:=L (m 4 v10) v12
def fv:=L (m 4 v10) v14
def bd:=E v8 v10
def g6:=E v10 (m 3 (k 64))
def dv:=L (m 2 v10) (m 3 v8)
def l5:=L (m 4 (k 64)) v8
def e0:=E v5 (s (a (m 2 v6) v7) v4)
def da:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v14) v0)
def J:=E v7 (s (a (m 2 v10) v14) v4)
def te:=L (m 0 (k 64)) v13
def tf:=L (m (-13) (k 64)) v13
def tg:=E (m 4 (a (s v3 v4) v5)) (m 5 (k 64))
def th:=L v4 (k 44)
def l6:=L (m (-3) (k 64)) v13
def l7:=L (k 64) v4
def l8:=E v3 (s (a (m 2 v4) v5) v1)
def tj:=E (m 4 (a (s v0 v1) v3)) (m 5 (k 64))
def tk:=L (s v1 v2) (m 2 (k 22))
def hy:=E v5 z1
def tl:=L (k 4) (s (m 2 v0) v3)
def bw:=G (m 2 (s (m 3 v4) (m 2 v10))) (a (m 3 (s v14 v0)) v6)
def fw:=L (m (-12) (k 64)) v13
def l9:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def tm:=L (s v2 v3) (m 2 (k 20))
def tn:=L (k 64) v3
def tp:=E v2 (s (a (m 2 v3) v4) v0)
def tq:=L z0 (s (a (s (m 2 v0) v2) v1) v4)
def tr:=L (m 2 (a (k 20) z1)) (s v0 v1)
def ts:=L v0 (k 42)
def hz:=L z0 (s (a (s (m 2 v4) v7) v6) v14)
def hA:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v14)
def tt:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def tu:=L v6 (a z1 (s v6 v7))
def tv:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v6 v0)) v3)
def la:=E v4 (s (a (m 2 v5) v6) v2)
def tw:=L (s (a (a (s (m 2 v2) v4) z1) v3) v6) z0
def tx:=L (s v6 v7) (m 2 z0)
def hB:=G (m 2 (s (m 3 v3) (m 2 v6))) (a (m 3 (s v7 v0)) v4)
def hC:=E v5 (s (a (m 2 v6) v7) v3)
def ty:=E v6 (k 64)
def tz:=L v2 (k 52)
def fx:=L (s v14 v15) v14
def f8:=L (s (a (a (s (m 2 v4) v7) z1) v6) v14) z0
def hD:=L (m 2 (a z0 z1)) (s v14 v15)
def tA:=L (a (k 52) z1) v3
def e1:=E v14 z1
def bx:=L (m 5 v7) (a (a (s (a (m 4 v10) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def tB:=L (m (-9) (k 64)) v13
def tC:=E v10 (m 2 (k 64))
def hE:=L (m (-6) (k 64)) v13
def tD:=L (m 4 (k 64)) v10
def dQ:=T (a (a (a (a (a (a (a (a (a (a (a (m 31351801 (s v0 v1)) (m 15676026 v1)) (m (-24569925) v2)) (m 6142706 v3)) (m 6142856 (s v4 v5))) (m (-5098531) v6)) (m (-1124719) (s v7 v5))) (m 3844184 v8)) (m 5000000000 v9)) (m 1845204 v10)) (m 305504 v11)) (m 307531 v12)) z0
def bZ:=L (k 128) v13
def hF:=L v13 v10
def g7:=L (m (-6) v13) v12
def d4:=L (n v13) v11
def g8:=E (m 4 (a (s v3 v4) v7)) v13
def eE:=L (m (-4) v13) v12
def tE:=L (m 2 v13) (m 4 (a (s v3 v4) v7))
def tF:=L (a (a v3 v0) v1) z1
def tG:=L z0 (a (a v2 v4) v0)
def tH:=L (s (a v2 v4) v3) (m 2 (n z1))
def fy:=E (m 4 (a (s v3 v4) v7)) (n v13)
def tJ:=L (m 2 (a (n z1) z1)) (s (a v3 v7) v6)
def tK:=L (k 4) (s (m 2 v3) v7)
def tL:=L v0 (a v1 v3)
def tM:=L (s (a v1 v3) v2) (m 2 z0)
def tN:=E v2 z0
def tP:=L (m 2 (a z0 z1)) (s (a v3 v7) v6)
def tQ:=L (m 4 (a (s v3 v4) v7)) (m (-2) v13)
def tR:=L (a (m (-6) v13) (m 0 (m 4 (a (s v3 v4) v7)))) v12
def K:=L (n v14) v12
def dw:=L (n v0) v3
def x:=L (k 128) v14
def b7:=L v14 v10
def lb:=L (a (m (-6) v14) (m 0 (m 4 (a (s v3 v4) v7)))) v13
def bl:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 31351801 (s v0 v1)) (m 15676026 v1)) (m (-24569925) v2)) (m 6142706 v3)) (m 6142856 (s v4 v5))) (m (-5098531) v6)) (m (-1124719) (s v7 v5))) (m 3844184 v8)) (m 50 v6)) (m 5000000000 v9)) (m (-5834925) v10)) (m 1845204 v11)) (m 305504 v12)) (m 307531 v13)) z0
def bg:=L (a v2 (m 3 v5)) v15
def e2:=L (m 4 (a (s v3 v4) v7)) z0
def dm:=L (a (m 2 v10) v15) (a v7 v4)
def d5:=L (m (-6) v14) v13
def tS:=L (m 4 (a (s v3 v4) v7)) v14
def bD:=L (s v10 v14) v8
def e3:=L (a v14 v6) v4
def hG:=E (m 4 (a (s v3 v4) v7)) (m 2 v14)
def lc:=L (m 3 v14) (m 4 (a (s v3 v4) v7))
def t:=L (k 128) v15
def O:=L v15 v10
def eF:=L v16 v15
def F:=L (m (-2) v15) v13
def dK:=L (m 4 (s (s (a v14 (m 2 v10)) v7) v4)) v16
def hH:=L v15 v14
def f9:=L (m (-2) v14) v13
def dx:=L (s (m 4 v10) (m 2 (a v4 v0))) v15
def eG:=L v16 (m 2 v15)
def eH:=L (m 2 v15) v12
def tT:=L (m 0 v15) v13
def hJ:=L v15 (m 2 v14)
def hK:=L (m 2 v14) v12
def d0:=L (m 0 v14) v13
def df:=L (s v16 v15) v12
def eJ:=L v16 (m 3 v15)
def tU:=L (m 7 v15) v13
def eK:=L (s v15 v14) v12
def hL:=L v15 (m 3 v14)
def tV:=L (m 7 v14) v13
def g9:=L (a v6 v5) (a v4 v0)
def bB:=E v10 v14
def eL:=L (m 4 v14) v12
def ld:=L (m 15 v14) v13
def bC:=L (s v10 v15) v8
def eM:=L (m 2 v15) v10
def tW:=L (a (m (-4) v15) (m 2 v16)) v13
def fz:=L (m 2 v14) v10
def fA:=L (a (m (-4) v14) (m 2 v15)) v13
def tX:=L v15 (s (m 4 v10) v14)
def tY:=L (k 128) v1
def tZ:=L (m 2 v1) v0
def w0:=E v0 v1
def ga:=L (m 4 v10) v15
def e4:=E v10 (m 3 v14)
def fB:=L (m 4 v14) v8
def lf:=L (k 128) v8
def lg:=L v8 v6
def w1:=E (m 4 (a (s v3 v4) v5)) (m 0 v8)
def w2:=E (m 4 (a (s v3 v4) v5)) (m 1 v8)
def d6:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def b0:=E v7 (s (a (m 2 v10) v15) v4)
def fC:=E (m 4 (a (s v3 v4) v7)) (m 3 v14)
def gb:=E (m 4 (a (s v3 v4) v7)) (m 4 v15)
def fD:=L (m 3 v15) v13
def fE:=E (m 4 (a (s v3 v4) v7)) (m 5 v14)
def bj:=E v10 v15
def eN:=E (m 4 (a (s v3 v4) v7)) (m 6 v15)
def lh:=L (m (-6) v15) v13
def lj:=L z0 (s v14 v15)
def bP:=L (k 128) v16
def w3:=E v10 v16
def w4:=E (m 4 (a (s v3 v4) v7)) (m 6 v16)
def w5:=L (m (-6) v16) v13
def eP:=E (m 4 (a (s v3 v4) v7)) (m 6 v14)
def gc:=E v15 z1
def hM:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def hN:=E v1 z1
def dg:=G (m 2 (s (m 3 v4) (m 2 v10))) (a (m 3 (s v15 v0)) v6)
def gd:=L (s (a (a (s (m 2 v4) v7) z1) v6) v15) z0
def e5:=L (m 7 v14) (m 4 (a (s v3 v4) v7))
def hP:=L (m 8 v14) (m 4 (a (s v3 v4) v7))
def dy:=E v10 (m 2 v14)
def dT:=L (m (-4) v14) v13
def gf:=L (m 4 v14) v10
def ef:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 31204381 (s v0 v1)) (m 15602316 v1)) (m (-24569925) v2)) (m 6043689 v3)) (m 6241874 (s v4 v5))) (m (-12284962) v6)) (m (-3962981) (s v7 v5))) (m 594662 v8)) (m 5000000000 v9)) (m 681746 v10)) (m 123867 v11)) (m 247734 v12)) (m 297179 v13)) z0
def bE:=L (n v14) v11
def bT:=L (m (-2) v14) v12
def bQ:=E (m 4 (a (s v3 v4) v7)) v14
def bJ:=L (m (-3) v14) v13
def fa:=L (m 2 v14) (m 4 (a (s v3 v4) v7))
def eg:=E (m 4 (a (s v3 v4) v7)) (n v14)
def gg:=L (m 4 (a (s v3 v4) v7)) (m (-2) v14)
def gh:=L (a (m (-6) v14) (m 1 (m 4 (a (s v3 v4) v7)))) v13
def M:=L (n v15) v12
def eh:=L (a (m (-6) v15) (m 1 (m 4 (a (s v3 v4) v7)))) v14
def bm:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 31204381 (s v0 v1)) (m 15602316 v1)) (m (-24569925) v2)) (m 6043689 v3)) (m 6241874 (s v4 v5))) (m (-12284962) v6)) (m (-3962981) (s v7 v5))) (m 594662 v8)) (m 15672942 v6)) (m 5000000000 v9)) (m (-3021694) v10)) (m 681746 v11)) (m 123867 v12)) (m 247734 v13)) (m 297179 v14)) z0
def bF:=L (a v2 (m 3 v5)) v16
def dU:=L (a (m 2 v10) v16) (a v7 v4)
def fb:=L (m 4 (a (s v3 v4) v7)) v15
def b8:=L (m (-6) v15) v14
def dz:=E (m 4 (a (s v3 v4) v7)) (m 2 v15)
def eQ:=L (a v15 v6) v4
def gj:=L (m 3 v15) (m 4 (a (s v3 v4) v7))
def dn:=L v16 v10
def dL:=L (n v16) v13
def gk:=L v17 v16
def gl:=L (m (-4) v16) v14
def db:=L (m 4 (s (s (a v15 (m 2 v10)) v7) v4)) v17
def dM:=L (s v16 (m 2 v15)) v13
def gm:=L (m (-4) v15) v14
def dc:=L (s (m 4 v10) (m 2 (a v4 v0))) v16
def ej:=L (s v17 (m 2 v16)) v13
def gn:=L v17 (m 2 v16)
def gp:=L (m 2 v16) v12
def gq:=L (m 1 v16) v14
def gr:=L (m 1 v15) v14
def ek:=L (s v17 v16) v12
def gs:=L v17 (m 3 v16)
def gu:=L (m 6 v16) v14
def el:=L (m 6 v15) v14
def gv:=L (m 4 v15) v12
def dh:=L z0 v15
def fc:=L (s v10 v16) v8
def gw:=L (m 2 v16) v10
def gx:=L (a (m (-2) v16) (m 2 v17)) v14
def gy:=L (a (m (-2) v15) (m 2 v16)) v14
def dd:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def b9:=E v7 (s (a (m 2 v10) v16) v4)
def gz:=E (m 4 (a (s v3 v4) v7)) (m 3 v15)
def gA:=L (m (-3) v15) v14
def lk:=E (m 4 (a (s v3 v4) v7)) (m 4 v16)
def gB:=L (m (-2) v16) v14
def gC:=E (m 4 (a (s v3 v4) v7)) (m 5 v15)
def em:=L (m 0 v15) v14
def bU:=L (m 7 v15) (m 4 (a (s v3 v4) v7))
def gD:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def gE:=E v16 z1
def gF:=L z0 v16
def dp:=G (m 2 (s (m 3 v4) (m 2 v10))) (a (m 3 (s v16 v0)) v6)
def gG:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) z0
def gH:=L (m 8 v15) (m 4 (a (s v3 v4) v7))
def dR:=E v10 (m 2 v15)
def bG:=L (m (-2) v15) v14
def hQ:=L (m 4 (a (s v3 v4) v7)) (m 9 v15)
def gJ:=E (m 4 (a (s v3 v4) v7)) (m 10 v15)
def hR:=L (m 11 v15) (m 4 (a (s v3 v4) v7))
def e6:=E v10 (m 3 v15)
def hS:=L (m 4 (a (s v3 v4) v7)) (m 15 v15)
def ll:=E v10 (m 3 v16)
def hT:=L (m 17 v15) (m 4 (a (s v3 v4) v7))
def gK:=L (m 4 v15) v8
def en:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 31204381 (s v0 v1)) (m 15602316 v1)) (m (-24569925) v2)) (m 6043698 v3)) (m 6241864 (s v4 v5))) (m (-12284962) v6)) (m (-3963022) (s v7 v5))) (m 594707 v8)) (m 5000000000 v9)) (m 742901 v10)) (m 123862 v11)) (m 247752 v12)) (m 297170 v13)) z0
def bt:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 31204381 (s v0 v1)) (m 15602316 v1)) (m (-24569925) v2)) (m 6043698 v3)) (m 6241864 (s v4 v5))) (m (-12284962) v6)) (m (-3963022) (s v7 v5))) (m 594707 v8)) (m 18403019 v6)) (m 5000000000 v9)) (m (-3021671) v10)) (m 742901 v11)) (m 123862 v12)) (m 247752 v13)) (m 297170 v14)) z0
def hU:=L z0 (s v16 v17)
def hV:=L (s v16 v17) v16
def ep:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 150000450 (s v0 v1)) (m 87223937 v1)) (m (-134840195) v2)) (m 33166563 v3)) (m 34254135 (s v4 v5))) (m (-67420097) v6)) (m (-21748435) (s v7 v5))) (m 3262315 v8)) (m 5000000000 v9)) (m 3742280 v10)) (m 679639 v11)) (m 1359277 v12)) (m 1631133 v13)) z0
def bn:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 150000450 (s v0 v1)) (m 87223937 v1)) (m (-134840195) v2)) (m 33166563 v3)) (m 34254135 (s v4 v5))) (m (-67420097) v6)) (m (-21748435) (s v7 v5))) (m 3262315 v8)) (m 85906367 v6)) (m 5000000000 v9)) (m (-16583131) v10)) (m 3742280 v11)) (m 679639 v12)) (m 1359277 v13)) (m 1631133 v14)) z0
def lm:=L v16 v13
def hW:=L (n v15) v13
def ln:=E (m 4 (a (s v3 v4) v7)) (m 16 v15)
def er:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 150000450 (s v0 v1)) (m 87223937 v1)) (m (-134840195) v2)) (m 33166565 v3)) (m 34254132 (s v4 v5))) (m (-67420097) v6)) (m (-21748423) (s v7 v5))) (m 150000050 v8)) (m 5000000000 v9)) (m 387933 v10)) (m 679645 v11)) (m 1359275 v12)) (m 1631132 v13)) z0
def bz:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 150000450 (s v0 v1)) (m 87223937 v1)) (m (-134840195) v2)) (m 33166565 v3)) (m 34254132 (s v4 v5))) (m (-67420097) v6)) (m (-21748423) (s v7 v5))) (m 150000050 v8)) (m 85907344 v6)) (m 5000000000 v9)) (m (-16583148) v10)) (m 387933 v11)) (m 679645 v12)) (m 1359275 v13)) (m 1631132 v14)) z0
def dV:=T (a (a (a (a (a (a (a (a (a (a (a (m 10000450 (s v0 v1)) (m 350 v1)) (m (-9438278) v2)) (m 3510745 v3)) (m 4290117 (s v4 v5))) (m (-2742769) v6)) (m (-2150216) (s v7 v5))) (m 121076 v8)) (m 5000000000 v9)) (m 20 v10)) (m 210649 v11)) (m 155691 v12)) z0
def lp:=E (m 4 (a (s v3 v4) v7)) (m 2 v13)
def lq:=L (m (-8) v13) v12
def lr:=L (m 3 v13) (m 4 (a (s v3 v4) v7))
def ls:=L (m (-12) v13) v12
def lu:=L (m 4 (a (s v3 v4) v7)) (n v13)
def gL:=L (m 3 (m 4 (a (s v3 v4) v7))) v12
def gM:=L (a (m (-12) v14) (m 3 (m 4 (a (s v3 v4) v7)))) v13
def V:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 10000450 (s v0 v1)) (m 350 v1)) (m (-9438278) v2)) (m 3510745 v3)) (m 4290117 (s v4 v5))) (m (-2742769) v6)) (m (-2150216) (s v7 v5))) (m 121076 v8)) (m 50 v6)) (m 5000000000 v9)) (m (-2239049) v10)) (m 20 v11)) (m 210649 v12)) (m 155691 v13)) z0
def d7:=L (m (-12) v14) v13
def w6:=L (k 128) v9
def hX:=L v9 v7
def hY:=E (m 4 (a (s v3 v4) v6)) v9
def hZ:=L (a (m 2 v7) v8) (a v6 v4)
def w7:=L (s (a v3 v6) v5) (m 2 (k 85))
def w8:=L (m 2 (a (k 85) z1)) (s (a v3 v7) v6)
def gN:=L v14 (m 16 (k 8))
def w9:=L (m 16 (a (k 8) z1)) v9
def wa:=L (s (a v3 v6) v5) (m 2 (k 96))
def wb:=L (m 2 (a (k 96) z1)) (s (a v3 v7) v6)
def wc:=L v14 (m 16 (k 9))
def wd:=L (m 16 (a (k 9) z1)) v9
def we:=L (s (a v3 v6) v5) (m 2 (k 107))
def wf:=L (m 2 (a (k 107) z1)) (s (a v3 v7) v6)
def wg:=L v14 (m 16 (k 10))
def wh:=L (m 16 (a (k 10) z1)) v14
def wj:=L v3 (k 78)
def wk:=L (a (k 78) z1) v3
def wl:=L v14 (m 16 (k 11))
def wm:=L (m 16 (a (k 11) z1)) v14
def j0:=L (s (m 3 (m 4 (a (s v3 v4) v7))) (m 15 v14)) v13
def lv:=L (m 5 v14) (m 4 (a (s v3 v4) v7))
def lw:=L (m (-5) v15) v13
def lx:=L (m (-5) v14) v13
def ly:=L (m 2 v15) v13
def lz:=L (m 2 v14) v13
def lA:=L (m 9 v15) v13
def eR:=L (m 9 v14) v13
def lB:=L (a (m (-3) v15) (m 3 v16)) v13
def lC:=L (a (m (-3) v14) (m 3 v15)) v13
def wn:=L (m (-9) v14) v13
def wp:=L (a (s (s v7 (m 2 v4)) v15) (m 3 v6)) (m 2 (n (k 44)))
def j1:=L (m 16 (a (k 8) z1)) v14
def wq:=L (m 2 (a (n (k 44)) z1)) (a (s (s v7 (m 2 v4)) v15) (m 3 v6))
def wr:=E (m 4 (a (s v3 v4) v7)) (m 4 v14)
def ws:=L z0 (s v15 v16)
def wt:=L (s v15 v16) v15
def wu:=L (s (s v4 v10) v6) (m 2 (n (k 20)))
def wv:=L (m 2 (a (n (k 20)) z1)) (s (s v4 v10) v6)
def fd:=L (m (-8) v14) v13
def lD:=L (m 4 (a (s v3 v4) v7)) (m 9 v14)
def ww:=E (m 4 (a (s v3 v4) v7)) (m 10 v14)
def es:=L (m 11 v14) (m 4 (a (s v3 v4) v7))
def j2:=L (k 128) v6
def lE:=E v4 (m 2 v6)
def wx:=L (m 11 v6) (m 4 (a (s v0 v1) v3))
def wy:=L z0 (s (a (s (m 2 v1) v3) v2) v5)
def wz:=L (a (a v0 v5) (m 2 v2)) (m 4 (k 45))
def lF:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v15)
def wA:=L (m 4 (a (k 45) z1)) (a (a v3 v15) (m 2 v6))
def wB:=L (s (s v2 v4) v3) (m 2 (n (k 49)))
def wC:=L v6 (m 16 (k 9))
def gP:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def wD:=L (m 16 (a (k 9) z1)) v14
def wE:=L (m 2 (a (n (k 49)) z1)) (s (s v4 v10) v6)
def lG:=L (m 4 (a (s v3 v4) v7)) (m 15 v14)
def wF:=E (m 4 (a (s v3 v4) v7)) (m 16 v14)
def lH:=L (m 17 v14) (m 4 (a (s v3 v4) v7))
def fF:=T (a (a (a (a (a (a (a (a (a (a (a (m 31204381 (s v0 v1)) (m 15602316 v1)) (m (-24569925) v2)) (m 5404605 v3)) (m 6880958 (s v4 v5))) (m (-12284962) v6)) (m (-3327712) (s v7 v5))) (m 225234 v8)) (m 5000000000 v9)) (m 20 v10)) (m 350285 v11)) (m 250204 v12)) z0
def bc:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 31204381 (s v0 v1)) (m 15602316 v1)) (m (-24569925) v2)) (m 5404605 v3)) (m 6880958 (s v4 v5))) (m (-12284962) v6)) (m (-3327712) (s v7 v5))) (m 225234 v8)) (m 16163223 v6)) (m 5000000000 v9)) (m (-3652927) v10)) (m 20 v11)) (m 350285 v12)) (m 250204 v13)) z0
def wG:=L (k 128) v3
def wH:=L (m 2 v3) (m 4 (a (s v0 v1) v2))
def wJ:=L (m 4 (a (s v0 v1) v2)) v3
def wK:=L (m (-9) v15) v13
def j3:=L (m (-3) v15) v13
def wL:=L (m (-4) v15) v13
def fG:=T (a (a (a (a (a (a (a (a (a (a (a (m 31203934204 (s v0 v1)) (m 15601968602 v1)) (m (-24570021570) v2)) (m 5432177391 v3)) (m 6852850894 (s v4 v5))) (m (-4430800756) v6)) (m (-3337834626) (s v7 v5))) (m 300611302 v8)) (m 100000006000 v9)) (m 100 v10)) (m 363242458 v11)) (m 248699972 v12)) z0
def et:=E (m 4 (a (s v3 v4) v7)) (k 128)
def wM:=L (m (-4) (k 128)) v12
def gQ:=L (n (k 128)) v11
def lJ:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 128))
def wN:=L (m (-8) (k 128)) v12
def lK:=L (m 3 (k 128)) (m 4 (a (s v3 v4) v7))
def wP:=L (m (-12) (k 128)) v12
def wQ:=L (m 4 (a (s v3 v4) v7)) (n (k 128))
def bV:=L (k 128) v10
def lL:=L (a (m (-12) (k 128)) (m 3 (m 4 (a (s v3 v4) v7)))) v13
def bp:=L (n (k 128)) v12
def dS:=L (s v10 (k 128)) v8
def U:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 31203934204 (s v0 v1)) (m 15601968602 v1)) (m (-24570021570) v2)) (m 5432177391 v3)) (m 6852850894 (s v4 v5))) (m (-4430800756) v6)) (m (-3337834626) (s v7 v5))) (m 300611302 v8)) (m 16715818041 v6)) (m 100000006000 v9)) (m (-3691263584) v10)) (m 100 v11)) (m 363242458 v12)) (m 248699972 v13)) z0
def eu:=L (a (m 2 v10) v14) (a v7 v4)
def e7:=L (m (-12) (k 128)) v13
def wR:=L (s v4 v6) (m 2 (k 70))
def wS:=L (m 2 (a (k 70) z1)) (s v4 v6)
def bY:=E v10 (k 128)
def gR:=E v10 (m 2 (k 128))
def gS:=E v10 (m 3 (k 128))
def lM:=L (m 4 (k 128)) v10
def lN:=L (m 4 (k 128)) v8
def j4:=L (m 2 (k 128)) v10
def wT:=L (m 2 (k 128)) (m 4 (a (s v0 v1) v2))
def wU:=L (m 4 (a (s v0 v1) v2)) (k 128)
def lP:=L (s (m 3 (m 4 (a (s v3 v4) v7))) (m 15 (k 128))) v13
def wV:=L (m 2 (k 128)) (m 4 (a (s v3 v4) v7))
def gT:=L (a (k 128) v6) v4
def wW:=L (m 5 (k 128)) (m 4 (a (s v3 v4) v7))
def ev:=L (m (-4) (k 128)) v13
def eS:=L (m 7 (k 128)) (m 4 (a (s v3 v4) v7))
def lQ:=L (m (-5) (k 128)) v13
def wX:=L v15 (k 128)
def wY:=L v14 (k 128)
def wZ:=L v15 (m 2 (k 128))
def gU:=L (m 2 (k 128)) v12
def lR:=L (m 2 (k 128)) v13
def x0:=L v14 (m 2 (k 128))
def x1:=L v15 (m 3 (k 128))
def j5:=L (m 9 (k 128)) v13
def x2:=L v14 (m 3 (k 128))
def x3:=L (m 4 (k 128)) v12
def x4:=L (a (m (-3) (k 128)) (m 3 v15)) v13
def x5:=L (s v15 (k 128)) v12
def x6:=L (a (m (-3) (k 128)) (m 3 v14)) v13
def x7:=L (s v14 (k 128)) v12
def x8:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 128))
def x9:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 128))
def xa:=L (m (-9) (k 128)) v13
def xb:=L (s v4 v6) (m 2 (k 57))
def gV:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 128))
def gW:=L (m (-6) (k 128)) v13
def lS:=L (m 2 (a (k 57) z1)) (s v4 v6)
def xc:=L v14 z1
def lT:=L (k 128) v7
def lU:=E v6 (s (a (m 2 v7) v8) v4)
def lV:=E (m 4 (a (s v3 v4) v6)) (m 3 (k 128))
def xd:=L (m 2 (a (k 57) z1)) (s v4 v5)
def xe:=L v4 (k 116)
def xf:=L (a (k 116) z1) v4
def xg:=L (k 2) v14
def xh:=L (a v4 z1) v6
def xj:=L (s (a (a (s (m 2 v4) v6) z1) v5) v8) (s (a (m 3 v5) v2) (m 2 v0))
def xk:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 128))
def ew:=L (m (-3) (k 128)) v13
def xl:=L v4 (k 89)
def fH:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 128))
def fJ:=L (m 0 (k 128)) v13
def lW:=L (a (k 89) z1) v4
def xm:=L v14 z0
def xn:=L v3 (k 83)
def xp:=L (a (k 83) z1) v3
def xq:=L (a z0 z1) v14
def eT:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 128))
def lX:=L (s v4 v6) (m 2 (k 42))
def gX:=L (m 2 (a (k 42) z1)) (s v4 v6)
def xr:=L v3 (k 106)
def xs:=L (a (k 106) z1) v3
def eU:=L (m (-8) (k 128)) v13
def xt:=L v3 (k 138)
def xu:=E (m 4 (a (s v3 v4) v7)) (m 7 (k 128))
def xv:=L (a (k 138) z1) v3
def xw:=L (m 8 (k 128)) (m 4 (a (s v3 v4) v7))
def xx:=L (m 4 (a (s v3 v4) v7)) (m 9 (k 128))
def xy:=E (m 4 (a (s v3 v4) v7)) (m 10 (k 128))
def xz:=L (m 11 (k 128)) (m 4 (a (s v3 v4) v7))
def xA:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 128))
def xB:=E (m 4 (a (s v3 v4) v7)) (m 16 (k 128))
def xC:=L (m 17 (k 128)) (m 4 (a (s v3 v4) v7))
def fK:=T (a (a (a (a (a (a (a (a (a (a (a (m 31203934204 (s v0 v1)) (m 15601968602 v1)) (m (-24570021570) v2)) (m 5381490481 v3)) (m 6903537804 (s v4 v5))) (m (-12285012285) v6)) (m (-3338924790) (s v7 v5))) (m 230528927 v8)) (m 100000006000 v9)) (m 16012 v10)) (m 350090408 v11)) (m 248820053 v12)) z0
def gY:=L (n (k 256)) v11
def j6:=E (m 4 (a (s v3 v4) v7)) (k 256)
def xD:=L (m (-4) (k 256)) v12
def lY:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 256))
def xE:=L (m (-8) (k 256)) v12
def lZ:=L (m 3 (k 256)) (m 4 (a (s v3 v4) v7))
def xF:=L (m (-12) (k 256)) v12
def xG:=L (m 4 (a (s v3 v4) v7)) (n (k 256))
def bA:=L (n (k 256)) v12
def dW:=L (s v10 (k 256)) v8
def dq:=L (k 256) v10
def q0:=L (a (m (-12) (k 256)) (m 3 (m 4 (a (s v3 v4) v7)))) v13
def b2:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 31203934204 (s v0 v1)) (m 15601968602 v1)) (m (-24570021570) v2)) (m 5381490481 v3)) (m 6903537804 (s v4 v5))) (m (-12285012285) v6)) (m (-3338924790) (s v7 v5))) (m 230528927 v8)) (m 8084015582 v6)) (m 100000006000 v9)) (m (-3639736110) v10)) (m 16012 v11)) (m 350090408 v12)) (m 248820053 v13)) z0
def gZ:=L (m (-12) (k 256)) v13
def xH:=L (m 2 (k 256)) (m 4 (a (s v0 v1) v2))
def xJ:=L (m 4 (a (s v0 v1) v2)) (k 256)
def h0:=L (a (k 256) v6) v4
def xK:=L (m 2 (k 256)) (m 4 (a (s v3 v4) v7))
def q1:=L (s (m 3 (m 4 (a (s v3 v4) v7))) (m 15 (k 256))) v13
def xL:=L (m 5 (k 256)) (m 4 (a (s v3 v4) v7))
def fe:=L (m (-4) (k 256)) v13
def fL:=L (m 7 (k 256)) (m 4 (a (s v3 v4) v7))
def xM:=L v15 (k 256)
def q2:=L (m (-5) (k 256)) v13
def xN:=L v14 (k 256)
def xP:=L v15 (m 2 (k 256))
def h1:=L (m 2 (k 256)) v12
def q3:=L (m 2 (k 256)) v13
def xQ:=L v14 (m 2 (k 256))
def xR:=L v15 (m 3 (k 256))
def h2:=L (m 9 (k 256)) v13
def xS:=L v14 (m 3 (k 256))
def d8:=E v10 (k 256)
def q4:=L (m 4 (k 256)) v12
def xT:=L (s v15 (k 256)) v12
def q5:=L (m 2 (k 256)) v10
def xU:=L (a (m (-3) (k 256)) (m 3 v15)) v13
def xV:=L (s v14 (k 256)) v12
def xW:=L (a (m (-3) (k 256)) (m 3 v14)) v13
def q6:=L (k 256) v6
def xX:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 256))
def xY:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 256))
def xZ:=L (m (-9) (k 256)) v13
def q7:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 256))
def q8:=L (m (-6) (k 256)) v13
def y0:=L (s v4 v6) (m 2 (k 115))
def y1:=L (m 2 (a (k 115) z1)) (s v4 v6)
def y2:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 256))
def dA:=L (m (-3) (k 256)) v13
def h3:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 256))
def h4:=L (m 0 (k 256)) v13
def y3:=L (s v4 v6) (m 2 (k 89))
def y4:=L (m 2 (a (k 89) z1)) (s v4 v6)
def y5:=L (k 256) v3
def y6:=E v2 (s (a (m 2 v3) v4) v1)
def y7:=E (m 4 (a (s v0 v1) v2)) (m 5 (k 256))
def y8:=L v1 (k 180)
def y9:=E v4 z1
def ya:=L (k 4) (s (m 2 v0) v2)
def q9:=L (a (k 180) z1) v4
def fM:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 256))
def yb:=L v3 (k 213)
def yc:=L (a (k 213) z1) v3
def yd:=L (k 256) v5
def ye:=E v6 z1
def yf:=L (s v2 v3) (m 2 (k 85))
def qa:=L (m 2 (a (k 85) z1)) (s v4 v6)
def qb:=E v6 (k 256)
def yg:=E (m 4 (a (s v2 v3) v5)) (m 6 (k 256))
def yh:=L v2 (k 213)
def fN:=L (m (-8) (k 256)) v13
def yj:=L v3 (k 277)
def yk:=E (m 4 (a (s v3 v4) v7)) (m 7 (k 256))
def yl:=L (a (k 277) z1) v3
def ym:=L (m 7 (k 256)) (m 4 (a (s v2 v3) v5))
def yn:=L v2 (k 277)
def yp:=L (m 8 (k 256)) (m 4 (a (s v3 v4) v7))
def eV:=E v10 (m 2 (k 256))
def yq:=L (m 4 (a (s v3 v4) v7)) (m 9 (k 256))
def yr:=E (m 4 (a (s v3 v4) v7)) (m 10 (k 256))
def fP:=L (m 11 (k 256)) (m 4 (a (s v3 v4) v7))
def h5:=E v10 (m 3 (k 256))
def ys:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 256))
def qc:=E (m 4 (a (s v3 v4) v7)) (m 16 (k 256))
def yt:=L (m 17 (k 256)) (m 4 (a (s v3 v4) v7))
def yu:=L (m 4 (k 256)) v10
def yv:=L (m 4 (k 256)) v8
@[reducible] def c0:List FQ.C:=[p [fR,jj] [1,1],p [qK,fR] [1,1],p [rf,rg] [1,1]]
@[reducible] def c1:List FQ.C:=[p [qx,fR,jf] [1,1,1],p [t9,fR,jf] [1,1,1],p [tY,tZ,w0] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [f,fp,qQ,B] [2,1,1,3],p [wT,wU] [1,1],p [xH,xJ] [1,1]]
@[reducible] def c3:List FQ.C:=[p [eZ,b,B,tt,je] [3,2,1,1,2],p [tL,tM,jj,tN] [1,1,-1,1],p [wG,wH,wJ] [1,1,1]]
@[reducible] def c4:List FQ.C:=[p [j9,qe,qf,qg,qh] [1,2,2,1,1],p [h9,qu,qv,eZ,je,qw] [1,1,2,1,1,1],p [b4,qM,h9,qN,jq,jr] [1,4,-2,1,1,3],p [b4,h9,rt,jq,ru,rv] [1,1,2,1,3,2],p [bk,tn,tp,tq,tr,ts] [2,2,-1,1,1,4],p [b4,tF,tG,tH] [1,1,1,1],p [y5,y6,y7,y8,y9,ya] [12,-6,1,10,-6,2]]
@[reducible] def c5:List FQ.C:=[p [b4,rQ,rR,rS,rT] [4,4,4,1,4],p [b4,t5,t6,fV,t7,f0,t8] [6,1,6,6,-7,5,11],p [j9,l7,l8,tj,tk,hy,tl] [10,12,-6,1,10,-6,2],p [eZ,b4,e9,d,l7,l9,tm] [5,3,3,3,4,1,6],p [eZ,f,hM,jt,hN,hy] [2,1,1,1,-3,1],p [eA,hM,fU,hN,hy] [1,1,1,-5,1]]
@[reducible] def c6:List FQ.C:=[p [b4,eA,fT,hc,f0,fU] [3,3,1,2,1,2],p [b4,e9,fV,qY,jm,qZ,r0,jp] [10,4,6,2,5,8,2,10],p [b4,e9,d,eb,fT,hc,rl,rm] [3,3,5,6,1,-1,1,9],p [b4,e9,eb,eA,fT,hc,fU,jr] [6,1,2,5,2,3,3,3],p [rz,b4,eb,eA,fT,fU,rA] [1,3,4,3,1,3,3],p [b4,e9,rC,eb,eA,rD,rE,rF] [3,2,3,4,1,1,3,6],p [q,d,j2,l8,lE,wx,wy,wz] [16,16,17,4,8,3,8,12],p [eZ,b4,e9,d,l9,lE,wB,wC] [5,3,3,3,1,2,6,4],p [eZ,e9,yd,la,hM,hN,ye,yf] [3,1,2,-1,1,-5,-1,3]]
@[reducible] def c7:List FQ.C:=[p [q,w,b4,de,qy,fh,ha,jg,qz] [7,3,1,1,6,-3,1,3,5],p [q,w,o,b4,de,dB,fh,ha,qF] [14,6,1,2,2,5,-1,2,-2],p [q,w,o,b4,de,dB,fh,ha,qG] [14,6,1,2,2,5,-1,2,2],p [b4,fV,jl,jm,jn,jg,qL,jp] [12,8,2,3,4,2,4,6],p [f,qU,eA,qV,jn,jt,qW,qX] [3,2,1,1,2,1,2,3],p [q,w,b4,de,eb,r8,r9,ra,rb] [16,8,2,2,4,-2,1,1,6],p [q,w,o,b4,de,jF,dB,fh,jG] [14,6,1,2,2,2,5,-1,1],p [q,w,o,b4,de,jF,dB,fh,jH] [14,6,1,2,2,2,5,-1,1],p [hj,rq,jl,rr,jP,fp,hk,rs] [14,4,12,8,-3,6,6,12],p [q,w,dF,b4,de,eb,dB,e0,jG] [14,6,1,2,2,2,5,-1,1],p [q,w,dF,b4,de,eb,dB,e0,jH] [14,6,1,2,2,2,5,-1,1],p [q,w,dF,b4,de,eb,e0,tg,th] [14,6,6,2,2,12,-6,1,10],p [b4,tu,eA,tv,la,tw,tx] [3,1,3,1,2,2,1],p [b4,e9,fV,hB,hC,ty,jP,tz] [12,8,4,4,12,8,-3,12],p [q,w,dF,b4,de,j2,dB,e0,x8] [14,6,1,2,2,2,5,-1,1],p [q,w,dF,b4,de,j2,dB,e0,x9] [14,6,1,2,2,2,5,-1,1],p [q,w,dF,b4,de,q6,dB,e0,xX] [14,6,1,2,2,2,5,-1,1],p [q,w,dF,b4,de,q6,dB,e0,xY] [14,6,1,2,2,2,5,-1,1],p [hj,hB,hC,qb,yg,hk,fp,yh] [14,4,12,8,-3,6,6,12],p [hj,hB,hC,qb,ym,hk,fp,yn] [14,4,12,8,3,6,6,12]]
@[reducible] def c8:List FQ.C:=[p [q,b4,eY,jc,qq,qr,qs,qt,h7,br] [7,1,1,3,2,1,5,4,2,3],p [q,w,dF,b4,de,lf,lg,dB,e0,w1] [14,6,1,2,2,2,2,5,-1,1],p [q,w,dF,b4,de,lf,lg,dB,e0,w2] [14,6,1,2,2,1,2,5,-1,1],p [q,b4,eY,lT,jc,lU,lV,xd,fl,xe] [14,2,2,12,6,-6,1,6,6,16],p [f0,q,w,b4,eY,lT,xh,lU,lV,xj] [4,8,2,2,2,4,2,-2,1,2]]
@[reducible] def c9:List FQ.C:=[p [f0,q,w,g,b4,eY,w6,hX,hY,hZ,w7] [20,28,12,12,4,4,27,24,-3,12,20],p [f0,q,w,g,b4,eY,hX,hY,hZ,w9,wa] [20,28,12,12,4,4,24,-3,12,27,20],p [f0,q,w,g,b4,eY,hX,hY,hZ,wd,we] [20,28,12,12,4,4,24,-3,12,27,20]]
@[reducible] def c10:List FQ.C:=[p [c,q,b,h,d,d9,bW,bh,b3,j7,bq,ff,dX] [127032864,634762564,947853910,31672526,16564152,7554187,63716921,30208960,698782154,63716921,-413310284,30142542216,6],p [c,f,q,b,y,d,d9,ba,bL,bq,fg,dX] [21172144,137702666,89713570,163254406,5023757036,245757730,11878518,121498519,5522682,-73919874,153538929,1],p [c,q,h,y,d,bW,bh,b3,bq,j8,h6,qd,dX] [21172144,1060490064,163254406,5023757036,2760692,11878518,309107612,125824148,235187738,11878518,473926955,313433241,1],p [c,f,q,b,h,y,d,bW,b3,bq,j8,ex,dX] [21172144,10265537,112636154,154553806,8700600,5023757036,2760692,11878518,115558611,-73919874,11878518,5939908,1],p [c,b4,b,h,y,d,bW,bh,bq,ja,h7,ex,dX] [127032864,790580442,1605361469,164745409,30142542216,16564152,71271108,260719172,-147164518,35635554,355726239,468271942,6],p [c,q,b,h,y,d,bW,bh,bq,ja,fQ,ey,dX] [42344288,995325570,61784945,264723867,10047514072,5521384,550810664,242997038,370562622,275405332,1037904407,527053628,2],p [c,j,q,b4,b,h,y,d,b3,bq,eW,dX] [21172144,47512774,100758934,16204147,152940825,26517728,5023757036,2760692,73985745,-26407100,11878518,1],p [c,o,q,w,b,h,d,W,bW,b3,j7,qj,dX] [21172144,1298,108311823,7552889,160493714,2760692,10050274764,5023757036,11878518,121499817,11878518,36960586,1],p [c,j,q,b4,b,h,d,W,d9,bH,qk,dX] [42344288,242997038,201517868,32408294,305881650,53035456,20100549528,10047514072,23757036,147971490,47578645,2]]
@[reducible] def c11:List FQ.C:=[p [c,o,bk,dY,b4,b,h,d,W,d9,e8,dN,bu] [42344288,32084762,25006689,1400411,56014572,305881650,76641734,20100549528,10047514072,23757036,100,68750190,2],p [j,q,h,d,W,d9,h8,e8,i,ez,dr,b5,ql,bu] [91513215,1228632792,216289862,30150824292,15071271108,35635554,63516432,336989938,276377036,136736678,461726155,-136736678,233862706,3],p [f,b,h,d,W,jb,d9,h8,e8,i,b5,qm,qn,bu] [149047843,158144463,5109943,10400678709,5023757036,116801315,11878518,21172144,254774824,16042381,-116801315,255010415,34611335,1],p [c,o,f,q,b,h,d,bW,b5,eX,qp,bR,ff,bu] [42344288,32084762,8651258,249031940,187609093,138899719,5521384,23757036,23757036,59457163,133378335,47513972,10047514072,2],p [c,j,q,w,g,d,W,d9,e8,ez,b5,eX,jd,bu] [21172144,29906301,193254402,20029058,9715477,10050274764,5023757036,11878518,182685410,81627203,-91342680,41905925,127575885,1],p [c,q,b,h,y,d,bW,b5,bR,fj,jh,qA,qB,bu] [21172144,133167228,91641732,71612674,5023757036,2760692,2483699,2483699,4967348,9394819,16042381,63782792,66104725,1],p [c,j,f,b,y,d,e8,eX,fj,jh,qC,B,bu] [42344288,20950694,286450696,326508812,10047514072,5521384,100,74096373,23757036,53035456,307077858,306566936,2],p [c,o,q,b4,b,h,y,d,bW,b5,bR,qD,ey,bu] [21172144,97996121,5601644,63782792,187315920,39721278,5023757036,2760692,34375095,34375095,68750140,81953740,22496577,1],p [c,o,q,b4,b,h,y,d,bv,e8,b5,eX,eW,bu] [21172144,16042381,71164636,31001296,138143676,56112026,5023757036,2760692,14797149,29594348,-14797149,16390748,26675667,1],p [c,j,q,b4,b,h,y,d,bW,e8,b5,eX,qE,bu] [21172144,250714289,257894305,137703964,164819343,136139027,5023757036,2760692,11878518,242999684,-121499817,96417749,133378335,1],p [j,q,h,d,W,d9,i,ez,dr,b5,eX,jk,fS,bu] [91513215,1228632792,216289862,30150824292,15071271108,35635554,276377036,136736678,461726155,-136736678,233862706,-336989938,-63516432,3],p [c,o,f,b,d,bW,ds,b5,dt,dj,bR,B,ff,bu] [63516432,192548246,4694811,489763218,8282076,35635554,127856951,419206407,8282076,119163834,360113164,459850404,15071271108,3],p [c,o,f,b,d,d9,ds,b5,dj,bR,B,hb,ff,bu] [63516432,188407208,8835849,489763218,8282076,35635554,140280065,460616787,119163834,360113164,459850404,39776592,15071271108,3],p [c,g,b,y,d,d9,ds,b5,dj,bR,B,fk,qH,bu] [254065728,223598614,1959052872,60285084432,33128304,142542216,572901392,1668786355,476655336,1045966542,1839401616,173680793,591729171,12],p [c,f,b,y,d,d9,b5,dj,bR,B,hb,fk,qJ,bu] [84688576,572901392,653017624,20095028144,11042768,47514072,317553205,158885112,635106210,613133872,20950694,296602511,232432987,4],p [c,f,b,y,d,d9,ds,b5,dj,bR,B,hb,dC,bu] [190549296,403321963,1469289654,45213813324,24846228,106906662,420840195,1381850361,357491502,1080339492,1567958420,119329776,188407208,9],p [c,f,b,y,d,bW,b5,dj,bR,B,fl,fm,fk,bu] [190549296,824162158,1469289654,45213813324,24846228,106906662,540169971,357491502,1080339492,1147118225,408417081,232432987,609247403,9],p [c,f,b,y,d,bW,b5,dj,bR,B,fl,fm,dC,bu] [190549296,824162158,1469289654,45213813324,24846228,106906662,540169971,357491502,1080339492,1147118225,408417081,841680390,609247403,9],p [c,o,f,b,y,d,b5,bR,B,fm,fj,fW,qP,bu] [21172144,111199671,48068058,163254406,5023757036,2760692,47578645,95157240,105704823,47578645,11878518,79442556,21060917,1],p [c,f,b,y,d,bW,b5,dj,bR,B,fl,fk,fm,bu] [190549296,824162158,1469289654,45213813324,24846228,106906662,540169971,357491502,1080339492,1147118225,408417081,609247403,232432987,9],p [c,f,b,y,d,bW,ds,b5,dt,dj,bR,B,fX,bu] [63516432,4694811,489763218,15071271108,8282076,35635554,127856951,419206407,8282076,119163834,360113164,459850404,192548246,3],p [c,f,b,y,d,bW,b5,dt,dj,bR,B,dC,qR,bu] [571647888,1069685824,4407868962,135641439972,74538684,320719986,-62850867,841680390,1072474506,3241018476,4844155325,705501689,383570853,27],p [c,b,y,d,bW,i,ds,b5,dj,bR,B,ey,qS,bu] [84688576,653017624,20095028144,11042768,53035456,382704982,318535458,1008641830,356128169,743141628,230428890,5521384,394486114,4],p [c,b,y,d,ds,b5,bR,B,fl,qT,js,fj,fW,bu] [254065728,1959052872,60285084432,33128304,572901392,1192131019,92655870,1839401616,223598614,302974543,1068384507,142542216,953310672,12],p [c,b,y,d,bv,i,b5,dt,dj,bR,B,eW,js,bu] [254065728,1959052872,60285084432,33128304,356672147,480435119,-356672147,439827859,476655336,1045966542,1358966497,499214363,591729171,12],p [c,o,f,b,y,d,e8,B,eW,r1,fW,r2,bu] [21172144,63621026,143225348,163254406,5023757036,2760692,50,153283468,11878518,47578645,79442556,74096373,1],p [c,b,y,d,bW,i,b5,dt,bR,B,fW,r3,jd,bu] [148205008,1142780842,35166299252,19324844,83149626,91047024,83149626,218724892,1041198470,981937252,556097892,658099475,458699427,7],p [c,o,f,b,y,d,bW,b5,dt,dj,bR,B,r4,bu] [105860720,491389678,7824685,816272030,25118785180,13803460,59392590,59392590,141660411,198606390,685426574,766417340,127856951,5],p [c,f,b,y,d,d9,i,b5,z,dj,bR,bs,eB,bu] [63516432,197243057,489763218,15071271108,8282076,35635554,48127143,180056657,280560130,119163834,360113164,-710517259,180056657,3],p [o,f,q,b,h,d,W,d9,ds,b5,z,jk,fS,bu] [69298688,88223091,175247532,370599384,119163834,30150824292,15071271108,35635554,21171545,63514635,39610650,-21173492,-63516432,3],p [o,f,q,b,h,d,W,d9,ds,b5,z,r5,f1,bu] [69298688,88223091,175247532,370599384,119163834,30150824292,15071271108,35635554,21171545,63514635,39610650,-1348,21172144,3],p [o,f,q,b,h,d,W,d9,h8,ds,b5,z,r6,bu] [69298688,88223091,175247532,370599384,119163834,30150824292,15071271108,35635554,42342940,21171545,63514635,39610650,21173492,3]]
@[reducible] def c12:List FQ.C:=[p [g,b,h,y,bS,d,bh,ba,b3,bq,c,r,d3,dE] [15524838,181213108,14584964,120,14586767,32347572,29166328,32349375,15795966,-12713126,2024568,862476,30000000000,6],p [g,o,q,bk,h,y,D,e,bh,bq,c,r,jU,dE] [5174946,94632714,325064000,76049750,65266024,40,9994608137,5391863,125265526,-59376756,674856,287492,175947786,2],p [g,f,b,y,D,bS,d,ba,bq,c,r,rK,g4,dE] [5174946,5266522,65266024,40,10000000000,1,50481896,30632811,5889268,674856,287492,19849086,19850286,2],p [g,w,b,h,y,D,e,bq,c,r,hn,B,hp,dE] [5174946,7967002,58649262,6616762,40,9994608137,5391863,-727494,674856,287492,17400488,26831572,30632812,2],p [g,b,y,D,e,bh,b3,bq,c,r,hn,B,fX,dE] [5174946,65266024,40,9994608137,5391863,14583764,19850286,-13961018,674856,287492,10783726,6981286,3801238,2],p [g,g5,o,q,w,b,y,d,e,ba,b3,he,rP,dE] [10349892,1349712,2400,29172332,29167528,130532048,80,40021567452,20000000000,21567452,39700572,1805653,574984,4],p [g,g5,j,b,y,d,e,jY,bh,bH,bL,hq,rU,dE] [10349892,1349712,10530644,130532048,80,39982234988,20000000000,3802440,50734980,35898132,21567452,574984,2011673,4],p [g,g5,f,b,h,y,d,e,bh,hq,jZ,rV,dF,dE] [5174946,674856,5265322,55054887,10211137,40,19989216274,10000000000,20421074,287492,10211738,1547098,10783125,2],p [g,g5,f,b,y,d,e,bh,f2,hq,jZ,hr,l0,dE] [20699784,2699424,143594932,261064096,160,79956865096,40000000000,122528844,4022745,1149968,2404,79401144,122533644,8],p [g,o,f,dY,b,h,y,d,e,ba,bH,c,r,dQ] [38441840,10442051,95330802,1199,145512958,11244792,18452040,100072673352,50000000000,61427361,38932680,3055040,3075310,10],p [g,q,w,bk,b,h,y,bS,ba,bq,c,r,d3,dV] [242152,8046390,7547248,2568238,16226226,3773974,40,3345637,2139901,526458,421298,311382,10000000000,2],p [g,q,w,bk,h,y,D,bS,e,bq,c,r,jU,dV] [242152,101123944,39999700,18794464,20000200,40,9997860099,5485538,2139901,-15699768,421298,311382,48678678,2],p [g,f,bk,b,y,D,e,bq,c,r,g4,B,hp,dV] [242152,700,4279802,20000200,40,9997860099,2139901,4300432,421298,311382,11321922,18876556,5485538,2],p [g,q,b,y,D,bS,e,bh,b3,bq,c,r,fX,dV] [242152,15088510,20000200,40,9997860099,4279802,2139901,11321222,11321922,-7021490,421298,311382,21437408,2],p [g,f,q,b,y,d,e,ba,b3,bH,bq,c,r,fF] [225234,6869999,1201,15602065,20,10003553246,5000000000,3553246,8731716,601,-5404004,350285,250204,1],p [g,o,f,dY,b,h,y,d,e,ba,bq,c,r,fG] [300611302,2007549351,9755286924,3500,12678635263,2923330339,100,209361695946,100000006000,6438350107,414497287,363242458,248699972,1],p [d,e,et,wM,gQ,b3,b,o,ba,f,g,bk,y,fG] [814059973072,400000024000,-5432177391,994799888,1452969832,35080048068,62407862408,31416840116,14059995072,27327826340,1202445208,70000,400,4],p [lJ,wN,d,e,gQ,b3,b,o,ba,f,g,bk,y,fG] [-5432177391,994799888,814059973072,400000024000,1452969832,35080048068,62407862408,31416840116,14059995072,27327826340,1202445208,70000,400,4],p [lK,wP,d,e,gQ,b3,b,o,ba,f,g,bk,y,fG] [5432177391,994799888,814059973072,400000024000,1452969832,35080048068,62407862408,31416840116,14059995072,27327826340,1202445208,70000,400,4],p [e,d,wQ,gQ,bH,b,f,bh,bL,gL,l,g,y,fG] [200000012000,398168385024,1934225615,726484916,17540024034,31203931204,15495482146,8861601512,7030032536,497399944,5198393560,601222604,200,2],p [g,f,q,b,h,y,d,e,ba,b3,bq,c,r,fK] [230528927,6881561331,35000,15601957602,8000,16012,203564641014,100000006000,3564621014,8720391271,-5381474481,350090408,248820053,1],p [g,gY,f,q,bk,b,y,d,e,ba,b3,j6,xD,fK] [922115708,1400361632,27526213324,12000,64000,62407862408,64048,814258372056,400000024000,14258388056,34881661084,-5381490481,995280212,4],p [lY,xE,d,e,gY,b3,b,ba,f,g,y,bk,q,fK] [-5381490481,995280212,814258372056,400000024000,1400361632,34881661084,62407862408,14258388056,27526213324,922115708,64048,64000,12000,4],p [lZ,xF,d,e,gY,b3,b,ba,f,g,y,q,bk,fK] [5381490481,995280212,814258372056,400000024000,1400361632,34881661084,62407862408,14258388056,27526213324,922115708,64048,12000,64000,4],p [g,gY,f,b,h,y,d,e,bh,bH,bL,xG,gL,fK] [461057854,700180816,31203905204,26048109947,5155821257,32024,392870797972,200000012000,24570024570,1973366771,12285047285,1958848584,497640106,2]]
@[reducible] def c13:List FQ.C:=[p [g,f,b,y,D,bq,c,r,hm,bs,jV,br,fr,eC,dE] [2587473,2633261,32633012,20,5000000000,-16905652,337428,143746,9925143,30632811,9925143,5391863,15316406,25242149,1],p [g,w,b,y,D,e,rN,bh,b3,bq,c,r,jW,jX,dE] [20699784,29167524,261064096,160,39988904477,11095523,6981286,36148818,86382430,9481878,2699424,1149968,65325950,29172332,8],p [dG,j,w,b,h,c,d,e,l,eD,dl,f2,hs,rW,bf] [1349712,20139816,50734980,117298524,13233524,80,39997294716,20000000000,18862168,10349892,57303712,10711917,574984,34800976,4],p [dG,w,b,h,c,d,e,l,eD,i,bK,jy,l2,l3,bf] [1349712,13571084,117298524,13233524,80,40032095692,20000000000,53663144,10349892,2362920,12298240,22502736,363747,574984,4],p [g,w,b,h,c,d,e,l,i,A,dP,ec,hu,t4,bf] [2587473,318211,29324631,3308381,20,10008023923,5000000000,13415786,3665290,-363747,5662033,337428,143746,8700244,1],p [g,bk,b,c,bS,d,e,A,be,dP,hv,hw,B,g4,bf] [7762419,3703988,97899036,60,15104862,29983824411,15000000000,934119,2633261,16986099,1012284,431238,81365389,21875646,3],p [g,j,q,w,b,h,c,d,e,A,dP,hv,hw,fQ,bf] [2587473,5034954,12684946,12683745,24974509,7658503,20,9994608137,5000000000,8336497,5662033,337428,143746,13050366,1],p [g,w,b,h,c,D,i,A,dP,hv,hw,bs,br,ex,bf] [2587473,318211,29324631,3308381,20,5000000000,3665290,-363747,5662033,337428,143746,13415786,5391863,8700244,1],p [g,dG,w,b,h,c,d,e,l,i,dP,g3,l6,jR,bf] [10349892,1349712,1272844,117298524,13233524,80,40032095692,20000000000,53663144,14661160,22648132,-363747,574984,34800976,4],p [g,o,f,dY,b,h,d,e,bZ,ba,bH,c,hF,g7,dQ] [38441840,10442051,95330802,1199,145512958,11244792,100072673352,50000000000,180,61427361,38932680,3055040,18452040,3075310,10],p [g,d4,o,f,bk,b,y,d,e,bZ,ba,b3,g8,eE,dQ] [7688368,611008,14372863,16817202,1199,31351550,3690408,20010033876,10000000000,97,10035075,14534850,-3071353,615062,2],p [g,d4,o,f,bk,b,d,e,bZ,ba,b3,g8,hF,g7,dQ] [7688368,611008,14372863,16817202,1199,31351550,20010033876,10000000000,2460381,10035075,14534850,-3071353,3690408,615062,2],p [g,d4,o,f,b,y,d,e,bZ,ba,b3,dN,tE,g7,dQ] [7688368,611008,14372863,16817202,31351550,3690408,20010036274,10000000000,1841326,10036274,14533651,1199,3071353,615062,2],p [g,d4,f,b,h,y,d,e,bZ,fy,eE,dF,tJ,B,dQ] [7688368,611008,16977990,24164519,7187031,3690408,19989963726,10000000000,172,3071428,615062,7026243,10197062,20391726,2],p [g,d4,f,b,y,D,bZ,fy,eE,dF,bs,tK,br,fr,dQ] [3844184,305504,15676026,15675775,1845204,5000000000,86,1535714,307531,11160918,24569925,6142781,5018137,5098531,1],p [g,d4,j,f,b,y,d,e,bZ,fy,eE,hr,l0,B,dQ] [3844184,305504,5098531,15676026,15675775,1845204,9994981863,5000000000,86,1535714,307531,7267425,12285562,12284363,1],p [g,d4,o,f,b,y,d,e,l,bZ,fy,eE,hr,tP,dQ] [3844184,305504,7187031,15676026,15675775,1845204,10019551788,5000000000,24569925,86,1535714,307531,7267425,12285562,1],p [g,d4,f,b,d,e,l,bZ,bh,bH,bL,fy,hF,g7,dQ] [3844184,305504,8488995,15675775,9999918407,5000000000,4936544,1230228,5098531,7267425,5018137,1535714,1845204,307531,1],p [g,d4,f,b,y,d,e,l,bZ,bh,bH,bL,tQ,tR,dQ] [3844184,305504,8488995,15675775,1845204,9999918407,5000000000,4936544,920738,5098531,7267425,5018137,1535714,307531,1],p [g,f,q,b,y,d,e,ba,b3,bH,bq,c,r,N,ef] [594662,5595646,1201,15602065,681746,10002278893,5000000000,2278893,10006069,601,-6043088,123867,247734,297179,1],p [g,f,q,b,y,d,e,ba,b3,bH,bq,c,r,N,en] [594707,5595596,1199,15602065,742901,10002278842,5000000000,2278842,10006120,600,-6043098,123862,247752,297170,1],p [g,f,q,b,h,y,d,e,ba,b3,bq,c,r,N,ep] [6524630,64618479,2402,125552425,601,7484560,20025012602,10000000000,25012001,109828193,-66331924,1359278,2718554,3262266,2],p [g,f,q,b,h,y,d,e,ba,b3,bq,c,r,N,er] [150000050,32309249,1199,62776213,300,387933,10012506309,5000000000,12506009,54914088,-33165965,679645,1359275,1631132,1],p [g,f,b,y,D,bq,c,r,hm,bs,jV,br,fr,eC,dV] [121076,350,10000100,20,5000000000,-9171706,210649,155691,5660961,9438278,5660961,2139901,2742769,13461823,1],p [g,q,w,b,h,y,D,e,bh,bq,c,r,jW,jX,dV] [242152,3766588,2061710,16226226,3773974,40,9997860099,2139901,5485538,16634010,421298,311382,16107552,8053776,2],p [g,d4,q,w,bk,b,y,d,e,bZ,b3,dN,g8,eE,dV] [484304,842596,6831484,22642444,8559604,40000400,80,39991440396,20000000000,177093,10971076,11672768,-3510745,622764,4],p [g,d4,q,w,b,y,d,e,bZ,bh,ba,dN,lp,lq,dV] [484304,842596,2008540,20230972,40000400,80,40008559604,20000000000,1196782,2411472,8559604,22643844,-3510745,622764,4],p [g,d4,q,w,b,y,d,e,bZ,bh,ba,dN,lr,ls,dV] [484304,842596,2008540,20230972,40000400,80,40008559604,20000000000,2216471,2411472,8559604,22643844,3510745,622764,4],p [g,d4,q,w,b,h,y,d,e,bZ,bh,bL,lu,gL,dV] [484304,842596,23640728,20230972,32452452,7547948,80,39991440396,20000000000,1579229,10971076,16107552,2421825,622764,4],p [g,d4,o,f,bk,b,y,d,e,bZ,ba,b3,g8,eE,fF] [900936,1401140,2,27479996,2402,62408260,80,40014208180,20000000000,201,14210582,34929268,-5404605,1000816,4],p [d,e,bZ,b3,b,ba,f,lp,lq,d4,g,dN,y,o,fF] [40014212984,20000000000,1401542,34926866,62408260,14212984,27479996,-5404605,1000816,1401140,900936,2402,80,2,4],p [d,e,bZ,b3,b,ba,f,lr,ls,d4,g,dN,y,o,fF] [40014212984,20000000000,2802883,34926866,62408260,14212984,27479996,5404605,1000816,1401140,900936,2402,80,2,4]]
@[reducible] def c14:List FQ.C:=[p [g,d4,f,b,h,y,d,e,bZ,bh,bH,bL,lu,gL,fF] [450468,700570,31203430,26024459,5179671,40,19992893508,10000000000,1238685,24569924,1925621,12286163,1939255,500408,2],p [bV,lL,d,e,bp,dS,f,b,i,l,bN,dw,h,c,U] [4346250178,248699972,207356260169,100000006000,363242458,300611302,15601957602,15248530640,12285017285,10871264437,3868451230,7709707131,353434962,100,1],p [bV,e7,e,d,bp,dS,f,et,bN,b,i,h,l,c,U] [37944219728,994799888,400000024000,788306602644,1452969832,1202445208,62407830408,414497287,25753414428,50714513052,49140069140,11693349356,2366619716,400,4],p [wS,bY,e7,e,d,bp,f,et,i,b,h,o,g,c,U] [25753414428,14765054336,994799888,400000024000,785939982928,1452969832,90527864552,414497287,51506688856,50714513052,11693349356,23386794712,1202445208,400,4],p [lP,bV,e,d,wV,gT,dS,f,i,b,h,bK,r,c,U] [994799888,9824185584,400000024000,785939982928,2569902377,2366619716,1202445208,90527864552,51506688856,50714513052,11693349356,23386794712,1452969832,400,4],p [lK,lP,d,e,bp,dS,f,gT,b,i,l,bX,bK,c,U] [8416577055,994799888,834582544124,400000024000,1452969832,1202445208,112045399492,497455944,62407862408,49637525084,48642561196,35080048068,13562609128,400,4],p [wW,d,e,ev,bp,dS,f,gT,b,i,l,bX,bK,c,U] [5432177391,834582544124,400000024000,994799888,1452969832,1202445208,112045399492,497455944,62407862408,49637525084,48642561196,35080048068,13562609128,400,4],p [eS,e7,d,e,bp,dS,f,gT,b,i,l,bX,bK,c,U] [5432177391,994799888,834582544124,400000024000,1452969832,1202445208,112045399492,497455944,62407862408,49637525084,48642561196,35080048068,13562609128,400,4],p [bY,j5,e,d,x3,bM,b,o,h,f,A,g,bk,c,U] [3691263584,248699972,100000006000,196484995732,363242458,6438336107,12678628263,12285017285,2923337339,9755293924,414497287,300611302,17500,100,1],p [xn,fH,lW,bY,e,d,h,bp,q,i,b,g,fJ,c,U] [264483734508,-21211316635,139668073692,29530108672,800000048000,1571879965856,111547943548,2905939664,347911739912,98280138280,13267781268,2404890416,1989599776,800,8],p [bA,j,f,dw,b,h,c,d,e,l,dW,dq,q0,bN,b2] [350090408,4200996703,3316940317,7661162809,15248881448,353084154,16012,219593083940,100000006000,23157684954,230528927,4426187153,248820053,3917697168,1],p [bA,j,f,b,h,c,d,e,l,dW,dq,j6,gZ,bN,b2] [4201084896,50411960436,39803283804,152341926140,34881661084,192144,2512538402336,1200000072000,155313614504,2766347124,114403548308,1296359099,2985840636,77657017252,12],p [j,f,b,h,c,d,e,l,dW,bK,h0,xK,q1,r,b2] [13665429380,117460301056,152341926140,34881661084,192144,2512538402336,1200000072000,155313614504,2766347124,40910486196,36746531056,7661162809,2985840636,4201084896,12],p [bA,j,f,b,c,d,e,l,dW,bK,h0,bX,q1,lZ,b2] [1400361632,16182363488,62407874408,62407862408,64048,884021682224,400000024000,98280086280,922115708,13636828732,621623324,34881661084,995280212,8367331117,4],p [bA,j,f,b,c,d,e,l,dW,bK,h0,bX,xL,fe,b2] [1400361632,16182363488,62407874408,62407862408,64048,884021682224,400000024000,98280086280,922115708,13636828732,621623324,34881661084,5381490481,995280212,4],p [bA,j,f,b,c,d,e,l,dW,bK,h0,bX,fL,gZ,b2] [1400361632,16182363488,62407874408,62407862408,64048,884021682224,400000024000,98280086280,922115708,13636828732,621623324,34881661084,5381490481,995280212,4],p [g,f,bk,dY,b,c,d,e,g9,A,d8,q4,h2,B,b2] [1383173562,16083339768,4902113137,8720415271,93611793612,96072,1203818374134,600000036000,25205980218,2592718198,21838416660,2100542448,1492920318,147420129420,6],p [g,f,b,h,c,D,i,A,d8,q4,h2,bs,br,ex,b2] [691586781,36176339468,38085481535,8720415271,48036,300000018000,6811264204,1296359099,10919208330,1050271224,746460159,32017139422,10693839042,19414254313,3],p [g,bA,f,b,h,c,d,e,l,i,d8,q7,q8,y1,b2] [2766347124,4201084896,144705357872,152341926140,34881661084,192144,2485293345520,1200000072000,128068557688,27245056816,43676833320,1296359099,2985840636,77657017252,12],p [g,bA,o,f,b,h,c,d,e,d8,h3,h4,B,y4,b2] [2766347124,4201084896,27245056816,117460301056,152341926140,34881661084,192144,2357224787832,1200000072000,43676833320,1296359099,2985840636,155313614504,77657017252,12],p [g,bA,j,f,b,h,c,d,e,d8,h3,h4,q9,B,b2] [2766347124,4201084896,50411960436,117460301056,152341926140,34881661084,192144,2357224787832,1200000072000,43676833320,1296359099,2985840636,77657017252,155313614504,12],p [g,j,f,w,b,c,l,z,bx,d8,fM,r,fe,d3,b2] [2766347124,29788751408,122295699916,39717059944,187223587224,192144,42775356168,53086960682,10311604514,84923251376,-16144471443,4201084896,2985840636,1200000072000,12],p [g,bA,j,f,w,b,c,l,z,bx,d8,fL,fN,d3,b2] [2766347124,4201084896,29788751408,122295699916,39717059944,187223587224,192144,42775356168,53086960682,10311604514,84923251376,16144471443,2985840636,1200000072000,12],p [g,bA,j,f,b,c,d,e,l,z,bx,d8,gZ,yp,b2] [2766347124,4201084896,29788751408,82578639972,187223587224,192144,2439717203944,1200000072000,82492416112,53086960682,10311604514,84923251376,2985840636,16144471443,12],p [bA,j,f,w,b,c,l,z,bx,eV,bd,dA,fP,d3,b2] [4201084896,29788751408,122295699916,39717059944,187223587224,192144,42775356168,53086960682,10311604514,82156904252,-2766347124,2985840636,16144471443,1200000072000,12],p [bA,j,f,b,c,d,e,l,z,bx,h5,dv,dA,yt,b2] [4201084896,29788751408,82578639972,187223587224,192144,2439717203944,1200000072000,82492416112,53086960682,10311604514,83079019960,922115708,2985840636,16144471443,12]]
@[reducible] def c15:List FQ.C:=[p [c,dY,b,h,r,d1,bS,d,W,b3,bq,N,b6,B,fq] [6855065,6161598,189694005,4540730,100,31022550,16024288,49870587840,24937954900,36106267,4827837,3726385,380825,100284836,5],p [c,f,b,r,y,bv,bH,N,b6,bs,eB,br,fr,eC,fg,fq] [1371013,23060480,38846947,20,4987590980,6204510,5780003,745277,76165,26572052,6204510,1064392,10426111,25033018,11559606,1],p [c,hd,o,bk,b,r,fY,d1,d,W,bv,b3,he,ju,B,fq] [5484052,2981108,27653992,4257568,155387788,80,3632584,21185456,39896470272,19950363920,3632584,69358436,3038063,304660,13811360,4],p [c,hd,f,b,r,y,bv,he,ju,bs,eB,br,fr,eC,fg,fq] [5484052,2981108,115361932,155387788,80,19950363920,24818040,3038063,304660,152528232,24818040,4257568,41704444,123252084,69358436,4],p [c,hd,f,b,h,r,d1,d,W,bh,bH,bL,f2,r7,fq] [2742026,1490554,16907146,70720623,6973271,40,12409020,19948235136,9975181960,20852222,13759405,9102055,4636369,152330,2],p [g,b,y,D,e,rL,bh,b3,bq,c,r,hm,hn,B,rM,dE] [5174946,65266024,40,9994608137,5391863,1900619,12683145,17949667,-15861637,674856,287492,1900619,14584964,12683143,1900619,2],p [dG,j,q,w,b,h,c,d,e,b1,eD,dl,hs,bN,l1,bf] [1687140,25174770,3176574,43353012,139934584,23230476,100,50033237824,25000000000,20065713,12937365,44875356,718730,10058365,20065713,5],p [dG,j,w,b6,b,h,c,d,e,b1,eD,dl,f2,hs,l1,bf] [6748560,100699080,149271972,44893064,551691644,100968596,400,200070692332,100000000000,59509864,51749460,147314656,10058365,2874920,104402928,20],p [g,j,w,b,h,c,d,e,l,dl,A,r,rY,l4,dJ,bf] [2587473,5034954,12683745,29324631,3308381,20,9999323679,5000000000,4715542,11738455,-363747,337428,4350122,143746,4350122,1],p [g,j,w,b,h,c,d,e,l,dl,A,t0,ec,ht,dJ,bf] [2587473,5034954,12683745,29324631,3308381,20,9999323679,5000000000,4715542,11738455,-363747,4350122,337428,143746,4350122,1],p [g,j,w,b,c,d,e,dl,A,t2,ec,hu,dJ,t3,jC,bf] [2587473,32909163,30632811,32633012,20,9994608137,5000000000,60870111,2944634,16633036,337428,143746,16633036,27874209,9925143,1],p [j,w,b,h,c,d,e,l,eD,A,tc,hx,f7,dJ,td,bf] [5034954,12683745,29324631,3308381,20,9999323679,5000000000,4715542,2587473,-363747,337428,1150072,143746,4350122,3293964,1],p [j,w,b,h,c,bS,d,e,A,bM,hx,f7,dZ,fv,bd,bf] [3042603,3983501,29324631,3308381,20,1992351,9994608137,5000000000,-363747,6707893,1150072,143746,337428,718730,-2587473,1],p [bk,b,c,bS,d,e,A,be,f7,dZ,fv,g6,dv,B,g4,bf] [3703988,97899036,60,15104862,29983824411,15000000000,934119,2633261,431238,1012284,2156190,-862743,2587473,81365389,21875646,3],p [j,q,w,b,h,c,d,e,A,f7,dZ,fv,g6,dv,fQ,bf] [5034954,12684946,12683745,24974509,7658503,20,9994608137,5000000000,8336497,143746,337428,718730,-287581,862491,13050366,1],p [w,b,h,c,D,i,A,f7,dZ,fv,g6,dv,bs,br,ex,bf] [318211,29324631,3308381,20,5000000000,3665290,-363747,143746,337428,718730,-287581,862491,13415786,5391863,8700244,1],p [j,w,b,h,c,bS,d,e,eD,A,bM,f7,dZ,fv,l5,bf] [3042603,3983501,29324631,3308381,20,1992351,9994608137,5000000000,1437401,-363747,6707893,143746,337428,718730,1150072,1],p [g,q,w,h,c,d,e,dl,i,da,dr,J,jJ,r,te,bf] [31049676,1037787000,355714104,87397144,240,119935297644,60000000000,236254604,91680052,152099500,447288716,-152099500,98806795,4049136,1724952,12],p [g,dG,w,b,c,d,e,l,b1,dl,i,da,J,jK,tf,bf] [51749460,6748560,149002456,450723048,400,199958541268,100000000000,56075532,3434332,95565196,269516,100968596,-104402928,15581753,2874920,20],p [g,w,b,c,d,e,l,b1,dl,i,da,J,jL,r,ht,bf] [51749460,149002456,450723048,400,199958541268,100000000000,56075532,3434332,95565196,269516,100968596,-104402928,15581753,6748560,2874920,20],p [g,dG,j,w,b,c,d,e,dl,da,J,g3,l6,B,jQ,bf] [5174946,674856,144765,14583764,45415738,40,19989216274,10000000000,8526220,9925143,-9925143,1472317,287492,6981286,858583,2],p [g,j,w,b,c,b1,bw,J,z,dP,du,r,fw,B,d3,bf] [31049676,20718876,109070036,391596144,240,21567452,39700572,97534264,21567452,104210636,-20941527,4049136,1724952,150686436,60000000000,12],p [g,j,b,c,D,e,J,dP,du,r,fw,B,hz,hA,jN,bf] [10349892,24190536,130532048,80,19989216274,10783726,19850286,62348704,-6980509,1349712,574984,117264722,14583764,5266522,41417738,4],p [g,j,f,b6,c,D,e,bw,J,dP,du,r,fw,B,fp,bf] [31049676,9935150,271742382,32351178,240,59967648822,32351178,50484298,119101716,104210636,-20941527,4049136,1724952,367593732,391596144,12],p [g,j,w,b,c,D,J,z,dP,du,r,fw,bs,e1,br,bf] [31049676,60419448,69369464,391596144,240,60000000000,18133120,100968596,104210636,-20941527,4049136,1724952,-105650116,18133120,64702356,12],p [g,dG,j,w,b,c,d,e,bw,J,z,bx,dP,jS,tB,bf] [31049676,4049136,42286328,87502584,391596144,240,119935297644,60000000000,7492258,22476774,70022787,5320431,104210636,20941527,1724952,12],p [g,dG,j,w,b,c,d,e,bw,J,z,bx,dP,l3,jT,bf] [31049676,4049136,42286328,87502584,391596144,240,119935297644,60000000000,7492258,22476774,70022787,5320431,104210636,1724952,20941527,12],p [dG,j,w,b,h,c,d,e,bw,da,J,z,tC,bd,hE,bf] [14171976,71556746,295618182,1088045988,10640862,840,419773541754,210000000000,3961495,135949827,-124065342,101149281,-134845144,-108673866,6037332,42],p [dG,j,w,b,h,c,d,e,bw,da,J,z,g6,dv,hE,bf] [14171976,71556746,295618182,1088045988,10640862,840,419773541754,210000000000,3961495,135949827,-124065342,101149281,-98620522,36224622,6037332,42],p [dG,j,w,b,h,c,d,e,bw,da,J,z,tD,l5,hE,bf] [14171976,71556746,295618182,1088045988,10640862,840,419773541754,210000000000,3961495,135949827,-124065342,101149281,26171278,108673866,6037332,42],p [g,K,j,f,dw,b,h,c,d,e,l,x,b7,lb,bN,bl] [3844184,305504,5098481,3390464,3893268,14551056,1124719,1845204,10015052912,5000000000,20071049,4300097,6450787,307531,6142856,1],p [g,K,j,f,b,h,c,d,e,l,x,b7,l2,d5,bN,bl] [3844184,305504,5098481,3390464,13253300,2422475,1845204,10009861888,5000000000,14880025,6895609,9046299,324439,307531,7440612,1]]
@[reducible] def c16:List FQ.C:=[p [f,b,h,c,d,e,l,bD,x,i,bK,e3,hG,r,d5,bl] [11182466,13253300,2422475,1845204,10009510498,5000000000,14528635,3844184,409379,351390,1990741,5449871,-324439,305504,307531,1],p [K,j,f,b,c,d,e,l,bD,x,bK,e3,bX,lc,d5,bl] [611008,4142170,31352052,31351550,3690408,20039103576,10000000000,49139850,7688368,3279103,3981482,6054792,14534850,3071353,615062,2],p [g,f,bk,dY,b,c,d,e,g9,x,A,bB,eL,ld,B,bl] [7688368,6620240,2261787,2422475,31351550,3690408,20000160688,10000000000,10196962,112,-2595512,11669850,611008,615062,49139850,2],p [g,f,b,h,c,D,x,i,A,bB,eL,ld,bs,br,ex,bl] [3844184,13173207,13253300,2422475,1845204,5000000000,56,2342131,-1297756,5834925,305504,307531,12537894,5018137,7440612,1],p [g,K,j,f,b,c,d,e,l,x,z,bx,bB,e5,d5,bl] [23065104,1833024,26092310,50451606,94054650,11071224,59987878288,30000000000,17987110,7587571,32358110,2249288,44006702,9214059,1845186,6],p [g,K,j,f,b,c,d,e,l,x,z,bx,bB,d5,hP,bl] [23065104,1833024,26092310,50451606,94054650,11071224,59987878288,30000000000,17987110,16801630,32358110,2249288,44006702,1845186,9214059,6],p [g,f,q,b,d,e,x,ba,b3,bH,bq,c,r,b7,d0,ef] [594662,5595646,1201,15602065,10002278893,5000000000,681746,2278893,10006069,601,-6043088,123867,247734,681746,297179,1],p [g,bE,bT,o,f,bk,b,y,d,e,x,ba,b3,bQ,bJ,ef] [2378648,495468,990936,2,22382584,2402,62408260,2726984,40009110768,20000000000,201,9113170,40026680,-6043689,1188716,4],p [d,e,x,b3,b,bQ,f,ba,b7,g,bT,d0,bE,bk,o,ef] [40009110768,20000000000,6293333,40026680,62408260,-6043689,22382584,9113170,2726984,2378648,990936,1188716,495468,2402,2,4],p [d,e,x,b3,b,fa,f,ba,d5,y,g,bT,bE,dN,o,ef] [40009115572,20000000000,2477742,40024278,62408260,6043689,22382584,9115572,1188716,2726984,2378648,990936,495468,2402,2,4],p [g,bE,j,f,b,h,y,d,e,x,bh,bL,eg,K,f9,ef] [3567972,743202,6343582,87266708,73599050,20013340,4090476,59986326642,30000000000,3567057,67366190,33686698,9362811,1486404,1783074,6],p [g,bE,bT,j,f,b,d,e,x,bh,bH,bL,eg,b7,d0,ef] [1189324,247734,495468,15456754,15746676,31204130,19995442214,10000000000,3245759,9113170,20013340,4557786,3120937,1363492,594358,2],p [g,bE,bT,f,dw,b,y,d,e,x,bh,bH,bL,gg,gh,ef] [1189324,247734,495468,31203430,7728377,31204130,1363492,19995442214,10000000000,248340,24569924,12284963,4557786,2526579,594358,2],p [g,f,q,b,d,e,x,ba,b3,bH,bq,c,r,b7,d0,en] [594707,5595596,1199,15602065,10002278842,5000000000,742901,2278842,10006120,600,-6043098,123862,247752,742901,297170,1],p [g,bE,bT,o,f,bk,b,y,d,e,x,ba,b3,bQ,bJ,en] [1189414,247724,495504,1,11191192,1199,31204130,1485802,20004555286,10000000000,97,4556485,20013440,-3021849,594340,2],p [d,e,x,b3,b,bQ,f,ba,b7,g,bT,d0,bE,bk,o,en] [20004555286,10000000000,3268919,20013440,31204130,-3021849,11191192,4556485,1485802,1189414,495504,594340,247724,1199,1,2],p [d,e,x,b3,b,fa,f,ba,d5,y,g,bT,bE,dN,o,en] [20004557684,10000000000,1238926,20012241,31204130,3021849,11191192,4557684,594340,1485802,1189414,495504,247724,1199,1,2],p [g,bE,j,f,b,h,y,d,e,x,bh,bL,eg,K,f9,en] [1784121,371586,3171991,43633157,36799475,10006720,2228703,29993163474,15000000000,1783536,33682895,16843246,4681398,743256,891510,3],p [g,bE,bT,j,f,b,d,e,x,bh,bH,bL,eg,b7,d0,en] [594707,123862,247752,7728477,7873239,15602065,9997721158,5000000000,1684001,4556485,10006720,2278842,1560466,742901,297170,1],p [g,bE,bT,f,dw,b,y,d,e,x,bh,bH,bL,gg,gh,en] [1189414,247724,495504,31203432,7728477,31204130,1485802,19995442316,10000000000,248412,24569924,12284963,4557684,2526592,594340,2],p [g,f,q,b,h,d,e,x,ba,b3,bq,c,r,b7,d0,ep] [6524630,64618479,2402,125552425,601,20025012602,10000000000,7484560,25012001,109828193,-66331924,1359278,2718554,7484560,3262266,2],p [g,bE,bT,o,f,q,b,y,d,e,x,ba,b3,bQ,bJ,ep] [13049260,2718556,5437108,2404,129235756,4804,251106052,14969120,40050022800,20000000000,195,50022800,219659992,-33166563,6524532,4],p [g,bE,bT,o,f,q,b,d,e,x,ba,b3,bQ,b7,d0,ep] [13049260,2718556,5437108,2404,129235756,4804,251106052,40050022800,20000000000,34542911,50022800,219659992,-33166563,14969120,6524532,4],p [d,e,x,b3,b,fa,f,ba,d5,y,g,bT,bE,dN,o,ep] [40050022800,20000000000,13593162,219657590,251106052,33166563,129235756,50022800,6524532,14969120,13049260,5437108,2718556,2402,2,4],p [g,bE,j,f,b,h,y,d,e,x,bh,bL,eg,K,f9,ep] [39147780,8155668,69598792,977081240,533658164,219659992,44907360,119849931600,60000000000,39148221,739442372,369728392,102762405,16311324,19573596,12],p [g,bE,bT,j,f,b,d,e,x,bh,bH,bL,eg,b7,d0,ep] [13049260,2718556,5437108,169639592,179253752,251106052,39949977200,20000000000,35630483,100040796,219659992,50022800,34254135,14969120,6524532,4],p [g,bE,bT,f,dw,b,y,d,e,x,bh,bH,bL,gg,gh,ep] [13049260,2718556,5437108,348893344,84819796,251106052,14969120,39949977200,20000000000,2719242,269680388,134840196,50022800,27729603,6524532,4],p [g,f,q,b,h,d,e,x,ba,b3,bq,c,r,b7,d0,er] [150000050,32309249,1199,62776213,300,10012506309,5000000000,387933,12506009,54914088,-33165965,679645,1359275,387933,1631132,1],p [g,bE,bT,o,f,q,b,y,d,e,x,ba,b3,bQ,bJ,er] [600000200,2718580,5437100,2400,129235796,4796,251106052,1551732,40050022836,20000000000,201,50022836,219659952,-33166565,6524528,4],p [g,bE,bT,o,f,q,b,d,e,x,ba,b3,bQ,b7,d0,er] [600000200,2718580,5437100,2400,129235796,4796,251106052,40050022836,20000000000,21125517,50022836,219659952,-33166565,1551732,6524528,4],p [d,e,x,g,b3,b,fa,f,ba,d5,bT,bE,y,dN,o,er] [40050022836,20000000000,13593182,600000200,219657554,251106052,33166565,129235796,50022836,6524528,5437100,2718580,1551732,2398,2,4],p [g,bE,j,f,b,h,y,d,e,x,bh,bL,eg,K,f9,er] [150000050,679645,5799886,81423451,44471517,18304996,387933,9987494291,5000000000,3262349,61620211,30810705,8563533,1359275,1631132,1]]
@[reducible] def c17:List FQ.C:=[p [g,bE,bT,j,f,b,h,d,e,x,bh,bL,eg,b7,d0,er] [150000050,679645,1359275,5799886,81423451,44471517,18304996,9987494291,5000000000,5553271,61620211,30810705,8563533,387933,1631132,1],p [g,bE,bT,f,dw,b,y,d,e,x,bh,bH,bL,gg,gh,er] [150000050,679645,1359275,87223337,21204939,62776513,387933,9987494291,5000000000,679815,67420097,33710049,12505709,6932401,1631132,1],p [g,K,j,w,dw,b,h,c,d,e,l,x,b7,gM,bN,V] [121076,210649,2742719,7800512,4815189,9718176,281924,20,9998370169,5000000000,510070,525660,2604601,155691,2421825,1],p [g,K,j,q,w,b,h,c,d,e,x,b7,bQ,d7,bN,V] [484304,842596,10970876,23640728,31202048,32452452,7547948,80,39991440396,20000000000,14679915,23258908,263229,622764,16107552,4],p [g,K,q,w,b,h,c,d,e,i,bQ,d7,w8,gN,bB,V] [484304,842596,7533176,9957820,32452452,7547948,80,39991440396,20000000000,5136676,4290117,622764,16107552,21562077,8956196,4],p [K,j,w,b,c,d,e,bD,x,f3,bK,e3,bX,fa,j0,V] [5898172,673124,113253736,242248288,560,279940082772,140000000000,3390128,1241982,37754512,59303244,38368496,7488860,18776003,4359348,28],p [K,j,f,b,c,d,e,l,bD,x,bK,e3,bX,lv,dT,V] [842596,10883164,1400,40000400,80,40029193508,20000000000,37753112,484304,13823481,8471892,87712,22643844,3510745,622764,4],p [K,j,f,b,c,d,e,l,bD,x,bK,e3,bX,e5,d7,V] [842596,10883164,1400,40000400,80,40029193508,20000000000,37753112,484304,15862859,8471892,87712,22643844,3510745,622764,4],p [g,bk,b,c,d,e,jY,x,i,be,bB,eL,eR,B,hp,V] [363228,8569919,30000300,60,30004112532,15000000000,10532235,14298,16981833,2150216,6717147,631947,467073,2732137,25209990,3],p [g,b,h,c,bS,d,e,x,A,bB,eL,eR,h7,B,fX,V] [121076,9999925,175,20,7800512,9997860099,5000000000,4766,-3510395,2239049,210649,155691,5660436,9437578,5057793,1],p [g,j,w,b,h,c,D,x,be,bB,eL,eR,bs,br,eC,V] [242152,5485438,7810477,16489455,3510745,40,10000000000,9532,263229,4478098,421298,311382,-4029817,4279802,8053776,2],p [g,j,q,w,b,h,c,d,e,x,A,bB,eL,eR,fQ,V] [121076,2742719,13963958,7800512,6099669,3900431,20,9997860099,5000000000,4766,4290117,2239049,210649,155691,6040332,1],p [g,K,q,w,b,h,c,d,e,x,b7,i,fE,d0,wv,V] [484304,842596,7533176,9957820,32452452,7547948,80,39991440396,20000000000,4992615,7151356,5136676,263229,622764,16107552,4],p [g,K,f,dw,b,h,c,d,e,l,x,b7,i,gM,bN,bc] [225234,350285,7195014,7756525,15276801,325264,20,10015837362,5000000000,19390608,751360,4104093,3878261,250204,3878510,1],p [g,K,f,b,h,c,d,e,l,x,b7,i,bQ,d7,bN,bc] [2702808,4203420,86340168,152295512,34929268,240,120065943944,60000000000,108582896,69817701,111301316,46539132,1250819,3002448,77568220,12],p [f,b,h,c,d,e,l,bD,x,i,bK,e3,fa,j0,r,bc] [200344292,152295512,34929268,240,120029508040,60000000000,72146992,2702808,4209426,82975036,41132316,36435904,7756525,3002448,4203420,12],p [K,f,b,c,d,e,l,bD,x,i,bK,e3,bX,j0,lc,bc] [1401140,78424520,62408260,80,40068051460,20000000000,82264444,900936,8409055,16015256,13710772,502212,34929268,1000816,8407053,4],p [K,f,b,c,d,e,l,bD,x,i,bK,e3,bX,lv,dT,bc] [1401140,78424520,62408260,80,40068051460,20000000000,82264444,900936,21219897,16015256,13710772,502212,34929268,5404605,1000816,4],p [K,f,b,c,d,e,l,bD,x,i,bK,e3,bX,e5,d7,bc] [1401140,78424520,62408260,80,40068051460,20000000000,82264444,900936,24022579,16015256,13710772,502212,34929268,5404605,1000816,4],p [g,o,f,bk,b,h,c,d,e,x,be,bM,bB,eL,eR,bc] [1351404,23269566,57433809,3603,77398575,16213815,120,59978680524,30000000000,294,1250819,38780507,21917562,2101710,1501224,6],p [g,K,f,b,c,d,e,l,x,i,z,bx,bB,d7,hP,bc] [900936,1401140,49898468,62408260,80,39990985452,20000000000,5198436,1403344,22418472,17665698,3452714,28422564,1000816,5404605,4],p [K,f,b,c,d,e,l,bD,x,i,z,bx,e4,bJ,lH,bc] [1401140,49898468,62408260,80,39990985452,20000000000,5198436,900936,4008877,22418472,17665698,3452714,27521628,1000816,5404605,4],p [bV,lL,e,d,bp,dS,h,f,b,eu,i,o,b6,e2,c,U] [86707440928,4973999440,2000000120000,3929699914640,7264849160,6012226040,84220161208,298118836192,227819150832,77260243284,154519786568,91180559132,77260243284,27195329,2000,20],p [bV,wR,e7,et,e,d,bp,dS,h,eu,b6,b,f,q,c,U] [381547855768,245700345700,4973999440,39519228219,2000000120000,3929699914640,7264849160,6012226040,133360230348,224680450704,224680450704,178679081692,45318911344,42040489992,2000,20],p [gR,e7,e,d,et,bp,h,f,b,eu,i,o,b6,bd,c,U] [-86707440928,4973999440,2000000120000,3929699914640,14949193649,7264849160,84220161208,298118836192,227819150832,77260243284,154519786568,91180559132,77260243284,-6012226040,2000,20],p [gS,e7,e,d,et,bp,h,f,b,eu,i,o,b6,dv,c,U] [-254110096744,14921998320,6000000360000,11789099743920,44847580947,21794547480,252660483624,894356508576,683457452496,231780729852,463559359704,273541677396,231780729852,6012226040,6000,60],p [lM,e7,e,d,lN,et,bp,h,f,b,eu,i,o,b6,c,U] [80695214888,4973999440,2000000120000,3929699914640,6012226040,14949193649,7264849160,84220161208,298118836192,227819150832,77260243284,154519786568,91180559132,77260243284,2000,20],p [j4,e7,e,d,et,bp,dS,h,f,b,eu,i,o,b6,c,U] [86707440928,4973999440,2000000120000,3929699914640,14949193649,7264849160,6012226040,84220161208,298118836192,227819150832,77260243284,154519786568,91180559132,77260243284,2000,20],p [bV,wY,e,d,lQ,f,dJ,b,i,h,l,A,r,g,c,U] [18370887260,6438353607,200000012000,394153301322,497399944,31203915204,6438353607,25357256526,24570034570,5846674678,1183309858,828994574,726484916,601222604,200,2],p [bV,x0,e,d,gU,lR,f,dJ,b,i,h,l,A,g,c,U] [18370887260,6438353607,200000012000,394153301322,726484916,497399944,31203915204,6438353607,25357256526,24570034570,5846674678,1183309858,828994574,601222604,200,2],p [x2,bV,j5,e,d,gU,f,dJ,b,i,h,l,A,g,c,U] [6438353607,18370887260,497399944,200000012000,394153301322,726484916,31203915204,6438353607,25357256526,24570034570,5846674678,1183309858,828994574,601222604,200,2],p [j4,d,e,x6,x7,dS,f,i,b,h,dJ,g9,dY,be,c,U] [18840909852,3605427934778,1800000108000,4476599496,6538364244,5411003436,338546744995,289828322732,246457840037,34377540799,19968162732,68698011602,7256027860,3730475583,1800,18]]
@[reducible] def c18:List FQ.C:=[p [bV,lJ,xa,d,e,q,h,dr,b1,J,i,da,r,g,c,U] [57280279388,23560456935,994799888,880740202246,400000024000,218823724330,53562674896,102853091026,31600073106,-36022666862,53562662896,4422593756,1452969832,1202445208,400,4],p [bV,xb,gV,d,e,gW,bp,J,da,b1,q,h,i,g,c,U] [434827299604,308559273078,42815282227,3522960808984,1600000096000,3979199552,5811879328,-246943758474,120543466050,126400292424,258176351164,8544517532,8544469532,4809780832,1600,16],p [lS,d3,gW,bY,gV,bp,f,h,b,i,o,b1,J,g,c,U] [161480404492,3600000216000,8953198992,48525098592,10760508119,13076728488,688210195320,119300209276,442370552396,365139744200,238601282552,42180195216,-42180195216,10822006872,3600,36],p [bY,lS,gV,e,d,gW,bp,f,i,J,b,o,xc,g,c,U] [84925150472,84220161208,-5432177391,400000024000,785939982928,994799888,1452969832,160687960688,98280086280,35080048068,62407862408,35080144068,35080048068,1202445208,400,4],p [xf,bY,gW,D,gV,bp,f,b,i,h,e,J,xg,g,c,U] [45590279566,22430249524,1989599776,785939982928,1420649503,2905939664,173955869956,100245716246,98280138280,24570008570,14060065072,-3549929574,3549929574,2404890416,800,8],p [bV,xk,d,e,ew,h,b1,b,f,o,J,i,r,g,c,U] [80695214888,14949193649,4161480644492,2000000120000,4973999440,84220161208,77260243284,227819150832,220858592908,168440802416,-77260243284,77259543284,7264849160,6012226040,2000,20],p [bV,xl,fH,d,e,b1,q,J,h,bp,i,j,g,fJ,c,U] [289522023976,227819150832,25771753813,1242370600396,400000024000,152143539156,365902752916,-152143539156,62407862408,1452969832,62407850408,13267781268,1202445208,994799888,400,4],p [bY,lW,fH,e,d,bp,B,J,f,b,o,xm,g,fJ,c,U] [84925150472,84220161208,-5432177391,400000024000,785939982928,1452969832,98280086280,35080048068,62407874408,62407862408,49140069140,35080048068,1202445208,994799888,400,4],p [xp,fH,e,d,bp,B,bY,f,b,o,J,xq,g,fJ,c,U] [10527520151,1273835690,100000006000,196484995732,363242458,24570021570,176247316,15601968602,15601965602,12285017285,-1757508134,1757508134,300611302,248699972,100,1],p [bV,fH,D,bp,f,h,i,b,J,bs,e1,br,g,fJ,c,U] [80695214888,14949193649,2000000120000,7264849160,389299395324,84220161208,245700345700,227819150832,-77260243284,-91180559132,-77260243284,70300325360,6012226040,4973999440,2000,20],p [eT,bY,d3,ev,f,b,bw,i,J,z,b1,l,r,g,c,U] [-146668789557,777016161000,10800000648000,26859596976,2253813024924,1685012285016,273680754620,1600462621400,736541356204,210619941632,84500907656,126119033976,39230185464,32466020616,10800,108],p [lX,bV,eT,ev,D,z,q,b,J,j,b6,e,r,g,c,U] [103003462016,39890598344,-5432177391,994799888,392969991464,62407874408,151351411352,62407862408,-27327826340,53863392876,27327826340,7030032536,1452969832,1202445208,400,4],p [bY,eT,gX,ev,D,B,o,f,b,J,hz,e,r,g,c,U] [49845102404,-5432177391,31600089106,994799888,392969991464,98280086280,63200134212,62407874408,62407862408,17540024034,17540024034,7030032536,1452969832,1202445208,400,4],p [bY,gX,eT,ev,D,f,i,J,b,bs,e1,br,r,g,c,U] [84925150472,84220161208,-5432177391,994799888,400000024000,195768104756,133360230348,35080048068,62407862408,-35080144068,35080048068,14060065072,1452969832,1202445208,400,4],p [eT,bY,ev,D,B,bw,J,dC,f,b,e,b6,r,g,c,U] [-48889596519,259005387000,8953198992,3536729923176,1074051064544,126330241812,315720432612,189530288024,561740720284,561670761672,63270292824,63270292824,13076728488,10822006872,3600,36],p [eT,xs,bV,ev,D,B,o,f,b,J,f8,e,r,g,c,U] [5183933581,31600089106,6677537904,497399944,196484995732,49140043140,31600067106,31203937204,31203931204,-7030032536,7030032536,3515016268,726484916,601222604,200,2],p [eS,bY,eU,d3,bp,f,b,bw,i,J,z,b1,l,g,c,U] [146668789557,777016161000,26859596976,10800000648000,39230185464,2253813024924,1685012285016,273680754620,1600462621400,736541356204,210619941632,84500907656,126119033976,32466020616,10800,108],p [lX,bV,eS,eU,D,z,bp,q,b,J,j,b6,e,g,c,U] [103003462016,39890598344,5432177391,994799888,392969991464,62407874408,1452969832,151351411352,62407862408,-27327826340,53863392876,27327826340,7030032536,1202445208,400,4],p [bY,eS,gX,eU,D,bp,B,o,f,b,J,hz,e,g,c,U] [49845102404,5432177391,31600089106,994799888,392969991464,1452969832,98280086280,63200134212,62407874408,62407862408,17540024034,17540024034,7030032536,1202445208,400,4],p [bY,gX,eS,eU,D,f,bp,i,J,b,bs,e1,br,g,c,U] [84925150472,84220161208,5432177391,994799888,400000024000,195768104756,1452969832,133360230348,35080048068,62407862408,-35080144068,35080048068,14060065072,1202445208,400,4],p [eS,bY,eU,D,bp,B,bw,J,dC,f,b,e,b6,g,c,U] [48889596519,259005387000,8953198992,3536729923176,13076728488,1074051064544,126330241812,315720432612,189530288024,561740720284,561670761672,63270292824,63270292824,10822006872,3600,36],p [xu,xv,bV,eU,D,bp,B,o,f,b,J,f8,e,g,c,U] [5183933581,31600089106,6677537904,497399944,196484995732,726484916,49140043140,31600067106,31203937204,31203931204,-7030032536,7030032536,3515016268,601222604,200,2],p [xw,bY,e7,e,d,bp,f,b,i,bw,J,z,b1,g,c,U] [48889596519,259005387000,8953198992,3600000216000,7136940915012,13076728488,751271008308,561670761672,526480927468,84220305208,231500559404,84219873208,21160356220,10822006872,3600,36],p [gR,xx,d,e,ew,bp,h,b1,b,f,o,J,i,bd,c,U] [-86707440928,14949193649,4161480644492,2000000120000,4973999440,7264849160,84220161208,77260243284,227819150832,220858592908,168440802416,-77260243284,77259543284,-6012226040,2000,20],p [gR,xy,d,e,ew,h,b1,b,f,o,J,i,r,bd,c,U] [-86707440928,14949193649,4161480644492,2000000120000,4973999440,84220161208,77260243284,227819150832,220858592908,168440802416,-77260243284,77259543284,7264849160,-6012226040,2000,20],p [xz,gR,e,d,ew,bp,f,b,i,bw,J,z,b1,bd,c,U] [48889596519,248183380128,3600000216000,7136940915012,8953198992,13076728488,751271008308,561670761672,526480927468,84220305208,231500559404,84219873208,21160356220,-10822006872,3600,36],p [gS,xA,d,e,ew,bp,h,b1,b,f,o,J,i,dv,c,U] [-254110096744,44847580947,12484441933476,6000000360000,14921998320,21794547480,252660483624,231780729852,683457452496,662575778724,505322407248,-231780729852,231778629852,6012226040,6000,60],p [gS,xB,d,e,ew,f,b,h,b1,i,bw,o,r,dv,c,U] [-9616556264,1243491861,2473710313710,1200000072000,2984399664,194323350372,152143539156,35080048068,38630121642,115889944926,12876707214,44406969708,4358909496,1202445208,1200,12],p [xC,gS,e,d,ew,bp,f,b,i,bw,J,z,b1,dv,c,U] [48889596519,251790715752,3600000216000,7136940915012,8953198992,13076728488,751271008308,561670761672,526480927468,84220305208,231500559404,84219873208,21160356220,3607335624,3600,36],p [e,d,lN,ew,bp,lM,f,i,da,b,bw,o,z,b6,c,U] [600000036000,1178909974392,1803667812,1492199832,2179454748,289854628,107772292980,67312098396,16296532173,61018729266,5609359033,28303896520,3730475583,531544926,600,6],p [bA,j,f,b,h,c,d,e,l,b1,dW,dq,e2,q0,eu,b2] [7001808160,84019934060,143995823592,228017537816,84021774224,320240,4239335348728,2000000120000,77656317252,77657017252,4610578540,87129890844,174231527,4976401060,77657017252,20],p [bA,j,f,b,h,c,d,e,l,b1,dW,dq,j6,gZ,eu,b2] [7001808160,84019934060,143995823592,228017537816,84021774224,320240,4239335348728,2000000120000,77656317252,77657017252,4610578540,87129890844,15103434707,4976401060,77657017252,20]]
@[reducible] def c19:List FQ.C:=[p [g,j,f,b,h,c,d,e,l,dq,A,r,xN,q2,dJ,b2] [1383173562,25205980218,19901641902,76170963070,17440830542,96072,1256269201168,600000036000,77656807252,55818600592,2592718198,2100542448,19414254313,1492920318,19414254313,6],p [g,j,f,b,h,c,d,e,l,dq,A,xQ,h1,q3,dJ,b2] [1383173562,25205980218,19901641902,76170963070,17440830542,96072,1256269201168,600000036000,77656807252,55818600592,2592718198,19414254313,2100542448,1492920318,19414254313,6],p [g,j,f,b,h,c,d,e,l,dq,A,xS,h1,h2,dJ,b2] [1383173562,25205980218,19901641902,76170963070,17440830542,96072,1256269201168,600000036000,77656807252,55818600592,2592718198,19414254313,2100542448,1492920318,19414254313,6],p [j,f,b,h,c,d,e,l,dW,be,bM,xV,q5,xW,dJ,b2] [25205980218,44275184625,77467322169,16144471443,96072,1204929397524,600000036000,26317003608,1383173562,1296359099,25669901822,2100542448,5861970510,1492920318,6579303402,6],p [g,q,w,h,c,d,e,dq,i,da,dr,J,lY,r,xZ,b2] [2766347124,181279754496,7636568268,33890958296,192144,2357224787832,1200000072000,109655795608,26254354028,76666314464,150360520564,-76666314464,39134164937,4201084896,2985840636,12],p [g,bA,j,f,b,c,d,e,b1,dq,da,J,q7,q8,y0,b2] [1383173562,2100542448,32335066246,27030937930,27030919930,96072,1221387540084,600000036000,14258382056,73259221134,33290436841,-47548818897,8572982699,1492920318,40419522869,6],p [g,j,f,b,h,c,d,e,l,b1,dq,J,y2,r,dA,b2] [4610578540,84019934060,143995823592,228017537816,84021774224,320240,4239335348728,2000000120000,77656317252,77657017252,82519312304,-77657017252,15103434707,7001808160,4976401060,20],p [g,bA,j,q,b6,b4,c,d,e,dq,da,J,h3,h4,y3,b2] [922115708,1400361632,57597949404,26535650536,27526207324,6000,64048,785741595944,400000024000,102901338616,31203934204,-58730141528,10220476621,995280212,71997896796,4],p [g,bA,j,f,b,c,D,J,d8,h3,h4,q9,bs,e1,br,b2] [922115708,1400361632,16803986812,62407874408,62407862408,64048,400000024000,34881661084,84322266608,-5381490481,995280212,84021774224,98280086280,34881661084,14258452056,4],p [g,b6,b,c,D,e,bw,J,z,d8,fM,r,fe,B,yb,b2] [1844231416,2262538084,124815724816,128096,785741595944,14258452056,33607973624,98561382788,23991827944,91808759960,-23960453103,2800723264,1990560424,100592860784,52789888564,8],p [g,j,f,b6,b,c,D,e,J,d8,fM,r,fe,B,yc,b2] [922115708,16803986812,62407874408,7129226028,62407862408,64048,392870797972,7129226028,-7129226028,300492384,5121231297,1400361632,995280212,98280086280,42010887112,4],p [g,f,b,c,D,i,J,d8,fM,r,fe,bs,e1,br,qa,b2] [922115708,129625661820,62407862408,64048,400000024000,67217787412,34881661084,84322266608,-5381490481,1400361632,995280212,31062298868,34881661084,14258452056,84021774224,4],p [g,o,b,c,D,e,i,bw,J,d8,fM,r,fe,f8,B,b2] [2766347124,52789888564,187223587224,192144,1178612393916,21387678084,2972072364,63398565196,147420339420,84923251376,-16144471443,4201084896,2985840636,42775356168,291868186476,12],p [g,bA,b6,b,c,D,e,bw,J,z,d8,fL,fN,B,yj,b2] [1844231416,2800723264,2262538084,124815724816,128096,785741595944,14258452056,33607973624,98561382788,23991827944,91808759960,23960453103,1990560424,100592860784,52789888564,8],p [g,bA,j,f,b6,b,c,D,e,J,d8,yk,fN,B,yl,b2] [922115708,1400361632,16803986812,62407874408,7129226028,62407862408,64048,392870797972,7129226028,-7129226028,300492384,5121231297,995280212,98280086280,42010887112,4],p [g,bA,f,b,c,D,i,J,d8,fL,fN,bs,e1,br,qa,b2] [922115708,1400361632,129625661820,62407862408,64048,400000024000,67217787412,34881661084,84322266608,5381490481,995280212,31062298868,34881661084,14258452056,84021774224,4],p [g,bA,o,b,c,D,e,i,bw,J,d8,fL,fN,f8,B,b2] [2766347124,4201084896,52789888564,187223587224,192144,1178612393916,21387678084,2972072364,63398565196,147420339420,84923251376,16144471443,2985840636,42775356168,291868186476,12],p [bA,j,f,b,h,c,d,e,l,b1,J,eV,bd,dA,yq,b2] [7001808160,84019934060,143995823592,228017537816,84021774224,320240,4239335348728,2000000120000,77656317252,77657017252,-77657017252,-87129890844,-4610578540,4976401060,15103434707,20],p [j,f,b,h,c,d,e,l,b1,J,eV,bd,dA,yr,r,b2] [84019934060,143995823592,228017537816,84021774224,320240,4239335348728,2000000120000,77656317252,77657017252,-77657017252,-87129890844,-4610578540,4976401060,15103434707,7001808160,20],p [bA,j,f,b,c,D,J,z,eV,bd,dA,fP,bs,e1,br,b2] [4201084896,50411960436,103201849000,187223587224,192144,1200000072000,20623209028,84021774224,82156904252,-2766347124,2985840636,16144471443,-41246838056,20623209028,42775356168,12],p [bA,j,f,b6,b,c,D,e,bw,J,eV,bd,dA,fP,B,b2] [4201084896,8401073324,61190961888,21387678084,187223587224,192144,1178612393916,21387678084,42010887112,104644983252,82156904252,-2766347124,2985840636,16144471443,294840258840,12],p [bA,f,b,c,D,e,i,bw,J,eV,bd,dA,fP,f8,fu,b2] [4201084896,112559463042,187223587224,192144,1178612393916,21387678084,235070684362,63398565196,147420339420,82156904252,-2766347124,2985840636,16144471443,42775356168,59769574478,12],p [bA,j,f,b,h,c,d,e,l,b1,J,h5,dv,dA,ys,b2] [21005424480,252059802180,431987470776,684052613448,252065322672,960720,12718006046184,6000000360000,232968951756,232971051756,-232971051756,-256779093992,4610578540,14929203180,45310304121,60],p [j,f,b,c,d,e,bw,da,J,h5,dv,dA,qc,r,B,b2] [1271847296,82578639972,101672874888,192144,2357224787832,1200000072000,6364756972,42775356168,-23681085252,-30988596488,922115708,2985840636,5243206641,4201084896,123738834168,12],p [j,f,b,c,D,J,z,h5,dv,dA,qc,r,bs,e1,br,b2] [50411960436,103201849000,187223587224,192144,1200000072000,20623209028,84021774224,83079019960,922115708,2985840636,-16144471443,4201084896,-41246838056,20623209028,42775356168,12],p [bA,j,f,b,h,c,d,e,l,b1,J,z,yu,yv,dA,b2] [2100542448,25205980218,46219434019,77467322169,16144471443,96072,1223469613556,600000036000,11214147410,11214357410,-11214357410,15103434707,590298160,1383173562,1492920318,6]]
@[reducible] def c20:List FQ.C:=[p [dD,j,w,b,h,N,d1,d,W,l,ea,d2,f2,jv,jw,bb] [8943324,125112732,23670456,396804928,69358436,240,74454120,119845891312,59851091760,156480496,16452156,117522472,7285429,913980,82131140,12],p [dD,j,f,q,g,b,h,N,d,W,bv,ea,d2,f2,jv,jx,bb] [2981108,41704244,38317724,1560184,21389836,116865684,38522104,80,39896470272,19950363920,24818040,5484052,76835816,10129789,304660,46207876,4],p [dD,j,f,b,N,d1,d,W,l,ea,d2,f3,bX,hf,jw,bb] [1490554,15072119,7614130,71913891,40,12409020,20001379240,9975181960,53144104,2742026,8027606,5780003,11559206,152330,7908787,2],p [dD,j,f,b,N,d,W,l,bv,ea,d2,f3,jy,bX,hf,jx,bb] [1490554,7163332,40340957,71913891,40,20001379240,9975181960,53144104,12409020,2742026,17028072,5780003,7908787,23968226,152330,12409020,2],p [c,j,b,h,N,fY,d1,d,W,bv,A,dk,f4,g0,B,rd,bb] [2742026,20852122,59289893,18404001,40,3945076,8463944,19948235136,9975181960,3945076,25247996,10531994,1490554,152330,2648112,20532785,2],p [c,f,bk,b,N,d1,bS,d,W,A,dk,g1,g2,B,fg,bb] [1371013,16431463,7977940,38846947,20,6204510,10426061,9974117568,4987590980,-5780003,5265997,745277,76165,38132058,17339609,1],p [c,j,q,b,h,N,bS,d,W,A,dk,g1,g2,h6,ey,bb] [2742026,16907046,39097816,48853411,28840483,40,3945076,19948235136,9975181960,46120960,10531994,1490554,152330,51842231,12409020,2],p [c,j,b,h,N,fY,d1,d,W,bv,A,dk,g1,g2,B,eW,bb] [8226078,62556366,198402464,34679218,120,11835228,45924617,59844705408,29925545880,11835228,34678418,31595982,4471662,456990,90075476,20532785,6],p [c,j,f,b,h,N,y,bv,A,dk,g1,g2,bs,eB,br,eC,bb] [4113039,31278183,51842231,99201232,17339609,60,14962772940,18613530,17339209,15797991,2235831,228495,45037738,18613530,3193176,57759845,3],p [c,q,w,h,N,d,W,bv,d2,i,ez,dr,b5,jJ,b6,rh,bb] [16452156,1035437556,232417596,146872652,240,119689410816,59851091760,74454120,405006988,34532624,159645356,477379240,-234099476,135918995,8943324,913980,12],p [c,dD,j,f,q,b,h,N,d,W,bv,d2,ez,b5,jK,rj,bb] [5484052,2981108,20314408,38317724,1560184,95475848,17132268,80,39896470272,19950363920,24818040,71351764,21389836,-46207876,13481049,304660,4],p [c,j,f,q,b,h,N,d,W,bv,d2,ez,b5,jL,b6,hg,bb] [5484052,20314408,38317724,1560184,95475848,17132268,80,39896470272,19950363920,24818040,71351764,21389836,-46207876,13481049,2981108,304660,4],p [c,dD,j,f,q,g,b,N,d,W,d2,ez,b5,g3,jM,rk,bb] [5484052,2981108,3182140,38317724,1560184,7685772,78343580,80,39896470272,19950363920,71351764,38522104,-46207876,13481049,304660,24818040,4],p [c,dD,j,f,q,b,h,N,d,W,bv,d2,b5,g3,jM,fj,bb] [5484052,2981108,41704244,38317724,1560184,116865684,38522104,80,39896470272,19950363920,46207876,71351764,-46207876,13481049,304660,21389836,4],p [c,j,f,g,b,N,jb,bv,ds,b5,dk,du,b6,ee,B,ff,bb] [16452156,28807472,57170016,2128784,466163364,240,4257568,74454120,96305260,208075308,94121540,-17340009,8943324,913980,453327128,59851091760,12],p [c,b,N,y,W,bv,b5,dk,du,b6,ee,B,fk,fm,rn,jN,bb] [5484052,155387788,80,19948235136,2128784,24818040,106520614,234105216,-47905211,2981108,304660,94847266,73657688,57680966,168500832,135596222,4],p [c,j,f,g,b,N,y,W,bv,d2,b5,du,b6,ee,B,rp,bb] [1371013,10426061,28840483,532196,38846947,20,4987058784,532196,6204510,8207415,-6736706,4574078,745277,76165,38132058,24076315,1],p [c,j,w,b,N,y,W,ds,b5,dk,du,b6,ee,B,ey,rB,bb] [5484052,620216,7890152,155387788,80,19948235136,2128784,41084028,123252084,103232044,-5780003,2981108,304660,144638080,24818040,53893648,4],p [c,b,N,y,W,bv,b5,dt,dk,du,b6,ee,B,fu,rG,jQ,bb] [27420260,776938940,400,99741175680,10643920,124090200,-124090200,94176476,233845444,-28900015,14905540,1523300,709677520,52963640,138722652,254186968,20],p [c,o,f,b,N,y,W,bv,b5,dt,dk,du,b6,ee,B,jR,bb] [27420260,95296048,105927280,776938940,400,99741175680,10643920,124090200,-124090200,94176476,233845444,-28900015,14905540,1523300,762641160,115464316,20],p [c,j,f,b,N,y,bv,b5,z,dk,du,b6,ee,bs,eB,br,bb] [16452156,125112732,153475276,466163364,240,59851091760,74454120,15464788,192610520,94121540,-17340009,8943324,913980,-312857384,89918908,12772704,12],p [c,dD,j,f,b,N,d,W,l,bv,b5,z,dt,dk,jS,rH,bb] [16452156,8943324,35193824,63556368,466163364,240,119916066880,59851091760,226656064,74454120,-74454120,57732158,44959454,94121540,17340009,913980,12],p [c,dD,j,f,b,N,d,W,l,bv,b5,z,dt,dk,hf,jT,bb] [16452156,8943324,35193824,63556368,466163364,240,119916066880,59851091760,226656064,74454120,-74454120,57732158,44959454,94121540,913980,17340009,12],p [dD,j,f,b,h,N,d,W,l,bv,b5,z,dt,rJ,fS,hl,bb] [1490554,13572308,16372731,71913891,5780003,40,19955184464,9975181960,6949328,12409020,-12409020,11548694,3639907,-2468444,-2742026,152330,2],p [dD,j,f,b,h,N,d,W,l,bv,b5,z,dt,ft,f1,hl,bb] [4471662,40716924,49118193,215741673,17340009,120,59865553392,29925545880,20847984,37227060,-37227060,34646082,10919721,-4663306,2742026,456990,6],p [dD,j,f,b,h,N,d,W,l,bv,ea,b5,z,dt,jE,hl,bb] [1490554,13572308,16372731,71913891,5780003,40,19955184464,9975181960,6949328,12409020,273582,-12409020,11548694,3639907,2468444,152330,2],p [g,j,w,b6,b,h,c,d,e,b1,dl,A,r,rX,l4,dH,bf] [12937365,25174770,37317993,11223266,137922911,25242149,100,50017673083,25000000000,14877466,23891299,15581753,1687140,6525183,718730,6525183,5],p [g,j,w,b6,b,h,c,d,e,b1,dl,A,rZ,ec,ht,dH,bf] [12937365,25174770,37317993,11223266,137922911,25242149,100,50017673083,25000000000,14877466,23891299,15581753,6525183,1687140,718730,6525183,5],p [g,j,w,b6,b,h,c,d,e,b1,dl,A,t1,ec,hu,dH,bf] [12937365,25174770,37317993,11223266,137922911,25242149,100,50017673083,25000000000,14877466,23891299,15581753,6525183,1687140,718730,6525183,5],p [j,w,b,h,c,bS,d,e,b1,eD,A,bM,ta,hx,tb,dH,bf] [11240125,20399767,83749261,14149775,60,3864737,30021846099,15000000000,12673896,7762419,7358023,1112835,1012284,16124112,431238,3168474,3],p [g,b,c,D,e,fx,dl,bw,J,du,r,fw,B,f8,hD,tA,bf] [31049676,391596144,240,59967648822,32351178,7407976,25578276,10533044,-25695248,27729315,4049136,1724952,367593732,49886404,7407976,194683368,12],p [g,K,j,f,b,h,c,d,e,l,bg,x,b7,e2,lb,dm,bl] [19220920,1527520,25492405,39274156,58825888,19552987,9226020,50064190664,25000000000,22315841,22321836,4715597,15469047,2098111,1537655,22321836,5]]
@[reducible] def c21:List FQ.C:=[p [g,K,j,f,b,h,c,d,e,l,bg,x,b7,tS,d5,dm,bl] [19220920,1527520,25492405,39274156,58825888,19552987,9226020,50064190664,25000000000,22315841,22321836,2617486,15469047,2098111,1537655,22321836,5],p [g,j,f,b,h,c,d,e,l,x,b7,A,r,hH,f9,dx,bl] [3844184,5098481,3390464,13253300,2422475,1845204,10009861888,5000000000,14880025,4710931,9046299,-1297756,305504,3720306,307531,3720306,1],p [g,j,f,b,h,c,d,e,l,x,b7,A,hJ,hK,d0,dx,bl] [3844184,5098481,3390464,13253300,2422475,1845204,10009861888,5000000000,14880025,2216695,9046299,-1297756,3720306,305504,307531,3720306,1],p [g,j,f,b,h,c,d,e,l,x,b7,A,eK,hL,tV,dx,bl] [3844184,5098481,3390464,13253300,2422475,1845204,10009861888,5000000000,14880025,649106,9046299,-1297756,305504,3414802,307531,3720306,1],p [j,f,b,h,c,d,e,l,bD,x,A,eK,fz,fA,dx,tX,bl] [5098481,3390464,13253300,2422475,1845204,10009861888,5000000000,14880025,3844184,802974,-1297756,305504,1691523,307531,3720306,2799740,1],p [j,f,b,h,c,bS,d,e,x,A,bM,fz,fA,dZ,ga,bd,bl] [10195763,21662152,26506600,4844950,3690408,1199,19989963726,10000000000,4305844,-2595512,14880025,3383046,615062,611008,1230124,-7688368,2],p [f,dY,b,c,d,e,g9,bD,x,A,fA,dx,dZ,ga,e4,B,bl] [8716906,4844950,62703100,7380816,40000321376,20000000000,20393924,15376736,1044,-5191024,1230124,2261787,1222016,198461,-6766092,98279700,4],p [f,b,h,c,D,bD,x,i,A,fA,dZ,ga,e4,bs,br,ex,bl] [13173207,13253300,2422475,1845204,5000000000,3844184,261,2342131,-1297756,307531,305504,615062,-1691523,12537894,5018137,7440612,1],p [j,f,b,h,c,bS,d,e,bD,x,A,bM,fA,dZ,ga,fB,bl] [10195763,21662152,26506600,4844950,3690408,1199,19989963726,10000000000,4305322,6766614,-2595512,14880025,615062,611008,1230124,3383046,2],p [g,j,q,h,c,d,e,x,b7,i,d6,dr,b0,hG,r,d5,bl] [11532552,240279,37262625,5639501,5535612,29984945589,15000000000,1228137,23883049,5638748,20693912,36504052,-20693912,8559677,916512,922593,3],p [g,K,j,f,b,c,d,e,l,bg,x,b7,d6,b0,fC,d0,bl] [19220920,1527520,5939418,39274156,39272901,9226020,50025084690,25000000000,41868828,2768849,7647194,15469047,19552987,-22321836,2098111,1537655,5],p [g,j,f,b,c,d,e,l,b1,t,O,da,J,gb,r,fD,bl] [19220920,5939418,39274156,39272901,9226020,50025084690,25000000000,41868828,2768849,11689568,15469047,19552987,-22321836,2098111,1527520,1537655,5],p [g,K,j,f,b,c,d,e,l,bg,x,b7,d6,b0,fE,f9,bl] [19220920,1527520,5939418,39274156,39272901,9226020,50025084690,25000000000,41868828,2768849,375662,15469047,19552987,-22321836,2098111,1537655,5],p [g,j,f,b,c,l,b1,t,bw,J,z,bj,eN,r,lh,d3,bl] [23065104,25779854,50139150,94054650,11071224,29171454,312456,206536,4811032,14120640,29483910,44006702,-9214059,1833024,1845186,30000000000,6],p [g,j,f,b,c,D,x,b0,z,bB,eP,r,d5,bs,gc,br,bl] [23065104,30590886,54950182,94054650,11071224,30000000000,206536,4498576,39105974,44006702,-9214059,1833024,1845186,-9004346,4498576,30108822,6],p [g,j,f,b6,b,c,D,e,t,bw,J,bj,eN,r,lh,B,bl] [23065104,11037899,35397195,15054411,94054650,11071224,29984945589,15054411,206536,19552987,43604550,44006702,-9214059,1833024,1845186,147419550,6],p [g,f,b,c,D,e,x,i,dg,b0,bB,eP,r,d5,gd,fu,bl] [23065104,52682850,94054650,11071224,29984945589,15054411,206536,119095996,34607398,73713372,44006702,-9214059,1833024,1845186,30108822,28323554,6],p [K,j,f,b,c,d,e,l,bg,x,d6,b0,z,dy,bd,dT,bl] [916512,6081384,24403738,28599207,5535612,30006658370,15000000000,19246586,822065,23593166,9214059,-10036124,4196222,-14100025,-11532552,922593,3],p [K,j,f,b,c,d,e,l,bg,bD,x,d6,b0,z,e4,dT,bl] [916512,6081384,24403738,28599207,5535612,30006658370,15000000000,19246586,822065,11532552,26160639,9214059,-10036124,4196222,-14100025,922593,3],p [K,j,f,b,c,d,e,l,bg,x,d6,b0,z,gf,fB,dT,bl] [916512,6081384,24403738,28599207,5535612,30006658370,15000000000,19246586,822065,51793216,9214059,-10036124,4196222,2567473,11532552,922593,3],p [g,M,F,f,dw,b,h,c,d,e,l,t,O,i,eh,bN,bm] [594662,123867,247734,6704733,1683875,12827800,2774265,681746,10007805992,5000000000,10084885,4682213,7084622,3387980,297179,5053158,1],p [g,M,F,f,b,h,c,d,e,l,t,O,i,fb,b8,bN,bm] [7135944,1486404,2972808,80456796,147198100,40026680,8180952,120066729904,60000000000,94076620,67775283,98486464,40655760,1882273,3566148,67373396,12],p [g,F,f,b,h,c,d,e,l,t,O,i,dz,r,b8,bN,bm] [7135944,2972808,80456796,147198100,40026680,8180952,120066729904,60000000000,94076620,67379414,98486464,40655760,1882273,1486404,3566148,67373396,12],p [M,F,f,b,c,d,e,l,bC,t,i,f3,bK,bX,gj,b8,bm] [495468,990936,74776072,61815704,2726984,40072649428,20000000000,81765000,2378648,5253949,14144476,592556,9708128,37656456,5747411,1188716,4],p [g,o,f,bk,b,h,c,d,e,t,be,bM,bj,gv,fD,el,bm] [3567972,20327880,51704943,3603,75481323,18131067,4090476,59986326642,30000000000,300,1882273,33683095,18130164,743202,1486404,1783074,6],p [g,F,f,b,c,d,e,l,t,i,z,bx,bj,eN,r,em,bm] [7135944,2972808,138714620,187224780,8180952,120024716436,60000000000,52063152,4758242,71566868,42802270,15455554,98082544,-18131067,1486404,3566148,12],p [g,M,F,f,w,b,c,l,t,i,z,bx,bj,bU,b8,d3,bm] [7135944,1486404,2972808,163431056,24716436,187224780,8180952,27346716,6017,71566868,42802270,15455554,98082544,18131067,3566148,60000000000,12],p [g,M,F,f,b,c,d,e,l,t,i,z,bx,bj,b8,gH,bm] [7135944,1486404,2972808,138714620,187224780,8180952,120024716436,60000000000,52063152,18137084,71566868,42802270,15455554,98082544,3566148,18131067,12],p [M,F,f,b,c,d,e,l,t,i,z,bx,dR,bd,bG,hR,bm] [1486404,2972808,138714620,187224780,8180952,120024716436,60000000000,52063152,2984221,71566868,42802270,15455554,90946600,-7135944,3566148,18131067,12],p [M,F,f,b,c,d,e,l,bC,t,i,z,bx,e6,bG,hT,bm] [1486404,2972808,138714620,187224780,8180952,120024716436,60000000000,52063152,7135944,13688079,71566868,42802270,15455554,90946600,3566148,18131067,12],p [g,M,F,f,dw,b,h,c,d,e,l,t,O,i,eh,bN,bt] [594707,123862,247752,9434811,1683694,12827723,2774342,742901,10005075658,5000000000,7354500,4682311,7084697,6118057,297170,5053184,1],p [M,F,f,b,h,c,d,e,l,bC,t,i,bK,eQ,fb,b8,bt] [743172,1486512,109420066,73598950,20013440,4457406,59997859688,30000000000,11532740,3568242,200977,55833050,14561784,19124708,941173,1783020,6]]
@[reducible] def c22:List FQ.C:=[p [g,F,f,b,h,c,d,e,l,t,O,i,dz,r,b8,bN,bt] [3568242,1486512,56608866,73598950,20013440,4457406,60016984396,30000000000,30657448,33689468,49242958,36708342,941173,743172,1783020,33686492,6],p [M,F,f,b,c,d,e,l,bC,t,i,f3,bK,bX,gj,b8,bt] [247724,495504,42848258,30907886,1485802,20030864832,10000000000,35422516,1189414,2626995,12532358,296244,4853928,18828464,2873727,594340,2],p [g,o,f,bk,b,h,c,d,e,t,be,bM,bj,gv,fD,el,bt] [3568242,36708342,51704670,3597,75481296,18131094,4457406,59986326948,30000000000,318,1882346,33682895,18130026,743172,1486512,1783020,6],p [g,F,f,b,c,d,e,l,t,i,z,bx,bj,eN,r,em,bt] [3568242,1486512,85737674,93612390,4457406,59995978680,30000000000,9651732,2378720,52164098,21400930,7727878,49041538,-9065547,743172,1783020,6],p [g,M,F,f,b,c,d,e,l,t,i,z,bx,bj,b8,gH,bt] [3568242,743172,1486512,85737674,93612390,4457406,59995978680,30000000000,9651732,9068522,52164098,21400930,7727878,49041538,1783020,9065547,6],p [M,F,f,b,c,d,e,l,t,i,z,bx,dR,bd,bG,hR,bt] [743172,1486512,85737674,93612390,4457406,59995978680,30000000000,9651732,1492189,52164098,21400930,7727878,45473296,-3568242,1783020,9065547,6],p [M,F,f,b,c,d,e,l,bC,t,i,z,bx,e6,bG,hT,bt] [743172,1486512,85737674,93612390,4457406,59995978680,30000000000,9651732,3568242,6843933,52164098,21400930,7727878,45473296,1783020,9065547,6],p [g,M,F,f,dw,b,h,c,d,e,l,t,O,i,eh,bN,bn] [3262315,679639,1359277,38289509,9243289,47552610,15223903,3742280,10042952613,5000000000,55458313,25691084,38876075,18486270,1631133,27729603,1],p [g,M,F,f,b,h,c,d,e,l,t,O,i,fb,b8,bN,bn] [39147780,8155668,16311324,459474108,533658164,219659992,44907360,120367538732,60000000000,517607132,371909013,540459212,221835240,10330307,19573596,369728392,12],p [g,F,f,b,h,c,d,e,l,t,O,i,dz,r,b8,bN,bn] [39147780,16311324,459474108,533658164,219659992,44907360,120367538732,60000000000,517607132,369734374,540459212,221835240,10330307,8155668,19573596,369728392,12],p [M,F,f,b,c,d,e,l,bC,t,i,f3,bK,bX,gj,b8,bn] [2718556,5437108,416319900,247845588,14969120,40399090580,20000000000,449113380,13049260,28819769,77205544,3260464,53283264,206618136,31536331,6524532,4],p [g,o,f,bk,b,h,c,d,e,t,be,bM,bj,gv,fD,el,bn] [19573890,110917620,293353323,3603,277159389,99499689,22453680,59924965800,30000000000,324,10330307,184860593,99498786,4077834,8155662,9786798,6],p [g,F,f,b,c,d,e,l,t,i,z,bx,bj,eN,r,em,bn] [39147780,16311324,779179700,753318156,44907360,120136993524,60000000000,287061924,26103530,391472432,234886996,84818596,538271956,-99499689,8155668,19573596,12],p [g,M,F,f,w,b,c,l,t,i,z,bx,bj,bU,b8,d3,bn] [39147780,8155668,16311324,916173224,136993524,753318156,44907360,150068400,5975,391472432,234886996,84818596,538271956,99499689,19573596,60000000000,12],p [g,M,F,f,b,c,d,e,l,t,i,z,bx,bj,b8,gH,bn] [39147780,8155668,16311324,779179700,753318156,44907360,120136993524,60000000000,287061924,99505664,391472432,234886996,84818596,538271956,19573596,99499689,12],p [M,F,f,b,c,d,e,l,t,i,z,bx,dR,bd,bG,hR,bn] [8155668,16311324,779179700,753318156,44907360,120136993524,60000000000,287061924,16322719,391472432,234886996,84818596,499124176,-39147780,19573596,99499689,12],p [M,F,f,b,c,d,e,l,bC,t,i,z,bx,e6,bG,hT,bn] [8155668,16311324,779179700,753318156,44907360,120136993524,60000000000,287061924,39147780,75048897,391472432,234886996,84818596,499124176,19573596,99499689,12],p [g,M,F,f,dw,b,h,c,d,e,l,t,O,i,eh,bN,bz] [150000050,679645,1359275,38290487,9243303,47552618,15223895,387933,10042951659,5000000000,55457368,25691073,38876060,18487247,1631132,27729604,1],p [g,M,F,f,b,h,c,d,e,l,bC,t,i,eQ,fb,b8,bz] [533667608,2718580,5437100,399647588,177886068,73219984,1551732,39999266200,20000000000,49289036,66332592,726853,197191808,123242820,3443427,6524528,4],p [g,F,f,b,h,c,d,e,l,t,O,i,dz,r,b8,bN,bz] [600000200,5437100,153161948,177886068,73219984,1551732,40122509020,20000000000,172531856,123244826,180153048,73948988,3443427,2718580,6524528,123242820,4],p [g,M,F,f,b,c,d,e,l,bC,t,i,eQ,bX,gj,b8,bz] [533667608,2718580,5437100,472867572,251106052,1551732,40365366120,20000000000,415388956,66332592,30449991,123971824,50022836,219659952,33166565,6524528,4],p [g,o,f,bk,b,h,c,d,e,t,be,bM,bj,gv,fD,el,bz] [300000100,36974494,97784463,1199,92386461,33166565,775866,19974988582,10000000000,98,3443427,61620211,33166296,1359290,2718550,3262264,2],p [g,F,f,b,c,d,e,l,t,i,z,bx,bj,eN,r,em,bz] [1800000600,16311300,779191468,753318156,4655196,120136981488,60000000000,287049996,26103562,391484080,234887066,84818558,538272008,-99499695,8155740,19573584,12],p [g,M,F,f,w,b,c,l,t,i,z,bx,bj,bU,b8,d3,bz] [1800000600,8155740,16311300,916172956,136981488,753318156,4655196,150068508,6013,391484080,234887066,84818558,538272008,99499695,19573584,60000000000,12],p [g,M,F,f,b,c,d,e,l,t,i,z,bx,bj,b8,gH,bz] [1800000600,8155740,16311300,779191468,753318156,4655196,120136981488,60000000000,287049996,99505708,391484080,234887066,84818558,538272008,19573584,99499695,12],p [g,K,j,q,w,dh,b,h,c,d,e,x,b7,e2,gM,dm,V] [2421520,4212980,54854380,134311192,107687584,48322656,146154708,53847292,400,199957201980,100000000000,10285512,51864332,28461,3113820,48322656,20],p [K,j,q,w,dh,b,h,c,d,e,x,bQ,d7,dm,dy,bd,V] [4212980,54854380,134311192,107687584,48322656,146154708,53847292,400,199957201980,100000000000,57622963,9369921,3113820,48322656,-54285852,-2421520,20],p [K,j,q,w,dh,b,h,c,d,e,x,bQ,d7,dm,e4,dv,V] [12638940,164563140,402933576,323062752,144967968,438464124,161541876,1200,599871605940,300000000000,328461885,28109763,9341460,144967968,-160436036,2421520,60],p [K,j,q,w,dh,b,h,c,d,e,x,bQ,d7,dm,gf,fB,V] [4212980,54854380,134311192,107687584,48322656,146154708,53847292,400,199957201980,100000000000,166194667,9369921,3113820,48322656,51864332,2421520,20],p [K,j,q,w,dh,b,h,c,d,e,bD,bQ,d7,dm,wb,wc,V] [1685192,3846468,32010136,35836920,8471892,62080940,17919860,160,79982880792,40000000000,968608,6462261,1245528,8471892,18095284,24062397,8],p [K,j,q,w,dh,b,h,c,d,e,bD,bQ,d7,dm,wf,wg,V] [1685192,3846468,32010136,35836920,8471892,62080940,17919860,160,79982880792,40000000000,968608,6462261,1245528,8471892,18095284,24062397,8],p [g,K,j,q,w,dh,h,c,d,e,b7,bQ,d7,dm,wh,wj,V] [968608,1685192,21941752,404495776,159998800,48560004,80000800,160,79982880792,40000000000,79207616,-3559767,1245528,48560004,66135855,146154708,8]]
@[reducible] def c23:List FQ.C:=[p [K,j,w,b,h,c,d,e,bg,bD,b7,bQ,d7,dm,wk,wl,V] [10953748,142621388,133880640,453055780,66949420,1040,520156061556,260000000000,89112136,6295952,68089676,33493487,8095932,89112136,182633848,79804695,52],p [g,K,j,q,w,dh,b,h,c,d,e,b7,bQ,d7,dm,wm,V] [2421520,4212980,54854380,134311192,107687584,48322656,146154708,53847292,400,199957201980,100000000000,51864332,9369921,3113820,48322656,915591,20],p [K,j,q,w,dh,b,h,c,d,e,bD,x,bQ,d7,dm,fz,V] [4212980,54854380,134311192,107687584,48322656,146154708,53847292,400,199957201980,100000000000,2421520,55201443,9369921,3113820,48322656,54285852,20],p [g,j,q,w,b,h,c,d,e,x,b7,A,eK,hH,lx,dx,V] [121076,2742719,5910182,7800512,8113113,1886987,20,9997860099,5000000000,3022828,5814727,263229,210649,1802795,155691,2013444,1],p [g,j,q,w,b,h,c,d,e,x,b7,A,hJ,hK,lz,dx,V] [121076,2742719,5910182,7800512,8113113,1886987,20,9997860099,5000000000,2520519,5814727,263229,2013444,210649,155691,2013444,1],p [g,j,q,w,b,h,c,d,e,x,b7,A,eK,hL,eR,dx,V] [121076,2742719,5910182,7800512,8113113,1886987,20,9997860099,5000000000,1596912,5814727,263229,210649,1802795,155691,2013444,1],p [j,q,w,b,h,c,bS,d,e,bD,x,A,eK,fz,lC,dx,V] [71275,3238738,5129068,8113113,1886987,20,2671444,9997860099,5000000000,121076,387032,263229,210649,592915,155691,677722,1],p [g,q,w,h,c,d,e,x,b7,i,d6,dr,b0,hG,r,wn,V] [484304,105127880,42410272,7627064,80,39991440396,20000000000,1020022,23417140,5215792,16186668,32610684,-16186668,8396121,842596,622764,4],p [g,K,q,w,b,h,c,d,e,i,b0,bB,fC,d5,wp,gN,V] [484304,842596,7533176,9957820,32452452,7547948,80,39991440396,20000000000,5136676,-5369184,-1782172,263229,622764,5369184,3586695,4],p [g,K,j,q,w,b,h,c,d,e,b7,d6,b0,fC,d5,j1,V] [2421520,4212980,6531724,134311192,107687584,97832052,5524636,400,199957201980,100000000000,51864332,48322656,-48322656,9369921,3113820,858669,20],p [g,K,j,q,w,b,c,d,e,x,b7,d6,b0,fC,d5,wq,V] [726456,1263894,3616908,45265530,33963666,26034834,120,59987160594,30000000000,1224412,17769154,16982883,-15601724,3225324,934146,1381159,6],p [g,j,q,w,b,h,c,d,e,x,b7,d6,b0,wr,r,bJ,V] [2421520,6531724,134311192,107687584,97832052,5524636,400,199957201980,100000000000,5043188,51864332,48322656,-48322656,9369921,4212980,3113820,20],p [g,K,j,q,w,b,h,c,d,e,b7,d6,b0,fE,d0,j1,V] [2421520,4212980,6531724,134311192,107687584,97832052,5524636,400,199957201980,100000000000,51864332,48322656,-48322656,9369921,3113820,801747,20],p [g,j,q,w,b,c,d,e,x,dg,b0,z,bB,eP,r,dT,V] [1452912,18828388,57383244,67927332,120001200,240,119974321188,60000000000,683174,14084240,42252720,25678812,55037068,-10532235,2527788,1868292,12],p [g,K,j,q,w,b,c,d,e,x,dg,b0,z,bB,e5,fd,V] [1452912,2527788,18828388,57383244,67927332,120001200,240,119974321188,60000000000,1214453,14084240,42252720,25678812,55037068,10532235,1868292,12],p [g,K,j,q,w,b,c,d,e,x,dg,b0,z,bB,d7,hP,V] [1452912,2527788,18828388,57383244,67927332,120001200,240,119974321188,60000000000,4273520,14084240,42252720,25678812,55037068,1868292,10532235,12],p [K,j,q,w,b,h,c,d,e,x,d6,b0,dy,bd,bJ,lD,V] [4212980,6531724,134311192,107687584,97832052,5524636,400,199957201980,100000000000,10687975,48322656,-48322656,-54285852,-2421520,3113820,9369921,20],p [j,q,w,b,h,c,d,e,x,d6,b0,dy,bd,bJ,ww,r,V] [6531724,134311192,107687584,97832052,5524636,400,199957201980,100000000000,5531034,48322656,-48322656,-54285852,-2421520,3113820,9369921,4212980,20],p [K,j,q,w,b,c,bg,x,dg,b0,z,dy,bd,bJ,es,d3,V] [2527788,10268784,6025620,76486936,120001200,240,8559604,553609,22643844,59371928,8559604,53584156,-1452912,1868292,10532235,60000000000,12],p [K,j,w,b,c,D,e,b0,z,dy,bd,bJ,es,lF,wA,gN,V] [11796344,107342320,316994216,560005600,1120,279940082772,59917228,23124972,15154984,164856432,-6780256,8718696,17199319,150929416,127804444,178472787,56],p [K,j,w,dh,b,c,D,e,b0,z,dy,bd,bJ,es,gP,wD,V] [12638940,320536064,113242536,85551724,600006000,1200,299935802970,64197030,70421200,113263536,267920780,-7264560,9341460,52661175,155972924,2768045,60],p [K,b,c,D,e,i,b0,z,dy,bd,bJ,es,gP,lF,j1,wE,V] [9268556,440004400,880,219952922178,47077822,205626264,109278694,30524896,138838758,-5327344,6850404,38618195,21720310,87558384,117302861,172909442,44],p [K,j,w,b,c,D,e,x,dg,b0,z,dy,bd,bJ,es,dC,V] [2527788,76211632,29671836,120001200,240,59987160594,12839406,553609,14084240,42252720,25678812,53584156,-1452912,1868292,10532235,19127748,12],p [K,q,w,b,c,D,e,x,i,dg,b0,dy,bd,bJ,es,gd,V] [2527788,6025620,86755720,120001200,240,59987160594,12839406,553609,32529236,39763052,93610344,53584156,-1452912,1868292,10532235,25678812,12],p [K,j,q,w,b,h,c,d,e,bD,x,d6,b0,e4,bJ,lG,V] [4212980,6531724,134311192,107687584,97832052,5524636,400,199957201980,100000000000,2421520,6332781,48322656,-48322656,-54285852,3113820,9369921,20],p [j,q,w,b,h,c,d,e,bD,x,d6,b0,e4,bJ,wF,r,V] [6531724,134311192,107687584,97832052,5524636,400,199957201980,100000000000,2421520,1175840,48322656,-48322656,-54285852,3113820,9369921,4212980,20],p [K,j,q,w,b,c,d,e,bD,x,dg,b0,z,e4,bJ,lH,V] [2527788,18828388,57383244,67927332,120001200,240,119974321188,60000000000,1452912,8709951,14084240,42252720,25678812,53584156,1868292,10532235,12],p [K,j,q,w,b,c,d,e,x,dg,d6,b0,z,gf,fB,bJ,V] [421298,797568,9563874,11321222,12978710,40,19995720198,10000000000,369732,1177125,3510745,20630,769057,189142,242152,311382,2],p [g,K,o,f,b,h,c,d,e,bg,x,b7,i,e2,gM,dm,bc] [900936,1401140,4204,44289496,45593956,16814304,80,40032327948,20000000000,15513644,3004648,16415580,15508840,99,1000816,15513644,4],p [g,K,o,f,b,h,c,d,e,bg,x,b7,i,bQ,d7,dm,bc] [900936,1401140,4204,44289496,45593956,16814304,80,40032327948,20000000000,15513644,2101,16415580,15508840,3002547,1000816,15513644,4],p [g,f,b,h,c,d,e,l,x,b7,i,A,r,hH,lx,dx,bc] [1351404,43170084,76147756,17464634,120,60032971972,30000000000,54291448,28752483,55650658,23269566,2501638,2101710,19392055,1501224,19392055,6],p [g,f,b,h,c,d,e,l,x,b7,i,A,hJ,hK,lz,dx,bc] [1351404,43170084,76147756,17464634,120,60032971972,30000000000,54291448,24072416,55650658,23269566,2501638,19392055,2101710,1501224,19392055,6]]
@[reducible] def c24:List FQ.C:=[p [g,f,b,h,c,d,e,l,x,b7,i,A,eK,hL,eR,dx,bc] [1351404,43170084,76147756,17464634,120,60032971972,30000000000,54291448,15188929,55650658,23269566,2501638,2101710,17290345,1501224,19392055,6],p [f,b,h,c,d,e,l,bD,x,i,be,bM,eK,fz,lC,dx,bc] [67492611,77398575,16213815,120,59981825280,30000000000,3144756,1351404,3753954,23269566,1250819,25573346,2101710,5855370,1501224,6605382,6],p [g,q,h,c,d,e,b1,t,O,i,da,dr,J,dz,r,wK,bc] [900936,134835688,31145452,80,40030377564,20000000000,14863516,1403142,46378132,31144448,15631404,74906380,-30494920,17983823,1401140,1000816,4],p [g,K,o,f,b,h,c,d,e,bg,x,b7,i,b0,fC,d5,bc] [900936,1401140,4204,44289496,45593956,16814304,80,40032327948,20000000000,15513644,1903,16415580,15508840,-15513644,3002547,1000816,4],p [g,o,f,b,h,c,d,e,b1,t,O,i,J,gb,r,j3,bc] [900936,4204,44289496,45593956,16814304,80,40032327948,20000000000,15513644,1402944,16415580,15508840,-15513644,3002547,1401140,1000816,4],p [g,K,o,f,b,h,c,d,e,bg,x,b7,i,b0,fE,d0,bc] [900936,1401140,4204,44289496,45593956,16814304,80,40032327948,20000000000,15513644,1705,16415580,15508840,-15513644,3002547,1000816,4],p [g,f,b,c,l,x,i,dg,b0,z,bx,bB,eP,r,dT,d3,bc] [900936,49898468,62408260,80,14212984,1802,22418472,4507274,13521822,15412061,1199077,28422564,-5404605,1401140,1000816,20000000000,4],p [g,o,f,b,c,D,e,x,b0,z,bB,eP,r,dT,gP,B,bc] [900936,8607616,41290852,62408260,80,19992893508,7106492,1802,6905428,21118412,28422564,-5404605,1401140,1000816,6905428,13806052,4],p [g,f,b,c,D,x,i,b0,z,bB,eP,r,dT,bs,gc,br,bc] [900936,49898468,62408260,80,20000000000,1802,15513044,6905428,28023840,28422564,-5404605,1401140,1000816,-29328704,6905428,14212984,4],p [g,f,b6,b,c,D,e,t,bw,J,bj,eN,r,wL,dC,B,bc] [2702808,120170440,21319476,187224780,240,59978680524,21319476,5406,42035760,104787804,85267692,-16213815,4203420,3002448,29524964,324364064,12],p [g,f,b,c,D,e,x,i,dg,b0,bB,eP,r,dT,gd,fu,bc] [900936,61757283,62408260,80,19992893508,7106492,1802,86420885,21118412,49142252,28422564,-5404605,1401140,1000816,14212984,11858815,4],p [g,K,f,b,c,l,x,i,dg,b0,z,bx,bB,e5,fd,d3,bc] [900936,1401140,49898468,62408260,80,14212984,2003,22418472,4507274,13521822,15412061,1199077,28422564,5404605,1000816,20000000000,4],p [g,K,o,f,b,c,D,e,x,b0,z,bB,e5,fd,gP,B,bc] [900936,1401140,8607616,41290852,62408260,80,19992893508,7106492,2003,6905428,21118412,28422564,5404605,1000816,6905428,13806052,4],p [g,K,f,b,c,D,x,i,b0,z,bB,e5,fd,bs,gc,br,bc] [900936,1401140,49898468,62408260,80,20000000000,2003,15513044,6905428,28023840,28422564,5404605,1000816,-29328704,6905428,14212984,4],p [g,K,f,dh,b,c,D,e,x,dg,b0,bB,e5,fd,dC,B,bc] [2702808,4203420,120170440,21319476,187224780,240,59978680524,21319476,6009,42035760,104787804,85267692,16213815,3002448,29524964,324364064,12],p [g,K,f,b,c,D,e,x,i,dg,b0,bB,e5,fd,gd,fu,bc] [900936,1401140,61757283,62408260,80,19992893508,7106492,2003,86420885,21118412,49142252,28422564,5404605,1000816,14212984,11858815,4],p [K,o,f,b,h,c,d,e,bg,x,i,b0,dy,bd,bJ,lD,bc] [1401140,4204,44289496,45593956,16814304,80,40032327948,20000000000,15513644,3206521,15508840,-15513644,-17316516,-900936,1000816,3002547,4],p [o,f,b,h,c,d,e,b1,t,i,J,dR,bd,j3,gJ,r,bc] [4204,44289496,45593956,16814304,80,40032327948,20000000000,15513644,1605114,15508840,-15513644,-17316516,-900936,1000816,3002547,1401140,4],p [K,o,f,b,c,d,e,x,dg,b0,z,dy,bd,bJ,es,B,bc] [1401140,22418472,27479996,62408260,80,39985787016,20000000000,3811,6905428,20716284,14212984,27521628,-900936,1000816,5404605,41427764,4],p [K,f,b,c,D,x,i,b0,z,dy,bd,bJ,es,bs,gc,br,bc] [1401140,49898468,62408260,80,20000000000,3811,15513044,6905428,28023840,27521628,-900936,1000816,5404605,-29328704,6905428,14212984,4],p [K,o,f,b,h,c,d,e,bg,bD,x,i,b0,e4,bJ,lG,bc] [1401140,4204,44289496,45593956,16814304,80,40032327948,20000000000,15513644,900936,1606819,15508840,-15513644,-17316516,1000816,3002547,4],p [f,b,h,c,d,e,b1,bC,t,i,bw,z,e6,j3,ln,r,bc] [188808982,217278370,32354670,320,160012978380,80000000000,23276772,3603744,21648,69811100,7758924,42653062,23807392,4003264,-5441085,5604560,16],p [K,o,f,b,h,c,d,e,bg,x,i,b0,z,gf,fB,bJ,bc] [700570,4005498,19142201,25799525,5404605,40,20004153786,10000000000,3753426,404070,3751024,-3753426,5004245,200998,450468,500408,2],p [bV,e,d,lQ,wX,h,f,b,dH,i,o,b6,A,r,g,c,U] [80695214888,2000000120000,3929699914640,4973999440,19315060821,84220161208,298118836192,227819150832,19315060821,154519786568,91180559132,77260243284,59796774596,7264849160,6012226040,2000,20],p [bV,wZ,e,d,gU,lR,h,f,b,dH,i,o,b6,A,g,c,U] [80695214888,19315060821,2000000120000,3929699914640,7264849160,4973999440,84220161208,298118836192,227819150832,19315060821,154519786568,91180559132,77260243284,59796774596,6012226040,2000,20],p [bV,x1,j5,e,d,gU,h,f,b,dH,i,o,b6,A,g,c,U] [80695214888,19315060821,4973999440,2000000120000,3929699914640,7264849160,84220161208,298118836192,227819150832,19315060821,154519786568,91180559132,77260243284,59796774596,6012226040,2000,20],p [j4,e,d,x4,dS,x5,h,f,b,dH,i,o,b6,A,r,c,U] [86707440928,2000000120000,3929699914640,4973999440,6012226040,4393062501,84220161208,298118836192,227819150832,19315060821,154519786568,91180559132,77260243284,59796774596,2871786659,2000,20],p [eT,bY,xr,ev,D,bw,J,i,b,hD,e,fx,q,r,g,c,U] [-73470272141,224505865624,250423669436,1989599776,785939982928,111547943548,320583765572,209828081828,124815724816,14060065072,14060065072,14060065072,13267909268,2905939664,2404890416,800,8],p [eS,xt,bY,eU,D,bw,J,bp,i,b,e,hD,fx,q,g,c,U] [73470272141,250423669436,224505865624,1989599776,785939982928,111547943548,320583765572,2905939664,209828081828,124815724816,14060065072,14060065072,14060065072,13267909268,2404890416,800,8],p [g,j,f,b,h,c,d,e,l,b1,dq,A,r,xM,q2,dH,b2] [4610578540,84019934060,143995823592,228017537816,84021774224,320240,4239335348728,2000000120000,77656317252,77657017252,82519312304,60413738828,7001808160,19414254313,4976401060,19414254313,20],p [g,j,f,b,h,c,d,e,l,b1,dq,A,xP,h1,q3,dH,b2] [4610578540,84019934060,143995823592,228017537816,84021774224,320240,4239335348728,2000000120000,77656317252,77657017252,82519312304,60413738828,19414254313,7001808160,4976401060,19414254313,20],p [g,j,f,b,h,c,d,e,l,b1,dq,A,xR,h1,h2,dH,b2] [4610578540,84019934060,143995823592,228017537816,84021774224,320240,4239335348728,2000000120000,77656317252,77657017252,82519312304,60413738828,19414254313,7001808160,4976401060,19414254313,20]]
@[reducible] def c25:List FQ.C:=[p [j,f,b,h,c,d,e,l,b1,dW,A,r,xT,q5,xU,dH,b2] [84019934060,143995823592,228017537816,84021774224,320240,4239335348728,2000000120000,77656317252,77657017252,4610578540,60413738828,2516757027,4485051133,87129890844,4976401060,19414254313,20],p [bA,f,b,c,D,e,lj,fx,bw,J,eV,bd,dA,fP,hA,B,b2] [12603254688,175171812340,561670761672,576432,3535837181748,64163034252,72564107576,72564107576,117631588012,297132803108,246470712756,-8299041372,8957521908,48433414329,16802146648,867718629872,36]]
@[reducible] def c26:List FQ.C:=[p [c,j,f,q,g,b,h,N,d,W,bv,d2,be,b6,jz,jA,fZ,bb] [5484052,41704244,11355626,1560184,21389836,143827782,11560006,80,39896470272,19950363920,24818040,71351764,26962098,2981108,11551969,304660,11551969,4],p [c,j,w,b,h,N,d1,d,W,l,d2,A,b6,jz,jA,fs,bb] [8226078,62556366,11835228,198402464,34679218,120,37227060,59922945656,29925545880,78240248,50535158,34678418,4471662,20532785,456990,20532785,6],p [c,j,f,q,g,b,h,N,d,W,bv,d2,be,jB,f4,hg,fZ,bb] [5484052,41704244,11355626,1560184,21389836,143827782,11560006,80,39896470272,19950363920,24818040,71351764,26962098,11551969,2981108,304660,11551969,4],p [c,j,w,b,h,N,d1,d,W,l,d2,A,jB,f4,hg,fs,bb] [8226078,62556366,11835228,198402464,34679218,120,37227060,59922945656,29925545880,78240248,50535158,34678418,20532785,4471662,456990,20532785,6],p [c,j,f,q,g,b,h,N,d,W,bv,d2,be,hh,f4,g0,fZ,bb] [5484052,41704244,11355626,1560184,21389836,143827782,11560006,80,39896470272,19950363920,24818040,71351764,26962098,11551969,2981108,304660,11551969,4],p [c,j,b,N,d1,d,W,d2,A,hh,f4,g0,fs,B,jC,rc,bb] [2742026,20852122,77693894,40,12409020,19948235136,9975181960,55193858,-7614930,16431463,1490554,152330,16431463,76264116,3945076,30734142,2],p [c,j,w,b,h,N,y,bv,d2,A,hh,f4,g0,fs,bs,eB,br,bb] [8226078,62556366,11835228,198402464,34679218,120,29925545880,37227060,199443398,34678418,57759845,4471662,456990,57759845,78240248,37227060,6386352,6],p [j,f,b,h,N,d1,bS,d,W,bv,ea,be,bM,jD,ec,ed,fZ,bb] [13167362,12972527,71913891,5780003,40,3400204,7684760,19948235136,9975181960,9008816,2742026,8782675,9006702,1490554,10227664,152330,2252204,2],p [j,w,b,h,N,d1,d,W,l,ea,A,jD,ec,ed,fs,re,bb] [62556366,11835228,198402464,34679218,120,37227060,59922945656,29925545880,78240248,8226078,34678418,4471662,3656544,456990,20532785,13776173,6],p [j,f,b,h,N,d1,d,W,l,be,bM,ec,ed,f5,f6,fS,bb] [62556366,11891133,215741673,17340009,120,37227060,59852649744,29925545880,7944336,17339209,41065570,3656544,456990,4471662,2284950,-8226078,6],p [f,bk,b,N,d1,bS,d,W,A,ed,f5,f6,ft,f1,B,fg,bb] [49294389,23933820,116540841,60,18613530,31278183,29922352704,14962772940,-17340009,228495,2235831,1142475,-457259,1371013,114396174,52018827,3],p [j,q,b,h,N,bS,d,W,A,ed,f5,f6,ft,f1,h6,ey,bb] [50721138,117293448,146560233,86521449,120,11835228,59844705408,29925545880,138362880,456990,4471662,2284950,-914518,2742026,155526693,37227060,6],p [j,b,h,N,fY,d1,d,W,bv,A,ed,f5,f6,ft,f1,B,eW,bb] [62556366,198402464,34679218,120,11835228,45924617,59844705408,29925545880,11835228,34678418,456990,4471662,2284950,-914518,2742026,90075476,20532785,6],p [j,f,b,h,N,y,bv,A,ed,f5,f6,ft,f1,bs,eB,br,eC,bb] [31278183,51842231,99201232,17339609,60,14962772940,18613530,17339209,228495,2235831,1142475,-457259,1371013,45037738,18613530,3193176,57759845,3],p [j,f,b,h,N,d1,d,W,l,ea,A,bM,ed,f5,f6,jE,bb] [31278183,14615171,99201232,17339609,60,18613530,29926324872,14962772940,3972168,2284767,17339209,20532785,228495,2235831,1142475,1828272,3],p [c,f,b,N,y,W,ds,b5,dk,du,b6,ee,B,rw,ey,rx,ry,bb] [466144420,597151864,13207961980,6800,1695599986560,180946640,2968711300,6759691220,3434976220,-635337615,253394180,25896100,12964899720,14403736,2109533400,14403736,2218461360,340],p [g,j,f,b,h,c,d,e,l,b1,t,O,A,r,eF,F,dK,bl] [19220920,25492405,39274156,58825888,19552987,9226020,50064190664,25000000000,22315841,22321836,6813278,15469047,8392444,1527520,5580459,1537655,5580459,5],p [g,j,f,b,h,c,d,e,l,b1,t,O,A,eG,eH,tT,dK,bl] [19220920,25492405,39274156,58825888,19552987,9226020,50064190664,25000000000,22315841,22321836,7363169,15469047,8392444,5580459,1527520,1537655,5580459,5],p [g,j,f,b,h,c,d,e,l,b1,t,O,be,df,eJ,tU,dK,bl] [19220920,25492405,35077934,63022110,15356765,9226020,50064190664,25000000000,22315841,22321836,12546295,15469047,4196222,1527520,4052939,1537655,5580459,5],p [j,f,b,h,c,d,e,l,b1,bC,t,be,bM,df,eM,tW,dK,bl] [15295443,23393070,37813266,9214059,5535612,30029129160,15000000000,11043195,11046792,11532552,16103286,1735630,3910516,916512,16121361,922593,2761698,3],p [g,f,b,c,D,e,lj,fx,bP,bw,J,w3,w4,r,w5,hA,B,bl] [69195312,95153686,282163950,33213672,89954836767,45163233,56201132,56201132,619608,47621062,108737852,132020106,-27642177,5499072,5535558,22075798,420182852,18],p [g,M,F,o,f,b,h,c,d,e,bF,t,O,i,e2,eh,dU,bm] [11893240,2477340,4954680,410224,201057832,222872368,89168932,13634920,200156542328,100000000000,67373396,26264732,74312912,67349376,8422441,5943580,67373396,20],p [g,M,F,o,f,b,h,c,d,e,bF,t,O,i,fb,b8,dU,bm] [11893240,2477340,4954680,410224,201057832,222872368,89168932,13634920,200156542328,100000000000,67373396,11898711,74312912,67349376,14366021,5943580,67373396,20],p [g,F,f,b,h,c,d,e,bF,t,O,i,eQ,dz,r,b8,dU,bm] [2378648,990936,40580768,44615496,17792764,2726984,40030939264,20000000000,13351612,2006,14616448,13757032,205112,2852693,495468,1188716,13351612,4],p [g,f,b,h,c,d,e,l,t,O,i,A,r,dM,eF,gm,dc,bm] [3567972,40228398,73599050,20013340,4090476,60033364952,30000000000,47038310,23781183,49243232,20327880,3764546,743202,1486404,15356945,1783074,16843349,6],p [g,f,b,h,c,d,e,l,t,O,i,A,eG,eH,N,gr,dc,bm] [3567972,40228398,73599050,20013340,4090476,60033364952,30000000000,47038310,18826012,49243232,20327880,3764546,16843349,743202,1486404,1783074,16843349,6],p [g,f,b,h,c,d,e,l,t,O,i,A,df,dM,eJ,el,dc,bm] [3567972,40228398,73599050,20013340,4090476,60033364952,30000000000,47038310,12384437,49243232,20327880,3764546,743202,1486404,14613743,1783074,16843349,6],p [f,b,h,c,d,e,l,bC,t,i,A,bM,df,dM,eM,gy,dc,bm] [31161794,36799525,10006670,2045238,29994587286,15000000000,1423965,1783986,3195759,10163940,1882273,11047595,371601,743202,4310412,891537,2897877,3],p [g,F,q,b4,h,c,d,e,t,O,i,dd,dr,b9,dz,r,b8,bm] [2378648,990936,127384172,11334248,18503788,2726984,39990884428,20000000000,2006,43151944,41171280,27619360,70723404,-27619360,17017885,495468,1188716,4],p [g,M,F,o,f,b,h,c,d,e,bF,t,O,i,b9,gz,gA,bm] [11893240,2477340,4954680,410224,201057832,222872368,89168932,13634920,200156542328,100000000000,67373396,997409,74312912,67349376,-67373396,14366021,5943580,20],p [g,o,f,b,h,c,d,e,bg,bP,dn,i,b0,lk,r,dL,gB,bm] [11893240,410224,201057832,222872368,89168932,13634920,200156542328,100000000000,67373396,6988,74312912,67349376,-67373396,14366021,2477340,4954680,5943580,20],p [g,M,o,f,b,h,c,d,e,bF,t,O,i,b9,gC,N,em,bm] [11893240,2477340,410224,201057832,222872368,89168932,13634920,200156542328,100000000000,67373396,5467,74312912,67349376,-67373396,14366021,4954680,5943580,20]]
@[reducible] def c27:List FQ.C:=[p [g,M,F,o,f,b,c,D,e,t,b9,z,bj,bU,b8,gD,B,bm] [7135944,1486404,2972808,9744652,128969968,187224780,8180952,59986326642,13673358,6017,30911108,58257824,98082544,18131067,3566148,30911108,61807804,12],p [g,M,F,f,b,c,D,t,i,b9,z,bj,bU,b8,bs,gE,br,bm] [7135944,1486404,2972808,138714620,187224780,8180952,60000000000,6017,40655760,30911108,89168932,98082544,18131067,3566148,-102492388,30911108,27346716,12],p [g,M,F,f,gF,b,c,D,e,t,dp,b9,bj,bU,b8,dC,B,bm] [21407832,4459212,8918424,330903634,41020074,561674340,24542856,179958979926,41020074,18051,133753398,360240120,294247632,54393201,10698444,85240226,969757526,36],p [g,M,F,o,f,b,c,D,e,t,dp,b9,bj,bU,b8,gG,B,bm] [7135944,1486404,2972808,126260300,12454320,187224780,8180952,59986326642,13673358,6017,58257824,147426756,98082544,18131067,3566148,27346716,294839100,12],p [M,F,o,f,b,h,c,d,e,bF,t,i,b9,dR,bd,bG,hQ,bm] [2477340,4954680,410224,201057832,222872368,89168932,13634920,200156542328,100000000000,67373396,18844255,67349376,-67373396,-86206152,-11893240,5943580,14366021,20],p [F,o,f,b,h,c,d,e,bF,t,i,b9,dR,bd,bG,gJ,r,bm] [4954680,410224,201057832,222872368,89168932,13634920,200156542328,100000000000,67373396,6955574,67349376,-67373396,-86206152,-11893240,5943580,14366021,2477340,20],p [M,F,o,f,b,h,c,d,e,bF,bC,t,i,b9,e6,bG,hS,bm] [2477340,4954680,410224,201057832,222872368,89168932,13634920,200156542328,100000000000,67373396,11893240,6961041,67349376,-67373396,-86206152,5943580,14366021,20],p [o,f,b,h,c,d,e,bg,fc,bP,i,b0,z,ll,gB,r,dL,bm] [11615884,51697737,75481323,18131067,4090476,60012484248,30000000000,8719202,3567972,8112,8711996,-8719202,14366021,-2876212,1783074,743202,1486404,6],p [M,F,o,f,b,h,c,d,e,bF,bC,t,i,b9,z,gK,bG,bm] [743202,1486404,11615884,51697737,75481323,18131067,4090476,60012484248,30000000000,8719202,691760,3530930,8711996,-8719202,14366021,2876212,1783074,6],p [g,M,F,o,f,b,h,c,d,e,bF,t,O,i,e2,eh,dU,bt] [5947070,1238620,2477520,27506068,100528534,111436086,44584564,7429010,100078271056,50000000000,33686492,13132414,37156274,33674502,4211337,2971700,33686492,10],p [g,F,o,f,b,h,c,d,e,bF,t,i,eQ,dz,r,b8,dU,bt] [7136484,2973024,18144772,187515534,141154558,46070222,8914812,120027043974,60000000000,18130026,5952,92428186,37156274,4904017,1486344,3566040,18130026,12],p [g,f,b,h,c,d,e,l,t,O,i,A,r,dM,eF,gm,dc,bt] [1784121,28304433,36799475,10006720,2228703,30008492198,15000000000,15328724,11890560,24621479,18354171,1882346,371586,743256,7678367,891510,8421623,3],p [g,f,b,h,c,d,e,l,t,O,i,A,eG,eH,N,gr,dc,bt] [1784121,28304433,36799475,10006720,2228703,30008492198,15000000000,15328724,9412915,24621479,18354171,1882346,8421623,371586,743256,891510,8421623,3],p [g,f,b,h,c,d,e,l,t,O,i,A,df,dM,eJ,el,dc,bt] [1784121,28304433,36799475,10006720,2228703,30008492198,15000000000,15328724,6192098,24621479,18354171,1882346,371586,743256,7306781,891510,8421623,3],p [o,f,b,h,c,d,e,bC,t,i,A,bM,df,dM,eM,gy,dc,bt] [6766320,32585635,36799475,10006720,2228703,29993163474,15000000000,1784121,3195873,11587851,1882346,11047522,371586,743256,4310556,891510,2897862,3],p [g,F,q,b4,h,c,d,e,t,O,i,dd,dr,b9,dz,r,b8,bt] [3568242,1486512,232027260,25191450,30485912,4457406,59986326948,30000000000,2976,70187902,80867306,44158964,119735344,-44158964,28256891,743172,1783020,6],p [g,M,F,o,f,b,h,c,d,e,bF,t,O,i,b9,gz,gA,bt] [5947070,1238620,2477520,27506068,100528534,111436086,44584564,7429010,100078271056,50000000000,33686492,498403,37156274,33674502,-33686492,7183037,2971700,10],p [g,o,f,b,h,c,d,e,bg,bP,dn,i,b0,lk,r,dL,gB,bt] [5947070,27506068,100528534,111436086,44584564,7429010,100078271056,50000000000,33686492,3206,37156274,33674502,-33686492,7183037,1238620,2477520,2971700,10],p [g,M,o,f,b,h,c,d,e,bF,t,O,i,b9,gC,N,em,bt] [5947070,1238620,27506068,100528534,111436086,44584564,7429010,100078271056,50000000000,33686492,2469,37156274,33674502,-33686492,7183037,2477520,2971700,10],p [g,M,F,f,b,c,l,t,i,dp,b9,z,bx,bj,bU,b8,d3,bt] [3568242,743172,1486512,85737674,93612390,4457406,13673052,2975,52164098,2010660,6031980,20395600,6722548,49041538,9065547,1783020,30000000000,6],p [g,M,F,f,b,c,D,t,i,b9,z,bj,bU,b8,bs,gE,br,bt] [3568242,743172,1486512,85737674,93612390,4457406,30000000000,2975,36708342,15455756,44584564,49041538,9065547,1783020,-67627048,15455756,13673052,6],p [g,M,F,f,gF,b,c,D,e,t,dp,b9,bj,bU,b8,dC,B,bt] [10704726,2229516,4459536,198212398,20509578,280837170,13372218,89979490422,20509578,8925,66876846,180120960,147124614,27196641,5349060,59000624,501259274,18],p [g,M,F,o,f,b,c,D,e,t,dp,b9,bj,bU,b8,gG,B,bt] [3568242,743172,1486512,79510202,6227472,93612390,4457406,29993163474,6836526,2975,29128808,73713372,49041538,9065547,1783020,13673052,147419550,6],p [M,F,o,f,b,h,c,d,e,bF,t,i,b9,dR,bd,bG,hQ,bt] [1238620,2477520,27506068,100528534,111436086,44584564,7429010,100078271056,50000000000,33686492,9422295,33674502,-33686492,-43103344,-5947070,2971700,7183037,10],p [F,o,f,b,h,c,d,e,bF,t,i,b9,dR,bd,bG,gJ,r,bt] [2477520,27506068,100528534,111436086,44584564,7429010,100078271056,50000000000,33686492,3477878,33674502,-33686492,-43103344,-5947070,2971700,7183037,1238620,10],p [M,F,o,f,b,h,c,d,e,bF,bC,t,i,b9,e6,bG,hS,bt] [1238620,2477520,27506068,100528534,111436086,44584564,7429010,100078271056,50000000000,33686492,5947070,3480347,33674502,-33686492,-43103344,2971700,7183037,10],p [o,f,b,h,c,d,e,bg,fc,bP,i,b0,z,ll,gB,r,dL,bt] [13998250,25848738,37740648,9065547,2228703,30006242028,15000000000,4359518,1784121,4035,4355921,-4359518,7183037,-1438144,891510,371586,743256,3],p [M,F,o,f,b,h,c,d,e,bF,bC,t,i,b9,z,gK,bG,bt] [371586,743256,13998250,25848738,37740648,9065547,2228703,30006242028,15000000000,4359518,345977,1765481,4355921,-4359518,7183037,1438144,891510,3],p [g,M,F,o,f,b,h,c,d,e,bF,t,O,i,e2,eh,dU,bn] [65246300,13592780,27185540,21028,1135497544,766187476,489342784,74845600,200859071176,100000000000,369728392,144094344,407794164,369704372,46215917,32622660,369728392,20],p [g,M,F,o,f,b,h,c,d,e,bF,t,O,i,fb,b8,dU,bn] [65246300,13592780,27185540,21028,1135497544,766187476,489342784,74845600,200859071176,100000000000,369728392,65255767,407794164,369704372,78838577,32622660,369728392,20],p [g,F,f,b,h,c,d,e,bF,t,O,i,eQ,dz,r,b8,dU,bn] [6524630,2718554,113559217,76619799,48933227,7484560,20085897655,10000000000,36969685,997,40773108,36977797,5257,7883332,1359278,3262266,36969685,2],p [g,f,b,h,c,d,e,l,t,O,i,A,r,dM,eF,gm,dc,bn] [9786945,114868527,133414541,54914998,11226840,30091884683,15000000000,129401783,65247327,135114803,55458810,10330307,2038917,4077831,42138218,4893399,46216049,3]]
@[reducible] def c28:List FQ.C:=[p [g,f,b,h,c,d,e,l,t,O,i,A,eG,eH,N,gr,dc,bn] [9786945,114868527,133414541,54914998,11226840,30091884683,15000000000,129401783,51653938,135114803,55458810,10330307,46216049,2038917,4077831,4893399,46216049,3],p [g,f,b,h,c,d,e,l,t,O,i,A,df,dM,eJ,el,dc,bn] [9786945,114868527,133414541,54914998,11226840,30091884683,15000000000,129401783,33982715,135114803,55458810,10330307,2038917,4077831,40099301,4893399,46216049,3],p [f,b,h,c,d,e,l,bC,t,i,A,bM,df,dM,eM,gy,dc,bn] [175493533,133414541,54914998,11226840,29970634671,15000000000,8151771,9786945,17535150,55458810,10330307,60625006,2038917,4077831,23651736,4893399,15903546,3],p [g,M,F,o,f,b,h,c,d,e,t,O,i,dd,b9,gz,gA,bn] [65246300,13592780,27185540,21028,1505225936,396459084,119614392,74845600,199749886000,100000000000,5446593,407794164,739432764,369728392,-369728392,78838577,32622660,20],p [g,o,f,b,h,c,d,e,t,O,i,dd,b9,gb,r,hW,bG,bn] [65246300,21028,1505225936,396459084,119614392,74845600,199749886000,100000000000,8996,407794164,739432764,369728392,-369728392,78838577,13592780,27185540,32622660,20],p [g,M,o,f,b,h,c,d,e,t,O,i,dd,b9,gC,N,em,bn] [65246300,13592780,21028,1505225936,396459084,119614392,74845600,199749886000,100000000000,8499,407794164,739432764,369728392,-369728392,78838577,27185540,32622660,20],p [g,M,F,o,f,b,c,D,e,t,b9,z,bj,bU,b8,gD,B,bn] [39147780,8155668,16311324,52198048,726981652,753318156,44907360,59924965800,75034200,5975,169637192,319705592,538271956,99499689,19573596,169637192,339259972,12],p [g,M,F,f,b,c,D,t,i,b9,z,bj,bU,b8,bs,gE,br,bn] [39147780,8155668,16311324,779179700,753318156,44907360,60000000000,5975,221835240,169637192,489342784,538271956,99499689,19573596,-561124036,169637192,150068400,12],p [g,M,F,f,gF,b,c,D,e,t,dp,b9,bj,bU,b8,dC,B,bn] [117443340,24467004,48933972,1871032468,225102600,2259954468,134722080,179774897400,225102600,17925,734014176,1976939928,1614815868,298499067,58720788,466506632,5320753652,36],p [g,M,F,o,f,b,c,D,e,t,dp,b9,bj,bU,b8,gG,B,bn] [39147780,8155668,16311324,691609232,87570468,753318156,44907360,59924965800,75034200,5975,319705592,809048376,538271956,99499689,19573596,150068400,1618082340,12],p [M,F,o,f,b,h,c,d,e,t,i,dd,b9,dR,bd,bG,hQ,bn] [13592780,27185540,21028,1505225936,396459084,119614392,74845600,199749886000,100000000000,103324555,739432764,369728392,-369728392,-473040464,-65246300,32622660,78838577,20],p [F,o,f,b,h,c,d,e,t,i,dd,b9,dR,bd,bG,gJ,r,bn] [27185540,21028,1505225936,396459084,119614392,74845600,199749886000,100000000000,38078758,739432764,369728392,-369728392,-473040464,-65246300,32622660,78838577,13592780,20],p [M,F,o,f,b,h,c,d,e,bC,t,i,dd,b9,e6,bG,hS,bn] [13592780,27185540,21028,1505225936,396459084,119614392,74845600,199749886000,100000000000,65246300,38087257,739432764,369728392,-369728392,-473040464,32622660,78838577,20],p [o,f,b,h,c,d,e,bC,t,dp,dd,z,e6,bG,ln,r,hW,bn] [887360176,2059733442,2504339430,508904370,179629440,479399726400,240000000000,156591120,64800,4804,14412,1109163558,639379952,78294384,-143539365,32622672,65245296,48],p [M,F,f,b,h,c,d,e,bC,t,i,dp,dd,b9,z,gK,bG,bn] [12233502,24466986,1244351414,656396614,123417514,67361040,179774897400,90000000000,11410422,57946308,539372998,31538585,175081553,-80465798,173438561,47311248,29360394,18],p [g,M,F,o,f,b,h,c,d,e,bF,t,O,i,e2,eh,dU,bz] [600000200,2718580,5437100,8092,227099548,153237504,97868548,1551732,40171814240,20000000000,73945692,28818844,81558792,73940896,9243181,6524528,73945692,4],p [g,F,f,b,h,c,d,e,bF,t,O,i,eQ,dz,r,b8,dU,bz] [300000100,2718550,113567981,76620775,48932251,775866,20085888913,10000000000,36966777,1003,40767258,36984609,10115,7882843,1359290,3262264,36966777,2],p [g,f,b,h,c,d,e,l,t,O,i,A,r,dM,eF,gm,dc,bz] [300000100,76580974,88943034,36609992,775866,20061254510,10000000000,86265928,43498213,90076524,36974494,6886854,1359290,2718550,28092155,3262264,30810705,2],p [g,f,b,h,c,d,e,l,t,O,i,A,eG,eH,N,gr,dc,bz] [300000100,76580974,88943034,36609992,775866,20061254510,10000000000,86265928,34435958,90076524,36974494,6886854,30810705,1359290,2718550,3262264,30810705,2],p [g,f,b,h,c,d,e,l,t,O,i,A,df,dM,eJ,el,dc,bz] [300000100,76580974,88943034,36609992,775866,20061254510,10000000000,86265928,22655123,90076524,36974494,6886854,1359290,2718550,26732865,3262264,30810705,2],p [f,b,h,c,d,e,l,bC,t,i,A,bM,df,dM,eM,gy,dc,bz] [58498824,44471517,18304996,387933,9990210581,5000000000,2716290,150000050,152582767,18487247,3443427,20208337,679645,1359275,154621638,1631132,5301184,1],p [g,M,F,o,f,b,h,c,d,e,t,O,i,dd,b9,gz,gA,bz] [600000200,2718580,5437100,8092,301045240,79291812,23922856,1551732,39949977164,20000000000,1089301,81558792,147886588,73945692,-73945692,15767709,6524528,4],p [g,o,f,b,h,c,d,e,t,O,i,dd,b9,gb,r,hW,bG,bz] [600000200,8092,301045240,79291812,23922856,1551732,39949977164,20000000000,1800,81558792,147886588,73945692,-73945692,15767709,2718580,5437100,6524528,4],p [g,M,o,f,b,h,c,d,e,t,O,i,dd,b9,gC,N,em,bz] [600000200,2718580,8092,301045240,79291812,23922856,1551732,39949977164,20000000000,1667,81558792,147886588,73945692,-73945692,15767709,5437100,6524528,4],p [g,M,F,o,f,b,c,D,e,t,b9,z,bj,bU,b8,gD,B,bz] [1800000600,8155740,16311300,52209848,726981620,753318156,4655196,59924965746,75034254,6013,169637116,319705624,538272008,99499695,19573584,169637116,339259844,12],p [g,M,F,f,b,c,D,t,i,b9,z,bj,bU,b8,bs,gE,br,bz] [1800000600,8155740,16311300,779191468,753318156,4655196,60000000000,6013,221846964,169637116,489342740,538272008,99499695,19573584,-561135584,169637116,150068508,12],p [g,M,F,f,gF,b,c,D,e,t,dp,b9,bj,bU,b8,dC,B,bz] [5400001800,24467220,48933900,1871056070,225102762,2259954468,13965588,179774897238,225102762,18039,734014110,1976939568,1614816024,298499085,58720752,466518334,5320765354,36],p [g,M,F,o,f,b,c,D,e,t,dp,b9,bj,bU,b8,gG,B,bz] [1800000600,8155740,16311300,691621096,87570372,753318156,4655196,59924965746,75034254,6013,319705624,809048364,538272008,99499695,19573584,150068508,1618082340,12],p [M,F,f,b,h,c,d,e,bF,t,i,dp,b9,z,dR,bd,bG,bz] [4077870,8155650,356429169,277159383,99499695,2327598,60100050339,30000000000,58361531,1752430878,121437311,10513829,-26820044,57810887,-896196816,-900000300,9786792,6],p [M,F,f,b,h,c,d,e,bF,bC,t,i,dp,b9,z,e6,bG,bz] [4077870,8155650,356429169,277159383,99499695,2327598,60100050339,30000000000,58361531,900000300,1748627394,121437311,10513829,-26820044,57810887,-896196816,9786792,6],p [M,F,f,b,h,c,d,e,bC,t,i,dp,dd,b9,z,gK,bG,bz] [4077870,8155650,414790700,218797852,41138164,2327598,59924965746,30000000000,3803484,3541021026,179798842,10513829,58361531,-26820044,57810887,896196816,9786792,6],p [g,j,q,b6,b,h,c,d,e,t,O,i,A,df,eF,lw,dK,V] [605380,40635491,33577798,12080664,36538677,13461823,100,49989300495,25000000000,6053642,12966083,26921896,9369921,1053245,1966921,778455,3020166,5]]
@[reducible] def c29:List FQ.C:=[p [g,j,q,w,b6,b,h,c,d,e,t,O,A,eG,eH,ly,dK,V] [605380,13713595,33577798,26921896,12080664,36538677,13461823,100,49989300495,25000000000,10589151,12966083,9369921,3020166,1053245,778455,3020166,5],p [g,j,q,w,b6,b,h,c,d,e,t,O,A,df,eJ,lA,dK,V] [605380,13713595,33577798,26921896,12080664,36538677,13461823,100,49989300495,25000000000,13018170,12966083,9369921,1053245,1966921,778455,3020166,5],p [j,q,w,b6,b,h,c,d,e,bC,t,A,r,df,eM,lB,dK,V] [13713595,33577798,26921896,12080664,36538677,13461823,100,49989300495,25000000000,605380,23517380,9369921,368444,684801,13571463,778455,3020166,5],p [g,K,j,q,w,c,d,e,ws,wt,d6,b0,bB,fE,d0,wu,gN,V] [484304,842596,37124384,82246688,39999000,80,39991440396,20000000000,17356556,17356556,20000200,-37356756,-19603608,6489355,622764,46153708,13685763,4],p [g,o,f,b,h,c,d,e,b1,t,O,i,be,r,eF,lw,dK,bc] [900936,4204,38284402,51599050,10809210,80,40032327948,20000000000,15513644,7533089,16415580,15508840,6005094,1401140,3878411,1000816,3878411,4],p [g,o,f,b,h,c,d,e,b1,t,O,i,be,eG,eH,ly,dK,bc] [900936,4204,38284402,51599050,10809210,80,40032327948,20000000000,15513644,13462670,16415580,15508840,6005094,3878411,1401140,1000816,3878411,4],p [g,o,f,b,h,c,d,e,b1,t,O,i,be,df,eJ,lA,dK,bc] [900936,4204,38284402,51599050,10809210,80,40032327948,20000000000,15513644,16589971,16415580,15508840,6005094,1401140,2477271,1000816,3878411,4],p [f,b6,b,h,c,d,e,b1,bC,t,i,be,r,df,eM,lB,dK,bc] [38288606,4204,51599050,10809210,80,40032315336,20000000000,15509440,900936,29853685,15513044,6005094,525177,875963,17316516,1000816,3878411,4]]
@[reducible] def c30:List FQ.C:=[p [g,o,f,b,h,c,d,e,bg,bP,dn,i,be,r,dL,gk,gl,db,bm] [11893240,410224,172325790,251604410,60436890,13634920,200156542328,100000000000,67373396,28740563,74312912,67349376,28732042,2477340,4954680,16843349,5943580,16843349,20],p [g,o,f,b,h,c,d,e,bg,bP,dn,i,be,ej,gn,gp,gq,db,bm] [11893240,410224,172325790,251604410,60436890,13634920,200156542328,100000000000,67373396,51524474,74312912,67349376,28732042,4954680,11888669,2477340,5943580,16843349,20],p [g,o,f,b,h,c,d,e,bg,bP,dn,i,be,ek,ej,gs,gu,db,bm] [11893240,410224,172325790,251604410,60436890,13634920,200156542328,100000000000,67373396,69353705,74312912,67349376,28732042,2477340,4954680,9411329,5943580,16843349,20],p [f,dh,b,h,c,d,e,bg,fc,bP,i,be,dL,ek,ej,gw,gx,db,bm] [172736014,410224,251604410,60436890,13634920,200155311656,100000000000,66963172,11893240,138721035,67759600,28732042,2475831,2477340,2478849,86206152,5943580,16843349,20],p [g,o,f,b,h,c,d,e,bg,bP,dn,i,be,r,dL,gk,gl,db,bt] [5947070,27506068,86162460,125802160,30218490,7429010,100078271056,50000000000,33686492,14370331,37156274,33674502,14366074,1238620,2477520,8421623,2971700,8421623,10],p [g,o,f,b,h,c,d,e,bg,bP,dn,i,be,ej,gn,gp,gq,db,bt] [5947070,27506068,86162460,125802160,30218490,7429010,100078271056,50000000000,33686492,25761968,37156274,33674502,14366074,2477520,5944103,1238620,2971700,8421623,10],p [g,o,f,b,h,c,d,e,bg,bP,dn,i,be,ek,ej,gs,gu,db,bt] [5947070,27506068,86162460,125802160,30218490,7429010,100078271056,50000000000,33686492,34676365,37156274,33674502,14366074,1238620,2477520,4705483,2971700,8421623,10],p [f,dh,b,h,c,d,e,bg,fc,bP,i,be,dL,ek,ej,gw,gx,db,bt] [113668528,27506068,125802160,30218490,7429010,99995752852,50000000000,6180424,5947070,69360475,61180570,14366074,1237917,1238620,1239603,43103344,2971700,8421623,10],p [g,M,F,f,b,c,D,e,hU,hV,t,b9,z,bj,bU,b8,gD,B,bt] [3568242,743172,1486512,85737674,93612390,4457406,29993163474,6836526,21252586,21252586,2975,15455756,7876222,49041538,9065547,1783020,36708342,115914662,6],p [g,o,f,b,h,c,d,e,bg,bP,dn,i,be,r,dL,gk,gl,db,bn] [32623150,10514,488910195,461932315,165832815,37422800,100429535588,50000000000,184864196,78842943,203897082,184852186,78838577,6796390,13592770,46216049,16311330,46216049,10],p [g,o,f,b,h,c,d,e,bg,bP,dn,i,be,gn,gp,N,gq,db,bn] [32623150,10514,488910195,461932315,165832815,37422800,100429535588,50000000000,184864196,141369094,203897082,184852186,78838577,46216049,6796390,13592770,16311330,46216049,10],p [g,o,f,b,h,c,d,e,bg,bP,dn,i,be,ek,gs,lm,gu,db,bn] [32623150,10514,488910195,461932315,165832815,37422800,100429535588,50000000000,184864196,190302465,203897082,184852186,78838577,6796390,39419659,13592770,16311330,46216049,10],p [f,dh,b,h,c,d,e,bg,fc,bP,i,A,dL,ek,ej,gw,gx,db,bn] [567759286,10514,383093738,244671392,37422800,100429504046,50000000000,184853682,32623150,380608495,184862700,157677154,6795771,6796390,6796999,236520232,16311330,46216049,10],p [g,F,q,h,c,d,e,hU,hV,t,O,i,dd,dr,b9,dz,r,b8,bn] [13049260,5437108,459637232,198191868,14969120,39949977200,20000000000,110878788,110878788,1994,208339236,100402172,26457092,316951008,-137335880,79157917,2718556,6524532,4],p [g,o,f,b,h,c,d,e,bg,bP,dn,i,be,r,dL,gk,gl,db,bz] [600000200,8092,195564130,184772922,66333130,1551732,40171814240,20000000000,73945692,31537157,81558792,73940896,31535418,2718580,5437100,18486423,6524528,18486423,4],p [g,o,f,b,h,c,d,e,bg,bP,dn,i,be,gn,gp,N,gq,db,bz] [600000200,8092,195564130,184772922,66333130,1551732,40171814240,20000000000,73945692,56547634,81558792,73940896,31535418,18486423,2718580,5437100,6524528,18486423,4],p [g,o,f,b,h,c,d,e,bg,bP,dn,i,be,ek,gs,lm,gu,db,bz] [600000200,8092,195564130,184772922,66333130,1551732,40171814240,20000000000,73945692,76120951,81558792,73940896,31535418,2718580,15767843,5437100,6524528,18486423,4],p [f,dh,b,h,c,d,e,bg,fc,bP,i,A,dL,ek,ej,gw,gx,db,bz] [227107640,8092,153237504,97868548,1551732,40171789964,20000000000,73937600,600000200,739194261,73948988,63070836,2718313,2718580,2718787,681558992,6524528,18486423,4],p [g,F,q,h,c,d,e,hU,hV,t,O,i,dd,dr,b9,dz,r,b8,bz] [1800000600,16311300,1378935144,594583420,4655196,119849931492,60000000000,332642280,332642280,6018,625021520,301214332,79367368,950862860,-412009648,237475699,8155740,19573584,12]]
end _FN54
private theorem _k0:FQ.allOk 1 _FN54.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FN54.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _FN54.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _FN54.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _FN54.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _FN54.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _FN54.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _FN54.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _FN54.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 10 _FN54.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 12 _FN54.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 13 _FN54.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 13 _FN54.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 14 _FN54.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 14 _FN54.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 15 _FN54.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 15 _FN54.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 15 _FN54.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 15 _FN54.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 15 _FN54.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _FN54.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 16 _FN54.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 16 _FN54.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 16 _FN54.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 16 _FN54.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 16 _FN54.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 17 _FN54.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 17 _FN54.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 17 _FN54.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 17 _FN54.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 18 _FN54.c30=true:=by decide +kernel
private abbrev _E:=@False.elim
end _FQCerts

set_option linter.all false

section
set_option linter.all false

section UnitBranchE32Cert3x66
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem planE32volume1x66:EvenRules53 32 ⟨306479754,143225348,-153283468,79442556,47578645,-121498519,-74096373,11878518,21172144,137540900,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with o0|o0|o0
  ·rcases h.zeros60 with ⟨o1,o6⟩|⟨o1,o6⟩|⟨o1,o6,m0,m2⟩|⟨o1,o6,m0,m2⟩|⟨o1,o6,m0,m2⟩|⟨o1,o6,m0,m2⟩|⟨o1,o6,m0,m2⟩
   ·exact FQ.l12 _k10 0 h.q.hc h.q.hv.1 h.bi h.so un yn ay ez erz az o0 o1
   ·rcases step53 w (0) with o2|o2
    ·exact FQ.l12 _k10 1 h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ezr kwz o0 o2
    ·rcases splitGap53 h.q.hp (by decide) (0) with o7|o7
     ·exact FQ.l12 _k10 2 h.q.hc h.q.hv.1 h.so h.pay.pole.1 un ay ez erz o0 o6 o2 o7
     ·exact FQ.l12 _k10 3 h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz o0 o6 o7
   ·rcases step53 w (1) with o2|o2
    ·rcases splitGap53 h.q.hp (by decide) (0) with o7|o7
     ·exact _E (FQ.f5 _k4 0 h.q.he.2 o0 o6 m0 o7)
     ·exact FQ.l12 _k10 4 h.q.hc h.b0 h.bi h.so h.pay.pole.1 un ay ez o0 m0 o2 o7
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o7|o7
     ·exact FQ.l12 _k10 5 h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez o0 m0 o2 o7
     ·exact FQ.l12 _k10 6 h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un erz o0 o7
   ·rcases step53 w (1) with o2|o2
    ·rcases splitGap53 h.q.hp (by decide) (0) with o7|o7
     ·exact _E (FQ.f5 _k4 0 h.q.he.2 o0 o6 m0 o7)
     ·exact FQ.l12 _k10 4 h.q.hc h.b0 h.bi h.so h.pay.pole.1 un ay ez o0 m0 o2 o7
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o7|o7
     ·exact FQ.l12 _k10 5 h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez o0 m0 o2 o7
     ·exact FQ.l12 _k10 6 h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un erz o0 o7
   ·rcases step53 w (1) with o2|o2
    ·rcases splitGap53 h.q.hp (by decide) (0) with o7|o7
     ·exact _E (FQ.f5 _k4 0 h.q.he.2 o0 o6 m0 o7)
     ·exact FQ.l12 _k10 4 h.q.hc h.b0 h.bi h.so h.pay.pole.1 un ay ez o0 m0 o2 o7
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o7|o7
     ·exact FQ.l12 _k10 5 h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez o0 m0 o2 o7
     ·exact FQ.l12 _k10 6 h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un erz o0 o7
   ·rcases step53 w (1) with o2|o2
    ·rcases splitGap53 h.q.hp (by decide) (0) with o7|o7
     ·exact _E (FQ.f5 _k4 0 h.q.he.2 o0 o6 m0 o7)
     ·exact FQ.l12 _k10 4 h.q.hc h.b0 h.bi h.so h.pay.pole.1 un ay ez o0 m0 o2 o7
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o7|o7
     ·exact FQ.l12 _k10 5 h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez o0 m0 o2 o7
     ·exact FQ.l12 _k10 6 h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un erz o0 o7
   ·rcases step53 w (1) with o2|o2
    ·rcases splitGap53 h.q.hp (by decide) (0) with o7|o7
     ·exact _E (FQ.f5 _k4 0 h.q.he.2 o0 o6 m0 o7)
     ·exact FQ.l12 _k10 4 h.q.hc h.b0 h.bi h.so h.pay.pole.1 un ay ez o0 m0 o2 o7
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o7|o7
     ·exact FQ.l12 _k10 5 h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez o0 m0 o2 o7
     ·exact FQ.l12 _k10 6 h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un erz o0 o7
  ·exact FQ.l12 _k10 7 h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so un ut ay erz az o0
  ·exact FQ.l12 _k10 8 h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kz o0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact FQ.l13 _k11 0 h.q.hc h.q.he.1 h.q.hr h.q.hs h.b0 h.bi h.so un ut yn hg hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with o0|o0
  ·rcases step53 w (38) with o1|o1
   ·rcases splitMultiple53 hb0 (by decide) (1) with o2|o2
    ·exact FQ.l13 _k11 1 h.q.he.2 h.q.hv.1 h.so un ut yn cm hg ie la hw high.eq o2
    ·exact FQ.l13 _k11 2 h.q.hi h.bi h.so un ut av yn cm hg ie high.eq o1 o2
   ·rcases h.bucket hg with o2|⟨o2,m8⟩|⟨o2,m8⟩|⟨o2,m8⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨o7,u2⟩|o7|⟨o7,u2,u5,k5⟩|⟨o7,u2,u5,k5⟩
     ·exact FQ.l13 _k11 3 h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ay high.eq o0 o1 o2 o7
     ·rcases step53 e (0) with m1|m1
      ·exact _E (FQ.f9 _k8 0 h.q.hv.1 h.b0 h.so ie high.eq o0 o1 o2 o7 m1)
      ·rcases splitGap53 h.q.hp (by decide) (12) with m4|m4
       ·exact FQ.l13 _k11 4 h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha un ut yn hg la high.eq o0 m4
       ·exact _E (FQ.f5 _k4 1 high.eq o1 o2 o7 m1 m4)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m1|m1
      ·exact _E (FQ.f2 _k1 0 ay u2 m1)
      ·rcases splitGap53 h.q.hp (by decide) (13) with m4|m4
       ·rcases step53 k (19) with m9|m9
        ·rcases step53 r (26) with m7|m7
         ·exact _E (FQ.f8 _k7 0 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq o0 u2 m7)
         ·exact FQ.l13 _k11 5 h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay high.eq o2 m1 m4 m9 m7
        ·rcases h.vCases with m7|⟨m7,k9,p0,p1,p2,p3⟩
         ·exact FQ.l13 _k11 6 h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg o0 m1 m4 m9 m7
         ·exact _E (FQ.f1 _k0 0 u2 k9)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m9|m9
        ·exact FQ.l13 _k11 7 h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay high.eq o2 m4 m9
        ·exact FQ.l13 _k11 8 h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya hg high.eq o0 m9
     ·exact FQ.l13 _k11 9 h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay hg high.eq o0 u5
    ·exact FQ.l13 _k11 10 h.q.he.2 h.q.hv.1 h.so un ut yn ie la hw high.eq o0 o2 m8
    ·exact _E (FQ.f8 _k7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq o0 o2)
    ·exact _E (FQ.f8 _k7 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq o0 o2)
  ·rcases h.bucket hg with o1|⟨o1,o6⟩|⟨o1,o6⟩|⟨o1,o6⟩
   ·rcases h.vCases with o2|⟨o2,m8,k3,k1,k4,u7⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨o7,u2⟩|o7|⟨o7,u2,u5,k5⟩|⟨o7,u2,u5,k5⟩
     ·exact FQ.l13 _k11 11 h.q.hc h.q.he.1 h.q.hi h.bi un ay lm high.eq high.w5 o0 o1 o2 o7
     ·rcases h.mains60 high.toHigh53 with ⟨m1,u1⟩|⟨m1,u1,u8,u9⟩|⟨m1,u1,u8,u9⟩|⟨m1,u1,u8,u9,k6⟩|⟨m1,u1,u8,u9,k6⟩
      ·exact FQ.l13 _k11 12 h.q.hc h.q.he.1 h.q.hi h.bi un yn lm high.eq o0 o1 o2 o7 m1
      ·rcases splitGap53 h.q.hp (by decide) (10) with m4|m4
       ·exact FQ.l13 _k11 13 h.q.hc h.q.ha h.bi h.pay.pole.1 un yn lm high.eq o0 o1 o2 u1 m4
       ·exact FQ.l13 _k11 14 h.q.hc h.q.hi h.bi h.pay.pole.1 un yn high.eq o0 o1 o2 o7 u1 m4
      ·exact FQ.l13 _k11 15 h.q.hc h.q.hi h.bi h.pay.pole.1 un yn lm high.eq o0 o1 o2 o7 u1
      ·exact _E (FQ.f7 _k6 0 h.q.hv.1 ie lm high.eq o7 u1)
      ·exact _E (FQ.f7 _k6 0 h.q.hv.1 ie lm high.eq o7 u1)
     ·rcases h.mains60 high.toHigh53 with ⟨m1,u1⟩|⟨m1,u1,u8,u9⟩|⟨m1,u1,u8,u9⟩|⟨m1,u1,u8,u9,k6⟩|⟨m1,u1,u8,u9,k6⟩
      ·exact _E (FQ.f1 _k0 1 o7 m1)
      ·exact FQ.l13 _k11 16 h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq o0 o1 o2 u2 u5 u1
      ·exact FQ.l13 _k11 17 h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq o0 o1 o2 u2 u5 u1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m4|m4
       ·exact _E (FQ.f2 _k1 0 ay u2 m4)
       ·rcases step53 k (26) with m9|m9
        ·exact _E (FQ.f8 _k7 3 h.q.hv.1 ie high.eq o0 o1 u2 u5 m9)
        ·rcases step53 w (43) with m7|m7
         ·exact _E (FQ.f5 _k4 2 h.q.he.1 hg high.eq u2 u1 m7)
         ·exact FQ.l13 _k11 18 h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq o1 o2 u5 m4 m9 m7
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m4|m4
       ·exact _E (FQ.f2 _k1 0 ay u2 m4)
       ·rcases step53 k (26) with m9|m9
        ·exact _E (FQ.f8 _k7 3 h.q.hv.1 ie high.eq o0 o1 u2 u5 m9)
        ·rcases step53 w (43) with m7|m7
         ·exact _E (FQ.f5 _k4 2 h.q.he.1 hg high.eq u2 u1 m7)
         ·exact FQ.l13 _k11 18 h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq o1 o2 u5 m4 m9 m7
     ·rcases h.mains60 high.toHigh53 with ⟨m1,u1⟩|⟨m1,u1,u8,u9⟩|⟨m1,u1,u8,u9⟩|⟨m1,u1,u8,u9,k6⟩|⟨m1,u1,u8,u9,k6⟩
      ·exact _E (FQ.f1 _k0 1 o7 m1)
      ·exact FQ.l13 _k11 19 h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq o0 o1 o2 u2 u1 u8
      ·rcases step53 a (3) with m4|m4
       ·rcases step53 p (58) with m9|m9
        ·rcases step53 e (0) with m7|m7
         ·exact _E (FQ.f3 _k2 0 h.q.hi o2 u1 m7)
         ·exact FQ.l13 _k11 20 h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq high.w5 o0 o1 o2 m7
        ·rcases step53 e (0) with m7|m7
         ·exact _E (FQ.f3 _k2 0 h.q.hi o2 u1 m7)
         ·exact FQ.l13 _k11 20 h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq high.w5 o0 o1 o2 m7
       ·exact FQ.l13 _k11 21 h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 o0 o1 o2 u1 m4
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m4|m4
       ·rcases splitGap53 h.q.hp (by decide) (11) with m9|m9
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m7|m7
         ·exact _E (FQ.f2 _k1 0 ay u2 m7)
         ·rcases step53 k (26) with u4|u4
          ·exact FQ.l13 _k11 22 h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq o0 o1 o2 m4 u4
          ·exact FQ.l13 _k11 23 h.q.hc h.bi h.pay.pole.1 un lm high.eq o1 o2 u2 u1 m9 m7 u4
        ·exact _E (FQ.f8 _k7 4 h.q.hi ay ie high.eq o1 u5 m4 m9)
       ·rcases splitGap53 h.q.hp (by decide) (11) with m9|m9
        ·exact FQ.l13 _k11 24 h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 o0 o1 o2 m4 m9
        ·rcases step53 k (26) with m7|m7
         ·exact _E (FQ.f7 _k6 1 h.q.hv.1 h.q.hv.2 ie high.w5 o0 o1 m9 m7)
         ·rcases step53 w (45) with u4|u4
          ·exact FQ.l13 _k11 25 h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un hg o2 m4 m9 m7 u4
          ·rcases splitGap53 h.q.hp (by decide) (12) with k0|k0
           ·exact FQ.l13 _k11 26 h.q.hc h.bi h.pay.pole.1 un ay ie high.eq high.w5 o1 o2 m7 u4 k0
           ·exact FQ.l13 _k11 27 h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 o0 o1 o2 k0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m4|m4
       ·rcases splitGap53 h.q.hp (by decide) (11) with m9|m9
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m7|m7
         ·exact _E (FQ.f2 _k1 0 ay u2 m7)
         ·rcases step53 k (26) with u4|u4
          ·exact FQ.l13 _k11 22 h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq o0 o1 o2 m4 u4
          ·exact FQ.l13 _k11 23 h.q.hc h.bi h.pay.pole.1 un lm high.eq o1 o2 u2 u1 m9 m7 u4
        ·exact _E (FQ.f8 _k7 4 h.q.hi ay ie high.eq o1 u5 m4 m9)
       ·rcases splitGap53 h.q.hp (by decide) (11) with m9|m9
        ·exact FQ.l13 _k11 24 h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 o0 o1 o2 m4 m9
        ·rcases step53 k (26) with m7|m7
         ·exact _E (FQ.f7 _k6 1 h.q.hv.1 h.q.hv.2 ie high.w5 o0 o1 m9 m7)
         ·rcases step53 w (45) with u4|u4
          ·exact FQ.l13 _k11 25 h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un hg o2 m4 m9 m7 u4
          ·rcases splitGap53 h.q.hp (by decide) (12) with k0|k0
           ·exact FQ.l13 _k11 26 h.q.hc h.bi h.pay.pole.1 un ay ie high.eq high.w5 o1 o2 m7 u4 k0
           ·exact FQ.l13 _k11 27 h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 o0 o1 o2 k0
    ·exact FQ.l13 _k11 28 h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ie high.eq high.w2 o0 o1 o2 m8
   ·exact FQ.l13 _k11 29 h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn lm high.eq high.w2 o1 o6
   ·exact FQ.l13 _k11 30 h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn lm high.eq high.w2 o1 o6
   ·exact FQ.l13 _k11 31 h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn cm lm high.eq high.w2 o6
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchE32Cert3x66

section UnitBranchF64Cert0x66
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem planF64gapx66:Rules53 .f 64 ⟨67687430,28840483,-38132058,5780003,25033018,-10426111,-11559606,-6204510,1371013,50,0,5000000000,-5265997,20,745277,0,76165⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.vCases with o0|⟨o0,o5,o9,m3,u3,u6⟩
   ·exact FQ.l15 _k15 0 h.q.hc h.q.hs h.bi h.so h.cz h.oddLimit re un ut erz t0 l0 y0 o0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o0
    exact FQ.l15 _k15 1 h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ya kz l0 y0 o0 o5 u6 ve vr vw
  ·rcases h.vCases with o0|⟨o0,o5,o9,m3,u3,u6⟩
   ·exact FQ.l15 _k15 2 h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.limit h.oddLimit un ut ya erz t0 y0 o0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o0
    exact FQ.l15 _k15 3 h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ya t0 y0 o0 o5 u6 ve vr vw
  ·have tf:4*(k-r+w)≤ -64:=by omega
   exact FQ.l15 _k15 4 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.oddLimit un ut ez kz kwz tf y0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o3,o4⟩|⟨o3,o4⟩
  ·rcases hf with o0|o0
   ·exact FQ.l16 _k20 0 h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv cm hg o3 o4 o0
   ·exact FQ.l16 _k20 1 h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya cm hg o3 o4 o0
  ·rcases hf with o0|o0
   ·exact FQ.l16 _k20 2 h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.oddLimit un ut uv cm hg ef hw o4 o0
   ·exact FQ.l16 _k20 3 h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya cm hg ef her hw o4 o0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p9:=h.q.he.2;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n2:=h.q.hc;have n4:=h.q.hi;have n7:=h.oddLimit;have n9:=h.cz;have Q0:=h.bi;have Q2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o0|o0
    ·exact FQ.l17 _k26 0 n2 p9 n4 n0 h.q.ha Q0 Q2 n9 un ut ya hg hs hL wax0 wax1 o0
    ·exact FQ.l17 _k26 1 n2 p9 n1 Q0 Q2 n9 n7 un ut uv hg hk hL wax0 wax1 o0
   ·rcases nu with o0|o0
    ·exact FQ.l17 _k26 2 n2 p9 n4 n0 h.q.ha Q0 Q2 n9 un ut ya hg hs wax0 wax1 wax3 o0
    ·exact FQ.l17 _k26 3 n2 p9 n1 Q0 Q2 n9 n7 un ut uv hg hk wax0 wax1 wax3 o0
   ·rcases nu with o0|o0
    ·exact FQ.l17 _k26 4 n2 p9 n4 n0 h.q.ha Q0 Q2 n9 un ut ya hg hs wax0 wax1 wax3 o0
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·rcases step53 k (9) with o2|o2
      ·exact _E (FQ.f8 _k7 5 n0 n1 h.b0 Q2 hg hk wax0 o0 o2)
      ·rcases step53 w (21) with o7|o7
       ·exact FQ.l17 _k26 5 n2 p9 Q0 n9 n7 un ut hg hk wax0 wax1 wax3 o0 o1 o2 o7
       ·exact FQ.l16 _k20 4 n2 p9 Q0 Q2 n9 h.limit n7 un ut ya hk g0x0 wax1 wax3 o1 o7
     ·have vr:=hv o1
      exact FQ.l17 _k26 6 n2 p9 n1 Q0 Q2 n9 p4 ya hg hk wax0 wax1 wax3 o0 o1 o6 m5
   ·rcases h.vCases with o0|⟨o0,o5,o9,m3,u3,u6⟩
    ·rcases step53 w (0) with o1|o1
     ·exact FQ.l16 _k20 5 n2 n4 h.q.hr Q0 n9 n7 re un ut hk g0x0 wax0 wax2 o0 o1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o2|o2
      ·exact FQ.l16 _k20 6 n2 p9 n0 Q0 Q2 n9 re un ut hk g0x0 wax0 wax2 o1 o2
      ·exact FQ.l16 _k20 7 n2 p9 Q0 Q2 n9 h.limit n7 un ut ya hk g0x0 wax0 wax2 o0 o2
    ·have vr:=hv o0
     exact FQ.l16 _k20 8 n2 p9 n4 Q0 Q2 n9 p4 ya hk g0x0 wax0 wax2 o0 o5 u6 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o0|o0
   ·exact FQ.l17 _k26 7 p9 n4 Q0 Q2 n9 n7 re un ut ya cm hs rv lmu g0x0 y o0
   ·rcases nearDiv53 nuq with o1|⟨o1,o6⟩
    ·exact FQ.l17 _k26 8 p9 n1 Q0 Q2 n9 n7 un ut uv cm hk lmu g0x0 y o0 o1
    ·rcases h.bucket hg with o2|⟨o2,m8⟩|⟨o2,m8⟩|⟨o2,m8⟩
     ·exact _E (FQ.f1 _k0 2 g0x0 o2)
     ·exact FQ.l17 _k26 9 p9 n4 Q0 Q2 n9 n7 un ut uv hs rv g0x0 y o1 o6 m8
     ·rcases h.vCases with o7|⟨o7,u2,u5,k5,k8,k7⟩
      ·rcases step53 w (0) with m1|m1
       ·exact FQ.l17 _k26 10 n4 h.q.hr Q0 n9 n7 re un ut hk y o1 o6 o2 m8 o7 m1
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m4|m4
        ·exact FQ.l17 _k26 11 p9 n0 Q0 Q2 n9 re un ut hk y o1 o6 o2 m8 m1 m4
        ·exact FQ.l17 _k26 12 p9 Q0 Q2 n9 h.limit n7 un ut ya hk y o1 o6 o2 m8 o7 m4
      ·have vr:=hv o7
       exact FQ.l17 _k26 13 p9 n4 Q0 Q2 n9 p4 ya hk y o1 o6 o2 m8 o7 u2 k7 vr
     ·exact FQ.l17 _k26 14 p9 n4 Q0 Q2 n9 n7 un ut uv cm hk rv y o1 o6 m8
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _E (FQ.f8 _k7 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact _E (FQ.f8 _k7 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact FQ.l16 _k20 9 h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut ya hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.l16 _k20 10 h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hg la high.eq wax0 wax1
   ·exact FQ.l16 _k20 11 h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o0|o0
    ·exact FQ.l16 _k20 12 h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz un ut hg la high.eq wax0 wax2 o0
    ·exact FQ.l16 _k20 13 h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hg high.eq wax0 wax2 o0
   ·rcases h.vCases with o0|⟨o0,o5,o9,m3,u3,u6⟩
    ·rcases h.mains60 high with ⟨o1,o6⟩|⟨o1,o6,m0,m2⟩|⟨o1,o6,m0,m2⟩|⟨o1,o6,m0,m2,m6⟩|⟨o1,o6,m0,m2,m6⟩
     ·exact FQ.l16 _k20 14 h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz av ya lm high.eq g0x0 wax0 wax1 wax2 o0 o1
     ·rcases step53 k (53) with o2|o2
      ·rcases step53 r (42) with o7|o7
       ·exact _E (FQ.f7 _k6 2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq o6 o7)
       ·exact FQ.l16 _k20 15 h.q.hc h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 o0 o6 m0 o2 o7
      ·exact FQ.l16 _k20 16 h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax1 wax2 o0 o2
     ·rcases step53 k (53) with o2|o2
      ·exact _E (FQ.f8 _k7 8 h.q.he.2 lm high.eq g0x0 wax0 o0 o6 o2)
      ·exact FQ.l16 _k20 16 h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax1 wax2 o0 o2
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o2|o2
      ·rcases step53 p (391) with o7|o7
       ·rcases step53 r (43) with m1|m1
        ·exact _E (FQ.f7 _k6 3 h.q.hv.1 h.q.hv.2 hg ie lm high.eq o6 m1)
        ·rcases step53 a (2) with m4|m4
         ·exact _E (FQ.f5 _k4 3 h.q.he.1 high.eq g0x0 o6 m1 m4)
         ·exact FQ.l17 _k26 15 h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 o0 m2 o2 o7 m4
       ·rcases step53 w (86) with m1|m1
        ·exact _E (FQ.f7 _k6 4 h.q.he.1 h.q.hv.1 hg ie lm o6 m1)
        ·exact FQ.l16 _k20 17 h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 o0 o2 m1
      ·rcases splitGap53 h.q.hp (by decide) (22) with o7|o7
       ·rcases step53 r (44) with m1|m1
        ·exact _E (FQ.f7 _k6 5 h.q.hv.1 h.q.hv.2 ya hg ie lm o2 m1)
        ·exact FQ.l16 _k20 18 h.q.hc h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 wax0 wax1 wax2 o0 m0 o7 m1
       ·exact FQ.l16 _k20 19 h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 wax0 wax1 wax2 o0 o7
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o2|o2
      ·rcases step53 p (391) with o7|o7
       ·rcases step53 r (43) with m1|m1
        ·exact _E (FQ.f7 _k6 3 h.q.hv.1 h.q.hv.2 hg ie lm high.eq o6 m1)
        ·rcases step53 a (2) with m4|m4
         ·exact _E (FQ.f5 _k4 3 h.q.he.1 high.eq g0x0 o6 m1 m4)
         ·exact FQ.l17 _k26 15 h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 o0 m2 o2 o7 m4
       ·rcases step53 w (86) with m1|m1
        ·exact _E (FQ.f7 _k6 4 h.q.he.1 h.q.hv.1 hg ie lm o6 m1)
        ·exact FQ.l16 _k20 17 h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 o0 o2 m1
      ·rcases splitGap53 h.q.hp (by decide) (22) with o7|o7
       ·rcases step53 r (44) with m1|m1
        ·exact _E (FQ.f7 _k6 5 h.q.hv.1 h.q.hv.2 ya hg ie lm o2 m1)
        ·exact FQ.l16 _k20 18 h.q.hc h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 wax0 wax1 wax2 o0 m0 o7 m1
       ·exact FQ.l16 _k20 19 h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 wax0 wax1 wax2 o0 o7
    ·exact FQ.l16 _k20 20 h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ya high.eq high.w2 g0x0 wax0 wax1 wax2 o0 o5 u6
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact FQ.l16 _k20 21 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya high.eq high.w2 high.w5 g0x0 wax0 y7
    ·exact FQ.l16 _k20 22 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya high.eq high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l16 _k20 23 h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv ya high.eq high.w2 high.w5 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l16 _k20 24 h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv ya high.eq high.w2 high.w5 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l16 _k20 25 h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv ya cm high.eq high.w2 high.w5 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchF64Cert0x66

section UnitStationaryF64Fit65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capF64rangex65:Rules53 .f 64 ⟨35266273,2633261,-30632811,6980509,8336497,-15316406,-2944634,0,2587473,10281452,0,5000000000,-5662033,20,337428,0,143746⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨o0,o5⟩|⟨o0,o5⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩
   ·exact FQ.l13 _k12 0 h.q.hc h.bi h.so h.cz re un ez ezr erz t0 l0 y0 o0
   ·rcases step53 r (0) with o1|o1
    ·rcases step53 k (-1) with o2|o2
     ·exact FQ.l13 _k12 1 h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.cz h.pay.pole.1 ut ez t0 l0 y0 o2
     ·exact FQ.l13 _k12 2 h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 re un ezr t0 l0 y0 o1 o2
    ·rcases h.vCases with o2|⟨o2,m8,k3,k1,k4,u7⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o7|o7
      ·exact FQ.l15 _k15 5 h.q.hc h.bi h.cz h.pay.pole.1 ut ay ez erz t0 l0 y0 o5 o1 o2 o7
      ·rcases step53 e (0) with m1|m1
       ·exact FQ.l13 _k12 3 h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut t0 l0 y0 o1 o2 m1
       ·exact FQ.l13 _k12 4 h.q.hc h.bi h.cz h.pay.pole.1 ut ez erz t0 l0 y0 o1 o2 m1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o2
      exact FQ.l14 _k13 0 h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 t0 l0 y0 o5 o2 m8 u7 ve vr
   ·exact FQ.l14 _k13 1 h.q.hc h.q.hv.2 h.bi h.cz h.pay.pole.1 ut av ez erz t0 l0 y0 o5 o9
   ·exact FQ.l14 _k13 1 h.q.hc h.q.hv.2 h.bi h.cz h.pay.pole.1 ut av ez erz t0 l0 y0 o5 o9
   ·exact FQ.l14 _k13 1 h.q.hc h.q.hv.2 h.bi h.cz h.pay.pole.1 ut av ez erz t0 l0 y0 o5 o9
   ·exact FQ.l14 _k13 1 h.q.hc h.q.hv.2 h.bi h.cz h.pay.pole.1 ut av ez erz t0 l0 y0 o5 o9
   ·exact FQ.l14 _k13 1 h.q.hc h.q.hv.2 h.bi h.cz h.pay.pole.1 ut av ez erz t0 l0 y0 o5 o9
  ·exact FQ.l13 _k12 5 h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with o0|o0
   ·exact _E (FQ.f6 _k5 0 h.q.hv.1 ez kwz tf o0)
   ·rcases splitMultiple53 hb0 (by decide) (-2) with o1|o1
    ·exact FQ.l13 _k12 6 h.q.hc h.q.hL h.q.he.2 h.bi h.cz un ut uk ez kz kwz y0 o1
    ·rcases h.neg hz with o2|⟨o2,m8⟩
     ·exact FQ.l13 _k12 7 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut ez y0 o0 o1 o2
     ·exact FQ.l13 _k12 8 h.q.hc h.q.hL h.q.hi h.bi h.cz un ut ez tf y0 o0 o2 m8
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o3,o4⟩|⟨o3,o4⟩
  ·rcases hf with o0|o0
   ·rcases more (by omega) with o1|o1
    ·exact FQ.l15 _k15 6 h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut av cm hg o4 o0 o1
    ·exact FQ.l14 _k13 2 h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm hg o3 o4 o1
   ·rcases more (by omega) with o1|o1
    ·exact FQ.l15 _k15 7 h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av cm hg o3 o4 o1
    ·exact FQ.l14 _k13 2 h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm hg o3 o4 o1
  ·exact FQ.l14 _k13 3 h.q.hL h.q.hv.2 h.bi h.so h.cz un ut uv cm ie gr her o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p9:=h.q.he.2;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n2:=h.q.hc;have n9:=h.cz;have Q0:=h.bi;have Q2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o0|o0
    ·exact FQ.l16 _k20 26 n2 p9 n1 h.q.ha Q0 Q2 n9 un ut av hg hk hL wax0 wax1 o0
    ·exact FQ.l15 _k15 8 n2 p9 n1 Q0 Q2 n9 un ut uv hg hk hL wax0 wax1 o0
   ·rcases nu with o0|o0
    ·exact FQ.l16 _k20 27 n2 p9 n1 h.q.ha Q0 Q2 n9 un ut av hg hk wax0 wax1 wax3 o0
    ·exact FQ.l15 _k15 9 n2 p9 n1 Q0 Q2 n9 un ut uv hg hk wax0 wax1 wax3 o0
   ·rcases nu with o0|o0
    ·exact FQ.l16 _k20 28 n2 p9 n1 h.q.ha Q0 Q2 n9 un ut av hg hk wax0 wax1 wax3 o0
    ·rcases splitGap53 h.q.hp (by decide) (15) with o1|o1
     ·rcases step53 k (9) with o2|o2
      ·exact _E (FQ.f8 _k7 5 n0 n1 h.b0 Q2 hg hk wax0 o0 o2)
      ·exact FQ.l15 _k15 10 n2 p9 n1 Q0 n9 un ut hg hk wax0 wax1 wax3 o0 o1 o2
     ·exact FQ.l14 _k13 4 n2 n1 Q0 Q2 n9 un ut uv ie hk g0x0 wax1 wax3 o1
   ·rcases h.vCases with o0|⟨o0,o5,o9,m3,u3,u6⟩
    ·rcases step53 w (1) with o1|o1
     ·rcases step53 k (-1) with o2|o2
      ·exact _E (FQ.f6 _k5 1 n0 h.q.hs re ie hk o1 o2)
      ·exact FQ.l14 _k13 5 n2 h.q.hr Q0 n9 re un ut hk hs g0x0 wax0 wax2 o0 o2
     ·exact FQ.l14 _k13 6 n2 p9 n0 n1 Q0 Q2 n9 un ut hk g0x0 wax0 wax2 o1
    ·have vr:=hv o0
     rcases splitGap53 h.q.hp (by decide) (0) with o1|o1
     ·exact _E (FQ.f2 _k1 1 p9 vr o1)
     ·exact FQ.l14 _k13 7 n2 n1 Q0 Q2 n9 h.pay.pole.1 ie hk g0x0 wax0 wax2 o0 u6 o1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o0|o0
   ·exact FQ.l16 _k20 29 p9 n1 Q0 Q2 n9 re un ut av cm hk rv lmu g0x0 y o0
   ·rcases nearDiv53 nuq with o1|⟨o1,o6⟩
    ·exact FQ.l15 _k15 11 p9 n1 Q0 Q2 n9 un ut uv cm hk lmu g0x0 y o0 o1
    ·rcases h.bucket hg with o2|⟨o2,m8⟩|⟨o2,m8⟩|⟨o2,m8⟩
     ·exact _E (FQ.f1 _k0 2 g0x0 o2)
     ·exact FQ.l15 _k15 12 p9 n1 Q0 Q2 n9 re un ut hk rv g0x0 y o1 o6 m8
     ·rcases h.vCases with o7|⟨o7,u2,u5,k5,k8,k7⟩
      ·rcases step53 w (1) with m1|m1
       ·rcases step53 k (-1) with m4|m4
        ·exact _E (FQ.f6 _k5 1 n0 h.q.hs re ie hk m1 m4)
        ·exact FQ.l15 _k15 13 h.q.hr Q0 n9 re un ut hk hs y o1 o6 o2 m8 o7 m4
       ·exact FQ.l15 _k15 14 p9 n0 n1 Q0 Q2 n9 un ut hk y o1 o6 o2 m8 m1
      ·have vr:=hv o7
       rcases splitGap53 h.q.hp (by decide) (0) with m1|m1
       ·exact _E (FQ.f2 _k1 1 p9 vr m1)
       ·exact FQ.l15 _k15 15 n1 Q0 Q2 n9 h.pay.pole.1 ie hk y o1 o6 o2 m8 o7 k7 m1
     ·exact FQ.l15 _k15 16 p9 n1 Q0 Q2 n9 re un ut cm hk rv y o1 o6 m8
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _E (FQ.f8 _k7 9 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact _E (FQ.f8 _k7 10 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact FQ.l15 _k15 17 h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.l15 _k15 18 h.q.hc h.q.hL h.q.hv.2 h.bi h.cz un ut uv av hg ie la high.eq wax0 wax1
   ·exact FQ.l15 _k15 19 h.q.hc h.q.hv.2 h.bi h.cz un ut uv av hg ie la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with o0|o0
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·rcases step53 r (44) with o2|o2
      ·exact _E (FQ.f8 _k7 11 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 o2)
      ·exact FQ.l15 _k15 20 h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut hg la high.eq wax0 wax2 o1 o2
     ·exact _E (FQ.f6 _k5 2 h.q.he.2 hg high.eq wax0 o0 o6 m2)
    ·exact FQ.l14 _k13 8 h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut uv ie g0x0 wax0 wax2 o0
   ·rcases h.vCases with o0|⟨o0,o5,o9,m3,u3,u6⟩
    ·rcases h.mains60 high with ⟨o1,o6⟩|⟨o1,o6,m0,m2⟩|⟨o1,o6,m0,m2⟩|⟨o1,o6,m0,m2,m6⟩|⟨o1,o6,m0,m2,m6⟩
     ·exact FQ.l15 _k15 21 h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz av lm high.eq high.w2 g0x0 wax0 wax1 wax2 o0 o1
     ·rcases splitGap53 h.q.hp (by decide) (20) with o2|o2
      ·exact _E (FQ.f6 _k5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm o2)
      ·rcases step53 r (42) with o7|o7
       ·exact _E (FQ.f5 _k4 4 h.q.ha hg high.eq o6 o2 o7)
       ·exact FQ.l15 _k15 22 h.q.hc h.q.he.2 h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 o0 o6 m0 o7
     ·rcases step53 b (0) with o2|o2
      ·exact FQ.l15 _k15 23 h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 o0 o2
      ·exact _E (FQ.f4 _k3 0 h.q.he.2 h.bi o0 o6 o2)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o2|o2
      ·exact _E (FQ.f8 _k7 12 h.q.hv.1 ay ie lm high.eq o6 o2)
      ·rcases step53 k (52) with o7|o7
       ·exact _E (FQ.f8 _k7 13 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 o7)
       ·exact FQ.l16 _k20 30 h.q.hc h.bi h.cz h.pay.pole.1 ut ya hg lm high.eq wax0 wax1 wax2 o0 o6 o2 o7
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o2|o2
      ·exact _E (FQ.f8 _k7 12 h.q.hv.1 ay ie lm high.eq o6 o2)
      ·rcases step53 k (52) with o7|o7
       ·exact _E (FQ.f8 _k7 13 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 o7)
       ·exact FQ.l16 _k20 30 h.q.hc h.bi h.cz h.pay.pole.1 ut ya hg lm high.eq wax0 wax1 wax2 o0 o6 o2 o7
    ·exact FQ.l15 _k15 24 h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 o0 o5 u6
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact FQ.l15 _k15 25 h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 high.w5 g0x0 wax0 y7
    ·exact FQ.l15 _k15 26 h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l15 _k15 27 h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l15 _k15 28 h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l15 _k15 29 h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryF64Fit65

section UnitStationaryA128Fit65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capA128highx65 {P:ℤ} (hp0:128≤P):Rules53 .a P ⟨31351801,15676026,-24569925,6142706,6142856,-5098531,-1124719,0,3844184,50,0,5000000000,-5834925,1845204,305504,0,307531⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨o3,o4,o8,u0⟩|⟨o3,o4,o8,u0,k2⟩|⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩
  ·exact FQ.l13 _k12 9 h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.so h.cz un ut ezr kz o4 u0
  ·exact FQ.l14 _k13 9 h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.so un ut hmin ezr kz o4 u0 k2
  ·exact FQ.l14 _k13 10 h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut hmin ezr erz o3 o4
  ·exact FQ.l14 _k13 11 h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi un ut hmin ezr erz o3 o4 o8
  ·exact FQ.l14 _k13 12 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut hmin ezr erz hz.hw o3 o4
  ·rcases h.neg hz with o0|⟨o0,o5⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with o1|o1
    ·exact _E (FQ.f5 _k4 5 h.q.hv.1 ez kwz o1)
    ·rcases h.vCases with o2|⟨o2,m8,k3,k1,k4,u7⟩
     ·exact FQ.l14 _k13 13 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut hmin o3 o8 o0 o1 o2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o2
      exact FQ.l14 _k13 14 h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 hmin o3 o8 o0 o2 k1 u7 ve
   ·rcases splitMultiple53 hwke (by decide) (0) with o1|o1
    ·rcases h.vCases with o2|⟨o2,m8,k3,k1,k4,u7⟩
     ·exact FQ.l14 _k13 15 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut hmin o3 o8 o0 o5 o2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o2
      exact _E (FQ.f4 _k3 1 o5 o1 o2 ve)
    ·exact FQ.l14 _k13 16 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut uv hmin o3 o8 o0 o1
  ·exact FQ.l14 _k13 17 h.q.hc h.q.hL h.q.hi h.bi un ut uv hmin ez kz kwz o3 o4 o8
  ·exact FQ.l14 _k13 18 h.q.hc h.q.hL h.q.hi h.bi h.cz un ut uv hmin ez kz kwz o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩
  ·rcases hf with o0|o0
   ·exact FQ.l15 _k15 30 h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg o4 o0
   ·exact FQ.l16 _k20 31 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg o3 o4 o0
  ·rcases hf with o0|o0
   ·exact FQ.l15 _k15 31 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg o3 o8 o0
   ·exact FQ.l16 _k21 0 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg o4 o8 o0
  ·exact FQ.l15 _k16 0 h.q.hi h.bi h.so h.cz un ut uv cm hmin ie gr her o3 o4 o8
  ·exact FQ.l15 _k16 1 h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin gr her hw o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p9:=h.q.he.2;have n2:=h.q.hc;have n4:=h.q.hi;have n9:=h.cz;have Q0:=h.bi;have Q2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o0|o0
    ·exact FQ.l17 _k26 16 n2 p9 n4 Q0 Q2 n9 un ut uv av hmin hg hk hL wax0 wax1 o0
    ·exact FQ.l16 _k21 1 n2 p9 n4 Q0 Q2 n9 un ut uv hmin hg hk hL wax0 wax1 o0
   ·rcases nu with o0|o0
    ·exact FQ.l17 _k26 17 n2 p9 n4 Q0 Q2 n9 un ut uv av hmin hg hk wax0 wax1 wax3 o0
    ·exact FQ.l16 _k21 2 n2 p9 n4 Q0 Q2 n9 un ut uv hmin hg hk wax0 wax1 wax3 o0
   ·rcases nu with o0|o0
    ·exact FQ.l17 _k26 18 n2 p9 n4 Q0 Q2 n9 un ut uv av hmin hg hs lmu wax0 wax3 o0
    ·exact FQ.l16 _k21 3 n2 p9 n4 Q0 Q2 n9 un ut uv hmin hg hk lmu wax0 wax3 o0
   ·rcases h.vCases with o0|⟨o0,o5,o9,m3,u3,u6⟩
    ·exact FQ.l15 _k16 2 n2 n4 h.q.hr h.q.hs Q0 n9 un ut ue hmin hk g0x0 wax0 wax2 o0
    ·have vr:=hv o0
     rcases splitGap53 h.q.hp (by decide) (0) with o1|o1
     ·exact _E (FQ.f2 _k1 1 p9 vr o1)
     ·exact FQ.l15 _k16 3 n2 n4 Q0 Q2 n9 h.pay.pole.1 hmin ie hk g0x0 wax0 wax2 o0 u6 o1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o0|o0
   ·exact FQ.l17 _k26 19 p9 n4 Q0 Q2 n9 un ut uv av cm hmin hs rv lmu g0x0 y o0
   ·rcases nearDiv53 nuq with o1|⟨o1,o6⟩
    ·exact FQ.l16 _k21 4 p9 n4 Q0 Q2 n9 un ut uv cm hmin hk lmu g0x0 y o0 o1
    ·rcases h.bucket hg with o2|⟨o2,m8⟩|⟨o2,m8⟩|⟨o2,m8⟩
     ·exact _E (FQ.f2 _k1 2 hmin g0x0 o2)
     ·exact FQ.l16 _k21 5 p9 n4 Q0 Q2 n9 re un ut hmin hk rv g0x0 y o1 o6 m8
     ·rcases h.vCases with o7|⟨o7,u2,u5,k5,k8,k7⟩
      ·exact FQ.l16 _k21 6 n4 h.q.hs Q0 n9 un ut ue cm hmin hk y o0 o1 o6 o2 o7
      ·have vr:=hv o7
       rcases splitGap53 h.q.hp (by decide) (0) with m1|m1
       ·exact _E (FQ.f2 _k1 1 p9 vr m1)
       ·exact FQ.l16 _k21 7 n4 Q0 Q2 n9 h.pay.pole.1 cm hmin ie hk y o1 o6 o2 o7 k7 m1
     ·exact FQ.l16 _k21 8 p9 n4 Q0 Q2 n9 re un ut cm hmin hk rv y o1 o6 m8
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _E (FQ.f9 _k8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact _E (FQ.f9 _k8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact FQ.l16 _k21 9 h.q.hc h.q.he.2 h.q.hv.1 h.so h.cz un ut hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.l16 _k21 10 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av hmin hg la high.eq wax0 wax1
   ·exact FQ.l16 _k21 11 h.q.hc h.q.he.2 h.q.hi h.bi h.cz un ut uv av hmin hg la high.eq wax0 wax1 wax3
   ·exact FQ.l16 _k21 12 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av hmin hg la high.eq wax0 wax2
   ·rcases h.mains60 high with ⟨o0,o5⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3,u3⟩|⟨o0,o5,o9,m3,u3⟩
    ·exact FQ.l16 _k21 13 h.q.hc h.q.he.2 h.q.hi h.bi h.cz uv av hmin lm high.eq high.w2 g0x0 wax0 wax1 wax2 o0
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·exact FQ.l17 _k26 20 h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut yn ya hmin lm high.eq g0x0 wax0 wax1 wax2 o9 o1
     ·exact FQ.l16 _k21 14 h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 wax2 o1 o6 m5
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·exact FQ.l16 _k21 15 h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 wax2 o1
     ·exact _E (FQ.f6 _k5 4 h.q.he.2 h.q.hi high.w2 o9 o1 o6)
    ·exact FQ.l16 _k21 16 h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 o5 o9
    ·exact FQ.l16 _k21 16 h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 o5 o9
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact FQ.l15 _k16 4 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax0 wax1
    ·exact FQ.l15 _k16 5 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l16 _k21 17 h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av hmin la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l16 _k21 18 h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av cm hmin la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l16 _k21 19 h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av hmin la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryA128Fit65
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70P128u76big {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨31204381,15602316,-24569925,6043689,6241874,-12284962,-3962981,0,594662,15672942,0,5000000000,-3021694,681746,123867,247734,297179⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨o3,o4,o8,u0⟩|⟨o3,o4,o8,u0,k2⟩|⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩
  ·exact FQ.l14 _k13 19 h.q.hc h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz kz o3 o4 o8 u0
  ·exact FQ.l15 _k16 6 h.q.hc h.q.hi h.q.hv.1 h.bi un ut hmin ezr erz kz o3 o4 o8 u0 k2
  ·exact FQ.l15 _k16 7 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut hmin ezr erz o3 o4
  ·exact FQ.l15 _k16 8 un ut hmin erz h.bi o3 h.q.hi ezr o4 h.q.hc h.q.hX o8 h.q.hL h.q.hr h.q.he.1
  ·exact FQ.l15 _k16 9 un ut hmin erz h.bi o3 h.q.hi ezr o4 h.cz h.q.hc h.q.hX h.q.hL hz.hw h.q.he.1
  ·exact FQ.l15 _k16 10 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut hmin ez kwz o3 o4 o8
  ·exact FQ.l15 _k16 11 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi un ut hmin ez kz kwz o3 o4 o8
  ·exact FQ.l15 _k16 12 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz un ut hmin ez kz kwz o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩
  ·rcases hf with o0|o0
   ·exact FQ.l16 _k21 20 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg ie o4 o0
   ·exact FQ.l17 _k26 21 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie o3 o4 o0
  ·rcases hf with o0|o0
   ·exact FQ.l16 _k21 21 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv hmin hg ie o4 o8 o0
   ·exact FQ.l17 _k26 22 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie o4 o8 o0
  ·rcases hf with o0|o0
   ·exact FQ.l16 _k21 22 h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut uv hmin hg ie o3 o4 o8 o0
   ·exact FQ.l17 _k26 23 h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut av hmin hg ie her o3 o4 o8 o0
  ·exact FQ.l16 _k21 23 h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv cm hmin ie ef gr hw o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p8:=h.q.he.1;have n2:=h.q.hc;have n4:=h.q.hi;have n9:=h.cz;have Q0:=h.bi;have Q2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o0|o0
    ·exact FQ.l18 _k30 0 n2 p8 n4 Q0 Q2 n9 un ut av hmin hg ie hs hL hX wax0 wax1 o0
    ·exact FQ.l17 _k26 24 n2 n4 Q0 Q2 n9 un ut uv hmin hg ie hk hL xmu wax0 wax1 o0
   ·rcases nu with o0|o0
    ·exact FQ.l18 _k30 1 n2 p8 n4 Q0 Q2 n9 un ut av hmin hg ie hs xmu wax0 wax1 wax3 o0
    ·exact FQ.l17 _k26 25 n2 n4 Q0 Q2 n9 un ut uv hmin hg ie hk wax0 wax1 wax2 wax3 o0
   ·rcases nu with o0|o0
    ·exact FQ.l18 _k30 2 n2 p8 n4 Q0 Q2 n9 un ut av hmin hg ie hs lmu xmu wax0 wax3 o0
    ·exact FQ.l17 _k26 26 n2 n4 Q0 Q2 n9 un ut uv hmin hg ie hk lmu xmu wax0 wax3 o0
   ·exact FQ.l16 _k21 24 n2 p8 n4 h.q.hr Q0 Q2 n9 un ut hmin hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o0|o0
   ·exact FQ.l18 _k30 3 n4 h.q.ha Q0 Q2 n9 un ut av cm hmin ie hs hX lmu xmu g0x0 y o0
   ·exact FQ.l17 _k26 27 n4 Q0 Q2 n9 un ut uv cm hmin ie hk rv lmu xmu g0x0 y o0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _E (FQ.f9 _k8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact _E (FQ.f9 _k8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact FQ.l17 _k26 28 h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz un ut hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.l17 _k26 29 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie high.eq wax0 wax1
   ·exact FQ.l17 _k26 30 h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie high.eq wax0 wax1 wax2 wax3
   ·exact FQ.l17 _k26 31 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie high.eq wax0 wax1 wax2
   ·exact FQ.l16 _k21 25 h.q.hc h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨o0,o5⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3,u3⟩|⟨o0,o5,o9,m3,u3⟩
     ·exact FQ.l16 _k21 26 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz uv hmin ie high.w2 high.w5 g0x0 wax0 wax1 o0
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l17 _k27 0 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin high.eq high.w2 g0x0 wax0 wax1 o5 o1
      ·exact FQ.l17 _k27 1 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq high.w2 g0x0 wax0 wax1 o1 o6 m5
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l17 _k27 2 h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 o5 o1
      ·exact _E (FQ.f6 _k5 4 h.q.he.2 h.q.hi high.w2 o9 o1 o6)
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l17 _k27 3 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 o5 o1
      ·exact _E (FQ.f6 _k5 5 ie high.w2 o5 o1 o6)
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l17 _k27 3 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 o5 o1
      ·exact _E (FQ.f6 _k5 5 ie high.w2 o5 o1 o6)
    ·exact FQ.l16 _k21 27 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with o0|⟨o0,o5⟩|o0
   ·exact FQ.l17 _k27 4 h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin ie high.eq g0x0 g0x1 y o0
   ·exact FQ.l17 _k27 5 h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin ie high.eq g0x0 g0x1 y o0 o5
   ·exact FQ.l16 _k21 28 h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 g0x1 y o0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o0|⟨o0,o5,o9⟩|o0
   ·exact FQ.l17 _k27 6 h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av cm hmin ie high.eq g0x0 y o0
   ·exact FQ.l17 _k27 7 h.q.he.1 h.q.hi h.bi h.so h.cz un ut av cm hmin ie high.eq high.w2 g0x0 y o5 o9
   ·exact FQ.l16 _k21 29 h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv cm hmin ie high.w2 high.w5 g0x0 y o0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k27 8 h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av cm hmin ie high.eq high.w2 g0x1 y

theorem certJoin70P128u76short {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨31204381,15602316,-24569925,6043698,6241864,-12284962,-3963022,0,594707,18403019,0,5000000000,-3021671,742901,123862,247752,297170⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨o3,o4,o8,u0⟩|⟨o3,o4,o8,u0,k2⟩|⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩
  ·exact FQ.l14 _k13 20 h.q.hc h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz kz o3 o4 o8 u0
  ·exact FQ.l15 _k16 13 h.q.hc h.q.hi h.q.hv.1 h.bi un ut hmin ezr erz kz o3 o4 o8 u0 k2
  ·exact FQ.l15 _k16 14 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut hmin ezr erz o3 o4
  ·exact FQ.l15 _k16 15 un ut hmin erz h.bi o3 h.q.hi ezr o4 h.q.hc h.q.hX o8 h.q.hL h.q.hr h.q.he.1
  ·exact FQ.l15 _k16 16 un ut hmin erz h.bi o3 h.q.hi ezr o4 h.cz h.q.hc h.q.hX h.q.hL hz.hw h.q.he.1
  ·exact FQ.l15 _k16 17 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut hmin ez kwz o3 o4 o8
  ·exact FQ.l15 _k16 18 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi un ut hmin ez kz kwz o3 o4 o8
  ·exact FQ.l15 _k16 19 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz un ut hmin ez kz kwz o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩
  ·rcases hf with o0|o0
   ·exact FQ.l16 _k21 30 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg ie o4 o0
   ·exact FQ.l17 _k27 9 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie o3 o4 o0
  ·exact FQ.l16 _k21 31 h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv cm hmin ie gr her o4 o8
  ·rcases hf with o0|o0
   ·exact FQ.l16 _k22 0 h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut uv hmin hg ie o3 o4 o8 o0
   ·exact FQ.l17 _k27 10 h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin ie her o3 o4 o8 o0
  ·exact FQ.l16 _k22 1 h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv cm hmin ie ef gr hw o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p8:=h.q.he.1;have n2:=h.q.hc;have n4:=h.q.hi;have n9:=h.cz;have Q0:=h.bi;have Q2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o0|o0
    ·exact FQ.l18 _k30 4 n2 p8 n4 Q0 Q2 n9 un ut av hmin hg ie hs hL hX wax0 wax1 o0
    ·exact FQ.l17 _k27 11 n2 n4 Q0 Q2 n9 un ut uv hmin hg ie hk hL xmu wax0 wax1 o0
   ·rcases nu with o0|o0
    ·exact FQ.l18 _k30 5 n2 p8 n4 Q0 Q2 n9 un ut av hmin hg ie hs xmu wax0 wax1 wax3 o0
    ·exact FQ.l17 _k27 12 n2 n4 Q0 Q2 n9 un ut uv hmin hg ie hk wax0 wax1 wax2 wax3 o0
   ·rcases nu with o0|o0
    ·exact FQ.l18 _k30 6 n2 p8 n4 Q0 Q2 n9 un ut av hmin hg ie hs lmu xmu wax0 wax3 o0
    ·exact FQ.l17 _k27 13 n2 n4 Q0 Q2 n9 un ut uv hmin hg ie hk lmu xmu wax0 wax3 o0
   ·exact FQ.l16 _k22 2 n2 p8 n4 h.q.hr Q0 Q2 n9 un ut hmin hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o0|o0
   ·exact FQ.l18 _k30 7 n4 h.q.ha Q0 Q2 n9 un ut av cm hmin ie hs hX lmu xmu g0x0 y o0
   ·exact FQ.l17 _k27 14 p8 n4 Q0 Q2 n9 un ut cm hmin ie hk rv lmu xmu g0x0 y o0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _E (FQ.f9 _k8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact _E (FQ.f9 _k8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact FQ.l17 _k27 15 h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz un ut hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.l17 _k27 16 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie high.eq wax0 wax1
   ·exact FQ.l17 _k27 17 h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie high.eq wax0 wax1 wax2 wax3
   ·exact FQ.l17 _k27 18 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie high.eq wax0 wax1 wax2
   ·exact FQ.l16 _k22 3 h.q.hc h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨o0,o5⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3,u3⟩|⟨o0,o5,o9,m3,u3⟩
     ·exact FQ.l17 _k27 19 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz uv hmin ie lm high.eq high.w2 high.w5 g0x0 wax0 wax1 o0
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l18 _k30 8 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut yn ya hmin high.eq high.w2 g0x0 wax0 wax1 o5 o1
      ·exact FQ.l17 _k27 20 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq high.w2 g0x0 wax0 wax1 o1 o6 m5
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l17 _k27 21 h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 o5 o1
      ·exact _E (FQ.f6 _k5 4 h.q.he.2 h.q.hi high.w2 o9 o1 o6)
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l17 _k27 22 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 o5 o1
      ·exact _E (FQ.f6 _k5 5 ie high.w2 o5 o1 o6)
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l17 _k27 22 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 o5 o1
      ·exact _E (FQ.f6 _k5 5 ie high.w2 o5 o1 o6)
    ·exact FQ.l16 _k22 4 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with o0|⟨o0,o5⟩|o0
   ·exact FQ.l17 _k27 23 h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin ie high.eq g0x0 g0x1 y o0
   ·exact FQ.l17 _k27 24 h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin ie high.eq g0x0 g0x1 y o0 o5
   ·exact FQ.l16 _k22 5 h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 g0x1 y o0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o0|⟨o0,o5,o9⟩|o0
   ·exact FQ.l17 _k27 25 h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av cm hmin ie high.eq g0x0 y o0
   ·exact FQ.l17 _k27 26 h.q.he.1 h.q.hi h.bi h.so h.cz un ut av cm hmin ie high.eq high.w2 g0x0 y o5 o9
   ·exact FQ.l16 _k22 6 h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv cm hmin ie high.w2 high.w5 g0x0 y o0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k27 27 h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av cm hmin ie high.eq high.w2 g0x1 y

theorem certJoin70P128u89big {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨o3,o4,o8,u0⟩|⟨o3,o4,o8,u0,k2⟩|⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩
  ·exact FQ.l14 _k13 21 h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ezr erz o3 o4 o8 u0
  ·exact FQ.l15 _k16 20 h.q.hc h.q.hi h.q.hv.1 h.bi h.so un ut hmin ezr erz o3 o4 o8 u0 k2
  ·exact FQ.l15 _k16 21 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz un ut hmin ezr erz o3 o4
  ·exact FQ.l15 _k16 22 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi un ut hmin ezr erz o3 o4 o8
  ·exact FQ.l15 _k16 23 un ut hmin erz h.bi o3 h.q.hi ezr o4 h.cz h.q.hc h.q.hX h.q.hL hz.hw h.q.he.1
  ·exact FQ.l15 _k16 24 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut hmin ez kwz o3 o4 o8
  ·exact FQ.l15 _k16 25 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi un ut hmin ez kz kwz o3 o4 o8
  ·exact FQ.l15 _k16 26 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz un ut hmin ez kz kwz o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩
  ·rcases hf with o0|o0
   ·exact FQ.l16 _k22 7 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg ie o4 o0
   ·exact FQ.l17 _k27 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie o3 o4 o0
  ·rcases hf with o0|o0
   ·exact FQ.l16 _k22 8 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv hmin hg ie o4 o8 o0
   ·exact FQ.l17 _k27 29 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie o4 o8 o0
  ·rcases hf with o0|o0
   ·exact FQ.l16 _k22 9 h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut uv hmin hg ie o3 o4 o8 o0
   ·exact FQ.l17 _k27 30 h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut av hmin hg ie her o3 o4 o8 o0
  ·exact FQ.l16 _k22 10 h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv cm hmin ie ef gr hw o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p8:=h.q.he.1;have n2:=h.q.hc;have n4:=h.q.hi;have n9:=h.cz;have Q0:=h.bi;have Q2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o0|o0
    ·exact FQ.l18 _k30 9 n2 p8 n4 Q0 Q2 n9 un ut av hmin hg ie hs hL hX wax0 wax1 o0
    ·exact FQ.l17 _k27 31 n2 n4 Q0 Q2 n9 un ut uv hmin hg ie hk hL xmu wax0 wax1 o0
   ·rcases nu with o0|o0
    ·exact FQ.l18 _k30 10 n2 p8 n4 Q0 Q2 n9 un ut av hmin hg ie hs wax0 wax1 wax2 wax3 o0
    ·exact FQ.l17 _k28 0 n2 n4 Q0 Q2 n9 un ut uv hmin hg ie hk wax0 wax1 wax2 wax3 o0
   ·rcases nu with o0|o0
    ·exact FQ.l18 _k30 11 n2 p8 n4 Q0 Q2 n9 un ut av hmin hg ie hs lmu wax0 wax2 wax3 o0
    ·exact FQ.l17 _k28 1 n2 n4 Q0 Q2 n9 un ut uv hmin hg ie hk lmu xmu wax0 wax3 o0
   ·exact FQ.l16 _k22 11 n2 p8 n4 h.q.hr Q0 Q2 n9 un ut hmin hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o0|o0
   ·exact FQ.l18 _k30 12 n4 h.q.ha Q0 Q2 n9 un ut av cm hmin ie hk hX lmu xmu g0x0 y o0
   ·exact FQ.l17 _k28 2 n4 Q0 Q2 n9 un ut uv cm hmin ie hk rv lmu xmu g0x0 y o0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _E (FQ.f9 _k8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact _E (FQ.f9 _k8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact FQ.l18 _k30 13 h.q.hc h.q.hX h.q.hv.1 h.so h.cz un ut yn ya hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.l17 _k28 3 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin hg ie la high.eq wax0 wax1
   ·exact FQ.l17 _k28 4 h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin hg ie la high.eq wax0 wax1 wax2 wax3
   ·exact FQ.l17 _k28 5 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin hg ie la high.eq wax0 wax1 wax2
   ·exact FQ.l16 _k22 12 h.q.hc h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨o0,o5⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3,u3⟩|⟨o0,o5,o9,m3,u3⟩
     ·exact FQ.l16 _k22 13 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz uv hmin ie high.w2 high.w5 g0x0 wax0 wax1 o0
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l17 _k28 6 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin high.eq high.w2 g0x0 wax0 wax1 o5 o1
      ·exact FQ.l17 _k28 7 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq high.w2 g0x0 wax0 wax1 o1 o6 m5
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l17 _k28 8 h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 o5 o1
      ·exact _E (FQ.f6 _k5 4 h.q.he.2 h.q.hi high.w2 o9 o1 o6)
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l17 _k28 9 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 o5 o1
      ·exact _E (FQ.f6 _k5 5 ie high.w2 o5 o1 o6)
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l17 _k28 9 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 o5 o1
      ·exact _E (FQ.f6 _k5 5 ie high.w2 o5 o1 o6)
    ·exact FQ.l16 _k22 14 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with o0|⟨o0,o5⟩|o0
   ·exact FQ.l17 _k28 10 h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin ie la high.eq g0x0 g0x1 y o0
   ·exact FQ.l17 _k28 11 h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin ie la high.eq g0x0 g0x1 y o0 o5
   ·exact FQ.l16 _k22 15 h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 g0x1 y o0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o0|⟨o0,o5,o9⟩|o0
   ·exact FQ.l17 _k28 12 h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut cm hmin ie la high.eq g0x0 y o0
   ·exact FQ.l17 _k28 13 h.q.he.1 h.q.hi h.bi h.so h.cz un ut cm hmin lm la high.w2 g0x0 y o0 o5 o9
   ·exact FQ.l16 _k22 16 h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv cm hmin ie high.w2 high.w5 g0x0 y o0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k28 14 h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut cm hmin ie lm la high.eq high.w2 g0x1 y

theorem certJoin70P128u89tiny {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨150000450,87223937,-134840195,33166565,34254132,-67420097,-21748423,0,150000050,85907344,0,5000000000,-16583148,387933,679645,1359275,1631132⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨o3,o4,o8,u0⟩|⟨o3,o4,o8,u0,k2⟩|⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩
  ·exact FQ.l14 _k13 22 h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ezr erz o3 o4 o8 u0
  ·exact FQ.l15 _k16 27 h.q.hc h.q.hi h.q.hv.1 h.bi h.so un ut hmin ezr erz o3 o4 o8 u0 k2
  ·exact FQ.l15 _k16 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz un ut hmin ezr erz o3 o4
  ·exact FQ.l15 _k16 29 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi un ut hmin ezr erz o3 o4 o8
  ·exact FQ.l15 _k16 30 un ut hmin h.q.hc erz h.bi o3 h.q.hi ezr o4 h.q.hX h.q.hL h.cz hz.hw h.q.he.1
  ·exact FQ.l15 _k16 31 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut hmin ez kwz o3 o4 o8
  ·exact FQ.l15 _k17 0 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so un ut hmin ez kwz o3 o4 o8
  ·exact FQ.l15 _k17 1 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz un ut hmin ez kz kwz o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩
  ·rcases hf with o0|o0
   ·exact FQ.l16 _k22 17 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg ie o4 o0
   ·exact FQ.l17 _k28 15 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie o3 o4 o0
  ·exact FQ.l16 _k22 18 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv cm hmin ie her o4 o8
  ·rcases hf with o0|o0
   ·exact FQ.l16 _k22 19 h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut uv hmin hg ie o3 o4 o8 o0
   ·exact FQ.l17 _k28 16 h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut av hmin hg ie her o3 o4 o8 o0
  ·exact FQ.l16 _k22 20 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv cm hmin ie her hw o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p8:=h.q.he.1;have n2:=h.q.hc;have n4:=h.q.hi;have n9:=h.cz;have Q0:=h.bi;have Q2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o0|o0
    ·exact FQ.l18 _k30 14 n2 p8 n4 Q0 Q2 n9 un ut av hmin hg ie hs hL hX wax0 wax1 o0
    ·exact FQ.l17 _k28 17 n2 n4 Q0 Q2 n9 un ut uv hmin hg ie hk hL xmu wax0 wax1 o0
   ·rcases nu with o0|o0
    ·exact FQ.l18 _k30 15 n2 p8 n4 Q0 Q2 n9 un ut av hmin hg ie hs wax0 wax1 wax2 wax3 o0
    ·exact FQ.l17 _k28 18 n2 n4 Q0 Q2 n9 un ut uv hmin hg ie hk wax0 wax1 wax2 wax3 o0
   ·rcases nu with o0|o0
    ·exact FQ.l18 _k30 16 n2 p8 n4 Q0 Q2 n9 un ut av hmin hg ie hs lmu wax0 wax2 wax3 o0
    ·exact FQ.l17 _k28 19 n2 n4 Q0 Q2 n9 un ut uv hmin hg ie hk lmu xmu wax0 wax3 o0
   ·exact FQ.l16 _k22 21 n2 p8 n4 h.q.hr Q0 Q2 n9 un ut hmin hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o0|o0
   ·exact FQ.l18 _k30 17 n4 h.q.ha Q0 Q2 n9 un ut av cm hmin ie hk hX lmu xmu g0x0 y o0
   ·exact FQ.l17 _k28 20 n4 Q0 Q2 n9 un ut uv cm hmin ie hk rv lmu xmu g0x0 y o0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _E (FQ.f9 _k8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact _E (FQ.f9 _k8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact FQ.l18 _k30 18 h.q.hc h.q.hX h.q.hv.1 h.so h.cz un ut yn ya hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.l17 _k28 21 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin hg ie la high.eq wax0 wax1
   ·exact FQ.l17 _k28 22 h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin hg ie la high.eq wax0 wax1 wax2 wax3
   ·exact FQ.l17 _k28 23 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin hg ie la high.eq wax0 wax1 wax2
   ·exact FQ.l16 _k22 22 h.q.hc h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨o0,o5⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3,u3⟩|⟨o0,o5,o9,m3,u3⟩
     ·exact FQ.l16 _k22 23 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz uv hmin ie high.w2 high.w5 g0x0 wax0 wax1 o0
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l17 _k28 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin high.eq high.w2 g0x0 wax0 wax1 o5 o1
      ·exact FQ.l17 _k28 25 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq high.w2 g0x0 wax0 wax1 o1 o6 m5
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l17 _k28 26 h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 o5 o1
      ·exact _E (FQ.f6 _k5 4 h.q.he.2 h.q.hi high.w2 o9 o1 o6)
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l17 _k28 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 o5 o1
      ·exact _E (FQ.f6 _k5 5 ie high.w2 o5 o1 o6)
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l17 _k28 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 o5 o1
      ·exact _E (FQ.f6 _k5 5 ie high.w2 o5 o1 o6)
    ·exact FQ.l16 _k22 24 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k28 28 h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut av hmin ie lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k28 29 h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut av cm hmin ie lm high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k28 30 h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut cm hmin ie lm la high.eq high.w2 g0x1 y

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem Join70G128u145 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨o3,o4,o8,u0⟩|⟨o3,o4⟩|⟨o3,o4⟩|⟨o3,o4⟩|⟨o3,o4⟩
  ·rcases h.zeros60 with ⟨o0,o5⟩|⟨o0,o5⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩
   ·exact FQ.l13 _k12 10 h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.so h.cz re ezr o3 o4 u0 o0
   ·rcases step53 k (-1) with o1|o1
    ·exact FQ.l13 _k12 11 h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.cz h.pay.pole.1 re ut o3 o4 u0 o1
    ·rcases h.vCases with o2|⟨o2,m8,k3,k1,k4,u7⟩
     ·rcases step53 e (0) with o7|o7
      ·exact FQ.l13 _k12 12 h.q.hc h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 ut o3 o4 u0 o1 o2 o7
      ·exact FQ.l13 _k12 13 h.q.hc h.q.hv.1 h.bi h.cz h.pay.pole.1 re ut ez erz o3 o4 u0 o7
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o2
      exact FQ.l14 _k13 23 h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 o3 o4 u0 o5 o2 m8 u7 ve vr
   ·exact FQ.l14 _k13 24 h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez o3 o4 u0 o5 o9
   ·exact FQ.l14 _k13 24 h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez o3 o4 u0 o5 o9
   ·exact FQ.l14 _k13 24 h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez o3 o4 u0 o5 o9
   ·exact FQ.l14 _k13 24 h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez o3 o4 u0 o5 o9
   ·exact FQ.l14 _k13 24 h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez o3 o4 u0 o5 o9
  ·exact FQ.l14 _k13 25 h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz un ut hmin erz hz.hw o3 o4
  ·exact FQ.l14 _k13 26 h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz un ut hmin ez ezr hz.hw o3 o4
  ·exact FQ.l14 _k13 27 h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz un ut hmin ez ezr hz.hw o3 o4
  ·exact FQ.l14 _k13 28 h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin ez kwz o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o3,o4⟩|⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩
  ·rcases hf with o0|o0
   ·exact FQ.l15 _k17 2 h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv hmin hg o4 o0
   ·exact FQ.l16 _k22 25 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin hg o3 o4 o0
  ·rcases hf with o0|o0
   ·exact FQ.l15 _k17 3 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin hg o3 o4 o0
   ·rcases h.far1 hg more o3 with o1|o1
    ·rcases splitMultiple53 hwke (by decide) (85) with o2|o2
     ·exact _E (FQ.f10 _k9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg o3 o0 o2)
     ·rcases splitMultiple53 h.hd (by decide) (8) with o7|o7
      ·rcases h.bucket hg with m1|⟨m1,u1⟩|⟨m1,u1⟩|⟨m1,u1⟩
       ·exact FQ.l15 _k17 4 h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut ie o3 o4 o2 o7 m1
       ·exact FQ.l16 _k22 26 h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin o3 o4 o0 m1 u1
       ·exact FQ.l16 _k22 27 h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin o3 o4 o0 m1 u1
       ·exact FQ.l16 _k22 28 h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin o3 o4 o0 m1 u1
      ·rcases splitMultiple53 hwke (by decide) (96) with m1|m1
       ·exact _E (FQ.f10 _k9 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg o3 o0 o7 m1)
       ·rcases splitMultiple53 h.hd (by decide) (9) with m4|m4
        ·exact FQ.l16 _k22 29 h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm o3 o4 o0 m1 m4
        ·rcases splitMultiple53 hwke (by decide) (107) with m9|m9
         ·exact _E (FQ.f10 _k9 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg o3 o0 m4 m9)
         ·rcases splitMultiple53 h.hd (by decide) (10) with m7|m7
          ·exact FQ.l16 _k22 30 h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm o3 o4 o0 m9 m7
          ·rcases step53 k (78) with u4|u4
           ·exact FQ.l16 _k22 31 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.so h.cz un ut hg o3 o4 o0 m7 u4
           ·rcases splitMultiple53 h.hd (by decide) (11) with k0|k0
            ·exact FQ.l16 _k23 0 h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut av cm hg o3 o4 o0 u4 k0
            ·exact FQ.l16 _k23 1 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hg o3 o4 o0 k0
    ·exact FQ.l16 _k23 2 h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm hmin o3 o4 o0 o1
  ·exact FQ.l15 _k17 5 h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut cm hmin ef gr her hw o3 o8
  ·exact FQ.l15 _k17 6 h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin gr her hw o3 o8
  ·exact FQ.l15 _k17 7 h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin gr her hw o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p9:=h.q.he.2;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n2:=h.q.hc;have n9:=h.cz;have Q0:=h.bi;have Q2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o0|o0
    ·exact FQ.l17 _k28 31 n2 p9 n0 h.q.ha Q0 Q2 n9 un ut hmin hg ie hk lmu wax0 wax1 o0
    ·exact FQ.l16 _k23 3 n2 p9 n0 n1 Q0 Q2 n9 un ut hmin hg hk lmu wax0 wax1 o0
   ·rcases nu with o0|o0
    ·exact FQ.l17 _k29 0 n2 p9 n0 n1 h.q.ha Q0 Q2 n9 un ut hmin hg hk wax0 wax1 wax3 o0
    ·exact FQ.l16 _k23 4 n2 p9 n0 n1 Q0 Q2 n9 un ut hmin hg hk wax0 wax1 wax3 o0
   ·rcases nu with o0|o0
    ·exact FQ.l17 _k29 1 n2 p9 n0 n1 h.q.ha Q0 Q2 n9 un ut hmin hg hk lmu wax0 wax3 o0
    ·exact FQ.l16 _k23 5 n2 p9 n0 n1 Q0 Q2 n9 un ut hmin hg hk lmu wax0 wax3 o0
   ·rcases step53 w (1) with o0|o0
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·rcases step53 e (0) with o2|o2
      ·exact FQ.l15 _k17 8 n2 h.q.hr Q0 n9 un ut uk hmin ie hs g0x0 wax0 wax2 o1 o2
      ·exact FQ.l15 _k17 9 n2 Q0 Q2 n9 re un ut hmin hk g0x0 wax0 wax2 o0 o1 o2
     ·have vr:=hv o1
      exact FQ.l15 _k17 10 n2 p9 n1 Q0 Q2 n9 h.pay.pole.1 hmin hs g0x0 wax0 wax2 o1 m5 vr
    ·exact FQ.l15 _k17 11 n2 p9 n0 n1 Q0 Q2 n9 un ut hmin hk g0x0 wax0 wax2 o0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o0|o0
   ·exact FQ.l17 _k29 2 p9 n0 n1 h.q.ha Q0 Q2 n9 un ut cm hmin hk hL lmu g0x0 y o0
   ·exact FQ.l16 _k23 6 p9 n0 n1 Q0 Q2 n9 re un ut cm hmin hk lmu g0x0 y o0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _E (FQ.f9 _k8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact _E (FQ.f9 _k8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact FQ.l16 _k23 7 h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut hmin hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitMultiple53 hgre (by decide) (-44) with o0|o0
    ·rcases splitMultiple53 h.hd (by decide) (8) with o1|o1
     ·exact FQ.l16 _k23 8 h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut ie high.eq g0x0 wax0 wax1 o0 o1
     ·exact FQ.l16 _k23 9 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg la high.eq wax0 wax1 o1
    ·exact FQ.l16 _k23 10 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut hmin hg la high.eq wax0 wax1 o0
   ·exact FQ.l16 _k23 11 h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin hg la high.eq wax0 wax1 wax3
   ·rcases splitMultiple53 hrp (by decide) (-20) with o0|o0
    ·rcases splitMultiple53 h.hd (by decide) (8) with o1|o1
     ·exact FQ.l17 _k29 3 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz un ut yn ya la high.eq g0x0 wax0 wax2 o0 o1
     ·exact FQ.l16 _k23 12 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg la high.eq wax0 wax2 o1
    ·exact FQ.l15 _k17 12 h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin hg ie wax0 wax2 o0
   ·exact FQ.l16 _k23 13 h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut hmin lm high.eq high.w2 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact FQ.l16 _k23 14 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut hmin lm high.eq high.w2 g0x0 wax0 y7
    ·exact FQ.l16 _k23 15 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut hmin lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with o0|⟨o0,o5⟩|o0
   ·exact FQ.l16 _k23 16 h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin la high.eq g0x0 g0x1 y o0
   ·exact FQ.l16 _k23 17 h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin la high.eq g0x0 g0x1 y o0 o5
   ·rcases h.mains60 high with ⟨o1,o6⟩|⟨o1,o6,m0,m2⟩|⟨o1,o6,m0,m2⟩|⟨o1,o6,m0,m2,m6⟩|⟨o1,o6,m0,m2,m6⟩
    ·exact FQ.l16 _k23 18 h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz av hmin lm high.eq high.w2 g0x0 g0x1 y o0 o1
    ·rcases splitMultiple53 hkpe (by decide) (45) with o2|o2
     ·exact _E (FQ.f7 _k6 6 h.q.he.1 h.q.ha hmin high.eq g0x0 o0 o6 o2)
     ·rcases splitMultiple53 h.hd (by decide) (8) with o7|o7
      ·exact FQ.l16 _k23 19 h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut high.eq high.w2 g0x0 g0x1 y o0 m0 o2 o7
      ·rcases splitMultiple53 hrp (by decide) (-49) with m1|m1
       ·rcases splitMultiple53 h.hd (by decide) (9) with m4|m4
        ·exact _E (FQ.f7 _k6 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 m1 m4)
        ·exact FQ.l16 _k23 20 h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq high.w2 g0x0 g0x1 y o0 o6 m4
       ·exact FQ.l16 _k23 21 h.q.hL h.bi h.cz h.pay.pole.1 ut ie high.eq high.w2 g0x0 g0x1 y o0 o6 m0 o7 m1
    ·exact FQ.l16 _k23 22 h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin lm high.eq high.w2 g0x0 g0x1 y o0 o6
    ·exact FQ.l16 _k23 23 h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 g0x1 y o0 o6
    ·exact FQ.l16 _k23 23 h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 g0x1 y o0 o6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o0|⟨o0,o5,o9⟩|o0
   ·exact FQ.l16 _k23 24 h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut cm hmin la high.eq g0x0 y o0
   ·exact FQ.l16 _k23 25 h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut cm hmin la high.eq g0x0 y o0 o5
   ·exact FQ.l16 _k23 26 h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut cm hmin lm high.eq high.w2 g0x0 y o0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l16 _k23 27 h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut hmin lm la high.eq high.w2 g0x0 g0x1 y

theorem Join70G128u147big {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨o3,o4,o8,u0⟩|⟨o3,o4⟩|⟨o3,o4⟩|⟨o3,o4⟩|⟨o3,o4⟩
  ·exact FQ.l13 _k12 14 h.q.hc h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz kz o3 o4 u0
  ·exact FQ.l14 _k13 29 h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut hmin ezr erz o3 o4
  ·exact FQ.l14 _k13 30 un ut hmin erz h.bi ezr h.q.hi o3 o4 h.q.hL h.q.hc hz.hw h.cz h.q.he.1
  ·exact FQ.l14 _k13 31 un ut hmin erz h.bi ezr h.q.hi o3 o4 h.q.hL h.q.hc hz.hw h.cz h.q.he.1
  ·exact FQ.l14 _k14 0 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut hmin ez kz kwz o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o3,o4⟩|⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩
  ·rcases hf with o0|o0
   ·exact FQ.l15 _k17 13 h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg ie o4 o0
   ·exact FQ.l16 _k23 28 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie o3 o4 o0
  ·rcases hf with o0|o0
   ·exact FQ.l15 _k17 14 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv hmin hg ie o3 o4 o0
   ·exact FQ.l16 _k23 29 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie o3 o4 o0
  ·rcases id hp with o0|⟨o0,o5⟩|o0
   ·exact _E (FQ.f4 _k3 2 hmin o3 o0)
   ·exact FQ.l15 _k17 15 h.q.hi h.bi h.so h.cz un ut uv cm hmin ie gr her o3 o8 o5
   ·exact FQ.l15 _k17 16 h.q.hL h.q.hi h.bi h.cz un ut uv cm hmin ie gr her hw o8 o0
  ·exact FQ.l15 _k17 17 h.q.hL h.q.hi h.bi h.cz un ut uv cm hmin ie gr her hw o3 o8
  ·exact FQ.l15 _k17 18 h.q.hL h.q.hi h.bi h.cz un ut uv cm hmin ie gr her hw o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p8:=h.q.he.1;have n2:=h.q.hc;have n4:=h.q.hi;have n9:=h.cz;have Q0:=h.bi;have Q2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o0|o0
    ·exact FQ.l17 _k29 4 n2 p8 n4 Q0 Q2 n9 un ut av hmin hg ie hs hL wax0 wax1 o0
    ·exact FQ.l16 _k23 30 n2 n4 Q0 Q2 n9 un ut uv hmin hg ie hk hL wax0 wax1 o0
   ·rcases nu with o0|o0
    ·exact FQ.l17 _k29 5 n2 p8 n4 Q0 Q2 n9 un ut av hmin hg ie hs wax0 wax1 wax3 o0
    ·exact FQ.l16 _k23 31 n2 n4 Q0 Q2 n9 un ut uv hmin hg ie hk wax0 wax1 wax3 o0
   ·rcases nu with o0|o0
    ·exact FQ.l17 _k29 6 n2 p8 n4 Q0 Q2 n9 un ut av hmin hg ie hs lmu wax0 wax3 o0
    ·exact FQ.l16 _k24 0 n2 n4 Q0 Q2 n9 un ut uv hmin hg ie hk lmu wax0 wax3 o0
   ·exact FQ.l15 _k17 19 n2 p8 n4 h.q.hr Q0 Q2 n9 un ut hmin hs rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o0|o0
   ·exact FQ.l17 _k29 7 n4 h.q.ha Q0 Q2 n9 un ut av cm hmin ie hs hL lmu g0x0 y o0
   ·exact FQ.l16 _k24 1 n4 Q0 Q2 n9 un ut uv cm hmin ie hs rv lmu g0x0 y o0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _E (FQ.f9 _k8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact _E (FQ.f9 _k8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact FQ.l16 _k24 2 h.q.hc h.q.hv.1 h.so h.cz un ut av hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.l16 _k24 3 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie high.eq wax0 wax1
   ·exact FQ.l16 _k24 4 h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie high.eq wax0 wax1 wax3
   ·exact FQ.l16 _k24 5 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin hg ie high.eq wax0 wax2
   ·rcases h.mains60 high with ⟨o0,o5⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3,u3⟩|⟨o0,o5,o9,m3,u3⟩
    ·exact FQ.l16 _k24 6 h.q.hc h.q.hi h.bi h.cz uv hmin ie lm high.eq high.w2 high.w5 g0x0 wax0 wax1 wax2 o0
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·exact FQ.l16 _k24 7 h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin high.eq high.w2 g0x0 wax0 wax1 wax2 o5 o1
     ·exact FQ.l16 _k24 8 h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq high.w2 g0x0 wax0 wax1 wax2 o1 o6 m5
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·exact FQ.l16 _k24 9 h.q.hc h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 wax2 o5 o1
     ·exact _E (FQ.f6 _k5 4 h.q.he.2 h.q.hi high.w2 o9 o1 o6)
    ·exact FQ.l16 _k24 10 h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 o5 o9
    ·exact FQ.l16 _k24 10 h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 o5 o9
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨o0,o5⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3,u3⟩|⟨o0,o5,o9,m3,u3⟩
     ·exact FQ.l16 _k24 11 h.q.hc h.q.hL h.q.hi h.bi h.cz uv hmin ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 o0
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l16 _k24 12 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin high.eq high.w2 g0x0 wax0 y7 o5 o1
      ·exact FQ.l16 _k24 13 h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq high.w2 g0x0 wax0 y7 o1 o6 m5
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l16 _k24 14 h.q.hc h.q.hL h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 y7 o5 o1
      ·exact _E (FQ.f6 _k5 4 h.q.he.2 h.q.hi high.w2 o9 o1 o6)
     ·exact FQ.l16 _k24 15 h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 y7 o5 o9
     ·exact FQ.l16 _k24 15 h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 y7 o5 o9
    ·exact FQ.l15 _k17 20 h.q.hc h.q.hL h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with o0|⟨o0,o5⟩|o0
   ·exact FQ.l16 _k24 16 h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin ie high.eq g0x0 g0x1 y o0
   ·exact FQ.l16 _k24 17 h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin ie high.eq g0x0 g0x1 y o0 o5
   ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
    ·exact FQ.l16 _k24 18 h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut hmin lm high.eq high.w2 g0x0 g0x1 y o0 o1
    ·exact FQ.l16 _k24 19 h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq high.w2 g0x0 g0x1 y o0 o1 o6 m5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o0|⟨o0,o5,o9⟩|o0
   ·exact FQ.l16 _k24 20 h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av cm hmin ie high.eq g0x0 y o0
   ·exact FQ.l16 _k24 21 h.q.hi h.bi h.so h.cz un ut av cm hmin ie lm high.w2 g0x0 y o0 o5
   ·exact FQ.l15 _k17 21 h.q.hL h.q.hi h.bi h.cz un ut uv cm hmin ie high.w2 high.w5 g0x0 y o0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l16 _k24 22 h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin ie high.eq high.w2 g0x0 g0x1 y

theorem quota70g147h128small:Rules53 .g 128 ⟨31203934204,15601968602,-24570021570,5432177391,6852850894,-4430800756,-3337834626,0,300611302,16715818041,0,100000006000,-3691263584,100,363242458,0,248699972⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨o3,o4,o8,u0⟩|⟨o3,o4⟩|⟨o3,o4⟩|⟨o3,o4⟩|⟨o3,o4⟩
  ·exact FQ.l13 _k12 15 h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.so h.cz un ut ezr o3 o4 u0
  ·exact FQ.l13 _k12 16 un ut o3 o4 h.q.hL erz h.bi h.q.he.1 ezr h.q.hi h.q.hc h.q.hr h.cz
  ·exact FQ.l13 _k12 17 o3 o4 un ut h.q.hL erz h.bi h.q.he.1 ezr h.q.hi h.q.hc h.q.hr h.cz
  ·exact FQ.l13 _k12 18 o3 o4 un ut h.q.hL erz h.bi h.q.he.1 ezr h.q.hi h.q.hc h.q.hr h.cz
  ·exact FQ.l13 _k12 19 ut un o3 h.q.hL kz h.bi h.q.hi ez kwz o4 uv h.q.hc h.cz
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o3,o4⟩|⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩
  ·rcases hf with o0|o0
   ·exact FQ.l14 _k14 1 hg o4 un ut h.q.hL cm h.q.hi h.bi ie uv o0 h.q.hK h.so h.cz
   ·exact FQ.l15 _k17 22 hg o4 ut un h.q.hL cm h.so h.q.hi h.bi o0 ie h.q.he.1 h.q.ha o3 h.cz
  ·rcases hf with o0|o0
   ·exact FQ.l14 _k14 2 hg o4 ut un h.q.hL cm h.q.hi o3 o0 h.bi ie h.so uv h.cz
   ·rcases h.far1 hg more o3 with o1|o1
    ·rcases splitGap53 h.q.hp (by decide) (70) with o2|o2
     ·exact FQ.l15 _k17 23 hg o2 o4 o3 ut un h.q.hL cm h.so o0 h.q.ha h.bi h.q.hi h.q.hv.1 h.cz
     ·rcases h.bucket hg with o7|⟨o7,u2⟩|⟨o7,u2⟩|⟨o7,u2⟩
      ·exact FQ.l14 _k14 3 o2 o7 o4 ut un h.q.hL h.q.hi o3 ie h.bi h.so h.q.he.1 h.q.hc h.cz
      ·exact FQ.l15 _k17 24 o7 o4 ut un o3 h.q.hL h.so h.q.hi h.bi o0 ie h.q.he.1 h.q.ha u2 h.cz
      ·exact FQ.l15 _k17 25 o7 o4 ut un o3 h.q.hL h.so h.q.hi h.bi o0 ie h.q.he.1 h.q.ha u2 h.cz
      ·exact FQ.l15 _k17 26 o7 o4 ut un u2 o3 h.q.hL h.so h.q.hi h.bi o0 ie h.q.he.1 h.q.ha h.cz
    ·exact FQ.l15 _k17 27 o1 o4 ut un o3 h.q.hL cm h.so h.q.hi h.bi o0 ie h.q.he.1 h.q.ha h.cz
  ·rcases id hp with o0|⟨o0,o5⟩|o0
   ·exact _E (FQ.f3 _k2 1 o3 o0)
   ·exact FQ.l14 _k14 4 o8 hg ut un o3 her cm h.q.hi ie h.bi h.so gr o5 h.cz
   ·exact FQ.l14 _k14 5 o0 o8 un ut h.q.hL cm h.q.hi her h.bi ie uv hw gr h.cz
  ·exact FQ.l14 _k14 6 o3 un ut o8 h.q.hL cm h.q.hi her h.bi ie uv hw gr h.cz
  ·exact FQ.l14 _k14 7 o3 o4 un ut h.q.hL cm h.q.hi her h.bi ie uv hw gr h.cz
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p8:=h.q.he.1;have n2:=h.q.hc;have n4:=h.q.hi;have n9:=h.cz;have Q0:=h.bi;have Q2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o0|o0
    ·exact FQ.l16 _k24 23 hg ut un wax1 wax0 Q2 n4 Q0 o0 ie p8 h.q.ha hk hL n2 n9
    ·exact FQ.l15 _k17 28 hg wax0 ut un wax1 n4 o0 Q0 ie Q2 uv hk hL n2 n9
   ·rcases nu with o0|o0
    ·exact FQ.l16 _k24 24 hg wax0 ut un wax1 wax3 Q2 n4 Q0 o0 ie p8 h.q.ha hk n2 n9
    ·exact FQ.l15 _k17 29 hg wax0 ut un wax1 wax3 n4 o0 Q0 ie Q2 uv hk n2 n9
   ·rcases nu with o0|o0
    ·exact FQ.l16 _k24 25 hg wax0 wax3 ut un wax1 Q2 n4 Q0 o0 ie p8 h.q.ha hk n2 n9
    ·exact FQ.l15 _k17 30 wax0 hg wax3 ut un wax1 n4 o0 Q0 ie Q2 uv hk n2 n9
   ·exact FQ.l14 _k14 8 g0x0 wax2 ut un wax0 rv Q0 p8 Q2 n4 hk n2 h.q.hr n9
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o0|o0
   ·exact FQ.l16 _k24 26 g0x0 ut un y cm lmu Q2 n4 Q0 o0 ie p8 h.q.ha hk hL n9
   ·exact FQ.l15 _k17 31 g0x0 un ut y lmu cm n4 ie Q0 Q2 o0 ue h.q.hs hs n9
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _E (FQ.f8 _k7 14 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact _E (FQ.f8 _k7 15 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact FQ.l15 _k18 0 hg wax0 wax2 un ut h.q.hv.1 h.so hw av high.eq ie la wax1 h.q.hc h.cz
   ·rcases splitGap53 h.q.hp (by decide) (57) with o0|o0
    ·exact FQ.l15 _k18 1 hg o0 wax0 un ut wax1 h.q.hL high.eq la av h.q.hv.1 h.so ie h.q.hc h.cz
    ·rcases h.highCash64 high with ⟨o1,o6⟩|o1|⟨o1,o6,m0,m2⟩|⟨o1,o6,m0,m2⟩
     ·exact FQ.l15 _k18 2 o0 o1 wax1 g0x0 wax0 h.q.hL h.q.hi h.so h.bi ie h.q.he.1 av high.eq h.q.hc h.cz
     ·exact FQ.l15 _k18 3 g0x0 o0 wax0 ut un wax1 h.q.hL h.q.hi ie high.eq h.bi h.q.he.1 o1 h.q.hc h.cz
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o2|o2
      ·exact _E (FQ.f2 _k1 0 ay o6 o2)
      ·rcases step53 r (116) with o7|o7
       ·exact _E (FQ.f9 _k8 3 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 o0 o6 o7)
       ·exact FQ.l15 _k18 4 o7 g0x0 wax1 h.pay.pole.1 wax0 h.q.hL h.q.hi h.bi ie h.so ut high.eq o6 h.q.hc h.cz
     ·exact _E (FQ.f9 _k8 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 m0)
   ·exact FQ.l15 _k18 5 hg wax0 un ut wax3 h.so av h.bi h.q.hi h.q.he.1 high.eq ie wax1 h.q.hc h.cz
   ·rcases step53 r (89) with o0|o0
    ·exact FQ.l15 _k18 6 hg o0 wax0 un ut av h.q.hv.1 high.eq h.so h.q.hL ie h.q.he.2 h.q.hc wax2 h.cz
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·rcases step53 a (0) with o2|o2
      ·exact FQ.l15 _k18 7 g0x0 o0 wax0 ut un h.q.hL o1 high.eq h.q.hi h.bi h.q.he.1 o2 h.q.hc wax2 h.cz
      ·rcases step53 k (83) with o7|o7
       ·exact FQ.l14 _k14 9 o7 wax0 o0 g0x0 ut un h.so h.q.hL h.q.hv.1 ie h.bi h.q.hc wax2 h.cz
       ·exact FQ.l15 _k18 8 o7 wax0 ut un h.q.hL o1 g0x0 h.q.hi h.bi h.q.he.1 high.eq o2 h.q.hc wax2 h.cz
     ·exact FQ.l15 _k18 9 hg wax0 h.pay.pole.1 h.q.hL h.q.hi h.so ie h.bi high.eq o1 o6 m5 h.q.hc wax2 h.cz
   ·rcases h.mains60 high with ⟨o0,o5⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3,u3⟩|⟨o0,o5,o9,m3,u3⟩
    ·exact FQ.l15 _k18 10 wax0 g0x0 o0 wax2 h.q.hi h.bi lm ie high.eq high.w2 av uv wax1 h.q.hc h.cz
    ·rcases splitGap53 h.q.hp (by decide) (42) with o1|o1
     ·exact FQ.l15 _k18 11 o1 hg wax0 wax2 h.pay.pole.1 high.w2 h.q.hv.1 h.bi high.eq h.q.he.2 h.q.ha ut wax1 h.q.hc h.cz
     ·rcases h.vCases with o2|⟨o2,m8,k3,k1,k4,u7⟩
      ·exact FQ.l15 _k18 12 g0x0 wax0 o1 wax2 h.pay.pole.1 o2 h.q.he.1 h.q.hi h.bi high.eq o5 ut wax1 h.q.hc h.cz
      ·exact FQ.l15 _k18 13 g0x0 o1 wax0 wax2 h.pay.pole.1 h.q.hi ie high.eq h.bi o2 m8 u7 wax1 h.q.hc h.cz
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·exact FQ.l15 _k18 14 wax0 g0x0 wax2 h.pay.pole.1 o1 lm high.eq o5 h.q.hi h.bi ut h.q.ha wax1 h.q.hc h.cz
     ·exact _E (FQ.f6 _k5 4 h.q.he.2 h.q.hi high.w2 o9 o1 o6)
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o2|o2
      ·exact _E (FQ.f8 _k7 12 h.q.hv.1 ay ie lm high.eq o5 o2)
      ·rcases step53 k (106) with o7|o7
       ·exact FQ.l16 _k24 27 wax0 g0x0 o7 wax2 h.pay.pole.1 lm high.eq ie h.bi o2 ut ya h.q.hv.1 wax1 h.q.hc h.cz
       ·exact FQ.l15 _k18 15 wax0 o7 hg wax2 h.pay.pole.1 o1 h.q.he.1 h.q.hi h.bi high.eq o5 ut wax1 h.q.hc h.cz
     ·exact _E (FQ.f6 _k5 5 ie high.w2 o5 o1 o6)
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o2|o2
      ·exact _E (FQ.f8 _k7 12 h.q.hv.1 ay ie lm high.eq o5 o2)
      ·rcases step53 k (106) with o7|o7
       ·exact FQ.l16 _k24 27 wax0 g0x0 o7 wax2 h.pay.pole.1 lm high.eq ie h.bi o2 ut ya h.q.hv.1 wax1 h.q.hc h.cz
       ·exact FQ.l15 _k18 15 wax0 o7 hg wax2 h.pay.pole.1 o1 h.q.he.1 h.q.hi h.bi high.eq o5 ut wax1 h.q.hc h.cz
     ·exact _E (FQ.f6 _k5 5 ie high.w2 o5 o1 o6)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨o0,o5⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3,u3⟩|⟨o0,o5,o9,m3,u3⟩
     ·exact FQ.l15 _k18 16 wax0 g0x0 y7 o0 h.q.hL h.q.hi h.bi lm ie high.eq high.w2 av uv h.q.hc h.cz
     ·rcases splitGap53 h.q.hp (by decide) (42) with o1|o1
      ·exact FQ.l15 _k18 17 o1 hg wax0 y7 h.pay.pole.1 high.w2 h.q.hL h.q.hv.1 h.bi high.eq h.q.he.2 h.q.ha ut h.q.hc h.cz
      ·rcases h.vCases with o2|⟨o2,m8,k3,k1,k4,u7⟩
       ·exact FQ.l15 _k18 18 g0x0 wax0 o1 y7 h.pay.pole.1 h.q.hL o2 h.q.he.1 h.q.hi h.bi high.eq o5 ut h.q.hc h.cz
       ·exact FQ.l15 _k18 19 g0x0 o1 wax0 y7 h.pay.pole.1 h.q.hi h.q.hL ie high.eq h.bi o2 m8 u7 h.q.hc h.cz
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l15 _k18 20 wax0 g0x0 y7 h.pay.pole.1 h.q.hL o1 lm high.eq o5 h.q.hi h.bi ut h.q.ha h.q.hc h.cz
      ·exact _E (FQ.f6 _k5 4 h.q.he.2 h.q.hi high.w2 o9 o1 o6)
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o2|o2
       ·exact _E (FQ.f8 _k7 12 h.q.hv.1 ay ie lm high.eq o5 o2)
       ·rcases step53 k (138) with o7|o7
        ·exact FQ.l16 _k24 28 wax0 o7 g0x0 y7 h.pay.pole.1 lm high.eq h.q.hL ie h.bi ut o2 ya h.q.hv.1 h.q.hc h.cz
        ·exact FQ.l15 _k18 21 eq7 o7 hg y7 h.pay.pole.1 h.q.hL o1 h.q.he.1 h.q.hi h.bi high.eq o5 ut h.q.hc h.cz
      ·exact _E (FQ.f6 _k5 5 ie high.w2 o5 o1 o6)
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o2|o2
       ·exact _E (FQ.f8 _k7 12 h.q.hv.1 ay ie lm high.eq o5 o2)
       ·rcases step53 k (138) with o7|o7
        ·exact FQ.l16 _k24 28 wax0 o7 g0x0 y7 h.pay.pole.1 lm high.eq h.q.hL ie h.bi ut o2 ya h.q.hv.1 h.q.hc h.cz
        ·exact FQ.l15 _k18 21 eq7 o7 hg y7 h.pay.pole.1 h.q.hL o1 h.q.he.1 h.q.hi h.bi high.eq o5 ut h.q.hc h.cz
      ·exact _E (FQ.f6 _k5 5 ie high.w2 o5 o1 o6)
    ·exact FQ.l15 _k18 22 ge8 g0x0 wax1 ut un h.q.hL h.q.hi h.bi ie lm high.eq high.w2 av h.q.hc h.cz
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with o0|⟨o0,o5⟩|o0
   ·exact FQ.l15 _k18 23 g0x0 o0 un ut y h.q.hL h.so av h.bi h.q.hi h.q.he.1 high.eq ie g0x1 h.cz
   ·exact FQ.l15 _k18 24 g0x0 o0 un ut y h.so av h.bi h.q.hi h.q.he.1 high.eq ie o5 g0x1 h.cz
   ·exact FQ.l15 _k18 25 o0 g0x0 ut un y h.q.hL h.q.hi h.bi ie lm high.eq high.w2 av g0x1 h.cz
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o0|⟨o0,o5,o9⟩|o0
   ·exact FQ.l15 _k18 26 g0x0 o0 un ut y h.q.hL h.so av h.bi h.q.hi h.q.he.1 high.eq ie g0x1 h.cz
   ·exact FQ.l15 _k18 27 g0x0 o0 un ut y h.q.hi h.bi h.so av ie lm h.q.he.1 o5 g0x1 h.cz
   ·exact FQ.l15 _k18 28 o0 g0x0 ut un y h.q.hL h.q.hi h.bi ie lm high.eq high.w2 av g0x1 h.cz
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l15 _k18 29 ut un g0x1 y h.q.hL g0x0 h.q.hi ie la h.bi lm h.q.he.1 high.w2 h.q.ha h.cz

theorem quota70g147h256three:Rules53 .g 256 ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨o3,o4,o8,u0⟩|⟨o3,o4⟩|⟨o3,o4⟩|⟨o3,o4⟩|⟨o3,o4⟩
  ·exact FQ.l13 _k12 20 h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ezr erz o3 o4 u0
  ·exact FQ.l13 _k12 21 h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz un ut ezr erz o3 o4
  ·exact FQ.l13 _k12 22 o3 o4 un ut h.q.hL erz h.bi ezr h.q.hi h.q.hc h.cz h.q.hr h.q.hv.1
  ·exact FQ.l13 _k12 23 o3 o4 un ut h.q.hL erz h.bi ezr h.q.hi h.q.hc h.cz h.q.hv.1 h.q.hr
  ·exact FQ.l13 _k12 24 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut ez kz kwz o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o3,o4⟩|⟨o3,o4⟩|⟨o3,o4,o8⟩|⟨o3,o4,o8⟩|⟨o3,o4⟩
  ·rcases hf with o0|o0
   ·exact FQ.l14 _k14 10 h.q.hL h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv cm hg o4 o0
   ·exact FQ.l15 _k18 30 h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hg o3 o4 o0
  ·rcases hf with o0|o0
   ·exact FQ.l14 _k14 11 h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hg o3 o4 o0
   ·exact FQ.l15 _k18 31 h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hg o3 o4 o0
  ·rcases id hp with o0|⟨o0,o5⟩|o0
   ·exact _E (FQ.f3 _k2 2 o3 o0)
   ·exact FQ.l14 _k14 12 h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm gr her o3 o8 o5
   ·exact FQ.l14 _k14 13 h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw o8 o0
  ·exact FQ.l14 _k14 14 h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw o3 o8
  ·exact FQ.l14 _k14 15 h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw o3 o4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p9:=h.q.he.2;have n2:=h.q.hc;have n4:=h.q.hi;have n9:=h.cz;have Q0:=h.bi;have Q2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o0|o0
    ·exact FQ.l16 _k24 29 n2 p9 n4 Q0 Q2 n9 un ut uv av hg hk hL wax0 wax1 o0
    ·exact FQ.l15 _k19 0 n2 p9 n4 Q0 Q2 n9 un ut uv hg hk hL wax0 wax1 o0
   ·rcases nu with o0|o0
    ·exact FQ.l16 _k24 30 n2 p9 n4 Q0 Q2 n9 un ut uv av hg hk wax0 wax1 wax3 o0
    ·exact FQ.l15 _k19 1 n2 p9 n4 Q0 Q2 n9 un ut uv hg hk wax0 wax1 wax3 o0
   ·rcases nu with o0|o0
    ·exact FQ.l16 _k24 31 n2 p9 n4 Q0 Q2 n9 un ut uv av hg hk wax0 wax1 wax3 o0
    ·exact FQ.l15 _k19 2 n2 p9 n4 Q0 Q2 n9 un ut uv hg hk wax0 wax1 wax3 o0
   ·rcases h.vCases with o0|⟨o0,o5,o9,m3,u3,u6⟩
    ·exact FQ.l14 _k14 16 n2 n4 h.q.hr h.q.hs Q0 n9 un ut ue hk g0x0 wax0 wax2 o0
    ·have vr:=hv o0
     rcases splitGap53 h.q.hp (by decide) (0) with o1|o1
     ·exact _E (FQ.f2 _k1 1 p9 vr o1)
     ·exact FQ.l14 _k14 17 n2 n4 Q0 Q2 n9 h.pay.pole.1 ie hk g0x0 wax0 wax2 o0 u6 o1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o0|o0
   ·exact FQ.l16 _k25 0 p9 n4 Q0 Q2 n9 un ut uv av cm hk hL lmu g0x0 y o0
   ·exact FQ.l15 _k19 3 p9 n4 Q0 Q2 n9 un ut uv cm hs rv lmu g0x0 y o0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _E (FQ.f8 _k7 16 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact _E (FQ.f8 _k7 17 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact FQ.l15 _k19 4 h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (115) with o0|o0
    ·exact FQ.l15 _k19 5 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut av hg la high.eq wax0 wax1 o0
    ·exact FQ.l14 _k14 18 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv ie g0x0 wax0 wax1 o0
   ·exact FQ.l15 _k19 6 h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg high.eq wax0 wax1 wax3
   ·rcases step53 r (180) with o0|o0
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·rcases splitGap53 h.q.hp (by decide) (89) with o2|o2
      ·exact FQ.l15 _k19 7 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz un ut hg la high.eq wax0 wax2 o2
      ·exact FQ.l14 _k14 19 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut g0x0 wax0 wax2 o1 o2
     ·exact _E (FQ.f5 _k4 6 hg high.eq wax0 o0 o6 m2)
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·exact FQ.l14 _k14 20 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut g0x0 wax0 wax2 o0 o1
     ·exact FQ.l15 _k19 8 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq g0x0 wax0 wax2 o0 o1 o6 m5
   ·rcases h.mains60 high with ⟨o0,o5⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3,u3⟩|⟨o0,o5,o9,m3,u3⟩
    ·exact FQ.l14 _k14 21 h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz uv high.w2 high.w5 g0x0 wax0 wax1 wax2 o0
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·rcases step53 k (213) with o2|o2
      ·exact FQ.l15 _k19 9 h.q.hc h.q.ha h.bi h.cz h.pay.pole.1 ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 o1 o2
      ·exact FQ.l15 _k19 10 h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 o1 o2
     ·rcases splitGap53 h.q.hp (by decide) (85) with o2|o2
      ·exact _E (FQ.f7 _k6 8 h.q.he.2 h.q.hv.2 hg high.eq high.w2 o1 o6 o2)
      ·exact FQ.l15 _k19 11 h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 o1 o6 m5 o2
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·rcases step53 k (213) with o2|o2
      ·exact _E (FQ.f8 _k7 18 h.q.he.2 lm high.eq g0x0 wax0 o5 o1 o2)
      ·exact FQ.l15 _k19 10 h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 o1 o2
     ·exact _E (FQ.f6 _k5 4 h.q.he.2 h.q.hi high.w2 o9 o1 o6)
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·exact FQ.l15 _k19 12 h.q.hc h.q.he.1 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 o5 o1
     ·exact _E (FQ.f6 _k5 5 ie high.w2 o5 o1 o6)
    ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
     ·exact FQ.l15 _k19 12 h.q.hc h.q.he.1 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 o5 o1
     ·exact _E (FQ.f6 _k5 5 ie high.w2 o5 o1 o6)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨o0,o5⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3⟩|⟨o0,o5,o9,m3,u3⟩|⟨o0,o5,o9,m3,u3⟩
     ·exact FQ.l14 _k14 22 h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz uv high.w2 high.w5 g0x0 wax0 y7 o0
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·rcases step53 k (277) with o2|o2
       ·exact FQ.l15 _k19 13 h.q.hc h.q.hL h.q.ha h.bi h.cz h.pay.pole.1 ut lm high.eq high.w2 g0x0 wax0 y7 o1 o2
       ·exact FQ.l15 _k19 14 h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 eq7 y7 o1 o2
      ·rcases splitGap53 h.q.hp (by decide) (85) with o2|o2
       ·exact _E (FQ.f7 _k6 8 h.q.he.2 h.q.hv.2 hg high.eq high.w2 o1 o6 o2)
       ·exact FQ.l15 _k19 15 h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 y7 o1 o6 m5 o2
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·rcases step53 k (277) with o2|o2
       ·exact _E (FQ.f8 _k7 19 h.q.he.2 lm high.eq g0x0 wax0 o5 o1 o2)
       ·exact FQ.l15 _k19 14 h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 eq7 y7 o1 o2
      ·exact _E (FQ.f6 _k5 4 h.q.he.2 h.q.hi high.w2 o9 o1 o6)
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l15 _k19 16 h.q.hc h.q.hL h.q.he.1 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 y7 o5 o1
      ·exact _E (FQ.f6 _k5 5 ie high.w2 o5 o1 o6)
     ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
      ·exact FQ.l15 _k19 16 h.q.hc h.q.hL h.q.he.1 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 y7 o5 o1
      ·exact _E (FQ.f6 _k5 5 ie high.w2 o5 o1 o6)
    ·exact FQ.l14 _k14 23 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with o0|⟨o0,o5⟩|o0
   ·exact FQ.l15 _k19 17 h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x0 g0x1 y o0
   ·exact FQ.l15 _k19 18 h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x0 g0x1 y o0 o5
   ·rcases h.mains60 high with ⟨o1,o6⟩|⟨o1,o6,m0,m2⟩|⟨o1,o6,m0,m2⟩|⟨o1,o6,m0,m2,m6⟩|⟨o1,o6,m0,m2,m6⟩
    ·exact FQ.l14 _k14 24 h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz uv high.w2 high.w5 g0x0 g0x1 y o0 o1
    ·rcases h.vCases with o2|⟨o2,m8,k3,k1,k4,u7⟩
     ·exact FQ.l16 _k25 1 h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut yn ya lm high.eq g0x0 g0x1 y o0 m0 o2
     ·exact FQ.l15 _k19 19 h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y o0 o2 m8 u7
    ·rcases h.vCases with o2|⟨o2,m8,k3,k1,k4,u7⟩
     ·exact FQ.l15 _k19 20 h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 g0x1 y o0 o2
     ·exact _E (FQ.f6 _k5 4 h.q.he.2 h.q.hi high.w2 m0 o2 m8)
    ·exact FQ.l15 _k19 21 h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 g0x1 y o0 o6 m0
    ·exact FQ.l15 _k19 21 h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 g0x1 y o0 o6 m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o0|⟨o0,o5,o9⟩|o0
   ·exact FQ.l15 _k19 22 h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x0 g0x1 y o0
   ·rcases h.vCases with o1|⟨o1,o6,m0,m2,m6,m5⟩
    ·exact FQ.l15 _k19 23 h.q.he.2 h.q.hi h.bi h.cz un ut lm la high.eq g0x0 g0x1 y o0 o5 o1
    ·exact FQ.l15 _k19 24 h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y o0 o5 o1 o6 m5
   ·exact FQ.l14 _k14 25 h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 g0x1 y o0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l15 _k19 25 h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

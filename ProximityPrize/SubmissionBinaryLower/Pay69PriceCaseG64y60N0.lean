import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F754_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def rv:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def rw:=m 4 (a (s v3 v4) v7)
def rx:=s (m 8 v3) (m 4 v7)
def ry:=s (s (s (m 5 (a (a rx v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def rz:=a (a (a (a (a (a (a (m 1000003000 (s v0 v1)) (m 979067899 v1)) (m (-939808584) v2)) (m 230460642 v3)) (m 537175735 (s v4 v5))) (m (-767620377) v6)) (m (-166405501) (s v7 v5))) (m 28325877 v8)
def rA:=a (a (a (a (a (a (a (m 354766984 (s v0 v1)) (m 252018483 v1)) (m (-350672249) v2)) (m 77211979 v3)) (m 210593330 (s v4 v5))) (m (-287789309) v6)) (m (-61236274) (s v7 v5))) (m 12613706 v8)
def rB:=a (a (a (a (a (a (a (m 330168777 (s v0 v1)) (m 260222239 v1)) (m (-358433305) v2)) (m 97791434 v3)) (m 196400381 (s v4 v5))) (m 193252401 v6)) (m (-3139980) (s v7 v5))) (m 88171513 v8)
def rC:=m 2 (k 64)
def rD:=s v10 (m 2 v5)
def rE:=s (a (m 5 (a (a rx v16) v6)) (m 15 v6)) (m 42 v0)
def rF:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def rG:=a (a rv (k 31)) (m 15 v15)
def rH:=a (a rv (k 21)) (m 15 v15)
def rI:=m 6 (k 64)
def rJ:=s (a (m 3 v6) v2) (m 2 v0)
def rK:=m 3 (k 64)
def rL:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def rM:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def rN:=m (-2) (k 64)
def rO:=s (s rx (k 34)) (m 31 v0)
def rP:=m (-6) (k 64)
def rQ:=m (-4) (k 64)
def rR:=m (-3) (k 64)
def rS:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def rT:=m 4 (a (s v0 v1) v2)
def rU:=m 4 (a (s v4 v7) v5)
def rV:=m (-12) (k 64)
def rW:=m 4 v11
def rX:=m 2 (k 21)
def rY:=m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))
def rZ:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def t0:=a (a rx v15) v6
def t1:=s v16 v17
def t2:=a v4 v0
def t3:=m 2 v11
def t4:=m 5 (a (a rx v16) v6)
def t5:=m 5 (k 64)
def t6:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def t7:=s (m 2 v3) v7
def t8:=a z0 z1
def t9:=s v4 v6
def ta:=m 2 (a (k 21) z1)
def j7:=L v0 z0
def jC:=L (k 2) v0
def oI:=L rC v0
def q1:=E v0 (k 64)
def hC:=L (k 64) v0
def js:=L (m 4 v0) v1
def r2:=L v1 (k 64)
def r7:=L v1 rC
def rh:=L v1 rK
def e:=L z0 v0
def lM:=L (m 4 (a (k 23) z1)) (s v1 (m 2 v0))
def eC:=L v1 z0
def o1:=L (a (k 100) z1) v1
def oa:=L (s v1 (m 2 v0)) (m 4 (k 25))
def om:=L (a (s v0 (m 2 v1)) z1) v2
def oy:=L v2 (s v0 (m 2 v1))
def oC:=L rC rT
def oG:=L rT (k 64)
def jP:=E rT rC
def jQ:=L rK rT
def dc:=L v0 z1
def oL:=L v1 v2
def oP:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def jS:=L v3 z0
def fe:=L t8 v1
def oR:=E v1 (s (a (m 2 v0) v2) v3)
def oT:=E (m 4 (a (s v4 v3) v1)) rI
def oV:=L (k 3) v2
def oX:=L (a (k 53) z1) v4
def oZ:=L v3 (k 44)
def b4:=L z0 v1
def q3:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def q4:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def q8:=E v4 z1
def la:=E v5 z1
def qb:=G (m 2 (s (m 3 v2) (m 2 v3))) (a (m 3 (s v1 v4)) v0)
def qc:=E v3 rC
def qf:=L (k 2) (s (a (m 3 v0) v5) (m 2 v4))
def b8:=L v5 z0
def qj:=L (s v2 v0) (m 2 (k 42))
def fo:=L (a v1 v0) z1
def i:=L z0 v2
def gm:=L (k 64) v3
def qG:=L (a v1 v0) v4
def qO:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def qR:=L v5 (k 42)
def fT:=L (a v2 v1) z1
def qS:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def qT:=L (s v4 v0) rX
def qU:=L (k 3) v5
def lE:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def lF:=E v5 (s (a (m 2 v2) v3) v1)
def jt:=E v2 (k 64)
def qV:=L (s v1 v0) rX
def qW:=L (a (k 85) z1) v5
def qX:=L v4 z0
def qY:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def qZ:=E v6 (s (a (m 2 v3) v2) v4)
def r0:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def r1:=L v4 (k 42)
def r3:=L (a v1 v2) z1
def r4:=E v4 (s (a (m 2 v3) v5) v6)
def r5:=L v4 (s (a (m 2 v6) v1) (m 4 v2))
def lG:=L (s v6 v0) rX
def dM:=E v2 z1
def ju:=L (a v1 v0) v2
def lH:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def lI:=E v6 (s (a (m 2 v4) v5) v3)
def hH:=E v4 (k 64)
def r6:=L (a (k 85) z1) v6
def r8:=L (s v1 v2) v1
def r9:=L t2 v5
def ra:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def rb:=L ta (s v6 v5)
def rc:=L (m 2 (a z1 z1)) (s v1 v2)
def rd:=L v6 (k 44)
def re:=L (m 5 v3) (a (a (s (a (m 4 v4) (m 4 v5)) (m 2 v2)) (m 5 v1)) (k 2))
def rf:=E (m 4 (a (s v6 v5) v3)) rI
def lJ:=L v6 (k 53)
def rg:=L (a (k 44) z1) v5
def b1:=L v2 z0
def gn:=L z0 v3
def jv:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def hI:=L (k 64) v6
def lK:=L (a v7 z1) v5
def jw:=E v5 (s (a (m 2 v6) v2) v7)
def ri:=E rU (m 0 (k 64))
def rj:=E rU (m 1 (k 64))
def rk:=E rU t5
def rl:=L v7 (k 44)
def rm:=E (m 4 (a (s v6 v1) v5)) rI
def rn:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def ro:=L v7 z0
def lL:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def rp:=L (s (m 2 v5) (m 2 v2)) v6
def rq:=L v5 (a v7 v2)
def rr:=L rK rU
def rs:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def rt:=E (m 4 (a (s v7 v3) v6)) rI
def ru:=L v7 (k 52)
def lN:=E v1 (s (a (m 2 v2) v3) v4)
def lO:=E (m 4 (a (s v5 v4) v1)) rI
def lP:=L (s (a (a (s (m 2 v4) v1) z1) v0) v3) (s (a (m 3 v0) v6) (m 2 v7))
def lQ:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v5) (m 4 v1)) v3) v0)) (m 15 v0)) (m 42 v7)) (k 31)) (m 15 v3)) (m 20 (s (a (m 3 v0) v6) (m 2 v7)))) (m 2 v8)
def fL:=L v6 z0
def lR:=L (a (k 53) z1) v5
def lS:=L v8 (k 194)
def jD:=E v3 (s (a (m 2 v4) v5) v6)
def lT:=E v4 rC
def lU:=L (m 11 (k 64)) (m 4 (a (s v7 v6) v3))
def jE:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def jF:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def lV:=L (s v6 v0) (m 2 (k 42))
def j8:=L v8 (k 53)
def lW:=E v5 (s (a (m 2 v6) v7) v8)
def lX:=E (m 4 (a (s v4 v8) v5)) t5
def lY:=L (s v8 v0) (m 2 (k 22))
def jG:=L (k 3) v7
def lZ:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def o0:=L (k 64) v5
def o2:=L (a v2 v0) v6
def o3:=E v4 (s (a (m 2 v5) v7) v8)
def o4:=E (m 4 (a (s v3 v8) v4)) t5
def o5:=L (m 2 (a (k 22) z1)) (s v8 v6)
def o6:=L v8 (k 46)
def o7:=L (a (a (s (s (s (m 8 v3) (m 4 v4)) (k 34)) (m 31 v2)) v5) v0) v6
def o8:=E v4 (s (a (m 2 v7) v5) v8)
def jH:=E v7 (k 64)
def o9:=E (m 4 (a (s v3 v8) v4)) rI
def jI:=L (s v8 v0) rX
def ob:=L v6 (k 14)
def cI:=L (a (k 52) z1) v3
def oc:=L v1 (a z1 (s v1 v2))
def od:=L (a v3 v0) v4
def oe:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def og:=E v7 (s (a (m 2 v6) v1) v5)
def oh:=E v6 (k 64)
def oi:=E (m 4 (a (s v8 v5) v7)) rI
def oj:=L ta (s v5 v4)
def ol:=L (s v1 v2) (m 2 z1)
def oo:=E (m 4 (a (s v7 v6) v3)) rI
def op:=L v8 (k 158)
def oq:=L (a (a (s (s (s (m 8 v1) (m 4 v2)) (k 34)) (m 31 v3)) v4) v0) v5
def f:=L z0 v6
def os:=E v2 (s (a (m 2 v7) v4) v8)
def ot:=E (m 4 (a (s v1 v8) v2)) rI
def ou:=L (s (a (a (s (m 5 (a (a (s (m 8 v1) (m 4 v2)) v4) v0)) (m 4 v9)) (m 10 v6)) (m 48 v3)) (k 28)) v5
def ov:=L v5 (k 21)
def ow:=L (a (k 52) z1) v1
def ox:=L v9 (k 100)
def jJ:=L (a v2 v0) v3
def jK:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def jL:=E v7 (s (a (m 2 v5) v6) v4)
def jM:=E v5 (k 64)
def jN:=E (m 4 (a (s v8 v4) v7)) rI
def jO:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def oz:=L (s v4 v3) rX
def d8:=L (a (k 85) z1) v7
def oA:=L (s v9 (m 2 v1)) (m 4 (k 24))
def oB:=L v10 (k 26)
def oD:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def oE:=L v10 (k 48)
def oF:=L v9 (k 84)
def bH:=T (a (a (a (a (a (a rz (m 13957234 v9)) (m 20000006000 v10)) (m 100 v11)) (m 27136010 v12)) (m 17707570 v13)) (m 13867125 v14)) z0
def c:=L z0 v8
def b:=L v1 v0
def q:=L z0 v11
def j:=L z0 v9
def h:=L z0 v10
def bl:=L z0 v5
def cJ:=L (a v6 v5) t2
def b7:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def A:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dE:=L z0 (a (a v3 v7) v0)
def j9:=E (a (s v3 v4) v7) z0
def d:=L z0 v12
def N:=L z0 v13
def eD:=L z0 v14
def o:=L (n (k 64)) v12
def bJ:=L rN v13
def b3:=L (a v0 v2) z1
def B:=L z0 v4
def g:=L (m 2 v5) v10
def fa:=L (s (m 5 rO) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bR:=L (a (a v6 v0) v2) z1
def d9:=E rw rC
def da:=L (m (-8) (k 64)) v14
def fb:=L rK rw
def bv:=L rV v14
def db:=L v6 z1
def ek:=L (m 2 v2) (a v3 v0)
def eE:=L rw (n (k 64))
def oH:=L (m 3 rw) v14
def b5:=T (a (a (a (a (a (a rA (m 5852618 v9)) (m 8181753 v10)) (m 100 v11)) (m 10637448 v12)) (m 2598994 v13)) (m 7512087 v14)) z0
def W:=L (k 64) v11
def el:=L (m 0 (k 64)) v14
def b9:=L (a v2 v5) z1
def cU:=L v5 (a v3 v0)
def em:=L (m 3 rw) v13
def bm:=L rN v14
def jR:=L rw rN
def oJ:=L (a rP (m 1 rw)) v14
def bb:=T (a (a (a (a (a (a rB (m 5968736 v9)) (m 8419306 v10)) (m 45640935 v11)) (m 10229961 v12)) (m 2304520 v13)) (m 7606806 v14)) z0
def bY:=L rP v14
def en:=L (m (-8) (k 64)) v13
def J:=L v10 z0
def x:=L (a (s (m 4 v2) (m 3 v0)) v1) t7
def t:=L rQ v14
def oK:=L (k 4) t7
def ja:=L z0 v7
def oM:=L v2 (a v3 v7)
def oN:=L (a rP (m 0 rw)) v14
def fc:=L (s (m 2 v7) (m 2 v0)) v15
def r:=E rw (k 64)
def jb:=L t0 (s (a (k 34) (m 31 v0)) z1)
def eo:=L v6 v4
def dV:=L v7 t2
def dW:=L (k 2) v10
def oO:=L (a (s (m 5 t0) (m 18 v10)) (m 10 v5)) v9
def bd:=L v15 (a (a (m 2 v4) v0) z1)
def fd:=L (s (a (s (m 5 t0) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def hn:=L v3 (s v15 (m 2 v7))
def ho:=L (s ry (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def dF:=L z0 (a rG t6)
def dd:=L (s ry (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dv:=L z0 (a rG rS)
def gb:=L v15 (m 2 v4)
def dw:=L z0 (a rG rZ)
def dG:=L z0 (a (m 6 rG) rL)
def dH:=L z0 (a (m 12 rG) rM)
def eF:=L (a v4 (m 2 v7)) (m 2 v15)
def hp:=L (s ry (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def de:=L (s ry (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def cK:=L v7 (n z1)
def ep:=L z0 v15
def df:=L (s ry (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def ba:=T (a (a (a (a (a (a (a (a rz (m 798563498 v6)) (m 13957234 v9)) (m 20000006000 v10)) (m (-286464875) v11)) (m 100 v12)) (m 27136010 v13)) (m 17707570 v14)) (m 13867125 v15)) z0
def y:=L (n (k 64)) v13
def jT:=L (n v0) v3
def be:=L (s v11 (k 64)) v8
def l:=L (a v0 v2) v6
def jU:=L (a rV (m 3 rw)) v15
def cV:=L (s t3 v0) v4
def dg:=L v11 v4
def eG:=L (a (k 64) v6) v4
def ff:=L rV v15
def ch:=L rC v11
def hq:=L rC rw
def oQ:=L (s (m 3 rw) (m 15 (k 64))) v15
def bK:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def fg:=L (m 2 v2) v4
def z:=E v11 (k 64)
def jc:=L (m 4 (k 64)) v13
def oS:=L rK v14
def jd:=L (m 9 (k 64)) v15
def dX:=E rw rK
def I:=L rP v15
def hr:=L (a (k 57) z1) v4
def jV:=L v3 (k 35)
def jW:=L (a (k 35) z1) v3
def eH:=E rw t5
def cL:=L (m 0 (k 64)) v15
def hs:=L (m 2 (a (k 22) z1)) t9
def bI:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def dh:=E v11 rK
def di:=L t3 (m 3 v8)
def br:=L rR v15
def oU:=E rw (m 16 (k 64))
def gc:=L (n (k 64)) v14
def V:=L rQ v13
def b6:=L rR v14
def bV:=L v15 z1
def je:=L z0 (a rH t6)
def gd:=L z0 (a rH rZ)
def jf:=L z0 (a rH rS)
def ht:=L z0 (a (m 6 rH) rL)
def gf:=L z0 (a (m 12 rH) rM)
def jX:=L z0 (a rH rY)
def oW:=L z0 (a rG rY)
def jg:=E v15 z1
def oY:=E v6 z0
def jh:=L (k 2) v4
def fh:=L (a v2 (m 3 v5)) v15
def er:=L (s (a (a (s (m 5 t0) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def jY:=L rD (m 4 (k 34))
def jZ:=L v3 (k 15)
def dY:=L (a (a rO v15) v6) v9
def l0:=L (a (k 15) z1) v3
def l1:=L (m 4 (a (k 34) z1)) rD
def hu:=L rV v13
def M:=T (a (a (a (a (a (a (a (a rA (m 437143365 v6)) (m 5852618 v9)) (m 8181753 v10)) (m (-111007259) v11)) (m 100 v12)) (m 10637448 v13)) (m 2598994 v14)) (m 7512087 v15)) z0
def bW:=L v5 z1
def eI:=L (a rV (m 3 rw)) v14
def l2:=L z0 rw
def cb:=E v8 v11
def fi:=L (m 4 (k 64)) v11
def es:=L (m 4 (k 64)) v8
def q0:=L v6 (s (a (s (s (a t7 (m 4 v0)) (m 4 v2)) v1) v4) v7)
def gg:=L (s (m 3 rw) (m 15 (k 64))) v14
def dj:=L (m 9 (k 64)) v14
def l3:=L rI v15
def ce:=L rQ v15
def fj:=L z1 v5
def l4:=L (a (k 46) z1) v4
def D:=T (a (a (a (a (a (a (a (a rB (m 5000 v6)) (m 5968736 v9)) (m 8419306 v10)) (m (-175756607) v11)) (m 45640935 v12)) (m 10229961 v13)) (m 2304520 v14)) (m 7606806 v15)) z0
def q2:=L (a (k 70) z1) v4
def eJ:=L (m 2 v5) t2
def l5:=L (m 15 (k 64)) v15
def cs:=L rN v15
def ji:=L (s v15 v16) (a (m 2 v4) (m 2 v0))
def jj:=L v15 (a z1 (s v15 v16))
def b0:=L z0 v16
def U:=L (a v2 (m 3 v5)) v16
def gh:=L rw z0
def ci:=L (a t3 v16) (a v7 v4)
def bf:=L (a (a rO v16) v6) v9
def eK:=L v7 v4
def jk:=L t5 rw
def co:=L (m 7 (k 64)) rw
def gi:=L v16 (k 64)
def l6:=L (m (-5) (k 64)) v15
def cf:=L (s rW (m 2 t2)) v16
def gj:=L v16 rC
def cj:=L rC v13
def l7:=L rC v15
def q5:=L v16 rK
def l8:=L (k 64) v14
def jl:=L (s v16 (k 64)) v13
def q6:=L (s v16 rC) v14
def q7:=L (a rR (m 3 v16)) v15
def jm:=L (a v4 z1) v7
def w:=E v7 (s (a t3 v16) v4)
def q9:=L (m (-9) (k 64)) v15
def l9:=L v4 (k 57)
def gk:=E v16 z1
def jn:=E rw (m 4 (k 64))
def bg:=G (m 2 (s (m 3 v4) t3)) (a (m 3 (s v16 v0)) v6)
def b2:=E rw rI
def gl:=L (a (s t4 (m 18 v10)) (m 10 v5)) v9
def fk:=L rJ rF
def ct:=L (s (s (s rE (k 31)) (m 15 v16)) (m 20 rF)) (m 2 v9)
def bZ:=L t9 rX
def dZ:=L (a (k 42) z1) v4
def et:=L v3 (k 53)
def qa:=L v9 (k 194)
def cu:=L (a (k 53) z1) v3
def lb:=L (a (k 194) z1) v9
def dx:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def cv:=L ta t9
def dI:=L (s (s (s rE (k 31)) (m 15 v16)) (m 20 rJ)) (m 2 v9)
def eL:=L t8 v16
def hv:=L rF rJ
def dJ:=L rF z0
def dK:=L (s (s (a t4 (m 35 v6)) (k 25)) (m 21 v0)) v9
def hw:=L (m (-8) (k 64)) v15
def cw:=L (m 5 v7) (a (a (s (a rW (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dy:=L (m 8 (k 64)) rw
def cC:=E v11 rC
def lc:=L rw (m 9 (k 64))
def ld:=E rw (m 10 (k 64))
def e0:=L (m 11 (k 64)) rw
def qd:=L t9 (m 2 (k 42))
def qe:=L (a (k 53) z1) v9
def jo:=L (m 2 (a (k 42) z1)) t9
def fM:=L (k 2) rJ
def lf:=L rw (m 15 (k 64))
def lg:=L (m 17 (k 64)) rw
def lh:=L (a rP (m 1 rw)) v15
def fN:=L (m (-5) (k 64)) v14
def fO:=L rC v14
def fP:=L v16 (s rW (k 64))
def li:=L (m (-9) (k 64)) v14
def jp:=L (k 3) v16
def bq:=L (s (a (a (s t4 (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def hx:=L rD (m 4 (k 23))
def lj:=L v16 z0
def lk:=L (m 4 (a (k 23) z1)) rD
def ll:=L v7 (k 85)
def hy:=L rD (m 4 (k 24))
def qg:=L v9 (k 18)
def hz:=L (m 4 (a (k 24) z1)) rD
def lm:=L v9 (k 27)
def qh:=L (a (k 18) z1) v9
def hA:=L (a (k 27) z1) v9
def hB:=L v9 (k 48)
def ln:=L v10 (k 84)
def lo:=L (a (k 48) z1) v9
def fl:=L (a (k 44) z1) v4
def qi:=L t8 v6
def lp:=L (a (k 158) z1) v9
def qk:=L rD (m 4 (k 55))
def ql:=L (m 4 (a (k 55) z1)) rD
def qm:=L v3 (k 69)
def qn:=E rw (m 7 (k 64))
def qo:=L (a (k 69) z1) v3
def qp:=L (a (s (m 5 rO) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def lq:=L (a rP (m 0 rw)) v15
def qq:=L v4 (k 70)
def cW:=E v3 (s v4 v7)
def fm:=L rK v15
def qr:=L v3 (k 10)
def lr:=L (a (k 10) z1) v3
def qs:=L (m 4 t8) rD
def jq:=L (a v6 v1) (a (a (s (s (a t7 (m 3 v0)) (m 4 v2)) v1) v16) v0)
def hD:=L t9 (m 2 (k 22))
def qt:=L t8 v0
def qu:=L v9 (k 21)
def qv:=L (m 4 (a (k 25) z1)) rD
def qw:=L (a (k 21) z1) v9
def qx:=L v10 (k 91)
def qy:=L v16 z1
def qz:=L (k 2) v16
def qA:=L (s (s (s rE (k 21)) (m 15 v16)) (m 20 rF)) (m 2 v9)
def qB:=L (s (s (s rE (k 21)) (m 15 v16)) (m 20 rJ)) (m 2 v9)
def ls:=L v17 (k 64)
def cp:=L (m 4 (s (s (a v16 t3) v7) v4)) v17
def lu:=L v17 rC
def jr:=L v17 rK
def dL:=L (s v17 (k 64)) v13
def qC:=L (s v17 rC) v14
def qD:=L (a rR (m 3 v17)) v15
def fQ:=L z0 t1
def eu:=L t1 v16
def lv:=L (a rN (m 2 v16)) v15
def e1:=L (a rR (m 3 v17)) v14
def fp:=L (s rW (m 2 t2)) v17
def hE:=L rW v13
def lw:=L (m 2 (a z1 z1)) t1
def qE:=L rD (m 4 (k 22))
def qF:=L (m 4 (a (k 22) z1)) rD
def qH:=L v17 (s rW (k 64))
def qI:=L rD (m 4 z0)
def qJ:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def hF:=L (a rQ (m 2 v16)) v15
def lx:=L rW v16
def qK:=L v16 (a z1 t1)
def qL:=L t1 (m 2 z0)
def qM:=L (m 2 t8) t1
def qN:=L (a (k 91) z1) v10
def ly:=L (a rN (m 2 v17)) v15
def hG:=L (a rR (m 3 v18)) v14
def fR:=L (m 4 (s (s (a v16 t3) v7) v4)) v18
def fS:=L (s rW (m 2 t2)) v18
def lz:=L (a rN (m 2 v18)) v15
def lA:=L v18 (s rW (k 64))
def qP:=L v18 (k 64)
def qQ:=L v18 rC
def lB:=L v18 rK
def lC:=L (a rQ (m 2 v17)) v15
def lD:=L (a rQ (m 2 v18)) v15
def bc:Int:=400
def bh:Int:=50454824
def bi:Int:=10395976
def bj:Int:=30048348
def bk:Int:=42549792
def bn:Int:=200
def bo:Int:=13827120
def bp:Int:=410994004
def bs:Int:=273845610
def bt:Int:=45640836
def bu:Int:=61379766
def bw:Int:=1200
def bx:Int:=15213612
def bz:Int:=176343026
def bA:Int:=20459922
def bB:Int:=27734250
def bC:Int:=35415140
def bD:Int:=4609040
def bE:Int:=529029078
def bF:Int:=54272020
def bG:Int:=91281870
def bL:Int:=139893076
def bM:Int:=600
def bN:Int:=90145044
def bO:Int:=127649376
def bP:Int:=31187928
def bQ:Int:=56651754
def bS:Int:=35812416
def bT:Int:=11705236
def bU:Int:=41870202
def bX:Int:=27914468
def ca:Int:=151364472
def cc:Int:=298714112
def cd:Int:=50515836
def cg:Int:=11937472
def ck:=-194264339
def cl:Int:=1232982012
def cm:Int:=351157080
def cn:Int:=896142336
def cq:Int:=117052360
def cr:Int:=35115708
def cx:Int:=155939640
def cy:Int:=419679228
def cz:Int:=450725220
def cA:Int:=6000
def cB:Int:=680712617
def cD:Int:=13957234
def cE:Int:=193260401
def cF:Int:=201862828
def cG:Int:=265987100
def cH:Int:=638246880
def cM:Int:=106245420
def cN:Int:=162816060
def cO:Int:=2042137851
def cP:Int:=217816400
def cQ:Int:=23410472
def cR:Int:=2987141120
def cS:Int:=4051091932
def cT:Int:=83202750
def cX:Int:=15593964
def cY:Int:=16838612
def cZ:Int:=2406977156
def d0:Int:=370770234
def d1:Int:=45072522
def d2:Int:=45260569
def d3:Int:=49090518
def d4:Int:=490905180
def d5:Int:=63824688
def d6:Int:=70231416
def d7:Int:=8961243360
def dk:Int:=169955262
def dl:Int:=176421789
def dm:Int:=32727012
def dn:Int:=41871702
def dp:Int:=579781203
def dq:Int:=5968736
def dr:Int:=6978617
def ds:Int:=75682236
def dt:Int:=797961300
def du:Int:=98181036
def dz:=-254802661
def dA:Int:=125610606
def dB:Int:=252274120
def dC:Int:=39629241766
def dD:Int:=756822360
def dN:=-108583077
def dO:Int:=1058530734
def dP:Int:=139572340
def dQ:Int:=231635937
def dR:Int:=30427224
def dS:Int:=529265367
def dT:Int:=874926622
def dU:Int:=966302005
def e2:Int:=1049867316
def e3:Int:=1089970512
def e4:Int:=1112310702
def e5:Int:=118887725298
def e6:Int:=1361425234
def e7:Int:=150241740
def e8:Int:=212748960
def e9:Int:=2346077684
def ea:Int:=279144680
def eb:Int:=384855069
def ec:Int:=4891023492
def ed:Int:=5115042744
def ee:Int:=51979880
def ef:Int:=5852618
def eg:Int:=586519421
def eh:Int:=59687360
def ei:Int:=716866610
def ej:Int:=89531040
def ev:Int:=15228719
def ew:Int:=182563740
def ey:Int:=352686052
def ez:Int:=40000012000
def eA:Int:=40919844
def eB:Int:=9218080
def eM:=-582793017
def eN:Int:=1075835846
def eO:Int:=114102090
def eP:Int:=1159544406
def eQ:Int:=1185369687
def eR:Int:=126289590
def eS:Int:=136171617
def eT:Int:=1399341687
def eU:Int:=1402688996
def eV:Int:=1509176845
def eW:Int:=153449415
def eX:Int:=1759558263
def eY:Int:=17906208
def eZ:Int:=1792248672
def f0:Int:=23874944
def f1:Int:=279786152
def f2:Int:=284617784
def f3:Int:=34567800
def f4:Int:=4303343384
def f5:Int:=61886242
def f6:Int:=684614025
def f7:Int:=80800328
def f8:Int:=8181753
def f9:Int:=896124336
def fq:=-325749231
def fr:=-45755737
def fs:Int:=108544040
def ft:Int:=113303508
def fu:Int:=1396422594
def fv:Int:=2054970020
def fw:Int:=2898861015
def fx:Int:=301835369
def fy:Int:=331281178
def fz:Int:=41601375
def fA:Int:=53122710
def fB:Int:=553793012
def fC:Int:=55468500
def fD:Int:=556155351
def fE:Int:=55828936
def fF:Int:=59443862649
def fG:Int:=597428224
def fH:Int:=679189000
def fI:Int:=75322322
def fJ:Int:=81408030
def fK:Int:=84977631
def fU:=-183022948
def fV:=-603670738
def fW:=-971321695
def fX:Int:=1165488216
def fY:Int:=119374720
def fZ:Int:=225966966
def g0:Int:=33677224
def g1:Int:=4209653
def g2:Int:=423930806
def g3:Int:=462395788
def g4:Int:=465801008
def g5:Int:=515610694
def g6:Int:=636142811
def g7:Int:=70830280
def g8:Int:=7416030564
def g9:Int:=7727819
def ga:Int:=801438246
def go:=-56651754
def gp:Int:=100323134
def gq:Int:=100909648
def gr:Int:=111167342
def gs:Int:=1159562406
def gu:Int:=117670183
def gv:Int:=123772484
def gw:Int:=1256107172
def gx:Int:=1322572695
def gy:Int:=1329935500
def gz:Int:=1362806760
def gA:Int:=1395276332
def gB:Int:=1493570560
def gC:Int:=15024174
def gD:Int:=159482664
def gE:Int:=16363506
def gF:Int:=16413136
def gG:Int:=166405500
def gH:Int:=1668310826
def gI:Int:=18436160
def gJ:Int:=200646268
def gK:Int:=205497002
def gL:Int:=212490840
def gM:Int:=21274896
def gN:Int:=234104720
def gO:Int:=249608250
def gP:Int:=251221212
def gQ:Int:=25227412
def gR:Int:=25739991
def gS:Int:=276896506
def gT:Int:=28776084
def gU:Int:=2926309
def gV:Int:=318736260
def gW:Int:=325632120
def gX:Int:=339910524
def gY:Int:=346150530
def gZ:Int:=365127480
def h0:Int:=376831818
def h1:Int:=3865208020
def h2:Int:=388496072
def h3:Int:=39653861470
def h4:Int:=396866143
def h5:Int:=440857565
def h6:Int:=47749888
def h7:Int:=485153256
def h8:Int:=488448180
def h9:Int:=5197988
def ha:Int:=587257602
def hb:Int:=602602976
def hc:Int:=60854448
def hd:Int:=61822552
def he:Int:=6279960
def hf:Int:=697638166
def hg:Int:=7038233052
def hh:Int:=705372104
def hi:Int:=741540468
def hj:Int:=764407983
def hk:Int:=773041604
def hl:Int:=79258483532
def hm:Int:=81839688
def hJ:=-151364472
def hK:=-1528815966
def hL:=-7038233052
def hM:=-764407983
def hN:Int:=1054539642
def hO:Int:=1072876966
def hP:Int:=1084606534
def hQ:Int:=11595444060
def hR:Int:=1174515204
def hS:Int:=1205205952
def hT:Int:=1256031100
def hU:Int:=1263049260
def hV:Int:=129218784
def hW:Int:=1325124712
def hX:Int:=136922805
def hY:Int:=1377697088
def hZ:Int:=138271200
def i0:Int:=156570477
def i1:Int:=1631166326
def i2:Int:=1649499892
def i3:Int:=1680034130
def i4:Int:=168746141
def i5:Int:=1807735728
def i6:Int:=183604112
def i7:Int:=1881887632
def i8:Int:=1946618892
def i9:Int:=20567903402
def ia:Int:=2092340118
def ib:Int:=2104805924
def ic:Int:=213009449
def ie:Int:=2150599830
def ig:Int:=2197339904
def ih:Int:=228204675
def ii:Int:=2316359370
def ij:Int:=251230212
def ik:Int:=2568015980
def il:Int:=2738456100
def im:Int:=2774374728
def io:Int:=2798683374
def ip:Int:=2930996154
def iq:Int:=2933743020
def ir:Int:=3041371751
def it:Int:=308245503
def iu:Int:=321237548
def iv:Int:=3218630898
def iw:Int:=334060840
def ix:Int:=351513214
def iy:Int:=355477964184
def iz:Int:=358124160
def iA:Int:=377180880
def iB:Int:=380924908
def iC:Int:=3848550690
def iD:Int:=386520802
def iE:Int:=393468792
def iF:Int:=395123229
def iG:Int:=4056330326
def iH:Int:=4074993900
def iI:Int:=4322641116
def iJ:Int:=456408360
def iK:Int:=460921284
def iL:Int:=470680732
def iM:Int:=505158360
def iN:Int:=509865786
def iO:Int:=518399752
def iP:Int:=5290290780
def iQ:Int:=5791706388
def iR:Int:=613797660
def iS:Int:=6154685880
def iT:Int:=6855927814
def iU:Int:=692301060
def iV:Int:=6965234508
def iW:Int:=6995551156
def iX:Int:=766501839
def iY:Int:=773009604
def iZ:Int:=787897732
def j0:Int:=79307722940
def j1:Int:=8172852924
def j2:Int:=834718676
def j3:Int:=843579652
def j4:Int:=8669055052
def j5:Int:=933950097
def j6:Int:=955726950
def jx:=-137267211
def jy:=-2346077684
def jz:=-2913965085
def jA:=-756822360
def jB:Int:=240000072000
@[reducible] def c0:List FQ.C:=[p [j7,jC] [1,1],p [jC,j7] [1,1],p [oI,q1] [1,1]]
@[reducible] def c1:List FQ.C:=[p [hC,js,r2] [4,1,1],p [hC,js,r7] [4,1,1],p [hC,js,rh] [4,1,1],p [e,lM,eC] [2,1,1],p [j7,o1,oa] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [om,oy] [1,1],p [oC,oG] [1,1],p [jP,jQ] [1,1],p [jQ,jP] [1,1]]
@[reducible] def c3:List FQ.C:=[p [dc,oL,oP,jS,fe] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [hC,oR,oT,oV,oX,oZ] [8,-4,1,4,4,8]]
@[reducible] def c5:List FQ.C:=[p [dc,b4,q3,q4,q8,la] [2,1,1,1,-3,1],p [dc,b4,qb,qc,qf,b8,qj] [19,6,2,-8,3,3,12],p [e,fo,i,gm,qG,qO,qR] [3,2,3,4,1,1,6],p [dc,b4,fT,gm,qS,qT,qU] [5,3,3,4,1,6,3],p [dc,lE,lF,jt,qV,qW,qX] [2,1,3,2,3,3,3]]
@[reducible] def c6:List FQ.C:=[p [e,fo,i,gm,qY,qZ,r0,r1] [3,3,5,6,1,-1,1,9],p [dc,r3,gm,r4,r5,lG,dM,la] [3,1,2,-1,1,3,-5,-1],p [e,fo,ju,lH,lI,hH,r6,b8] [3,2,1,1,6,8,6,3],p [e,r8,gm,r9,ra,rb,rc,rd] [3,3,4,3,1,2,3,8],p [e,ju,re,hH,rf,lJ,rg,b1] [20,20,4,16,-5,20,4,12]]
@[reducible] def c7:List FQ.C:=[p [e,fo,i,gn,jv,hI,lK,jw,ri] [14,6,1,2,2,2,5,-1,1],p [e,fo,i,gn,jv,hI,lK,jw,rj] [14,6,1,2,2,2,5,-1,1],p [e,fo,i,gn,jv,hI,jw,rk,rl] [14,6,6,2,2,12,-6,1,10],p [dc,lE,lF,jt,rm,rn,ro,lJ] [14,4,12,8,-3,6,6,12],p [e,b4,fT,gn,lL,rp,rq,rr,rs] [1,51,43,2,2,1,4,1,1],p [e,fo,ju,lH,lI,hH,rt,ru] [12,8,4,4,12,8,-3,12]]
@[reducible] def c8:List FQ.C:=[p [dc,lN,jt,lO,lP,lQ,fL,lR,lS,jS] [336,76,152,23,8,8,168,412,16,164],p [dc,b4,fT,jD,lT,lU,jE,jF,lV,j8] [20,42,42,25,50,10,15,1,5,2],p [dc,b4,fT,gn,lL,hI,lW,lX,lY,jG] [10,14,6,2,2,12,-6,1,10,6],p [e,b4,lZ,o0,o2,o3,o4,o5,jG,o6] [14,2,2,12,6,-6,1,6,6,16],p [dc,b4,fT,o7,o8,jH,o9,jI,ob,cI] [4,124,124,4,4,8,3,8,4,44],p [e,oc,od,oe,og,oh,oi,oj,j8,ol] [3,1,3,1,4,4,-1,2,4,1],p [dc,b4,fT,jD,hH,oo,jE,jF,lG,op] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c9:List FQ.C:=[p [dc,oq,f,os,jH,ot,ou,jI,ov,ow,ox] [812,192,1240,812,1624,609,124,1624,316,8932,496]]
@[reducible] def c10:List FQ.C:=[p [e,b4,jJ,jK,jL,jM,jN,jO,oz,d8,oA,oB] [54,10,54,98,319,246,-50,5,69,19,20,5],p [e,b4,jJ,jK,jL,oD,jM,jN,jO,oE,oF,j8] [292,80,292,92,316,80,584,-139,8,8,32,236]]
@[reducible] def c11:List FQ.C:=[p [bH,c,e,b,q,j,h,bl,cJ,b7,A,dE,j9,d,N,eD] [1,28325877,284469671,20935101,100,cD,20000006000,73022149,297716085,73038149,h4,16000,-230444642,27136010,17707570,13867125],p [bH,c,o,bJ,i,b3,B,b,q,h,g,fa,bR,A,d9,da] [6,dk,cN,cM,4981678456,1958742760,549753324,dA,bM,118050291258,1279797510,bX,549657324,4056064938,-624835643,cT],p [bH,c,o,bJ,i,b3,B,b,q,h,g,fa,bR,A,fb,bv] [6,dk,cN,cM,4981678456,1958742760,549753324,dA,bM,118050291258,1279797510,bX,549657324,4056064938,624835643,cT],p [bH,c,o,bJ,db,e,b,q,j,h,g,bR,ek,dE,eE,oH] [4,ft,fs,g7,2486176316,1430031280,83740404,bc,fE,hl,hi,584305192,1587464572,1483080936,370770235,fC],p [b5,c,e,b,q,j,h,bl,cJ,b7,A,dE,j9,d,N,eD] [2,gQ,2202091,gK,bn,bT,gE,73743743,224906369,73775743,gS,32000,-154391958,gM,h9,gC],p [b5,c,e,b,j,h,bl,cJ,b7,A,dE,j9,d,N,W,el] [2,gQ,2202091,gK,bT,gE,73743743,224906369,73775743,gS,32000,-154391958,gM,h9,bn,gC],p [b5,c,o,e,b,q,j,g,b9,cU,bR,ek,dE,eE,em,bm] [6,ds,d5,1512014898,616491006,bM,cr,d3,103947068,694014232,1726735854,136675286,cn,269108103,cX,d1],p [b5,c,o,e,b,j,g,b9,cU,bR,ek,dE,eE,em,W,el] [6,ds,d5,1512014898,616491006,cr,d3,103947068,694014232,1726735854,136675286,cn,269108103,cX,bM,d1],p [b5,c,o,e,b,q,j,g,b9,cU,bR,ek,dE,em,jR,oJ] [6,ds,d5,1512014898,616491006,bM,cr,d3,103947068,694014232,1726735854,136675286,cn,cX,224035581,d1],p [bb,c,f,e,b,q,j,h,bl,cJ,b7,A,ek,d,N,eD] [2,bz,779305564,88631325,bL,bG,cg,cY,i0,229950325,i0,he,195582868,bA,bD,bx],p [bb,c,f,e,b,j,h,bl,cJ,b7,A,ek,d,N,W,bY] [2,bz,779305564,88631325,bL,cg,cY,i0,229950325,i0,he,195582868,bA,bD,bG,bx],p [bb,c,o,f,i,b3,B,b,q,g,fa,A,d9,en,J,bY] [6,bE,bu,2481351210,2103885308,1610811530,443314086,cy,bs,651406035,cg,1321836804,-266061871,bo,887389527,bt],p [bb,c,o,f,b3,b,x,q,j,g,dE,eE,em,t,b1,J] [12,1058058156,122759532,2319028812,407634912,435632800,403725656,547691220,71624832,gs,2722850468,506238423,27654240,91281672,2278662124,dO],p [bb,c,o,f,e,b,q,j,h,eE,em,t,dM,oK,b8,ja] [4,ey,eA,iY,1040888956,f1,ew,f0,g0,i4,eB,dR,1433733220,588383630,hk,e6],p [bb,c,o,f,e,b,q,j,h,ek,eE,em,t,dM,b8,oM] [4,ey,eA,iY,637163300,f1,ew,f0,g0,403725656,i4,eB,dR,-146759696,hk,hk],p [bb,c,o,f,b3,b,j,g,b9,cU,ek,dE,eE,em,W,bY] [4,ey,eA,iY,135878304,f1,f0,g0,633925972,71761184,331964472,hk,i4,eB,ew,dR],p [bb,c,o,f,b3,b,q,j,g,b9,cU,ek,dE,em,jR,oN] [4,ey,eA,iY,135878304,f1,ew,f0,g0,633925972,71761184,331964472,hk,eB,i4,dR]]
@[reducible] def c12:List FQ.C:=[p [bH,c,o,bJ,f,i,b,q,j,h,g,bR,A,fc,r,t,jb] [2,bQ,bF,bC,18115680656,21901968634,bU,bn,bX,dC,d0,14778716550,4501434626,d0,-856770789,bB,d0],p [bH,c,o,bJ,b3,b,q,eo,bR,b7,A,fc,dV,r,t,dW,oO] [2,bQ,bF,bC,30570348,bU,bn,231197894,479894220,231197894,453378406,dP,1736077280,-394375001,bB,39497551576,bX],p [bH,c,o,bJ,db,e,b,q,bd,h,bl,bR,b7,r,t,fd,hn] [12,gX,gW,gL,428971564,5010981456,gP,bw,7274695836,jB,1099506648,5728953552,im,-3277703755,gG,fE,8112129876],p [bH,c,o,bJ,e,i,b,q,bd,h,g,b7,A,dV,r,t,ho] [2,bQ,bF,bC,gD,772147320,bU,bn,dP,39812492874,187519126,183251108,1282203476,348962850,dz,bB,cD],p [bH,c,o,bJ,f,e,i,B,b,q,bd,h,g,A,r,t,dF] [2,bQ,bF,bC,793787272,gD,1103570804,183251108,bU,bn,dP,dC,d0,i1,dz,bB,cD],p [bH,c,o,bJ,e,i,B,b,q,h,g,A,r,t,dd,fL,dv] [2,bQ,bF,bC,299055004,266136764,601968128,bU,bn,dC,d0,hO,dz,bB,dr,78539853,dr],p [bH,c,o,bJ,e,i,B,b,q,h,g,A,r,t,dd,gb,dF] [250,7081469250,6784002500,4426892500,69133366380,26816132420,54657879380,5233775250,25000,4953655220750,46346279250,140392808990,-31850332625,3466781250,793787272,33322287940,950866978],p [bH,c,o,bJ,e,i,b,q,h,bl,b7,A,r,t,dd,gb,dw] [18,iN,h8,gV,6041487196,7368362900,h0,1800,360000108000,4999252132,5836558172,6305900534,-2293223949,gO,83749804,2931147140,41865302],p [bH,c,o,bJ,e,i,b,q,h,bl,b7,A,dV,r,t,dd,dv] [2,bQ,bF,bC,299055004,423216470,bU,bn,ez,g3,601968128,549448691,523428275,dz,bB,dr,dr],p [bH,c,o,bJ,f,e,i,B,b,q,h,g,A,r,t,gb,dG] [6,dk,cN,cM,8632036,757592672,798410292,1387187364,dA,bM,e5,e4,iv,hM,cT,ea,dr],p [bH,c,o,bJ,f,e,i,B,b,q,h,g,A,r,t,gb,dH] [12,gX,gW,gL,575553432,1236040664,2713399304,im,gP,bw,237775450596,2224621404,iW,hK,gG,ea,dr],p [bH,c,o,bJ,f,e,i,b,q,h,g,b7,A,r,t,eF,hp] [2,bQ,bF,bC,32000,gD,1051356000,bU,bn,39882279044,117732956,253037278,1212449306,dz,bB,209358510,cD],p [bH,c,o,bJ,e,i,B,b,q,bd,h,g,A,r,t,ja,dw] [2,bQ,bF,bC,115835896,353430300,418749020,bU,bn,dP,dC,d0,1116523734,dz,bB,43646768,cD],p [bH,c,o,bJ,f,e,i,B,b,q,h,g,A,r,t,de,dv] [22,623169294,596992220,389566540,1822829162,2173026324,5160661844,5086353668,460572222,2200,435921659426,4078472574,12918225346,-2802829271,305076750,dn,111657872],p [bH,c,o,bJ,f,e,i,B,b,q,bd,h,g,A,r,t,dG] [6,dk,cN,cM,8632036,478447992,798410292,1387187364,dA,bM,ea,e5,e4,iv,hM,cT,dr],p [bH,c,o,bJ,f,e,i,b,q,bd,h,bl,b7,A,r,t,dH] [12,gX,gW,gL,3349928160,956895984,8262148760,gP,bw,ea,jB,1099506648,im,iW,hK,gG,dr],p [bH,c,o,bJ,f,e,B,b,q,bd,h,bl,b7,r,t,cK,dF] [2,bQ,bF,bC,242001870,1790648990,735036510,bU,bn,dP,ez,1417221380,1079380924,dz,bB,i1,cD],p [bH,c,o,bJ,e,i,B,b,q,bd,h,bl,b7,r,t,cK,dw] [2,bQ,bF,bC,1232359630,353430300,418749020,bU,bn,dP,ez,1491507000,1116523734,dz,bB,hO,cD],p [bH,c,o,bJ,f,e,B,ep,b,q,h,bl,b7,r,t,cK,dv] [2,bQ,bF,bC,102429530,1371931970,316319490,418717020,bU,bn,ez,1138076700,939808584,dz,bB,i1,cD],p [bH,c,o,bJ,e,B,b,q,bd,h,bl,cJ,b7,r,t,cK,dG] [6,dk,cN,cM,3306505780,1395819400,dA,bM,ea,120000036000,3804803210,390573110,2819425752,hM,cT,iv,dr],p [bH,c,o,bJ,e,i,B,b,q,bd,h,bl,b7,r,t,cK,dH] [12,gX,gW,gL,7952447140,1562292440,3349928160,gP,bw,ea,jB,8390752640,6419997724,hK,gG,iW,dr],p [bH,c,o,bJ,f,e,i,b,q,bd,h,g,b7,A,r,t,dF] [2,bQ,bF,bC,977038380,gD,1470073020,bU,bn,dP,39812492874,187519126,183251108,i1,dz,bB,cD],p [bH,c,o,bJ,e,i,B,b,q,bd,h,g,cJ,A,r,t,dw] [2,bQ,bF,bC,115835896,266136764,418749020,bU,bn,dP,39651065150,348946850,43646768,hO,dz,bB,cD],p [bH,c,o,bJ,f,e,i,B,b,q,h,g,A,r,t,df,dv] [10,283258770,271360100,177075700,933237965,797413320,2726407220,2311978940,209351010,1000,198146208830,1853851170,6062246530,-1274013305,138671250,20935851,48850319],p [ba,y,bm,e,b3,jT,b,x,d,j,h,g,be,W,l,jU,cV] [1,27136010,17707570,1151240102,908865459,396866140,20935100,1,100,cD,19814620883,185385117,28325877,483401472,30943121,13867125,370770235],p [ba,y,e,b3,b4,x,d,j,h,g,be,l,dg,eG,r,ff,eD] [3,fJ,ir,404371966,iw,h4,300,dn,fF,fD,fK,827589214,774416994,734759851,25587590,fz,fA],p [ba,y,bm,e,b3,b4,x,d,j,h,g,be,l,dg,r,ff,ch] [3,fJ,fA,ir,1139131817,iw,h4,300,dn,fF,fD,fK,92829363,eV,25587590,fz,734759851],p [ba,y,bm,e,b3,b4,x,d,j,h,g,be,l,dg,eG,hq,oQ] [3,fJ,fA,ir,404371966,iw,h4,300,dn,fF,fD,fK,827589214,774416994,734759851,99216535,fz],p [ba,c,f,e,B,b4,x,d,j,h,g,bK,fg,z,jc,oS,jd] [3,fK,92829363,1809410571,893196255,282885660,345690963,300,dn,fF,fD,51175180,615980590,859394625,fJ,fA,fz],p [ba,c,y,bm,i,b4,x,d,j,bl,g,l,z,dX,I,hr,jV] [2,bQ,bF,bC,931458730,645427212,687297414,bn,bX,hl,ez,f5,572929750,-88621603,bB,1428837882,1268159956],p [ba,c,y,bm,f,e,b,d,j,h,g,z,dX,I,hr,b1,jW] [4,ft,fs,g7,gv,3916271596,83740404,bc,fE,hl,hi,1145859500,166405501,fC,1483080936,3759234336,1587464572],p [ba,c,y,f,e,b4,x,d,j,h,g,l,z,eH,eD,cL,hs] [3,fK,fJ,370045028,ir,iw,h4,300,dn,fF,fD,1231961180,859394625,25587590,fA,fz,eV]]
@[reducible] def c13:List FQ.C:=[p [ba,f,e,i,b,x,d,j,h,g,bI,dh,di,br,oU,N,gc] [8,247544968,4709805866,4763713360,115288990,52191818,800,111657872,158516967064,1483080936,3018353690,2140647656,75535672,110937000,-434825375,217088080,141660560],p [b5,c,o,f,i,b3,b,q,j,g,A,fc,r,V,b6,J,jb] [4,bh,bk,2688491008,18069605164,12390425896,bp,bc,cQ,cc,3540934132,cc,-674640203,bi,bj,cG,cc],p [b5,c,o,db,e,b,q,bd,h,bl,bR,b7,r,V,b6,fd,hn] [3,37841118,31912344,54580718,40080897,it,300,678712569,24545259,96914088,507031491,272492628,-308060624,7796982,22536261,ef,iX],p [b5,c,o,i,B,b,q,g,bR,A,r,V,b6,J,eF,ho,bV] [4,bh,bk,494484598,689513375,bp,bc,cc,53983798,1038647258,ck,bi,bj,cG,108729957,bT,334512274],p [b5,c,o,f,i,B,b,q,bd,g,bR,A,r,V,b6,J,je] [4,bh,bk,1078707808,1263916700,hV,bp,bc,cq,cc,h2,gw,ck,bi,bj,cG,bT],p [b5,c,o,i,b3,B,b,q,bd,eo,g,A,r,V,b6,J,gd] [4,bh,bk,561602540,h2,351221080,bp,bc,cq,12102424,cc,iZ,ck,bi,bj,cG,bT],p [b5,c,o,f,i,b3,B,b,q,g,A,r,V,b6,J,eF,jf] [4,bh,bk,339054656,795707260,h2,187744964,bp,bc,cc,904950092,ck,bi,bj,cG,175578540,bT],p [b5,c,o,f,i,b3,B,b,q,bd,g,A,r,V,b6,J,ht] [12,ca,bO,80745088,1684807620,fX,e3,cl,bw,gN,cn,2363693196,eM,bP,bN,dt,ef],p [b5,c,o,f,i,b3,B,b,q,bd,g,A,r,V,b6,J,gf] [12,ca,bO,314849808,2153017060,fX,e3,cl,bw,cq,cn,2597797916,eM,bP,bN,dt,gU],p [b5,c,o,e,B,b,q,h,bl,b7,A,r,V,b6,dd,fL,bV] [4,bh,bk,196765728,918086178,bp,bc,dm,165884188,381656206,319688292,ck,bi,bj,bT,391286558,cm],p [b5,c,o,f,i,b3,B,b,q,bd,g,A,r,V,b6,J,je] [4,bh,bk,690211736,1263916700,h2,hV,bp,bc,cq,cc,gw,ck,bi,bj,cG,bT],p [b5,c,o,b3,B,b,q,bd,g,A,r,V,b6,J,fL,jX,gd] [20,dB,e8,1380877820,2378220060,fv,2000,1146864340,gB,2816283580,fW,ee,e7,gy,1183717200,28080127,30446053],p [b5,c,o,i,b3,B,b,q,g,A,r,V,b6,J,dd,fL,jf] [4,bh,bk,444550180,271443712,480375864,bp,bc,cc,iZ,ck,bi,bj,cG,ef,41365514,ef],p [b5,c,o,db,e,i,b,q,h,bl,b7,A,r,V,b6,dd,gb] [4,bh,bk,175514540,196765728,431544036,bp,bc,dm,fG,fG,319688292,ck,bi,bj,bT,cm],p [b5,c,o,i,b3,B,b,q,g,bR,A,r,V,b6,J,eF,hp] [4,bh,bk,795707260,200815108,187744964,bp,bc,cc,187680964,904950092,ck,bi,bj,cG,175578540,bT],p [b5,c,o,f,i,B,b,q,g,A,r,V,b6,J,de,dF,bV] [20,dB,e8,651795400,644752100,4531054640,fv,2000,gB,4244708020,fW,ee,e7,gy,16965232,41560948,1772828040],p [b5,c,o,B,b,q,eo,g,A,r,V,b6,J,b1,oW,dw,bV] [20,dB,e8,3605238280,fv,2000,1417730680,gB,2582270100,fW,ee,e7,gy,1848904780,33930464,24595716,1263871080],p [b5,c,o,B,b,q,bd,g,bR,A,r,V,b6,J,b1,jX,gd] [60,dD,cH,7331820800,6164910060,cA,3637753640,4480711680,3945472840,8054529500,jz,cx,cz,3989806500,985803100,94098412,81480128],p [b5,c,o,B,b,q,g,bR,A,dV,r,V,b6,J,de,b1,dv] [44,555003064,468047712,3996558544,4520934044,4400,3285855232,3922299712,3882756944,5720536988,-2136907729,114355736,330531828,2925858100,cr,3741765356,93641888],p [b5,c,o,B,b,q,eo,g,A,r,V,b6,J,de,b1,dG,bV] [500,6306853000,5318724000,86140060340,51374250500,50000,47085560700,37339264000,61231876660,-24283042375,1299497000,3756043500,33248387500,465691748,52872371180,166243792,43905091520],p [b5,c,o,B,b,q,bd,g,bR,A,dV,r,V,b6,J,b1,ht] [12,ca,bO,e3,cl,bw,gN,cn,fX,1117459892,1246233304,eM,bP,bN,dt,807658988,ef],p [b5,c,o,B,b,q,eo,g,A,r,V,b6,J,de,b1,dH,bV] [20,dB,e8,3504427140,fv,2000,1793906540,gB,2582270100,fW,ee,e7,gy,20162228,1848904780,3196996,1740858080],p [b5,c,o,B,b,q,bd,g,bR,A,dV,r,V,b6,J,b1,gf] [12,ca,bO,e3,cl,bw,cq,cn,fX,1117459892,1480338024,eM,bP,bN,dt,807658988,gU],p [b5,c,o,e,b,q,h,V,r,b6,de,ja,dM,jg,b8,oY,jh] [4,bh,bk,516454020,bp,bc,dm,bi,ck,bj,bT,148521148,eU,936418880,fG,1092631056,2087640116],p [b5,c,o,f,e,B,b,q,bd,h,bl,b7,r,V,b6,cK,dF] [4,bh,bk,252501422,867611100,566929098,bp,bc,cq,dm,1039365492,818396858,ck,bi,bj,gw,bT],p [b5,c,o,e,i,B,b,q,bd,h,bl,b7,r,V,b6,cK,dw] [4,bh,bk,399401660,197311316,351221080,bp,bc,cq,dm,1002572088,800000156,ck,bi,bj,iZ,bT],p [b5,c,o,e,B,b,q,h,bl,fh,cJ,b7,r,V,b6,cK,dv] [4,bh,bk,476324542,351221080,bp,bc,dm,1547704410,cm,40129478,525765958,ck,bi,bj,gw,bT],p [b5,c,o,e,i,B,b,q,bd,h,bl,b7,r,V,b6,cK,dG] [12,ca,bO,1198204980,357829228,1170715600,cl,bw,gN,du,2773611544,2282948108,eM,bP,bN,2363693196,ef],p [b5,c,o,f,B,b,q,bd,h,bl,cJ,b7,r,V,b6,cK,dH] [12,ca,bO,1253395086,151425234,cl,bw,cq,du,3848092016,1432309700,2104033494,eM,bP,bN,2597797916,gU],p [b5,c,o,f,i,B,b,q,g,A,r,V,b6,J,df,dF,bV] [60,dD,cH,513341480,916342380,14950382480,6164910060,cA,4480711680,12055514780,jz,cx,cz,3989806500,67860928,107717612,5827441080],p [b5,c,o,B,b,q,eo,g,b7,A,r,V,b6,J,df,dw,bV] [60,dD,cH,11155019480,6164910060,cA,3176358070,1707354510,2773357170,7746810300,jz,cx,cz,1216449330,67860928,107717612,5827441080],p [b5,c,o,i,b3,B,b,q,bd,g,bR,A,r,V,b6,J,gd] [4,bh,bk,561602540,376393648,363323504,bp,bc,cq,cc,12102424,iZ,ck,bi,bj,cG,bT]]
@[reducible] def c14:List FQ.C:=[p [b5,c,o,i,b3,B,b,q,g,A,dV,r,V,b6,J,df,dv] [20,dB,e8,2168196600,1942480360,1816617520,fv,2000,gB,3619580610,905169850,fW,ee,e7,gy,17557854,40968326],p [b5,c,o,B,b,q,eo,g,b7,A,r,V,b6,J,df,dG,bV] [20,dB,e8,3671095260,fv,2000,992643630,455731210,1037839350,2468883140,fW,ee,e7,292096150,24510092,5669348,1942480360],p [b5,c,o,i,b3,B,b,q,bd,g,A,dV,r,V,b6,J,ht] [12,ca,bO,1523317444,fX,e3,cl,bw,gN,cn,2282948108,80745088,eM,bP,bN,dt,ef],p [b5,c,o,B,b,q,eo,g,b7,A,r,V,b6,J,df,dH,bV] [bn,2522741200,2127489600,37362927620,20549700200,20000,10408330880,5691181700,9244523900,25822701000,-9713216950,519798800,1502417400,4054831100,262108964,26929403,19424803600],p [b5,c,o,f,i,B,b,q,bd,g,bR,A,r,V,b6,J,gf] [12,ca,bO,1480338024,2153017060,e3,cl,bw,cq,cn,fX,2597797916,eM,bP,bN,dt,gU],p [b5,c,o,f,i,B,b,q,fh,b7,A,r,V,b6,er,jY,jZ] [4,bh,bk,1164669800,3111912716,62220696,bp,bc,cq,66998088,2131776588,-354655513,bi,bj,cQ,60914876,173355256],p [b5,c,o,i,ep,b,q,dY,eo,cJ,b7,A,r,V,b6,er,l0] [8,gq,85099584,701276606,112274968,821988008,800,30457438,23579559,413132646,309044371,1444282928,-126323216,20791952,60096696,gE,1010602712],p [b5,c,o,i,b3,B,ep,b,q,dY,bl,b7,A,r,V,b6,l1] [4,bh,bk,1405173908,552369376,210758248,cQ,bp,bc,cQ,54081976,293028088,j2,-124032923,bi,bj,dm],p [b5,c,o,f,i,b3,B,ep,b,dY,fa,b7,A,r,V,W,el] [8,gq,85099584,85007825,3231270558,1339282338,262872894,38639191,821988008,38639191,2727251,613791730,1734891376,-258974850,20791952,800,60096696],p [b5,c,o,i,b3,b,q,bd,g,fa,bR,b7,d9,en,J,bY,hn] [3,37841118,31912344,59413609,151148341,it,300,iX,162237204,ef,766453839,96914088,-308060624,7796982,278154777,22536261,iX],p [b5,c,o,f,i,b3,B,b,q,bd,g,A,d9,en,J,bY,ho] [4,bh,bk,163476116,1263916700,h2,hV,bp,bc,cq,cc,gw,ck,bi,cG,bj,bT],p [b5,c,o,db,i,b,q,bd,h,bl,bR,b7,A,d9,en,bY,dd] [4,bh,bk,21123188,585935388,bp,bc,cm,dm,fG,154391352,fG,319688292,ck,bi,bj,bT],p [b5,c,o,i,b3,B,b,q,g,bR,A,d9,en,J,bY,eF,hp] [4,bh,bk,795707260,200815108,187744964,bp,bc,cc,187680964,904950092,ck,bi,cG,bj,175578540,bT],p [b5,c,o,db,e,b,q,bd,h,bl,fa,bR,b7,d9,en,bY,de] [300,3784111800,3191234400,2324054385,25740715112,30824550300,30000,61320147120,672272124,4344647472,74260574,55158783540,25021445580,-14198522555,779698200,2253626100,iX],p [b5,c,o,db,e,b,q,bd,h,bl,bR,b7,A,d9,en,bY,df] [4,bh,bk,138849136,116378772,bp,bc,819366520,dm,hV,504874844,363323504,85583572,ck,bi,bj,bT],p [b5,c,o,f,i,b3,B,b,q,dY,fh,b7,A,d9,en,er,bY] [4,bh,bk,306022189,1754267403,298735033,199279167,bp,bc,ev,56137484,173599121,1227442820,-189486947,bi,f8,bj],p [b5,c,o,i,B,ep,b,q,dY,bR,b7,A,dV,fb,hu,er,bY] [4,bh,bk,488615475,115072941,56137484,bp,bc,ev,298735033,257805347,538479372,688963448,189486947,bi,f8,bj],p [b5,c,o,f,i,B,b,q,h,fh,bR,b7,A,fb,hu,fd,bY] [12,ca,bO,2317954180,5232877692,18249636,cl,bw,du,cm,2218959456,369406716,3066007356,465740657,bP,cQ,bN],p [M,y,e,b,x,d,j,bW,g,b9,be,W,l,eI,cV,l2,I] [12,bO,gz,fH,fB,bw,d6,gA,du,gJ,ca,3511432732,eZ,bP,e9,48303215,bN],p [M,y,e,b,x,d,j,bW,g,b9,be,W,l,r,bv,I,cV] [12,bO,gz,fH,fB,bw,d6,gA,du,gJ,ca,3511432732,eZ,d2,bP,bN,e9],p [M,y,e,b,x,d,j,bW,g,b9,l,r,bv,ch,cV,cb,I] [12,bO,gz,fH,fB,bw,d6,gA,du,gJ,eZ,d2,bP,3511432732,e9,hJ,bN],p [M,y,e,b,x,d,j,bW,g,b9,l,r,bv,cV,dh,di,I] [12,bO,gz,fH,fB,bw,d6,gA,du,gJ,eZ,d2,bP,e9,-3460977908,bh,bN],p [M,y,e,b,x,d,j,bW,g,b9,l,r,bv,cV,fi,es,I] [12,bO,gz,fH,fB,bw,d6,gA,du,gJ,eZ,d2,bP,e9,3360068260,ca,bN],p [M,e,b,d,j,bW,g,b9,be,W,l,q0,dg,hq,gg,N,I] [8,2657187300,545091502,800,46820944,837885386,65454024,226063014,gq,684604530,1471728954,gS,1471752954,78351561,20791952,85099584,60096696],p [M,c,f,e,B,b,x,d,j,h,cJ,l,bK,z,jc,dj,l3] [6,ds,795819202,1013362451,gS,eb,dQ,bM,cr,d3,cn,996447470,d2,666043554,d5,cX,d1],p [M,c,y,i,b4,x,d,j,h,l,z,dX,bY,ce,hr,b8,jV] [6,ds,d5,2825059162,391751074,1008242080,bM,cr,d3,f9,666043554,-160206109,cX,d1,1904384416,cn,2194036722],p [M,c,y,f,e,b,d,j,h,z,dX,bY,ce,hr,b8,b1,jW] [2,gQ,gM,298708112,504036966,gK,bn,bT,gE,222014518,30618137,h9,gC,cc,cc,701344498,gS],p [M,c,y,f,e,b,x,d,j,h,l,z,eH,el,cL,hs,b8] [12,ca,bO,2145431416,3909530712,fH,fB,bw,d6,du,1992894940,1332087108,d2,bP,bN,e9,1792284672],p [M,c,y,f,e,b,x,d,j,b9,z,eH,el,cL,fj,dW,l4] [12,ca,bO,eZ,1916635772,fH,fB,bw,d6,1992894940,1332087108,d2,bP,bN,200610268,du,e9],p [bb,c,o,f,i,b3,b,q,j,g,A,fc,r,V,t,J,jb] [2,bz,bA,2714232041,11543682659,7991615593,bL,bG,cg,cE,2134466838,cE,-435416519,bD,bx,dl,cE],p [bb,c,o,f,b3,B,b,q,bd,h,bl,b7,r,V,t,fd,hn] [3,264514539,30689883,974344294,345813093,35975712,209839614,hX,571387362,25257918,149705619,364743411,-298260536,6913560,22820418,dq,660918402],p [bb,c,o,f,i,B,b,q,g,A,r,V,t,J,eF,ho,bV] [2,bz,bA,924855488,180772682,344366055,bL,bG,cE,508507006,dN,bD,bx,dl,gR,dq,gr]]
@[reducible] def c15:List FQ.C:=[p [bb,c,o,f,i,b3,B,b,q,bd,g,A,r,V,t,J,je] [2,bz,bA,1244928590,394899988,gr,147771362,bL,bG,eh,cE,559986988,dN,bD,bx,dl,dq],p [bb,c,o,f,i,b3,B,b,q,bd,g,A,r,V,t,J,gd] [2,bz,bA,886804430,36775828,gr,267146082,bL,bG,eh,cE,iu,dN,bD,bx,dl,dq],p [bb,c,o,f,i,b3,B,b,q,g,A,r,V,t,J,eF,jf] [2,bz,bA,1065866510,156150548,gr,177615042,bL,bG,cE,iB,dN,bD,bx,dl,ej,dq],p [bb,c,o,f,i,b3,B,b,q,bd,g,A,r,V,t,J,ht] [6,bE,bu,2720100650,110327484,333502026,ga,cy,bs,fY,dp,963712644,fq,bo,bt,dS,2984368],p [bb,c,o,f,i,b3,B,b,q,bd,g,A,r,V,t,J,gf] [6,bE,bu,2839475370,349076924,333502026,ga,cy,bs,eh,dp,1083087364,fq,bo,bt,dS,1492184],p [bb,c,o,f,i,B,b,q,g,A,r,V,t,J,dd,dF,bV] [40,3526860520,409198440,21681072925,2071054180,7402120920,2797861520,1825637400,h1,9140540480,-2171661540,92180800,304272240,3528435780,gR,93634729,1708547020],p [bb,c,o,f,B,b,q,g,b7,A,r,V,t,J,dd,dw,bV] [40,3526860520,409198440,17836503965,7501300720,2797861520,1825637400,2091693240,1773514780,5395151320,-2171661540,92180800,304272240,1754921000,gR,93634729,1708547020],p [bb,c,o,f,b3,B,b,q,g,b7,A,r,V,t,J,dd,dv] [2,bz,bA,883338356,51479982,315377676,bL,bG,181804635,11455766,iu,dN,bD,bx,164966023,2984368,2984368],p [bb,c,o,f,B,b,q,g,b7,A,r,V,t,J,dd,dG,bV] [260,22924593380,2659789860,116639536240,45949412810,18186099880,11866643100,11723311480,13400540650,33195789000,-14115800010,599175200,1977769560,9534291920,214127306,93634729,10169208340],p [bb,c,o,f,B,b,q,g,b7,A,r,V,t,J,dd,dH,bV] [560,49376047280,5728778160,248774708220,101272820920,39170061280,25558923600,29283705360,24829206920,75532118480,-30403261560,1290531200,4259811360,24568894000,547629332,93634729,20174269120],p [bb,c,o,f,b3,b,q,bd,h,bl,b7,A,dV,r,V,t,gf] [6,bE,bu,2664936908,333502026,cy,bs,eh,cd,443314086,ga,107110656,975976708,fq,bo,bt,1492184],p [bb,c,o,f,i,b3,B,b,q,g,A,r,V,t,J,eF,hp] [2,bz,bA,797273390,156150548,gr,177615042,bL,bG,cE,iB,dN,bD,bx,dl,ej,dq],p [bb,c,o,f,i,B,b,q,g,A,r,V,t,J,de,dF,bV] [80,7053721040,818396880,45550045085,5686507820,14804241840,5595723040,3651274800,7730416040,19310680600,-4343323080,184361600,608544480,7056871560,gR,ic,4189293770],p [bb,c,o,f,B,b,q,g,A,r,V,t,J,de,b1,dw,bV] [80,7053721040,818396880,32769478145,19064430820,5595723040,3651274800,7730416040,10790302640,-4343323080,184361600,608544480,7056871560,gR,7094059120,ic,4189293770],p [bb,c,o,f,i,b3,B,b,q,g,A,r,V,t,J,de,dv] [22,1939773286,225059142,10739690170,1180469788,1043778682,2938606902,1538823836,1004100570,2125864411,4011111908,-1194413847,50699440,167349732,1940639679,eY,h6],p [bb,c,o,f,B,b,q,g,A,r,V,t,J,de,b1,dG,bV] [500,44085756500,5114980500,203477929350,118087645380,34973269000,22820467500,48315100250,63179202520,-27145769250,1152260000,3803403000,44105447250,214127306,52858247460,ic,25650562440],p [bb,c,o,f,B,b,q,g,A,r,V,t,J,de,b1,dH,bV] [1040,91698373520,10639159440,429198357620,243577411680,72744399520,47466572400,100495408520,140273934320,-56463200040,2396700800,7911078240,91739330280,547629332,92222768560,ic,52330724520],p [bb,c,o,f,e,B,b,q,bd,g,r,V,t,J,b1,cK,dF] [2,bz,bA,684941602,448819646,707758350,bL,bG,eh,cE,dN,bD,bx,dl,836241330,559986988,dq],p [bb,c,o,f,e,B,b,q,bd,g,r,V,t,J,b1,cK,dw] [2,bz,bA,565566882,210070206,588383630,bL,bG,eh,cE,dN,bD,bx,dl,ei,iu,dq],p [bb,c,o,f,e,B,ep,b,q,g,r,V,t,J,b1,cK,dv] [2,bz,bA,684941602,269757566,469008910,179062080,bL,bG,cE,dN,bD,bx,dl,ei,559986988,dq],p [bb,c,o,f,e,B,b,q,bd,g,r,V,t,J,b1,cK,dG] [6,bE,bu,1756388006,630210618,1765150890,cy,bs,fY,dp,fq,bo,bt,dS,ie,963712644,2984368],p [bb,c,o,f,e,B,b,q,bd,g,r,V,t,J,b1,cK,dH] [6,bE,bu,1756388006,749585338,1884525610,cy,bs,eh,dp,fq,bo,bt,dS,ie,1083087364,1492184],p [bb,c,o,f,e,b,q,h,r,V,t,fd,de,dM,jg,b8,jh] [150,13225726950,1534494150,31030809485,17887897470,10491980700,6846140250,1262895900,-7753077445,345678000,1141020900,78130666,330459201,53764995750,25264776090,28989060150,70565508330],p [bb,c,o,f,i,B,b,q,g,A,r,V,t,J,df,dF,bV] [20,1763430260,204599220,11205186335,1292927000,3872660400,1398930760,912818700,1932604010,4741870180,-1085830770,46090400,152136120,1764217890,8579997,51107363,1111673420],p [bb,c,o,f,B,b,q,g,A,r,V,t,J,df,b1,dw,bV] [20,1763430260,204599220,8138744555,4894807660,1398930760,912818700,1932604010,2697575660,-1085830770,46090400,152136120,1764217890,8579997,1773514780,51107363,1111673420],p [bb,c,o,f,i,b3,B,b,q,g,A,r,V,t,J,df,dv] [10,881715130,102299610,4926442870,780752740,555836710,1335730410,699465380,456409350,dU,1904624540,-542915385,23045200,76068060,882108945,8953104,20890576],p [bb,c,o,f,B,b,q,g,A,r,V,t,J,df,b1,dG,bV] [380,33505174940,3887385180,153358462470,93001345540,26579684440,17343555300,36719476190,48187495760,-20630784630,875717600,2890586280,33520139910,214127306,39829664380,153322089,21121794980],p [bb,c,o,f,B,b,q,g,A,r,V,t,J,df,b1,dH,bV] [800,70537210400,8183968800,326571929460,195792306400,55957230400,36512748000,77304160400,107903026400,-43433230800,1843616000,6085444800,70568715600,547629332,70940591200,153322089,44466936800],p [bb,c,o,f,e,b,q,h,r,V,t,fd,df,dM,jg,b8,jh] [120,10580581560,1227595320,24934800655,15632154780,8393584560,5476912200,1010316720,-6422768090,276542400,912816720,18443306,330459201,43011996600,22855494480,23191248120,61739753880],p [bb,c,o,f,i,ep,b,q,b7,A,fc,r,V,t,er,jY,jZ] [4,ey,eA,3374813316,3531124764,102661765,f1,ew,328968634,2153460358,16712955,-424206867,eB,dR,f0,hd,350663972],p [bb,c,o,f,e,B,ep,b,q,dY,b7,A,V,t,b1,er,l0] [2,bz,bA,708877318,361561137,99204330,gT,bL,bG,g9,172212136,121384296,bD,bx,129673746,g1,425791540],p [bb,c,o,f,i,b3,B,b,q,dY,b7,A,fc,r,V,t,l1] [2,bz,bA,896101611,473181710,194729646,186224069,bL,bG,cg,dl,iu,cg,-72770661,bD,bx,cY]]
@[reducible] def c16:List FQ.C:=[p [bb,c,o,f,i,b3,B,b,dY,fh,fa,b7,A,r,V,W,bY] [24,2116116312,245519064,11292115647,7648541048,3060816068,1468471251,1678716912,117991746,117991746,8419306,2192653029,4343413248,-906925156,55308480,1095382440,182563344],p [bb,c,o,f,i,b3,B,ep,b,q,dY,b7,A,d9,en,er,bY] [2,bz,bA,1134668858,786139737,64230403,99204330,gT,bL,bG,g9,172212136,547175836,-106447885,bD,g1,bx],p [bb,c,o,f,i,b3,B,b,q,dY,b7,A,fc,fb,hu,er,bY] [2,bz,bA,1077116690,671035401,64230403,156756498,bL,bG,g9,172212136,489623668,gT,106447885,bD,g1,bx],p [bb,c,o,f,i,b3,B,b,q,h,fh,b7,A,fb,hu,fd,bY] [6,bE,bu,2852226653,2165200290,870688266,132126003,cy,bs,cd,179062080,311188083,1321836804,266061871,bo,cg,bt],p [bb,c,o,f,b3,b,q,j,fh,cU,dE,eE,em,t,b1,dW,er] [340,29978314420,3478186740,67552396080,8595128256,23781822920,15517917900,1660054292,1846579740,56475637640,58322217380,14343421985,783536800,2586314040,111425615704,1385300248,369315948],p [D,y,e,b,x,d,j,bW,g,b9,be,W,l,eI,cV,l2,I] [6,bu,j6,cP,cF,bs,bS,dT,cd,i6,bE,ig,eP,bo,e6,87237097,bt],p [D,y,e,b,x,d,j,bW,g,b9,be,W,l,r,bv,I,cV] [6,bu,j6,cP,cF,bs,bS,dT,cd,i6,bE,ig,eP,fr,bo,bt,e6],p [D,c,y,f,e,b,x,d,j,h,r,bv,I,q2,b8,z,b1] [6,bE,bu,eP,1157607778,cP,cF,bs,bS,cd,fr,bo,bt,e6,gs,hN,1343148518],p [D,y,f,e,b,x,d,j,g,b9,l,r,bv,ch,cV,cb,I] [6,bu,dT,f7,cP,cF,bs,bS,cd,dO,f2,fr,bo,ig,e6,-529029078,bt],p [D,y,f,e,b,x,d,j,g,b9,l,r,bv,cV,dh,di,I] [6,bu,dT,f7,cP,cF,bs,bS,cd,dO,f2,fr,bo,e6,-2020996878,bz,bt],p [D,y,f,e,b,x,d,j,g,b9,l,r,bv,cV,fi,es,I] [6,bu,dT,f7,cP,cF,bs,bS,cd,dO,f2,fr,bo,e6,gH,bE,bt],p [D,e,b,x,d,j,bW,g,b9,be,W,l,hq,gg,N,I,cV] [6,j6,cP,cF,bs,bS,dT,cd,i6,bE,ig,eP,87237097,bo,bu,bt,e6],p [D,c,f,e,b,x,d,j,h,cU,eJ,l,fg,z,jc,dj,l5] [2,bz,276871702,332755783,133613116,he,bG,cg,cY,183022948,101748927,109643100,291051835,ix,bA,bD,bx],p [D,c,y,f,e,b,x,d,j,h,l,z,eH,el,cs,hs,b8] [6,bE,bu,1177821122,2500756296,cP,cF,bs,bS,cd,1343148518,hN,fr,bo,bt,e6,gs],p [D,c,y,f,e,b,x,d,j,b9,z,eH,el,cs,fj,dW,l4] [6,bE,bu,eP,1157607778,cP,cF,bs,bS,1343148518,hN,fr,bo,bt,183586112,cd,e6]]
@[reducible] def c17:List FQ.C:=[p [bH,c,o,bJ,e,i,B,b,q,h,ji,g,jj,A,r,t,fL,dw] [2,bQ,bF,bC,19910324,266136764,g3,bU,bn,dC,dP,d0,dP,hO,dz,bB,43646768,cD],p [bH,c,o,bJ,f,e,i,B,b,q,h,ji,g,jj,A,r,t,dG] [6,dk,cN,cM,8632036,199303312,798410292,1387187364,dA,bM,e5,ea,e4,ea,iv,hM,cT,dr],p [bH,c,o,bJ,f,e,i,B,b,q,h,ji,g,jj,A,r,t,dH] [12,gX,gW,gL,575553432,677751304,2713399304,im,gP,bw,237775450596,ea,2224621404,ea,iW,hK,gG,dr],p [ba,y,bm,f,e,b0,b4,x,d,j,h,g,U,be,W,gh,jU,ci] [2,bF,bC,f5,hb,ha,g2,g4,bn,bX,h3,gY,gF,bQ,691063480,34467433,bB,603670738],p [ba,y,bm,e,b3,b,d,h,bf,g,U,be,l,dg,eG,eK,jk,ce] [2,bF,bC,2944489990,1648297390,bU,bn,39671113468,bX,328898532,bX,bQ,203405310,516277996,113604600,1128705902,171059257,bB],p [ba,y,bm,e,b3,b,d,h,bf,g,U,be,l,dg,eG,eK,co,ff] [2,bF,bC,2944489990,1648297390,bU,bn,39671113468,bX,328898532,bX,bQ,203405310,516277996,113604600,1128705902,171059257,bB],p [ba,c,e,b3,b4,x,d,j,h,g,W,l,bK,N,gc,gi,l6,cf] [6,dk,3064389812,2278263634,565771320,691381926,bM,83743404,e5,e4,4317918130,185658726,102350360,cN,cM,eV,cT,eV],p [ba,c,e,b3,b4,x,d,j,h,g,W,l,bK,gj,cj,eD,l7,cf] [6,dk,3064389812,2278263634,565771320,691381926,bM,83743404,e5,e4,4317918130,185658726,102350360,eV,cN,cM,cT,eV],p [ba,c,e,b3,b4,x,d,j,h,g,W,l,bK,q5,cj,l8,jd,cf] [6,dk,3064389812,2278263634,565771320,691381926,bM,83743404,e5,e4,4317918130,185658726,102350360,eV,cN,cM,cT,eV],p [ba,f,e,B,b4,x,d,j,h,g,be,bK,fg,jl,q6,ch,q7,cf] [3,92829363,1290740841,374526525,282885660,345690963,300,dn,fF,fD,fK,51175180,615980590,fJ,fA,262922466,fz,259334865],p [ba,c,bm,i,b0,b4,x,d,j,h,g,W,l,jm,w,d9,N,q9] [2,bQ,bC,931458730,714418941,645427212,687297414,bn,bX,dC,d0,855908132,f5,553741015,-714418941,228418386,bF,bB],p [ba,c,y,bm,i,b0,b4,x,d,j,h,g,W,l,w,dX,I,l9] [1,28325877,27136010,17707570,465729365,634079978,322713606,343648707,100,cD,19814620883,185385117,981695081,30943121,-634079978,114209193,13867125,553741015],p [ba,c,y,bm,e,b4,x,d,j,h,W,l,w,dX,I,dM,gk,b8] [2,bQ,bF,bC,664489218,g2,g4,bn,bX,ez,634411726,f5,fV,gu,bB,-45473106,fV,hi],p [ba,c,f,e,b0,b4,x,d,j,h,g,U,W,w,jn,N,gc,br] [2,bQ,f5,hb,ha,g2,g4,bn,bX,h3,gY,gF,634411726,fV,gu,bF,bC,bB],p [ba,c,bm,e,b,d,b9,U,l,bg,w,bI,z,b2,N,ce,dW,gl] [18,iN,gV,iH,h0,1800,iE,hT,j4,iT,i9,i2,18868463298,-3549375009,h8,gO,iy,ij],p [ba,c,bm,b,d,h,g,w,z,b2,N,ce,fk,ct,bZ,dZ,b1,et] [2,bQ,bC,bU,bn,dC,d0,825538325,2224006400,-294673327,bF,bB,685965985,cD,1433818212,2582179985,1193651183,gD],p [ba,c,bm,db,b0,b,d,h,g,z,b2,N,ce,ct,bZ,b1,qa,cu] [84,2379373668,1487435880,44581510100,19581357980,1758548484,8400,1664428154172,15572349828,24063049500,3494515521,2279424840,1164838500,1958135798,47180732264,78943921056,2743863940,111662187932],p [ba,c,bm,e,b0,b,d,h,U,z,b2,N,ce,fk,bZ,dZ,b1,lb] [2,bQ,bC,370671226,546552130,bU,bn,ez,247180156,572929750,-115230321,bF,bB,793732286,1649350814,1597158996,838704726,bX],p [ba,c,bm,e,b,d,h,g,l,w,z,b2,N,ce,dx,fk,ct,cv] [4,ft,g7,4470095569,83740404,bc,hl,hi,3081566767,1491593986,4129047472,-509605322,fs,fC,534781737,677667569,bX,2137240882],p [ba,c,bm,db,e,b,d,h,g,w,z,b2,N,ce,dI,b1,cu,eL] [1,28325877,17707570,248201559,965110665,20935101,100,19814620883,185385117,-115598947,55266981,105394197,27136010,13867125,dr,1079380924,931182110,45812777],p [ba,c,bm,e,b0,b,d,h,g,W,w,b2,N,ce,hv,b1,cu,lb] [16,453214032,283321120,16160176320,2842389388,334961616,1600,317033934128,2966161872,1596430712,-3089934356,1499991835,434176160,221874000,247544968,15284482312,9687337612,223315744],p [ba,c,bm,f,i,b,d,h,g,l,bg,w,z,b2,N,ce,dJ,dK] [2,bQ,bC,j3,2270464,bU,bn,dC,d0,i7,hP,ip,2096495922,-394375001,bF,bB,g3,bX],p [ba,c,y,bm,e,b,d,b9,U,l,bg,w,bI,z,co,hw,dW,gl] [18,iN,h8,gV,iH,h0,1800,iE,hT,j4,iT,i9,i2,18868463298,3549375009,gO,iy,ij],p [ba,c,y,bm,e,i,b,d,h,g,bg,w,bI,z,co,hw,dx,ct] [6,dk,cN,cM,1414160236,1781322440,dA,bM,e5,e4,282197396,1733165330,1855043486,iG,hj,cT,467856122,dn],p [ba,c,y,bm,e,b,d,h,g,b9,l,w,bI,cw,z,co,hw,dI] [6,dk,cN,cM,576726196,dA,bM,119389734762,610301238,1004018928,98278204,-418717020,1343497103,793743779,iG,hj,cT,dn],p [ba,c,y,bm,f,i,b,d,h,g,l,bg,w,z,co,hw,dJ,dK] [2,bQ,bF,bC,j3,2270464,bU,bn,dC,d0,i7,hP,ip,2096495922,394375001,bB,g3,bX],p [ba,c,y,bm,e,b,d,b9,U,l,bg,w,bI,z,ff,dy,dW,gl] [18,iN,h8,gV,iH,h0,1800,iE,hT,j4,iT,i9,i2,18868463298,gO,3549375009,iy,ij],p [ba,c,y,bm,e,i,b,d,h,g,bg,w,bI,z,ff,dy,dx,ct] [6,dk,cN,cM,1414160236,1781322440,dA,bM,e5,e4,282197396,1733165330,1855043486,iG,cT,hj,467856122,dn],p [ba,c,y,bm,e,b,d,h,g,b9,l,w,bI,cw,z,ff,dy,dI] [6,dk,cN,cM,576726196,dA,bM,119389734762,610301238,1004018928,98278204,-418717020,1343497103,793743779,iG,cT,hj,dn],p [ba,c,y,bm,f,i,b,d,h,g,l,bg,w,z,ff,dy,dJ,dK] [2,bQ,bF,bC,j3,2270464,bU,bn,dC,d0,i7,hP,ip,2096495922,bB,394375001,g3,bX],p [ba,y,bm,f,e,b0,b4,x,d,j,h,g,U,w,cC,cb,br,lc] [2,bF,bC,f5,hb,ha,g2,g4,bn,bX,h3,gY,gF,fV,-691063480,go,bB,gu],p [ba,bm,f,e,b0,b4,x,d,j,h,g,U,w,cC,cb,br,ld,N] [2,bC,f5,hb,ha,g2,g4,bn,bX,h3,gY,gF,fV,-691063480,go,bB,gu,bF]]
@[reducible] def c18:List FQ.C:=[p [ba,y,bm,e,b,d,b9,U,l,bg,w,bI,cC,cb,br,e0,dW,gl] [18,h8,gV,iH,h0,1800,iE,hT,j4,iT,i9,i2,18358597512,-509865786,gO,3549375009,iy,ij],p [ba,y,bm,i,b0,b,d,h,g,w,bI,cC,cb,br,e0,fk,qd,qe] [10,271360100,177075700,5380017336,5822017560,209351010,1000,198146208830,1853851170,-2338501448,2823646766,-2095612916,-283258770,138671250,576151605,3483516112,7276463434,dP],p [ba,y,bm,f,e,b,d,h,g,w,cC,cb,br,e0,dx,ct,jo,b1] [2,bF,bC,524282030,1371931970,bU,bn,dC,d0,745796993,2007871982,go,bB,254802661,606224653,cD,1068620441,1879617168],p [ba,y,bm,e,b,d,h,l,w,cC,cb,br,e0,ct,jo,dM,gk,b8] [2,bF,bC,4321112612,bU,bn,ez,2949180642,1352021646,3220321288,go,bB,254802661,cD,2887294400,-1069563474,1212449306,hi],p [ba,y,bm,e,b,d,h,g,bg,w,cC,cb,br,e0,fM,dI,b1,jo] [6,cN,cM,1032636416,dA,bM,e5,e4,1770738666,4893498978,4252877280,-169955262,cT,hj,277094212,dn,6753379756,549753324],p [ba,y,bm,f,i,b,d,h,g,l,bg,w,cC,cb,br,e0,dJ,dK] [2,bF,bC,j3,2270464,bU,bn,dC,d0,i7,hP,ip,2039844168,go,bB,394375001,g3,bX],p [ba,y,bm,f,e,b0,b4,x,d,j,h,g,U,w,dh,di,br,lf] [2,bF,bC,f5,hb,ha,g2,g4,bn,bX,h3,gY,gF,fV,-672179562,18883918,bB,gu],p [ba,y,bm,f,i,b,d,h,bf,g,l,bg,w,bI,dh,di,br,lg] [6,cN,cM,660469600,2613699312,dA,bM,e5,83743404,e4,24012432,415079902,1328983110,2057134596,2603132354,bQ,cT,513177771],p [ba,y,bm,f,e,i,b0,b4,x,d,j,h,g,w,bI,fi,es,br] [3,fJ,fA,92829363,1374585196,916741760,434825375,282885660,345690963,300,dn,fF,fD,-434825375,588350915,10256125,fK,fz],p [M,y,e,b3,b,d,j,h,bf,b9,U,cU,be,W,l,eI,cV,lh] [2,gM,607953215,380818793,gK,bn,11705235,gE,1,21817591,1,276896518,gQ,400641110,298708113,h9,298714108,gC],p [M,y,e,i,b,x,d,j,h,bl,U,be,W,l,gh,eI,ci,lh] [20,e8,4617422284,5139770816,349955772,1705014248,2000,cq,163635060,cS,e9,dB,2724284308,2987081120,160265849,ee,e9,e7],p [M,y,f,e,i,b0,b,x,d,j,h,U,be,W,gh,eI,ci,I] [60,cH,d7,ec,cZ,cS,e2,ed,cA,cm,d4,cR,dD,j1,931522767,cx,hg,cz],p [M,y,f,e,i,b0,b,x,d,j,h,U,be,W,r,bv,I,ci] [60,cH,d7,ec,cZ,cS,e2,ed,cA,cm,d4,cR,dD,j1,eT,cx,cz,hg],p [M,y,f,e,i,b0,b,x,d,j,h,U,r,bv,ch,ci,cb,I] [60,cH,d7,ec,cZ,cS,e2,ed,cA,cm,d4,cR,eT,cx,j1,hg,jA,cz],p [M,y,f,e,i,b0,b,x,d,j,h,U,r,bv,ci,dh,di,I] [60,cH,d7,ec,cZ,cS,e2,ed,cA,cm,d4,cR,eT,cx,hg,-7920578804,dB,cz],p [M,y,f,e,i,b0,b,x,d,j,h,U,r,bv,ci,fi,es,I] [60,cH,d7,ec,cZ,cS,e2,ed,cA,cm,d4,cR,eT,cx,hg,g8,dD,cz],p [M,y,e,b3,b,d,h,bf,b9,U,be,l,dg,eG,eK,gg,fb,I] [4,bk,1134431016,121042896,bp,bc,dm,cQ,527196808,cQ,bh,731038820,393574212,110212124,j2,bi,155220851,bj],p [M,y,e,b3,b,d,h,bf,b9,U,be,l,dg,eG,eK,jk,t,I] [4,bk,1134431016,121042896,bp,bc,dm,cQ,527196808,cQ,bh,731038820,393574212,110212124,j2,124032923,bi,bj],p [M,y,e,b3,b,d,h,bf,b9,U,be,l,dg,eG,eK,co,bv,I] [4,bk,1134431016,121042896,bp,bc,dm,cQ,527196808,cQ,bh,731038820,393574212,110212124,j2,124032923,bi,bj],p [M,c,e,b,x,d,j,bW,g,b9,W,l,bK,N,gi,fN,cf,ce] [6,ds,g6,eb,dQ,bM,cr,hf,d3,gp,i3,f9,d2,d5,eg,cX,eg,d1],p [M,c,e,b,x,d,j,bW,g,b9,W,l,bK,N,fN,cf,gi,ce] [6,ds,g6,eb,dQ,bM,cr,hf,d3,gp,i3,f9,d2,d5,cX,eg,eg,d1],p [M,c,e,b,x,d,j,bW,g,b9,W,l,bK,gj,cj,fO,cf,cL] [6,ds,g6,eb,dQ,bM,cr,hf,d3,gp,i3,f9,d2,eg,d5,cX,eg,d1],p [M,c,e,b,x,d,j,bW,g,b9,W,l,bK,cj,fO,cf,gj,cL] [6,ds,g6,eb,dQ,bM,cr,hf,d3,gp,i3,f9,d2,d5,cX,eg,eg,d1],p [M,c,e,b,x,d,j,bW,g,b9,l,bK,z,cj,dj,cf,fP,cL] [6,ds,g6,eb,dQ,bM,cr,hf,d3,gp,f9,d2,666043554,d5,cX,eg,eg,d1],p [M,c,i,b0,b4,x,d,j,h,U,W,l,jm,w,d9,N,li,I] [12,ca,6247546548,1306956192,783502148,2016484160,bw,d6,du,fG,2476681724,eZ,2483689028,-1904384416,776606143,bO,bP,bN],p [M,c,y,i,b0,b4,x,d,j,h,U,W,l,w,dX,bY,ce,l9] [12,ca,bO,6247546548,3790645220,783502148,2016484160,bw,d6,du,fG,7444059780,eZ,-4388073444,776606143,bP,bN,4967378056],p [M,c,y,e,b,x,d,j,h,W,l,w,dX,bY,ce,b8,dM,gk] [20,dB,e8,4617422284,349955772,1705014248,2000,cq,163635060,2472010188,2987081120,jy,466447229,ee,e7,cR,-2793693132,jy],p [M,c,y,f,e,b,x,d,j,bW,b9,W,w,dX,bY,ce,dW,jp] [20,dB,e8,2987081120,1630341164,349955772,1705014248,2000,cq,2793753132,193387988,2472010188,jy,466447229,ee,e7,163635060,e9],p [M,c,f,e,i,b0,b,x,d,j,h,U,W,w,jn,N,b6,cs] [60,dD,d7,ec,cZ,cS,e2,ed,cA,cm,d4,cR,g8,hL,eT,cH,cx,cz],p [M,c,e,b,d,w,z,N,t,b2,br,bq,bZ,hx,dZ,b1,b8,lj] [4,bh,2131776588,bp,bc,1958421332,4360871700,bk,bi,-311316699,bj,cQ,714468584,60914876,4760530032,eU,h7,1841368972],p [M,c,b,d,bg,w,z,b2,N,t,br,bq,bZ,hx,dZ,b1,b8,eL] [4,bh,bp,bc,710592196,1958421332,1518502916,-311316699,bk,bi,bj,cQ,1425060780,60914876,1207569052,eU,h7,290407616],p [M,c,e,b0,b,d,bf,bl,U,W,w,b2,N,t,br,bZ,lk,ll] [4,bh,282349300,580053184,bp,bc,cQ,3676092788,eU,3474634380,-1959331708,-124032923,bk,bi,bj,620826696,dm,2794050384]]
@[reducible] def c19:List FQ.C:=[p [M,c,db,d,bg,w,z,N,t,br,bq,bZ,d8,b1,b8,hy,cI,eC] [3,37841118,15964598,300,635692648,1994867214,1779985613,31912344,7796982,22536261,17557854,1187508684,1460001312,1052016747,363864942,45686157,j5,it],p [M,c,b,d,l,w,z,N,t,b2,br,bq,d8,b1,b8,hy,cI,fe] [1,12613706,814309794,100,178617146,29263090,169533439,10637448,2598994,59964105,7512087,ef,90830876,172055103,121288314,ev,551173119,711561293],p [M,c,b,d,bf,W,w,b2,N,t,br,bq,bZ,b1,b8,eL,qg,cI] [992,12512796352,101926512992,99200,11206384608,122146947192,-116133074060,65571622795,10552348416,2578202048,7451990304,2029074744,169510981880,347866871008,127871452112,137484832388,7429662296,509694840972],p [M,c,d,bf,W,w,b2,N,t,br,bZ,b1,b8,hz,eL,cI,lm,eC] [62,782049772,6200,709533968,9509036982,-8195743520,3707632095,659521776,161137628,465749394,9969485440,21741679438,8245600100,507268686,8905277488,25293942822,346671652,6370407062],p [M,c,b,d,l,z,N,t,b2,br,bq,d8,b1,b8,eL,qh,cI,fe] [4,bh,2450117069,bc,638324989,444029036,bk,bi,210593330,bj,f8,433793164,764364007,g5,40908765,ev,1478491356,2039123065],p [M,c,d,bg,w,z,N,t,br,bZ,d8,b1,b8,hz,eL,cI,hA,eC] [3,37841118,300,354766984,693992762,301939365,31912344,7796982,22536261,802829152,510283940,1052016747,398980650,24545259,370308190,dQ,17557854,it],p [M,c,b,d,l,z,N,t,b2,br,bq,d8,b1,b8,eL,cI,hA,fe] [4,bh,2450117069,bc,638324989,444029036,bk,bi,210593330,bj,f8,433793164,764364007,g5,40908765,1478491356,ev,2039123065],p [M,c,b,d,bf,l,w,cw,z,b2,N,t,br,bq,b8,hB,ln,cu] [812,10242329272,83431782812,81200,26189468552,284745866188,81205246332,41132563192,417078639740,21919194381,8637607776,2110383128,6099814644,11003155556,11246373912,32440298292,37369038788,800014875128],p [M,c,db,b,d,bf,l,w,z,b2,N,t,br,bq,cv,b8,hB,cu] [496,6256398176,42059359100,50963256496,49600,11213948288,173933435504,16286635148,87632870760,19808274337,5276174208,1289101024,3725995152,1014537372,41507829480,63935726056,9325587132,247823320116],p [M,c,i,b,d,l,w,cw,z,b2,N,t,br,bq,cv,b8,lo,et] [32,403638592,28666778604,3287952032,3200,39888290572,327270120,10218935036,45082512672,-12038326013,340398336,83167808,240386784,65454024,14343820588,4124885552,121829752,43064359764],p [M,c,f,e,b,d,bf,w,z,b2,N,t,br,bq,cv,b8,cu,b1] [4,bh,1138706964,928707787,bp,bc,ev,56137484,556304004,103339387,bk,bi,bj,f8,h7,g5,1171305336,eU],p [M,c,b,d,bf,b9,l,w,cw,z,b2,N,t,br,bq,fj,fl,qi] [20,dB,fv,2000,76143595,5800457235,1212987745,280687420,1171305336,7466741364,-947434735,e8,ee,e7,40908765,3222403765,3597071616,4397391467],p [M,c,f,e,b,d,bf,b9,w,z,b2,N,t,br,bq,fj,cu,fl] [4,bh,653553708,928707787,bp,bc,ev,eU,56137484,556304004,103339387,bk,bi,bj,f8,887078302,1171305336,h7],p [M,c,b,d,g,w,z,b2,N,t,br,J,fk,bZ,dZ,b1,lp,et] [4,bh,bp,bc,cc,504036966,1452102968,-190782209,bk,bi,bj,cG,504036966,1605490156,2706955346,898652030,cQ,454280920],p [M,c,e,b0,b,d,g,z,N,t,b2,br,J,ct,bZ,dZ,b1,cu] [2,gQ,258227010,58526180,gK,bn,149357056,222014518,gM,h9,30618137,gC,132993550,ef,298708112,363317504,701344498,511001226],p [M,c,e,b,d,g,l,w,z,b2,N,t,br,J,dx,fk,ct,cv] [4,bh,1587681065,bp,bc,cc,1292201679,569527406,1583083848,ck,bk,bi,bj,cG,341987729,110487317,bT,815798550],p [M,c,e,b0,d,g,w,z,b2,N,t,br,J,hv,dI,b1,eC,cu] [1,12613706,381216062,8076924,100,74678528,-53490862,4025535,47351041,10637448,2598994,7512087,66496775,16150848,gU,425349277,102748501,383668503],p [M,c,f,i,b,d,g,l,bg,w,z,b2,N,t,br,J,dJ,dK] [12,ca,ib,i8,cl,bw,cn,iS,ik,iV,4990492204,-933950097,bO,bP,bN,dt,e3,d6],p [M,c,y,b0,b,d,U,l,bg,w,bI,z,co,da,bq,I,bZ,qk] [28,353183768,297848544,3282564960,2876958028,2800,1132024264,2381735912,5242635443,12132683625,1576265699,6403028730,2179216893,72771832,163873304,210338436,7862179619,426404132],p [M,c,y,b0,b,d,bf,U,l,bg,w,bI,z,co,da,I,bZ,ql] [84,1059551304,893545632,2403164784,8630874084,8400,491619912,3723819400,17235121168,7013358127,15404710109,2124382087,12080597466,2604691383,218315496,631015308,2815597575,687267252],p [M,c,y,f,e,b,d,bf,l,bg,w,z,co,da,bq,I,cv,b8] [4,bh,bk,126453080,1160091447,bp,bc,ev,eU,390435112,1227442820,1337174228,189486947,bi,f8,bj,h7,g5],p [M,c,y,i,b,d,bf,bW,l,w,cw,z,co,da,bq,I,cv,qm] [32,403638592,340398336,22697120756,3287952032,3200,121829752,4124885552,33918632724,449099872,8269659004,37529068048,9510358659,83167808,65454024,240386784,12150885052,31977852332],p [M,c,y,f,e,b,d,bf,b9,w,z,qn,da,bq,I,fj,jp,qo] [4,bh,bk,653553708,928707787,bp,bc,ev,eU,-186439144,71150748,163983544,bi,f8,bj,887078302,242576628,1413881964],p [M,c,y,f,i,b,d,g,l,w,bI,z,co,da,J,dx,ct,I] [4,bh,bk,389462348,800185484,bp,bc,cc,27411680,297594556,543865700,1039218148,194264339,bi,cG,180542196,bT,bj],p [M,c,y,e,b,d,g,l,bg,bI,cw,z,co,da,J,fM,dI,I] [12,ca,bO,334677350,cl,bw,cn,1237374498,cq,951100546,563444194,3117654444,582793017,bP,dt,131395534,cr,bN],p [M,c,y,f,i,b,d,g,l,bg,w,z,co,da,J,dJ,dK,I] [12,ca,bO,ib,i8,cl,bw,cn,iS,ik,iV,4990492204,j5,bP,dt,e3,d6,bN],p [M,c,y,f,e,b,d,bf,U,l,bg,w,bI,z,bv,dy,bq,I] [12,ca,bO,1166921124,752099433,cl,bw,45686157,g5,1995502774,1201762774,3258090080,424238380,3041216172,bP,568460841,24545259,bN],p [M,c,y,f,i,b,d,g,l,w,bI,z,bv,dy,J,dx,ct,I] [4,bh,bk,389462348,800185484,bp,bc,cc,27411680,297594556,543865700,1039218148,bi,194264339,cG,180542196,bT,bj],p [M,c,y,e,b,d,g,l,bg,bI,cw,z,bv,dy,J,fM,dI,I] [12,ca,bO,334677350,cl,bw,cn,1237374498,cq,951100546,563444194,3117654444,bP,582793017,dt,131395534,cr,bN],p [M,c,y,f,i,b,d,g,l,bg,w,z,bv,dy,J,dJ,dK,I] [12,ca,bO,ib,i8,cl,bw,cn,iS,ik,iV,4990492204,bP,j5,dt,e3,d6,bN],p [M,y,f,e,i,b0,b,x,d,j,h,U,w,cC,cb,b6,cs,lc] [60,cH,d7,ec,cZ,cS,e2,ed,cA,cm,d4,cR,hL,-8172852924,jA,cx,cz,eT],p [M,f,e,i,b0,b,x,d,j,h,U,w,cC,cb,b6,cs,ld,N] [60,d7,ec,cZ,cS,e2,ed,cA,cm,d4,cR,hL,-8172852924,jA,cx,cz,eT,cH]]
@[reducible] def c20:List FQ.C:=[p [M,y,f,e,b,d,bf,U,l,bg,w,bI,cC,cb,b6,cs,e0,bq] [12,bO,1166921124,752099433,cl,bw,45686157,g5,1995502774,1201762774,3258090080,424238380,2889851700,hJ,bP,bN,568460841,24545259],p [M,y,f,i,b,d,g,l,w,bI,cC,cb,b6,cs,e0,J,dx,ct] [4,bk,389462348,800185484,bp,bc,cc,27411680,297594556,543865700,988763324,-50454824,bi,bj,194264339,cG,180542196,bT],p [M,y,e,b,d,g,l,bg,bI,cw,cC,cb,b6,cs,e0,J,fM,dI] [12,bO,334677350,cl,bw,cn,1237374498,cq,951100546,563444194,2966289972,hJ,bP,bN,582793017,dt,131395534,cr],p [M,y,f,i,b,d,g,l,bg,w,cC,cb,b6,cs,e0,J,dJ,dK] [12,bO,ib,i8,cl,bw,cn,iS,ik,iV,4839127732,hJ,bP,bN,j5,dt,e3,d6],p [M,y,f,e,i,b0,b,x,d,j,h,U,w,dh,di,b6,cs,lf] [60,cH,d7,ec,cZ,cS,e2,ed,cA,cm,d4,cR,hL,-7920578804,dB,cx,cz,eT],p [M,f,e,b0,b,x,d,j,h,U,bg,w,bI,dh,di,b6,cs,N] [24,4078003985,1836060539,621312281,1539420276,926543748,2400,140462832,196362072,1194856448,493506641,-335648806,878775634,-182969256,gq,62375856,180290088,255298752],p [M,y,f,b,d,h,bf,bl,U,l,bg,w,bI,dh,di,b6,cs,lg] [12,bO,536304300,cl,bw,du,d6,200763870,664349514,2251226226,925050438,2181033216,323122812,1893042140,bh,bP,bN,372098769],p [M,y,f,e,i,b0,b,x,d,j,h,U,be,w,bI,es,b6,cs] [6,d5,f9,582391795,987013282,31951410,eb,dQ,bM,cr,d3,cc,4712510,-330665522,466447229,70969726,cX,d1],p [D,y,db,e,b,d,h,bf,b9,U,cU,be,W,l,qp,eI,cV,lq] [2,bA,302319431,160718156,bL,bG,13002716,11457985,5116407,11457985,348948388,bz,487028056,700292218,159829,bD,331099122,bx],p [D,y,f,e,i,b0,b4,x,d,j,h,U,be,W,gh,eI,ci,lq] [15,eW,fw,fu,fy,eN,eS,eQ,f6,ej,eR,dU,gx,2770499292,122263566,f3,cO,eO],p [D,y,f,e,i,b0,b4,x,d,j,h,U,be,W,gh,eI,ci,I] [15,eW,fw,fu,fy,eN,eS,eQ,f6,ej,eR,dU,gx,2770499292,122263566,f3,cO,eO],p [D,y,i,b4,x,d,j,h,bl,U,be,W,l,r,bv,I,ci,qq] [6,bu,5731322584,627173128,1046852356,bs,bS,cd,6445343346,2534968584,bE,4544426604,eP,376739027,bo,bt,2534968584,2863522406],p [D,c,y,e,b4,x,d,j,h,W,l,r,bv,I,ci,b8,dM,gk] [5,h5,51149805,1431761203,45390539,iF,ih,29843680,42096530,482642199,966287005,fI,11522600,38034030,cB,dU,-754613396,-680712617],p [D,y,f,e,b0,b4,x,d,j,h,l,r,bv,I,ci,b8,cC,cb] [5,51149805,754613396,677147807,cB,45390539,iF,ih,29843680,42096530,211673609,fI,11522600,38034030,cB,dU,-923499764,-440857565],p [D,y,f,e,b0,b4,x,d,j,h,l,r,bv,I,ci,b8,dh,di] [15,eW,2263840188,2031443421,cO,eS,eQ,f6,ej,eR,635020827,fZ,f3,eO,cO,2898906015,-2329641727,h5],p [D,y,f,e,b0,b4,x,d,j,h,l,r,bv,I,ci,b8,fi,es] [5,51149805,754613396,677147807,cB,45390539,iF,ih,29843680,42096530,211673609,fI,11522600,38034030,cB,dU,482642199,h5],p [D,y,f,e,b4,x,d,j,bW,b9,be,W,r,bv,I,ci,dW,jp] [5,51149805,966287005,465474198,45390539,iF,ih,29843680,754628396,211673609,h5,923499764,fI,11522600,38034030,cB,42096530,cB],p [D,y,f,e,i,b0,b4,x,d,j,h,U,r,bv,ch,ci,cb,I] [15,eW,fw,fu,fy,eN,eS,eQ,f6,ej,eR,dU,fZ,f3,2770499292,cO,-1322572695,eO],p [D,y,f,e,i,b0,b4,x,d,j,h,U,r,bv,ci,dh,di,I] [15,eW,fw,fu,fy,eN,eS,eQ,f6,ej,eR,dU,fZ,f3,cO,-2329641727,h5,eO],p [D,y,f,e,i,b0,b4,x,d,j,h,U,r,bv,ci,fi,es,I] [15,eW,fw,fu,fy,eN,eS,eQ,f6,ej,eR,dU,fZ,f3,cO,1447926597,gx,eO],p [D,f,e,b,x,d,j,h,U,be,W,l,dg,hq,gg,N,I,ci] [9,1077416639,2011790835,133464199,496054643,410768415,53718624,75773754,dp,793543617,1447132406,661899970,eN,34225445,20740680,92069649,68461254,dp],p [D,y,e,b,d,bf,bW,g,b9,U,be,l,dg,eG,eK,gg,fb,I] [2,bA,712435846,bL,bG,cg,174155024,cY,142876138,cg,bz,562053000,175170188,163600726,345112492,bD,86597781,bx],p [D,y,f,e,b,d,bf,g,b9,U,be,W,l,dg,eK,jk,t,I] [2,bA,10554298,538280822,bL,bG,cg,cY,317031162,cg,bz,163600726,387897976,338770914,345112492,72770661,bD,bx],p [D,y,f,e,b,d,bf,g,b9,U,be,W,l,dg,eK,co,bv,I] [2,bA,10554298,538280822,bL,bG,cg,cY,317031162,cg,bz,163600726,387897976,338770914,345112492,72770661,bD,bx],p [D,c,f,e,b,x,d,j,g,b9,W,l,cW,N,gi,fN,cf,cs] [6,bE,dT,f7,cP,cF,bs,bS,cd,dO,gH,f2,fU,bu,cB,bo,cB,bt],p [D,c,f,e,b,x,d,j,g,b9,W,l,cW,N,fN,cf,gi,cs] [6,bE,dT,f7,cP,cF,bs,bS,cd,dO,gH,f2,fU,bu,bo,cB,cB,bt],p [D,c,f,e,b,x,d,j,g,b9,W,l,cW,gj,cj,fO,cf,cL] [6,bE,dT,f7,cP,cF,bs,bS,cd,dO,gH,f2,fU,cB,bu,bo,cB,bt],p [D,c,f,e,b,x,d,j,g,b9,W,l,cW,cj,fO,cf,gj,cL] [6,bE,dT,f7,cP,cF,bs,bS,cd,dO,gH,f2,fU,bu,bo,cB,cB,bt],p [D,c,i,b4,x,d,j,bW,g,l,cW,z,cj,dj,cf,fP,fm,qr] [8,hh,1319918984,100759250,660331554,gZ,h6,1411374312,67354448,1546059208,-635211714,1406052856,hm,gI,1103207381,1103207381,hc,1173543350],p [D,c,e,b,x,d,j,g,b9,l,cW,z,cj,dj,cf,fP,fm,J] [6,bE,j6,cP,cF,bs,bS,487979147,i6,eP,fU,hN,bu,bo,cB,cB,bt,437463311],p [D,c,f,e,b,d,j,bW,cW,z,cj,dj,cf,fP,fm,lr,b1,qs] [2,bz,386514802,133923676,bL,bG,cg,352843578,he,ix,bA,bD,cE,cE,bx,cF,ei,cY],p [D,c,i,b0,b4,x,d,j,h,U,W,l,jm,w,d9,N,li,I] [6,bE,3582874802,716686579,627173128,1046852356,bs,bS,cd,iD,1151875120,eP,1431761203,-1103207381,376739027,bu,bo,bt]]
@[reducible] def c21:List FQ.C:=[p [D,c,y,f,e,i,b0,b4,x,d,j,h,U,W,w,dX,bY,cL] [15,gx,eW,fw,fu,fy,eN,eS,eQ,f6,ej,eR,dU,1447926597,-2042137851,fZ,f3,eO],p [D,c,f,e,i,b0,b4,x,d,j,h,U,W,w,jn,N,b6,fm] [15,gx,fw,fu,fy,eN,eS,eQ,f6,ej,eR,dU,1447926597,-2042137851,fZ,eW,f3,eO],p [D,c,y,i,b0,b4,d,j,g,U,W,jq,w,eH,el,cs,hD,fl] [8,hh,hm,244341880,42765692,761102804,gZ,h6,67354448,470458104,941069844,660337554,-1173561350,134585909,gI,hc,2206396762,2065694824],p [D,c,e,b,d,w,z,N,t,b2,I,bq,bZ,hx,dZ,b1,b8,lj] [2,bz,1093443134,bL,bG,918111148,2187735510,bA,bD,-168270437,bx,cg,446202162,30911276,2430195820,ei,328968634,858423788],p [D,c,b,d,bg,w,z,b2,N,t,I,bq,bZ,hx,dZ,b1,b8,eL] [6,bE,cy,bs,1093443134,2754333444,2189433994,-504811311,bu,bo,bt,bS,2432049620,92733828,1823371790,ie,986905902,705058038],p [D,c,e,b0,b,d,bf,bl,U,W,w,b2,N,t,I,bZ,lk,ll] [2,bz,150382846,377406542,bL,bG,cg,1797756252,ei,1813158146,-1082335680,-72770661,bA,bD,bx,398452274,cY,1427448172],p [D,c,d,l,w,z,N,t,b2,I,bq,d8,b1,b8,hy,cI,eC,qt] [4,ey,ew,892404324,fY,941775868,eA,eB,226244061,dR,f0,534292164,541328896,657937268,hd,2251139740,f1,3359076744],p [D,c,b,d,l,w,z,N,t,b2,I,bq,d8,b1,b8,hy,cI,fe] [4,ey,3359076744,ew,892404324,fY,941775868,eA,eB,226244061,dR,f0,534292164,541328896,657937268,hd,2251139740,3079290592],p [D,c,b,d,bf,w,z,b2,N,t,I,bZ,d8,b1,b8,qu,cI,qv] [31,2733316903,2168342678,1414868985,260222239,260222239,5968899295,3149958930,317128791,71440120,235810986,6251201670,11721829623,11111432455,5469075459,75191423,17713148086,260998486],p [D,c,d,bf,w,z,b2,N,t,I,bZ,d8,b1,b8,hz,cI,lm,eC] [31,2733316903,1414868985,330168777,330168777,6108792371,3184932199,317128791,71440120,235810986,6321148208,11651883085,11111432455,5469075459,260998486,18412613466,145137961,2168342678],p [D,c,b,d,l,w,z,N,t,b2,I,bq,d8,b1,b8,qw,cI,fe] [8,hh,5079855860,gZ,1630252268,84193060,1574438976,hm,gI,413849027,hc,cY,hY,1237214172,hY,30911276,3111272060,4520283556],p [D,c,d,bg,w,z,b2,N,t,I,bZ,d8,b1,b8,hz,cI,hA,eC] [1,88171513,45640935,110056259,330168777,395869125,42386316,10229961,2304520,7606806,303313660,496574061,358433305,dl,8419306,267336698,dq,69946538],p [D,c,b,d,l,w,z,N,t,b2,I,bq,d8,b1,b8,cI,hA,fe] [8,hh,5079855860,gZ,1630252268,84193060,1574438976,hm,gI,413849027,hc,cY,hY,1237214172,hY,3111272060,30911276,4520283556],p [D,c,b,d,bf,l,w,cw,z,b2,N,t,I,bq,b8,hB,ln,cu] [4060,357976342780,283982944280,185302196100,154082181252,1455239218300,447977725272,111318222484,2054800164900,200022595549,41533641660,9356351200,30883632360,58779108804,196846140020,188628221896,200934052856,4780945406412],p [D,c,i,b,d,bf,l,w,cw,z,b2,N,t,I,bq,cv,b8,et] [16,1410744208,14945602716,1119144608,730254960,hd,20680535596,230208672,4908819812,22907802304,-5950808341,163679376,36872320,121708896,g0,7540568884,2755394176,20396901044],p [D,c,db,b,d,bf,l,w,z,b2,N,t,I,bq,cv,b8,hB,cu] [248,21866535224,1402527332,17346741424,11318951880,5757497728,88891459640,8367482588,60322603712,6470290701,2537030328,571520960,1886487888,521996972,31193614272,42708609728,4799248172,117073299140],p [D,c,i,b,d,l,w,cw,z,b2,N,t,I,bq,cv,b8,lo,et] [16,1410744208,17974907764,1119144608,730254960,23709840644,168386120,5897980644,26740800528,-7233626295,163679376,36872320,121708896,g0,8653374820,2755394176,hd,26022753276],p [D,c,e,b,d,bf,l,w,z,b2,N,t,I,bq,cv,b8,cu,qx] [4,ey,3481644031,f1,ew,1759183,1433733220,112337988,927702404,87393471,eA,eB,dR,22115761,548365628,551883994,1639443524,54785820],p [D,c,i,b,d,bf,bW,l,w,cw,z,b2,N,t,I,bq,et,fl] [24,2116116312,3566981864,1678716912,1095382440,92733828,4133091264,12169381184,345313008,3592945276,19280565688,-4213356959,245519064,55308480,182563344,cd,11743929356,7540568884],p [D,c,e,b,d,bf,b9,w,z,b2,N,t,I,bq,fj,cu,fl,hD] [2,bz,482945433,bL,bG,g9,ei,gT,409065382,23152053,bA,bD,bx,g1,372442338,iO,744259520,415290886],p [D,c,f,e,b,d,bf,b9,w,z,b2,N,t,I,bq,fj,cu,hs] [2,bz,744259520,482945433,bL,bG,g9,ei,gT,409065382,23152053,bA,bD,bx,g1,372442338,iO,328968634],p [D,c,b,d,g,w,z,b2,N,t,I,J,fk,bZ,dZ,b1,lp,et] [4,ey,f1,ew,iD,520444478,1743915384,-257082259,eA,eB,dR,352843578,520444478,1813918560,3107404642,913288742,f0,637163300],p [D,c,e,b0,b,d,g,z,N,t,b2,I,J,ct,bZ,dZ,b1,cu] [2,bz,269757566,eh,bL,bG,cE,ix,bA,bD,1569990,bx,dl,dq,386514802,534286164,ei,440612268],p [D,c,f,e,b,d,g,w,z,b2,N,t,I,J,ct,cv,b1,qy] [2,bz,1415510700,269757566,bL,bG,cE,440612268,1232737750,dN,bA,bD,bx,dl,dq,1028995898,ei,iB],p [D,c,f,e,b,d,g,w,z,b2,N,t,I,J,dx,b1,qz,qA] [6,bE,130548508,809272698,cy,bs,dp,292840906,1640221454,fq,bu,bo,bt,dS,1028995898,ie,915217072,eY],p [D,c,e,b,d,g,w,z,b2,N,t,I,J,dx,cv,b1,hv,qB] [6,bE,2116594466,cy,bs,dp,750449442,2555438526,fq,bu,bo,bt,dS,1225048246,1372825608,2804260714,295536724,eY],p [D,c,e,b,d,h,l,w,z,b2,N,t,I,ct,cv,dM,gk,b8] [2,bz,1685268266,bL,bG,cY,1415510700,440612268,1232737750,dN,bA,bD,bx,dq,1028995898,-698644090,iB,iD],p [D,c,e,b0,b,d,g,w,z,b2,N,t,I,J,hv,dI,b1,cu] [16,1410744208,5250178944,295554724,1119144608,730254960,1546083208,-1364115052,83875608,740103485,163679376,36872320,121708896,1411374312,591061448,h6,7280992088,6435072404],p [D,c,f,i,b,d,g,l,bg,w,z,b2,N,t,I,J,dJ,dK] [6,bE,1417320086,1218275328,cy,bs,dp,3368875158,1392715952,3555771690,2595219214,-504811311,bu,bo,bt,dS,ga,bS],p [D,c,y,f,e,b,d,bf,U,l,bg,w,bI,z,co,da,bq,I] [6,bE,bu,1165781922,163158897,cy,bs,23183457,344424272,613946126,533855390,1343470150,298057358,1606058382,319343655,bo,12628959,bt],p [D,c,y,f,i,b,d,g,l,w,bI,z,co,da,J,dx,ct,I] [6,bE,bu,939821206,1616212832,cy,bs,dp,105944374,292840906,915217072,1640221454,325749231,bo,dS,113778826,eY,bt],p [D,c,y,e,b,d,g,l,bg,bI,cw,z,co,da,J,fM,dI,I] [12,1058058156,122759532,661312753,839358456,547691220,gs,324154127,fY,1298843798,412215626,3280442908,651498462,27654240,dO,502081339,bS,91281672]]
@[reducible] def c22:List FQ.C:=[p [D,c,y,f,i,b,d,g,l,bg,w,z,co,da,J,dJ,dK,I] [6,bE,bu,1417320086,1218275328,cy,bs,dp,3368875158,1392715952,3555771690,2595219214,504811311,bo,dS,ga,bS,bt],p [D,c,y,f,e,b,d,bf,U,l,bg,w,bI,z,bv,dy,bq,I] [6,bE,bu,1165781922,163158897,cy,bs,23183457,344424272,613946126,533855390,1343470150,298057358,1606058382,bo,319343655,12628959,bt],p [D,c,y,f,i,b,d,g,l,w,bI,z,bv,dy,J,dx,ct,I] [6,bE,bu,939821206,1616212832,cy,bs,dp,105944374,292840906,915217072,1640221454,bo,325749231,dS,113778826,eY,bt],p [D,c,y,e,b,d,g,l,bg,bI,cw,z,bv,dy,J,fM,dI,I] [12,1058058156,122759532,661312753,839358456,547691220,gs,324154127,fY,1298843798,412215626,3280442908,27654240,651498462,dO,502081339,bS,91281672],p [D,c,y,f,i,b,d,g,l,bg,w,z,bv,dy,J,dJ,dK,I] [6,bE,bu,1417320086,1218275328,cy,bs,dp,3368875158,1392715952,3555771690,2595219214,bo,504811311,dS,ga,bS,bt],p [D,y,f,e,b,x,d,j,h,bl,U,l,bg,w,cC,cb,b6,ce] [3,30689883,529777391,386642583,63152463,146687151,hX,eY,25257918,509921328,363234177,125317134,fI,jx,-313068428,-264514539,6913560,22820418],p [D,y,f,e,b,x,d,j,h,bl,U,l,bg,w,dh,di,b6,ce] [3,30689883,529777391,386642583,63152463,146687151,hX,eY,25257918,509921328,363234177,125317134,fI,jx,-224896915,88171513,6913560,22820418],p [D,y,f,e,b,x,d,j,h,bl,U,l,bg,w,fi,es,b6,ce] [3,30689883,529777391,386642583,63152463,146687151,hX,eY,25257918,509921328,363234177,125317134,fI,jx,48553889,264514539,6913560,22820418]]
@[reducible] def c23:List FQ.C:=[p [ba,c,f,e,b0,b4,x,d,j,h,g,U,W,bK,N,gc,ls,l6,cp] [4,ft,gv,hS,hR,iA,iK,bc,fE,j0,iU,32826272,1268823452,iL,fs,g7,fx,fC,fx],p [ba,c,f,e,b0,b4,x,d,j,h,g,U,W,bK,lu,cj,eD,l7,cp] [4,ft,gv,hS,hR,iA,iK,bc,fE,j0,iU,32826272,1268823452,iL,fx,fs,g7,fC,fx],p [ba,c,f,e,b0,b4,x,d,j,h,g,U,W,bK,jr,cj,l8,jd,cp] [4,ft,gv,hS,hR,iA,iK,bc,fE,j0,iU,32826272,1268823452,iL,fx,fs,g7,fC,fx],p [ba,f,e,b0,b4,x,d,j,h,g,U,be,bK,gc,dL,qC,ch,qD,cp] [4,gv,hS,hR,iA,iK,bc,fE,j0,iU,32826272,ft,iL,43944451,fs,26885829,1382126960,fC,fx],p [ba,c,y,e,b4,d,j,bl,g,fQ,eu,W,jq,w,eH,eD,cL,hD,fl] [2,bQ,bF,120388832,897938382,bn,bX,hl,ez,146076298,146076298,659031430,469904292,-615980590,119721825,bC,bB,531790534,511274114],p [M,c,f,e,i,b0,b,x,d,j,h,U,W,bK,N,fN,cp,ls,ce] [60,dD,d7,ia,cZ,cS,iC,ii,cA,cm,d4,cR,g8,io,cH,cx,eX,eX,cz],p [M,c,f,e,i,b0,b,x,d,j,h,U,W,bK,cj,fO,cp,lu,cL] [60,dD,d7,ia,cZ,cS,iC,ii,cA,cm,d4,cR,g8,io,cH,cx,eX,eX,cz],p [M,c,f,e,i,b0,b,x,d,j,h,U,W,bK,cj,dj,cp,jr,cL] [60,dD,d7,ia,cZ,cS,iC,ii,cA,cm,d4,cR,g8,io,cH,cx,eX,eX,cz],p [M,c,f,e,i,b0,b,x,d,j,h,U,W,bK,jr,cj,dj,cp,cL] [60,dD,d7,ia,cZ,cS,iC,ii,cA,cm,d4,cR,g8,io,eX,cH,cx,eX,cz],p [M,c,f,e,b0,b,x,d,j,h,U,cJ,l,bK,dL,z,dj,cp,l3] [18,227046708,3111449786,1550198917,617294842,1154565207,694907811,1800,105347124,147271554,148601414,2242622766,1819545988,391080459,191474064,466338150,46781892,191474064,135217566],p [M,f,b,x,d,j,bW,g,b9,be,l,bK,jl,ch,lv,e1,cf,fP,fp] [6,g6,eb,dQ,bM,cr,61495355,d3,736465945,ds,259981525,d2,d5,212645178,d1,cX,539737529,385767797,46781892],p [M,f,e,B,b,x,d,j,h,cJ,be,l,bK,ch,lv,e1,cf,hE,fp] [6,795819202,739508579,3042634,eb,dQ,bM,cr,d3,cn,ds,996447470,d2,212645178,d1,cX,bN,d5,46781892],p [M,c,y,e,b4,d,j,h,fQ,eu,W,jq,w,eH,el,cL,hD,fl,b8] [8,gq,85099584,32757880,580700988,800,46820944,65454024,295102972,295102972,1104836868,701344498,-996447470,196248291,20791952,60096696,1896176946,1799482952,1194856448],p [M,c,i,b,d,eu,l,w,cw,z,b2,N,t,br,bq,b8,et,lw,qE] [24,302728944,7255658216,2465964024,2400,3936215684,15671792192,-3233901524,5692490344,18966332544,-5237405745,255298752,62375856,180290088,140462832,2910919536,13478022204,3936215684,365489256],p [M,c,b,d,bf,eu,l,w,cw,z,b2,N,t,br,cv,b8,et,lw,qF] [40,504548240,4109940040,4000,gN,3898839788,14026889960,-3664735068,3370076592,10591126592,-2449944513,425497920,103959760,300483480,1078469816,5319742000,4838461132,3898839788,327270120],p [D,c,f,e,b,d,bW,U,cW,z,cj,dj,fp,qH,fm,lr,b1,gl,qI] [2,bz,446202162,372673116,bL,bG,484155770,eh,245029400,ix,bA,bD,73885681,73885681,bx,918111148,657179250,cg,198035884],p [D,c,f,e,qJ,b,x,d,j,h,U,cU,eJ,fg,dL,z,dj,cp,l5] [10,881715130,1932574010,1102446983,108857826,476582792,222882588,456409350,eh,84193060,409198440,96717860,304145415,1141802129,102299610,939169190,23045200,102299610,76068060],p [D,f,e,b,x,d,j,g,b9,be,l,cW,jl,ch,hF,e1,cf,fP,fp] [6,dT,f7,cP,cF,bs,bS,cd,dO,bE,f2,fU,bu,251060628,bt,bo,639231257,486569819,41481360],p [D,f,e,b,x,d,j,h,cU,eJ,l,fg,ch,hF,e1,hE,lx,fp,cb] [2,221563222,360410023,133613116,he,bG,cg,cY,183022948,101748927,164951580,263397595,83686876,bx,bD,bA,dR,bo,-176343026],p [D,f,e,b,x,d,j,h,cU,eJ,l,fg,hF,e1,hE,lx,fp,dh,di] [6,664689666,1081230069,400839348,18839880,bs,bS,cd,549068844,305246781,494854740,790192785,bt,bo,bu,91281672,41481360,-74717602,bz],p [D,e,jT,b,x,d,j,h,eJ,be,l,cW,fg,hF,e1,cf,hE,fp,es] [2,443468760,141438637,119751679,20141397,bG,cg,cY,cE,92656150,386514802,-13861437,124893110,bx,bD,dR,bA,bo,83686876],p [D,c,f,e,b,d,bf,qK,l,w,z,b2,N,t,I,bq,cv,b8,qL] [2,bz,1064192414,1199812043,bL,bG,g9,iO,ei,547175836,1445864886,-106447885,bA,bD,bx,g1,1365768138,344424272,iO],p [D,c,e,b,d,bf,eu,l,w,z,b2,N,t,I,cv,b8,cu,qM,qN] [8,hh,3468997824,559572304,gZ,h6,88463044,2867466440,-40713156,1324626544,64208137,hm,gI,hc,1273657344,1546083208,1421163124,88463044,67354448]]
@[reducible] def c24:List FQ.C:=[p [M,f,e,i,b0,b,x,d,j,h,U,be,cW,N,dL,ch,ly,hG,cp,fR] [60,d7,ec,cZ,cS,e2,ed,cA,cm,d4,cR,dD,5597366748,247957977,390288903,j1,cz,cx,1291739343,467818920],p [M,f,e,b0,b,x,d,j,h,U,cU,eJ,be,bK,dL,ch,ly,hG,cp,fS] [13,1941602728,304284985,778443763,899926470,435804043,1300,76084034,106362789,555960581,132147641,70806172,163978178,564890621,138286824,1795135563,97657131,33786922,333601086,101360766],p [M,f,e,b0,b,x,d,j,h,bl,U,be,bK,dL,ch,lz,e1,fS,lA,cp] [6,f9,34969355,35880610,eb,dQ,bM,cr,d3,323494794,406545710,ds,192736009,d5,655071498,d1,cX,217830821,127685777,110606580],p [M,f,e,b0,b,x,d,j,h,U,cJ,be,l,cW,dL,ch,lz,e1,fS,cp] [9,1437810661,630991220,343254089,288178590,636557919,900,52673562,73635777,320385391,383057331,113523354,289433174,578208027,95737032,982607247,67608783,23390946,135217566,165909870],p [D,c,f,e,i,b,x,d,j,h,U,fQ,eu,W,bK,N,fN,fR,qP,cs] [60,iP,hQ,iI,hW,hU,iq,il,iz,iM,h1,f4,f4,iQ,i5,iR,hZ,cO,cO,iJ],p [D,c,f,e,i,b,x,d,j,h,U,fQ,eu,W,bK,cj,fO,fR,qQ,cL] [60,iP,hQ,iI,hW,hU,iq,il,iz,iM,h1,f4,f4,iQ,i5,iR,hZ,cO,cO,iJ],p [D,c,f,e,i,b,x,d,j,h,U,fQ,eu,W,bK,cj,dj,fR,lB,fm] [60,iP,hQ,iI,hW,hU,iq,il,iz,iM,h1,f4,f4,iQ,i5,iR,hZ,cO,cO,iJ],p [D,c,f,e,i,b,x,d,j,h,U,fQ,eu,W,bK,lB,cj,dj,fR,fm] [60,iP,hQ,iI,hW,hU,iq,il,iz,iM,h1,f4,f4,iQ,i5,cO,iR,hZ,cO,iJ],p [D,f,e,b0,b,x,d,j,h,U,cU,eJ,be,bK,dL,ch,lC,hG,cp,fR] [13,2512346213,869874167,947762487,299191121,610113873,593332155,77593568,109450978,734808429,51060896,128449515,1146229669,371092261,132989493,2226535610,98888478,29958760,330766449,89876280],p [D,f,e,b0,b,x,d,j,h,U,eJ,be,l,bK,dL,ch,lC,hG,cp,fS] [9,1264946945,916556443,596907019,189457389,440061453,410768415,53718624,75773754,319061609,391079391,793543617,474369664,168055665,92069649,1292559570,68461254,20740680,228992157,62222040],p [D,f,e,b0,b,x,d,j,h,U,be,l,cW,dL,ch,lD,e1,fS,lA,cp] [6,751509362,615662092,24923702,80668232,339010996,bs,bS,cd,iD,bE,408035044,91273388,bu,662505132,bt,bo,337842197,246560525,102861126],p [D,f,e,b0,b,x,d,j,h,U,cJ,be,l,cW,dL,ch,lD,e1,fS,cp] [9,1620385093,1170053663,283946078,121002348,508516494,410768415,53718624,75773754,333220678,739681575,793543617,858613091,136910082,92069649,993757698,68461254,20740680,136922508,154291689]]
end _F754_0
private theorem _k0:FQ.allOk 1 _F754_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F754_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F754_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F754_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F754_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F754_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _F754_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _F754_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _F754_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 10 _F754_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _F754_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _F754_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _F754_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 16 _F754_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _F754_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F754_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F754_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 17 _F754_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 17 _F754_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 17 _F754_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 17 _F754_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 17 _F754_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 17 _F754_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 18 _F754_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 19 _F754_0.c24=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashG64x68p71bec59460:Rules53 .g 64 ⟨1000003000,979067899,-939808584,230460642,537175735,-767620377,-166405501,0,28325877,798563498,13957234,20000006000,-286464875,100,27136010,17707570,13867125⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p7:=h.pay.pos;have p8:=h.q.he.1;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n2:=h.q.hc;have n3:=h.q.hL;have n4:=h.q.hi;have n5:=h.q.hr;have n7:=h.q.hX;have n8:=h.oddLimit;have n9:=h.limit;have Q0:=h.cz;have Q1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y6,x4,u1⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩
  ·exact FQ.g15 _k11 0 n2 n4 Q1 Q0 p7 p4 un ue ezr erz kwz y4 y6 x4 u1
  ·rcases h.noGPay with y0|⟨y0,w0⟩|y0
   ·exact FQ.g16 _k12 0 n2 n3 n7 p8 n0 Q1 Q0 p7 p4 ut ez erz az y4 y6 y0
   ·exact FQ.g16 _k12 1 n2 n3 n7 n1 Q1 Q0 re ez ezr erz az hz.hw y4 y6 y0 w0
   ·rcases h.zeros60 with ⟨y1,y8⟩|⟨y1,y8⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩
    ·exact FQ.g16 _k12 1 n2 n3 n7 n1 Q1 Q0 re ez ezr erz az hz.hw y4 y6 y1 y8
    ·exact FQ.g16 _k12 2 n2 n3 n7 h.q.he.2 n4 Q1 Q0 n9 p4 un ez ezr y4 y6 y0 y8
    ·exact FQ.g16 _k12 3 n2 n3 n7 n4 n0 Q1 Q0 n9 p4 ut ezr erz hz.hw y4 y6 m5
    ·rcases h.zero66 with y3|y3|y3|y3
     ·exact False.elim (FQ.f1 _k0 0 y1 y3)
     ·exact False.elim (FQ.f3 _k2 0 y8 y3)
     ·rcases h.zero67 with y5|y5|y5|⟨y5,w8⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k0 0 y1 y5)
      ·exact False.elim (FQ.f3 _k2 0 y8 y5)
      ·exact FQ.g16 _k12 4 n2 n3 n7 p8 n4 n0 n5 Q1 Q0 n9 p4 ut erz y4 y6 y5
      ·exact FQ.g17 _k17 0 n2 n3 n7 n4 n0 n5 Q1 Q0 p4 n8 ut ay erz y4 y6 y3 w8
      ·exact FQ.g16 _k12 5 n2 n3 n7 n4 n0 n5 Q1 Q0 p4 ut erz y4 y6 m5 y3 y5
      ·exact FQ.g17 _k17 1 n2 n3 n7 p8 n4 n0 n5 Q1 Q0 p4 n8 ut ay erz y4 y6 y5
      ·exact FQ.g17 _k17 2 n2 n3 n7 p8 n4 n0 n5 Q1 Q0 p4 n8 ut ay erz y4 y6 y5
     ·rcases h.zero67 with y5|y5|y5|⟨y5,w8⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k0 0 y1 y5)
      ·exact False.elim (FQ.f3 _k2 0 y8 y5)
      ·exact FQ.g16 _k12 6 n2 n3 n7 n4 n0 n5 Q1 Q0 p4 ut erz y4 y6 m5 y3 y5
      ·exact FQ.g16 _k12 7 n2 n3 n7 n4 n0 Q1 Q0 p4 un ezr erz y4 y6 m5 y3 w8
      ·exact FQ.g16 _k12 8 n2 n3 n7 n4 n0 Q1 Q0 p4 un ezr erz hz.hw y4 y6 m5 y5
      ·exact FQ.g16 _k12 9 n2 n3 n7 p8 n4 n0 n5 Q1 Q0 p4 ut erz y4 y6 y3 y5
      ·exact FQ.g16 _k12 10 n2 n3 n7 p8 n4 n0 n5 Q1 Q0 p4 ut erz y4 y6 y3 y5
    ·exact FQ.g16 _k12 11 n2 n3 n7 p8 n4 n0 Q1 Q0 p4 ut ezr erz y4 y6 m1 m5
    ·rcases h.neg hz with y3|⟨y3,w4⟩
     ·rcases h.zero67 with y5|y5|y5|⟨y5,w8⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k0 0 y1 y5)
      ·exact False.elim (FQ.f3 _k2 0 y8 y5)
      ·exact FQ.g16 _k12 4 n2 n3 n7 p8 n4 n0 n5 Q1 Q0 n9 p4 ut erz y4 y6 y5
      ·exact FQ.g16 _k12 12 n2 n3 n7 n4 n0 n5 Q1 Q0 n9 p4 ut erz y4 y6 y3 w8
      ·exact FQ.g16 _k12 13 n2 n3 n7 p8 n4 n0 n5 Q1 Q0 p4 ut erz y4 y6 m5 y5
      ·exact FQ.g16 _k12 14 n2 n3 n7 p8 n4 n0 n5 Q1 Q0 n9 p4 ut erz y4 y6 y5
      ·exact FQ.g16 _k12 15 n2 n3 n7 p8 n4 n0 Q1 Q0 n9 p4 un ezr erz y4 y6 y5
     ·rcases h.zero67 with y5|y5|y5|⟨y5,w8⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k0 0 y1 y5)
      ·exact False.elim (FQ.f3 _k2 0 y8 y5)
      ·exact FQ.g16 _k12 16 n2 n3 n7 p8 n4 n5 Q1 Q0 n9 p4 un ezr y4 y6 y3 y5
      ·exact FQ.g16 _k12 17 n2 n3 n7 n4 n0 n5 Q1 Q0 n9 p4 un ezr y4 y6 y3 w8
      ·exact FQ.g16 _k12 18 n2 n3 n7 p8 n4 n5 h.q.ha Q1 Q0 p4 un ezr y4 y6 y3 y5
      ·exact FQ.g16 _k12 19 n2 n3 n7 n4 n5 Q1 Q0 n9 p4 un ue ezr y4 y6 y3 y5
      ·exact FQ.g16 _k12 20 n2 n3 n7 n4 n0 n5 Q1 Q0 n9 p4 un ezr y4 y6 y3 y5
    ·rcases h.zero67 with y3|y3|y3|⟨y3,w4⟩|y3|y3|y3
     ·exact False.elim (FQ.f1 _k0 0 y1 y3)
     ·exact False.elim (FQ.f3 _k2 0 y8 y3)
     ·exact FQ.g16 _k12 21 n2 n3 n7 p8 n4 n0 Q1 Q0 n9 p4 ut ezr erz y4 y6 y3
     ·exact FQ.g16 _k12 22 n2 n3 n7 n4 n0 n5 Q1 Q0 n9 p4 ut ue erz y4 y6 w4
     ·exact FQ.g16 _k12 23 n2 n3 n7 p8 n4 n0 n5 Q1 Q0 p4 ut erz y4 y6 m5 y3
     ·exact FQ.g16 _k12 14 n2 n3 n7 p8 n4 n0 n5 Q1 Q0 n9 p4 ut erz y4 y6 y3
     ·exact FQ.g16 _k12 15 n2 n3 n7 p8 n4 n0 Q1 Q0 n9 p4 un ezr erz y4 y6 y3
  ·exact FQ.g15 _k11 1 n2 n3 n7 n0 n1 n5 Q1 Q0 p4 ut rb ez erz y4 y6
  ·exact FQ.g15 _k11 2 n2 n3 n7 n0 n1 n5 Q1 Q0 p4 ut rb ez erz y4 y6
  ·exact FQ.g15 _k11 3 n2 n3 n7 h.q.he.2 n4 Q1 Q0 p7 p4 ut ez kz kwz y4 y6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p7:=h.pay.pos;have n1:=h.q.hv.2;have n3:=h.q.hL;have n4:=h.q.hi;have n7:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6,x4⟩|⟨y4,y6,x4⟩|⟨y4,y6⟩
  ·rcases hf with y0|y0
   ·exact FQ.g16 _k12 24 n3 n7 n4 n1 h.q.hK h.bi h.so h.cz p7 p4 ut cm hg ie y6 y0
   ·exact FQ.g17 _k17 3 n3 n7 h.q.he.1 n4 h.q.ha h.b0 h.so h.cz p7 p4 ut av cm hg y4 y6 y0
  ·rcases h.far1 hg more y4 with y0|y0
   ·exact FQ.g16 _k12 25 n3 n4 n1 h.b0 h.so h.cz p7 p4 ut cm ie gr her y4 y6 y0
   ·exact FQ.g16 _k12 26 n3 n7 n4 n1 h.b0 h.so h.cz p7 p4 ut cm ie gr y4 y6 y0
  ·exact FQ.g16 _k12 27 n3 n7 n4 n1 h.b0 h.so h.cz p7 p4 ut cm ie gr her y4 x4
  ·exact FQ.g17 _k17 4 n3 n7 n4 n1 h.bi h.cz p4 h.pay.floor ut av cm ie gr her hw y4 x4
  ·exact FQ.g17 _k17 5 n3 n7 n4 n1 h.bi h.cz p4 h.pay.floor ut av cm ie gr her hw y4 y6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p7:=h.pay.pos;have p8:=h.q.he.1;have n2:=h.q.hc;have n4:=h.q.hi;have Q0:=h.cz;have Q2:=h.b0;have Q3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with y9|y9
  ·specialize eqn y9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with y0|y0
    ·exact FQ.g18 _k23 0 n2 p8 n4 h.q.ha Q2 Q3 Q0 p7 p4 ut av hg hs hL hX wax0 wax1 y0
    ·exact FQ.g17 _k17 6 n2 n4 h.q.hv.2 Q2 Q3 Q0 p7 p4 ut hg ie hs hL hX wax0 wax1 y0
   ·rcases nu with y0|y0
    ·exact FQ.g18 _k23 1 n2 p8 n4 h.q.ha Q2 Q3 Q0 p7 p4 ut av hg hs wax0 wax1 wax2 wax3 y0
    ·exact FQ.g17 _k17 7 n2 n4 h.q.hv.2 Q2 Q3 Q0 p7 p4 ut hg ie hs wax0 wax1 wax2 wax3 y0
   ·rcases nu with y0|y0
    ·exact FQ.g18 _k23 2 n2 p8 n4 h.q.ha Q2 Q3 Q0 p7 p4 ut av hg hs wax0 wax1 wax2 wax3 y0
    ·exact FQ.g17 _k17 8 n2 n4 h.q.hv.2 Q2 Q3 Q0 p7 p4 ut hg ie hs wax0 wax1 wax2 wax3 y0
   ·exact FQ.g16 _k12 28 n2 p8 n4 h.q.hr Q2 Q3 Q0 p7 p4 ut hs rv y9 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with y0|y0
   ·exact FQ.g18 _k23 3 p8 n4 h.q.ha Q2 Q3 Q0 p7 p4 ut av cm hs hX lmu xmu y9 y y0
   ·exact FQ.g17 _k17 9 p8 n4 h.q.hr Q2 Q3 Q0 p7 p4 ut cm hs rv lmu xmu y9 y y0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p7:=h.pay.pos;have p8:=h.q.he.1;have p9:=h.q.he.2;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n2:=h.q.hc;have n3:=h.q.hL;have n4:=h.q.hi;have n6:=h.q.ha;have n7:=h.q.hX;have Q0:=h.cz;have Q1:=h.bi;have Q2:=h.b0;have Q3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y9|⟨y9,m9⟩|⟨y9,m9⟩|⟨y9,m9⟩
  ·specialize one y9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 0 n0 n1 n6 Q2 Q3 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k7 1 n0 n1 n6 Q2 Q3 hg hw high.eq wax0)
   ·exact FQ.g17 _k17 10 n2 n7 n0 n6 Q2 Q3 Q0 p7 p4 ut hg ie hw high.eq wax0 wax1 wax2
   ·rcases step53 r (57) with y0|y0
    ·exact FQ.g17 _k17 11 n2 n3 n7 n0 n6 Q2 Q3 Q0 p7 p4 ut hg ie high.eq wax0 wax1 y0
    ·rcases h.vCases with y1|⟨y1,y8,m1,m5,x9,k1⟩
     ·rcases step53 k (35) with y3|y3
      ·exact FQ.g16 _k12 29 n2 n3 n7 n0 Q2 Q3 Q0 p7 un ut ie y9 wax0 wax1 y0 y3
      ·exact FQ.g16 _k12 30 n2 n3 n7 p8 n4 Q1 Q0 p7 p4 ut y9 wax0 wax1 y0 y1 y3
     ·exact FQ.g17 _k17 12 n2 n3 n7 n4 Q2 Q3 Q0 p7 p4 hg ie high.eq wax0 wax1 y1 y8 k1
   ·exact FQ.g17 _k17 13 n2 p8 n4 n6 Q2 Q3 Q0 p7 p4 ut av hg high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with y0|y0
    ·rcases step53 r (44) with y1|y1
     ·exact False.elim (FQ.f8 _k7 2 n0 n1 n6 Q2 Q3 hg high.eq wax0 y1)
     ·exact FQ.g18 _k23 4 n2 n3 n4 Q2 Q0 p7 un ut yn ya hg la high.eq wax0 wax1 wax2 y0 y1
    ·exact FQ.g16 _k12 31 n2 n3 p8 n4 Q2 Q3 Q0 p7 p4 ut ie y9 wax0 wax1 wax2 y0
   ·rcases h.mains60 high with ⟨y0,w0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩|⟨y0,w0,w7,m0,x6⟩
    ·exact FQ.g17 _k17 14 n2 n7 n4 Q1 Q0 uv av ie lm high.eq high.w2 y9 wax0 wax1 wax2 y0 w0
    ·rcases splitGap53 h.q.hp (by decide) (21) with y1|y1
     ·rcases step53 r (42) with y3|y3
      ·exact False.elim (FQ.f7 _k6 0 n0 n1 n6 hg lm high.eq w0 y3)
      ·rcases h.vCases with y5|⟨y5,w8,m3,m2,u7,u8⟩
       ·rcases step53 p (194) with w1|w1
        ·rcases step53 k (53) with w3|w3
         ·exact FQ.g17 _k17 15 n2 n7 Q1 Q0 p4 ut high.eq y9 wax0 wax1 wax2 w7 m0 y1 y3 y5 w3
         ·exact FQ.g17 _k17 16 n2 n7 p9 n6 Q1 Q0 p4 ut y9 wax0 wax1 wax2 m0 y1 y5 w1 w3
        ·exact FQ.g17 _k17 17 n2 n7 n4 n6 Q1 Q0 p4 av y9 wax0 wax1 wax2 w7 y1 y3 y5 w1
       ·exact False.elim (FQ.f7 _k6 1 p9 n1 hg high.eq high.w2 y1 y5 w8)
     ·exact FQ.g17 _k17 18 n2 n7 n4 Q1 Q0 p4 ut ie high.eq y9 wax0 wax1 wax2 w0 w7 m0 y1
    ·rcases h.vCases with y1|⟨y1,y8,m1,m5,x9,k1⟩
     ·rcases step53 k (53) with y3|y3
      ·exact False.elim (FQ.f8 _k7 3 p9 lm high.eq y9 wax0 w0 y1 y3)
      ·rcases step53 p (194) with y5|y5
       ·rcases step53 a (0) with w1|w1
        ·exact False.elim (FQ.f9 _k8 0 p9 high.eq y9 wax0 w7 m0 y1 y3 y5 w1)
        ·exact FQ.g17 _k17 19 n2 n7 p9 n4 Q1 Q0 p4 ut high.eq y9 wax0 wax1 wax2 m0 y1 y3 w1
       ·exact FQ.g17 _k17 20 n2 n7 n4 n6 Q1 Q0 p4 ut hg high.eq wax0 wax1 wax2 w7 y1 y3 y5
     ·exact False.elim (FQ.f6 _k5 0 p9 n4 high.w2 w7 y1 y8)
    ·exact FQ.g17 _k17 21 n2 n7 p8 n0 Q1 Q0 p4 ut ie lm high.eq y9 wax0 wax1 wax2 w0 m0
    ·exact FQ.g17 _k17 21 n2 n7 p8 n0 Q1 Q0 p4 ut ie lm high.eq y9 wax0 wax1 wax2 w0 m0
   ·rcases se y9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y0,w0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩|⟨y0,w0,w7,m0,x6⟩
     ·exact FQ.g17 _k17 22 n2 n3 n7 n4 Q1 Q0 uv av ie lm high.eq high.w2 y9 wax0 y7 y0 w0
     ·exact FQ.g17 _k17 23 n2 n3 n7 n4 n0 Q1 Q0 p4 ut lm high.eq high.w2 y9 wax0 y7 w0 m0
     ·exact FQ.g17 _k17 24 n2 n3 n7 n4 Q1 Q0 p4 ut uv ie high.eq high.w2 high.w5 y9 wax0 y7 m0
     ·exact FQ.g17 _k17 25 n2 n3 n7 p8 n0 Q1 Q0 p4 ut ie lm high.eq y9 wax0 y7 w0 m0
     ·exact FQ.g17 _k17 25 n2 n3 n7 p8 n0 Q1 Q0 p4 ut ie lm high.eq y9 wax0 y7 w0 m0
    ·rcases h.mains60 high with ⟨y0,w0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩|⟨y0,w0,w7,m0,x6⟩
     ·exact FQ.g17 _k17 26 n2 n3 n7 n4 Q1 Q0 uv av ie lm high.eq high.w2 y9 wax1 ge8 y0 w0
     ·exact FQ.g17 _k17 27 n2 n3 n7 n4 n0 Q1 Q0 p4 ut lm high.eq high.w2 y9 wax1 ge8 w0 m0
     ·exact FQ.g17 _k17 28 n2 n3 n7 n4 Q1 Q0 p4 ut uv ie high.eq high.w2 high.w5 y9 wax1 ge8 m0
     ·exact FQ.g17 _k17 29 n2 n3 n7 p8 n0 Q1 Q0 p4 ut ie lm high.eq y9 wax1 ge8 w0 m0
     ·exact FQ.g17 _k17 29 n2 n3 n7 p8 n0 Q1 Q0 p4 ut ie lm high.eq y9 wax1 ge8 w0 m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 y9 with y0|⟨y0,w0⟩|y0
   ·exact FQ.g17 _k17 30 n3 n7 p8 n4 n6 Q2 Q3 Q0 p7 p4 ut av high.eq y9 m9 y y0
   ·exact FQ.g17 _k17 31 n7 p8 n4 n6 Q2 Q3 Q0 p7 p4 ut av high.eq y9 m9 y y0 w0
   ·rcases h.mains60 high with ⟨y1,y8⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5,x9⟩|⟨y1,y8,m1,m5,x9⟩
    ·exact FQ.g17 _k18 0 n3 n7 n4 Q1 Q0 uv av ie lm high.eq high.w2 y9 m9 y y0 y1 y8
    ·rcases splitGap53 h.q.hp (by decide) (42) with y3|y3
     ·rcases step53 p (53) with y5|y5
      ·exact False.elim (FQ.f9 _k8 1 p9 n0 n1 high.eq y9 y0 y8 m5 y3 y5)
      ·exact FQ.g17 _k18 1 n3 n7 n0 n6 Q1 Q0 p4 ut high.eq high.w2 y9 m9 y y0 m1 y3 y5
     ·rcases h.vCases with y5|⟨y5,w8,m3,m2,u7,u8⟩
      ·exact FQ.g17 _k18 2 n3 n7 p8 n4 Q1 Q0 p4 ut high.eq y9 m9 y y0 y8 m5 y3 y5
      ·exact FQ.g17 _k18 3 n3 n7 n4 Q1 Q0 p4 ie high.eq y9 m9 y y0 m5 y3 y5 w8 u8
    ·rcases h.vCases with y3|⟨y3,w4,m6,m4,u4,k3⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with y5|y5
      ·exact False.elim (FQ.f6 _k5 1 p9 n6 lm y9 y8 y3 y5)
      ·exact FQ.g17 _k18 4 n3 n7 n4 Q1 Q0 p4 ut lm high.eq y9 m9 y y0 y8 m5 y3 y5
     ·exact False.elim (FQ.f6 _k5 0 p9 n4 high.w2 m1 y3 w4)
    ·exact FQ.g17 _k18 5 n3 n7 p8 n0 Q1 Q0 p4 ut ie lm high.eq y9 m9 y y0 y8 m5
    ·exact FQ.g17 _k18 5 n3 n7 p8 n0 Q1 Q0 p4 ut ie lm high.eq y9 m9 y y0 y8 m5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 y9 with y0|⟨y0,w0,w7⟩|y0
   ·exact FQ.g17 _k18 6 n3 n7 p8 n4 n6 Q2 Q3 Q0 p7 p4 ut av high.eq y9 m9 y y0
   ·exact FQ.g16 _k13 0 p8 n4 n0 Q1 Q3 Q0 p7 p4 ut high.w2 y9 m9 y y0 w0 w7
   ·exact FQ.g17 _k18 7 n3 n7 p8 n0 Q1 Q0 p4 h.pay.floor ut ie lm high.eq high.w2 y9 m9 y y0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k18 8 n3 n7 p8 n4 n0 n6 Q2 Q3 Q0 p7 p4 ut high.eq high.w2 y9 m9 y
theorem cashG64x68pb2b4915753:MixRules62 .psi 64 ⟨354766984,252018483,-350672249,77211979,210593330,-287789309,-61236274,0,12613706,437143365,5852618,8181753,-111007259,100,10637448,0,2598994⟩ 7512087:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p6:=h.pay.floor;have p7:=h.pay.pos;have p8:=h.q.he.1;have p9:=h.q.he.2;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n2:=h.q.hc;have n3:=h.q.hL;have n4:=h.q.hi;have n5:=h.q.hr;have n9:=h.limit;have Q0:=h.cz;have Q1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y6,x4,u1⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩
  ·rcases compatibleZero67x0 (mix) y4 (by decide) with ⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩
   ·exact FQ.g15 _k11 4 n2 n4 Q1 Q0 p7 p4 un ue ezr erz kwz y4 y6 u1 m0
   ·exact FQ.g15 _k11 5 n2 n4 Q1 p7 p4 un ue ezr erz kwz y4 y6 u1 m0 x6
  ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y0,w0⟩|⟨y0,w0,w7⟩
   ·rcases h.fix with y1|⟨y1,y8,m1⟩
    ·rcases h.noGPay with y3|⟨y3,w4⟩|y3
     ·exact FQ.g16 _k13 1 n2 n3 p8 n0 n1 Q1 Q0 p7 ut erz az y4 y6 w0 y1 y3
     ·exact False.elim (FQ.f1 _k0 0 y1 y3)
     ·rcases h.zeros60 with ⟨y5,w8⟩|⟨y5,w8⟩|⟨y5,w8,m3,m2⟩|⟨y5,w8,m3,m2⟩|⟨y5,w8,m3,m2⟩|⟨y5,w8,m3,m2⟩|⟨y5,w8,m3,m2⟩
      ·exact False.elim (FQ.f1 _k0 0 y1 y5)
      ·exact FQ.g16 _k13 2 n2 n3 p9 n4 Q1 Q0 n9 p4 un ez ezr y4 y6 w0 y3 w8
      ·rcases h.zero67plus with w1|w1|w1|w1|⟨w1,x1⟩|w1|w1|w1
       ·exact False.elim (FQ.f1 _k0 0 y1 w1)
       ·exact False.elim (FQ.f3 _k2 0 w8 w1)
       ·exact FQ.g16 _k13 3 n2 n3 n0 n5 Q1 Q0 ut ez erz y4 y6 w0 y1 m3 m2 w1
       ·exact FQ.g16 _k13 4 n2 n3 p8 n0 n5 Q1 Q0 n9 ut ez erz y4 y6 w0 y1 w1
       ·exact FQ.g16 _k13 5 n2 n3 n0 n1 n5 Q1 Q0 n9 re ut erz y4 y6 w0 y1 x1
       ·exact FQ.g16 _k13 6 n2 n3 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 w0 y1 m3 w1
       ·exact FQ.g16 _k13 7 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w1
       ·exact FQ.g16 _k13 8 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w1
      ·rcases h.zero66 with w1|w1|w1|w1
       ·exact False.elim (FQ.f1 _k0 0 y1 w1)
       ·exact False.elim (FQ.f3 _k2 0 w8 w1)
       ·rcases h.zero67plus with w3|w3|w3|w3|⟨w3,x5⟩|w3|w3|w3
        ·exact False.elim (FQ.f1 _k0 0 y1 w3)
        ·exact False.elim (FQ.f3 _k2 0 w8 w3)
        ·exact FQ.g16 _k13 9 n2 n3 n4 n5 Q1 Q0 p4 un ezr erz y4 y6 w0 m2 w1 w3
        ·exact FQ.g16 _k13 10 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w3
        ·exact FQ.g16 _k13 11 n2 n3 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w1 w3 x5
        ·exact FQ.g16 _k13 12 n2 n3 n0 n1 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w1 w3
        ·exact FQ.g16 _k13 7 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w3
        ·exact FQ.g16 _k13 8 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w3
       ·exact FQ.g16 _k13 13 n2 n3 p9 n4 n0 Q1 Q0 p4 un ezr erz y4 y6 w0 m2 w1
      ·exact FQ.g16 _k13 14 n2 n3 n0 n1 n5 Q1 Q0 ut ez erz y4 y6 w0 y1 m3 m2
      ·rcases h.neg hz with w1|⟨w1,x1⟩
       ·rcases h.vCases with w3|⟨w3,x5,k9,p2,p0,p1⟩
        ·rcases h.alignedZero73 y5 w8 with ⟨w6,alignedPay⟩|⟨⟨w6,x7⟩,alignedPay⟩|⟨w6,alignedPay⟩|⟨w6,alignedPay⟩|⟨w6,alignedPay⟩
         ·rcases alignedPay with w9|w9
          ·exact FQ.g16 _k13 15 n2 n3 p8 n0 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w6 w9
          ·exact FQ.g16 _k13 10 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w9
         ·rcases alignedPay with w9|⟨w9,u2⟩
          ·exact FQ.g16 _k13 16 n2 n3 n5 Q1 Q0 re ut erz y4 y6 w0 y1 w3 w6 x7 w9
          ·exact FQ.g16 _k13 17 n2 n3 n5 Q1 Q0 n9 ut ez erz y4 y6 w0 y1 w3 w9 u2
         ·exact FQ.g16 _k13 18 n2 n3 n5 Q1 Q0 ut ez erz hz.hw y4 y6 w0 y1 m2 w3 w6
         ·rcases alignedPay with w9|w9
          ·exact FQ.g16 _k13 19 n2 n3 n5 Q1 Q0 re ut erz y4 y6 w0 y1 m2 w3 w6 w9
          ·exact FQ.g16 _k13 20 n2 n3 n5 Q1 Q0 n9 ut ez erz hz.hw y4 y6 w0 y1 w3 w9
         ·rcases alignedPay with w9|w9
          ·exact FQ.g16 _k13 21 n2 n3 n5 Q1 Q0 re ut erz y4 y6 w0 y1 m2 w3 w6 w9
          ·exact FQ.g16 _k13 22 n2 n3 n5 Q1 Q0 n9 ut ez erz hz.hw y4 y6 w0 y1 w3 w9
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv w3
         exact FQ.g16 _k13 23 n2 n3 n4 Q1 Q0 p4 y6 y0 w0 m2 w1 w3 x5 p1 ve vr
       ·rcases h.zero67 with w3|w3|w3|⟨w3,x5⟩|w3|w3|w3
        ·exact False.elim (FQ.f1 _k0 0 y1 w3)
        ·exact False.elim (FQ.f3 _k2 0 w8 w3)
        ·exact FQ.g16 _k13 24 n2 n3 p8 n4 n5 Q1 Q0 n9 p4 un ezr y4 y6 w0 w1 w3
        ·exact FQ.g16 _k13 25 n2 n3 n4 n0 n5 Q1 Q0 n9 p4 un ezr y4 y6 w0 w1 x5
        ·exact FQ.g16 _k13 26 n2 n3 n4 n5 Q1 Q0 p4 un av ue ezr y4 y6 w0 w1 w3
        ·exact FQ.g16 _k13 27 n2 n3 n4 n0 n5 Q1 Q0 n9 p4 un ezr y4 y6 w0 w1 w3
        ·exact FQ.g16 _k13 28 n2 n3 p8 n5 Q1 Q0 n9 p4 un ue ezr y4 y6 w0 w1 w3
      ·rcases h.alignedZero73 y5 w8 with ⟨w1,alignedPay⟩|⟨⟨w1,x1⟩,alignedPay⟩|⟨w1,alignedPay⟩|⟨w1,alignedPay⟩|⟨w1,alignedPay⟩
       ·rcases alignedPay with w3|w3
        ·exact FQ.g16 _k13 29 n2 n3 p8 n0 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w1 w3
        ·exact FQ.g16 _k13 10 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w3
       ·rcases alignedPay with w3|⟨w3,x5⟩
        ·exact FQ.g16 _k13 30 n2 n3 n5 Q1 Q0 re ut ezr erz y4 y6 w0 y1 m2 x1 w3
        ·exact FQ.g16 _k13 31 n2 n3 n0 n1 n5 Q1 Q0 n9 ut ez erz y4 y6 w0 y1 x5
       ·exact FQ.g16 _k14 0 n2 n3 n0 n1 n5 Q1 Q0 ut erz hz.hw y4 y6 w0 y1 m2 w1
       ·rcases alignedPay with w3|w3
        ·exact FQ.g16 _k14 1 n2 n3 n5 Q1 Q0 re ut ezr erz y4 y6 w0 y1 m2 w1 w3
        ·exact FQ.g16 _k14 2 n2 n3 n0 n1 n5 Q1 Q0 n9 ut erz hz.hw y4 y6 w0 y1 w3
       ·rcases alignedPay with w3|w3
        ·exact FQ.g16 _k14 3 n2 n3 n5 Q1 Q0 re ut ezr erz y4 y6 w0 y1 m2 w1 w3
        ·exact FQ.g16 _k14 4 n2 n3 p8 n0 n5 Q1 Q0 n9 ut ez erz y4 y6 w0 y1 w3
    ·rcases h.cash67 with y3|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k0 1 y1 y3)
     ·rcases splitGap53 h.modT (by decide) (34) with y5|y5
      ·rcases step53 k (15) with w1|w1
       ·exact FQ.g16 _k14 5 n2 n3 p8 n0 n5 Q1 Q0 av ezr erz y4 y6 w0 w4 y5 w1
       ·exact FQ.g16 _k14 6 n2 n3 n0 h.q.ha Q1 Q0 p6 re ue ezr erz y4 y6 w0 w4 w1
      ·exact FQ.g16 _k14 7 n2 n3 n0 n1 n5 h.q.ha Q1 Q0 p6 un ezr erz y4 y6 w0 y5
   ·exact FQ.g16 _k14 8 n2 n3 p8 n0 n1 n5 h.q.ha Q1 p6 rb ezr erz y4 y6 w0 w7
  ·rcases h.fix with y0|⟨y0,w0,w7⟩
   ·obtain ⟨y1,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
    rcases h.zeros60 with ⟨y3,w4⟩|⟨y3,w4⟩|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩
    ·exact False.elim (FQ.f1 _k0 0 y0 y3)
    ·exact FQ.g16 _k14 9 n2 n3 n0 n1 Q1 Q0 n9 ut rb ez ezr y4 y6 y0 y8 w4
    ·exact FQ.g16 _k14 10 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 y8 m4
    ·exact FQ.g16 _k14 11 n2 n3 p9 n0 Q1 Q0 n9 p4 un ez ezr erz y4 y6 y8 m4
    ·exact FQ.g16 _k14 12 n2 n3 n0 n1 n5 Q1 Q0 ut ez erz y4 y6 y0 y8 m6 m4
    ·exact FQ.g16 _k14 13 n2 n3 p9 n4 Q1 Q0 n9 p4 un rb ez ezr y4 y6 y8 m4
    ·exact FQ.g16 _k14 14 n2 n3 p9 n4 Q1 Q0 n9 p4 un ez ezr erz y4 y6 y8 m4
   ·rcases h.cash67 with y1|⟨y1,y8⟩
    ·exact False.elim (FQ.f1 _k0 1 y0 y1)
    ·obtain ⟨y3,w4⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact FQ.g16 _k14 15 n2 n3 p8 n0 n1 n5 Q1 Q0 p6 av ezr erz y4 y6 y8 w4
  ·rcases h.noGPay with y0|⟨y0,w0⟩|y0
   ·exact False.elim (FQ.f8 _k7 4 p8 n0 n1 h.b0 h.so az hz.hw y4 y0)
   ·rcases h.cash67 with y1|⟨y1,y8⟩
    ·exact False.elim (FQ.f1 _k0 1 y0 y1)
    ·obtain ⟨y3,w4⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact FQ.g16 _k14 16 n2 n3 n0 n5 h.q.ha Q1 Q0 p6 ez ezr erz hz.hw y4 y6 y8 w4
   ·obtain ⟨y1,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
    exact FQ.g16 _k14 17 n2 n3 p8 n0 n5 Q1 Q0 p4 av ez ezr erz y4 y6 y0 y8
  ·rcases compatibleZero67x4 (mix) y4 (by decide) with ⟨y0,w0,w7⟩|⟨y0,w0,w7⟩|⟨y0,w0⟩
   ·exact FQ.g15 _k11 6 n2 n3 n4 Q1 Q0 p7 ut uv uk ez kz kwz y4 y6 w7
   ·exact FQ.g15 _k11 7 n2 n3 n4 Q1 p7 ut uv uk ez kz kwz y4 y6 w0 w7
   ·exact FQ.g15 _k11 8 n2 n3 n4 Q1 Q0 p7 ut uv uk ez kz kwz y6 y0 w0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p6:=h.pay.floor;have p7:=h.pay.pos;have p8:=h.q.he.1;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n3:=h.q.hL;have n4:=h.q.hi;have n6:=h.q.ha;have Q0:=h.cz;have Q1:=h.bi;have Q3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6,x4⟩|⟨y4,y6,x4⟩|⟨y4,y6⟩
  ·rcases hf with y0|y0
   ·rcases compatibleFar67x0 (costs53 mix hp) y4 (by decide) with ⟨y1,y8⟩|⟨y1,y8,m1⟩
    ·exact FQ.g17 _k18 9 n3 n4 n1 Q1 Q0 p7 p4 p6 uv av uk cm hg ie y6 y0 y8
    ·exact FQ.g16 _k14 18 n3 n4 Q1 Q3 Q0 p7 um ut uv cm hg ie y6 y0 y1 m1
   ·rcases compatibleFar67x0 (costs53 mix hp) y4 (by decide) with ⟨y1,y8⟩|⟨y1,y8,m1⟩
    ·exact FQ.g17 _k18 10 n3 n4 n0 Q1 Q3 Q0 p7 p4 un av cm hg ie y4 y6 y0 y8
    ·exact FQ.g17 _k18 11 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av cm hg y4 y6 y0 m1
  ·rcases h.far1 hg more y4 with y0|y0
   ·obtain ⟨y1,y8,m1⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
    rcases hf with y3|y3
    ·exact FQ.g16 _k14 19 n3 n4 Q1 Q3 Q0 p7 um ut uv cm hg ie y4 y6 m1 y3
    ·exact FQ.g17 _k18 12 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av cm hg y4 y6 m1 y3
   ·rcases hf with y1|y1
    ·rcases h.bucket hg with y3|⟨y3,w4⟩|⟨y3,w4⟩|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k0 2 y0 y3)
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g16 _k14 20 n3 n4 Q1 Q3 Q0 p7 um ut uv ie y4 y6 y0 y1 w4 m3
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g16 _k14 21 n3 n4 Q1 Q3 Q0 p7 um ut uv ie y4 y6 y1 y3 w4 m3
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g16 _k14 22 n3 n4 Q1 Q3 Q0 p7 um ut uv ie y4 y6 y1 y3 w4 m3
    ·rcases h.bucket hg with y3|⟨y3,w4⟩|⟨y3,w4⟩|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k0 2 y0 y3)
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g17 _k18 13 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av y4 y6 y0 y1 w4 m3
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g17 _k18 14 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av y4 y6 y1 y3 w4 m3
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g17 _k18 15 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av y4 y6 y1 y3 w4 m3
  ·rcases id hp with y0|⟨y0,w0⟩|y0
   ·exact False.elim (FQ.f3 _k2 1 y4 y0)
   ·rcases compatibleFar67x2 (costs53 mix hp) y4 (by decide) with ⟨y1,y8,m1⟩|⟨y1,y8⟩
    ·exact FQ.g16 _k14 23 n4 Q1 Q0 p7 um ut uv cm hg ie ef gr y4 x4 w0 m1
    ·exact False.elim (FQ.f3 _k2 2 y0 y1)
   ·rcases compatibleFar67x2 (costs53 mix hp) y4 (by decide) with ⟨y1,y8,m1⟩|⟨y1,y8⟩
    ·exact False.elim (FQ.f3 _k2 3 y0 y1)
    ·exact FQ.g17 _k18 16 n3 n4 n1 Q1 Q0 p4 p6 uv av cm ie gr her hw x4 y0 y8
  ·obtain ⟨y0,w0⟩:=compatibleFar67x3 (costs53 mix hp) y4 (by decide)
   exact FQ.g17 _k18 17 n3 n4 n1 Q1 Q0 p4 p6 uv av cm ie gr her hw y4 x4 w0
  ·obtain ⟨y0,w0⟩:=compatibleFar67x4 (costs53 mix hp) y4 (by decide)
   exact FQ.g17 _k18 18 n3 n4 n1 Q1 Q0 p4 p6 uv av cm ie gr her hw y4 y6 w0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p7:=h.pay.pos;have p8:=h.q.he.1;have n0:=h.q.hv.1;have n2:=h.q.hc;have n4:=h.q.hi;have n6:=h.q.ha;have Q0:=h.cz;have Q1:=h.bi;have Q3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with y9|y9
  ·specialize eqn2 y9
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn y9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4⟩:=eqn2
      exact FQ.g18 _k23 5 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg hs hL wax1 y0 y3 w4
     ·obtain ⟨y3,w4⟩:=eqn2
      exact FQ.g17 _k18 19 n2 n4 Q1 Q3 Q0 p7 um ut uv hg ie hs hL wax0 wax1 y1 w4
    ·rcases nearDiv53 nuq2 with y1|⟨y1,y8⟩
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8⟩:=eqn2
       exact FQ.g17 _k18 20 n2 n4 Q1 Q3 Q0 p7 um ut uv hg ie hs hL wax1 y0 y5 w8
      ·obtain ⟨y5,w8⟩:=eqn2
       exact FQ.g17 _k18 20 n2 n4 Q1 Q3 Q0 p7 um ut uv hg ie hs hL wax1 y0 y5 w8
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8⟩:=eqn2
       exact False.elim (FQ.f2 _k1 0 hg y8 y5)
      ·obtain ⟨y5,w8⟩:=eqn2
       exact False.elim (FQ.f2 _k1 0 hg y8 y5)
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4,m6,m4⟩:=eqn2
      exact FQ.g18 _k23 6 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg hs wax1 wax3 y0 y3 m4
     ·obtain ⟨y3,w4,m6,m4⟩:=eqn2
      exact FQ.g17 _k18 21 n2 n4 Q1 Q3 Q0 p7 um ut uv hg ie hs wax0 wax1 wax3 y1 m4
    ·rcases nearDiv53 nuq2 with y1|⟨y1,y8⟩
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact FQ.g17 _k18 22 n2 n4 Q1 Q3 Q0 p7 um ut uv hg ie hs wax1 wax3 y0 y5 m2
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact FQ.g17 _k18 22 n2 n4 Q1 Q3 Q0 p7 um ut uv hg ie hs wax1 wax3 y0 y5 m2
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact False.elim (FQ.f2 _k1 1 hg y8 y5)
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact False.elim (FQ.f2 _k1 1 hg y8 y5)
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4,m6,m4⟩:=eqn2
      exact FQ.g18 _k23 7 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg hs wax1 wax3 y0 y3 m4
     ·obtain ⟨y3,w4,m6,m4⟩:=eqn2
      exact FQ.g18 _k23 7 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg hs wax1 wax3 y0 y3 m4
    ·rcases nearDiv53 nuq2 with y1|⟨y1,y8⟩
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact FQ.g18 _k23 8 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg hs wax0 wax1 wax3 y3 m2
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact FQ.g17 _k18 23 n2 n4 Q1 Q3 Q0 p7 um ut uv ie hs y9 wax1 wax3 y0 y1 m2
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact False.elim (FQ.f2 _k1 2 hg y8 y5)
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact False.elim (FQ.f2 _k1 2 hg y8 y5)
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4,m6⟩:=eqn2
      exact FQ.g18 _k23 9 n2 p8 n4 n6 Q1 Q3 Q0 p7 p4 av ue ie hs lmu2 y9 wax2 y0 m6
     ·obtain ⟨y3,w4,m6⟩:=eqn2
      exact FQ.g18 _k23 9 n2 p8 n4 n6 Q1 Q3 Q0 p7 p4 av ue ie hs lmu2 y9 wax2 y0 m6
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4,m6⟩:=eqn2
      exact FQ.g18 _k23 9 n2 p8 n4 n6 Q1 Q3 Q0 p7 p4 av ue ie hs lmu y9 wax2 y1 m6
     ·obtain ⟨y3,w4,m6⟩:=eqn2
      exact FQ.g16 _k14 24 n2 p8 n4 h.q.hr Q1 Q3 Q0 p7 p4 ue ie hs y9 wax0 wax2 m6
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y0|y0
   ·rcases nu with y1|y1
    ·exact FQ.g19 _k24 0 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av cm hk hL lmu2 y9 y2 y y0 y1
    ·exact FQ.g19 _k24 1 p8 n4 n6 Q1 Q3 Q0 p7 p4 av uk ur cm hs lmu2 y9 y2 y y0 y1
   ·rcases nearDiv53 nuq2 with y1|⟨y1,y8⟩
    ·rcases nu with y3|y3
     ·exact FQ.g19 _k24 2 p8 n4 n6 Q1 Q3 Q0 p7 p4 un av cm hs lmu y9 y2 y y0 y1 y3
     ·exact FQ.g18 _k23 10 p8 Q1 Q3 Q0 p7 um ut uv cm ie hs lmu2 y9 y2 y y0 y1 y3
    ·rcases nu with y3|y3
     ·exact FQ.g19 _k24 3 p8 n4 n6 Q1 Q3 Q0 p7 p4 av ue cm ie hk lmu y9 y2 y y0 y3
     ·exact FQ.g18 _k23 11 p8 n4 h.q.hr Q1 Q3 Q0 p7 p4 ue cm ie hs y9 y2 y y0 y1 y3
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p6:=h.pay.floor;have p7:=h.pay.pos;have p8:=h.q.he.1;have p9:=h.q.he.2;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n2:=h.q.hc;have n3:=h.q.hL;have n4:=h.q.hi;have n6:=h.q.ha;have Q0:=h.cz;have Q1:=h.bi;have Q2:=h.b0;have Q3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y9|⟨y9,m9⟩|⟨y9,m9⟩|⟨y9,m9⟩
  ·have extra:=mainY y9
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one y9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 0 n0 n1 n6 Q2 Q3 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k7 1 n0 n1 n6 Q2 Q3 hg hw high.eq wax0)
   ·obtain ⟨y0,w0,w7⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact FQ.g17 _k18 24 n2 n0 n6 Q2 Q3 Q0 p7 p4 av hg ie hw high.eq wax0 wax1 wax2 w7
   ·obtain ⟨y0,w0⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (57) with y1|y1
    ·exact FQ.g17 _k18 25 n2 n3 n0 n6 Q2 Q3 Q0 p7 p4 av hg ie high.eq wax0 wax1 w0 y1
    ·rcases h.uCases with y3|⟨y3,w4,m6,m4,u4⟩
     ·rcases h.vCases with y5|⟨y5,w8,m3,m2,u7,u8⟩
      ·rcases step53 k (35) with w1|w1
       ·exact FQ.g16 _k14 25 n2 n3 n0 Q2 Q3 Q0 p7 p4 ie y9 wax0 wax1 w0 y1 y3 w1
       ·exact FQ.g16 _k14 26 n2 n3 p8 n4 Q1 Q0 p7 p4 y9 wax0 wax1 w0 y1 y3 y5 w1
      ·exact FQ.g17 _k18 26 n2 n3 n4 Q1 Q3 Q0 p7 p4 hg ie high.eq wax0 wax1 w0 y3 y5 w8
     ·exact FQ.g17 _k18 27 n2 n3 p8 n4 Q1 Q3 Q0 p7 um uv hg high.eq wax0 wax1 w0 w4 m6
   ·obtain ⟨y0,w0,w7,m0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g17 _k18 28 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg high.eq wax0 wax1 wax3 m0
   ·obtain ⟨y0,w0,w7⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with y1|y1
    ·rcases step53 r (44) with y3|y3
     ·exact False.elim (FQ.f8 _k7 2 n0 n1 n6 Q2 Q3 hg high.eq wax0 y3)
     ·rcases h.uCases with y5|⟨y5,w8,m3,m2,u7⟩
      ·exact FQ.g18 _k23 12 n2 n3 n4 Q2 Q0 p7 p4 yn ya hg la high.eq wax0 wax2 w7 y1 y3 y5
      ·exact False.elim (FQ.f9 _k8 2 p9 n0 n1 Q2 Q3 hg high.eq wax0 y1 m3)
    ·rcases h.uCases with y3|⟨y3,w4,m6,m4,u4⟩
     ·exact FQ.g16 _k14 27 n2 n3 p8 n4 Q1 Q3 Q0 p7 p4 ie y9 wax0 wax2 w7 y1 y3
     ·rcases step53 r (46) with y5|y5
      ·exact False.elim (FQ.f9 _k8 3 n0 Q2 Q3 hg ie high.eq wax0 y1 m6 y5)
      ·exact FQ.g16 _k14 28 n2 n3 p8 n4 Q1 Q3 Q0 p7 uv y9 wax0 wax2 w7 y3 w4 y5
   ·obtain ⟨y0,w0,w7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨y1,y8⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5,x9⟩|⟨y1,y8,m1,m5,x9⟩
    ·rcases h.cash67 with y3|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k0 1 y1 y3)
     ·rcases splitGap53 h.q.hp (by decide) (21) with y5|y5
      ·rcases splitGap53 h.modT (by decide) (23) with w1|w1
       ·rcases step53 r (42) with w3|w3
        ·exact False.elim (FQ.f6 _k5 2 n0 n1 n6 hg ie lm w3)
        ·rcases h.vCases with w6|⟨w6,x7,u9,k4,u3,k8⟩
         ·rcases h.uCases with w9|⟨w9,u2,u5,k6,k2⟩
          ·rcases step53 a (0) with m7|m7
           ·exact FQ.g17 _k18 29 n2 n4 Q1 Q0 high.eq y9 wax1 wax2 y0 w7 w4 y5 w1 w3 w6 w9 m7
           ·exact FQ.g17 _k18 30 n2 Q1 Q0 lm high.eq y9 wax0 wax1 wax2 w7 w4 y5 w1 w3 w6 w9 m7
          ·exact False.elim (FQ.f6 _k5 3 p9 n0 n1 hg lm y5 u5)
         ·exact False.elim (FQ.f1 _k0 1 y1 u3)
       ·rcases step53 w (85) with w3|w3
        ·exact FQ.g17 _k18 31 n2 n4 n6 Q1 Q0 p6 un av hg high.eq wax0 wax1 wax2 w7 y5 w1 w3
        ·rcases h.vCases with w6|⟨w6,x7,u9,k4,u3,k8⟩
         ·rcases h.uCases with w9|⟨w9,u2,u5,k6,k2⟩
          ·rcases splitGap53 h.modT (by decide) (24) with m7|m7
           ·rcases step53 p (26) with x2|x2
            ·exact False.elim (FQ.f11 _k10 0 n0 un ie lm high.eq y9 wax0 w4 y5 w3 m7 x2)
            ·rcases step53 k (52) with m8|m8
             ·exact False.elim (FQ.f8 _k7 5 n0 n1 ie lm high.eq y9 wax0 m8)
             ·rcases step53 b (0) with x0|x0
              ·exact FQ.g17 _k19 0 n2 p9 Q0 lm high.eq y9 wax1 wax2 w7 w4 y5 w3 w6 w9 m7 m8 x0
              ·exact FQ.g17 _k19 1 n2 Q1 Q0 ie high.eq y9 wax1 wax2 y0 w7 w4 w3 w6 w9 m7 m8 x0
           ·rcases step53 p (14) with x2|x2
            ·rcases step53 a (0) with m8|m8
             ·exact False.elim (FQ.f7 _k6 2 n0 n1 ie lm high.eq y9 w3 m8)
             ·rcases step53 k (52) with x0|x0
              ·exact False.elim (FQ.f8 _k7 5 n0 n1 ie lm high.eq y9 wax0 x0)
              ·exact False.elim (FQ.f9 _k8 4 p9 n0 n1 p6 high.eq y9 wax0 y5 x2 x0)
            ·rcases step53 a (0) with m8|m8
             ·exact False.elim (FQ.f7 _k6 2 n0 n1 ie lm high.eq y9 w3 m8)
             ·rcases step53 p (18) with x0|x0
              ·rcases step53 k (52) with x3|x3
               ·exact False.elim (FQ.f8 _k7 5 n0 n1 ie lm high.eq y9 wax0 x3)
               ·exact FQ.g17 _k19 2 n2 Q1 Q0 p6 hg high.eq wax0 wax1 wax2 w7 w4 y5 w6 w9 m8 x0 x3
              ·rcases step53 k (52) with x3|x3
               ·exact False.elim (FQ.f8 _k7 5 n0 n1 ie lm high.eq y9 wax0 x3)
               ·rcases step53 p (27) with k5|k5
                ·rcases step53 b (0) with k7|k7
                 ·exact FQ.g17 _k19 3 n2 Q0 p6 hg high.eq wax0 wax1 wax2 w7 y5 w6 w9 m7 m8 x3 k5 k7
                 ·exact FQ.g17 _k19 4 n2 Q1 Q0 ie y9 wax1 wax2 y0 w7 w4 w3 w6 w9 m8 x0 x3 k7
                ·rcases step53 b (0) with k7|k7
                 ·exact FQ.g17 _k19 5 n2 Q0 lm high.eq y9 wax1 wax2 w7 y5 w3 w6 w9 m7 m8 x3 k5 k7
                 ·exact FQ.g17 _k19 6 n2 Q1 Q0 ie y9 wax1 wax2 y0 w7 w4 w3 w6 w9 m8 x3 k5 k7
          ·exact False.elim (FQ.f6 _k5 3 p9 n0 n1 hg lm y5 u5)
         ·exact False.elim (FQ.f2 _k1 3 un w1 u3)
      ·rcases h.uCases with w1|⟨w1,x1,x8,u0,u6⟩
       ·rcases step53 p (48) with w3|w3
        ·rcases step53 T (84) with w6|w6
         ·rcases step53 k (53) with w9|w9
          ·exact False.elim (FQ.f11 _k10 1 n0 un ie lm high.eq high.w5 y9 wax0 w4 w3 w6 w9)
          ·exact FQ.g17 _k19 7 n2 Q1 Q0 p6 ie high.eq high.w5 y9 wax0 wax1 wax2 w7 w4 w1 w3 w6 w9
         ·rcases step53 k (53) with w9|w9
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m7|m7
           ·exact False.elim (FQ.f9 _k8 5 n0 ay ie lm high.eq y9 wax0 y5 w9 m7)
           ·rcases splitGap53 h.modT (by decide) (22) with x2|x2
            ·exact FQ.g18 _k23 13 n2 n0 Q1 Q0 ya ie high.eq high.w5 y9 wax0 wax1 wax2 w7 w4 w1 w9 m7 x2
            ·exact FQ.g18 _k23 14 n2 Q1 Q0 p6 ya ie high.eq high.w5 y9 wax0 wax1 wax2 w7 y5 w1 w9 m7 x2
          ·exact FQ.g17 _k19 8 n2 p9 Q1 Q0 p6 ie high.eq y9 wax0 wax1 wax2 w7 w4 y5 w1 w3 w9
        ·rcases step53 k (53) with w6|w6
         ·exact FQ.g17 _k19 9 n2 n0 Q1 Q0 ie high.eq high.w5 y9 wax0 wax1 wax2 w7 w4 y5 w1 w3 w6
         ·rcases h.vCases with w9|⟨w9,u2,u5,k6,k2,p3⟩
          ·exact FQ.g17 _k19 10 n2 p8 n4 Q1 Q0 p6 high.eq y9 wax0 wax1 wax2 w7 w4 y5 w1 w6 w9
          ·exact False.elim (FQ.f1 _k0 1 y1 k2)
       ·rcases step53 k (53) with w3|w3
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with w6|w6
         ·exact False.elim (FQ.f9 _k8 5 n0 ay ie lm high.eq y9 wax0 y5 w3 w6)
         ·rcases step53 r (44) with w9|w9
          ·exact False.elim (FQ.f7 _k6 3 n0 ya hg ie lm y5 w6 w9)
          ·rcases step53 e (0) with m7|m7
           ·exact False.elim (FQ.f7 _k6 4 n0 ie high.w5 y9 wax0 w3 w9 m7)
           ·exact FQ.g17 _k19 11 n2 Q1 Q0 p6 uv ie high.eq high.w5 y9 wax0 wax1 wax2 w7 w4 w1 w9 m7
        ·rcases step53 r (44) with w6|w6
         ·exact False.elim (FQ.f5 _k4 0 hg high.eq wax0 x8 w3 w6)
         ·exact FQ.g17 _k19 12 n2 p8 n4 Q1 Q0 p6 uv high.eq y9 wax0 wax1 wax2 w7 w4 w1 w3 w6
    ·rcases splitGap53 h.q.hp (by decide) (21) with y3|y3
     ·rcases step53 r (42) with y5|y5
      ·exact False.elim (FQ.f7 _k6 0 n0 n1 n6 hg lm high.eq y8 y5)
      ·rcases h.vCases with w1|⟨w1,x1,x8,u0,u6,k0⟩
       ·rcases step53 p (158) with w3|w3
        ·exact False.elim (FQ.f9 _k8 6 p9 n0 n1 high.eq y9 wax0 y8 m5 y3 w3)
        ·rcases step53 k (53) with w6|w6
         ·exact FQ.g17 _k19 13 n2 Q1 Q0 ut high.eq y9 wax0 wax1 wax2 w7 y1 m1 y3 y5 w1 w3 w6
         ·exact FQ.g17 _k19 14 n2 n4 n6 Q1 Q0 ut y9 wax1 wax2 y0 w7 y1 m5 y3 y5 w1 w6
       ·exact False.elim (FQ.f7 _k6 1 p9 n1 hg high.eq high.w2 y3 w1 x1)
     ·exact FQ.g17 _k19 15 n2 n4 Q1 Q0 ut ie high.eq y9 wax0 wax1 wax2 w7 y1 y8 m1 m5 y3
    ·rcases h.vCases with y3|⟨y3,w4,m6,m4,u4,k3⟩
     ·rcases step53 b (0) with y5|y5
      ·rcases step53 k (53) with w1|w1
       ·exact False.elim (FQ.f8 _k7 3 p9 lm high.eq y9 wax0 y8 y3 w1)
       ·exact FQ.g17 _k19 16 n2 n4 n6 Q0 ut high.eq y9 wax0 wax1 wax2 w7 y1 m1 m5 y3 y5 w1
      ·exact False.elim (FQ.f4 _k3 0 p9 Q1 y8 y3 y5)
     ·exact False.elim (FQ.f6 _k5 0 p9 n4 high.w2 m1 y3 w4)
    ·exact FQ.g17 _k19 17 n2 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 wax1 wax2 w7 y1 y8 m5
    ·exact FQ.g17 _k19 17 n2 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 wax1 wax2 w7 y1 y8 m5
   ·rcases se y9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y0,w0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩|⟨y0,w0,w7,m0,x6⟩
     ·rcases h.cash67 with y1|⟨y1,y8⟩
      ·exact False.elim (FQ.f1 _k0 1 y0 y1)
      ·obtain ⟨y3,w4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       rcases splitGap53 h.q.hp (by decide) (21) with y5|y5
       ·rcases splitGap53 h.modT (by decide) (55) with w1|w1
        ·exact FQ.g17 _k19 18 n2 n3 n6 Q1 Q0 av ie lm high.eq high.w2 y9 wax0 y7 y8 w4 y5 w1
        ·exact FQ.g17 _k19 19 n2 n3 n6 Q1 Q0 p6 av ie lm high.eq high.w2 y9 wax0 y7 w4 y5 w1
       ·rcases h.uCases with w1|⟨w1,x1,x8,u0,u6⟩
        ·exact FQ.g17 _k19 20 n2 n3 p8 n4 Q1 Q0 p6 ie lm high.eq y9 wax0 y7 y8 w4 y5 w1
        ·rcases step53 k (69) with w3|w3
         ·exact FQ.g17 _k19 21 n2 n3 n0 Q1 Q0 p6 um ie high.eq high.w5 y9 wax0 y7 y8 w4 y5 w3
         ·exact FQ.g17 _k19 22 n2 n3 p8 n4 Q1 Q0 p6 uv high.eq y9 eq7 y7 y8 w4 w1 x8 w3
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k19 23 n2 n3 p8 n0 Q1 Q0 ut ie high.eq high.w2 y9 wax0 y7 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k19 24 n2 n3 n4 Q1 Q0 ut ie lm high.w2 high.w5 y9 wax0 y7 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k19 25 n2 n3 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 y7 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k19 25 n2 n3 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 y7 y0 w0 m0 y8
    ·rcases h.mains60 high with ⟨y0,w0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩|⟨y0,w0,w7,m0,x6⟩
     ·rcases h.cash67 with y1|⟨y1,y8⟩
      ·exact False.elim (FQ.f1 _k0 1 y0 y1)
      ·obtain ⟨y3,w4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k19 26 n2 n3 p8 n4 Q1 Q0 p6 av ie lm high.eq high.w2 y9 wax1 ge8 y8 w4
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k19 27 n2 n3 p8 n0 Q1 Q0 ut ie high.eq high.w2 y9 wax1 ge8 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k19 28 n2 n3 n4 Q1 Q0 ut ie lm high.w2 high.w5 y9 wax1 ge8 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k19 29 n2 n3 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax1 ge8 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k19 29 n2 n3 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax1 ge8 y0 w0 m0 y8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 y9 with y0|⟨y0,w0⟩|y0
   ·exact FQ.g17 _k19 30 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av high.eq y9 m9 y y2 y0
   ·exact FQ.g17 _k19 31 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av high.eq y9 m9 y y2 y0 w0
   ·rcases h.mains60 high with ⟨y1,y8⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5,x9⟩|⟨y1,y8,m1,m5,x9⟩
    ·rcases h.cash67 with y3|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k0 1 y1 y3)
     ·exact FQ.g17 _k20 0 n3 p8 n4 Q1 Q0 p6 av ie lm high.eq high.w2 y9 m9 y y2 y0 w4
    ·exact FQ.g17 _k20 1 n3 p8 n0 Q1 Q0 ut ie high.eq high.w2 y9 m9 y y2 y0 y1 y8 m5
    ·exact FQ.g17 _k20 2 n3 n4 Q1 Q0 ut ie lm high.w2 high.w5 y9 m9 y y2 y0 y1 y8 m5
    ·exact FQ.g17 _k20 3 n3 p8 n0 Q1 Q0 ut ie lm high.eq y9 m9 y y2 y0 y1 y8 m5
    ·exact FQ.g17 _k20 3 n3 p8 n0 Q1 Q0 ut ie lm high.eq y9 m9 y y2 y0 y1 y8 m5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 y9 with y0|⟨y0,w0,w7⟩|y0
   ·exact FQ.g17 _k20 4 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av high.eq y9 m9 y y2 y0
   ·exact FQ.g17 _k20 5 p8 n4 n6 Q1 Q3 Q0 p7 p4 av lm high.eq high.w2 y9 m9 y y2 w0
   ·exact FQ.g17 _k20 6 n3 p8 Q1 Q0 p4 p6 un av ie lm high.eq high.w2 y9 m9 y y2 y0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k20 7 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av cm high.eq high.w2 m9 y y2
theorem cashG64x68p998037d103:MixRules62 .aux 64 ⟨330168777,260222239,-358433305,97791434,196400381,193252401,-3139980,0,88171513,5000,5968736,8419306,-175756607,45640935,10229961,0,2304520⟩ 7606806:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p6:=h.pay.floor;have p7:=h.pay.pos;have p8:=h.q.he.1;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n2:=h.q.hc;have n3:=h.q.hL;have n4:=h.q.hi;have n5:=h.q.hr;have n9:=h.limit;have Q0:=h.cz;have Q1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y6,x4,u1⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩
  ·rcases compatibleZero67x0 (mix) y4 (by decide) with ⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩
   ·exact FQ.g15 _k11 9 n2 p8 n4 Q1 Q0 p7 p4 un ue ezr erz kz y6 u1 m0
   ·exact FQ.g15 _k11 10 n2 p8 n4 Q1 p7 p4 un ue ezr erz kz y6 u1 m0 x6
  ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y0,w0⟩|⟨y0,w0,w7⟩
   ·rcases h.fix with y1|⟨y1,y8,m1⟩
    ·rcases h.noGPay with y3|⟨y3,w4⟩|y3
     ·exact FQ.g16 _k14 29 n2 n3 p8 n0 n1 Q1 Q0 p7 ut erz az y4 y6 w0 y1 y3
     ·exact False.elim (FQ.f1 _k0 0 y1 y3)
     ·rcases h.zeros60 with ⟨y5,w8⟩|⟨y5,w8⟩|⟨y5,w8,m3,m2⟩|⟨y5,w8,m3,m2⟩|⟨y5,w8,m3,m2⟩|⟨y5,w8,m3,m2⟩|⟨y5,w8,m3,m2⟩
      ·exact False.elim (FQ.f1 _k0 0 y1 y5)
      ·exact FQ.g16 _k14 30 n2 n3 p8 n1 n5 Q1 Q0 n9 p4 un ezr y4 y6 w0 y3 w8
      ·rcases h.zero67plus with w1|w1|w1|w1|⟨w1,x1⟩|w1|w1|w1
       ·exact False.elim (FQ.f1 _k0 0 y1 w1)
       ·exact False.elim (FQ.f3 _k2 0 w8 w1)
       ·exact FQ.g16 _k14 31 n2 n3 p8 n0 n5 Q1 Q0 ut erz y4 y6 w0 y1 m3 m2 w1
       ·exact FQ.g16 _k15 0 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w1
       ·exact FQ.g16 _k15 1 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 x1
       ·exact FQ.g16 _k15 2 n2 n3 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 w0 y1 m3 w1
       ·exact FQ.g16 _k15 3 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w1
       ·exact FQ.g16 _k15 4 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w1
      ·rcases h.alignedZero73 y5 w8 with ⟨w1,alignedPay⟩|⟨⟨w1,x1⟩,alignedPay⟩|⟨w1,alignedPay⟩|⟨w1,alignedPay⟩|⟨w1,alignedPay⟩
       ·rcases alignedPay with w3|w3
        ·exact FQ.g16 _k15 5 n2 n3 p8 n0 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w1 w3
        ·exact FQ.g16 _k15 0 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w3
       ·rcases alignedPay with w3|⟨w3,x5⟩
        ·exact FQ.g16 _k15 6 n2 n3 p8 n5 Q1 Q0 ut ezr erz y4 y6 w0 y1 m2 x1 w3
        ·exact FQ.g16 _k15 1 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 x5
       ·exact FQ.g16 _k15 7 n2 n3 p8 n1 n5 Q1 Q0 ut ezr erz y4 y6 w0 y1 m2 w1
       ·rcases alignedPay with w3|w3
        ·exact FQ.g16 _k15 8 n2 n3 p8 n5 Q1 Q0 ut ezr erz y4 y6 w0 y1 m2 w1 w3
        ·exact FQ.g16 _k15 3 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w3
       ·rcases alignedPay with w3|w3
        ·exact FQ.g16 _k15 9 n2 n3 p8 n5 Q1 Q0 ut ezr erz y4 y6 w0 y1 m2 w1 w3
        ·exact FQ.g16 _k15 10 n2 n3 p8 n1 Q1 Q0 n9 p4 un ezr erz hz.hw y4 y6 w0 w3
      ·exact FQ.g16 _k15 11 n2 n3 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 w0 y1 m3 m2
      ·rcases h.vCases with w1|⟨w1,x1,x8,u0,u6,k0⟩
       ·rcases h.neg hz with w3|⟨w3,x5⟩
        ·rcases h.alignedZero73 y5 w8 with ⟨w6,alignedPay⟩|⟨⟨w6,x7⟩,alignedPay⟩|⟨w6,alignedPay⟩|⟨w6,alignedPay⟩|⟨w6,alignedPay⟩
         ·rcases alignedPay with w9|w9
          ·exact FQ.g16 _k15 12 n2 n3 p8 n0 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w6 w9
          ·exact FQ.g16 _k15 0 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w9
         ·rcases alignedPay with w9|⟨w9,u2⟩
          ·exact FQ.g16 _k15 13 n2 n3 p8 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w1 x7 w9
          ·exact FQ.g16 _k15 1 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 u2
         ·exact FQ.g16 _k15 14 n2 n3 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w6
         ·rcases alignedPay with w9|w9
          ·exact FQ.g16 _k15 15 n2 n3 p8 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w1 w6 w9
          ·exact FQ.g16 _k15 3 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w9
         ·rcases alignedPay with w9|w9
          ·exact FQ.g16 _k15 16 n2 n3 p8 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w1 w6 w9
          ·exact FQ.g16 _k15 4 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w9
        ·rcases h.zero67 with w6|w6|w6|⟨w6,x7⟩|w6|w6|w6
         ·exact False.elim (FQ.f1 _k0 0 y1 w6)
         ·exact False.elim (FQ.f3 _k2 0 w8 w6)
         ·exact FQ.g16 _k15 17 n2 n3 p8 n4 n5 Q1 Q0 n9 ut y4 y6 w0 y1 w1 w3 w6
         ·exact FQ.g16 _k15 18 n2 n3 p8 n4 n5 Q1 Q0 n9 ut y4 y6 w0 y1 w1 w3 x7
         ·exact FQ.g16 _k15 19 n2 n3 p8 n4 n5 h.q.ha Q1 Q0 ut y4 y6 w0 y1 w1 w3 w6
         ·exact FQ.g16 _k15 20 n2 n3 p8 n4 n5 Q1 Q0 n9 ut y4 y6 w0 y1 w1 w3 w6
         ·exact FQ.g16 _k15 21 n2 n3 p8 n4 n5 Q1 Q0 n9 ut y4 y6 w0 y1 w1 w3 w6
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv w1
        exact FQ.g16 _k15 22 n2 n3 p8 n4 Q1 Q0 p4 y4 y6 w0 y3 m2 w1 x1 k0 vr
      ·rcases h.vCases with w1|⟨w1,x1,x8,u0,u6,k0⟩
       ·rcases h.alignedZero73 y5 w8 with ⟨w3,alignedPay⟩|⟨⟨w3,x5⟩,alignedPay⟩|⟨w3,alignedPay⟩|⟨w3,alignedPay⟩|⟨w3,alignedPay⟩
        ·rcases alignedPay with w6|w6
         ·exact FQ.g16 _k15 23 n2 n3 p8 n0 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w3 w6
         ·exact FQ.g16 _k15 0 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w6
        ·rcases alignedPay with w6|⟨w6,x7⟩
         ·exact FQ.g16 _k15 24 n2 n3 p8 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w1 x5 w6
         ·exact FQ.g16 _k15 1 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 x7
        ·exact FQ.g16 _k15 25 n2 n3 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w3
        ·rcases alignedPay with w6|w6
         ·exact FQ.g16 _k15 26 n2 n3 p8 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w1 w3 w6
         ·exact FQ.g16 _k15 3 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w6
        ·rcases alignedPay with w6|w6
         ·exact FQ.g16 _k15 27 n2 n3 p8 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w1 w3 w6
         ·exact FQ.g16 _k15 4 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w6
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv w1
        exact FQ.g16 _k15 28 n2 n3 p8 n4 Q1 Q0 p4 y4 y6 w0 y3 m2 w1 x1 k0 vr
    ·rcases h.cash67 with y3|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k0 1 y1 y3)
     ·rcases splitGap53 h.modT (by decide) (34) with y5|y5
      ·rcases step53 k (15) with w1|w1
       ·exact FQ.g16 _k15 29 n2 n3 p8 n0 h.q.ha Q1 Q0 ezr erz az y4 y6 w0 w4 y5 w1
       ·exact FQ.g16 _k15 30 n2 n3 p8 n4 n5 h.q.ha Q1 Q0 p6 ezr erz y6 w0 y8 w4 w1
      ·exact FQ.g16 _k15 31 n2 n3 p8 n0 n1 n5 Q1 Q0 p6 ezr erz az y4 y6 w0 y5
   ·exact FQ.g16 _k16 0 n2 n3 p8 n0 n1 n5 Q1 p6 av rb ezr erz y4 y6 w0 w7
  ·rcases h.fix with y0|⟨y0,w0,w7⟩
   ·obtain ⟨y1,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
    exact FQ.g15 _k11 11 n2 n3 p8 n0 n1 n5 Q1 Q0 ut rb erz y4 y6 y0 y8
   ·rcases h.cash67 with y1|⟨y1,y8⟩
    ·exact False.elim (FQ.f1 _k0 1 y0 y1)
    ·obtain ⟨y3,w4⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact FQ.g16 _k16 1 n2 n3 p8 n0 n1 n5 h.q.ha Q1 Q0 p6 ezr erz y4 y6 y8 w4
  ·rcases h.noGPay with y0|⟨y0,w0⟩|y0
   ·exact False.elim (FQ.f8 _k7 4 p8 n0 n1 h.b0 h.so az hz.hw y4 y0)
   ·rcases h.cash67 with y1|⟨y1,y8⟩
    ·exact False.elim (FQ.f1 _k0 1 y0 y1)
    ·obtain ⟨y3,w4⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact FQ.g16 _k16 2 n2 n3 p8 n0 n1 n5 Q1 Q0 p6 ezr erz az y4 y6 y8 w4
   ·obtain ⟨y1,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
    exact FQ.g16 _k16 3 n2 n3 p8 n0 n1 n5 Q1 Q0 p4 av ezr erz y4 y6 y0 y8
  ·rcases compatibleZero67x4 (mix) y4 (by decide) with ⟨y0,w0,w7⟩|⟨y0,w0,w7⟩|⟨y0,w0⟩
   ·rcases h.vCases with y1|⟨y1,y8,m1,m5,x9,k1⟩
    ·rcases h.cash67 with y3|⟨y3,w4⟩
     ·exact FQ.g15 _k11 12 n2 n3 p8 n1 Q1 h.so Q0 p7 ut kwz y4 y6 w7 y1 y3
     ·exact FQ.g16 _k16 4 n2 n3 p8 n1 Q1 Q0 p7 av uk kwz y4 y6 w7 y1 y3 w4
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y1
     rcases h.neg hz with y3|⟨y3,w4⟩
     ·exact FQ.g15 _k11 13 n2 n3 p8 n4 Q1 Q0 p7 p4 y4 y6 w7 y1 m5 k1 y3
     ·exact FQ.g15 _k11 14 n2 n3 p8 n4 Q1 Q0 p7 p4 kz y4 y6 w7 y1 k1 w4
   ·exact FQ.g15 _k11 15 n2 n3 p8 n1 Q1 p7 ut uv uk kz kwz y4 y6 w0 w7
   ·exact FQ.g15 _k11 16 n2 n3 p8 n1 Q1 Q0 p7 ut uv uk kz kwz y6 y0 w0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p6:=h.pay.floor;have p7:=h.pay.pos;have p8:=h.q.he.1;have n0:=h.q.hv.1;have n3:=h.q.hL;have n4:=h.q.hi;have n6:=h.q.ha;have Q0:=h.cz;have Q1:=h.bi;have Q2:=h.b0;have Q3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6,x4⟩|⟨y4,y6,x4⟩|⟨y4,y6⟩
  ·rcases hf with y0|y0
   ·rcases compatibleFar67x0 (costs53 mix hp) y4 (by decide) with ⟨y1,y8⟩|⟨y1,y8,m1⟩
    ·exact FQ.g17 _k20 8 n3 h.q.he.2 n4 Q1 Q0 p4 p6 uv av uk cm hg ie lf y6 y0 y8
    ·exact FQ.g16 _k16 5 n3 n4 Q1 Q3 Q0 p7 um ut uv cm hg ie y6 y0 y1 m1
   ·rcases compatibleFar67x0 (costs53 mix hp) y4 (by decide) with ⟨y1,y8⟩|⟨y1,y8,m1⟩
    ·exact FQ.g17 _k20 9 n3 p8 n4 n0 n6 Q2 Q3 Q0 p7 p4 av cm hg y4 y6 y0 y8
    ·exact FQ.g17 _k20 10 n3 p8 n4 n0 n6 Q2 Q3 Q0 p7 p4 av cm hg y4 y6 y0 m1
  ·rcases h.far1 hg more y4 with y0|y0
   ·obtain ⟨y1,y8,m1⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
    rcases hf with y3|y3
    ·exact FQ.g16 _k16 6 n3 n4 Q1 Q3 Q0 p7 um ut uv cm hg ie y4 y6 m1 y3
    ·rcases step53 r (70) with y5|y5
     ·exact FQ.g17 _k20 11 n3 n0 Q2 Q3 Q0 p7 p4 un av cm hg ie y4 y6 m1 y3 y5
     ·rcases h.uCases with w1|⟨w1,x1,x8,u0,u6⟩
      ·rcases h.bucket hg with w3|⟨w3,x5⟩|⟨w3,x5⟩|⟨w3,x5⟩
       ·rcases h.vCases with w6|⟨w6,x7,u9,k4,u3,k8⟩
        ·exact FQ.g16 _k16 7 h.q.hc n3 p8 n4 Q1 Q3 Q0 p7 p4 y4 y6 m1 y5 w1 w3 w6
        ·exact FQ.g17 _k20 12 h.q.hc n3 n4 Q2 Q3 Q0 p7 p4 hg ie y4 y6 m1 y3 w1 w6 x7
       ·exact FQ.g17 _k20 13 n3 p8 n4 n6 Q2 Q3 Q0 p7 p4 ie y4 y6 m1 y3 w1 w3 x5
       ·exact FQ.g17 _k20 14 n3 p8 n4 n6 Q2 Q3 Q0 p7 p4 ie y4 y6 m1 y3 w1 w3 x5
       ·exact FQ.g17 _k20 15 n3 p8 n4 n6 Q2 Q3 Q0 p7 p4 ie y4 y6 m1 y3 w1 w3 x5
      ·exact FQ.g17 _k20 16 n3 p8 n4 Q2 Q3 Q0 p7 um uv cm hg y4 y6 m1 y3 x1 x8
   ·rcases hf with y1|y1
    ·rcases h.bucket hg with y3|⟨y3,w4⟩|⟨y3,w4⟩|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k0 2 y0 y3)
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g16 _k16 8 n3 p8 n4 Q1 Q3 Q0 p7 ut uv ie y4 y6 y0 y1 w4 m3
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g16 _k16 9 n3 p8 n4 Q1 Q3 Q0 p7 ut uv ie y4 y6 y1 y3 w4 m3
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g16 _k16 10 n3 p8 n4 Q1 Q3 Q0 p7 ut uv ie y4 y6 y1 y3 w4 m3
    ·rcases h.bucket hg with y3|⟨y3,w4⟩|⟨y3,w4⟩|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k0 2 y0 y3)
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g17 _k20 17 n3 p8 n4 n0 n6 Q2 Q3 Q0 p7 p4 av y4 y6 y0 y1 w4 m3
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g17 _k20 18 n3 p8 n4 n0 n6 Q2 Q3 Q0 p7 p4 av y4 y6 y1 y3 w4 m3
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g17 _k20 19 n3 p8 n4 n0 n6 Q2 Q3 Q0 p7 p4 av y4 y6 y1 y3 w4 m3
  ·rcases id hp with y0|⟨y0,w0⟩|y0
   ·exact False.elim (FQ.f3 _k2 1 y4 y0)
   ·rcases compatibleFar67x2 (costs53 mix hp) y4 (by decide) with ⟨y1,y8,m1⟩|⟨y1,y8⟩
    ·rcases hf with y3|y3
     ·exact FQ.g16 _k16 11 n4 Q1 Q3 Q0 p7 um ut uv cm hg ie y4 x4 w0 m1 y3
     ·exact FQ.g17 _k20 20 p8 n4 Q1 Q3 Q0 p7 p4 av cm hg ie gr y4 x4 w0 m1 y3
    ·exact False.elim (FQ.f3 _k2 2 y0 y1)
   ·rcases compatibleFar67x2 (costs53 mix hp) y4 (by decide) with ⟨y1,y8,m1⟩|⟨y1,y8⟩
    ·exact False.elim (FQ.f3 _k2 3 y0 y1)
    ·exact FQ.g17 _k20 21 n3 n4 Q1 Q0 p6 um ut uv av cm ie gr her hw x4 y0 y8
  ·obtain ⟨y0,w0⟩:=compatibleFar67x3 (costs53 mix hp) y4 (by decide)
   exact FQ.g17 _k20 22 n3 p8 n4 Q1 Q0 p6 ut uv av cm hg ie gr hw y4 x4 w0
  ·obtain ⟨y0,w0⟩:=compatibleFar67x4 (costs53 mix hp) y4 (by decide)
   exact FQ.g17 _k20 23 n3 p8 n4 Q1 Q0 p6 ut uv av cm hg ie gr hw y4 y6 w0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p7:=h.pay.pos;have p8:=h.q.he.1;have n0:=h.q.hv.1;have n2:=h.q.hc;have n4:=h.q.hi;have Q0:=h.cz;have Q1:=h.bi;have Q3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with y9|y9
  ·specialize eqn2 y9
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn y9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4⟩:=eqn2
      exact FQ.g19 _k24 4 n2 p8 n4 n0 Q1 Q3 Q0 p7 p4 av yn ya hg hs hL wax1 y0 y3 w4
     ·obtain ⟨y3,w4⟩:=eqn2
      exact FQ.g17 _k20 24 n2 p8 n4 Q1 Q3 Q0 p7 ut uv hg ie hk hL wax0 wax1 y1 w4
    ·rcases nearDiv53 nuq2 with y1|⟨y1,y8⟩
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8⟩:=eqn2
       exact FQ.g17 _k20 25 n2 p8 n4 Q1 Q3 Q0 p7 ut uv hg ie hk hL wax1 y0 y5 w8
      ·obtain ⟨y5,w8⟩:=eqn2
       exact FQ.g17 _k20 25 n2 p8 n4 Q1 Q3 Q0 p7 ut uv hg ie hk hL wax1 y0 y5 w8
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8⟩:=eqn2
       exact False.elim (FQ.f2 _k1 0 hg y8 y5)
      ·obtain ⟨y5,w8⟩:=eqn2
       exact False.elim (FQ.f2 _k1 0 hg y8 y5)
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4,m6,m4⟩:=eqn2
      exact FQ.g19 _k24 5 n2 p8 n4 n0 Q1 Q3 Q0 p7 p4 av yn ya hg hs wax1 wax3 y0 y3 m4
     ·obtain ⟨y3,w4,m6,m4⟩:=eqn2
      exact FQ.g17 _k20 26 n2 p8 n4 Q1 Q3 Q0 p7 ut uv hg ie hk wax0 wax1 wax3 y1 m4
    ·rcases nearDiv53 nuq2 with y1|⟨y1,y8⟩
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact FQ.g17 _k20 27 n2 p8 n4 Q1 Q3 Q0 p7 ut uv hg ie hk wax1 wax3 y0 y5 m2
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact FQ.g17 _k20 27 n2 p8 n4 Q1 Q3 Q0 p7 ut uv hg ie hk wax1 wax3 y0 y5 m2
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact False.elim (FQ.f2 _k1 1 hg y8 y5)
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact False.elim (FQ.f2 _k1 1 hg y8 y5)
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4,m6,m4⟩:=eqn2
      exact FQ.g19 _k24 6 n2 p8 n4 n0 Q1 Q3 Q0 p7 p4 av yn ya hg hs wax1 wax3 y0 y3 m4
     ·obtain ⟨y3,w4,m6,m4⟩:=eqn2
      exact FQ.g19 _k24 6 n2 p8 n4 n0 Q1 Q3 Q0 p7 p4 av yn ya hg hs wax1 wax3 y0 y3 m4
    ·rcases nearDiv53 nuq2 with y1|⟨y1,y8⟩
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact FQ.g19 _k24 7 n2 p8 n4 n0 Q1 Q3 Q0 p7 p4 av yn ya hg hs wax0 wax1 wax3 y3 m2
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       rcases step53 k (10) with w1|w1
       ·exact FQ.g17 _k20 28 n2 n0 h.b0 Q3 Q0 p7 um ut ie hk y9 wax1 wax3 y0 y1 m2 w1
       ·rcases h.fix with w3|⟨w3,x5,k9⟩
        ·exact FQ.g17 _k20 29 n2 n4 Q1 Q3 Q0 p7 ut uv ie hk y9 wax1 wax3 y0 y1 m2 w3
        ·rcases h.cash67 with w6|⟨w6,x7⟩
         ·exact False.elim (FQ.f1 _k0 1 w3 w6)
         ·rcases splitGap53 h.modT (by decide) (0) with w9|w9
          ·exact FQ.g18 _k23 15 n2 p8 n4 Q1 Q0 um av hk y9 wax1 wax3 y0 y1 m2 w1 x5 k9 w9
          ·exact FQ.g17 _k20 30 n2 p8 n4 Q1 Q0 p7 um hk y9 wax1 wax3 y0 y1 m2 w1 x5 w9
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact False.elim (FQ.f2 _k1 2 hg y8 y5)
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact False.elim (FQ.f2 _k1 2 hg y8 y5)
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4,m6⟩:=eqn2
      exact FQ.g18 _k23 16 n2 p8 n4 h.q.hs Q1 Q3 Q0 p7 p4 av uk ur rv lmu2 y9 wax2 y0 m6
     ·obtain ⟨y3,w4,m6⟩:=eqn2
      exact FQ.g18 _k23 16 n2 p8 n4 h.q.hs Q1 Q3 Q0 p7 p4 av uk ur rv lmu2 y9 wax2 y0 m6
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4,m6⟩:=eqn2
      exact FQ.g18 _k23 16 n2 p8 n4 h.q.hs Q1 Q3 Q0 p7 p4 av uk ur rv lmu y9 wax2 y1 m6
     ·obtain ⟨y3,w4,m6⟩:=eqn2
      exact FQ.g16 _k16 12 n2 p8 n4 Q1 Q3 Q0 p7 p4 uk ur ie rv y9 wax0 wax2 m6
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y0|y0
   ·rcases nu with y1|y1
    ·exact FQ.g19 _k24 8 p8 n4 h.q.ha Q1 Q3 Q0 p7 p4 av uk ur cm hs lmu2 y9 y2 y y0 y1
    ·exact FQ.g19 _k24 9 p8 n4 h.q.ha Q1 Q3 Q0 p7 p4 av ur cm ie hs lmu2 y9 y2 y y0 y1
   ·rcases nearDiv53 nuq2 with y1|⟨y1,y8⟩
    ·rcases nu with y3|y3
     ·exact FQ.g19 _k24 10 p8 n4 h.q.ha Q1 Q3 Q0 p7 p4 av cm ie hk lmu y9 y2 y y0 y1 y3
     ·exact FQ.g18 _k23 17 p8 n4 Q1 Q3 Q0 p7 ut uv cm ie hk lmu2 y9 y2 y y0 y1 y3
    ·rcases nu with y3|y3
     ·exact FQ.g19 _k24 11 p8 n4 h.q.ha Q1 Q3 Q0 p7 p4 av ue cm ie hk lmu y9 y2 y y0 y3
     ·rcases h.bucket hg with y5|⟨y5,w8⟩|⟨y5,w8⟩|⟨y5,w8⟩
      ·exact False.elim (FQ.f1 _k0 2 y9 y5)
      ·exact FQ.g18 _k23 18 p8 n4 Q1 Q3 Q0 p7 p4 uk ur ie rv y9 y2 y y1 y8 y3 w8
      ·exact FQ.g18 _k23 19 p8 n4 Q1 Q3 Q0 p7 p4 uk ur ie rv y2 y y1 y8 y3 y5 w8
      ·exact FQ.g18 _k23 20 n4 h.q.hK Q1 Q3 Q0 p7 p4 ur cm ie hk rv y2 y y0 y1 y3 w8
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p6:=h.pay.floor;have p7:=h.pay.pos;have p8:=h.q.he.1;have p9:=h.q.he.2;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n2:=h.q.hc;have n3:=h.q.hL;have n4:=h.q.hi;have n6:=h.q.ha;have Q0:=h.cz;have Q1:=h.bi;have Q2:=h.b0;have Q3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y9|⟨y9,m9⟩|⟨y9,m9⟩|⟨y9,m9⟩
  ·have extra:=mainY y9
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one y9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 0 n0 n1 n6 Q2 Q3 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k7 1 n0 n1 n6 Q2 Q3 hg hw high.eq wax0)
   ·obtain ⟨y0,w0,w7⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact FQ.g17 _k20 31 n2 n0 n6 Q2 Q3 Q0 p7 p4 av hg ie hw high.eq wax0 wax1 wax2 w7
   ·obtain ⟨y0,w0⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact FQ.g17 _k21 0 n2 n3 p8 n4 n0 n6 Q2 Q3 Q0 p7 p4 av hg high.eq wax0 wax1 w0
   ·obtain ⟨y0,w0,w7,m0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g17 _k21 1 n2 p8 n4 n0 n6 Q2 Q3 Q0 p7 p4 av hg high.eq wax0 wax1 wax3 m0
   ·obtain ⟨y0,w0,w7⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with y1|y1
    ·rcases step53 r (44) with y3|y3
     ·exact False.elim (FQ.f8 _k7 2 n0 n1 n6 Q2 Q3 hg high.eq wax0 y3)
     ·exact FQ.g17 _k21 2 n2 n3 n0 n6 Q2 Q0 p7 ut av hg la high.eq wax0 wax2 w7 y1 y3
    ·rcases h.uCases with y3|⟨y3,w4,m6,m4,u4⟩
     ·exact FQ.g16 _k16 13 n2 n3 p8 n4 Q1 Q3 Q0 p7 p4 ie y9 wax0 wax2 w7 y1 y3
     ·rcases step53 r (46) with y5|y5
      ·exact False.elim (FQ.f9 _k8 3 n0 Q2 Q3 hg ie high.eq wax0 y1 m6 y5)
      ·exact FQ.g16 _k16 14 n2 n3 p8 n4 Q1 Q3 Q0 p7 uv y9 wax0 wax2 w7 y3 w4 y5
   ·obtain ⟨y0,w0,w7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨y1,y8⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5,x9⟩|⟨y1,y8,m1,m5,x9⟩
    ·rcases h.cash67 with y3|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k0 1 y1 y3)
     ·rcases splitGap53 h.q.hp (by decide) (21) with y5|y5
      ·rcases splitGap53 h.modT (by decide) (23) with w1|w1
       ·rcases step53 r (42) with w3|w3
        ·exact False.elim (FQ.f6 _k5 2 n0 n1 n6 hg ie lm w3)
        ·rcases h.vCases with w6|⟨w6,x7,u9,k4,u3,k8⟩
         ·rcases h.uCases with w9|⟨w9,u2,u5,k6,k2⟩
          ·rcases step53 a (0) with m7|m7
           ·exact FQ.g17 _k21 3 n2 n4 Q1 Q0 high.eq y9 wax1 wax2 y0 w7 w4 y5 w1 w3 w6 w9 m7
           ·exact FQ.g17 _k21 4 n2 Q1 Q0 lm high.eq y9 wax0 wax1 wax2 w7 w4 y5 w1 w3 w6 w9 m7
          ·exact False.elim (FQ.f6 _k5 3 p9 n0 n1 hg lm y5 u5)
         ·exact False.elim (FQ.f1 _k0 1 y1 u3)
       ·rcases step53 w (85) with w3|w3
        ·exact FQ.g17 _k21 5 n2 n4 n6 Q1 Q0 p6 un av hg high.eq wax0 wax1 wax2 w7 y5 w1 w3
        ·rcases h.vCases with w6|⟨w6,x7,u9,k4,u3,k8⟩
         ·rcases h.uCases with w9|⟨w9,u2,u5,k6,k2⟩
          ·rcases splitGap53 h.modT (by decide) (24) with m7|m7
           ·rcases step53 p (26) with x2|x2
            ·exact False.elim (FQ.f11 _k10 0 n0 un ie lm high.eq y9 wax0 w4 y5 w3 m7 x2)
            ·rcases step53 k (52) with m8|m8
             ·exact False.elim (FQ.f8 _k7 5 n0 n1 ie lm high.eq y9 wax0 m8)
             ·rcases step53 b (0) with x0|x0
              ·rcases step53 i (0) with x3|x3
               ·exact False.elim (FQ.f6 _k5 4 p9 lm high.eq y9 y5 w3 x3)
               ·exact FQ.g17 _k21 6 n2 Q0 ie high.eq y9 wax1 wax2 y0 w7 w4 w3 w6 w9 m7 m8 x0 x3
              ·exact FQ.g17 _k21 7 n2 Q1 Q0 ie high.eq y9 wax1 wax2 y0 w7 w4 w3 w6 w9 m7 m8 x0
           ·rcases step53 p (21) with x2|x2
            ·rcases step53 k (52) with m8|m8
             ·exact False.elim (FQ.f8 _k7 5 n0 n1 ie lm high.eq y9 wax0 m8)
             ·rcases step53 T (100) with x0|x0
              ·exact False.elim (FQ.f10 _k9 0 p9 p6 un high.eq y9 wax0 w4 y5 x2 m8 x0)
              ·rcases splitGap53 h.modT (by decide) (25) with x3|x3
               ·exact False.elim (FQ.f2 _k1 4 w9 x0 x3)
               ·exact FQ.g17 _k21 8 n2 Q1 Q0 p6 high.eq y9 wax0 wax1 wax2 w7 y5 w3 w6 w9 x2 m8 x3
            ·rcases step53 k (52) with m8|m8
             ·exact False.elim (FQ.f8 _k7 5 n0 n1 ie lm high.eq y9 wax0 m8)
             ·rcases step53 p (27) with x0|x0
              ·rcases step53 b (0) with x3|x3
               ·exact FQ.g17 _k21 9 n2 Q0 p6 high.eq y9 wax0 wax1 wax2 w7 y5 w3 w6 w9 m7 m8 x0 x3
               ·exact FQ.g17 _k21 10 n2 Q1 Q0 ie high.eq y9 wax1 wax2 y0 w7 w4 w3 w6 w9 x2 m8 x3
              ·rcases step53 b (0) with x3|x3
               ·exact FQ.g17 _k21 11 n2 Q0 lm high.eq y9 wax0 wax1 wax2 w7 y5 w3 w6 w9 m7 m8 x0 x3
               ·exact FQ.g17 _k21 12 n2 Q1 Q0 ie high.eq y9 wax1 wax2 y0 w7 w4 w3 w6 w9 m8 x0 x3
          ·exact False.elim (FQ.f6 _k5 3 p9 n0 n1 hg lm y5 u5)
         ·exact False.elim (FQ.f2 _k1 3 un w1 u3)
      ·rcases h.uCases with w1|⟨w1,x1,x8,u0,u6⟩
       ·rcases step53 p (48) with w3|w3
        ·rcases step53 T (84) with w6|w6
         ·rcases step53 k (53) with w9|w9
          ·exact False.elim (FQ.f11 _k10 1 n0 un ie lm high.eq high.w5 y9 wax0 w4 w3 w6 w9)
          ·exact FQ.g17 _k21 13 n2 Q1 Q0 p6 ie high.eq high.w5 y9 wax0 wax1 wax2 w7 w4 w1 w3 w6 w9
         ·rcases step53 k (53) with w9|w9
          ·exact FQ.g17 _k21 14 n2 n0 Q1 Q0 p6 ie high.eq high.w5 y9 wax0 wax1 wax2 w7 w4 y5 w1 w9
          ·exact FQ.g17 _k21 15 n2 p9 Q1 Q0 p6 ie high.eq y9 wax0 wax1 wax2 w7 w4 y5 w1 w3 w9
        ·rcases step53 k (53) with w6|w6
         ·exact FQ.g17 _k21 16 n2 n0 Q1 Q0 ie high.eq high.w5 y9 wax0 wax1 wax2 w7 w4 y5 w1 w3 w6
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with w9|w9
          ·exact FQ.g18 _k23 21 n2 p8 n4 Q1 Q0 p6 ay ie high.eq y9 wax0 wax1 wax2 w7 w4 y5 w1 w9
          ·rcases step53 T (91) with m7|m7
           ·exact FQ.g17 _k21 17 n2 n4 Q1 Q0 p6 ie high.eq y9 wax0 wax1 wax2 w7 w4 y5 w1 w6 m7
           ·exact FQ.g18 _k23 22 n2 n4 Q1 Q0 p6 ya ie high.eq y9 wax0 wax1 wax2 w7 y5 w1 w6 w9 m7
       ·rcases step53 k (53) with w3|w3
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with w6|w6
         ·exact False.elim (FQ.f9 _k8 5 n0 ay ie lm high.eq y9 wax0 y5 w3 w6)
         ·rcases step53 r (44) with w9|w9
          ·exact False.elim (FQ.f7 _k6 3 n0 ya hg ie lm y5 w6 w9)
          ·exact FQ.g17 _k21 18 n2 n0 Q1 Q0 p6 um ie high.eq high.w5 y9 wax0 wax1 wax2 w7 w4 w3 w9
        ·rcases step53 r (44) with w6|w6
         ·exact False.elim (FQ.f5 _k4 0 hg high.eq wax0 x8 w3 w6)
         ·rcases splitGap53 h.q.hp (by decide) (22) with w9|w9
          ·exact FQ.g17 _k21 19 n2 n4 Q1 Q0 p6 uv high.eq y9 wax0 wax1 wax2 w7 w4 w1 w3 w6 w9
          ·exact FQ.g17 _k21 20 n2 p8 n4 Q1 Q0 p6 uv high.eq y9 wax0 wax1 wax2 w7 w4 w1 w3 w9
    ·rcases splitGap53 h.q.hp (by decide) (21) with y3|y3
     ·rcases step53 r (42) with y5|y5
      ·exact False.elim (FQ.f7 _k6 0 n0 n1 n6 hg lm high.eq y8 y5)
      ·rcases h.vCases with w1|⟨w1,x1,x8,u0,u6,k0⟩
       ·rcases step53 p (158) with w3|w3
        ·exact False.elim (FQ.f9 _k8 6 p9 n0 n1 high.eq y9 wax0 y8 m5 y3 w3)
        ·rcases step53 k (53) with w6|w6
         ·exact FQ.g17 _k21 21 n2 Q1 Q0 ut high.eq y9 wax0 wax1 wax2 w7 y1 m1 y3 y5 w1 w3 w6
         ·exact FQ.g17 _k21 22 n2 n4 n6 Q1 Q0 ut y9 wax1 wax2 y0 w7 y1 m5 y3 y5 w1 w6
       ·exact False.elim (FQ.f7 _k6 1 p9 n1 hg high.eq high.w2 y3 w1 x1)
     ·rcases h.vCases with y5|⟨y5,w8,m3,m2,u7,u8⟩
      ·rcases h.highCash64 high with ⟨w1,x1⟩|w1|⟨w1,x1,x8,u0⟩|⟨w1,x1,x8,u0⟩
       ·exact False.elim (FQ.f1 _k0 0 y1 w1)
       ·exact FQ.g17 _k21 23 n2 p8 n4 Q1 Q0 ut high.eq y9 wax0 wax1 wax2 w7 y1 m5 y3 y5 w1
       ·exact FQ.g17 _k21 24 n2 p8 n4 Q1 Q0 ut high.eq y9 wax0 wax1 wax2 w7 y1 y8 y5 x1 u0
       ·exact FQ.g17 _k21 25 n2 n4 Q1 Q0 ut high.eq y9 wax0 wax1 wax2 w7 y1 y8 y3 y5 x8 u0
      ·exact FQ.g17 _k21 26 n2 n4 Q1 Q0 p4 ie high.eq y9 wax0 wax1 wax2 w7 m5 y3 y5 w8 u8
    ·rcases h.vCases with y3|⟨y3,w4,m6,m4,u4,k3⟩
     ·rcases step53 k (53) with y5|y5
      ·exact False.elim (FQ.f8 _k7 3 p9 lm high.eq y9 wax0 y8 y3 y5)
      ·exact FQ.g17 _k21 27 n2 n4 n6 Q1 Q0 ut high.eq y9 wax0 wax1 wax2 w7 y1 m1 m5 y3 y5
     ·exact False.elim (FQ.f6 _k5 0 p9 n4 high.w2 m1 y3 w4)
    ·exact FQ.g17 _k21 28 n2 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 wax1 wax2 w7 y1 y8 m5
    ·exact FQ.g17 _k21 28 n2 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 wax1 wax2 w7 y1 y8 m5
   ·rcases se y9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y0,w0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩|⟨y0,w0,w7,m0,x6⟩
     ·rcases h.cash67 with y1|⟨y1,y8⟩
      ·exact False.elim (FQ.f1 _k0 1 y0 y1)
      ·obtain ⟨y3,w4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k21 29 n2 n3 p8 n4 Q1 Q0 p6 av ie lm high.eq high.w2 y9 wax0 y7 y8 w4
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k21 30 n2 n3 p8 n0 Q1 Q0 ut ie high.eq high.w2 y9 wax0 y7 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k21 31 n2 n3 n4 Q1 Q0 ut ie lm high.w2 high.w5 y9 wax0 y7 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k22 0 n2 n3 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 y7 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k22 0 n2 n3 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 y7 y0 w0 m0 y8
    ·rcases h.mains60 high with ⟨y0,w0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩|⟨y0,w0,w7,m0,x6⟩
     ·rcases h.cash67 with y1|⟨y1,y8⟩
      ·exact False.elim (FQ.f1 _k0 1 y0 y1)
      ·obtain ⟨y3,w4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k22 1 n2 n3 p8 n4 Q1 Q0 p6 av ie lm high.eq high.w2 y9 wax1 ge8 y8 w4
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k22 2 n2 n3 p8 n0 Q1 Q0 ut ie high.eq high.w2 y9 wax1 ge8 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k22 3 n2 n3 n4 Q1 Q0 ut ie lm high.w2 high.w5 y9 wax1 ge8 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k22 4 n2 n3 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax1 ge8 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k22 4 n2 n3 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax1 ge8 y0 w0 m0 y8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k22 5 n3 p8 n4 Q1 Q3 Q0 p7 p4 un av ie lm high.eq y9 m9 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k22 6 n3 p8 n4 Q1 Q3 Q0 p7 p4 un av ie lm high.eq y9 m9 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k22 7 n3 p8 n4 Q1 Q3 Q0 p7 p4 un av ie lm high.eq y9 m9 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F754_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def oR:=s (m 8 v3) (m 4 v7)
def oS:=a (s (s (m 2 v9) (m 5 (a (a oR v14) v6))) (m 15 (s z1 v6))) (m 42 v0)
def oT:=a (s (s (m 2 v9) (m 5 (a (a oR v16) v6))) (m 15 (s z1 v6))) (m 42 v0)
def oU:=m 4 (a (s v3 v4) v7)
def oV:=s (s (s (m 5 (a (a oR v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def oW:=s (s (s (m 5 (a (a oR v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)
def oX:=a (a (s (m 2 v4) v7) z1) v6
def oY:=a (a (a (a (a (a (a (m 347354212 (s v0 v1)) (m 254490719 v1)) (m (-353011075) v2)) (m 110831589 v3)) (m 178898320 (s v4 v5))) (m 162534111 v6)) (m (-16356209) (s v7 v5))) (m 61022267 v8)
def oZ:=a (a (a (a (a (a (a (m 370039852 (s v0 v1)) (m 246924823 v1)) (m (-345853460) v2)) (m 70113437 v3)) (m 213726532 (s v4 v5))) (m 122675712 v6)) (m (-91042821) (s v7 v5))) (m 31800315 v8)
def q0:=m 2 (k 64)
def q1:=s (a (m 3 v6) v2) (m 2 v0)
def q2:=s z1 v6
def q3:=s v10 (m 2 v5)
def q4:=a (a oS (k 21)) (m 15 v14)
def q5:=a (a oS (k 31)) (m 15 v14)
def q6:=a (a oT (k 21)) (m 15 v16)
def q7:=m 3 (k 64)
def q8:=m 20 (s (a (a (m 2 q2) v4) z1) (m 2 v7))
def q9:=a (a oT (k 31)) (m 15 v16)
def qa:=s (s oR (k 34)) (m 31 v0)
def qb:=m 20 (s (a (m 3 q2) v2) (m 2 v0))
def qc:=m 7 (k 64)
def qd:=m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 q2)) (m 3 v6)) v0) (k 8))
def qe:=m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 q2)) (m 7 v6)) (k 16))
def qf:=m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 q2)) (m 3 v6)) v0) (k 8))
def qg:=m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 q2)) (m 7 v6)) (k 16))
def qh:=s (m 4 v11) (m 2 (a v4 v0))
def qi:=m 4 (a (s v4 v7) v5)
def qj:=m (-4) (k 64)
def qk:=m (-3) (k 64)
def ql:=s (s (s (a (m 5 (a (a oR v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def qm:=s (s (s (a (m 5 (a (a oR v17) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)
def qn:=m 6 (k 64)
def qo:=m 2 v11
def qp:=m 4 (a (s v0 v1) v2)
def qq:=m (-12) (k 64)
def qr:=m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 q2)) v6) z1)
def qs:=m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 q2)) v6) z1)
def qt:=s v1 (m 2 v0)
def qu:=m (-2) (k 64)
def qv:=s (m 2 v3) v7
def qw:=m (-6) (k 64)
def qx:=a (a oR v14) v6
def qy:=m 20 (s (a (a v14 (m 3 q2)) v6) (m 4 v7))
def qz:=m 2 (k 21)
def qA:=m 5 (k 64)
def qB:=m 4 (k 64)
def qC:=s (m 4 v11) (k 64)
def qD:=s v4 v6
def qE:=m 2 (a (k 21) z1)
def eM:=L v0 z0
def he:=L (k 2) v0
def jx:=L q0 v0
def l2:=E v0 (k 64)
def eZ:=L (k 64) v0
def hb:=L (m 4 v0) v1
def ot:=L v1 (k 64)
def oA:=L v1 q0
def oH:=L v1 q7
def f:=L z0 v0
def iJ:=L v1 (k 99)
def iT:=L (m 4 (a (k 24) z1)) qt
def iZ:=L (m 4 (a (k 23) z1)) qt
def cc:=L v1 z0
def j6:=L (k 2) v1
def jd:=L qt (m 4 z0)
def jm:=L v1 (k 227)
def jp:=L (m 4 (a (k 56) z1)) qt
def jq:=L (m 4 (a (k 55) z1)) qt
def jt:=L (a (s v0 (m 2 v1)) z1) v2
def jy:=L v2 (s v0 (m 2 v1))
def jB:=L q0 qp
def jC:=L qp (k 64)
def hH:=E qp q0
def hJ:=L q7 qp
def cH:=L v0 z1
def gO:=L v1 v2
def jM:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def jT:=L v3 z0
def cI:=L (a z0 z1) v1
def hS:=E v1 (s (a (m 2 v0) v2) v3)
def l7:=E (m 4 (a (s v4 v3) v1)) qn
def i0:=L (k 3) v2
def lf:=L (a (k 53) z1) v4
def i8:=L v3 (k 44)
def lm:=E (m 4 (a (s v4 v3) v1)) qc
def lr:=L (a (k 69) z1) v4
def dx:=L (a v1 v0) z1
def h:=L z0 v2
def eY:=L (k 64) v3
def lG:=L (a v1 v0) v4
def lN:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def lO:=L v5 (k 42)
def bD:=L z0 v1
def f1:=L (a v2 v1) z1
def lZ:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def o2:=L (s v4 v0) qz
def o7:=L (k 3) v5
def od:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def og:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def oh:=E v4 z1
def iz:=E v5 z1
def oi:=L (s v1 v2) v1
def oj:=L (a v4 v0) v5
def ol:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def om:=L qE (s v6 v5)
def oo:=L (m 2 (a z1 z1)) (s v1 v2)
def op:=L v6 (k 44)
def oq:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def os:=E v6 (s (a (m 2 v3) v2) v4)
def ou:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def ov:=L v4 (k 42)
def ow:=L (a v1 v2) z1
def ox:=E v4 (s (a (m 2 v3) v5) v6)
def oy:=L v4 (s (a (m 2 v6) v1) (m 4 v2))
def hc:=L (s v6 v0) qz
def di:=E v2 z1
def hd:=L (a v1 v0) v2
def oz:=L (m 5 v3) (a (a (s (a (m 4 v4) (m 4 v5)) (m 2 v2)) (m 5 v1)) (k 2))
def f6:=E v4 (k 64)
def oB:=L qc (m 4 (a (s v6 v5) v3))
def iA:=L v6 (k 69)
def oC:=L (a (k 44) z1) v5
def D:=L v2 z0
def dz:=L z0 v3
def iB:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def oD:=L (s (m 2 v5) (m 2 v2)) v6
def oE:=L v5 (a v7 v2)
def oF:=L q7 qi
def oG:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def g1:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def f7:=L (k 64) v6
def iC:=L (a v7 z1) v5
def g2:=E v5 (s (a (m 2 v6) v2) v7)
def oI:=E qi (m 0 (k 64))
def oJ:=E qi (m 1 (k 64))
def oK:=E qi qA
def oL:=L v7 (k 44)
def iD:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def iE:=E v6 (s (a (m 2 v4) v5) v3)
def oM:=E (m 4 (a (s v7 v3) v6)) qn
def oN:=L v7 (k 52)
def iF:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def iG:=E v5 (s (a (m 2 v2) v3) v1)
def iH:=E v2 (k 64)
def oO:=E (m 4 (a (s v6 v1) v5)) qn
def iI:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def g3:=L v7 z0
def oP:=L v6 (k 53)
def oQ:=E qi qB
def iK:=L v4 (k 37)
def iL:=L qc (m 4 (a (s v7 v3) v6))
def iM:=L v7 (k 68)
def iN:=L qc (m 4 (a (s v6 v1) v5))
def iO:=E v5 (s (a (m 2 v6) v7) v8)
def iP:=E (m 4 (a (s v4 v8) v5)) qA
def iQ:=L (s v8 v0) (m 2 (k 22))
def hf:=L (k 3) v7
def iR:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def iS:=L (k 64) v5
def iU:=L (a v2 v0) v6
def iV:=E v4 (s (a (m 2 v5) v7) v8)
def iW:=E (m 4 (a (s v3 v8) v4)) qA
def iX:=L (m 2 (a (k 22) z1)) (s v8 v6)
def iY:=L v8 (k 46)
def hg:=L v1 (a z1 (s v1 v2))
def hh:=L (a v3 v0) v4
def hi:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def hj:=E v7 (s (a (m 2 v6) v1) v5)
def hk:=E v6 (k 64)
def j0:=E (m 4 (a (s v8 v5) v7)) qn
def hl:=L qE (s v5 v4)
def hm:=L v8 (k 53)
def hn:=L (s v1 v2) (m 2 z1)
def ho:=E v3 (s (a (m 2 v4) v5) v6)
def j1:=E (m 4 (a (s v7 v6) v3)) qn
def hp:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def hq:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def j2:=L v8 (k 158)
def j3:=L qc (m 4 (a (s v8 v5) v7))
def hr:=L v8 (k 69)
def j4:=L qc (m 4 (a (s v7 v6) v3))
def j5:=L v8 (k 478)
def fx:=L (a v2 v0) v3
def fy:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def fz:=E v7 (s (a (m 2 v5) v6) v4)
def ef:=E v5 (k 64)
def hs:=E (m 4 (a (s v8 v4) v7)) qn
def fA:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def ht:=L (s v4 v3) qz
def br:=L (a (k 42) z1) v4
def j7:=L (s v9 (m 2 v1)) (m 4 (k 24))
def j8:=L v10 (k 27)
def hu:=E v4 (s (a (m 2 v5) v6) v7)
def j9:=E (m 4 (a (s v8 v7) v4)) qn
def hv:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v4)) v6) v0)) (m 4 v9)) (m 10 v3)) (m 48 v2)) (k 28)) v10
def hw:=L (s v7 v0) qz
def ja:=L (s v9 (m 2 v3)) (m 4 (k 24))
def jb:=L v10 (k 30)
def jc:=L (a (k 52) z1) v8
def hx:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def je:=L v10 (k 48)
def jf:=L v9 (k 84)
def hy:=L qc (m 4 (a (s v8 v4) v7))
def jg:=L (s v9 (m 2 v1)) (m 4 (k 56))
def jh:=L v10 (k 155)
def ji:=E (m 4 (a (s v8 v7) v4)) qc
def jj:=L (s v9 (m 2 v3)) (m 4 (k 56))
def jk:=L v10 (k 158)
def jl:=L (a (k 68) z1) v8
def jn:=L v10 (k 176)
def jo:=L v9 (k 212)
def b2:=T (a (a (a (a (a oZ (m 5780521 v9)) (m 8327236 v10)) (m 100 v11)) (m 8209830 v12)) (m 6165966 v13)) z0
def c:=L z0 v8
def d:=L z0 v6
def w:=L z0 v4
def b:=L v1 v0
def j:=L z0 v11
def i:=L z0 v9
def x:=L z0 v10
def db:=L v5 (a v3 v0)
def bs:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def A:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dO:=L z0 (a (a v3 v7) v0)
def e:=L z0 v12
def b6:=L z0 v13
def b3:=L qu v12
def M:=L (a v0 v2) z1
def g:=L (m 2 v5) v10
def b7:=L (a v2 v5) z1
def fB:=L (m 2 v2) (a v3 v0)
def eN:=L oU (n (k 64))
def jr:=L (m 3 oU) v13
def hz:=L (s (m 2 v7) (m 2 v0)) v14
def r:=E oU (k 64)
def be:=L qj v13
def o:=L v10 z0
def js:=L qx (s (a (k 34) (m 31 v0)) z1)
def bN:=L v14 (a (a (m 2 v4) v0) z1)
def cX:=L z0 v5
def gB:=L (s (a (s (m 5 qx) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def hA:=L v3 (s v14 (m 2 v7))
def fC:=L (a v4 (m 2 v7)) (m 2 v14)
def hB:=L (s oV (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def cY:=L v14 z1
def ju:=L z0 (a q4 qb)
def gC:=L z0 (a q4 qy)
def hC:=L z0 (a q4 qr)
def jv:=L z0 (a (m 6 q4) qd)
def jw:=L z0 (a (m 12 q4) qe)
def gD:=L (s oV (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def jz:=L z0 (a q4 q8)
def hD:=L (s oV (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def eg:=L (s oV (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def gE:=L z0 (a q5 qb)
def jA:=L z0 (a q5 qy)
def gF:=L z0 (a q5 q8)
def gG:=L z0 (a q5 qr)
def gH:=L z0 (a (m 6 q5) qd)
def gI:=L z0 (a (m 12 q5) qe)
def cZ:=L v7 (n z1)
def cd:=L z0 v14
def hE:=E v14 z1
def J:=L v5 z0
def fD:=L (k 2) v4
def dP:=L (s oV (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def gJ:=L (a (a qa v14) v6) v9
def hF:=L (s (a (a (s (m 5 qx) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def fE:=L (s (m 5 qa) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def cF:=E oU q0
def dQ:=L (m (-8) (k 64)) v13
def eO:=L q7 oU
def hG:=L qq v13
def jD:=L (a (s (m 5 qx) (m 18 v10)) (m 10 v5)) v9
def eh:=L v7 (a v4 v0)
def B:=T (a (a (a (a (a (a (a oZ (m 5000 v6)) (m 5780521 v9)) (m 8327236 v10)) (m (-80117186) v11)) (m 100 v12)) (m 8209830 v13)) (m 6165966 v14)) z0
def l:=L qu v13
def fF:=L v6 z1
def z:=L (a (s (m 4 v2) (m 3 v0)) v1) qv
def bt:=L (s v11 (k 64)) v8
def b0:=L (k 64) v11
def t:=L (a v0 v2) v6
def hI:=L (a qq (m 3 oU)) v14
def ds:=L (s qo v0) v4
def bx:=L v5 z1
def dc:=L v11 v4
def ei:=L (a (k 64) v6) v4
def dd:=L qq v14
def cG:=L q0 v11
def jE:=L v6 (s (a (s (s (a qv (m 4 v0)) (m 4 v2)) v1) v4) v7)
def gK:=L q0 oU
def jF:=L (s (m 3 oU) (m 15 (k 64))) v14
def jG:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def fG:=L (m 2 v5) (a v4 v0)
def de:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def hK:=L (m 2 v2) v4
def y:=E v11 (k 64)
def jH:=L q7 v13
def gL:=L (m 9 (k 64)) v14
def ej:=E oU q7
def eP:=L qw v14
def hL:=L (a (k 57) z1) v4
def jI:=L v3 (k 35)
def jJ:=L (a (k 35) z1) v3
def dt:=E oU qB
def b1:=L (n (k 64)) v13
def cv:=L qk v14
def gM:=L (m 2 (a (k 25) z1)) qD
def gN:=L (m 4 (a z0 z1)) q3
def jK:=L v3 (k 38)
def jL:=L (a (k 38) z1) v3
def ek:=E oU qA
def gP:=L (m 0 (k 64)) v14
def hM:=L (m 2 (a (k 22) z1)) qD
def U:=T (a (a (a (a (a (a (a oY (m 5887610 v9)) (m 8230639 v10)) (m 32978046 v11)) (m 10515359 v12)) (m 7185469 v13)) (m 1363017 v14)) (m 5496324 v15)) z0
def ce:=L z0 v15
def du:=L qw v15
def V:=L (n (k 64)) v12
def bv:=L (m (-8) (k 64)) v14
def eQ:=L (m 3 oU) v14
def I:=L qj v15
def jN:=L (k 4) qv
def jO:=L z0 v7
def jP:=L v2 (a v3 v7)
def jQ:=L oU qu
def jR:=L (a qw (m 0 oU)) v15
def bO:=L (a v2 (m 3 v5)) v15
def gQ:=L oU z0
def jS:=L (a qo v15) (a v7 v4)
def bU:=L (a (a qa v15) v6) v9
def eR:=L v7 v4
def hN:=L qA oU
def b5:=L qj v14
def bF:=L qc oU
def jU:=L v15 (k 64)
def hO:=L (m (-5) (k 64)) v14
def fH:=L qh v15
def jV:=L v15 q0
def hP:=L q0 v14
def jW:=L v15 q7
def hQ:=L (k 64) v13
def jX:=L (s v15 q0) v13
def jY:=L (a qk (m 3 v15)) v14
def hR:=L (a v4 z1) v7
def b4:=E v7 (s (a qo v15) v4)
def jZ:=L (m (-9) (k 64)) v14
def l0:=L v4 (k 57)
def l1:=E v15 z1
def fI:=L (k 2) v10
def gR:=L (k 3) v15
def hT:=L (a v6 v1) (a (a (s (s (a qv (m 3 v0)) (m 4 v2)) v1) v15) v0)
def l3:=L qD (m 2 (k 25))
def l4:=L (a (k 37) z1) v3
def l5:=L v15 z1
def l6:=L (k 2) v15
def hU:=L (s oX v15) q1
def co:=G (m 2 (s (m 3 v4) qo)) (a (m 3 (s v15 v0)) v6)
def bP:=L (s (a (a (s (m 5 (a (a oR v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bz:=L qD qz
def gS:=L q3 (m 4 (k 55))
def fJ:=L v3 (k 69)
def cJ:=E oU qc
def el:=L (a (k 69) z1) v3
def hV:=L q3 (m 4 (k 56))
def l8:=L v9 (k 158)
def hW:=L (m 4 (a (k 55) z1)) q3
def hX:=L (a (k 158) z1) v9
def hY:=L (a z0 z1) v0
def eS:=L (a (k 68) z1) v3
def hZ:=L (a (k 227) z1) v10
def l9:=L v9 (k 155)
def la:=L v10 (k 231)
def lb:=L (a (k 231) z1) v10
def i1:=L (a (k 155) z1) v9
def i2:=L v9 (k 176)
def lc:=L v10 (k 212)
def cK:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def ld:=L q3 (m 4 (k 54))
def dv:=L (a (k 44) z1) v4
def df:=L qE qD
def lg:=L (a (k 176) z1) v9
def lh:=L (a z0 z1) v6
def i3:=L q1 (s oX v15)
def gT:=L (s ql (m 20 (s oX v15))) (m 2 v9)
def li:=L (a (k 478) z1) v9
def i4:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def i5:=L (s ql (m 20 q1)) (m 2 v9)
def i6:=L (s oX v15) z0
def i7:=L (s (s (a (m 5 (a (a oR v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def cf:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def dw:=L (m 8 (k 64)) oU
def i9:=E v11 q0
def eT:=E v8 v11
def dR:=E v11 q7
def dS:=L qo (m 3 v8)
def lj:=L oU (m 15 (k 64))
def lk:=L (m 17 (k 64)) oU
def eU:=L qB v8
def fK:=L (s (m 2 v7) (m 2 v0)) v16
def ll:=L (a (a oR v16) v6) (s (a (k 34) (m 31 v0)) z1)
def cL:=L v16 (a (a (m 2 v4) v0) z1)
def gU:=L (s (a (s (m 5 (a (a oR v16) v6)) (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def ln:=L v3 (s v16 (m 2 v7))
def gV:=L (a v4 (m 2 v7)) (m 2 v16)
def lo:=L (s oW (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def cg:=L v16 z1
def ia:=L z0 (a q6 qb)
def lp:=L z0 (a q6 q8)
def ib:=L z0 (a q6 qs)
def lq:=L z0 (a (m 6 q6) qf)
def ls:=L z0 (a (m 12 q6) qg)
def em:=L (s oW (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def fL:=L z0 (a q9 qb)
def fM:=L z0 (a q9 q8)
def fN:=L z0 (a q9 qs)
def fO:=L z0 (a (m 6 q9) qf)
def fP:=L z0 (a (m 12 q9) qg)
def lu:=L (s oW (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def en:=L (s oW (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def eV:=L z0 v16
def ic:=E v16 z1
def eo:=L (s oW (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def lv:=L z0 (a q6 (m 20 (s (a (a v16 (m 3 q2)) v6) (m 4 v7))))
def fQ:=L (s (a (a (s (m 5 (a (a oR v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def lw:=L q3 (m 4 (k 34))
def lx:=L v3 (k 15)
def eW:=L (a (a qa v16) v6) v9
def ly:=L (a (k 15) z1) v3
def lz:=L (m 4 (a (k 34) z1)) q3
def lA:=L (a v2 (m 3 v5)) v16
def q:=T (a (a (a (a (a (a (a (a (a oY (m 5000 v6)) (m 5887610 v9)) (m 8230639 v10)) (m (-158323865) v11)) (m 32978046 v12)) (m 10515359 v13)) (m 7185469 v14)) (m 1363017 v15)) (m 5496324 v16)) z0
def N:=L qu v14
def fR:=L (a qq (m 3 oU)) v15
def ie:=L (a qw (m 0 oU)) v16
def lB:=L z0 oU
def W:=L qw v16
def cp:=L qq v15
def gW:=L qB v11
def gX:=L (s (m 3 oU) (m 15 (k 64))) v15
def eX:=L (a v6 v5) (a v4 v0)
def bA:=E v3 (s v4 v7)
def lC:=L qB v13
def lD:=L q7 v14
def dg:=L (m 9 (k 64)) v15
def ig:=L (m 15 (k 64)) v16
def gY:=L (m 0 (k 64)) v15
def ep:=L qu v16
def ih:=L z1 v5
def lE:=L (a (k 46) z1) v4
def lF:=L v16 (k 64)
def fS:=L (m 4 (s (s (a v15 qo) v7) v4)) v16
def lH:=L v16 q0
def lI:=L v16 q7
def lJ:=L (s v16 q0) v13
def lK:=L (a qk (m 3 v16)) v14
def lL:=L z0 (s v15 v16)
def lM:=L (s v15 v16) v15
def ii:=L qD (m 2 (k 22))
def bq:=L (a v2 (m 3 v5)) v17
def dT:=L (a qo v17) (a v7 v4)
def bB:=L z0 v17
def bV:=L (a (a qa v17) v6) v9
def f0:=L (n (k 64)) v14
def ij:=L v17 (k 64)
def gZ:=L (m (-5) (k 64)) v15
def d0:=L qh v17
def ik:=L v17 q0
def d1:=L q0 v13
def h0:=L q0 v15
def fT:=L (m 0 (k 64)) v16
def dU:=L (k 64) v14
def fU:=L v17 qC
def dy:=L q7 v16
def lP:=L v3 (k 10)
def h1:=L (a (k 10) z1) v3
def lQ:=L v17 q7
def b8:=E v7 (s (a qo v17) v4)
def lR:=L (m (-9) (k 64)) v15
def fV:=L qk v15
def bC:=E oU qn
def bQ:=L (s (a (a (s (m 5 (a (a oR v17) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def il:=L q3 (m 4 (k 23))
def lS:=L v17 z0
def ch:=G (m 2 (s (m 3 v4) qo)) (a (m 3 (s v17 v0)) v6)
def lT:=L (a z0 z1) v17
def im:=L q3 (m 4 (k 24))
def lU:=L v9 (k 30)
def io:=L (m 4 (a (k 23) z1)) q3
def lV:=L (a (k 30) z1) v9
def fW:=L (a (k 52) z1) v3
def ip:=L (a (k 99) z1) v10
def lW:=L v9 (k 27)
def iq:=L (a (k 27) z1) v9
def ir:=L v9 (k 48)
def lX:=L v10 (k 84)
def er:=L (a (k 53) z1) v3
def fX:=L v3 (k 53)
def lY:=L (a (k 48) z1) v9
def it:=L q1 (s oX v17)
def fY:=L (s qm (m 20 (s oX v17))) (m 2 v9)
def h2:=L z0 (s (a (s (m 2 v4) v7) v6) v17)
def o0:=L (s oX v17) q1
def h3:=L (s qm (m 20 q1)) (m 2 v9)
def h4:=L (s oX v17) z0
def h5:=L (s (s (a (m 5 (a (a oR v17) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def fZ:=L (m (-8) (k 64)) v15
def iu:=L (k 2) q1
def h6:=L qj v16
def dh:=L (m 4 (s (s (a v17 qo) v7) v4)) v18
def o1:=L v18 (k 64)
def o3:=L v18 q0
def iv:=L v18 q7
def f2:=L qh v18
def o4:=L v18 qC
def o5:=L q3 (m 4 z0)
def f3:=L (s v18 (k 64)) v13
def f4:=L (s v18 q0) v14
def o6:=L (s v17 (k 64)) v13
def g0:=L (s v17 q0) v14
def h7:=L (a qj (m 2 v17)) v16
def f5:=L (a qk (m 3 v18)) v15
def h8:=L (m 4 v11) v13
def iw:=L (m 4 v11) v17
def h9:=L (a qj (m 2 v18)) v16
def o8:=L (a qk (m 3 v17)) v15
def o9:=L z0 (s v17 v18)
def oa:=L (s v17 v18) v17
def ob:=L (a v6 v1) (a (a (s (s (a qv (m 3 v0)) (m 4 v2)) v1) v17) v0)
def ix:=L (a qk (m 3 v19)) v15
def oc:=L (m 4 (s (s (a v17 qo) v7) v4)) v19
def ha:=L qh v19
def iy:=L (a qj (m 2 v19)) v16
def oe:=L v19 qC
def b9:Int:=127201260
def ba:Int:=24663864
def bb:Int:=32839320
def bc:Int:=400
def bd:Int:=244089068
def bf:Int:=126184308
def bg:Int:=131912184
def bh:Int:=16356204
def bi:Int:=21985296
def bj:Int:=28741876
def bk:Int:=395736552
def bl:Int:=42061436
def bm:Int:=5452068
def bn:Int:=65955888
def bo:Int:=86225628
def bp:Int:=492460116
def bu:Int:=371453972
def bw:Int:=732267204
def bE:Int:=245367422
def bG:Int:=325084222
def bH:Int:=1114361916
def bI:Int:=11775220
def bJ:Int:=23122084
def bK:Int:=11561042
def bL:Int:=23550440
def bM:Int:=70651320
def bR:=-185723857
def bS:Int:=292161666
def bT:Int:=35325660
def bW:Int:=1200
def bX:Int:=212058478
def bY:Int:=353256600
def bZ:Int:=73991592
def ca:Int:=98517960
def cb:Int:=98767668
def ci:=-228583789
def cj:Int:=1978682760
def ck:Int:=329779440
def cl:Int:=381603780
def cm:Int:=630921540
def cn:Int:=81781020
def cq:Int:=3250842220
def cr:Int:=32977944
def cs:Int:=4126927352
def ct:Int:=431128140
def cu:Int:=5780521
def cw:Int:=117752200
def cx:Int:=2453674220
def cy:Int:=346831260
def cz:Int:=3661336020
def cA:Int:=493838340
def cB:Int:=5003012484
def cC:Int:=568797096
def cD:Int:=9752346660
def cE:Int:=975252666
def cM:Int:=197868276
def cN:Int:=2082227656
def cO:Int:=366133602
def cP:Int:=43112814
def cQ:Int:=490734844
def cR:Int:=49383834
def cS:Int:=5263418172
def cT:Int:=614814131
def cU:Int:=63092154
def cV:Int:=8178102
def cW:Int:=876484998
def d2:=-78119171
def d3:Int:=115610420
def d4:Int:=1412044300
def d5:Int:=1477380348
def d6:Int:=2459256524
def d7:Int:=254375596
def d8:Int:=33308944
def d9:Int:=34683126
def da:Int:=99926832
def dj:Int:=162542111
def dk:Int:=1950469332
def dl:Int:=24691917
def dm:Int:=31800315
def dn:Int:=508751192
def dp:Int:=6165966
def dq:Int:=8209830
def dr:Int:=8230639
def dA:Int:=16488972
def dB:Int:=17662830
def dC:Int:=1844442393
def dD:Int:=210340311
def dE:Int:=21556407
def dF:Int:=302805362
def dG:Int:=31546077
def dH:Int:=369957960
def dI:Int:=4089051
def dJ:Int:=605610724
def dK:Int:=636006300
def dL:Int:=69366252
def dM:Int:=8327236
def dN:Int:=98934138
def dV:Int:=111972205
def dW:Int:=123319320
def dX:Int:=127187798
def dY:Int:=1383413840
def dZ:Int:=1587622173
def e0:Int:=164196600
def e1:Int:=1908018900
def e2:Int:=32922556
def e3:Int:=338604156
def e4:Int:=345853460
def e5:Int:=36995796
def e6:Int:=489320764
def e7:Int:=49258980
def e8:Int:=492589800
def e9:Int:=49963416
def ea:Int:=5256107244
def eb:Int:=528349863
def ec:Int:=5887610
def ed:Int:=644625032
def ee:Int:=975234666
def es:=-156238342
def et:=-2116829564
def eu:Int:=1243992132
def ev:Int:=125329400
def ew:Int:=14794848
def ey:Int:=1502311196
def ez:Int:=1527599052
def eA:Int:=1779984908
def eB:Int:=2116829564
def eC:Int:=3062285516
def eD:Int:=3896814472
def eE:Int:=487626333
def eF:Int:=499634160
def eG:Int:=529207391
def eH:Int:=550282033
def eI:Int:=55212989
def eJ:Int:=7360842720
def eK:Int:=763799526
def eL:Int:=839032407
def f8:Int:=10992648
def f9:Int:=122044534
def fa:Int:=1272350868
def fb:Int:=14370938
def fc:Int:=1509313334
def fd:Int:=15319801
def fe:Int:=166544720
def ff:Int:=183066801
def fg:Int:=185726986
def fh:Int:=21030718
def fi:Int:=2453614240
def fj:Int:=2631315408
def fk:Int:=2726034
def fl:Int:=3356129628
def fm:Int:=539425269
def fo:Int:=56472996
def fp:Int:=567862054
def fq:Int:=61279204
def fr:Int:=650168444
def fs:Int:=65956092
def ft:Int:=682315672
def fu:Int:=7377769572
def fv:Int:=751155598
def fw:Int:=791356472
def g4:=-4571675780
def g5:=-685751367
def g6:Int:=109041360
def g7:Int:=121415311
def g8:Int:=123115029
def g9:Int:=1338287552
def ga:Int:=1378526644
def gb:Int:=1472204532
def gc:Int:=151402681
def gd:Int:=180291411
def gf:Int:=190801890
def gg:Int:=202870432
def gh:Int:=2103403110
def gi:Int:=231220840
def gj:Int:=250658800
def gk:Int:=2638243680
def gl:Int:=3236551614
def gm:Int:=3501087076
def gn:Int:=3750893872
def go:Int:=413404192
def gp:Int:=439705920
def gq:Int:=4881781360
def gr:Int:=5283498630
def gs:Int:=537222452
def gu:Int:=574837520
def gv:Int:=685751367
def gw:Int:=736102266
def gx:Int:=7429079440
def gy:Int:=841228720
def gz:Int:=8917443264
def gA:Int:=899028318
@[reducible] def c0:List FQ.C:=[p [eM,he] [1,1],p [he,eM] [1,1],p [jx,l2] [1,1]]
@[reducible] def c1:List FQ.C:=[p [eZ,hb,ot] [4,1,1],p [eZ,hb,oA] [4,1,1],p [eZ,hb,oH] [4,1,1],p [f,iJ,iT] [2,1,1],p [f,iZ,cc] [2,1,1],p [eM,j6,jd] [2,1,1],p [f,jm,jp] [2,1,1],p [f,jq,cc] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [jt,jy] [1,1],p [jB,jC] [1,1],p [hH,hJ] [1,1],p [hJ,hH] [1,1]]
@[reducible] def c3:List FQ.C:=[p [cH,gO,jM,jT,cI] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [eZ,hS,l7,i0,lf,i8] [8,-4,1,4,4,8],p [eZ,hS,lm,i0,lr,i8] [8,-4,1,4,4,8]]
@[reducible] def c5:List FQ.C:=[p [f,dx,h,eY,lG,lN,lO] [3,2,3,4,1,1,6],p [cH,bD,f1,eY,lZ,o2,o7] [5,3,3,4,1,6,3],p [cH,bD,od,og,oh,iz] [2,1,1,1,-3,1]]
@[reducible] def c6:List FQ.C:=[p [f,oi,eY,oj,ol,om,oo,op] [3,3,4,3,1,2,3,8],p [f,dx,h,eY,oq,os,ou,ov] [3,3,5,6,1,-1,1,9],p [cH,ow,eY,ox,oy,hc,di,iz] [3,1,2,-1,1,3,-5,-1],p [f,hd,oz,f6,oB,iA,oC,D] [20,20,4,16,5,20,4,12]]
@[reducible] def c7:List FQ.C:=[p [f,bD,f1,dz,iB,oD,oE,oF,oG] [1,51,43,2,2,1,4,1,1],p [f,dx,h,dz,g1,f7,iC,g2,oI] [14,6,1,2,2,2,5,-1,1],p [f,dx,h,dz,g1,f7,iC,g2,oJ] [14,6,1,2,2,2,5,-1,1],p [f,dx,h,dz,g1,f7,g2,oK,oL] [14,6,6,2,2,12,-6,1,10],p [f,dx,hd,iD,iE,f6,oM,oN] [12,8,4,4,12,8,-3,12],p [cH,iF,iG,iH,oO,iI,g3,oP] [14,4,12,8,-3,6,6,12],p [f,dx,h,dz,g1,f7,g2,oQ,iK] [56,24,4,8,8,8,-4,-1,20],p [f,dx,hd,iD,iE,f6,iL,iM] [12,8,4,4,12,8,3,12],p [cH,iF,iG,iH,iN,iI,g3,iA] [14,4,12,8,3,6,6,12]]
@[reducible] def c8:List FQ.C:=[p [cH,bD,f1,dz,iB,f7,iO,iP,iQ,hf] [10,14,6,2,2,12,-6,1,10,6],p [f,bD,iR,iS,iU,iV,iW,iX,hf,iY] [14,2,2,12,6,-6,1,6,6,16],p [f,hg,hh,hi,hj,hk,j0,hl,hm,hn] [3,1,3,1,4,4,-1,2,4,1],p [cH,bD,f1,ho,f6,j1,hp,hq,hc,j2] [20,42,42,25,50,-10,15,1,5,2],p [f,hg,hh,hi,hj,hk,j3,hl,hr,hn] [3,1,3,1,4,4,1,2,4,1],p [cH,bD,f1,ho,f6,j4,hp,hq,hc,j5] [20,42,42,25,50,10,15,1,5,2]]
@[reducible] def c9:List FQ.C:=[p [f,bD,fx,fy,fz,ef,hs,fA,ht,br,j7,j8] [21,6,21,55,180,140,-30,3,49,19,12,3],p [cH,gO,dz,hu,ef,j9,hv,hw,ja,jb,cI,jc] [20,192,8,20,40,15,4,40,16,4,192,220],p [f,bD,fx,fy,fz,hx,ef,hs,fA,je,jf,hm] [292,80,292,92,316,80,584,-139,8,8,32,236],p [f,bD,fx,fy,fz,ef,hy,fA,ht,br,jg,jh] [21,6,21,55,180,140,30,3,49,19,12,3],p [cH,gO,dz,hu,ef,ji,hv,hw,jj,jk,cI,jl] [20,192,8,20,40,15,4,40,16,4,192,220],p [f,bD,fx,fy,fz,hx,ef,hy,fA,jn,jo,hr] [292,80,292,92,316,80,584,139,8,8,32,236]]
@[reducible] def c10:List FQ.C:=[p [b2,c,d,f,w,b,j,i,x,db,bs,A,dO,e,b6] [1,dm,295602442,48702717,40799802,g8,100,cu,dM,33047589,44818061,128108669,37065848,dq,dp],p [b2,c,b3,d,M,b,j,i,g,b7,db,fB,dO,eN,jr] [1,dm,dq,122675712,36915146,g8,100,cu,dM,66228092,39801147,121355111,122683711,34933735,dp]]
@[reducible] def c11:List FQ.C:=[p [b2,c,b3,d,h,M,b,j,i,g,A,hz,r,be,o,js] [4,b9,bb,3834369522,15020909550,10207724886,bp,bc,bJ,bE,3098299252,bE,-560848281,ba,bX,bE],p [b2,c,b3,d,M,b,j,bN,x,cX,b7,bs,r,be,gB,hA] [12,cl,ca,2366260976,2161624812,d5,bW,2974368876,da,516412176,431532684,778542012,-1271861185,bZ,bJ,3321200136],p [b2,c,b3,d,h,w,b,j,g,A,r,be,o,fC,hB,cY] [4,b9,bb,1513085266,314519736,820079520,bp,bc,bE,964577208,bR,ba,bX,186855172,bK,e6],p [b2,c,b3,d,h,M,w,b,j,bN,g,A,r,be,o,ju] [4,b9,bb,2407042500,1551261188,e6,28293164,bp,bc,d3,bE,g9,bR,ba,bX,bK],p [b2,c,b3,d,M,w,b,j,bN,g,bs,A,r,be,o,gC] [4,b9,bb,1400191066,258099924,341482078,bp,bc,cy,96114656,149252766,go,bR,ba,62805712,bK],p [b2,c,b3,d,h,M,w,b,j,g,A,r,be,o,fC,hC] [4,b9,bb,2060211240,1088819508,e6,86098374,bp,bc,bE,991456292,bR,ba,bX,173415630,bK],p [b2,c,b3,d,h,M,w,b,j,bN,g,A,r,be,o,jv] [12,cl,ca,5255750360,2572796004,1467962292,778542012,d5,bW,gi,gw,2627537616,-557171571,bZ,636175434,cu],p [b2,c,b3,d,h,M,w,b,j,bN,g,A,r,be,o,jw] [24,763207560,197035920,10973942400,6070475368,2935924584,1557084024,2954760696,2400,gi,gb,5717516912,-1114343142,147983184,fa,cu],p [b2,c,b3,d,f,w,b,j,x,cX,bs,A,r,be,gD,cY] [4,b9,bb,1240214978,88731336,906094636,bp,bc,d8,65870612,278302728,go,bR,ba,bK,cy],p [b2,c,b3,d,M,w,b,j,bN,g,A,r,be,o,gC,jz] [100,3180031500,820983000,34258512820,7945025760,10775843440,12311502900,10000,7178253840,6134185550,13320160120,-4643096425,616596600,5301461950,214399667,74626383],p [b2,c,b3,d,h,M,w,b,j,g,A,r,be,o,gD,hC] [4,b9,bb,1684477375,741988248,373710344,375124424,bp,bc,bE,875845872,bR,ba,bX,cu,cu],p [b2,c,b3,d,h,M,w,b,j,g,A,r,be,o,fC,hD] [4,b9,bb,1539964350,1088819508,e6,86098374,bp,bc,bE,991456292,bR,ba,bX,173415630,bK],p [b2,c,b3,d,h,w,b,j,g,A,r,be,o,eg,gE,cY] [40,1272012600,328393200,16362649155,342369780,10069346920,4924601160,4000,cx,7777220360,-1857238570,246638640,2120584780,46713793,68896627,4426069710],p [b2,c,b3,d,w,b,j,g,A,r,be,o,D,jA,gF,cY] [20,dK,e0,6698348180,5256501800,2462300580,2000,1226837110,2510677640,-928619285,dW,1060292390,1895713920,46713793,11091417,1512327960],p [b2,c,b3,d,M,w,b,j,bN,g,A,r,be,o,D,gC] [4,b9,bb,1250938300,258099924,cQ,bp,bc,cy,bE,go,bR,ba,bX,298505532,bK],p [b2,c,b3,d,h,M,w,b,j,g,A,r,be,o,eg,gG] [44,1399213860,361232520,20754751710,10936520808,5035697144,2854654044,5417061276,4400,2699041642,10559187952,-2042962427,271302504,2332643258,d9,92488336],p [b2,c,b3,d,w,b,j,g,A,r,be,o,eg,D,gH,cY] [500,15900157500,4104915000,151999436350,142402026980,61557514500,50000,30670927750,60011075920,-23215482125,3082983000,26507309750,618370726,52904578160,137793254,54981388240],p [b2,c,b3,d,w,b,j,g,A,r,be,o,eg,D,gI,cY] [520,16536163800,4269111600,160008519360,147436700440,64019815080,52000,31897764860,65277618640,-24144101410,3206302320,27567602140,676175936,49288561920,68896627,56849939960],p [b2,c,b3,d,f,w,b,j,bN,g,r,be,o,D,cZ,gE] [4,b9,bb,1068754948,848966788,1366580716,bp,bc,d3,bE,bR,ba,bX,1614634680,g9,bK],p [b2,c,b3,d,f,w,b,j,bN,g,r,be,o,D,cZ,gF] [4,b9,bb,837534108,386525108,1135359876,bp,bc,d3,bE,bR,ba,bX,dY,875845872,bK],p [b2,c,b3,d,f,w,cd,b,j,g,r,be,o,D,cZ,gG] [4,b9,bb,1068754948,502135528,904139036,cy,bp,bc,bE,bR,ba,bX,dY,g9,bK],p [b2,c,b3,d,f,w,b,j,bN,g,r,be,o,D,cZ,gH] [12,cl,ca,2628212744,1159575324,3406079628,d5,bW,gi,gw,-557171571,bZ,636175434,4150241520,2627537616,cu],p [b2,c,b3,d,f,w,b,j,bN,g,r,be,o,D,cZ,gI] [24,763207560,197035920,5256425488,2781592328,7274600936,2954760696,2400,gi,gb,-1114343142,147983184,fa,8300483040,5717516912,cu],p [b2,c,b3,d,f,b,j,x,r,be,gB,eg,di,hE,J,fD] [300,9540094500,2462949000,41076807490,36924602280,36934508700,30000,2498170800,-13806695555,1849789800,24518744,830300034,103756038000,66056221560,36805113300,151575993420],p [b2,c,b3,d,w,b,j,g,A,r,be,o,dP,D,gE,cY] [60,e1,e8,22558637530,16972572100,7386901740,6000,3680511330,10731554680,-2785857855,dH,3180877170,93427586,887859120,79988044,7339811460],p [b2,c,b3,d,w,b,j,g,A,r,be,o,dP,D,gF,cY] [60,e1,e8,17759354890,18572332980,7386901740,6000,3680511330,7532032920,-2785857855,dH,3180877170,93427586,5687141760,79988044,7339811460],p [b2,c,b3,d,h,M,w,b,j,g,A,r,be,o,dP,gG] [20,dK,e0,9520685865,5444097540,2446603820,1297570020,2462300580,2000,1226837110,4957281460,-928619285,dW,1060292390,17341563,40463647],p [b2,c,b3,d,w,b,j,g,A,r,be,o,dP,D,gH,cY] [380,12084119700,3119735400,111809347270,117624775540,46783711020,38000,23309905090,46103114280,-17643766415,2343067080,20145555410,618370726,39218086240,79988044,46485472580],p [b2,c,b3,d,w,b,j,g,A,r,be,o,dP,D,gI,cY] [200,6360063000,1641966000,59331163040,61907776600,24623005800,20000,12268371100,25106776400,-9286192850,1233193200,10602923900,338087968,18957139200,19997011,24466038200],p [b2,c,b3,d,f,b,j,x,r,be,dP,di,hE,J,fD,g3] [4,b9,bb,548508058,502135528,bp,bc,d8,bR,ba,bK,dY,809272940,cQ,2060243236,182183352],p [b2,c,b3,d,h,M,w,cd,b,j,gJ,bs,A,r,be,hF] [4,b9,bb,2072662486,2060674416,393031036,61279490,56431028,bp,bc,ew,203731242,1321797368,-182975493,ba,dM],p [b2,c,b3,d,M,b,j,bN,g,b7,fE,bs,cF,dQ,o,hA] [12,cl,ca,1556988036,3942025280,d5,bW,3321200136,770726650,38457256,bJ,84879492,-1271861185,bZ,1225729834,3321200136]]
@[reducible] def c12:List FQ.C:=[p [b2,c,b3,d,h,M,w,b,j,bN,g,A,cF,dQ,o,hB] [4,b9,bb,1886795610,1551261188,e6,28293164,bp,bc,d3,bE,g9,bR,ba,bX,bK],p [b2,c,b3,d,M,w,b,j,bN,g,bs,A,cF,dQ,o,gD] [4,b9,bb,1111165016,258099924,341482078,bp,bc,cy,96114656,149252766,go,bR,ba,62805712,bK],p [b2,c,b3,d,h,M,w,b,j,g,A,cF,dQ,o,fC,hD] [4,b9,bb,1539964350,1088819508,e6,86098374,bp,bc,bE,991456292,bR,ba,bX,173415630,bK],p [b2,c,b3,d,M,b,j,bN,x,cX,b7,fE,bs,cF,dQ,eg] [300,9540094500,2462949000,59682201750,31019562568,36934508700,30000,66424002720,1909720944,35637137204,35280499472,24518744,18727987980,-13806695555,1849789800,830300034],p [b2,c,b3,d,M,b,j,bN,x,cX,b7,bs,A,cF,dQ,dP] [4,b9,bb,990205414,e6,bp,bc,809272940,d8,38991528,10698364,259514004,182183352,bR,ba,bK],p [b2,c,b3,d,h,M,w,cd,b,j,gJ,bs,A,cF,dQ,hF] [4,b9,bb,2072662486,2060674416,393031036,61279490,56431028,bp,bc,ew,203731242,1321797368,-182975493,ba,dM],p [b2,c,b3,d,h,M,w,cd,b,j,gJ,bs,A,eO,hG,jD] [36,1144811340,295553880,15914301730,16139498540,6143704192,1192712582,274716644,4432141044,3600,191444284,2125034438,9098225016,1180454221,221974776,16654472],p [b2,c,b3,d,M,w,b,j,x,bs,A,hz,eh,eO,hG,gB] [12,cl,ca,2408611688,2508456072,42439746,d5,bW,da,gw,84790458,cy,2542747158,441561151,bZ,bJ],p [B,l,fF,f,b,z,e,i,x,b7,db,bt,b0,t,hI,ds] [1,dq,142286692,228052258,106063800,17051229,100,cu,dM,12681140,110002571,dm,231153009,264967404,dp,139734940],p [B,f,b,z,e,i,bx,g,bt,b0,t,dc,ei,r,dd,b6] [12,3245589204,832755316,ed,bW,dL,fa,da,cl,1437454264,1571741392,2017256716,99572848,dV,bZ,ca],p [B,l,f,b,z,e,i,bx,g,b7,bt,t,dc,r,dd,cG] [12,ca,3146016356,832755316,ed,bW,dL,1172778020,da,99572848,cl,1472168544,eB,dV,bZ,1537027112],p [B,l,f,b,e,i,bx,g,b7,bt,b0,t,jE,dc,gK,jF] [2,16419660,578054812,165651929,200,bK,168603627,16654472,43454851,63600630,229311809,325939553,80578129,325945551,31763450,12331932],p [B,c,d,f,jG,b,e,i,x,db,fG,de,hK,y,jH,gL] [9,286202835,1104126408,448262862,43543995,1108035261,900,52024689,74945124,456844953,323654223,244099133,1068142304,721054674,73888470,55493694],p [B,c,l,h,bD,z,e,i,x,t,y,ej,eP,hL,J,jI] [4,b9,bb,1735152016,164500636,656960752,bc,bJ,d8,490722848,320468744,-73197367,ba,1147695596,cQ,1326257224],p [B,c,l,d,f,b,e,i,x,y,ej,eP,hL,J,D,jJ] [4,b9,bb,490722848,987699292,bp,bc,bJ,d8,320468744,91042821,ba,cQ,cQ,dY,ed],p [B,c,h,bD,z,e,i,t,y,dt,b1,cv,gM,J,gN,jK] [8,254402520,11504173204,1476696868,2461617100,800,46244168,4424532484,640937488,-433318633,65678640,49327728,3443086788,848233912,66617888,6095601236],p [B,c,f,b,z,e,i,t,y,dt,b1,cv,gM,J,gN,jL] [5,159001575,2360957193,515086108,100489037,500,28902605,1327311152,400585930,88681267,41049150,30829830,713907592,530146195,41636180,504314179],p [B,c,d,f,b,z,e,i,x,t,y,ek,b6,gP,hM,J] [12,cl,2017256716,3245589204,832755316,ed,bW,dL,da,1571741392,961406232,dV,ca,bZ,eB,gb]]
@[reducible] def c13:List FQ.C:=[p [U,c,d,f,w,b,z,j,i,x,cX,bs,dO,e,b6,cd,ce] [6,cO,1525486699,861954780,523107887,dF,d7,cM,bT,cR,125311400,eH,156238342,cU,cP,cV,cr],p [U,c,d,f,w,b,z,i,x,cX,bs,dO,e,b6,cd,b0,du] [6,cO,1525486699,861954780,523107887,dF,d7,bT,cR,125311400,eH,156238342,cU,cP,cV,cM,cr],p [U,c,V,l,d,h,M,w,b,j,g,fE,A,cF,bv,o,du] [12,bw,bf,bo,4889689308,5178136600,3535709548,537478932,bH,bk,1116555306,bL,2939279976,-567999167,bh,1582998198,bn],p [U,c,V,d,M,b,j,i,bx,g,db,dO,eN,eQ,b1,I,D] [1,61022267,10515359,162534111,35239190,92863493,32978046,ec,18893035,dr,dX,dj,40635529,1363017,7185469,5496324,317771885],p [U,c,V,d,f,b,j,i,x,eN,eQ,b1,I,di,jN,J,jO] [2,f9,fh,325068222,508981438,fg,fs,bI,16461278,81271058,fk,fb,f8,706022150,289729909,bG,cT],p [U,c,V,d,f,b,j,i,x,fB,eN,eQ,b1,I,di,J,jP] [1,61022267,10515359,162534111,127302921,92863493,32978046,ec,dr,dX,40635529,1363017,7185469,5496324,-63906632,dj,dj],p [U,c,V,l,d,M,b,i,g,b7,db,fB,dO,eN,eQ,b0,du] [3,ff,dG,dE,487602333,105717570,278590479,dB,dl,355557955,82684544,298878850,eE,121906587,dI,dN,dA],p [U,c,V,l,d,M,b,j,i,g,b7,db,fB,dO,eQ,jQ,jR] [3,ff,dG,dE,487602333,105717570,278590479,dN,dB,dl,355557955,82684544,298878850,eE,dI,121906587,dA],p [B,l,d,f,h,ce,b,z,e,i,x,bO,bt,b0,gQ,hI,jS] [60,e8,eJ,4135579932,eC,eD,2046947016,5339954724,6000,cy,eF,cx,e1,9801965124,508401927,dH,6350488692],p [B,l,fF,f,b,e,x,bU,b7,bO,bt,t,dc,ei,eR,hN,b5] [4,bb,220099208,1209837852,bp,bc,d8,bJ,421368592,bJ,b9,938923164,193267484,204979024,922090040,116357605,ba],p [B,l,fF,f,b,e,x,bU,b7,bO,bt,t,dc,ei,eR,bF,dd] [4,bb,220099208,1209837852,bp,bc,d8,bJ,421368592,bJ,b9,938923164,193267484,204979024,922090040,116357605,ba],p [B,c,d,b,z,e,i,bx,g,b7,b0,t,de,b1,jU,hO,fH] [6,gf,402621191,eb,dD,600,d9,183767819,e9,452407615,1636126448,333463081,dV,e7,eG,e5,eG],p [B,c,d,b,z,e,i,bx,g,b7,b0,t,de,jV,b6,hP,fH] [6,gf,402621191,eb,dD,600,d9,183767819,e9,452407615,1636126448,333463081,dV,eG,e7,e5,eG],p [B,c,d,b,z,e,i,bx,g,b7,b0,t,de,jW,hQ,gL,fH] [6,gf,402621191,eb,dD,600,d9,183767819,e9,452407615,1636126448,333463081,dV,eG,e7,e5,eG],p [B,d,f,b,z,e,i,x,fG,bt,t,de,hK,jX,cG,jY,fH] [6,689955402,82536702,eb,dD,600,d9,e9,368051133,gf,46128870,dV,369870913,e7,351084246,e5,160246368],p [B,c,l,h,ce,bD,z,e,i,x,bO,b0,t,hR,b4,cF,jZ] [12,cl,ca,5696190892,1230808550,493501908,1970882256,bW,dL,da,cQ,2481680556,1472168544,2257228278,-1721543394,775100817,bZ],p [B,c,l,h,ce,bD,z,e,i,x,bO,b0,t,b4,ej,eP,l0] [12,cl,ca,5696190892,3488036828,493501908,1970882256,bW,dL,da,cQ,6996137112,1472168544,-3978771672,775100817,bZ,4514456556],p [B,c,l,f,b,z,e,i,x,b0,t,b4,ej,eP,J,di,l1] [20,dK,e0,3832140884,ft,eA,2000,d3,fe,fj,fi,et,fm,dW,cx,-2656484672,et],p [B,c,l,d,f,h,b,z,e,i,bx,b0,b4,ej,eP,fI,gR] [20,dK,e0,fi,ga,gg,ft,eA,2000,d3,cx,fj,et,fm,dW,fe,eB],p [B,c,h,ce,bD,e,i,x,bO,b0,hT,b4,dt,b1,cv,l3,l4] [24,763207560,1561943096,1962903388,1485717528,2400,138732504,199853664,981469688,8406411912,2220239112,-5164612188,1282350195,197035920,147983184,5164576200,2371645044],p [B,c,d,f,b,e,i,x,t,b4,y,dt,b1,cv,gM,J,l5] [4,b9,887293916,2371113132,bp,bc,bJ,d8,dY,ed,1609718808,-70113437,bb,ba,eA,cQ,ed],p [B,c,d,f,h,b,z,e,i,x,b0,b4,dt,b1,cv,J,l6] [20,dK,fi,ga,gg,ft,eA,2000,d3,fe,fj,et,fm,e0,dW,cx,eB],p [B,c,fF,h,bD,z,e,x,bU,b0,t,b4,dt,b1,cv,J,hU] [4,b9,4086628188,3671536560,1295489192,1787949308,bc,d8,bJ,4098167056,135593152,-2209317900,777617049,bb,ba,cQ,2232439984],p [B,c,d,f,h,b,z,e,i,bx,b0,b4,dt,b1,cv,fI,gR] [20,dK,fi,ga,gg,ft,eA,2000,d3,cx,fj,et,fm,e0,dW,fe,eB],p [B,c,d,f,h,b,z,e,i,bx,b0,b4,ek,b6,gP,fI,gR] [20,dK,fi,ga,gg,ft,eA,2000,d3,cx,fj,et,fm,e0,dW,fe,eB],p [B,c,l,e,co,b4,y,bF,bv,bP,bz,gS,br,D,J,fJ,cc] [3,95400945,24629490,300,647504860,2029222395,1708776908,352315668,18497898,17341563,1102254811,44384544,1296890314,1037560380,283404591,505259841,369345087],p [B,c,l,b,e,co,b4,y,bF,bv,bP,bz,gS,br,D,J,cI] [4,b9,bb,673679788,bc,638779884,2031950072,1829249352,301334277,ba,bJ,1245113152,59179392,1504627156,dY,377872788,181219672],p [B,c,l,f,ce,b,e,y,cJ,bv,bP,bz,gS,br,D,J,el] [4,b9,bb,2097559324,d3,bp,bc,320468744,206653241,ba,bJ,606333268,59179392,634626432,dY,377872788,2031950072],p [B,c,l,e,co,b4,y,bF,bv,bP,bz,br,D,J,hV,l8,cc] [84,2671226460,689625720,8400,50466765904,163933313352,132729406712,26538413457,517941144,2506603128,73304961352,58544361796,29051690640,3893249820,9326924688,2021039364,10341662436],p [B,c,l,e,bU,co,b4,y,bF,bv,bz,hW,br,D,J,cc,eM] [12,cl,ca,bW,dL,898967956,2766270120,2898074648,349072815,bZ,2440502752,da,3773974780,4150241520,fa,d5,406779456],p [B,c,l,e,t,co,b4,y,bF,bv,hW,br,D,J,hX,cc,hY] [12,cl,ca,bW,2116793576,ed,1933875096,2250656296,dD,bZ,da,gb,2033447944,fa,dL,d5,4623396704],p [B,c,l,b,e,b4,y,cJ,bv,bP,bz,br,D,J,hV,cI,eS] [1,dm,dq,647504860,100,28902605,137922396,44437659,dp,cu,151583317,216461818,e4,94468197,ew,524389831,479084913]]
@[reducible] def c14:List FQ.C:=[p [B,c,l,e,bU,b4,y,cJ,bv,bz,br,D,J,hZ,eS,l9,cc] [124,3943239060,1018018920,12400,1480159408,1480159408,12894849880,3932447007,764579784,16692567696,28945029044,42885829040,15212780164,1032577264,36265129480,763374804,15266263596],p [B,c,l,b,e,b4,y,cJ,bv,bP,bz,br,D,J,eS,cI,la] [1,dm,dq,647504860,100,28902605,137922396,44437659,dp,cu,151583317,216461818,e4,64878501,479084913,524389831,ew],p [B,c,l,b,e,bU,b4,y,cJ,bv,bz,br,D,J,eS,cI,lb] [1,dm,dq,190843701,100,cu,cu,91678228,27096096,dp,128461233,239583902,e4,122683711,224741989,67728672,dM],p [B,c,l,e,bU,co,b4,y,bF,bv,bz,br,D,J,hZ,i1,cc] [252,8013679380,2068877160,25200,1253301564,18132564740,55650995784,58961263480,6923749659,1553823432,50301405728,78711097772,87155071920,30916295172,2098463472,203389728,31024987308],p [B,c,l,b,e,b4,y,cJ,bv,bP,bz,br,D,J,eS,i1,cI] [1,dm,dq,469966684,100,10409045,100935276,30567489,dp,2081809,133089757,234955378,e4,101865621,275655753,3698712,346851655],p [B,c,l,b,e,bU,t,b4,y,cJ,bv,bP,D,J,i2,lc,el] [1624,51643711560,13332763920,199938807096,162400,40793168132,298852649620,99619173332,329348656728,111677765325,10013528784,11765201040,262813369420,81586336264,43170803068,33537372896,1357528669644],p [B,c,l,h,b,e,t,b4,cK,y,bF,bv,bP,J,fJ,ld,dv] [3,95400945,24629490,769135867,369345087,300,1806696247,86707815,675973148,3117659780,711653458,18497898,17341563,283404591,1942611001,44384544,870608651],p [B,c,l,h,b,e,bU,t,b4,cK,y,bF,bv,bP,J,fJ,dv] [3,95400945,24629490,110765131,369345087,300,11096136,1148325511,42323271,368980052,1800918308,361200496,18497898,6245427,305596863,895875505,652384643],p [B,c,l,b,e,bU,t,b4,y,cJ,bv,bP,df,D,J,i2,el] [128,4070440320,1050858240,15758723712,12800,2327228132,27747060252,3659585892,17574171592,5658059691,789243648,266471552,8384343224,16522182628,13038799488,1853792996,60883445836],p [B,c,l,h,b,e,t,b4,cK,y,bF,bv,bP,df,J,lg,fJ] [8,254402520,65678640,6094499740,984920232,800,8861327420,83272360,2327228132,10116394736,2664495253,49327728,16654472,3142153100,814924968,29589696,9430894636],p [B,c,l,d,f,b,e,bU,b4,y,cJ,bv,bP,df,D,J,el] [1,dm,dq,231256666,232191583,g8,100,3698712,14107757,108332700,33341523,dp,2081809,94468197,e4,101865621,316341585],p [B,c,l,M,b,e,bU,bx,b4,cK,y,bF,bv,bP,D,dv,lh] [4,b9,bb,336600008,bp,bc,ew,407462484,56431028,253073268,1445623872,182975493,ba,dM,1046813832,630946056,1053300412],p [B,c,l,d,f,b,e,bU,bx,b4,y,cJ,bv,bP,D,el,dv] [1,dm,dq,136788469,232191583,g8,100,3698712,101865621,14107757,108332700,33341523,dp,2081809,e4,316341585,94468197],p [B,c,l,b,e,g,b4,y,bF,bv,o,i3,gT,bz,br,D,li] [72,2289622680,591107760,8864282088,7200,4416613596,7945839413,21660116218,2119727516,443949552,3817052604,7088153763,85768565,23009318790,37215328445,17813295357,244660382],p [B,c,l,f,b,e,g,t,b4,y,bF,bv,o,i4,i3,gT,df] [4,b9,bb,1410666627,bp,bc,bE,1225119593,611338566,1543145876,185723857,ba,bX,337433899,158294247,bK,755242150],p [B,c,l,f,ce,e,g,b4,y,cJ,bv,o,hU,i5,D,cc,el] [8,254402520,65678640,2970636984,14152580,800,cQ,-273654588,93628312,373180001,49327728,424116956,28281168,bJ,3257550528,984920232,2978510860],p [B,c,l,d,h,b,e,g,t,co,b4,y,bF,bv,o,i6,i7] [4,b9,bb,553677300,549818292,bp,bc,bE,1933232132,811789220,2291464076,1656240016,301334277,ba,bX,259514004,bJ],p [B,c,l,d,f,b,e,bU,bO,t,co,b4,cf,y,dd,dw,bP] [4,b9,bb,156137404,350247648,bp,bc,ew,135820828,822668484,431652012,1215566236,106231132,1024993168,ba,182975493,dM],p [B,c,l,d,h,b,e,g,t,b4,cf,y,dd,dw,o,i4,gT] [12,cl,ca,736148540,1895773396,d5,bW,gw,4077716,1078773548,1510484300,3118953328,bZ,557171571,636175434,731942288,d9],p [B,c,l,f,b,e,g,b7,t,b4,cf,cK,y,dd,dw,o,i5] [12,cl,ca,42486020,d5,bW,664738194,142728144,1510448312,-346831260,797681896,712802404,3118953328,bZ,557171571,564811362,d9],p [B,c,l,d,h,b,e,g,t,co,b4,y,dd,dw,o,i6,i7] [4,b9,bb,553677300,549818292,bp,bc,bE,1933232132,811789220,2291464076,1656240016,ba,301334277,bX,259514004,bJ],p [B,l,d,f,h,ce,b,z,e,i,x,bO,co,cf,i9,eT,cv] [6,e7,837838599,419688720,355274366,59895559,eb,dD,600,d9,e9,bE,101754327,335916615,-117116082,-190801890,e5],p [B,l,d,f,h,ce,b,z,e,i,x,bO,b4,dR,dS,cv,lj] [60,e8,eJ,4135579932,eC,eD,2046947016,5339954724,6000,cy,eF,cx,-6350488692,-9165958824,dK,dH,1618275807],p [B,d,f,h,ce,b,z,e,i,x,bO,co,cf,dR,dS,cv,b1] [6,837838599,419688720,355274366,59895559,eb,dD,600,d9,e9,bE,101754327,335916615,-53515452,63600630,e5,e7],p [B,l,d,b,e,x,bU,cX,bO,t,co,b4,cf,dR,dS,cv,lk] [12,ca,111852272,d5,bW,da,dL,61698666,511301066,2395460870,965778346,2455400224,310869896,1754690776,b9,bZ,349072815],p [B,l,d,f,h,b,z,e,i,x,bO,bt,co,b4,cf,eU,cv] [6,e7,777943040,479584279,834438838,eb,dD,600,d9,e9,bE,73685808,41858768,-119791118,455707733,117116082,e5]]
@[reducible] def c15:List FQ.C:=[p [U,c,V,l,d,h,M,b,j,i,g,A,fK,r,b5,I,o,ll] [4,bd,bl,bj,4734814078,19576552386,13469409862,bu,bg,bL,bG,3759593412,bG,-761000033,bm,bi,bS,bG],p [U,c,V,l,d,M,b,j,cL,x,cX,b7,bs,r,b5,I,gU,ln] [12,bw,bf,bo,3312153664,1722325668,bH,bk,2586023376,cb,563301900,25822968,eu,-1302819161,bh,bn,bL,2939279976],p [U,c,V,l,d,h,w,b,j,g,A,r,b5,I,o,gV,lo,cg] [4,bd,bl,bj,1703424980,341276172,745941978,bu,bg,bG,994412436,ci,bm,bi,bS,110425978,bI,e3],p [U,c,V,l,d,h,M,w,b,j,cL,g,A,r,b5,I,o,ia] [4,bd,bl,bj,2454161836,1121584240,e3,179159644,bu,bg,cw,bG,1215264392,ci,bm,bi,bS,bI],p [U,c,V,l,d,h,M,w,b,j,cL,g,A,r,b5,I,o,lp] [4,bd,bl,bj,1747648636,415071040,e3,414664044,bu,bg,cw,bG,744255592,ci,bm,bi,bS,bI],p [U,c,V,l,d,h,M,w,b,j,g,A,r,b5,I,o,gV,ib] [4,bd,bl,bj,2100905236,650575440,e3,238035744,bu,bg,bG,862007792,ci,bm,bi,bS,176628300,bI],p [U,c,V,l,d,h,M,w,b,j,cL,g,A,r,b5,I,o,lq] [12,bw,bf,bo,5360698108,1245213120,1015812468,eu,bH,bk,235504400,cE,2232766776,g5,bh,bn,cW,ec],p [U,c,V,l,d,h,M,w,b,j,cL,g,A,r,b5,I,o,ls] [12,bw,bf,bo,5596202508,1716221920,1015812468,eu,bH,bk,cw,cE,2468271176,g5,bh,bn,cW,2943805],p [U,c,V,l,d,w,b,j,g,A,eh,r,b5,I,o,em,cg,fL] [40,2440890680,420614360,287418760,17590003545,8563679560,3714539720,1319121840,cq,7685613610,49991190,-2285837890,54520680,219852960,2921616660,eI,2281781780,62539211],p [U,c,V,l,d,w,b,j,g,bs,A,r,b5,I,o,em,cg,fM] [40,2440890680,420614360,287418760,15713827215,7988278640,3714539720,1319121840,1424657080,1826185140,5234036360,-2285837890,54520680,219852960,1095431520,eI,2281781780,62539211],p [U,c,V,l,d,w,b,j,g,bs,A,r,b5,I,o,em,cg,fN] [80,gq,gy,gu,31114958375,14725773060,gx,gk,2849314160,3652370280,10468072720,g4,g6,gp,2190863040,172965189,3312779340,62539211],p [U,c,V,l,d,w,b,j,g,bs,A,r,b5,I,o,em,cg,fO] [260,15865789420,2733993340,1868221940,102608920980,50047634830,24144508180,8574291960,8009486800,13120987630,32770452120,-14857946285,354384420,1429044240,5869520660,390154034,14206189460,62539211],p [U,c,V,l,d,w,b,j,g,bs,A,r,b5,I,o,em,cg,fP] [80,gq,gy,gu,31338312700,15619190360,gx,gk,2849314160,3652370280,10468072720,g4,g6,gp,2190863040,128294324,4206196640,8934173],p [U,c,V,l,d,M,b,j,cL,g,bs,A,eh,r,b5,I,o,ia] [4,bd,bl,bj,1893369716,e3,bu,bg,cw,145924578,179159644,475312628,739951764,ci,bm,bi,113002022,bI],p [U,c,V,l,d,h,M,w,b,j,g,A,r,b5,I,o,em,ib] [4,bd,bl,bj,1718210586,297318840,220851956,532416244,bu,bg,bG,744255592,ci,bm,bi,bS,ec,ec],p [U,c,V,l,d,h,M,w,b,j,g,A,r,b5,I,o,gV,lu] [4,bd,bl,bj,1571020336,650575440,e3,238035744,bu,bg,bG,862007792,ci,bm,bi,bS,176628300,bI],p [U,c,V,l,d,h,w,b,j,g,A,r,b5,I,o,en,fL,cg] [80,gq,gy,gu,39973093535,3512744100,17127359120,gx,gk,6501684440,17679729160,g4,g6,gp,5843233320,eI,gd,6219953230],p [U,c,V,l,d,w,b,j,g,A,r,b5,I,o,en,D,fM,cg] [80,gq,gy,gu,29155608875,20733187340,gx,gk,6501684440,10468072720,g4,g6,gp,5843233320,eI,7304740560,gd,6219953230],p [U,c,V,l,d,h,M,w,b,j,g,A,r,b5,I,o,en,fN] [44,2684979748,462675796,316160636,21167046296,6096560040,3371389116,4561304484,4085993692,1451034024,3575926442,9128829112,-2514421679,59972748,241838256,3213778326,bT,94201760],p [U,c,V,l,d,w,b,j,g,A,r,b5,I,o,en,D,fO,cg] [500,30511133500,5257679500,3592734500,181095734150,128680963820,46431746500,16489023000,40635527750,61819626280,-28572973625,681508500,2748162000,36520208250,390154034,52866284940,gd,38423979160],p [U,c,V,l,d,w,b,j,g,A,r,b5,I,o,en,D,fP,cg] [1040,63463157680,10935973360,7472887760,381727286540,265925607200,96578032720,34297167840,84521897720,136084945360,-59431785140,1417537680,5716176960,75962033160,898060268,94961627280,gd,79056477880],p [U,c,V,l,d,f,w,b,j,cL,g,r,b5,I,o,D,cZ,fL] [4,bd,bl,bj,1238897444,876660236,1394424036,bu,bg,cw,bG,ci,bm,bi,bS,1647548700,1215264392,bI],p [U,c,V,l,d,f,w,b,j,cL,g,r,b5,I,o,D,cZ,fM] [4,bd,bl,bj,1003393044,405651436,1158919636,bu,bg,cw,bG,ci,bm,bi,bS,d4,744255592,bI],p [U,c,V,l,d,f,w,eV,b,j,g,r,b5,I,o,D,cZ,fN] [4,bd,bl,bj,1238897444,523403636,923415236,bY,bu,bg,bG,ci,bm,bi,bS,d4,1215264392,bI],p [U,c,V,l,d,f,w,b,j,cL,g,r,b5,I,o,D,cZ,fO] [12,bw,bf,bo,3127931332,1216954308,3476758908,bH,bk,235504400,cE,g5,bh,bn,cW,4236132900,2232766776,ec],p [U,c,V,l,d,f,w,b,j,cL,g,r,b5,I,o,D,cZ,fP] [12,bw,bf,bo,3127931332,1452458708,3712263308,bH,bk,cw,cE,g5,bh,bn,cW,4236132900,2468271176,2943805],p [U,c,V,l,d,f,b,j,x,r,b5,I,gU,en,di,ic,J,fD] [300,18306680100,3154607700,2155640700,52928738290,36288842580,27859047900,9893413800,2469191700,-16649379155,408905100,1648897200,98881004,734819994,105903322500,57302384460,48762633300,145704572220],p [U,c,V,l,d,h,w,b,j,g,A,r,b5,I,o,eo,fL,cg] [60,cz,cm,ct,28806544135,1806363240,13949779120,5571809580,cj,4876263330,12707666980,-3428756835,cn,ck,4382424990,eI,g7,5079062340],p [U,c,V,l,d,w,b,j,g,A,r,b5,I,o,eo,D,fM,cg] [60,cz,cm,ct,21521625475,16378085340,5571809580,cj,4876263330,7851054540,-3428756835,cn,ck,4382424990,eI,5478555420,g7,5079062340],p [U,c,V,l,d,M,w,b,j,cL,g,A,r,b5,I,o,D,lv] [4,bd,bl,bj,1276639836,103099756,fr,bu,bg,bY,bG,273246792,ci,bm,bi,bS,762450960,bI],p [U,c,V,l,d,h,M,w,b,j,g,A,r,b5,I,o,eo,fN] [4,bd,bl,bj,1941939766,650575440,e3,414664044,bu,bg,bG,862007792,ci,bm,bi,bS,3532566,8242654],p [U,c,V,l,d,w,b,j,g,A,r,b5,I,o,eo,D,fO,cg] [380,23188461460,3995836420,2730478220,135291833750,103727873820,35288127340,12531657480,30883001090,47295039200,-21715459955,517946460,2088603120,27755358270,390154034,39554130100,g7,32167394820]]
@[reducible] def c16:List FQ.C:=[p [U,c,V,l,d,w,b,j,g,A,r,b5,I,o,eo,D,fP,cg] [800,48817813600,8412287200,5748375200,287764441740,218374471200,74290794400,26382436800,65016844400,104680727200,-45716757800,1090413600,4397059200,58432333200,898060268,73047405600,g7,67720831200],p [U,c,V,l,d,f,b,j,x,r,b5,I,eo,di,ic,J,fD,g3] [4,bd,bl,bj,709012544,523403636,bu,bg,e2,ci,bm,bi,bI,d4,824265400,fr,2100937236,37742392],p [U,c,V,l,d,h,eV,b,j,bs,A,fK,r,b5,I,fQ,lw,lx] [4,bd,bl,bj,3095432284,3243042980,73026409,bu,bg,268611226,2058932414,44725791,-402987590,bm,bi,bL,fq,226606404],p [U,c,V,l,d,f,w,eV,b,j,eW,bs,A,b5,I,D,fQ,ly] [4,bd,bl,bj,1281857287,646802897,140345433,fo,bu,bg,fd,283931027,291316820,bm,bi,261548606,dr,895110324],p [U,c,V,l,d,h,M,w,eV,b,j,eW,bs,A,r,b5,I,lz] [4,bd,bl,bj,1757205022,1258449212,503457236,263805018,bL,bu,bg,bL,bS,fw,-157932469,bm,bi,e2],p [U,c,V,l,d,M,w,b,eW,fE,bs,A,fK,eh,r,b5,b0,du] [24,1464534408,252368616,172451256,6389273102,3728578370,1174061712,2228723832,116610723,dr,1999889166,371954549,116610723,4340498173,-980517370,32712408,791473104,131911776],p [U,c,V,l,d,h,M,w,eV,b,j,eW,bs,A,cF,bv,fQ,du] [4,bd,bl,bj,2176967611,1776979469,248307427,140345433,fo,bu,bg,fd,283931027,1186427144,-223777581,bm,dr,bi],p [U,c,V,l,d,M,w,b,j,eW,bs,A,fK,eh,eO,dd,fQ,du] [8,488178136,84122872,57483752,2576955753,496614854,506582850,742907944,263824368,30639602,fp,595874819,112945992,1551087485,447555162,10904136,16461278,43970592],p [U,c,V,l,d,M,w,b,j,x,lA,bs,A,eh,eO,dd,gU,du] [12,bw,bf,bo,2971808548,2075582268,92111166,bH,bk,cb,bY,445367766,458279250,2481000726,567999167,bh,bL,bn],p [q,b1,N,f,M,b,z,e,i,x,b7,db,bt,b0,t,fR,ds,ie] [1,10515359,7185469,282417537,155117616,92863488,5,32978046,ec,dr,35354328,127187783,61022267,227782634,162539111,1363017,162542116,5496324],p [q,b1,N,f,h,b,z,e,i,g,b7,bt,b0,t,fR,ds,lB,W] [12,bf,bo,ez,ey,dJ,dn,bk,bM,cb,1752969996,bw,gn,dk,bh,d6,127187783,bn],p [q,b1,f,b,z,e,i,bx,g,b7,bt,b0,t,r,cp,cd,W,ds] [12,bf,ez,dJ,dn,bk,bM,ey,cb,gj,bw,gn,dk,d2,bh,bo,bn,d6],p [q,b1,N,f,b,z,e,i,bx,g,b7,t,r,cp,cG,ds,eT,W] [12,bf,bo,ez,dJ,dn,bk,bM,ey,cb,gj,dk,d2,bh,gn,d6,-732267204,bn],p [q,b1,N,f,b,z,e,i,bx,g,b7,t,r,cp,ds,dR,dS,W] [12,bf,bo,ez,dJ,dn,bk,bM,ey,cb,gj,dk,d2,bh,d6,-3506804804,bd,bn],p [q,b1,N,f,b,z,e,i,bx,g,b7,t,r,cp,ds,gW,eU,W] [12,bf,bo,ez,dJ,dn,bk,bM,ey,cb,gj,dk,d2,bh,d6,3018626668,bw,bn],p [q,N,f,h,b,z,e,i,g,b7,bt,b0,t,gK,gX,b6,W,ds] [12,bo,ez,ey,dJ,dn,bk,bM,cb,1752969996,bw,gn,dk,127187783,bh,bf,bn,d6],p [q,c,d,f,w,b,z,e,i,x,eX,t,bA,y,lC,lD,dg,ig] [3,ff,424961633,571752261,dX,gc,dX,dN,dB,dl,eE,eH,d2,474971595,dG,dE,dI,dA],p [q,c,b1,d,f,b,z,e,i,x,t,y,ek,cd,gY,ep,hM,J] [12,bw,bf,2208597724,4237514376,dJ,dn,bk,bM,cb,2201128132,1899886380,d2,bo,bh,bn,d6,1950505332],p [q,c,b1,d,f,b,z,e,i,b7,y,ek,cd,gY,ep,ih,fI,lE] [12,bw,bf,dk,2036386244,dJ,dn,bk,bM,2201128132,1899886380,d2,bo,bh,bn,250622800,cb,d6],p [B,c,d,f,h,ce,b,z,e,i,x,bO,b0,de,b1,lF,hO,fS] [60,e1,eJ,gA,eC,eD,gr,gh,6000,cy,eF,cx,7893946224,gl,e8,dZ,dH,dZ],p [B,c,d,f,h,ce,b,z,e,i,x,bO,b0,de,lH,b6,hP,fS] [60,e1,eJ,gA,eC,eD,gr,gh,6000,cy,eF,cx,7893946224,gl,dZ,e8,dH,dZ],p [B,c,d,f,h,ce,b,z,e,i,x,bO,b0,de,lI,hQ,gL,fS] [60,e1,eJ,gA,eC,eD,gr,gh,6000,cy,eF,cx,7893946224,gl,dZ,e8,dH,dZ],p [B,d,f,h,ce,b,z,e,i,x,bO,bt,de,b1,lJ,cG,lK,fS] [60,eJ,gA,eC,eD,gr,gh,6000,cy,eF,cx,e1,gl,14841507,477748293,9801965124,dH,dZ],p [B,c,f,bD,e,i,x,lL,lM,b0,hT,b4,ek,b6,gP,ii,dv,J] [4,b9,96745568,199246804,bc,bJ,d8,47081888,47081888,465401952,e4,-392935348,102813293,bb,ba,836576308,887293916,cQ]]
@[reducible] def c17:List FQ.C:=[p [q,b1,N,f,h,b,z,e,i,x,cX,bq,bt,b0,t,gQ,fR,dT,ie] [20,210307180,143709380,5005254944,5320500556,189599032,1667670828,659560920,cw,164612780,cs,d6,1220445340,2972481088,3250782220,197896449,27260340,d6,109926480],p [q,b1,N,f,h,bB,b,z,e,i,x,bq,bt,b0,t,gQ,fR,dT,W] [60,cm,ct,15015764832,11834574316,cs,cC,cB,cj,bY,cA,cq,cz,gz,cD,593689347,cn,fu,ck],p [q,b1,d,f,h,bB,b,z,e,i,x,bq,bt,b0,r,cp,cd,W,dT] [60,cm,cD,cS,cN,cs,cC,cB,cj,bY,cA,cq,cz,gz,eL,cn,ct,ck,fu],p [q,b1,N,d,f,h,bB,b,z,e,i,x,bq,r,cp,cG,dT,eT,W] [60,cm,ct,cD,cS,cN,cs,cC,cB,cj,bY,cA,cq,eL,cn,gz,fu,-3661336020,ck],p [q,b1,N,d,f,h,bB,b,z,e,i,x,bq,r,cp,dT,dR,dS,W] [60,cm,ct,cD,cS,cN,cs,cC,cB,cj,bY,cA,cq,eL,cn,fu,-7696997924,1220445340,ck],p [q,b1,N,d,f,h,bB,b,z,e,i,x,bq,r,cp,dT,gW,eU,W] [60,cm,ct,cD,cS,cN,cs,cC,cB,cj,bY,cA,cq,eL,cn,fu,ea,cz,ck],p [q,N,f,h,b,z,e,i,g,bq,bt,b0,t,dc,gK,gX,b6,W,dT] [12,bo,3597306688,1112762308,410836280,703525636,bk,bM,cb,584323332,bw,1486411792,dk,1485384304,29800561,bh,bf,bn,584323332],p [q,b1,N,f,M,b,e,bV,g,b7,bq,bt,t,dc,ei,eR,gX,eO,W] [4,bl,bj,1162721084,34354672,bu,bg,bL,e2,513672012,bL,bd,840467176,389206392,166760292,fw,bm,174288673,bi],p [q,b1,N,f,b,e,x,bV,g,b7,bq,bt,t,dc,ei,eR,hN,I,W] [4,bl,bj,1128366412,bu,bg,17177336,bL,15745220,548026684,bL,bd,840467176,389206392,166760292,fw,157932469,bm,bi],p [q,b1,N,f,b,e,x,bV,g,b7,bq,bt,t,dc,ei,eR,bF,cp,W] [4,bl,bj,1128366412,bu,bg,17177336,bL,15745220,548026684,bL,bd,840467176,389206392,166760292,fw,157932469,bm,bi],p [q,c,f,b,z,e,i,bx,g,b7,b0,t,bA,b6,f0,ij,gZ,d0,ep] [6,cO,eK,dF,d7,cM,bT,fv,cR,ev,fc,ee,es,cU,cP,cT,cV,cT,cr],p [q,c,f,b,z,e,i,bx,g,b7,b0,t,bA,b6,f0,gZ,d0,ij,ep] [6,cO,eK,dF,d7,cM,bT,fv,cR,ev,fc,ee,es,cU,cP,cV,cT,cT,cr],p [q,c,f,b,z,e,i,bx,g,b7,b0,t,bA,ik,d1,cd,h0,d0,fT] [6,cO,eK,dF,d7,cM,bT,fv,cR,ev,fc,ee,es,cT,cU,cP,cV,cT,cr],p [q,c,f,b,z,e,i,bx,g,b7,b0,t,bA,d1,cd,h0,d0,ik,fT] [6,cO,eK,dF,d7,cM,bT,fv,cR,ev,fc,ee,es,cU,cP,cV,cT,cT,cr],p [q,c,h,b,z,e,i,bx,g,t,bA,y,d1,dU,dg,d0,fU,dy,lP] [3,ff,446534984,24102760,254487719,dN,dB,438242499,dl,487617333,-205419092,474971595,dG,dE,dI,371057026,371057026,dA,381899763],p [q,c,d,f,b,e,i,g,bA,y,d1,dU,dg,d0,fU,dy,h1,D,o] [2,f9,325078222,183897216,fg,fs,bI,dj,32712418,316647730,fh,fb,fk,dj,dj,f8,d7,706022150,146080833],p [q,c,d,f,b,e,i,bx,bA,y,d1,dU,dg,d0,fU,dy,h1,D,gN] [2,f9,325078222,183897216,fg,fs,bI,bS,32712418,316647730,fh,fb,fk,dj,dj,f8,d7,706022150,16461278],p [q,c,f,b,z,e,i,x,b0,t,bA,lQ,d1,dU,dg,d0,dy,di,J] [6,cO,eK,dF,d7,cM,bT,cR,fc,ee,es,cT,cU,cP,cV,cT,cr,ev,cE],p [q,c,N,h,bB,bD,z,e,i,x,bq,b0,t,hR,b8,cF,b6,lR,W] [12,bw,bo,6522798044,1344870868,925211376,2039573292,bk,bM,cb,fr,2090192244,dk,2597426988,-1995039312,687291879,bf,bh,bn],p [q,c,b1,N,d,f,h,bB,b,z,e,i,x,bq,b0,b8,ej,du,fT] [60,cz,cm,ct,cD,cS,cN,cs,cC,cB,cj,bY,cA,cq,ea,-7377769572,eL,cn,ck],p [q,c,d,f,h,bB,b,z,e,i,x,bq,b0,b8,dt,b6,f0,fV,dy] [60,cz,cD,cS,cN,cs,cC,cB,cj,bY,cA,cq,ea,-7377769572,eL,cm,ct,cn,ck],p [q,c,N,f,b,e,b8,y,b6,I,bC,W,bQ,bz,il,br,D,J,lS] [4,bd,bj,2148383996,bu,bg,1921777592,4476850644,bl,bm,-346335989,bi,bL,767908644,fq,4790623472,d4,gs,1804025392],p [q,c,N,b,e,ch,b8,y,bC,b6,I,W,bQ,bz,il,br,D,J,lT] [12,bw,bo,bH,bk,2148383996,5765332776,4837015948,-1039007967,bf,bh,bn,bM,4452109928,183837612,3629950436,4236132900,1611667356,1033075812],p [q,c,N,e,ch,b8,y,bC,b6,I,W,bQ,bz,br,D,J,im,lU,cc] [84,5125870428,603579396,2770155864,51997869424,169203593112,143714913188,-28747433049,883290156,114493428,461691216,2641996968,78861139588,66094707232,29652930300,6986796036,9876614196,2147437728,7800533412],p [q,c,N,e,bV,ch,b8,y,bC,b6,I,W,bz,io,br,D,J,cc,eM] [4,bd,bj,bg,bL,255935344,fw,1192267028,-157932469,bl,bm,bi,929642228,e2,1532709792,d4,584323332,bu,108452824],p [q,c,N,e,t,ch,b8,y,bC,b6,I,W,io,br,D,J,lV,cc,hY] [12,bw,bo,bk,2459220524,dn,1526253576,2917388764,-332494767,bf,bh,bn,cb,1950505332,1776912376,1752969996,bM,bH,5101217492],p [q,c,N,b,e,b8,y,bC,b6,I,W,bQ,bz,br,D,J,im,cI,fW] [4,bd,bj,2519837968,bg,cw,868799860,104670359,bl,bm,bi,bL,767908644,1182572688,d4,gs,fq,2148383996,1804025392],p [q,c,N,e,bV,b8,y,bC,b6,I,W,bz,br,D,J,ip,fW,lW,cc] [124,7566761108,890998156,4089277704,1389416848,1389416848,22410992956,1549105115,1303904516,169014108,681544176,21544266612,38920654680,43773373300,20155221764,1020599236,31054872280,659353208,11515073132],p [q,c,N,b,e,bV,b8,y,bC,b6,I,W,bQ,bz,br,D,J,fW,cI] [4,bd,bj,1309573689,bg,fd,fo,746241452,58710956,bl,bm,bi,dr,706629440,1243851892,d4,fp,1129954148,938119717],p [q,c,N,e,bV,ch,b8,y,bC,b6,I,W,bz,br,D,J,ip,iq,cc] [252,15377611284,1810738188,8310467592,1320998484,15527436140,47903306904,73594483228,-9624387075,2649870468,343480284,1385073648,57808290596,96126905600,88958790900,40960611972,2074121028,162679236,23401600236],p [q,c,N,b,e,b8,y,bC,b6,I,W,bQ,bz,br,D,J,fW,iq,cI] [16,976356272,114967504,7137950080,527648736,164612780,2862407400,188884421,168245744,21808272,87941184,e2,2765238556,5036686772,5648177200,2271448216,3845745348,fq,5652134192],p [q,c,N,b,e,bV,t,b8,cK,y,bC,b6,I,W,bQ,J,ir,lX,er] [2030,123875202010,14586502070,188512890790,66945433380,68948392706,716612482250,209315811516,88671137702,0xfee204354e,54448712577,21346178770,2766924510,11157537720,28073483762,49225647710,85070028168,95585737878,2117309468106]]
@[reducible] def c18:List FQ.C:=[p [q,c,N,h,b,e,bV,t,b8,cK,y,bC,b6,I,W,bQ,df,J,fX] [32,1952712544,229935008,24838120044,2971631776,1055297472,122558408,36134474444,451783968,8727886436,40881477360,-10440170397,336491488,43616544,175882368,65845112,13025666052,4542896432,34599798996],p [q,c,N,M,b,e,bV,t,b8,y,bC,b6,I,W,bQ,df,J,ir,er] [496,30267044432,3563992624,30256514660,46060292528,16357110816,11300311392,144836978540,16403307572,111335252184,14330650595,5215618064,676056432,2726176704,1020599236,47814271912,70414894696,9400656068,243521531100],p [q,c,N,h,b,e,t,b8,cK,y,bC,b6,I,W,bQ,df,J,lY,fX] [32,1952712544,229935008,30843482036,2971631776,1055297472,42139836436,329225560,10688820964,48480098656,-12983257363,336491488,43616544,175882368,65845112,15231717396,4542896432,122558408,45752614124],p [q,c,N,d,f,b,e,bV,b8,y,bC,b6,I,W,bQ,df,J,er,D] [4,bd,bj,1243851892,938119717,bu,bg,fd,fo,746241452,58710956,bl,bm,bi,dr,gs,fp,1129954148,d4],p [q,c,N,h,b,e,bV,bx,t,b8,cK,y,bC,b6,I,W,bQ,fX,dv] [16,976356272,114967504,1564338312,1485815888,527648736,fq,2271448216,7212515512,225891984,2192998876,11756961312,-2506404771,168245744,21808272,87941184,e2,6445177788,4341888684],p [q,c,N,d,f,b,e,bV,b7,b8,y,bC,b6,I,W,bQ,ih,er,dv] [4,bd,bj,706629440,938119717,bu,bg,fd,d4,fo,746241452,58710956,bl,bm,bi,dr,844182246,1129954148,gs],p [q,c,N,b,e,g,b8,y,bC,b6,I,W,o,it,bz,br,D,hX,fX] [2,f9,fb,fg,fs,dj,254490719,825629168,-119067255,fh,fk,f8,146080833,254490719,834059660,1413634601,451531431,bI,254605842],p [q,c,N,f,bB,b,e,g,y,b6,I,bC,W,o,fY,bz,br,D,er] [4,bd,bj,523403636,cw,bu,bg,bG,633295460,bl,bm,16356209,bi,bS,bI,650156444,829316088,d4,979759992],p [q,c,N,f,b,e,g,t,b8,y,bC,b6,I,W,o,h2,it,fY,df] [4,bd,bj,1675030077,bu,bg,bG,1325238347,548756096,1730807652,ci,bl,bm,bi,bS,344197943,86805953,bI,845667940],p [q,c,N,f,bB,b,e,g,b8,y,bC,b6,I,W,o,o0,h3,D,er] [16,976356272,114967504,4694240320,179171644,1485815888,527648736,1300336888,-1008475732,516230376,642621991,168245744,21808272,87941184,1168646664,358295288,47100880,6948490088,6227828588],p [q,c,N,d,h,b,e,g,t,ch,b8,y,bC,b6,I,W,o,h4,h5] [12,bw,bo,2324018212,2093716632,bH,bk,cE,6329849532,2633353480,7009324908,5385122276,-1039007967,bf,bh,bn,cW,eu,bM],p [q,c,b1,N,d,f,b,e,bV,bq,t,ch,b8,cf,y,bF,fZ,bQ,W] [12,bw,bf,bo,1515984216,621132507,bH,bk,45959403,fp,1764497854,1160593750,3083338184,475943248,3424187748,671332743,bh,dl,bn],p [q,c,b1,N,d,h,b,e,g,t,b8,cf,y,bF,fZ,o,h2,fY,W] [12,bw,bf,bo,1382000612,2650335592,bH,bk,cE,121124972,800600348,1691335880,gm,gv,bh,cW,447343748,bT,bn],p [q,c,b1,N,f,b,e,g,t,ch,cf,cK,y,bF,fZ,o,iu,h3,W] [12,bw,bf,bo,432792661,bH,bk,cE,963215627,cw,1055531306,518052374,gm,gv,bh,cW,242694751,bT,bn],p [q,c,b1,N,d,h,b,e,g,t,ch,b8,y,bF,fZ,o,h4,h5,W] [12,bw,bf,bo,2324018212,2093716632,bH,bk,cE,6329849532,2633353480,7009324908,5385122276,1039007967,bh,cW,eu,bM,bn],p [q,c,b1,N,d,f,b,e,bV,bq,t,ch,b8,cf,y,cp,dw,bQ,W] [12,bw,bf,bo,1515984216,621132507,bH,bk,45959403,fp,1764497854,1160593750,3083338184,475943248,3424187748,bh,671332743,dl,bn],p [q,c,b1,N,d,h,b,e,g,t,b8,cf,y,cp,dw,o,h2,fY,W] [12,bw,bf,bo,1382000612,2650335592,bH,bk,cE,121124972,800600348,1691335880,gm,bh,gv,cW,447343748,bT,bn],p [q,c,b1,N,f,b,e,g,t,ch,cf,cK,y,cp,dw,o,iu,h3,W] [12,bw,bf,bo,432792661,bH,bk,cE,963215627,cw,1055531306,518052374,gm,bh,gv,cW,242694751,bT,bn],p [q,c,b1,N,d,h,b,e,g,t,ch,b8,y,cp,dw,o,h4,h5,W] [12,bw,bf,bo,2324018212,2093716632,bH,bk,cE,6329849532,2633353480,7009324908,5385122276,bh,1039007967,cW,eu,bM,bn],p [q,b1,N,d,f,bB,b,z,e,i,x,bq,t,ch,b8,i9,eT,fV,h6] [12,bf,bo,1304140481,1810883473,657578989,449372382,664989534,bk,bM,cb,fr,926006320,279677469,-468715026,-888520752,-732267204,bh,bn],p [q,b1,N,d,f,bB,b,z,e,i,x,bq,t,ch,b8,dR,dS,fV,h6] [12,bf,bo,1304140481,1810883473,657578989,449372382,664989534,bk,bM,cb,fr,926006320,279677469,-468715026,-644431684,bd,bh,bn],p [q,b1,N,d,f,h,bB,b,z,e,i,x,bq,b8,cf,gW,eU,fV,h6] [6,cU,cP,ee,582277311,655706716,188950760,224686191,332494767,cM,bT,cR,bG,-514034982,279677469,78126774,cO,cV,cr]]
@[reducible] def c19:List FQ.C:=[p [q,c,d,f,h,bB,b,z,e,i,x,bq,b0,bA,b6,f0,gZ,dh,o1,ep] [60,cz,cD,cS,cN,cs,cC,cB,cj,bY,cA,cq,ea,fl,cm,ct,cn,dC,dC,ck],p [q,c,d,f,h,bB,b,z,e,i,x,bq,b0,bA,d1,cd,h0,dh,o3,fT] [60,cz,cD,cS,cN,cs,cC,cB,cj,bY,cA,cq,ea,fl,cm,ct,cn,dC,dC,ck],p [q,c,d,f,h,bB,b,z,e,i,x,bq,b0,bA,d1,dU,dg,dh,iv,dy] [60,cz,cD,cS,cN,cs,cC,cB,cj,bY,cA,cq,ea,fl,cm,ct,cn,dC,dC,ck],p [q,c,d,f,h,bB,b,z,e,i,x,bq,b0,bA,iv,d1,dU,dg,dh,dy] [60,cz,cD,cS,cN,cs,cC,cB,cj,bY,cA,cq,ea,fl,dC,cm,ct,cn,dC,ck],p [q,c,d,f,b,e,bx,bq,bA,y,d1,dU,dg,f2,o4,dy,h1,D,bQ,o5] [2,f9,383954322,984612176,fg,fs,91982926,58876100,268216818,316647730,fh,fb,fk,44789911,44789911,f8,960888796,647146050,bI,30639602],p [q,c,d,f,w,bB,b,z,e,i,x,fG,t,bA,f3,f4,y,dg,dh,ig] [6,cO,441097096,781491111,33968809,424819872,161198738,395982220,cM,bT,cR,eE,534137570,126974906,cU,cP,100303446,cV,106204968,cr],p [q,f,b,z,e,i,bx,g,b7,bt,t,bA,o6,g0,cG,h7,f5,d0,fU,f2] [6,eK,dF,d7,cM,bT,fv,cR,ev,cO,ee,es,cU,cP,202971060,cr,cV,590279825,418118969,24534306],p [q,d,f,w,b,z,e,i,x,eX,t,bA,g0,cG,h7,f5,h8,iw,f2,eT] [3,424961633,547217955,102653492,gc,dX,dN,dB,dl,eE,eH,d2,dE,101485530,dA,dI,dG,54534351,12267153,-183066801],p [q,d,f,w,b,z,e,i,x,eX,t,bA,g0,h7,f5,h8,iw,f2,dR,dS] [3,424961633,547217955,102653492,gc,dX,dN,dB,dl,eE,eH,d2,dE,dA,dI,dG,54534351,12267153,-40463263,61022267],p [q,d,f,b,z,e,i,x,g,eX,bt,t,bA,g0,h9,o8,f2,h8,d0,eU] [3,418546423,444564463,gc,dX,dN,dB,21484312,3207605,481211123,81581271,eH,d2,dE,dA,dI,cr,dG,33823560,101485530],p [q,c,b1,bD,e,i,x,bq,o9,oa,b0,ob,b8,ek,cd,gY,ep,ii,dv,J] [4,bd,bl,323254452,bg,bL,e2,22627452,163329780,163329780,433327428,347354212,-533311444,62845517,bj,bm,bi,997510656,928410424,582286088]]
@[reducible] def c20:List FQ.C:=[p [q,d,f,h,bB,b,z,e,i,x,bq,bt,bA,f0,f3,f4,cG,h9,ix,dh,oc] [60,cD,cS,cN,cs,cC,cB,cj,bY,cA,cq,cz,fl,122509227,cm,308618913,gz,ck,cn,1599099333,245343060],p [q,d,f,bB,b,z,e,i,x,bq,db,fG,bt,bA,f3,f4,cG,h9,ix,dh,ha] [13,2113008443,1033951282,855257649,219140191,988085218,428714598,76538930,106998307,636803103,181246472,10695831,793289471,716606251,136699667,93411097,1931831382,71452212,17719221,373015188,53157663],p [q,d,f,bB,b,z,e,i,x,bq,bt,t,bA,f3,f4,cG,iy,f5,ha,oe,dh] [6,897030950,389725672,197872874,128486330,428694628,cM,bT,cR,bG,cO,78203716,192399722,cU,cP,725928156,cr,cV,179016551,113060663,130739274],p [q,d,f,bB,b,z,e,i,x,cX,bq,eX,bt,bA,f3,f4,cG,iy,f5,ha,dh] [3,600677996,155760978,59834579,64243165,214347314,dN,dB,dl,230366237,201643969,113060663,ff,96199861,dG,dE,362964078,dA,dI,cr,65369637]]
end _F754_1
private theorem _k25:FQ.allOk 1 _F754_1.c0=true:=by decide +kernel
private theorem _k26:FQ.allOk 2 _F754_1.c1=true:=by decide +kernel
private theorem _k27:FQ.allOk 3 _F754_1.c2=true:=by decide +kernel
private theorem _k28:FQ.allOk 4 _F754_1.c3=true:=by decide +kernel
private theorem _k29:FQ.allOk 5 _F754_1.c4=true:=by decide +kernel
private theorem _k30:FQ.allOk 6 _F754_1.c5=true:=by decide +kernel
private theorem _k31:FQ.allOk 7 _F754_1.c6=true:=by decide +kernel
private theorem _k32:FQ.allOk 8 _F754_1.c7=true:=by decide +kernel
private theorem _k33:FQ.allOk 9 _F754_1.c8=true:=by decide +kernel
private theorem _k34:FQ.allOk 11 _F754_1.c9=true:=by decide +kernel
private theorem _k35:FQ.allOk 14 _F754_1.c10=true:=by decide +kernel
private theorem _k36:FQ.allOk 15 _F754_1.c11=true:=by decide +kernel
private theorem _k37:FQ.allOk 15 _F754_1.c12=true:=by decide +kernel
private theorem _k38:FQ.allOk 16 _F754_1.c13=true:=by decide +kernel
private theorem _k39:FQ.allOk 16 _F754_1.c14=true:=by decide +kernel
private theorem _k40:FQ.allOk 17 _F754_1.c15=true:=by decide +kernel
private theorem _k41:FQ.allOk 17 _F754_1.c16=true:=by decide +kernel
private theorem _k42:FQ.allOk 18 _F754_1.c17=true:=by decide +kernel
private theorem _k43:FQ.allOk 18 _F754_1.c18=true:=by decide +kernel
private theorem _k44:FQ.allOk 19 _F754_1.c19=true:=by decide +kernel
private theorem _k45:FQ.allOk 20 _F754_1.c20=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashG64x68p3d3930c75f:MixRules62 .aux 64 ⟨347354212,254490719,-353011075,110831589,178898320,162534111,-16356209,0,61022267,5000,5887610,8230639,-158323865,32978046,10515359,7185469,1363017⟩ 5496324:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p6:=h.pay.floor;have p7:=h.pay.pos;have p8:=h.q.he.1;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n2:=h.q.hc;have n3:=h.q.hL;have n4:=h.q.hi;have n5:=h.q.hr;have n6:=h.q.ha;have n7:=h.q.hX;have n9:=h.limit;have Q0:=h.cz;have Q1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y6,x4,u1⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩
  ·rcases compatibleZero67x0 (mix) y4 (by decide) with ⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩
   ·exact FQ.g16 _k38 0 n2 p8 n4 n5 Q1 h.so Q0 p7 p4 un ezr kwz y6 x4 u1 m0
   ·exact FQ.g16 _k38 1 n2 p8 n4 n5 Q1 h.so p7 p4 un ezr kwz y6 x4 u1 m0 x6
  ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y0,w0⟩|⟨y0,w0,w7⟩
   ·rcases h.fix with y1|⟨y1,y8,m1⟩
    ·rcases h.noGPay with y3|⟨y3,w4⟩|y3
     ·exact FQ.g17 _k40 0 n2 n3 n7 p8 n0 n1 Q1 Q0 p7 ut erz az y4 y6 w0 y1 y3
     ·exact False.elim (FQ.f1 _k25 0 y1 y3)
     ·rcases h.zeros60 with ⟨y5,w8⟩|⟨y5,w8⟩|⟨y5,w8,m3,m2⟩|⟨y5,w8,m3,m2⟩|⟨y5,w8,m3,m2⟩|⟨y5,w8,m3,m2⟩|⟨y5,w8,m3,m2⟩
      ·exact False.elim (FQ.f1 _k25 0 y1 y5)
      ·exact FQ.g17 _k40 1 n2 n3 n7 p8 n1 Q1 Q0 n9 p4 un uv ezr y4 y6 w0 y3 w8
      ·rcases h.zero67plus with w1|w1|w1|w1|⟨w1,x1⟩|w1|w1|w1
       ·exact False.elim (FQ.f1 _k25 0 y1 w1)
       ·exact False.elim (FQ.f3 _k27 0 w8 w1)
       ·exact FQ.g17 _k40 2 n2 n3 n7 p8 n0 n5 Q1 Q0 ut erz y4 y6 w0 y1 m3 m2 w1
       ·exact FQ.g17 _k40 3 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w1
       ·exact FQ.g17 _k40 4 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 x1
       ·exact FQ.g17 _k40 5 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 w0 y1 m3 w1
       ·exact FQ.g17 _k40 6 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w1
       ·exact FQ.g17 _k40 7 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w1
      ·rcases h.zero67plus with w1|w1|w1|w1|⟨w1,x1⟩|w1|w1|w1
       ·exact False.elim (FQ.f1 _k25 0 y1 w1)
       ·exact False.elim (FQ.f3 _k27 0 w8 w1)
       ·rcases h.zero67 with w3|w3|w3|⟨w3,x5⟩|w3|w3|w3
        ·exact False.elim (FQ.f1 _k25 0 y1 w3)
        ·exact False.elim (FQ.f3 _k27 0 w8 w3)
        ·exact FQ.g17 _k40 8 n2 n3 n7 p8 n5 Q1 Q0 ut erz hz.hw y4 y6 w0 y1 m2 w1 w3
        ·exact FQ.g17 _k40 9 n2 n3 n7 p8 n5 Q1 Q0 ut ezr erz y4 y6 w0 y1 m2 w1 x5
        ·exact FQ.g17 _k40 10 n2 n3 n7 p8 n5 Q1 Q0 ut ezr erz y4 y6 w0 y1 m2 w1 w3
        ·exact FQ.g17 _k40 11 n2 n3 n7 p8 n5 Q1 Q0 ut ezr erz y4 y6 w0 y1 m2 w1 w3
        ·exact FQ.g17 _k40 12 n2 n3 n7 p8 n5 Q1 Q0 ut ezr erz y4 y6 w0 y1 m2 w1 w3
       ·exact FQ.g17 _k40 13 n2 n3 n7 p8 n1 Q1 Q0 n9 ut ezr erz hz.hw y4 y6 w0 y1 w1
       ·exact FQ.g17 _k40 4 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 x1
       ·exact FQ.g17 _k40 14 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w1
       ·exact FQ.g17 _k40 6 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w1
       ·exact FQ.g17 _k40 7 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w1
      ·exact FQ.g17 _k40 15 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 w0 y1 m3 m2
      ·rcases h.vCases with w1|⟨w1,x1,x8,u0,u6,k0⟩
       ·rcases h.neg hz with w3|⟨w3,x5⟩
        ·rcases h.alignedZero73 y5 w8 with ⟨w6,alignedPay⟩|⟨⟨w6,x7⟩,alignedPay⟩|⟨w6,alignedPay⟩|⟨w6,alignedPay⟩|⟨w6,alignedPay⟩
         ·rcases alignedPay with w9|w9
          ·exact FQ.g17 _k40 16 n2 n3 n7 p8 n0 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w6 w9
          ·exact FQ.g17 _k40 3 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w9
         ·rcases alignedPay with w9|⟨w9,u2⟩
          ·exact FQ.g17 _k40 17 n2 n3 n7 p8 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w1 x7 w9
          ·exact FQ.g17 _k40 4 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 u2
         ·exact FQ.g17 _k40 18 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w6
         ·rcases alignedPay with w9|w9
          ·exact FQ.g17 _k40 19 n2 n3 n7 p8 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w1 w6 w9
          ·exact FQ.g17 _k40 6 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w9
         ·rcases alignedPay with w9|w9
          ·exact FQ.g17 _k40 20 n2 n3 n7 p8 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w1 w6 w9
          ·exact FQ.g17 _k40 7 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w9
        ·rcases h.zero67 with w6|w6|w6|⟨w6,x7⟩|w6|w6|w6
         ·exact False.elim (FQ.f1 _k25 0 y1 w6)
         ·exact False.elim (FQ.f3 _k27 0 w8 w6)
         ·exact FQ.g17 _k40 21 n2 n3 n7 p8 n4 n5 Q1 Q0 n9 ut y4 y6 w0 y1 w1 w3 w6
         ·exact FQ.g17 _k40 22 n2 n3 n7 p8 n4 n5 Q1 Q0 n9 ut y4 y6 w0 y1 w1 w3 x7
         ·exact FQ.g17 _k40 23 n2 n3 n7 p8 n4 n5 n6 Q1 Q0 ut y4 y6 w0 y1 w1 w3 w6
         ·exact FQ.g17 _k40 24 n2 n3 n7 p8 n4 n5 Q1 Q0 n9 ut y4 y6 w0 y1 w1 w3 w6
         ·exact FQ.g17 _k40 25 n2 n3 n7 p8 n4 n5 Q1 Q0 n9 ut y4 y6 w0 y1 w1 w3 w6
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv w1
        exact FQ.g17 _k40 26 n2 n3 n7 p8 n4 Q1 Q0 p4 y4 y6 w0 y3 m2 w1 x1 k0 vr
      ·rcases h.vCases with w1|⟨w1,x1,x8,u0,u6,k0⟩
       ·rcases h.alignedZero73 y5 w8 with ⟨w3,alignedPay⟩|⟨⟨w3,x5⟩,alignedPay⟩|⟨w3,alignedPay⟩|⟨w3,alignedPay⟩|⟨w3,alignedPay⟩
        ·rcases alignedPay with w6|w6
         ·exact FQ.g17 _k40 27 n2 n3 n7 p8 n0 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w3 w6
         ·exact FQ.g17 _k40 3 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w6
        ·rcases alignedPay with w6|⟨w6,x7⟩
         ·exact FQ.g17 _k40 28 n2 n3 n7 p8 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w1 x5 w6
         ·exact FQ.g17 _k40 29 n2 n3 n7 p8 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w1 w6
        ·exact FQ.g17 _k40 30 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w3
        ·rcases alignedPay with w6|w6
         ·exact FQ.g17 _k40 31 n2 n3 n7 p8 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w1 w3 w6
         ·exact FQ.g17 _k40 6 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w6
        ·rcases alignedPay with w6|w6
         ·exact FQ.g17 _k41 0 n2 n3 n7 p8 n5 Q1 Q0 ut erz y4 y6 w0 y1 m2 w1 w3 w6
         ·exact FQ.g17 _k40 7 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 w0 y1 w6
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv w1
        exact FQ.g17 _k41 1 n2 n3 n7 p8 n4 Q1 Q0 p4 y4 y6 w0 m2 w1 x1 k0 vr vw
    ·rcases h.cash67 with y3|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k25 1 y1 y3)
     ·rcases splitGap53 h.modT (by decide) (34) with y5|y5
      ·rcases step53 k (15) with w1|w1
       ·exact FQ.g17 _k41 2 n2 n3 n7 p8 n0 n6 Q1 Q0 ezr erz az y4 y6 w0 w4 y5 w1
       ·exact FQ.g17 _k41 3 n2 n3 n7 p8 n4 n5 n6 Q1 Q0 p6 ezr erz y6 w0 y8 w4 w1
      ·exact FQ.g17 _k41 4 n2 n3 n7 p8 n0 n1 n5 n6 Q1 Q0 p6 ezr erz y4 y6 w0 y5
   ·exact FQ.g17 _k41 5 n2 n3 n7 p8 n1 n5 Q1 p6 rb ezr erz az hz.hw y4 y6 w0 w7
  ·rcases h.fix with y0|⟨y0,w0,w7⟩
   ·obtain ⟨y1,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
    exact FQ.g16 _k38 2 n2 n3 n7 p8 n0 n1 n5 Q1 Q0 ut rb erz y4 y6 y0 y8
   ·rcases h.cash67 with y1|⟨y1,y8⟩
    ·exact False.elim (FQ.f1 _k25 1 y0 y1)
    ·obtain ⟨y3,w4⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact FQ.g17 _k41 6 n2 n3 n7 p8 n0 n1 n5 n6 Q1 Q0 p6 ezr erz y4 y6 y8 w4
  ·rcases h.noGPay with y0|⟨y0,w0⟩|y0
   ·exact False.elim (FQ.f8 _k32 0 p8 n0 n1 h.b0 h.so az hz.hw y4 y0)
   ·rcases h.cash67 with y1|⟨y1,y8⟩
    ·exact False.elim (FQ.f1 _k25 1 y0 y1)
    ·obtain ⟨y3,w4⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact FQ.g17 _k41 7 n2 n3 n7 p8 n1 n5 Q1 Q0 p6 ezr erz az hz.hw y4 y6 y8 w4
   ·obtain ⟨y1,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
    exact FQ.g17 _k41 8 n2 n3 n7 p8 n1 n5 Q1 Q0 p4 av ezr erz hz.hw y4 y6 y0 y8
  ·rcases compatibleZero67x4 (mix) y4 (by decide) with ⟨y0,w0,w7⟩|⟨y0,w0,w7⟩|⟨y0,w0⟩
   ·rcases h.vCases with y1|⟨y1,y8,m1,m5,x9,k1⟩
    ·exact FQ.g16 _k38 3 n2 n3 p8 n1 Q1 Q0 p7 um ut uk kwz y4 y6 w0 w7 y1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y1
     rcases h.neg hz with y3|⟨y3,w4⟩
     ·exact FQ.g16 _k38 4 n2 n3 p8 n4 Q1 Q0 p7 p4 y4 y6 w0 w7 y1 m5 k1 y3
     ·exact FQ.g16 _k38 5 n2 n3 p8 n4 Q1 Q0 p7 p4 kz y4 y6 w0 w7 y1 k1 w4
   ·exact FQ.g16 _k38 6 n2 n3 n7 p8 n1 Q1 p7 ut uv uk kz kwz y4 y6 w0 w7
   ·exact FQ.g16 _k38 7 n2 n3 n7 p8 n1 Q1 Q0 p7 ut uv uk kz kwz y6 y0 w0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p6:=h.pay.floor;have p7:=h.pay.pos;have p8:=h.q.he.1;have n0:=h.q.hv.1;have n3:=h.q.hL;have n4:=h.q.hi;have n6:=h.q.ha;have n7:=h.q.hX;have Q0:=h.cz;have Q1:=h.bi;have Q3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6,x4⟩|⟨y4,y6,x4⟩|⟨y4,y6⟩
  ·rcases hf with y0|y0
   ·rcases compatibleFar67x0 (costs53 mix hp) y4 (by decide) with ⟨y1,y8⟩|⟨y1,y8,m1⟩
    ·exact FQ.g17 _k41 9 n3 n7 n4 h.q.hv.2 Q1 Q3 Q0 p7 p4 uv uk cm hg ie y6 y0 y8
    ·exact FQ.g17 _k41 10 n3 n7 n4 n0 Q1 Q3 Q0 p7 ut uv cm hg ie y6 y0 y1 m1
   ·rcases compatibleFar67x0 (costs53 mix hp) y4 (by decide) with ⟨y1,y8⟩|⟨y1,y8,m1⟩
    ·exact FQ.g18 _k42 0 n3 n7 n4 n0 Q1 Q3 Q0 p7 p4 un av cm hg ie y4 y6 y0 y8
    ·exact FQ.g18 _k42 1 n3 n7 n4 n0 n6 Q1 Q3 Q0 p7 p4 av cm hg ie y4 y6 y0 m1
  ·rcases h.far1 hg more y4 with y0|y0
   ·obtain ⟨y1,y8,m1⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
    rcases hf with y3|y3
    ·exact FQ.g17 _k41 11 n3 n4 Q1 Q3 Q0 p7 um ut uv cm hg ie y4 y6 y0 m1 y3
    ·exact FQ.g18 _k42 2 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av cm hg y4 y6 y0 m1 y3
   ·rcases hf with y1|y1
    ·rcases h.bucket hg with y3|⟨y3,w4⟩|⟨y3,w4⟩|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k25 2 y0 y3)
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g17 _k41 12 n3 n7 n4 Q1 Q3 Q0 p7 um ut uv ie y4 y6 y0 y1 w4 m3
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g17 _k41 13 n3 n7 n4 Q1 Q3 Q0 p7 um ut uv ie y4 y6 y1 y3 w4 m3
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g17 _k41 14 n3 n7 n4 Q1 Q3 Q0 p7 um ut uv ie y4 y6 y1 y3 w4 m3
    ·rcases h.bucket hg with y3|⟨y3,w4⟩|⟨y3,w4⟩|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k25 2 y0 y3)
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g18 _k42 3 n3 n7 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av y4 y6 y0 y1 w4 m3
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g18 _k42 4 n3 n7 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av y4 y6 y1 y3 w4 m3
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g18 _k42 5 n3 n7 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av y4 y6 y1 y3 w4 m3
  ·rcases id hp with y0|⟨y0,w0⟩|y0
   ·exact False.elim (FQ.f3 _k27 1 y4 y0)
   ·rcases compatibleFar67x2 (costs53 mix hp) y4 (by decide) with ⟨y1,y8,m1⟩|⟨y1,y8⟩
    ·rcases hf with y3|y3
     ·exact FQ.g17 _k41 15 n7 n4 n0 Q1 Q3 Q0 p7 ut uv cm hg ie y4 x4 w0 m1 y3
     ·exact FQ.g18 _k42 6 n7 n4 n0 Q1 Q3 Q0 p7 ut av cm hg ie gr y4 x4 w0 m1 y3
    ·exact False.elim (FQ.f3 _k27 2 y0 y1)
   ·rcases compatibleFar67x2 (costs53 mix hp) y4 (by decide) with ⟨y1,y8,m1⟩|⟨y1,y8⟩
    ·exact False.elim (FQ.f3 _k27 3 y0 y1)
    ·exact FQ.g18 _k42 7 n3 n7 n4 h.q.hv.2 Q1 Q0 p6 ut uv av cm ie gr her hw x4 y0 y8
  ·obtain ⟨y0,w0⟩:=compatibleFar67x3 (costs53 mix hp) y4 (by decide)
   exact FQ.g18 _k42 8 n3 n7 n4 Q1 Q0 p4 p6 ut uv av cm ie gr her hw y4 x4 w0
  ·obtain ⟨y0,w0⟩:=compatibleFar67x4 (costs53 mix hp) y4 (by decide)
   exact FQ.g18 _k42 9 n3 n7 n4 Q1 Q0 p4 p6 ut uv av cm ie gr her hw y4 y6 w0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p7:=h.pay.pos;have p8:=h.q.he.1;have n0:=h.q.hv.1;have n2:=h.q.hc;have n4:=h.q.hi;have n5:=h.q.hr;have n6:=h.q.ha;have Q0:=h.cz;have Q1:=h.bi;have Q3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=n5;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with y9|y9
  ·specialize eqn2 y9
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn y9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4⟩:=eqn2
      exact FQ.g19 _k44 0 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg hk hL hX wax1 y0 y3 w4
     ·obtain ⟨y3,w4⟩:=eqn2
      exact FQ.g18 _k42 10 n2 n4 Q1 Q3 Q0 p7 um ut uv hg ie hk hL hX wax0 wax1 y1 w4
    ·rcases nearDiv53 nuq2 with y1|⟨y1,y8⟩
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8⟩:=eqn2
       exact FQ.g18 _k42 11 n2 n4 Q1 Q3 Q0 p7 um ut uv hg ie hk hL hX wax1 y0 y5 w8
      ·obtain ⟨y5,w8⟩:=eqn2
       exact FQ.g18 _k42 11 n2 n4 Q1 Q3 Q0 p7 um ut uv hg ie hk hL hX wax1 y0 y5 w8
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8⟩:=eqn2
       exact False.elim (FQ.f2 _k26 0 hg y8 y5)
      ·obtain ⟨y5,w8⟩:=eqn2
       exact False.elim (FQ.f2 _k26 0 hg y8 y5)
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4,m6,m4⟩:=eqn2
      exact FQ.g19 _k44 1 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg hk wax1 wax2 wax3 y0 y3 m4
     ·obtain ⟨y3,w4,m6,m4⟩:=eqn2
      exact FQ.g18 _k42 12 n2 n4 Q1 Q3 Q0 p7 um ut uv hg ie hk wax0 wax1 wax2 wax3 y1 m4
    ·rcases nearDiv53 nuq2 with y1|⟨y1,y8⟩
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact FQ.g18 _k42 13 n2 n4 Q1 Q3 Q0 p7 um ut uv hg ie hk wax1 wax2 wax3 y0 y5 m2
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact FQ.g18 _k42 13 n2 n4 Q1 Q3 Q0 p7 um ut uv hg ie hk wax1 wax2 wax3 y0 y5 m2
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact False.elim (FQ.f2 _k26 1 hg y8 y5)
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact False.elim (FQ.f2 _k26 1 hg y8 y5)
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4,m6,m4⟩:=eqn2
      exact FQ.g19 _k44 2 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg hk wax1 wax2 wax3 y0 y3 m4
     ·obtain ⟨y3,w4,m6,m4⟩:=eqn2
      exact FQ.g19 _k44 2 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg hk wax1 wax2 wax3 y0 y3 m4
    ·rcases nearDiv53 nuq2 with y1|⟨y1,y8⟩
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact FQ.g19 _k44 3 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg hk wax0 wax1 wax2 wax3 y3 m2
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       rcases step53 k (10) with w1|w1
       ·exact FQ.g18 _k42 14 n2 n0 Q1 Q3 Q0 p7 um ut ie hk y9 wax1 wax2 wax3 y0 y1 m2 w1
       ·rcases h.vCases with w3|⟨w3,x5,k9,p2,p0,p1⟩
        ·rcases h.fix with w6|⟨w6,x7,u9⟩
         ·exact FQ.g18 _k42 15 n2 p8 n4 Q1 Q0 p7 ut hk y9 wax1 wax2 wax3 y0 y1 m2 w1 w3 w6
         ·rcases h.cash67 with w9|⟨w9,u2⟩
          ·exact False.elim (FQ.f1 _k25 1 w6 w9)
          ·rcases splitGap53 h.modT (by decide) (0) with m7|m7
           ·exact FQ.g19 _k44 4 n2 p8 n4 Q1 Q0 um av hk y9 wax1 wax2 wax3 y0 y1 m2 w1 w3 u2 m7
           ·exact FQ.g18 _k42 16 n2 p8 n4 Q1 Q0 p7 um hk y9 wax1 wax2 wax3 y0 y1 m2 w1 w3 m7
        ·have vr:=hv w3
         exact FQ.g18 _k42 17 n2 n4 Q1 Q3 Q0 p7 p4 hg ie hk wax0 wax1 wax2 wax3 y3 m2 w3 p1
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact False.elim (FQ.f2 _k26 2 hg y8 y5)
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact False.elim (FQ.f2 _k26 2 hg y8 y5)
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4,m6⟩:=eqn2
      exact FQ.g19 _k44 5 n2 p8 n4 n5 n6 Q1 Q3 Q0 p7 p4 ur ie hk lmu2 xmu2 y9 wax2 y0 m6
     ·obtain ⟨y3,w4,m6⟩:=eqn2
      exact FQ.g19 _k44 5 n2 p8 n4 n5 n6 Q1 Q3 Q0 p7 p4 ur ie hk lmu2 xmu2 y9 wax2 y0 m6
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4,m6⟩:=eqn2
      exact FQ.g19 _k44 5 n2 p8 n4 n5 n6 Q1 Q3 Q0 p7 p4 ur ie hk lmu xmu y9 wax2 y1 m6
     ·obtain ⟨y3,w4,m6⟩:=eqn2
      exact FQ.g17 _k41 16 n2 p8 n4 n5 Q1 Q3 Q0 p7 p4 ue ie hk y9 wax0 wax1 wax2 m6
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y0|y0
   ·rcases nu with y1|y1
    ·exact FQ.g20 _k45 0 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av cm hk hX lmu2 xmu2 y9 y2 y y0 y1
    ·exact FQ.g20 _k45 1 p8 n4 n6 Q1 Q3 Q0 p7 p4 av uk ur cm hk lmu2 xmu2 y9 y2 y y0 y1
   ·rcases nearDiv53 nuq2 with y1|⟨y1,y8⟩
    ·rcases nu with y3|y3
     ·exact FQ.g20 _k45 2 p8 n4 n6 Q1 Q3 Q0 p7 p4 av cm ie hk lmu xmu y9 y2 y y0 y1 y3
     ·exact FQ.g19 _k44 6 n4 Q1 Q3 Q0 p7 um ut uv cm ie hk lmu2 xmu2 y9 y2 y y0 y1 y3
    ·rcases nu with y3|y3
     ·exact FQ.g20 _k45 3 p8 n4 n6 Q1 Q3 Q0 p7 p4 un av ue cm hk lmu xmu y9 y2 y y0 y3
     ·rcases h.bucket hg with y5|⟨y5,w8⟩|⟨y5,w8⟩|⟨y5,w8⟩
      ·exact False.elim (FQ.f1 _k25 2 y9 y5)
      ·exact FQ.g19 _k44 7 p8 n4 n5 Q1 Q3 Q0 p7 p4 ue ie hk xmu2 y9 y2 y y1 y8 y3 w8
      ·exact FQ.g19 _k44 8 p8 n4 n5 Q1 Q3 Q0 p7 p4 ue ie hk xmu2 y2 y y1 y8 y3 y5 w8
      ·exact FQ.g19 _k44 9 p8 n4 Q1 Q3 Q0 p7 p4 ut ue cm ie hk xmu y2 y y0 y1 y3 w8
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p6:=h.pay.floor;have p7:=h.pay.pos;have p8:=h.q.he.1;have p9:=h.q.he.2;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n2:=h.q.hc;have n3:=h.q.hL;have n4:=h.q.hi;have n6:=h.q.ha;have n7:=h.q.hX;have Q0:=h.cz;have Q1:=h.bi;have Q3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y9|⟨y9,m9⟩|⟨y9,m9⟩|⟨y9,m9⟩
  ·have extra:=mainY y9
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one y9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k32 1 n0 n1 n6 h.b0 Q3 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k32 2 n0 n1 n6 h.b0 Q3 hg hw high.eq wax0)
   ·obtain ⟨y0,w0,w7⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact FQ.g18 _k42 18 n2 n7 n0 n6 h.b0 Q3 Q0 p7 p4 av hg ie hw high.eq wax0 wax1 wax2 w7
   ·obtain ⟨y0,w0⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact FQ.g18 _k42 19 n2 n3 n7 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg high.eq wax0 wax1 w0
   ·obtain ⟨y0,w0,w7,m0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g18 _k42 20 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg high.eq wax0 wax1 wax2 wax3 m0
   ·obtain ⟨y0,w0,w7⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with y1|y1
    ·rcases step53 r (44) with y3|y3
     ·exact False.elim (FQ.f8 _k32 3 n0 n1 n6 h.b0 Q3 hg high.eq wax0 y3)
     ·rcases h.uCases with y5|⟨y5,w8,m3,m2,u7⟩
      ·exact FQ.g19 _k44 10 n2 n3 h.b0 Q0 p7 p4 av yn ya hg la high.eq wax0 wax1 wax2 w7 y1 y3 y5
      ·exact False.elim (FQ.f9 _k33 0 p9 n0 n1 h.b0 Q3 hg high.eq wax0 y1 m3)
    ·rcases h.uCases with y3|⟨y3,w4,m6,m4,u4⟩
     ·exact FQ.g17 _k41 17 n2 n3 p8 n4 Q1 Q3 Q0 p7 p4 ie y9 wax0 wax1 wax2 w7 y1 y3
     ·rcases step53 r (46) with y5|y5
      ·exact False.elim (FQ.f9 _k33 1 n0 h.b0 Q3 hg ie high.eq wax0 y1 m6 y5)
      ·exact FQ.g17 _k41 18 n2 n3 p8 n4 Q1 Q3 Q0 p7 uv y9 wax0 wax1 wax2 w7 y3 w4 y5
   ·obtain ⟨y0,w0,w7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨y1,y8⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5,x9⟩|⟨y1,y8,m1,m5,x9⟩
    ·rcases h.cash67 with y3|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k25 1 y1 y3)
     ·rcases splitGap53 h.q.hp (by decide) (21) with y5|y5
      ·rcases splitGap53 h.modT (by decide) (23) with w1|w1
       ·rcases step53 r (42) with w3|w3
        ·exact False.elim (FQ.f6 _k30 0 n0 n1 n6 hg ie lm w3)
        ·rcases h.vCases with w6|⟨w6,x7,u9,k4,u3,k8⟩
         ·rcases h.uCases with w9|⟨w9,u2,u5,k6,k2⟩
          ·rcases step53 a (0) with m7|m7
           ·exact FQ.g18 _k42 21 n2 n7 n4 Q1 Q0 high.eq y9 wax1 wax2 y0 w7 w4 y5 w1 w3 w6 w9 m7
           ·exact FQ.g18 _k42 22 n2 n7 Q1 Q0 lm high.eq y9 wax0 wax1 wax2 w7 w4 y5 w1 w3 w6 w9 m7
          ·exact False.elim (FQ.f6 _k30 1 p9 n0 n1 hg lm y5 u5)
         ·exact False.elim (FQ.f1 _k25 1 y1 u3)
       ·rcases step53 r (42) with w3|w3
        ·exact False.elim (FQ.f6 _k30 0 n0 n1 n6 hg ie lm w3)
        ·rcases h.vCases with w6|⟨w6,x7,u9,k4,u3,k8⟩
         ·rcases h.uCases with w9|⟨w9,u2,u5,k6,k2⟩
          ·rcases step53 T (99) with m7|m7
           ·rcases splitGap53 h.modT (by decide) (24) with x2|x2
            ·rcases step53 p (30) with m8|m8
             ·rcases step53 b (0) with x0|x0
              ·exact FQ.g18 _k42 23 n2 n7 Q0 lm high.eq y9 wax0 wax1 wax2 w7 w4 y5 w3 w6 w9 x2 m8 x0
              ·rcases step53 p (27) with x3|x3
               ·exact False.elim (FQ.f11 _k34 0 n0 un ie lm high.eq y9 wax0 w4 y5 w3 x2 x3)
               ·rcases step53 k (52) with k5|k5
                ·exact False.elim (FQ.f8 _k32 4 n0 n1 ie lm high.eq y9 wax0 k5)
                ·exact False.elim (FQ.f11 _k34 1 p9 Q1 un high.eq y9 wax0 w4 y5 x2 m8 x0 k5)
             ·rcases step53 b (0) with x0|x0
              ·rcases step53 i (0) with x3|x3
               ·exact FQ.g18 _k42 24 n2 n7 Q0 p6 lm high.eq y9 wax0 wax1 wax2 w7 y5 w1 w3 w6 w9 x0 x3
               ·exact FQ.g18 _k42 25 n2 n7 Q0 ie lm high.eq y9 wax0 wax1 wax2 w7 w1 w3 w6 w9 m8 x0 x3
              ·rcases step53 k (52) with x3|x3
               ·exact False.elim (FQ.f8 _k32 4 n0 n1 ie lm high.eq y9 wax0 x3)
               ·exact FQ.g18 _k42 26 n2 n7 Q1 Q0 high.eq y9 wax0 wax1 wax2 w7 w4 y5 w3 w6 w9 x2 x0 x3
            ·exact False.elim (FQ.f2 _k26 3 un m7 x2)
           ·rcases step53 k (52) with x2|x2
            ·exact False.elim (FQ.f8 _k32 4 n0 n1 ie lm high.eq y9 wax0 x2)
            ·rcases step53 p (27) with m8|m8
             ·rcases step53 b (0) with x0|x0
              ·exact FQ.g18 _k42 27 n2 n7 Q0 p6 high.eq y9 wax0 wax1 wax2 w7 y5 w3 w6 w9 m7 x2 m8 x0
              ·exact FQ.g18 _k42 28 n2 n7 Q1 Q0 p6 high.eq y9 wax0 wax1 wax2 w7 w4 y5 w3 w6 w9 x2 x0
             ·rcases step53 b (0) with x0|x0
              ·exact FQ.g18 _k42 29 n2 n7 Q0 p6 lm high.eq y9 wax0 wax1 wax2 w7 y5 w3 w6 w9 m7 m8 x0
              ·exact FQ.g18 _k42 30 n2 n7 Q1 Q0 high.eq y9 wax0 wax1 wax2 w7 w4 y5 w3 w6 w9 x2 m8 x0
          ·exact False.elim (FQ.f6 _k30 1 p9 n0 n1 hg lm y5 u5)
         ·exact False.elim (FQ.f2 _k26 4 un w1 u3)
      ·rcases h.uCases with w1|⟨w1,x1,x8,u0,u6⟩
       ·rcases step53 p (48) with w3|w3
        ·rcases step53 T (84) with w6|w6
         ·rcases step53 k (53) with w9|w9
          ·exact False.elim (FQ.f11 _k34 2 n0 un ie lm high.eq high.w5 y9 wax0 w4 w3 w6 w9)
          ·exact FQ.g18 _k42 31 n2 n7 Q1 Q0 p6 ie high.eq high.w5 y9 wax0 wax1 wax2 w7 w4 w1 w3 w6 w9
         ·rcases step53 k (53) with w9|w9
          ·exact FQ.g18 _k43 0 n2 n7 n0 Q1 Q0 p6 ie high.eq high.w5 y9 wax0 wax1 wax2 w7 w4 y5 w1 w9
          ·exact FQ.g18 _k43 1 n2 n7 n1 Q1 Q0 p6 ie high.eq y9 wax0 wax1 wax2 w7 w4 y5 w1 w3 w9
        ·rcases step53 k (53) with w6|w6
         ·exact FQ.g18 _k43 2 n2 n7 n0 Q1 Q0 ie high.eq high.w5 y9 wax0 wax1 wax2 w7 w4 y5 w1 w3 w6
         ·rcases h.vCases with w9|⟨w9,u2,u5,k6,k2,p3⟩
          ·exact FQ.g18 _k43 3 n2 n7 p8 n4 Q1 Q0 p6 high.eq y9 wax0 wax1 wax2 w7 w4 y5 w1 w6 w9
          ·exact False.elim (FQ.f1 _k25 1 y1 k2)
       ·rcases step53 k (53) with w3|w3
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with w6|w6
         ·exact False.elim (FQ.f9 _k33 2 n0 ay ie lm high.eq y9 wax0 y5 w3 w6)
         ·rcases step53 r (44) with w9|w9
          ·exact False.elim (FQ.f7 _k31 0 n0 ya hg ie lm y5 w6 w9)
          ·exact FQ.g18 _k43 4 n2 n7 n0 Q1 Q0 p6 um ie high.eq high.w5 y9 wax0 wax1 wax2 w7 w4 w3 w9
        ·rcases step53 r (44) with w6|w6
         ·exact False.elim (FQ.f5 _k29 0 hg high.eq wax0 x8 w3 w6)
         ·exact FQ.g18 _k43 5 n2 n7 p8 n4 Q1 Q0 p6 uv high.eq y9 wax0 wax1 wax2 w7 w4 w1 w3 w6
    ·rcases splitGap53 h.q.hp (by decide) (21) with y3|y3
     ·rcases step53 r (42) with y5|y5
      ·exact False.elim (FQ.f7 _k31 1 n0 n1 n6 hg lm high.eq y8 y5)
      ·rcases h.vCases with w1|⟨w1,x1,x8,u0,u6,k0⟩
       ·rcases step53 p (158) with w3|w3
        ·exact False.elim (FQ.f9 _k33 3 p9 n0 n1 high.eq y9 wax0 y8 m5 y3 w3)
        ·rcases step53 k (53) with w6|w6
         ·exact FQ.g18 _k43 6 n2 n7 Q1 Q0 ut high.eq y9 wax0 wax1 wax2 w7 y1 m1 y3 y5 w1 w3 w6
         ·exact FQ.g18 _k43 7 n2 n7 n4 n6 Q1 Q0 ut y9 wax1 wax2 y0 w7 y1 m5 y3 y5 w1 w6
       ·exact False.elim (FQ.f7 _k31 2 p9 n1 hg high.eq high.w2 y3 w1 x1)
     ·exact FQ.g18 _k43 8 n2 n7 n4 Q1 Q0 ut ie high.eq y9 wax0 wax1 wax2 w7 y1 y8 m1 m5 y3
    ·rcases h.vCases with y3|⟨y3,w4,m6,m4,u4,k3⟩
     ·rcases step53 k (53) with y5|y5
      ·exact False.elim (FQ.f8 _k32 5 p9 lm high.eq y9 wax0 y8 y3 y5)
      ·exact FQ.g18 _k43 9 n2 n7 n4 n6 Q1 Q0 ut high.eq y9 wax0 wax1 wax2 w7 y1 m1 m5 y3 y5
     ·exact False.elim (FQ.f6 _k30 2 p9 n4 high.w2 m1 y3 w4)
    ·exact FQ.g18 _k43 10 n2 n7 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 wax1 wax2 w7 y1 y8 m5
    ·exact FQ.g18 _k43 10 n2 n7 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 wax1 wax2 w7 y1 y8 m5
   ·rcases se y9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y0,w0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩|⟨y0,w0,w7,m0,x6⟩
     ·rcases h.cash67 with y1|⟨y1,y8⟩
      ·exact False.elim (FQ.f1 _k25 1 y0 y1)
      ·obtain ⟨y3,w4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g18 _k43 11 n2 n3 n7 p8 n4 Q1 Q0 p6 av ie lm high.eq high.w2 y9 wax0 y7 y8 w4
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k43 12 n2 n3 n7 p8 n0 Q1 Q0 ut ie high.eq high.w2 y9 wax0 y7 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k43 13 n2 n3 n7 n4 Q1 Q0 ut ie lm high.w2 high.w5 y9 wax0 y7 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k43 14 n2 n3 n7 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 y7 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k43 14 n2 n3 n7 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 y7 y0 w0 m0 y8
    ·rcases h.mains60 high with ⟨y0,w0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩|⟨y0,w0,w7,m0,x6⟩
     ·rcases h.cash67 with y1|⟨y1,y8⟩
      ·exact False.elim (FQ.f1 _k25 1 y0 y1)
      ·obtain ⟨y3,w4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g18 _k43 15 n2 n3 n7 p8 n4 Q1 Q0 p6 av ie lm high.eq high.w2 y9 wax1 ge8 y8 w4
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k43 16 n2 n3 n7 p8 n0 Q1 Q0 ut ie high.eq high.w2 y9 wax1 ge8 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k43 17 n2 n3 n7 n4 Q1 Q0 ut ie lm high.w2 high.w5 y9 wax1 ge8 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k43 18 n2 n3 n7 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax1 ge8 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k43 18 n2 n3 n7 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax1 ge8 y0 w0 m0 y8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k43 19 n3 n7 p8 n4 n6 Q1 Q3 Q0 p7 p4 av ie lm high.eq y9 m9 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k43 20 n3 n7 p8 n4 n6 Q1 Q3 Q0 p7 p4 av ie lm high.eq y9 m9 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k43 21 n3 n7 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av high.eq high.w2 y9 m9 y y2
theorem cashG64x68pa10a60593a:MixRules62 .skip 64 ⟨370039852,246924823,-345853460,70113437,213726532,122675712,-91042821,0,31800315,5000,5780521,8327236,-80117186,100,0,8209830,6165966⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p6:=h.pay.floor;have p7:=h.pay.pos;have p8:=h.q.he.1;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n2:=h.q.hc;have n4:=h.q.hi;have n5:=h.q.hr;have n7:=h.q.hX;have n9:=h.limit;have Q0:=h.cz;have Q1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y6,x4,u1⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩
  ·exact FQ.g14 _k35 0 n2 p8 n4 n5 Q1 Q0 p7 p4 uk ezr erz kwz x4 u1
  ·rcases h.fix with y0|⟨y0,w0,w7⟩
   ·rcases h.noGPay with y1|⟨y1,y8⟩|y1
    ·exact FQ.g15 _k36 0 n2 n7 p8 n0 n1 Q1 Q0 p7 ut erz az y4 y6 y0 y1
    ·exact False.elim (FQ.f1 _k25 0 y0 y1)
    ·rcases h.zeros60 with ⟨y3,w4⟩|⟨y3,w4⟩|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩
     ·exact False.elim (FQ.f1 _k25 0 y0 y3)
     ·exact FQ.g15 _k36 1 n2 n7 p8 n1 Q1 Q0 n9 p4 un uv ezr y4 y6 y1 w4
     ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w8⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k25 0 y0 y5)
      ·exact False.elim (FQ.f3 _k27 0 w4 y5)
      ·exact FQ.g15 _k36 2 n2 n7 p8 n0 n5 Q1 Q0 ut erz y4 y6 y0 m6 m4 y5
      ·exact FQ.g15 _k36 3 n2 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 y5
      ·exact FQ.g15 _k36 4 n2 n7 p8 n1 n5 Q1 Q0 n9 ut ezr erz y4 y6 y0 y5
      ·exact FQ.g15 _k36 5 n2 n7 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 y0 m6 y5
      ·exact FQ.g15 _k36 6 n2 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 y5
      ·exact FQ.g15 _k36 7 n2 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 y5
     ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w8⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k25 0 y0 y5)
      ·exact False.elim (FQ.f3 _k27 0 w4 y5)
      ·exact FQ.g15 _k36 8 n2 n7 p8 n4 n5 Q1 Q0 p4 un ezr erz y4 y6 m4 y5
      ·exact FQ.g15 _k36 3 n2 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 y5
      ·exact FQ.g15 _k36 9 n2 n7 p8 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 y5 w8
      ·exact FQ.g15 _k36 10 n2 n7 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 y0 m4 y5
      ·exact FQ.g15 _k36 6 n2 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 y5
      ·exact FQ.g15 _k36 7 n2 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 y5
     ·exact FQ.g15 _k36 11 n2 n7 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 y0 m6 m4
     ·rcases h.vCases with y5|⟨y5,w8,m3,m2,u7,u8⟩
      ·rcases h.neg hz with w1|⟨w1,x1⟩
       ·rcases h.alignedZero73 y3 w4 with ⟨w3,alignedPay⟩|⟨⟨w3,x5⟩,alignedPay⟩|⟨w3,alignedPay⟩|⟨w3,alignedPay⟩|⟨w3,alignedPay⟩
        ·rcases alignedPay with w6|w6
         ·exact FQ.g15 _k36 12 n2 n7 p8 n0 n5 Q1 Q0 ut erz y4 y6 y0 m4 w3 w6
         ·exact FQ.g15 _k36 3 n2 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 w6
        ·rcases alignedPay with w6|⟨w6,x7⟩
         ·exact FQ.g15 _k36 13 n2 n7 p8 n5 Q1 Q0 ut erz y4 y6 y0 y5 w3 x5 w6
         ·exact FQ.g15 _k36 14 n2 n7 p8 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 y5 w6
        ·exact FQ.g15 _k36 15 n2 n7 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 y0 m4 w3
        ·rcases alignedPay with w6|w6
         ·exact FQ.g15 _k36 16 n2 n7 p8 n5 Q1 Q0 ut erz y4 y6 y0 m4 y5 w3 w6
         ·exact FQ.g15 _k36 6 n2 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 w6
        ·rcases alignedPay with w6|w6
         ·exact FQ.g15 _k36 17 n2 n7 p8 n5 Q1 Q0 ut erz y4 y6 y0 m4 y5 w3 w6
         ·exact FQ.g15 _k36 7 n2 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 w6
       ·rcases h.zero67 with w3|w3|w3|⟨w3,x5⟩|w3|w3|w3
        ·exact False.elim (FQ.f1 _k25 0 y0 w3)
        ·exact False.elim (FQ.f3 _k27 0 w4 w3)
        ·exact FQ.g15 _k36 18 n2 n7 p8 n4 n5 Q1 Q0 n9 ut y4 y6 y0 y5 w1 w3
        ·exact FQ.g15 _k36 19 n2 n7 p8 n4 n5 Q1 Q0 n9 ut y4 y6 y0 y5 w1 x5
        ·exact FQ.g15 _k36 20 n2 n7 p8 n4 n5 h.q.ha Q1 Q0 ut y4 y6 y0 y5 w1 w3
        ·exact FQ.g15 _k36 21 n2 n7 p8 n4 n5 Q1 Q0 n9 ut y4 y6 y0 y5 w1 w3
        ·exact FQ.g15 _k36 22 n2 n7 p8 n4 n5 Q1 Q0 n9 ut y4 y6 y0 y5 w1 w3
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
       exact FQ.g15 _k36 23 n2 n7 p8 n4 Q1 Q0 p4 y4 y6 y1 m4 y5 w8 u8 vr
     ·rcases h.vCases with y5|⟨y5,w8,m3,m2,u7,u8⟩
      ·rcases h.alignedZero73 y3 w4 with ⟨w1,alignedPay⟩|⟨⟨w1,x1⟩,alignedPay⟩|⟨w1,alignedPay⟩|⟨w1,alignedPay⟩|⟨w1,alignedPay⟩
       ·rcases alignedPay with w3|w3
        ·exact FQ.g15 _k36 24 n2 n7 p8 n5 Q1 Q0 ut erz y4 y6 y0 m4 y5 w1 w3
        ·exact FQ.g15 _k36 3 n2 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 w3
       ·rcases alignedPay with w3|⟨w3,x5⟩
        ·exact FQ.g15 _k36 25 n2 n7 p8 n5 Q1 Q0 ut erz y4 y6 y0 m4 y5 x1 w3
        ·exact FQ.g15 _k36 14 n2 n7 p8 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 y5 w3
       ·exact FQ.g15 _k36 26 n2 n7 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 y0 m4 w1
       ·rcases alignedPay with w3|w3
        ·exact FQ.g15 _k36 27 n2 n7 p8 n5 Q1 Q0 ut erz y4 y6 y0 m4 y5 w1 w3
        ·exact FQ.g15 _k36 6 n2 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 w3
       ·rcases alignedPay with w3|w3
        ·exact FQ.g15 _k36 28 n2 n7 p8 n5 Q1 Q0 ut erz y4 y6 y0 m4 y5 w1 w3
        ·exact FQ.g15 _k36 7 n2 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 w3
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
       exact FQ.g15 _k36 29 n2 n7 p8 n4 Q1 Q0 p4 y4 y6 m4 y5 w8 u8 vr vw
   ·rcases h.cash67 with y1|⟨y1,y8⟩
    ·exact False.elim (FQ.f1 _k25 1 y0 y1)
    ·exact FQ.g15 _k36 30 n2 n7 p8 n0 n1 n5 h.q.ha Q1 Q0 p6 ezr erz y4 y6 y8
  ·rcases h.fix with y0|⟨y0,w0,w7⟩
   ·rcases h.zeros60 with ⟨y1,y8⟩|⟨y1,y8⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩
    ·exact False.elim (FQ.f1 _k25 0 y0 y1)
    ·exact FQ.g15 _k36 31 n2 n7 p8 n1 Q1 Q0 n9 ut uv rb ezr y4 y6 y0 y8
    ·exact FQ.g15 _k37 0 n2 n7 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 m5
    ·exact FQ.g15 _k37 1 n2 n7 p8 n1 n5 Q1 Q0 n9 ut ezr erz y4 y6 y0 m5
    ·exact FQ.g15 _k37 2 n2 n7 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 y0 m1 m5
    ·exact FQ.g15 _k37 3 n2 n7 p8 n1 Q1 Q0 n9 p4 un uv rb ezr y4 y6 m5
    ·exact FQ.g15 _k37 4 n2 n7 p8 n1 Q1 Q0 n9 p4 un uv ezr erz y4 y6 m5
   ·rcases h.cash67 with y1|⟨y1,y8⟩
    ·exact False.elim (FQ.f1 _k25 1 y0 y1)
    ·exact FQ.g15 _k37 5 n2 n7 p8 n0 n1 n5 h.q.ha Q1 Q0 p6 ezr erz y4 y6 y8
  ·rcases h.noGPay with y0|⟨y0,w0⟩|y0
   ·exact False.elim (FQ.f8 _k32 0 p8 n0 n1 h.b0 h.so az hz.hw y4 y0)
   ·exact FQ.g15 _k37 6 n2 n7 p8 n0 n1 n5 h.q.ha Q1 Q0 p6 ezr erz y4 y6 w0
   ·exact FQ.g15 _k37 7 n2 n7 p8 n1 n5 Q1 Q0 p4 ezr erz az hz.hw y4 y6 y0
  ·exact FQ.g14 _k35 1 n2 n7 p8 n1 Q1 Q0 p7 ut uv uk kz kwz y4 y6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p7:=h.pay.pos;have n4:=h.q.hi;have n7:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6,x4⟩|⟨y4,y6,x4⟩|⟨y4,y6⟩
  ·rcases hf with y0|y0
   ·exact FQ.g15 _k37 8 n7 h.q.he.2 n4 h.bi h.so h.cz p7 p4 uv uk cm hg ie y6 y0
   ·exact FQ.g16 _k38 8 n7 h.q.he.1 n4 h.q.hv.1 h.q.ha h.bi h.so h.cz p7 p4 av cm hg y4 y6 y0
  ·rcases h.far1 hg more y4 with y0|y0
   ·exact FQ.g15 _k37 9 n4 h.bi h.so h.cz p7 um ut cm hg ie gr her y4 y6 y0
   ·exact FQ.g15 _k37 10 n7 n4 h.bi h.so h.cz p7 um ut uv cm ie gr y4 y6 y0
  ·exact FQ.g15 _k37 11 n7 n4 h.bi h.cz p7 um ut uv cm hg ie ef gr y4 x4
  ·exact FQ.g16 _k38 9 n7 h.q.he.2 n4 h.bi h.cz p4 h.pay.floor uv av cm ie gr her hw y4 x4
  ·exact FQ.g16 _k38 10 n7 h.q.he.2 n4 h.bi h.cz p4 h.pay.floor uv av cm ie gr her hw y4 y6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p7:=h.pay.pos;have p8:=h.q.he.1;have n0:=h.q.hv.1;have n2:=h.q.hc;have n4:=h.q.hi;have Q0:=h.cz;have Q1:=h.bi;have Q3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with y9|y9
  ·specialize eqn y9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with y0|y0
    ·exact FQ.g17 _k41 19 n2 p8 n4 n0 h.q.ha Q1 Q3 Q0 p7 p4 av hg hs hX wax0 wax1 y0
    ·exact FQ.g16 _k38 11 n2 p8 Q1 Q3 Q0 p7 um ut uv hg ie hs hX wax0 wax1 y0
   ·rcases nu with y0|y0
    ·exact FQ.g17 _k41 20 n2 p8 n4 n0 h.q.ha Q1 Q3 Q0 p7 p4 av hg hs wax0 wax2 wax3 y0
    ·exact FQ.g16 _k38 12 n2 p8 Q1 Q3 Q0 p7 um ut uv hg ie hs wax0 wax2 wax3 y0
   ·rcases nu with y0|y0
    ·exact FQ.g17 _k41 21 n2 p8 n4 n0 h.q.ha Q1 Q3 Q0 p7 p4 av hg hs wax0 wax2 wax3 y0
    ·exact FQ.g16 _k38 13 n2 p8 Q1 Q3 Q0 p7 um ut uv hg ie hs wax0 wax2 wax3 y0
   ·exact FQ.g15 _k37 12 n2 p8 n4 h.q.hs Q1 Q0 p7 p4 uk ur hs rv y9 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with y0|y0
   ·exact FQ.g17 _k41 22 p8 n4 n0 h.q.ha Q1 Q3 Q0 p7 p4 av cm hs hX xmu y9 y y0
   ·exact FQ.g16 _k38 14 p8 n4 Q1 Q3 Q0 p7 p4 ur cm ie hs rv xmu y9 y y0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p6:=h.pay.floor;have p7:=h.pay.pos;have p8:=h.q.he.1;have p9:=h.q.he.2;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n2:=h.q.hc;have n4:=h.q.hi;have n6:=h.q.ha;have n7:=h.q.hX;have Q0:=h.cz;have Q1:=h.bi;have Q2:=h.b0;have Q3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y9|⟨y9,m9⟩|⟨y9,m9⟩|⟨y9,m9⟩
  ·have extra:=mainY y9
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one y9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k32 1 n0 n1 n6 Q2 Q3 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k32 2 n0 n1 n6 Q2 Q3 hg hw high.eq wax0)
   ·exact FQ.g16 _k38 15 n2 n7 n0 n6 Q2 Q3 Q0 p7 p4 av hg ie hw high.eq wax0 wax2
   ·rcases step53 r (57) with y0|y0
    ·exact FQ.g16 _k38 16 n2 n7 n0 n6 Q2 Q3 Q0 p7 p4 av hg ie high.eq wax0 wax1 y0
    ·rcases h.uCases with y1|⟨y1,y8,m1,m5,x9⟩
     ·rcases h.vCases with y3|⟨y3,w4,m6,m4,u4,k3⟩
      ·rcases step53 k (35) with y5|y5
       ·exact FQ.g15 _k37 13 n2 n7 n0 Q2 Q3 Q0 p7 p4 ie y9 wax0 wax1 y0 y1 y5
       ·exact FQ.g15 _k37 14 n2 n7 p8 n4 Q1 Q0 p7 p4 y9 wax0 wax1 y0 y1 y3 y5
      ·exact FQ.g16 _k38 17 n2 n7 n4 Q1 Q3 Q0 p7 p4 hg ie high.eq wax0 wax1 y1 y3 w4
     ·exact FQ.g16 _k38 18 n2 n7 p8 n4 n0 Q1 Q3 Q0 p7 um hg high.eq wax0 wax1 y8 m1
   ·rcases splitGap53 h.q.hp (by decide) (25) with y0|y0
    ·rcases step53 k (37) with y1|y1
     ·exact False.elim (FQ.f8 _k32 6 n0 n1 n6 Q2 Q3 hg high.eq wax0 y1)
     ·exact FQ.g16 _k38 19 n2 n0 n6 Q2 Q0 p7 p4 av hg la high.eq wax0 wax2 wax3 y0 y1
    ·rcases h.uCases with y1|⟨y1,y8,m1,m5,x9⟩
     ·rcases h.highCash64 high with ⟨y3,w4⟩|y3|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with y5|y5
       ·exact False.elim (FQ.f2 _k26 5 y1 y3 y5)
       ·rcases step53 k (38) with w1|w1
        ·exact FQ.g15 _k37 15 n2 n0 Q2 Q3 Q0 p7 ie y9 wax0 wax2 wax3 y0 y1 y5 w1
        ·exact FQ.g15 _k37 16 n2 n4 Q1 Q3 Q0 p7 ie y9 wax0 wax2 wax3 y0 y1 y5 w1
      ·exact FQ.g16 _k38 20 n2 p8 n4 Q1 Q0 p7 p4 ie high.eq y9 wax0 wax2 wax3 y0 y1 y3
      ·exact FQ.g16 _k38 21 n2 p8 n4 n0 Q1 Q3 Q0 p7 p4 hg high.eq wax0 wax2 wax3 y1 w4
      ·exact FQ.g16 _k38 22 n2 p9 n0 Q2 Q3 Q0 p4 p6 hg ie high.eq wax0 wax2 wax3 y1 m6
     ·exact FQ.g16 _k38 23 n2 p8 n4 n0 Q1 Q3 Q0 p7 um hg high.eq wax0 wax2 wax3 y8 m1
   ·rcases splitGap53 h.q.hp (by decide) (22) with y0|y0
    ·rcases step53 r (44) with y1|y1
     ·exact False.elim (FQ.f8 _k32 3 n0 n1 n6 Q2 Q3 hg high.eq wax0 y1)
     ·rcases h.uCases with y3|⟨y3,w4,m6,m4,u4⟩
      ·exact FQ.g17 _k41 23 n2 n4 Q2 Q0 p7 p4 yn ya hg la high.eq wax0 wax1 wax2 y0 y1 y3
      ·exact False.elim (FQ.f9 _k33 0 p9 n0 n1 Q2 Q3 hg high.eq wax0 y0 m6)
    ·rcases h.uCases with y1|⟨y1,y8,m1,m5,x9⟩
     ·exact FQ.g15 _k37 17 n2 p8 n4 Q1 Q3 Q0 p7 p4 ie y9 wax0 wax1 wax2 y0 y1
     ·exact FQ.g16 _k38 24 n2 p8 n4 n0 Q1 Q3 Q0 p7 um hg high.eq wax0 wax1 wax2 y8 m1
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se y9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y0,w0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩|⟨y0,w0,w7,m0,x6⟩
     ·rcases h.cash67 with y1|⟨y1,y8⟩
      ·exact False.elim (FQ.f1 _k25 1 y0 y1)
      ·rcases splitGap53 h.q.hp (by decide) (21) with y3|y3
       ·rcases splitGap53 h.modT (by decide) (55) with y5|y5
        ·rcases step53 r (42) with w1|w1
         ·exact False.elim (FQ.f6 _k30 0 n0 n1 n6 hg ie lm w1)
         ·rcases h.vCases with w3|⟨w3,x5,k9,p2,p0,p1⟩
          ·rcases h.uCases with w6|⟨w6,x7,u9,k4,u3⟩
           ·rcases step53 k (69) with w9|w9
            ·rcases step53 b (0) with m7|m7
             ·exact FQ.g16 _k38 25 n2 n7 Q0 lm high.eq y9 wax0 y7 y8 y3 y5 w1 w3 w6 w9 m7
             ·exact FQ.g16 _k38 26 n2 n7 Q1 Q0 lm high.eq y9 wax0 y7 y8 y3 y5 w1 w3 w6 m7
            ·exact FQ.g16 _k38 27 n2 n7 n4 n6 Q1 Q0 y9 eq7 y7 y8 y3 y5 w1 w3 w6 w9
           ·exact False.elim (FQ.f6 _k30 1 p9 n0 n1 hg lm y3 u9)
          ·exact False.elim (FQ.f1 _k25 1 y0 p0)
        ·rcases step53 r (42) with w1|w1
         ·exact False.elim (FQ.f6 _k30 0 n0 n1 n6 hg ie lm w1)
         ·rcases h.vCases with w3|⟨w3,x5,k9,p2,p0,p1⟩
          ·rcases h.uCases with w6|⟨w6,x7,u9,k4,u3⟩
           ·rcases step53 T (227) with w9|w9
            ·rcases splitGap53 h.modT (by decide) (56) with m7|m7
             ·rcases step53 p (158) with x2|x2
              ·rcases step53 b (0) with m8|m8
               ·exact FQ.g16 _k38 28 n2 n7 Q0 lm high.eq y9 wax0 y7 y8 y3 w1 w3 w6 m7 x2 m8
               ·rcases step53 p (155) with x0|x0
                ·exact False.elim (FQ.f11 _k34 3 n0 un ie lm high.eq y9 wax0 y8 y3 w1 m7 x0)
                ·rcases step53 k (68) with x3|x3
                 ·exact False.elim (FQ.f8 _k32 7 n0 n1 ie lm high.eq y9 wax0 x3)
                 ·exact False.elim (FQ.f11 _k34 4 p9 Q1 un high.eq y9 eq7 y8 y3 m7 x2 m8 x3)
              ·rcases step53 b (0) with m8|m8
               ·rcases step53 i (0) with x0|x0
                ·exact FQ.g16 _k38 29 n2 n7 Q0 p6 lm high.eq y9 wax0 y7 y3 y5 w1 w3 w6 m8 x0
                ·exact FQ.g16 _k38 30 n2 n7 Q0 ie lm high.eq y9 wax0 y7 y5 w1 w3 w6 x2 m8 x0
               ·rcases step53 k (68) with x0|x0
                ·exact False.elim (FQ.f8 _k32 7 n0 n1 ie lm high.eq y9 wax0 x0)
                ·exact FQ.g16 _k38 31 n2 n7 Q1 Q0 high.eq y9 eq7 y7 y8 y3 w1 w3 w6 m7 m8 x0
             ·exact False.elim (FQ.f2 _k26 6 un w9 m7)
            ·rcases step53 k (68) with m7|m7
             ·exact False.elim (FQ.f8 _k32 7 n0 n1 ie lm high.eq y9 wax0 m7)
             ·rcases step53 p (155) with x2|x2
              ·rcases step53 b (0) with m8|m8
               ·exact FQ.g16 _k39 0 n2 n7 Q0 p6 high.eq y9 eq7 y7 y3 w1 w3 w6 w9 m7 x2 m8
               ·rcases step53 T (231) with x0|x0
                ·exact FQ.g16 _k39 1 n2 n7 Q1 Q0 high.eq y9 eq7 y7 y8 y3 w1 w3 w6 m7 m8 x0
                ·exact FQ.g16 _k39 2 n2 n7 Q1 Q0 p6 high.eq y9 eq7 y7 y3 w1 w3 w6 m7 m8 x0
              ·rcases step53 b (0) with m8|m8
               ·exact FQ.g16 _k39 3 n2 n7 Q0 p6 lm high.eq y9 wax0 y7 y3 w1 w3 w6 w9 x2 m8
               ·exact FQ.g16 _k39 4 n2 n7 Q1 Q0 high.eq y9 eq7 y7 y8 y3 w1 w3 w6 m7 x2 m8
           ·exact False.elim (FQ.f6 _k30 1 p9 n0 n1 hg lm y3 u9)
          ·exact False.elim (FQ.f2 _k26 7 un y5 p0)
       ·rcases h.vCases with y5|⟨y5,w8,m3,m2,u7,u8⟩
        ·rcases h.uCases with w1|⟨w1,x1,x8,u0,u6⟩
         ·rcases step53 p (176) with w3|w3
          ·rcases step53 T (212) with w6|w6
           ·rcases step53 k (69) with w9|w9
            ·exact False.elim (FQ.f11 _k34 5 n0 un ie lm high.eq high.w5 y9 wax0 y8 w3 w6 w9)
            ·exact FQ.g16 _k39 5 n2 n7 Q1 Q0 p6 ie high.eq y9 eq7 y7 y8 y5 w1 w3 w6 w9
           ·rcases step53 k (69) with w9|w9
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m7|m7
             ·exact False.elim (FQ.f9 _k33 4 n0 ay ie lm high.eq y9 wax0 y3 w9 m7)
             ·rcases splitGap53 h.modT (by decide) (54) with x2|x2
              ·rcases step53 r (44) with m8|m8
               ·exact False.elim (FQ.f7 _k31 0 n0 ya hg ie lm y3 m7 m8)
               ·exact FQ.g16 _k39 6 n2 n7 n0 Q1 Q0 ie high.eq high.w5 y9 wax0 y7 y8 w1 w9 x2 m8
              ·rcases step53 r (44) with m8|m8
               ·exact False.elim (FQ.f7 _k31 0 n0 ya hg ie lm y3 m7 m8)
               ·exact FQ.g16 _k39 7 n2 n7 n0 Q1 Q0 p6 ie high.eq high.w5 y9 wax0 y7 y8 w1 w9 m8
            ·exact FQ.g16 _k39 8 n2 n7 Q1 Q0 p6 ie high.eq y9 eq7 y7 y8 y3 y5 w1 w3 w9
          ·rcases step53 k (69) with w6|w6
           ·exact FQ.g16 _k39 9 n2 n7 n0 Q1 Q0 ie high.eq high.w5 y9 wax0 y7 y8 y3 w1 w3 w6
           ·exact FQ.g16 _k39 10 n2 n7 p8 n4 Q1 Q0 p6 high.eq y9 eq7 y7 y8 y3 y5 w1 w6
         ·rcases step53 k (69) with w3|w3
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with w6|w6
           ·exact False.elim (FQ.f9 _k33 4 n0 ay ie lm high.eq y9 wax0 y3 w3 w6)
           ·rcases step53 r (44) with w9|w9
            ·exact False.elim (FQ.f7 _k31 0 n0 ya hg ie lm y3 w6 w9)
            ·rcases step53 e (0) with m7|m7
             ·exact False.elim (FQ.f7 _k31 3 n0 ie high.w5 y9 wax0 w3 w9 m7)
             ·exact FQ.g16 _k39 11 n2 n7 n1 Q1 Q0 p6 um high.eq high.w5 y9 wax0 y7 y8 y5 w9 m7
          ·rcases step53 r (44) with w6|w6
           ·exact False.elim (FQ.f5 _k29 1 hg high.eq eq7 x8 w3 w6)
           ·exact FQ.g16 _k39 12 n2 n7 p8 n4 Q1 Q0 p6 um high.eq y9 eq7 y7 y8 y5 w3 w6
        ·exact False.elim (FQ.f1 _k25 1 y0 u7)
     ·rcases splitGap53 h.q.hp (by decide) (21) with y1|y1
      ·rcases step53 r (42) with y3|y3
       ·exact False.elim (FQ.f7 _k31 1 n0 n1 n6 hg lm high.eq w0 y3)
       ·rcases h.vCases with y5|⟨y5,w8,m3,m2,u7,u8⟩
        ·rcases step53 p (478) with w1|w1
         ·exact False.elim (FQ.f9 _k33 5 p9 n0 n1 high.eq y9 wax0 w0 m0 y1 w1)
         ·exact FQ.g16 _k39 13 n2 n7 Q1 Q0 ut high.eq y9 wax0 y7 y0 w7 m0 y1 y3 y5 w1
        ·exact False.elim (FQ.f7 _k31 2 p9 n1 hg high.eq high.w2 y1 y5 w8)
      ·exact FQ.g16 _k39 14 n2 n7 n4 Q1 Q0 ut ie high.eq y9 wax0 y7 y0 w0 w7 m0 y1
     ·rcases h.vCases with y1|⟨y1,y8,m1,m5,x9,k1⟩
      ·rcases step53 b (0) with y3|y3
       ·rcases step53 k (69) with y5|y5
        ·exact False.elim (FQ.f8 _k32 8 p9 lm high.eq y9 wax0 w0 y1 y5)
        ·exact FQ.g16 _k39 15 n2 n7 n4 n6 Q0 ut high.eq y9 eq7 y7 y0 w7 m0 y1 y3 y5
       ·exact False.elim (FQ.f4 _k28 0 p9 Q1 w0 y1 y3)
      ·exact False.elim (FQ.f6 _k30 2 p9 n4 high.w2 w7 y1 y8)
     ·exact FQ.g16 _k39 16 n2 n7 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 y7 y0 w0 m0
     ·exact FQ.g16 _k39 16 n2 n7 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 y7 y0 w0 m0
    ·rcases h.mains60 high with ⟨y0,w0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩|⟨y0,w0,w7,m0,x6⟩
     ·rcases h.cash67 with y1|⟨y1,y8⟩
      ·exact False.elim (FQ.f1 _k25 1 y0 y1)
      ·exact FQ.g16 _k39 17 n2 n7 p8 n4 Q1 Q0 p6 av ie lm high.eq high.w2 y9 wax1 ge8 y8
     ·exact FQ.g16 _k39 18 n2 n7 p8 n0 Q1 Q0 ut ie high.eq high.w2 y9 wax1 ge8 y0 w0 m0
     ·exact FQ.g16 _k39 19 n2 n7 n4 Q1 Q0 ut uv ie high.eq high.w2 high.w5 y9 wax1 ge8 y0 m0
     ·exact FQ.g16 _k39 20 n2 n7 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax1 ge8 y0 w0 m0
     ·exact FQ.g16 _k39 20 n2 n7 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax1 ge8 y0 w0 m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k39 21 n7 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av lm high.w2 y9 m9 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 y9 with y0|⟨y0,w0,w7⟩|y0
   ·exact FQ.g16 _k39 22 n7 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av high.eq y9 m9 y y0
   ·exact FQ.g16 _k39 23 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av lm high.w2 y9 m9 y w7
   ·exact FQ.g16 _k39 24 n7 p8 Q1 Q0 p4 p6 un av ie lm high.eq high.w2 y9 m9 y y0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k39 25 n7 p8 n4 n0 Q1 Q3 Q0 p7 p4 av cm lm high.eq high.w2 m9 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F754_2
open ProximityPrize.SubmissionBinaryLower.FQ.S
def j5:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def j6:=m 4 (a (s v3 v4) v7)
def j7:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def j8:=s (m 8 v3) (m 4 v7)
def j9:=a (a (a (a (a (a (a (m 350131330 (s v0 v1)) (m 253564521 v1)) (m (-352134858) v2)) (m 70591221 v3)) (m 218417656 (s v4 v5))) (m (-288992878) v6)) (m (-53697212) (s v7 v5))) (m 8081208 v8)
def ja:=a (a (a (a (a (a (a (m 354804608 (s v0 v1)) (m 252005935 v1)) (m (-350660378) v2)) (m 75426437 v3)) (m 212369103 (s v4 v5))) (m (-287779541) v6)) (m (-54487467) (s v7 v5))) (m 7253747 v8)
def jb:=m 2 (k 128)
def jc:=a (a j5 (k 21)) (m 15 v15)
def jd:=a (a j5 (k 31)) (m 15 v15)
def je:=m 4 (a (s v4 v7) v5)
def jf:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def jg:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def jh:=m 3 (k 128)
def ji:=s v10 (m 2 v5)
def jj:=m 5 (a (a j8 v16) v6)
def jk:=s (s j8 (k 34)) (m 31 v0)
def jl:=m (-2) (k 128)
def jm:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def jn:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def jo:=m 4 (a (s v0 v1) v2)
def jp:=s v4 v6
def jq:=m 4 v11
def jr:=s (s (s (a jj (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def js:=s (a (m 3 v6) v2) (m 2 v0)
def jt:=m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))
def ju:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def jv:=m (-6) (k 128)
def jw:=m (-3) (k 128)
def jx:=m 2 v11
def jy:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def jz:=s jq (m 2 (a v4 v0))
def gQ:=L v0 z0
def hc:=L (k 2) v0
def i5:=L jb v0
def iu:=E v0 (k 128)
def h0:=L (k 128) v0
def h5:=L (m 4 v0) v1
def iO:=L v1 (k 128)
def iZ:=L v1 jb
def j3:=L v1 jh
def j4:=L (k 2) v1
def hR:=L (s v1 (m 2 v0)) (m 4 z0)
def hS:=L (a (s v0 (m 2 v1)) z1) v2
def hT:=L v2 (s v0 (m 2 v1))
def hU:=L jb jo
def hV:=L jo (k 128)
def hh:=E jo jb
def hi:=L jh jo
def eo:=L v0 z1
def cl:=L z0 v1
def ee:=L (a v2 v1) z1
def ho:=L (n v2) v3
def i7:=L (s v4 v0) (m 2 (k 127))
def i8:=L (a (n (k 1286)) z1) v5
def i9:=L (m 4 (a (s v3 v4) v5)) (m 128 (n (k 49)))
def ia:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def ib:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def ig:=E v4 z1
def io:=E v5 z1
def e:=L z0 v0
def fR:=L (a v1 v0) z1
def f:=L z0 v2
def iv:=L (n v1) v3
def iw:=L (a (a (s (s (s (m 8 v3) (m 4 v4)) (k 34)) (m 31 v1)) v2) v5) v6
def ix:=L (a v1 v0) v5
def iy:=L v6 (k 5069)
def iz:=L v4 (n (k 1286))
def dR:=L z0 v3
def fS:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def gY:=L (s (m 2 v5) (m 2 v2)) v6
def gZ:=L v5 (a v7 v2)
def iA:=E je (k 128)
def h1:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def iB:=E je jb
def iC:=L jh je
def h2:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def fT:=L (k 128) v6
def h3:=L (a v7 z1) v5
def h4:=E v5 (s (a (m 2 v6) v2) v7)
def iD:=E je (m 0 (k 128))
def iE:=E je (m 1 (k 128))
def hN:=E je jh
def iF:=L v4 (k 69)
def iG:=L v4 (a v3 v2)
def iH:=L (a (s (m 5 (s (s (s (m 8 v3) (m 4 v5)) (k 34)) (m 31 v2))) (m 40 v6)) (k 66)) (m 3 (a (a v7 (m 8 v8)) (m 4 v4)))
def iI:=L v8 z0
def iJ:=L (s v6 v0) (m 2 (k 127))
def iK:=L v5 (n (k 1286))
def iL:=L v7 (k 5073)
def iM:=L (k 128) v4
def iN:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def iP:=E v6 (s (a (m 2 v4) v2) v8)
def iQ:=E (m 4 (a (s v5 v8) v6)) jh
def iR:=L (s v8 v0) (m 2 (k 57))
def iS:=L v7 z0
def iT:=E v5 (s (a (m 2 v6) v8) v7)
def iU:=L (s (a (a (s (m 2 v7) v5) z1) v0) v8) (s (a (m 3 v0) v1) (m 2 v2))
def iV:=E v3 (s (a (m 2 v4) v5) v6)
def iW:=E v4 (k 128)
def iX:=E (m 4 (a (s v7 v6) v3)) (m 6 (k 128))
def iY:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def j0:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def j1:=L (s v6 v0) (m 2 (k 42))
def j2:=L v8 (k 373)
def W:=T (a (a (a (a (a (a j9 (m 5874501 v9)) (m 11771313 v10)) (m 100 v11)) (m 11745114 v12)) (m 5755792 v13)) (m 3287209 v14)) z0
def c:=L z0 v8
def b:=L v1 v0
def o:=L z0 v11
def i:=L z0 v9
def t:=L z0 v10
def bm:=L z0 v5
def f4:=L (a v6 v5) (a v4 v0)
def b0:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def x:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dk:=L z0 (a (a v3 v7) v0)
def fU:=E (a (s v3 v4) v7) z0
def d:=L z0 v12
def bk:=L z0 v13
def hO:=L z0 v14
def U:=L (k 128) v11
def bG:=L (m 0 (k 128)) v14
def j:=L (n (k 128)) v12
def g:=L (m 2 v5) v10
def bi:=L (a v2 v5) z1
def dD:=L v5 (a v3 v0)
def b8:=L (a (a v6 v0) v2) z1
def ev:=L (m 2 v2) (a v3 v0)
def fV:=L j6 (n (k 128))
def ew:=L (m 3 j6) v13
def hP:=L jl v14
def hQ:=L j6 jl
def hd:=L (a jv (m 1 j6)) v14
def b3:=T (a (a (a (a (a (a ja (m 5852440 v9)) (m 8534891 v10)) (m 100 v11)) (m 11793789 v12)) (m 1394870 v13)) (m 9437257 v14)) z0
def V:=L (a v0 v2) z1
def D:=L z0 v4
def eS:=L (s (m 5 jk) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def y:=E j6 (k 128)
def N:=L (m (-4) (k 128)) v13
def l:=L v10 z0
def bd:=L v15 (a (a (m 2 v4) v0) z1)
def A:=L jw v14
def e9:=L v3 (s v15 (m 2 v7))
def d1:=L (a v4 (m 2 v7)) (m 2 v15)
def ea:=L (s j7 (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bI:=L v15 z1
def h:=L z0 v6
def fA:=L z0 (a jc jy)
def cw:=L v6 v4
def ek:=L z0 (a jc ju)
def fB:=L z0 (a jc jn)
def el:=L z0 (a (m 6 jc) jf)
def gR:=L z0 (a (m 12 jc) jg)
def em:=L v7 (a v4 v0)
def co:=L (s j7 (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def cM:=L v6 z0
def eT:=L z0 (a jd jy)
def eU:=L z0 (a jd ju)
def eV:=L z0 (a jd jn)
def eW:=L z0 (a (m 6 jd) jf)
def eX:=L z0 (a (m 12 jd) jg)
def he:=L z0 (a jc jt)
def bq:=L v6 z1
def hf:=L v15 (m 2 v4)
def eb:=L (s j7 (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def cG:=L (s j7 (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def hg:=L z0 (a jd jt)
def cp:=L (s j7 (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def dB:=L (a (a jk v15) v6) v9
def dg:=L (a v2 (m 3 v5)) v15
def cN:=L (s (a (a (s (m 5 (a (a j8 v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bX:=E j6 jb
def ch:=L (m (-8) (k 128)) v13
def bj:=L jv v14
def cO:=L (s (a (s (m 5 (a (a j8 v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bY:=L jh j6
def ci:=L (m (-12) (k 128)) v13
def gS:=L z0 v15
def B:=T (a (a (a (a (a (a (a (a j9 (m 352142858 v6)) (m 5874501 v9)) (m 11771313 v10)) (m (-118499842) v11)) (m 100 v12)) (m 11745114 v13)) (m 5755792 v14)) (m 3287209 v15)) z0
def w:=L (n (k 128)) v13
def dH:=L (n v0) v3
def bl:=L (s v11 (k 128)) v8
def q:=L (a v0 v2) v6
def en:=L (a (s (m 5 jk) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def cj:=L (a (m (-12) (k 128)) (m 3 j6)) v14
def bV:=L (s jx v0) v4
def cP:=L (a jv (m 1 j6)) v15
def fC:=L jp (m 2 (k 127))
def hW:=L j6 (m 128 (n (k 49)))
def hX:=L v7 (n (k 1286))
def gT:=L (m 128 (a (n (k 49)) z1)) j6
def hY:=L (a (k 5069) z1) v9
def z:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bA:=L v5 z1
def hj:=L z0 j6
def be:=L jv v15
def bB:=L (m (-12) (k 128)) v14
def ck:=L jb v11
def bZ:=E v8 v11
def d2:=E v11 jh
def d3:=L jx (m 3 v8)
def ec:=L (m 4 (k 128)) v11
def ed:=L (m 4 (k 128)) v8
def hk:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dI:=L v11 v4
def hl:=L jb j6
def fD:=L (s (m 3 j6) (m 15 (k 128))) v14
def dJ:=L (m 2 v5) (a v4 v0)
def bp:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def ep:=L (m 2 v2) v4
def bg:=E v11 (k 128)
def hm:=L (m 4 (k 128)) v13
def dh:=L (m 9 (k 128)) v14
def fE:=L (m 6 (k 128)) v15
def d4:=E j6 jh
def cc:=L (m (-4) (k 128)) v15
def eY:=L (m 2 (a (k 57) z1)) jp
def cd:=L v5 z0
def gU:=L (m 4 (a z0 z1)) ji
def cQ:=E j6 (m 5 (k 128))
def bJ:=L (m 0 (k 128)) v15
def fF:=L (a (k 89) z1) v4
def hn:=L v3 (k 83)
def hZ:=L ji (m 4 (k 66))
def i0:=L (m 4 (a (k 66) z1)) ji
def i1:=L (s (m 2 v7) (m 2 v0)) v15
def I:=T (a (a (a (a (a (a (a (a ja (m 350668378 v6)) (m 5852440 v9)) (m 8534891 v10)) (m (-116346527) v11)) (m 100 v12)) (m 11793789 v13)) (m 1394870 v14)) (m 9437257 v15)) z0
def i2:=L v7 (k 141)
def i3:=L (a (k 141) z1) v7
def bx:=L (a (a jk v16) v6) v9
def J:=L (a v2 (m 3 v5)) v16
def i4:=L (m 2 (a (k 127) z1)) jp
def cx:=E v11 jb
def b1:=L z0 v16
def cq:=L v2 z0
def i6:=L (a (s jj (m 18 v10)) (m 10 v5)) v9
def fG:=L j6 z0
def cR:=L (a jx v16) (a v7 v4)
def er:=L (a (k 128) v6) v4
def es:=L v7 v4
def hp:=L (m 5 (k 128)) j6
def ce:=L (m (-4) (k 128)) v14
def di:=L (m 7 (k 128)) j6
def fH:=L v16 (k 128)
def et:=L (m (-5) (k 128)) v14
def cy:=L jz v16
def fI:=L v16 jb
def cS:=L jb v13
def eu:=L jb v14
def fJ:=L v16 (s jq (k 128))
def hq:=L (a v4 z1) v7
def M:=E v7 (s (a jx v16) v4)
def hr:=L (m (-9) (k 128)) v14
def hs:=L (a (k 69) z1) v3
def ht:=L (a z0 z1) v0
def hu:=L v16 z1
def hv:=L (k 2) v16
def fK:=L (k 2) v10
def eZ:=L (k 3) v16
def hw:=E j6 (m 4 (k 128))
def bN:=L jl v15
def hx:=L v4 (k 89)
def hy:=L v16 z0
def hz:=L (a z0 z1) v16
def hA:=L (a (k 83) z1) v3
def hB:=E v2 z1
def hC:=E v16 z1
def bn:=G (m 2 (s (m 3 v4) jx)) (a (m 3 (s v16 v0)) v6)
def bz:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cr:=E j6 (m 6 (k 128))
def cT:=L (s (a (a (s jj (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def cs:=L jw v15
def fL:=L js jm
def gV:=L jp (m 2 (k 42))
def hD:=L (a (k 373) z1) v9
def dK:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def dL:=L (s jr (m 20 jm)) (m 2 v9)
def fM:=L (m 2 (a (k 42) z1)) jp
def fN:=L (k 2) js
def dM:=L (s jr (m 20 js)) (m 2 v9)
def dN:=L jm z0
def dO:=L (s (s (a jj (m 35 v6)) (k 25)) (m 21 v0)) v9
def dP:=L (m (-8) (k 128)) v14
def f0:=L (m 5 v7) (a (a (s (a jq (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dQ:=L (m 8 (k 128)) j6
def hE:=L j6 (m 9 (k 128))
def hF:=E j6 (m 10 (k 128))
def dC:=L (m 11 (k 128)) j6
def hG:=L j6 (m 15 (k 128))
def hH:=L (m 17 (k 128)) j6
def ic:=L ji (m 4 (k 46))
def ie:=L (m 4 (a (k 46) z1)) ji
def ih:=L ji (m 4 (k 42))
def ii:=L (m 4 (a (k 42) z1)) ji
def ij:=L jp (m 2 (k 43))
def ik:=L (m 2 (a (k 43) z1)) jp
def il:=L jp (m 2 (k 85))
def im:=L (m 2 (a (k 85) z1)) jp
def cf:=L (m 4 (s (s (a v16 jx) v7) v4)) v17
def hI:=L v17 (k 128)
def hJ:=L v17 jb
def fO:=L v17 jh
def dj:=L (s v17 (k 128)) v13
def hK:=L (s v16 (k 128)) v13
def fP:=L (a jl (m 2 v16)) v15
def ef:=L (a jw (m 3 v17)) v14
def f1:=L jz v17
def hL:=L jq v13
def ip:=L jq v16
def f2:=L (a jl (m 2 v17)) v15
def f3:=L (a jw (m 3 v18)) v14
def gW:=L (m 4 (s (s (a v16 jx) v7) v4)) v18
def fQ:=L jz v18
def hM:=L (s v18 (k 128)) v13
def gX:=L (a jl (m 2 v18)) v15
def iq:=L jq v18
def ir:=E v3 (s v4 v7)
def it:=L v18 (s jq (k 128))
def r:Int:=400
def b2:Int:=1200
def b4:Int:=32324832
def b5:Int:=13148836
def b6:Int:=23023168
def b7:Int:=46980456
def b9:Int:=29014988
def ba:Int:=37749028
def bb:Int:=47175156
def bc:Int:=5579480
def bf:Int:=386267236
def bh:Int:=411194692
def bo:Int:=658881776
def br:Int:=11749002
def bs:Int:=329440888
def bt:Int:=39446508
def bu:Int:=282355636
def bv:Int:=69069504
def bw:Int:=140941368
def bC:Int:=113247084
def bD:Int:=11704880
def bE:Int:=141525468
def bF:Int:=16738440
def bH:Int:=600
def bK:Int:=141255756
def bL:Int:=315763272
def bM:Int:=70494012
def bO:Int:=23409760
def bP:Int:=281623708
def bQ:Int:=757799760
def bR:Int:=87044964
def bS:=-188081241
def bT:Int:=34139564
def bU:Int:=96974496
def bW:Int:=117048800
def ca:=-192475237
def cb:Int:=1233584076
def cg:Int:=23498004
def cm:Int:=458286703
def cn:Int:=47085252
def ct:Int:=631526544
def cu:Int:=70470684
def cv:Int:=825397660
def cz:Int:=1670837776
def cA:Int:=19723254
def cB:Int:=34534752
def cC:Int:=35247006
def cD:Int:=400917656
def cE:Int:=48487248
def cF:Int:=70229280
def cH:Int:=102418692
def cI:Int:=2000
def cJ:Int:=2414235248
def cK:Int:=36803203
def cL:Int:=70627878
def cU:Int:=170697820
def cV:Int:=188745140
def cW:Int:=235875780
def cX:Int:=27897400
def cY:Int:=33548497
def cZ:Int:=385135684
def d0:Int:=70762734
def d5:Int:=1257776740
def d6:Int:=145074940
def d7:Int:=211773663
def d8:Int:=226279311
def d9:Int:=35114640
def da:Int:=367627191
def db:Int:=390512727
def dc:Int:=43522482
def dd:Int:=51209346
def de:Int:=56623542
def df:Int:=8369220
def dl:Int:=11511584
def dm:Int:=166888164
def dn:Int:=1698443148
def dp:Int:=188081241
def dq:Int:=192475237
def dr:Int:=193133618
def ds:Int:=23490228
def dt:Int:=328823792
def du:Int:=423901736
def dv:Int:=497153732
def dw:Int:=519655616
def dx:Int:=603558812
def dy:Int:=618449765
def dz:Int:=6574418
def dA:Int:=991913544
def dE:Int:=1058947164
def dF:Int:=1192286832
def dG:Int:=378899880
def dS:=-2414235248
def dT:Int:=1052544240
def dU:Int:=117490020
def dV:Int:=1361691008
def dW:Int:=16162416
def dX:Int:=188921696
def dY:Int:=284183109
def dZ:Int:=301779406
def e0:Int:=351146400
def e1:Int:=35313939
def e2:Int:=354383236
def e3:Int:=371069859
def e4:Int:=722687784
def e5:Int:=754666044
def e6:Int:=7981659
def e7:Int:=844871124
def e8:Int:=947289816
def eg:Int:=11771313
def eh:Int:=1202093852
def ei:Int:=377333022
def ej:Int:=5852440
def ey:Int:=107465104
def ez:Int:=1221948416
def eA:Int:=129046895
def eB:Int:=1484279436
def eC:Int:=14874869
def eD:Int:=1546560768
def eE:Int:=163331344
def eF:Int:=1958167
def eG:Int:=2473799060
def eH:Int:=2501539956
def eI:Int:=397428944
def eJ:Int:=423547326
def eK:Int:=483556906
def eL:Int:=52833443
def eM:Int:=64656577
def eN:Int:=661647976
def eO:Int:=732133772
def eP:Int:=735254382
def eQ:Int:=8534891
def eR:Int:=94460848
def f5:=-494759812
def f6:=-96974496
def f7:Int:=1015065756
def f8:Int:=1089492024
def f9:Int:=1158801708
def fa:Int:=11726691
def fb:Int:=1374636028
def fc:Int:=1402641512
def fd:Int:=1479203608
def fe:Int:=1643535264
def ff:Int:=176235030
def fg:Int:=214930208
def fh:Int:=247666706
def fi:Int:=25604673
def fj:Int:=2963552448
def fk:Int:=315106220
def fl:Int:=3157632720
def fm:Int:=325190784
def fo:Int:=332467488
def fp:Int:=384551904
def fq:Int:=490580946
def fr:Int:=568366218
def fs:Int:=5874501
def ft:Int:=619531944
def fu:Int:=693345756
def fv:Int:=713928460
def fw:Int:=78326680
def fx:Int:=849623792
def fy:Int:=870802016
def fz:Int:=992794112
def fW:=-1484279436
def fX:=-577425711
def fY:Int:=1086599421
def fZ:Int:=1101279808
def g0:Int:=1161540956
def g1:Int:=116239591
def g2:Int:=117937890
def g3:Int:=123401587
def g4:Int:=1250769978
def g5:Int:=128399117
def g6:Int:=1297022930
def g7:Int:=1344152804
def g8:Int:=164709439
def g9:Int:=1716156086
def ga:Int:=175573200
def gb:Int:=1762800008
def gc:Int:=1801215650
def gd:Int:=1808167427
def gf:Int:=2048970036
def gg:Int:=2116547424
def gh:Int:=211839313
def gi:Int:=221855744
def gj:Int:=222167392
def gk:Int:=2330935708
def gl:Int:=247602710
def gm:Int:=252599920
def gn:Int:=2602050304
def go:Int:=262173692
def gp:Int:=2646614896
def gq:Int:=285558016
def gr:Int:=330637848
def gs:Int:=352470060
def gu:Int:=3561649912
def gv:Int:=361343892
def gw:Int:=377132185
def gx:Int:=378990200
def gy:Int:=390934871
def gz:Int:=419703634
def gA:Int:=465356808
def gB:Int:=470808500
def gC:Int:=494161332
def gD:Int:=515520256
def gE:Int:=526272120
def gF:Int:=541168646
def gG:Int:=566235420
def gH:Int:=6256894572
def gI:Int:=628888370
def gJ:Int:=650854545
def gK:Int:=680845504
def gL:Int:=6965010480
def gM:Int:=707627340
def gN:Int:=708007992
def gO:Int:=800572736
def gP:Int:=879115808
def h6:=-145074940
def h7:=-1880812410
def h8:=-190525085
def h9:=-195348177
def ha:=-211757733
def hb:=-376162482
@[reducible] def c0:List FQ.C:=[p [gQ,hc] [1,1],p [hc,gQ] [1,1],p [i5,iu] [1,1]]
@[reducible] def c1:List FQ.C:=[p [h0,h5,iO] [4,1,1],p [h0,h5,iZ] [4,1,1],p [h0,h5,j3] [4,1,1],p [gQ,j4,hR] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [hS,hT] [1,1],p [hU,hV] [1,1],p [hh,hi] [1,1],p [hi,hh] [1,1]]
@[reducible] def c3:List FQ.C:=[p [eo,cl,ee,ho,i7,i8,i9] [4,4,4,4,4,4,1],p [eo,cl,ia,ib,ig,io] [2,1,1,1,-3,1]]
@[reducible] def c4:List FQ.C:=[p [e,fR,f,iv,iw,ix,iy,iz] [39,38,1,8,1,1,1,4]]
@[reducible] def c5:List FQ.C:=[p [e,cl,ee,dR,fS,gY,gZ,iA,h1] [1,51,43,2,2,1,4,-1,1],p [e,cl,ee,dR,fS,gY,gZ,iB,h1] [1,51,43,2,2,1,4,-1,1],p [e,cl,ee,dR,fS,gY,gZ,iC,h1] [1,51,43,2,2,1,4,1,1],p [e,fR,f,dR,h2,fT,h3,h4,iD] [14,6,1,2,2,2,5,-1,1],p [e,fR,f,dR,h2,fT,h3,h4,iE] [14,6,1,2,2,2,5,-1,1],p [e,fR,f,dR,h2,fT,h4,hN,iF] [56,24,4,8,8,8,-4,-1,20]]
@[reducible] def c6:List FQ.C:=[p [eo,cl,ee,ho,iG,iH,iI,iJ,iK,iL] [40,195,195,28,12,1,24,40,20,3],p [eo,cl,f,dR,iM,iN,iP,iQ,iR,iS] [8,8,4,4,12,2,-6,1,10,8],p [eo,cl,ee,dR,fS,fT,h3,iT,hN,iU] [4,8,2,2,2,4,2,-2,1,2],p [eo,cl,ee,iV,iW,iX,iY,j0,j1,j2] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c7:List FQ.C:=[p [W,c,e,b,o,i,t,bm,f4,b0,x,dk,fU,d,bk,hO] [1,8081208,16334640,96566809,100,fs,eg,51762997,112925449,51778996,124288433,15999,-70575222,11745114,5755792,3287209],p [W,c,e,b,i,t,bm,f4,b0,x,dk,fU,d,bk,U,bG] [1,8081208,16334640,96566809,fs,eg,51762997,112925449,51778996,124288433,15999,-70575222,11745114,5755792,100,3287209],p [W,c,j,e,b,o,i,g,bi,dD,b8,ev,dk,fV,ew,hP] [3,24243624,35235342,760645566,289700427,300,17623503,e1,96920750,326612704,866978634,46252595,gC,112011114,17267376,9861627],p [W,c,j,e,b,i,g,bi,dD,b8,ev,dk,fV,ew,U,bG] [3,24243624,35235342,760645566,289700427,17623503,e1,96920750,326612704,866978634,46252595,gC,112011114,17267376,300,9861627],p [W,c,j,e,b,o,i,g,bi,dD,b8,ev,dk,ew,hQ,hd] [3,24243624,35235342,760645566,289700427,300,17623503,e1,96920750,326612704,866978634,46252595,gC,17267376,102149487,9861627],p [b3,c,e,b,o,i,t,bm,f4,b0,x,dk,fU,d,bk,hO] [1,7253747,9626680,102798673,100,ej,eQ,45400286,112449352,45416285,129913904,15999,-75410438,11793789,1394870,9437257],p [b3,c,e,b,i,t,bm,f4,b0,x,dk,fU,d,bk,U,bG] [1,7253747,9626680,102798673,ej,eQ,45400286,112449352,45416285,129913904,15999,-75410438,11793789,1394870,100,9437257],p [b3,c,j,f,V,D,b,g,eS,b0,x,y,N,l,U,bG] [12,bR,bE,6266778476,3567994028,191988,cb,597946332,bO,489802044,fj,-460376911,bF,1057361880,b2,bC],p [b3,c,j,e,b,o,i,g,bi,dD,b8,ev,dk,fV,ew,hP] [4,b9,bb,1007959744,bh,r,bO,bT,112902316,450345100,1151118164,69310516,ct,195630663,bc,ba],p [b3,c,j,e,b,i,g,bi,dD,b8,ev,dk,fV,ew,U,bG] [4,b9,bb,1007959744,bh,bO,bT,112902316,450345100,1151118164,69310516,ct,195630663,bc,r,ba],p [b3,c,j,e,b,o,i,g,bi,dD,b8,ev,dk,ew,hQ,hd] [4,b9,bb,1007959744,bh,r,bO,bT,112902316,450345100,1151118164,69310516,ct,bc,157881635,ba]]
@[reducible] def c8:List FQ.C:=[p [W,c,j,f,V,b,o,bd,g,eS,b8,b0,y,N,l,A,e9] [2,dW,ds,68111614,99934726,dr,200,eK,93757600,3916334,483524908,eR,h9,dl,164206990,dz,eK],p [W,c,j,f,D,b,o,g,b8,x,y,N,l,A,d1,ea,bI] [8,64649664,93960912,995400642,1322105155,772534472,800,bo,106466422,2087986582,hb,46046336,564711272,26297672,158100561,cg,551181162],p [W,c,j,h,f,D,b,o,bd,g,b8,x,y,N,l,A,fA] [4,b4,b7,962396232,f8,dX,bf,r,dU,bs,dt,eh,bS,b6,bu,b5,br],p [W,c,j,f,V,D,b,o,bd,cw,g,x,y,N,l,A,ek] [4,b4,b7,fp,dt,352534056,bf,r,dU,71367680,bs,eO,bS,b6,bu,b5,br],p [W,c,j,h,f,V,D,b,o,g,x,y,N,l,A,d1,fB] [4,b4,b7,281102380,ft,dt,fh,bf,r,bs,fx,bS,b6,bu,b5,ff,br],p [W,c,j,f,V,D,b,o,bd,cw,g,x,y,N,l,A,el] [4,b4,b7,fp,dt,391697396,bf,r,fw,32204340,bs,eO,bS,b6,bu,b5,eF],p [W,c,j,h,f,V,D,b,o,bd,g,x,y,N,l,A,gR] [8,64649664,93960912,92244680,1082410528,657647584,847803472,772534472,800,fw,bo,1620920904,hb,46046336,564711272,26297672,eF],p [W,c,j,D,b,o,g,x,em,y,N,l,A,co,cM,bI,eT] [40,323248320,469804560,8465692800,3862672360,4000,3294408880,7689262930,105000150,h7,230231680,2823556360,131488360,eL,373456125,2231569060,eM],p [W,c,j,D,b,o,g,b0,x,y,N,l,A,co,cM,bI,eU] [40,323248320,469804560,7924127180,3862672360,4000,1459711720,1834697160,5208000000,h7,230231680,988859200,131488360,eL,2313153435,2231569060,eM],p [W,c,j,D,b,o,g,b0,x,y,N,l,A,co,cM,bI,eV] [80,646496640,939609120,14555122820,7725344720,8000,2919423440,3669394320,10416000000,-3761624820,460463360,1977718400,262976720,170323463,4949589755,3170006580,eM],p [W,c,j,D,b,o,g,b0,x,y,N,l,A,co,cM,bI,eW] [260,2101114080,3053729640,49567129360,25107370340,26000,8194994640,13218663080,32558868460,-12225280665,1496505920,5134453260,854674340,375745668,14550573000,13858633120,eM],p [W,c,j,D,b,o,g,b0,x,y,N,l,A,co,cM,bI,eX] [560,4525476480,6577263840,108351517440,54077413040,56000,20435964080,25685760240,72912000000,-26331373740,3223243520,13844028800,1840837040,868981356,33030713860,28655703760,eM],p [W,c,j,h,f,V,D,b,o,bd,g,x,y,N,l,A,fA] [4,b4,b7,633572440,f8,dt,dX,bf,r,dU,bs,eh,bS,b6,bu,b5,br],p [W,c,j,V,D,b,o,bd,g,x,y,N,l,A,cM,he,ek] [100,808120800,1174511400,6297835280,12520302920,9656680900,10000,4860010020,8236022200,14457825260,-4702031025,575579200,7058890900,328720900,5629711040,96137976,197587074],p [W,c,j,f,V,D,b,o,g,x,y,N,l,A,co,cM,fB] [4,b4,b7,267061884,211333772,541391756,bf,r,bs,eO,bS,b6,bu,b5,fs,100740185,fs],p [W,c,j,f,V,D,b,o,bd,g,x,y,N,l,A,cM,el] [4,b4,b7,fp,dt,du,bf,r,fw,bs,eO,bS,b6,bu,b5,32204340,eF],p [W,c,j,bq,e,f,b,o,t,bm,b0,x,y,N,A,co,hf] [4,b4,b7,176171034,258626308,433571504,bf,r,cn,bo,bo,go,bS,b6,b5,br,gs],p [W,c,j,f,V,D,b,o,g,b8,x,y,N,l,A,d1,eb] [4,b4,b7,ft,81221082,fh,bf,r,bs,gl,fx,bS,b6,bu,b5,ff,br],p [W,c,j,h,f,D,b,o,g,x,y,N,l,A,cG,eT,bI] [80,646496640,939609120,3953930705,3590007180,16931385600,7725344720,8000,6588817760,17701863880,-3761624820,460463360,5647112720,262976720,eL,182146597,6048141410],p [W,c,j,D,b,o,cw,g,b0,x,y,N,l,A,hg,eU,bI] [40,323248320,469804560,6931809820,3862672360,4000,992317360,1459711720,1834697160,5208000000,h7,230231680,988859200,131488360,eL,eM,2231569060],p [W,c,j,f,V,D,b,o,bd,g,b8,x,y,N,l,A,ek] [4,b4,b7,fp,257456112,du,bf,r,dU,bs,71367680,eO,bS,b6,bu,b5,br],p [W,c,j,f,V,D,b,o,g,x,em,y,N,l,A,cG,eV] [44,355573152,516785016,3450359504,3264591652,4662919096,4248939596,4400,3623849768,7839850802,1153540850,-2068893651,253254848,3105911996,144637196,cC,93992016],p [W,c,j,D,b,o,cw,g,b0,x,y,N,l,A,cG,eW,bI] [500,4040604000,5872557000,82947428440,48283404500,50000,18154676760,14603464560,26576646440,61457068060,-23510155125,2877896000,8717808060,1643604500,375745668,182146597,37345517320],p [W,c,j,f,V,D,b,o,bd,g,b8,x,y,N,l,A,el] [4,b4,b7,fp,296619452,du,bf,r,fw,bs,32204340,eO,bS,b6,bu,b5,eF],p [W,c,j,D,b,o,cw,g,b0,x,y,N,l,A,cG,eX,bI] [1040,8404456320,12214918560,175882148540,100429481360,104000,40238921380,37952504720,47702126160,135408000000,-48901122660,5986023680,25710339200,3418697360,868981356,182146597,76804372360],p [W,c,j,f,V,D,b,o,bd,g,x,em,y,N,l,A,gR] [8,64649664,93960912,897921168,657647584,847803472,772534472,800,fw,bo,1528676224,92244680,hb,46046336,564711272,26297672,eF],p [W,c,j,h,f,D,b,o,g,x,y,N,l,A,cp,eT,bI] [60,484872480,704706840,1842737365,1900003740,13755208060,5794008540,6000,4941613320,12748063480,-2821218615,345347520,4235334540,197232540,eL,g3,4932356880],p [W,c,j,f,D,b,o,t,bm,b0,x,y,N,A,cp,eU,bI] [60,484872480,704706840,5618624230,10661881945,5794008540,6000,706278780,1239489070,5561357855,7812000000,-2821218615,345347520,197232540,eL,g3,4932356880],p [W,c,j,f,V,D,b,o,g,x,em,y,N,l,A,cp,eV] [20,161624160,234902280,1872751190,1644118960,2119508680,1931336180,cI,1647204440,3635664695,612454265,-940406205,115115840,1411778180,65744180,17623503,41121507],p [W,c,j,D,b,o,cw,g,b0,x,y,N,l,A,cp,eW,bI] [380,3070859040,4463143320,66496905760,36695387420,38000,16352624880,11399229600,19897654760,47007968260,-17867717895,2187200960,6926130660,1249139420,375745668,g3,31238260240],p [W,c,j,D,b,o,cw,g,b0,x,y,N,l,A,cp,eX,bI] [800,6464966400,9396091200,142981103180,77253447200,80000,36634817620,29194234400,36693943200,104160000000,-37616248200,4604633600,19777184000,2629767200,868981356,g3,65764758400],p [W,c,j,f,V,b,bd,g,eS,b8,b0,y,N,l,U,bG,e9] [2,dW,ds,68111614,99934726,dr,eK,93757600,3916334,483524908,eR,h9,dl,164206990,200,dz,eK]]
@[reducible] def c9:List FQ.C:=[p [W,c,j,h,f,V,D,b,bd,g,x,y,N,l,U,bG,ea] [4,b4,b7,104867350,f8,dt,dX,bf,dU,bs,eh,bS,b6,bu,r,b5,br],p [W,c,j,bq,f,b,bd,t,bm,b8,b0,x,y,N,U,bG,co] [4,b4,b7,82327282,527415256,bf,gs,cn,bo,93843752,bo,go,bS,b6,r,b5,br],p [W,c,j,f,V,D,b,g,b8,x,y,N,l,U,bG,d1,eb] [4,b4,b7,ft,81221082,fh,bf,bs,gl,fx,bS,b6,bu,r,b5,ff,br],p [W,c,j,bq,e,b,bd,t,bm,eS,b8,b0,y,N,U,bG,cG] [300,2424362400,3523534200,6106563585,19763786072,28970042700,58026828720,1037957244,6688817232,103893194,48288788640,28675834380,-13586627105,1726737600,30000,986162700,725335359],p [W,c,j,bq,e,b,bd,t,bm,b8,b0,x,y,N,U,bG,cp] [4,b4,b7,139782458,177524864,bf,822430140,cn,dX,506348656,du,27193652,bS,b6,r,b5,br],p [W,c,j,h,f,V,D,b,o,dB,dg,b0,x,y,N,cN,A] [4,b4,b7,423473987,gd,g5,gh,bf,r,fa,70583256,g8,g7,ha,b6,eg,b5],p [W,c,j,h,f,V,D,b,dB,dg,b0,x,y,N,cN,U,bG] [4,b4,b7,423473987,gd,g5,gh,bf,fa,70583256,g8,g7,ha,b6,eg,r,b5],p [W,c,j,h,f,V,D,b,o,dB,dg,b0,x,bX,ch,cN,bj] [4,b4,b7,423473987,gd,g5,gh,bf,r,fa,70583256,g8,g7,ha,b6,eg,b5],p [W,c,j,h,f,V,D,b,o,dg,b0,x,bX,ch,cO,cN,bj] [4,b4,b7,454745163,1995794483,222212645,94572403,bf,r,dU,94349293,1437966332,-227393321,b6,3908897,eg,b5],p [W,c,j,bq,f,b,o,bd,t,bm,b8,b0,bX,ch,cO,e9,bj] [2,dW,ds,64551302,1533936,dr,200,424811896,23542626,eR,281901916,211950868,h9,dl,3916334,eK,dz],p [W,c,j,h,f,V,D,b,o,bd,g,x,bX,ch,l,ea,bj] [4,b4,b7,104867350,f8,dt,dX,bf,r,dU,bs,eh,bS,b6,bu,br,b5],p [W,c,j,bq,f,b,o,bd,t,bm,b8,b0,x,bX,ch,co,bj] [4,b4,b7,82327282,527415256,bf,r,gs,cn,bo,93843752,bo,go,bS,b6,br,b5],p [W,c,j,f,V,D,b,o,g,b8,x,bX,ch,l,d1,eb,bj] [4,b4,b7,ft,81221082,fh,bf,r,bs,gl,fx,bS,b6,bu,ff,br,b5],p [W,c,j,bq,e,b,o,bd,t,bm,b8,b0,bX,ch,cO,cG,bj] [300,2424362400,3523534200,8703893435,21529970370,28970042700,30000,56468430810,3531393900,14169127200,42055197000,31792630200,-13586627105,1726737600,103893194,725335359,986162700],p [W,c,j,bq,e,b,o,bd,t,bm,b8,b0,x,bX,ch,cp,bj] [4,b4,b7,139782458,177524864,bf,r,822430140,cn,dX,506348656,du,27193652,bS,b6,br,b5],p [W,c,j,h,f,D,b,o,dB,dg,b8,b0,x,bY,ci,cN,bj] [4,b4,b7,551873104,gd,gh,bf,r,fa,70583256,g5,g8,g7,211757733,b6,eg,b5],p [W,c,j,h,f,V,gS,b,o,dg,b0,x,bY,ci,cO,cN,bj] [12,bU,bw,1647952698,6365673061,666637935,189144806,f9,b2,163325254,566765088,4313898996,682179963,bv,fa,e1,bt],p [W,c,j,bq,f,b,o,bd,t,bm,b8,b0,bY,ci,cO,e9,bj] [2,dW,ds,64551302,1533936,dr,200,424811896,23542626,eR,281901916,211950868,195348177,dl,3916334,eK,dz],p [W,c,j,h,f,V,D,b,o,bd,g,x,bY,ci,l,ea,bj] [4,b4,b7,104867350,f8,dt,dX,bf,r,dU,bs,eh,dp,b6,bu,br,b5],p [W,c,j,bq,f,b,o,bd,t,bm,b8,b0,x,bY,ci,co,bj] [4,b4,b7,82327282,527415256,bf,r,gs,cn,bo,93843752,bo,go,dp,b6,br,b5],p [W,c,j,f,V,D,b,o,g,b8,x,bY,ci,l,d1,eb,bj] [4,b4,b7,ft,81221082,fh,bf,r,bs,gl,fx,dp,b6,bu,ff,br,b5],p [W,c,j,bq,e,b,o,bd,t,bm,b8,b0,bY,ci,cO,cG,bj] [300,2424362400,3523534200,8703893435,21529970370,28970042700,30000,56468430810,3531393900,14169127200,42055197000,31792630200,13586627105,1726737600,103893194,725335359,986162700],p [W,c,j,bq,e,b,o,bd,t,bm,b8,b0,x,bY,ci,cp,bj] [4,b4,b7,139782458,177524864,bf,r,822430140,cn,dX,506348656,du,27193652,dp,b6,br,b5],p [B,w,bq,dH,b,d,g,bl,U,q,en,cj,bV,cP,l,fC,hW] [1,11745114,302159495,241778453,96566809,100,94109224,8081208,10391448,352134858,eF,5755792,60405041,3287209,129333919,13174617,2660553],p [B,w,bq,b,d,g,bl,U,q,en,cj,bV,cP,l,fC,hX,gT] [4,b7,1208637980,bf,r,376436896,b4,1975793416,1408539432,7832668,b6,1208733976,b5,517335676,52698468,967113812,231136241],p [B,w,bq,dH,b,d,g,bl,U,q,cj,bV,cP,l,fC,hY,gT] [1,11745114,605675380,124288433,96566809,100,82360222,8081208,852403258,352134858,5755792,481410946,3287209,70588909,316690502,fs,7130282],p [B,w,e,b,z,d,i,bA,g,bi,bl,U,q,cj,bV,hj,be] [12,bw,fo,eN,dv,b2,bM,fg,bK,fd,bU,3622574512,bQ,bv,eG,170405309,bt],p [B,w,e,b,z,d,i,bA,g,bi,bl,U,q,y,bB,bV,be] [12,bw,fo,eN,dv,b2,bM,fg,bK,fd,bU,3622574512,bQ,cK,bv,eG,bt],p [B,w,e,b,z,d,i,bA,g,bi,q,y,bB,bV,ck,bZ,be] [12,bw,fo,eN,dv,b2,bM,fg,bK,fd,bQ,cK,bv,eG,3622574512,f6,bt],p [B,w,e,b,z,d,i,bA,g,bi,q,y,bB,bV,d2,d3,be] [12,bw,fo,eN,dv,b2,bM,fg,bK,fd,bQ,cK,bv,eG,-3590249680,b4,bt],p [B,w,e,b,z,d,i,bA,g,bi,q,y,bB,bV,ec,ed,be] [12,bw,fo,eN,dv,b2,bM,fg,bK,fd,bQ,cK,bv,eG,3525600016,bU,bt],p [B,h,e,b,d,i,g,bi,bl,U,q,hk,dI,hl,fD,bk,be] [8,60427850,1976134426,523957606,800,46996008,94170504,1129422544,64649664,682991346,693348856,248576866,1566340418,155033017,46046336,93960912,26297672]]
@[reducible] def c10:List FQ.C:=[p [B,c,h,e,b,z,d,i,t,bm,dJ,bp,ep,bg,hm,dh,fE] [6,cE,dG,309781503,da,d7,bH,cC,cL,366974712,677648688,cK,559250842,710999052,cu,cB,cA],p [B,c,w,h,e,b,z,d,i,q,bg,d4,bj,cc,eY,cd,gU] [12,bU,bw,994595452,4285470156,eN,dv,b2,bM,2237003368,1421998104,cK,bv,bt,eG,1694133816,bK],p [B,c,w,f,cl,z,d,i,t,q,bg,cQ,bG,bJ,fF,cd,hn] [6,cE,cu,1572341212,247161766,826562620,bH,cC,cL,dG,710999052,-126094837,cB,cA,1814885284,988322664,1733957262],p [b3,c,j,f,V,b,o,bd,g,eS,b8,b0,y,N,l,A,e9] [12,bR,bE,340057556,604633568,cb,b2,fj,597754344,bO,2963360460,489994032,-1201265023,bF,1057169892,bC,fj],p [b3,c,j,f,D,b,o,g,b8,x,y,N,l,A,d1,ea,bI] [4,b9,bb,494458524,672445760,bh,r,bL,53989892,1038603872,ca,bc,bP,ba,91672272,bD,300393344],p [b3,c,j,h,f,D,b,o,bd,g,b8,x,y,N,l,A,fA] [4,b9,bb,1010457488,g0,eE,bh,r,bW,bL,e2,ez,ca,bc,bP,ba,bD],p [b3,c,j,f,V,D,b,o,bd,cw,g,x,y,N,l,A,ek] [4,b9,bb,459248156,e2,351210396,bh,r,bW,46218548,bL,753753216,ca,bc,bP,ba,bD],p [b3,c,j,h,f,V,D,b,o,g,x,y,N,l,A,d1,fB] [4,b9,bb,304927852,fu,e2,gi,bh,r,bL,fy,ca,bc,bP,ba,ga,bD],p [b3,c,j,f,V,D,b,o,bd,cw,g,x,y,N,l,A,el] [12,bR,bE,1377744468,1063149708,1170679988,cb,b2,234097600,21606844,e8,2261259648,fX,bF,e7,bC,ej],p [b3,c,j,h,f,V,D,b,o,bd,g,x,y,N,l,A,gR] [12,bR,bE,212490756,1845939668,1063149708,dF,cb,b2,bW,e8,2495357248,fX,bF,e7,bC,2926220],p [b3,c,j,e,D,b,o,t,bm,b0,x,y,N,A,co,cM,bI] [4,b9,bb,230860764,918056604,bh,r,bT,199998936,415762740,gq,ca,bc,ba,bD,391273008,e0],p [b3,c,j,h,f,V,D,b,o,bd,g,x,y,N,l,A,fA] [4,b9,bb,656074252,g0,e2,eE,bh,r,bW,bL,ez,ca,bc,bP,ba,bD],p [b3,c,j,V,D,b,o,bd,g,x,y,N,l,A,cM,he,ek] [100,725374700,1179378900,6563340120,12231964380,10279867300,10000,5222460780,7894081800,14251348840,-4811880925,139487000,7040592700,943725700,5747945260,114812039,177809961],p [b3,c,j,f,V,D,b,o,g,x,y,N,l,A,co,cM,fB] [4,b9,bb,342199356,237334436,514477744,bh,r,bL,753753216,ca,bc,bP,ba,ej,75480748,ej],p [b3,c,j,f,V,D,b,o,bd,g,x,y,N,l,A,cM,el] [12,bR,bE,1377744468,1063149708,dF,cb,b2,234097600,e8,2261259648,fX,bF,e7,bC,21606844,ej],p [b3,c,j,bq,e,f,b,o,t,bm,b0,x,y,N,A,co,hf] [4,b9,bb,175509204,230860764,431527608,bh,r,bT,ct,ct,gq,ca,bc,ba,bD,e0],p [b3,c,j,f,V,D,b,o,g,b8,x,y,N,l,A,d1,eb] [4,b9,bb,fu,132591488,gi,bh,r,bL,221791748,fy,ca,bc,bP,ba,ga,bD],p [b3,c,j,h,f,D,b,o,g,x,y,N,l,A,cG,eT,bI] [80,580299760,943503120,3331439555,3089760420,17441956320,8223893840,8000,6315265440,17318935240,-3849504740,111589600,5632474160,754980560,59333609,174763991,6494328630],p [b3,c,j,D,b,o,cw,g,b0,x,y,N,l,A,hg,eU,bI] [40,290149880,471751560,7039752140,4111946920,4000,986510080,1308612960,1849019760,5164187800,-1924752370,55794800,967217320,377490280,59333609,57715191,2357160180],p [b3,c,j,f,V,D,b,o,bd,g,b8,x,y,N,l,A,ek] [4,b9,bb,459248156,308164688,eI,bh,r,bW,bL,46218548,753753216,ca,bc,bP,ba,bD],p [b3,c,j,f,V,D,b,o,g,x,em,y,N,l,A,cG,eV] [4,b9,bb,338869252,322460836,eI,bh,r,bL,709524964,129354652,ca,bc,bP,ba,3192240,8512640],p [b3,c,j,D,b,o,cw,g,b0,x,y,N,l,A,cG,eW,bI] [500,3626873500,5896894500,84176631570,51399336500,50000,19199247530,12862382180,26608026820,61057067680,-24059404625,697435000,8594936680,4718628500,414526054,174763991,40152643960],p [b3,c,j,f,V,D,b,o,bd,g,b8,x,y,N,l,A,el] [12,bR,bE,1377744468,1041542864,dF,cb,b2,234097600,e8,21606844,2261259648,fX,bF,e7,bC,ej],p [b3,c,j,D,b,o,cw,g,b0,x,y,N,l,A,cG,eX,bI] [1040,7543896880,12265540560,178303051100,106910619920,104000,42311225140,34023936960,48074513760,134268882800,-50043561620,1450664800,25147650320,9814747280,946100908,174763991,82678632280],p [b3,c,j,h,f,D,b,o,g,x,y,N,l,A,cp,eT,bI] [60,435224820,gM,1237740475,1427316180,14268139420,6167920380,6000,4736449080,12395865340,-2887128555,83692200,4224355620,gG,59333609,g1,5315748540],p [b3,c,j,f,D,b,o,t,bm,b0,x,y,N,A,cp,eU,bI] [60,435224820,gM,5926210690,10856296255,6167920380,6000,512093460,2000371810,5736634985,7746281700,-2887128555,83692200,gG,59333609,g1,5315748540],p [b3,c,j,h,f,V,D,b,o,g,x,y,N,l,A,cp,eV] [4,b9,bb,146911972,fu,e2,eI,bh,r,bL,fy,ca,bc,bP,ba,3511464,8193416],p [b3,c,j,D,b,o,cw,g,b0,x,y,N,l,A,cp,eW,bI] [380,2756423860,4481639820,67787879690,39063495740,38000,17410205290,10107031300,19890479540,46734992280,-18285147515,530050600,6863772720,3586157660,414526054,g1,33666407420],p [b3,c,j,D,b,o,cw,g,b0,x,y,N,l,A,cp,eX,bI] [800,5802997600,9435031200,145525547340,82238938400,80000,38733140660,26172259200,36980395200,103283756000,-38495047400,1115896000,19344346400,7549805600,946100908,g1,70876647200],p [b3,c,j,h,f,D,b,o,dB,dg,b0,x,y,N,cN,A,hZ] [124,899464628,1462429836,20821895420,66732521352,4368467512,12747035452,12400,207451004,2798708784,4014020216,49693829504,-7935637115,172963880,518251556,1170219868,1014679740],p [b3,c,j,f,V,D,gS,b,o,dB,bm,b0,x,y,N,A,i0] [4,b9,bb,1371026852,518251556,210751836,bO,bh,r,bO,91023920,327135668,gO,-122245957,bc,ba,bT],p [b3,c,j,h,f,V,D,b,dB,dg,b0,x,y,N,cN,U,bG] [4,b9,bb,303443495,1702602417,253669935,214564417,bh,eC,57549324,186764831,1210247504,h8,bc,eQ,r,ba]]
@[reducible] def c11:List FQ.C:=[p [b3,c,j,h,f,D,b,o,dB,dg,b8,b0,x,bX,ch,cN,bj] [4,b9,bb,557113430,1702602417,214564417,bh,r,eC,57549324,253669935,186764831,1210247504,h8,bc,eQ,ba],p [b3,c,j,h,f,D,b,o,dg,b8,b0,x,bX,ch,cO,cN,bj] [12,bR,bE,2147336098,5821800963,197447181,cb,b2,e0,1118006661,292546851,3987739368,-631074731,bF,eC,fi,bC],p [b3,c,j,bq,e,b,o,bd,t,bm,b8,b0,bX,ch,cO,e9,bj] [12,bR,bE,320667988,57908364,cb,b2,2612406048,cH,489994032,1823350872,dF,-1201265023,bF,bO,fj,bC],p [b3,c,j,h,f,V,D,b,o,bd,g,x,bX,ch,l,ea,bj] [4,b9,bb,129354652,g0,e2,eE,bh,r,bW,bL,ez,ca,bc,bP,bD,ba],p [b3,c,j,bq,f,b,o,bd,t,bm,b8,b0,x,bX,ch,co,bj] [4,b9,bb,55223568,551813244,bh,r,e0,bT,ct,120285636,ct,gq,ca,bc,bD,ba],p [b3,c,j,f,V,D,b,o,g,b8,x,bX,ch,l,d1,eb,bj] [4,b9,bb,fu,132591488,gi,bh,r,bL,221791748,fy,ca,bc,bP,ga,bD,ba],p [b3,c,j,bq,e,b,o,bd,t,bm,b8,b0,bX,ch,cO,cG,bj] [300,2176124100,3538136700,6781886180,23674352460,30839601900,30000,57901270080,2560467300,12249850800,45583771800,29807170800,-13979049815,418461000,91318592,740888112,2831177100],p [b3,c,j,bq,e,b,o,bd,t,bm,b8,b0,x,bX,ch,cp,bj] [4,b9,bb,138841612,150479556,bh,r,819341600,bT,eE,504862792,eI,51460416,ca,bc,bD,ba],p [b3,c,j,f,D,gS,b,o,dB,b8,b0,x,em,bY,ci,cN,bj] [4,b9,bb,530826233,128240431,57549324,bh,r,eC,253669935,273088817,566810088,643437416,190525085,bc,eQ,ba],p [b3,c,j,h,f,D,b,o,b8,b0,x,i1,bY,ci,cO,cN,bj] [12,bR,bE,1971762898,5119508163,373020381,cb,b2,1118006661,819266451,3285446568,e0,631074731,bF,eC,fi,bC],p [b3,c,j,bq,e,b,o,bd,t,bm,b8,b0,bY,ci,cO,e9,bj] [12,bR,bE,320667988,57908364,cb,b2,2612406048,cH,489994032,1823350872,dF,1201265023,bF,bO,fj,bC],p [b3,c,j,h,f,V,D,b,o,bd,g,x,bY,ci,l,ea,bj] [4,b9,bb,129354652,g0,e2,eE,bh,r,bW,bL,ez,dq,bc,bP,bD,ba],p [b3,c,j,bq,f,b,o,bd,t,bm,b8,b0,x,bY,ci,co,bj] [4,b9,bb,55223568,551813244,bh,r,e0,bT,ct,120285636,ct,gq,dq,bc,bD,ba],p [b3,c,j,f,V,D,b,o,g,b8,x,bY,ci,l,d1,eb,bj] [4,b9,bb,fu,132591488,gi,bh,r,bL,221791748,fy,dq,bc,bP,ga,bD,ba],p [b3,c,j,bq,e,b,o,bd,t,bm,b8,b0,bY,ci,cO,cG,bj] [300,2176124100,3538136700,6781886180,23674352460,30839601900,30000,57901270080,2560467300,12249850800,45583771800,29807170800,13979049815,418461000,91318592,740888112,2831177100],p [b3,c,j,bq,e,b,o,bd,t,bm,b8,b0,x,bY,ci,cp,bj] [4,b9,bb,138841612,150479556,bh,r,819341600,bT,eE,504862792,eI,51460416,dq,bc,bD,ba],p [I,w,e,b,z,d,i,bA,g,bi,bl,U,q,cj,bV,hj,be] [12,bE,fm,fv,dw,b2,cF,fk,cH,fb,bR,3519357136,e5,bF,cJ,16666823,bC],p [I,w,e,b,z,d,i,bA,g,bi,bl,U,q,y,bB,bV,be] [12,bE,fm,fv,dw,b2,cF,fk,cH,fb,bR,3519357136,e5,cY,bF,cJ,bC],p [I,w,e,b,z,d,i,bA,g,bi,q,y,bB,bV,ck,bZ,be] [12,bE,fm,fv,dw,b2,cF,fk,cH,fb,e5,cY,bF,cJ,3519357136,-87044964,bC],p [I,w,e,b,z,d,i,bA,g,bi,q,y,bB,bV,d2,d3,be] [12,bE,fm,fv,dw,b2,cF,fk,cH,fb,e5,cY,bF,cJ,-3490342148,b9,bC],p [I,w,e,b,z,d,i,bA,g,bi,q,y,bB,bV,ec,ed,be] [12,bE,fm,fv,dw,b2,cF,fk,cH,fb,e5,cY,bF,cJ,3432312172,bR,bC],p [I,e,b,d,i,bA,g,bi,bl,U,q,hk,dI,hl,fD,bk,be] [4,999751280,281280788,r,bO,61730772,bT,501516644,b9,325069328,381469252,129913904,761440448,27207925,bc,bb,ba],p [I,c,h,e,b,z,d,i,t,bm,dJ,bp,ep,bg,hm,dh,fE] [6,dc,ei,284039391,db,d8,bH,d9,dd,402294396,674792106,cY,532325518,698079162,d0,df,de],p [I,c,w,h,e,b,d,i,q,bg,d4,bj,cc,eY,cd,gU,i2] [4,b9,bb,95996,2410665252,bh,r,bO,fc,465386108,-75426437,bc,ba,1151182160,563247416,bT,dw],p [I,c,w,f,cl,z,d,i,q,bg,d4,bj,cc,eY,cd,gU,i3] [4,b9,bb,1128878372,153196496,564391188,r,bO,273955132,465386108,206769157,bc,ba,22399784,563247416,bT,1173517948],p [I,c,w,f,cl,z,d,i,t,q,bg,cQ,bG,bJ,fF,cd,hn] [3,21761241,35381367,807459157,109297426,417693445,300,17557320,fi,188666511,349039581,-63557761,4184610,28311771,891338353,473644908,863338623]]
@[reducible] def c12:List FQ.C:=[p [B,w,bq,dH,b,d,bx,g,J,bl,U,q,cj,bV,cP,l,fC,gT] [2,ds,717892676,389564890,dr,200,br,147096941,br,dW,670894340,692520714,dl,445865804,dz,123554315,163420924,2511562],p [B,c,w,e,dH,b,d,bx,bm,bi,J,q,en,cj,cP,l,i4,bg] [2,dW,ds,1796935,gz,dr,200,e6,19273763,339839046,e6,356449011,1255781,dl,dz,6596118,gj,236999684],p [B,w,V,dH,b,d,bx,g,bi,J,q,en,cj,bV,cP,l,cx,bZ] [2,ds,442537849,gz,dr,200,e6,100548347,119468589,e6,134281619,1255781,dl,gj,dz,107144465,-223497516,-16162416],p [B,w,V,dH,b,d,bx,g,bi,J,q,en,cj,bV,cP,l,d2,d3] [2,ds,442537849,gz,dr,200,e6,100548347,119468589,e6,134281619,1255781,dl,gj,dz,107144465,-218110044,5387472],p [B,w,bq,dH,b,d,bx,g,bi,J,q,en,cj,bV,cP,l,ec,ed] [2,ds,442537849,gz,dr,200,e6,100548347,119468589,e6,576819468,1255781,dl,gj,dz,107144465,207335100,dW],p [B,w,V,b1,dH,b,d,i,bx,dD,bl,U,q,cj,bV,cP,cq,i6] [6,cu,851286047,42781692,310025948,579400854,bH,8160398,23162837,949084954,cE,971879988,421681572,cB,817195896,cA,839841529,3923771],p [B,w,h,e,f,b1,b,z,d,i,t,J,bl,U,fG,cj,cR,cP] [12,bw,bQ,dE,cD,cv,dm,dA,b2,bM,bK,bo,bU,fe,37528089,bv,eB,bt],p [B,w,e,f,b1,b,z,d,i,t,J,bl,U,q,fG,cj,cR,be] [12,bw,1816746924,1158717416,cv,dm,dA,b2,bM,bK,bo,bU,fe,bQ,76974597,bv,eB,bt],p [B,w,h,e,f,b1,b,z,d,i,t,J,bl,U,y,bB,cR,be] [12,bw,bQ,dE,cD,cv,dm,dA,b2,bM,bK,bo,bU,fe,dY,bv,eB,bt],p [B,w,h,e,f,b1,b,z,d,i,t,J,y,bB,cR,ck,bZ,be] [12,bw,bQ,dE,cD,cv,dm,dA,b2,bM,bK,bo,dY,bv,eB,fe,f6,bt],p [B,w,h,e,f,b1,b,z,d,i,t,J,y,bB,cR,d2,d3,be] [12,bw,bQ,dE,cD,cv,dm,dA,b2,bM,bK,bo,dY,bv,eB,-1611210432,b4,bt],p [B,w,h,e,f,b1,b,z,d,i,t,J,y,bB,cR,ec,ed,be] [12,bw,bQ,dE,cD,cv,dm,dA,b2,bM,bK,bo,dY,bv,eB,eD,bU,bt],p [B,w,e,V,b,d,bx,g,bi,J,bl,q,dI,er,es,fD,bY,be] [4,b7,1176644128,491511020,bf,r,cg,cn,494217260,cg,b4,399313148,441674536,123215224,779129780,b6,186656733,b5],p [B,w,e,V,b,d,bx,g,bi,J,bl,q,dI,er,es,hp,ce,be] [4,b7,1176644128,491511020,bf,r,cg,cn,494217260,cg,b4,399313148,441674536,123215224,779129780,117587229,b6,b5],p [B,w,e,V,b,d,bx,g,bi,J,bl,q,dI,er,es,di,bB,be] [4,b7,1176644128,491511020,bf,r,cg,cn,494217260,cg,b4,399313148,441674536,123215224,779129780,117587229,b6,b5],p [B,c,h,e,b,z,d,i,g,bi,U,q,bp,bk,fH,et,cy,cc] [6,cE,ey,21965437,da,d7,bH,cC,cL,847066908,gb,271434776,cK,cu,dy,cB,dy,cA],p [B,c,h,e,b,z,d,i,g,bi,U,q,bp,bk,et,cy,fH,cc] [6,cE,ey,21965437,da,d7,bH,cC,cL,847066908,gb,271434776,cK,cu,cB,dy,dy,cA],p [B,c,e,b,z,d,i,bA,g,bi,U,q,bp,fI,cS,eu,cy,bJ] [6,cE,129430541,da,d7,bH,cC,ey,cL,739601804,gb,dG,cK,dy,cu,cB,dy,cA],p [B,c,e,b,z,d,i,bA,g,bi,U,q,bp,cS,eu,cy,fI,bJ] [6,cE,129430541,da,d7,bH,cC,ey,cL,739601804,gb,dG,cK,cu,cB,dy,dy,cA],p [B,c,h,e,b,z,d,i,g,bi,q,bp,bg,cS,dh,cy,fJ,bJ] [6,cE,ey,21965437,da,d7,bH,cC,cL,847066908,271434776,cK,710999052,cu,cB,dy,dy,cA],p [B,c,f,b1,cl,z,d,i,t,J,U,q,hq,M,bX,bk,hr,be] [12,bU,3803564200,1156003508,494323532,1653125240,b2,bM,bK,bo,2207772464,bQ,1653029240,-1814885284,614788957,bw,bv,bt],p [B,c,w,V,b1,b,d,i,g,J,U,q,M,d4,bj,cc,hs,ht] [6,cE,cu,1451553632,211805696,579400854,bH,cC,cL,bu,277323612,dG,-494161332,204086151,cB,cA,1239891930,3351840638],p [B,c,w,h,e,b,d,i,t,q,M,bg,d4,bj,cc,eY,cd,hu] [4,b4,b7,497249728,2422797516,bf,r,cg,cn,1408539432,dv,1468306832,-70591221,b6,b5,1653189240,bo,dv],p [B,c,w,h,e,b,z,d,i,t,U,q,M,d4,bj,cc,cd,hv] [4,b4,b7,166611880,438970428,55629388,gr,r,cg,cn,gD,85988040,f5,94727703,b6,b5,bo,494759812],p [B,c,w,h,e,b,z,d,i,bA,bi,U,M,d4,bj,cc,fK,eZ] [4,b4,b7,gm,352982388,55629388,gr,r,cg,572893736,85988040,gD,f5,94727703,b6,b5,cn,494759812],p [B,c,h,e,f,b1,b,z,d,i,t,J,U,M,hw,bk,A,bN] [12,bU,bQ,dE,cD,cv,dm,dA,b2,bM,bK,bo,eD,fW,dY,bw,bv,bt],p [B,c,w,f,b1,cl,z,d,i,t,J,U,q,M,cQ,bG,bJ,hx] [12,bU,bw,3803564200,2809032748,494323532,1653125240,b2,bM,bK,bo,5513830944,bQ,-3467914524,614788957,bv,bt,3306058480],p [B,c,w,h,e,b,d,i,t,M,bg,cQ,bG,bJ,fF,cq,cd,hy] [4,b4,b7,gm,1014258084,bf,r,cg,cn,dv,1468306832,-70591221,b6,b5,1653189240,1408539432,bo,dv],p [B,c,w,h,e,b,d,i,t,U,M,cQ,bG,bJ,cq,cd,hz,hA] [2,dW,ds,126299960,507129042,dr,200,br,23542626,92441204,-164720444,68028717,dl,dz,704269716,bs,164720444,413297310],p [B,c,w,h,e,b,z,d,i,bA,U,M,cQ,bG,bJ,cq,fK,eZ] [4,b4,b7,gm,352982388,55629388,gr,r,cg,bo,gD,f5,94727703,b6,b5,85988040,cn,494759812],p [B,c,w,e,b,z,d,i,t,U,q,M,cQ,bG,bJ,hB,hC,cd] [4,b4,b7,605582308,55629388,gr,r,cg,cn,gD,gm,f5,94727703,b6,b5,-166611880,f5,bo],p [B,c,h,e,b,d,bx,J,q,bn,M,bz,bg,cr,bk,ce,cT,cs] [12,bU,gA,fY,f9,b2,35180073,gF,gc,g6,gu,gB,3357206208,-635273199,bw,bv,e1,bt]]
@[reducible] def c13:List FQ.C:=[p [B,c,f,b1,b,d,g,U,bn,bz,cr,bk,ce,l,fL,cs,gV,hD] [44,355573152,2353216852,5688147872,4248939596,4400,3623849768,580153624,1448536668,4126153184,-776503431,516785016,253254848,3105911996,1342537868,144637196,6912211524,258478044],p [B,c,e,b,d,g,q,M,bg,cr,bk,ce,l,dK,fL,dL,cs,fM] [4,b4,1380311100,bf,r,bs,1225529988,542301916,1558603200,bS,b7,b6,bu,241802452,183009444,br,b5,848713632],p [B,c,bq,b1,b,d,g,bn,M,bg,cr,bk,ce,l,fN,dM,cs,cq] [4,b4,380938880,eR,bf,r,bs,471348240,eh,fz,bS,b7,b6,bu,211642320,br,b5,1855161792],p [B,c,h,f,b,d,g,q,bn,M,bg,cr,bk,ce,l,dN,dO,cs] [4,b4,gx,gN,bf,r,bs,gg,gP,gk,1619407552,-305571261,b7,b6,bu,du,cg,b5],p [B,c,w,h,e,b,d,bx,J,q,bn,M,bz,bg,di,dP,cT,be] [12,bU,bw,gA,fY,f9,b2,35180073,gF,gc,g6,gu,gB,3357206208,635273199,bv,e1,bt],p [B,c,w,h,f,b,d,g,q,M,bz,bg,di,dP,l,dK,dL,be] [4,b4,b7,65683480,899706008,bf,r,bs,45009088,259397372,565809088,fz,dp,b6,bu,141907352,br,b5],p [B,c,w,bq,b,d,g,q,bn,M,bz,f0,bg,di,dP,l,dM,be] [4,b4,b7,169296560,bf,r,bs,dt,97382944,174658812,328673920,139752224,fz,dp,b6,bu,br,b5],p [B,c,w,h,f,b,d,g,q,bn,M,bg,di,dP,l,dN,dO,be] [4,b4,b7,gx,gN,bf,r,bs,gg,gP,gk,1619407552,305571261,b6,bu,du,cg,b5],p [B,c,w,h,e,b,d,bx,J,q,bn,M,bz,bg,bB,dQ,cT,be] [12,bU,bw,gA,fY,f9,b2,35180073,gF,gc,g6,gu,gB,3357206208,bv,635273199,e1,bt],p [B,c,w,h,f,b,d,g,q,M,bz,bg,bB,dQ,l,dK,dL,be] [4,b4,b7,65683480,899706008,bf,r,bs,45009088,259397372,565809088,fz,b6,dp,bu,141907352,br,b5],p [B,c,w,V,b,d,g,q,bn,M,bz,f0,bg,bB,dQ,l,dM,be] [4,b4,b7,169296560,bf,r,bs,159527232,97382944,174658812,328673920,139752224,fz,b6,dp,bu,br,b5],p [B,c,w,h,f,b,d,g,q,bn,M,bg,bB,dQ,l,dN,dO,be] [4,b4,b7,gx,gN,bf,r,bs,gg,gP,gk,1619407552,b6,305571261,bu,du,cg,b5],p [B,w,h,e,f,b1,b,z,d,i,t,J,M,cx,bZ,A,bN,hE] [12,bw,bQ,dE,cD,cv,dm,dA,b2,bM,bK,bo,fW,-1643535264,f6,bv,bt,dY],p [B,h,e,f,b1,b,z,d,i,t,J,M,cx,bZ,A,bN,hF,bk] [12,bQ,dE,cD,cv,dm,dA,b2,bM,bK,bo,fW,-1643535264,f6,bv,bt,dY,bw],p [B,w,h,e,b,d,bx,J,q,bn,M,bz,cx,bZ,A,bN,dC,cT] [12,bw,gA,fY,f9,b2,35180073,gF,gc,g6,gu,gB,3260231712,f6,bv,bt,635273199,e1],p [B,w,h,f,b,d,g,q,M,bz,cx,bZ,A,bN,dC,l,dK,dL] [4,b7,65683480,899706008,bf,r,bs,45009088,259397372,565809088,960469280,-32324832,b6,b5,dp,bu,141907352,br],p [B,w,bq,b1,b,d,g,bn,M,cx,bZ,A,bN,dC,l,fN,dM,cq] [4,b7,380938880,eR,bf,r,bs,471348240,eh,960469280,-32324832,b6,b5,dp,bu,211642320,br,1855161792],p [B,w,h,f,b,d,g,q,bn,M,cx,bZ,A,bN,dC,l,dN,dO] [4,b7,gx,gN,bf,r,bs,gg,gP,gk,1587082720,-32324832,b6,b5,305571261,bu,du,cg],p [B,w,h,e,f,b1,b,z,d,i,t,J,M,d2,d3,A,bN,hG] [12,bw,bQ,dE,cD,cv,dm,dA,b2,bM,bK,bo,fW,-1611210432,b4,bv,bt,dY],p [B,h,e,b1,b,z,d,i,t,J,bn,M,bz,d2,d3,A,bN,bk] [12,997369873,1008832457,307146149,eP,eJ,b2,bM,bK,bo,239570113,-247317586,468136804,-95567184,b4,bv,bt,bw],p [B,w,V,b1,b,d,t,bx,J,q,bn,M,bz,d2,d3,A,bN,hH] [84,986589576,3061769676,573155712,8111611956,8400,988790292,493458084,4612172432,11989606604,6191550200,13882780540,2478944840,12500799360,226273824,483486528,276125556,2469331809],p [B,w,h,e,f,b1,b,z,d,i,t,J,M,bz,ec,ed,A,bN] [6,cu,dG,624201285,958280452,33788018,da,d7,bH,cC,cL,bs,-363228906,473638515,15458760,cE,cB,cA],p [I,w,e,V,b,d,i,t,bx,bi,J,dD,bl,U,q,cj,bV,cP] [4,bb,1147612139,1039215249,bh,r,23409759,bT,1,111870913,1,519655628,b9,826681960,251555349,bc,631526540,ba],p [I,w,h,e,f,b1,b,z,d,i,t,J,bl,U,fG,cj,cR,cP] [20,cW,d5,dn,e4,dV,cZ,cz,cI,bW,cU,dT,d6,gp,185849363,cX,cJ,cV],p [I,w,h,e,f,b1,b,z,d,i,t,J,bl,U,fG,cj,cR,be] [20,cW,d5,dn,e4,dV,cZ,cz,cI,bW,cU,dT,d6,gp,374594503,cX,cJ,cV],p [I,w,h,e,f,b1,b,z,d,i,t,J,bl,U,y,bB,cR,be] [20,cW,d5,dn,e4,dV,cZ,cz,cI,bW,cU,dT,d6,gp,cm,cX,cJ,cV],p [I,w,h,e,f,b1,b,z,d,i,t,J,y,bB,cR,ck,bZ,be] [20,cW,d5,dn,e4,dV,cZ,cz,cI,bW,cU,dT,cm,cX,cJ,gp,h6,cV],p [I,w,h,e,f,b1,b,z,d,i,t,J,y,bB,cR,d2,d3,be] [60,gM,3773330220,5095329444,2168063352,4085073024,1155407052,5012513328,6000,e0,512093460,fl,1374860109,83692200,7242705744,-7794769748,d6,gG],p [I,w,h,e,f,b1,b,z,d,i,t,J,y,bB,cR,ec,ed,be] [20,cW,d5,dn,e4,dV,cZ,cz,cI,bW,cU,dT,cm,cX,cJ,eH,d6,cV],p [I,w,e,V,b,d,t,bx,bi,J,bl,q,dI,er,es,fD,bY,be] [4,bb,1100255668,441452996,bh,r,bT,bO,561297264,bO,b9,376481492,436371120,101516384,gO,bc,138984397,ba],p [I,w,e,V,b,d,t,bx,bi,J,bl,q,dI,er,es,hp,ce,be] [4,bb,1100255668,441452996,bh,r,bT,bO,561297264,bO,b9,376481492,436371120,101516384,gO,122245957,bc,ba],p [I,w,e,V,b,d,t,bx,bi,J,bl,q,dI,er,es,di,bB,be] [4,bb,1100255668,441452996,bh,r,bT,bO,561297264,bO,b9,376481492,436371120,101516384,gO,122245957,bc,ba]]
@[reducible] def c14:List FQ.C:=[p [I,c,h,b,z,d,i,bA,g,bi,U,q,bp,bk,fH,et,cy,cc] [6,dc,eA,db,d8,bH,d9,28506215,dd,816364909,g9,248286127,cY,d0,dx,df,dx,de],p [I,c,h,b,z,d,i,bA,g,bi,U,q,bp,bk,et,cy,fH,cc] [6,dc,eA,db,d8,bH,d9,28506215,dd,816364909,g9,248286127,cY,d0,df,dx,dx,de],p [I,c,e,b,z,d,i,bA,g,bi,U,q,bp,fI,cS,eu,cy,bJ] [6,dc,eA,db,d8,bH,d9,157553110,dd,687318014,g9,ei,cY,dx,d0,df,dx,de],p [I,c,e,b,z,d,i,bA,g,bi,U,q,bp,cS,eu,cy,fI,bJ] [6,dc,eA,db,d8,bH,d9,157553110,dd,687318014,g9,ei,cY,d0,df,dx,dx,de],p [I,c,h,b,z,d,i,bA,g,bi,q,bp,bg,cS,dh,cy,fJ,bJ] [6,dc,eA,db,d8,bH,d9,28506215,dd,816364909,248286127,cY,698079162,d0,df,dx,dx,de],p [I,c,f,b1,cl,z,d,i,t,J,U,q,hq,M,bX,bk,hr,be] [12,bR,3861363172,1151150162,437189704,1670773780,b2,cF,cH,ct,2169195088,e5,1670677786,-1782676706,609107579,bE,bF,bC],p [I,c,w,V,b1,b,d,i,g,J,U,q,M,d4,bj,cc,hs,ht] [12,bR,bE,2890011076,384042400,cb,b2,cF,cH,563247416,498421308,e5,-947289816,400284855,bF,bC,2506256664,6668748340],p [I,c,w,h,e,b,d,i,t,q,M,bg,d4,bj,cc,eY,cd,hu] [4,b9,bb,519751612,2410665252,bh,r,bO,bT,fc,dw,1504697340,-75426437,bc,ba,cz,ct,dw],p [I,c,w,h,e,b,z,d,i,t,U,q,M,d4,bj,cc,cd,hv] [20,d6,cW,927920284,2028299604,cZ,cz,cI,bW,cU,eH,329856456,dS,cm,cX,cV,fl,cJ],p [I,c,w,h,e,b,z,d,i,bA,bi,U,M,d4,bj,cc,fK,eZ] [20,d6,cW,d5,dn,cZ,cz,cI,bW,2827776264,329856456,eH,dS,cm,cX,cV,cU,cJ],p [I,c,h,e,f,b1,b,z,d,i,t,J,U,M,hw,bk,A,bN] [20,d6,d5,dn,e4,dV,cZ,cz,cI,bW,cU,dT,eH,dS,cm,cW,cX,cV],p [I,c,w,f,b1,cl,z,d,i,t,J,U,q,M,cQ,bG,bJ,hx] [12,bR,bE,3861363172,2821827948,437189704,1670773780,b2,cF,cH,ct,5510550660,e5,-3453354492,609107579,bF,bC,3341355572],p [I,c,w,h,e,b,d,i,t,M,bg,cQ,bG,bJ,fF,cq,cd,hy] [4,b9,bb,251555348,1008023740,bh,r,bO,bT,dw,1504697340,-75426437,bc,ba,cz,fc,ct,dw],p [I,c,w,h,e,b,d,i,t,U,M,cQ,bG,bJ,cq,cd,hz,hA] [4,b9,bb,251555348,1008023740,bh,r,bO,bT,166140436,-315763272,133428285,bc,ba,fc,ct,bL,835418888],p [I,c,w,h,e,b,z,d,i,bA,U,M,cQ,bG,bJ,cq,fK,eZ] [20,d6,cW,d5,dn,cZ,cz,cI,bW,fl,eH,dS,cm,cX,cV,329856456,cU,cJ],p [I,c,w,e,b,z,d,i,t,U,q,M,cQ,bG,bJ,hB,hC,cd] [20,d6,cW,2956219888,cZ,cz,cI,bW,cU,eH,d5,dS,cm,cX,cV,-927920284,dS,fl],p [I,c,b1,b,d,J,q,bn,M,bz,bg,cr,bk,ce,cT,cs,gV,ic] [28,203104916,2318793996,2878362844,2800,1204998424,1252293792,4777946580,11629388920,1840299592,7404694276,-2166668259,330226092,39056360,163868320,264243196,6105881824,416496332],p [I,c,V,b1,b,d,bx,J,q,bn,M,bz,bg,cr,bk,ce,cs,ie] [84,609314748,3270218784,913600644,8635088532,8400,491604960,3942731912,11977791488,6203524220,14245845064,2566182392,13450701516,-2567165097,990678276,117169080,792729588,716930844],p [I,c,h,e,b,d,bn,M,bg,cr,bk,ce,cT,cs,fM,cq,cd,ih] [4,b9,1368430564,324499804,bh,r,602397472,1924241216,1904278652,-309524037,bb,bc,bO,ba,eI,fc,516427896,59499476],p [I,c,e,b,d,bx,q,bn,M,bg,cr,bk,ce,cs,fM,cq,cd,ii] [12,bR,1871653984,cb,b2,cF,3356179372,777162976,2401718208,3090942836,-366737871,bE,bF,bC,1754121072,851745164,1689742248,cH],p [I,c,b,d,bx,bA,q,bn,M,bg,cr,bk,ce,cT,cs,cq,eZ,ij] [32,232119904,3289557536,3200,118998952,4369421072,4609898939,4087506497,9681980032,6737022940,-1524200680,377401248,44635840,68279128,301992224,6611233157,3040934051,1950444934],p [I,c,h,b,d,bx,bA,q,M,f0,bg,cr,bk,ce,cT,cs,cq,ik] [4,b9,1321030865,bh,r,eC,546177634,196120611,57549324,230539636,1502643300,h8,bb,bc,eQ,ba,1206520901,746967532],p [I,c,f,b1,b,d,g,U,bn,bz,cr,bk,ce,l,fL,cs,gV,hD] [44,319164868,3381105096,5372049364,4523141612,4400,3473395992,241402908,1340162524,4364649984,-829690807,518926716,61374280,3097860788,1351561792,415239308,6810394936,257507360],p [I,c,e,b,d,g,q,M,bg,cr,bk,ce,l,dK,fL,dL,cs,fM] [4,b9,1353817377,bh,r,bL,1214227207,552449808,1570285724,ca,bb,bc,bP,246986703,188414305,bD,ba,832829952],p [I,c,bq,b1,b,d,g,bn,M,bg,cr,bk,ce,l,fN,dM,cs,cq] [4,b9,397158918,81665672,bh,r,bL,473554296,ez,f7,ca,bb,bc,bP,218024454,bD,ba,1854763566],p [I,c,h,f,b,d,g,q,bn,M,bg,cr,bk,ce,l,dN,dO,cs] [12,bR,fZ,gf,cb,b2,e8,gH,gn,gL,4917978068,-928572111,bE,bF,e7,dF,cF,bC],p [I,c,w,h,e,b,d,bx,J,q,bn,M,bz,bg,di,dP,cT,be] [12,bR,bE,275728712,699493755,cb,b2,44624607,546177634,1834033222,1182447918,3173814092,456928420,3013994836,571575255,bF,fi,bC],p [I,c,w,h,f,b,d,g,q,M,bz,bg,di,dP,l,dK,dL,be] [4,b9,bb,54963136,857039548,bh,r,bL,38801188,274839824,555219968,f7,dq,bc,bP,157791024,bD,ba],p [I,c,w,bq,b,d,g,q,bn,M,bz,f0,bg,di,dP,l,dM,be] [4,b9,bb,179134464,bh,r,bL,e2,77373374,115071322,320588969,157257625,f7,dq,bc,bP,bD,ba],p [I,c,w,h,f,b,d,g,q,bn,M,bg,di,dP,l,dN,dO,be] [12,bR,bE,fZ,gf,cb,b2,e8,gH,gn,gL,4917978068,928572111,bF,e7,dF,cF,bC],p [I,c,w,h,e,b,d,bx,J,q,bn,M,bz,bg,bB,dQ,cT,be] [12,bR,bE,275728712,699493755,cb,b2,44624607,546177634,1834033222,1182447918,3173814092,456928420,3013994836,bF,571575255,fi,bC],p [I,c,w,h,f,b,d,g,q,M,bz,bg,bB,dQ,l,dK,dL,be] [4,b9,bb,54963136,857039548,bh,r,bL,38801188,274839824,555219968,f7,bc,dq,bP,157791024,bD,ba]]
@[reducible] def c15:List FQ.C:=[p [I,c,w,V,b,d,g,q,bn,M,bz,f0,bg,bB,dQ,l,dM,be] [4,b9,bb,179134464,bh,r,bL,175248772,77373374,115071322,320588969,157257625,f7,bc,dq,bP,bD,ba],p [I,c,w,h,f,b,d,g,q,bn,M,bg,bB,dQ,l,dN,dO,be] [12,bR,bE,fZ,gf,cb,b2,e8,gH,gn,gL,4917978068,bF,928572111,e7,dF,cF,bC],p [I,w,h,e,f,b1,b,z,d,i,t,J,M,cx,bZ,A,bN,hE] [20,cW,d5,dn,e4,dV,cZ,cz,cI,bW,cU,dT,dS,-2646614896,h6,cX,cV,cm],p [I,h,e,f,b1,b,z,d,i,t,J,M,cx,bZ,A,bN,hF,bk] [20,d5,dn,e4,dV,cZ,cz,cI,bW,cU,dT,dS,-2646614896,h6,cX,cV,cm,cW],p [I,w,f,b,d,bx,J,q,bn,M,bz,cx,bZ,A,bN,dC,cT,il] [48,566101872,8904694584,4934336304,4800,178498428,2184710536,4538157868,3754569205,9769588967,4753381081,9757354554,-348179856,66953760,452988336,2286301020,cH,2925667401],p [I,w,e,b,d,bx,bi,J,q,bn,M,cx,bZ,A,bN,dC,cT,im] [44,518926716,8323680187,4523141612,4400,163623559,2828241224,1059904250,11540911158,4579861410,13312722544,13106081768,-319164868,61374280,415239308,2095775935,93883801,3560898356],p [I,w,h,f,b,d,g,q,M,bz,cx,bZ,A,bN,dC,l,dK,dL] [4,bb,54963136,857039548,bh,r,bL,38801188,274839824,555219968,986050768,-29014988,bc,ba,dq,bP,157791024,bD],p [I,w,bq,b1,b,d,g,bn,M,cx,bZ,A,bN,dC,l,fN,dM,cq] [4,bb,397158918,81665672,bh,r,bL,473554296,ez,986050768,-29014988,bc,ba,dq,bP,218024454,bD,1854763566],p [I,w,h,f,b,d,g,q,bn,M,cx,bZ,A,bN,dC,l,dN,dO] [12,bE,fZ,gf,cb,b2,e8,gH,gn,gL,4830933104,-87044964,bF,bC,928572111,e7,dF,cF],p [I,w,h,e,f,b1,b,z,d,i,t,J,M,d2,d3,A,bN,hG] [60,gM,3773330220,5095329444,2168063352,4085073024,1155407052,5012513328,6000,e0,512093460,fl,-7242705744,-7794769748,d6,83692200,gG,1374860109],p [I,h,e,b1,b,z,d,i,t,J,bn,M,bz,d2,d3,A,bN,bk] [12,992182309,964864305,321272145,781025454,452558622,b2,cF,cH,ct,237516265,-240249894,441540876,-92436500,b9,bF,bC,bE],p [I,w,V,b1,b,d,t,bx,J,q,bn,M,bz,d2,d3,A,bN,hH] [84,990678276,3270218784,503925876,8635088532,8400,716930844,491604960,4420685808,12046070616,6271803348,14382403320,2429624136,13044491684,203104916,117169080,792729588,2567165097],p [I,w,h,e,f,b1,b,z,d,i,t,J,M,bz,ec,ed,A,bN] [6,d0,ei,601190285,950065060,41877940,db,d8,bH,d9,dd,bL,-357641212,cm,17203262,dc,df,de]]
@[reducible] def c16:List FQ.C:=[p [B,c,h,e,f,b1,b,z,d,i,t,J,U,bp,bk,et,cf,hI,cc] [12,bU,bQ,fq,cD,cv,eP,eJ,b2,bM,bK,bo,eD,fr,bw,bv,e3,e3,bt],p [B,c,h,e,f,b1,b,z,d,i,t,J,U,bp,cS,eu,cf,hJ,bJ] [12,bU,bQ,fq,cD,cv,eP,eJ,b2,bM,bK,bo,eD,fr,bw,bv,e3,e3,bt],p [B,c,h,e,f,b1,b,z,d,i,t,J,U,bp,cS,dh,cf,fO,bJ] [12,bU,bQ,fq,cD,cv,eP,eJ,b2,bM,bK,bo,eD,fr,bw,bv,e3,e3,bt],p [B,c,h,e,f,b1,b,z,d,i,t,J,U,bp,fO,cS,dh,cf,bJ] [12,bU,bQ,fq,cD,cv,eP,eJ,b2,bM,bK,bo,eD,fr,e3,bw,bv,e3,bt],p [B,c,h,e,b,z,d,i,t,bm,J,dJ,bp,ep,dj,bg,dh,cf,fE] [6,cE,dG,168840135,da,d7,bH,cC,cL,930740184,281882736,536707320,130764115,230387650,cu,147233580,cB,cu,cA],p [B,e,b,z,d,i,bA,g,bi,bl,q,bp,hK,ck,fP,ef,cy,fJ,f1] [6,129430541,da,d7,bH,cC,ey,cL,739601804,cE,dG,cK,cu,191573988,cA,cB,514845509,404928317,103604256],p [B,h,e,b,z,d,i,t,dJ,bl,q,bp,ep,ck,fP,ef,cy,hL,f1] [6,173671536,412395675,da,d7,bH,cC,cL,gC,cE,205228344,cK,456636670,191573988,cA,cB,bt,cu,103604256],p [I,c,h,e,f,b1,b,z,d,i,t,J,U,bp,bk,et,cf,hI,cc] [10,72537470,gI,gy,gv,gK,gJ,gw,1000,58524400,85348910,gE,g4,cm,g2,13948700,dZ,dZ,94372570],p [I,c,h,e,f,b1,b,z,d,i,t,J,U,bp,cS,eu,cf,hJ,bJ] [10,72537470,gI,gy,gv,gK,gJ,gw,1000,58524400,85348910,gE,g4,cm,g2,13948700,dZ,dZ,94372570],p [I,c,h,e,f,b1,b,z,d,i,t,J,U,bp,cS,dh,cf,fO,bJ] [10,72537470,gI,gy,gv,gK,gJ,gw,1000,58524400,85348910,gE,g4,cm,g2,13948700,dZ,dZ,94372570],p [I,c,h,e,f,b1,b,z,d,i,t,J,U,bp,fO,cS,dh,cf,bJ] [10,72537470,gI,gy,gv,gK,gJ,gw,1000,58524400,85348910,gE,g4,cm,dZ,g2,13948700,dZ,94372570],p [I,c,h,e,b,z,d,i,t,bm,J,dJ,bp,ep,dj,bg,dh,cf,fE] [6,dc,ei,142513923,db,d8,bH,d9,dd,968396268,283050936,533266638,127898809,202099426,d0,131977290,df,d0,de],p [I,e,b,z,d,i,bA,g,bi,bl,q,bp,hK,ck,fP,ef,cy,fJ,f1] [6,eA,db,d8,bH,d9,157553110,dd,687318014,dc,ei,cY,d0,181913232,de,df,578451152,394441334,25107660],p [I,h,e,b,z,d,i,t,dJ,bl,bp,ep,ck,fP,ef,cy,hL,ip,f1] [6,ei,284039391,db,d8,bH,d9,dd,473644908,dc,cY,532325518,181913232,de,df,75465939,d0,37781145,25107660]]
@[reducible] def c17:List FQ.C:=[p [B,h,e,f,b1,b,z,d,i,t,J,bl,bp,bk,dj,ck,f2,f3,cf,gW] [12,bQ,fq,cD,cv,eP,eJ,b2,bM,bK,bo,bU,fr,55973037,84968331,fe,bt,bv,163861347,207208512],p [B,e,b1,b,z,d,i,bm,g,J,dJ,bl,q,bp,dj,ck,f2,f3,cf,fQ] [6,422543053,286291988,da,d7,bH,cC,206882908,cL,153376780,296909738,cE,dG,183359459,cu,631242756,cA,cB,109917192,103604256],p [B,h,e,f,b1,b,z,d,i,t,J,bl,bp,dj,hM,ck,f2,f3,f1,gW] [42,2652299160,1493141163,955427500,2553053588,2573390337,1482415641,4200,246729042,494395146,2306086216,339410736,1877335689,3739629,489555159,6200157720,138062778,241743264,279865185,1214784951],p [B,h,e,b1,b,z,d,i,t,J,dD,dJ,bl,bp,dj,ck,gX,ef,iq,cf] [26,1641899480,886296039,1839901220,1725659557,785077477,2600,152737026,306054138,1177397740,265216792,242660766,210111408,1209449665,305372964,3847452908,85467434,149650592,170934868,754324740],p [I,h,e,f,b1,b,z,d,i,t,J,bl,ir,bk,dj,ck,f2,f3,cf,gW] [5,314444185,424610787,180671946,340422752,96283921,417709444,500,29262200,42674455,263136060,36268735,cm,23374862,35594083,661653724,47186285,6974350,129966653,20923050],p [I,h,e,f,b1,b,z,d,i,t,J,bl,bp,dj,hM,ck,f2,f3,cf,fQ] [2,125777674,67501323,50897476,120140624,130170909,75426437,200,bD,17069782,105254424,14507494,86314515,18599734,4987844,286032792,18874514,2789740,56348762,13357064],p [I,h,e,b,z,d,i,t,bm,J,bl,q,bp,dj,ck,gX,ef,fQ,it,cf] [6,207472330,177228949,db,d8,bH,d9,dd,203154912,383481576,dc,169860692,161375689,d0,565394808,de,df,283990832,170743748,95870394],p [I,h,e,b1,b,z,d,i,t,J,f4,bl,q,bp,dj,ck,gX,ef,fQ,cf] [18,1102237070,1076329255,544642408,1171538181,678837933,1800,105343920,153628038,605802320,1024462488,130567446,1054224484,484127067,212288202,1696184424,169870626,25107660,339741252,287611182]]
end _F754_2
private theorem _k46:FQ.allOk 1 _F754_2.c0=true:=by decide +kernel
private theorem _k47:FQ.allOk 2 _F754_2.c1=true:=by decide +kernel
private theorem _k48:FQ.allOk 3 _F754_2.c2=true:=by decide +kernel
private theorem _k49:FQ.allOk 6 _F754_2.c3=true:=by decide +kernel
private theorem _k50:FQ.allOk 7 _F754_2.c4=true:=by decide +kernel
private theorem _k51:FQ.allOk 8 _F754_2.c5=true:=by decide +kernel
private theorem _k52:FQ.allOk 9 _F754_2.c6=true:=by decide +kernel
private theorem _k53:FQ.allOk 15 _F754_2.c7=true:=by decide +kernel
private theorem _k54:FQ.allOk 16 _F754_2.c8=true:=by decide +kernel
private theorem _k55:FQ.allOk 16 _F754_2.c9=true:=by decide +kernel
private theorem _k56:FQ.allOk 16 _F754_2.c10=true:=by decide +kernel
private theorem _k57:FQ.allOk 16 _F754_2.c11=true:=by decide +kernel
private theorem _k58:FQ.allOk 17 _F754_2.c12=true:=by decide +kernel
private theorem _k59:FQ.allOk 17 _F754_2.c13=true:=by decide +kernel
private theorem _k60:FQ.allOk 17 _F754_2.c14=true:=by decide +kernel
private theorem _k61:FQ.allOk 17 _F754_2.c15=true:=by decide +kernel
private theorem _k62:FQ.allOk 18 _F754_2.c16=true:=by decide +kernel
private theorem _k63:FQ.allOk 19 _F754_2.c17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashG128x68pbb416f52ec:MixRules62 .psi 128 ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p6:=h.pay.floor;have p7:=h.pay.pos;have p8:=h.q.he.1;have p9:=h.q.he.2;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n2:=h.q.hc;have n3:=h.q.hL;have n4:=h.q.hi;have n5:=h.q.hr;have n9:=h.limit;have Q0:=h.cz;have Q1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y6,x4,u1⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩
  ·rcases compatibleZero67x0 (mix) y4 (by decide) with ⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩
   ·exact FQ.g15 _k53 0 n2 n4 Q1 Q0 p7 p4 un ue ezr erz kwz y4 y6 u1 m0
   ·exact FQ.g15 _k53 1 n2 n4 Q1 p7 p4 un ue ezr erz kwz y4 y6 u1 m0 x6
  ·rcases h.fix with y0|⟨y0,w0,w7⟩
   ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y1,y8⟩|⟨y1,y8,m1⟩
    ·rcases h.zeros60 with ⟨y3,w4⟩|⟨y3,w4⟩|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩
     ·exact False.elim (FQ.f1 _k46 0 y0 y3)
     ·exact FQ.g16 _k54 0 n2 n3 n0 n1 Q1 Q0 n9 ut rb ez ezr y4 y6 y0 y8 w4
     ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w8⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k46 0 y0 y5)
      ·exact False.elim (FQ.f3 _k48 0 w4 y5)
      ·exact FQ.g16 _k54 1 n2 n3 n0 n5 Q1 Q0 ut ez erz y4 y6 y0 y8 m6 m4 y5
      ·exact FQ.g16 _k54 2 n2 n3 p8 n0 n5 Q1 Q0 n9 ut ez erz y4 y6 y0 y8 y5
      ·exact FQ.g16 _k54 3 n2 n3 n0 n1 n5 Q1 Q0 n9 re ut erz y4 y6 y0 y8 w8
      ·exact FQ.g16 _k54 4 n2 n3 p8 n0 n1 n5 Q1 Q0 ut erz y4 y6 y0 y8 m6 y5
      ·exact FQ.g16 _k54 5 n2 n3 n0 n1 n5 Q1 Q0 n9 re ut erz y4 y6 y0 y8 y5
      ·exact FQ.g16 _k54 6 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 y8 y5
     ·rcases h.zero66 with y5|y5|y5|y5
      ·exact False.elim (FQ.f1 _k46 0 y0 y5)
      ·exact False.elim (FQ.f3 _k48 0 w4 y5)
      ·rcases h.zero67plus with w1|w1|w1|w1|⟨w1,x1⟩|w1|w1|w1
       ·exact False.elim (FQ.f1 _k46 0 y0 w1)
       ·exact False.elim (FQ.f3 _k48 0 w4 w1)
       ·rcases h.zero67 with w3|w3|w3|⟨w3,x5⟩|w3|w3|w3
        ·exact False.elim (FQ.f1 _k46 0 y0 w3)
        ·exact False.elim (FQ.f3 _k48 0 w4 w3)
        ·exact FQ.g16 _k54 7 n2 n3 n5 Q1 Q0 ut erz hz.hw y4 y6 y0 y8 m4 y5 w1 w3
        ·exact FQ.g16 _k54 8 n2 n3 n5 Q1 Q0 ut ezr erz y4 y6 y0 y8 m4 y5 w1 x5
        ·exact FQ.g16 _k54 9 n2 n3 n5 Q1 Q0 ut ezr erz y4 y6 y0 y8 m4 y5 w1 w3
        ·exact FQ.g16 _k54 10 n2 n3 n5 Q1 Q0 ut ezr erz y4 y6 y0 y8 m4 y5 w1 w3
        ·exact FQ.g16 _k54 11 n2 n3 n5 Q1 Q0 ut ezr erz y4 y6 y0 y8 m4 y5 w1 w3
       ·exact FQ.g16 _k54 12 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 y8 w1
       ·exact FQ.g16 _k54 13 n2 n3 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 y8 y5 w1 x1
       ·exact FQ.g16 _k54 14 n2 n3 n0 n1 n5 Q1 Q0 ut erz y4 y6 y0 y8 m4 y5 w1
       ·exact FQ.g16 _k54 15 n2 n3 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 y8 y5 w1
       ·exact FQ.g16 _k54 6 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 y8 w1
      ·exact FQ.g16 _k54 16 n2 n3 p9 n4 n0 Q1 Q0 p4 un ezr erz y4 y6 y8 m4 y5
     ·exact FQ.g16 _k54 17 n2 n3 n0 n1 n5 Q1 Q0 ut ez erz y4 y6 y0 y8 m6 m4
     ·rcases h.noGPay with y5|⟨y5,w8⟩|y5
      ·exact False.elim (FQ.f8 _k51 0 p8 n0 n1 h.b0 h.so az hz.hw y4 y5)
      ·exact False.elim (FQ.f1 _k46 0 y0 y5)
      ·rcases h.alignedZero73 y3 w4 with ⟨w1,alignedPay⟩|⟨⟨w1,x1⟩,alignedPay⟩|⟨w1,alignedPay⟩|⟨w1,alignedPay⟩|⟨w1,alignedPay⟩
       ·rcases alignedPay with w3|w3
        ·exact FQ.g16 _k54 18 n2 n3 p8 n0 n5 Q1 Q0 ut erz y4 y6 y0 y8 m4 w1 w3
        ·exact FQ.g16 _k54 2 n2 n3 p8 n0 n5 Q1 Q0 n9 ut ez erz y4 y6 y0 y8 w3
       ·rcases alignedPay with w3|⟨w3,x5⟩
        ·exact FQ.g16 _k54 19 n2 n3 n5 Q1 Q0 re ut ezr erz y4 y6 y0 y8 w1 x1 w3
        ·exact FQ.g16 _k54 20 n2 n3 n0 n1 n5 Q1 Q0 n9 ut ez erz y4 y6 y0 y8 x5
       ·exact FQ.g16 _k54 21 n2 n3 n0 n1 n5 Q1 Q0 ut erz hz.hw y4 y6 y0 y8 m4 w1
       ·rcases alignedPay with w3|w3
        ·exact FQ.g16 _k54 22 n2 n3 n5 Q1 Q0 re ut ezr erz y4 y6 y0 y8 m4 w1 w3
        ·exact FQ.g16 _k54 23 n2 n3 n0 n1 n5 Q1 Q0 n9 ut ez erz y4 y6 y0 y8 w3
       ·rcases alignedPay with w3|w3
        ·exact FQ.g16 _k54 24 n2 n3 n5 Q1 Q0 re ut ezr erz y4 y6 y0 y8 m4 w1 w3
        ·exact FQ.g16 _k54 25 n2 n3 n0 n1 n5 Q1 Q0 n9 ut erz hz.hw y4 y6 y0 y8 w3
     ·rcases h.alignedZero73 y3 w4 with ⟨y5,alignedPay⟩|⟨⟨y5,w8⟩,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩
      ·rcases alignedPay with w1|w1
       ·exact FQ.g16 _k54 26 n2 n3 p8 n0 n5 Q1 Q0 ut erz y4 y6 y0 y8 m4 y5 w1
       ·exact FQ.g16 _k54 2 n2 n3 p8 n0 n5 Q1 Q0 n9 ut ez erz y4 y6 y0 y8 w1
      ·rcases alignedPay with w1|⟨w1,x1⟩
       ·exact FQ.g16 _k54 27 n2 n3 n0 n5 Q1 Q0 p4 un ezr erz y4 y6 y8 m4 w8 w1
       ·exact FQ.g16 _k54 20 n2 n3 n0 n1 n5 Q1 Q0 n9 ut ez erz y4 y6 y0 y8 x1
      ·exact FQ.g16 _k54 28 n2 n3 n0 n1 n5 Q1 Q0 ut erz hz.hw y4 y6 y0 y8 m4 y5
      ·rcases alignedPay with w1|w1
       ·exact FQ.g16 _k54 29 n2 n3 n5 Q1 Q0 re ut ezr erz y4 y6 y0 y8 m4 y5 w1
       ·exact FQ.g16 _k54 23 n2 n3 n0 n1 n5 Q1 Q0 n9 ut ez erz y4 y6 y0 y8 w1
      ·rcases alignedPay with w1|w1
       ·exact FQ.g16 _k54 30 n2 n3 n5 Q1 Q0 re ut ezr erz y4 y6 y0 y8 m4 y5 w1
       ·exact FQ.g16 _k54 6 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y0 y8 w1
    ·rcases h.zeros60 with ⟨y3,w4⟩|⟨y3,w4⟩|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩|⟨y3,w4,m6,m4⟩
     ·exact False.elim (FQ.f1 _k46 0 y0 y3)
     ·exact FQ.g16 _k54 31 n2 n3 n0 n1 Q1 n9 ut rb ez ezr y4 y6 y0 y8 m1 w4
     ·exact FQ.g16 _k55 0 n2 n3 p8 n0 n1 n5 Q1 n9 ut erz y4 y6 y0 y8 m1 m4
     ·exact FQ.g16 _k55 1 n2 n3 p9 n0 Q1 n9 p4 un ez ezr erz y4 y6 y8 m1 m4
     ·exact FQ.g16 _k55 2 n2 n3 n0 n1 n5 Q1 ut ez erz y4 y6 y0 y8 m1 m6 m4
     ·exact FQ.g16 _k55 3 n2 n3 p9 n4 Q1 n9 p4 un rb ez ezr y4 y6 y8 m1 m4
     ·exact FQ.g16 _k55 4 n2 n3 p9 n4 Q1 n9 p4 un ez ezr erz y4 y6 y8 m1 m4
   ·rcases h.cash67 with y1|⟨y1,y8⟩
    ·exact False.elim (FQ.f1 _k46 1 y0 y1)
    ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y3,w4⟩|⟨y3,w4,m6⟩
     ·exact FQ.g16 _k55 5 n2 n3 p8 n0 n1 n5 Q1 Q0 p6 av ezr erz y4 y6 y8 w4
     ·exact FQ.g16 _k55 6 n2 n3 p8 n0 n1 n5 Q1 p6 av ezr erz y4 y6 y8 w4 m6
  ·rcases h.noGPay with y0|⟨y0,w0⟩|y0
   ·exact False.elim (FQ.f8 _k51 1 p8 n0 n1 h.b0 h.so az hz.hw y4 y0)
   ·rcases h.cash67 with y1|⟨y1,y8⟩
    ·exact False.elim (FQ.f1 _k46 1 y0 y1)
    ·obtain ⟨y3,w4⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact FQ.g16 _k55 7 n2 n3 p8 n0 n1 n5 Q1 Q0 p6 av ezr erz y4 y6 y8 w4
   ·rcases h.zeros60 with ⟨y1,y8⟩|⟨y1,y8⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩
    ·rcases h.cash67 with y3|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k46 1 y1 y3)
     ·obtain ⟨y5,w8⟩:=compatibleZero67x2 (mix) y4 (by decide)
      exact FQ.g16 _k55 8 n2 n3 p8 n0 n1 n5 Q1 Q0 av ezr erz y4 y6 y0 w4 w8
    ·obtain ⟨y3,w4⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact FQ.g16 _k55 9 n2 n3 p9 n0 Q1 Q0 n9 p4 un ez ezr y4 y6 y0 y8 w4
    ·obtain ⟨y3,w4⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact FQ.g16 _k55 10 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y1 m5 w4
    ·obtain ⟨y3,w4⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact FQ.g16 _k55 11 n2 n3 p9 n0 Q1 Q0 n9 p4 un ez ezr erz y4 y6 m5 w4
    ·obtain ⟨y3,w4⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact FQ.g16 _k55 12 n2 n3 n0 n1 n5 Q1 Q0 ut ez erz y4 y6 y1 m1 m5 w4
    ·obtain ⟨y3,w4⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact FQ.g16 _k55 13 n2 n3 p9 n4 Q1 Q0 n9 p4 un ez ezr y4 y6 y0 m5 w4
    ·obtain ⟨y3,w4⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact FQ.g16 _k55 14 n2 n3 p9 n4 Q1 Q0 n9 p4 un ez ezr erz y4 y6 m5 w4
  ·rcases h.noGPay with y0|⟨y0,w0⟩|y0
   ·exact False.elim (FQ.f8 _k51 2 p8 n0 n1 h.b0 h.so az hz.hw y4 y0)
   ·rcases h.cash67 with y1|⟨y1,y8⟩
    ·exact False.elim (FQ.f1 _k46 1 y0 y1)
    ·obtain ⟨y3,w4⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact FQ.g16 _k55 15 n2 n3 p8 n0 n5 Q1 Q0 p6 av ez ezr erz y4 y6 y8 w4
   ·rcases h.zeros60 with ⟨y1,y8⟩|⟨y1,y8⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩
    ·rcases h.cash67 with y3|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k46 1 y1 y3)
     ·obtain ⟨y5,w8⟩:=compatibleZero67x3 (mix) y4 (by decide)
      exact FQ.g16 _k55 16 n2 n3 p8 n0 n1 h.q.ha Q1 Q0 av ezr erz y4 y6 y0 w4 w8
    ·obtain ⟨y3,w4⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact FQ.g16 _k55 17 n2 n3 p9 n0 Q1 Q0 n9 p4 un ez ezr y4 y6 y0 y8 w4
    ·obtain ⟨y3,w4⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact FQ.g16 _k55 18 n2 n3 p8 n0 n1 n5 Q1 Q0 n9 ut erz y4 y6 y1 m5 w4
    ·obtain ⟨y3,w4⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact FQ.g16 _k55 19 n2 n3 p9 n0 Q1 Q0 n9 p4 un ez ezr erz y4 y6 m5 w4
    ·obtain ⟨y3,w4⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact FQ.g16 _k55 20 n2 n3 n0 n1 n5 Q1 Q0 ut ez erz y4 y6 y1 m1 m5 w4
    ·obtain ⟨y3,w4⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact FQ.g16 _k55 21 n2 n3 p9 n4 Q1 Q0 n9 p4 un ez ezr y4 y6 y0 m5 w4
    ·obtain ⟨y3,w4⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact FQ.g16 _k55 22 n2 n3 p9 n4 Q1 Q0 n9 p4 un ez ezr erz y4 y6 m5 w4
  ·rcases compatibleZero67x4 (mix) y4 (by decide) with ⟨y0,w0,w7⟩|⟨y0,w0,w7⟩|⟨y0,w0⟩
   ·exact FQ.g15 _k53 2 n2 n3 n4 Q1 Q0 p7 ut uv uk ez kz kwz y4 y6 w7
   ·exact FQ.g15 _k53 3 n2 n3 n4 Q1 p7 ut uv uk ez kz kwz y4 y6 w0 w7
   ·exact FQ.g15 _k53 4 n2 n3 n4 Q1 Q0 p7 ut uv uk ez kz kwz y6 y0 w0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p6:=h.pay.floor;have p7:=h.pay.pos;have p8:=h.q.he.1;have p9:=h.q.he.2;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n3:=h.q.hL;have n4:=h.q.hi;have n6:=h.q.ha;have Q0:=h.cz;have Q1:=h.bi;have Q3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6,x4⟩|⟨y4,y6,x4⟩|⟨y4,y6⟩
  ·rcases hf with y0|y0
   ·rcases compatibleFar67x0 (costs53 mix hp) y4 (by decide) with ⟨y1,y8⟩|⟨y1,y8,m1⟩
    ·rcases h.fix with y3|⟨y3,w4,m6⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with y5|y5
      ·rcases step53 p (5069) with w1|w1
       ·rcases step53 w (-1286) with w3|w3
        ·exact False.elim (FQ.f7 _k50 0 n0 n1 n6 h.q.hK p6 ie w1 w3)
        ·rcases splitMultiple53 hb0 (by decide) (-49) with w6|w6
         ·exact False.elim (FQ.f6 _k49 0 p9 n0 n1 h.q.hK y5 w3 w6)
         ·exact FQ.g17 _k58 0 n3 p9 h.q.hK Q1 Q0 p6 ut av cm hg ie y6 y0 y8 y3 y5 w6
       ·rcases step53 w (-1286) with w3|w3
        ·rcases step53 p (5073) with w6|w6
         ·exact False.elim (FQ.f9 _k52 0 p9 n0 n1 h.q.hK uk lf y3 y5 w3 w6)
         ·rcases splitMultiple53 hb0 (by decide) (-49) with w9|w9
          ·exact FQ.g16 _k55 23 n3 p9 h.q.hK Q1 Q0 ut cm hg ie lf y6 y0 y8 y3 y5 w9
          ·exact FQ.g16 _k55 24 n3 p9 Q1 Q0 ut cm hg ie lf y6 y0 y8 y3 y5 w3 w9
        ·rcases splitMultiple53 hb0 (by decide) (-49) with w6|w6
         ·exact False.elim (FQ.f6 _k49 0 p9 n0 n1 h.q.hK y5 w3 w6)
         ·exact FQ.g16 _k55 25 n3 p9 h.q.hK Q1 Q0 ut cm hg ie y6 y0 y8 y3 y5 w1 w6
      ·rcases h.bucket hg with w1|⟨w1,x1⟩|⟨w1,x1⟩|⟨w1,x1⟩
       ·exact FQ.g17 _k58 1 h.q.hc n3 n4 h.q.hK Q1 Q0 p6 un uv av ie lf y6 y8 y3 y5 w1
       ·exact FQ.g17 _k58 2 n3 n1 h.q.hK Q1 Q0 p6 ut uv av ie lf y6 y0 y8 y3 w1 x1
       ·exact FQ.g17 _k58 3 n3 n1 h.q.hK Q1 Q0 p6 ut uv av ie lf y6 y0 y8 y3 w1 x1
       ·exact FQ.g17 _k58 4 n3 p9 h.q.hK Q1 Q0 p6 ut uv av ie lf y6 y0 y8 y3 w1 x1
     ·exact FQ.g17 _k58 5 n3 n1 n6 h.q.hK Q1 Q0 p7 p6 uk cm hg ie y6 y0 y8 w4 m6
    ·exact FQ.g16 _k55 26 n3 n4 Q1 Q3 Q0 p7 um ut uv cm hg ie y6 y0 y1 m1
   ·rcases compatibleFar67x0 (costs53 mix hp) y4 (by decide) with ⟨y1,y8⟩|⟨y1,y8,m1⟩
    ·exact FQ.g17 _k58 6 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av cm hg y4 y6 y0 y8
    ·exact FQ.g17 _k58 7 n3 n4 n0 n6 Q1 Q3 Q0 p7 p4 av cm hg ie y4 y6 y0 m1
  ·rcases hf with y0|y0
   ·rcases h.far1 hg more y4 with y1|y1
    ·obtain ⟨y3,w4,m6⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
     exact FQ.g16 _k55 27 n3 n4 Q1 Q3 Q0 p7 um ut uv cm hg ie y4 y6 y0 m6
    ·rcases h.bucket hg with y3|⟨y3,w4⟩|⟨y3,w4⟩|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k46 2 y1 y3)
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g16 _k55 28 n3 n4 Q1 Q3 Q0 p7 um ut uv ie y4 y6 y0 y1 w4 m3
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g16 _k55 29 n3 n4 Q1 Q3 Q0 p7 um ut uv ie y4 y6 y0 y3 w4 m3
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g16 _k55 30 n3 n4 Q1 Q3 Q0 p7 um ut uv ie y4 y6 y0 y3 w4 m3
   ·rcases h.far1 hg more y4 with y1|y1
    ·obtain ⟨y3,w4,m6⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
     exact FQ.g17 _k58 8 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av cm hg y4 y6 y0 m6
    ·rcases h.bucket hg with y3|⟨y3,w4⟩|⟨y3,w4⟩|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k46 2 y1 y3)
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g17 _k58 9 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av y4 y6 y0 y1 w4 m3
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g17 _k58 10 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av y4 y6 y0 y3 w4 m3
     ·obtain ⟨y5,w8,m3⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact FQ.g17 _k58 11 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av y4 y6 y0 y3 w4 m3
  ·rcases id hp with y0|⟨y0,w0⟩|y0
   ·exact False.elim (FQ.f3 _k48 1 y4 y0)
   ·rcases compatibleFar67x2 (costs53 mix hp) y4 (by decide) with ⟨y1,y8,m1⟩|⟨y1,y8⟩
    ·exact FQ.g16 _k55 31 p8 n4 Q1 Q0 p7 ut uv cm hg ie ef gr y4 x4 w0 m1
    ·exact False.elim (FQ.f3 _k48 2 y0 y1)
   ·rcases compatibleFar67x2 (costs53 mix hp) y4 (by decide) with ⟨y1,y8,m1⟩|⟨y1,y8⟩
    ·exact False.elim (FQ.f3 _k48 3 y0 y1)
    ·exact FQ.g17 _k58 12 n3 n4 n1 Q1 Q0 p6 ut uv av cm ie gr her hw x4 y0 y8
  ·obtain ⟨y0,w0⟩:=compatibleFar67x3 (costs53 mix hp) y4 (by decide)
   exact FQ.g17 _k58 13 n3 n4 n1 Q1 Q0 p6 ut uv av cm ie gr her hw y4 x4 w0
  ·obtain ⟨y0,w0⟩:=compatibleFar67x4 (costs53 mix hp) y4 (by decide)
   exact FQ.g17 _k58 14 n3 n4 n1 Q1 Q0 p6 ut uv av cm ie gr her hw y4 y6 w0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p7:=h.pay.pos;have p8:=h.q.he.1;have n0:=h.q.hv.1;have n2:=h.q.hc;have n4:=h.q.hi;have n6:=h.q.ha;have Q0:=h.cz;have Q1:=h.bi;have Q3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with y9|y9
  ·specialize eqn2 y9
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn y9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4⟩:=eqn2
      exact FQ.g18 _k62 0 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg hs hL wax1 y0 y3 w4
     ·obtain ⟨y3,w4⟩:=eqn2
      exact FQ.g17 _k58 15 n2 p8 n4 Q1 Q3 Q0 p7 ut uv hg ie hs hL wax0 wax1 y1 w4
    ·rcases nearDiv53 nuq2 with y1|⟨y1,y8⟩
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8⟩:=eqn2
       exact FQ.g17 _k58 16 n2 p8 n4 Q1 Q3 Q0 p7 ut uv hg ie hs hL wax1 y0 y5 w8
      ·obtain ⟨y5,w8⟩:=eqn2
       exact FQ.g17 _k58 16 n2 p8 n4 Q1 Q3 Q0 p7 ut uv hg ie hs hL wax1 y0 y5 w8
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8⟩:=eqn2
       exact False.elim (FQ.f2 _k47 0 hg y8 y5)
      ·obtain ⟨y5,w8⟩:=eqn2
       exact False.elim (FQ.f2 _k47 0 hg y8 y5)
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4,m6,m4⟩:=eqn2
      exact FQ.g18 _k62 1 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg hs wax1 wax3 y0 y3 m4
     ·obtain ⟨y3,w4,m6,m4⟩:=eqn2
      exact FQ.g17 _k58 17 n2 n4 Q1 Q3 Q0 p7 um ut uv hg ie hs wax0 wax1 wax3 y1 m4
    ·rcases nearDiv53 nuq2 with y1|⟨y1,y8⟩
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact FQ.g17 _k58 18 n2 n4 Q1 Q3 Q0 p7 um ut uv hg ie hs wax1 wax3 y0 y5 m2
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact FQ.g17 _k58 18 n2 n4 Q1 Q3 Q0 p7 um ut uv hg ie hs wax1 wax3 y0 y5 m2
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact False.elim (FQ.f2 _k47 1 hg y8 y5)
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact False.elim (FQ.f2 _k47 1 hg y8 y5)
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4,m6,m4⟩:=eqn2
      exact FQ.g18 _k62 2 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg hs wax1 wax3 y0 y3 m4
     ·obtain ⟨y3,w4,m6,m4⟩:=eqn2
      exact FQ.g18 _k62 2 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg hs wax1 wax3 y0 y3 m4
    ·rcases nearDiv53 nuq2 with y1|⟨y1,y8⟩
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact FQ.g18 _k62 3 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg hs wax0 wax1 wax3 y3 m2
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact FQ.g17 _k58 19 n2 p8 n4 Q1 Q3 Q0 p7 ut uv ie hs y9 wax1 wax3 y0 y1 m2
     ·rcases nu with y3|y3
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact False.elim (FQ.f2 _k47 2 hg y8 y5)
      ·obtain ⟨y5,w8,m3,m2⟩:=eqn2
       exact False.elim (FQ.f2 _k47 2 hg y8 y5)
   ·rcases nu2 with y0|y0
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4,m6⟩:=eqn2
      exact FQ.g18 _k62 4 n2 p8 n4 Q1 Q3 Q0 p7 p4 un av ur hs rv lmu2 y9 wax2 y0 m6
     ·obtain ⟨y3,w4,m6⟩:=eqn2
      exact FQ.g18 _k62 4 n2 p8 n4 Q1 Q3 Q0 p7 p4 un av ur hs rv lmu2 y9 wax2 y0 m6
    ·rcases nu with y1|y1
     ·obtain ⟨y3,w4,m6⟩:=eqn2
      exact FQ.g18 _k62 4 n2 p8 n4 Q1 Q3 Q0 p7 p4 un av ur hs rv lmu y9 wax2 y1 m6
     ·obtain ⟨y3,w4,m6⟩:=eqn2
      exact FQ.g16 _k56 0 n2 p8 n4 Q1 Q3 Q0 p7 p4 un ur hs rv y9 wax0 wax2 m6
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y0|y0
   ·rcases nu with y1|y1
    ·exact FQ.g19 _k63 0 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av cm hs hL lmu2 y9 y2 y y0 y1
    ·exact FQ.g19 _k63 1 n4 n6 Q1 Q3 Q0 p7 un ut av ur cm ie hs lmu2 y9 y2 y y0 y1
   ·rcases nearDiv53 nuq2 with y1|⟨y1,y8⟩
    ·rcases nu with y3|y3
     ·exact FQ.g19 _k63 2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av cm hs lmu2 lmu y9 y2 y y0 y3
     ·exact FQ.g18 _k62 5 n4 Q1 Q3 Q0 p7 um ut uv cm ie hs lmu2 y9 y2 y y0 y1 y3
    ·rcases nu with y3|y3
     ·exact FQ.g19 _k63 3 p8 n4 n6 Q1 Q3 Q0 p7 p4 av uk ur cm hs lmu y9 y2 y y8 y3
     ·exact FQ.g18 _k62 6 p8 n4 Q1 Q3 Q0 p7 p4 ur cm ie hs rv y9 y2 y y0 y1 y3
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p4:=h.pay.pole.1;have p6:=h.pay.floor;have p7:=h.pay.pos;have p8:=h.q.he.1;have p9:=h.q.he.2;have n0:=h.q.hv.1;have n1:=h.q.hv.2;have n2:=h.q.hc;have n3:=h.q.hL;have n4:=h.q.hi;have n6:=h.q.ha;have Q0:=h.cz;have Q1:=h.bi;have Q2:=h.b0;have Q3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y9|⟨y9,m9⟩|⟨y9,m9⟩|⟨y9,m9⟩
  ·have extra:=mainY y9
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one y9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k51 3 n0 n1 n6 Q2 Q3 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k51 4 n0 n1 n6 Q2 Q3 hg hw high.eq wax0)
   ·obtain ⟨y0,w0,w7⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact FQ.g17 _k58 20 n2 n0 n6 Q2 Q3 Q0 p7 p4 av hg ie hw high.eq wax0 wax1 wax2 w7
   ·obtain ⟨y0,w0⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (57) with y1|y1
    ·rcases step53 k (69) with y3|y3
     ·exact False.elim (FQ.f8 _k51 5 n0 n1 n6 Q2 Q3 hg high.eq wax0 y3)
     ·rcases step53 i (0) with y5|y5
      ·exact False.elim (FQ.f9 _k52 1 p9 n0 n6 Q2 hg la high.eq wax0 y1 y5)
      ·exact FQ.g17 _k58 21 n2 n3 n1 n6 Q1 Q0 p7 ut av hg ie high.eq wax0 wax1 w0 y3 y5
    ·rcases h.uCases with y3|⟨y3,w4,m6,m4,u4⟩
     ·rcases h.highCash64 high with ⟨y5,w8⟩|y5|⟨y5,w8,m3,m2⟩|⟨y5,w8,m3,m2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with w1|w1
       ·exact False.elim (FQ.f2 _k47 3 y3 y5 w1)
       ·exact FQ.g16 _k56 1 n2 n3 p8 n4 Q1 Q3 Q0 p7 ie y9 wax0 wax1 w0 y1 y3 w1
      ·exact FQ.g17 _k58 22 n2 n3 p8 n4 Q1 Q0 p7 p4 ie high.eq y9 wax0 wax1 w0 y1 y3 y5
      ·exact FQ.g17 _k58 23 n2 n3 p8 n4 Q1 Q3 Q0 p7 p4 hg ie high.eq wax0 wax1 w0 y3 w8
      ·exact False.elim (FQ.f9 _k52 2 p9 n0 n1 Q2 Q3 hg hw high.eq wax0 m3)
     ·exact FQ.g17 _k58 24 n2 n3 p8 n4 Q1 Q3 Q0 p7 um uv hg high.eq wax0 wax1 w0 w4 m6
   ·obtain ⟨y0,w0,w7,m0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g17 _k58 25 n2 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av hg high.eq wax0 wax1 wax3 m0
   ·obtain ⟨y0,w0,w7⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (89) with y1|y1
    ·exact FQ.g17 _k58 26 n2 n3 n0 n6 Q2 Q3 Q0 p7 p4 av hg ie high.eq wax0 wax2 w7 y1
    ·rcases h.vCases with y3|⟨y3,w4,m6,m4,u4,k3⟩
     ·rcases h.uCases with y5|⟨y5,w8,m3,m2,u7⟩
      ·rcases step53 a (0) with w1|w1
       ·exact FQ.g17 _k58 27 n2 n3 p8 n4 Q1 Q0 p7 p4 high.eq y9 wax0 wax2 w7 y1 y3 y5 w1
       ·rcases step53 k (83) with w3|w3
        ·exact FQ.g16 _k56 2 n2 n3 n0 Q2 Q3 Q0 p7 p4 ie y9 wax0 wax2 w7 y1 y5 w3
        ·exact FQ.g17 _k58 28 n2 n3 p8 n4 Q1 Q0 p7 p4 hg high.eq wax0 wax2 w7 y3 y5 w1 w3
      ·exact FQ.g17 _k58 29 n2 n3 p8 n4 Q1 Q3 Q0 p7 um hg high.eq wax0 wax2 w7 y3 w8 m3
     ·exact FQ.g17 _k58 30 n2 n3 n4 Q1 Q3 Q0 p7 p4 hg ie high.eq wax0 wax2 w7 y3 w4 k3
   ·rcases h.mains60 high with ⟨y0,w0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩|⟨y0,w0,w7,m0,x6⟩
    ·rcases h.cash67 with y1|⟨y1,y8⟩
     ·exact False.elim (FQ.f1 _k46 1 y0 y1)
     ·obtain ⟨y3,w4,m6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      exact FQ.g17 _k58 31 n2 p8 n4 Q1 Q0 p6 av ie lm high.eq high.w2 y9 wax0 wax1 wax2 y8 m6
    ·obtain ⟨y1,y8,m1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (42) with y3|y3
     ·rcases step53 p (373) with y5|y5
      ·exact False.elim (FQ.f9 _k52 3 p9 n0 n1 high.eq y9 wax0 w0 m0 y3 y5)
      ·exact FQ.g17 _k59 0 n2 n0 n6 Q1 Q0 ut hg lm high.w2 wax0 wax1 wax2 y0 w7 m1 y3 y5
     ·exact FQ.g17 _k59 1 n2 n4 Q1 Q0 ut ie high.eq y9 wax0 wax1 wax2 y0 w0 w7 m0 m1 y3
    ·obtain ⟨y1,y8,m1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with y3|⟨y3,w4,m6,m4,u4,k3⟩
     ·exact FQ.g17 _k59 2 n2 p9 n6 Q1 Q0 ut lm high.eq y9 wax0 wax1 wax2 y0 w0 m0 m1 y3
     ·exact False.elim (FQ.f6 _k49 1 p9 n4 high.w2 w7 y3 w4)
    ·obtain ⟨y1,y8,m1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g17 _k59 3 n2 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 wax1 wax2 y0 w0 m0 m1
    ·obtain ⟨y1,y8,m1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g17 _k59 3 n2 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 wax1 wax2 y0 w0 m0 m1
   ·rcases se y9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y0,w0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩|⟨y0,w0,w7,m0,x6⟩
     ·rcases h.cash67 with y1|⟨y1,y8⟩
      ·exact False.elim (FQ.f1 _k46 1 y0 y1)
      ·obtain ⟨y3,w4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k59 4 n2 n3 p8 n4 Q1 Q0 p6 av ie lm high.eq high.w2 y9 wax0 y7 y8 w4
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k59 5 n2 n3 p8 n0 Q1 Q0 ut ie high.eq high.w2 y9 wax0 y7 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k59 6 n2 n3 p9 Q1 Q0 ut ie lm high.eq high.w2 high.w5 y9 wax0 y7 y0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k59 7 n2 n3 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 y7 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k59 7 n2 n3 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax0 y7 y0 w0 m0 y8
    ·rcases h.mains60 high with ⟨y0,w0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0⟩|⟨y0,w0,w7,m0,x6⟩|⟨y0,w0,w7,m0,x6⟩
     ·rcases h.cash67 with y1|⟨y1,y8⟩
      ·exact False.elim (FQ.f1 _k46 1 y0 y1)
      ·obtain ⟨y3,w4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k59 8 n2 n3 p8 n4 Q1 Q0 p6 av ie lm high.eq high.w2 y9 wax1 ge8 y8 w4
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k59 9 n2 n3 p8 n0 Q1 Q0 ut ie high.eq high.w2 y9 wax1 ge8 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k59 10 n2 n3 n1 Q1 Q0 ut ie lm high.eq high.w2 high.w5 y9 wax1 ge8 y0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k59 11 n2 n3 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax1 ge8 y0 w0 m0 y8
     ·obtain ⟨y1,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k59 11 n2 n3 p8 n0 Q1 Q0 ut ie lm high.eq y9 wax1 ge8 y0 w0 m0 y8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 y9 with y0|⟨y0,w0⟩|y0
   ·exact FQ.g17 _k59 12 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av high.eq y9 m9 y y2 y0
   ·exact FQ.g17 _k59 13 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av high.eq y9 m9 y y2 y0 w0
   ·rcases h.mains60 high with ⟨y1,y8⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5⟩|⟨y1,y8,m1,m5,x9⟩|⟨y1,y8,m1,m5,x9⟩
    ·rcases h.cash67 with y3|⟨y3,w4⟩
     ·exact False.elim (FQ.f1 _k46 1 y1 y3)
     ·exact FQ.g17 _k59 14 n3 p8 n4 Q1 Q0 p6 av ie lm high.eq high.w2 y9 m9 y y2 y0 w4
    ·exact FQ.g17 _k59 15 n3 p8 n0 Q1 Q0 ut ie high.eq high.w2 y9 m9 y y2 y0 y1 y8 m5
    ·rcases h.vCases with y3|⟨y3,w4,m6,m4,u4,k3⟩
     ·exact FQ.g17 _k59 16 n3 p9 n6 Q1 Q0 ut lm high.eq y9 m9 y y2 y0 y1 y8 m5 y3
     ·exact False.elim (FQ.f6 _k49 1 p9 n4 high.w2 m1 y3 w4)
    ·exact FQ.g17 _k59 17 n3 p8 n0 Q1 Q0 ut ie lm high.eq y9 m9 y y2 y0 y1 y8 m5
    ·exact FQ.g17 _k59 17 n3 p8 n0 Q1 Q0 ut ie lm high.eq y9 m9 y y2 y0 y1 y8 m5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 y9 with y0|⟨y0,w0,w7⟩|y0
   ·exact FQ.g17 _k59 18 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av high.eq y9 m9 y y2 y0
   ·exact FQ.g17 _k59 19 p8 n4 n6 Q1 Q3 Q0 p7 p4 av lm high.eq high.w2 y9 m9 y y2 w0
   ·exact FQ.g17 _k59 20 n3 n1 n6 Q1 Q0 p4 p6 av ie lm high.eq high.w2 y9 m9 y y2 y0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k59 21 n3 p8 n4 n0 n6 Q1 Q3 Q0 p7 p4 av high.eq high.w2 y9 m9 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

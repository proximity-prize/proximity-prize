import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F642_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def rq:=m 4 (a (s v3 v4) v7)
def rr:=a (a v5 v2) (m 2 v6)
def rs:=a (s (s v7 v4) v15) (m 2 v6)
def rt:=a (a (a (a (a (a (a (m 5062281047 (s v0 v1)) (m 4530750429 v1)) (m (-4448158303) v2)) (m 1579597192 v3)) (m 2014714323 (s v4 v5))) (m (-3594311115) v6)) (m (-974329748) (s v7 v5))) (m 65587260 v8)
def ru:=s (s v4 v10) v6
def rv:=a (a v3 v15) (m 2 v6)
def rw:=s (a (m 3 v6) v2) (m 2 v0)
def rx:=a (s (s v0 v3) v2) (m 2 v5)
def ry:=s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)
def rz:=s (s v3 v1) v5
def rA:=a (a v3 v14) (m 2 v6)
def rB:=s (a v3 v7) v6
def rC:=s v4 v6
def rD:=m 16 (a (k 19) z1)
def rE:=m 16 (a (k 16) z1)
def rF:=m 16 (a (k 23) z1)
def rG:=m 16 (a (k 18) z1)
def rH:=m 16 (a (k 24) z1)
def rI:=a (a (s (m 2 v4) v7) z1) v6
def rJ:=s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1
def rK:=m 2 v10
def rL:=m 4 (a (s v1 v2) v3)
def rM:=m 4 (a (s v5 v3) v0)
def rN:=m 4 (a (s v4 v8) v5)
def rO:=m 4 (a (s v7 v1) v5)
def rP:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)
def rQ:=s v7 (m 2 v4)
def rR:=m 16 (a (k 22) z1)
def rS:=m 16 (a (k 25) z1)
def rT:=m 16 (a (k 20) z1)
def rU:=m 16 (a (k 21) z1)
def rV:=m 2 v14
def rW:=m 2 v15
def rX:=m 4 (a (k 64) z1)
def jL:=L (k 2) v0
def jM:=L v0 z0
def d:=L z0 v0
def oK:=L (k 2) (s (a (m 3 v1) v2) (m 2 v0))
def f:=L v2 z0
def qK:=L v1 z0
def qV:=L (k 256) v0
def r4:=L (m 2 v0) rL
def rd:=L rL v0
def bL:=E v0 (s (a (m 2 v1) v2) v3)
def ce:=E v1 v4
def cN:=L (a (s (s v0 (m 2 v3)) v2) (m 3 v5)) (m 2 z1)
def jU:=L rz (m 2 (n (k 46)))
def l0:=L v4 (m 16 (k 17))
def bK:=L v0 z1
def lg:=E rL (m 6 v4)
def lp:=L rX (a (s (s v3 v2) v5) (m 2 v0))
def lv:=L (m 4 (a (k 81) z1)) (a (a v1 v5) (m 2 v0))
def iX:=L v4 (m 16 (k 24))
def x:=L z0 v1
def lI:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def lM:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def lP:=E v4 z1
def lQ:=E v5 z1
def lW:=L rz (m 2 (n (k 49)))
def j5:=L v4 (m 16 (k 18))
def o8:=L rz (m 2 (n (k 54)))
def oe:=L v4 (m 16 (k 20))
def oq:=L (m 4 (a (k 56) z1)) rx
def oC:=L v4 (m 16 (k 21))
def oL:=L rX rx
def du:=E v1 (m 2 v4)
def oR:=L (m 4 (a (k 96) z1)) rx
def oU:=L (m 4 (a (k 101) z1)) rx
def oV:=L v4 (m 16 (k 19))
def oW:=L (m 4 (a (k 117) z1)) rx
def oX:=L v4 (m 16 (k 22))
def q0:=L rz (m 2 (n (k 134)))
def q3:=L v4 (m 16 (k 25))
def q5:=L rz (m 2 (n (k 145)))
def qb:=L v4 (m 16 (k 27))
def qd:=L rz (m 2 (n (k 150)))
def qk:=L v4 (m 16 (k 28))
def dX:=E rM (m 6 v4)
def cp:=L (a (s (s v0 (m 2 v3)) v2) (m 3 v6)) (m 2 z1)
def q:=L (a z0 z1) v6
def qH:=L (s (s v3 v1) v6) (m 2 (n (k 49)))
def qJ:=L rr (m 4 (k 61))
def jD:=E v1 (s (a (m 2 v2) v3) v4)
def jE:=E (m 4 (a (s v5 v4) v1)) (m 6 v6)
def qL:=L (s (s v4 v2) v0) (m 2 (n (k 49)))
def qM:=L (m 4 (a (k 61) z1)) (a (a v5 v3) (m 2 v0))
def qN:=L v6 (m 16 (k 18))
def qO:=L rD v4
def qP:=L rr (m 4 (k 67))
def qQ:=L (s (s v3 v1) v6) (m 2 (n (k 57)))
def qR:=L rr (m 4 (k 71))
def qS:=L (s (s v4 v2) v0) (m 2 (n (k 57)))
def qT:=L (m 4 (a (k 71) z1)) (a (a v5 v3) (m 2 v0))
def qU:=L v6 (m 16 (k 21))
def jF:=L rR v4
def qW:=L rr (m 4 (k 77))
def qX:=L rX (a (s (s v0 v3) v2) (m 2 v6))
def qY:=L rr (m 4 (k 81))
def jG:=L rS v4
def qZ:=L rr (m 4 (k 87))
def r0:=L (m 16 (a (k 26) z1)) v4
def r1:=L rr (m 4 (k 90))
def r2:=G (m 2 (s (m 3 v2) (m 2 v3))) (a (m 3 (s v1 v4)) v0)
def r3:=E v5 (s (a (m 2 v3) v1) v2)
def r5:=L v5 (s (a (m 2 v2) v4) (m 4 v6))
def r6:=L (k 2) (s (a (m 3 v0) v6) (m 2 v4))
def r7:=L (m 2 (a z1 z1)) (a (s (s v5 (m 2 v2)) v1) (m 3 v0))
def gz:=L (m 7 v4) rM
def r8:=L rE v4
def r9:=L rr (m 4 (k 74))
def jH:=L rT v4
def ra:=L rr (m 4 (k 91))
def rb:=L rr (m 4 (k 100))
def rc:=L rr (m 4 (k 113))
def jI:=L (m 11 v4) rM
def re:=L rr (m 4 (k 119))
def rf:=L rF v4
def rg:=L rr (m 4 (k 136))
def dv:=L (a v2 v1) z1
def cW:=L z0 v3
def jJ:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def jK:=E v5 (m 2 v6)
def rh:=L (s (s v4 v5) v0) (m 2 (n (k 88)))
def ri:=L v6 (m 16 (k 16))
def rj:=L (k 256) v2
def rk:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v1 v5)) v0)
def rl:=E v4 (m 2 v2)
def rm:=L (k 2) (s (a (m 3 v0) v6) (m 2 v5))
def dZ:=L v6 z0
def rn:=L v3 (k 341)
def b6:=L z0 v2
def ro:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def iw:=L v6 v7
def rp:=E rN v6
def jN:=L (a (m 2 v7) v1) (a v5 v8)
def iI:=L rE v6
def jO:=L v4 (k 122)
def jP:=L v3 z0
def iJ:=L (a v1 v0) z1
def iK:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def iL:=L (k 256) v6
def iM:=L (a v8 z1) v5
def iN:=E v5 (s (a (m 2 v7) v2) v8)
def jQ:=E rN (m 0 v6)
def jR:=E rN (m 1 v6)
def iO:=L (k 256) v1
def iP:=G (m 2 (s (m 3 v2) (m 2 v3))) (a (m 3 (s v4 v5)) v0)
def iQ:=E v6 (s (a (m 2 v3) v4) v2)
def iR:=E v3 v1
def jS:=E (m 4 (a (s v7 v2) v6)) (m 6 v1)
def iS:=L (k 2) (s (a (m 3 v0) v8) (m 2 v5))
def cT:=L v8 z0
def jT:=L v7 (k 213)
def dr:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def ds:=E v5 (s (a (m 2 v2) v3) v1)
def g0:=E v2 v6
def iT:=E rO (m 6 v6)
def dt:=L (k 2) (s (a (m 3 v0) v8) (m 2 v4))
def jV:=L rG v6
def jW:=L v7 (k 253)
def iU:=L rU v6
def jX:=L v7 (k 293)
def jY:=L (m 7 v1) (m 4 (a (s v7 v2) v6))
def jZ:=L v7 (k 277)
def iV:=L (m 7 v6) rO
def l1:=L v7 (k 381)
def l2:=L rH v6
def l3:=L v7 (k 433)
def l4:=L (m 11 v6) (m 4 (a (s v7 v4) v8))
def l5:=L z0 (s (a (s (m 2 v4) v8) v0) v3)
def l6:=L (s (s v4 v5) v0) (m 2 (n (k 87)))
def l7:=L (a (a v7 v3) (m 2 v0)) (m 4 (k 92))
def g1:=E v2 (m 2 v6)
def g2:=L (m 11 v6) rO
def l8:=L v7 (k 385)
def l9:=L rD v6
def la:=L v7 (k 453)
def lb:=L rR v6
def lc:=L v7 (k 521)
def ld:=L rS v6
def lf:=L v7 (k 589)
def df:=L z0 v4
def ea:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def eb:=L v7 v8
def ec:=E (m 4 (a (s v5 v9) v6)) v7
def ed:=L (a (m 2 v8) v3) (a v6 v9)
def lh:=L rG v7
def li:=L (s v9 v0) (m 2 (k 166))
def lj:=L rD v7
def lk:=L (s (a v5 v6) v0) (m 2 (k 215))
def ll:=L rF v7
def lm:=L (s v9 v0) (m 2 (k 210))
def ln:=L rH v7
def lo:=L (s (a v5 v6) v0) (m 2 (k 269))
def lq:=L (m 16 (a (k 28) z1)) v7
def lr:=L (s v9 v0) (m 2 (k 254))
def ls:=L (m 16 (a (k 29) z1)) v7
def lu:=L (s (a v5 v6) v0) (m 2 (k 323))
def f4:=T (a (a (a (a rt (m 200 v9)) (m 10 v10)) (m 102286362 v11)) (m 73153222 v12)) z0
def h:=L z0 v8
def e:=L v1 v0
def f5:=L z0 v10
def i1:=L v6 v4
def j:=L (m 2 v5) v9
def i2:=L v5 (a v3 v0)
def iW:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def g3:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def lw:=E (a (s v3 v4) v7) z0
def b:=L z0 v11
def t:=L z0 v12
def g4:=L (n v13) v11
def g5:=L (k 256) v13
def lx:=E rq v13
def ly:=L (m (-4) v13) v12
def g6:=L (a v6 v5) (a v4 v0)
def lz:=E rq (m 2 v13)
def lA:=L (m (-8) v13) v12
def lB:=L (m 3 v13) rq
def lC:=L (m (-12) v13) v12
def i:=L v6 z1
def lD:=L (a (a v6 v0) v2) z1
def lE:=L (m 2 v2) (a v3 v0)
def lF:=L z0 (a (a v3 v7) v0)
def lG:=L rq (n v13)
def lH:=L (m 3 rq) v12
def c:=T (a (a (a (a (a (a rt (m 2296515264 v6)) (m 200 v9)) (m (-1067524241) v10)) (m 10 v11)) (m 102286362 v12)) (m 73153222 v13)) z0
def g:=L (n v14) v12
def N:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bQ:=L z0 v5
def cn:=L (a v2 v5) z1
def b2:=L (k 256) v14
def bd:=L v14 v10
def iY:=L (a (m (-12) v14) (m 3 rq)) v13
def iZ:=L (s rK v0) v4
def bj:=E rq v14
def be:=L (m (-12) v14) v13
def bl:=L (s v10 v14) v8
def g7:=L v10 v4
def g8:=L (a v14 v6) v4
def lJ:=L rV rq
def j0:=L (s (m 3 rq) (m 15 v14)) v13
def i3:=L v7 v4
def lK:=L (m 3 v14) rq
def lL:=L (m 5 v14) rq
def dN:=L (m (-4) v14) v13
def j1:=L (a v0 v2) z1
def bf:=L (m 7 v14) rq
def lN:=L (m 2 v5) (a v4 v0)
def dg:=E v3 (s v4 v7)
def j2:=L (m 2 v2) v4
def b1:=E v10 v14
def lO:=L (m 4 v14) v12
def j3:=L (m 9 v14) v13
def bt:=L (m 5 v7) (a (a (s (a (m 4 v10) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def ee:=E rq (m 6 v14)
def D:=L (m 4 (a z0 z1)) (s v9 (m 2 v5))
def o:=L v5 z0
def cx:=L rE v14
def i4:=L (m 2 (a (n (k 46)) z1)) ru
def I:=L v9 z0
def b7:=L (m (-8) v14) v13
def i5:=L rD v14
def j4:=L (m 2 (a (n (k 54)) z1)) ru
def b8:=L z0 v15
def b5:=L (a v2 (m 3 v5)) v15
def lR:=L rq z0
def bk:=L (a rK v15) (a v7 v4)
def lS:=L rB (m 2 (k 172))
def lT:=L (m 2 (a (k 172) z1)) rB
def dO:=L v14 (m 16 (k 16))
def lU:=L (a z0 z1) v0
def lV:=L (a (k 122) z1) v3
def ef:=L v14 (m 16 (k 17))
def cy:=L z0 v9
def dP:=E v2 z1
def dQ:=E v15 z1
def dR:=L (m 16 (a (k 17) z1)) v14
def lX:=L v3 (k 129)
def lY:=L (a (k 129) z1) v3
def lZ:=L v14 (m 16 (k 18))
def o0:=L (m 2 (a (k 166) z1)) rC
def i6:=L v14 (m 16 (k 19))
def o1:=L (m 2 (a (k 215) z1)) rB
def g9:=L v14 (m 16 (k 20))
def o2:=L rT v14
def o3:=L rC (m 2 (k 184))
def o4:=L (m 2 (a (k 184) z1)) rC
def ga:=L v14 (m 16 (k 21))
def f6:=L rU v14
def o5:=L v3 (k 158)
def o6:=L (a (k 158) z1) v3
def i7:=L v14 (m 16 (k 22))
def gb:=L rR v14
def o7:=L v3 (k 165)
def o9:=L (a (k 165) z1) v3
def eg:=L v14 (m 16 (k 23))
def oa:=L (m 2 (a (k 210) z1)) rC
def gc:=L v14 (m 16 (k 24))
def ob:=L (m 2 (a (k 269) z1)) rB
def i8:=L v14 (m 16 (k 25))
def i9:=L rS v14
def oc:=L rC (m 2 (k 228))
def od:=L (m 2 (a (k 228) z1)) rC
def dS:=L v14 (m 16 (k 26))
def dT:=L (m 16 (a (k 26) z1)) v14
def og:=L v3 (k 194)
def oh:=L (a (k 194) z1) v3
def oi:=L v14 (m 16 (k 27))
def f7:=L (m 16 (a (k 27) z1)) v14
def oj:=L v3 (k 201)
def ol:=L (a (k 201) z1) v3
def om:=L v14 (m 16 (k 28))
def oo:=L (m 2 (a (k 254) z1)) rC
def op:=L v14 (m 16 (k 29))
def os:=L (m 2 (a (k 323) z1)) rB
def ot:=L v14 (m 16 (k 30))
def ou:=L (m 16 (a (k 30) z1)) v14
def ov:=L rC (m 2 (k 272))
def ow:=L (m 2 (a (k 272) z1)) rC
def ox:=L v14 (m 16 (k 31))
def oy:=L (m 16 (a (k 31) z1)) v14
def oz:=L v3 (k 230)
def oA:=L (a (k 230) z1) v3
def oB:=L v14 (m 16 (k 32))
def oD:=L (m 16 (a (k 32) z1)) v14
def j6:=L rV v10
def oE:=L v15 v14
def oF:=L (m (-5) v14) v13
def gd:=L (s (m 4 v10) (m 2 (a v4 v0))) v15
def oG:=L v15 rV
def oH:=L rV v12
def oI:=L rV v13
def j7:=L (s v15 v14) v12
def oJ:=L v15 (m 3 v14)
def oM:=L (a (m (-3) v14) (m 3 v15)) v13
def cU:=L (a v2 (m 3 v5)) v14
def co:=L (k 256) v15
def cz:=L v15 v10
def ia:=L (a v6 v1) (a (a rJ v14) v0)
def oN:=L (a v4 z1) v7
def J:=E v7 (s (a rK v14) v4)
def oO:=E rq rW
def oP:=L (m (-9) v15) v13
def dU:=L (a v6 v1) (a (a rJ v15) v0)
def l:=E v7 (s (a rK v15) v4)
def j8:=E rq (m 3 v14)
def j9:=L (m (-6) v14) v13
def dV:=L v5 z1
def eh:=L (k 2) v9
def dW:=L (k 3) v15
def oQ:=E rq (m 4 v15)
def ja:=L (m (-3) v15) v13
def gf:=L (a v0 v2) v6
def gg:=E rq (m 5 v14)
def gh:=L (m 0 v14) v13
def oS:=L rs (m 4 (k 38))
def oT:=L (m 4 (a (k 38) z1)) rs
def b9:=G (m 2 (s (m 3 v4) rK)) (a (m 3 (s v14 v0)) v6)
def M:=E v10 v15
def y:=E rq (m 6 v15)
def z:=L (m (-4) v15) v13
def ib:=L (s v9 (m 2 v5)) (m 4 z0)
def cb:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ic:=L (a (k 341) z1) v7
def ie:=L v15 (m 16 (k 16))
def bR:=L z0 v14
def gi:=L v7 (k 341)
def cV:=L (a (s rQ v14) (m 3 v6)) (m 2 z1)
def jb:=L rG v15
def jc:=L v3 (k 253)
def gj:=L (a (k 253) z1) v3
def gk:=L v15 (m 16 (k 19))
def gl:=L (m 4 (a (k 67) z1)) rA
def gm:=L v15 (m 16 (k 20))
def ig:=L rU v15
def ih:=L v3 (k 293)
def f8:=L (a (k 293) z1) v3
def f9:=L v15 (m 16 (k 22))
def fa:=L (m 4 (a (k 77) z1)) rA
def fb:=L v15 (m 16 (k 23))
def fc:=L rF v15
def fd:=L (a (s (s v7 v4) v14) (m 2 v6)) (m 4 (k 64))
def fe:=L rH v15
def ff:=L v7 (k 533)
def fg:=L (a (k 533) z1) v7
def fh:=L v15 (m 16 (k 25))
def fi:=L (m 4 (a (k 87) z1)) rA
def fj:=L v15 (m 16 (k 26))
def fk:=L (m 4 (a (k 90) z1)) rA
def gn:=L rT v15
def go:=L (m 2 (a (n (k 57)) z1)) ru
def ii:=L (m 16 (a (k 17) z1)) v15
def fl:=L (m 2 (a (n (k 49)) z1)) ru
def r:=G (m 2 (s (m 3 v4) rK)) (a (m 3 (s v15 v0)) v6)
def oY:=L (m 2 (a z1 z1)) (a (s rQ v14) (m 3 v6))
def ei:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def oZ:=L rw (s rI v14)
def ij:=L (s rI v15) z0
def ik:=L rw z1
def jd:=L (m 4 (a (k 74) z1)) rv
def gp:=L rG v14
def je:=L v7 (k 405)
def jf:=L (a (k 405) z1) v7
def il:=L (m 4 (a (k 91) z1)) rv
def jg:=L rs (m 4 (k 56))
def bF:=L (a (s rQ v15) (m 3 v6)) (m 2 z1)
def q1:=L v3 (k 381)
def ej:=E rq (m 7 v14)
def jh:=L (a (k 381) z1) v3
def ji:=L (m 4 (a (k 100) z1)) rv
def jj:=L rF v14
def jk:=L rs (m 4 (k 64))
def gq:=L rH v14
def q2:=L v3 (k 433)
def jl:=L (a (k 433) z1) v3
def jm:=L (m 4 (a (k 113) z1)) rv
def jn:=L rs (m 4 (k 72))
def jo:=L (m 4 (a (k 72) z1)) rs
def jp:=L (m 2 (a z1 z1)) (a (s rQ v15) (m 3 v6))
def fm:=L rw (s rI v15)
def jq:=L (a (k 277) z1) v3
def q4:=L (m 8 v14) rq
def B:=E v10 rV
def A:=E v8 v10
def w:=L (m (-3) v14) v13
def q6:=L rq (m 9 v14)
def q7:=E v10 rW
def q8:=E rq (m 10 v15)
def V:=L (m 11 v14) rq
def q9:=L v4 (k 341)
def jr:=L (a (k 341) z1) v4
def qa:=L v3 (k 385)
def im:=L (a (k 385) z1) v3
def js:=L rs (m 4 (k 96))
def jt:=L rs (m 4 (k 101))
def qc:=L v3 (k 453)
def io:=L (a (k 453) z1) v3
def ip:=L (m 4 (a (k 119) z1)) rv
def iq:=L rs (m 4 (k 117))
def ju:=L v3 (k 521)
def ir:=L (a (k 521) z1) v3
def it:=L (m 4 (a (k 136) z1)) rv
def jv:=L v3 (k 589)
def gr:=L (a (k 589) z1) v3
def gs:=L (m 16 (a (k 28) z1)) v14
def gu:=L (m 2 (a (n (k 150)) z1)) ru
def gv:=L (m 2 (a (n (k 145)) z1)) ru
def iu:=L (m 2 (a (n (k 134)) z1)) ru
def qe:=L ru (m 2 (n (k 86)))
def qf:=L rv (m 4 (k 91))
def qg:=L (m 4 (a (k 92) z1)) rv
def qh:=L (m 2 (a (n (k 88)) z1)) ru
def qi:=L (m 2 (a (n (k 87)) z1)) ru
def qj:=L (m 2 (a (n (k 86)) z1)) ru
def fo:=E v10 (m 3 v14)
def ql:=L rq (m 15 v14)
def iv:=E rq (m 16 v14)
def qm:=L (m 17 v14) rq
def qn:=L (m 4 v14) v10
def qo:=L (m 4 v14) v8
def qp:=L v16 v15
def qq:=L (m (-5) v15) v13
def gw:=L (m 4 (s (s (a v14 rK) v7) v4)) v16
def qr:=L v16 rW
def qs:=L rW v12
def qt:=L rW v13
def jw:=L (s v16 v15) v12
def qu:=L v16 (m 3 v15)
def qv:=L (m 9 v15) v13
def qw:=L (s v10 v15) v8
def qx:=L rW v10
def qy:=L (a (m (-3) v15) (m 3 v16)) v13
def bm:=L ry v16
def cl:=L v16 (k 1682)
def jx:=L rE v15
def cO:=L v16 (k 2002)
def dY:=L v16 (k 2322)
def jy:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v14)) (m 20 rw)) (m 2 v16)
def jz:=L v16 (k 828)
def qz:=L (a (k 213) z1) v3
def jA:=L (k 2) rw
def gx:=L (s (s (s (s (a rP (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 rw)) (m 2 v16)
def jB:=L v16 (k 2108)
def cf:=L (s (a (a (s rP (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v16
def cA:=L v16 (k 1042)
def gy:=L v16 (k 1362)
def jC:=L v16 (k 428)
def qA:=L z0 (s v14 v15)
def qB:=L (s v14 v15) v14
def qC:=L (k 256) v16
def qD:=L v16 v10
def qE:=E rq (m 6 v16)
def qF:=L (m (-4) v16) v13
def qG:=L ry v17
def qI:=L v17 (k 1682)
def U:Int:=400
def W:Int:=146306444
def b0:Int:=204572724
def b3:Int:=1040384175
def b4:Int:=1040384575
def ba:Int:=131174520
def bb:Int:=219459666
def bc:Int:=306859086
def bg:Int:=150
def bh:Int:=1594591854
def bi:Int:=4161538300
def bn:Int:=3121152225
def bo:Int:=600
def bp:Int:=1063061236
def bq:Int:=120
def br:Int:=1227436344
def bs:Int:=877838664
def bu:Int:=438919332
def bv:Int:=613718172
def bw:Int:=1702617960
def bx:Int:=4252244944
def bz:Int:=585225776
def bA:Int:=818290896
def bB:Int:=8896316606
def bC:Int:=102286362
def bD:Int:=3953646978
def bE:Int:=73153222
def bG:Int:=13344474909
def bH:Int:=3121153725
def bI:Int:=3189183708
def bJ:Int:=35585266424
def bM:Int:=3121152525
def bN:Int:=524698080
def bO:Int:=531530618
def bP:Int:=787047120
def bS:Int:=200
def bT:Int:=65587260
def bU:Int:=1187795408
def bV:Int:=2400
def bW:Int:=2080769150
def bX:Int:=4448158303
def bY:=-196761780
def bZ:Int:=196761780
def ca:Int:=789798596
def cc:Int:=393523560
def cd:Int:=6378367416
def cg:Int:=2595591702
def ch:Int:=26688949818
def ci:Int:=2553926940
def cj:Int:=4161536700
def ck:Int:=439849095
def cm:Int:=4067469305
def cq:Int:=1320
def cr:Int:=13501799784
def cs:Int:=53377899636
def ct:Int:=587156895996
def cu:Int:=70162041576
def cv:Int:=8657518320
def cw:Int:=9656225304
def cB:=-131174520
def cC:=-2270032266
def cD:=-393523560
def cE:Int:=10382366808
def cF:Int:=1200
def cG:Int:=2080768350
def cH:Int:=2270032266
def cI:Int:=2369395788
def cJ:Int:=24592953820
def cK:Int:=2989044071
def cL:Int:=36246003432
def cM:Int:=394899298
def cP:=-4161538300
def cQ:Int:=1040384075
def cR:Int:=3459515252
def cS:Int:=6148238455
def cX:Int:=10669262043
def cY:Int:=12484610100
def cZ:Int:=1396234146
def d0:Int:=1513542365
def d1:Int:=1781695112
def d2:Int:=1976823489
def d3:Int:=212058129412
def d4:Int:=228806785312
def d5:Int:=2459295382
def d6:Int:=2553929690
def d7:Int:=260940700548
def d8:Int:=2746675948
def d9:Int:=31023399260
def da:Int:=4161536300
def db:Int:=48809631660
def dc:Int:=5930469417
def dd:Int:=8323072600
def de:Int:=93070197780
def dh:Int:=1184697894
def di:Int:=13733379740
def dj:Int:=1387611036
def dk:Int:=217117328
def dl:Int:=3027084730
def dm:Int:=3328340732
def dn:Int:=5107853880
def dp:Int:=8323073400
def dq:Int:=851308980
def dw:=-789798596
def dx:Int:=15034066404
def dy:Int:=1576442816
def dz:Int:=1634454372
def dA:Int:=1755677328
def dB:Int:=18123001716
def dC:Int:=202095920
def dD:Int:=23721881868
def dE:Int:=2405016050
def dF:Int:=2454872688
def dG:Int:=3594311515
def dH:Int:=3594313765
def dI:Int:=50207466848
def dJ:Int:=6242307450
def dK:Int:=693589450
def dL:Int:=7661789820
def dM:Int:=8609696603
def e0:=-787047120
def e1:Int:=1184699394
def e2:Int:=12205332844
def e3:Int:=12459314906
def e4:Int:=12484608900
def e5:Int:=1891693555
def e6:Int:=4530750429
def e7:Int:=4890086292
def e8:Int:=6242305050
def e9:Int:=694050644
def ek:=-1184697894
def el:=-1184699394
def em:=-28859157891
def en:=-394899298
def eo:Int:=1014108144
def ep:Int:=10669266993
def er:Int:=1135016133
def es:Int:=11894971568
def et:Int:=12065791346
def eu:Int:=12219581722
def ev:Int:=12296476910
def ew:Int:=12484614900
def ey:Int:=12680952850
def ez:Int:=1294808
def eA:Int:=1297795851
def eB:Int:=1370999285
def eC:Int:=13870756772
def eD:Int:=13919546717
def eE:Int:=1512049138
def eF:Int:=15573550212
def eG:Int:=15814587912
def eH:Int:=16269877220
def eI:Int:=16366869544
def eJ:Int:=1952425583
def eK:Int:=19923448196
def eL:Int:=20249124188
def eM:Int:=2118809809
def eN:Int:=24088627398
def eO:Int:=262349040
def eP:Int:=2892597362
def eQ:Int:=292612888
def eR:Int:=31780133816
def eS:Int:=4499572748
def eT:Int:=4738791576
def eU:Int:=5841214306
def eV:Int:=593897704
def eW:Int:=6011621886
def eX:Int:=6032895673
def eY:Int:=6209522301
def eZ:Int:=6810471840
def f0:Int:=7188623030
def f1:Int:=7444012832
def f2:Int:=77528083282
def f3:Int:=9269392180
def fp:=-1608028371
def fq:=-2369395788
def fr:=-394899798
def fs:=-4161534300
def ft:=-6204678052
def fu:=-65587260
def fv:Int:=10382364808
def fw:Int:=12475987840
def fx:Int:=137330711100
def fy:Int:=1387178900
def fz:Int:=14619149904
def fA:Int:=15034073004
def fB:Int:=1551169963
def fC:Int:=15814585112
def fD:Int:=18123011316
def fE:Int:=20492298858
def fF:Int:=2081416054
def fG:Int:=217125328
def fH:Int:=23721877668
def fI:Int:=24592973820
def fJ:Int:=26640522929
def fK:Int:=2989045071
def fL:Int:=3102339926
def fM:Int:=36246022632
def fN:Int:=4086287504
def fO:Int:=409145448
def fP:Int:=48809709660
def fQ:Int:=4916903
def fR:Int:=4992519598
def fS:Int:=50207500648
def fT:Int:=5168720718
def fU:Int:=6204680052
def fV:Int:=6229657453
def fW:Int:=639556724
def fX:Int:=68665355550
def fY:Int:=68665381950
def fZ:Int:=940864922
def gA:=-11248478911
def gB:=-1574094240
def gC:=-2536190570
def gD:=-3594311515
def gE:=-3594313515
def gF:=-524698080
def gG:Int:=1001936981
def gH:Int:=100795626391
def gI:Int:=1019148886
def gJ:Int:=10391195753
def gK:Int:=1040385375
def gL:Int:=10782934545
def gM:Int:=11680162659
def gN:Int:=11682428612
def gO:Int:=1170233132
def gP:Int:=11860938834
def gQ:Int:=12023243772
def gR:Int:=12202427415
def gS:Int:=12756734832
def gT:Int:=1297795601
def gU:Int:=13313362928
def gV:Int:=13425281324
def gW:Int:=15050124642
def gX:Int:=1574094240
def gY:Int:=16465632234
def gZ:Int:=1882604669
def h0:Int:=1882608169
def h1:Int:=1948659496
def h2:Int:=2028216288
def h3:Int:=20492284858
def h4:Int:=21338524086
def h5:Int:=21992733330
def h6:Int:=2380683076
def h7:Int:=24439163444
def h8:Int:=246041536
def h9:Int:=2536190570
def ha:Int:=25361905700
def hb:Int:=2792468292
def hc:Int:=2809316742
def hd:Int:=2873701289
def he:Int:=2873705289
def hf:Int:=28859157891
def hg:Int:=2972676962
def hh:Int:=299076038
def hi:Int:=3024098276
def hj:Int:=3072156469
def hk:Int:=3152885632
def hl:Int:=3268908744
def hm:Int:=33608588929
def hn:Int:=34179569859
def ho:Int:=3518792760
def hp:Int:=3563390224
def hq:Int:=3590133273
def hr:Int:=3765209338
def hs:Int:=3893387553
def ht:Int:=39946170604
def hu:Int:=404191840
def hv:Int:=40733217724
def hw:Int:=4530752829
def hx:Int:=4738797576
def hy:Int:=48177254796
def hz:Int:=4918590764
def hA:Int:=5107859380
def hB:Int:=5191183404
def hC:Int:=5493351896
def hD:Int:=5747402578
def hE:Int:=5785194724
def hF:Int:=5893786181
def hG:Int:=590285340
def hH:Int:=598152076
def hI:Int:=6121098789
def hJ:Int:=6121102789
def hK:Int:=6148243455
def hL:Int:=6242304450
def hM:Int:=658378998
def hN:Int:=6712640662
def hO:Int:=6712648662
def hP:Int:=694050548
def hQ:Int:=7855932031
def hR:Int:=8027242970
def hS:Int:=8197888689
def hT:Int:=8201960377
def hU:Int:=882852566
def hV:Int:=8999145496
def hW:Int:=9082474995
def hX:Int:=920577258
def hY:Int:=9477583152
def hZ:Int:=974329748
def i0:Int:=974330498
def ix:=-10669266993
def iy:=-11844917199
def iz:=-2369398788
def iA:=-28859222391
def iB:=-7188623030
def iC:=-940864922
def iD:Int:=133444749090
def iE:Int:=137330697900
def iF:Int:=212058477412
def iG:Int:=228806617312
def iH:Int:=260940654348
@[reducible] def c0:List FQ.C:=[p [jL,jM] [1,1]]
@[reducible] def c1:List FQ.C:=[p [d,oK,f,qK] [2,1,1,3]]
@[reducible] def c2:List FQ.C:=[p [qV,r4,rd] [1,1,1]]
@[reducible] def c3:List FQ.C:=[p [bL,ce,cN,jU,l0] [-1,1,1,3,1],p [bK,lg,lp,lv,iX] [16,1,4,4,6],p [bK,x,lI,lM,lP,lQ] [2,1,1,1,-3,1],p [bL,ce,cN,lW,j5] [-1,1,1,3,1],p [bL,ce,cN,o8,oe] [-1,1,1,3,1],p [bL,ce,cN,oq,oC] [1,2,2,3,2],p [bL,ce,cN,oL,iX] [1,2,2,3,2],p [bL,du,cN,oR,j5] [1,2,2,3,4],p [bL,du,cN,oU,oV] [1,2,2,3,4],p [bL,du,cN,oW,oX] [1,2,2,3,4],p [bL,du,cN,q0,q3] [-1,1,1,3,2],p [bL,du,cN,q5,qb] [-1,1,1,3,2],p [bL,du,cN,qd,qk] [-1,1,1,3,2]]
@[reducible] def c4:List FQ.C:=[p [bL,ce,dX,cp,q,qH,qJ] [-2,6,-1,6,16,10,4],p [bK,jD,jE,qL,qM,qN] [16,-4,1,8,4,6],p [bL,ce,dX,cp,q,qO,qP] [4,8,-3,8,48,10,12],p [bL,ce,dX,cp,q,qQ,qR] [-2,6,-1,6,16,10,4],p [bK,jD,jE,qS,qT,qU] [16,-4,1,8,4,6],p [bL,ce,dX,cp,q,jF,qW] [4,8,-3,8,48,10,12],p [bL,ce,dX,cp,q,qX,qY] [3,6,-1,6,16,5,4],p [bL,ce,dX,cp,q,jG,qZ] [4,8,-3,8,48,10,12],p [bL,ce,dX,cp,q,r0,r1] [4,8,-3,8,48,10,12],p [bK,x,r2,r3,r5,r6,r7] [80,24,7,14,3,12,17],p [bL,ce,gz,cp,q,r8,r9] [4,8,3,8,48,13,12],p [bL,ce,gz,cp,q,jH,ra] [4,8,3,8,48,13,12],p [bL,ce,gz,cp,q,jF,rb] [4,8,3,8,48,13,12],p [bL,ce,gz,cp,q,jG,rc] [4,8,3,8,48,13,12],p [bL,du,jI,cp,q,jH,re] [4,8,3,8,48,17,12],p [bL,du,jI,cp,q,rf,rg] [4,8,3,8,48,17,12]]
@[reducible] def c5:List FQ.C:=[p [bK,x,dv,cW,jJ,jK,rh,ri] [5,3,3,3,1,2,6,4],p [bK,x,rj,rk,rl,rm,dZ,rn] [7,6,16,2,-8,3,3,12]]
@[reducible] def c6:List FQ.C:=[p [d,x,b6,ro,iw,rp,jN,iI,jO,jP] [32,4,8,8,8,-1,4,9,20,24],p [d,iJ,b6,cW,iK,iL,iw,iM,iN,jQ] [14,6,1,2,2,2,2,5,-1,1],p [d,iJ,b6,cW,iK,iL,iw,iM,iN,jR] [14,6,1,2,2,1,2,5,-1,1],p [bK,iO,iP,iQ,iR,jS,iS,cT,jT] [14,10,4,12,8,-3,6,6,12],p [bK,dr,ds,g0,iT,dt,cT,jV,jW] [14,4,12,8,-3,6,6,10,12],p [bK,dr,ds,g0,iT,dt,cT,iU,jX] [14,4,12,8,-3,6,6,10,12],p [bK,iO,iP,iQ,iR,jY,iS,cT,jZ] [14,13,4,12,8,3,6,6,12],p [bK,dr,ds,g0,iV,dt,cT,iU,l1] [14,4,12,8,3,6,6,13,12],p [bK,dr,ds,g0,iV,dt,cT,l2,l3] [14,4,12,8,3,6,6,13,12],p [bK,x,dv,cW,jJ,jK,l4,l5,l6,l7] [15,9,9,41,3,22,4,16,34,16],p [bK,dr,ds,g1,g2,dt,cT,iI,l8] [14,4,12,8,3,6,6,17,12],p [bK,dr,ds,g1,g2,dt,cT,l9,la] [14,4,12,8,3,6,6,17,12],p [bK,dr,ds,g1,g2,dt,cT,lb,lc] [14,4,12,8,3,6,6,17,12],p [bK,dr,ds,g1,g2,dt,cT,ld,lf] [14,4,12,8,3,6,6,17,12]]
@[reducible] def c7:List FQ.C:=[p [bK,x,dv,cW,df,ea,eb,ec,ed,lh,li] [10,14,6,6,2,2,12,1,6,11,10],p [bK,x,dv,cW,df,ea,eb,ec,ed,lj,lk] [20,28,12,12,4,4,24,-3,12,27,20],p [bK,x,dv,cW,df,ea,eb,ec,ed,ll,lm] [10,14,6,6,2,2,12,1,6,11,10],p [bK,x,dv,cW,df,ea,eb,ec,ed,ln,lo] [20,28,12,12,4,4,24,-3,12,27,20],p [bK,x,dv,cW,df,ea,eb,ec,ed,lq,lr] [10,14,6,6,2,2,12,1,6,11,10],p [bK,x,dv,cW,df,ea,eb,ec,ed,ls,lu] [20,28,12,12,4,4,24,-3,12,27,20]]
@[reducible] def c8:List FQ.C:=[p [f4,h,d,b6,e,f5,i1,j,i2,iW,g3,lw,b,t] [2,ba,bD,3400157104,bp,20,gK,U,800,1040383775,5107853080,-3159193584,b0,W]]
@[reducible] def c9:List FQ.C:=[p [f4,h,g4,d,b6,df,e,f5,i1,j,g5,iW,g3,lx,ly] [2,ba,b0,bD,3400159504,800,bp,20,b3,U,96,b3,dn,dw,W],p [f4,h,g4,d,b6,df,e,f5,j,g6,g5,g3,lz,lA] [1,bT,bC,936439314,659695577,U,bO,10,bS,b3,102286458,ci,en,bE],p [f4,h,g4,d,b6,df,e,f5,j,g6,g5,g3,lB,lC] [1,bT,bC,936439314,659695577,U,bO,10,bS,b3,204572868,ci,cM,bE],p [f4,h,g4,i,d,e,f5,j,i2,g5,lD,lE,lF,lG,lH] [4,eO,fO,8692953368,9430046748,2126122472,40,800,cj,727730211,5684291092,6054171060,bi,1136875659,eQ]]
@[reducible] def c10:List FQ.C:=[p [c,h,g,i,d,e,N,b,bQ,j,cn,i2,b2,bd,iY,iZ] [1,bT,bC,eA,936438914,435039534,96491084,10,5286263480,bS,4062193967,2264453688,226102051,1206227077,bE,1136875659],p [c,h,g,i,d,x,N,b,bQ,j,cn,b2,bd,bj,be,iZ] [1,bT,bC,eA,616660552,319778362,dq,10,2538208,bS,1042922383,1704982651,2715862869,30755192,bE,e5],p [c,i,d,x,N,b,bQ,j,cn,bl,b2,g7,g8,lJ,j0,t] [1,408039277,2508354107,319778362,dq,10,2538208,bS,1042922383,bT,104279932,gG,889756574,188704474,bE,bC],p [c,g,i,d,e,b,bQ,j,cn,bl,b2,g7,g8,i3,j0,lK] [1,bC,1259348257,e6,bO,10,3407774128,bS,bX,bT,616352534,gG,38447594,ci,bE,614358964],p [c,g,i,d,e,b,bQ,j,cn,bl,b2,g7,g8,i3,lL,dN] [1,bC,1259348257,e6,bO,10,3407774128,bS,bX,bT,1552457574,gG,38447594,ci,cM,bE],p [c,g,i,d,j1,e,b,j,cn,bl,b2,g7,g8,i3,bf,be] [1,bC,1259348257,7938524557,3407774128,bO,10,bS,b3,bT,1757030394,gG,38447594,ci,cM,bE],p [c,h,d,x,N,b,i1,j,lN,g6,b2,dg,j2,b1,lO,j3] [2,ba,3080812889,fW,bw,20,804569402,U,144873025,1791022300,410,h8,1042922383,2135048482,b0,W],p [c,h,d,e,b,bt,b1,ee,t,dN,f,D,q,o,cx,i4] [1,bT,d2,bO,10,510785388,1559495830,en,bC,bE,bX,bS,1274944888,b3,517287070,fB],p [c,h,d,e,b,j,bt,b1,ee,t,dN,I,f,q,cx,i4] [2,ba,bD,bp,20,b4,1021570776,3118991660,dw,b0,W,b3,bB,2549889776,1034574140,fL],p [c,h,g,d,e,b,bt,b1,bf,b7,f,D,q,o,i5,j4] [1,bT,bC,d2,bO,10,510785388,1559495830,cM,bE,bX,bS,1274944888,b3,517287118,fB],p [c,h,g,d,e,b,j,bt,b1,bf,b7,I,f,q,i5,j4] [2,ba,b0,bD,bp,20,b4,1021570776,3118991660,ca,W,b3,bB,2549889776,1034574236,fL]]
@[reducible] def c11:List FQ.C:=[p [c,h,g,i,d,b6,b8,x,N,b,j,b5,b2,bd,lR,iY,bk] [2,ba,b0,cg,d8,dz,dy,cZ,d5,20,U,dK,444765998,dE,929763,W,cH],p [c,h,g,i,b6,b8,x,N,b,j,b5,b2,bd,bj,be,bk,lS] [3,bZ,bc,10760077423,7945033454,6484678146,3467689193,5062281047,30,bo,b3,9277406679,11847551919,-370229838,bb,7525062321,6866689870],p [c,g,i,d,b8,x,N,b,bQ,j,b5,bl,bj,be,bk,lT,dO] [24,dF,hE,hy,hi,gN,h7,240,h2,4800,hV,gX,hW,dA,gQ,ha,hn],p [c,h,g,i,b6,b8,x,N,b,j,b5,bd,bj,be,bk,cx,lU] [2,ba,b0,cg,dz,dy,cZ,d5,20,U,dK,dE,ck,W,cH,fQ,d8],p [c,g,i,d,b8,e,b,j,b5,bl,bd,bj,be,bk,lV,ef,f] [8,bA,cE,cL,1387180500,bx,80,1600,2774357800,bN,307580752,cK,bz,bi,cJ,11047161607,32810908624],p [c,g,i,d,x,N,b,cy,bl,bd,bj,be,bk,cx,dP,dQ,o] [2,b0,cg,d8,cZ,d5,20,U,ba,h9,ck,W,cH,fQ,iC,cC,bW],p [c,h,g,i,b6,b8,x,N,b,j,b5,bd,bj,be,bk,dR,lX] [12,bP,br,eF,eR,e2,eC,eL,bq,bV,cj,eK,eJ,bs,eI,eY,di],p [c,g,i,d,b8,e,b,j,b5,bl,bd,bj,be,bk,lY,lZ,f] [8,bA,cE,cL,1387180500,bx,80,1600,2774357800,bN,307580752,cK,bz,bi,cJ,11047161607,32810908624],p [c,g,i,d,x,N,b,cy,bl,bd,bj,be,bk,dR,dP,dQ,o] [2,b0,cg,d8,cZ,d5,20,U,ba,h9,ck,W,cH,fQ,iC,cC,bW],p [c,g,i,d,b8,x,N,b,bQ,j,b5,bl,bj,be,bk,o0,i6] [12,br,eP,eN,eE,eU,eu,bq,eo,bV,eS,bP,eB,bs,eW,ey,eD],p [c,g,i,d,b8,x,N,b,bQ,j,b5,bl,bj,be,bk,o1,g9] [24,dF,hE,hy,hi,gN,h7,240,h2,4800,hV,gX,hW,dA,gQ,ha,hn],p [c,h,g,i,b6,b8,x,N,b,j,b5,bd,bj,be,bk,o2,o3] [6,cc,bv,21520154846,15890066908,12969356292,6935378386,10124562094,60,cF,cG,23695103838,2692885259,bu,gW,15121468423,di],p [c,g,i,d,b8,x,N,b,bQ,j,b5,bl,bj,be,bk,o4,ga] [12,br,eP,eN,eE,eU,eu,bq,eo,bV,eS,bP,eB,bs,eW,ey,eD],p [c,h,g,i,b6,b8,x,N,b,j,b5,bd,bj,be,bk,f6,o5] [12,bP,br,eF,eR,e2,eC,eL,bq,bV,cj,eK,eJ,bs,eI,eY,di],p [c,g,i,d,x,N,b,bQ,j,b5,bl,bd,bj,be,bk,o6,i7] [9,hX,gM,h5,hj,hQ,90,gY,1800,dM,hG,hT,h6,hM,dM,hR,hq],p [c,h,g,i,b6,b8,x,N,b,j,b5,bd,bj,be,bk,gb,o7] [12,bP,br,eF,eR,e2,eC,eL,bq,bV,cj,eK,eJ,bs,eI,eY,di]]
@[reducible] def c12:List FQ.C:=[p [c,g,i,d,b8,e,b,j,b5,bl,bd,bj,be,bk,o9,eg,f] [8,bA,cE,cL,1387180500,bx,80,1600,2774357800,bN,307580752,cK,bz,bi,cJ,11047161607,32810908624],p [c,g,i,d,x,N,b,cy,bl,bd,bj,be,bk,gb,dP,dQ,o] [2,b0,cg,d8,cZ,d5,20,U,ba,h9,ck,W,cH,fQ,iC,cC,bW],p [c,g,i,d,b8,x,N,b,bQ,j,b5,bl,bj,be,bk,oa,gc] [12,br,eP,eN,eE,eU,eu,bq,eo,bV,eS,bP,eB,bs,eW,ey,eD],p [c,g,i,d,b8,x,N,b,bQ,j,b5,bl,bj,be,bk,ob,i8] [24,dF,hE,hy,hi,gN,h7,240,h2,4800,hV,gX,hW,dA,gQ,ha,hn],p [c,h,g,i,b6,b8,x,N,b,j,b5,bd,bj,be,bk,i9,oc] [6,cc,bv,21520154846,15890066908,12969356292,6935378386,10124562094,60,cF,cG,23695103838,2692885259,bu,gW,15121468423,di],p [c,g,i,d,b8,x,N,b,bQ,j,b5,bl,bj,be,bk,od,dS] [12,br,eP,eN,eE,eU,eu,bq,eo,bV,eS,bP,eB,bs,eW,ey,eD],p [c,h,g,i,b6,b8,x,N,b,j,b5,bd,bj,be,bk,dT,og] [12,bP,br,eF,eR,e2,eC,eL,bq,bV,cj,eK,eJ,bs,eI,eY,di],p [c,g,i,d,x,N,b,bQ,j,b5,bl,bd,bj,be,bk,oh,oi] [9,hX,gM,h5,hj,hQ,90,gY,1800,dM,hG,hT,h6,hM,dM,hR,hq],p [c,h,g,i,b6,b8,x,N,b,j,b5,bd,bj,be,bk,f7,oj] [12,bP,br,eF,eR,e2,eC,eL,bq,bV,cj,eK,eJ,bs,eI,eY,di],p [c,g,i,d,x,N,b,bQ,j,b5,bl,bd,bj,be,bk,ol,om] [9,hX,gM,h5,hj,hQ,90,gY,1800,dM,hG,hT,h6,hM,dM,hR,hq],p [c,g,i,d,b8,x,N,b,bQ,j,b5,bl,bj,be,bk,oo,op] [12,br,eP,eN,eE,eU,eu,bq,eo,bV,eS,bP,eB,bs,eW,ey,eD],p [c,g,i,d,b8,x,N,b,bQ,j,b5,bl,bj,be,bk,os,ot] [24,dF,hE,hy,hi,gN,h7,240,h2,4800,hV,gX,hW,dA,gQ,ha,hn],p [c,h,g,i,b6,b8,x,N,b,j,b5,bd,bj,be,bk,ou,ov] [6,cc,bv,21520154846,15890066908,12969356292,6935378386,10124562094,60,cF,cG,23695103838,2692885259,bu,gW,15121468423,di],p [c,g,i,d,b8,x,N,b,bQ,j,b5,bl,bj,be,bk,ow,ox] [12,br,eP,eN,eE,eU,eu,bq,eo,bV,eS,bP,eB,bs,eW,ey,eD],p [c,h,g,i,b6,b8,x,N,b,j,b5,bd,bj,be,bk,oy,oz] [12,bP,br,eF,eR,e2,eC,eL,bq,bV,cj,eK,eJ,bs,eI,eY,di],p [c,g,i,d,x,N,b,bQ,j,b5,bl,bd,bj,be,bk,oA,oB] [9,hX,gM,h5,hj,hQ,90,gY,1800,dM,hG,hT,h6,hM,dM,hR,hq]]
@[reducible] def c13:List FQ.C:=[p [c,h,g,i,d,b6,b8,x,N,b,j,b5,bd,bj,be,bk,oD] [2,ba,b0,cg,d8,dz,dy,cZ,d5,20,U,dK,dE,ck,W,cH,fQ],p [c,g,i,d,b6,b8,x,N,b,j,b5,bl,b2,bj,be,bk,j6] [2,b0,cg,d8,dz,dy,cZ,d5,20,U,dK,ba,2541107473,ck,W,cH,h9],p [c,h,i,d,x,N,b,bQ,j,cn,b2,bd,dg,t,oE,oF,gd] [2,ba,cg,1233321104,fW,bw,20,5076416,U,2085844766,2808499963,5431725738,h8,b0,e5,W,e5],p [c,h,i,d,j1,x,N,b,j,cn,b2,bd,dg,oG,oH,oI,gd] [2,ba,cg,1238397520,5076416,fW,bw,20,U,cG,2350096964,5431725738,h8,e5,b0,W,e5],p [c,h,i,d,x,N,b,bQ,j,cn,b2,bd,dg,j7,oJ,j3,gd] [2,ba,cg,1233321104,fW,bw,20,5076416,U,2085844766,1482548517,5431725738,h8,b0,1687120831,W,e5],p [c,i,d,x,N,b,j,cn,g6,bl,b2,dg,j2,j7,j6,oM,gd] [3,1399522763,3100721363,959335086,ci,30,bo,627287735,2493864790,bZ,548282922,369062304,1250739707,bc,855141393,bb,965238084],p [c,h,i,b6,x,N,b,j,cU,co,cz,ia,oN,J,oO,t,oP] [14,918221640,5963809070,20803045660,24319438130,7350201094,140,2800,4855126150,1459919048,19175578614,e2,5851165660,-17060458994,4249176797,1432009068,1024145108],p [c,h,g,i,d,b6,x,N,b,cy,b2,bd,dU,l,j8,j9,o] [2,ba,b0,325559436,476643682,fZ,3666266412,189263116,20,U,3057377,dE,cH,cC,ck,W,bW],p [c,h,g,i,d,b6,x,N,b,dV,b2,bd,l,j8,j9,eh,dW] [2,ba,b0,cg,d8,fZ,cZ,d5,20,bW,3057377,dE,cC,ck,W,U,cH],p [c,h,i,d,b6,x,N,b,j,cU,co,cz,ia,J,oQ,t,ja] [2,ba,gI,gO,dz,hg,hU,20,U,dK,206700338,dE,dy,cC,ck,b0,W],p [c,h,g,d,x,N,b,cy,cn,b2,bd,gf,l,gg,gh,o,oS] [2,ba,b0,6204503622,fW,bw,20,U,898049358,1136213984,1648338628,bU,-1891693555,61510384,W,1182719792,e5],p [c,h,g,i,b6,x,N,b,cy,dU,l,b1,gg,gh,o,oT,dO] [12,bP,br,2906643980,7551764260,23904173200,182291332,bq,bV,gW,-13858515437,-14906739982,2877416411,bs,ew,1191609205,707778417],p [c,h,g,i,d,b6,x,N,b,cy,bd,dU,l,gg,gh,o,cx] [2,ba,b0,325559436,476643682,fZ,3666266412,189263116,20,U,dE,cH,cC,ck,W,bW,1197851],p [c,h,g,i,d,b6,x,N,b,dV,b2,bd,l,gg,gh,eh,dW] [2,ba,b0,cg,d8,fZ,cZ,d5,20,bW,1197851,dE,cC,ck,W,U,cH],p [c,h,i,d,e,b,cU,co,b9,bt,M,y,t,z,eh,f,ib] [12,bP,212360974,14414862090,cd,bq,9307019778,2764988,fL,6129424656,24918629812,-4738791576,br,bs,7718224617,44070879858,7718222217],p [c,h,d,e,b,cU,co,b9,J,cb,M,y,t,z,f,D,dZ] [3,bZ,e7,bh,30,b3,691247,2553926540,6621395445,gK,fV,ek,bc,bb,8142549234,bo,1339461013]]
@[reducible] def c14:List FQ.C:=[p [c,h,i,d,e,b,b9,J,M,y,t,z,f,D,o,ic,ie] [3,bZ,hh,hc,bh,30,dG,gL,gJ,ek,bc,bb,bG,bo,bM,bH,4160847053],p [c,h,i,d,bR,e,b,co,cz,J,y,t,z,f,D,o,gi] [1,bT,eA,e6,dG,bO,10,8197881689,hI,gD,en,bC,bE,bX,bS,b3,cS],p [c,h,e,b,b9,J,M,y,t,z,f,D,cV,q,o,jb,jc] [12,bP,cd,bq,dB,dI,hv,-10669262043,br,bs,cs,bV,bi,dx,cY,19770999878,dD],p [c,h,i,d,bR,e,b,J,M,y,t,z,f,D,o,gj,gk] [8,bN,cE,cL,bi,bx,80,cP,dk,cK,bA,bz,bJ,1600,dp,cJ,h3],p [c,h,i,d,e,b,b9,bt,M,y,t,z,f,D,o,gl,gm] [132,cv,d4,d7,cu,cq,d9,db,d3,em,cr,cw,ct,26400,fx,de,f2],p [c,h,e,b,b9,J,M,y,t,z,f,D,cV,q,o,ig,ih] [12,bP,cd,bq,dB,dI,hv,-10669262043,br,bs,cs,bV,bi,dx,cY,19770999878,dD],p [c,h,i,d,bR,e,b,J,M,y,t,z,f,D,o,f8,f9] [8,bN,cE,cL,bi,bx,80,cP,dk,cK,bA,bz,bJ,1600,dp,cJ,h3],p [c,h,i,d,e,b,b9,bt,M,y,t,z,f,D,o,fa,fb] [132,cv,d4,d7,cu,cq,d9,db,d3,em,cr,cw,ct,26400,fx,de,f2],p [c,h,d,e,b,b9,J,M,y,t,z,f,D,q,o,fc,fd] [2,ba,bD,bp,20,bw,cm,cR,dw,b0,W,bB,U,bU,cG,hP,b4],p [c,h,i,d,bR,e,b,cz,J,y,t,z,f,D,o,fe,ff] [1,bT,eA,e6,dG,bO,10,hI,gD,en,bC,bE,bX,bS,b3,8197881689,cS],p [c,h,i,d,e,b,b9,J,M,y,t,z,f,D,o,fg,fh] [3,bZ,hh,hc,bh,30,dG,gL,gJ,ek,bc,bb,bG,bo,bM,bH,4160847053],p [c,h,i,d,e,b,b9,bt,M,y,t,z,f,D,o,fi,fj] [132,cv,d4,d7,cu,cq,d9,db,d3,em,cr,cw,ct,26400,fx,de,f2],p [c,h,d,e,b,b9,J,M,y,t,z,f,D,cV,q,o,fk] [10,655872600,19768234890,5315306180,100,8513089800,22070399154,20763681518,-3948301733,1022863620,731532220,44481583030,2000,3466105258,5927917088,10403841750,2764988],p [c,h,d,e,b,b9,J,M,y,t,z,f,D,q,o,gn,go] [1,bT,d2,bO,10,dq,ci,1729757626,en,bC,bE,bX,bS,eV,b3,347025274,b4],p [c,h,d,e,b,b9,J,M,y,t,z,f,D,q,o,ii,fl] [1,bT,d2,bO,10,dq,ci,1729757626,en,bC,bE,bX,bS,eV,b3,347025274,b4],p [c,h,i,d,e,b,dV,b2,r,l,b1,ee,t,dN,f,D,dW] [6,cc,1638536651,8739787209,bI,60,e8,1382494,cS,15323561640,e3,fq,bv,bu,ch,cF,bH]]
@[reducible] def c15:List FQ.C:=[p [c,h,i,b6,bR,e,b,cU,co,J,cb,M,y,t,z,D,oY] [3,bZ,26225426049,42064914414,e7,bh,30,b3,691247,d0,13592251287,fV,ek,bc,bb,bo,f1],p [c,h,d,b6,e,b,j,b2,l,cb,b1,ee,t,dN,I,ei,dZ] [6,cc,17915110394,10388618902,bI,60,bH,1382494,dl,f3,e3,fq,bv,bu,bM,dl,10813859836],p [c,h,d,bR,e,b,j,co,J,M,y,t,z,I,oZ,f,q] [6,cc,2591548754,f3,bI,60,bH,1382494,dl,e3,fq,bv,bu,bM,ev,14392472908,16806178714],p [c,h,i,d,e,b,cy,b2,l,cb,b1,ee,t,dN,dP,dQ,o] [3,bZ,hs,f1,bh,30,bo,691247,d0,cS,fV,ek,bc,bb,gA,d0,bH],p [c,h,i,d,bR,e,b,j,co,cz,J,y,t,z,I,f,gi] [2,ba,cg,9061500858,f0,bp,20,b4,16395763378,12242197578,iB,dw,b0,W,b3,bB,ev],p [c,h,i,d,e,b,j,b9,J,M,y,t,z,I,f,ic,ie] [6,cc,hH,5618633484,bI,60,bH,f0,21565869090,20782391506,fq,bv,bu,bM,ch,dJ,8321694106],p [c,h,i,d,bR,e,b,j,J,M,y,t,z,I,f,gj,gk] [8,bN,cE,cL,bi,bx,80,bi,cP,dk,cK,bA,bz,cj,bJ,cJ,h3],p [c,h,i,d,e,b,j,b9,bt,M,y,t,z,I,f,gl,gm] [132,cv,d4,d7,cu,cq,fY,d9,db,d3,em,cr,cw,fX,ct,de,f2],p [c,h,i,d,bR,e,b,j,J,M,y,t,z,I,f,f8,f9] [8,bN,cE,cL,bi,bx,80,bi,cP,dk,cK,bA,bz,cj,bJ,cJ,h3],p [c,h,i,d,e,b,j,b9,bt,M,y,t,z,I,f,fa,fb] [132,cv,d4,d7,cu,cq,fY,d9,db,d3,em,cr,cw,fX,ct,de,f2],p [c,h,d,e,b,j,b9,J,M,y,t,z,I,f,q,fc,fd] [2,ba,bD,bp,20,b4,bw,cm,cR,dw,b0,W,b3,bB,bU,hP,b4],p [c,h,i,d,bR,e,b,j,cz,J,y,t,z,I,f,fe,ff] [2,ba,cg,9061500858,f0,bp,20,b4,12242197578,iB,dw,b0,W,b3,bB,16395763378,ev],p [c,h,i,d,e,b,j,b9,J,M,y,t,z,I,f,fg,fh] [6,cc,hH,5618633484,bI,60,bH,f0,21565869090,20782391506,fq,bv,bu,bM,ch,dJ,8321694106],p [c,h,i,d,e,b,j,b9,bt,M,y,t,z,I,f,fi,fj] [132,cv,d4,d7,cu,cq,fY,d9,db,d3,em,cr,cw,fX,ct,de,f2],p [c,h,d,e,b,j,b9,J,M,y,t,z,I,f,cV,q,fk] [10,655872600,19768234890,5315306180,100,5201922875,8513089800,22070399154,20763681518,-3948301733,1022863620,731532220,5201920875,44481583030,3466105258,5927917088,2764988],p [c,h,d,e,b,j,b9,J,M,y,t,z,I,f,q,gn,go] [2,ba,bD,bp,20,b4,bw,dn,cR,dw,b0,W,b3,bB,bU,hP,bW]]
@[reducible] def c16:List FQ.C:=[p [c,h,d,e,b,j,b9,J,M,y,t,z,I,f,q,ii,fl] [2,ba,bD,bp,20,b4,bw,dn,cR,dw,b0,W,b3,bB,bU,hP,bW],p [c,h,d,e,b,j,b2,gf,r,l,b1,ee,t,dN,I,ij,ik] [12,bP,23684513763,cd,bq,dJ,2764988,43895886989,18538784360,43131738180,24918629812,-4738791576,br,bs,e8,ew,9482012647],p [c,h,g,d,e,b,b5,b2,r,l,bt,b1,bf,b7,eh,f,ib] [6,cc,bv,7101250558,bI,60,4759690376,1382782,1232628502,-1061804870,3277073302,e3,cI,bu,4018383039,21929259442,4018381839],p [c,h,g,d,e,b,b5,b2,r,l,cb,b1,bf,b7,f,D,dZ] [3,bZ,bc,e7,bh,30,b3,691391,2553926540,6621395445,gK,fV,dh,bb,8142549234,bo,1339461013],p [c,h,g,i,d,b8,e,b,b2,bd,l,bf,b7,f,D,o,gi] [1,bT,bC,eA,e6,dG,bO,10,8197881737,hI,gD,cM,bE,bX,bS,b3,cS],p [c,h,g,i,d,e,b,r,l,b1,bf,b7,f,D,o,ic,dO] [3,bZ,bc,hh,hc,bh,30,dG,gL,gJ,dh,bb,bG,bo,bM,bH,4160846909],p [c,h,g,i,d,e,b,r,l,b1,bf,b7,f,D,o,jd,ef] [8,bN,bA,es,eG,bx,80,eZ,eH,13838061008,eM,bz,bJ,1600,dp,bi,4506489449],p [c,h,g,i,d,b8,e,b,bd,l,bf,b7,f,D,o,gp,je] [1,bT,bC,eA,e6,dG,bO,10,hI,gD,cM,bE,bX,bS,b3,8197881737,cS],p [c,h,g,i,d,e,b,r,l,b1,bf,b7,f,D,o,jf,i6] [3,bZ,bc,hh,hc,bh,30,dG,gL,gJ,dh,bb,bG,bo,bM,bH,4160846909],p [c,h,g,i,d,e,b,r,l,b1,bf,b7,f,D,o,il,jg] [2,ba,b0,398606064,bD,bp,20,bw,cm,cR,690648504,W,bB,U,cG,396600368,643784207],p [c,h,g,e,b,r,l,b1,bf,b7,f,D,bF,q,o,f6,q1] [12,bP,br,cd,bq,dB,dI,hv,cX,bs,cs,bV,bi,dx,cY,25701470921,dD],p [c,h,g,i,d,b8,e,b,l,b1,ej,b7,f,D,o,jh,i7] [8,bN,bA,cE,cL,bi,bx,80,cP,dk,cK,bz,bJ,1600,dp,cJ,fJ],p [c,h,g,i,d,e,b,r,bt,b1,bf,b7,f,D,o,ji,eg] [132,cv,cr,d4,d7,cu,cq,d9,db,d3,hf,cw,ct,26400,fx,de,gH],p [c,h,g,d,e,b,r,l,b1,bf,b7,f,D,q,o,jj,jk] [2,ba,b0,bD,bp,20,bw,cm,cR,ca,W,bB,U,bU,cG,e9,b4],p [c,h,g,e,b,r,l,b1,bf,b7,f,D,bF,q,o,gq,q2] [12,bP,br,cd,bq,dB,dI,hv,cX,bs,cs,bV,bi,dx,cY,25701470921,dD],p [c,h,g,i,d,b8,e,b,l,b1,ej,b7,f,D,o,jl,i8] [8,bN,bA,cE,cL,bi,bx,80,cP,dk,cK,bz,bJ,1600,dp,cJ,fJ]]
@[reducible] def c17:List FQ.C:=[p [c,h,g,i,d,e,b,r,bt,b1,bf,b7,f,D,o,jm,dS] [132,cv,cr,d4,d7,cu,cq,d9,db,d3,hf,cw,ct,26400,fx,de,gH],p [c,h,g,d,e,b,r,l,b1,bf,b7,f,D,q,o,dT,jn] [2,ba,b0,bD,bp,20,bw,cm,cR,ca,W,bB,U,bU,cG,e9,b4],p [c,h,g,d,e,b,r,l,b1,bf,b7,f,D,bF,q,o,jo] [2,ba,b0,bD,bp,20,bw,4414494627,4153565896,ca,W,bB,U,e9,bU,cG,691391],p [c,h,g,d,e,b,r,l,b1,bf,b7,f,D,q,o,dR,fl] [1,bT,bC,d2,bO,10,dq,ci,1729757626,cM,bE,bX,bS,eV,b3,347025322,b4],p [c,h,g,i,d,e,b,dV,b2,r,l,b1,bf,b7,f,D,dW] [6,cc,bv,1638536651,8739787209,bI,60,e8,1382782,cS,15323561640,e3,cI,bu,ch,cF,bH],p [c,h,g,i,b6,b8,e,b,b5,b2,l,cb,b1,bf,b7,D,jp] [3,bZ,bc,26225426049,42064914414,e7,bh,30,b3,691391,d0,13592251287,fV,dh,bb,bo,f1],p [c,h,g,d,b6,e,b,j,b2,l,cb,b1,bf,b7,I,ei,dZ] [6,cc,bv,17915110394,10388618902,bI,60,bH,1382782,dl,f3,e3,cI,bu,bM,dl,10813859836],p [c,h,g,d,b8,e,b,j,b2,l,b1,bf,b7,I,fm,f,q] [6,cc,bv,2591548754,f3,bI,60,bH,1382782,dl,e3,cI,bu,bM,ev,14392472908,16806178714],p [c,g,i,d,e,b,cy,bl,b2,l,cb,b1,bf,b7,dP,dQ,o] [3,bc,hs,f1,bh,30,bo,bZ,691391,d0,cS,eX,dh,bb,gA,d0,bH],p [c,h,g,i,d,b8,e,b,j,l,b1,ej,b7,I,f,jq,dO] [8,bN,bA,cE,cL,bi,bx,80,bi,cP,dk,cK,bz,cj,bJ,cJ,fJ],p [c,h,g,i,d,e,b,j,r,l,b1,bf,b7,I,f,jd,ef] [8,bN,bA,es,eG,bx,80,bi,eZ,eH,13838061008,eM,bz,cj,bJ,bi,4506489449],p [c,h,g,i,d,b8,e,b,j,bd,l,bf,b7,I,f,gp,je] [2,ba,b0,cg,9061500858,f0,bp,20,b4,12242197578,iB,ca,W,b3,bB,16395763474,ev],p [c,h,g,i,d,e,b,j,r,l,b1,bf,b7,I,f,jf,i6] [6,cc,bv,hH,5618633484,bI,60,bH,f0,21565869090,20782391506,cI,bu,bM,ch,dJ,8321693818],p [c,h,g,i,d,e,b,j,r,l,b1,bf,b7,I,f,il,jg] [2,ba,b0,398606064,bD,bp,20,b4,bw,cm,cR,690648504,W,b3,bB,396600368,643784207],p [c,h,g,i,d,b8,e,b,j,l,b1,ej,b7,I,f,jh,i7] [8,bN,bA,cE,cL,bi,bx,80,bi,cP,dk,cK,bz,cj,bJ,cJ,fJ],p [c,h,g,i,d,e,b,j,r,bt,b1,bf,b7,I,f,ji,eg] [132,cv,cr,d4,d7,cu,cq,fY,d9,db,d3,hf,cw,fX,ct,de,gH]]
@[reducible] def c18:List FQ.C:=[p [c,h,g,d,e,b,j,r,l,b1,bf,b7,I,f,q,jj,jk] [2,ba,b0,bD,bp,20,b4,bw,cm,cR,ca,W,b3,bB,bU,e9,b4],p [c,h,g,i,d,b8,e,b,j,l,b1,ej,b7,I,f,jl,i8] [8,bN,bA,cE,cL,bi,bx,80,bi,cP,dk,cK,bz,cj,bJ,cJ,fJ],p [c,h,g,i,d,e,b,j,r,bt,b1,bf,b7,I,f,jm,dS] [132,cv,cr,d4,d7,cu,cq,fY,d9,db,d3,hf,cw,fX,ct,de,gH],p [c,h,g,d,e,b,j,r,l,b1,bf,b7,I,f,q,dT,jn] [2,ba,b0,bD,bp,20,b4,bw,cm,cR,ca,W,b3,bB,bU,e9,b4],p [c,h,g,d,e,b,j,r,l,b1,bf,b7,I,f,bF,q,jo] [2,ba,b0,bD,bp,20,b4,bw,4414494627,4153565896,ca,W,b3,bB,e9,bU,691391],p [c,h,g,d,e,b,j,r,l,b1,bf,b7,I,f,q,dR,fl] [2,ba,b0,bD,bp,20,b4,bw,dn,cR,ca,W,b3,bB,bU,e9,bW],p [c,h,g,d,e,b,j,b2,gf,r,l,b1,bf,b7,I,ij,ik] [12,bP,br,23684513763,cd,bq,dJ,2765564,43895886989,18538784360,43131738180,24918629812,eT,bs,e8,ew,9482012647],p [c,h,g,i,d,e,b,j,cn,b5,b2,r,l,cb,b1,be,q4] [15,983808900,1534295430,10768579682,28521706077,7972959270,bg,3000,12213823851,1130646258,1537753105,8698358083,24964427991,13344476109,31148287265,1097298330,5923489470],p [c,g,i,d,b6,x,N,b,j,b5,b2,dU,l,B,A,w,q6] [2,b0,gI,gO,dz,hg,hU,20,U,dK,470247229,dy,cC,gC,cB,W,ck],p [c,i,d,b6,x,N,b,j,cU,co,ia,J,q7,A,ja,q8,t] [2,gI,gO,dz,hg,hU,20,U,dK,234970858,dy,cC,gC,cB,W,ck,b0],p [c,g,d,e,b,b5,b2,r,l,bt,B,A,w,V,eh,f,ib] [6,bv,7101250558,bI,60,4759690376,ez,1232628502,-1061804870,3277073302,et,cD,bu,cI,4018383039,21929259442,4018381839],p [c,g,i,b6,e,b,bQ,b5,b2,r,cb,B,A,w,V,D,q9] [1,bC,638854688,7744372946,bO,10,e7,d2,7289801592,658941163,ci,-1633827671,fu,bE,cM,bS,5467189343],p [c,g,i,d,e,b,r,l,B,A,w,V,f,D,jr,dO,o] [1,bC,446486871,d2,bO,10,dq,ci,2704554941,fu,bE,cM,bX,bS,b4,1386963632,b3],p [c,g,i,d,e,b,dV,b2,r,bt,B,A,w,V,f,D,dW] [6,bv,106180487,7207431045,bI,60,e8,ez,fB,3064712328,et,cD,bu,cI,ch,cF,4653509889],p [c,g,d,e,b,b5,r,l,cb,B,A,w,V,f,D,cx,dZ] [3,bc,e7,bh,30,b3,2553926540,6621395445,gK,eX,bY,bb,dh,8142549234,bo,647404,1339461013],p [c,g,e,b,r,l,B,A,w,V,f,D,cx,bF,q,o,qa] [12,br,cd,bq,dB,dI,ht,e0,bs,cX,cs,bV,hm,bi,dx,cY,dD]]
@[reducible] def c19:List FQ.C:=[p [c,g,d,e,b,r,l,B,A,w,f,D,bF,q,o,im,ef] [3,bc,cX,bh,30,hZ,gZ,hd,bY,bb,bG,bo,b4,dC,bM,eT,hN],p [c,g,d,e,b,r,l,B,A,w,V,f,D,q,o,dR,js] [2,b0,bD,bp,20,bw,cm,dm,cB,W,ca,bB,U,bU,cG,dj,b4],p [c,g,d,e,b,r,l,B,A,w,V,f,D,q,o,gp,jt] [2,b0,bD,bp,20,bw,cm,dm,cB,W,ca,bB,U,bU,cG,dj,b4],p [c,g,e,b,r,l,B,A,w,V,f,D,bF,q,o,i5,qc] [12,br,cd,bq,dB,dI,ht,e0,bs,cX,cs,bV,bi,dx,cY,hm,dD],p [c,g,d,e,b,r,l,B,A,w,f,D,bF,q,o,io,g9] [3,bc,cX,bh,30,hZ,gZ,hd,bY,bb,bG,bo,b4,dC,bM,eT,hN],p [c,g,i,d,e,b,r,l,B,A,w,V,f,D,o,ip,ga] [8,bA,es,eG,bx,80,eZ,eH,gU,gF,bz,eM,bJ,1600,dp,bi,hF],p [c,g,d,e,b,r,l,B,A,w,V,f,D,q,o,f6,iq] [2,b0,bD,bp,20,bw,cm,dm,cB,W,ca,bB,U,bU,cG,dj,b4],p [c,g,e,b,r,l,B,A,w,V,f,D,bF,q,o,gb,ju] [12,br,cd,bq,dB,dI,ht,e0,bs,cX,cs,bV,bi,dx,cY,hm,dD],p [c,g,d,e,b,r,l,B,A,w,f,D,bF,q,o,ir,eg] [3,bc,cX,bh,30,hZ,gZ,hd,bY,bb,bG,bo,b4,dC,bM,eT,hN],p [c,g,i,d,e,b,r,l,B,A,w,V,f,D,o,it,gc] [8,bA,es,eG,bx,80,eZ,eH,gU,gF,bz,eM,bJ,1600,dp,bi,hF],p [c,g,e,b,r,l,B,A,w,V,f,D,bF,q,o,i9,jv] [12,br,cd,bq,dB,dI,ht,e0,bs,cX,cs,bV,bi,dx,cY,hm,dD],p [c,g,d,e,b,r,l,B,A,w,f,D,bF,q,o,gr,dS] [3,bc,cX,bh,30,hZ,gZ,hd,bY,bb,bG,bo,b4,dC,bM,eT,hN],p [c,g,d,e,b,r,l,B,A,w,V,f,D,bF,q,o,gs] [3,bc,5930470467,bh,30,ci,6621396245,eX,bY,bb,dh,bG,bo,b4,1781693112,bM,647404],p [c,g,d,e,b,r,l,B,A,w,V,f,D,q,o,f7,gu] [1,bC,d2,bO,10,dq,ci,1664170366,fu,bE,cM,bX,bS,eV,b3,693805518,b4],p [c,g,d,e,b,r,l,B,A,w,V,f,D,q,o,dT,gv] [1,bC,d2,bO,10,dq,ci,1664170366,fu,bE,cM,bX,bS,eV,b3,693805518,b4],p [c,g,d,e,b,r,l,B,A,w,V,f,D,q,o,gq,iu] [1,bC,d2,bO,10,dq,ci,1664170366,fu,bE,cM,bX,bS,eV,b3,693805518,b4]]
@[reducible] def c20:List FQ.C:=[p [c,g,i,d,e,b,dV,r,l,B,A,w,V,f,D,cx,dW] [6,bv,1638536651,8739787209,bI,60,e8,cS,15323561640,et,cD,bu,cI,ch,cF,ez,bH],p [c,g,i,b8,e,b,b5,r,l,B,A,w,V,f,D,cx,jp] [3,bc,8102424333,e7,bh,30,b3,e6,10575043223,eX,bY,bb,dh,12304090734,bo,647404,2913262403],p [c,g,i,b6,b8,e,b,j,r,cb,B,A,w,V,I,qe,qf] [50,5114318100,72049267534,638256873874,98841174450,26576530900,500,26009614375,3790441398,215166197256,220824700352,-3279363000,3657661100,41612427464,26009604375,185889616894,87469850256],p [c,g,d,b6,e,b,j,l,cb,B,A,w,V,I,ei,cx,dZ] [6,bv,17915110394,10388618902,bI,60,bH,dl,f3,et,cD,bu,cI,bM,dl,ez,10813859836],p [c,g,d,b8,e,b,j,l,B,A,w,V,I,fm,f,cx,q] [6,bv,2591548754,f3,bI,60,bH,dl,et,cD,bu,cI,bM,ev,14392472908,ez,16806178714],p [c,g,d,e,b,j,l,B,A,w,V,I,ei,fm,f,qg,qh] [66,6750899892,188816104298,35081020788,660,34332690975,47196841068,81742047816,-4328759160,4828112652,16792666680,34332677775,29172877012,55106712008,238471735990,37082747952,78779475066],p [c,g,d,e,b,j,l,B,A,w,V,I,ei,fm,f,il,qi] [66,6750899892,188816104298,35081020788,660,34332690975,47196841068,81742047816,-4328759160,4828112652,16792666680,34332677775,29172877012,55106712008,238471735990,37082747952,78779475066],p [c,g,d,e,b,j,b2,l,B,A,w,V,I,ei,fm,f,qj] [6,bv,26154857470,bI,60,bH,9270686988,7661780820,7431095256,cD,bu,cI,bM,7146958268,514822552,26174127266,13904088270],p [c,g,i,d,e,b,cy,b2,l,cb,B,A,w,V,dP,dQ,o] [3,bc,hs,f1,bh,30,bo,647404,d0,cS,eX,bY,bb,dh,gA,d0,bH],p [c,g,i,d,e,b,j,r,l,B,A,w,V,I,f,jr,dO] [2,b0,892973742,bD,bp,20,b4,bw,dn,5409109882,cB,W,ca,b3,bB,bW,2773927264],p [c,g,d,e,b,j,r,l,B,A,w,I,f,bF,q,im,ef] [6,bv,h4,bI,60,bH,h1,hr,hD,cD,bu,bM,ch,bW,hu,hY,gV],p [c,g,d,e,b,j,r,l,B,A,w,V,I,f,q,dR,js] [2,b0,bD,bp,20,b4,bw,cm,dm,cB,W,ca,b3,bB,bU,dj,b4],p [c,g,d,e,b,j,r,l,B,A,w,V,I,f,q,gp,jt] [2,b0,bD,bp,20,b4,bw,cm,dm,cB,W,ca,b3,bB,bU,dj,b4],p [c,g,d,e,b,j,r,l,B,A,w,I,f,bF,q,io,g9] [6,bv,h4,bI,60,bH,h1,hr,hD,cD,bu,bM,ch,bW,hu,hY,gV],p [c,g,i,d,e,b,j,r,l,B,A,w,V,I,f,ip,ga] [8,bA,es,eG,bx,80,bi,eZ,eH,gU,gF,bz,eM,cj,bJ,bi,hF],p [c,g,d,e,b,j,r,l,B,A,w,V,I,f,q,f6,iq] [2,b0,bD,bp,20,b4,bw,cm,dm,cB,W,ca,b3,bB,bU,dj,b4]]
@[reducible] def c21:List FQ.C:=[p [c,g,d,e,b,j,r,l,B,A,w,I,f,bF,q,ir,eg] [6,bv,h4,bI,60,bH,h1,hr,hD,cD,bu,bM,ch,bW,hu,hY,gV],p [c,g,i,d,e,b,j,r,l,B,A,w,V,I,f,it,gc] [8,bA,es,eG,bx,80,bi,eZ,eH,gU,gF,bz,eM,cj,bJ,bi,hF],p [c,g,d,e,b,j,r,l,B,A,w,I,f,bF,q,gr,dS] [6,bv,h4,bI,60,bH,h1,hr,hD,cD,bu,bM,ch,bW,hu,hY,gV],p [c,g,d,e,b,j,r,l,B,A,w,V,I,f,bF,q,gs] [6,bv,11860940934,bI,60,bH,dn,13242792490,et,cD,bu,cI,bM,ch,bW,3563386224,ez],p [c,g,d,e,b,j,r,l,B,A,w,V,I,f,q,f7,gu] [2,b0,bD,bp,20,b4,bw,dn,dm,cB,W,ca,b3,bB,bU,dj,bW],p [c,g,d,e,b,j,r,l,B,A,w,V,I,f,q,dT,gv] [2,b0,bD,bp,20,b4,bw,dn,dm,cB,W,ca,b3,bB,bU,dj,bW],p [c,g,d,e,b,j,r,l,B,A,w,V,I,f,q,gq,iu] [2,b0,bD,bp,20,b4,bw,dn,dm,cB,W,ca,b3,bB,bU,dj,bW],p [c,g,d,e,b,j,b2,gf,r,l,B,A,w,V,I,ij,ik] [12,br,23684513763,cd,bq,dJ,2589616,43895886989,18538784360,43131738180,24131582692,e0,bs,eT,e8,ew,9482012647],p [c,g,i,d,b6,x,N,b,j,b5,bl,b2,dU,l,fo,w,ql] [2,b0,gI,gO,dz,hg,hU,20,U,dK,ba,236168709,dy,cC,gC,W,ck],p [c,i,d,x,b,cy,bl,b2,r,dU,l,fo,w,iv,t,f,o] [6,hH,2565509742,9295431192,60,cF,cc,2677014,946315580,dJ,-3403360710,-4580361854,bu,751757937,bv,1719720018,dJ],p [c,i,d,b6,x,N,b,dV,bl,b2,l,fo,w,iv,t,eh,dW] [2,cg,d8,fZ,cZ,d5,20,bW,ba,892338,cC,gC,W,ck,b0,U,cH],p [c,i,d,e,b,cy,bl,b2,l,cb,fo,w,iv,t,dP,dQ,o] [3,hs,f1,bh,30,bo,bZ,1338507,d0,cS,eX,bb,ek,bc,gA,d0,bH],p [c,g,i,d,e,b,j,cn,b5,bl,b2,r,l,cb,fo,w,qm] [15,1534295430,10768579682,28521706077,7972959270,bg,3000,12213823851,1130646258,983808900,4395886575,8698358083,24964427991,13344476109,30164478365,1097298330,5923489470],p [c,g,i,d,x,N,b,j,b5,b2,r,dU,l,cb,qn,qo,w] [4,fO,2394001506,5042031838,2835174757,1357091539,40,800,fy,235645728,995079053,1802102845,-204044586,942169194,118308420,eO,eQ]]
@[reducible] def c22:List FQ.C:=[p [c,h,i,d,b6,bR,x,N,b,j,cU,co,cz,dg,t,qp,qq,gw] [4,eO,hB,hC,hl,hk,hb,hz,40,800,fy,2211951527,4810032100,ho,fO,er,eQ,er],p [c,h,i,d,b6,bR,x,N,b,j,cU,co,cz,dg,qr,qs,qt,gw] [4,eO,hB,hC,hl,hk,hb,hz,40,800,fy,3943516506,4810032100,ho,er,fO,eQ,er],p [c,h,i,d,b6,bR,x,N,b,j,cU,co,cz,dg,jw,qu,qv,gw] [4,eO,hB,hC,hl,hk,hb,hz,40,800,fy,4856790589,4810032100,ho,fO,725870685,eQ,er],p [c,i,d,b6,bR,x,N,b,j,cU,qw,co,dg,t,jw,qx,qy,gw] [4,hB,hC,hl,hk,hb,hz,40,800,fy,eO,8747397107,ho,151967979,257177469,5072381140,eQ,er],p [c,h,e,b,b9,J,M,y,t,z,f,bm,cV,q,o,cl,jb,jc] [12,bP,cd,bq,fD,fS,40733246924,ix,br,bs,cs,bo,da,fA,e4,bo,19771000378,fH],p [c,h,i,d,bR,e,b,J,M,y,t,z,f,bm,o,cl,gj,gk] [8,bN,fv,fM,da,bx,80,fs,fG,fK,bA,bz,bJ,U,dd,U,fI,fE],p [c,h,i,d,e,b,J,bt,M,y,t,z,f,bm,o,cl,gl,gm] [8,bN,fz,fC,bx,80,ft,fN,fw,fp,bA,bz,bJ,U,dd,U,fU,fT],p [c,h,e,b,b9,J,M,y,t,z,f,bm,cV,q,o,cl,ig,ih] [12,bP,cd,bq,fD,fS,40733246924,ix,br,bs,cs,bo,da,fA,e4,bo,19771000378,fH],p [c,h,i,d,bR,e,b,J,M,y,t,z,f,bm,o,cl,f8,f9] [8,bN,fv,fM,da,bx,80,fs,fG,fK,bA,bz,bJ,U,dd,U,fI,fE],p [c,h,i,d,e,b,J,bt,M,y,t,z,f,bm,o,cl,fa,fb] [8,bN,fz,fC,bx,80,ft,fN,fw,fp,bA,bz,bJ,U,dd,U,fU,fT],p [c,h,d,e,b,b9,J,M,y,t,z,f,bm,q,o,cl,fc,fd] [6,cc,gP,bI,60,hA,gR,10378562756,iz,bv,bu,ch,300,hp,hL,300,2082152644,bn],p [c,h,i,d,bR,e,b,cz,J,y,t,z,f,bm,o,cl,fe,ff] [1,bT,gT,hw,dH,bO,10,hJ,gE,fr,bC,bE,bX,50,cQ,50,hS,hK],p [c,h,i,d,e,b,b9,J,M,y,t,z,f,bm,o,cl,fg,fh] [3,bZ,299073038,2809317192,bh,30,dH,10782942045,10391201753,el,bc,bb,bG,bg,bn,bg,bn,4160844053],p [c,h,i,d,e,b,b9,bt,M,y,t,z,f,bm,o,cl,fi,fj] [132,cv,iG,iH,cu,cq,31023390260,fP,iF,iA,cr,cw,ct,6600,iE,6600,93070203780,77528044282],p [c,h,d,e,b,b9,J,M,y,t,z,f,bm,cV,q,o,cl,fk] [30,1967617800,59304694170,15945918540,300,25539296900,66211288462,62291116554,iy,3068590860,2194596660,iD,1500,10398302774,17783723264,31211522250,1500,8306964],p [c,h,d,e,b,b9,J,M,y,t,z,f,bm,q,o,cl,gn,go] [3,bZ,dc,bh,30,d6,dL,5189281378,el,bc,bb,bG,bg,d1,bn,bg,1041076322,bn]]
@[reducible] def c23:List FQ.C:=[p [c,h,d,e,b,b9,J,M,y,t,z,f,bm,q,o,cl,ii,fl] [3,bZ,dc,bh,30,d6,dL,5189281378,el,bc,bb,bG,bg,d1,bn,bg,1041076322,bn],p [c,h,d,e,b,J,bt,M,y,t,z,f,bm,q,o,cl,jx,i4] [1,bT,1976823139,bO,10,250,510785938,1559498480,fr,bC,bE,bX,50,1274946288,cQ,50,517287420,1551170013],p [c,h,i,d,bR,e,b,J,M,y,t,z,f,bm,o,cO,gj,gk] [8,bN,fv,fM,da,bx,80,fs,fG,fK,bA,bz,bJ,U,dd,U,fI,fE],p [c,h,i,d,e,b,J,bt,M,y,t,z,f,bm,o,cO,gl,gm] [8,bN,fz,fC,bx,80,ft,fN,fw,fp,bA,bz,bJ,U,dd,U,fU,fT],p [c,h,e,b,b9,J,M,y,t,z,f,bm,cV,q,o,cO,ig,ih] [12,bP,cd,bq,fD,fS,40733246924,ix,br,bs,cs,bo,da,fA,e4,bo,19771000378,fH],p [c,h,i,d,bR,e,b,J,M,y,t,z,f,bm,o,cO,f8,f9] [8,bN,fv,fM,da,bx,80,fs,fG,fK,bA,bz,bJ,U,dd,U,fI,fE],p [c,h,i,d,e,b,J,bt,M,y,t,z,f,bm,o,cO,fa,fb] [8,bN,fz,fC,bx,80,ft,fN,fw,fp,bA,bz,bJ,U,dd,U,fU,fT],p [c,h,d,e,b,b9,J,M,y,t,z,f,bm,q,o,cO,fc,fd] [6,cc,gP,bI,60,hA,gR,10378562756,iz,bv,bu,ch,300,hp,hL,300,2082152644,bn],p [c,h,i,d,bR,e,b,cz,J,y,t,z,f,bm,o,cO,fe,ff] [1,bT,gT,hw,dH,bO,10,hJ,gE,fr,bC,bE,bX,50,cQ,50,hS,hK],p [c,h,i,d,e,b,b9,J,M,y,t,z,f,bm,o,cO,fg,fh] [3,bZ,299073038,2809317192,bh,30,dH,10782942045,10391201753,el,bc,bb,bG,bg,bn,bg,bn,4160844053],p [c,h,i,d,e,b,b9,bt,M,y,t,z,f,bm,o,cO,fi,fj] [132,cv,iG,iH,cu,cq,31023390260,fP,iF,iA,cr,cw,ct,6600,iE,6600,93070203780,77528044282],p [c,h,d,e,b,b9,J,M,y,t,z,f,bm,cV,q,o,cO,fk] [30,1967617800,59304694170,15945918540,300,25539296900,66211288462,62291116554,iy,3068590860,2194596660,iD,1500,10398302774,17783723264,31211522250,1500,8306964],p [c,h,d,e,b,b9,J,M,y,t,z,f,bm,q,o,cO,gn,go] [3,bZ,dc,bh,30,d6,dL,5189281378,el,bc,bb,bG,bg,d1,bn,bg,1041076322,bn],p [c,h,i,d,bR,e,b,J,M,y,t,z,f,bm,o,dY,f8,f9] [8,bN,fv,fM,da,bx,80,fs,fG,fK,bA,bz,bJ,U,dd,U,fI,fE],p [c,h,i,d,e,b,J,bt,M,y,t,z,f,bm,o,dY,fa,fb] [8,bN,fz,fC,bx,80,ft,fN,fw,fp,bA,bz,bJ,U,dd,U,fU,fT],p [c,h,d,e,b,b9,J,M,y,t,z,f,bm,q,o,dY,fc,fd] [6,cc,gP,bI,60,hA,gR,10378562756,iz,bv,bu,ch,300,hp,hL,300,2082152644,bn]]
@[reducible] def c24:List FQ.C:=[p [c,h,i,d,bR,e,b,cz,J,y,t,z,f,bm,o,dY,fe,ff] [1,bT,gT,hw,dH,bO,10,hJ,gE,fr,bC,bE,bX,50,cQ,50,hS,hK],p [c,h,i,d,e,b,b9,J,M,y,t,z,f,bm,o,dY,fg,fh] [3,bZ,299073038,2809317192,bh,30,dH,10782942045,10391201753,el,bc,bb,bG,bg,bn,bg,bn,4160844053],p [c,h,i,d,e,b,b9,bt,M,y,t,z,f,bm,o,dY,fi,fj] [132,cv,iG,iH,cu,cq,31023390260,fP,iF,iA,cr,cw,ct,6600,iE,6600,93070203780,77528044282],p [c,h,d,e,b,b9,J,M,y,t,z,f,bm,cV,q,o,dY,fk] [30,1967617800,59304694170,15945918540,300,25539296900,66211288462,62291116554,iy,3068590860,2194596660,iD,1500,10398302774,17783723264,31211522250,1500,8306964],p [c,h,i,d,e,b,j,J,M,y,t,z,I,jy,f,jz,qz,ie] [16,1049396160,37410886816,71659699204,8504489888,160,8323076600,cP,8757311256,7018472717,1636581792,1170451552,dp,416153830,79493609448,832307660,69993599140,55549953766],p [c,h,i,e,b,j,J,bt,M,y,t,z,I,jA,jy,f,jz,jx] [26,1705268760,116226131439,13819796068,260,13524999475,-15511699630,34996799570,136719429286,-25779081378,2659445412,1901983772,13524994275,30143413311,fB,176818928449,fL,10347123894],p [c,h,g,i,d,e,b,j,l,b1,ej,b7,I,gx,f,jB,jq,dO] [16,1049396160,1636581792,37410886816,71659699204,8504489888,160,8323076600,cP,8757311256,7018472717,1170451552,dp,416153830,79493609448,832307660,69993599140,68886814483],p [c,h,g,i,e,b,j,l,bt,b1,bf,b7,I,jA,gx,f,jB,cx] [26,1705268760,2659445412,116226131439,13819796068,260,13524999475,-15511699630,34996799570,136719429286,25779081378,1901983772,13524994275,30143413311,fB,176818928449,fL,25858824772],p [c,g,d,e,b,r,l,B,A,w,f,cf,bF,q,o,cA,io,g9] [3,bc,ep,bh,30,i0,h0,he,bY,bb,bG,bg,cQ,dC,bn,bg,hx,hO],p [c,g,i,d,e,b,r,l,B,A,w,V,f,cf,o,cA,ip,ga] [24,dF,35684874704,47443755336,gS,240,20431437520,fP,39940156784,gB,dA,6356442927,106755799272,cF,24969217800,cF,e4,17681346043],p [c,g,d,e,b,r,l,B,A,w,V,f,cf,q,o,cA,f6,iq] [6,bv,gP,bI,60,hA,gR,9985039196,cD,bu,2369398788,ch,300,hp,hL,300,4162832108,bn],p [c,g,e,b,r,l,B,A,w,V,f,cf,bF,q,o,cA,gb,ju] [12,br,cd,bq,fD,fS,39946199804,e0,bs,ep,cs,bo,da,fA,e4,bo,33608584979,fH],p [c,g,d,e,b,r,l,B,A,w,f,cf,bF,q,o,cA,ir,eg] [3,bc,ep,bh,30,i0,h0,he,bY,bb,bG,bg,cQ,dC,bn,bg,hx,hO],p [c,g,i,d,e,b,r,l,B,A,w,V,f,cf,o,cA,it,gc] [24,dF,35684874704,47443755336,gS,240,20431437520,fP,39940156784,gB,dA,6356442927,106755799272,cF,24969217800,cF,e4,17681346043],p [c,g,e,b,r,l,B,A,w,V,f,cf,bF,q,o,cA,i9,jv] [12,br,cd,bq,fD,fS,39946199804,e0,bs,ep,cs,bo,da,fA,e4,bo,33608584979,fH],p [c,g,d,e,b,r,l,B,A,w,f,cf,bF,q,o,cA,gr,dS] [3,bc,ep,bh,30,i0,h0,he,bY,bb,bG,bg,cQ,dC,bn,bg,hx,hO]]
@[reducible] def c25:List FQ.C:=[p [c,g,d,e,b,r,l,B,A,w,V,f,cf,bF,q,o,cA,gs] [3,bc,dc,bh,30,d6,6621405745,6032903673,bY,bb,e1,bG,bg,cQ,d1,bn,bg,647904],p [c,g,d,e,b,r,l,B,A,w,V,f,cf,q,o,cA,f7,gu] [3,bc,dc,bh,30,d6,dL,fR,bY,bb,e1,bG,bg,d1,bn,bg,fF,bn],p [c,g,d,e,b,r,l,B,A,w,V,f,cf,q,o,cA,dT,gv] [3,bc,dc,bh,30,d6,dL,fR,bY,bb,e1,bG,bg,d1,bn,bg,fF,bn],p [c,g,d,e,b,r,l,B,A,w,V,f,cf,q,o,cA,gq,iu] [3,bc,dc,bh,30,d6,dL,fR,bY,bb,e1,bG,bg,d1,bn,bg,fF,bn],p [c,g,d,e,b,r,l,B,A,w,f,cf,bF,q,o,gy,gr,dS] [3,bc,ep,bh,30,i0,h0,he,bY,bb,bG,bg,cQ,dC,bn,bg,hx,hO],p [c,g,d,e,b,r,l,B,A,w,V,f,cf,bF,q,o,gy,gs] [3,bc,dc,bh,30,d6,6621405745,6032903673,bY,bb,e1,bG,bg,cQ,d1,bn,bg,647904],p [c,g,d,e,b,r,l,B,A,w,V,f,cf,q,o,gy,f7,gu] [3,bc,dc,bh,30,d6,dL,fR,bY,bb,e1,bG,bg,d1,bn,bg,fF,bn],p [c,g,d,e,b,r,l,B,A,w,V,f,cf,q,o,gy,dT,gv] [3,bc,dc,bh,30,d6,dL,fR,bY,bb,e1,bG,bg,d1,bn,bg,fF,bn],p [c,g,i,d,e,b,j,r,l,B,A,w,I,gx,f,jC,im,ef] [24,dF,42079384790,65378712504,gS,240,ew,14036945434,35868528852,39635763512,gB,dA,cY,624230745,119240414172,1248461490,62879562408,86993431696],p [c,g,i,d,e,b,j,r,l,B,A,w,V,I,gx,f,jC,dR] [24,dF,21119530654,2499150096,gS,240,ew,34996799570,98748091260,81555471784,gB,dA,15719890602,cY,624230745,119240414172,1248461490,2085948382]]
@[reducible] def c26:List FQ.C:=[p [c,h,i,d,e,b,qA,qB,qC,qD,J,qE,t,qF,f,qG,o,qI,gi] [1,bT,gT,hw,bO,10,dH,dH,hS,hJ,gE,fr,bC,bE,bX,50,cQ,50,hK]]
end _F642_0
private theorem _k0:FQ.allOk 1 _F642_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 3 _F642_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 4 _F642_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 6 _F642_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 7 _F642_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F642_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 9 _F642_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 10 _F642_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 13 _F642_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 14 _F642_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 15 _F642_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 16 _F642_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _F642_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 16 _F642_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _F642_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F642_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F642_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F642_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _F642_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _F642_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _F642_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 16 _F642_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 17 _F642_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 17 _F642_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 17 _F642_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 17 _F642_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 18 _F642_0.c26=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x478gen71s0r17 {P:ℤ} (hp0:256≤P):Rules53 .g P ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t2,t4,u4,k4⟩|⟨t2,t4⟩|⟨t2,t4⟩|⟨t2,t4⟩|⟨t2,t4⟩
  ·exact FQ.g13 _k8 0 h.q.hc h.q.hi h.q.hv.1 h.bi h.cz re ut uk ezr erz t2 t4 k4
  ·exact FQ.g14 _k9 0 h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz re ut hmin ezr erz t2 t4
  ·exact FQ.g14 _k9 1 h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ue hmin erz t2 t4
  ·exact FQ.g14 _k9 2 h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ue hmin erz t2 t4
  ·exact FQ.g14 _k9 3 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut uk hmin ez kz kwz t2 t4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n4:=h.pay.pole.1;have n9:=h.q.he.2;have Q0:=h.q.hv.1;have Q1:=h.q.hv.2;have Q2:=h.q.hc;have Q3:=h.q.hL;have Q4:=h.q.hi;have Q6:=h.q.ha;have J0:=h.cz;have J2:=h.b0;have J3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨t2,t4⟩|⟨t2,t4⟩|⟨t2,t4,u4⟩|⟨t2,t4,u4⟩|⟨t2,t4⟩
  ·rcases hf with y1|y1
   ·exact FQ.g15 _k10 0 Q2 Q3 n9 Q4 h.bi J3 J0 un ut uv uk hmin hg t4 y1
   ·exact FQ.g16 _k11 0 Q2 Q3 n9 Q4 Q0 Q6 J2 J3 J0 ut av hmin hg t2 t4 y1
  ·rcases hf with y1|y1
   ·exact FQ.g15 _k10 1 Q2 Q3 n9 Q4 J2 J3 J0 un ut uv hmin hg t2 t4 y1
   ·rcases h.far1 hg more t2 with y2|y2
    ·rcases splitMultiple53 hwke (by decide) (172) with y3|y3
     ·exact FQ.g16 _k11 1 Q2 Q3 n9 Q0 Q6 J2 J3 J0 ut av hmin hg t2 t4 y1 y3
     ·rcases splitMultiple53 h.hd (by decide) (16) with t3|t3
      ·exact FQ.g16 _k11 2 Q3 n9 Q4 Q6 J2 J3 J0 un ut av cm t2 t4 y1 y3 t3
      ·rcases step53 k (122) with y5|y5
       ·rcases step53 i (0) with y4|y4
        ·exact False.elim (FQ.f9 _k6 0 Q0 Q6 J2 J3 hg t2 y1 t3 y5 y4)
        ·exact FQ.g16 _k11 3 Q2 Q3 n9 Q0 Q6 J2 J3 J0 ut av hg t2 t4 y1 t3 y4
       ·rcases splitMultiple53 h.hd (by decide) (17) with y4|y4
        ·rcases h.vCases with y6|⟨y6,u9,u6,k2,k3,k5⟩
         ·exact FQ.g16 _k11 4 Q3 n9 Q4 Q6 h.bi J0 ut av cm hg t2 t4 y1 y5 y4 y6
         ·exact FQ.g16 _k11 5 Q3 n9 Q4 J2 J3 J0 n4 cm hg t2 t4 y1 t3 y6 u9 k5
        ·rcases step53 k (129) with y6|y6
         ·exact FQ.g16 _k11 6 Q2 Q3 n9 Q0 Q6 J2 J3 J0 ut av hg t2 t4 y1 y4 y6
         ·rcases splitMultiple53 h.hd (by decide) (18) with y8|y8
          ·rcases h.vCases with y9|⟨y9,k6,p2,p3,p4,k7⟩
           ·exact FQ.g16 _k11 7 Q3 n9 Q4 Q6 h.bi J0 ut av cm hg t2 t4 y1 y6 y8 y9
           ·exact FQ.g16 _k11 8 Q3 n9 Q4 J2 J3 J0 n4 cm hg t2 t4 y1 y4 y9 k6 k7
          ·rcases splitGap53 h.q.hp (by decide) (166) with y9|y9
           ·exact False.elim (FQ.f10 _k7 0 n9 Q0 Q1 Q6 J2 J3 hg t2 y1 y8 y9)
           ·rcases splitMultiple53 h.hd (by decide) (19) with t1|t1
            ·exact FQ.g16 _k11 9 Q3 n9 Q4 Q6 J2 J3 J0 un ut av cm t2 t4 y1 y9 t1
            ·rcases splitMultiple53 hwke (by decide) (215) with m8|m8
             ·exact False.elim (FQ.f10 _k7 1 n9 Q0 Q1 Q6 J2 J3 hg t2 y1 t1 m8)
             ·rcases splitMultiple53 h.hd (by decide) (20) with m9|m9
              ·exact FQ.g16 _k11 10 Q3 n9 Q4 Q6 J2 J3 J0 un ut av cm t2 t4 y1 m8 m9
              ·rcases splitGap53 h.q.hp (by decide) (184) with m6|m6
               ·exact FQ.g16 _k11 11 Q2 Q3 n9 Q0 Q6 J2 J3 J0 ut av hg t2 t4 y1 m9 m6
               ·rcases splitMultiple53 h.hd (by decide) (21) with x0|x0
                ·exact FQ.g16 _k11 12 Q3 n9 Q4 Q6 J2 J3 J0 un ut av cm t2 t4 y1 m6 x0
                ·rcases step53 k (158) with m7|m7
                 ·exact FQ.g16 _k11 13 Q2 Q3 n9 Q0 Q6 J2 J3 J0 ut av hg t2 t4 y1 x0 m7
                 ·rcases splitMultiple53 h.hd (by decide) (22) with w6|w6
                  ·exact FQ.g16 _k11 14 Q3 n9 Q4 J2 J3 J0 un ut av cm hg t2 t4 y1 m7 w6
                  ·rcases step53 k (165) with t5|t5
                   ·exact FQ.g16 _k11 15 Q2 Q3 n9 Q0 Q6 J2 J3 J0 ut av hg t2 t4 y1 w6 t5
                   ·rcases splitMultiple53 h.hd (by decide) (23) with m2|m2
                    ·rcases h.vCases with w0|⟨w0,k8,p5,p6,p7,k9⟩
                     ·exact FQ.g16 _k12 0 Q3 n9 Q4 Q6 h.bi J0 ut av cm hg t2 t4 y1 t5 m2 w0
                     ·exact FQ.g16 _k12 1 Q3 n9 Q4 J2 J3 J0 n4 cm hg t2 t4 y1 w6 w0 k8 k9
                    ·rcases splitGap53 h.q.hp (by decide) (210) with w0|w0
                     ·exact False.elim (FQ.f10 _k7 2 n9 Q0 Q1 Q6 J2 J3 hg t2 y1 m2 w0)
                     ·rcases splitMultiple53 h.hd (by decide) (24) with w9|w9
                      ·exact FQ.g16 _k12 2 Q3 n9 Q4 Q6 J2 J3 J0 un ut av cm t2 t4 y1 w0 w9
                      ·rcases splitMultiple53 hwke (by decide) (269) with w7|w7
                       ·exact False.elim (FQ.f10 _k7 3 n9 Q0 Q1 Q6 J2 J3 hg t2 y1 w9 w7)
                       ·rcases splitMultiple53 h.hd (by decide) (25) with m3|m3
                        ·exact FQ.g16 _k12 3 Q3 n9 Q4 Q6 J2 J3 J0 un ut av cm t2 t4 y1 w7 m3
                        ·rcases splitGap53 h.q.hp (by decide) (228) with m0|m0
                         ·exact FQ.g16 _k12 4 Q2 Q3 n9 Q0 Q6 J2 J3 J0 ut av hg t2 t4 y1 m3 m0
                         ·rcases splitMultiple53 h.hd (by decide) (26) with t7|t7
                          ·exact FQ.g16 _k12 5 Q3 n9 Q4 Q6 J2 J3 J0 un ut av cm t2 t4 y1 m0 t7
                          ·rcases step53 k (194) with w1|w1
                           ·exact FQ.g16 _k12 6 Q2 Q3 n9 Q0 Q6 J2 J3 J0 ut av hg t2 t4 y1 t7 w1
                           ·rcases splitMultiple53 h.hd (by decide) (27) with w3|w3
                            ·exact FQ.g16 _k12 7 Q3 n9 Q4 J2 J3 J0 un ut av cm hg t2 t4 y1 w1 w3
                            ·rcases step53 k (201) with t8|t8
                             ·exact FQ.g16 _k12 8 Q2 Q3 n9 Q0 Q6 J2 J3 J0 ut av hg t2 t4 y1 w3 t8
                             ·rcases splitMultiple53 h.hd (by decide) (28) with t9|t9
                              ·exact FQ.g16 _k12 9 Q3 n9 Q4 J2 J3 J0 un ut av cm hg t2 t4 y1 t8 t9
                              ·rcases splitGap53 h.q.hp (by decide) (254) with t6|t6
                               ·exact False.elim (FQ.f10 _k7 4 n9 Q0 Q1 Q6 J2 J3 hg t2 y1 t9 t6)
                               ·rcases splitMultiple53 h.hd (by decide) (29) with w8|w8
                                ·exact FQ.g16 _k12 10 Q3 n9 Q4 Q6 J2 J3 J0 un ut av cm t2 t4 y1 t6 w8
                                ·rcases splitMultiple53 hwke (by decide) (323) with w4|w4
                                 ·exact False.elim (FQ.f10 _k7 5 n9 Q0 Q1 Q6 J2 J3 hg t2 y1 w8 w4)
                                 ·rcases splitMultiple53 h.hd (by decide) (30) with m4|m4
                                  ·exact FQ.g16 _k12 11 Q3 n9 Q4 Q6 J2 J3 J0 un ut av cm t2 t4 y1 w4 m4
                                  ·rcases splitGap53 h.q.hp (by decide) (272) with x1|x1
                                   ·exact FQ.g16 _k12 12 Q2 Q3 n9 Q0 Q6 J2 J3 J0 ut av hg t2 t4 y1 m4 x1
                                   ·rcases splitMultiple53 h.hd (by decide) (31) with x2|x2
                                    ·exact FQ.g16 _k12 13 Q3 n9 Q4 Q6 J2 J3 J0 un ut av cm t2 t4 y1 x1 x2
                                    ·rcases step53 k (230) with x4|x4
                                     ·exact FQ.g16 _k12 14 Q2 Q3 n9 Q0 Q6 J2 J3 J0 ut av hg t2 t4 y1 x2 x4
                                     ·rcases splitMultiple53 h.hd (by decide) (32) with x6|x6
                                      ·exact FQ.g16 _k12 15 Q3 n9 Q4 J2 J3 J0 un ut av cm hg t2 t4 y1 x4 x6
                                      ·exact FQ.g16 _k13 0 Q2 Q3 n9 Q4 Q0 Q6 J2 J3 J0 ut av hg t2 t4 y1 x6
    ·exact FQ.g16 _k13 1 Q3 n9 Q4 Q0 Q6 J2 J3 J0 ut av cm hmin t2 t4 y1 y2
  ·rcases id hp with y1|⟨y1,m1⟩|y1
   ·exact False.elim (FQ.f4 _k2 0 hmin t2 y1)
   ·exact FQ.g15 _k10 2 n9 Q4 J2 J3 J0 un ut uv cm hmin gr her t2 u4 m1
   ·exact FQ.g15 _k10 3 Q3 n9 Q4 h.bi J0 un ut uv cm hmin gr her hw u4 y1
  ·exact FQ.g15 _k10 4 Q3 n9 Q4 h.bi J0 un ut uv cm hmin gr her hw t2 u4
  ·exact FQ.g15 _k10 5 Q3 n9 Q4 Q1 h.bi J0 ut uv cm hmin gr her hw t2 t4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n9:=h.q.he.2;have Q0:=h.q.hv.1;have Q2:=h.q.hc;have Q4:=h.q.hi;have J0:=h.cz;have J2:=h.b0;have J3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with y0|y0
  ·specialize eqn y0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with y1|y1
    ·exact FQ.g17 _k22 0 Q2 n9 Q4 Q0 h.q.ha J2 J3 J0 ut av hmin hg hk hL wax0 wax1 y1
    ·exact FQ.g16 _k13 2 Q2 n9 Q4 J2 J3 J0 un ut uv hmin hg hk hL wax0 wax1 y1
   ·rcases nu with y1|y1
    ·exact FQ.g17 _k22 1 Q2 n9 Q4 Q0 h.q.ha J2 J3 J0 ut av hmin hg hk wax0 wax1 wax3 y1
    ·exact FQ.g16 _k13 3 Q2 n9 Q4 h.q.hv.2 J2 J3 J0 ut uv hmin hg hk wax0 wax1 wax3 y1
   ·rcases nu with y1|y1
    ·exact FQ.g17 _k22 2 Q2 n9 Q4 Q0 h.q.ha J2 J3 J0 ut av hmin hg hk lmu wax0 wax3 y1
    ·exact FQ.g16 _k13 4 Q2 n9 Q4 J2 J3 J0 un ut uv hmin hg hk lmu wax0 wax3 y1
   ·exact FQ.g15 _k10 6 Q2 Q4 J2 J3 J0 re ut ur ue hmin hk rv y0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with y1|y1
   ·exact FQ.g17 _k22 3 n9 Q4 Q0 h.q.ha J2 J3 J0 ut av cm hmin hk hL lmu y0 y y1
   ·exact FQ.g16 _k13 5 n9 Q4 J2 J3 J0 ut uv ue cm hmin hk rv lmu y0 y y1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n4:=h.pay.pole.1;have n9:=h.q.he.2;have Q0:=h.q.hv.1;have Q1:=h.q.hv.2;have Q2:=h.q.hc;have Q3:=h.q.hL;have Q4:=h.q.hi;have Q6:=h.q.ha;have J0:=h.cz;have J1:=h.bi;have J2:=h.b0;have J3:=h.so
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
  rcases h.bucket hg with y0|⟨y0,t0⟩|⟨y0,t0⟩|⟨y0,t0⟩
  ·specialize one y0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f9 _k6 1 Q0 Q1 Q6 J2 J3 hmin hg hw high.eq wax0)
   ·exact False.elim (FQ.f9 _k6 2 Q0 Q1 Q6 J2 J3 hmin hg hw high.eq wax0)
   ·exact FQ.g16 _k13 6 Q2 n9 Q0 J2 J3 J0 ut av hmin hg la hw high.eq wax0 wax1 wax2
   ·rcases h.uCases with y1|⟨y1,m1,x5,x9,u5⟩
    ·exact FQ.g16 _k13 7 Q2 Q3 n9 Q4 Q0 J2 J3 J0 n4 hmin hg la high.eq wax0 wax1 y1
    ·exact FQ.g16 _k13 8 Q2 Q3 n9 Q4 Q0 J2 J3 J0 um hmin hg high.eq wax0 wax1 m1 x5
   ·exact FQ.g16 _k13 9 Q2 n9 Q4 Q0 J2 J3 J0 ut av hmin hg la high.eq wax0 wax1 wax3
   ·rcases h.uCases with y1|⟨y1,m1,x5,x9,u5⟩
    ·rcases splitMultiple53 hgap (by decide) (38) with y2|y2
     ·exact FQ.g16 _k13 10 Q2 Q3 Q4 J2 J3 J0 n4 uv hmin hg ie high.eq wax0 wax2 y1 y2
     ·rcases splitMultiple53 h.hd (by decide) (16) with y3|y3
      ·exact FQ.g16 _k13 11 Q2 Q3 n9 Q0 J2 J3 J0 n4 la high.eq y0 wax0 wax2 y1 y2 y3
      ·exact FQ.g16 _k13 12 Q2 Q3 n9 Q4 Q0 J2 J3 J0 n4 hg la high.eq wax0 wax2 y1 y3
    ·exact FQ.g16 _k13 13 Q2 Q3 n9 Q4 Q0 J2 J3 J0 um hmin hg high.eq wax0 wax2 m1 x5
   ·rcases h.mains60 high with ⟨y1,m1⟩|⟨y1,m1,x5,x9⟩|⟨y1,m1,x5,x9⟩|⟨y1,m1,x5,x9,u5⟩|⟨y1,m1,x5,x9,u5⟩
    ·rcases h.vCases with y2|⟨y2,x3,x7,u0,u1,u2⟩
     ·rcases splitGap53 h.modT (by decide) (0) with y3|y3
      ·exact FQ.g16 _k13 14 Q2 n9 Q4 J1 J0 av hmin lm high.w5 y0 wax0 wax1 wax2 y1 y2 y3
      ·rcases h.cash67 with t3|⟨t3,m5⟩
       ·exact False.elim (FQ.f1 _k0 0 y1 t3)
       ·rcases splitMultiple53 hgre (by decide) (1) with y5|y5
        ·rcases step53 e (0) with y4|y4
         ·exact FQ.g16 _k13 15 Q2 Q4 J1 J0 av hmin lm high.eq high.w2 y0 wax0 wax1 wax2 y2 y3 y4
         ·rcases h.uCases with y6|⟨y6,u9,u6,k2,k3⟩
          ·rcases step53 p (1682) with y8|y8
           ·rcases step53 w (341) with y9|y9
            ·exact FQ.g18 _k26 0 Q2 n9 Q4 J1 J0 yn ya hmin hg high.eq wax0 wax1 wax2 y2 m5 y6 y8 y9
            ·rcases splitMultiple53 h.hd (by decide) (16) with t1|t1
             ·exact FQ.g16 _k14 0 Q2 n9 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 y3 y6 y9 t1
             ·rcases splitMultiple53 hrp (by decide) (-46) with m8|m8
              ·rcases splitMultiple53 h.hd (by decide) (17) with m9|m9
               ·exact False.elim (FQ.f6 _k3 0 high.eq y0 y5 m8 m9)
               ·rcases splitMultiple53 hrp (by decide) (-49) with m6|m6
                ·rcases splitMultiple53 hkpe (by decide) (61) with x0|x0
                 ·exact False.elim (FQ.f7 _k4 0 high.eq y0 wax0 y5 y4 m6 x0)
                 ·rcases splitMultiple53 h.hd (by decide) (18) with m7|m7
                  ·exact False.elim (FQ.f7 _k4 1 n9 high.eq wax0 m6 x0 m7)
                  ·rcases step53 k (253) with w6|w6
                   ·exact FQ.g17 _k22 4 Q2 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 m5 y5 y4 y6 y8 m7 w6
                   ·rcases splitMultiple53 h.hd (by decide) (19) with t5|t5
                    ·exact FQ.g17 _k22 5 Q2 n9 Q4 Q6 J1 J0 high.eq y0 wax0 wax1 wax2 y2 m5 y6 y8 w6 t5
                    ·rcases splitMultiple53 hkpe (by decide) (67) with m2|m2
                     ·exact False.elim (FQ.f7 _k4 2 high.eq y0 wax0 y5 y4 t5 m2)
                     ·rcases splitMultiple53 h.hd (by decide) (20) with w0|w0
                      ·exact FQ.g17 _k22 6 Q2 n9 Q4 J1 J0 high.eq high.w5 y0 wax0 wax1 wax2 y2 m5 y6 y8 m2 w0
                      ·rcases splitMultiple53 hrp (by decide) (-57) with w9|w9
                       ·rcases splitMultiple53 hkpe (by decide) (71) with w7|w7
                        ·exact False.elim (FQ.f7 _k4 3 high.eq y0 wax0 y5 y4 w9 w7)
                        ·rcases splitMultiple53 h.hd (by decide) (21) with m3|m3
                         ·exact False.elim (FQ.f7 _k4 4 n9 high.eq wax0 w9 w7 m3)
                         ·rcases step53 k (293) with m0|m0
                          ·exact FQ.g17 _k22 7 Q2 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 m5 y5 y4 y6 y8 m3 m0
                          ·rcases splitMultiple53 h.hd (by decide) (22) with t7|t7
                           ·exact FQ.g17 _k22 8 Q2 n9 Q4 Q6 J1 J0 high.eq y0 wax0 wax1 wax2 y2 m5 y6 y8 m0 t7
                           ·rcases splitMultiple53 hkpe (by decide) (77) with w1|w1
                            ·exact False.elim (FQ.f7 _k4 5 high.eq y0 wax0 y5 y4 t7 w1)
                            ·rcases splitMultiple53 h.hd (by decide) (23) with w3|w3
                             ·exact FQ.g17 _k22 9 Q2 n9 Q4 J1 J0 high.eq high.w5 y0 wax0 wax1 wax2 y2 m5 y6 y8 w1 w3
                             ·rcases splitMultiple53 hgap (by decide) (64) with t8|t8
                              ·exact FQ.g17 _k22 10 Q2 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 m5 y4 y6 y8 w3 t8
                              ·rcases splitMultiple53 hkpe (by decide) (81) with t9|t9
                               ·exact False.elim (FQ.f7 _k4 6 high.eq y0 wax0 y5 y4 t8 t9)
                               ·rcases splitMultiple53 h.hd (by decide) (24) with t6|t6
                                ·exact False.elim (FQ.f6 _k3 1 n9 wax0 t8 t9 t6)
                                ·rcases step53 w (533) with w8|w8
                                 ·exact FQ.g17 _k22 11 Q2 n9 Q4 Q6 J1 J0 hg high.eq wax0 wax1 wax2 y2 m5 y6 y8 t6 w8
                                 ·rcases splitMultiple53 h.hd (by decide) (25) with w4|w4
                                  ·exact FQ.g17 _k22 12 Q2 n9 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 m5 y6 y8 w8 w4
                                  ·rcases splitMultiple53 hkpe (by decide) (87) with m4|m4
                                   ·exact False.elim (FQ.f7 _k4 7 high.eq y0 wax0 y5 y4 w4 m4)
                                   ·rcases splitMultiple53 h.hd (by decide) (26) with x1|x1
                                    ·exact FQ.g17 _k22 13 Q2 n9 Q4 J1 J0 lm high.w5 y0 wax0 wax1 wax2 y2 m5 y6 y8 m4 x1
                                    ·rcases splitMultiple53 hkpe (by decide) (90) with x2|x2
                                     ·exact False.elim (FQ.f7 _k4 8 high.eq y0 wax0 y5 y4 x1 x2)
                                     ·exact FQ.g17 _k22 14 Q2 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 m5 y5 y4 y6 y8 x2
                       ·exact FQ.g17 _k22 15 Q2 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 m5 y4 y6 y8 w0 w9
                ·exact FQ.g17 _k23 0 Q2 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 m5 y4 y6 y8 m9 m6
              ·exact FQ.g17 _k23 1 Q2 Q4 J1 J0 high.eq high.w5 y0 wax0 wax1 wax2 y2 m5 y4 y6 y8 t1 m8
           ·rcases step53 w (341) with y9|y9
            ·exact FQ.g16 _k14 1 Q2 n9 Q4 Q6 J1 J0 hmin hg high.eq wax0 wax1 wax2 y2 y3 y6 y9
            ·rcases splitMultiple53 h.hd (by decide) (16) with t1|t1
             ·exact FQ.g16 _k14 0 Q2 n9 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 y3 y6 y9 t1
             ·rcases splitMultiple53 hrp (by decide) (-46) with m8|m8
              ·rcases splitMultiple53 h.hd (by decide) (17) with m9|m9
               ·exact False.elim (FQ.f6 _k3 0 high.eq y0 y5 m8 m9)
               ·rcases splitMultiple53 hrp (by decide) (-49) with m6|m6
                ·rcases splitMultiple53 hkpe (by decide) (61) with x0|x0
                 ·exact False.elim (FQ.f7 _k4 0 high.eq y0 wax0 y5 y4 m6 x0)
                 ·rcases splitMultiple53 h.hd (by decide) (18) with m7|m7
                  ·exact False.elim (FQ.f7 _k4 1 n9 high.eq wax0 m6 x0 m7)
                  ·rcases step53 p (2002) with w6|w6
                   ·rcases step53 k (253) with t5|t5
                    ·exact FQ.g16 _k14 2 Q2 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 y3 y5 y4 y6 m7 t5
                    ·rcases splitMultiple53 h.hd (by decide) (19) with m2|m2
                     ·exact FQ.g17 _k23 2 Q2 n9 Q4 Q6 J1 J0 high.eq y0 wax0 wax1 wax2 y2 m5 y6 w6 t5 m2
                     ·rcases splitMultiple53 hkpe (by decide) (67) with w0|w0
                      ·exact False.elim (FQ.f7 _k4 2 high.eq y0 wax0 y5 y4 m2 w0)
                      ·rcases splitMultiple53 h.hd (by decide) (20) with w9|w9
                       ·exact FQ.g17 _k23 3 Q2 n9 Q4 J1 J0 high.eq high.w5 y0 wax0 wax1 wax2 y2 m5 y6 w6 w0 w9
                       ·rcases splitMultiple53 hrp (by decide) (-57) with w7|w7
                        ·rcases splitMultiple53 hkpe (by decide) (71) with m3|m3
                         ·exact False.elim (FQ.f7 _k4 3 high.eq y0 wax0 y5 y4 w7 m3)
                         ·rcases splitMultiple53 h.hd (by decide) (21) with m0|m0
                          ·exact False.elim (FQ.f7 _k4 4 n9 high.eq wax0 w7 m3 m0)
                          ·rcases step53 k (293) with t7|t7
                           ·exact FQ.g17 _k23 4 Q2 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 m5 y5 y4 y6 w6 m0 t7
                           ·rcases splitMultiple53 h.hd (by decide) (22) with w1|w1
                            ·exact FQ.g17 _k23 5 Q2 n9 Q4 Q6 J1 J0 high.eq y0 wax0 wax1 wax2 y2 m5 y6 w6 t7 w1
                            ·rcases splitMultiple53 hkpe (by decide) (77) with w3|w3
                             ·exact False.elim (FQ.f7 _k4 5 high.eq y0 wax0 y5 y4 w1 w3)
                             ·rcases splitMultiple53 h.hd (by decide) (23) with t8|t8
                              ·exact FQ.g17 _k23 6 Q2 n9 Q4 J1 J0 high.eq high.w5 y0 wax0 wax1 wax2 y2 m5 y6 w6 w3 t8
                              ·rcases splitMultiple53 hgap (by decide) (64) with t9|t9
                               ·exact FQ.g17 _k23 7 Q2 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 m5 y4 y6 w6 t8 t9
                               ·rcases splitMultiple53 hkpe (by decide) (81) with t6|t6
                                ·exact False.elim (FQ.f7 _k4 6 high.eq y0 wax0 y5 y4 t9 t6)
                                ·rcases splitMultiple53 h.hd (by decide) (24) with w8|w8
                                 ·exact False.elim (FQ.f6 _k3 1 n9 wax0 t9 t6 w8)
                                 ·rcases step53 w (533) with w4|w4
                                  ·exact FQ.g17 _k23 8 Q2 n9 Q4 Q6 J1 J0 hg high.eq wax0 wax1 wax2 y2 m5 y6 w6 w8 w4
                                  ·rcases splitMultiple53 h.hd (by decide) (25) with m4|m4
                                   ·exact FQ.g17 _k23 9 Q2 n9 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 m5 y6 w6 w4 m4
                                   ·rcases splitMultiple53 hkpe (by decide) (87) with x1|x1
                                    ·exact False.elim (FQ.f7 _k4 7 high.eq y0 wax0 y5 y4 m4 x1)
                                    ·rcases splitMultiple53 h.hd (by decide) (26) with x2|x2
                                     ·exact FQ.g17 _k23 10 Q2 n9 Q4 J1 J0 lm high.w5 y0 wax0 wax1 wax2 y2 m5 y6 w6 x1 x2
                                     ·rcases splitMultiple53 hkpe (by decide) (90) with x4|x4
                                      ·exact False.elim (FQ.f7 _k4 8 high.eq y0 wax0 y5 y4 x2 x4)
                                      ·exact FQ.g17 _k23 11 Q2 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 m5 y5 y4 y6 w6 x4
                        ·exact FQ.g17 _k23 12 Q2 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 m5 y4 y6 w6 w9 w7
                   ·rcases step53 k (253) with t5|t5
                    ·exact FQ.g16 _k14 2 Q2 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 y3 y5 y4 y6 m7 t5
                    ·rcases splitMultiple53 h.hd (by decide) (19) with m2|m2
                     ·exact FQ.g16 _k14 3 Q2 n9 Q4 Q6 J1 J0 high.eq y0 wax0 wax1 wax2 y2 y3 y6 t5 m2
                     ·rcases splitMultiple53 hkpe (by decide) (67) with w0|w0
                      ·exact False.elim (FQ.f7 _k4 2 high.eq y0 wax0 y5 y4 m2 w0)
                      ·rcases splitMultiple53 h.hd (by decide) (20) with w9|w9
                       ·exact FQ.g16 _k14 4 Q2 n9 Q4 J1 J0 lm high.w5 y0 wax0 wax1 wax2 y2 y3 y6 w0 w9
                       ·rcases splitMultiple53 hrp (by decide) (-57) with w7|w7
                        ·rcases splitMultiple53 hkpe (by decide) (71) with m3|m3
                         ·exact False.elim (FQ.f7 _k4 3 high.eq y0 wax0 y5 y4 w7 m3)
                         ·rcases splitMultiple53 h.hd (by decide) (21) with m0|m0
                          ·exact False.elim (FQ.f7 _k4 4 n9 high.eq wax0 w7 m3 m0)
                          ·rcases step53 p (2322) with t7|t7
                           ·rcases step53 k (293) with w1|w1
                            ·exact FQ.g16 _k14 5 Q2 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 y3 y5 y4 y6 m0 w1
                            ·rcases splitMultiple53 h.hd (by decide) (22) with w3|w3
                             ·exact FQ.g17 _k23 13 Q2 n9 Q4 Q6 J1 J0 high.eq y0 wax0 wax1 wax2 y2 m5 y6 t7 w1 w3
                             ·rcases splitMultiple53 hkpe (by decide) (77) with t8|t8
                              ·exact False.elim (FQ.f7 _k4 5 high.eq y0 wax0 y5 y4 w3 t8)
                              ·rcases splitMultiple53 h.hd (by decide) (23) with t9|t9
                               ·exact FQ.g17 _k23 14 Q2 n9 Q4 J1 J0 high.eq high.w5 y0 wax0 wax1 wax2 y2 m5 y6 t7 t8 t9
                               ·rcases splitMultiple53 hgap (by decide) (64) with t6|t6
                                ·exact FQ.g17 _k23 15 Q2 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 m5 y4 y6 t7 t9 t6
                                ·rcases splitMultiple53 hkpe (by decide) (81) with w8|w8
                                 ·exact False.elim (FQ.f7 _k4 6 high.eq y0 wax0 y5 y4 t6 w8)
                                 ·rcases splitMultiple53 h.hd (by decide) (24) with w4|w4
                                  ·exact False.elim (FQ.f6 _k3 1 n9 wax0 t6 w8 w4)
                                  ·rcases step53 w (533) with m4|m4
                                   ·exact FQ.g17 _k24 0 Q2 n9 Q4 Q6 J1 J0 hg high.eq wax0 wax1 wax2 y2 m5 y6 t7 w4 m4
                                   ·rcases splitMultiple53 h.hd (by decide) (25) with x1|x1
                                    ·exact FQ.g17 _k24 1 Q2 n9 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 m5 y6 t7 m4 x1
                                    ·rcases splitMultiple53 hkpe (by decide) (87) with x2|x2
                                     ·exact False.elim (FQ.f7 _k4 7 high.eq y0 wax0 y5 y4 x1 x2)
                                     ·rcases splitMultiple53 h.hd (by decide) (26) with x4|x4
                                      ·exact FQ.g17 _k24 2 Q2 n9 Q4 J1 J0 lm high.w5 y0 wax0 wax1 wax2 y2 m5 y6 t7 x2 x4
                                      ·rcases splitMultiple53 hkpe (by decide) (90) with x6|x6
                                       ·exact False.elim (FQ.f7 _k4 8 high.eq y0 wax0 y5 y4 x4 x6)
                                       ·exact FQ.g17 _k24 3 Q2 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 m5 y5 y4 y6 t7 x6
                           ·rcases step53 k (293) with w1|w1
                            ·exact FQ.g16 _k14 5 Q2 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 y3 y5 y4 y6 m0 w1
                            ·rcases splitMultiple53 h.hd (by decide) (22) with w3|w3
                             ·exact FQ.g16 _k14 6 Q2 n9 Q4 Q6 J1 J0 high.eq y0 wax0 wax1 wax2 y2 y3 y6 w1 w3
                             ·rcases splitMultiple53 hkpe (by decide) (77) with t8|t8
                              ·exact False.elim (FQ.f7 _k4 5 high.eq y0 wax0 y5 y4 w3 t8)
                              ·rcases splitMultiple53 h.hd (by decide) (23) with t9|t9
                               ·exact FQ.g16 _k14 7 Q2 n9 Q4 J1 J0 lm high.w5 y0 wax0 wax1 wax2 y2 y3 y6 t8 t9
                               ·rcases splitMultiple53 hgap (by decide) (64) with t6|t6
                                ·exact FQ.g16 _k14 8 Q2 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 y3 y4 y6 t9 t6
                                ·rcases splitMultiple53 hkpe (by decide) (81) with w8|w8
                                 ·exact False.elim (FQ.f7 _k4 6 high.eq y0 wax0 y5 y4 t6 w8)
                                 ·rcases splitMultiple53 h.hd (by decide) (24) with w4|w4
                                  ·exact False.elim (FQ.f6 _k3 1 n9 wax0 t6 w8 w4)
                                  ·rcases step53 w (533) with m4|m4
                                   ·exact FQ.g16 _k14 9 Q2 n9 Q4 Q6 J1 J0 hg high.eq wax0 wax1 wax2 y2 y3 y6 w4 m4
                                   ·rcases splitMultiple53 h.hd (by decide) (25) with x1|x1
                                    ·exact FQ.g16 _k14 10 Q2 n9 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 y3 y6 m4 x1
                                    ·rcases splitMultiple53 hkpe (by decide) (87) with x2|x2
                                     ·exact False.elim (FQ.f7 _k4 7 high.eq y0 wax0 y5 y4 x1 x2)
                                     ·rcases splitMultiple53 h.hd (by decide) (26) with x4|x4
                                      ·exact FQ.g16 _k14 11 Q2 n9 Q4 J1 J0 lm high.w5 y0 wax0 wax1 wax2 y2 y3 y6 x2 x4
                                      ·rcases splitMultiple53 hkpe (by decide) (90) with x6|x6
                                       ·exact False.elim (FQ.f7 _k4 8 high.eq y0 wax0 y5 y4 x4 x6)
                                       ·exact FQ.g16 _k14 12 Q2 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 y3 y5 y4 y6 x6
                        ·exact FQ.g16 _k14 13 Q2 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 y3 y4 y6 w9 w7
                ·exact FQ.g16 _k14 14 Q2 Q4 J1 J0 lm high.eq y0 wax0 wax1 wax2 y2 y3 y4 y6 m9 m6
              ·exact FQ.g15 _k10 7 Q2 Q4 J1 J0 high.w5 y0 wax0 wax1 wax2 y2 y3 y4 y6 t1 m8
          ·exact FQ.g16 _k14 15 Q2 n9 Q4 J1 J0 um hmin lm high.eq y0 wax0 wax1 wax2 y2 y3 u6
        ·exact FQ.g16 _k15 0 Q2 n9 Q0 Q6 J1 J0 av hmin high.eq high.w2 y0 wax0 wax1 wax2 y3 y5
     ·exact False.elim (FQ.f1 _k0 0 y1 u1)
    ·rcases h.vCases with y2|⟨y2,x3,x7,u0,u1,u2⟩
     ·rcases step53 e (0) with y3|y3
      ·exact FQ.g16 _k15 1 Q2 Q4 Q0 J1 J0 ut hmin high.eq high.w2 y0 wax0 wax1 wax2 y1 m1 y3
      ·exact FQ.g16 _k15 2 Q2 Q4 Q6 J1 J0 ut hmin high.eq y0 wax0 wax1 wax2 y1 x5 y2 y3
     ·exact FQ.g16 _k15 3 Q2 n9 Q4 J1 J0 n4 hmin high.eq high.w2 y0 wax0 wax1 wax2 y2 x3 u2
    ·rcases h.vCases with y2|⟨y2,x3,x7,u0,u1,u2⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with y3|y3
      ·rcases step53 p (828) with t3|t3
       ·rcases step53 k (213) with y5|y5
        ·exact False.elim (FQ.f9 _k6 3 n9 hmin lm high.eq y0 wax0 m1 y2 y5)
        ·rcases splitMultiple53 h.hd (by decide) (16) with y4|y4
         ·exact FQ.g17 _k24 4 Q2 n9 Q4 J1 J0 ut high.eq y0 wax0 wax1 wax2 y1 x9 y2 t3 y5 y4
         ·exact FQ.g17 _k24 5 Q2 n9 J1 J0 ut high.eq high.w5 y0 wax0 wax1 wax2 y1 m1 x9 y2 t3 y4
       ·rcases step53 e (0) with y5|y5
        ·exact False.elim (FQ.f3 _k1 0 Q4 m1 y2 y5)
        ·rcases step53 w (341) with y4|y4
         ·exact FQ.g16 _k15 4 Q2 n9 Q4 Q6 J1 J0 ut hmin hg high.eq wax0 wax1 wax2 y1 y2 y4
         ·rcases splitMultiple53 h.hd (by decide) (16) with y6|y6
          ·exact FQ.g16 _k15 5 Q2 n9 Q4 J1 J0 ut lm high.eq y0 wax0 wax1 wax2 y1 y2 y4 y6
          ·rcases splitMultiple53 hrp (by decide) (-46) with y8|y8
           ·rcases splitMultiple53 h.hd (by decide) (17) with y9|y9
            ·exact False.elim (FQ.f6 _k3 0 high.eq y0 y3 y8 y9)
            ·rcases splitMultiple53 hrp (by decide) (-49) with t1|t1
             ·rcases splitMultiple53 hkpe (by decide) (61) with m8|m8
              ·exact False.elim (FQ.f7 _k4 0 high.eq y0 wax0 y3 y5 t1 m8)
              ·rcases splitMultiple53 h.hd (by decide) (18) with m9|m9
               ·exact False.elim (FQ.f7 _k4 1 n9 high.eq wax0 t1 m8 m9)
               ·rcases step53 k (253) with m6|m6
                ·exact False.elim (FQ.f9 _k6 4 n9 lm high.eq y0 wax0 m1 y2 m9 m6)
                ·rcases splitMultiple53 h.hd (by decide) (19) with x0|x0
                 ·exact FQ.g16 _k15 6 Q2 n9 Q4 Q6 J1 J0 ut high.eq y0 wax0 wax1 wax2 y1 y2 m6 x0
                 ·rcases splitMultiple53 hkpe (by decide) (67) with m7|m7
                  ·exact False.elim (FQ.f7 _k4 2 high.eq y0 wax0 y3 y5 x0 m7)
                  ·rcases splitMultiple53 h.hd (by decide) (20) with w6|w6
                   ·exact FQ.g16 _k15 7 Q2 n9 Q4 J1 J0 ut lm high.w5 y0 wax0 wax1 wax2 y1 y2 m7 w6
                   ·rcases splitMultiple53 hrp (by decide) (-57) with t5|t5
                    ·rcases splitMultiple53 hkpe (by decide) (71) with m2|m2
                     ·exact False.elim (FQ.f7 _k4 3 high.eq y0 wax0 y3 y5 t5 m2)
                     ·rcases splitMultiple53 h.hd (by decide) (21) with w0|w0
                      ·exact False.elim (FQ.f7 _k4 4 n9 high.eq wax0 t5 m2 w0)
                      ·rcases step53 k (293) with w9|w9
                       ·exact False.elim (FQ.f9 _k6 5 n9 lm high.eq y0 wax0 m1 y2 w0 w9)
                       ·rcases splitMultiple53 h.hd (by decide) (22) with w7|w7
                        ·exact FQ.g16 _k15 8 Q2 n9 Q4 Q6 J1 J0 ut high.eq y0 wax0 wax1 wax2 y1 y2 w9 w7
                        ·rcases splitMultiple53 hkpe (by decide) (77) with m3|m3
                         ·exact False.elim (FQ.f7 _k4 5 high.eq y0 wax0 y3 y5 w7 m3)
                         ·rcases splitMultiple53 h.hd (by decide) (23) with m0|m0
                          ·exact FQ.g16 _k15 9 Q2 n9 Q4 J1 J0 ut lm high.w5 y0 wax0 wax1 wax2 y1 y2 m3 m0
                          ·rcases splitMultiple53 hgap (by decide) (64) with t7|t7
                           ·exact FQ.g16 _k15 10 Q2 Q4 J1 J0 ut lm high.eq y0 wax0 wax1 wax2 y1 y2 y5 m0 t7
                           ·rcases splitMultiple53 hkpe (by decide) (81) with w1|w1
                            ·exact False.elim (FQ.f7 _k4 6 high.eq y0 wax0 y3 y5 t7 w1)
                            ·rcases splitMultiple53 h.hd (by decide) (24) with w3|w3
                             ·exact False.elim (FQ.f6 _k3 1 n9 wax0 t7 w1 w3)
                             ·rcases step53 w (533) with t8|t8
                              ·exact FQ.g16 _k15 11 Q2 n9 Q4 Q6 J1 J0 ut hg high.eq wax0 wax1 wax2 y1 y2 w3 t8
                              ·rcases splitMultiple53 h.hd (by decide) (25) with t9|t9
                               ·exact FQ.g16 _k15 12 Q2 n9 Q4 J1 J0 ut lm high.eq y0 wax0 wax1 wax2 y1 y2 t8 t9
                               ·rcases splitMultiple53 hkpe (by decide) (87) with t6|t6
                                ·exact False.elim (FQ.f7 _k4 7 high.eq y0 wax0 y3 y5 t9 t6)
                                ·rcases splitMultiple53 h.hd (by decide) (26) with w8|w8
                                 ·exact FQ.g16 _k15 13 Q2 n9 Q4 J1 J0 ut lm high.w5 y0 wax0 wax1 wax2 y1 y2 t6 w8
                                 ·rcases splitMultiple53 hkpe (by decide) (90) with w4|w4
                                  ·exact False.elim (FQ.f7 _k4 8 high.eq y0 wax0 y3 y5 w8 w4)
                                  ·exact FQ.g16 _k15 14 Q2 Q4 J1 J0 ut lm high.eq y0 wax0 wax1 wax2 y1 y2 y3 y5 w4
                    ·exact FQ.g16 _k15 15 Q2 Q4 J1 J0 ut lm high.eq y0 wax0 wax1 wax2 y1 y2 y5 w6 t5
             ·exact FQ.g16 _k16 0 Q2 Q4 J1 J0 ut lm high.eq y0 wax0 wax1 wax2 y1 y2 y5 y9 t1
           ·exact FQ.g15 _k10 8 Q2 Q4 J1 J0 ut high.w5 y0 wax0 wax1 wax2 y1 y2 y5 y6 y8
      ·exact False.elim (FQ.f7 _k4 9 n9 Q6 lm high.eq high.w2 m1 y3)
     ·exact False.elim (FQ.f6 _k3 2 n9 Q4 high.w2 x5 y2 x3)
    ·exact FQ.g16 _k16 1 Q2 Q4 J1 J0 ut hmin ie lm high.eq y0 wax0 wax1 wax2 y1 m1 x5
    ·exact FQ.g16 _k16 1 Q2 Q4 J1 J0 ut hmin ie lm high.eq y0 wax0 wax1 wax2 y1 m1 x5
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨y1,m1⟩|⟨y1,m1,x5,x9⟩|⟨y1,m1,x5,x9⟩|⟨y1,m1,x5,x9,u5⟩|⟨y1,m1,x5,x9,u5⟩
     ·rcases h.vCases with y2|⟨y2,x3,x7,u0,u1,u2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with y3|y3
       ·exact FQ.g16 _k16 2 Q2 Q3 Q4 J1 J0 av hmin lm high.eq high.w5 y0 wax0 y7 y1 y2 y3
       ·rcases h.cash67 with t3|⟨t3,m5⟩
        ·exact False.elim (FQ.f1 _k0 0 y1 t3)
        ·rcases splitMultiple53 hgre (by decide) (1) with y5|y5
         ·rcases step53 e (0) with y4|y4
          ·exact FQ.g16 _k16 3 Q2 Q3 Q4 J1 J0 av hmin lm high.eq high.w2 y0 wax0 y7 y2 y3 y4
          ·rcases h.uCases with y6|⟨y6,u9,u6,k2,k3⟩
           ·rcases step53 w (341) with y8|y8
            ·exact FQ.g16 _k16 4 Q2 Q3 n9 Q4 Q6 J1 J0 hmin hg high.eq wax0 y7 y2 y3 y6 y8
            ·rcases splitMultiple53 h.hd (by decide) (16) with y9|y9
             ·exact FQ.g16 _k16 5 Q2 Q3 n9 Q4 J1 J0 lm high.eq y0 wax0 y7 y2 y3 y6 y8 y9
             ·rcases splitMultiple53 hkpe (by decide) (74) with t1|t1
              ·exact False.elim (FQ.f7 _k4 10 high.eq y0 wax0 y5 y4 y9 t1)
              ·rcases splitMultiple53 h.hd (by decide) (17) with m8|m8
               ·exact FQ.g16 _k16 6 Q2 Q3 n9 Q4 J1 J0 lm high.eq y0 wax0 y7 y2 y3 y6 t1 m8
               ·rcases splitMultiple53 hrp (by decide) (-49) with m9|m9
                ·rcases splitMultiple53 h.hd (by decide) (18) with m6|m6
                 ·exact False.elim (FQ.f6 _k3 3 high.eq y0 y5 m9 m6)
                 ·rcases step53 w (405) with x0|x0
                  ·exact FQ.g16 _k16 7 Q2 Q3 n9 Q4 Q6 J1 J0 hg high.eq wax0 y7 y2 y3 y6 m6 x0
                  ·rcases splitMultiple53 h.hd (by decide) (19) with m7|m7
                   ·exact FQ.g16 _k16 8 Q2 Q3 n9 Q4 J1 J0 lm high.eq y0 wax0 y7 y2 y3 y6 x0 m7
                   ·rcases splitMultiple53 hrp (by decide) (-54) with w6|w6
                    ·rcases splitMultiple53 h.hd (by decide) (20) with t5|t5
                     ·exact False.elim (FQ.f6 _k3 4 high.eq y0 y5 w6 t5)
                     ·rcases splitMultiple53 hkpe (by decide) (91) with m2|m2
                      ·exact False.elim (FQ.f7 _k4 11 high.eq y0 wax0 y5 y4 t5 m2)
                      ·rcases splitMultiple53 hgap (by decide) (56) with w0|w0
                       ·exact FQ.g16 _k16 9 Q2 Q3 n9 Q4 J1 J0 lm high.eq y0 wax0 y7 y2 y3 y6 m2 w0
                       ·rcases splitMultiple53 h.hd (by decide) (21) with w9|w9
                        ·exact False.elim (FQ.f6 _k3 5 high.eq y0 y5 w0 w9)
                        ·rcases step53 k (381) with w7|w7
                         ·exact FQ.g16 _k16 10 Q2 Q3 J1 J0 lm high.eq y0 wax0 y7 y2 y3 y5 y4 y6 w9 w7
                         ·rcases splitMultiple53 h.hd (by decide) (22) with m3|m3
                          ·exact FQ.g16 _k16 11 Q2 Q3 n9 Q4 Q6 J1 J0 high.eq y0 eq7 y7 y2 y3 y6 w7 m3
                          ·rcases splitMultiple53 hkpe (by decide) (100) with m0|m0
                           ·exact False.elim (FQ.f7 _k4 12 high.eq y0 wax0 y5 y4 m3 m0)
                           ·rcases splitMultiple53 h.hd (by decide) (23) with t7|t7
                            ·exact FQ.g16 _k16 12 Q2 Q3 n9 Q4 J1 J0 lm high.w5 y0 wax0 y7 y2 y3 y6 m0 t7
                            ·rcases splitMultiple53 hgap (by decide) (64) with w1|w1
                             ·exact FQ.g16 _k16 13 Q2 Q3 Q4 J1 J0 lm high.eq y0 wax0 y7 y2 y3 y4 y6 t7 w1
                             ·rcases splitMultiple53 h.hd (by decide) (24) with w3|w3
                              ·exact False.elim (FQ.f6 _k3 6 high.eq y0 y5 w1 w3)
                              ·rcases step53 k (433) with t8|t8
                               ·exact FQ.g16 _k16 14 Q2 Q3 J1 J0 lm high.eq y0 wax0 y7 y2 y3 y5 y4 y6 w3 t8
                               ·rcases splitMultiple53 h.hd (by decide) (25) with t9|t9
                                ·exact FQ.g16 _k16 15 Q2 Q3 n9 Q4 Q6 J1 J0 high.eq y0 eq7 y7 y2 y3 y6 t8 t9
                                ·rcases splitMultiple53 hkpe (by decide) (113) with t6|t6
                                 ·exact False.elim (FQ.f7 _k4 13 high.eq y0 wax0 y5 y4 t9 t6)
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with w8|w8
                                  ·exact FQ.g16 _k17 0 Q2 Q3 n9 Q4 J1 J0 lm high.w5 y0 wax0 y7 y2 y3 y6 t6 w8
                                  ·rcases splitMultiple53 hgap (by decide) (72) with w4|w4
                                   ·exact FQ.g16 _k17 1 Q2 Q3 Q4 J1 J0 lm high.eq y0 wax0 y7 y2 y3 y4 y6 w8 w4
                                   ·exact FQ.g16 _k17 2 Q2 Q3 Q4 J1 J0 lm high.eq y0 wax0 y7 y2 y3 y5 y4 y6 w4
                    ·exact FQ.g15 _k10 9 Q2 Q3 Q4 J1 J0 high.w5 y0 wax0 y7 y2 y3 y4 y6 m7 w6
                ·exact FQ.g16 _k17 3 Q2 Q3 Q4 J1 J0 lm high.eq y0 wax0 y7 y2 y3 y4 y6 m8 m9
           ·exact FQ.g16 _k17 4 Q2 Q3 n9 Q4 J1 J0 um hmin lm high.eq y0 wax0 y7 y2 y3 u6
         ·exact FQ.g16 _k17 5 Q2 Q3 n9 Q0 Q6 J1 J0 av hmin high.eq high.w2 y0 wax0 y7 y3 y5
      ·exact False.elim (FQ.f1 _k0 0 y1 u1)
     ·rcases h.vCases with y2|⟨y2,x3,x7,u0,u1,u2⟩
      ·rcases step53 e (0) with y3|y3
       ·exact FQ.g16 _k17 6 Q2 Q3 Q4 Q0 J1 J0 ut hmin high.eq high.w2 y0 wax0 y7 y1 m1 y3
       ·exact FQ.g16 _k17 7 Q2 Q3 Q4 Q6 J1 J0 ut hmin high.eq y0 wax0 y7 y1 x5 y2 y3
      ·exact FQ.g16 _k17 8 Q3 n9 Q4 J1 J0 n4 cm hmin high.eq high.w2 y0 wax0 y7 y2 x3 u2
     ·rcases h.vCases with y2|⟨y2,x3,x7,u0,u1,u2⟩
      ·rcases splitMultiple53 hgre (by decide) (1) with y3|y3
       ·rcases step53 p (2108) with t3|t3
        ·rcases step53 k (277) with y5|y5
         ·exact False.elim (FQ.f9 _k6 6 n9 hmin lm high.eq y0 wax0 m1 y2 y5)
         ·rcases splitMultiple53 h.hd (by decide) (16) with y4|y4
          ·exact FQ.g17 _k24 6 Q2 Q3 n9 Q4 J1 J0 ut high.eq y0 eq7 y7 y1 x9 y2 t3 y5 y4
          ·exact FQ.g17 _k24 7 Q2 Q3 n9 J1 J0 ut high.eq high.w5 y0 wax0 y7 y1 m1 x9 y2 t3 y4
        ·rcases step53 e (0) with y5|y5
         ·exact False.elim (FQ.f3 _k1 0 Q4 m1 y2 y5)
         ·rcases step53 k (277) with y4|y4
          ·exact False.elim (FQ.f9 _k6 6 n9 hmin lm high.eq y0 wax0 m1 y2 y4)
          ·rcases splitMultiple53 h.hd (by decide) (16) with y6|y6
           ·exact FQ.g16 _k17 9 Q2 Q3 n9 Q4 Q6 J1 J0 ut high.eq y0 eq7 y7 y1 y2 y4 y6
           ·rcases splitMultiple53 hkpe (by decide) (74) with y8|y8
            ·exact False.elim (FQ.f7 _k4 10 high.eq y0 wax0 y3 y5 y6 y8)
            ·rcases splitMultiple53 h.hd (by decide) (17) with y9|y9
             ·exact FQ.g16 _k17 10 Q2 Q3 n9 Q4 J1 J0 ut lm high.eq y0 wax0 y7 y1 y2 y8 y9
             ·rcases splitMultiple53 hrp (by decide) (-49) with t1|t1
              ·rcases splitMultiple53 h.hd (by decide) (18) with m8|m8
               ·exact False.elim (FQ.f6 _k3 3 high.eq y0 y3 t1 m8)
               ·rcases step53 w (405) with m9|m9
                ·exact FQ.g16 _k17 11 Q2 Q3 n9 Q4 Q6 J1 J0 ut hg high.eq wax0 y7 y1 y2 m8 m9
                ·rcases splitMultiple53 h.hd (by decide) (19) with m6|m6
                 ·exact FQ.g16 _k17 12 Q2 Q3 n9 Q4 J1 J0 ut lm high.eq y0 wax0 y7 y1 y2 m9 m6
                 ·rcases splitMultiple53 hrp (by decide) (-54) with x0|x0
                  ·rcases splitMultiple53 h.hd (by decide) (20) with m7|m7
                   ·exact False.elim (FQ.f6 _k3 4 high.eq y0 y3 x0 m7)
                   ·rcases splitMultiple53 hkpe (by decide) (91) with w6|w6
                    ·exact False.elim (FQ.f7 _k4 11 high.eq y0 wax0 y3 y5 m7 w6)
                    ·rcases splitMultiple53 hgap (by decide) (56) with t5|t5
                     ·exact FQ.g16 _k17 13 Q2 Q3 n9 Q4 J1 J0 ut lm high.eq y0 wax0 y7 y1 y2 w6 t5
                     ·rcases splitMultiple53 h.hd (by decide) (21) with m2|m2
                      ·exact False.elim (FQ.f6 _k3 5 high.eq y0 y3 t5 m2)
                      ·rcases step53 k (381) with w0|w0
                       ·exact False.elim (FQ.f9 _k6 7 n9 lm high.eq y0 wax0 m1 y2 m2 w0)
                       ·rcases splitMultiple53 h.hd (by decide) (22) with w9|w9
                        ·exact FQ.g16 _k17 14 Q2 Q3 n9 Q4 Q6 J1 J0 ut high.eq y0 eq7 y7 y1 y2 w0 w9
                        ·rcases splitMultiple53 hkpe (by decide) (100) with w7|w7
                         ·exact False.elim (FQ.f7 _k4 12 high.eq y0 wax0 y3 y5 w9 w7)
                         ·rcases splitMultiple53 h.hd (by decide) (23) with m3|m3
                          ·exact FQ.g16 _k17 15 Q2 Q3 n9 Q4 J1 J0 ut lm high.w5 y0 wax0 y7 y1 y2 w7 m3
                          ·rcases splitMultiple53 hgap (by decide) (64) with m0|m0
                           ·exact FQ.g16 _k18 0 Q2 Q3 Q4 J1 J0 ut lm high.eq y0 wax0 y7 y1 y2 y5 m3 m0
                           ·rcases splitMultiple53 h.hd (by decide) (24) with t7|t7
                            ·exact False.elim (FQ.f6 _k3 6 high.eq y0 y3 m0 t7)
                            ·rcases step53 k (433) with w1|w1
                             ·exact False.elim (FQ.f9 _k6 8 n9 lm high.eq y0 wax0 m1 y2 t7 w1)
                             ·rcases splitMultiple53 h.hd (by decide) (25) with w3|w3
                              ·exact FQ.g16 _k18 1 Q2 Q3 n9 Q4 Q6 J1 J0 ut high.eq y0 eq7 y7 y1 y2 w1 w3
                              ·rcases splitMultiple53 hkpe (by decide) (113) with t8|t8
                               ·exact False.elim (FQ.f7 _k4 13 high.eq y0 wax0 y3 y5 w3 t8)
                               ·rcases splitMultiple53 h.hd (by decide) (26) with t9|t9
                                ·exact FQ.g16 _k18 2 Q2 Q3 n9 Q4 J1 J0 ut lm high.w5 y0 wax0 y7 y1 y2 t8 t9
                                ·rcases splitMultiple53 hgap (by decide) (72) with t6|t6
                                 ·exact FQ.g16 _k18 3 Q2 Q3 Q4 J1 J0 ut lm high.eq y0 wax0 y7 y1 y2 y5 t9 t6
                                 ·exact FQ.g16 _k18 4 Q2 Q3 Q4 J1 J0 ut lm high.eq y0 wax0 y7 y1 y2 y3 y5 t6
                  ·exact FQ.g15 _k10 10 Q2 Q3 Q4 J1 J0 ut high.w5 y0 wax0 y7 y1 y2 y5 m6 x0
              ·exact FQ.g16 _k18 5 Q2 Q3 Q4 J1 J0 ut lm high.eq y0 wax0 y7 y1 y2 y5 y9 t1
       ·exact False.elim (FQ.f7 _k4 9 n9 Q6 lm high.eq high.w2 m1 y3)
      ·exact False.elim (FQ.f6 _k3 2 n9 Q4 high.w2 x5 y2 x3)
     ·exact FQ.g16 _k18 6 Q2 Q3 Q4 J1 J0 ut hmin ie lm high.eq y0 wax0 y7 y1 m1 x5
     ·exact FQ.g16 _k18 6 Q2 Q3 Q4 J1 J0 ut hmin ie lm high.eq y0 wax0 y7 y1 m1 x5
    ·exact FQ.g16 _k18 7 Q2 Q3 n9 Q4 J1 J0 ut uv av hmin lm high.eq high.w2 y0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 y0 with y1|⟨y1,m1⟩|y1
   ·exact FQ.g16 _k18 8 Q3 n9 Q4 Q0 J2 J3 J0 ut av hmin la high.eq y0 t0 y y1
   ·exact FQ.g16 _k18 9 n9 Q4 Q0 J2 J3 J0 ut av hmin la high.eq y0 t0 y y1 m1
   ·rcases h.mains60 high with ⟨y2,x3⟩|⟨y2,x3,x7,u0⟩|⟨y2,x3,x7,u0⟩|⟨y2,x3,x7,u0,u1⟩|⟨y2,x3,x7,u0,u1⟩
    ·rcases h.vCases with y3|⟨y3,u3,u7,k0,u8,k1⟩
     ·rcases splitGap53 h.modT (by decide) (0) with t3|t3
      ·exact FQ.g16 _k18 10 Q3 Q4 J1 J0 av hmin lm high.eq high.w5 y0 t0 y y1 y2 y3 t3
      ·rcases h.cash67 with y5|⟨y5,x8⟩
       ·exact False.elim (FQ.f1 _k0 0 y2 y5)
       ·rcases step53 r (341) with y4|y4
        ·exact FQ.g16 _k18 11 Q3 n9 Q0 J1 J0 un av hmin lm high.w2 y0 t0 y y1 t3 y4
        ·rcases splitMultiple53 h.hd (by decide) (16) with y6|y6
         ·rcases h.uCases with y8|⟨y8,p8,p0,p9,n0⟩
          ·exact FQ.g16 _k18 12 Q3 n9 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 t3 y4 y6 y8
          ·exact FQ.g16 _k18 13 Q3 n9 Q4 J1 J0 um hmin lm high.w5 y0 t0 y y1 y3 t3 p0
         ·rcases splitMultiple53 hgre (by decide) (1) with y8|y8
          ·rcases step53 e (0) with y9|y9
           ·exact FQ.g16 _k18 14 Q3 Q4 J1 J0 av lm high.eq high.w2 y0 t0 y y1 y3 t3 y6 y9
           ·rcases h.uCases with t1|⟨t1,n1,p1,n2,n3⟩
            ·rcases step53 k (385) with m8|m8
             ·exact FQ.g16 _k18 15 Q3 J1 J0 lm high.eq y0 t0 y y1 y3 t3 y6 y8 y9 t1 m8
             ·rcases splitMultiple53 h.hd (by decide) (17) with m9|m9
              ·exact FQ.g16 _k19 0 Q3 Q4 J1 J0 lm high.eq y0 t0 y y3 t3 y8 y9 t1 m8 m9
              ·rcases splitMultiple53 hgap (by decide) (96) with m6|m6
               ·exact FQ.g16 _k19 1 Q3 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 t3 y9 t1 m9 m6
               ·rcases splitMultiple53 h.hd (by decide) (18) with x0|x0
                ·exact False.elim (FQ.f6 _k3 7 high.eq y0 y8 m6 x0)
                ·rcases splitMultiple53 hgap (by decide) (101) with m7|m7
                 ·exact FQ.g16 _k19 2 Q3 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 t3 y9 t1 x0 m7
                 ·rcases splitMultiple53 h.hd (by decide) (19) with w6|w6
                  ·exact False.elim (FQ.f6 _k3 8 high.eq y0 y8 m7 w6)
                  ·rcases step53 p (1042) with t5|t5
                   ·rcases step53 k (453) with m2|m2
                    ·exact FQ.g16 _k19 3 Q3 J1 J0 lm high.eq y0 t0 y y1 y3 t3 y8 y9 t1 w6 m2
                    ·rcases splitMultiple53 h.hd (by decide) (20) with w0|w0
                     ·exact FQ.g17 _k24 8 Q3 Q4 J1 J0 lm high.eq y0 t0 y y3 x8 y8 y9 t1 t5 m2 w0
                     ·rcases splitMultiple53 hkpe (by decide) (119) with w9|w9
                      ·exact False.elim (FQ.f7 _k4 14 high.eq y0 y1 y8 y9 w0 w9)
                      ·rcases splitMultiple53 h.hd (by decide) (21) with w7|w7
                       ·exact FQ.g17 _k24 9 Q3 n9 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 x8 t1 t5 w9 w7
                       ·rcases splitMultiple53 hgap (by decide) (117) with m3|m3
                        ·exact FQ.g17 _k24 10 Q3 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 x8 y9 t1 t5 w7 m3
                        ·rcases splitMultiple53 h.hd (by decide) (22) with m0|m0
                         ·exact False.elim (FQ.f6 _k3 9 high.eq y0 y8 m3 m0)
                         ·rcases step53 k (521) with t7|t7
                          ·exact FQ.g17 _k24 11 Q3 J1 J0 lm high.eq y0 t0 y y1 y3 x8 y8 y9 t1 t5 m0 t7
                          ·rcases splitMultiple53 h.hd (by decide) (23) with w1|w1
                           ·exact FQ.g17 _k24 12 Q3 Q4 J1 J0 lm high.eq y0 t0 y y3 x8 y8 y9 t1 t5 t7 w1
                           ·rcases splitMultiple53 hkpe (by decide) (136) with w3|w3
                            ·exact False.elim (FQ.f7 _k4 15 high.eq y0 y1 y8 y9 w1 w3)
                            ·rcases splitMultiple53 h.hd (by decide) (24) with t8|t8
                             ·exact FQ.g17 _k24 13 Q3 n9 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 x8 t1 t5 w3 t8
                             ·rcases splitMultiple53 hrp (by decide) (-134) with t9|t9
                              ·rcases splitMultiple53 h.hd (by decide) (25) with t6|t6
                               ·exact False.elim (FQ.f6 _k3 10 high.eq y0 y8 t9 t6)
                               ·rcases step53 k (589) with w8|w8
                                ·exact FQ.g17 _k24 14 Q3 J1 J0 lm high.eq y0 t0 y y1 y3 x8 y8 y9 t1 t5 t6 w8
                                ·rcases splitMultiple53 h.hd (by decide) (26) with w4|w4
                                 ·exact FQ.g17 _k24 15 Q3 Q4 J1 J0 lm high.eq y0 t0 y y3 x8 y8 y9 t1 t5 w8 w4
                                 ·rcases splitMultiple53 hrp (by decide) (-145) with m4|m4
                                  ·rcases splitMultiple53 h.hd (by decide) (27) with x1|x1
                                   ·exact False.elim (FQ.f6 _k3 11 high.eq y0 y8 m4 x1)
                                   ·rcases splitMultiple53 hrp (by decide) (-150) with x2|x2
                                    ·rcases splitMultiple53 h.hd (by decide) (28) with x4|x4
                                     ·exact False.elim (FQ.f6 _k3 12 high.eq y0 y8 x2 x4)
                                     ·exact FQ.g17 _k25 0 Q3 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 x8 y8 y9 t1 t5 x4
                                    ·exact FQ.g17 _k25 1 Q3 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 x8 y9 t1 t5 x1 x2
                                  ·exact FQ.g17 _k25 2 Q3 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 x8 y9 t1 t5 w4 m4
                              ·exact FQ.g17 _k25 3 Q3 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 x8 y9 t1 t5 t8 t9
                   ·rcases step53 k (453) with m2|m2
                    ·exact FQ.g16 _k19 3 Q3 J1 J0 lm high.eq y0 t0 y y1 y3 t3 y8 y9 t1 w6 m2
                    ·rcases splitMultiple53 h.hd (by decide) (20) with w0|w0
                     ·exact FQ.g16 _k19 4 Q3 Q4 J1 J0 lm high.eq y0 t0 y y3 t3 y8 y9 t1 m2 w0
                     ·rcases splitMultiple53 hkpe (by decide) (119) with w9|w9
                      ·exact False.elim (FQ.f7 _k4 14 high.eq y0 y1 y8 y9 w0 w9)
                      ·rcases splitMultiple53 h.hd (by decide) (21) with w7|w7
                       ·exact FQ.g16 _k19 5 Q3 n9 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 t3 t1 w9 w7
                       ·rcases splitMultiple53 hgap (by decide) (117) with m3|m3
                        ·exact FQ.g16 _k19 6 Q3 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 t3 y9 t1 w7 m3
                        ·rcases splitMultiple53 h.hd (by decide) (22) with m0|m0
                         ·exact False.elim (FQ.f6 _k3 9 high.eq y0 y8 m3 m0)
                         ·rcases step53 k (521) with t7|t7
                          ·exact FQ.g16 _k19 7 Q3 J1 J0 lm high.eq y0 t0 y y1 y3 t3 y8 y9 t1 m0 t7
                          ·rcases splitMultiple53 h.hd (by decide) (23) with w1|w1
                           ·exact FQ.g16 _k19 8 Q3 Q4 J1 J0 lm high.eq y0 t0 y y3 t3 y8 y9 t1 t7 w1
                           ·rcases splitMultiple53 hkpe (by decide) (136) with w3|w3
                            ·exact False.elim (FQ.f7 _k4 15 high.eq y0 y1 y8 y9 w1 w3)
                            ·rcases splitMultiple53 h.hd (by decide) (24) with t8|t8
                             ·exact FQ.g16 _k19 9 Q3 n9 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 t3 t1 w3 t8
                             ·rcases splitMultiple53 hrp (by decide) (-134) with t9|t9
                              ·rcases splitMultiple53 h.hd (by decide) (25) with t6|t6
                               ·exact False.elim (FQ.f6 _k3 10 high.eq y0 y8 t9 t6)
                               ·rcases step53 p (1362) with w8|w8
                                ·rcases step53 k (589) with w4|w4
                                 ·exact FQ.g16 _k19 10 Q3 J1 J0 lm high.eq y0 t0 y y1 y3 t3 y8 y9 t1 t6 w4
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with m4|m4
                                  ·exact FQ.g17 _k25 4 Q3 Q4 J1 J0 lm high.eq y0 t0 y y3 x8 y8 y9 t1 w8 w4 m4
                                  ·rcases splitMultiple53 hrp (by decide) (-145) with x1|x1
                                   ·rcases splitMultiple53 h.hd (by decide) (27) with x2|x2
                                    ·exact False.elim (FQ.f6 _k3 11 high.eq y0 y8 x1 x2)
                                    ·rcases splitMultiple53 hrp (by decide) (-150) with x4|x4
                                     ·rcases splitMultiple53 h.hd (by decide) (28) with x6|x6
                                      ·exact False.elim (FQ.f6 _k3 12 high.eq y0 y8 x4 x6)
                                      ·exact FQ.g17 _k25 5 Q3 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 x8 y8 y9 t1 w8 x6
                                     ·exact FQ.g17 _k25 6 Q3 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 x8 y9 t1 w8 x2 x4
                                   ·exact FQ.g17 _k25 7 Q3 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 x8 y9 t1 w8 m4 x1
                                ·rcases step53 k (589) with w4|w4
                                 ·exact FQ.g16 _k19 10 Q3 J1 J0 lm high.eq y0 t0 y y1 y3 t3 y8 y9 t1 t6 w4
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with m4|m4
                                  ·exact FQ.g16 _k19 11 Q3 Q4 J1 J0 lm high.eq y0 t0 y y3 t3 y8 y9 t1 w4 m4
                                  ·rcases splitMultiple53 hrp (by decide) (-145) with x1|x1
                                   ·rcases splitMultiple53 h.hd (by decide) (27) with x2|x2
                                    ·exact False.elim (FQ.f6 _k3 11 high.eq y0 y8 x1 x2)
                                    ·rcases splitMultiple53 hrp (by decide) (-150) with x4|x4
                                     ·rcases splitMultiple53 h.hd (by decide) (28) with x6|x6
                                      ·exact False.elim (FQ.f6 _k3 12 high.eq y0 y8 x4 x6)
                                      ·exact FQ.g16 _k19 12 Q3 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 t3 y8 y9 t1 x6
                                     ·exact FQ.g16 _k19 13 Q3 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 t3 y9 t1 x2 x4
                                   ·exact FQ.g16 _k19 14 Q3 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 t3 y9 t1 m4 x1
                              ·exact FQ.g16 _k19 15 Q3 Q4 J1 J0 lm high.eq y0 t0 y y1 y3 t3 y9 t1 t8 t9
            ·exact FQ.g16 _k20 0 Q3 n9 Q4 J1 J0 um lm high.eq y0 t0 y y1 y3 t3 y6 p1
          ·exact FQ.g16 _k20 1 Q3 n9 Q6 J1 J0 av lm high.eq y0 t0 y y1 y3 t3 y6 y8
     ·exact False.elim (FQ.f1 _k0 0 y2 u8)
    ·rcases h.vCases with y3|⟨y3,u3,u7,k0,u8,k1⟩
     ·rcases splitMultiple53 hrp (by decide) (-86) with t3|t3
      ·rcases splitMultiple53 hkpe (by decide) (91) with y5|y5
       ·exact FQ.g16 _k20 2 Q3 n9 Q0 Q6 J1 J0 ut lm high.w2 y0 t0 y y1 y2 t3 y5
       ·rcases splitMultiple53 hrp (by decide) (-87) with y4|y4
        ·rcases splitMultiple53 hkpe (by decide) (92) with y6|y6
         ·exact False.elim (FQ.f9 _k6 9 n9 Q0 Q1 Q6 lm y0 y1 x3 y4 y6)
         ·rcases splitMultiple53 hrp (by decide) (-88) with y8|y8
          ·rcases splitMultiple53 h.hd (by decide) (16) with y9|y9
           ·exact False.elim (FQ.f7 _k5 0 n9 Q0 Q1 Q6 lm y0 y8 y9)
           ·rcases step53 e (0) with t1|t1
            ·exact FQ.g16 _k20 3 Q3 Q4 Q0 J1 J0 ut high.eq high.w2 y0 t0 y y1 y2 x3 y9 t1
            ·exact FQ.g16 _k20 4 Q3 Q4 Q6 J1 J0 ut high.eq y0 t0 y y1 y2 x7 y3 y9 t1
          ·exact FQ.g16 _k20 5 Q3 Q4 J1 J0 ut high.eq y0 t0 y y1 y2 x3 x7 y3 y6 y8
        ·exact FQ.g16 _k20 6 Q3 Q4 J1 J0 ut high.eq y0 t0 y y1 y2 x3 x7 y3 y5 y4
      ·exact FQ.g16 _k20 7 Q3 Q4 J1 J0 ut hmin high.eq y0 t0 y y1 y2 x3 x7 y3 t3
     ·exact FQ.g16 _k20 8 Q3 n9 Q4 J1 J0 n4 hmin high.eq high.w2 y0 t0 y y1 y3 u3 k1
    ·rcases h.vCases with y3|⟨y3,u3,u7,k0,u8,k1⟩
     ·rcases step53 r (341) with t3|t3
      ·exact False.elim (FQ.f7 _k5 1 n9 Q6 hmin lm y0 x3 y3 t3)
      ·rcases splitMultiple53 h.hd (by decide) (16) with y5|y5
       ·exact FQ.g16 _k20 9 Q3 n9 Q4 J1 J0 ut lm high.eq y0 t0 y y1 y2 y3 t3 y5
       ·rcases splitMultiple53 hgre (by decide) (1) with y4|y4
        ·rcases step53 p (428) with y6|y6
         ·rcases step53 k (385) with y8|y8
          ·exact False.elim (FQ.f9 _k6 10 n9 lm high.eq y0 y1 x3 y3 y5 y8)
          ·rcases splitMultiple53 h.hd (by decide) (17) with y9|y9
           ·exact FQ.g17 _k25 8 Q3 n9 Q4 J1 J0 ut lm high.eq y0 t0 y y2 u0 y3 y6 y8 y9
           ·exact FQ.g17 _k25 9 Q3 n9 Q4 J1 J0 ut lm high.eq y0 t0 y y1 y2 u0 y3 y6 y9
         ·rcases step53 e (0) with y8|y8
          ·exact False.elim (FQ.f3 _k1 0 Q4 x3 y3 y8)
          ·rcases step53 k (385) with y9|y9
           ·exact False.elim (FQ.f9 _k6 10 n9 lm high.eq y0 y1 x3 y3 y5 y9)
           ·rcases splitMultiple53 h.hd (by decide) (17) with t1|t1
            ·exact FQ.g16 _k20 10 Q3 Q4 J1 J0 ut lm high.eq y0 t0 y y2 y3 y4 y8 y9 t1
            ·rcases splitMultiple53 hgap (by decide) (96) with m8|m8
             ·exact FQ.g16 _k20 11 Q3 Q4 J1 J0 ut lm high.eq y0 t0 y y1 y2 y3 y8 t1 m8
             ·rcases splitMultiple53 h.hd (by decide) (18) with m9|m9
              ·exact False.elim (FQ.f6 _k3 7 high.eq y0 y4 m8 m9)
              ·rcases splitMultiple53 hgap (by decide) (101) with m6|m6
               ·exact FQ.g16 _k20 12 Q3 Q4 J1 J0 ut lm high.eq y0 t0 y y1 y2 y3 y8 m9 m6
               ·rcases splitMultiple53 h.hd (by decide) (19) with x0|x0
                ·exact False.elim (FQ.f6 _k3 8 high.eq y0 y4 m6 x0)
                ·rcases step53 k (453) with m7|m7
                 ·exact False.elim (FQ.f9 _k6 11 n9 lm high.eq y0 y1 x3 y3 x0 m7)
                 ·rcases splitMultiple53 h.hd (by decide) (20) with w6|w6
                  ·exact FQ.g16 _k20 13 Q3 Q4 J1 J0 ut lm high.eq y0 t0 y y2 y3 y4 y8 m7 w6
                  ·rcases splitMultiple53 hkpe (by decide) (119) with t5|t5
                   ·exact False.elim (FQ.f7 _k4 14 high.eq y0 y1 y4 y8 w6 t5)
                   ·rcases splitMultiple53 h.hd (by decide) (21) with m2|m2
                    ·exact FQ.g16 _k20 14 Q3 n9 Q4 J1 J0 ut lm high.eq y0 t0 y y1 y2 y3 t5 m2
                    ·rcases splitMultiple53 hgap (by decide) (117) with w0|w0
                     ·exact FQ.g16 _k20 15 Q3 Q4 J1 J0 ut lm high.eq y0 t0 y y1 y2 y3 y8 m2 w0
                     ·rcases splitMultiple53 h.hd (by decide) (22) with w9|w9
                      ·exact False.elim (FQ.f6 _k3 9 high.eq y0 y4 w0 w9)
                      ·rcases step53 k (521) with w7|w7
                       ·exact False.elim (FQ.f9 _k6 12 n9 lm high.eq y0 y1 x3 y3 w9 w7)
                       ·rcases splitMultiple53 h.hd (by decide) (23) with m3|m3
                        ·exact FQ.g16 _k21 0 Q3 Q4 J1 J0 ut lm high.eq y0 t0 y y2 y3 y4 y8 w7 m3
                        ·rcases splitMultiple53 hkpe (by decide) (136) with m0|m0
                         ·exact False.elim (FQ.f7 _k4 15 high.eq y0 y1 y4 y8 m3 m0)
                         ·rcases splitMultiple53 h.hd (by decide) (24) with t7|t7
                          ·exact FQ.g16 _k21 1 Q3 n9 Q4 J1 J0 ut lm high.eq y0 t0 y y1 y2 y3 m0 t7
                          ·rcases splitMultiple53 hrp (by decide) (-134) with w1|w1
                           ·rcases splitMultiple53 h.hd (by decide) (25) with w3|w3
                            ·exact False.elim (FQ.f6 _k3 10 high.eq y0 y4 w1 w3)
                            ·rcases step53 k (589) with t8|t8
                             ·exact False.elim (FQ.f9 _k6 13 n9 lm high.eq y0 y1 x3 y3 w3 t8)
                             ·rcases splitMultiple53 h.hd (by decide) (26) with t9|t9
                              ·exact FQ.g16 _k21 2 Q3 Q4 J1 J0 ut lm high.eq y0 t0 y y2 y3 y4 y8 t8 t9
                              ·rcases splitMultiple53 hrp (by decide) (-145) with t6|t6
                               ·rcases splitMultiple53 h.hd (by decide) (27) with w8|w8
                                ·exact False.elim (FQ.f6 _k3 11 high.eq y0 y4 t6 w8)
                                ·rcases splitMultiple53 hrp (by decide) (-150) with w4|w4
                                 ·rcases splitMultiple53 h.hd (by decide) (28) with m4|m4
                                  ·exact False.elim (FQ.f6 _k3 12 high.eq y0 y4 w4 m4)
                                  ·exact FQ.g16 _k21 3 Q3 Q4 J1 J0 ut lm high.eq y0 t0 y y1 y2 y3 y4 y8 m4
                                 ·exact FQ.g16 _k21 4 Q3 Q4 J1 J0 ut lm high.eq y0 t0 y y1 y2 y3 y8 w8 w4
                               ·exact FQ.g16 _k21 5 Q3 Q4 J1 J0 ut lm high.eq y0 t0 y y1 y2 y3 y8 t9 t6
                           ·exact FQ.g16 _k21 6 Q3 Q4 J1 J0 ut lm high.eq y0 t0 y y1 y2 y3 y8 t7 w1
        ·exact False.elim (FQ.f7 _k4 9 n9 Q6 lm high.eq high.w2 x3 y4)
     ·exact False.elim (FQ.f6 _k3 2 n9 Q4 high.w2 x7 y3 u3)
    ·exact FQ.g16 _k21 7 Q3 Q4 J1 J0 ut hmin ie lm high.eq y0 t0 y y1 y2 x3 x7
    ·exact FQ.g16 _k21 7 Q3 Q4 J1 J0 ut hmin ie lm high.eq y0 t0 y y1 y2 x3 x7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 y0 with y1|⟨y1,m1,x5⟩|y1
   ·exact FQ.g16 _k21 8 Q3 n9 Q4 Q0 J2 J3 J0 ut av cm hmin la high.eq y0 y y1
   ·rcases h.vCases with y2|⟨y2,x3,x7,u0,u1,u2⟩
    ·rcases h.uCases with y3|⟨y3,u3,u7,k0,u8⟩
     ·exact FQ.g16 _k21 9 n9 Q4 J2 J0 n4 cm hmin lm la high.eq y0 y y1 m1 y2 y3
     ·exact FQ.g16 _k21 10 n9 Q4 Q0 J2 J3 J0 um cm hmin high.eq y0 y y1 m1 u3 u7
    ·exact FQ.g16 _k21 11 n9 Q4 J1 J0 n4 cm hmin high.eq high.w2 y0 y y1 m1 y2 x3 u2
   ·exact FQ.g16 _k21 12 Q3 n9 Q4 J1 J0 ut uv av cm hmin lm high.eq high.w2 y0 y y1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k21 13 Q3 n9 Q4 J2 J3 J0 ut av hmin lm la high.eq high.w2 y0 t0 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

import ProximityPrize.SubmissionBinaryLower.Narrow73
import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F744_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def oN:=m 4 (a (s v3 v4) v7)
def oO:=m 4 (a (s v0 v1) v2)
def oP:=m 2 (k 128)
def oQ:=a (a (a (a (a (a (a (m 21293781504 (s v0 v1)) (m 3481619456 v1)) (m (-55705911296) v2)) (m 14748901168 v3)) (m 13104054480 (s v4 v5))) (m (-25078588928) v6)) (m (-3770513616) (s v7 v5))) (m 5534756257 v8)
def oR:=a (a (a (a (a (a (a (m 7770415360 (s v0 v1)) (m 7770415360 v1)) (m (-23798785920) v2)) (m 6210230580 v3)) (m 5689162380 (s v4 v5))) (m (-11899392960) v6)) (m (-1560184780) (s v7 v5))) (m 2368665290 v8)
def oS:=a (a (a (a (a (a (a (a (m 618240 (s v0 v1)) (m 618240 v1)) (m (-1851520) v2)) (m 490580 v3)) (m 435180 (s v4 v5))) (m (-925760) v6)) (m (-127660) (s v7 v5))) (m 160995 v8)) (m 153760 v9)
def oT:=a (a (a (a (a (a (a (m 577280 (s v0 v1)) (m 577280 v1)) (m (-1786880) v2)) (m 461260 v3)) (m 432180 (s v4 v5))) (m (-893440) v6)) (m (-116020) (s v7 v5))) (m 187225 v8)
def oU:=m 3 (k 128)
def oV:=n (k 128)
def oW:=m (-4) (k 128)
def oX:=s v4 v6
def oY:=s (m 2 v1) v3
def oZ:=a z0 z1
def q0:=m (-2) (k 128)
def q1:=m 2 v10
def q2:=m 4 (k 128)
def q3:=s (a (m 3 v6) v2) (m 2 v0)
def q4:=m 4 v10
def q5:=m 5 (k 128)
def q6:=m (-6) (k 128)
def q7:=m (-3) (k 128)
def q8:=m 2 (k 70)
def q9:=s v0 v1
def qa:=a v4 v0
def qb:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def qc:=s (a (a (s (m 2 v1) v2) z1) v3) v4
def qd:=m 2 (a (k 69) z1)
def jA:=E v0 (k 128)
def jB:=L oP v0
def ik:=L (k 2) v0
def fM:=L v0 z0
def o4:=L v1 z0
def oa:=L (s v0 (m 2 v1)) (m 4 z0)
def ix:=L v1 z1
def oq:=L q9 (m 2 z0)
def oz:=L q9 (m 2 (k 64))
def oD:=L (a (k 129) z1) v0
def jC:=L q9 (m 2 (k 63))
def jK:=L (a (k 127) z1) v0
def iM:=E v0 oP
def fZ:=L v0 v1
def ii:=L v1 (k 129)
def iQ:=E v0 oU
def iU:=L q2 v0
def fH:=E (a q9 v2) z0
def eV:=E oO (k 128)
def gB:=L oP oO
def gW:=E oO oV
def gX:=L oO q0
def es:=E oO oP
def gC:=L oU oO
def im:=L oO oV
def g1:=L oO z0
def io:=L oO (k 128)
def ip:=L q5 oO
def f3:=L (m 7 (k 128)) oO
def fL:=E oO (m 0 (k 128))
def fN:=E oO (m 1 (k 128))
def ff:=E oO oU
def fg:=E oO q2
def fi:=E oO q5
def fk:=E oO (m 6 (k 128))
def fQ:=L (m 8 (k 128)) oO
def ir:=L (s v1 v2) q8
def it:=L v2 z1
def jj:=L (a (m 2 v0) v1) (a v2 v3)
def o2:=L (k 3) v1
def iw:=L v2 v3
def fR:=L (k 128) v0
def jo:=L v3 (k 129)
def jp:=E v0 z1
def o5:=E v1 z0
def o6:=L v0 (a v2 v3)
def o7:=L (s v4 v1) (m 2 (k 16))
def o8:=L (m 4 (a (s v2 v4) v3)) oV
def o9:=L (k 4) (s (m 2 v4) v2)
def jq:=E v1 z1
def ob:=E (m 4 (a (s v4 v3) v2)) oP
def hh:=L (k 4) (s (m 2 v0) v1)
def ea:=E v2 z1
def jr:=L (k 128) v3
def oc:=E v1 (s (a (m 2 v3) v2) v4)
def od:=L (a v4 z1) v1
def oe:=E (m 4 (a (s v0 v4) v1)) oP
def og:=L z0 (a (a v0 v1) v2)
def oh:=L (s v3 v4) (m 2 (k 15))
def q:=L z0 v5
def oi:=L (a (a v4 v2) v5) z1
def oj:=L (m 4 (a (s v0 v3) v1)) oV
def fS:=E (m 4 (a (s v1 v2) v3)) (k 128)
def ol:=L v4 z1
def om:=L (s v2 v4) q8
def oo:=L (k 4) oY
def hi:=E v5 z1
def js:=L (a (m 2 v0) v5) (a v3 v2)
def i:=L z0 v0
def op:=L qc (s (a (m 3 v3) v5) (m 2 v0))
def os:=L v2 (s (a (m 2 v1) v0) (m 4 v5))
def jt:=L v3 z1
def iy:=E v4 z1
def ot:=L v1 (s (a (m 2 v2) v3) (m 4 v0))
def ou:=L (s (a (a (s (m 2 v2) v1) z1) v4) v5) z0
def ov:=L (a v3 v0) v4
def ow:=L (s (a (a (s (m 2 v0) v1) z1) v2) v3) z0
def ox:=L v1 (s (a (m 2 v0) v5) (m 4 v4))
def oy:=L (a v5 v4) v2
def ju:=E v3 z1
def oA:=L (a (s (m 4 v4) (m 3 v0)) v5) oY
def jv:=L v1 (k 57)
def e0:=L z0 v4
def oB:=L (a (k 140) z1) v2
def jw:=L v0 (k 56)
def gF:=L z0 v3
def jx:=L (a (s (m 4 v3) (m 3 v4)) v5) (s (m 2 v0) v2)
def jy:=L (a v4 v3) z1
def oC:=L (a (k 140) z1) v1
def jz:=E (m 4 (a (s v0 v2) v1)) (k 128)
def oE:=L (a (m 2 v5) v4) (a v1 v2)
def oF:=L (s v2 v3) q8
def oG:=L (k 128) v5
def oH:=L v0 (k 59)
def oI:=L (a v4 v3) v5
def oJ:=L (m 2 (a (k 70) z1)) (s v2 v5)
def iz:=L (a v0 v1) v2
def oK:=L v3 (k 66)
def oL:=L (k 4) (s (m 2 v3) v4)
def oM:=L (m 2 (a (k 64) z1)) (s v5 v2)
def jD:=L oP (m 4 (a (s v3 v5) v4))
def jE:=L (m 2 oZ) (s v2 v3)
def jF:=L v0 (k 2)
def iH:=L (a v4 v5) v3
def jG:=E v0 (s v2 v1)
def jH:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v0) v4)
def h:=L z0 v1
def jI:=L (a (k 32) z1) v5
def gV:=L oZ v6
def jJ:=L (a (a v6 v2) v1) z1
def jL:=E (m 4 (a (s v0 v5) v4)) oV
def iI:=L (a v0 v1) z1
def iJ:=L (a (s (m 4 v1) (m 3 v0)) v4) (s (m 2 v5) v6)
def iK:=L v5 (n z1)
def iL:=E v5 (s v3 v6)
def jM:=L (a v2 v3) v0
def ie:=L (a (k 89) z1) v4
def jN:=L v5 (k 83)
def jO:=L (a (s (m 4 v3) (m 3 v2)) v1) (s (m 2 v5) v6)
def jP:=E (m 4 (a (s v5 v4) v6)) q5
def ig:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def jQ:=L (a v1 v0) v5
def bX:=L z0 v2
def jR:=L (m 2 (a (k 63) z1)) (s v6 v5)
def jS:=L (a v6 z1) v4
def ih:=L (a v1 v0) z1
def jT:=E (m 4 (a (s v3 v6) v4)) oP
def jU:=L (a v4 v3) v6
def jV:=L qd (s v1 v6)
def jW:=E v0 (s v1 v2)
def jX:=L v3 v1
def iN:=L (a v4 v5) z1
def bT:=L z0 v6
def jY:=L v0 (n z1)
def jZ:=L (a (s (m 4 v5) (m 3 v4)) v6) (s (m 2 v0) v2)
def l0:=L (a (s (m 4 v0) (m 3 v4)) v5) oY
def l1:=L qa z1
def l2:=L (a (m 2 v7) v6) (a v3 v2)
def iO:=L v2 (k 140)
def iP:=L (k 128) v7
def l3:=L (a v0 z1) v1
def l4:=E v1 (s (a (m 2 v2) v3) v0)
def l5:=L (a v5 v6) z1
def l6:=L (a (s (m 4 v6) (m 3 v5)) v4) (s (m 2 v7) v1)
def l7:=E (m 4 (a (s v7 v0) v1)) (m 0 (k 128))
def l8:=L (k 128) v2
def l9:=L (a v2 v0) z1
def la:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 128))
def lb:=L (a v4 z1) v5
def lc:=L (a (s (m 4 v0) (m 3 v2)) v6) (s (m 2 v3) v5)
def ld:=E v5 (s (a (m 2 v7) v1) v4)
def iR:=L (k 128) v6
def lf:=L v7 (k 127)
def iS:=E v4 (s (a (m 2 v6) v5) v7)
def iT:=E (m 4 (a (s v3 v7) v4)) oP
def lg:=L (a (s (m 4 v1) (m 3 v2)) v0) (s (m 2 v3) v4)
def lh:=L (k 3) v5
def li:=L (a v2 v1) z1
def lj:=L (a v7 z1) v4
def lk:=E v1 (s (a (m 2 v2) v3) v4)
def ll:=G (m 2 (s (m 3 v4) (m 2 v2))) (a (m 3 (s v3 v5)) v6)
def lm:=L (s (a (a (s (m 2 v4) v1) z1) v6) v3) z0
def ln:=L (s v3 v7) (m 2 z0)
def lo:=L v3 (a z1 (s v3 v7))
def lp:=L (a v5 v0) v6
def lq:=L qc z0
def lr:=L v4 (a z1 (s v4 v5))
def ls:=E v2 (s (a (m 2 v6) v4) v1)
def lu:=G (m 2 (s (m 3 v1) (m 2 v6))) (a (m 3 (s v4 v7)) v3)
def lv:=L (a v7 v0) v3
def lw:=L (s v4 v5) (m 2 z0)
def ij:=L v4 z0
def lx:=L (a (s (m 4 v6) (m 3 v4)) v7) oY
def f2:=L z0 v7
def ly:=E (m 4 (a (s v3 v5) v4)) (k 128)
def d:=L v6 z1
def lz:=L (s v5 v6) (m 2 (k 69))
def lA:=L (a (m 2 v8) v7) (a v4 v5)
def lB:=L (k 128) v8
def iV:=L (a (s (m 4 v5) (m 3 v6)) v7) oY
def lC:=L (a v6 v5) v8
def iW:=L (a (m 2 v0) v4) (a v3 v2)
def lD:=L qd (s v2 v8)
def lE:=L (k 3) v6
def lF:=L (a (s (m 4 v5) (m 3 v4)) v7) oY
def lG:=L (a (m 2 v0) v6) (a v3 v2)
def iX:=L v8 z1
def iY:=L (s v2 v8) q8
def lH:=L (k 3) v4
def lI:=L (a v6 v5) z1
def lJ:=L (m 2 oZ) q9
def lK:=L (a (m 2 v3) v0) (a v4 v5)
def fI:=L v6 z0
def lL:=L v7 (k 64)
def e:=L z0 v8
def lM:=L (a (s (m 4 v2) (m 3 v6)) v8) (s (m 2 v7) v4)
def lN:=L q9 v0
def lO:=L oP (m 4 (a (s v7 v5) v4))
def cb:=T (a (a (a (a (a (a oQ (m 3279587072 v9)) (m 2915577000 v10)) (m 724568288 v11)) (m 136729678 v12)) (m 156999218 v13)) (m 485929500 v14)) z0
def d1:=E (a (s v3 v4) v7) z0
def c:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def t:=L v1 v0
def d2:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def il:=L (s v9 (m 2 v5)) (m 4 z0)
def b6:=L z0 v10
def b:=L z0 v11
def b3:=L z0 v12
def be:=L z0 v13
def ek:=L z0 v14
def ca:=L (a (a v6 v0) v2) z1
def el:=L (k 2) v9
def di:=L v6 v4
def cL:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def fJ:=L (m 4 oZ) (s v9 (m 2 v5))
def g:=L (a v0 v2) z1
def eN:=L v5 (a v3 v0)
def f:=L (m 2 v5) v9
def gY:=L v3 (n z1)
def b0:=L v2 z0
def eW:=L (a (n z1) z1) v3
def o:=L z0 v9
def gZ:=L oZ v4
def eA:=L v9 z0
def cH:=L q6 v14
def l:=L (k 128) v10
def b9:=L oV v11
def dv:=L q0 v12
def f6:=L oW v13
def b1:=L oW v14
def ci:=E oN (k 128)
def h0:=L (m (-8) (k 128)) v13
def e9:=E oN oP
def h1:=L (m (-12) (k 128)) v13
def f7:=L oU oN
def dr:=L (m 2 (a (k 15) z1)) oX
def ee:=L v5 z0
def r:=L oV v12
def bp:=L (m 3 oN) v13
def dQ:=E oN oV
def f8:=L v4 (k 32)
def cB:=L oN oV
def f9:=L (a (k 32) z1) v4
def g0:=L oZ v3
def h2:=L z1 (a v3 v0)
def fa:=L v5 z1
def cc:=L (a v2 v5) z1
def fK:=L v7 (n z1)
def lP:=L v2 (a v3 v7)
def h3:=L (m 2 (a (k 16) z1)) oX
def fb:=L z0 (a (a v3 v7) v0)
def eO:=L (m 2 v2) (a v3 v0)
def h4:=L (a q6 (m 0 oN)) v14
def h5:=L oN q0
def dR:=T (a (a (a (a (a (a oT (m 158080 v9)) (m 97812 v10)) (m 25235 v11)) (m 2104 v12)) (m 5166 v13)) (m 16302 v14)) z0
def eH:=L (n v0) v3
def dS:=T (a (a (a (a (a (a oR (m 2064488800 v9)) (m 1256452218 v10)) (m 307340755 v11)) (m 56743061 v12)) (m 73523989 v13)) (m 209408703 v14)) z0
def dV:=T (a (a (a (a (a oS (m 87924 v10)) (m 24125 v11)) (m 7748 v12)) (m 6102 v13)) (m 14654 v14)) z0
def fc:=L v3 (s v15 (m 2 v7))
def iZ:=L (k 2) v4
def j0:=E v15 z1
def dT:=L (a (s v15 (m 2 v7)) z1) v3
def dU:=L (a v4 (m 2 v7)) (m 2 v15)
def j1:=L (a v2 (m 3 v5)) v15
def V:=T (a (a (a (a (a (a (a (a oQ (m 15037795328 v6)) (m 3279587072 v9)) (m (-12010397648) v10)) (m 2915577000 v11)) (m 724568288 v12)) (m 136729678 v13)) (m 156999218 v14)) (m 485929500 v15)) z0
def em:=L (s q1 v0) v4
def z:=L q0 v13
def ef:=L (a (m (-12) (k 128)) (m 3 oN)) v14
def fd:=L (a q6 (m 0 oN)) v15
def h6:=L z0 oN
def y:=L q6 v15
def cj:=L (m (-12) (k 128)) v14
def w:=L (s v10 (k 128)) v8
def h7:=L (a (k 140) z1) v4
def bc:=E v10 (k 128)
def dc:=L (s (m 3 oN) (m 15 (k 128))) v14
def eB:=L oP oN
def A:=L (a v0 v2) v6
def iq:=L (a (k 129) z1) v4
def en:=L v7 v4
def dY:=L (a (k 128) v6) v4
def et:=L v10 v4
def h8:=L q5 oN
def fe:=L (m 7 (k 128)) oN
def j:=E v3 (s v4 v7)
def cM:=L (k 128) v13
def bU:=L oU v15
def bt:=L oP v12
def j2:=L (m 2 (a (k 31) z1)) oX
def b5:=L (m 9 (k 128)) v14
def bh:=L oU v13
def bi:=L q2 v12
def bC:=L (m 15 (k 128)) v15
def lQ:=L (m 2 v5) qa
def j3:=L z1 v5
def g2:=L (m 2 oZ) oX
def lR:=L (a (k 127) z1) v4
def j4:=L (a v4 z1) v7
def j5:=L (m (-9) (k 128)) v14
def ba:=T (a (a (a (a (a (a (a (a oT (m 1786880 v6)) (m 158080 v9)) (m (-398276) v10)) (m 97812 v11)) (m 25235 v12)) (m 2104 v13)) (m 5166 v14)) (m 16302 v15)) z0
def g3:=L (m 2 (a (k 70) z1)) oX
def fO:=L (m 0 (k 128)) v14
def cs:=L q0 v15
def fP:=E oN q5
def lS:=L (a (k 83) z1) v3
def b2:=T (a (a (a (a (a (a (a (a oR (m 7965868160 v6)) (m 2064488800 v9)) (m (-5202438649) v10)) (m 1256452218 v11)) (m 307340755 v12)) (m 56743061 v13)) (m 73523989 v14)) (m 209408703 v15)) z0
def g4:=L oZ v0
def h9:=L qd oX
def j6:=L (a (k 56) z1) v3
def j7:=L (a (k 57) z1) v3
def j8:=L (a (k 59) z1) v3
def gD:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def j9:=L (m 2 (a (k 64) z1)) oX
def d6:=L (m 2 v2) v4
def g5:=L (m 5 v7) (a (a (s (a q4 (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def ds:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ha:=L (m (-8) (k 128)) v14
def hb:=L (m 8 (k 128)) oN
def W:=T (a (a (a (a (a (a oS (m (-394472) v10)) (m 87924 v11)) (m 24125 v12)) (m 7748 v13)) (m 6102 v14)) (m 14654 v15)) z0
def lT:=L v3 (k 64)
def lU:=L (a (k 64) z1) v3
def lV:=L (a (k 66) z1) v3
def ja:=L v3 z0
def jb:=L (a (k 2) z1) v3
def g6:=L (s v15 v16) (m 2 z0)
def g7:=L v15 (a z1 (s v15 v16))
def jc:=L (a v6 v5) qa
def jd:=L (s v15 v16) (a (m 2 v4) (m 2 v0))
def je:=L (m 2 oZ) (s v15 v16)
def fh:=L oN z0
def cz:=L (a q1 v16) (a v7 v4)
def x:=L (a v2 (m 3 v5)) v16
def lW:=L (k 3) v16
def eo:=E v8 v10
def eP:=E v10 oP
def dj:=L q1 (m 3 v8)
def dk:=E v10 oU
def ep:=L q2 v8
def eQ:=L q2 v10
def fj:=E v16 z1
def dw:=L oP v10
def b8:=L (s q4 (m 2 qa)) v16
def dx:=L v16 (k 128)
def eC:=L oV v13
def co:=L (m (-5) (k 128)) v14
def dy:=L (s v16 (k 128)) v12
def dz:=L v16 oP
def cF:=L (m 0 (k 128)) v15
def cf:=L (s v16 oP) v13
def cp:=L oP v14
def dL:=L v16 oU
def eD:=L v16 (s q4 (k 128))
def bz:=E v7 (s (a q1 v16) v4)
def g8:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def hc:=E oN oU
def eg:=L q7 v14
def hd:=E oN q2
def d3:=G (m 2 (s (m 3 v4) q1)) (a (m 3 (s v16 v0)) v6)
def df:=E oN (m 6 (k 128))
def lX:=L q3 qb
def cG:=L z0 v16
def he:=L (k 2) q3
def fl:=L qb z0
def g9:=L q3 z1
def eI:=L oW v15
def lY:=L oX q8
def lZ:=L v4 (k 89)
def jf:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def o0:=L oX (m 2 (k 42))
def o1:=L (m 2 (a (k 42) z1)) oX
def jg:=L (a (k 106) z1) v3
def bb:=L (m 4 (s (s (a v16 q1) v7) v4)) v17
def dA:=L v17 (k 128)
def dg:=L (s v17 (k 128)) v12
def dB:=L v17 oP
def cq:=L (s v17 oP) v13
def dZ:=L (a v2 (m 3 v5)) v17
def eR:=L (m 4 (s (s (a v17 q1) v7) v4)) v16
def jh:=L v3 (k 20)
def dF:=L (s q4 (m 2 qa)) v17
def ji:=L (a (k 20) z1) v3
def eE:=L v17 oU
def iu:=L oX (m 2 (k 31))
def e2:=L (a q7 (m 3 v17)) v14
def dM:=L (a oW (m 2 v16)) v15
def dG:=L q4 v12
def dH:=L q4 v16
def gE:=L v17 (s q4 (k 128))
def eF:=L (a oW (m 2 v17)) v15
def f4:=L q4 v17
def eG:=L (a q7 (m 3 v16)) v14
def o3:=L (k 2) qa
def iv:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def jk:=L (s v16 v17) v16
def jl:=L v3 (k 106)
def jm:=L (m 2 oZ) (s v16 v17)
def fm:=L (a q7 (m 3 v18)) v14
def hf:=L (m 4 (s (s (a v16 q1) v7) v4)) v18
def fo:=L (m 4 (s (s (a v17 q1) v7) v4)) v18
def fp:=L (s v18 (k 128)) v12
def fq:=L (s v18 oP) v13
def hg:=L (a oW (m 2 v18)) v15
def jn:=L z0 v17
def B:Int:=87924
def D:Int:=14654
def I:Int:=153760
def J:Int:=24125
def M:Int:=6102
def N:Int:=7770415360
def U:Int:=7748
def b4:Int:=160995
def b7:Int:=577280
def bd:Int:=925760
def bf:Int:=308160
def bg:Int:=18519414784
def bj:Int:=1457788500
def bk:Int:=2173704864
def bl:Int:=410189034
def bm:Int:=470997654
def bn:Int:=8746731000
def bo:Int:=4031469632
def bq:Int:=206080
def br:Int:=618240
def bs:Int:=308800
def bu:Int:=6193466400
def bv:Int:=158080
def bw:Int:=2368665290
def bx:Int:=9838761216
def bA:Int:=3933961664
def bB:Int:=97812
def bD:Int:=16302
def bE:Int:=170229183
def bF:Int:=2104
def bG:Int:=220571967
def bH:Int:=25235
def bI:Int:=3769356654
def bJ:Int:=5166
def bK:Int:=628226109
def bL:Int:=922022265
def bM:Int:=1256452218
def bN:Int:=187225
def bO:Int:=2064488800
def bP:Int:=209408703
def bQ:Int:=307340755
def bR:Int:=56743061
def bS:Int:=73523989
def bV:Int:=16604268771
def bW:Int:=46520037376
def bY:Int:=34917071360
def bZ:Int:=5534756257
def cd:Int:=305152
def ce:Int:=474240
def cg:Int:=2915577000
def ch:Int:=7105995870
def ck:Int:=136729678
def cl:Int:=156999218
def cm:Int:=485929500
def cn:Int:=724568288
def cr:Int:=294144
def ct:Int:=15498
def cu:Int:=293436
def cv:Int:=48906
def cw:Int:=6312
def cx:Int:=75705
def cy:Int:=8323100160
def cA:Int:=17812162048
def cC:Int:=11800574400
def cD:Int:=23260018688
def cE:Int:=40314696320
def cI:Int:=20157348160
def cJ:Int:=307520
def cK:Int:=561675
def cN:Int:=256800
def cO:Int:=316160
def cP:Int:=3279587072
def cQ:Int:=513600
def cR:Int:=3933524800
def cS:Int:=10078674080
def cT:Int:=14577885000
def cU:Int:=16397935360
def cV:Int:=2429647500
def cW:Int:=27673781285
def cX:Int:=2774366720
def cY:Int:=3622841440
def cZ:Int:=683648390
def d0:Int:=784996090
def d4:Int:=1027200
def d5:Int:=616960
def d7:=-7207873936
def d8:Int:=1007867408
def d9:Int:=11630009344
def da:Int:=46372370432
def db:Int:=75336643584
def dd:Int:=77040
def de:Int:=7965431296
def dh:Int:=30122380800
def dl:Int:=1525760
def dm:Int:=28816606208
def dn:Int:=32988086512
def dp:Int:=42688439808
def dq:Int:=50203968000
def dt:Int:=2860500615
def du:Int:=762880
def dC:=-3089861020
def dD:Int:=221848
def dE:Int:=84716974592
def dI:Int:=2680320
def dJ:Int:=4128977600
def dK:Int:=92892407808
def dN:=-78420
def dO:Int:=11602966016
def dP:Int:=18306
def dW:Int:=1851520
def dX:Int:=233477
def e1:Int:=371200
def e3:Int:=127020
def e4:Int:=1657692748
def e5:Int:=19000235024
def e6:Int:=212028
def e7:Int:=632728
def e8:Int:=76288
def eb:Int:=24707380373
def ec:Int:=461280
def ed:Int:=57008881808
def eh:Int:=1856692
def ei:Int:=283136
def ej:Int:=610304
def er:=-229220
def eu:Int:=23244
def ev:Int:=263772
def ew:Int:=43962
def ey:Int:=72375
def ez:Int:=893440
def eJ:Int:=127028
def eK:Int:=1786880
def eL:Int:=2469760
def eM:Int:=3051520
def eS:Int:=25078588928
def eT:Int:=599296
def eU:Int:=9333540864
def eX:Int:=23798785920
def eY:Int:=26593971200
def eZ:Int:=4666770432
def f0:Int:=482985
def f1:Int:=882432
def f5:Int:=2777280
def fr:=-115315
def fs:Int:=1321871
def ft:Int:=1387183360
def fu:Int:=1412992962
def fv:Int:=15784195597
def fw:Int:=19426924173
def fx:Int:=228864
def fy:Int:=2833773359
def fz:Int:=3325766034
def fA:Int:=382476
def fB:Int:=4369005792
def fC:Int:=53436486144
def fD:Int:=53665
def fE:Int:=66446103552
def fF:Int:=745732
def fG:Int:=9226750624
def fT:Int:=1236480
def fU:Int:=2121758208
def fV:Int:=35698178880
def fW:Int:=37798672013
def fX:Int:=4750058756
def fY:Int:=661715901
def ga:=-2688175010
def gb:=-367935
def gc:=-4657672935
def gd:Int:=10040793600
def gf:Int:=11899392960
def gg:Int:=12094408896
def gh:Int:=1209600
def gi:Int:=127660
def gj:Int:=14000311296
def gk:Int:=223480
def gl:Int:=245290
def gm:Int:=3481619456
def gn:Int:=385131
def go:Int:=392056
def gp:Int:=414423187
def gq:Int:=4239310592
def gr:Int:=490240
def gs:Int:=522240
def gu:Int:=6475641391
def gv:Int:=691890
def gw:Int:=707252736
def gx:Int:=8501320077
def gy:Int:=8779023400
def gz:Int:=93040074752
def gA:Int:=9315345870
def gG:=-11061675876
def gH:=-30806
def gI:Int:=1092251448
def gJ:Int:=1426681401
def gK:Int:=17804307968
def gL:Int:=2067113984
def gM:Int:=2364160
def gN:Int:=24371336192
def gO:Int:=31569201280
def gP:Int:=31957922560
def gQ:Int:=3641437760
def gR:Int:=4161550080
def gS:Int:=52931544576
def gT:Int:=56413164032
def gU:Int:=73114008576
def hj:=-14041648432
def hk:=-160995
def hl:=-177190492
def hm:=-305152
def hn:=-317490208
def ho:=-46520037376
def hp:=-490580
def hq:Int:=10293264384
def hr:Int:=10335575592
def hs:Int:=11574389668
def ht:Int:=11801884992
def hu:Int:=12041678268
def hv:Int:=1244227011
def hw:Int:=12711553490
def hx:Int:=12875671840
def hy:Int:=13871833600
def hz:Int:=14565751040
def hA:Int:=15360041760
def hB:Int:=16028370560
def hC:Int:=169474228
def hD:Int:=175550122496
def hE:Int:=17703431168
def hF:Int:=17719688388
def hG:Int:=1814643200
def hH:Int:=18547991132
def hI:Int:=18667081728
def hJ:Int:=193851220
def hK:Int:=20045057242
def hL:Int:=20586528768
def hM:Int:=21847025726
def hN:Int:=21964606648
def hO:Int:=236691507
def hP:Int:=2395070486
def hQ:Int:=2583893898
def hR:Int:=27301223936
def hS:Int:=28000622592
def hT:Int:=2852127232
def hU:Int:=28732467410
def hV:Int:=3006104184
def hW:Int:=31471879496
def hX:Int:=33484354928
def hY:Int:=37691438080
def hZ:Int:=427459840
def i0:Int:=4744530944
def i1:Int:=48641795584
def i2:Int:=50459808256
def i3:Int:=54602447872
def i4:Int:=58123003392
def i5:Int:=643783592
def i6:Int:=6869304363
def i7:Int:=720084576
def i8:Int:=7323519514
def i9:Int:=7518897664
def ia:Int:=75235766784
def ib:Int:=8257955200
def ic:Int:=861297966
def iA:=-1171692901
def iB:=-1552557645
def iC:=-18754079120
def iD:=-3687225292
def iE:=-4031469632
def iF:=-8779023400
def iG:Int:=139560112128
@[reducible] def c0:List FQ.C:=[p [jA,jB] [1,1],p [ik,fM] [1,1]]
@[reducible] def c1:List FQ.C:=[p [ik,o4,oa] [1,2,1],p [ik,ix,oq] [1,1,1],p [oz,ix,oD] [1,1,1],p [jC,ix,jK] [1,1,1],p [iM,fZ,ii] [-1,1,1],p [fZ,ii,iQ] [1,1,-1],p [fZ,ii,iU] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [fH,eV] [4,-1],p [fH,gB] [4,1],p [fH,gW] [-4,1],p [fH,gX] [-4,1],p [eV,gB] [1,1],p [gW,eV] [1,-1],p [eV,gX] [-1,1],p [fH,es] [4,-1],p [eV,es] [1,-1],p [gW,es] [1,-1],p [gX,es] [1,-1],p [fH,gC] [4,1],p [eV,gC] [1,1],p [gW,gC] [1,1],p [gX,gC] [1,1],p [fH,im] [-4,1],p [eV,im] [-1,1],p [im,gB] [1,1],p [g1,es] [1,-1],p [g1,gC] [1,1],p [eV,g1] [-1,1],p [g1,gB] [1,1],p [io,gB] [1,1],p [g1,ip] [1,1],p [io,ip] [1,1],p [es,ip] [1,1],p [g1,f3] [1,1],p [io,f3] [1,1],p [es,f3] [1,1],p [fL,es] [1,-1],p [fN,es] [1,-1],p [es,ff] [1,-1]]
@[reducible] def c3:List FQ.C:=[p [es,fg] [1,-1],p [es,fi] [1,-1],p [es,fk] [1,-1],p [fL,ff] [1,-1],p [fN,ff] [1,-1],p [ff,fg] [1,-1],p [ff,fi] [1,-1],p [ff,fk] [1,-1],p [ff,f3] [1,1],p [fL,fg] [1,-1],p [fN,fg] [1,-1],p [fg,fi] [1,-1],p [fg,fk] [1,-1],p [fg,f3] [1,1],p [fL,fi] [1,-1],p [fN,fi] [1,-1],p [fi,fk] [1,-1],p [fi,f3] [1,1],p [fL,fk] [1,-1],p [fN,fk] [1,-1],p [fk,f3] [1,1],p [fL,f3] [1,1],p [fN,f3] [1,1],p [fL,fQ] [1,1],p [fN,fQ] [1,1],p [es,fQ] [1,1],p [ff,fQ] [1,1],p [fg,fQ] [1,1],p [fi,fQ] [1,1],p [fk,fQ] [1,1],p [fZ,ir,it,iM] [1,1,1,-1],p [fZ,it,ir,iQ] [1,1,1,-1]]
@[reducible] def c4:List FQ.C:=[p [fZ,it,ir,iU] [1,1,1,1]]
@[reducible] def c5:List FQ.C:=[p [jj,o2,iw,fR,jo] [1,1,1,2,2]]
@[reducible] def c6:List FQ.C:=[p [jp,o5,o6,o7,o8] [-4,4,4,4,1],p [jj,o9,jq,fR,jo,ob] [6,2,-6,12,10,1],p [hh,ea,jr,oc,od,oe] [2,-1,2,-1,5,1]]
@[reducible] def c7:List FQ.C:=[p [og,oh,q,oi,oj] [4,4,4,4,1],p [fR,fS,ol,om,oo,hi,js] [12,1,10,10,2,-6,6],p [i,op,os,jt,hi,iy] [1,1,1,2,-3,1],p [jp,ot,ou,ov,hi] [-5,1,1,1,1],p [ow,iy,ox,oy,ju] [1,-5,1,1,1],p [fM,fS,oA,jv,e0,q,oB] [12,-1,4,12,16,4,4],p [eV,jw,gF,jx,q,jy,oC] [-1,12,28,4,4,12,4],p [hh,jz,jt,iy,oE,oF,oG] [2,1,10,-6,6,10,12],p [hh,jz,oH,ju,e0,oI,oJ] [4,-1,12,-4,4,4,4],p [iz,i,oK,oL,oM,jq,jD] [4,4,12,4,4,-4,1],p [hh,jE,jF,e0,iH,jG,hi] [1,1,3,1,1,-1,-1]]
@[reducible] def c8:List FQ.C:=[p [fM,jH,h,jI,gV,gF,jJ,jL] [12,4,28,4,12,4,12,-1],p [iI,iw,h,iz,e0,iJ,iK,iL] [2,1,7,1,1,1,3,-1],p [iI,iw,h,e0,iJ,iL,iK,iz] [2,1,7,1,1,-1,3,1],p [fM,h,jM,ie,gF,jN,jO,jP] [12,4,12,4,28,12,4,-1],p [i,ig,jQ,bX,jR,jS,ih,jT] [14,2,2,2,2,6,4,1],p [eV,jw,jx,gF,q,jU,jy,jV] [-1,12,4,28,4,4,8,4],p [jW,jX,iN,iH,bT,jY,jZ,q] [-1,1,2,1,1,3,1,7]]
@[reducible] def c9:List FQ.C:=[p [i,fS,l0,bT,l1,q,l2,iO,iP] [14,1,2,6,6,2,6,10,12],p [l3,l4,e0,l5,bT,l6,gF,l7,l8] [5,-1,2,6,14,2,1,1,2],p [i,h,l9,la,bT,lb,lc,ld,iP] [14,1,6,1,2,5,2,-1,2],p [ig,i,ih,bX,q,iR,lf,iS,iT] [2,14,6,2,6,12,10,-6,1],p [i,h,lg,lh,iR,li,iS,lj,iT] [2,14,2,1,2,6,-1,5,1],p [i,lk,ll,lm,ln,lo,lp] [3,2,1,2,1,1,3],p [i,lq,lr,ls,lu,lv,lw] [3,2,1,2,1,3,1],p [fR,fS,jv,ij,q,lx,f2,bT,js] [8,-1,20,24,4,8,8,32,4]]
@[reducible] def c10:List FQ.C:=[p [ig,ly,d,f2,ih,bX,lz,lA,i,lB] [2,1,10,6,6,2,10,6,14,12],p [fR,fS,iO,e0,iV,f2,lC,iW,q,lD] [12,1,16,6,2,2,6,6,14,6],p [fR,fS,iN,lE,lF,f2,q,lG,iX,iY] [12,1,6,6,2,2,14,6,10,10],p [fR,fS,lH,q,iV,f2,iX,iW,iY,lI] [12,1,6,14,2,2,10,6,10,6],p [lJ,bX,lK,fI,lL,e,jr,lM,lN,lO] [4,32,4,24,20,8,8,8,4,1]]
@[reducible] def c11:List FQ.C:=[p [cb,d1,c,e,t,bX,d2,il,d,b6,b,b3,be,ek,ca,el] [3,d7,bg,bV,bY,eY,bW,32519726080,fU,bn,bk,bl,bm,bj,eY,42358487296],p [cb,ca,d1,di,cL,d2,e,t,c,q,b6,b,b3,be,ek,fJ] [3,hR,-8622379408,13650611968,fU,32162172672,bV,35624324096,cA,56001245184,bn,bk,bl,bm,bj,bx],p [cb,g,e0,di,e,c,bX,d1,eN,f,b6,b,b3,be,ek,gY] [1,bY,gL,eS,bZ,cA,i2,hj,cX,cP,cg,cn,ck,cl,cm,hY],p [cb,d1,b0,cL,d2,e,t,ij,eW,o,di,b6,b,b3,be,ek] [1,288894160,39409131520,gm,eZ,bZ,cA,12263428608,15037795328,cP,16930199040,cg,cn,ck,cl,cm],p [cb,eW,fI,c,d1,e,t,b0,gZ,eA,f,b6,b,b3,be,ek] [1,13296985600,eS,1740809728,2029703888,bZ,16071352320,48742672384,11074350592,ft,eZ,cg,cn,ck,cl,cm],p [cb,d1,c,e,t,bX,d2,il,d,el,b,b3,be,cH,ca,l] [3,d7,bg,bV,bY,eY,bW,32519726080,fU,42358487296,bk,bl,bm,bj,eY,bn],p [cb,ca,d1,di,cL,d2,e,t,c,q,fJ,b,b3,be,cH,l] [3,hR,-8622379408,13650611968,fU,32162172672,bV,35624324096,cA,56001245184,bx,bk,bl,bm,bj,bn],p [cb,g,e0,di,e,c,bX,d1,eN,f,gY,b,b3,be,cH,l] [1,bY,gL,eS,bZ,cA,i2,hj,cX,cP,hY,cn,ck,cl,cm,cg],p [cb,d1,b0,cL,d2,e,t,ij,eW,o,di,b,b3,be,cH,l] [1,288894160,39409131520,gm,eZ,bZ,cA,12263428608,15037795328,cP,16930199040,cn,ck,cl,cm,cg],p [cb,eW,fI,c,d1,e,t,b0,gZ,eA,f,b,b3,be,cH,l] [1,13296985600,eS,1740809728,2029703888,bZ,16071352320,48742672384,11074350592,ft,eZ,cn,ck,cl,cm,cg],p [cb,ca,o,f,e,t,cL,g,e0,d2,b6,b9,dv,f6,b1,ci] [1,i0,hZ,hT,bZ,cA,bg,hq,i9,hG,cg,cn,ck,cl,cm,iD],p [cb,l,ca,o,f,e,t,cL,g,e0,d2,b9,dv,f6,cH,ci] [1,cg,i0,hZ,hT,bZ,cA,bg,hq,i9,hG,cn,ck,cl,cm,iD],p [cb,ca,o,f,e,t,cL,g,e0,d2,b6,b9,dv,h0,cH,e9] [1,i0,hZ,hT,bZ,cA,bg,hq,i9,hG,cg,cn,ck,cl,cm,iD],p [cb,ca,e0,o,f,e,t,cL,g,d2,b6,b9,dv,h1,cH,f7] [1,i0,i9,hZ,hT,bZ,cA,bg,hq,hG,cg,cn,ck,cl,cm,3687225292],p [cb,fJ,c,dr,b0,e,t,ee,ca,b6,b9,r,bp,b1,d,dQ] [3,bx,bg,bW,fE,bV,bY,cy,eY,bn,bk,bl,bm,bj,fU,-3214961446],p [cb,gY,c,bT,dr,e,bX,g,eN,f,b6,b9,r,bp,b1,dQ] [1,hY,cA,gL,27145702912,bZ,i2,bY,cX,cP,cg,cn,ck,cl,cm,-3981409762],p [cb,ee,f8,dr,b0,e,t,c,eW,f,b6,b9,r,bp,b1,cB] [1,cX,14004238336,eS,48742672384,bZ,16071352320,1740809728,13296985600,cP,cg,cn,ck,cl,cm,36428318],p [cb,c,dr,gY,e,bX,g,bT,eN,f,b6,b9,r,bp,b1,dQ] [1,cA,27145702912,hY,bZ,i2,bY,gL,cX,cP,cg,cn,ck,cl,cm,-3981409762],p [cb,c,dr,f8,e,t,eW,b0,eN,f,b6,b9,r,bp,b1,cB] [1,353626368,eS,15391421696,bZ,17458535680,14684168960,54291405824,cX,cP,cg,cn,ck,cl,cm,383224158],p [cb,f9,c,fI,b0,e,t,ee,f,b6,b9,r,bp,b1,g,dQ] [3,bW,bg,ia,fE,bV,bY,cy,bx,bn,bk,bl,bm,bj,eY,-3214961446],p [cb,b0,ca,dr,i,e,t,g0,ee,f,b6,b9,r,bp,b1,cB] [1,39960863232,15745048064,eU,19226667520,bZ,cA,bg,cX,cP,cg,cn,ck,cl,cm,471630750],p [cb,d,dr,el,e,t,h2,b0,ca,b6,b9,r,bp,b1,fa,cB] [1,gw,eU,cP,bZ,cA,bg,40668115968,15037795328,cg,cn,ck,cl,cm,eU,471630750],p [cb,f2,f,i,e,t,c,ea,ca,b6,b9,r,bp,b1,cc,cB] [1,cD,cP,gw,bZ,3885684224,13926477824,-27852955648,eS,cg,cn,ck,cl,cm,cX,2805015966],p [cb,fK,lP,dr,e,t,i,f,b0,b6,b9,r,bp,b1,fa,dQ] [1,bg,cX,eS,bZ,cA,gm,cP,gS,cg,cn,ck,cl,cm,cX,-3464631266],p [cb,bT,f,h3,i,e,t,fK,ea,cc,b6,b9,r,bp,b1,dQ] [1,cX,cP,27852955648,gm,bZ,cA,bg,gS,cX,cg,cn,ck,cl,cm,-4158222946],p [cb,l,ca,fb,e,t,bX,eO,eN,f,d,b9,dv,bp,cH,cB] [1,cg,gN,eU,bZ,cA,155521024,15745048064,cX,cP,gw,cn,ck,cl,cm,2805015966],p [cb,d,ca,fb,e,t,bX,eO,eN,f,b6,b9,dv,bp,h4,h5] [1,gw,gN,eU,bZ,cA,155521024,15745048064,cX,cP,cg,cn,ck,cl,cm,2805015966],p [dR,d1,cL,d2,e,o,q,b6,b,b3,be,ek] [1,-461260,b7,cO,bN,bv,cO,bB,bH,bF,bJ,bD],p [dR,d1,cL,d2,e,o,q,b,b3,be,cH,l] [1,-461260,b7,cO,bN,bv,cO,bH,bF,bJ,bD,bB],p [dR,o,d2,e,cL,q,b6,b9,dv,f6,b1,ci] [1,bv,cO,bN,b7,cO,bB,bH,bF,bJ,bD,fr],p [dR,l,o,d2,e,cL,q,b9,dv,f6,cH,ci] [1,bB,bv,cO,bN,b7,cO,bH,bF,bJ,bD,fr],p [dR,o,d2,e,cL,q,b6,b9,dv,h0,cH,e9] [1,bv,cO,bN,b7,cO,bB,bH,bF,bJ,bD,fr]]
@[reducible] def c12:List FQ.C:=[p [dR,o,d2,e,cL,q,b6,b9,dv,h1,cH,f7] [1,bv,cO,bN,b7,cO,bB,bH,bF,bJ,bD,115315],p [dR,fJ,c,dr,b0,e,h,b6,b9,r,bp,b1,d,dQ] [3,ce,b7,dl,eM,cK,b7,cu,cx,cw,ct,cv,1154560,-103799],p [dR,f8,dr,b0,e,eH,f,b6,b9,r,bp,b1,cB] [1,b7,ez,eK,bN,b7,bv,bB,bH,bF,bJ,bD,13507],p [dR,dr,f8,e,eO,b0,f,b6,b9,r,bp,b1,cB] [1,ez,b7,bN,b7,632320,bv,bB,bH,bF,bJ,bD,13507],p [dR,c,fI,f9,b0,e,h,f,b6,b9,r,bp,b1,dQ] [3,b7,dI,dl,eM,cK,b7,ce,cu,cx,cw,ct,cv,-103799],p [dR,b0,ca,dr,i,e,g0,f,b6,b9,r,bp,b1,cB] [1,gh,b7,cO,1154560,bN,b7,bv,bB,bH,bF,bJ,bD,13507],p [dR,d,dr,el,e,h2,b0,b6,b9,r,bp,b1,fa,cB] [1,b7,cO,bv,bN,b7,eK,bB,bH,bF,bJ,bD,cO,13507],p [dR,f2,f,i,e,h,c,ea,ca,b6,b9,r,bp,b1,cB] [1,du,bv,130560,bN,446720,446720,-893440,ez,bB,bH,bF,bJ,bD,92547],p [dR,fK,dr,e,i,f,b0,b6,b9,r,bp,b1,dQ] [1,b7,ez,bN,b7,bv,eK,bB,bH,bF,bJ,bD,-130813],p [dR,f,h3,i,e,fK,ea,b6,b9,r,bp,b1,dQ] [1,bv,ez,b7,bN,b7,eK,bB,bH,bF,bJ,bD,-130813],p [dR,l,ca,fb,e,i,eO,f,d,b9,dv,bp,cH,cB] [1,bB,632320,cO,bN,cO,b7,bv,261120,bH,bF,bJ,bD,92547],p [dR,d,ca,fb,e,i,eO,f,b6,b9,dv,bp,h4,h5] [1,261120,632320,cO,bN,cO,b7,bv,bB,bH,bF,bJ,bD,92547],p [dS,d1,cL,d2,e,o,q,b6,b,b3,be,ek] [1,-6210230580,N,dJ,bw,bO,dJ,bM,bQ,bR,bS,bP],p [dS,d1,cL,d2,e,o,q,b,b3,be,cH,l] [1,-6210230580,N,dJ,bw,bO,dJ,bQ,bR,bS,bP,bM],p [dS,o,d2,e,cL,q,b6,b9,dv,f6,b1,ci] [1,bO,dJ,bw,N,dJ,bM,bQ,bR,bS,bP,iB],p [dS,l,o,d2,e,cL,q,b9,dv,f6,cH,ci] [1,bM,bO,dJ,bw,N,dJ,bQ,bR,bS,bP,iB],p [dS,o,d2,e,cL,q,b6,b9,dv,h0,cH,e9] [1,bO,dJ,bw,N,dJ,bM,bQ,bR,bS,bP,iB],p [dS,o,d2,e,cL,q,b6,b9,dv,h1,cH,f7] [1,bO,dJ,bw,N,dJ,bM,bQ,bR,bS,bP,1552557645],p [dS,fJ,c,dr,b0,e,h,b6,b9,r,bp,b1,d,dQ] [3,bu,N,cI,cE,ch,N,bI,bL,bE,bG,bK,15540830720,-1434181156],p [dS,f8,dr,b0,e,eH,f,b6,b9,r,bp,b1,cB] [1,N,gf,eX,bw,N,bO,bM,bQ,bR,bS,bP,hC],p [dS,dr,f8,e,eO,b0,f,b6,b9,r,bp,b1,cB] [1,gf,N,bw,N,ib,bO,bM,bQ,bR,bS,bP,hC],p [dS,c,fI,f9,b0,e,h,f,b6,b9,r,bp,b1,dQ] [3,N,fV,cI,cE,ch,N,bu,bI,bL,bE,bG,bK,-1434181156],p [dS,b0,ca,dr,i,e,g0,f,b6,b9,r,bp,b1,cB] [1,hB,N,dJ,15540830720,bw,N,bO,bM,bQ,bR,bS,bP,hC],p [dS,d,dr,el,e,h2,b0,b6,b9,r,bp,b1,fa,cB] [1,N,dJ,bO,bw,N,eX,bM,bQ,bR,bS,bP,dJ,hC],p [dS,f2,f,i,e,h,c,ea,ca,b6,b9,r,bp,b1,cB] [1,cS,bO,1820718880,bw,5949696480,5949696480,-11899392960,gf,bM,bQ,bR,bS,bP,1201718628],p [dS,fK,dr,e,i,f,b0,b6,b9,r,bp,b1,dQ] [1,N,gf,bw,N,bO,eX,bM,bQ,bR,bS,bP,-1773129612],p [dS,f,h3,i,e,fK,ea,b6,b9,r,bp,b1,dQ] [1,bO,gf,N,bw,N,eX,bM,bQ,bR,bS,bP,-1773129612],p [dS,l,ca,fb,e,i,eO,f,d,b9,dv,bp,cH,cB] [1,bM,ib,dJ,bw,dJ,N,bO,gQ,bQ,bR,bS,bP,1201718628],p [dS,d,ca,fb,e,i,eO,f,b6,b9,dv,bp,h4,h5] [1,gQ,ib,dJ,bw,dJ,N,bO,bM,bQ,bR,bS,bP,1201718628],p [dV,d1,cL,d2,e,o,q,b6,b,b3,be,ek] [1,hp,br,cJ,b4,I,cJ,B,J,U,M,D],p [dV,d1,cL,d2,e,o,q,b,b3,be,cH,l] [1,hp,br,cJ,b4,I,cJ,J,U,M,D,B],p [dV,o,d2,e,cL,q,b6,b9,dv,f6,b1,ci] [1,I,cJ,b4,br,cJ,B,J,U,M,D,-122645]]
@[reducible] def c13:List FQ.C:=[p [dV,l,o,d2,e,cL,q,b9,dv,f6,cH,ci] [1,B,I,cJ,b4,br,cJ,J,U,M,D,-122645],p [dV,o,d2,e,cL,q,b6,b9,dv,h0,cH,e9] [1,I,cJ,b4,br,cJ,B,J,U,M,D,-122645],p [dV,o,d2,e,cL,q,b6,b9,dv,h1,cH,f7] [1,I,cJ,b4,br,cJ,B,J,U,M,D,122645],p [dV,fJ,c,dr,b0,e,h,b6,b9,r,bp,b1,d,dQ] [1,I,bq,cQ,d4,b4,bq,B,J,U,M,D,412160,-37911],p [dV,f8,dr,b0,e,eH,f,b6,b9,r,bp,b1,cB] [1,br,bd,dW,b4,br,I,B,J,U,M,D,13609],p [dV,dr,f8,e,eO,b0,f,b6,b9,r,bp,b1,cB] [1,bd,br,b4,br,615040,I,B,J,U,M,D,13609],p [dV,c,fI,f9,b0,e,h,f,b6,b9,r,bp,b1,dQ] [1,bq,bd,cQ,d4,b4,bq,I,B,J,U,M,D,-37911],p [dV,b0,ca,dr,i,e,g0,f,b6,b9,r,bp,b1,cB] [1,1233280,br,cJ,fT,b4,br,I,B,J,U,M,D,13609],p [dV,d,dr,el,e,h2,b0,b6,b9,r,bp,b1,fa,cB] [1,br,cJ,I,b4,br,dW,B,J,U,M,D,cJ,13609],p [dV,f2,f,i,e,h,c,ea,ca,b6,b9,r,bp,b1,cB] [1,770400,I,155360,b4,462880,462880,-925760,bd,B,J,U,M,D,90489],p [dV,f,h3,i,e,fK,ea,b6,b9,r,bp,b1,dQ] [1,I,bd,br,b4,br,dW,B,J,U,M,D,-140951],p [dV,l,ca,fb,e,i,eO,f,d,b9,dv,bp,cH,cB] [1,B,615040,cJ,b4,cJ,br,I,310720,J,U,M,D,90489],p [dV,d,ca,fb,e,i,eO,f,b6,b9,dv,bp,h4,h5] [1,310720,615040,cJ,b4,cJ,br,I,B,J,U,M,D,90489]]
@[reducible] def c14:List FQ.C:=[p [cb,d1,fc,ca,iZ,g,e,t,i,cc,f,b6,b,b3,be,ek,j0] [1,-33268315952,bg,eS,da,27852955648,bZ,cA,gT,cX,cP,cg,cn,ck,cl,cm,bg],p [cb,c,dT,ca,d1,e,t,cL,dU,o,q,b6,b,b3,be,ek,d2] [5,hL,i3,i3,22030999568,cW,68474281472,30837487616,hR,cU,33238313984,cT,cY,cZ,d0,cV,39953009152],p [cb,dU,ca,d1,f,e,t,j1,i,o,c,b6,b,b3,be,ek,dT] [7,78872907264,hD,170601288624,5960931072,38743293799,75538397184,gK,101627984384,16996178432,49146737152,20409039000,5071978016,957107746,1098994526,3401506500,hD],p [cb,dU,ca,d1,e,t,g,i,eA,f,b6,b,b3,be,ek,c,dT] [3,bW,ia,85832200816,bV,bY,gK,fE,gR,gj,bn,bk,bl,bm,bj,bg,gz],p [cb,dU,ca,d1,e,t,i,bT,cL,eA,f,b6,b,b3,be,ek,dT] [1,eU,hI,3918180560,bZ,cA,3629286400,12107907584,bg,ft,eZ,cg,cn,ck,cl,cm,hI],p [cb,d1,fc,ca,iZ,g,e,t,i,cc,f,b,b3,be,cH,j0,l] [1,-33268315952,bg,eS,da,27852955648,bZ,cA,gT,cX,cP,cn,ck,cl,cm,bg,cg],p [cb,c,dT,ca,d1,e,t,cL,dU,o,q,d2,b,b3,be,cH,l] [5,hL,i3,i3,22030999568,cW,68474281472,30837487616,hR,cU,33238313984,39953009152,cY,cZ,d0,cV,cT],p [cb,dU,ca,d1,f,e,t,j1,i,o,c,dT,b,b3,be,cH,l] [7,78872907264,hD,170601288624,5960931072,38743293799,75538397184,gK,101627984384,16996178432,49146737152,hD,5071978016,957107746,1098994526,3401506500,20409039000],p [cb,dU,ca,d1,e,t,g,i,eA,f,dT,b,b3,be,cH,c,l] [3,bW,ia,85832200816,bV,bY,gK,fE,gR,gj,gz,bk,bl,bm,bj,bg,bn],p [cb,dU,ca,d1,e,t,i,bT,cL,eA,f,dT,b,b3,be,cH,l] [1,eU,hI,3918180560,bZ,cA,3629286400,12107907584,bg,ft,eZ,hI,cn,ck,cl,cm,cg],p [cb,ca,i,c,dT,e,t,dU,b0,ee,f,b6,b9,r,bp,b1,cB] [3,ia,i1,bg,gz,bV,bY,bW,gK,cy,bx,bn,bk,bl,bm,bj,hK],p [cb,ca,c,dT,e,t,dU,d,ee,f,b6,b9,r,bp,b1,b0,cB] [3,eY,bg,gz,bV,bY,bW,i1,cy,bx,bn,bk,bl,bm,bj,fE,hK],p [cb,ca,b0,c,dT,e,t,dU,ee,f,b6,b9,r,bp,b1,d,cB] [3,eY,fE,bg,gz,bV,bY,bW,cy,bx,bn,bk,bl,bm,bj,i1,hK],p [cb,d,b0,c,dT,e,t,dU,ee,f,b6,b9,r,bp,b1,ca,cB] [3,i1,fE,bg,gz,bV,bY,bW,cy,bx,bn,bk,bl,bm,bj,eY,hK],p [V,eH,em,d,i,c,e,t,g,cc,f,b,r,z,ef,fd,l] [1,12859845784,11220063864,gd,21014116384,1886523000,bZ,15925639048,45385452576,cX,cP,cg,cn,ck,cl,cm,10429730080],p [V,c,h6,d,i,g,e,t,em,cc,f,b,r,z,ef,y,l] [3,bg,3214961446,dh,dO,dE,bV,bY,bW,cy,bx,bn,bk,bl,bm,bj,ed],p [V,c,ci,g,i,e,t,d,em,cc,f,b,r,z,cj,y,l] [3,bg,-1801968484,dE,dO,bV,bY,dh,bW,cy,bx,bn,bk,bl,bm,bj,ed],p [V,w,ci,b0,g,d,h7,bc,t,c,ee,f,b,r,be,cj,y] [3,bV,-1801968484,fE,eY,dh,bW,fw,bY,bg,cy,bx,bn,bk,bl,bm,bj],p [V,c,em,d,i,e,t,l,g,cc,f,b,b3,z,dc,y,eB] [3,bg,bW,dh,dO,bV,bY,ed,dE,cy,bx,bn,bk,bl,bm,bj,3214961446],p [V,d,w,c,A,iq,bc,t,i,cc,f,b,b3,z,dc,y,eB] [3,114839355392,bV,bg,dE,bW,fw,bY,i4,cy,bx,bn,bk,bl,bm,bj,3214961446],p [V,en,A,d,dY,et,t,w,i,cc,f,b,r,z,dc,y,f7] [1,bg,gS,60114438703,2857899473,gu,cA,bZ,gT,cX,cP,cg,cn,ck,cl,cm,4158222946],p [V,en,A,d,dY,et,t,f,w,cc,i,b,r,z,b1,y,h8] [1,bg,gS,60114438703,2857899473,gu,cA,cP,bZ,cX,gT,cg,cn,ck,cl,cm,3687225292],p [V,en,A,d,dY,et,t,cc,w,i,f,b,r,z,cj,y,fe] [1,bg,gS,60114438703,2857899473,gu,cA,cX,bZ,gT,cP,cg,cn,ck,cl,cm,3687225292],p [V,c,j,g,i,cM,bc,t,A,cc,f,b,w,bU,bt,j2,b5] [3,bg,d7,68319318016,i4,bl,fw,bY,16397656576,cy,bx,bn,bV,bj,bk,bW,bm],p [V,di,ee,b0,eW,bc,t,c,eN,f,b,bh,w,bi,b5,j,bC] [1,gd,gw,52876900352,14330542592,gu,17104909312,gw,gL,cP,cg,ck,bZ,cn,cl,3063260880,cm],p [V,eN,j,d,el,bc,t,cc,g,b,bh,w,bi,b5,lQ,j3,bC] [1,bg,3770513616,gd,cP,gu,cA,31334575104,gN,cg,ck,bZ,cn,cl,eU,59187530752,cm],p [V,g2,A,i,bc,t,c,cc,f,b,bh,w,bi,b5,j,d,bC] [3,bW,dE,i4,fw,bY,bg,cy,bx,bn,bl,bV,bk,bm,d7,68319318016,bj],p [V,bX,c,f,w,lR,bc,d,g,ee,j4,b,b3,z,j5,y,e9] [1,47685441536,cA,cP,bZ,27145702912,gu,gd,32142704640,cX,bY,cg,cn,ck,cl,cm,5218855732],p [dR,ca,i,c,dT,e,h,dU,b0,f,b6,b9,r,bp,b1,cB] [3,dI,dI,b7,eM,cK,b7,dl,e1,ce,cu,cx,cw,ct,cv,659081],p [dR,c,dT,e,h,dU,d,f,b6,b9,r,bp,b1,b0,cB] [3,b7,eM,cK,b7,dl,dI,ce,cu,cx,cw,ct,cv,eM,659081],p [dR,d,b0,c,dT,e,h,dU,f,b6,b9,r,bp,b1,cB] [3,dI,eM,b7,eM,cK,b7,dl,ce,cu,cx,cw,ct,cv,659081],p [ba,eH,em,A,i,c,e,h,d,f,b,r,z,ef,fd,l] [1,415196,370188,1570768,1200580,54028,bN,54028,677328,bv,bB,bH,bF,bJ,bD,342100]]
@[reducible] def c15:List FQ.C:=[p [ba,c,h6,A,i,g,e,h,em,f,b,r,z,ef,y,l] [3,b7,103799,dI,dl,e1,cK,b7,dl,ce,cu,cx,cw,ct,cv,eh],p [ba,c,ci,g,i,e,h,A,em,f,b,r,z,cj,y,l] [3,b7,-57305,e1,dl,cK,b7,dI,dl,ce,cu,cx,cw,ct,cv,eh],p [ba,w,ci,A,g3,bc,h,i,bT,f,b,r,be,cj,y,c] [3,cK,-57305,eM,dl,633153,b7,eM,1154560,ce,cu,cx,cw,ct,cv,b7],p [ba,c,A,dY,et,h,w,i,e,f,b,b3,z,dc,y,eB] [3,b7,eM,e1,1154560,b7,40268,eM,521407,ce,cu,cx,cw,ct,cv,103799],p [ba,en,A,d,dY,et,w,i,f,b,r,z,dc,y,f7] [1,b7,eK,788331,105109,211051,bN,gM,bv,bB,bH,bF,bJ,bD,130813],p [ba,en,A,d,dY,et,f,w,i,b,r,z,b1,y,h8] [1,b7,eK,788331,105109,211051,bv,bN,gM,bB,bH,bF,bJ,bD,115315],p [ba,en,A,d,dY,et,w,i,f,b,r,z,cj,y,fe] [1,b7,eK,788331,105109,211051,bN,gM,bv,bB,bH,bF,bJ,bD,115315],p [ba,eH,e0,h,di,A,bc,i,c,f,b,bh,w,bi,b5,bC] [1,229220,2820,116020,429360,1322800,211051,1322800,116020,bv,bB,bF,bN,bH,bJ,bD],p [ba,gV,b0,bc,h,w,ie,c,f,b,r,be,fO,cs,fP] [3,dI,eM,633153,b7,cK,dl,b7,ce,cu,cx,cw,ct,cv,-57305],p [ba,bT,i,ie,lS,bc,b0,w,f,b,r,be,fO,cs,fP] [1,ez,b7,cO,b7,211051,eK,bN,bv,bB,bH,bF,bJ,bD,29005],p [dS,ca,i,c,dT,e,h,dU,b0,f,b6,b9,r,bp,b1,cB] [3,fV,fV,N,cE,ch,N,cI,4616517440,bu,bI,bL,bE,bG,bK,8644492924],p [dS,c,dT,e,h,dU,d,f,b6,b9,r,bp,b1,b0,cB] [3,N,cE,ch,N,cI,fV,bu,bI,bL,bE,bG,bK,cE,8644492924],p [dS,d,b0,c,dT,e,h,dU,f,b6,b9,r,bp,b1,cB] [3,fV,cE,N,cE,ch,N,cI,bu,bI,bL,bE,bG,bK,8644492924],p [b2,eH,em,d,i,c,e,h,g,f,b,r,z,ef,fd,l] [1,5736724624,4806874512,cR,16280323760,677896912,bw,677896912,21087198272,bO,bM,bQ,bR,bS,bP,4411310375],p [b2,c,h6,d,i,g,e,h,em,f,b,r,z,ef,y,l] [3,N,1434181156,cC,cI,cE,ch,N,cI,bu,bI,bL,bE,bG,bK,eb],p [b2,c,ci,g,i,e,h,d,em,f,b,r,z,cj,y,l] [3,N,-772465255,cE,cI,ch,N,cC,cI,bu,bI,bL,bE,bG,bK,eb],p [b2,g4,ci,h9,w,bc,g,f,b,r,be,cj,y,j6,h7] [1,gO,390046195,cR,bw,fy,eX,bO,bM,bQ,bR,bS,bP,N,195452800],p [b2,w,ci,h7,i,b0,bc,j7,f,b,r,be,cj,y,h9] [1,bw,390046195,195452800,N,eX,fy,N,bO,bM,bQ,bR,bS,bP,cR],p [b2,w,ci,f,bT,bc,h,b0,b,r,be,cj,y,c,g3] [3,ch,-772465255,bu,8356773760,gx,N,cE,bI,bL,bE,bG,bK,N,cI],p [b2,i,ci,g,w,bc,A,j8,f,b,r,be,cj,y,g3] [1,gO,390046195,23603333120,bw,fy,195452800,N,bO,bM,bQ,bR,bS,bP,dJ],p [b2,c,em,d,i,e,h,l,g,f,b,b3,z,dc,y,eB] [3,N,cI,cC,cI,ch,N,eb,cE,bu,bI,bL,bE,bG,bK,1434181156],p [b2,w,d,b0,bc,h,gD,iq,f,b,b3,z,dc,y,eB] [1,bw,1990920960,hB,fy,1942603840,1942603840,6071581440,bO,bM,bQ,bR,bS,bP,801827692],p [b2,d,w,A,c,bc,h,j9,i,f,b,b3,z,dc,y,eB] [3,gP,ch,cE,N,gx,N,cI,cE,bu,bI,bL,bE,bG,bK,1434181156],p [b2,en,A,d,dY,et,w,i,f,b,r,z,dc,y,f7] [1,N,eX,26437106479,1295204241,fy,bw,gO,bO,bM,bQ,bR,bS,bP,1773129612],p [b2,en,A,d,dY,et,f,w,i,b,r,z,b1,y,h8] [1,N,eX,26437106479,1295204241,fy,bO,bw,gO,bM,bQ,bR,bS,bP,1552557645],p [b2,en,A,d,dY,et,w,i,f,b,r,z,cj,y,fe] [1,N,eX,26437106479,1295204241,fy,bw,gO,bO,bM,bQ,bR,bS,bP,1552557645],p [b2,c,j,g,i,cM,bc,h,A,f,b,w,bU,bt,j2,b5] [3,N,dC,gP,cE,bE,gx,N,8356773760,bu,bI,ch,bK,bL,cI,bG],p [b2,di,b0,eH,bc,h,c,d6,f,b,bh,w,bi,b5,bC] [1,cR,14046771640,3089861020,fy,1560184780,1560184780,1755637580,bO,bM,bR,bw,bQ,bS,bP],p [b2,g2,A,i,bc,h,c,f,b,bh,w,bi,b5,j,d,bC] [3,cI,cE,cE,gx,N,N,bu,bI,bE,ch,bL,bG,dC,gP,bK],p [b2,i,g,d,bc,g5,w,ds,f,b,r,z,ha,y,fe] [3,hz,hz,8159136640,fv,1820718880,ch,14207651680,bu,bI,bL,bE,bG,bK,4657672935],p [b2,hb,d,g,i,bc,g5,w,ds,f,b,r,z,cj,y] [3,4657672935,8159136640,hz,hz,fv,1820718880,ch,14207651680,bu,bI,bL,bE,bG,bK],p [dV,ca,i,c,dT,e,h,dU,b0,f,b6,b9,r,bp,b1,cB] [1,bd,bd,bq,d4,b4,bq,cQ,101440,I,B,J,U,M,D,218889]]
@[reducible] def c16:List FQ.C:=[p [dV,c,dT,e,h,dU,d,f,b6,b9,r,bp,b1,b0,cB] [1,bq,d4,b4,bq,cQ,bd,I,B,J,U,M,D,d4,218889],p [dV,d,b0,c,dT,e,h,dU,f,b6,b9,r,bp,b1,cB] [1,bd,d4,bq,d4,b4,bq,cQ,I,B,J,U,M,D,218889],p [W,eH,em,d,i,c,e,h,g,f,b,r,z,ef,fd,l] [1,454932,361956,bd,1271820,54436,b4,54436,1633776,I,B,J,U,M,D,329440],p [W,c,h6,d,i,g,e,h,em,f,b,r,z,ef,y,l] [1,bq,37911,bd,cQ,d4,b4,bq,cQ,I,B,J,U,M,D,e7],p [W,c,ci,g,i,e,h,d,em,f,b,r,z,cj,y,l] [1,bq,-19605,d4,cQ,b4,bq,bd,cQ,I,B,J,U,M,D,e7],p [W,w,ci,g4,A,bc,d,f,b,r,be,cj,y,j6,h9] [1,b4,31915,eL,dW,dX,eL,I,B,J,U,M,D,br,cJ],p [W,w,ci,i,d,f,bc,j7,b0,b,r,be,cj,y,h9] [1,b4,31915,br,br,I,dX,br,dW,B,J,U,M,D,cJ],p [W,w,ci,d,f,bc,h,c,b0,b,r,be,cj,y,g3] [1,b4,-19605,412160,I,dX,bq,bq,d4,B,J,U,M,D,cQ],p [W,i,ci,g,w,bc,d,j8,f,b,r,be,cj,y,g3] [1,eL,31915,dW,b4,dX,br,br,I,B,J,U,M,D,cJ],p [W,c,em,d,i,e,h,l,g,f,b,b3,z,dc,y,eB] [1,bq,cQ,bd,cQ,b4,bq,e7,d4,I,B,J,U,M,D,37911],p [W,dY,h,gD,fM,bc,w,b0,lT,f,b,b3,z,dc,y,eB] [1,616640,309120,309120,br,dX,b4,615040,br,I,B,J,U,M,D,140951],p [W,d,b0,en,dY,g4,bc,w,f,b,b3,z,dc,y,eB] [1,br,dW,br,cJ,br,dX,b4,I,B,J,U,M,D,140951],p [W,w,b0,dY,g4,bc,en,f,b,b3,z,dc,y,d,eB] [1,b4,dW,cJ,br,dX,br,I,B,J,U,M,D,br,140951],p [W,b0,dY,i,bc,d,w,lU,f,b,b3,z,dc,y,e9] [1,dW,cJ,br,dX,br,b4,br,I,B,J,U,M,D,13609],p [W,w,d,b0,bc,h,gD,iq,f,b,b3,z,dc,y,eB] [1,b4,771200,1233280,dX,154560,154560,462080,I,B,J,U,M,D,63671],p [W,d,w,A,lV,bc,j9,i,f,b,b3,z,dc,y,e9] [1,eL,b4,dW,br,dX,cJ,eL,I,B,J,U,M,D,13609],p [W,en,A,d,dY,et,w,i,f,b,r,z,dc,y,f7] [1,br,dW,2703237,74043,dX,b4,eL,I,B,J,U,M,D,140951],p [W,en,A,d,dY,et,f,w,i,b,r,z,b1,y,h8] [1,br,dW,2703237,74043,dX,I,b4,eL,B,J,U,M,D,122645],p [W,en,A,d,dY,et,w,i,f,b,r,z,cj,y,fe] [1,br,dW,2703237,74043,dX,b4,eL,I,B,J,U,M,D,122645],p [W,di,bX,fM,j,bc,h,c,f,b,bh,w,bi,b5,ja,bC] [1,bd,621440,fT,hp,dX,br,br,I,B,U,b4,J,M,fT,D],p [W,eW,di,A,bc,j,f,b,bh,w,bi,b5,g4,d,bC] [1,br,cJ,dW,dX,gi,I,B,U,b4,J,M,eL,eL,D],p [W,j,di,b0,bc,i,f,b,bh,w,bi,b5,g0,d,bC] [1,gi,cJ,dW,dX,br,I,B,U,b4,J,M,br,br,D],p [W,g2,d,bc,j,ea,i,b,bh,w,bi,b5,jb,f,bC] [1,cJ,br,dX,gi,dW,br,B,U,b4,J,M,br,I,D],p [W,i,g,d,bc,g5,w,ds,f,b,r,z,ha,y,fe] [3,1242880,1242880,2466560,fs,155360,f0,1077920,ec,ev,ey,eu,dP,ew,367935],p [W,hb,d,g,i,bc,g5,w,ds,f,b,r,z,cj,y] [3,367935,2466560,1242880,1242880,fs,155360,f0,1077920,ec,ev,ey,eu,dP,ew]]
@[reducible] def c17:List FQ.C:=[p [cb,fc,d1,g6,b0,e,t,g7,ca,eA,f,b6,b,b3,be,ek,cL,gZ] [1,gq,-18988211760,gq,16347218176,bZ,cA,gq,10798484736,ft,eZ,cg,cn,ck,cl,cm,14280104192,cA],p [cb,d1,cL,gV,e,t,ca,bX,jc,f,b6,b,b3,be,ek,jd,je] [1,-14748901168,bg,hL,bZ,cA,gN,5704254464,cX,cP,cg,cn,ck,cl,cm,cP,cP],p [cb,fc,d1,g6,b0,e,t,g7,ca,eA,f,gZ,b,b3,be,cH,cL,l] [1,gq,-18988211760,gq,16347218176,bZ,cA,gq,10798484736,ft,eZ,cA,cn,ck,cl,cm,14280104192,cg],p [cb,d1,cL,gV,e,t,ca,bX,jc,f,je,b,b3,be,cH,jd,l] [1,-14748901168,bg,hL,bZ,cA,gN,5704254464,cX,cP,cP,cn,ck,cl,cm,cP,cg],p [cb,b0,d,f9,g7,e,t,fc,i,ee,f,b6,b9,r,bp,b1,g6,dQ] [1,55705911296,eS,da,bg,bZ,cA,bg,gm,cX,cP,cg,cn,ck,cl,cm,bg,-8788076642],p [V,fh,cz,d,c,bX,e,t,g,x,o,q,b,r,z,ef,fd,l] [5,hP,bW,dq,da,dm,cW,dp,db,bW,cU,dK,cT,cY,cZ,d0,cV,dn],p [V,c,fh,d,g,bX,e,t,x,cz,o,q,b,r,z,ef,y,l] [5,da,hP,dq,db,dm,cW,dp,bW,bW,cU,dK,cT,cY,cZ,d0,cV,dn],p [V,l,ci,d,lW,el,c,e,t,b0,cz,g,b,r,be,cj,y,fa] [5,dn,fX,dq,bW,cU,da,cW,dp,hE,bW,db,cT,cY,cZ,d0,cV,46667704320],p [V,x,ci,eo,bX,cz,d,t,c,g,o,q,b,r,be,cj,y,eP] [5,bW,fX,-27673781285,dm,bW,dq,dp,da,db,cU,dK,cT,cY,cZ,d0,cV,-60661867797],p [V,dj,g,c,bX,cz,ci,t,d,x,o,q,b,r,be,cj,y,dk] [15,cW,226009930752,139117111296,86449818624,iG,14250176268,128065319424,150611904000,iG,49193806080,278677223424,43733655000,10868524320,2050945170,2354988270,7288942500,-154311822106],p [V,ci,g,c,bX,ep,cz,t,d,x,o,q,b,r,be,cj,y,eQ] [5,fX,db,da,dm,cW,bW,dp,dq,bW,cU,dK,cT,cY,cZ,d0,cV,dn],p [V,i,ci,g,fj,w,c,t,A,cz,cc,f,b,r,be,cj,y,g3] [4,51594772292,-244077515,95409518282,-12951282782,22139025028,29009647306,42239000886,278070798,12951282782,11097466880,13118348288,11662308000,2898273152,546918712,627996872,1943718000,40441245198],p [V,x,ci,w,d,bX,cz,t,c,g,o,q,b,r,z,cj,y,dw] [5,bW,fX,cW,dq,dm,bW,dp,da,db,cU,dK,cT,cY,cZ,d0,cV,60661867797],p [V,dY,cz,b0,d,et,gD,t,en,w,x,f,b,b3,z,dc,y,eB] [3,12055317875,cX,150416889344,14585443469,13878190733,gm,49954866688,44406133248,bV,cX,bx,bn,bk,bl,bm,bj,10733859110],p [V,eP,c,ea,g,eo,d,fj,t,cz,cc,f,b,b3,z,dc,y,e9] [5,-60661867797,da,3831597568,db,-27673781285,dq,ho,dp,bW,hy,cU,cT,cY,cZ,d0,cV,hP],p [V,cz,dj,g,fj,e9,c,t,i,d,cc,f,b,b3,z,dc,y,dk] [15,iG,cW,237504723456,-139560112128,7185211458,139117111296,128065319424,11494792704,150611904000,41615500800,49193806080,43733655000,10868524320,2050945170,2354988270,7288942500,-154311822106],p [V,e9,c,d,g,ep,cz,t,x,fj,o,ea,b,b3,z,dc,y,eQ] [5,hP,da,dq,db,cW,bW,dp,15555901440,-30964135936,cU,2147529728,cT,cY,cZ,d0,cV,dn],p [V,c,j,g,i,b8,e,t,d,cc,f,b,dx,eC,co,cs,dy,l] [3,bg,d7,dE,dO,cD,bV,bY,dh,cy,bx,bn,21086313824,bl,bm,bj,bk,ed],p [V,c,j,g,i,b8,e,t,d,cc,f,b,l,dz,co,cF,cf,bt] [3,bg,d7,dE,dO,cD,bV,bY,dh,cy,bx,bn,ed,22849829654,bm,bj,bl,bk],p [V,c,j,g,i,cM,e,t,d,cc,f,b,l,co,bt,dx,b8,bU] [3,bg,d7,dE,dO,bl,bV,bY,dh,cy,bx,bn,ed,bm,bk,cD,cD,bj],p [V,c,j,g,i,e,t,d,cc,f,b,bh,l,co,bi,dx,b8,bC] [3,bg,d7,dE,dO,bV,bY,dh,cy,bx,bn,bl,ed,bm,bk,cD,cD,bj],p [V,c,j,g,i,b8,e,t,d,cc,f,b,cp,be,l,cs,dx,bt] [3,bg,d7,dE,dO,cD,bV,bY,dh,cy,bx,bn,bm,bl,ed,bj,cD,bk],p [V,c,j,g,i,b8,e,t,d,cc,f,b,cp,dz,l,cF,cf,bt] [3,bg,d7,dE,dO,cD,bV,bY,dh,cy,bx,bn,bm,22849829654,ed,bj,bl,bk],p [V,c,j,g,i,cM,e,t,d,cc,f,b,cp,l,bt,dz,b8,bU] [3,bg,d7,dE,dO,bl,bV,bY,dh,cy,bx,bn,bm,ed,bk,cD,cD,bj],p [V,c,j,g,i,e,t,d,cc,f,b,bh,cp,l,bi,dz,b8,bC] [3,bg,d7,dE,dO,bV,bY,dh,cy,bx,bn,bl,bm,ed,bk,cD,cD,bj],p [V,c,j,g,i,cM,e,t,d,cc,f,b,l,b8,bt,cs,dx,b5] [3,bg,d7,dE,dO,bl,bV,bY,dh,cy,bx,bn,ed,cD,bk,bj,cD,bm],p [V,c,j,g,i,cM,e,t,d,cc,f,b,l,b8,bt,cF,dz,b5] [3,bg,d7,dE,dO,bl,bV,bY,dh,cy,bx,bn,ed,cD,bk,bj,cD,bm],p [V,c,j,g,i,e,t,d,cc,f,b,bh,l,bi,b5,dL,b8,bC] [3,bg,d7,dE,dO,bV,bY,dh,cy,bx,bn,bl,ed,bk,bm,cD,cD,bj],p [V,c,j,g,i,b8,e,t,d,cc,f,b,bh,l,bi,cs,dx,b5] [3,bg,d7,dE,dO,cD,bV,bY,dh,cy,bx,bn,bl,ed,bk,bj,cD,bm],p [V,c,j,g,i,b8,e,t,d,cc,f,b,bh,l,bi,cF,dz,b5] [3,bg,d7,dE,dO,cD,bV,bY,dh,cy,bx,bn,bl,ed,bk,bj,cD,bm],p [V,c,j,g,i,b8,e,t,d,cc,f,b,bh,bU,bi,l,dL,b5] [3,bg,d7,dE,dO,cD,bV,bY,dh,cy,bx,bn,bl,bj,bk,ed,cD,bm],p [V,c,j,d,b0,b8,bc,t,g,ee,f,b,bh,w,bi,b5,eD,bC] [3,bg,d7,dh,19926066176,cD,fw,bY,gU,cy,bx,bn,bl,bV,bk,bm,cD,bj]]
@[reducible] def c18:List FQ.C:=[p [V,c,d,b0,j,bc,t,g,ee,f,b,bh,w,bi,b5,eD,b8,bC] [3,bg,dh,19926066176,d7,fw,bY,gU,cy,bx,bn,bl,bV,bk,bm,cD,cD,bj],p [V,c,j,g,b8,bc,t,i,d,cc,f,b,bh,w,bi,b5,eD,bC] [3,bg,d7,dE,cD,fw,bY,dO,dh,cy,bx,bn,bl,bV,bk,bm,cD,bj],p [V,c,g,j,bc,t,i,d,cc,f,b,bh,w,bi,b5,eD,b8,bC] [3,bg,dE,d7,fw,bY,dO,dh,cy,bx,bn,bl,bV,bk,bm,cD,cD,bj],p [V,d,bz,c,g,g8,e,t,x,l,o,q,b,r,z,cH,cF,hc] [5,21387361792,ho,17555764224,db,dm,cW,hy,hE,dn,cU,6442589184,cT,cY,cZ,d0,cV,fX],p [V,t,bz,c,g,g8,e,d,bU,x,o,q,b,b3,eC,eg,l,hd] [5,hy,ho,17555764224,db,dm,cW,21387361792,cV,hE,cU,6442589184,cT,cY,cZ,d0,dn,fX],p [V,c,g8,x,g,bz,e,t,l,d,o,q,b,r,be,fO,cs,fP] [5,17555764224,dm,hE,db,ho,cW,hy,dn,21387361792,cU,6442589184,cT,cY,cZ,d0,cV,fX],p [V,x,g,ds,d3,bc,t,d,w,bz,el,b0,b,b3,z,b1,y,df] [3,eU,54446926848,eU,bg,fW,fC,dO,bV,46224703488,bx,66003102720,bn,bk,bl,bm,bj,gG],p [V,lX,d,bX,bz,bc,t,w,A,x,f,b,b3,z,b1,y,ds,df] [3,11960240640,54089652224,33153145344,9185873920,fW,fC,bV,47887752704,cX,bx,bn,bk,bl,bm,bj,34412129792,gG],p [V,w,cG,d3,bc,t,d,he,b0,eA,f,b,b3,z,b1,y,bz,df] [3,bV,gj,23186185216,fW,fC,95606741504,29556848640,196674582528,gR,gj,bn,bk,bl,bm,bj,55558244352,gG],p [V,d,w,bz,d3,fl,bc,t,g9,eA,f,b,b3,z,b1,y,A,df] [3,44048858624,bV,83558866944,37186496512,hS,fW,fC,22001034240,gR,gj,bn,bk,bl,bm,bj,145116699648,gG],p [V,g9,d,fl,bz,bc,t,w,d3,eA,f,b,b3,z,b1,y,A,df] [3,22001034240,44048858624,hS,83558866944,fW,fC,bV,37186496512,gR,gj,bn,bk,bl,bm,bj,145116699648,gG],p [V,d3,g,bz,bc,t,d,w,ds,g5,f,b,r,z,ha,y,cc,fe] [3,8346495232,45113385984,25039485696,fW,fC,20936506880,bV,28420311936,419689344,bx,bn,bk,bl,bm,bj,cy,11061675876],p [V,hb,d,d3,bz,bc,t,g5,w,ds,g,f,b,r,z,cj,y,cc] [3,11061675876,20936506880,8346495232,25039485696,fW,fC,419689344,bV,28420311936,45113385984,bx,bn,bk,bl,bm,bj,cy],p [V,x,bz,g,eo,ds,d3,g8,d,c,t,f,b,r,z,eg,eI,eP] [3,cX,iC,44080887296,-16604268771,7942268216,778924648,18316486344,11026969808,3806865408,12996648048,bx,bn,bk,bl,bm,bj,-21196932659],p [V,x,dj,g,ds,d3,bz,g8,d,c,t,f,b,r,z,eg,eI,dk] [3,cX,bZ,44080887296,7942268216,778924648,iC,18316486344,11026969808,3806865408,12996648048,bx,bn,bk,bl,bm,bj,-15662176402],p [V,x,bz,g,ds,ep,d3,g8,d,c,t,f,b,r,z,eg,eI,eQ] [3,cX,iC,44080887296,7942268216,bV,778924648,18316486344,11026969808,3806865408,12996648048,bx,bn,bk,bl,bm,bj,4592663888],p [dR,b0,d,f9,g7,e,fc,i,f,b6,b9,r,bp,b1,g6,dQ] [1,eK,ez,1470720,b7,bN,b7,b7,bv,bB,bH,bF,bJ,bD,b7,-275133],p [ba,fh,cz,A,c,cG,e,h,bT,i,f,b,r,z,ef,fd,l] [1,16259,cd,ej,cr,cd,bN,cr,ei,cd,bv,bB,bH,bF,bJ,bD,e6],p [ba,c,fh,A,bT,e,h,x,cz,o,q,b,r,z,ef,y,l] [1,cr,16259,cd,588288,bN,cr,cd,cd,bv,eT,bB,bH,bF,bJ,bD,e6],p [ba,w,ci,h7,g,b0,c,h,cz,cG,f,b,r,be,cj,y,lY] [12,2246700,-18169,14713810,1266306,9251366,2731222,2731222,1266306,1266306,1896960,1173744,302820,25248,61992,195624,10721280],p [ba,i,ci,eo,cG,cz,A,h,c,bT,f,b,r,be,cj,y,eP] [1,cd,31757,-187225,cd,cd,ej,cr,cr,ei,bv,bB,bH,bF,bJ,bD,-399253],p [ba,dj,bT,c,cG,cz,ci,h,A,i,f,b,r,be,cj,y,dk] [3,bN,849408,f1,915456,915456,95271,f1,1830912,915456,ce,cu,cx,cw,ct,cv,-1010534],p [ba,ci,bT,c,cG,ep,cz,h,A,i,f,b,r,be,cj,y,eQ] [1,31757,ei,cr,cd,bN,cd,cr,ej,cd,bv,bB,bH,bF,bJ,bD,e6],p [ba,i,ci,w,A,cG,cz,h,c,bT,f,b,r,z,cj,y,dw] [1,cd,31757,bN,ej,cd,cd,cr,cr,ei,bv,bB,bH,bF,bJ,bD,399253],p [ba,c,j,g,i,b8,e,h,A,f,b,dx,eC,co,cs,dy,l] [3,b7,er,e1,dl,du,cK,b7,dI,ce,cu,687175,cw,ct,cv,cx,eh],p [ba,c,j,g,i,b8,e,h,A,f,b,l,dz,co,cF,cf,bt] [3,b7,er,e1,dl,du,cK,b7,dI,ce,cu,eh,756568,ct,cv,cw,cx],p [ba,c,j,g,i,cM,e,h,A,f,b,l,co,bt,dx,b8,bU] [3,b7,er,e1,dl,cw,cK,b7,dI,ce,cu,eh,ct,cx,du,du,cv],p [ba,c,j,g,i,e,h,A,f,b,bh,l,co,bi,dx,b8,bC] [3,b7,er,e1,dl,cK,b7,dI,ce,cu,cw,eh,ct,cx,du,du,cv],p [ba,c,j,g,i,b8,e,h,A,f,b,cp,be,l,cs,dx,bt] [3,b7,er,e1,dl,du,cK,b7,dI,ce,cu,ct,cw,eh,cv,du,cx],p [ba,c,j,g,i,b8,e,h,A,f,b,cp,dz,l,cF,cf,bt] [3,b7,er,e1,dl,du,cK,b7,dI,ce,cu,ct,756568,eh,cv,cw,cx],p [ba,c,j,g,i,cM,e,h,A,f,b,cp,l,bt,dz,b8,bU] [3,b7,er,e1,dl,cw,cK,b7,dI,ce,cu,ct,eh,cx,du,du,cv],p [ba,c,j,g,i,e,h,A,f,b,bh,cp,l,bi,dz,b8,bC] [3,b7,er,e1,dl,cK,b7,dI,ce,cu,cw,ct,eh,cx,du,du,cv]]
@[reducible] def c19:List FQ.C:=[p [ba,c,j,g,i,cM,e,h,A,f,b,l,b8,bt,cs,dx,b5] [3,b7,er,e1,dl,cw,cK,b7,dI,ce,cu,eh,du,cx,cv,du,ct],p [ba,c,j,g,i,cM,e,h,A,f,b,l,b8,bt,cF,dz,b5] [3,b7,er,e1,dl,cw,cK,b7,dI,ce,cu,eh,du,cx,cv,du,ct],p [ba,c,j,g,i,dL,e,h,A,f,b,l,b8,bU,cf,dy,b5] [3,b7,er,e1,dl,680863,cK,b7,dI,ce,cu,eh,du,cv,cw,cx,ct],p [ba,c,j,g,i,b8,e,h,A,f,b,bh,l,bi,cs,dx,b5] [3,b7,er,e1,dl,du,cK,b7,dI,ce,cu,cw,eh,cx,cv,du,ct],p [ba,c,j,g,i,b8,e,h,A,f,b,bh,l,bi,cF,dz,b5] [3,b7,er,e1,dl,du,cK,b7,dI,ce,cu,cw,eh,cx,cv,du,ct],p [ba,c,j,g,i,b8,e,h,A,f,b,bh,bU,bi,l,dL,b5] [3,b7,er,e1,dl,du,cK,b7,dI,ce,cu,cw,cv,cx,eh,du,ct],p [ba,j4,x,q,o,A,c,e,h,bX,l,bz,b,b3,z,j5,y,e9] [1,gr,403200,ez,bv,ez,gr,bN,gr,1470720,408124,-403200,bB,bH,bF,bJ,bD,129805],p [ba,A,bz,c,bT,e,h,x,l,o,q,b,r,z,cH,cF,hc] [1,cd,hm,cr,588288,bN,cr,cd,e6,bv,eT,bB,bH,bF,bJ,bD,31757],p [ba,h,bz,c,bT,e,A,bU,x,o,q,b,b3,eC,eg,l,hd] [1,cr,hm,cr,588288,bN,cd,bD,cd,bv,eT,bB,bH,bF,bJ,e6,31757],p [ba,bX,c,lZ,cG,bz,e,h,l,A,f,b,r,be,fO,cs,fP] [1,1067520,gr,980480,ez,-893440,bN,gr,1388604,ez,bv,bB,bH,bF,bJ,bD,129805],p [ba,A,bz,i,c,fj,e,ea,h,l,f,b,r,be,fO,cs,fP] [1,ez,hm,588288,cr,hm,bN,-283136,cr,e6,bv,bB,bH,bF,bJ,bD,31757],p [ba,cc,bT,bz,bc,A,w,d3,il,x,b,b3,z,b1,y,el,df] [1,1470720,980480,b7,gn,bv,bN,245120,814400,bv,bB,bH,bF,bJ,bD,972480,fr],p [ba,bT,ds,d3,bc,A,w,bz,fJ,i,b,b3,z,b1,y,df] [1,458240,cO,87040,gn,gs,bN,261120,bv,gs,bB,bH,bF,bJ,bD,fr],p [ba,x,g,jf,d3,e,l,d,o,q,b,b3,z,b1,y,o0,df] [3,4412160,948480,1731840,ez,cK,2378932,4302080,ce,12288000,cu,cx,cw,ct,cv,6144000,-345945],p [ba,bz,b0,bT,i,bc,jf,w,f,b,b3,z,b1,y,o1,df] [1,288640,eK,gh,b7,788331,288640,bN,bv,bB,bH,bF,bJ,bD,604800,fr],p [ba,bz,ds,ea,i,bc,A,w,f,b,b3,z,b1,y,fj,df] [1,87040,gr,-1067520,980480,gn,ez,bN,bv,bB,bH,bF,bJ,bD,87040,fr],p [ba,w,cG,d3,bc,i,he,b0,f,b,b3,z,b1,y,bz,df] [1,bN,bv,245120,gn,600960,379520,2166400,bv,bB,bH,bF,bJ,bD,b7,fr],p [ba,bT,l,fl,b0,i,e,bz,jg,f,b,b3,z,b1,y,df] [1,gh,234044,cO,eK,b7,bN,-316160,gh,bv,bB,bH,bF,bJ,bD,187085],p [ba,jg,bz,A,fl,df,e,b0,f,b,b3,z,b1,y,i,l] [1,gh,-316160,gh,cO,187085,bN,b7,bv,bB,bH,bF,bJ,bD,eK,234044],p [ba,i,d3,bz,A,bc,bT,w,ds,f,b,r,z,ha,y,fe] [1,gs,87040,261120,gs,gn,458240,bN,cO,bv,bB,bH,bF,bJ,bD,115315],p [ba,hb,bz,d3,i,A,bc,bT,w,ds,f,b,r,z,cj,y] [1,115315,261120,87040,gs,gs,gn,458240,bN,cO,bv,bB,bH,bF,bJ,bD],p [ba,i,bz,bT,eo,cG,d3,h,A,c,f,b,r,z,eg,eI,eP] [3,1772895,-343830,246025,-561675,820185,158785,gv,2593080,gv,ce,cu,cx,cw,ct,cv,-689647],p [ba,i,dj,bT,cG,d3,bz,h,A,c,f,b,r,z,eg,eI,dk] [3,1772895,bN,246025,820185,158785,-343830,gv,2593080,gv,ce,cu,cx,cw,ct,cv,-502422],p [ba,i,bz,bT,cG,ep,d3,h,A,c,f,b,r,z,eg,eI,eQ] [3,1772895,-343830,246025,820185,cK,158785,gv,2593080,gv,ce,cu,cx,cw,ct,cv,127972],p [dS,b0,d,f9,g7,e,fc,i,f,b6,b9,r,bp,b1,g6,dQ] [1,eX,gf,19669808320,N,bw,N,N,bO,bM,bQ,bR,bS,bP,N,-3715733452],p [b2,fh,cz,d,c,e,h,g,x,o,q,b,r,z,ef,fd,l] [1,hJ,bo,cR,bA,bw,bA,bo,bo,bO,de,bM,bQ,bR,bS,bP,dt],p [b2,c,fh,d,g,e,h,x,cz,o,q,b,r,z,ef,y,l] [1,bA,hJ,cR,bo,bw,bA,bo,bo,bO,de,bM,bQ,bR,bS,bP,dt],p [b2,x,ci,eo,cz,d,h,c,g,o,q,b,r,be,cj,y,eP] [1,bo,gp,-2368665290,bo,cR,bA,bA,bo,bO,de,bM,bQ,bR,bS,bP,-5229165905],p [b2,dj,g,c,cz,ci,h,d,x,o,q,b,r,be,cj,y,dk] [3,bw,gg,ht,gg,1243269561,ht,cC,gg,bu,23896293888,bI,bL,bE,bG,bK,-13318832425],p [b2,ci,g,c,ep,cz,h,d,x,o,q,b,r,be,cj,y,eQ] [1,gp,bo,bA,bw,bo,bA,cR,bo,bO,de,bM,bQ,bR,bS,bP,dt],p [b2,x,ci,w,d,cz,h,c,g,o,q,b,r,z,cj,y,dw] [1,bo,gp,bw,cR,bo,bA,bA,bo,bO,de,bM,bQ,bR,bS,bP,5229165905],p [b2,cz,b0,dY,A,gD,c,h,w,eB,f,b,b3,z,dc,y,cG] [4,5667546718,48470838554,15445006566,5667546718,5956639352,4307550250,10264189602,9474661160,1960423647,ib,5025808872,1229363020,226972244,294095956,837634812,5667546718]]
@[reducible] def c20:List FQ.C:=[p [b2,eP,c,x,eo,g,h,d,cz,o,q,b,b3,z,dc,y,e9] [1,-5229165905,bA,bo,-2368665290,bo,bA,cR,bo,bO,de,bM,bQ,bR,bS,bP,hJ],p [b2,cz,dj,g,e9,c,h,x,d,o,q,b,b3,z,dc,y,dk] [3,gg,bw,gg,581553660,ht,ht,gg,cC,bu,23896293888,bI,bL,bE,bG,bK,-13318832425],p [b2,x,e9,d,ep,cz,h,c,g,o,q,b,b3,z,dc,y,eQ] [1,bo,hJ,cR,bw,bo,bA,bA,bo,bO,de,bM,bQ,bR,bS,bP,dt],p [b2,c,j,g,i,b8,e,h,d,f,b,dx,eC,co,cs,dy,l] [3,N,dC,cE,cI,cS,ch,N,cC,bu,bI,9156651815,bE,bG,bK,bL,eb],p [b2,c,j,g,i,b8,e,h,d,f,b,l,dz,co,cF,cf,bt] [3,N,dC,cE,cI,cS,ch,N,cC,bu,bI,eb,9908444897,bG,bK,bE,bL],p [b2,c,j,g,i,cM,e,h,d,f,b,l,co,bt,dx,b8,bU] [3,N,dC,cE,cI,bE,ch,N,cC,bu,bI,eb,bG,bL,cS,cS,bK],p [b2,c,j,g,i,e,h,d,f,b,bh,l,co,bi,dx,b8,bC] [3,N,dC,cE,cI,ch,N,cC,bu,bI,bE,eb,bG,bL,cS,cS,bK],p [b2,c,j,g,i,b8,e,h,d,f,b,cp,be,l,cs,dx,bt] [3,N,dC,cE,cI,cS,ch,N,cC,bu,bI,bG,bE,eb,bK,cS,bL],p [b2,c,j,g,i,b8,e,h,d,f,b,cp,dz,l,cF,cf,bt] [3,N,dC,cE,cI,cS,ch,N,cC,bu,bI,bG,9908444897,eb,bK,bE,bL],p [b2,c,j,g,i,cM,e,h,d,f,b,cp,l,bt,dz,b8,bU] [3,N,dC,cE,cI,bE,ch,N,cC,bu,bI,bG,eb,bL,cS,cS,bK],p [b2,c,j,g,i,e,h,d,f,b,bh,cp,l,bi,dz,b8,bC] [3,N,dC,cE,cI,ch,N,cC,bu,bI,bE,bG,eb,bL,cS,cS,bK],p [b2,c,j,g,i,cM,e,h,d,f,b,l,b8,bt,cs,dx,b5] [3,N,dC,cE,cI,bE,ch,N,cC,bu,bI,eb,cS,bL,bK,cS,bG],p [b2,c,j,g,i,cM,e,h,d,f,b,l,b8,bt,cF,dz,b5] [3,N,dC,cE,cI,bE,ch,N,cC,bu,bI,eb,cS,bL,bK,cS,bG],p [b2,c,j,g,i,e,h,d,f,b,bh,l,bi,b5,dL,b8,bC] [3,N,dC,cE,cI,ch,N,cC,bu,bI,bE,eb,bL,bG,cS,cS,bK],p [b2,c,j,g,i,b8,e,h,d,f,b,bh,l,bi,cs,dx,b5] [3,N,dC,cE,cI,cS,ch,N,cC,bu,bI,bE,eb,bL,bK,cS,bG],p [b2,c,j,g,i,b8,e,h,d,f,b,bh,l,bi,cF,dz,b5] [3,N,dC,cE,cI,cS,ch,N,cC,bu,bI,bE,eb,bL,bK,cS,bG],p [b2,c,j,g,i,b8,e,h,d,f,b,bh,bU,bi,l,dL,b5] [3,N,dC,cE,cI,cS,ch,N,cC,bu,bI,bE,bK,bL,eb,cS,bG],p [b2,c,j,g,i,b8,bc,h,d,f,b,bh,w,bi,b5,eD,bC] [3,N,dC,cE,cI,cS,gx,N,cC,bu,bI,bE,ch,bL,bG,cS,bK],p [b2,c,g,j,bc,h,i,d,f,b,bh,w,bi,b5,eD,b8,bC] [3,N,cE,dC,gx,N,cI,cC,bu,bI,bE,ch,bL,bG,cS,cS,bK],p [b2,d,bz,c,g,e,h,x,l,o,q,b,r,z,cH,cF,hc] [1,cR,iE,bA,bo,bw,bA,bo,dt,bO,de,bM,bQ,bR,bS,bP,gp],p [b2,h,bz,c,g,e,d,bU,x,o,q,b,b3,eC,eg,l,hd] [1,bA,iE,bA,bo,bw,cR,bP,bo,bO,de,bM,bQ,bR,bS,dt,gp],p [b2,c,x,g,bz,e,h,l,d,o,q,b,r,be,fO,cs,fP] [1,bA,bo,bo,iE,bw,bA,dt,cR,bO,de,bM,bQ,bR,bS,bP,gp],p [b2,x,g,ds,d3,bc,d,w,bz,el,b0,b,b3,z,b1,y,df] [3,dJ,dJ,dJ,N,fv,4030159040,ch,19182268480,bu,46622492160,bI,bL,bE,bG,bK,gc],p [b2,g,b0,d,d3,bz,bc,w,cG,f,b,b3,z,b1,y,df] [3,bu,65202891360,1965670240,9834904160,23311246080,fv,ch,bu,bu,bI,bL,bE,bG,bK,gc],p [b2,ea,ds,i,bz,bc,w,d,f,b,b3,z,b1,y,fj,df] [3,-7282875520,19669808320,gQ,gQ,fv,ch,cC,bu,bI,bL,bE,bG,bK,gQ,gc],p [b2,w,cG,d3,bc,d,he,b0,f,b,b3,z,b1,y,bz,df] [3,ch,bu,9834904160,fv,11255869840,3096733200,74493090960,bu,bI,bL,bE,bG,bK,23311246080,gc],p [b2,i,w,bz,d3,fl,bc,g9,f,b,b3,z,b1,y,A,df] [3,5536270560,ch,fV,hB,12386932800,fv,13695407200,bu,bI,bL,bE,bG,bK,57700950560,gc],p [b2,g9,i,fl,bz,bc,w,d3,f,b,b3,z,b1,y,A,df] [3,13695407200,5536270560,12386932800,fV,fv,ch,hB,bu,bI,bL,bE,bG,bK,57700950560,gc],p [b2,x,bz,g,eo,ds,h,d,c,o,q,b,r,z,eg,eI,eP] [3,gy,iF,gy,-7105995870,4144231870,gA,cC,gA,bu,13950137400,bI,bL,bE,bG,bK,-9056726723],p [b2,x,dj,g,ds,bz,h,d,c,o,q,b,r,z,eg,eI,dk] [3,gy,bw,gy,4144231870,iF,gA,cC,gA,bu,13950137400,bI,bL,bE,bG,bK,-6688061433],p [b2,x,bz,g,ds,ep,h,d,c,o,q,b,r,z,eg,eI,eQ] [3,gy,iF,gy,4144231870,ch,gA,cC,gA,bu,13950137400,bI,bL,bE,bG,bK,1950730853],p [dV,b0,d,f9,g7,e,fc,i,f,b6,b9,r,bp,b1,g6,dQ] [1,dW,bd,1544000,br,b4,br,br,I,B,J,U,M,D,br,-295511]]
@[reducible] def c21:List FQ.C:=[p [W,fh,cz,d,c,e,h,g,x,o,q,b,r,z,ef,fd,l] [1,13449,bf,bd,bs,b4,bs,bf,bf,I,d5,B,J,U,M,D,dD],p [W,c,fh,d,g,e,h,x,cz,o,q,b,r,z,ef,y,l] [1,bs,13449,bd,bf,b4,bs,bf,bf,I,d5,B,J,U,M,D,dD],p [W,x,ci,eo,cz,d,h,c,g,o,q,b,r,be,cj,y,eP] [1,bf,31755,hk,bf,bd,bs,bs,bf,I,d5,B,J,U,M,D,-382843],p [W,dj,g,c,cz,ci,h,d,x,o,q,b,r,be,cj,y,dk] [1,fD,bf,bs,bf,31755,bs,bd,bf,I,d5,B,J,U,M,D,-329178],p [W,ci,g,c,ep,cz,h,d,x,o,q,b,r,be,cj,y,eQ] [1,31755,bf,bs,b4,bf,bs,bd,bf,I,d5,B,J,U,M,D,dD],p [W,x,ci,w,d,cz,h,c,g,o,q,b,r,z,cj,y,dw] [1,bf,31755,b4,bd,bf,bs,bs,bf,I,d5,B,J,U,M,D,382843],p [W,eP,c,x,eo,g,h,d,cz,o,q,b,b3,z,dc,y,e9] [1,-382843,bs,bf,hk,bf,bs,bd,bf,I,d5,B,J,U,M,D,13449],p [W,cz,dj,g,e9,c,h,x,d,o,q,b,b3,z,dc,y,dk] [1,bf,fD,bf,13449,bs,bs,bf,bd,I,d5,B,J,U,M,D,-329178],p [W,x,e9,d,ep,cz,h,c,g,o,q,b,b3,z,dc,y,eQ] [1,bf,13449,bd,b4,bf,bs,bs,bf,I,d5,B,J,U,M,D,dD],p [W,c,j,g,i,b8,e,h,d,f,b,dx,eC,co,cs,dy,l] [1,bq,dN,d4,cQ,cN,b4,bq,bd,I,B,232675,U,M,D,J,e7],p [W,c,j,g,i,b8,e,h,d,f,b,l,dz,co,cF,cf,bt] [1,bq,dN,d4,cQ,cN,b4,bq,bd,I,B,e7,249052,M,D,U,J],p [W,c,j,g,i,cM,e,h,d,f,b,l,co,bt,dx,b8,bU] [1,bq,dN,d4,cQ,U,b4,bq,bd,I,B,e7,M,J,cN,cN,D],p [W,c,j,g,i,e,h,d,f,b,bh,l,co,bi,dx,b8,bC] [1,bq,dN,d4,cQ,b4,bq,bd,I,B,U,e7,M,J,cN,cN,D],p [W,c,j,g,i,b8,e,h,d,f,b,cp,be,l,cs,dx,bt] [1,bq,dN,d4,cQ,cN,b4,bq,bd,I,B,M,U,e7,D,cN,J],p [W,c,j,g,i,b8,e,h,d,f,b,cp,dz,l,cF,cf,bt] [1,bq,dN,d4,cQ,cN,b4,bq,bd,I,B,M,249052,e7,D,U,J],p [W,c,j,g,i,cM,e,h,d,f,b,cp,l,bt,dz,b8,bU] [1,bq,dN,d4,cQ,U,b4,bq,bd,I,B,M,e7,J,cN,cN,D],p [W,c,j,g,i,e,h,d,f,b,bh,cp,l,bi,dz,b8,bC] [1,bq,dN,d4,cQ,b4,bq,bd,I,B,U,M,e7,J,cN,cN,D],p [W,c,j,g,i,cM,e,h,d,f,b,l,b8,bt,cs,dx,b5] [1,bq,dN,d4,cQ,U,b4,bq,bd,I,B,e7,cN,J,D,cN,M],p [W,c,j,g,i,cM,e,h,d,f,b,l,b8,bt,cF,dz,b5] [1,bq,dN,d4,cQ,U,b4,bq,bd,I,B,e7,cN,J,D,cN,M],p [W,c,j,g,i,dL,e,h,d,f,b,l,b8,bU,cf,dy,b5] [1,bq,dN,d4,cQ,224927,b4,bq,bd,I,B,e7,cN,D,U,J,M],p [W,c,j,g,i,e,h,d,f,b,bh,l,bi,b5,dL,b8,bC] [1,bq,dN,d4,cQ,b4,bq,bd,I,B,U,e7,J,M,cN,cN,D],p [W,c,j,g,i,b8,e,h,d,f,b,bh,l,bi,cs,dx,b5] [1,bq,dN,d4,cQ,cN,b4,bq,bd,I,B,U,e7,J,D,cN,M],p [W,c,j,g,i,b8,e,h,d,f,b,bh,l,bi,cF,dz,b5] [1,bq,dN,d4,cQ,cN,b4,bq,bd,I,B,U,e7,J,D,cN,M],p [W,c,j,g,i,b8,e,h,d,f,b,bh,bU,bi,l,dL,b5] [1,bq,dN,d4,cQ,cN,b4,bq,bd,I,B,U,D,J,e7,cN,M],p [W,c,j,g,i,b8,bc,h,d,f,b,bh,w,bi,b5,eD,bC] [1,bq,dN,d4,cQ,cN,dX,bq,bd,I,B,U,b4,J,M,cN,D],p [W,c,g,b0,j,bc,h,d,f,b,bh,w,bi,b5,eD,b8,bC] [1,bq,cQ,cQ,dN,dX,bq,bd,I,B,U,b4,J,M,cN,cN,D],p [W,c,g,j,bc,h,i,d,f,b,bh,w,bi,b5,eD,b8,bC] [1,bq,d4,dN,dX,bq,cQ,bd,I,B,U,b4,J,M,cN,cN,D],p [W,d,bz,c,g,e,h,x,l,o,q,b,r,z,cH,cF,hc] [1,bd,-308160,bs,bf,b4,bs,bf,dD,I,d5,B,J,U,M,D,31755],p [W,h,bz,c,g,e,d,bU,x,o,q,b,b3,eC,eg,l,hd] [1,bs,-308160,bs,bf,b4,bd,D,bf,I,d5,B,J,U,M,dD,31755],p [W,c,x,g,bz,e,h,l,d,o,q,b,r,be,fO,cs,fP] [1,bs,bf,bf,-308160,b4,bs,dD,bd,I,d5,B,J,U,M,D,31755],p [W,x,g,ds,d3,bc,d,w,bz,el,b0,b,b3,z,b1,y,df] [3,cJ,cJ,cJ,br,fs,2159040,f0,1547200,ec,3709440,ev,ey,eu,dP,ew,gb],p [W,g,b0,cG,d3,bz,bc,w,d,f,b,b3,z,b1,y,df] [3,ec,5093280,ec,772000,1854720,fs,f0,2005280,ec,ev,ey,eu,dP,ew,gb]]
@[reducible] def c22:List FQ.C:=[p [W,ea,ds,i,bz,bc,w,d,f,b,b3,z,b1,y,fj,df] [3,-621440,1544000,310720,310720,fs,f0,f5,ec,ev,ey,eu,dP,ew,310720,gb],p [W,w,cG,d3,bc,d,he,b0,f,b,b3,z,b1,y,bz,df] [3,f0,ec,772000,fs,2697200,230640,5785200,ec,ev,ey,eu,dP,ew,1854720,gb],p [W,d,w,bz,d3,fl,bc,g9,f,b,b3,z,b1,y,A,df] [3,1230080,f0,f5,1233280,922560,fs,fT,ec,ev,ey,eu,dP,ew,4318080,gb],p [W,g9,d,fl,bz,bc,w,d3,f,b,b3,z,b1,y,A,df] [3,fT,1230080,922560,f5,fs,f0,1233280,ec,ev,ey,eu,dP,ew,4318080,gb],p [W,x,bz,g,eo,ds,h,d,c,o,q,b,r,z,eg,eI,eP] [1,gk,-223480,gk,hk,105850,gl,bd,gl,I,362920,B,J,U,M,D,-213483],p [W,x,dj,g,ds,bz,h,d,c,o,q,b,r,z,eg,eI,dk] [1,gk,fD,gk,105850,-223480,gl,bd,gl,I,362920,B,J,U,M,D,-159818],p [W,x,bz,g,ds,ep,h,d,c,o,q,b,r,z,eg,eI,eQ] [1,gk,-223480,gk,105850,b4,gl,bd,gl,I,362920,B,J,U,M,D,52488]]
@[reducible] def c23:List FQ.C:=[p [V,j,g,c,bX,bb,e,t,d,x,o,q,b,dA,eC,co,cs,dg,l] [5,e5,db,da,dm,d9,cW,dp,dq,bW,cU,dK,cT,8007167904,cZ,d0,cV,cY,dn],p [V,j,g,c,bX,bb,e,t,d,x,o,q,b,l,dB,co,cF,cq,bt] [5,e5,db,da,dm,d9,cW,dp,dq,bW,cU,dK,cT,dn,10946360954,d0,cV,cZ,cY],p [V,j,g,c,bX,dL,e,t,d,dZ,o,q,b,l,eR,co,cf,dy,bU] [5,e5,db,da,dm,i8,cW,dp,dq,bW,cU,dK,cT,dn,d9,d0,cZ,cY,cV],p [V,c,j,g,bX,cM,e,t,d,o,q,b,l,bb,co,bt,dA,x,bU] [5,da,e5,db,dm,cZ,cW,dp,dq,cU,dK,cT,dn,d9,d0,cY,d9,bW,cV],p [V,j,g,c,d6,bb,e,t,d,x,o,q,b,di,w,co,cq,dg,bC] [3,hn,hX,hN,hF,hQ,hv,hW,hH,hr,bx,hV,bn,hs,hA,bm,bl,bk,bj],p [V,c,j,g,bX,bb,e,t,d,o,q,b,bh,l,co,bi,dA,x,bC] [5,da,e5,db,dm,d9,cW,dp,dq,cU,dK,cT,cZ,dn,d0,cY,d9,bW,cV],p [V,j,g,c,bX,bb,e,t,d,x,o,q,b,cp,be,l,cs,dA,bt] [5,e5,db,da,dm,d9,cW,dp,dq,bW,cU,dK,cT,d0,cZ,dn,cV,d9,cY],p [V,j,g,c,bX,bb,e,t,d,x,o,q,b,cp,dB,l,cF,cq,bt] [5,e5,db,da,dm,d9,cW,dp,dq,bW,cU,dK,cT,d0,10946360954,dn,cV,cZ,cY],p [V,j,g,c,bX,dL,e,t,d,dZ,o,q,b,cp,eR,l,cf,dy,bU] [5,e5,db,da,dm,i8,cW,dp,dq,bW,cU,dK,cT,d0,d9,dn,cZ,cY,cV],p [V,c,j,g,bX,cM,e,t,d,o,q,b,cp,bb,l,bt,dB,x,bU] [5,da,e5,db,dm,cZ,cW,dp,dq,cU,dK,cT,d0,d9,dn,cY,d9,bW,cV],p [V,j,g,c,d6,bb,e,t,d,x,o,q,b,di,cp,w,cq,dg,bC] [3,hn,hX,hN,hF,hQ,hv,hW,hH,hr,bx,hV,bn,hs,bm,hA,bl,bk,bj],p [V,c,j,g,bX,bb,e,t,d,o,q,b,bh,cp,l,bi,dB,x,bC] [5,da,e5,db,dm,d9,cW,dp,dq,cU,dK,cT,cZ,d0,dn,cY,d9,bW,cV],p [V,j,g,c,bX,cM,e,t,d,x,o,q,b,l,bb,bt,cs,dA,b5] [5,e5,db,da,dm,cZ,cW,dp,dq,bW,cU,dK,cT,dn,d9,cY,cV,d9,d0],p [V,j,g,c,bX,cM,e,t,d,x,o,q,b,l,bb,bt,cF,dB,b5] [5,e5,db,da,dm,cZ,cW,dp,dq,bW,cU,dK,cT,dn,d9,cY,cV,d9,d0],p [V,j,g,c,bX,dL,e,t,d,dZ,o,q,b,l,eR,bU,cf,dy,b5] [5,e5,db,da,dm,i8,cW,dp,dq,bW,cU,dK,cT,dn,d9,cV,cZ,cY,d0],p [V,c,j,g,bX,dL,e,t,d,o,q,b,l,eR,bU,cf,dy,dZ,b5] [5,da,e5,db,dm,i8,cW,dp,dq,cU,dK,cT,dn,d9,cV,cZ,cY,bW,d0],p [V,j,jh,d,dL,e,bX,dg,eA,f,b,l,dF,bU,cq,c,b8,g,b5] [1,hj,bY,gd,hw,bZ,74831144448,cn,ft,eZ,cg,42281008176,ic,cm,ck,cA,hw,59288407552,cl],p [V,ji,j,d,dy,eE,e,t,iu,eA,f,b,l,b8,bU,cf,g,dF,b5] [1,bg,3770513616,59894783488,cn,hU,bZ,cA,49853989888,ft,eZ,cg,106364663856,ic,cm,ck,55705911296,hU,cl],p [V,j,d,dy,eE,e,bX,c,g,jh,b,l,b8,bU,cf,fa,dF,f,b5] [1,hj,gd,cn,hw,bZ,74831144448,cA,59288407552,bY,cg,42281008176,ic,cm,ck,cX,hw,cP,cl],p [V,j,d,iu,g,dL,e,t,ji,dg,el,b,l,dF,bU,cq,b8,fa,b5] [1,3770513616,59894783488,49853989888,55705911296,hU,bZ,cA,bg,cn,cP,cg,106364663856,ic,cm,ck,hU,eU,cl],p [V,j,g,c,d6,bb,e,t,d,x,o,q,b,di,w,cq,b5,dg,bC] [3,hn,hX,hN,hF,hQ,hv,hW,hH,hr,bx,hV,bn,hs,hA,bl,bm,bk,bj],p [V,c,j,g,bX,bb,e,t,d,o,q,b,bh,l,bi,b5,eE,x,bC] [5,da,e5,db,dm,d9,cW,dp,dq,cU,dK,cT,cZ,dn,cY,d0,d9,bW,cV],p [V,j,g,c,bX,bb,e,t,d,x,o,q,b,bh,l,bi,cs,dA,b5] [5,e5,db,da,dm,d9,cW,dp,dq,bW,cU,dK,cT,cZ,dn,cY,cV,d9,d0],p [V,j,g,c,bX,bb,e,t,d,x,o,q,b,bh,l,bi,cF,dB,b5] [5,e5,db,da,dm,d9,cW,dp,dq,bW,cU,dK,cT,cZ,dn,cY,cV,d9,d0],p [V,j,g,c,bX,bb,e,t,d,x,o,q,b,bh,bU,bi,l,eE,b5] [5,e5,db,da,dm,d9,cW,dp,dq,bW,cU,dK,cT,cZ,cV,cY,dn,d9,d0],p [V,c,j,g,d6,bb,e,t,d,o,q,b,di,w,cq,b5,dg,x,bC] [3,hN,hn,hX,hF,hQ,hv,hW,hH,bx,hV,bn,hs,hA,bl,bm,bk,hr,bj],p [V,c,j,g,i,b8,d,t,w,cc,f,b,e2,dM,cf,eD,dy,dF,dw] [3,bg,d7,dE,dO,hM,dh,bY,bV,cy,bx,bn,bm,bj,bl,16347554828,bk,fu,8222931267],p [V,c,dG,g,dM,j,t,d,di,f,b,dH,eo,d6,cf,e2,dF,cc,dw] [3,bg,bk,29419957124,bj,d7,bY,14076838082,16045542718,bx,bn,fz,-16604268771,27648508734,bl,bm,fu,cy,8222931267],p [V,c,dG,d,b0,dj,dM,t,g,ee,f,b,dH,j,gE,cf,e2,dF,dk] [3,bg,bk,dh,19926066176,bZ,bj,bY,gU,cy,bx,bn,fz,d7,hM,bl,bm,cD,ga],p [V,dG,di,ee,b0,dH,eF,t,c,eW,eN,f,b,f4,dj,cq,eG,j,dk] [3,bk,dh,fU,158630701056,fu,bj,51314727936,fU,42991627776,6201341952,bx,bn,fz,bZ,bl,bm,9189782640,ga],p [V,c,dG,d,el,dj,dM,t,cc,g,b,dH,j,gE,cf,e2,dF,bX,dk] [3,bg,bk,dh,bx,bZ,bj,bY,hS,gU,bn,fz,d7,hM,bl,bm,cD,8074556416,ga],p [V,j3,dG,d,eN,el,dH,eF,t,cc,A,o3,b,f4,dj,cq,eG,j,dk] [3,121561347072,bk,103236389376,55558244352,bx,fu,bj,fC,94003725312,gU,hS,bn,fz,bZ,bl,bm,11311540848,ga]]
@[reducible] def c24:List FQ.C:=[p [V,c,dG,g,dj,dM,t,i,d,cc,f,b,dH,j,gE,cf,e2,dF,dk] [3,bg,bk,dE,bZ,bj,bY,dO,dh,cy,bx,bn,fz,d7,hM,bl,bm,cD,ga],p [V,dG,g2,A,i,dH,eF,t,c,cc,f,b,f4,j,dj,cq,eG,d,dk] [3,bk,bW,dE,i4,fu,bj,bY,bg,cy,bx,bn,fz,d7,bZ,bl,bm,68319318016,ga],p [V,c,dG,g,ep,dM,t,d,di,f,b,dH,j,d6,cf,e2,dF,cc,w] [3,bg,bk,29419957124,8222931267,bj,bY,14076838082,16045542718,bx,bn,fz,d7,27648508734,bl,bm,fu,cy,8381337504],p [ba,j,bT,c,cG,bb,e,h,A,i,f,b,dA,eC,co,cs,dg,l] [1,eJ,ei,cr,cd,e8,bN,cr,ej,cd,bv,bB,51053,bF,bJ,bD,bH,e6],p [ba,j,bT,c,cG,bb,e,h,A,i,f,b,l,dB,co,cF,cq,bt] [1,eJ,ei,cr,cd,e8,bN,cr,ej,cd,bv,bB,e6,74184,bJ,bD,bF,bH],p [ba,j,bT,c,cG,eE,e,h,A,i,f,b,l,bb,co,cq,dg,bU] [1,eJ,ei,cr,cd,48949,bN,cr,ej,cd,bv,bB,e6,e8,bJ,bF,bH,bD],p [ba,c,j,bT,cM,e,h,i,A,o,cG,b,l,bb,co,bt,dA,x,bU] [3,f1,381084,1165568,cw,cK,f1,eT,1514752,ce,eT,cu,636084,fx,ct,cx,fx,cO,cv],p [ba,eH,bT,c,cG,bb,e,h,A,i,f,b,e0,w,co,cq,dg,bC] [1,10508,8064,225376,109356,27339,7661,225376,885376,776020,bv,bB,322824,179564,bJ,bF,bH,bD],p [ba,c,j,bT,bb,e,h,i,A,o,cG,b,bh,l,co,bi,dA,x,bC] [3,f1,381084,1165568,fx,cK,f1,eT,1514752,ce,eT,cu,cw,636084,ct,cx,fx,cO,cv],p [ba,j,bT,c,cG,bb,e,h,A,i,f,b,cp,be,l,cs,dA,bt] [1,eJ,ei,cr,cd,e8,bN,cr,ej,cd,bv,bB,bJ,bF,e6,bD,e8,bH],p [ba,j,bT,c,cG,bb,e,h,A,i,f,b,cp,dB,l,cF,cq,bt] [1,eJ,ei,cr,cd,e8,bN,cr,ej,cd,bv,bB,bJ,74184,e6,bD,bF,bH],p [ba,j,bT,c,cG,eE,e,h,A,i,f,b,cp,bb,l,cq,dg,bU] [1,eJ,ei,cr,cd,48949,bN,cr,ej,cd,bv,bB,bJ,e8,e6,bF,bH,bD],p [ba,c,j,bT,cM,e,h,i,A,o,cG,b,cp,bb,l,bt,dB,x,bU] [3,f1,381084,1165568,cw,cK,f1,eT,1514752,ce,eT,cu,ct,fx,636084,cx,fx,cO,cv],p [ba,eH,bT,c,cG,bb,e,h,A,i,f,b,e0,cp,w,cq,dg,bC] [1,10508,8064,225376,109356,27339,7661,225376,885376,776020,bv,bB,322824,bJ,179564,bF,bH,bD],p [ba,c,j,bT,bb,e,h,i,A,o,cG,b,bh,cp,l,bi,dB,x,bC] [3,f1,381084,1165568,fx,cK,f1,eT,1514752,ce,eT,cu,cw,ct,636084,cx,fx,cO,cv],p [ba,j,bT,c,cG,cM,e,h,A,i,f,b,l,bb,bt,cs,dA,b5] [1,eJ,ei,cr,cd,bF,bN,cr,ej,cd,bv,bB,e6,e8,bH,bD,e8,bJ],p [ba,j,bT,c,cG,cM,e,h,A,i,f,b,l,bb,bt,cF,dB,b5] [1,eJ,ei,cr,cd,bF,bN,cr,ej,cd,bv,bB,e6,e8,bH,bD,e8,bJ],p [ba,j,bT,c,cG,eE,e,h,A,i,f,b,l,bb,bU,cq,dg,b5] [1,eJ,ei,cr,cd,48949,bN,cr,ej,cd,bv,bB,e6,e8,bD,bF,bH,bJ],p [ba,j,bT,c,cG,bb,e,h,A,i,f,b,bh,l,bi,cs,dA,b5] [1,eJ,ei,cr,cd,e8,bN,cr,ej,cd,bv,bB,bF,e6,bH,bD,e8,bJ],p [ba,j,bT,c,cG,bb,e,h,A,i,f,b,bh,l,bi,cF,dB,b5] [1,eJ,ei,cr,cd,e8,bN,cr,ej,cd,bv,bB,bF,e6,bH,bD,e8,bJ],p [ba,j,bT,c,cG,bb,e,h,A,i,f,b,bh,bU,bi,l,eE,b5] [1,eJ,ei,cr,cd,e8,bN,cr,ej,cd,bv,bB,bF,bD,bH,e6,e8,bJ],p [ba,c,j,g,i,b8,A,h,w,f,b,e2,dM,cf,eD,dy,dF,dw] [3,b7,er,e1,dl,716386,dI,b7,cK,ce,cu,ct,cv,cw,536557,cx,46494,272139],p [ba,c,dG,i,dM,j,h,iv,A,f,b,dH,eo,d6,cf,e2,dF,dw] [15,go,378525,12936660,244530,-1146100,go,1247172,13401600,2371200,1467180,520620,-2808375,5916688,31560,77490,232470,1360695],p [ba,c,dG,i,dj,dM,h,iv,A,f,b,dH,j,d6,cf,e2,dF,dk] [15,go,378525,12936660,936125,244530,go,1247172,13401600,2371200,1467180,520620,-1146100,5916688,31560,77490,232470,-424570],p [ba,c,dG,i,ep,dM,h,iv,A,f,b,dH,j,d6,cf,e2,dF,w] [15,go,378525,12936660,1360695,244530,go,1247172,13401600,2371200,1467180,520620,-1146100,5916688,31560,77490,232470,1447680],p [ba,d,w,jk,d3,jl,bc,jm,bz,f,b,b3,z,b1,y,A,df] [3,cO,cK,ce,gM,4886400,4412993,ce,6618240,ce,cu,cx,cw,ct,cv,5360640,-1567545],p [ba,d,jl,d3,bz,bc,w,jk,jm,f,b,b3,z,b1,y,A,df] [3,cO,4886400,gM,6618240,4412993,cK,ce,ce,ce,cu,cx,cw,ct,cv,5360640,-1567545],p [b2,j,g,c,bb,e,h,d,x,o,q,b,dA,eC,co,cs,dg,l] [1,e4,bo,bA,d8,bw,bA,cR,bo,bO,de,bM,700526653,bR,bS,bP,bQ,dt],p [b2,j,g,c,bb,e,h,d,x,o,q,b,l,dB,co,cF,cq,bt] [1,e4,bo,bA,d8,bw,bA,cR,bo,bO,de,bM,dt,951124347,bS,bP,bR,bQ],p [b2,j,g,c,dL,e,h,d,dZ,o,q,b,l,eR,co,cf,dy,bU] [1,e4,bo,bA,i5,bw,bA,cR,bo,bO,de,bM,dt,d8,bS,bR,bQ,bP],p [b2,c,j,g,cM,e,h,d,o,q,b,l,bb,co,bt,dA,x,bU] [1,bA,e4,bo,bR,bw,bA,cR,bO,de,bM,dt,d8,bS,bQ,d8,bo,bP],p [b2,j,g,c,d6,bb,e,h,d,x,o,q,b,w,co,cq,dg,bC] [3,hl,fB,fG,hx,gI,hO,fG,cC,fB,bu,i7,bI,i6,bG,bE,bL,bK]]
@[reducible] def c25:List FQ.C:=[p [b2,c,j,g,bb,e,h,d,o,q,b,bh,l,co,bi,dA,x,bC] [1,bA,e4,bo,d8,bw,bA,cR,bO,de,bM,bR,dt,bS,bQ,d8,bo,bP],p [b2,j,g,c,bb,e,h,d,x,o,q,b,cp,be,l,cs,dA,bt] [1,e4,bo,bA,d8,bw,bA,cR,bo,bO,de,bM,bS,bR,dt,bP,d8,bQ],p [b2,j,g,c,bb,e,h,d,x,o,q,b,cp,dB,l,cF,cq,bt] [1,e4,bo,bA,d8,bw,bA,cR,bo,bO,de,bM,bS,951124347,dt,bP,bR,bQ],p [b2,j,g,c,dL,e,h,d,dZ,o,q,b,cp,eR,l,cf,dy,bU] [1,e4,bo,bA,i5,bw,bA,cR,bo,bO,de,bM,bS,d8,dt,bR,bQ,bP],p [b2,c,j,g,cM,e,h,d,o,q,b,cp,bb,l,bt,dB,x,bU] [1,bA,e4,bo,bR,bw,bA,cR,bO,de,bM,bS,d8,dt,bQ,d8,bo,bP],p [b2,j,g,c,d6,bb,e,h,d,x,o,q,b,cp,w,cq,dg,bC] [3,hl,fB,fG,hx,gI,hO,fG,cC,fB,bu,i7,bI,bG,i6,bE,bL,bK],p [b2,c,j,g,bb,e,h,d,o,q,b,bh,cp,l,bi,dB,x,bC] [1,bA,e4,bo,d8,bw,bA,cR,bO,de,bM,bR,bS,dt,bQ,d8,bo,bP],p [b2,j,g,c,cM,e,h,d,x,o,q,b,l,bb,bt,cs,dA,b5] [1,e4,bo,bA,bR,bw,bA,cR,bo,bO,de,bM,dt,d8,bQ,bP,d8,bS],p [b2,j,g,c,cM,e,h,d,x,o,q,b,l,bb,bt,cF,dB,b5] [1,e4,bo,bA,bR,bw,bA,cR,bo,bO,de,bM,dt,d8,bQ,bP,d8,bS],p [b2,j,g,c,dL,e,h,d,dZ,o,q,b,l,eR,bU,cf,dy,b5] [1,e4,bo,bA,i5,bw,bA,cR,bo,bO,de,bM,dt,d8,bP,bR,bQ,bS],p [b2,c,j,g,dL,e,h,d,o,q,b,l,eR,bU,cf,dy,dZ,b5] [1,bA,e4,bo,i5,bw,bA,cR,bO,de,bM,dt,d8,bP,bR,bQ,bo,bS],p [b2,c,j,d,dy,eE,e,h,iu,f,b,l,b8,bU,cf,g,dF,b5] [3,N,dC,gP,bL,19065096712,ch,N,cI,bu,bI,65022076693,gI,bK,bE,cE,19065096712,bG],p [b2,j,g,c,d6,bb,e,h,d,x,o,q,b,w,cq,b5,dg,bC] [3,hl,fB,fG,hx,gI,hO,fG,cC,fB,bu,i7,bI,i6,bE,bG,bL,bK],p [b2,c,j,g,bb,e,h,d,o,q,b,bh,l,bi,b5,eE,x,bC] [1,bA,e4,bo,d8,bw,bA,cR,bO,de,bM,bR,dt,bQ,bS,d8,bo,bP],p [b2,j,g,c,bb,e,h,d,x,o,q,b,bh,l,bi,cs,dA,b5] [1,e4,bo,bA,d8,bw,bA,cR,bo,bO,de,bM,bR,dt,bQ,bP,d8,bS],p [b2,j,g,c,bb,e,h,d,x,o,q,b,bh,l,bi,cF,dB,b5] [1,e4,bo,bA,d8,bw,bA,cR,bo,bO,de,bM,bR,dt,bQ,bP,d8,bS],p [b2,j,g,c,bb,e,h,d,x,o,q,b,bh,bU,bi,l,eE,b5] [1,e4,bo,bA,d8,bw,bA,cR,bo,bO,de,bM,bR,bP,bQ,dt,d8,bS],p [b2,c,j,g,bb,e,h,d,o,q,b,d6,w,cq,b5,dg,x,bC] [3,fG,hl,fB,gI,hO,fG,cC,bu,i7,bI,hx,i6,bE,bG,bL,fB,bK],p [b2,c,j,g,i,b8,d,h,w,f,b,e2,dM,cf,eD,dy,dF,dw] [3,N,dC,cE,cI,9416958179,cC,N,ch,bu,bI,bG,bK,bE,7068254513,bL,fY,3540358191],p [b2,c,dG,g,i,dM,j,h,d,f,b,dH,eo,d6,cf,e2,dF,dw] [3,N,bL,2646863604,1323431802,bK,dC,N,cC,bu,bI,gJ,-7105995870,18833916358,bE,bG,fY,3540358191],p [b2,c,dG,g,i,dj,dM,h,d,f,b,dH,j,gE,cf,e2,dF,dk] [3,N,bL,cE,cI,bw,bK,N,cC,bu,bI,gJ,dC,9416958179,bE,bG,cS,iA],p [b2,dG,di,b0,dH,eF,h,c,d6,f,b,f4,dj,cq,eG,eH,dk] [3,bL,cC,42140314920,fY,bK,4680554340,4680554340,5266912740,bu,bI,gJ,bw,bE,bG,9269583060,iA],p [b2,dG,g2,A,i,dH,eF,h,c,f,b,f4,j,dj,cq,eG,d,dk] [3,bL,cI,cE,cE,fY,bK,N,N,bu,bI,gJ,dC,bw,bE,bG,gP,iA],p [b2,c,dG,g,i,ep,dM,h,d,f,b,dH,j,d6,cf,e2,dF,w] [3,N,bL,2646863604,1323431802,3540358191,bK,N,cC,bu,bI,gJ,dC,18833916358,bE,bG,fY,3565637679],p [W,j,g,c,bb,e,h,d,x,o,q,b,dA,eC,co,cs,dg,l] [1,e3,bf,bs,dd,b4,bs,bd,bf,I,d5,B,52915,U,M,D,J,dD],p [W,j,g,c,bb,e,h,d,x,o,q,b,l,dB,co,cF,cq,bt] [1,e3,bf,bs,dd,b4,bs,bd,bf,I,d5,B,dD,69292,M,D,U,J],p [W,j,g,c,dL,e,h,d,dZ,o,q,b,l,eR,co,cf,dy,bU] [1,e3,bf,bs,45167,b4,bs,bd,bf,I,d5,B,dD,dd,M,U,J,D],p [W,c,j,g,cM,e,h,d,o,q,b,l,bb,co,bt,dA,x,bU] [1,bs,e3,bf,U,b4,bs,bd,I,d5,B,dD,dd,M,J,dd,bf,D],p [W,j,g,c,d6,bb,e,h,d,x,o,q,b,w,co,cq,dg,bC] [3,19724,fA,fF,903340,95619,64521,fF,f5,fA,ec,224868,ev,418464,dP,eu,ey,ew],p [W,c,j,g,bb,e,h,d,o,q,b,bh,l,co,bi,dA,x,bC] [1,bs,e3,bf,dd,b4,bs,bd,I,d5,B,U,dD,M,J,dd,bf,D],p [W,j,g,c,bb,e,h,d,x,o,q,b,cp,be,l,cs,dA,bt] [1,e3,bf,bs,dd,b4,bs,bd,bf,I,d5,B,M,U,dD,D,dd,J],p [W,j,g,c,bb,e,h,d,x,o,q,b,cp,dB,l,cF,cq,bt] [1,e3,bf,bs,dd,b4,bs,bd,bf,I,d5,B,M,69292,dD,D,U,J]]
@[reducible] def c26:List FQ.C:=[p [W,j,g,c,dL,e,h,d,dZ,o,q,b,cp,eR,l,cf,dy,bU] [1,e3,bf,bs,45167,b4,bs,bd,bf,I,d5,B,M,dd,dD,U,J,D],p [W,c,j,g,cM,e,h,d,o,q,b,cp,bb,l,bt,dB,x,bU] [1,bs,e3,bf,U,b4,bs,bd,I,d5,B,M,dd,dD,J,dd,bf,D],p [W,j,g,c,d6,bb,e,h,d,x,o,q,b,cp,w,cq,dg,bC] [3,19724,fA,fF,903340,95619,64521,fF,f5,fA,ec,224868,ev,dP,418464,eu,ey,ew],p [W,c,j,g,bb,e,h,d,o,q,b,bh,cp,l,bi,dB,x,bC] [1,bs,e3,bf,dd,b4,bs,bd,I,d5,B,U,M,dD,J,dd,bf,D],p [W,j,g,c,cM,e,h,d,x,o,q,b,l,bb,bt,cs,dA,b5] [1,e3,bf,bs,U,b4,bs,bd,bf,I,d5,B,dD,dd,J,D,dd,M],p [W,j,g,c,cM,e,h,d,x,o,q,b,l,bb,bt,cF,dB,b5] [1,e3,bf,bs,U,b4,bs,bd,bf,I,d5,B,dD,dd,J,D,dd,M],p [W,j,g,c,dL,e,h,d,dZ,o,q,b,l,eR,bU,cf,dy,b5] [1,e3,bf,bs,45167,b4,bs,bd,bf,I,d5,B,dD,dd,D,U,J,M],p [W,j,g,c,d6,bb,e,h,d,x,o,q,b,w,cq,b5,dg,bC] [3,19724,fA,fF,903340,95619,64521,fF,f5,fA,ec,224868,ev,418464,eu,dP,ey,ew],p [W,c,j,g,bb,e,h,d,o,q,b,bh,l,bi,b5,eE,x,bC] [1,bs,e3,bf,dd,b4,bs,bd,I,d5,B,U,dD,J,M,dd,bf,D],p [W,j,g,c,bb,e,h,d,x,o,q,b,bh,l,bi,cs,dA,b5] [1,e3,bf,bs,dd,b4,bs,bd,bf,I,d5,B,U,dD,J,D,dd,M],p [W,j,g,c,bb,e,h,d,x,o,q,b,bh,l,bi,cF,dB,b5] [1,e3,bf,bs,dd,b4,bs,bd,bf,I,d5,B,U,dD,J,D,dd,M],p [W,j,g,c,bb,e,h,d,x,o,q,b,bh,bU,bi,l,eE,b5] [1,e3,bf,bs,dd,b4,bs,bd,bf,I,d5,B,U,D,J,dD,dd,M],p [W,c,j,g,bb,e,h,d,o,q,b,d6,w,cq,b5,dg,x,bC] [3,fF,19724,fA,95619,64521,fF,f5,ec,224868,ev,903340,418464,eu,dP,ey,fA,ew],p [W,c,j,g,i,b8,d,h,w,f,b,e2,dM,cf,eD,dy,dF,dw] [1,bq,dN,d4,cQ,238494,bd,bq,b4,I,B,M,D,U,177313,J,dP,84471],p [W,c,dG,g,i,dM,j,h,d,f,b,dH,eo,d6,cf,e2,dF,dw] [1,bq,J,73224,36612,D,dN,bq,bd,I,B,37056,hk,476988,U,M,dP,84471],p [W,c,dG,g,i,dj,dM,h,d,f,b,dH,j,gE,cf,e2,dF,dk] [1,bq,J,d4,cQ,fD,D,bq,bd,I,B,37056,dN,238494,U,M,cN,gH],p [W,dG,di,bX,fM,dH,eF,h,c,ja,f,b,f4,dj,cq,eG,j,dk] [1,J,bd,621440,fT,dP,D,br,br,fT,I,B,37056,fD,U,M,hp,gH],p [W,j,dG,di,b0,dH,eF,i,f,b,f4,g0,dj,cq,eG,d,dk] [1,gi,J,cJ,dW,dP,D,br,I,B,37056,br,fD,U,M,br,gH],p [W,dG,di,eW,dH,eF,d,j,f,b,f4,g4,dj,cq,eG,A,dk] [1,J,cJ,br,dP,D,eL,gi,I,B,37056,eL,fD,U,M,dW,gH],p [W,dG,g2,d,dH,eF,j,ea,i,b,f4,jb,dj,cq,eG,f,dk] [1,J,cJ,br,dP,D,gi,dW,br,B,37056,br,fD,U,M,I,gH],p [W,c,dG,g,i,ep,dM,h,d,f,b,dH,j,d6,cf,e2,dF,w] [1,bq,J,73224,36612,84471,D,bq,bd,I,B,37056,dN,476988,U,M,dP,76524]]
@[reducible] def c27:List FQ.C:=[p [V,j,g,c,bX,bb,x,t,d,w,o,q,b,fm,di,cq,eF,dg,hf,dw] [3,11225363024,45027208160,27736033264,16503462768,5499470898,27649855440,25700452880,29685435824,bV,bx,54948943728,bn,bm,436944976,bl,bj,bk,fu,35872786707],p [V,w,j,g,b8,bX,fo,c,t,d,o,q,b,eG,di,fp,fq,hg,dZ,dw] [3,bV,7457381792,44085212852,fu,2373533148,5499470898,25852042648,27584443496,23091468668,bx,37993028184,bn,bm,7030912132,bk,bl,bj,21997883592,30220814859],p [V,w,j,g,b8,d6,fo,c,t,d,o,q,b,di,dM,fp,fm,fq,dZ,dw] [3,bV,3450491024,43083490160,cg,6326153616,3996886860,23848597264,29587888880,22405563440,bx,19962019728,bn,7716817360,bj,bk,bm,bl,15987547440,24210478707],p [ba,j,bT,c,cG,bb,i,h,A,w,f,b,fm,e0,cq,eF,dg,hf,dw] [3,374308,835856,879044,905292,179829,939172,879044,1844464,cK,ce,cu,ct,16940,cw,cv,cx,46494,1177431],p [ba,w,j,b8,bT,fo,c,h,i,A,o,jn,b,eG,e0,fp,fq,hg,dZ,dw] [3,cK,250324,46494,904048,179829,817052,817052,963968,1776272,ce,403156,cu,ct,233912,cx,cw,cv,cO,991455],p [ba,w,j,b8,bT,fo,c,h,i,A,o,jn,b,e0,dM,fp,fm,fq,dZ,dw] [3,cK,113476,bB,630352,128511,748628,748628,1340300,2049968,ce,197884,cu,473396,cv,cx,ct,cw,cO,786183],p [b2,j,g,c,d6,bb,x,h,d,w,o,q,b,fm,cq,eF,dg,hf,dw] [3,4937924492,hu,11784308116,87884380,2348703666,hu,11784308116,cC,ch,bu,23738102004,bI,bG,bE,bK,bL,fY,15582036459],p [b2,w,j,g,b8,fo,c,h,i,d,o,q,b,eG,d6,fp,fq,hg,dZ,dw] [3,ch,3173348756,hu,fY,2348703666,10902020248,10902020248,1323431802,cC,bu,15797511192,bI,bG,3175891918,bL,bE,bK,9394814664,12935172855],p [b2,w,j,g,b8,fo,c,h,i,d,o,q,b,d6,dM,fp,fm,fq,dZ,dw] [3,ch,1587385244,hu,bM,1753967349,10109038492,10109038492,2512904436,cC,bu,8660675388,bI,5951328064,bK,bL,bG,bE,7015869396,10556227587],p [W,j,g,c,bb,x,h,d,w,o,q,b,fm,eC,cq,eF,dg,hf,dw] [1,e3,bf,bs,58734,bf,bs,bd,b4,I,d5,B,M,2447,5301,D,J,dP,382843],p [W,w,j,g,b8,fo,c,h,i,d,o,q,b,eG,d6,fp,fq,hg,dZ,dw] [3,f0,254188,953844,54918,183543,862964,862964,109836,f5,ec,1279956,ev,dP,207344,ey,eu,ew,734172,987585],p [W,w,j,g,b8,fo,c,h,i,d,o,q,b,d6,dM,fp,fm,fq,dZ,dw] [3,f0,166172,953844,B,150537,818956,818956,175848,f5,ec,883884,ev,361372,ew,ey,dP,eu,602148,855561]]
end _F744_0
private theorem _k0:W.ok 1 _F744_0.c0=true:=by decide +kernel
private theorem _k1:W.ok 2 _F744_0.c1=true:=by decide +kernel
private theorem _k2:W.ok 3 _F744_0.c2=true:=by decide +kernel
private theorem _k3:W.ok 3 _F744_0.c3=true:=by decide +kernel
private theorem _k4:W.ok 3 _F744_0.c4=true:=by decide +kernel
private theorem _k5:W.ok 4 _F744_0.c5=true:=by decide +kernel
private theorem _k6:W.ok 5 _F744_0.c6=true:=by decide +kernel
private theorem _k7:W.ok 6 _F744_0.c7=true:=by decide +kernel
private theorem _k8:W.ok 7 _F744_0.c8=true:=by decide +kernel
private theorem _k9:W.ok 8 _F744_0.c9=true:=by decide +kernel
private theorem _k10:W.ok 9 _F744_0.c10=true:=by decide +kernel
private theorem _k11:W.ok 15 _F744_0.c11=true:=by decide +kernel
private theorem _k12:W.ok 15 _F744_0.c12=true:=by decide +kernel
private theorem _k13:W.ok 15 _F744_0.c13=true:=by decide +kernel
private theorem _k14:W.ok 16 _F744_0.c14=true:=by decide +kernel
private theorem _k15:W.ok 16 _F744_0.c15=true:=by decide +kernel
private theorem _k16:W.ok 16 _F744_0.c16=true:=by decide +kernel
private theorem _k17:W.ok 17 _F744_0.c17=true:=by decide +kernel
private theorem _k18:W.ok 17 _F744_0.c18=true:=by decide +kernel
private theorem _k19:W.ok 17 _F744_0.c19=true:=by decide +kernel
private theorem _k20:W.ok 17 _F744_0.c20=true:=by decide +kernel
private theorem _k21:W.ok 17 _F744_0.c21=true:=by decide +kernel
private theorem _k22:W.ok 17 _F744_0.c22=true:=by decide +kernel
private theorem _k23:W.ok 18 _F744_0.c23=true:=by decide +kernel
private theorem _k24:W.ok 18 _F744_0.c24=true:=by decide +kernel
private theorem _k25:W.ok 18 _F744_0.c25=true:=by decide +kernel
private theorem _k26:W.ok 18 _F744_0.c26=true:=by decide +kernel
private theorem _k27:W.ok 19 _F744_0.c27=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem JoinG73p128x338aux:MixRules62 .aux 128 ⟨21293781504,3481619456,-55705911296,14748901168,13104054480,-25078588928,-3770513616,0,5534756257,15037795328,0,3279587072,-12010397648,2915577000,724568288,136729678,156999218⟩ 485929500:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k3:=h.pay.pole.1;have k7:=h.q.he.1;have k8:=h.q.he.2;have k9:=h.q.hv.1;have p0:=h.q.hv.2;have p1:=h.q.hc;have p2:=h.q.hL;have p3:=h.q.hi;have p4:=h.q.hr;have p6:=h.q.hX;have p9:=h.cz;have r0:=h.bi;have r2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y6,y9,t5,w6⟩|⟨y6,y9⟩|⟨y6,y9⟩|⟨y6,y9⟩|⟨y6,y9⟩
  ·rcases (Narrow73.zero0 mix y6 (by decide)) with ⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0,m4⟩
   ·rcases h.zeros60 with ⟨y1,t6⟩|⟨y1,t6⟩|⟨y1,t6,w3,w8⟩|⟨y1,t6,w3,w8⟩|⟨y1,t6,w3,w8⟩|⟨y1,t6,w3,w8⟩|⟨y1,t6,w3,w8⟩
    ·rcases splitGap53 h.modT (by decide) (0) with y5|y5
     ·exact W.g15 _k11 0 y6 r2 p1 r0 k9 ezr y5 k8 p9 y9 t5 w6 t0 ez y1
     ·exact W.g15 _k11 1 ez y6 re erz ezr p1 r0 r2 un p9 y9 t5 w6 t0 y5
    ·rcases step53 k (-1) with y5|y5
     ·exact W.g15 _k11 2 p0 p4 re p1 r2 k9 y6 uk ut p9 y9 t5 w6 t0 y5
     ·rcases h.vCases with y8|⟨y8,t7,x3,m8,x1,x4⟩
      ·rcases step53 r (0) with t1|t1
       ·exact W.g15 _k11 3 y6 y8 erz ezr p1 r0 t1 y5 k3 re p9 y9 t5 w6 t0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with t3|t3
        ·exact W.g17 _k17 0 t6 y6 t3 y8 p1 r0 ay ez y1 ut p9 y9 t5 w6 t0 erz t1
        ·rcases step53 e (0) with t4|t4
         ·exact W.g15 _k11 4 y5 t4 r2 y6 p1 r0 y8 t1 y1 ut p9 y9 t5 w6 t0
         ·exact W.g17 _k17 1 y6 erz t4 p1 r0 ez k9 ue ut p9 y9 t5 w6 t0 h.oddLimit t3
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y8
       exact W.g16 _k14 0 y6 t6 ez vr p0 p1 r0 p3 uv ut p9 y9 t5 w6 t0 t7
    ·exact W.g16 _k14 1 r2 t6 ez y6 p1 r0 erz w3 k3 un p9 y9 t5 w6 t0 ezr
    ·exact W.g16 _k14 2 w3 ez y6 ut p1 r0 av p3 k3 r2 p9 y9 t5 w6 t0 t6
    ·exact W.g16 _k14 2 w3 ez y6 ut p1 r0 av p3 k3 r2 p9 y9 t5 w6 t0 t6
    ·exact W.g16 _k14 3 w3 ez y6 p1 r0 p0 p3 y1 ut p9 y9 t5 w6 t0 r2 t6
    ·exact W.g16 _k14 4 w3 ez y6 p1 r0 p3 k7 erz y1 ut p9 y9 t5 w6 t0 t6
   ·rcases h.zeros60 with ⟨y1,t6⟩|⟨y1,t6⟩|⟨y1,t6,w3,w8⟩|⟨y1,t6,w3,w8⟩|⟨y1,t6,w3,w8⟩|⟨y1,t6,w3,w8⟩|⟨y1,t6,w3,w8⟩
    ·rcases splitGap53 h.modT (by decide) (0) with y5|y5
     ·exact W.g15 _k11 5 y6 r2 p1 r0 k9 ezr y5 k8 y1 y9 t5 w6 m4 ez t0
     ·exact W.g15 _k11 6 ez y6 re erz ezr p1 r0 r2 un y5 y9 t5 w6 m4 t0
    ·rcases step53 k (-1) with y5|y5
     ·exact W.g15 _k11 7 p0 p4 re p1 r2 k9 y6 uk ut y5 y9 t5 w6 m4 t0
     ·rcases h.vCases with y8|⟨y8,t7,x3,m8,x1,x4⟩
      ·rcases step53 r (0) with t1|t1
       ·exact W.g15 _k11 8 y6 y8 erz ezr p1 r0 t1 y5 k3 re y9 t5 w6 m4 t0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with t3|t3
        ·exact W.g17 _k17 2 t6 y6 t3 y8 p1 r0 ay ez y1 ut t1 y9 t5 w6 m4 erz t0
        ·rcases step53 e (0) with t4|t4
         ·exact W.g15 _k11 9 y5 t4 r2 y6 p1 r0 y8 t1 y1 ut y9 t5 w6 m4 t0
         ·exact W.g17 _k17 3 y6 erz t4 p1 r0 ez k9 ue ut t3 y9 t5 w6 m4 h.oddLimit t0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y8
       exact W.g16 _k14 5 y6 t6 ez vr p0 p1 r0 p3 uv ut y9 t5 w6 m4 t7 t0
    ·exact W.g16 _k14 6 r2 t6 ez y6 p1 r0 erz w3 k3 un ezr y9 t5 w6 m4 t0
    ·exact W.g16 _k14 7 w3 ez y6 ut p1 r0 av p3 k3 r2 t6 y9 t5 w6 m4 t0
    ·exact W.g16 _k14 7 w3 ez y6 ut p1 r0 av p3 k3 r2 t6 y9 t5 w6 m4 t0
    ·exact W.g16 _k14 8 w3 ez y6 p1 r0 p0 p3 y1 ut t6 y9 t5 w6 m4 r2 t0
    ·exact W.g16 _k14 9 w3 ez y6 p1 r0 p3 k7 erz y1 ut t6 y9 t5 w6 m4 t0
  ·rcases (Narrow73.zero1 mix y6 (by decide)) with ⟨y0,y3⟩|⟨y0,y3,y4⟩
   ·exact W.g15 _k11 10 ez k3 ut p1 r0 erz p0 p4 ezr p9 p2 p6 y9 y3 y6
   ·exact W.g15 _k11 11 y3 ez k3 ut p1 r0 erz p0 p4 ezr p2 p6 y9 y4 y6
  ·rcases (Narrow73.zero2 mix y6 (by decide)) with ⟨y0,y3⟩
   ·exact W.g15 _k11 12 ez k3 ut p1 r0 erz p0 p4 ezr p9 p2 p6 y9 y3 y6
  ·rcases (Narrow73.zero3 mix y6 (by decide)) with ⟨y0,y3⟩
   ·exact W.g15 _k11 13 ez p4 k3 ut p1 r0 erz p0 ezr p9 p2 p6 y9 y3 y6
  ·rcases (Narrow73.zero4 mix y6 (by decide)) with ⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with y1|y1
    ·exact False.elim (W.f6 _k7 0 kwz y1 k9 ez y6)
    ·rcases h.neg hz with y5|⟨y5,w0⟩
     ·rcases h.vCases with y8|⟨y8,t7,x3,m8,x1,x4⟩
      ·rcases h.uCases with t1|⟨t1,t8,m2,m3,m9⟩
       ·rcases h.zeros60 with ⟨t3,w1⟩|⟨t3,w1⟩|⟨t3,w1,w7,w9⟩|⟨t3,w1,w7,w9⟩|⟨t3,w1,w7,w9⟩|⟨t3,w1,w7,w9⟩|⟨t3,w1,w7,w9⟩
        ·rcases splitGap53 h.modT (by decide) (0) with t4|t4
         ·exact False.elim (W.f2 _k1 0 t3 t1 t4)
         ·exact W.g15 _k11 14 t4 r2 y1 y8 p1 r0 t1 ez p9 p2 y3 y9 y4 k8 y0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with t4|t4
         ·rcases step53 k (-1) with t9|t9
          ·exact W.g15 _k11 15 t9 r2 k7 y1 p1 k9 p0 uk ut p9 p2 y3 y9 y4 y0
          ·rcases step53 r (32) with w4|w4
           ·exact W.g15 _k11 16 t1 w4 y1 y8 p1 r0 r2 t9 ut p9 p2 y3 y9 y4 y6
           ·exact W.g17 _k17 4 y8 k8 w4 ay p1 r0 w1 p3 t1 ut p9 p2 y3 y9 y4 t4 y0
         ·rcases step53 k (0) with t9|t9
          ·rcases step53 r (32) with w4|w4
           ·rcases step53 k (-1) with m0|m0
            ·exact W.g15 _k11 17 r2 y1 m0 p1 k9 p0 k7 uk ut p9 p2 y3 y9 y4 y0
            ·exact W.g15 _k11 18 r2 y1 w4 p1 r0 m0 y8 uk ut p9 p2 y3 y9 y4 y6
           ·rcases step53 e (0) with m0|m0
            ·exact W.g15 _k11 19 w4 r2 m0 y8 p1 r0 t1 ut p9 p2 y3 y9 y4 p0 y0
            ·exact False.elim (W.f7 _k8 0 t9 r2 k9 w4 m0 h.b0 ez y0)
          ·exact W.g15 _k11 20 y8 ez y1 p3 p1 r0 t9 t1 ut p9 p2 y3 y9 y4 y6
        ·exact W.g16 _k14 10 ez p3 r2 w1 p1 r0 w7 y8 t1 ut p9 p2 y3 y9 y4 y6
        ·exact W.g16 _k14 11 ez r2 w1 p1 r0 w7 k8 t1 ut p9 p2 y3 y9 y4 y8 y6
        ·exact W.g16 _k14 10 ez p3 r2 w1 p1 r0 w7 y8 t1 ut p9 p2 y3 y9 y4 y6
        ·exact W.g16 _k14 12 ez y8 r2 w1 p1 r0 w7 t1 ut p9 p2 y3 y9 y4 k8 y6
        ·exact W.g16 _k14 13 k8 y8 r2 w1 p1 r0 w7 t1 ut p9 p2 y3 y9 y4 ez y6
       ·exact W.g15 _k11 21 k8 y1 t8 p1 r0 m9 y8 ez p9 p2 y3 y9 y4 um y6
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y8
       exact W.g15 _k11 22 y5 ut p3 p1 r0 r2 y8 ez p9 p2 y3 y9 y4 uv y6
     ·rcases h.vCases with y8|⟨y8,t7,x3,m8,x1,x4⟩
      ·exact W.g15 _k11 23 y5 w0 y1 p1 r0 p3 ut y8 p9 p2 y3 y9 y4 um y0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y8
       rcases splitGap53 h.q.hp (by decide) (16) with t1|t1
       ·exact False.elim (W.f5 _k6 0 y8 ve w0 t1 y6)
       ·exact W.g15 _k11 24 k7 ut t1 p3 p1 r0 y5 y8 uv p9 p2 y3 y9 y4 y0
   ·exact W.g15 _k11 25 y3 ez kwz p1 r0 k9 kz uk ut k8 p2 p6 y9 y4 y6
   ·exact W.g15 _k11 26 k8 ez kwz p1 r0 k9 kz uk ut p9 p2 p6 y9 y3 y0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k3:=h.pay.pole.1;have k8:=h.q.he.2;have k9:=h.q.hv.1;have p0:=h.q.hv.2;have p1:=h.q.hc;have p2:=h.q.hL;have p3:=h.q.hi;have p6:=h.q.hX;have p9:=h.cz;have r0:=h.bi;have r2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y6,y9⟩|⟨y6,y9⟩|⟨y6,y9,t5⟩|⟨y6,y9,t5⟩|⟨y6,y9⟩
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·rcases hf with y1|y1
    ·exact W.g16 _k14 14 h.q.hK y1 k8 p3 r2 p1 r0 p0 uv ut p9 p2 p6 y9 y3 hg
    ·exact W.g17 _k17 5 y6 y1 k8 r2 k9 p1 r0 p0 av k3 un p9 p2 p6 y9 y3 hg
   ·rcases hf with y1|y1
    ·exact W.g16 _k14 15 r2 y0 k8 p3 p0 p1 r0 y1 uv ut p9 p2 p6 y9 y4 hg
    ·exact W.g17 _k17 6 r2 y6 k8 p0 k9 p1 r0 av y1 k3 un p9 p2 p6 y9 y4 hg
   ·exact False.elim (W.f3 _k2 18 y6 y0)
   ·exact False.elim (W.f3 _k2 19 y6 y0)
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·exact False.elim (W.f3 _k2 20 y6 y0)
   ·rcases hf with y1|y1
    ·exact W.g16 _k14 16 r2 y6 p0 p3 p1 r0 k8 y1 uv ut p9 p2 p6 y9 y4 hg
    ·rcases h.far1 hg more y6 with y5|y5
     ·rcases step53 r (140) with y8|y8
      ·exact False.elim (W.f8 _k9 0 k9 y6 r2 h.q.ha p0 h.b0 y1 y8 hg)
      ·rcases h.vCases with t1|⟨t1,t8,m2,m3,m9,x6⟩
       ·rcases h.bucket hg with t3|⟨t3,w1⟩|⟨t3,w1⟩|⟨t3,w1⟩
        ·rcases h.uCases with t4|⟨t4,x2,u0,u3,u4⟩
         ·exact W.g16 _k14 17 cm y6 t1 p0 k8 y8 t3 r0 r2 t4 ut p9 p2 y5 y9 y4
         ·exact W.g17 _k17 7 hg y6 k8 u0 x2 r2 p1 r0 t1 y1 p0 p9 p2 y5 y9 y4 um
        ·exact W.g17 _k17 8 av y6 w1 k9 y1 k8 r0 r2 p0 k3 un p9 p2 y5 y9 y4 t3
        ·exact W.g17 _k17 9 w1 p0 r2 k9 y1 y6 r0 k8 av k3 un p9 p2 y5 y9 y4 t3
        ·exact W.g17 _k17 10 y6 p0 r2 k9 w1 y1 r0 k8 av k3 un p9 p2 y5 y9 y4 t3
       ·rcases splitGap53 h.q.hp (by decide) (70) with t3|t3
        ·exact False.elim (W.f6 _k7 1 hg y6 k8 t3 m3 t8 y1)
        ·exact W.g17 _k17 11 p3 y6 p0 t8 cm r2 r0 ie y1 uv ut p9 p2 y5 y9 y4 t3
     ·exact W.g17 _k17 12 av y6 cm k8 k9 y1 r0 r2 p0 k3 un p9 p2 p6 y9 y4 y5
   ·exact False.elim (W.f3 _k2 8 y6 y0)
   ·exact False.elim (W.f3 _k2 12 y6 y0)
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·exact False.elim (W.f3 _k2 21 y0 y6)
   ·exact False.elim (W.f3 _k2 22 y3 y6)
   ·rcases hf with y1|y1
    ·exact W.g16 _k14 18 r2 y1 k8 p3 p1 r0 hg p0 uv ut p9 y3 p6 t5 y4 y6
    ·rcases h.vCases with y5|⟨y5,w0,m6,m7,m5,x0⟩
     ·exact W.g17 _k17 13 her y1 y5 k8 gr ef r0 hw cm av ut p9 y3 p6 t5 y4 y6
     ·rcases step53 r (129) with y8|y8
      ·exact False.elim (W.f5 _k6 1 y1 m7 w0 hg y8 y0)
      ·rcases h.bucket hg with t1|⟨t1,t8⟩|⟨t1,t8⟩|⟨t1,t8⟩
       ·exact W.g16 _k14 19 k8 cm r2 ie y8 t1 r0 p3 uv ut p9 y3 p6 t5 y4 y6
       ·exact W.g17 _k17 14 t1 r2 y5 p0 t8 k8 w0 r0 y1 uv ut p9 y3 p6 t5 y4 y0
       ·exact W.g17 _k17 15 y1 t8 p0 w0 y0 r2 r0 p3 k8 uv ut p9 y3 p6 t5 y4 t1
       ·exact W.g17 _k17 16 y0 r2 k8 p0 t8 y1 r0 av w0 k3 y5 p9 y3 p6 t5 y4 t1
   ·exact W.g16 _k14 20 hw ie k8 her gr r0 cm p3 uv ut p9 p2 p6 t5 y3 y0
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·exact False.elim (W.f3 _k2 23 y0 y6)
   ·exact False.elim (W.f3 _k2 24 y3 y6)
   ·exact False.elim (W.f3 _k2 25 y0 y6)
   ·exact W.g16 _k14 21 hw ie k8 her gr r0 ut cm uv p3 p9 p2 p6 t5 y3 y6
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·exact False.elim (W.f3 _k2 26 y0 y6)
   ·exact False.elim (W.f3 _k2 27 y3 y6)
   ·exact False.elim (W.f3 _k2 28 y0 y6)
   ·exact W.g16 _k14 22 hw ie k8 her gr r0 uv cm p3 ut p9 p2 p6 y9 y3 y6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k3:=h.pay.pole.1;have k8:=h.q.he.2;have k9:=h.q.hv.1;have p0:=h.q.hv.2;have p1:=h.q.hc;have p3:=h.q.hi;have p9:=h.cz;have r0:=h.bi;have r2:=h.so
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
   ·rcases eqn2 with ⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k23 0 hk p0 r2 k9 y1 p1 r0 k8 av k3 un p9 y0 hX wax1 y3 lmu2 hg
     ·exact W.g17 _k17 17 r2 hk p0 p3 y1 p1 r0 k8 uv ut p9 y0 hX wax1 y3 lmu2 hg
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k23 1 hk p0 r2 k9 y1 p1 r0 k8 av k3 un p9 hg y0 wax1 t0 xmu2 y3
     ·exact W.g17 _k17 18 r2 hk p0 p3 y1 p1 r0 k8 uv ut p9 hg y0 wax1 t0 xmu2 y3
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k23 2 hk p0 r2 k9 y0 p1 r0 k8 av k3 un p9 hg y1 wax1 xmu2 lmu2 t0
     ·rcases nu with y5|y5
      ·exact W.g18 _k23 3 r2 hk p0 k9 y4 p1 r0 k8 k3 un p9 hg y5 wax1 y3 wax0 av t0
      ·exact W.g17 _k17 19 r2 hk p0 p3 y4 p1 r0 k8 uv ut p9 hg wax1 y3 wax0 y5 t0
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k23 4 hk p0 r2 rv y1 p1 r0 k8 av k3 un p9 re cm wax1 xmu2 lmu2 y4
     ·rcases nu with y5|y5
      ·exact W.g18 _k23 5 r2 hk p0 k9 y5 p1 r0 k8 k3 un p9 y3 hg wax1 y0 wax0 av y4
      ·exact W.g17 _k17 20 r2 hk p0 p3 p1 r0 k8 uv ut p9 y3 hg wax1 y0 wax0 y5 y4
   ·rcases eqn2 with ⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k23 6 hk p0 r2 k9 y1 p1 r0 k8 av k3 un p9 wax3 wax2 hg y3 y0 wax1
     ·exact W.g17 _k17 21 r2 hk p0 p3 y1 p1 r0 k8 uv ut p9 wax3 wax2 hg y3 y0 wax1
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k23 7 hk p0 r2 k9 y1 p1 r0 k8 av k3 un p9 wax3 y0 hg t0 xmu2 wax1
     ·exact W.g17 _k17 22 r2 hk p0 p3 y1 p1 r0 k8 uv ut p9 wax3 y0 hg t0 xmu2 wax1
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k23 8 hk p0 r2 k9 y0 p1 r0 k8 av k3 un p9 wax3 y1 hg xmu2 lmu2 t0
     ·rcases nu with y5|y5
      ·exact W.g18 _k23 9 r2 hk p0 k9 y4 p1 r0 k8 k3 un p9 wax3 y5 hg wax1 wax0 av t0
      ·exact W.g17 _k17 23 r2 hk p0 p3 y4 p1 r0 k8 uv ut p9 wax3 hg wax1 wax0 y5 t0
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k23 10 hk p0 r2 rv y1 p1 r0 k8 av k3 un p9 re wax3 cm xmu2 lmu2 y4
     ·rcases nu with y5|y5
      ·exact W.g18 _k23 11 r2 hk p0 k9 y5 p1 r0 k8 k3 un p9 y3 wax3 hg y0 wax0 av y4
      ·exact W.g17 _k17 24 r2 hk p0 p3 p1 r0 k8 uv ut p9 y3 wax3 hg y0 wax0 y5 y4
   ·rcases eqn2 with ⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k23 12 hk p0 r2 k9 wax2 p1 r0 k8 av k3 un p9 hg y1 wax1 y3 y0 wax3
     ·exact W.g17 _k17 25 r2 hk p0 p3 wax2 p1 r0 k8 uv ut p9 hg y1 wax1 y3 y0 wax3
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k23 13 hk p0 r2 k9 wax2 p1 r0 k8 av k3 un p9 hg y1 wax1 t0 y0 wax3
     ·exact W.g17 _k17 26 r2 hk p0 p3 wax2 p1 r0 k8 uv ut p9 hg y1 wax1 t0 y0 wax3
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k23 14 hk p0 r2 k9 y0 p1 r0 k8 av k3 un p9 hg y1 t0 xmu2 lmu2 wax3
     ·rcases nu with y5|y5
      ·exact W.g18 _k23 15 r2 hk p0 k9 wax0 p1 r0 k8 k3 un p9 hg y5 t0 xmu lmu av wax3
      ·rcases splitGap53 h.q.hp (by decide) (31) with y8|y8
       ·rcases h.cash67 with t1|⟨t1,t8⟩
        ·rcases step53 k (20) with t3|t3
         ·exact W.g18 _k23 16 hk t3 k8 wax0 p1 k9 lmu2 t1 ut p9 hg y1 t0 xmu2 r2 y5 p0 wax3
         ·exact W.g18 _k23 17 t3 hk k8 lmu2 wax0 p1 r0 y8 t1 ut p9 hg y1 t0 xmu2 p0 y5 wax3
        ·rcases step53 k (20) with t3|t3
         ·exact W.g18 _k23 18 hk k8 lmu2 wax0 p1 k9 r2 p0 t3 p9 hg y1 t0 xmu2 um y5 ut wax3
         ·exact W.g18 _k23 19 hk k8 y8 p0 wax0 p1 r0 t3 lmu2 t1 p9 hg y1 t0 xmu2 y5 um wax3
       ·exact W.g16 _k14 23 r2 hk p0 p3 wax2 t2 r0 ie uv ut p9 cm t0 wax1 y8 wax3
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k23 20 hk p0 r2 rv y1 p1 r0 k8 av k3 un p9 re cm xmu2 wax3 lmu2 y4
     ·rcases nu with y5|y5
      ·exact W.g18 _k23 21 r2 hk p0 k9 y5 p1 r0 k8 k3 un p9 y3 hg y0 wax3 wax0 av y4
      ·exact W.g17 _k17 27 r2 hk p0 p3 p1 r0 k8 uv ut p9 y3 hg y0 wax3 wax0 y5 y4
   ·rcases eqn2 with ⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k23 22 hk p0 r2 k9 y1 p1 r0 k8 av k3 un p9 wax1 hg wax0 y3 y0 wax2
     ·exact W.g17 _k17 28 r2 hk p0 p3 y1 p1 r0 k8 uv ut p9 wax1 hg wax0 y3 y0 wax2
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k23 23 hk p0 r2 k9 y1 p1 r0 k8 av k3 un p9 wax1 hg wax0 t0 y0 wax2
     ·exact W.g17 _k17 29 r2 hk p0 p3 y1 p1 r0 k8 uv ut p9 wax1 hg wax0 t0 y0 wax2
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k23 24 hk p0 r2 k9 y1 p1 r0 k8 av k3 un p9 wax1 t0 wax0 hg y0 wax2
     ·exact W.g17 _k17 30 r2 hk p0 p3 y1 p1 r0 k8 uv ut p9 wax1 t0 wax0 hg y0 wax2
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k23 20 hk p0 r2 rv y1 p1 r0 k8 av k3 un p9 re cm xmu2 wax2 lmu2 y4
     ·rcases nu with y5|y5
      ·exact W.g18 _k23 25 r2 hk p0 rv y5 p1 r0 k8 k3 un p9 re cm xmu wax2 lmu av y4
      ·rcases h.vCases with y8|⟨y8,t7,x3,m8,x1,x4⟩
       ·rcases h.uCases with t1|⟨t1,t8,m2,m3,m9⟩
        ·rcases nearDiv53 nuq2 with t3|⟨t3,w1⟩
         ·exact W.g17 _k17 31 r2 hk k8 y8 y1 t2 r0 p0 t1 ut p9 wax1 cm wax0 wax2 t3 y4
         ·rcases nearDiv53 nuq with t4|⟨t4,x2⟩
          ·exact W.g17 _k18 0 r2 k8 y8 hk t2 r0 p0 t1 ut p9 wax1 cm wax0 wax2 t4 y5 y4
          ·rcases step53 k (-1) with t9|t9
           ·exact False.elim (W.f7 _k8 1 p0 re k9 ie h.b0 r2 t9 hk)
           ·exact W.g16 _k14 24 re t1 y8 t9 t2 r0 r2 uk ut p9 wax1 cm wax0 wax2 hk y4
        ·exact W.g16 _k14 25 uk hk k8 t8 t2 r0 uv p0 p9 wax1 cm wax0 wax2 ur t1 y4
       ·have vr:=hv y8
        rcases nearDiv53 nuq2 with t1|⟨t1,t8⟩
        ·exact W.g17 _k18 1 r2 hk p0 y1 t2 r0 p3 k8 uv ut p9 wax1 cm wax0 wax2 t1 y4
        ·rcases nearDiv53 nuq with t3|⟨t3,w1⟩
         ·exact W.g17 _k18 2 r2 p0 hk t2 r0 p3 k8 uv ut p9 wax1 cm wax0 wax2 t3 y5 y4
         ·rcases splitGap53 h.q.hp (by decide) (0) with t4|t4
          ·exact False.elim (W.f2 _k1 1 vr k8 t4)
          ·exact W.g16 _k14 26 t4 ie p3 t2 r0 r2 uv ut p9 wax1 cm wax0 wax2 hk k8 y4
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y0|y0
   ·rcases nu with y1|y1
    ·exact W.g19 _k27 0 hk p0 r2 k9 y0 av r0 k8 cm k3 un p9 y re xmu2 y2 lmu2 y1 t2
    ·exact W.g19 _k27 1 cm hk p0 y1 k9 y0 r2 r0 k8 k3 un p9 y re lmu2 xmu2 y2 av t2
   ·rcases nu with y1|y1
    ·exact W.g19 _k27 2 cm hk p0 y0 rv y1 r2 r0 k8 k3 un p9 re y2 lmu y xmu av t2
    ·rcases nearDiv53 nuq2 with y5|⟨y5,w0⟩
     ·exact W.g18 _k23 26 r2 hk p0 p3 y0 k8 r0 cm uv ut p9 y y2 xmu2 y5 lmu2 y1 t2
     ·rcases h.bucket hg with y8|⟨y8,t7⟩|⟨y8,t7⟩|⟨y8,t7⟩
      ·exact False.elim (W.f1 _k0 0 y8 t2)
      ·exact W.g18 _k23 27 r2 y5 p0 y2 hk r0 k8 re ut p9 w0 t7 rv xmu2 y y1 uv t2
      ·rcases h.vCases with t1|⟨t1,t8,m2,m3,m9,x6⟩
       ·rcases h.uCases with t3|⟨t3,w1,w7,w9,x8⟩
        ·rcases nearDiv53 nuq with t4|⟨t4,x2⟩
         ·exact W.g18 _k23 28 r2 y5 k8 t1 t7 y2 r0 p0 t3 ut p9 w0 hk t4 xmu2 y y1 y8
         ·rcases step53 k (-1) with t9|t9
          ·exact False.elim (W.f7 _k8 2 p0 re k9 h.b0 r2 hk t9 ie)
          ·exact W.g18 _k23 29 y5 re t3 t1 x2 y2 r0 r2 t9 uk ut p9 w0 t7 xmu2 y hk y8
        ·rcases nearDiv53 nuq with t4|⟨t4,x2⟩
         ·exact W.g18 _k23 30 r2 y5 k8 w1 t7 y2 r0 uv p0 p9 w0 hk t4 xmu2 y y1 k9 y8
         ·exact W.g18 _k23 31 t3 y5 k8 uk w1 x2 y2 r0 uv ie w9 p9 w0 t7 xmu2 y hk y8
       ·have vr:=hv t1
        rcases nearDiv53 nuq with t3|⟨t3,w1⟩
        ·exact W.g18 _k24 0 r2 y5 p0 t7 y2 r0 p3 k8 uv ut p9 w0 hk t3 xmu2 y y1 y8
        ·rcases splitGap53 h.q.hp (by decide) (0) with t4|t4
         ·exact False.elim (W.f2 _k1 1 vr k8 t4)
         ·exact W.g18 _k24 1 y5 t4 ie p3 w1 y2 r0 r2 uv ut p9 w0 hk t7 xmu2 y k8 y8
      ·exact W.g18 _k24 2 r2 y5 p0 t7 y2 r0 k8 re ut p9 w0 hk rv xmu2 y y1 uv cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k3:=h.pay.pole.1;have k8:=h.q.he.2;have k9:=h.q.hv.1;have p0:=h.q.hv.2;have p2:=h.q.hL;have p6:=h.q.hX;have p9:=h.cz;have r0:=h.bi;have r2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with t2|⟨t2,m1⟩|⟨t2,m1⟩|⟨t2,m1⟩
  ·have extra:=mainY t2
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one t2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k9 1 hw high.eq h.b0 p0 k9 r2 h.q.ha wax0 hg)
   ·exact False.elim (W.f8 _k9 2 k9 h.q.ha p0 wax0 h.b0 hw r2 high.eq hg)
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨y0,y3,y4⟩
    ·rcases h.vCases with y1|⟨y1,t6,w3,w8,x5,u2⟩
     ·rcases h.uCases with y5|⟨y5,w0,m6,m7,m5⟩
      ·rcases step53 r (127) with y8|y8
       ·exact False.elim (W.f8 _k9 3 r2 k9 p0 h.b0 h.q.ha hg y8 high.eq wax0)
       ·exact W.g16 _k14 27 k9 r2 ut cm y8 t2 k8 p0 y5 hw p9 wax1 p6 wax2 y4 wax0
      ·exact False.elim (W.f8 _k9 4 h.b0 k9 r2 m6 hg p0 high.eq hw wax0)
     ·exact False.elim (W.f5 _k6 2 w8 t6 hg high.eq hw wax0)
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨y0,y3⟩
    ·exact W.g17 _k18 3 k8 high.eq r2 p0 la h.q.hc r0 av hg k3 un p9 p2 p6 wax1 y3 wax0
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨y0,y3,y4,t0⟩
    ·exact W.g17 _k18 4 r0 high.eq r2 p0 la h.q.hc k8 t0 av k3 un p9 wax1 wax2 wax3 hg wax0
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨y0,y3,y4⟩
    ·exact W.g17 _k18 5 r2 la av p0 high.eq h.q.hc r0 hg k8 k3 un p9 p2 wax1 wax2 y4 wax0
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨y0,y3,y4,_⟩
    ·rcases h.mains60 high with ⟨y1,t6⟩|⟨y1,t6,w3,w8⟩|⟨y1,t6,w3,w8⟩|⟨y1,t6,w3,w8,x5⟩|⟨y1,t6,w3,w8,x5⟩
     ·rcases h.vCases with y5|⟨y5,w0,m6,m7,m5,x0⟩
      ·exact W.g17 _k18 6 av p0 high.w2 lm t2 r0 k8 cm high.eq y1 y5 p9 wax1 p6 wax2 y4 wax0
      ·exact False.elim (W.f1 _k0 1 y1 m5)
     ·exact W.g17 _k18 7 w3 k8 k9 high.eq t2 r0 cm ie av ut p9 wax1 p6 wax2 y4 high.w2 wax0
     ·rcases h.vCases with y5|⟨y5,w0,m6,m7,m5,x0⟩
      ·exact W.g17 _k18 8 cm h.q.ha lm t2 r0 k8 t6 y5 y1 ut p9 wax1 p6 wax2 y4 high.eq wax0
      ·exact False.elim (W.f6 _k7 2 h.q.hi w3 high.w2 k8 y5 w0)
     ·exact W.g17 _k18 9 k8 cm high.eq lm t6 t2 r0 w3 y1 ut p9 wax1 p6 wax2 y4 ie wax0
     ·exact W.g17 _k18 10 w3 k8 t6 high.eq t2 r0 cm lm y1 ut p9 wax1 p6 wax2 y4 ie wax0
   ·rcases se t2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4,_⟩|⟨y0,y3⟩
     ·exact False.elim (W.f3 _k3 21 y0 wax0)
     ·exact False.elim (W.f3 _k3 22 y0 wax0)
     ·exact False.elim (W.f3 _k2 28 y0 wax0)
     ·exact False.elim (W.f3 _k3 8 y0 wax0)
     ·exact False.elim (W.f3 _k3 13 y0 wax0)
     ·exact False.elim (W.f3 _k3 17 y0 wax0)
     ·exact False.elim (W.f3 _k3 20 y0 wax0)
     ·exact W.g17 _k18 11 lm p0 high.eq t2 r0 k8 cm high.w2 high.w5 ut p9 p2 p6 y7 y3 uv wax0
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨y0,y3⟩
     ·exact W.g17 _k18 12 ge8 k8 lm high.eq t2 r0 high.w5 cm high.w2 p0 ut p9 p2 p6 wax1 y3 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact W.g17 _k18 13 av high.eq p0 m1 high.w2 lm la k8 r2 r0 ut p9 p2 p6 y y2 t2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact W.g17 _k18 14 av m1 p0 high.w2 lm high.eq la k8 r2 r0 ut p9 p2 p6 y y2 t2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact W.g17 _k18 15 av high.eq p0 high.w2 m1 lm la k8 r2 r0 ut p9 p2 p6 y y2 t2
theorem JoinG73p128x351aux:MixRules62 .aux 128 ⟨577280,577280,-1786880,461260,432180,-893440,-116020,0,187225,1786880,0,158080,-398276,97812,25235,2104,5166⟩ 16302:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k3:=h.pay.pole.1;have k8:=h.q.he.2;have p1:=h.q.hc;have p2:=h.q.hL;have p3:=h.q.hi;have p6:=h.q.hX;have p9:=h.cz;have r1:=h.b0;have r2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y6,y9,t5,w6⟩|⟨y6,y9⟩|⟨y6,y9⟩|⟨y6,y9⟩|⟨y6,y9⟩
  ·rcases (Narrow73.zero0 mix y6 (by decide)) with ⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0,m4⟩
   ·exact W.g15 _k11 27 y6 erz ezr p1 k3 un p9 y9 t5 w6 t0
   ·exact W.g15 _k11 28 y6 erz ezr p1 k3 un y9 t5 w6 m4 t0
  ·rcases (Narrow73.zero1 mix y6 (by decide)) with ⟨y0,y3⟩|⟨y0,y3,y4⟩
   ·exact W.g15 _k11 29 k3 ezr p1 erz un p9 p2 p6 y9 y3 y6
   ·exact W.g15 _k11 30 y3 k3 ezr p1 erz un p2 p6 y9 y4 y6
  ·rcases (Narrow73.zero2 mix y6 (by decide)) with ⟨y0,y3⟩
   ·exact W.g15 _k11 31 k3 ezr p1 erz un p9 p2 p6 y9 y3 y6
  ·rcases (Narrow73.zero3 mix y6 (by decide)) with ⟨y0,y3⟩
   ·exact W.g15 _k12 0 k3 ezr p1 erz un p9 p2 p6 y9 y3 y6
  ·rcases (Narrow73.zero4 mix y6 (by decide)) with ⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with y1|y1
    ·exact False.elim (W.f6 _k7 0 kwz y1 h.q.hv.1 ez y6)
    ·rcases h.neg hz with y5|⟨y5,w0⟩
     ·rcases h.vCases with y8|⟨y8,t7,x3,m8,x1,x4⟩
      ·rcases h.uCases with t1|⟨t1,t8,m2,m3,m9⟩
       ·rcases h.zeros60 with ⟨t3,w1⟩|⟨t3,w1⟩|⟨t3,w1,w7,w9⟩|⟨t3,w1,w7,w9⟩|⟨t3,w1,w7,w9⟩|⟨t3,w1,w7,w9⟩|⟨t3,w1,w7,w9⟩
        ·rcases splitGap53 h.modT (by decide) (0) with t4|t4
         ·exact False.elim (W.f2 _k1 0 t3 t1 t4)
         ·exact W.g15 _k12 1 t4 r2 y1 y8 p1 r1 p9 p2 y3 y9 y4 k8 y0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with t4|t4
         ·rcases step53 r (32) with t9|t9
          ·exact W.g15 _k12 2 t9 y1 y8 p1 h.q.hK ut p9 p2 y3 y9 y4 y6
          ·exact W.g17 _k18 16 y8 k8 t9 ay p1 w1 p3 ut p9 p2 y3 y9 y4 t4 y0
         ·rcases step53 k (0) with t9|t9
          ·rcases step53 r (32) with w4|w4
           ·exact W.g15 _k12 3 y1 w4 p1 kz y8 ut p9 p2 y3 y9 y4 y6
           ·rcases step53 e (0) with m0|m0
            ·exact W.g15 _k12 4 r2 m0 w4 y8 p1 r1 ut p9 p2 y3 y9 y4 y0
            ·exact False.elim (W.f7 _k8 0 t9 r2 h.q.hv.1 w4 m0 r1 ez y0)
          ·exact W.g15 _k12 5 y8 ez y1 p3 p1 t9 ut p9 p2 y3 y9 y4 y6
        ·exact W.g16 _k14 28 ez p3 r2 w1 p1 r1 w7 y8 ut p9 p2 y3 y9 y4 y6
        ·exact W.g16 _k14 29 r2 w1 p1 r1 w7 k8 ut p9 p2 y3 y9 y4 y8 y6
        ·exact W.g16 _k14 28 ez p3 r2 w1 p1 r1 w7 y8 ut p9 p2 y3 y9 y4 y6
        ·exact W.g16 _k14 30 k8 y8 r2 w1 p1 r1 w7 ut p9 p2 y3 y9 y4 y6
        ·exact W.g16 _k14 30 k8 y8 r2 w1 p1 r1 w7 ut p9 p2 y3 y9 y4 y6
       ·exact W.g15 _k12 6 k8 y1 t8 p1 m9 y8 p9 p2 y3 y9 y4 um y6
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y8
       exact W.g15 _k12 7 y5 ut p3 p1 r1 r2 y8 ez p9 p2 y3 y9 y4 y6
     ·rcases h.vCases with y8|⟨y8,t7,x3,m8,x1,x4⟩
      ·exact W.g15 _k12 8 y5 y1 p1 p3 ut y8 p9 p2 y3 y9 y4 y0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y8
       rcases splitGap53 h.q.hp (by decide) (16) with t1|t1
       ·exact False.elim (W.f5 _k6 0 y8 ve w0 t1 y6)
       ·exact W.g15 _k12 9 ut t1 p3 p1 y5 y8 p9 p2 y3 y9 y4 y0
   ·exact W.g15 _k12 10 y3 ez kwz p1 p3 kz ut k8 p2 p6 y9 y4 y6
   ·exact W.g15 _k12 11 k8 ez kwz p1 p3 kz ut p9 p2 p6 y9 y3 y0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k7:=h.q.he.1;have k8:=h.q.he.2;have p0:=h.q.hv.2;have p1:=h.q.hc;have p2:=h.q.hL;have p3:=h.q.hi;have p5:=h.q.ha;have p6:=h.q.hX;have p9:=h.cz;have r1:=h.b0;have r2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y6,y9⟩|⟨y6,y9⟩|⟨y6,y9,t5⟩|⟨y6,y9,t5⟩|⟨y6,y9⟩
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·rcases hf with y1|y1
    ·exact W.g16 _k14 31 h.q.hK y1 ie p3 r2 p1 r1 k8 ut p9 p2 p6 y9 y3 hg
    ·exact W.g17 _k18 17 y6 y1 ie r2 p5 p1 r1 k7 p3 ut p9 p2 p6 y9 y3 hg
   ·rcases hf with y1|y1
    ·exact W.g16 _k15 0 r2 y0 ie p3 p0 p1 r1 y1 ut p9 p2 p6 y9 y4 hg
    ·exact W.g17 _k18 18 r2 y6 ie k7 p1 r1 av y1 h.pay.pole.1 un p9 p2 p6 y9 y4 hg
   ·exact False.elim (W.f3 _k2 18 y6 y0)
   ·exact False.elim (W.f3 _k2 19 y6 y0)
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·exact False.elim (W.f3 _k2 20 y6 y0)
   ·rcases hf with y1|y1
    ·exact W.g16 _k15 1 r2 y6 p0 p3 p1 r1 ie y1 ut p9 p2 p6 y9 y4 hg
    ·rcases h.far1 hg more y6 with y5|y5
     ·rcases splitGap53 h.q.hp (by decide) (70) with y8|y8
      ·rcases step53 r (140) with t1|t1
       ·exact False.elim (W.f8 _k9 0 h.q.hv.1 y6 r2 p5 p0 r1 y1 t1 hg)
       ·rcases h.vCases with t3|⟨t3,w1,w7,w9,x8,x9⟩
        ·exact W.g17 _k18 19 cm y6 t1 p0 t3 r2 r1 y1 p5 ut p9 p2 y5 y9 y4 y8
        ·exact False.elim (W.f6 _k7 1 hg y6 k8 y8 w9 w1 y1)
      ·rcases h.bucket hg with t1|⟨t1,t8⟩|⟨t1,t8⟩|⟨t1,t8⟩
       ·exact W.g16 _k15 2 cm y6 ie y8 t1 r1 p3 k7 ut p9 p2 y5 y9 y4 r2
       ·exact W.g17 _k18 20 p3 y6 t8 p5 y1 ie r1 r2 k7 ut p9 p2 y5 y9 y4 t1
       ·exact W.g17 _k18 21 t8 k7 r2 p5 y1 y6 r1 ie p3 ut p9 p2 y5 y9 y4 t1
       ·exact W.g17 _k18 22 y6 k7 r2 p5 t8 y1 r1 ie p3 ut p9 p2 y5 y9 y4 t1
     ·exact W.g17 _k18 23 p3 y6 cm ie p5 y1 r1 r2 k7 ut p9 p2 p6 y9 y4 y5
   ·exact False.elim (W.f3 _k2 8 y6 y0)
   ·exact False.elim (W.f3 _k2 12 y6 y0)
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·exact False.elim (W.f3 _k2 21 y0 y6)
   ·exact False.elim (W.f3 _k2 22 y3 y6)
   ·exact W.g16 _k15 3 r2 ie her gr r1 cm p3 p1 ut p9 y3 p6 t5 y4 y6
   ·exact W.g16 _k15 4 hw ie k8 her gr cm p3 ut p9 p2 p6 t5 y3 y0
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·exact False.elim (W.f3 _k2 23 y0 y6)
   ·exact False.elim (W.f3 _k2 24 y3 y6)
   ·exact False.elim (W.f3 _k2 25 y0 y6)
   ·exact W.g16 _k15 5 hw ie k8 her gr ut cm p3 p9 p2 p6 t5 y3 y6
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·exact False.elim (W.f3 _k2 26 y0 y6)
   ·exact False.elim (W.f3 _k2 27 y3 y6)
   ·exact False.elim (W.f3 _k2 28 y0 y6)
   ·exact W.g16 _k15 6 hw ie k8 her gr cm p3 ut p9 p2 p6 y9 y3 y6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k3:=h.pay.pole.1;have k7:=h.q.he.1;have p0:=h.q.hv.2;have p1:=h.q.hc;have p3:=h.q.hi;have p4:=h.q.hr;have p5:=h.q.ha;have p9:=h.cz;have r1:=h.b0;have r2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=p4;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with t2|t2
  ·specialize eqn2 t2
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn t2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn2 with ⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 3 hk k7 r2 p5 y1 p1 r1 ie p3 ut p9 y0 hX wax1 y3 lmu2 hg
     ·exact W.g17 _k18 24 r2 hk p0 p3 y1 p1 r1 ie ut p9 y0 hX wax1 y3 lmu2 hg
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 4 hk k7 r2 p5 y1 p1 r1 ie p3 ut p9 hg y0 wax1 t0 xmu2 y3
     ·exact W.g17 _k18 25 r2 hk p0 p3 y1 p1 r1 ie ut p9 hg y0 wax1 t0 xmu2 y3
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 5 hk k7 r2 p5 y0 p1 r1 ie p3 ut p9 hg y1 wax1 xmu2 lmu2 t0
     ·rcases nu with y5|y5
      ·exact W.g18 _k24 6 r2 hk k7 y4 p1 r1 p3 ie k3 p5 p9 hg y5 wax1 y3 wax0 av t0
      ·exact W.g17 _k18 26 r2 hk p0 p3 y4 p1 r1 ie ut p9 hg wax1 y3 wax0 y5 t0
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 7 h.q.hK k7 r2 p5 y1 p1 r1 ie p3 ut p9 p4 cm wax1 xmu2 lmu2 y4
     ·rcases nu with y5|y5
      ·exact W.g18 _k24 8 r2 hk k7 y5 p1 r1 p3 ie k3 p5 p9 y3 hg wax1 y0 wax0 av y4
      ·exact W.g17 _k18 27 r2 hk p0 p3 p1 r1 ie ut p9 y3 hg wax1 y0 wax0 y5 y4
   ·rcases eqn2 with ⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 9 hk k7 r2 p5 y1 p1 r1 ie p3 ut p9 wax3 wax2 hg y3 y0 wax1
     ·exact W.g17 _k18 28 r2 hk p0 p3 y1 p1 r1 ie ut p9 wax3 wax2 hg y3 y0 wax1
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 10 hk k7 r2 p5 y1 p1 r1 ie p3 ut p9 wax3 y0 hg t0 xmu2 wax1
     ·exact W.g17 _k18 29 r2 hk p0 p3 y1 p1 r1 ie ut p9 wax3 y0 hg t0 xmu2 wax1
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 11 hk k7 r2 p5 y0 p1 r1 ie p3 ut p9 wax3 y1 hg xmu2 lmu2 t0
     ·rcases nu with y5|y5
      ·exact W.g18 _k24 12 r2 hk k7 y4 p1 r1 p3 ie k3 p5 p9 wax3 y5 hg wax1 wax0 av t0
      ·exact W.g17 _k18 30 r2 hk p0 p3 y4 p1 r1 ie ut p9 wax3 hg wax1 wax0 y5 t0
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 13 h.q.hK k7 r2 p5 y1 p1 r1 ie p3 ut p9 p4 wax3 cm xmu2 lmu2 y4
     ·rcases nu with y5|y5
      ·exact W.g18 _k24 14 r2 hk k7 y5 p1 r1 p3 ie k3 p5 p9 y3 wax3 hg y0 wax0 av y4
      ·exact W.g17 _k18 31 r2 hk p0 p3 p1 r1 ie ut p9 y3 wax3 hg y0 wax0 y5 y4
   ·rcases eqn2 with ⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 15 hk k7 r2 p5 wax2 p1 r1 ie p3 ut p9 hg y1 wax1 y3 y0 wax3
     ·exact W.g17 _k19 0 r2 hk p0 p3 wax2 p1 r1 ie ut p9 hg y1 wax1 y3 y0 wax3
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 16 hk k7 r2 p5 wax2 p1 r1 ie p3 ut p9 hg y1 wax1 t0 y0 wax3
     ·exact W.g17 _k19 1 r2 hk p0 p3 wax2 p1 r1 ie ut p9 hg y1 wax1 t0 y0 wax3
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 17 hk k7 r2 p5 y0 p1 r1 ie p3 ut p9 hg y1 t0 xmu2 lmu2 wax3
     ·exact W.g17 _k19 2 r2 hk p0 p3 y0 p1 r1 ie ut p9 hg y1 t0 xmu2 lmu2 wax3
    ·exact W.g16 _k15 7 h.q.hK p4 r1 re ie t2 p3 r2 ut p9 y3 cm y0 wax3 y4
   ·rcases eqn2 with ⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 18 hk k7 r2 p5 y1 p1 r1 ie p3 ut p9 wax1 hg wax0 y3 y0 wax2
     ·exact W.g17 _k19 3 r2 hk p0 p3 y1 p1 r1 ie ut p9 wax1 hg wax0 y3 y0 wax2
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 19 hk k7 r2 p5 y1 p1 r1 ie p3 ut p9 wax1 hg wax0 t0 y0 wax2
     ·exact W.g17 _k19 4 r2 hk p0 p3 y1 p1 r1 ie ut p9 wax1 hg wax0 t0 y0 wax2
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 20 hk k7 r2 p5 y1 p1 r1 ie p3 ut p9 wax1 t0 wax0 hg y0 wax2
     ·exact W.g17 _k19 5 r2 hk p0 p3 y1 p1 r1 ie ut p9 wax1 t0 wax0 hg y0 wax2
    ·exact W.g16 _k15 7 h.q.hK p4 r1 re ie t2 p3 r2 ut p9 wax1 cm wax0 wax2 y4
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y0|y0
   ·rcases nu with y1|y1
    ·exact W.g19 _k27 3 hk k7 r2 p5 y0 p3 r1 ie cm ut p9 y p4 xmu2 y2 lmu2 y1 t2
    ·exact W.g19 _k27 4 cm hk y1 k7 y0 r2 r1 p3 ie k3 p5 p9 y p4 lmu2 xmu2 y2 av t2
   ·rcases nu with y1|y1
    ·exact W.g19 _k27 5 cm hk y0 k7 y1 r2 r1 p3 ie k3 p5 p9 p4 y2 lmu y xmu av t2
    ·rcases nearDiv53 nuq2 with y5|⟨y5,w0⟩
     ·exact W.g18 _k24 21 r2 hk p0 p3 y0 ie r1 cm ut p9 y y2 xmu2 y5 lmu2 y1 t2
     ·rcases h.bucket hg with y8|⟨y8,t7⟩|⟨y8,t7⟩|⟨y8,t7⟩
      ·exact False.elim (W.f1 _k0 0 y8 t2)
      ·exact W.g18 _k24 22 r2 y5 p3 y2 hk r1 h.q.hs ie ut p9 w0 t7 rv xmu2 y y1 t2
      ·exact W.g18 _k24 23 r2 y5 p3 t7 y2 r1 h.q.hs ie ut p9 w0 hk rv xmu2 y y1 y8
      ·exact W.g18 _k24 24 r2 y5 p3 t7 y2 r1 h.q.hs ie ut p9 w0 hk rv xmu2 y y1 cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k3:=h.pay.pole.1;have k7:=h.q.he.1;have k8:=h.q.he.2;have k9:=h.q.hv.1;have p1:=h.q.hc;have p2:=h.q.hL;have p3:=h.q.hi;have p5:=h.q.ha;have p6:=h.q.hX;have p9:=h.cz;have r1:=h.b0;have r2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with t2|⟨t2,m1⟩|⟨t2,m1⟩|⟨t2,m1⟩
  ·have extra:=mainY t2
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one t2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k9 1 hw high.eq r1 h.q.hv.2 k9 r2 p5 wax0 hg)
   ·exact False.elim (W.f8 _k9 2 k9 p5 h.q.hv.2 wax0 r1 hw r2 high.eq hg)
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨y0,y3,y4⟩
    ·exact W.g17 _k19 6 hw av un k3 ie r2 p1 r1 k9 hg high.eq p9 wax1 p6 wax2 y4 wax0
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨y0,y3⟩
    ·exact W.g17 _k19 7 ie high.eq r2 k7 p1 r1 av hg k3 un p9 p2 p6 wax1 y3 wax0
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨y0,y3,y4,t0⟩
    ·exact W.g17 _k19 8 r1 high.eq r2 k7 p1 ie t0 av k3 un p9 wax1 wax2 wax3 hg wax0
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨y0,y3,y4⟩
    ·rcases step53 r (89) with y1|y1
     ·exact W.g17 _k19 9 k9 r2 y1 p5 high.eq p1 r1 hg ie ut p9 p2 wax1 wax2 y4 wax0
     ·rcases h.vCases with y5|⟨y5,w0,m6,m7,m5,x0⟩
      ·rcases step53 k (83) with y8|y8
       ·rcases step53 e (0) with t1|t1
        ·exact False.elim (W.f7 _k8 3 t1 r1 ie y1 k9 y8 r2 wax0)
        ·exact W.g16 _k15 8 t1 y5 t2 r1 cm y1 r2 ut p9 p2 wax1 wax2 y4 wax0
       ·exact W.g16 _k15 9 k7 p3 y1 y8 t2 y5 cm ut p9 p2 wax1 wax2 y4 wax0
      ·exact W.g17 _k19 10 ie high.eq p3 r2 w0 p1 y5 r1 hg ut p9 p2 wax1 wax2 y4 wax0
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨y0,y3,y4,_⟩
    ·rcases h.mains60 high with ⟨y1,t6⟩|⟨y1,t6,w3,w8⟩|⟨y1,t6,w3,w8⟩|⟨y1,t6,w3,w8,x5⟩|⟨y1,t6,w3,w8,x5⟩
     ·rcases h.vCases with y5|⟨y5,w0,m6,m7,m5,x0⟩
      ·rcases splitGap53 h.modT (by decide) (0) with y8|y8
       ·exact W.g17 _k19 11 uv k7 high.eq t2 ie cm lm y8 av p9 wax1 p6 wax2 y4 y1 wax0
       ·exact W.g17 _k19 12 k7 high.w2 lm t2 ie cm high.eq y8 p3 p9 wax1 p6 wax2 y4 wax0
      ·exact False.elim (W.f1 _k0 1 y1 m5)
     ·rcases splitGap53 h.q.hp (by decide) (42) with y5|y5
      ·exact W.g17 _k19 13 av h.q.hv.2 t6 lm p1 hg k8 k3 un p9 wax1 p6 wax2 y4 y5 wax0
      ·rcases h.vCases with y8|⟨y8,t7,x3,m8,x1,x4⟩
       ·exact W.g17 _k19 14 high.eq y8 k7 p3 t2 t6 cm ut p9 wax1 p6 wax2 y4 y5 wax0
       ·exact W.g17 _k19 15 high.eq high.w2 y8 p3 t2 ie cm ut p9 wax1 p6 wax2 y4 t7 wax0
     ·rcases h.vCases with y5|⟨y5,w0,m6,m7,m5,x0⟩
      ·exact W.g17 _k19 16 cm p5 lm t2 p3 t6 y5 ut p9 wax1 p6 wax2 y4 high.eq wax0
      ·exact False.elim (W.f6 _k7 2 p3 w3 high.w2 k8 y5 w0)
     ·rcases h.vCases with y5|⟨y5,w0,m6,m7,m5,x0⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y8|y8
       ·exact False.elim (W.f8 _k9 5 k9 high.eq lm t6 y8 ay ie)
       ·rcases step53 k (106) with t1|t1
        ·exact W.g18 _k24 25 k8 cm ya lm t1 t2 y8 high.eq ut p9 wax1 p6 wax2 y4 ie wax0
        ·exact W.g17 _k19 17 k7 hg t6 y5 p3 p1 high.eq t1 ut p9 wax1 p6 wax2 y4 wax0
      ·exact False.elim (W.f6 _k7 3 y5 high.w2 t6 ie w0)
     ·rcases h.vCases with y5|⟨y5,w0,m6,m7,m5,x0⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y8|y8
       ·exact False.elim (W.f8 _k9 6 k9 t6 ay high.eq lm ie y8)
       ·rcases step53 k (106) with t1|t1
        ·exact W.g18 _k24 26 k8 t1 lm high.eq t2 cm ya y8 ut p9 wax1 p6 wax2 y4 ie wax0
        ·exact W.g17 _k19 18 t1 high.eq ie t6 wax0 p1 y5 ut p9 wax1 p6 wax2 y4 p3 hg
      ·exact False.elim (W.f6 _k7 4 t6 y5 high.w2 ie w0)
   ·rcases se t2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4,_⟩|⟨y0,y3⟩
     ·exact False.elim (W.f3 _k3 21 y0 wax0)
     ·exact False.elim (W.f3 _k3 22 y0 wax0)
     ·exact False.elim (W.f3 _k2 28 y0 wax0)
     ·exact False.elim (W.f3 _k3 8 y0 wax0)
     ·exact False.elim (W.f3 _k3 13 y0 wax0)
     ·exact False.elim (W.f3 _k3 17 y0 wax0)
     ·exact False.elim (W.f3 _k3 20 y0 wax0)
     ·exact W.g17 _k19 19 p3 lm high.eq ie t2 k7 cm high.w2 ut p9 p2 p6 y7 y3 wax0
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨y0,y3⟩
     ·exact W.g17 _k19 20 ge8 high.eq lm p3 ie t2 k7 cm high.w2 ut p9 p2 p6 wax1 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact W.g17 _k19 21 p3 high.eq k7 m1 p5 lm r1 ie r2 ut p9 p2 p6 y y2 t2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact W.g17 _k19 22 p3 m1 k7 p5 lm high.eq r1 ie r2 ut p9 p2 p6 y y2 t2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact W.g17 _k19 23 p3 high.eq k7 p5 m1 lm r1 ie r2 ut p9 p2 p6 y y2 t2
theorem JoinG73p128x352aux:MixRules62 .aux 128 ⟨7770415360,7770415360,-23798785920,6210230580,5689162380,-11899392960,-1560184780,0,2368665290,7965868160,0,2064488800,-5202438649,1256452218,307340755,56743061,73523989⟩ 209408703:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k3:=h.pay.pole.1;have k8:=h.q.he.2;have p1:=h.q.hc;have p2:=h.q.hL;have p3:=h.q.hi;have p6:=h.q.hX;have p9:=h.cz;have r1:=h.b0;have r2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y6,y9,t5,w6⟩|⟨y6,y9⟩|⟨y6,y9⟩|⟨y6,y9⟩|⟨y6,y9⟩
  ·rcases (Narrow73.zero0 mix y6 (by decide)) with ⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0,m4⟩
   ·exact W.g15 _k12 12 y6 erz ezr p1 k3 un p9 y9 t5 w6 t0
   ·exact W.g15 _k12 13 y6 erz ezr p1 k3 un y9 t5 w6 m4 t0
  ·rcases (Narrow73.zero1 mix y6 (by decide)) with ⟨y0,y3⟩|⟨y0,y3,y4⟩
   ·exact W.g15 _k12 14 k3 ezr p1 erz un p9 p2 p6 y9 y3 y6
   ·exact W.g15 _k12 15 y3 k3 ezr p1 erz un p2 p6 y9 y4 y6
  ·rcases (Narrow73.zero2 mix y6 (by decide)) with ⟨y0,y3⟩
   ·exact W.g15 _k12 16 k3 ezr p1 erz un p9 p2 p6 y9 y3 y6
  ·rcases (Narrow73.zero3 mix y6 (by decide)) with ⟨y0,y3⟩
   ·exact W.g15 _k12 17 k3 ezr p1 erz un p9 p2 p6 y9 y3 y6
  ·rcases (Narrow73.zero4 mix y6 (by decide)) with ⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with y1|y1
    ·exact False.elim (W.f6 _k7 0 kwz y1 h.q.hv.1 ez y6)
    ·rcases h.neg hz with y5|⟨y5,w0⟩
     ·rcases h.vCases with y8|⟨y8,t7,x3,m8,x1,x4⟩
      ·rcases h.uCases with t1|⟨t1,t8,m2,m3,m9⟩
       ·rcases h.zeros60 with ⟨t3,w1⟩|⟨t3,w1⟩|⟨t3,w1,w7,w9⟩|⟨t3,w1,w7,w9⟩|⟨t3,w1,w7,w9⟩|⟨t3,w1,w7,w9⟩|⟨t3,w1,w7,w9⟩
        ·rcases splitGap53 h.modT (by decide) (0) with t4|t4
         ·exact False.elim (W.f2 _k1 0 t3 t1 t4)
         ·exact W.g15 _k12 18 t4 r2 y1 y8 p1 r1 p9 p2 y3 y9 y4 k8 y0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with t4|t4
         ·rcases step53 r (32) with t9|t9
          ·exact W.g15 _k12 19 t9 y1 y8 p1 h.q.hK ut p9 p2 y3 y9 y4 y6
          ·exact W.g17 _k19 24 y8 k8 t9 ay p1 w1 p3 ut p9 p2 y3 y9 y4 t4 y0
         ·rcases step53 k (0) with t9|t9
          ·rcases step53 r (32) with w4|w4
           ·exact W.g15 _k12 20 y1 w4 p1 kz y8 ut p9 p2 y3 y9 y4 y6
           ·rcases step53 e (0) with m0|m0
            ·exact W.g15 _k12 21 r2 m0 w4 y8 p1 r1 ut p9 p2 y3 y9 y4 y0
            ·exact False.elim (W.f7 _k8 0 t9 r2 h.q.hv.1 w4 m0 r1 ez y0)
          ·exact W.g15 _k12 22 y8 ez y1 p3 p1 t9 ut p9 p2 y3 y9 y4 y6
        ·exact W.g16 _k15 10 ez p3 r2 w1 p1 r1 w7 y8 ut p9 p2 y3 y9 y4 y6
        ·exact W.g16 _k15 11 r2 w1 p1 r1 w7 k8 ut p9 p2 y3 y9 y4 y8 y6
        ·exact W.g16 _k15 10 ez p3 r2 w1 p1 r1 w7 y8 ut p9 p2 y3 y9 y4 y6
        ·exact W.g16 _k15 12 k8 y8 r2 w1 p1 r1 w7 ut p9 p2 y3 y9 y4 y6
        ·exact W.g16 _k15 12 k8 y8 r2 w1 p1 r1 w7 ut p9 p2 y3 y9 y4 y6
       ·exact W.g15 _k12 23 k8 y1 t8 p1 m9 y8 p9 p2 y3 y9 y4 um y6
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y8
       exact W.g15 _k12 24 y5 ut p3 p1 r1 r2 y8 ez p9 p2 y3 y9 y4 y6
     ·rcases h.vCases with y8|⟨y8,t7,x3,m8,x1,x4⟩
      ·exact W.g15 _k12 25 y5 y1 p1 p3 ut y8 p9 p2 y3 y9 y4 y0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y8
       rcases splitGap53 h.q.hp (by decide) (16) with t1|t1
       ·exact False.elim (W.f5 _k6 0 y8 ve w0 t1 y6)
       ·exact W.g15 _k12 26 ut t1 p3 p1 y5 y8 p9 p2 y3 y9 y4 y0
   ·exact W.g15 _k12 27 y3 ez kwz p1 p3 kz ut k8 p2 p6 y9 y4 y6
   ·exact W.g15 _k12 28 k8 ez kwz p1 p3 kz ut p9 p2 p6 y9 y3 y0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k3:=h.pay.pole.1;have k8:=h.q.he.2;have k9:=h.q.hv.1;have p0:=h.q.hv.2;have p1:=h.q.hc;have p2:=h.q.hL;have p3:=h.q.hi;have p6:=h.q.hX;have p9:=h.cz;have r1:=h.b0;have r2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y6,y9⟩|⟨y6,y9⟩|⟨y6,y9,t5⟩|⟨y6,y9,t5⟩|⟨y6,y9⟩
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·rcases hf with y1|y1
    ·exact W.g16 _k15 13 h.q.hK y1 k8 p3 r2 p1 r1 p0 ut p9 p2 p6 y9 y3 hg
    ·exact W.g17 _k19 25 y6 y1 k8 r2 p1 r1 p0 av k3 un p9 p2 p6 y9 y3 hg
   ·rcases hf with y1|y1
    ·exact W.g16 _k15 14 r2 y0 k8 p3 p0 p1 r1 y1 ut p9 p2 p6 y9 y4 hg
    ·exact W.g17 _k19 26 r2 y6 k8 p0 p1 r1 av y1 k3 un p9 p2 p6 y9 y4 hg
   ·exact False.elim (W.f3 _k2 18 y6 y0)
   ·exact False.elim (W.f3 _k2 19 y6 y0)
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·exact False.elim (W.f3 _k2 20 y6 y0)
   ·rcases hf with y1|y1
    ·exact W.g16 _k15 15 r2 y6 p0 p3 p1 r1 k8 y1 ut p9 p2 p6 y9 y4 hg
    ·rcases h.far1 hg more y6 with y5|y5
     ·rcases splitGap53 h.q.hp (by decide) (70) with y8|y8
      ·rcases h.vCases with t1|⟨t1,t8,m2,m3,m9,x6⟩
       ·rcases splitGap53 h.q.hp (by decide) (69) with t3|t3
        ·exact False.elim (W.f9 _k10 0 r2 y6 k8 h.q.ha p0 r1 t3 y1 k9 hg)
        ·rcases h.bucket hg with t4|⟨t4,x2⟩|⟨t4,x2⟩|⟨t4,x2⟩
         ·rcases step53 r (140) with t9|t9
          ·exact False.elim (W.f9 _k10 1 hg y6 t9 h.q.ha r2 r1 ie y1 k9 t3)
          ·rcases h.uCases with w4|⟨w4,u7,u5,u8,u9⟩
           ·rcases step53 k (57) with m0|m0
            ·rcases step53 i (0) with x7|x7
             ·exact False.elim (W.f6 _k7 5 x7 y6 r2 m0 k9 r1 t9)
             ·rcases step53 k (56) with u1|u1
              ·exact False.elim (W.f6 _k7 6 y6 u1 k9 r2 r1 p0 t9)
              ·exact W.g16 _k15 16 x7 y6 t3 cm t4 p0 ut p9 p2 y5 y9 y4 u1 t9
            ·exact W.g16 _k15 17 cm y6 t9 p3 t1 t4 m0 ut p9 p2 y5 y9 y4 t3
           ·exact False.elim (W.f9 _k10 2 hg y6 p0 u5 r2 r1 k9 y1 k8 y8)
         ·exact False.elim (W.f3 _k3 30 gr y8 k8 t4)
         ·exact False.elim (W.f3 _k3 31 gr k8 y8 t4)
         ·exact False.elim (W.f3 _k4 0 gr k8 y8 t4)
       ·exact False.elim (W.f6 _k7 7 m3 y6 k8 t8 y1 y8 hg)
      ·rcases h.bucket hg with t1|⟨t1,t8⟩|⟨t1,t8⟩|⟨t1,t8⟩
       ·rcases h.vCases with t3|⟨t3,w1,w7,w9,x8,x9⟩
        ·exact W.g16 _k15 18 cm y6 ut h.q.he.1 t1 r1 t3 p9 p2 y5 y9 y4 r2 y8
        ·rcases step53 k (59) with t4|t4
         ·exact False.elim (W.f6 _k7 8 w9 y6 t4 t3 p3 ie y8)
         ·exact W.g16 _k15 19 p3 y6 p0 cm t1 ie t4 ut p9 p2 y5 y9 y4 y8
       ·exact W.g17 _k19 27 av y6 t8 y1 k8 r1 r2 p0 k3 un p9 p2 y5 y9 y4 t1
       ·exact W.g17 _k19 28 t8 p0 r2 y1 y6 r1 k8 av k3 un p9 p2 y5 y9 y4 t1
       ·exact W.g17 _k19 29 y6 p0 r2 t8 y1 r1 k8 av k3 un p9 p2 y5 y9 y4 t1
     ·exact W.g17 _k19 30 av y6 cm k8 y1 r1 r2 p0 k3 un p9 p2 p6 y9 y4 y5
   ·exact False.elim (W.f3 _k2 8 y6 y0)
   ·exact False.elim (W.f3 _k2 12 y6 y0)
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·exact False.elim (W.f3 _k2 21 y0 y6)
   ·exact False.elim (W.f3 _k2 22 y3 y6)
   ·rcases hf with y1|y1
    ·exact W.g16 _k15 20 r2 y1 k8 p3 p1 r1 hg p0 ut p9 y3 p6 t5 y4 y6
    ·rcases step53 r (129) with y5|y5
     ·rcases h.vCases with y8|⟨y8,t7,x3,m8,x1,x4⟩
      ·exact W.g17 _k19 31 y1 y8 her ie ef r2 r1 cm y6 ut p9 y3 p6 t5 y4 h.q.ha
      ·exact False.elim (W.f5 _k6 1 y1 m8 t7 hg y5 y0)
     ·rcases h.bucket hg with y8|⟨y8,t7⟩|⟨y8,t7⟩|⟨y8,t7⟩
      ·rcases h.vCases with t1|⟨t1,t8,m2,m3,m9,x6⟩
       ·exact W.g16 _k15 21 cm k8 t1 y8 r1 ef y5 ut p9 y3 p6 t5 y4 y6
       ·rcases splitGap53 h.q.hp (by decide) (64) with t3|t3
        ·exact False.elim (W.f2 _k1 2 t3 k8 y5)
        ·exact W.g16 _k15 22 k8 cm ie r2 y8 r1 t3 p3 ut p9 y3 p6 t5 y4 y6
      ·exact W.g17 _k20 0 y8 r2 av t7 p0 r1 k8 y1 k3 un p9 y3 p6 t5 y4 y0
      ·exact W.g17 _k20 1 y1 t7 p0 y0 r2 r1 av k8 k3 un p9 y3 p6 t5 y4 y8
      ·exact W.g17 _k20 2 av y0 k8 t7 y1 r1 r2 p0 k3 un p9 y3 p6 t5 y4 y8
   ·exact W.g16 _k15 23 hw ie k8 her gr cm p3 ut p9 p2 p6 t5 y3 y0
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·exact False.elim (W.f3 _k2 23 y0 y6)
   ·exact False.elim (W.f3 _k2 24 y3 y6)
   ·exact False.elim (W.f3 _k2 25 y0 y6)
   ·exact W.g16 _k15 24 hw ie k8 her gr ut cm p3 p9 p2 p6 t5 y3 y6
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·exact False.elim (W.f3 _k2 26 y0 y6)
   ·exact False.elim (W.f3 _k2 27 y3 y6)
   ·exact False.elim (W.f3 _k2 28 y0 y6)
   ·exact W.g16 _k15 25 hw ie k8 her gr cm p3 ut p9 p2 p6 y9 y3 y6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k3:=h.pay.pole.1;have k8:=h.q.he.2;have p0:=h.q.hv.2;have p1:=h.q.hc;have p3:=h.q.hi;have p9:=h.cz;have r1:=h.b0;have r2:=h.so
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
   ·rcases eqn2 with ⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 27 hk p0 r2 y1 p1 r1 k8 av k3 un p9 y0 hX wax1 y3 lmu2 hg
     ·exact W.g17 _k20 3 r2 hk p0 p3 y1 p1 r1 k8 ut p9 y0 hX wax1 y3 lmu2 hg
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 28 hk p0 r2 y1 p1 r1 k8 av k3 un p9 hg y0 wax1 t0 xmu2 y3
     ·exact W.g17 _k20 4 r2 hk p0 p3 y1 p1 r1 k8 ut p9 hg y0 wax1 t0 xmu2 y3
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 29 hk p0 r2 y0 p1 r1 k8 av k3 un p9 hg y1 wax1 xmu2 lmu2 t0
     ·rcases nu with y5|y5
      ·exact W.g18 _k24 30 r2 hk p0 y4 p1 r1 k8 k3 un p9 hg y5 wax1 y3 wax0 av t0
      ·exact W.g17 _k20 5 r2 hk p0 p3 y4 p1 r1 k8 ut p9 hg wax1 y3 wax0 y5 t0
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k24 31 hk p0 r2 rv y1 p1 r1 k8 av k3 un p9 cm wax1 xmu2 lmu2 y4
     ·rcases nu with y5|y5
      ·exact W.g18 _k25 0 r2 hk p0 y5 p1 r1 k8 k3 un p9 y3 hg wax1 y0 wax0 av y4
      ·exact W.g17 _k20 6 r2 hk p0 p3 p1 r1 k8 ut p9 y3 hg wax1 y0 wax0 y5 y4
   ·rcases eqn2 with ⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 1 hk p0 r2 y1 p1 r1 k8 av k3 un p9 wax3 wax2 hg y3 y0 wax1
     ·exact W.g17 _k20 7 r2 hk p0 p3 y1 p1 r1 k8 ut p9 wax3 wax2 hg y3 y0 wax1
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 2 hk p0 r2 y1 p1 r1 k8 av k3 un p9 wax3 y0 hg t0 xmu2 wax1
     ·exact W.g17 _k20 8 r2 hk p0 p3 y1 p1 r1 k8 ut p9 wax3 y0 hg t0 xmu2 wax1
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 3 hk p0 r2 y0 p1 r1 k8 av k3 un p9 wax3 y1 hg xmu2 lmu2 t0
     ·rcases nu with y5|y5
      ·exact W.g18 _k25 4 r2 hk p0 y4 p1 r1 k8 k3 un p9 wax3 y5 hg wax1 wax0 av t0
      ·exact W.g17 _k20 9 r2 hk p0 p3 y4 p1 r1 k8 ut p9 wax3 hg wax1 wax0 y5 t0
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 5 hk p0 r2 rv y1 p1 r1 k8 av k3 un p9 wax3 cm xmu2 lmu2 y4
     ·rcases nu with y5|y5
      ·exact W.g18 _k25 6 r2 hk p0 y5 p1 r1 k8 k3 un p9 y3 wax3 hg y0 wax0 av y4
      ·exact W.g17 _k20 10 r2 hk p0 p3 p1 r1 k8 ut p9 y3 wax3 hg y0 wax0 y5 y4
   ·rcases eqn2 with ⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 7 hk p0 r2 wax2 p1 r1 k8 av k3 un p9 hg y1 wax1 y3 y0 wax3
     ·exact W.g17 _k20 11 r2 hk p0 p3 wax2 p1 r1 k8 ut p9 hg y1 wax1 y3 y0 wax3
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 8 hk p0 r2 wax2 p1 r1 k8 av k3 un p9 hg y1 wax1 t0 y0 wax3
     ·exact W.g17 _k20 12 r2 hk p0 p3 wax2 p1 r1 k8 ut p9 hg y1 wax1 t0 y0 wax3
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 9 hk p0 r2 y0 p1 r1 k8 av k3 un p9 hg y1 t0 xmu2 lmu2 wax3
     ·rcases nu with y5|y5
      ·exact W.g18 _k25 10 r2 hk p0 wax0 p1 r1 k8 k3 un p9 hg y5 t0 xmu lmu av wax3
      ·rcases splitGap53 h.q.hp (by decide) (31) with y8|y8
       ·exact W.g18 _k25 11 r2 hk k8 lmu2 wax0 p1 r1 y8 ut p9 hg y1 t0 xmu2 p0 y5 wax3
       ·exact W.g16 _k15 26 r2 hk p0 p3 wax2 t2 r1 ie ut p9 cm t0 wax1 y8 wax3
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 12 hk p0 r2 rv y1 p1 r1 k8 av k3 un p9 cm xmu2 wax3 lmu2 y4
     ·rcases nu with y5|y5
      ·exact W.g18 _k25 13 r2 hk p0 y5 p1 r1 k8 k3 un p9 y3 hg y0 wax3 wax0 av y4
      ·exact W.g17 _k20 13 r2 hk p0 p3 p1 r1 k8 ut p9 y3 hg y0 wax3 wax0 y5 y4
   ·rcases eqn2 with ⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 14 hk p0 r2 y1 p1 r1 k8 av k3 un p9 wax1 hg wax0 y3 y0 wax2
     ·exact W.g17 _k20 14 r2 hk p0 p3 y1 p1 r1 k8 ut p9 wax1 hg wax0 y3 y0 wax2
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 15 hk p0 r2 y1 p1 r1 k8 av k3 un p9 wax1 hg wax0 t0 y0 wax2
     ·exact W.g17 _k20 15 r2 hk p0 p3 y1 p1 r1 k8 ut p9 wax1 hg wax0 t0 y0 wax2
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 16 hk p0 r2 y1 p1 r1 k8 av k3 un p9 wax1 t0 wax0 hg y0 wax2
     ·exact W.g17 _k20 16 r2 hk p0 p3 y1 p1 r1 k8 ut p9 wax1 t0 wax0 hg y0 wax2
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 12 hk p0 r2 rv y1 p1 r1 k8 av k3 un p9 cm xmu2 wax2 lmu2 y4
     ·rcases nu with y5|y5
      ·exact W.g18 _k25 17 r2 hk p0 y5 p1 r1 k8 k3 un p9 rv cm xmu wax2 lmu av y4
      ·rcases nearDiv53 nuq2 with y8|⟨y8,t7⟩
       ·exact W.g17 _k20 17 r2 hk p0 p3 y1 t2 r1 k8 ut p9 wax1 cm wax0 wax2 y8 y4
       ·rcases h.vCases with t1|⟨t1,t8,m2,m3,m9,x6⟩
        ·exact W.g16 _k15 27 re t1 h.q.hK t2 r1 r2 rv ut p9 wax1 cm wax0 wax2 y4
        ·have vr:=hv t1
         rcases nearDiv53 nuq with t3|⟨t3,w1⟩
         ·exact W.g17 _k20 18 r2 p0 hk t2 r1 p3 k8 ut p9 wax1 cm wax0 wax2 t3 y5 y4
         ·rcases splitGap53 h.q.hp (by decide) (0) with t4|t4
          ·exact False.elim (W.f2 _k1 1 vr k8 t4)
          ·exact W.g16 _k15 28 t4 ie p3 t2 r1 r2 ut p9 wax1 cm wax0 wax2 hk k8 y4
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y0|y0
   ·rcases nu with y1|y1
    ·exact W.g19 _k27 6 hk p0 r2 rv y0 av r1 k8 cm k3 un p9 y xmu2 y2 lmu2 y1 t2
    ·exact W.g19 _k27 7 cm hk p0 y1 y0 r2 r1 p3 k8 k3 un p9 y rv lmu2 xmu2 y2 av t2
   ·rcases nu with y1|y1
    ·exact W.g19 _k27 8 cm hk p0 y0 y1 r2 r1 p3 k8 k3 un p9 rv y2 lmu y xmu av t2
    ·rcases nearDiv53 nuq2 with y5|⟨y5,w0⟩
     ·exact W.g18 _k25 18 r2 hk p0 p3 y0 k8 r1 cm ut p9 y y2 xmu2 y5 lmu2 y1 t2
     ·rcases h.bucket hg with y8|⟨y8,t7⟩|⟨y8,t7⟩|⟨y8,t7⟩
      ·exact False.elim (W.f1 _k0 0 y8 t2)
      ·exact W.g18 _k25 19 r2 y5 p0 p3 y2 hk r1 k8 ut p9 w0 t7 rv xmu2 y y1 t2
      ·rcases nearDiv53 nuq with t1|⟨t1,t8⟩
       ·exact W.g18 _k25 20 r2 y5 p0 p3 t7 y2 r1 k8 ut p9 w0 hk t1 xmu2 y y1 y8
       ·rcases h.vCases with t3|⟨t3,w1,w7,w9,x8,x9⟩
        ·exact W.g18 _k25 21 y5 re t3 t8 y2 r1 r2 rv ut p9 w0 t7 xmu2 y h.q.hK y8
        ·have vr:=hv t3
         rcases splitGap53 h.q.hp (by decide) (0) with t4|t4
         ·exact False.elim (W.f2 _k1 1 vr k8 t4)
         ·exact W.g18 _k25 22 y5 t4 ie p3 t8 y2 r1 r2 ut p9 w0 hk t7 xmu2 y k8 y8
      ·exact W.g18 _k25 23 r2 y5 p0 p3 t7 y2 r1 k8 ut p9 w0 hk rv xmu2 y y1 cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k3:=h.pay.pole.1;have k8:=h.q.he.2;have k9:=h.q.hv.1;have p0:=h.q.hv.2;have p2:=h.q.hL;have p3:=h.q.hi;have p5:=h.q.ha;have p6:=h.q.hX;have p9:=h.cz;have r1:=h.b0;have r2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with t2|⟨t2,m1⟩|⟨t2,m1⟩|⟨t2,m1⟩
  ·have extra:=mainY t2
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one t2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k9 1 hw high.eq r1 p0 k9 r2 p5 wax0 hg)
   ·exact False.elim (W.f8 _k9 2 k9 p5 p0 wax0 r1 hw r2 high.eq hg)
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨y0,y3,y4⟩
    ·rcases h.vCases with y1|⟨y1,t6,w3,w8,x5,u2⟩
     ·rcases step53 r (127) with y5|y5
      ·exact False.elim (W.f8 _k9 3 r2 k9 p0 r1 p5 hg y5 high.eq wax0)
      ·rcases splitGap53 h.q.hp (by decide) (63) with y8|y8
       ·exact False.elim (W.f2 _k1 3 y8 k8 y5)
       ·exact False.elim (W.f7 _k8 4 k9 r2 ie r1 y8 hw p0 wax0)
     ·exact False.elim (W.f5 _k6 2 w8 t6 hg high.eq hw wax0)
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨y0,y3⟩
    ·exact W.g17 _k20 19 k8 high.eq r2 p0 h.q.hc r1 av hg k3 un p9 p2 p6 wax1 y3 wax0
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨y0,y3,y4,t0⟩
    ·exact W.g17 _k20 20 r1 high.eq r2 p0 h.q.hc k8 t0 av k3 un p9 wax1 wax2 wax3 hg wax0
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨y0,y3,y4⟩
    ·exact W.g17 _k20 21 r2 av p0 high.eq h.q.hc r1 hg k8 k3 un p9 p2 wax1 wax2 y4 wax0
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨y0,y3,y4,_⟩
    ·rcases h.mains60 high with ⟨y1,t6⟩|⟨y1,t6,w3,w8⟩|⟨y1,t6,w3,w8⟩|⟨y1,t6,w3,w8,x5⟩|⟨y1,t6,w3,w8,x5⟩
     ·rcases h.vCases with y5|⟨y5,w0,m6,m7,m5,x0⟩
      ·exact W.g17 _k20 22 av p0 high.w2 lm t2 k8 cm high.eq y1 y5 p9 wax1 p6 wax2 y4 wax0
      ·exact False.elim (W.f1 _k0 1 y1 m5)
     ·rcases h.vCases with y5|⟨y5,w0,m6,m7,m5,x0⟩
      ·exact W.g17 _k20 23 p0 y5 k8 lm high.eq t2 cm p5 ut p9 wax1 p6 wax2 y4 wax0
      ·exact W.g17 _k20 24 y5 high.w2 p3 high.eq t2 cm k8 ut p9 wax1 p6 wax2 y4 w0 wax0
     ·rcases h.vCases with y5|⟨y5,w0,m6,m7,m5,x0⟩
      ·exact W.g17 _k20 25 cm p5 lm t2 k8 t6 y5 ut p9 wax1 p6 wax2 y4 high.eq wax0
      ·exact False.elim (W.f6 _k7 2 p3 w3 high.w2 k8 y5 w0)
     ·exact W.g17 _k20 26 p3 cm high.eq lm t6 t2 w3 ut p9 wax1 p6 wax2 y4 ie wax0
     ·exact W.g17 _k20 27 w3 p3 t6 high.eq t2 cm lm ut p9 wax1 p6 wax2 y4 ie wax0
   ·rcases se t2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4,_⟩|⟨y0,y3⟩
     ·exact False.elim (W.f3 _k3 21 y0 wax0)
     ·exact False.elim (W.f3 _k3 22 y0 wax0)
     ·exact False.elim (W.f3 _k2 28 y0 wax0)
     ·exact False.elim (W.f3 _k3 8 y0 wax0)
     ·exact False.elim (W.f3 _k3 13 y0 wax0)
     ·exact False.elim (W.f3 _k3 17 y0 wax0)
     ·exact False.elim (W.f3 _k3 20 y0 wax0)
     ·exact W.g16 _k15 29 p3 p0 k8 t2 high.w5 cm high.w2 ut p9 p2 p6 y7 y3 wax0
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨y0,y3⟩
     ·exact W.g16 _k15 30 ge8 k8 p0 p3 t2 high.w5 cm high.w2 ut p9 p2 p6 wax1 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact W.g17 _k20 28 av high.eq p0 m1 high.w2 r1 k8 r2 k3 un p9 p2 p6 y y2 t2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact W.g17 _k20 29 av m1 p0 high.w2 high.eq r1 k8 r2 k3 un p9 p2 p6 y y2 t2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact W.g17 _k20 30 av high.eq p0 high.w2 m1 r1 k8 r2 k3 un p9 p2 p6 y y2 t2
theorem JoinG73p128x353aux:MixRules62 .aux 128 ⟨618240,618240,-1851520,490580,435180,-925760,-127660,0,160995,0,0,153760,-394472,87924,24125,7748,6102⟩ 14654:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k3:=h.pay.pole.1;have k8:=h.q.he.2;have p1:=h.q.hc;have p2:=h.q.hL;have p3:=h.q.hi;have p6:=h.q.hX;have p9:=h.cz;have r1:=h.b0;have r2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y6,y9,t5,w6⟩|⟨y6,y9⟩|⟨y6,y9⟩|⟨y6,y9⟩|⟨y6,y9⟩
  ·rcases (Narrow73.zero0 mix y6 (by decide)) with ⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0,m4⟩
   ·exact W.g15 _k12 29 y6 erz ezr p1 k3 un p9 y9 t5 w6 t0
   ·exact W.g15 _k12 30 y6 erz ezr p1 k3 un y9 t5 w6 m4 t0
  ·rcases (Narrow73.zero1 mix y6 (by decide)) with ⟨y0,y3⟩|⟨y0,y3,y4⟩
   ·exact W.g15 _k12 31 k3 ezr p1 erz un p9 p2 p6 y9 y3 y6
   ·exact W.g15 _k13 0 y3 k3 ezr p1 erz un p2 p6 y9 y4 y6
  ·rcases (Narrow73.zero2 mix y6 (by decide)) with ⟨y0,y3⟩
   ·exact W.g15 _k13 1 k3 ezr p1 erz un p9 p2 p6 y9 y3 y6
  ·rcases (Narrow73.zero3 mix y6 (by decide)) with ⟨y0,y3⟩
   ·exact W.g15 _k13 2 k3 ezr p1 erz un p9 p2 p6 y9 y3 y6
  ·rcases (Narrow73.zero4 mix y6 (by decide)) with ⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with y1|y1
    ·exact False.elim (W.f6 _k7 0 kwz y1 h.q.hv.1 ez y6)
    ·rcases h.vCases with y5|⟨y5,w0,m6,m7,m5,x0⟩
     ·rcases h.uCases with y8|⟨y8,t7,x3,m8,x1⟩
      ·rcases h.zeros60 with ⟨t1,t8⟩|⟨t1,t8⟩|⟨t1,t8,m2,m3⟩|⟨t1,t8,m2,m3⟩|⟨t1,t8,m2,m3⟩|⟨t1,t8,m2,m3⟩|⟨t1,t8,m2,m3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with t3|t3
        ·exact False.elim (W.f2 _k1 0 t1 y8 t3)
        ·exact W.g15 _k13 3 t3 r2 y1 y5 p1 r1 p9 p2 y3 y9 y4 k8 y0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with t3|t3
        ·rcases step53 r (32) with t4|t4
         ·exact W.g15 _k13 4 t4 y1 y5 p1 h.q.hK ut p9 p2 y3 y9 y4 y6
         ·exact W.g17 _k20 31 y5 k8 t4 ay p1 t8 p3 ut p9 p2 y3 y9 y4 t3 y0
        ·rcases step53 k (0) with t4|t4
         ·rcases step53 r (32) with t9|t9
          ·exact W.g15 _k13 5 y1 t9 p1 kz y5 ut p9 p2 y3 y9 y4 y6
          ·rcases step53 e (0) with w4|w4
           ·exact W.g15 _k13 6 r2 w4 t9 y5 p1 r1 ut p9 p2 y3 y9 y4 y0
           ·exact False.elim (W.f7 _k8 0 t4 r2 h.q.hv.1 t9 w4 r1 ez y0)
         ·exact W.g15 _k13 7 y5 ez y1 p3 p1 t4 ut p9 p2 y3 y9 y4 y6
       ·exact W.g16 _k15 31 ez p3 r2 t8 p1 r1 m2 y5 ut p9 p2 y3 y9 y4 y6
       ·exact W.g16 _k16 0 r2 t8 p1 r1 m2 k8 ut p9 p2 y3 y9 y4 y5 y6
       ·exact W.g16 _k15 31 ez p3 r2 t8 p1 r1 m2 y5 ut p9 p2 y3 y9 y4 y6
       ·exact W.g16 _k16 1 k8 y5 r2 t8 p1 r1 m2 ut p9 p2 y3 y9 y4 y6
       ·exact W.g16 _k16 1 k8 y5 r2 t8 p1 r1 m2 ut p9 p2 y3 y9 y4 y6
      ·exact W.g15 _k13 8 k8 y1 t7 p1 x1 y5 p9 p2 y3 y9 y4 um y6
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
      rcases h.neg hz with y8|⟨y8,t7⟩
      ·exact W.g15 _k13 9 y8 ut p3 p1 r1 r2 y5 ez p9 p2 y3 y9 y4 y6
      ·rcases splitGap53 h.q.hp (by decide) (16) with t1|t1
       ·exact False.elim (W.f5 _k6 0 y5 ve t7 t1 y6)
       ·exact W.g15 _k13 10 ut t1 p3 p1 y8 y5 p9 p2 y3 y9 y4 y0
   ·exact W.g15 _k13 11 y3 ez kwz p1 p3 kz ut k8 p2 p6 y9 y4 y6
   ·exact W.g15 _k13 12 k8 ez kwz p1 p3 kz ut p9 p2 p6 y9 y3 y0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k3:=h.pay.pole.1;have k8:=h.q.he.2;have k9:=h.q.hv.1;have p0:=h.q.hv.2;have p1:=h.q.hc;have p2:=h.q.hL;have p3:=h.q.hi;have p6:=h.q.hX;have p9:=h.cz;have r1:=h.b0;have r2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y6,y9⟩|⟨y6,y9⟩|⟨y6,y9,t5⟩|⟨y6,y9,t5⟩|⟨y6,y9⟩
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·rcases hf with y1|y1
    ·exact W.g16 _k16 2 h.q.hK y1 k8 p3 r2 p1 r1 p0 ut p9 p2 p6 y9 y3 hg
    ·exact W.g17 _k21 0 y6 y1 k8 r2 p1 r1 p0 av k3 un p9 p2 p6 y9 y3 hg
   ·rcases hf with y1|y1
    ·exact W.g16 _k16 3 r2 y0 k8 p3 p0 p1 r1 y1 ut p9 p2 p6 y9 y4 hg
    ·exact W.g17 _k21 1 r2 y6 k8 p0 p1 r1 av y1 k3 un p9 p2 p6 y9 y4 hg
   ·exact False.elim (W.f3 _k2 18 y6 y0)
   ·exact False.elim (W.f3 _k2 19 y6 y0)
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·exact False.elim (W.f3 _k2 20 y6 y0)
   ·rcases hf with y1|y1
    ·exact W.g16 _k16 4 r2 y6 p0 p3 p1 r1 k8 y1 ut p9 p2 p6 y9 y4 hg
    ·rcases h.far1 hg more y6 with y5|y5
     ·rcases splitGap53 h.q.hp (by decide) (70) with y8|y8
      ·rcases h.vCases with t1|⟨t1,t8,m2,m3,m9,x6⟩
       ·rcases splitGap53 h.q.hp (by decide) (69) with t3|t3
        ·exact False.elim (W.f9 _k10 0 r2 y6 k8 h.q.ha p0 r1 t3 y1 k9 hg)
        ·rcases h.bucket hg with t4|⟨t4,x2⟩|⟨t4,x2⟩|⟨t4,x2⟩
         ·rcases h.uCases with t9|⟨t9,k0,u6,k1,k2⟩
          ·rcases step53 k (57) with w4|w4
           ·rcases step53 k (56) with m0|m0
            ·exact False.elim (W.f7 _k8 5 y6 m0 r2 k9 r1 ie p0 t3)
            ·rcases step53 i (0) with x7|x7
             ·exact False.elim (W.f8 _k9 7 hg y6 w4 x7 h.q.ha r2 r1 k9 y1)
             ·exact W.g16 _k16 5 cm y6 x7 ie t4 k8 ut p9 p2 y5 y9 y4 m0 t3
           ·exact W.g16 _k16 6 cm y6 p3 k8 ut t4 w4 t1 p9 p2 y5 y9 y4 t3
          ·exact False.elim (W.f9 _k10 3 hg y6 u6 k9 r2 r1 k8 y1 y8 p0)
         ·exact False.elim (W.f3 _k3 30 gr y8 k8 t4)
         ·exact False.elim (W.f3 _k3 31 gr k8 y8 t4)
         ·exact False.elim (W.f3 _k4 0 gr k8 y8 t4)
       ·exact False.elim (W.f6 _k7 7 m3 y6 k8 t8 y1 y8 hg)
      ·rcases h.bucket hg with t1|⟨t1,t8⟩|⟨t1,t8⟩|⟨t1,t8⟩
       ·rcases h.vCases with t3|⟨t3,w1,w7,w9,x8,x9⟩
        ·exact W.g16 _k16 7 cm y6 k8 ut t1 r1 r2 t3 p9 p2 y5 y9 y4 y8
        ·rcases step53 k (59) with t4|t4
         ·exact False.elim (W.f6 _k7 8 w9 y6 t4 t3 p3 ie y8)
         ·exact W.g16 _k16 8 p3 y6 p0 cm t1 k8 t4 ut p9 p2 y5 y9 y4 y8
       ·exact W.g17 _k21 2 av y6 t8 y1 k8 r1 r2 p0 k3 un p9 p2 y5 y9 y4 t1
       ·exact W.g17 _k21 3 t8 p0 r2 y1 y6 r1 k8 av k3 un p9 p2 y5 y9 y4 t1
       ·exact W.g17 _k21 4 y6 p0 r2 t8 y1 r1 k8 av k3 un p9 p2 y5 y9 y4 t1
     ·exact W.g17 _k21 5 av y6 cm k8 y1 r1 r2 p0 k3 un p9 p2 p6 y9 y4 y5
   ·exact False.elim (W.f3 _k2 8 y6 y0)
   ·exact False.elim (W.f3 _k2 12 y6 y0)
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·exact False.elim (W.f3 _k2 21 y0 y6)
   ·exact False.elim (W.f3 _k2 22 y3 y6)
   ·rcases hf with y1|y1
    ·exact W.g16 _k16 9 r2 y1 k8 p3 p1 r1 hg p0 ut p9 y3 p6 t5 y4 y6
    ·rcases step53 r (129) with y5|y5
     ·rcases h.vCases with y8|⟨y8,t7,x3,m8,x1,x4⟩
      ·rcases h.bucket hg with t1|⟨t1,t8⟩|⟨t1,t8⟩|⟨t1,t8⟩
       ·rcases step53 k (64) with t3|t3
        ·rcases h.uCases with t4|⟨t4,x2,u0,u3,u4⟩
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with t9|t9
          ·rcases step53 i (0) with w4|w4
           ·exact W.g16 _k16 10 her r1 ef w4 t1 cm y8 t3 ut p9 y3 p6 t5 y4 y6
           ·exact W.g16 _k16 11 k8 y8 hw her w4 t1 cm ut p9 y3 p6 t5 y4 y6
          ·rcases step53 i (0) with w4|w4
           ·exact False.elim (W.f9 _k10 4 t9 k9 y1 w4 t3 r1 hg r2 ya y6)
           ·exact W.g16 _k16 12 cm y8 her w4 t1 hw ut p9 y3 p6 t5 y4 k8 y6
         ·exact False.elim (W.f4 _k5 0 y1 u0 hw hg y5)
        ·exact W.g16 _k16 13 y8 her p3 t1 k8 cm t3 ut p9 y3 p6 t5 y4 y0
       ·exact False.elim (W.f2 _k1 4 t1 gr y5)
       ·exact False.elim (W.f2 _k1 5 gr y5 t1)
       ·exact False.elim (W.f2 _k1 6 gr y5 t1)
      ·exact False.elim (W.f5 _k6 1 y1 m8 t7 hg y5 y0)
     ·rcases h.bucket hg with y8|⟨y8,t7⟩|⟨y8,t7⟩|⟨y8,t7⟩
      ·rcases h.vCases with t1|⟨t1,t8,m2,m3,m9,x6⟩
       ·exact W.g16 _k16 14 cm k8 t1 y8 r1 ef y5 ut p9 y3 p6 t5 y4 y6
       ·rcases splitGap53 h.q.hp (by decide) (64) with t3|t3
        ·exact False.elim (W.f2 _k1 2 t3 k8 y5)
        ·rcases step53 k (66) with t4|t4
         ·exact False.elim (W.f6 _k7 9 ie p3 t4 m3 t3 t1 y6)
         ·exact W.g16 _k16 15 k8 cm ie t4 y8 t3 p3 ut p9 y3 p6 t5 y4 y0
      ·exact W.g17 _k21 6 y8 r2 av t7 p0 r1 k8 y1 k3 un p9 y3 p6 t5 y4 y0
      ·exact W.g17 _k21 7 y1 t7 p0 y0 r2 r1 av k8 k3 un p9 y3 p6 t5 y4 y8
      ·exact W.g17 _k21 8 av y0 k8 t7 y1 r1 r2 p0 k3 un p9 y3 p6 t5 y4 y8
   ·exact W.g16 _k16 16 hw ie k8 her gr cm p3 ut p9 p2 p6 t5 y3 y0
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·exact False.elim (W.f3 _k2 23 y0 y6)
   ·exact False.elim (W.f3 _k2 24 y3 y6)
   ·exact False.elim (W.f3 _k2 25 y0 y6)
   ·exact W.g16 _k16 17 hw ie k8 her gr ut cm p3 p9 p2 p6 t5 y3 y6
  ·rcases costs53 mix hp with ⟨y0,y3⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩
   ·exact False.elim (W.f3 _k2 26 y0 y6)
   ·exact False.elim (W.f3 _k2 27 y3 y6)
   ·exact False.elim (W.f3 _k2 28 y0 y6)
   ·exact W.g16 _k16 18 hw ie k8 her gr cm p3 ut p9 p2 p6 y9 y3 y6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k3:=h.pay.pole.1;have k8:=h.q.he.2;have k9:=h.q.hv.1;have p0:=h.q.hv.2;have p1:=h.q.hc;have p3:=h.q.hi;have p9:=h.cz;have r1:=h.b0;have r2:=h.so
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
   ·rcases eqn2 with ⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 24 hk p0 r2 y1 p1 r1 k8 av k3 un p9 y0 hX wax1 y3 lmu2 hg
     ·exact W.g17 _k21 9 r2 hk p0 p3 y1 p1 r1 k8 ut p9 y0 hX wax1 y3 lmu2 hg
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 25 hk p0 r2 y1 p1 r1 k8 av k3 un p9 hg y0 wax1 t0 xmu2 y3
     ·exact W.g17 _k21 10 r2 hk p0 p3 y1 p1 r1 k8 ut p9 hg y0 wax1 t0 xmu2 y3
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 26 hk p0 r2 y0 p1 r1 k8 av k3 un p9 hg y1 wax1 xmu2 lmu2 t0
     ·rcases nu with y5|y5
      ·exact W.g18 _k25 27 r2 hk p0 y4 p1 r1 k8 k3 un p9 hg y5 wax1 y3 wax0 av t0
      ·exact W.g17 _k21 11 r2 hk p0 p3 y4 p1 r1 k8 ut p9 hg wax1 y3 wax0 y5 t0
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 28 hk p0 r2 rv y1 p1 r1 k8 av k3 un p9 cm wax1 xmu2 lmu2 y4
     ·rcases nu with y5|y5
      ·exact W.g18 _k25 29 r2 hk p0 y5 p1 r1 k8 k3 un p9 y3 hg wax1 y0 wax0 av y4
      ·exact W.g17 _k21 12 r2 hk p0 p3 p1 r1 k8 ut p9 y3 hg wax1 y0 wax0 y5 y4
   ·rcases eqn2 with ⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 30 hk p0 r2 y1 p1 r1 k8 av k3 un p9 wax3 wax2 hg y3 y0 wax1
     ·exact W.g17 _k21 13 r2 hk p0 p3 y1 p1 r1 k8 ut p9 wax3 wax2 hg y3 y0 wax1
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k25 31 hk p0 r2 y1 p1 r1 k8 av k3 un p9 wax3 y0 hg t0 xmu2 wax1
     ·exact W.g17 _k21 14 r2 hk p0 p3 y1 p1 r1 k8 ut p9 wax3 y0 hg t0 xmu2 wax1
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k26 0 hk p0 r2 y0 p1 r1 k8 av k3 un p9 wax3 y1 hg xmu2 lmu2 t0
     ·rcases nu with y5|y5
      ·exact W.g18 _k26 1 r2 hk p0 y4 p1 r1 k8 k3 un p9 wax3 y5 hg wax1 wax0 av t0
      ·exact W.g17 _k21 15 r2 hk p0 p3 y4 p1 r1 k8 ut p9 wax3 hg wax1 wax0 y5 t0
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k26 2 hk p0 r2 rv y1 p1 r1 k8 av k3 un p9 wax3 cm xmu2 lmu2 y4
     ·rcases nu with y5|y5
      ·exact W.g18 _k26 3 r2 hk p0 y5 p1 r1 k8 k3 un p9 y3 wax3 hg y0 wax0 av y4
      ·exact W.g17 _k21 16 r2 hk p0 p3 p1 r1 k8 ut p9 y3 wax3 hg y0 wax0 y5 y4
   ·rcases eqn2 with ⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k26 4 hk p0 r2 wax2 p1 r1 k8 av k3 un p9 hg y1 wax1 y3 y0 wax3
     ·exact W.g17 _k21 17 r2 hk p0 p3 wax2 p1 r1 k8 ut p9 hg y1 wax1 y3 y0 wax3
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k26 5 hk p0 r2 wax2 p1 r1 k8 av k3 un p9 hg y1 wax1 t0 y0 wax3
     ·exact W.g17 _k21 18 r2 hk p0 p3 wax2 p1 r1 k8 ut p9 hg y1 wax1 t0 y0 wax3
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k26 6 hk p0 r2 y0 p1 r1 k8 av k3 un p9 hg y1 t0 xmu2 lmu2 wax3
     ·exact W.g17 _k21 19 r2 hk p0 p3 y0 p1 r1 k8 ut p9 hg y1 t0 xmu2 lmu2 wax3
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k26 7 hk p0 r2 rv y1 p1 r1 k8 av k3 un p9 cm xmu2 wax3 lmu2 y4
     ·rcases nu with y5|y5
      ·exact W.g18 _k26 8 r2 hk p0 y5 p1 r1 k8 k3 un p9 y3 hg y0 wax3 wax0 av y4
      ·exact W.g17 _k21 20 r2 hk p0 p3 p1 r1 k8 ut p9 y3 hg y0 wax3 wax0 y5 y4
   ·rcases eqn2 with ⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k26 9 hk p0 r2 y1 p1 r1 k8 av k3 un p9 wax1 hg wax0 y3 y0 wax2
     ·exact W.g17 _k21 21 r2 hk p0 p3 y1 p1 r1 k8 ut p9 wax1 hg wax0 y3 y0 wax2
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k26 10 hk p0 r2 y1 p1 r1 k8 av k3 un p9 wax1 hg wax0 t0 y0 wax2
     ·exact W.g17 _k21 22 r2 hk p0 p3 y1 p1 r1 k8 ut p9 wax1 hg wax0 t0 y0 wax2
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k26 11 hk p0 r2 y1 p1 r1 k8 av k3 un p9 wax1 t0 wax0 hg y0 wax2
     ·exact W.g17 _k21 23 r2 hk p0 p3 y1 p1 r1 k8 ut p9 wax1 t0 wax0 hg y0 wax2
    ·rcases nu2 with y1|y1
     ·exact W.g18 _k26 7 hk p0 r2 rv y1 p1 r1 k8 av k3 un p9 cm xmu2 wax2 lmu2 y4
     ·rcases nu with y5|y5
      ·exact W.g18 _k26 12 r2 hk p0 y5 p1 r1 k8 k3 un p9 rv cm xmu wax2 lmu av y4
      ·rcases nearDiv53 nuq2 with y8|⟨y8,t7⟩
       ·exact W.g17 _k21 24 r2 hk p0 p3 y1 t2 r1 k8 ut p9 wax1 cm wax0 wax2 y8 y4
       ·rcases h.vCases with t1|⟨t1,t8,m2,m3,m9,x6⟩
        ·rcases nearDiv53 nuq with t3|⟨t3,w1⟩
         ·exact W.g17 _k21 25 r2 p0 t1 hk t2 r1 k8 ut p9 wax1 cm wax0 wax2 t3 y5 y4
         ·rcases step53 k (0) with t4|t4
          ·rcases step53 i (0) with t9|t9
           ·exact W.g16 _k16 19 re k9 t9 hk t2 r1 r2 ut p9 wax1 cm wax0 wax2 t4 y4
           ·rcases step53 k (-1) with w4|w4
            ·exact False.elim (W.f7 _k8 6 hk re p0 ie r1 w4 r2 k9)
            ·exact W.g16 _k16 20 w4 re ie t2 hk ut p9 wax1 cm wax0 wax2 t9 k8 y4
          ·exact W.g16 _k16 21 hk re t1 t2 p3 ut p9 wax1 cm wax0 wax2 t4 k8 y4
        ·have vr:=hv t1
         rcases nearDiv53 nuq with t3|⟨t3,w1⟩
         ·exact W.g17 _k21 26 r2 p0 hk t2 r1 p3 k8 ut p9 wax1 cm wax0 wax2 t3 y5 y4
         ·rcases splitGap53 h.q.hp (by decide) (0) with t4|t4
          ·exact False.elim (W.f2 _k1 1 vr k8 t4)
          ·rcases step53 k (2) with t9|t9
           ·exact False.elim (W.f6 _k7 10 m3 t4 t9 p3 ie hk t1)
           ·exact W.g16 _k16 22 t4 k8 t2 hk t1 p3 p9 wax1 cm wax0 wax2 t9 ut y4
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y0|y0
   ·rcases nu with y1|y1
    ·exact W.g19 _k27 9 hk p0 r2 y0 av r1 k8 cm k3 un p9 y hX xmu2 y2 lmu2 y1 t2
    ·exact W.g19 _k27 10 cm hk p0 y1 y0 r2 r1 p3 k8 k3 un p9 y rv lmu2 xmu2 y2 av t2
   ·rcases nu with y1|y1
    ·exact W.g19 _k27 11 cm hk p0 y0 y1 r2 r1 p3 k8 k3 un p9 rv y2 lmu y xmu av t2
    ·rcases nearDiv53 nuq2 with y5|⟨y5,w0⟩
     ·exact W.g18 _k26 13 r2 hk p0 p3 y0 k8 r1 cm ut p9 y y2 xmu2 y5 lmu2 y1 t2
     ·rcases h.bucket hg with y8|⟨y8,t7⟩|⟨y8,t7⟩|⟨y8,t7⟩
      ·exact False.elim (W.f1 _k0 0 y8 t2)
      ·exact W.g18 _k26 14 r2 y5 p0 p3 y2 hk r1 k8 ut p9 w0 t7 rv xmu2 y y1 t2
      ·rcases nearDiv53 nuq with t1|⟨t1,t8⟩
       ·exact W.g18 _k26 15 r2 y5 p0 p3 t7 y2 r1 k8 ut p9 w0 hk t1 xmu2 y y1 y8
       ·rcases h.vCases with t3|⟨t3,w1,w7,w9,x8,x9⟩
        ·rcases step53 k (-1) with t4|t4
         ·exact False.elim (W.f7 _k8 2 p0 re k9 r1 r2 hk t4 ie)
         ·rcases step53 i (0) with t9|t9
          ·rcases step53 k (0) with w4|w4
           ·exact W.g18 _k26 16 y5 re k9 t9 t8 y2 r1 r2 w4 ut p9 w0 t7 xmu2 y hk y8
           ·exact W.g18 _k26 17 hk y5 re t3 t8 y2 p3 ut p9 w0 w4 t7 xmu2 y k8 y8
          ·exact W.g18 _k26 18 y5 re t4 t8 y2 k8 hk ut p9 w0 t9 t7 xmu2 y ie y8
        ·have vr:=hv t3
         rcases splitGap53 h.q.hp (by decide) (0) with t4|t4
         ·exact False.elim (W.f2 _k1 1 vr k8 t4)
         ·rcases step53 k (2) with t9|t9
          ·exact False.elim (W.f6 _k7 10 w9 t4 t9 p3 ie hk t3)
          ·exact W.g18 _k26 19 y5 t4 k8 t8 y2 hk t3 p3 p9 w0 t9 t7 xmu2 y ut y8
      ·exact W.g18 _k26 20 r2 y5 p0 p3 t7 y2 r1 k8 ut p9 w0 hk rv xmu2 y y1 cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k3:=h.pay.pole.1;have k8:=h.q.he.2;have k9:=h.q.hv.1;have p0:=h.q.hv.2;have p2:=h.q.hL;have p5:=h.q.ha;have p6:=h.q.hX;have p9:=h.cz;have r1:=h.b0;have r2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with t2|⟨t2,m1⟩|⟨t2,m1⟩|⟨t2,m1⟩
  ·have extra:=mainY t2
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one t2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k9 1 hw high.eq r1 p0 k9 r2 p5 wax0 hg)
   ·exact False.elim (W.f8 _k9 2 k9 p5 p0 wax0 r1 hw r2 high.eq hg)
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨y0,y3,y4⟩
    ·rcases h.vCases with y1|⟨y1,t6,w3,w8,x5,u2⟩
     ·rcases step53 r (127) with y5|y5
      ·exact False.elim (W.f8 _k9 3 r2 k9 p0 r1 p5 hg y5 high.eq wax0)
      ·rcases splitGap53 h.q.hp (by decide) (63) with y8|y8
       ·exact False.elim (W.f2 _k1 3 y8 k8 y5)
       ·exact False.elim (W.f7 _k8 4 k9 r2 ie r1 y8 hw p0 wax0)
     ·exact False.elim (W.f5 _k6 2 w8 t6 hg high.eq hw wax0)
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨y0,y3⟩
    ·exact W.g17 _k21 27 k8 high.eq r2 p0 h.q.hc r1 av hg k3 un p9 p2 p6 wax1 y3 wax0
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨y0,y3,y4,t0⟩
    ·exact W.g17 _k21 28 r1 high.eq r2 p0 h.q.hc k8 t0 av k3 un p9 wax1 wax2 wax3 hg wax0
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨y0,y3,y4⟩
    ·exact W.g17 _k21 29 r2 av p0 high.eq h.q.hc r1 hg k8 k3 un p9 p2 wax1 wax2 y4 wax0
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨y0,y3,y4,_⟩
    ·rcases h.mains60 high with ⟨y1,t6⟩|⟨y1,t6,w3,w8⟩|⟨y1,t6,w3,w8⟩|⟨y1,t6,w3,w8,x5⟩|⟨y1,t6,w3,w8,x5⟩
     ·rcases h.vCases with y5|⟨y5,w0,m6,m7,m5,x0⟩
      ·exact W.g17 _k21 30 av p0 high.w2 lm t2 k8 cm high.eq y1 y5 p9 wax1 p6 wax2 y4 wax0
      ·exact False.elim (W.f1 _k0 1 y1 m5)
     ·rcases h.vCases with y5|⟨y5,w0,m6,m7,m5,x0⟩
      ·exact W.g17 _k21 31 p0 y5 p5 lm high.eq t2 cm k8 ut p9 wax1 p6 wax2 y4 wax0
      ·exact W.g17 _k22 0 y5 high.w2 h.q.hi high.eq t2 cm k8 ut p9 wax1 p6 wax2 y4 w0 wax0
     ·rcases h.vCases with y5|⟨y5,w0,m6,m7,m5,x0⟩
      ·exact W.g17 _k22 1 cm p5 lm t2 k8 t6 y5 ut p9 wax1 p6 wax2 y4 high.eq wax0
      ·exact False.elim (W.f6 _k7 2 h.q.hi w3 high.w2 k8 y5 w0)
     ·exact W.g17 _k22 2 k8 cm high.eq lm t6 t2 w3 ut p9 wax1 p6 wax2 y4 ie wax0
     ·exact W.g17 _k22 3 w3 k8 t6 high.eq t2 cm lm ut p9 wax1 p6 wax2 y4 ie wax0
   ·rcases se t2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4⟩|⟨y0,y3⟩|⟨y0,y3,y4,t0⟩|⟨y0,y3,y4⟩|⟨y0,y3,y4,_⟩|⟨y0,y3⟩
     ·exact False.elim (W.f3 _k3 21 y0 wax0)
     ·exact False.elim (W.f3 _k3 22 y0 wax0)
     ·exact False.elim (W.f3 _k2 28 y0 wax0)
     ·exact False.elim (W.f3 _k3 8 y0 wax0)
     ·exact False.elim (W.f3 _k3 13 y0 wax0)
     ·exact False.elim (W.f3 _k3 17 y0 wax0)
     ·exact False.elim (W.f3 _k3 20 y0 wax0)
     ·exact W.g16 _k16 23 h.q.hi p0 k8 t2 high.w5 cm high.w2 ut p9 p2 p6 y7 y3 wax0
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨y0,y3⟩
     ·exact W.g16 _k16 24 ge8 k8 p0 h.q.hi t2 high.w5 cm high.w2 ut p9 p2 p6 wax1 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact W.g17 _k22 4 av high.eq p0 m1 high.w2 r1 k8 r2 k3 un p9 p2 p6 y y2 t2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact W.g17 _k22 5 av m1 p0 high.w2 high.eq r1 k8 r2 k3 un p9 p2 p6 y y2 t2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact W.g17 _k22 6 av high.eq p0 high.w2 m1 r1 k8 r2 k3 un p9 p2 p6 y y2 t2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

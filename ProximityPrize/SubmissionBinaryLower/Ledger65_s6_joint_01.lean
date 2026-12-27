import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
-- certificate form after dadon's public ticket f742c3a6
set_option linter.all false
set_option Elab.async false
section _FQCerts
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
noncomputable section
namespace _FC_Ledger65_s6_joint_01
open ProximityPrize.SubmissionBinaryLower.FQ.S hiding a s m u n v k L T G H E p
private noncomputable def a:=FQ.E.add
private noncomputable def s:=FQ.E.sub
private noncomputable def m:=FQ.E.mul
private noncomputable def u:=FQ.E.mulr
private noncomputable def n:=FQ.E.neg
private noncomputable def v:=FQ.E.v
private noncomputable def k:=FQ.E.k
private noncomputable def L:=FQ.R.le
private noncomputable def T:=FQ.R.lt
private noncomputable def G:=FQ.R.ge
private noncomputable def H:=FQ.R.gt
private noncomputable def E:=FQ.R.eq
private noncomputable def p:=FQ.C.mk
private noncomputable def I(x:Int):Int:=x
private noncomputable def N(x:Int):Int:=-x
private noncomputable def W(l:List Int):List Int:=l
def fx:=s v3 v4
def au:=m 4 (a fx v7)
def bP:=s v0 v1
def bD:=s v4 v5
def fy:=s v7 v5
def hO:=a (a (a (a (a (a (a (m 29009684881 bP) (m 9504843941 v1)) (m (-18409402256) v2)) (m 5148463509 v3)) (m 6732603666 bD)) (m (-9398949219) v6)) (m (-4356385431) fy)) (m 1386122637 v8)
def h2:=m 100004 bP
def hP:=a (a (a (a (a (a (a h2 (m 115766 v1)) (m (-108671) v2)) (m 38015 v3)) (m 51805 bD)) (m (-89810) v6)) (m (-33952) fy)) (m 10087 v8)
def hQ:=a h2 (m 100004 v1)
def hR:=a (a (a (a (a hQ (m (-93739) v2)) (m 31592 v3)) (m 45761 bD)) (m (-77343) v6)) (m (-25809) fy)
def hS:=a (a (a (a (a hQ (m (-194473) v2)) (m 54170 v3)) (m 70837 bD)) (m 25004 v6)) (m (-45830) fy)
def hT:=a (a (a (a (a (a h2 (m 154080 v1)) (m (-241506) v2)) (m 52362 v3)) (m 68400 bD)) (m 20758 v6)) (m (-47638) fy)
def b2:=m 2 (k 16)
def bw:=m 3 (k 16)
def fz:=m 4 (a fx v5)
def dP:=m 4 v2
def gg:=m 3 v0
def gh:=a (s dP gg) v1
def dQ:=m 2 v0
def gi:=s (a (m 3 v6) v2) dQ
def dm:=a z0 z1
def dR:=m 2 v4
def h3:=s (a (a (s dR v7) z1) v6) v15
def dS:=m 2 v5
def h4:=s (a (s v14 v15) (m 2 v9)) dS
def dT:=s v15 v16
def h5:=s (a dT (m 2 v9)) dS
def bE:=s v4 v6
def dU:=m 2 v3
def dn:=m 2 v2
def h6:=a (a (s dn v4) z1) v3
def fA:=m 4 (a bP v2)
def dV:=m 5 (k 16)
def dW:=m 4 (k 16)
def fB:=a (k 21) z1
def dX:=m 2 v10
def gj:=m (-3) (k 16)
def fC:=m 2 (k 5)
def dY:=m 4 v10
def fD:=n (k 16)
def h7:=m 2 (a (k 5) z1)
def dZ:=m 2 dm
def h8:=m (-12) (k 16)
def fE:=s v2 v3
def hU:=m 4 (s (s (a v15 dX) v7) v4)
def h9:=m 4 (a fx v6)
def ha:=m 4 (a bP v3)
def hb:=a (k 10) z1
def gk:=a v4 v0
def gl:=m 4 v11
def gm:=s v6 v7
def hc:=m 7 (k 16)
def gn:=m 2 v6
def hd:=m 2 (k 6)
def hV:=m 50000006000 v9
def hW:=m 2 (a (k 7) z1)
def hX:=m 198017520 v13
def he:=s dU v7
def hf:=a v0 v2
def hg:=a dU v4
def hh:=a v0 v1
def hi:=s v1 v2
def b:=L z0 v11
def d:=L dS v9
def f:=L z0 v1
def g:=L z0 v5
def h:=L z0 v8
def i:=L z0 v0
def j:=L fD v12
def l:=L (m (-2) (k 16)) v13
def o:=L gh he
def q:=L z0 dT
def r:=E v7 (s (a dX v15) v4)
def t:=L hf v6
def w:=E v10 (k 16)
def x:=L v6 z1
def y:=L z0 v2
def B:=L v2 z0
def C:=L z0 v6
def D:=L z0 v9
def F:=L (k 16) v10
def M:=L (s v10 (k 16)) v8
def O:=L z0 v12
def S:=L gj v14
def U:=L v1 v0
def V:=T (a (a (a (a (a (a (a (a (a hR (m 1357 h5)) (m 3219 v8)) (m 4 v6)) (m 87316 v9)) (m (-17404) v10)) gl) (m 1335 v12)) (m 1795 v13)) (m 743 v14)) z0
def a0:=T (a (a (a (a (a (a (a (a (a hS (m 4 h5)) (m 14587 v8)) (m 4 v6)) (m 137496 v9)) (m (-29163) v10)) (m 3 v11)) (m 1045 v12)) (m 2085 v13)) (m 2081 v14)) z0
def a1:=T (a (a (a (a (a (a (a hO (m 11775164454 v6)) hV) (m (-2772239274) v10)) (m 100 v11)) (m 99008760 v12)) hX) (m 198017520 v14)) z0
def a2:=T (a (a (a (a (a (a (a (a (a hT (m 4 h5)) (m 15805 v8)) (m 4 v6)) (m 131129 v9)) (m (-24761) v10)) gl) (m 4 v12)) (m 3128 v13)) (m 1707 v14)) z0
def a3:=L z0 v15
def a5:=L z0 v13
def a6:=L (a v2 v5) z1
def a7:=T (a (a (a (a (a (a (a hP (m 79630 v6)) (m 98733 v9)) (m (-19538) v10)) gl) (m 880 v12)) (m 2250 v13)) (m 1030 v14)) z0
def a8:=L v7 (s (a dR v0) dP)
def a9:=L (m (-8) (k 16)) v14
def ab:=L hf z1
def ac:=G (m 2 (s (m 3 v4) dX)) (a (m 3 (s v15 v0)) v6)
def ad:=L hc au
def ae:=L fD v13
def af:=L h8 v14
def ag:=E v3 (s v4 v7)
def ah:=L v10 v4
def aj:=L v15 (a z1 dT)
def al:=L z0 v10
def am:=E v2 z1
def an:=L v5 z0
def ao:=L (a (k 16) v6) v4
def ap:=L h7 bE
def aq:=L z0 v4
def ar:=E v15 z1
def av:=L b2 v12
def ax:=L (a v6 v1) (a (a (s (s (a he gg) dP) v1) v15) v0)
def ay:=E au dV
def az:=L (m 0 (k 16)) v14
def aA:=L (m 3 v7) (s (a dR gg) dP)
def aD:=L fD v11
def aE:=L (m (-2) (k 16)) v12
def aF:=L (m 9 (k 16)) v14
def aG:=L (a v2 (m 3 v5)) v15
def aH:=E v10 bw
def aI:=L dX (m 3 v8)
def aM:=L (a v6 dn) (a (s v4 v7) v0)
def aW:=L (m 5 v7) (a (a (s (a dY (m 4 v4)) gn) (m 5 v0)) (k 2))
def b0:=L (m 8 (k 16)) au
def b3:=E au dW
def b4:=L z0 (s v14 v15)
def bh:=E au (k 16)
def bi:=L v7 v4
def bj:=L b2 v10
def bk:=E au bw
def bl:=L (m (-6) (k 16)) v14
def bm:=L (m 2 (a (k 6) z1)) bE
def bn:=L (a (k 12) z1) v4
def bo:=L hU v17
def bp:=L (s dY (m 2 gk)) v17
def bt:=L (k 16) v13
def bx:=E v10 b2
def bz:=E v8 v10
def bF:=L v6 v4
def bG:=E au b2
def bH:=L (s (m 3 au) (m 15 (k 16))) v14
def bI:=L (m (-5) (k 16)) v14
def bJ:=L b2 v14
def bK:=L bE hd
def bQ:=L dn v4
def bR:=L bE fC
def bY:=L (a (a v6 dn) dS) v4
def bZ:=L bw au
def d0:=L (a h8 (m 3 au)) v14
def d1:=L hU v16
def d2:=L (s dY (m 2 gk)) v15
def d3:=L dW v12
def d4:=L bw v13
def d5:=L dm v0
def d6:=L hb v4
def d7:=L (k 2) v9
def d8:=E au hc
def d9:=L v17 bw
def dp:=L (n v0) v3
def dq:=L b2 au
def dr:=L (k 16) v7
def ds:=L (a (k 17) z1) v3
def dt:=L z0 (s (a (s dR v7) v6) v15)
def du:=E au (m 16 (k 16))
def f0:=L v5 z1
def f1:=L gh (s dU v6)
def f2:=E v6 (s (a (m 2 v7) v8) v4)
def f3:=E v4 (s (a dS v6) v2)
def f4:=L au (m 15 (k 16))
def f5:=L (m 17 (k 16)) au
def f6:=L v17 (k 16)
def f7:=L v17 b2
def f8:=L (s v17 b2) v13
def f9:=L (a gj (m 3 v17)) v14
def fF:=T (a (a (a (a (a hP (m 98733 v9)) dY) (m 880 v11)) (m 2250 v12)) (m 1030 v13)) z0
def fG:=E (a fx v7) z0
def fH:=L (m (-4) (k 16)) v13
def fI:=L (m (-8) (k 16)) v13
def fJ:=L h8 v13
def fK:=L z0 (a (a v3 v7) v0)
def fL:=L (m 3 au) v13
def fM:=L dV au
def fN:=L (m (-4) (k 16)) v14
def fO:=L gh (s dU v5)
def fP:=L (m (-9) (k 16)) v14
def fQ:=L (a (k 8) z1) v3
def fR:=L v0 z0
def fS:=L v7 (k 21)
def fT:=L hh z1
def fU:=L gi h3
def fV:=L hh v3
def fW:=L dW v8
def fX:=T (a (a (a (a (a (a (a hR (m 1357 h4)) (m 3219 v8)) (m 87316 v9)) dY) (m 1335 v11)) (m 1795 v12)) (m 743 v13)) z0
def fY:=L (s v17 (k 16)) v12
def fZ:=L h3 z0
def g0:=T (a (a (a (a (a hO hV) (m 100 v10)) (m 99008760 v11)) (m 198017520 v12)) hX) z0
def g1:=E v5 z1
def g2:=T (a (a (a (a (a (a (a hS (m 4 h4)) (m 14587 v8)) (m 137496 v9)) (m 3 v10)) (m 1045 v11)) (m 2085 v12)) (m 2081 v13)) z0
def g3:=T (a (a (a (a (a (a (a hT (m 4 h4)) (m 15805 v8)) (m 131129 v9)) dY) gl) (m 3128 v12)) (m 1707 v13)) z0
def go:=L v6 (s (a (s (s (a he (m 4 v0)) dP) v1) v4) v7)
def gp:=L z0 v7
def gq:=L (k 16) v6
def gr:=E v5 (s (a gn v7) v4)
def gs:=L v3 (k 8)
def gu:=L (k 16) v3
def gv:=L (a (k 14) z1) v4
def gw:=L bD fC
def gx:=L v7 (k 19)
def gy:=E h9 dV
def gz:=G (m 2 (s (m 3 v2) dS)) (a (m 3 (s v6 v0)) v3)
def gA:=L (k 2) v0
def gB:=L v2 z1
def gC:=L v3 z1
def gD:=L (s dX v0) v4
def gE:=L (a dX v15) (a v7 v4)
def gF:=L (k 16) v4
def gG:=E v1 z1
def gH:=L h3 gi
def gI:=L gi z1
def hj:=L (a (a v6 v0) v2) z1
def hk:=L (a v6 v5) gk
def hl:=E h9 dW
def hm:=L v4 (k 12)
def hn:=L v3 (k 10)
def ho:=L hb v3
def hp:=L hc (m 4 (a fE v5))
def hq:=L v1 z1
def hr:=L (m 11 (k 16)) au
def hs:=L au fD
def ht:=L au z0
def hu:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def hv:=L (a v4 z1) v7
def hw:=L bE (m 2 (k 7))
def hx:=L hW bE
def hy:=E v3 (s (a dR v5) v1)
def hz:=L (k 4) (s dQ v3)
def hA:=L v4 (s (a dn v0) (m 4 v1))
def hY:=L (m 2 (a z1 z1)) bE
def hZ:=L v16 (k 16)
def i0:=L v15 (k 16)
def i1:=L v16 b2
def i2:=L v15 b2
def i3:=L v16 bw
def i4:=L v15 bw
def i5:=L (s v16 (k 16)) v12
def i6:=L (s v16 b2) v13
def i7:=L (a gj (m 3 v16)) v14
def i8:=L (s v15 (k 16)) v12
def i9:=L (s v15 b2) v13
def ia:=L (a gj (m 3 v15)) v14
def ib:=L (a v4 z1) v5
def ic:=L bD hd
def ie:=E v2 (s hg v1)
def ig:=L hf v5
def ih:=L h7 bD
def ii:=L (a v5 v1) (a (a (s (s (a (s dU v6) gg) dP) v1) v8) v0)
def ij:=L (k 16) v5
def ik:=L v3 (k 17)
def il:=G (m 2 (s (m 3 v3) gn)) (a (m 3 (s v7 v0)) v4)
def im:=E v5 (s (a gn v7) v3)
def io:=E v6 (k 16)
def ip:=L v2 (k 17)
def iq:=L hh v4
def ir:=L gh (s dU v4)
def it:=L v3 z0
def iu:=L bP (m 2 z0)
def iv:=E ha dV
def iw:=L hi fC
def ix:=L au (m 9 (k 16))
def iy:=E au (m 10 (k 16))
def iz:=G (m 2 (s (m 3 v2) dR)) (a (m 3 (s v5 v0)) v3)
def iA:=L (m 2 (a (k 15) z1)) bE
def iB:=L dZ dT
def iC:=L dT v15
def iD:=E v5 (k 16)
def iE:=E v6 z1
def iF:=L (a (k 22) z1) v4
def iG:=L fE fC
def iH:=L (k 2) gi
def iI:=L dn (a v3 v0)
def iJ:=L (a (k 15) z1) v4
def iK:=L dm v6
def iL:=E v4 z1
def iM:=L (k 4) (s dQ v2)
def ja:=L (a gk v1) z1
def jb:=L z0 (a (a v2 v5) v0)
def jc:=L (m 4 (a fE v5)) fD
def jd:=L fx (m 2 z1)
def je:=E fz (m 0 (k 16))
def jf:=E fz (m 1 (k 16))
def jg:=E h9 bw
def jh:=E fA bw
def ji:=L (a (k 8) z1) v0
def jj:=L v1 (k 14)
def jk:=L (a (k 19) z1) v6
def jl:=E fz dV
def jm:=L v4 (k 10)
def jn:=L fB v6
def jo:=L z0 (s (a (s dn v4) v3) v6)
def jp:=L v2 (k 10)
def jq:=L v4 z1
def jr:=L v1 z0
def js:=L (k 2) (s (a (m 3 v4) v1) dQ)
def jt:=L v6 (a z1 gm)
def ju:=L (s h6 v6) z0
def jv:=L gm (m 2 z0)
def jw:=L (s v8 v9) v8
def jx:=E v5 (s (a (m 2 v7) v8) v3)
def jy:=L (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 35 v4)) (k 25)) (m 21 v0)) v6
def jz:=L dZ (s v8 v9)
def jA:=L v6 (k 231)
def jB:=L v5 (k 22)
def jC:=L (a (k 22) z1) v7
def jD:=L bD v4
def jE:=E v2 (s hg v0)
def jF:=L (s (a (a (s dQ v2) z1) v1) v4) z0
def jG:=L dZ bD
def jH:=L v2 (k 22)
def jI:=L v7 z0
def jJ:=L dm v4
def jK:=L dm v7
def jL:=L dm v3
def jM:=L dZ bE
def jN:=L (a (k 19) z1) v7
def jO:=L fB v4
def jP:=L v3 (k 9)
def jQ:=L fB v3
def jR:=L (a (k 9) z1) v0
def jS:=L fB v7
def jT:=L v4 (k 21)
def jU:=L fB v0
def jV:=L bP (m 2 (k 10))
def jW:=L (m 2 hb) bE
def jX:=E v4 bw
def jY:=L fE (m 2 (k 15))
def jZ:=L dT (m 2 z0)
def l0:=L v3 (k 32)
def l1:=L (a (k 32) z1) v3
def l2:=L b2 fA
def l3:=L fA (k 16)
def l4:=L v4 (k 14)
def l5:=E ha bw
def l6:=L hi (m 2 (k 7))
def l7:=L (a v2 z1) v4
def l8:=L hW fE
def l9:=L v15 z1
def la:=L v0 (a z1 bP)
def lb:=L (k 2) v8
def lc:=E v0 z1
def ld:=L v2 (k 12)
def lf:=L gm v6
def lg:=L dZ gm
def lh:=L v0 (k 12)
def li:=L dm v1
def lj:=L h7 bP
def lk:=E fz b2
def ll:=L v4 (k 15)
def lm:=E fz dW
def ln:=E ha dW
def lo:=L hi hd
def lp:=L (s v5 v6) v5
def lq:=L dZ (s v5 v6)
def lr:=L v2 (k 11)
def ls:=L v4 z0
def lu:=L (a (k 11) z1) v0
def lv:=L bP fC
def lw:=E fA b2
def lx:=L hg (a v2 v1)
def ly:=L v1 (k 17)
def lz:=L (a (k 17) z1) v4
def lA:=E fA dV
def lB:=L v1 (k 12)
def lC:=L (s h6 v5) (s (a (m 3 v3) v1) dQ)
def lD:=L (s h6 v5) z0
def K:=I 792070080
def a4:=I 396035040
def aa:=I 200000
def ai:=I 400
def ak:=I 5544490548
def aw:=I 31610
def aB:=I 3414
def aC:=I 6256
def aJ:=I 29174
def aK:=I 117257
def aL:=I 200000024000
def aN:=I 743
def aO:=I 1335
def aP:=I 1357
def aQ:=I 1795
def aR:=I 2090
def aS:=I 4162
def aT:=I 4170
def aU:=I 100004
def aV:=I 262274
def aX:=I 40348
def aY:=I 90030
def aZ:=I 78019363760
def b1:=I 5148463509
def b5:=I 3520
def b6:=I 4120
def b7:=I 6270
def b8:=I 9000
def b9:=I 12486
def ba:=I 12510
def bb:=I 108152
def bc:=I 200008
def bd:=I 195247587530
def be:=I 57401
def bf:=I 114802
def bg:=I 825024
def bq:=I 3219
def br:=I 275008
def bs:=I 394932
def bu:=I 162510
def bv:=I 198017520
def bA:=I 63048
def bB:=I 87522
def bC:=I 175021
def bL:=N 117257
def bM:=I 483008
def bN:=I 499986
def bO:=I 2376210240
def bS:=I 6785
def bT:=I 81143
def bU:=I 157394
def bV:=I 718452
def bW:=I 1188105120
def bX:=I 4752436470
def da:=I 3715
def db:=I 6675
def dc:=I 7898
def dd:=I 8975
def de:=I 12483
def df:=I 41524
def dg:=I 158050
def dh:=I 388946
def di:=I 450150
def dj:=I 9504860940
def dk:=I 100000012000
def dl:=I 390495175060
def dv:=I 10087
def dw:=I 10242
def dx:=I 10770
def dy:=I 17070
def dz:=I 18768
def dA:=I 19314
def dB:=I 22666
def dC:=I 27887
def dD:=I 38015
def dE:=I 77339
def dF:=I 78543
def dG:=I 93739
def dH:=I 98733
def dI:=I 134754
def dJ:=I 287868
def dK:=I 400016
def dL:=I 483012
def dM:=I 540180
def dN:=I 786822
def dO:=I 12673131920
def fa:=I 19996
def fb:=I 21457
def fc:=I 31280
def fd:=I 41540
def fe:=I 50030
def ff:=I 66664
def fg:=I 81255
def fh:=I 94830
def fi:=I 103226
def fj:=I 179613
def fk:=I 199992
def fl:=I 249993
def fm:=I 270090
def fo:=I 300058
def fp:=I 539016
def fq:=I 541700
def fr:=I 1499958
def fs:=I 1188102451
def ft:=I 2772245274
def fu:=I 9504872940
def fv:=I 19009681884
def fw:=I 38019395760
def g4:=N 27085
def g5:=N 26181
def g6:=N 16095
def g7:=I 441524
def g8:=I 474950
def g9:=I 786970
def ga:=I 3326700729
def gb:=I 5202677456
def gc:=I 19009697880
def gd:=I 30098638976
def gJ:=N 163589
def gK:=I 1047590
def gL:=I 1249965
def gM:=I 1311370
def gN:=I 3388336
def gO:=I 3168290980
def gP:=I 3801909980
def gQ:=I 4752430470
def gR:=I 5544501215
def gS:=I 8104125460
def gT:=I 9504840940
def gU:=I 16633471644
def gV:=I 17108732892
def gW:=I 22178004860
def gX:=I 22945081344
def gY:=I 64712540848
def gZ:=I 65346231840
def h0:=I 406103207428
def h1:=I 600000072000
def hB:=N 5148463509
def hC:=I 6336565960
def hD:=I 6720094204
def hE:=I 7603879152
def hF:=I 11088957096
def hG:=I 32673115920
def hH:=I 41504473704
def hI:=I 49108352856
def hJ:=I 54627843148
def hK:=I 73637589028
def hL:=I 73637609024
def hM:=I 585742762590
def hN:=I 1171485525180
def gf:=W [1,1,1]
def iN:=W [14,6,1,2,2,2,5,-1,1]
def iO:=W [14,6,6,2,2,12,-6,1,10]
def iP:=W [4,b5,b8,7112,dK,bA,16,1153136,bs,434684,aX,37804,33608,dJ,dD,b6]
def iQ:=W [4,a4,K,51484643096,aZ,ai,450667516752,aL,60172341692,ak,13465267332,5544466548,3960406392,fw,b1,K]
def iR:=W [1,dv,10180,1090,13805,39751,23989,4,fj,dH,64146,9963,20921,880,2250,1030,20921]
def iS:=W [1,bq,aO,aQ,42603,21063,10,4,19942,bU,aY,aP,be,-7898,aN]
def iT:=W [2,ft,15998,hG,hC,200,201967681734,dk,hD,16633526312,gQ,2376204902,gR,bv,a4,a4,gR]
def iU:=W [2,8,aC,265144,bb,8,900884,aV,417876,8,aw,65136,17912,23612,aa,26181,aB]
def iV:=W [10,100870,101800,29318,207586,251052,481194,323574,40,1796130,987330,306724,266998,62763,8800,22500,10300,62763]
def iW:=W [1,aO,aQ,71572,aU,4,251133,aY,dG,aP,bq,14185,5767,be,dc,aN]
def iX:=W [4,ak,dj,gS,gP,gY,gV,ai,h0,aL,gb,15524648736,13623611748,ga,a4,K,K,ga]
def iY:=W [2,aR,aT,270886,6,818054,br,318068,8,aJ,70878,29152,20862,aa,27085,aS]
def iZ:=W [2,aJ,aR,aT,250008,8,11054,50014,6,bN,br,8,aa,g4,aS]
def j0:=W [2,aw,8,aC,283022,8,18,bb,8,566020,aV,8,41506,aa,g5,aB]
def j1:=W [20,64380,1546780,383032,281284,469028,fp,fp,80,3147880,1800600,27140,589976,446192,aK,26700,35900,14860,aK]
def j2:=W [20,291740,199844,410656,700084,fq,fq,60,4999860,2750080,80,816908,700004,358328,bC,20900,41700,41620,bC]
def j3:=W [6,bB,199970,bu,bu,18,1516778,bg,16820,24,525106,350018,37490,bC,b7,ba,b9,bC]
def j4:=W [10,dg,116912,140,802570,261810,40,gN,gM,324432,40,401534,324532,179714,bT,40,fc,dy,bT]
def j5:=W [3,47415,99988,240771,dF,12,886756,393411,162244,12,250289,162274,fb,bT,12,9384,5121,bT]
def j6:=W [10,12,-6,1,-6,2,10]
def j7:=W [10,14,6,6,2,2,12,-6,1,10]
def j8:=W [4,aX,b5,b8,112148,141052,40,bA,16,71372,bV,bs,dJ,-38015,b6]
def j9:=W [4,ak,a4,K,423598884,2401202492,fa,fu,aZ,ai,dl,aL,fw,hB,K]
private abbrev _L:=List FQ.C
@[reducible] def c0:_L:=[p [y,ab,gp,f,fO,gq,ib,gr,je] iN,p [y,ab,gp,f,fO,gq,ib,gr,jf] iN,p [y,ab,gp,f,fO,gq,gr,jl,jm] iO,p [jq,il,im,io,hp,jr,js,ip] [14,4,12,8,3,6,6,12],p [f,jt,fV,gz,f3,ju,jv] [3,1,3,1,2,2,1],p [gC,f,fT,lf,gz,f3,lg,iF,iG] [3,3,3,1,1,2,1,2,4],p [y,ab,gp,f,fO,gq,gr,lk,ll] iO,p [f,iq,il,im,io,hp,ip,ls] [12,12,4,12,8,3,12,8]]
@[reducible] def c1:_L:=[p [a0,h,i,b,D,q,t,r,w,b3,O,ae,S,am,ar,an,bm] [2,aJ,700038,6,br,8,500030,aa,458326,g4,aR,aT,aS,-111084,aa,fe,450014],p [a0,h,j,b,g,d,q,w,ay,a5,az,d6,bR,B,fS,d5] [2,aJ,aR,6,bN,br,8,58326,g4,aT,aS,300030,50016,dh,aa,bc],p [a0,h,j,y,f,o,b,g,d,aj,t,r,w,ay,a5,az,ap,hn] [8,116696,8360,1844940,600108,600108,24,1999944,1100032,32,1000292,32,233368,-58375,16680,16648,800228,1000356],p [a0,h,j,C,i,b,g,d,q,w,ay,a5,az,ap,ho,B] [2,aJ,aR,100030,bc,6,bN,br,8,58326,22915,aT,aS,50014,aa,dh],p [a0,h,j,i,b,D,q,t,r,w,ay,a5,az,ap,am,ar,an] [2,aJ,aR,700038,6,br,8,500030,aa,458326,g4,aT,aS,450014,-111084,aa,fe],p [a0,h,j,l,C,b,aG,q,t,ac,r,a8,w,ad,a9,B,d7] [6,bB,b7,ba,fo,18,fe,24,50006,200016,550018,49982,g8,fg,b9,866874,bg],p [a0,j,l,a3,b,D,d,q,M,r,w,ad,a9,B,fU,bR,d6] [2,aR,aT,8,6,fl,25015,8,aJ,99996,229144,27085,aS,288942,aU,250024,400026],p [a0,h,j,l,C,i,b,D,d,aj,r,w,ad,a9,B,dt,ap] [2,aJ,aR,aT,100046,bc,6,fl,25015,8,aU,258334,27085,aS,dh,99996,150026],p [a0,h,j,l,x,i,b,D,d,q,F,r,d8,a9,B,gH,ds] [2,aJ,aR,aT,50012,300036,6,fl,25015,8,41702,-50014,47922,aS,438960,50014,300028],p [a0,h,j,l,b,D,d,aj,r,aW,w,ad,a9,B,gI,bn,bK] [10,145870,10450,20850,30,gL,125075,40,40,fk,1091678,135425,20810,1944690,40,1100326,650184],p [a0,h,j,l,C,i,b,D,d,aj,r,aW,w,ad,a9,B,bm] [10,145870,10450,20850,1100206,80,30,gL,125075,40,40,fk,1091678,135425,20810,1944730,450142],p [a0,h,j,l,b,D,d,aj,r,aW,w,ad,a9,B,gI,iK,ap] [10,145870,10450,20850,30,gL,125075,40,40,fk,1091678,135425,20810,1944690,40,1100326,450142],p [a0,h,j,l,C,i,b,D,d,aj,F,r,d8,a9,B,fZ,ds] [2,aJ,aR,aT,100046,bc,6,fl,25015,8,41718,-50022,47928,aS,dh,fe,300052],p [a0,h,j,l,i,b,D,q,t,r,a8,w,ad,a9,am,ar,an] [6,bB,b7,ba,fo,18,bg,24,150048,149986,450014,g8,fg,b9,-783266,149986,150090],p [a0,h,j,l,C,b,aG,q,t,ac,r,a8,w,af,b0,B,d7] [6,bB,b7,ba,fo,18,fe,24,50006,200016,550018,49982,g8,b9,fg,866874,bg],p [a0,h,j,l,y,a3,b,D,d,q,ac,r,a8,w,af,b0,bR] [4,58348,4180,8340,222208,16,12,bN,fe,16,49997,149975,250025,216614,8324,54170,150029],p [a0,h,j,l,C,i,b,D,d,aj,r,w,af,b0,B,dt,ap] [2,aJ,aR,aT,100046,bc,6,fl,25015,8,aU,258334,aS,27085,dh,99996,150026],p [a0,h,j,l,i,a3,b,D,d,q,ac,r,w,af,b0,B,iH] [18,262566,18810,37530,525119,225063,54,2249937,225135,72,675021,1800000,1424850,37458,243765,3875569,375055],p [a0,h,j,l,C,b,D,d,aj,t,ac,r,w,af,b0,B,fZ] [6,bB,b7,ba,fo,18,749979,75045,24,300132,300052,750090,g8,b9,fg,866706,150090],p [a0,h,j,l,i,b,D,q,t,r,a8,w,af,b0,am,ar,an] [6,bB,b7,ba,fo,18,bg,24,150048,149986,450014,g8,b9,fg,-783266,149986,150090],p [a0,j,l,C,y,a3,f,o,b,g,d,q,t,ac,a8,bx,bz,S] [6,b7,ba,83378,33099,100041,bu,bu,18,fr,bg,24,100017,33347,112470,-45932,-87522,b9],p [a0,j,l,x,y,a3,f,o,b,g,d,q,t,r,aH,aI,S,f4] [15,15675,31275,149883,307992,525063,675021,675021,45,3749895,2062560,60,525003,-525063,-758551,72935,31215,134373],p [a0,C,y,a3,f,o,b,g,d,q,t,ac,a8,aH,aI,S,O,ae] [6,83378,33099,100041,bu,bu,18,fr,bg,24,100017,33347,112470,-16758,aJ,b9,b7,ba],p [a0,j,l,i,b,g,d,aj,t,ac,r,a8,aW,aH,aI,S,f5] [6,b7,ba,fo,18,fr,bg,24,300010,16728,50208,216707,66617,416602,aJ,b9,fg],p [a0,j,l,C,y,a3,f,o,b,g,d,q,M,t,ac,a8,fW,S] [6,b7,ba,83378,33099,100041,bu,bu,18,fr,bg,24,41590,100017,33347,112470,45932,b9],p [a2,j,l,x,dp,f,o,b,g,d,a6,q,M,F,t,d0,gD] [1,4,3128,27150,18538,81230,27154,4,326482,131137,84978,4,15805,86876,47912,1707,47916],p [a2,j,l,x,a3,f,o,b,g,d,aG,q,M,F,t,ht,d0,gE] [10,40,fc,116912,140,982284,g7,40,gN,gM,324432,40,dg,559584,324532,38647,dy,324572],p [a2,j,i,f,o,b,g,d,a6,q,M,t,ah,ao,bh,af,a5] [6,24,395432,524456,aa,24,1702652,dN,253628,24,fh,395408,53736,270836,fb,dw,dz],p [a2,j,l,i,f,o,b,g,d,a6,q,M,t,ah,bh,af,bj] [6,24,dz,124596,524456,aa,24,1973488,dN,524464,24,fh,124572,324572,fb,dw,270836],p [a2,l,x,f,o,b,g,d,a6,q,M,F,t,dq,bH,O,gD] [6,dz,199976,524456,aa,24,1773512,dN,324488,24,fh,595408,324548,9269,dw,24,324572],p [a2,l,C,i,f,b,g,d,q,M,F,go,ah,dq,bH,O,B] [2,aC,91524,8,158152,8,bM,aV,8,aw,73612,50000,91524,11423,aB,8,283012],p [a2,l,i,f,o,b,D,q,M,t,dq,bH,O,gE,am,ar,an,lz] [2,aC,32576,177804,69652,8,aV,8,aw,df,1597,aB,8,8956,162880,-8956,fd,93264]]
@[reducible] def c2:_L:=[p [a7,j,l,i,dp,f,o,b,g,d,a6,M,t,ah,ao,d0] [1,880,2250,47851,7191,37354,21592,4,182102,dH,2489,dv,19814,9451,29994,1030],p [a7,j,l,i,f,o,b,g,d,M,F,t,ah,ao,bh,af] [4,b5,b8,163008,159004,95956,16,bV,bs,aX,37984,50860,75788,91580,9963,b6],p [a7,j,l,i,f,o,b,g,d,M,t,go,ah,ao,dq,bH] [4,b5,b8,238976,140012,19988,16,bV,bs,aX,126828,56976,37804,110572,11893,b6],p [a7,j,l,x,i,f,b,g,d,a6,M,ah,ao,bi,fM,fN] iP,p [a7,j,l,x,i,f,b,g,d,a6,M,ah,ao,bi,ad,af] iP,p [a7,h,i,aq,f,o,b,g,d,hk,ag,bQ,w,d3,d4,aF] [2,20174,35714,50609,79502,47978,8,379586,197466,20360,19926,12715,39076,1760,4500,2060],p [a7,h,j,l,y,f,o,b,g,d,t,w,bk,bl,bm,gs] [8,80696,7040,18000,1345556,556804,430708,32,1436904,789864,492092,156304,-39773,8240,573532,716388],p [a7,h,j,l,x,i,f,b,g,d,w,bk,bl,fQ,B,gv] [1,dv,880,2250,10180,aU,15762,4,fj,dH,19538,8488,1030,71967,108671,17853],p [a7,h,x,ab,f,o,b,g,d,w,b3,O,ae,S,bn,d5] [4,aX,40720,50860,159004,95956,16,bV,bs,78152,9963,b5,b8,b6,167368,163008],p [a7,h,C,i,f,o,b,g,d,t,w,b3,O,ae,S,bm] [4,aX,75788,163008,159004,95956,16,bV,bs,50860,78152,9963,b5,b8,b6,167368],p [a7,h,j,x,ab,f,b,g,d,w,ay,a5,az,d6,fS,d5] [4,aX,b5,40720,434684,bA,16,bV,bs,78152,-38015,b8,b6,359280,dJ,834700],p [a7,h,j,y,f,o,b,g,d,t,w,ay,a5,az,ap,hn] [8,80696,7040,1345556,556804,430708,32,1436904,789864,492092,156304,-39773,18000,8240,573532,716388],p [a7,h,j,C,i,f,b,g,d,w,ay,a5,az,ap,ho,B] [1,dv,880,7673,aU,15762,4,fj,dH,19538,8488,2250,1030,17853,71967,108671],p [a7,h,j,l,C,i,f,b,D,d,aW,w,ad,a9,B,bn] [20,201740,17600,45000,372136,560740,315240,80,1796130,178530,dJ,1542232,190075,20600,2173420,644928],p [a1,j,l,ab,dp,U,o,b,g,d,a6,M,F,t,d0,gD] [1,99008760,bv,7999,3564323367,17524665749,1980175191,100,105736272023,50000006000,8112478258,1386122637,7326670215,2376215235,bv,4356393426],p [a1,j,i,U,o,b,g,d,M,F,t,ah,ao,bh,af,a5] [4,a4,35618193268,gZ,dO,ai,dl,aL,ak,3193317908,gX,8737784456,13440220404,fs,K,K],p [a1,j,l,i,U,o,b,g,d,a6,M,t,ah,bh,af,bj] [4,a4,K,22177972864,gZ,dO,ai,403935395464,aL,13440220404,ak,dj,gW,fs,K,16633538312],p [a1,l,i,U,o,b,g,d,M,t,go,ah,ao,dq,bH,O] [2,a4,20204085065,33471445397,3143248052,200,bd,dk,ft,14665858580,2394988431,2772233274,7518439679,993218633,a4,bv],p [a1,j,l,i,U,b,g,d,a6,M,t,ah,ao,bi,bH,bZ] [4,a4,K,51484643096,aZ,ai,450667516752,aL,60172341692,ak,13465267332,5544466548,3960406392,fw,K,7524673749],p [a1,j,l,i,U,b,g,d,a6,M,t,ah,ao,bi,fM,fN] iQ,p [a1,j,l,i,U,b,g,d,a6,M,t,ah,ao,bi,ad,af] iQ,p [a1,h,C,i,hu,U,o,b,g,d,ag,bQ,w,d3,d4,aF] [5,6930613185,11881076175,10488657811,2676366047,87035521894,10488682806,500,488118968825,250000030000,5940512255,25046140028,13861196370,495043800,990087600,990087600],p [a1,h,j,l,C,i,U,o,b,g,d,w,bk,bl,B,hx] [4,ak,a4,K,31682865800,12673111924,gZ,dO,ai,dl,aL,hF,fs,K,gX,gW],p [a1,h,C,f,U,o,b,g,d,t,w,b3,O,ae,S,bm] [4,ak,8737784456,35618193268,100964425108,dO,ai,dl,aL,gX,hF,fs,a4,K,K,gW],p [a1,h,j,C,i,U,o,b,D,d,w,ay,a5,az,bn,B] [4,ak,a4,dj,12673111924,gZ,dO,ai,bd,bX,hF,fs,K,K,gW,gX],p [a1,h,j,l,ab,U,b,D,d,aW,w,ad,a9,B,bn,bK] [4,ak,a4,K,fa,aZ,ai,bd,bX,hE,hH,b1,K,hK,41821371336,24712619244],p [a1,h,j,l,C,U,b,D,d,t,aW,w,ad,a9,B,bm] [4,ak,a4,K,41821351340,aZ,ai,bd,bX,fa,hE,hH,b1,K,hK,17108752092],p [a1,h,j,l,ab,U,b,D,d,aW,w,d8,a9,B,bn,bK] [4,ak,a4,K,fa,aZ,ai,bd,bX,hE,hH,hB,K,hK,41821371336,24712619244]]
@[reducible] def c3:_L:=[p [a7,h,x,y,ab,f,o,b,g,d,F,ag,O,ae,i0,bI,d2] [1,dv,10180,1090,13805,39751,23989,4,fj,dH,64146,9963,880,2250,20921,1030,20921],p [a7,h,x,y,ab,f,o,b,g,d,F,ag,i2,av,a5,bJ,d2] iR,p [a7,h,x,y,ab,f,o,b,g,d,F,ag,i4,av,bt,aF,d2] iR,p [a7,i,aq,f,o,b,bF,g,d,M,ag,bQ,i8,i9,bj,ia,d2] [2,31194,25729,79502,47978,8,20360,359226,197466,20174,19926,12715,1760,4500,30858,2060,12440],p [a7,h,l,y,ab,f,o,b,g,d,F,t,ax,r,bG,O,fP] [20,201740,45000,858640,144964,1464492,145044,80,3592260,1974660,613448,298504,502104,-502104,133499,17600,20600],p [a7,h,j,l,x,i,f,o,b,D,F,r,bk,bl,am,ar,an] [20,201740,17600,45000,203600,58636,962388,647148,80,1974660,613448,-502104,133499,20600,-415172,-502104,357060],p [a7,h,x,i,f,b,g,d,aG,F,r,b3,O,ae,S,bK,gx] [4,aX,116124,dK,bA,16,2022504,bs,434684,791216,-434684,-38015,b5,b8,b6,75404,722552],p [a7,h,j,i,f,b,D,t,r,w,ay,a5,az,ap,am,ar,an] [4,aX,b5,1006444,bA,16,bs,606428,dJ,653888,-38015,b8,b6,647148,-171744,dJ,71412],p [a7,h,j,l,C,i,f,b,aG,ac,r,a8,w,ad,a9,B,d7] [4,aX,b5,b8,55236,88344,bA,16,23804,95956,264064,23804,222456,dD,b6,315664,bs],p [a7,h,j,l,f,b,D,d,r,w,ad,a9,B,fU,bR,ik,d6] [2,20174,1760,4500,31524,8,fj,17853,aU,239084,33026,2060,117338,aU,179648,56074,315358],p [a7,h,j,l,x,i,a3,f,b,D,d,r,w,d8,a9,B,ds] [8,80696,7040,18000,81440,800032,71412,126096,32,bV,71412,-71412,13480,85757,8240,869368,647148],p [a7,h,j,l,C,i,f,b,D,d,r,w,ad,a9,B,dt,ap] [4,aX,b5,b8,30692,dK,bA,16,359226,35706,143934,366020,dD,b6,434684,143934,215346],p [a7,h,j,l,f,b,D,d,t,ac,r,w,ad,a9,B,jC,hm] [4,aX,b5,b8,bA,16,359226,35706,138928,179648,538944,437448,dD,b6,295756,251076,179664],p [a7,h,j,l,x,i,f,b,D,r,a8,w,ad,a9,am,ar,an] [4,aX,b5,b8,40720,184300,bA,16,bs,72152,215716,222456,dD,b6,-428180,72152,71412],p [a7,h,j,l,i,f,b,g,d,t,ac,r,a8,aW,w,af,b0] [4,aX,b5,b8,143580,bA,16,bV,bs,31432,13350,40050,100813,29401,222456,b6,dD],p [a7,j,l,C,i,y,f,o,b,g,d,ac,ax,a8,bx,bz,S] [6,5280,13500,26584,36726,162822,274365,48297,24,1077678,592398,21916,65748,89667,-30958,-60522,6180],p [a7,j,l,y,ab,f,o,b,g,d,t,ax,r,aH,aI,S,f4] [60,52800,135000,2575920,434892,4393476,435132,240,10776780,5923980,895512,1506312,-1506312,-2243824,201740,61800,400497],p [a7,C,y,f,o,b,g,d,t,ac,ax,aH,aI,S,du,O,ae] [12,46916,13080,728064,36816,48,2155356,1184796,165660,83684,251052,-180976,aX,12360,29889,10560,27000],p [a7,j,l,i,f,b,g,d,t,ac,r,a8,aW,aH,aI,S,f5] [12,10560,27000,430740,189144,48,2155356,1184796,94296,40050,120150,302439,88203,586672,aX,12360,114045],p [a7,j,l,C,i,y,f,o,b,g,d,M,ac,ax,a8,fW,S] [6,5280,13500,26584,36726,162822,274365,48297,24,1077678,592398,29564,21916,65748,89667,30958,6180],p [fX,h,i,y,f,o,al,g,d,b4,bY,aM,fG,b,O,a5] [1,bq,42603,60967,5,5,4,197308,aY,aP,19957,57386,-31582,aO,aQ,aN],p [fX,h,aD,aE,i,y,aq,al,bF,g,d,b4,aM,bh,fH] iS,p [fX,h,aD,aE,i,y,aq,al,bF,g,d,b4,aM,bG,fI] iS,p [fX,h,aD,aE,i,y,aq,al,bF,g,d,b4,aM,bZ,fJ] [1,bq,aO,aQ,42603,21063,10,4,19942,bU,aY,aP,be,dc,aN],p [fX,h,aD,aE,x,i,f,o,al,g,d,b4,hj,fK,fL,hY] [3,9657,4005,5385,69881,172700,be,be,12,472182,fm,4071,51613,6722,2229,110535],p [a1,j,l,C,a3,f,U,o,b,g,d,aG,M,F,ht,d0,gE] [4,a4,K,dj,gS,gP,gY,gV,ai,h0,aL,gb,ak,21069139284,1029692697,K,13306802916],p [a1,h,ab,U,o,b,g,d,a6,F,t,ag,O,ae,i0,bI,d2] [2,ft,15998,hG,hC,200,201967681734,dk,hD,16633526312,gQ,2376204902,bv,a4,gR,a4,gR],p [a1,h,ab,U,o,b,g,d,a6,F,t,ag,i2,av,a5,bJ,d2] iT,p [a1,h,ab,U,o,b,g,d,a6,F,t,ag,i4,av,bt,aF,d2] iT,p [a1,C,aq,f,U,o,b,g,d,M,aA,bQ,i8,i9,bj,ia,d2] [2,gQ,1788416734,1584138151,35445356522,b1,200,bd,dk,ft,fs,5736270336,bv,a4,4356397446,a4,1782157680],p [a1,h,l,x,y,o,b,g,d,F,t,ax,hv,r,bG,O,fP] [12,gU,bO,62970762348,544232173116,59009617880,1200,hN,h1,141781602112,179009581868,87524236700,238019139760,-87524236700,57821536763,bW,bO],p [a1,h,j,l,y,a3,o,b,g,d,F,t,ax,r,bk,bl,l4] [12,gU,bW,bO,418290648420,154058123296,17029109648,1200,hN,h1,491878356936,137029073636,108514490816,-262572614112,47326409705,bO,371087008940]]
@[reducible] def c4:_L:=[p [a2,j,l,i,f,b,g,d,a6,q,M,t,ah,ao,bi,bH,bZ] [2,8,aC,265144,bb,8,900884,aV,417876,8,aw,65136,17912,23612,aa,aB,36423],p [a2,j,l,i,f,b,g,d,a6,q,M,t,ah,ao,bi,fM,fN] iU,p [a2,j,l,i,f,b,g,d,a6,q,M,t,ah,ao,bi,ad,af] iU,p [a2,h,i,hu,f,o,b,g,d,q,t,aA,bQ,w,d3,d4,aF] [3,47415,62298,6234,228303,66075,12,724512,393411,12,62286,fb,156052,74283,12,9384,5121],p [a2,h,l,ab,f,o,b,g,d,q,t,hv,w,bG,O,fP,iJ] [14,221270,43792,358336,1440084,683020,56,3381056,1835918,56,290668,649060,346654,158243,56,23898,973688],p [a2,h,j,l,y,f,o,b,g,d,aj,t,r,w,bk,bl,bm,gs] [2,aw,8,aC,307732,249688,141536,8,bM,aV,8,224600,8,49538,-11567,aB,183076,224616],p [a2,h,j,l,i,f,b,g,d,q,w,bk,bl,B,fQ,gv,hw] [2,aw,8,aC,bc,bb,8,bM,aV,8,49522,23819,aB,dL,aa,83048,df],p [a2,h,j,l,C,i,f,o,b,g,d,aj,r,w,bk,bl,B,hx] [2,aw,8,aC,149728,16,174816,ff,8,bM,aV,8,8,49538,7151,aB,216356,108204],p [a2,h,i,f,b,g,d,q,w,b3,O,ae,S,B,bn,bK,gx] [2,aw,bc,bb,8,bM,aV,8,49522,g5,8,aC,aB,dL,283048,df,aa],p [a2,h,f,b,g,d,q,w,b3,O,ae,S,B,bn,bK,d5,fQ] [2,aw,bb,8,bM,aV,8,49522,23819,8,aC,aB,dL,83048,df,bc,aa],p [a2,h,C,i,f,o,b,g,d,aj,r,w,b3,O,ae,S,B,bm] [2,aw,149728,16,174816,ff,8,bM,aV,8,8,49538,7151,8,aC,aB,216356,108204],p [a2,h,i,f,b,D,q,t,r,w,b3,O,ae,S,am,ar,an,bm] [2,aw,683056,bb,8,aV,8,483048,aa,449522,g5,8,aC,aB,-36,aa,fd,g7],p [a2,h,j,f,b,g,d,q,w,ay,a5,az,d6,B,bR,fS,d5] [2,aw,8,bb,8,bM,aV,8,49522,g5,aC,aB,283048,dL,df,aa,bc],p [a2,h,j,y,f,o,b,g,d,aj,t,r,w,ay,a5,az,ap,hn] [2,aw,8,307732,249688,141536,8,bM,aV,8,224600,8,49538,-11567,aC,aB,183076,224616],p [a2,h,j,C,i,f,b,g,d,q,w,ay,a5,az,B,ap,ho] [2,aw,8,83048,bc,bb,8,bM,aV,8,49522,23819,aC,aB,dL,df,aa],p [a2,h,j,i,f,b,D,q,t,r,w,ay,a5,az,am,ar,an,bn] [2,aw,8,241532,bb,8,aV,8,df,aa,449522,g5,aC,aB,441488,aa,fd,g7],p [a2,h,j,l,C,f,b,aG,q,t,ac,r,a8,w,ad,a9,B,d7] [6,fh,24,dz,283072,324456,24,fd,24,41516,200016,558508,41492,465518,dF,dw,1200012,dN],p [a2,j,l,a3,f,b,D,d,q,M,r,w,ad,a9,B,fU,bR,d6] [2,8,aC,8,bb,8,241504,20770,8,aw,99996,217904,26181,aB,383008,aU,241532,383044],p [a2,h,j,l,C,i,f,b,D,d,aj,r,w,ad,a9,B,dt,ap] [2,aw,8,aC,83064,bc,bb,8,241504,20770,8,aU,249530,26181,aB,dL,99996,141536],p [a2,h,j,l,i,a3,f,b,D,d,q,F,r,d8,a9,B,gH,ds] [8,126440,32,25024,966128,df,432608,32,966016,83080,32,51056,-124572,147181,13656,2015096,83048,1007620],p [a2,h,j,l,f,b,D,d,aj,r,aW,w,ad,a9,B,gI,bn,bK] [10,dg,40,fc,540760,40,1207520,103850,40,40,fk,1047658,130905,dy,2415020,40,1015416,607724],p [a2,h,j,l,C,i,f,b,D,d,aj,r,aW,w,ad,a9,B,bm] [10,dg,40,fc,1015296,80,540760,40,1207520,103850,40,40,fk,1047658,130905,dy,2415060,407692],p [a2,h,j,l,f,b,D,d,aj,r,aW,w,ad,a9,B,gI,iK,ap] [10,dg,40,fc,540760,40,1207520,103850,40,40,fk,1047658,130905,dy,2415020,40,1015416,407692],p [a2,h,j,l,C,i,f,b,D,d,aj,F,r,d8,a9,B,fZ,ds] [2,aw,8,aC,83064,bc,bb,8,241504,20770,8,33542,-41532,44587,aB,dL,fd,283072],p [a2,h,j,l,i,f,b,D,q,t,r,w,ad,a9,am,ar,an,ap] [2,aw,8,aC,683056,bb,8,aV,8,483048,aa,449522,26181,aB,-36,aa,fd,g7],p [a2,h,j,l,C,i,f,b,g,d,q,ac,r,a8,w,af,b0,B] [6,fh,24,dz,283048,24,324456,24,1449024,dN,24,158476,475428,124572,465518,dw,dF,950748],p [a2,h,j,l,i,f,b,D,q,t,r,a8,w,af,b0,am,ar,an] [6,fh,24,dz,283072,324456,24,dN,24,124572,158476,g7,465518,dw,dF,-441632,158476,124620],p [a2,j,l,i,f,o,b,g,d,q,t,ac,ax,r,a8,bx,bz,S] [9,36,28152,110436,817198,140744,36,2173536,1180233,36,300170,18427,94885,-39604,232717,-72312,-142245,15363],p [a2,j,l,x,y,f,o,b,g,d,q,t,ax,r,aH,aI,S,f4] [30,120,93840,350736,420,3920568,350856,120,7245120,3934110,120,1947312,973716,-973716,-1520702,dg,51210,269571],p [a2,i,f,o,b,g,d,q,t,ac,ax,a8,aH,aI,S,du,O,ae] [24,373704,2053782,381918,96,5796096,3147288,96,747648,62340,187020,693186,92024,126440,40968,-29703,96,75072],p [a2,j,l,i,f,b,g,d,a6,aj,t,r,a8,aW,aH,aI,S,f5] [6,24,dz,283072,324456,24,1799652,dN,350628,24,283024,24,203846,79226,402298,aw,dw,dF],p [a2,j,l,i,f,o,b,g,d,aG,q,M,t,ac,r,a8,fW,S] [9,36,28152,110436,722313,235629,36,2458191,1180233,94885,36,69933,205285,18427,-39604,232717,72312,15363]]
@[reducible] def c5:_L:=[p [a7,h,x,i,y,a3,f,o,b,g,d,F,ag,O,ae,hZ,bI,d1] [10,100870,101800,29318,207586,251052,481194,323574,40,1796130,987330,306724,266998,8800,22500,62763,10300,62763],p [a7,h,x,i,y,a3,f,o,b,g,d,F,ag,i1,av,a5,bJ,d1] iV,p [a7,h,x,i,y,a3,f,o,b,g,d,F,ag,i3,av,bt,aF,d1] iV,p [a7,x,i,y,a3,f,o,b,g,d,hk,M,ag,i5,i6,bj,i7,d1] [3,29414,8345,61375,74640,144133,96847,12,539965,296199,1126,30261,79649,2640,6750,120927,3090,18660],p [V,j,l,x,i,dp,f,o,b,g,d,a6,q,M,ah,ao,d0] [1,aO,aQ,54679,42603,6722,16893,16893,4,183561,aY,26167,aP,bq,14185,22660,aN],p [V,j,l,x,i,f,o,b,g,d,a6,q,M,ah,ao,bh,af] [6,8010,dx,314630,255618,bf,bf,24,gK,dM,fi,8142,dA,85110,149404,10013,4458],p [V,j,l,x,i,f,o,b,g,d,a6,q,M,ah,ao,dq,bH] [6,8010,dx,314630,255618,bf,bf,24,gK,dM,fi,8142,dA,85110,149404,3361,4458],p [V,j,l,x,i,b,g,d,a6,q,M,ah,ao,bi,fM,fN] iW,p [V,j,l,x,i,b,g,d,a6,q,M,ah,ao,bi,ad,af] iW,p [V,h,i,aq,b,bF,g,d,q,ag,w,d3,d4,aF,B,jI] [1,bq,aU,14,4,dE,bU,aY,aP,-31592,17404,aO,aQ,aN,dG,be],p [V,h,x,i,b,g,d,q,ag,w,d3,d4,aF,B,jK,jL] [1,bq,dE,aU,4,bU,aY,aP,45761,17404,aO,aQ,aN,dG,19952,77353],p [V,h,x,f,o,b,bF,g,d,q,aA,w,d3,d4,aF,B,d5] [3,9657,114760,47388,47388,12,aK,472182,fm,4071,10013,52212,4005,5385,2229,51613,127809],p [V,h,x,i,f,o,b,D,q,ag,w,d3,d4,aF,am,an,jM] [3,9657,114760,127809,be,be,12,fm,4071,20026,52212,4005,5385,2229,51613,67998,aK],p [V,h,l,x,y,f,o,b,g,d,q,F,t,ax,r,bG,O,fP] [5,16095,dd,290937,91820,252011,17497,20,g9,di,bS,147494,21499,aK,bL,dC,db,da],p [V,h,j,l,x,y,f,o,b,g,d,q,F,ax,r,bk,bl,bm] [12,38628,16020,21540,629452,134372,570428,59192,48,1888728,1080360,16284,302388,255618,-255618,62629,8916,42998],p [V,h,x,y,a3,f,b,g,d,q,F,ax,r,b3,O,ae,S,gx] [2,6438,104676,12530,4700,aU,8,314788,180060,2714,74596,50002,-54702,9205,2670,3590,1486,19498],p [V,h,x,y,f,o,b,g,d,q,w,b3,O,ae,S,ap,jN] [3,9657,199966,118799,aU,aU,12,472182,fm,4071,52212,26308,4005,5385,2229,32051,127809],p [V,h,j,C,i,b,g,d,q,w,ay,a5,az,fS,ap,B] [1,bq,aO,14,aU,4,bU,aY,aP,17404,-7898,aQ,aN,be,77353,dG],p [V,h,j,i,b,D,q,t,r,w,ay,a5,az,ap,am,ar,an] [1,bq,aO,157419,4,aY,aP,57415,be,132206,-7898,aQ,aN,dI,36324,be,dB],p [V,h,j,x,ab,b,g,d,q,w,ay,a5,az,d6,fS,d5] [1,bq,aO,dE,dG,4,bU,aY,aP,17404,-7898,aQ,aN,77353,be,193743],p [V,h,j,x,y,f,o,b,g,d,aj,r,w,ay,a5,az,jS,ap] [3,9657,4005,195895,118799,aU,aU,12,472182,fm,4071,4071,60354,26308,5385,2229,131880,36122],p [V,h,j,l,x,i,a3,b,aG,q,ac,r,w,ad,a9,B,d7] [3,9657,4005,5385,164640,97881,7262,12,dB,4071,67377,172203,127110,23694,2229,258551,fm],p [V,h,j,l,a3,b,D,d,q,ac,r,w,ad,a9,B,fU,ik] [32,103008,42720,57440,847284,128,2518304,362656,43424,362640,1296740,1699848,381739,23776,1943544,1056104,516012],p [V,h,j,l,x,i,a3,b,D,d,q,F,r,d8,a9,B,ds] [4,12876,5340,7180,309356,dK,39904,16,314788,45332,5428,10192,-39904,35785,2972,374956,269508],p [V,h,j,l,x,ab,b,D,d,aj,ac,r,w,ad,a9,B,fZ] [1,bq,aO,aQ,20881,1372,4,78697,11333,aP,33792,80067,42370,dc,aN,92367,dB],p [V,h,j,l,x,i,b,D,q,r,a8,w,ad,a9,am,ar,an] [1,bq,aO,aQ,dE,55086,4,aY,aP,de,44918,42370,dc,aN,-85933,de,dB],p [V,h,j,l,x,i,b,g,d,aj,ac,r,a8,aW,w,af,b0] [4,12876,5340,7180,264852,175840,16,629576,360120,5428,38354,120490,dG,3075,169480,2972,31592],p [V,j,l,x,y,ab,f,o,b,g,d,q,ax,r,bx,bz,S,ix] [5,db,dd,269438,91820,21499,252011,17497,20,g9,di,bS,aK,bL,gJ,g6,da,dC],p [V,l,x,y,ab,f,o,b,g,d,q,ax,r,bx,bz,S,iy,O] [5,dd,269438,91820,21499,252011,17497,20,g9,di,bS,aK,bL,gJ,g6,da,dC,db],p [V,j,l,x,y,a3,b,g,d,q,ac,a8,bx,bz,S,hr,jT] [1,aO,aQ,63138,135865,42603,4,bU,aY,aP,14201,be,-42619,-3219,aN,dc,122655],p [V,j,l,x,i,b,g,d,aj,r,aW,bx,bz,S,B,hr,jW] [5,db,dd,105233,219800,20,g9,di,bS,bS,56044,308671,g6,da,468695,39490,169374],p [V,j,l,x,i,f,o,b,D,q,r,bx,bz,S,am,ar,an,ix] [5,db,dd,386695,95758,dI,dI,20,di,bS,bL,gJ,g6,da,-70321,bL,113330,dC]]
@[reducible] def c6:_L:=[p [V,l,x,i,f,o,b,D,q,r,bx,bz,S,am,ar,an,iy,O] [5,dd,386695,95758,dI,dI,20,di,bS,bL,gJ,g6,da,-70321,bL,113330,dC,db],p [V,j,l,x,i,b,D,q,r,a8,bx,bz,S,am,ar,an,hr] [1,aO,aQ,dE,55086,4,aY,aP,de,44918,39151,-3219,aN,-85933,de,dB,dc],p [V,j,l,x,y,ab,f,o,b,g,d,q,ax,r,aH,aI,S,f4] [5,db,dd,269438,91820,21499,252011,17497,20,g9,di,bS,aK,bL,-158224,5365,da,dC],p [V,i,f,o,b,g,d,aj,r,aH,aI,S,B,du,O,ae,iA,jZ] [2,131110,22966,22966,8,314788,180060,45904,45904,122324,2146,1486,95614,-4313,2670,3590,154678,43190],p [V,x,y,f,o,b,g,d,aH,aI,S,du,O,ae,iA,iB,l0] [12,288628,475196,dK,dK,48,1888728,1080360,183096,12876,8916,-22577,16020,21540,639440,16284,511236],p [V,x,i,b,g,d,iC,r,aH,aI,S,B,du,O,ae,iB,l1] [4,309356,dK,16,629576,360120,39904,-39904,-18776,4292,2972,374956,35785,5340,7180,45332,269508],p [V,j,l,x,i,a3,b,g,d,q,ac,r,aH,aI,S,B,f5] [1,aO,aQ,54880,32627,9976,4,bU,aY,aP,22459,be,40224,1073,aN,dG,dc],p [V,j,l,x,i,f,o,b,D,q,r,aH,aI,S,am,ar,an,f4] [5,db,dd,386695,95758,dI,dI,20,di,bS,bL,-158224,5365,da,-70321,bL,113330,dC],p [V,x,i,b,D,q,r,a8,aH,aI,S,am,ar,an,du,O,ae] [1,dE,55086,4,aY,aP,de,44918,40224,1073,aN,-85933,de,dB,-7898,aO,aQ],p [V,j,l,x,i,b,D,q,r,a8,aH,aI,S,am,ar,an,f5] [1,aO,aQ,dE,55086,4,aY,aP,de,44918,40224,1073,aN,-85933,de,dB,dc],p [V,j,l,x,i,f,o,b,g,d,q,M,ac,ax,r,a8,fW,S] [24,32040,43080,1387394,347850,716415,41793,96,3777456,2160720,32568,5936,131431,337311,56982,183330,71320,17832],p [a1,h,C,a3,f,U,o,b,g,d,aG,F,ag,O,ae,hZ,bI,d1] [4,ak,dj,gS,gP,gY,gV,ai,h0,aL,gb,15524648736,13623611748,a4,K,ga,K,ga],p [a1,h,C,a3,f,U,o,b,g,d,aG,F,ag,i1,av,a5,bJ,d1] iX,p [a1,h,C,a3,f,U,o,b,g,d,aG,F,ag,i3,av,bt,aF,d1] iX,p [a1,C,i,a3,U,o,b,g,d,M,t,aA,ae,i5,i6,bj,i7,d1] [4,4302183484,2192781562,13306802916,67722436742,10296927018,ai,dl,aL,ak,gb,6811805874,237614631,a4,554455449,21069139284,K,ga],p [a1,h,j,l,i,U,b,D,d,q,iC,F,r,d8,a9,B,gH,ds] [16,22177962192,1584140160,3168280320,190096946816,312077455040,1600,780990350120,19009745880,9504884940,9504884940,12673385256,-28514606820,29306623899,3168280320,313560157976,19009721880,199601911740],p [a0,j,l,x,dp,f,o,b,g,d,a6,q,M,F,t,d0,gD] [1,1045,2085,20853,37426,20858,20858,3,315173,137504,65180,4,14587,77154,45861,2081,45865],p [a0,j,l,x,y,a3,f,o,b,g,d,q,M,F,t,ht,d0,gE] [5,5225,10425,49961,102664,bC,225007,225007,15,gL,687520,20,72935,277162,175001,13576,10405,bC],p [a0,j,i,f,o,b,g,d,q,M,F,t,ah,ao,bh,af,a5] [6,b7,366862,aa,aa,18,fr,bg,24,bB,45796,366838,133252,216790,18745,b9,ba],p [a0,j,l,i,f,o,b,g,d,a6,q,M,t,ah,bh,af,bj] [6,b7,ba,150072,aa,aa,18,1716748,bg,216790,24,bB,150048,350042,18745,b9,262586],p [a0,l,i,f,o,b,g,d,q,M,t,go,ah,ao,dq,bH,O] [1,2085,76409,29517,18068,3,fl,137504,4,14587,76405,11449,14576,39948,5027,2081,1045],p [a0,j,l,i,b,g,d,a6,q,M,t,ah,ao,bi,bH,bZ] [2,aR,aT,270886,6,818054,br,318068,8,aJ,70878,29152,20862,aa,aS,39571],p [a0,j,l,i,b,g,d,a6,q,M,t,ah,ao,bi,fM,fN] iY,p [a0,j,l,i,b,g,d,a6,q,M,t,ah,ao,bi,ad,af] iY,p [a0,h,C,i,aq,f,o,b,g,d,q,aA,bQ,w,d3,d4,aF] [6,bB,150048,24,166623,bu,bu,18,fr,bg,24,37490,183419,174978,b7,ba,b9],p [a0,h,l,ab,f,o,b,g,d,q,t,hv,w,bG,O,fP,iJ] [7,102109,14595,8347,294477,294477,21,1749951,962528,28,175056,183431,204141,52441,7315,14567,469526],p [a0,h,j,l,y,f,o,b,g,d,aj,t,r,w,bk,bl,bm,gs] [8,116696,8360,16680,1844940,600108,600108,24,1999944,1100032,32,1000292,32,233368,-58375,16648,800228,1000356],p [a0,h,j,l,i,b,g,d,q,w,bk,bl,fQ,B,gv,hw] [2,aJ,aR,aT,bc,6,bN,br,8,58326,22915,aS,aa,dh,100030,50016],p [a0,h,j,l,C,i,f,o,b,g,d,aj,r,w,bk,bl,B,hx] [2,aJ,aR,aT,166710,16,ff,ff,6,bN,br,8,8,58342,6247,aS,122290,116694],p [a0,h,i,b,g,d,q,w,b3,O,ae,S,bn,B,bK,gx] [2,aJ,bc,6,bN,br,8,58326,g4,aR,aT,aS,300030,dh,50016,aa],p [a0,h,b,g,d,q,w,b3,O,ae,S,bn,B,bK,d5,fQ] [2,aJ,6,bN,br,8,58326,22915,aR,aT,aS,100030,dh,50016,bc,aa],p [a0,h,C,i,f,o,b,g,d,aj,r,w,b3,O,ae,S,B,bm] [2,aJ,166710,16,ff,ff,6,bN,br,8,8,58342,6247,aR,aT,aS,122290,116694]]
@[reducible] def c7:_L:=[p [a1,h,j,l,y,U,o,b,g,d,F,ax,r,bk,bl,gv,hw] [2,ft,bv,a4,1200571252,20000003996,9998,200,bd,dk,13465189338,9504833943,-9504833943,2178190216,a4,9504876938,14257264413],p [a1,h,y,a3,U,b,g,d,F,t,ax,r,b3,O,ae,S,bK] [6,8316735822,32116374564,9504856942,50495095058,600,hM,300000036000,68910228822,9504886936,33266975291,-42771832233,8910792382,594052560,bW,bW,38019379765],p [a1,h,j,y,a3,U,b,g,d,F,t,ax,r,ay,a5,az,bR] [6,8316735822,594052560,32116374564,9504856942,50495095058,600,hM,300000036000,68910228822,9504886936,33266975291,-42771832233,8910792382,bW,bW,38019379765],p [a1,h,j,C,i,U,o,b,aG,t,r,w,ay,a5,az,ap,d7] [12,gU,bW,32549935328,78339960984,192870404540,41187686740,1200,fu,46657207172,-9504872940,14257125408,5148452843,bO,bO,50692559680,h1],p [a1,h,j,C,f,U,b,g,d,t,r,w,ay,a5,az,ap,l9] [4,ak,a4,21410916376,111656984788,189676348548,ai,dl,aL,hL,fw,87127748616,hB,K,K,85543664460,fw],p [a1,h,j,x,f,U,o,b,D,d,F,r,ay,a5,az,ap,gH] [20,27722452740,1980175200,2201240408,109255722308,390096718820,109255822288,2000,976237937650,23762182350,82225702584,-68835244032,28885593599,3960350400,3960350400,87944942956,68835244032],p [a1,h,j,l,C,U,b,aG,t,ac,r,a8,w,ad,a9,B,d7] [4,ak,a4,K,fv,aZ,ai,gO,3168310976,dO,34851104780,gO,gd,b1,K,hJ,aL],p [a1,h,j,l,U,b,D,d,r,w,ad,a9,B,dt,fU,bR,d6] [4,ak,a4,K,aZ,ai,bd,bX,gc,hI,b1,K,54627921142,9998,19009687882,47524226706,76038797526],p [a1,h,j,l,C,i,U,b,D,d,r,w,ad,a9,B,dt,ap] [4,ak,a4,K,19009733880,38019375764,aZ,ai,bd,bX,gc,hI,b1,K,hL,gc,28514570820],p [a1,h,j,l,i,U,b,D,t,r,a8,w,ad,a9,am,ar,an] [4,ak,a4,K,fv,aZ,ai,aL,dj,gT,28514554820,gd,b1,K,-49925471196,gT,fu],p [a1,h,j,l,C,U,b,aG,t,ac,r,a8,w,af,b0,B,d7] [4,ak,a4,K,fv,aZ,ai,gO,3168310976,dO,34851104780,gO,gd,K,b1,hJ,aL],p [a1,h,j,l,y,U,b,D,d,t,ac,r,a8,w,af,b0,bR] [4,ak,a4,K,21410948384,aZ,ai,bd,bX,fa,4752420469,14257261407,23762134353,20593798034,K,b1,14257261413],p [a1,h,j,l,C,i,U,b,D,d,r,w,af,b0,B,dt,ap] [4,ak,a4,K,19009733880,38019375764,aZ,ai,bd,bX,gc,hI,K,b1,hL,gc,28514570820],p [a1,h,j,l,i,a3,U,b,D,d,ac,r,w,af,b0,B,iH] [12,gU,bW,bO,33266907302,14257309410,234058091280,1200,hM,14257309410,42771832230,114058187280,90295916928,bO,15445390527,244674965422,23762138350],p [a1,h,j,l,C,U,b,D,d,t,ac,r,w,af,b0,B,fZ] [4,ak,a4,K,fv,aZ,ai,bd,bX,19009765876,19009713880,47524268700,gd,K,b1,hJ,fu],p [a1,h,j,l,i,U,b,D,t,r,a8,w,af,b0,am,ar,an] [4,ak,a4,K,fv,aZ,ai,aL,dj,gT,28514554820,gd,K,b1,-49925471196,gT,fu],p [a1,j,l,C,y,a3,f,U,o,b,g,d,r,a8,bx,bz,S] [2,bv,a4,gQ,6481069104,2112197542,3036255969,36897474340,b1,200,bd,dk,-2112197542,5676504895,-1452161810,-2772245274,a4],p [a1,j,l,C,a3,f,U,o,b,g,d,aG,r,aH,aI,S,f4] [4,a4,K,dj,gS,gP,gY,gV,ai,h0,aL,gb,-13306802916,-19220975768,1848163516,K,3405902937],p [a1,C,a3,f,U,o,b,g,d,ac,a8,aH,aI,S,du,O,ae] [12,33867314914,16058196282,13356733986,217999835010,29414990256,1200,hN,h1,5352732094,25813216512,766961816,ak,bO,-737895399,bW,bO],p [a1,j,l,i,U,b,g,d,t,ac,r,a8,aW,aH,aI,S,f5] [4,a4,K,fv,aZ,ai,dl,aL,19009701880,1200633248,3601899744,13656976786,4152103846,26402311944,1848163516,K,b1],p [a1,j,l,C,i,U,o,b,g,d,M,ac,ax,r,a8,fW,S] [2,bv,a4,8484895288,2226122331,30938887191,2226132329,200,bd,dk,1320083464,810133638,2922331180,-491930266,4056237619,1452161810,a4],p [g2,h,C,i,aq,f,o,al,g,d,b4,bY,fG,b,O,a5] [6,bB,333443,24,166623,aa,aa,18,1866796,bg,24,183419,74980,b7,ba,b9],p [g2,h,aD,aE,C,i,y,aq,al,g,d,b4,aM,bh,fH] iZ,p [g2,h,aD,aE,C,i,y,aq,al,g,d,b4,aM,bG,fI] iZ,p [g2,h,aD,aE,C,i,y,aq,al,g,d,b4,aM,bZ,fJ] [2,aJ,aR,aT,250008,8,11054,50014,6,bN,br,8,aa,27085,aS],p [g2,h,aD,aE,C,ab,dp,al,g,d,b4,iI,fK,hs,fL] [4,58348,4180,8340,100016,100012,61060,12,999972,550016,16,338940,100028,45865,8324],p [g3,h,C,i,hu,f,o,al,g,d,b4,bY,fG,b,O,a5] [15,237075,1122773,60,27,1311086,499946,60,5245366,1967055,60,811403,214570,60,46920,25605],p [g3,h,aD,aE,C,i,aq,f,al,g,d,b4,bY,aM,bh,fH] j0,p [g3,h,aD,aE,C,i,aq,f,al,g,d,b4,bY,aM,bG,fI] j0,p [g3,h,aD,aE,C,i,aq,f,al,g,d,b4,bY,aM,bZ,fJ] [2,aw,8,aC,283022,8,18,bb,8,566020,aV,8,41506,aa,26181,aB],p [g3,h,aD,aE,C,ab,f,al,g,d,a6,b4,iI,fK,hs,fL] [1,15805,4,3128,20758,20758,54076,4,262252,131137,20748,4,100000,20762,11979,1707]]
@[reducible] def c8:_L:=[p [f0,y,f,f1,hl,ic,jk,fR] [4,8,2,2,1,4,6,6],p [f0,y,ab,f,f1,gy,gw,jn] [4,14,6,2,2,1,4,6],p [f,fT,C,ij,gz,f3,jo,jp] [3,3,5,6,1,-1,1,9],p [i,fV,l7,f3,iD,gG,iE,l8] [2,2,1,1,2,-2,1,2],p [f,fV,gz,f3,iD,iF,ld,it] [3,3,1,3,2,3,3,2],p [f,fT,lp,gF,fV,iz,lq,lr] [3,2,3,4,1,1,3,6],p [gC,fT,ij,f3,hA,gG,iE,iG] [3,1,2,-1,1,-5,-1,3]]
@[reducible] def c9:_L:=[p [V,h,x,i,y,a3,f,o,b,g,d,q,F,ag,O,ae,f6,bI,bo] [20,64380,1546780,383032,281284,469028,fp,fp,80,3147880,1800600,27140,589976,446192,26700,35900,aK,14860,aK],p [V,h,x,i,f,o,b,g,d,a6,q,F,ag,O,ae,f6,bI,bp] [6,dA,464034,21104,bf,bf,24,gK,dM,fi,8142,364604,40052,8010,dx,aK,4458,aK],p [V,h,x,i,y,a3,f,o,b,g,d,q,F,ag,f7,av,a5,bJ,bo] j1,p [V,h,x,i,f,o,b,g,d,a6,q,F,ag,f7,av,a5,bJ,bp] [6,dA,464034,21104,bf,bf,24,gK,dM,fi,8142,364604,40052,aK,8010,dx,4458,aK],p [V,h,x,i,y,a3,f,o,b,g,d,q,F,ag,d9,av,bt,aF,bo] j1,p [V,h,x,i,f,o,b,g,d,q,F,ag,d9,av,bt,aF,B,bp] [6,dA,464034,21104,bf,bf,24,944364,dM,8142,364604,40052,aK,8010,dx,4458,fi,aK],p [V,h,x,i,f,o,b,D,q,F,ag,d9,av,bt,aF,am,ar,an,bo] [20,64380,1546780,383032,fp,fp,80,1800600,27140,589976,446192,aK,26700,35900,14860,-281284,-469028,453320,aK],p [V,h,x,i,f,o,b,D,q,F,ag,d9,av,bt,aF,am,an,bp] [6,dA,464034,21104,bf,bf,24,dM,8142,364604,40052,aK,8010,dx,4458,fi,135996,aK],p [V,x,i,y,a3,f,o,b,bF,g,d,q,M,ag,fY,f8,bj,f9,bo] [1,73980,21167,11377,21436,26279,26279,4,3359,bU,aY,aP,bq,20966,aO,aQ,28687,aN,5359],p [V,x,i,f,o,b,g,d,hk,q,M,ag,bQ,fY,f8,bj,f9,bp] [6,345441,72717,bf,bf,24,1062957,dM,118593,8142,dA,40052,51613,8010,dx,43506,4458,32154],p [a0,h,x,y,a3,f,o,b,g,d,q,F,t,aA,O,ae,f6,bI,bo] [20,291740,199844,410656,700084,fq,fq,60,4999860,2750080,80,816908,700004,358328,20900,41700,bC,41620,bC],p [a0,h,x,f,o,b,g,d,a6,q,F,t,aA,O,ae,f6,bI,bp] [6,bB,199970,bu,bu,18,1516778,bg,16820,24,525106,350018,37490,b7,ba,bC,b9,bC],p [a0,h,x,y,a3,f,o,b,g,d,q,F,t,aA,f7,av,a5,bJ,bo] j2,p [a0,h,x,f,o,b,g,d,a6,q,F,t,aA,f7,av,a5,bJ,bp] j3,p [a0,h,x,y,a3,f,o,b,g,d,q,F,t,aA,d9,av,bt,aF,bo] j2,p [a0,h,x,f,o,b,g,d,a6,q,F,t,aA,d9,av,bt,aF,bp] j3,p [a0,y,ab,a3,f,o,b,g,d,q,M,t,aA,O,fY,f8,bj,f9,bo] [20,410656,199844,700084,fq,fq,60,4999860,2750080,80,291740,500160,358328,12439,8461,41700,1108648,41620,bC],p [a0,C,dp,f,o,b,g,d,q,M,t,aA,bQ,fY,f8,bj,f9,bp] [4,25064,73582,71549,71549,12,999972,550016,16,58348,74968,37257,133850,4180,8340,91664,8324,37492],p [a2,h,x,a3,f,o,b,g,d,aG,q,F,t,aA,O,ae,f6,bI,bo] [10,dg,116912,140,802570,261810,40,gN,gM,324432,40,401534,324532,179714,40,fc,bT,dy,bT],p [a2,h,x,f,o,b,g,d,a6,q,F,t,aA,O,ae,f6,bI,bp] [3,47415,99988,240771,dF,12,886756,393411,162244,12,250289,162274,fb,12,9384,bT,5121,bT],p [a2,h,x,a3,f,o,b,g,d,aG,q,F,t,aA,f7,av,a5,bJ,bo] j4,p [a2,h,x,f,o,b,g,d,a6,q,F,t,aA,f7,av,a5,bJ,bp] j5,p [a2,h,x,a3,f,o,b,g,d,aG,q,F,t,aA,d9,av,bt,aF,bo] j4,p [a2,h,x,f,o,b,g,d,a6,q,F,t,aA,d9,av,bt,aF,bp] j5,p [a2,ab,a3,f,o,b,g,d,aG,q,M,t,aA,O,ae,f8,bj,f9,bo] [10,116912,140,802570,261810,40,gN,gM,324432,40,dg,207620,179714,40,1347,29933,559584,dy,bT],p [a2,i,f,o,b,g,d,a6,q,M,t,aA,bQ,fY,f8,bj,f9,bp] [3,12780,240771,dF,12,761208,393411,36696,12,47415,62286,fb,112768,12,9384,72168,5121,24759]]
@[reducible] def c10:_L:=[p [f,ja,jb,jc,jd] [4,4,4,1,4],p [f,jD,gu,jE,jF,jG,jH] [1,1,4,-2,1,1,3],p [gC,f,fT,g,iz,jX,jY] [5,3,3,3,1,-4,6],p [gB,gF,hy,l5,g1,hz,l6] j6,p [y,ab,f,fO,lm,bn,gs] [28,12,4,4,-1,4,12],p [gB,gF,hy,ln,g1,hz,lo] j6,p [gB,gF,hy,iv,iw,g1,hz] [10,12,-6,1,10,-6,2],p [gC,i,hA,gG,g1,lC] [2,1,1,-3,1,1],p [fV,hA,gG,g1,lD] [1,1,-5,1,1]]
@[reducible] def c11:_L:=[p [f0,y,ab,h,f,f1,dr,f2,jg,ic] j7,p [f0,y,ab,h,f,f1,dr,f2,hl,gw] j7,p [y,h,f,f1,dr,ig,f2,hl,ih,hm] [14,6,2,2,12,6,-6,1,6,16],p [f0,y,h,f,dr,ii,f2,gy,gw,fR] [8,8,4,4,12,2,-6,1,10,8],p [f0,y,h,f,dr,ii,f2,gy,fR,gw] [8,8,4,4,12,2,-6,1,8,10],p [y,f,f1,dr,ig,f2,gy,ih,lb,hm] [14,2,2,12,6,-6,1,6,6,16]]
@[reducible] def c12:_L:=[p [hq,gA,iu] gf,p [hq,jU,jV] gf,p [la,gA,iu] gf,p [lh,li,lj] gf,p [hq,lu,lv] gf]
@[reducible] def c13:_L:=[p [fF,h,i,y,f,o,al,g,d,bY,aM,fG,b,O,a5] [1,dv,28037,70969,15767,5,4,215329,dH,17858,71952,-38005,880,2250,1030],p [fF,h,aD,aE,i,y,aq,f,al,bF,g,d,aM,bh,fH] j8,p [fF,h,aD,aE,i,y,aq,f,al,bF,g,d,aM,bG,fI] j8,p [fF,h,aD,aE,i,y,aq,f,al,bF,g,d,aM,bZ,fJ] [4,aX,b5,b8,112148,141052,40,bA,16,71372,bV,bs,dJ,dD,b6],p [fF,h,aD,aE,x,i,f,o,al,g,d,hj,fK,fL,hY] [1,dv,880,2250,37650,38355,39751,23989,4,fj,dH,12715,2397,1030,39445],p [g0,h,i,y,U,o,al,g,d,bY,aM,fG,b,O,a5] [1,1386122637,1241053979,5352732094,18263781962,1241058978,100,104858348191,50000006000,3617277213,5781672006,-2666345553,99008760,bv,bv],p [g0,h,aD,aE,C,y,ab,aq,U,al,g,d,aM,bh,fH] j9,p [g0,h,aD,aE,C,y,ab,aq,U,al,g,d,aM,bG,fI] j9,p [g0,h,aD,aE,C,y,ab,aq,U,al,g,d,aM,bZ,fJ] [4,ak,a4,K,423598884,2401202492,fa,fu,aZ,ai,dl,aL,fw,b1,K],p [g0,h,aD,aE,x,i,U,o,al,g,d,hj,fK,hs,fL] [2,ft,bv,a4,7325357766,hD,hG,hC,200,bd,dk,11472540672,11089002430,2178196713,a4]]
@[reducible] def c14:_L:=[p [aq,f,jw,dr,iq,jx,hp,jy,jz,jA,jB] [19,21,45,80,21,-40,10,1,45,1,100]]
@[reducible] def c15:_L:=[p [aq,gu,ie,jh,ji,jj] [4,8,-4,1,4,8],p [y,f,ir,jJ,fR,it] [4,1,1,1,3,2],p [y,ab,f,ir,jO,jP] [7,3,1,1,1,2],p [gu,lw,lx,iL,iM,ly] [12,1,6,-6,2,10],p [gu,ie,lA,iL,iM,lB] [12,-6,1,-6,2,10]]
@[reducible] def c16:_L:=[p [l2,l3] [1,1]]
@[reducible] def c17:_L:=[p [gA,lc] [1,1],p [fR,gA] [1,1]]
@[reducible] def c18:_L:=[p [gB,iv,jQ,jR,iw] [4,1,4,4,4]]
end _FC_Ledger65_s6_joint_01
end
open _FC_Ledger65_s6_joint_01 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18)
private theorem _K0:FQ.allOk 8 c0=true:=by decide +kernel
private theorem _K1:FQ.allOk 17 c1=true:=by decide +kernel
private theorem _K2:FQ.allOk 15 c2=true:=by decide +kernel
private theorem _K3:FQ.allOk 16 c3=true:=by decide +kernel
private theorem _K4:FQ.allOk 17 c4=true:=by decide +kernel
private theorem _K5:FQ.allOk 17 c5=true:=by decide +kernel
private theorem _K6:FQ.allOk 17 c6=true:=by decide +kernel
private theorem _K7:FQ.allOk 16 c7=true:=by decide +kernel
private theorem _K8:FQ.allOk 7 c8=true:=by decide +kernel
private theorem _K9:FQ.allOk 18 c9=true:=by decide +kernel
private theorem _K10:FQ.allOk 6 c10=true:=by decide +kernel
private theorem _K11:FQ.allOk 9 c11=true:=by decide +kernel
private theorem _K12:FQ.allOk 2 c12=true:=by decide +kernel
private theorem _K13:FQ.allOk 14 c13=true:=by decide +kernel
private theorem _K14:FQ.allOk 10 c14=true:=by decide +kernel
private theorem _K15:FQ.allOk 5 c15=true:=by decide +kernel
private theorem _K16:FQ.allOk 3 c16=true:=by decide +kernel
private theorem _K17:FQ.allOk 1 c17=true:=by decide +kernel
private theorem _K18:FQ.allOk 4 c18=true:=by decide +kernel
@[reducible] private noncomputable def _AE(P:Prop)(env:List Int)(rs:List FQ.R):Prop:=@List.rec FQ.R (fun _=>Prop) P (fun r _ ih=>FQ.rden env r→ih) rs
private theorem _ae{P:Prop}(env:List Int):∀rs:List FQ.R,FQ.ApplyRows env rs→_AE P env rs|[],h=>False.elim h|_::rs,h=>fun hr=>_ae env rs (h hr)
private abbrev _P:=@FQ.S.P
private theorem _0{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7] (FQ.getC c0 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7] _ (FQ.f8 _K0 i)
private theorem _1{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (FQ.getC c1 i).rs:=FQ.f17 _K1 i
private theorem _2{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c2 i).rs:=FQ.f15 _K2 i
private theorem _3{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c3 i).rs:=FQ.f16 _K3 i
private theorem _4{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (FQ.getC c4 i).rs:=FQ.f17 _K4 i
private theorem _5{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (FQ.getC c5 i).rs:=FQ.f17 _K5 i
private theorem _6{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (FQ.getC c6 i).rs:=FQ.f17 _K6 i
private theorem _7{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c7 i).rs:=FQ.f16 _K7 i
private theorem _8{P:Prop}{x0 x1 x2 x3 x4 x5 x6:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6] (FQ.getC c8 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6] _ (FQ.f7 _K8 i)
private theorem _9{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] (FQ.getC c9 i).rs:=FQ.f18 _K9 i
private theorem _10{P:Prop}{x0 x1 x2 x3 x4 x5:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5] (FQ.getC c10 i).rs:=_ae [x0,x1,x2,x3,x4,x5] _ (FQ.f6 _K10 i)
private theorem _11{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8] (FQ.getC c11 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8] _ (FQ.f9 _K11 i)
private theorem _12{P:Prop}{x0 x1:Int}(i:Nat):_AE P [x0,x1] (FQ.getC c12 i).rs:=_ae [x0,x1] _ (FQ.f2 _K12 i)
private theorem _13{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (FQ.getC c13 i).rs:=FQ.f14 _K13 i
private theorem _14{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] (FQ.getC c14 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] _ (FQ.f10 _K14 i)
private theorem _15{P:Prop}{x0 x1 x2 x3 x4:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4] (FQ.getC c15 i).rs:=_ae [x0,x1,x2,x3,x4] _ (FQ.f5 _K15 i)
private theorem _16{P:Prop}{x0 x1 x2:Int}(i:Nat):_AE P [x0,x1,x2] (FQ.getC c16 i).rs:=_ae [x0,x1,x2] _ (FQ.f3 _K16 i)
private theorem _17{P:Prop}{x0:Int}(i:Nat):_AE P [x0] (FQ.getC c17 i).rs:=_ae [x0] _ (FQ.f1 _K17 i)
private theorem _18{P:Prop}{x0 x1 x2 x3:Int}(i:Nat):_AE P [x0,x1,x2,x3] (FQ.getC c18 i).rs:=_ae [x0,x1,x2,x3] _ (FQ.f4 _K18 i)
end _FQCerts
section ProofsLedger65_s6_joint_01
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s6_joint_01:MixRules62 .skip 16 ⟨100004,115766,-108671,38015,51805,-89810,-33952,0,10087,79630,0,98733,-19538,4,880,2250,1030⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.hi;have C:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact _P fun z=>_13 0 z A B C h.b0 h.so h.cz un ut ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact _P fun z=>_13 1 z A h.q.hL h.q.hX B C h.q.hr h.b0 h.cz re un ut erz z0x0 z0x1
  ·exact _P fun z=>_13 2 z A h.q.hL h.q.hX B C h.q.hr h.b0 h.cz re un ut erz z0x0 z0x1
  ·exact _P fun z=>_13 3 z A h.q.hL h.q.hX B C h.q.hr h.b0 h.cz re un ut erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (1) with d0x0|d0x0
   ·exact _10 0 C ez kwz z0x0 d0x0
   ·exact _P fun z=>_13 4 z A h.q.hL h.q.hX h.q.he.2 B h.b0 h.so h.cz un ut ez kwz z0x1 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hL;have B:=h.q.hX;have C:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact _P fun z=>_2 0 z A B C h.q.hK h.b0 h.so h.cz un ut uv cm ie gr her z0x1
  ·exact _P fun z=>_2 1 z A B C h.b0 h.so h.cz un ut cm hg ie gr her z0x0 z0x1
  ·exact _P fun z=>_2 2 z A B C h.b0 h.so h.cz un ut cm ie ef gr her z0x0 z0x2
  ·exact _P fun z=>_2 3 z A B h.q.he.2 C h.b0 h.cz un ut uv cm gr her hw z0x0 z0x2
  ·exact _P fun z=>_2 4 z A B h.q.he.2 C h.b0 h.cz un ut uv cm gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.b0;have B:=h.so;have C:=h.cz;have D:=h.q.hc;have F:=h.q.he.2;have J:=h.q.hv.1;have K:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_5 0 z D F K J h.q.ha A B C un ut hg hk hL hX wax0 wax1 d0x0
    ·exact _P fun z=>_3 0 z D F J h.q.hv.2 A B C un ut hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_5 1 z D F K J h.q.ha A B C un ut hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_3 1 z D F J h.q.hv.2 A B C un ut hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_5 2 z D F K J h.q.ha A B C un ut hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_3 2 z D F J h.q.hv.2 A B C un ut hg hk wax0 wax1 wax2 wax3 d0x0
   ·exact _P fun z=>_2 5 z D K h.q.hr A B C un ut ue hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_5 3 z F K J h.q.ha A B C un ut ue cm hk lmu xmu g0x0 y d0x0
   ·exact _P fun z=>_3 3 z K h.q.hr A B C re un ut cm hk rv lmu xmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.b0;have B:=high.eq;have C:=h.cz;have D:=h.q.hc;have F:=h.q.hL;have J:=h.q.hX;have K:=h.q.hv.1;have V:=h.q.hi;have W:=h.so;have d:=h.pay.pole.1;have f:=h.q.he.1;have g:=h.q.he.2;have j:=h.q.hv.2;have l:=h.q.ha;have o:=high.w2;have t:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _0 0 K j l A W hg hw B wax0
   ·exact _0 1 K j l A W hg hw B wax0
   ·exact _P fun z=>_3 4 z D J K j A W C un ut hg ie la B wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·exact _11 0 g K j l A W hg B wax0 d0x0
    ·rcases step53 k (8) with d1x0|d1x0
     ·exact _P fun z=>_2 6 z D F J K A W C un ut ie g0x0 wax0 wax1 d0x0 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (14) with d3x0|d3x0
       ·exact _15 0 l hg B wax0 d1x0 d3x0
       ·exact _P fun z=>_2 7 z D F J g V A C un ut g0x0 wax0 wax1 d1x0 d2x0 d3x0
      ·exact _P fun z=>_3 5 z D F J g V A W C d hg B wax0 wax1 d2x0 d2x1 d2x5
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·exact _11 1 g K j l A W hg B wax0 d0x0
    ·rcases step53 r (12) with d1x0|d1x0
     ·exact _11 2 K l A W hg ie B wax0 d0x0 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (6) with d2x0|d2x0
      ·rcases step53 w (19) with d3x0|d3x0
       ·exact _P fun z=>_3 6 z D g V A C un ut av hg B wax0 wax1 wax2 wax3 d2x0 d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact _8 0 g K A W wax0 d2x0 d3x0 d4x0
        ·exact _P fun z=>_2 8 z D g j A W C un ut g0x0 wax0 wax1 wax2 wax3 d1x0 d4x0
      ·exact _P fun z=>_2 9 z D f V A W C un ut ie g0x0 wax0 wax1 wax2 wax3 d2x0
   ·rcases step53 r (10) with d0x0|d0x0
    ·exact _0 2 K j l A W hg B wax0 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
     ·rcases step53 w (21) with d2x0|d2x0
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact _11 3 g K l A hg la B wax0 d1x0 d3x0
       ·exact _P fun z=>_2 10 z D F g j A C un ut g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact _8 1 g K j A W wax0 d1x0 d2x0
     ·rcases step53 k (10) with d2x0|d2x0
      ·exact _P fun z=>_2 11 z D F K A W C un ut ie g0x0 wax0 wax1 wax2 d1x0 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact _P fun z=>_2 12 z D F f V A C un ut g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact _P fun z=>_3 7 z D F V A C d ie B g0x0 wax0 wax1 wax2 d1x0 d3x0 d3x1 d3x5
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·exact _P fun z=>_3 8 z D F J f V A C av lm B o g0x0 wax0 y7 d0x0 d1x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
       ·rcases step53 k (17) with d3x0|d3x0
        ·rcases step53 r (10) with d4x0|d4x0
         ·exact _8 2 K j l hg lm B d1x1 d4x0
         ·exact _P fun z=>_3 9 z D F J A C d ut B g0x0 wax0 y7 d0x0 d1x2 d2x0 d3x0 d4x0
        ·exact _P fun z=>_3 10 z D F J g V l A C d ut B g0x0 eq7 y7 d0x0 d3x0
       ·exact _P fun z=>_3 11 z D F J f V A C d ut B g0x0 wax0 y7 d0x0 d1x1 d2x0
      ·rcases step53 k (17) with d2x0|d2x0
       ·exact _0 3 g lm B g0x0 wax0 d0x0 d1x1 d2x0
       ·exact _P fun z=>_3 10 z D F J g V l A C d ut B g0x0 eq7 y7 d0x0 d2x0
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
       ·exact _0 4 K ay ie lm B d1x1 d2x0
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·exact _14 0 f K ya hg ie B wax0 d1x3 d2x0 d3x0 d4x0
         ·rcases step53 r (12) with d5x0|d5x0
          ·exact _P fun z=>_3 12 z D F J A C d ut ie lm B g0x0 wax0 y7 d0x0 d4x0 d5x0
          ·exact _P fun z=>_2 13 z D F J f V A C d ut t g0x0 wax0 y7 d0x0 d5x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·exact _10 1 f ya hg B d1x1 d2x0 d4x0
         ·rcases step53 r (12) with d5x0|d5x0
          ·exact _P fun z=>_3 12 z D F J A C d ut ie lm B g0x0 wax0 y7 d0x0 d4x0 d5x0
          ·exact _P fun z=>_2 13 z D F J f V A C d ut t g0x0 wax0 y7 d0x0 d5x0
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
       ·exact _0 4 K ay ie lm B d1x1 d2x0
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·exact _14 0 f K ya hg ie B wax0 d1x3 d2x0 d3x0 d4x0
         ·rcases step53 r (12) with d5x0|d5x0
          ·exact _P fun z=>_3 12 z D F J A C d ut ie lm B g0x0 wax0 y7 d0x0 d4x0 d5x0
          ·exact _P fun z=>_2 13 z D F J f V A C d ut t g0x0 wax0 y7 d0x0 d5x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·exact _10 1 f ya hg B d1x1 d2x0 d4x0
         ·rcases step53 r (12) with d5x0|d5x0
          ·exact _P fun z=>_3 12 z D F J A C d ut ie lm B g0x0 wax0 y7 d0x0 d4x0 d5x0
          ·exact _P fun z=>_2 13 z D F J f V A C d ut t g0x0 wax0 y7 d0x0 d5x0
     ·exact _P fun z=>_3 13 z D F J g V A C d B o g0x0 wax0 y7 d0x0 d0x1 d0x5
    ·exact _P fun z=>_3 14 z D F J V A C un ut ie lm B o t g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_3 15 z F J f V K A W C un ut lm la o g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact _P fun z=>_3 16 z F J K j A W C un ut ie la B g0x0 g0x1 y d0x0
   ·exact _P fun z=>_3 17 z f K A W C un ut ie lm la g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact _P fun z=>_3 18 z F J V A C un ut ie lm B o t g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_3 19 z F J f V K A W C un ut cm lm la o g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s6_joint_01
section ProofsLedger65_s6_big_01
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s6_big_01:MixRules62 .skip 16 ⟨100004,100004,-93739,31592,45761,-77343,-25809,1357,3219,4,0,87316,-17404,4,1335,1795,743⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.hi;have C:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact _P fun z=>_3 20 z A B C h.b0 h.so h.cz un ut yn ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact _P fun z=>_3 21 z A h.q.hL h.q.hX B C h.q.hr h.cz re un ut yn erz z0x0 z0x1
  ·exact _P fun z=>_3 22 z A h.q.hL h.q.hX B C h.q.hr h.cz re un ut yn erz z0x0 z0x1
  ·exact _P fun z=>_3 23 z A h.q.hL h.q.hX B C h.q.hr h.cz re un ut yn erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (1) with d0x0|d0x0
   ·exact _10 0 C ez kwz z0x0 d0x0
   ·exact _P fun z=>_3 24 z A h.q.hL h.q.hX h.q.he.2 B h.b0 h.so h.cz un ut yn ez kwz z0x1 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hL;have B:=h.q.hX;have C:=h.q.he.2;have D:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact _P fun z=>_5 4 z A B C D h.q.hK h.b0 h.so h.cz un ut uv yn cm gr her z0x1
  ·exact _P fun z=>_5 5 z A B C D h.b0 h.so h.cz un ut uv yn cm gr her z0x0 z0x1
  ·exact _P fun z=>_5 6 z A B C D h.b0 h.so h.cz un ut uv yn cm gr her z0x0 z0x2
  ·exact _P fun z=>_5 7 z A B C D h.cz un ut uv yn cm gr her hw z0x0 z0x2
  ·exact _P fun z=>_5 8 z A B C D h.cz un ut uv yn cm gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.cz;have C:=h.q.hi;have D:=h.b0;have F:=h.so;have J:=h.q.hc;have K:=h.q.hv.1;have V:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_9 0 z J A C K h.q.ha D F B un ut yn hg hk hL hX wax0 wax1 d0x0
    ·exact _P fun z=>_9 1 z J A C D F B un ut uv yn hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_9 2 z J A C K h.q.ha D F B un ut yn hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_9 3 z J A C D F B un ut uv yn hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases nu with d1x0|d1x0
     ·exact _P fun z=>_9 4 z J A C K h.q.ha D F B un ut yn hg hk wax0 wax1 wax2 wax3 d1x0
     ·exact _P fun z=>_9 5 z J A C D F B un ut yn hg hk wax0 wax1 wax2 wax3 d0x0 d1x0
    ·have vr:=hv d0x0
     rcases nu with d1x0|d1x0
     ·exact _P fun z=>_9 6 z J A C D F B V yn hg hk wax0 wax1 wax2 wax3 d0x0 d0x1 d0x5 d1x0
     ·exact _P fun z=>_9 7 z J A C D F B V yn hg hk wax0 wax1 wax2 wax3 d0x0 d0x5 d1x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact _P fun z=>_5 9 z J C h.q.hr B re un ut yn hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·rcases step53 k (0) with d3x0|d3x0
       ·exact _15 1 K D F d1x0 d2x0 d3x0
       ·exact _P fun z=>_5 10 z J A C B un ut yn hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d3x0
      ·exact _P fun z=>_5 11 z J A D F B re un ut yn hs g0x0 wax0 wax1 wax2 d0x0 d2x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact _12 0 A vr d1x0
     ·exact _P fun z=>_5 12 z J A C D F B V yn hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_9 8 z A C K h.q.ha D F B re un ut yn cm hk lmu xmu g0x0 y d0x0
   ·exact _P fun z=>_9 9 z A C D F B un ut ue yn cm hk rv lmu xmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=high.eq;have C:=h.cz;have D:=h.q.hL;have F:=h.q.hX;have J:=h.b0;have K:=h.so;have V:=h.q.hv.1;have W:=h.q.hi;have d:=h.q.hc;have f:=h.q.ha;have g:=h.q.hv.2;have j:=h.pay.pole.1;have l:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _0 0 V g f J K hg hw B wax0
   ·exact _0 1 V g f J K hg hw B wax0
   ·exact _P fun z=>_5 13 z d F A V J K C un ut yn hg ie la B wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·exact _11 0 A V g f J K hg B wax0 d0x0
    ·exact _P fun z=>_5 14 z d D F A V J K C un ut yn hg la B wax0 wax1 d0x0
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·exact _11 1 A V g f J K hg B wax0 d0x0
    ·rcases step53 w (19) with d1x0|d1x0
     ·exact _P fun z=>_5 15 z d A V f J C un ut yn hg la B wax0 wax1 wax2 wax3 d1x0
     ·exact _P fun z=>_5 16 z d A V J K C un ut yn g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0
   ·rcases step53 r (10) with d0x0|d0x0
    ·exact _0 2 V g f J K hg B wax0 d0x0
    ·rcases step53 w (21) with d1x0|d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·exact _11 4 A V f J hg la B wax0 d2x0 d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·exact _P fun z=>_5 17 z d D h.q.he.1 W C un ut yn g0x0 wax0 wax1 wax2 d1x0 d3x0 d4x0
        ·exact _P fun z=>_5 18 z d D W C j yn ie B g0x0 wax0 wax1 wax2 d3x0 d4x0 d4x1 d4x5
      ·exact _P fun z=>_5 19 z d D A g C un ut yn g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
     ·rcases step53 k (9) with d2x0|d2x0
      ·exact _15 2 V g J K d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·exact _18 0 A wax0 d1x0 d2x0 d3x0
       ·exact _P fun z=>_5 20 z d D A V J K C un ut ay B g0x0 wax0 wax1 wax2 d1x0 d3x0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·exact _P fun z=>_5 21 z d D F A W f C av yn lm B g0x0 wax0 y7 d0x0 d1x0
      ·rcases step53 k (17) with d2x0|d2x0
       ·exact _P fun z=>_5 22 z d D F f C j ut yn lm B g0x0 wax0 y7 d0x0 d1x2 d2x0
       ·exact _P fun z=>_5 23 z d D F A W f C j ut yn hg B eq7 y7 d0x0 d2x0
      ·rcases step53 k (17) with d2x0|d2x0
       ·exact _0 3 A lm B g0x0 wax0 d0x0 d1x1 d2x0
       ·exact _P fun z=>_5 23 z d D F A W f C j ut yn hg B eq7 y7 d0x0 d2x0
      ·exact _P fun z=>_5 24 z d D F A g C j ut ay lm B g0x0 wax0 y7 d0x0 d1x1
      ·exact _P fun z=>_5 24 z d D F A g C j ut ay lm B g0x0 wax0 y7 d0x0 d1x1
     ·exact _P fun z=>_5 25 z d D F A W C j yn B l g0x0 wax0 y7 d0x0 d0x1 d0x5
    ·exact _P fun z=>_5 26 z d D F A W C un ut ay lm B l high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact _P fun z=>_5 27 z D F A V g J K C un ut yn la B g0x0 g0x1 y d1x0
    ·exact _P fun z=>_5 28 z F A V g J K C un ut yn la B g0x0 g0x1 y d1x0 d1x1
    ·rcases step53 r (21) with d2x0|d2x0
     ·exact _P fun z=>_5 29 z D F A V f C un ut yn lm l g0x0 g0x1 y d1x0 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·exact _12 1 A d2x0 d3x0
      ·exact _P fun z=>_5 30 z D F A W C un ut ay B high.w5 g0x0 g0x1 y d0x0 d1x0 d3x0
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact _P fun z=>_5 31 z D F A W J K C j yn B g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
    ·exact _P fun z=>_6 0 z F A W J K C j yn B g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0 d1x1
    ·exact _P fun z=>_6 1 z D F A W C j yn B l g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·exact _P fun z=>_6 2 z D F A V g J K C un ut yn la B g0x0 g0x1 y d1x0
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exact _10 2 A V g f lm g0x0 d2x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d3x0|d3x0
      ·exact _P fun z=>_6 3 z W J K C un ut ay B g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2 d2x0 d3x0
      ·rcases step53 k (32) with d4x0|d4x0
       ·exact _P fun z=>_6 4 z A V J K C un ut g0x0 g0x1 y d1x0 d1x1 d1x2 d2x0 d3x0 d4x0
       ·exact _P fun z=>_6 5 z A W C un ut ya B g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2 d3x0 d4x0
    ·exact _P fun z=>_6 6 z D F A W f C un ut yn lm B g0x0 g0x1 y d0x0 d1x0
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·exact _P fun z=>_6 7 z D F A W J K C j yn B g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
    ·exact _P fun z=>_6 8 z A W C j yn B l g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0 d1x1 d1x2
    ·exact _P fun z=>_6 9 z D F A W C j yn B l g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_6 10 z D F A W J K C un ut yn cm lm la B l g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s6_big_01
section ProofsEarlySkip70
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem earlyPrice70at138:MixRules62 .skip 16 ⟨29009684881,9504843941,-18409402256,5148463509,6732603666,-9398949219,-4356385431,0,1386122637,11775164454,0,50000006000,-2772239274,100,99008760,198017520,198017520⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact _P fun z=>_13 5 z A h.q.hi B h.bi h.so h.cz un ut ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact _P fun z=>_13 6 z A h.q.hL h.q.hX h.q.he.1 B h.q.hv.2 h.q.hr h.bi h.cz un ut erz z0x0 z0x1
  ·exact _P fun z=>_13 7 z A h.q.hL h.q.hX h.q.he.1 B h.q.hv.2 h.q.hr h.bi h.cz un ut erz z0x0 z0x1
  ·exact _P fun z=>_13 8 z A h.q.hL h.q.hX h.q.he.1 B h.q.hv.2 h.q.hr h.bi h.cz un ut erz z0x0 z0x1
  ·exact _P fun z=>_13 9 z A h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.bi;have B:=h.cz;have C:=h.q.hL;have D:=h.q.hX;have F:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_2 14 z C D h.q.hv.2 h.q.hK A h.so B un ut uv cm hg ie z0x1 d0x0
   ·exact _P fun z=>_3 25 z C D h.q.he.1 h.q.ha h.b0 A h.so B un ut av cm hg z0x0 z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·exact _P fun z=>_2 15 z C F A h.so B un ut cm hg ie gr her z0x0 z0x1 d0x0
   ·exact _P fun z=>_2 16 z C D F A h.so B un ut uv cm ie gr z0x0 z0x1 d0x0
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact _16 0 z0x0 d0x0
   ·exact _P fun z=>_2 17 z D F A h.so B un ut cm ie ef gr her z0x0 z0x2 d0x1
   ·exact _P fun z=>_2 18 z C D F A B un ut uv cm ie gr her hw z0x2 d0x0
  ·exact _P fun z=>_2 19 z C D F A B un ut uv cm ie gr her hw z0x0 z0x2
  ·exact _P fun z=>_2 20 z C D F A B un ut uv cm ie gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.bi;have B:=h.so;have C:=h.cz;have D:=h.q.hc;have F:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_6 11 z D F h.q.ha h.b0 A B C un ut av hg hk hL hX wax0 wax1 d0x0
    ·exact _P fun z=>_3 26 z D h.q.hv.2 A B C un ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_6 12 z D F h.q.ha h.b0 A B C un ut av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_3 27 z D h.q.hv.2 A B C un ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_6 13 z D F h.q.ha h.b0 A B C un ut av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_3 28 z D h.q.hv.2 A B C un ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact _P fun z=>_2 21 z D F h.q.hi h.q.hs A B C un ut hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_6 14 z F h.q.hi h.q.ha A B C un ut cm ie hs hX lmu xmu g0x0 y d0x0
   ·exact _P fun z=>_3 29 z F h.q.hr h.b0 A B C un ut cm hs rv lmu xmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.cz;have C:=h.bi;have D:=h.q.hL;have F:=h.q.hc;have J:=h.q.hX;have K:=h.q.hv.1;have V:=h.q.he.1;have W:=h.pay.pole.1;have d:=h.so;have f:=h.q.hi;have g:=h.q.hv.2;have j:=h.q.ha;have l:=h.b0;have o:=high.w2;have t:=high.w5;have x:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _0 0 K g j l d hg hw A wax0
   ·exact _0 1 K g j l d hg hw A wax0
   ·exact _P fun z=>_3 30 z F J x K d B un ut hg ie la hw A wax0 wax1 wax2
   ·rcases step53 r (14) with d0x0|d0x0
    ·exact _P fun z=>_3 31 z F D J K j d B un ut hg ie la A wax0 wax1 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
      ·exact _P fun z=>_7 0 z F D J K C d B un ut hg la A wax0 wax1 d0x0 d2x0
      ·exact _P fun z=>_2 22 z F D J V f C d B un ut g0x0 wax0 wax1 d1x0 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
      ·exact _10 3 x hg A wax0 d1x1 d1x3 d2x0
      ·exact _8 3 f ie hw A g0x0 d1x0 d1x1 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·exact _P fun z=>_7 1 z F K j C B un ut hg ie la A wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_2 23 z F V l C d B un ut ie g0x0 wax0 wax1 wax2 wax3 d0x0
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·exact _P fun z=>_7 2 z F D K j C B un ut hg ie la A wax0 wax1 wax2 d0x0
    ·rcases h.highCash64 high with ⟨d1x0,d1x1⟩|d1x0|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
     ·exact _P fun z=>_7 3 z F D V f C d B av ie A g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact _P fun z=>_7 4 z F D V l C B un ut ie A g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
      ·exact _12 2 ay d1x1 d2x0
      ·rcases step53 r (12) with d3x0|d3x0
       ·exact _11 5 K l d hg ie A wax0 d0x0 d1x1 d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·exact _P fun z=>_2 24 z F D V f C d B W ut g0x0 wax0 wax1 wax2 d3x0 d4x0
        ·exact _17 0 d1x1 d4x1
     ·exact _P fun z=>_7 5 z F D x l C d B W ut hg A wax0 wax1 wax2 d0x0 d1x2
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·exact _P fun z=>_7 6 z F D J V C B av ie lm A o g0x0 wax0 y7 d0x0 d1x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
       ·rcases step53 r (10) with d3x0|d3x0
        ·exact _8 2 K g j hg lm A d1x1 d3x0
        ·exact _P fun z=>_7 7 z F D J C B W ut A g0x0 wax0 y7 d0x0 d1x1 d1x2 d2x0 d3x0
       ·exact _P fun z=>_7 8 z F D J V f C B W ut A g0x0 wax0 y7 d0x0 d1x1 d2x0
      ·rcases step53 k (17) with d2x0|d2x0
       ·exact _0 3 x lm A g0x0 wax0 d0x0 d1x1 d2x0
       ·exact _P fun z=>_6 15 z F D J f C B W ut yn ya hg A eq7 y7 d0x0 d1x2 d2x0
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
       ·exact _0 4 K ay ie lm A d1x1 d2x0
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·exact _14 0 V K ya hg ie A wax0 d1x3 d2x0 d3x0 d4x0
         ·rcases step53 r (12) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·exact _8 4 K ie lm A g0x0 d4x0 d5x0 d6x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·exact _0 5 x K g ya lm A d2x0 d4x0 d7x0
            ·exact _12 3 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (6) with d6x0|d6x0
           ·exact _P fun z=>_2 25 z F D J g C B W ut t g0x0 wax0 y7 d0x0 d5x0 d6x0
           ·exact _P fun z=>_2 26 z F D J V C B W ut ie t g0x0 wax0 y7 d0x0 d6x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·exact _10 1 V ya hg A d1x1 d2x0 d4x0
         ·rcases step53 r (12) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·exact _8 4 K ie lm A g0x0 d4x0 d5x0 d6x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·exact _0 5 x K g ya lm A d2x0 d4x0 d7x0
            ·exact _12 3 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (6) with d6x0|d6x0
           ·exact _P fun z=>_2 27 z F D J g C B W ut t g0x0 eq7 y7 d0x0 d5x0 d6x0
           ·exact _P fun z=>_2 26 z F D J V C B W ut ie t g0x0 wax0 y7 d0x0 d6x0
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
       ·exact _0 4 K ay ie lm A d1x1 d2x0
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·exact _14 0 V K ya hg ie A wax0 d1x3 d2x0 d3x0 d4x0
         ·rcases step53 r (12) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·exact _8 4 K ie lm A g0x0 d4x0 d5x0 d6x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·exact _0 5 x K g ya lm A d2x0 d4x0 d7x0
            ·exact _12 3 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (6) with d6x0|d6x0
           ·exact _P fun z=>_2 25 z F D J g C B W ut t g0x0 wax0 y7 d0x0 d5x0 d6x0
           ·exact _P fun z=>_2 26 z F D J V C B W ut ie t g0x0 wax0 y7 d0x0 d6x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·exact _10 1 V ya hg A d1x1 d2x0 d4x0
         ·rcases step53 r (12) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·exact _8 4 K ie lm A g0x0 d4x0 d5x0 d6x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·exact _0 5 x K g ya lm A d2x0 d4x0 d7x0
            ·exact _12 3 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (6) with d6x0|d6x0
           ·exact _P fun z=>_2 27 z F D J g C B W ut t g0x0 eq7 y7 d0x0 d5x0 d6x0
           ·exact _P fun z=>_2 26 z F D J V C B W ut ie t g0x0 wax0 y7 d0x0 d6x0
     ·exact _P fun z=>_7 9 z F D J f C B W ie A o g0x0 wax0 y7 d0x0 d0x1 d0x5
    ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·exact _P fun z=>_7 10 z F D J V C B av ie lm A o g0x0 wax1 ge8 d0x0 d1x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
       ·exact _P fun z=>_7 11 z F D J K C B W ut ie lm A o g0x0 wax1 ge8 d2x0
       ·exact _P fun z=>_7 12 z F D J V f C B W ut A g0x0 wax1 ge8 d0x0 d1x1 d2x0
      ·exact _P fun z=>_7 13 z F D J f j C B W ut lm A g0x0 wax1 ge8 d0x0 d1x1
      ·exact _P fun z=>_7 14 z F D J V C B W ut ie lm A g0x0 wax1 ge8 d0x0 d1x1
      ·exact _P fun z=>_7 14 z F D J V C B W ut ie lm A g0x0 wax1 ge8 d0x0 d1x1
     ·exact _P fun z=>_7 15 z F D J f C B W ie A o g0x0 wax1 ge8 d0x0 d0x1 d0x5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_7 16 z D J V K j l C d B un ut A o g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact _P fun z=>_7 17 z D J V j l C d B un ut av A g0x0 g0x1 y d0x0
   ·exact _P fun z=>_7 18 z V j l C d B un ut lm o g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact _P fun z=>_7 19 z D J f C B un ut ie lm A o t g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_7 20 z D J V f C d B un ut cm lm la A o g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsEarlySkip70
section ProofsLedger65_s6_range_01
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s6_range_01:MixRules62 .skip 16 ⟨100004,100004,-194473,54170,70837,25004,-45830,4,14587,4,0,137496,-29163,3,1045,2085,2081⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact _P fun z=>_7 21 z A B h.q.hi h.q.hr h.b0 h.so h.cz un ut yn ezr z0x0 z0x1 z0x2 z0x3
  ·exact _P fun z=>_7 22 z A h.q.hL h.q.hX B h.q.hi h.q.hv.1 h.q.hr h.cz un ut yn erz z0x0 z0x1
  ·exact _P fun z=>_7 23 z A h.q.hL h.q.hX B h.q.hi h.q.hv.1 h.q.hr h.cz un ut yn erz z0x0 z0x1
  ·exact _P fun z=>_7 24 z A h.q.hL h.q.hX B h.q.hi h.q.hv.1 h.q.hr h.cz un ut yn erz z0x0 z0x1
  ·exact _P fun z=>_7 25 z A h.q.hL h.q.hX B h.q.hv.2 h.q.hK h.cz un ut yn kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.cz;have B:=h.q.hL;have C:=h.q.hX;have D:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_6 16 z B C h.q.he.2 h.q.hK h.b0 h.so A un ut uv yn cm hg ie z0x1 d0x0
   ·exact _P fun z=>_6 17 z B C h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so A un ut yn cm hg ie z0x0 z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·exact _P fun z=>_6 18 z B D h.b0 h.so A un ut yn cm hg ie gr her z0x0 z0x1 d0x0
   ·exact _P fun z=>_6 19 z B C D h.b0 h.so A un ut uv yn cm ie gr z0x0 z0x1 d0x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact _16 0 z0x0 d0x0
   ·exact _P fun z=>_6 20 z C D h.b0 h.so A un ut yn cm ie ef gr her z0x0 z0x2 d0x1
   ·exact _P fun z=>_6 21 z B C D A un ut uv yn cm ie gr her hw z0x2 d0x0
  ·exact _P fun z=>_6 22 z B C D A un ut uv yn cm ie gr her hw z0x0 z0x2
  ·exact _P fun z=>_6 23 z B C D A un ut uv yn cm ie gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.b0;have B:=h.so;have C:=h.cz;have D:=h.q.hc;have F:=h.q.he.2;have J:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_9 10 z D F J h.q.ha A B C un ut yn hg ie hs hL hX wax0 wax1 d0x0
    ·exact _P fun z=>_9 11 z D F A B C un ut uv yn hg ie hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_9 12 z D F J h.q.ha A B C un ut yn hg ie hs wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_9 13 z D F A B C un ut uv yn hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_9 14 z D F J h.q.ha A B C un ut yn hg ie hs wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_9 15 z D F A B C un ut uv yn hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·exact _P fun z=>_6 24 z D h.q.he.1 h.q.hi h.q.hr A B C un ut yn hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_9 16 z J h.q.hv.2 h.q.ha A B C un ut yn cm ie hs hL lmu xmu g0x0 y d0x0
   ·exact _P fun z=>_9 17 z h.q.he.1 h.q.hK A B C un ut yn cm ie hs rv lmu xmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.cz;have C:=h.q.hv.1;have D:=h.q.hc;have F:=h.q.hL;have J:=h.q.hX;have K:=h.b0;have V:=h.pay.pole.1;have W:=h.so;have d:=h.q.hi;have f:=h.q.he.1;have g:=h.q.ha;have j:=h.q.he.2;have l:=h.q.hv.2;have o:=high.w2;have t:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _0 0 C l g K W hg hw A wax0
   ·exact _0 1 C l g K W hg hw A wax0
   ·rcases step53 r (15) with d0x0|d0x0
    ·exact _0 6 C l g K W hg A wax0 d0x0
    ·exact _P fun z=>_6 25 z D J l K W B un ut yn ie hw g0x0 wax0 wax1 wax2 d0x0
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·exact _11 0 j C l g K W hg A wax0 d0x0
    ·rcases step53 k (8) with d1x0|d1x0
     ·exact _P fun z=>_6 26 z D F J C K W B un ut ay ie A g0x0 wax0 wax1 d0x0 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (14) with d3x0|d3x0
       ·exact _15 0 g hg A wax0 d1x0 d3x0
       ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
        ·exact _P fun z=>_6 27 z D F J d B un ut yn g0x0 wax0 wax1 d1x0 d2x0 d3x0 d4x0
        ·exact _P fun z=>_6 28 z D F J f d K W B un ut ay A g0x0 wax0 wax1 d2x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
       ·exact _10 3 j hg A wax0 d2x1 d2x3 d3x0
       ·exact _8 3 d ie hw A g0x0 d2x0 d2x1 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·exact _11 1 j C l g K W hg A wax0 d0x0
    ·rcases step53 r (12) with d1x0|d1x0
     ·exact _11 2 C g K W hg ie A wax0 d0x0 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (6) with d3x0|d3x0
       ·rcases step53 w (19) with d4x0|d4x0
        ·exact _P fun z=>_6 29 z D d B un ut yn g0x0 wax0 wax1 wax2 wax3 d1x0 d2x0 d3x0 d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·exact _8 0 j C K W wax0 d3x0 d4x0 d5x0
         ·rcases step53 k (8) with d6x0|d6x0
          ·exact _10 4 C l K W wax0 d1x0 d6x0
          ·exact _P fun z=>_6 30 z D B un ut yn g0x0 wax0 wax1 wax2 wax3 d1x0 d2x0 d3x0 d5x0 d6x0
       ·exact _P fun z=>_6 31 z D f d K W B un ut ay A g0x0 wax0 wax1 wax2 wax3 d2x0 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (6) with d3x0|d3x0
       ·exact _10 5 j hg A wax0 d2x1 d2x3 d3x0
       ·exact _P fun z=>_1 0 z D d B V yn ie A g0x0 wax0 wax1 wax2 wax3 d2x0 d2x1 d2x5 d3x0
   ·rcases step53 r (10) with d0x0|d0x0
    ·exact _0 2 C l g K W hg A wax0 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 w (21) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact _11 3 j C g K hg la A wax0 d1x0 d4x0
        ·exact _P fun z=>_1 1 z D F B un ut yn g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0 d4x0
       ·exact _8 1 j C l K W wax0 d1x0 d3x0
      ·exact _10 6 j hg A wax0 d1x0 d2x1 d2x3
     ·rcases step53 k (10) with d2x0|d2x0
      ·exact _P fun z=>_1 2 z D F C K W B un ut ay ie A g0x0 wax0 wax1 wax2 d1x0 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact _P fun z=>_1 3 z D F f d B un ut yn g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact _P fun z=>_1 4 z D F d B V yn ie A g0x0 wax0 wax1 wax2 d1x0 d3x0 d3x1 d3x5
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·exact _P fun z=>_1 5 z D F J f B av yn ie lm A o g0x0 wax0 y7 d0x0 d1x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
       ·rcases step53 r (10) with d3x0|d3x0
        ·exact _8 2 C l g hg lm A d1x1 d3x0
        ·exact _P fun z=>_1 6 z F J g B V ut yn cm A g0x0 wax0 y7 d0x0 d1x2 d2x0 d3x0
       ·exact _P fun z=>_1 7 z D F J f d B V ut ay A g0x0 wax0 y7 d0x0 d1x1 d2x0
      ·rcases step53 k (17) with d2x0|d2x0
       ·exact _0 3 j lm A g0x0 wax0 d0x0 d1x1 d2x0
       ·exact _P fun z=>_1 8 z D F J j d B V ut yn hg A eq7 y7 d0x0 d1x2 d2x0
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
       ·exact _0 4 C ay ie lm A d1x1 d2x0
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·exact _14 0 f C ya hg ie A wax0 d1x3 d2x0 d3x0 d4x0
         ·rcases step53 r (12) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·exact _8 4 C ie lm A g0x0 d4x0 d5x0 d6x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·exact _0 5 j C l ya lm A d2x0 d4x0 d7x0
            ·exact _12 3 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (6) with d6x0|d6x0
           ·exact _P fun z=>_1 9 z D F J B V ut ay A t g0x0 wax0 y7 d0x0 d1x2 d5x0 d6x0
           ·exact _P fun z=>_1 10 z D F J f d B V ut ay A t g0x0 wax0 y7 d0x0 d6x0
        ·rcases step53 r (11) with d4x0|d4x0
         ·exact _8 5 C l ya hg ie lm d2x0 d4x0
         ·rcases step53 k (17) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·exact _0 7 C ie lm A g0x0 wax0 d5x0 d6x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·exact _12 4 j d4x0 d7x0
            ·exact _P fun z=>_1 11 z D F J B V ut ay A t g0x0 wax0 y7 d0x0 d1x2 d6x0 d7x0
          ·exact _P fun z=>_1 12 z D F J f d B V ut ay hg A eq7 y7 d0x0 d1x1 d5x0
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
       ·exact _0 4 C ay ie lm A d1x1 d2x0
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·exact _14 0 f C ya hg ie A wax0 d1x3 d2x0 d3x0 d4x0
         ·rcases step53 r (12) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·exact _8 4 C ie lm A g0x0 d4x0 d5x0 d6x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·exact _0 5 j C l ya lm A d2x0 d4x0 d7x0
            ·exact _12 3 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (6) with d6x0|d6x0
           ·exact _P fun z=>_1 9 z D F J B V ut ay A t g0x0 wax0 y7 d0x0 d1x2 d5x0 d6x0
           ·exact _P fun z=>_1 10 z D F J f d B V ut ay A t g0x0 wax0 y7 d0x0 d6x0
        ·rcases step53 r (11) with d4x0|d4x0
         ·exact _8 5 C l ya hg ie lm d2x0 d4x0
         ·rcases step53 k (17) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·exact _0 7 C ie lm A g0x0 wax0 d5x0 d6x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·exact _12 4 j d4x0 d7x0
            ·exact _P fun z=>_1 11 z D F J B V ut ay A t g0x0 wax0 y7 d0x0 d1x2 d6x0 d7x0
          ·exact _P fun z=>_1 12 z D F J f d B V ut ay hg A eq7 y7 d0x0 d1x1 d5x0
     ·exact _P fun z=>_1 13 z D F J d B V yn ie A o g0x0 wax0 y7 d0x0 d0x1 d0x5
    ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·exact _P fun z=>_1 14 z D F J f B av yn ie lm A o g0x0 wax1 ge8 d0x0 d1x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
       ·exact _P fun z=>_1 15 z D F J C g B V ut yn lm A o g0x0 wax1 ge8 d2x0
       ·exact _P fun z=>_1 16 z D F J f d B V ut ay A g0x0 wax1 ge8 d0x0 d1x1 d2x0
      ·exact _P fun z=>_1 17 z D F J d g B V ut yn lm A g0x0 wax1 ge8 d0x0 d1x1
      ·exact _P fun z=>_1 18 z D F J f B V ut ay ie lm A g0x0 wax1 ge8 d0x0 d1x1
      ·exact _P fun z=>_1 18 z D F J f B V ut ay ie lm A g0x0 wax1 ge8 d0x0 d1x1
     ·exact _P fun z=>_1 19 z D F J d B V yn ie A o g0x0 wax1 ge8 d0x0 d0x1 d0x5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_1 20 z F J f C g K W B un ut yn ie lm o g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact _P fun z=>_1 21 z F J j C g K W B un ut yn ie A g0x0 g0x1 y d0x0
   ·exact _P fun z=>_1 22 z f C g K W B un ut yn ie lm o g0x0 g0x1 y d0x1 d0x2
   ·exact _P fun z=>_1 23 z F J d B un ut ay ie lm A o t g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_1 24 z F J f C g K W B un ut yn cm ie lm o g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s6_range_01
section ProofsLedger65_s6_high_01
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s6_high_01:MixRules62 .skip 16 ⟨100004,154080,-241506,52362,68400,20758,-47638,4,15805,4,0,131129,-24761,4,4,3128,1707⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact _P fun z=>_7 26 z A B h.q.hi h.q.hs h.b0 h.so h.cz un ut yn ezr z0x0 z0x1 z0x2 z0x3
  ·exact _P fun z=>_7 27 z A h.q.hL h.q.hX B h.q.hi h.q.hr h.b0 h.cz un ut yn ezr erz z0x0 z0x1
  ·exact _P fun z=>_7 28 z A h.q.hL h.q.hX B h.q.hi h.q.hr h.b0 h.cz un ut yn ezr erz z0x0 z0x1
  ·exact _P fun z=>_7 29 z A h.q.hL h.q.hX B h.q.hi h.q.hr h.b0 h.cz un ut yn ezr erz z0x0 z0x1
  ·exact _P fun z=>_7 30 z A h.q.hL h.q.hX B h.q.hv.2 h.b0 h.cz un ut uv yn kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.b0;have B:=h.cz;have C:=h.q.hX;have D:=h.q.hL;have F:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_1 25 z D C h.q.he.2 h.q.hK A h.so B un ut uv yn cm hg ie z0x1 d0x0
   ·exact _P fun z=>_1 26 z D C h.q.he.2 h.q.ha A h.so B un ut av yn cm hg ie z0x0 z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·exact _P fun z=>_1 27 z D F A h.so B un ut uv yn cm ie gr her z0x0 z0x1 d0x0
   ·exact _P fun z=>_1 28 z D C F A h.so B un ut uv yn cm ie gr z0x0 z0x1 d0x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact _16 0 z0x0 d0x0
   ·rcases hf with d1x0|d1x0
    ·exact _P fun z=>_1 29 z C h.q.he.2 A h.so B un ut uv yn cm hg ie z0x0 z0x2 d0x1 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact _P fun z=>_1 30 z C h.q.he.1 F A B un ut yn cm hg ef gr z0x0 z0x2 d0x1 d2x0
     ·rcases step53 r (17) with d3x0|d3x0
      ·exact _15 3 hg d0x0 d1x0 d2x1 d2x3 d3x0
      ·exact _P fun z=>_1 31 z C F A h.so B h.pay.pole.1 yn cm ie z0x0 z0x2 d0x1 d1x0 d2x0 d2x1 d2x5 d3x0
   ·exact _P fun z=>_4 0 z D C F A B un ut uv yn cm ie gr her hw z0x2 d0x0
  ·exact _P fun z=>_4 1 z D C F A B un ut uv yn cm ie gr her hw z0x0 z0x2
  ·exact _P fun z=>_4 2 z D C F A B un ut uv yn cm ie gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.b0;have B:=h.so;have C:=h.cz;have D:=h.q.hc;have F:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_9 18 z D F h.q.ha A B C un ut av yn hg ie hs hL hX wax0 wax1 d0x0
    ·exact _P fun z=>_9 19 z D F A B C un ut uv yn hg ie hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_9 20 z D F h.q.ha A B C un ut av yn hg ie hs wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_9 21 z D F A B C un ut uv yn hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_9 22 z D F h.q.ha A B C un ut av yn hg ie hs wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_9 23 z D F A B C un ut uv yn hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·exact _P fun z=>_4 3 z D h.q.hi h.q.hs A B C un ut yn ie hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_9 24 z h.q.hv.2 h.q.ha A B C un ut av yn cm ie hs hL hX xmu g0x0 y d0x0
   ·exact _P fun z=>_9 25 z h.q.hi A B C un ut uv yn cm ie hs rv lmu xmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.b0;have C:=h.cz;have D:=h.q.hv.1;have F:=h.q.hc;have J:=h.q.hL;have K:=h.q.hX;have V:=h.q.hi;have W:=h.so;have d:=h.q.hv.2;have f:=h.q.he.2;have g:=h.pay.pole.1;have j:=h.q.ha;have l:=h.q.he.1;have o:=high.w2;have t:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _0 0 D d j B W hg hw A wax0
   ·exact _0 1 D d j B W hg hw A wax0
   ·rcases step53 r (15) with d0x0|d0x0
    ·exact _0 6 D d j B W hg A wax0 d0x0
    ·exact _P fun z=>_4 4 z F K d B W C un ut yn ie hw g0x0 wax0 wax1 wax2 d0x0
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·exact _11 0 f D d j B W hg A wax0 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (8) with d2x0|d2x0
      ·exact _P fun z=>_4 5 z F J K D B W C un ut ay ie A g0x0 wax0 wax1 d0x0 d2x0
      ·rcases step53 r (14) with d3x0|d3x0
       ·exact _15 0 j hg A wax0 d2x0 d3x0
       ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
        ·exact _P fun z=>_4 6 z F J K V B C un ut yn g0x0 wax0 wax1 d1x0 d2x0 d3x0 d4x0
        ·exact _P fun z=>_4 7 z F J K l V B W C un ut ay A g0x0 wax0 wax1 d1x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
      ·exact _10 3 f hg A wax0 d1x1 d1x3 d2x0
      ·exact _8 3 V ie hw A g0x0 d1x0 d1x1 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·exact _11 1 f D d j B W hg A wax0 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (12) with d2x0|d2x0
      ·exact _11 2 D j B W hg ie A wax0 d0x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (6) with d3x0|d3x0
       ·rcases step53 w (19) with d4x0|d4x0
        ·exact _P fun z=>_4 8 z F V B C un ut yn g0x0 wax0 wax1 wax2 wax3 d1x0 d2x0 d3x0 d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·exact _8 0 f D B W wax0 d3x0 d4x0 d5x0
         ·rcases step53 k (8) with d6x0|d6x0
          ·exact _10 4 D d B W wax0 d2x0 d6x0
          ·exact _P fun z=>_4 9 z F B C un ut yn g0x0 wax0 wax1 wax2 wax3 d1x0 d2x0 d3x0 d5x0 d6x0
       ·exact _P fun z=>_4 10 z F l V B W C un ut ay A g0x0 wax0 wax1 wax2 wax3 d1x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (6) with d2x0|d2x0
      ·exact _10 5 f hg A wax0 d1x1 d1x3 d2x0
      ·exact _P fun z=>_4 11 z F V B C g yn ie A g0x0 wax0 wax1 wax2 wax3 d1x0 d1x1 d1x5 d2x0
   ·rcases step53 r (10) with d0x0|d0x0
    ·exact _0 2 D d j B W hg A wax0 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
      ·rcases step53 w (21) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact _11 3 f D j B hg la A wax0 d2x0 d4x0
        ·exact _P fun z=>_4 12 z F J B C un ut yn g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0 d4x0
       ·exact _8 1 f D d B W wax0 d2x0 d3x0
      ·rcases step53 k (10) with d3x0|d3x0
       ·exact _P fun z=>_4 13 z F J D B W C un ut ay ie A g0x0 wax0 wax1 wax2 d2x0 d3x0
       ·exact _P fun z=>_4 14 z F J l V B C un ut yn g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
     ·rcases step53 r (12) with d2x0|d2x0
      ·exact _15 4 hg A wax0 d1x1 d1x3 d2x0
      ·exact _P fun z=>_4 15 z F J V B C g yn ie A g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d2x0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·exact _P fun z=>_4 16 z F J K l B C av yn ie lm A o g0x0 wax0 y7 d0x0 d1x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
       ·rcases step53 r (10) with d3x0|d3x0
        ·exact _8 2 D d j hg lm A d1x1 d3x0
        ·exact _P fun z=>_4 17 z J K j B C g ut yn cm A g0x0 wax0 y7 d0x0 d1x2 d2x0 d3x0
       ·exact _P fun z=>_4 18 z F J K l V B C g ut ay A g0x0 wax0 y7 d0x0 d1x1 d2x0
      ·rcases step53 k (17) with d2x0|d2x0
       ·exact _0 3 f lm A g0x0 wax0 d0x0 d1x1 d2x0
       ·exact _P fun z=>_4 19 z F J K V j B C g ut yn hg A eq7 y7 d0x0 d1x2 d2x0
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
       ·exact _0 4 D ay ie lm A d1x1 d2x0
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·exact _14 0 l D ya hg ie A wax0 d1x3 d2x0 d3x0 d4x0
         ·rcases step53 r (12) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·exact _8 4 D ie lm A g0x0 d4x0 d5x0 d6x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·exact _0 5 f D d ya lm A d2x0 d4x0 d7x0
            ·exact _12 3 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (6) with d6x0|d6x0
           ·exact _P fun z=>_4 20 z F J K B C g ut ay A t g0x0 wax0 y7 d0x0 d1x2 d5x0 d6x0
           ·exact _P fun z=>_4 21 z F J K l V B C g ut ay A t g0x0 wax0 y7 d0x0 d6x0
        ·rcases step53 r (11) with d4x0|d4x0
         ·exact _8 5 D d ya hg ie lm d2x0 d4x0
         ·rcases step53 k (17) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·exact _0 7 D ie lm A g0x0 wax0 d5x0 d6x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·exact _12 4 f d4x0 d7x0
            ·exact _P fun z=>_4 22 z F J K B C g ut ay A t g0x0 wax0 y7 d0x0 d1x2 d6x0 d7x0
          ·exact _P fun z=>_4 23 z F J K l V B C g ut ay hg A eq7 y7 d0x0 d1x1 d5x0
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
       ·exact _0 4 D ay ie lm A d1x1 d2x0
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·exact _14 0 l D ya hg ie A wax0 d1x3 d2x0 d3x0 d4x0
         ·rcases step53 r (12) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·exact _8 4 D ie lm A g0x0 d4x0 d5x0 d6x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·exact _0 5 f D d ya lm A d2x0 d4x0 d7x0
            ·exact _12 3 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (6) with d6x0|d6x0
           ·exact _P fun z=>_4 20 z F J K B C g ut ay A t g0x0 wax0 y7 d0x0 d1x2 d5x0 d6x0
           ·exact _P fun z=>_4 21 z F J K l V B C g ut ay A t g0x0 wax0 y7 d0x0 d6x0
        ·rcases step53 r (11) with d4x0|d4x0
         ·exact _8 5 D d ya hg ie lm d2x0 d4x0
         ·rcases step53 k (17) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·exact _0 7 D ie lm A g0x0 wax0 d5x0 d6x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·exact _12 4 f d4x0 d7x0
            ·exact _P fun z=>_4 22 z F J K B C g ut ay A t g0x0 wax0 y7 d0x0 d1x2 d6x0 d7x0
          ·exact _P fun z=>_4 23 z F J K l V B C g ut ay hg A eq7 y7 d0x0 d1x1 d5x0
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·exact _17 1 d0x4 d1x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
       ·exact _8 6 f d hg A o d0x0 d0x1 d2x0
       ·exact _P fun z=>_4 24 z F J K V B C g yn ie A g0x0 wax0 y7 d0x0 d0x1 d0x5 d2x0
      ·exact _10 7 f V o d0x0 d0x1 d1x2
      ·exact _10 8 ie o d0x0 d0x1 d1x1
      ·exact _10 8 ie o d0x0 d0x1 d1x1
    ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·exact _P fun z=>_4 25 z F J K l V B C un ut yn lm A o g0x0 wax1 ge8 d0x0
     ·exact _P fun z=>_4 26 z F J K V B C g yn ie A o g0x0 wax1 ge8 d0x0 d0x1 d0x5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_4 27 z J K V B W C un ut yn ie lm la A o g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact _P fun z=>_4 28 z J K f D B W C un ut yn ie la A g0x0 g0x1 y d0x0
   ·exact _P fun z=>_4 29 z V B W C un ut yn ie lm la o g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact _P fun z=>_4 30 z J K V B C un ut uv ay ie A o t g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_4 31 z J K V B W C un ut av yn cm ie lm A o g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s6_high_01

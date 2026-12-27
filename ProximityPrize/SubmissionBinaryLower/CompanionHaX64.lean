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
namespace _FC_CompanionHaX64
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
def dh:=s v3 v4
def jR:=a dh v7
def bH:=s v0 v1
def bo:=s v4 v5
def g2:=s v7 v5
def qx:=a (a (a (a (a (a (a (m 43166142909 bH) (m 15793429186 v1)) (m (-21165737236) v2)) (m 7905994172 v3)) (m 5950377656 bo)) (m (-9982261912) v6)) (m (-7887432214) g2)) (m 1918493000 v8)
def qy:=a (a (m 11569623253 bH) (m 784813127 v1)) (m (-10210967464) v2)
def ac:=m 4 jR
def dI:=m 2 v0
def dJ:=s (a (m 3 v6) v2) dI
def qz:=a (a (a (a (a (a (a (m 150000450 bH) (m 11728999 v1)) (m 29228822 v2)) (m 18326214 v3)) (m 10995958 bo)) (m (-17592923) v6)) (m (-16859933) g2)) (m 4398293 v8)
def qA:=a (a (a (a (a (a (m 11601606892 bH) (m 799835369 v1)) (m (-10142051567) v2)) (m 2363861577 v3)) (m 2707166106 bo)) (m (-5071027283) v6)) (m (-1031705035) g2)
def ah:=s v4 v6
def d1:=m 2 v4
def gM:=a (a (s d1 v7) z1) v6
def qB:=a (a (a (a (a (a (m 34805262 bH) (m 2399847 v1)) (m (-30426064) v2)) (m 7450674 v3)) (m 7762958 bo)) (m 17529310 v6)) (m (-4931132) g2)
def aT:=m 2 (k 64)
def qC:=m (-5105485232) v6
def qD:=a (a (a (a (a qy (m 2498004044 v3)) (m 2607481588 bo)) qC) (m (-1797455892) g2)) (m 316535647 v8)
def qE:=a (a (a (a (a qy (m 2379629865 v3)) (m 2725855767 bo)) qC) (m (-986428309) g2)) (m 884747110 v8)
def dK:=m 50000000200 v9
def bp:=m 3 (k 64)
def bq:=m 2 v10
def g3:=m 4 v2
def ft:=m 2 v3
def hK:=s ft v7
def hL:=m 3 v0
def jS:=s (s (a hK hL) g3) v1
def dL:=a z0 z1
def dM:=m (-2) (k 64)
def di:=s v2 v3
def aN:=m 2 jR
def ba:=m 2 v7
def fu:=m 4 v10
def hM:=a v4 v0
def hN:=s fu (m 2 hM)
def fv:=m (-6) (k 64)
def dN:=s v11 v12
def fw:=a (k 2) z1
def dO:=m 2 v2
def jT:=a (s g3 hL) v1
def hO:=m 2 (a (k 21) z1)
def fx:=n (k 64)
def gN:=s v14 v15
def hP:=m 5000000000 v9
def g4:=s v15 v16
def fy:=m 2 v5
def dP:=m 2 z0
def jU:=a (a (s dO v4) z1) v3
def gO:=m 6 (k 64)
def jV:=s (a (m 3 v4) v1) dI
def qF:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v12) v6)
def jW:=a di v5
def hQ:=m 4 jW
def qG:=m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)
def jX:=m 2 (s (m 3 v4) bq)
def fz:=m 2 dL
def jY:=m 2 (a (k 11) z1)
def hR:=m 4 (k 64)
def g5:=m 2 v6
def hS:=m 7 (k 64)
def hT:=a (k 4) z1
def qH:=m 4 (s (s (a v15 bq) v7) v4)
def jZ:=a (s d1 v7) v6
def gP:=a z1 z1
def qI:=m 4 (s (s (a v14 bq) v7) v4)
def hU:=s v10 v11
def hV:=s v13 v14
def l0:=a v2 (m 3 v5)
def gQ:=m 5 v0
def gR:=m 2 z1
def hW:=m 2 v9
def l1:=a (n z1) z1
def qJ:=a qx (m 1498204654 v6)
def hX:=s v6 v7
def hY:=s v8 v9
def l2:=m 0 (k 64)
def l3:=m 2 (k 15)
def l4:=m 2 (k 21)
def qK:=s (a (m 3 v3) v1) dI
def l5:=m 32 (k 2)
def l6:=m 2 (k 2)
def qL:=m 2 (a (k 22) z1)
def qM:=m 2 (a (k 20) z1)
def qN:=m 2 (a (k 12) z1)
def l7:=s gM v11
def l8:=a v0 v2
def l9:=a v4 ba
def la:=a v3 v0
def lb:=a dh v5
def lc:=a v6 v1
def ld:=a v0 v1
def lf:=s dI v2
def lg:=a bH v3
def qO:=s (a gN hW) fy
def lh:=m 21 v0
def qP:=m 876791291 v8
def b:=L v1 v0
def d:=L z0 v5
def f:=L z0 v8
def g:=L fy v9
def h:=L z0 v11
def i:=L jT hK
def j:=L l8 v6
def l:=L z0 v2
def o:=L z0 v0
def q:=L z0 v9
def r:=L z0 v6
def t:=L (k 64) v10
def w:=L v2 z0
def x:=L fx v12
def y:=L z0 v12
def B:=L l8 z1
def C:=L v6 z1
def D:=E v10 (k 64)
def F:=L z0 v10
def K:=T (a (a qJ dK) (m 200 v10)) z0
def M:=L dM v13
def O:=L z0 gN
def V:=L z0 v1
def a0:=E v7 (s (a bq v11) v4)
def a1:=T (a (a (a (a (a (a (a (a qA (m 785945816 qO)) qP) (m 10914113949 v6)) dK) (m (-1909364036) v10)) (m 10 v11)) (m 112011354 v12)) (m 48710627 v13)) z0
def a3:=L (a (a v6 v0) v2) z1
def a4:=E jR z0
def a5:=L (s v10 (k 64)) v8
def a6:=E v7 (s (a bq v14) v4)
def a7:=T (a (a (a (a (a (a (a (a (a qB (m 2357837 (s (a g4 hW) fy))) (m 852111 v8)) (m 50 v6)) hP) (m (-3821275) v10)) (m 1085719 v11)) (m 248994 v12)) (m 89960 v13)) (m 425911 v14)) z0
def a8:=T (a (a (a (a (a (a (a qD (m 7402002839 v6)) dK) (m (-1103804826) v10)) (m 101663167 v11)) (m 18848923 v12)) (m 73186942 v13)) (m 134808085 v14)) z0
def a9:=L fx v11
def aa:=L v7 (s (a d1 v0) g3)
def ab:=T (a (a (a (a (a (a qE (m 6667260352 v6)) dK) (m (-1923385771) v10)) (m 10 v11)) (m 112201864 v12)) (m 49152617 v13)) z0
def ad:=E v7 (s (a bq v15) v4)
def ae:=E v3 (s v4 v7)
def af:=L z0 g4
def ag:=T (a (a (a qz (m 35185996 v6)) hP) (m 50 v10)) z0
def ai:=L (a v6 dO) (a (s v4 v7) v0)
def ak:=E v2 z1
def al:=L fv v14
def am:=L z0 v13
def ap:=L (m 5 v7) (a (a (s (a fu (m 4 v4)) g5) gQ) (k 2))
def aq:=L bq (m 3 v8)
def av:=L (a v2 v5) z1
def aw:=L ld z1
def ax:=E v10 bp
def az:=L z0 v15
def aA:=L l0 v14
def aB:=L z0 v4
def aC:=L v1 z0
def aD:=T (a (a (a (a (a (a (a qB (m 2357837 qO)) (m 852111 v8)) hP) (m 1085719 v10)) (m 248994 v11)) (m 89960 v12)) (m 425911 v13)) z0
def aI:=L aT v12
def aJ:=E ac gO
def aK:=L z0 v14
def aL:=T (a (a (a (a qE dK) (m 10 v10)) (m 112201864 v11)) (m 49152617 v12)) z0
def aO:=L (a (a v6 dO) fy) v4
def aP:=L (k 2) v9
def aQ:=L dM v12
def aR:=G jX (a (m 3 (s v11 v0)) v6)
def aU:=T (a (a (a (a (a qD dK) (m 101663167 v10)) (m 18848923 v11)) (m 73186942 v12)) (m 134808085 v13)) z0
def aV:=L dM v14
def aW:=L (m (-12) (k 64)) v13
def b1:=L v5 z0
def b2:=L (m 3 v7) (s (a d1 hL) g3)
def b3:=L v3 z1
def b4:=L (m 11 ac) v12
def bb:=E ac (m 5 (k 64))
def bc:=L hS ac
def bd:=L (m 64 fw) aN
def be:=T (a (a (a (a (a (a qA (m 785945816 (s (a hV hW) fy))) qP) dK) (m 10 v10)) (m 112011354 v11)) (m 48710627 v12)) z0
def bf:=L lc (a (a jS v14) v0)
def br:=L v6 v4
def bs:=L dO v4
def bt:=L lc (a (a jS v15) v0)
def bu:=E v8 v10
def bv:=E v10 (k 32)
def bI:=L fx v13
def bJ:=L hO ah
def bK:=L ac fx
def d2:=L v14 (a z1 gN)
def d3:=L aT v10
def d4:=E v4 (s (a fy v6) v2)
def d5:=L ld v4
def d6:=T (a qz hP) z0
def d7:=L (k 32) v10
def d8:=L v7 hM
def d9:=L (m 32 fw) aN
def da:=L z0 hV
def dj:=L (m (-3) (k 64)) v13
def dk:=G jX (a (m 3 (s v15 v0)) v6)
def dl:=L (k 2) dJ
def dm:=L ld v3
def dn:=E v6 (k 64)
def dp:=L (s v10 (k 32)) v8
def dq:=G jX (a (m 3 (s v14 v0)) v6)
def dQ:=L l1 v3
def dR:=L dL v4
def dS:=L l2 v13
def dT:=L fv v13
def dU:=L z0 (a (a v3 v7) v0)
def dV:=L dO la
def dW:=L (a fv (m 1 ac)) v13
def dX:=L l2 v14
def dY:=E v10 aT
def dZ:=L hR v8
def f0:=L (k 2) v11
def fA:=E ac aT
def fB:=L z0 v7
def fC:=E ac bp
def fD:=L qL ah
def fE:=L (k 64) v4
def fF:=G (m 2 (s (m 3 v2) d1)) (a (m 3 (s v5 v0)) v3)
def fG:=E v5 (s (a g5 v7) v3)
def fH:=L dJ l7
def fI:=L v13 (a z1 hV)
def fJ:=L v3 (s v13 ba)
def g6:=L v3 (n z1)
def g7:=E v6 z0
def g8:=L (s bq v0) v4
def g9:=L v10 v4
def ga:=L gO v14
def gb:=L (a v4 z1) v7
def gc:=L ah (m 2 (k 22))
def gd:=L dL v1
def gf:=E v1 z1
def gg:=G (m 2 (s (m 3 v2) fy)) (a (m 3 (s v6 v0)) v3)
def gh:=G (m 2 (s (m 3 v3) g5)) (a (m 3 (s v7 v0)) v4)
def gi:=L hO dh
def gj:=L lc (a (a jS v11) v0)
def gk:=L aN l5
def gl:=L v5 la
def gm:=L (m 64 fw) (m 2 jW)
def gn:=L (a (k 53) z1) v3
def go:=E v11 z1
def gp:=L (m 2 (a (k 7) z1)) ah
def gq:=L (s (m 11 ac) (m 15 (k 64))) v13
def gr:=L fu v12
def gS:=L dL v6
def gT:=E v14 z1
def gU:=L ac dM
def gV:=L (m 2 (a (k 15) z1)) ah
def gW:=E ac hR
def gX:=L (k 4) hK
def gY:=L v15 (a z1 g4)
def gZ:=L (k 64) v5
def h0:=L aN (m 64 z0)
def h1:=L (k 2) jV
def h2:=L v2 (k 53)
def h3:=L (m 64 (a (n (k 2)) z1)) ac
def h4:=L hN v16
def h5:=L gO v13
def h6:=L (a fv (m 5 v16)) v13
def h7:=L (m (-13) (k 64)) v13
def h8:=L z0 (s jZ v14)
def h9:=L hN v14
def hZ:=L v4 z0
def i0:=L v3 (s v14 ba)
def i1:=L (k 2) v4
def i2:=E ac (k 64)
def i3:=E ac fx
def i4:=L (n v0) v3
def i5:=L (a fv (m 1 ac)) v14
def i6:=L (a bq v15) (a v7 v4)
def i7:=L l0 v15
def i8:=L (m (-4) (k 64)) v14
def i9:=L qH v16
def ia:=L hN v15
def ib:=L (m 1 (k 64)) v14
def ic:=L (k 64) v13
def ie:=L hR v12
def ig:=L jT (s ft v5)
def ih:=L (a v4 z1) v5
def ii:=E v5 (s (a g5 v7) v4)
def ij:=L (a (k 42) z1) v4
def ik:=L ah l4
def il:=L v4 (s (a dO v0) (m 4 v1))
def im:=L (m 8 (k 64)) ac
def io:=L (s (s ba v4) (m 6 v0)) (m 4 v3)
def ip:=L l8 v5
def iq:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) d1) gQ) (k 2))
def ir:=L qH v17
def it:=L hN v17
def iu:=E v5 (s (a ba v8) v3)
def iv:=L v4 la
def iw:=L (m 64 dL) (m 2 (a di v4))
def ix:=L v4 z1
def iy:=L di l4
def iz:=L v11 (a z1 dN)
def iA:=L (a (k 256) z1) v7
def iB:=L v3 (k 128)
def iC:=L (a (s v13 ba) z1) v3
def iD:=L l9 (m 2 v13)
def iE:=L (a v14 bq) (a v3 ba)
def iF:=L (m (-15) (k 64)) v13
def iG:=L (m (-10) (k 64)) v13
def iH:=L qI v16
def iI:=L qI v15
def iJ:=L (a fv (m 5 v14)) v13
def li:=L v6 z0
def lj:=L (a (s v14 ba) z1) v3
def lk:=L l9 (m 2 v14)
def ll:=L (a (k 64) v6) v4
def lm:=L ac (k 64)
def ln:=L v16 (k 64)
def lo:=L v16 aT
def lp:=L v16 bp
def lq:=E v2 (s (a ft v4) v0)
def lr:=L z0 (s jZ v15)
def ls:=L dJ (s gM v15)
def lu:=L hS hQ
def lv:=L (s v5 v6) v5
def lw:=L (m 2 gP) (s v5 v6)
def lx:=L v2 (k 44)
def ly:=L (a (k 44) z1) v4
def lz:=L v3 z0
def lA:=L qN ah
def lB:=L jT (s ft v6)
def lC:=L dN v11
def lD:=L (a (k 26) z1) v3
def lE:=L v2 (a v3 v7)
def lF:=L v3 (k 41)
def lG:=L (a (k 41) z1) v3
def lH:=T (a qx dK) z0
def lI:=L ah dP
def lJ:=L ah gR
def lK:=L fw v3
def lL:=L aN (m 64 (k 2))
def lM:=L (k 2) qK
def lN:=L (m 5 v4) (a (a (s (a (m 4 v5) g3) ft) gQ) (k 2))
def lO:=L di (m 2 (k 22))
def lP:=L (a (k 52) z1) v3
def lQ:=E v5 bp
def lR:=L (a (k 128) z1) v3
def lS:=L (a (k 57) z1) v4
def lT:=L fz gN
def lU:=E hQ gO
def qQ:=L gN dP
def qR:=L aT ac
def qS:=L (a hM v1) z1
def qT:=L z0 (a (a v2 v5) v0)
def qU:=L ac z0
def qV:=L v6 (s (a (s (s (a hK (m 4 v0)) g3) v1) v4) v7)
def qW:=L v7 v4
def qX:=L bp ac
def qY:=L v15 (k 64)
def qZ:=L v15 aT
def r0:=L v15 bp
def r1:=L bp v13
def r2:=L (s v15 (k 64)) v12
def r3:=L (k 64) v6
def r4:=L (m (-3) (k 64)) v14
def r5:=L ah (m 2 (k 25))
def r6:=L (m 2 (a (k 25) z1)) ah
def r7:=L (k 64) v3
def r8:=L (k 2) (s (a (m 3 v3) v2) dI)
def r9:=E v5 z1
def ra:=L (s jU v6) z0
def rb:=E v3 (s (a d1 v5) v1)
def rc:=L (s (a (a (s (m 2 v1) v3) z1) v2) v5) z0
def rd:=L (s v1 v2) l4
def re:=L v7 (a z1 (s v7 v8))
def rf:=L (s v7 v8) gR
def rg:=L hO di
def rh:=L ac (m 15 (k 64))
def ri:=L (m 17 (k 64)) ac
def rj:=L dL v3
def rk:=L (a (k 38) z1) v7
def rl:=L ah (m 2 (k 12))
def rm:=E v6 (s (a ba v8) v4)
def rn:=E v10 (m 2 (k 32))
def ro:=L (m 2 lb) l5
def rp:=L (k 2) v0
def rq:=L v11 z1
def rr:=L z0 (s jZ v11)
def rs:=L (m 32 fw) (m 2 jW)
def rt:=E v6 (k 32)
def ru:=L v2 (k 26)
def rv:=L ah (m 2 (k 11))
def rw:=L (s (a (a lf z1) v1) v4) z0
def rx:=L v17 (k 64)
def ry:=L v17 aT
def rz:=L v17 bp
def rA:=L (s v17 (k 64)) v12
def rB:=L (a dM (m 2 v17)) v14
def rC:=L hY v8
def rD:=L (k 64) v7
def rE:=L (s (s (a qG (m 35 v4)) (k 25)) lh) v6
def rF:=L fz hY
def rG:=L v5 (k 86)
def rH:=L (a (k 86) z1) v7
def rI:=L aN (m 64 (n z1))
def rJ:=L v2 (k 2)
def rK:=L fz ah
def rL:=L gP v3
def rM:=L v3 (k 2)
def rN:=L (m 2 gP) ah
def rO:=L v7 (n z1)
def rP:=L (m 64 dL) aN
def rQ:=L (a (k 3) z1) v3
def rR:=L (k 2) v5
def rS:=E v7 (k 64)
def rT:=L (s (s (s (s (a qG (m 15 v4)) (m 42 v0)) (k 21)) (m 15 v8)) (m 20 jV)) g5
def rU:=T (a (a qJ (m 50000000200 v10)) (m 200 v11)) z0
def rV:=E v7 (s (a (m 2 v11) v12) v4)
def rW:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) g5) gQ) (k 2))
def rX:=E v11 (k 64)
def rY:=L dN gR
def rZ:=E v5 (k 64)
def s0:=L v2 (k 52)
def s1:=L dJ z1
def s2:=E v4 bp
def s3:=L (m 2 (a (k 64) z1)) ah
def s4:=E v6 z1
def s5:=E v13 z1
def s6:=L (k 64) ac
def s7:=L (m (-9) ac) v12
def s8:=L ac (m 64 (n (k 2)))
def s9:=L (s (a bq v4) v0) (a ft ba)
def sa:=L z0 ac
def sb:=L (m 30 (k 64)) v13
def sc:=L (s v16 (k 64)) v12
def sd:=L fu v16
def se:=L v3 (k 35)
def sf:=L dJ (s gM v14)
def sg:=L (s gM v14) dJ
def sh:=L (m (-9) (k 64)) v13
def si:=L hR v10
def sj:=L hV dP
def sk:=L fu v14
def sx:=L hQ dM
def sy:=L dh l3
def sz:=L (s v16 aT) v13
def sA:=L (a dM (m 2 v16)) v14
def sB:=L (s v15 aT) v13
def sC:=L (a dM (m 2 v15)) v14
def sD:=E (m 4 lb) l2
def sE:=E (m 4 lb) (m 1 (k 64))
def sF:=L di (m 2 (k 20))
def sG:=L z0 (s (a lf v1) v4)
def sH:=L qM bH
def sI:=L v0 (k 42)
def sJ:=E v15 z1
def sK:=L (s jU v5) qK
def sL:=L v6 (a z1 hX)
def sM:=L hX dP
def sN:=L v2 (k 68)
def sO:=E (m 4 lg) hS
def sP:=L (a (k 68) z1) v0
def sQ:=L v2 (k 69)
def sR:=L v3 (k 69)
def sS:=E ac hS
def sT:=L (s gM v15) z0
def sU:=L (a (k 69) z1) v3
def sV:=L (s jU v5) z0
def sW:=E ac (m 16 (k 64))
def sX:=L v10 (a z1 hU)
def sY:=L v3 (s v10 ba)
def sZ:=L hU dP
def t0:=L hU (a d1 dI)
def t1:=L fz hU
def t2:=L (a (s v10 ba) z1) v3
def t3:=L l9 bq
def t4:=L (k 32) aN
def t5:=L aN (n (k 32))
def t6:=L aN (m 32 z1)
def t7:=L v7 (k 38)
def t8:=L (m 32 gP) aN
def t9:=L (m 2 (a dh v6)) l5
def ta:=L (a (k 38) z1) v6
def tb:=L qN bo
def tc:=L v8 z1
def td:=E v7 (k 32)
def te:=E v6 (m 3 (k 32))
def tf:=L (m 4 (k 32)) v6
def tg:=L v0 (a z1 bH)
def th:=L bH dP
def ti:=L ah (m 2 (k 13))
def tj:=L v7 (k 39)
def tk:=L (a (k 39) z1) v7
def tl:=L (m 2 (a (k 13) z1)) ah
def tm:=L l7 dJ
def tn:=L v0 z0
def tp:=L (k 2) v7
def tq:=L jV (s (a (a (s ft v5) z1) v4) v7)
def tr:=L fz dN
def ts:=L v4 (a z1 bo)
def tt:=E v3 (k 32)
def tu:=L bo gR
def tv:=L jY bH
def tw:=L (m 2 gP) dN
def tx:=L jY dh
def ty:=L jY ah
def tz:=L v7 (k 45)
def tA:=L (a (k 45) z1) v7
def tB:=L v3 (k 27)
def tC:=L (a (k 27) z1) v3
def tD:=E v10 (m 3 (k 32))
def tE:=L (m 4 (k 32)) v8
def tF:=L ac (m 64 (n (k 3)))
def tG:=L (m 64 (a (n (k 3)) z1)) ac
def tH:=L (s v17 aT) v13
def tI:=L g4 dP
def tJ:=L g4 v15
def tK:=L fz g4
def tL:=L z0 (s (a (s dO v4) v3) v6)
def tM:=L v2 (k 42)
def tN:=L v6 (k 1031)
def tO:=L bo v4
def tP:=L fz bo
def tQ:=L v2 (k 86)
def tR:=L ac (m 9 (k 64))
def tS:=E ac (m 10 (k 64))
def tT:=L (m 11 (k 64)) ac
def tU:=L (k 64) aN
def tV:=L aN fx
def tW:=L (a v6 v5) hM
def tX:=L (m 64 l1) aN
def tY:=L z1 v1
def tZ:=L (k 4) lf
def w0:=L v0 z1
def w1:=L (m 64 l1) (m 2 (a bH v2))
def w2:=L z1 v4
def w3:=L v2 z1
def w4:=L (k 4) (s dI v3)
def w5:=L (m 2 lg) (m 64 z0)
def w6:=L (s v1 v2) dP
def w7:=L v2 (k 3)
def w8:=L v3 (k 4)
def w9:=L hT v3
def wa:=L ah l6
def wb:=L (m 2 fw) ah
def wc:=L qM ah
def wd:=L v8 (a z1 hY)
def we:=L (m 5 v5) (a (a (s (a (m 4 v7) (m 4 v3)) d1) gQ) (k 2))
def wf:=L v6 (k 152)
def wg:=L hY gR
def wh:=L (s (s (s (s (a qF (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v12)) (m 20 dJ)) hW
def wi:=L v9 (k 152)
def wj:=L dN (m 2 (k 3))
def wk:=L (m 2 (a (k 3) z1)) dN
def wl:=L v3 (k 54)
def wm:=L (a (k 54) z1) v3
def wn:=L (a (k 53) z1) v2
def wo:=L v6 (k 156)
def wp:=L v8 (k 4)
def wq:=L hT v6
def wr:=L v7 (k 87)
def ws:=L (a (k 87) z1) v4
def wt:=L l7 z0
def wu:=L v11 (k 4)
def wv:=L (s (s (a qF (m 35 v6)) (k 25)) lh) v9
def ww:=L hT v12
def wx:=L v9 (k 377)
def wy:=L v9 (a z1 (s v9 v10))
def wz:=E v6 (s (a (m 2 v8) v9) v4)
def wA:=E v8 (k 64)
def wB:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v6)) v9) v5)) (m 35 v5)) (k 25)) lh) v7
def wC:=L hO bo
def wD:=L v7 (k 377)
def wE:=L (s v9 v10) l6
def wF:=L hX v6
def wG:=L (m 2 fw) hX
def wH:=L qL dh
def wI:=L hT v11
def wJ:=L v7 (k 88)
def wK:=L (a (k 88) z1) v7
def wL:=L dN l6
def wM:=L di (m 2 (k 63))
def wN:=L aN (m 64 (k 7))
def wO:=L v7 (k 256)
def wP:=L (m 2 (a (k 63) z1)) ah
def wQ:=L (m 64 (a (k 7) z1)) aN
def wR:=L (a (k 256) z1) v4
def wS:=L v2 (k 128)
def wT:=E v7 bp
def wU:=L (s (a (a (s d1 v6) z1) v5) v8) z0
def wV:=L (a (k 128) z1) v4
def wW:=L v6 (k 257)
def wX:=L (a (k 257) z1) v4
def wY:=L v2 (k 129)
def wZ:=L (a (k 257) z1) v7
def x0:=L (a (k 129) z1) v4
def x1:=L ah aT
def x2:=L v4 (k 130)
def x3:=L (a (k 130) z1) v4
def x4:=L v7 (k 258)
def x5:=L (a (k 258) z1) v7
def x6:=L v7 (k 76)
def x7:=L (a (k 76) z1) v7
def x8:=L di aT
def x9:=L hQ fx
def xa:=L dh (m 2 (k 7))
def xb:=L l0 v13
def xc:=L (s ba dI) v13
def xd:=L v16 (s fu (k 64))
def xe:=L aT v0
def xf:=E v0 (k 64)
def xg:=L v4 (k 57)
def xh:=E (m 4 (a dh v6)) bp
def xi:=L (a (k 35) z1) v3
def xj:=L v14 z1
def xk:=L (k 2) v14
def xl:=L v6 (k 391)
def xm:=L (a (k 86) z1) v4
def xn:=L v7 z0
def xo:=L dL v7
def xp:=L v14 (k 64)
def xq:=L v14 aT
def xr:=L v14 bp
def xs:=L ah l3
def xt:=L v7 (k 21)
def xu:=L (m 3 v4) (s (a dO hL) (m 4 v1))
def xv:=L di l3
def xw:=L (a (k 21) z1) v4
def xx:=L (a fv (m 5 v15)) v13
def xy:=L (s v14 (k 64)) v12
def xz:=L v14 (s fu (k 64))
def xA:=E (m 4 lg) gO
def xB:=L (a (k 52) z1) v0
def S:=I 50000000200
def U:=I 150000000600
def a2:=I 1918493000
def aj:=I 1937054558
def an:=I 120
def ao:=I 5863975
def ar:=I 200
def au:=I 5000000000
def ay:=I 4398293
def aE:=I 56546769
def aF:=I 219560826
def aG:=I 304989501
def aH:=I 404424255
def aM:=I 949606941
def aS:=I 4295459936
def aX:=I 18848923
def aY:=I 73186942
def aZ:=I 101663167
def b0:=I 134808085
def b5:=I 1704222
def b6:=I 316535647
def b7:=I 9431349792
def b8:=I 10784810126
def b9:=I 21165737236
def bg:=I 179920
def bh:=I 497988
def bi:=I 851822
def bj:=I 2171438
def bk:=I 41754568
def bl:=I 3366058174
def bm:=I 6725537024
def bn:=I 27372713723
def bw:=I 4715674
def bx:=I 194842508
def bz:=I 448045416
def bA:=I 584527524
def bB:=I 1344136248
def bC:=I 1753582582
def bD:=I 3507165164
def bE:=I 5811163674
def bF:=I 7887432214
def bG:=I 10521495492
def bL:=I 539760
def bM:=I 1493964
def bN:=I 2555466
def bO:=I 6514314
def bP:=I 14147022
def bQ:=I 24763612
def bR:=I 97421254
def bS:=I 224022708
def bT:=I 589831404
def bU:=I 1346422368
def bV:=I 3143783264
def bW:=I 10009431348
def bX:=I 10616965320
def bY:=I 13582266448
def bZ:=I 101937054958
def d0:=I 599378585766
def db:=N 406773247
def dc:=I 8968753
def dd:=I 64810830
def de:=I 138271451
def df:=I 28988372204
def dg:=I 30028294044
def dr:=I 5112666
def ds:=I 11176011
def dt:=I 55190876
def du:=I 147457851
def dv:=I 196610468
def dw:=I 336605592
def dx:=I 448807456
def dy:=I 1571891632
def dz:=I 3538988440
def dA:=I 8421949825
def dB:=I 11858991258
def dC:=I 21603543046
def dD:=I 99189974704
def dE:=I 206287567328
def dF:=I 250000001000
def dG:=I 297569924112
def dH:=I 600000002400
def f1:=I 269880
def f2:=I 746982
def f3:=I 899600
def f4:=I 1277733
def f5:=I 2489940
def f6:=I 2886146
def f7:=I 3257157
def f8:=I 4259110
def f9:=I 10857190
def fa:=I 86383282
def fb:=I 88910318
def fc:=I 268863274
def fd:=I 810025696
def fe:=I 1582678235
def ff:=I 5950377656
def fg:=I 8484057258
def fh:=I 13464232696
def fi:=I 15000000000
def fj:=I 15793429186
def fk:=I 20003767696
def fl:=I 28058970442
def fm:=I 43207086092
def fo:=I 50047156740
def fp:=I 60011303088
def fq:=I 100018838480
def fr:=I 618862701984
def fs:=I 1198757171532
def fK:=I 7073511
def fL:=I 17594222
def fM:=I 23578370
def fN:=I 132407476
def fO:=I 292263762
def fP:=I 672068124
def fQ:=I 784813127
def fR:=I 884747110
def fS:=I 2700621513
def fT:=I 4715674896
def fU:=I 5044938287
def fV:=I 6791133224
def fW:=I 10005863975
def fX:=I 15014147022
def fY:=I 82118141169
def fZ:=I 103143783664
def g0:=I 200000000800
def g1:=I 309431350992
def gs:=N 41754568
def gu:=I 1205795
def gv:=I 2556333
def gw:=I 5663652
def gx:=I 9163107
def gy:=I 13194879
def gz:=I 49152617
def gA:=I 94244615
def gB:=I 112201864
def gC:=I 508315835
def gD:=I 674040425
def gE:=I 2654241330
def gF:=I 7905994172
def gG:=I 9400945568
def gH:=I 25452171774
def gI:=I 30005651544
def gJ:=I 43139240504
def gK:=I 305811164874
def gL:=I 589563437652
def ha:=N 2363861577
def hb:=N 300451507
def hc:=I 5219321
def hd:=I 8521110
def he:=I 17591925
def hf:=I 17592923
def hg:=I 19963918
def hh:=I 20877284
def hi:=I 35058620
def hj:=I 86040234
def hk:=I 169668878
def hl:=I 194432490
def hm:=I 365934710
def hn:=I 489045133
def ho:=I 1426770453
def hp:=I 1681384256
def hq:=I 1769494220
def hr:=I 1890599217
def hs:=I 2533679602
def ht:=I 2975188828
def hu:=I 3395566612
def hv:=I 3952997086
def hw:=I 4292170274
def hx:=I 5260747746
def hy:=I 6494705406
def hz:=I 6732116348
def hA:=I 6957709832
def hB:=I 7091584731
def hC:=I 8584340548
def hD:=I 10421111816
def hE:=I 21569620252
def hF:=I 70259149911
def hG:=I 129417721512
def hH:=I 196521145884
def hI:=I 300000001200
def hJ:=I 495949873520
def iK:=I 9683560
def iL:=I 10438642
def iM:=I 15095000
def iN:=I 16990956
def iO:=I 19099960
def iP:=I 23458197
def iQ:=I 27489321
def iR:=I 54700806
def iS:=I 57299880
def iT:=I 98305234
def iU:=I 114592560
def iV:=I 129108344
def iW:=I 146131881
def iX:=I 156953366
def iY:=I 224403728
def iZ:=I 274226935
def j0:=I 281949259
def j1:=I 294915702
def j2:=I 336034062
def j3:=I 379628206
def j4:=I 405012848
def j5:=I 673211184
def j6:=I 841817989
def j7:=I 1684389965
def j8:=I 1739427458
def j9:=I 1742717120
def ja:=I 1873503033
def jb:=I 1918492600
def jc:=I 2146085137
def jd:=I 2357837448
def je:=I 3247352703
def jf:=I 3362768512
def jg:=I 3395237466
def jh:=I 3478854916
def ji:=I 4172794208
def jj:=I 4377676967
def jk:=I 5727116260
def jl:=I 5755479000
def jm:=I 5837663576
def jn:=I 6773275436
def jo:=I 6889552821
def jp:=I 7868870256
def jq:=I 9982262712
def jr:=I 10210967464
def js:=I 10282282958
def jt:=I 10374987061
def ju:=I 10438483184
def jv:=I 11482588035
def jw:=I 11803305384
def jx:=I 13025137268
def jy:=I 13451062648
def jz:=I 15793426386
def jA:=I 19484116218
def jB:=I 25435659165
def jC:=I 32354430378
def jD:=I 33866377180
def jE:=I 34337362192
def jF:=I 36093674980
def jG:=I 36433810656
def jH:=I 44523105062
def jI:=I 49594987352
def jJ:=I 115953488816
def jK:=I 116038991828
def jL:=I 129621258276
def jM:=I 154715675496
def jN:=I 294781718826
def jO:=I 299689292883
def jP:=I 750000003000
def jQ:=I 1179126875304
def lV:=N 7138889595
def lW:=N 6737559860
def lX:=N 6265258028
def lY:=N 6015235226
def lZ:=N 3836986600
def o0:=N 2379629865
def o1:=N 600903014
def o2:=I 107835388
def o3:=I 245763085
def o4:=I 307648393
def o5:=I 414814353
def o6:=I 561009320
def o7:=I 563140619
def o8:=I 624501011
def o9:=I 730659405
def oa:=I 737289255
def ob:=I 810025296
def oc:=I 876791291
def od:=I 983052340
def oe:=I 1022070033
def og:=I 1179663405
def oh:=I 1370743490
def oi:=I 1569625454
def oj:=I 1599670738
def ok:=I 1937057358
def ol:=I 2083345459
def om:=I 2147729968
def on:=I 2244037280
def oo:=I 2354438181
def op:=I 2430077088
def oq:=I 2467590295
def os:=I 3127895128
def ot:=I 3139250908
def ou:=I 3311414478
def ov:=I 3327420904
def ow:=I 3409785133
def ox:=I 3510646809
def oy:=I 3609664732
def oz:=I 4206652181
def oA:=I 4377688367
def oB:=I 4391627117
def oC:=I 4391638514
def oD:=I 4423735550
def oE:=I 4685325360
def oF:=I 5113880705
def oG:=I 5191462486
def oH:=I 5264475462
def oI:=I 6015235226
def oJ:=I 6108153596
def oK:=I 6311870916
def oL:=I 6506522864
def oM:=I 6701844284
def oN:=I 6880422164
def oO:=I 7214582157
def oP:=I 7808875600
def oQ:=I 7932049918
def oR:=I 8060622622
def oS:=I 8276692155
def oT:=I 8471543806
def oU:=I 9592465000
def oV:=I 9884812784
def oW:=I 10001883848
def oX:=I 10347209396
def oY:=I 13137632881
def oZ:=I 13417519004
def q0:=I 14498037953
def q1:=I 14613838715
def q2:=I 16061246676
def q3:=I 16598560476
def q4:=I 17694942200
def q5:=I 17738801716
def q6:=I 17851132968
def q7:=I 19485281509
def q8:=I 20873129496
def q9:=I 25023578370
def qa:=I 29009747957
def qb:=I 30017591925
def qc:=I 33687776506
def qd:=I 33687799300
def qe:=I 34801989040
def qf:=I 36673212760
def qg:=I 40568206268
def qh:=I 47380279158
def qi:=I 50009419240
def qj:=I 57719044407
def qk:=I 58019495914
def ql:=I 63497211708
def qm:=I 67375553012
def qn:=I 99896430961
def qo:=I 123102792194
def qp:=I 199792861922
def qq:=I 298988371007
def qr:=I 300979709245
def qs:=I 399585723844
def qt:=I 408969409228
def qu:=I 0xe8d4a51fa0
def qv:=I 2015007140268
def qw:=W [10,4,6,2,5,8,2,10]
def sl:=W [1,a2,hD,fj,bn,qo,S,b9,ar,jz,aj,3943716107]
def sm:=W [1,a2,hD,2800,bn,qo,S,b9,ar,jz,aj,hv]
def sn:=W [1,a2,fg,5968942414,jB,aj,bZ,S,ar,ff,4031885056,oZ]
def so:=W [3,aM,6561509827,28548015575,3806414803,aG,dG,U,10139659570,jo,118817474,hn,jf,aE,aF,aH,jf]
def sp:=W [5,fe,ho,jg,bm,jH,gG,gC,hJ,dF,oQ,jv,oK,hp,gA,hm,gD,hp]
def sq:=W [14,6,1,2,2,2,5,-1,1]
def sr:=W [3,jl,89711769470,fY,U,bE,qh,qh,84662952664,dB,94760557716,21165740956,88949394642,qh]
def ss:=W [4,bD,jx,oy,jG,jn,40,qt,dE,os,bV,jm,oX,4091104564,j7,bz,bx,j7]
def st:=W [6,hx,oh,oR,qk,fV,60,d0,g1,fT,22231615084,qc,o1,dA,fP,fO,dA]
def su:=W [5,4260555,35486406,10411826,hh,143400390,18626685,5428595,qi,q9,11789185,22648193,52160394,dc,hc,1244970,449800,2129555,hc]
def sv:=W [3,gv,10837112,2103818,hj,ds,f7,gI,fX,fK,30290743,41750968,gu,iL,f2,f1,f4,iL]
def sw:=W [5,oD,5210146377,4434700429,45452506824,oT,50,503751785067,dF,4149640119,7551752241,oP,fU,jc,o6,o3,jc]
private abbrev _L:=List FQ.C
@[reducible] def c0:_L:=[p [aU,f,o,b,F,q,a4,h,y,am,i0,ak,gT,b1,g7,i1] [1,b6,fQ,b8,aZ,S,-6793463980,aX,aY,b0,aS,jr,aS,fd,5105485232,gG],p [aU,f,b,i,F,q,g,a3,aO,ai,a4,h,y,am,lj,lk] [5,fe,50413406821,3510643809,gC,248514404431,1485596569,14042590236,539467671,10945368253,8573876634,gA,hm,gD,14042609236,7021304618],p [a8,x,M,B,i4,b,i,h,d,g,av,a5,t,j,i5,g8] [1,aX,aY,2024154898,520789280,9526586574,1258223552,aZ,100047375455,S,857400751,b6,3349229317,2296517607,b0,2068249248],p [a8,x,M,o,b,i,h,d,g,av,a5,j,g9,ll,lm,al] [3,aE,aF,5016801817,fl,aS,aG,299767704452,U,2197780340,aM,11253282308,2361807537,4363729487,iZ,aH],p [a8,M,B,b,i,h,d,g,av,a5,t,j,fA,y,al,g8] [3,aF,6072464694,fl,aS,aG,298058969245,U,hn,aM,11089266511,jo,iZ,aE,aH,bm],p [a8,x,M,o,b,h,d,g,av,a5,j,g9,ll,qW,qX,al] [1,aX,aY,3104087251,b8,aZ,107081668044,S,7891693340,b6,2319274124,787269179,22756517,aS,o8,b0],p [a8,f,r,l,b,i,h,d,g,j,b2,bs,D,ie,r1,ga] [3,aM,104618460,6784945761,28607424312,3747006066,aG,dG,U,6784934361,548453870,bm,ou,aE,aF,aH],p [a8,f,r,o,b,i,h,d,g,j,D,gW,y,bI,aV,r6] [3,aM,164027197,oO,fl,aS,aG,dG,U,jy,ou,iZ,aE,aF,aH,bm],p [a8,f,x,r,o,b,i,h,d,g,j,D,bb,am,dX,fD] [3,aM,aE,164027197,oO,fl,aS,aG,dG,U,jy,ou,iZ,aF,aH,bm],p [a8,f,M,B,b,h,d,g,av,j,aa,ap,D,aJ,y,dX] [3,aM,aF,iX,jC,aG,qr,U,ow,jt,ji,j9,js,-1873503033,aE,aH],p [a8,f,x,M,B,V,b,h,av,j,aa,ap,D,bc,al,aP] [3,aM,aE,aF,1136661411,979708045,33334138423,aG,op,jt,ji,j9,js,ja,aH,U],p [a8,f,x,M,b,h,q,g,j,ap,D,bc,al,w,sR,ly] [6,1899213882,113093538,439121652,64708860756,609979002,dG,op,26104428578,6162661468,31273474828,5007142997,808848510,35161376206,5040547724,11022815644],p [a8,f,x,M,B,b,h,d,g,av,j,aa,ap,D,al,im] [3,aM,aE,aF,iX,jC,aG,qr,U,ow,jt,ji,j9,js,aH,ja],p [a8,x,M,B,b,h,d,g,av,j,aa,ap,ax,aq,aV,ri] [3,aE,aF,iX,jC,aG,qr,U,ow,jt,ji,j9,9649211664,b6,aH,ja],p [be,f,l,b,i,F,d,da,a3,aO,ai,a4,h,y,aP] [1,oc,1730491161,9936527642,865243881,10,1834057201,785945816,1730487362,2540704952,799834969,-633373815,112011354,48710627,51571891832],p [be,f,r,l,aB,i,F,q,g,fI,a3,a4,h,y,fJ,g6] [2,bC,31465360788,107737484404,28098248452,dC,20,qn,je,dy,41607415354,-22683916240,bS,bR,dy,59591387546],p [be,f,o,b,F,q,br,d,da,aO,a4,h,y,hZ,dQ] [2,bC,oj,dC,20,fZ,2999,13789397728,dy,10142051567,2063410070,bS,bR,6791132424,fV],p [be,f,b,F,q,g,da,fI,a3,ai,a4,h,y,fJ,dR,w] [2,bC,dC,20,qn,je,651621060,920270572,4271191914,5870862652,-5647993726,bS,bR,920270572,5191463286,4271185916],p [be,f,o,b,F,q,da,a4,h,y,fJ,ak,s5,b1,g7,i1] [1,oc,799835369,10801771523,10,51571891832,785945816,-5759428189,112011354,48710627,hu,10142051567,hu,je,5071027283,8466594295],p [be,f,B,b,F,q,g,da,a3,aO,ai,a4,h,y,iC,iD] [2,bC,2595728244,dC,20,100651618061,2492165603,dy,2595734242,755187100,fV,463746930,bS,bR,5191470084,2595735042],p [be,f,a9,r,l,B,b,F,d,g,da,aO,ai,s6,s7] [4,bD,bz,1600,10382940168,10382924972,fm,40,412989412412,dE,bV,oM,bY,610279005,bx],p [be,f,a9,C,b,F,d,g,gl,da,a3,dV,dU,b4,s8] [2,bC,bS,1599669938,dC,20,200713135893,fZ,920273971,dy,8542384628,5870859253,3350922142,bR,j0],p [be,f,a9,b,F,xb,gl,da,fI,a3,xc,b4,gp,h3,w,aP] [2,bC,bS,dC,20,434414040,5191463286,337642623,1234249009,oG,799834969,bR,4950592080,955698761,14658226608,fZ],p [be,f,a9,C,b,i,F,q,g,fI,a3,b4,gp,h3,w,fJ] [12,bG,bB,166669836,119182775092,ju,an,d0,jA,b7,11278941940,bA,49406715620,10659983351,68671744128,b7],p [be,f,a9,C,b,i,F,q,g,fI,a3,bK,b4,w,iC,iD] [12,bG,bB,49573385456,119182775092,ju,an,d0,jA,b7,11278941940,14043374459,bA,68671744128,89382081448,49406715620],p [be,f,a9,o,b,F,q,da,bK,b4,ak,gX,b1,g7,fB] [2,bC,bS,oj,dC,20,fZ,dy,j0,bR,20284103134,5071027683,hy,10142054566,dA],p [be,f,a9,B,b,F,q,da,dV,bK,b4,ak,b1,g7,lE] [2,bC,bS,oG,dC,20,fZ,dy,fV,j0,bR,-1840547942,hy,10142054566,3350922142],p [aL,f,b,F,q,g,fI,a3,ai,a4,h,y,fJ,dR,w,sj] [2,hq,hE,20,98260572942,j8,j6,4320672105,5890298359,-5601077719,iY,iT,j6,5162490894,4320666105,j6],p [aL,f,a9,b,i,F,q,g,fI,a3,b4,gp,h3,w,fJ,sj] [2,hq,iY,19848789954,1720830298,20,98260572942,j8,oi,1872034342,iT,8338936122,1803163721,11666579394,oi,oi],p [ab,x,l,B,b,i,h,d,g,aA,a5,t,j,gq,g8,iE] [5,o6,2182137953,6899568234,46015647443,7908403187,50,511987620783,dF,6894918691,oD,14228050267,oP,o3,2815703095,6894918691],p [ab,x,B,aK,b,i,h,d,g,aA,a5,t,j,bK,gq,iE] [20,on,20840585508,q5,181810027296,33886175224,ar,qv,qu,q3,q4,47901951164,31235502400,2815703095,od,jE],p [ab,f,B,b,i,h,d,g,av,t,j,ae,y,xp,iG,h9] [3,gE,oS,df,bl,30,qq,U,oz,11398523783,oE,db,dw,hw,du,hw]]
@[reducible] def c1:_L:=[p [aD,f,a9,aQ,r,B,b,i,F,aA,gl,O,d2,dW,gV,w,aP] [3,gv,f2,f1,70765872,20263413,87533781,9682464,f7,4848158,8098026,2225353,4848158,f4,18177942,27436765,fX],p [aD,f,a9,aQ,r,l,B,i,F,q,g,d2,dW,gV,tG,i0,g6] [4,3408444,995976,359840,229928900,646426316,249643932,129621660,4342876,fk,iM,9431348,1703644,159811660,33893601,9431348,348769104],p [aD,f,a9,aQ,r,b,i,F,q,g,O,gU,dW,gV,w,dQ] [8,6816888,1991952,719680,172488476,249643932,9599388,8685752,40007535392,30190000,18862696,4055129,3407288,32253996,205010960,70256284],p [aD,f,a9,aQ,r,B,b,i,F,q,g,d2,gU,dW,w,lj,lk] [4,3408444,995976,359840,70117240,17131196,116256368,13365292,4342876,fk,iM,9431348,16948137,1703644,51111892,77679236,43555292],p [aD,f,a9,aQ,r,o,b,F,q,O,gU,dW,ak,gX,b1,fB] [2,b5,bh,bg,hi,4799694,dd,bj,bW,bw,3029657,bi,60852128,15213632,iM,hh],p [aD,f,a9,aQ,r,B,b,F,q,O,dV,gU,dW,ak,b1,lE] [2,b5,bh,bg,hi,hg,dd,bj,bW,bw,bQ,3029657,bi,-14302666,iM,gw],p [a1,x,r,l,b,i,h,d,g,aA,O,a5,t,j,gq,g8,iE] [5,560056770,14589726031,2256486843,46106161838,7902695777,50,519672917618,257859459160,6730254271,3929729080,4383956455,13936629997,14625707299,243553135,2819492590,6730254271],p [a1,x,r,o,b,i,h,d,g,O,a5,t,j,bK,gq,s9] [12,bB,2741486980,16121245244,jK,bY,an,fs,fr,b7,bG,54984725660,qm,10113645379,bA,qd],p [a1,x,r,aK,b,i,h,d,g,aA,O,a5,t,j,bK,gq,iE] [2,bS,6512568634,1804832366,18216905328,3386637718,20,204484704614,fZ,1563947564,dy,bC,4672414370,5173604698,j0,bR,3368779930],p [a1,x,r,o,b,i,h,d,g,O,a5,t,j,g9,sa,iF] [12,bB,2741486980,49809044544,jK,bY,an,fs,fr,b7,bG,21296926360,qm,qd,300451507,bA],p [a1,f,r,l,b,i,h,d,g,O,j,ae,bs,D,ie,sb] [3,2630373873,oY,oC,qa,hu,30,jO,jM,jd,oB,hb,dA,5728092108,j2,iW],p [a1,f,C,l,i,h,d,g,O,t,j,bf,gb,a6,fA,y,dS] [12,bG,29800661004,346971324168,29803397524,an,fs,fr,b7,76905492320,149826631372,49908930376,148481253980,-49908930376,32764579219,bB,bA],p [a1,f,x,C,l,aK,i,h,d,g,O,t,j,a6,fC,h7,xg] [4,bD,bz,59842484044,215474968808,jK,fm,40,qs,dE,bV,224440527512,83214830708,-116038991828,19239681469,bx,182169053280],p [a1,f,x,B,b,i,h,d,g,d2,bf,D,fC,h7,lS,se,gS] [12,bG,bB,34169523316,98306134612,12452424080,an,fs,fr,b7,b7,22912368432,-2375828363,bA,41989306724,24904522272,79548389784],p [a1,f,x,r,o,b,h,d,g,O,D,fC,h7,lS,xi,w] [4,bD,bz,23372346664,3199341476,fm,40,qs,dE,bV,7637456144,1031705035,bx,oM,bY,qg],p [a1,f,x,o,b,i,h,q,O,t,j,a6,fC,h7,ak,gT,b1] [4,bD,bz,jx,jG,jn,40,dE,bV,jm,23372346664,lW,1022776141,bx,-9897242140,lW,12989410812],p [a1,f,r,aK,b,i,h,d,g,aA,O,t,j,a6,gW,y,M] [4,bD,jx,oy,jG,jn,40,qt,dE,os,bV,jm,oX,lW,1022776141,bz,bx],p [a1,f,x,l,b,i,h,d,g,O,t,j,bf,a6,bb,dj,lF] [12,bG,bB,227768680152,29800661004,19869843856,an,fs,fr,b7,57038384984,110092416700,39975376708,-39975376708,-1872345859,bA,98813485640],p [a1,f,x,C,b,h,d,g,aA,O,t,bf,a6,bb,dj,gc,lG] [2,bC,bS,19132427842,20003872308,20,251047146896,fZ,17084761658,dy,31950465982,799835369,-17884597027,4787042932,bR,31618436543,22276224144],p [a1,f,x,r,o,b,h,d,g,d2,j,a6,D,bb,dj,fD,qQ] [4,bD,bz,16670517576,43767547744,fm,40,qs,dE,bY,qg,bY,qe,ha,bx,jD,ju],p [a1,f,x,r,o,b,i,h,d,g,j,D,bb,dj,fD,lT] [12,bG,bB,36429286280,49809044544,jK,bY,an,fs,fr,qm,22912368432,hb,bA,qd,b7],p [a1,f,o,b,h,aA,O,d2,j,dq,a6,aa,D,aJ,y,aW,aP] [84,73650468444,320940810680,907348807932,840,90925875684,23797958432,42221490112,587686620664,96867340720,241897636588,43329958820,256712489320,-49641093117,9408953736,4091692668,4332038913888],p [a1,f,b,h,q,g,O,a6,D,aJ,y,aW,h8,sf,ik,ij,w] [4,bD,fm,40,qp,hy,bV,fV,21219722592,ha,bz,bx,oG,oj,21380225654,34873203162,38968535530],p [a1,f,r,o,b,h,q,g,O,a6,D,aJ,y,aW,bJ,w,xj] [4,bD,57238723844,3199341476,fm,40,qp,hy,bV,bY,qe,ha,bz,bx,jD,qg,bY],p [a1,f,r,o,b,h,q,g,a6,D,aJ,y,aW,h8,w,xk,lT] [12,bG,36250662812,9598024428,jL,an,d0,jA,oN,qf,-7091584731,bB,bA,jD,121704618804,26985955016,b7],p [a1,f,o,b,h,q,g,d2,a6,D,aJ,y,aW,h8,bJ,w,sg] [12,bG,82321539380,jL,an,d0,jA,b7,25089074568,73090517568,-7091584731,bB,bA,52019482252,54625957212,158066376280,36361757476],p [a1,f,o,b,h,q,O,j,a6,D,aJ,y,aW,bJ,ak,gT,b1] [4,bD,60438065320,fm,40,dE,bV,57238723844,bY,qe,ha,bz,bx,jD,-16670517576,bY,12989410812],p [a1,f,o,b,h,q,g,O,d2,t,a6,aJ,y,aW,sg,w,gn] [2,bC,13285844070,dC,20,qn,je,325809370,1246082262,5375280736,-4597004404,3125875285,bS,bR,5843086666,26127189800,17231224294],p [a1,f,B,b,h,q,g,dq,a6,D,aJ,y,aW,lT,w,rH,gS] [4,bD,17084769256,fm,40,qp,hy,6761370244,20284110732,21160196632,ha,bz,bx,bV,23483437012,oM,30133716908],p [a1,f,r,b,h,q,g,d2,j,a6,ap,D,aJ,y,aW,w,ly] [20,17535825820,101542991148,216035430460,ar,998964309610,32473527030,15718916320,36195708540,15718916320,ju,111379046096,-11819307885,2240227080,974212540,166645322800,75385537244],p [a1,f,x,r,o,b,h,d,g,O,j,dq,a6,aa,D,bc,sh] [12,bG,bB,35714974760,10133712480,jL,an,fs,fr,b7,41282487396,oN,20641266492,20105532852,qf,hB,bA],p [a1,f,x,r,o,b,h,d,g,O,j,dq,a6,aa,D,iF,im] [12,bG,bB,35714974760,10133712480,jL,an,fs,fr,b7,41282487396,oN,20641266492,20105532852,qf,bA,hB]]
@[reducible] def c2:_L:=[p [d6,f,l,b,i,q,d,a3,a4,t2,t3,lz] [1,ay,105465589,123610490,14660961,au,ao,hf,19792944,17593972,8796986,8796736],p [ag,f,l,io,b,i,br,d,g,d7,j,d8] [1,ay,66978963,2199388,133507120,4764331,1099744,fW,au,50,18692817,7696826],p [ag,C,l,i,d,g,dp,d7,j,gk,rk,rl] [1,494441560,847128529,de,fW,au,ay,4398343,264813903,iV,j3,247220730],p [ag,l,b,i,d,dp,d7,j,gk,rk,lA,aP] [1,105466189,123610390,14661061,ao,ay,4398343,17593123,5497954,8797036,50,au],p [ag,l,b,i,q,d,dp,d7,j,gk,lA,tk] [1,105466189,123610390,14661061,au,ao,ay,4398343,17593123,5497954,50,8797036],p [ag,r,l,b,i,q,d,dp,d7,j,gk,tl] [3,35188144,263616351,j3,35186147,fi,he,gy,13195029,35185297,7696826,fL],p [ag,f,r,o,l,b,q,d,d7,ty,lD,tz] [1,ay,28589031,11728999,29228822,de,au,ao,50,10995958,18326214,16859933],p [ag,f,l,b,q,d,j,ap,bv,lD,rl,tA] [7,30788051,324088911,967900157,35000000000,41047825,119487157,40318030,161271770,128283498,84300414,83570619],p [ag,f,l,b,q,d,j,ap,d9,bv,lA,tB] [4,17593172,304580262,553085804,20000000000,23455900,187664974,46916194,83570619,187664576,23460294,93836382],p [ag,f,r,l,b,q,d,j,ap,d9,bv,tC] [1,ay,11730147,46819698,de,au,ao,17590876,ao,6229971,23455850,5866272],p [K,f,C,o,i4,b,i,d,g,t,w,rI] [1,a2,fg,ok,jq,jB,aj,bZ,S,ar,oZ,ht],p [K,f,l,io,i,d,g,tW,t,lz,tX,aC] [2,3836986000,31920752848,2279166802,18563056830,220842224432,100000000400,16968114516,400,37777318530,3673263003,36182370616],p [K,f,C,b,i,br,d,g,t,w,gd,h0] [1,a2,5156636354,27372716523,oH,ov,bZ,S,ar,o2,5264478262,1311478376],p [K,f,C,o,b,d,g,t,w,rj,lI,h0] [1,a2,hD,fj,bn,bZ,S,ar,b9,jz,aj,3943716107],p [K,f,C,o,l,b,i,d,g,t,rK,b3] [1,a2,hs,18564758,10383991620,q7,bF,bZ,S,ar,ff,jp],p [K,f,C,o,b,d,g,t,d8,w,rL,lJ] [1,a2,hD,7905996972,bn,bZ,S,ar,bF,b9,gF,aj],p [K,f,C,o,l,b,i,d,g,t,rM,rN] [1,a2,hs,18564758,10383991620,q7,bF,bZ,S,ar,jp,ff],p [K,f,C,o,b,i,q,d,gl,t,ak,rI] [1,a2,fg,ok,jB,aj,S,11919317270,jq,ar,oZ,ht],p [K,f,C,o,b,q,d,t,ak,w2,rO,rL] [1,a2,fg,fj,bn,S,aj,ar,b9,ff,bF,gF],p [K,f,C,o,b,i,q,d,t,rM,ak,rK] [1,a2,hs,18564758,q7,bF,S,aj,ar,jp,-10383991620,ff],p [K,f,C,o,b,d,g,av,t,lK,lI,h0] sl,p [K,f,C,o,b,d,g,av,t,d8,lI,rP] sm,p [K,f,C,o,b,i,d,g,t,d8,lK,w] sn,p [K,f,C,o,b,q,d,t,lK,ak,gX,h0] [1,a2,fg,fj,bn,S,aj,ar,jq,b9,aj,ht],p [K,f,C,o,b,d,g,av,t,rQ,lJ,h0] sl,p [K,f,C,o,b,d,g,av,t,d8,lJ,rP] sm,p [K,f,C,o,b,i,d,g,t,d8,rQ,w] sn,p [K,f,C,o,b,q,d,t,rN,w8,ak,gX] [1,a2,hs,fj,bn,S,aj,ar,ff,jp,b9,bF],p [K,f,C,o,b,d,g,av,t,d8,w9,wa] [1,a2,hD,7905996972,bn,qo,S,b9,ar,bF,gF,aj],p [K,f,C,o,b,i,d,g,av,t,d8,wb] [1,a2,6468114730,3952999886,23419716637,hv,107290803850,S,5353748892,ar,3934435128,2015942528],p [K,C,o,b,i,d,g,a5,t,w,lL,r6] [1,5156636354,5264478262,22108238261,oH,bZ,S,a2,1918493200,o2,1311478376,ov],p [K,f,C,o,q,d,ap,w,bd,D,aC,wm] [1,a2,4609948142,33480870119,S,aj,aj,b9,898920288,7748218032,bn,oJ]]
@[reducible] def c3:_L:=[p [aU,f,b,F,q,g,d2,a3,ai,a4,h,y,am,i0,dR,w,qQ] [2,633071294,hE,203326334,dD,fd,fS,4320672105,5890298359,-7696629601,37697846,146373884,269616170,fS,7021294418,4320666105,fS],p [a8,x,M,l,B,az,b,i,h,d,g,a5,t,j,qU,i5,i6] [5,gA,hm,ho,jg,bm,jH,gG,gC,hJ,dF,fe,9514728153,jv,903927304,gD,bm],p [a8,M,o,b,i,h,d,g,i7,a5,t,j,qV,fA,y,al,i6] [4,292747768,1089466036,37521312054,860858439,406652668,410046945667,g0,4429015617,1266142588,5708954518,13943140439,4757070011,310960181,75395692,539232340,4429015617],p [a8,f,B,b,i,h,d,g,t,j,ae,b2,y,bI,qY,i8,ia] [3,aM,6561509827,28548015575,3806414803,aG,dG,U,10139659570,jo,118817474,hn,aE,aF,jf,aH,jf],p [a8,f,B,b,i,h,d,g,t,j,ae,b2,qZ,aI,am,ib,ia] so,p [a8,f,B,b,i,h,d,g,t,j,ae,b2,r0,aI,ic,ga,ia] so,p [a8,aB,b,i,h,br,d,g,a5,j,b2,bs,r2,sB,d3,sC,ia] [6,484446051,57214848624,7494012132,609979002,4130587500,595139848224,hI,1899213882,17909693142,1096907740,4496216077,113093538,439121652,3956033766,808848510,2169912210],p [a8,f,M,C,l,i,h,d,g,t,j,bt,gb,ad,fA,y,al] [1,b6,aY,6893453696,30523408521,3054919578,aZ,dD,S,6626085722,13054916577,3864945274,12599189346,-3864945274,2835431415,aX,b0],p [a8,f,x,M,r,l,b,i,h,d,g,t,j,bt,ad,fC,r4] [5,fe,gA,hm,3330299558,ho,37797568038,2675408544,gC,hJ,dF,oQ,14877825501,bm,-6725537024,1577967729,gD],p [a8,f,C,l,b,h,d,g,t,j,bt,ad,gW,y,bI,aV,r5] [1,b6,404103506,hr,6489350190,aZ,dD,S,3191655110,ox,om,-2147729968,449363973,aX,aY,b0,1337704272],p [a8,f,x,l,b,i,h,d,g,t,j,bt,ad,bb,am,dX,gc] [4,1266142588,75395692,5137775832,27573814784,808207012,406652668,396759898816,g0,10341999404,13234380224,7378609354,-7378609354,1595404139,292747768,539232340,3330299558],p [a8,f,x,M,b,h,q,g,ad,D,bc,al,lr,ls,w,ij,ik] [2,633071294,37697846,146373884,hE,203326334,dD,fd,aS,10798529524,1249002022,269616170,ox,fQ,19637121801,8567525987,2652014659],p [a8,f,x,M,r,o,b,h,q,g,ad,D,bc,al,lr,w,bJ] [1,b6,aX,aY,3106543303,fQ,b8,aZ,jI,j4,om,5399264762,o8,b0,om,jr,2957755664],p [a8,f,x,M,B,b,h,q,j,ad,aa,D,bc,al,ak,sJ,b1] [3,aM,aE,aF,iX,jC,aG,U,jo,3485434240,gG,js,ja,aH,-14017386067,3485434240,op],p [a8,f,x,M,o,az,h,q,g,dk,ad,D,bc,al,dl,w,aC] [9,2848820823,169640307,658682478,85002405431,3645115632,914968503,446354886168,3645115632,14101418352,38659139424,30846848874,5620509099,1213272765,11590025605,103488732781,97063291134],p [a8,f,x,M,r,o,b,h,q,g,t,ad,al,sS,sT,w,sU] [1,b6,aX,aY,3106543303,fQ,b8,aZ,jI,j4,516246566,-810025696,b0,854376821,fd,jr,5915511328],p [a8,x,M,r,l,b,i,h,d,g,j,bt,ad,aa,dY,bu,aV] [1,aX,aY,34872820,1758123971,9032283488,745477406,aZ,dD,S,2765169403,503524616,-503524616,1051978486,-219780053,-316535647,b0],p [a8,x,M,r,l,b,i,h,d,g,j,bt,ad,ax,aq,aV,rh] [15,282733845,1097804130,9990898674,4280311359,113392704114,8026225632,1524947505,1487849620560,jP,44633476503,20176611072,-20176611072,-26961506224,fe,2022121275,4733903187],p [a8,r,l,b,i,h,d,g,j,bt,ad,ax,aq,aV,sW,y,bI] [15,9990898674,4280311359,113392704114,8026225632,1524947505,1487849620560,jP,44633476503,20176611072,-20176611072,-26961506224,fe,2022121275,4733903187,282733845,1097804130],p [a8,x,M,r,l,b,i,h,d,g,a5,j,bt,ad,aa,dZ,aV] [1,aX,aY,34872820,1758123971,9032283488,745477406,aZ,dD,S,96755594,2765169403,503524616,-503524616,1051978486,219780053,b0],p [aD,f,r,B,aB,b,i,F,d,O,aO,a4,h,y,am,aP] [6,dr,129362757,35128142,17567671,hk,bQ,bO,3088794,bP,24186897,4823180,bM,bL,bN,dg],p [aD,f,r,l,B,aB,i,F,q,g,O,a4,h,y,am,g6] [1,852111,17529310,161606579,62410983,35237241,32405415,1085719,5000941924,3773750,2357837,-27474283,248994,89960,425911,84834439],p [aD,f,r,aB,io,b,F,q,g,O,a4,h,y,am,dQ,w] [2,b5,hi,6463601,799949,dd,bj,oW,7547500,bw,8262366,bh,bg,bi,hg,60852128],p [aD,f,r,o,b,F,q,O,a4,h,y,am,i0,ak,gT,b1,i1] [1,852111,17529310,2399847,32405415,1085719,5004715674,2357837,-19832480,248994,89960,425911,12381806,30426064,12381806,7547500,27595438],p [aD,f,r,B,b,i,F,q,g,O,dV,a4,h,y,am,lj,lk] [3,gv,52587930,25626370,92896738,4319507,f7,15002825772,11321250,fK,24186897,36103859,f2,f1,f4,25629970,12814985],p [aD,f,r,B,aB,b,i,d,g,O,aO,a4,h,y,t,dS] [6,dr,129362757,35128142,17567671,hk,bQ,60059676882,dg,bP,24186897,4823180,bM,bL,bO,bN],p [aD,f,a9,aQ,r,B,aB,b,F,d,g,O,ai,d8,i2,dj] [2,b5,bh,bg,55502725,hg,gw,dd,bj,fk,bW,bw,20444105,4319507,-3725337,bi],p [aD,f,a9,aQ,r,B,aB,b,d,g,O,ai,d8,i2,t,dS] [2,b5,bh,bg,55502725,hg,gw,dd,fk,bW,bw,20444105,4319507,-3725337,bj,bi],p [aD,f,a9,aQ,r,l,B,b,F,d,g,O,aO,ai,qR,dT] [2,b5,bh,bg,65485884,19966318,hg,dd,bj,20015095000,bW,bw,gw,bQ,3725337,bi],p [aD,f,a9,r,l,B,b,F,d,g,O,dV,dU,i3,x,M] [2,b5,bh,hi,14302666,25627570,dd,bj,fk,bW,bw,bQ,gw,3881479,bg,bi],p [aD,f,a9,aQ,r,l,B,b,d,g,O,dV,dU,i3,t,dS] [2,b5,bh,bg,hi,14302666,25627570,dd,fk,bW,bw,bQ,gw,3881479,bj,bi],p [aD,f,a9,aQ,r,B,b,i,F,d,g,O,dU,dW,w,tF] [6,dr,bM,bL,105175860,76882710,hk,bQ,bO,fp,dg,bP,bk,bN,6619226,9088971]]
@[reducible] def c4:_L:=[p [d6,f,l,b,q,d,sX,a3,ai,a4,sY,sZ,dR] [1,ay,61482706,de,au,ao,20525186,2931962,14660961,-38851400,20525186,20525186,35186397],p [d6,f,l,b,i,q,t0,d,a4,dQ,t1,li] [6,26389758,316116724,794442758,35185948,30000000000,1049,35183850,65973650,105559038,1049,105557538],p [ag,C,l,i,d,g,dp,d7,j,gj,gb,a0,t6] [3,344440062,1746940731,149999401,qb,fi,gy,278009981,529626757,fN,609254714,-132407476,254917556],p [ag,r,o,l,h,b,d,g,dp,d7,a0,t7,t8] [1,17593073,11728999,29228822,29322172,de,fW,au,ay,63042687,-29322172,64508319,gx],p [ag,C,l,i,d,g,j,gj,gb,a0,gk,rn,bu] [3,344440062,1746940731,149999401,qb,fi,529626757,fN,609254714,-132407476,254917556,-278009981,-13194879],p [ag,l,b,i,q,d,dp,d7,j,a0,f0,ti,tj] [1,72478465,iV,gx,au,ao,ay,48381975,6597215,-21991816,21991816,10995858,29688642],p [ag,C,l,V,b,i,q,d,dp,d7,a0,gk,tm] [1,17595371,105467388,1049,114814303,iP,au,ao,ay,39586787,-17594222,14295090,fL],p [ag,f,r,l,b,d,j,aR,a0,ap,d9,bv,aP] [1,ay,7819299,52685970,de,ao,23457148,1955424,5866272,ao,gx,27366698,au],p [ag,f,r,l,b,d,g,j,aR,a0,d9,bv,rq] [2,8796586,15638598,99507965,276542902,20011727950,10000000000,41050321,21502773,70372294,18326214,54733396,ao],p [ag,f,o,l,b,q,d,a0,d9,bv,f0,fH,rr] [3,gy,27367597,91596166,o5,fi,he,41050122,iQ,82100094,iP,3909700,60598619],p [ag,f,o,l,b,q,d,a0,d9,bv,f0,fH,dl] [3,gy,27367597,91596166,o5,fi,he,41050122,iQ,82100094,iP,64508319,60598619],p [ag,f,o,l,b,q,d,a0,d9,bv,f0,rr,fH] [3,gy,27367597,91596166,o5,fi,he,41050122,iQ,82100094,iP,60598619,3909700],p [ag,f,C,l,b,q,d,aR,a0,ap,d9,bv,dl] [1,ay,3909275,17500248,de,au,ao,1955424,5866272,ao,gx,27366698,11728574],p [ag,f,l,b,q,d,j,aR,a0,d9,bv,f0,rv] [8,35186344,421489757,1106171608,40000000000,46911800,187659181,93830391,281489176,73304856,187656388,1997,46915794],p [ag,r,l,b,i,d,g,j,aR,a0,aa,rn,bu] [1,4764930,93371819,iV,gx,fW,au,14294041,1465898,4397694,3299132,-1466547,-4398293],p [ag,r,l,b,i,d,g,j,aR,a0,aa,tD,aq] [3,14294790,280115457,387325032,iQ,qb,fi,42882123,4397694,13193082,9897396,-1348,ay],p [ag,r,l,b,i,d,g,dp,j,aR,a0,aa,tE] [1,4764930,93371819,iV,gx,fW,au,2931746,14294041,1465898,4397694,3299132,1466547],p [K,C,l,h,b,d,g,a5,t,gj,a0,lL,r5] [1,10421117416,10421121136,2800,11579284537,bZ,S,a2,17711927986,7896714593,-7896717393,3943717507,9833774751],p [K,f,C,o,b,d,aR,a0,ap,w,bd,D,aP] [3,jl,7721690830,8400,fY,bE,oJ,18324460788,bE,ql,dB,35460961288,U],p [K,f,h,b,q,d,aR,a0,w,bd,D,fH,wc] [7,13429451000,19600,191608996061,350000001400,13559381906,26538052726,95084061640,132690237590,27670979602,84015910976,15469923062,1910501956],p [K,f,C,o,b,q,d,aR,a0,w,D,rq,gn] [1,a2,6177755613,8874524251,bn,S,aj,2306301645,bF,b9,6549657648,968527279,gF],p [K,f,o,b,q,d,a0,w,bd,D,dl,f0,fH] [9,17266437000,31936922698,246354423507,450000001800,17433491022,53191442832,135389665136,35576973774,106382883864,33847424654,35757951810,88949394642],p [K,f,o,b,q,d,a0,w,bd,D,wt,wu,ly] [1,a2,fj,bn,S,aj,24277483644,b9,hv,48554967088,fg,32761540902,55101969988],p [K,f,q,d,t,a0,ap,w,s1,lP,wI,aC,gc] [29,55636297000,1450000005800,56174582182,383764541094,-472294135549,140205933951,338412142541,275394237303,229273830988,472294135549,793808697967,860556919329],p [K,C,o,b,i,d,g,aR,gj,a0,w,dY,bu] [3,17485851590,8835085866,67235236119,8835077466,gK,U,4942406392,3023913792,jw,q2,-1918494400,-5755479000],p [K,C,o,l,b,i,d,g,gj,a0,ax,aq,wN] [15,97314070734,59002648506,38311520028,291694523067,59002606506,1529055824370,jP,29946788136,-29946788136,-79078509272,oU,29654438352],p [K,C,b,i,d,aR,a0,w,ax,aq,iA,iB,aP] [3,19501794118,67353563874,14764577295,bE,ff,q6,4438902528,8063768712,a2,8953413621,5811172074,U],p [K,C,b,i,q,d,a0,w,ax,aq,iA,f0,fH] [3,1789866732,hF,dB,U,bE,5811172074,4230094155,7785357548,a2,5839019211,6019980447,11831152521],p [K,C,l,i,q,d,aR,ax,aq,iA,iB,f0,aC] [3,22476982946,97266604616,40190954081,U,bE,ht,-15737741912,a2,16528657439,56663925646,8925566484,41927187088],p [K,C,b,d,g,aR,a0,w,ax,aq,iA,lR,x1] [3,39187897178,fY,gK,U,fj,47380287558,ql,27749871772,a2,23717990916,23717982516,29529154590],p [K,C,o,b,i,d,g,a5,aR,gj,a0,w,dZ] [3,17485851590,8835085866,67235236119,8835077466,gK,U,3836984600,4942406392,3023913792,jw,q2,1918494400],p [K,C,o,b,i,q,d,a5,t,a0,ak,go,x6] [1,fg,7887435014,23419716637,hv,S,aj,a2,13819248512,-5950377656,5353748892,-5950377656,oV]]
@[reducible] def c5:_L:=[p [a8,f,l,B,az,b,i,h,d,g,t,j,ae,y,bI,ln,i8,i9] [5,fe,ho,jg,bm,jH,gG,gC,hJ,dF,oQ,jv,oK,gA,hm,hp,gD,hp],p [a8,f,l,B,az,b,i,h,d,g,t,j,ae,lo,aI,am,ib,i9] sp,p [a8,f,l,B,az,b,i,h,d,g,t,j,ae,lp,aI,ic,ga,i9] sp,p [a8,l,B,az,b,i,h,d,g,a5,j,ae,y,bI,sz,d3,sA,i9] [5,ho,jg,bm,jH,gG,gC,hJ,dF,fe,jv,oK,gA,32631304,333303406,9514728153,gD,hp],p [a7,x,M,r,o,i4,b,i,h,d,g,af,a5,t,j,i5,g8] [1,248994,89960,13248,4702327,2699342,29177927,3227488,1085719,oW,5004715674,2357837,852111,9149464,17516112,425911,6059314],p [a7,x,M,r,l,az,b,i,h,d,g,af,a5,t,j,qU,i5,i6] [10,f5,f3,fb,f6,bk,fc,dt,f9,fq,fo,fM,hd,53817496,fa,4709643,f8,bk],p [a7,x,M,r,o,b,i,h,d,g,af,a5,t,j,lm,al,g8] [6,bM,bL,21674224,6619226,hk,bQ,bO,fp,dg,bP,dr,65694152,83501936,gu,bN,bk],p [a7,x,M,r,l,az,b,i,h,d,g,af,a5,t,j,lm,al,i6] [10,f5,f3,fb,f6,bk,fc,dt,f9,fq,fo,fM,hd,53817496,fa,dc,f8,bk],p [a7,M,r,o,b,i,h,d,g,af,a5,t,j,g9,fA,y,al] [6,bL,21674224,48373794,hk,bQ,bO,fp,dg,bP,dr,23939584,83501936,bk,gu,bM,bN],p [a7,x,M,o,b,h,d,g,av,af,a5,j,qV,g9,qW,qX,al] [2,bh,bg,39309062,64536154,bj,20028187724,bW,24420028,bw,b5,35333396,274676,5938328,23664908,3587999,bi],p [a7,f,r,o,aB,b,i,h,d,g,af,j,b2,D,ie,r1,ga] [3,gv,10837112,22981102,hh,hj,ds,f7,gI,fX,fK,41750968,gu,11463825,f2,f1,f4],p [a7,f,M,C,l,i,h,d,g,af,t,j,bt,gb,ad,fA,y,al] [2,b5,bg,19288764,182264194,17827842,bj,fk,bW,bw,39340438,77838978,23491494,75702902,-23491494,16934331,bh,bi],p [a7,f,x,M,r,l,az,b,i,h,d,g,af,t,j,ad,fC,r4] [10,hd,f5,f3,fb,f6,bk,fc,dt,f9,fq,fo,fM,45296386,fa,gs,dc,f8],p [a7,f,r,l,az,b,i,h,d,g,af,t,j,ad,gW,y,bI,aV] [10,hd,fb,f6,bk,fc,dt,f9,fq,fo,fM,45296386,fa,gs,dc,f5,f3,f8],p [a7,f,x,l,b,i,h,d,g,gY,t,j,bt,ad,bb,am,dX,lF] [6,dr,bM,371915502,29572248,24763414,bO,fp,dg,bP,88875134,175224574,70048414,-55901392,-2330911,bL,bN,154243256],p [a7,f,x,C,b,h,d,g,i7,af,t,bt,ad,bb,am,dX,gc,lG] [2,b5,bh,61783108,60011136,bj,20157525916,bW,51252740,bw,99662624,2399847,-53652587,15278751,bg,bi,99241675,71216658],p [a7,f,x,r,o,b,h,d,g,gY,j,ad,D,bb,am,dX,fD,tI] [2,b5,bh,29397468,65651822,dd,bj,fk,bW,bQ,60852128,bQ,57169774,-3725337,bg,bi,dt,20047938],p [a7,f,x,r,l,b,i,h,d,g,tJ,t,j,ad,bb,am,dX,tK] [10,hd,f5,fb,f6,fc,dt,f9,fq,fo,bk,45296386,fa,gs,dc,f3,f8,65332938],p [a7,f,M,r,o,b,h,d,g,af,j,dk,ad,aa,D,aJ,y,dX] [6,dr,bL,iK,iR,hl,bO,fp,dg,bP,iU,iO,iS,iN,61127570,-11176011,bM,bN],p [a7,f,x,M,V,b,h,i7,af,gY,j,dk,ad,aa,D,bc,al,aP] [42,35788662,10457748,3778320,450690562,1811717992,45600198,105665000,18142714,80886440,894711400,158478280,450656280,69379572,427892990,78232077,17888262,210198058308],p [a7,f,x,M,B,b,h,q,g,af,ad,aa,D,bc,al,ls,ik,ij] [14,11929554,3485916,1259440,139747426,453675810,15200066,70013186936,52832500,33009718,58166238,57012808,169830326,26077359,5962754,58166238,361743516,402542510],p [a7,f,x,M,o,b,h,q,g,gY,j,ad,D,bc,al,lr,ls,bJ] [2,b5,bh,bg,57628016,dd,bj,oW,7547500,bw,58177526,14739643,37121836,3725337,bi,7349367,2674602,25118969],p [a7,f,x,M,o,az,b,h,q,g,af,dk,ad,D,bc,al,dl,w] [18,15337998,4481892,1619280,60381500,25486434,583297470,19542942,90016954632,67927500,42441066,82786314,222872508,183382710,33528033,7666398,132771598,680440750],p [a7,f,x,M,r,b,h,q,g,gY,j,dk,ad,D,bc,al,w,rH] [6,dr,bM,bL,49289366,hl,bO,gI,22642500,bP,91029732,35142938,119575836,121507570,ds,bN,91526652,45285000],p [a7,f,x,M,r,o,b,h,d,g,af,j,dk,ad,aa,D,al,im] [6,dr,bM,bL,iK,iR,hl,bO,fp,dg,bP,iU,iO,iS,iN,61127570,bN,ds],p [a7,x,M,r,l,az,b,i,h,d,g,af,j,ad,dY,bu,aV,tR] [10,f5,f3,fb,f6,bk,fc,dt,f9,fq,fo,fM,fa,gs,-53817496,-8521110,f8,dc],p [a7,M,r,l,az,b,i,h,d,g,af,j,ad,dY,bu,aV,tS,y] [10,f3,fb,f6,bk,fc,dt,f9,fq,fo,fM,fa,gs,-53817496,-8521110,f8,dc,f5],p [a7,x,M,r,o,b,h,d,g,af,j,dk,ad,aa,dY,bu,aV,tT] [6,bM,bL,iK,iR,hl,bO,fp,dg,bP,iU,iO,iS,iN,56014904,-5112666,bN,ds],p [a7,x,M,r,l,az,b,i,h,d,g,af,j,ad,ax,aq,aV,rh] [10,f5,f3,fb,f6,bk,fc,dt,f9,fq,fo,fM,fa,gs,-50977126,2840370,f8,dc],p [a7,r,az,b,i,h,d,g,i7,af,j,dk,aa,ax,aq,aV,y,bI] [3,28466846,2719362,hj,ds,f7,30021574614,fX,5307690,fK,26796918,2675684,3617385,-943133,852111,f4,f2,f1],p [a7,x,M,r,o,b,h,d,g,af,j,dk,ad,aa,ax,aq,aV,ri] [6,bM,bL,iK,iR,hl,bO,fp,dg,bP,iU,iO,iS,iN,57719126,b5,bN,ds],p [a7,x,M,r,l,b,i,h,d,g,af,a5,j,bt,ad,aa,dZ,aV] [3,f2,f1,33818214,13422098,80688866,5824643,f7,gI,fX,fK,761089,24121234,5351368,-5351368,dc,1795244,f4]]
@[reducible] def c6:_L:=[p [V,qS,qT,sx,sy] [4,4,4,1,4],p [b3,V,aw,d,fE,fF,sF] [5,3,3,3,4,1,6],p [b3,o,il,sK,gf,r9] [2,1,1,1,-3,1],p [fE,rb,sO,rc,sP,rd] [4,-2,1,2,4,2],p [dm,il,sV,gf,r9] [1,1,1,-5,1],p [V,ts,lq,tt,rw,tu,tv] [4,2,1,2,1,2,3],p [V,tO,r7,lq,rw,tP,tQ] [1,1,4,-2,1,1,3],p [b3,fE,fF,aC,lM,rR,iy] [19,8,2,3,3,6,12],p [b3,lN,aC,rZ,lM,lO,ws] [19,2,5,8,5,8,10],p [b3,V,aw,d,fF,s2,wM] [5,3,3,3,1,-4,6],p [V,aw,dm,fF,s2,rR,wS] [3,2,1,1,-4,3,6],p [V,qS,qT,x9,xa] [4,4,4,1,4],p [fE,rb,xA,rc,xB,rd] [4,-2,1,2,4,2]]
@[reducible] def c7:_L:=[p [V,lv,fE,dm,fF,rg,lw,lx] [3,3,4,3,1,2,3,8],p [V,aw,d5,iq,rs,rt,tx,ru] qw,p [V,aw,r,gZ,gg,d4,tL,tM] [3,3,5,6,1,-1,1,9],p [ix,iq,aC,gm,dn,h1,gi,h2] [9,2,5,5,8,5,2,10],p [b3,gZ,d4,lN,aC,lM,lO,wq] [29,12,-10,2,5,5,18,10],p [V,aw,gZ,dm,gg,d4,ra,iy] [6,4,2,2,2,3,3,3],p [b3,V,aw,lv,fE,fF,lw,iy] [5,3,3,3,4,1,3,6],p [V,aw,d5,iq,gm,dn,gi,s0] qw,p [V,lv,fE,dm,fF,lw,rg,lx] [3,3,4,3,1,3,2,8],p [V,aw,d5,iq,gm,dn,wH,h2] qw,p [V,aw,dm,gg,d4,lQ,wR,C] [3,2,1,1,6,8,6,3],p [V,aw,dm,gg,d4,lQ,wX,wY] [3,2,1,1,3,2,3,3],p [b3,aw,d4,il,gf,s4,lQ,x8] [3,1,-1,1,-5,-1,-2,3],p [l,V,lB,ip,xh,lS,se,b1] [28,4,4,12,-1,4,12,12],p [b3,aw,gZ,d4,il,iy,gf,s4] [3,1,2,-1,1,3,-5,-1],p [V,dm,gg,d4,rZ,xm,lx,lz] [3,3,1,3,2,3,3,2]]
@[reducible] def c8:_L:=[p [l,B,fB,V,ig,r3,ih,ii,sD] sq,p [l,B,fB,V,ig,r3,ih,ii,sE] sq,p [V,sL,dm,gg,d4,ra,sM] [3,1,3,1,2,2,1],p [V,aw,d5,gh,fG,dn,lu,sN] [12,8,4,4,12,8,3,12],p [l,B,fB,V,ig,ih,ii,ro,te] [14,6,1,2,2,5,-1,2,-2],p [l,B,fB,V,ig,ih,ii,ro,tf] [14,6,1,2,2,5,-1,2,2],p [V,d5,fG,rs,rt,tp,tq,ru] [12,8,2,3,4,2,4,6],p [ix,gh,fG,aC,gm,dn,h1,h2] [7,2,6,3,3,4,3,6],p [b3,V,aw,wF,gZ,d4,lN,lO,wG] [7,5,5,5,6,-5,1,9,5],p [ix,gh,fG,dn,lU,h1,aC,h2] [14,4,12,8,-3,6,6,12],p [V,aw,d5,gh,fG,dn,lU,s0] [12,8,4,4,12,8,-3,12]]
@[reducible] def c9:_L:=[p [aU,f,b,i,F,br,d,a3,aO,ai,a4,h,y,am,aP] [3,aM,28843783169,3510647209,aG,3510652309,2430066888,7021293218,2430071988,oo,-472717714,aE,aF,aH,U],p [aU,f,r,l,aB,i,F,q,g,a3,a4,h,y,am,g6] [1,b6,15679321893,53713080165,11594835822,b8,aZ,jI,j4,20784807125,-8987354234,aX,aY,b0,fl],p [aU,f,o,b,F,q,br,d,aO,a4,h,y,am,hZ,dQ] [1,b6,fQ,b8,aZ,S,1500,9400941768,5105483732,1797455892,aX,aY,b0,4295459536,aS],p [aU,f,B,b,i,F,q,g,a4,h,y,am,dR,w,li] [3,aM,6236480491,fl,aS,aG,148784962056,1215038544,1096907740,aE,aF,aH,bm,oO,15316455696],p [aU,f,l,b,F,q,g,a3,ai,a4,h,y,am,dR,gS] [1,b6,hr,b8,aZ,jI,j4,ox,aS,-2498004044,aX,aY,b0,fd,fS],p [aU,f,l,b,i,d,g,a3,aO,ai,a4,h,y,t,dS] [3,aM,7021304618,28843783169,3510647209,309451372706,U,7021293218,5940724297,oo,-472717714,aE,aF,aG,aH],p [aU,f,a9,aQ,l,B,aB,b,F,d,g,a3,ai,i2,dj] [1,b6,aX,aY,hr,fS,fd,b8,aZ,dD,S,ob,aS,-624501011,b0],p [aU,f,a9,aQ,l,B,aB,b,d,g,a3,ai,i2,t,dS] [1,b6,aX,aY,hr,fS,fd,b8,dD,S,ob,aS,-624501011,aZ,b0],p [aU,f,a9,aQ,l,B,aB,b,F,d,g,a3,ai,qR,dT] [1,b6,aX,aY,hr,fS,fd,b8,aZ,dD,S,ob,aS,o8,b0],p [aU,f,a9,C,o,b,i,F,d,g,a3,dU,i3,x,M] [3,aM,aE,1865393048,hn,fl,aS,aG,dG,U,jy,bm,1955611191,aF,aH],p [aU,f,a9,aQ,C,o,b,i,d,g,a3,dU,i3,t,dS] [3,aM,aE,aF,1865393048,hn,fl,aS,dG,U,jy,bm,1955611191,aG,aH],p [aU,f,a9,aQ,o,b,i,F,d,g,a3,dV,gU,dW,gV] [3,aM,aE,aF,oo,29679018434,2675411944,aG,dG,U,10210966664,4860143976,274814678,aH,5105489032],p [aL,f,o,b,F,q,a4,h,y,fJ,ak,s5,b1,g7,i1] [1,fR,fQ,b8,10,S,-5745688039,gB,gz,bl,jr,bl,j8,5105485232,oT],p [aL,f,B,b,F,q,g,a3,aO,ai,a4,h,y,iC,iD] [2,hq,2581242047,hE,20,99158179011,841821389,2581248047,897606069,hz,403237964,iY,iT,5162497694,2581248847],p [aL,f,a9,C,b,i,F,q,g,a3,bK,b4,w,iC,iD] [12,bX,bU,43755114916,jJ,fh,an,gL,10436564748,17510707868,10273762405,bT,51163970916,68674724384,jE],p [ab,x,B,b,i,h,d,g,av,a5,t,j,bK,gq,s9] [12,bU,33106768620,jJ,fh,an,1195953484028,dH,16826608724,bX,56211060452,18741301440,10273762405,bT,jE],p [ab,x,o,b,i,h,d,g,av,a5,j,g9,ll,sa,iF] [12,bU,23104291832,jJ,fh,an,1207186554388,dH,28059679084,bX,40614999700,12463663932,21873698260,406773247,bT],p [ab,f,o,b,i,h,d,g,av,j,ae,D,aI,h5,gV] [3,gE,8891988941,df,bl,30,298680722614,U,3899003788,13269665908,db,5770157313,dw,du,hC],p [ab,f,r,l,b,i,h,d,g,j,ae,bs,D,ie,sb] [3,gE,o4,oA,df,bl,30,jN,U,jj,db,hC,5770157313,dw,du],p [ab,f,x,o,B,b,i,h,d,g,j,D,bb,dj,fD] [12,bX,bU,51163970916,15596015152,jJ,fh,an,jQ,dH,53078663632,23080629252,db,bT,jE]]
@[reducible] def c10:_L:=[p [ag,f,r,l,b,q,d,lC,j,a0,bv,fH,tr,lD] [1,ay,29322072,45355714,de,au,ao,1710661,6841595,7574636,15149222,9285297,1710661,18326214],p [ag,f,l,b,q,d,lC,j,a0,ap,d9,bv,tw,rv] [4,17593172,226383277,553085804,20000000000,23455900,15639397,109467989,-15639397,31276797,36652428,93828194,15639397,23457897],p [rU,f,C,b,F,d,rV,rW,w,rX,wh,wi,gn,gc] [40,76739720000,840260864834,0xfeeda29738,2000000008000,77482182320,-98824962150,122394435002,0xf323e74bec,291927807708,9882496215,19764992430,711539615480,350387595918],p [K,f,o,b,q,d,iz,a0,w,bd,D,dl,fD,wj] sr,p [K,f,q,d,lC,a0,ap,w,bd,D,dl,wk,aC,wl] [44,84413692000,2200000008800,85230400552,182445428146,-182445428146,450121256844,1106940436496,860556919329,1435594162284,175647998112,182445428146,1204399403812,1373250095090],p [K,f,o,b,q,d,iz,a0,w,bd,D,dl,bJ,rY] sr,p [K,f,o,b,q,d,iz,aR,a0,w,D,rY,bJ,gn] [5,oU,62905888094,136863568615,dF,9685272790,23375903234,5353752612,39437161070,105828686180,57459310692,23375903234,37066533678,39529970860],p [rU,f,l,F,d,j,rV,rW,bd,rX,wv,ww,wx,aC] [129,247485597000,0x9ecc246e19e,6450000025800,249880037982,0xc68799cf0b2,904402581644,2904862399034,4973724148434,0xc36825a7538,223189376217,211544299441,223189376217,3531080070267],p [K,f,b,q,d,iz,j,a0,w,D,bJ,lP,gd,wL] [1,a2,48519895521,S,aj,bF,5353752612,bF,15811984624,15774864228,13837809870,gF,21147181798,bF],p [aL,f,b,i,F,br,d,a3,aO,ai,a4,h,y,aP] [1,fR,9924394977,860415149,10,860416849,1739424058,1720829898,1739425758,784812727,-658799567,gB,gz,S],p [aL,f,r,l,aB,i,F,q,g,a3,a4,h,y,g6] [1,fR,15679321893,53713080165,12524237584,b8,10,49130286471,869713729,20784807125,-9798381817,gB,gz,df],p [aL,f,o,b,F,q,br,d,aO,a4,h,y,hZ,dQ] [1,fR,fQ,b8,10,S,1500,8471540006,5105483732,986428309,gB,gz,3366057774,bl],p [aL,f,B,b,i,F,q,g,a4,h,y,dR,w,li] [3,gE,jj,df,bl,30,147390859413,2609141187,db,dw,du,hC,12790992729,15316455696],p [aL,f,b,F,q,g,a3,ai,a4,h,y,dR,w,gS] [1,fR,b8,10,49130286471,869713729,2581245047,bl,o0,gB,gz,j8,897606069,j6],p [aL,f,a9,r,l,B,b,F,d,g,aO,ai,s6,s7] [4,dz,dx,1600,10324995388,10324980188,gJ,40,406957711432,g0,hA,fh,610135653,dv],p [aL,f,a9,C,b,F,d,g,gl,a3,dV,dU,b4,s8] [4,dz,dx,ot,gJ,40,394725934546,g0,1683642778,17282690020,11780589918,hA,dv,o7],p [aL,f,a9,C,b,i,F,gl,a3,b4,gp,h3,w,aP] [12,bX,bU,9417752724,122911198648,oL,an,q8,24468417700,bT,27379652360,5155491233,72037100412,dH],p [aL,f,a9,o,b,i,F,q,g,b4,gp,h3,w,xn] [4,dz,dx,ot,43139239704,800,40,hH,jh,dv,20421940928,4542344613,40843866656,13464230296],p [aL,f,a9,C,l,b,i,F,q,g,a3,bK,b4,xo] [4,dz,dx,ot,17282705220,32928269240,10210971264,40,hH,jh,17282690020,o7,dv,17168681096],p [aL,f,a9,o,b,F,q,bK,b4,fB,ak,gX,b1,g7] [4,dz,dx,3139252508,gJ,40,g0,o7,dv,17168681096,40843869856,10210971264,hA,20421940928],p [aL,f,a9,o,b,F,d,g,a3,bK,b4,gp,rO,lE] [4,dz,dx,23561186636,gJ,40,393042291768,g0,20421934128,563138919,dv,6800,fh,20421935728]]
@[reducible] def c11:_L:=[p [ab,f,B,b,i,h,d,g,av,t,j,ae,xq,aI,M,h9] [3,gE,oS,df,bl,30,qq,U,oz,11398523783,oE,db,hw,dw,du,hw],p [ab,f,C,B,b,h,d,g,t,ae,xr,aI,h5,h9,xs,xt] [2,hq,8657039678,20421934928,hE,20,hH,100000000400,40136350822,-4759259730,10995780591,iY,iT,10995780591,11780589918,hz],p [ab,B,b,i,h,d,g,av,a5,j,ae,xy,d3,iJ,h9,xz] [3,oS,df,bl,30,qq,U,oz,gE,oE,db,dw,og,du,hw,3218275427],p [ab,r,l,b,i,h,d,g,j,ae,bs,d3,iJ,gr,sk,bu] [3,o4,oA,df,bl,30,jN,U,jj,db,hC,og,du,dw,oa,-2654241330],p [ab,r,l,b,i,h,d,g,j,ae,bs,iJ,gr,sk,ax,aq] [3,o4,oA,df,bl,30,jN,U,jj,db,hC,du,dw,oa,-294916295,fR],p [ab,l,b,i,h,br,d,g,a5,j,ae,bs,iJ,h9,gr,dZ] [3,569249623,df,bl,30,1166930117,jN,U,1474577925,5852255477,db,5942831921,du,oa,dw,og],p [ab,f,l,B,i,h,d,g,t,j,bf,gb,a6,fA,y,dS] [12,bX,343975259964,80385533052,29223820840,an,jQ,dH,77113271420,68838251776,50096950336,147472665104,-50096950336,32521495993,bU,bT],p [ab,f,x,B,b,i,h,d,g,aA,t,j,bf,a6,fC,h7] [20,q4,on,3101783792,164071225580,16147373508,ar,qv,qu,q3,30207008964,48974304116,q5,-34337362192,fU,od],p [ab,f,B,b,i,h,d,g,aA,t,j,bf,a6,gW,y,M] [20,q4,3101783792,164071225580,16147373508,ar,qv,qu,q3,30207008964,48974304116,q5,-34337362192,fU,on,od],p [ab,f,x,l,b,i,h,d,g,t,j,bf,a6,bb,dj,lF] [6,5308482660,j5,11216563878,40192766526,1214321578,60,gL,hI,11761458026,21021537046,11650886326,-11650886326,1176062069,j1,6748388342],p [ab,f,x,C,b,h,d,g,aA,t,bf,a6,bb,dj,gc,lG] [4,dz,dx,55925919368,39999987996,40,496738386288,g0,34565364840,64576439104,1569626254,-36134991094,9627769519,dv,63742646102,44890345028],p [ab,f,B,b,h,aA,j,dq,a6,aa,D,aJ,y,aW,w,aP] [12,bX,jk,hG,an,hA,32205534136,fh,33434988256,hA,jF,lV,bU,bT,49810410012,dH],p [ab,f,b,h,q,g,a6,D,aJ,y,aW,w,h8,sf,ij,ik] [4,dz,gJ,40,hH,jh,hz,21157775780,o0,dx,dv,39274243602,5162490094,1569626254,17913689074,4223862894],p [ab,f,r,o,b,h,q,g,a6,D,aJ,y,aW,w,h8,bJ] [4,dz,13204810312,3139252508,gJ,40,hH,jh,hz,21157775780,o0,dx,dv,40843869856,hz,13689826180],p [ab,f,o,aK,h,q,g,dq,a6,D,aJ,y,aW,w,dl,aC] [36,31850895960,335387426704,31309694244,360,1768690312956,31309694244,50829262836,121178094264,108281024940,-21416668785,4039267104,1769494212,403279217756,35684389052,388253164536],p [ab,f,r,b,h,q,g,j,dq,a6,D,aJ,y,aW,w,bJ] [12,bX,22103723068,hG,an,gL,10436564748,30974940564,fh,40392698088,50009094644,lV,bU,bT,91556669004,q8],p [ab,f,B,b,h,q,j,a6,aa,D,aJ,y,aW,ak,gT,b1] [12,bX,jk,hG,an,dH,18741301440,oL,33886175224,jF,lV,bU,bT,-37481509028,oL,q8],p [ab,f,x,B,b,h,d,g,j,dq,a6,aa,ap,D,bc,sh] [12,bX,bU,jk,hG,an,jQ,dH,25247824304,2474447354,7423342062,22889167251,2016037755,jF,7138889595,bT],p [ab,f,x,B,b,h,d,g,j,dq,a6,aa,ap,D,iF,im] [12,bX,bU,jk,hG,an,jQ,dH,25247824304,2474447354,7423342062,22889167251,2016037755,jF,bT,7138889595],p [ab,x,l,aK,b,i,h,d,g,j,bf,a6,aa,dY,bu,dT] [6,j5,ol,oe,52326783166,1895701600,60,gL,hI,q1,5243187995,lX,fU,-6298684090,-5308482660,j1],p [ab,x,l,aK,b,i,h,d,g,j,bf,a6,aa,ax,aq,dT] [6,j5,ol,oe,52326783166,1895701600,60,gL,hI,q1,5243187995,lX,fU,-4529189870,hq,j1],p [ab,x,r,l,b,i,h,d,g,j,bf,a6,aa,si,dZ,dT] [6,j5,oe,ol,51304713133,873631567,60,gL,hI,q1,6265258028,lX,fU,990201430,5308482660,j1]]
@[reducible] def c12:_L:=[p [K,f,C,o,b,q,d,t,w,bJ,gn,wr] [1,a2,hs,fj,bn,S,aj,ar,b9,ff,gF,bF],p [K,f,C,b,q,d,ap,w,bd,D,gd,gn] [1,a2,4609948142,33480870119,S,aj,aj,b9,898920288,7748218032,6108156396,oJ],p [K,f,r,o,q,d,t,w,bd,aC,fD,wJ] [1,a2,5372314570,43166142909,S,aj,ar,b9,hv,bn,13856371828,jz],p [K,f,o,q,d,ap,w,bd,D,s1,aC,wK] [3,jl,74425291684,U,bE,10392278871,61941340364,dB,41569114884,1555871344,fY,4581115197],p [K,o,b,i,d,g,w,ax,aq,wO,wP,wQ] [3,31263343848,74059669314,8058471855,gK,U,31263324288,lZ,a2,23204863593,gH,3800519403],p [K,C,l,B,i,q,d,ax,aq,iB,wZ,x0] [3,gH,381831347748,116855994780,fY,U,bE,lZ,a2,140518299822,58455844527,q6],p [K,o,b,d,g,ap,w,ax,aq,lR,x2,s3] [15,118589954580,410590705845,1529055824370,jP,23662296642,317486058540,75464253568,oU,118589912580,85329787314,79936265586],p [K,C,o,b,d,g,w,ax,aq,lR,x3,x4] [3,gH,47380287558,fY,gK,U,ql,lZ,a2,23717982516,q6,23662296642],p [K,C,o,b,i,d,g,ap,w,ax,aq,x5] [3,16526605290,1348388832,hF,dB,gK,U,4462783242,q2,14014146368,a2,10510610826]]
@[reducible] def c13:_L:=[p [d6,f,l,B,b,i,br,d,a3,a4,aP] [3,gy,263616351,750,j3,35186147,fL,he,35184547,15393652,fi],p [d6,f,l,B,aB,i,q,d,a3,a4,g6] [1,ay,847128529,247220980,fN,de,au,ao,hf,-121411518,j3],p [d6,f,o,l,b,q,br,d,a4,dQ,hZ] [1,ay,11728999,29228822,de,au,hf,ao,16859933,35186147,23456898],p [d6,f,l,b,i,q,d,a3,ai,a4,gS] [1,ay,105466339,fN,ao,au,ao,17593173,fL,-6598264,17594472],p [d6,f,C,o,l,b,i,q,d,a4,rj] [1,ay,hf,1049,52684722,fN,ao,au,ao,10995958,fL],p [d6,f,r,l,B,b,i,d,g,ai,t4] [1,ay,1299,105466339,17593173,fN,ao,fW,au,fL,3299132],p [d6,f,l,B,i4,b,i,d,g,a3,t5] [1,ay,70277895,250,fL,fN,ao,fW,au,hf,5497979],p [lH,f,o,l,b,i,d,g,aO,ai,a4] [1,a2,1937057758,6547006420,25435658765,1937054958,101937055758,S,400,9982261512,-4031884256],p [lH,f,r,o,l,b,i,d,g,ai,tU] [1,a2,800,ok,6547006420,jB,aj,bZ,S,jq,2015942528],p [lH,f,C,V,b,i,d,g,a3,dU,tV] [1,a2,9874426524,2044892746,24153131007,oH,bZ,S,o2,ov,ht]]
@[reducible] def c14:_L:=[p [a1,f,r,aK,b,i,h,d,g,aA,O,t,j,ae,y,ln,iG,iH] [4,bD,jx,oy,jG,jn,40,qt,dE,os,bV,jm,oX,4091104564,bz,j7,bx,j7],p [a1,f,r,o,b,i,h,d,g,O,t,j,ae,y,ln,iG,h4] [6,hx,oh,oR,qk,fV,60,d0,g1,fT,22231615084,qc,o1,fP,dA,fO,dA],p [a1,f,r,aK,b,i,h,d,g,aA,O,t,j,ae,lo,aI,M,iH] ss,p [a1,f,r,o,b,i,h,d,g,O,t,j,ae,lo,aI,M,h4] st,p [a1,f,r,aK,b,i,h,d,g,aA,O,t,j,ae,lp,aI,h5,iH] ss,p [a1,f,r,o,b,i,h,d,g,O,t,j,ae,lp,aI,h5,h4] st,p [a1,r,o,aK,b,i,h,d,g,O,a5,j,b2,bs,sc,d3,h6,iH] [6,17991447318,50722215,8533547736,qj,hB,60,d0,g1,fT,hx,17067072678,2544064405,2621320090,fP,10871659002,fO,2133386934],p [a1,r,o,b,i,h,d,g,O,a5,j,ae,sc,d3,h6,h4,xd] [6,oh,oR,qk,fV,60,d0,g1,fT,hx,qc,o1,fP,2338111266,fO,dA,6288562891],p [a1,r,l,b,i,h,d,g,O,j,ae,bs,d3,h6,gr,sd,bu] [3,oY,oC,qa,hu,30,jO,jM,jd,oB,hb,dA,1169055633,iW,j2,o9,-2630373873],p [a1,r,l,b,i,h,d,g,O,j,ae,bs,h6,gr,sd,ax,aq] [3,oY,oC,qa,hu,30,jO,jM,jd,oB,hb,dA,iW,j2,o9,-292264342,oc],p [a1,r,io,b,i,h,d,g,O,a5,j,ae,bs,h6,h4,gr,dZ] [3,10943734145,366289963,29742327883,2662986686,30,jO,jM,jd,1461318240,6585525853,hb,6594341052,iW,o9,j2,1169055633]]
@[reducible] def c15:_L:=[p [V,re,d5,gh,fG,dn,lu,gi,sQ,rf] [3,1,3,1,4,4,1,2,4,1],p [l,V,lB,ip,rm,t9,ta,tb,tc,td] [7,1,1,3,5,1,8,3,5,10],p [ix,iu,aC,rS,h1,rT,gi,wn,wo,wp] [23,20,21,40,1,1,20,40,2,30],p [V,re,d5,gh,fG,gm,dn,rf,gi,h2] [3,1,3,1,4,2,4,1,2,4],p [l,V,lB,ip,rm,wT,iB,wU,wV,wW] [7,1,1,3,-3,-6,2,3,3,5]]
@[reducible] def c16:_L:=[p [a7,f,r,l,az,b,i,h,d,g,af,t,j,b2,y,bI,rx,i8,ir] [5,4260555,35486406,10411826,hh,143400390,18626685,5428595,qi,q9,11789185,22648193,52160394,dc,1244970,449800,hc,2129555,hc],p [a7,f,r,o,b,i,h,d,g,af,t,j,b2,y,bI,rx,i8,it] [3,gv,10837112,2103818,hj,ds,f7,gI,fX,fK,30290743,41750968,gu,f2,f1,iL,f4,iL],p [a7,f,r,l,az,b,i,h,d,g,af,t,j,b2,ry,aI,am,ib,ir] su,p [a7,f,r,o,b,i,h,d,g,af,t,j,b2,ry,aI,am,ib,it] sv,p [a7,f,r,l,az,b,i,h,d,g,af,t,j,b2,rz,aI,ic,ga,ir] su,p [a7,f,r,o,b,i,h,d,g,af,t,j,b2,rz,aI,ic,ga,it] sv,p [a7,r,l,az,b,i,h,d,g,af,a5,j,ae,y,bI,rA,d3,rB,ir] [5,44455159,1443073,hh,134431637,27595438,5428595,qi,q9,11789185,4260555,43191641,17937506,284759,449800,960211,26908748,2129555,hc],p [a7,r,l,b,i,h,d,g,af,a5,j,b2,bs,rA,tH,d3,rB,it] [3,26673558,11628810,hj,ds,f7,gI,fX,fK,gv,25914522,gu,13732628,f2,f1,5381820,f4,3572328]]
@[reducible] def c17:_L:=[p [aB,r7,lq,sG,sH,sI] [2,2,-1,1,1,4],p [V,aw,iv,w,iw] [2,2,2,2,1],p [V,aw,iv,rJ,iw] [2,2,2,2,1],p [aw,iv,rJ,gf,iw] [2,2,2,-2,1],p [aw,iv,w7,gf,iw] [2,2,2,-2,1],p [b3,V,aw,xu,xv,xw] [2,7,3,1,2,3]]
@[reducible] def c18:_L:=[p [tg,rp,th] [1,1,1]]
@[reducible] def c19:_L:=[p [tn,rp] [1,1],p [xe,xf] [1,1]]
@[reducible] def c20:_L:=[p [a1,x,r,l,aK,b,i,h,d,g,O,j,a6,aa,dY,bu,dT] [6,fP,20560482043,oq,oI,qj,hB,60,d0,g1,fT,q0,lY,oF,-5835033982,-5260747746,fO],p [a1,x,r,l,aK,b,i,h,d,g,O,j,a6,aa,ax,aq,dT] [6,fP,20560482043,oq,oI,qj,hB,60,d0,g1,fT,q0,lY,oF,-4081451400,bC,fO],p [a1,x,r,l,b,i,h,d,g,O,j,bf,a6,aa,si,dZ,dT] [6,fP,26575717269,oq,51703809181,1076349505,60,d0,g1,fT,q0,oI,lY,oF,574286236,hx,fO],p [ab,f,B,aK,b,i,h,d,g,aA,t,j,ae,y,qY,iG,iI] [5,oD,5210146377,4434700429,45452506824,oT,50,503751785067,dF,4149640119,7551752241,oP,fU,o6,jc,o3,jc],p [ab,f,B,aK,b,i,h,d,g,aA,t,j,ae,qZ,aI,M,iI] sw,p [ab,f,B,aK,b,i,h,d,g,aA,t,j,ae,r0,aI,h5,iI] sw,p [ab,C,aK,b,i,h,br,d,g,aA,a5,j,ae,r2,d3,xx,iI] [1,377009877,31915145,9185504136,1599305990,10,475013856,102460406895,S,1399944651,fR,2413798853,818982115,gB,1825080931,gz,357964949]]
@[reducible] def c21:_L:=[p [b3,b,r8,w,gd] [3,2,1,1,2],p [w3,w4,w5,dQ,w6] [2,1,1,3,2],p [b3,b,w,r8,gd] [3,2,1,1,2]]
@[reducible] def c22:_L:=[p [aB,V,rC,rD,d5,iu,lu,rE,rF,tN,rG] [19,21,45,80,21,-40,10,1,45,1,100],p [wd,iu,we,aC,gm,rS,h1,rT,gi,wf,wg] [1460,1170,114,894,580,2796,314,29,1874,58,1460],p [aB,V,rC,rD,d5,iu,lU,rE,rF,xl,rG] [19,21,45,80,21,-40,-10,1,45,1,100]]
@[reducible] def c23:_L:=[p [K,C,o,b,i,q,d,a5,a0,ak,go,lL,x7] [1,fg,977810758,19964904509,7407809214,S,aj,a2,959246600,-8465499620,959246600,3454812128,7389247856],p [K,f,C,o,b,q,d,a0,aa,ak,go,bd,D] [3,jl,gH,17730489344,fY,U,bE,17730480944,29649798214,-55101981148,17730480944,dB,35460961288],p [K,C,o,b,i,q,d,a0,aa,ak,go,dY,bu] [3,gH,13777492258,hF,dB,U,bE,jb,oV,-23478004460,jb,-1918494400,-5755479000],p [K,o,b,i,q,d,j,a0,ak,go,ax,aq,s3] [3,27864571620,hF,dB,U,bE,4202266578,jw,11858980098,jw,19769624168,a2,29654438352],p [K,C,o,b,i,q,d,a5,a0,aa,ak,go,dZ] [3,gH,13777492258,hF,dB,U,bE,3836984600,jb,oV,-23478004460,jb,1918494400]]
@[reducible] def c24:_L:=[p [l,b,wy,ip,wz,wA,wB,wC,lP,wD,gd,wE] [60,39,15,60,20,40,1,20,40,1,39,15]]
@[reducible] def c25:_L:=[p [tY,tZ,w0,w1] [2,2,6,1]]
end _FC_CompanionHaX64
end
open _FC_CompanionHaX64 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25)
private theorem _K0:FQ.allOk 15 c0=true:=by decide +kernel
private theorem _K1:FQ.allOk 16 c1=true:=by decide +kernel
private theorem _K2:FQ.allOk 11 c2=true:=by decide +kernel
private theorem _K3:FQ.allOk 16 c3=true:=by decide +kernel
private theorem _K4:FQ.allOk 12 c4=true:=by decide +kernel
private theorem _K5:FQ.allOk 17 c5=true:=by decide +kernel
private theorem _K6:FQ.allOk 6 c6=true:=by decide +kernel
private theorem _K7:FQ.allOk 7 c7=true:=by decide +kernel
private theorem _K8:FQ.allOk 8 c8=true:=by decide +kernel
private theorem _K9:FQ.allOk 14 c9=true:=by decide +kernel
private theorem _K10:FQ.allOk 13 c10=true:=by decide +kernel
private theorem _K11:FQ.allOk 15 c11=true:=by decide +kernel
private theorem _K12:FQ.allOk 11 c12=true:=by decide +kernel
private theorem _K13:FQ.allOkB 2199023255552 10 c13=true:=by decide +kernel
private theorem _K14:FQ.allOk 17 c14=true:=by decide +kernel
private theorem _K15:FQ.allOk 9 c15=true:=by decide +kernel
private theorem _K16:FQ.allOk 18 c16=true:=by decide +kernel
private theorem _K17:FQ.allOk 5 c17=true:=by decide +kernel
private theorem _K18:FQ.allOk 2 c18=true:=by decide +kernel
private theorem _K19:FQ.allOk 1 c19=true:=by decide +kernel
private theorem _K20:FQ.allOk 16 c20=true:=by decide +kernel
private theorem _K21:FQ.allOk 4 c21=true:=by decide +kernel
private theorem _K22:FQ.allOk 10 c22=true:=by decide +kernel
private theorem _K23:FQ.allOk 12 c23=true:=by decide +kernel
private theorem _K24:FQ.allOk 11 c24=true:=by decide +kernel
private theorem _K25:FQ.allOk 3 c25=true:=by decide +kernel
@[reducible] private noncomputable def _AE(P:Prop)(env:List Int)(rs:List FQ.R):Prop:=@List.rec FQ.R (fun _=>Prop) P (fun r _ ih=>FQ.rden env r→ih) rs
private theorem _ae{P:Prop}(env:List Int):∀rs:List FQ.R,FQ.ApplyRows env rs→_AE P env rs|[],h=>False.elim h|_::rs,h=>fun hr=>_ae env rs (h hr)
private abbrev _P:=@FQ.S.P
private theorem _0{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c0 i).rs:=FQ.f15 _K0 i
private theorem _1{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c1 i).rs:=FQ.f16 _K1 i
private theorem _2{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] (FQ.getC c2 i).rs:=FQ.f11 _K2 i
private theorem _3{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c3 i).rs:=FQ.f16 _K3 i
private theorem _4{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] (FQ.getC c4 i).rs:=FQ.f12 _K4 i
private theorem _5{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (FQ.getC c5 i).rs:=FQ.f17 _K5 i
private theorem _6{P:Prop}{x0 x1 x2 x3 x4 x5:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5] (FQ.getC c6 i).rs:=_ae [x0,x1,x2,x3,x4,x5] _ (FQ.f6 _K6 i)
private theorem _7{P:Prop}{x0 x1 x2 x3 x4 x5 x6:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6] (FQ.getC c7 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6] _ (FQ.f7 _K7 i)
private theorem _8{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7] (FQ.getC c8 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7] _ (FQ.f8 _K8 i)
private theorem _9{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (FQ.getC c9 i).rs:=FQ.f14 _K9 i
private theorem _10{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c10 i).rs:=FQ.f13 _K10 i
private theorem _11{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c11 i).rs:=FQ.f15 _K11 i
private theorem _12{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] (FQ.getC c12 i).rs:=FQ.f11 _K12 i
private theorem _13{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] (FQ.getC c13 i).rs:=FQ.fB10 _K13 i
private theorem _14{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (FQ.getC c14 i).rs:=FQ.f17 _K14 i
private theorem _15{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8] (FQ.getC c15 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8] _ (FQ.f9 _K15 i)
private theorem _16{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] (FQ.getC c16 i).rs:=FQ.f18 _K16 i
private theorem _17{P:Prop}{x0 x1 x2 x3 x4:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4] (FQ.getC c17 i).rs:=_ae [x0,x1,x2,x3,x4] _ (FQ.f5 _K17 i)
private theorem _18{P:Prop}{x0 x1:Int}(i:Nat):_AE P [x0,x1] (FQ.getC c18 i).rs:=_ae [x0,x1] _ (FQ.f2 _K18 i)
private theorem _19{P:Prop}{x0:Int}(i:Nat):_AE P [x0] (FQ.getC c19 i).rs:=_ae [x0] _ (FQ.f1 _K19 i)
private theorem _20{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c20 i).rs:=FQ.f16 _K20 i
private theorem _21{P:Prop}{x0 x1 x2 x3:Int}(i:Nat):_AE P [x0,x1,x2,x3] (FQ.getC c21 i).rs:=_ae [x0,x1,x2,x3] _ (FQ.f4 _K21 i)
private theorem _22{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] (FQ.getC c22 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] _ (FQ.f10 _K22 i)
private theorem _23{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] (FQ.getC c23 i).rs:=FQ.f12 _K23 i
private theorem _24{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] (FQ.getC c24 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] _ (FQ.f11 _K24 i)
private theorem _25{P:Prop}{x0 x1 x2:Int}(i:Nat):_AE P [x0,x1,x2] (FQ.getC c25 i).rs:=_ae [x0,x1,x2] _ (FQ.f3 _K25 i)
end _FQCerts
section ProofsJoinPayP64x72
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem jpayP64x534:Rules53 .p 64 ⟨11569623253,784813127,-10210967464,2498004044,2607481588,-5105485232,-1797455892,0,316535647,7402002839,0,50000000200,-1103804826,101663167,18848923,73186942,134808085⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.bi;have C:=h.cz;have D:=h.so;have F:=h.pay.pole.1;have J:=h.q.hv.1;have K:=h.q.hL;have V:=h.q.hi;have W:=h.q.hX;have d:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact _P fun z=>_9 0 z A B D C re un ez ezr erz z0x0 z0x1 z0x2 z0x3 d0x0
   ·rcases step53 r (0) with d1x0|d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact _P fun z=>_9 1 z A h.q.he.1 J h.q.hr D C F ut ez z0x0 z0x1 z0x2 z0x3 d2x0
     ·exact _P fun z=>_9 2 z A V B C F re un ezr z0x0 z0x1 z0x2 z0x3 d1x0 d2x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d3x0|d3x0
      ·exact _P fun z=>_3 0 z A B C F ut ay ez erz z0x0 z0x1 z0x2 z0x3 d0x1 d1x0 d2x0 d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact _P fun z=>_9 3 z A d B D C F ut z0x0 z0x1 z0x2 z0x3 d1x0 d2x0 d4x0
       ·exact _P fun z=>_9 4 z A J B C F ut ez erz z0x0 z0x1 z0x2 z0x3 d1x0 d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_0 0 z A V B C F z0x0 z0x1 z0x2 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact _P fun z=>_0 1 z A B D C F ut ez ezr erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact _P fun z=>_0 1 z A B D C F ut ez ezr erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact _P fun z=>_0 1 z A B D C F ut ez ezr erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact _P fun z=>_0 1 z A B D C F ut ez ezr erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact _P fun z=>_0 1 z A B D C F ut ez ezr erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
  ·exact _P fun z=>_9 5 z A J B D un ut ez ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact _P fun z=>_9 6 z A K W J d h.q.hr B C un ut ez erz z0x0 z0x1
  ·exact _P fun z=>_9 7 z A K W J d h.q.hr B un ut ez erz z0x0 z0x1 z0x2
  ·exact _P fun z=>_9 8 z A K W J d h.q.hr B C un ut ez erz z0x0 z0x1
  ·exact _P fun z=>_9 9 z A K h.q.he.2 V B D C un ut ez kwz z0x0 z0x1 z0x2
  ·exact _P fun z=>_9 10 z A K W h.q.he.2 V B D un ut ez kwz z0x0 z0x1 z0x2
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact _6 0 J ez kwz z0x0 d0x0
   ·exact _P fun z=>_9 11 z A K W V B D C un ut ez kz z0x0 z0x1 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_0 2 z h.q.hL A h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv cm hg ie z0x1 d0x0
   ·exact _P fun z=>_3 1 z h.q.hL A h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm hg ie z0x0 z0x1 d0x0
  ·exact _P fun z=>_0 3 z h.q.hL A h.q.hi h.bi h.so h.cz un ut uv cm ie gr her z0x1 z0x2
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_0 4 z A h.q.hv.2 h.bi h.so h.cz un ut uv cm hg ie z0x0 z0x1 z0x2 d0x0
   ·exact _P fun z=>_3 2 z A h.q.hi h.bi h.so h.cz un ut av cm hg ie ef z0x0 z0x1 z0x2 d0x0
  ·exact _P fun z=>_0 5 z h.q.hL A h.q.hi h.bi h.cz un ut uv cm ie gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.bi;have B:=h.so;have C:=h.cz;have D:=h.q.hc;have F:=h.q.hv.2;have J:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_5 0 z D J F h.q.ha A B C un ut hg ie hk hL hX wax0 wax1 d0x0
    ·exact _P fun z=>_3 3 z D F A B C un ut hg ie hk hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_5 1 z D J F h.q.ha A B C un ut hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_3 4 z D F A B C un ut hg ie hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_5 2 z D J F h.q.ha A B C un ut hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_3 5 z D F A B C un ut hg ie hk hs wax0 wax1 wax2 wax3 d0x0
   ·exact _P fun z=>_0 6 z D h.q.he.1 J A B C un ut ie hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_5 3 z J F h.q.ha A B C un ut cm ie hk hL hX xmu g0x0 y d0x0
   ·exact _P fun z=>_3 6 z h.q.hr A B C re un ut cm ie hs rv lmu xmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.cz;have C:=h.bi;have D:=h.q.hv.1;have F:=h.q.hc;have J:=h.q.hX;have K:=h.q.hL;have V:=h.so;have W:=h.q.hv.2;have d:=h.q.he.1;have g:=high.w2;have j:=h.pay.pole.1;have l:=h.q.hi;have o:=high.w5;have t:=h.q.ha;have x:=h.q.he.2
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
   ·exact _8 0 D W t h.b0 V hg hw A wax0
   ·exact _8 1 D W t h.b0 V hg hw A wax0
   ·exact _P fun z=>_3 7 z F J x D V B un ut hg ie la hw A wax0 wax1 wax2
   ·exact _P fun z=>_3 8 z F K J d D C V B un ut hg ie la A wax0 wax1
   ·rcases splitGap53 h.q.hp (by decide) (25) with d0x0|d0x0
    ·exact _P fun z=>_3 9 z F x D C B un ut hg ie la A wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_0 7 z F d l C V B un ut ie g0x0 wax0 wax1 wax2 wax3 d0x0
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·exact _P fun z=>_3 10 z F K D C V B un ut hg ie la A wax0 wax1 wax2 d0x0
    ·exact _P fun z=>_0 8 z F K d l C V B un ut ie g0x0 wax0 wax1 wax2 d0x0
   ·exact _P fun z=>_0 9 z F J W C B un ut uv ie g o g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact _P fun z=>_0 10 z F K J W h.b0 C B uv ie g o g0x0 wax0 wax1 d0x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
       ·exact _6 1 x D W t hg lm d2x0
       ·rcases step53 r (42) with d3x0|d3x0
        ·exact _17 0 t hg A d0x1 d2x0 d3x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
         ·exact _P fun z=>_3 11 z F K J C B j ut A g0x0 wax0 wax1 d0x1 d0x2 d1x0 d3x0 d4x0
         ·exact _P fun z=>_3 12 z F K J d l C B j ut A g0x0 wax0 wax1 d0x1 d1x0 d4x0
      ·exact _P fun z=>_3 13 z F K J W C B j ie A g g0x0 wax0 wax1 d1x0 d1x1 d1x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 b (0) with d2x0|d2x0
       ·exact _P fun z=>_3 14 z F K J l t B j ut lm A g0x0 wax0 wax1 d0x1 d1x0 d2x0
       ·exact _21 0 x C d0x1 d1x0 d2x0
      ·exact _6 2 x l g d0x2 d1x0 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
       ·exact _8 2 D ay ie lm A d0x1 d2x0
       ·rcases step53 k (68) with d3x0|d3x0
        ·exact _8 3 D W ie lm A g0x0 wax0 d3x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
         ·exact _6 3 hg A eq7 d0x1 d3x0 d4x0
         ·rcases step53 k (69) with d5x0|d5x0
          ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d6x0|d6x0
           ·exact _15 0 D ay ie lm A g0x0 wax0 d4x0 d5x0 d6x0
           ·rcases step53 r (44) with d7x0|d7x0
            ·exact _7 0 D ya hg ie lm d4x0 d6x0 d7x0
            ·exact _P fun z=>_0 11 z F K J C B j ut ie o g0x0 wax0 wax1 d1x0 d5x0 d7x0
          ·exact _P fun z=>_3 15 z F K J d l C B j ut hg A wax1 eq7 d0x1 d1x0 d5x0
      ·exact _6 4 ie g d0x1 d1x0 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
       ·exact _8 2 D ay ie lm A d0x1 d2x0
       ·rcases step53 k (68) with d3x0|d3x0
        ·exact _8 3 D W ie lm A g0x0 wax0 d3x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
         ·exact _6 3 hg A eq7 d0x1 d3x0 d4x0
         ·rcases step53 k (69) with d5x0|d5x0
          ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d6x0|d6x0
           ·exact _15 0 D ay ie lm A g0x0 wax0 d4x0 d5x0 d6x0
           ·rcases step53 r (44) with d7x0|d7x0
            ·exact _7 0 D ya hg ie lm d4x0 d6x0 d7x0
            ·exact _P fun z=>_0 11 z F K J C B j ut ie o g0x0 wax0 wax1 d1x0 d5x0 d7x0
          ·exact _P fun z=>_3 15 z F K J d l C B j ut hg A wax1 eq7 d0x1 d1x0 d5x0
      ·exact _6 4 ie g d0x1 d1x0 d1x1
    ·exact _P fun z=>_0 12 z F K J W C B un ut uv ie g o g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_3 16 z K J d D C V B un ut ie la A g g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact _P fun z=>_3 17 z K J d D C V B un ut ie la A g0x0 g0x1 y d0x0
   ·exact _P fun z=>_3 18 z d D C V B un ut ie la A g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact _P fun z=>_0 13 z K J W C B un ut uv ie g o g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_3 19 z K J d D C V B un ut cm ie la A g g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end ProofsJoinPayP64x72
section ProofsJoin70E32
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70E32u553cv:EvenRules53 32 ⟨150000450,11728999,29228822,18326214,10995958,-17592923,-16859933,0,4398293,35185996,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.hv.1;have C:=h.bi;have D:=h.so;have F:=h.pay.pole.1;have J:=h.q.hi;have K:=h.q.he.2;have V:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact _P fun z=>_13 0 z A B V C D re un ez d0x0 d1x0
   ·rcases step53 k (-1) with d2x0|d2x0
    ·exact _P fun z=>_13 1 z A B V h.q.hr D F un ez d0x0 d2x0
    ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d3x0|d3x0
     ·rcases step53 r (0) with d4x0|d4x0
      ·exact _P fun z=>_13 2 z A J B C F re un d0x0 d2x0 d4x0
      ·exact _P fun z=>_4 0 z A B C F un ay ez erz d0x0 d1x1 d3x0 d4x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact _P fun z=>_4 1 z A B C D F h.oddLimit un d0x0 d2x0 d3x0 d4x0
      ·exact _P fun z=>_13 3 z A B C D F un ez erz d0x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>_2 0 z A B C D F un ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>_13 4 z A K J B C D F un d0x0 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>_2 0 z A B C D F un ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>_13 4 z A K J B C D F un d0x0 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>_2 0 z A B C D F un ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>_13 4 z A K J B C D F un d0x0 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>_2 0 z A B C D F un ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>_13 4 z A K J B C D F un d0x0 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>_2 0 z A B C D F un ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>_13 4 z A K J B C D F un d0x0 d2x0
  ·exact _P fun z=>_13 5 z A h.q.he.1 B V C D un ut erz d0x0
  ·exact _P fun z=>_13 6 z A B V h.q.hK C D un ut ez d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact _P fun z=>_2 1 z h.q.hc h.q.hv.1 h.q.hs h.bi h.so re un ut hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1;have B:=h.bi;have C:=high.eq;have D:=h.pay.pole.1;have F:=h.q.hc;have J:=h.q.he.1;have K:=h.so;have V:=high.w5;have W:=h.q.hi;have d:=h.q.he.2;have g:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·exact _P fun z=>_4 2 z d A K un ut cm hg ie la hw C d2x0
    ·exact _P fun z=>_4 3 z J W A h.q.ha B un ut cm hg C d1x0 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (12) with d2x0|d2x0
    ·exact _P fun z=>_2 2 z d A K un ut cm hg ie d0x0 d1x0 d2x0
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact _P fun z=>_2 3 z A B K un cm hg ie d0x0 d1x0 d2x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·exact _15 1 A h.b0 K ie C d0x0 d1x0 d2x0 d3x0 d4x0
      ·exact _P fun z=>_4 4 z d A K un ut ie la hw C d0x0 d4x0 d4x1
      ·exact _8 4 A g h.q.ha h.b0 K hw C d0x0 d4x0
      ·exact _8 5 A g h.q.ha h.b0 K hw C d0x0 d4x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
      ·exact _18 0 ay d3x1 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (13) with d5x0|d5x0
       ·rcases step53 w (39) with d6x0|d6x0
        ·exact _P fun z=>_4 5 z A B K D un cm hg ie C d3x1 d5x0 d6x0
        ·exact _P fun z=>_2 4 z A B K D un cm hg ie d0x0 d2x0 d6x0
       ·exact _P fun z=>_2 5 z J A B K D un cm hg ie d0x0 d5x0
     ·exact _P fun z=>_4 6 z d A h.b0 B K D un cm hg C d0x0 d3x2
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact _P fun z=>_4 7 z F J A B un ie lm C V d0x0 d1x0 d2x0
    ·exact _P fun z=>_4 8 z F J A B un ut ie lm C d0x0 d1x0 d2x0
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact _19 0 d2x0 d3x0
     ·exact _P fun z=>_4 9 z F W A B D un C d0x0 d1x0 d2x1 d2x2 d3x1
     ·exact _P fun z=>_4 10 z F W A B D un C d0x0 d1x0 d2x1 d2x2 d3x1
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
      ·exact _18 0 ay d2x1 d4x0
      ·rcases step53 k (26) with d5x0|d5x0
       ·exact _8 6 A ie C d0x0 d1x0 d2x1 d2x2 d5x0
       ·exact _P fun z=>_10 0 z F J A B D un ya ie C d1x0 d2x2 d4x0 d5x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
      ·exact _18 0 ay d2x1 d4x0
      ·rcases step53 k (26) with d5x0|d5x0
       ·exact _8 6 A ie C d0x0 d1x0 d2x1 d2x2 d5x0
       ·exact _P fun z=>_10 0 z F J A B D un ya ie C d1x0 d2x2 d4x0 d5x0
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact _19 0 d2x0 d3x0
     ·exact _P fun z=>_4 11 z F W A B D un C d0x0 d1x0 d2x1 d3x1 d3x2
     ·exact _P fun z=>_4 12 z F d A B D un lm C V d0x0 d1x0 d3x1
     ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·exact _P fun z=>_4 13 z F A B D un ie lm C d0x0 d1x0 d2x1 d5x0
       ·exact _6 5 J ay C d1x0 d3x1 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·exact _P fun z=>_10 1 z F A B D un ya ie C V d0x0 d1x0 d4x0 d5x0
       ·rcases step53 k (26) with d6x0|d6x0
        ·exact _7 1 A g ie V d0x0 d1x0 d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (12) with d7x0|d7x0
         ·rcases step53 w (45) with d8x0|d8x0
          ·exact _P fun z=>_2 6 z F J W A B D un hg d5x0 d6x0 d8x0
          ·exact _P fun z=>_2 7 z F A B D un ie V d1x0 d6x0 d7x0 d8x0
         ·rcases step53 k (27) with d8x0|d8x0
          ·exact _P fun z=>_2 8 z F A B D un ie V d0x0 d1x0 d7x0 d8x0
          ·exact _P fun z=>_2 9 z F J A B D un ie V d0x0 d1x0 d8x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·exact _P fun z=>_4 13 z F A B D un ie lm C d0x0 d1x0 d2x1 d5x0
       ·exact _6 5 J ay C d1x0 d3x1 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·exact _P fun z=>_10 1 z F A B D un ya ie C V d0x0 d1x0 d4x0 d5x0
       ·rcases step53 k (26) with d6x0|d6x0
        ·exact _7 1 A g ie V d0x0 d1x0 d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (12) with d7x0|d7x0
         ·rcases step53 w (45) with d8x0|d8x0
          ·exact _P fun z=>_2 6 z F J W A B D un hg d5x0 d6x0 d8x0
          ·exact _P fun z=>_2 7 z F A B D un ie V d1x0 d6x0 d7x0 d8x0
         ·rcases step53 k (27) with d8x0|d8x0
          ·exact _P fun z=>_2 8 z F A B D un ie V d0x0 d1x0 d7x0 d8x0
          ·exact _P fun z=>_2 9 z F J A B D un ie V d0x0 d1x0 d8x0
   ·exact _P fun z=>_4 14 z J A B K un ut ie lm C high.w2 d1x0 d1x1
   ·exact _P fun z=>_4 15 z J A B K un ut ie lm C high.w2 d1x0 d1x1
   ·exact _P fun z=>_4 16 z J A B K un ut cm ie lm C high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsJoin70E32
section ProofsJoin70P64
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70P64u298low:Rules53 .p 64 ⟨34805262,2399847,-30426064,7450674,7762958,17529310,-4931132,2357837,852111,50,0,5000000000,-3821275,1085719,248994,89960,425911⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.he.1;have C:=h.bi;have D:=h.cz;have F:=h.q.hv.2;have J:=h.so;have K:=h.pay.pole.1;have V:=h.q.hL;have W:=h.q.hX;have d:=h.q.hr;have g:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact _P fun z=>_3 20 z A B F d C J D un yn ezr z0x0 z0x1 z0x2 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_3 21 z A B g F d J D K ut yn z0x0 z0x1 z0x2 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact _P fun z=>_3 22 z A B d h.q.hs C D K ut yn z0x0 z0x1 z0x2 z0x3 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_3 23 z A B h.q.hi C D K yn z0x0 z0x1 z0x2 z0x3 d0x1 d2x0 d2x1 d2x5 vr
   ·exact _P fun z=>_3 24 z A B F C J D K ut yn kz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact _P fun z=>_3 24 z A B F C J D K ut yn kz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact _P fun z=>_3 24 z A B F C J D K ut yn kz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact _P fun z=>_3 24 z A B F C J D K ut yn kz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact _P fun z=>_3 24 z A B F C J D K ut yn kz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
  ·exact _P fun z=>_3 25 z A B F d C J un ut yn ezr z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact _P fun z=>_3 26 z A V W B F d C D un ut yn erz hz.hw z0x0 z0x1
  ·exact _P fun z=>_3 27 z A V W B F d C un ut yn erz hz.hw z0x0 z0x1 z0x2
  ·exact _P fun z=>_3 28 z A V W B g F C D un ut yn ezr erz z0x0 z0x1
  ·exact _P fun z=>_3 29 z A V B g F C D un ut yn kz kwz z0x0 z0x1 z0x2
  ·exact _P fun z=>_3 30 z A V W B g F C un ut yn kz kwz z0x0 z0x1 z0x2
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact _6 0 g ez kwz z0x0 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with d2x0|d2x0
     ·exact _P fun z=>_3 31 z A V W B F C J D un ut yn kwz z0x1 d1x0 d2x0
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact _P fun z=>_1 0 z A V W B F C J D av uk yn ay z0x1 d0x0 d1x0 d3x0
      ·rcases step53 k (-1) with d4x0|d4x0
       ·exact _P fun z=>_1 1 z A V W B g F J D K ut ay z0x1 d0x0 d2x0 d3x1 d4x0
       ·exact _P fun z=>_1 2 z A V W B C J D K ut yn z0x0 z0x1 d0x0 d1x0 d4x0
      ·exact _P fun z=>_1 3 z A V W B F C J D K ut ay z0x0 z0x1 d1x0 d3x1 d3x2
      ·exact _P fun z=>_1 3 z A V W B F C J D K ut ay z0x0 z0x1 d1x0 d3x1 d3x2
      ·exact _P fun z=>_1 3 z A V W B F C J D K ut ay z0x0 z0x1 d1x0 d3x1 d3x2
      ·exact _P fun z=>_1 3 z A V W B F C J D K ut ay z0x0 z0x1 d1x0 d3x1 d3x2
      ·exact _P fun z=>_1 3 z A V W B F C J D K ut ay z0x0 z0x1 d1x0 d3x1 d3x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact _P fun z=>_1 4 z A V W B h.q.hi C D K yn z0x0 z0x1 d1x0 d1x3 d1x5 d2x0
     ·exact _P fun z=>_1 5 z A V W B F C D K yn kz z0x0 z0x1 d1x0 d1x5 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hX;have B:=h.q.hL;have C:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_5 4 z B A C h.q.hi h.q.hK h.bi h.so h.cz un ut yn cm hg ie z0x1 d0x0
   ·exact _P fun z=>_5 5 z B A C h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn cm hg ie z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_5 6 z B A C h.q.hi h.bi h.so h.cz un ut yn cm hg ie z0x1 z0x2 d0x0
   ·exact _P fun z=>_5 7 z B A C h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn cm hg ie z0x1 z0x2 d0x0
  ·exact _P fun z=>_5 8 z A C h.q.hi h.bi h.so h.cz un ut yn cm hg ie gr z0x0 z0x1 z0x2
  ·exact _P fun z=>_5 9 z B A h.q.hi h.bi h.cz un ut uv yn cm ie ef gr hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.1;have B:=h.bi;have C:=h.so;have D:=h.cz;have F:=h.q.hc;have J:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_16 0 z F A J h.q.ha B C D un ut yn hg ie hs hL hX wax0 wax1 d0x0
    ·exact _P fun z=>_16 1 z F A h.q.hi B C D un ut yn hg ie hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_16 2 z F A J h.q.ha B C D un ut yn hg ie hs wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_16 3 z F A h.q.hi B C D un ut yn hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_16 4 z F A J h.q.ha B C D un ut yn hg ie hs wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_16 5 z F A h.q.hi B C D un ut yn hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·exact _P fun z=>_5 10 z F A h.q.hi h.q.hr B C D un ut yn ie hs g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_16 6 z A J h.q.ha B C D un ut yn cm ie hk hL hX lmu g0x0 y d0x0
   ·exact _P fun z=>_16 7 z A J B C D un ut yn cm ie hs rv lmu xmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.cz;have C:=h.bi;have D:=h.q.he.1;have F:=h.q.hL;have J:=h.q.hX;have K:=h.q.hc;have V:=h.q.hv.1;have W:=h.so;have d:=high.w2;have g:=h.q.ha;have j:=h.q.hi;have l:=h.pay.pole.1;have o:=h.q.hv.2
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
   ·exact _8 0 V o g h.b0 W hg hw A wax0
   ·exact _8 1 V o g h.b0 W hg hw A wax0
   ·exact _P fun z=>_5 11 z K J h.q.he.2 V W B un ut yn hg ie la hw A wax0 wax1 wax2
   ·exact _P fun z=>_5 12 z K F J D V g C W B un ut yn hg ie A wax0 wax1
   ·exact _P fun z=>_5 13 z K D V g C W B un ut yn hg ie A wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 k (41) with d1x0|d1x0
     ·exact _P fun z=>_5 14 z K F V C W B un ut ay hg ie la A wax0 wax1 wax2 d1x0
     ·exact _P fun z=>_5 15 z K F h.q.he.2 C B un ut av yn hg la A wax0 wax1 wax2 d0x0 d1x0
    ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d1x0|d1x0
     ·exact _P fun z=>_5 16 z K F D j C B un ut ay ie A g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact _P fun z=>_5 17 z K F D V C W B un ut ya hg ie A wax0 wax1 wax2 d1x0
   ·exact _P fun z=>_5 18 z K J D j C B un ut yn ie lm A d g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact _P fun z=>_5 19 z K F J h.b0 C B av yn ay ie lm A d g0x0 wax0 wax1 d0x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
      ·rcases step53 r (42) with d2x0|d2x0
       ·exact _7 2 V o g hg lm A d0x1 d2x0
       ·exact _P fun z=>_5 20 z K F J o C B l ut yn A d g0x0 wax0 wax1 d0x2 d1x0 d2x0
      ·exact _P fun z=>_5 21 z K F J j C B l ut ay ie A g0x0 wax0 wax1 d0x1 d0x2 d1x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact _P fun z=>_5 22 z K F J j g C B l ut yn lm A g0x0 wax0 wax1 d0x1 d1x0
      ·exact _6 2 h.q.he.2 j d d0x2 d1x0 d1x1
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d1x0|d1x0
      ·exact _8 2 V ay ie lm A d0x1 d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (1031) with d3x0|d3x0
        ·rcases step53 w (86) with d4x0|d4x0
         ·exact _22 0 D V ya hg ie A wax0 d0x3 d1x0 d3x0 d4x0
         ·exact _P fun z=>_5 23 z K F J D C B l ut ay ie lm A g0x0 wax0 wax1 d2x0 d4x0
        ·rcases step53 w (86) with d4x0|d4x0
         ·exact _6 6 D ya hg A d0x1 d1x0 d4x0
         ·exact _P fun z=>_5 23 z K F J D C B l ut ay ie lm A g0x0 wax0 wax1 d2x0 d4x0
       ·exact _6 4 ie d d0x1 d2x0 d2x1
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d1x0|d1x0
      ·exact _8 2 V ay ie lm A d0x1 d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (1031) with d3x0|d3x0
        ·rcases step53 w (86) with d4x0|d4x0
         ·exact _22 0 D V ya hg ie A wax0 d0x3 d1x0 d3x0 d4x0
         ·exact _P fun z=>_5 23 z K F J D C B l ut ay ie lm A g0x0 wax0 wax1 d2x0 d4x0
        ·rcases step53 w (86) with d4x0|d4x0
         ·exact _6 6 D ya hg A d0x1 d1x0 d4x0
         ·exact _P fun z=>_5 23 z K F J D C B l ut ay ie lm A g0x0 wax0 wax1 d2x0 d4x0
       ·exact _6 4 ie d d0x1 d2x0 d2x1
    ·exact _P fun z=>_5 24 z K F J D j C B un ut yn ie lm A d g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact _P fun z=>_5 25 z F J D V g C W B un ut yn ie A g0x0 g0x1 y d0x0
   ·exact _P fun z=>_5 26 z J D V g C W B un ut yn ie A g0x0 g0x1 y d0x0 d0x1
   ·exact _P fun z=>_5 27 z F J D j C B un ut yn ie lm A d g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact _P fun z=>_5 28 z F J D V g C W B un ut yn ie A g0x0 g0x1 y d0x0
   ·exact _P fun z=>_5 29 z D g C W B un ut av yn ie lm d g0x0 g0x1 y d0x1 d0x2
   ·exact _P fun z=>_5 30 z F J D j C B un ut yn ie lm A d g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_5 31 z F J D V C W B un ut yn cm ie la A d g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsJoin70P64
section ProofsJoinPayE64x72
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem jpayE64x1215:EvenRules53 64 ⟨43166142909,15793429186,-21165737236,7905994172,5950377656,-9982261912,-7887432214,0,1918493000,1498204654,0,50000000200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·exact _P fun z=>_13 7 z h.q.hc h.q.hi h.q.hv.1 h.bi h.so un ut ezr erz d0x0
  ·exact _P fun z=>_13 8 z h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut erz d0x0
  ·exact _P fun z=>_13 9 z h.q.hc h.q.he.2 h.b0 h.bi h.so un ut ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.he.2;have C:=h.bi;have D:=h.q.hi;have F:=h.so;have J:=h.q.hv.1;have K:=h.pay.pole.1;have V:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (-1) with d3x0|d3x0
     ·exact _P fun z=>_2 10 z A B D h.q.hK C F un ut hg d1x0 d3x0
     ·rcases step53 b (0) with d4x0|d4x0
      ·exact _P fun z=>_2 11 z A J h.q.hs F un ut ue hg d2x0 d3x0 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (0) with d5x0|d5x0
       ·exact _P fun z=>_2 12 z A B C F re un ut hg d1x0 d4x0 d5x0
       ·exact _17 1 J V hw d2x0 d5x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact _P fun z=>_2 13 z A B D C un ut hg d1x0 d2x0 d3x0 d4x0
      ·exact _17 2 J V hw d0x0 d4x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact _P fun z=>_2 14 z A B D J C F un ut hg d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·exact _P fun z=>_2 15 z A B D C un ut hg hw d1x0 d4x0 d5x0
       ·exact _P fun z=>_2 16 z A B D J C F un ut hg d0x0 d5x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·exact _P fun z=>_2 17 z A B D C F K un uk hg d1x0 d5x0
       ·exact _25 0 d1x2 d1x3 d4x0 d5x0
      ·exact _P fun z=>_2 18 z A B D C K un hg d1x0 d1x2 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact _21 1 B d1x3 d2x0 d3x0 d4x0
      ·exact _P fun z=>_2 19 z A B D C F K un hg d0x0 d1x0 d4x0
    ·exact _17 3 V hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact _P fun z=>_2 20 z A B D C un ut uv hg d0x0 d1x0 d2x0
    ·exact _P fun z=>_2 21 z A B D C un ut uv hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact _P fun z=>_2 22 z A B D C F un ut hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact _P fun z=>_2 23 z A B D C K un hg d0x0 d3x0 d3x3 d4x0
      ·exact _17 4 V hw d2x0 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact _P fun z=>_2 24 z A B D C un ut uv hg d2x0 d3x0 d4x0
      ·exact _P fun z=>_2 25 z A B D C un ut uv hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact _P fun z=>_2 26 z A B D C F un ut hg hw d2x0 d5x0
       ·exact _P fun z=>_2 27 z A B D C K un hg d3x0 d4x0 d5x0 d5x3
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·exact _P fun z=>_2 28 z A B D C un ut uv hg hw d4x0 d5x0
       ·exact _P fun z=>_2 29 z A B D C F un ut uv hg hw d5x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.q.he.2;have C:=h.bi;have D:=h.pay.pole.1;have F:=h.q.hv.1;have J:=high.w5;have K:=h.q.hc;have V:=h.q.hi;have W:=h.q.hv.2;have d:=h.so;have g:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
    ·exact _P fun z=>_4 17 z B F h.q.ha C un ut cm hg la A d1x0 d2x0
    ·exact _P fun z=>_2 30 z B V C d un ut cm hg d0x0 d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact _P fun z=>_4 18 z K B V C un lm A J d0x0 d1x0 d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
      ·exact _6 1 B F W h.q.ha hg lm d4x0
      ·exact _P fun z=>_4 19 z K h.q.ha C D un lm A d0x0 d1x0 d2x0 d3x2 d4x0
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact _19 0 d3x0 d4x0
      ·rcases step53 k (53) with d5x0|d5x0
       ·exact _8 7 B lm A d0x0 d1x0 d2x0 d3x1 d5x0
       ·exact _P fun z=>_4 20 z K B V C D un lm A d0x0 d2x0 d4x0 d5x0
      ·exact _P fun z=>_4 21 z K V C D un A d0x0 d1x0 d2x0 d3x1 d4x1 d4x2
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact _6 7 B hg lm d0x0 d3x1 d4x1 d5x0
       ·rcases step53 p (152) with d6x0|d6x0
        ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d7x0|d7x0
         ·exact _22 1 ay A J d0x0 d1x0 d2x0 d3x1 d4x3 d5x0 d6x0 d7x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact _7 3 B J d0x0 d1x0 d2x0 d3x1 d5x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·exact _P fun z=>_10 2 z K B C D un A J d0x0 d2x0 d4x3 d6x0 d8x0 d9x0
           ·rcases splitGap53 (remAeps73 a) (by decide) (3) with d10x0|d10x0
            ·exact _P fun z=>_10 3 z K V C D un ay A d0x0 d1x0 d2x0 d3x1 d9x0 d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·exact _P fun z=>_10 4 z K D un ya A J d0x0 d1x0 d2x0 d3x1 d10x0 d11x0 d12x0
              ·exact _P fun z=>_2 31 z K B V D un J d0x0 d1x0 d2x0 d11x0 d12x0
             ·exact _21 2 B C d0x0 d3x1 d11x0
        ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d7x0|d7x0
         ·exact _P fun z=>_10 5 z K V C D un ay A d0x0 d1x0 d2x0 d3x1 d5x0 d7x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact _7 3 B J d0x0 d1x0 d2x0 d3x1 d5x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·rcases step53 p (156) with d10x0|d10x0
            ·rcases step53 a (4) with d11x0|d11x0
             ·exact _15 2 B A d0x0 d2x0 d3x1 d4x3 d5x0 d8x0 d10x0 d11x0
             ·exact _7 4 B hg A J d0x0 d3x1 d9x0 d11x0
            ·rcases step53 w (87) with d11x0|d11x0
             ·exact _P fun z=>_12 0 z K B V C D un hg d0x0 d5x0 d8x0 d11x0
             ·exact _6 8 B J d0x0 d2x0 d3x1 d9x0 d11x0
           ·rcases splitGap53 (remAeps73 a) (by decide) (3) with d10x0|d10x0
            ·exact _P fun z=>_10 3 z K V C D un ay A d0x0 d1x0 d2x0 d3x1 d9x0 d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·exact _P fun z=>_10 4 z K D un ya A J d0x0 d1x0 d2x0 d3x1 d10x0 d11x0 d12x0
              ·exact _P fun z=>_2 31 z K B V D un J d0x0 d1x0 d2x0 d11x0 d12x0
             ·exact _21 2 B C d0x0 d3x1 d11x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact _7 5 F W hg ie lm A d3x1 d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·exact _15 3 F ay ie lm A d1x0 d2x0 d4x0 d5x0 d6x0
        ·exact _P fun z=>_10 6 z K V C D un ay lm A d0x0 d2x0 d4x0 d5x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact _7 6 B F W ya hg lm d4x0 d5x0
       ·rcases step53 k (52) with d6x0|d6x0
        ·exact _7 7 F W ie J d1x0 d2x0 d5x0 d6x0
        ·rcases step53 a (4) with d7x0|d7x0
         ·rcases step53 r (44) with d8x0|d8x0
          ·exact _7 8 F ya hg ie lm d4x0 d5x0 d8x0
          ·exact _P fun z=>_4 22 z K V C D un A d0x0 d1x0 d2x0 d3x1 d7x0 d8x0
         ·rcases step53 p (377) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·exact _P fun z=>_10 7 z K F D un ie A J d1x0 d2x0 d3x3 d7x0 d8x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·rcases splitGap53 (remAeps73 a) (by decide) (2) with d11x0|d11x0
             ·exact _24 0 F C ay ie A d2x0 d3x3 d5x0 d6x0 d8x0 d9x0 d11x0
             ·exact _8 8 B F W ya hg A J d10x0 d11x0
            ·rcases step53 k (53) with d11x0|d11x0
             ·exact _7 9 F W ie J d1x0 d2x0 d10x0 d11x0
             ·exact _P fun z=>_12 1 z K B C D un J d0x0 d1x0 d2x0 d9x0 d11x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·exact _P fun z=>_4 23 z K D un hg A J d0x0 d3x2 d6x0 d7x0 d9x0 d10x0
            ·rcases step53 w (88) with d11x0|d11x0
             ·exact _P fun z=>_12 2 z K h.q.he.1 V D un hg d0x0 d1x0 d9x0 d10x0 d11x0
             ·exact _P fun z=>_12 3 z K V D un J d0x0 d1x0 d2x0 d3x2 d9x0 d11x0
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·rcases splitGap53 (remAeps73 a) (by decide) (2) with d11x0|d11x0
             ·exact _P fun z=>_10 8 z K C D un ay ie A d0x0 d2x0 d5x0 d6x0 d9x0 d11x0
             ·exact _8 8 B F W ya hg A J d10x0 d11x0
            ·rcases step53 k (53) with d11x0|d11x0
             ·exact _7 9 F W ie J d1x0 d2x0 d10x0 d11x0
             ·exact _P fun z=>_12 1 z K B C D un J d0x0 d1x0 d2x0 d9x0 d11x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact _7 5 F W hg ie lm A d3x1 d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·exact _15 3 F ay ie lm A d1x0 d2x0 d4x0 d5x0 d6x0
        ·exact _P fun z=>_10 6 z K V C D un ay lm A d0x0 d2x0 d4x0 d5x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact _7 6 B F W ya hg lm d4x0 d5x0
       ·rcases step53 k (52) with d6x0|d6x0
        ·exact _7 7 F W ie J d1x0 d2x0 d5x0 d6x0
        ·rcases step53 a (4) with d7x0|d7x0
         ·rcases step53 r (44) with d8x0|d8x0
          ·exact _7 8 F ya hg ie lm d4x0 d5x0 d8x0
          ·exact _P fun z=>_4 22 z K V C D un A d0x0 d1x0 d2x0 d3x1 d7x0 d8x0
         ·rcases step53 p (377) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·exact _P fun z=>_10 7 z K F D un ie A J d1x0 d2x0 d3x3 d7x0 d8x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·rcases splitGap53 (remAeps73 a) (by decide) (2) with d11x0|d11x0
             ·exact _24 0 F C ay ie A d2x0 d3x3 d5x0 d6x0 d8x0 d9x0 d11x0
             ·exact _8 8 B F W ya hg A J d10x0 d11x0
            ·rcases step53 k (53) with d11x0|d11x0
             ·exact _7 9 F W ie J d1x0 d2x0 d10x0 d11x0
             ·exact _P fun z=>_12 1 z K B C D un J d0x0 d1x0 d2x0 d9x0 d11x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·exact _P fun z=>_4 23 z K D un hg A J d0x0 d3x2 d6x0 d7x0 d9x0 d10x0
            ·rcases step53 w (88) with d11x0|d11x0
             ·exact _P fun z=>_12 2 z K h.q.he.1 V D un hg d0x0 d1x0 d9x0 d10x0 d11x0
             ·exact _P fun z=>_12 3 z K V D un J d0x0 d1x0 d2x0 d3x2 d9x0 d11x0
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·rcases splitGap53 (remAeps73 a) (by decide) (2) with d11x0|d11x0
             ·exact _P fun z=>_10 8 z K C D un ay ie A d0x0 d2x0 d5x0 d6x0 d9x0 d11x0
             ·exact _8 8 B F W ya hg A J d10x0 d11x0
            ·rcases step53 k (53) with d11x0|d11x0
             ·exact _7 9 F W ie J d1x0 d2x0 d10x0 d11x0
             ·exact _P fun z=>_12 1 z K B C D un J d0x0 d1x0 d2x0 d9x0 d11x0
    ·exact _P fun z=>_4 24 z B V C d un ut lm la A d0x0 d2x0 d2x1
    ·rcases step53 w (256) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
      ·exact _6 9 B F W h.q.ha lm d2x0 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact _P fun z=>_4 25 z B V F C d un ut la A d2x0 d2x1 d5x0
       ·exact _P fun z=>_12 4 z V C d un ut d0x0 d2x0 d2x1 d3x0 d4x0 d5x0
     ·rcases step53 k (128) with d4x0|d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact _P fun z=>_4 26 z B C d un lm A d0x0 d2x0 d2x1 d3x0 d4x0 d5x0
       ·exact _7 10 F W ie lm A d2x0 d3x0 d5x0
       ·exact _P fun z=>_4 27 z B C d D un A d0x0 d2x0 d2x1 d3x0 d5x1 d5x2
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact _19 0 d5x0 d6x0
        ·exact _P fun z=>_4 27 z B C d D un A d0x0 d2x0 d2x1 d3x0 d5x1 d6x2
        ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d7x0|d7x0
         ·exact _18 0 ay d5x1 d7x0
         ·rcases step53 b (0) with d8x0|d8x0
          ·exact _P fun z=>_4 28 z B F d D un lm d2x0 d2x1 d3x0 d4x0 d5x1 d8x0
          ·exact _21 2 B C d0x0 d6x1 d8x0
        ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d7x0|d7x0
         ·exact _18 0 ay d5x1 d7x0
         ·rcases step53 r (128) with d8x0|d8x0
          ·exact _6 10 F W ie lm d2x0 d5x1 d8x0
          ·rcases step53 w (257) with d9x0|d9x0
           ·exact _15 4 F h.b0 d ie A d2x0 d4x0 d6x1 d8x0 d9x0
           ·rcases step53 r (129) with d10x0|d10x0
            ·exact _7 11 F W ie lm A d2x0 d9x0 d10x0
            ·exact _P fun z=>_12 5 z B F W d D un d2x0 d2x1 d4x0 d9x0 d10x0
        ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d7x0|d7x0
         ·exact _18 0 ay d5x1 d7x0
         ·rcases step53 r (128) with d8x0|d8x0
          ·exact _6 10 F W ie lm d2x0 d5x1 d8x0
          ·rcases step53 w (257) with d9x0|d9x0
           ·exact _15 4 F h.b0 d ie A d2x0 d4x0 d6x1 d8x0 d9x0
           ·rcases step53 r (129) with d10x0|d10x0
            ·exact _7 11 F W ie lm A d2x0 d9x0 d10x0
            ·exact _P fun z=>_12 5 z B F W d D un d2x0 d2x1 d4x0 d9x0 d10x0
      ·rcases step53 r (130) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (64) with d6x0|d6x0
        ·exact _P fun z=>_4 29 z B C un ut lm A d0x0 d2x0 d2x1 d3x0 d4x0 d6x0
        ·exact _P fun z=>_12 6 z V C un ut J d0x0 d2x0 d2x1 d4x0 d5x0 d6x0
       ·rcases step53 w (258) with d6x0|d6x0
        ·exact _P fun z=>_12 7 z B V C un ut d0x0 d2x0 d2x1 d4x0 d5x0 d6x0
        ·exact _P fun z=>_12 8 z B V C d un ut J d0x0 d2x0 d2x1 d6x0
    ·exact _P fun z=>_4 30 z B V C d un ut cm lm la A d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 w (76) with d2x0|d2x0
    ·exact _P fun z=>_4 31 z B V C d D un cm hg A d0x0 d0x1 d2x0
    ·exact _P fun z=>_23 0 z B V C d D un cm A d0x0 d0x1 d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact _P fun z=>_23 1 z K B V C D un A g d0x0 d0x1 d1x0 d2x0
    ·exact _P fun z=>_23 2 z B V C d D un A g d0x0 d0x1 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
     ·exact _7 12 B W A g d0x0 d0x1 d2x0 d3x0
     ·exact _P fun z=>_23 3 z V C d D un ie A d0x0 d0x1 d2x0 d2x1 d3x0
    ·exact _P fun z=>_23 4 z B V C d D un cm A g d0x0 d0x1 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end ProofsJoinPayE64x72
section ProofsJoinPayF64x72
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem jpayF64x612b0:Rules53 .f 64 ⟨11601606892,799835369,-10142051567,2363861577,2707166106,-5071027283,-1031705035,785945816,876791291,10914113949,0,50000000200,-1909364036,10,112011354,0,48710627⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.cz;have C:=h.bi;have D:=h.pay.pole.1;have F:=h.q.hL;have J:=h.so;have K:=h.q.hv.2;have V:=h.q.he.2;have W:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64∨0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact _P fun z=>_0 14 z A W C J B un yn ez ezr erz t0 l0 y0 d0x0
   ·rcases step53 r (0) with d1x0|d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact _P fun z=>_0 15 z A h.q.he.1 W h.q.hr J B D ut ay ez t0 l0 y0 d0x1 d2x0
     ·exact _P fun z=>_0 16 z A h.q.hi C B D re un yn ezr t0 l0 y0 d1x0 d2x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact _P fun z=>_0 17 z A C B D ut yn ay ez erz t0 l0 y0 d0x1 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_0 18 z A h.q.hi C B D yn t0 l0 y0 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact _P fun z=>_0 19 z A K C B D ut yn ez ezr erz t0 l0 y0 d0x1 d0x2
   ·exact _P fun z=>_0 19 z A K C B D ut yn ez ezr erz t0 l0 y0 d0x1 d0x2
   ·exact _P fun z=>_0 19 z A K C B D ut yn ez ezr erz t0 l0 y0 d0x1 d0x2
   ·exact _P fun z=>_0 19 z A K C B D ut yn ez ezr erz t0 l0 y0 d0x1 d0x2
   ·exact _P fun z=>_0 19 z A K C B D ut yn ez ezr erz t0 l0 y0 d0x1 d0x2
  ·exact _P fun z=>_0 20 z A F h.q.he.1 W K C B un ut yn ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact _6 11 W ez kwz tf d0x0
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact _P fun z=>_0 21 z A F V C B un ut uk yn ez kz kwz y0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact _P fun z=>_0 22 z A F C B av uk yn ay ez az y0 d0x0 d1x0 d2x0 d3x0
      ·exact _P fun z=>_0 23 z A F V C J B D ut ay ez y0 d0x0 d1x0 d2x0 d3x1
      ·exact _P fun z=>_0 24 z A F V C J B D ut ay ez tf y0 d2x0 d3x1 d3x2
      ·exact _P fun z=>_0 24 z A F V C J B D ut ay ez tf y0 d2x0 d3x1 d3x2
      ·exact _P fun z=>_0 24 z A F V C J B D ut ay ez tf y0 d2x0 d3x1 d3x2
      ·exact _P fun z=>_0 24 z A F V C J B D ut ay ez tf y0 d2x0 d3x1 d3x2
      ·exact _P fun z=>_0 24 z A F V C J B D ut ay ez tf y0 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact _P fun z=>_0 25 z A F h.q.hi C B D yn tf y0 d2x0 d2x3 d2x5 ve d3x0
      ·exact _P fun z=>_0 26 z A F K C B D yn kz tf y0 d2x0 d2x5 ve d3x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hL;have B:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact _P fun z=>_1 6 z A B h.q.hv.1 h.bi h.so h.cz un ut av yn cm hg ie z0x1 d0x0 d1x0
    ·exact _P fun z=>_1 7 z A B h.q.hi h.bi h.so h.cz un ut yn cm hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact _P fun z=>_1 8 z A B h.q.ha h.bi h.so h.cz un ut av yn cm hg ie z0x0 z0x1 d1x0
    ·exact _P fun z=>_1 7 z A B h.q.hi h.bi h.so h.cz un ut yn cm hg ie z0x0 z0x1 d1x0
  ·exact _P fun z=>_1 9 z A B h.q.hi h.bi h.so h.cz un ut yn cm hg ie gr z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.1;have B:=h.bi;have C:=h.so;have D:=h.cz;have F:=h.q.hc;have J:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_14 0 z F A h.q.ha B C D un ut av yn hg ie hk hL wax0 wax1 d0x0
    ·exact _P fun z=>_14 1 z F A J B C D un ut yn hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_14 2 z F A h.q.ha B C D un ut av yn hg ie hk wax0 wax1 wax3 d0x0
    ·exact _P fun z=>_14 3 z F A J B C D un ut yn hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_14 4 z F A h.q.ha B C D un ut av yn hg ie hk wax0 wax1 wax3 d0x0
    ·exact _P fun z=>_14 5 z F A J B C D un ut yn hg ie hk wax0 wax1 wax3 d0x0
   ·exact _P fun z=>_1 10 z F A h.q.hv.1 B C D un ut yn ie hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_14 6 z A J h.q.ha B C D un ut yn cm ie hs rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact _P fun z=>_14 7 z A J B C D un ut yn cm ie hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact _19 1 g0x0 d2x0
     ·exact _P fun z=>_14 8 z A h.q.hv.1 B C D un ut yn ie hk rv g0x0 y d1x0 d1x1 d2x1
     ·exact _P fun z=>_14 9 z A h.q.hv.1 B C D un ut yn ie hk rv y d1x0 d1x1 d2x0 d2x1
     ·exact _P fun z=>_14 10 z A h.q.hs B C D un ut yn cm ie hk rv y d0x0 d1x0 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.cz;have C:=h.bi;have D:=h.q.hc;have F:=h.q.he.1;have J:=h.q.hv.1;have K:=h.pay.pole.1;have V:=h.so;have W:=h.q.hL;have d:=h.q.hi;have g:=high.w2;have j:=h.q.hv.2;have l:=h.q.ha;have o:=h.q.he.2;have t:=high.w5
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
   ·exact _8 0 J j l h.b0 V hg hw A wax0
   ·exact _8 1 J j l h.b0 V hg hw A wax0
   ·exact _P fun z=>_1 11 z D o J V B un ut yn hg ie la hw A wax0 wax1 wax2
   ·rcases step53 r (57) with d0x0|d0x0
    ·exact _P fun z=>_1 12 z D W o J l V B un ut yn hg ie A wax0 wax1 d0x0
    ·rcases step53 k (35) with d1x0|d1x0
     ·rcases step53 e (0) with d2x0|d2x0
      ·exact _7 13 J h.b0 V ie wax0 d0x0 d1x0 d2x0
      ·exact _P fun z=>_1 13 z D W j C V B un ut ay la g0x0 wax0 wax1 d0x0 d1x0 d2x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact _P fun z=>_1 14 z D W F d C B un ut yn g0x0 wax0 wax1 d0x0 d1x0 d2x0
      ·exact _P fun z=>_1 15 z D W d C V B K yn hg ie A wax0 wax1 d2x0 d2x1 d2x5
   ·exact _P fun z=>_1 16 z D F l C V B un ut av yn hg ie A wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 k (41) with d1x0|d1x0
     ·exact _P fun z=>_1 17 z D W J C V B un ut yn hg ie la A wax0 wax2 d1x0
     ·exact _P fun z=>_1 18 z D W o C B un ut av yn hg la A wax0 wax2 d0x0 d1x0
    ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d1x0|d1x0
     ·exact _P fun z=>_1 19 z D W F d C B un ut ay ie A g0x0 wax0 wax2 d0x0 d1x0
     ·exact _P fun z=>_1 20 z D W F d C V B un ut ie g0x0 wax0 wax2 d0x0 d1x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact _P fun z=>_1 21 z D d C B av yn ay ie lm A g g0x0 wax0 wax1 wax2 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact _7 2 J j l hg lm A d0x1 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact _P fun z=>_1 22 z D C B K ut yn A g0x0 wax0 wax1 wax2 d0x1 d0x2 d1x0 d2x0 d3x0
       ·exact _7 14 o j hg A g d1x0 d3x0 d3x1
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact _19 0 d0x0 d3x0
       ·exact _P fun z=>_1 23 z D F d C B K ut yn A g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
        ·exact _18 0 ay d3x1 d4x0
        ·exact _P fun z=>_1 24 z D F d C B K ut A g0x0 wax0 wax1 wax2 d0x1 d2x0 d3x1 d4x0
       ·exact _P fun z=>_1 25 z D d C B K ut ay A g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0 d3x2
      ·exact _P fun z=>_1 26 z D d C B K yn ie A g0x0 wax0 wax1 wax2 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact _8 9 o lm A g0x0 wax0 d0x1 d1x0 d2x0
      ·exact _P fun z=>_1 27 z D d C B K ut yn ay hg A wax0 wax1 wax2 d0x2 d1x0 d2x0
     ·exact _6 2 o d g d0x2 d1x0 d1x1
    ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d1x0|d1x0
     ·exact _8 2 J ay ie lm A d0x1 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (391) with d3x0|d3x0
       ·rcases step53 w (86) with d4x0|d4x0
        ·exact _22 2 F J ya hg ie A wax0 d0x3 d1x0 d3x0 d4x0
        ·rcases step53 r (44) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·exact _7 15 J ie lm A g0x0 d4x0 d5x0 d6x0
          ·exact _P fun z=>_1 28 z D j C B K ut lm A g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d6x0
         ·exact _P fun z=>_1 29 z D F C B K ut ay ie A t g0x0 wax0 wax1 wax2 d2x0 d5x0
       ·rcases step53 w (86) with d4x0|d4x0
        ·exact _6 6 F ya hg A d0x1 d1x0 d4x0
        ·rcases step53 r (44) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·exact _7 15 J ie lm A g0x0 d4x0 d5x0 d6x0
          ·exact _P fun z=>_1 28 z D j C B K ut lm A g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d6x0
         ·exact _P fun z=>_1 29 z D F C B K ut ay ie A t g0x0 wax0 wax1 wax2 d2x0 d5x0
      ·exact _6 4 ie g d0x1 d2x0 d2x1
    ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d1x0|d1x0
     ·exact _8 2 J ay ie lm A d0x1 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (391) with d3x0|d3x0
       ·rcases step53 w (86) with d4x0|d4x0
        ·exact _22 2 F J ya hg ie A wax0 d0x3 d1x0 d3x0 d4x0
        ·rcases step53 r (44) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·exact _7 15 J ie lm A g0x0 d4x0 d5x0 d6x0
          ·exact _P fun z=>_1 28 z D j C B K ut lm A g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d6x0
         ·exact _P fun z=>_1 29 z D F C B K ut ay ie A t g0x0 wax0 wax1 wax2 d2x0 d5x0
       ·rcases step53 w (86) with d4x0|d4x0
        ·exact _6 6 F ya hg A d0x1 d1x0 d4x0
        ·rcases step53 r (44) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·exact _7 15 J ie lm A g0x0 d4x0 d5x0 d6x0
          ·exact _P fun z=>_1 28 z D j C B K ut lm A g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d6x0
         ·exact _P fun z=>_1 29 z D F C B K ut ay ie A t g0x0 wax0 wax1 wax2 d2x0 d5x0
      ·exact _6 4 ie g d0x1 d2x0 d2x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>_1 30 z D W F d C B un ut yn ie lm A g g0x0 wax0 y7
    ·exact _P fun z=>_1 31 z D W F d C B un ut yn ie lm A g g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_20 0 z W F J l C V B un ut yn ie A g g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_20 1 z W F J l C V B un ut yn ie A g g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_20 2 z W F J C V B un ut yn ie la A g g0x0 g0x1 y
theorem jpayF64x612b2:Rules53 .f 64 ⟨11569623253,784813127,-10210967464,2379629865,2725855767,-5105485232,-986428309,0,884747110,6667260352,0,50000000200,-1923385771,10,112201864,0,49152617⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.cz;have C:=h.bi;have D:=h.pay.pole.1;have F:=h.q.hL;have J:=h.so;have K:=h.q.he.2;have V:=h.q.hv.2;have W:=h.q.hi;have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64∨0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact _P fun z=>_10 9 z A C J B re un ez ezr erz t0 l0 y0 d0x0
   ·rcases step53 r (0) with d1x0|d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact _P fun z=>_10 10 z A h.q.he.1 d h.q.hr J B D ut ez t0 l0 y0 d2x0
     ·exact _P fun z=>_10 11 z A W C B D re un ezr t0 l0 y0 d1x0 d2x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d3x0|d3x0
      ·exact _P fun z=>_0 27 z A C B D ut ay ez erz t0 l0 y0 d0x1 d1x0 d2x0 d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact _P fun z=>_10 12 z A V C J B D ut t0 l0 y0 d1x0 d2x0 d4x0
       ·exact _P fun z=>_10 13 z A C B D ut ez erz t0 l0 y0 d1x0 d2x0 d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_9 12 z A W C B D t0 l0 y0 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact _P fun z=>_9 13 z A V C B D ut ez ezr erz t0 l0 y0 d0x1 d0x2
   ·exact _P fun z=>_9 13 z A V C B D ut ez ezr erz t0 l0 y0 d0x1 d0x2
   ·exact _P fun z=>_9 13 z A V C B D ut ez ezr erz t0 l0 y0 d0x1 d0x2
   ·exact _P fun z=>_9 13 z A V C B D ut ez ezr erz t0 l0 y0 d0x1 d0x2
   ·exact _P fun z=>_9 13 z A V C B D ut ez ezr erz t0 l0 y0 d0x1 d0x2
  ·exact _P fun z=>_10 14 z A F h.q.he.1 d V C B un ut ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact _6 11 d ez kwz tf d0x0
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact _P fun z=>_10 15 z A F K C B un ut uk ez kz kwz y0 d1x0
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact _P fun z=>_10 16 z A F K C J B uk ez y0 d0x0 d1x0 d3x0 d4x0
       ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d5x0|d5x0
        ·exact _P fun z=>_0 28 z A F C J B D ut ay ez y0 d0x0 d1x0 d3x0 d4x1 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact _P fun z=>_10 17 z A F W C J B D ut y0 d0x0 d1x0 d3x0 d6x0
         ·exact _P fun z=>_10 18 z A F K d C J B D ut ez tf y0 d6x0
       ·exact _P fun z=>_9 14 z A F K C J B D ut ez tf y0 d3x0 d4x1 d4x2
       ·exact _P fun z=>_9 14 z A F K C J B D ut ez tf y0 d3x0 d4x1 d4x2
       ·exact _P fun z=>_9 14 z A F K C J B D ut ez tf y0 d3x0 d4x1 d4x2
       ·exact _P fun z=>_9 14 z A F K C J B D ut ez tf y0 d3x0 d4x1 d4x2
       ·exact _P fun z=>_9 14 z A F K C J B D ut ez tf y0 d3x0 d4x1 d4x2
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact _P fun z=>_10 19 z A F W C B D tf y0 d2x0 d3x0 d3x3 d3x5 ve
     ·exact _P fun z=>_10 20 z A F W C B un ut ez tf y0 d0x0 d2x0 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hL;have B:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact _P fun z=>_0 29 z A h.q.hv.1 B h.bi h.so h.cz un ut av cm hg ie z0x1 d0x0 d1x0
    ·exact _P fun z=>_9 15 z A B h.bi h.so h.cz un ut uv cm hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact _P fun z=>_0 30 z A B h.q.ha h.bi h.so h.cz un ut av cm hg ie z0x0 z0x1 d1x0
    ·exact _P fun z=>_9 15 z A B h.bi h.so h.cz un ut uv cm hg ie z0x0 z0x1 d1x0
  ·exact _P fun z=>_9 16 z A h.q.hi h.bi h.so h.cz un ut uv cm ie gr her z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.bi;have B:=h.cz;have C:=h.so;have D:=h.q.hc;have F:=h.q.hv.2;have J:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_20 3 z D F h.q.ha A C B un ut av hg ie hk hL wax0 wax1 d0x0
    ·exact _P fun z=>_0 31 z D F A C B un ut uv hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_20 4 z D F h.q.ha A C B un ut av hg ie hk wax0 wax1 wax3 d0x0
    ·exact _P fun z=>_11 0 z D F A C B un ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_20 5 z D F h.q.ha A C B un ut av hg ie hk wax0 wax1 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
     ·rcases step53 w (21) with d2x0|d2x0
      ·exact _P fun z=>_11 1 z D h.q.he.2 F A B un ut hg hk wax0 wax1 wax3 d0x0 d1x0 d2x0
      ·exact _17 5 h.q.he.2 J F hs d1x0 d2x0
     ·exact _P fun z=>_9 17 z D h.q.hi A C B un ut uv ie hk g0x0 wax1 wax3 d1x0
   ·exact _P fun z=>_9 18 z D h.q.he.1 J A C B un ut ie hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_20 6 z h.q.he.2 h.q.ha A C B re un ut av cm ie hk lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact _P fun z=>_11 2 z F A C B un ut uv cm ie hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact _19 1 g0x0 d2x0
     ·exact _P fun z=>_11 3 z h.q.he.1 J A C B un ut ie hk rv g0x0 y d1x0 d1x1 d2x1
     ·exact _P fun z=>_11 4 z h.q.he.1 J A C B un ut ie hk rv y d1x0 d1x1 d2x0 d2x1
     ·exact _P fun z=>_11 5 z J A C B re un ut cm ie hk rv y d0x0 d1x0 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.cz;have C:=h.bi;have D:=h.q.hc;have F:=h.q.hv.2;have J:=h.q.hv.1;have K:=h.so;have V:=h.q.hL;have W:=h.pay.pole.1;have d:=h.q.ha;have g:=high.w2;have j:=h.q.he.1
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
   ·exact _8 0 J F d h.b0 K hg hw A wax0
   ·exact _8 1 J F d h.b0 K hg hw A wax0
   ·exact _P fun z=>_11 6 z D J F K B un ut hg ie la hw A wax0 wax1 wax2
   ·exact _P fun z=>_11 7 z D V F C K B un ut av hg ie la A wax0 wax1
   ·exact _P fun z=>_11 8 z D F C K B un ut av hg ie la A wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 k (41) with d1x0|d1x0
     ·exact _P fun z=>_11 9 z D V J C K B un ut hg ie la A wax0 wax2 d1x0
     ·exact _P fun z=>_11 10 z D V h.q.he.2 C B un ut av hg la A wax0 wax2 d0x0 d1x0
    ·exact _P fun z=>_9 19 z D V h.q.hi F C K B un ut ie g0x0 wax0 wax2 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact _P fun z=>_11 11 z D F C B av ie lm A g g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
      ·exact _6 1 h.q.he.2 J F d hg lm d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·exact _17 0 d hg A d1x1 d2x0 d3x0
       ·rcases step53 p (185) with d4x0|d4x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
         ·exact _P fun z=>_11 12 z D C B W ut A g0x0 wax0 wax1 wax2 d0x0 d1x1 d1x2 d3x0 d5x0
         ·exact _P fun z=>_11 13 z D j h.q.hi C B W ut A g0x0 wax0 wax1 wax2 d0x0 d1x1 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
         ·exact _P fun z=>_11 12 z D C B W ut A g0x0 wax0 wax1 wax2 d0x0 d1x1 d1x2 d3x0 d5x0
         ·exact _P fun z=>_11 13 z D j h.q.hi C B W ut A g0x0 wax0 wax1 wax2 d0x0 d1x1 d5x0
     ·rcases step53 b (0) with d2x0|d2x0
      ·exact _P fun z=>_11 14 z D h.q.hi d B W ut lm A g0x0 wax0 wax1 wax2 d0x0 d1x1 d2x0
      ·exact _21 2 h.q.he.2 C d0x0 d1x1 d2x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
      ·exact _8 2 J ay ie lm A d1x1 d2x0
      ·rcases step53 k (52) with d3x0|d3x0
       ·exact _8 10 J F ie lm A g0x0 wax0 d3x0
       ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
        ·exact _6 12 hg A wax0 d1x1 d3x0 d4x0
        ·exact _P fun z=>_11 15 z D j C B W ut ie lm A g0x0 wax0 wax1 wax2 d0x0 d4x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
      ·exact _8 2 J ay ie lm A d1x1 d2x0
      ·rcases step53 k (52) with d3x0|d3x0
       ·exact _8 10 J F ie lm A g0x0 wax0 d3x0
       ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
        ·exact _6 12 hg A wax0 d1x1 d3x0 d4x0
        ·exact _P fun z=>_11 15 z D j C B W ut ie lm A g0x0 wax0 wax1 wax2 d0x0 d4x0
    ·exact _P fun z=>_11 16 z D F C B W ie A g g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>_11 17 z D V F C B un ut ie lm A g high.w5 g0x0 wax0 y7
    ·exact _P fun z=>_11 18 z D V F C B un ut ie lm A g high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_11 19 z V J d C K B un ut ie la A g g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_11 20 z V J d C K B un ut ie la A g g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_11 21 z V j J C K B un ut ie la A g g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end ProofsJoinPayF64x72

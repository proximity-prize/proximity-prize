import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section UnitAffineLocal8x68
section
set_option maxHeartbeats 8000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower
namespace _F619_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def os:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)
def ot:=a (s (s (m 2 v12) os) (m 15 (s z1 v6))) (m 42 v0)
def ou:=a (s v3 v4) v7
def ov:=a (a (a (a (a (a (a (a (m 20000009500 (s v0 v1)) (m 20000003000 v1)) (m (-6727095494) v2)) (m 4423509955 v3)) (m 9241774152 (s v4 v5))) (m (-5279556026) v6)) (m (-3138024102) (s v7 v5))) (m 1319889007 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 977784751 v11)
def ow:=a (a (a (a (a (a (a (a (m 2145700782 (s v0 v1)) (m 1851418987 v1)) (m (-1743609316) v2)) (m 649794923 v3)) (m 788927103 (s v4 v5))) (m (-1345825938) v6)) (m (-857452777) (s v7 v5))) (m 11046815 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 276199528 v11)
def ox:=a (a (a (a (a (a (a (a (m 1714412510 (s v0 v1)) (m 1583548609 v1)) (m (-3339644586) v2)) (m 720463233 v3)) (m 949376561 (s v4 v5))) (m (-1669823793) v6)) (m (-993948078) (s v7 v5))) (m 33550609 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 318072363 v11)
def oy:=s (s (s os (m 42 v0)) (k 16)) (m 15 v8)
def oz:=s v4 v6
def oA:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def oB:=a (a ot (k 31)) (m 15 v8)
def oC:=s v2 v3
def oD:=s v8 v9
def oE:=s v3 v4
def oF:=s (a (m 3 v6) v2) (m 2 v0)
def oG:=a (a ot (k 21)) (m 15 v8)
def oH:=m 20 (a (a (s (a (a (s (n v8) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def oI:=m 20 (a (s (a (a (s (m (-4) v8) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def oJ:=s (a os (m 15 v6)) (m 42 v0)
def oK:=a (k 2) z1
def oL:=a z0 z1
def oM:=s v0 v1
def oN:=m 2 (k 16)
def oO:=m 20 (a (s (a (s (m 3 v4) (m 2 v8)) (m 2 (s z1 v6))) v6) z1)
def oP:=m 2 v12
def oQ:=s v10 (m 2 v5)
def oR:=a (s (m 4 v2) (m 3 v0)) v1
def oS:=m (-2) (k 16)
def oT:=s v6 v7
def oU:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def oV:=s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)
def oW:=a (k 5) z1
def oX:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def oY:=m 3 (k 16)
def oZ:=m (-6) (k 16)
def q0:=s v4 v5
def q1:=m 2 v13
def q2:=m 2 (a (k 50) z1)
def q3:=m 2 (a (k 43) z1)
def q4:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def bg:=E ou z0
def o:=L oR (s (m 2 v3) v7)
def I:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def j:=L z0 oD
def d:=L z0 v0
def b:=L z0 v11
def g:=L z0 v12
def i:=L z0 v2
def r:=L z0 v5
def bW:=L (k 2) v10
def bI:=L (s (m 2 v7) (m 2 v0)) v8
def c:=L v1 v0
def e:=L v8 (a z1 oD)
def bV:=T (a (a ow (m 24544047 v12)) (m 12968664 v10)) z0
def b4:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def f:=L z0 v10
def M:=L z0 v4
def gB:=L v7 z0
def b9:=L (a (a v6 v0) v2) z1
def ij:=L oL v7
def de:=L (m 2 v2) (a v3 v0)
def eL:=L oz (m 2 z0)
def cj:=L v3 (s v8 (m 2 v7))
def t:=L z0 v1
def dD:=L (m 2 oL) oz
def x:=L v6 z1
def cG:=L (a (s v8 (m 2 v7)) z1) v3
def dg:=L oD (m 2 z1)
def cH:=L (m 2 (a z1 z1)) oD
def dF:=L oD v8
def eR:=L (s oy (m 10 (a (s (s (m 7 v8) (m 12 v7)) (m 4 v4)) (k 3)))) oP
def eS:=L (s oy (m 20 (a (s (s (m 3 v8) (m 5 v7)) (m 2 v4)) z1))) oP
def ba:=L (a (a oV v8) v6) v12
def b0:=L (a v0 v2) z1
def q:=L z0 v6
def jt:=L (k 128) (m 2 ou)
def jx:=L (m 2 ou) (k (-128))
def jD:=L (n v0) v3
def N:=L (a v0 v2) v6
def cO:=L (k 128) v13
def bq:=L v7 (a v4 v0)
def B:=T (a (a (a (a ow (m 2101297888 v6)) (m 24544047 v12)) (m 12968664 v10)) (m 6000 v13)) z0
def f2:=E v6 (s (a (m 2 v8) v7) v4)
def f3:=L oR (s (m 2 v3) v6)
def gc:=L z0 v7
def hk:=L (k 128) v8
def hn:=L (m 2 (a oE v6)) (m 128 (k 2))
def lJ:=L q0 (m 2 (k 50))
def cz:=L v5 z1
def hw:=L (a v0 v2) v5
def o0:=L q2 q0
def o1:=L v4 (k 102)
def o2:=L (a (k 102) z1) v4
def hx:=L (m 2 ou) (m 128 (k 2))
def e9:=L (s v13 (k 128)) v11
def o3:=L oz (m 2 (k 51))
def h:=E v7 (s (a q1 v8) v4)
def hy:=L (m 2 (a (k 51) z1)) oz
def o4:=L v7 (k 154)
def hz:=L (a (k 154) z1) v7
def o5:=L v3 (k 77)
def o6:=L (a (k 77) z1) v3
def hA:=L (k 2) v0
def bP:=L v0 z0
def o7:=E v10 (k 128)
def o8:=E v6 (s (a (m 2 v10) v7) v3)
def o9:=G (m 2 (s (m 3 v3) (m 2 v10))) (a (m 3 (s v7 v0)) v5)
def oa:=L (a v0 v1) v5
def ob:=L (m 128 oK) (m 2 (a oC v6))
def oc:=L (s (a (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v7) v5)) (m 4 v8)) (m 10 v4)) (m 48 v0)) (k 28)) v9
def od:=L (s v3 v5) (m 2 (k 43))
def oe:=L (s v8 (m 2 v4)) (m 4 (k 42))
def og:=L v9 (k 146)
def V:=E v13 (k 128)
def b5:=G (m 2 (s (m 3 v4) q1)) (a (m 3 (s v8 v0)) v6)
def bj:=L (m 128 oK) (m 2 ou)
def bh:=L (s (a (a (s os (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v12
def f6:=L oQ (m 4 (k 42))
def hB:=L v3 (k 106)
def cm:=L (a (k 106) z1) v3
def ea:=L oz (m 2 (k 43))
def w:=L v2 z0
def hC:=L v10 (k 173)
def oh:=L v7 (k 171)
def oi:=L (a (k 171) z1) v7
def b6:=L (m 5 v7) (a (a (s (a (m 4 v13) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def oj:=L (a (k 173) z1) v10
def b7:=L (a v2 (m 3 v5)) v8
def ol:=L oQ (m 4 (k 43))
def om:=L (m 4 (a (k 43) z1)) oQ
def eb:=L q3 oz
def f7:=E v6 (k 128)
def cP:=L (a v0 v1) z1
def oo:=L (a v0 v1) v4
def cA:=L (m 128 oK) (m 2 (a oC v5))
def op:=L q3 oE
def f8:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def oq:=L v2 (k 106)
def gd:=L v10 (k 168)
def gf:=L v7 (k 173)
def fE:=L (a (k 173) z1) v7
def dU:=L oz (m 2 (k 44))
def dV:=L (m 2 (a (k 44) z1)) oz
def hD:=L (a (k 168) z1) v1
def hE:=L (s v1 (m 2 v0)) (m 4 (k 42))
def fF:=L z1 v5
def gr:=L v12 (k 132)
def gs:=L v8 (k 5)
def hF:=L oW v0
def hG:=L oM (m 2 (k 2))
def ey:=L v0 (a z1 oM)
def dd:=E v4 (s (a (m 2 v6) v5) v2)
def hH:=L oW v5
def ez:=L (a v0 v1) v3
def hI:=L (k 128) v6
def hJ:=L q3 oC
def fG:=L (m 5 v4) (a (a (s (a (m 4 v6) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def hK:=L v2 (k 88)
def hL:=L (a (k 88) z1) v4
def eA:=L (m 4 (a (k 42) z1)) oQ
def gu:=L v12 (k 134)
def hM:=L oW v8
def gv:=L (m 2 oK) oD
def hN:=L (a (k 132) z1) v12
def fH:=L (a (k 134) z1) v12
def dW:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def dx:=L (s (s (s oJ (k 31)) (m 15 v8)) (m 20 oA)) oP
def bm:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bU:=L (k 2) oF
def eB:=L (s (s (s oJ (k 31)) (m 15 v8)) (m 20 oF)) oP
def dy:=L v8 z1
def gw:=L (k 2) v8
def dz:=L oF oA
def gx:=L (s (s (s oJ (k 21)) (m 15 v8)) (m 20 oA)) oP
def bu:=L (s (s (s oJ (k 21)) (m 15 v8)) (m 20 oF)) oP
def hO:=L oz (m 2 (k 45))
def dA:=E v5 (s (a (m 2 v8) v6) v3)
def dB:=E v8 (k 128)
def ci:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def hP:=L (m 2 (a (k 45) z1)) oE
def hQ:=L oT (m 2 (k 5))
def b1:=L v1 z0
def fI:=L v2 (k 108)
def fJ:=L v6 (a z1 oT)
def eC:=E v4 (s (a (m 2 v7) v5) v2)
def eD:=L (k 128) v7
def cc:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def hR:=L (m 2 oW) (s v5 v6)
def eE:=L (m 5 v4) (a (a (s (a (m 4 v7) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def hS:=L oC (m 2 (k 45))
def eF:=L (s v5 v6) v5
def cd:=L v3 z1
def hT:=L (m 2 (a (k 45) z1)) oC
def hU:=L v2 (k 92)
def eG:=E v2 (s (a (m 2 v4) v3) v1)
def fK:=E v4 (k 128)
def hV:=L (a (k 92) z1) v1
def dC:=L (m 128 oK) (m 2 (a oM v2))
def gy:=L v0 (k 108)
def hW:=L v3 (k 13)
def hX:=L (a (k 13) z1) v0
def hY:=L oM (m 2 (k 6))
def gz:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def cW:=L oL v6
def gA:=L (m 2 (a (k 6) z1)) oD
def hZ:=L v4 (k 93)
def i0:=L oL v1
def i1:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def fL:=E v2 (s (a (m 2 v5) v3) v1)
def eH:=E v5 (k 128)
def i2:=L (a (k 93) z1) v1
def i3:=L oE (m 2 (k 7))
def fM:=L v3 (a z1 oE)
def i4:=L (a (k 93) z1) v0
def i5:=L oM (m 2 (k 46))
def fN:=L v1 z1
def i6:=L (m 2 (a (k 46) z1)) oC
def i7:=L v2 (k 94)
def i8:=L (a (k 94) z1) v3
def eI:=L v4 z1
def fO:=L (a (k 108) z1) v3
def i9:=L oz (m 2 (k 47))
def ia:=L (m 2 (a (k 47) z1)) oE
def ib:=L oT (m 2 (k 9))
def eJ:=L v2 (k 109)
def ic:=L (m 2 (a (k 9) z1)) (s v5 v6)
def ie:=L v2 (k 96)
def ig:=L (a (k 96) z1) v1
def ih:=L v0 (k 109)
def ii:=L v3 (k 20)
def ik:=E v5 (s (a (m 2 v7) v6) v3)
def il:=E v7 (k 128)
def im:=L (a (k 20) z1) v6
def io:=L (m 5 v5) (a (a (s (a (m 4 v7) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def gC:=L oz (m 2 (k 48))
def ip:=L v12 (k 244)
def iq:=L (a (k 20) z1) v8
def ir:=L (a (k 244) z1) v12
def eK:=L (m 5 v5) (a (a (s (a (m 4 v8) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def it:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v6) v4)) (m 15 v4)) (m 42 v0)) (k 21)) (m 15 v6)) (m 20 (s (a (m 3 v4) v1) (m 2 v0)))) (m 2 v7)
def iu:=L v7 (k 208)
def gD:=L oL v0
def fP:=L v2 z1
def iv:=L (m 2 (a (k 48) z1)) oE
def gE:=L (a (k 109) z1) v3
def iw:=L oD (m 2 (k 13))
def ix:=L (m 2 (a (k 13) z1)) oT
def fQ:=L oT v6
def iy:=L (m 2 (a (k 13) z1)) oD
def iz:=L oz (m 2 (k 50))
def iA:=L v7 (k 183)
def iB:=L (a (k 183) z1) v4
def iC:=L (m 5 v4) (a (a (s (a (m 4 v5) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def gF:=L oC (m 2 (k 50))
def iD:=L q2 oE
def iE:=L oT (m 2 (k 14))
def gG:=L v2 (k 110)
def iF:=L (m 2 (a (k 14) z1)) (s v5 v6)
def iG:=L q2 oC
def iH:=L v2 (k 102)
def iI:=L (a (k 102) z1) v1
def fR:=L v0 (k 110)
def iJ:=L v3 (k 31)
def iK:=L (a (k 31) z1) v0
def iL:=L oM (m 2 (k 15))
def dX:=L oL v3
def iM:=L (a (k 31) z1) v5
def iN:=L (m 128 oK) (m 2 (a (s v1 v2) v4))
def iO:=L v1 (k 110)
def iP:=L (a (k 103) z1) v1
def iQ:=L oE oN
def iR:=L (a (k 103) z1) v0
def iS:=L oM (m 2 (k 51))
def iT:=L (m 2 (a (k 51) z1)) oC
def iU:=L v2 (k 104)
def iV:=L (a (k 104) z1) v1
def iW:=L oE (m 2 (k 17))
def dY:=L (a (k 110) z1) v3
def gH:=L oD (m 2 (k 17))
def iX:=L v12 (k 152)
def iY:=L v4 (k 104)
def iZ:=L (a (k 104) z1) v4
def j0:=L (m 2 (a (k 17) z1)) oT
def j1:=L (m 2 (a (k 17) z1)) (s v5 v6)
def j2:=L oC (m 2 (k 52))
def fS:=L (m 2 (a (k 52) z1)) oz
def j3:=L v8 (k 38)
def j4:=L v12 (k 141)
def j5:=L (a (k 141) z1) v12
def j6:=L (a (k 38) z1) v8
def dZ:=E v1 z1
def eM:=E v5 z1
def fT:=L q4 (s (a (m 3 v3) v1) (m 2 v0))
def eN:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def eO:=L (s (s (a os (m 35 v6)) (k 25)) (m 21 v0)) v12
def cX:=E v11 v13
def j7:=E v13 (m 2 (k 128))
def j8:=E v13 (m 3 (k 128))
def df:=L q1 (m 3 v11)
def j9:=L (m 4 (k 128)) v11
def J:=L z0 v13
def y:=L z0 v14
def ce:=L z0 v15
def l:=L (m 2 v5) v10
def eP:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def cy:=L v6 v4
def A:=T (a (a (a (a (a ov (m 401241595 v12)) (m 6000 v10)) (m 2362799398 v13)) (m 595444844 v14)) (m 479433559 v15)) z0
def be:=L (k 16) v13
def fU:=L (m 0 (k 16)) v15
def W:=E (m 4 ou) (k 16)
def dh:=L (a (s os (m 18 v10)) (m 10 v5)) v12
def D:=L (k (-16)) v14
def cf:=L z0 v8
def b2:=L (m (-3) (k 16)) v15
def bf:=L v8 (a (a (m 2 v4) v0) z1)
def e0:=L z0 (a oB oX)
def b8:=L v5 z0
def gI:=L (a v2 v5) z1
def fV:=L z0 (a oG oX)
def fW:=L z0 (a oG oU)
def fX:=L z0 (a oG oO)
def fY:=L z0 (a (m 6 oG) oH)
def fZ:=L z0 (a (m 12 oG) oI)
def g0:=L z0 (a oB oU)
def eQ:=L z0 (a oB (m 20 (s (a (a v8 (m 3 (s z1 v6))) v6) (m 4 v7))))
def dE:=L z0 (a oB oO)
def gJ:=L (s oy (m 20 (s (a (k 3) v2) (m 2 v0)))) oP
def bC:=L v10 z0
def gK:=L (s oy (m 20 (s (a v8 (k 3)) (m 4 v7)))) oP
def g1:=L (a v4 (m 2 v7)) (m 2 v8)
def gL:=L (s oy (m 20 (a (s (m 3 v4) (m 2 v8)) (k 3)))) oP
def e1:=L z0 (a (m 6 oB) oH)
def ja:=L z0 (a (m 12 oB) oI)
def e2:=L (a (a (s (m 8 v3) (m 4 v7)) v8) v6) (s (a (k 34) (m 31 v0)) z1)
def cI:=L oZ v15
def cJ:=L oN (m 4 ou)
def jb:=L (s (a (s os (m 40 v4)) (m 10 v8)) (k 2)) (m 3 (a (a v12 (k 34)) (m 31 v0)))
def gM:=E (m 4 ou) (k (-16))
def g2:=L z0 (a (a v3 v7) v0)
def jc:=L oS v15
def e3:=L v5 (a v3 v0)
def jd:=L (a (a v4 v0) v1) z1
def je:=L z0 (a (a v2 v5) v0)
def jf:=L (m 4 (a oC v5)) oS
def jg:=L oE (m 2 (k 3))
def jh:=L (a oZ (m 1 (m 4 ou))) v15
def ji:=L (m 2 (a (k 3) z1)) oz
def jj:=L (m 4 ou) oS
def gN:=L (a oZ (m 1 (m 4 ou))) v16
def b3:=L (k (-16)) v15
def g3:=L (s q1 v0) v4
def ck:=L (s v13 (k 16)) v11
def z:=T (a (a (a (a (a (a (a ov (m 5000 v6)) (m 401241595 v12)) (m 6000 v10)) (m (-5258374730) v13)) (m 2362799398 v14)) (m 595444844 v15)) (m 479433559 v16)) z0
def g4:=L (a q1 v8) (a v7 v4)
def jk:=L (m 4 ou) z0
def bD:=L oZ v16
def eT:=L (m 4 ou) (k 16)
def di:=L (k 3) v8
def gO:=E (m 4 ou) oN
def gP:=L (a (k 16) v6) v4
def gQ:=L v13 v4
def jl:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def jm:=L oY (m 4 ou)
def jn:=L v7 v4
def cK:=E v3 (s v4 v7)
def gR:=L (m (-4) (k 16)) v16
def cL:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def eU:=L (m 4 (s (s (a v8 q1) v7) v4)) v17
def gS:=L v17 (k 16)
def eV:=L (s (m 4 v13) (m 2 (a v4 v0))) v17
def gT:=L (m 1 (k 16)) v16
def eW:=L oN v15
def gU:=L v17 oN
def g5:=L (m 6 (k 16)) v16
def gV:=L v17 oY
def bE:=E v13 (k 16)
def gW:=L (a v6 v5) (a v4 v0)
def jo:=L (m 2 v2) v4
def jp:=L (m 4 (k 16)) v15
def gX:=L (a oS (m 2 v17)) v16
def gY:=L oN v13
def gZ:=L (s v17 (k 16)) v15
def jq:=E (m 4 (a oE v5)) (m 0 (k 16))
def eX:=E v5 (s (a (m 2 v7) v6) v4)
def e4:=L oR (s (m 2 v3) v5)
def h0:=L (a v4 z1) v5
def eY:=L (k 16) v7
def jr:=E (m 4 (a oE v5)) (m 1 (k 16))
def js:=L (a v4 z1) v7
def cY:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def g6:=E (m 4 ou) oY
def g7:=L (m (-3) (k 16)) v16
def ju:=L v4 (k 14)
def jv:=L (a (k 14) z1) v4
def h1:=E (m 4 ou) (m 4 (k 16))
def cg:=L oS v16
def g8:=E (m 4 (a oE v5)) (m 5 (k 16))
def h2:=L v4 (k 11)
def jw:=L v4 (k 10)
def cZ:=E (m 4 ou) (m 5 (k 16))
def jy:=L (a (k 10) z1) v4
def cM:=L (m 0 (k 16)) v16
def jz:=L v7 (k 21)
def jA:=L (a (k 21) z1) v5
def jB:=L (a (k 11) z1) v0
def jC:=L oM (m 2 (k 5))
def h3:=L (a (k 11) z1) v4
def h4:=L (m 2 oW) oz
def cl:=E v2 z1
def cN:=E v8 z1
def jE:=L oM (m 2 z0)
def eZ:=L (m 2 oL) oD
def jF:=L v4 (k 12)
def jG:=L (a (k 12) z1) v4
def h5:=L oA oF
def jH:=E (m 4 ou) (m 6 (k 16))
def e5:=L (m 7 (k 16)) (m 4 ou)
def h6:=L oA z0
def f0:=L (m 8 (k 16)) (m 4 ou)
def e6:=E v13 oN
def jI:=L (m 4 ou) (m 9 (k 16))
def jJ:=E (m 4 ou) (m 10 (k 16))
def g9:=L (m 11 (k 16)) (m 4 ou)
def jK:=L v4 (k 21)
def jL:=L (a (k 21) z1) v4
def f1:=E v13 oY
def jM:=L (m 4 ou) (m 15 (k 16))
def jN:=E v5 oY
def e7:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def jO:=L oC (m 2 (k 15))
def h7:=E (m 4 ou) (m 16 (k 16))
def jP:=L (m 2 (a (k 15) z1)) oz
def jQ:=L (m 17 (k 16)) (m 4 ou)
def jR:=L (m 4 (k 16)) v11
def bF:=T (a (a ox (m 27592211 v12)) (m 6000 v10)) z0
def jS:=L v3 (k (-1))
def jT:=L (a (k (-1)) z1) v3
def jU:=L v4 z0
def h8:=L oL v4
def jV:=L oD (m 2 z0)
def h9:=E v6 z0
def ha:=L (k 2) v4
def jW:=L v3 z0
def jX:=E (a oM v3) z0
def jY:=L (a (s v4 (m 2 v3)) z1) v0
def jZ:=L (a v1 (m 2 v3)) (m 2 v4)
def l0:=L (s v1 v2) (m 2 z0)
def l1:=L (k 1024) (m 2 ou)
def l2:=L (m 2 ou) (k (-1024))
def bJ:=L (k 1024) v13
def l3:=L (m 2 v5) (a v4 v0)
def U:=T (a (a (a (a ox (m 2531130729 v6)) (m 27592211 v12)) (m 6000 v10)) (m 6000 v13)) z0
def l4:=L z1 v4
def hb:=L (m 2 ou) (m 1024 z0)
def l5:=L (m 1024 oL) (m 2 (a oC v4))
def l6:=L v2 (k 2)
def l7:=L v4 (a v3 v0)
def l8:=L oK v3
def l9:=L (m 1024 oL) (m 2 ou)
def la:=L (s (m 5 oV) (m 40 v4)) (m 3 (a (a v12 (m 8 v10)) (m 4 v5)))
def lb:=L v3 (k 3)
def lc:=L (a (k 3) z1) v3
def ld:=L (k 1024) v5
def lf:=L v2 (k 682)
def hc:=L (k 1024) v8
def hd:=L (m 2 (a oE v6)) (m 1024 (k 2))
def lg:=L q0 (m 2 (k 341))
def br:=E v13 (k 1024)
def he:=L (a (k 682) z1) v4
def bO:=L (m 1024 oK) (m 2 ou)
def ga:=L oz (m 2 (k 341))
def lh:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def gb:=L (k 1024) v6
def hf:=L q4 z0
def e8:=L oC (m 2 (k 341))
def li:=E v5 (m 2 (k 1024))
def lj:=E v5 (m 3 (k 1024))
def lk:=L (m 4 (k 1024)) v5
def ll:=L v3 (k 613)
def lm:=L (a (k 613) z1) v3
def dG:=L (m 2 ou) (m 1024 (k 2))
def ln:=L oz (m 2 (k 409))
def lo:=L (k 2) v1
def lp:=L (s v1 (m 2 v0)) (m 4 z0)
def hg:=L (m 2 (a (k 409) z1)) oz
def hh:=L (m 4 oL) oQ
def hi:=L v3 (k 614)
def hj:=L (a (k 614) z1) v3
def lq:=L (k 2) v7
def lr:=L (m 2 (a (k 409) z1)) q0
def ls:=L v4 (k 820)
def lu:=L (a (k 820) z1) v4
def f4:=L (m 2 (a (k 341) z1)) oz
def f5:=E v6 (k 1024)
def hl:=L (m 2 (a (k 341) z1)) oC
def lv:=E v8 (k 1024)
def lw:=G (m 2 (s (m 3 v3) (m 2 v8))) (a (m 3 (s v6 v0)) v4)
def hm:=L (m 1024 oK) (m 2 (a oC v5))
def lx:=L (m 2 (a z1 z1)) oT
def ly:=L v2 (k 853)
def lz:=L (a (k 853) z1) v3
def lA:=L oz (m 2 (k 342))
def lB:=L (m 2 (a (k 342) z1)) oC
def lC:=L v2 (k 686)
def lD:=L (a (k 686) z1) v4
def lE:=L oD (m 2 (k 3))
def lF:=E v3 (s (a (m 2 v6) v4) v1)
def lG:=L (m 2 (a (k 3) z1)) q0
def lH:=L (m 5 v3) (a (a (s (a (m 4 v6) (m 4 v1)) (m 2 v2)) (m 5 v0)) (k 2))
def lI:=L (s v1 v2) (m 2 (k 343))
def lK:=L q0 v4
def lL:=L (m 2 (a (k 343) z1)) oE
def lM:=L v2 (k 854)
def ho:=L (a (k 854) z1) v3
def lN:=L oD (m 2 (k 6))
def hp:=L oz (m 2 (k 345))
def lO:=L v7 (k 1371)
def lP:=L (a (k 1371) z1) v4
def lQ:=L v5 (k 14)
def lR:=L (a (k 14) z1) v8
def hq:=L (m 2 (a (k 345) z1)) oz
def lS:=L oD (m 2 (k 8))
def hr:=L (m 2 (a (k 8) z1)) oD
def lT:=L (a (k 3248) z1) v12
def hs:=E v13 (m 2 (k 1024))
def ht:=E v13 (m 3 (k 1024))
def hu:=L (m 4 (k 1024)) v11
def hv:=L (s v13 (k 1024)) v11
def lU:=L v7 (k 1228)
def lV:=E v3 z1
def lW:=E v4 (k 1024)
def lX:=L (a (k 1228) z1) v2
def lY:=L (k 4) (s (m 2 v0) v2)
def lZ:=L (m 2 (a oM v2)) (m 1024 (k 2))
def bb:Int:=28353592776
def bc:Int:=5753202708
def bd:Int:=7145338128
def bi:Int:=11733417012
def bk:Int:=24544047
def bl:Int:=78000
def bn:Int:=15838668084
def bo:Int:=5279556028
def bp:Int:=636144726
def bs:Int:=201303654
def bt:Int:=3911139004
def bv:Int:=1917734236
def bw:Int:=22093630
def bx:Int:=22529701
def bz:Int:=2381779376
def bA:Int:=67101218
def bB:Int:=9451197592
def bG:Int:=276199528
def bH:Int:=552399056
def bK:Int:=111684735
def bL:Int:=31677408168
def bM:Int:=401241595
def bN:Int:=70124588
def bQ:Int:=11046815
def bR:Int:=1908434178
def bS:Int:=335054205
def bT:Int:=67589103
def bX:Int:=10559136056
def bY:Int:=19555695020
def bZ:Int:=26000
def ca:Int:=55184422
def cb:Int:=92864088
def ch:Int:=49088094
def cn:Int:=11908896880
def co:Int:=1604966380
def cp:Int:=165553266
def cq:Int:=2407449570
def cr:Int:=26397780140
def cs:Int:=27592211
def ct:Int:=294281795
def cu:Int:=35062294
def cv:Int:=47255987960
def cw:Int:=6927920072
def cx:Int:=9588671180
def cB:Int:=261727802
def cC:Int:=4814899140
def cD:Int:=52795680280
def cE:Int:=802483190
def cF:Int:=8024831900
def cQ:Int:=34974112256
def cR:Int:=46432044
def cS:Int:=636112724
def cT:Int:=69279200720
def cU:Int:=785183406
def cV:Int:=84907272656
def d0:=-37345025565
def d1:Int:=104922336768
def d2:Int:=141767963880
def d3:Int:=145278372032
def d4:Int:=158387040840
def d5:Int:=20336086553
def d6:Int:=24074495700
def d7:Int:=28766013540
def d8:Int:=45059402
def d9:Int:=588563590
def da:Int:=649794923
def db:Int:=79193340420
def dc:Int:=82776633
def dj:=-12448341855
def dk:Int:=103491136828
def dl:Int:=105591020520
def dm:Int:=174870561280
def dn:Int:=20783760216
def dp:Int:=241194209764
def dq:Int:=2745275872
def dr:Int:=2745357880
def ds:Int:=35726690640
def dt:Int:=52461168384
def du:Int:=684540742952
def dv:Int:=77618352621
def dw:Int:=84907142656
def dH:=-103491136828
def dI:Int:=1376206293
def dJ:Int:=13855840144
def dK:Int:=138887400084
def dL:Int:=1631556803
def dM:Int:=2161389699
def dN:Int:=25872784207
def dO:Int:=30246136228
def dP:Int:=318072363
def dQ:Int:=33550609
def dR:Int:=3816922359
def dS:Int:=67107218
def dT:Int:=8236073640
def ec:Int:=101814779056
def ed:Int:=1190889688
def ee:Int:=122720235
def ef:Int:=129888916968
def eg:Int:=134214436
def eh:Int:=135178206
def ei:Int:=14176796388
def ej:Int:=1743609316
def ek:Int:=1955569502
def el:Int:=254721427968
def em:Int:=2639778014
def en:Int:=2876601354
def eo:Int:=3166186045
def ep:Int:=316773061560
def er:Int:=3572669064
def es:Int:=435835116096
def et:Int:=4725598796
def eu:Int:=5866708506
def ev:Int:=63354612312
def ew:Int:=958867118
def f9:=-265409817300
def fa:=-310473410484
def fb:Int:=1272307453
def fc:Int:=15253065846
def fd:Int:=15838704084
def fe:Int:=16049663800
def ff:Int:=16730918824
def fg:Int:=17259608124
def fh:Int:=17487056128
def fi:Int:=175311470
def fj:Int:=1893960597
def fk:Int:=194640906332
def fl:Int:=205087180744
def fm:Int:=210995716
def fo:Int:=21118204104
def fp:Int:=21436014384
def fq:Int:=3487218632
def fr:Int:=40259398984
def fs:Int:=402643308
def ft:Int:=46295800028
def fu:Int:=47516004252
def fv:Int:=5279568028
def fw:Int:=58667085060
def fx:Int:=61008259659
def fy:Int:=7343822900
def fz:Int:=78395127628
def fA:Int:=788927103
def fB:Int:=8494845184
def fC:Int:=85060778328
def fD:Int:=949376561
def gg:=-26540981730
def gh:=-4423509955
def gi:=-6440277076
def gj:=-74690051130
def gk:Int:=116577567360
def gl:Int:=121370474076
def gm:Int:=131010800268
def gn:Int:=235185382884
def go:Int:=305444337168
def gp:Int:=309874127768
def gq:Int:=495915637732
@[reducible] def c0:List FQ.C:=[p [hA,bP] [1,1]]
@[reducible] def c1:List FQ.C:=[p [hD,hE,bP] [1,1,2],p [hF,hG,ey] [1,1,1],p [hX,hY,ey] [1,1,1],p [i4,i5,fN] [1,1,1],p [iK,iL,ey] [1,1,1],p [iR,iS,fN] [1,1,1],p [jB,jC,fN] [1,1,1],p [hA,jE,ey] [1,1,1],p [lo,lp,bP] [1,1,2]]
@[reducible] def c2:List FQ.C:=[p [d,gz,b1,w] [2,1,1,3],p [gD,gz,b1,fP] [2,1,1,3]]
@[reducible] def c3:List FQ.C:=[p [d,cc,hT,b1,hU] [2,1,3,1,3],p [i0,i1,c,w,cd] [2,1,2,1,3],p [d,cc,i6,b1,i7] [2,1,3,1,3],p [d,cc,iG,b1,iH] [2,1,3,1,3],p [d,cc,iT,b1,iU] [2,1,3,1,3],p [d,cc,lB,b1,lC] [2,1,3,1,3]]
@[reducible] def c4:List FQ.C:=[p [eG,fK,hV,dC,gy,hW] [2,4,4,1,2,2],p [eG,fK,ig,dC,ih,ii] [2,4,4,1,2,2],p [eG,fK,iI,dC,fR,iJ] [2,4,4,1,2,2],p [jX,jY,jZ,l0,fP] [2,2,1,1,1],p [dZ,cP,l5,l6,l7] [-2,2,1,2,2]]
@[reducible] def c5:List FQ.C:=[p [fL,eH,i2,dC,i3,gy,fM] [2,4,4,1,2,2,2],p [fL,eH,iP,dC,iQ,fR,fM] [2,4,4,1,2,2,2],p [fL,eH,iV,dC,iW,fR,fM] [2,4,4,1,2,2,2],p [dZ,eM,d,fT,cd,eN] [-3,1,1,1,2,1],p [jd,je,t,jf,jg] [4,4,4,1,4],p [g8,jA,e4,b0,t,i,h2] [1,6,2,6,2,14,4],p [jN,e7,cP,t,M,jO,cd] [-4,1,3,3,3,6,5],p [dZ,eM,ez,hf,eN] [-5,1,1,1,1]]
@[reducible] def c6:List FQ.C:=[p [jq,eX,e4,b0,h0,t,i,q,eY] [1,-1,2,6,5,2,14,1,2],p [jr,eX,e4,b0,h0,t,i,q,eY] [1,-1,2,6,5,2,14,1,2],p [g8,eX,e4,t,i,q,eY,bP,h2] [1,-6,2,2,8,6,12,6,10],p [g8,eX,e4,b0,t,i,q,eY,jw] [1,-6,2,6,2,14,6,12,10]]
@[reducible] def c7:List FQ.C:=[p [f2,f3,b0,t,i,gc,hk,hn,lJ,cz] [-3,1,3,1,7,3,6,1,5,5]]
@[reducible] def c8:List FQ.C:=[p [f2,f3,hw,t,i,gc,hk,o0,hn,o1] [-3,1,3,1,7,3,6,3,1,8],p [o7,o8,o9,oa,t,M,r,ob,oc,od,oe,og] [140,180,55,21,21,6,19,60,3,30,12,3],p [f7,cP,oo,t,cA,op,f8,oq] [8,4,6,10,5,2,2,10],p [dd,hH,ez,t,hI,hJ,fG,hK] [-5,5,5,5,6,3,1,12],p [dA,dB,d,ci,cA,hP,hQ,b1,fI,fJ] [6,12,8,4,3,12,6,4,6,6],p [eC,eD,cc,hR,eE,hS,eF,b1,cd] [-10,12,5,10,2,18,10,5,29],p [f7,i8,ci,cA,f8,b1,fI,eI] [8,2,5,5,2,5,10,11],p [dA,dB,d,ci,cA,ia,ib,b1,eJ,fJ] [6,12,8,4,3,12,6,4,6,6],p [eC,eD,cc,ic,eE,eF,b1,ie,cd] [-10,12,5,10,2,10,5,18,11],p [ik,il,im,ci,cA,io,b1,fI,eI] [-2,12,2,10,9,4,10,18,22],p [dA,dB,ci,cA,eK,it,bP,b1,eJ,iu] [-30,420,40,255,120,3,526,100,390,6],p [f7,ci,cA,iv,f8,bP,b1,eJ] [8,2,5,2,2,6,2,10],p [dA,dB,ci,cA,ix,eK,fQ,b1,eJ,eI] [-2,12,10,9,2,4,2,10,18,22],p [eH,iB,cc,iC,gF,b1,cd] [8,10,5,2,8,5,19],p [dA,dB,d,ci,cA,iD,iE,b1,gG,fJ] [6,12,8,4,3,12,6,4,6,6],p [eC,eD,cc,iF,eE,gF,eF,b1,cd] [-10,12,5,10,2,18,10,5,29],p [dd,f7,dX,iM,iN,fG,bP,iO] [-2,12,8,2,9,4,20,18],p [dA,dB,ci,cA,j0,eK,fQ,b1,gG,eI] [-2,12,10,9,2,4,2,10,18,22],p [eC,eD,cc,j1,eE,j2,eF,b1,cd] [-10,12,5,10,2,18,10,5,29],p [e7,cP,ez,t,M,ld,lf] [1,2,1,3,3,4,6],p [f2,f3,b0,t,i,gc,hc,hd,lg,cz] [-3,1,3,1,7,3,6,1,5,5],p [dd,lh,cP,ez,t,gb,hf,e8] [3,2,4,2,6,2,3,3],p [li,e7,cP,t,M,e8,cd] [-4,1,3,3,3,6,5],p [lj,e7,cP,t,M,e8,cd] [-4,1,3,3,3,6,5]]
@[reducible] def c9:List FQ.C:=[p [e7,cP,t,M,lk,e8,cd] [1,3,3,3,4,6,5],p [dZ,dd,eM,cP,gb,e8,cd,eN] [-5,-1,-1,1,2,3,3,1],p [f2,f3,hw,t,i,hc,lq,lr,hd,ls] [-3,1,3,1,7,6,3,3,1,8],p [dd,f5,d,cc,hl,fT,b1,cz] [3,6,8,1,9,3,4,6],p [lv,lw,ci,hm,lx,eK,fQ,bP,b1,ly] [60,3,13,45,9,18,9,73,13,90],p [lF,gb,lG,lH,lI,lK,bP,fP] [-5,6,5,1,9,5,5,7],p [f5,ci,hm,lL,f8,bP,b1,lM] [8,2,5,2,2,6,2,10],p [dd,f5,lP,cc,fG,bP,b1,lQ] [12,36,27,2,3,11,2,12],p [eG,lV,lW,lX,lY,lZ] [2,2,4,5,1,1],p [dZ,dd,eM,f5,d,hl,fT,eN] [-1,2,5,4,5,6,3,1]]
@[reducible] def c10:List FQ.C:=[p [bg,o,I,j,d,b,g,i,r,bW,bI,c,e,bV] [-556898835,46448044,1345825938,8000,390619331,bG,bk,1133834736,cR,cu,11038815,247833751,11038815,1],p [bg,b4,j,d,f,b,g,i,M,r,c,gB,bV] [-649794923,1345825938,bQ,1851418987,cu,bG,bk,948042560,92896088,2738083920,ct,1507247700,1],p [b9,ij,o,I,f,b,g,i,r,de,eL,cj,e,bV] [556898835,1206398732,ct,1747476084,cu,bG,bk,3629925163,cR,72278148,958548981,bQ,bQ,1],p [o,I,d,t,f,b,g,i,r,dD,cj,x,e,bV] [330420869,504938278,649499897,36139074,cu,bG,bk,587950716,cR,283988825,bQ,556898835,bQ,1],p [bg,cG,I,d,f,b,g,i,r,bI,dg,c,e,bV] [-556898835,92896088,1345825938,251275199,cu,bG,bk,948042560,cR,127158925,23216022,ct,34262837,1],p [bg,o,cG,d,t,f,b,g,i,r,cH,dF,x,bV] [3944635515,2945969726,1301670678,1890594732,1474560751,fi,1380997640,ee,3065832324,232160220,1356904753,1301670678,6729129690,5],p [bg,o,I,d,f,b,g,i,r,cH,c,x,bV] [-512743575,68525674,1301670678,412696961,cu,bG,bk,1133834736,cR,bQ,225756121,44155260,1],p [b9,cG,I,f,b,g,i,r,bI,dg,c,x,e,bV] [305623636,da,fA,cu,bG,bk,139868526,cR,684057760,23216022,ct,251275199,34262837,1],p [o,cG,I,d,f,b,g,i,r,cH,dF,c,x,bV] [273623104,102548715,fA,515245676,cu,bG,bk,928737306,cR,113595530,102548715,20658691,556898835,1],p [bg,cG,I,f,b,g,i,r,bI,eR,dg,c,e,bV] [-26004837990,27582429811,88913961851,2349173698,18505368376,1141900751,61006099530,3110946948,12288775960,251275199,4068225464,19716880265,4808362069,67],p [bg,b9,o,cG,I,f,b,i,r,eS,c,x,e,bV] [582127990,472990152,583745028,1695989660,1977488096,bN,bH,3275727824,cb,bk,4818562,118453393,bw,2],p [ba,o,b0,I,f,b,i,r,q,jt,bI,c,e,bV] [ch,191040276,1231405192,2888068252,bN,bH,4284484168,cb,245504470,655107023,71181724,397523314,bw,2],p [o,j,d,f,b,g,r,jx,de,jD,c,x,bV] [137051348,bw,825393922,bN,bH,ch,cb,fA,1469506620,1133834736,451512242,2691651876,2],p [bg,b4,b9,o,I,j,b,g,i,bW,bI,c,e,bF] [-7598529172,eh,1046837612,523514812,18855869698,329346509,3816868356,331106532,1047257636,805286616,73260799,1046852000,73260799,12],p [b9,o,I,j,f,b,g,i,M,de,l,jS,bF] [1613479232,cB,1726168354,bA,bK,bp,ca,4495342960,172584768,2530952492,bx,1613481630,2],p [bg,jT,j,d,f,b,g,l,c,w,jU,cy,bF] [1987896156,3428822622,bA,3167097218,bK,bp,ca,bx,cB,6679289172,3428790620,3339647586,2],p [bg,b9,h8,I,f,b,g,l,jV,c,w,cj,e,bF] [-1616376686,86275184,261757406,3253372402,bK,bp,ca,bx,108349002,cB,86269184,175450220,175450220,2],p [bg,b9,h8,I,f,b,g,i,eZ,l,eL,c,bF] [-1440926466,261725404,261757406,3428822622,bK,bp,ca,440081476,bA,bx,350900440,cB,2],p [bg,b9,o,I,f,b,g,dD,l,c,w,cj,e,bF] [-4000568240,322115152,261757406,9299891994,bS,bR,cp,396935612,bT,523426000,68938752,bs,bs,6],p [bg,cl,h9,cN,j,d,f,b,g,ha,c,cj,b8,bF] [-2434874544,3339644586,1669823793,1714411311,dQ,1583548609,dS,dP,cs,3384251105,130863901,1714411311,bx,1],p [bg,b9,o,cG,g1,t,f,b,g,i,l,jW,e,bF] [12599910178,10018942758,6768472606,13605997970,6903650812,5983289200,bS,bR,cp,17054965666,bT,10220253606,bs,6],p [bg,dX,o,d,f,b,g,dD,l,bI,w,x,e,bF] [1591965918,2509436780,cB,2509439178,bK,bp,ca,306787204,bx,bA,5632377964,3032860382,bA,2],p [cl,h9,j,d,f,b,g,ha,de,c,b8,gB,bF] [1898718120,1669823793,dQ,863085376,dS,dP,cs,fD,720463233,130863901,bx,993948078,1],p [bg,o,d,t,f,b,g,dD,l,bI,w,x,e,bF] [2266460974,3294620186,7194,2509436780,bS,bR,cp,3429798392,bT,bs,6859386772,6589144366,bs,6]]
@[reducible] def c11:List FQ.C:=[p [bg,dX,d,f,b,g,dD,l,bI,c,w,x,e,bF] [1853693720,3294620186,3032894782,bK,bp,ca,d8,bx,bA,cB,6679289172,3294588184,bA,2],p [bg,b9,dX,o,cG,I,f,b,g,l,eR,c,e,bF] [-51198042836,19648043296,14053603508,6019153274,31204205666,188535280722,7036138305,40077117738,2590829026,1419371163,442894780,10469698252,4227376734,126],p [bg,b9,dX,o,cG,I,t,f,b,l,eS,x,e,bF] [3605577082,3152954492,2605652236,1520354454,5593060656,5401747604,735171048,bS,bR,bT,dc,1050357497,bs,6],p [ba,b9,o,I,f,b,q,l1,l,bI,c,bq,e,bF] [ca,2569346108,65309442,1924352648,bK,bp,1209235592,875891479,bx,122285640,196418360,1726183432,bA,2],p [b9,o,g2,j,d,t,f,b,g,l2,e3,x,bF] [6502814636,3383763220,3116334118,bs,3386487712,2598579814,fs,bR,cp,2848129683,eh,3516128122,6]]
@[reducible] def c12:List FQ.C:=[p [o,N,j,d,t,f,b,g,M,r,q,cO,bq,B] [da,888038940,bw,2164945104,61231333,bN,bH,ch,512743575,cb,622904960,12000,1065110631,2],p [o2,o,j,d,t,f,g,i,r,cO,hx,e9,o3,B] [2378724352,1004831800,bw,1276906164,416268210,bN,ch,532108568,cb,552411056,355036877,bH,1510943900,2],p [h,o,N,d,t,f,g,r,q,cO,hy,e9,o4,e,B] [bw,da,888038940,3230055735,61231333,bN,ch,cb,2222852796,508223796,1599947836,bH,1043017001,bw,2],p [h,hz,o,N,t,f,g,i,r,cO,hy,e9,o5,e,B] [bQ,387309588,1233715550,1555445868,939433755,cu,bk,4746698752,cR,254111898,799973918,bG,1817636177,bQ,1],p [h,hz,o6,o,N,d,f,g,r,cO,hx,e9,c,e,B] [bw,401204595,1911400316,494068683,1510943900,4225644508,bN,ch,cb,508223796,799973918,bH,94494907,bw,2],p [V,h,b5,N,b,i,r,bj,bh,f6,dg,c,hB,e,B] [4467126042,6141291449,1953862714,2832054899,bG,1088445583,165644726,2396478866,bk,63113894,145936257,ct,3161400929,156983072,1],p [V,h,b5,cm,d,b,r,q,bh,f6,ea,c,w,e,B] [3231717634,4045001151,1214566667,4894670409,5444899728,828598584,496934178,2973525680,73632141,189341682,875617542,882845385,5230827948,33140445,3],p [V,h,b5,ba,N,b,i,r,bj,bh,dg,c,hB,e,B] [23240457324,32405149682,10392448510,126227788,16913074838,2209596224,2964200310,1072702232,11819062277,bN,662578904,2354254360,14624959346,750953424,8],p [V,h,b5,cm,j,d,b,r,q,bh,c,hC,w,oh,B] [853199362,1034367573,303882446,dL,bQ,2117885905,bG,291872514,1182074631,bk,ct,63113894,ej,313966144,1],p [V,h,b5,cm,oi,b,r,b6,bh,ea,c,hC,w,e,B] [2396618174,2342790953,736341301,dL,1814966576,bG,291872514,164101868,bk,1942737222,ct,63113894,ej,bQ,1],p [V,h,b5,cm,oj,b7,d,b,bh,ol,ea,c,w,e,B] [284299030,1348333717,603090601,dL,974880067,594705136,1220261440,bG,bk,1037993961,1481282786,ct,1148904180,bQ,1],p [V,h,b5,ba,cm,d,b,r,q,om,ea,c,w,e,B] [2053603378,2866886895,920038103,73632141,2538441897,511546281,828598584,349669896,2973525680,105186882,286560414,882845385,5230827948,33140445,3],p [V,h,ba,d,b,r,q,bj,eb,bh,dg,c,w,e,B] [8890083168,4445047584,31556947,3566067673,bH,268175558,9906349674,1126645651,8276193092,17531147,4303741272,d9,fq,4325834902,2],p [V,b5,ba,N,b,r,bj,cH,b6,bh,ea,dF,c,w,B] [86154979780,14021515727,1262277880,77223743621,22095962240,10727022320,45065826040,47716799661,35560380672,701245880,73124796730,46833054461,23542543600,62265001659,80],p [V,h,cm,d,b,r,q,cH,eb,bh,c,gd,w,gf,B] [245434470,ee,dL,3029533243,bG,291872514,1789839523,bQ,911647338,bk,ct,63113894,ej,1225613482,1],p [V,h,cm,fE,N,b,r,b6,bh,dU,c,gd,w,e,B] [21194375024,936369350,11420897621,15650131236,2945365204,1933396696,2043107598,4830419581,171808329,12862819253,2059972565,441797258,9259900008,77327705,7],p [V,h,d,b,r,q,bj,dV,b6,bh,c,gd,w,e,B] [5088853752,267534100,366819546,bH,583745028,4587987506,dL,554704360,1138449388,ch,d9,126227788,fq,bw,2],p [V,h,cm,d,b,q,fF,b6,bh,f6,dU,c,w,e,B] [6195907168,668835250,8157784015,9074832880,1380997640,6575298356,828223630,1214566667,ee,315569470,244795903,1471408975,8718046580,55234075,5],p [V,h,d,b,q,fF,bj,dV,b6,bh,f6,c,w,e,B] [5088853752,267534100,366819546,bH,4587987506,331289452,dL,554704360,1138449388,ch,126227788,d9,fq,bw,2],p [V,h,ba,N,b,i,r,bj,cH,eb,bh,c,gr,gs,B] [412238848008,206119484004,13787986817,381984261027,5523990560,347112074707,2681755580,65156125898,220936300,352210277860,fi,5885635900,13472417347,191454939837,20],p [V,h,ba,hL,N,b,r,bj,b6,bh,dU,c,w,e,B] [18627968208,706531560,157784735,15717191471,3688367995,2761995280,1340877790,5633228255,4303741272,87655735,13069897459,2942817950,13747725165,110468150,10],p [V,h,ba,N,b,i,r,bj,dV,eA,b6,c,gr,e,B] [327813638622,11820413025,9809892695,347365798626,50268314096,30028903114,21213307024,98370908773,47973058745,6381337508,76043476143,53559286690,5342876141,2010520330,182],p [V,h,ba,N,b,i,r,bj,cH,eb,bh,c,gu,gs,B] [412238848008,206119484004,13787986817,381984261027,5523990560,347112074707,2681755580,65156125898,220936300,352210277860,fi,5885635900,13472417347,191454939837,20],p [h,ba,hM,N,b,r,cO,bj,gv,bh,c,gu,w,gf,B] [-31300831856,1228586533,33055352799,10820184343,3314394336,1609053348,62601735712,10916853310,132561780,105186882,3531381540,1039244851,10103127449,70442055572,12]]
@[reducible] def c13:List FQ.C:=[p [V,h,cm,hN,fE,N,b,r,gv,b6,bh,dU,c,w,B] [32460866714,613590145,14005850082,220898629,25197103717,7231881820,3866793392,1877228906,154655410,7808442606,122718029,19575200837,4119945130,17178648604,14],p [V,h,ba,N,b,r,q,bj,dV,eA,b6,c,w,e,B] [14841240456,355908620,245440470,6756318720,2761995280,1165566320,10685752282,4230736495,2577169424,350622940,3532370804,2942817950,10679774440,110468150,10],p [cm,fH,d,b,r,q,cO,cH,eb,eA,c,w,gf,B] [da,bk,1851418987,bG,116556632,1544399053,6000,bQ,fA,cu,ct,ej,857452777,1],p [V,h,cm,fH,fE,N,b,r,b6,bh,dU,c,w,e,B] [32858552054,768245555,14005850082,220898629,25462227277,7342349970,3866793392,1877228906,7830536236,122718029,19508919947,4119945130,17068180454,154655410,14],p [V,h,fH,d,b,r,q,bj,dV,eA,b6,c,w,e,B] [2438096676,bw,ch,710436204,bH,233113264,3213520874,da,505616266,bN,598480354,d9,fq,bw,2],p [V,h,N,dW,j,d,f,b,r,bj,dx,c,bm,e,B] [51150525080,25575352540,1098177368,21565981132,3640092,28375471840,1051868820,8285985840,1392961320,17110137945,368160705,8828453850,12802525528,327764358,30],p [V,h,b5,j,d,f,b,r,bU,bj,eB,c,w,dy,B] [30690315048,40384243980,12519516228,198842670,6846636508,631121292,4971591504,835776792,5760718136,10266082767,220896423,5297072310,41563614284,5034659526,18],p [V,h,d,f,b,r,bU,gw,bj,dz,gx,c,w,e,B] [30690315048,15345211524,19366152736,631121292,4971591504,835776792,18280234364,7683699372,10266082767,20621103996,220896423,5297072310,29044098056,198842670,18],p [V,h,d,f,b,r,bU,bj,b6,bu,hO,c,w,e,B] [9965047104,-670040520,1391488636,210373764,1657197168,278592264,2280847088,3422027589,2826291036,73632141,397586868,1765690770,14215145804,66280890,6],p [V,h,cW,f,b,r,bU,bj,gA,b6,bu,b1,w,hZ,B] [3295170012,-245440470,1686815666,bN,bH,cb,245132610,1140675863,bw,946515738,bk,d9,4223232182,172297490,2],p [V,h,fO,d,f,b,r,bU,b6,bu,i9,c,w,e,B] [22449014808,-3350202600,34220275890,27489608714,1051868820,8285985840,1392961320,4560180262,7287400002,368160705,8831989518,8828453850,64231673842,331404450,30],p [V,h,fO,f,b,r,b6,bu,gC,c,ip,w,x,e,B] [131974244436,-48483160850,304969792680,5609967040,44191924480,7429127040,57235381534,5025065125,151196350506,47085087200,6123082730,379478793060,116852680438,1767490400,160],p [h,fO,iq,ir,d,f,b,r,cO,b6,gC,c,w,e,B] [-858155673,da,869202488,bk,135810537,cu,bG,cR,343830586,343121690,1441715330,ct,ej,bQ,1],p [V,h,cW,gE,d,f,b,r,b6,bu,iw,c,w,e,B] [17002204692,933874946,12329919580,20532165534,13965545420,631121292,4971591504,835776792,3783640700,220896423,2943996506,5297072310,35802896148,3142839176,18],p [h,gE,d,f,b,r,cO,iy,bu,iz,dF,c,w,iA,B] [-2107036226,2281351726,3653749880,bN,bH,cb,4214084452,1883689386,bk,529182020,1861595756,d9,3978099572,4312822720,2],p [V,h,dY,f,b,r,b6,bu,gH,c,iX,w,x,e,B] [297666169692,68191159846,413910660234,4137350692,32591544304,5478981192,40321139500,8430871483,151196350506,34725251810,13965545420,374363328948,167446890220,152499874676,118],p [V,h,cW,dY,d,f,b,r,b6,bu,c,w,iY,e,B] [7483004936,-1116734200,7504176768,11406758630,6123082730,350622940,2761995280,464320440,2429133334,ee,2942817950,19890497860,2943996506,110468150,10],p [V,h,cW,iZ,dY,d,f,b,r,bu,gH,c,w,e,B] [4411560988,2205786494,529182020,3783640700,2281351726,3653749880,bN,bH,cb,bk,2429133334,d9,3978099572,2451226964,2],p [V,h,ba,d,f,b,r,bU,bj,fS,c,w,e,j3,B] [7207093056,3603552528,ch,7803595944,bN,bH,cb,2811244442,846147299,6873701332,d9,6298463074,bw,3532370804,2],p [V,h,ba,cW,dY,f,b,r,fS,b6,c,j4,w,e,B] [140976394482,6903023675,5025065125,210890244244,150665657910,5960589980,46953919760,7893447480,13849264053,31792841783,50027905150,852577135,296413583720,1877958550,170],p [V,cW,dY,j5,j6,d,f,b,r,fS,b6,c,w,e,B] [3429781108,6007089711,3248974615,ee,55234075,4969831050,fi,1380997640,232160220,514824407,857452777,1471408975,8718046580,55234075,5],p [V,h,b5,N,d,f,b,r,q,bj,b6,eO,c,e,B] [14157152536,9123167700,2773521800,10461655896,1400879076,210373764,1657197168,278592264,6237739052,4894670409,1751235084,147264282,1765690770,66280890,6],p [cX,j7,h,b5,o,j,d,t,f,g,i,r,q,bm,B] [-552399056,-184166352,552367056,184122352,da,bw,1276906164,61231333,bN,ch,1162935360,cb,1695066252,512743575,2],p [j8,h,b5,o,j,d,t,f,g,i,r,q,df,bm,B] [-100000,1657101168,552367056,1949384769,66280890,3830718492,183693999,210373764,147264282,3488806080,278592264,5085198756,bH,1538230725,6]]
@[reducible] def c14:List FQ.C:=[p [h,b5,o,j,d,t,f,g,i,r,q,j9,e9,bm,B] [552367056,184122352,da,bw,1276906164,61231333,bN,ch,1162935360,cb,1695066252,184166352,368232704,512743575,2],p [o,N,j,t,f,b,g,M,q,bJ,l3,w,bq,U] [720463233,22527303,bA,458735431,eg,bp,ca,608790498,1700086569,12000,bx,3774908937,1267432923,2],p [cl,o,N,j,d,t,f,b,g,l4,bJ,hb,b8,U] [384911804,1142940874,1722613872,bA,1722616270,881213072,eg,bp,ca,1053797840,12000,422477641,d8,2],p [ba,l8,N,b7,j,d,f,b,r,bJ,hb,eL,c,x,U] [cs,2045517843,3312052375,cs,dQ,4040242443,dS,dP,60246932,6000,552158461,154940361,130863901,2578093589,1],p [ba,N,b7,j,d,b,r,bJ,l9,la,eL,c,x,bq,U] [230445705,39845289327,230445705,402607308,21151745653,3816868356,18337395,72000,5915634398,33553609,3469857564,1570366812,32749017954,25351500732,12],p [o,N,j,d,t,f,b,g,bJ,dD,l,lb,bq,U] [5045818334,13213172524,335506090,10326180176,3737179324,558423675,3180723630,275922110,60000,4600103164,112648505,2887004338,4893662446,10],p [lc,o,N,b7,j,d,f,b,g,bJ,c,x,bq,e,U] [fj,133714551,9461545853,bx,78122126,11096632895,201321654,954217089,dc,18000,258877152,6877625045,2848129683,bx,3],p [br,h,b5,ba,he,b0,b,r,bO,bh,ga,c,w,e,U] [12429182140,17104826754,5445108842,64892439,10179932090,4013980785,bR,871430064,4434175995,100660827,11181147032,cU,16023886731,bs,6],p [br,h,he,dW,j,f,b,bO,l,dz,dx,ga,c,w,U] [4808421172,2404216586,4093963152,1124182298,bA,bK,bp,fb,bx,1004112178,cs,2606655930,cB,5675176994,2],p [br,h,b5,j,f,b,bU,bO,l,eB,ga,c,w,x,U] [9064986124,fc,5360277392,bs,bS,bR,3372546894,dR,bT,dc,3578494422,cU,25065947070,6479081416,6],p [h,o,b0,N,j,t,b,g,i,r,cf,bJ,l,ll,U] [-949376561,1943324639,3254254471,861306936,dQ,1812460738,dP,cs,8549215377,bK,fD,1898759122,dS,eo,1],p [h,lm,cY,j,t,f,b,g,cf,bJ,dG,l,ln,w,U] [-3347883348,5062291062,1714412510,134202436,2905369416,223369470,1272289452,110368844,1633470838,6695790696,2804631575,d8,5159640254,6500928304,4],p [o,N,j,t,b,g,i,r,q,bJ,hg,hh,hi,U] [993948078,1267431724,dQ,863084177,dP,cs,1903579450,bK,543251773,6000,fD,dS,1267432923,1],p [br,h,hj,j,d,b,g,r,q,dG,hh,c,w,e,U] [178262068,89143034,6768502210,d8,6334194436,1272289452,110368844,446738940,3445227744,1943324639,268428872,523455604,13358578344,89143034,4],p [h,o,N,t,b,g,q,bJ,bW,di,dG,w,cz,e,U] [-632278704,1353700442,632276306,1091972640,bp,ca,1090337566,1264569408,eg,699379922,633237209,632211098,d8,bA,2],p [o,N,j,t,b,g,i,r,q,bJ,hg,l,hi,U] [993948078,1267431724,dQ,863084177,dP,cs,1903579450,bK,543251773,6000,fD,dS,1267432923,1],p [br,h,hj,j,d,f,b,g,q,dG,l,c,w,dy,U] [178262068,89143034,6768502210,134202436,6334194436,223369470,1272289452,110368844,3445227744,1943324639,d8,523455604,13358578344,89143034,4],p [lu,o,d,t,f,b,g,q,bJ,eZ,dG,l,w,U] [1053797840,1142940874,2398,881213072,bK,bp,ca,1722613872,12000,bA,422477641,bx,2107525676,2],p [h,ba,o,b0,t,f,b,i,bJ,dG,l,h5,x,e,U] [-3650536080,ca,3838131162,2250642108,3576403360,bK,bp,7151055864,7301084160,2896930241,bx,3772821720,5767845146,bA,2],p [br,h,b5,ba,N,b,r,q,bO,b6,bh,c,w,e,U] [13096658768,12098752044,3776417272,64892439,4013980785,bR,871430064,7500904561,4434175995,1001214942,100660827,cU,16023886731,bs,6],p [br,h,dW,d,f,b,q,bO,f4,l,dx,c,w,e,U] [4875522390,2437767195,2094743867,2008224356,bK,bp,1215829054,fb,1587959049,bx,cs,cB,6679289172,bA,2],p [br,h,d,f,b,bU,bO,f4,l,dz,gx,c,w,e,U] [14626567170,7313301585,8456331176,bS,bR,7500060655,dR,4763877147,bT,6284231601,dc,cU,21253696570,bs,6],p [br,h,d,f,b,bU,bO,f4,l,bu,dg,b1,w,e,U] [30506095692,fc,30414219278,bS,bR,10146648742,dR,28583169930,bT,dc,15879528522,cU,31840048918,16080832176,6],p [br,h,lz,f,b,cH,l,b6,bu,lA,dF,bP,b1,w,U] [5211767684,-7508912018,17812304342,781793145,4453013082,6047165774,157707907,5057418930,193145477,14447315884,5577457248,1671610464,1832094614,50617933744,14]]
@[reducible] def c15:List FQ.C:=[p [br,h,lD,d,f,b,bU,bO,l,bu,lE,b1,w,e,U] [30506095692,fc,28583169930,11358772658,bS,bR,618925432,dR,bT,dc,15879528522,cU,22312325608,16080832176,6],p [br,h,ho,d,f,b,bU,l,b6,bu,lN,b1,w,e,U] [57252773340,1995587682,68704602462,53405525444,3015487845,17175907602,14447315884,608301927,13315480494,744989697,7633751766,7066650654,209687917468,9445484652,54],p [h,d,f,b,bJ,bO,gA,l,bu,hp,dF,b1,w,lO,U] [-5062293460,3373640598,bK,bp,10124598920,fb,4853472568,bx,cs,618925432,4786371350,cB,7231133392,10146648742,2],p [br,h,lR,ho,f,b,l,b6,bu,hp,bP,b1,w,e,U] [5211767684,-7508912018,6047165774,17812304342,781793145,4453013082,157707907,5057418930,193145477,14447315884,1671610464,1832094614,50617933744,469708526,14],p [br,h,d,f,b,bU,bO,hq,l,bu,lS,b1,w,e,U] [30506095692,fc,30414219278,bS,bR,10146648742,dR,28583169930,bT,dc,15879528522,cU,31840048918,16080832176,6],p [br,h,cW,f,b,bO,hr,l,b6,bu,bP,b1,w,e,U] [11450649072,-626473004,8208591836,bS,bR,dR,10328,bT,3175907770,dc,5758617056,cU,21693400176,201293326,6],p [br,cW,lT,d,f,b,bO,hq,hr,l,b6,b1,w,U] [13715230488,18453822056,275922110,11990,558423675,3180723630,3602316165,2983107452,335506090,112648505,3428822622,1308639010,33396445860,10],p [br,h,b5,N,f,b,q,bO,l,b6,eO,c,w,e,U] [15865402832,12617891556,3862940524,13165920774,bS,bR,5527700914,5472455019,bT,1520354454,cp,cU,6871946742,bs,6],p [cX,hs,h,b5,o,j,d,t,f,g,q,l,w,bm,U] [-1908434178,-636244730,1908338172,cS,dM,bs,7194,dI,bS,cp,5803954340,bT,3816466332,fj,6],p [ht,h,b5,o,j,d,t,f,g,q,df,l,w,bm,U] [-100004,1908338172,cS,dM,bs,7194,dI,bS,cp,5803954340,bp,bT,3816466332,fj,6],p [h,b5,o,j,d,t,f,g,q,l,hu,hv,w,bm,U] [1908338172,cS,dM,bs,7194,dI,bS,cp,5803954340,bT,636244730,1272189448,3816466332,fj,6],p [cl,h,cN,o,N,j,d,t,f,b,g,bJ,b8,lU,U] [2074822368,-1898753122,-1898753122,720463233,1722613872,bA,2990049193,458735431,eg,bp,ca,3797518244,d8,eo,2],p [br,cl,h,cN,N,j,d,f,b,bO,f4,dx,c,b8,U] [9065010124,-2915515350,4532511062,4256588952,9594804522,bA,11603028878,eg,bp,fb,7872190650,cs,cB,d8,2],p [cX,hs,cl,h,cN,o,N,j,d,t,f,g,b8,bm,U] [-1908434178,-636244730,gi,cS,cS,dM,5167841616,bs,5803961534,dI,fs,cp,eh,eo,6],p [ht,cl,h,cN,o,N,j,d,t,f,g,df,b8,bm,U] [-100004,gi,cS,cS,dM,5167841616,bs,5803961534,dI,fs,cp,bp,eh,eo,6],p [cl,h,cN,o,N,j,d,t,f,g,hu,hv,b8,bm,U] [gi,cS,cS,dM,5167841616,bs,5803961534,dI,fs,cp,636244730,1272189448,eh,eo,6]]
@[reducible] def c16:List FQ.C:=[p [bg,b4,o,j,d,f,b,g,J,y,ce,M,l,eP,cy,A] [3705076498,20181208482,39000,7919334042,74630852658,9789328374,eu,cq,ei,er,en,12506717701,6049375710,7561514557,11496127674,6],p [bg,b4,o,j,d,f,b,g,y,M,be,fU,l,eP,cy,A] [3705076498,20181208482,39000,7919334042,74630852658,9789328374,eu,cq,er,12506717701,ei,en,6049375710,7561514557,11496127674,6],p [W,b4,dh,b7,I,D,j,d,b,g,J,i,cf,b2,c,bq,A] [-92607269875,114143641240,fv,11228015848,49522535556,fp,fu,gm,35200251036,9165129392,fC,96384931656,15169824292,fg,234000,539466772176,36],p [W,ba,b4,D,f,b,g,J,M,b2,l,c,cj,cy,bf,e,A] [-97317375938,6879178975,70634502687,12504341724,34262922309,20533479771,1546894520,49618787358,65864233823,10068104739,21172541985,136500,241342362897,33356994884,206745514775,27717669147,21],p [W,b0,I,D,e0,b,J,i,M,q,bW,b2,c,b8,bf,e,A] [dj,dr,fz,bz,cE,bt,bB,gk,2874784656,97401063024,bX,bv,bZ,cQ,dq,bo,4],p [W,b4,b0,gI,D,e0,f,b,J,r,q,b2,c,cj,bf,e,A] [-16023561881,1437392328,1372678940,17231559292,ed,bM,fv,ek,et,2619287820,10940360026,ew,13000,39197563814,40570201750,em,2],p [W,b0,I,D,e0,j,f,b,J,i,M,q,b2,c,b8,dy,A] [dj,82008,fz,bz,cE,bo,bX,bt,bB,113832291488,8365336400,97401063024,bv,bZ,cQ,cF,4],p [W,b9,I,D,fV,f,b,J,i,M,q,b2,c,b8,bf,e,A] [dj,dr,fz,bz,cE,bX,bt,bB,gk,2874784656,100146420904,bv,bZ,cQ,dq,bo,4],p [W,b0,I,D,fW,f,b,J,i,M,q,b2,c,b8,bf,e,A] [dj,dr,ft,bz,cE,bX,bt,bB,68428575960,18924448456,49252071624,bv,bZ,cQ,dq,bo,4],p [W,b9,I,D,fX,e0,j,f,b,J,i,q,b2,c,b8,e,A] [d0,ff,gn,bd,418266820,1989182750,fB,bL,bi,bb,366592883664,308934107896,bc,bl,d1,fy,12],p [W,b9,I,D,fY,f,b,J,i,M,q,b2,c,b8,bf,e,A] [d0,dT,dK,bd,bM,bL,bi,bb,205285727880,56773345368,164017120412,bc,bl,d1,fm,bn,12],p [W,b0,I,D,fZ,j,f,b,J,i,M,q,b2,c,b8,e,A] [gj,32099819648,gp,14290676256,bM,15627672368,63354816336,23466834024,56707185552,490397783328,82291346000,343661421144,11506405416,156000,209844673536,fe,24],p [W,b4,dh,I,D,e0,b,g,J,i,q,fF,b2,bI,c,e,A] [-3525879367465,5500895225384,163666608868,18916442198108,664516445904,65505400134,0xfe110d5ee4,153108210884,2636884128168,40017128273000,22618955949516,2880679220024,535047851844,1636275174812,7254000,1472996131812,1116],p [W,b4,b0,I,D,g0,b,J,i,M,q,bW,b2,c,bf,e,A] [dj,fh,dr,ft,bz,cE,bt,bB,103402688216,1437392328,66739127752,bX,bv,bZ,dq,bo,4],p [W,b4,b9,D,g0,b,J,M,r,q,b2,l,c,cj,bf,e,A] [-12011145931,6040756024,1372678940,ed,bM,ek,et,3421468204,5153591976,8891570762,ew,fv,13000,23147900014,24520537950,em,2],p [W,b4,D,g0,eQ,j,f,b,J,M,q,b2,l,c,bq,dy,A] [-62241709275,67270954940,cn,4012405699,10251,cr,32631354580,bY,cv,54804661120,82052312920,cx,20164325700,130000,231478590100,40124364520,20],p [W,b4,b0,I,D,fV,eQ,b,J,q,b2,l,c,bq,bf,e,A] [-62241709275,34639600360,3593950860,65892119380,cn,3505774023,506641927,bY,cv,185428558180,cx,cD,130000,285552164600,23859217900,cr,20],p [W,b4,b9,I,D,fW,b,J,i,M,q,b2,l,c,bf,e,A] [dj,cw,dr,ft,bz,cE,bt,bB,82284416104,11996528384,58925349576,bv,bX,bZ,dq,bo,4],p [W,b4,I,D,fX,eQ,j,b,J,i,M,q,b2,l,c,e,A] [-124483418550,cT,462957180200,23817793760,4012405699,4012426201,52794945220,39111390040,94511975920,795388942080,94623917420,642047210860,19177342360,105591360560,260000,615060,40],p [W,b4,b9,I,D,fY,b,J,i,M,q,b2,l,c,bf,e,A] [d0,dn,dT,dK,bd,bM,bi,bb,246853248312,35989585152,184800880628,bc,bL,bl,fm,bn,12],p [W,b4,b9,I,D,eQ,fZ,b,J,i,M,q,b2,l,c,e,A] [-497933674200,277116802880,31675953360,1883504674160,95271175040,3906918092,2349367459,156445560160,378047903680,3276583628400,557999497200,2404522992600,76709369440,422365442240,1040000,211182241120,160],p [W,b4,dh,D,dE,j,b,g,J,i,q,cf,b2,bI,c,bq,A] [-1792674921655,2226756305204,89752656476,364412244528,21835133378,807772072284,598404267612,112136932908,1446033231576,336530168080,536187968572,87254746538,293413338108,0xecafd952de,3978000,9289801159760,612],p [W,b4,b0,D,dE,f,b,J,M,q,b2,l,c,cj,bf,e,A] [-16023561881,6040756024,1372678940,ed,bM,2576795988,ek,et,3421468204,15543723722,ew,2702772040,13000,39197563814,24520537950,em,2],p [W,b9,I,D,dE,j,b,J,i,q,b2,l,gJ,c,bC,e,A] [d0,ff,gn,bd,418266820,fB,bi,bb,366592883664,219420884146,bc,dt,1989182750,bl,dn,fy,12]]
@[reducible] def c17:List FQ.C:=[p [W,I,D,dE,j,b,J,i,M,q,b2,l,gK,c,bC,e,A] [-124483418550,462957180200,23817793760,4012405699,52794945220,39111390040,94511975920,656830540640,163903118140,472457355115,19177342360,dm,4012426201,260000,cT,615060,40],p [W,b9,g1,I,D,j,b,J,i,q,b2,l,gL,c,bC,e,A] [d0,ff,39783655000,155618072884,bd,fB,bi,bb,247241918664,121031567246,bc,dt,cq,bl,dn,fy,12],p [W,b9,I,D,dE,b,J,i,M,q,b2,l,eR,c,bC,e,A] [-684658802025,4224424760,2550488915860,130997865680,29459549586,215112645220,519815867560,3625241247800,0xf2572d30f8,2939573623520,105475382980,961788087040,14677025864,1430000,381035603960,290375581540,220],p [W,b0,I,D,dE,b,J,i,M,q,b2,l,eS,c,bC,e,A] [-311208546375,68633947000,1226026897500,59544484400,12723566818,97778475100,236279939800,1847978192600,473111211400,1370942200460,47943355900,437176403200,7338512932,650000,173198001800,131988900700,100],p [W,b4,b0,D,e1,b,J,i,q,bW,b2,c,cy,bq,bf,e,A] [d0,dt,dT,bd,bM,bi,bb,32433264480,73666992056,bL,bc,bl,4312176984,dK,fm,bn,12],p [W,b4,b0,D,e1,f,b,J,M,q,b2,l,c,cj,bf,e,A] [-72066875586,36244536144,dT,bd,bM,15460775928,bi,bb,20528809224,53138182832,bc,16216632240,bl,dK,139098395800,bn,12],p [W,b4,b0,D,e1,j,f,b,J,q,b2,l,c,cy,bq,dy,A] [d0,36350034002,8025077924,bd,bM,bn,15566273786,bi,bb,74088983488,bc,16111134382,bl,20845302798,dK,fe,12],p [W,b4,I,D,fV,e1,b,g,J,q,b2,l,c,bq,bf,e,A] [-1629050690175,935269209720,1742287699830,321540215760,86124112617,2843928668,528003765540,10295092050,1275911674920,4701588019960,258894121860,1425483367560,3510000,7849658888130,262258209110,712740063780,540],p [W,b4,b0,I,D,fW,b,J,i,M,q,b2,l,c,bf,e,A] [dj,cw,dr,ft,bz,cE,bt,bB,82284416104,11996528384,56179991696,bv,bX,bZ,dq,bo,4],p [W,b4,b9,I,D,fX,e1,j,f,b,J,q,b2,l,c,bq,A] [-136931760405,92018700400,88274052988,11840373974,26199573136,co,1203724785,58075116308,15811579608,43022529044,103963173512,280825938218,21095076596,100338917008,286000,561612081534,44],p [W,b4,b0,D,fY,f,b,J,M,q,b2,l,c,bq,bf,e,A] [d0,36244536144,dT,bd,bM,15460775928,bi,bb,20528809224,53138182832,bc,16216632240,bl,dK,fm,bn,12],p [W,b4,b0,D,fZ,j,f,b,J,M,q,b2,l,c,bq,e,A] [gj,64675236104,32099819648,14290676256,bM,15627672368,23107715672,23466834024,56707185552,17616109896,98462529480,11506405416,40247100664,156000,gp,fe,24],p [W,b4,b9,D,ja,j,f,b,J,M,q,b2,l,c,bq,e,A] [gj,64675236104,32099819648,14290676256,bM,15627672368,23107715672,23466834024,56707185552,17616109896,130562349128,11506405416,40247100664,156000,gp,fe,24],p [W,b4,D,j,d,f,b,g,M,be,fU,l,c,cy,bq,A] [gh,13454190988,bz,bo,49753875772,6526270916,bt,co,3296776096,bB,bv,4032865140,bZ,7664033116,dO,4],p [e2,b4,dh,I,D,j,b,g,J,i,q,cf,cI,cJ,bI,c,A] [gm,5632383595516,227021425204,25650419612424,921748618512,2043188182836,1513610794548,394100563856,3657613468104,52152062591168,24376168405980,641992814654,742163149332,4244134205161,624125111634,10062000,1548],p [e2,b9,o,b0,D,b,g,J,i,cI,cJ,l,bC,cj,bf,e,A] [4371767282,907788744,6500,168948072650,595444844,977784751,bM,2362799398,163128791900,479433559,24855089288,4371764032,1731980018,60022721941,54331065652,1319889007,1],p [b0,I,D,b,J,i,M,q,cI,cJ,l,gJ,c,bC,bf,e,A] [dr,fz,bz,bt,bB,gk,2874784656,61289319474,bv,12448341855,fh,cE,bZ,cw,dq,bo,4],p [e2,I,D,b,J,i,M,q,cI,cJ,l,gK,c,bC,bf,e,A] [2217384320,125983918836,16672455632,27377973028,66158383144,63609163840,240384017152,8460646078,13424139652,91573161625,122409392896,5617382330,182000,48495440504,129347193384,36956892196,28],p [b9,g1,I,D,j,b,J,i,q,cI,cJ,l,gL,c,bC,e,A] [ff,39783655000,155618072884,bd,fB,bi,bb,247241918664,121031567246,bc,37345025565,dt,cq,bl,dn,fy,12],p [e2,b0,D,b,J,i,M,cI,cJ,l,eR,c,bC,cy,bf,e,A] [4475713793,172141557246,bd,bi,bb,91416411318,980207113,bc,46296453151,dt,cq,bl,dn,46841710669,172281583723,bn,12],p [e2,b4,b0,D,f,b,J,M,cI,cJ,l,eS,c,cy,bf,e,A] [463297843,26515281441,27694583046,bd,5731521225,bi,bb,4992623063,bc,38271621251,25945886943,cq,bl,24338845178,152219503973,bn,12],p [ba,b4,dh,I,D,j,b,g,J,i,q,cf,cI,cJ,bI,c,A] [gm,5632383595516,227021425204,25650419612424,921748618512,2043188182836,1513610794548,263089763588,3657613468104,52152062591168,24376168405980,641992814654,742163149332,4244134205161,624125111634,10062000,1548],p [b4,b9,b7,I,D,j,b,J,i,q,cI,cJ,l,jb,bI,c,A] [7847013264,96298228824,8624497968,156136396020,bd,bn,bi,bb,352164399432,204951797696,bc,29320193665,bL,co,15449997732,bl,12],p [gM,o,D,g2,j,d,b,g,J,r,jc,de,l,e3,x,A] [2310443538,6500,595444844,6103756550,1319889007,6334718893,977784751,bM,2362799398,734019774,479433559,3363534747,2639784014,4197979810,5279556026,1]]
@[reducible] def c18:List FQ.C:=[p [gM,o,D,g2,j,d,b,g,r,be,fU,de,l,e3,x,A] [2310443538,6500,595444844,6103756550,1319889007,6334718893,977784751,bM,734019774,2362799398,479433559,3363534747,2639784014,4197979810,5279556026,1],p [jh,o,D,j,d,b,g,J,r,q,ji,de,l,jj,e3,A] [ew,13000,ed,em,24876950886,ek,cE,et,1468039548,1648401048,12207513100,6727069494,fv,610141683,8395959620,2]]
@[reducible] def c19:List FQ.C:=[p [gN,o,gI,b3,j,d,t,f,g,y,be,l,g3,ck,e3,x,z] [ew,2440579732,3691872060,ed,em,10228871054,2440566732,2282640453,cE,et,20734979706,2996927575,14648079832,ek,7801328918,10559102052,2],p [gN,g4,o,b7,b3,j,d,t,f,g,y,i,r,be,jk,ck,x,z] [cx,dk,cV,dk,cn,cr,d3,dw,cD,cF,cv,308578317572,135602849204,gl,10747415373,bY,dl,20],p [o,b3,j,d,t,f,g,y,i,be,bD,eT,g3,ck,b8,x,z] [dO,bd,bn,45770568488,30246058228,bL,cC,bb,fr,155615193908,bc,1852538249,dk,bi,d1,ev,12],p [g4,o,b7,b3,j,d,t,f,g,y,i,r,be,bD,eT,ck,x,z] [dk,cV,dk,cn,cr,d3,dw,cD,cF,cv,308578317572,135602849204,gl,cx,d5,bY,dl,20],p [o,b3,d,t,g,y,i,be,bW,di,bD,eT,g3,ck,cz,x,e,z] [dO,bd,45770568488,30246058228,cC,bb,fr,155615193908,bL,bn,bc,1852538249,dk,bi,d1,ev,bn,12],p [g4,o,b3,d,t,g,y,i,be,bW,di,bD,eT,ck,cz,x,e,z] [dk,cV,cn,d3,dw,cF,cv,fl,gl,cD,ef,cx,d5,bY,dm,dl,cr,20],p [gO,gP,o,b7,j,d,t,g,y,ce,i,bD,l,ck,gQ,jl,e,z] [-955100559,46508779464,7785025764,dJ,1982827940,149261705316,24630780612,cC,bb,bd,31654128664,bc,bL,bi,51367079748,16845832848,dJ,12],p [gP,b0,b7,b3,j,d,g,y,bD,l,jm,ck,c,gQ,x,jn,e,z] [21877920852,66869305784,dJ,bd,1982827940,306869341784,cC,bb,bc,bL,13270529865,bi,bl,51367079748,41476691460,90738408684,dJ,12],p [bE,cK,o,gW,j,d,b,g,y,jo,l,cL,jp,g5,eP,cy,z] [78875620950,-6086230317,97500,51959400540,19798335105,134617731105,14666771265,6018623925,35441990970,35104099643,39596760210,7674460781,8931672660,7191503385,15066556002,27233864850,15],p [gO,h,o,b7,js,cY,j,t,b,g,y,ce,i,be,bD,l,x,z] [124339744789,-473590955944,57866832752,96990881008,fk,376600074936,110870676588,811066436624,82133919084,33704293980,198475149432,50017366896,1269782490264,505478434568,40272418956,221741857176,66882211248,84],p [g6,h,b7,cY,b3,j,t,f,b,g,y,i,be,g7,ju,b8,x,z] [5576494795,-29753892272,9753882772,20000009500,bz,bo,39999993000,bX,bt,co,bB,62845538796,38474285624,bv,15092774844,5712463940,1118194604,4],p [g6,bE,h,jv,o,b3,d,t,f,b,g,y,i,g7,b8,x,e,z] [-262413255,31592610976,bo,43296305656,8322193400,bz,55033457800,8322167400,bX,bt,co,bB,6380391624,bv,cQ,fo,bo,4],p [g6,h,o,b3,d,t,b,g,y,i,be,bW,di,g7,cz,x,e,z] [d5,dH,cV,cn,d3,dw,bY,cF,cv,fl,ec,cD,ef,cx,dm,dl,cr,20],p [h1,h,b7,cY,j,d,t,f,b,g,y,ce,i,be,cg,b8,x,z] [d5,dH,18583864172,cV,cr,60371099376,169814415312,cD,bY,cF,cv,cn,223671044916,ec,cx,119118968764,20683747864,20],p [h1,h,o,d,t,b,g,y,ce,i,be,bW,di,cg,cz,x,e,z] [d5,dH,cV,d3,dw,bY,cF,cv,cn,fl,ec,cD,ef,cx,dm,dl,cr,20],p [cZ,bE,gD,jy,b0,b3,j,f,b,g,y,cM,c,b8,x,jz,z] [gh,21033498920,106908393976,54661136428,26908381976,bz,bo,bX,bt,co,bB,bv,bZ,cQ,fo,dO,4],p [cZ,bE,h,h3,o,b3,d,t,b,g,y,i,bW,cM,h4,b8,e,z] [-262413255,31592610976,bo,22178101552,8322193400,bz,55033457800,8322167400,bt,co,bB,6380391624,bX,bv,fo,cQ,bo,4],p [cZ,bE,h,h3,b3,j,d,f,b,g,y,cM,h4,c,w,b8,dy,z] [gh,81525771376,dO,63789068552,bz,bo,80000012000,bX,bt,co,bB,bv,fo,bZ,26908381976,cQ,dO,4],p [cZ,cl,h,cN,o,b3,j,d,t,f,b,g,y,be,cM,b8,x,z] [d5,-205087180744,dH,dH,cV,cn,cr,d3,dw,cD,bY,cF,cv,ec,cx,dm,dl,20],p [cZ,h,o,b3,t,f,b,g,y,i,be,gw,cM,eZ,jF,b8,x,z] [26729489135,-149261705316,80000038000,bd,79999960000,bL,bi,cC,bb,239275006072,235422913872,149261705316,bc,bn,d3,d1,ev,12],p [cZ,bE,h,jG,o,b3,d,t,f,b,g,y,cM,eZ,dz,b8,x,z] [-10332235913,185686292568,fr,185905027708,23570627724,cn,248769508860,23570497724,cD,bY,cF,cv,cx,cr,fr,dm,25072222552,20],p [cZ,h,o,b3,d,t,f,b,g,y,i,be,cM,h5,b8,x,e,z] [43033892401,-124609360940,94914804712,bz,55033457800,94914778712,bX,bt,co,bB,222861919904,228185222960,bv,ef,cQ,280896038040,bo,4],p [cZ,h,o,b3,d,t,b,g,y,i,be,bW,di,cM,cz,x,e,z] [d5,dH,cV,cn,d3,dw,bY,cF,cv,fl,ec,cD,ef,cx,dm,dl,cr,20],p [jH,bE,h,b5,b7,j,d,b,g,y,ce,r,cM,l,c,x,bm,z] [-92893709055,523339381712,546963569532,253072808668,212254856472,110870676588,832576534740,82133919084,33704293980,198475149432,50017366896,345791926392,40272418956,221741857176,546000,190409477516,88205291256,84]]
@[reducible] def c20:List FQ.C:=[p [bE,h,b5,ba,dh,N,b7,b3,j,b,g,y,bD,e5,c,w,e,z] [89497850440848,0x5e8eb8b3d4bc,37417762443900,565320115362,871128724620,0x9fc0f4c9db2,0xd1ab8f196d8,3536942373360,6638891460298,5808041420940,946926234318,0xcc3c8e235b8,2847835340460,0xeecf2463ce3,38610000,0xd40e29ccdae,1201249241282,5940],p [bE,h,b0,b3,dW,j,b,y,i,bD,l,e5,dz,dx,c,bC,bm,z] [609480237648,210089373684,15112267684,fp,28555978744,fu,35200251036,fC,734862394476,fg,157383505152,112035076695,109309907840,7222348710,234000,62351280648,213153914184,36],p [bE,h,b5,b3,j,b,y,bU,bD,l,e5,eB,c,bC,w,x,e,z] [203160079216,gn,82577795828,bd,4312176984,bi,bb,6274125312,bc,dt,37345025565,cq,bl,dn,135148262640,95897175220,11526491100,12],p [bE,h,b5,N,b3,b,y,i,q,bD,l,e5,h6,eO,c,bC,e,z] [110519129872,145468567484,50362876004,104792909992,bz,bt,bB,77884528016,7574865564,bv,fh,20473173755,18924448456,co,bZ,cw,bo,4],p [bE,cl,h,cN,ba,b0,b3,j,f,b,y,bD,e5,c,b8,x,bm,z] [126121692976,-413569692692,31510598108,26695698968,cC,26268437596,bd,bn,bL,bi,bb,bc,22900328145,bl,d1,58539713172,117006600256,12],p [bE,h,b5,ba,dh,b0,N,b7,b3,j,b,y,i,bD,f0,c,e,z] [1810879944368,2096912581308,737712422272,27495388176,fd,631284156212,274209820060,261971330024,64308043152,103490276836,105600753108,255182334984,440938992944,51778824372,332812585977,702000,39057735920,108],p [bE,h,b0,b3,dW,j,b,y,i,bD,l,f0,dz,dx,c,bC,bm,z] [609480237648,210089373684,15112267684,fp,28555978744,fu,35200251036,fC,734862394476,fg,157383505152,112035076695,109309907840,7222348710,234000,62351280648,213153914184,36],p [bE,h,b5,b0,b3,b,y,bD,l,b6,f0,eB,c,bC,x,bm,e,z] [203160079216,97350057192,35195294936,dT,bd,bi,bb,bc,dt,21535161954,37345025565,cq,bl,dn,81386976268,30159515922,bn,12],p [bE,h,b5,N,b3,b,y,i,q,bD,l,f0,h6,eO,c,bC,e,z] [110519129872,145468567484,50362876004,104792909992,bz,bt,bB,77884528016,7574865564,bv,fh,20473173755,18924448456,co,bZ,cw,bo,4],p [cX,e6,h,o,b7,cY,b3,j,d,t,g,y,i,cg,l,jI,x,z] [-58667085060,-364111422228,fa,13527608204,cT,dp,ds,db,fk,gq,d6,d2,du,d7,d4,fx,75578851796,60],p [jJ,cX,e6,h,o,b7,cY,j,d,t,g,y,ce,i,cg,l,x,z] [fx,-58667085060,-364111422228,fa,13527608204,cT,dp,db,fk,gq,d6,d2,ds,du,d7,d4,75578851796,60],p [cX,e6,h,b7,b3,j,g,y,i,cf,cg,g9,l,c,jK,x,bm,z] [-11733417012,-247156174884,-149261627316,dJ,bd,bn,cC,bb,893130838216,135405787172,bc,13270529865,bL,bl,465278290032,ev,240000036000,12],p [cX,e6,h,b5,jL,b7,b3,d,g,y,cg,g9,l,c,w,x,e,z] [-35200251036,343509368372,272215226052,88755580744,231631969440,41567520432,fp,453733365768,14444697420,fC,fg,39811589595,95032224504,234000,200607917352,101308256192,fu,36],p [cX,e6,cl,h,cN,b3,j,d,f,g,y,cg,g9,c,b8,x,bm,z] [-11733417012,63029351804,-258903944696,5831136028,5831136028,bd,bn,155092763344,bL,cC,bb,bc,13270529865,bl,d1,ev,cV,12],p [f1,h,o,b7,cY,b3,j,d,t,g,y,i,cg,df,l,jM,x,z] [-344555727208,fa,13527608204,cT,dp,ds,db,fk,gq,d6,d2,du,d7,bY,d4,fx,75578851796,60],p [h7,f1,h,b5,j,d,f,g,y,ce,i,cg,jP,df,c,b8,bm,z] [-13270529865,95702228950,60636015297,20212005099,bn,149261627316,bL,cC,bb,bd,39684427620,bc,43142607213,bt,bl,d1,30102393387,12],p [h7,f1,h,o,d,t,g,y,ce,i,bW,di,cg,df,cz,x,e,z] [fx,-344555727208,fa,254721817968,es,el,d6,d2,ds,615261542232,d4,389666750904,d7,bY,524611683840,ep,db,60],p [f1,h,b5,ba,b7,b3,j,g,y,r,cg,jQ,df,l,c,x,bm,z] [0xcbea1d46508,0xe98fab60c08,6498073753922,416288267370,3860305476648,0xede708a3f0,2264929536012,272242309650,4054563766968,5636761008168,822707987244,2730262305435,559292877572,4529869368024,11154000,2145347539324,1920847597764,1716],p [h,b5,b7,cY,b3,j,d,t,g,y,i,cf,cg,l,jR,ck,x,z] [11115229494,d5,dJ,26541059730,bd,bn,72827615421,53082041460,cC,bb,39294933136,9496130291,bc,bL,7746807476,3986609536,16477466029,12]]
@[reducible] def c21:List FQ.C:=[p [cK,o,b7,j,d,b,g,y,ce,i,cf,be,gR,l,cL,eU,gS,x,z] [f9,390000,cT,db,es,fw,d6,d2,ds,du,dp,go,d7,d4,el,dv,dv,ep,60],p [cK,o,b7,j,d,b,g,y,ce,i,be,gR,l,cL,eV,gS,x,e,z] [gg,39000,cw,991413970,22885284244,eu,cq,ei,er,27057619564,71940888448,en,fd,15123029114,dN,dN,31677306156,cw,6],p [cK,o,b7,j,d,b,g,y,i,cf,be,gT,eW,l,cL,eU,gU,x,z] [f9,390000,cT,db,es,fw,d6,d2,du,dp,go,d7,ds,d4,el,dv,dv,ep,60],p [cK,o,b7,j,d,b,g,y,i,be,gT,eW,l,cL,eV,gU,x,e,z] [gg,39000,cw,991413970,22885284244,eu,cq,ei,27057619564,71940888448,en,er,fd,15123029114,dN,dN,31677306156,cw,6],p [cK,o,b7,j,d,b,g,y,i,cf,be,eW,l,cL,eU,g5,gV,x,z] [f9,390000,cT,db,es,fw,d6,d2,du,dp,go,ds,d4,el,dv,d7,dv,ep,60],p [cK,o,b7,j,d,b,g,y,i,be,eW,l,cL,g5,eV,gV,x,e,z] [gg,39000,cw,991413970,22885284244,eu,cq,ei,27057619564,71940888448,er,fd,15123029114,en,dN,dN,31677306156,cw,6],p [cK,gX,o,b7,j,d,g,y,ce,i,cf,gY,l,cL,eU,ck,gZ,x,z] [f9,d7,390000,cT,db,es,d6,d2,15640365099,du,dp,364111422228,d4,el,dv,fw,20086325541,ep,60],p [cK,gX,gW,j,d,g,y,i,r,gY,l,cL,eV,eP,ck,gZ,c,z] [-10437492437,1438300677,15838653078,3959667021,12150881979,1203724785,7088398194,4398774890,5446772970,5809973607,7919352042,6145015343,4662935886,708259357,2933354253,1786334532,19500,3]]
end _F619_0
private theorem _k0:FQ.allOk 1 _F619_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F619_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F619_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F619_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F619_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F619_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F619_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F619_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 11 _F619_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _F619_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 13 _F619_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 13 _F619_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 14 _F619_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 14 _F619_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 14 _F619_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 14 _F619_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F619_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F619_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _F619_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 17 _F619_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 17 _F619_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 18 _F619_0.c21=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashE128x68pef07a3e363:EvenRules53 128 ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p4:=h.pay.pos;have p6:=h.q.he.2;have p7:=h.q.hv.1;have p9:=h.q.hc;have r1:=h.q.hi;have r8:=h.bi;have n0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q5|q5|q5
  ·rcases h.zeros60 with ⟨q6,y1⟩|⟨q6,y1⟩|⟨q6,y1,t7,t3⟩|⟨q6,y1,t7,t3⟩|⟨q6,y1,t7,t3⟩|⟨q6,y1,t7,t3⟩|⟨q6,y1,t7,t3⟩
   ·exact _P fun z=>FQ.f13 _k10 0 q5 n0 erz yn r1 p9 p4 p7 un q6 az r8 ay z
   ·rcases step53 w (0) with q8|q8
    ·exact _P fun z=>FQ.f13 _k10 1 q5 ezr yn r1 p1 p9 p4 p7 h.q.hr un r8 q8 z
    ·rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
     ·exact _P fun z=>FQ.f13 _k10 2 ez q8 n0 erz p1 p9 p4 p7 un kz q7 y1 ay z
     ·exact _P fun z=>FQ.f13 _k10 3 n0 erz r1 h.b0 p1 p9 p4 p7 un q7 y1 p6 ay z
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
    ·exact _P fun z=>FQ.f13 _k10 4 q5 y1 erz r1 p1 p9 p4 p7 un az q8 r8 ay z
    ·exact _P fun z=>FQ.f13 _k10 5 q5 n0 y1 r1 h.b0 p1 p9 p4 p7 un q8 ya p6 z
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
    ·exact _P fun z=>FQ.f13 _k10 4 q5 y1 erz r1 p1 p9 p4 p7 un az q8 r8 ay z
    ·exact _P fun z=>FQ.f13 _k10 6 q5 n0 erz r1 p1 p9 p4 p7 un q8 r8 p6 z
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
    ·exact _P fun z=>FQ.f13 _k10 7 ez y1 erz p1 p9 p4 p7 un az q8 r8 p6 ay z
    ·exact _P fun z=>FQ.f13 _k10 8 n0 y1 erz r1 p1 p9 p4 p7 un q8 ya r8 p6 z
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
    ·exact _P fun z=>FQ.f13 _k10 9 q5 y1 erz p1 p9 p4 p7 un az t3 q8 r8 ay z
    ·exact _P fun z=>FQ.f13 _k10 5 q5 n0 y1 r1 h.b0 p1 p9 p4 p7 un q8 ya p6 z
   ·exact _P fun z=>FQ.f13 _k10 10 q5 ez n0 y1 erz p1 p9 p7 un t3 r8 p6 ay z
  ·exact _P fun z=>FQ.f13 _k10 11 h.pay.floor n0 h.q.hv.2 erz p1 p9 p7 un h.q.he.1 q5 az r8 ay z
  ·exact _P fun z=>FQ.f13 _k10 12 n0 yn r1 p1 p9 p4 un q5 kz h.q.hK r8 p6 z
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact _P fun z=>FQ.f14 _k12 0 h.so ie yn h.q.hi h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.q.hr un h.q.he.1 hg hw z
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p3:=h.pay.floor;have p4:=h.pay.pos;have p5:=h.q.he.1;have p6:=h.q.he.2;have p7:=h.q.hv.1;have p8:=h.q.hv.2;have p9:=h.q.hc;have r1:=h.q.hi;have r8:=h.bi;have r9:=h.b0;have n0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
  ·rcases step53 r (102) with q6|q6
   ·rcases splitGap53 h.q.hp (by decide) (50) with q8|q8
    ·exact False.elim (FQ.f9 _k7 0 high.eq n0 p8 r9 p7 h.q.ha hg q5 q8 p6)
    ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k8 0 high.eq n0 ie r9 p7 h.q.ha hg q8 q5 q6)
   ·rcases splitGap53 h.q.hp (by decide) (51) with q8|q8
    ·exact _P fun z=>FQ.f14 _k12 1 q6 n0 yn r1 r9 p1 p4 p7 un hg q5 cm q8 z
    ·rcases step53 w (154) with q7|q7
     ·exact _P fun z=>FQ.f14 _k12 2 high.eq n0 ie r1 r9 p1 p4 un p5 hg q8 cm q7 ay z
     ·rcases step53 k (77) with q9|q9
      ·exact _P fun z=>FQ.f14 _k12 3 high.eq q7 n0 ie r9 p1 p4 p7 un hg q8 cm q9 ay z
      ·exact _P fun z=>FQ.f14 _k12 4 high.eq q7 q9 n0 ie r1 p1 p4 un hg q5 cm r8 ay z
  ·rcases h.bucket hg with q6|⟨q6,y1⟩|⟨q6,y1⟩|⟨q6,y1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨q8,y5⟩|⟨q8,y5,x0,m7⟩|⟨q8,y5,x0,m7⟩|⟨q8,y5,x0,m7,u1⟩|⟨q8,y5,x0,m7,u1⟩
    ·rcases h.cash67 with q7|⟨q7,t8⟩
     ·exact False.elim (FQ.f1 _k0 0 q8 q7)
     ·rcases h.vCases with q9|⟨q9,t6,m5,w6,u5,k4⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with y2|y2
       ·rcases splitGap53 h.q.hp (by decide) (43) with y3|y3
        ·rcases splitGap53 h.modT (by decide) (42) with y8|y8
         ·rcases step53 p (146) with t1|t1
          ·exact False.elim (FQ.f11 _k8 1 q6 high.eq lm ie p7 un p5 q5 t8 y3 y8 t1)
          ·rcases step53 k (106) with t2|t2
           ·exact _P fun z=>FQ.f14 _k12 5 q6 high.eq lm ie p9 p7 un q5 t8 y8 y2 r8 t2 ay z
           ·exact _P fun z=>FQ.f14 _k12 6 q6 high.eq lm t2 r1 p9 un p5 t8 y8 y3 r8 q9 ay z
         ·rcases step53 k (106) with t1|t1
          ·exact _P fun z=>FQ.f14 _k12 7 q6 high.eq lm p3 ie p9 p7 un q5 t8 y2 r8 t1 ay z
          ·rcases step53 T (173) with t2|t2
           ·rcases step53 w (171) with y9|y9
            ·exact _P fun z=>FQ.f14 _k12 8 q6 high.eq lm t1 yn r1 p9 un p5 t8 r8 t2 q9 y9 z
            ·exact _P fun z=>FQ.f14 _k12 9 q6 high.eq lm t1 y9 p9 un high.w5 t8 y3 r8 t2 q9 ay z
           ·rcases splitGap53 h.modT (by decide) (43) with y9|y9
            ·exact _P fun z=>FQ.f14 _k12 10 q6 high.eq lm t1 t2 av r1 p9 t8 y9 y3 r8 q9 ay z
            ·exact _P fun z=>FQ.f14 _k12 11 q6 high.eq lm p3 t1 r1 p9 un p5 y9 y3 r8 q9 ay z
        ·exact _P fun z=>FQ.f14 _k12 12 q6 high.eq p3 r1 p9 un p5 q5 y3 t8 y2 r8 q9 ay z
       ·rcases splitGap53 h.q.hp (by decide) (43) with y3|y3
        ·exact _P fun z=>FQ.f14 _k12 13 q6 lm p3 ie p9 un q5 y2 high.w5 t8 y3 ya r8 q9 z
        ·rcases step53 T (168) with y8|y8
         ·rcases step53 k (106) with t1|t1
          ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 2 q6 p8 ie p7 q5 y3 high.w5 t1)
          ·rcases splitGap53 h.q.hp (by decide) (44) with t2|t2
           ·rcases step53 w (173) with y9|y9
            ·exact _P fun z=>FQ.f14 _k12 14 q6 high.eq t1 r1 p9 un p5 y2 y3 t8 r8 y8 q9 y9 z
            ·exact _P fun z=>FQ.f14 _k12 15 q6 high.eq t1 y9 ie p9 un high.w5 t8 t2 r8 y8 q9 ay z
           ·exact _P fun z=>FQ.f14 _k12 16 q6 high.eq r1 p9 un p5 q5 t2 high.w5 t8 r8 y8 q9 ay z
         ·rcases splitGap53 h.modT (by decide) (42) with t1|t1
          ·rcases h.uCases with t2|⟨t2,k5,k6,k7,k8⟩
           ·exact False.elim (FQ.f2 _k1 0 y8 t1 t2)
           ·rcases step53 k (106) with y9|y9
            ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 2 q6 p8 ie p7 q5 y3 high.w5 y9)
            ·rcases splitGap53 h.q.hp (by decide) (44) with t4|t4
             ·exact _P fun z=>FQ.f14 _k12 17 q6 high.eq y9 r1 p9 p5 t2 high.w5 t8 t1 t4 r8 q9 ay z
             ·exact _P fun z=>FQ.f14 _k12 18 q6 high.eq r1 p9 p5 t2 q5 t4 high.w5 t8 t1 r8 q9 ay z
          ·rcases step53 p (132) with t2|t2
           ·rcases step53 a (5) with y9|y9
            ·exact _P fun z=>FQ.f14 _k12 19 q6 high.eq p3 ie p9 p7 un q5 y2 y3 t8 r8 t2 y9 z
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with t4|t4
             ·exact False.elim (FQ.f2 _k1 1 y9 t4 ay)
             ·rcases step53 r (88) with t5|t5
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 3 high.eq y9 ie p7 hg y3 high.w5 t5)
              ·rcases splitGap53 h.q.hp (by decide) (44) with w0|w0
               ·exact _P fun z=>FQ.f14 _k12 20 q6 high.eq p3 t5 ie p9 un q5 high.w5 t8 w0 r8 q9 ay z
               ·exact _P fun z=>FQ.f14 _k12 21 q6 high.eq p3 ie p9 p7 un q5 w0 t1 high.w5 r8 t2 ay z
           ·rcases step53 k (106) with y9|y9
            ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 2 q6 p8 ie p7 q5 y3 high.w5 y9)
            ·rcases step53 p (134) with t4|t4
             ·rcases step53 a (5) with t5|t5
              ·exact _P fun z=>FQ.f14 _k12 22 q6 high.eq p3 ie p9 p7 un q5 y2 y3 t8 r8 t4 t5 z
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with w0|w0
               ·exact False.elim (FQ.f2 _k1 1 t5 w0 ay)
               ·rcases step53 w (173) with m0|m0
                ·exact _P fun z=>FQ.f14 _k12 23 high.eq p3 t5 ie p9 un hg q5 w0 t8 r8 t4 q9 m0 z
                ·rcases splitGap53 h.q.hp (by decide) (44) with w1|w1
                 ·exact _P fun z=>FQ.f14 _k13 0 q6 high.eq y9 t2 m0 ie p9 un w0 high.w5 t8 w1 r8 q9 z
                 ·exact _P fun z=>FQ.f14 _k13 1 q6 high.eq p3 ie p9 un p5 q5 w1 t1 high.w5 r8 q9 ay z
             ·rcases step53 w (173) with t5|t5
              ·exact _P fun z=>FQ.f14 _k13 2 y9 t4 r1 p9 un p5 hg y2 y3 t1 r8 q9 t5 z
              ·rcases splitGap53 h.q.hp (by decide) (44) with w0|w0
               ·exact _P fun z=>FQ.f14 _k13 3 q6 high.eq y9 t4 t5 ie p9 un high.w5 t8 w0 r8 q9 ay z
               ·exact _P fun z=>FQ.f14 _k13 4 q6 high.eq t4 r1 p9 un p5 q5 w0 t1 high.w5 r8 q9 ay z
      ·exact False.elim (FQ.f1 _k0 0 q8 u5)
    ·exact _P fun z=>FQ.f14 _k13 5 q6 high.eq ie y5 yn r1 p1 p9 un q5 m7 r8 high.w2 ay z
    ·rcases h.vCases with q7|⟨q7,t8,x1,x4,u2,x3⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨q9,t6⟩|q9|⟨q9,t6,m5,w6⟩|⟨q9,t6,m5,w6⟩
      ·exact False.elim (FQ.f1 _k0 0 q9 q8)
      ·exact _P fun z=>FQ.f14 _k13 6 q6 high.eq lm yn r1 p1 p9 un y5 q5 m7 r8 q7 q9 z
      ·exact _P fun z=>FQ.f14 _k13 7 q6 high.eq r1 p1 p9 un y5 t6 q5 m5 w6 r8 q7 ay z
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (17) with y2|y2
       ·rcases step53 k (110) with y3|y3
        ·rcases step53 a (31) with y8|y8
         ·rcases step53 r (102) with t1|t1
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (14) with t2|t2
           ·rcases splitGap53 h.q.hp (by decide) (50) with y9|y9
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (13) with t4|t4
             ·rcases step53 k (109) with t5|t5
              ·rcases splitGap53 h.q.hp (by decide) (48) with w0|w0
               ·rcases step53 a (20) with m0|m0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (9) with w1|w1
                 ·rcases splitGap53 h.q.hp (by decide) (47) with w3|w3
                  ·rcases step53 k (108) with m1|m1
                   ·rcases step53 a (13) with u3|u3
                    ·rcases step53 r (92) with x2|x2
                     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with m8|m8
                      ·rcases splitGap53 h.q.hp (by decide) (45) with m6|m6
                       ·exact _P fun z=>FQ.f14 _k13 8 q6 high.eq r1 p1 p9 un y5 q5 high.w5 w6 m6 r8 q7 ay z
                       ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k8 4 high.eq q6 r1 y5 q5 m6 m8 q7 m1 ay)
                      ·rcases step53 p (311) with m6|m6
                       ·rcases splitGap53 h.q.hp (by decide) (45) with m3|m3
                        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 5 high.eq hg y5 m8 high.w5 m3 ya q7 p6)
                        ·exact False.elim (FQ.f4 _k3 0 r1 y5 m3 q7 x2)
                       ·rcases splitGap53 h.q.hp (by decide) (45) with m3|m3
                        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 5 high.eq hg y5 m8 high.w5 m3 ya q7 p6)
                        ·exact False.elim (FQ.f4 _k3 0 r1 y5 m3 q7 x2)
                     ·exact False.elim (FQ.f5 _k4 0 high.eq q6 x2 q5 m1 u3)
                    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with x2|x2
                     ·exact False.elim (FQ.f2 _k1 2 u3 x2 ay)
                     ·rcases step53 r (93) with m8|m8
                      ·rcases step53 e (0) with m6|m6
                       ·exact False.elim (FQ.f3 _k2 0 r1 y5 q7 m6)
                       ·rcases step53 b (0) with m3|m3
                        ·exact _P fun z=>FQ.f14 _k13 9 q6 high.eq m6 p1 p9 un y5 q5 x2 high.w5 w6 m3 q7 m8 z
                        ·exact False.elim (FQ.f4 _k3 1 m3 y5 r8 q7 p6)
                      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with m6|m6
                       ·exact False.elim (FQ.f6 _k5 0 high.eq q6 m8 q5 m6 m1 ay)
                       ·rcases step53 r (94) with m3|m3
                        ·rcases splitGap53 h.q.hp (by decide) (46) with u8|u8
                         ·exact False.elim (FQ.f2 _k1 3 m8 u8 p6)
                         ·exact False.elim (FQ.f4 _k3 2 r1 y5 u8 q7 m3)
                        ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 6 q6 m3 y5 q5 high.w5 q7 m1 p6)
                   ·exact _P fun z=>FQ.f14 _k13 10 q6 high.eq m1 r1 p1 p9 un y5 high.w5 w6 w3 r8 q7 ay z
                  ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k8 7 high.eq q6 r1 y5 q5 w3 w1 q7 t5 ay)
                 ·rcases step53 r (96) with w3|w3
                  ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 8 high.eq hg y5 w1 high.w5 ya q7 w3 p6)
                  ·exact False.elim (FQ.f5 _k4 1 high.eq q6 w3 q5 t5 m0)
                ·rcases step53 k (108) with w1|w1
                 ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 9 high.eq q6 m0 y5 q5 high.w5 q7 w1 p6)
                 ·rcases step53 p (244) with w3|w3
                  ·exact _P fun z=>FQ.f14 _k13 11 q6 high.eq w1 p1 p9 un high.w5 w6 w0 r8 w3 q7 p6 ay z
                  ·exact _P fun z=>FQ.f14 _k13 12 high.eq w1 m0 w3 r1 p1 p9 un hg high.w5 w0 r8 q7 ay z
               ·rcases step53 p (208) with m0|m0
                ·rcases step53 b (0) with w1|w1
                 ·rcases step53 i (0) with w3|w3
                  ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k8 10 high.eq q6 y5 q5 high.w5 w6 w3 q7 t5 m0)
                  ·exact False.elim (FQ.f3 _k2 1 w3 y5 q7 p6)
                 ·exact False.elim (FQ.f4 _k3 1 w1 y5 r8 q7 p6)
                ·rcases step53 b (0) with w1|w1
                 ·rcases step53 i (0) with w3|w3
                  ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 11 q6 y5 q5 w0 high.w5 w3 q7 t5)
                  ·exact False.elim (FQ.f3 _k2 1 w3 y5 q7 p6)
                 ·exact False.elim (FQ.f4 _k3 1 w1 y5 r8 q7 p6)
              ·rcases step53 e (0) with w0|w0
               ·exact False.elim (FQ.f3 _k2 0 r1 y5 q7 w0)
               ·exact _P fun z=>FQ.f14 _k13 13 q6 high.eq w0 t5 r1 p1 p9 un high.w5 w6 t4 r8 q7 ay z
             ·rcases step53 k (109) with t5|t5
              ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k8 12 high.eq q6 y5 q5 t4 high.w5 ya q7 t5 p6)
              ·rcases step53 w (183) with w0|w0
               ·exact _P fun z=>FQ.f14 _k13 14 high.eq t5 r1 p1 p9 un hg t4 w6 y9 ya r8 q7 w0 z
               ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 13 q6 w0 y5 high.w5 y9 q7 p6)
            ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k8 14 high.eq q6 r1 y5 q5 y9 t2 q7 y3 ay)
           ·rcases step53 p (181) with y9|y9
            ·rcases splitGap53 h.q.hp (by decide) (50) with t4|t4
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 15 high.eq hg y5 t2 high.w5 t4 ya q7 p6)
             ·exact False.elim (FQ.f4 _k3 3 r1 y5 t4 q7 t1)
            ·rcases splitGap53 h.q.hp (by decide) (50) with t4|t4
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 15 high.eq hg y5 t2 high.w5 t4 ya q7 p6)
             ·exact False.elim (FQ.f4 _k3 3 r1 y5 t4 q7 t1)
          ·exact False.elim (FQ.f5 _k4 2 high.eq q6 t1 q5 y3 y8)
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (15) with t1|t1
          ·exact False.elim (FQ.f2 _k1 4 y8 t1 ay)
          ·rcases step53 r (103) with t2|t2
           ·rcases step53 e (0) with y9|y9
            ·exact False.elim (FQ.f3 _k2 0 r1 y5 q7 y9)
            ·rcases step53 b (0) with t4|t4
             ·rcases step53 i (0) with t5|t5
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 16 high.eq q6 y9 y8 q5 high.w5 t5 y3)
              ·exact False.elim (FQ.f3 _k2 1 t5 y5 q7 p6)
             ·exact False.elim (FQ.f4 _k3 1 t4 y5 r8 q7 p6)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with y9|y9
            ·exact False.elim (FQ.f6 _k5 1 high.eq q6 t2 q5 y9 y3 ay)
            ·rcases step53 r (104) with t4|t4
             ·rcases splitGap53 h.q.hp (by decide) (51) with t5|t5
              ·exact False.elim (FQ.f2 _k1 5 t2 t5 p6)
              ·exact False.elim (FQ.f4 _k3 4 r1 y5 t5 q7 t4)
             ·exact False.elim (FQ.f6 _k5 2 high.eq q6 t4 q5 y2 y3 ay)
        ·rcases step53 e (0) with y8|y8
         ·exact False.elim (FQ.f3 _k2 0 r1 y5 q7 y8)
         ·rcases step53 p (152) with t1|t1
          ·exact _P fun z=>FQ.f14 _k13 15 q6 high.eq y3 p1 p9 un high.w5 w6 y2 r8 t1 q7 p6 ay z
          ·rcases step53 r (104) with t2|t2
           ·exact _P fun z=>FQ.f14 _k13 16 q6 high.eq y8 y3 r1 p1 p9 un high.w5 w6 r8 q7 t2 ay z
           ·exact _P fun z=>FQ.f14 _k13 17 q6 high.eq y8 t2 y3 r1 p1 p9 un w6 y2 r8 q7 ay z
       ·rcases step53 k (110) with y3|y3
        ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k8 17 high.eq q6 y5 q5 y2 high.w5 ya q7 y3 p6)
        ·rcases splitGap53 h.q.hp (by decide) (52) with y8|y8
         ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 18 high.eq hg y5 y2 high.w5 y8 ya q7 p6)
         ·rcases step53 a (38) with t1|t1
          ·exact _P fun z=>FQ.f14 _k13 18 q6 high.eq p3 r1 p1 p9 un y5 q5 y8 r8 q7 ay t1 z
          ·rcases step53 p (141) with t2|t2
           ·rcases step53 e (0) with y9|y9
            ·exact False.elim (FQ.f3 _k2 0 r1 y5 q7 y9)
            ·exact _P fun z=>FQ.f14 _k13 19 q6 high.eq p3 y9 y3 p1 p9 un y8 high.w5 r8 t2 q7 ay z
           ·rcases step53 e (0) with y9|y9
            ·exact False.elim (FQ.f3 _k2 0 r1 y5 q7 y9)
            ·exact _P fun z=>FQ.f14 _k13 20 q6 y9 y3 t2 t1 r1 p1 p9 un y8 high.w5 r8 q7 ay z
     ·exact False.elim (FQ.f6 _k5 3 q7 t8 r1 x0 p6 high.w2)
    ·exact _P fun z=>FQ.f14 _k13 21 q6 high.eq lm ie r1 p1 p9 un p5 q5 high.w5 m7 r8 ay z
    ·exact _P fun z=>FQ.f14 _k13 21 q6 high.eq lm ie r1 p1 p9 un p5 q5 high.w5 m7 r8 ay z
   ·exact _P fun z=>FQ.f14 _k13 22 y1 q6 high.eq lm n0 yn r1 r9 p1 p4 p7 un p5 high.w2 z
   ·exact _P fun z=>FQ.f14 _k13 23 q6 high.eq lm n0 yn r1 r9 p1 p4 p7 un p5 y1 high.w2 z
   ·exact _P fun z=>FQ.f14 _k14 0 high.eq lm n0 yn r1 r9 p1 p4 p7 un p5 y1 cm high.w2 z
theorem cashE1024x68p5721477724:EvenRules53 1024 ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p4:=h.pay.pos;have p6:=h.q.he.2;have p7:=h.q.hv.1;have p9:=h.q.hc;have r1:=h.q.hi;have r8:=h.bi;have r9:=h.b0;have n0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q5|q5|q5
  ·rcases h.zeros60 with ⟨q6,y1⟩|⟨q6,y1⟩|⟨q6,y1,t7,t3⟩|⟨q6,y1,t7,t3⟩|⟨q6,y1,t7,t3⟩|⟨q6,y1,t7,t3⟩|⟨q6,y1,t7,t3⟩
   ·exact _P fun z=>FQ.f13 _k10 13 q5 ezr ez n0 erz yn p9 p4 p7 q6 az r8 ay z
   ·rcases step53 k (-1) with q8|q8
    ·exact _P fun z=>FQ.f13 _k10 14 ez n0 erz yn p1 p9 p4 p7 h.q.hr kz ut q8 z
    ·rcases h.vCases with q7|⟨q7,t8,x1,x4,u2,x3⟩
     ·rcases step53 r (0) with q9|q9
      ·exact _P fun z=>FQ.f13 _k10 15 q5 q8 yn r1 p1 p9 p4 ut r8 q7 q9 re z
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y2|y2
       ·exact _P fun z=>FQ.f13 _k10 16 q5 ez q9 erz p1 p9 p4 ut y2 r8 q7 y1 ay z
       ·rcases splitGap53 h.q.hp (by decide) (0) with y3|y3
        ·exact _P fun z=>FQ.f13 _k10 17 q5 ez q9 erz p1 p9 p4 p7 y2 ut y3 r8 z
        ·exact _P fun z=>FQ.f13 _k10 18 q5 ez n0 erz p1 p9 p4 y3 ut r8 q7 y1 ay z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
      exact _P fun z=>FQ.f13 _k10 19 q5 q7 ve t8 yn r1 p1 p9 p4 vr r8 y1 x3 z
   ·rcases step53 k (0) with q8|q8
    ·exact _P fun z=>FQ.f13 _k10 20 q5 ez n0 y1 t7 r9 p1 p9 p4 p7 ut q8 ay z
    ·rcases h.vCases with q7|⟨q7,t8,x1,x4,u2,x3⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with q9|q9
      ·exact False.elim (FQ.f5 _k4 3 q5 y1 t7 q9 p6)
      ·exact _P fun z=>FQ.f13 _k10 21 q5 q8 n0 r1 p1 p9 p4 q9 ut az q7 p6 ay z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
      exact _P fun z=>FQ.f13 _k10 22 q7 ve yn r1 p1 p9 p4 vr kz r8 x3 vw z
   ·rcases step53 k (0) with q8|q8
    ·exact _P fun z=>FQ.f13 _k10 20 q5 ez n0 y1 t7 r9 p1 p9 p4 p7 ut q8 ay z
    ·rcases h.vCases with q7|⟨q7,t8,x1,x4,u2,x3⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with q9|q9
      ·exact False.elim (FQ.f5 _k4 3 q5 y1 t7 q9 p6)
      ·exact _P fun z=>FQ.f13 _k10 23 q5 n0 r1 r9 p1 p9 p4 q9 ut az q7 p6 ay z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
      exact _P fun z=>FQ.f13 _k10 22 q7 ve yn r1 p1 p9 p4 vr kz r8 x3 vw z
   ·rcases step53 k (0) with q8|q8
    ·exact _P fun z=>FQ.f13 _k10 20 q5 ez n0 y1 t7 r9 p1 p9 p4 p7 ut q8 ay z
    ·rcases h.vCases with q7|⟨q7,t8,x1,x4,u2,x3⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with q9|q9
      ·exact False.elim (FQ.f5 _k4 3 q5 y1 t7 q9 p6)
      ·exact _P fun z=>FQ.f13 _k11 0 q5 q8 r1 p1 p9 p4 q9 ut az r8 q7 p6 ay z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
      exact _P fun z=>FQ.f13 _k10 22 q7 ve yn r1 p1 p9 p4 vr kz r8 x3 vw z
   ·rcases step53 k (0) with q8|q8
    ·exact _P fun z=>FQ.f13 _k10 20 q5 ez n0 y1 t7 r9 p1 p9 p4 p7 ut q8 ay z
    ·exact _P fun z=>FQ.f13 _k11 1 q5 ez q8 n0 y1 erz p1 p9 p4 ut t3 r8 ay z
   ·rcases step53 k (0) with q8|q8
    ·exact _P fun z=>FQ.f13 _k10 20 q5 ez n0 y1 t7 r9 p1 p9 p4 p7 ut q8 ay z
    ·exact _P fun z=>FQ.f13 _k11 2 q5 ez q8 n0 y1 erz r9 p1 p9 ut t3 p6 ay z
  ·exact _P fun z=>FQ.f13 _k11 3 h.pay.floor ez n0 erz p1 p9 h.q.he.1 q5 ut az r8 hz.hw ay z
  ·exact _P fun z=>FQ.f13 _k11 4 ez n0 kwz yn r1 r9 p1 p9 p4 q5 uk p6 z
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p4:=h.pay.pos;have p9:=h.q.hc;have r1:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q5|q5
  ·rcases h.vCases with q6|⟨q6,y1,t7,t3,u0,m4⟩
   ·exact _P fun z=>FQ.f14 _k14 1 h.so ie yn h.b0 p1 p9 p4 h.q.hr h.q.he.1 hg ur q6 hw z
   ·rcases splitMultiple53 hb0 (by decide) (0) with q8|q8
    ·exact _P fun z=>FQ.f14 _k14 2 q6 h.so ie yn r1 h.b0 p1 p9 p4 t7 hg q8 m4 z
    ·exact False.elim (FQ.f5 _k4 4 q6 h.q.hv.2 q8 q5 hw)
  ·rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
   ·rcases splitMultiple53 hb0 (by decide) (0) with q8|q8
    ·exact _P fun z=>FQ.f14 _k14 3 h.pay.floor q5 ie av yn r1 p1 p9 un hg q8 q6 h.bi h.q.he.2 z
    ·exact _P fun z=>FQ.f14 _k14 4 h.pay.floor ie av yn r1 p9 un hg q8 rb q6 h.bi h.q.he.2 hw z
   ·rcases step53 k (3) with q8|q8
    ·exact _P fun z=>FQ.f14 _k14 5 h.so ie yn r1 h.b0 p1 p9 p4 hg q6 ut q8 hw z
    ·exact _P fun z=>FQ.f14 _k14 6 q8 h.so ie av yn r1 p1 p9 p4 hg h.bi h.q.he.2 hw ay z
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p3:=h.pay.floor;have p4:=h.pay.pos;have p5:=h.q.he.1;have p6:=h.q.he.2;have p7:=h.q.hv.1;have p8:=h.q.hv.2;have p9:=h.q.hc;have r1:=h.q.hi;have r3:=h.q.ha;have r8:=h.bi;have r9:=h.b0;have n0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (341) with q5|q5
  ·rcases step53 r (682) with q6|q6
   ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 19 lm p8 ie p7 r3 hg q6)
   ·rcases h.vCases with q8|⟨q8,y5,x0,m7,u1,u6⟩
    ·rcases h.bucket hg with q7|⟨q7,t8⟩|⟨q7,t8⟩|⟨q7,t8⟩
     ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k8 20 high.eq n0 p8 r9 p7 r3 hg q9 q5 p6)
      ·rcases h.mains60 high.toHigh53 with ⟨y2,w7⟩|⟨y2,w7,m9,m2⟩|⟨y2,w7,m9,m2⟩|⟨y2,w7,m9,m2,u9⟩|⟨y2,w7,m9,m2,u9⟩
       ·rcases h.cash67 with y3|⟨y3,k1⟩
        ·exact False.elim (FQ.f1 _k0 0 y2 y3)
        ·exact _P fun z=>FQ.f14 _k14 7 q7 high.eq lm p3 q6 p8 p9 un q9 k1 q5 r8 q8 ay z
       ·exact _P fun z=>FQ.f14 _k14 8 q7 high.eq q6 w7 yn p1 p9 q9 ut m9 m2 q5 r8 q8 z
       ·exact _P fun z=>FQ.f14 _k14 9 q7 high.eq lm yn p1 p9 w7 q9 ut m2 q5 r8 q8 p6 z
       ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 21 high.eq lm p8 ie p7 hg w7 q5)
       ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 21 high.eq lm p8 ie p7 hg w7 q5)
     ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 22 q7 lm p8 p7 r3 q5 p6)
     ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 23 q7 lm p8 p7 r3 q5 p6)
     ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 0 lm p8 p7 r3 q7 q5 p6)
    ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 1 q8 high.eq y5 p8 hg q5 p6 high.w2)
  ·rcases h.vCases with q6|⟨q6,y1,t7,t3,u0,m4⟩
   ·rcases h.bucket hg with q8|⟨q8,y5⟩|⟨q8,y5⟩|⟨q8,y5⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
     ·rcases splitGap53 h.q.hp (by decide) (409) with q9|q9
      ·rcases step53 k (613) with y2|y2
       ·exact _P fun z=>FQ.f14 _k14 10 high.eq n0 p8 ie yn r9 p9 p4 p7 un r3 hg ut y2 z
       ·exact _P fun z=>FQ.f14 _k14 11 high.eq y2 la yn r9 p1 p9 p4 r3 hg q7 ut q9 q6 z
      ·rcases h.highCash64 high.toHigh53 with ⟨y2,w7⟩|y2|⟨y2,w7,m9,m2⟩|⟨y2,w7,m9,m2⟩
       ·rcases h.uCases with y3|⟨y3,k1,k2,k9,p0⟩
        ·rcases splitGap53 h.modT (by decide) (0) with y8|y8
         ·exact False.elim (FQ.f2 _k1 8 y2 y8 y3)
         ·rcases step53 k (614) with t1|t1
          ·exact _P fun z=>FQ.f14 _k14 12 n0 ie yn r9 p9 p4 p7 un p5 hg q9 y8 t1 z
          ·exact _P fun z=>FQ.f14 _k14 13 q8 high.eq t1 yn r1 p9 p4 un p5 q7 y8 r8 q6 ay z
        ·exact _P fun z=>FQ.f14 _k14 14 high.eq n0 ie r9 p9 p4 p5 hg y2 k2 q7 q6 um ay z
       ·rcases step53 k (614) with y3|y3
        ·exact _P fun z=>FQ.f14 _k14 15 n0 ie yn r9 p9 p4 p7 un p5 hg q9 ut y3 z
        ·exact _P fun z=>FQ.f14 _k14 16 q8 high.eq y3 yn r1 p1 p9 p4 p5 q7 ut r8 q6 y2 z
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y3|y3
        ·exact False.elim (FQ.f2 _k1 7 w7 y3 ay)
        ·rcases step53 r (820) with y8|y8
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 2 high.eq n0 ie r9 p7 hg w7 q9 q7 y8)
         ·exact _P fun z=>FQ.f14 _k14 17 y8 n0 r1 r9 p1 p9 p4 p5 hg y3 q7 ut q6 z
       ·exact _P fun z=>FQ.f14 _k14 18 high.eq p3 n0 p8 r9 p1 p9 p7 hg q7 ut m9 p6 ay z
     ·rcases h.mains60 high.toHigh53 with ⟨q9,t6⟩|⟨q9,t6,m5,w6⟩|⟨q9,t6,m5,w6⟩|⟨q9,t6,m5,w6,u5⟩|⟨q9,t6,m5,w6,u5⟩
      ·rcases h.cash67 with y2|⟨y2,w7⟩
       ·exact False.elim (FQ.f1 _k0 0 q9 y2)
       ·exact _P fun z=>FQ.f14 _k14 19 q8 high.eq lm p3 ie p9 un p5 q7 high.w5 w7 r8 q6 ay z
      ·exact _P fun z=>FQ.f14 _k14 20 q8 high.eq t6 r1 p1 p9 p5 q7 q5 ut w6 r8 q6 ay z
      ·rcases h.highCash64 high.toHigh53 with ⟨y2,w7⟩|y2|⟨y2,w7,m9,m2⟩|⟨y2,w7,m9,m2⟩
       ·exact False.elim (FQ.f1 _k0 0 y2 q9)
       ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 3 high.eq q8 r1 t6 q5 m5 q6 y2)
       ·exact _P fun z=>FQ.f14 _k14 21 q8 high.eq r1 p1 p9 t6 q7 q5 ut m9 m2 r8 q6 ay z
       ·rcases step53 b (0) with y3|y3
        ·rcases step53 i (0) with y8|y8
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with t1|t1
          ·exact _P fun z=>FQ.f14 _k14 22 q8 high.eq r1 p1 p9 t6 q7 q5 ut m2 t1 y3 q6 ay z
          ·rcases splitGap53 h.q.hp (by decide) (342) with t2|t2
           ·rcases step53 k (853) with y9|y9
            ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 4 q8 lm t6 q7 t1 high.w5 ya y8 q6 y9)
            ·exact _P fun z=>FQ.f14 _k14 23 q8 high.eq y9 p1 p9 t1 ut high.w5 m2 t2 ya y8 y3 q6 z
           ·rcases step53 r (686) with y9|y9
            ·exact False.elim (FQ.f4 _k3 5 r1 t6 t2 q6 y9)
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with t4|t4
             ·exact _P fun z=>FQ.f14 _k15 0 q8 high.eq y9 r1 p1 p9 t6 q7 ut m2 t4 y3 q6 ay z
             ·rcases splitGap53 h.q.hp (by decide) (343) with t5|t5
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 5 high.eq hg t4 high.w5 t5 ya y8 p6)
              ·rcases step53 k (854) with w0|w0
               ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 6 q8 t6 q7 t5 high.w5 y8 q6 w0)
               ·rcases splitGap53 h.q.hp (by decide) (345) with m0|m0
                ·rcases step53 a (14) with w1|w1
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with w3|w3
                  ·exact _P fun z=>FQ.f14 _k15 1 q8 high.eq w0 r1 p1 p9 t6 ut high.w5 m2 w3 y3 q6 ay z
                  ·rcases step53 w (1371) with m1|m1
                   ·exact _P fun z=>FQ.f14 _k15 2 high.eq r1 p1 p9 hg q7 w3 ut m2 m0 ya y3 q6 m1 z
                   ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 7 high.eq q8 m1 t6 high.w5 y8 q6 w1)
                 ·exact _P fun z=>FQ.f14 _k15 3 q8 high.eq w1 w0 p1 p9 ut high.w5 m2 m0 y8 y3 q6 ay z
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with w1|w1
                 ·exact _P fun z=>FQ.f14 _k15 4 q8 high.eq r1 p1 p9 t6 q7 m0 ut m2 w1 y3 q6 ay z
                 ·rcases step53 p (3248) with w3|w3
                  ·rcases step53 e (0) with m1|m1
                   ·exact False.elim (FQ.f3 _k2 0 r1 t6 q6 m1)
                   ·exact _P fun z=>FQ.f14 _k15 5 q8 high.eq m1 p1 p9 q7 w1 ut high.w5 m2 y8 y3 q6 ay z
                  ·rcases step53 e (0) with m1|m1
                   ·exact False.elim (FQ.f3 _k2 0 r1 t6 q6 m1)
                   ·exact _P fun z=>FQ.f14 _k15 6 q8 m1 w3 r1 p1 p9 q7 m0 w1 ut high.w5 y3 q6 z
         ·exact False.elim (FQ.f3 _k2 1 y8 t6 q6 p6)
        ·exact False.elim (FQ.f4 _k3 1 y3 t6 r8 q6 p6)
      ·exact _P fun z=>FQ.f14 _k15 7 q8 high.eq lm ie p1 p9 p5 q7 ut high.w5 w6 r8 q6 ay z
      ·exact _P fun z=>FQ.f14 _k15 7 q8 high.eq lm ie p1 p9 p5 q7 ut high.w5 w6 r8 q6 ay z
    ·exact _P fun z=>FQ.f14 _k15 8 y5 q8 high.eq lm n0 yn r1 r9 p1 p4 p5 ut q6 high.w2 z
    ·exact _P fun z=>FQ.f14 _k15 9 q8 high.eq lm n0 yn r1 r9 p1 p4 p5 y5 ut q6 high.w2 z
    ·exact _P fun z=>FQ.f14 _k15 10 high.eq lm n0 yn r1 r9 p1 p4 p5 ut y5 cm q6 high.w2 z
   ·rcases h.bucket hg with q8|⟨q8,y5⟩|⟨q8,y5⟩|⟨q8,y5⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
     ·rcases step53 w (1228) with q9|q9
      ·exact _P fun z=>FQ.f14 _k15 11 q6 high.eq y1 n0 ie yn r1 r9 p1 p9 p4 hg m4 q9 z
      ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 8 high.eq y1 q8 q9 t3 q7)
     ·rcases h.mains60 high.toHigh53 with ⟨q9,t6⟩|⟨q9,t6,m5,w6⟩|⟨q9,t6,m5,w6⟩|⟨q9,t6,m5,w6,u5⟩|⟨q9,t6,m5,w6,u5⟩
      ·exact False.elim (FQ.f1 _k0 0 q9 u0)
      ·exact _P fun z=>FQ.f14 _k15 12 q8 q6 high.eq y1 ie yn r1 p1 p9 q7 q5 w6 r8 m4 z
      ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 9 q6 high.eq y1 q8 r1 q5 m5 high.w2)
      ·exact False.elim (FQ.f6 _k5 7 q6 y1 ie t6 high.w2)
      ·exact False.elim (FQ.f6 _k5 7 q6 y1 ie t6 high.w2)
    ·exact _P fun z=>FQ.f14 _k15 13 y5 q8 q6 high.eq y1 n0 ie yn r1 r9 p1 p4 m4 high.w2 z
    ·exact _P fun z=>FQ.f14 _k15 14 q8 q6 high.eq y1 n0 ie yn r1 r9 p1 p4 y5 m4 high.w2 z
    ·exact _P fun z=>FQ.f14 _k15 15 q6 high.eq y1 n0 ie yn r1 r9 p1 p4 y5 cm m4 high.w2 z
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitAffineLocal8x68
section UnitLocalP64At2048x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalP64At2048x65_0 {P:ℤ} (hp0:2048≤P):Rules53 .p P ⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p3:=h.pay.floor;have p4:=h.pay.pos;have p5:=h.q.he.1;have p6:=h.q.he.2;have p7:=h.q.hv.1;have p9:=h.q.hc;have r0:=h.q.hL;have r1:=h.q.hi;have r4:=h.q.hX;have r6:=h.limit;have r7:=h.cz;have r8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨y4,y6,w8,u7⟩|⟨y4,y6,w8,u7,k3⟩|⟨y4,y6⟩|⟨y4,y6,w8⟩|⟨y4,y6⟩|⟨y4,y6,w8⟩|⟨y4,y6,w8⟩|⟨y4,y6⟩
  ·linarith only[p9,r1,r8,r7,p4,p1,un,ue,ezr,erz,kwz,y4,y6,w8,u7]
  ·linarith only[p9,r1,r8,p4,p1,un,ue,hmin,ezr,erz,kwz,y4,y6,w8,u7,k3]
  ·rcases h.noGPay with q5|⟨q5,t0⟩|q5
   ·linarith only[p5,p7,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,y4,q5]
   ·linarith only[p9,r0,r4,p5,p7,h.q.hr,r8,r7,p3,av,hmin,ez,ezr,erz,y4,y6,t0]
   ·rcases h.zeros60 with ⟨q6,y1⟩|⟨q6,y1⟩|⟨q6,y1,t7,t3⟩|⟨q6,y1,t7,t3⟩|⟨q6,y1,t7,t3⟩|⟨q6,y1,t7,t3⟩|⟨q6,y1,t7,t3⟩
    ·linarith only[p9,r0,r4,p5,p7,h.q.hv.2,h.q.hr,r8,r7,av,hmin,ezr,erz,y4,y6,q5,y1]
    ·linarith only[p9,r0,r4,r1,r8,r7,r6,p1,un,uv,hmin,ez,ezr,y4,y6,q5,y1]
    ·linarith only[p9,r0,r4,r1,p7,r8,r7,r6,ut,hmin,ezr,erz,hz.hw,y4,y6,q6,t3]
    ·linarith only[p9,r0,r4,p6,r1,p7,r8,r7,r6,p1,un,hmin,ezr,erz,y4,y6,t3]
    ·linarith only[p9,r0,r4,p7,h.q.ha,r8,r7,re,ut,ue,hmin,erz,y4,y6,q6,t7,t3]
    ·rcases h.vCases with q8|⟨q8,y5,x0,m7,u1,u6⟩
     ·rcases step53 p (10139) with q7|q7
      ·rcases h.neg hz with q9|⟨q9,t6⟩
       ·rcases step53 a (3) with y2|y2
        ·linarith only[p9,r0,r4,r8,r7,r6,ut,hmin,ez,y4,y6,q6,t3,q8,q7,q9,y2]
        ·linarith only[p9,r0,r4,p6,r1,r8,r7,r6,ut,hmin,erz,y4,y6,q6,t3,q8,y2]
       ·linarith only[p9,r0,r4,p6,r1,r8,r7,r6,re,ut,hmin,y4,y6,q6,t3,q8,q9]
      ·rcases splitMultiple53 h.hd (by decide) (128) with q9|q9
       ·linarith only[p9,r0,r4,r1,r8,r7,r6,re,ut,erz,y4,y6,q6,t3,q8,q7,q9]
       ·linarith only[p9,r0,r4,p6,r1,r8,r7,r6,re,ut,erz,y4,y6,q6,t3,q8,q9]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
      linarith only[p9,r0,r4,r1,r8,r7,p1,hmin,y4,y6,t3,q8,y5,u6,ve,vr,vw]
    ·linarith only[p9,r0,r4,p6,r1,r8,r7,r6,p1,un,hmin,ez,ezr,erz,y4,y6,t3]
  ·linarith only[p9,r0,r4,p5,p7,r8,p3,um,rb,hmin,ez,ezr,erz,az,y4,y6,w8]
  ·linarith only[p9,r0,r4,p5,p7,r8,r7,p3,um,rb,hmin,ez,ezr,erz,az,y4,y6]
  ·linarith only[p9,r0,p6,r1,r8,r7,p4,ut,uk,hmin,ez,kz,kwz,y4,y6,w8]
  ·linarith only[p9,r0,r4,p6,r1,r8,p4,ut,uk,hmin,ez,kz,kwz,y4,y6,w8]
  ·linarith only[p9,r0,r4,p6,r1,r8,r7,p4,ut,uk,hmin,ez,kz,kwz,y4,y6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p4:=h.pay.pos;have p6:=h.q.he.2;have r1:=h.q.hi;have r4:=h.q.hX;have r7:=h.cz;have r9:=h.b0;have n0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨y4,y6⟩|⟨y4,y6,w8⟩|⟨y4,y6,w8⟩|⟨y4,y6⟩
  ·rcases hf with q5|q5
   ·linarith only[h.q.hc,h.q.hL,r4,p6,r1,h.q.hv.2,r9,n0,r7,p4,p1,uv,uk,hmin,hg,y6,q5]
   ·linarith only[h.q.hc,h.q.hL,r4,p6,r1,h.q.hv.1,h.q.ha,r9,n0,r7,p4,p1,av,hmin,hg,y4,y6,q5]
  ·linarith only[h.q.hL,r4,p6,r1,r9,n0,r7,p4,p1,un,uv,cm,hmin,gr,her,y6,w8]
  ·rcases hf with q5|q5
   ·linarith only[h.q.hc,r4,p6,r1,r9,n0,r7,p4,p1,un,uv,hmin,hg,y4,y6,w8,q5]
   ·rcases h.vCases with q6|⟨q6,y1,t7,t3,u0,m4⟩
    ·linarith only[r4,p6,r1,r9,r7,p4,p1,ut,av,cm,hmin,ef,her,y4,y6,w8,q5,q6]
    ·rcases step53 r (2049) with q8|q8
     ·linarith only[hmin,hg,y4,q5,y1,t3,q8]
     ·rcases splitGap53 h.q.hp (by decide) (1024) with q7|q7
      ·linarith only[p6,q8,q7]
      ·rcases splitMultiple53 hwke (by decide) (1537) with q9|q9
       ·linarith only[r4,p6,r1,r9,n0,r7,p4,p1,cm,y4,y6,w8,q5,q6,y1,m4,q7,q9]
       ·rcases splitGap53 h.q.hp (by decide) (1025) with y2|y2
        ·linarith only[her,y4,q9,y2]
        ·rcases splitMultiple53 h4 (by decide) (256) with y3|y3
         ·linarith only[r4,p6,r1,r9,n0,r7,p4,p1,cm,y4,y6,w8,q5,q6,y1,m4,y2,y3]
         ·rcases splitMultiple53 h.hd (by decide) (128) with y8|y8
          ·linarith only[y4,y3,y8]
          ·rcases step53 r (2065) with t1|t1
           ·linarith only[hg,y4,q5,y1,t3,y8,t1]
           ·rcases splitGap53 h.q.hp (by decide) (1032) with t2|t2
            ·linarith only[p6,t1,t2]
            ·rcases splitMultiple53 hwke (by decide) (1549) with y9|y9
             ·linarith only[r4,p6,r1,r9,n0,r7,p4,p1,cm,y4,y6,w8,q5,q6,y1,m4,t2,y9]
             ·rcases splitGap53 h.q.hp (by decide) (1033) with t4|t4
              ·linarith only[her,y4,y9,t4]
              ·rcases splitMultiple53 h4 (by decide) (258) with t5|t5
               ·linarith only[r4,p6,r1,r9,n0,r7,p4,p1,cm,y4,y6,w8,q5,q6,y1,m4,t4,t5]
               ·linarith only[h.q.hc,r4,p6,r1,r9,n0,r7,p4,p1,hg,y4,y6,w8,q5,q6,y1,m4,t5]
  ·linarith only[h.q.hL,r4,p6,r1,h.bi,r7,p1,h.pay.floor,uv,av,cm,hmin,ie,gr,her,hw,y4,y6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p4:=h.pay.pos;have p6:=h.q.he.2;have p7:=h.q.hv.1;have p9:=h.q.hc;have r1:=h.q.hi;have r7:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with y0|y0
  ·specialize eqn y0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[p9,p6,r1,p7,h.bi,r7,p4,p1,un,av,hmin,hg,hk,hs,hL,hX,wax0,wax1,q5]
    ·linarith only[p9,p6,r1,h.bi,r7,p4,ut,uv,hmin,hg,ie,hk,hs,hL,xmu,wax0,wax1,q5]
   ·rcases nu with q5|q5
    ·linarith only[p9,p6,r1,p7,h.b0,h.so,r7,p4,p1,un,av,hmin,hg,hk,xmu,wax0,wax1,wax3,q5]
    ·linarith only[p9,p6,r1,h.q.hv.2,h.b0,h.so,r7,p4,ut,uv,hmin,hg,hk,wax0,wax1,wax2,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[p9,p6,r1,p7,h.bi,r7,p4,p1,un,av,hmin,hg,hk,hs,lmu,wax0,wax2,wax3,q5]
    ·linarith only[p9,p6,r1,h.bi,r7,p4,p1,un,uv,hmin,hg,hk,hs,lmu,xmu,wax0,wax3,q5]
   ·rcases h.vCases with q5|⟨q5,t0,t9,w4,u4,k0⟩
    ·rcases step53 w (0) with q6|q6
     ·linarith only[p9,r1,h.bi,r7,p4,p1,un,uk,ue,hmin,hk,y0,wax0,wax1,wax2,q5,q6]
     ·rcases h.uCases with q8|⟨q8,y5,x0,m7,u1⟩
      ·rcases step53 i (0) with q7|q7
       ·rcases step53 k (0) with q9|q9
        ·linarith only[p7,h.b0,h.so,q6,q7,q9]
        ·linarith only[p9,p6,r1,h.bi,r7,p4,p1,hmin,hk,y0,wax0,wax1,wax2,q5,q6,q8,q9]
       ·linarith only[p9,p6,h.b0,h.so,r7,p4,p1,re,hmin,hs,y0,wax0,wax1,wax2,q5,q8,q7]
      ·linarith only[p9,p6,r1,h.bi,r7,p4,uk,ur,hmin,hk,y0,wax0,wax1,wax2,q5,q8,y5]
    ·have vr:=hv q5
     rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
     ·linarith only[p6,vr,q6]
     ·linarith only[p9,p6,r1,h.b0,h.so,r7,p4,p1,hmin,hs,y0,wax0,wax1,wax2,q5,k0,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[p6,r1,p7,h.b0,h.so,r7,p4,p1,un,av,cm,hmin,hk,hX,lmu,xmu,y0,y,q5]
   ·linarith only[p6,r1,h.b0,h.so,r7,p4,ut,uv,ue,cm,hmin,hs,rv,lmu,xmu,y0,y,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p3:=h.pay.floor;have p4:=h.pay.pos;have p6:=h.q.he.2;have p7:=h.q.hv.1;have p8:=h.q.hv.2;have p9:=h.q.hc;have r0:=h.q.hL;have r1:=h.q.hi;have r3:=h.q.ha;have r4:=h.q.hX;have r7:=h.cz;have r8:=h.bi;have r9:=h.b0;have n0:=h.so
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
  rcases h.bucket hg with y0|⟨y0,w9⟩|⟨y0,w9⟩|⟨y0,w9⟩
  ·specialize one y0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[p7,p8,r3,r9,n0,hmin,hg,hw,high.eq,wax0]
   ·linarith only[p7,p8,r3,r9,n0,hmin,hg,hw,high.eq,wax0]
   ·linarith only[p9,r4,p6,p7,r9,n0,r7,p4,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[p9,r0,r4,p6,r1,p7,r9,n0,r7,p4,ut,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[p9,p6,r1,p7,r9,n0,r7,p4,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[p9,r0,p6,r1,p7,r9,n0,r7,p4,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·linarith only[p9,r4,p6,p8,r8,r7,p3,ut,uv,av,hmin,lm,high.eq,high.w2,y0,wax0,wax1,wax2]
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨q5,t0⟩|⟨q5,t0,t9,w4⟩|⟨q5,t0,t9,w4⟩|⟨q5,t0,t9,w4,u4⟩|⟨q5,t0,t9,w4,u4⟩
     ·rcases h.vCases with q6|⟨q6,y1,t7,t3,u0,m4⟩
      ·rcases step53 T (1519) with q8|q8
       ·linarith only[p9,r0,r4,p6,p8,r8,r7,av,hmin,lm,high.eq,high.w2,y0,wax0,wax1,t0,q6,q8]
       ·rcases splitMultiple53 h4 (by decide) (896) with q7|q7
        ·linarith only[p9,r0,r4,p6,p8,r8,r7,p3,av,lm,high.eq,high.w2,y0,wax0,wax1,q6,q8,q7]
        ·rcases splitMultiple53 hkpe (by decide) (555) with q9|q9
         ·linarith only[h.q.he.1,p7,r3,ie,lm,high.eq,y0,wax0,q7,q9]
         ·rcases splitMultiple53 hgap (by decide) (342) with y2|y2
          ·linarith only[p9,r0,r4,p6,p8,r8,r7,p3,av,lm,high.eq,y0,wax0,wax1,t0,q6,q7,y2]
          ·rcases splitMultiple53 hkpe (by decide) (556) with y3|y3
           ·linarith only[p6,p7,p8,r3,lm,high.eq,y0,wax0,y2,y3]
           ·rcases splitGap53 h.q.hp (by decide) (684) with y8|y8
            ·linarith only[p6,hg,high.eq,eq7,y2,y3,y8]
            ·rcases splitMultiple53 hgap (by decide) (343) with t1|t1
             ·linarith only[p9,r0,r4,p6,p8,r8,r7,p3,av,lm,high.eq,y0,wax0,wax1,t0,q6,y8,t1]
             ·rcases splitMultiple53 hwke (by decide) (2488) with t2|t2
              ·linarith only[p6,p7,p8,r3,lm,high.eq,y0,wax0,t1,t2]
              ·rcases splitMultiple53 hkpe (by decide) (558) with y9|y9
               ·linarith only[p7,r3,ie,lm,high.eq,y0,wax0,t1,t2,y9]
               ·rcases splitMultiple53 hrp (by decide) (-345) with t4|t4
                ·rcases step53 k (2237) with t5|t5
                 ·linarith only[p6,p7,p8,r3,lm,high.eq,y0,wax0,t4,t5]
                 ·rcases splitMultiple53 h.hd (by decide) (129) with w0|w0
                  ·linarith only[p6,r3,high.eq,eq7,t4,t5,w0]
                  ·rcases splitMultiple53 hgap (by decide) (347) with m0|m0
                   ·linarith only[p9,r0,r4,p6,p8,r8,r7,p3,av,lm,high.eq,y0,wax0,wax1,t0,q6,w0,m0]
                   ·rcases splitMultiple53 hwke (by decide) (2517) with w1|w1
                    ·linarith only[p6,p7,p8,r3,lm,high.eq,y0,wax0,m0,w1]
                    ·rcases splitGap53 h.modT (by decide) (386) with w3|w3
                     ·linarith only[p9,r0,r4,p6,p8,r8,r7,av,lm,high.eq,y0,wax0,wax1,t0,q6,m0,w1,w3]
                     ·rcases splitMultiple53 hkpe (by decide) (565) with m1|m1
                      ·linarith only[p9,r0,r4,p6,p7,p8,r8,r7,p3,av,lm,high.eq,high.w2,y0,wax0,wax1,w3,m1]
                      ·rcases splitGap53 h.q.hp (by decide) (695) with u3|u3
                       ·linarith only[p6,hg,high.eq,eq7,m0,m1,u3]
                       ·rcases splitMultiple53 hkpe (by decide) (566) with x2|x2
                        ·linarith only[p9,r0,r4,r8,r7,p3,av,ie,lm,high.eq,high.w2,y0,wax0,wax1,t0,q6,u3,x2]
                        ·rcases splitMultiple53 hgap (by decide) (349) with m8|m8
                         ·linarith only[p9,r0,r4,p6,p8,r8,r7,p3,av,lm,high.eq,y0,wax0,wax1,t0,q6,x2,m8]
                         ·rcases splitGap53 h.modT (by decide) (388) with m6|m6
                          ·linarith only[p9,r0,r4,p6,p7,p8,r8,r7,av,lm,high.eq,high.w2,y0,wax0,wax1,t0,m8,m6]
                          ·rcases splitMultiple53 hkpe (by decide) (568) with m3|m3
                           ·linarith only[p9,r0,r4,p6,p7,p8,r8,r7,p3,av,high.eq,high.w2,y0,wax0,wax1,m8,m6,m3]
                           ·linarith only[p9,r0,r4,p6,p8,r8,r7,p3,av,lm,high.eq,high.w2,y0,wax0,wax1,t0,q6,m3]
                ·linarith only[p9,r0,r4,p6,p8,r8,r7,p3,av,lm,high.eq,y0,wax0,wax1,t0,q6,y9,t4]
      ·linarith only[q5,u0]
     ·linarith only[p9,r0,r4,p6,p7,r3,r8,r7,ut,hmin,high.eq,high.w2,y0,wax0,wax1,q5,t9,w4]
     ·rcases h.vCases with q6|⟨q6,y1,t7,t3,u0,m4⟩
      ·rcases step53 r (1365) with q8|q8
       ·linarith only[p6,r3,hmin,hg,lm,t0,q6,q8]
       ·rcases splitMultiple53 hkpe (by decide) (555) with q7|q7
        ·linarith only[r1,r3,high.eq,high.w2,y0,wax0,t0,q6,q8,q7]
        ·rcases splitMultiple53 hwke (by decide) (2477) with q9|q9
         ·linarith only[p9,r0,r4,p6,r1,r8,r7,ut,lm,high.eq,y0,wax0,wax1,q5,w4,q6,q7,q9]
         ·rcases splitMultiple53 hgap (by decide) (342) with y2|y2
          ·linarith only[p9,r0,r4,p6,r1,r8,r7,ut,lm,high.eq,y0,wax0,wax1,q5,w4,q6,q9,y2]
          ·rcases splitMultiple53 hkpe (by decide) (557) with y3|y3
           ·rcases step53 b (0) with y8|y8
            ·linarith only[p9,r0,r4,p6,r3,r7,ut,lm,high.eq,y0,wax0,wax1,q5,w4,q6,y2,y3,y8]
            ·linarith only[p6,r8,t0,q6,y8]
           ·rcases splitMultiple53 hgap (by decide) (343) with y8|y8
            ·linarith only[p9,r0,r4,p6,r1,r8,r7,ut,lm,high.eq,y0,wax0,wax1,q5,w4,q6,y3,y8]
            ·rcases splitMultiple53 hwke (by decide) (2490) with t1|t1
             ·rcases splitMultiple53 htri (by decide) (-1) with t2|t2
              ·linarith only[p6,r3,lm,t0,q6,t2]
              ·linarith only[p6,high.eq,y0,wax0,y8,t1,t2]
             ·rcases splitMultiple53 htri (by decide) (-1) with t2|t2
              ·linarith only[p6,r3,lm,t0,q6,t2]
              ·linarith only[p9,r0,r4,p6,r1,r8,r7,ut,lm,high.eq,y0,wax0,wax1,q5,w4,q6,y8,t2]
      ·linarith only[p6,r1,high.w2,t9,q6,y1]
     ·linarith only[p9,r0,r4,p8,r8,r7,ut,hmin,ie,lm,high.eq,y0,wax0,wax1,q5,t0,t9,w4]
     ·linarith only[p9,r0,r4,p6,r8,r7,ut,hmin,ie,lm,high.eq,y0,wax0,wax1,q5,t0,t9,w4]
    ·linarith only[p9,r0,r4,p6,p8,r8,r7,p3,ut,uv,av,hmin,lm,high.eq,high.w2,y0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 y0 with q5|⟨q5,t0⟩|q5
   ·linarith only[r0,r4,p6,r1,p7,r9,n0,r7,p4,ut,av,hmin,la,high.eq,y0,w9,y,q5]
   ·linarith only[r4,p6,r1,p7,r9,n0,r7,p4,ut,av,hmin,la,high.eq,y0,w9,y,q5,t0]
   ·linarith only[r0,r4,p6,p8,r8,r7,p3,ut,uv,av,hmin,lm,high.eq,high.w2,y0,w9,y,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 y0 with q5|⟨q5,t0,t9⟩|q5
   ·linarith only[r0,r4,p6,r1,p7,r9,n0,r7,p4,ut,av,cm,hmin,la,high.eq,y0,y,q5]
   ·linarith only[p6,r1,p7,r9,r7,p4,ut,av,cm,hmin,lm,la,high.eq,y0,y,q5,t0,t9]
   ·linarith only[r0,r4,p6,r8,r7,p3,ut,uv,av,cm,hmin,ie,lm,high.eq,high.w2,y0,y,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[r0,r4,p6,r1,r9,r7,p4,h.pay.pole.1,ut,av,cm,hmin,lm,la,high.eq,high.w2,w9,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalP64At2048x65
section UnitPointG128Skip63
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG128_skip_0_63:MixRules62 .skip 128 ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p5:=h.q.he.1;have p6:=h.q.he.2;have p7:=h.q.hv.1;have p9:=h.q.hc;have r0:=h.q.hL;have r1:=h.q.hi;have r4:=h.q.hX;have r6:=h.limit;have r7:=h.cz;have r8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y6,w8,u7⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6⟩
  ·linarith only[p9,r1,r8,r7,h.pay.pos,p1,un,ue,ezr,erz,kz,y4,y6,w8,u7]
  ·rcases h.noGPay with q5|⟨q5,t0⟩|q5
   ·linarith only[p5,p7,h.q.hv.2,h.b0,h.so,az,hz.hw,y4,q5]
   ·linarith only[p9,r0,r4,p7,h.q.hr,r8,r7,h.pay.floor,ez,ezr,erz,az,hz.hw,y4,y6,t0]
   ·rcases h.zeros60 with ⟨q6,y1⟩|⟨q6,y1⟩|⟨q6,y1,t7,t3⟩|⟨q6,y1,t7,t3⟩|⟨q6,y1,t7,t3⟩|⟨q6,y1,t7,t3⟩|⟨q6,y1,t7,t3⟩
    ·linarith only[p9,r0,r4,p7,h.q.hr,r8,r7,ez,ezr,erz,az,hz.hw,y4,y6,q5,y1]
    ·linarith only[p9,r0,r4,p6,r1,r8,r7,r6,p1,un,ez,ezr,y4,y6,q5,y1]
    ·linarith only[p9,r0,r4,p5,r1,p7,h.q.hr,r8,r7,r6,ut,erz,y4,y6,q6,t3]
    ·linarith only[p9,r0,r4,p6,r1,p7,r8,r7,r6,p1,un,ezr,erz,y4,y6,t3]
    ·linarith only[p9,r0,r4,p7,h.q.ha,r8,r7,p1,ut,ue,ezr,erz,y4,y6,t7,t3]
    ·rcases step53 p (539) with q8|q8
     ·rcases h.vCases with q7|⟨q7,t8,x1,x4,u2,x3⟩
      ·rcases h.neg hz with q9|⟨q9,t6⟩
       ·rcases step53 a (3) with y2|y2
        ·linarith only[p9,r0,r4,r8,r7,r6,ut,ez,y4,y6,q6,t3,q8,q7,q9,y2]
        ·linarith only[p9,r0,r4,p6,r1,r8,r7,r6,ut,erz,y4,y6,q6,t3,q7,y2]
       ·linarith only[p9,r0,r4,p6,r8,r7,r6,p1,ut,ue,ez,y4,y6,t3,q7,q9]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
       linarith only[p9,r0,r4,r1,r8,r7,p1,y4,y6,t3,q8,q7,t8,x3,ve,vr]
     ·linarith only[p9,r0,r4,r1,p7,r8,r7,r6,p1,un,ezr,erz,y4,y6,t3,q8]
    ·linarith only[p9,r0,r4,p6,r1,r8,r7,r6,p1,un,ez,ezr,erz,y4,y6,t3]
  ·linarith only[p9,r0,r4,p5,p7,r8,r7,um,ut,rb,ez,ezr,erz,y4,y6]
  ·linarith only[p9,r0,r4,p5,p7,r8,r7,um,ut,rb,ez,ezr,erz,y4,y6]
  ·linarith only[p9,r0,r4,p6,r1,h.b0,h.so,r7,h.pay.pos,ut,uk,ez,kwz,y4,y6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p4:=h.pay.pos;have p6:=h.q.he.2;have p8:=h.q.hv.2;have r0:=h.q.hL;have r1:=h.q.hi;have r4:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y6⟩|⟨y4,y6⟩|⟨y4,y6,w8⟩|⟨y4,y6,w8⟩|⟨y4,y6⟩
  ·rcases hf with q5|q5
   ·linarith only[r0,r4,p6,r1,p8,h.bi,h.so,h.cz,p4,p1,un,uk,cm,hg,y6,q5]
   ·linarith only[r0,r4,p6,r1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,p4,p1,av,cm,hg,y4,y6,q5]
  ·rcases hf with q5|q5
   ·linarith only[r0,r4,p6,r1,h.b0,h.so,h.cz,p4,p1,un,uv,cm,hg,y4,y6,q5]
   ·linarith only[r0,r4,p6,r1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,p4,p1,av,cm,hg,y4,y6,q5]
  ·linarith only[r0,r4,p6,r1,p8,h.b0,h.so,h.cz,p4,ut,uv,cm,gr,her,y4,w8]
  ·linarith only[r0,r4,p6,r1,p8,h.bi,h.cz,p1,h.pay.floor,uv,av,cm,gr,her,hw,y4,w8]
  ·linarith only[r0,r4,p6,r1,p8,h.bi,h.cz,p1,h.pay.floor,uv,av,cm,gr,her,hw,y4,y6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p4:=h.pay.pos;have p6:=h.q.he.2;have p7:=h.q.hv.1;have p9:=h.q.hc;have r1:=h.q.hi;have r7:=h.cz;have r9:=h.b0;have n0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with y0|y0
  ·specialize eqn y0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[p9,p6,r1,p7,h.q.ha,r9,n0,r7,p4,ut,av,hg,hs,hL,hX,wax0,wax1,q5]
    ·linarith only[p9,p6,r1,r9,n0,r7,p4,p1,un,uv,hg,hs,hL,hX,wax0,wax1,q5]
   ·rcases nu with q5|q5
    ·linarith only[p9,p6,r1,p7,h.q.ha,r9,n0,r7,p4,ut,av,hg,hs,wax0,wax1,wax2,wax3,q5]
    ·linarith only[p9,p6,r1,r9,n0,r7,p4,p1,un,uv,hg,hs,wax0,wax1,wax2,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[p9,p6,r1,p7,h.q.ha,r9,n0,r7,p4,ut,av,hg,hs,wax0,wax1,wax2,wax3,q5]
    ·linarith only[p9,p6,r1,r9,n0,r7,p4,p1,un,uv,hg,hs,wax0,wax1,wax2,wax3,q5]
   ·rcases h.vCases with q5|⟨q5,t0,t9,w4,u4,k0⟩
    ·rcases step53 w (0) with q6|q6
     ·linarith only[p9,r1,h.bi,r7,p4,re,ut,ur,ue,hk,y0,wax0,wax1,wax2,q5,q6]
     ·rcases h.uCases with q8|⟨q8,y5,x0,m7,u1⟩
      ·rcases step53 i (0) with q7|q7
       ·rcases step53 k (0) with q9|q9
        ·linarith only[p7,r9,n0,q6,q7,q9]
        ·linarith only[p9,p6,r1,h.bi,r7,p4,p1,hk,y0,wax0,wax1,wax2,q5,q6,q8,q9]
       ·linarith only[p9,p6,r9,n0,r7,p4,p1,re,hs,y0,wax0,wax1,wax2,q5,q8,q7]
      ·linarith only[p9,p6,r1,h.bi,r7,p4,uk,ur,hk,y0,wax0,wax1,wax2,q5,q8,y5]
    ·have vr:=hv q5
     rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
     ·linarith only[p6,vr,q6]
     ·linarith only[p9,p6,r1,r9,n0,r7,p4,p1,hs,y0,wax0,wax1,wax2,q5,k0,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[p6,r1,p7,h.q.ha,r9,n0,r7,p4,p1,av,cm,hs,hL,lmu,xmu,y0,y,q5]
   ·linarith only[p6,r1,r9,n0,r7,p4,p1,ut,ue,cm,hs,rv,lmu,xmu,y0,y,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p3:=h.pay.floor;have p4:=h.pay.pos;have p6:=h.q.he.2;have p7:=h.q.hv.1;have p8:=h.q.hv.2;have p9:=h.q.hc;have r0:=h.q.hL;have r1:=h.q.hi;have r3:=h.q.ha;have r4:=h.q.hX;have r7:=h.cz;have r8:=h.bi;have r9:=h.b0;have n0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,w9⟩|⟨y0,w9⟩|⟨y0,w9⟩
  ·have extra:=mainY y0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one y0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[p7,p8,r3,r9,n0,hg,hw,high.eq,wax0]
   ·linarith only[p7,p8,r3,r9,n0,hg,hw,high.eq,wax0]
   ·linarith only[p9,r4,p6,p7,r9,r7,p4,p1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (115) with q5|q5
    ·rcases step53 i (0) with q6|q6
     ·linarith only[p7,r3,r9,n0,hg,high.eq,wax0,q5,q6]
     ·rcases step53 r (114) with q8|q8
      ·linarith only[p7,p8,r3,r9,n0,hg,high.eq,wax0,q8]
      ·rcases h.uCases with q7|⟨q7,t8,x1,x4,u2⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
        ·rcases step53 a (0) with y2|y2
         ·linarith only[p9,r0,r4,p6,r8,r7,p4,p1,un,av,high.eq,y0,wax0,wax1,q6,q8,y2]
         ·linarith only[p7,p8,r9,n0,hg,high.eq,wax0,q5,y2]
        ·linarith only[p7,p8,r9,n0,ya,hg,high.eq,wax0,q5,q9]
       ·linarith only[p7,p8,r9,n0,hg,high.eq,wax0,q5,x1]
    ·rcases h.vCases with q6|⟨q6,y1,t7,t3,u0,m4⟩
     ·rcases h.uCases with q8|⟨q8,y5,x0,m7,u1⟩
      ·rcases h.highCash64 high with ⟨q7,t8⟩|q7|⟨q7,t8,x1,x4⟩|⟨q7,t8,x1,x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (57) with q9|q9
        ·linarith only[p6,q5,q9]
        ·linarith only[p9,r0,r4,p6,r1,r9,n0,r7,p4,y0,wax0,wax1,q6,q8,q7,q9]
       ·rcases splitGap53 h.q.hp (by decide) (57) with q9|q9
        ·linarith only[p6,q5,q9]
        ·linarith only[p9,r0,r4,r1,r8,r7,p4,p1,high.eq,y0,wax0,wax1,q5,q6,q8,q7,q9]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
        ·linarith only[ay,t8,q9]
        ·rcases step53 r (116) with y2|y2
         ·linarith only[p9,r0,r4,p6,p7,r9,n0,r7,p4,p1,ya,hg,high.eq,wax0,wax1,q8,q9,y2]
         ·linarith only[p9,r0,r4,p6,r1,r9,n0,r7,p4,p1,y0,wax0,wax1,q6,q8,y2]
       ·linarith only[p6,p7,p8,r9,n0,hg,hw,high.eq,wax0,x1]
      ·linarith only[p9,r0,r4,p6,r1,p7,r9,n0,r7,p4,um,hg,high.eq,wax0,wax1,y5,x0]
     ·rcases step53 r (116) with q8|q8
      ·linarith only[hg,high.eq,wax0,y1,t3,q8]
      ·linarith only[p9,r0,r4,p6,r1,r8,r7,p4,p1,high.eq,y0,wax0,wax1,q6,y1,m4,q8]
   ·rcases step53 r (102) with q5|q5
    ·linarith only[p9,p6,p7,r9,r7,p4,p1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3,q5]
    ·rcases h.uCases with q6|⟨q6,y1,t7,t3,u0⟩
     ·rcases h.vCases with q8|⟨q8,y5,x0,m7,u1,u6⟩
      ·linarith only[p9,p6,r1,r9,n0,r7,p4,p1,y0,wax0,wax1,wax2,wax3,q5,q6,q8]
      ·linarith only[p9,p6,r1,r9,n0,r7,p4,p1,hg,high.eq,wax0,wax1,wax2,wax3,q6,q8,y5]
     ·linarith only[p9,p6,r1,p7,r9,n0,r7,p4,um,hg,high.eq,wax0,wax1,wax2,wax3,y1,t7]
   ·rcases splitGap53 h.q.hp (by decide) (44) with q5|q5
    ·linarith only[p9,r0,p6,p7,r9,n0,r7,p4,p1,un,av,hg,high.eq,wax0,wax1,wax2,q5]
    ·linarith only[p9,r0,p6,r1,r9,n0,r7,p4,p1,un,av,hg,high.eq,wax0,wax1,wax2,q5]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q5,t0⟩|⟨q5,t0,t9,w4⟩|⟨q5,t0,t9,w4⟩|⟨q5,t0,t9,w4,u4⟩|⟨q5,t0,t9,w4,u4⟩
     ·linarith only[p9,r0,r4,p6,p8,r8,r7,p3,uv,av,lm,high.eq,high.w2,y0,wax0,y7,t0]
     ·rcases step53 p (1013) with q6|q6
      ·linarith only[p9,r0,r4,p7,p8,r8,r7,ut,high.eq,y0,wax0,y7,q5,t0,t9,w4,q6]
      ·linarith only[p9,r0,r4,r8,r7,p1,un,av,lm,high.eq,high.w2,y0,wax0,y7,t9,w4,q6]
     ·rcases h.vCases with q6|⟨q6,y1,t7,t3,u0,m4⟩
      ·rcases step53 r (85) with q8|q8
       ·linarith only[p6,r3,hg,lm,t0,q6,q8]
       ·rcases splitGap53 h.q.hp (by decide) (42) with q7|q7
        ·linarith only[p6,q8,q7]
        ·linarith only[p9,r0,r4,p6,r1,r8,r7,ut,lm,high.w5,y0,wax0,y7,q5,w4,q6,q7]
      ·linarith only[p6,r1,high.w2,t9,q6,y1]
     ·linarith only[p9,r0,r4,p8,r8,r7,ut,ie,lm,high.eq,y0,wax0,y7,q5,t0,t9,w4]
     ·linarith only[p9,r0,r4,p8,r8,r7,ut,ie,lm,high.eq,y0,wax0,y7,q5,t0,t9,w4]
    ·rcases h.mains60 high with ⟨q5,t0⟩|⟨q5,t0,t9,w4⟩|⟨q5,t0,t9,w4⟩|⟨q5,t0,t9,w4,u4⟩|⟨q5,t0,t9,w4,u4⟩
     ·linarith only[p9,r0,r4,p6,p8,r8,r7,p3,uv,av,lm,high.eq,high.w2,y0,wax1,ge8,t0]
     ·linarith only[p9,r0,r4,p6,p7,r3,r8,r7,ut,high.eq,high.w2,y0,wax1,ge8,q5,t9,w4]
     ·linarith only[p9,r0,r4,p6,r1,r8,r7,p1,ut,uv,high.eq,high.w2,high.w5,y0,wax1,ge8,w4]
     ·linarith only[p9,r0,r4,p6,r8,r7,ut,ie,lm,high.eq,y0,wax1,ge8,q5,t0,t9,w4]
     ·linarith only[p9,r0,r4,p8,r8,r7,ut,ie,lm,high.eq,y0,wax1,ge8,q5,t0,t9,w4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 y0 with q5|⟨q5,t0⟩|q5
   ·linarith only[r0,r4,p6,r1,p7,r9,r7,p4,p1,ut,av,la,high.eq,y0,w9,y,q5]
   ·linarith only[r4,p6,r1,p7,r9,r7,p4,p1,ut,av,la,high.eq,y0,w9,y,q5,t0]
   ·linarith only[r0,r4,p6,p8,r8,r7,p1,p3,ut,av,lm,high.eq,high.w2,y0,w9,y,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 y0 with q5|⟨q5,t0,t9⟩|q5
   ·linarith only[r0,r4,p6,r1,p7,r9,r7,p4,p1,ut,av,la,high.eq,y0,w9,y,q5]
   ·rcases splitGap53 h.q.hp (by decide) (127) with q6|q6
    ·linarith only[p6,p7,p8,r3,lm,y0,q6]
    ·rcases h.vCases with q8|⟨q8,y5,x0,m7,u1,u6⟩
     ·rcases h.uCases with q7|⟨q7,t8,x1,x4,u2⟩
      ·rcases h.highCash64 high with ⟨q9,t6⟩|q9|⟨q9,t6,m5,w6⟩|⟨q9,t6,m5,w6⟩
       ·rcases splitGap53 h.modT (by decide) (0) with y2|y2
        ·linarith only[q7,q9,y2]
        ·linarith only[p6,r1,r9,n0,r7,p4,y0,w9,y,q5,t0,t9,q6,q8,q7,y2]
       ·rcases h.mains60 high with ⟨y2,w7⟩|⟨y2,w7,m9,m2⟩|⟨y2,w7,m9,m2⟩|⟨y2,w7,m9,m2,u9⟩|⟨y2,w7,m9,m2,u9⟩
        ·linarith only[r1,r9,n0,r7,p4,high.eq,y0,w9,y,q5,t0,t9,q6,q8,q7,q9,y2]
        ·rcases step53 r (256) with y3|y3
         ·linarith only[r1,p7,r8,r7,p4,p1,high.w2,y0,w9,y,q5,t0,t9,q6,q7,y3]
         ·linarith only[p6,r1,r8,r7,p4,p1,high.eq,y0,w9,y,q5,t0,t9,q8,q7,q9,y3]
        ·rcases step53 k (256) with y3|y3
         ·linarith only[p7,r9,n0,high.eq,y0,q5,q6,q9,w7,y3]
         ·linarith only[p6,r1,r8,r7,p4,p1,y0,w9,y,q5,t0,t9,q6,q8,q7,y3]
        ·linarith only[p7,ie,lm,high.eq,q9,w7]
        ·linarith only[p7,ie,lm,high.eq,q9,w7]
       ·linarith only[r1,r8,n0,r7,p4,p1,high.eq,y0,w9,y,q5,t0,t9,q8,q7,t6,m5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y2|y2
        ·linarith only[ay,t6,y2]
        ·rcases step53 k (256) with y3|y3
         ·rcases step53 i (0) with y8|y8
          ·linarith only[p7,r9,n0,high.eq,y0,q5,t6,y3,y8]
          ·linarith only[p6,r9,n0,r7,p4,p1,y0,w9,y,q5,t0,t9,q6,q8,q7,y8]
         ·linarith only[p6,r1,r8,r7,p4,p1,high.eq,y0,w9,y,q5,t0,t9,q8,q7,t6,y3]
      ·linarith only[p6,r1,p7,r9,n0,r7,p4,um,high.eq,y0,w9,y,q5,t0,t9,t8,x1]
     ·rcases splitGap53 h.q.hp (by decide) (128) with q7|q7
      ·linarith only[p6,p8,high.eq,high.w2,y0,q8,y5,q7]
      ·linarith only[r1,r8,r7,p1,p3,ie,high.eq,y0,w9,y,q5,t0,t9,q8,y5,u6,q7]
   ·linarith only[r0,r4,p6,p8,r8,r7,p1,p3,ut,av,lm,high.eq,high.w2,y0,w9,y,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[r0,r4,p6,r1,r9,r7,p4,p1,ut,av,cm,lm,la,high.eq,high.w2,w9,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitPointG128Skip63
section UnitLocalF128At1024x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalF128At1024x65

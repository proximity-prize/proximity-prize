import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F418_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def iB:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)
def iC:=m 4 (a (s v3 v4) v7)
def iD:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)
def iE:=m 4 (a (s v0 v1) v2)
def iF:=a (a (a (a (a (a (a (m 257319011253087488 (s v0 v1)) (m 257319011253087488 v1)) (m (-377127034153337600) v2)) (m 68575634832811364 v3)) (m 175014684848645276 (s v4 v5))) (m (-243590319681456640) v6)) (m (-40306468573463580) (s v7 v5))) (m 6236055000412442 v8)
def iG:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v17) v6)
def iH:=m 2 (k 128)
def iI:=m (-2) (k 128)
def iJ:=a (a iB (k 21)) (m 15 v16)
def iK:=a (a iB (k 31)) (m 15 v16)
def iL:=m 3 (k 128)
def iM:=m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def iN:=m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def iO:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)
def iP:=s (a (a (s (m 2 v4) v7) z1) v6) v17
def iQ:=m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 (s z1 v6))) v6) z1)
def iR:=m 2 v12
def iS:=s (s (s (a iG (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)
def iT:=s (a (m 3 v6) v2) (m 2 v0)
def iU:=m 20 (s (a (a v16 (m 3 (s z1 v6))) v6) (m 4 v7))
def iV:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def iW:=n (k 128)
def iX:=m 4 (k 128)
def iY:=m (-3) (k 128)
def iZ:=m (-6) (k 128)
def j0:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def j1:=s v0 (m 2 v1)
def j2:=m 5664054078596608 (a v9 (m 25 v10))
def j3:=s v4 v6
def j4:=s (a (a (s (m 2 v1) v2) z1) v3) v4
def fS:=L (k 2) v0
def fT:=L v0 z0
def h2:=L v1 z0
def hC:=L j1 (m 4 z0)
def fd:=L (m 4 v0) v1
def hQ:=L v1 (k 128)
def ff:=L (k 128) v0
def i6:=L v1 iH
def ib:=L v0 (a z1 (s v0 v1))
def ip:=L (a (k 5) z1) v0
def gI:=L (s v0 v1) (m 2 (k 2))
def gK:=L v1 iL
def gL:=L (m 4 (a z0 z1)) j1
def J:=L z0 v1
def gM:=L v0 (s v1 (m 2 v2))
def gR:=L (a (s v1 (m 2 v2)) z1) v0
def gS:=L (a j1 z1) v2
def gV:=L v2 j1
def g1:=E iE iW
def h1:=L iE iY
def h3:=L iE iI
def h5:=L z0 iE
def h7:=L iE iW
def d6:=L iE z0
def dy:=E iE iH
def dY:=L iL iE
def f5:=E iE (k 128)
def e2:=L iE (k 128)
def gg:=L iH iE
def fa:=L (m 5 (k 128)) iE
def fb:=L (m 7 (k 128)) iE
def hD:=L iE iH
def go:=E iE iL
def hE:=L iX iE
def fc:=L z0 (a (a v0 v1) v2)
def hF:=L (s v3 v4) (m 2 (k 31))
def bd:=L z0 v5
def hG:=L (a (a v4 v2) v5) z1
def hH:=L (m 4 (a (s v0 v3) v1)) iI
def e4:=L z0 v3
def hI:=L (s v4 v5) (m 2 (k 31))
def hJ:=L (a (a v5 v2) v3) z1
def hK:=L (m 4 (a (s v0 v4) v1)) iI
def hL:=L (a (a v4 v2) v3) z1
def hM:=L (s v5 v4) (m 2 (k 31))
def hN:=L (m 4 (a (s v0 v5) v1)) iI
def e:=L z0 v0
def hO:=L j4 (s (a (m 3 v3) v5) (m 2 v0))
def hP:=L v2 (s (a (m 2 v1) v0) (m 4 v5))
def fe:=L v3 z1
def gp:=E v5 z1
def gq:=E v4 z1
def hR:=L v0 (s (a (m 2 v1) v2) (m 4 v3))
def hS:=L (s (a (a (s (m 2 v1) v0) z1) v4) v5) (s (a (m 3 v4) v3) (m 2 v2))
def o:=L z0 v2
def hT:=L v4 z1
def hU:=E v3 z1
def hV:=E v0 z1
def hW:=L j4 (s (a (m 3 v3) v0) (m 2 v5))
def hX:=L v2 (s (a (m 2 v1) v5) (m 4 v0))
def fg:=L (a v1 v0) z1
def hY:=L v2 (k 170)
def hZ:=G (m 2 (s (m 3 v2) (m 2 v3))) (a (m 3 (s v4 v1)) v5)
def i0:=L z0 (s (a (s (m 2 v2) v6) v5) v4)
def i1:=E v3 iH
def i2:=E v6 (s (a (m 2 v3) v4) v2)
def b1:=L z0 v4
def i3:=L v0 (a v1 v2)
def i4:=L (s (m 2 v0) (m 2 v2)) v4
def i5:=L (a (a (s (m 8 v5) (m 4 v0)) v4) v3) (s (a (k 34) (m 31 v2)) z1)
def d:=L z0 v6
def fh:=L z0 v7
def i7:=L (a v2 v7) z1
def i8:=L (a (s (m 4 v7) (m 3 v2)) v6) (s (m 2 v5) v0)
def i9:=E (m 4 (a (s v5 v1) v0)) (k 128)
def gr:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def gs:=L v4 (a v5 v1)
def gu:=L (s (m 2 v4) (m 2 v1)) v7
def gv:=L (a (a (s (m 8 v3) (m 4 v4)) v7) v6) (s (a (k 34) (m 31 v1)) z1)
def ia:=E (m 4 (a (s v3 v5) v4)) iH
def ic:=L iL (m 4 (a (s v3 v5) v4))
def ie:=L (a v0 z1) v1
def ig:=E v1 (s (a (m 2 v2) v3) v0)
def ih:=L (a v5 v6) z1
def ii:=L (a (s (m 4 v6) (m 3 v5)) v4) (s (m 2 v7) v1)
def ij:=E (m 4 (a (s v7 v0) v1)) (m 0 (k 128))
def ik:=L (k 128) v2
def il:=L (a v2 v0) z1
def im:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 128))
def io:=L (a v4 z1) v5
def iq:=L (a (s (m 4 v0) (m 3 v2)) v6) (s (m 2 v3) v5)
def ir:=E v5 (s (a (m 2 v7) v1) v4)
def it:=L (k 128) v7
def iu:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v0) (m 4 v1)) v2) v3)) (m 15 v3)) (m 42 v4)) (k 31)) (m 15 v2)) (m 20 (s (a (a (s (m 2 v5) v1) z1) v3) v2))) (m 2 v6)
def iv:=L (a v4 v7) z1
def iw:=L z0 (s (a (s (m 2 v5) v1) v3) v2)
def ix:=L v6 (k 373)
def iy:=E v1 (s (a (m 2 v8) v2) v5)
def iz:=E v8 (k 128)
def iA:=L (s v5 v3) (m 2 (k 42))
def gJ:=E (m 4 (a (s v0 v5) v1)) (m 6 (k 128))
def i:=T (a (a (a (a (a (a iF j2) (m (-67354108137590848) v11)) (m 6825355986729767 v12)) (m 10185319065043167 v13)) (m 1467070342204794 v14)) (m 10076617143365895 v15)) z0
def eM:=E (a (s v3 v4) v7) z0
def I:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def c:=L z0 v8
def bf:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def q:=L z0 v9
def bX:=L (s v11 (m 2 v5)) (m 4 z0)
def A:=L z0 v12
def f:=L z0 v13
def bC:=L z0 v14
def bY:=L z0 v15
def b:=L z0 v10
def fU:=L v6 v4
def j:=L (s v11 (k 2)) v10
def cj:=L (m 4 (a z0 z1)) (s v11 (m 2 v5))
def dr:=L (m 0 (k 128)) v15
def b7:=L (k 128) v12
def br:=L (a (a v6 v0) v2) z1
def cw:=L z0 (a (a v3 v7) v0)
def cP:=L v5 (a v3 v0)
def bo:=L (a v2 v5) z1
def l:=L iW v13
def U:=L iW v14
def M:=L iI v15
def cQ:=L (m 2 v2) (a v3 v0)
def dM:=L iC iW
def r:=L iI v14
def bS:=L v6 z1
def b8:=L (m 2 v5) v11
def fV:=L (n v0) v3
def h:=L v11 z0
def bL:=L v2 z0
def cx:=L (a iZ (m 1 iC)) v15
def fW:=L iC (m 128 (n (k 3)))
def N:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def ds:=L (m 2 (a (k 31) z1)) j3
def fX:=L (m 128 (a (n (k 3)) z1)) iC
def dt:=E v2 z1
def eN:=L iC iI
def gN:=L v2 (a v3 v7)
def gO:=L iC iY
def gP:=L (m (-4) (k 128)) v15
def gQ:=E iC iI
def d3:=L (a (s iO (m 18 v11)) (m 10 v5)) v9
def bF:=L v7 (a v4 v0)
def cy:=L (s (m 2 v7) (m 2 v0)) v16
def dN:=L (k 2) v11
def du:=L (s (a (a (s iO (m 4 v11)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def dv:=L (a v2 (m 3 v5)) v16
def b9:=L iY v15
def V:=E iC (k 128)
def bl:=L (a v0 v2) z1
def cb:=L (s (a (s iO (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bu:=L v16 (a (a (m 2 v4) v0) z1)
def fY:=L v3 (s v16 (m 2 v7))
def fZ:=L (s iD (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def dO:=L (a v4 (m 2 v7)) (m 2 v16)
def bT:=L v16 z1
def eO:=L z0 (a iJ j0)
def gT:=L z0 (a iJ iU)
def dP:=L z0 (a iJ iV)
def gU:=L z0 (a iJ iQ)
def dQ:=L z0 (a (m 6 iJ) iM)
def dR:=L z0 (a (m 12 iJ) iN)
def cz:=L (s iD (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def eP:=L z0 (a iK j0)
def eQ:=L z0 (a iK iV)
def eR:=L z0 (a iK iQ)
def eS:=L z0 (a (m 6 iK) iM)
def eT:=L z0 (a (m 12 iK) iN)
def eU:=L (k 2) v4
def eV:=E v16 z1
def gW:=L v16 (m 2 v4)
def g0:=L (s iD (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def d4:=L (s iD (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def gX:=L z0 (a iK iU)
def cR:=L (s iD (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cc:=L iZ v15
def bU:=E iC iH
def eW:=L iL iC
def gY:=L z1 (a v3 v0)
def gZ:=L z1 v5
def g:=T (a (a (a (a (a (a (a (a iF (m 377127034153337600 v6)) j2) (m (-67354108137590848) v11)) (m (-105602190146982420) v12)) (m 6825355986729767 v13)) (m 10185319065043167 v14)) (m 1467070342204794 v15)) (m 10076617143365895 v16)) z0
def cS:=L (s iR v0) v4
def B:=L (a v0 v2) v6
def g2:=L (a iZ (m 1 iC)) v16
def eX:=L iC z0
def bs:=L iZ v16
def h0:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def bt:=E v3 (s v4 v7)
def bj:=E v12 (k 128)
def eY:=L v3 (k 21)
def g3:=L (k 128) v15
def dS:=L iH v14
def bE:=L (m 0 (k 128)) v16
def b6:=L (s v12 (k 128)) v8
def g4:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def eZ:=L iL v15
def dT:=L (m 6 (k 128)) v16
def f0:=L iX v14
def g5:=L (m 2 v5) (a v4 v0)
def f1:=L (m 2 v2) v4
def g6:=L v3 (k 83)
def dU:=L (a (k 89) z1) v4
def f2:=L v5 z0
def ck:=E iC (m 5 (k 128))
def g7:=L (a (k 83) z1) v3
def h4:=L (a (k 91) z1) v4
def cA:=L (a iR v17) (a v7 v4)
def bk:=L (a v2 (m 3 v5)) v17
def cT:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v17) v6) v9
def dw:=L v7 v4
def f3:=L (a (k 128) v6) v4
def g8:=L (m 5 (k 128)) iC
def cU:=L (m 7 (k 128)) iC
def cd:=L (s (m 4 v12) (m 2 (a v4 v0))) v17
def h6:=L v17 (k 128)
def d5:=L iW v15
def g9:=L (m (-4) (k 128)) v16
def cl:=L (s v17 (k 128)) v14
def h8:=L v17 iH
def ce:=L (s v17 iH) v15
def dV:=L v17 (s (m 4 v12) (k 128))
def dx:=L v5 z1
def ga:=L j3 (m 2 (k 31))
def h9:=L (a (k 21) z1) v3
def gb:=L v17 iL
def ha:=L (a v4 z1) v7
def bO:=L z0 v17
def ba:=E v7 (s (a iR v17) v4)
def cm:=L iY v16
def hb:=E iC iL
def bP:=L iI v16
def hc:=E iC iX
def gc:=L v4 (k 89)
def gd:=E v17 z1
def hd:=L (k 3) v17
def he:=L v4 (k 91)
def dW:=L (a (s iG (m 18 v11)) (m 10 v5)) v9
def bG:=G (m 2 (s (m 3 v4) iR)) (a (m 3 (s v17 v0)) v6)
def dX:=L (s (a (a (s iG (m 4 v11)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def cf:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cB:=E iC (m 6 (k 128))
def f4:=L iT iP
def hf:=L j3 (m 2 (k 42))
def hg:=L (a (k 373) z1) v9
def d7:=L (s iS (m 20 iP)) (m 2 v9)
def hh:=L v9 (k 399)
def dz:=L z0 (s (a (s (m 2 v4) v7) v6) v17)
def gf:=L (m 2 (a (k 42) z1)) j3
def hi:=L (a (k 399) z1) v9
def dZ:=L (s iS (m 20 iT)) (m 2 v9)
def e0:=L (k 2) iT
def cC:=L (s (s (a iG (m 35 v6)) (k 25)) (m 21 v0)) v9
def cD:=L iP z0
def dA:=L (m 8 (k 128)) iC
def cE:=E v8 v12
def hj:=L iC (m 9 (k 128))
def cF:=E v12 iH
def hk:=E iC (m 10 (k 128))
def d8:=L (m 11 (k 128)) iC
def hl:=L (a (k 170) z1) v4
def hm:=L j3 (m 2 (k 85))
def hn:=L (m 2 (a (k 85) z1)) j3
def f6:=L iR (m 3 v8)
def ho:=L iC (m 15 (k 128))
def e1:=E v12 iL
def hp:=E iC (m 16 (k 128))
def hq:=L (m 17 (k 128)) iC
def hr:=L iX v8
def hs:=L iX v12
def dB:=L (m 4 (s (s (a v17 iR) v7) v4)) v18
def ht:=L v18 (k 128)
def e3:=L (s v18 (k 128)) v14
def hu:=L v18 iH
def f7:=L (s v18 iH) v15
def hv:=L v18 iL
def hw:=L (m 2 (a (k 2) z1)) (s v17 v18)
def hx:=L (s v17 v18) v17
def gh:=L (a iI (m 2 v18)) v16
def gi:=L (s (m 4 v12) (m 2 (a v4 v0))) v18
def d9:=L iH v12
def gj:=L (m 4 v12) v14
def f8:=L z0 v18
def hy:=L (m 4 (s (s (a v18 iR) v7) v4)) v17
def f9:=L (a v2 (m 3 v5)) v18
def gk:=L (a iI (m 2 v17)) v16
def hz:=L (m 4 v12) v17
def gl:=L (a iI (m 2 v19)) v16
def hA:=L (m 4 (s (s (a v17 iR) v7) v4)) v19
def gm:=L (m 4 (s (s (a v18 iR) v7) v4)) v19
def hB:=L (s v19 iH) v15
def gn:=L (s v19 (k 128)) v14
def t:Int:=0xfa2e0cbd2a86e
def w:Int:=0x48bee01529f175
def x:Int:=0x6b65e3c41a9315
def y:Int:=0x6c8e7b2e63429d
def z:Int:=0x4276fa194c534e
def D:Int:=0x2cdde9d0d1cf0c0
def W:Int:=0x182d3b237eda980
def b0:Int:=0x23cca1415e3107
def b2:Int:=0x242f7e64cbc0df
def b3:Int:=0x5364aee9b8d7a
def b4:Int:=6236055000412442
def b5:Int:=6825355986729767
def bb:Int:=0x3c5e481207b200
def bc:Int:=0x5e53509c2c06200
def be:Int:=0xef4a3459b45040
def bg:Int:=0x59bbd3a1a39e180
def bh:Int:=0x1de9468b368a080
def bi:Int:=5664054078596608
def bm:Int:=0x1f711adeb957600
def bn:Int:=0x4ac7305c0859140
def bp:Int:=0x317566cb5a37140
def bq:Int:=0x649d22c8b77e00
def bv:Int:=0x6ec64b7f7f3582
def bw:Int:=0x71e90ec52278b00
def bx:Int:=0x793e202345e7c3
def bz:Int:=0xb2ff2646d6f523
def bA:Int:=0xb4ed77f7fac45b
def bB:Int:=7335351711023970
def bD:Int:=0x4e43bcd2343f380
def bH:Int:=0x3400e6965eced80
def bI:Int:=74247243827324352
def bJ:Int:=0x80048771bc35c80
def bK:Int:=78067675489215616
def bM:=-0xa1856e1554b759
def bN:Int:=0xa0fb6adabf300
def bQ:Int:=0x9d3586599eb4e00
def bR:Int:=0xeacb36769cbda80
def bV:Int:=0xc02ccb9756b7e80
def bW:Int:=84960811178949120
def bZ:Int:=0xe0559114190b3c0
def ca:Int:=0xfff31d7bc51f4ee
def cg:Int:=0x2ac3dcd87ca2d4
def ch:Int:=0x94416abe8d89d00
def ci:Int:=90516668002851587
def cn:=-0x1e4904a3ffe260b
def co:=-0x3279b266aa794bd
def cp:Int:=0x16bba6069d1b749
def cq:Int:=0x218fd72d484df69
def cr:Int:=0x31267b29a24a00b
def cs:Int:=0x32e33fba8adc680
def ct:Int:=0x4e2e63fb1d4a26
def cu:Int:=0x8460ee5daf4a00
def cv:Int:=0xc510cc0c981480
def cG:Int:=0x123e0a79c2d5e880
def cH:Int:=0x15eea2644783a200
def cI:Int:=0x1ceddbcbb6be200
def cJ:Int:=0x1da6aef2e91b900
def cK:Int:=0x24f326425c83d80
def cL:Int:=0x28a915b751ddf80
def cM:Int:=0x526e55fd965bcc0
def cN:Int:=0x58f40cd8bb52b00
def cO:Int:=0x6e942af203cfb9c
def cV:Int:=0x11af9f1d48412600
def cW:Int:=0x21ec867e7f04d11
def cX:Int:=0x2ee8a26377f94a
def cY:Int:=0x958e60b810b2280
def cZ:Int:=0xda3ca03f7dd45f
def d0:Int:=90689554290293055
def d1:Int:=91667871585388503
def d2:Int:=93540825006186630
def da:=-0x31267b29a24a00b
def db:=-0x71e90ec52278b00
def dc:Int:=0x17eaa38b316c200
def dd:Int:=0x291ec5c2587a700
def de:Int:=0x309d0ddf4b23a80
def df:Int:=0x31bebed64ecc100
def dg:Int:=0x40c6d1b53c78180
def dh:Int:=0x507db56d5f980
def di:Int:=0x53bd30a19e80300
def dj:Int:=0x9d79bf2eeaa9fc4
def dk:Int:=0xa243850c202de00
def dl:Int:=0xab68ad50b15c700
def dm:Int:=0xc169d91bf6d4c0
def dn:Int:=0xf74b01f8c313640
def dp:Int:=6893135689733504
def dq:Int:=99366135146569978
def dC:Int:=0x11569a155e2c3680
def dD:Int:=0x140045e15666f400
def dE:Int:=0x1d255324aa90b75
def dF:Int:=0x38f48762913c580
def dG:Int:=0x4c1fdd908aa880
def dH:Int:=0x652726034d0559
def dI:Int:=0x7e6e6ef4e66780
def dJ:Int:=0xa75a9ee5c5da080
def dK:Int:=0xc764ee4be4f9ea
def dL:Int:=0xf12f528debe4424
def e5:Int:=0x10d337ae4eada480
def e6:Int:=0x16d71c3cbaf5816
def e7:Int:=0x1d201f01928e3eca
def e8:Int:=0x2286ad7858ae2e4
def e9:Int:=0x22d2969a4e0f8980
def ea:Int:=0x23dfeefc4dcb6c0
def eb:Int:=0x24c0df7c95ca580
def ec:Int:=0x261cdea365ba980
def ed:Int:=0x2a8030c9cd5a48
def ee:Int:=0x2b0ab1a92142380
def ef:Int:=0x30fa8a7059ab00
def eg:Int:=0x34ea2d5a3fa6380
def eh:Int:=0x361681aeb564a00
def ei:Int:=0x3a596cf72d62340
def ej:Int:=0x3b6e8a8da661a9c0
def ek:Int:=0x3bd28d166d14100
def el:Int:=0x3da0ed802593e00
def em:Int:=0x3e9c583fa55fc80
def en:Int:=0x4230eeb9c5822ee
def eo:Int:=0x4db5f60d6076c80
def ep:Int:=0x54112c0a052b2c0
def er:Int:=0x556ecb13d9da840
def es:Int:=0x56c99363243a600
def et:Int:=0x5a8d6c1b0b8b00
def eu:Int:=0x6b2235d13f7e5c0
def ev:Int:=0x77a51a2cda2820
def ew:Int:=0x7c0e68291ff3c0
def ey:Int:=0x8699bd72756d240
def ez:Int:=0x8f660e867dc6400
def eA:Int:=0x98738880960a580
def eB:Int:=0x99a03889b6c4b00
def eC:Int:=0x9a82a556e016300
def eD:Int:=0xab0f7361f28b5
def eE:Int:=0xc93a45916efc00
def eF:Int:=0xd3b8ebd77a64f40
def eG:Int:=0xe45f98b19ff980
def eH:Int:=5029266181478328
def eI:Int:=708006759824576
def eJ:Int:=84363355998117168
def eK:Int:=8496081117894912
def eL:Int:=96422106164622912
def fi:=-0x155bb2c4f676a100
def fj:=-0xf3a12d3274e564
def fk:Int:=0x119939d7bf9d1000
def fl:Int:=0x14bbc80d60b6f2d4
def fm:Int:=0x19b50f7701a7f00
def fo:Int:=0x1d7a0930cdc1ea00
def fp:Int:=0x20f5a94cbc44380
def fq:Int:=0x249f5f819d3e600
def fr:Int:=0x25b950988ac25fd
def fs:Int:=0x26401c3bdfac30
def ft:Int:=0x2746aa07d29e60
def fu:Int:=0x2c9285fca40f900
def fv:Int:=0x2d11ba11eba786
def fw:Int:=0x2e832d51546ee40
def fx:Int:=0x305a7646fdb5300
def fy:Int:=0x324cf4f1a1b21fd
def fz:Int:=0x3922e4703b1ed00
def fA:Int:=0x477312024816c83
def fB:Int:=0x5999129188e7f83
def fC:Int:=0x5adb0debffa7221
def fD:Int:=0x5d59430d7d01380
def fE:Int:=0x62e0fbe634cca80
def fF:Int:=0x65d982fef776880
def fG:Int:=0x6e429e75c15f080
def fH:Int:=0x6f51552ccb22f7
def fI:Int:=0x83e3bcc8f092e0
def fJ:Int:=0x96ebb42d133d00
def fK:Int:=0x9b55fab30da14ee
def fL:Int:=0xa48b66ea3d7d280
def fM:Int:=0xb0827c9a0eb07d
def fN:Int:=0xb9996ca67ead80
def fO:Int:=0xc0e75287c12d0
def fP:Int:=0xc4a1e9f566967d
def fQ:Int:=0xd6cbc78835262a
def fR:Int:=5936942054445984
def gw:=-0x159954a45fb55dd8
def gx:=-0x2d33f37408e37cd3
def gy:=-0x32459a3e4602f0d
def gz:=-0x3cfe9557b5f612b
def gA:=-0x3e9c583fa55fc80
def gB:=-0x4276fa194c534e
def gC:=-0x4feacded7cc779
def gD:=-0x6ec64b7f7f3582
def gE:=-0x75808fa9fbc311e
def gF:=-0x7ef1d0ba16d20a1
def gG:=-0x976d1733ff6be37
def gH:=-0xc764ee4be4f9ea
@[reducible] def c0:List FQ.C:=[p [fS,fT] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fS,h2,hC] [1,2,1],p [fd,hQ,ff] [1,1,4],p [fd,i6,ff] [1,1,4],p [ib,ip,gI] [1,1,1],p [fd,gK,ff] [1,1,4],p [gL,J,fT] [1,2,1]]
@[reducible] def c2:List FQ.C:=[p [gM,gR] [1,1],p [gS,gV] [1,1],p [g1,h1] [-1,1],p [g1,h3] [-1,1],p [h5,h7] [1,1],p [d6,dy] [1,-1],p [d6,dY] [1,1],p [f5,d6] [-1,1],p [f5,dy] [1,-1],p [f5,dY] [1,1],p [e2,gg] [1,1],p [d6,gg] [1,1],p [dy,dY] [1,1],p [e2,dY] [1,1],p [d6,fa] [1,1],p [e2,fa] [1,1],p [dy,fa] [1,1],p [d6,fb] [1,1],p [e2,fb] [1,1],p [dy,fb] [1,1],p [hD,go] [1,-1],p [go,hE] [1,1]]
@[reducible] def c3:List FQ.C:=[p [fc,hF,bd,hG,hH] [4,4,4,4,1],p [fc,e4,hI,hJ,hK] [4,4,4,4,1],p [fc,e4,hL,hM,hN] [4,4,4,4,1],p [e,hO,hP,fe,gp,gq] [1,1,1,2,-3,1],p [hR,hS,o,hT,hU,gp] [1,1,1,2,-3,1],p [hV,hW,bd,fe,hX,gq] [-3,1,1,2,1,1]]
@[reducible] def c4:List FQ.C:=[p [e,fg,hY,hZ,i0,i1,i2,b1] [3,3,9,1,1,-6,-1,5]]
@[reducible] def c5:List FQ.C:=[p [i3,e4,i4,i5,d,fh,i7,i8,i9] [4,1,1,1,2,51,43,2,-1],p [gr,gs,d,gu,gv,o,e,fg,ia] [2,4,1,1,1,2,51,43,-1],p [gr,gs,d,gu,gv,o,e,fg,ic] [2,4,1,1,1,2,51,43,1],p [ie,ig,b1,ih,d,ii,e4,ij,ik] [5,-1,2,6,14,2,1,1,2],p [e,J,il,im,d,io,iq,ir,it] [14,1,6,1,2,5,2,-1,2]]
@[reducible] def c6:List FQ.C:=[p [iu,fh,iv,iw,ix,iy,iz,fe,iA,gJ] [1,42,42,15,2,25,50,20,5,-10]]
@[reducible] def c7:List FQ.C:=[p [i,eM,e,I,o,c,bf,q,bX,A,f,bC,bY,b] [1,fj,fp,W,0x186fd2bbcc49100,b4,bh,bi,be,b5,b2,b3,b0,bm],p [i,eM,fU,I,bf,c,e,q,j,bd,A,f,bC,bY,cj] [1,fj,0xc37e95de624880,W,79681413670393856,b4,fp,bi,bm,0x26726301a665b00,b5,b2,b3,b0,bI],p [i,eM,bd,e,I,c,fU,bf,q,j,f,bC,dr,b,b7] [1,fj,0x57973cf6a40f80,fp,W,b4,0xc37e95de624880,79681413670393856,bi,be,b2,b3,b0,bI,b5],p [i,b7,br,cw,c,e,cP,q,bo,j,l,U,M,cQ,b,dM] [3,w,dk,bg,z,dl,de,bb,dd,D,y,t,x,dc,bp,dE],p [i,b7,br,cw,c,e,cP,q,bo,j,l,r,dr,cQ,b,dM] [3,w,dk,bg,z,dl,de,bb,dd,D,y,t,x,dc,bp,dE],p [i,bS,b7,b8,c,e,fV,q,h,bL,cw,l,r,cx,b,fW] [1,eh,b5,be,b4,0x30c62c185ba300,W,bi,bh,di,bh,b2,b3,b0,bm,ev],p [i,h,b7,bL,c,J,N,e,q,b8,ds,l,r,cx,bS,b,fX] [3,bg,w,eC,z,W,W,fE,bb,D,bw,y,t,x,fx,bc,0x60b4ec8dfb6a60],p [i,bL,bS,b7,c,e,cj,q,j,cw,l,r,cx,fV,bd,fW] [1,di,eh,b5,b4,0x30c62c185ba300,bI,bi,bm,bh,b2,b3,b0,W,ef,ev],p [i,cj,bd,b7,bL,c,J,N,e,q,j,ds,l,r,cx,bS,fX] [3,bp,0x92ef9f510d0100,w,eC,z,W,W,fE,bb,bc,bw,y,t,x,fx,0x60b4ec8dfb6a60],p [i,fh,br,b7,e,c,J,N,q,bo,h,l,r,cx,dt,b,eN] [1,dF,eh,b5,0x1e17a398e06c800,b4,0x1b0b40d75ab2500,0x1b0b40d75ab2500,bi,bh,be,b2,b3,b0,-0x6c6f9af5b837b80,bm,ev],p [i,bo,br,b7,e,c,cQ,gN,q,dt,h,l,r,cx,b,eN] [1,bh,eh,b5,0x570c2afb71a8d80,b4,W,bh,bi,-0x4e86546a81adb00,be,b2,b3,b0,bm,ev],p [i,br,cw,c,e,cP,q,bo,j,A,l,r,cx,cQ,b,gO] [3,dk,bg,z,dl,de,bb,dd,D,w,y,t,x,dc,bp,0x166ef4e868e7860],p [i,br,cw,c,e,cP,q,bo,j,A,l,r,gP,cQ,gQ,b] [3,dk,bg,z,dl,de,bb,dd,D,w,y,t,x,dc,dE,bp],p [i,br,cw,c,e,cP,q,bo,j,A,l,U,M,cQ,dM,b] [3,dk,bg,z,dl,de,bb,dd,D,w,y,t,x,dc,dE,bp],p [i,b7,br,cw,c,e,cP,q,bo,j,l,r,dr,cQ,dM,b] [3,w,dk,bg,z,dl,de,bb,dd,D,y,t,x,dc,dE,bp]]
@[reducible] def c8:List FQ.C:=[p [i,d3,bF,b1,cy,dN,c,j,I,du,o,dv,A,l,r,b9,V] [3,eH,eA,bK,dp,eJ,z,bc,ez,ed,eg,bK,w,y,t,x,da],p [i,b7,bF,b1,cy,dN,c,j,I,du,o,dv,d3,l,r,dr,V] [3,w,eA,bK,dp,eJ,z,bc,ez,ed,eg,bK,eH,y,t,x,da],p [i,d3,bF,br,cy,b1,c,I,bl,j,A,l,r,b9,bf,cb,V] [9,fI,0x22a79c6c967cc110,0xf108fcf30159470,0x38986390e736e00,0x3ea0214f722d4a0,dK,0x6a076c8e35c0370,0x71c9bab7d1297f0,cV,cZ,d1,cX,d0,0x5d629273aa3f3e0,4617621597902432,gF],p [i,cb,bu,br,bf,h,c,fY,bd,d,A,l,r,b9,e,b,V] [3,bi,0x812014fb63c6a80,0x9335c4b81de2e00,bH,D,z,0x93fd8b81062e480,eG,0x2b3cf86ee7fbb80,w,y,t,x,0x4887b16a7c8fc80,bc,gz],p [i,fZ,bf,o,I,c,bF,dO,h,bd,A,l,r,b9,bT,b,V] [1,bN,0x1a607a107ca8640,0x5925c3629e1700,0x18911e87f3004c0,b4,0x1f4fcf1292a0240,0x3039d4a1f04b40,be,0x16d7ad95c2c6c00,b5,b2,b3,b0,cv,bm,bM],p [i,eO,I,bl,c,bF,b1,d,h,b8,A,l,r,b9,bu,b,V] [1,bN,0x29ffe41cf5f7540,cv,b4,89654457785854016,dG,87160300261777728,bh,be,b5,b2,b3,b0,bq,bm,bM],p [i,gT,bd,bl,c,bf,bu,dP,h,I,A,l,r,b9,d,b,V] [5,0x310129fb726320,0x924cde31c94c780,0x53cb49a08a800,bv,0x93ed9f74ecff500,0x5cb28f590853480,366581513804768,bn,0x3d41747a4efbe80,bx,bA,bB,bz,0x2111dc21dd0a380,bQ,co],p [i,gU,bl,o,bf,h,c,I,d,dO,b8,A,l,r,b9,b,V] [1,bN,cv,0x1e770d500a52780,dI,99120946375440640,b4,ee,0x1c4c31c8739b700,fJ,0x70dbc564cde8c0,b5,b2,b3,b0,bm,bM],p [i,dQ,bl,bd,c,d,I,o,bf,h,A,l,r,b9,bu,b,V] [3,dh,cK,eG,z,0x3ee235bd72aec00,fG,fG,bH,D,w,y,t,x,eE,bc,cn],p [i,dR,h,bu,I,o,c,d,bd,bl,A,l,r,b9,bf,b,V] [3,eI,D,bq,0x7ad642ced84ec80,0x8769e727ef3e880,z,0x4b75da16899e800,eG,cK,w,y,t,x,bH,bc,cn],p [i,cz,b1,d,I,c,bf,eP,h,o,A,l,r,b9,bT,b,V] [5,fO,0x482d44690208640,0xb0e403e9a515130,0xf9407f1f65f3280,bv,bn,fs,bn,0xb58d4883ec804c0,bx,bA,bB,bz,fw,bQ,co],p [i,eO,o,d,b1,I,c,bu,h,b8,A,l,r,b9,bl,b,V] [1,bN,0x27d088239b65080,0x2742c15ec79c980,dG,0x3de8282ec3a9d80,b4,bq,bh,be,b5,b2,b3,b0,cv,bm,bM],p [i,cz,eQ,d,b1,c,bf,I,h,o,A,l,r,b9,bT,b,V] [5,fO,fs,0x21739a091e4f5f0,0x77fd67b3d99fa00,bv,bn,eB,bn,ec,bx,bA,bB,bz,fw,bQ,co],p [i,bu,dP,b1,bl,c,o,I,h,b8,A,l,r,b9,d,b,V] [1,bq,bN,bK,cv,b4,9387293213809792,eb,bh,be,b5,b2,b3,b0,dp,bm,bM],p [i,cz,eR,d,c,bf,b1,I,h,b8,A,l,r,b9,bl,b,V] [1,dh,dh,9279556681074368,b4,9466488589586624,96921457292612032,eb,0x1bcf2b011c18fc0,0xcda87bb80d3f80,b5,b2,b3,b0,0x6073a943e09680,bm,bM],p [i,eS,b1,d,I,c,bf,cz,h,o,A,l,r,b9,bT,b,V] [65,0x4c803877bf5860,0x5e80e20d73583e40,0x1771aa658fc8ac80,0x76d82986898ce780,0x5a011d57975b79a,0x3cc1d74ac6c86040,0xc2fc0f4a2ca0c0,0x3cc1d74ac6c86040,0x13036c120cc1cc80,0x62827a1ca8cc4e7,0x9300f1797bbf89f,95359572243311610,0x916f4f198ea72c7,0x22cd929d6720a580,0x7fbb7d28d0f2f600,-0x2902e0f36a828d99],p [i,dQ,I,bl,c,o,bu,d,h,b8,A,l,r,b9,b1,b,V] [3,dh,fG,cK,z,0x640d14903c1580,eE,0xae14f2713dfe80,bg,D,w,y,t,x,bH,bc,cn],p [i,eT,b1,cz,d,c,bf,I,h,o,A,l,r,b9,bT,b,V] [5,769038508770088,0x7128d06003f7bc0,4931673091250464,0x1fbe743428e5660,bv,bn,eB,bn,ec,bx,bA,bB,bz,0x27ae95fd7ec7000,bQ,co],p [i,dR,d,bu,I,c,o,bl,h,b8,A,l,r,b9,b1,b,V] [3,eI,0x1774f3802acfa80,bq,0x7ad642ced84ec80,z,0x1f6819fb31a0d80,cK,bg,D,w,y,t,x,bH,bc,cn],p [i,cz,eU,br,I,c,e,b8,bo,h,A,l,r,b9,eV,b,V] [1,bN,0x43a433967b59480,0x275801ce07bdd80,fN,b4,0x3a780febf793f00,0x45ba2a637ceb00,95455287048063616,86980572751149888,b5,b2,b3,b0,bW,bm,bM],p [i,cz,gW,br,I,c,e,h,bd,bS,A,l,r,b9,bf,b,V] [1,bN,bW,0xb775f66196700,fN,b4,89359789344606336,be,bh,0x8b7454c6f9d600,b5,b2,b3,b0,bh,bm,bM],p [i,g0,bl,h,I,c,dO,br,o,b8,A,l,r,b9,b1,b,V] [1,bN,0x46a25d17b1ad00,bh,ee,b4,fJ,dI,0xea93f716d85880,be,b5,b2,b3,b0,dI,bm,bM],p [i,d4,h,bf,d,c,bF,eP,b1,I,A,l,r,b9,bT,b,V] [5,0x6073a943e0968,bn,bn,0x6ad639054415428,bv,0x66143217ea91c90,0x2c4756d01db598,0x482d44690208640,0xa23e5f7a1678e30,bx,bA,bB,bz,0x39d0bb2748c0870,bQ,co],p [i,bu,eO,br,o,d,c,b1,h,b8,A,l,r,b9,I,b,V] [1,bq,bN,cv,0x27d088239b65080,0x3393ce1f911de00,b4,dG,bh,be,b5,b2,b3,b0,0x3de8282ec3a9d80,bm,bM],p [i,eQ,I,gX,d,c,b1,bf,h,o,A,l,r,b9,bT,b,V] [5,fs,eB,fO,0x344a3118602cc40,bv,0x77fd67b3d99fa00,bn,bn,ec,bx,bA,bB,bz,fw,bQ,co],p [i,dP,I,b1,d,c,bu,bf,h,o,A,l,r,b9,bl,b,V] [1,bN,eb,0x260feec8455440,bI,b4,bq,be,be,0x1ffee1a38d1fd00,b5,b2,b3,b0,cv,bm,bM],p [i,d4,eR,d,o,c,I,b1,h,b8,A,l,r,b9,bl,b,V] [11,eK,0x507db56d5f9800,0x78982b759c0cb80,0x68ad564ecd85f80,0xf3b43fb217dc1e,0x1c6982bbecb70c80,0xbeadf8275ba1180,0x1490607fb57ee580,0xa48303fdabf72c0,75078915854027437,0x18e0a6e54c14995,0x39553840af143e,0x189caedcf0c1b4d,0x749e15c30626780,0x159dc2791f6c1200,-0x6f0bbbaeaa3e0d3],p [i,eS,b1,d,I,c,bf,d4,h,o,A,l,r,b9,bT,b,V] [125,0xb11d5b4076d660,0xc3cc7daa4ae19940,0x3ea94f37d7ea3f80,0xe2340d36244a9380,0xad15d5f736c39b2,0x74d73b8fcd0b2f40,0xc2fc0f4a2ca0c0,0x74d73b8fcd0b2f40,0x1fe0859d3c620e80,0xbd7112371d3a20b,0x11ab30b7377d2ce3,0x28b829681f41492,0x117aeabceafdf06b,0x589b5b094083bb00,0xf5a3a1ec07fa9e00,-0x4ede26c06a5d8675],p [i,dQ,b1,bF,bl,c,I,bu,h,b8,A,l,r,b9,d,b,V] [3,dh,bH,0x32068a481e0ac0,cK,z,eu,eE,bg,D,w,y,t,x,ew,bc,cn],p [i,eT,b1,d,I,c,bf,d4,h,o,A,l,r,b9,bT,b,V] [5,958718243048952,0x7b448131c1d9ec0,0x2e10595d4b3b2a0,eB,bv,bn,0x96f2d908f1760,bn,ec,bx,bA,bB,bz,0x37afc3499617cc0,bQ,co],p [i,dR,b1,bF,I,c,bu,bl,h,b8,A,l,r,b9,d,b,V] [3,eI,bH,0xfb40cfd98d06c0,eu,z,bq,cK,bg,D,w,y,t,x,ew,bc,cn],p [i,d4,cb,br,e,c,eU,d,bo,h,A,l,r,b9,eV,b,V] [75,0x24ff62e0418b920,0x6c6d8f3e2fa540,0xfc5159490751db80,0x17fa2b780d914e300,0x67d9e6c7874229e,0x1b6866e443a018800,0xc75cc1860740560,0x8c357aac8fa70580,0x461abd5647d382c0,0x71aa3e21118946d,0xa99ea0787b18155,0x186e7f3e79272be,0xa7cf33e26985d0d,0xb2a282fca2ef2b40,0x93622df404c99200,gx]]
@[reducible] def c9:List FQ.C:=[p [i,cR,h,bf,bF,c,bT,eP,b1,d,A,l,r,b9,I,b,V] [15,6787192147420576,bZ,bZ,0x126ef0871cb63b80,d2,0xb8bfbf4bce93380,0x7ecec9dc1b1760,0xf6abf2203c48340,0x12bc9d1b236ff720,cp,cW,ct,cq,0x1e2f699d19ca4c80,fo,gG],p [i,cR,eQ,b1,d,c,bf,I,h,o,A,l,r,b9,bT,b,V] [15,6787192147420576,0x7ecec9dc1b1760,0x1952e6e735e256c0,0x7731652a9ccb820,d2,bZ,0x1cce0a99d244e100,bZ,0x72569bea312fc80,cp,cW,ct,cq,0xb8bfbf4bce93380,fo,gG],p [i,dP,d,b1,bu,c,bf,I,h,o,A,l,r,b9,bl,b,V] [1,bN,bI,0x260feec8455440,bq,b4,be,eb,be,0x1ffee1a38d1fd00,b5,b2,b3,b0,cv,bm,bM],p [i,cR,eR,d,bF,c,I,bl,h,b8,A,l,r,b9,b1,b,V] [5,0xf17920481ec80,9912094637544064,0x16e10cf57ad1dc0,0x24a71e9b91cdd40,bv,0xb28e59b2147d440,0x3d953fc3ef86680,cY,bn,bx,bA,bB,bz,0x56ac2afa9e03680,bQ,co],p [i,eS,I,d,b1,c,bf,cR,h,o,A,l,r,b9,bT,b,V] [5,0x6ac915c6d3720,0x914882d62e3fc80,0x244140ae10b7200,0x870f7a2674b7240,bv,bn,0xa432939cc7440,bn,96501059388378240,bx,bA,bB,bz,0x3d953fc3ef86680,bQ,co],p [i,dQ,bl,d,bF,c,I,bu,h,b8,A,l,r,b9,b1,b,V] [3,dh,cK,ew,0x32068a481e0ac0,z,eu,eE,bg,D,w,y,t,x,bH,bc,cn],p [i,eT,I,d,b1,c,bf,cR,h,o,A,l,r,b9,bT,b,V] [25,0xfd9d93b8362ec,0x300211ab091d7700,0xcd426dca7c11bb0,0x2a34d62c04793b40,0x229df797d7c0b8a,0x175e3f1cc29bd640,0x3d52a82ba217f0,0x175e3f1cc29bd640,0xbe905930fca4f80,0x25e36a0b05d86cf,0x388a357d7e5d5c7,0x824d514d30d0ea,0x37efbbf6232c9af,0x133ea3ed3ada0080,0x3120b9fc01988600,-0xfc607c01545e7b1],p [i,dR,bl,b1,bF,c,I,bu,h,b8,A,l,r,b9,d,b,V] [3,eI,cK,bH,0xfb40cfd98d06c0,z,eu,bq,bg,D,w,y,t,x,ew,bc,cn],p [i,cR,cb,br,e,c,eU,d,bo,h,A,l,r,b9,eV,b,V] [5,0x315483d5acba18,0xa6b3b474adf0,0x10d23927007cec80,0x1a58b3a0763cd560,bv,0x205171b95ea99980,0xe518b61a7482a8,cY,bn,bx,bA,bB,bz,0xd735784da64b180,bQ,gy],p [i,b7,b1,br,cy,bF,c,I,bl,j,cb,l,r,dr,bf,b,V] [3,w,0x722fcc58cffcc0,0x4d23aed6c8d3140,bW,0x4c4a843dc74b280,z,0x21f81a37fa13e00,73884637821041216,D,bi,y,t,x,D,bp,-0x17ff3277746a80b],p [i,d3,bF,b1,cy,dN,c,j,I,du,o,dv,A,l,r,cc,bU] [3,eH,eA,bK,dp,eJ,z,bc,ez,ed,eg,bK,w,y,t,x,da],p [i,d3,bF,br,cy,b1,c,I,bl,j,A,l,r,cc,bf,cb,bU] [9,fI,0x22a79c6c967cc110,0xf108fcf30159470,0x38986390e736e00,0x3ea0214f722d4a0,dK,0x6a076c8e35c0370,0x71c9bab7d1297f0,cV,cZ,d1,cX,d0,0x5d629273aa3f3e0,4617621597902432,gF],p [i,cb,bu,br,bf,h,c,fY,bd,d,A,l,r,cc,e,b,bU] [3,bi,0x812014fb63c6a80,0x9335c4b81de2e00,bH,D,z,0x93fd8b81062e480,eG,0x2b3cf86ee7fbb80,w,y,t,x,0x4887b16a7c8fc80,bc,gz],p [i,fZ,I,o,bl,c,bF,bu,h,b8,A,l,r,cc,b1,b,bU] [1,bN,0x32f198986fa8b00,80561833013291904,cv,b4,0xaf68f965401280,bq,bh,be,b5,b2,b3,b0,dG,bm,bM],p [i,cz,bf,br,I,c,e,h,bd,bS,A,l,r,cc,bu,b,bU] [1,bN,bh,0xb775f66196700,fN,b4,0xfa0d8eaf04e80,be,bh,0x8b7454c6f9d600,b5,b2,b3,b0,bW,bm,bM],p [i,g0,bl,h,I,c,dO,br,o,b8,A,l,r,cc,b1,b,bU] [1,bN,0x46a25d17b1ad00,bh,ee,b4,fJ,dI,0xea93f716d85880,be,b5,b2,b3,b0,dI,bm,bM],p [i,d4,cb,br,e,c,bf,h,bd,d,A,l,r,cc,bu,b,bU] [75,0x24ff62e0418b920,0x6c6d8f3e2fa540,0xe604035faeb27e00,0xb6b2de9add865a40,0x67d9e6c7874229e,0x5141684af4233180,0x461abd5647d382c0,0x164d55e9589f5d80,0x4769de79fbf7d960,0x71aa3e21118946d,0xa99ea0787b18155,0x186e7f3e79272be,0xa7cf33e26985d0d,0xb2a282fca2ef2b40,0x93622df404c99200,gx],p [i,cR,cb,br,e,c,bf,h,bd,d,A,l,r,cc,bu,b,bU] [5,0x315483d5acba18,0xa6b3b474adf0,0xf5599d32dc7a200,0xb68bcc7c922d960,bv,0x56ac2afa9e03680,bn,0x17c9f53d2b54a80,0x4d33c11f19f6ea8,bx,bA,bB,bz,0xd735784da64b180,bQ,gy],p [i,d3,bF,b1,cy,dN,c,j,du,o,dv,A,l,r,cc,I,eW] [3,eH,eA,bK,dp,eJ,z,bc,ed,eg,bK,w,y,t,x,ez,cr],p [i,cb,b1,br,cy,bF,c,I,bl,j,A,l,r,cc,bf,b,eW] [3,bi,0x722fcc58cffcc0,0x4d23aed6c8d3140,bW,0x4c4a843dc74b280,z,0x21f81a37fa13e00,73884637821041216,D,w,y,t,x,D,bp,0x17ff3277746a80b],p [i,bS,du,ds,b7,e,c,gY,j,dv,bL,l,r,cx,gZ,b,eN] [1,ee,bi,dG,b5,80468258903653248,b4,0x63a3153a0879180,90010324451977280,bq,0x4d735e751308500,b2,b3,b0,dp,0xb749c424818dc0,bq],p [g,e,cS,B,bS,c,cP,q,j,f,U,M,g2,bo,b,b7] [1,0x510d87fb6c8af00,bh,0x4e012539e6d0c00,fx,b4,W,bi,be,b5,b2,b3,b0,0x5bc0b67b7af700,bI,0x245fc2f7f9a6eec],p [g,N,eX,B,e,c,J,cS,q,bo,j,f,U,M,bs,d,b,b7] [3,W,eD,dg,df,z,W,bw,bb,bg,D,w,y,t,x,W,bp,dj],p [g,N,V,e,c,J,B,cS,q,bo,j,f,U,M,bs,d,b,b7] [3,W,eD,df,z,W,dg,bw,bb,bg,D,w,y,t,x,W,bp,dj],p [g,q,N,cS,B,e,c,J,b7,bo,j,f,bC,M,bs,d,b,bU] [3,bb,W,bw,dg,df,z,W,dj,bg,D,w,y,t,x,W,bp,eD],p [g,q,N,cS,B,e,c,J,b7,bo,j,f,U,M,bs,d,b,h0] [1,bi,0x646ea82cfc2148,0x25864ff4ca31332,0x175fc47019597b8,84708422367758342,b4,0x79d096993a72b2,0x3399d5cb20f5450,bh,be,b5,b2,b3,b0,0x79d096993a72b2,bI,6018651157057898],p [g,B,bt,bj,eY,g3,J,q,j,ds,f,bo,dS,bE,N,o,b6,b] [1,0x75e962754d07cc0,-0x316644a6d5d5f24,dq,0x96df0bc2094c040,b3,ei,bi,be,0x5842b38263ec3c0,b5,bh,b2,b0,ei,0x1297b2c3b9a9a740,b4,bI],p [g,bt,g4,d,bL,bj,b1,e,q,bX,f,eZ,dT,f0,g5,b6,b] [3,cg,dm,cN,0xfb3791e4db80900,en,dm,0x9252844912e900,bb,D,w,t,x,y,bg,z,bc],p [g,N,bt,bo,bj,J,e,B,q,dt,bX,f,eZ,dT,f0,f1,b6,b] [3,W,cg,0xb377a743473c300,en,W,0xbbd508bef01f580,cN,bb,fi,D,w,t,x,y,bw,z,bc],p [g,bt,g4,d,cj,e,bj,bd,B,q,j,f,eZ,dT,f0,f1,b6] [3,cg,dm,0x29615d5aa5e8e80,bp,0x9273ab644a36700,en,0x92ef9f510d0100,0x2f92af7e1569c80,bb,bc,w,t,x,y,0x65d27133630b640,z],p [g,B,q,o,g6,bj,J,b6,dU,N,f2,bX,f,U,bY,bE,b,ck] [1,cJ,bi,el,em,dq,cI,b4,0x3ad72256ed48280,cI,ek,be,b5,b2,b3,b0,bm,gC],p [g,d,e,dU,f2,bj,bL,b6,q,g7,bX,f,U,bY,bE,b,ck] [1,cJ,fz,bh,ek,dq,di,b4,bi,W,be,b5,b2,b3,b0,bm,b0]]
@[reducible] def c10:List FQ.C:=[p [g,h4,o,N,bo,bj,b6,e,d,J,bX,f,U,bY,bE,q,b,ck] [3,bw,0x18f501ec6726000,W,0xb377a743473c300,en,z,fE,cN,W,D,w,y,t,x,bb,bc,eD],p [g,B,cj,j,g6,bj,J,b6,dU,N,bd,q,f,U,bY,bE,o,ck] [1,cJ,bI,bm,em,dq,cI,b4,0x3ad72256ed48280,cI,ef,bi,b5,b2,b3,b0,el,gC],p [g,j,e,dU,g7,bj,bL,b6,cj,bd,q,f,U,bY,bE,d,ck] [1,bm,fz,bh,W,dq,di,b4,bI,ef,bi,b5,b2,b3,b0,cJ,b0]]
@[reducible] def c11:List FQ.C:=[p [g,eX,cA,e,N,o,c,J,d,bk,q,j,bd,f,U,M,g2,b,b7] [5,0x8e9547cbb8e5e0,bw,cs,bD,cu,bv,bD,ch,bw,bq,bn,bV,bx,bA,bB,bz,cM,cO],p [g,N,eX,o,d,e,c,J,bk,cA,q,j,bd,f,U,M,bs,b,b7] [5,bD,ci,cu,ch,cs,bv,bD,bw,bw,bq,bn,bV,bx,bA,bB,bz,cM,cO],p [g,N,V,o,d,e,c,J,bk,cA,q,j,bd,f,U,M,bs,b,b7] [5,bD,ci,cu,ch,cs,bv,bD,bw,bw,bq,bn,bV,bx,bA,bB,bz,cM,cO],p [g,q,N,cA,bk,o,e,c,J,d,b7,bX,bd,f,bC,M,bs,b,bU] [5,bq,bD,bw,bw,cu,cs,bv,bD,ch,cO,bn,0x2a9e6adf4605c00,bx,bA,bB,bz,bQ,ci],p [g,cj,N,cA,j,o,e,c,J,d,b7,bd,q,f,bC,M,bs,bk,bU] [5,cM,bD,bw,bQ,cu,cs,bv,bD,ch,cO,0x165097792836f800,bq,bx,bA,bB,bz,bw,ci],p [g,cT,cA,bk,B,e,dw,f3,b6,bS,bd,j,f,U,M,bs,b,eW] [1,bi,fM,fP,fA,fB,fy,fv,b4,fr,fH,be,b5,b2,b3,b0,bI,dH],p [g,dw,cT,B,bk,e,c,cS,b7,bl,bo,j,f,U,M,bs,b,g8] [1,0x2744cd2800c7180,bi,0x1ee8a5c89e99f00,bi,0x319c6d1cb333900,b4,0x18e16b346090880,0x1a500c4a4db3eec,0x196f31f93458f80,0x1a23620a160ee80,be,b5,b2,b3,b0,bI,dH],p [g,cT,cA,bk,B,f3,bS,dw,b6,e,j,bd,f,U,M,bs,b,g8] [1,bi,fM,fP,fA,fv,fr,fy,b4,fB,be,fH,b5,b2,b3,b0,bI,dH],p [g,dw,cT,B,bk,e,c,cS,b7,bl,bo,j,f,U,M,bs,b,cU] [1,0x2744cd2800c7180,bi,0x1ee8a5c89e99f00,bi,0x319c6d1cb333900,b4,0x18e16b346090880,0x1a500c4a4db3eec,0x196f31f93458f80,0x1a23620a160ee80,be,b5,b2,b3,b0,bI,dH],p [g,cU,cT,B,bd,dw,f3,bS,bk,b6,cA,e,j,f,U,M,bs,b] [1,dH,bi,fA,fH,fy,fv,fr,fP,b4,fM,fB,be,b5,b2,b3,b0,bI],p [g,N,bt,e,cd,c,J,B,q,bo,j,f,h6,d5,g9,cl,d,b,b7] [3,W,cg,df,dF,z,W,dg,bb,bg,D,w,0x322b9fafab082e3,t,x,y,W,bp,dj],p [g,N,bt,e,cd,c,J,B,q,bo,j,f,h8,b7,bE,ce,d,b,dS] [3,W,cg,df,dF,z,W,dg,bb,bg,D,w,0x37fa5955d411d12,dj,x,t,W,bp,y],p [g,bt,B,N,bj,cl,J,dV,eY,q,h,b8,f,cd,ce,bE,o,b6,b] [1,-0x544eae5a3dfd44,cJ,0xe381335fb6c160,0xbb6dd3e6802796,b2,0xe381335fb6c160,87720157411566231,83228528681065120,bi,bh,be,b5,99372546818814192,b3,b0,0x2c9cb29384bb80,b4,bm],p [g,dx,bt,bS,dV,bj,cl,J,bl,N,q,f,cd,ce,bE,j,ga,b6,b] [3,bg,cg,0x3286859f3717780,0x76eebadee712bb5,0x232497bb38076c2,y,W,eC,W,bb,w,0x7eb1d09e8a716c0,t,x,D,0x8b7a9277f26a280,z,bp],p [g,bt,bS,ga,bj,cl,J,bl,q,dV,dx,f,cd,ce,bE,N,j,b6,b] [3,cg,0x3286859f3717780,0x8b7a9277f26a280,0x232497bb38076c2,y,W,eC,bb,0x76eebadee712bb5,bg,w,0x7eb1d09e8a716c0,t,x,W,D,z,bp],p [g,h9,bt,d,bL,gb,c,e,q,j,f,cd,ce,bE,cl,dx,b7,b] [1,W,0x8f32850578c41c,cJ,di,0xc5e46b064d01e7,b4,0x1b399de50494c80,bi,be,b5,be,b3,b0,b2,bh,0x245fc2f7f9a6eec,bI],p [g,N,bt,b8,gb,c,J,e,B,q,bo,h,f,cd,ce,bE,cl,b7,b] [3,W,cg,dm,0x313171a2eddda75,z,W,0x49ebf9f9cda6a80,cN,bb,0x418e987e24c3800,dF,w,dF,t,x,y,dj,bc],p [g,ha,o,j,bk,B,N,c,J,bO,b7,ba,q,f,bC,M,bs,b,bU] [3,0x6392553c8c331c0,0xd6cc0f0ba745a80,D,bh,cN,es,z,es,ei,0x6a2d08a96d91144,-0x5842b38263ec3c0,bb,w,y,t,x,bp,0x1ff93b9334a26f5],p [g,o,ba,N,d,e,c,J,bk,b7,q,j,bd,f,U,M,cm,b,hb] [5,cu,db,bD,ch,cs,bv,bD,bw,cO,bq,bn,bV,bx,bA,bB,bz,cM,ci],p [g,J,ba,N,d,e,c,o,q,bk,j,bd,f,bC,d5,bP,b7,b,hc] [5,bD,db,bD,ch,cs,bv,cu,bq,bw,bn,bV,bx,bA,bB,bz,cO,cM,ci],p [g,o,N,gc,bO,ba,c,J,q,b7,B,bk,bX,f,U,bY,bE,b,ck] [3,0xf4b55596ddcfb00,es,0xc724aa791866380,0x80027ba8830b480,-0xbbd508bef01f580,z,es,bb,0x13151b32285f74c4,cN,ek,D,w,y,t,x,bc,0x1ff93b9334a26f5],p [g,B,ba,e,N,gd,q,c,dt,J,b7,f2,bX,f,U,bY,bE,b,ck] [5,ch,db,0xc724aa791866380,bD,db,bq,bv,-0x2a9e6adf4605c00,bD,cO,0x12b1cc1702164500,bn,bx,bA,bB,bz,bQ,ci],p [g,ba,N,hd,o,c,he,B,b7,J,dx,bX,f,U,bY,bE,q,b,ck] [1,gA,cI,em,el,b4,0x42618e285d77680,cJ,0x65c5e660d7526ec,cI,ek,be,b5,b2,b3,b0,bi,bm,0xaa86931118b7a7],p [g,o,N,j,bO,ba,c,J,q,b7,cj,bd,B,f,U,bY,bE,gc,ck] [1,el,cI,bm,em,gA,b4,cI,bi,0x65c5e660d7526ec,bI,ef,cJ,b5,b2,b3,b0,0x42618e285d77680,0xaa86931118b7a7],p [g,dW,b6,ba,B,j,bj,bG,dX,cf,d,bk,f,bC,M,cm,e,cB] [3,ft,z,fk,fL,bc,ca,fD,fR,bK,fq,bK,w,y,t,x,fF,da],p [g,bk,f4,hf,bO,ba,c,b7,hg,bl,h,o,f,bC,M,cm,b,cB] [3,bh,0x143bf434f5810580,0x2e07293776b73600,0x2210d8ea8fd06e00,-0xfb3791e4db80900,z,0x1b016c56e5cb9bc4,bb,0x1dc15d94dfec4400,D,0x24286d143b1de100,w,y,t,x,bc,-0xb6b8e1e5d7ac0b],p [g,d7,ba,bL,hh,B,bj,dz,b6,h,b8,f,bC,M,cm,gf,b,cB] [31,ei,0x72978b8c99cd3480,0x77c76ac9be824780,eo,0x2a77236f64961580,0x10feeb14683292746,0x4e1fa7721d6fd400,0x2aecd6db014b226,0x39f3f8adb9ab6f80,0x1cf9fc56dcd5b7c0,0x2efb460dab169b9,0x461c04e34ac5b01,0xa19312e4d621c6,0x455c786ea67efd9,0x3f23d7eade608280,0x3ceb240f87194a00,-0x2bd80538c3675247],p [g,ba,d,bL,gf,bj,b6,hi,e,h,b8,f,bC,M,cm,dz,b,cB] [1,dm,0x3b8ff57e1fa5980,di,0x29ffe41cf5f7540,0x2e3d8ab6c0b0a7a,b4,bi,fz,bh,be,b5,b2,b3,b0,dm,bm,-0x3ce84b4c9d3959],p [g,d7,ba,cf,dt,e,bj,B,b6,bo,h,f,bC,M,cm,gd,b,cB] [3,eK,fu,0x676b0584621eb80,-0x1552464a70beb180,eo,fK,cN,z,bg,D,w,y,t,x,fm,bc,cn],p [g,dZ,b6,bO,bG,bj,e,e0,bL,h,b8,f,bC,M,cm,ba,b,cB] [9,et,dK,eL,eF,e7,ea,ep,ej,e5,ey,cZ,d1,cX,d0,e9,cV,-0x5adb0debffa7221],p [g,cC,o,b6,ba,bG,cD,bj,d,h,b8,f,bC,M,cm,B,b,cB] [3,bb,cL,z,cH,bJ,bH,ca,bJ,bg,D,w,y,t,x,cG,bc,da],p [g,cC,d,o,cD,ba,bj,b6,bG,h,b8,f,bC,M,cm,B,b,cB] [3,bb,bJ,cL,bH,cH,ca,z,bJ,bg,D,w,y,t,x,cG,bc,da]]
@[reducible] def c12:List FQ.C:=[p [g,dW,b6,ba,B,j,bj,bG,dX,cf,d,bk,f,U,M,bs,e,cU] [3,ft,z,fk,fL,bc,ca,fD,fR,bK,fq,bK,w,y,t,x,fF,cr],p [g,d7,ba,e,dz,d,bj,b6,o,h,b8,f,U,M,bs,cf,b,cU] [3,eK,fu,0xe76f8aba6cc080,fm,0x3f3efd61b9aac00,fK,z,0x3ba04650a65a900,bg,D,w,y,t,x,eo,bc,0x1e4904a3ffe260b],p [g,dZ,b6,bO,bG,bj,e,e0,bL,h,b8,f,U,M,bs,ba,b,cU] [9,et,dK,eL,eF,e7,ea,ep,ej,e5,ey,cZ,d1,cX,d0,e9,cV,fC],p [g,cC,o,d,ba,bG,bj,cD,b6,h,b8,f,U,M,bs,B,b,cU] [3,bb,cL,bJ,cH,bJ,ca,bH,z,bg,D,w,y,t,x,cG,bc,cr],p [g,cC,o,b6,cD,d,bj,ba,bG,h,b8,f,U,M,bs,B,b,cU] [3,bb,cL,z,bH,bJ,ca,cH,bJ,bg,D,w,y,t,x,cG,bc,cr],p [g,dW,b6,d,B,ba,bj,j,dX,cf,bG,bk,f,U,M,bs,e,dA] [3,ft,z,fq,fL,fk,ca,bc,fR,bK,fD,bK,w,y,t,x,fF,cr],p [g,d7,ba,o,dz,d,bj,b6,e,cf,h,b8,f,U,M,bs,b,dA] [3,eK,fu,0x3ba04650a65a900,fm,0x3f3efd61b9aac00,fK,z,0xe76f8aba6cc080,eo,bg,D,w,y,t,x,bc,0x1e4904a3ffe260b],p [g,dZ,e,b6,bO,bj,bG,e0,bL,h,b8,f,U,M,bs,ba,b,dA] [9,et,ea,dK,eL,e7,eF,ep,ej,e5,ey,cZ,d1,cX,d0,e9,cV,fC],p [g,cC,bG,d,ba,cD,bj,o,b6,h,b8,f,U,M,bs,B,b,dA] [3,bb,bJ,bJ,cH,bH,ca,cL,z,bg,D,w,y,t,x,cG,bc,cr],p [g,cC,o,b6,cD,d,bj,ba,bG,h,b8,f,U,M,bs,B,b,dA] [3,bb,cL,z,bH,bJ,ca,cH,bJ,bg,D,w,y,t,x,cG,bc,cr],p [g,bk,ba,d,cE,o,hj,J,e,N,q,j,bd,f,U,M,bP,b,cF] [5,bw,db,ch,gD,cu,ci,bD,cs,bD,bq,bn,bV,bx,bA,bB,bz,cM,gE],p [g,N,e,bk,cE,ba,d,J,q,cF,o,j,bd,f,bC,M,bP,b,hk] [5,bD,cs,bw,gD,db,ch,bD,bq,gE,cu,bn,bV,bx,bA,bB,bz,cM,ci],p [g,dW,cE,e,cT,d,bG,cf,B,cF,j,bk,f,U,M,bP,ba,d8] [9,fI,gH,0x76cb6c57db1b2a0,0x31371b6d268320,0x5128a3da8143f80,0xecfb9128f550ec0,0x381ad38a2204700,0x1d2f9b08e439b1c0,0x27c9bb9fae8aaeca,cV,0x3e41b6f7c6d4d40,cZ,d1,cX,d0,0x2b4fb9938b6b4080,0x7ad7e3c6539c721],p [g,d7,ba,hl,cE,B,cF,f4,cf,h,b8,f,U,M,bP,hm,b,d8] [7,0x466dfebfb3a500,0x90c361fb8051180,0x1bd1d30f041d2400,-0x9b159ce5b217b6,0x563759458288f80,0x1bbf8f0fdcd7c9d6,0x64bea2c3b009f80,0x63cd961888bb980,0xd160edce7dc6380,0x68b076e73ee31c0,0xa9bd603161de11,0xfd4c74c1924619,0x247c0c8640de56,0xfa9868c9935731,0x142d4b4e63d4be80,0xdc17bc171163a00,0x46aa6029551036f],p [g,d7,dz,e,cE,hn,f4,cF,ba,h,b8,f,U,M,bP,B,b,d8] [1,bN,0xc5520f56b2e860,0x56e62dec85e95e0,-6236055000412442,0x26dafb06b03b640,0x93037df2572960,0x4daea5957a0807a,0x1bcf2b011c18fc0,bh,be,b5,b2,b3,b0,0x4a8cf8c2790d9a0,bm,0xa1856e1554b759],p [g,dZ,cE,cF,bO,bG,e,e0,bL,h,b8,f,U,M,bP,ba,b,d8] [9,et,gH,e7,eL,eF,ea,ep,ej,e5,ey,cZ,d1,cX,d0,e9,cV,fC],p [g,cC,bG,o,ba,cD,cF,cE,B,d,h,b8,f,U,M,bP,b,d8] [3,bb,bJ,cL,cH,bH,ca,gB,cG,bJ,bg,D,w,y,t,x,bc,cr],p [g,cC,cE,d,cD,B,ba,cF,o,bG,h,b8,f,U,M,bP,b,d8] [3,bb,gB,bJ,bH,cG,cH,ca,cL,bJ,bg,D,w,y,t,x,bc,cr],p [g,bk,f6,d,ho,o,ba,J,e,N,q,j,bd,f,U,M,bP,b,e1] [15,0x155bb2c4f676a100,bv,0x1bcc4403ba89d700,0x3c4bd4a37af9109,0x18d22cb190dde00,fi,bR,0x98a9bf2fa095380,bR,bW,bZ,0x2408662c60427b80,cp,cW,ct,cq,dn,gw],p [g,q,f6,e,bk,bO,ba,d,J,B,e1,bX,N,f,bC,d5,bP,b,hp] [15,bW,bv,0xaa75fd5d55bd180,0x12b1cc1702164500,0x2a9e6adf4605c00,fi,0x1aaf8020df375900,bR,80154272495468032,gw,bZ,bR,cp,cW,ct,cq,fo,0x3c4bd4a37af9109],p [g,cj,f6,e,bk,d,ba,cf,J,j,N,bd,q,f,bC,d5,bP,o,e1] [3,bp,b4,0x3eb0cad82e808b8,0x2430310e064c1c8,cN,-0x2430310e064c1c8,0x28328dc251fb606,e6,bc,e6,0x75bf8d1f23b4658,bb,w,y,t,x,0x251f47255e8f138,-0x4ccf8d7157ef88],p [g,hq,e1,e,bG,B,ba,cT,d,b6,cf,bk,j,f,U,M,bP,b] [3,85416050596188171,0x5ef7b2a105ef4ee,0x2a588d6178b6c80,0x2886c3fdb645780,0x83d85535cea7680,0x5f70e9ef0cc1800,bb,6339793109040640,z,0x165d7d88f593c80,bh,D,w,y,t,x,bp],p [g,bk,ba,d,e,hr,bG,J,B,N,q,j,bd,f,U,M,bP,b,hs] [3,0x384977ef2f49ccb,0x4025cb44baf43e,0x57baab723efa26,0x92292cf9c5e3992,z,ci,e6,0x6791a902c060bdd,e6,bb,D,0x4f20942bea3f4e1,w,y,t,x,bp,9148194628111700]]
@[reducible] def c13:List FQ.C:=[p [g,bt,d,N,bO,dB,c,J,B,e,q,bk,j,f,ht,d5,g9,e3,b,b7] [15,dL,dC,bR,bV,er,d2,bR,dJ,dD,bW,cY,bZ,cp,0x338244955ad5b2f,ct,cq,cW,dn,fl],p [g,bt,d,N,bO,dB,c,J,B,e,q,bk,j,f,hu,b7,bE,f7,b,dS] [15,dL,dC,bR,bV,er,d2,bR,dJ,dD,bW,cY,bZ,cp,0x508be4d42805e1a,fl,cq,ct,dn,cW],p [g,bt,d,N,bO,hv,c,J,B,e,q,bk,j,f,b7,dB,f7,bE,e3,b] [15,dL,dC,bR,bV,0x2e9f5e55a901109,d2,bR,dJ,dD,bW,cY,bZ,cp,fl,er,ct,cq,cW,dn],p [g,hw,bt,bj,eY,o,g3,J,ds,dX,dx,j,f,B,dS,bE,hx,N,b6,b] [1,bq,-0x2cff64bada9ba24,dq,0x89aa6bfe179d140,0x160767b09bee2bc0,b3,0x4f19d5bd6007640,0x53dbd39668b1ec0,bi,bK,90010324451977280,b5,0x77cc54b5dd455c0,b2,b0,bq,0x4f19d5bd6007640,b4,0xb749c424818dc0],p [g,bt,d,N,bO,dB,bj,J,B,e,q,bk,j,f,b1,b6,dT,f7,e3,b] [3,0x175f22773b7159c,0x5c077607914e10,e8,5120456611793836,0x7c315bfa35eb0b,0x41840bcaa8ca96,e8,0x53339578423dcf0,0x97083a5fe98fb44,bb,bh,D,w,0x3e29d31ce156c0c,z,x,t,y,bp],p [g,N,bt,e,cd,B,J,b6,q,bo,j,f,gh,dV,ce,cl,d,gi,b,d9] [3,W,cg,df,0x2b87caea0de9f56,dg,W,z,bb,bg,D,w,x,0x23c4b52a6a8b44b,t,y,W,fQ,bp,83569078888047078],p [g,gj,d,cl,f8,hy,e,J,B,b6,q,f9,j,f,N,ce,gk,bt,b,d9] [15,92329291235831241,dC,0xd6c36799769f48,bV,er,dD,bR,dJ,d2,bW,cY,bZ,cp,bR,ct,cq,dL,dn,0x1b282ef1191b4a7e],p [g,N,gj,e,ce,B,J,d,b6,q,j,f,hz,bt,f1,gh,g5,gi,b,d9] [3,W,y,0x6148e674a865494,t,0x461f4d504c0c728,W,84807498778043352,z,bb,D,w,t,cg,0x2a31ac034a04dec,x,D,fQ,bp,83569078888047078]]
@[reducible] def c14:List FQ.C:=[p [g,bt,d,N,bO,dB,e,J,B,b6,q,bk,j,f,gl,d5,bC,e3,hA,b,d9] [15,dL,dC,bR,bV,82456549872888174,dD,bR,dJ,d2,bW,cY,bZ,cp,cq,ct,0xf9d69c535c63a3,82456549872888174,0x431fae5a909bed2,dn,0x16081aefdf34935a],p [g,b6,bt,cd,f8,gm,N,J,d,B,e,j,f,gk,q,b1,hB,f9,gn,b,d9] [3,z,0x175f22773b7159c,fQ,5120456611793836,0x7c315bfa35eb0b,e8,e8,0x5c077607914e10,0x53339578423dcf0,0x7c2ec16ee2eaef0,D,w,x,bb,0x23505a2bdab1fb8,t,bh,y,bp,0x319ab12562bce12],p [g,b6,bt,cd,f8,gm,N,J,d,B,e,j,f,ce,q,gn,gl,f9,cl,b,d9] [21,0x1d140d6b1164722,0x130db59f20ae1624,0x2900a009cf35b92,0xdbd7902e80c1004,0x6b4e1f7f3fa1ce1,0x1384f72a222273ac,0x1384f72a222273ac,0x142c615022522030,0x12be644eafa20cd0,0x1e0d36a25cec6ba8,0x13a1164b5bca9540,0x1fd382094259a33,0x6d742592c29b02,0x1a693f87e35de00,0xd54f833a8611bb,0x2efc93a5cba0593,0xd160edce7dc6380,0x22295db0a30c090,0x15a35cf8f77818c0,0x22f1cf50cd3560ce]]
end _F418_0
private theorem _k0:W.ok 1 _F418_0.c0=true:=by decide +kernel
private theorem _k1:W.ok 2 _F418_0.c1=true:=by decide +kernel
private theorem _k2:W.ok 3 _F418_0.c2=true:=by decide +kernel
private theorem _k3:W.ok 6 _F418_0.c3=true:=by decide +kernel
private theorem _k4:W.ok 7 _F418_0.c4=true:=by decide +kernel
private theorem _k5:W.ok 8 _F418_0.c5=true:=by decide +kernel
private theorem _k6:W.ok 9 _F418_0.c6=true:=by decide +kernel
private theorem _k7:W.ok 16 _F418_0.c7=true:=by decide +kernel
private theorem _k8:W.ok 17 _F418_0.c8=true:=by decide +kernel
private theorem _k9:W.ok 17 _F418_0.c9=true:=by decide +kernel
private theorem _k10:W.ok 17 _F418_0.c10=true:=by decide +kernel
private theorem _k11:W.ok 18 _F418_0.c11=true:=by decide +kernel
private theorem _k12:W.ok 18 _F418_0.c12=true:=by decide +kernel
private theorem _k13:W.ok 19 _F418_0.c13=true:=by decide +kernel
private theorem _k14:W.ok 20 _F418_0.c14=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G128Psi73psidx301a0n0Y1:JRulesB72 .d .psi 128 ⟨257319011253087488,257319011253087488,-377127034153337600,68575634832811364,175014684848645276,-243590319681456640,-40306468573463580,0,6236055000412442,377127034153337600,5664054078596608,-67354108137590848,-105602190146982420,6825355986729767,10185319065043167,1467070342204794,0⟩ 10076617143365895 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.pay.pos;have m9:=h.q.he.1;have x0:=h.q.he.2;have x1:=h.q.hv.1;have x2:=h.q.hv.2;have x3:=h.q.hc;have x4:=h.q.hL;have x5:=h.q.hi;have x6:=h.q.hr;have x8:=h.q.hX;have u0:=h.limit;have u1:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 128≤z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ ∧ -4*128≤yW) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,o1,o8,w6⟩|⟨q4,o1⟩|⟨q4,o1⟩|⟨q4,o1⟩|⟨q4,o1⟩
  ·have mixZ:=pickZero73_0 (by decide) q4 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q1,q9,j8,y1⟩|⟨q1,q9,j8,y1,o5⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·exact W.g16 _k7 0 q4 x5 erz x1 x3 ezr m8 q0 u1 o1 o8 y1 bzero
    ·exact W.g16 _k7 1 q4 re erz ezr x3 x5 m8 bone un u1 o1 o8 y1 q0
   ·exact W.g16 _k7 2 q4 un x5 erz x3 re ezr m8 bone o1 o8 o5 bzero y1
  ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
   ·exact False.elim (W.f8 _k5 0 hz.hw m9 az q1 h.b0 x1 x2 h.so q4)
   ·rcases h.cash67 with q0|⟨q0,q2⟩
    ·exact False.elim (W.f1 _k0 0 q1 q0)
    ·have mixZ:=pickZero73_1 (by decide) q4 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q6⟩|⟨q3,q6,y0⟩
     ·exact W.g17 _k8 0 q9 hz.hw x6 az q1 x3 bone erz q2 x1 av u1 x4 x8 q6 q4
     ·exact W.g17 _k8 1 q6 hz.hw x6 az q1 x3 bone erz q2 x1 av q9 x4 x8 y0 q4
   ·have mixZ:=pickZero73_1 (by decide) q4 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q2⟩|⟨q0,q2,j6⟩
    ·rcases h.zeros60 with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,y0,j7⟩|⟨q3,q6,y0,j7⟩|⟨q3,q6,y0,j7⟩|⟨q3,q6,y0,j7⟩|⟨q3,q6,y0,j7⟩
     ·exact W.g17 _k8 2 q6 hz.hw ez az x6 x3 erz x2 bone u1 x4 x8 q2 ezr q1 q4
     ·exact W.g17 _k8 3 q1 u0 ez ezr q3 x3 q6 un m9 u1 x4 x8 q2 x5 bzero q4
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (W.f1 _k0 0 q5 q3)
      ·exact False.elim (W.f3 _k2 0 q5 q6)
      ·exact W.g17 _k8 4 j7 ezr x1 erz x3 hz.hw y0 q3 un u1 x4 x8 q2 q5 bzero q4
      ·exact W.g17 _k8 5 q5 erz x2 x3 hz.hw x6 m9 q3 ut u1 x4 x8 q2 u0 bzero q4
      ·exact W.g17 _k8 6 q5 un x2 x3 ezr u0 y4 q3 erz u1 x4 x8 q2 m9 bzero q4
      ·exact W.g17 _k8 7 q5 x2 x1 ezr q3 x3 erz m9 y0 ut u1 x4 x8 q2 bzero q4
      ·exact W.g17 _k8 8 q5 x2 un x3 m9 erz x1 ezr q3 u1 x4 x8 q2 u0 bzero q4
      ·exact W.g17 _k8 9 q5 q3 u0 erz x1 x3 m9 un x2 u1 x4 x8 q2 ezr bzero q4
     ·rcases h.zero66 with q5|q5|q5|q5
      ·exact False.elim (W.f1 _k0 0 q5 q3)
      ·exact False.elim (W.f3 _k2 1 q6 q5)
      ·rcases h.vCases with j5|⟨j5,y5,o6,y6,t1,t9⟩
       ·rcases h.alignedZero73 q3 q6 with ⟨q8,alignedPay⟩|⟨⟨q8,o3⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
        ·rcases alignedPay with j9|j9
         ·exact W.g17 _k8 10 j7 x6 m9 erz x3 ezr q8 q3 x1 u1 x4 x8 q2 j9 bzero q4
         ·exact W.g17 _k8 11 j9 x1 m9 x6 erz x3 u0 q3 ut u1 x4 x8 q2 x2 bzero q4
        ·rcases alignedPay with j9|⟨j9,t5⟩
         ·exact W.g17 _k8 12 j7 o3 m9 x6 x3 ezr erz q3 x1 u1 x4 x8 q2 j9 bzero q4
         ·exact W.g17 _k8 13 u0 t5 x6 x2 x3 x1 erz q3 ut u1 x4 x8 q2 m9 bzero q4
        ·exact W.g17 _k8 14 j7 q8 m9 x3 ezr x6 erz q3 ut u1 x4 x8 q2 x2 bzero q4
        ·rcases alignedPay with j9|j9
         ·exact W.g17 _k8 15 q8 x6 m9 erz x3 ezr j7 q3 x1 u1 x4 x8 q2 j9 bzero q4
         ·exact W.g17 _k8 16 j9 erz x2 x3 x1 u0 m9 q3 ut u1 x4 x8 q2 x6 bzero q4
        ·rcases alignedPay with j9|j9
         ·exact W.g17 _k8 17 q8 x6 j7 m9 x3 ezr erz q3 x1 u1 x4 x8 q2 j9 bzero q4
         ·exact W.g17 _k8 18 j9 m9 u0 erz x3 x1 x2 q3 ut u1 x4 x8 q2 x6 bzero q4
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j5
        exact W.g17 _k8 19 j7 vr ez erz x3 x5 ut uv q3 u1 x4 x8 q2 y5 bzero q4
      ·exact W.g17 _k8 20 j7 q5 ez erz x3 x5 q3 un x0 u1 x4 x8 q2 ezr bzero q4
     ·exact W.g17 _k8 21 j7 x2 q3 erz x3 y0 ez x1 ut u1 x4 x8 q2 x6 bzero q4
     ·rcases h.vCases with q5|⟨q5,y4,y8,o4,o9,t2⟩
      ·rcases h.alignedZero73 q3 q6 with ⟨j5,alignedPay⟩|⟨⟨j5,y5⟩,alignedPay⟩|⟨j5,alignedPay⟩|⟨j5,alignedPay⟩|⟨j5,alignedPay⟩
       ·rcases alignedPay with q8|q8
        ·exact W.g17 _k8 22 j7 q3 ezr m9 x3 hz.hw j5 x6 erz u1 x4 x8 q2 q8 bzero q4
        ·exact W.g17 _k8 23 u0 q8 ez x1 m9 x3 x6 q3 ut u1 x4 x8 q2 erz bzero q4
       ·rcases alignedPay with q8|⟨q8,o3⟩
        ·exact W.g17 _k8 24 y5 erz j5 m9 x3 x6 ezr q3 x1 u1 x4 x8 q2 q8 bzero q4
        ·exact W.g17 _k8 25 o3 erz x6 m9 x3 u0 ezr q3 x1 u1 x4 x8 q2 x2 bzero q4
       ·exact W.g17 _k8 26 j7 j5 m9 x1 x3 erz x6 q3 ut u1 x4 x8 q2 x2 bzero q4
       ·rcases alignedPay with q8|q8
        ·exact W.g17 _k8 27 j5 x6 m9 erz x3 ezr j7 q3 x1 u1 x4 x8 q2 q8 bzero q4
        ·exact W.g17 _k8 28 q8 x6 hz.hw x2 x3 erz u0 q3 ut u1 x4 x8 q2 m9 bzero q4
       ·rcases alignedPay with q8|q8
        ·exact W.g17 _k8 29 j5 x6 m9 erz x3 ezr j7 q3 x1 u1 x4 x8 q2 q8 bzero q4
        ·exact W.g17 _k8 30 q8 x6 hz.hw erz x3 u0 x2 q3 ut u1 x4 x8 q2 m9 bzero q4
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       exact W.g17 _k8 31 j7 q1 ez x5 x3 vr m9 uv q3 u1 x4 x8 q2 y4 bzero q4
     ·rcases h.vCases with q5|⟨q5,y4,y8,o4,o9,t2⟩
      ·rcases h.alignedZero73 q3 q6 with ⟨j5,alignedPay⟩|⟨⟨j5,y5⟩,alignedPay⟩|⟨j5,alignedPay⟩|⟨j5,alignedPay⟩|⟨j5,alignedPay⟩
       ·rcases alignedPay with q8|q8
        ·exact W.g17 _k9 0 j7 q3 ezr hz.hw x3 q8 j5 x6 m9 u1 x4 x8 q2 erz bzero q4
        ·exact W.g17 _k8 23 u0 q8 ez x1 m9 x3 x6 q3 ut u1 x4 x8 q2 erz bzero q4
       ·rcases alignedPay with q8|⟨q8,o3⟩
        ·exact W.g17 _k9 1 j7 y5 x6 m9 x3 ezr erz q3 x1 u1 x4 x8 q2 q8 bzero q4
        ·exact W.g17 _k9 2 o3 m9 x6 u0 x3 ezr erz q3 x1 u1 x4 x8 q2 x2 bzero q4
       ·exact W.g17 _k9 3 j7 j5 m9 hz.hw x3 erz x2 q3 ut u1 x4 x8 q2 x6 bzero q4
       ·rcases alignedPay with q8|q8
        ·exact W.g17 _k9 4 j5 erz m9 x6 x3 ezr j7 q3 x1 u1 x4 x8 q2 q8 bzero q4
        ·exact W.g17 _k9 5 q8 x2 m9 hz.hw x3 erz u0 q3 ut u1 x4 x8 q2 x6 bzero q4
       ·rcases alignedPay with q8|q8
        ·exact W.g17 _k9 6 j5 erz m9 x6 x3 ezr j7 q3 x1 u1 x4 x8 q2 q8 bzero q4
        ·exact W.g17 _k9 7 q8 x2 x6 hz.hw x3 erz u0 q3 ut u1 x4 x8 q2 m9 bzero q4
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       exact W.g17 _k9 8 j7 q1 ez x5 x3 vr m9 uv q3 u1 x4 x8 q2 y4 bzero q4
    ·exact W.g17 _k9 9 q2 x6 ez az hz.hw x3 erz x2 bone q1 x4 x8 j6 ezr bzero q4
  ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
   ·exact False.elim (W.f8 _k5 1 h.so hz.hw m9 az q1 h.b0 x1 x2 q4)
   ·rcases h.cash67 with q0|⟨q0,q2⟩
    ·exact False.elim (W.f1 _k0 0 q1 q0)
    ·have mixZ:=pickZero73_2 (by decide) q4 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q6⟩
     ·exact W.g17 _k9 10 q9 hz.hw x6 az q1 x3 bone erz q2 x1 av u1 x4 x8 q6 q4
   ·have mixZ:=pickZero73_2 (by decide) q4 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q2⟩
    ·rcases h.zeros60 with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,y0,j7⟩|⟨q3,q6,y0,j7⟩|⟨q3,q6,y0,j7⟩|⟨q3,q6,y0,j7⟩|⟨q3,q6,y0,j7⟩
     ·exact W.g17 _k9 11 q6 hz.hw ez az x6 x3 erz x2 bone u1 x4 x8 q2 ezr q1 q4
     ·exact W.g17 _k9 12 q1 u0 ez ezr q3 x3 q6 un m9 u1 x4 x8 q2 x5 bzero q4
     ·exact W.g17 _k9 13 j7 erz x1 x2 x3 hz.hw u0 q3 ut u1 x4 x8 q2 x6 bzero q4
     ·exact W.g17 _k9 14 j7 ezr ez erz x3 x5 q3 un x0 u1 x4 x8 q2 u0 bzero q4
     ·exact W.g17 _k9 15 j7 x2 q3 erz x3 y0 ez x1 ut u1 x4 x8 q2 x6 bzero q4
     ·exact W.g17 _k9 16 j7 q1 ez x5 x3 ezr q3 un m9 u1 x4 x8 q2 u0 bzero q4
     ·exact W.g17 _k9 17 j7 q1 ez x5 x3 ezr q3 un m9 u1 x4 x8 q2 u0 bzero q4
  ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
   ·exact False.elim (W.f8 _k5 2 h.so hz.hw m9 az q1 h.b0 x1 x2 q4)
   ·rcases h.cash67 with q0|⟨q0,q2⟩
    ·exact False.elim (W.f1 _k0 0 q1 q0)
    ·have mixZ:=pickZero73_3 (by decide) q4 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q6⟩
     ·exact W.g17 _k9 18 q9 hz.hw x6 az q1 x3 bone q2 x1 av u1 x4 x8 q6 erz q4
   ·have mixZ:=pickZero73_3 (by decide) q4 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q2⟩
    ·exact W.g17 _k9 19 q1 x6 ez az hz.hw x3 erz x2 bone u1 x4 x8 q2 ezr bzero q4
  ·rcases cashZ with q1|q1|⟨q1,q9,j8⟩|⟨q1,q9⟩|q1
   ·have mixZ:=pickZero73_4 (by decide) q4 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q2,j6⟩|⟨q0,q2,j6⟩|⟨q0,q2⟩
    ·exact W.g16 _k7 3 q1 ez kwz x3 x5 uk m8 uv bone x4 q2 j6 kz bzero q4
    ·exact W.g16 _k7 4 q1 ez kwz x3 x5 uk m8 uv bone x4 x8 j6 kz bzero q4
    ·rcases h.vCases with q3|⟨q3,q6,y0,j7,t3,w0⟩
     ·rcases h.fix with q5|⟨q5,y4,y8⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with j5|j5
       ·exact False.elim (W.f6 _k3 0 kwz j5 x1 ez q0)
       ·rcases splitMultiple53 hb0 (by decide) (-3) with q8|q8
        ·exact W.g16 _k7 5 x0 q1 ut x3 x5 h.q.hK m8 q5 q3 kwz x4 x8 q2 bzero q8
        ·exact W.g16 _k7 6 q5 q1 q3 x3 h.b0 h.so x5 m8 ut j5 x4 x8 q2 x0 bzero q8
      ·rcases h.uCases with j5|⟨j5,y5,o6,y6,t1⟩
       ·rcases splitGap53 h.q.hp (by decide) (31) with q8|q8
        ·exact False.elim (W.f6 _k3 1 kwz x1 q8 ez q0)
        ·rcases splitGap53 h.modT (by decide) (0) with j9|j9
         ·exact False.elim (W.f2 _k1 0 q5 j5 j9)
         ·rcases splitMultiple53 hb0 (by decide) (-3) with o2|o2
          ·exact W.g16 _k7 7 q3 x0 q1 x3 x5 j9 m8 bone kwz x4 x8 q2 h.q.hK un o2
          ·exact W.g16 _k7 8 j9 un q1 q3 x3 h.b0 h.so x5 m8 bone q8 x4 x8 q2 x0 o2
       ·rcases h.cash67 with q8|⟨q8,o3⟩
        ·exact False.elim (W.f1 _k0 0 q5 q8)
        ·rcases splitGap53 h.q.hp (by decide) (31) with j9|j9
         ·exact False.elim (W.f6 _k3 2 kwz x1 ez j9 q0)
         ·exact W.g17 _k9 20 x0 o3 j9 q1 x5 x3 t1 bone av q3 x4 x8 q2 j5 bzero q0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      rcases h.neg hz with q5|⟨q5,y4⟩
      ·exact W.g16 _k7 9 q5 ez q1 x5 x3 h.b0 h.so m8 uv t3 x4 x8 q2 q3 bzero q0
      ·exact W.g16 _k7 10 uv ez q1 x5 x3 kz y4 m8 q3 t3 x4 x8 q2 bzero q0
   ·have mixZ:=pickZero73_4 (by decide) q4 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q2,j6⟩|⟨q0,q2,j6⟩|⟨q0,q2⟩
    ·exact False.elim (W.f3 _k2 2 q0 q1)
    ·exact False.elim (W.f3 _k2 2 q0 q1)
    ·exact W.g16 _k7 11 ez kwz x3 x5 uk m8 uv bone u1 x4 x8 q2 kz bzero q1
   ·exact W.g16 _k7 12 ez kwz x3 x5 uk m8 uv bone u1 x4 x8 j8 kz q1 bzero
   ·have mixZ:=pickZero73_4 (by decide) q4 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q2,j6⟩|⟨q0,q2,j6⟩|⟨q0,q2⟩
    ·exact W.g16 _k7 13 ez kwz x3 x5 uk m8 uv bone u1 x4 q2 j6 kz q4 bzero
    ·exact W.g16 _k7 14 q2 ez kwz x3 x5 uk m8 uv bone x4 x8 j6 kz q4 bzero
    ·exact False.elim (W.f3 _k2 3 q1 q0)
   ·exact False.elim (W.f3 _k2 4 q1 q4)
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m7:=h.pay.floor;have m8:=h.pay.pos;have m9:=h.q.he.1;have x0:=h.q.he.2;have x1:=h.q.hv.1;have x3:=h.q.hc;have x4:=h.q.hL;have x5:=h.q.hi;have x8:=h.q.hX;have u1:=h.cz;have u3:=h.b0;have u4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,o1⟩|⟨q4,o1⟩|⟨q4,o1,o8⟩|⟨q4,o1,o8⟩|⟨q4,o1⟩
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,j6⟩|⟨q0,q2,j6⟩|⟨q0,q2⟩
    ·exact W.g17 _k9 21 x5 q1 ie x0 x3 uk m8 bone u1 x4 x8 q2 uv bzero hg
    ·exact W.g17 _k9 22 u4 q4 ie x5 x3 u3 q1 m8 uv bone u1 x4 x8 j6 m9 bzero hg
    ·exact False.elim (W.f3 _k2 5 q4 q0)
    ·exact False.elim (W.f3 _k2 6 q4 q0)
   ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,j6⟩|⟨q0,q2,j6⟩|⟨q0,q2⟩
    ·exact W.g18 _k11 0 q4 q1 x5 u4 x1 x3 u3 m9 av m8 bone un u1 x4 x8 q2 bzero hg
    ·exact W.g18 _k11 1 u4 q4 x1 m9 x5 x3 u3 av q1 m8 bone un u1 x4 x8 j6 bzero hg
    ·exact False.elim (W.f3 _k2 5 q4 q0)
    ·exact False.elim (W.f3 _k2 6 q4 q0)
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,j6⟩|⟨q0,q2,j6⟩|⟨q0,q2⟩
    ·exact False.elim (W.f3 _k2 7 q4 q0)
    ·exact W.g17 _k9 23 u4 q4 x5 x3 u3 ie q1 m8 uv bone u1 x4 x8 j6 m9 bzero hg
    ·exact False.elim (W.f3 _k2 8 q4 q0)
    ·exact False.elim (W.f3 _k2 9 q4 q0)
   ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,j6⟩|⟨q0,q2,j6⟩|⟨q0,q2⟩
    ·exact False.elim (W.f3 _k2 7 q4 q0)
    ·exact W.g18 _k11 2 u4 q4 x1 m9 x5 x3 u3 av q1 m8 bone un u1 x4 x8 j6 bzero hg
    ·exact False.elim (W.f3 _k2 8 q4 q0)
    ·exact False.elim (W.f3 _k2 9 q4 q0)
  ·rcases hf with q1|q1
   ·rcases id hp with q0|⟨q0,q2⟩|q0
    ·exact False.elim (W.f3 _k2 10 q0 q4)
    ·rcases costs53 mix hp with ⟨q3,q6⟩|⟨q3,q6,y0⟩|⟨q3,q6,y0⟩|⟨q3,q6⟩
     ·exact False.elim (W.f3 _k2 11 q3 q4)
     ·exact False.elim (W.f3 _k2 10 q6 q4)
     ·exact W.g17 _k9 24 m8 u4 q1 ie x5 x3 u3 hg uv bone u1 q2 x8 y0 m9 bzero q0
     ·exact False.elim (W.f3 _k2 12 q0 q3)
    ·rcases costs53 mix hp with ⟨q3,q6⟩|⟨q3,q6,y0⟩|⟨q3,q6,y0⟩|⟨q3,q6⟩
     ·exact False.elim (W.f3 _k2 6 q3 q0)
     ·exact False.elim (W.f3 _k2 13 q6 q0)
     ·exact False.elim (W.f3 _k2 12 q3 q0)
     ·exact W.g17 _k9 25 m8 u4 q1 ie x5 x3 u3 hg uv bone u1 x4 x8 q6 m9 bzero ef
   ·rcases id hp with q0|⟨q0,q2⟩|q0
    ·exact False.elim (W.f3 _k2 10 q0 q4)
    ·rcases costs53 mix hp with ⟨q3,q6⟩|⟨q3,q6,y0⟩|⟨q3,q6,y0⟩|⟨q3,q6⟩
     ·exact False.elim (W.f3 _k2 11 q3 q4)
     ·exact False.elim (W.f3 _k2 10 q6 q4)
     ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
      ·exact W.g18 _k11 3 m8 u4 q1 av x1 x5 x3 u3 m9 hg q5 un u1 q2 x8 y0 bzero q0
      ·exact W.g18 _k11 4 q5 u4 q1 bone x1 x5 x3 u3 m9 hg un m8 u1 q2 x8 y0 av q0
     ·exact False.elim (W.f3 _k2 12 q0 q3)
    ·rcases costs53 mix hp with ⟨q3,q6⟩|⟨q3,q6,y0⟩|⟨q3,q6,y0⟩|⟨q3,q6⟩
     ·exact False.elim (W.f3 _k2 6 q3 q0)
     ·exact False.elim (W.f3 _k2 13 q6 q0)
     ·exact False.elim (W.f3 _k2 12 q3 q0)
     ·exact W.g18 _k11 5 m7 q1 av ie x5 hw her cm x0 un bone u1 x4 x8 q6 bzero q0
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,j6⟩|⟨q0,q2,j6⟩|⟨q0,q2⟩
    ·exact False.elim (W.f3 _k2 14 q0 q4)
    ·exact False.elim (W.f3 _k2 15 q2 q4)
    ·exact False.elim (W.f3 _k2 16 q0 q4)
    ·exact W.g18 _k11 6 hw m7 ie av x5 x3 q1 hg h.q.hv.2 uv bone u1 x4 x8 q2 bzero q4
   ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,j6⟩|⟨q0,q2,j6⟩|⟨q0,q2⟩
    ·exact False.elim (W.f3 _k2 14 q0 q4)
    ·exact False.elim (W.f3 _k2 15 q2 q4)
    ·exact False.elim (W.f3 _k2 16 q0 q4)
    ·exact W.g18 _k11 7 m7 q1 av ie her x0 hw cm x5 bone un u1 x4 x8 q2 bzero q4
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,j6⟩|⟨q0,q2,j6⟩|⟨q0,q2⟩
    ·exact False.elim (W.f3 _k2 17 q0 q4)
    ·exact False.elim (W.f3 _k2 18 q2 q4)
    ·exact False.elim (W.f3 _k2 19 q0 q4)
    ·exact W.g18 _k11 8 hw m7 ie av x5 x3 q1 hg h.q.hv.2 uv bone u1 x4 x8 q2 bzero q4
   ·rcases costs53 mix hp with ⟨q0,q2⟩|⟨q0,q2,j6⟩|⟨q0,q2,j6⟩|⟨q0,q2⟩
    ·exact False.elim (W.f3 _k2 17 q0 q4)
    ·exact False.elim (W.f3 _k2 18 q2 q4)
    ·exact False.elim (W.f3 _k2 19 q0 q4)
    ·exact W.g18 _k11 9 q4 m7 ie un hw her x0 av cm q1 x5 bone u1 x4 x8 q2 bzero
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.pay.pos;have m9:=h.q.he.1;have x3:=h.q.hc;have x5:=h.q.hi;have x7:=h.q.ha;have u1:=h.cz;have u3:=h.b0;have u4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with q7|q7
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) q7 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q3:=q1
     obtain ⟨q5,y4⟩:=mixCell
     exact W.g19 _k13 0 hk m9 u4 x7 q1 x3 u3 ie x5 m8 av bone u1 wax0 hX y4 lmu bzero hg
    ·rcases nearDiv53 nuq with q0|⟨q0,q2⟩
     ·have q3:=q1
      have q5:=q1
      obtain ⟨j5,y5⟩:=mixCell
      exact W.g18 _k11 10 u4 hk x5 q1 x3 u3 ie m8 uv bone u1 wax0 hX y5 lmu m9 bzero hg
     ·have q3:=q1
      have q5:=q1
      obtain ⟨j5,y5⟩:=mixCell
      exact False.elim (W.f2 _k1 1 q2 wax0 hg)
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q3:=q1
     obtain ⟨q5,y4,y8,o4⟩:=mixCell
     exact W.g19 _k13 1 hk m9 u4 x7 q1 x3 u3 ie x5 m8 av bone u1 wax0 hg o4 xmu bzero wax1
    ·rcases nearDiv53 nuq with q0|⟨q0,q2⟩
     ·have q3:=q1
      have q5:=q1
      obtain ⟨j5,y5,o6,y6⟩:=mixCell
      exact W.g18 _k11 11 u4 hk x5 q1 x3 u3 ie m8 uv bone u1 wax0 hg y6 xmu m9 bzero wax1
     ·have q3:=q1
      have q5:=q1
      obtain ⟨j5,y5,o6,y6⟩:=mixCell
      exact False.elim (W.f2 _k1 2 q2 wax0 hg)
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q3:=q1
     obtain ⟨q5,y4,y8,o4⟩:=mixCell
     exact W.g19 _k13 2 hk m9 u4 x7 wax0 x3 u3 ie x5 m8 av bone u1 hg q1 xmu o4 lmu bzero
    ·rcases nearDiv53 nuq with q0|⟨q0,q2⟩
     ·have q3:=q1
      have q5:=q1
      obtain ⟨j5,y5,o6,y6⟩:=mixCell
      obtain ⟨q8,o3,w7,w8⟩:=jetCell
      rcases step53 k (21) with j9|j9
      ·rcases h.fix with o2|⟨o2,w1,w3⟩
       ·exact W.g18 _k11 12 hk ie u4 q7 lmu u3 q0 j9 m8 o2 ut u1 q1 xmu y6 h.q.hv.1 cm bzero
       ·rcases h.cash67 with t6|⟨t6,w4⟩
        ·exact False.elim (W.f1 _k0 0 o2 t6)
        ·rcases step53 a (5) with t7|t7
         ·rcases splitGap53 h.q.hp (by decide) (31) with o7|o7
          ·exact W.g18 _k11 13 um hk h.q.he.2 q0 q7 lmu u3 h.q.hv.2 u4 m8 u1 q1 xmu y6 bone o7 cm bzero
          ·exact W.g17 _k9 26 ie hk q7 j9 wax2 u3 m8 bone o7 u1 uv wax1 y6 u4 h.q.hv.1 cm bzero
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with o7|o7
          ·exact False.elim (W.f2 _k1 3 ay t7 o7)
          ·rcases splitGap53 h.q.hp (by decide) (31) with t4|t4
           ·exact W.g18 _k11 14 hk h.q.he.2 t4 q7 lmu u3 h.q.hv.2 m8 q0 um u1 q1 xmu y6 u4 bone cm bzero
           ·exact W.g19 _k13 3 o7 hk q7 j9 h.q.hv.1 wax2 u3 t4 w4 um bone u1 ie wax1 y6 ya u4 cm bzero
      ·rcases h.vCases with o2|⟨o2,w1,w3,w9,w5,m0⟩
       ·exact W.g18 _k11 15 j9 hk m9 o2 wax0 x3 x5 m8 bone u1 q1 xmu y6 lmu um hg bzero
       ·have vr:=hv o2
        exact W.g18 _k11 16 u4 hk ut wax0 x3 u3 x5 ie m8 uv w5 u1 q1 xmu y6 lmu hg bzero
     ·have q3:=q1
      have q5:=q1
      obtain ⟨j5,y5,o6,y6⟩:=mixCell
      exact False.elim (W.f2 _k1 4 q2 wax0 hg)
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q3:=q1
     obtain ⟨q5,y4,y8⟩:=mixCell
     exact W.g19 _k13 4 hk m9 u4 x7 q1 q7 u3 ie x5 m8 av bone u1 h.q.hr cm y8 xmu lmu bzero
    ·have q0:=q1
     have q3:=q1
     obtain ⟨q5,y4,y8⟩:=mixCell
     obtain ⟨j5,y5,o6⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with q8|q8
     ·rcases h.vCases with j9|⟨j9,t5,m1,m2,m3,m4⟩
      ·exact W.g17 _k9 27 hk h.q.hs m9 j9 q7 h.q.hr x5 m8 q8 u1 wax1 y8 wax0 ur cm bzero
      ·have vr:=hv j9
       exact W.g17 _k9 28 u4 hk uv q7 u3 x5 ie m8 j9 q8 u1 wax1 y8 wax0 rv cm bzero
     ·exact W.g17 _k9 29 hk h.q.hs m9 q8 x5 q7 un ie m8 bone u1 wax1 y8 wax0 rv cm
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q1|q1
   ·rcases nu2 with q0|q0
    ·exact W.g20 _k14 0 hk m9 u4 x7 q1 x5 u3 ie cm m8 av bone u1 y2 hX hL lmu3 q0 bzero q7
    ·exact W.g20 _k14 1 cm hk q0 x7 q1 u4 u3 m9 ie x5 bone u1 y2 m8 h.q.hr xmu3 av lmu3 bzero q7
   ·rcases nearDiv53 nuq3 with q0|⟨q0,q2⟩
    ·rcases nu2 with q3|q3
     ·exact W.g20 _k14 2 cm hk q1 x7 q3 u4 u3 m9 ie x5 bone u1 xmu3 m8 lmu2 y2 av lmu3 bzero q7
     ·exact W.g19 _k13 5 u4 hk x5 q1 ie u3 cm m8 uv bone u1 y2 q0 xmu3 lmu3 m9 q3 bzero q7
    ·rcases nu2 with q3|q3
     ·exact W.g19 _k13 6 q0 m9 lmu2 x7 q3 x5 u3 ie cm m8 av bone u1 u4 xmu2 y2 hk bzero q7
     ·exact W.g19 _k13 7 u4 q0 x5 xmu3 ie u3 m9 cm m8 bone u1 q2 hk rv y2 ur q3 bzero q7
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.pay.pos;have m9:=h.q.he.1;have x1:=h.q.hv.1;have x4:=h.q.hL;have x5:=h.q.hi;have x8:=h.q.hX;have u1:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,y9⟩|⟨q7,y9⟩|⟨q7,y9⟩
  ·have fresh73:4*(k-r+w)≤2*128 ∨ 4*(k-r+w)=3*128 ∧ -3*128≤yW ∨ 4*128≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl q7
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one q7) (mainY q7) (mainJ q7)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (W.f8 _k5 3 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (W.f8 _k5 4 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·obtain ⟨q1,q9,j8⟩:=mixCell
    exact W.g18 _k11 17 hw h.q.hv.1 bone av ie h.so h.q.hc h.b0 h.q.ha hg high.eq h.pay.pos h.cz wax1 h.q.hX j8 bzero wax0
   ·rcases fresh73 with q1|⟨q1,q9⟩|q1
    ·exact False.elim (W.f3 _k2 20 q1 wax0)
    ·exact W.g18 _k11 18 h.q.hv.1 high.eq h.so h.q.he.1 h.q.hi h.q.hc h.b0 av hg h.pay.pos bone un h.cz h.q.hL h.q.hX q9 bzero wax0
    ·exact False.elim (W.f3 _k2 21 wax0 q1)
   ·obtain ⟨q1,q9,j8,y1⟩:=jetCell
    obtain ⟨q0,q2,j6,o0⟩:=mixCell
    exact W.g18 _k11 19 h.b0 high.eq h.so h.q.he.1 h.q.hi h.q.hc h.q.hv.1 h.pay.pos av bone un h.cz wax1 wax2 o0 hg bzero wax0
   ·obtain ⟨q1,q9,j8⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (89) with q3|q3
     ·exact W.g18 _k11 20 h.q.hv.1 h.so q3 h.q.ha high.eq h.q.hc h.b0 h.pay.pos hg ie av q0 h.cz h.q.hL wax1 j8 bzero wax0
     ·rcases h.uCases with q5|⟨q5,y4,y8,o4,o9⟩
      ·rcases h.vCases with j5|⟨j5,y5,o6,y6,t1,t9⟩
       ·rcases step53 k (83) with q8|q8
        ·exact W.g17 _k9 30 ie h.pay.pos h.q.hv.1 q8 q7 h.b0 cm q3 h.so q5 q0 h.cz h.q.hL wax1 j8 bzero wax0
        ·exact W.g17 _k9 31 h.q.he.1 h.q.hi q3 q5 q7 j5 cm h.pay.pos q8 q0 h.cz h.q.hL wax1 j8 bzero wax0
       ·exact W.g18 _k11 21 ie high.eq h.q.hi h.so y5 h.pay.pos h.q.hc j5 h.b0 hg q5 q0 h.cz h.q.hL wax1 j8 bzero wax0
      ·rcases step53 r (91) with j5|j5
       ·exact W.g18 _k11 22 high.eq h.so y8 h.q.hv.1 h.q.hc j5 ie hg h.b0 um q0 h.cz h.q.hL wax1 j8 h.pay.pos bzero wax0
       ·exact W.g17 _k10 0 j5 h.q.hv.1 h.so uv q7 cm h.q.hi h.q.he.1 h.b0 q0 h.cz h.q.hL wax1 j8 h.pay.pos bzero wax0
    ·rcases step53 r (89) with q3|q3
     ·exact W.g18 _k11 23 h.q.hv.1 h.so bone h.q.ha high.eq h.q.hc h.b0 h.pay.pos hg q0 un ie h.cz h.q.hL wax1 j8 q3 wax0
     ·rcases h.vCases with q5|⟨q5,y4,y8,o4,o9,t2⟩
      ·rcases step53 k (83) with j5|j5
       ·exact W.g17 _k10 1 ie q0 bone j5 q7 h.b0 cm q3 h.so un h.pay.pos h.cz h.q.hL wax1 j8 h.q.hv.1 wax0
       ·exact W.g17 _k10 2 bone h.q.hi q3 j5 q7 q5 cm q0 un h.pay.pos h.cz h.q.hL wax1 j8 h.q.he.1 wax0
      ·exact False.elim (W.f2 _k1 5 q0 un o9)
   ·rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j8,y1⟩|⟨q1,q9,j8,y1⟩|⟨q1,q9,j8,y1,o5⟩|⟨q1,q9,j8,y1,o5⟩
    ·rcases h.cash67 with q0|⟨q0,q2⟩
     ·exact False.elim (W.f1 _k0 0 q1 q0)
     ·obtain ⟨q3,q6,y0,_⟩:=mixCell
      exact W.g18 _k11 24 q9 cm high.eq ie bone q7 lm q2 high.w2 h.q.he.1 av h.cz wax1 h.q.hX y0 h.q.hi wax0
    ·obtain ⟨q0,q2,j6,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (42) with q3|q3
     ·rcases step53 p (373) with q5|q5
      ·exact False.elim (W.f9 _k6 0 y1 h.q.hv.1 h.q.hv.2 q9 q5 high.eq q7 h.q.he.2 q3 wax0)
      ·exact W.g18 _k11 25 av j8 q3 h.q.ha high.eq h.q.hc hg q5 h.q.hv.2 q1 h.q.hv.1 h.cz wax1 h.q.hX j6 bzero wax0
     ·rcases h.vCases with q5|⟨q5,y4,y8,o4,o9,t2⟩
      ·rcases step53 p (399) with j5|j5
       ·exact W.g18 _k11 26 y1 high.eq q5 j5 ie q7 q9 cm q1 ut h.cz wax1 h.q.hX j6 q3 bzero wax0
       ·exact W.g18 _k11 27 high.eq h.q.he.1 q5 q3 q7 cm j5 h.q.hi q1 ut h.cz wax1 h.q.hX j6 q9 bzero wax0
      ·exact W.g18 _k11 28 y1 high.eq high.w2 q5 h.q.hi q7 ie cm uv q1 h.cz wax1 h.q.hX j6 y4 bzero wax0
    ·rcases h.vCases with q0|⟨q0,q2,j6,o0,t0,t8⟩
     ·obtain ⟨q3,q6,y0,_⟩:=mixCell
      exact W.g18 _k11 29 y1 cm h.q.ha lm q7 h.q.hi q9 q0 q1 ut h.cz wax1 h.q.hX y0 high.eq bzero wax0
     ·exact False.elim (W.f6 _k3 3 h.q.hi j8 high.w2 h.q.he.2 q0 q2)
    ·obtain ⟨q0,q2,j6,_⟩:=mixCell
     exact W.g18 _k11 30 y1 h.q.hv.1 cm high.eq lm q9 q7 h.q.he.1 q1 ut h.cz wax1 h.q.hX j6 ie bzero wax0
    ·obtain ⟨q0,q2,j6,_⟩:=mixCell
     exact W.g18 _k11 31 y1 h.q.he.1 h.q.hv.1 q9 high.eq q7 cm lm q1 ut h.cz wax1 h.q.hX j6 ie bzero wax0
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j8,y1⟩|⟨q1,q9,j8,y1⟩|⟨q1,q9,j8,y1,o5⟩|⟨q1,q9,j8,y1,o5⟩
     ·rcases h.cash67 with q0|⟨q0,q2⟩
      ·exact False.elim (W.f1 _k0 0 q1 q0)
      ·obtain ⟨q3,q6⟩:=mixCell
       exact W.g18 _k12 0 q9 cm high.eq ie bone q7 lm q2 high.w2 h.q.he.1 av h.cz h.q.hL h.q.hX q6 h.q.hi wax0
     ·obtain ⟨q0,q2⟩:=mixCell
      exact W.g18 _k12 1 y1 high.eq h.q.hi q9 h.q.he.1 q7 cm h.q.hv.1 q1 ut h.cz h.q.hL h.q.hX q2 high.w2 bzero wax0
     ·rcases h.vCases with q0|⟨q0,q2,j6,o0,t0,t8⟩
      ·obtain ⟨q3,q6⟩:=mixCell
       exact W.g18 _k12 2 y1 cm h.q.ha lm q7 h.q.hi q9 q0 q1 ut h.cz h.q.hL h.q.hX q6 high.eq bzero wax0
      ·exact False.elim (W.f6 _k3 3 h.q.hi j8 high.w2 h.q.he.2 q0 q2)
     ·obtain ⟨q0,q2⟩:=mixCell
      exact W.g18 _k12 3 y1 h.q.hv.1 h.q.he.1 high.eq lm q7 q9 cm q1 ut h.cz h.q.hL h.q.hX q2 ie bzero wax0
     ·obtain ⟨q0,q2⟩:=mixCell
      exact W.g18 _k12 4 y1 h.q.hv.1 cm q9 h.q.he.1 q7 high.eq lm q1 ut h.cz h.q.hL h.q.hX q2 ie bzero wax0
    ·rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j8,y1⟩|⟨q1,q9,j8,y1⟩|⟨q1,q9,j8,y1,o5⟩|⟨q1,q9,j8,y1,o5⟩
     ·rcases h.cash67 with q0|⟨q0,q2⟩
      ·exact False.elim (W.f1 _k0 0 q1 q0)
      ·obtain ⟨q3,q6⟩:=mixCell
       exact W.g18 _k12 5 q9 cm h.q.he.1 ie high.eq q7 bone q2 high.w2 lm av h.cz h.q.hL h.q.hX q6 h.q.hi ge8
     ·obtain ⟨q0,q2⟩:=mixCell
      exact W.g18 _k12 6 y1 high.eq h.q.hv.1 q9 h.q.he.1 q7 cm h.q.hi high.w2 q1 ut h.cz h.q.hL h.q.hX q2 bzero ge8
     ·rcases h.vCases with q0|⟨q0,q2,j6,o0,t0,t8⟩
      ·obtain ⟨q3,q6⟩:=mixCell
       exact W.g18 _k12 7 y1 h.q.hi cm h.q.ha q7 lm q9 q0 q1 ut h.cz h.q.hL h.q.hX q6 high.eq bzero ge8
      ·exact False.elim (W.f6 _k3 4 high.w2 j8 h.q.hi h.q.he.2 q0 q2)
     ·obtain ⟨q0,q2⟩:=mixCell
      exact W.g18 _k12 8 y1 lm h.q.he.1 high.eq q9 q7 h.q.hv.1 cm q1 ut h.cz h.q.hL h.q.hX q2 ie bzero ge8
     ·obtain ⟨q0,q2⟩:=mixCell
      exact W.g18 _k12 9 y1 h.q.hv.1 cm q9 h.q.he.1 q7 high.eq lm q1 ut h.cz h.q.hL h.q.hX q2 ie bzero ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q7 with q1|⟨q1,q9⟩|q1
   ·exact W.g18 _k12 10 av high.eq m9 y9 x1 q1 h.b0 x5 h.so m8 bone un u1 x4 x8 y2 bzero q7
   ·exact W.g18 _k12 11 h.so x5 av y9 high.eq m9 h.b0 m8 q7 x1 bone un u1 q9 x8 y2 bzero q1
   ·rcases h.mains60 high with ⟨q0,q2⟩|⟨q0,q2,j6,o0⟩|⟨q0,q2,j6,o0⟩|⟨q0,q2,j6,o0,t0⟩|⟨q0,q2,j6,o0,t0⟩
    ·exact W.g18 _k12 12 q2 y9 x5 h.pay.floor m9 lm high.w2 ie q7 bone av u1 x4 x8 y2 high.eq q1
    ·rcases splitGap53 h.q.hp (by decide) (85) with q3|q3
     ·rcases step53 r (170) with q5|q5
      ·exact False.elim (W.f7 _k4 0 x1 h.q.hv.2 q5 lm q2 q7 high.eq h.q.ha)
      ·exact W.g18 _k12 13 o0 high.eq q5 y9 ie q7 j6 high.w2 q0 ut u1 x4 x8 y2 q3 bzero q1
     ·exact W.g18 _k12 14 o0 q2 x5 y9 q3 j6 q7 high.eq q0 ut u1 x4 x8 y2 ie bzero q1
    ·rcases h.vCases with q3|⟨q3,q6,y0,j7,t3,w0⟩
     ·exact W.g18 _k12 15 o0 y9 q7 h.q.ha lm x5 q2 q3 q0 ut u1 x4 x8 y2 high.eq bzero q1
     ·exact False.elim (W.f6 _k3 5 q3 j6 x5 h.q.he.2 high.w2 q6)
    ·exact W.g18 _k12 16 o0 lm x1 high.eq q2 q7 y9 ie m9 q0 ut u1 x4 x8 y2 bzero q1
    ·exact W.g18 _k12 17 o0 y9 m9 q2 ie high.eq q7 x1 lm q0 ut u1 x4 x8 y2 bzero q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q7 with q1|⟨q1,q9,j8⟩|q1
   ·exact W.g18 _k12 18 av y9 m9 q1 x1 high.eq h.b0 x5 h.so m8 bone un u1 x4 x8 y2 bzero q7
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·exact W.g18 _k12 19 m8 y9 x5 av h.q.ha high.eq m9 h.b0 ie q7 q0 h.so u1 q9 j8 y2 bzero q1
    ·exact W.g18 _k12 20 q0 y9 x5 av m9 high.eq high.w2 h.b0 bone h.so un m8 u1 q9 j8 y2 x1 q7
   ·exact W.g18 _k12 21 q1 q7 x5 lm ie high.eq h.pay.floor m9 cm high.w2 av bone u1 x4 x8 y2 bzero
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact W.g18 _k12 22 av high.eq m9 x5 y9 lm h.b0 ie h.so m8 bone un u1 x4 x8 y2 bzero q7

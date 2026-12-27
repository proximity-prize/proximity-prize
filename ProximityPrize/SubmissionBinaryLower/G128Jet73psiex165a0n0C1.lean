import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F416_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def iT:=m 4 (a (s v3 v4) v7)
def iU:=a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v16)
def iV:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)
def iW:=a (a (a (a (a (a (a (m 256007009280000 (s v0 v1)) (m 245693070751744 v1)) (m (-243386312857600) v2)) (m 55112996127376 v3)) (m 142506449632624 (s v4 v5))) (m (-197619445760000) v6)) (m (-38829730872944) (s v7 v5))) (m 5794120758855 v8)
def iX:=m 4 (a (s v0 v1) v2)
def iY:=m (-2) (k 128)
def iZ:=s (m 8 v3) (m 4 v7)
def j0:=m 2 (k 128)
def j1:=m 3 (k 128)
def j2:=s (m 4 v11) (m 2 (a v4 v0))
def j3:=s (s (s (a (m 5 (a (a iZ v17) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)
def j4:=m (-3) (k 128)
def j5:=m 2 v11
def j6:=s (a (a (s (m 2 v4) v7) z1) v6) v17
def j7:=m (-4) (k 128)
def j8:=s v10 (m 2 v5)
def j9:=m 4 (s (s (a v17 j5) v7) v4)
def ja:=m 4 (s (s (a v18 j5) v7) v4)
def jb:=s v0 (m 2 v1)
def jc:=s (a (m 3 v6) v2) (m 2 v0)
def jd:=s (s iZ (k 34)) (m 31 v0)
def je:=m 4 (k 128)
def jf:=m (-6) (k 128)
def jg:=m 4 (a (s v3 v5) v4)
def f3:=L (k 2) v0
def ea:=L v0 z0
def hd:=L v0 (k 128)
def hW:=L (m 4 v1) v0
def i4:=L (k 128) v1
def gO:=L (m 4 v0) v1
def ii:=L v1 j0
def fr:=L (k 128) v0
def iz:=L v1 j1
def iI:=L v1 z0
def gS:=L jb (m 4 z0)
def gT:=L v0 (k 174)
def gU:=L (m 4 (a (k 43) z1)) jb
def b8:=L z0 v1
def gY:=L (s v1 (m 2 v0)) (m 4 (k 43))
def h0:=L (a (k 174) z1) v1
def h1:=L (m 4 (a (k 44) z1)) jb
def h3:=L z1 v1
def h6:=L v0 (k 180)
def h9:=L (a jb z1) v2
def he:=L v2 jb
def hg:=L v0 (s v1 (m 2 v2))
def hj:=L (a (s v1 (m 2 v2)) z1) v0
def hr:=E iX (n (k 128))
def hv:=L iX iY
def d9:=L iX z0
def dK:=E iX j0
def ep:=L j1 iX
def fc:=E iX (k 128)
def eu:=L iX (k 128)
def gK:=L j0 iX
def fh:=L (m 5 (k 128)) iX
def fi:=L (m 7 (k 128)) iX
def b:=L z0 v0
def hY:=L (a v1 v0) v2
def hZ:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def i0:=L (k 3) v5
def i1:=L (k 128) v4
def i2:=L (m 2 (a (k 42) z1)) (s v3 v2)
def i3:=L v3 (k 86)
def i5:=G (m 2 (s (m 3 v1) (m 2 v0))) (a (m 3 (s v2 v3)) v4)
def bX:=L v5 z0
def i6:=L v4 z1
def i7:=L (k 2) (s (a (m 3 v4) v5) (m 2 v3))
def e:=L z0 v2
def i8:=L (s v1 v4) (m 2 (k 42))
def i9:=L (s (a (a (s (m 2 v1) v2) z1) v3) v4) (s (a (m 3 v3) v5) (m 2 v0))
def ia:=L v2 (s (a (m 2 v1) v0) (m 4 v5))
def gN:=L v3 z1
def ib:=E v5 z1
def ic:=E v4 z1
def fj:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def fk:=L v4 (a v5 v1)
def t:=L z0 v6
def fl:=L (a (a (s (m 8 v3) (m 4 v4)) v7) v6) (s (a (k 34) (m 31 v1)) z1)
def fm:=L (a v1 v0) z1
def fo:=L (s (m 2 v4) (m 2 v1)) v7
def ie:=E jg (k 128)
def ig:=E jg j0
def ih:=L j1 jg
def ij:=L (a v0 z1) v1
def ik:=E v1 (s (a (m 2 v2) v3) v0)
def b0:=L z0 v4
def gP:=L (a v5 v6) z1
def il:=L (a (s (m 4 v6) (m 3 v5)) v4) (s (m 2 v7) v1)
def fp:=L z0 v3
def im:=E (m 4 (a (s v7 v0) v1)) (m 0 (k 128))
def fq:=L (k 128) v2
def io:=L (a v2 v0) z1
def ip:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 128))
def iq:=L (a v4 z1) v5
def ir:=L (a (s (m 4 v0) (m 3 v2)) v6) (s (m 2 v3) v5)
def it:=E v5 (s (a (m 2 v7) v1) v4)
def iu:=L (k 128) v7
def iv:=L v0 (k 69)
def gQ:=E v1 (s (a (m 2 v2) v3) v4)
def iw:=L (a (s (m 4 v6) (m 3 v5)) v7) (s (m 2 v0) v1)
def gR:=L z0 v7
def ix:=E (m 4 (a (s v0 v4) v1)) j1
def iy:=L (a v5 v6) (a (a (s (s (a (s (m 2 v7) v1) (m 3 v0)) (m 4 v8)) v6) v3) v0)
def f:=L z0 v8
def ey:=L v5 z1
def iA:=L (s v4 v5) (m 2 (k 57))
def iB:=E (m 4 (a (s v7 v4) v1)) j1
def iC:=L (a v0 v1) z1
def iD:=E v2 (s (a (m 2 v3) v4) v5)
def iE:=L (a (s (m 4 v1) (m 3 v0)) v6) (s (m 2 v7) v2)
def iF:=L v8 z1
def iG:=L (a v5 z1) v2
def iH:=L (s (a (a (s (m 2 v5) v2) z1) v8) v4) (s (a (m 3 v8) v1) (m 2 v0))
def iJ:=L (k 128) v3
def iK:=E (m 4 (a (s v7 v5) v2)) j1
def iL:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v0) (m 4 v1)) v2) v3)) (m 15 v3)) (m 42 v4)) (k 31)) (m 15 v2)) (m 20 (s (a (a (s (m 2 v5) v1) z1) v3) v2))) (m 2 v6)
def iM:=L (a v4 v7) z1
def iN:=L z0 (s (a (s (m 2 v5) v1) v3) v2)
def iO:=L v6 (k 373)
def iP:=E v1 (s (a (m 2 v8) v2) v5)
def iQ:=E v8 (k 128)
def iR:=L (s v5 v3) (m 2 (k 42))
def iS:=E (m 4 (a (s v0 v5) v1)) (m 6 (k 128))
def w:=T (a (a (a (a (a (a (a iW (m 3609249695744 v9)) (m 5352353241984 v10)) (m 65793279985422 v11)) (m 7700053156653 v12)) (m 1686254028921 v13)) (m 4648670631473 v14)) (m 1110467012072 v15)) z0
def eb:=E (a (s v3 v4) v7) z0
def bt:=L v6 v4
def J:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def bG:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def c:=L v1 v0
def M:=L z0 v9
def bj:=L z0 v10
def b6:=L z0 v11
def g:=L z0 v12
def bo:=L z0 v13
def gi:=L z0 v14
def gj:=L z0 v15
def bk:=L (m 0 (k 128)) v15
def b3:=L (k 128) v11
def bQ:=L (m 0 (k 128)) v14
def bw:=L v7 (a v4 v0)
def bH:=L (a (a v6 v0) v2) z1
def N:=L v10 z0
def d:=L (m 2 v5) v10
def cZ:=L (s (m 5 jd) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def x:=L (n (k 128)) v12
def b7:=L j7 v13
def bc:=L iY v15
def b4:=E iT (k 128)
def dA:=L z0 (a (a v3 v7) v0)
def cq:=L v5 (a v3 v0)
def bI:=L (a v2 v5) z1
def dB:=L (m 3 iT) v13
def gk:=L iY v14
def dC:=L (m 2 v2) (a v3 v0)
def bp:=L j7 v15
def ec:=L iT (n (k 128))
def gV:=L (a jf (m 1 iT)) v14
def gW:=L (a j7 (m 0 iT)) v15
def gX:=L iT iY
def bf:=L v16 (a (a (m 2 v4) v0) z1)
def bP:=L v6 z1
def d0:=L v3 (s v16 (m 2 v7))
def V:=L j4 v14
def bR:=L v2 z0
def gl:=L (k 2) v4
def dD:=L (a v0 v2) z1
def gm:=E v16 z1
def ed:=L (s iV (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def ee:=L z0 (a iU (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def d1:=L z0 (a iU (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def dE:=L (s iV (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def d2:=L z0 (a iU (m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 (s z1 v6))) v6) z1)))
def gZ:=L z0 v16
def d3:=L z0 (a (m 6 iU) (m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def d4:=L z0 (a (m 12 iU) (m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def ef:=L v16 (m 2 v4)
def dF:=L (a v4 (m 2 v7)) (m 2 v16)
def eg:=L (s iV (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def eh:=L (s iV (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def ei:=L (s iV (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def d5:=L (s (a (s (m 5 (a (a iZ v16) v6)) (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bK:=L z0 v5
def cr:=L (m (-8) (k 128)) v13
def bx:=L jf v14
def cj:=E iT j0
def cs:=L (m (-12) (k 128)) v13
def ck:=L j1 iT
def r:=T (a (a (a (a (a (a (a (a (a iW (m 243386312857600 v6)) (m 3609249695744 v9)) (m 5352353241984 v10)) (m (-78310390724027) v11)) (m 65793279985422 v12)) (m 7700053156653 v13)) (m 1686254028921 v14)) (m 4648670631473 v15)) (m 1110467012072 v16)) z0
def f4:=L (s j5 v0) v4
def b9:=L (a v0 v2) v6
def h2:=L (n v0) v3
def bb:=L (n (k 128)) v13
def ej:=L (a (m (-12) (k 128)) (m 3 iT)) v14
def gn:=L (a jf (m 1 iT)) v15
def bu:=L j7 v16
def ba:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def h4:=L z0 iT
def bE:=L jf v15
def ct:=L (m (-12) (k 128)) v14
def ek:=L (a (k 128) v6) v4
def el:=L v11 v4
def go:=L (s (m 3 iT) (m 15 (k 128))) v14
def h5:=L j0 iT
def bB:=E v3 (s v4 v7)
def bh:=E v11 (k 128)
def h7:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def ce:=L (m 2 v5) (a v4 v0)
def gp:=L je v16
def b2:=L (s v11 (k 128)) v8
def gq:=L (m 6 (k 128)) v15
def h8:=L je v13
def gr:=L (m 2 v2) v4
def em:=L (m 9 (k 128)) v14
def gs:=L (m 4 (a z0 z1)) j8
def ha:=L v3 (k 70)
def f5:=L (m 2 (a (k 57) z1)) (s v4 v6)
def bd:=L iY v16
def d6:=E iT j1
def hb:=L (a (k 70) z1) v3
def hc:=L v3 (k 83)
def gu:=L (a (k 89) z1) v4
def dG:=L (m 0 (k 128)) v16
def dH:=E iT (m 5 (k 128))
def hf:=L (a (k 83) z1) v3
def d7:=L (a (a jd v16) v6) v9
def cu:=L (s v16 v17) (a (m 2 v4) (m 2 v0))
def cv:=L (s (a (a (s (m 5 (a (a iZ v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def cw:=L (a v2 (m 3 v5)) v16
def cx:=L z0 (s v16 v17)
def gv:=L iT z0
def f6:=L (a j5 v17) (a v7 v4)
def cd:=L z0 v17
def bn:=L (a v2 (m 3 v5)) v17
def f7:=L v7 v4
def bV:=L (a (a jd v17) v6) v9
def bJ:=L j7 v14
def hh:=L (m 5 (k 128)) iT
def d8:=L (m 7 (k 128)) iT
def bS:=L j2 v17
def hi:=L v17 (k 128)
def gw:=L (m (-5) (k 128)) v14
def dI:=L (s v17 (k 128)) v13
def gx:=L j0 v14
def hk:=L v17 j0
def gy:=L j0 v13
def hl:=L v17 j1
def hm:=L (a v4 z1) v7
def b5:=E v7 (s (a j5 v17) v4)
def hn:=L (m (-9) (k 128)) v14
def f8:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v17) v0)
def ho:=L (a z0 z1) v0
def hp:=L (a (k 69) z1) v3
def hq:=L v17 z1
def hs:=L (k 2) v17
def f9:=L (k 3) v17
def gz:=L (k 2) v10
def ht:=E iT je
def hu:=L v4 (k 89)
def gA:=E v17 z1
def gB:=E v2 z1
def bT:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def br:=G (m 2 (s (m 3 v4) j5)) (a (m 3 (s v17 v0)) v6)
def cf:=L (s (a (a (s (m 5 (a (a iZ v17) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def gC:=L (s v4 v6) (m 2 (k 42))
def bL:=L j4 v15
def bM:=E iT (m 6 (k 128))
def gD:=L v3 (k 106)
def cy:=L (m 2 (a (k 42) z1)) (s v4 v6)
def gE:=L j8 (m 4 (k 42))
def fa:=L (a (k 106) z1) v3
def hw:=L j8 (m 4 (k 43))
def hx:=L (m 4 (a (k 43) z1)) j8
def gF:=L (s v4 v6) (m 2 (k 43))
def hy:=L j8 (m 4 (k 44))
def hz:=L (a (k 86) z1) v4
def hA:=L (a (k 180) z1) v10
def en:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def hB:=L (m 2 (a (k 43) z1)) (s v4 v6)
def hC:=L jc j6
def hD:=L (a (k 373) z1) v9
def dJ:=L (s j3 (m 20 j6)) (m 2 v9)
def hE:=L v9 (k 399)
def gG:=L z0 (s (a (s (m 2 v4) v7) v6) v17)
def hF:=L (a (k 399) z1) v9
def eo:=L (s j3 (m 20 jc)) (m 2 v9)
def hG:=L (k 2) jc
def cz:=L (s (s (a (m 5 (a (a iZ v17) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def cA:=L j6 z0
def dL:=L (m (-8) (k 128)) v14
def dM:=L (m 8 (k 128)) iT
def cM:=E v8 v11
def hH:=L iT (m 9 (k 128))
def cN:=E v11 j0
def hI:=E iT (m 10 (k 128))
def dN:=L (m 11 (k 128)) iT
def gH:=L j5 (m 3 v8)
def hJ:=L iT (m 15 (k 128))
def fb:=E v11 j1
def hK:=L (m 17 (k 128)) iT
def hL:=L je v8
def hM:=L je v11
def dO:=L j9 v18
def hN:=L v18 (k 128)
def er:=L (s v18 (k 128)) v13
def hO:=L v18 j0
def hP:=L v18 j1
def hQ:=L (a iY (m 2 v18)) v15
def fd:=L v17 (s (m 4 v11) (k 128))
def es:=L (a j4 (m 3 v19)) v14
def hR:=L j2 v19
def et:=L (a iY (m 0 v17)) v16
def gI:=L j2 v18
def bW:=L j0 v11
def gJ:=L (m 4 v11) v13
def dP:=L (a iY (m 2 v17)) v15
def hS:=L (a j4 (m 3 v18)) v14
def ev:=L (a iY (m 0 v19)) v16
def ew:=L (a iY (m 2 v19)) v15
def dQ:=L (a j4 (m 3 v20)) v14
def hT:=L j9 v20
def hU:=L (a iY (m 0 v18)) v16
def hV:=L j9 v19
def cl:=L ja v19
def cB:=L z0 v18
def gL:=L (a j4 (m 3 v17)) v14
def cC:=L (s v19 (k 128)) v13
def gM:=L (a iY (m 2 v20)) v15
def cm:=L (a v2 (m 3 v5)) v18
def fe:=L ja v20
def ff:=L j2 v20
def hX:=L ja v17
def fg:=L (a iY (m 0 v20)) v16
def h:Int:=7700053156653
def i:Int:=1110467012072
def j:Int:=1686254028921
def l:Int:=4648670631473
def o:Int:=65793279985422
def q:Int:=5794120758855
def y:Int:=0x96166a46800
def z:Int:=5058762086763
def A:Int:=23100159469959
def B:Int:=0xb384133f152a
def D:Int:=0xcaf0f15c293
def I:Int:=3331401036216
def U:Int:=3609249695744
def W:Int:=0xfcf258762d5
def b1:Int:=5352353241984
def be:Int:=30941815584768
def bg:Int:=51838359379840
def bi:Int:=0x9d908235800
def bl:Int:=1804624847872
def bm:Int:=46486006137856
def bq:Int:=0xe9a93575280
def bs:Int:=92972012275712
def bv:=-31824497510564
def bz:Int:=0x5e4b1dfe3f00
def bA:Int:=18046248478720
def bC:Int:=0x7ed619a60c00
def bD:Int:=0x8d70acfd5e80
def bF:Int:=21817354704640
def bN:Int:=0x7cdfc9914800
def bO:Int:=427619903870720
def bU:Int:=0xb86708994d00
def bY:=-95473492531692
def bZ:Int:=31491724844800
def ca:Int:=3163915519520
def cb:Int:=45766867097600
def cc:Int:=67584221802240
def cg:Int:=31824497510564
def ch:Int:=498383162745600
def ci:Int:=65452064113920
def cn:Int:=2271161385248
def co:Int:=80994576655872
def cp:Int:=93942727000320
def cD:Int:=0x407972d7fb000
def cE:Int:=0xdd5bcab89800
def cF:Int:=0xdf74e034b800
def cG:Int:=21000303805184
def cH:Int:=31314242333440
def cI:Int:=43004291616000
def cJ:Int:=773163230188800
def cK:Int:=775560777695836
def cL:Int:=902312423936
def cO:Int:=0x76442f551100
def cP:Int:=0x7eb2f0eaf300
def cQ:Int:=0x82f68fea6f00
def cR:Int:=0x939644532b74
def cS:Int:=0x9f1ac3d7a700
def cT:Int:=0xdcd8126cc41
def cU:Int:=1338088310496
def cV:Int:=25157331248128
def cW:Int:=47998496023808
def cX:Int:=54138745436160
def cY:Int:=58312434552064
def da:Int:=0x81f565d98480
def db:Int:=0x8812504c51ec
def dc:Int:=0xa122bd440e80
def dd:Int:=0xa421324d1000
def de:Int:=0xab9553b49c80
def df:Int:=0xb3bbdcdd8000
def dg:Int:=0xba9d9154e80
def dh:Int:=0xc640f80a500
def di:Int:=0xdd3289046b00
def dj:Int:=0xdfc7655a5dc
def dk:Int:=0xe1506b077c00
def dl:Int:=20609535849472
def dm:Int:=22290180619520
def dn:Int:=27069372718080
def dp:Int:=29796962548960
def dq:Int:=31705513420768
def dr:Int:=36092496957440
def ds:Int:=390105671873280
def dt:Int:=451156211968
def du:Int:=50052405173760
def dv:Int:=52230652434688
def dw:Int:=72516269965172
def dx:Int:=81069705623808
def dy:Int:=83678762587717
def dz:Int:=8961602937728
def dR:=-0xb7bd2738daac
def dS:=-31701454907300
def dT:=-80994576655872
def dU:Int:=0x63bb4fb59200
def dV:Int:=0x886f53252a00
def dW:Int:=0xa7d58c03c650
def dX:Int:=0xae53018bde45
def dY:Int:=0xc8d9a299300
def dZ:Int:=0xd494d36e200
def e0:Int:=0xe2b50521b00
def e1:Int:=0xe450f0c202cf
def e2:Int:=4014264931488
def e3:Int:=412395852492800
def e4:Int:=62562288327680
def e5:Int:=7515488539504
def e6:Int:=78363533059584
def e7:Int:=85753512884224
def e8:Int:=9297341262946
def e9:Int:=94632766412800
def ez:=-0xfcf258762d5
def eA:=-55112996127376
def eB:Int:=0x71a6e552fa00
def eC:Int:=0x86ade78ff900
def eD:Int:=0x8a0421557700
def eE:Int:=0xab8700c00c00
def eF:Int:=0xb7eb1040b100
def eG:Int:=21098215664384
def eH:Int:=23243353157365
def eI:Int:=2678262402816
def eJ:Int:=26832416878080
def eK:Int:=28970603794275
def eL:Int:=30567850321393
def eM:Int:=320737653330688
def eN:Int:=328966399927110
def eO:Int:=33040529771776
def eP:Int:=38500265783265
def eQ:Int:=40514849084160
def eR:Int:=48175859902720
def eS:Int:=52776632015360
def eT:Int:=5552335060360
def eU:Int:=60745932491904
def eV:Int:=67495480546560
def eW:Int:=70858002006528
def eX:Int:=8431270144605
def eY:Int:=90295835654720
def eZ:Int:=9084645540992
def f0:Int:=94475174534400
def f1:Int:=94832014506240
def f2:Int:=97713833226240
def fs:=-0xdcfe0ee93200
def ft:=-4779192098560
def fu:=-5794120758855
def fv:Int:=0x5b370de27bb4
def fw:Int:=0x77229992473c
def fx:Int:=0x7cd4df6ca100
def fy:Int:=0x8f5dbf0c2000
def fz:Int:=0x902d9f5376c8
def fA:Int:=0x9346cd7f7f3c
def fB:Int:=0xb33a3b2a09c0
def fC:Int:=0xd364d56a1400
def fD:Int:=0xe45e54d3a810
def fE:Int:=0xf35bb4c1f8c
def fF:Int:=0xf65200c70000
def fG:Int:=17677622442777
def fH:Int:=21246998901744
def fI:Int:=26950574351360
def fJ:Int:=27892023788838
def fK:Int:=28060458646656
def fL:Int:=291439130157056
def fM:Int:=29251280854400
def fN:Int:=301773876377600
def fO:Int:=333187633545152
def fP:Int:=35630292448256
def fQ:Int:=36506787018240
def fR:Int:=38012057463072
def fS:Int:=383876640083040
def fT:Int:=39863603183360
def fU:Int:=41538995855280
def fV:Int:=4422352126720
def fW:Int:=46133904732564
def fX:Int:=46570267917184
def fY:Int:=48325995991328
def fZ:Int:=484852120384092
def g0:Int:=50082328892288
def g1:Int:=51569692641280
def g2:Int:=527777019415936
def g3:Int:=57850230042880
def g4:Int:=58324141722880
def g5:Int:=60743005699200
def g6:Int:=66743617033940
def g7:Int:=6813484155744
def g8:Int:=72599283975680
def g9:Int:=73266994811648
def ga:Int:=76668867343232
def gb:Int:=82144263188480
def gc:Int:=91533233168500
def gd:Int:=92400637879836
def gf:Int:=95104364721900
def gg:Int:=952932081376
def gh:Int:=98543499112960
@[reducible] def c0:List FQ.C:=[p [f3,ea] [1,1],p [ea,f3] [1,1]]
@[reducible] def c1:List FQ.C:=[p [hd,hW,i4] [1,1,4],p [gO,ii,fr] [1,1,4],p [gO,fr,iz] [1,4,1],p [f3,iI,gS] [1,2,1],p [gT,gU,b8] [1,1,2],p [ea,gY,h0] [2,1,1],p [h1,h3,h6] [1,2,1]]
@[reducible] def c2:List FQ.C:=[p [h9,he] [1,1],p [hg,hj] [1,1],p [hr,hv] [-1,1],p [d9,dK] [1,-1],p [d9,ep] [1,1],p [fc,d9] [-1,1],p [fc,dK] [1,-1],p [fc,ep] [1,1],p [eu,gK] [1,1],p [d9,gK] [1,1],p [dK,ep] [1,1],p [eu,ep] [1,1],p [d9,fh] [1,1],p [eu,fh] [1,1],p [dK,fh] [1,1],p [d9,fi] [1,1],p [eu,fi] [1,1],p [dK,fi] [1,1]]
@[reducible] def c3:List FQ.C:=[p [b,hY,hZ,i0,i1,i2,i3] [3,3,1,3,4,2,8],p [fr,i5,bX,i6,i7,e,i8] [8,2,3,19,3,6,12],p [b,i9,ia,gN,ib,ic] [1,1,1,2,-3,1]]
@[reducible] def c4:List FQ.C:=[p [fj,fk,t,fl,fm,e,fo,b,ie] [2,4,1,1,43,2,1,51,-1],p [fj,fk,t,fo,fl,e,b,fm,ig] [2,4,1,1,1,2,51,43,-1],p [fj,fk,t,fo,fl,e,b,fm,ih] [2,4,1,1,1,2,51,43,1],p [ij,ik,b0,gP,t,il,fp,im,fq] [5,-1,2,6,14,2,1,1,2],p [b,b8,io,ip,t,iq,ir,it,iu] [14,1,6,1,2,5,2,-1,2],p [iv,gQ,gP,t,fp,iw,gR,fq,ix] [20,-4,24,56,4,8,8,8,-1]]
@[reducible] def c5:List FQ.C:=[p [ea,gQ,iy,f,fp,t,ey,fq,iA,iB] [8,-6,2,8,4,4,8,12,10,1],p [iC,iD,iE,iF,iG,t,iH,iJ,b8,iK] [2,-2,2,4,2,2,2,4,8,1],p [iL,gR,iM,iN,iO,iP,iQ,gN,iR,iS] [1,42,42,15,2,25,50,20,5,-10]]
@[reducible] def c6:List FQ.C:=[p [w,eb,bt,J,bG,f,c,b,M,bj,e,b6,g,bo,gi,gj] [1,eA,bg,cp,bg,q,y,eD,U,b1,eR,o,h,j,l,i],p [w,eb,bt,J,bG,f,c,b,M,bj,e,g,bo,gi,bk,b3] [1,eA,bg,cp,bg,q,y,eD,U,b1,eR,h,j,l,i,o],p [w,eb,bt,J,bG,f,c,b,M,bj,e,g,bo,bQ,gj,b3] [1,eA,bg,cp,bg,q,y,eD,U,b1,eR,h,j,l,i,o],p [w,eb,bt,J,bG,f,c,b,M,bj,e,g,bo,bQ,bk,b3] [1,eA,bg,cp,bg,q,y,eD,U,b1,eR,h,j,l,i,o],p [w,b3,bw,bH,f,c,J,e,b0,N,d,cZ,x,b7,bQ,bc,b4] [3,B,0xcdc8d6acb600,eM,W,be,0xf77e08b3ed00,0x7a9e3f22a500,f0,dk,dc,U,A,z,D,I,-77427244052972],p [w,b3,bw,bH,f,c,J,e,b0,N,d,cZ,x,b7,bQ,bk,b4] [3,B,0xcdc8d6acb600,eM,W,be,0xf77e08b3ed00,0x7a9e3f22a500,f0,dk,dc,U,A,z,D,I,-77427244052972],p [w,bH,dA,f,c,b,cq,M,bI,d,b6,x,dB,gk,dC,bp,ec] [1,df,bz,q,y,cF,e6,U,dZ,b1,o,h,j,l,e0,i,eL],p [w,b3,bH,dA,f,c,b,cq,M,bI,d,x,dB,gk,dC,bk,ec] [1,o,df,bz,q,y,cF,e6,U,dZ,b1,h,j,l,e0,i,eL],p [w,b3,bH,dA,f,c,b,cq,M,bI,d,x,dB,bQ,dC,bp,ec] [1,o,df,bz,q,y,cF,e6,U,dZ,b1,h,j,l,e0,i,eL],p [w,b3,bH,dA,f,c,b,cq,M,bI,d,x,dB,bQ,dC,bk,ec] [1,o,df,bz,q,y,cF,e6,U,dZ,b1,h,j,l,e0,i,eL],p [w,bH,dA,f,c,b,cq,M,bI,d,b6,x,dB,gV,dC,gW,gX] [1,df,bz,q,y,cF,e6,U,dZ,b1,o,h,j,l,e0,i,25919179689920]]
@[reducible] def c7:List FQ.C:=[p [w,cZ,bf,bH,bt,bP,f,c,d0,N,d,b6,x,b7,V,bR,bc,b4] [3,U,ch,eM,f0,0xa191517c1000,W,be,ch,dk,dc,B,A,z,D,409421285242112,I,dR],p [w,b3,bf,bH,bt,bP,f,c,d0,N,d,cZ,x,b7,V,bR,bk,b4] [3,B,ch,eM,f0,0xa191517c1000,W,be,ch,dk,dc,U,A,z,D,409421285242112,I,dR],p [w,cZ,b,bH,gl,dD,f,c,d0,d,N,b6,x,b7,V,gm,bc,b4] [3,U,907804447987712,592858337280000,0x3e07a75f92300,bN,W,be,ch,dc,dk,B,A,z,D,ch,I,dR],p [w,b3,b,bH,gl,dD,f,c,d0,d,N,cZ,x,b7,V,gm,bk,b4] [3,B,907804447987712,592858337280000,0x3e07a75f92300,bN,W,be,ch,dc,dk,U,A,z,D,ch,I,dR],p [w,ed,J,e,b,f,c,bw,b0,N,d,b6,x,b7,V,bf,bc,b4] [1,bl,eE,f2,bF,q,y,dh,bZ,bm,bg,o,h,j,l,bA,i,bv],p [w,b3,J,e,b,f,c,bw,b0,N,d,ed,x,b7,V,bf,bk,b4] [1,o,eE,f2,bF,q,y,dh,bZ,bm,bg,bl,h,j,l,bA,i,bv],p [w,b0,J,t,b,f,c,N,ee,e,d,b6,x,b7,V,bf,bc,b4] [1,bZ,eF,f1,bF,q,y,bm,bl,eB,bg,o,h,j,l,bA,i,bv],p [w,bf,d1,bt,J,b,f,c,N,e,d,b6,x,b7,V,b0,bc,b4] [1,bA,bl,0xc3a84d7b700,cO,bF,q,y,bm,0xf2c93f18a00,bg,o,h,j,l,cX,i,bv],p [w,dE,d2,gZ,b,f,c,N,J,e,d,b6,x,b7,V,b0,bc,b4] [25,18966402901248,26149218295552,0xc3fb62cd4c00,709277463811840,0x83be38bd8cef,0xea83060e2800,0x420f82b126400,0xc91f7cdb5b900,991728607992320,0x49aaaf6ea1380,0x5d7f74b0db05e,0xaf1435542f65,42156350723025,0x69b2d30aaac9,0x5d1b85edf2300,27761675301800,-795612437764100],p [w,d3,J,bt,b,f,c,N,bf,e,d,b6,x,b7,V,b0,bc,b4] [3,cL,ds,dm,ci,W,be,bC,dr,du,bD,B,A,z,D,dd,I,bY],p [w,d4,J,b,bf,t,f,c,N,e,d,b6,x,b7,V,b0,bc,b4] [3,dt,426198168830720,ci,bA,dY,W,be,bC,0x6f2c9cc03e00,bD,B,A,z,D,bU,I,bY],p [w,b0,N,t,e,f,c,ef,ee,b,d,b6,x,b7,V,J,bc,b4] [1,bZ,bm,f1,eB,q,y,bA,bl,fT,bg,o,h,j,l,eF,i,bv],p [w,ef,d1,bt,b,e,f,c,N,b0,d,b6,x,b7,V,J,bc,b4] [1,bA,bl,0xc3a84d7b700,fT,0xf2c93f18a00,q,y,bm,cX,bg,o,h,j,l,cO,i,bv],p [w,dE,d2,b0,b,f,c,t,e,bG,d,b6,x,b7,V,J,bc,b4] [1,cL,cL,39144464143104,fT,q,y,28528967652096,dU,bm,b1,o,h,j,l,cO,i,bv],p [w,d3,b,bt,e,f,c,N,ef,b0,d,b6,x,b7,V,J,bc,b4] [3,cL,0x5c5aaf7dd500,dm,du,W,be,bC,dr,dd,bD,B,A,z,D,ds,I,bY],p [w,d4,ef,b,e,b0,f,c,N,dF,d,b6,x,b7,V,J,bc,b4] [3,dt,31848564816640,97300628930560,e9,0xb2203b848380,W,be,bC,6901158168960,bD,B,A,z,D,e3,I,bY],p [w,b3,bG,bH,J,f,c,b,bj,bP,bt,dE,x,b7,V,bf,bk,b4] [1,o,bg,24009134012160,g3,q,y,81918985674240,b1,3060238705920,bg,bl,h,j,l,cX,i,bv],p [w,eg,N,b,bt,J,f,c,dF,e,d,b6,x,b7,V,bc,b4] [1,bl,bm,bF,eQ,eC,q,y,dn,eS,bg,o,h,j,l,i,bv],p [w,b3,N,b,bt,J,f,c,dF,e,d,eg,x,b7,V,bk,b4] [1,o,bm,bF,eQ,eC,q,y,dn,eS,bg,bl,h,j,l,i,bv],p [w,bf,b,b0,e,f,c,ee,J,N,d,b6,x,b7,V,t,bc,b4] [1,bA,bF,bZ,eB,q,y,bl,eF,bm,bg,o,h,j,l,f1,i,bv],p [w,b3,b,b0,e,f,c,ee,J,N,d,bf,x,b7,V,t,bk,b4] [1,o,bF,bZ,eB,q,y,bl,eF,bm,bg,bA,h,j,l,f1,i,bv],p [w,bf,d1,J,t,f,c,d,bG,b,e,b6,x,b7,V,b0,bc,b4] [1,bA,bl,cO,eO,q,y,b1,bm,bF,dU,o,h,j,l,eG,i,bv],p [w,b3,d1,J,t,f,c,d,bG,b,e,bf,x,b7,V,b0,bk,b4] [1,o,bl,cO,eO,q,y,b1,bm,bF,dU,bA,h,j,l,eG,i,bv],p [w,eh,d2,e,bw,b0,f,c,J,b,N,d,b6,x,b7,V,bc,b4] [1,492170413056,1312454434816,0xe440c8bc000,dh,cc,q,y,0x75cfeba22c00,26739058835200,bm,bg,o,h,j,l,i,bv],p [w,b3,d2,e,bw,b0,f,c,J,b,N,d,eh,x,b7,V,bk,b4] [1,o,1312454434816,0xe440c8bc000,dh,cc,q,y,0x75cfeba22c00,26739058835200,bm,bg,492170413056,h,j,l,i,bv],p [w,d3,bt,b,b0,f,c,J,bf,N,d,b6,x,b7,V,e,bc,b4] [3,cL,dm,ci,dd,W,be,ds,dr,bC,bD,B,A,z,D,du,I,bY],p [w,b3,bt,b,b0,f,c,J,bf,N,d,d3,x,b7,V,e,bk,b4] [3,B,dm,ci,dd,W,be,ds,dr,bC,bD,cL,A,z,D,du,I,bY],p [w,d4,bw,b,b0,f,c,J,bf,N,d,b6,x,b7,V,e,bc,b4] [3,dt,dY,ci,bU,W,be,e3,bA,bC,bD,B,A,z,D,e9,I,bY],p [w,b3,bw,b,b0,f,c,J,bf,N,d,d4,x,b7,V,e,bk,b4] [3,B,dY,ci,bU,W,be,e3,bA,bC,bD,dt,A,z,D,e9,I,bY],p [w,bf,d1,d,t,f,c,bG,J,b,b0,e,b6,x,b7,V,bc,b4] [1,bA,bl,b1,eO,q,y,bm,cO,bF,eG,dU,o,h,j,l,i,bv],p [w,b3,d1,d,t,f,c,bG,J,b,b0,e,bf,x,b7,V,bk,b4] [1,o,bl,b1,eO,q,y,bm,cO,bF,eG,dU,bA,h,j,l,i,bv],p [w,ei,d2,e,bw,b0,f,c,J,b,N,d,b6,x,b7,V,bc,b4] [5,2706937271808,6316186967552,0x5b78e6a5f400,81654168119040,337921109011200,eK,g1,658753194063360,0x6336be62b300,fC,0xebbbcafb9d80,eN,eP,eX,eH,eT,-0x90b89758ab34]]
@[reducible] def c8:List FQ.C:=[p [w,b3,d2,e,bw,b0,f,c,J,b,N,d,ei,x,b7,V,bk,b4] [5,eN,6316186967552,0x5b78e6a5f400,81654168119040,337921109011200,eK,g1,658753194063360,0x6336be62b300,fC,0xebbbcafb9d80,2706937271808,eP,eX,eH,eT,-0x90b89758ab34],p [w,d3,b,e,bt,b0,f,c,J,bf,N,d,b6,x,b7,V,bc,b4] [3,cL,ci,du,dm,dd,W,be,ds,dr,bC,bD,B,A,z,D,I,bY],p [w,b3,b,e,bt,b0,f,c,J,bf,N,d,d3,x,b7,V,bk,b4] [3,B,ci,du,dm,dd,W,be,ds,dr,bC,bD,cL,A,z,D,I,bY],p [w,d4,b,bw,b0,f,c,J,bf,N,d,b6,x,b7,V,e,bc,b4] [3,dt,ci,dY,bU,W,be,e3,bA,bC,bD,B,A,z,D,e9,I,bY],p [w,b3,b,bw,b0,f,c,J,bf,N,d,d4,x,b7,V,e,bk,b4] [3,B,ci,dY,bU,W,be,e3,bA,bC,bD,dt,A,z,D,e9,I,bY],p [w,d5,bf,bH,bG,bj,f,c,d0,bK,bt,b6,x,cr,bx,b,bp,cj] [3,U,444244417309440,372059423394560,0xa2d84532be80,bq,W,be,ch,47069358899200,23702907817600,B,A,z,D,329233996636160,I,dR],p [w,ed,J,e,b0,f,c,bw,b,N,d,b6,x,cr,bx,bf,bp,cj] [1,bl,eE,f2,bZ,q,y,dh,bF,bm,bg,o,h,j,l,bA,i,bv],p [w,dE,bG,e,J,f,c,b,bP,bj,bK,b6,x,cr,bx,bf,bp,cj] [1,bl,bz,79667584747520,g3,q,y,57909851662080,dn,b1,bz,o,h,j,l,cX,i,bv],p [w,eg,N,b,bt,J,f,c,dF,e,d,b6,x,cr,bx,bp,cj] [1,bl,bm,bF,eQ,eC,q,y,dn,eS,bg,o,h,j,l,i,bv],p [w,eh,d5,bH,b,f,c,bG,bP,bj,bK,b6,x,cr,bx,bf,bp,cj] [1,1661277209152,95565092480,0x626c6fa7ba00,0x82c4a2028480,q,y,cc,0xbda83dedb40,b1,bZ,o,h,j,l,0x7791f12ee280,i,-31346672048164],p [w,ei,J,bH,b,f,c,bG,bP,bj,bK,b6,x,cr,bx,bf,bp,cj] [1,bl,21757733085440,64702403082240,86519757786880,q,y,cc,34551963550720,b1,bZ,o,h,j,l,0x72e4099c5800,i,bv],p [w,d5,bf,bH,bG,bj,f,c,d0,bK,bt,b6,x,cs,bx,b,bp,ck] [3,U,444244417309440,372059423394560,0xa2d84532be80,bq,W,be,ch,47069358899200,23702907817600,B,A,z,D,329233996636160,I,0xb7bd2738daac],p [w,ed,J,e,b0,f,c,bw,b,N,d,b6,x,cs,bx,bf,bp,ck] [1,bl,eE,f2,bZ,q,y,dh,bF,bm,bg,o,h,j,l,bA,i,cg],p [w,dE,bG,e,J,f,c,b,bP,bj,bK,b6,x,cs,bx,bf,bp,ck] [1,bl,bz,79667584747520,g3,q,y,57909851662080,dn,b1,bz,o,h,j,l,cX,i,cg],p [w,eg,N,b,bt,J,f,c,dF,e,d,b6,x,cs,bx,bp,ck] [1,bl,bm,bF,eQ,eC,q,y,dn,eS,bg,o,h,j,l,i,cg],p [w,eh,d5,bH,b,f,c,bG,bP,bj,bK,b6,x,cs,bx,bf,bp,ck] [1,1661277209152,95565092480,0x626c6fa7ba00,0x82c4a2028480,q,y,cc,0xbda83dedb40,b1,bZ,o,h,j,l,0x7791f12ee280,i,31346672048164],p [w,ei,J,bH,b,f,c,bG,bP,bj,bK,b6,x,cs,bx,bf,bp,ck] [1,bl,21757733085440,64702403082240,86519757786880,q,y,cc,34551963550720,b1,bZ,o,h,j,l,0x72e4099c5800,i,cg],p [r,b,f4,b9,cq,f,c,M,h2,d,g,bb,ej,gn,bP,bu,b3] [1,291459937849344,bz,cE,bs,q,y,U,970714724608,b1,o,h,j,l,df,i,0x755d2cf70845],p [r,ba,h4,b9,b,f,b8,f4,M,bI,d,g,bb,ej,bE,t,bu,b3] [1,cH,3179889951887,cV,dv,q,cG,0x7ac60848aa00,U,bs,b1,o,h,j,l,dl,i,dX],p [r,ba,b4,b,f,b8,b9,f4,M,bI,d,g,bb,ct,bE,t,bu,b3] [1,cH,1878872134876,dv,q,cG,cV,0x7ac60848aa00,U,bs,b1,o,h,j,l,dl,i,dX],p [r,M,ba,b9,ek,el,b8,t,b,bI,d,g,bo,go,bE,f,bu,h5] [1,U,cH,cV,56680570369093,78310390724027,cG,77290106218565,0xaa46edc4c300,bs,b1,o,h,j,l,q,i,3179889951887],p [r,ba,bB,b,bh,b8,t,h7,M,ce,d,g,gp,b2,gq,h8,gr,em] [5,97690645280512,37577442697520,577891380709120,362581349825860,46120952639232,0xd01fa5477800,29440283193344,bA,fC,26761766209920,eN,eT,eK,eH,eP,413084491582976,eX],p [r,bX,gs,ha,f5,bh,b2,ba,e,M,b8,g,bb,bx,bp,b9,bd,d6] [1,bs,b1,514233165705600,306402016328320,dw,q,0xb860a9593b80,919683760842880,U,0xaeff42b4d380,o,h,j,l,352168883425920,i,-40973891673924],p [r,f5,bR,c,b,bh,t,b2,hb,M,bX,g,bb,bx,bp,gs,bd,d6] [1,bz,cE,y,cF,dw,0x87eb0bd95700,q,cp,U,bs,o,h,j,l,b1,i,9707432718236],p [r,b9,M,e,hc,bh,b8,b2,gu,ba,bX,d,g,bb,bQ,bk,dG,dH] [3,bN,bi,614237168230400,623493448131840,0xc5dc0788fe5c,fF,W,612804032656640,fN,0xfdac334c1800,bq,B,A,z,D,I,-46321170939692],p [r,t,b,gu,bX,bh,c,bR,b2,M,hf,d,g,bb,bQ,bk,dG,dH] [1,cb,cF,bz,bs,dw,y,cE,q,U,cp,b1,o,h,j,l,i,9707432718236]]
@[reducible] def c9:List FQ.C:=[p [w,d7,bw,b0,ce,cu,f,c,J,cv,e,cw,b6,x,b7,V,cx,bc,b4] [1,cn,dg,dp,dq,ca,q,y,de,cU,da,dz,o,h,j,l,ca,i,dS],p [w,b3,bw,b0,ce,cu,f,c,J,cv,e,cw,d7,x,b7,V,cx,bk,b4] [1,o,dg,dp,dq,ca,q,y,de,cU,da,dz,cn,h,j,l,ca,i,dS],p [w,b3,bw,b0,ce,cu,f,c,J,cv,e,cw,d7,x,b7,bQ,cx,bc,b4] [1,o,dg,dp,dq,ca,q,y,de,cU,da,dz,cn,h,j,l,ca,i,dS],p [w,b3,bw,b0,ce,cu,f,c,J,cv,e,cw,d7,x,b7,bQ,cx,bk,b4] [1,o,dg,dp,dq,ca,q,y,de,cU,da,dz,cn,h,j,l,ca,i,dS],p [w,d7,bw,b0,ce,cu,f,c,J,cv,e,cw,b6,x,cr,bx,cx,bp,cj] [1,cn,dg,dp,dq,ca,q,y,de,cU,da,dz,o,h,j,l,ca,i,dS],p [w,d5,bw,cx,ce,cw,f,c,cv,J,cu,b0,b6,x,cr,bx,e,bp,cj] [3,cn,97522554308800,eI,54235635327840,cX,W,be,e2,561431205696320,eI,34883014400928,B,A,z,D,446842218256000,I,-0x5ec264f23b6c],p [w,d7,bw,b0,ce,cu,f,c,J,cv,e,cw,b6,x,cs,bx,cx,bp,ck] [1,cn,dg,dp,dq,ca,q,y,de,cU,da,dz,o,h,j,l,ca,i,31701454907300],p [w,d5,bw,cu,ce,e,f,c,cv,J,b0,cw,b6,x,cs,bx,cx,bp,ck] [3,cn,97522554308800,eI,54235635327840,446842218256000,W,be,e2,561431205696320,34883014400928,cX,B,A,z,D,eI,I,0x5ec264f23b6c],p [r,gv,f6,t,ba,cd,f,b8,b,bn,M,bj,e,g,bb,ej,gn,bu,b3] [3,0xf78d2c462c0,0xdcfe0ee93200,bN,cS,cP,W,cQ,di,bz,bi,bq,g9,B,A,z,D,I,e1],p [r,ba,gv,e,t,b,f,b8,bn,f6,M,bj,bK,g,bb,ej,bE,bu,b3] [1,cY,0x962a09e0c71,eW,cb,dx,q,cW,co,co,U,b1,cP,o,h,j,l,i,dy],p [r,ba,b4,e,t,b,f,b8,bn,f6,M,bj,bK,g,bb,ct,bE,bu,b3] [1,cY,dj,eW,cb,dx,q,cW,co,co,U,b1,cP,o,h,j,l,i,dy],p [r,f7,bV,b9,bP,ek,el,c,bn,b2,b,bI,d,g,bb,go,bE,bu,ck] [1,fx,U,fy,gc,fE,dw,y,U,q,fL,gb,b1,o,h,j,l,i,26055510510095],p [r,f7,bV,b9,bn,bP,ek,el,c,d,b2,bI,b,g,bb,bJ,bE,bu,hh] [1,fx,U,fy,U,gc,fE,dw,y,b1,q,gb,fL,o,h,j,l,i,20996748423332],p [r,f7,bV,b9,bn,bP,ek,el,c,bI,b2,b,d,g,bb,ct,bE,bu,d8] [1,fx,U,fy,U,gc,fE,dw,y,gb,q,fL,b1,o,h,j,l,i,20996748423332],p [r,ba,bB,b,bS,f,b8,b9,M,bI,d,g,hi,gw,bp,dI,t,bu,b3] [1,cH,e5,dv,eV,q,cG,cV,U,bs,b1,o,59795427389907,j,l,h,dl,i,dX],p [r,ba,bB,b,f,b8,b9,M,bI,d,g,gx,hk,b3,bk,bS,t,bd,gy] [1,cH,e5,dv,q,cG,cV,U,bs,b1,o,j,eV,dX,l,eV,dl,i,h],p [r,ba,bB,b,hl,f,b8,b9,M,bI,d,g,b3,bS,bk,dI,t,bd,em] [1,cH,e5,dv,59795427389907,q,cG,cV,U,bs,b1,o,dX,eV,l,h,dl,i,j],p [r,hm,e,d,bn,b9,ba,f,b8,cd,b3,b5,M,g,bo,hn,bE,bd,cj] [3,317091431803520,707209180506112,bq,bs,bN,fN,W,fF,0xc21d0b937280,377872860484559,-306402016328320,bi,B,A,z,D,I,0x63a31b6f3a14],p [r,b9,b5,f8,cd,ho,f,hp,dD,b3,M,bn,d,g,bb,bx,bp,bd,d6] [3,0x8af1e387e400,-0x9479b9f8ac80,0xe1219f69c00,54807611967616,0x48d76a93c4000,W,398665989659520,422531786042368,91569891899343,bi,bs,bq,B,A,z,D,I,66067204215540],p [r,f5,b5,b,hq,bh,c,d6,M,b9,t,d,g,bb,bx,bp,bX,bd,b2] [1,291562172760320,cp,489079383609344,cp,0xecd580418174,y,-0xc87ffa3a0a4,U,cE,cp,b1,o,h,j,l,bs,i,q],p [r,d6,hs,ba,b9,f,b8,b5,b3,M,b,d,g,bb,bx,bp,t,bd,bX] [1,dj,co,cY,0x9381aee6400,q,cW,dT,dy,U,91206280273152,b1,o,h,j,l,fP,i,bs],p [r,b3,ba,b5,f9,bI,f,b8,d6,t,b,gz,e,g,bb,bx,bp,M,bd] [1,dy,cY,dT,co,bz,q,cW,dj,cb,dx,b1,93540144110336,o,h,j,l,U,i],p [r,b8,b5,ba,t,b,f,e,M,b3,bn,bj,bK,g,bo,V,bc,bu,ht] [1,cW,dT,cY,cb,dx,q,eW,U,dy,co,b1,cP,o,h,j,l,i,dj],p [r,e,ba,hu,cd,b5,f,b8,M,b3,b9,bn,d,g,bb,bQ,bk,dG,dH] [3,707209180506112,fN,634182863607040,530521435856128,-623493448131840,W,fF,bi,0x3987595ed68cf,bN,bs,bq,B,A,z,D,I,0x63a31b6f3a14],p [r,b,b5,ba,f9,b8,f,bR,b3,M,gz,ey,g,bb,bQ,bk,t,dG,dH] [1,dx,dT,cY,co,cW,q,0x9381aee6400,dy,U,b1,bz,o,h,j,l,cb,i,dj],p [r,b9,b5,b,ba,gA,M,f,bn,b8,b3,gB,d,g,bb,bQ,bk,dG,dH] [3,bN,fs,380509718164224,cS,-0x886f53252a00,bi,W,bs,cQ,e1,-0xb5c6348a2400,bq,B,A,z,D,I,fW],p [r,e,cd,bP,bT,br,f,c,bV,cf,dD,gC,bn,g,bo,bJ,bL,bd,bM] [12,7360075159472915,451149409150099,0x789b4b658d3f5,0x896f619770400,0xd5ab2d106131,69529449106260,0x7090cfb4e000,27253936622976,bq,0xe1e9975bb213,0xab4ad7798ff26,361183342618880,789519359825064,gd,20235048347052,55784047577676,0xc1e9be6c6e0,-380417458887600],p [r,e,b2,b5,gD,b9,cy,bh,c,br,cf,gE,bX,g,bo,bJ,bL,bd,bM] [1,0x9468e3ea2a80,q,843547838767744,533050130022784,406564534141568,cc,658943160448628,y,0xfa435b045380,U,eZ,e7,o,h,j,l,i,-0xa68f0a02e104],p [r,gE,b,t,bM,b2,b5,bh,c,bR,cf,fa,bX,g,bo,bJ,bL,cy,bd] [1,eZ,418937056147456,0x7781539e6f00,23242119077276,q,bA,0x62c772f8cf74,y,cE,U,292451460266240,e7,o,h,j,l,cc,i],p [r,e,cy,gD,b2,br,bh,c,b9,cf,bX,bV,g,bo,bJ,bL,b5,bd,bM] [1,87094314878160,e7,377475575133296,q,0xaccd81bb6950,470436765473044,y,330480627735760,cU,eY,cn,o,h,j,l,578957537386352,i,-0x72a90a59b4c0],p [r,fa,hw,b2,t,cy,bR,bh,c,b5,cf,bX,g,bo,bJ,bL,b,bd,bM] [1,292451460266240,eZ,q,0x7781539e6f00,cc,cE,0x62c772f8cf74,y,bA,U,e7,o,h,j,l,418937056147456,i,23242119077276],p [r,fa,bX,b2,cy,t,b,bh,c,bR,bV,hx,g,bo,bJ,bL,b5,bd,bM] [1,0x798c8760d900,bs,q,96458219368192,0x84a2b3cd8f00,0x79b236c78000,79734769356660,y,cE,U,b1,o,h,j,l,U,i,0xb4a721d059c]]
@[reducible] def c10:List FQ.C:=[p [r,b5,b2,f9,b9,gF,bh,c,hy,cf,br,ey,g,bo,bJ,bL,bR,bd,bM] [1,310497708744960,q,0x793399e97060,6776936624480,0xb4ef864a71c0,0x727fc15bb4f4,y,eZ,U,0x810fc11ae320,e7,o,h,j,l,0xd731e9d226a0,i,-49870745989284],p [r,hz,b5,b2,gF,hA,br,bh,c,b,bR,bV,g,bo,bJ,bL,bI,bd,bM] [3,571147482138112,411761170047744,W,281772824033536,bq,0x798c8760d900,506493255376988,be,485569590528,419128782293760,bi,B,A,z,D,311030156279040,I,-62990245269996],p [r,bV,b2,b5,en,b,bh,c,b9,cf,t,ey,g,bo,bJ,bL,hB,bd,bM] [5,0xa53fad685a0,eK,44808014688640,0xaf18a3a10780,0x528804755ae20,0x457a7f6abfe44,g1,0x452caf59af800,6690441552480,63039428255744,451479178273600,eN,eP,eX,eH,621287923736448,eT,-0x902959cb0634],p [r,bn,hC,gC,cd,b5,f,c,b3,hD,dD,bj,e,g,bo,bJ,bL,bd,bM] [3,bz,0x398659cc78b00,0x7adab03205e00,0x5d22ddef31400,-730158938572800,W,be,0x45a7b93432ecf,bi,0x4926c98f0ee00,bq,0x5f109f38cf000,B,A,z,D,I,-41334747095532],p [r,dJ,b5,bR,hE,b9,bh,c,gG,b2,N,d,g,bo,bJ,bL,cy,bd,bM] [31,0xb3aff6070780,6395320476117760,6863591103100160,283249916040960,681384595485440,0x356d917845450c,319732094375936,0xfb3a2f8ede000,0xa35c83cc5299,0x51ea45e5e7c00,0x5b58c50e4d080,0x73eff718bdab2,0xd9190eed8273,52273874896551,0x8310f1362fef,0xd14fc622aeb00,34424477374232,-0x889579116bedc],p [r,b5,t,bR,cy,bh,c,b2,hF,b,N,d,g,bo,bJ,bL,gG,bd,bM] [1,46971363500160,0x87eb0bd95700,cE,0x89037d6ddf80,0x9764c1624074,y,q,U,cF,bm,bg,o,h,j,l,46971363500160,i,-0xc87ffa3a0a4],p [r,dJ,b5,bT,gB,b,bh,c,b9,b2,bI,d,g,bo,bJ,bL,gA,bd,bM] [1,bl,44878665356800,0x6e467ee2cb00,-380348788749312,94416638680320,cR,y,cb,q,bs,b1,o,h,j,l,eJ,i,bv],p [r,eo,b5,cy,b,bh,c,b2,hG,bR,N,d,g,bo,bJ,bL,br,bd,bM] [9,0xec58c350400,0x6774392463900,283425523603200,667330713209600,0x5dc21d55c4114,92825446754304,52147086829695,0xd62ca681de00,0x9c5d5bb238600,418374055240704,466545234418560,592139519868798,69300478409877,cT,41838035683257,660799399054080,9994203108648,-286420477595076],p [r,cz,e,b2,b5,br,cA,bh,c,t,N,d,g,bo,bJ,bL,b9,bd,bM] [3,bi,cI,W,cD,bO,bU,cK,be,bO,bC,bD,B,A,z,D,cJ,I,-0x8812504c51ec],p [r,cz,t,e,cA,b5,bh,c,b2,br,N,d,g,bo,bJ,bL,b9,bd,bM] [3,bi,bO,cI,bU,cD,cK,be,W,bO,bC,bD,B,A,z,D,cJ,I,-0x8812504c51ec],p [r,bV,b2,b5,b9,b,bh,c,br,cf,bT,t,bn,g,bb,dL,bE,bu,d8] [3,g7,W,g2,fO,fS,fZ,be,fB,e2,ga,fK,eY,B,A,z,D,I,gf],p [r,dJ,b5,b,e,br,t,bh,c,b2,N,d,g,bb,dL,bE,bT,bu,d8] [1,bl,gh,bF,fI,eJ,g8,cR,y,q,bm,bg,o,h,j,l,cc,i,cg],p [r,eo,b,b2,en,bT,bh,c,b9,N,br,d,g,bb,dL,bE,b5,bu,d8] [1,bl,g4,q,fM,g5,cR,y,fQ,bm,fV,bg,o,h,j,l,ft,i,cg],p [r,cz,e,t,b5,br,bh,c,cA,b2,N,d,g,bb,dL,bE,b9,bu,d8] [3,bi,cI,bO,cD,bO,cK,be,bU,W,bC,bD,B,A,z,D,cJ,I,db],p [r,cz,e,b2,cA,t,bh,c,b5,br,N,d,g,bb,dL,bE,b9,bu,d8] [3,bi,cI,W,bU,bO,cK,be,cD,bO,bC,bD,B,A,z,D,cJ,I,db],p [r,bV,b2,t,b9,b5,bh,c,b,cf,bT,br,bn,g,bb,ct,bE,bu,dM] [3,g7,W,fK,fO,g2,fZ,be,fS,e2,ga,fB,eY,B,A,z,D,I,gf],p [r,dJ,b5,bT,e,br,t,bh,c,b2,b,N,d,g,bb,ct,bE,bu,dM] [1,bl,gh,cc,fI,eJ,g8,cR,y,q,bF,bm,bg,o,h,j,l,i,cg],p [r,eo,b9,b2,en,b,bh,c,bT,N,br,d,g,bb,ct,bE,b5,bu,dM] [1,bl,fQ,q,fM,g4,cR,y,g5,bm,fV,bg,o,h,j,l,ft,i,cg],p [r,cz,br,t,b5,cA,bh,c,e,b2,N,d,g,bb,ct,bE,b9,bu,dM] [3,bi,bO,bO,cD,bU,cK,be,cI,W,bC,bD,B,A,z,D,cJ,I,db],p [r,cz,e,b2,cA,t,bh,c,b5,br,N,d,g,bb,ct,bE,b9,bu,dM] [3,bi,cI,W,bU,bO,cK,be,cD,bO,bC,bD,B,A,z,D,cJ,I,db],p [r,bn,b5,f8,cM,b,hH,b8,t,ba,M,bj,e,g,bb,V,bc,bd,cN] [3,bz,fs,cP,ez,0x5e7f98197800,fW,283302499279360,0xfb92ba7c3b00,fP,bi,bq,g9,B,A,z,D,I,-0xf420164965a4],p [r,ba,b,bn,cM,b5,t,b8,M,cN,e,bj,bK,g,bo,V,bc,bd,hI] [1,cY,dx,co,fu,dT,cb,cW,U,-89472883346572,eW,b1,cP,o,h,j,l,i,dj],p [r,bV,cM,bT,b9,b5,cN,c,br,cf,b,t,bn,g,bb,V,bc,bd,dN] [3,g7,ez,ga,fO,g2,fZ,be,fB,e2,fS,fK,eY,B,A,z,D,I,gf],p [r,dJ,t,b,cM,br,b5,e,c,cN,N,d,g,bb,V,bc,bT,bd,dN] [1,bl,g8,bF,fu,eJ,gh,fI,y,cR,bm,bg,o,h,j,l,cc,i,cg],p [r,eo,cM,cN,en,bT,b,c,b9,N,br,d,g,bb,V,bc,b5,bd,dN] [1,bl,fu,cR,fM,g5,g4,y,fQ,bm,fV,bg,o,h,j,l,ft,i,cg],p [r,cz,br,e,b5,cA,cN,c,cM,b9,t,N,d,g,bb,V,bc,bd,dN] [3,bi,bO,cI,cD,bU,cK,be,ez,cJ,bO,bC,bD,B,A,z,D,I,db],p [r,cz,cM,t,cA,b9,b5,cN,c,e,br,N,d,g,bb,V,bc,bd,dN] [3,bi,ez,bO,bU,cJ,cD,cK,be,cI,bO,bC,bD,B,A,z,D,I,db],p [r,bn,gH,f8,hJ,b,b5,b8,t,ba,M,bj,e,g,bb,V,bc,bd,fb] [3,bz,q,cP,fW,0x5e7f98197800,fs,283302499279360,0xfb92ba7c3b00,fP,bi,bq,g9,B,A,z,D,I,-0xeedb09c6ef5d],p [r,M,gH,b,bn,t,b5,bT,b8,e,cd,bj,ba,g,bo,V,bc,bd,fb] [3,bi,q,366232862824928,bz,bN,-0x6d1a5c3c0320,0x8bdc9f587a98,51727678606296,319314486718656,0xecf3e3dc420,bq,82669494191064,B,A,z,D,I,-0xf13a46c919d],p [r,hK,fb,b,br,b5,b9,bV,c,t,b2,bT,bn,d,g,bb,V,bc,bd] [3,62990245269996,313576816640604,0x771fae25b900,0x7660d53e3200,308330536494592,0xcb3d5bb5cc00,bi,be,54822224856576,W,0x5e11d22bfd00,bs,bq,B,A,z,D,I],p [r,bn,b5,t,b,hL,br,b8,b9,ba,M,bj,bK,g,bb,V,bc,bd,hM] [3,0xb308abe8406c,33819698427768,0xa835c530d18,491974158177480,W,76889841220940,51727678606296,0xb84abcea7834,82669494191064,bi,bq,0xfe38a9be0444,B,A,z,D,I,4988795856143]]
@[reducible] def c11:List FQ.C:=[p [r,bB,t,ba,cd,dO,f,b8,e,b,M,bn,d,g,hN,gw,bp,er,bu,b3] [3,dW,bN,cS,dV,eU,W,cQ,e4,di,bi,bs,bq,B,37645773021945,z,D,A,I,e1],p [r,bB,t,ba,cd,f,b8,e,b,M,bn,d,g,gx,hO,b3,bk,dO,bd,gy] [3,dW,bN,cS,dV,W,cQ,e4,di,bi,bs,bq,B,z,eU,e1,D,eU,I,A],p [r,bB,t,ba,cd,hP,f,b8,e,b,M,bn,d,g,b3,dO,bk,er,bd,em] [3,dW,bN,cS,dV,37645773021945,W,cQ,e4,di,bi,bs,bq,B,e1,eU,D,A,I,z],p [r,bB,bt,ba,b9,dO,bh,b8,cq,b,M,bn,d,g,gp,b2,gq,er,b0,em] [3,84718265267612,3771438475940,0x70eef2096bd0,0x804de4d172a4,A,32747534135844,93229749646288,1714123187628,534864248727944,bi,gd,bq,B,I,W,D,A,0xe04eca5eb1f4,z]]
@[reducible] def c12:List FQ.C:=[p [r,ba,bB,b,bS,b9,b8,b2,M,bI,d,g,hQ,fd,es,dI,hR,t,et,gI,bW] [1,cH,e5,dv,53139377196851,cV,cG,q,U,bs,b1,o,l,45439324040198,j,h,z,dl,i,e8,0xe4962fba474],p [r,ba,gJ,b,e,b8,t,b2,M,d,g,bB,dP,gr,hS,gI,ce,ev,bS,bW] [1,cH,h,86866069442406,1456152987852,cG,cb,q,U,b1,o,e5,l,59792748255846,j,z,bm,i,e8,0xe4962fba474]]
@[reducible] def c13:List FQ.C:=[p [r,bB,t,ba,cd,dO,b,b8,e,b2,M,bn,d,g,ew,dQ,bo,er,hT,hU,hV,bW] [3,dW,bN,cS,dV,fG,di,cQ,e4,W,bi,bs,bq,B,D,z,5422537027182,fG,cT,I,fJ,0xf420164965a4],p [r,b2,bB,bS,t,cl,ba,b8,bj,e,b,cB,g,gL,M,b0,cC,gM,cm,ev,fe,bW] [3,W,fz,cT,bN,A,fA,fw,bq,fH,0xe51369bf49ca,fv,B,z,bi,34672422366802,A,D,bz,I,fJ,fD],p [r,b2,bB,bS,t,cl,ba,b8,bj,bK,b,cB,g,dP,M,cC,b0,dQ,cm,ev,fe,bW] [1,q,fU,e8,cb,h,fY,fR,b1,fX,92434338780124,gg,o,l,U,h,31337510277788,j,g0,i,z,g6],p [r,b2,bB,bS,bt,cl,ba,b8,cq,d,b,b9,g,dP,M,b0,dQ,ff,cm,ev,cC,bW] [3,W,84718265267612,fJ,3771438475940,A,0x70eef2096bd0,93229749646288,1714123187628,bq,448727628629690,0x804de4d172a4,B,D,bi,0x91f78bba0f26,z,cT,gd,I,A,0x7ee5dc259378],p [r,b2,bB,bS,t,cl,ba,b8,b,e,bj,cB,g,M,cC,dQ,ew,fe,cm,et,dI,bW] [21,0x6eaa06b3b3d3,0x46f6290f4f8c0,54225370271820,961104209049600,302719912539759,0x446013952d748,986278268391240,0x5e4ed7bf97990,426108371246624,0x663a07634180,910078634129368,0x4e89c86b99426,75794243610624,0x61bfa5a9d265,35411334607341,97622083260933,0x609e880f95c7,725737031317760,23319807253512,54225370271820,0x6fbc9224cae5c],p [r,b2,bB,bS,t,cl,ba,b8,bj,e,b,cB,g,dQ,M,fd,cC,ew,cm,et,ff,bW] [3,W,fz,0xfc466b59729,bN,50992183258797,fA,fw,bq,fH,0xc58a9c541b78,fv,B,z,bi,0xfc466b59729,A,D,bz,I,cT,fD],p [r,b2,bB,bS,t,cl,ba,b8,bj,bK,b,cB,g,gM,M,cC,fd,es,cm,et,ff,bW] [1,q,fU,0xe402a95894e,cb,0xb9aa4a67c98,fY,fR,b1,fX,61096828502336,gg,o,l,U,h,0xe402a95894e,j,g0,i,e8,g6],p [r,gJ,t,dI,cB,hX,b,b8,e,b2,M,cm,d,g,ba,es,dP,cl,fg,bB,bW] [3,5422537027182,bN,fG,dV,45569646231615,di,cQ,e4,W,bi,bs,bq,B,cS,z,D,cT,I,dW,290108798148444],p [r,b2,b0,bS,t,cl,ba,b8,bj,cC,b,cB,g,e,M,gL,ew,cm,fg,bB,bW] [3,W,34672422366802,cT,bN,50992183258797,fA,fw,bq,A,0xe51369bf49ca,fv,B,fH,bi,z,D,bz,I,fz,fD],p [r,b2,b0,bS,t,cl,ba,b8,bj,cC,b,cB,g,bK,M,es,dP,cm,fg,bB,bW] [1,q,31337510277788,e8,cb,0xb9aa4a67c98,fY,fR,b1,h,92434338780124,gg,o,fX,U,j,l,g0,i,fU,g6]]
end _F416_0
private theorem _k0:W.ok 1 _F416_0.c0=true:=by decide +kernel
private theorem _k1:W.ok 2 _F416_0.c1=true:=by decide +kernel
private theorem _k2:W.ok 3 _F416_0.c2=true:=by decide +kernel
private theorem _k3:W.ok 6 _F416_0.c3=true:=by decide +kernel
private theorem _k4:W.ok 8 _F416_0.c4=true:=by decide +kernel
private theorem _k5:W.ok 9 _F416_0.c5=true:=by decide +kernel
private theorem _k6:W.ok 16 _F416_0.c6=true:=by decide +kernel
private theorem _k7:W.ok 17 _F416_0.c7=true:=by decide +kernel
private theorem _k8:W.ok 17 _F416_0.c8=true:=by decide +kernel
private theorem _k9:W.ok 18 _F416_0.c9=true:=by decide +kernel
private theorem _k10:W.ok 18 _F416_0.c10=true:=by decide +kernel
private theorem _k11:W.ok 19 _F416_0.c11=true:=by decide +kernel
private theorem _k12:W.ok 20 _F416_0.c12=true:=by decide +kernel
private theorem _k13:W.ok 21 _F416_0.c13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G128Jet73psiex165a0n0C1:JRules72 .e .psi 128 ⟨256007009280000,245693070751744,-243386312857600,55112996127376,142506449632624,-197619445760000,-38829730872944,0,5794120758855,243386312857600,3609249695744,5352353241984,-78310390724027,65793279985422,7700053156653,0,1686254028921⟩ 4648670631473 1110467012072:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.pay.pole.1;have m7:=h.pay.floor;have m8:=h.pay.pos;have m9:=h.q.he.1;have x0:=h.q.he.2;have x1:=h.q.hv.1;have x2:=h.q.hv.2;have x3:=h.q.hc;have x4:=h.q.hL;have x5:=h.q.hi;have x6:=h.q.hr;have x9:=h.oddLimit;have u0:=h.limit;have u1:=h.cz;have u2:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q6,t7,t9⟩|⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6⟩
  ·have mixZ:=pickZero73_0 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q0,y5,y9,o1⟩|⟨q0,y5,y9,o1,t3⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q1 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q3,q2,y1,o0⟩|⟨q3,q2,y1,o0,t8⟩
    ·exact W.g16 _k6 0 q1 re erz ezr x3 u2 x5 m8 m5 x1 u1 q6 t9 o1 o0
    ·exact W.g16 _k6 1 q1 re erz ezr x3 u2 x5 m8 m5 x1 q6 t9 o1 t8 o0
   ·have jetCostZ:=pickZero73_0 (by decide) q1 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q3,q2,y1,o0⟩|⟨q3,q2,y1,o0,t8⟩
    ·exact W.g16 _k6 2 q1 re erz ezr x3 u2 x5 m8 m5 x1 q6 t9 t3 o0 o1
    ·exact W.g16 _k6 3 q1 re erz ezr x3 u2 x5 m8 m5 x1 q6 t9 t3 t8 o1
  ·rcases h.fix with q0|⟨q0,y5,y9⟩
   ·have mixZ:=pickZero73_1 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q3,q2⟩|⟨q3,q2,y1⟩
    ·rcases h.zeros60 with ⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8,o3,o6⟩|⟨q4,q8,o3,o6⟩|⟨q4,q8,o3,o6⟩|⟨q4,q8,o3,o6⟩|⟨q4,q8,o3,o6⟩
     ·exact False.elim (W.f1 _k0 0 q4 q0)
     ·rcases h.vCases with q5|⟨q5,q9,o2,t4,w1,w3⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,y8⟩|⟨q7,y8,o5⟩
       ·exact W.g17 _k7 0 rb u0 ez re x0 x3 u2 q8 q0 ut u1 x4 q6 q2 q5 y8 q1
       ·exact W.g17 _k7 1 y8 u0 ez re x0 x3 u2 q8 q0 ut rb x4 q6 q2 q5 o5 q1
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,y8⟩|⟨q7,y8,o5⟩
       ·exact W.g17 _k7 2 rb x5 ez vr x2 x3 u2 q8 ut q0 u1 x4 q6 q2 q9 y8 q1
       ·exact W.g17 _k7 3 y8 x5 ez vr x2 x3 u2 q8 ut q0 rb x4 q6 q2 q9 o5 q1
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩|⟨q5,q9,o2⟩
      ·exact W.g17 _k7 4 o6 erz x1 x5 x3 u2 hz.hw x6 q0 ut u1 x4 q6 q2 u0 q9 q1
      ·exact W.g17 _k7 5 q9 erz x1 x5 x3 u2 hz.hw x6 q0 ut o6 x4 q6 q2 u0 o2 q1
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩|⟨q5,q9,o2⟩
      ·rcases h.zero66 with q7|q7|q7|q7
       ·exact False.elim (W.f1 _k0 0 q7 q0)
       ·exact False.elim (W.f3 _k2 0 q8 q7)
       ·rcases h.zero67 with y0|y0|y0|⟨y0,y6⟩|y0|y0|y0
        ·exact False.elim (W.f1 _k0 0 y0 q0)
        ·exact False.elim (W.f3 _k2 0 q8 y0)
        ·exact W.g17 _k7 6 x6 erz m9 x5 x3 u2 q0 y0 x1 ut u1 x4 q6 q2 u0 q9 q1
        ·exact W.g17 _k7 7 u0 y6 re erz x5 x3 u2 q0 x1 ut u1 x4 q6 q2 x6 q9 q1
        ·exact W.g17 _k7 8 o6 y0 h.q.ha x5 x3 u2 q0 erz x1 ut u1 x4 q6 q2 x6 q9 q1
        ·exact W.g17 _k7 9 y0 erz re x5 x3 u2 q0 u0 x1 ut u1 x4 q6 q2 x6 q9 q1
        ·exact W.g17 _k7 10 y0 erz x5 u0 m9 x3 u2 q0 x1 ut u1 x4 q6 q2 x6 q9 q1
       ·rcases h.zero67 with y0|y0|y0|⟨y0,y6⟩|y0|y0|y0
        ·exact False.elim (W.f1 _k0 1 q0 y0)
        ·exact False.elim (W.f3 _k2 0 q8 y0)
        ·exact W.g17 _k7 11 x6 q0 m9 x1 x3 u2 q7 y0 x5 ut u1 x4 q6 q2 erz q9 q1
        ·exact W.g17 _k7 12 q7 y6 re x5 x1 x3 u2 q0 x6 ut u1 x4 q6 q2 erz q9 q1
        ·exact W.g17 _k7 13 o6 y0 x6 x5 x3 u2 m9 x1 ezr ut u1 x4 q6 q2 erz q9 q1
        ·exact W.g17 _k7 14 y0 x5 re x1 x3 u2 q0 q7 x6 ut u1 x4 q6 q2 erz q9 q1
        ·exact W.g17 _k7 15 y0 q7 x5 x1 x6 x3 u2 q0 o3 ut u1 x4 q6 q2 erz q9 q1
      ·exact W.g17 _k7 16 q9 ezr ez erz x3 u2 x5 m5 x0 re o6 x4 q6 q2 u0 o2 q1
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩|⟨q5,q9,o2⟩
      ·exact W.g17 _k7 17 o6 q0 x5 re erz x3 u2 o3 x1 ut u1 x4 q6 q2 q9 q1
      ·exact W.g17 _k7 18 q9 q0 x5 re erz x3 u2 o3 x1 ut o6 x4 q6 q2 o2 q1
     ·rcases h.noGPay with q5|⟨q5,q9⟩|q5
      ·exact False.elim (W.f8 _k4 0 h.so hz.hw m9 q5 x2 h.b0 az x1 q1)
      ·exact False.elim (W.f1 _k0 0 q5 q0)
      ·rcases h.zero67 with q7|q7|q7|⟨q7,y8⟩|q7|q7|q7
       ·exact False.elim (W.f1 _k0 0 q7 q0)
       ·exact False.elim (W.f3 _k2 1 q7 q8)
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨y0,y6⟩|⟨y0,y6,o4⟩
        ·exact W.g17 _k7 19 u0 x5 x6 x1 x3 u2 q7 erz q0 ut u1 x4 q6 q2 m9 y6 q1
        ·exact W.g17 _k7 20 y6 x5 x6 x1 x3 u2 q7 erz q0 ut u0 x4 q6 q2 m9 o4 q1
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨y0,y6⟩|⟨y0,y6,o4⟩
        ·exact W.g17 _k7 21 u0 y8 erz m9 x3 u2 ut ezr x5 x1 u1 x4 q6 q2 x6 y6 q1
        ·exact W.g17 _k7 22 y6 y8 erz m9 x3 u2 ut ezr x5 x1 u0 x4 q6 q2 x6 o4 q1
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨y0,y6⟩|⟨y0,y6,o4⟩
        ·exact W.g17 _k7 23 o6 q7 x1 hz.hw x6 x3 u2 erz x5 q0 ut u1 x4 q6 q2 y6 q1
        ·exact W.g17 _k7 24 y6 q7 x1 hz.hw x6 x3 u2 erz x5 q0 ut o6 x4 q6 q2 o4 q1
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨y0,y6⟩|⟨y0,y6,o4⟩
        ·exact W.g17 _k7 25 q7 re x5 x6 x3 u2 erz u0 q0 ut u1 x4 q6 q2 x1 y6 q1
        ·exact W.g17 _k7 26 y6 re x5 x6 x3 u2 erz u0 q0 ut q7 x4 q6 q2 x1 o4 q1
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨y0,y6⟩|⟨y0,y6,o4⟩
        ·exact W.g17 _k7 27 q7 hz.hw x5 x6 x3 u2 erz u0 q0 ut u1 x4 q6 q2 x1 y6 q1
        ·exact W.g17 _k7 28 y6 hz.hw x5 x6 x3 u2 erz u0 q0 ut q7 x4 q6 q2 x1 o4 q1
     ·rcases h.noGPay with q5|⟨q5,q9⟩|q5
      ·exact False.elim (W.f8 _k4 0 h.so hz.hw m9 q5 x2 h.b0 az x1 q1)
      ·exact False.elim (W.f1 _k0 0 q5 q0)
      ·rcases h.zero67 with q7|q7|q7|⟨q7,y8⟩|q7|q7|q7
       ·exact False.elim (W.f1 _k0 0 q7 q0)
       ·exact False.elim (W.f3 _k2 1 q7 q8)
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨y0,y6⟩|⟨y0,y6,o4⟩
        ·exact W.g17 _k7 19 u0 x5 x6 x1 x3 u2 q7 erz q0 ut u1 x4 q6 q2 m9 y6 q1
        ·exact W.g17 _k7 20 y6 x5 x6 x1 x3 u2 q7 erz q0 ut u0 x4 q6 q2 m9 o4 q1
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨y0,y6⟩|⟨y0,y6,o4⟩
        ·exact W.g17 _k7 29 u0 y8 ut m9 x3 u2 ezr erz x5 x6 x1 u1 x4 q6 q2 y6 q1
        ·exact W.g17 _k7 30 y6 y8 ut m9 x3 u2 ezr erz x5 x6 x1 u0 x4 q6 q2 o4 q1
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨y0,y6⟩|⟨y0,y6,o4⟩
        ·exact W.g17 _k7 31 o6 q7 x1 hz.hw x6 x3 u2 erz x5 q0 ut u1 x4 q6 q2 y6 q1
        ·exact W.g17 _k8 0 y6 q7 x1 hz.hw x6 x3 u2 erz x5 q0 ut o6 x4 q6 q2 o4 q1
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨y0,y6⟩|⟨y0,y6,o4⟩
        ·exact W.g17 _k8 1 q7 x5 x1 re x6 x3 u2 erz u0 q0 ut u1 x4 q6 q2 y6 q1
        ·exact W.g17 _k8 2 y6 x5 x1 re x6 x3 u2 erz u0 q0 ut q7 x4 q6 q2 o4 q1
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨y0,y6⟩|⟨y0,y6,o4⟩
        ·exact W.g17 _k8 3 q7 x5 hz.hw x6 x3 u2 erz u0 q0 ut u1 x4 q6 q2 x1 y6 q1
        ·exact W.g17 _k8 4 y6 x5 hz.hw x6 x3 u2 erz u0 q0 ut q7 x4 q6 q2 x1 o4 q1
    ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨q4,q8⟩|⟨q4,q8,o3⟩
     ·exact W.g16 _k6 4 q2 hz.hw ez x3 u2 erz x1 x6 q0 ut rb x4 q6 y1 q8 q1
     ·exact W.g16 _k6 5 q2 hz.hw ez x3 u2 erz x1 x6 q0 ut rb x4 q6 y1 o3 q1
   ·rcases h.cash67 with q3|⟨q3,q2⟩
    ·exact False.elim (W.f1 _k0 0 q0 q3)
    ·have mixZ:=pickZero73_1 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q8⟩|⟨q4,q8,o3⟩
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩|⟨q5,q9,o2⟩
      ·exact W.g18 _k9 0 m7 hz.hw x6 ur x9 x3 u2 erz q2 x1 av u1 x4 q6 q8 yn q9 q1
      ·exact W.g18 _k9 1 q9 hz.hw x6 ur x9 x3 u2 erz q2 x1 av m7 x4 q6 q8 yn o2 q1
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩|⟨q5,q9,o2⟩
      ·exact W.g18 _k9 2 q8 hz.hw x6 ur x9 x3 u2 erz q2 x1 av m7 x4 q6 o3 yn q9 q1
      ·exact W.g18 _k9 3 q8 hz.hw x6 ur x9 x3 u2 erz q2 x1 av m7 x4 q6 o3 yn o2 q1
  ·rcases h.noGPay with q0|⟨q0,y5⟩|q0
   ·exact False.elim (W.f8 _k4 1 h.so hz.hw m9 az q0 h.b0 x1 x2 q1)
   ·rcases h.cash67 with q3|⟨q3,q2⟩
    ·exact False.elim (W.f1 _k0 0 q0 q3)
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·exact W.g18 _k9 4 m7 hz.hw x6 ur x9 x3 u2 erz q2 x1 av u1 x4 q6 q8 yn q9 q1
   ·rcases h.zeros60 with ⟨q3,q2⟩|⟨q3,q2⟩|⟨q3,q2,y1,o0⟩|⟨q3,q2,y1,o0⟩|⟨q3,q2,y1,o0⟩|⟨q3,q2,y1,o0⟩|⟨q3,q2,y1,o0⟩
    ·rcases h.cash67 with q4|⟨q4,q8⟩
     ·exact False.elim (W.f1 _k0 0 q3 q4)
     ·have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,y8⟩
       ·exact W.g18 _k9 5 q0 hz.hw yn ur av x3 u2 q8 erz x9 x6 u1 x4 q6 q9 x1 y8 q1
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·exact W.g17 _k8 5 q0 u0 ez ezr m5 x3 u2 q2 un re u1 x4 q6 q8 x5 q9 q1
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·exact W.g17 _k8 6 o0 erz x1 x6 x3 u2 hz.hw x5 q3 ut u1 x4 q6 q8 u0 q9 q1
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·exact W.g17 _k8 7 o0 ezr x1 erz x3 u2 x5 x0 m5 un u1 x4 q6 q8 u0 q9 q1
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·exact W.g17 _k8 8 o0 q3 x5 re erz x3 u2 y1 x1 ut u1 x4 q6 q8 q9 q1
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·exact W.g17 _k8 9 o0 q0 ez x5 x3 u2 ezr x0 m5 un u1 x4 q6 q8 u0 q9 q1
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·exact W.g17 _k8 10 o0 erz ez x5 x3 u2 ezr x0 m5 un u1 x4 q6 q8 u0 q9 q1
  ·rcases h.noGPay with q0|⟨q0,y5⟩|q0
   ·exact False.elim (W.f8 _k4 2 h.so hz.hw m9 az q0 h.b0 x1 x2 q1)
   ·rcases h.cash67 with q3|⟨q3,q2⟩
    ·exact False.elim (W.f1 _k0 0 q0 q3)
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·exact W.g18 _k9 6 m7 hz.hw x6 ur x9 x3 u2 erz q2 x1 av u1 x4 q6 q8 yn q9 q1
   ·rcases h.zeros60 with ⟨q3,q2⟩|⟨q3,q2⟩|⟨q3,q2,y1,o0⟩|⟨q3,q2,y1,o0⟩|⟨q3,q2,y1,o0⟩|⟨q3,q2,y1,o0⟩|⟨q3,q2,y1,o0⟩
    ·rcases h.cash67 with q4|⟨q4,q8⟩
     ·exact False.elim (W.f1 _k0 0 q3 q4)
     ·have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q7,y8⟩
       ·exact W.g18 _k9 7 q0 hz.hw x9 ur x1 x3 u2 q8 erz x6 av u1 x4 q6 q9 yn y8 q1
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·exact W.g17 _k8 11 q0 u0 ez ezr m5 x3 u2 q2 un re u1 x4 q6 q8 x5 q9 q1
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·exact W.g17 _k8 12 o0 erz x1 x6 x3 u2 hz.hw x5 q3 ut u1 x4 q6 q8 u0 q9 q1
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·exact W.g17 _k8 13 o0 ezr x1 erz x3 u2 x5 x0 m5 un u1 x4 q6 q8 u0 q9 q1
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·exact W.g17 _k8 14 o0 q3 x5 re erz x3 u2 y1 x1 ut u1 x4 q6 q8 q9 q1
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·exact W.g17 _k8 15 o0 q0 ez x5 x3 u2 ezr x0 m5 un u1 x4 q6 q8 u0 q9 q1
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·exact W.g17 _k8 16 o0 erz ez x5 x3 u2 ezr x0 m5 un u1 x4 q6 q8 u0 q9 q1
  ·have mixZ:=pickZero73_4 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q0,y5,y9⟩|⟨q0,y5,y9⟩|⟨q0,y5⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q3,q2,y1⟩|⟨q3,q2,y1⟩|⟨q3,q2⟩
    ·exact W.g16 _k6 6 ez kwz x3 u2 x5 uk m8 uv ut u1 x4 q6 y9 kz y1 q1
    ·exact W.g16 _k6 7 q2 ez kwz x3 u2 x5 uk m8 uv ut x4 q6 y9 kz y1 q1
    ·exact False.elim (W.f3 _k2 2 q0 q3)
   ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q3,q2,y1⟩|⟨q3,q2,y1⟩|⟨q3,q2⟩
    ·exact W.g16 _k6 8 y5 ez kwz x3 u2 x5 uk m8 uv ut x4 q6 y9 kz y1 q1
    ·exact W.g16 _k6 9 y5 ez kwz x3 u2 x5 uk m8 uv ut x4 q6 y9 kz y1 q1
    ·exact False.elim (W.f3 _k2 2 q0 q3)
   ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q3,q2,y1⟩|⟨q3,q2,y1⟩|⟨q3,q2⟩
    ·exact False.elim (W.f3 _k2 2 q3 q0)
    ·exact False.elim (W.f3 _k2 2 q3 q0)
    ·exact W.g16 _k6 10 ez kwz x3 u2 x5 uk m8 uv ut u1 x4 q6 y5 kz q2 q0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.pay.pole.1;have m7:=h.pay.floor;have m8:=h.pay.pos;have m9:=h.q.he.1;have x0:=h.q.he.2;have x3:=h.q.hc;have x4:=h.q.hL;have x5:=h.q.hi;have u1:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,t7⟩|⟨q1,q6,t7⟩|⟨q1,q6⟩
  ·rcases hf with q0|q0
   ·rcases costs53 mix hp with ⟨q3,q2⟩|⟨q3,q2,y1⟩|⟨q3,q2,y1⟩|⟨q3,q2⟩
    ·exact W.g17 _k8 17 x5 q0 ie uk x3 h.bi m8 h.q.hK ut u1 x4 q6 q2 x0 jetCost hg
    ·exact W.g17 _k8 18 h.so q3 ie x5 x3 h.b0 q0 m8 uv ut u1 x4 q6 y1 m9 jetCost hg
    ·exact False.elim (W.f3 _k2 3 q1 q3)
    ·exact False.elim (W.f3 _k2 4 q1 q3)
   ·rcases costs53 mix hp with ⟨q3,q2⟩|⟨q3,q2,y1⟩|⟨q3,q2,y1⟩|⟨q3,q2⟩
    ·exact W.g18 _k9 8 q1 q0 m9 h.so h.q.ha x3 h.b0 x5 av m8 m5 h.q.hv.1 u1 x4 q6 q2 jetCost hg
    ·exact W.g18 _k9 9 h.so q1 h.q.hv.1 m9 x5 x3 h.b0 av q0 m8 m5 un u1 x4 q6 y1 jetCost hg
    ·exact False.elim (W.f3 _k2 3 q1 q3)
    ·exact False.elim (W.f3 _k2 4 q1 q3)
  ·rcases hf with q0|q0
   ·rcases costs53 mix hp with ⟨q3,q2⟩|⟨q3,q2,y1⟩|⟨q3,q2,y1⟩|⟨q3,q2⟩
    ·exact False.elim (W.f3 _k2 5 q1 q3)
    ·exact W.g17 _k8 19 h.so q1 x5 x3 h.b0 ie q0 m8 uv ut u1 x4 q6 y1 m9 jetCost hg
    ·exact False.elim (W.f3 _k2 6 q1 q3)
    ·exact False.elim (W.f3 _k2 7 q1 q3)
   ·rcases costs53 mix hp with ⟨q3,q2⟩|⟨q3,q2,y1⟩|⟨q3,q2,y1⟩|⟨q3,q2⟩
    ·exact False.elim (W.f3 _k2 5 q1 q3)
    ·exact W.g18 _k9 10 h.so q1 h.q.hv.1 m9 x5 x3 h.b0 av q0 m8 m5 un u1 x4 q6 y1 jetCost hg
    ·exact False.elim (W.f3 _k2 6 q1 q3)
    ·exact False.elim (W.f3 _k2 7 q1 q3)
  ·rcases id hp with q0|⟨q0,y5⟩|q0
   ·exact False.elim (W.f3 _k2 8 q0 q1)
   ·rcases costs53 mix hp with ⟨q3,q2⟩|⟨q3,q2,y1⟩|⟨q3,q2,y1⟩|⟨q3,q2⟩
    ·exact False.elim (W.f3 _k2 9 q3 q1)
    ·exact False.elim (W.f3 _k2 8 q2 q1)
    ·exact W.g17 _k8 20 m8 h.so ie her gr h.b0 m9 x5 uv ut u1 y5 t7 y1 x3 jetCost q1
    ·exact False.elim (W.f3 _k2 10 q0 q3)
   ·rcases costs53 mix hp with ⟨q3,q2⟩|⟨q3,q2,y1⟩|⟨q3,q2,y1⟩|⟨q3,q2⟩
    ·exact False.elim (W.f3 _k2 4 q3 q0)
    ·exact False.elim (W.f3 _k2 11 q2 q0)
    ·exact False.elim (W.f3 _k2 10 q3 q0)
    ·exact W.g18 _k9 11 hw m7 ie x0 her gr h.bi av cm x5 uv ut u1 x4 t7 q2 jetCost q0
  ·rcases costs53 mix hp with ⟨q0,y5⟩|⟨q0,y5,y9⟩|⟨q0,y5,y9⟩|⟨q0,y5⟩
   ·exact False.elim (W.f3 _k2 12 q0 q1)
   ·exact False.elim (W.f3 _k2 13 y5 q1)
   ·exact False.elim (W.f3 _k2 14 q0 q1)
   ·exact W.g18 _k9 12 hw m7 ie av x0 her gr h.bi ut cm uv x5 u1 x4 t7 y5 jetCost q1
  ·rcases costs53 mix hp with ⟨q0,y5⟩|⟨q0,y5,y9⟩|⟨q0,y5,y9⟩|⟨q0,y5⟩
   ·exact False.elim (W.f3 _k2 15 q0 q1)
   ·exact False.elim (W.f3 _k2 16 y5 q1)
   ·exact False.elim (W.f3 _k2 17 q0 q1)
   ·exact W.g18 _k9 13 hw m7 ie av x0 her gr h.bi uv cm x5 ut u1 x4 q6 y5 jetCost q1
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.pay.pole.1;have m8:=h.pay.pos;have m9:=h.q.he.1;have x1:=h.q.hv.1;have x3:=h.q.hc;have x5:=h.q.hi;have x6:=h.q.hr;have x7:=h.q.ha;have u1:=h.cz;have u3:=h.b0;have u4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=x6;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y4|y4
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y4 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q0|q0
    ·have q3:=q0
     have q4:=q0
     obtain ⟨q5,q9⟩:=mixCell
     obtain ⟨q7,y8⟩:=jetCell
     exact W.g19 _k11 0 hk m9 u4 x7 q0 x3 u3 x1 x5 m8 av ut u1 wax0 wax1 q9 lmu y8 hg
    ·rcases nearDiv53 nuq with q3|⟨q3,q2⟩
     ·have q4:=q0
      have q5:=q0
      obtain ⟨q7,y8⟩:=mixCell
      obtain ⟨y0,y6⟩:=jetCell
      exact W.g18 _k9 14 u4 hk x5 q0 x3 u3 ie m8 uv ut u1 wax0 wax1 y8 lmu m9 y6 hg
     ·have q4:=q0
      have q5:=q0
      obtain ⟨q7,y8⟩:=mixCell
      obtain ⟨y0,y6⟩:=jetCell
      exact False.elim (W.f2 _k1 0 y0 q2 hg)
   ·rcases nu with q0|q0
    ·have q3:=q0
     have q4:=q0
     obtain ⟨q5,q9,o2,t4⟩:=mixCell
     obtain ⟨q7,y8,o5,t0⟩:=jetCell
     exact W.g19 _k11 1 hk m9 u4 x7 x3 u3 x1 x5 m8 av ut u1 wax3 wax0 hg t4 q4 t0 wax1
    ·rcases nearDiv53 nuq with q3|⟨q3,q2⟩
     ·have q4:=q0
      have q5:=q0
      obtain ⟨q7,y8,o5,t0⟩:=mixCell
      obtain ⟨y0,y6,o4,t6⟩:=jetCell
      exact W.g18 _k9 15 u4 hk x5 x3 u3 ie m8 uv ut u1 wax3 wax0 hg t0 q5 m9 t6 wax1
     ·have q4:=q0
      have q5:=q0
      obtain ⟨q7,y8,o5,t0⟩:=mixCell
      obtain ⟨y0,y6,o4,t6⟩:=jetCell
      exact False.elim (W.f2 _k1 1 q2 y0 hg)
   ·rcases nu with q0|q0
    ·have q3:=q0
     have q4:=q0
     obtain ⟨q5,q9,o2,t4⟩:=mixCell
     obtain ⟨q7,y8,o5,t0⟩:=jetCell
     exact W.g19 _k11 2 hk m9 u4 x7 wax0 x3 u3 x1 x5 m8 av ut u1 hg q0 t4 lmu t0 wax3
    ·rcases nearDiv53 nuq with q3|⟨q3,q2⟩
     ·have q4:=q0
      have q5:=q0
      obtain ⟨q7,y8,o5,t0⟩:=mixCell
      obtain ⟨y0,y6,o4,t6⟩:=jetCell
      exact W.g18 _k9 16 u4 hk x5 wax0 x3 u3 ie m8 uv ut u1 hg q0 t0 lmu m9 t6 wax3
     ·have q4:=q0
      have q5:=q0
      obtain ⟨q7,y8,o5,t0⟩:=mixCell
      obtain ⟨y0,y6,o4,t6⟩:=jetCell
      exact False.elim (W.f2 _k1 2 q2 hg y0)
   ·rcases nu with q0|q0
    ·have q3:=q0
     have q4:=q0
     obtain ⟨q5,q9,o2⟩:=mixCell
     obtain ⟨q7,y8,o5⟩:=jetCell
     exact W.g19 _k11 3 hk re u4 ie q0 y4 u3 uk x5 m8 av ut u1 o5 cm o2 lmu x6 wax2
    ·have q3:=q0
     have q4:=q0
     obtain ⟨q5,q9,o2⟩:=mixCell
     obtain ⟨q7,y8,o5⟩:=jetCell
     exact W.g17 _k8 21 u4 hk x5 y4 u3 m9 h.q.hs m8 ur ut u1 o5 cm o2 wax0 rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q0|q0
   ·rcases nu2 with q3|q3
    ·rcases nu with q4|q4
     ·exact W.g21 _k13 0 hk m9 u4 x7 q0 x5 u3 x1 cm m8 av ut u1 y2 y hL lmu3 q4 y3 q3 y4
     ·exact W.g21 _k13 1 cm hk q4 m9 q0 u4 u3 m5 x1 x5 x7 u1 y m8 x6 lmu3 y2 av y3 q3 y4
    ·rcases nu with q4|q4
     ·exact W.g21 _k13 2 cm hk q3 m9 q0 u4 u3 m5 un x5 x7 u1 y2 m8 lmu3 x6 y av y3 q4 y4
     ·exact W.g21 _k13 3 cm hk q3 re q0 u4 u3 uk ut x5 ie u1 y2 m8 x6 y q4 av y3 lmu3 y4
   ·rcases nearDiv53 nuq3 with q3|⟨q3,q2⟩
    ·rcases nu2 with q4|q4
     ·rcases nu with q5|q5
      ·exact W.g21 _k13 4 cm hk q0 m9 q4 u4 u3 x5 x1 m5 x7 u1 m8 lmu2 y y2 q5 av y3 lmu3 y4
      ·exact W.g21 _k13 5 cm hk q0 m9 q4 u4 u3 m5 x1 x5 x7 u1 y m8 q3 lmu2 y2 av y3 q5 y4
     ·rcases nu with q5|q5
      ·exact W.g21 _k13 6 cm hk q0 m9 q5 u4 u3 m5 un x5 x7 u1 y2 m8 lmu q3 y av y3 q4 y4
      ·exact W.g20 _k12 0 u4 hk x5 q0 ie u3 cm m8 uv ut u1 y2 q3 y lmu3 q5 m9 y3 q4 y4
    ·rcases nu2 with q4|q4
     ·rcases nu with q5|q5
      ·exact W.g21 _k13 7 q3 m9 lmu2 x7 q4 x5 u3 x1 cm m8 av ut u1 u4 y y2 q5 y3 hk y4
      ·exact W.g21 _k13 8 cm x6 q5 m9 q4 u4 u3 m5 lmu2 x5 x7 u1 x1 m8 y y2 av y3 hk y4
     ·rcases nu with q5|q5
      ·exact W.g21 _k13 9 cm x6 q4 m9 q5 u4 u3 m5 lmu x5 x7 u1 un m8 y y2 av y3 hk y4
      ·exact W.g20 _k12 1 u4 q3 x5 x1 u3 m9 cm m8 ut u1 hk y2 rv y q5 ur y3 q4 y4
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.pay.pole.1;have m7:=h.pay.floor;have m8:=h.pay.pos;have m9:=h.q.he.1;have x0:=h.q.he.2;have x1:=h.q.hv.1;have x2:=h.q.hv.2;have x3:=h.q.hc;have x4:=h.q.hL;have x5:=h.q.hi;have x7:=h.q.ha;have u1:=h.cz;have u2:=h.bi;have u3:=h.b0;have u4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y4|⟨y4,o7⟩|⟨y4,o7⟩|⟨y4,o7⟩
  ·have oneAll:=mainBands73 (by decide) (one y4) (mainY y4) (mainJ y4)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (W.f8 _k4 3 hw high.eq u3 x2 x1 u4 x7 wax0 hg)
   ·exact False.elim (W.f8 _k4 4 x1 x7 x2 wax0 u3 hw u4 high.eq hg)
   ·obtain ⟨q0,y5,y9⟩:=mixCell
    obtain ⟨q3,q2,y1⟩:=jetCell
    exact W.g18 _k9 17 hw x1 ut av ie u4 x3 u3 x7 hg high.eq m8 u1 wax1 wax2 y9 y1 wax0
   ·obtain ⟨q0,y5⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (57) with q3|q3
    ·rcases step53 k (69) with q4|q4
     ·exact False.elim (W.f8 _k4 5 q4 high.eq x2 x1 x7 u4 u3 hg wax0)
     ·rcases step53 i (0) with q5|q5
      ·exact False.elim (W.f9 _k5 0 q5 high.eq la x1 x7 u3 x0 hg q3 wax0)
      ·obtain ⟨q7,y8⟩:=jetCell
       exact W.g18 _k9 18 ie high.eq la x7 q5 x3 q4 x2 hg m8 av ut u1 x4 wax1 y5 y8 wax0
    ·rcases h.uCases with q4|⟨q4,q8,o3,o6,w7⟩
     ·rcases h.highCash64 high with ⟨q5,q9⟩|q5|⟨q5,q9,o2,t4⟩|⟨q5,q9,o2,t4⟩
      ·rcases h.vCases with q7|⟨q7,y8,o5,t0,w4,w9⟩
       ·rcases splitGap53 h.modT (by decide) (0) with y0|y0
        ·exact False.elim (W.f2 _k1 3 q5 q4 y0)
        ·rcases step53 k (70) with o8|o8
         ·obtain ⟨t2,w0⟩:=jetCell
          exact W.g17 _k8 22 q4 y0 o8 q3 y4 cm u4 x1 m8 u3 u1 x4 wax1 y5 ie w0 wax0
         ·obtain ⟨t2,w0⟩:=jetCell
          exact W.g17 _k8 23 q3 q7 u2 x5 y4 m9 cm o8 m8 q4 u1 x4 wax1 y5 y0 w0 wax0
       ·exact False.elim (W.f1 _k0 1 w4 q5)
      ·obtain ⟨q7,y8⟩:=jetCell
       exact W.g18 _k9 19 q3 high.eq x5 q5 y4 u2 wax0 m8 ie m9 ut u1 x4 wax1 y5 q4 y8 cm
      ·obtain ⟨q7,y8⟩:=jetCell
       exact W.g18 _k9 20 wax0 q9 u4 ie x3 u3 high.eq hg m8 x5 ut u1 x4 wax1 y5 m9 y8 q4
      ·exact False.elim (W.f9 _k5 1 x2 high.eq u4 x0 hw u3 o2 hg x1 wax0)
     ·obtain ⟨q5,q9⟩:=jetCell
      exact W.g18 _k9 21 hg u4 high.eq o3 uv x3 u3 wax0 m9 x5 q8 x1 u1 x4 wax1 y5 m8 q9
   ·obtain ⟨q0,y5,y9,o1⟩:=mixCell
    obtain ⟨q3,q2,y1,o0⟩:=jetCell
    exact W.g18 _k9 22 u3 high.eq u4 m9 x5 x3 x1 m8 hg av m5 un u1 wax1 wax3 o1 o0 wax0
   ·obtain ⟨q0,y5,y9⟩:=mixCell
    obtain ⟨q3,q2,y1⟩:=jetCell
    rcases step53 r (89) with q4|q4
    ·exact W.g18 _k9 23 x1 u4 q4 x7 high.eq x3 u3 m8 hg ie av ut u1 x4 wax2 y9 y1 wax0
    ·rcases h.vCases with q5|⟨q5,q9,o2,t4,w1,w3⟩
     ·rcases h.uCases with q7|⟨q7,y8,o5,t0,w4⟩
      ·rcases step53 k (83) with y0|y0
       ·exact W.g17 _k8 24 ie m8 x1 y0 y4 u3 cm q4 u4 q7 ut u1 x4 wax2 y9 y1 wax0
       ·exact W.g17 _k8 25 m9 x5 q4 q7 y4 u2 q5 cm m8 y0 ut u1 x4 wax2 y9 y1 wax0
      ·exact W.g18 _k9 24 x5 high.eq u4 o5 u3 x3 q5 hg m8 y8 um u1 x4 wax2 y9 m9 y1 wax0
     ·exact W.g18 _k9 25 ie high.eq x5 u4 q9 m8 x3 av u3 hg q5 ut u1 x4 wax2 y9 y1 wax0
   ·rcases h.mains60 high with ⟨q0,y5⟩|⟨q0,y5,y9,o1⟩|⟨q0,y5,y9,o1⟩|⟨q0,y5,y9,o1,t3⟩|⟨q0,y5,y9,o1,t3⟩
    ·rcases h.cash67 with q3|⟨q3,q2⟩
     ·exact False.elim (W.f1 _k0 0 q0 q3)
     ·obtain ⟨q4,q8,o3,_⟩:=mixCell
      obtain ⟨q5,q9,o2,_⟩:=jetCell
      rcases splitGap53 h.q.hp (by decide) (42) with q7|q7
      ·exact W.g18 _k9 26 x1 x7 x0 high.w2 lm x3 u2 m7 q2 x2 q7 av u1 wax1 wax2 o3 o2 wax0
      ·rcases h.vCases with y0|⟨y0,y6,o4,t6,w8,m0⟩
       ·rcases h.uCases with o8|⟨o8,m1,w6,m2,m3⟩
        ·rcases splitGap53 h.modT (by decide) (42) with t2|t2
         ·rcases step53 k (106) with o9|o9
          ·exact W.g18 _k9 27 x1 cm high.eq o9 ie q7 y4 u2 lm q2 t2 o8 u1 wax1 wax2 o3 o2 wax0
          ·exact W.g18 _k9 28 t2 x5 m9 wax0 cm high.eq y4 u2 y0 q2 o9 o8 u1 wax1 wax2 o3 q7 o2
         ·rcases step53 k (106) with o9|o9
          ·exact W.g18 _k9 29 x1 q7 o9 cm lm y4 u2 ie q2 o8 m7 u1 wax1 wax2 o3 high.eq o2 wax0
          ·rcases step53 T (174) with t1|t1
           ·rcases splitGap53 h.modT (by decide) (43) with t5|t5
            ·exact W.g18 _k9 30 o9 t5 cm m9 q7 y0 y4 u2 high.eq q2 o8 u1 wax1 wax2 o3 x5 o2 wax0
            ·exact False.elim (W.f2 _k1 4 t1 t5 un)
           ·rcases splitGap53 h.modT (by decide) (43) with t5|t5
            ·exact False.elim (W.f2 _k1 5 o8 t5 t1)
            ·exact W.g18 _k9 31 o9 o8 cm q7 m9 x5 y4 u2 y0 m7 t5 u1 wax1 wax2 o3 high.eq o2 wax0
        ·rcases splitGap53 h.q.hp (by decide) (43) with t2|t2
         ·rcases step53 T (180) with o9|o9
          ·rcases splitGap53 h.modT (by decide) (44) with t1|t1
           ·exact W.g18 _k10 0 high.eq cm w6 ie t2 y4 u2 t1 q2 lm um u1 wax1 wax2 o3 y0 o2 wax0
           ·exact False.elim (W.f2 _k1 6 t1 o8 o9)
          ·rcases step53 r (86) with t1|t1
           ·exact False.elim (W.f6 _k3 0 x1 ie lm w6 hg q7 t1)
           ·exact W.g18 _k10 1 t1 high.eq cm t2 o9 lm y4 u2 x5 y0 m7 u1 wax1 wax2 o3 uv o2 wax0
         ·exact W.g18 _k10 2 m7 cm high.eq high.w5 x5 y4 u2 ie q2 m9 um u1 wax1 wax2 o3 t2 o2 wax0
       ·exact False.elim (W.f1 _k0 1 w8 q0)
    ·obtain ⟨q3,q2,y1,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (42) with q4|q4
     ·rcases step53 p (373) with q5|q5
      ·exact False.elim (W.f9 _k5 2 o1 x1 x2 y5 q5 high.eq y4 x0 q4 wax0)
      ·obtain ⟨q7,y8,o5,_⟩:=jetCell
       exact W.g18 _k10 3 av y9 q4 x7 high.eq x3 u2 hg q5 x2 m5 x1 u1 wax1 wax2 y1 o5 wax0
     ·rcases h.vCases with q5|⟨q5,q9,o2,t4,w1,w3⟩
      ·rcases step53 p (399) with q7|q7
       ·obtain ⟨y0,y6,o4,_⟩:=jetCell
        exact W.g18 _k10 4 o1 high.eq q5 q7 ie y4 u2 y5 cm q0 ut u1 wax1 wax2 y1 q4 o4 wax0
       ·obtain ⟨y0,y6,o4,_⟩:=jetCell
        exact W.g18 _k10 5 high.eq m9 q5 q4 y4 u2 cm q7 x5 q0 ut u1 wax1 wax2 y1 y5 o4 wax0
      ·obtain ⟨q7,y8,o5,_⟩:=jetCell
       exact W.g18 _k10 6 o1 high.eq high.w2 q5 x5 y4 u2 ie cm uv ut u1 wax1 wax2 y1 q9 o5 wax0
    ·obtain ⟨q3,q2,y1,_⟩:=mixCell
     rcases h.vCases with q4|⟨q4,q8,o3,o6,w7,m4⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q5|q5
      ·exact False.elim (W.f6 _k3 1 hg lm q4 x0 y5 x7 q5)
      ·obtain ⟨q7,y8,o5,_⟩:=jetCell
       exact W.g18 _k10 7 o1 high.eq q5 x5 y4 u2 cm y5 q4 q0 ut u1 wax1 wax2 y1 lm o5 wax0
     ·exact False.elim (W.f6 _k3 2 x5 y9 high.w2 x0 q4 q8)
    ·obtain ⟨q3,q2,y1,_⟩:=mixCell
     obtain ⟨q4,q8,o3,_⟩:=jetCell
     exact W.g18 _k10 8 o1 x1 cm high.eq lm y5 y4 u2 m9 q0 ut u1 wax1 wax2 y1 ie o3 wax0
    ·obtain ⟨q3,q2,y1,_⟩:=mixCell
     obtain ⟨q4,q8,o3,_⟩:=jetCell
     exact W.g18 _k10 9 o1 m9 x1 y5 high.eq y4 u2 cm lm q0 ut u1 wax1 wax2 y1 ie o3 wax0
   ·rcases se y4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,y5⟩|⟨q0,y5,y9,o1⟩|⟨q0,y5,y9,o1⟩|⟨q0,y5,y9,o1,t3⟩|⟨q0,y5,y9,o1,t3⟩
     ·rcases h.cash67 with q3|⟨q3,q2⟩
      ·exact False.elim (W.f1 _k0 0 q0 q3)
      ·obtain ⟨q4,q8⟩:=mixCell
       obtain ⟨q5,q9⟩:=jetCell
       exact W.g18 _k10 10 m7 cm high.eq ie x5 y4 u2 lm q2 high.w2 m9 av u1 x4 y7 q8 q9 wax0
     ·obtain ⟨q3,q2⟩:=mixCell
      obtain ⟨q4,q8⟩:=jetCell
      exact W.g18 _k10 11 o1 high.eq x5 x1 lm m9 y4 u2 cm q0 ut u1 x4 y7 q2 high.w2 q8 wax0
     ·obtain ⟨q3,q2⟩:=mixCell
      obtain ⟨q4,q8⟩:=jetCell
      exact W.g18 _k10 12 o1 x5 cm high.w5 high.w2 y4 u2 ie q0 lm ut u1 x4 y7 q2 high.eq q8 wax0
     ·obtain ⟨q3,q2⟩:=mixCell
      obtain ⟨q4,q8⟩:=jetCell
      exact W.g18 _k10 13 o1 x1 m9 high.eq lm y4 u2 y5 cm q0 ut u1 x4 y7 q2 ie q8 wax0
     ·obtain ⟨q3,q2⟩:=mixCell
      obtain ⟨q4,q8⟩:=jetCell
      exact W.g18 _k10 14 o1 x1 cm y5 m9 y4 u2 high.eq lm q0 ut u1 x4 y7 q2 ie q8 wax0
    ·rcases h.mains60 high with ⟨q0,y5⟩|⟨q0,y5,y9,o1⟩|⟨q0,y5,y9,o1⟩|⟨q0,y5,y9,o1,t3⟩|⟨q0,y5,y9,o1,t3⟩
     ·rcases h.cash67 with q3|⟨q3,q2⟩
      ·exact False.elim (W.f1 _k0 0 q0 q3)
      ·obtain ⟨q4,q8⟩:=mixCell
       obtain ⟨q5,q9⟩:=jetCell
       exact W.g18 _k10 15 m7 cm m9 ie high.eq y4 u2 x5 q2 high.w2 lm av u1 x4 wax1 q8 q9 ge8
     ·obtain ⟨q3,q2⟩:=mixCell
      obtain ⟨q4,q8⟩:=jetCell
      exact W.g18 _k10 16 o1 high.eq high.w2 x1 lm m9 y4 u2 cm x5 q0 ut u1 x4 wax1 q2 q8 ge8
     ·obtain ⟨q3,q2⟩:=mixCell
      obtain ⟨q4,q8⟩:=jetCell
      exact W.g18 _k10 17 o1 ie cm high.w5 x5 y4 u2 high.w2 q0 lm ut u1 x4 wax1 q2 high.eq q8 ge8
     ·obtain ⟨q3,q2⟩:=mixCell
      obtain ⟨q4,q8⟩:=jetCell
      exact W.g18 _k10 18 o1 lm m9 high.eq y5 y4 u2 x1 cm q0 ut u1 x4 wax1 q2 ie q8 ge8
     ·obtain ⟨q3,q2⟩:=mixCell
      obtain ⟨q4,q8⟩:=jetCell
      exact W.g18 _k10 19 o1 x1 cm y5 m9 y4 u2 high.eq lm q0 ut u1 x4 wax1 q2 ie q8 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 y4 with q0|⟨q0,y5⟩|q0
   ·exact W.g18 _k10 20 av high.eq la o7 x5 q0 u3 m9 u4 m8 m5 x1 u1 x4 y y2 y3 y4
   ·exact W.g18 _k10 21 u4 x5 av o7 high.eq m9 u3 m8 y4 x1 m5 un u1 y5 y y2 y3 q0
   ·rcases h.mains60 high with ⟨q3,q2⟩|⟨q3,q2,y1,o0⟩|⟨q3,q2,y1,o0⟩|⟨q3,q2,y1,o0,t8⟩|⟨q3,q2,y1,o0,t8⟩
    ·rcases h.cash67 with q4|⟨q4,q8⟩
     ·exact False.elim (W.f1 _k0 0 q3 q4)
     ·exact W.g18 _k10 22 m7 o7 high.w2 ie high.eq y4 u2 lm q8 x5 m9 av u1 x4 y y2 y3 q0
    ·exact W.g18 _k10 23 o0 m9 x5 o7 lm high.eq x1 u2 y4 q3 ut u1 x4 y y2 high.w2 y3 q0
    ·exact W.g18 _k10 24 o0 o7 y4 high.w5 high.w2 x5 u2 ie q3 lm ut u1 x4 y y2 high.eq y3 q0
    ·exact W.g18 _k10 25 o0 lm x1 high.eq q2 y4 u2 o7 ie m9 q3 ut u1 x4 y y2 y3 q0
    ·exact W.g18 _k10 26 o0 o7 m9 q2 ie high.eq y4 u2 x1 lm q3 ut u1 x4 y y2 y3 q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 y4 with q0|⟨q0,y5,y9⟩|q0
   ·exact W.g18 _k10 27 av o7 la q0 x5 high.eq u3 m9 u4 m8 m5 x1 u1 x4 y y2 y3 y4
   ·exact W.g18 _k10 28 m8 o7 x5 av m9 high.eq high.w2 u3 x1 x7 m5 u4 u1 y5 y y2 y3 y4
   ·exact W.g18 _k10 29 q0 y4 x5 lm high.eq ie m7 u2 m9 cm high.w2 av ut u1 x4 y y2 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact W.g18 _k10 30 av high.eq m9 x5 o7 lm u3 ie u4 m8 m5 un u1 x4 y y2 y3 y4

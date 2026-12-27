import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
namespace ProximityPrize.SubmissionBinaryLower
namespace _F627_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def lV:=s (m 8 v3) (m 4 v7)
def lW:=m 4 (a (s v3 v4) v7)
def lX:=s (s (s (m 5 (a (a lV v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def lY:=s (s (s (m 5 (a (a lV v13) v6)) (m 42 v0)) (k 16)) (m 15 v13)
def lZ:=s (s (s (m 5 (a (a lV v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def o0:=a (a (a (a (a (a (a (m 1777330381 (s v0 v1)) (m 1777330381 v1)) (m (-1669426983) v2)) (m 468958113 v3)) (m 910373409 (s v4 v5))) (m (-1379324503) v6)) (m (-346223573) (s v7 v5))) (m 70055065 v8)
def o1:=a (a (a (a (a (a (a (m 1749103091 (s v0 v1)) (m 1786704536 v1)) (m (-1678353542) v2)) (m 434880934 v3)) (m 951764641 (s v4 v5))) (m 1386645510 v6)) (m (-324495875) (s v7 v5))) (m 96087264 v8)
def o2:=a (a (s (m 2 v4) v7) z1) v6
def o3:=a (a (a (a (a (a (a (m 17547086 (s v0 v1)) (m 17848850 v1)) (m (-16765892) v2)) (m 4423612 v3)) (m 9428956 (s v4 v5))) (m (-11835856) v6)) (m (-3257110) (s v7 v5))) (m 945316 v8)
def o4:=s (a (m 5 (a (a lV v16) v6)) (m 15 v6)) (m 42 v0)
def o5:=s (a (m 3 v6) v2) (m 2 v0)
def o6:=m 2 (k 32)
def o7:=m 2 v11
def o8:=s (m 4 v11) (m 2 (a v4 v0))
def o9:=m (-3) (k 32)
def oa:=m (-2) (k 32)
def ob:=s (s lV (k 34)) (m 31 v0)
def oc:=s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1
def od:=m 5 (a (a lV v14) v6)
def oe:=m 5 (a (a lV v15) v6)
def og:=m 3 (k 32)
def oh:=m 5 (a (a (s (m 8 v2) (m 4 v5)) v7) v4)
def oi:=m (-6) (k 32)
def oj:=m 3 (a (a v9 (k 34)) (m 31 v0))
def ol:=m 20 (s (a (k 3) v2) (m 2 v0))
def om:=m (-12) (k 32)
def oo:=s (s (s (a oe (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def op:=s (s (s (a od (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v14)
def oq:=a (s (m 4 v2) (m 3 v0)) v1
def os:=s (a (m 3 v3) v1) (m 2 v0)
def ot:=m 2 (a (k 10) z1)
def ou:=s (a (k 34) (m 31 v0)) z1
def ov:=s v3 v4
def ow:=s v4 v6
def ox:=a (a (m 2 v4) v0) z1
def oy:=m 4 (k 32)
def oz:=a (s (m 2 v4) v7) v6
def oA:=a v2 (m 3 v5)
def oB:=m (-4) (k 32)
def oC:=s (s (s oh (m 42 v0)) (k 16)) (m 15 v7)
def oD:=s (m 2 v7) (m 2 v0)
def oE:=a (m 2 v4) (m 2 v0)
def oF:=m 2 (s (m 3 v4) o7)
def oG:=s v14 v15
def oH:=a z0 z1
def V:=T (a (a (a (a (a o3 (m 252019 v9)) (m 1449180 v10)) (m 619825 v11)) (m 238578 v12)) (m 98545 v13)) z0
def c:=L z0 v8
def d:=L z0 v0
def b:=L z0 v1
def f:=L z0 v9
def g:=L z0 v10
def b2:=L z0 v5
def dx:=L (a v6 v5) (a v4 v0)
def I:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def t:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dZ:=L (m 2 v2) (a v3 v0)
def fc:=E (a ov v7) z0
def b5:=L z0 v11
def o:=L z0 v12
def bm:=L z0 v13
def bD:=L (m 0 (k 32)) v13
def jC:=L o6 (m 4 (a (s v0 v1) v2))
def B:=L (n (k 32)) v11
def i:=L z0 v2
def b3:=L z0 v4
def bc:=L oA v14
def cs:=L v7 (a v4 v0)
def r:=E lW (k 32)
def M:=L oB v12
def b1:=L o9 v13
def cm:=L (a (a lV v14) v6) ou
def ct:=L (a (s od (m 18 v10)) (m 10 v5)) v9
def bn:=L (a v0 v2) z1
def bX:=L v14 ox
def h:=L (m 2 v5) v10
def b4:=L (a (a v6 v0) v2) z1
def y:=L v10 z0
def ib:=L v3 (s v14 (m 2 v7))
def e:=L z0 v6
def ie:=L (s lX ol) (m 2 v9)
def bY:=L v6 v4
def ih:=L (s lX (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def ik:=L (a v4 (m 2 v7)) (m 2 v14)
def il:=L (s lX (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def dw:=L (s lX (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def fo:=L (s lX (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cI:=L (a (a ob v14) v6) v9
def gA:=L oD v14
def cS:=L (s (a (s od (m 40 v4)) (m 10 v14)) (k 2)) oj
def U:=L (a v2 v5) z1
def ck:=L z0 v14
def fp:=L v9 (k 62)
def bo:=L v2 z0
def lD:=L v4 z0
def jm:=L oH v4
def lE:=L v14 (k 3)
def lF:=L v0 (a z1 (s v0 v1))
def lG:=L (a (k 3) z1) v0
def lH:=L (s v0 v1) (m 2 z1)
def jn:=L oG oE
def lI:=L (m 2 (a z1 z1)) oG
def gB:=L (a v0 v1) z1
def im:=E (m 4 (a (s v2 v3) v5)) (k 32)
def io:=L (s (a (s oh (m 40 v3)) (m 10 v7)) (k 2)) (m 3 (a (a v6 (k 34)) (m 31 v0)))
def lJ:=L (s oC (m 10 (a (s (s (m 7 v7) (m 12 v5)) (m 4 v3)) (k 3)))) (m 2 v6)
def lK:=L v6 (k 62)
def gC:=E v1 z1
def jo:=E v7 z1
def jp:=L (k 2) v3
def lL:=L v14 (a z1 oG)
def lM:=L oG (m 2 z0)
def ip:=L v14 (k 2)
def lN:=L (m 2 oH) oG
def gD:=L (a (k 2) z1) v14
def iq:=L v6 z0
def lO:=L (a (k 2) z1) v0
def lP:=E v0 z1
def lQ:=L (a (a v4 v0) v1) z1
def lR:=L (a (k 2) z1) v7
def lS:=L v6 (k 88)
def bq:=L v5 z0
def e7:=L oH v6
def gE:=L oH v7
def gF:=L (a (k 88) z1) v9
def jq:=L v3 (k 8)
def dy:=L (a (k 8) z1) v3
def gG:=L v9 (k 87)
def cg:=L v6 z1
def lT:=L (s oC (m 20 (a (s (s (m 3 v7) (m 5 v5)) (m 2 v3)) z1))) (m 2 v6)
def lU:=L v6 (k 87)
def jr:=L v9 (k 88)
def ir:=L v4 z1
def js:=L (a (k 87) z1) v9
def jt:=L (a z1 z1) v4
def bv:=L v5 z1
def cT:=E lW o6
def ez:=L (m (-8) (k 32)) v12
def de:=L oi v13
def it:=L (s (m 5 ob) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def er:=L og lW
def iy:=L om v12
def d3:=L v5 (a v3 v0)
def e0:=L z0 (a (a v3 v7) v0)
def fb:=L lW (n (k 32))
def ga:=L (m 3 lW) v12
def ju:=L oa v13
def iz:=L lW oa
def jv:=L (a oi (m 1 lW)) v13
def z:=T (a (a (a (a (a (a (a o3 (m 25687974 v6)) (m 252019 v9)) (m 1449180 v10)) (m (-5217718) v11)) (m 619825 v12)) (m 238578 v13)) (m 98545 v14)) z0
def q:=L (n (k 32)) v12
def hm:=L (n v0) v3
def cz:=L (a (a ob v15) v6) v9
def b8:=L oA v15
def W:=L (s v11 (k 32)) v8
def x:=L (k 32) v11
def l:=L (a v0 v2) v6
def es:=L (a om (m 3 lW)) v13
def cr:=L (s o7 v0) v4
def hn:=L (a oi (m 1 lW)) v14
def j:=L oq (s (m 2 v3) v7)
def iA:=L z0 lW
def bj:=L oi v14
def bO:=L z0 v15
def fd:=L lW z0
def et:=L (a o7 v15) (a v7 v4)
def bC:=L om v13
def jw:=L o6 v0
def jx:=E v0 (k 32)
def ce:=L o6 v11
def cA:=E v8 v11
def cB:=E v11 og
def cC:=L o7 (m 3 v8)
def gb:=L oy v11
def e1:=L oy v8
def jy:=L (m 4 (a (s v0 v1) v2)) (k 32)
def cD:=L v11 v4
def ho:=L o6 lW
def gc:=L (s (m 3 lW) (m 15 (k 32))) v13
def dp:=L v7 v4
def hp:=L (m 5 (k 32)) lW
def J:=L oB v13
def cl:=L (m 7 (k 32)) lW
def ba:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def e2:=L (m (-5) (k 32)) v13
def e3:=L (m 4 (s (s (a v15 o7) v7) v4)) v16
def fe:=L v16 (k 32)
def bL:=L oB v14
def d4:=L o6 v12
def bR:=L (m 0 (k 32)) v14
def hq:=L oy v12
def iB:=L (m 6 (k 32)) v14
def hr:=L v15 (k 32)
def dq:=L o8 v15
def d5:=L o6 v13
def hs:=L v16 o6
def ht:=L v15 o6
def d6:=L (m 9 (k 32)) v13
def hu:=L v16 og
def ff:=L (s v16 (k 32)) v12
def iC:=L v17 og
def iD:=L o8 v17
def jz:=L v15 og
def cE:=L (m 2 v5) (a v4 v0)
def w:=E v11 (k 32)
def hv:=L (a oa (m 2 v16)) v14
def hw:=L (a o9 (m 3 v17)) v13
def iE:=L (m 4 (s (s (a v15 o7) v7) v4)) v17
def jA:=L (s v17 (k 32)) v12
def dr:=L o8 v16
def eu:=L (m 2 v2) v4
def e4:=L (s v15 (k 32)) v12
def jB:=L (a oa (m 2 v15)) v14
def hx:=L (a o9 (m 3 v16)) v13
def hy:=L z0 v7
def hz:=L oq (s (m 2 v3) v5)
def hA:=L (k 32) v6
def iF:=L (a v4 z1) v5
def hB:=E v5 (s (a (m 2 v6) v7) v4)
def jD:=E (m 4 (a ov v5)) (m 0 (k 32))
def jE:=E (m 4 (a ov v5)) (m 1 (k 32))
def hC:=L (a v4 z1) v7
def bk:=E v7 (s (a o7 v15) v4)
def iG:=L (m (-9) (k 32)) v13
def jF:=E (m 4 (a ov v5)) og
def jG:=L v4 (k 28)
def hD:=L (a v6 v1) (a (a oc v15) v0)
def dC:=E lW og
def hE:=L ow (m 2 (k 14))
def hF:=L (a (k 28) z1) v4
def hG:=L (m 2 (a (k 14) z1)) ow
def fg:=L (k 2) v10
def gd:=L (k 3) v15
def hH:=E lW oy
def ds:=L oa v14
def gf:=L oq (s (m 2 v3) v6)
def gg:=L (k 32) v7
def gh:=E v6 (s (a (m 2 v7) v8) v4)
def hI:=E (m 4 (a ov v6)) (m 5 (k 32))
def jH:=L (s v4 v5) (m 2 (k 10))
def iH:=L (a v0 v2) v5
def jI:=L v4 (k 22)
def jJ:=L ot (s v4 v5)
def ci:=E lW (m 5 (k 32))
def hJ:=L (a (k 22) z1) v4
def e5:=L ow (m 2 (k 11))
def jK:=L v2 z1
def iI:=L (k 32) v4
def jL:=E v3 (s (a (m 2 v4) v5) v1)
def jM:=E (m 4 (a (s v0 v1) v3)) (m 5 (k 32))
def jN:=L (s v1 v2) (m 2 (k 11))
def iJ:=E v5 z1
def jO:=L (k 4) (s (m 2 v0) v3)
def dD:=L (m 2 (a (k 11) z1)) ow
def iK:=L v7 (k 42)
def fh:=L v3 (k 21)
def iL:=L (a (k 42) z1) v7
def gi:=L (a (k 21) z1) v3
def iM:=L (k 3) v8
def iN:=L (k 2) v0
def hK:=L v0 z0
def cM:=L (a (s oe (m 18 v10)) (m 10 v5)) v9
def cF:=L (a (m 3 (s v15 v0)) v6) oF
def b9:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def b7:=E lW (m 6 (k 32))
def N:=L o9 v14
def ev:=L ow (m 2 (k 10))
def cN:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cf:=L ot ow
def hL:=L v3 (k 26)
def ew:=L (a (k 26) z1) v3
def hM:=L v10 (k 11)
def hN:=L (a (k 11) z1) v10
def gj:=L z1 v5
def gk:=L (s oo (m 20 (s o2 v15))) (m 2 v9)
def gl:=L z0 (s oz v15)
def iO:=L v9 (k 79)
def jP:=L (a v0 v1) v4
def iP:=E v5 (s (a (m 2 v7) v8) v3)
def iQ:=E v7 (k 32)
def iR:=E (m 4 (a (s v2 v3) v5)) (m 6 (k 32))
def iS:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v3) v5) z1) v4) v8))) (m 2 v6)
def jQ:=L ot ov
def jR:=L v6 (k 79)
def jS:=E v8 z1
def iT:=L (a (k 79) z1) v9
def dt:=L (k 2) o5
def hO:=L (s oo (m 20 o5)) (m 2 v9)
def iU:=L v3 z1
def jT:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def jU:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) os
def hP:=L (s o2 v15) z0
def hQ:=L (s (s (a oe (m 35 v6)) (k 25)) (m 21 v0)) v9
def d7:=L (m (-8) (k 32)) v13
def cO:=L (m 8 (k 32)) lW
def du:=E v11 o6
def hR:=L lW (m 9 (k 32))
def hS:=E lW (m 10 (k 32))
def hT:=L (m 11 (k 32)) lW
def hU:=L lW (m 15 (k 32))
def hV:=E lW (m 16 (k 32))
def hW:=L (m 17 (k 32)) lW
def bG:=T (a (a (a (a o1 (m 25227644 v9)) (m 145058969 v10)) (m 61899026 v11)) (m 30823122 v12)) z0
def gm:=L oA v13
def dE:=L (a (a lV v13) v6) ou
def gn:=L (a (s (m 5 (a (a lV v13) v6)) (m 18 v10)) (m 10 v5)) v9
def dc:=L v13 ox
def iV:=L v3 (s v13 (m 2 v7))
def iW:=L (s lY ol) (m 2 v9)
def iX:=L (s lY (m 20 (s (a v13 (k 3)) (m 4 v7)))) (m 2 v9)
def iY:=L (a v4 (m 2 v7)) (m 2 v13)
def iZ:=L (s lY (m 20 (a (s (m 3 v4) (m 2 v13)) (k 3)))) (m 2 v9)
def hX:=L (s lY (m 10 (a (s (s (m 7 v13) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def j0:=L (s lY (m 20 (a (s (s (m 3 v13) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def hY:=L (a (a ob v13) v6) v9
def go:=L (s (a (s (m 5 (a (a lV v13) v6)) (m 40 v4)) (m 10 v13)) (k 2)) oj
def hZ:=E v2 z1
def jV:=E v13 z1
def jW:=L (k 2) v4
def i0:=L v7 z0
def jX:=L (s v13 v14) oE
def jY:=L v13 (a z1 (s v13 v14))
def j1:=L oD v13
def D:=T (a (a (a (a (a (a o1 (m 10 v6)) (m 25227644 v9)) (m 145058969 v10)) (m (-525004201) v11)) (m 61899026 v12)) (m 30823122 v13)) z0
def i1:=L (a o7 v14) (a v7 v4)
def jZ:=L ow (m 2 (k 17))
def l0:=L (m 2 (a (k 17) z1)) ow
def j2:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def fi:=L (a (k 32) v6) v4
def fj:=L (m 4 (s (s (a v14 o7) v7) v4)) v15
def i2:=L (m 4 (s (s (a v14 o7) v7) v4)) v16
def j3:=L v14 (k 32)
def e6:=L o8 v14
def j4:=L (s v14 (k 32)) v12
def j5:=L v14 o6
def l1:=L v14 og
def l2:=L (a o9 (m 3 v15)) v13
def l3:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def l4:=L (a o9 (m 3 v14)) v13
def bl:=E v7 (s (a o7 v14) v4)
def i3:=L (a v6 v1) (a (a oc v14) v0)
def gp:=L (k 3) v14
def cG:=L (a (m 3 (s v14 v0)) v6) oF
def gq:=L (s op (m 20 (s o2 v14))) (m 2 v9)
def gr:=L z0 (s oz v14)
def i4:=L (s op (m 20 o5)) (m 2 v9)
def i5:=L (s o2 v14) z0
def i6:=L (s (s (a od (m 35 v6)) (k 25)) (m 21 v0)) v9
def b6:=T (a (a (a (a (a (a o0 (m 25094585 v9)) (m 136446642 v10)) (m 10000 v11)) (m 41794282 v12)) (m 13223695 v13)) (m 30781130 v14)) z0
def gs:=L oD v15
def dF:=L (a (a lV v15) v6) ou
def cP:=L v15 ox
def j6:=L v3 (s v15 (m 2 v7))
def j7:=L (s lZ ol) (m 2 v9)
def j8:=L (s lZ (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def j9:=L (a v4 (m 2 v7)) (m 2 v15)
def ja:=L (s lZ (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def dG:=L (s lZ (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def fk:=L (s lZ (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cQ:=L (s (a (s oe (m 40 v4)) (m 10 v15)) (k 2)) oj
def l5:=L v15 (a z1 (s v15 v16))
def l6:=L (s v15 v16) (m 2 z0)
def l7:=L (s v15 v16) oE
def i7:=L v15 (k 2)
def l8:=L (m 2 oH) (s v15 v16)
def l9:=L (a (k 62) z1) v9
def gu:=L (a (k 2) z1) v15
def i8:=L (m 3 lW) v13
def A:=T (a (a (a (a (a (a (a (a o0 (m 1539643146 v6)) (m 25094585 v9)) (m 136446642 v10)) (m (-470869166) v11)) (m 10000 v12)) (m 41794282 v13)) (m 13223695 v14)) (m 30781130 v15)) z0
def bb:=L (n (k 32)) v13
def gv:=L (a om (m 3 lW)) v14
def jb:=L (a oi (m 1 lW)) v15
def bE:=L oi v15
def bP:=L z0 v16
def bi:=L oA v16
def ey:=L (a o7 v16) (a v7 v4)
def cH:=L om v14
def jc:=L (s (m 3 lW) (m 15 (k 32))) v14
def dv:=L (a (a ob v16) v6) v9
def cR:=E v3 (s v4 v7)
def i9:=L (m (-5) (k 32)) v14
def dH:=L (m 4 (s (s (a v16 o7) v7) v4)) v17
def la:=L v17 (k 32)
def fl:=L oB v15
def dd:=L (m 0 (k 32)) v15
def lb:=L oy v13
def jd:=L (m 6 (k 32)) v15
def ia:=L o6 v14
def lc:=L v17 o6
def fm:=L (m 9 (k 32)) v14
def gw:=L (s v17 (k 32)) v13
def je:=L (a oa (m 2 v17)) v15
def jf:=L (a o9 (m 3 v18)) v14
def ld:=L (m 4 (s (s (a v16 o7) v7) v4)) v18
def jg:=L o8 v18
def lf:=L (a oa (m 2 v18)) v15
def jh:=L (a o9 (m 3 v17)) v14
def lg:=L (s v16 (k 32)) v13
def lh:=L (a oa (m 2 v16)) v15
def bd:=E v7 (s (a o7 v16) v4)
def li:=L (m (-9) (k 32)) v14
def gx:=L (a v6 v1) (a (a oc v16) v0)
def lj:=E (m 4 (a ov v6)) og
def lk:=L (s v4 v5) (m 2 (k 14))
def dI:=L oa v15
def ic:=L (k 3) v16
def ji:=E v16 z1
def cu:=L o9 v15
def dJ:=L (a (s (m 5 (a (a lV v16) v6)) (m 18 v10)) (m 10 v5)) v9
def cj:=L (a (m 3 (s v16 v0)) v6) oF
def ll:=L v10 (k 10)
def lm:=L (a (k 10) z1) v10
def ln:=L oH v0
def lo:=L z0 (s (a (s (m 2 v3) v5) v4) v8)
def lp:=L ov (m 2 (k 10))
def lq:=L v6 (k 53)
def lr:=L (a (k 53) z1) v9
def ig:=L z0 (s oz v16)
def gy:=L (s (s (s o4 (k 31)) (m 15 v16)) (m 20 (s o2 v16))) (m 2 v9)
def ls:=L (a (m 3 (s v5 v0)) v3) (m 2 (s (m 3 v2) (m 2 v4)))
def jj:=L (k 2) os
def jk:=L v1 z0
def lu:=L (s v2 v3) (m 2 (k 10))
def lv:=E v4 (s (a (m 2 v5) v6) v2)
def lw:=E v5 (k 32)
def lx:=L (s (a (a (s (m 2 v2) v4) z1) v3) v6) os
def ly:=L ot (s v2 v3)
def lz:=L (k 2) v16
def lA:=L o5 (s o2 v16)
def lB:=L (s (s (s o4 (k 21)) (m 15 v16)) (m 20 (s o2 v16))) (m 2 v9)
def lC:=L (s (s (s o4 (k 21)) (m 15 v16)) (m 20 o5)) (m 2 v9)
def ii:=L (s o2 v16) z0
def ij:=L (s (s (a (m 5 (a (a lV v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def gz:=L (m (-8) (k 32)) v14
def jl:=L (s (s (s o4 (k 31)) (m 15 v16)) (m 20 o5)) (m 2 v9)
def b0:Int:=252019
def be:Int:=238578
def bf:Int:=619825
def bg:Int:=98545
def bh:Int:=945316
def bp:Int:=715734
def br:Int:=1449180
def bs:Int:=1859475
def bt:Int:=295635
def bu:Int:=756057
def bw:Int:=280220260
def bx:Int:=120000
def bz:Int:=158684340
def bA:Int:=369373560
def bB:Int:=501531384
def bF:Int:=2835948
def bH:Int:=123124520
def bI:Int:=167177128
def bJ:Int:=40000
def bK:Int:=52894780
def bM:Int:=123798052
def bN:Int:=4347540
def bQ:Int:=61646244
def bS:Int:=1890632
def bT:Int:=192174528
def bU:Int:=301135020
def bV:Int:=6171846
def bW:Int:=840660780
def bZ:Int:=1239650
def ca:Int:=197090
def cb:Int:=3260726744
def cc:Int:=477156
def cd:Int:=50455288
def ch:Int:=603528
def cn:Int:=25227644
def co:Int:=301764
def cp:Int:=50189170
def cq:Int:=880394369
def cv:Int:=13852118
def cw:Int:=26334158496
def cx:Int:=290117938
def cy:Int:=75202890
def cJ:Int:=100378340
def cK:Int:=11282996720
def cL:Int:=2057282
def cU:Int:=1128299672
def cV:Int:=1505675100
def cW:Int:=1637359704
def cX:Int:=223489033
def cY:Int:=3181970
def cZ:Int:=4627112
def d0:Int:=7680722
def d1:Int:=815181686
def d2:Int:=9820458
def d8:Int:=145058969
def d9:Int:=2518022
def da:Int:=3273486
def db:Int:=627268766
def df:Int:=1253815597
def dg:Int:=13098130
def dh:Int:=16454011724
def di:Int:=1846867800
def dj:Int:=18808577608
def dk:Int:=2507656920
def dl:Int:=600000
def dm:Int:=793421700
def dn:Int:=8186798520
def dz:Int:=582513104
def dA:Int:=6132707553
def dB:Int:=674301656
def dK:=-970849813
def dL:Int:=1309813
def dM:Int:=13167079248
def dN:Int:=26196260
def dO:Int:=30823122
def dP:Int:=337150828
def dQ:Int:=3761446791
def dR:Int:=4306658
def dS:Int:=4608422
def dT:Int:=545786568
def dU:Int:=61899026
def dV:Int:=6635418
def dW:Int:=7540710
def dX:Int:=8586014
def dY:Int:=96087264
def e8:Int:=10030524776
def e9:Int:=1045304
def ea:Int:=1047426
def eb:Int:=13157162
def ec:Int:=1923823716
def ed:Int:=19574788
def ee:Int:=2211806
def ef:Int:=2513570
def eg:Int:=27637347372
def eh:Int:=31802024
def ei:Int:=5239252
def ej:Int:=5260786
def ek:Int:=576523584
def el:Int:=742788312
def em:Int:=75283755
def en:Int:=905292
def eo:Int:=9619118580
def ep:Int:=9754330
def eA:=-4731996
def eB:Int:=100910576
def eC:Int:=1153047168
def eD:Int:=123292488
def eE:Int:=125382846
def eF:Int:=1254537532
def eG:Int:=1431468
def eH:Int:=151365864
def eI:Int:=1747539312
def eJ:Int:=1810584
def eK:Int:=184938732
def eL:Int:=210165195
def eM:Int:=2115890436
def eN:Int:=2256599344
def eO:Int:=2471569074
def eP:Int:=247596104
def eQ:Int:=2479300
def eR:Int:=30091574328
def eS:Int:=3384899016
def eT:Int:=36739366
def eU:Int:=369877464
def eV:Int:=371394156
def eW:Int:=3713941560
def eX:Int:=3718950
def eY:Int:=384349056
def eZ:Int:=39671085
def f0:Int:=434880934
def f1:Int:=504038
def f2:Int:=510083824
def f3:Int:=522652
def f4:Int:=591270
def f5:Int:=657400604
def f6:Int:=71370272
def f7:Int:=756829320
def f8:Int:=876064430
def f9:Int:=92343390
def fa:Int:=923433900
def fq:=-1105903
def fr:=-469716907
def fs:Int:=1266598276
def ft:Int:=1294571124
def fu:Int:=13818673686
def fv:Int:=1401101300
def fw:Int:=150405780
def fx:Int:=150567510
def fy:Int:=1764133
def fz:Int:=1849387320
def fA:Int:=196414310
def fB:Int:=2094852
def fC:Int:=2101651950
def fD:Int:=212925616
def fE:Int:=21981566
def fF:Int:=225608670
def fG:Int:=2898360
def fH:Int:=3085923
def fI:Int:=3439083280
def fJ:Int:=3602654890
def fK:Int:=3758447832
def fL:Int:=3781264
def fM:Int:=396710850
def fN:Int:=4093399260
def fO:Int:=41556354
def fP:Int:=4203303900
def fQ:Int:=435176907
def fR:Int:=480955929
def fS:Int:=4809559290
def fT:Int:=5066393104
def fU:Int:=5641498360
def fV:Int:=5671896
def fW:Int:=5765235840
def fX:Int:=6206102
def fY:Int:=6272687660
def fZ:Int:=6769798032
def g0:Int:=752837550
def g1:Int:=785657240
def g2:Int:=8227005862
def g3:Int:=83588564
def g4:Int:=851702464
def g5:Int:=859770820
def g6:Int:=8703538140
def g7:Int:=9257769
def g8:Int:=9404288804
def g9:Int:=9574410982
def gH:=-30091574328
def gI:=-33653092
def gJ:=-5239252
def gK:=-92244657
def gL:Int:=1011452484
def gM:Int:=1089236061
def gN:Int:=1160471752
def gO:Int:=12265415106
def gP:Int:=1253828460
def gQ:Int:=12545375320
def gR:Int:=13046428020
def gS:Int:=140110130
def gT:Int:=1513658640
def gU:Int:=15302514720
def gV:Int:=1579260690
def gW:Int:=15965499348
def gX:Int:=1740707628
def gY:Int:=1856970780
def gZ:Int:=1881806298
def h0:Int:=193686538
def h1:Int:=2095700536
def h2:Int:=253125603
def h3:Int:=2599759092
def h4:Int:=272893284
def h5:Int:=274604846
def h6:Int:=290727048
def h7:Int:=334354256
def h8:Int:=36134302596
def h9:Int:=4035665088
def ha:Int:=404729476
def hb:Int:=4351769070
def hc:Int:=451217340
def hd:Int:=501891700
def he:Int:=525004201
def hf:Int:=580235876
def hg:Int:=665851130
def hh:Int:=7426618616
def hi:Int:=818679852
def hj:Int:=83198731200
def hk:Int:=8778052832
def hl:Int:=924693660
def iu:=-10030524776
def iv:=-15847098642
def iw:=-4203303900
def ix:=-468958113
@[reducible] def c0:List FQ.C:=[p [lO,lP] [1,1],p [jw,jx] [1,1],p [iN,hK] [1,1],p [hK,iN] [1,1]]
@[reducible] def c1:List FQ.C:=[p [lF,lG,lH] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [jC,jy] [1,1]]
@[reducible] def c3:List FQ.C:=[p [jK,iI,jL,jM,jN,iJ,jO] [10,12,-6,1,10,-6,2],p [iU,d,jT,jU,gC,iJ] [2,1,1,1,-3,1],p [iU,b2,iI,ls,jj,jk,lu] [19,6,8,2,3,3,12]]
@[reducible] def c4:List FQ.C:=[p [d,lv,lw,jj,lx,jk,ly,cg] [8,3,6,1,3,4,9,6]]
@[reducible] def c5:List FQ.C:=[p [b3,gB,im,io,lJ,lK,gC,jo,jp] [10,135,-20,1,1,5,-135,65,80],p [b,lQ,im,io,lR,jm,lS,bq] [93,93,-10,1,15,98,3,60],p [b3,gB,im,io,lT,lU,gC,jo,jp] [25,312,-50,2,3,12,-312,180,240],p [i,bn,hy,b,hz,hA,iF,hB,jD] [14,6,1,2,2,2,5,-1,1],p [i,bn,hy,b,hz,hA,iF,hB,jE] [14,6,1,2,2,2,5,-1,1],p [i,bn,hy,b,hz,hA,hB,jF,jG] [14,6,6,2,2,12,-6,1,10]]
@[reducible] def c6:List FQ.C:=[p [bv,i,bn,c,b,gf,gg,gh,hI,jH] [10,14,6,6,2,2,12,-6,1,10],p [i,c,b,gf,gg,iH,gh,hI,jI,jJ] [14,6,2,2,12,6,-6,1,16,6],p [i,b,gf,gg,iH,gh,hI,iM,fh,bq] [56,8,8,8,24,-4,-1,4,20,24],p [gB,jP,iP,iQ,iR,iS,jQ,jR,gC,jS] [2,40,40,80,-10,1,40,2,-42,30],p [bv,i,bn,b,gf,gg,gh,lj,lk,iM] [10,14,6,2,2,12,-6,1,10,6],p [ir,b,gB,iP,iQ,iR,lo,iS,lp,lq] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c7:List FQ.C:=[p [bG,c,e,d,b3,b,f,g,cE,I,dZ,fc,b5,o] [1,dY,1466445472,755891861,313634383,37601445,cn,d8,233834421,79799962,759376809,324495875,dU,dO],p [bG,c,B,e,d,b,f,h,U,d3,dZ,e0,fb,ga] [12,eC,el,16639746120,4349490192,hc,302731728,gX,3335606320,710203616,8402318092,7527225192,1745661531,eU]]
@[reducible] def c8:List FQ.C:=[p [V,c,d,b,f,g,b2,dx,I,t,dZ,fc,b5,o,bm] [1,bh,4396742,co,b0,br,702224,5469622,702224,5664010,2016712,-2406900,bf,be,bg],p [V,c,d,b,f,g,b2,dx,I,t,dZ,fc,b5,o,bD] [1,bh,4396742,co,b0,br,702224,5469622,702224,5664010,2016712,-2406900,bf,be,bg],p [V,c,B,d,b,bY,h,b4,t,r,M,b1,y,e7,gF] [1,bh,bf,11270812,co,bV,fH,1404448,d0,fq,be,bg,1636743,3421160,b0],p [V,c,B,cg,d,b,h,b4,t,r,M,b1,y,js,jt] [1,bh,bf,2750686,11270812,co,fH,1404448,d0,fq,be,bg,1636743,b0,bV],p [V,c,B,cg,d,b,f,h,d3,b4,dZ,e0,fb,ga,ju] [1,bh,bf,3884436,11645938,co,b0,br,da,7951420,4407236,bV,1641505,be,bg],p [V,c,B,cg,d,b,f,h,d3,b4,dZ,e0,fb,ga,bD] [1,bh,bf,3884436,11645938,co,b0,br,da,7951420,4407236,bV,1641505,be,bg],p [V,c,B,cg,d,b,f,h,d3,b4,dZ,e0,ga,iz,jv] [1,bh,bf,3884436,11645938,co,b0,br,da,7951420,4407236,bV,be,1542960,bg],p [bG,c,B,e,i,b3,b,f,gm,I,t,r,M,dE,gn] [1548,148743084672,95819692248,4672055123259,2372366038000,346385315199,58207036860,26577321578,80598426542,302233028401,2142696418836,-329495774542,47714192856,18223069872,12475071334],p [bG,c,B,e,i,bn,b,dc,f,h,r,M,dE,y,iV] [4,eY,eP,6801119572,42018257048,48731671216,fw,16837420088,eB,eF,-7466945403,eD,eF,dB,18091957620],p [bG,c,B,e,i,b3,b,dc,h,t,r,M,dE,y,iW] [42,h9,h3,125628575732,48231601944,4991005016,gV,5216274142,13172644086,64659030594,-10027117243,ft,81531098,7080167388,529780524],p [bG,c,B,e,b3,b,dc,g,h,I,t,r,M,dE,iX] [42,h9,h3,96467245960,15736154668,gV,15559608182,2861351040,3231125658,9941518428,25303905954,-10531670123,ft,333807538,529780524],p [bG,c,B,e,i,b3,b,h,t,r,M,dE,y,iY,iZ] [42,h9,h3,109653628914,26877318788,7599142087,gV,13172644086,48684083776,-10027117243,ft,81531098,7080167388,7987473409,529780524],p [bG,c,B,e,bn,b,dc,g,b2,I,t,r,M,dE,hX] [62,5957410368,3837739612,125730150500,34624117944,2331289590,61433613890,8993656078,3084612012,20987637752,13729263078,-16823110577,1911033564,1130943230,782056964],p [bG,c,B,e,bn,b,dc,g,b2,I,t,r,M,dE,j0] [62,5957410368,3837739612,134433687680,15955661384,2331289590,54243735350,8993656078,5607376412,22249019952,21802109158,-15561728377,1911033564,500252130,782056964],p [bG,c,B,e,i,b3,b,f,hY,gm,I,t,r,M,gn] [1548,148743084672,95819692248,4672055123259,2372366038000,346385315199,58207036860,8354251706,18223069872,80598426542,302233028401,2142696418836,-329495774542,47714192856,12475071334],p [bG,c,B,e,i,bn,b3,b,gm,I,t,r,M,go,gn] [54,5188712256,3342547404,168802391003,116533588749,19948304511,2083481517,2030478030,6811463880,4543176327,85659279486,-13313047909,1664448588,309038623,fQ],p [bG,c,B,e,bn,b,dc,g,b2,U,I,r,M,go,iV] [12,eC,el,21644206912,2048944104,hc,13653497628,gX,10564073208,9091482576,4499907912,-6105537629,eU,eB,15167156268],p [bG,c,B,e,d,i,b3,b,dc,h,t,r,M,y,iW] [2,bT,bM,5931841498,163062196,2203564552,245431772,cy,252276440,db,3032412258,fr,bQ,dP,cn],p [bG,c,B,e,d,b3,b,dc,g,b2,I,t,r,M,iX] [2,bT,bM,4577782782,667615076,590384728,cy,f7,cx,73768076,664152804,1014200738,fr,bQ,cn],p [bG,c,B,e,i,b3,bm,b,h,t,r,M,y,iY,iZ] [2,bT,bM,5338074374,1520583184,126976698,163062196,cy,db,2438645134,fr,bQ,dP,296883562,cn],p [bG,c,B,e,d,b3,b,dc,h,t,r,M,y,hX,bo] [2,bT,bM,2904524218,415338636,749984652,cy,2018211520,db,5094978,fr,bQ,dP,cn,3346517128],p [bG,c,B,e,d,b,g,r,M,hX,hZ,jV,bq,jW,i0] [2,bT,bM,2899429240,2438645134,cy,cx,fr,bQ,cn,3356707084,2018211520,eF,4791502670,5094978],p [bG,c,B,e,i,bn,b,f,bv,h,t,j1,cT,ez,dE] [2,bT,bM,11192001064,37219279846,24993104374,cy,cd,dB,cx,7791441278,db,-1471977999,bQ,db],p [bG,c,B,e,i,bn,b3,bm,b,hY,I,t,cT,ez,gn] [18,1729570752,1114182468,56994860875,35968578551,4177125853,2233379867,1034333468,676826010,309038623,4920124049,26080784178,-4025631139,554816196,d8],p [bG,c,B,e,i,bn,b,g,h,gm,I,t,cT,ez,go] [6,ek,eV,16892022950,9107756340,1781301372,fF,860086812,10267002,f7,736295316,7583578134,-1156874281,eK,cd],p [bG,c,B,e,bn,b,hY,bv,it,I,t,j1,cs,er,iy] [24,2306094336,1485576624,46211736706,14756569174,902434680,170286549,4774479720,d8,6010339146,6751618771,170286549,21879828275,4400448392,739754928],p [D,q,e,d,b,j,f,h,U,W,x,l,r,bC,cr] [1,dU,1057945218,438032215,h6,h2,cn,d8,dP,dY,1331871801,328700302,17842568,dO,cq],p [D,q,e,d,b,j,f,h,U,W,l,cD,r,bC,ce] [1,dU,1057945218,1318426584,h6,h2,cn,d8,dP,dY,328700302,cq,17842568,dO,451477432],p [D,e,d,b,f,bv,h,W,x,l,j2,cD,ho,gc,o] [8,5260103914,15269624120,1819565178,201821152,2697206624,gN,768698112,3105568250,7351813864,1518753618,6536903746,850139987,246584976,495192208],p [D,c,e,d,b,j,f,g,b2,cE,l,ba,w,d6,hq] [1,dY,720794390,775183043,255041912,217440467,cn,d8,1133519972,cq,hg,35685136,he,dO,dU],p [D,c,e,d,b,j,f,g,b2,cE,l,ba,w,hq,d6] [1,dY,720794390,775183043,255041912,217440467,cn,d8,1133519972,cq,hg,35685136,he,dU,dO],p [D,c,q,e,d,b,j,f,g,l,w,dC,de,hG,bq] [1,dY,dU,1601188759,1655577412,h6,h2,cn,d8,hg,he,17842568,dO,cq,db]]
@[reducible] def c9:List FQ.C:=[p [D,c,q,d,b,j,f,g,w,ci,bD,hJ,bq,e5,bo] [1,dY,dU,989726282,h6,h2,cn,d8,he,17842568,dO,2267039889,db,1386645520,hg],p [D,c,q,e,d,b,f,g,l,w,ci,bD,bq,dD,iK] [2,bT,bM,2189875106,6854913266,cy,cd,cx,3356707084,1050008402,-217440467,bQ,eF,2773291150,1518753618],p [D,c,q,i,b,j,f,g,l,w,ci,bD,bq,dD,fh] [8,768698112,495192208,77944833492,15352881068,15052069508,201821152,gN,31163383796,4200033608,-3114025627,246584976,5018150128,20070219636,39081194052],p [D,c,q,d,b,j,f,g,l,w,ci,bD,bq,iL,gi] [4,eY,eP,11667870378,442113802,291708022,eB,hf,5546582080,2100016804,951764641,eD,2509075064,2800783086,4963166256]]
@[reducible] def c10:List FQ.C:=[p [V,c,B,i,b3,b,f,bc,I,t,cs,r,M,b1,cm,ct] [43,40648588,26652475,h5,94140804,12975852,7374887,22345414,81866918,ha,h0,gK,10258854,4237435,5035764,3461930],p [V,c,B,i,bn,b,bX,f,h,b4,r,M,b1,cm,y,ib] [2,bS,bZ,205953020,221984938,ch,83251750,f1,bV,17499866,-36911397,cc,ca,bV,da,89423596],p [V,c,B,e,i,b3,b,bX,h,t,r,M,b1,cm,y,ie] [14,13234424,8677550,59936049,163100468,15311404,4224696,17376770,43202922,216552808,gI,3340092,1379630,264560,22914402,fy],p [V,c,B,b3,b,bX,g,bY,h,I,t,r,M,b1,cm,ih] [6,fV,eX,5966927,eJ,22208300,3833106,16463765,4861974,13653564,36644112,-15142808,eG,f4,473410,bu],p [V,c,B,e,i,b3,b,h,t,r,M,b1,cm,y,ik,il] [14,13234424,8677550,6747499,92006028,23999789,4224696,43202922,163364258,gI,3340092,1379630,264560,22914402,26594275,fy],p [V,c,B,bn,b,bX,g,b2,b4,I,t,r,M,b1,cm,dw] [62,58609592,38429150,9388622,18709368,613731069,89849160,25046688,336871470,203850570,142762036,-169243978,14791836,6109790,11276051,7812589],p [V,c,B,b,bX,g,bY,h,b4,I,t,r,M,b1,cm,fo] [2,bS,bZ,ch,17425953,1897961,1701111,1000399,7458474,5171447,7865208,-5162750,cc,ca,215377,b0],p [V,c,B,i,b3,b,f,cI,bc,I,t,cs,r,M,b1,ct] [43,40648588,26652475,h5,94140804,12975852,2339123,5035764,22345414,81866918,ha,h0,gK,10258854,4237435,3461930],p [V,c,B,i,bn,b3,b,I,t,gA,cs,r,M,b1,cS,ct] [3,bF,bs,27720655,11133585,2904849,en,8050119,25392254,3780285,14871682,-7448099,bp,bt,171509,241530],p [V,c,B,d,b,bX,g,b2,U,b4,I,r,M,b1,cS,ib] [6,fV,eX,36225950,eJ,68766042,8695080,16979266,10190470,46585010,21909936,-30757451,eG,f4,f1,76326612],p [V,c,B,e,d,i,b3,b,bX,h,t,r,M,b1,y,ie] [2,bS,bZ,8070967,1587360,22393004,2262932,ch,2520190,bV,30482584,eA,cc,ca,da,b0],p [V,c,B,d,i,b3,b,bX,g,b2,I,t,r,M,b1,ih] [2,bS,bZ,6627740,11291450,253139,ch,7560570,fG,11837414,12090553,10321064,eA,cc,ca,b0],p [V,c,B,e,i,b3,ck,b,h,t,r,M,b1,y,ik,il] [2,bS,bZ,2097757,15486964,1141987,1587360,ch,bV,24509374,eA,cc,ca,da,2986605,b0],p [V,c,B,b,bX,bY,h,r,M,b1,cS,y,dw,fp,bo,lD] [3000,2835948000,1859475000,905292000,32604265485,33297944810,9257769000,-7736955380,715734000,295635000,28944269,4910229000,412980369,156736545,50297676000,23910342260],p [V,c,B,b,h,b4,r,M,b1,cS,y,dw,fp,bo,jm,lE] [4350,4112124600,2696238750,1312673400,13423765050,41691798945,-24399027360,1037814300,428670750,700991293,7119832050,1257843638,3522378505,31239831255,160886161840,90112621645],p [V,c,B,d,b,bX,h,t,r,M,b1,y,dw,gD,iq,bo] [2,bS,bZ,455894,ch,23813176,bV,240304,eA,cc,ca,da,b0,3651656,22171313,33051176],p [V,c,B,i,b,h,b4,t,r,M,b1,cS,y,dw,e7,gE] [54,51047064,33470550,979427550,16295256,166639842,267739254,808523232,-107602372,12883212,5321430,4032304,88384122,bu,461068067,197189424],p [V,c,B,b,bX,g,bY,h,b4,I,t,r,M,b1,fo,jq] [16,15125056,9917200,4828224,141130640,3553330,28685278,19633550,32961044,29741218,87905396,-49270949,3817248,1576720,2016152,45659924],p [V,c,B,b,bY,h,r,M,b1,cS,y,fo,dy,gG,bo,ip] [5574,5269191384,3454904550,1682032536,59078381364,17200934802,-3484963835,1329833772,549289830,782198932,9123205482,596737064,65874797788,2135317018,93453082008,30038610500],p [V,c,B,cg,d,b,h,r,M,b1,cS,y,dy,gG,bo,gD] [10,9453160,6198250,113215355,79807247,3017640,30859230,13285980,2385780,985450,1028641,16367430,138525680,565733,167658920,15429615],p [V,c,B,d,b,g,b2,dx,I,r,M,b1,cS,fo,dy,ip] [194,183391304,120246050,1567507338,58542216,281140920,2623054604,567809680,1626291524,-48506055,46284132,19117730,8069742,12341230,1480595388,742839970],p [V,c,B,b,g,b2,b4,I,r,M,b1,cS,dy,gD,jr,ir] [206,194735096,127683950,62163384,298531080,1248832676,933540800,1260116476,412270225,49147068,20300270,48905812,4516577452,733587180,94801522,2923064920],p [V,c,B,cg,d,b,bX,h,I,t,r,M,b1,y,gD,gF] [1,bh,bf,3452910,7131553,co,2734811,2383699,702224,d0,fq,be,bg,934519,2734811,b0],p [V,c,B,i,b3,b,f,bc,I,t,cs,r,M,bD,cm,ct] [43,40648588,26652475,h5,94140804,12975852,7374887,22345414,81866918,ha,h0,gK,10258854,4237435,5035764,3461930],p [V,c,B,i,bn,b,bX,f,h,b4,r,M,bD,cm,y,ib] [2,bS,bZ,205953020,221984938,ch,83251750,f1,bV,17499866,-36911397,cc,ca,bV,da,89423596],p [V,c,B,e,i,b3,b,bX,h,t,r,M,bD,cm,y,ie] [14,13234424,8677550,59936049,163100468,15311404,4224696,17376770,43202922,216552808,gI,3340092,1379630,264560,22914402,fy],p [V,c,B,b3,b,bX,g,bY,h,I,t,r,M,bD,cm,ih] [6,fV,eX,5966927,eJ,22208300,3833106,16463765,4861974,13653564,36644112,-15142808,eG,f4,473410,bu],p [V,c,B,e,i,b3,b,h,t,r,M,bD,cm,y,ik,il] [14,13234424,8677550,6747499,92006028,23999789,4224696,43202922,163364258,gI,3340092,1379630,264560,22914402,26594275,fy],p [V,c,B,bn,b,bX,g,b2,b4,I,t,r,M,bD,cm,dw] [62,58609592,38429150,9388622,18709368,613731069,89849160,25046688,336871470,203850570,142762036,-169243978,14791836,6109790,11276051,7812589],p [V,c,B,b,bX,g,bY,h,b4,I,t,r,M,bD,cm,fo] [2,bS,bZ,ch,17425953,1897961,1701111,1000399,7458474,5171447,7865208,-5162750,cc,ca,215377,b0],p [V,c,B,i,b3,b,f,cI,bc,I,t,cs,r,M,bD,ct] [43,40648588,26652475,h5,94140804,12975852,2339123,5035764,22345414,81866918,ha,h0,gK,10258854,4237435,3461930],p [V,c,B,i,bn,b3,b,g,I,t,gA,cs,r,M,bD,cS] [3,bF,bs,27157085,8959815,1697199,en,bN,g7,24989704,3780285,5613032,-5837899,bp,bt,b0]]
@[reducible] def c11:List FQ.C:=[p [V,c,B,e,i,b,f,bv,h,b4,gA,cs,cT,ez,de,cm] [1,bh,bf,114078392,106062433,co,b0,da,br,122828325,fH,38539952,-7277749,be,bg,fH],p [V,c,B,i,b3,b,cI,bc,b4,I,t,cs,cT,ez,de,ct] [2,bS,bZ,7985276,4106651,ch,343018,1148118,4678246,3644569,14200779,14938081,-4508042,cc,ca,161020],p [V,c,B,i,b,g,h,bc,b4,I,t,cs,cT,ez,de,cS] [6,fV,eX,26035480,eJ,8309193,385887,7560570,17919630,6788796,43786520,32540092,-11675798,eG,f4,f1],p [V,c,B,e,i,b,cI,bv,it,b4,I,t,gA,er,iy,de] [2,bS,bZ,17635807,36473072,ch,141743,4164260,120765,12326696,4814306,24024774,141743,3702942,cc,ca],p [z,q,e,d,b,j,f,bv,h,W,x,l,es,cr,iA,bj] [3,bs,fE,22977620,dX,d0,bu,d2,bN,bF,39575314,ed,bp,dN,1624550,bt],p [z,q,e,d,b,j,f,h,U,W,x,l,r,bC,bj,cr] [3,bs,eh,eb,dX,d0,bu,bN,d2,bF,39575314,ep,f3,bp,bt,dN],p [z,q,e,d,b,j,f,bv,h,l,r,bC,ce,cr,cA,bj] [3,bs,fE,22977620,dX,d0,bu,d2,bN,ed,f3,bp,39575314,dN,-2835948,bt],p [z,q,e,d,b,j,f,bv,h,l,r,bC,cr,cB,cC,bj] [3,bs,fE,22977620,dX,d0,bu,d2,bN,ed,f3,bp,dN,-38629998,bh,bt],p [z,q,e,d,b,j,f,h,U,l,r,bC,cr,gb,e1,bj] [3,bs,eh,eb,dX,d0,bu,bN,d2,ep,f3,bp,dN,eT,bF,bt],p [z,e,d,b,j,f,bv,h,W,x,l,cD,ho,gc,o,bj] [3,fE,49173880,dX,d0,bu,d2,bN,bF,13379054,ed,dN,1624550,bp,bs,bt],p [z,c,e,d,b,j,f,g,b2,cE,l,ba,w,hq,d6,iB] [3,bF,fE,22977620,dW,dV,bu,bN,33876982,dN,ed,e9,15653154,bs,bp,bt],p [z,c,q,e,d,b,j,f,g,l,w,dC,de,bL,hG,bq] [3,bF,bs,48177826,49173880,dX,d0,bu,bN,ed,15653154,f3,bp,bt,dN,18515538],p [z,c,q,d,b,j,f,g,w,ci,bD,bR,hJ,bq,e5,bo] [3,bF,bs,29599092,dX,d0,bu,bN,15653154,f3,bp,bt,67752614,18515538,fO,ed],p [z,c,q,e,d,b,f,g,l,w,ci,bD,bR,bq,dD,iK] [1,bh,bf,10938794,34312978,co,b0,br,16765892,5217718,fq,be,bg,bV,13852568,d0],p [z,c,q,i,b,j,f,g,l,w,ci,bD,bR,bq,dD,fh] [4,fL,eQ,388742788,76349156,75142100,1008076,5796720,155237956,20870872,-15528415,954312,394180,24687384,99829484,194703412],p [z,c,q,d,b,j,f,g,l,w,ci,bD,bR,bq,iL,gi] [2,bS,bZ,58427747,2060415,1456887,f1,fG,27704236,10435436,4714478,cc,ca,12343692,13800579,24791362],p [bG,c,B,e,b,dc,g,jX,b2,jY,I,t,r,M,go,j0] [60,fW,eW,137071782815,2256086700,38664963300,g6,1751458140,7362953160,1751458140,22499539560,27851066700,-13568105920,fz,104680258,599808933],p [D,q,cg,d,hm,b,f,g,cI,bc,d3,W,x,l,es,cr] [4,eP,1076068910,6347980672,1209156007,fw,55528987,hf,45381589,45381589,2372930297,eY,2939429668,6668032579,eD,2327548708],p [D,q,e,d,i,ck,b,j,f,g,bc,W,x,fd,es,i1] [30,gY,41599365600,13844689818,hh,g9,14004177654,12876134304,f7,hb,fY,2882617920,18826689174,402379167,hl,15847098642],p [D,q,i,ck,b,j,f,g,bc,W,x,l,r,bC,i1,jZ] [48,2971153248,67352763662,48585490822,33495495330,31690625970,1210926912,6962830512,10036300256,4612188672,96655569180,11114929542,10626741777,1479509856,58621791078,55444055418],p [D,q,e,d,b,j,f,g,b2,bc,W,l,r,bC,i1,l0] [12,el,20929932856,11288590204,4346558450,3895341110,302731728,gX,193279674,2573501622,eC,1985376442,643027753,eU,2573501622,6275563058],p [D,q,d,b,cI,bv,h,U,bc,W,l,cD,fi,dp,gc,er] [2,bM,4952721088,cy,cd,235312830,cx,287622962,cd,bT,3018628834,857833874,194882506,2124217074,bQ,503289775],p [D,q,e,d,b,cI,h,U,bc,W,x,l,cD,dp,hp,J] [2,bM,40430324,4717408258,cy,cd,cx,522935792,cd,bT,194882506,2783316004,1052716380,2124217074,318351043,bQ],p [D,q,e,d,b,cI,h,U,bc,W,x,l,cD,dp,cl,bC] [2,bM,40430324,4717408258,cy,cd,cx,522935792,cd,bT,194882506,2783316004,1052716380,2124217074,318351043,bQ],p [D,c,e,d,b,j,f,h,U,x,l,ba,o,j3,e2,e6] [2,bT,eM,f8,f2,f0,cd,cx,dB,eO,f5,f6,bM,cq,bQ,cq],p [D,c,e,d,b,j,f,h,U,x,l,ba,j5,d4,d5,e6] [2,bT,eM,f8,f2,f0,cd,cx,dB,eO,f5,f6,cq,bM,bQ,cq],p [D,c,e,d,b,j,f,h,U,x,l,ba,d4,d6,e6,j3] [2,bT,eM,f8,f2,f0,cd,cx,dB,eO,f5,f6,bM,bQ,cq,cq],p [D,c,e,d,b,j,f,h,U,x,l,ba,d4,d6,e6,j5] [2,bT,eM,f8,f2,f0,cd,cx,dB,eO,f5,f6,bM,bQ,cq,cq],p [D,c,e,d,b,j,f,h,U,x,l,ba,d4,d6,e6,l1] [2,bT,eM,f8,f2,f0,cd,cx,dB,eO,f5,f6,bM,bQ,cq,cq],p [D,e,d,b,j,f,g,cE,W,l,ba,eu,j4,ce,l4,e6] [1,1236840794,517159841,255041912,217440467,cn,d8,313634383,dY,149804726,35685136,258023202,dU,188556631,dO,154368392],p [D,c,i,ck,b,j,f,g,bc,x,l,hC,bl,cT,o,iG] [6,ek,24590278288,3763017377,6497105892,6271497222,eH,870353814,eF,6885084612,8319873120,9240675903,-5017554909,2483427210,eV,eK],p [D,c,q,d,i,b,f,h,bc,x,i3,bl,dC,de,hE,hF] [12,eC,el,66987052,2130610848,10912342360,302731728,gX,1348603312,6858281232,5230562510,-6579165822,1310638453,eU,21870308750,21469764808]]
@[reducible] def c12:List FQ.C:=[p [D,c,q,e,d,i,b,j,f,bv,x,bl,dC,de,fg,gp] [10,960872640,618990260,13866455200,4614896606,384643652,4668059218,4292044768,252276440,fY,5314690418,-5282366214,1058820049,308231220,1450589690,5282366214],p [D,c,e,d,i,ck,b,j,f,g,bc,x,bl,hH,o,b1] [30,2882617920,41599365600,13844689818,hh,g9,14004177654,12876134304,f7,hb,fY,15944071254,iv,3176460147,gY,hl],p [D,c,q,i,b,j,f,bv,x,bl,ci,bD,fg,gp,fh,e7] [24,2306094336,1485576624,15690813904,14895259408,13992824728,605463456,15054450384,16447174288,-14523637556,2079678457,739754928,3481415256,14523637556,9229793212,33279492480],p [D,c,q,e,d,b,f,bv,bl,w,ci,bD,gp,gi,bo,ct] [36,3459141504,2228364936,51369828410,62967711276,1353652020,618077246,19680496196,-8389658408,2120834420,6468467167,1109632392,9840248098,53134299812,60420727512,cx],p [D,c,i,b,f,b2,bc,x,cG,bl,b9,b7,o,J,ct,ev] [72,6918283008,234659319544,2707304040,1236154492,78680964980,39347319124,3827271222,15632352897,10450918947,79038363861,-13630215572,4456729872,2219264784,hf,118372009717],p [D,c,i,b,f,l,bl,cN,w,b7,o,J,ct,cf,bq,hL] [144,13836566016,846626603668,5414608080,2472308984,0xfd644d4df4,5802358760,268036071764,1159349609520,-319011469135,8913459744,4438529568,gN,346758056548,78721984784,1167004151964],p [D,c,e,d,b,l,bl,w,b7,o,J,ct,cf,bq,ew,hM] [4,eY,837690096,13709826532,fw,6713414168,504552880,3109122564,702910535,eP,eD,eB,1499969304,1499969304,8587588916,1236154492],p [D,c,e,d,b,cI,l,bl,w,b7,o,J,cf,bq,ew,hN] [4,eY,1241332400,10581598676,fw,eB,6713414168,eB,2301837956,400178807,eP,eD,2307253912,2509075064,4147523572,hf],p [D,c,b,f,U,x,l,cG,bl,b7,o,J,ct,gj,gp,e5] [144,13836566016,5414608080,2472308984,162644546187,7654542444,79038363861,110303069655,178978565616,-27260431144,8913459744,4438529568,gN,83922561403,157733002109,236744019434],p [D,c,e,b,cI,U,l,bl,cN,w,b7,o,J,ct,gj,dD] [18,1729570752,47101201721,676826010,309038623,27067571371,3142792385,1034333468,5009290142,31555903122,-4025631139,1114182468,554816196,d8,17227323273,14231460994],p [D,c,i,ck,b,h,l,bl,b9,w,b7,o,J,y,gq,ev] [4,eY,14692012319,705377475,fw,eF,379253083,-200824595,5256543351,1698367614,-939433814,eP,eD,dB,cd,5167328997],p [D,c,b,h,l,bl,w,b7,o,J,y,gr,gq,cf,iO,bo] [62,5957410368,2331289590,19445331746,49602338192,117616115504,267782491470,-44370828247,3837739612,1911033564,10451675668,79985941734,3763017377,43616257686,5961920826,54455581412],p [D,c,e,d,b,h,l,bl,w,b7,o,J,y,gr,cf,iT] [2,bT,671121488,6854913266,cy,db,3356707084,759376809,2568762020,-217440467,bM,bQ,dP,759376809,2013914341,cd],p [D,c,d,ck,b,h,cG,bl,w,b7,o,J,y,dt,i4,bo] [6,ek,5921012546,368147658,fF,gZ,3407404584,9097236774,7714880418,-1409150721,eV,eK,gL,2899986808,75682932,14483766700],p [D,c,e,d,b,h,l,cG,bl,w,b7,o,J,y,i5,i6] [6,ek,12348104146,4765368,fF,gZ,10070121252,5793763762,15888166650,11751303458,-2165980041,eV,eK,gL,2249953956,eH],p [D,c,q,e,d,b,cI,bc,l,cG,bl,b9,w,cl,d7,ct] [54,5188712256,3342547404,54799608710,29578152477,2030478030,927115869,9840248098,48846777730,25664527956,70256336174,7986016360,66204787378,12076893417,1664448588,fQ],p [D,c,q,e,d,i,b,h,bl,b9,w,cl,d7,y,gr,gq] [2,bT,bM,2264758278,1180127720,1677362572,cy,db,760809202,1258517414,2571626806,469716907,bQ,dP,508532762,cn],p [D,c,q,d,b,h,l,cG,b9,cN,w,cl,d7,y,dt,i4] [12,eC,el,15008411153,hc,3763612596,8762862867,504552880,4259571118,2786980486,15429760836,2818301442,eU,2022904968,2633587555,eH],p [D,c,q,e,d,b,h,l,cG,bl,w,cl,d7,y,i5,i6] [6,ek,eV,12348104146,4765368,fF,gZ,10070121252,5793763762,15888166650,11751303458,2165980041,eK,gL,2249953956,eH],p [D,c,q,e,d,b,cI,bc,l,cG,bl,b9,w,bC,cO,ct] [54,5188712256,3342547404,54799608710,29578152477,2030478030,927115869,9840248098,48846777730,25664527956,70256336174,7986016360,66204787378,1664448588,12076893417,fQ],p [D,c,q,e,d,i,b,h,bl,b9,w,bC,cO,y,gr,gq] [2,bT,bM,2264758278,1180127720,1677362572,cy,db,760809202,1258517414,2571626806,bQ,469716907,dP,508532762,cn],p [D,c,q,d,b,h,l,cG,b9,cN,w,bC,cO,y,dt,i4] [12,eC,el,15008411153,hc,3763612596,8762862867,504552880,4259571118,2786980486,15429760836,eU,2818301442,2022904968,2633587555,eH],p [D,c,q,e,d,b,h,l,cG,bl,w,bC,cO,y,i5,i6] [6,ek,eV,12348104146,4765368,fF,gZ,10070121252,5793763762,15888166650,11751303458,eK,2165980041,gL,2249953956,eH],p [D,q,e,d,i,b,j,f,g,bc,i3,bl,du,cA,b1,hR] [30,gY,51173776582,4270278836,hh,23578588636,3301723322,f7,hb,fY,g9,iv,-18826689174,-2882617920,hl,3176460147],p [D,e,d,i,b,j,f,g,b2,bc,bl,du,cA,b1,hS,o] [10,13866455200,4614896606,5667009866,4668059218,4292044768,252276440,1450589690,g9,5282366214,-5282366214,-6275563058,-960872640,308231220,1058820049,618990260],p [D,q,e,d,b,f,g,h,bc,cG,bl,b9,du,cA,b1,hT] [42,h3,65072953574,36584174712,gV,1059561048,396326310,5696150388,4984329132,6833841734,15517196070,16376629908,21713536558,-4035665088,ft,4566249807],p [D,q,e,d,i,b,j,f,g,bc,i3,bl,cB,cC,b1,hU] [30,gY,51173776582,4270278836,hh,23578588636,3301723322,f7,hb,fY,g9,iv,-17865816534,960872640,hl,3176460147],p [D,e,d,ck,b,j,f,g,bc,cG,b9,cB,cC,b1,hV,o] [18,26915660155,11946950691,2104509789,4205373396,3528547386,454097592,2611061442,3763612596,1956040795,3083140404,472865270,ek,554816196,-192690510,1114182468],p [D,q,e,b,g,cI,h,bc,l,cG,bl,b9,cB,cC,b1,hW] [2,bM,2990788406,cy,12216740,cd,277901198,232911712,372581244,539623322,1436413542,687803532,1636225846,64058176,bQ,318351043],p [D,q,e,d,i,ck,b,j,f,g,bc,W,bl,b9,e1,b1] [3,185697078,4159936560,2231525021,2436773940,110385059,765125736,652321401,75682932,fQ,db,99704953,-737653825,1058820049,188556839,92469366],p [b6,c,d,b,j,b5,f,g,b2,dx,I,t,fc,o,bm,ck] [2,gS,835061329,7019,7019,20000,cp,h4,39077649,gM,39070630,1630342315,-937902188,g3,26447390,61562260],p [b6,c,d,b,j,f,g,b2,dx,I,t,fc,o,bm,x,bR] [2,gS,835061329,7019,7019,cp,h4,39077649,gM,39070630,1630342315,-937902188,g3,26447390,20000,61562260]]
@[reducible] def c13:List FQ.C:=[p [b6,c,q,d,b5,bY,h,b4,t,r,J,N,y,e7,gF] [4,bw,bI,4004849224,bJ,eN,cU,156254444,cb,ix,bK,bH,dz,156282520,cJ],p [b6,c,q,cg,d,b5,h,b4,t,r,J,N,y,js,jt] [4,bw,bI,2100316824,4004849224,bJ,cU,156254444,cb,ix,bK,bH,dz,cJ,eN],p [b6,c,q,cg,d,b,j,b5,f,h,d3,b4,e0,fb,i8,ds] [12,bW,bB,4901572384,14330607424,h1,h1,bx,bU,cW,3495078624,11650321652,8865498568,2255067207,bz,bA],p [b6,c,q,cg,d,b,j,f,h,d3,b4,e0,fb,i8,x,bR] [12,bW,bB,4901572384,14330607424,h1,h1,bU,cW,3495078624,11650321652,8865498568,2255067207,bz,bx,bA],p [b6,c,q,cg,d,b,j,b5,f,g,d3,b4,e0,i8,iz,hn] [12,bW,bB,535279840,19788473104,1004127400,1004127400,bx,bU,cW,fZ,16016614196,7773925432,bz,1885693647,bA]]
@[reducible] def c14:List FQ.C:=[p [V,c,B,i,b,bX,jn,h,b4,t,r,M,b1,cS,y,dw,lI] [55,51992380,34090375,114199700,16597020,188484745,100420540,169725765,209869140,413227310,-116575925,13121790,5419975,2710793,90020865,2864333,100420540],p [V,c,B,d,b3,b,g,b2,dx,lL,I,t,r,M,b1,dw,lM] [2,bS,bZ,18623345,25455039,ch,fG,26353209,5645725,20161520,16525588,240304,eA,cc,ca,b0,20161520],p [V,c,B,bn,b,g,jn,b2,b4,I,t,r,M,b1,dw,ip,lN] [2,bS,bZ,1185969,ch,fG,18966229,7044096,12477419,9693894,240304,eA,cc,ca,b0,20161520,18966229],p [z,q,d,hm,b,f,g,cz,U,b8,d3,W,x,l,es,cr,hn] [2,bZ,35093158,8845339,ch,504035,fG,3,5827542,3,6516141,bS,16142556,27704239,cc,12343680,ca],p [z,q,d,i,bO,b,j,f,g,b8,W,x,l,fd,es,et,hn] [1,bf,18479230,16370140,cY,dS,dR,b0,br,cL,bh,fX,cv,233147,be,ei,bg],p [z,q,e,d,i,bO,b,j,f,g,b8,W,x,fd,es,et,bj] [1,bf,cv,cZ,d9,cY,dS,dR,b0,br,cL,bh,fX,331692,be,ei,bg],p [z,q,e,d,i,bO,b,j,f,g,b8,W,x,r,bC,bj,et] [1,bf,cv,cZ,d9,cY,dS,dR,b0,br,cL,bh,fX,ea,be,bg,ei],p [z,q,e,d,i,bO,b,j,f,g,b8,r,bC,ce,et,cA,bj] [1,bf,cv,cZ,d9,cY,dS,dR,b0,br,cL,ea,be,fX,ei,-945316,bg],p [z,q,e,d,i,bO,b,j,f,g,b8,r,bC,et,cB,cC,bj] [3,bs,fO,13881336,7554066,9545910,13825266,12919974,bu,bN,bV,3142278,bp,15717756,-17672990,bh,bt],p [z,q,e,d,i,bO,b,j,f,g,b8,r,bC,et,gb,e1,bj] [1,bf,cv,cZ,d9,cY,dS,dR,b0,br,cL,ea,be,ei,ej,bh,bg],p [z,q,d,b,cz,bv,h,U,b8,W,x,l,cD,dp,gc,er,bj] [1,bf,23838634,co,b0,107693,br,2409736,b0,bh,891368,14104137,5163770,10704950,be,2325675,bg],p [z,q,e,d,b,cz,h,U,b8,W,x,l,cD,dp,hp,J,bj] [1,bf,107693,23730941,co,b0,br,2517429,b0,bh,891368,13996444,5163770,10704950,1609941,be,bg],p [z,q,e,d,b,cz,h,U,b8,W,x,l,cD,dp,cl,bC,bj] [1,bf,107693,23730941,co,b0,br,2517429,b0,bh,891368,13996444,5163770,10704950,1609941,be,bg],p [z,c,e,d,b,j,f,h,U,x,l,ba,o,hr,e2,dq,bL] [3,bF,eh,eb,dW,dV,bu,bN,d2,eT,ep,e9,bs,dg,bp,dg,bt],p [z,c,e,d,b,j,f,h,U,x,l,ba,o,e2,dq,hr,bL] [3,bF,eh,eb,dW,dV,bu,bN,d2,eT,ep,e9,bs,bp,dg,dg,bt],p [z,c,e,d,b,j,f,h,U,x,l,ba,ht,d4,d5,dq,bR] [3,bF,eh,eb,dW,dV,bu,bN,d2,eT,ep,e9,dg,bs,bp,dg,bt],p [z,c,e,d,b,j,f,h,U,x,l,ba,d4,d5,dq,ht,bR] [3,bF,eh,eb,dW,dV,bu,bN,d2,eT,ep,e9,bs,bp,dg,dg,bt],p [z,c,e,d,b,j,f,h,U,x,l,ba,d4,d6,dq,jz,bR] [3,bF,eh,eb,dW,dV,bu,bN,d2,eT,ep,e9,bs,bp,dg,dg,bt],p [z,c,i,bO,b,j,f,g,b8,x,l,hC,bk,cT,o,iG,bj] [3,bF,123027340,18785525,32304496,31399204,bu,bN,bV,34261588,fO,46198075,-24957371,12381893,bs,bp,bt],p [z,c,q,d,i,b,f,h,b8,x,hD,bk,dC,de,bL,hE,hF] [1,bh,bf,3318,1869038,9073648,b0,br,1091162,5736490,4385942,-5477104,1087068,be,bg,18238060,17841640],p [z,c,q,e,d,i,b,j,f,bv,x,bk,dC,de,bL,fg,gd] [1,bh,bf,cv,cZ,460740,dS,dR,b0,bV,ej,gJ,ea,be,bg,br,ei],p [z,c,e,d,i,bO,b,j,f,g,b8,x,bk,hH,o,b1,ds] [1,bh,cv,cZ,d9,cY,dS,dR,b0,br,cL,ej,gJ,ea,bf,be,bg]]
@[reducible] def c15:List FQ.C:=[p [z,c,q,i,b,j,f,bv,x,bk,ci,bD,bR,fg,gd,fh,e7] [3,bF,bs,19890668,18452378,17547086,bu,18515538,20409470,-18031312,2563889,bp,bt,bN,18031312,11567780,fO],p [z,c,q,e,d,b,f,bv,bk,w,ci,bD,bR,gd,gi,bo,cM] [4,fL,eQ,57018672,70188344,1207056,686036,21466984,-9123292,2624288,7148133,954312,394180,10733492,59168580,67063568,322040],p [z,c,i,b,f,b2,b8,x,cF,bk,b9,b7,o,J,N,cM,ev] [1,bh,32453866,co,171509,10948196,5438314,452660,2200575,1565961,10945361,-1911003,bf,be,bg,80510,16455243],p [z,c,i,b,f,l,bk,cN,w,b7,o,J,N,cM,cf,bq,hL] [2,bS,117216544,ch,343018,150748328,805100,37168500,160719636,-44228245,bZ,cc,ca,161020,47901992,10733492,161624956],p [z,c,e,d,b,l,bk,w,b7,o,J,N,cM,cf,bq,ew,hM] [4,fL,7991908,137251912,1207056,67063568,5040380,30951632,7037395,eQ,954312,394180,1008076,14606624,14606624,86167068,12348648],p [z,c,e,d,b,cz,l,bk,w,b7,o,J,N,cf,bq,ew,hN] [4,fL,12024212,106001556,1207056,1008076,67063568,1008076,22887024,4013167,eQ,954312,394180,22671232,24687384,41811724,5796720],p [z,c,b,f,U,x,l,cF,bk,b7,o,J,N,cM,gj,gd,e5] [2,bS,ch,343018,22586423,905320,10945361,15346511,25022644,-3822006,bZ,cc,ca,161020,11852931,21821989,32910486],p [z,c,e,b,cz,U,l,bk,cN,w,b7,o,J,N,cM,gj,dD] [5,4726580,130410318,1508820,857545,75004140,8825320,2870295,13995371,87810664,-11270105,3099125,1192890,492725,402550,48170410,39114011],p [z,c,i,bO,b,h,l,bk,b9,w,b7,o,J,N,y,gk,ev] [4,fL,147320059,6836447,1207056,12343692,3661727,-1796067,52680475,17278738,-9463992,eQ,954312,394180,6546972,f1,51746745],p [z,c,b,h,l,bk,w,b7,o,J,N,y,gl,gk,cf,iO,bo] [31,29304796,9354684,95663613,245032384,588689316,1339127890,-222138243,19214575,7395918,3054895,50739033,400834066,18785525,216450792,29758461,274710268],p [z,c,e,d,b,h,l,bk,w,b7,o,J,N,y,gl,cf,iT] [1,bh,3258072,34312978,co,fH,16765892,3840361,12898440,fq,bf,be,bg,1636743,3840361,10012207,b0],p [z,c,d,bO,b,h,cF,bk,w,b7,o,J,N,y,dt,hO,bo] [6,fV,59370794,3394398,eJ,18515538,34134240,91447752,77664852,-14195988,eX,eG,f4,d2,29001556,bu,144718048],p [z,c,e,d,b,h,l,cF,bk,w,b7,o,J,N,y,hP,hQ] [3,bF,61301005,526500,en,g7,50297676,28845079,79360554,58993946,-10878279,bs,bp,bt,4910229,10954968,bu],p [z,c,q,e,d,b,cz,b8,l,cF,bk,b9,w,cl,d7,bj,cM] [3,bF,bs,30036758,16918224,en,514527,5366746,27580162,14338389,39370598,4337692,37040794,6762063,bp,bt,241530],p [z,c,q,e,d,i,b,h,bk,b9,w,cl,d7,bj,y,gl,gk] [2,bS,bZ,22498002,11999828,16506400,ch,bV,7726424,12509546,25888284,4731996,cc,ca,da,5206234,b0],p [z,c,q,d,b,h,l,cF,b9,cN,w,cl,d7,bj,y,dt,hO] [12,11343792,7437900,151000567,3621168,37031076,89988141,5040380,41797244,28219652,155329704,28391976,2862936,1182540,19640916,25744133,1512114],p [z,c,q,e,d,b,h,l,cF,bk,w,cl,d7,bj,y,hP,hQ] [3,bF,bs,61301005,526500,en,g7,50297676,28845079,79360554,58993946,10878279,bp,bt,4910229,10954968,bu],p [z,c,q,e,d,b,cz,b8,l,cF,bk,b9,w,bC,cO,cM,bj] [3,bF,bs,30036758,16918224,en,514527,5366746,27580162,14338389,39370598,4337692,37040794,bp,6762063,241530,bt],p [z,c,q,e,d,i,b,h,bk,b9,w,bC,cO,y,gl,gk,bj] [2,bS,bZ,22498002,11999828,16506400,ch,bV,7726424,12509546,25888284,cc,4731996,da,5206234,b0,ca],p [z,c,q,d,b,h,l,cF,b9,cN,w,bC,cO,y,dt,hO,bj] [12,11343792,7437900,151000567,3621168,37031076,89988141,5040380,41797244,28219652,155329704,2862936,28391976,19640916,25744133,1512114,1182540],p [z,c,q,e,d,b,h,l,cF,bk,w,bC,cO,y,hP,hQ,bj] [3,bF,bs,61301005,526500,en,g7,50297676,28845079,79360554,58993946,bp,10878279,4910229,10954968,bu,bt],p [z,q,e,d,i,b,j,f,g,b8,hD,bk,du,cA,b1,ds,hR] [1,bf,17034088,1445142,d9,7790392,1124688,b0,br,cL,cY,gJ,-6206102,-945316,be,bg,ea],p [z,e,d,i,b,j,f,g,b2,b8,bk,du,cA,b1,ds,hS,o] [1,cv,cZ,5699992,dS,dR,b0,br,9545910,ei,gJ,-6206102,-945316,be,bg,ea,bf],p [z,q,e,d,b,f,g,h,b8,cF,bk,b9,du,cA,b1,ds,hT] [21,13016325,325221086,183429168,6337044,5292399,1275111,29157669,23764476,34326608,79215348,82079814,110844706,-19851636,5010138,2069445,23223963],p [z,q,e,d,i,b,j,f,g,b8,hD,bk,cB,cC,b1,ds,hU] [3,bs,51102264,4335426,7554066,23371176,3374064,bu,bN,bV,9545910,-15717756,-17672990,bh,bp,bt,3142278],p [z,e,d,bO,b,j,f,g,b8,cF,b9,cB,cC,b1,ds,hV,o] [24,358443884,158813580,28604388,55285170,48042834,6048456,34780320,49374768,25993052,40208826,6127968,7562528,5725872,2365080,-2520255,14875800],p [z,q,e,b,g,cz,h,b8,l,cF,bk,b9,cB,cC,b1,ds,hW] [6,eX,89884464,eJ,115203,1512114,8579877,6623774,10934378,16194020,43470400,20759300,49689764,bS,eG,f4,9659646],p [z,q,e,d,i,bO,b,j,f,g,b8,W,bk,b9,e1,b1,ds] [1,bf,cv,7420248,8104294,388834,ef,ee,b0,br,cL,325486,-2446116,3491420,619830,be,bg],p [D,c,e,d,b,j,f,h,U,x,l,ba,j4,hr,e2,e6,dq] [2,bT,eM,f8,f2,f0,cd,cx,dB,eO,f5,f6,bM,756596317,bQ,bM,756596317],p [D,c,e,d,i,ck,b,j,f,g,bc,x,ba,ht,d4,d5,fj] [60,fW,hj,27689379636,14853237232,19148821964,gU,gR,gT,g6,gQ,31888142508,12705840588,7923549321,eW,fz,7923549321],p [D,c,e,d,b,j,f,g,b2,bc,cE,l,ba,e4,w,d6,fj] [3,288261792,3895555898,1087568609,765125736,652321401,75682932,fQ,3152963812,el,1403202587,264380662,354651512,185697078,89435979,92469366,185697078],p [D,e,d,i,ck,b,j,f,g,bc,W,ba,o,e4,ce,l2,fj] [60,hj,27689379636,14853237232,19148821964,gU,gR,gT,g6,gQ,fW,12705840588,1338554199,2375387361,37653378348,fz,7923549321]]
@[reducible] def c16:List FQ.C:=[p [b6,c,q,e,i,b3,b5,f,I,t,gs,r,J,N,dF,cM] [172,12049471180,7188616504,38997863192,248245067220,37939156116,1720000,3012445152,41997768556,225695485592,8548423560,-37262045979,2274475540,5294354360,2029306220,1303823468],p [b6,c,q,i,bn,b5,cP,f,h,b4,r,J,N,dF,y,j6] [4,bw,bI,36862283512,39150993104,bJ,15672023136,cJ,cU,4388998340,-6925638159,bK,bH,cU,dz,16800322808],p [b6,c,q,e,i,b3,b5,cP,h,t,r,J,N,dF,y,j7] [84,5884625460,3510719688,22647554932,104935608156,4994708884,840000,10422238430,23694293112,133123463064,-20622820613,1110790380,2585614920,117487270,12232775184,1053972570],p [b6,c,q,i,b5,cP,g,b2,b4,I,t,r,J,N,dF,j8] [212,14851673780,8860387784,182340013380,2120000,77809212886,28926688104,111633495576,17991660568,115616630404,143516806200,-55438174917,2803423340,6525599560,1991567414,2660026010],p [b6,c,q,i,b3,b5,bY,h,t,r,J,N,dF,y,j9,ja] [84,5884625460,3510719688,62541730816,1116718661,840000,9089109438,23694293112,101386798694,-20622820613,1110790380,2585614920,117487270,12232775184,15868332185,1053972570],p [b6,c,q,b5,cP,g,bY,h,b4,I,t,r,J,N,dF,dG] [212,14851673780,8860387784,2120000,208301054886,3862209052,22661789640,25064479052,149989177668,34735403564,67229267800,-60457091917,2803423340,6525599560,4501025914,2660026010],p [b6,c,q,b5,cP,bY,h,b4,I,t,r,J,N,dF,y,fk] [212,14851673780,8860387784,2120000,183206469886,42486511790,41877851002,113351083568,17922031614,102361686800,-57445741717,2803423340,6525599560,2995350814,12951162898,2660026010],p [b6,c,q,i,b3,b5,f,cz,b8,I,t,cs,r,J,N,cM] [172,12049471180,7188616504,178797764396,33664944336,1720000,983138932,2029306220,8548423560,29175133216,199520257740,43272074972,-37262045979,2274475540,5294354360,1303823468],p [b6,c,q,e,i,bn,b3,b5,b8,I,t,r,J,N,cQ,cM] [4,bw,bI,1456078134,8777792264,1543593844,25177802,bJ,hd,223854742,6481152584,-1005695753,bK,bH,23352288,30321476],p [b6,c,q,d,b5,cP,g,b2,U,b4,I,r,J,N,cQ,j6] [12,bW,bB,9985127924,bx,14299205532,cW,971771260,224673628,12291554504,fK,-6361877897,bz,bA,cJ,15804880632],p [b6,c,q,e,d,i,b3,b5,cP,h,t,r,J,N,y,j7] [4,bw,bI,1005724782,234974540,4862662556,249032544,bJ,hd,cU,6272076944,dK,bK,bH,dz,cp],p [b6,c,q,cg,d,i,b5,cP,g,b2,I,t,r,J,N,j8] [4,bw,bI,752809474,1238757940,2349377444,bJ,cV,dT,eN,eN,2256943344,dK,bK,bH,cp],p [b6,c,q,i,bO,b5,bY,h,dx,t,r,J,N,y,j9,ja] [4,bw,bI,2855208060,56152,bJ,264975778,1010840478,234918388,4766457996,dK,bK,bH,465053910,752809474,cp],p [b6,c,q,b3,b5,bY,h,r,J,N,cQ,y,dG,fp,bo,i0] [3228,226137749820,134911942296,1190834012602,32280000,4114766723294,910537835304,-0xf55d7208d3,42686087460,99361487640,56874572192,470088074928,10663982286,110946360768,5388910301124,5404041876768],p [b6,c,q,bn,b5,cP,h,r,J,N,y,dG,fp,bo,gE,iq] [40,2802202600,1671771280,13046007602,400000,55173260880,cK,-11586238740,528947800,1231245200,5825131040,689665761,375548122,53731071718,8772678220,51724651315],p [b6,c,q,i,b5,h,b4,t,r,J,N,cQ,y,dG,fp,e7] [540,37829735100,22568912280,1689993806304,5400000,152320455720,831014412084,880234982520,-170497814095,7140795300,16621810200,9026397376,78639269040,1692449508,16913015244,0xed7d3cfa5c],p [b6,c,q,b5,cP,h,t,r,J,N,cQ,y,dG,l9,gu,iq] [21000,1471156365000,877679922000,210000000,8790650483730,5923573278000,0xff148d2fb9c,-4066471994240,277697595000,646403730000,83640161012,3058193796000,76804029087,122457743790,3900930571950,0x9ac102b313d],p [b6,c,q,i,b5,h,b4,t,r,J,N,cQ,y,dG,e7,gE] [108,7565947020,4513782456,191795140596,1080000,30464091144,50066844408,161013205176,-22197811351,1428159060,3324362040,803026720,15727853808,fx,66880974410,33826030488],p [b6,c,q,i,b5,cP,bY,h,b4,t,r,J,N,y,fk,jq] [16,1120881040,668708512,346654548,160000,14052967600,5011263776,4513198688,5050803468,11003341404,-5381074659,211579120,492498080,2330052416,200756680,5990701628],p [b6,c,q,b5,g,bY,b2,I,r,J,N,cQ,fk,dy,gG,i7] [55740,3904869323100,2329613278680,557400000,7605535825080,23126750249070,61608148173780,46526930016210,-5301948476905,737088759300,1715740186200,751715846444,694257659944,62770871566520,2244890691320,37322298499420],p [b6,c,q,b5,g,b2,b4,I,r,J,N,cQ,dy,gG,gu,i0] [412,28862686780,17219244184,4120000,56216016504,121276807248,334097377316,176853269840,-65106952493,5448162340,12681825560,11466209616,391431317224,24059659828,171993144240,632396114368],p [b6,c,q,cg,d,b5,h,t,r,J,N,cQ,y,fk,dy,gE] [48,3362643120,2006125536,24008288827,9410543316,480000,13539596064,40066247592,-1852485340,634737360,1477494240,351324190,6990157248,em,32164365864,15033791328],p [b6,c,q,d,b5,g,b2,dx,I,r,J,N,cQ,fk,dy,i7] [1940,135906826100,81080907080,1294989328350,19400000,264706485480,3094139028150,949901362970,1619344173510,-108010185355,25653968300,59715392200,6025895164,15302904704,1330889992520,980814901820],p [b6,c,q,b5,g,b2,b4,I,r,J,N,cQ,dy,gu,jr,ir] [412,28862686780,17219244184,4120000,56216016504,121276807248,334097377316,176853269840,92992076099,5448162340,12681825560,11466209616,0xee60ded0a8,171993144240,24059659828,632396114368],p [b6,c,q,cg,d,b5,cP,h,I,t,r,J,N,y,gu,gF] [4,bw,bI,2178444046,2759358719,bJ,gM,1050172450,78127222,cb,ix,bK,bH,504385882,gM,cJ],p [b6,c,q,i,b3,f,g,cz,bY,b8,I,t,r,J,x,bR] [172,12049471180,7188616504,174983915860,34638560288,467673840,23468822424,3848594780,4256838658,3848594780,42743993726,186394387352,-27862388419,2274475540,1720000,5294354360],p [b6,c,q,e,i,b5,f,bv,h,b4,gs,cs,cT,d7,bj,dF] [4,bw,bI,40279292776,37990583184,bJ,cJ,1165026208,dT,44668291116,cU,14543723464,-2725557457,bK,bH,cU],p [b6,c,q,i,b3,b5,cz,b8,b4,I,t,cs,cT,d7,bj,cM] [4,bw,bI,3152084916,725746442,bJ,70056864,221664244,983138932,644195926,3668298910,2252398762,-912286601,bK,bH,30321476],p [b6,c,q,i,b5,g,b2,b4,I,t,gs,cs,cT,d7,bj,cQ] [12,bW,bB,8254779196,bx,cW,747097632,3812101680,fK,8479452824,cV,4314077608,-2410657739,bz,bA,cJ],p [b6,c,q,e,i,bn,b5,cz,bv,it,I,t,gs,er,bC,bj] [4,bw,bI,289423247,7294833590,2423409042,bJ,32155019,873846856,22741107,827822886,4946743354,32155019,760679221,bK,bH],p [A,bb,d,bn,hm,b,j,o,f,g,d3,W,x,l,gv,cr,jb] [1,41794282,1745352277,1251449488,57787711,64414713,64414713,10000,25094585,136446642,564149836,70055065,856314997,160318643,13223695,628564549,30781130],p [A,bb,d,b,j,o,f,g,h,U,W,x,l,gv,cr,iA,bE] [12,bB,fI,cb,cb,bx,bU,g1,g4,fT,bW,15251280340,ec,bz,e8,252563987,bA]]
@[reducible] def c17:List FQ.C:=[p [A,bb,d,b,j,o,f,g,h,U,W,x,l,r,cH,bE,cr] [12,bB,fI,cb,cb,bx,bU,g1,g4,fT,bW,15251280340,ec,cX,bz,bA,e8],p [A,bb,d,b,j,o,f,g,h,U,l,r,cH,ce,cr,cA,bE] [12,bB,fI,cb,cb,bx,bU,g1,g4,fT,ec,cX,bz,15251280340,e8,-840660780,bA],p [A,bb,d,b,j,o,f,g,h,U,l,r,cH,cr,cB,cC,bE] [12,bB,fI,cb,cb,bx,bU,g1,g4,fT,ec,cX,bz,e8,-14971060080,bw,bA],p [A,bb,d,b,j,o,f,g,h,U,l,r,cH,cr,gb,e1,bE] [12,bB,fI,cb,cb,bx,bU,g1,g4,fT,ec,cX,bz,e8,14410619560,bW,bA],p [A,d,b,o,f,h,U,W,x,l,j2,cD,fi,ho,jc,bm,bE] [2,3050274880,407590843,20000,cp,h4,dz,gS,336512952,1125977490,407590843,1138141154,397749361,110025805,26447390,g3,61562260],p [A,c,e,d,b,j,o,f,g,b2,cE,cR,eu,w,lb,fm,jd] [6,420330390,961911858,2505183987,1630363372,1630363372,60000,fx,hi,3150517350,3267708183,446978066,1747554205,2825214996,250765692,79342170,184686780],p [A,c,bb,d,b,j,o,f,g,w,ci,bR,dd,hJ,bo,bq,e5] [12,bW,bB,11545784340,cb,cb,bx,bU,cW,5650429992,cX,bz,bA,11954348492,6990216820,fZ,ec],p [A,c,bb,e,d,b,j,o,f,g,w,ci,bR,dd,bo,bq,dD] [12,bW,bB,11954348492,11545784340,cb,cb,bx,bU,cW,5650429992,cX,bz,bA,6990216820,fZ,e8]]
@[reducible] def c18:List FQ.C:=[p [z,c,e,d,i,bO,b,j,f,g,b8,x,ba,o,e2,e3,fe,bL] [1,bh,cv,cZ,d9,cY,ef,ee,b0,br,cL,ej,fB,bf,be,dL,dL,bg],p [z,c,e,d,i,bO,b,j,f,g,b8,x,ba,d4,d5,e3,hs,bR] [1,bh,cv,cZ,d9,cY,ef,ee,b0,br,cL,ej,fB,bf,be,dL,dL,bg],p [z,c,e,d,i,bO,b,j,f,g,b8,x,ba,d4,d6,e3,hu,bR] [1,bh,cv,cZ,d9,cY,ef,ee,b0,br,cL,ej,fB,bf,be,dL,dL,bg],p [z,c,e,d,i,bO,b,j,f,g,b8,x,ba,hu,d4,d6,e3,bR] [1,bh,cv,cZ,d9,cY,ef,ee,b0,br,cL,ej,fB,dL,bf,be,dL,bg],p [z,c,e,d,b,j,f,g,b2,b8,cE,l,ba,ff,w,d6,e3,iB] [1,bh,13112222,3527040,ef,ee,b0,br,10465894,eQ,4599920,739896,1174868,bf,259118,be,bf,bg],p [z,e,d,b,j,f,g,cE,W,l,ba,eu,e4,ce,jB,hx,dq,dr] [3,37466760,15235023,dW,dV,bu,bN,g7,bF,4089594,e9,7742597,bs,5574582,bt,bp,2450745,2147202],p [D,c,e,d,i,ck,b,j,f,g,bc,x,ba,e4,fe,e2,fj,i2] [60,fW,hj,27689379636,14853237232,19148821964,gU,gR,gT,g6,gQ,31888142508,12705840588,eW,4209607761,fz,eW,4209607761],p [D,c,e,d,i,ck,b,j,f,g,bc,x,ba,e4,fe,e2,dq,i2] [60,fW,hj,24718226388,8910930736,14692092092,gU,gR,gT,g6,gQ,37830449004,11220263964,eW,6809366853,fz,eW,6809366853],p [D,e,d,ck,l3,b,j,f,g,bc,W,ba,eu,e4,ce,hx,fj,dr] [15,20799682800,8357871690,577597730,658436287,2508756106,1944734431,378414660,2175884535,3136343830,1441308960,1773257560,3583495668,928485390,6542291025,462346830,928485390,1387040490],p [D,e,d,i,ck,b,j,f,g,bc,W,ba,e4,ff,ce,hx,dq,i2] [42,58239111840,18311722386,8255579344,11797910336,10711760304,9132499614,1059561048,6092476698,8781762724,h9,8358666732,1338554199,1261204893,28499051562,ft,1338554199,5144918265],p [b6,c,q,d,b3,b5,g,b2,dx,l5,I,t,r,J,N,dG,l6] [4,bw,bI,2824501644,4266107526,bJ,dT,5849853696,1927498196,4015133600,3089477422,249376544,dK,bK,bH,cp,4015133600],p [b6,c,q,d,b5,g,l7,bY,b2,I,t,r,J,N,dG,i7,l8] [4,bw,bI,485892314,bJ,dT,2133053763,1927498196,3922355500,3089477422,249376544,dK,bK,bH,cp,4015133600,2133053763],p [A,bb,e,d,i,bP,b,j,o,f,g,bi,W,x,fd,gv,ey,jb] [60,dk,eo,eg,dh,dj,cw,cw,dl,cV,dn,cK,fP,h8,1905574653,dm,eR,di],p [A,bb,e,d,i,bP,b,j,o,f,g,bi,W,x,fd,gv,ey,bE] [60,dk,eo,eg,dh,dj,cw,cw,dl,cV,dn,cK,fP,h8,3752442453,dm,eR,di],p [A,bb,e,d,i,bP,b,j,o,f,g,bi,W,x,r,cH,bE,ey] [60,dk,eo,eg,dh,dj,cw,cw,dl,cV,dn,cK,fP,h8,dA,dm,di,eR],p [A,bb,e,d,i,bP,b,j,o,f,g,bi,r,cH,ce,ey,cA,bE] [60,dk,eo,eg,dh,dj,cw,cw,dl,cV,dn,cK,dA,dm,h8,eR,iw,di],p [A,bb,e,d,i,bP,b,j,o,f,g,bi,r,cH,ey,cB,cC,bE] [60,dk,eo,eg,dh,dj,cw,cw,dl,cV,dn,cK,dA,dm,eR,-34733201296,fv,di],p [A,bb,e,d,i,bP,b,j,o,f,g,bi,r,cH,ey,gb,e1,bE] [60,dk,eo,eg,dh,dj,cw,cw,dl,cV,dn,cK,dA,dm,eR,31930998696,fP,di],p [A,bb,d,o,g,dv,b2,U,bi,W,l,cD,fi,dp,jc,er,bE] [4,bI,4991075476,bJ,dT,cJ,3628382776,5583847100,cJ,bw,993482492,1603256404,251829580,4465266824,bK,828399133,bH]]
@[reducible] def c19:List FQ.C:=[p [A,bb,d,bn,o,g,dv,U,bi,W,l,cD,fi,dp,hp,bL,bE] [4,bI,8619458252,3628382776,bJ,dT,cJ,1955464324,cJ,bw,993482492,1603256404,251829580,4465266824,669714793,bK,bH],p [A,bb,d,bn,o,g,dv,U,bi,W,l,cD,fi,dp,cl,cH,bE] [4,bI,8619458252,3628382776,bJ,dT,cJ,1955464324,cJ,bw,993482492,1603256404,251829580,4465266824,669714793,bK,bH],p [A,c,d,b,j,o,f,g,h,U,x,l,cR,bm,fe,i9,dr,fl] [3,eL,g5,d1,d1,30000,em,fA,fD,fs,fJ,fR,cX,eE,df,eZ,df,f9],p [A,c,d,b,j,o,f,g,h,U,x,l,cR,bm,i9,dr,fe,fl] [3,eL,g5,d1,d1,30000,em,fA,fD,fs,fJ,fR,cX,eE,eZ,df,df,f9],p [A,c,d,b,j,o,f,g,h,U,x,l,cR,hs,d5,ia,dr,dd] [3,eL,g5,d1,d1,30000,em,fA,fD,fs,fJ,fR,cX,df,eE,eZ,df,f9],p [A,c,d,b,j,o,f,g,h,U,x,l,cR,d5,ia,dr,hs,dd] [3,eL,g5,d1,d1,30000,em,fA,fD,fs,fJ,fR,cX,eE,eZ,df,df,f9],p [A,c,d,b,j,o,f,g,h,U,x,l,cR,d5,fm,dr,hu,dd] [3,eL,g5,d1,d1,30000,em,fA,fD,fs,fJ,fR,cX,eE,eZ,df,df,f9],p [A,c,i,bP,b,j,o,f,g,bi,x,l,hC,bd,cT,bm,li,bE] [12,bW,15149683648,5003597720,7750596096,7750596096,bx,bU,cW,eN,8869964136,ec,6209410992,-7260197064,2468423709,bB,bz,bA],p [A,c,bb,d,bP,b,o,f,g,x,gx,bd,dC,bj,fl,hE,hF,bq] [8,560440520,h7,863227184,156254444,6677707932,80000,200756680,1091573136,3223263492,3338853966,-3495108410,731510757,105789560,246249040,4621403110,5483238944,4513198688],p [A,c,bb,e,d,b,j,o,f,h,bi,l,bd,w,dC,bj,fl,hG] [36,2521982340,1504594152,17222447432,43957741400,10947206440,10947206440,360000,903405060,4912079112,3495078624,12815467004,-3495078624,9961132728,1252980203,476053020,1108120680,24266443288],p [A,c,e,d,i,b,j,o,f,g,bi,x,gx,bd,hH,bm,N,dI] [60,fP,28427696188,8828769764,dh,45142736104,7525580888,dl,cV,dn,cK,31930998696,dj,gH,dA,dk,dm,di],p [A,c,bb,e,d,i,b,j,o,f,bv,x,bd,ci,bR,dd,fg,ic] [20,fv,835885640,3206372860,9212449124,1723671668,hk,hk,200000,hd,cK,10643666232,iu,2044235851,264473900,615622600,2728932840,e8],p [A,c,bb,d,b,j,o,f,g,x,l,bd,ci,bR,dd,hZ,ji,bq] [20,fv,835885640,12418821984,hk,hk,200000,hd,2728932840,10643666232,3206372860,iu,2044235851,264473900,615622600,-4930044528,iu,cK],p [A,c,cg,i,bP,o,f,bi,x,bd,b9,b7,bm,bL,cu,dJ,ev] [12,bW,26174646564,67232119076,4589356216,bx,210170592,1953384584,6525407328,-6087918660,21327964572,-2316518619,bB,bz,bA,90964428,28553292420],p [A,c,i,o,f,l,bd,cN,w,b7,bm,bL,cu,dJ,cf,bq,hL] [8,560440520,21703881388,80000,140113728,35059297252,303214760,9855588060,43795735088,-11399626859,h7,105789560,246249040,60642952,13762357228,3906769168,39421124452],p [A,c,e,d,o,bd,w,b7,bm,bL,cu,dJ,bo,cf,bq,ew,hM] [1,70055065,598995554,1777330381,10000,125472925,721815016,180660587,41794282,13223695,30781130,25094585,1669426983,313203986,313203986,2195383861,315255888],p [A,c,e,d,o,dv,bd,w,b7,bm,bL,cu,bo,cf,bq,ew,hN] [1,70055065,699373894,999398246,10000,25094585,25094585,521058336,105376832,41794282,13223695,30781130,1669426983,513960666,564149836,1091222121,136446642],p [A,c,o,bv,l,cj,bd,w,b7,bm,bL,cu,dJ,bo,ic,e5,ll] [8,560440520,80000,2505631888,6082637923,6767093657,18566854288,13832287276,-2945483026,h7,105789560,246249040,200756680,7272777941,2738210083,2970788278,2522047104],p [A,c,o,dv,bv,cj,cN,w,b7,bm,bL,cu,dJ,bo,ic,e5,hK] [100,7005506500,1000000,1751421600,48834614600,28926498936,29603488360,49794874296,-22807165025,4179428200,1322369500,3078113000,758036900,166942698300,92321102908,109706946056,111357970108],p [A,c,o,f,bv,l,cj,bd,w,b7,bm,bL,cu,bo,cf,lm,ln] [12,bW,bx,bU,fZ,11954348492,cb,9782180232,12171883480,-1406874339,bB,bz,bA,8078775304,fZ,cW,23500132832],p [A,c,e,o,dv,bv,l,bd,cN,w,b7,bm,bL,cu,dJ,bo,dD] [20,fv,26670775204,200000,350284320,9766922920,3807373440,1108321220,5699033428,34430159472,-4561433005,835885640,264473900,615622600,151607380,29581166220,14765387708],p [A,c,cg,i,bP,o,h,x,cj,b9,b7,bm,bL,cu,y,ev,lr] [12,bW,20331532384,19095597132,11545784340,bx,eS,9743949128,3848594780,9782180232,-1406874339,bB,bz,bA,eI,26103950880,bU]]
@[reducible] def c20:List FQ.C:=[p [A,c,e,d,o,h,bd,w,b7,bm,bL,cu,y,ig,gy,cf,bo] [4,bw,1894090516,5001376384,bJ,cU,2885092622,7653661908,dK,bI,bK,bH,dz,2383200922,cp,3636016866,6677707932],p [A,c,d,o,g,l,bd,w,b7,bm,bL,cu,gy,cf,hZ,ji,bq] [4,bw,16428270588,bJ,dT,11426894204,5268293544,12420063752,dK,bI,bK,bH,cp,10785619632,-4749186272,4766401844,eN],p [A,c,d,o,h,bd,w,b7,bm,bL,cu,y,dt,bo,lz,lA,lB] [12,bW,9096265208,bx,eS,5019261000,15688951992,-2912549439,bB,bz,bA,eI,7831687660,17079191824,7272033732,10785619632,fx],p [A,c,d,o,h,cj,bd,w,b7,bm,bL,cu,y,dt,bo,cf,lC] [4,bw,995461116,bJ,cU,2257989548,6272076944,5395672360,dK,bI,bK,bH,dz,380243288,8061734620,249032544,cp],p [A,c,e,d,o,h,l,cj,bd,w,b7,bm,bL,cu,y,ii,ij] [12,bW,8981715884,1175750952,bx,eS,20033123796,11287167332,31608729264,23719219192,-4418224539,bB,bz,bA,eI,fK,bU],p [A,c,bb,d,o,dv,U,bi,l,cj,bd,b9,w,cl,gz,bE,dJ] [108,7565947020,4513782456,37711394604,1080000,1891535328,10558806024,14060859248,72332070428,49032722396,139022242528,20836594616,132767465400,24631738227,1428159060,3324362040,hi],p [A,c,bb,d,i,o,h,cj,bd,b9,w,cl,gz,bE,y,ig,gy] [4,bw,bI,2047444412,1958495588,bJ,cU,264960364,2203007728,2159050880,5229650664,970849813,bK,bH,dz,906234936,cp],p [A,c,bb,d,o,g,h,U,l,bd,b9,cN,w,cl,gz,bE,jl] [4,bw,bI,1043661012,bJ,180845538,364941030,1526717284,808686472,-501891700,1336521894,1087489350,5229650664,970849813,bK,bH,cp],p [A,c,bb,e,d,o,h,l,cj,bd,w,cl,gz,bE,y,ii,ij] [12,bW,bB,8981715884,1175750952,bx,eS,20033123796,11287167332,31608729264,23719219192,4418224539,bz,bA,eI,fK,bU],p [A,c,bb,d,o,dv,U,bi,l,cj,bd,b9,w,cH,cO,dJ,bE] [108,7565947020,4513782456,37711394604,1080000,1891535328,10558806024,14060859248,72332070428,49032722396,139022242528,20836594616,132767465400,1428159060,24631738227,hi,3324362040],p [A,c,bb,d,i,o,h,cj,bd,b9,w,cH,cO,y,ig,gy,bE] [4,bw,bI,2047444412,1958495588,bJ,cU,264960364,2203007728,2159050880,5229650664,bK,970849813,dz,906234936,cp,bH],p [A,c,bb,d,bP,o,h,cj,bd,w,cH,cO,y,dt,jl,bo,bE] [12,bW,bB,2197780292,373548816,bx,eS,6898484916,18816230832,15688951992,bz,2912549439,eI,933202744,fx,23977676740,bA],p [A,c,bb,e,d,o,h,l,cj,bd,w,cH,cO,y,ii,ij,bE] [12,bW,bB,8981715884,1175750952,bx,eS,20033123796,11287167332,31608729264,23719219192,bz,4418224539,eI,fK,bU,bA],p [A,bb,e,d,i,b,j,o,f,g,bi,gx,bd,du,cA,N,dI,hR] [60,dk,28427696188,8828769764,dh,45142736104,7525580888,dl,cV,dn,cK,dj,gH,-36134302596,iw,dm,di,dA],p [A,e,d,i,bP,b,j,o,f,g,bi,bd,du,cA,N,dI,hS,bm] [60,eo,eg,dh,dj,cw,cw,dl,cV,dn,cK,gH,-36134302596,iw,dm,di,dA,dk],p [A,bb,e,d,o,f,h,bi,l,cj,bd,b9,du,cA,N,dI,hT] [12,bB,2983862200,11489873256,bx,bU,cW,1165026208,1109115124,2169153608,5342434616,4439745616,6818024012,-840660780,bz,bA,1406874339],p [A,bb,e,d,i,b,j,o,f,g,bi,gx,bd,cB,cC,N,dI,hU] [60,dk,28427696188,8828769764,dh,45142736104,7525580888,dl,cV,dn,cK,dj,gH,-34733201296,fv,dm,di,dA],p [A,e,d,b,j,o,f,g,b2,bi,cj,b9,cB,cC,N,dI,hV,bm] [12,3376138464,7188840096,2931567672,2931567672,bx,bU,cW,6301034700,4356944244,1452314748,987477216,-719269520,bw,bz,bA,58909497,bB],p [A,bb,e,d,o,dv,h,bi,l,cj,bd,b9,cB,cC,N,dI,hW] [12,bB,2180835480,1251282576,bx,bU,cW,1165026208,3518195284,3474072028,9558324896,3837475576,10310351152,bw,bz,bA,2009144379],p [A,bb,e,d,i,bP,b,j,o,f,g,bi,W,bd,b9,e1,N,dI] [6,250765692,961911858,4399123418,4916178534,245469080,1406874339,1406874339,60000,fx,hi,cU,77677492,-1373768752,2044235851,342652898,79342170,184686780]]
@[reducible] def c21:List FQ.C:=[p [z,e,d,i,bO,b,j,f,g,b8,W,ba,o,ff,ce,hv,hw,e3,iE] [1,cv,cZ,d9,cY,ef,ee,b0,br,cL,bh,fB,222836,396989,fX,bg,be,594079,bp],p [z,e,d,bO,b,j,f,g,b2,b8,cE,W,ba,ff,ce,hv,hw,e3,iD] [3,fO,9938152,3298832,dW,dV,bu,bN,12124018,6504148,5563556,bF,4312964,bs,15377562,bt,bp,2450745,2147202],p [z,e,d,i,bO,b,j,f,g,b8,W,ba,ff,jA,ce,hv,hw,dr,iE] [7,96964826,30607096,14060778,19599758,17594990,15482642,fy,10144260,14400974,6617212,13772620,848730,3490045,47008090,689815,1670046,2228360,8500183],p [A,c,e,d,i,bP,b,j,o,f,g,bi,x,cR,bm,i9,dH,la,fl] [30,fC,fS,fu,g2,g8,dM,dM,300000,g0,fN,fU,gW,gO,gP,fM,dQ,dQ,fa],p [A,c,e,d,i,bP,b,j,o,f,g,bi,x,cR,d5,ia,dH,lc,dd] [30,fC,fS,fu,g2,g8,dM,dM,300000,g0,fN,fU,gW,gO,gP,fM,dQ,dQ,fa],p [A,c,e,d,i,bP,b,j,o,f,g,bi,x,cR,d5,fm,dH,iC,dd] [30,fC,fS,fu,g2,g8,dM,dM,300000,g0,fN,fU,gW,gO,gP,fM,dQ,dQ,fa],p [A,c,e,d,i,bP,b,j,o,f,g,bi,x,cR,iC,d5,fm,dH,dd] [30,fC,fS,fu,g2,g8,dM,dM,300000,g0,fN,fU,gW,gO,dQ,gP,fM,dQ,fa],p [A,c,e,d,b,j,o,f,g,b2,bi,cE,cR,eu,gw,w,fm,dH,jd] [2,gS,320637286,667884201,654905876,654905876,20000,cp,h4,1718880962,h7,922058933,371895526,192438103,g3,273029820,26447390,g3,61562260],p [A,e,d,b,j,o,f,g,cE,W,l,cR,eu,lg,ce,lh,jh,dr,iD] [3,339883080,1323128418,d1,d1,30000,em,409339926,846224754,eL,141072849,cX,803240678,eE,513889221,f9,eZ,310069626,119013255]]
@[reducible] def c22:List FQ.C:=[p [A,e,d,i,bP,b,j,o,f,g,bi,W,ba,bm,gw,ce,je,jf,dH,ld] [30,fS,fu,g2,g8,7034371695,7034371695,300000,g0,fN,fU,fC,dA,529382019,724446441,18067151298,fa,fM,2571314241,1190132550],p [A,e,d,i,bP,b,j,o,f,g,bi,cE,W,ba,gw,ce,je,jf,dH,jg] [18,2885735574,7234003362,2011906442,4866667384,4220623017,4220623017,180000,451702530,2456039556,2575003640,1214843064,1260991170,3151024107,752297076,10525006350,554060340,238026510,1860417756,714079530],p [A,e,d,b3,bP,b,j,o,f,g,bi,d3,W,ba,gw,ce,lf,jh,jg,dH] [15,2404779645,7697440605,2424709967,2187214343,3337123593,3337123593,150000,376418775,2046699630,2700707677,360124509,1050825975,2248050674,626914230,7457368125,461716950,198355425,fa,1221980505]]
end _F627_0
private theorem _k0:FQ.allOk 1 _F627_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F627_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F627_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 6 _F627_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 7 _F627_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 8 _F627_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 9 _F627_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 13 _F627_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 14 _F627_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 14 _F627_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 15 _F627_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _F627_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 15 _F627_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 15 _F627_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _F627_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F627_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F627_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F627_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 17 _F627_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 17 _F627_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 17 _F627_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 18 _F627_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 19 _F627_0.c22=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalG32At32x65_0:MixRules62 .psi 32 ⟨17547086,17848850,-16765892,4423612,9428956,-11835856,-3257110,0,945316,25687974,252019,1449180,-5217718,0,619825,0,238578⟩ 98545:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x2:=h.pay.pole.1;have x4:=h.pay.floor;have x5:=h.pay.pos;have x6:=h.q.he.1;have x7:=h.q.he.2;have x8:=h.q.hv.1;have x9:=h.q.hv.2;have u0:=h.q.hc;have u1:=h.q.hL;have u2:=h.q.hi;have u3:=h.q.hr;have u7:=h.limit;have k0:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q5,t6,w3⟩|⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5⟩
  ·rcases compatibleZero67x0 (mix) q2 (by decide) with ⟨q3,q4,y1,t1⟩|⟨q3,q4,y1,t1,w0⟩
   ·exact FQ.g14 _k8 0 u0 u2 k0 x5 x2 un ue ezr erz kz q2 q5 w3 t1
   ·exact FQ.g14 _k8 1 u0 u2 k0 x5 x2 un ue ezr erz kz q2 q5 w3 w0
  ·rcases compatibleZero67x1 (mix) q2 (by decide) with ⟨q3,q4⟩|⟨q3,q4,y1⟩
   ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
    ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩
     ·exact FQ.g15 _k10 0 u0 u1 x8 u3 k0 x5 av ezr erz hz.hw q2 q5 q4 q1 q6
     ·exact FQ.g15 _k10 1 u0 u1 x8 x9 k0 u7 x5 ut ez q2 q5 q4 q1 q0 q6
     ·exact FQ.g15 _k10 2 u0 u1 x6 x8 u3 k0 u7 ut erz q2 q5 q4 q1 q0 q8
     ·exact FQ.g15 _k10 3 u0 u1 u3 k0 u7 x2 re ut ezr erz q2 q5 q4 q1 q8
     ·exact FQ.g15 _k10 4 u0 u1 x6 x8 u3 k0 ut erz q2 q5 q4 q1 q0 y4 q8
     ·exact FQ.g15 _k10 5 u0 u1 x9 k0 u7 x2 un ez ezr erz q2 q5 q4 q1 q8
     ·exact FQ.g15 _k10 6 u0 u1 k0 u7 x2 re ut ez ezr erz q2 q5 q4 q1 q8
    ·exact FQ.g15 _k10 7 u0 u1 x8 u3 k0 x5 x4 av ezr erz hz.hw q2 q5 q4 q9
    ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩
     ·exact FQ.g15 _k10 8 u0 u1 x8 x9 u3 k0 ezr erz az hz.hw q2 q5 q4 q1 q6
     ·exact FQ.g15 _k10 9 u0 u1 u2 k0 u7 x2 un uv ez ezr q2 q5 q4 q1 q6
     ·exact FQ.g15 _k10 10 u0 u1 x6 u2 x8 u3 k0 u7 ut erz q2 q5 q4 q0 q8
     ·exact FQ.g15 _k10 11 u0 u1 u2 x8 u3 k0 u7 x2 un ezr erz q2 q5 q4 q8
     ·exact FQ.g15 _k10 12 u0 u1 x6 x8 u3 h.q.ha k0 ut erz q2 q5 q4 q0 y4 q8
     ·rcases step53 p (62) with y0|y0
      ·rcases h.vCases with y3|⟨y3,t5,t7,t8,w4,w7⟩
       ·rcases step53 r (0) with y5|y5
        ·exact FQ.g15 _k10 13 u0 u1 k0 u7 re ut q2 q5 q4 q1 q0 q8 y0 y3 y5
        ·rcases step53 a (3) with y6|y6
         ·exact FQ.g15 _k10 14 u0 u1 k0 ut ez q2 q5 q4 q1 q0 q8 y0 y3 y5 y6
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with t2|t2
          ·exact _P fun z=>FQ.f2 _k1 0 ay y6 t2
          ·exact FQ.g16 _k14 0 u0 u1 x8 k0 u7 h.oddLimit ut ez erz q2 q5 q4 q1 q0 q8 t2
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y3
        exact _P fun z=>FQ.f8 _k5 0 x6 x9 q2 q1 q8 y0 y3 t5 vr
      ·rcases step53 a (2) with y3|y3
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y5|y5
        ·exact FQ.g16 _k14 1 u0 u1 u2 u3 k0 x2 un ue ay ezr erz q2 q5 q4 q8 y5
        ·exact FQ.g16 _k14 2 u0 u1 x9 k0 x2 h.oddLimit un ez ezr erz q2 q5 q4 q8 y3 y5
       ·rcases step53 e (0) with y5|y5
        ·rcases h.vCases with y6|⟨y6,m0,m3,m4,m5,m6⟩
         ·exact FQ.g15 _k10 15 u0 u1 u2 k0 u7 ut erz q2 q5 q4 q0 q8 y3 y5 y6
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y6
          exact _P fun z=>FQ.f1 _k0 0 y3 m0
        ·rcases step53 p (88) with y6|y6
         ·rcases step53 w (0) with t2|t2
          ·exact _P fun z=>FQ.f8 _k5 1 x8 ez q2 q1 y3 y5 y6 t2
          ·exact FQ.g15 _k10 16 u0 u1 x8 k0 ut ez erz q2 q5 q4 q1 q0 q8 y5 t2
         ·exact FQ.g14 _k8 2 u0 u1 u2 k0 re ut ez erz q2 q5 q4 q0 y5 y6
     ·rcases step53 k (8) with y0|y0
      ·exact FQ.g15 _k10 17 u0 u1 k0 u7 x2 re ut ez ezr erz q2 q5 q4 q8 y0
      ·rcases step53 p (87) with y3|y3
       ·rcases h.vCases with y5|⟨y5,m1,m7,m8,m9,x0⟩
        ·rcases step53 a (2) with y6|y6
         ·exact FQ.g15 _k10 18 u0 u1 k0 re ut q2 q5 q4 q1 q0 q8 y0 y3 y5 y6
         ·exact FQ.g15 _k10 19 u0 u1 x7 u2 k0 ut q2 q5 q4 q1 q0 y0 y3 y5 y6
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
         exact _P fun z=>FQ.f8 _k5 2 x6 x9 q2 q1 q8 y3 y5 m1 vr
       ·rcases step53 a (2) with y5|y5
        ·exact FQ.g15 _k10 20 u0 u1 u2 k0 x2 un ue ezr q2 q5 q4 q1 q8 y0 y5
        ·rcases step53 p (88) with y6|y6
         ·rcases step53 r (1) with t2|t2
          ·exact FQ.g15 _k10 21 u0 u1 k0 x2 un ez ezr q2 q5 q4 q1 y0 y5 y6 t2
          ·exact FQ.g14 _k8 3 u0 u1 x7 u2 k0 ut ez erz q2 q5 q4 q0 y3 t2
         ·exact FQ.g15 _k10 22 u0 u1 x7 u2 k0 u7 ut ezr erz q2 q5 q4 q0 y5 y6
   ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
    ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩
     ·exact FQ.g15 _k10 23 u0 u1 x8 u3 k0 x5 av ezr erz hz.hw q2 q5 y1 q1 q6
     ·exact FQ.g15 _k10 24 u0 u1 x8 x9 k0 u7 x5 ut ez q2 q5 y1 q1 q0 q6
     ·exact FQ.g15 _k10 25 u0 u1 x6 x8 u3 k0 u7 ut erz q2 q5 y1 q1 q0 q8
     ·exact FQ.g15 _k10 26 u0 u1 u3 k0 u7 x2 re ut ezr erz q2 q5 y1 q1 q8
     ·exact FQ.g15 _k10 27 u0 u1 x6 x8 u3 k0 ut erz q2 q5 y1 q1 q0 y4 q8
     ·exact FQ.g15 _k10 28 u0 u1 x9 k0 u7 x2 un ez ezr erz q2 q5 y1 q1 q8
     ·exact FQ.g15 _k10 29 u0 u1 k0 u7 x2 re ut ez ezr erz q2 q5 y1 q1 q8
    ·exact FQ.g15 _k10 30 u0 u1 x8 u3 k0 x5 x4 av ezr erz hz.hw q2 q5 y1 q9
    ·exact FQ.g15 _k10 31 u0 u1 x8 x9 u3 k0 x2 ezr erz az hz.hw q2 q5 y1 q1
  ·obtain ⟨q3,q4⟩:=compatibleZero67x2 (mix) q2 (by decide)
   rcases h.noGPay with q1|⟨q1,q9⟩|q1
   ·exact FQ.g15 _k11 0 u0 u1 x6 x8 k0 x5 um ut ez az hz.hw q2 q5 q4 q1
   ·exact FQ.g15 _k11 1 u0 u1 x8 u3 k0 x4 av ez ezr erz hz.hw q2 q5 q4 q9
   ·exact FQ.g15 _k11 2 u0 u1 x8 k0 x2 ut av ez ezr erz hz.hw q2 q5 q4 q1
  ·obtain ⟨q3,q4⟩:=compatibleZero67x3 (mix) q2 (by decide)
   exact FQ.g15 _k11 3 u0 u1 x6 x8 k0 x4 um rb ez ezr erz az q2 q5 q4
  ·rcases compatibleZero67x4 (mix) q2 (by decide) with ⟨q3,q4,y1⟩|⟨q3,q4,y1⟩|⟨q3,q4⟩
   ·exact FQ.g14 _k8 4 u0 u1 x7 u2 k0 x5 ut uk ez kz kwz q2 q5 y1
   ·exact FQ.g14 _k8 5 u0 u1 x7 u2 k0 x5 ut uk ez kz kwz q2 q5 y1
   ·exact FQ.g14 _k8 6 u0 u1 x7 u2 k0 x5 ut uk ez kz kwz q5 q3 q4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x2:=h.pay.pole.1;have x4:=h.pay.floor;have x5:=h.pay.pos;have x6:=h.q.he.1;have x8:=h.q.hv.1;have u1:=h.q.hL;have u2:=h.q.hi;have u4:=h.q.ha;have k0:=h.b0;have k1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5,t6⟩|⟨q2,q5,t6⟩|⟨q2,q5⟩
  ·rcases hf with q3|q3
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 (by decide) with ⟨q1,q9⟩|⟨q1,q9,y9⟩
    ·exact FQ.g16 _k14 3 u1 u2 h.q.hK k0 x5 x2 x4 uv av uk cm hg ie q5 q3 q9
    ·exact FQ.g15 _k11 4 u1 x6 u2 k0 k1 x5 um ut cm hg ie q5 q3 q1 y9
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 (by decide) with ⟨q1,q9⟩|⟨q1,q9,y9⟩
    ·exact FQ.g16 _k14 4 u1 u2 x8 u4 k0 k1 x5 x2 av cm hg ie q2 q5 q3 q9
    ·exact FQ.g16 _k14 5 u1 x6 u2 x8 u4 k0 k1 x5 x2 av cm hg q2 q5 q3 y9
  ·rcases h.far1 hg more q2 with q3|q3
   ·obtain ⟨q1,q9,y9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
    rcases hf with q0|q0
    ·exact FQ.g15 _k11 5 u1 x6 u2 k0 k1 x5 ut uv cm hg ie q2 q5 y9 q0
    ·exact FQ.g16 _k14 6 u1 x6 u2 x8 u4 k0 k1 x5 x2 av cm hg q2 q5 y9 q0
   ·rcases hf with q1|q1
    ·rcases h.bucket hg with q0|⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 q3 q0
     ·obtain ⟨y0,t4,t0⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      exact FQ.g15 _k11 6 u1 x6 u2 k0 k1 x5 um ut ie q2 q5 q3 q1 q6 t0
     ·obtain ⟨y0,t4,t0⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      exact FQ.g15 _k11 7 u1 x6 u2 k0 k1 x5 um ut ie q2 q5 q1 q0 q6 t0
     ·obtain ⟨y0,t4,t0⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      exact FQ.g15 _k11 8 u1 x6 u2 k0 k1 x5 ut uv ie q2 q5 q1 q0 q6 t0
    ·rcases h.bucket hg with q0|⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 q3 q0
     ·obtain ⟨y0,t4,t0⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      exact FQ.g16 _k14 7 u1 x6 u2 x8 u4 k0 k1 x5 x2 av q2 q5 q3 q1 q6 t0
     ·obtain ⟨y0,t4,t0⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      exact FQ.g16 _k14 8 u1 x6 u2 x8 u4 k0 k1 x5 x2 av q2 q5 q1 q0 q6 t0
     ·obtain ⟨y0,t4,t0⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      exact FQ.g16 _k14 9 u1 x6 u2 x8 u4 k0 k1 x5 x2 av q2 q5 q1 q0 q6 t0
  ·rcases compatibleFar67x2 (costs53 mix hp) q2 (by decide) with ⟨q3,q4,y1⟩|⟨q3,q4⟩
   ·exact FQ.g15 _k11 9 x6 u2 k0 k1 x5 um ut cm hg ie gr q2 t6 q4 y1
   ·exact FQ.g16 _k14 10 u1 u2 k0 x4 um ut uv av cm hg ie gr hw t6 q3 q4
  ·obtain ⟨q3,q4⟩:=compatibleFar67x3 (costs53 mix hp) q2 (by decide)
   exact FQ.g16 _k14 11 u1 x6 u2 k0 x4 ut uv av cm hg ie gr hw q2 t6 q4
  ·obtain ⟨q3,q4⟩:=compatibleFar67x4 (costs53 mix hp) q2 (by decide)
   exact FQ.g16 _k14 12 u1 x6 u2 k0 x4 ut uv av cm hg ie gr hw q2 q5 q4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x2:=h.pay.pole.1;have x5:=h.pay.pos;have x6:=h.q.he.1;have x8:=h.q.hv.1;have u0:=h.q.hc;have u2:=h.q.hi;have u4:=h.q.ha;have k0:=h.b0;have k1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn2 q7
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q3|q3
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q6⟩:=eqn2
      exact FQ.g17 _k18 0 u0 x6 u2 x8 u4 k0 k1 x5 x2 av hg hs hL wax1 q3 q0 q6
     ·obtain ⟨q0,q6⟩:=eqn2
      exact FQ.g16 _k14 13 u0 x6 u2 k0 k1 x5 ut uv hg ie hs hL wax0 wax1 q1 q6
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q6⟩:=eqn2
      exact FQ.g16 _k14 14 u0 x6 u2 k0 k1 x5 ut uv hg ie hs hL wax1 q3 q0 q6
     ·obtain ⟨q0,q6⟩:=eqn2
      exact FQ.g16 _k14 14 u0 x6 u2 k0 k1 x5 ut uv hg ie hs hL wax1 q3 q0 q6
   ·rcases nu2 with q3|q3
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q6,y4,q8⟩:=eqn2
      exact FQ.g17 _k18 1 u0 x6 u2 x8 u4 k0 k1 x5 x2 av hg hs wax1 wax3 q3 q0 q8
     ·obtain ⟨q0,q6,y4,q8⟩:=eqn2
      exact FQ.g16 _k14 15 u0 x6 u2 k0 k1 x5 ut uv hg ie hs wax0 wax1 wax3 q1 q8
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q6,y4,q8⟩:=eqn2
      exact FQ.g16 _k14 16 u0 x6 u2 k0 k1 x5 ut uv hg ie hs wax1 wax3 q3 q0 q8
     ·obtain ⟨q0,q6,y4,q8⟩:=eqn2
      exact FQ.g16 _k14 16 u0 x6 u2 k0 k1 x5 ut uv hg ie hs wax1 wax3 q3 q0 q8
   ·rcases nu2 with q3|q3
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q6,y4,q8⟩:=eqn2
      exact FQ.g17 _k18 2 u0 x6 u2 x8 u4 k0 k1 x5 x2 av hg hs wax1 wax3 q3 q0 q8
     ·obtain ⟨q0,q6,y4,q8⟩:=eqn2
      exact FQ.g17 _k18 2 u0 x6 u2 x8 u4 k0 k1 x5 x2 av hg hs wax1 wax3 q3 q0 q8
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q6,y4,q8⟩:=eqn2
      exact FQ.g17 _k18 3 u0 x6 u2 x8 u4 k0 k1 x5 x2 av hg hs wax0 wax1 wax3 q1 q8
     ·obtain ⟨q0,q6,y4,q8⟩:=eqn2
      exact FQ.g16 _k14 17 u0 x6 u2 k0 k1 x5 ut uv hg ie hs wax1 wax3 q3 q0 q8
   ·rcases nu2 with q3|q3
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q6,y4⟩:=eqn2
      exact FQ.g17 _k18 4 u0 x6 u2 k0 k1 x5 x2 un av ur ie hs lmu2 q7 wax2 q3 y4
     ·obtain ⟨q0,q6,y4⟩:=eqn2
      exact FQ.g17 _k18 4 u0 x6 u2 k0 k1 x5 x2 un av ur ie hs lmu2 q7 wax2 q3 y4
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q6,y4⟩:=eqn2
      exact FQ.g17 _k18 4 u0 x6 u2 k0 k1 x5 x2 un av ur ie hs lmu q7 wax2 q1 y4
     ·obtain ⟨q0,q6,y4⟩:=eqn2
      exact FQ.g15 _k11 10 u0 x6 u2 k0 k1 x5 x2 un ur ie hs q7 wax0 wax2 y4
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·rcases nu with q1|q1
    ·exact FQ.g18 _k21 0 x6 u2 x8 u4 k0 k1 x5 x2 av cm hs hL lmu2 q7 y2 y q3 q1
    ·exact FQ.g18 _k21 1 x6 u2 u4 k0 k1 x5 x2 un av ur cm hs lmu2 q7 y2 y q3 q1
   ·rcases nu with q1|q1
    ·exact FQ.g18 _k21 2 x6 u2 x8 u4 k0 k1 x5 x2 av cm hs lmu2 lmu q7 y2 y q3 q1
    ·exact FQ.g17 _k18 5 x6 u2 k0 k1 x5 x2 ur cm ie hs rv lmu2 q7 y2 y q3 q1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x2:=h.pay.pole.1;have x4:=h.pay.floor;have x5:=h.pay.pos;have x6:=h.q.he.1;have x8:=h.q.hv.1;have x9:=h.q.hv.2;have u0:=h.q.hc;have u1:=h.q.hL;have u2:=h.q.hi;have u4:=h.q.ha;have k0:=h.b0;have k1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,t3⟩|⟨q7,t3⟩|⟨q7,t3⟩
  ·have extra:=mainY q7
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k5 3 x8 x9 u4 k0 k1 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k5 4 x8 x9 u4 k0 k1 hg hw high.eq wax0
   ·obtain ⟨q3,q4,y1⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact FQ.g16 _k14 18 u0 x8 u4 k0 k1 x5 x2 av hg ie hw high.eq wax0 wax1 wax2 y1
   ·obtain ⟨q3,q4⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (14) with q1|q1
    ·rcases step53 r (28) with q0|q0
     ·exact _P fun z=>FQ.f8 _k5 5 x8 x9 u4 k0 k1 hg high.eq wax0 q0
     ·exact FQ.g16 _k14 19 u0 u1 u2 x8 k0 x5 ut av hg la high.eq wax0 wax1 q4 q1 q0
    ·rcases h.uCases with q0|⟨q0,q6,y4,q8,w1⟩
     ·exact FQ.g15 _k11 11 u0 u1 x6 u2 k0 k1 x5 x2 ie q7 wax0 wax1 q4 q1 q0
     ·exact FQ.g16 _k14 20 u0 u1 x6 u2 x8 k0 k1 x5 um hg high.eq wax0 wax1 q4 q6 y4
   ·obtain ⟨q3,q4,y1,t1⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g16 _k14 21 u0 x6 u2 x8 u4 k0 k1 x5 x2 av hg high.eq wax0 wax1 wax3 t1
   ·obtain ⟨q3,q4,y1⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·exact _P fun z=>FQ.f9 _k6 0 h.q.he.2 x8 x9 u4 k0 k1 hg high.eq wax0 q0
     ·exact _P fun z=>FQ.f9 _k6 1 x8 u4 k0 k1 hg ie high.eq wax0 q1 q0
    ·rcases h.uCases with q0|⟨q0,q6,y4,q8,w1⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with y0|y0
      ·rcases h.vCases with y3|⟨y3,t5,t7,t8,w4,w7⟩
       ·exact FQ.g15 _k11 12 u0 u1 u2 k0 k1 x5 x2 q7 wax0 wax2 y1 q1 q0 y0 y3
       ·exact _P fun z=>FQ.f6 _k3 0 h.q.he.2 hg high.eq wax0 y0 t5 t8
      ·rcases step53 w (42) with y3|y3
       ·exact FQ.g15 _k11 13 u0 u1 x6 u2 k0 x5 x2 ie q7 wax0 wax2 y1 q0 y0 y3
       ·rcases step53 k (21) with y5|y5
        ·exact FQ.g15 _k11 14 u0 u1 x8 k0 k1 x5 x2 ie q7 wax0 wax2 y1 q0 y0 y5
        ·exact FQ.g15 _k11 15 u0 u1 u2 k0 k1 x5 x2 ie q7 wax0 wax2 y1 q0 y3 y5
     ·rcases step53 k (21) with y0|y0
      ·rcases step53 e (0) with y3|y3
       ·exact _P fun z=>FQ.f9 _k6 2 x8 k0 k1 hg ie high.eq wax0 y4 y0 y3
       ·exact FQ.g16 _k15 0 u0 u1 x8 k0 k1 x5 um hg high.eq wax0 wax2 y1 q6 y4 y0 y3
      ·rcases h.fix with y3|⟨y3,t5,t7⟩
       ·exact _P fun z=>FQ.f1 _k0 2 q6 y3
       ·exact FQ.g16 _k15 1 u0 u1 x6 u2 k0 x5 um high.eq q7 wax0 wax2 y1 y4 y0 t5 t7
   ·obtain ⟨q3,q4,y1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,y9,y8⟩|⟨q1,q9,y9,y8⟩|⟨q1,q9,y9,y8,t9⟩|⟨q1,q9,y9,y8,t9⟩
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·exact FQ.g16 _k15 2 u0 x8 k0 x5 un av hg lm high.eq high.w2 wax0 wax1 wax2 y1 q9 q0
     ·rcases h.uCases with y0|⟨y0,t4,t0,w8,w9⟩
      ·rcases step53 k (26) with y3|y3
       ·exact FQ.g16 _k15 3 u0 x8 k0 x5 ie high.eq high.w5 q7 wax0 wax1 wax2 y1 q9 q0 y0 y3
       ·rcases step53 T (11) with y5|y5
        ·exact FQ.g16 _k15 4 u0 x6 u2 k0 ie high.eq q7 wax0 wax1 wax2 y1 q9 q0 y0 y3 y5
        ·exact FQ.g16 _k15 5 u0 x6 u2 k0 x4 ie high.eq q7 wax0 wax1 wax2 y1 q0 y0 y3 y5
      ·rcases splitGap53 h.q.hp (by decide) (11) with y3|y3
       ·exact FQ.g16 _k15 6 u0 k0 x5 uv hg ie lm high.eq wax0 wax1 wax2 y1 q9 y0 t0 y3
       ·exact FQ.g16 _k15 7 u0 x6 k0 x4 uv ie high.eq high.w5 q7 wax0 wax1 wax2 y1 q9 y0 y3
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·exact FQ.g16 _k15 8 u0 x8 u4 k0 ut ie high.eq high.w2 q7 wax0 wax1 wax2 y1 q1 y8 q0
     ·rcases step53 p (79) with y0|y0
      ·rcases h.vCases with y3|⟨y3,t5,t7,t8,w4,w7⟩
       ·exact FQ.g16 _k15 9 u0 k0 ut ie high.eq q7 wax0 wax1 wax2 y1 q1 q9 y8 q0 y0 y3
       ·exact _P fun z=>FQ.f9 _k6 3 x9 ie high.eq q7 wax0 y8 q0 y0 y3 t5
      ·exact FQ.g16 _k15 10 u0 x6 u2 k0 ut ie high.eq q7 wax0 wax1 wax2 y1 q1 q9 q0 y0
    ·rcases h.vCases with q0|⟨q0,q6,y4,q8,w1,w6⟩
     ·exact FQ.g16 _k15 11 u0 u2 u4 k0 ut lm high.eq q7 wax0 wax1 wax2 y1 q1 q9 y8 q0
     ·exact _P fun z=>FQ.f6 _k3 1 h.q.he.2 u2 high.w2 y9 q0 q6
    ·exact FQ.g16 _k15 12 u0 x6 u2 k0 ut ie lm high.eq q7 wax0 wax1 wax2 y1 q1 q9 y8
    ·exact FQ.g16 _k15 12 u0 x6 u2 k0 ut ie lm high.eq q7 wax0 wax1 wax2 y1 q1 q9 y8
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q3,q4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,y9,y8⟩|⟨q1,q9,y9,y8⟩|⟨q1,q9,y9,y8,t9⟩|⟨q1,q9,y9,y8,t9⟩
     ·exact FQ.g16 _k15 13 u0 u1 x6 u2 k0 x4 av ie lm high.eq high.w2 q7 wax0 y7 q4 q9
     ·exact FQ.g16 _k15 14 u0 u1 x6 u2 x8 k0 ut high.eq high.w2 q7 wax0 y7 q4 q1 q9 y8
     ·exact FQ.g16 _k15 15 u0 u1 u2 k0 ut ie lm high.w2 high.w5 q7 wax0 y7 q4 q1 q9 y8
     ·exact FQ.g16 _k15 16 u0 u1 x6 u2 k0 ut ie lm high.eq q7 wax0 y7 q4 q1 q9 y8
     ·exact FQ.g16 _k15 16 u0 u1 x6 u2 k0 ut ie lm high.eq q7 wax0 y7 q4 q1 q9 y8
    ·rcases h.mains60 high with ⟨q3,q4⟩|⟨q3,q4,y1,t1⟩|⟨q3,q4,y1,t1⟩|⟨q3,q4,y1,t1,w0⟩|⟨q3,q4,y1,t1,w0⟩
     ·obtain ⟨q1,q9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g16 _k15 17 u0 u1 x6 u2 k0 x4 av ie lm high.eq high.w2 q7 wax1 ge8 q4 q9
     ·obtain ⟨q1,q9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g16 _k15 18 u0 u1 x6 u2 x8 k0 ut high.eq high.w2 q7 wax1 ge8 q3 q4 t1 q9
     ·obtain ⟨q1,q9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g16 _k15 19 u0 u1 u2 k0 ut ie lm high.w2 high.w5 q7 wax1 ge8 q3 q4 t1 q9
     ·obtain ⟨q1,q9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g16 _k15 20 u0 u1 x6 u2 k0 ut ie lm high.eq q7 wax1 ge8 q3 q4 t1 q9
     ·obtain ⟨q1,q9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g16 _k15 20 u0 u1 x6 u2 k0 ut ie lm high.eq q7 wax1 ge8 q3 q4 t1 q9
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q7 with q3|⟨q3,q4⟩|q3
   ·exact FQ.g16 _k15 21 u1 x6 u2 x8 k0 k1 x5 x2 av la high.eq q7 t3 y y2 q3
   ·exact FQ.g16 _k15 22 x6 u2 x8 k0 k1 x5 x2 un av high.eq q7 t3 y y2 q3 q4
   ·exact FQ.g16 _k15 23 u1 x6 u2 k0 x5 x2 ut av lm high.eq high.w2 q7 t3 y y2 q3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q7 with q3|⟨q3,q4,y1⟩|q3
   ·exact FQ.g16 _k15 24 u1 x6 u2 x8 k0 k1 x5 x2 av la high.eq q7 t3 y y2 q3
   ·exact FQ.g16 _k15 25 x6 u2 u4 k0 k1 x5 x2 av lm high.w2 q7 t3 y y2 q3 q4
   ·exact FQ.g16 _k15 26 u1 x6 k0 x2 x4 ut av ie lm high.eq high.w2 q7 t3 y y2 q3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k15 27 u1 x6 u2 x8 u4 k0 k1 x5 x2 av cm high.eq high.w2 t3 y y2
theorem cLocalG32At32x65_2:MixRules62 .psi 32 ⟨1777330381,1777330381,-1669426983,468958113,910373409,-1379324503,-346223573,0,70055065,1539643146,25094585,136446642,-470869166,10000,41794282,0,13223695⟩ 30781130:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x2:=h.pay.pole.1;have x4:=h.pay.floor;have x5:=h.pay.pos;have x6:=h.q.he.1;have x7:=h.q.he.2;have x8:=h.q.hv.1;have x9:=h.q.hv.2;have u0:=h.q.hc;have u1:=h.q.hL;have u2:=h.q.hi;have u3:=h.q.hr;have u7:=h.limit;have u8:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q5,t6,w3⟩|⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5⟩
  ·rcases compatibleZero67x0 (mix) q2 (by decide) with ⟨q3,q4,y1,t1⟩|⟨q3,q4,y1,t1,w0⟩
   ·exact FQ.g15 _k12 30 u0 u2 h.b0 h.so u8 x5 x2 un ue ezr erz q2 q5 w3 t1
   ·exact FQ.g15 _k12 31 u0 u2 h.b0 h.so x5 x2 un ue ezr erz q2 q5 w3 t1 w0
  ·rcases compatibleZero67x1 (mix) q2 (by decide) with ⟨q3,q4⟩|⟨q3,q4,y1⟩
   ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
    ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩
     ·exact FQ.g16 _k16 0 u0 u1 x6 x8 u3 u8 x5 ezr erz az q2 q5 q4 q1 q6
     ·exact FQ.g16 _k16 1 u0 u1 x8 x9 u8 u7 x5 ut ez q2 q5 q4 q1 q0 q6
     ·exact FQ.g16 _k16 2 u0 u1 x6 x8 u3 u8 u7 ut erz q2 q5 q4 q1 q0 q8
     ·exact FQ.g16 _k16 3 u0 u1 x8 u8 u7 x2 un ez ezr erz q2 q5 q4 q1 q8
     ·exact FQ.g16 _k16 4 u0 u1 x8 u3 u8 re ut erz q2 q5 q4 q1 q0 y4 q8
     ·exact FQ.g16 _k16 5 u0 u1 u8 u7 x2 re ut ez ezr erz q2 q5 q4 q1 q8
     ·exact FQ.g16 _k16 6 u0 u1 u8 u7 re ut ez ezr erz q2 q5 q4 q1 q0 q8
    ·exact FQ.g16 _k16 7 u0 u1 x8 u3 u8 x5 x4 av ezr erz hz.hw q2 q5 q4 q9
    ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩|⟨q0,q6,y4,q8⟩
     ·exact FQ.g16 _k16 8 u0 u1 x6 x8 x9 u3 u8 av ezr erz q2 q5 q4 q1 q6
     ·exact FQ.g16 _k16 9 u0 u1 u2 u8 u7 x2 un uv ez ezr q2 q5 q4 q1 q6
     ·exact FQ.g16 _k16 10 u0 u1 x6 u2 x8 u3 u8 u7 ut erz q2 q5 q4 q0 q8
     ·exact FQ.g16 _k16 11 u0 u1 x7 u2 x8 u8 u7 x2 un ezr erz q2 q5 q4 q8
     ·exact FQ.g16 _k16 12 u0 u1 x8 h.q.ha u8 re ut ue erz q2 q5 q4 q0 y4 q8
     ·rcases step53 p (62) with y0|y0
      ·rcases h.vCases with y3|⟨y3,t5,t7,t8,w4,w7⟩
       ·rcases step53 w (0) with y5|y5
        ·exact FQ.g16 _k16 13 u0 u1 u3 u8 re ut q2 q5 q4 q1 q0 q8 y0 y3 y5
        ·rcases step53 e (0) with y6|y6
         ·exact FQ.g16 _k16 14 u0 u1 x9 u8 u7 ut q2 q5 q4 q0 q8 y0 y3 y5 y6
         ·exact FQ.g16 _k16 15 u0 u1 x8 u8 ut ez erz q2 q5 q4 q1 q0 q8 y0 y6
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y3
        exact _P fun z=>FQ.f8 _k5 0 x6 x9 q2 q1 q8 y0 y3 t5 vr
      ·rcases step53 a (2) with y3|y3
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y5|y5
        ·exact FQ.g17 _k18 10 u0 u1 u2 u3 u8 x2 un ue ay ezr erz q2 q5 q4 q8 y5
        ·exact FQ.g17 _k18 11 u0 u1 u2 u8 x2 h.oddLimit re un ezr erz q2 q5 q4 q8 y3 y5
       ·rcases step53 e (0) with y5|y5
        ·exact FQ.g16 _k16 16 u0 u1 u8 u7 ut erz q2 q5 q4 q1 q0 q8 y0 y3 y5
        ·rcases step53 p (88) with y6|y6
         ·rcases step53 w (0) with t2|t2
          ·exact _P fun z=>FQ.f8 _k5 1 x8 ez q2 q1 y3 y5 y6 t2
          ·exact FQ.g16 _k16 17 u0 u1 x8 u8 ut ez erz q2 q5 q4 q1 q0 q8 y5 t2
         ·exact FQ.g15 _k13 0 u0 u1 u2 u8 re ut ez erz q2 q5 q4 q0 y5 y6
     ·rcases step53 k (8) with y0|y0
      ·exact FQ.g16 _k16 18 u0 u1 x8 u8 u7 re ut ez erz q2 q5 q4 q0 q8 y0
      ·rcases step53 p (87) with y3|y3
       ·rcases step53 a (2) with y5|y5
        ·exact FQ.g16 _k16 19 u0 u1 u8 x2 re un ezr q2 q5 q4 q1 q8 y0 y3 y5
        ·rcases step53 w (0) with y6|y6
         ·exact FQ.g16 _k16 20 u0 u1 u8 x2 un ez ezr q2 q5 q4 q1 y0 y3 y5 y6
         ·exact FQ.g16 _k16 21 u0 u1 x7 u2 u8 ut erz q2 q5 q4 q1 q0 q8 y0 y6
       ·rcases step53 a (2) with y5|y5
        ·exact FQ.g16 _k16 22 u0 u1 u2 u8 x2 un ue ezr q2 q5 q4 q1 q8 y0 y5
        ·rcases step53 p (88) with y6|y6
         ·rcases step53 r (1) with t2|t2
          ·exact FQ.g16 _k16 23 u0 u1 u8 x2 un ez ezr q2 q5 q4 q1 y0 y5 y6 t2
          ·exact FQ.g15 _k13 1 u0 u1 x7 u2 u8 ut ez erz q2 q5 q4 q0 y3 t2
         ·exact FQ.g16 _k16 24 u0 u1 x7 u2 u8 u7 ut ezr erz q2 q5 q4 q0 y5 y6
   ·exact FQ.g16 _k16 25 u0 u1 x8 u3 x5 x2 x4 re av ezr erz q2 q5 q4 y1
  ·obtain ⟨q3,q4⟩:=compatibleZero67x2 (mix) q2 (by decide)
   rcases h.noGPay with q1|⟨q1,q9⟩|q1
   ·exact FQ.g16 _k16 26 u0 u1 x6 x8 u8 x5 um ut ez az hz.hw q2 q5 q4 q1
   ·exact FQ.g16 _k16 27 u0 u1 x8 u3 u8 x4 av ez ezr erz hz.hw q2 q5 q4 q9
   ·exact FQ.g16 _k16 28 u0 u1 x8 u8 x2 un ez ezr erz az hz.hw q2 q5 q4 q1
  ·obtain ⟨q3,q4⟩:=compatibleZero67x3 (mix) q2 (by decide)
   exact FQ.g16 _k16 29 u0 u1 x6 x8 x9 u8 x4 um rb ezr erz az q2 q5 q4
  ·rcases compatibleZero67x4 (mix) q2 (by decide) with ⟨q3,q4,y1⟩|⟨q3,q4,y1⟩|⟨q3,q4⟩
   ·exact FQ.g15 _k13 2 u0 u1 x7 u2 h.b0 h.so u8 x5 ut uk ez kwz q2 q5 y1
   ·exact FQ.g15 _k13 3 u0 u1 x7 u2 h.b0 h.so x5 ut uk ez kwz q2 q5 q4 y1
   ·exact FQ.g15 _k13 4 u0 u1 x7 u2 h.b0 h.so u8 x5 x2 uk ez kwz q5 q3 q4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x2:=h.pay.pole.1;have x4:=h.pay.floor;have x5:=h.pay.pos;have x6:=h.q.he.1;have x8:=h.q.hv.1;have u1:=h.q.hL;have u2:=h.q.hi;have u4:=h.q.ha;have u8:=h.cz;have k0:=h.b0;have k1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5,t6⟩|⟨q2,q5,t6⟩|⟨q2,q5⟩
  ·rcases hf with q3|q3
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 (by decide) with ⟨q1,q9⟩|⟨q1,q9,y9⟩
    ·exact FQ.g16 _k16 30 u1 u2 h.q.hv.2 h.q.hK k0 k1 u8 x5 x2 uk cm hg ie q5 q3 q9
    ·exact FQ.g16 _k16 31 u1 u2 k0 k1 u8 x5 x2 ut uv cm hg ie q5 q3 q1 y9
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 (by decide) with ⟨q1,q9⟩|⟨q1,q9,y9⟩
    ·exact FQ.g17 _k18 12 u1 x6 u2 x8 u4 k0 k1 u8 x5 x2 av cm hg q2 q5 q3 q9
    ·exact FQ.g17 _k18 13 u1 x6 u2 x8 u4 k0 k1 u8 x5 x2 av cm hg q2 q5 q3 y9
  ·rcases h.far1 hg more q2 with q3|q3
   ·obtain ⟨q1,q9,y9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
    rcases hf with q0|q0
    ·exact FQ.g16 _k17 0 u1 u2 k0 k1 u8 x5 x2 ut uv cm hg ie q2 q5 y9 q0
    ·exact FQ.g17 _k18 14 u1 x6 u2 x8 u4 k0 k1 u8 x5 x2 av cm hg q2 q5 y9 q0
   ·rcases hf with q1|q1
    ·rcases h.bucket hg with q0|⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 q3 q0
     ·obtain ⟨y0,t4,t0⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      exact FQ.g16 _k17 1 u1 u2 k0 k1 u8 x5 x2 ut uv ie q2 q5 q3 q1 q6 t0
     ·obtain ⟨y0,t4,t0⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      exact FQ.g16 _k17 2 u1 u2 k0 k1 u8 x5 x2 ut uv ie q2 q5 q1 q0 q6 t0
     ·obtain ⟨y0,t4,t0⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      exact FQ.g16 _k17 3 u1 u2 k0 k1 u8 x5 x2 ut uv ie q2 q5 q1 q0 q6 t0
    ·rcases h.bucket hg with q0|⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 q3 q0
     ·obtain ⟨y0,t4,t0⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      exact FQ.g17 _k18 15 u1 x6 u2 x8 u4 k0 k1 u8 x5 x2 av q2 q5 q3 q1 q6 t0
     ·obtain ⟨y0,t4,t0⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      exact FQ.g17 _k18 16 u1 x6 u2 x8 u4 k0 k1 u8 x5 x2 av q2 q5 q1 q0 q6 t0
     ·obtain ⟨y0,t4,t0⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      exact FQ.g17 _k18 17 u1 x6 u2 x8 u4 k0 k1 u8 x5 x2 av q2 q5 q1 q0 q6 t0
  ·rcases compatibleFar67x2 (costs53 mix hp) q2 (by decide) with ⟨q3,q4,y1⟩|⟨q3,q4⟩
   ·exact FQ.g16 _k17 4 u2 k0 u8 x5 ut uv cm hg ie ef gr her q2 t6 q4 y1
   ·exact FQ.g17 _k18 18 u1 u2 u8 x2 x4 un uv av cm ie gr her hw t6 q3 q4
  ·obtain ⟨q3,q4⟩:=compatibleFar67x3 (costs53 mix hp) q2 (by decide)
   exact FQ.g17 _k19 0 u1 u2 h.q.hv.2 u8 x2 x4 uv av cm ie gr her hw q2 t6 q4
  ·obtain ⟨q3,q4⟩:=compatibleFar67x4 (costs53 mix hp) q2 (by decide)
   exact FQ.g17 _k19 1 u1 u2 h.q.hv.2 u8 x2 x4 uv av cm ie gr her hw q2 q5 q4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x2:=h.pay.pole.1;have x5:=h.pay.pos;have x6:=h.q.he.1;have x8:=h.q.hv.1;have u0:=h.q.hc;have u2:=h.q.hi;have u4:=h.q.ha;have u8:=h.cz;have k0:=h.b0;have k1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn2 q7
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q3|q3
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q6⟩:=eqn2
      exact FQ.g18 _k21 3 u0 x6 u2 x8 u4 k0 k1 u8 x5 x2 av hg hk hL wax1 q3 q0 q6
     ·obtain ⟨q0,q6⟩:=eqn2
      exact FQ.g17 _k19 2 u0 u2 k0 k1 u8 x5 x2 ut uv hg ie hk hL wax0 wax1 q1 q6
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q6⟩:=eqn2
      exact FQ.g17 _k19 3 u0 u2 k0 k1 u8 x5 x2 ut uv hg ie hk hL wax1 q3 q0 q6
     ·obtain ⟨q0,q6⟩:=eqn2
      exact FQ.g17 _k19 3 u0 u2 k0 k1 u8 x5 x2 ut uv hg ie hk hL wax1 q3 q0 q6
   ·rcases nu2 with q3|q3
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q6,y4,q8⟩:=eqn2
      exact FQ.g18 _k21 4 u0 x6 u2 x8 u4 k0 k1 u8 x5 x2 av hg hk wax1 wax3 q3 q0 q8
     ·obtain ⟨q0,q6,y4,q8⟩:=eqn2
      exact FQ.g17 _k19 4 u0 u2 k0 k1 u8 x5 x2 ut uv hg ie hk wax0 wax1 wax3 q1 q8
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q6,y4,q8⟩:=eqn2
      exact FQ.g17 _k19 5 u0 u2 k0 k1 u8 x5 x2 ut uv hg ie hk wax1 wax3 q3 q0 q8
     ·obtain ⟨q0,q6,y4,q8⟩:=eqn2
      exact FQ.g17 _k19 5 u0 u2 k0 k1 u8 x5 x2 ut uv hg ie hk wax1 wax3 q3 q0 q8
   ·rcases nu2 with q3|q3
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q6,y4,q8⟩:=eqn2
      exact FQ.g18 _k21 5 u0 x6 u2 x8 u4 k0 k1 u8 x5 x2 av hg hk wax1 wax3 q3 q0 q8
     ·obtain ⟨q0,q6,y4,q8⟩:=eqn2
      exact FQ.g18 _k21 5 u0 x6 u2 x8 u4 k0 k1 u8 x5 x2 av hg hk wax1 wax3 q3 q0 q8
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q6,y4,q8⟩:=eqn2
      exact FQ.g18 _k21 6 u0 x6 u2 x8 u4 k0 k1 u8 x5 x2 av hg hk wax0 wax1 wax3 q1 q8
     ·obtain ⟨q0,q6,y4,q8⟩:=eqn2
      exact FQ.g17 _k19 6 u0 u2 k0 k1 u8 x5 x2 ut uv hg ie hk wax1 wax3 q3 q0 q8
   ·rcases nu2 with q3|q3
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q6,y4⟩:=eqn2
      exact FQ.g18 _k21 7 u0 x6 u2 k0 k1 u8 x5 x2 un av ur hk rv lmu2 q7 wax2 q3 y4
     ·obtain ⟨q0,q6,y4⟩:=eqn2
      exact FQ.g18 _k21 7 u0 x6 u2 k0 k1 u8 x5 x2 un av ur hk rv lmu2 q7 wax2 q3 y4
    ·rcases nu with q1|q1
     ·obtain ⟨q0,q6,y4⟩:=eqn2
      exact FQ.g18 _k21 7 u0 x6 u2 k0 k1 u8 x5 x2 un av ur hk rv lmu q7 wax2 q1 y4
     ·obtain ⟨q0,q6,y4⟩:=eqn2
      exact FQ.g16 _k17 5 u0 x6 u2 k0 k1 u8 x5 x2 un ur hk rv q7 wax0 wax2 y4
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·rcases nu with q1|q1
    ·exact FQ.g19 _k22 0 x6 u2 x8 u4 k0 k1 u8 x5 x2 av cm hs hL lmu2 q7 y2 y q3 q1
    ·exact FQ.g19 _k22 1 x6 u2 x8 u4 k0 k1 u8 x5 x2 av ur cm hs lmu2 q7 y2 y q3 q1
   ·rcases nu with q1|q1
    ·exact FQ.g19 _k22 2 x6 u2 h.q.hr u4 k0 k1 u8 x5 x2 av uk cm hs lmu q7 y2 y q3 q1
    ·exact FQ.g18 _k21 8 x6 u2 k0 k1 u8 x5 x2 ur cm ie hk rv lmu2 q7 y2 y q3 q1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x2:=h.pay.pole.1;have x4:=h.pay.floor;have x5:=h.pay.pos;have x6:=h.q.he.1;have x7:=h.q.he.2;have x8:=h.q.hv.1;have x9:=h.q.hv.2;have u0:=h.q.hc;have u1:=h.q.hL;have u2:=h.q.hi;have u4:=h.q.ha;have u8:=h.cz;have k0:=h.b0;have k1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,t3⟩|⟨q7,t3⟩|⟨q7,t3⟩
  ·have extra:=mainY q7
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k5 3 x8 x9 u4 k0 k1 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k5 4 x8 x9 u4 k0 k1 hg hw high.eq wax0
   ·obtain ⟨q3,q4,y1⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact FQ.g17 _k19 7 u0 x8 u4 k0 k1 u8 x5 x2 av hg ie hw high.eq wax0 wax1 wax2 y1
   ·obtain ⟨q3,q4⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (14) with q1|q1
    ·rcases step53 r (28) with q0|q0
     ·exact _P fun z=>FQ.f8 _k5 5 x8 x9 u4 k0 k1 hg high.eq wax0 q0
     ·rcases h.uCases with y0|⟨y0,t4,t0,w8,w9⟩
      ·exact FQ.g17 _k19 8 u0 u1 u2 u4 k0 u8 x5 x2 hg la high.eq wax0 wax1 q4 q1 q0 y0
      ·exact _P fun z=>FQ.f9 _k6 4 x7 x8 x9 k0 k1 hg high.eq wax0 q1 t0
    ·exact FQ.g17 _k19 9 u0 u1 x6 u2 k0 k1 u8 x5 ut av ie high.eq q7 wax0 wax1 q4 q1
   ·obtain ⟨q3,q4,y1,t1⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g17 _k19 10 u0 x6 u2 x8 k0 k1 u8 x5 x2 av hg la high.eq wax0 wax1 wax3 t1
   ·obtain ⟨q3,q4,y1⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·exact _P fun z=>FQ.f9 _k6 0 x7 x8 x9 u4 k0 k1 hg high.eq wax0 q0
     ·exact _P fun z=>FQ.f9 _k6 1 x8 u4 k0 k1 hg ie high.eq wax0 q1 q0
    ·rcases h.vCases with q0|⟨q0,q6,y4,q8,w1,w6⟩
     ·rcases h.uCases with y0|⟨y0,t4,t0,w8,w9⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with y3|y3
       ·exact FQ.g16 _k17 6 u0 u1 u2 k0 k1 u8 x5 x2 q7 wax0 wax2 y1 q1 q0 y0 y3
       ·exact FQ.g16 _k17 7 u0 u1 x6 u2 k0 k1 u8 x5 x2 q7 wax0 wax2 y1 q0 y0 y3
      ·exact FQ.g17 _k19 11 u0 u1 x6 u2 x8 k0 k1 u8 x5 um hg high.eq wax0 wax2 y1 t4 t0
     ·exact FQ.g17 _k19 12 u0 u1 u2 k0 k1 u8 x5 x2 hg ie high.eq wax0 wax2 y1 q0 q6 w6
   ·obtain ⟨q3,q4,y1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,y9,y8⟩|⟨q1,q9,y9,y8⟩|⟨q1,q9,y9,y8,t9⟩|⟨q1,q9,y9,y8,t9⟩
    ·rcases h.vCases with q0|⟨q0,q6,y4,q8,w1,w6⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with y0|y0
      ·exact FQ.g17 _k19 13 u0 x7 x8 u4 u8 x5 av hg high.eq high.w2 wax0 wax1 wax2 y1 q9 y0
      ·rcases h.uCases with y3|⟨y3,t5,t7,t8,w4⟩
       ·rcases step53 k (26) with y5|y5
        ·exact FQ.g17 _k19 14 u0 x8 u8 x5 ie high.eq high.w5 q7 wax0 wax1 wax2 y1 q9 y0 y3 y5
        ·rcases step53 T (11) with y6|y6
         ·exact FQ.g17 _k19 15 u0 x6 u2 u8 high.eq q7 wax0 wax1 wax2 y1 q9 q0 y0 y3 y5 y6
         ·exact FQ.g17 _k19 16 u0 x6 u2 u8 x4 high.eq q7 wax0 wax1 wax2 y1 q0 y0 y3 y5 y6
       ·rcases splitGap53 h.q.hp (by decide) (11) with y5|y5
        ·rcases step53 T (10) with y6|y6
         ·exact FQ.g17 _k19 17 u0 u8 um ie lm high.eq q7 wax0 wax1 wax2 y1 q9 q0 t7 y5 y6
         ·rcases step53 i (0) with t2|t2
          ·exact FQ.g17 _k19 18 u0 u8 x4 um lm high.w5 q7 wax0 wax1 wax2 y1 q9 q0 t7 y5 t2
          ·exact FQ.g17 _k19 19 u0 u8 x5 um ie lm high.eq q7 wax0 wax1 wax2 y1 q0 y0 y6 t2
        ·exact FQ.g17 _k19 20 u0 x6 u8 x4 um ie high.eq high.w5 q7 wax0 wax1 wax2 y1 q9 q0 y5
     ·exact _P fun z=>FQ.f1 _k0 2 q1 w1
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·rcases step53 p (53) with y0|y0
      ·exact _P fun z=>FQ.f9 _k6 5 x7 x8 x9 high.eq q7 wax0 q9 y8 q0 y0
      ·exact FQ.g17 _k19 21 u0 x7 x8 u4 u8 ut hg lm high.w2 wax0 wax1 wax2 y1 q1 q0 y0
     ·rcases h.vCases with y0|⟨y0,t4,t0,w8,w9,m2⟩
      ·exact FQ.g17 _k20 0 u0 x6 u2 u8 ut high.eq q7 wax0 wax1 wax2 y1 q1 q9 y8 q0 y0
      ·exact FQ.g17 _k20 1 u0 u2 u8 x2 ie high.eq q7 wax0 wax1 wax2 y1 y8 q0 y0 t4 m2
    ·rcases h.vCases with q0|⟨q0,q6,y4,q8,w1,w6⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with y0|y0
      ·exact _P fun z=>FQ.f6 _k3 2 x7 u4 hg lm q9 q0 y0
      ·rcases h.highCash64 high with ⟨y3,t5⟩|y3|⟨y3,t5,t7,t8⟩|⟨y3,t5,t7,t8⟩
       ·exact _P fun z=>FQ.f1 _k0 3 q1 y3
       ·exact _P fun z=>FQ.f7 _k4 0 u2 high.eq q7 q9 y9 q0 y0 y3
       ·exact FQ.g17 _k20 2 u0 u2 u8 ut high.eq q7 wax0 wax1 wax2 y1 q1 q9 q0 t5 t7 t8
       ·exact FQ.g17 _k20 3 u0 u2 u8 ut lm high.eq q7 wax0 wax1 wax2 y1 q1 q9 q0 y0 t8
     ·exact _P fun z=>FQ.f6 _k3 1 x7 u2 high.w2 y9 q0 q6
    ·exact FQ.g17 _k20 4 u0 x6 u2 u8 ut ie lm high.eq q7 wax0 wax1 wax2 y1 q1 q9 y8
    ·exact FQ.g17 _k20 4 u0 x6 u2 u8 ut ie lm high.eq q7 wax0 wax1 wax2 y1 q1 q9 y8
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q3,q4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,y9,y8⟩|⟨q1,q9,y9,y8⟩|⟨q1,q9,y9,y8,t9⟩|⟨q1,q9,y9,y8,t9⟩
     ·exact FQ.g17 _k20 5 u0 u1 u2 u8 x4 uv av ie lm high.eq high.w2 q7 wax0 y7 q4 q9
     ·exact FQ.g17 _k20 6 u0 u1 u2 x8 u8 ut lm high.eq high.w2 q7 wax0 y7 q4 q1 q9 y8
     ·exact FQ.g17 _k20 7 u0 u1 u2 u8 x2 ut uv ie high.eq high.w2 high.w5 q7 wax0 y7 q4 y8
     ·exact FQ.g17 _k20 8 u0 u1 x6 u2 u8 ut ie lm high.eq q7 wax0 y7 q4 q1 q9 y8
     ·exact FQ.g17 _k20 8 u0 u1 x6 u2 u8 ut ie lm high.eq q7 wax0 y7 q4 q1 q9 y8
    ·rcases h.mains60 high with ⟨q3,q4⟩|⟨q3,q4,y1,t1⟩|⟨q3,q4,y1,t1⟩|⟨q3,q4,y1,t1,w0⟩|⟨q3,q4,y1,t1,w0⟩
     ·obtain ⟨q1,q9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k20 9 u0 u1 u2 u8 x4 uv av ie lm high.eq high.w2 q7 wax1 ge8 q4 q9
     ·obtain ⟨q1,q9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k20 10 u0 u1 u2 x8 u8 ut lm high.eq high.w2 q7 wax1 ge8 q3 q4 t1 q9
     ·rcases h.vCases with q1|⟨q1,q9,y9,y8,t9,x1⟩
      ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k20 11 u0 u1 u2 u4 u8 ut lm high.eq q7 wax1 ge8 q3 q4 t1 q1 q6
      ·exact _P fun z=>FQ.f6 _k3 1 x7 u2 high.w2 y1 q1 q9
     ·obtain ⟨q1,q9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k20 12 u0 u1 x6 u2 u8 ut ie lm high.eq q7 wax1 ge8 q3 q4 t1 q9
     ·obtain ⟨q1,q9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k20 12 u0 u1 x6 u2 u8 ut ie lm high.eq q7 wax1 ge8 q3 q4 t1 q9
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q7 with q3|⟨q3,q4⟩|q3
   ·exact FQ.g17 _k20 13 u1 x6 u2 x8 k0 k1 u8 x5 x2 av la high.eq q7 t3 y y2 q3
   ·exact FQ.g17 _k20 14 x6 u2 x8 u4 k0 k1 u8 x5 x2 av high.eq q7 t3 y y2 q3 q4
   ·exact FQ.g17 _k20 15 u1 x6 u2 u8 x5 ut av ie lm high.eq high.w2 q7 t3 y y2 q3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q7 with q3|⟨q3,q4,y1⟩|q3
   ·exact FQ.g17 _k20 16 u1 x6 u2 x8 k0 k1 u8 x5 x2 av la high.eq q7 t3 y y2 q3
   ·exact FQ.g17 _k20 17 x6 u2 k0 k1 u8 x5 x2 un av lm high.w2 q7 t3 y y2 q3 q4
   ·exact FQ.g17 _k20 18 u1 x6 u2 u8 x4 ut av ie lm high.eq high.w2 q7 t3 y y2 q3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k20 19 u1 x6 u2 x8 u4 k0 k1 u8 x5 x2 av cm high.eq high.w2 t3 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

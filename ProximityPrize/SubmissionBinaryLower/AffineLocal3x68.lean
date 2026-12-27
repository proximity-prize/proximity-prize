import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section
set_option maxHeartbeats 8000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower
namespace _F7_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def w6:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def w7:=m 4 (a (s v3 v4) v7)
def w8:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def w9:=s v10 (m 2 v5)
def wa:=a (a (a (a (a (a (a (m 1652568929 (s v0 v1)) (m 1202857080 v1)) (m (-1729251902) v2)) (m 359443572 v3)) (m 1010838356 (s v4 v5))) (m (-1370265928) v6)) (m (-250794897) (s v7 v5))) (m 23862469 v8)
def wb:=a (a (a (a (a (a (a (m 1657952138 (s v0 v1)) (m 1201061724 v1)) (m (-1727553429) v2)) (m 359060891 v3)) (m 1009823378 (s v4 v5))) (m (-1368868269) v6)) (m (-259358070) (s v7 v5))) (m 34320828 v8)
def wc:=a (a (a (a (a (a (a (m 1680286798 (s v0 v1)) (m 1193612884 v1)) (m (-1720506552) v2)) (m 365671594 v3)) (m 997413861 (s v4 v5))) (m 707370391 v6)) (m (-290035470) (s v7 v5))) (m 59742782 v8)
def wd:=m 4 (a (s v0 v1) v2)
def wf:=s (m 8 v3) (m 4 v7)
def wg:=m 2 (k 128)
def wh:=a (a w6 (k 21)) (m 15 v15)
def wi:=a (a w6 (k 31)) (m 15 v15)
def wj:=m 2 (k 64)
def wk:=s v3 v4
def wl:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def wm:=m 3 (k 128)
def wn:=s v4 v6
def wo:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def wp:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def wq:=s (a (m 3 v6) v2) (m 2 v0)
def wr:=s (s (s (a (m 5 (a (a wf v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def ws:=m (-2) (k 128)
def wt:=m 4 v11
def wu:=m 4 (a wk v6)
def wv:=m 4 (a wk v5)
def ww:=m (-2) (k 64)
def wx:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def wy:=m 3 (k 64)
def wz:=a (s (m 4 v2) (m 3 v0)) v1
def wA:=s (s wf (k 34)) (m 31 v0)
def wB:=s v2 v3
def wC:=m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))
def wD:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def wE:=a v4 v0
def wF:=m (-3) (k 128)
def wG:=m (-6) (k 128)
def wH:=m 2 v11
def wI:=a z0 z1
def wJ:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def wK:=m 6 (k 64)
def wL:=m (-3) (k 64)
def wM:=m (-6) (k 64)
def wN:=m 2 (a (k 21) z1)
def i8:=E (a wk v7) z0
def b0:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def o:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dA:=L (a v6 v5) wE
def dg:=L z0 (a (a v3 v7) v0)
def g:=L z0 v0
def q:=L z0 v10
def i:=L z0 v11
def d:=L z0 v12
def b1:=L z0 v13
def lr:=L z0 v14
def bf:=L z0 v5
def c:=L z0 v8
def j:=L z0 v9
def b:=L v1 v0
def b5:=T (a (a (a (a (a (a wa (m 27849232 v9)) (m 40594046 v10)) (m 100 v11)) (m 55782106 v12)) (m 5249180 v13)) (m 46951184 v14)) z0
def bj:=L (k 128) v11
def cT:=L (m 0 (k 128)) v14
def oa:=L (k 2) v0
def gA:=L v0 z0
def I:=E w7 (k 128)
def ba:=L (a (a v6 v0) v2) z1
def w:=L (a v0 v2) z1
def y:=L (k (-128)) v12
def e:=L z0 v2
def A:=L wF v14
def U:=L (m (-4) (k 128)) v13
def f:=L (m 2 v5) v10
def fI:=L (s (m 5 wA) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def l:=L v10 z0
def b7:=L v15 (a (a (m 2 v4) v0) z1)
def f7:=L v3 (s v15 (m 2 v7))
def rv:=L (a (s v2 (m 2 v1)) z1) v0
def rA:=L v0 (s v2 (m 2 v1))
def ds:=L (a v4 (m 2 v7)) (m 2 v15)
def r:=L z0 v4
def fa:=L (s w8 (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bK:=L v15 z1
def hv:=L z0 (a wh wJ)
def h:=L z0 v6
def e7:=L z0 (a wh wD)
def d4:=L v6 v4
def cK:=L z0 (a wh wx)
def eB:=L z0 (a (m 6 wh) wo)
def hy:=L z0 (a (m 12 wh) wp)
def fc:=L z0 (a wi wJ)
def cW:=L (s w8 (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dC:=L v6 z0
def fd:=L z0 (a wi wD)
def fe:=L z0 (a wi wx)
def fg:=L z0 (a (m 6 wi) wo)
def fh:=L z0 (a (m 12 wi) wp)
def hA:=L z0 (a wh wC)
def qm:=L v15 (m 2 v4)
def B:=L v6 z1
def fi:=L (s w8 (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def w3:=E wu (k 128)
def iD:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def fN:=L wz (s (m 2 v3) v6)
def bh:=L z0 v1
def iE:=L (s (m 2 v6) (m 2 v0)) v7
def iF:=L v6 wE
def ci:=L (s w8 (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def lO:=L z0 (a wi wC)
def fj:=L v7 wE
def cg:=L (s w8 (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def dh:=L (a (a wA v15) v6) v9
def eC:=L (a v2 (m 3 v5)) v15
def d5:=L (s (a (a (s (m 5 (a (a wf v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def qn:=L w9 (m 4 (k 66))
def eD:=L z0 v15
def qo:=L (m 4 (a (k 66) z1)) w9
def w4:=E wu wg
def cL:=E w7 wg
def bq:=L wG v14
def d6:=L (m (-8) (k 128)) v13
def di:=L (s (a (s (m 5 (a (a wf v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def gJ:=L (s (m 2 v7) (m 2 v0)) v15
def w5:=L wm wu
def d7:=L (m (-12) (k 128)) v13
def cM:=L wm w7
def b3:=L (a v2 v5) z1
def qp:=L ws v14
def eE:=L (m 2 v2) (a v3 v0)
def eF:=L (m 3 w7) v13
def iG:=L w7 (k (-128))
def cX:=L v5 (a v3 v0)
def qq:=L (a wG (m 1 w7)) v14
def qr:=L w7 ws
def fk:=L (a (m (-12) (k 128)) (m 3 w7)) v14
def iH:=L (a wG (m 1 w7)) v15
def x:=L wz (s (m 2 v3) v7)
def J:=L (k (-128)) v13
def cN:=L (s wH v0) v4
def bU:=L (s v11 (k 128)) v8
def N:=T (a (a (a (a (a (a (a (a wa (m 5000 v6)) (m 27849232 v9)) (m 40594046 v10)) (m (-552072147) v11)) (m 100 v12)) (m 55782106 v13)) (m 5249180 v14)) (m 46951184 v15)) z0
def lP:=L z0 w7
def bl:=L wG v15
def cO:=L (a wH v16) (a v7 v4)
def D:=L (a v2 (m 3 v5)) v16
def b2:=L z0 v16
def gs:=L w7 z0
def cf:=L (m (-12) (k 128)) v14
def qs:=E v0 (k 128)
def qt:=L wg v0
def bF:=E v8 v11
def d1:=L wg v11
def e3:=E v11 wm
def db:=L wH (m 3 v8)
def z:=L (a v0 v2) v6
def gu:=L (m 4 (k 128)) v11
def gv:=L (m 4 (k 128)) v8
def qu:=L wg wd
def qv:=L wd (k 128)
def fE:=L (a (k 128) v6) v4
def lX:=L wg w7
def i9:=L (s (m 3 w7) (m 15 (k 128))) v14
def dD:=L v11 v4
def qw:=E wd wg
def qx:=L wm wd
def bi:=L (a (a wA v16) v6) v9
def eu:=L v7 v4
def cB:=L (m (-4) (k 128)) v14
def lY:=L (m 5 (k 128)) w7
def dP:=L (m 7 (k 128)) w7
def d2:=L (m (-4) (k 128)) v15
def ia:=L (m (-5) (k 128)) v14
def bu:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def cl:=L (m 4 (s (s (a v16 wH) v7) v4)) v17
def lZ:=L v17 (k 128)
def dc:=L (s wt (m 2 wE)) v16
def o0:=L v16 (k 128)
def ls:=L (k 128) v0
def gw:=L (m 4 v0) v1
def qy:=L v1 (k 128)
def cS:=L (m 0 (k 128)) v15
def eX:=L wg v13
def ib:=L wg v14
def o1:=L v17 wg
def o2:=L v16 wg
def qz:=L v1 wg
def dz:=L (m 9 (k 128)) v14
def o3:=L v17 wm
def bb:=E v11 (k 128)
def ho:=L v16 (s wt (k 128))
def qA:=L v1 wm
def gx:=L (m 2 v2) v4
def ev:=L (m 6 (k 128)) v15
def e4:=L (s v17 (k 128)) v13
def gy:=E v3 (s v4 v7)
def fF:=L (m 4 (k 128)) v13
def b6:=L v2 z0
def o4:=L v7 z0
def qB:=L wI v7
def bc:=L v5 z0
def ic:=L wI v0
def o5:=L z1 v5
def eY:=L (k 3) v16
def bv:=L (s (a (a (s (m 5 (a (a wf v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def eZ:=E v2 z1
def qC:=L (s v0 v1) (m 2 z0)
def qD:=L v1 z1
def qE:=L (m 2 wI) wn
def ie:=L (a ws (m 2 v17)) v15
def ig:=L (a wF (m 3 v18)) v14
def lu:=L (m 4 (s (s (a v16 wH) v7) v4)) v18
def f0:=L (s wt (m 2 wE)) v18
def o6:=L (s v18 (k 128)) v13
def ih:=L (a ws (m 2 v18)) v15
def f1:=L (a wF (m 3 v17)) v14
def o7:=L v18 (s wt (k 128))
def ii:=L (a ws (m 2 v16)) v15
def gz:=L (s wt (m 2 wE)) v17
def o8:=L (s v16 (k 128)) v13
def qF:=L wt v18
def lv:=L wt v13
def o9:=L wt v16
def qG:=E wv (m 0 (k 128))
def f2:=E v5 (s (a (m 2 v6) v7) v4)
def ew:=L wz (s (m 2 v3) v5)
def ij:=L (a v4 z1) v5
def f3:=L z0 v7
def hp:=L (k 128) v6
def qH:=E wv (m 1 (k 128))
def t:=E v7 (s (a wH v16) v4)
def lw:=L (a v4 z1) v7
def e5:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def ob:=L (m (-9) (k 128)) v14
def ik:=E wv wm
def qI:=L v4 (k 115)
def qJ:=L v4 (k 114)
def oc:=L (a (k 114) z1) v4
def lx:=L v3 (k 69)
def dE:=E w7 wm
def ly:=L (a (k 69) z1) v3
def od:=L (a (k 115) z1) v4
def fG:=L (k 2) v10
def oe:=L v16 z1
def og:=L (k 2) v16
def oh:=E wu wm
def il:=E v6 (s (a (m 2 v7) v8) v4)
def qK:=L (a v4 z1) v6
def oi:=L (k 128) v7
def qL:=L (s (a (a (s (m 2 v4) v6) z1) v5) v8) (s (a (m 3 v5) v2) (m 2 v0))
def bT:=L v5 z1
def qM:=E wd wm
def oj:=E v2 (s (a (m 2 v3) v4) v1)
def qN:=E v4 z1
def qO:=L (k 128) v3
def qP:=L (k 4) (s (m 2 v0) v2)
def qQ:=L v1 (k 116)
def im:=E v16 z1
def qR:=L (a (k 116) z1) v4
def ol:=E w7 (m 4 (k 128))
def bJ:=L ws v15
def ey:=E w7 (m 5 (k 128))
def qS:=L wn (m 2 (k 44))
def qT:=L (m 2 (a (k 44) z1)) wn
def cI:=E w7 (m 6 (k 128))
def b8:=G (m 2 (s (m 3 v4) wH)) (a (m 3 (s v16 v0)) v6)
def cJ:=L wF v15
def om:=L w9 (m 4 (k 46))
def oo:=L (m 4 (a (k 46) z1)) w9
def bw:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def e6:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def ez:=L wq wl
def d3:=L (s wr (m 20 wl)) (m 2 v9)
def qU:=L v9 (k 373)
def op:=L (a (k 373) z1) v9
def gB:=L (k 2) wq
def dF:=L (s wr (m 20 wq)) (m 2 v9)
def oq:=E v1 z1
def qV:=E v5 z1
def qW:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def gC:=L v3 z1
def os:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def dd:=L wl z0
def de:=L (s (s (a (m 5 (a (a wf v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def eA:=L (m (-8) (k 128)) v14
def df:=L (m 5 v7) (a (a (s (a wt (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def f4:=L (m 8 (k 128)) w7
def cm:=E v11 wg
def ot:=L w7 (m 9 (k 128))
def ou:=E w7 (m 10 (k 128))
def ov:=E v4 wg
def hq:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def dG:=L (a v0 v1) z1
def qX:=L wB (m 2 (k 84))
def cU:=L (m 11 (k 128)) w7
def f5:=L (m 2 (a (k 84) z1)) wn
def io:=L w9 (m 4 (k 24))
def dH:=L v1 z0
def qY:=L v9 (k 30)
def fH:=L wI v1
def qZ:=L (a (k 30) z1) v9
def r0:=L (m 4 (a (k 24) z1)) (s v1 (m 2 v0))
def r1:=L v1 (k 99)
def hr:=E v5 (s (a (m 2 v6) v7) v3)
def ow:=E v6 wg
def hs:=G (m 2 (s (m 3 v3) (m 2 v6))) (a (m 3 (s v7 v0)) v4)
def ip:=L (a v0 v1) v4
def ox:=L (m 11 (k 128)) (m 4 (a wB v5))
def r2:=L v2 (k 180)
def oy:=L (a (k 180) z1) v3
def oz:=L (a (k 99) z1) v10
def oA:=L v9 (k 27)
def lz:=L (a (k 27) z1) v9
def oB:=L (k 3) v5
def r3:=L wB (m 2 (k 85))
def oC:=L (m 2 (a (k 85) z1)) wn
def lA:=L v16 z0
def r4:=L v9 (k 158)
def f6:=L wI v16
def oD:=L (a (k 158) z1) v9
def oE:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def r5:=L v2 (k 181)
def r6:=L (a (k 181) z1) v3
def r7:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def r8:=L v2 z1
def r9:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def oF:=L w7 (m 15 (k 128))
def ra:=E w7 (m 16 (k 128))
def oG:=L (m 17 (k 128)) w7
def b9:=T (a (a (a (a (a (a wb (m 27823820 v9)) (m 40557009 v10)) (m 100 v11)) (m 55864744 v12)) (m 6607379 v13)) (m 45017381 v14)) z0
def W:=T (a (a (a (a (a (a (a (a wb (m 1675659434 v6)) (m 27823820 v9)) (m 40557009 v10)) (m (-553023672) v11)) (m 100 v12)) (m 55864744 v13)) (m 6607379 v14)) (m 45017381 v15)) z0
def oH:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def gD:=L (m 2 v5) wE
def rb:=L (a v5 v1) (a (a (s (s (a (s (m 2 v3) v6) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def rc:=L (s v4 v5) (m 2 (k 57))
def rd:=L (k 2) v1
def re:=L (s v1 (m 2 v0)) (m 4 z0)
def lB:=L (m 2 (a (k 57) z1)) wn
def oI:=L (m 4 wI) w9
def rf:=L v7 (k 141)
def rg:=L (a (k 141) z1) v7
def rh:=L v4 (k 89)
def oJ:=L (a (k 89) z1) v4
def ri:=L v3 (k 83)
def rj:=L (a (k 83) z1) v3
def oK:=L wn (m 2 (k 42))
def iq:=L (m 2 (a (k 42) z1)) wn
def rk:=L w9 (m 4 (k 42))
def rl:=L v3 (k 106)
def rm:=L (a (k 106) z1) v3
def rn:=L wn (m 2 (k 43))
def ro:=L (m 2 (a (k 43) z1)) wn
def rp:=E (m 4 (a wB v5)) (m 6 (k 128))
def lC:=E v5 (s (a (m 2 v7) v8) v3)
def rq:=E v7 (k 128)
def oL:=L z0 (s (a (s (m 2 v3) v5) v4) v8)
def oM:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v3) v5) z1) v4) v8))) (m 2 v6)
def rr:=L wk (m 2 (k 42))
def ir:=L v4 z1
def rs:=L v6 (k 373)
def rt:=L wn (m 2 (k 85))
def be:=T (a (a (a (a (a (a wc (m 27718387 v9)) (m 38729519 v10)) (m 100 v11)) (m 50382760 v12)) (m 12309596 v13)) (m 35580081 v14)) z0
def cn:=L (k 64) v11
def gE:=L (m 0 (k 64)) v14
def bp:=E w7 (k 64)
def ru:=L (a (a wf v15) v6) (s (a (k 34) (m 31 v0)) z1)
def bg:=L (k (-64)) v12
def bk:=L wL v14
def bE:=L (m (-4) (k 64)) v13
def ht:=L v7 (k (-1))
def oN:=E v15 z1
def oO:=L (k 2) v4
def rw:=L w9 (m 4 (k 34))
def rx:=L v3 (k 15)
def ry:=L (a (k 15) z1) v3
def rz:=L (m 4 (a (k 34) z1)) w9
def f8:=E w7 wj
def dr:=L wM v14
def fJ:=L (m (-8) (k 64)) v13
def rB:=L wy wu
def oP:=L (m (-12) (k 64)) v13
def lD:=L wy w7
def rC:=L ww v14
def oQ:=L w7 (k (-64))
def rD:=L (a wM (m 1 w7)) v14
def rE:=L w7 ww
def it:=L (a (m (-12) (k 64)) (m 3 w7)) v14
def oR:=L (a wM (m 1 w7)) v15
def br:=L (k (-64)) v13
def cV:=L (s v11 (k 64)) v8
def M:=T (a (a (a (a (a (a (a (a wc (m 5000 v6)) (m 27718387 v9)) (m 38729519 v10)) (m (-525791882) v11)) (m 100 v12)) (m 50382760 v13)) (m 12309596 v14)) (m 35580081 v15)) z0
def ca:=L wM v15
def dB:=L (m (-12) (k 64)) v14
def rF:=E v0 (k 64)
def rG:=L wj v0
def f9:=L wj v11
def hu:=E v11 wy
def oS:=L (m 4 (k 64)) v11
def lE:=L (m 4 (k 64)) v8
def rH:=L wj wd
def rI:=L wd (k 64)
def rJ:=L wj w7
def oT:=L (s (m 3 w7) (m 15 (k 64))) v14
def rK:=E wd wj
def rL:=L wy wd
def lF:=L (a (k 64) v6) v4
def co:=L (m (-4) (k 64)) v14
def rM:=L (m 5 (k 64)) w7
def fb:=L (m 7 (k 64)) w7
def fK:=L (m (-4) (k 64)) v15
def oU:=L (m (-5) (k 64)) v14
def rN:=L v17 (k 64)
def rO:=L v16 (k 64)
def lG:=L (k 64) v0
def rP:=L v1 (k 64)
def fL:=L (m 0 (k 64)) v15
def iu:=L wj v13
def oV:=L wj v14
def rQ:=L v17 wj
def rR:=L v16 wj
def rS:=L v1 wj
def iv:=L (m 9 (k 64)) v14
def rT:=L v17 wy
def bx:=E v11 (k 64)
def oW:=L v16 (s wt (k 64))
def rU:=L v1 wy
def oX:=L wK v15
def hw:=L (s v17 (k 64)) v13
def rV:=L (m 4 (k 64)) v13
def oY:=L (a ww (m 2 v17)) v15
def oZ:=L (a wL (m 3 v18)) v14
def q0:=L (a ww (m 2 v18)) v15
def iw:=L (a wL (m 3 v17)) v14
def rW:=L v18 (s wt (k 64))
def q1:=L (a ww (m 2 v16)) v15
def rX:=L (s v16 (k 64)) v13
def rY:=E wv (m 0 (k 64))
def lH:=L (k 64) v6
def rZ:=E wv (m 1 (k 64))
def t0:=L (m (-9) (k 64)) v14
def hx:=E w7 wy
def t1:=L v4 (k 57)
def q2:=L (a (k 57) z1) v4
def t2:=L v3 (k 35)
def t3:=L (a (k 35) z1) v3
def t4:=E w7 (m 4 (k 64))
def dQ:=L ww v15
def t5:=E wv (m 5 (k 64))
def t6:=L v4 (k 44)
def lI:=E w7 (m 5 (k 64))
def lJ:=L (a (k 44) z1) v4
def t7:=L z0 (s v16 v17)
def lK:=L (s v16 v17) v16
def t8:=L wn (m 2 (k 22))
def q3:=E wu (m 5 (k 64))
def q4:=L (k 3) v8
def q5:=L (k 64) v7
def t9:=L (s v4 v5) (m 2 (k 22))
def ta:=L (m 2 (a (k 22) z1)) wn
def tb:=L (a v0 v2) v5
def tc:=L (m 2 (a (k 22) z1)) (s v4 v5)
def td:=L v4 (k 46)
def te:=L (a (k 46) z1) v4
def lL:=L (a v0 v1) v3
def lM:=L (k 64) v4
def q6:=L v2 (k 42)
def cA:=E w7 wK
def ix:=L (a (k 42) z1) v4
def cr:=L wL v15
def q7:=L w9 (m 4 (k 23))
def dR:=L wn (m 2 (k 21))
def q8:=L wB (m 2 (k 21))
def tf:=L (m 4 (a (k 23) z1)) w9
def tg:=L v7 (k 85)
def q9:=E (m 4 (a wB v6)) wK
def qa:=E v6 (s (a (m 2 v9) v10) v3)
def qb:=E v9 (k 64)
def qc:=G (m 2 (s (m 3 v3) (m 2 v9))) (a (m 3 (s v10 v0)) v5)
def th:=L (a (k 85) z1) v6
def qd:=L (a v0 v1) v5
def qe:=L (s (a (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v10) v5)) (m 4 v8)) (m 10 v4)) (m 48 v0)) (k 28)) v7
def ti:=L (s v3 v5) (m 2 (k 21))
def tj:=L (s v8 (m 2 v4)) (m 4 (k 24))
def tk:=L v7 (k 26)
def gF:=E (m 4 (a wB v5)) wK
def iy:=E v6 (k 64)
def tl:=L v2 (k 52)
def fM:=L (a (k 52) z1) v3
def hz:=L (a (k 85) z1) v7
def lN:=E v4 (s (a (m 2 v5) v6) v2)
def tm:=E v5 (k 64)
def qf:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v6 v0)) v3)
def tn:=L (a (k 85) z1) v4
def qg:=E v7 (k 64)
def tp:=L (a (a (s (s (s (m 8 v2) (m 4 v5)) (k 34)) (m 31 v0)) v8) v4) v6
def tq:=L (a (k 52) z1) v2
def qh:=L wk (m 2 (k 21))
def tr:=L v6 (k 14)
def ts:=L v9 (k 18)
def qi:=L (m 4 (a (k 24) z1)) w9
def tt:=L (a (k 18) z1) v9
def tu:=L (m 4 (a (k 23) z1)) (s v1 (m 2 v0))
def tv:=L (m 5 v6) (a (a (s (a (m 4 v9) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def iz:=L v2 (k 53)
def tw:=L v7 (k 48)
def tx:=L v8 (k 84)
def gG:=L (a (k 53) z1) v3
def ty:=L v10 (k 84)
def qj:=L v9 (k 48)
def tz:=L wN wk
def tA:=L (s v7 v8) (m 2 z1)
def tB:=L v7 (a z1 (s v7 v8))
def qk:=L (m 2 (a z1 z1)) (s v16 v17)
def tC:=L w9 (m 4 (k 22))
def iA:=L v3 (k 53)
def tD:=L (m 4 (a (k 22) z1)) w9
def gH:=L wN wn
def tE:=L (a (k 48) z1) v9
def tF:=L (m 2 (a z1 z1)) (s v5 v6)
def tG:=L wN wB
def tH:=L (s v5 v6) v5
def tI:=L v2 (k 44)
def tJ:=L (a (k 44) z1) v3
def tK:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def tL:=L v4 z0
def tM:=L wI v6
def tN:=E wd wK
def tO:=L (a (k 53) z1) v0
def tP:=L (k 3) v4
def tQ:=L (k 64) v3
def tR:=L v1 (k 44)
def tS:=L z0 (s (a (s (m 2 v2) v4) v3) v6)
def ql:=L (k 64) v5
def tT:=L v6 (k 158)
def tU:=E v6 z1
def tV:=L wl wq
def ff:=L (m (-8) (k 64)) v14
def tW:=L w9 (m 4 (k 55))
def tX:=L (m 4 (a (k 55) z1)) w9
def tY:=E w7 (m 7 (k 64))
def iB:=L (m 8 (k 64)) w7
def gI:=E v11 wj
def tZ:=L w7 (m 9 (k 64))
def w0:=E w7 (m 10 (k 64))
def iC:=L (m 11 (k 64)) w7
def w1:=L w7 (m 15 (k 64))
def w2:=L (m 17 (k 64)) w7
def V:Int:=200
def b4:Int:=1200
def bd:Int:=400
def bm:Int:=540208572
def bn:Int:=79288548
def bo:Int:=670376928
def bs:Int:=600
def bt:Int:=137283312
def bz:Int:=180069524
def bA:Int:=223458976
def bB:Int:=26429516
def bC:Int:=27849232
def bD:Int:=760043459
def bG:Int:=411849936
def bH:Int:=119485564
def bI:Int:=1827561656
def bL:Int:=100765520
def bM:Int:=24619192
def bN:Int:=71160162
def bO:Int:=93902368
def bP:Int:=100
def bQ:Int:=10498360
def bR:Int:=111564212
def bS:Int:=973347828
def bV:Int:=333885840
def bW:Int:=46951184
def bX:Int:=47724938
def bY:Int:=5249180
def bZ:Int:=55782106
def cb:Int:=23862469
def cc:Int:=3001861232
def cd:Int:=40594046
def ce:Int:=55647640
def ch:Int:=899423698
def cj:Int:=27718387
def ck:Int:=678855367
def cp:Int:=486684108
def cq:Int:=707378391
def cs:Int:=213480486
def ct:Int:=302296560
def cu:Int:=3681493980
def cv:Int:=5482684968
def cw:Int:=1500930616
def cx:Int:=300
def cy:Int:=55436774
def cz:Int:=73857576
def cC:=-915537291
def cD:Int:=629919353
def cE:Int:=1338702580
def cF:Int:=166310322
def cG:Int:=2777842237
def cH:Int:=4016107740
def cP:Int:=166942920
def cQ:Int:=358456692
def cR:Int:=4502791848
def cY:=-460019667
def cZ:Int:=232377114
def d0:Int:=449711849
def d8:Int:=162228036
def d9:Int:=83155161
def da:Int:=835476960
def dj:Int:=111295280
def dk:Int:=1408535520
def dl:Int:=157475400
def dm:Int:=281707104
def dn:Int:=3000
def dp:Int:=55698464
def dq:Int:=77459038
def dt:Int:=1217821380
def du:Int:=1349331092
def dv:Int:=1673463180
def dw:Int:=31495080
def dx:Int:=334692636
def dy:Int:=3885694492
def dI:Int:=147715152
def dJ:Int:=193647595
def dK:Int:=2698271094
def dL:Int:=278492320
def dM:Int:=426960972
def dN:Int:=604593120
def dO:Int:=83547696
def dS:=-458214106
def dT:Int:=116188557
def dU:Int:=138591935
def dV:Int:=13924616
def dW:Int:=143174814
def dX:Int:=23691037
def dY:Int:=4769527752
def dZ:Int:=4873685184
def e0:Int:=5840086968
def e1:Int:=713157216
def e2:Int:=7600434590
def e8:Int:=111729488
def e9:Int:=142320324
def ea:Int:=1676059028
def eb:Int:=177900405
def ec:Int:=201531040
def ed:Int:=2018792519
def ee:Int:=2280130377
def ef:Int:=238971128
def eg:Int:=251913800
def eh:Int:=27823820
def ei:Int:=3255367058
def ej:Int:=3536876955
def ek:Int:=41107827840
def el:Int:=414577051
def em:Int:=49238384
def en:Int:=556476400
def eo:Int:=5666725296
def ep:Int:=61547980
def er:Int:=715874070
def es:Int:=716913384
def et:Int:=9741778486
def eG:Int:=106740243
def eH:Int:=13214758
def eI:Int:=151148280
def eJ:Int:=15747540
def eK:Int:=159655249
def eL:Int:=2036566101
def eM:Int:=2473675844
def eN:Int:=2920043484
def eO:Int:=2946385664
def eP:Int:=298713910
def eQ:Int:=36928788
def eR:Int:=4244252346
def eS:Int:=68641656
def eT:Int:=72144029
def eU:Int:=81114018
def eV:Int:=90034762
def eW:Int:=963102278
def fl:Int:=107199673
def fm:Int:=1307581203
def fo:Int:=1311414128
def fp:Int:=179228346
def fq:Int:=179721786
def fr:Int:=1930479382
def fs:Int:=238624690
def ft:Int:=269990063
def fu:Int:=3245734401
def fv:Int:=35401441
def fw:Int:=38729519
def fx:Int:=469511840
def fy:Int:=481728141
def fz:Int:=52491800
def fA:Int:=552306767
def fB:Int:=557821060
def fC:Int:=833130454
def fD:Int:=919912224
def fO:=-2746611873
def fP:=-411849936
def fQ:Int:=1077182673
def fR:Int:=1097014782
def fS:Int:=1178963985
def fT:Int:=121671027
def fU:Int:=140853552
def fV:Int:=1515546794
def fW:Int:=1598878252
def fX:Int:=1608629356
def fY:Int:=1664159811
def fZ:Int:=167346318
def g0:Int:=1888908432
def g1:Int:=1946695656
def g2:Int:=205924968
def g3:Int:=2070032338
def g4:Int:=243342054
def g5:Int:=2442218374
def g6:Int:=2453499278
def g7:Int:=2459722446
def g8:Int:=270104286
def g9:Int:=277183870
def ga:Int:=286277059
def gb:Int:=3052055400
def gc:Int:=335188464
def gd:Int:=3441013104
def gf:Int:=3779516118
def gg:Int:=39644274
def gh:Int:=4143105044
def gi:Int:=417738480
def gj:Int:=5028177084
def gk:Int:=5525487056
def gl:Int:=554367740
def gm:Int:=5555684474
def gn:Int:=610238469
def go:Int:=651601301
def gp:Int:=669385272
def gq:Int:=70738271
def gr:Int:=819907482
def gK:=-1374642318
def gL:=-2777842237
def gM:=-47724938
def gN:Int:=11883122382
def gO:Int:=1194855640
def gP:Int:=121782138
def gQ:Int:=12319467636
def gR:Int:=1608233088
def gS:Int:=1669429200
def gT:Int:=1721888931
def gU:Int:=17342213076
def gV:Int:=1823028702
def gW:Int:=1980764764
def gX:Int:=20103178216
def gY:Int:=20297023
def gZ:Int:=2122135173
def h0:Int:=2458048736
def h1:Int:=246191920
def h2:Int:=265791624
def h3:Int:=270707581
def h4:Int:=2746611873
def h5:Int:=286349628
def h6:Int:=2869814885
def h7:Int:=290724676
def h8:Int:=3524686083
def h9:Int:=40557009
def ha:Int:=406825646
def hb:Int:=4244270346
def hc:Int:=4335553269
def hd:Int:=492598052
def he:Int:=5396542188
def hf:Int:=552072147
def hg:Int:=563414208
def hh:Int:=62990160
def hi:Int:=6887555724
def hj:Int:=711601620
def hk:Int:=775955632
def hl:Int:=8488540692
def hm:Int:=860389042
def hn:Int:=913780828
def hB:=-2295851908
def hC:Int:=1007655200
def hD:Int:=111396928
def hE:Int:=11479259540
def hF:Int:=1370260928
def hG:Int:=1414756782
def hH:Int:=14483535688
def hI:Int:=14725728380
def hJ:Int:=1510116432
def hK:Int:=16510236776
def hL:Int:=1667623440
def hM:Int:=167095392
def hN:Int:=18122261742
def hO:Int:=18838135812
def hP:Int:=1926912564
def hQ:Int:=222793856
def hR:Int:=273523316
def hS:Int:=2889306834
def hT:Int:=3009009124
def hU:Int:=321364177
def hV:Int:=3227416920
def hW:Int:=3374041318
def hX:Int:=3874989054
def hY:Int:=415775805
def hZ:Int:=4497118490
def i0:Int:=539165358
def i1:Int:=7138827384
def i2:Int:=7154443792
def i3:Int:=71587407
def i4:Int:=736706426
def i5:Int:=7550677320
def i6:Int:=831551610
def i7:Int:=877771688
def iI:=-10070910201
def iJ:=-17342213076
def iK:=-5040355166
def iL:=-6887555724
def iM:Int:=102962484
def iN:Int:=1032926048
def iO:Int:=1054193832
def iP:Int:=10553659406
def iQ:Int:=10594125058
def iR:Int:=10759885932
def iS:Int:=1108735480
def iT:Int:=1112952800
def iU:Int:=115481960
def iV:Int:=1209186240
def iW:Int:=1227164660
def iX:Int:=1227206332
def iY:Int:=12372733108
def iZ:Int:=1329462976
def j0:Int:=135052143
def j1:Int:=1360723044
def j2:Int:=1370671242
def j3:Int:=14006677308
def j4:Int:=14147507820
def j5:Int:=1417148164
def j6:Int:=1460021742
def j7:Int:=1473311474
def j8:Int:=1496351524
def j9:Int:=1589842584
def ja:Int:=1661521110
def jb:Int:=167594232
def jc:Int:=16767220108
def jd:Int:=1729251902
def je:Int:=1777461578
def jf:Int:=1840746990
def jg:Int:=1889758059
def jh:Int:=1976655416
def ji:Int:=2027071594
def jj:Int:=2055953898
def jk:Int:=20777992752
def jl:Int:=214399346
def jm:Int:=2154365346
def jn:Int:=216432087
def jo:Int:=221747096
def jp:Int:=237719072
def jq:Int:=2379609128
def jr:Int:=2443486138
def js:Int:=2587280754
def jt:Int:=2596291142
def ju:Int:=2606405204
def jv:Int:=2740521856
def jw:Int:=2748980502
def jx:Int:=279895657
def jy:Int:=2891430858
def jz:Int:=2926725064
def jA:Int:=29717061276
def jB:Int:=2974517348
def jC:Int:=30554168434
def jD:Int:=3225438974
def jE:Int:=33120903228
def jF:Int:=332620644
def jG:Int:=3328319622
def jH:Int:=334849696
def jI:Int:=3394276835
def jJ:Int:=3586628644
def jK:Int:=3800217295
def jL:Int:=3809219204
def jM:Int:=3961040794
def jN:Int:=406117638
def jO:Int:=435860401
def jP:Int:=438885844
def jQ:Int:=445181120
def jR:Int:=464754228
def jS:Int:=4715855940
def jT:Int:=4858161268
def jU:Int:=4974050598
def jV:Int:=510187433
def jW:Int:=524974318
def jX:Int:=5277961000
def jY:Int:=5332384734
def jZ:Int:=5359324708
def l0:Int:=5391653580
def l1:Int:=545363798
def l2:Int:=5498009610
def l3:Int:=556984640
def l4:Int:=564769379
def l5:Int:=5780737692
def l6:Int:=5812534244
def l7:Int:=5817307800
def l8:Int:=5827998834
def l9:Int:=6395513008
def la:Int:=6491468802
def lb:Int:=6788553670
def lc:Int:=7260448824
def ld:Int:=7467409037
def lf:Int:=757046388
def lg:Int:=774590380
def lh:Int:=809970189
def li:Int:=8099701890
def lj:Int:=8183505342
def lk:Int:=834714600
def ll:Int:=8360478049
def lm:Int:=8945426318
def ln:Int:=8986420128
def lo:Int:=915537291
def lp:Int:=944429253
def lq:Int:=9893660678
def lQ:=-229107053
def lR:=-2291070530
def lS:=-298713910
def lT:=-5780737692
def lU:=-715874070
def lV:=-906107523
def lW:=-9164282120
@[reducible] def c0:List FQ.C:=[p [oa,gA] [1,1],p [qs,qt] [1,1],p [rF,rG] [1,1]]
@[reducible] def c1:List FQ.C:=[p [ls,gw,qy] [4,1,1],p [ls,gw,qz] [4,1,1],p [ls,gw,qA] [4,1,1],p [oa,qC,qD] [1,1,1],p [g,r0,r1] [2,1,1],p [rd,re,gA] [1,1,2],p [lG,gw,rP] [4,1,1],p [lG,gw,rS] [4,1,1],p [lG,gw,rU] [4,1,1],p [g,tu,dH] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [rv,rA] [1,1],p [qu,qv] [1,1],p [qw,qx] [1,1],p [ic,r7,dH,r8] [2,1,1,3],p [rH,rI] [1,1],p [rK,rL] [1,1]]
@[reducible] def c3:List FQ.C:=[p [fH,r9,b,b6,gC] [2,1,2,1,3]]
@[reducible] def c4:List FQ.C:=[p [tN,oj,tO,tP,tQ,tR] [1,-4,4,4,8,8]]
@[reducible] def c5:List FQ.C:=[p [ik,oc,ew,w,bh,e,lx] [-1,4,4,12,4,28,12],p [oq,qV,g,qW,gC,os] [-3,1,1,1,2,1],p [hq,dG,lL,bh,bf,lM,q6] [1,2,1,3,3,4,6],p [hq,dG,bh,oB,lM,q8,gC] [1,3,3,3,4,6,5]]
@[reducible] def c6:List FQ.C:=[p [lN,tm,qf,tn,dG,lL,bh,dC] [6,8,1,6,2,1,3,3],p [hq,lL,bh,lM,tF,tG,tH,tI] [1,3,3,4,3,2,3,8],p [lN,qf,dG,tS,bh,h,ql,q6] [-1,1,3,1,3,5,6,9],p [oq,lN,tU,dG,ql,q8,gC,os] [-5,-1,-1,1,2,3,3,1]]
@[reducible] def c7:List FQ.C:=[p [w3,iD,fN,w,bh,e,bf,iE,iF] [-1,1,2,43,2,51,1,1,4],p [w4,iD,fN,w,bh,e,bf,iE,iF] [-1,1,2,43,2,51,1,1,4],p [iD,fN,w,bh,e,bf,w5,iE,iF] [1,2,43,2,51,1,1,1,4],p [qG,f2,ew,w,ij,bh,e,f3,hp] [1,-1,2,6,5,2,14,1,2],p [qH,f2,ew,w,ij,bh,e,f3,hp] [1,-1,2,6,5,2,14,1,2],p [iD,fN,w,bh,e,bf,rB,iE,iF] [1,2,43,2,51,1,1,1,4],p [rY,f2,ew,w,ij,bh,e,f3,lH] [1,-1,2,6,5,2,14,1,2],p [rZ,f2,ew,w,ij,bh,e,f3,lH] [1,-1,2,6,5,2,14,1,2],p [t5,f2,ew,w,bh,e,f3,lH,t6] [1,-6,2,6,2,14,6,12,10]]
@[reducible] def c8:List FQ.C:=[p [oh,il,fN,w,qK,bh,e,oi,qL,bT] [1,-2,2,2,2,2,8,4,2,4],p [q3,il,fN,w,bh,e,q4,q5,t9,bT] [1,-6,2,6,2,14,6,12,10,10],p [gF,hr,iy,hs,ip,bh,tz,tA,iz,tB] [-1,4,4,1,3,3,2,1,4,1]]
@[reducible] def c9:List FQ.C:=[p [ik,f2,ew,bh,e,f3,hp,gA,qI] [1,-6,2,2,8,6,12,6,10],p [ik,f2,ew,w,bh,e,f3,hp,qJ] [1,-6,2,6,2,14,6,12,10],p [qM,oj,qN,qO,qP,qQ] [1,-6,-6,12,2,10],p [ov,hq,dG,bh,bf,qX,gC] [-4,1,3,3,3,6,5],p [hr,ow,hs,dG,ip,bh,ox,r2] [12,8,4,8,4,12,3,12],p [ov,hq,dG,bh,oB,r3,gC] [-4,1,3,3,3,6,5],p [hr,ow,hs,oE,ox,gA,dH,r5] [36,24,12,4,9,28,4,36],p [ik,f2,ew,w,bh,e,f3,hp,lx] [-1,-4,8,24,8,56,4,8,20],p [oh,il,rb,bh,e,c,oi,rc,gA,bT] [1,-6,2,4,8,4,12,10,8,8],p [rp,lC,rq,dG,oL,bh,oM,rr,ir,rs] [-10,25,50,42,15,42,1,5,20,2],p [q3,il,fN,tb,bh,e,q4,q5,tc,td] [1,-6,2,6,2,14,6,12,6,16],p [q9,qa,qb,qc,th,qd,bh,r,qe,ti,tj,tk] [-50,319,246,98,19,54,54,10,5,69,20,5],p [gF,hr,iy,hs,dG,ip,bh,tl] [-3,12,8,4,8,4,12,12],p [gF,lC,qg,tp,tq,dG,bh,qh,ir,tr] [3,4,8,4,44,124,124,8,4,4],p [q9,qa,qb,qc,qd,bh,r,tv,qe,iz,tw,tx] [-139,316,584,92,292,292,80,80,8,236,8,32],p [gF,iy,tJ,ip,bh,tK,iz,tL] [-5,16,4,20,20,4,20,12],p [gF,lC,qg,dG,oL,bh,oM,qh,ir,tT] [-10,25,50,42,15,42,1,5,20,2],p [gF,hr,iy,hs,oE,dH,iz,ir] [-3,12,8,4,6,6,12,14]]
@[reducible] def c10:List FQ.C:=[p [i8,b0,o,dA,dg,g,q,i,d,b1,lr,bf,c,j,b,b5] [-359427572,254387482,gn,505639977,16000,86962634,cd,bP,bZ,bY,bW,254371482,cb,bC,d0,1],p [i8,b0,o,dA,dg,g,q,d,b1,bf,c,j,bj,cT,b,b5] [-359427572,254387482,gn,505639977,16000,86962634,cd,bZ,bY,254371482,cb,bC,bP,bW,d0,1],p [I,ba,w,o,y,e,r,c,bj,U,cT,f,fI,b,l,b5] [-1096149998,1218256914,7201201180,7003338654,dx,12050623990,1218352914,dW,bs,dw,dm,2614321161,dp,dK,3707520021,6],p [ba,b3,y,dg,g,i,c,j,qp,eE,f,eF,iG,b,cX,b5] [1370265928,165406590,bZ,bD,1202841080,bP,cb,bC,bW,96789692,cd,bY,236962049,d0,513448777,1],p [ba,b3,y,dg,g,c,j,bj,cT,eE,f,eF,iG,b,cX,b5] [1370265928,165406590,bZ,bD,1202841080,cb,bC,bP,bW,96789692,cd,bY,236962049,d0,513448777,1],p [ba,qq,b3,y,dg,g,i,c,j,eE,f,eF,qr,b,cX,b5] [1370265928,bW,165406590,bZ,bD,1202841080,bP,cb,bC,96789692,cd,bY,190010865,d0,513448777,1],p [i8,b0,o,dA,dg,g,q,i,d,b1,lr,bf,c,j,b,b9] [-718089782,490715507,1236837922,1010183109,32000,155070417,eU,V,e8,eH,eV,490683507,eS,ce,hn,2],p [i8,b0,o,dA,dg,g,q,d,b1,bf,c,j,bj,cT,b,b9] [-718089782,490715507,1236837922,1010183109,32000,155070417,eU,e8,eH,490683507,eS,ce,V,eV,hn,2],p [I,ba,w,o,y,e,r,c,bj,U,cT,f,fI,b,l,b9] [-2190135473,2327674896,14609097148,14098744332,bo,24403619560,2327866896,bG,b4,bn,bm,5170563528,dj,cv,7354966140,12],p [ba,b3,y,dg,g,i,c,j,qp,eE,f,eF,iG,b,cX,b9] [2737736538,307033212,e8,cw,2402091448,V,eS,ce,eV,205168554,eU,eH,465267415,hn,1031669368,2],p [ba,b3,y,dg,g,c,j,bj,cT,eE,f,eF,iG,b,cX,b9] [2737736538,307033212,e8,cw,2402091448,eS,ce,V,eV,205168554,eU,eH,465267415,hn,1031669368,2],p [ba,qq,b3,y,dg,g,i,c,j,eE,f,eF,qr,b,cX,b9] [2737736538,eV,307033212,e8,cw,2402091448,V,eS,ce,205168554,eU,eH,375232653,hn,1031669368,2],p [b0,o,dg,g,q,i,d,b1,lr,r,h,c,j,b,cX,be] [911924603,1668835225,798728815,814988645,dT,cx,eI,eQ,eG,411481755,4702871001,fp,d9,j6,298285967,3],p [b0,o,dg,g,q,d,b1,r,h,c,j,cn,gE,b,cX,be] [911924603,1668835225,798728815,814988645,dT,eI,eQ,411481755,4702871001,fp,d9,cx,eG,j6,298285967,3],p [w,b3,bg,dg,i,h,c,j,rC,eE,f,eF,oQ,b,cX,be] [2033670852,5997834236,dN,hl,b4,8488444692,es,jF,dM,6307286768,jR,dI,2549096127,e0,1561198000,12],p [w,b3,bg,dg,h,c,j,cn,gE,eE,f,eF,oQ,b,cX,be] [2033670852,5997834236,dN,hl,8488444692,es,jF,b4,dM,6307286768,jR,dI,2549096127,e0,1561198000,12],p [rD,w,b3,bg,dg,i,h,c,j,eE,f,eF,rE,b,cX,be] [dM,2033670852,5997834236,dN,hl,b4,8488444692,es,jF,6307286768,jR,dI,2122135155,e0,1561198000,12]]
@[reducible] def c11:List FQ.C:=[p [I,b0,ba,w,y,i,e,c,A,U,f,fI,b,l,b7,f7,b5] [-5693969323,2436705828,14006485308,2832430880,gp,b4,961305020,h5,hg,hh,2791936494,hD,he,4978334214,j3,j3,12],p [I,ba,ds,o,y,i,e,r,c,A,U,f,fa,b,l,bK,b5] [dS,125635000,207890081,2475650696,bR,V,1061447948,1586772521,bX,bO,bQ,bD,bC,ch,ck,694272482,2],p [I,ba,o,y,hv,i,e,r,h,c,A,U,f,b,l,b7,b5] [dS,gr,jy,bR,bC,V,js,jN,2363268084,bX,bO,bQ,bD,ch,ck,dL,2],p [I,w,o,y,e7,i,e,r,c,A,U,f,b,l,b7,d4,b5] [dS,gr,je,bR,bC,V,916326834,835508960,bX,bO,bQ,bD,ch,ck,dL,127593318,2],p [I,w,ds,o,y,cK,i,e,r,h,c,A,U,f,b,l,b5] [dS,gr,gi,jj,bR,bC,V,j7,l1,707883642,bX,bO,bQ,bD,ch,ck,2],p [I,w,o,y,eB,i,e,r,c,A,U,f,b,l,b7,d4,b5] [gK,g7,jY,dx,dV,bs,jw,2785019200,dW,dm,dw,ee,dK,eL,l3,104287634,6],p [I,w,o,y,hy,i,e,r,h,c,A,U,f,b,l,b7,b5] [gK,g7,5889369374,dx,6962308,bs,3862949782,hS,452697006,dW,dm,dw,ee,dK,eL,dL,6],p [I,b0,o,y,fc,i,r,c,A,U,f,cW,b,l,bK,dC,b5] [lW,1275797950,36172010680,2231284240,ga,4000,39642854090,954498760,1878047360,209967200,13925071230,h3,17988473960,12301309390,10983998020,1695437635,40],p [I,b0,o,y,fd,i,r,c,A,U,f,cW,b,l,bK,dC,b5] [lW,9864109720,24720928320,2231284240,ga,4000,36780083500,954498760,1878047360,209967200,5336759460,h3,17988473960,3712997620,10983998020,10283749405,40],p [I,b0,o,y,fe,i,r,c,A,U,f,cW,b,l,bK,dC,b5] [-18328564240,19728219440,49441856640,4462568480,ga,8000,67834625820,1908997520,3756094720,419934400,10673518920,827692221,35976947920,7425995240,16242454860,21998884105,80],p [I,b0,o,y,fg,i,r,c,A,U,f,cW,b,l,bK,dC,b5] [-59567833780,69842254360,154960492900,14503347560,ga,26000,230482230980,6204241940,12207307840,1364786800,28963395310,1902737806,116925080740,18408943350,68533216540,64697293190,260],p [I,b0,o,y,fh,i,r,c,A,U,f,cW,b,l,bK,dC,b5] [-128299949680,138097536080,346092996480,31237979360,ga,56000,503470086640,13362982640,26292663040,2939540800,74714632440,4362460252,251838635440,51981966680,142324889920,146835262260,560],p [I,w,o,y,hv,i,e,r,h,c,A,U,f,b,l,b7,b5] [dS,gr,jy,bR,bC,V,js,jN,1543360602,bX,bO,bQ,bD,ch,ck,dL,2],p [I,w,o,y,e7,hA,i,r,c,A,U,f,b,l,b7,dC,b5] [-22910705300,31832105760,70546542220,5578210600,934298183,458163417,10000,57318382240,2386246900,4695118400,524918000,38002172950,44971184900,33942768350,23087884340,24706202580,bP],p [I,w,o,y,cK,i,e,r,c,A,U,f,cW,b,l,dC,b5] [dS,541415162,je,bR,dV,V,637834514,1241594598,bX,bO,bQ,bD,dV,ch,ck,197216398,2],p [I,w,o,y,eB,i,e,r,c,A,U,f,b,l,b7,dC,b5] [gK,g7,jY,dx,dV,bs,jw,hS,dW,dm,dw,ee,dK,eL,l3,104287634,6],p [I,b0,o,y,g,q,i,e,bf,c,A,U,cW,b,qm,B,b5] [lQ,bD,331746149,bZ,ga,cd,bP,454327314,bD,cb,bW,bY,dV,d0,gi,208853240,1],p [I,ba,w,ds,o,y,i,e,r,c,A,U,f,fi,b,l,b5] [dS,545331798,274575684,gi,jj,bR,V,j7,l1,bX,bO,bQ,bD,bC,ch,ck,2],p [I,o,y,fc,i,e,r,h,c,A,U,f,ci,b,l,bK,b5] [-18328564240,83172324600,4462568480,843261699,8000,11139263060,81837304080,17067673215,1908997520,3756094720,419934400,30401738360,h3,35976947920,27154214680,30089223470,80],p [I,ba,o,y,e7,i,e,r,h,c,A,U,f,b,l,b7,b5] [dS,gr,je,bR,bC,V,916326834,eW,692314164,bX,bO,bQ,bD,ch,ck,dL,2],p [I,ba,o,y,cK,i,e,r,h,c,A,U,f,ci,b,l,b5] [iK,lj,21780015918,iX,hQ,2200,13699995334,iQ,11375102124,jW,iN,iU,ll,dO,lq,ld,22],p [I,ba,o,y,eB,i,e,r,h,c,A,U,f,b,l,b7,b5] [gK,g7,jY,dx,dV,bs,jw,hS,2355434812,dW,dm,dw,ee,dK,eL,l3,6],p [I,ba,o,y,hy,i,e,r,h,c,A,U,f,b,l,b7,b5] [gK,g7,5889369374,dx,6962308,bs,3862949782,hS,2912419452,dW,dm,dw,ee,dK,eL,dL,6],p [I,b0,o,y,fd,lO,i,r,c,A,U,f,b,l,bK,d4,b5] [lW,9864109720,24720928320,2231284240,ga,h3,4000,33264023620,954498760,1878047360,209967200,5336759460,17988473960,3712997620,10983998020,3516059880,40]]
@[reducible] def c12:List FQ.C:=[p [I,ba,w,o,y,e7,i,e,r,c,A,U,f,b,l,b7,b5] [dS,127593318,692314164,je,bR,bC,V,916326834,eW,bX,bO,bQ,bD,ch,ck,dL,2],p [I,w,o,y,cK,i,e,r,h,c,A,U,f,ci,b,l,b5] [iK,lj,21780015918,iX,hQ,2200,13699995334,iQ,3191596782,jW,iN,iU,ll,dO,lq,ld,22],p [I,ba,w,o,y,eB,i,e,r,c,A,U,f,b,l,b7,b5] [gK,104287634,2355434812,jY,dx,dV,bs,jw,hS,dW,dm,dw,ee,dK,eL,l3,6],p [I,w,o,y,fe,i,e,r,c,A,U,f,ci,b,l,fj,b5] [iK,lj,18588419136,iX,hQ,2200,7316801770,iQ,jW,iN,iU,ll,dO,lq,ld,3191596782,22],p [I,b0,o,y,fg,i,r,c,A,U,f,ci,b,l,bK,d4,b5] [-114553526500,140166605480,292146370020,27891053000,843261699,50000,397853989230,11931234500,23475592000,2624590000,49844259270,1902737806,224855924500,29547236270,185949492440,74653959670,500],p [I,w,o,y,cK,i,e,r,c,A,U,f,ci,b,l,fj,b5] [iK,lj,18588419136,iX,hQ,2200,7316801770,iQ,jW,iN,iU,ll,dO,lq,ld,3191596782,22],p [I,b0,o,y,fh,i,r,c,A,U,f,ci,b,l,bK,d4,b5] [-238271335120,256466852720,642744136320,58013390240,843261699,104000,843052312860,24816967760,48829231360,5459147200,138755745960,4362460252,467700322960,96537938120,382727288120,166748595220,1040],p [I,o,y,fc,i,e,r,h,c,A,U,f,cg,b,l,bK,b5] [-13746423180,59672167640,3346926360,l4,6000,4293833580,66792129680,7048218815,1431748140,2817071040,314950800,22801303770,h3,26982710940,20365661010,24597224460,60],p [I,ba,o,y,cK,i,e,r,h,c,A,U,f,cg,b,l,b5] [lR,4099537410,10279769490,fB,97472312,1000,7366557370,4815511390,5759132460,fs,fx,fz,jK,41773848,hZ,jI,10],p [I,b0,o,y,fd,q,i,e,r,bf,c,A,U,cg,b,bK,b5] [-13746423180,26837943925,37081392480,3346926360,l4,2435642760,6000,24083558690,51249573335,8073280310,1431748140,2817071040,314950800,h3,26982710940,24597224460,60],p [I,w,o,y,cK,i,e,r,h,c,A,U,f,cg,b,l,b5] [lR,4099537410,10279769490,fB,97472312,1000,7366557370,4815511390,1659595050,fs,fx,fz,jK,41773848,hZ,jI,10],p [I,w,o,y,fe,i,e,r,h,c,A,U,f,cg,b,l,b5] [lR,4099537410,10279769490,fB,97472312,1000,7366557370,4815511390,1659595050,fs,fx,fz,jK,41773848,hZ,jI,10],p [I,b0,o,y,fg,i,r,c,A,U,f,cg,b,l,bK,d4,b5] [-87060680140,105004429920,223553431460,21197200280,l4,38000,319874219630,9067738220,17841449920,1994688400,39403827290,1902737806,170890502620,23978089810,155782421580,69675626430,380],p [I,b0,o,y,fh,i,r,c,A,U,f,cg,b,l,bK,d4,b5] [-183285642400,197282194400,494418566400,44625684800,l4,80000,687092773660,19089975200,37560947200,4199344000,106735189200,4362460252,359769479200,74259952400,327962992800,156791928740,800],p [I,dh,b0,eC,o,y,i,e,r,h,c,A,U,d5,qn,b,b5] [-18703053974,516855654,9985960691,6565839304,116624856726,3458490572,6200,152573856214,10873376551,48220169185,1479473078,2910973408,325449160,1209796730,2322356068,27882134638,62],p [I,dh,b0,w,o,y,i,eD,e,r,bf,c,A,U,qo,b,b5] [-145559357,bC,397987443,604898365,lp,bZ,bP,bC,1560479855,250659088,117119519,cb,bW,bY,cd,d0,1],p [I,dh,b0,w,eC,o,y,e,r,h,c,bj,U,cT,d5,b,b5] [-453494898,fv,453228510,580589017,136886556,2863115610,bR,3891660009,519312184,712698820,bX,V,bQ,bO,gY,ch,2],p [cL,dh,b0,ba,eC,o,y,i,e,r,h,c,bq,d6,d5,b,b5] [-453494898,fv,453228510,580589017,136886556,2863115610,bR,V,3891660009,519312184,1293287837,bX,bO,bQ,gY,ch,2],p [cL,b0,ba,o,y,i,e,r,c,bq,d6,d5,di,gJ,b,fj,b5] [-1502090458,1975675032,2591401635,3173056351,dx,bs,2513352989,913631802,dW,dm,dw,60891069,fv,da,dK,4594971143,6],p [cL,b0,ba,y,g,q,i,bf,c,bq,d6,di,b,b7,f7,B,b5] [-5693969323,5778613668,9193795488,gp,932442756,487128552,b4,2436705828,h5,hg,hh,hD,he,12335723388,j3,913797340,12],p [cL,w,o,y,i,e,r,h,c,bq,d6,f,fa,b,l,b7,b5] [dS,gr,jy,bR,V,js,jN,290145162,bX,bO,bQ,bD,bC,ch,ck,dL,2],p [cL,b0,ba,o,y,q,i,e,bf,c,bq,d6,cW,b,b7,B,b5] [lQ,bD,131461421,331746149,bZ,cd,bP,585788735,bD,cb,bW,bY,dV,d0,gi,77391819,1],p [cL,ba,w,ds,o,y,i,e,r,c,bq,d6,f,fi,b,l,b5] [dS,545331798,274575684,gi,jj,bR,V,j7,l1,bX,bO,bQ,bD,bC,ch,ck,2],p [cL,b0,ba,y,g,q,i,bf,c,bq,d6,di,ci,b,b7,B,b5] [-22159910330,48155113900,76614962400,5578210600,42787049570,4059404600,10000,20305881900,2386246900,4695118400,524918000,150158994,1167223109,44971184900,91125463810,5669605985,bP]]
@[reducible] def c13:List FQ.C:=[p [cL,b0,ba,o,y,g,q,i,bf,c,bq,d6,cg,b,b7,B,b5] [lQ,481551139,659641966,53253829,bZ,249688225,cd,bP,203058819,cb,bW,bY,dV,d0,974723120,106195914,1],p [dh,b0,ba,o,y,i,eD,e,r,c,d7,bq,cM,d5,b,fj,b5] [fv,658558344,580589017,1364497939,bR,V,136886556,1168197779,313982350,bX,bQ,bO,453494898,gY,ch,1498617671,2],p [b0,ba,o,y,i,e,r,c,d7,bq,cM,d5,di,gJ,b,fj,b5] [1975675032,2591401635,3173056351,dx,bs,2513352989,913631802,dW,dw,dm,1502090458,60891069,fv,da,dK,4594971143,6],p [b0,ba,y,g,q,i,bf,c,d7,bq,cM,di,b,b7,f7,B,b5] [5778613668,9193795488,gp,932442756,487128552,b4,2436705828,h5,hh,hg,5693969323,hD,he,12335723388,j3,913797340,12],p [w,o,y,i,e,r,h,c,d7,bq,f,cM,fa,b,l,b7,b5] [gr,jy,bR,V,js,jN,290145162,bX,bQ,bO,bD,458214106,bC,ch,ck,dL,2],p [b0,ba,o,y,q,i,e,bf,c,d7,bq,cM,cW,b,b7,B,b5] [bD,131461421,331746149,bZ,cd,bP,585788735,bD,cb,bY,bW,229107053,dV,d0,gi,77391819,1],p [ba,w,ds,o,y,i,e,r,c,d7,bq,f,cM,fi,b,l,b5] [545331798,274575684,gi,jj,bR,V,j7,l1,bX,bQ,bO,bD,458214106,bC,ch,ck,2],p [b0,ba,y,g,q,i,bf,c,d7,bq,cM,di,ci,b,b7,B,b5] [48155113900,76614962400,5578210600,42787049570,4059404600,10000,20305881900,2386246900,524918000,4695118400,22159910330,150158994,1167223109,44971184900,91125463810,5669605985,bP],p [b0,ba,o,y,g,q,i,bf,c,d7,bq,cM,cg,b,b7,B,b5] [481551139,659641966,53253829,bZ,249688225,cd,bP,203058819,cb,bY,bW,229107053,dV,d0,974723120,106195914,1],p [fk,iH,x,w,b3,J,g,q,d,j,bj,cN,bU,b,cX,B,N] [bY,bW,1,1579446905,149804993,bZ,1412022057,cd,bP,bC,991877242,760043460,cb,449711848,610238466,hF,1],p [fk,x,w,b3,J,lP,q,d,j,bj,bl,f,cN,bU,b,B,N] [bQ,ha,jH,j8,bR,7804043,69320395,V,dp,2797405772,bO,11867697,hP,bX,hd,jv,2],p [I,x,w,b3,J,q,d,j,bj,cf,bl,f,cN,bU,b,B,N] [dX,ha,jH,j8,bR,69320395,V,dp,2797405772,bQ,bO,11867697,hP,bX,hd,jv,2],p [I,bF,x,w,b3,J,q,d,j,cf,bl,d1,f,cN,b,B,N] [dX,gM,ha,jH,j8,bR,69320395,V,dp,bQ,bO,2797405772,11867697,hP,hd,jv,2],p [I,e3,x,w,b3,J,q,d,j,cf,bl,db,f,cN,b,B,N] [71073111,-8344492378,1220476938,1004549088,4489054572,dx,207961185,bs,hM,dw,dm,bX,35603091,l5,1477794156,8221565568,6],p [I,x,z,b3,J,q,d,j,cf,bl,f,gu,gv,cN,b,B,N] [dX,ha,jH,j8,bR,69320395,V,dp,bQ,bO,11867697,2749680834,bX,hP,hd,3075371552,2],p [fE,x,w,b3,g,q,d,b1,j,bl,lX,i9,bU,b,dD,B,N] [870493208,ha,311114302,1520086918,1903177170,81188092,V,bR,dp,bO,7804043,bQ,bX,hd,1056419356,1870028648,2],p [bb,gy,dA,g,q,d,c,j,fF,ev,dz,b,b6,cX,d4,o4,N] [hf,-359422572,760022459,442813621,cd,bP,cb,bC,bZ,bW,bY,d0,jd,21000,gn,610217469,1],p [bb,qB,x,q,d,e,c,j,bu,fF,ev,dz,gA,b,bc,B,N] [hf,1445184423,fq,cd,bP,1011311954,cb,bC,505419178,bZ,bW,bY,672844026,ft,bD,hF,1],p [bb,gy,ic,x,q,d,c,j,fF,ev,dz,b,b6,bc,B,d4,N] [hf,47382074,796031434,203412823,cd,bP,cb,bC,bZ,bW,bY,246299026,915600610,bD,406804646,963456282,1],p [bb,eZ,x,g,q,d,c,j,qE,bu,fF,ev,dz,b,bc,B,N] [hf,915600610,fq,772340397,cd,bP,cb,bC,963456282,dX,bZ,bW,bY,ft,bD,406804646,1],p [dE,bb,ic,oc,ly,w,J,q,d,c,j,d2,bq,b,bc,B,N] [250794897,2208288588,11728435928,3040173836,2440953876,6917007608,223128424,162376184,bd,95449876,hD,187804736,20996720,1798847396,3040173836,5481043712,4],p [dE,bb,od,x,J,g,d,c,j,fG,d2,bq,b,b6,bc,B,N] [dX,1104144294,hP,ha,bR,1592062868,V,bX,dp,81188092,bO,bQ,hd,1831201220,1520086918,jv,2],p [I,b0,ba,w,y,i,e,c,A,U,f,fI,b,l,b7,f7,b9] [-1428705389,581966724,3524638083,709554928,jb,cx,215466172,iM,j0,19822137,710674158,eh,j2,1256774811,h8,h8,3],p [I,ba,ds,o,y,i,e,r,c,A,U,f,fa,b,l,bK,b9] [cC,252141630,433720499,4945093246,bA,bd,2119161606,3190069929,bt,bz,bB,cw,ce,bI,cE,1423917398,4]]
@[reducible] def c14:List FQ.C:=[p [I,ba,o,y,hv,i,e,r,h,c,A,U,f,b,l,b7,b9] [cC,ea,l6,bA,ce,bd,jX,hk,4795502196,bt,bz,bB,cw,bI,cE,en,4],p [I,w,o,y,e7,i,e,r,c,A,U,f,b,l,b7,d4,b9] [cC,ea,jJ,bA,ce,bd,1939102600,1669493200,bt,bz,bB,cw,bI,cE,en,219415232,4],p [I,w,ds,o,y,cK,i,e,r,h,c,A,U,f,b,l,b9] [cC,ea,lk,gh,bA,ce,bd,gb,iO,1450013968,bt,bz,bB,cw,bI,cE,4],p [I,w,o,y,eB,i,e,r,c,A,U,f,b,l,b7,d4,b9] [fO,gj,iR,bo,eh,b4,l7,5564956000,bG,bm,bn,cR,cv,cH,iT,101769296,12],p [I,w,o,y,hy,i,e,r,h,c,A,U,f,b,l,b7,b9] [fO,gj,11872838732,bo,13911910,b4,8043213400,eo,1011183504,bG,bm,bn,cR,cv,cH,en,12],p [I,b0,o,y,g,q,i,r,bf,c,A,U,cW,b,bK,dC,b9] [cC,2094383814,j1,bA,1106322972,d8,bd,4246335818,1186906396,bt,bz,bB,ce,bI,gS,1742128018,4],p [I,w,o,y,hv,i,e,r,h,c,A,U,f,b,l,b7,b9] [cC,ea,l6,bA,ce,bd,jX,hk,3119443168,bt,bz,bB,cw,bI,cE,en,4],p [I,w,o,y,e7,hA,i,r,c,A,U,f,b,l,b7,dC,b9] [cC,1288238508,2810987604,bA,36256614,19391026,bd,2276728952,bt,bz,bB,cw,bI,cE,944296920,995056272,4],p [I,w,o,y,cK,i,e,r,c,A,U,f,cW,b,l,dC,b9] [cC,1119582628,jJ,bA,eh,bd,1382626200,2445384832,bt,bz,bB,cw,eh,bI,cE,358534332,4],p [I,w,o,y,eB,i,e,r,c,A,U,f,b,l,b7,dC,b9] [fO,gj,iR,bo,eh,b4,l7,eo,bG,bm,bn,cR,cv,cH,iT,101769296,12],p [I,b0,o,y,g,q,i,e,bf,c,A,U,cW,b,qm,B,b9] [cC,cc,j1,bA,1106322972,d8,bd,1814954836,cc,bt,bz,bB,ce,bI,gS,834650600,4],p [I,ba,w,ds,o,y,i,e,r,c,A,U,f,fi,b,l,b9] [cC,1054129832,621929196,lk,gh,bA,bd,gb,iO,bt,bz,bB,cw,ce,bI,cE,4],p [I,o,y,fc,i,e,r,h,c,A,U,f,ci,b,l,bK,b9] [-18310745820,82663206040,4469179520,833057143,8000,10460994900,82561473760,16206079955,2745666240,3601390480,528590320,30018612320,jx,36551233120,26774051600,30722223990,80],p [I,ba,o,y,e7,i,e,r,h,c,A,U,f,b,l,b7,b9] [cC,ea,jJ,bA,ce,bd,1939102600,g0,1456643796,bt,bz,bB,cw,bI,cE,en,4],p [I,ba,o,y,cK,i,e,r,h,c,A,U,f,ci,b,l,b9] [iI,jc,43904726284,h0,jQ,4400,28564321800,jk,23535513156,hJ,gW,h7,hK,cP,gX,hI,44],p [I,ba,o,y,eB,i,e,r,h,c,A,U,f,b,l,b7,b9] [fO,gj,iR,bo,eh,b4,l7,eo,4926407788,bG,bm,bn,cR,cv,cH,iT,12],p [I,ba,o,y,hy,i,e,r,h,c,A,U,f,b,l,b7,b9] [fO,gj,11872838732,bo,13911910,b4,8043213400,eo,6039360588,bG,bm,bn,cR,cv,cH,en,12],p [I,b0,o,y,fd,lO,i,r,c,A,U,f,b,l,bK,d4,b9] [-9155372910,9880608420,24670460160,2234589760,276580743,jx,4000,33422373140,1372833120,1800695240,264295160,5128697740,18275616560,3506417380,11162677140,3509370180,40],p [I,ba,w,o,y,e7,i,e,r,c,A,U,f,b,l,b7,b9] [cC,219415232,1456643796,jJ,bA,ce,bd,1939102600,g0,bt,bz,bB,cw,bI,cE,en,4],p [I,w,o,y,cK,i,e,r,h,c,A,U,f,ci,b,l,b9] [iI,jc,43904726284,h0,jQ,4400,28564321800,jk,6768293048,hJ,gW,h7,hK,cP,gX,hI,44],p [I,ba,w,o,y,eB,i,e,r,c,A,U,f,b,l,b7,b9] [fO,101769296,4926407788,iR,bo,eh,b4,l7,eo,bG,bm,bn,cR,cv,cH,iT,12],p [I,w,o,y,fe,i,e,r,c,A,U,f,ci,b,l,fj,b9] [iI,jc,37136433236,h0,jQ,4400,15027735704,jk,hJ,gW,h7,hK,cP,gX,hI,6768293048,44],p [I,b0,o,y,fg,i,r,c,A,U,f,ci,b,l,bK,d4,b9] [-114442161375,140168748110,291719609140,27932372000,833057143,50000,399661032110,17160414000,22508690500,3303689500,47447578890,1957612142,228445207000,27169074390,189931257080,76146287940,500],p [I,w,o,y,cK,i,e,r,c,A,U,f,ci,b,l,fj,b9] [iI,jc,37136433236,h0,jQ,4400,15027735704,jk,hJ,gW,h7,hK,cP,gX,hI,6768293048,44]]
@[reducible] def c15:List FQ.C:=[p [I,b0,o,y,fh,i,r,c,A,U,f,ci,b,l,bK,d4,b9] [-238039695660,256895818920,641431964160,58099333760,833057143,104000,846623198220,35693661120,46818076240,6871674160,133346141240,4471700684,475166030560,91166851880,391058340440,169713856060,1040],p [I,o,y,fc,i,e,r,h,c,A,U,f,cg,b,l,bK,b9] [-13733059365,59198447960,3351884640,554818943,6000,3647311320,67519018460,6206777255,2059249680,2701042860,396442740,22513959240,jx,27413424840,20080538700,25140885420,60],p [I,ba,o,y,cK,i,e,r,h,c,A,U,f,cg,b,l,b9] [cC,ea,gh,bA,38953348,bd,gb,g0,2374829856,bt,bz,bB,cw,16694292,bI,cE,4],p [I,b0,o,y,fd,q,i,e,r,bf,c,A,U,cg,b,bK,b9] [-13733059365,27082359325,37005690240,3351884640,554818943,2433420540,6000,24522893390,51533037995,9136800170,2059249680,2701042860,396442740,jx,27413424840,25140885420,60],p [I,w,o,y,cK,i,e,r,h,c,A,U,f,cg,b,l,b9] [cC,ea,gh,bA,38953348,bd,gb,g0,698770828,bt,bz,bB,cw,16694292,bI,cE,4],p [I,w,o,y,fe,i,e,r,h,c,A,U,f,cg,b,l,b9] [cC,ea,gh,bA,38953348,bd,gb,g0,698770828,bt,bz,bB,cw,16694292,bI,cE,4],p [I,b0,o,y,fg,i,r,c,A,U,f,cg,b,l,bK,d4,b9] [-4577686455,5524324150,11751210140,1117294880,29200997,2000,16934337690,686416560,900347620,132147580,1980328930,103032218,9137808280,1169188750,8380295140,3746470600,20],p [I,b0,o,y,fh,i,r,c,A,U,f,cg,b,l,bK,d4,b9] [-183107458200,197612168400,493409203200,44691795200,554818943,80000,690805966220,27456662400,36013904800,5285903200,102573954800,4471700684,365512331200,70128347600,335211805600,159787162980,800],p [I,dh,b0,eC,o,y,i,e,r,h,c,A,U,d5,qn,b,b9] [-37672202885,995027692,19138667544,13270657632,235931842748,6927228256,12400,309195053020,20836400120,98601502568,4255782672,5582155244,819314996,2455125988,4791434836,56654411336,124],p [I,dh,b0,w,o,y,i,eD,e,r,bf,c,A,U,qo,b,b9] [-581651451,dj,1554958592,2455125988,jL,bA,bd,dj,6273267864,1001721520,432512024,bt,bz,bB,d8,bI,4],p [I,dh,b0,w,eC,o,y,e,r,h,c,bj,U,cT,d5,b,b9] [lV,gq,887860597,1197858709,hR,5755955636,bA,7848800775,1019907371,1441866473,bt,bd,bB,bz,h9,bI,4],p [cL,dh,b0,ba,eC,o,y,i,e,r,h,c,bq,d6,d5,b,b9] [lV,gq,887860597,1197858709,hR,5755955636,bA,bd,7848800775,1019907371,2639725182,bt,bz,bB,h9,bI,4],p [cL,b0,ba,o,y,i,e,r,h,c,bq,d6,d5,di,gJ,b,b9] [-3001275653,3894436713,5291294631,15626727012,bo,b4,23602980933,1772288583,9348085618,bG,bm,bn,fT,gq,gS,cv,12],p [cL,b0,ba,y,g,q,i,bf,c,bq,d6,di,b,b7,f7,B,b9] [-1428705389,1416681324,2349297639,jb,257538768,fT,cx,581966724,iM,j0,19822137,eh,j2,3107328783,h8,201506744,3],p [cL,w,o,y,i,e,r,h,c,bq,d6,f,fa,b,l,b7,b9] [cC,ea,l6,bA,bd,jX,hk,615299368,bt,bz,bB,cw,ce,bI,cE,en,4],p [cL,b0,ba,o,y,q,i,e,bf,c,bq,d6,cW,b,b7,B,b9] [cC,cc,563106228,j1,bA,d8,bd,2378061064,cc,bt,bz,bB,ce,bI,gS,271544372,4],p [cL,ba,w,ds,o,y,i,e,r,c,bq,d6,f,fi,b,l,b9] [cC,1054129832,621929196,lk,gh,bA,bd,gb,iO,bt,bz,bB,cw,ce,bI,cE,4],p [cL,b0,ba,y,g,q,i,bf,c,bq,d6,di,ci,b,b7,B,b9] [-66502340435,141668132400,234929763900,16759423200,131494459290,12167102700,30000,58196672400,10296248400,13505214300,1982213700,432591278,h8,137067124200,275486017470,14276197595,cx],p [cL,b0,ba,o,y,g,q,i,bf,c,bq,d6,cg,b,b7,B,b9] [cC,g0,2636856364,247770244,bA,960797336,d8,bd,hk,bt,bz,bB,ce,bI,3895334800,423699836,4],p [dh,b0,ba,o,y,i,eD,e,r,c,d7,bq,cM,d5,b,fj,b9] [gq,1298145571,1197858709,2705945480,bA,bd,hR,2295827095,609622397,bt,bB,bz,906107523,h9,bI,3050010156,4],p [b0,ba,o,y,i,e,r,h,c,d7,bq,cM,d5,di,gJ,b,b9] [3894436713,5291294631,15626727012,bo,b4,23602980933,1772288583,9348085618,bG,bn,bm,3001275653,fT,gq,gS,cv,12],p [b0,ba,y,g,q,i,bf,c,d7,bq,cM,di,b,b7,f7,B,b9] [1416681324,2349297639,jb,257538768,fT,cx,581966724,iM,19822137,j0,1428705389,eh,j2,3107328783,h8,201506744,3],p [w,o,y,i,e,r,h,c,d7,bq,f,cM,fa,b,l,b7,b9] [ea,l6,bA,bd,jX,hk,615299368,bt,bB,bz,cw,lo,ce,bI,cE,en,4],p [b0,ba,o,y,q,i,e,bf,c,d7,bq,cM,cW,b,b7,B,b9] [cc,563106228,j1,bA,d8,bd,2378061064,cc,bt,bB,bz,lo,ce,bI,gS,271544372,4]]
@[reducible] def c16:List FQ.C:=[p [ba,w,ds,o,y,i,e,r,c,d7,bq,f,cM,fi,b,l,b9] [1054129832,621929196,lk,gh,bA,bd,gb,iO,bt,bB,bz,cw,lo,ce,bI,cE,4],p [b0,ba,y,g,q,i,bf,c,d7,bq,cM,di,ci,b,b7,B,b9] [141668132400,234929763900,16759423200,131494459290,12167102700,30000,58196672400,10296248400,1982213700,13505214300,66502340435,432591278,h8,137067124200,275486017470,14276197595,cx],p [b0,ba,o,y,g,q,i,bf,c,d7,bq,cM,cg,b,b7,B,b9] [g0,2636856364,247770244,bA,960797336,d8,bd,hk,bt,bB,bz,lo,ce,bI,3895334800,423699836,4],p [fk,x,z,b3,J,lP,g,d,j,bj,bl,f,cN,bU,b,bT,W] [bn,eM,cu,i2,bo,78210395,hL,b4,bV,16734084952,bm,cp,hE,bG,hT,i7,12],p [I,x,z,b3,J,g,d,j,bj,cf,bl,f,cN,bU,b,bT,W] [eK,eM,cu,i2,bo,hL,b4,bV,16734084952,bn,bm,cp,hE,bG,hT,i7,12],p [I,bF,x,z,b3,J,g,d,j,cf,bl,d1,f,cN,b,bT,W] [eK,fP,eM,cu,i2,bo,hL,b4,bV,bn,bm,16734084952,cp,hE,hT,i7,12],p [I,e3,x,z,b3,J,g,d,j,cf,bl,db,f,cN,b,bT,W] [eK,-16596801640,eM,cu,i2,bo,hL,b4,bV,bn,bm,bt,cp,hE,hT,i7,12],p [I,x,z,b3,J,g,d,j,cf,bl,f,gu,gv,cN,b,bT,W] [eK,eM,cu,i2,bo,hL,b4,bV,bn,bm,cp,16322235016,bG,hE,hT,i7,12],p [z,b3,g,d,b1,j,bj,bl,lX,f,i9,bU,b,dD,bT,oH,W] [3691167242,5181908502,9589147268,800,446917952,222590560,3090937634,360139048,258279917,324456072,52859032,274566624,2418285390,7240560386,172901818,1236837922,8],p [bb,x,g,q,d,bf,h,c,j,gx,gD,bu,fF,ev,dz,b,W] [3318142032,fQ,1542393924,g4,bs,1558498806,jf,g2,cP,2708984443,3030645327,eK,gc,g8,gg,fY,6],p [dE,bb,x,z,J,g,d,c,j,d2,bq,lB,oI,b,bc,rf,W] [-153591448,1106047344,51877995,3247594878,e8,5545962336,V,eS,ce,eV,eH,2634012548,eU,861902833,cE,1081203937,2],p [dE,bb,rg,x,z,J,bh,d,e,c,j,d2,bq,lB,oI,bc,W] [4871950689,11060473440,27635151644,13334510288,6844488104,1117294880,4196702008,2000,25631460676,686416560,en,900347620,132147580,708664804,811140180,13387025800,20],p [ey,bb,oJ,x,z,J,bh,q,d,e,c,j,cT,cS,ri,bc,W] [-1186669093,6636284064,16864556908,7858973212,cu,bo,2376288244,cp,b4,14386745680,bG,bV,bn,bm,16155892104,9005583696,12],p [bp,ru,w,o,bg,i,e,h,c,j,bk,bE,f,gJ,b,l,be] [-1597592579,cq,29341459173,8385198038,bL,V,42670842145,10507317211,bH,cy,bN,bM,cq,cq,bS,cD,2],p [bp,b0,w,b3,bg,q,i,bf,h,c,bk,bE,di,b,b7,f7,be] [-2917987337,2581167126,4422839892,737865168,ct,cZ,bs,1655929074,7102573342,cQ,cs,cz,cy,eN,6428897214,lc,6],p [bp,ds,o,bg,i,e,r,h,c,bk,bE,f,fa,b,l,bK,be] [cY,hU,2331788994,bL,V,668197144,1824481573,3885121711,bH,bN,bM,cq,cj,bS,cD,fD,2],p [bp,w,o,bg,hv,i,e,r,h,c,bk,bE,f,b,l,b7,be] [cY,fD,jB,bL,cj,V,2873566076,306021302,5775177480,bH,bN,bM,cq,bS,cD,g9,2],p [bp,b0,w,o,bg,hA,q,i,r,bf,h,c,bk,bE,b,b7,be] [cY,780687922,365544484,lf,bL,cj,dq,V,634068860,146619062,3784026702,bH,bN,bM,bS,i6,2],p [bp,w,ds,o,bg,cK,i,e,r,h,c,bk,bE,f,b,l,be] [cY,fD,hY,2142965738,bL,cj,V,1764830596,444613237,4943625870,bH,bN,bM,cq,bS,cD,2],p [bp,w,o,bg,eB,i,e,r,h,c,bk,bE,f,b,l,b7,be] [-2760118002,5519473344,11194691208,dN,cj,b4,7262777136,5162334252,25226813300,es,dM,dI,hb,e0,gf,iS,12],p [bp,w,o,bg,hy,i,e,r,h,c,bk,bE,f,b,l,b7,be] [-5520236004,11038946688,24606853376,iV,cj,2400,18960496192,10324668504,52671097560,1433826768,853921944,295430304,hl,11680173936,7559032236,iS,24],p [bp,b0,o,bg,g,q,i,r,bf,h,c,bk,bE,cW,b,bK,be] [cY,963460164,lf,bL,466007126,dq,V,2114399838,512163546,3273839269,bH,bN,bM,cj,bS,i6,2],p [bp,w,o,bg,e7,hA,i,r,h,c,bk,bE,f,b,l,b7,be] [-11500491675,16945491320,34539918140,2519138000,390343961,302615714,5000,27562040330,90697227940,2987139100,1779004050,615479800,17684459775,24333695700,15747983825,12981911030,50],p [bp,w,o,bg,cK,i,e,r,h,c,bk,bE,f,cW,b,l,be] [-920039334,1285456708,3731563736,ec,cj,bd,1866557972,2275145824,8085556585,ef,e9,em,hG,cj,g1,1259838706,4]]
@[reducible] def c17:List FQ.C:=[p [bp,w,ds,o,bg,i,e,r,h,c,bk,bE,f,fi,b,l,be] [cY,fD,hY,2142965738,bL,V,1764830596,444613237,3696298455,bH,bN,bM,cq,cj,bS,cD,2],p [bp,o,bg,fc,i,e,r,h,c,bk,bE,f,ci,b,l,bK,be] [-18400786680,80416992680,4030620800,787371303,8000,7446035140,85833830000,177982009995,4779422560,2846406480,984767680,28295135640,hU,38933913120,25196774120,33582847190,80],p [bp,w,o,bg,hA,i,r,h,c,bk,bE,f,b,l,b7,b6,be] [cY,365544484,lf,bL,cj,V,hG,3003338780,bH,bN,bM,cq,bS,cD,i6,1561375844,2],p [bp,w,o,bg,cK,i,e,r,h,c,bk,bE,f,ci,b,l,be] [-5060216337,9287482854,22741071508,1108420720,jo,2200,16918481726,9464279462,49806350715,1314341204,782761782,270811112,7781162301,d9,10706826108,6929112883,22],p [bp,o,bg,fd,lO,i,r,h,c,bk,bE,f,b,l,bK,b6,be] [-9200393340,24461070280,2015310400,233003563,hU,4000,47576986260,69386918120,2389711280,1423203240,492383840,14147567820,19466956560,12598387060,11970960940,19898121520,40],p [bp,w,o,bg,fe,i,e,r,h,c,bk,bE,f,ci,b,l,be] [-5060216337,9287482854,22741071508,1108420720,jo,2200,16918481726,9464279462,49806350715,1314341204,782761782,270811112,7781162301,d9,10706826108,6929112883,22],p [bp,o,bg,fg,i,r,h,c,bk,bE,f,ci,b,l,bK,b6,be] [-115004916750,290015952440,25191380000,787371303,50000,630945993860,812202253200,29871391000,17790040500,6154798000,176844597750,2205368932,243336957000,157479838250,207924366680,280221371120,500],p [bp,w,o,bg,e7,i,e,r,h,c,bk,bE,f,b,l,b7,be] [cY,fD,1865781868,bL,cj,V,1210462856,hm,4112074260,bH,bN,bM,cq,bS,cD,g9,2],p [bp,o,bg,fh,i,r,h,c,bk,bE,f,ci,b,l,bK,b6,be] [-239210226840,635987827280,52398070400,787371303,104000,1304808902720,1711427083140,62132493280,37003284240,12801979840,367836763320,4965105604,506140870560,327558063560,428703300440,517351159520,1040],p [bp,bg,fc,g,i,r,h,c,bk,bE,f,b,l,b7,b6,ht,be] [cY,bL,cj,2054605124,V,3280538650,2800660132,bH,bN,bM,cq,bS,cD,g9,3995380844,jB,2],p [bp,bg,fd,g,i,r,h,c,bk,bE,f,b,l,b7,b6,ht,be] [cY,bL,cj,945869644,V,2726170910,2246292392,bH,bN,bM,cq,bS,cD,g9,gd,1865781868,2],p [bp,bg,fe,g,i,eD,r,h,c,bk,bE,f,b,l,b6,ht,be] [cY,bL,cj,1223053514,V,i6,2171803170,2800660132,bH,bN,bM,cq,bS,cD,gd,jB,2],p [bp,bg,fg,g,i,r,h,c,bk,bE,f,b,l,b7,b6,ht,be] [-2760118002,dN,cj,5675217864,b4,16357025460,14032122092,es,dM,dI,hb,e0,gf,iS,20646078624,11194691208,12],p [bp,bg,fh,g,i,r,h,c,bk,bE,f,b,l,b7,b6,ht,be] [-5520236004,iV,cj,13567906688,2400,34931521880,28064244184,1433826768,853921944,295430304,hl,11680173936,7559032236,iS,41292157248,24606853376,24],p [bp,oN,eZ,bg,g,q,i,h,c,oO,bk,bE,di,ci,b,bc,be] [-33622252295,142571308290,258075982800,7557414000,86453677170,5809427850,15000,116060342410,8961417300,349671794730,5337012150,1846439400,175844546,1815112206,73001087100,106106758650,150],p [bp,o,bg,fc,i,e,r,h,c,bk,bE,f,cg,b,l,bK,be] [-13800590010,57099102740,3022965600,jV,6000,764063700,70802656040,126657518735,3584566920,2134804860,738575760,21221351730,hU,29200434840,18897580590,27597366720,60],p [bp,w,o,bg,cK,i,e,r,h,c,bk,bE,f,cg,b,l,be] [-4600196670,9199122240,21429657380,hC,194028709,2000,17648305960,8603890420,45694276455,gO,hj,h1,7073783910,d9,9733478280,6299193530,20],p [bp,o,bg,fd,i,r,h,c,bk,bE,f,cg,b,l,bK,b6,be] [-13800590010,36691605420,3022965600,jV,6000,81006404700,96046272755,3584566920,2134804860,738575760,21221351730,hU,29200434840,18897580590,27597366720,29847182280,60],p [bp,w,o,bg,fe,i,e,r,h,c,bk,bE,f,cg,b,l,be] [-4600196670,9199122240,21429657380,hC,194028709,2000,17648305960,8603890420,45694276455,gO,hj,h1,7073783910,d9,9733478280,6299193530,20],p [bp,o,bg,fg,i,r,h,c,bk,bE,f,cg,b,l,bK,b6,be] [-87403736730,222176419000,19145448800,jV,38000,513040563100,604041498840,22702257160,13520430780,4677646480,134401894290,2205368932,184936087320,119684677070,174783322560,209439651760,380],p [bp,o,bg,fh,i,r,h,c,bk,bE,f,cg,b,l,bK,b6,be] [-184007866800,489221405600,40306208000,jV,80000,0xfb7a1b3a20,1284018219620,47794225600,28464064800,9847676800,282951356400,4965105604,389339131200,251967741200,367964889600,397962430400,800],p [bp,oN,eZ,bg,g,q,i,h,c,oO,bk,bE,cg,b,bc,o4,be] [cY,1940287090,gd,bL,1223053514,dq,V,1553332717,bH,4943641870,bN,bM,cj,bS,hG,202678648,2],p [bp,b0,o,bg,i,e,r,h,c,bk,bE,d5,gJ,rw,b,rx,be] [-839846125,574482579,4493823180,bL,V,6695598414,285906463,6760230411,bH,bN,bM,cy,g9,144288058,bS,410570352,2],p [dh,ry,o,bg,g,i,eD,r,h,c,bk,bE,gD,d5,b,b6,be] [eT,3589019368,2223308376,ec,952585986,bd,h2,545237881,5318581564,ef,e9,em,1221109187,fw,g1,2435409456,4]]
@[reducible] def c18:List FQ.C:=[p [bp,dh,b0,w,o,bg,i,eD,e,r,h,c,bk,bE,rz,b,be] [-293709345,cy,cD,1307969642,jh,bL,V,cy,3080106076,563090333,4076752325,bH,bN,bM,dq,bS,2],p [bp,dh,b0,w,eC,o,bg,e,r,h,c,cn,bE,gE,fI,b,be] [-7358860432,1098105462,15794677419,38052748676,1098105462,49298746896,2418372480,86753388272,9119521221,100145308545,2867653536,4800,590860608,1707843888,dq,23360347872,48],p [f8,b0,w,bg,i,r,h,c,dr,fJ,f,fI,b,l,b7,f7,be] [-2917987337,815783911,8691471490,ct,bs,102279995,5060006257,cQ,cs,cz,1638971906,cy,eN,2737077368,lc,lc,6],p [f8,w,o,bg,i,e,r,h,c,dr,fJ,f,fa,b,l,b7,be] [cY,fD,jB,bL,V,2873566076,306021302,4527850065,bH,bN,bM,cq,cj,bS,cD,g9,2],p [f8,b0,w,o,bg,q,i,r,bf,h,c,dr,fJ,cW,b,b7,be] [cY,780687922,365544484,lf,bL,dq,V,634068860,146619062,3091067027,bH,bN,bM,cj,bS,i6,2],p [f8,w,ds,o,bg,i,e,r,h,c,dr,fJ,f,fi,b,l,be] [cY,fD,hY,2142965738,bL,V,1764830596,444613237,3696298455,bH,bN,bM,cq,cj,bS,cD,2],p [f8,b0,w,b3,bg,q,i,bf,h,c,dr,fJ,fI,ci,b,b7,be] [-33622252295,59253841770,69657661162,69910638098,7557414000,1589158746,15000,80201428436,174434961450,8961417300,5337012150,1846439400,175844546,1815112206,73001087100,145208976480,150],p [f8,b0,w,b3,o,bg,q,i,bf,h,c,dr,fJ,cg,b,b7,be] [cY,hm,fD,394965500,202678648,bL,dq,V,700986802,2616400407,bH,bN,bM,cj,bS,1940287090,2],p [f8,dh,b0,w,o,bg,i,eD,e,r,h,c,dr,fJ,d5,b,be] [-897254842,eT,1221109187,1415324195,5812327744,ec,bd,h2,8600171849,545237881,10128710119,ef,e9,em,fw,g1,4],p [dh,b0,w,eC,o,bg,i,e,r,h,c,oP,dr,lD,d5,b,be] [eT,822421751,1415324195,h2,5812327744,ec,bd,8068588601,943925317,9730022683,ef,em,e9,897254842,fw,g1,4],p [b0,w,eC,o,bg,q,i,eD,e,h,c,oP,dr,lD,di,b,be] [918063906,5254391502,802714178,lc,ct,cZ,bs,28837432,12091091828,12699918946,cQ,cz,cs,1102875131,cy,eN,6],p [it,x,z,b3,br,lP,g,d,j,cn,ca,f,cN,cV,b,bT,M] [cz,fo,eR,fC,ct,114373055,hV,bs,cF,8315074348,cs,cZ,gm,cQ,fX,eO,6],p [bp,x,z,b3,br,g,d,j,cn,dB,ca,f,cN,cV,b,bT,M] [fl,fo,eR,fC,ct,hV,bs,cF,8315074348,cz,cs,cZ,gm,cQ,fX,eO,6],p [bp,bF,x,z,b3,br,g,d,j,dB,ca,f9,f,cN,b,bT,M] [fl,-358456692,fo,eR,fC,ct,hV,bs,cF,cz,cs,8315074348,cZ,gm,fX,eO,6],p [bp,hu,x,z,b3,br,g,d,j,dB,ca,db,f,cN,b,bT,M] [fl,-8195588784,fo,eR,fC,ct,hV,bs,cF,cz,cs,bH,cZ,gm,fX,eO,6],p [bp,x,z,b3,br,g,d,j,dB,ca,f,oS,lE,cN,b,bT,M] [fl,fo,eR,fC,ct,hV,bs,cF,cz,cs,cZ,7956617656,cQ,gm,fX,eO,6],p [z,b3,g,d,b1,j,cn,ca,rJ,f,oT,cV,b,dD,bT,oH,M] [1742604314,386994662,3146269486,V,bL,cy,810512114,bN,92766607,dq,bM,bH,645494296,1742610314,872844044,327853532,2],p [bx,x,z,dA,g,q,d,r,h,c,j,bu,rV,oX,iv,b,M] [1577375646,548507391,2538691400,gZ,2578781078,dT,cx,655707064,1705569946,fp,d9,fl,eI,eG,eQ,911514351,3],p [hx,bx,q2,x,z,br,bh,q,d,e,c,j,fK,dr,t2,bc,M] [-1517555779,6309502584,18039189448,9550648756,8488504692,dN,3710561788,jR,b4,26045021092,es,jF,dM,dI,20783461500,hl,12],p [hx,bx,t3,q2,br,g,q,d,h,c,j,fK,dr,b,b6,bc,M] [145017735,1051583764,fo,hG,bL,2387225768,dq,V,1414750782,bH,cy,bN,bM,bS,gd,hG,2],p [lI,bx,x,z,br,g,q,d,h,c,j,gE,fL,ta,b,bc,M] [fl,3154751292,fo,5077382800,ct,9616231848,cZ,bs,4722554020,cQ,cF,cz,cs,gm,fX,hb,6],p [lI,bx,te,x,b3,br,g,d,h,c,j,o5,fG,gE,fL,b,M] [fl,3154751292,gm,fo,5077382800,ct,4538849048,bs,eR,cQ,cF,833112454,cZ,cz,cs,fX,6]]
@[reducible] def c19:List FQ.C:=[p [fk,iH,cO,x,D,J,g,q,d,b2,e,j,bj,gs,bU,b,B,N] [dl,dk,gU,gN,e2,dv,gQ,dt,dn,et,ei,da,hO,1364772681,er,gR,ek,30],p [fk,cO,x,D,J,g,q,d,b2,e,j,bj,bl,gs,bU,b,B,N] [dl,gU,gN,e2,dv,gQ,dt,dn,et,ei,da,hO,dk,2773308201,er,gR,ek,30],p [I,cO,x,D,J,g,q,d,b2,e,j,bj,cf,bl,bU,b,B,N] [fu,gU,gN,e2,dv,gQ,dt,dn,et,ei,da,hO,dl,dk,er,gR,ek,30],p [I,bF,cO,x,D,J,g,q,d,b2,e,j,cf,bl,d1,b,B,N] [fu,lU,gU,gN,e2,dv,gQ,dt,dn,et,ei,da,dl,dk,hO,gR,ek,30],p [I,e3,cO,x,D,J,g,q,d,b2,e,j,cf,bl,db,b,B,N] [fu,-18599511122,gU,gN,e2,dv,gQ,dt,dn,et,ei,da,dl,dk,fs,gR,ek,30],p [I,cO,x,D,J,g,q,d,b2,e,j,cf,bl,gu,gv,b,B,N] [fu,gU,gN,e2,dv,gQ,dt,dn,et,ei,da,dl,dk,hN,er,gR,ek,30],p [bi,fE,w,D,b3,J,g,q,d,bl,cM,i9,bU,b,dD,B,eu,N] [bC,120436853,1024906907,bC,676495763,bZ,1364437795,cd,bP,bW,161306897,bY,cb,d0,528209678,1221974843,lp,1],p [bi,fE,w,D,b3,J,g,q,d,cB,bl,lY,bU,b,dD,B,eu,N] [bC,120436853,1024906907,bC,676495763,bZ,1364437795,cd,bP,bY,bW,145559357,cb,d0,528209678,1221974843,lp,1],p [bi,fE,w,D,b3,J,bh,q,d,cf,bl,dP,bU,b,dD,B,eu,N] [bC,120436853,1024906907,bC,676495763,bZ,1364437795,cd,bP,bY,bW,145559357,cb,1814149644,528209678,1221974843,lp,1],p [x,z,b3,g,d,b1,c,j,bj,d2,ia,f,bu,dc,b,o0,B,N] [fq,236745243,ck,45629358,bP,bZ,cb,bC,1374840417,bW,bY,cd,dX,fy,ft,fy,1607006171,1],p [x,z,b3,g,d,c,j,bj,cS,eX,ib,f,bu,dc,b,o2,B,N] [fq,236745243,ck,45629358,bP,cb,bC,1374840417,bW,bZ,bY,cd,dX,fy,ft,fy,1607006171,1],p [bb,x,z,b3,g,d,c,j,cS,eX,f,bu,dz,dc,b,ho,B,N] [hf,fq,236745243,ck,45629358,bP,cb,bC,bW,bZ,cd,dX,bY,fy,ft,fy,1607006171,1],p [bb,gy,w,dA,d,c,j,o5,eY,fF,ev,dz,bv,b,b6,cX,B,N] [1104144294,907530254,172473512,1114146458,V,bX,fv,2235328088,101485115,bR,bO,bQ,gY,ch,3286030292,2438298318,1524890283,2],p [bb,eZ,x,w,q,d,c,j,bu,fF,ev,dz,dc,b,ho,bc,B,N] [hf,724484725,fq,191115885,cd,bP,cb,bC,dX,bZ,bW,bY,fy,ft,fy,bD,hF,1],p [cL,t,x,D,lw,e5,bh,d,b1,e,c,j,bj,bl,ob,f,B,N] [5218836425,-24953906570,2536056430,9503975138,hW,15449931432,14548021636,4200,2342848452,8819346702,1002223698,1169667744,26720782966,1971949728,220465560,1704949932,42101027544,42],p [dE,bb,t,od,J,g,q,d,c,j,d2,bq,b,oe,b6,bc,B,N] [-89860893,1772549085,gn,1980520397,bZ,1202857080,cd,bP,cb,bC,bW,bY,d0,gn,jd,bD,hF,1],p [dE,t,x,J,g,q,d,c,j,bj,og,d2,bq,b,b6,bc,B,N] [1081911467,lT,jM,fB,4106489212,405940460,1000,fs,dL,6040753914,l5,fx,fz,536077696,1448355844,e2,13702609280,10],p [dE,bb,im,eZ,t,qR,J,g,q,d,c,j,d2,bq,b,bc,B,N] [-89860893,1772549085,gn,jd,gn,1980520397,bZ,1202857080,cd,bP,cb,bC,bW,bY,d0,bD,hF,1],p [dE,t,x,b3,J,g,d,c,j,bj,fG,eY,d2,bq,b,bT,B,N] [1081911467,lT,jM,1448355844,fB,4106489212,1000,fs,dL,6040753914,405940460,l5,fx,fz,536077696,6152078746,13702609280,10],p [ol,t,x,D,e5,g,bh,d,b1,e,c,j,bj,bJ,A,f,B,N] [fu,iJ,iZ,lb,iP,hW,lm,dn,dv,jr,er,da,hN,dk,dl,dt,jC,30],p [ey,t,D,e5,J,bh,q,d,b2,c,j,bj,cT,cS,qS,bc,B,N] [933681785,-5033505822,613463784,3305137858,446256848,3012580924,324752368,800,1114904180,190899752,hQ,5650434468,41993440,375609472,681526114,4239956320,8338475680,8],p [ey,bb,t,x,b3,e5,J,g,q,d,c,j,cT,cS,qT,bc,B,N] [170531587,730494432,-738897078,321053240,2677206336,738897078,223128424,2691527684,162376184,bd,95449876,hD,20996720,187804736,2622329998,362967500,2119816636,4],p [ey,t,x,b3,J,g,d,c,j,bj,fG,eY,cT,cS,b,bT,B,N] [1081911467,lT,jM,1448355844,fB,4106489212,1000,fs,dL,6040753914,405940460,l5,fz,fx,536077696,6152078746,13702609280,10],p [cI,bb,t,b8,bi,D,d,b1,b2,c,cJ,cB,bv,om,b,b6,B,N] [-26221175934,137735908146,162870758262,57766808961,313796835,16411277368,7800,4351004268,3624404393,1861272582,3662192352,409436040,1858443261,4267437456,35077524222,118470370988,39507530283,78]]
@[reducible] def c20:List FQ.C:=[p [cI,bb,t,b8,bi,w,D,d,b1,e,c,cJ,cB,oo,b,B,bw,N] [-436678071,2247781885,2077963508,891090393,dO,2410002766,ck,cx,fZ,922399431,i3,fU,eJ,gP,1349135547,3136144695,755324251,3],p [cI,bb,t,w,e6,d,b1,e,c,cJ,cB,f,ez,d3,b,l,qU,N] [-66605588400,354418126530,168927981060,329752651222,56309537020,dn,dv,326583776592,er,dk,dl,11400651885,48708682430,6390976161,13491355470,10182830505,11946475362,30],p [cI,bb,t,op,D,q,d,b1,bf,c,cJ,cB,ez,d3,b,B,bw,N] [-21719111423,109855897667,-6076023410,5782709458,117577763727,8971284166,22100,12327845426,184763686742,5273605649,10376211664,1160068780,109641886247,185985407,99386318629,83543892594,38736255092,221],p [cI,bb,t,b8,d,b1,b2,c,gB,cJ,cB,f,dF,b,l,b6,B,N] [-2749284636,14338180084,17348585148,6745963994,b4,gp,1218352914,h5,3068898903,hg,hh,4560260754,hM,he,4073132202,27161829567,25587679531,12],p [cI,bb,t,b8,z,d,b1,e,c,cJ,cB,f,dd,de,b,l,B,N] [-736706426,hX,gk,g3,jU,V,bR,fV,bX,bO,bQ,bD,eW,dp,ch,ck,g6,2],p [cI,bb,t,b8,w,z,d,b1,e,c,cJ,cB,f,dd,de,b,l,N] [-736706426,hX,gk,g3,g6,2520551320,V,bR,fV,bX,bO,bQ,bD,eW,dp,ch,ck,2],p [bb,t,b8,bi,w,D,b3,J,d,c,bl,eA,dP,bv,b,B,bw,N] [21280748142,21126357374,7727316313,318612969,7280892718,3287570569,1991338485,1004077908,1800,429524442,845121312,94485240,4081454082,182673207,8094813282,15705401387,4641683116,18],p [bb,t,w,J,d,e,c,bl,eA,f,dP,ez,d3,b,l,B,bw,N] [7169090042,1928328580,g7,dx,bs,9105696470,dW,dm,dw,ee,1374642318,1092851620,dO,dK,eL,6035862328,3982158454,6],p [bb,t,b8,z,J,d,c,bl,eA,f,df,dP,dF,b,l,B,bw,N] [14338180084,771885630,814279850,4919444892,gp,b4,h5,hg,hh,4560260754,2356665615,2749284636,hM,he,4073132202,22518780628,4793371443,12],p [bb,t,b8,w,z,J,d,e,c,bl,eA,f,dP,dd,de,b,l,N] [hX,gk,g3,g6,2520551320,bR,V,fV,bX,bO,bQ,bD,i4,eW,dp,ch,ck,2],p [bb,t,b8,z,J,d,e,c,bl,eA,f,dP,dd,de,b,l,B,N] [hX,gk,g3,jU,bR,V,fV,bX,bO,bQ,bD,i4,eW,dp,ch,ck,g6,2],p [bb,t,b8,bi,w,D,b3,J,d,c,cf,bl,f4,bv,b,B,bw,N] [21280748142,21126357374,7727316313,318612969,7280892718,3287570569,1991338485,1004077908,1800,429524442,94485240,845121312,4081454082,182673207,8094813282,15705401387,4641683116,18],p [bb,t,w,J,d,e,c,cf,bl,f,f4,ez,d3,b,l,B,bw,N] [7169090042,1928328580,g7,dx,bs,9105696470,dW,dw,dm,ee,1374642318,1092851620,dO,dK,eL,6035862328,3982158454,6],p [bb,t,b8,z,J,d,c,cf,bl,f,df,f4,dF,b,l,B,bw,N] [14338180084,771885630,814279850,4919444892,gp,b4,h5,hh,hg,4560260754,2356665615,2749284636,hM,he,4073132202,22518780628,4793371443,12],p [bb,t,b8,z,J,d,e,c,cf,bl,f,f4,dd,de,b,l,B,N] [hX,gk,g3,jU,bR,V,fV,bX,bQ,bO,bD,i4,eW,dp,ch,ck,g6,2],p [cm,t,bF,x,D,e5,J,g,bh,d,e,j,bJ,A,f,ot,B,N] [-18838135812,iJ,lU,iZ,lb,iP,dv,hW,lm,dn,jr,da,dk,dl,dt,fu,jC,30],p [ou,cm,t,bF,x,D,e5,g,bh,d,b1,e,j,bJ,A,f,B,N] [fu,-18838135812,iJ,lU,iZ,lb,iP,hW,lm,dn,dv,jr,da,dk,dl,dt,jC,30],p [cm,t,bF,b8,bi,J,d,bJ,A,cU,f5,bv,io,dH,b6,bc,qY,N] [1915387487020,1981977813312,-19376324828,619368599535,16575160417,45295070072,81200,38124361408,4262334160,320711074530,369411259294,21459370858,52875118080,365166021388,1404152544424,508311816288,15420954891,812],p [cm,t,bF,b8,fH,J,d,bJ,A,cU,f5,bv,io,b,b6,bc,B,N] [6703998452,6843577167,-71587407,2141946229,1193021961,fZ,cx,fU,eJ,1105059639,1444653417,dO,212408646,2542157508,5187755706,1869470709,106444658,3],p [cm,t,bF,b8,bi,J,g,d,bJ,A,cU,f5,bv,dH,b6,bc,B,N] [3147678504,2863115610,gM,908743018,fv,bR,455721237,V,bO,bQ,453494898,1246313806,gY,ch,3458503804,1317116688,448578476,2],p [cm,t,bF,b8,fH,qZ,J,d,bJ,A,cU,f5,bv,b,b6,bc,B,N] [8451795164,7314894954,-143174814,2336813203,3129474183,106204323,dx,bs,dm,dw,1148076048,3951350064,60891069,5827745277,10375511412,3951350064,1628946956,6],p [cm,t,bF,b8,bi,oy,oz,J,d,bJ,A,f5,dH,b6,bc,B,oA,N] [860320868,415709489,-23862469,124826947,41228648,689272756,cd,bZ,bP,bW,bY,677586163,d0,jd,bD,526619170,13379416,1],p [cm,t,bF,b8,bi,fH,oy,J,d,bJ,A,f5,bv,b,b6,bc,B,N] [1938358776,1049136018,gM,304083154,fv,1370277131,1813979592,bR,V,bO,bQ,1246313806,gY,2269700829,3458503804,1317116688,1053238340,2],p [cm,t,bF,b8,bi,lz,oz,J,d,bJ,A,cU,f5,b,b6,bc,B,N] [44802590644,32741439030,-1002223698,10716273473,592618611,577049133,1704949932,2342848452,4200,1971949728,220465560,4959394728,30736588056,18887897658,72628579884,31921825278,15505478836,42]]
@[reducible] def c21:List FQ.C:=[p [cm,t,bF,bi,w,z,J,d,bJ,A,cU,oC,df,bv,b,b6,bT,N] [17555878556,684432780,-238624690,177007205,826432613,1392079692,fB,1000,fx,fz,2267474490,8957798084,2726229054,101485115,hZ,15074006715,6585583440,10],p [cm,t,bF,b8,J,d,bJ,A,cU,f5,f,d3,b,l,lA,b6,bw,N] [7880088950,4257276149,-95449876,686825515,223128424,bd,187804736,20996720,916428212,4794218197,1520086918,dp,1798847396,1357710734,1639814964,5270542460,411616287,4],p [cm,t,bF,w,J,e6,d,e,bJ,A,cU,f,d3,b,l,B,r4,N] [117900750820,56309327020,-238624690,77445095454,fB,35006073150,1000,60152576434,fx,fz,22201862800,jK,2130325387,hZ,jI,48708682430,3982158454,10],p [cm,t,bF,f6,oD,w,J,d,bJ,A,cU,f,ez,b,l,b6,B,N] [2570038108,-299609980,-143174814,4260650774,hM,704939108,dx,bs,dm,dw,i0,ee,jM,dK,eL,5709531510,299483980,6],p [cm,im,eZ,t,bF,w,J,q,d,bJ,A,cU,d3,b,bc,B,bw,N] [3512957614,546425810,-5645699855,964164290,-71587407,683435413,fZ,gP,cx,fU,eJ,687321159,41773848,1349135547,ee,4110782784,2537505037,3],p [cm,t,bF,b8,r6,J,g,d,b2,bJ,A,f,dF,dH,l,b6,B,N] [1120067460,1058574434,gM,513375191,1832856424,bR,1709313821,V,203058819,bO,bQ,bD,bC,ch,ck,4015488444,3341115945,2],p [cm,t,bF,b8,z,J,d,e,bJ,A,cU,f,dd,de,b,l,B,N] [3827264116,gk,gM,g3,jU,bR,V,fV,bO,bQ,i4,bD,eW,dp,ch,ck,g6,2],p [cm,t,bF,b8,w,z,J,d,e,bJ,A,cU,f,dd,de,b,l,N] [3827264116,gk,gM,g3,g6,2520551320,bR,V,fV,bO,bQ,i4,bD,eW,dp,ch,ck,2],p [e3,t,x,D,e5,J,g,bh,d,e,j,bJ,A,db,f,oF,B,N] [-18599511122,iJ,iZ,lb,iP,dv,hW,lm,dn,jr,da,dk,dl,fs,dt,fu,jC,30],p [ra,e3,t,b8,x,D,e5,g,bh,d,b1,j,bJ,A,db,f,B,N] [7056716721,-40729248872,-37223036334,1221743069,2457665301,16292528808,24595736733,9563790846,19269885639,7200,4016311632,2005144704,3380485248,377940960,572699256,2922771312,72841307014,72],p [e3,t,b8,bi,w,D,J,q,d,b2,bJ,A,oG,db,b,B,bw,N] [15400398629,16552919602,7241220274,584833872,17873606885,5320304213,1171424226,852474966,2100,435270879,985974864,110232780,3056746497,167037283,9443948829,20949425342,3280094711,21],p [t,b8,x,D,e5,J,g,d,j,bJ,A,f,gu,gv,b,B,bw,N] [-2998723150,1975406961,819221767,5430842936,3494101097,1338770544,9611225495,2400,668381568,1126828416,125980320,974257104,649342616,572699256,2985660415,27416754214,4704477814,24],p [bi,fk,iH,w,z,D,b3,J,g,q,d,j,bj,cN,bU,b,cX,W] [1,eH,eV,2577431847,613582331,1,264092679,e8,2855369049,eU,V,55647639,1964455536,1500930612,eS,hn,1236837934,2],p [fk,iH,cO,x,D,J,g,q,d,b2,e,h,j,bj,gs,bU,b,W] [bn,bm,hi,dY,cc,bo,dZ,cp,b4,dy,du,cu,bV,i5,529506987,bG,e1,12],p [fk,cO,x,D,J,g,q,d,b2,e,h,j,bj,bl,gs,bU,b,W] [bn,hi,dY,cc,bo,dZ,cp,b4,dy,du,cu,bV,i5,bm,1069715559,bG,e1,12],p [I,cO,x,D,J,g,q,d,b2,e,h,j,bj,cf,bl,bU,b,W] [fm,hi,dY,cc,bo,dZ,cp,b4,dy,du,cu,bV,i5,bn,bm,bG,e1,12],p [I,bF,cO,x,D,J,g,q,d,b2,e,h,j,cf,bl,d1,b,W] [fm,fP,hi,dY,cc,bo,dZ,cp,b4,dy,du,cu,bV,bn,bm,i5,e1,12],p [I,e3,cO,x,D,J,g,q,d,b2,e,h,j,cf,bl,db,b,W] [fm,-7413394008,hi,dY,cc,bo,dZ,cp,b4,dy,du,cu,bV,bn,bm,bt,e1,12],p [I,cO,x,D,J,g,q,d,b2,e,h,j,cf,bl,gu,gv,b,W] [fm,hi,dY,cc,bo,dZ,cp,b4,dy,du,cu,bV,bn,bm,i1,bG,e1,12],p [bi,fE,w,z,D,b3,J,g,q,d,bl,cM,i9,bU,b,dD,eu,W] [dj,481868736,2310614368,1820328676,dj,2667975392,bA,5485036260,d8,bd,bz,660939999,bB,bt,bI,2074811376,jL,4],p [bi,fE,w,z,D,b3,J,g,q,d,cB,bl,lY,bU,b,dD,eu,W] [dj,481868736,2310614368,1820328676,dj,2667975392,bA,5485036260,d8,bd,bB,bz,581651451,bt,bI,2074811376,jL,4],p [bi,fE,w,z,D,b3,J,g,q,d,cf,bl,dP,bU,b,dD,eu,W] [dj,481868736,2310614368,1820328676,dj,2667975392,bA,5485036260,d8,bd,bB,bz,581651451,bt,bI,2074811376,jL,4],p [x,z,b3,g,d,b1,h,c,j,bj,d2,ia,f,bu,dc,b,o0,W] [fQ,1401861146,cH,235270627,bs,gc,jP,g2,cP,8161117508,g8,gg,g4,eK,h6,fY,h6,6],p [x,z,b3,g,d,c,j,bj,cS,eX,ib,f,bu,dc,b,o2,bT,W] [fQ,jf,3577221896,674156471,bs,g2,cP,8161117508,g8,gc,gg,g4,eK,h6,fY,h6,jP,6]]
@[reducible] def c22:List FQ.C:=[p [bb,x,z,b3,g,d,h,c,j,cS,eX,f,bu,dz,dc,b,ho,W] [3318142032,fQ,1401861146,cH,235270627,bs,jP,g2,cP,g8,gc,g4,eK,gg,h6,fY,h6,6],p [cL,t,x,z,D,lw,bh,q,d,b1,b2,e,c,j,bj,bl,ob,W] [2852303933,-8432278454,7858973212,cu,cc,7723613650,2376288244,cp,b4,bo,5430417222,17388606912,bG,bV,10228272844,bm,bn,12],p [dE,t,ic,ly,w,z,D,J,d,b2,c,j,bj,d2,bq,f,b,W] [475943043,-1125697962,8116494169,2980954845,3592935502,920373495,669351290,jb,cx,456346672,iM,83471460,592324908,j0,19822137,fT,j2,3],p [dE,bb,t,z,J,g,q,d,h,c,j,d2,bq,lB,b,oe,bc,W] [-359060891,7159446376,eM,6910213716,bA,11714460612,d8,bd,2266163864,bt,dj,bz,bB,7949212920,bI,eM,cc,4],p [dE,t,x,z,J,g,q,d,h,c,j,bj,og,d2,bq,b,bc,W] [jO,hB,j9,550843380,bA,2175405108,d8,bd,676321280,bt,dj,jq,2295851908,bz,bB,jp,cc,4],p [dE,t,x,b3,J,g,d,h,c,j,bj,fG,eY,d2,bq,b,bT,W] [jO,hB,j9,550843380,bA,1624561728,bd,iW,bt,dj,jq,d8,2295851908,bz,bB,jp,2451017852,4],p [ol,t,x,D,g,q,d,b1,b2,e,h,c,j,bj,bJ,A,b,W] [fm,iL,dY,cc,dZ,cp,b4,bo,dy,du,cu,bG,bV,i1,bm,bn,e1,12],p [ey,t,x,z,D,J,bh,q,d,b2,e,c,j,bj,cT,cS,rh,W] [2852303933,-16155892104,7858973212,cu,cc,bo,2376288244,cp,b4,13154030872,17388606912,bG,bV,25675500144,bn,bm,15447227300,12],p [ey,bb,t,oJ,J,g,q,d,h,c,j,cT,cS,b,lA,b6,bc,W] [-359060891,7159446376,eM,7949212920,bA,4804246896,d8,bd,iW,bt,dj,bB,bz,bI,eM,6910213716,cc,4],p [ey,t,f6,rj,J,g,q,d,h,c,j,bj,cT,cS,b,b6,bc,W] [158647681,-375232654,375232654,993651615,55864744,1201061724,h9,bP,306791165,34320828,eh,197441636,6607379,45017381,456890414,1727553429,750465308,1],p [ey,t,x,J,g,d,h,c,j,bj,fG,eY,cT,cS,b,b6,bT,W] [jO,hB,j9,bA,1624561728,bd,iW,bt,dj,jq,d8,2295851908,bB,bz,jp,550843380,cc,4],p [ey,im,eZ,t,x,z,J,g,q,d,c,j,bj,cT,cS,b,bc,W] [jO,hB,-676321280,hB,j9,iW,bA,2851726388,d8,bd,bt,dj,jq,bB,bz,jp,cc,4],p [cI,bb,t,b8,z,D,d,b1,b2,c,cJ,cB,bv,om,oK,b,bw,W] [-30912287511,105220055178,164518875623,67567921129,17289306232,17183702200,8400,4692638496,32687189964,2882949552,3781460004,555019836,2337200880,5942014764,87735077157,38378794776,27660369901,84],p [cI,bb,t,b8,bi,w,z,D,d,b1,b2,c,cJ,cB,oo,b,bw,W] [-12214680471,63989535736,66287927572,28760076964,2337200880,14682213364,56867735704,18741836120,8400,4692638496,3587668080,2882949552,3781460004,555019836,3406788756,38378794776,13705675712,84],p [cI,bb,t,b8,g,d,b1,h,c,cJ,cB,iq,bv,rk,b,b6,bc,W] [-4416041073,27164974952,27454177932,8594916244,4654512276,b4,bo,19612564720,bG,bm,bn,eo,bV,848859252,cv,20730641148,7364443800,12],p [cI,bb,t,bi,z,d,b1,e,c,cJ,cB,iq,df,bv,b,rl,bc,W] [-38851993059,158290722608,2188186528,565906168,133807214644,3200,1787671808,78525504916,1098266496,1440556192,211436128,53692914812,34054398012,324456072,14620493248,126412531500,20770329136,32],p [cI,bb,t,bi,rm,g,d,b1,h,c,cJ,cB,iq,bv,b,b6,bc,W] [464500557,2759141320,hR,gq,5482432320,4558096927,bd,bA,3955502576,bt,bz,bB,2454814600,h9,bI,6910213716,jt,4],p [cI,bb,t,b8,bi,z,d,b1,c,eY,cJ,cB,bv,rn,b,b6,bT,W] [-7248860184,31878191108,46047645088,19478464143,565906168,21970617013,3200,1787671808,1098266496,14575933869,1440556192,211436128,324456072,9513350938,14620493248,33311092715,20770329136,32],p [cI,bb,t,bi,z,d,b1,h,c,cJ,cB,ro,df,bv,b,b6,bT,W] [lV,7145087176,hR,gq,924335393,bd,bA,6320626575,bt,bz,bB,3551301064,1096486464,h9,bI,5985878323,jt,4],p [cI,b8,op,d,b1,b2,e,c,bj,cJ,cB,f,ez,oK,b,l,bw,W] [-3949669801,6416492152,1224248080,4400,h0,25636281572,13668970912,hJ,1332927040,gW,h7,hK,6386805116,32688913644,gX,hI,20823629168,44],p [cI,bb,t,z,e6,g,d,b1,c,cJ,cB,iq,f,ez,d3,b,l,W] [cC,7468152532,2628028922,5961678560,1123017366,6531654264,bd,bA,bt,bz,bB,3960460954,cw,948535156,ce,bI,cE,4],p [cI,bb,t,b8,d,b1,b2,c,gB,cJ,cB,f,dF,b,l,b6,B,W] [fO,hH,17437602732,6756988460,b4,bo,1163933448,bG,3096055266,bm,bn,cR,cP,cv,cH,27165554814,5527400158,12],p [cI,bb,t,b8,z,d,b1,e,h,c,cJ,cB,f,dd,de,b,l,W] [-4416041073,23387158088,jE,iY,jA,b4,bo,ln,jZ,bG,bm,bn,cR,eo,bV,cv,cH,12],p [bb,t,b8,bi,z,D,J,g,d,h,c,bl,eA,dP,bv,b,bw,W] [14332659400,15096005392,5623908862,212214813,9446903942,jt,bo,4077606621,b4,679068848,bG,bm,bn,2718322569,fT,cv,2171861516,12]]
@[reducible] def c23:List FQ.C:=[p [bb,t,z,J,e6,d,e,h,c,bl,eA,f,dP,d3,b,l,bw,W] [hH,3923625812,519783860,bo,2254196612,b4,11472830344,907513508,bG,bm,bn,cR,h4,cP,cv,cH,7920921908,12],p [bb,t,b8,z,J,d,c,bl,eA,f,df,dP,dF,b,l,B,bw,W] [hH,514953516,728127572,gj,bo,b4,bG,bm,bn,cR,2432463720,h4,cP,cv,cH,2431344892,4760330616,12],p [bb,t,b8,z,J,d,e,h,c,bl,eA,f,dP,dd,de,b,l,W] [23387158088,jE,iY,jA,bo,b4,ln,jZ,bG,bm,bn,cR,4416041073,eo,bV,cv,cH,12],p [bb,t,b8,bi,z,D,J,g,d,h,c,cf,bl,f4,bv,b,bw,W] [14332659400,15096005392,5623908862,212214813,9446903942,jt,bo,4077606621,b4,679068848,bG,bn,bm,2718322569,fT,cv,2171861516,12],p [bb,t,z,J,e6,d,e,h,c,cf,bl,f,f4,d3,b,l,bw,W] [hH,3923625812,519783860,bo,2254196612,b4,11472830344,907513508,bG,bn,bm,cR,h4,cP,cv,cH,7920921908,12],p [bb,t,b8,z,J,d,c,cf,bl,f,df,f4,dF,b,l,B,bw,W] [hH,514953516,728127572,gj,bo,b4,bG,bn,bm,cR,2432463720,h4,cP,cv,cH,2431344892,4760330616,12],p [bb,t,b8,z,J,d,e,h,c,cf,bl,f,f4,dd,de,b,l,W] [23387158088,jE,iY,jA,bo,b4,ln,jZ,bG,bn,bm,cR,4416041073,eo,bV,cv,cH,12],p [cm,t,bF,x,D,J,g,q,d,b2,e,h,j,bJ,A,ot,b,W] [-7550677320,iL,fP,dY,cc,bo,dZ,cp,b4,dy,du,cu,bV,bm,bn,fm,e1,12],p [ou,cm,t,bF,x,D,g,q,d,b1,b2,e,h,j,bJ,A,b,W] [fm,-7550677320,iL,fP,dY,cc,dZ,cp,b4,bo,dy,du,cu,bV,bm,bn,e1,12],p [cm,t,bF,b8,bi,z,D,J,d,e,bJ,A,cU,bv,rt,b,bw,W] [46169886918,46113995161,-1647399744,17738959979,848859252,21477189284,10385164568,2681507712,4800,40769679144,2160834288,317154192,10873290276,cp,14270026407,21930739872,22957472471,48],p [cm,t,bF,b8,bi,z,D,b3,J,g,d,bJ,A,cU,oC,bv,b,W] [63168712000,63315511996,-1510116432,21571309282,778120981,56267492966,4407172326,15337685584,h0,41692631317,4400,gW,h7,9967182753,18188615948,446127099,gX,44],p [cm,t,bF,z,J,e6,d,e,h,bJ,A,cU,f,d3,b,l,bw,W] [14071685752,3923625812,fP,519783860,bo,2254196612,b4,11472830344,907513508,bm,bn,h4,cR,cP,cv,cH,7920921908,12],p [cm,t,bF,b8,J,d,b2,gB,bJ,A,cU,f,dF,b,l,b6,B,W] [14071685752,17437602732,fP,6756988460,bo,b4,1163933448,3096055266,bm,bn,h4,cR,cP,cv,cH,27165554814,5527400158,12],p [cm,t,bF,b8,z,J,d,e,h,bJ,A,cU,f,dd,de,b,l,W] [22975308152,jE,fP,iY,jA,bo,b4,ln,jZ,bm,bn,4416041073,cR,eo,bV,cv,cH,12],p [e3,t,x,D,J,g,q,d,b2,e,h,j,bJ,A,db,oF,b,W] [-7413394008,iL,dY,cc,bo,dZ,cp,b4,dy,du,cu,bV,bm,bn,bt,fm,e1,12],p [e3,t,b8,x,D,g,q,d,b1,b2,h,j,bJ,A,db,b,bw,W] [-879255184,-2639796278,2080774377,4308730692,6003722464,9410037595,973368216,2400,1340753856,2878396945,9443762337,667771680,1080417144,158577096,274566624,6656639244,4555659266,24],p [e3,t,b8,bi,w,z,D,J,q,d,b2,bJ,A,oG,db,b,bw,W] [62067569368,66936839716,29084533036,2337200880,14682213364,57192191776,21013028624,4692638496,3406788756,8400,1640931648,3781460004,555019836,12214680471,960983184,38378794776,13056763568,84],p [t,x,D,J,g,q,d,b2,e,h,j,bJ,A,gu,gv,b,bw,W] [-1700336258,fQ,cw,gc,2872702993,g4,bs,199405642,4161548754,jf,cP,g8,gg,82530484,g2,fY,2179302005,6],p [bi,it,oR,w,z,D,b3,br,g,q,d,j,cn,cN,cV,b,cX,M] [3,bM,bN,1922919707,1414750785,3,103342609,bL,2998725233,dq,V,55436771,1897415340,1414756770,bH,bS,1311414164,2],p [it,oR,cO,x,z,D,br,g,q,d,e,bf,j,cn,gs,cV,b,M] [ep,eb,cG,ed,ej,cG,eg,5467356337,dJ,500,5787356508,4796634756,dU,jD,189762422,eP,el,5],p [it,cO,x,D,br,g,q,d,b2,e,h,j,cn,ca,gs,cV,b,M] [ep,cG,ed,fS,eg,fr,dJ,500,fW,go,ej,dU,jD,eb,367662827,eP,el,5],p [bp,cO,x,D,br,g,q,d,b2,e,h,j,cn,dB,ca,cV,b,M] [fA,cG,ed,fS,eg,fr,dJ,500,fW,go,ej,dU,jD,ep,eb,eP,el,5],p [bp,bF,cO,x,D,br,g,q,d,b2,e,h,j,dB,ca,f9,b,M] [fA,lS,cG,ed,fS,eg,fr,dJ,500,fW,go,ej,dU,ep,eb,jD,el,5],p [bp,hu,cO,x,D,br,g,q,d,b2,e,h,j,dB,ca,db,b,M] [1656920301,-9377603012,8333526711,6056377557,3536891955,755741400,5791438146,580942785,1500,4796634756,1954803903,10610630865,hY,184643940,533701215,eP,1243731153,15]]
@[reducible] def c24:List FQ.C:=[p [bp,cO,x,D,br,g,q,d,b2,e,h,j,dB,ca,oS,lE,b,M] [fA,cG,ed,fS,eg,fr,dJ,500,fW,go,ej,dU,ep,eb,jz,eP,el,5],p [bi,lF,w,z,D,b3,br,g,q,d,ca,lD,oT,cV,b,dD,eu,M] [cy,260911486,406030828,1731099042,cy,1248446460,bL,2805815644,dq,V,bN,367566921,bM,bH,bS,932098200,jh,2],p [bi,lF,w,z,D,b3,br,g,q,d,co,ca,rM,cV,b,dD,eu,M] [cy,260911486,406030828,1731099042,cy,1248446460,bL,2805815644,dq,V,bM,bN,293709345,bH,bS,932098200,jh,2],p [bi,lF,w,z,D,b3,br,g,q,d,dB,ca,fb,cV,b,dD,eu,M] [cy,260911486,406030828,1731099042,cy,1248446460,bL,2805815644,dq,V,bM,bN,293709345,bH,bS,932098200,jh,2],p [x,z,b3,g,d,b1,c,j,cn,fK,oU,f,bu,dc,b,rO,bT,M] [fR,eR,fC,3013017574,bs,ct,cQ,cF,7956617656,cs,cz,cZ,jl,cG,gV,cG,eO,6],p [x,z,b3,g,d,c,j,cn,fL,iu,oV,f,bu,dc,b,rR,bT,M] [fR,eR,fC,3013017574,bs,cQ,cF,7956617656,cs,ct,cz,cZ,jl,cG,gV,cG,eO,6],p [bx,x,z,b3,g,d,c,j,fL,iu,f,bu,iv,dc,b,oW,bT,M] [3154751292,fR,eR,fC,3013017574,bs,cQ,cF,cs,ct,cZ,jl,cz,cG,gV,cG,eO,6],p [f8,t,x,z,D,lw,bh,q,d,b1,b2,e,c,j,cn,ca,t0,M] [919577399,-2254898681,2387662189,2122126173,cq,2940966694,927640447,dT,cx,eI,1547520290,7218633664,fp,d9,2932421716,eG,eQ,3],p [hx,t,x,z,D,br,bh,q,d,b2,e,c,j,cn,fK,dr,t1,M] [919577399,-5195865375,2387662189,2122126173,cq,eI,927640447,dT,cx,4488486984,7218633664,fp,d9,8814355104,eG,eQ,5881933388,3],p [hx,im,eZ,t,x,z,br,g,q,d,c,j,cn,fK,dr,b,bc,M] [fA,gL,-3009514271,gL,ed,ej,eg,5467356337,dJ,500,eP,dU,jz,eb,ep,el,3536891955,5],p [hx,t,x,b3,br,g,d,h,c,j,fG,eY,cn,fK,dr,b,bT,M] [fA,gL,ed,527362684,eg,fr,500,ej,eP,dU,dJ,cG,jz,eb,ep,el,3009529271,5],p [t4,t,x,D,g,q,d,b1,b2,e,h,c,j,cn,dQ,bk,b,M] [fA,gL,ed,fS,fr,dJ,500,eg,fW,go,ej,eP,dU,jz,eb,ep,el,5],p [cA,bx,t,ix,g,d,b1,c,cr,co,bv,q7,dR,b,lA,b6,bc,M] [-737203537,10326824900,4637620568,11273197090,5048190920,V,bL,bH,bN,bM,cy,144288058,1691934652,bS,4360436698,gd,1148965158,2],p [cA,bx,t,b8,f6,ix,d,b1,c,cr,co,bv,q7,dR,b,b6,bc,M] [-2211610611,10787711020,13912861704,5048190920,2063262666,8578636670,bs,ct,cQ,cs,cz,cF,432864174,10123994876,eN,10323039312,3446895474,6],p [cA,t,bi,D,g,d,b1,b2,bf,c,cn,cr,co,tf,dR,b,tg,M] [-293709345,-4639852658,cy,gd,668685774,V,bL,1254276328,9063200606,bH,8228121552,bN,bM,dq,1470187556,bS,6616508074,2],p [bx,t,b8,fM,hz,d,b1,c,cr,co,bv,io,dR,dH,b6,bc,B,M] [8430466004,9448083927,3010769374,4423221222,6914874297,cx,eI,fp,eG,eQ,d9,jn,5624290734,j6,5161519656,1723447737,75619382,3],p [cA,bx,t,fH,fM,hz,z,d,b1,c,cr,co,bv,io,b,b6,bc,M] [284001449,802975752,dU,3370062786,2610412870,430194521,845967326,bP,50382760,59742782,35580081,12309596,cj,eT,3856736700,874539226,574482579,1],p [cA,t,bi,f6,fM,d,b1,c,cn,cr,co,bv,dR,b,b6,bc,ts,M] [310540984993,-550079349156,53067747584,651171700300,2413648970372,99200,49979697920,59264839744,578573151368,35295440352,12211119232,9604920712,802808739016,482780522688,1706742499584,605670156752,35176028392,992],p [cA,t,bi,f6,fM,d,b1,c,cn,cr,co,qi,dR,dH,b6,bc,oA,M] [17560250093,-38816506848,3360573596,42177080444,119797227968,6200,3123731120,3704052484,45033917012,2205965022,763194952,2401230178,47217847838,30173782668,106671406224,39054999886,1642033602,62],p [cA,bx,fH,f6,tt,fM,hz,z,d,b1,c,cr,co,bv,b,b6,bc,M] [997413861,2103167528,9656617607,dJ,eT,7001522580,2054923184,3023149159,bd,ec,ef,e9,em,fw,11603313263,3858877049,g5,4],p [bx,t,b8,f6,lz,fM,hz,d,b1,c,cr,co,qi,dR,dH,b6,bc,M] [1430360922,3287066234,1680286798,1753794160,d9,fR,2416959824,cx,eI,fp,eG,eQ,dT,3802412971,j6,5161519656,jg,3],p [cA,bx,fH,f6,lz,fM,hz,z,d,b1,c,cr,co,bv,b,b6,bc,M] [997413861,2103167528,9656617607,dJ,eT,7001522580,2054923184,3023149159,bd,ec,ef,e9,em,fw,11603313263,3858877049,g5,4],p [cA,bx,t,bi,gG,z,d,b1,c,cr,co,bv,b,ty,b6,bc,qj,M] [548547840939,2002668523352,574391253492,226003749892,7383172060348,1723168888476,162400,81821602240,97022277968,57782051544,19990783904,69677500720,790358436336,215813264024,0xf958a038a4,452007499784,250666590124,1624],p [cA,bx,t,bi,gG,z,d,b1,c,cr,co,gH,bv,b,b6,bc,qj,M] [92011217223,415569915752,73182236084,48395343924,1140726613692,651171700300,51200,25795973120,30588304384,18217001472,6302513152,215813264024,4957378432,249177043968,229727654324,312603951872,39160908212,512]]
@[reducible] def c25:List FQ.C:=[p [cA,bx,t,tE,z,d,b1,e,c,cr,co,gH,df,bv,b,iA,bc,M] [-57012010575,213505077440,1549180760,577152232,188908972036,3200,1612248320,133852762372,1911769024,1138562592,393907072,67933090916,48395343924,309836152,15573565248,203953105212,19537746992,32],p [cA,bx,t,bi,gG,g,d,b1,h,c,cr,co,gH,bv,b,b6,bc,M] [489379188,2634750776,h2,eT,5546536120,4397003549,bd,ec,5393223504,ef,e9,em,2297930316,fw,g1,6882026208,g5,4],p [cA,bx,t,bi,tM,lJ,w,d,b1,c,cr,co,df,bv,b,b6,bT,M] [-897254842,7071979672,h2,eT,5313907636,3407237540,1149532571,bd,ec,ef,e9,em,1109307224,fw,g1,5732493637,g5,4],p [cA,bx,t,bi,lJ,gG,g,d,b1,h,c,cr,co,bv,b,b6,bT,M] [489379188,2634750776,h2,eT,2297930316,5546536120,4397003549,bd,ec,3095293188,ef,e9,em,fw,g1,6882026208,g5,4],p [cA,bx,t,oD,ix,d,b1,c,cr,co,f,ez,dR,b,l,b6,iA,M] [-451788707,3438809532,1193612884,cy,6410346216,V,bL,bH,bN,bM,cq,1193612884,3801976550,bS,cD,2247400220,1075811640,2],p [cA,bx,ix,gG,g,d,b1,b2,c,cr,co,f,d3,dR,b,l,b6,M] [145017735,1051583764,1720772084,2420149608,1223053514,V,bL,g9,bH,bN,bM,cq,cj,1414750782,bS,cD,gd,2],p [cA,bx,t,z,e6,g,d,b1,c,cr,co,gH,f,ez,d3,b,l,M] [cY,3748917242,1348666739,3149544784,780014549,3789661658,V,bL,bH,bN,bM,1931871911,cq,291468320,cj,bS,cD,2],p [cA,bx,t,gG,g,d,b1,b2,c,cr,co,f,tV,dF,dH,l,b6,M] [3588289355,305496568,-4053586772,29073786764,28889216992,1600,806124160,612054604,955884512,569281296,196953536,5659027128,1224061208,jo,7786782624,5039354824,33187107960,16],p [cA,bx,t,b8,z,d,b1,e,h,c,cr,co,f,dd,de,b,l,M] [-737203537,3939316608,l2,ji,jT,V,bL,j5,ja,bH,bN,bM,cq,hm,cy,bS,cD,2],p [bx,t,b8,z,D,br,d,b2,c,ca,ff,fb,bv,tW,dR,b,bw,M] [30325832530,56983907415,24591038749,11041223904,5361837404,1410717280,2800,15307945608,1672797896,996242268,344668688,10320849518,776114836,2020032812,37236899973,13626869592,7942780537,28],p [bx,t,b8,bi,z,D,br,d,b2,c,ca,ff,tX,fb,dR,b,bw,M] [28608251112,35762934038,16250219002,1164172254,40455085450,8818870942,2116075920,4200,5333024280,2509196844,1494363402,517003032,1626639798,6167896245,6669072228,20440304388,5746829698,42],p [bx,t,b8,bi,z,br,d,h,c,ca,ff,gH,fb,bv,b,b6,bc,M] [18997324568,17436983232,5546536120,jn,3448597713,dN,b4,18277608919,es,dM,dI,6893790948,2691764526,dT,e0,17197480911,7326655122,12],p [bx,t,bi,z,br,d,e,c,ca,ff,gH,df,fb,bv,b,lx,bT,M] [177721639056,2126332992,577152232,160628512668,1612248320,3200,105572303004,1911769024,1138562592,393907072,57544350740,39160908212,45036101761,309836152,15573565248,151432252100,19537746992,32],p [tY,bx,t,bi,ly,br,g,d,h,c,eY,ca,ff,bv,b,b6,bT,M] [1553240955,673640920,-1766347068,144288058,13391002556,403062080,8794007098,800,6190586376,477942256,2297930316,284640648,98476768,dq,3893391312,13764052416,4884436748,8],p [bx,t,z,br,e6,d,e,h,c,ca,ff,f,fb,d3,b,l,bw,M] [7383007904,2114128306,194583280,ct,1282576696,bs,5326519256,2767092370,cQ,cs,cz,gZ,1380059001,d9,eN,jg,3863743822,6],p [bx,b8,z,br,g,d,c,gB,ca,ff,f,df,fb,dF,b,l,bw,M] [14766015808,gl,6397205135,dN,1764562797,b4,es,443415503,dM,dI,hb,2668496046,2760118002,cF,e0,gf,4504623858,12],p [bx,t,b8,z,br,d,e,h,c,ca,ff,f,fb,dd,de,b,l,M] [3939316608,l2,ji,jT,bL,V,j5,ja,bH,bN,bM,cq,737203537,hm,cy,bS,cD,2],p [bx,t,b8,bi,z,D,br,g,d,h,c,dB,ca,iB,bv,b,bw,M] [14401463936,15427629032,5690824178,jn,10166443450,g5,dN,4275627363,b4,4810260292,es,dI,dM,2691764526,dT,e0,2009354200,12],p [bx,t,z,br,e6,d,e,h,c,dB,ca,f,iB,d3,b,l,bw,M] [7383007904,2114128306,194583280,ct,1282576696,bs,5326519256,2767092370,cQ,cz,cs,gZ,1380059001,d9,eN,jg,3863743822,6],p [bx,b8,z,br,g,d,c,gB,dB,ca,f,df,iB,dF,b,l,bw,M] [14766015808,gl,6397205135,dN,1764562797,b4,es,443415503,dI,dM,hb,2668496046,2760118002,cF,e0,gf,4504623858,12],p [bx,t,b8,z,br,d,e,h,c,dB,ca,f,iB,dd,de,b,l,M] [3939316608,l2,ji,jT,bL,V,j5,ja,bH,bM,bN,cq,737203537,hm,cy,bS,cD,2],p [gI,t,bF,x,D,br,g,q,d,b2,e,h,j,dQ,bk,tZ,b,M] [-3225438974,gL,lS,ed,fS,eg,fr,dJ,500,fW,go,ej,dU,eb,ep,fA,el,5],p [w0,gI,t,bF,x,D,g,q,d,b1,b2,e,h,j,dQ,bk,b,M] [fA,-3225438974,gL,lS,ed,fS,fr,dJ,500,eg,fW,go,ej,dU,eb,ep,el,5],p [gI,t,bF,b8,bi,z,D,br,g,d,h,dQ,bk,iC,bv,b,bw,M] [13684550552,15427629032,-716913384,5690824178,jn,10166443450,g5,dN,4275627363,b4,4810260292,dM,dI,2691764526,dT,e0,2009354200,12]]
@[reducible] def c26:List FQ.C:=[p [gI,t,bF,z,br,e6,d,e,h,dQ,bk,iC,f,d3,b,l,bw,M] [7024551212,2114128306,-358456692,194583280,ct,1282576696,bs,5326519256,2767092370,cs,cz,1380059001,gZ,d9,eN,jg,3863743822,6],p [gI,bF,b8,z,br,g,d,gB,dQ,bk,iC,f,df,dF,b,l,bw,M] [14049102424,-716913384,gl,6397205135,dN,1764562797,b4,443415503,dM,dI,2760118002,hb,2668496046,cF,e0,gf,4504623858,12],p [gI,t,bF,b8,z,br,d,e,h,dQ,bk,iC,f,dd,de,b,l,M] [3819831044,l2,-119485564,ji,jT,bL,V,j5,ja,bN,bM,737203537,cq,hm,cy,bS,cD,2],p [hu,t,x,D,br,g,q,d,b2,e,h,j,dQ,bk,db,w1,b,M] [-9377603012,-8333526711,6056377557,3536891955,755741400,5791438146,580942785,1500,4796634756,1954803903,10610630865,hY,533701215,184643940,eP,1656920301,1243731153,15],p [hu,t,b8,x,D,g,q,d,b1,b2,h,j,dQ,bk,db,b,bw,M] [-865111584,-1947431250,2158342435,4388059128,5659027128,8875340253,929508456,2400,iV,2763431427,19135351819,665241288,853921944,295430304,477942256,7292114808,4520223402,24],p [hu,t,b8,bi,z,D,br,q,d,bf,h,dQ,bk,w2,db,b,bw,M] [4483071624,5045369246,2130861758,cF,5271124954,1513526350,ct,cZ,bs,296308704,1270299472,cs,cz,881128035,bH,eN,884597002,6],p [t,x,D,br,g,q,d,b2,e,h,j,dQ,bk,lE,cV,b,bw,M] [-783014515,548507391,cq,eI,1379210336,dT,cx,75636124,2158342435,2122126173,d9,eG,eQ,167881730,11346616,911514351,1104613534,3]]
@[reducible] def c27:List FQ.C:=[p [x,D,g,q,d,b1,b2,e,c,j,bj,d2,ia,bu,cl,b,lZ,B,N] [l0,e2,l8,dt,dn,dv,et,ei,er,da,hN,dk,dl,la,hc,li,hc,ek,30],p [x,D,g,q,d,b2,e,c,j,bj,cS,eX,ib,bu,cl,b,o1,B,N] [l0,e2,l8,dt,dn,et,ei,er,da,hN,dk,dv,dl,la,hc,li,hc,ek,30],p [x,D,g,q,d,b2,e,c,j,bj,cS,eX,bu,cl,dz,b,o3,B,N] [l0,e2,l8,dt,dn,et,ei,er,da,hN,dk,dv,la,hc,dl,li,hc,ek,30],p [bb,x,D,dA,g,q,d,bf,c,j,gx,bu,cl,ev,dz,e4,b,B,N] [317445897,i0,gp,1182275295,465360624,gP,cx,910300734,i3,dO,592451431,294201535,fZ,fU,eJ,fZ,lh,2928507489,3],p [ii,f1,x,z,b3,q,d,j,d1,f,bu,dc,gz,bU,o8,b,ho,B,N] [bW,bY,fq,191115885,724484725,22814679,bP,bC,133518378,17779367,dX,465980601,eJ,cb,bZ,ft,316296127,1561376813,1],p [ii,f1,x,b3,dA,g,d,j,d1,gx,f,bu,lv,o9,gz,bU,b,B,N] [bW,bY,fq,136462980,542392387,198452930,bP,bC,133518378,389568815,cd,dX,bZ,bO,eJ,cb,ft,827868541,1],p [x,D,g,q,d,b1,b2,e,h,c,j,bj,d2,ia,bu,cl,b,lZ,W] [jm,cc,2258522778,cp,b4,bo,dy,du,cu,bG,bV,i1,bm,bn,2615162406,gT,jG,gT,12],p [x,D,g,q,d,b2,e,h,c,j,bj,cS,eX,ib,bu,cl,b,o1,W] [jm,cc,2258522778,cp,b4,dy,du,cu,bG,bV,i1,bm,bo,bn,2615162406,gT,jG,gT,12],p [x,D,g,q,d,b2,e,h,c,j,bj,cS,eX,bu,cl,dz,b,o3,W] [jm,cc,2258522778,cp,b4,dy,du,cu,bG,bV,i1,bm,bo,2615162406,gT,bn,jG,gT,12],p [bb,x,D,g,q,d,bf,h,c,j,gx,gD,bu,cl,ev,dz,e4,b,W] [212211440,359060891,446917952,290672332,eU,V,1413335506,613582330,eS,ce,381590537,786756133,202191067,e8,eV,eH,e8,554719937,2],p [ii,f1,x,z,b3,g,d,j,d1,f,bu,dc,gz,bU,o8,b,ho,bT,W] [g8,gg,fQ,jf,3577221896,674156471,bs,cP,865102368,g4,eK,2750882063,118932822,g2,gc,fY,1875485027,jP,6],p [ii,f1,x,g,q,d,h,j,d1,gx,gD,bu,lv,o9,dc,gz,bU,b,W] [bm,bn,jm,3084787848,cp,b4,cu,bV,1730204736,5417968886,cR,319310498,bo,539033385,541383759,237865644,bG,jG,12],p [x,D,g,q,d,b1,b2,e,h,c,j,cn,fK,oU,bu,cl,b,rN,M] [3656715940,jS,3303463392,lg,2000,hC,l9,ju,j4,gO,gl,11706900256,hj,h1,4418454136,cG,6076762340,cG,20],p [x,D,g,q,d,b2,e,h,c,j,cn,fL,iu,oV,bu,cl,b,rQ,M] [3656715940,jS,3303463392,lg,2000,l9,ju,j4,gO,gl,11706900256,hj,hC,h1,4418454136,cG,6076762340,cG,20],p [x,D,g,q,d,b2,e,h,c,j,cn,fL,iu,bu,cl,iv,b,rT,M] [3656715940,jS,3303463392,lg,2000,l9,ju,j4,gO,gl,11706900256,hj,hC,4418454136,cG,h1,6076762340,cG,20],p [bx,x,z,g,q,d,b2,r,h,c,j,gD,bu,cl,oX,iv,hw,b,M] [736378812,fR,3465134480,4458262769,cZ,bs,iV,1418238901,779117866,cQ,cF,gZ,617461426,ct,cs,cz,ct,gV,6],p [q1,iw,x,z,b3,g,d,h,j,f9,f,bu,dc,gz,cV,rX,b,oW,M] [cs,cz,fR,1297866682,gf,66631910,bs,eO,cF,1007026440,cZ,jl,2556269509,221572728,cQ,ct,gV,1827011977,6],p [q1,iw,x,z,dA,g,q,d,r,h,j,f9,bu,lv,dc,gz,cV,b,M] [eG,eQ,548507391,2538691400,gZ,1930247378,dT,cx,7173364,1705569946,d9,503513220,fl,eI,cs,110786364,fp,911514351,3],p [lI,t,lJ,D,e5,br,t7,bh,q,d,c,j,cn,gE,fL,lK,t8,bc,M] [474471805,-2418032138,4183524448,160879016,1680286798,ec,576866324,1413877940,154918076,bd,ef,110873548,2732896748,em,e9,576866324,4509788362,2346876516,4],p [cA,bx,t,z,d,b1,e,c,cr,co,qk,df,bv,tC,lK,b,iA,bc,M] [-8268371287,29942752136,-5105459652,24741406800,800,403062080,10977354384,477942256,284640648,98476768,6214195132,8986834096,jo,577152232,6214195132,3893391312,21278228556,4595860632,8],p [cA,bx,t,bi,z,d,b1,c,cr,co,qk,tD,df,lK,b,b6,iA,bc,M] [-1357490337,5992342224,-2858951194,cF,8688309328,bs,ct,cQ,cs,cz,3025261516,cZ,2138873330,3025261516,eN,1634729984,1905449208,gf,6]]
@[reducible] def c28:List FQ.C:=[p [ie,ig,x,D,g,q,d,b1,b2,e,j,d1,bu,cl,lu,bU,e4,b,B,N] [dk,dl,l0,e2,l8,dt,dn,627407151,et,ei,da,hO,la,3863127069,472426200,er,1046056029,li,ek,30],p [ie,ig,x,D,g,q,d,b2,e,j,d1,bu,cl,f0,bU,e4,o6,b,B,N] [fU,eJ,i0,bD,511096209,gP,cx,866622337,182129357,dO,2027220930,613295043,406666449,89629593,i3,124959345,42386973,lh,4110782784,3],p [ih,f1,x,z,D,g,q,d,bf,j,d1,bu,cl,f0,bU,e4,b,o7,B,N] [fU,eJ,i0,743971742,858355752,742861255,gP,cx,294936879,dO,1258910886,357191695,214588938,729887963,i3,fZ,lh,448180859,4854754526,3],p [ih,f1,x,D,dA,g,q,d,bf,j,d1,gx,bu,cl,qF,bU,e4,b,B,N] [fU,eJ,i0,858355752,1087790055,370875384,gP,cx,1382726934,dO,1258910886,371985871,357191695,214588938,dm,i3,fZ,lh,3022992729,3],p [gy,ie,ig,x,D,g,q,d,b1,b2,e,h,j,d1,cl,lu,bU,e4,b,W] [5230324812,bm,bn,dY,cc,dZ,cp,b4,266770785,dy,du,cu,bV,i5,1484023287,237865644,bG,403606143,e1,12],p [ie,ig,x,D,g,q,d,b2,e,h,j,d1,bu,cl,f0,bU,e4,o6,b,W] [1890730002,277509918,7540278711,10506514312,6837746583,1703394378,4200,11999306012,2588492542,12885228930,1168600440,28561536900,8619526851,5626455081,1333853925,1441474776,1844995077,501324171,11649118677,42],p [ih,f1,x,z,D,g,q,d,bf,h,j,d1,bu,cl,f0,bU,e4,b,o7,W] [eV,eH,359060891,393167850,605495048,407967709,eU,V,315554528,220414480,ce,893862504,255050099,151373762,452025755,eS,e8,554719937,271956231,2],p [ih,f1,x,z,D,dA,g,q,d,b2,h,j,d1,bu,cl,f0,bU,e4,b,W] [g8,gg,fQ,2038970540,957018154,1631737386,2083370117,g4,bs,859466990,1433513836,cP,2681587512,765150297,454121286,bm,g2,gc,fY,6],p [gy,oY,oZ,x,D,g,q,d,b1,b2,e,h,j,f9,cl,lu,cV,hw,b,M] [8836908272,hj,h1,8075170076,jS,7721917528,lg,2000,391591963,l9,ju,j4,gl,12901755896,2039266477,738575760,gO,616063237,1658308204,20],p [oY,oZ,x,D,g,q,d,b2,h,j,f9,gD,bu,cl,f0,cV,hw,b,cX,M] [925082106,320049496,4664431631,5386171192,3061858883,1006967494,2600,7254292696,18391760166,720678062,17004245128,1027363204,5172318159,3160115972,960148488,1553312332,1309951760,7989090133,178598182,26],p [q0,iw,x,z,D,g,q,d,bf,h,j,f9,bu,cl,f0,cV,hw,b,rW,M] [cs,cz,fR,187936112,2095477152,353686108,cZ,bs,2042161110,4056316234,cF,3102503592,912891730,523869288,1031611277,cQ,ct,gV,604650305,6],p [gy,q0,iw,x,z,D,dA,g,q,d,b2,h,j,f9,cl,f0,cV,hw,b,M] [2738675190,320220729,110786364,3014859768,1907635028,1517484868,1813950915,3525597617,348565671,900,1625730860,6272694406,249465483,4653755388,785803932,640441458,537685038,453444840,1365205458,9]]
end _F7_0
private theorem _k0:FQ.allOk 1 _F7_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F7_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F7_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F7_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F7_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F7_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _F7_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _F7_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _F7_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _F7_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 15 _F7_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 16 _F7_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _F7_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 16 _F7_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _F7_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F7_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F7_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F7_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _F7_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 17 _F7_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 17 _F7_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 17 _F7_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 17 _F7_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 17 _F7_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 17 _F7_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 17 _F7_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 17 _F7_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 18 _F7_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 19 _F7_0.c28=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashG128x68p30fd66c929:MixRules62 .psi 128 ⟨1652568929,1202857080,-1729251902,359443572,1010838356,-1370265928,-250794897,0,23862469,5000,27849232,40594046,-552072147,100,55782106,0,5249180⟩ 46951184:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p3:=h.pay.floor;have p4:=h.pay.pos;have p5:=h.q.he.1;have p6:=h.q.he.2;have p7:=h.q.hv.1;have p8:=h.q.hv.2;have p9:=h.q.hc;have n0:=h.q.hL;have n1:=h.q.hi;have n2:=h.q.hr;have n6:=h.limit;have n7:=h.cz;have n8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y1,y5,u4,u9⟩|⟨y1,y5⟩|⟨y1,y5⟩|⟨y1,y5⟩|⟨y1,y5⟩
  ·rcases compatibleZero67x0 (mix) y1 (by decide) with ⟨y0,m3,m6,m8⟩|⟨y0,m3,m6,m8,u2⟩
   ·exact _P fun z=>FQ.f15 _k10 0 y1 ezr erz ue kwz n1 p1 n7 y5 u9 m8 un p9 p4 n8 z
   ·exact _P fun z=>FQ.f15 _k10 1 y1 ezr erz ue kwz n1 p1 y5 u9 un p9 p4 m8 u2 n8 z
  ·rcases h.fix with y0|⟨y0,m3,m6⟩
   ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y6,y3⟩|⟨y6,y3,m4⟩
    ·rcases h.zeros60 with ⟨y9,m0⟩|⟨y9,m0⟩|⟨y9,m0,m7,m5⟩|⟨y9,m0,m7,m5⟩|⟨y9,m0,m7,m5⟩|⟨y9,m0,m7,m5⟩|⟨y9,m0,m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 y9 y0)
     ·exact _P fun z=>FQ.f16 _k11 0 y1 ezr ez p8 n0 n7 p7 p9 y3 y5 ut rb n8 y0 n6 m0 z
     ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,x0⟩|y8|y8|y8
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·exact False.elim (FQ.f3 _k2 0 m0 y8)
      ·exact _P fun z=>FQ.f16 _k11 1 y1 ez m7 erz n0 n7 p7 n2 p9 y3 y5 ut m5 n8 y0 y8 z
      ·exact _P fun z=>FQ.f16 _k11 2 y1 ez erz n0 y8 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
      ·exact _P fun z=>FQ.f16 _k11 3 y1 p8 erz n0 x0 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 re z
      ·exact _P fun z=>FQ.f16 _k11 4 y1 p8 m7 erz n0 y8 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 z
      ·exact _P fun z=>FQ.f16 _k11 5 y1 p8 erz n0 y8 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 re z
      ·exact _P fun z=>FQ.f16 _k11 6 y1 p8 erz n0 y8 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
     ·rcases h.zero66 with y8|y8|y8|y8
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·exact False.elim (FQ.f3 _k2 0 m0 y8)
      ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,x3⟩|y4|y4|y4
       ·exact False.elim (FQ.f1 _k0 0 y4 y0)
       ·exact False.elim (FQ.f3 _k2 0 m0 y4)
       ·rcases h.zero67 with m1|m1|m1|⟨m1,u0⟩|m1|m1|m1
        ·exact False.elim (FQ.f1 _k0 0 m1 y0)
        ·exact False.elim (FQ.f3 _k2 0 m0 m1)
        ·exact _P fun z=>FQ.f16 _k11 7 y1 ezr erz n0 m1 n7 n2 p9 y3 y5 ut m5 n8 y0 y4 y8 z
        ·exact _P fun z=>FQ.f16 _k11 8 y1 ezr erz n0 u0 n7 n2 p9 y3 y5 ut m5 n8 y0 y4 y8 z
        ·exact _P fun z=>FQ.f16 _k11 9 y1 ezr erz n0 m1 n7 n2 p9 y3 y5 ut m5 n8 y0 y4 y8 z
        ·exact _P fun z=>FQ.f16 _k11 10 y1 ezr erz n0 m1 n7 n2 p9 y3 y5 ut m5 n8 y0 y4 y8 z
        ·exact _P fun z=>FQ.f16 _k11 11 y1 ezr erz n0 m1 n7 n2 p9 y3 y5 ut m5 n8 y0 y4 y8 z
       ·exact _P fun z=>FQ.f16 _k11 12 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k11 13 y1 p8 erz n0 x3 y4 n7 n2 p9 y3 y5 ut n8 y0 n6 y8 z
       ·exact _P fun z=>FQ.f16 _k11 14 y1 p8 erz n0 y4 n7 p7 n2 p9 y3 y5 ut m5 n8 y0 y8 z
       ·exact _P fun z=>FQ.f16 _k11 15 y1 p8 erz n0 y4 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 y8 z
       ·exact _P fun z=>FQ.f16 _k11 6 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
      ·exact _P fun z=>FQ.f16 _k11 16 y1 ezr erz n0 n1 p1 n7 p7 un p9 y3 y5 m5 n8 y8 p6 z
     ·exact _P fun z=>FQ.f16 _k11 17 y1 ez p8 m7 erz n0 n7 p7 n2 p9 y3 y5 ut m5 n8 y0 z
     ·rcases h.noGPay with y8|⟨y8,x0⟩|y8
      ·exact False.elim (FQ.f8 _k7 0 y1 y8 h.so p8 h.b0 p7 p5 az hz.hw)
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·rcases h.zero67 with y4|y4|y4|⟨y4,x3⟩|y4|y4|y4
       ·exact False.elim (FQ.f1 _k0 0 y4 y0)
       ·exact False.elim (FQ.f3 _k2 0 m0 y4)
       ·rcases h.zero67plus with m1|m1|m1|m1|⟨m1,u0⟩|m1|m1|m1
        ·exact False.elim (FQ.f1 _k0 0 m1 y0)
        ·exact False.elim (FQ.f3 _k2 0 m0 m1)
        ·exact _P fun z=>FQ.f16 _k11 18 y1 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 m1 z
        ·exact _P fun z=>FQ.f16 _k11 2 y1 ez erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k11 19 y1 ez erz n0 u0 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k11 20 y1 ez erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 z
        ·exact _P fun z=>FQ.f16 _k11 21 y1 ez erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k11 22 y1 ez erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·rcases h.zero67plus with m1|m1|m1|m1|⟨m1,u0⟩|m1|m1|m1
        ·exact False.elim (FQ.f1 _k0 0 m1 y0)
        ·exact False.elim (FQ.f3 _k2 0 m0 m1)
        ·exact _P fun z=>FQ.f16 _k11 23 y1 ezr erz n0 x3 y4 n7 n2 p9 y3 y5 ut n8 y0 m1 re z
        ·exact _P fun z=>FQ.f16 _k11 2 y1 ez erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k12 0 y1 ez p8 erz n0 u0 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k12 1 y1 p8 erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 z
        ·exact _P fun z=>FQ.f16 _k12 2 y1 ez p8 erz n0 m1 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k11 6 y1 p8 erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k12 3 y1 p8 erz n0 y4 n7 p7 n2 p9 y3 y5 ut m5 n8 y0 hz.hw z
       ·rcases h.zero67plus with m1|m1|m1|m1|⟨m1,u0⟩|m1|m1|m1
        ·exact False.elim (FQ.f1 _k0 0 m1 y0)
        ·exact False.elim (FQ.f3 _k2 0 m0 m1)
        ·exact _P fun z=>FQ.f16 _k12 4 y1 ezr erz n0 y4 n7 n2 p9 y3 y5 ut m5 n8 y0 m1 re z
        ·exact _P fun z=>FQ.f16 _k11 2 y1 ez erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k12 0 y1 ez p8 erz n0 u0 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k12 5 y1 p8 erz n0 m1 n7 p7 n2 p9 y3 y5 ut m5 n8 y0 hz.hw z
        ·exact _P fun z=>FQ.f16 _k12 2 y1 ez p8 erz n0 m1 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k11 6 y1 p8 erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·rcases h.zero67plus with m1|m1|m1|m1|⟨m1,u0⟩|m1|m1|m1
        ·exact False.elim (FQ.f1 _k0 0 m1 y0)
        ·exact False.elim (FQ.f3 _k2 0 m0 m1)
        ·exact _P fun z=>FQ.f16 _k12 6 y1 ezr erz n0 y4 n7 n2 p9 y3 y5 ut m5 n8 y0 m1 re z
        ·exact _P fun z=>FQ.f16 _k11 2 y1 ez erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k12 0 y1 ez p8 erz n0 u0 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k12 1 y1 p8 erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 z
        ·exact _P fun z=>FQ.f16 _k12 2 y1 ez p8 erz n0 m1 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k11 6 y1 p8 erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
     ·rcases h.zero67 with y8|y8|y8|⟨y8,x0⟩|y8|y8|y8
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·exact False.elim (FQ.f3 _k2 0 m0 y8)
      ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,x3⟩|y4|y4|y4
       ·exact False.elim (FQ.f1 _k0 0 y4 y0)
       ·exact False.elim (FQ.f3 _k2 0 m0 y4)
       ·exact _P fun z=>FQ.f16 _k12 7 y1 erz n0 y8 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 y4 z
       ·exact _P fun z=>FQ.f16 _k11 2 y1 ez erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k11 3 y1 p8 erz n0 x3 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 re z
       ·exact _P fun z=>FQ.f16 _k12 8 y1 ez erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 z
       ·exact _P fun z=>FQ.f16 _k11 21 y1 ez erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k11 22 y1 ez erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
      ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,x3⟩|y4|y4|y4
       ·exact False.elim (FQ.f1 _k0 0 y4 y0)
       ·exact False.elim (FQ.f3 _k2 0 m0 y4)
       ·exact _P fun z=>FQ.f16 _k12 9 y1 ezr erz n0 x0 p1 n7 p7 n2 un p9 y3 y5 m5 n8 y4 z
       ·exact _P fun z=>FQ.f16 _k11 12 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k12 0 y1 ez p8 erz n0 x3 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k12 10 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 z
       ·exact _P fun z=>FQ.f16 _k12 2 y1 ez p8 erz n0 y4 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k11 6 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
      ·exact _P fun z=>FQ.f16 _k12 11 y1 p8 erz n0 y8 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 z
      ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,x3⟩|y4|y4|y4
       ·exact False.elim (FQ.f1 _k0 0 y4 y0)
       ·exact False.elim (FQ.f3 _k2 0 m0 y4)
       ·exact _P fun z=>FQ.f16 _k12 12 y1 ezr erz n0 y8 n7 n2 p9 y3 y5 ut m5 n8 y0 y4 re z
       ·exact _P fun z=>FQ.f16 _k11 2 y1 ez erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k12 0 y1 ez p8 erz n0 x3 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k12 10 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 z
       ·exact _P fun z=>FQ.f16 _k12 2 y1 ez p8 erz n0 y4 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k11 6 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
      ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,x3⟩|y4|y4|y4
       ·exact False.elim (FQ.f1 _k0 0 y4 y0)
       ·exact False.elim (FQ.f3 _k2 0 m0 y4)
       ·exact _P fun z=>FQ.f16 _k12 13 y1 ezr erz n0 y8 n7 n2 p9 y3 y5 ut m5 n8 y0 y4 re z
       ·exact _P fun z=>FQ.f16 _k11 2 y1 ez erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k12 0 y1 ez p8 erz n0 x3 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k12 10 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 z
       ·exact _P fun z=>FQ.f16 _k12 2 y1 ez p8 erz n0 y4 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k11 6 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
    ·exact _P fun z=>FQ.f15 _k10 2 y1 ez p8 erz n0 p7 n2 p9 y3 y5 m4 ut rb n8 y0 z
   ·rcases h.cash67 with y6|⟨y6,y3⟩
    ·exact False.elim (FQ.f1 _k0 0 y0 y6)
    ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y9,m0⟩|⟨y9,m0,m7⟩
     ·rcases splitGap53 h.modT (by decide) (66) with y8|y8
      ·exact _P fun z=>FQ.f16 _k12 14 y1 p3 ezr av erz n0 n7 p7 n2 p5 p9 m0 y5 y3 y8 n8 z
      ·exact _P fun z=>FQ.f16 _k12 15 y1 p3 ezr p8 erz n0 n7 h.q.ha p7 n2 un p9 m0 y5 y8 n8 z
     ·exact _P fun z=>FQ.f16 _k12 16 y1 p3 ezr p8 av erz n0 p7 n2 p5 p9 m0 y5 m7 y3 n8 z
  ·rcases h.noGPay with y0|⟨y0,m3⟩|y0
   ·exact False.elim (FQ.f8 _k7 1 y1 y0 h.so p8 h.b0 p7 p5 az hz.hw)
   ·rcases h.cash67 with y6|⟨y6,y3⟩
    ·exact False.elim (FQ.f1 _k0 0 y0 y6)
    ·obtain ⟨y9,m0⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k12 17 y1 p3 ezr ez av erz n0 n7 p7 n2 p5 p9 m0 y5 y3 n8 z
   ·rcases h.zeros60 with ⟨y6,y3⟩|⟨y6,y3⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩
    ·rcases h.cash67 with y9|⟨y9,m0⟩
     ·exact False.elim (FQ.f1 _k0 0 y6 y9)
     ·obtain ⟨y8,x0⟩:=compatibleZero67x2 (mix) y1 (by decide)
      exact _P fun z=>FQ.f16 _k12 18 y1 ezr ez erz n0 n7 p7 n2 p9 x0 y5 m0 y0 az n8 hz.hw z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k12 19 y1 ezr ez n0 n1 p1 n7 un p9 m0 y5 y0 n8 n6 y3 p6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k12 20 y1 p8 erz n0 n7 p7 n2 p5 p9 m0 y5 ut m9 n8 y6 n6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k12 21 y1 ezr ez erz n0 p1 n7 p7 un p9 m0 y5 m9 n8 n6 p6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k12 22 y1 ez p8 m4 erz n0 n7 p7 n2 p9 m0 y5 ut m9 n8 y6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k12 23 y1 ezr ez n0 n1 p1 n7 un p9 m0 y5 y0 m9 n8 n6 p6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k13 0 y1 ezr ez erz n0 n1 p1 n7 un p9 m0 y5 m9 n8 n6 p6 z
  ·rcases h.noGPay with y0|⟨y0,m3⟩|y0
   ·exact False.elim (FQ.f8 _k7 2 y0 h.so p8 h.b0 p7 p5 y1 az hz.hw)
   ·rcases h.cash67 with y6|⟨y6,y3⟩
    ·exact False.elim (FQ.f1 _k0 0 y0 y6)
    ·obtain ⟨y9,m0⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k13 1 p3 ezr ez erz n0 n7 h.q.ha p7 n2 p9 y5 m0 y1 y3 n8 hz.hw z
   ·rcases h.zeros60 with ⟨y6,y3⟩|⟨y6,y3⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩
    ·rcases h.cash67 with y9|⟨y9,m0⟩
     ·exact False.elim (FQ.f1 _k0 0 y6 y9)
     ·obtain ⟨y8,x0⟩:=compatibleZero67x3 (mix) y1 (by decide)
      exact _P fun z=>FQ.f16 _k13 2 ezr ez erz n0 n7 p7 n2 p9 y5 x0 y1 m0 y0 az n8 hz.hw z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k13 3 ezr ez n0 n1 p1 n7 un p9 y5 m0 y1 y0 n8 n6 y3 p6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k13 4 p8 erz n0 n7 p7 n2 p5 p9 y5 m0 ut y1 m9 n8 y6 n6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k13 5 ezr ez erz n0 p1 n7 p7 un p9 y5 m0 y1 m9 n8 n6 p6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k13 6 ez p8 m4 erz n0 n7 p7 n2 p9 y5 m0 ut y1 m9 n8 y6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k13 7 ezr ez n0 n1 p1 n7 un p9 y5 m0 y1 y0 m9 n8 n6 p6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k13 8 ezr ez erz n0 n1 p1 n7 un p9 y5 m0 y1 m9 n8 n6 p6 z
  ·rcases compatibleZero67x4 (mix) y1 (by decide) with ⟨y0,m3,m6⟩|⟨y0,m3,m6⟩|⟨y0,m3⟩
   ·exact _P fun z=>FQ.f15 _k10 3 ez uv n0 kwz n1 n7 p9 p4 m6 kz ut y5 y1 n8 uk z
   ·exact _P fun z=>FQ.f15 _k10 4 ez uv n0 kwz n1 p9 p4 m3 m6 kz ut y5 y1 n8 uk z
   ·exact _P fun z=>FQ.f15 _k10 5 ez m3 uv n0 kwz n1 n7 p9 p4 kz ut y5 y0 n8 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p3:=h.pay.floor;have p4:=h.pay.pos;have p6:=h.q.he.2;have p7:=h.q.hv.1;have p8:=h.q.hv.2;have n0:=h.q.hL;have n1:=h.q.hi;have n3:=h.q.ha;have n7:=h.cz;have n8:=h.bi;have Q0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y1,y5⟩|⟨y1,y5⟩|⟨y1,y5,u4⟩|⟨y1,y5,u4⟩|⟨y1,y5⟩
  ·rcases hf with y0|y0
   ·rcases compatibleFar67x0 (costs53 mix hp) y1 (by decide) with ⟨y6,y3⟩|⟨y6,y3,m4⟩
    ·exact _P fun z=>FQ.f16 _k13 9 y5 y3 Q0 p8 uv n0 n1 p1 n7 p4 hg y0 cm n8 uk p6 z
    ·exact _P fun z=>FQ.f16 _k13 10 y5 Q0 p8 uv n0 y6 p1 n7 p4 hg m4 ut y0 cm n8 p6 z
   ·rcases compatibleFar67x0 (costs53 mix hp) y1 (by decide) with ⟨y6,y3⟩|⟨y6,y3,m4⟩
    ·exact _P fun z=>FQ.f17 _k19 0 y5 y3 y0 Q0 av n0 n1 p1 n7 n3 p7 p4 hg y1 cm n8 p6 z
    ·exact _P fun z=>FQ.f17 _k19 1 y5 y0 Q0 av n0 n1 p1 n7 n3 p7 p4 hg m4 y1 cm n8 p6 z
  ·rcases hf with y0|y0
   ·rcases h.far1 hg more y1 with y6|y6
    ·obtain ⟨y9,m0,m7⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
     exact _P fun z=>FQ.f16 _k13 11 y1 Q0 p8 uv n0 p1 n7 p4 hg y5 m7 ut y0 cm n8 p6 z
    ·rcases h.bucket hg with y9|⟨y9,m0⟩|⟨y9,m0⟩|⟨y9,m0⟩
     ·exact False.elim (FQ.f1 _k0 1 y9 y6)
     ·obtain ⟨y8,x0,x1⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f16 _k13 12 y1 m0 Q0 p8 uv n0 p1 n7 p4 y5 x1 y6 ut y0 n8 p6 z
     ·obtain ⟨y8,x0,x1⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f16 _k13 13 y1 y9 Q0 p8 uv n0 p1 n7 p4 y5 x1 m0 ut y0 n8 p6 z
     ·obtain ⟨y8,x0,x1⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f16 _k13 14 y1 Q0 ie uv n0 p1 n7 p4 y5 x1 ut y9 m0 y0 n8 p6 z
   ·rcases h.far1 hg more y1 with y6|y6
    ·obtain ⟨y9,m0,m7⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
     exact _P fun z=>FQ.f17 _k19 2 y1 y0 Q0 av n0 n1 p1 n7 n3 p7 p4 hg y5 m7 cm n8 p6 z
    ·rcases h.bucket hg with y9|⟨y9,m0⟩|⟨y9,m0⟩|⟨y9,m0⟩
     ·exact False.elim (FQ.f1 _k0 1 y9 y6)
     ·obtain ⟨y8,x0,x1⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f17 _k19 3 y1 m0 y0 Q0 av n0 n1 p1 n7 n3 p7 p4 y5 x1 y6 n8 p6 z
     ·obtain ⟨y8,x0,x1⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f17 _k19 4 y1 y9 y0 Q0 av n0 n1 p1 n7 n3 p7 p4 y5 x1 m0 n8 p6 z
     ·obtain ⟨y8,x0,x1⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f17 _k19 5 y1 y0 Q0 av n0 n1 p1 n7 n3 p7 p4 y5 x1 y9 m0 n8 p6 z
  ·rcases id hp with y0|⟨y0,m3⟩|y0
   ·exact False.elim (FQ.f3 _k2 1 y1 y0)
   ·rcases compatibleFar67x2 (costs53 mix hp) y1 (by decide) with ⟨y6,y3,m4⟩|⟨y6,y3⟩
    ·exact _P fun z=>FQ.f16 _k13 15 her Q0 p8 uv n1 p1 n7 m3 p4 m4 y1 u4 cm n8 gr p6 z
    ·exact False.elim (FQ.f3 _k2 2 y0 y6)
   ·rcases compatibleFar67x2 (costs53 mix hp) y1 (by decide) with ⟨y6,y3,m4⟩|⟨y6,y3⟩
    ·exact False.elim (FQ.f3 _k2 2 y6 y0)
    ·exact _P fun z=>FQ.f17 _k19 6 p3 her p8 av uv n0 n1 p1 n7 y3 y0 u4 cm n8 gr p6 hw z
  ·obtain ⟨y0,m3⟩:=compatibleFar67x3 (costs53 mix hp) y1 (by decide)
   exact _P fun z=>FQ.f17 _k19 7 p3 her p8 av uv n0 n1 p1 n7 u4 m3 y1 cm n8 gr p6 hw z
  ·obtain ⟨y0,m3⟩:=compatibleFar67x4 (costs53 mix hp) y1 (by decide)
   exact _P fun z=>FQ.f17 _k19 8 p3 her p8 av uv n0 h.b0 p1 n7 y5 m3 y1 cm n8 gr p6 hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p4:=h.pay.pos;have p6:=h.q.he.2;have p7:=h.q.hv.1;have p9:=h.q.hc;have n1:=h.q.hi;have n3:=h.q.ha;have n7:=h.cz;have n8:=h.bi;have Q0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m2|m2
  ·specialize eqn2 m2
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn m2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with y0|y0
    ·obtain ⟨y9,m0⟩:=eqn2
     exact _P fun z=>FQ.f18 _k27 0 Q0 av n1 p1 n7 hL n3 p7 p9 p4 hg m0 wax1 hs y0 n8 y9 p6 z
    ·rcases nearDiv53 nuq2 with y6|⟨y6,y3⟩
     ·obtain ⟨y8,x0⟩:=eqn2
      exact _P fun z=>FQ.f17 _k19 9 Q0 ie uv n1 n7 hL p9 p4 hg x0 wax1 ut hs y0 n8 y8 p6 z
     ·obtain ⟨y8,x0⟩:=eqn2
      exact False.elim (FQ.f2 _k1 0 hg y3 y8)
   ·rcases nu2 with y0|y0
    ·obtain ⟨y9,m0,m7,m5⟩:=eqn2
     exact _P fun z=>FQ.f18 _k27 1 Q0 av n1 p1 n7 n3 p7 p9 p4 hg m5 wax1 wax3 hs y0 n8 y9 p6 z
    ·rcases nearDiv53 nuq2 with y6|⟨y6,y3⟩
     ·obtain ⟨y8,x0,x1,u1⟩:=eqn2
      exact _P fun z=>FQ.f17 _k19 10 Q0 ie uv n1 n7 p9 p4 hg u1 wax1 wax3 ut hs y0 n8 y8 p6 z
     ·obtain ⟨y8,x0,x1,u1⟩:=eqn2
      exact False.elim (FQ.f2 _k1 1 hg y3 y8)
   ·rcases nu2 with y0|y0
    ·obtain ⟨y9,m0,m7,m5⟩:=eqn2
     exact _P fun z=>FQ.f18 _k27 2 Q0 av n1 p1 n7 n3 p7 p9 p4 hg m5 wax1 hs y0 wax3 n8 y9 p6 z
    ·rcases nearDiv53 nuq2 with y6|⟨y6,y3⟩
     ·obtain ⟨y8,x0,x1,u1⟩:=eqn2
      exact _P fun z=>FQ.f17 _k19 11 m2 Q0 ie uv n1 n7 p9 p4 u1 wax1 ut hs wax3 y0 n8 y6 p6 z
     ·obtain ⟨y8,x0,x1,u1⟩:=eqn2
      exact False.elim (FQ.f2 _k1 2 hg y3 y8)
   ·rcases nu2 with y0|y0
    ·obtain ⟨y9,m0,m7⟩:=eqn2
     exact _P fun z=>FQ.f18 _k27 3 m2 Q0 av ue n1 p1 n7 un p9 p4 rv hs y0 m7 wax2 lmu2 n8 p6 z
    ·obtain ⟨y9,m0,m7⟩:=eqn2
     rcases h.vCases with y8|⟨y8,x0,x1,u1,u6,u7⟩
     ·rcases step53 w (0) with y4|y4
      ·exact _P fun z=>FQ.f16 _k13 16 m2 hk ue n1 p1 n7 p9 p4 wax0 m7 wax2 n8 y8 uk re y4 z
      ·rcases h.uCases with m1|⟨m1,u0,k0,k5,k6⟩
       ·rcases step53 i (0) with x4|x4
        ·exact _P fun z=>FQ.f16 _k13 17 m2 y4 Q0 p1 n7 p7 p9 p4 hs wax0 m7 wax2 x4 n8 m1 p6 z
        ·exact _P fun z=>FQ.f16 _k13 18 m2 hk x4 Q0 p1 n7 p9 p4 wax0 m7 wax2 n8 y8 m1 p6 re z
       ·rcases h.cash67 with x4|⟨x4,k8⟩
        ·exact False.elim (FQ.f1 _k0 0 u0 x4)
        ·exact _P fun z=>FQ.f17 _k19 12 m2 hk h.q.hv.2 ue n7 p9 p4 m1 k0 wax0 m7 wax2 k8 n8 y8 uk p6 z
     ·have vr:=hv y8
      rcases nearDiv53 nuq2 with y4|⟨y4,x3⟩
      ·exact _P fun z=>FQ.f17 _k19 13 m2 y8 Q0 h.q.hv.2 p1 n7 p9 p4 hs wax0 m7 wax2 y0 n8 y4 u7 p6 z
      ·rcases splitGap53 h.q.hp (by decide) (0) with m1|m1
       ·exact False.elim (FQ.f2 _k1 3 vr m1 p6)
       ·exact _P fun z=>FQ.f16 _k13 19 m2 y8 Q0 n1 p1 n7 p9 p4 m1 hs wax0 m7 wax2 n8 u7 p6 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y0|y0
   ·rcases nu with y6|y6
    ·exact _P fun z=>FQ.f19 _k28 0 y2 y Q0 av n1 p1 n7 hL n3 p7 p4 m2 hs y0 y6 cm lmu2 n8 p6 z
    ·exact _P fun z=>FQ.f19 _k28 1 y2 y Q0 av n1 p1 n7 n3 p7 p4 m2 hs y0 y6 cm lmu2 lmu n8 p6 z
   ·rcases nearDiv53 nuq2 with y6|⟨y6,y3⟩
    ·rcases nu with y9|y9
     ·exact _P fun z=>FQ.f19 _k28 2 y2 y Q0 ie av n1 p1 n7 un p4 m2 hs y9 y0 cm lmu n8 y6 p6 z
     ·exact _P fun z=>FQ.f18 _k27 4 y2 y Q0 ie uv p1 n7 p4 m2 ut hs y0 y9 cm lmu2 n8 y6 p6 z
    ·rcases nu with y9|y9
     ·exact _P fun z=>FQ.f19 _k28 3 y2 y Q0 av ue n1 p1 n7 un p4 m2 rv hs y9 y3 cm lmu n8 p6 z
     ·exact _P fun z=>FQ.f18 _k27 5 y2 y Q0 uv ue n1 n7 p4 m2 rv ut hs y6 y3 y9 cm n8 p6 z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p3:=h.pay.floor;have p4:=h.pay.pos;have p6:=h.q.he.2;have p7:=h.q.hv.1;have p8:=h.q.hv.2;have p9:=h.q.hc;have n0:=h.q.hL;have n1:=h.q.hi;have n3:=h.q.ha;have n7:=h.cz;have n8:=h.bi;have n9:=h.b0;have Q0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m2|⟨m2,x2⟩|⟨m2,x2⟩|⟨m2,x2⟩
  ·have extra:=mainY m2
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one m2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 3 wax0 high.eq Q0 p8 hw n9 p7 n3 hg)
   ·exact False.elim (FQ.f8 _k7 4 wax0 high.eq Q0 p8 hw n9 p7 n3 hg)
   ·obtain ⟨y0,m3,m6⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k19 14 wax0 high.eq Q0 av hw la n9 n7 wax1 p7 p9 p4 hg m6 wax2 ut p6 z
   ·obtain ⟨y0,m3⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with y6|⟨y6,y3,m4,m9,k1⟩
    ·rcases step53 r (115) with y9|y9
     ·rcases step53 i (0) with y8|y8
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 0 wax0 high.eq Q0 n9 p7 n3 hg y8 y9)
      ·rcases step53 r (114) with y4|y4
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 1 wax0 high.eq Q0 p8 n9 p7 n3 hg y4)
       ·rcases step53 k (69) with m1|m1
        ·exact False.elim (FQ.f6 _k5 0 wax0 y4 Q0 p8 n9 p7 m1)
        ·exact _P fun z=>FQ.f16 _k13 20 y0 m2 y8 y4 m1 p8 n0 p1 n7 p9 p4 m3 wax1 n8 y6 p6 z
     ·rcases h.vCases with y8|⟨y8,x0,x1,u1,u6,u7⟩
      ·rcases h.highCash64 high with ⟨y4,x3⟩|y4|⟨y4,x3,k4,k7⟩|⟨y4,x3,k4,k7⟩
       ·exact _P fun z=>FQ.f16 _k13 21 wax0 m2 y9 Q0 n0 n1 n7 p9 p4 y4 m3 wax1 n8 y8 y6 p6 z
       ·exact _P fun z=>FQ.f17 _k19 15 wax0 m2 high.eq y9 n0 n1 p1 n7 p9 p4 m3 wax1 n8 y4 y8 y6 p6 z
       ·exact _P fun z=>FQ.f17 _k19 16 wax0 high.eq Q0 n0 n1 p1 n7 p9 p4 hg x3 m3 wax1 n8 y8 y6 p6 z
       ·exact False.elim (FQ.f9 _k8 0 wax0 high.eq Q0 p8 hw n9 p7 hg k4 p6)
      ·rcases step53 r (116) with y4|y4
       ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 2 wax0 high.eq x0 hg u1 y4)
       ·exact _P fun z=>FQ.f17 _k19 17 wax0 m2 x0 y8 high.eq y4 n0 n1 p1 n7 p9 p4 m3 wax1 n8 y6 p6 z
    ·exact _P fun z=>FQ.f17 _k19 18 wax0 high.eq Q0 uv n0 n1 n7 p9 p4 hg y3 m4 m3 wax1 n8 um p6 z
   ·obtain ⟨y0,m3,m6,m8⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k19 19 wax0 high.eq Q0 av la n1 n9 n7 wax1 p7 p9 p4 hg m8 wax3 ut p6 z
   ·obtain ⟨y0,m3,m6⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with y6|⟨y6,y3,m4,m9,k1⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with y9|y9
     ·exact _P fun z=>FQ.f17 _k19 20 wax0 high.eq av la n0 n9 p1 n7 n3 p9 p4 hg wax2 m6 y9 y6 p6 z
     ·exact _P fun z=>FQ.f17 _k19 21 wax0 m2 high.eq Q0 uv la n0 n1 p1 n7 p9 p4 wax2 m6 y9 y6 p6 z
    ·exact _P fun z=>FQ.f17 _k19 22 wax0 high.eq Q0 uv n0 n1 n7 p9 p4 hg y3 m4 wax2 m6 n8 um p6 z
   ·rcases h.mains60 high with ⟨y0,m3⟩|⟨y0,m3,m6,m8⟩|⟨y0,m3,m6,m8⟩|⟨y0,m3,m6,m8,u2⟩|⟨y0,m3,m6,m8,u2⟩
    ·rcases h.cash67 with y6|⟨y6,y3⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y6)
     ·obtain ⟨y9,m0,m7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases h.vCases with y8|⟨y8,x0,x1,u1,u6,u7⟩
      ·rcases splitGap53 h.modT (by decide) (46) with y4|y4
       ·exact _P fun z=>FQ.f17 _k19 23 wax0 m2 high.eq lm p3 av n7 wax1 n3 p9 m7 wax2 y3 y4 n8 y8 p6 z
       ·exact _P fun z=>FQ.f17 _k20 0 wax0 m2 high.eq lm p3 p8 av n7 wax1 p7 p9 m7 wax2 y4 n8 p6 high.w2 z
      ·exact False.elim (FQ.f1 _k0 0 y0 u6)
    ·obtain ⟨y6,y3,m4,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (373) with y9|y9
     ·exact _P fun z=>FQ.f17 _k20 1 wax0 m2 high.eq p8 m3 n7 wax1 p7 p9 m4 wax2 ut m6 m8 n8 y0 y9 z
     ·exact _P fun z=>FQ.f17 _k20 2 wax0 m2 high.eq y9 av p1 n7 wax1 un p9 m4 wax2 m6 m8 n8 p6 high.w2 z
    ·obtain ⟨y6,y3,m4,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with y9|⟨y9,m0,m7,m5,k2,k3⟩
     ·exact _P fun z=>FQ.f17 _k20 3 wax0 m2 high.eq lm n7 wax1 n3 p9 m3 m4 wax2 ut m8 n8 y0 y9 p6 z
     ·exact False.elim (FQ.f6 _k5 1 y9 m0 n1 m6 p6 high.w2)
    ·obtain ⟨y6,y3,m4,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k20 4 wax0 m2 high.eq lm ie n7 wax1 p7 p9 m4 wax2 ut m3 m8 n8 y0 p6 z
    ·obtain ⟨y6,y3,m4,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k20 5 wax0 m2 high.eq lm p8 ie n7 wax1 p7 p9 m4 wax2 ut m3 m8 n8 y0 z
   ·rcases se m2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y0,m3⟩|⟨y0,m3,m6,m8⟩|⟨y0,m3,m6,m8⟩|⟨y0,m3,m6,m8,u2⟩|⟨y0,m3,m6,m8,u2⟩
     ·rcases h.cash67 with y6|⟨y6,y3⟩
      ·exact False.elim (FQ.f1 _k0 0 y0 y6)
      ·obtain ⟨y9,m0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k20 6 m2 high.eq lm p3 p8 av uv n0 n7 p9 m0 y7 wax0 y3 n8 p6 high.w2 z
     ·obtain ⟨y6,y3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 7 m2 high.eq p8 n0 n7 p7 p9 y3 y7 ut wax0 m6 m8 n8 y0 p6 high.w2 z
     ·obtain ⟨y6,y3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 8 m2 high.eq lm ie n0 n7 p9 y3 y7 ut high.w5 wax0 m8 n8 y0 p6 high.w2 z
     ·obtain ⟨y6,y3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 9 m2 high.eq lm p8 ie n0 n7 p7 p9 y3 y7 ut wax0 m3 m8 n8 y0 z
     ·obtain ⟨y6,y3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 10 m2 high.eq lm ie n0 n7 p7 p9 y3 y7 ut wax0 m3 m8 n8 y0 p6 z
    ·rcases h.mains60 high with ⟨y0,m3⟩|⟨y0,m3,m6,m8⟩|⟨y0,m3,m6,m8⟩|⟨y0,m3,m6,m8,u2⟩|⟨y0,m3,m6,m8,u2⟩
     ·rcases h.cash67 with y6|⟨y6,y3⟩
      ·exact False.elim (FQ.f1 _k0 0 y0 y6)
      ·obtain ⟨y9,m0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k20 11 m2 high.eq lm p3 p8 av uv n0 n7 p9 wax1 m0 ge8 y3 n8 p6 high.w2 z
     ·obtain ⟨y6,y3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 12 m2 high.eq p8 n0 n7 p7 p9 wax1 y3 ut ge8 m6 m8 n8 y0 p6 high.w2 z
     ·obtain ⟨y6,y3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 13 m2 high.eq lm ie n0 n7 p9 wax1 y3 ut high.w5 ge8 m8 n8 y0 p6 high.w2 z
     ·obtain ⟨y6,y3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 14 m2 high.eq lm ie n0 n7 p7 p9 wax1 y3 ut ge8 m3 m8 n8 y0 p6 z
     ·obtain ⟨y6,y3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 14 m2 high.eq lm ie n0 n7 p7 p9 wax1 y3 ut ge8 m3 m8 n8 y0 p6 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 m2 with y0|⟨y0,m3⟩|y0
   ·exact _P fun z=>FQ.f17 _k20 15 m2 high.eq x2 Q0 av la n0 n1 n9 n7 p7 p4 y2 y ut y0 p6 z
   ·exact _P fun z=>FQ.f17 _k20 16 y0 m2 high.eq x2 Q0 av la n1 n9 n7 m3 p7 p4 y2 y ut p6 z
   ·rcases h.mains60 high with ⟨y6,y3⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9,k1⟩|⟨y6,y3,m4,m9,k1⟩
    ·rcases h.cash67 with y9|⟨y9,m0⟩
     ·exact False.elim (FQ.f1 _k0 0 y6 y9)
     ·rcases h.vCases with y8|⟨y8,x0,x1,u1,u6,u7⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with y4|y4
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 3 m2 lm p8 p7 n3 y4 p6)
       ·rcases h.uCases with m1|⟨m1,u0,k0,k5,k6⟩
        ·rcases step53 T (99) with x4|x4
         ·rcases splitGap53 h.modT (by decide) (24) with u3|u3
          ·rcases step53 p (30) with u8|u8
           ·rcases step53 b (0) with u5|u5
            ·exact _P fun z=>FQ.f17 _k20 17 m2 high.eq x2 lm p3 n0 n7 y2 y y0 y4 m0 u3 u5 y8 m1 u8 z
            ·exact _P fun z=>FQ.f17 _k20 18 m2 high.eq x2 lm u5 n0 n7 y2 y y0 y4 m0 u3 n8 y8 m1 p6 z
           ·rcases step53 b (0) with u5|u5
            ·exact _P fun z=>FQ.f17 _k20 19 m2 high.eq x2 lm p3 n0 n1 n7 y2 y y0 y4 m0 u5 y8 m1 p6 z
            ·exact _P fun z=>FQ.f17 _k20 20 m2 high.eq x2 lm u5 u8 n0 n7 y2 y y0 y4 m0 n8 y8 m1 p6 z
          ·exact False.elim (FQ.f2 _k1 4 un u3 x4)
         ·rcases step53 k (180) with u3|u3
          ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 4 high.eq m2 lm p8 ie p7 y0 u3)
          ·rcases step53 p (27) with u8|u8
           ·rcases step53 b (0) with u5|u5
            ·exact _P fun z=>FQ.f17 _k20 21 m2 high.eq x2 lm p3 u3 x4 n0 n7 y2 y y4 u5 y8 m1 p6 u8 z
            ·exact _P fun z=>FQ.f17 _k20 22 m2 high.eq x2 lm p3 u5 u3 n0 n7 y2 y y4 m0 n8 y8 m1 p6 z
           ·exact _P fun z=>FQ.f17 _k20 23 m2 high.eq x2 lm p3 u8 x4 n0 n7 y2 y y0 y4 n8 y8 m1 p6 z
        ·rcases splitGap53 h.q.hp (by decide) (85) with x4|x4
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 5 m2 lm p8 p7 k0 x4 p6)
         ·exact _P fun z=>FQ.f17 _k21 0 m2 high.eq x2 p3 p8 ie n0 n7 y2 y y0 x4 high.w5 m0 n8 y8 um z
      ·exact False.elim (FQ.f1 _k0 0 y6 u6)
    ·rcases splitGap53 h.q.hp (by decide) (84) with y9|y9
     ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 3 m2 lm p8 p7 n3 y9 p6)
     ·rcases h.vCases with y8|⟨y8,x0,x1,u1,u6,u7⟩
      ·rcases step53 a (0) with y4|y4
       ·exact _P fun z=>FQ.f17 _k21 1 m2 high.eq x2 lm n0 n7 y2 y y0 y9 ut m9 n8 y6 y4 y8 high.w2 z
       ·rcases step53 p (158) with m1|m1
        ·exact _P fun z=>FQ.f17 _k21 2 m2 high.eq x2 p8 n0 y3 n7 p7 y2 y y0 ut m9 n8 y6 p6 m1 z
        ·exact _P fun z=>FQ.f17 _k21 3 m2 high.eq x2 y4 m1 p8 n0 n7 y2 y y0 ut m4 n8 y6 y8 p6 z
      ·exact _P fun z=>FQ.f17 _k21 4 m2 x0 y8 high.eq x2 p8 n0 p1 n7 y2 y y0 m9 n8 u7 p6 high.w2 z
    ·rcases h.vCases with y9|⟨y9,m0,m7,m5,k2,k3⟩
     ·rcases step53 b (0) with y8|y8
      ·rcases step53 i (0) with y4|y4
       ·rcases step53 k (181) with m1|m1
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 6 high.eq m2 lm y3 y0 y4 y9 m1)
        ·exact _P fun z=>FQ.f17 _k21 5 m2 high.eq x2 lm m1 n0 n1 n7 n3 y2 y ut m9 y8 y6 y9 p6 z
       ·exact False.elim (FQ.f3 _k2 3 y4 y3 y9 p6)
      ·exact False.elim (FQ.f4 _k3 0 y8 y3 n8 y9 p6)
     ·exact False.elim (FQ.f6 _k5 1 y9 m0 n1 m4 p6 high.w2)
    ·exact _P fun z=>FQ.f17 _k21 6 m2 high.eq x2 lm ie n0 n7 p7 y2 y y0 ut y3 m9 n8 y6 p6 z
    ·exact _P fun z=>FQ.f17 _k21 7 m2 high.eq x2 lm p8 ie n0 n7 p7 y2 y y0 ut y3 m9 n8 y6 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 m2 with y0|⟨y0,m3,m6⟩|y0
   ·exact _P fun z=>FQ.f17 _k21 8 m2 high.eq Q0 av la n0 n1 n9 n7 p7 p4 y2 y x2 ut y0 p6 z
   ·exact _P fun z=>FQ.f17 _k21 9 y0 m2 high.eq lm Q0 av la n1 n9 n7 m3 p4 y2 y x2 ut p6 z
   ·exact _P fun z=>FQ.f17 _k21 10 m2 high.eq lm p3 p8 av n0 p1 n7 n3 y2 y y0 x2 n8 p6 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k21 11 high.eq lm Q0 av la n0 n1 n7 p4 y2 y ut m2 x2 n8 p6 high.w2 z
theorem cashG128x68p242da2a7b7:MixRules62 .psi 128 ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p3:=h.pay.floor;have p4:=h.pay.pos;have p5:=h.q.he.1;have p6:=h.q.he.2;have p7:=h.q.hv.1;have p8:=h.q.hv.2;have p9:=h.q.hc;have n0:=h.q.hL;have n1:=h.q.hi;have n2:=h.q.hr;have n6:=h.limit;have n7:=h.cz;have n8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y1,y5,u4,u9⟩|⟨y1,y5⟩|⟨y1,y5⟩|⟨y1,y5⟩|⟨y1,y5⟩
  ·rcases compatibleZero67x0 (mix) y1 (by decide) with ⟨y0,m3,m6,m8⟩|⟨y0,m3,m6,m8,u2⟩
   ·exact _P fun z=>FQ.f15 _k10 6 y1 ezr erz ue kwz n1 p1 n7 y5 u9 m8 un p9 p4 n8 z
   ·exact _P fun z=>FQ.f15 _k10 7 y1 ezr erz ue kwz n1 p1 y5 u9 un p9 p4 m8 u2 n8 z
  ·rcases h.fix with y0|⟨y0,m3,m6⟩
   ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y6,y3⟩|⟨y6,y3,m4⟩
    ·rcases h.zeros60 with ⟨y9,m0⟩|⟨y9,m0⟩|⟨y9,m0,m7,m5⟩|⟨y9,m0,m7,m5⟩|⟨y9,m0,m7,m5⟩|⟨y9,m0,m7,m5⟩|⟨y9,m0,m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 y9 y0)
     ·exact _P fun z=>FQ.f16 _k13 22 y1 ezr ez p8 n0 n7 p7 p9 y3 y5 ut rb n8 y0 n6 m0 z
     ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,x0⟩|y8|y8|y8
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·exact False.elim (FQ.f3 _k2 0 m0 y8)
      ·exact _P fun z=>FQ.f16 _k13 23 y1 ez m7 erz n0 n7 p7 n2 p9 y3 y5 ut m5 n8 y0 y8 z
      ·exact _P fun z=>FQ.f16 _k14 0 y1 ez erz n0 y8 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
      ·exact _P fun z=>FQ.f16 _k14 1 y1 p8 erz n0 x0 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 re z
      ·exact _P fun z=>FQ.f16 _k14 2 y1 p8 m7 erz n0 y8 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 z
      ·exact _P fun z=>FQ.f16 _k14 3 y1 p8 erz n0 y8 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 re z
      ·exact _P fun z=>FQ.f16 _k14 4 y1 p8 erz n0 y8 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
     ·rcases h.zero66 with y8|y8|y8|y8
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·exact False.elim (FQ.f3 _k2 0 m0 y8)
      ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,x3⟩|y4|y4|y4
       ·exact False.elim (FQ.f1 _k0 0 y4 y0)
       ·exact False.elim (FQ.f3 _k2 0 m0 y4)
       ·exact _P fun z=>FQ.f16 _k14 5 y1 ezr erz n0 n1 p1 n7 n2 un p9 y3 y5 m5 n8 y4 y8 z
       ·exact _P fun z=>FQ.f16 _k14 6 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k14 7 y1 p8 erz n0 x3 y4 n7 n2 p9 y3 y5 ut n8 y0 n6 y8 z
       ·exact _P fun z=>FQ.f16 _k14 8 y1 p8 erz n0 y4 n7 p7 n2 p9 y3 y5 ut m5 n8 y0 y8 z
       ·exact _P fun z=>FQ.f16 _k14 9 y1 p8 erz n0 y4 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 y8 z
       ·exact _P fun z=>FQ.f16 _k14 4 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
      ·exact _P fun z=>FQ.f16 _k14 10 y1 ezr erz n0 n1 p1 n7 p7 un p9 y3 y5 m5 n8 y8 p6 z
     ·exact _P fun z=>FQ.f16 _k14 11 y1 ez p8 m7 erz n0 n7 p7 n2 p9 y3 y5 ut m5 n8 y0 z
     ·rcases h.noGPay with y8|⟨y8,x0⟩|y8
      ·exact False.elim (FQ.f8 _k7 0 y1 y8 h.so p8 h.b0 p7 p5 az hz.hw)
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·rcases h.zero67 with y4|y4|y4|⟨y4,x3⟩|y4|y4|y4
       ·exact False.elim (FQ.f1 _k0 0 y4 y0)
       ·exact False.elim (FQ.f3 _k2 0 m0 y4)
       ·rcases h.zero67plus with m1|m1|m1|m1|⟨m1,u0⟩|m1|m1|m1
        ·exact False.elim (FQ.f1 _k0 0 m1 y0)
        ·exact False.elim (FQ.f3 _k2 0 m0 m1)
        ·exact _P fun z=>FQ.f16 _k14 12 y1 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 m1 z
        ·exact _P fun z=>FQ.f16 _k14 0 y1 ez erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k14 13 y1 ez erz n0 u0 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k14 14 y1 ez erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 z
        ·exact _P fun z=>FQ.f16 _k14 15 y1 ez erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k14 16 y1 ez erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·rcases h.zero67plus with m1|m1|m1|m1|⟨m1,u0⟩|m1|m1|m1
        ·exact False.elim (FQ.f1 _k0 0 m1 y0)
        ·exact False.elim (FQ.f3 _k2 0 m0 m1)
        ·exact _P fun z=>FQ.f16 _k14 17 y1 ezr erz n0 x3 y4 n7 n2 p9 y3 y5 ut n8 y0 m1 re z
        ·exact _P fun z=>FQ.f16 _k14 0 y1 ez erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k14 18 y1 ez p8 erz n0 u0 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k14 19 y1 p8 erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 z
        ·exact _P fun z=>FQ.f16 _k14 20 y1 ez p8 erz n0 m1 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k14 4 y1 p8 erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k14 21 y1 p8 erz n0 y4 n7 p7 n2 p9 y3 y5 ut m5 n8 y0 hz.hw z
       ·rcases h.zero67plus with m1|m1|m1|m1|⟨m1,u0⟩|m1|m1|m1
        ·exact False.elim (FQ.f1 _k0 0 m1 y0)
        ·exact False.elim (FQ.f3 _k2 0 m0 m1)
        ·exact _P fun z=>FQ.f16 _k14 22 y1 ezr erz n0 y4 n7 n2 p9 y3 y5 ut m5 n8 y0 m1 re z
        ·exact _P fun z=>FQ.f16 _k14 0 y1 ez erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k14 18 y1 ez p8 erz n0 u0 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k14 23 y1 p8 erz n0 m1 n7 p7 n2 p9 y3 y5 ut m5 n8 y0 hz.hw z
        ·exact _P fun z=>FQ.f16 _k14 20 y1 ez p8 erz n0 m1 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k14 4 y1 p8 erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·rcases h.zero67plus with m1|m1|m1|m1|⟨m1,u0⟩|m1|m1|m1
        ·exact False.elim (FQ.f1 _k0 0 m1 y0)
        ·exact False.elim (FQ.f3 _k2 0 m0 m1)
        ·exact _P fun z=>FQ.f16 _k15 0 y1 ezr erz n0 y4 n7 n2 p9 y3 y5 ut m5 n8 y0 m1 re z
        ·exact _P fun z=>FQ.f16 _k14 0 y1 ez erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k14 18 y1 ez p8 erz n0 u0 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k14 19 y1 p8 erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 z
        ·exact _P fun z=>FQ.f16 _k14 20 y1 ez p8 erz n0 m1 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
        ·exact _P fun z=>FQ.f16 _k14 4 y1 p8 erz n0 m1 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
     ·rcases h.zero67 with y8|y8|y8|⟨y8,x0⟩|y8|y8|y8
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·exact False.elim (FQ.f3 _k2 0 m0 y8)
      ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,x3⟩|y4|y4|y4
       ·exact False.elim (FQ.f1 _k0 0 y4 y0)
       ·exact False.elim (FQ.f3 _k2 0 m0 y4)
       ·exact _P fun z=>FQ.f16 _k15 1 y1 erz n0 y8 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 y4 z
       ·exact _P fun z=>FQ.f16 _k14 0 y1 ez erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k14 1 y1 p8 erz n0 x3 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 re z
       ·exact _P fun z=>FQ.f16 _k15 2 y1 ez erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 z
       ·exact _P fun z=>FQ.f16 _k14 15 y1 ez erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k14 16 y1 ez erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
      ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,x3⟩|y4|y4|y4
       ·exact False.elim (FQ.f1 _k0 0 y4 y0)
       ·exact False.elim (FQ.f3 _k2 0 m0 y4)
       ·exact _P fun z=>FQ.f16 _k15 3 y1 ezr erz n0 x0 p1 n7 p7 n2 un p9 y3 y5 m5 n8 y4 z
       ·exact _P fun z=>FQ.f16 _k14 6 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k14 18 y1 ez p8 erz n0 x3 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k15 4 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 z
       ·exact _P fun z=>FQ.f16 _k14 20 y1 ez p8 erz n0 y4 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k14 4 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
      ·exact _P fun z=>FQ.f16 _k15 5 y1 p8 erz n0 y8 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 z
      ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,x3⟩|y4|y4|y4
       ·exact False.elim (FQ.f1 _k0 0 y4 y0)
       ·exact False.elim (FQ.f3 _k2 0 m0 y4)
       ·exact _P fun z=>FQ.f16 _k15 6 y1 ezr erz n0 y8 n7 n2 p9 y3 y5 ut m5 n8 y0 y4 re z
       ·exact _P fun z=>FQ.f16 _k14 0 y1 ez erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k14 18 y1 ez p8 erz n0 x3 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k15 4 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 z
       ·exact _P fun z=>FQ.f16 _k14 20 y1 ez p8 erz n0 y4 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k14 4 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
      ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,x3⟩|y4|y4|y4
       ·exact False.elim (FQ.f1 _k0 0 y4 y0)
       ·exact False.elim (FQ.f3 _k2 0 m0 y4)
       ·exact _P fun z=>FQ.f16 _k15 7 y1 ezr erz n0 y8 n7 n2 p9 y3 y5 ut m5 n8 y0 y4 re z
       ·exact _P fun z=>FQ.f16 _k14 0 y1 ez erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k14 18 y1 ez p8 erz n0 x3 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k15 4 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut m5 n8 y0 z
       ·exact _P fun z=>FQ.f16 _k14 20 y1 ez p8 erz n0 y4 n7 p7 n2 p9 y3 y5 ut n8 y0 n6 z
       ·exact _P fun z=>FQ.f16 _k14 4 y1 p8 erz n0 y4 n7 p7 n2 p5 p9 y3 y5 ut n8 y0 n6 z
    ·exact _P fun z=>FQ.f15 _k10 8 y1 ez p8 erz n0 p7 n2 p9 y3 y5 m4 ut rb n8 y0 z
   ·rcases h.cash67 with y6|⟨y6,y3⟩
    ·exact False.elim (FQ.f1 _k0 0 y0 y6)
    ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y9,m0⟩|⟨y9,m0,m7⟩
     ·rcases splitGap53 h.modT (by decide) (66) with y8|y8
      ·exact _P fun z=>FQ.f16 _k15 8 y1 p3 ezr av erz n0 n7 p7 n2 p5 p9 m0 y5 y3 y8 n8 z
      ·exact _P fun z=>FQ.f16 _k15 9 y1 p3 ezr p8 erz n0 n7 h.q.ha p7 n2 un p9 m0 y5 y8 n8 z
     ·exact _P fun z=>FQ.f16 _k15 10 y1 p3 ezr p8 av erz n0 p7 n2 p5 p9 m0 y5 m7 y3 n8 z
  ·rcases h.noGPay with y0|⟨y0,m3⟩|y0
   ·exact False.elim (FQ.f8 _k7 1 y1 y0 h.so p8 h.b0 p7 p5 az hz.hw)
   ·rcases h.cash67 with y6|⟨y6,y3⟩
    ·exact False.elim (FQ.f1 _k0 0 y0 y6)
    ·obtain ⟨y9,m0⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k15 11 y1 p3 ezr ez av erz n0 n7 p7 n2 p5 p9 m0 y5 y3 n8 z
   ·rcases h.zeros60 with ⟨y6,y3⟩|⟨y6,y3⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩
    ·rcases h.cash67 with y9|⟨y9,m0⟩
     ·exact False.elim (FQ.f1 _k0 0 y6 y9)
     ·obtain ⟨y8,x0⟩:=compatibleZero67x2 (mix) y1 (by decide)
      exact _P fun z=>FQ.f16 _k15 12 y1 ezr ez erz n0 n7 p7 n2 p5 p9 x0 y5 m0 y0 az n8 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k15 13 y1 ezr ez n0 n1 p1 n7 un p9 m0 y5 y0 n8 n6 y3 p6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k15 14 y1 p8 erz n0 n7 p7 n2 p5 p9 m0 y5 ut m9 n8 y6 n6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k15 15 y1 ezr ez erz n0 p1 n7 p7 un p9 m0 y5 m9 n8 n6 p6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k15 16 y1 ez p8 m4 erz n0 n7 p7 n2 p9 m0 y5 ut m9 n8 y6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k15 17 y1 ezr ez n0 n1 p1 n7 un p9 m0 y5 y0 m9 n8 n6 p6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k15 18 y1 ezr ez erz n0 n1 p1 n7 un p9 m0 y5 m9 n8 n6 p6 z
  ·rcases h.noGPay with y0|⟨y0,m3⟩|y0
   ·exact False.elim (FQ.f8 _k7 2 y0 h.so p8 h.b0 p7 p5 y1 az hz.hw)
   ·rcases h.cash67 with y6|⟨y6,y3⟩
    ·exact False.elim (FQ.f1 _k0 0 y0 y6)
    ·obtain ⟨y9,m0⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k15 19 p3 ezr ez erz n0 n7 h.q.ha p7 n2 p9 y5 m0 y1 y3 n8 hz.hw z
   ·rcases h.zeros60 with ⟨y6,y3⟩|⟨y6,y3⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩
    ·rcases h.cash67 with y9|⟨y9,m0⟩
     ·exact False.elim (FQ.f1 _k0 0 y6 y9)
     ·obtain ⟨y8,x0⟩:=compatibleZero67x3 (mix) y1 (by decide)
      exact _P fun z=>FQ.f16 _k15 20 ezr ez erz n0 n7 p7 n2 p5 p9 y5 x0 y1 m0 y0 az n8 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k15 21 ezr ez n0 n1 p1 n7 un p9 y5 m0 y1 y0 n8 n6 y3 p6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k15 22 p8 erz n0 n7 p7 n2 p5 p9 y5 m0 ut y1 m9 n8 y6 n6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k15 23 ezr ez erz n0 p1 n7 p7 un p9 y5 m0 y1 m9 n8 n6 p6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k16 0 ez p8 m4 erz n0 n7 p7 n2 p9 y5 m0 ut y1 m9 n8 y6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k16 1 ezr ez n0 n1 p1 n7 un p9 y5 m0 y1 y0 m9 n8 n6 p6 z
    ·obtain ⟨y9,m0⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k16 2 ezr ez erz n0 n1 p1 n7 un p9 y5 m0 y1 m9 n8 n6 p6 z
  ·rcases compatibleZero67x4 (mix) y1 (by decide) with ⟨y0,m3,m6⟩|⟨y0,m3,m6⟩|⟨y0,m3⟩
   ·exact _P fun z=>FQ.f15 _k10 9 ez uv n0 kwz n1 n7 p9 p4 m6 kz ut y5 y1 n8 uk z
   ·exact _P fun z=>FQ.f15 _k10 10 ez uv n0 kwz n1 p9 p4 m3 m6 kz ut y5 y1 n8 uk z
   ·exact _P fun z=>FQ.f15 _k10 11 ez m3 uv n0 kwz n1 n7 p9 p4 kz ut y5 y0 n8 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p3:=h.pay.floor;have p4:=h.pay.pos;have p5:=h.q.he.1;have p7:=h.q.hv.1;have p8:=h.q.hv.2;have n0:=h.q.hL;have n1:=h.q.hi;have n3:=h.q.ha;have n7:=h.cz;have n8:=h.bi;have Q0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y1,y5⟩|⟨y1,y5⟩|⟨y1,y5,u4⟩|⟨y1,y5,u4⟩|⟨y1,y5⟩
  ·rcases hf with y0|y0
   ·rcases compatibleFar67x0 (costs53 mix hp) y1 (by decide) with ⟨y6,y3⟩|⟨y6,y3,m4⟩
    ·exact _P fun z=>FQ.f17 _k21 12 p3 y5 y3 p8 ie av uv n0 n1 p1 n7 p4 hg y0 cm n8 uk z
    ·exact _P fun z=>FQ.f16 _k16 3 y5 Q0 ie uv n0 y6 n1 n7 p4 hg m4 ut y0 cm n8 um z
   ·rcases compatibleFar67x0 (costs53 mix hp) y1 (by decide) with ⟨y6,y3⟩|⟨y6,y3,m4⟩
    ·exact _P fun z=>FQ.f17 _k21 13 y5 y3 y0 Q0 av n0 n1 p1 n7 n3 p7 p5 p4 hg y1 cm n8 z
    ·exact _P fun z=>FQ.f17 _k21 14 y5 y0 Q0 av n0 n1 p1 n7 n3 p7 p5 p4 hg m4 y1 cm n8 z
  ·rcases hf with y0|y0
   ·rcases h.far1 hg more y1 with y6|y6
    ·obtain ⟨y9,m0,m7⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
     exact _P fun z=>FQ.f16 _k16 4 y1 Q0 ie uv n0 n1 n7 p4 hg y5 m7 ut y0 cm n8 um z
    ·rcases h.bucket hg with y9|⟨y9,m0⟩|⟨y9,m0⟩|⟨y9,m0⟩
     ·exact False.elim (FQ.f1 _k0 1 y9 y6)
     ·obtain ⟨y8,x0,x1⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f16 _k16 5 y1 m0 Q0 ie uv n0 n1 n7 p4 y5 x1 y6 ut y0 n8 um z
     ·obtain ⟨y8,x0,x1⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f16 _k16 6 y1 y9 Q0 ie uv n0 n1 n7 p4 y5 x1 m0 ut y0 n8 um z
     ·obtain ⟨y8,x0,x1⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f16 _k16 7 y1 Q0 ie uv n0 n1 n7 p4 y5 x1 ut y9 m0 y0 n8 um z
   ·rcases h.far1 hg more y1 with y6|y6
    ·obtain ⟨y9,m0,m7⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
     exact _P fun z=>FQ.f17 _k21 15 y1 y0 Q0 av n0 n1 p1 n7 n3 p7 p5 p4 hg y5 m7 cm n8 z
    ·rcases h.bucket hg with y9|⟨y9,m0⟩|⟨y9,m0⟩|⟨y9,m0⟩
     ·exact False.elim (FQ.f1 _k0 1 y9 y6)
     ·obtain ⟨y8,x0,x1⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f17 _k21 16 y1 m0 y0 Q0 av n0 n1 p1 n7 n3 p7 p5 p4 y5 x1 y6 n8 z
     ·obtain ⟨y8,x0,x1⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f17 _k21 17 y1 y9 y0 Q0 av n0 n1 p1 n7 n3 p7 p5 p4 y5 x1 m0 n8 z
     ·obtain ⟨y8,x0,x1⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f17 _k21 18 y1 y0 Q0 av n0 n1 p1 n7 n3 p7 p5 p4 y5 x1 y9 m0 n8 z
  ·rcases id hp with y0|⟨y0,m3⟩|y0
   ·exact False.elim (FQ.f3 _k2 1 y1 y0)
   ·rcases compatibleFar67x2 (costs53 mix hp) y1 (by decide) with ⟨y6,y3,m4⟩|⟨y6,y3⟩
    ·exact _P fun z=>FQ.f16 _k16 8 ie uv n1 n7 m3 p4 hg m4 y1 ut u4 cm n8 gr um ef z
    ·exact False.elim (FQ.f3 _k2 2 y0 y6)
   ·rcases compatibleFar67x2 (costs53 mix hp) y1 (by decide) with ⟨y6,y3,m4⟩|⟨y6,y3⟩
    ·exact False.elim (FQ.f3 _k2 2 y6 y0)
    ·exact _P fun z=>FQ.f17 _k21 19 p3 her p8 ie av uv n0 n1 p1 n7 y3 y0 u4 cm n8 gr hw z
  ·obtain ⟨y0,m3⟩:=compatibleFar67x3 (costs53 mix hp) y1 (by decide)
   exact _P fun z=>FQ.f17 _k21 20 p3 her p8 ie av uv n0 n1 p1 n7 u4 m3 y1 cm n8 gr hw z
  ·obtain ⟨y0,m3⟩:=compatibleFar67x4 (costs53 mix hp) y1 (by decide)
   exact _P fun z=>FQ.f17 _k21 21 p3 her p8 ie av uv n0 n1 p1 n7 y5 m3 y1 cm n8 gr hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p4:=h.pay.pos;have p5:=h.q.he.1;have p7:=h.q.hv.1;have p9:=h.q.hc;have n1:=h.q.hi;have n3:=h.q.ha;have n7:=h.cz;have n8:=h.bi;have Q0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m2|m2
  ·specialize eqn2 m2
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn m2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with y0|y0
    ·obtain ⟨y9,m0⟩:=eqn2
     exact _P fun z=>FQ.f18 _k27 6 Q0 av n1 p1 n7 hL n3 p7 p5 p9 p4 hg m0 wax1 hs y0 n8 y9 z
    ·rcases nearDiv53 nuq2 with y6|⟨y6,y3⟩
     ·obtain ⟨y8,x0⟩:=eqn2
      exact _P fun z=>FQ.f17 _k21 22 Q0 ie uv n1 n7 hL p5 p9 p4 hg x0 wax1 ut hs y0 n8 y8 z
     ·obtain ⟨y8,x0⟩:=eqn2
      exact False.elim (FQ.f2 _k1 0 hg y3 y8)
   ·rcases nu2 with y0|y0
    ·obtain ⟨y9,m0,m7,m5⟩:=eqn2
     exact _P fun z=>FQ.f18 _k27 7 Q0 av n1 p1 n7 n3 p7 p5 p9 p4 hg m5 wax1 wax3 hs y0 n8 y9 z
    ·rcases nearDiv53 nuq2 with y6|⟨y6,y3⟩
     ·obtain ⟨y8,x0,x1,u1⟩:=eqn2
      exact _P fun z=>FQ.f17 _k21 23 Q0 ie uv n1 n7 p9 p4 hg u1 wax1 wax3 ut hs y0 n8 y8 um z
     ·obtain ⟨y8,x0,x1,u1⟩:=eqn2
      exact False.elim (FQ.f2 _k1 1 hg y3 y8)
   ·rcases nu2 with y0|y0
    ·obtain ⟨y9,m0,m7,m5⟩:=eqn2
     exact _P fun z=>FQ.f18 _k27 8 Q0 av n1 p1 n7 n3 p7 p5 p9 p4 hg m5 wax1 hs y0 wax3 n8 y9 z
    ·rcases nearDiv53 nuq2 with y6|⟨y6,y3⟩
     ·obtain ⟨y8,x0,x1,u1⟩:=eqn2
      exact _P fun z=>FQ.f17 _k22 0 m2 Q0 ie uv n1 n7 p5 p9 p4 u1 wax1 ut hs wax3 y0 n8 y6 z
     ·obtain ⟨y8,x0,x1,u1⟩:=eqn2
      exact False.elim (FQ.f2 _k1 2 hg y3 y8)
   ·rcases nu2 with y0|y0
    ·obtain ⟨y9,m0,m7⟩:=eqn2
     exact _P fun z=>FQ.f18 _k27 9 m2 Q0 av n1 p1 n7 un p5 p9 p4 rv ur hs y0 m7 wax2 lmu2 n8 z
    ·obtain ⟨y9,m0,m7⟩:=eqn2
     exact _P fun z=>FQ.f16 _k16 9 m2 Q0 n1 p1 n7 un p5 p9 p4 rv ur hs wax0 m7 wax2 n8 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y0|y0
   ·rcases nu with y6|y6
    ·exact _P fun z=>FQ.f19 _k28 4 hk y2 y Q0 av n1 p1 n7 hL n3 p7 p5 p4 m2 y0 y6 cm lmu2 n8 z
    ·exact _P fun z=>FQ.f19 _k28 5 y2 y Q0 av n1 p1 n7 n3 p7 p5 p4 m2 hs y0 y6 cm lmu2 lmu n8 z
   ·rcases nearDiv53 nuq2 with y6|⟨y6,y3⟩
    ·rcases nu with y9|y9
     ·exact _P fun z=>FQ.f19 _k28 6 y2 y Q0 ie av n1 p1 n7 un p5 p4 m2 hs y9 y0 cm lmu n8 y6 z
     ·exact _P fun z=>FQ.f18 _k27 10 y2 y Q0 ie uv n1 n7 p4 m2 ut hs y0 y9 cm lmu2 n8 y6 um z
    ·rcases nu with y9|y9
     ·exact _P fun z=>FQ.f19 _k28 7 y2 y Q0 ie av ue n1 p1 n7 n3 p5 p4 m2 hs y9 y0 cm lmu n8 z
     ·exact _P fun z=>FQ.f18 _k27 11 y2 y Q0 n1 p1 n7 p5 p4 m2 rv ur hs y6 y3 y0 y9 cm n8 z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p1:=h.pay.pole.1;have p3:=h.pay.floor;have p4:=h.pay.pos;have p5:=h.q.he.1;have p6:=h.q.he.2;have p7:=h.q.hv.1;have p8:=h.q.hv.2;have p9:=h.q.hc;have n0:=h.q.hL;have n1:=h.q.hi;have n3:=h.q.ha;have n7:=h.cz;have n8:=h.bi;have n9:=h.b0;have Q0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m2|⟨m2,x2⟩|⟨m2,x2⟩|⟨m2,x2⟩
  ·have extra:=mainY m2
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one m2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 3 wax0 high.eq Q0 p8 hw n9 p7 n3 hg)
   ·exact False.elim (FQ.f8 _k7 4 wax0 high.eq Q0 p8 hw n9 p7 n3 hg)
   ·obtain ⟨y0,m3,m6⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k22 1 wax0 high.eq Q0 ie av hw n9 p1 n7 wax1 n3 p7 p9 p4 hg m6 wax2 z
   ·obtain ⟨y0,m3⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (57) with y6|y6
    ·rcases step53 k (69) with y9|y9
     ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 7 wax0 high.eq Q0 p8 n9 p7 n3 hg y9)
     ·rcases step53 i (0) with y8|y8
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 8 wax0 high.eq la n9 p7 n3 hg y6 y8 p6)
      ·exact _P fun z=>FQ.f17 _k22 2 wax0 high.eq y8 y9 p8 ie av n0 n7 n3 p9 p4 hg m3 wax1 ut n8 z
    ·rcases h.uCases with y9|⟨y9,m0,m7,m5,k2⟩
     ·rcases h.highCash64 high with ⟨y8,x0⟩|y8|⟨y8,x0,x1,u1⟩|⟨y8,x0,x1,u1⟩
      ·rcases splitGap53 h.modT (by decide) (0) with y4|y4
       ·exact False.elim (FQ.f2 _k1 5 y8 y4 y9)
       ·rcases step53 w (141) with m1|m1
        ·exact _P fun z=>FQ.f16 _k16 10 wax0 m2 Q0 ie n0 n1 n7 p9 p4 m3 wax1 y6 y4 n8 y9 m1 z
        ·exact _P fun z=>FQ.f16 _k16 11 wax0 m2 m1 Q0 ie n0 n9 n7 p7 p9 p4 m3 wax1 y6 y4 y9 z
      ·exact _P fun z=>FQ.f17 _k22 3 wax0 m2 high.eq ie n0 n1 p1 n7 p5 p9 p4 m3 wax1 y6 n8 y8 y9 z
      ·exact _P fun z=>FQ.f17 _k22 4 wax0 high.eq Q0 ie n0 n1 p1 n7 p5 p9 p4 hg x0 m3 wax1 n8 y9 z
      ·exact False.elim (FQ.f9 _k8 0 wax0 high.eq Q0 p8 hw n9 p7 hg x1 p6)
     ·exact _P fun z=>FQ.f17 _k22 5 wax0 high.eq Q0 uv n0 n1 n7 p5 p9 p4 hg m0 m7 m3 wax1 n8 um z
   ·obtain ⟨y0,m3,m6,m8⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k22 6 wax0 high.eq Q0 av n1 p1 n7 wax1 n3 p7 p5 p9 p4 hg m8 wax3 n8 z
   ·obtain ⟨y0,m3,m6⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (89) with y6|y6
    ·exact _P fun z=>FQ.f17 _k22 7 wax0 high.eq Q0 ie av n0 n9 p1 n7 n3 p7 p9 p4 hg wax2 m6 y6 z
    ·rcases h.vCases with y9|⟨y9,m0,m7,m5,k2,k3⟩
     ·rcases h.uCases with y8|⟨y8,x0,x1,u1,u6⟩
      ·rcases step53 a (0) with y4|y4
       ·exact _P fun z=>FQ.f17 _k22 8 wax0 m2 high.eq y6 n0 n1 p1 n7 p5 p9 p4 wax2 m6 n8 y4 y9 y8 z
       ·rcases step53 k (83) with m1|m1
        ·exact _P fun z=>FQ.f16 _k16 12 wax0 m2 y6 Q0 ie n0 n9 p1 n7 p7 p9 p4 wax2 m6 m1 y8 z
        ·exact _P fun z=>FQ.f17 _k22 9 wax0 high.eq y4 m1 n0 n1 p1 n7 p5 p9 p4 hg wax2 m6 n8 y9 y8 z
      ·exact _P fun z=>FQ.f17 _k22 10 wax0 high.eq Q0 n0 n1 n7 p5 p9 p4 hg x0 x1 wax2 m6 n8 y9 um z
     ·exact _P fun z=>FQ.f17 _k22 11 wax0 m0 y9 high.eq Q0 ie n0 n1 p1 n7 p9 p4 hg wax2 m6 n8 k3 z
   ·rcases h.mains60 high with ⟨y0,m3⟩|⟨y0,m3,m6,m8⟩|⟨y0,m3,m6,m8⟩|⟨y0,m3,m6,m8,u2⟩|⟨y0,m3,m6,m8,u2⟩
    ·rcases h.cash67 with y6|⟨y6,y3⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y6)
     ·obtain ⟨y9,m0,m7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (42) with y8|y8
      ·rcases splitGap53 h.modT (by decide) (46) with y4|y4
       ·exact _P fun z=>FQ.f17 _k22 12 wax0 m2 high.eq lm ie av n7 wax1 n3 p9 m7 wax2 y3 y4 y8 n8 high.w2 z
       ·exact _P fun z=>FQ.f17 _k22 13 wax0 m2 high.eq lm p3 p8 ie av n7 wax1 n3 p9 m7 wax2 y4 n8 high.w2 z
      ·rcases h.vCases with y4|⟨y4,x3,k4,k7,k9,p0⟩
       ·rcases h.uCases with m1|⟨m1,u0,k0,k5,k6⟩
        ·rcases splitGap53 h.modT (by decide) (42) with x4|x4
         ·exact _P fun z=>FQ.f17 _k22 14 wax0 m2 high.eq lm n1 n7 wax1 p5 p9 m7 wax2 y8 y3 x4 n8 y4 m1 z
         ·rcases step53 k (106) with u3|u3
          ·exact _P fun z=>FQ.f17 _k22 15 wax0 m2 high.eq p3 ie n7 wax1 p7 p9 m7 wax2 y8 high.w5 y3 n8 u3 m1 z
          ·exact _P fun z=>FQ.f17 _k22 16 wax0 m2 high.eq p3 u3 n1 n7 wax1 p5 p9 m7 wax2 y8 y3 n8 y4 m1 z
        ·rcases splitGap53 h.q.hp (by decide) (43) with x4|x4
         ·exact _P fun z=>FQ.f17 _k22 17 wax0 m2 high.eq lm p3 ie n7 wax1 p9 k0 m7 wax2 y3 x4 n8 y4 um z
         ·exact _P fun z=>FQ.f17 _k22 18 wax0 m2 high.eq p3 ie n7 wax1 p5 p9 m7 wax2 x4 high.w5 y3 n8 y4 um z
       ·exact False.elim (FQ.f1 _k0 0 y0 k9)
    ·obtain ⟨y6,y3,m4,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (42) with y9|y9
     ·rcases step53 p (373) with y8|y8
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 9 wax0 high.eq m2 p8 m3 p7 m8 y9 p6 y8)
      ·exact _P fun z=>FQ.f17 _k22 19 wax0 lm y8 n7 wax1 n3 p7 p9 hg m4 wax2 ut m6 y9 n8 y0 high.w2 z
     ·exact _P fun z=>FQ.f17 _k22 20 wax0 m2 high.eq ie m3 n1 n7 wax1 p9 m4 wax2 y9 ut m6 m8 n8 y0 z
    ·obtain ⟨y6,y3,m4,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with y9|⟨y9,m0,m7,m5,k2,k3⟩
     ·exact _P fun z=>FQ.f17 _k22 21 wax0 m2 high.eq lm n7 wax1 n3 p9 m3 m4 wax2 ut m8 n8 y0 y9 p6 z
     ·exact False.elim (FQ.f6 _k5 1 y9 m0 n1 m6 p6 high.w2)
    ·obtain ⟨y6,y3,m4,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k22 22 wax0 m2 high.eq lm ie n7 wax1 p7 p5 p9 m4 wax2 ut m3 m8 n8 y0 z
    ·obtain ⟨y6,y3,m4,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k22 22 wax0 m2 high.eq lm ie n7 wax1 p7 p5 p9 m4 wax2 ut m3 m8 n8 y0 z
   ·rcases se m2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y0,m3⟩|⟨y0,m3,m6,m8⟩|⟨y0,m3,m6,m8⟩|⟨y0,m3,m6,m8,u2⟩|⟨y0,m3,m6,m8,u2⟩
     ·rcases h.cash67 with y6|⟨y6,y3⟩
      ·exact False.elim (FQ.f1 _k0 0 y0 y6)
      ·obtain ⟨y9,m0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k22 23 m2 high.eq lm p3 ie av n0 n1 n7 p5 p9 m0 y7 wax0 y3 n8 high.w2 z
     ·obtain ⟨y6,y3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k23 0 m2 high.eq ie n0 m3 n7 p7 p5 p9 y3 y7 ut wax0 m8 n8 y0 high.w2 z
     ·obtain ⟨y6,y3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k23 1 m2 high.eq lm ie n0 n7 p9 y3 y7 ut high.w5 wax0 m8 n8 y0 p6 high.w2 z
     ·obtain ⟨y6,y3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k23 2 m2 high.eq lm ie n0 n7 p7 p5 p9 y3 y7 ut wax0 m3 m8 n8 y0 z
     ·obtain ⟨y6,y3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k23 2 m2 high.eq lm ie n0 n7 p7 p5 p9 y3 y7 ut wax0 m3 m8 n8 y0 z
    ·rcases h.mains60 high with ⟨y0,m3⟩|⟨y0,m3,m6,m8⟩|⟨y0,m3,m6,m8⟩|⟨y0,m3,m6,m8,u2⟩|⟨y0,m3,m6,m8,u2⟩
     ·rcases h.cash67 with y6|⟨y6,y3⟩
      ·exact False.elim (FQ.f1 _k0 0 y0 y6)
      ·obtain ⟨y9,m0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k23 3 m2 high.eq lm p3 ie av n0 n1 n7 p5 p9 wax1 m0 ge8 y3 n8 high.w2 z
     ·obtain ⟨y6,y3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k23 4 m2 high.eq ie n0 m3 n7 p7 p5 p9 wax1 y3 ut ge8 m8 n8 y0 high.w2 z
     ·obtain ⟨y6,y3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k23 5 m2 high.eq lm ie n0 n7 p9 wax1 y3 ut high.w5 ge8 m8 n8 y0 p6 high.w2 z
     ·obtain ⟨y6,y3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k23 6 m2 high.eq lm ie n0 n7 p7 p5 p9 wax1 y3 ut ge8 m3 m8 n8 y0 z
     ·obtain ⟨y6,y3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k23 6 m2 high.eq lm ie n0 n7 p7 p5 p9 wax1 y3 ut ge8 m3 m8 n8 y0 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 m2 with y0|⟨y0,m3⟩|y0
   ·exact _P fun z=>FQ.f17 _k23 7 m2 high.eq x2 Q0 av n0 n1 p1 n7 n3 p7 p5 p4 y2 y y0 n8 z
   ·exact _P fun z=>FQ.f17 _k23 8 y0 m2 high.eq x2 Q0 av n1 p1 n7 m3 n3 p7 p5 p4 y2 y n8 z
   ·rcases h.mains60 high with ⟨y6,y3⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9⟩|⟨y6,y3,m4,m9,k1⟩|⟨y6,y3,m4,m9,k1⟩
    ·rcases h.cash67 with y9|⟨y9,m0⟩
     ·exact False.elim (FQ.f1 _k0 0 y6 y9)
     ·rcases splitGap53 h.q.hp (by decide) (85) with y8|y8
      ·exact _P fun z=>FQ.f17 _k23 9 m2 high.eq x2 lm p3 ie av n0 n7 p7 y2 y y0 m0 y8 n8 high.w2 z
      ·exact _P fun z=>FQ.f17 _k23 10 m2 high.eq x2 lm p3 ie av uv n0 n1 n7 y2 y y0 y8 m0 n8 z
    ·exact _P fun z=>FQ.f17 _k23 11 m2 high.eq x2 ie n0 y3 n7 p7 p5 y2 y y0 ut m9 n8 y6 high.w2 z
    ·rcases h.vCases with y9|⟨y9,m0,m7,m5,k2,k3⟩
     ·exact _P fun z=>FQ.f17 _k23 12 m2 high.eq x2 lm n0 n7 n3 y3 y2 y y0 ut m9 n8 y6 y9 p6 z
     ·exact False.elim (FQ.f6 _k5 1 y9 m0 n1 m4 p6 high.w2)
    ·exact _P fun z=>FQ.f17 _k23 13 m2 high.eq x2 lm ie n0 n7 p7 p5 y2 y y0 ut y3 m9 n8 y6 z
    ·exact _P fun z=>FQ.f17 _k23 13 m2 high.eq x2 lm ie n0 n7 p7 p5 y2 y y0 ut y3 m9 n8 y6 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 m2 with y0|⟨y0,m3,m6⟩|y0
   ·exact _P fun z=>FQ.f17 _k23 14 m2 high.eq Q0 av n0 n1 p1 n7 n3 p7 p5 p4 y2 y x2 y0 n8 z
   ·exact _P fun z=>FQ.f17 _k23 15 m2 high.eq lm Q0 av n1 p1 n7 m3 n3 p5 p4 y2 y x2 n8 high.w2 z
   ·exact _P fun z=>FQ.f17 _k23 16 m2 high.eq lm p3 p8 ie av n0 p1 n7 n3 y2 y y0 x2 n8 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k23 17 high.eq Q0 av n0 n1 p1 n7 n3 p7 p5 p4 y2 y m2 x2 n8 high.w2 z
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

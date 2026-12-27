import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Round71
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F850_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def ih:=a (a (s v0 v1) v3) v2
def ii:=a (s (s (m 2 v0) v3) (m 4 v6)) (m 3 v5)
def ij:=m 2 v11
def ik:=m 3 v10
def il:=a (s (m 3 v0) v1) (m 3 v5)
def im:=m 2 v12
def io:=s (a (s (s (m 2 v0) v3) (m 4 v7)) (m 3 v5)) v6
def ip:=s (a (s (s (m 2 v2) v5) (m 4 v8)) (m 3 v6)) v7
def iq:=a v0 v5
def ir:=s v1 v2
def it:=a (a (s v0 v1) v2) v3
def iu:=a v1 v5
def iv:=s (s (a (s (s (m 2 v0) v3) ik) (m 3 v5)) v6) (m 4 v7)
def iw:=s (m 2 v5) v6
def ix:=s (a v7 (k 2)) ih
def iy:=m 4 v11
def iz:=m 4 v12
def iA:=a v10 ih
def iB:=s (s (a (s (m 3 v5) v1) (m 3 v6)) (m 4 v7)) v0
def iC:=s (s (a (s (m 3 v2) v3) (m 3 v6)) (m 4 v8)) v7
def iD:=s v8 v4
def iE:=s iq (m 2 v10)
def iF:=m 2 v13
def iG:=s v14 (m 4 v1)
def iH:=a v8 (m 2 ih)
def iI:=s v1 ik
def ch:=L z0 (n v0)
def cK:=G v0 z1
def dW:=L z0 (s v0 z1)
def g7:=L z0 (s v0 (m 32 v1))
def gW:=T v0 (k 34)
def dE:=G v1 (k 2)
def hK:=L z0 (n (s v0 (m 32 v1)))
def hT:=G v0 (k 34)
def dG:=T v1 (k 2)
def b7:=L z0 v0
def eP:=L z0 (s (n v0) v1)
def ci:=G v1 z1
def f1:=L z0 (s (m 4 v0) (m 8 v1))
def dQ:=T v0 z0
def fk:=G v1 z0
def fp:=L z0 (s v0 (m 2 v1))
def cM:=L z0 (n (s (s v0 v1) (m 2 v2)))
def ft:=L z0 (s v0 (k 2))
def dU:=L z0 (s z1 v1)
def fC:=T v2 z1
def fE:=G v0 (k 8)
def fH:=T v2 (k 4)
def bZ:=L z0 (n (s ir (m 2 v3)))
def i:=L z0 (s z1 v2)
def fR:=G (s v1 (m 3 v0)) (k 34)
def fV:=T v3 (k 17)
def bm:=E v0 (m 32 v1)
def fY:=L z0 (s v2 (m 2 v3))
def g0:=T (s v2 v0) (n (k 26))
def g4:=G (s v3 (m 16 v1)) (n (k 13))
def dk:=L z0 v1
def gb:=L z0 (s (a (s (s (m 2 v2) v3) (m 4 v1)) (m 3 v4)) v0)
def dl:=G v3 (k 41)
def gj:=T v2 (k 21)
def gn:=T v4 z1
def f:=L z0 (n v4)
def gy:=L z0 (s (s (a v1 v4) (m 3 v0)) (k 6))
def gF:=T v3 (k 3)
def gG:=L z0 (a (s (k 5) (a (a (s v3 v0) v4) v1)) (m 8 v5))
def gQ:=L z0 (a (s (m 2 v3) v0) (m 2 v4))
def gX:=T v5 z0
def h0:=T v2 (k 2)
def h7:=L z0 (a (s z1 it) (m 4 v4))
def hc:=L z0 (s it (m 8 v5))
def hi:=G v5 z0
def eI:=T v4 z0
def eJ:=L z0 (s it (m 4 v4))
def eK:=L z0 (a (s (k 5) it) (m 8 v5))
def hy:=G v4 (k 8)
def hz:=T v5 (k 4)
def hA:=L z0 (a (s z1 (a (a (s v3 v0) v4) v1)) (m 4 v5))
def hB:=G v4 (k 41)
def hC:=G v3 (k 21)
def hD:=T v2 (k 13)
def hE:=T v5 (k 10)
def hF:=G v4 (k 10)
def hG:=T v5 (k 5)
def hH:=L z0 (s (s (s (a (s (m 3 v2) v3) (m 3 v4)) (m 4 v1)) v0) (m 3 v5))
def hI:=G (s v3 (m 3 v5)) (k 34)
def hJ:=T (s (a v2 v4) (m 2 v5)) (k 12)
def bA:=L z0 (n v2)
def hL:=L z0 (s (a v3 z1) v4)
def hM:=L z0 (s (a v4 v2) (m 8 v5))
def hN:=G (s v5 (m 4 v1)) z0
def hO:=T (s v3 v0) (n (k 3))
def hP:=L z0 (s (a (s (a v0 (k 2)) (a (a ir v3) v4)) (m 4 v5)) v4)
def hQ:=L z0 (s (a v6 (m 2 (a (a ir v3) v4))) (m 8 v5))
def hR:=L z0 (s v4 z1)
def eL:=T v6 z0
def hS:=L z0 (a (s (s (a (s (s (m 2 v1) v2) (m 4 v3)) (m 3 v4)) v0) (m 4 v5)) (m 2 v6))
def dc:=L z0 v3
def hU:=G v2 (k 25)
def hV:=T (s (a v1 v4) (m 2 v5)) (k 13)
def cg:=T v6 z1
def hW:=L z0 (s (s (a v1 v0) (m 3 v2)) (k 10))
def hX:=L z0 (s (a (s (s (m 2 v3) v4) (m 4 v5)) (m 3 v0)) v6)
def hY:=T (s (s (a (s (s (m 2 v3) v4) (m 3 v2)) (m 3 v0)) v6) (m 4 v5)) z1
def eM:=T v1 (k 8)
def dF:=L z0 (s v0 v1)
def hZ:=L z0 (n (a (s v3 v4) v5))
def i0:=L z0 (s (s (a v4 v0) (m 3 v6)) (k 6))
def i1:=G v3 (k 3)
def i2:=T (s (s (a (s (s (m 2 v3) v5) (m 3 v6)) (m 3 v0)) v1) (m 4 v2)) z1
def i3:=T v4 (k 8)
def i4:=L z0 (a (s (k 5) (a (a (s v4 v1) v5) v2)) (m 8 v6))
def i5:=L z0 (a (s (s v4 v0) (m 2 v7)) (m 2 v5))
def w:=L z0 v7
def eN:=T v5 z1
def i6:=T v3 (k 2)
def i7:=L z0 (s (s (a (s v1 (m 3 v2)) v2) (m 2 v3)) v4)
def i8:=L z0 (s (s (m 2 v2) v5) v6)
def i9:=L z0 (s v4 v6)
def ia:=L z0 (s iB (m 3 v2))
def ib:=L z0 (a (s iB (m 4 v2)) (m 2 v3))
def ic:=L z0 (s (s (a v1 v6) (m 3 v2)) (k 2))
def eO:=L z0 (s (s v0 v1) (m 2 v2))
def bM:=L z0 v4
def ie:=L z0 (a (s v5 v0) v6)
def ig:=L z0 (s v1 z1)
def y:=L z0 (n v7)
def eQ:=L z0 (s (a (s iw (m 4 v4)) (m 3 v7)) v3)
def eR:=T v5 (k 3)
def eS:=G v2 (k 3)
def eT:=L z0 (s (s (m 2 v1) v2) v3)
def eU:=L z0 (s v5 v3)
def eV:=L z0 (s (s (s (a (s (m 3 v2) v6) (m 3 v3)) (m 4 v4)) v0) (m 3 v1))
def b:=L z0 v5
def eW:=L z0 (a (a (s (s (m 2 v7) (m 2 v8)) (m 3 v1)) v6) v3)
def eX:=L z0 (s (s (s v8 v7) v5) z1)
def dH:=L z0 (s v5 (m 32 v6))
def dI:=L z0 (s (s z1 v7) v4)
def dJ:=L z0 (a (s (s v8 (m 2 v5)) v0) v1)
def dK:=L z0 (s (a (a (s (a (m 4 v5) (m 4 v1)) (m 2 v2)) (m 5 v7)) (k 2)) (m 5 v8))
def dL:=T v3 (k 12)
def dM:=G v6 (k 2)
def eY:=T v3 (k 13)
def dN:=L z0 (s (s v2 v3) (m 2 v4))
def eZ:=L z0 (a (s v5 v2) v6)
def dO:=L z0 (s v3 z1)
def f0:=G v4 (k 18)
def f2:=T v6 (k 25)
def f3:=G (s (a v5 v0) (m 2 v8)) (k 12)
def f4:=T (s (s (a (s iw (m 3 v8)) (m 3 v0)) v1) (m 4 v7)) z1
def f5:=L z0 (s (a v4 (m 2 (a (a (s v5 v0) v6) v1))) (m 8 v7))
def f6:=L z0 (s (s z1 v8) v9)
def f7:=L z0 (s (a (s iw (m 4 v9)) (m 3 v8)) v3)
def f8:=G v2 (k 12)
def f9:=G v7 (k 9)
def dP:=G v9 z1
def fa:=T v5 (k 22)
def fb:=L z0 iw
def fc:=L z0 (s (s z1 v0) v7)
def fd:=L z0 (a (s (s (s (a (s (m 3 v8) v2) (m 3 v0)) (m 4 v7)) v1) (m 4 v6)) (m 2 v5))
def fe:=T (s (s (a (s (s (m 2 v8) v9) (m 3 v6)) (m 3 v0)) v1) (m 4 v7)) z1
def ff:=T (s v9 v6) (k 5)
def fg:=G v4 (k 4)
def fh:=L z0 (a (s (k 5) (a (a (s v5 v1) v6) v2)) (m 8 v7))
def cL:=L z0 v8
def fi:=L z0 (s v9 (k 32))
def fj:=L z0 (s (s z1 v10) v8)
def fl:=L z0 (a (s (s v6 (m 2 v9)) v0) v1)
def fm:=L z0 (s (a (s iw (m 4 v8)) ik) v4)
def fo:=T v7 (k 5)
def d:=L z0 (s (n z1) (s (a (a (s (s (a (s (s (s (a (m 359 v0) (m 122 v1)) (m 43 v2)) (m 68 v3)) (m 219 v4)) (m 662 v5)) (m 160 v6)) (m 578 v7)) (m 79 v8)) (m 140 v9)) (m 1003 v10)))
def l:=L z0 (s io ik)
def g:=L z0 v6
def bk:=L z0 (n v10)
def x:=L z0 (a v9 (k 2))
def be:=L z0 (s v1 (k 2))
def dR:=L z0 (s (a (s v8 v0) v1) v3)
def dS:=L z0 (a (s v0 z1) (m 2 v3))
def fq:=G v7 z1
def h:=L z0 (s v5 v6)
def bB:=L z0 (s (s z1 v5) v7)
def dT:=L z0 (a (s (s (m 2 v0) (k 2)) v1) (m 2 v3))
def j:=L z0 (s v4 (k 32))
def b1:=L z0 (n (a (s v0 v1) v3))
def bN:=L z0 (s iq v2)
def bu:=L z0 (s (a (a (s (a v8 z1) (m 2 v4)) v3) v1) (m 4 v10))
def V:=L z0 (a (s v9 v8) (k 8))
def bv:=L z0 (a (s v9 v4) (m 2 v2))
def W:=L z0 io
def fr:=G iD (n (k 26))
def dd:=G iE (k 12)
def fs:=T iv z1
def N:=L z0 (s (s (s il (m 4 v7)) v6) ik)
def M:=L z0 v2
def bo:=L z0 (s iq (m 3 v7))
def cj:=L z0 (s (s iu ik) (k 2))
def J:=L z0 (s (a (s v9 (m 2 v8)) v4) (m 2 v2))
def bX:=L z0 iD
def fu:=L z0 (s v4 v5)
def fv:=L z0 (s (s (s (a (s (m 3 v6) v7) (m 3 v5)) (m 4 v3)) v2) (m 3 v8))
def fw:=L z0 (a (a (s (s (m 2 v9) (m 2 v0)) (m 3 v8)) v7) v5)
def fx:=L z0 (a (s (s z1 v9) v4) (m 8 v10))
def fy:=T (s v10 (m 4 v1)) z0
def fz:=T (s (a v6 v5) (m 2 v8)) (k 5)
def cN:=L z0 (s (s iu ik) (k 6))
def fA:=G iD (n (k 3))
def ck:=L z0 (a (s v0 v1) v3)
def b3:=L z0 (s v2 z1)
def fB:=T (s v3 v10) (k 5)
def cO:=L z0 (s (s (m 2 v10) v0) v5)
def cl:=L z0 (s (a (a (s (a (m 2 v8) (k 2)) (m 2 v4)) v1) v5) ik)
def c:=L z0 (s (n z1) (a (s (a (a (s (a (s (s (s (a (m 38 v0) (m 24 v1)) (m 10 v2)) (m 6 v3)) (m 32 v4)) (m 75 v5)) (m 75 v6)) (m 13 v7)) (m 5 v8)) (m 75 v9)) (m 15 v10)))
def z:=L z0 (s (s ii v11) (m 3 v9))
def e:=L z0 v11
def A:=L z0 (a v8 (k 2))
def q:=L z0 (a v10 (k 5))
def cm:=L z0 (s v1 v4)
def cP:=L z0 (s (a v3 v1) (m 2 v4))
def fD:=L z0 (s (a (a (s (a (m 2 v7) (k 2)) (m 2 v4)) v1) v5) (m 3 v9))
def bC:=L z0 (s ii v11)
def cn:=L z0 iI
def bd:=L z0 (s iE z1)
def bY:=L z0 (a (s (a v8 ih) iy) v2)
def bO:=L z0 (s (a (s (a v8 (k 2)) ih) iy) v2)
def bP:=L z0 (s (a v9 (m 2 ih)) (m 8 v11))
def b5:=L z0 (s iu v3)
def dV:=T v1 z1
def dX:=T v3 z1
def co:=L z0 (a v8 z1)
def bQ:=L z0 (n v3)
def fF:=T v7 z1
def fG:=L z0 (a (s (a v8 v0) v1) v3)
def dY:=L z0 (a (s z1 ih) iy)
def cQ:=L z0 (a (s (m 2 v0) v1) (m 2 v3))
def de:=T v11 z0
def bR:=L z0 (s ir ij)
def bp:=L z0 (a (s iu v4) v8)
def cp:=G v11 z1
def b6:=L z0 (a (s io (m 4 v10)) ij)
def df:=L z0 (s ij v10)
def bD:=L z0 (s (s (a iI v10) ij) v2)
def bE:=L z0 (a (s (s (s il (m 4 v7)) v6) (m 4 v10)) ij)
def cR:=L z0 (a (s iq ik) ij)
def bf:=L z0 (s (s v10 ij) z1)
def bS:=L z0 (s (a v8 z1) v11)
def bF:=L z0 (a (a (s (s ij (m 2 v4)) ik) v1) v5)
def fI:=L z0 (s (s iu ik) (k 18))
def cS:=L z0 v10
def fJ:=L z0 (a iD (k 8))
def fK:=G iE (k 5)
def cT:=L z0 (a iD (k 2))
def fL:=L z0 (s (s v4 v11) (k 2))
def fM:=L z0 (n (s ir ij))
def cU:=T v11 z1
def fN:=L z0 (a iD (k 4))
def dZ:=G v11 (k 3)
def fO:=G v0 (k 3)
def fP:=G (s v3 v10) (k 5)
def e0:=L z0 (s v5 z1)
def cq:=L z0 (s v10 ij)
def bG:=L z0 (a (s (a iI v2) v10) ij)
def cV:=L z0 iE
def fQ:=L z0 (s (s iu (m 2 v4)) ik)
def U:=L z0 (s v1 (m 3 v9))
def cr:=L z0 (a (s z1 ih) iz)
def bw:=L z0 (a (s (a v7 ih) iz) v2)
def b0:=L z0 (s (s z1 v5) v6)
def fS:=T v12 (n z1)
def bl:=L z0 (n v9)
def b8:=L z0 (s iH (m 8 v12))
def cW:=L z0 (a (s iA iz) (k 4))
def fT:=G v11 (k 2)
def fU:=G v12 (n z1)
def bT:=L z0 (s iq (m 2 v9))
def ca:=L z0 (s iq (k 3))
def e1:=L z0 (a (s (k 5) ih) (m 8 v11))
def bq:=L z0 (s (a ix iz) v2)
def cX:=L z0 (s v9 (k 2))
def bg:=L z0 ir
def cb:=L z0 (s iH (m 8 v11))
def br:=L z0 (s iA (m 8 v12))
def b4:=L z0 (n v6)
def bx:=L z0 (a (s (a v7 v0) v1) v3)
def bh:=G v12 z0
def cs:=T v8 z0
def cY:=T v0 z1
def fW:=G v11 z0
def ct:=L z0 (s (a ix iy) v2)
def fX:=L z0 (a (s (a v7 ih) iy) v2)
def bs:=G v8 z0
def dg:=L z0 (a (s iq (m 3 v9)) ij)
def bU:=L z0 (s (a (s v7 v0) v1) v3)
def cZ:=G v12 z1
def d0:=L z0 v9
def cu:=L z0 (s iq (m 3 v6))
def d1:=L z0 (a iD (m 2 v2))
def cv:=L z0 (s (a v7 z1) v12)
def cw:=L z0 (a (a (s (s im (m 2 v4)) (m 3 v9)) v1) v5)
def e2:=L z0 (s (a v10 (k 5)) v12)
def e3:=L z0 (s (s (s v4 v12) v2) (k 3))
def cx:=L z0 (s (a (s v8 (m 2 v7)) v4) (m 2 v2))
def cy:=L z0 (a (s iu v4) v7)
def e4:=L z0 (s (s (s il (m 4 v6)) v11) (m 3 v9))
def dh:=L z0 (s (s (s v4 v12) v2) z1)
def di:=L z0 (a (s (a v10 v2) v4) (k 4))
def fZ:=L z0 (a (s z1 v9) ij)
def o:=L z0 v12
def dj:=L z0 (a (s (s ii v12) (m 4 v9)) ij)
def e5:=L z0 (s (s (a (s v1 (m 3 v9)) v9) ij) v2)
def e6:=L z0 (a (s (s (s il (m 4 v6)) v12) (m 4 v9)) ij)
def d2:=L z0 (a (s (a v10 v2) v4) z0)
def g1:=L z0 (s (s iq (m 2 v9)) z1)
def e7:=L z0 (s (s (m 2 v9) v0) v5)
def g2:=L z0 (s (s iu (m 2 v4)) (m 3 v9))
def g3:=L z0 (s iu (m 2 v4))
def r:=L z0 (s v11 (m 4 v9))
def t:=L z0 (a (s (s v3 (m 2 v4)) v11) v1)
def cc:=T v3 (k 41)
def g5:=G v12 (k 9)
def e8:=G v4 (k 33)
def g6:=L z0 (s v1 (k 4))
def bn:=L z0 (s (a (s (a v8 (k 2)) ih) iz) v2)
def d3:=T v12 z1
def bz:=L z0 (a (s (a v8 ih) iz) v2)
def bi:=L z0 (s (a v9 (m 2 ih)) (m 8 v12))
def e9:=G v3 z1
def b9:=L z0 (s v11 (m 4 v10))
def ea:=L z0 (a (s (s v0 v11) (m 2 v4)) (m 2 v3))
def d4:=T v12 z0
def eb:=L z0 (a (n ih) iz)
def bt:=L z0 (s (a v8 z1) v12)
def cz:=L z0 (a (a (s (s v12 v11) (m 2 v4)) v3) v1)
def bV:=L z0 (a (a (s (s im (m 2 v4)) ik) v1) v5)
def g8:=T iI (k 34)
def g9:=L z0 (a v9 (m 2 v2))
def ga:=G iI (k 34)
def ec:=G iv z1
def gc:=L z0 (s v8 ij)
def gd:=L z0 (s ij v12)
def ed:=L z0 (s (s v4 v12) (k 2))
def d5:=L z0 (s (s (a v3 v1) v11) (m 2 v4))
def gf:=L z0 (s (s (a (a v1 (m 2 v4)) (m 2 v5)) (m 2 v3)) v2)
def gg:=L z0 (s (s (a (a (a (m 8 v1) (m 8 v4)) (m 10 v5)) (k 4)) (m 10 v3)) (m 4 v2))
def cA:=L z0 (s (a (a (s (a (m 4 v4) (m 4 v1)) (m 2 v2)) (m 5 v5)) (k 2)) (m 5 v3))
def B:=L z0 (s (s ii v12) (m 3 v9))
def cB:=L z0 (a (s z1 ih) (m 4 v13))
def bW:=L z0 (a (s (a v7 ih) (m 4 v13)) v2)
def ee:=L z0 iq
def gh:=T v13 (n z1)
def ef:=L z0 (a (s (k 5) ih) (m 8 v12))
def D:=L z0 (s (a ix (m 4 v13)) v2)
def eg:=G v6 z1
def gi:=L z0 (a (s (k 5) ih) (m 8 v13))
def eh:=T v13 z0
def bH:=L z0 (s iA (m 8 v13))
def bI:=G v13 z0
def dm:=L z0 (s (a v7 z1) v13)
def dn:=L z0 (a (a (s (s v13 v11) (m 2 v4)) v3) v1)
def gk:=L z0 (a v10 v2)
def gl:=L z0 (s (a v10 (k 5)) v13)
def dp:=L z0 (a (s (s ii v11) (m 4 v9)) im)
def ei:=L z0 (s (s (a (s v1 (m 3 v9)) v9) im) v2)
def ej:=L z0 (a (s (s (s il (m 4 v6)) v11) (m 4 v9)) im)
def ek:=L z0 (a (a (s (s iF (m 2 v4)) (m 3 v9)) v1) v5)
def ba:=L z0 (a v7 z1)
def b2:=L z0 (s iH (m 8 v13))
def gm:=L z0 (a (a (s (s (a v7 z1) v11) (m 2 v4)) v3) v1)
def bJ:=L z0 (s ii v12)
def go:=T v13 (k 8)
def el:=L z0 (n (s ir im))
def gp:=L z0 (s ih (m 4 v13))
def bj:=L z0 (a (s iA (m 4 v13)) (k 4))
def cC:=L z0 (s (s (a (m 2 v1) v5) (m 4 v6)) v3)
def em:=G v13 (k 11)
def gq:=T v12 (k 11)
def cD:=L z0 (s ir im)
def en:=G v12 (k 12)
def dq:=G v13 (k 9)
def gr:=L z0 (n (s v4 (m 32 v13)))
def gs:=T v13 (k 2)
def dr:=G v7 z0
def gu:=G v0 (k 22)
def gv:=T v13 (k 21)
def ds:=G v3 (k 85)
def dt:=L z0 (s v2 v5)
def gw:=T v1 (k 43)
def gx:=G v13 (k 21)
def du:=G v1 (k 43)
def gz:=T v0 (k 43)
def gA:=G v0 (k 43)
def gB:=T v3 (k 86)
def eo:=L z0 (a (s z1 ih) (m 8 v13))
def gC:=L z0 (s im v10)
def gD:=L z0 (s (s (a iI v10) im) v2)
def dv:=L z0 (s (a v8 z1) v13)
def ep:=L z0 (a (a (s (s iF (m 2 v4)) ik) v1) v5)
def gE:=G v12 (k 18)
def bK:=L z0 (s (n z1) (s (a (a (s (s (a (s (s (s (a (m 359 v2) (m 122 v3)) (m 43 v4)) (m 68 v5)) (m 219 v0)) (m 662 v6)) (m 160 v7)) (m 578 v8)) (m 79 v9)) (m 140 v10)) (m 1003 v11)))
def cE:=L z0 (s v6 v7)
def cd:=L z0 (s v12 iy)
def cF:=L z0 (s ip (m 3 v11))
def d6:=L z0 (a v10 (k 2))
def cG:=L z0 (n (a (s v2 v3) v5))
def cH:=L z0 (n v8)
def ce:=L z0 (s z1 v4)
def d7:=L z0 (s (a v9 z1) v13)
def dw:=L z0 (a (a (s (s v13 v12) (m 2 v0)) v5) v3)
def d8:=L z0 ip
def gH:=G (s (a v2 v6) ij) (k 13)
def gI:=L z0 (s v7 z1)
def gJ:=G v12 (k 17)
def gK:=L z0 (s v8 im)
def gL:=L z0 (s im v13)
def gM:=L z0 (s (s v4 v13) (k 2))
def gN:=T v13 (k 6)
def gO:=L z0 (s iz (m 8 v13))
def gP:=G v13 (k 6)
def bL:=L z0 (s iA (m 8 v14))
def dx:=G v14 z0
def gR:=L z0 (s v9 im)
def dy:=G v14 (k 5)
def gS:=T v13 (k 11)
def er:=L z0 (n (s v4 (m 32 v14)))
def gT:=T v14 (k 2)
def es:=T v9 z1
def gU:=T v3 (k 44)
def gV:=G v12 (k 11)
def gY:=L z0 (n (s ir iF))
def d9:=L z0 (s (a ix (m 4 v14)) v2)
def dz:=L z0 (s iH (m 8 v14))
def cI:=L z0 (a (s iA (m 4 v14)) (k 4))
def gZ:=T v13 (k 12)
def et:=G v14 (k 4)
def eu:=T v13 (k 9)
def cf:=L z0 (s ir iF)
def ev:=L z0 (a (s (a v7 ih) (m 4 v14)) v2)
def cJ:=G v13 (k 12)
def da:=G v14 (k 9)
def ew:=T v4 (k 33)
def db:=L z0 (s v4 (m 32 v14))
def dA:=G v14 (k 2)
def h1:=T v0 (k 21)
def h2:=G v0 (k 21)
def h3:=G v13 (k 13)
def h4:=T v4 (k 34)
def h5:=T v3 (k 85)
def h6:=T v14 (k 3)
def h8:=G v3 (k 86)
def h9:=G v14 (k 3)
def dB:=L z0 (a (s v10 v9) (k 8))
def ha:=L z0 (a (s (s (k 7) v13) v4) (m 8 v14))
def hb:=T iG (n (k 4))
def ey:=L z0 (s v11 iF)
def dC:=L z0 (s (a v9 z1) v14)
def dD:=L z0 (a (a (s (s v14 v12) (m 2 v0)) v5) v3)
def ez:=G v13 z1
def eA:=G (s (a v2 v6) ij) (k 12)
def hd:=L z0 (s iC (m 3 v11))
def he:=T (s (a v2 v6) ij) (k 13)
def eB:=L z0 (s (a v13 v4) (m 8 v14))
def hf:=G iG (n (k 4))
def eC:=L z0 (a (s ip iy) im)
def eD:=L z0 (s (s v11 im) z1)
def eE:=L z0 (a (s iC iy) im)
def eF:=L z0 (s (a (s v10 (m 2 v9)) v0) (m 2 v4))
def hg:=L z0 (a (a (s (s iF (m 2 v0)) (m 3 v11)) v3) v6)
def hh:=L z0 (s (a (a (s (a (m 2 v9) (k 2)) (m 2 v0)) v3) v6) (m 3 v11))
def hj:=L z0 (a (s (s z1 v13) v4) (m 8 v14))
def hk:=T iG z0
def hl:=L z0 (s (s (a v3 v6) (m 3 v11)) (k 6))
def hm:=G iG z0
def eG:=L z0 (n (s v4 (m 32 v15)))
def hn:=T v12 (k 12)
def eH:=T v15 (k 2)
def ho:=G v3 (k 44)
def hp:=L z0 (n (s (s v3 v4) iF))
def hq:=L z0 (a (s z1 v14) (m 2 v15))
def hr:=T (s v15 (m 16 v1)) (n (k 13))
def hs:=T v13 (k 18)
def ht:=L z0 (s iA (m 8 v15))
def hu:=L z0 (n (s v4 (m 32 v16)))
def hv:=G v15 (k 4)
def hw:=G v5 z1
def hx:=T v16 (k 2)
def I:Int:=150
def bb:Int:=1077
def bc:Int:=1563
@[reducible] def c0:List FQ.C:=[p [ch,cK] [1,1],p [ch,dW] [1,1],p [dW,ch] [1,1]]
@[reducible] def c1:List FQ.C:=[p [g7,gW,dE] [1,1,32],p [hK,hT,dG] [1,1,32],p [b7,eP,ci] [1,1,1],p [f1,dQ,fk] [1,4,8],p [fp,ch,ci] [1,1,2]]
@[reducible] def c2:List FQ.C:=[p [cM,ft,dU,fC] [1,1,1,2],p [cM,dU,fE,fH] [1,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [b7,bZ,i,fR,fV] [3,1,1,1,2],p [bm,fY,g0,g4] [1,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [b7,dk,gb,dl,gj,gn] [1,4,1,1,2,3],p [b7,bZ,f,i,gy,gF] [3,1,1,1,1,2]]
@[reducible] def c5:List FQ.C:=[p [cM,gG,gQ,dk,gX,h0] [1,2,1,1,16,2],p [h7,hc,hi,eI] [1,1,8,4],p [eJ,eK,hy,hz] [1,1,4,8],p [cM,hA,hB,hC,hD,hE] [1,1,1,1,2,4],p [eJ,eK,hF,hG] [1,1,4,8],p [b7,dk,hH,hI,hJ] [1,4,1,1,3],p [bm,bA,hL,hM,hN,hO] [1,1,1,1,8,1]]
@[reducible] def c6:List FQ.C:=[p [hP,hQ,hR,eL,dQ] [2,1,2,1,2],p [b7,hS,dc,f,hU,hV,cg] [1,1,4,1,1,2,2],p [ch,hW,hX,hY,eM] [1,1,1,1,1],p [b7,dF,bA,hZ,i0,i1,i2,i3] [1,1,4,1,1,3,1,2]]
@[reducible] def c7:List FQ.C:=[p [b7,bZ,i4,i5,w,eL,eN,i6] [1,1,1,1,2,8,1,2],p [b7,i7,i8,w,i9,ia,ib,ic] [2,1,6,8,1,1,1,1],p [eO,dc,bM,ie,ig,y,eQ,eR,eS] [1,1,4,1,1,3,1,3,2]]
@[reducible] def c8:List FQ.C:=[p [b7,eT,bM,eU,eV,b,eW,eX] [1,3,4,1,1,1,1,2],p [b7,bZ,bM,dH,dI,dJ,dK,i,dL,dM] [5,9,5,6,5,5,1,7,18,192],p [b7,bZ,bM,dH,dI,dJ,dK,i,eY,dM] [5,9,5,6,5,5,1,7,18,192],p [b7,dF,dN,eZ,y,dO,f0,f2,f3,f4] [1,2,1,1,8,1,2,3,3,2]]
@[reducible] def c9:List FQ.C:=[p [eO,dc,f5,f6,f7,f8,f9,eI,dP,fa] [2,2,1,6,2,4,8,1,14,6],p [b7,dF,dN,fb,fc,dO,fd,fe,ff,fg,eN] [6,1,2,4,4,2,2,3,3,4,12]]
@[reducible] def c10:List FQ.C:=[p [b7,bZ,bM,fh,cL,fi,fj,fl,i,fm,dL,fo] [3,5,1,2,7,6,3,3,3,1,10,16],p [d,b,l,g,bk,x,f,be,dR,dS,bA,fq] [1,143,173,13,484,140,219,43,79,92,43,114],p [d,b,h,l,bk,x,bB,f,be,dR,dT,bA] [3,678,53,427,1728,420,26,657,359,237,230,129],p [d,b,l,g,w,j,b1,bN,bu,V,bv,i] [2,237,358,38,276,233,11,13,233,75,205,483],p [d,b,h,b1,y,V,i,W,fr,dd,fs] [3,63,642,366,2382,420,129,13,657,1767,175],p [d,b,h,l,N,M,bo,cj,J,bX,W] [15,315,291,1007,1089,3555,78,2919,2100,5385,13],p [bm,M,dc,fu,fv,bM,fw,fx,fy,fz] [-2,1,4,1,1,1,1,2,16,3],p [d,b,h,l,bB,N,M,J,cN,W,fA] [3,89,53,191,26,223,711,420,589,13,bb],p [d,b,h,j,ck,b3,V,J,bu,W,fB,eM] [6,1278,93,1993,420,1100,161,679,1993,867,1954,841],p [d,l,g,cO,w,j,N,bu,V,J,i,W] [3,896,768,1758,3258,705,339,705,372,48,33,13],p [d,b,l,g,w,j,N,bA,V,cl,bu,W] [21,1854,2900,I,1902,bc,519,903,2940,1518,bc,91],p [d,b,l,g,w,j,N,bu,V,i,cl,W] [21,1854,2900,I,1902,bc,519,bc,2940,903,1518,91]]
@[reducible] def c11:List FQ.C:=[p [c,b,z,e,g,A,q,j,cm,cP,fD,i,bC] [2,23,37,38,2,10,30,23,9,26,13,20,1],p [d,b,h,cn,bd,bY,bO,bP,x,f,b5,y,dV] [2,I,320,190,718,36,122,43,237,438,136,1156,82],p [d,b,h,cn,bd,bY,bO,bP,x,f,y,ci,dX] [2,286,320,190,718,36,122,43,237,438,1156,54,136],p [d,b,h,bd,bk,co,bO,bP,x,f,b5,y,ci] [2,I,320,718,570,72,86,43,237,438,136,1156,108],p [d,b,h,bd,bk,bY,bO,bP,x,f,be,bQ,fF] [2,286,320,718,570,36,122,43,237,438,244,136,1156],p [d,b,h,l,bk,bO,bP,x,bB,f,be,fG,i] [3,678,53,427,1728,14,7,413,26,657,589,223,115],p [d,b,h,cn,bd,y,bY,bO,bP,x,f,be,bQ] [2,286,320,190,718,1156,36,122,43,237,438,54,136],p [d,b,h,l,cO,bk,dY,bY,x,cQ,f,M,de] [2,439,31,289,13,1165,799,158,280,397,438,397,2564],p [d,b,h,l,bR,bk,bp,N,bo,bv,i,cp] [5,683,97,340,578,2906,395,363,26,700,1037,1156],p [d,b,g,b6,df,bD,cO,w,bN,bE,bX,bv] [2,470,205,136,108,633,734,944,13,389,158,280],p [d,b,h,cR,b6,bf,bk,b1,bp,y,bN,bv] [1,21,135,29,25,54,870,43,79,478,323,140],p [d,b,h,b6,bf,bk,bp,be,bo,bE,bv,i] [5,683,97,340,703,2906,395,578,26,363,700,1615],p [d,b,l,g,w,j,N,bA,V,bS,bF,bu,W] [21,1854,2900,I,1902,bc,519,903,2940,3036,1518,bc,91],p [d,b,h,l,y,N,bA,V,bS,bF,fI,W] [6,126,106,382,52,446,258,840,1314,657,521,26],p [d,b,h,cS,y,b1,V,J,bS,bF,fJ,fK] [2,42,320,26,1156,136,237,43,216,108,265,854],p [d,b,h,l,N,M,bo,J,bF,cT,fL,W] [15,315,291,1007,1089,3555,78,2100,2919,5385,5838,13],p [d,h,fM,bd,bB,b1,bp,bN,b3,cj,J,cU] [2,320,1198,121,1156,136,718,733,9,588,280,2396],p [d,b,l,g,w,j,N,V,i,bS,bF,bu,W] [21,1854,2900,I,1902,bc,519,2940,903,3036,1518,bc,91],p [d,b,h,l,bR,bk,bB,N,b3,J,fN,dZ] [3,678,53,204,589,1728,26,223,1300,420,bb,1178],p [d,b,h,l,w,N,b3,J,bS,bF,fO,fP] [2,55,25,180,24,115,474,280,718,359,13,44],p [d,h,l,bB,N,b3,e0,J,bS,bF,cN,W] [6,106,382,52,446,1422,178,840,2154,bb,101,26],p [d,b,h,l,bR,bk,N,bo,b3,J,cT,cp] [5,1078,97,340,973,2906,363,26,2158,700,1795,1946],p [d,b,h,l,cq,bG,bd,N,M,bo,bX,J] [8,1717,163,544,1549,1549,13,573,347,52,2872,1120],p [d,b,l,g,w,j,N,bu,V,i,bS,bF,W] [21,1854,2900,I,1902,bc,519,bc,2940,903,3036,1518,91],p [d,b,h,l,cq,bG,bp,N,M,bo,bX,J] [15,3221,291,1020,2906,2906,13,1089,649,78,5372,2100],p [d,b,cS,g,b6,bf,w,x,j,b1,V,i,bu] [5,586,65,108,908,908,742,506,83,21,194,215,589],p [d,b,h,b6,bf,y,M,bE,cj,J,bX,W] [3,63,53,191,414,26,711,223,589,420,bb,13],p [d,b,h,b6,bf,y,bp,b3,bE,cj,J,cl] [3,63,53,204,427,26,13,711,223,44,420,532],p [d,b,h,b6,bf,b3,bp,bo,bE,cj,J,cl] [15,315,291,1020,2109,3555,13,78,1089,220,2100,2686],p [d,b,h,b6,bf,bG,bp,M,bo,bE,bX,J] [15,3221,291,1020,5015,2906,13,649,78,1089,5372,2100],p [d,b,h,cV,l,bY,bO,bP,x,j,bB,fQ,W] [6,1962,552,1338,382,108,366,129,711,I,1836,732,26]]
@[reducible] def c12:List FQ.C:=[p [c,b,U,z,e,cr,bw,A,q,cQ,f,b0,M,fS] [3,142,31,44,44,147,39,15,45,67,96,49,39,432],p [c,b,bR,bl,bw,b8,cW,f,M,dX,fT,fU,cg] [1,75,62,75,13,5,15,32,1,44,124,152,75],p [c,b,bT,U,ca,e1,bw,bq,b8,A,q,f,de,cg] [2,62,21,36,67,12,9,17,4,6,30,64,96,I],p [c,b,bT,U,cX,e1,bw,bq,b8,A,q,f,de,cg] [2,62,88,36,134,12,9,17,4,6,30,64,96,I],p [c,U,bg,cb,br,f,b5,b4,bx,bh,cs,cY,dV,fW] [2,50,132,41,30,64,I,I,26,240,31,62,146,328],p [c,b,U,bg,bl,ct,cb,br,f,b5,b4,bx,bh,cK] [1,51,3,15,66,10,5,15,32,24,75,3,120,20],p [c,b,U,bg,bl,ca,fX,ct,cb,br,f,b5,b4,bh] [2,62,6,30,132,46,3,23,10,30,64,42,I,240],p [c,b,bl,ca,ct,cb,br,f,be,bQ,b0,i,bh,cs] [2,254,I,46,26,13,30,64,78,42,I,24,240,3],p [c,b,U,z,bg,e,br,f,b5,bx,bC,bh,bs,cY] [4,14,47,53,100,75,60,128,61,52,22,480,20,110],p [c,b,bg,bl,ct,cb,br,f,b5,b4,bx,bh,bs,cK] [2,96,36,I,14,7,30,64,54,I,12,240,3,34],p [c,b,z,e,bl,br,f,be,bQ,b0,bx,i,bh,bs] [1,115,5,5,60,15,32,52,29,55,13,25,120,5],p [c,b,U,dg,b4,br,f,be,bQ,bx,i,bh,bs,cU] [1,65,15,10,75,15,32,37,34,13,25,120,5,20],p [c,b,bg,bl,dY,A,br,f,b5,b4,bU,bh,cK,cU] [1,74,18,75,7,5,15,32,1,75,13,120,43,28],p [c,b,bT,U,b4,ct,cb,br,f,be,bQ,bU,i,bh] [3,147,78,23,225,30,15,45,96,85,54,9,45,360],p [c,b,U,z,bg,e,b8,cW,f,b5,b0,bU,i,cZ] [1,54,12,13,19,13,5,15,32,5,23,13,16,100],p [c,b,d0,e,j,ck,M,cu,d1,cv,cw,e2,e3,bC] [5,8,66,57,5,27,54,49,25,65,147,75,154,57],p [c,b,d0,e,b0,j,ck,M,cx,cv,cw,e2,e3,bC] [3,44,69,44,49,3,26,82,15,69,98,45,82,44],p [c,b,z,e,j,cy,e4,cu,d1,cv,cw,dh,di,bC] [5,8,5,57,5,54,27,49,25,11,93,175,75,25],p [c,b,bg,fZ,o,dj,e5,j,cy,cu,e6,i,d1,d2] [5,90,14,11,57,30,68,5,65,49,27,93,25,75],p [c,b,d0,e,g1,j,b4,b1,cx,cv,cw,dh,di,bC] [1,12,64,1,41,1,71,5,5,23,19,15,15,1],p [c,b,d0,e,j,b3,ck,cu,cx,cv,cw,dh,di,bC] [5,8,66,57,5,104,27,49,25,115,147,179,75,57],p [c,b,bg,dg,o,dj,e5,e7,j,cy,bN,e6,d1,d2] [12,216,22,38,225,72,263,320,12,156,135,153,60,180],p [c,b,bT,z,e,bw,bq,b8,q,j,cP,g2,bC] [12,84,6,161,225,18,138,60,180,192,153,135,64],p [c,b,bT,U,z,e,bw,bq,b8,q,j,b0,g3] [6,358,156,10,36,36,9,69,30,90,76,306,134],p [c,b,e,r,bw,b8,cW,b4,t,i,cc,g5,e8] [4,300,173,75,52,20,60,300,248,244,424,608,368],p [d,b,h,cq,bG,bd,g6,cr,co,bn,x,f,y,d3] [3,225,480,149,149,1281,13,130,163,74,420,657,1734,816],p [d,b,h,b6,bD,bG,co,bz,bi,x,f,b5,y,cZ] [12,2582,238,1682,2006,324,726,222,361,1319,2628,78,208,3776],p [d,b,h,b6,df,bD,bd,b3,bn,bi,x,f,b5,y] [2,273,197,123,108,231,472,303,158,79,201,438,13,664],p [d,b,h,b6,bf,bG,bd,bn,bi,x,f,y,e9,d3] [1,100,122,38,117,79,326,79,18,122,219,426,13,172],p [d,b,h,b6,bf,bD,bG,bn,bi,x,f,b5,y,cZ] [12,2582,238,1682,1170,1421,909,948,946,734,2628,78,208,3776],p [d,b,h,e,b9,cV,l,cr,bz,x,ea,f,d4] [4,481,62,13,384,371,578,804,316,560,397,82,1952],p [d,b,h,cV,cn,cR,bD,y,bz,bi,eb,cQ,f,d4] [3,225,480,1145,13,136,136,1734,237,420,1307,13,657,920]]
@[reducible] def c13:List FQ.C:=[p [d,b,bg,cR,g,b6,bD,cO,w,bz,bi,f,bh] [3,705,13,149,801,1281,1430,2711,3390,237,420,657,4308],p [d,b,b9,l,g,w,j,b1,bN,V,bv,i,bt,cz] [2,237,233,358,38,276,233,11,13,75,205,483,233,233],p [d,b,h,df,bD,bd,b1,bp,y,bv,i,bt,bV] [3,100,480,37,37,1281,204,13,1734,420,932,224,112],p [d,b,h,cR,bf,bD,y,b1,bp,bv,i,bt,bV] [3,100,480,1281,1244,37,1734,204,13,420,932,224,112],p [d,b,e,b9,l,g,w,j,b1,V,i,bt,cz,g8] [12,192,39,2589,2584,664,3400,2628,860,1680,516,2628,2628,2024],p [d,b,e,b9,l,g,w,N,g9,bA,V,bt,cz,ga] [12,1506,39,1275,2130,226,1648,16,1314,3144,366,1314,1314,166],p [d,b,e,b9,g,w,x,b1,V,i,bt,cz,dd,ec] [4,502,13,425,20,328,438,50,122,172,438,438,166,660],p [d,b,h,l,N,M,bo,J,gc,bV,gd,ed,W] [15,315,291,1007,1089,3555,78,2100,5385,2919,5385,453,13],p [d,b,h,l,cq,y,N,b3,J,bt,bV,cN,cp] [6,126,106,408,78,52,446,1422,840,2154,bb,101,156],p [d,b,h,bR,bB,ck,b3,J,bt,bV,cN,ec,dZ] [6,204,106,26,52,446,1448,840,2154,bb,75,854,52],p [d,b,h,bR,bd,y,b1,b3,J,bt,bV,cT,cp] [3,76,480,13,1281,1734,204,724,420,298,149,779,26],p [d,b,b9,l,g,w,j,N,bA,V,bt,cz,cl,W] [21,1854,bc,2900,I,1902,bc,519,903,2940,bc,bc,1518,91],p [d,b,h,cS,b6,bf,y,M,bE,J,bV,cT,ed] [3,63,53,39,204,427,26,711,223,420,589,bb,1178],p [d,b,b9,l,g,bz,bn,bi,w,x,b5,j,d5,W] [12,1419,1401,2144,234,216,732,258,1680,1422,63,174,1401,10],p [d,b,b9,l,g,bz,bn,bi,w,x,gf,j,cm,d5] [32,3804,3716,5744,624,613,1915,651,4480,3829,74,390,114,3716],p [d,b,b9,l,g,bz,bn,bi,w,x,gg,j,cm,d5] [80,9510,9290,14360,1560,1514,4806,1646,11200,9554,37,938,174,9290],p [d,b,b9,l,g,bz,bn,bi,w,eb,j,t,cA,W] [18,2118,2112,3202,351,345,bb,2520,2520,4308,198,2112,21,29]]
@[reducible] def c14:List FQ.C:=[p [c,b,e,r,B,o,cB,bW,A,q,ea,bM,M,ee,gh] [16,202,219,75,300,300,592,208,80,240,294,76,16,98,1536],p [c,b,z,e,bl,ef,bW,D,A,q,f,dS,M,d4,eg] [10,114,212,212,114,240,65,65,50,I,320,196,140,1920,98],p [c,b,U,z,e,ef,bW,D,A,q,f,b0,dT,M,d4] [6,284,62,88,88,216,39,39,30,90,192,98,134,156,1728],p [c,bT,z,e,cr,gi,bw,A,q,f,b0,M,ee,eh,e9] [10,111,176,176,130,240,130,50,I,320,46,10,157,1920,356],p [c,z,bg,e,bq,b8,g,A,bH,f,bx,bI,cY,ci] [2,50,32,50,18,9,50,1,30,64,8,240,62,54],p [c,b,z,e,bl,bq,b8,bH,f,be,bQ,b0,bx,i,bI] [1,80,10,10,45,10,5,15,32,42,14,35,3,15,120],p [c,b,U,z,e,b4,ca,bq,b8,bH,f,b5,i,bI,cs] [2,62,43,7,7,122,32,26,13,30,64,35,24,240,3],p [c,b,U,z,e,cX,bq,b8,bH,q,cW,f,b0,i,bI] [3,142,98,44,44,201,39,15,26,10,9,96,49,17,208],p [c,b,bT,U,z,bg,e,bw,b8,bH,f,bU,bI,cY,bh] [8,87,63,8,I,286,I,3,40,120,256,101,960,161,332],p [c,b,U,z,e,ca,cr,A,bH,f,b4,bU,i,bI,d3] [2,62,43,7,7,67,9,10,30,64,122,26,41,240,36],p [c,b,U,z,e,cX,bq,b8,A,bH,f,b4,bU,i,bI] [3,93,98,44,44,201,20,10,5,45,96,49,19,55,360],p [c,b,z,e,bl,bq,b8,A,bH,f,be,b0,bU,i,bI] [3,142,44,44,93,20,10,5,45,96,98,49,19,55,360],p [c,b,e,r,B,o,g,A,j,b1,i,dm,dn,gk,gl] [20,228,335,57,424,424,196,100,144,88,368,260,392,168,132],p [c,b,e,dp,ei,j,cy,e4,cu,ej,i,cx,dm,ek,d2] [5,58,57,30,50,5,79,7,49,20,25,25,36,18,75],p [c,b,z,e,dp,ei,e7,j,cy,bN,ej,cx,dm,ek,d2] [16,137,71,300,25,229,207,16,350,11,204,80,18,9,240],p [c,b,r,B,o,ba,D,b2,g,q,j,cm,cP,d5] [2,36,9,38,38,6,20,10,2,30,10,22,17,9],p [c,b,r,B,o,D,b2,g,A,q,j,cm,cP,gm,i] [4,72,18,76,76,34,17,4,3,60,20,44,34,18,6],p [c,b,e,r,o,ba,D,b2,g,A,q,j,t,bJ,go] [20,228,17,375,424,148,112,12,196,88,300,144,392,424,352],p [c,e,r,el,gp,ba,b2,g,bj,j,t,cC,i,em,gq] [4,49,75,476,52,52,20,900,60,120,124,300,668,608,952],p [c,b,r,cD,bW,D,b2,bj,j,b4,t,en,cc,dq,cs] [8,600,I,346,33,71,111,120,44,600,I,692,502,1216,71],p [c,b,z,cD,e,bl,A,q,gr,b3,b0,gs,en,dr,gu] [1,108,6,24,6,57,5,15,32,14,51,1024,48,13,26],p [c,b,e,r,B,o,D,q,bj,b3,t,cc,dq,bs,e8] [16,300,317,75,300,300,208,24,216,40,392,196,32,80,272],p [c,b,r,B,o,cB,ba,D,g,A,q,t,bJ,gv,ds] [3,18,48,11,69,18,33,6,51,15,45,48,58,96,27],p [c,r,B,o,D,b2,g,q,bj,dt,t,cC,bJ,gw,ds] [3,48,11,57,39,15,255,36,9,9,48,63,46,102,54],p [c,r,B,o,D,b2,g,q,bj,t,bJ,gx,du,gz] [3,48,11,75,39,15,75,27,18,48,64,36,33,45],p [c,b,r,B,o,ba,D,b2,q,t,du,gA,gB,cg] [3,192,48,11,11,9,30,15,45,48,24,92,55,181],p [c,b,r,B,o,ba,D,b2,q,t,cC,bJ,eg,ds] [3,42,48,11,57,9,30,15,45,48,12,46,51,3],p [d,b,h,cV,cn,cq,bG,y,bz,bn,x,eo,cQ,f,eh] [6,450,960,2562,96,202,202,3468,237,237,840,460,26,1314,3680],p [d,b,h,bR,gC,gD,bd,y,b1,bv,i,dv,ep,cp] [6,213,960,26,61,61,2562,3468,408,840,1851,474,237,52],p [d,b9,l,cD,g,w,x,b1,e0,V,i,dv,dn,gE,dd] [6,657,1016,26,56,596,657,49,753,183,232,657,657,52,171],p [bm,bK,g,cE,cd,cF,d6,cG,cH,ce,d7,dw,d8,gH,dG] [183,3,300,168,237,299,420,129,486,129,237,237,13,582,5856],p [d,b,b9,l,cD,g,x,j,b1,gI,V,i,dv,dn,gJ] [15,1797,1728,2711,65,311,1557,171,37,2174,543,580,1728,1728,130]]
@[reducible] def c15:List FQ.C:=[p [d,b,h,cS,b6,bf,y,M,bE,J,gK,ep,gL,gM] [3,63,53,39,204,427,26,711,223,420,bb,589,bb,101],p [d,b,e,b9,l,g,co,bn,bi,w,x,eo,j,t,gN] [20,2344,65,2291,3632,432,804,776,388,2968,2412,84,332,2356,672],p [d,b,b9,l,g,co,bn,bi,w,x,gO,j,t,cA,gP] [70,8256,8194,12478,1278,2606,2924,1549,9452,8251,174,538,8194,130,1392]]
@[reducible] def c16:List FQ.C:=[p [c,b,U,e,dp,ca,bW,D,bL,bj,f,b5,b4,dx,bs,d3] [4,124,84,12,12,118,1,51,10,50,128,22,252,80,20,24],p [c,b,U,dg,o,dj,cX,D,bL,bj,f,b4,bx,dx,bs,cU] [2,62,54,34,18,18,186,25,5,25,64,78,1,40,10,104],p [c,b,U,z,gR,e,D,b2,bL,bj,f,b0,i,dx,bs,cZ] [3,142,98,44,201,44,39,10,26,19,96,49,17,208,5,402],p [c,b,e,r,B,o,cB,ba,D,g,A,bL,j,t,dy,gS] [20,228,335,57,424,424,276,148,112,196,100,300,144,392,2400,1552],p [c,b,z,cD,e,ba,D,b2,bj,er,cC,gT,es,gU,em,gV] [8,304,73,196,73,62,42,40,120,256,77,8192,381,56,632,392],p [c,r,B,gY,o,d9,dz,g,q,cI,j,t,cA,i,gZ,dP] [5,155,95,107,95,65,25,5,60,15,78,155,18,56,214,530],p [c,b,e,r,B,o,cB,bW,D,g,A,bL,j,t,et,eu] [20,228,335,57,424,424,276,74,186,196,100,300,144,392,2400,1552],p [c,b,r,B,cf,o,ev,d9,cI,b4,t,cJ,cc,da,bs,ew] [11,492,123,111,337,111,87,56,165,381,123,674,274,784,55,106],p [c,b,r,B,cf,o,dz,cI,t,i,cJ,cc,da,cs,dr,cg] [6,384,96,22,232,22,47,90,96,12,464,294,736,17,78,362],p [c,b,e,r,o,b2,bj,db,b0,t,i,bJ,dA,cc,dq,dr] [4,418,121,75,26,20,60,264,196,196,140,26,8448,294,400,52],p [c,b,e,r,B,cf,o,d9,cI,b3,b0,t,cJ,da,bs,ew] [4,96,19,21,72,64,72,52,60,68,12,40,128,32,20,48],p [c,e,B,o,D,b2,g,q,bj,db,dt,b0,t,bJ,h1,dA] [1,24,25,30,13,5,57,12,3,16,3,12,24,5,22,512],p [c,b,r,B,o,cB,ba,D,A,bL,t,bJ,et,dl,h2,eu] [12,225,192,44,225,252,132,24,60,180,192,181,1440,57,102,1104],p [c,b,r,B,cf,o,ba,ev,A,q,t,M,dl,da,h3,h4] [16,300,75,300,317,300,200,8,80,240,75,141,121,32,634,362],p [c,b,e,r,B,o,ba,D,b2,g,q,db,t,dA,h5] [2,36,39,9,38,38,6,20,10,2,30,32,48,1024,22],p [c,b,r,B,o,ba,D,b2,g,q,er,t,du,h6,h8] [2,36,9,38,38,6,20,10,2,30,46,9,39,1472,17],p [c,b,e,r,B,o,ba,D,b2,g,A,q,db,t,cA,h9] [18,214,263,81,342,342,98,136,68,18,22,270,24,344,22,768],p [bm,bK,g,cd,cF,w,cL,d6,cG,dB,ce,d7,dw,ha,d8,hb] [-249,15,1758,1767,2659,324,2226,1767,63,333,396,1518,1767,249,65,1992],p [bm,bK,g,cE,cd,cF,ey,d6,cG,cH,ce,dC,dD,ez,dG,eA] [61,1,100,56,79,104,13,140,43,162,43,79,79,26,1952,194],p [bm,bK,g,cd,cF,ey,w,cL,hd,dB,ce,dC,dD,he,ez,dE] [-219,1,16,219,287,13,224,958,97,140,43,219,219,506,26,7008],p [bm,bK,g,cd,cF,w,cL,cG,dB,ce,d7,dw,eB,d8,hf,dE] [-249,15,1758,1767,2659,324,2226,63,2100,2163,3285,1767,1518,65,12144,56544],p [bm,bK,g,cE,e,eC,eD,cH,bM,eE,eF,hg,hh,hj,hk] [-202,6,126,106,78,408,854,52,1624,446,840,101,bb,202,1616],p [bm,bK,g,cE,e,eC,eD,cH,f,eE,eF,d7,hl,eB,hm] [bb,3,63,53,39,204,427,26,366,223,420,bb,589,bb,8616]]
@[reducible] def c17:List FQ.C:=[p [c,z,el,e,bW,D,b2,bL,bj,eG,cC,cA,hn,dy,eH,es,ho] [24,295,20,295,17,295,120,322,38,1376,155,152,40,2576,44032,915,744],p [c,b,r,B,cf,o,ba,A,bL,q,eG,b0,t,M,cJ,dy,eH] [15,493,93,251,335,251,195,75,68,157,294,121,93,117,670,544,9408],p [bm,bK,cE,o,cd,hp,d6,cG,cH,ce,dC,hq,dD,d8,hr,hs,eA] [-244,4,380,301,259,644,560,572,1272,816,316,244,560,260,488,1288,1488]]
@[reducible] def c18:List FQ.C:=[p [c,r,B,cf,o,d9,dz,ht,q,cI,hu,dt,b0,t,hv,cJ,hw,hx] [15,93,251,335,251,195,75,68,112,45,294,312,121,93,544,670,805,9408]]
end _F850_0
private theorem _k0:FQ.allOk 1 _F850_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F850_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F850_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F850_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F850_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F850_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _F850_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _F850_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _F850_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 10 _F850_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _F850_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 12 _F850_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 13 _F850_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 13 _F850_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 14 _F850_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 14 _F850_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 15 _F850_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F850_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 17 _F850_0.c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y zh : ℤ}
theorem cost4round71 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (site:g=0 → i+v>0 → e=0)
 (zr:Z5.Round71 false (e+u) (zh+(e+u)))
 (sn:u=0 → 0<n → 0<g → Z5.Round71 false (e+n) (zh+e)) :
 75*c ≤ 38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y+15*zh:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=mid.shift
 have three:=mid.three
 have large:=mid.large
 simp [Z5.Round71] at zr
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz0,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h13 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h14 : 0 ≤ r-3*c := by clear * - cr;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h16 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h17 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h18 : 0 ≤ c-2*(c/2) ∧ 0 ≤ 1-c+2*(c/2) := by clear * - cn;omega
  have h19 : 0 ≤ k+i-3*c+2*(c/2) := by clear * - ck;omega
  have h21 : 0 ≤ 2*k-w-4*v+3*i-b-4*c+2*(c/2) := by clear * - cw;omega
  have h22 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h23 : 0 ≤ -c ∨ 0 ≤ k+i-3 ∨ 0 ≤ c-2 := by clear * - ck;omega
  have h25 : 0 ≤ (k-r+w+e)-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w+e)+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h26 : 0 ≤ (k-r+w+e)-8*((k-r+w+e)/8) ∧ 0 ≤ 5-(k-r+w+e)+8*((k-r+w+e)/8) := by clear * - tw ord zd;omega
  have h28 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h31 : 0 ≤ zh+(k-r+w+e)-8*((k-r+w+e)/8) := by clear * - zr ord zd;omega
  have h32 : 0 ≤ zh+5 := by clear * - zr tw ord zd;omega
  have h33 : 0 ≤ zh+(k-r+w+e)-4*((k-r+w+e)/4)+4 := by clear * - zr tw ord zd;omega
  have h34 : 0 ≤ k-a-2*g+2*w ∨ 0 ≤ 2*k-r+2*w := by clear * - shift;omega
  have h36 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h37 : 0 ≤ r+i-w := by clear * - wi;omega
  have h39 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
  have h41 : 0 ≤ D+k-r+w ∨ 0 ≤ D-k+r-w := by clear * - zl;omega
  have h42 : 0 ≤ -v ∨ 0 ≤ k-1+2*w ∧ 0 ≤ 1-k-2*w ∨ 0 ≤ 2*k-2-r+2*w := by clear * - three g0 vn iv ii;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh) := by clear * - bad71;omega
  rcases lt_or_ge ((k-r+w+e)/8) (0) with hh0|hh0
  ·rcases lt_or_ge w (1) with hh1|hh1
   ·rcases lt_or_ge ((r-e)/2) (2) with hh2|hh2
    ·rcases h34 with h34|h34
     ·exact False.elim (FQ.f8 _k7 0 h10 h16.2 h26.2 h34 h36.1 hh0 hh1 hh2)
     ·exact False.elim (FQ.f6 _k5 0 h16.2 h26.2 h34 h5 hh0 hh2)
    ·rcases lt_or_ge ((k-r+w+e)/4) (-1) with hh3|hh3
     ·rcases h34 with h34|h34
      ·exact False.elim (FQ.f14 _k14 0 bad h0 h10 h12 h15 h2 h25.2 h28.1 h30 h32 h34 h36.1 h5 h8 hh3)
      ·exact False.elim (FQ.f13 _k12 0 bad h0 h14 h15 h2 h25.2 h28.1 h30 h32 h34 h36.2 h4 h5 hh3)
     ·rcases lt_or_ge v (1) with hh4|hh4
      ·rcases h23 with h23|h23|h23
       ·exact False.elim (FQ.f13 _k12 1 bad h0 h16.1 h23 h28.1 h29 h33 h36.2 h5 hh1 hh2 hh3 hh4)
       ·exact False.elim (FQ.f13 _k12 2 bad h0 h13 h14 h23 h26.2 h28.1 h28.2 h29 h30 h32 h36.2 hh0 hh4)
       ·exact False.elim (FQ.f13 _k12 3 bad h0 h13 h14 h23 h26.2 h28.1 h28.2 h29 h30 h32 h36.2 hh0 hh4)
      ·rcases h42 with h42|h42|h42
       ·exact False.elim (FQ.f1 _k0 0 h42 hh4)
       ·rcases h22 with h22|h22
        ·exact False.elim (FQ.f14 _k14 1 bad h0 h15 h2 h22 h26.2 h28.1 h28.2 h30 h32 h36.2 h42.1 h5 hh0 hh4)
        ·exact False.elim (FQ.f1 _k0 0 h22 hh4)
       ·exact False.elim (FQ.f14 _k14 2 bad h0 h14 h15 h2 h26.2 h28.1 h28.2 h30 h32 h36.2 h4 h42 h5 hh0)
   ·exact False.elim (FQ.f14 _k14 3 bad h13 h15 h2 h25.2 h26.2 h28.1 h30 h32 h36.2 h4 h5 h8 hh0 hh1)
  ·rcases h41 with h41|h41
   ·rcases lt_or_ge y (0) with hh2|hh2
    ·rcases h23 with h23|h23|h23
     ·rcases h39 with h39|h39
      ·rcases lt_or_ge k (1) with hh5|hh5
       ·rcases lt_or_ge r (1) with hh6|hh6
        ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh7|hh7
         ·exact False.elim (FQ.f6 _k5 1 h25.2 h26.1 hh0 hh7)
         ·exact False.elim (FQ.f13 _k12 4 bad h14 h17 h29 h31 h36.2 h37 h39 h41 hh0 hh2 hh5 hh6 hh7)
        ·exact False.elim (FQ.f14 _k14 4 bad h15 h17 h2 h28.2 h29 h3 h30 h31 h36.2 h41 hh0 hh5 hh6)
       ·exact False.elim (FQ.f13 _k12 5 bad h0 h14 h17 h23 h28.2 h29 h31 h36.2 h37 h39 h41 hh0 hh5)
      ·exact False.elim (FQ.f14 _k14 5 bad h0 h15 h2 h23 h28.2 h29 h31 h36.2 h39.1 h39.2 h4 h41 h6 hh0)
     ·rcases h22 with h22|h22
      ·rcases h39 with h39|h39
       ·exact False.elim (FQ.f13 _k12 6 bad h0 h14 h17 h22 h23 h28.1 h28.2 h29 h31 h36.2 h37 h39 hh0)
       ·exact False.elim (FQ.f13 _k12 7 bad h0 h22 h23 h28.2 h29 h31 h36.2 h39.1 h39.2 h4 h6 hh0 hh2)
      ·exact False.elim (FQ.f14 _k14 6 bad h0 h14 h15 h2 h22 h23 h28.2 h29 h31 h36.2 h37 h6 hh0 hh2)
     ·exact False.elim (FQ.f14 _k14 7 bad h0 h14 h15 h2 h23 h28.2 h29 h31 h32 h33 h36.2 h4 h6 hh0)
    ·rcases lt_or_ge (c/2) (1) with hh3|hh3
     ·rcases lt_or_ge k (1) with hh5|hh5
      ·exact False.elim (FQ.f13 _k12 8 bad h0 h14 h15 h17 h2 h31 h36.2 h37 h41 h9 hh0 hh2 hh5)
      ·rcases h39 with h39|h39
       ·rcases h23 with h23|h23|h23
        ·exact False.elim (FQ.f13 _k12 9 bad h0 h17 h23 h28.2 h29 h31 h36.2 h37 h39 h41 hh0 hh2 hh5)
        ·exact False.elim (FQ.f15 _k16 0 bad h0 h14 h2 h21 h23 h28.1 h28.2 h31 h33 h36.2 h37 h39 hh0 hh2 hh3)
        ·exact False.elim (FQ.f15 _k16 1 bad h0 h14 h19 h2 h21 h23 h28.2 h31 h33 h36.2 h39 h41 hh0 hh2 hh3)
       ·rcases h22 with h22|h22
        ·exact False.elim (FQ.f13 _k12 10 bad h0 h15 h2 h22 h31 h36.2 h39.1 h39.2 h4 h41 h6 hh0 hh2)
        ·exact False.elim (FQ.f13 _k12 11 bad h0 h14 h19 h22 h31 h36.2 h39.1 h39.2 h41 h6 hh0 hh2 hh3)
     ·exact False.elim (FQ.f15 _k16 2 bad h0 h14 h15 h18.1 h2 h28.2 h29 h31 h33 h36.2 h4 h6 hh0 hh2 hh3)
   ·rcases lt_or_ge k (1) with hh2|hh2
    ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh4|hh4
     ·exact False.elim (FQ.f6 _k5 1 h25.2 h26.1 hh0 hh4)
     ·exact False.elim (FQ.f14 _k14 8 bad h0 h13 h14 h15 h17 h2 h28.1 h29 h31 h36.2 h41 hh0 hh2 hh4)
    ·rcases lt_or_ge ((k-r+w+e)/4) (1) with hh4|hh4
     ·rcases h39 with h39|h39
      ·rcases h23 with h23|h23|h23
       ·exact False.elim (FQ.f13 _k12 12 bad h0 h17 h23 h25.2 h30 h31 h36.2 h37 h39 h41 hh0 hh2 hh4)
       ·exact False.elim (FQ.f14 _k14 9 bad h0 h14 h15 h2 h23 h25.2 h30 h31 h36.2 h39 h41 h6 hh0 hh4)
       ·exact False.elim (FQ.f14 _k14 10 bad h0 h14 h15 h2 h23 h28.2 h29 h30 h31 h36.2 h39 h41 h6 hh0)
      ·rcases h22 with h22|h22
       ·exact False.elim (FQ.f14 _k14 11 bad h0 h15 h2 h22 h28.2 h29 h30 h31 h36.2 h39.1 h4 h41 h6 hh0)
       ·exact False.elim (FQ.f13 _k12 13 bad h0 h13 h14 h22 h28.2 h29 h31 h36.2 h39.1 h39.2 h41 h6 hh0)
     ·exact False.elim (FQ.f13 _k12 14 bad h0 h14 h15 h17 h2 h29 h33 h36.2 h37 h4 h41 h6 hh4)
 have gp:0<g:=by omega
 have payT (kn:k=r-w) (lg:g-D≤r+i) (vr:v=1 → 2≤r) (un:u=0) (np:0<n) :
     75*c ≤ 38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y+15*zh:=by
  have near:=ny un np gp
  have sn:=sn un np gp
  simp [Z5.Round71] at sn
  have ch : a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n:=by
   by_cases h:2*g+3*c≤r+i
   ·right;omega
   by_cases hp:a+2*g≤w+r
   ·left;omega
   exact (strong gp (by omega) (by omega)).2.2
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ c := by clear * - cn;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h17 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h18 : 0 ≤ c-2*(c/2) ∧ 0 ≤ 1-c+2*(c/2) := by clear * - cn;omega
  have h19 : 0 ≤ k+i-3*c+2*(c/2) := by clear * - ck;omega
  have h21 : 0 ≤ 2*k-w-4*v+3*i-b-4*c+2*(c/2) := by clear * - cw;omega
  have h24 : 0 ≤ r-3*c+c-2*(c/2)-e := by clear * - cr er en eu;omega
  have h26 : 0 ≤ k+i-2*c-1 ∨ 0 ≤ 2*c-k-i := by clear * - ki;omega
  have h36 : 0 ≤ y+2 := by clear * - yl;omega
  have h42 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h44 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h45 : 0 ≤ e-i := by clear * - no ge;omega
  have h46 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h47 : 0 ≤ r+i-g+D := by clear * - lg;omega
  have h49 : 0 ≤ 3*k-r+3*i-4*v-b-3*c := by clear * - kn cw;omega
  have h50 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h51 : 0 ≤ k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h57 : 0 ≤ 3*k-r+3*i-4*v-b-4*c+2*(c/2) := by clear * - kn cw;omega
  have h60 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
  have h62 : 0 ≤ D+1-n := by clear * - near;omega
  have h65 : 0 ≤ n-a-2*g+w+r ∨ 0 ≤ 2*n-2*g-3*c+r+i := by clear * - ch;omega
  have h74 : 0 ≤ zh+e := by clear * - zr un en eu;omega
  have h75 : 0 ≤ zh+5-n := by clear * - sn;omega
  have h76 : 0 ≤ g-n-e-1 ∨ 0 ≤ zh+e-g+0 := by clear * - sn gd;omega
  have h77 : 0 ≤ g-n-e-3 ∨ 0 ≤ zh+e-g+4 := by clear * - sn gd;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh) := by clear * - bad71;omega
  rcases h65 with h65|h65
  ·exact False.elim (FQ.f14 _k14 12 bad h0 h10 h12 h15 h2 h3 h36 h42 h46.2 h6 h62 h65 h74 h75)
  ·rcases h26 with h26|h26
   ·rcases h77 with h77|h77
    ·rcases h60 with h60|h60
     ·exact False.elim (FQ.f13 _k12 15 bad h0 h11 h2 h42 h46.1 h5 h51 h60 h62 h65 h75 h77 h9)
     ·exact False.elim (FQ.f13 _k12 16 bad h0 h11 h2 h4 h42 h46.1 h5 h60 h62 h65 h75 h77 h9)
    ·rcases h60 with h60|h60
     ·rcases h76 with h76|h76
      ·exact False.elim (FQ.f13 _k12 17 bad h0 h15 h2 h42 h47 h49 h51 h60 h62 h65 h76 h77 h9)
      ·exact False.elim (FQ.f13 _k12 18 bad h0 h17 h18.2 h2 h21 h24 h42 h47 h51 h57 h6 h60 h76)
     ·rcases h76 with h76|h76
      ·rcases h44 with h44|h44
       ·exact False.elim (FQ.f13 _k12 19 bad h0 h11 h2 h26 h42 h44 h46.2 h60 h62 h65 h76 h77 h9)
       ·exact False.elim (FQ.f13 _k12 20 bad h0 h11 h2 h42 h44 h46.1 h51 h60 h62 h65 h76 h77 h9)
      ·exact False.elim (FQ.f14 _k14 13 bad h0 h2 h21 h24 h42 h47 h49 h51 h57 h6 h60 h62 h65 h76)
   ·rcases h76 with h76|h76
    ·exact False.elim (FQ.f9 _k8 0 h2 h26 h3 h45 h49 h5 h65 h76)
    ·rcases h60 with h60|h60
     ·exact False.elim (FQ.f13 _k12 21 bad h0 h17 h19 h2 h21 h24 h26 h42 h47 h50 h57 h60 h76)
     ·exact False.elim (FQ.f14 _k14 14 bad h0 h15 h2 h21 h24 h26 h42 h47 h50 h57 h60 h62 h65 h76)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_cases away:2*g+3*c≤r+i ∨ a+2*g≤w+r
  case neg =>
   obtain ⟨un,np,_⟩:=strong gp (by omega) (by omega)
   have lo1:=ny un np gp
   exact payT (by clear * - un ord zz0;omega) (by clear * - gr ii lo1 np;omega) (by clear * - ge gr;omega) un np
  have ne:=away
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h13 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h14 : 0 ≤ r-3*c := by clear * - cr;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h27 : 0 ≤ D+1 := by clear * - lo;omega
  have h28 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h32 : 0 ≤ zh+5 := by clear * - zr tw ord zd;omega
  have h36 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h40 : 0 ≤ r-g := by clear * - gr;omega
  have h41 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by clear * - far;omega
  have h46 : 0 ≤ r+i-2*g-3*c ∨ 0 ≤ w+r-a-2*g ∨ 0 ≤ D+1-a-2*g+w+r ∨ 0 ≤ 2*D+2-2*g+r+i-3*c := by clear * - ne;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh) := by clear * - bad71;omega
  rcases h41 with h41|h41
  ·rcases h46 with h46|h46|h46|h46
   ·exact False.elim (FQ.f13 _k12 22 bad h0 h13 h15 h2 h28.1 h28.2 h29 h32 h36 h41 h46 h9)
   ·exact False.elim (FQ.f14 _k14 15 bad h0 h12 h15 h2 h27 h28.2 h29 h3 h32 h36 h40 h41 h46)
   ·exact False.elim (FQ.f14 _k14 16 bad h0 h12 h15 h2 h28.2 h29 h3 h30 h32 h36 h40 h41 h46 h6)
   ·exact False.elim (FQ.f12 _k11 0 bad h0 h15 h2 h3 h30 h32 h36 h40 h41 h46 h6 h9)
  ·exact False.elim (FQ.f13 _k12 23 bad h0 h13 h14 h15 h2 h28.1 h28.2 h29 h32 h36 h4 h41)
 ·exact payT kn (by clear * - lg;omega) vr un np
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h16 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h22 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h25 : 0 ≤ (k-r+w+e)-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w+e)+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h26 : 0 ≤ (k-r+w+e)-8*((k-r+w+e)/8) ∧ 0 ≤ 5-(k-r+w+e)+8*((k-r+w+e)/8) := by clear * - tw ord zd;omega
  have h27 : 0 ≤ D+1 := by clear * - lo;omega
  have h28 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h31 : 0 ≤ zh+(k-r+w+e)-8*((k-r+w+e)/8) := by clear * - zr ord zd;omega
  have h32 : 0 ≤ zh+5 := by clear * - zr tw ord zd;omega
  have h33 : 0 ≤ zh+(k-r+w+e)-4*((k-r+w+e)/4)+4 := by clear * - zr tw ord zd;omega
  have h36 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h37 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h38 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h39 : 0 ≤ e-i := by clear * - no ge;omega
  have h40 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h41 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
  have h42 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh) := by clear * - bad71;omega
  rcases lt_or_ge ((k-r+w+e)/4) (8) with hh0|hh0
  ·exact False.elim (FQ.f14 _k14 17 bad h0 h10 h12 h2 h27 h28.2 h29 h3 h30 h32 h36 h40.1 h9 hh0)
  ·rcases lt_or_ge ((k-r+w+e)/8) (4) with hh1|hh1
   ·exact False.elim (FQ.f6 _k5 2 h25.1 h26.2 hh0 hh1)
   ·rcases lt_or_ge ((r-e)/2) (12) with hh2|hh2
    ·rcases lt_or_ge ((k-r+w+e)/8) (5) with hh3|hh3
     ·exact False.elim (FQ.f11 _k10 0 h10 h16.2 h2 h26.2 h3 h36 h4 h40.1 h6 h9 hh2 hh3)
     ·rcases lt_or_ge g (34) with hh4|hh4
      ·rcases lt_or_ge (g/32) (2) with hh5|hh5
       ·rcases lt_or_ge c (1) with hh6|hh6
        ·rcases lt_or_ge w (44) with hh7|hh7
         ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh8|hh8
          ·exact False.elim (FQ.f15 _k16 3 bad h0 h10 h12 h15 h2 h25.2 h27 h28.2 h3 h30 h31 h36 h40.1 hh3 hh8)
          ·rcases lt_or_ge ((r-e)/2) (11) with hh9|hh9
           ·exact False.elim (FQ.f14 _k14 18 bad h10 h12 h16.2 h25.1 h27 h29 h3 h33 h36 h40.1 h41 h6 hh8 hh9)
           ·exact False.elim (FQ.f15 _k16 4 bad h0 h15 h16.1 h2 h27 h28.2 h29 h33 h37.2 h41 hh5 hh6 hh7 hh8 hh9)
         ·exact False.elim (FQ.f16 _k17 0 bad h15 h16.2 h2 h28.1 h28.2 h29 h31 h33 h37.2 h41 h42 hh2 hh3 hh5 hh6 hh7)
        ·exact False.elim (FQ.f15 _k16 5 bad h12 h15 h16.2 h2 h28.2 h29 h3 h32 h33 h36 h40.1 h42 h6 hh2 hh6)
       ·exact False.elim (FQ.f2 _k1 0 h37.1 hh4 hh5)
      ·rcases lt_or_ge (g/32) (2) with hh6|hh6
       ·exact False.elim (FQ.f2 _k1 1 h37.2 hh4 hh6)
       ·exact False.elim (FQ.f9 _k8 1 h10 h16.2 h3 h37.1 h4 h40.1 h42 h6 hh2 hh6)
    ·rcases lt_or_ge w (41) with hh3|hh3
     ·rcases lt_or_ge ((k-r+w+e)/4) (9) with hh4|hh4
      ·exact False.elim (FQ.f15 _k16 6 bad h0 h10 h12 h15 h2 h25.2 h28.1 h28.2 h3 h30 h31 h36 h40.1 hh1 hh4)
      ·rcases h38 with h38|h38
       ·rcases lt_or_ge y (0) with hh6|hh6
        ·exact False.elim (FQ.f14 _k14 19 bad h0 h12 h16.1 h28.1 h28.2 h29 h33 h36 h38 h40.1 hh2 hh3 hh4 hh6)
        ·rcases lt_or_ge g (33) with hh7|hh7
         ·exact False.elim (FQ.f15 _k16 7 bad h0 h12 h15 h16.1 h2 h28.1 h28.2 h33 h38 h40.1 hh2 hh3 hh4 hh6 hh7)
         ·exact False.elim (FQ.f13 _k12 24 bad h0 h10 h12 h28.1 h29 h33 h38 h40.1 h6 hh3 hh4 hh7)
       ·rcases lt_or_ge y (0) with hh6|hh6
        ·rcases lt_or_ge D (0) with hh7|hh7
         ·exact False.elim (FQ.f7 _k6 0 h28.2 h29 h38 hh6 hh7)
         ·rcases lt_or_ge v (1) with hh8|hh8
          ·exact False.elim (FQ.f15 _k16 8 bad h0 h12 h15 h16.1 h2 h29 h33 h40.1 h6 hh2 hh3 hh4 hh6 hh7 hh8)
          ·rcases lt_or_ge k (22) with hh9|hh9
           ·exact False.elim (FQ.f10 _k9 0 h16.1 h2 h29 h4 h9 hh2 hh4 hh6 hh8 hh9)
           ·rcases h22 with h22|h22
            ·rcases lt_or_ge (g/32) (2) with hh11|hh11
             ·exact False.elim (FQ.f14 _k14 20 bad h0 h15 h16.1 h2 h22 h30 h32 h37.2 h38 h4 hh11 hh2 hh7 hh9)
             ·exact False.elim (FQ.f15 _k16 9 bad h0 h10 h12 h2 h29 h33 h37.1 h4 h40.1 h6 h9 hh11 hh3 hh4 hh7)
            ·exact False.elim (FQ.f1 _k0 0 h22 hh8)
        ·rcases lt_or_ge g (33) with hh7|hh7
         ·exact False.elim (FQ.f15 _k16 10 bad h0 h10 h12 h15 h16.1 h2 h28.2 h33 h38 h4 h40.1 hh2 hh4 hh6 hh7)
         ·exact False.elim (FQ.f14 _k14 21 bad h0 h10 h12 h15 h2 h28.2 h32 h33 h38 h40.1 hh3 hh4 hh6 hh7)
     ·rcases lt_or_ge k (21) with hh4|hh4
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·exact False.elim (FQ.f5 _k4 0 h2 h3 h9 hh3 hh4 hh5)
       ·rcases lt_or_ge (g/32) (2) with hh6|hh6
        ·exact False.elim (FQ.f17 _k18 0 bad h12 h15 h16.1 h2 h28.2 h29 h31 h32 h33 h37.2 h39 h4 h40.1 hh1 hh2 hh5 hh6)
        ·exact False.elim (FQ.f15 _k16 11 bad h10 h15 h2 h28.2 h29 h3 h32 h33 h37.1 h39 h4 h40.1 h9 hh4 hh6)
      ·rcases lt_or_ge ((k-r+w+e)/4) (9) with hh5|hh5
       ·exact False.elim (FQ.f15 _k16 12 bad h0 h12 h15 h2 h25.2 h27 h28.2 h30 h31 h40.1 h9 hh1 hh3 hh4 hh5)
       ·rcases lt_or_ge ((r-e)/2) (13) with hh6|hh6
        ·rcases lt_or_ge ((k-r+w+e)/4) (10) with hh7|hh7
         ·exact False.elim (FQ.f6 _k5 3 h16.2 h25.2 hh3 hh4 hh6 hh7)
         ·rcases lt_or_ge ((k-r+w+e)/8) (5) with hh8|hh8
          ·exact False.elim (FQ.f6 _k5 4 h25.1 h26.2 hh7 hh8)
          ·rcases lt_or_ge (g/32) (2) with hh9|hh9
           ·exact False.elim (FQ.f16 _k17 1 bad h0 h12 h15 h16.1 h2 h27 h30 h31 h32 h37.2 h4 h40.1 h5 hh2 hh8 hh9)
           ·exact False.elim (FQ.f9 _k8 2 h10 h16.2 h3 h37.1 h4 h40.1 h42 h6 hh6 hh9)
        ·rcases lt_or_ge g (34) with hh7|hh7
         ·exact False.elim (FQ.f15 _k16 13 bad h0 h12 h15 h16.1 h2 h27 h28.1 h30 h32 h40.1 h5 hh3 hh5 hh6 hh7)
         ·rcases lt_or_ge (g/32) (2) with hh8|hh8
          ·exact False.elim (FQ.f2 _k1 1 h37.2 hh7 hh8)
          ·rcases lt_or_ge w (85) with hh9|hh9
           ·exact False.elim (FQ.f15 _k16 14 bad h0 h10 h12 h15 h2 h27 h28.2 h29 h3 h32 h37.1 h40.1 hh8 hh9)
           ·rcases lt_or_ge ((k-r+w+e)/4) (21) with hh10|hh10
            ·exact False.elim (FQ.f14 _k14 22 bad h0 h12 h15 h2 h25.2 h27 h28.2 h3 h30 h32 h40.1 h9 hh10 hh9)
            ·rcases lt_or_ge r (43) with hh11|hh11
             ·exact False.elim (FQ.f14 _k14 23 bad h12 h15 h2 h28.2 h29 h3 h32 h33 h39 h40.1 h41 h9 hh11 hh9)
             ·rcases lt_or_ge k (43) with hh12|hh12
              ·exact False.elim (FQ.f14 _k14 24 bad h12 h15 h2 h28.2 h29 h3 h32 h33 h40.1 h9 hh10 hh11 hh12)
              ·rcases lt_or_ge (g/32) (3) with hh13|hh13
               ·rcases lt_or_ge w (86) with hh14|hh14
                ·rcases lt_or_ge v (1) with hh15|hh15
                 ·exact False.elim (FQ.f14 _k14 25 bad h0 h12 h15 h2 h27 h28.2 h29 h32 h40.1 hh11 hh12 hh14 hh15)
                 ·exact False.elim (FQ.f14 _k14 26 bad h0 h12 h15 h2 h27 h28.2 h29 h32 h40.1 h41 h9 hh15 hh9)
                ·exact False.elim (FQ.f15 _k16 15 bad h0 h12 h15 h2 h27 h28.2 h29 h3 h32 h37.2 h40.1 hh11 hh13 hh14)
               ·exact False.elim (FQ.f15 _k16 16 bad h0 h10 h12 h15 h2 h27 h28.2 h29 h3 h30 h32 h37.1 h40.1 h42 hh13)
theorem cost8round71 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (site:g=0 → i+v>0 → e=0)
 (zr:Z5.Round71 true (e+u) (zh+(e+u)))
 (sn:u=0 → 0<n → 0<g → Z5.Round71 true (e+n) (zh+e)) :
 1003*c ≤ 359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=mid.shift
 have three:=mid.three
 have large:=mid.large
 simp [Z5.Round71] at zr
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz0,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h13 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h14 : 0 ≤ r-3*c := by clear * - cr;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h17 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h18 : 0 ≤ c-2*(c/2) ∧ 0 ≤ 1-c+2*(c/2) := by clear * - cn;omega
  have h19 : 0 ≤ k+i-3*c+2*(c/2) := by clear * - ck;omega
  have h21 : 0 ≤ 2*k-w-4*v+3*i-b-4*c+2*(c/2) := by clear * - cw;omega
  have h22 : 0 ≤ 2*(c/2)-c ∨ 0 ≤ c-2*(c/2)-1 := by clear * - cn;omega
  have h24 : 0 ≤ r-3*c+c-2*(c/2)-e := by clear * - cr er en eu;omega
  have h25 : 0 ≤ r-3*c+e-c+2*(c/2) := by clear * - cr er en eu;omega
  have h26 : 0 ≤ k+i-2*c-1 ∨ 0 ≤ 2*c-k-i := by clear * - ki;omega
  have h28 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h30 : 0 ≤ -c ∨ 0 ≤ r-4 ∨ 0 ≤ e-1 := by clear * - cr er en eu;omega
  have h31 : 0 ≤ (k-r+w+e)-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w+e)+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h33 : 0 ≤ D+1 := by clear * - lo;omega
  have h34 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h35 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h36 : 0 ≤ y+2 := by clear * - yl;omega
  have h37 : 0 ≤ -(k-r+w+e)+4*((k-r+w+e)/4) ∨ 0 ≤ 1-(k-r+w+e)+8*((k-r+w+e)/8) := by clear * - zr tw ord zd;omega
  have h38 : 0 ≤ 4*((k-r+w+e)/4)-8*((k-r+w+e)/8) ∧ 0 ≤ 4-4*((k-r+w+e)/4)+8*((k-r+w+e)/8) := by clear * - tw ord zd;omega
  have h39 : 0 ≤ k-a-2*g+2*w ∨ 0 ≤ 2*k-r+2*w := by clear * - shift;omega
  have h41 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h42 : 0 ≤ r+i-w := by clear * - wi;omega
  have h44 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
  have h46 : 0 ≤ D+k-r+w ∨ 0 ≤ D-k+r-w := by clear * - zl;omega
  have h47 : 0 ≤ -v ∨ 0 ≤ k-1+2*w ∧ 0 ≤ 1-k-2*w ∨ 0 ≤ 2*k-2-r+2*w := by clear * - three g0 vn iv ii;omega
  have h49 : 0 ≤ -i-v ∨ 0 ≤ -e := by clear * - site g0 ii vn;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c) := by clear * - bad71;omega
  rcases h26 with h26|h26
  ·rcases h44 with h44|h44
   ·rcases lt_or_ge (r) (1) with hh3|hh3
    ·exact False.elim (FQ.f12 _k11 1 bad h0 h1 h14 h26 h34.1 h34.2 h35 h36 h41.2 h42 h44 hh3)
    ·rcases lt_or_ge (w) (1) with hh4|hh4
     ·exact False.elim (FQ.f12 _k11 2 bad h0 h1 h14 h26 h34.1 h34.2 h35 h36 h41.2 h44 hh3 hh4)
     ·rcases h22 with h22|h22
      ·rcases h30 with h30|h30|h30
       ·exact False.elim (FQ.f12 _k11 3 bad h0 h1 h26 h30 h33 h34.2 h35 h36 h41.2 h42 h44 hh3)
       ·rcases lt_or_ge (((k-r+w+e)/4)) (1) with hh7|hh7
        ·exact False.elim (FQ.f13 _k12 25 bad h0 h1 h18.1 h25 h26 h30 h31.2 h33 h34.2 h36 h41.2 h44 hh7)
        ·exact False.elim (FQ.f13 _k12 26 bad h0 h1 h21 h24 h25 h33 h34.1 h35 h36 h41.2 h42 h44 hh7)
       ·exact False.elim (FQ.f13 _k12 27 bad h0 h1 h21 h22 h24 h26 h30 h34.2 h35 h36 h41.2 h42 h44)
      ·rcases lt_or_ge (((k-r+w+e)/4)) (1) with hh6|hh6
       ·exact False.elim (FQ.f13 _k12 28 bad h0 h1 h21 h22 h25 h26 h34.2 h35 h36 h41.2 h44 hh4 hh6)
       ·exact False.elim (FQ.f13 _k12 29 bad h0 h1 h21 h22 h24 h25 h34.2 h35 h36 h41.2 h42 h44 hh6)
   ·rcases h28 with h28|h28
    ·rcases lt_or_ge (v) (1) with hh3|hh3
     ·exact False.elim (FQ.f12 _k11 4 bad h0 h1 h26 h28 h34.1 h34.2 h35 h36 h41.2 h44.1 h44.2 hh3)
     ·rcases h46 with h46|h46
      ·exact False.elim (FQ.f12 _k11 5 bad h0 h1 h15 h28 h34.2 h35 h36 h4 h41.2 h44.1 h46 h6)
      ·rcases h49 with h49|h49
       ·exact False.elim (FQ.f2 _k1 2 h0 h49 hh3)
       ·rcases h47 with h47|h47|h47
        ·exact False.elim (FQ.f1 _k0 0 h47 hh3)
        ·exact False.elim (FQ.f11 _k10 1 bad h0 h15 h2 h28 h36 h41.2 h44.1 h46 h47.1 h49 hh3)
        ·exact False.elim (FQ.f11 _k10 2 bad h0 h1 h15 h28 h36 h4 h41.2 h44.1 h46 h47 h49)
    ·exact False.elim (FQ.f12 _k11 6 bad h0 h1 h14 h26 h28 h34.1 h34.2 h35 h36 h41.2 h44.1 h44.2)
  ·rcases lt_or_ge (((k-r+w+e)/4)) (0) with hh1|hh1
   ·rcases h39 with h39|h39
    ·exact False.elim (FQ.f13 _k12 30 bad h0 h1 h10 h12 h13 h15 h31.2 h34.1 h36 h39 h41.2 hh1)
    ·rcases h28 with h28|h28
     ·exact False.elim (FQ.f12 _k11 7 bad h0 h1 h15 h26 h28 h31.2 h34.1 h36 h39 h41.2 h5 hh1)
     ·rcases lt_or_ge (((k-r+w+e)/8)) (0) with hh4|hh4
      ·rcases h37 with h37|h37
       ·exact False.elim (FQ.f13 _k12 31 bad h0 h1 h13 h14 h19 h24 h28 h34.1 h35 h37 h39 h41.2 hh1)
       ·exact False.elim (FQ.f14 _k14 27 bad h0 h1 h13 h14 h18.1 h25 h28 h34.1 h34.2 h36 h37 h39 h41.2 hh4)
      ·exact False.elim (FQ.f2 _k1 3 h38.1 hh1 hh4)
   ·exact False.elim (FQ.f13 _k13 0 bad h0 h17 h19 h2 h21 h24 h26 h3 h34.1 h35 h41.2 hh1)
 have gp:0<g:=by omega
 have payT (kn:k=r-w) (lg:g-D≤r+i) (vr:v=1 → 2≤r) (un:u=0) (np:0<n) :
     1003*c ≤ 359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y:=by
  have near:=ny un np gp
  have sn:=sn un np gp
  simp [Z5.Round71] at sn
  have ch : a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n:=by
   by_cases h:2*g+3*c≤r+i
   ·right;omega
   by_cases hp:a+2*g≤w+r
   ·left;omega
   exact (strong gp (by omega) (by omega)).2.2
  have g32:g=32*(g/32):=by clear * - gd;omega
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ c := by clear * - cn;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h16 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h18 : 0 ≤ c-2*(c/2) ∧ 0 ≤ 1-c+2*(c/2) := by clear * - cn;omega
  have h19 : 0 ≤ k+i-3*c+2*(c/2) := by clear * - ck;omega
  have h21 : 0 ≤ 2*k-w-4*v+3*i-b-4*c+2*(c/2) := by clear * - cw;omega
  have h22 : 0 ≤ 2*(c/2)-c ∨ 0 ≤ c-2*(c/2)-1 := by clear * - cn;omega
  have h24 : 0 ≤ r-3*c+c-2*(c/2)-e := by clear * - cr er en eu;omega
  have h25 : 0 ≤ r-3*c+e-c+2*(c/2) := by clear * - cr er en eu;omega
  have h26 : 0 ≤ k+i-2*c-1 ∨ 0 ≤ 2*c-k-i := by clear * - ki;omega
  have h28 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h36 : 0 ≤ y+2 := by clear * - yl;omega
  have h41 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h42 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h43 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h44 : 0 ≤ e-i := by clear * - no ge;omega
  have h45 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h46 : 0 ≤ r+i-g+D := by clear * - lg;omega
  have h47 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr vn iv ii;omega
  have h48 : 0 ≤ 3*k-r+3*i-4*v-b-3*c := by clear * - kn cw;omega
  have h49 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h50 : 0 ≤ k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h51 : 0 ≤ y+2*e := by clear * - yl un en eu;omega
  have h52 : 0 ≤ -v ∨ 0 ≤ v-1 := by clear * - vn;omega
  have h53 : 0 ≤ -e ∨ 0 ≤ e-1 := by clear * - en;omega
  have h54 : 0 ≤ -i ∨ 0 ≤ i-1 := by clear * - ii;omega
  have h56 : 0 ≤ 3*k-r+3*i-4*v-b-4*c+2*(c/2) := by clear * - kn cw;omega
  have h57 : 0 ≤ r+i-3*c-2 ∨ 0 ≤ D-g ∨ 0 ≤ D+1-2*g+w+r-4*c := by clear * - ch ca near gd;omega
  have h58 : 0 ≤ y-D+8 := by clear * - near;omega
  have h59 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
  have h61 : 0 ≤ D+1-n := by clear * - near;omega
  have h62 : 0 ≤ D-2*(n/2) := by clear * - near;omega
  have h63 : 0 ≤ n-2*(n/2) ∧ 0 ≤ 1-n+2*(n/2) := by clear * - np;omega
  have h64 : 0 ≤ n-a-2*g+w+r ∨ 0 ≤ 2*n-2*g-3*c+r+i := by clear * - ch;omega
  have h65 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ 2*D+2-2*g+r+i-3*c := by clear * - ch ca near;omega
  have h67 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ r+i-3*c-6 ∨ 0 ≤ D-g+2 := by clear * - ch ca near gd;omega
  have h68 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ r+i-3*c-10 ∨ 0 ≤ D-g+4 := by clear * - ch ca near gd;omega
  have h70 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ r+i-3*c-18 ∨ 0 ≤ D-g+8 := by clear * - ch ca near gd;omega
  have h71 : 0 ≤ n+e-8*((n+e)/8) ∧ 0 ≤ 7-n-e+8*((n+e)/8) := by clear * - np;omega
  have h73 : 0 ≤ e-1 ∨ 0 ≤ 2*(n/2)-n ∨ 0 ≤ 1-n-e+8*((n+e)/8) := by clear * - sn en eu;omega
  have h74 : 0 ≤ D-g ∨ 0 ≤ g-n-2 ∨ 0 ≤ e-1 := by clear * - sn gd near en eu;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c) := by clear * - bad71;omega
  rcases h59 with h59|h59
  ·rcases h22 with h22|h22
   ·rcases h26 with h26|h26
    ·rcases h47 with h47|h47
     ·rcases h64 with h64|h64
      ·exact False.elim (FQ.f13 _k13 1 bad h0 h12 h15 h2 h3 h41 h45.2 h49 h58 h59 h6 h61 h64)
      ·exact False.elim (FQ.f13 _k13 2 bad h0 h1 h22 h24 h26 h45.2 h46 h47 h59 h6 h61 h64)
     ·rcases lt_or_ge (((r-e)/2)) (1) with hh4|hh4
      ·exact False.elim (FQ.f3 _k2 0 h16.2 h47 h6 hh4)
      ·rcases h28 with h28|h28
       ·exact False.elim (FQ.f12 _k11 8 bad h0 h1 h15 h16.1 h28 h46 h48 h50 h59 h6 hh4)
       ·rcases h64 with h64|h64
        ·exact False.elim (FQ.f13 _k13 1 bad h0 h12 h15 h2 h3 h41 h45.2 h49 h58 h59 h6 h61 h64)
        ·exact False.elim (FQ.f14 _k14 28 bad h0 h1 h16.1 h22 h24 h26 h28 h45.2 h59 h6 h61 h64 hh4)
    ·rcases h57 with h57|h57|h57
     ·exact False.elim (FQ.f8 _k7 1 h2 h24 h26 h3 h44 h48 h56 h57)
     ·exact False.elim (FQ.f12 _k11 9 bad h0 h2 h21 h22 h24 h26 h3 h49 h56 h57 h59)
     ·exact False.elim (FQ.f11 _k10 3 bad h0 h15 h2 h3 h41 h45.2 h49 h57 h58 h59 h6)
   ·rcases h64 with h64|h64
    ·exact False.elim (FQ.f13 _k13 1 bad h0 h12 h15 h2 h3 h41 h45.2 h49 h58 h59 h6 h61 h64)
    ·rcases h28 with h28|h28
     ·rcases h47 with h47|h47
      ·exact False.elim (FQ.f12 _k11 10 bad h0 h1 h19 h21 h22 h28 h45.2 h46 h47 h49 h59)
      ·exact False.elim (FQ.f12 _k11 11 bad h0 h1 h21 h22 h28 h46 h47 h50 h56 h59 h6)
     ·exact False.elim (FQ.f13 _k13 3 bad h0 h1 h19 h22 h24 h28 h45.2 h46 h59 h6 h61 h64)
  ·rcases h22 with h22|h22
   ·rcases h26 with h26|h26
    ·rcases h64 with h64|h64
     ·rcases lt_or_ge (r-3*c) (34) with hh4|hh4
      ·exact False.elim (FQ.f13 _k13 4 bad h0 h10 h12 h15 h2 h3 h41 h45.2 h58 h6 h61 h64 hh4)
      ·rcases h53 with h53|h53
       ·exact False.elim (FQ.f13 _k13 5 bad h0 h10 h12 h15 h2 h3 h48 h51 h53 h58 h61 h64 hh4)
       ·rcases lt_or_ge (((r-e)/2)) (17) with hh6|hh6
        ·exact False.elim (FQ.f4 _k3 0 h11 h16.2 h6 hh4 hh6)
        ·rcases lt_or_ge (k+i-2*c) (12) with hh7|hh7
         ·exact False.elim (FQ.f6 _k5 5 h2 h3 h48 hh4 hh7)
         ·rcases lt_or_ge (2*k-w-3*c+3*i-b-4*v) (1) with hh8|hh8
          ·rcases h52 with h52|h52
           ·rcases lt_or_ge ((D-g)) (-26) with hh11|hh11
            ·rcases lt_or_ge (((n/2)-(16*(g/32)))) (-13) with hh12|hh12
             ·rcases lt_or_ge ((((n+e)/8)-(4*(g/32)))) (-4) with hh13|hh13
              ·exact False.elim (FQ.f15 _k16 17 g32 bad h0 h12 h15 h2 h3 h36 h45.2 h58 h6 h61 h64 h71.2 h9 hh13)
              ·rcases lt_or_ge (((r-e)/2)) (18) with hh14|hh14
               ·exact False.elim (FQ.f16 _k17 2 g32 bad h1 h10 h12 h16.2 h36 h45.2 h52 h6 h61 h63.2 h64 h9 hh12 hh14 hh7)
               ·rcases lt_or_ge (w) (25) with hh15|hh15
                ·exact False.elim (FQ.f9 _k8 3 h0 h1 h16.1 h45.1 h52 h53 hh14 hh15 hh7 hh8)
                ·rcases lt_or_ge (k+i-2*c) (13) with hh17|hh17
                 ·rcases h54 with h54|h54
                  ·rcases lt_or_ge ((c/2)) (1) with hh19|hh19
                   ·exact False.elim (FQ.f7 _k6 1 h2 h21 h3 h54 hh15 hh17 hh19)
                   ·rcases lt_or_ge ((g/32)) (2) with hh20|hh20
                    ·exact False.elim (FQ.f15 _k16 18 g32 bad h0 h1 h12 h15 h18.1 h36 h45.2 h52 h6 h61 h64 hh19 hh20 hh7)
                    ·exact False.elim (FQ.f15 _k16 19 g32 bad h0 h12 h15 h18.1 h2 h3 h48 h58 h6 h61 h64 hh17 hh19 hh20)
                  ·exact False.elim (FQ.f14 _k14 29 bad h12 h15 h16.1 h2 h3 h36 h45.2 h54 h58 h6 h61 h64 hh14 hh7)
                 ·rcases lt_or_ge ((g/32)) (2) with hh18|hh18
                  ·exact False.elim (FQ.f14 _k14 30 g32 bad h0 h1 h12 h15 h36 h45.2 h52 h6 h61 h64 h9 hh17 hh18)
                  ·exact False.elim (FQ.f15 _k16 20 g32 bad h0 h12 h15 h2 h3 h45.2 h58 h6 h61 h64 h71.1 h9 hh13 hh18)
             ·exact False.elim (FQ.f4 _k3 1 g32 h62 hh11 hh12)
            ·exact False.elim (FQ.f11 _k10 4 bad h0 h1 h45.2 h52 h58 h6 h9 hh11 hh7 hh8)
           ·exact False.elim (FQ.f14 _k14 31 bad h0 h12 h15 h16.1 h2 h36 h41 h45.2 h52 h58 h6 h61 h64 hh6)
          ·exact False.elim (FQ.f13 _k13 6 bad h0 h10 h12 h2 h3 h36 h45.2 h58 h6 h61 h64 hh7 hh8)
     ·rcases h57 with h57|h57|h57
      ·rcases h53 with h53|h53
       ·rcases h74 with h74|h74|h74
        ·exact False.elim (FQ.f11 _k10 5 bad h0 h1 h15 h48 h5 h50 h57 h59 h74 h9)
        ·rcases h73 with h73|h73|h73
         ·exact False.elim (FQ.f1 _k0 1 h53 h73)
         ·exact False.elim (FQ.f13 _k13 7 bad h0 h1 h15 h48 h5 h50 h59 h62 h64 h73 h74 h9)
         ·rcases h67 with h67|h67|h67
          ·exact False.elim (FQ.f12 _k11 12 bad h0 h15 h2 h3 h41 h48 h53 h58 h61 h64 h67 h9)
          ·rcases lt_or_ge ((D-g)) (-3) with hh9|hh9
           ·rcases lt_or_ge ((((n+e)/8)-(4*(g/32)))) (0) with hh10|hh10
            ·rcases lt_or_ge (k+i-2*c) (5) with hh11|hh11
             ·exact False.elim (FQ.f11 _k10 6 g32 h2 h3 h44 h48 h5 h64 h73 hh10 hh11)
             ·rcases h43 with h43|h43
              ·rcases h70 with h70|h70|h70
               ·exact False.elim (FQ.f12 _k11 12 bad h0 h15 h2 h3 h41 h48 h53 h58 h61 h64 h70 h9)
               ·exact False.elim (FQ.f12 _k11 13 bad h0 h1 h15 h43 h48 h53 h58 h61 h64 h70 h9)
               ·exact False.elim (FQ.f12 _k11 14 bad h0 h1 h11 h43 h45.2 h58 h59 h61 h64 h70 hh11)
              ·exact False.elim (FQ.f1 _k0 2 h43 h53)
            ·exact False.elim (FQ.f6 _k5 6 g32 h53 h61 h71.1 hh10 hh9)
           ·exact False.elim (FQ.f11 _k10 7 bad h0 h1 h15 h4 h48 h5 h59 h67 h9 hh9)
          ·exact False.elim (FQ.f12 _k11 15 bad h0 h1 h15 h48 h5 h50 h59 h64 h67 h74 h9)
        ·exact False.elim (FQ.f1 _k0 1 h53 h74)
       ·rcases lt_or_ge (((r-e)/2)) (1) with hh6|hh6
        ·exact False.elim (FQ.f12 _k11 16 bad h1 h16.2 h26 h4 h45.2 h46 h49 h53 h57 h59 hh6)
        ·rcases h67 with h67|h67|h67
         ·exact False.elim (FQ.f12 _k11 17 bad h0 h15 h2 h3 h41 h48 h58 h6 h61 h64 h67 h9)
         ·rcases h54 with h54|h54
          ·rcases lt_or_ge (((r-e)/2)) (3) with hh9|hh9
           ·exact False.elim (FQ.f5 _k4 1 h11 h16.2 h54 h6 h67 hh9)
           ·rcases lt_or_ge (k) (3) with hh10|hh10
            ·exact False.elim (FQ.f8 _k7 2 h16.1 h2 h3 h45.1 h53 h54 h9 hh10 hh9)
            ·rcases lt_or_ge (2*k-w-3*c+3*i-b-4*v) (1) with hh13|hh13
             ·rcases lt_or_ge (w-c) (5) with hh14|hh14
              ·rcases lt_or_ge (r) (8) with hh16|hh16
               ·rcases h28 with h28|h28
                ·rcases h68 with h68|h68|h68
                 ·exact False.elim (FQ.f11 _k10 8 bad h0 h1 h41 h45.1 h53 h58 h59 h68 h9 hh14 hh16)
                 ·exact False.elim (FQ.f7 _k6 2 h54 h68 h9 hh13 hh16)
                 ·exact False.elim (FQ.f12 _k11 18 bad h0 h1 h15 h16.1 h28 h4 h48 h53 h59 h68 hh9)
                ·exact False.elim (FQ.f7 _k6 3 h0 h1 h28 h45.2 h67 hh10 hh13 hh16)
               ·rcases lt_or_ge (((r-e)/2)) (4) with hh17|hh17
                ·exact False.elim (FQ.f3 _k2 1 h16.2 h6 hh16 hh17)
                ·rcases lt_or_ge ((c/2)) (1) with hh18|hh18
                 ·exact False.elim (FQ.f10 _k9 1 h0 h1 h16.1 h22 h4 h53 h56 hh13 hh14 hh17 hh18)
                 ·rcases h28 with h28|h28
                  ·exact False.elim (FQ.f2 _k1 4 h18.1 h28 hh18)
                  ·exact False.elim (FQ.f13 _k13 8 bad h0 h1 h15 h18.1 h28 h48 h53 h59 h61 h64 h67 hh18)
              ·exact False.elim (FQ.f12 _k11 19 bad h0 h1 h15 h3 h48 h53 h59 h61 h64 hh10 hh14)
             ·exact False.elim (FQ.f13 _k13 9 bad h0 h1 h16.1 h4 h45.1 h53 h59 h61 h64 h67 hh13 hh9)
          ·exact False.elim (FQ.f12 _k11 20 bad h1 h15 h4 h48 h53 h54 h59 h61 h64 h67 h9)
         ·rcases h28 with h28|h28
          ·exact False.elim (FQ.f12 _k11 21 bad h0 h1 h15 h16.1 h28 h48 h50 h53 h59 h67 hh6)
          ·exact False.elim (FQ.f13 _k13 10 bad h0 h1 h16.1 h26 h28 h45.2 h53 h59 h61 h64 h67 hh6)
      ·exact False.elim (FQ.f12 _k11 22 bad h0 h1 h15 h18.1 h25 h26 h48 h5 h50 h57 h59)
      ·exact False.elim (FQ.f12 _k11 23 bad h0 h15 h2 h3 h41 h48 h57 h58 h6 h61 h64 h9)
    ·rcases h57 with h57|h57|h57
     ·exact False.elim (FQ.f8 _k7 1 h2 h24 h26 h3 h44 h48 h56 h57)
     ·exact False.elim (FQ.f12 _k11 24 bad h0 h1 h15 h18.1 h25 h46 h48 h5 h50 h57 h59)
     ·exact False.elim (FQ.f11 _k10 9 bad h15 h2 h26 h3 h41 h48 h57 h58 h59 h6 h9)
   ·rcases h65 with h65|h65
    ·exact False.elim (FQ.f12 _k11 25 bad h0 h11 h2 h21 h22 h3 h36 h41 h45.2 h58 h6 h65)
    ·rcases h57 with h57|h57|h57
     ·rcases h43 with h43|h43
      ·rcases h53 with h53|h53
       ·rcases h74 with h74|h74|h74
        ·exact False.elim (FQ.f12 _k11 26 bad h0 h1 h21 h22 h43 h5 h56 h57 h59 h74 h9)
        ·rcases h64 with h64|h64
         ·exact False.elim (FQ.f13 _k13 11 bad h0 h12 h15 h2 h3 h41 h48 h53 h58 h61 h64 h65 h9)
         ·rcases h73 with h73|h73|h73
          ·exact False.elim (FQ.f1 _k0 1 h53 h73)
          ·exact False.elim (FQ.f14 _k15 0 bad h0 h1 h11 h21 h22 h43 h5 h56 h59 h62 h64 h73 h74)
          ·rcases h67 with h67|h67|h67
           ·exact False.elim (FQ.f11 _k10 10 bad h0 h15 h2 h3 h41 h48 h53 h58 h65 h67 h9)
           ·rcases lt_or_ge ((((n+e)/8)-(4*(g/32)))) (0) with hh10|hh10
            ·exact False.elim (FQ.f15 _k16 21 g32 bad h0 h1 h11 h21 h22 h43 h5 h56 h59 h64 h65 h73 hh10)
            ·exact False.elim (FQ.f15 _k16 22 g32 bad h0 h1 h11 h21 h22 h43 h53 h56 h59 h61 h67 h71.1 hh10)
           ·exact False.elim (FQ.f13 _k13 12 bad h0 h1 h11 h21 h22 h43 h5 h56 h59 h64 h67 h74)
        ·exact False.elim (FQ.f1 _k0 1 h53 h74)
       ·exact False.elim (FQ.f12 _k11 27 bad h0 h1 h21 h22 h43 h46 h53 h56 h57 h59 h65)
      ·exact False.elim (FQ.f12 _k11 28 bad h0 h1 h21 h22 h43 h46 h50 h56 h57 h59 h65)
     ·exact False.elim (FQ.f12 _k11 29 bad h0 h1 h21 h22 h25 h46 h5 h50 h56 h57 h59)
     ·exact False.elim (FQ.f11 _k10 11 bad h0 h15 h2 h3 h41 h48 h57 h58 h6 h65 h9)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_cases away:2*g+3*c≤r+i ∨ a+2*g≤w+r
  case neg =>
   obtain ⟨un,np,_⟩:=strong gp (by omega) (by omega)
   have lo1:=ny un np gp
   exact payT (by clear * - un ord zz0;omega) (by clear * - gr ii lo1 np;omega) (by clear * - ge gr;omega) un np
  have ne:=away
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h13 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h28 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h34 : 0 ≤ r+i-w ∨ 0 ≤ r+2*g+2*i-2*w-e ∨ 0 ≤ 8*r+8*g+10*i+4-10*w-4*e := by clear * - large;omega
  have h35 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h39 : 0 ≤ r-g := by clear * - gr;omega
  have h44 : 0 ≤ r+i-2*g-3*c ∨ 0 ≤ w+r-a-2*g := by clear * - away;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c) := by clear * - bad71;omega
  rcases h44 with h44|h44
  ·exact False.elim (FQ.f12 _k11 30 bad h0 h1 h13 h15 h28.1 h28.2 h29 h30 h35 h4 h44 h9)
  ·rcases h34 with h34|h34|h34
   ·exact False.elim (FQ.f13 _k13 13 bad h0 h12 h15 h2 h28.1 h28.2 h29 h3 h30 h34 h35 h44 h9)
   ·exact False.elim (FQ.f13 _k13 14 bad h0 h12 h15 h2 h28.1 h28.2 h29 h3 h30 h34 h35 h39 h44)
   ·exact False.elim (FQ.f13 _k13 15 bad h0 h12 h15 h2 h28.1 h28.2 h29 h3 h30 h34 h35 h39 h44)
 ·exact payT kn (by clear * - lg;omega) vr un np
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ a-4*c := by clear * - ca;omega
  have h15 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h27 : 0 ≤ D+1 := by clear * - lo;omega
  have h28 : 0 ≤ D+(k-r+w+e)-4*((k-r+w+e)/4)+e ∧ 0 ≤ D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 ≤ y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h31 : 0 ≤ -(k-r+w+e)+4*((k-r+w+e)/4) ∨ 0 ≤ 1-(k-r+w+e)+8*((k-r+w+e)/8) := by clear * - zr tw ord zd;omega
  have h32 : 0 ≤ 4*((k-r+w+e)/4)-8*((k-r+w+e)/8) ∧ 0 ≤ 4-4*((k-r+w+e)/4)+8*((k-r+w+e)/8) := by clear * - tw ord zd;omega
  have h35 : 0 ≤ g-32 := by clear * - ge gd;omega
  have h39 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h41 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  by_contra! bad71
  have bad : 0 ≤ -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c) := by clear * - bad71;omega
  rcases h31 with h31|h31
  ·exact False.elim (FQ.f13 _k13 16 bad h0 h12 h15 h2 h28.1 h28.2 h29 h3 h31 h35 h39.1 h41 h9)
  ·rcases lt_or_ge ((k-r+w+e)/8) (6) with hh1|hh1
   ·exact False.elim (FQ.f14 _k15 1 bad h0 h10 h12 h15 h2 h27 h28.2 h29 h3 h30 h31 h35 h39.1 hh1)
   ·exact False.elim (FQ.f14 _k15 2 bad h0 h12 h15 h2 h27 h28.2 h29 h3 h30 h32.1 h35 h39.1 h41 hh1)
end ProximityPrize.SubmissionBinaryLower.T60

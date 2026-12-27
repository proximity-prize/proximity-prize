import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofE6463x524tr3
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F652_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def ih:=m 512 (a (k 2) z1)
def ii:=a (a (a (a (a (a (a (m 5366206415 (s v0 v1)) (m 3000 v1)) (m (-6332539600) v2)) (m 1392582201 v3)) (m 3482726670 (s v4 v5))) (m (-4875308471) v6)) (m (-3024158158) (s v7 v5))) (m 1173007845 v8)
def ij:=s (m 8 v3) (m 4 v7)
def ik:=s v4 v6
def il:=s (a (a (s (m 2 v4) v7) z1) v6) v12
def im:=m 2 (a (s v3 v4) v7)
def io:=s (a (m 5 (a (a ij v12) v6)) (m 15 v6)) (m 42 v0)
def ip:=s (a (m 3 v6) v2) (m 2 v0)
def iq:=s v12 v13
def ir:=s v1 v2
def it:=s (s (s (m 5 (a (a ij v11) v6)) (m 42 v0)) (k 16)) (m 15 v11)
def iu:=a z0 z1
def iv:=s v10 (m 2 v5)
def iw:=m 2 (a (k 170) z1)
def ix:=m 2 (a (k 171) z1)
def iy:=m 2 (a (k 209) z1)
def iz:=s (s ij (k 34)) (m 31 v0)
def iA:=s v5 v2
def iB:=s v8 v0
def iC:=a (m 3 v0) v7
def iD:=a (m 3 v0) v8
def iE:=s v0 v1
def cp:=L (k 2) v0
def bO:=L v0 z0
def fR:=E v0 z1
def gQ:=L iu v0
def bm:=L v1 z0
def ew:=L iE (m 2 z0)
def hM:=L (k 2) v1
def hT:=L (s v1 (m 2 v0)) (m 4 z0)
def i0:=L (a (k 685) z1) v1
def i7:=L (s v1 (m 2 v0)) (m 4 (k 171))
def eB:=L (a (k 680) z1) v1
def eJ:=L (s v1 (m 2 v0)) (m 4 (k 170))
def da:=L v0 (a z1 iE)
def eU:=L (a (k 5) z1) v0
def f2:=L iE (m 2 (k 2))
def t:=L v0 z1
def ff:=L (a (k 421) z1) v1
def fm:=L (s v1 v0) (m 2 (k 210))
def fy:=L (a (k 121) z1) v0
def fI:=L iE (m 2 (k 60))
def fS:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def g2:=L iu v2
def g:=L z0 v0
def gj:=L (k 2) (s (a (m 3 v1) v2) (m 2 v0))
def o:=L v2 z0
def gp:=L v1 v2
def gq:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def df:=L v3 z0
def gE:=L iu v1
def bT:=E v1 (s (a (m 2 v2) v3) v4)
def gR:=L iw (s v4 v0)
def bs:=E v2 (k 512)
def e3:=L v3 z1
def h0:=L (s (a (a (s (m 2 v4) v1) z1) v0) v3) z0
def ef:=E v0 (s (a (m 2 v1) v2) v3)
def dp:=E v1 (k 512)
def h9:=L ih (m 2 (a (s v4 v3) v0))
def hi:=L v4 (k 441)
def hq:=L v2 (k 128)
def hx:=L (a (k 412) z1) v3
def ds:=L (m 5 v1) (a (a (s (a (m 4 v2) (m 4 v3)) (m 2 v0)) (m 5 v4)) (k 2))
def hA:=L (s v3 v0) (m 2 (k 208))
def cD:=L v4 z0
def hB:=L (a (k 743) z1) v1
def hC:=L (k 2) (s (a (m 3 v0) v5) (m 2 v4))
def j:=L v5 z0
def hD:=L (a (k 746) z1) v1
def hE:=L v3 (k 421)
def cE:=L (a (a (s (s (s (m 8 v0) (m 4 v1)) (k 34)) (m 31 v2)) v3) v4) v5
def cF:=L v5 (k 663)
def dt:=L (a (k 442) z1) v0
def hF:=L (a (k 146) z1) v3
def bU:=L iu v4
def hG:=L v1 (k 748)
def hH:=L ih (m 2 (a ir v3))
def hI:=L (k 2) (s (a (m 3 v4) v5) (m 2 v0))
def hJ:=L v1 (k 440)
def hK:=L v3 (k 736)
def hL:=L (m 2 (a (k 203) z1)) (s v2 v4)
def cG:=L (k 512) v1
def du:=E v2 (s (a (m 2 v1) v3) v4)
def hN:=L (k 3) v3
def ey:=L (s v4 v0) (m 2 (k 171))
def hO:=L (a (k 341) z1) v5
def hP:=L (m 2 (a (s v5 v4) v2)) (m 512 (k 2))
def b4:=L z0 v1
def dv:=L (k 512) v2
def hQ:=G (m 2 (s (m 3 v3) (m 2 v2))) (a (m 3 (s v1 v4)) v0)
def hR:=E v5 (s (a (m 2 v2) v1) v3)
def hS:=L v5 (s (a (m 2 v3) v4) (m 4 v6))
def hU:=L (s v3 v0) (m 2 (k 170))
def ez:=L (k 2) (s (a (m 3 v0) v6) (m 2 v4))
def b8:=L (a v1 v0) z1
def hV:=L (a v1 v0) v3
def hW:=G (m 2 (s (m 3 v4) (m 2 v2))) (a (m 3 (s v5 v1)) v3)
def hX:=E v6 (s (a (m 2 v2) v5) v4)
def hY:=L (s v4 v3) (m 2 (k 170))
def hZ:=L (s (a (a (s (m 2 v4) v6) z1) v3) v5) z0
def bc:=L (a v1 v0) v2
def bd:=L (m 5 v3) (a (a (s (a (m 4 v4) (m 4 v5)) (m 2 v2)) (m 5 v1)) (k 2))
def b0:=E v4 (k 512)
def b9:=L ih (m 2 (a (s v6 v5) v3))
def cH:=L ix iA
def eA:=L v6 (k 426)
def i1:=L (a v2 v0) v3
def i2:=E v4 (s (a (m 2 v1) v5) v6)
def i3:=L (m 5 v4) (a (a (s (a (m 4 v1) (m 4 v6)) (m 2 v3)) (m 5 v2)) (k 2))
def i4:=L ix (s v6 v3)
def i5:=L (a (k 5) z1) v5
def i6:=L v6 (k 344)
def i8:=L iw iA
def dw:=L v6 (k 341)
def i9:=L v1 (s (a (m 2 v4) v0) (m 4 v5))
def cm:=L iw ik
def ia:=L (k 2) (s (a (m 3 v6) v5) (m 2 v0))
def ib:=L (s (a (a (s (m 2 v4) v1) z1) v6) v3) (s (a (m 3 v6) v5) (m 2 v0))
def ic:=L ih (m 2 (a (s v5 v3) v1))
def bn:=L v6 z0
def ie:=L iy (s v3 v0)
def ig:=L v5 (k 442)
def cq:=L (m 5 v1) (a (a (s (a (m 4 v2) (m 4 v4)) (m 2 v0)) (m 5 v5)) (k 2))
def dz:=L (k 2) (s (a (m 3 v0) v6) (m 2 v5))
def eC:=L v3 (k 121)
def eD:=L (a (k 736) z1) v1
def eE:=L (m 5 v0) (a (a (s (a (m 4 v1) (m 4 v2)) (m 2 v3)) (m 5 v4)) (k 2))
def eF:=L ih (m 2 (a iA v0))
def eG:=L (k 2) (s (a (m 3 v3) v6) (m 2 v4))
def eH:=L v5 (k 441)
def eI:=L (m 2 (a (k 206) z1)) (s v2 v3)
def dA:=L iE v0
def eK:=E v3 (s (a (m 2 v2) v0) v4)
def eL:=L (m 5 v3) (a (a (s (a (m 4 v2) (m 4 v4)) (m 2 v5)) (m 5 v6)) (k 2))
def dB:=L (m 2 (a (k 69) z1)) iE
def dC:=L iu v5
def eM:=L v4 (k 419)
def eN:=L (m 5 v2) (a (a (s (a (m 4 v1) (m 4 v4)) (m 2 v0)) (m 5 v5)) (k 2))
def eO:=L (a (k 140) z1) v3
def eP:=L (s v4 v0) (m 2 (k 209))
def dD:=L (m 2 (a (k 172) z1)) iA
def dE:=L v6 (k 340)
def dF:=L (m 2 (a (k 173) z1)) iA
def dG:=L v6 (k 339)
def dH:=L (m 2 (a (k 174) z1)) iA
def dI:=L v6 (k 338)
def eQ:=L (m 2 (a (k 175) z1)) iA
def eR:=L v6 (k 342)
def bP:=L ir v1
def cb:=L (k 512) v3
def eS:=L (a v4 v0) v5
def eT:=E v6 (s (a (m 2 v3) v1) v7)
def eV:=L (m 5 v6) (a (a (s (a (m 4 v3) (m 4 v7)) (m 2 v5)) (m 5 v4)) (k 2))
def eW:=L ix (s v7 v5)
def eX:=L (m 2 (a (k 2) z1)) ir
def eY:=L v7 (k 344)
def dJ:=E v1 (s (a (m 2 v6) v3) v7)
def eZ:=L (m 5 v1) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v2)) (k 2))
def db:=E v6 (k 512)
def f0:=L ih (m 2 (a (s v0 v7) v1))
def f1:=L (a (k 748) z1) v1
def cr:=E v4 (s (a (m 2 v3) v1) v5)
def dc:=L (m 5 v4) (a (a (s (a (m 4 v3) (m 4 v5)) (m 2 v0)) (m 5 v6)) (k 2))
def cs:=L (k 2) (s iC (m 2 v6))
def bq:=L v7 z0
def f3:=L (m 2 (a (k 63) z1)) ir
def f4:=L v5 (k 412)
def f5:=L ih (m 2 (a (s v6 v4) v1))
def f6:=L (k 2) (s iC (m 2 v5))
def f7:=L (a (k 128) z1) v3
def f8:=L v6 (k 440)
def dK:=L (m 2 (a (k 67) z1)) ir
def f9:=L v5 (k 416)
def ct:=L v1 (a z1 ir)
def cu:=E v3 (s (a (m 2 v4) v1) v5)
def dd:=L (m 5 v3) (a (a (s (a (m 4 v4) (m 4 v5)) (m 2 v0)) (m 5 v6)) (k 2))
def dL:=L ir (m 2 (k 69))
def fa:=L (a (k 744) z1) v3
def fb:=E v2 (s (a (m 2 v3) v0) v4)
def fc:=L (m 5 v2) (a (a (s (a (m 4 v3) (m 4 v4)) (m 2 v5)) (m 5 v6)) (k 2))
def fd:=E v3 (k 512)
def fe:=L ih (m 2 (a (s v7 v4) v2))
def fg:=L v7 (k 442)
def dM:=L (m 2 (a (k 71) z1)) ir
def fh:=L v5 (k 421)
def bQ:=L (a v2 v1) z1
def bR:=L z0 v3
def cv:=L z0 v4
def fi:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def fj:=L (k 512) v7
def fk:=E v6 (s (a (m 2 v7) v3) v8)
def fl:=L iB (m 2 (k 170))
def fo:=L (m 2 (a (s v5 v8) v6)) (m 512 (k 2))
def fp:=L (a v3 v0) v4
def fq:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def fr:=E v7 (s (a (m 2 v6) v1) v5)
def fs:=L iw (s v5 v4)
def ft:=L ih (m 2 (a (s v8 v5) v7))
def fu:=L ir (m 2 z1)
def fv:=L v8 (k 426)
def fw:=L (a (a (s (s (s (m 8 v1) (m 4 v2)) (k 34)) (m 31 v3)) v4) v0) v5
def fx:=L ik v4
def fz:=E v2 (s (a (m 2 v7) v4) v8)
def fA:=L (m 5 v2) (a (a (s (a (m 4 v7) (m 4 v8)) (m 2 v0)) (m 5 v3)) (k 2))
def fB:=L ih (m 2 (a (s v1 v8) v2))
def fC:=L iB (m 2 (k 209))
def fD:=L (m 2 (a (k 69) z1)) ik
def fE:=L (k 2) (s (a (m 3 v4) v8) (m 2 v2))
def cc:=L v8 z0
def fF:=L iy (s v7 v4)
def fG:=L v1 (k 746)
def fH:=L (k 2) (s (a (m 3 v7) v8) (m 2 v0))
def dN:=L v6 (k 441)
def fJ:=L ir (m 2 (k 63))
def fK:=L (m 2 (a (k 205) z1)) (s v5 v7)
def fL:=L (m 5 v0) (a (a (s (a (m 4 v1) (m 4 v3)) (m 2 v4)) (m 5 v5)) (k 2))
def fM:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v6) (m 4 v0)) v2) v4)) (m 15 v4)) (m 42 v5)) (k 21)) (m 15 v2)) (m 20 (s (a (m 3 v4) v7) (m 2 v5)))) (m 2 v8)
def fN:=L ih (m 2 (a (s v6 v3) v0))
def fO:=L (k 2) (s (a (m 3 v4) v7) (m 2 v5))
def fP:=L v8 (k 708)
def dO:=L ih (m 2 (a (s v7 v5) v3))
def fQ:=L (k 2) (s iD (m 2 v6))
def fT:=L v7 (k 441)
def dP:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v6) (m 4 v1)) v3) v0)) (m 15 v0)) (m 42 v5)) (k 21)) (m 15 v3)) (m 20 (s iC (m 2 v5)))) (m 2 v8)
def fU:=L (s v4 v0) (m 2 (k 208))
def fV:=L (a (k 441) z1) v6
def fW:=L v8 (k 696)
def fX:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v5) (m 4 v2)) v3) v0)) (m 15 v0)) (m 42 v6)) (k 21)) (m 15 v3)) (m 20 (s iC (m 2 v6)))) (m 2 v8)
def fY:=L ih (m 2 (a (s v5 v4) v2))
def fZ:=L (a (k 441) z1) v5
def g0:=L v2 (k 743)
def g1:=L v8 (k 699)
def g3:=L v3 (k 140)
def g4:=L (a (k 442) z1) v6
def g5:=L v8 (k 680)
def g6:=L v3 (a z1 (s v3 v6))
def g7:=E v1 (s (a (m 2 v7) v3) v8)
def g8:=E v7 (k 512)
def g9:=L iy (s v8 v4)
def ga:=L v5 (k 668)
def gb:=L (s v3 v6) (m 2 (k 71))
def cd:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def ce:=L (k 512) v6
def cf:=E v5 (s (a (m 2 v6) v7) v8)
def cg:=L (k 3) v7
def gc:=L iB (m 2 (k 171))
def ch:=L (m 2 (a (s v4 v8) v5)) (m 512 (k 2))
def gd:=L iB (m 2 (k 172))
def gf:=L iB (m 2 (k 173))
def gg:=L iB (m 2 (k 174))
def gh:=L iB (m 2 (k 175))
def gi:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v1) v0)) (m 15 v0)) (m 42 v6)) (k 21)) (m 15 v1)) (m 20 (s iD (m 2 v6)))) (m 2 v9)
def dQ:=L v9 (k 663)
def gk:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v6) (m 4 v4)) v1) v0)) (m 15 v0)) (m 42 v7)) (k 21)) (m 15 v1)) (m 20 (s iD (m 2 v7)))) (m 2 v9)
def gl:=L ih (m 2 (a (s v6 v5) v4))
def gm:=L (k 2) (s iD (m 2 v7))
def gn:=L v9 (k 668)
def go:=L v4 (k 746)
def N:=T (a (a ii (m 205723773 v9)) (m 213138988 v10)) z0
def b:=L z0 v8
def de:=L v6 z1
def i:=L z0 v2
def c:=L v1 v0
def B:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def q:=L z0 v9
def b5:=L (a (a v6 v0) v2) z1
def ci:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def W:=E (a (s v3 v4) v7) z0
def cw:=L (k 2) v10
def cj:=L iv (m 4 z0)
def l:=L z0 v6
def br:=L (m 4 iu) iv
def dR:=L v3 (n z1)
def dS:=L v6 v4
def b1:=L z0 v5
def dT:=L (a (n z1) z1) v3
def cx:=L (a v0 v2) z1
def dU:=L (m 2 iu) ik
def bx:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def bb:=L iu v6
def dV:=L (a v2 v5) z1
def dW:=L v5 (a v3 v0)
def b2:=L z1 v5
def b6:=L (m 2 v5) v10
def bf:=L v10 z0
def r:=L z0 v10
def gr:=L (m 2 v2) (a v3 v0)
def gs:=L z0 (a (a v3 v7) v0)
def gu:=L im (n (k 512))
def gv:=L (a v3 v1) v0
def gw:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v3)) v0)
def gx:=E v7 (s (a (m 2 v5) v6) v4)
def gy:=E v5 (k 512)
def gz:=L ih (m 2 (a (s v8 v4) v7))
def gA:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v0)) (m 4 v9)) (m 10 v2)) (m 48 v3)) (k 28)) v10
def gB:=L (s v9 (m 2 v2)) (m 4 (k 170))
def gC:=L v10 (k 658)
def bS:=L (a (s v11 (m 2 v7)) z1) v3
def cy:=L (a v4 (m 2 v7)) (m 2 v11)
def dg:=L iu v3
def gD:=L (s it (m 10 (a (s (s (m 7 v11) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def dX:=L (s it (m 20 (a (s (s (m 3 v11) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def gF:=L v11 (k 2)
def gG:=L (a (k 2) z1) v11
def gH:=L (a (a iz v11) v6) v9
def bG:=L v5 z1
def gI:=L (s (m 5 iz) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def gJ:=L (s (m 2 v7) (m 2 v0)) v11
def gK:=L (k 512) im
def d:=T (a (a (a (a ii (m 40000000120 v6)) (m 205723773 v9)) (m 213138988 v10)) (m 200 v11)) z0
def gL:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def gM:=L (m 2 v5) (a v4 v0)
def J:=L (k 512) v11
def f:=L (a v0 v2) v6
def gN:=L v7 (a v4 v0)
def V:=L im (m 512 (k 2))
def dh:=L (a (k 614) z1) v7
def gO:=L v3 (k 307)
def gP:=L (a (k 307) z1) v3
def U:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def h:=E v11 (k 512)
def bz:=L (m 4 (a (k 170) z1)) iv
def dY:=L (a (k 644) z1) v9
def b7:=L (a (k 426) z1) v3
def cz:=L (a (k 344) z1) v4
def bH:=L ix ik
def cA:=L (a (k 646) z1) v9
def dZ:=L v7 (k 685)
def e0:=L (a (k 685) z1) v7
def gS:=L (m 2 (a (k 205) z1)) ik
def gT:=L ik (m 2 (k 208))
def e1:=L (a (k 441) z1) v3
def gU:=L (a (k 416) z1) v4
def gV:=L v7 (k 743)
def gW:=L (a (k 699) z1) v9
def di:=L (a (k 442) z1) v3
def e2:=L (a (k 668) z1) v9
def dj:=L (m 2 (a (k 210) z1)) ik
def gX:=L v11 (a z1 (s v11 v12))
def gY:=L v3 (s v11 (m 2 v7))
def gZ:=L (s v11 v12) (m 2 z0)
def ck:=L z0 v12
def A:=L (a (a iz v12) v6) v9
def dk:=L (s v11 (k 512)) v8
def bt:=G (m 2 (s (m 3 v4) (m 2 v11))) (a (m 3 (s v12 v0)) v6)
def cB:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def e4:=L ik (m 2 (k 170))
def w:=L ih im
def x:=L (s (a (a (s (m 5 (a (a ij v12) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def e:=E v7 (s (a (m 2 v11) v12) v4)
def e5:=L ip il
def e6:=L (s (s (s io (k 31)) (m 15 v12)) (m 20 il)) (m 2 v9)
def e7:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v12) v0)
def dl:=L (a v4 z1) v7
def e8:=L im (m 512 z1)
def e9:=L v7 (k 614)
def ea:=L (m 512 (a z1 z1)) im
def cl:=L ik (m 2 (k 171))
def eb:=L iv (m 4 (k 170))
def ec:=L v10 (k 685)
def ed:=L v7 (k 683)
def ee:=L (a (k 683) z1) v7
def h1:=L (m 4 (a (k 171) z1)) iv
def eg:=L v10 (k 680)
def h2:=L ik (m 2 (k 172))
def h3:=L (m 2 (a (k 172) z1)) ik
def cC:=L v9 (k 644)
def eh:=L v12 (k 5)
def ei:=L v12 z1
def dm:=L (a (k 341) z1) v3
def ej:=L z0 (s (a (s (m 2 v4) v7) v6) v12)
def dn:=L (k 2) v12
def ek:=L ik (m 2 (k 205))
def h4:=L (s (s (s io (k 21)) (m 15 v12)) (m 20 il)) (m 2 v9)
def el:=L il ip
def bk:=L (s (s (s io (k 21)) (m 15 v12)) (m 20 ip)) (m 2 v9)
def bA:=L (k 2) ip
def h5:=L v12 (k 146)
def h6:=L v3 (k 440)
def em:=L (a (k 440) z1) v3
def h7:=L ik (m 2 (k 206))
def h8:=L (a (k 128) z1) v12
def ha:=L ik (m 2 (k 207))
def hb:=L v7 (k 744)
def hc:=L (m 2 (a (k 208) z1)) ik
def hd:=L v12 (k 140)
def he:=L (a (k 419) z1) v4
def en:=L (a (k 663) z1) v9
def hf:=L v12 (k 147)
def hg:=L (a (k 147) z1) v12
def hh:=L (s (s (a (m 5 (a (a ij v12) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def eo:=L (k 3) v12
def hj:=L v4 (k 411)
def hk:=L (a (k 342) z1) v3
def dq:=L (a v2 (m 3 v5)) v12
def hl:=E v11 (m 2 (k 512))
def hm:=E v8 v11
def hn:=E v11 (m 3 (k 512))
def ho:=L (m 2 v11) (m 3 v8)
def hp:=L (m 4 (k 512)) v8
def b3:=L v12 (a z1 iq)
def bl:=L iq (m 2 z1)
def dr:=L iq v12
def ep:=L (m 2 (a z1 z1)) iq
def er:=L v9 (k 646)
def es:=L iq (m 2 (k 2))
def hr:=L iq (m 2 (k 58))
def hs:=L ik (m 2 (k 203))
def ht:=L (m 2 (a (k 58) z1)) iq
def hu:=L iq (m 2 (k 67))
def hv:=L (m 2 (a (k 207) z1)) ik
def hw:=L iy ik
def hy:=L iq (m 2 (k 71))
def hz:=L (a (k 411) z1) v4
def et:=L (a (k 338) z1) v3
def eu:=L (a (k 339) z1) v3
def ev:=L (a (k 340) z1) v3
def y:Int:=205723773
def z:Int:=2346015690
def D:Int:=1173007845
def I:Int:=5366203415
def M:Int:=10732406830
def ba:Int:=213138988
def be:Int:=426277976
def bg:Int:=1234342638
def bh:Int:=1278833928
def bi:Int:=411447546
def bj:Int:=917137024
def bo:Int:=458568512
def bp:Int:=7038047070
def bu:Int:=2751411072
def bv:Int:=32290536
def bw:Int:=6332539600
def bB:Int:=1028618865
def bC:Int:=189578505
def bD:Int:=3024158158
def bE:Int:=617171319
def bF:Int:=799334609
def bI:Int:=106569494
def bJ:Int:=12665079200
def bK:Int:=148557916
def bL:Int:=4416740359
def bM:Int:=4655734115
def bN:Int:=609756104
def bV:Int:=130347285262
def bW:Int:=1392582201
def bX:Int:=26831017075
def bY:Int:=3519023535
def bZ:Int:=3958169247
def ca:Int:=5865039225
def cn:Int:=11681869886
def co:Int:=5507057661
def cI:Int:=10208983982
def cJ:Int:=10513862034
def cK:Int:=11730078450
def cL:Int:=1216882332
def cM:Int:=141393994766
def cN:Int:=14932213265
def cO:Int:=152439026
def cP:Int:=1827953474
def cQ:Int:=2045583968
def cR:Int:=2167938950
def cS:Int:=23234144828
def cT:Int:=239518288540
def cU:Int:=2655340072
def cV:Int:=282787989132
def cW:Int:=308149302142
def cX:Int:=320814381342
def cY:Int:=324746504336
def cZ:Int:=33375615460
def d0:Int:=36153310514
def d1:Int:=3655906748
def d2:Int:=379157010
def d3:Int:=4164600650
def d4:Int:=45579420217
def d5:Int:=53662034150
def d6:Int:=608441266
def d7:Int:=76804049525
def d8:Int:=8834652225
def d9:Int:=9874744104
def dx:Int:=109847522143
def dy:Int:=190771487233
@[reducible] def c0:List FQ.C:=[p [cp,bO] [1,1],p [bO,cp] [1,1],p [cp,fR] [1,1]]
@[reducible] def c1:List FQ.C:=[p [gQ,bm,ew] [1,1,1],p [bO,hM,hT] [2,1,1],p [bO,i0,i7] [2,1,1],p [bO,eB,eJ] [2,1,1],p [da,eU,f2] [1,1,1],p [da,cp,ew] [1,1,1],p [t,ff,fm] [1,1,1],p [da,fy,fI] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [t,fS,bm,g2] [3,1,1,2],p [g,gj,o,bm] [2,1,1,3]]
@[reducible] def c3:List FQ.C:=[p [t,gp,gq,df,gE] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [g,bT,gR,bs,e3,h0] [4,1,3,2,2,1],p [ef,dp,h9,hi,hq,hx] [2,4,1,2,2,4],p [t,ds,bs,hA,cD,hB] [2,1,4,4,5,5]]
@[reducible] def c5:List FQ.C:=[p [t,ds,bs,hC,j,hD,hE] [11,2,8,5,5,10,8],p [cE,cF,dt,hF,bU,hG,o] [1,1,8,1,1,4,31],p [g,hH,hI,j,hJ,hK,hL] [4,3,2,2,6,6,6],p [t,cG,du,hN,ey,hO,hP] [4,4,-2,2,4,2,1]]
@[reducible] def c6:List FQ.C:=[p [t,b4,dv,hQ,hR,hS,hU,ez] [80,24,34,7,-3,3,51,12],p [g,b8,dv,hV,hW,hX,hY,hZ] [6,4,2,2,2,3,3,3],p [g,b8,bc,bd,b0,b9,cH,eA] [10,4,6,2,8,5,2,10],p [g,cG,i1,i2,i3,i4,i5,i6] [5,6,5,-5,1,3,5,12],p [g,b8,bc,bd,i8,b0,dw,b9] [10,4,6,2,2,8,10,5],p [g,bT,i9,cm,bs,e3,ia,ib] [28,11,4,33,22,26,1,15],p [t,ds,bs,ic,ez,bn,ie,ig] [9,2,8,5,5,5,2,10],p [t,bT,cq,bs,dz,bn,eC,eD] [11,8,2,24,5,5,8,18],p [eE,dp,eF,eG,bn,eH,eI,cD] [2,8,5,2,2,10,2,6],p [dA,dv,eK,eL,dB,dC,eM,bn] [5,6,-5,1,5,2,9,5],p [t,cG,du,eN,dz,bn,eO,eP] [29,12,-10,2,5,5,10,18],p [g,b8,bc,bd,b0,cH,dw,b9] [10,4,6,2,8,2,10,5],p [g,b8,bc,bd,b0,dD,dE,b9] [10,4,6,2,8,2,10,5],p [g,b8,bc,bd,b0,dF,dG,b9] [10,4,6,2,8,2,10,5],p [g,b8,bc,bd,b0,dH,dI,b9] [10,4,6,2,8,2,10,5],p [g,b8,bc,bd,b0,dI,eQ,b9] [10,4,6,2,8,10,2,5]]
@[reducible] def c7:List FQ.C:=[p [g,b8,bc,bd,b0,dG,dH,b9] [10,4,6,2,8,10,2,5],p [g,b8,bc,bd,b0,dE,dF,b9] [10,4,6,2,8,10,2,5],p [g,b8,bc,bd,b0,dw,dD,b9] [10,4,6,2,8,10,2,5],p [g,b8,bc,bd,b0,cH,eR,b9] [10,4,6,2,8,2,10,5],p [g,b8,bc,bd,b0,cH,b9,eA] [10,4,6,2,8,2,5,10]]
@[reducible] def c8:List FQ.C:=[p [g,bP,cb,eS,eT,eV,eW,eX,eY] [5,5,6,5,-5,1,3,5,12],p [cE,dJ,eZ,db,f0,cF,bU,f1,o] [4,4,9,44,16,4,22,1,169],p [t,bP,cb,cr,dc,cs,bq,f3,f4] [11,10,12,-10,2,5,5,10,18],p [t,bT,cq,bs,f5,f6,bq,f7,f8] [22,-2,4,12,9,10,10,2,18],p [t,bP,cb,cr,dc,cs,bq,dK,f9] [11,10,12,-10,2,5,5,10,18],p [t,ct,cu,dd,b0,cs,bq,dL,fa] [11,8,8,2,24,5,5,8,18],p [dA,fb,fc,fd,fe,dB,dC,fg,bn] [2,-2,4,12,9,2,8,18,20],p [t,bP,cb,cr,dc,cs,bq,dM,fh] [11,10,12,-10,2,5,5,10,18]]
@[reducible] def c9:List FQ.C:=[p [t,b4,bQ,bR,cv,fi,fj,fk,fl,fo] [5,7,3,3,1,1,6,-3,5,1],p [g,ct,fp,fq,fr,fs,db,ft,fu,fv] [3,1,3,1,4,2,4,2,1,4],p [t,fw,fx,fz,fA,fB,cF,fC,fD,df] [7,1,9,-8,4,4,1,16,9,51],p [cE,dJ,db,fE,cc,cF,fF,dt,fG,o] [3,3,6,2,2,3,3,24,9,89],p [g,ct,cu,b0,b9,fH,cc,dN,fJ,fK] [8,6,6,12,3,4,4,6,6,12],p [ef,fL,dp,fM,fN,fO,bq,dN,fP,j] [-30,120,420,3,255,40,100,390,6,526],p [t,bP,cu,dd,b0,dO,fQ,cc,dK,fT] [22,2,-2,4,12,9,10,10,2,18],p [t,bT,cq,bs,dP,bq,fU,fV,j,fW] [62,-10,6,4,1,20,34,40,32,2],p [t,cG,du,fX,fY,bq,fZ,bn,g0,g1] [40,20,-10,1,5,20,30,2,40,2],p [t,bT,cq,bs,dP,bq,g3,g4,g5,j] [320,80,20,240,9,180,170,360,18,118],p [cE,g6,g7,g8,g9,dt,ga,bU,gb,o] [1,3,4,8,4,8,1,5,3,31],p [t,b4,bQ,bR,cd,ce,cf,cg,gc,ch] [5,7,3,1,1,6,-3,3,5,1],p [t,b4,bQ,bR,cd,ce,cf,cg,gd,ch] [5,7,3,1,1,6,-3,3,5,1],p [t,b4,bQ,bR,cd,ce,cf,cg,gf,ch] [5,7,3,1,1,6,-3,3,5,1],p [t,b4,bQ,bR,cd,ce,cf,cg,gg,ch] [5,7,3,1,1,6,-3,3,5,1],p [t,b4,bQ,bR,cd,ce,cf,cg,gh,ch] [5,7,3,1,1,6,-3,3,5,1]]
@[reducible] def c10:List FQ.C:=[p [t,ct,cu,dd,b0,gi,dO,cc,dQ,dL,bn] [160,130,40,100,480,9,180,180,18,130,518],p [t,bP,cb,cr,gk,gl,gm,cc,gn,dM,go] [43,30,80,-40,1,20,1,21,2,30,100]]
@[reducible] def c11:List FQ.C:=[p [N,b,de,i,c,B,q,b5,ci,W,cw,cj] [3,bY,7800,19087706144,cn,bL,bE,8833471718,5792445895,bM,5744010091,5104593127],p [N,b,l,i,cv,B,q,b5,ci,W,br,dR] [1,D,5873240627,25896968426,5808626659,I,y,10732403830,16145268,-2342045257,ba,cn],p [N,b,g,c,q,dS,b1,ci,W,br,cD,dT] [1,D,3000,I,y,1709038671,6300249064,3166269800,bD,ba,4416739959,bL],p [N,b,i,cx,c,B,q,W,br,j,bn,dU] [3,bY,7502814354,8833471718,cn,bL,bE,bM,639416964,96871608,8833479518,5792445895],p [N,b,i,c,q,b5,bx,W,br,bU,j,bb] [1,D,6917678477,I,y,4416737359,bL,-1392582201,ba,bo,bv,bZ],p [N,b,c,q,dV,dW,b5,ci,bx,W,br,b2] [1,D,I,y,998660017,4416737759,4416737359,bo,2600,3024155558,ba,6300244264],p [N,b,l,i,cv,B,q,b6,b5,W,bf,dR] [1,D,5857095359,25864677890,5824771927,I,y,229284256,10732403830,-2342045257,16145268,cn],p [N,b,g,c,q,r,dS,b1,ci,W,cD,dT] [1,D,3000,I,y,ba,1709038671,5873971088,3166269800,bD,4416739959,bL],p [N,b,i,cx,c,B,q,b6,W,bf,bn,dU] [3,bY,7502814354,8833471718,cn,bL,bE,687852768,bM,48435804,8833479518,5792445895],p [N,b,i,c,q,b6,b5,bx,W,bf,bU,bb] [1,D,6917678477,I,y,229284256,4416737359,bL,-1392582201,16145268,bo,bZ],p [N,b,de,c,q,r,b1,dW,b5,gr,gs,gu] [2,z,5200,M,bi,be,6459109965,7376246989,9750611742,1457233729,bj,3482726670],p [g,b4,i,gv,gw,gx,gy,gz,gA,ey,gB,gC] [19,21,6,21,55,180,140,60,3,30,12,3]]
@[reducible] def c12:List FQ.C:=[p [N,b,i,c,B,q,b6,b5,W,bf,bS,cy,df] [2,z,16586783626,5857095359,4875311471,bi,bo,9750616942,12757901835,bv,11584896990,5792448495,5792453695],p [N,b,de,c,q,b6,b5,bx,W,bf,bS,cy,dg] [3,bY,1960849213,16098610245,bE,687852768,6332533600,6332542600,5491342946,48435804,bu,1375705536,6917678477],p [N,b,i,c,q,b6,b5,bx,W,bf,bS,cy,dg] [2,z,1960849213,M,bi,bo,4875305471,4875311471,3007278893,bv,1834274048,bj,bZ],p [N,b,i,c,q,b6,b5,bx,W,bf,bS,gD,dg] [10,cK,3269644769,d5,1598669218,2292842560,28618286091,18988377339,25010259601,161452680,18342740480,229284256,29764711371],p [N,b,cx,c,B,b6,b5,W,bf,bS,cy,dX,gF] [6,bp,3779869901,30184877123,2012343367,1375705536,26165994231,115960644085,96871608,144978303317,70377431305,bE,38978551623],p [N,b,i,c,B,q,b6,b5,W,bf,bS,dX,gG] [63,73899494235,407792998098,211723060615,126347754530,10643614141,14444908128,301351974778,265751451370,1017151884,147128292133,1158491779,66033867603],p [N,b,l,i,cx,c,gH,bG,b6,gI,bx,gJ,gK] [54,63342423630,98709509196,0xfb874a24cc,720246821368,289774984410,10967720844,4570946904,10378602168,47120966,351008445786,10967720844,82413022123],p [d,b,l,cv,gL,c,B,q,r,gM,J,f,gN] [12,14076094140,372490112348,10302193645,804710633,57648369040,6746071940,2468685276,2557667856,bu,2400,49006187440,27934404690],p [d,b,i,b4,B,q,J,f,j,br,V,dh,gO] [3,bY,248340048403,24392287819,40490898064,bE,600,105374074947,96871608,639416964,5224090005,41866603600,66355869515],p [d,b,l,g,c,q,J,f,j,br,V,dh,gP] [1,D,28792152049,6332542600,I,y,200,bw,bv,ba,1741363335,bo,4875308871],p [d,b,l,g,c,f,U,h,j,bz,dY,b7,cz] [5,ca,150009076561,16541922210,bX,31662698000,bD,12096631632,161452680,1065694940,bB,6962911005,5317000718],p [d,b,l,g,c,J,f,j,bH,bz,b7,cA,dZ] [1,D,32274878719,6332542600,I,200,bw,bv,3482726670,ba,bW,y,bD],p [d,b,l,g,c,f,U,h,j,bz,b7,cA,e0] [2,z,61067030768,3958268525,M,bJ,1741363335,6965452940,64581072,be,2785164402,bi,2658500359],p [d,b,l,i,c,B,q,r,J,f,j,V,gS] [6,bp,204666098248,15005628708,23363739772,8833480718,bg,bh,1200,17666943436,bu,bM,11584891790],p [d,b,g,r,J,j,o,gT,e1,gU,bm,gV,gW] [1,D,5366206415,ba,200,bo,bw,35124691649,bW,38607418319,I,bD,y],p [d,b,g,r,U,h,j,o,di,e2,bb,bm,dj] [5,ca,11710241285,1065694940,bD,12096631632,2292842560,31662698000,6962911005,bB,186988775279,bX,5317000718]]
@[reducible] def c13:List FQ.C:=[p [d,b,l,c,bG,f,U,h,o,bz,dY,b7,cz] [5,ca,166550998771,bX,161452680,15120775790,bD,12096631632,16541922210,1065694940,bB,6962911005,5317000718],p [d,b,l,g,c,bG,J,bH,o,bz,b7,cA,dZ] [1,D,38607418319,3000,I,bv,200,3482726670,bw,ba,bW,y,bD],p [d,b,l,c,bG,f,U,h,o,bz,b7,cA,e0] [2,z,65025299293,M,64581072,8706810675,1741363335,6965452940,3958268525,be,2785164402,bi,2658500359]]
@[reducible] def c14:List FQ.C:=[p [N,b,i,c,q,b6,gX,b5,bx,W,bf,gY,bU,gZ] [2,z,1960849213,M,bi,bo,bZ,4875305471,4875311471,-6743333649,bv,bZ,8833475518,bZ],p [d,i,ck,c,A,b1,dk,J,f,bt,cB,e4,w,x] [4,192112286139,21584269963,21464813660,bN,297115832,4692031380,31237124072,66352948683,6636272973,37772373964,82457541930,9486968578,ba],p [d,i,ck,c,b6,dk,J,f,e,e4,w,bf,e5,e6] [2,84397353478,43942832900,M,bo,z,27169179622,67588419274,-12411581766,61608990832,co,bv,29474013404,y],p [d,b,i,b4,B,q,J,f,e7,dl,e,j,br,e8] [6,bp,538546700406,90651179238,39115192528,bg,83733208400,252614753494,41866603600,174578342630,-41866603600,193743216,bh,d7],p [d,b,l,g,ck,c,q,J,f,e,j,br,e9,ea] [2,z,57584304098,12665085200,9750617742,M,bi,19501235884,bJ,-9750617742,64581072,be,18584098460,bW],p [d,b,l,g,c,b1,f,bt,e,h,x,cl,eb,b7] [3,bY,90776319841,30291806853,16098610245,1137471030,18997618800,6110014753,21415900854,18391742096,bE,4796007654,1829268312,28864599363],p [d,b,l,g,c,b1,f,e,cm,h,x,b7,ec,ed] [1,D,34332116449,16207283704,I,1598669218,bw,bB,4511345535,2057237530,y,9621533121,bN,6110014753],p [d,b,i,c,b1,f,bt,e,h,x,cl,b7,ec,ee] [5,ca,70581781939,bX,7993346090,102244479939,50539400153,156761294784,111364987956,bB,129061472784,48107665605,3048780520,121068126694],p [d,b,l,i,c,A,f,e,cm,h,j,b7,h1,ed] [1,D,32641431902,44894363,I,y,6377433963,y,3688450443,411447346,bv,3038372385,ba,3641329477],p [d,b,i,c,A,b1,f,bt,e,h,x,cl,b7,ee] [5,ca,91008611423,bX,762195130,371394790,122671309423,37277204891,113925928478,78743036392,266423735,92323667518,23717421445,90427882468],p [d,b,l,g,c,b1,f,e,U,h,x,eg,b7,h2] [5,ca,159440552739,50486344755,bX,7993346090,31662698000,5143094325,6110014753,34726246662,bB,3048780520,48107665605,1883331337],p [d,b,l,g,c,b1,f,e,U,h,w,x,eg,h3] [10,cK,376610304204,4757358300,d5,15986692180,63325396000,10286188650,31463095748,146424758292,48107665605,2057237730,6097561040,15476403568],p [d,b,i,c,A,b1,f,e,h,w,x,bH,cC,eh] [2,z,cW,M,cJ,bK,cX,cM,cV,d4,bI,cT,cI,bV],p [d,b,i,c,A,f,e,U,h,j,w,bz,cC,cz] [366,429320871270,0xbc467003332,1964030449890,cY,0xde009407892,cY,0xf19e95500a,4800483750744,11818336176,1553828560127,78008869608,249451603418,556090770538],p [d,b,i,b4,B,q,r,J,f,e7,dl,e,j,e8] [6,bp,538546700406,90651179238,39115192528,bg,bh,83733208400,252614753494,41866603600,174578342630,-41866603600,bu,d7],p [d,b,l,g,ck,c,q,r,J,f,e,j,e9,ea] [2,z,57584304098,12665085200,9750617742,M,bi,be,19501235884,bJ,-9750617742,bj,18584098460,bW]]
@[reducible] def c15:List FQ.C:=[p [d,b,i,b4,B,q,r,f,e,h,j,ei,V,dh] [6,bp,496680096806,48784575638,80981796128,bg,bh,210748149894,132711739030,265423476860,bu,132711739030,d7,349156685260],p [d,b,l,i,ck,c,r,A,f,e,h,j,dm,V] [1,D,28952981459,44894363,23560483,I,ba,y,6377433963,182163290,364326380,bo,6703262345,1832444980],p [d,b,l,g,c,A,b1,f,e,cm,h,ei,w,x] [2,z,93760638520,8329201300,M,304878052,bK,bJ,18886186982,35338608900,37772373564,18048461460,4743484289,bI],p [d,b,l,g,c,r,f,e,cm,h,j,w,ej,e6] [2,z,54386965662,4024686734,M,be,bJ,9559834684,4305258518,19119668968,bj,co,7502596954,y],p [d,b,i,b4,B,q,r,J,f,e,j,dn,V,ek] [4,4692031380,127445331469,3426659987,24891473647,822895092,852555952,114014919810,53209595281,-57007459505,1834274048,57007459505,22106309245,87289171315],p [d,b,l,i,c,r,f,e,h,j,dn,e5,h4,w] [6,bp,184826972496,68365087938,32197220490,bh,79547276158,24374245534,48748489868,bu,8610517036,26813049380,bE,16521172983],p [d,b,i,b4,B,r,A,J,f,dl,e,j,el,V] [6,bp,241777447292,36441149258,68638369748,bh,bg,135373507012,74140301444,27994706984,-67686752906,bu,68921095544,59523252593],p [d,b,g,c,r,f,e,h,j,dn,el,bk,w,ej] [12,14076094140,243057914775,64394440980,2557667856,148960406657,48748491068,97496979736,5502822144,17221034072,48283078697,bg,33042345966,126596030217],p [d,b,c,r,A,e,h,j,w,bA,o,dQ,dj,h5] [34,39882266730,182450916110,7246725592,59222327172,860837098270,1721674189740,15591329408,260563206105,917946020166,1133252366566,52227718890,1500376217260,801614771098],p [d,b,c,r,e,U,h,j,bk,w,bA,o,h6,bb] [2,z,M,be,-2057237730,7311813896,25132779724,bj,y,12169519987,18485255513,35264810173,13324924652,21188293631],p [d,b,c,r,e,U,h,j,bk,bA,o,ek,em,bb] [10,cK,d5,2131389880,-10286188650,12220029506,28307738724,4585685120,bB,31578677630,115476450930,24339039974,55070576610,215467148038],p [d,b,r,J,e,U,j,bk,o,h7,h8,em,bm,bO] [14,16422109830,2983945832,332612982900,-324603845038,79148677494,6419959168,1440066411,117456882620,592440381634,310203180928,77098807254,75126847810,323496630482],p [d,b,c,r,e,U,h,j,bk,bA,o,e1,bb,ha] [10,cK,d5,2131389880,-10286188650,12220029506,28307738724,4585685120,bB,31578677630,115476450930,55070576610,215467148038,24339039974],p [d,b,c,r,J,e,j,bk,w,bA,o,hb,hc,bb] [2,z,M,be,4114475860,-2057237730,bj,y,co,205720773,16985275433,cS,15922330932,77325600991],p [d,b,g,r,e,h,j,bk,w,o,hd,bb,bm,he] [2,z,10320965284,be,21176907098,42353813796,bj,y,co,16779554660,cS,62020432378,M,39156475760],p [d,b,r,A,e,h,j,o,en,di,bb,bm,dj,hf] [31,36363243195,6607308628,5366206415,115213728558,230427450916,14215623872,196308727600,1011230548,86099699551,1317409902862,166352305865,223178255328,dx]]
@[reducible] def c16:List FQ.C:=[p [d,b,r,A,e,U,h,j,w,o,en,bb,bm,hg] [758,889139946510,161559352904,3671223170,-561832674138,790755308860,2039355735564,347594932096,542473546859,4800065016800,152267396764,28209698110832,4067582188570,565503897308],p [d,b,l,i,c,r,f,bt,e,U,h,j,w,hh] [6,bp,174471824956,82315227042,32197220490,bh,120310464642,15476403568,52600923894,9592015308,81664293548,bu,28864599363,bg],p [d,b,i,c,A,J,f,bt,e,b2,eo,cl,x,w] [4,4692031380,59908977265,21464813660,bN,26545092692,85239135665,25522459955,37772373964,297115832,40470456945,82457541930,ba,9486968578],p [d,b,i,b4,B,q,bG,J,f,e,cw,eo,V,hj] [6,bp,496680096806,48784575638,80981796128,bg,bu,432889893660,210748149894,-216444946230,bh,216444946230,d7,349156685260],p [d,b,l,c,B,A,f,e,h,b2,hk,o,x,V] [2,z,65234602880,9974092810,758314020,304878052,5852505940,837725522,1675450644,bK,15773519400,3779317180,bI,3901589431],p [d,b,l,g,c,e,U,h,b2,o,x,w,eb,b7] [2,z,78701297900,3762796028,M,2057237730,3197338436,16903828804,758314020,bJ,bi,1883331337,1219512208,15476403568],p [d,b,i,c,A,f,e,h,b2,bH,x,w,cC,eh] [2,z,cW,M,cJ,cX,cM,cV,bK,cT,bI,d4,cI,bV],p [d,b,i,c,A,bG,f,e,U,h,w,bz,cC,cz] [366,429320871270,0xbc467003332,1964030449890,cY,11818336176,0xde009407892,cY,0xf19e95500a,4800483750744,1553828560127,78008869608,249451603418,556090770538],p [d,l,i,c,B,q,r,dq,f,bt,e,cB,hl,hm] [6,dy,23252234919,28019473887,4177746603,bg,bh,bj,23239814575,3263151914,8872318718,5094883627,-2346018490,-7038047070],p [d,l,i,c,B,q,r,dq,f,bt,e,cB,hn,ho] [6,dy,23252234919,28019473887,4177746603,bg,bh,bj,23239814575,3263151914,8872318718,5094883627,-2800,z],p [d,l,i,c,B,q,b6,dq,dk,f,bt,e,cB,hp] [6,dy,28367570631,28019473887,4177746603,bg,bh,64581072,4692028580,22387258623,2410595962,7167206814,6799995531,2346018490]]
@[reducible] def c17:List FQ.C:=[p [d,b,l,g,c,A,b1,b3,f,e,h,w,x,bl,bH] [2,z,93760638520,8329201300,M,304878052,bK,18048461460,bJ,18886186982,37772373564,4743484289,bI,18048461460,35338608900],p [d,b,i,c,A,b1,dr,J,f,e,U,w,x,ep,cl] [6,bp,102624695875,32197220490,914634156,445673748,73466915395,39817639038,140619933475,-70953738829,25522459955,14230452867,319708482,73466915395,123686312895],p [d,b,i,c,A,b1,b3,f,e,h,w,x,bH,er,es] [2,z,cW,M,cJ,bK,bV,cX,cM,cV,d4,bI,cT,cI,bV],p [d,b,g,c,r,b3,e,U,h,j,bk,w,bA,o,hr] [54,63342423630,674537627702,289774984410,11509505352,39974773956,-15570644754,117469427280,438736408812,24762699648,5554541871,148690556847,636496842922,0xfdadee9036,39974773956],p [d,b,c,r,dr,e,U,h,j,bk,w,bA,o,hs,ht] [58,68034455010,311239798070,12362061304,331807258178,-391467152348,201119491638,21543650256,26596973696,5965989417,159704672169,508764631512,995371716652,674537627702,331807258178],p [d,b,c,r,b3,e,h,j,bk,w,bA,o,hu,bb,hv] [2,z,M,be,cS,21176907098,42353813796,bj,y,co,205720773,16985275433,cS,100559745819,39156475760],p [d,b,r,A,b3,e,h,j,o,hw,di,e2,bb,hy,bm] [31,36363243195,6607308628,5366206415,dx,115213728558,230427450916,14215623872,196308727600,223178255328,86099699551,1011230548,1317409902862,dx,166352305865],p [d,b,l,c,B,q,dV,b3,f,e,h,b2,cw,bl,hz] [2,z,67464224896,9339824629,bW,bi,4309591994,bM,2785158402,bM,9311467830,3392454970,be,bM,11621187455],p [d,b,l,g,c,b3,e,h,b2,bl,et,o,x,cj,V] [1,D,d0,d9,I,bF,cP,d1,d2,bF,cN,bw,y,bN,cU],p [d,b,l,c,A,b3,f,e,h,b2,bl,et,o,x,V] [1,D,cZ,I,cO,bC,cR,d6,cL,74278958,bC,d8,d3,53284747,cQ],p [d,b,l,g,c,b3,e,h,b2,bl,eu,o,x,cj,V] [1,D,d0,d9,I,bF,cP,d1,d2,bF,cN,bw,y,bN,cU],p [d,b,l,c,A,b3,f,e,h,b2,bl,eu,o,x,V] [1,D,cZ,I,cO,bC,cR,d6,cL,74278958,bC,d8,d3,53284747,cQ],p [d,b,l,g,c,b3,e,h,b2,bl,ev,o,x,cj,V] [1,D,d0,d9,I,bF,cP,d1,d2,bF,cN,bw,y,bN,cU],p [d,b,l,c,A,b3,f,e,h,b2,bl,ev,o,x,V] [1,D,cZ,I,cO,bC,cR,d6,cL,74278958,bC,d8,d3,53284747,cQ],p [d,b,l,g,c,b3,e,h,b2,bl,dm,o,x,cj,V] [1,D,d0,d9,I,bF,cP,d1,d2,bF,cN,bw,y,bN,cU],p [d,b,l,c,A,b3,f,e,h,b2,bl,dm,o,x,V] [1,D,cZ,I,cO,bC,cR,d6,cL,74278958,bC,d8,d3,53284747,cQ]]
@[reducible] def c18:List FQ.C:=[p [d,b,l,i,c,B,q,bG,dr,J,f,e,cw,ep,V] [2,z,62815749914,9635832952,7015587138,3716819692,bi,bj,2316978358,4633957116,7433633384,-2316978358,be,2316978358,2324237491],p [d,b,i,c,A,b3,f,e,h,b2,bH,x,w,er,es] [2,z,cW,M,cJ,bV,cX,cM,cV,bK,cT,bI,d4,cI,bV]]
end _F652_0
private theorem _k0:FQ.allOk 1 _F652_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F652_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F652_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F652_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F652_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F652_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _F652_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 7 _F652_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 8 _F652_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 9 _F652_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 10 _F652_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 11 _F652_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 12 _F652_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 12 _F652_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 13 _F652_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 13 _F652_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 13 _F652_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 14 _F652_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 14 _F652_0.c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE6463x524tr3:EvenRules53 512 ⟨5366206415,3000,-6332539600,1392582201,3482726670,-4875308471,-3024158158,0,1173007845,40000000120,205723773,213138988,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u3:=h.pay.pos;have u6:=h.q.hv.1;have u7:=h.q.hv.2;have u8:=h.q.hc;have k7:=h.bi;have k9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·exact FQ.g11 _k11 0 u8 h.q.he.2 u6 k7 k9 u3 ez ezr q2 q1 q0
    ·rcases step53 r (0) with q5|q5
     ·rcases step53 k (-1) with q4|q4
      ·exact FQ.g11 _k11 1 u8 h.q.he.1 u6 h.q.hr k9 u3 ez ezr q2 q0 q4
      ·exact FQ.g11 _k11 2 u8 h.q.hi k7 u3 re un ezr q2 q0 q5 q4
     ·rcases h.uCases with q4|⟨q4,y5,o6,o1,w1⟩
      ·rcases step53 e (0) with q7|q7
       ·rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
        ·exact False.elim (FQ.f2 _k1 0 q5 q7 q6)
        ·exact FQ.g11 _k11 3 u8 u6 u7 k7 k9 u3 q2 q0 q4 q7 q6
       ·exact FQ.g11 _k11 4 u8 u6 k7 u3 ez erz q2 q0 q5 q4 q7
      ·exact FQ.g11 _k11 5 u8 k7 u3 uv uk ez ezr erz q2 q0 q4
   ·rcases step53 r (0) with q0|q0
    ·rcases step53 k (-1) with q5|q5
     ·exact FQ.g11 _k11 6 u8 h.q.he.1 u6 h.q.hr k9 u3 ut ez q2 q1 q5
     ·exact FQ.g11 _k11 7 u8 h.q.hi k7 u3 h.pay.pole.1 re un ezr q2 q0 q5
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·exact FQ.g13 _k14 0 u8 u6 k7 u3 ut ay ez erz q2 q1 j1 q0 q5
     ·rcases step53 e (0) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
       ·exact False.elim (FQ.f2 _k1 0 q0 q4 q7)
       ·exact FQ.g11 _k11 8 u8 u6 u7 k7 k9 u3 ut q2 q1 q4 q7
      ·exact FQ.g11 _k11 9 u8 u6 k7 u3 ut ez erz q2 q1 q0 q4
   ·rcases step53 k (0) with q0|q0
    ·exact FQ.g12 _k12 0 u8 u6 k7 k9 u3 ut ez q2 q1 j1 y0 q0
    ·exact FQ.g12 _k12 1 u8 h.q.he.2 k7 u3 ut ez erz q2 q1 j1 y0 q0
   ·rcases step53 k (0) with q0|q0
    ·exact FQ.g12 _k12 0 u8 u6 k7 k9 u3 ut ez q2 q1 j1 y0 q0
    ·exact FQ.g12 _k12 2 u8 u6 k7 u3 ut ez erz q2 q1 j1 y0 q0
   ·rcases step53 k (0) with q0|q0
    ·exact FQ.g12 _k12 0 u8 u6 k7 k9 u3 ut ez q2 q1 j1 y0 q0
    ·exact FQ.g12 _k12 2 u8 u6 k7 u3 ut ez erz q2 q1 j1 y0 q0
   ·rcases step53 k (0) with q0|q0
    ·exact FQ.g12 _k12 0 u8 u6 k7 k9 u3 ut ez q2 q1 j1 y0 q0
    ·exact FQ.g12 _k12 3 u8 u6 k7 u3 ut ez erz q2 q1 j1 y7 q0
   ·rcases step53 a (2) with q0|q0
    ·exact FQ.g12 _k12 4 u8 u7 k7 k9 ut ez q2 q1 j1 y0 y7 q0
    ·exact FQ.g12 _k12 5 u8 u6 k7 k9 u3 ut ez q2 q1 j1 y7 q0
  ·exact FQ.g12 _k12 6 u8 h.q.he.1 u6 u7 k7 h.pay.floor um ut rb erz az q2
  ·exact FQ.g11 _k11 10 u8 h.q.he.2 k7 u3 h.pay.pole.1 un uk ez kz kwz q2
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact FQ.g12 _k12 7 h.q.hc h.q.he.1 h.q.hr h.q.hs h.bi h.so h.pay.pos h.pay.pole.1 ur hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u0:=h.pay.pole.1;have u2:=h.pay.floor;have u3:=h.pay.pos;have u4:=h.q.he.1;have u5:=h.q.he.2;have u6:=h.q.hv.1;have u7:=h.q.hv.2;have u8:=h.q.hc;have k0:=h.q.hi;have k2:=h.q.ha;have k7:=h.bi;have k8:=h.b0;have k9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (170) with q2|q2
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·exact False.elim (FQ.f9 _k9 0 u5 u6 u7 k2 k8 k9 hg high.eq q2 q1)
   ·rcases h.mains60 high.toHigh53 with ⟨q0,j3⟩|⟨q0,j3,o7,o4⟩|⟨q0,j3,o7,o4⟩|⟨q0,j3,o7,o4,w4⟩|⟨q0,j3,o7,o4,w4⟩
    ·rcases h.cash67 with q5|⟨q5,y3⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q5)
     ·exact FQ.g13 _k14 1 u6 k2 k7 u2 un cm hg ie lm high.w2 q2 q1 y3
    ·exact FQ.g13 _k14 2 u6 k2 k7 ut cm hg ie high.eq q2 q1 q0 o7 o4
    ·exact False.elim (FQ.f7 _k6 0 u5 k2 hg lm high.eq high.w2 q2 j3)
    ·exact False.elim (FQ.f7 _k6 1 u6 u7 hg ie lm high.eq q2 j3)
    ·exact False.elim (FQ.f7 _k6 1 u6 u7 hg ie lm high.eq q2 j3)
  ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
   ·rcases h.uCases with q0|⟨q0,j3,o7,o4,w4⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q5,y3⟩|q5|⟨q5,y3,o5,o0⟩|⟨q5,y3,o5,o0⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·exact False.elim (FQ.f2 _k1 1 q0 q5 q4)
      ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
       ·rcases step53 w (614) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (1) with q3|q3
         ·exact FQ.g13 _k14 3 u8 u6 k8 k9 u3 hg ie la hw high.eq q0 q4 q3
         ·exact FQ.g13 _k14 4 u8 u4 k0 k2 k7 u3 hg ie high.eq q0 q4 q6 q3
        ·rcases step53 k (307) with q3|q3
         ·exact FQ.g12 _k12 8 u8 u6 k8 k9 u3 hg ie q0 q4 q7 q6 q3
         ·exact FQ.g12 _k12 9 u8 u4 k0 k7 u3 hg ie q0 q4 q7 q6 q3
       ·rcases h.cash67 with q6|⟨q6,j8⟩
        ·exact False.elim (FQ.f1 _k0 0 q5 q6)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
         ·rcases splitGap53 h.q.hp (by decide) (171) with q8|q8
          ·rcases splitGap53 h.modT (by decide) (170) with q9|q9
           ·rcases step53 p (658) with j0|j0
            ·exact False.elim (FQ.f11 _k11 11 u4 u6 un ie lm high.eq q1 q7 j8 q8 q9 j0)
            ·rcases step53 k (426) with j4|j4
             ·exact False.elim (FQ.f9 _k9 1 u6 ay ie lm high.eq q2 q1 q7 q3 j4)
             ·exact FQ.g13 _k14 5 u8 u4 k0 k7 un ie lm high.eq q1 j8 q8 q9 j4
           ·rcases step53 k (426) with j0|j0
            ·exact False.elim (FQ.f9 _k9 1 u6 ay ie lm high.eq q2 q1 q7 q3 j0)
            ·rcases step53 T (685) with j4|j4
             ·rcases step53 w (683) with j2|j2
              ·exact FQ.g13 _k14 6 u8 u4 k0 k7 un ie high.eq q2 q1 j8 j0 j4 j2
              ·exact FQ.g13 _k14 7 u8 u6 k7 un ie lm high.eq q1 j8 q8 j0 j4 j2
             ·rcases splitGap53 h.modT (by decide) (171) with j2|j2
              ·exact False.elim (FQ.f2 _k1 2 q0 j4 j2)
              ·rcases step53 w (683) with j5|j5
               ·exact FQ.g13 _k14 8 u8 u4 u6 k7 u2 ie high.eq q2 q1 q0 j0 j2 j5
               ·exact FQ.g13 _k14 9 u8 u6 k7 u2 un ie lm high.eq q1 j8 q8 j0 j5
          ·exact FQ.g14 _k17 0 u8 u4 k0 k7 u2 un ay ie high.eq q1 q7 j8 q3 q8
         ·rcases splitGap53 h.q.hp (by decide) (171) with q8|q8
          ·exact FQ.g14 _k17 1 u8 u6 k7 u2 un ya hg ie high.eq high.w5 q7 j8 q3 q8
          ·rcases step53 T (680) with q9|q9
           ·rcases step53 k (426) with j0|j0
            ·exact False.elim (FQ.f7 _k6 2 u6 u7 ie high.w5 q1 q7 q8 j0)
            ·rcases splitGap53 h.q.hp (by decide) (172) with j4|j4
             ·exact FQ.g13 _k14 10 u8 u4 k0 k7 un ie high.eq high.w5 q1 j8 q9 j0 j4
             ·exact FQ.g13 _k14 11 u8 u4 k0 k7 un ie high.eq high.w5 q1 q7 j8 q9 j4
           ·rcases splitGap53 h.modT (by decide) (170) with j0|j0
            ·exact False.elim (FQ.f2 _k1 3 q0 q9 j0)
            ·rcases step53 p (644) with j4|j4
             ·rcases step53 a (5) with j2|j2
              ·exact FQ.g13 _k14 12 u8 u6 k7 u2 un ie high.eq q1 q7 j8 q8 j4 j2
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j5|j5
               ·exact False.elim (FQ.f2 _k1 4 ay j2 j5)
               ·rcases step53 r (344) with j6|j6
                ·exact False.elim (FQ.f7 _k6 3 u6 hg ie high.eq high.w5 q8 j2 j6)
                ·exact FQ.g13 _k14 13 u8 u6 k7 u2 ie high.eq high.w5 q1 q0 q7 j0 j4 j6
             ·rcases step53 k (426) with j2|j2
              ·exact False.elim (FQ.f7 _k6 2 u6 u7 ie high.w5 q1 q7 q8 j2)
              ·rcases step53 p (646) with j5|j5
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j6|j6
                ·exact FQ.g14 _k17 2 u8 u6 k7 u2 un ay ie high.eq q1 q7 j8 q8 j5 j6
                ·rcases step53 r (344) with j7|j7
                 ·exact False.elim (FQ.f8 _k8 0 u6 ya hg ie high.eq high.w5 q8 j6 j7)
                 ·exact FQ.g12 _k12 10 u8 u4 k0 k7 ie high.w5 q1 q0 j0 j4 j2 j7
               ·rcases step53 w (685) with j6|j6
                ·exact FQ.g12 _k12 11 u8 u4 k0 k7 hg ie q0 q8 j0 j2 j5 j6
                ·exact FQ.g12 _k12 12 u8 u4 k0 k7 ie high.w5 q1 q0 j0 j2 j5 j6
     ·rcases step53 k (341) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
       ·rcases step53 w (614) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (1) with q3|q3
         ·exact FQ.g13 _k14 14 u8 u6 k8 k9 u3 u0 hg ie la hw high.eq q0 q3
         ·exact FQ.g13 _k14 15 u8 u4 k0 k2 k7 u3 u0 hg ie high.eq q0 q6 q3
        ·exact FQ.g13 _k15 0 u8 u6 k8 k9 u3 u0 ie high.eq q1 q0 q5 q7 q6
       ·exact False.elim (FQ.f7 _k6 4 u6 u7 ie high.w5 q2 q1 q4 q7)
      ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
       ·exact FQ.g13 _k15 1 u8 u4 u6 k2 k7 u0 u2 ie high.eq q1 q0 q4 q7
       ·rcases h.mains60 high.toHigh53 with ⟨q6,j8⟩|⟨q6,j8,t2,t3⟩|⟨q6,j8,t2,t3⟩|⟨q6,j8,t2,t3,w6⟩|⟨q6,j8,t2,t3,w6⟩
        ·rcases h.cash67 with q3|⟨q3,y9⟩
         ·exact False.elim (FQ.f1 _k0 0 q6 q3)
         ·exact FQ.g13 _k15 2 u8 u4 k0 k7 u2 un ie high.eq q2 q1 q5 q7 y9
        ·exact FQ.g13 _k15 3 u8 u4 k0 k7 u0 ie high.eq q2 q1 q0 q7 j8 t3
        ·exact False.elim (FQ.f7 _k6 5 k0 high.eq high.w2 q2 q1 q5 j8 t2)
        ·exact False.elim (FQ.f5 _k4 0 u4 high.eq q2 q1 q5 j8)
        ·exact False.elim (FQ.f5 _k4 0 u4 high.eq q2 q1 q5 j8)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exact False.elim (FQ.f2 _k1 5 ay y3 q4)
      ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
       ·rcases splitGap53 h.q.hp (by decide) (205) with q6|q6
        ·exact FQ.g13 _k15 4 u8 u6 k8 k9 u3 u0 hg ie high.eq q0 y3 q7 q6
        ·exact FQ.g12 _k12 13 u8 u4 u6 k7 k9 u3 u0 hg ie q0 q7 q6
       ·exact FQ.g13 _k15 5 u8 u4 u6 k7 u0 ie high.eq q1 q0 y3 o5 o0 q7
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exact False.elim (FQ.f2 _k1 5 ay y3 q4)
      ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
       ·exact FQ.g13 _k15 6 u8 u6 k8 k9 u0 u2 hg ie hw high.eq q0 o5 q7
       ·rcases h.mains60 high.toHigh53 with ⟨q6,j8⟩|⟨q6,j8,t2,t3⟩|⟨q6,j8,t2,t3⟩|⟨q6,j8,t2,t3,w6⟩|⟨q6,j8,t2,t3,w6⟩
        ·exact False.elim (FQ.f1 _k0 1 q5 q6)
        ·exact FQ.g13 _k15 7 u8 k0 k7 u0 ie high.eq q1 q0 y3 o5 o0 q7 j8
        ·rcases h.vCases with q3|⟨q3,y9,w9,t8,x1,x3⟩
         ·rcases step53 p (663) with q8|q8
          ·rcases splitGap53 h.q.hp (by decide) (209) with q9|q9
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (69) with j0|j0
            ·rcases step53 b (0) with j4|j4
             ·rcases step53 i (0) with j2|j2
              ·exact False.elim (FQ.f10 _k10 0 u5 ay high.eq high.w5 q1 o0 q7 q3 q8 j0 j2)
              ·exact False.elim (FQ.f3 _k2 0 u5 j8 q3 j2)
             ·exact False.elim (FQ.f4 _k3 0 u5 k7 j8 q3 j4)
            ·rcases step53 b (0) with j4|j4
             ·rcases step53 i (0) with j2|j2
              ·exact False.elim (FQ.f9 _k9 2 u5 u2 ya high.eq high.w5 q7 q8 q9 j0 j2)
              ·exact False.elim (FQ.f3 _k2 0 u5 j8 q3 j2)
             ·exact False.elim (FQ.f4 _k3 0 u5 k7 j8 q3 j4)
           ·rcases step53 k (442) with j0|j0
            ·exact False.elim (FQ.f7 _k6 6 u5 high.w5 q1 q7 j8 q3 q9 j0)
            ·rcases step53 w (746) with j4|j4
             ·rcases step53 b (0) with j2|j2
              ·rcases step53 i (0) with j5|j5
               ·exact False.elim (FQ.f9 _k9 3 u2 high.eq q1 j8 q3 q8 q9 j0 j4 j5)
               ·exact False.elim (FQ.f3 _k2 0 u5 j8 q3 j5)
              ·exact False.elim (FQ.f4 _k3 0 u5 k7 j8 q3 j2)
             ·rcases step53 r (421) with j2|j2
              ·exact False.elim (FQ.f6 _k5 0 u5 high.w5 q1 j8 q3 j4 j2)
              ·rcases splitGap53 h.q.hp (by decide) (210) with j5|j5
               ·exact False.elim (FQ.f2 _k1 6 u5 j2 j5)
               ·rcases step53 a (146) with j6|j6
                ·exact FQ.g13 _k15 8 u8 k7 u0 u2 high.eq q1 q0 q7 j8 q3 q8 j5 j6
                ·rcases step53 e (0) with j7|j7
                 ·exact False.elim (FQ.f3 _k2 1 k0 j8 q3 j7)
                 ·rcases step53 w (748) with j9|j9
                  ·rcases step53 b (0) with y4|y4
                   ·rcases step53 i (0) with y6|y6
                    ·exact False.elim (FQ.f6 _k5 1 u2 q8 j0 j6 j7 j9 y6)
                    ·exact False.elim (FQ.f3 _k2 0 u5 j8 q3 y6)
                   ·exact False.elim (FQ.f4 _k3 0 u5 k7 j8 q3 y4)
                  ·rcases step53 b (0) with y4|y4
                   ·rcases step53 i (0) with y6|y6
                    ·exact False.elim (FQ.f8 _k8 1 u2 high.eq high.w5 q1 q7 q8 j7 j9 y6)
                    ·exact False.elim (FQ.f3 _k2 0 u5 j8 q3 y6)
                   ·exact False.elim (FQ.f4 _k3 0 u5 k7 j8 q3 y4)
          ·rcases step53 a (140) with q9|q9
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (69) with j0|j0
            ·rcases step53 w (744) with j4|j4
             ·rcases splitGap53 h.q.hp (by decide) (208) with j2|j2
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (67) with j5|j5
               ·rcases step53 k (441) with j6|j6
                ·rcases splitGap53 h.q.hp (by decide) (206) with j7|j7
                 ·rcases step53 a (128) with j9|j9
                  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (63) with y4|y4
                   ·rcases splitGap53 h.q.hp (by decide) (205) with y6|y6
                    ·rcases step53 k (440) with y8|y8
                     ·rcases step53 a (121) with o9|o9
                      ·rcases step53 w (736) with t4|t4
                       ·rcases splitGap53 h.q.hp (by decide) (203) with t9|t9
                        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (58) with w7|w7
                         ·exact FQ.g14 _k17 3 u8 k0 k7 u0 ay high.eq high.w5 q1 q0 o0 q7 j8 q3 w7
                         ·exact FQ.g14 _k17 4 u8 k7 u0 ya high.eq high.w5 q1 q0 o0 q7 j8 q3 t9 w7
                        ·exact False.elim (FQ.f6 _k5 2 k0 q7 j8 q3 y8 t4 t9)
                       ·exact False.elim (FQ.f7 _k6 7 u5 high.eq high.w5 q1 j8 q3 o9 t4)
                      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (60) with t4|t4
                       ·exact False.elim (FQ.f2 _k1 7 ay o9 t4)
                       ·rcases step53 e (0) with t9|t9
                        ·exact False.elim (FQ.f3 _k2 1 k0 j8 q3 t9)
                        ·exact FQ.g13 _k15 9 u8 k7 u0 high.eq high.w5 q1 q0 o0 q7 j8 q3 y8 t9
                     ·rcases step53 e (0) with o9|o9
                      ·exact False.elim (FQ.f3 _k2 1 k0 j8 q3 o9)
                      ·exact FQ.g13 _k15 10 u8 k7 u0 high.eq high.w5 q1 q0 o0 j8 q3 y6 y8 o9
                    ·exact False.elim (FQ.f9 _k9 4 k0 ay high.eq q1 q7 j8 q3 j6 y4 y6)
                   ·rcases step53 r (412) with y6|y6
                    ·exact False.elim (FQ.f8 _k8 2 u5 ya hg high.eq high.w5 j8 q3 y4 y6)
                    ·exact False.elim (FQ.f5 _k4 1 high.eq q1 q7 j6 j9 y6)
                  ·rcases step53 k (440) with y4|y4
                   ·exact False.elim (FQ.f8 _k8 3 u5 high.eq high.w5 q1 q7 j8 q3 j9 y4)
                   ·rcases step53 b (0) with y6|y6
                    ·rcases step53 i (0) with y8|y8
                     ·exact FQ.g13 _k15 11 u8 u0 hg high.eq high.w5 q0 o0 q3 j7 j9 y4 y6 y8
                     ·exact False.elim (FQ.f3 _k2 0 u5 j8 q3 y8)
                    ·exact False.elim (FQ.f4 _k3 0 u5 k7 j8 q3 y6)
                 ·rcases step53 p (708) with j9|j9
                  ·rcases step53 b (0) with y4|y4
                   ·rcases step53 i (0) with y6|y6
                    ·exact False.elim (FQ.f9 _k9 5 high.eq high.w5 q1 o0 q7 j8 q3 j6 j9 y6)
                    ·exact False.elim (FQ.f3 _k2 0 u5 j8 q3 y6)
                   ·exact False.elim (FQ.f4 _k3 0 u5 k7 j8 q3 y4)
                  ·rcases step53 b (0) with y4|y4
                   ·rcases step53 i (0) with y6|y6
                    ·exact False.elim (FQ.f7 _k6 8 high.w5 q1 q7 j8 q3 j6 j7 y6)
                    ·exact False.elim (FQ.f3 _k2 0 u5 j8 q3 y6)
                   ·exact False.elim (FQ.f4 _k3 0 u5 k7 j8 q3 y4)
                ·rcases step53 e (0) with j7|j7
                 ·exact False.elim (FQ.f3 _k2 1 k0 j8 q3 j7)
                 ·rcases splitGap53 h.q.hp (by decide) (207) with j9|j9
                  ·exact FQ.g13 _k15 12 u8 k7 u0 high.eq high.w5 q1 q0 o0 j8 q3 j6 j7 j9
                  ·exact FQ.g14 _k17 5 u8 k7 u0 ay high.eq q1 q0 o0 q7 j8 q3 j5 j7 j9
               ·rcases step53 k (441) with j6|j6
                ·exact False.elim (FQ.f9 _k9 6 u5 ya high.eq high.w5 q1 q7 j8 q3 j5 j6)
                ·rcases step53 r (416) with j7|j7
                 ·exact False.elim (FQ.f8 _k8 4 u5 ya hg high.eq high.w5 j8 q3 j5 j7)
                 ·rcases step53 b (0) with j9|j9
                  ·rcases step53 i (0) with y4|y4
                   ·rcases step53 p (696) with y6|y6
                    ·exact False.elim (FQ.f9 _k9 7 u5 high.eq high.w5 q1 o0 q3 j2 j6 y4 y6)
                    ·rcases step53 w (743) with y8|y8
                     ·rcases step53 p (699) with o9|o9
                      ·exact False.elim (FQ.f9 _k9 8 u5 hg high.eq o0 q7 q3 j6 y4 y8 o9)
                      ·exact FQ.g12 _k12 14 u8 k0 u0 hg q0 q3 j2 j6 j7 j9 y8 o9
                     ·exact False.elim (FQ.f5 _k4 2 u5 high.w5 q1 j2 y4 y8)
                   ·exact False.elim (FQ.f3 _k2 0 u5 j8 q3 y4)
                  ·exact False.elim (FQ.f4 _k3 0 u5 k7 j8 q3 j9)
              ·rcases step53 e (0) with j5|j5
               ·exact False.elim (FQ.f3 _k2 1 k0 j8 q3 j5)
               ·exact FQ.g13 _k15 13 u8 k7 u0 hg high.eq q0 o0 q7 j8 q3 j4 j2 j5
             ·exact False.elim (FQ.f8 _k8 5 u5 ay high.eq high.w5 q1 j8 q3 j0 j4)
            ·rcases step53 e (0) with j4|j4
             ·exact False.elim (FQ.f3 _k2 1 k0 j8 q3 j4)
             ·rcases step53 b (0) with j2|j2
              ·rcases step53 k (442) with j5|j5
               ·rcases step53 i (0) with j6|j6
                ·exact False.elim (FQ.f8 _k8 6 ya high.eq high.w5 q1 q7 j0 j4 j5 j6)
                ·exact False.elim (FQ.f3 _k2 0 u5 j8 q3 j6)
               ·rcases step53 p (680) with j6|j6
                ·rcases step53 i (0) with j7|j7
                 ·exact False.elim (FQ.f9 _k9 9 u5 high.eq high.w5 q1 o0 q3 q9 j5 j6 j7)
                 ·exact False.elim (FQ.f3 _k2 0 u5 j8 q3 j7)
                ·rcases step53 r (419) with j7|j7
                 ·rcases step53 i (0) with j9|j9
                  ·exact False.elim (FQ.f7 _k6 9 ya hg high.eq high.w5 j0 j4 j7 j9)
                  ·exact False.elim (FQ.f3 _k2 0 u5 j8 q3 j9)
                 ·exact FQ.g13 _k15 14 u8 k0 u0 high.eq q1 q0 o0 q7 q3 q9 j4 j2 j7
              ·exact False.elim (FQ.f4 _k3 0 u5 k7 j8 q3 j2)
           ·rcases splitGap53 h.q.hp (by decide) (209) with j0|j0
            ·exact False.elim (FQ.f7 _k6 10 u5 hg high.eq high.w5 j8 q3 q9 j0)
            ·rcases step53 k (442) with j4|j4
             ·exact False.elim (FQ.f7 _k6 6 u5 high.w5 q1 q7 j8 q3 j0 j4)
             ·rcases step53 p (668) with j2|j2
              ·rcases step53 e (0) with j5|j5
               ·exact False.elim (FQ.f3 _k2 1 k0 j8 q3 j5)
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (71) with j6|j6
                ·rcases step53 b (0) with j7|j7
                 ·rcases step53 i (0) with j9|j9
                  ·exact False.elim (FQ.f9 _k9 10 u2 ay high.eq q1 j0 j4 j2 j5 j6 j9)
                  ·exact False.elim (FQ.f3 _k2 0 u5 j8 q3 j9)
                 ·exact False.elim (FQ.f4 _k3 0 u5 k7 j8 q3 j7)
                ·rcases step53 b (0) with j7|j7
                 ·rcases step53 w (746) with j9|j9
                  ·exact False.elim (FQ.f10 _k10 1 u5 ya hg high.eq o0 q7 j8 q3 j2 j6 j9)
                  ·rcases step53 r (421) with y4|y4
                   ·exact False.elim (FQ.f6 _k5 0 u5 high.w5 q1 j8 q3 j9 y4)
                   ·rcases splitGap53 h.q.hp (by decide) (210) with y6|y6
                    ·exact False.elim (FQ.f2 _k1 6 u5 y4 y6)
                    ·rcases step53 a (147) with y8|y8
                     ·exact FQ.g13 _k15 15 u8 u0 u2 high.eq q1 q0 q3 q8 j4 j5 j7 y6 y8
                     ·exact FQ.g13 _k16 0 u8 u0 u2 high.eq high.w5 q1 q0 q7 q3 q8 j5 j7 y8
                 ·exact False.elim (FQ.f4 _k3 0 u5 k7 j8 q3 j7)
              ·rcases step53 e (0) with j5|j5
               ·exact False.elim (FQ.f3 _k2 1 k0 j8 q3 j5)
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (71) with j6|j6
                ·rcases step53 b (0) with j7|j7
                 ·exact FQ.g14 _k17 6 u8 u0 u2 ay high.eq q1 q0 q3 j0 j4 j2 j5 j6 j7
                 ·exact False.elim (FQ.f4 _k3 0 u5 k7 j8 q3 j7)
                ·rcases step53 b (0) with j7|j7
                 ·rcases step53 r (421) with j9|j9
                  ·exact False.elim (FQ.f8 _k8 7 u5 ya hg high.eq high.w5 j8 q3 j6 j9)
                  ·rcases splitGap53 h.q.hp (by decide) (210) with y4|y4
                   ·exact False.elim (FQ.f2 _k1 6 u5 j9 y4)
                   ·exact FQ.g12 _k12 15 u8 k0 u0 high.w5 q1 q0 q3 j4 j2 j5 j7 y4
                 ·exact False.elim (FQ.f4 _k3 0 u5 k7 j8 q3 j7)
         ·exact False.elim (FQ.f1 _k0 2 y3 y9)
        ·exact FQ.g13 _k16 1 u8 u4 u6 k7 u0 ie lm high.eq high.w5 q1 q0 q7 t3
        ·exact FQ.g13 _k16 1 u8 u4 u6 k7 u0 ie lm high.eq high.w5 q1 q0 q7 t3
    ·rcases splitGap53 h.q.hp (by decide) (171) with q5|q5
     ·rcases step53 k (341) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
       ·exact False.elim (FQ.f9 _k9 11 u5 u6 u7 k8 k9 hg high.eq o7 q5 q7)
       ·exact False.elim (FQ.f7 _k6 4 u6 u7 ie high.w5 q2 q1 q4 q7)
      ·rcases h.cash67 with q7|⟨q7,y1⟩
       ·exact False.elim (FQ.f1 _k0 0 j3 q7)
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact False.elim (FQ.f6 _k5 3 u5 hg high.eq o7 q5 q4 q6)
        ·exact FQ.g13 _k16 2 u8 u6 k7 u2 hg ie lm high.eq q0 o7 q5 y1 q6
     ·rcases step53 k (342) with q4|q4
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
       ·rcases step53 k (341) with q6|q6
        ·rcases splitGap53 h.q.hp (by decide) (172) with q3|q3
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·exact False.elim (FQ.f9 _k9 12 u5 u6 u7 k8 k9 hg high.eq o7 q3 q8)
          ·exact False.elim (FQ.f7 _k6 11 u6 u7 ie high.w5 q1 q5 q6 q8)
         ·rcases step53 k (340) with q8|q8
          ·rcases splitGap53 h.q.hp (by decide) (173) with q9|q9
           ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
            ·exact False.elim (FQ.f9 _k9 13 u5 u6 u7 k8 k9 hg high.eq o7 q9 j0)
            ·exact False.elim (FQ.f7 _k6 12 u6 u7 ie high.w5 q1 q3 q8 j0)
           ·rcases step53 k (339) with j0|j0
            ·rcases splitGap53 h.q.hp (by decide) (174) with j4|j4
             ·rcases splitMultiple53 hb0 (by decide) (2) with j2|j2
              ·exact False.elim (FQ.f9 _k9 14 u5 u6 u7 k8 k9 hg high.eq o7 j4 j2)
              ·exact False.elim (FQ.f7 _k6 13 u6 u7 ie high.w5 q1 q9 j0 j2)
             ·rcases step53 k (338) with j2|j2
              ·rcases splitGap53 h.q.hp (by decide) (175) with j5|j5
               ·rcases splitMultiple53 hb0 (by decide) (2) with j6|j6
                ·exact False.elim (FQ.f9 _k9 15 u5 u6 u7 k8 k9 hg high.eq o7 j5 j6)
                ·exact False.elim (FQ.f7 _k6 14 u6 u7 ie high.w5 q1 j4 j2 j6)
               ·rcases splitMultiple53 hb0 (by decide) (2) with j6|j6
                ·rcases step53 r (411) with j7|j7
                 ·exact FQ.g13 _k16 3 u8 u6 k8 k9 u3 um hg ie high.eq j3 o7 j6 j7
                 ·exact FQ.g14 _k17 7 u8 u4 k7 k9 u3 uv ay ie high.eq q1 q0 j3 q7 j7
                ·exact False.elim (FQ.f7 _k6 15 u6 u7 ie high.w5 q1 j2 j5 j6)
              ·rcases h.fix with j5|⟨j5,m5,x4⟩
               ·exact False.elim (FQ.f1 _k0 0 j3 j5)
               ·rcases h.cash67 with j6|⟨j6,m6⟩
                ·exact False.elim (FQ.f1 _k0 0 j3 j6)
                ·rcases splitGap53 h.modT (by decide) (0) with j7|j7
                 ·rcases splitMultiple53 hb0 (by decide) (2) with j9|j9
                  ·exact FQ.g14 _k17 8 u8 u4 k0 k7 ay high.eq q1 q0 q7 j2 m5 m6 j7 j9
                  ·exact False.elim (FQ.f7 _k7 0 u6 u7 ie high.w5 q1 j0 j4 j9)
                 ·rcases splitMultiple53 hb0 (by decide) (2) with j9|j9
                  ·exact FQ.g14 _k17 9 u8 u4 k7 u2 ay ie high.eq q1 q0 q7 j2 m5 m6 j9
                  ·exact False.elim (FQ.f7 _k7 0 u6 u7 ie high.w5 q1 j0 j4 j9)
            ·rcases h.fix with j4|⟨j4,m7,x5⟩
             ·exact False.elim (FQ.f1 _k0 0 j3 j4)
             ·rcases h.cash67 with j2|⟨j2,m8⟩
              ·exact False.elim (FQ.f1 _k0 0 j3 j2)
              ·rcases splitGap53 h.modT (by decide) (0) with j5|j5
               ·rcases splitMultiple53 hb0 (by decide) (2) with j6|j6
                ·exact FQ.g14 _k17 10 u8 u4 k0 k7 ay high.eq q1 q0 q7 j0 m7 m8 j5 j6
                ·exact False.elim (FQ.f7 _k7 1 u6 u7 ie high.w5 q1 q8 q9 j6)
               ·rcases splitMultiple53 hb0 (by decide) (2) with j6|j6
                ·exact FQ.g14 _k17 11 u8 u4 k7 u2 ay ie high.eq q1 q0 q7 j0 m7 m8 j6
                ·exact False.elim (FQ.f7 _k7 1 u6 u7 ie high.w5 q1 q8 q9 j6)
          ·rcases h.fix with q9|⟨q9,t1,x2⟩
           ·exact False.elim (FQ.f1 _k0 0 j3 q9)
           ·rcases h.cash67 with j0|⟨j0,m4⟩
            ·exact False.elim (FQ.f1 _k0 0 j3 j0)
            ·rcases splitGap53 h.modT (by decide) (0) with j4|j4
             ·rcases splitMultiple53 hb0 (by decide) (2) with j2|j2
              ·exact FQ.g14 _k17 12 u8 u4 k0 k7 ay high.eq q1 q0 q7 q8 t1 m4 j4 j2
              ·exact False.elim (FQ.f7 _k7 2 u6 u7 ie high.w5 q1 q6 q3 j2)
             ·rcases splitMultiple53 hb0 (by decide) (2) with j2|j2
              ·exact FQ.g14 _k17 13 u8 u4 k7 u2 ay ie high.eq q1 q0 q7 q8 t1 m4 j2
              ·exact False.elim (FQ.f7 _k7 2 u6 u7 ie high.w5 q1 q6 q3 j2)
        ·rcases h.fix with q3|⟨q3,y9,w9⟩
         ·exact False.elim (FQ.f1 _k0 0 j3 q3)
         ·rcases h.cash67 with q8|⟨q8,t0⟩
          ·exact False.elim (FQ.f1 _k0 0 j3 q8)
          ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
           ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
            ·exact FQ.g14 _k17 14 u8 u4 k0 k7 ay high.eq q1 q0 q7 q6 y9 t0 q9 j0
            ·exact False.elim (FQ.f7 _k7 3 u6 u7 ie high.w5 q1 q5 q4 j0)
           ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
            ·exact FQ.g14 _k17 15 u8 u4 k7 u2 ay ie high.eq q1 q0 q7 q6 y9 t0 j0
            ·exact False.elim (FQ.f7 _k7 3 u6 u7 ie high.w5 q1 q5 q4 j0)
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact FQ.g14 _k18 0 u8 u4 u6 k7 k9 u3 um ya hg ie high.eq j3 q7 q6
        ·exact False.elim (FQ.f7 _k7 3 u6 u7 ie high.w5 q1 q5 q4 q6)
      ·rcases h.fix with q7|⟨q7,y1,o8⟩
       ·exact False.elim (FQ.f1 _k0 0 j3 q7)
       ·rcases h.cash67 with q6|⟨q6,j8⟩
        ·exact False.elim (FQ.f1 _k0 0 j3 q6)
        ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
         ·exact FQ.g13 _k16 4 u8 u4 k7 k9 u2 ie high.eq q1 q0 q4 y1 j8 q3
         ·rcases splitGap53 h.modT (by decide) (170) with q8|q8
          ·rcases step53 k (426) with q9|q9
           ·exact False.elim (FQ.f7 _k7 4 u6 u7 ie high.w5 q1 q5 q3 q9)
           ·exact FQ.g13 _k16 5 u8 u4 k0 k7 high.eq high.w5 q1 q0 y1 j8 q3 q8 q9
          ·rcases step53 p (644) with q9|q9
           ·rcases step53 a (5) with j0|j0
            ·exact FQ.g13 _k16 6 u8 u6 k7 u2 ie high.eq q1 q0 q5 j8 q3 q9 j0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j4|j4
             ·exact False.elim (FQ.f2 _k1 4 ay j0 j4)
             ·rcases step53 r (344) with j2|j2
              ·exact False.elim (FQ.f7 _k6 3 u6 hg ie high.eq high.w5 q5 j0 j2)
              ·exact FQ.g13 _k16 7 u8 u6 k7 u2 um ie high.eq high.w5 q1 q3 q8 q9 j2
           ·rcases step53 k (426) with j0|j0
            ·exact False.elim (FQ.f7 _k7 4 u6 u7 ie high.w5 q1 q5 q3 j0)
            ·rcases step53 p (646) with j4|j4
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j2|j2
              ·exact FQ.g14 _k18 1 u8 u6 k7 u2 ay ie high.eq q1 q0 q5 j8 q3 j4 j2
              ·rcases step53 r (344) with j5|j5
               ·exact False.elim (FQ.f8 _k8 0 u6 ya hg ie high.eq high.w5 q5 j2 j5)
               ·exact FQ.g12 _k13 0 u8 u4 k7 um ie high.w5 q1 y1 q8 q9 j0 j5
             ·rcases step53 w (685) with j2|j2
              ·exact FQ.g12 _k13 1 u8 u4 k0 k7 um hg q5 y1 q8 j0 j4 j2
              ·exact FQ.g12 _k13 2 u8 u4 k7 um ie high.w5 q1 y1 q8 j0 j4 j2
   ·exact FQ.g13 _k16 8 u4 u6 k7 k9 u3 u0 av ie lm high.eq high.w2 q1 j1
   ·exact FQ.g13 _k16 9 u4 u6 k7 k9 u3 u0 av ie lm high.eq high.w2 q1 j1
   ·exact FQ.g13 _k16 10 u4 u6 k7 k9 u3 ut av cm ie lm high.eq high.w2 j1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE6463x524tr3
section ProofsLocalPay71PriceProofE6463x443p0r11
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F652_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hC:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)
def hD:=a (a (a (a (a (a (a (a (m 20000003000 (s v0 v1)) (m 3000 v1)) (m (-19999997000) v2)) (m 4598155032 v3)) (m 10551917396 (s v4 v5))) (m (-15150072028) v6)) (m (-9341250206) (s v7 v5))) (m 444348993 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 20000000000 v11)
def hE:=m 512 (a (k 2) z1)
def hF:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def hG:=s (a (m 3 v6) v2) (m 2 v0)
def hH:=m 2 (a (s v3 v4) v7)
def hI:=s v8 v9
def hJ:=s (a hC (m 15 v6)) (m 42 v0)
def hK:=a z0 z1
def hL:=m 512 (k 2)
def hM:=s v4 v6
def hN:=m 2 (a (k 170) z1)
def hO:=s v0 v1
def hP:=s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)
def hQ:=s (s (s hC (m 42 v0)) (k 16)) (m 15 v8)
def hR:=a (k 342) z1
def hS:=m 2 (a (k 209) z1)
def hT:=m 2 v12
def dR:=L (k 2) v0
def cw:=L v0 z0
def fV:=L (a (k 2) z1) v0
def ba:=L v0 z1
def gV:=L hK v0
def V:=L v1 z0
def h9:=L hO (m 2 z0)
def hg:=L (a (k 2) z1) v1
def eI:=L (s v1 (m 2 v0)) (m 4 z0)
def hr:=L (k 2) v1
def eL:=L (a (k 341) z1) v1
def eQ:=L (s v1 v0) (m 2 (k 170))
def eX:=L hR v0
def f7:=L hO (m 2 (k 171))
def j:=L z0 v0
def fj:=L v1 (k 347)
def fs:=L (m 2 (a (k 173) z1)) (s v1 v0)
def fC:=L v1 (k 349)
def fJ:=L (m 2 (a (k 174) z1)) (s v1 v0)
def fP:=L (k 2) (s (a (m 3 v1) v2) (m 2 v0))
def I:=L v2 z0
def g4:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def eb:=L hK v2
def g6:=L v1 v2
def g7:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def eh:=L v3 z0
def gg:=L hK v1
def ek:=L (m 5 v1) (a (a (s (a (m 4 v2) (m 4 v3)) (m 2 v0)) (m 5 v4)) (k 2))
def d2:=E v2 (k 512)
def cc:=L v4 z0
def gs:=L (s v3 v0) (m 2 (k 208))
def gD:=L (a (k 743) z1) v1
def gJ:=L (a (k 746) z1) v1
def gO:=L (s v3 v0) (m 2 (k 210))
def ew:=L (k 512) v0
def ey:=E v1 (s (a (m 2 v0) v2) v3)
def ez:=L (k 3) v2
def gS:=L (a (k 343) z1) v4
def gT:=L v3 (k 347)
def gU:=L (m 2 (a (s v4 v3) v1)) hL
def bF:=L z0 v1
def d7:=L (k 512) v2
def gW:=G (m 2 (s (m 3 v3) (m 2 v2))) (a (m 3 (s v1 v4)) v0)
def gX:=L (k 2) (s (a (m 3 v0) v5) (m 2 v4))
def q:=L v5 z0
def gY:=L (s v3 v0) (m 2 (k 170))
def eA:=L (k 512) v1
def eB:=E v2 (s (a (m 2 v1) v3) v4)
def gZ:=L (m 5 v2) (a (a (s (a (m 4 v1) (m 4 v4)) (m 2 v0)) (m 5 v5)) (k 2))
def h0:=L (a (k 140) z1) v3
def h1:=L (s v4 v0) (m 2 (k 209))
def h2:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def h3:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def h4:=E v4 z1
def eC:=E v5 z1
def h5:=L (a v0 v1) v2
def h6:=L v3 (s (a (m 2 v4) v0) (m 4 v1))
def h7:=L (s (a (a (s (m 2 v4) v3) z1) v2) v5) z0
def h8:=E v1 z1
def bw:=L (a v1 v0) z1
def eD:=L (a v1 v0) v3
def eE:=G (m 2 (s (m 3 v4) (m 2 v2))) (a (m 3 (s v5 v1)) v3)
def dE:=L (k 3) v5
def ha:=L v4 (k 342)
def hb:=L hR v5
def hc:=L (s v3 v4) (m 2 (k 172))
def hd:=L (m 2 (a (s v5 v3) v1)) hL
def eF:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def he:=L (a v2 v0) v5
def hf:=L (a (k 688) z1) v4
def hh:=L v3 (k 344)
def dF:=L (a v1 v0) v2
def eG:=L (m 5 v3) (a (a (s (a (m 4 v4) (m 4 v5)) (m 2 v2)) (m 5 v1)) (k 2))
def d8:=E v4 (k 512)
def hi:=L (a (k 688) z1) v3
def hj:=L (s v5 v2) (m 2 (k 174))
def eH:=L v0 (a z1 hO)
def d9:=E v2 (s (a (m 2 v3) v0) v4)
def da:=E v3 (k 512)
def hk:=L (a (k 688) z1) v2
def hl:=L (a (k 344) z1) v5
def hm:=L hO (m 2 (k 7))
def hn:=L (m 2 (a (s v5 v4) v2)) hL
def dG:=L hO v0
def ho:=E v3 (s (a (m 2 v2) v0) v4)
def hp:=L (m 5 v3) (a (a (s (a (m 4 v2) (m 4 v4)) (m 2 v5)) (m 5 v6)) (k 2))
def bl:=L v6 z0
def eJ:=L (m 2 (a (k 69) z1)) hO
def eK:=L hK v5
def hq:=L v4 (k 419)
def hs:=L (m 5 v0) (a (a (s (a (m 4 v1) (m 4 v2)) (m 2 v3)) (m 5 v4)) (k 2))
def ht:=L (k 2) (s (a (m 3 v3) v5) (m 2 v4))
def hu:=L hE (m 2 (a (s v6 v2) v0))
def hv:=E v1 (k 512)
def hw:=L hS (s v2 v3)
def hx:=L v6 (k 442)
def hy:=E v6 (s (a (m 2 v2) v5) v4)
def hz:=L (s (a (a (s (m 2 v4) v6) z1) v3) v5) z0
def hA:=L (s v4 v3) (m 2 (k 170))
def hB:=L (m 2 (a (k 172) z1)) (s v5 v2)
def eM:=L v6 (k 343)
def eN:=L hE (m 2 (a (s v6 v5) v3))
def e:=L z0 v2
def bW:=L z0 v3
def cx:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def dj:=L (k 512) v6
def eO:=E v5 (s (a (m 2 v6) v2) v7)
def dS:=L v7 (k 341)
def eP:=L (m 2 (a (s v4 v7) v5)) hL
def dk:=L v1 (a z1 (s v1 v2))
def eR:=E v3 (s (a (m 2 v4) v1) v5)
def eS:=L (k 2) (s (a (m 3 v6) v7) (m 2 v0))
def eT:=L (s (a (a (s (m 2 v5) v3) z1) v6) v1) (s (a (m 3 v6) v7) (m 2 v0))
def cT:=L v7 z0
def eU:=L hN (s v5 v6)
def dT:=L (s v1 v2) (m 2 z0)
def dl:=L (m 5 v2) (a (a (s (a (m 4 v3) (m 4 v4)) (m 2 v5)) (m 5 v6)) (k 2))
def dU:=L (k 2) (s (a (m 3 v5) v7) (m 2 v6))
def eV:=L hO (m 2 (k 69))
def eW:=L (a (k 744) z1) v2
def eY:=L hE (m 2 (a (s v7 v4) v2))
def eZ:=L v7 (k 442)
def dV:=L (a v3 v0) v4
def f0:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def f1:=E v7 (s (a (m 2 v6) v1) v5)
def f2:=L (s (a (a (s (m 2 v5) v7) z1) v4) v1) z0
def f3:=E v5 (s (a (m 2 v6) v1) v7)
def f4:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v3)) (k 2))
def f5:=L hN (s v7 v4)
def f6:=L (a (k 684) z1) v5
def f8:=L (s v1 v2) (m 2 z1)
def cU:=E v6 (k 512)
def dW:=L (a v2 v1) z1
def f9:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v2)) v0)
def fa:=L (m 5 v6) (a (a (s (a (m 4 v4) (m 4 v3)) (m 2 v0)) (m 5 v2)) (k 2))
def fb:=L (s v3 v0) (m 2 (k 171))
def fc:=L hE (m 2 (a (s v7 v3) v6))
def fd:=L (a (s (m 4 v2) (m 3 v1)) v3) (s (m 2 v4) v5)
def dX:=E v5 (s (a (m 2 v6) v7) v8)
def fe:=L (s (a (a (s (m 2 v8) v5) z1) v0) v7) (s (a (m 3 v0) v2) (m 2 v1))
def ff:=L v7 (k 2)
def dY:=L (m 2 (a (s v4 v8) v5)) hL
def dm:=L (a (a (s (s (s (m 8 v0) (m 4 v1)) (k 34)) (m 31 v2)) v3) v4) v5
def dn:=E v1 (s (a (m 2 v6) v3) v7)
def fg:=L (m 5 v1) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v2)) (k 2))
def dp:=L (k 2) (s (a (m 3 v4) v8) (m 2 v2))
def cV:=L v8 z0
def dZ:=L hE (m 2 (a (s v0 v7) v1))
def fh:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v0) (m 4 v1)) v3) v4)) (m 15 v4)) (m 42 v2)) (k 21)) (m 15 v3)) (m 20 (s (a (m 3 v4) v8) (m 2 v2)))) (m 2 v5)
def fi:=L v5 (k 663)
def fk:=L hE (m 2 (a (s v8 v4) v2))
def fl:=L (m 2 (a (k 67) z1)) hO
def fm:=L v8 (k 441)
def e0:=E v1 (s (a (m 2 v2) v3) v4)
def e1:=L (m 5 v1) (a (a (s (a (m 4 v2) (m 4 v4)) (m 2 v0)) (m 5 v5)) (k 2))
def e2:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v1)) v3) v0)) (m 15 v0)) (m 42 v5)) (k 21)) (m 15 v3)) (m 20 (s (a (m 3 v0) v6) (m 2 v5)))) (m 2 v8)
def fo:=L (s v4 v0) (m 2 (k 208))
def fp:=L (a (k 441) z1) v7
def fq:=L v8 (k 696)
def fr:=L hE (m 2 (a (s v6 v4) v2))
def ft:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v6) (m 4 v2)) v3) v0)) (m 15 v0)) (m 42 v7)) (k 21)) (m 15 v3)) (m 20 (s (a (m 3 v0) v5) (m 2 v7)))) (m 2 v8)
def fu:=L (a (k 441) z1) v6
def fv:=L v2 (k 743)
def fw:=L v8 (k 699)
def fx:=L v3 (k 140)
def fy:=L (a (k 442) z1) v7
def fz:=L v8 (k 680)
def fA:=L hS (s v7 v4)
def fB:=L (a (k 442) z1) v0
def e3:=L v5 (k 668)
def fD:=L v1 (k 746)
def fE:=L (m 2 (a (k 210) z1)) (s v7 v4)
def fF:=L v3 (k 146)
def e4:=L (k 512) v5
def fG:=L (a v2 v0) v6
def e5:=E v4 (s (a (m 2 v5) v7) v8)
def e6:=L (s (a (a (s (m 2 v8) v4) z1) v6) v7) z0
def fH:=L hN (s v8 v6)
def dq:=L v3 (k 341)
def fI:=L v4 (k 684)
def cy:=L (a v1 v0) v6
def dr:=E v5 (s (a (m 2 v7) v2) v8)
def ds:=L (s (a (a (s (m 2 v8) v5) z1) v6) v2) z0
def cz:=L v4 (k 341)
def fK:=E v7 (m 2 (k 512))
def fL:=E v7 (m 3 (k 512))
def fM:=L (m 4 (k 512)) v7
def dt:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def fN:=L (m 2 (a (s v3 v8) v4)) hL
def fO:=G (m 2 (s (m 3 v7) (m 2 v8))) (a (m 3 (s v2 v1)) v6)
def fQ:=L (m 5 v5) (a (a (s (a (m 4 v8) (m 4 v7)) (m 2 v6)) (m 5 v1)) (k 2))
def fR:=L hE (m 2 (a (s v4 v7) v5))
def fS:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fT:=L (k 3) v7
def fU:=L (s v8 v0) (m 2 (k 171))
def e7:=L (a v1 v0) v5
def e8:=G (m 2 (s (m 3 v6) (m 2 v7))) (a (m 3 (s v8 v1)) v5)
def e9:=L (m 5 v4) (a (a (s (a (m 4 v7) (m 4 v6)) (m 2 v5)) (m 5 v1)) (k 2))
def bj:=L (k 3) v8
def ea:=L hE (m 2 (a (s v3 v6) v4))
def fW:=L v3 (k 342)
def fX:=E v3 (s (a (m 2 v4) v5) v6)
def fY:=L (m 5 v3) (a (a (s (a (m 4 v4) (m 4 v6)) (m 2 v2)) (m 5 v1)) (k 2))
def fZ:=L z1 v7
def g0:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v3)) v5) v2)) (m 4 v9)) (m 10 v7)) (m 48 v1)) (k 28)) v10
def g1:=L (s v9 (m 2 v7)) (m 4 z0)
def g2:=L v10 z1
def g3:=L hE (m 2 (a (s v8 v6) v3))
def b3:=T (a (a hD (m 632476585 v12)) (m 200 v10)) z0
def i:=L z0 v11
def d:=L v1 v0
def f:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def h:=L z0 v12
def g5:=L (a v2 (m 3 v5)) v8
def l:=L v8 (a z1 hI)
def bb:=L (a (a v6 v0) v2) z1
def cA:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def du:=L (s (m 2 v7) (m 2 v0)) v8
def b9:=E (a (s v3 v4) v7) z0
def cB:=L (k 2) v10
def J:=L (s v10 (m 2 v5)) (m 4 z0)
def b2:=L z0 v6
def ec:=L z0 v4
def N:=L z0 hI
def bc:=L (m 4 hK) (s v10 (m 2 v5))
def ed:=L v3 (n z1)
def dv:=L v6 v4
def cW:=L z0 v5
def ee:=L (a (n z1) z1) v3
def y:=L (a v0 v2) z1
def cX:=L hK v4
def bX:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def bf:=L hK v6
def b5:=L (a v2 v5) z1
def dw:=L v5 (a v3 v0)
def r:=L z1 v5
def bp:=L (m 2 v5) v10
def bA:=L v10 z0
def dx:=L v3 (s v8 (m 2 v7))
def t:=L z0 v10
def g8:=L hI (m 2 z0)
def g9:=L (m 2 hK) hM
def bO:=L (m 2 hK) hI
def ca:=L (a (s v8 (m 2 v7)) z1) v3
def cY:=L (a v4 (m 2 v7)) (m 2 v8)
def bB:=L v6 z1
def dy:=L hK v3
def ga:=L (s hQ (m 10 (a (s (s (m 7 v8) (m 12 v7)) (m 4 v4)) (k 3)))) hT
def ef:=L (s hQ (m 20 (a (s (s (m 3 v8) (m 5 v7)) (m 2 v4)) z1))) hT
def eg:=L v8 (k 2)
def cC:=L (a (k 2) z1) v8
def bk:=L (a (a hP v8) v6) v12
def bE:=L v5 z1
def gb:=L (s (m 5 hP) (m 40 v4)) (m 3 (a (a v12 (m 8 v10)) (m 4 v5)))
def gc:=L (k 512) hH
def gd:=L z0 (a (a v3 v7) v0)
def gf:=L hH (n (k 512))
def b:=T (a (a (a (a hD (m 20000000120 v6)) (m 632476585 v12)) (m 200 v10)) (m 200 v13)) z0
def W:=L (k 512) v13
def o:=L (a v0 v2) v6
def cZ:=L v7 (a v4 v0)
def ei:=L hH (m 512 z0)
def cb:=L z0 v8
def ej:=L (m 512 hK) hH
def w:=L (s (a (a (s hC (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v12
def dz:=L v10 (k 2)
def gh:=L (m 2 v5) (a v4 v0)
def A:=L (s v13 (k 512)) v11
def c:=E v7 (s (a (m 2 v13) v8) v4)
def d0:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def b0:=L hE hH
def bq:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def b1:=L hH hL
def el:=L hM (m 2 (k 204))
def d1:=L (m 2 (a (k 204) z1)) hM
def b4:=L (m 5 v7) (a (a (s (a (m 4 v13) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dA:=L hN hM
def D:=E v13 (k 512)
def M:=G (m 2 (s (m 3 v4) (m 2 v13))) (a (m 3 (s v8 v0)) v6)
def br:=E v13 (m 2 (k 512))
def bs:=E v11 v13
def bt:=E v13 (m 3 (k 512))
def bu:=L (m 2 v13) (m 3 v11)
def bv:=L (m 4 (k 512)) v11
def gi:=L v3 (k 307)
def gj:=L hK v8
def gk:=L (a (k 307) z1) v3
def d3:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def dB:=L hG hF
def gl:=L (s (s (s hJ (k 31)) (m 15 v8)) (m 20 hF)) hT
def bd:=L (k 2) hG
def gm:=L (s (s (s hJ (k 31)) (m 15 v8)) (m 20 hG)) hT
def U:=L hI v8
def gn:=L hF hG
def go:=L (s (s (s hJ (k 21)) (m 15 v8)) (m 20 hF)) hT
def d4:=L (s (s (s hJ (k 21)) (m 15 v8)) (m 20 hG)) hT
def gp:=L v3 (k 441)
def gq:=L hI (m 2 (k 67))
def em:=L (a (k 441) z1) v3
def gr:=L hM (m 2 (k 208))
def gu:=L (m 2 (a (k 67) z1)) hI
def gv:=L v7 (k 743)
def gw:=L (a (k 699) z1) v12
def gx:=L v7 (k 744)
def gy:=L (m 2 (a (k 208) z1)) hM
def gz:=L v8 (k 140)
def gA:=L (m 2 (a (k 69) z1)) hI
def gB:=L (a (k 419) z1) v4
def dC:=L (a (k 442) z1) v3
def gC:=L (a (k 146) z1) v8
def gE:=L hS hM
def gF:=L v7 (k 746)
def gG:=L (a (k 668) z1) v12
def gH:=L (a (k 746) z1) v7
def gI:=L hF z0
def en:=L (s (s (a hC (m 35 v6)) (k 25)) (m 21 v0)) v12
def eo:=L hM (m 2 (k 171))
def d5:=L hI (m 2 z1)
def cD:=L (a (k 341) z1) v3
def dD:=L (m 2 (a (k 171) z1)) hM
def b6:=L (m 2 (a z1 z1)) hI
def ep:=L hR v3
def gK:=L hI (m 2 (k 3))
def gL:=L (m 2 (a (k 172) z1)) hM
def er:=L (a (k 343) z1) v3
def es:=L hI (m 2 (k 5))
def et:=L (a (k 347) z1) v4
def eu:=L v7 (k 688)
def gM:=L (m 2 (a (k 5) z1)) hI
def gN:=L hI (m 2 (k 7))
def gP:=L (a (k 349) z1) v4
def gQ:=L (a (k 344) z1) v3
def gR:=L (m 2 (a (k 7) z1)) hI
def d6:=L v12 z1
def ev:=L hR v4
def g:Int:=20000000000
def x:Int:=632476585
def z:Int:=444348993
def B:Int:=40000000000
def b7:Int:=1897429755
def b8:Int:=5692289265
def be:Int:=7998283674
def bg:Int:=17594090086
def bh:Int:=888698186
def bi:Int:=1641208154
def bm:Int:=159308302356
def bn:Int:=18894286584
def bo:Int:=20691697644
def bx:Int:=60000000000
def bz:Int:=888697986
def bC:Int:=1333046979
def bD:Int:=2666094558
def bG:Int:=100000000000
def bH:Int:=19999997000
def bI:Int:=23346829319
def bJ:Int:=26391135129
def bK:Int:=3606731918
def bL:Int:=4225400674
def bM:Int:=63379554210
def bN:Int:=8012311017
def bP:Int:=120000000000
def bQ:Int:=14948609216
def bR:Int:=2099365176
def bS:Int:=21126518070
def bT:Int:=2666093958
def bU:Int:=8797045043
def bV:Int:=92337136166
def bY:=-24590896220
def bZ:Int:=6298095528
def cd:Int:=120580011743
def ce:Int:=1264953170
def cf:Int:=13939405238
def cg:Int:=15793851177
def ch:Int:=158805433896
def ci:Int:=160984402
def cj:Int:=17571406808
def ck:Int:=1777396372
def cl:Int:=19792992114
def cm:Int:=21194566104
def cn:Int:=24590896220
def co:Int:=28590037157
def cp:Int:=32120636294
def cq:Int:=3999140937
def cr:Int:=4198730352
def cs:Int:=50516285718
def ct:Int:=7774530417
def cu:Int:=85445187319
def cv:Int:=965906412
def cE:=-158805433896
def cF:=-180000000000
def cG:=-98805433896
def cH:Int:=1049682588
def cI:Int:=11438864510
def cJ:Int:=200000000000
def cK:Int:=20942981366
def cL:Int:=28611446378
def cM:Int:=30358879080
def cN:Int:=3162382925
def cO:Int:=35605066398
def cP:Int:=444349093
def cQ:Int:=48725617413
def cR:Int:=5264617059
def cS:Int:=820604077
def db:Int:=12596191056
def dc:Int:=51888000338
def dd:Int:=5332189116
def de:Int:=540000000000
def df:Int:=6597664038
def dg:Int:=6897232548
def dh:Int:=7042172690
def di:Int:=7079324657
def dH:=-17571406808
def dI:=-32935144632
def dJ:=-52935144632
def dK:=-60000000000
def dL:Int:=103776000476
def dM:Int:=111528464922
def dN:Int:=125844628802
def dO:Int:=129353818718
def dP:Int:=135142814616
def dQ:Int:=143514451179
@[reducible] def c0:List FQ.C:=[p [dR,cw] [1,1],p [cw,dR] [1,1],p [fV,ba] [1,1]]
@[reducible] def c1:List FQ.C:=[p [gV,V,h9] [1,1,1],p [ba,hg,eI] [2,1,1],p [cw,hr,eI] [2,1,1],p [ba,eL,eQ] [1,1,1],p [eX,V,f7] [1,1,1],p [j,fj,fs] [1,1,1],p [j,fC,fJ] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [j,fP,I,V] [2,1,1,3],p [ba,g4,V,eb] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [ba,g6,g7,eh,gg] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [ba,ek,d2,cc,gs,gD] [2,1,4,5,4,5],p [ba,ek,d2,cc,gJ,gO] [2,1,4,5,5,4],p [ew,ey,ez,gS,gT,gU] [4,-2,2,2,4,1]]
@[reducible] def c5:List FQ.C:=[p [ba,bF,d7,gW,gX,q,gY] [19,6,8,2,3,3,12],p [ba,eA,eB,gZ,q,h0,h1] [7,6,-5,1,5,5,9],p [ba,bF,h2,h3,h4,eC] [2,1,1,1,-3,1],p [h5,h6,h7,h8,eC] [1,1,1,-5,1],p [j,bw,d7,eD,eE,dE,ha] [3,2,4,1,1,3,6],p [ew,ey,ez,cc,hb,hc,hd] [4,-2,2,4,2,4,1],p [j,bF,eF,he,q,hf,hh] [7,1,1,3,3,1,2],p [j,dF,eG,I,d8,hi,hj] [5,5,1,7,4,5,4],p [eH,d9,da,hk,hl,hm,hn] [2,2,4,4,2,2,1]]
@[reducible] def c6:List FQ.C:=[p [dG,d7,ho,hp,bl,eJ,eK,hq] [5,6,-5,1,5,5,2,9],p [hs,ht,q,hu,hv,cc,hw,hx] [2,2,2,5,8,6,2,10],p [j,bw,d7,eD,eE,hy,hz,hA] [6,4,2,2,2,3,3,3],p [j,bw,dF,eG,d8,hB,eM,eN] [10,4,6,2,8,2,10,5]]
@[reducible] def c7:List FQ.C:=[p [j,bw,e,bW,cx,dj,eO,dS,eP] [7,3,3,1,1,6,-3,5,1],p [j,dk,eR,eS,eT,cT,eU,dT,d8] [8,6,3,1,3,4,9,6,6],p [eH,d9,dl,dU,cT,da,bl,eV,eW] [12,12,3,2,2,36,11,12,27],p [dG,d9,dl,eY,da,bl,eJ,eK,eZ] [2,-2,4,9,12,20,2,8,18],p [j,dk,dV,f0,f1,f2,dT] [3,1,3,1,2,2,1],p [j,dk,dV,f3,f4,f5,f6,f8,cU] [5,7,5,7,1,3,12,7,18],p [ba,bF,dW,f9,fa,dE,dS,fb,fc] [4,16,16,2,2,6,10,10,5]]
@[reducible] def c8:List FQ.C:=[p [ba,bF,e,bW,fd,dj,dX,fe,ff,dY] [10,1,7,3,3,8,-4,5,1,3],p [dm,dn,fg,dp,cV,dZ,cU,fh,I,fi] [130,120,300,230,250,540,1440,1,5072,132],p [dG,d9,dl,dU,cT,fk,da,bl,fl,fm] [6,-6,12,8,8,27,36,44,6,54],p [ba,e0,e1,bl,d2,e2,q,fo,fp,fq] [62,-10,6,20,4,1,32,34,40,2],p [ba,eA,eB,q,fr,ft,cT,fu,fv,fw] [40,20,-10,20,5,1,2,30,40,2],p [ba,e0,e1,bl,d2,e2,q,fx,fy,fz] [320,80,20,180,240,9,118,170,360,18],p [dm,dn,dp,cV,cU,I,fA,fB,e3,fD] [3,3,2,2,6,89,3,24,3,9],p [dm,dn,dp,cV,dZ,cU,I,e3,fE,fF] [1,12,7,7,4,24,17,1,20,11],p [j,bF,eF,e4,fG,e5,e6,fH,dq,fI] [14,2,2,6,6,-3,3,3,4,4],p [j,bw,e,bW,cx,cy,dr,ds,cz,fK] [21,8,1,3,3,1,-2,1,6,-4],p [j,bw,e,bW,cx,cy,dr,ds,cz,fL] [21,8,1,3,3,1,-2,1,6,-4],p [j,bw,e,bW,cx,cy,dr,ds,cz,fM] [21,8,1,3,3,1,-2,1,6,4],p [j,bw,e,dt,e4,cy,e5,e6,dq,fN] [14,4,2,2,4,2,-2,2,2,1],p [j,bw,e,bW,cx,cy,fO,fQ,cz,fR] [43,20,3,5,5,3,1,1,20,5],p [ba,bF,dW,bW,fS,dj,dX,fT,fU,dY] [5,7,3,1,1,6,-3,3,5,1],p [j,bw,e,dt,e7,e8,e9,bj,dq,ea] [43,20,5,5,3,1,1,3,20,5]]
@[reducible] def c9:List FQ.C:=[p [j,bw,e,dt,e7,e8,e9,bj,fW,ea] [43,20,5,5,3,1,1,3,20,5]]
@[reducible] def c10:List FQ.C:=[p [j,dF,fX,fY,fZ,dE,g0,g1,eb,g2,g3,d8] [68,68,40,100,18,5,9,36,177,9,180,480]]
@[reducible] def c11:List FQ.C:=[p [b3,i,e,d,f,h,g5,l,bb,cA,du,b9,cB,J] [2,B,40074860482,30707064908,9292935092,ce,888695386,bz,18585869384,11714274672,2600,9389560120,12725348947,10947952575],p [b3,i,b2,e,ec,f,h,N,bb,cA,b9,bc,ed] [1,g,25010909374,100321968804,21049682788,g,x,z,39999997000,ci,-10658749794,bh,46060594762],p [b3,i,j,d,h,dv,cW,N,cA,b9,bc,cc,ee] [1,g,3000,g,x,5150073528,19678028196,z,9999998500,9341250206,bh,13939404838,cf],p [b3,i,e,y,d,f,h,N,b9,bc,cX,q,bl] [3,bx,23636431428,27878801476,46060594762,cf,b7,bC,14084345380,bD,cj,cv,45450216084],p [b3,i,e,d,h,N,bb,bX,b9,bc,cX,q,bf] [1,g,21818215714,g,x,z,13939402238,cf,-4598155032,bh,1210667190,321968804,12728735448],p [b3,i,d,h,b5,dw,l,bb,cA,du,b9,bc,r,bj] [1,g,g,x,3639255182,13939402638,z,13939402238,1210669790,1300,9341247606,bh,19678028596,444347693],p [b3,i,b2,e,ec,f,h,bp,l,bb,b9,bA,dx,ed] [1,g,24849924972,bG,22099365176,g,x,cH,z,39999997000,-11547447780,ci,z,46504943755],p [b3,i,j,d,h,t,dv,cW,N,cA,b9,cc,ee] [1,g,3000,g,x,bh,5150073528,17900631824,z,9999998500,9341250206,13939404838,cf],p [b3,i,e,d,h,bp,l,bb,bX,b9,bA,dx,cX,g8] [1,g,2725112542,g,x,cH,6364367724,7575034514,7575037514,-10962522756,ci,6364367724,13939402638,5920018731],p [b3,i,e,y,d,f,h,bp,l,b9,bA,dx,bl,g9] [3,bx,20970337470,26990103490,46504943755,13495056245,b7,3149047764,bC,11862600415,482953206,bC,25657064311,19793151773],p [b3,i,e,d,h,bp,bb,bX,b9,bA,cX,bO,bf] [1,g,21818215714,g,x,cH,13939402238,cf,-4598155032,ci,1210667190,z,12728735448],p [b3,i,e,d,f,h,bp,l,bb,b9,bA,ca,cY,eh] [1,g,25450225084,12424962486,7575037514,x,cH,z,15150072028,20226320086,ci,18904456387,9674402690,9230056297],p [b3,i,bB,d,h,bp,l,bb,bX,b9,bA,ca,cY,dy] [3,bx,5450225084,bx,b7,3149047764,bC,19999991000,g,17953847716,482953206,11263144077,bZ,20485168735],p [b3,i,e,d,h,bp,l,bb,bX,b9,bA,ca,cY,dy] [1,g,2725112542,g,x,cH,z,7575034514,7575037514,5076245058,ci,3754381359,bR,5920018731],p [b3,i,d,f,h,bp,l,bb,bX,b9,bA,ca,ga,dy] [63,1260000000000,1249340686648,10659313352,25554092911,66130003044,27993986559,620086858216,298637849688,651971585140,10142017326,543683291201,7145965972,662492073131],p [b3,i,y,d,f,bp,l,bb,b9,bA,ca,cY,ef,eg] [6,bP,11714731747,113282008285,6717991715,bZ,bT,81413283393,356052792197,cv,446102929159,216844097621,b7,117739254975]]
@[reducible] def c12:List FQ.C:=[p [b3,i,e,d,f,h,bp,l,bb,b9,bA,ca,ef,cC] [105,2100000000000,2092416780156,1442263849526,657736150474,54695761553,110216671740,46656644265,1561471863260,1342236924020,16903362210,743856498872,5857139936,380513347617],p [b3,i,b2,e,d,bk,bE,bp,l,gb,bb,bX,du,gc] [27,de,1288976150743,1677856880557,de,15825249786,33725517888,13981906950,11997422811,417206003,1146548891869,535653953844,27822672597,133720212136],p [b3,i,bB,e,d,f,h,t,dw,N,bb,gd,gf] [3,bx,7800,32810377532,48159959938,11840040062,b7,bD,bZ,bC,45450208284,15472041632,15827876094]]
@[reducible] def c13:List FQ.C:=[p [b,i,e,d,f,h,t,dv,N,W,o,cZ,q,ei] [1,g,5757615672,16060596522,3939403478,x,bh,5150070668,z,200,9999998760,2121194804,bR,1640325962],p [b,i,e,y,cb,d,h,t,bk,N,W,o,cZ,q,ej] [2,B,13908155061,43602959282,605333595,B,659619575,ck,605333595,bz,400,10305189779,35142813616,cr,7019489412],p [b,i,e,y,d,f,dw,l,W,o,r,bj,w,dz,ei] [1,g,35845717788,2077945731,8561135490,cI,cj,z,200,bN,21796807482,bK,x,bi,5275958698],p [b,i,e,y,d,f,l,W,o,cZ,r,bj,w,dz,ej] [1,g,35845717788,2077945731,8561135490,cI,z,200,bN,cj,bL,bK,x,bi,3509744706],p [b,i,e,y,d,f,h,gh,l,W,o,cZ,r,bj,bc] [1,g,4346382492,10300141336,17700922484,2299077516,x,3509744706,z,200,4849928092,dh,6697520608,z,bh],p [b,e,y,d,bk,cW,N,A,W,o,c,d0,cz,b0,w] [2,270833247113,52712413635,B,cS,244760578,bz,B,33915301316,12742205726,3042349542,61344655438,65008020142,16767553200,cP],p [b,bB,e,y,cb,h,N,A,W,bq,c,q,bc,b1,el] [1,6060594242,B,bH,6060594762,x,z,g,52121189724,10000000000,-16060594762,321968804,bh,7700922484,20910522334],p [b,b2,e,d,f,h,N,A,W,o,q,bc,b1,d1] [3,4242389608,23636431428,46060594762,cf,b7,bC,bx,60000000600,27878801476,cv,bD,dh,cj],p [b,i,e,y,d,bk,cW,l,o,c,b4,dA,b0,w,D] [10,cJ,122829636875,87180549549,cJ,4103020385,1223802890,4443489930,235649057326,19655237640,60455957452,51026113792,83837766000,2221745465,281134303088],p [b,e,y,d,f,h,N,o,M,bq,c,q,bc,br,bs] [3,ct,11574144847,47838150393,1632615489,b7,bC,cL,bU,cR,bS,cv,bD,dJ,dK],p [b,e,y,d,f,h,N,o,M,bq,c,q,bc,bt,bu] [3,ct,11574144847,47838150393,1632615489,b7,bC,cL,bU,cR,bS,cv,bD,dI,g],p [b,e,y,d,f,h,l,A,o,M,bq,c,q,bc,bv] [3,ct,10241097868,46505103414,299568510,b7,bC,7064855368,29944493357,bU,df,bS,cv,bD,52935144632],p [b,bB,e,y,cb,h,t,N,A,W,bq,c,q,b1,el] [1,6060594242,B,bH,6060594762,x,bh,z,g,52121189724,10000000000,-16060594762,bR,7700922484,20910522334],p [b,j,e,d,f,h,t,N,A,W,o,c,q,d1,cV] [1,17845866146,11640331242,17700922484,2299077516,x,bh,z,g,5915654820,22444018178,dh,bR,bg,dh],p [b,e,d,f,h,t,l,A,W,o,c,q,b1,d1,gi] [2,43391555216,26101407464,13898592536,ce,ck,bz,B,38222604428,27797179072,bz,cr,1947604945,18097322888,14705665118],p [b,d,f,h,t,N,A,W,o,c,q,b1,d1,gj,gk] [6,bG,g,3794859510,dd,bT,bP,136363590892,39999982000,-8181794846,db,22114648041,10900413448,8181794846,31818226274]]
@[reducible] def c14:List FQ.C:=[p [b,i,bB,y,cb,d,t,N,c,q,d3,dB,gl,b0,D] [6,bP,14070499890,106563998570,26396713386,bP,dd,bT,76055602896,db,70042035302,13435983430,b7,51743060196,152111204592],p [b,y,cb,d,h,t,N,o,bq,c,d0,q,d3,br,bs] [15,49707646790,17205543058,231027674520,9487148775,13330472790,6665234895,37881238402,34486162740,17662139920,18616604712,31490477640,69353845718,-264675723160,-300000000000],p [b,y,cb,d,h,t,N,o,bq,c,d0,q,d3,bt,bu] [15,49707646790,17205543058,231027674520,9487148775,13330472790,6665234895,37881238402,34486162740,17662139920,18616604712,31490477640,69353845718,-164675723160,bG],p [b,e,d,h,t,N,A,o,bq,c,d0,q,d3,dB,bv] [3,47030131132,46205534904,b7,bD,bC,7064855368,40841944366,dg,3532427984,7164429554,bZ,488131174,9941529358,52935144632],p [b,j,f,h,t,N,M,bq,c,q,bd,I,V,br,bs] [9,80180570260,4897846467,b8,be,cq,bJ,cg,bM,bn,cL,dN,dQ,cE,cF],p [b,j,f,h,t,N,M,bq,c,q,bd,I,V,bt,bu] [9,80180570260,4897846467,b8,be,cq,bJ,cg,bM,bn,cL,dN,dQ,cG,bx],p [b,j,f,h,t,N,A,M,bq,c,q,bd,I,V,bv] [9,80180570260,4897846467,b8,be,cq,cm,bJ,cg,bM,bn,cL,dN,dQ,ch],p [b,i,j,t,c,q,bd,gm,I,V,dA,eg,bO,b0,D] [6,bP,327859971722,dd,197482216728,db,105827406616,b7,263775983716,bP,364279841496,216456514278,bT,51743060196,394964432256],p [b,j,f,h,t,U,M,c,q,bd,I,V,bO,br,bs] [9,cu,bo,b8,be,cg,bJ,bM,bn,bI,cd,bm,cl,cE,cF],p [b,j,f,h,t,U,M,c,q,bd,I,V,bO,bt,bu] [9,cu,bo,b8,be,cg,bJ,bM,bn,bI,cd,bm,cl,cG,bx],p [b,j,f,h,t,U,A,M,c,q,bd,I,V,bO,bv] [9,cu,bo,b8,be,cg,cm,bJ,bM,bn,bI,cd,bm,cl,ch],p [b,bB,e,bF,f,t,bk,l,A,W,c,q,bd,gn,b1] [2,141034538883,70998848325,4242245384,44242245384,ck,ce,bz,B,127514836880,-43757418240,cr,20059069815,45911069396,34584277672],p [b,i,j,t,l,c,q,bd,I,V,cC,b0,D,dB,go] [2,B,1351889390,ck,bz,25351867632,cr,21783956224,33957943980,B,9687602448,17247686732,50703734864,27826006244,x],p [b,i,t,l,c,b4,q,bd,I,V,b0,D,d4,cw,gp] [2,B,ck,bz,-5436067864,21100333048,cr,8867152960,61516678660,B,34366782632,73529196064,x,49032306490,34238191800],p [b,i,bB,j,t,l,c,b4,q,I,V,D,d4,gq,em] [18,360000000000,35521131136,86436140950,15996567348,76731847138,19808954488,52435866904,37788573168,473845731300,360000000000,249361372992,b8,68733565264,310458361176],p [b,i,j,t,U,W,c,q,I,V,gr,gu,em,gv,gw] [1,g,20000003000,bh,15401845488,30803691176,-15401845488,bR,bH,g,4849928092,15846194481,4598155032,24743095694,x]]
@[reducible] def c15:List FQ.C:=[p [b,i,j,t,l,W,c,q,bd,I,V,b0,d4,gx,gy] [6,bP,185333024842,dd,bT,32616408384,-16308203592,db,34563933176,192512510276,bP,51743060196,b7,213790420320,150489421176],p [b,i,bB,j,t,c,q,I,V,b0,D,d4,gz,gA,gB] [2,B,15599207216,38735052830,ck,65827405576,cr,52649525700,B,17247686732,131654810752,x,72152171426,bz,121426613832],p [b,i,t,bk,l,c,b4,q,bd,I,V,D,cw,dC,gC] [27,de,23994851022,17076867795,11997422811,-15824882388,67269221826,56682859752,94187789977,634187708977,de,237427117128,137353349821,260765128224,44899172994],p [b,i,j,t,bk,l,c,q,I,V,D,gE,dC,bf,gF] [1,g,393228865,bh,x,z,1076825578,bR,bH,g,2153650956,11628742974,9657967712,17111147651,10794330968],p [b,i,j,t,l,c,b4,q,I,V,D,dC,gG,bf,gH] [4,80000000000,25018680055,3554792744,1777395972,1777395972,10996266389,8397460704,79999988000,80000000000,47539856700,18392620128,2529906340,41392245146,19393727093],p [b,j,f,h,t,l,M,c,q,bd,I,V,cC,br,bs] [9,cu,bo,b8,be,cq,bJ,bM,bn,bI,cd,bm,cl,cE,cF],p [b,j,f,h,t,l,M,c,q,bd,I,V,cC,bt,bu] [9,cu,bo,b8,be,cq,bJ,bM,bn,bI,cd,bm,cl,cG,bx],p [b,j,f,h,t,l,A,M,c,q,bd,I,V,cC,bv] [9,cu,bo,b8,be,cq,cm,bJ,bM,bn,bI,cd,bm,cl,ch],p [b,e,y,bF,f,t,l,A,W,o,c,q,gI,en,b1] [1,252095277789,47019348611,19830467072,39830467072,bh,z,g,83996669160,65754057890,-31998334480,bR,cO,x,24881857856],p [b,i,e,y,d,t,l,o,c,b4,q,en,dA,b0,D] [1,g,41563276705,6670921835,g,bh,z,54892351870,bK,9656253684,bR,x,5430853010,bQ,45838478372],p [b,e,y,d,f,h,t,U,o,M,c,q,bO,br,bs] [3,ct,16838761906,53102767452,dg,b7,bD,cR,bI,bU,bS,bZ,df,dJ,dK],p [b,e,y,d,f,h,t,U,o,M,c,q,bO,bt,bu] [3,ct,16838761906,53102767452,dg,b7,bD,cR,bI,bU,bS,bZ,df,dI,g],p [b,e,y,d,f,h,t,U,A,o,M,c,q,bO,bv] [3,ct,16838761906,53102767452,dg,b7,bD,cR,7064855368,bI,bU,bS,bZ,df,52935144632],p [b,bB,e,d,l,A,o,M,c,r,bj,w,eo,dz,b0] [1,36843674689,12473124277,g,z,g,32473121277,20944000119,dc,bL,14550731937,x,33326864548,bi,bQ],p [b,bB,e,d,bk,l,A,o,M,c,r,bj,w,eo,b0] [2,49889831145,30690477093,B,cS,bz,B,70690471093,22193502390,64387004980,244760578,6124549718,cP,14135068168,16767553200],p [b,e,y,d,f,h,l,A,W,o,c,r,bj,w,b1] [10,309039405472,38975908699,97386135368,102613864632,4103020385,4443489930,cJ,270285629232,59608008245,-35142813616,1223802890,50695030871,2221745465,35188180172]]
@[reducible] def c16:List FQ.C:=[p [b,i,b2,j,d,b5,l,c,r,w,d5,cD,D,J,b1] [2,B,16024622034,60717758160,B,39999994000,5114098660,cI,41885962732,ce,bL,bV,22877728620,3282416308,16271349651],p [b,i,b2,j,d,b5,l,c,r,w,d5,dD,D,J,b0] [1,g,100349447183,cM,g,bH,cQ,dc,cK,x,48281268420,bV,dL,bi,bQ],p [b,i,b2,d,bk,b5,l,o,c,r,w,d5,cD,D,b1] [2,B,8632241803,B,cS,35890030077,1831682352,4109963923,4874031894,36134790655,cP,942984366,59512973086,9748063388,12988933343],p [b,i,b2,d,bk,b5,l,o,c,r,w,d5,dD,D,b0] [2,B,127658187975,B,cS,35890030077,61344655438,4109963923,64387004980,36134790655,cP,60455957452,119025946172,128774009560,16767553200],p [b,e,y,d,f,h,l,o,M,c,r,bj,w,br,bs] [6,dM,16347909185,79544589324,40455410676,2461812231,bT,53358895033,bg,42253036140,734281734,19860564471,1333047279,-105870289264,-120000000000],p [b,e,y,d,f,h,l,o,M,c,r,bj,w,bt,bu] [6,dM,16347909185,79544589324,40455410676,2461812231,bT,53358895033,bg,42253036140,734281734,19860564471,1333047279,-65870289264,B],p [b,e,y,d,f,h,l,A,o,M,c,r,bj,w,bv] [6,dM,16347909185,79544589324,40455410676,2461812231,bT,14129710736,53358895033,bg,42253036140,734281734,19860564471,1333047279,105870289264],p [b,e,d,f,h,bE,U,A,W,o,c,cB,b6,bl,b1] [5,74536865996,70910522334,29089477666,cN,10496825880,cj,bG,dP,58178940332,dH,4443490930,19793151773,33929299872,bg],p [b,i,b2,d,b5,l,o,c,b4,r,w,J,dD,D,b0] [1,g,14833282055,g,2077607660,z,17922389340,bK,9656253684,3020592026,x,bi,5430853010,45838478372,bQ],p [b,i,b2,j,d,b5,l,c,r,w,J,ep,D,gK,b1] [2,B,16024622034,60717758160,B,39999994000,5114098660,cI,41885962732,ce,3282416308,bV,22877728620,bL,16271349651],p [b,i,b2,j,d,f,b5,l,c,r,w,J,ep,D,b1] [1,g,bN,21908077732,15774599326,bL,3098394304,z,bK,4041378670,x,bi,cO,7213463636,di],p [b,i,b2,d,b5,l,o,c,b4,r,w,J,D,gL,b0] [1,g,14833282055,g,2077607660,z,17922389340,bK,9656253684,3020592026,x,bi,45838478372,5430853010,bQ],p [b,i,b2,j,d,b5,l,c,r,w,J,D,er,es,b1] [2,B,16024622034,60717758160,B,39999994000,5114098660,cI,41885962732,ce,3282416308,22877728620,bV,bL,16271349651],p [b,i,b2,j,d,b5,l,c,r,w,J,D,et,es,b0] [1,g,bN,cM,g,bH,cQ,dc,cK,x,bi,dL,bV,48281268420,bQ],p [b,i,b2,j,d,b5,l,c,r,w,J,D,er,eu,b1] [1,g,bN,cM,g,bH,z,bK,cK,x,bi,7213463636,44055867746,bL,di],p [b,i,b2,j,d,b5,c,r,w,J,D,et,eu,gM,b0] [1,g,bN,cM,g,bH,cN,cK,x,bi,6324765650,43611518753,cQ,z,bQ]]
@[reducible] def c17:List FQ.C:=[p [b,i,b2,j,d,b5,l,c,r,w,J,D,gN,gP,b0] [1,g,bN,cM,g,bH,cQ,dc,cK,x,bi,dL,48281268420,bV,bQ],p [b,i,b2,j,d,f,b5,l,c,r,w,J,D,gQ,b1] [1,g,bN,21908077732,15774599326,bL,3098394304,z,bK,4041378670,x,bi,7213463636,cO,di],p [b,i,b2,e,d,U,o,c,b4,r,w,J,D,gR,b0] [9,180000000000,68329302375,8455796110,180000000000,23155124113,188455769110,5306322212,bV,8486859294,b8,14770873386,379961187288,27154265050,134537482944],p [b,e,d,f,h,bE,U,o,c,b4,cB,b6,bl,br,bs] [9,cp,bm,bo,b8,bn,cn,dO,bY,bg,be,co,cs,cE,cF],p [b,e,d,f,h,bE,U,o,c,b4,cB,b6,bl,bt,bu] [9,cp,bm,bo,b8,bn,cn,dO,bY,bg,be,co,cs,cG,bx],p [b,e,d,f,h,bE,U,A,o,c,b4,cB,b6,bl,bv] [9,cp,bm,bo,b8,bn,cn,cm,dO,bY,bg,be,co,cs,ch],p [b,e,d,f,U,A,W,o,c,r,w,b6,J,bf,b1] [5,302228436596,7662863834,bV,33383321433,bG,dP,32879876932,dH,4714921830,cN,cO,8206040770,7181678153,bg],p [b,j,e,d,f,A,c,r,w,b6,J,bf,cD,d6,b1] [1,58421337940,55157335040,1210666990,18789333010,g,10000000100,3678031236,2000000020,z,7111301894,14849928192,67571407308,1367523435,10275958748],p [b,e,f,U,o,M,c,r,w,b6,J,bf,d6,br,bs] [15,994722466221,300000000000,92701544610,94722421221,43985225215,105632590350,21721851666,13275691863,99366779505,39772294662,88390184689,3788543088,-264675723160,-300000000000],p [b,e,f,U,o,M,c,r,w,b6,J,bf,d6,bt,bu] [15,994722466221,300000000000,92701544610,94722421221,43985225215,105632590350,21721851666,13275691863,99366779505,39772294662,88390184689,3788543088,-164675723160,bG],p [b,e,f,U,A,o,c,b4,r,w,b6,J,bf,d6,bv] [45,3028152623878,900000000000,322089859045,105972830520,328152488878,-122954481100,87970450430,65165554998,39827075589,342085563730,119316883986,265170554067,11365629264,794027169480],p [b,j,d,f,b5,l,A,W,c,r,w,J,bf,cD,b1] [1,21908077732,15774599326,bL,3098394304,z,g,12786536364,bK,4041378670,x,bi,bN,cO,di],p [b,i,d,b5,o,c,b4,r,w,ev,b6,J,bf,b0,D] [5,bG,bG,8166293335,91833691665,15811914625,cQ,12881215165,cN,23155124113,2221744965,8206040770,45679098246,74743046080,226526297902],p [b,e,d,f,U,o,M,c,r,w,b6,J,bf,br,bs] [3,144389472777,15154172352,44845827648,14751765834,25006153185,bU,bS,2828953098,b7,16084812813,4923624462,7827824909,dJ,dK],p [b,e,d,f,U,o,M,c,r,w,b6,J,bf,bt,bu] [3,144389472777,15154172352,44845827648,14751765834,25006153185,bU,bS,2828953098,b7,16084812813,4923624462,7827824909,dI,g],p [b,e,d,f,U,A,o,c,b4,r,w,b6,J,bf,bv] [9,441965463374,45462517056,134537482944,53052342545,cm,83815504598,bY,bg,8486859294,b8,57051483482,14770873386,23483474727,ch]]
@[reducible] def c18:List FQ.C:=[p [b,e,y,d,f,h,bE,U,A,W,o,c,b6,bc,b1] [5,74536865996,33929299872,70910522334,29089477666,cN,1609844020,cj,bG,dP,24249640460,dH,19793151773,4443490930,bg],p [b,b2,d,f,bk,b5,l,A,W,o,c,r,w,cD,b1] [2,4860304339,38114031268,1885968732,cS,24574217685,bz,B,32137905344,7881901387,3931047528,24818978263,cP,54798051256,12517441160],p [b,i,e,y,d,bk,o,c,b4,r,w,ev,b6,b0,D] [10,cJ,127273126805,140872757299,cJ,4103020385,186400339506,15211747710,61344655438,1223802890,2221745465,43027831918,4443489930,83837766000,275802115172],p [b,e,y,d,f,h,bE,U,o,c,b4,b6,bc,br,bs] [9,cp,cs,bm,bo,b8,2897719236,cn,78837533000,bY,bg,co,be,cE,cF],p [b,e,y,d,f,h,bE,U,o,c,b4,b6,bc,bt,bu] [9,cp,cs,bm,bo,b8,2897719236,cn,78837533000,bY,bg,co,be,cG,bx],p [b,e,y,d,f,h,bE,U,A,o,c,b4,b6,bc,bv] [9,cp,cs,bm,bo,b8,2897719236,cn,cm,78837533000,bY,bg,co,be,ch]]
end _F652_1
private theorem _k19:FQ.allOk 1 _F652_1.c0=true:=by decide +kernel
private theorem _k20:FQ.allOk 2 _F652_1.c1=true:=by decide +kernel
private theorem _k21:FQ.allOk 3 _F652_1.c2=true:=by decide +kernel
private theorem _k22:FQ.allOk 4 _F652_1.c3=true:=by decide +kernel
private theorem _k23:FQ.allOk 5 _F652_1.c4=true:=by decide +kernel
private theorem _k24:FQ.allOk 6 _F652_1.c5=true:=by decide +kernel
private theorem _k25:FQ.allOk 7 _F652_1.c6=true:=by decide +kernel
private theorem _k26:FQ.allOk 8 _F652_1.c7=true:=by decide +kernel
private theorem _k27:FQ.allOk 9 _F652_1.c8=true:=by decide +kernel
private theorem _k28:FQ.allOk 9 _F652_1.c9=true:=by decide +kernel
private theorem _k29:FQ.allOk 11 _F652_1.c10=true:=by decide +kernel
private theorem _k30:FQ.allOk 13 _F652_1.c11=true:=by decide +kernel
private theorem _k31:FQ.allOk 13 _F652_1.c12=true:=by decide +kernel
private theorem _k32:FQ.allOk 14 _F652_1.c13=true:=by decide +kernel
private theorem _k33:FQ.allOk 14 _F652_1.c14=true:=by decide +kernel
private theorem _k34:FQ.allOk 14 _F652_1.c15=true:=by decide +kernel
private theorem _k35:FQ.allOk 14 _F652_1.c16=true:=by decide +kernel
private theorem _k36:FQ.allOk 14 _F652_1.c17=true:=by decide +kernel
private theorem _k37:FQ.allOk 14 _F652_1.c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x443p0r11:EvenRules53 512 ⟨20000003000,3000,-19999997000,4598155032,10551917396,-15150072028,-9341250206,444348993,20000000000,20000000120,632476585,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u3:=h.pay.pos;have u6:=h.q.hv.1;have u8:=h.q.hc;have k7:=h.bi;have k9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·exact FQ.g13 _k30 0 u8 u6 k7 k9 u3 av ay ez ezr az q2 q1 q0
    ·rcases step53 r (0) with q5|q5
     ·rcases step53 k (-1) with q4|q4
      ·exact FQ.g13 _k30 1 u8 h.q.he.1 u6 h.q.hr k9 u3 yn ez ezr q2 q0 q4
      ·exact FQ.g13 _k30 2 u8 h.q.hi k7 u3 re un yn ezr q2 q0 q5 q4
     ·rcases h.uCases with q4|⟨q4,y5,o6,o1,w1⟩
      ·rcases step53 e (0) with q7|q7
       ·exact FQ.g13 _k30 3 u8 u6 h.q.hv.2 k7 k9 u3 yn q2 q0 q5 q4 q7
       ·exact FQ.g13 _k30 4 u8 u6 k7 u3 yn ez erz q2 q0 q5 q4 q7
      ·exact FQ.g13 _k30 5 u8 k7 u3 uv uk ay ez ezr az q2 q0 q4 o6
   ·rcases step53 r (0) with q0|q0
    ·rcases step53 k (-1) with q5|q5
     ·exact FQ.g13 _k30 6 u8 h.q.he.1 u6 h.q.hr k9 u3 ut ay ez q2 q1 j1 q5
     ·exact FQ.g13 _k30 7 u8 h.q.hi k7 u3 h.pay.pole.1 re un yn ezr q2 q0 q5
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·exact FQ.g13 _k30 8 u8 u6 k7 u3 ut ay ez erz q2 q1 j1 q0 q5
     ·rcases step53 e (0) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
       ·exact False.elim (FQ.f2 _k20 0 q0 q4 q7)
       ·exact FQ.g13 _k30 9 u8 u6 h.q.hv.2 k7 k9 u3 ut ay q2 q1 j1 q4 q7
      ·exact FQ.g13 _k30 10 u8 u6 k7 u3 ut ez erz q2 q1 q0 q5 q4
   ·rcases step53 k (0) with q0|q0
    ·exact FQ.g13 _k30 11 u8 u6 k7 k9 u3 ut ay ez q2 q1 j1 y0 q0
    ·exact FQ.g13 _k30 12 u8 h.q.he.2 k7 u3 ut ay ez erz q2 q1 j1 y0 q0
   ·rcases step53 k (0) with q0|q0
    ·exact FQ.g13 _k30 11 u8 u6 k7 k9 u3 ut ay ez q2 q1 j1 y0 q0
    ·exact FQ.g13 _k30 13 u8 u6 k7 u3 ut ay ez erz q2 q1 j1 y0 q0
   ·rcases step53 k (0) with q0|q0
    ·exact FQ.g13 _k30 11 u8 u6 k7 k9 u3 ut ay ez q2 q1 j1 y0 q0
    ·exact FQ.g13 _k30 12 u8 h.q.he.2 k7 u3 ut ay ez erz q2 q1 j1 y0 q0
   ·rcases step53 k (0) with q0|q0
    ·exact FQ.g13 _k30 11 u8 u6 k7 k9 u3 ut ay ez q2 q1 j1 y0 q0
    ·exact FQ.g13 _k30 14 u8 k7 k9 u3 ut ay ez erz q2 q1 j1 y7 q0
   ·rcases step53 a (2) with q0|q0
    ·exact FQ.g13 _k30 15 u8 h.q.hv.2 k7 k9 ut ay ez q2 q1 j1 y0 y7 q0
    ·exact FQ.g13 _k31 0 u8 u6 k7 k9 u3 ut ay ez q2 q1 j1 y7 q0
  ·exact FQ.g13 _k31 1 u8 h.q.he.1 u6 k7 h.pay.floor um ut ay rb ez erz az q2
  ·exact FQ.g13 _k31 2 u8 h.q.he.2 u6 k7 k9 u3 h.pay.pole.1 uk yn ez kwz q2
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u3:=h.pay.pos;have u6:=h.q.hv.1;have u7:=h.q.hv.2;have u8:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.uCases with q2|⟨q2,y2,o3,t5,w8⟩
  ·rcases splitMultiple53 hb0 (by decide) (0) with q1|q1
   ·exact FQ.g14 _k32 0 u8 u6 h.bi h.so u3 h.pay.pole.1 re yn hg ie hw q2 q1
   ·exact FQ.g14 _k32 1 u8 u6 u7 h.q.ha h.bi u3 h.pay.pole.1 h.pay.floor yn hg ie hw q2 q1
  ·rcases h.cash67 with q1|⟨q1,j1⟩
   ·exact False.elim (FQ.f1 _k19 0 y2 q1)
   ·rcases step53 T (2) with q0|q0
    ·rcases splitMultiple53 hb0 (by decide) (0) with q5|q5
     ·exact FQ.g14 _k32 2 u8 u6 u7 h.bi h.so uk ay hg ie q2 o3 j1 q0 q5
     ·exact FQ.g14 _k32 3 u8 u6 u7 h.bi h.so ay hg ie hw q2 o3 j1 q0 q5
    ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
     ·exact False.elim (FQ.f2 _k20 1 um q0 q5)
     ·exact FQ.g14 _k32 4 u8 u6 u7 h.bi h.so u3 ur ay hg ie hw q2 o3 q5
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u0:=h.pay.pole.1;have u2:=h.pay.floor;have u3:=h.pay.pos;have u4:=h.q.he.1;have u5:=h.q.he.2;have u6:=h.q.hv.1;have u7:=h.q.hv.2;have u8:=h.q.hc;have k0:=h.q.hi;have k2:=h.q.ha;have k7:=h.bi;have k8:=h.b0;have k9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.uCases with q2|⟨q2,y2,o3,t5,w8⟩
  ·rcases h.mains60 high.toHigh53 with ⟨q1,j1⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7,m0⟩|⟨q1,j1,y0,y7,m0⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·exact False.elim (FQ.f2 _k20 2 q2 q1 q0)
    ·rcases step53 r (341) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·exact False.elim (FQ.f8 _k26 0 u6 u7 k2 k8 k9 hg high.eq q5 q4)
      ·rcases h.cash67 with q7|⟨q7,y1⟩
       ·exact False.elim (FQ.f1 _k19 0 q1 q7)
       ·exact FQ.g14 _k32 5 u6 u7 k7 u2 un yn cm hg ie high.eq high.w2 q5 q4 y1
     ·rcases splitGap53 h.q.hp (by decide) (170) with q4|q4
      ·exact False.elim (FQ.f2 _k20 3 u5 q5 q4)
      ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
       ·rcases splitGap53 h.q.hp (by decide) (204) with q6|q6
        ·exact FQ.g14 _k32 6 u5 u6 u7 k2 u3 yn cm hg la high.eq q2 q0 q7 q6
        ·exact FQ.g14 _k32 7 u4 u6 k7 k9 u3 yn cm hg ie q2 q0 q7 q6
       ·rcases h.cash67 with q6|⟨q6,j8⟩
        ·exact False.elim (FQ.f1 _k19 0 q1 q6)
        ·rcases h.bucket hg with q3|⟨q3,y9⟩|⟨q3,y9⟩|⟨q3,y9⟩
         ·exact FQ.g14 _k32 8 u8 u6 u7 k7 u2 un ay ie high.eq high.w5 q4 q7 j8 q3
         ·exact FQ.g14 _k32 9 u6 u7 k7 k9 u3 yn ie lm la high.eq q2 q0 q3 y9
         ·exact FQ.g14 _k32 10 u6 u7 k7 k9 u3 yn ie lm la high.eq q2 q0 q3 y9
         ·exact FQ.g14 _k32 11 u6 u7 k7 k9 u3 ay cm ie lm la high.eq q2 q0 y9
   ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (204) with q5|q5
     ·exact FQ.g14 _k32 12 u5 u6 u7 k2 u3 u0 yn cm hg la high.eq q2 q0 q5
     ·rcases step53 a (0) with q4|q4
      ·exact FQ.g14 _k32 13 k0 u6 k7 k9 u3 u0 yn cm hg ie high.eq q2 q5 q4
      ·rcases step53 k (307) with q7|q7
       ·exact FQ.g14 _k32 14 u6 k7 k9 u3 u0 ay cm hg ie high.eq q2 q0 q5 q7
       ·exact FQ.g14 _k32 15 k7 k9 u3 u0 yn cm hg ie high.eq q2 q0 q5 q4 q7
    ·rcases h.bucket hg with q5|⟨q5,y3⟩|⟨q5,y3⟩|⟨q5,y3⟩
     ·exact FQ.g14 _k33 0 u8 u5 u7 k2 k7 u0 yn high.eq q2 j1 y0 y7 q0 q5
     ·exact FQ.g14 _k33 1 u7 k2 k7 u3 u0 yn ie la high.eq high.w2 q2 j1 q5 y3
     ·exact FQ.g14 _k33 2 u7 k2 k7 u3 u0 yn ie la high.eq high.w2 q2 j1 q5 y3
     ·exact FQ.g14 _k33 3 u6 k7 u3 u0 yn cm ie la high.eq high.w2 q2 j1 y0 y3
   ·rcases h.vCases with q0|⟨q0,j3,o7,o4,w4,x6⟩
    ·rcases step53 b (0) with q5|q5
     ·rcases splitGap53 h.q.hp (by decide) (170) with q4|q4
      ·exact False.elim (FQ.f6 _k24 0 u5 k2 hg lm j1 q0 q4)
      ·rcases step53 a (2) with q7|q7
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·rcases h.bucket hg with q3|⟨q3,y9⟩|⟨q3,y9⟩|⟨q3,y9⟩
         ·exact False.elim (FQ.f8 _k26 1 k0 ay high.eq j1 y0 q0 q4 q6 q3)
         ·exact FQ.g14 _k33 4 k0 k9 u3 u0 yn lm la high.eq q2 j1 q0 q5 q3 y9
         ·exact FQ.g14 _k33 5 k0 k9 u3 u0 yn lm la high.eq q2 j1 q0 q5 q3 y9
         ·exact FQ.g14 _k33 6 k0 k9 u3 u0 yn cm lm la high.eq q2 j1 q0 q5 y9
        ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
         ·exact False.elim (FQ.f9 _k27 0 u5 k0 u6 k8 k9 hg high.eq y0 q7 q3)
         ·rcases h.bucket hg with q8|⟨q8,t0⟩|⟨q8,t0⟩|⟨q8,t0⟩
          ·exact FQ.g14 _k33 7 u8 k0 u0 high.eq q2 j1 y7 q0 q5 q4 q7 q6 q3 q8
          ·exact FQ.g14 _k33 8 k0 k9 u3 u0 ya lm high.eq q2 j1 q0 q5 q6 q8 t0
          ·exact FQ.g14 _k33 9 k0 k9 u3 u0 ya lm high.eq q2 j1 q0 q5 q6 q8 t0
          ·exact FQ.g14 _k33 10 k0 k9 u3 u0 ya cm lm high.eq q2 j1 q0 q5 q6 t0
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact FQ.g14 _k33 11 u5 u6 k8 k9 u0 u2 ay cm hg high.eq q2 j1 y0 q6
        ·rcases h.bucket hg with q3|⟨q3,y9⟩|⟨q3,y9⟩|⟨q3,y9⟩
         ·rcases h.highCash64 high.toHigh53 with ⟨q8,t0⟩|q8|⟨q8,t0,m9,w0⟩|⟨q8,t0,m9,w0⟩
          ·exact False.elim (FQ.f1 _k19 1 q1 q8)
          ·exact False.elim (FQ.f1 _k19 2 q7 q8)
          ·exact FQ.g14 _k33 12 u8 k0 u0 ay high.eq q2 j1 q0 q5 q7 q6 q3 m9 w0
          ·rcases step53 i (0) with q9|q9
           ·rcases step53 p (663) with j0|j0
            ·exact False.elim (FQ.f9 _k27 1 u2 high.eq high.w5 j1 q0 q6 q3 w0 q9 j0)
            ·rcases step53 a (140) with j4|j4
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (69) with j2|j2
              ·rcases step53 w (744) with j5|j5
               ·rcases splitGap53 h.q.hp (by decide) (208) with j6|j6
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (67) with j7|j7
                 ·rcases step53 k (441) with j9|j9
                  ·exact FQ.g14 _k33 13 u8 u0 ay high.eq high.w5 q2 j1 q0 q5 q6 q3 w0 q9 j9
                  ·exact FQ.g14 _k33 14 u8 u5 k0 u0 ay high.eq high.w5 q2 q0 q5 q3 w0 j7 j9
                 ·rcases step53 k (441) with j9|j9
                  ·exact False.elim (FQ.f9 _k27 2 ya high.eq high.w5 j1 q0 q6 q3 q9 j7 j9)
                  ·rcases step53 p (696) with y4|y4
                   ·exact False.elim (FQ.f9 _k27 3 u5 high.eq high.w5 q0 q3 w0 q9 j6 j9 y4)
                   ·rcases step53 w (743) with y6|y6
                    ·rcases step53 p (699) with y8|y8
                     ·exact False.elim (FQ.f9 _k27 4 u5 hg high.eq q0 q6 w0 q9 j9 y6 y8)
                     ·exact FQ.g14 _k33 15 u8 k0 u0 ya hg high.eq q2 q0 q5 j6 j7 j9 y6 y8
                    ·exact False.elim (FQ.f5 _k23 0 u5 high.w5 q3 q9 j6 y6)
                ·exact FQ.g14 _k34 0 u8 k0 u0 ay hg high.eq q2 j1 q0 q5 q6 w0 j5 j6
               ·exact False.elim (FQ.f8 _k26 2 ay high.eq high.w5 j1 q0 q3 q9 j2 j5)
              ·rcases step53 e (0) with j5|j5
               ·exact False.elim (FQ.f3 _k21 0 k0 j1 q0 j5)
               ·rcases step53 k (442) with j6|j6
                ·exact False.elim (FQ.f8 _k26 3 ya high.eq high.w5 q6 q3 q9 j2 j5 j6)
                ·rcases step53 p (680) with j7|j7
                 ·exact False.elim (FQ.f9 _k27 5 u5 high.eq high.w5 q0 q3 w0 q9 j4 j6 j7)
                 ·rcases step53 r (419) with j9|j9
                  ·exact False.elim (FQ.f7 _k25 0 ya hg high.eq high.w5 q9 j2 j5 j9)
                  ·exact FQ.g14 _k34 1 u8 u5 k0 u0 high.eq q2 q0 q5 q6 q3 w0 j4 j2 j9
             ·rcases splitGap53 h.q.hp (by decide) (209) with j2|j2
              ·exact False.elim (FQ.f6 _k24 1 u5 hg high.eq high.w5 q9 j4 j2)
              ·rcases step53 k (442) with j5|j5
               ·exact False.elim (FQ.f7 _k25 1 high.w5 j1 q0 q6 q3 q9 j2 j5)
               ·rcases step53 p (668) with j6|j6
                ·rcases step53 w (746) with j7|j7
                 ·exact False.elim (FQ.f9 _k27 6 u2 high.eq j1 q0 q3 q9 j2 j5 j6 j7)
                 ·rcases splitGap53 h.q.hp (by decide) (210) with j9|j9
                  ·exact False.elim (FQ.f5 _k23 1 u5 high.w5 q3 q9 j7 j9)
                  ·rcases step53 a (146) with y4|y4
                   ·exact False.elim (FQ.f9 _k27 7 u2 high.eq j1 q0 q6 q3 q9 j6 j9 y4)
                   ·exact FQ.g14 _k34 2 u8 u0 u2 ay high.eq high.w5 q2 j1 q0 q5 q3 q9 j5 y4
                ·rcases step53 e (0) with j7|j7
                 ·exact False.elim (FQ.f3 _k21 0 k0 j1 q0 j7)
                 ·rcases step53 w (746) with j9|j9
                  ·exact FQ.g14 _k34 3 u8 k0 u0 u2 ay high.eq q2 q0 q5 q3 j2 j5 j7 j9
                  ·exact FQ.g14 _k34 4 u8 k0 u0 ay high.eq high.w5 q2 q0 q5 q3 j5 j6 j7 j9
           ·exact False.elim (FQ.f3 _k21 1 u5 j1 q0 q9)
         ·exact FQ.g14 _k34 5 k0 k9 u3 u0 ay lm high.eq q2 j1 q0 q5 q7 q3 y9
         ·exact FQ.g14 _k34 6 k0 k9 u3 u0 ay lm high.eq q2 j1 q0 q5 q7 q3 y9
         ·exact FQ.g14 _k34 7 k0 k9 u3 u0 ay cm lm high.eq q2 j1 q0 q5 q7 y9
     ·exact False.elim (FQ.f4 _k22 0 u5 k7 j1 q0 q5)
    ·exact False.elim (FQ.f6 _k24 2 u5 k0 high.w2 y0 q0 j3)
   ·rcases splitGap53 h.q.hp (by decide) (170) with q0|q0
    ·exact False.elim (FQ.f7 _k25 2 u6 u7 hg ie lm high.eq j1 q0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·exact False.elim (FQ.f8 _k26 4 u6 ay ie lm high.eq j1 q5)
     ·rcases step53 k (341) with q4|q4
      ·rcases step53 w (684) with q7|q7
       ·exact False.elim (FQ.f9 _k27 8 u6 k8 k9 hg ie high.eq j1 q0 q4 q7)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·rcases h.bucket hg with q3|⟨q3,y9⟩|⟨q3,y9⟩|⟨q3,y9⟩
         ·exact False.elim (FQ.f8 _k26 5 u6 ay ie high.eq high.w5 q0 q7 q6 q3)
         ·exact False.elim (FQ.f9 _k27 9 u6 u7 k2 k8 k9 ie high.eq j1 q4 q3)
         ·exact False.elim (FQ.f9 _k27 10 u6 u7 k2 k8 k9 ie high.eq j1 q4 q3)
         ·exact False.elim (FQ.f9 _k27 11 u6 u7 k2 k8 k9 ie high.eq j1 q4 q3)
        ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
         ·exact False.elim (FQ.f9 _k27 12 u6 u7 k8 k9 hg ie high.eq j1 q4 q3)
         ·exact False.elim (FQ.f9 _k27 13 u6 u7 k2 k8 k9 ie lm high.w5 q4 q3)
      ·rcases h.vCases with q7|⟨q7,y1,o8,o2,t6,w3⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact FQ.g14 _k34 8 u6 u7 k8 k9 u0 ay cm hg ie high.eq q2 j1 y7 q6
        ·rcases h.bucket hg with q3|⟨q3,y9⟩|⟨q3,y9⟩|⟨q3,y9⟩
         ·exact FQ.g14 _k34 9 u8 u6 u7 k7 u0 ay ie high.eq high.w5 q2 y7 q0 q6 q3
         ·exact FQ.g14 _k34 10 u6 u7 k7 k9 u3 u0 ya ie lm high.eq q2 q5 q3 y9
         ·exact FQ.g14 _k34 11 u6 u7 k7 k9 u3 u0 ya ie lm high.eq q2 q5 q3 y9
         ·exact FQ.g14 _k34 12 u6 u7 k7 k9 u3 u0 ya cm ie lm high.eq q2 q5 y9
       ·exact False.elim (FQ.f6 _k24 3 ie high.w2 j1 q7 y1)
   ·rcases splitGap53 h.q.hp (by decide) (170) with q0|q0
    ·exact False.elim (FQ.f7 _k25 2 u6 u7 hg ie lm high.eq j1 q0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·exact False.elim (FQ.f8 _k26 4 u6 ay ie lm high.eq j1 q5)
     ·rcases step53 k (341) with q4|q4
      ·rcases step53 w (684) with q7|q7
       ·exact False.elim (FQ.f9 _k27 8 u6 k8 k9 hg ie high.eq j1 q0 q4 q7)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·rcases h.bucket hg with q3|⟨q3,y9⟩|⟨q3,y9⟩|⟨q3,y9⟩
         ·exact False.elim (FQ.f8 _k26 5 u6 ay ie high.eq high.w5 q0 q7 q6 q3)
         ·exact False.elim (FQ.f9 _k27 9 u6 u7 k2 k8 k9 ie high.eq j1 q4 q3)
         ·exact False.elim (FQ.f9 _k27 10 u6 u7 k2 k8 k9 ie high.eq j1 q4 q3)
         ·exact False.elim (FQ.f9 _k27 11 u6 u7 k2 k8 k9 ie high.eq j1 q4 q3)
        ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
         ·exact False.elim (FQ.f9 _k27 12 u6 u7 k8 k9 hg ie high.eq j1 q4 q3)
         ·exact False.elim (FQ.f9 _k27 13 u6 u7 k2 k8 k9 ie lm high.w5 q4 q3)
      ·rcases h.vCases with q7|⟨q7,y1,o8,o2,t6,w3⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact FQ.g14 _k34 8 u6 u7 k8 k9 u0 ay cm hg ie high.eq q2 j1 y7 q6
        ·rcases h.bucket hg with q3|⟨q3,y9⟩|⟨q3,y9⟩|⟨q3,y9⟩
         ·exact FQ.g14 _k34 9 u8 u6 u7 k7 u0 ay ie high.eq high.w5 q2 y7 q0 q6 q3
         ·exact FQ.g14 _k34 10 u6 u7 k7 k9 u3 u0 ya ie lm high.eq q2 q5 q3 y9
         ·exact FQ.g14 _k34 11 u6 u7 k7 k9 u3 u0 ya ie lm high.eq q2 q5 q3 y9
         ·exact FQ.g14 _k34 12 u6 u7 k7 k9 u3 u0 ya cm ie lm high.eq q2 q5 y9
       ·exact False.elim (FQ.f6 _k24 3 ie high.w2 j1 q7 y1)
  ·rcases h.cash67 with q1|⟨q1,j1⟩
   ·exact False.elim (FQ.f1 _k19 0 y2 q1)
   ·rcases step53 r (342) with q0|q0
    ·exact False.elim (FQ.f6 _k24 4 u6 u7 hg ie lm o3 q0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
     ·rcases splitGap53 h.q.hp (by decide) (171) with q4|q4
      ·rcases step53 T (2) with q7|q7
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact False.elim (FQ.f9 _k27 14 u5 u6 u7 k8 k9 hg high.eq o3 q4 q6)
        ·exact FQ.g14 _k34 13 u5 u6 k7 ay cm ie lm high.eq q2 o3 j1 q4 q7 q6
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact False.elim (FQ.f9 _k27 14 u5 u6 u7 k8 k9 hg high.eq o3 q4 q6)
        ·exact FQ.g14 _k34 14 u5 u6 k7 u2 ay cm ie lm high.eq q2 o3 j1 q4 q6
      ·rcases step53 k (341) with q7|q7
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact FQ.g14 _k34 15 u6 u7 k7 k9 u3 ay cm hg ie high.eq q2 o3 j1 q6
        ·exact False.elim (FQ.f9 _k27 15 u6 u7 k8 k9 ie lm high.w5 o3 q7 q6)
       ·rcases h.bucket hg with q6|⟨q6,j8⟩|⟨q6,j8⟩|⟨q6,j8⟩
        ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·exact FQ.g14 _k35 0 u8 u4 k0 k7 uv ay high.eq q2 j1 q5 q7 q6 q3 q8
          ·exact FQ.g14 _k35 1 u8 u4 k0 k7 uv ay high.eq q2 j1 q5 q4 q6 q3 q8
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·exact FQ.g14 _k35 2 u8 u4 k7 u2 uv ay ie high.eq q2 j1 q5 q7 q6 q8
          ·exact FQ.g14 _k35 3 u8 u4 k7 u2 uv ay ie high.eq q2 j1 q5 q4 q6 q8
        ·exact FQ.g14 _k35 4 u6 u7 k7 k9 u3 ay ie lm high.eq q2 o3 j1 q6 j8
        ·exact FQ.g14 _k35 5 u6 u7 k7 k9 u3 ay ie lm high.eq q2 o3 j1 q6 j8
        ·exact FQ.g14 _k35 6 u6 u7 k7 k9 u3 ay cm ie lm high.eq q2 o3 j1 j8
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·rcases step53 e (0) with q7|q7
       ·rcases splitGap53 h.q.hp (by decide) (171) with q6|q6
        ·exact False.elim (FQ.f2 _k20 4 q0 q7 q6)
        ·rcases step53 k (342) with q3|q3
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·exact FQ.g14 _k35 7 u6 k7 k9 u3 um ya cm hg ie high.eq y2 q5 q7 q8
          ·exact False.elim (FQ.f9 _k28 0 u6 u7 k8 k9 ie lm high.w5 o3 q3 q8)
         ·rcases h.bucket hg with q8|⟨q8,t0⟩|⟨q8,t0⟩|⟨q8,t0⟩
          ·rcases splitGap53 h.q.hp (by decide) (172) with q9|q9
           ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
            ·exact False.elim (FQ.f6 _k24 5 hg high.eq o3 q7 q3 q9 j0)
            ·exact FQ.g14 _k35 8 u8 u4 k7 uv ay ie high.eq high.w5 q2 j1 q4 q6 q8 j0
           ·rcases step53 k (343) with j0|j0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with j4|j4
             ·rcases splitMultiple53 hb0 (by decide) (2) with j2|j2
              ·exact FQ.g14 _k35 9 u8 u4 k0 k7 uv ay high.eq q2 j1 q4 q3 q8 j4 j2
              ·exact False.elim (FQ.f7 _k25 3 u6 u7 ie high.w5 q8 q9 j0 j2)
             ·rcases splitMultiple53 hb0 (by decide) (2) with j2|j2
              ·exact FQ.g14 _k35 10 u8 u4 k0 k7 k9 uv ay high.eq q2 j1 q4 q3 q8 j2
              ·exact False.elim (FQ.f7 _k25 3 u6 u7 ie high.w5 q8 q9 j0 j2)
            ·rcases step53 r (347) with j4|j4
             ·rcases splitGap53 h.q.hp (by decide) (173) with j2|j2
              ·rcases splitMultiple53 hb0 (by decide) (2) with j5|j5
               ·exact False.elim (FQ.f5 _k23 2 hg high.eq o3 j0 j4 j5)
               ·exact FQ.g14 _k35 11 u8 u4 k7 uv ay ie high.eq high.w5 q2 j1 q4 q8 q9 j5
              ·exact False.elim (FQ.f2 _k20 5 u4 j4 j2)
             ·rcases step53 w (688) with j2|j2
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with j5|j5
               ·rcases splitMultiple53 hb0 (by decide) (2) with j6|j6
                ·exact FQ.g14 _k35 12 u8 u4 k0 k7 uv ay high.eq q2 j1 q4 q8 j0 j5 j6
                ·exact FQ.g14 _k35 13 u8 u4 k0 k7 uv ay high.eq q2 j1 q4 q8 j4 j5 j6
               ·rcases splitMultiple53 hb0 (by decide) (2) with j6|j6
                ·exact FQ.g14 _k35 14 u8 u4 k0 k7 uv ay high.eq q2 j1 q4 q8 j0 j2 j6
                ·exact FQ.g14 _k35 15 u8 u4 k0 k7 uv high.eq q2 j1 q4 q8 j4 j2 j5 j6
              ·rcases step53 k (344) with j5|j5
               ·exact False.elim (FQ.f6 _k24 6 u6 k8 k9 ie q7 j2 j5)
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with j6|j6
                ·rcases step53 r (349) with j7|j7
                 ·rcases splitGap53 h.q.hp (by decide) (174) with j9|j9
                  ·exact False.elim (FQ.f6 _k24 7 u6 ie high.w5 q7 q8 j2 j9)
                  ·exact False.elim (FQ.f2 _k20 6 u4 j7 j9)
                 ·rcases splitMultiple53 hb0 (by decide) (2) with j9|j9
                  ·exact False.elim (FQ.f6 _k24 8 ay high.eq q8 j2 j5 j6 j9)
                  ·exact FQ.g14 _k36 0 u8 u4 k0 k7 uv ay high.eq q2 j1 q4 q8 j6 j7 j9
                ·rcases splitMultiple53 hb0 (by decide) (2) with j7|j7
                 ·exact FQ.g14 _k36 1 u8 u4 k0 k7 k9 uv ay high.eq q2 j1 q4 q8 j5 j7
                 ·exact FQ.g14 _k36 2 u8 u4 u6 k7 ya ie high.eq high.w5 q2 j1 q4 q8 j6 j7
          ·exact FQ.g14 _k36 3 u6 k7 k9 u3 um ya ie high.eq high.w5 y2 q5 q7 q8 t0
          ·exact FQ.g14 _k36 4 u6 k7 k9 u3 um ya ie high.eq high.w5 y2 q5 q7 q8 t0
          ·exact FQ.g14 _k36 5 u6 k7 k9 u3 um ya cm ie high.eq high.w5 y2 q5 q7 t0
       ·rcases step53 k (341) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
         ·exact FQ.g14 _k36 6 u6 k7 k9 ya cm hg ie high.eq q2 j1 q5 q4 q7 q3
         ·exact False.elim (FQ.f9 _k27 15 u6 u7 k8 k9 ie lm high.w5 o3 q6 q3)
        ·rcases step53 p (1) with q3|q3
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·exact FQ.g14 _k36 7 k0 u6 k7 k9 cm high.eq q2 j1 q5 q4 q7 q6 q3 q8
          ·rcases h.bucket hg with q9|⟨q9,t1⟩|⟨q9,t1⟩|⟨q9,t1⟩
           ·exact False.elim (FQ.f11 _k29 0 u6 ie high.eq high.w5 q2 o3 j1 q4 q7 q3 q8 q9)
           ·exact FQ.g14 _k36 8 u6 k9 ya ie lm high.eq q2 j1 q5 q4 q7 q3 q9 t1
           ·exact FQ.g14 _k36 9 u6 k9 ya ie lm high.eq q2 j1 q5 q4 q7 q3 q9 t1
           ·exact FQ.g14 _k36 10 u6 k9 ya cm ie high.eq high.w5 q2 j1 q5 q4 q7 q3 t1
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·exact FQ.g14 _k36 11 k0 k7 k9 uv ay cm hg high.eq q2 j1 q4 q7 q6 q8
          ·rcases h.bucket hg with q9|⟨q9,t1⟩|⟨q9,t1⟩|⟨q9,t1⟩
           ·exact FQ.g14 _k36 12 u8 k7 uv ie high.eq high.w5 q2 j1 q0 q5 q4 q7 q8 q9
           ·exact FQ.g14 _k36 13 u6 k7 k9 ya ie lm high.eq q2 j1 q5 q4 q7 q9 t1
           ·exact FQ.g14 _k36 14 u6 k7 k9 ya ie lm high.eq q2 j1 q5 q4 q7 q9 t1
           ·exact FQ.g14 _k36 15 u6 k7 k9 ya cm ie high.eq high.w5 q2 j1 q5 q4 q7 t1
      ·rcases step53 k (341) with q7|q7
       ·rcases splitGap53 h.q.hp (by decide) (171) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
         ·exact False.elim (FQ.f9 _k27 14 u5 u6 u7 k8 k9 hg high.eq o3 q6 q3)
         ·exact False.elim (FQ.f8 _k26 6 u5 u6 u7 lm high.w5 o3 q7 q6 q3)
        ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
         ·exact FQ.g14 _k37 0 u6 u7 k7 k9 u3 um ya cm hg ie high.eq q5 q4 q3
         ·exact False.elim (FQ.f9 _k27 15 u6 u7 k8 k9 ie lm high.w5 o3 q7 q3)
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact FQ.g14 _k37 1 u4 k7 k9 u2 uv ay cm hg ie high.eq q2 j1 q7 q6
        ·rcases h.bucket hg with q3|⟨q3,y9⟩|⟨q3,y9⟩|⟨q3,y9⟩
         ·exact FQ.g14 _k37 2 u8 u6 u7 k7 u2 ie high.eq high.w5 q2 j1 q0 q5 q6 q3
         ·exact FQ.g14 _k37 3 u6 u7 k7 k9 u3 um ya ie high.eq high.w5 q5 q4 q3 y9
         ·exact FQ.g14 _k37 4 u6 u7 k7 k9 u3 um ya ie high.eq high.w5 q5 q4 q3 y9
         ·exact FQ.g14 _k37 5 u6 u7 k7 k9 u3 um ya cm ie high.eq high.w5 q5 q4 y9
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x443p0r11
section ProofsLocalPay71PriceProofE6463x328p0r1
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F652_2
open ProximityPrize.SubmissionBinaryLower.FQ.S
def gY:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)
def gZ:=a (a (a (a (a (a (a (a (m 20000003000 (s v0 v1)) (m 3000 v1)) (m (-19999997000) v2)) (m 4735982168 v3)) (m 10331910945 (s v4 v5))) (m (-15067892713) v6)) (m (-9310321595) (s v7 v5))) (m 937943834 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 3552750476 v11)
def h0:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def h1:=s (a (m 3 v6) v2) (m 2 v0)
def h2:=m 2 (a (s v3 v4) v7)
def h3:=m 2 (a (k 42) z1)
def h4:=a z0 z1
def h5:=s (a gY (m 15 v6)) (m 42 v0)
def h6:=s v4 v6
def h7:=s v8 v9
def h8:=a (k 2) z1
def h9:=s v0 v1
def ha:=m 128 (k 2)
def hb:=s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)
def hc:=m 5 (a (a (s (m 8 v3) (m 4 v4)) v6) v8)
def hd:=s (s (s gY (m 42 v0)) (k 16)) (m 15 v8)
def he:=s v1 v2
def hf:=m 2 v12
def hg:=m 2 (a (k 50) z1)
def hh:=m 2 (a (k 43) z1)
def cI:=L (k 2) v0
def bQ:=L v0 z0
def fs:=L h8 v0
def J:=L v0 z1
def gj:=L h4 v0
def A:=L v1 z0
def gv:=L h9 (m 2 z0)
def gD:=L (s v0 (m 2 v1)) (m 4 z0)
def gK:=L (a (k 85) z1) v1
def gQ:=L (s v1 v0) (m 2 (k 42))
def e2:=L (a (k 86) z1) v0
def eb:=L h9 (m 2 (k 43))
def ej:=L (a (k 87) z1) v1
def et:=L (s v1 v0) (m 2 (k 43))
def eA:=L v0 (a z1 h9)
def eG:=L (a (k 39) z1) v0
def eR:=L h9 (m 2 (k 19))
def eX:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def f8:=L h4 v2
def i:=L z0 v0
def cN:=L (k 2) (s (a (m 3 v1) v2) (m 2 v0))
def x:=L v2 z0
def dA:=L v3 (k 102)
def fv:=L hg (s v3 v1)
def fx:=L v3 (k 104)
def fD:=L (m 2 (a (k 51) z1)) (s v3 v1)
def fG:=L v1 v2
def fI:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def dI:=L v3 z0
def fP:=L h4 v1
def b7:=L z0 v1
def ca:=L (k 128) v2
def ga:=E v3 (s (a (m 2 v2) v1) v4)
def gd:=L v3 (k 154)
def dR:=L (s v4 v0) (m 2 (k 50))
def cX:=L (k 128) v1
def gf:=E v2 (s (a (m 2 v1) v0) v3)
def gg:=L (m 2 (a (s v4 v3) v2)) ha
def gh:=L (a (k 76) z1) v4
def gi:=L (m 5 v1) (a (a (s (a (m 4 v2) (m 4 v3)) (m 2 v0)) (m 5 v4)) (k 2))
def dS:=E v2 (k 128)
def ct:=L v4 z0
def gk:=L (s v3 v0) (m 2 (k 50))
def gl:=L (a (k 183) z1) v1
def bh:=L (a v1 v0) z1
def dT:=L (a v1 v0) v3
def dU:=G (m 2 (s (m 3 v4) (m 2 v2))) (a (m 3 (s v5 v1)) v3)
def gm:=L (k 3) v5
def gn:=L v4 (k 86)
def cY:=L (a v2 v1) z1
def cc:=L z0 v3
def go:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def gp:=E v5 (m 3 (k 128))
def gq:=L (s v4 v0) (m 2 (k 127))
def gr:=G (m 2 (s (m 3 v3) (m 2 v2))) (a (m 3 (s v1 v4)) v0)
def gs:=L (k 2) (s (a (m 3 v0) v5) (m 2 v4))
def bt:=L v5 z0
def gu:=L (s v3 v0) (m 2 (k 42))
def dV:=E v2 (s (a (m 2 v1) v3) v4)
def dW:=L (m 5 v2) (a (a (s (a (m 4 v1) (m 4 v4)) (m 2 v0)) (m 5 v5)) (k 2))
def gw:=L (s v4 v0) (m 2 (k 51))
def gx:=L (a (k 31) z1) v3
def gy:=L (a (k 39) z1) v3
def gz:=L (s v4 v0) (m 2 (k 53))
def gA:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def gB:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def gC:=E v4 z1
def dX:=E v5 z1
def cu:=L v1 (a z1 he)
def dY:=E v3 (s (a (m 2 v4) v1) v5)
def gE:=L (s (a (a (s (m 2 v5) v3) z1) v0) v1) z0
def gF:=L h3 (s v5 v0)
def bu:=E v4 (k 128)
def cZ:=L he (m 2 z0)
def gG:=L (a v0 v1) v2
def gH:=L v3 (s (a (m 2 v4) v0) (m 4 v1))
def gI:=L (s (a (a (s (m 2 v4) v3) z1) v2) v5) z0
def gJ:=E v1 z1
def cd:=L (a v1 v0) v2
def ce:=L (m 5 v3) (a (a (s (a (m 4 v4) (m 4 v5)) (m 2 v2)) (m 5 v1)) (k 2))
def d0:=L hh (s v5 v2)
def cv:=L v6 (k 85)
def cf:=L (m 128 h8) (m 2 (a (s v6 v5) v3))
def gL:=L v6 (k 86)
def gM:=L (a (k 86) z1) v5
def d1:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def gN:=L (a v2 v0) v5
def gO:=L v4 (k 154)
def gP:=L hg (s v6 v5)
def d2:=L v3 (k 76)
def gR:=L (m 128 (a z1 z1)) (m 2 (a (s v3 v6) v4))
def gS:=L (m 5 v0) (a (a (s (a (m 4 v1) (m 4 v2)) (m 2 v3)) (m 5 v4)) (k 2))
def gT:=L (k 2) (s (a (m 3 v3) v5) (m 2 v4))
def gU:=E v1 (k 128)
def gV:=L (m 128 h8) (m 2 (a (s v6 v2) v0))
def gW:=L v6 (k 109)
def gX:=L (m 2 (a (k 48) z1)) (s v2 v3)
def dZ:=L he v1
def e0:=L (k 128) v3
def e1:=E v4 (s (a (m 2 v3) v1) v5)
def df:=L (m 5 v4) (a (a (s (a (m 4 v3) (m 4 v5)) (m 2 v0)) (m 5 v6)) (k 2))
def br:=L v6 z0
def e3:=L (m 2 (a (k 14) z1)) he
def e4:=L (s v5 v0) (m 2 (k 50))
def e5:=L (m 2 (a (k 17) z1)) he
def e6:=L (s v5 v0) (m 2 (k 52))
def e7:=E v6 (s (a (m 2 v2) v5) v4)
def e8:=L (s (a (a (s (m 2 v4) v6) z1) v3) v5) z0
def e9:=L (s v4 v3) (m 2 (k 42))
def ea:=L h3 (s v5 v2)
def l:=L z0 v2
def ec:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def cm:=L (k 128) v6
def ed:=E v5 (s (a (m 2 v6) v2) v7)
def ee:=L v7 (k 85)
def ef:=L (m 2 (a (s v4 v7) v5)) ha
def eg:=L (k 2) (s (a (m 3 v6) v7) (m 2 v0))
def eh:=L (s (a (a (s (m 2 v5) v3) z1) v6) v1) (s (a (m 3 v6) v7) (m 2 v0))
def cJ:=L v7 z0
def ei:=L h3 (s v5 v6)
def dg:=L (a v3 v0) v4
def ek:=E v5 (s (a (m 2 v6) v1) v7)
def el:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v3)) (k 2))
def em:=L h3 (s v7 v4)
def dh:=E v6 (k 128)
def en:=L (a (k 172) z1) v5
def eo:=L he (m 2 z1)
def ep:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def er:=E v7 (s (a (m 2 v6) v1) v5)
def es:=L (s (a (a (s (m 2 v5) v7) z1) v4) v1) z0
def di:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def cK:=E v5 (s (a (m 2 v6) v7) v8)
def dj:=L (k 3) v7
def eu:=L (s v8 v0) (m 2 (k 43))
def cL:=L (m 2 (a (s v4 v8) v5)) ha
def ev:=L (s v8 v0) (m 2 (k 51))
def ew:=L (a (s (m 4 v2) (m 3 v1)) v3) (s (m 2 v4) v5)
def ey:=L (s (a (a (s (m 2 v8) v5) z1) v0) v7) (s (a (m 3 v0) v2) (m 2 v1))
def ez:=L v7 (k 2)
def cM:=L h9 v0
def dk:=E v2 (s (a (m 2 v3) v0) v4)
def dl:=L (m 5 v2) (a (a (s (a (m 4 v3) (m 4 v4)) (m 2 v5)) (m 5 v6)) (k 2))
def dm:=L (k 2) (s (a (m 3 v5) v7) (m 2 v6))
def dn:=E v3 (k 128)
def dp:=L (m 128 h8) (m 2 (a (s v8 v4) v2))
def eB:=L (m 2 (a (k 13) z1)) h9
def eC:=L v8 (k 109)
def eD:=E v1 (s (a (m 2 v2) v3) v4)
def eE:=L (m 5 v1) (a (a (s (a (m 4 v2) (m 4 v4)) (m 2 v0)) (m 5 v5)) (k 2))
def eF:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v1)) v3) v0)) (m 15 v0)) (m 42 v5)) (k 21)) (m 15 v3)) (m 20 (s (a (m 3 v0) v6) (m 2 v5)))) (m 2 v8)
def eH:=L (a (k 109) z1) v7
def eI:=L v8 (k 196)
def eJ:=L (m 2 (a (k 17) z1)) h9
def eK:=L v8 (k 110)
def eL:=L (a (a (s (s (s (m 8 v0) (m 4 v1)) (k 34)) (m 31 v2)) v3) v4) v5
def eM:=E v1 (s (a (m 2 v6) v3) v7)
def eN:=L (m 5 v1) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v2)) (k 2))
def eO:=L (k 2) (s (a (m 3 v4) v8) (m 2 v2))
def eP:=L v8 z0
def eQ:=L (a (k 110) z1) v0
def eS:=L v5 (k 141)
def eT:=L v3 (k 39)
def dq:=L (k 128) v5
def eU:=L (a v2 v0) v6
def dr:=E v4 (s (a (m 2 v5) v7) v8)
def ds:=L (s (a (a (s (m 2 v8) v4) z1) v6) v7) z0
def eV:=L h3 (s v8 v6)
def dt:=L v3 (k 85)
def eW:=L v4 (k 172)
def du:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def eY:=L (a v1 v0) v6
def eZ:=L (m 2 (a (s v3 v8) v4)) ha
def f0:=L (s v5 v6) v5
def f1:=L (a v1 v0) v7
def f2:=E v4 (s (a (m 2 v8) v5) v9)
def f3:=L (s (a (a (s (m 2 v9) v4) z1) v7) v5) z0
def f4:=E v8 (m 3 (k 128))
def f5:=L (m 2 h4) (s v5 v6)
def f6:=L v3 (k 255)
def f7:=G (m 2 (s (m 3 v3) (m 2 v2))) (a (m 3 (s v0 v4)) v5)
def f9:=L (m 5 v6) (a (a (s (a (m 4 v2) (m 4 v3)) (m 2 v5)) (m 5 v4)) (k 2))
def fa:=L z1 v7
def fb:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v6)) v0) v5)) (m 4 v9)) (m 10 v7)) (m 48 v4)) (k 28)) v10
def fc:=L (m 2 (a z1 z1)) h9
def fd:=L h4 v5
def fe:=L (s v9 (m 2 v7)) (m 4 z0)
def ff:=L (a (k 85) z1) v8
def fg:=L v10 z1
def fh:=L v3 (k 87)
def fi:=E v4 (s (a (m 2 v5) v6) v7)
def fj:=L (a (s hc (m 18 v9)) (m 10 v10)) v11
def fk:=L z1 v10
def fl:=L (s (a (a (s hc (m 4 v9)) (m 10 v10)) (m 48 v2)) (k 28)) v11
def fm:=E v5 (k 128)
def fo:=L h4 v8
def fp:=L (s v9 (m 2 v10)) (m 4 z0)
def bR:=L (a (k 85) z1) v3
def fq:=L v11 z1
def fr:=L hh (s v7 v8)
def U:=T (a (a gZ (m 553225629 v12)) (m 200 v10)) z0
def e:=L z0 v11
def c:=L v1 v0
def o:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def g:=L z0 v12
def dv:=L (a v2 (m 3 v5)) v8
def f:=L v8 (a z1 h7)
def b1:=L (a (a v6 v0) v2) z1
def cO:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def dw:=L (s (m 2 v7) (m 2 v0)) v8
def b0:=E (a (s v3 v4) v7) z0
def bD:=L (k 2) v10
def bE:=L (s v10 (m 2 v5)) (m 4 z0)
def be:=L z0 v6
def dx:=L z0 v4
def b6:=L z0 v5
def t:=L z0 h7
def bf:=L (m 4 h4) (s v10 (m 2 v5))
def dy:=L v3 (n z1)
def cP:=L v6 v4
def dz:=L (a (n z1) z1) v3
def bF:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cQ:=L h4 v4
def h:=L z0 v10
def j:=L (m 2 v5) v10
def cR:=L v3 (s v8 (m 2 v7))
def ft:=L h7 (m 2 z0)
def y:=L (a v0 v2) z1
def fu:=L (m 2 h4) h6
def cS:=L (m 2 h4) h7
def bs:=L h4 v6
def bG:=L (a (s v8 (m 2 v7)) z1) v3
def cn:=L (a v4 (m 2 v7)) (m 2 v8)
def b8:=L v6 z1
def cT:=L h4 v3
def fw:=L (s hd (m 10 (a (s (s (m 7 v8) (m 12 v7)) (m 4 v4)) (k 3)))) hf
def dB:=L (s hd (m 20 (a (s (s (m 3 v8) (m 5 v7)) (m 2 v4)) z1))) hf
def dC:=L v8 (k 2)
def dD:=L h8 v8
def b2:=L (a (a hb v8) v6) v12
def bS:=L v5 z1
def fy:=L (s (m 5 hb) (m 40 v4)) (m 3 (a (a v12 (m 8 v10)) (m 4 v5)))
def dE:=L v7 (a v4 v0)
def fz:=L (k 128) h2
def dF:=L v5 (a v3 v0)
def fA:=L z0 (a (a v3 v7) v0)
def fB:=L h2 (n (k 128))
def b:=T (a (a (a (a gZ (m 20000000120 v6)) (m 553225629 v12)) (m 200 v10)) (m 200 v13)) z0
def D:=L (k 128) v13
def q:=L (a v0 v2) v6
def fC:=L h2 (m 128 z0)
def fE:=L (m 128 h4) h2
def co:=L z0 v8
def b5:=L (s v13 (k 128)) v11
def d:=E v7 (s (a (m 2 v13) v8) v4)
def bT:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def fF:=L v4 (k 85)
def z:=L (m 128 h8) h2
def V:=L (s (a (a (s gY (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v12
def b9:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def cU:=L v7 (k 154)
def fH:=L hg h6
def I:=L h2 ha
def cp:=L (a (k 76) z1) v3
def r:=E v13 (k 128)
def cq:=L (a (k 154) z1) v7
def b3:=G (m 2 (s (m 3 v4) (m 2 v13))) (a (m 3 (s v8 v0)) v6)
def bg:=L (m 5 v7) (a (a (s (a (m 4 v13) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def bH:=E v13 (m 2 (k 128))
def bI:=E v11 v13
def bU:=E v13 (m 3 (k 128))
def bV:=L (m 2 v13) (m 3 v11)
def bW:=L (m 4 (k 128)) v11
def ba:=L (a v2 v5) z1
def dG:=L (a (s gY (m 18 v10)) (m 10 v5)) v12
def W:=L z1 v5
def cr:=L (a (k 86) z1) v4
def bJ:=L h7 (m 2 z1)
def dH:=L h6 (m 2 (k 43))
def fJ:=L v10 (k 2)
def bX:=L (k 3) v8
def cV:=L (m 2 (a (k 51) z1)) h6
def fK:=L h8 v10
def cW:=L hh h6
def cs:=L h7 v8
def bY:=L (m 2 (a z1 z1)) h7
def fL:=L (a (k 86) z1) v3
def fM:=L (a v4 z1) v7
def fN:=L h2 (m 128 z1)
def dJ:=L (a (k 102) z1) v4
def fO:=L h6 (m 2 (k 51))
def dK:=E v2 z1
def dL:=E v8 z1
def bZ:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def fQ:=L (s (s (s h5 (k 31)) (m 15 v8)) (m 20 h0)) hf
def fR:=L v12 (k 373)
def fS:=L (a (k 373) z1) v12
def fT:=L (m 2 (a (k 127) z1)) h6
def dM:=L h1 h0
def bi:=L (k 2) h1
def fU:=L (s (s (s h5 (k 31)) (m 15 v8)) (m 20 h1)) hf
def dN:=L h3 h6
def fV:=L h0 h1
def fW:=L (s (s (s h5 (k 21)) (m 15 v8)) (m 20 h0)) hf
def bK:=L (s (s (s h5 (k 21)) (m 15 v8)) (m 20 h1)) hf
def fX:=L v8 (k 20)
def fY:=L h6 (m 2 (k 48))
def fZ:=L (a (k 20) z1) v8
def g0:=L h7 (m 2 (k 13))
def dO:=L (a (k 109) z1) v3
def g1:=L (m 2 (a (k 13) z1)) h7
def g2:=L v7 (k 183)
def g3:=L v8 (k 31)
def g4:=L h7 (m 2 (k 17))
def g5:=L (a (k 104) z1) v4
def dP:=L (m 2 (a (k 52) z1)) h6
def g6:=L v8 (k 38)
def g7:=L (m 2 (a (k 53) z1)) h6
def g8:=L (a (k 110) z1) v3
def g9:=L (a (k 141) z1) v12
def cb:=L h0 z0
def dQ:=L (s (s (a gY (m 35 v6)) (k 25)) (m 21 v0)) v12
def gb:=L h1 z1
def gc:=L (a (k 255) z1) v3
def w:Int:=3552750476
def B:Int:=937943834
def M:Int:=20000000000
def N:Int:=553225629
def b4:Int:=1659676887
def bb:Int:=1875887668
def bc:Int:=7105500952
def bd:Int:=854298718
def bj:Int:=17763752380
def bk:Int:=19999997000
def bl:Int:=2813831502
def bm:Int:=2897477018
def bn:Int:=1106451258
def bo:Int:=2766128145
def bp:Int:=468971967
def bq:Int:=84253662
def bv:Int:=100000000000
def bw:Int:=1281448077
def bx:Int:=1448738509
def bz:Int:=427149359
def bA:Int:=4346215527
def bB:Int:=4689719170
def bC:Int:=7103973252
def bL:Int:=16685856739
def bM:Int:=21316502856
def bN:Int:=2562896154
def bO:Int:=40000000000
def bP:Int:=4979030661
def cg:=-17111071813
def ch:Int:=10658251428
def ci:Int:=12084445072
def cj:Int:=33567841717
def ck:Int:=5627663004
def cl:Int:=7361220904
def cw:Int:=11269854779
def cx:Int:=13024711813
def cy:Int:=17274241456
def cz:Int:=1875887868
def cA:Int:=21800790983
def cB:Int:=45792053496
def cC:Int:=7688688462
def cD:Int:=8441494506
def cE:Int:=8692431054
def cF:Int:=9310321595
def cG:Int:=9581883487
def cH:Int:=9864214814
def d3:=-10658251428
def d4:=-3552751874
def d5:Int:=112282569464
def d6:Int:=113550956652
def d7:Int:=123270107576
def d8:Int:=1312339307256
def d9:Int:=143434968291
def da:Int:=186105911684
def db:Int:=270750889929
def dc:Int:=353931212944
def dd:Int:=388064042032
def de:Int:=426068787056
@[reducible] def c0:List FQ.C:=[p [cI,bQ] [1,1],p [bQ,cI] [1,1],p [fs,J] [1,1]]
@[reducible] def c1:List FQ.C:=[p [gj,A,gv] [1,1,1],p [cI,A,gD] [1,2,1],p [J,gK,gQ] [1,1,1],p [e2,A,eb] [1,1,1],p [J,ej,et] [1,1,1],p [eA,eG,eR] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [J,eX,A,f8] [3,1,1,2],p [i,cN,x,A] [2,1,1,3]]
@[reducible] def c3:List FQ.C:=[p [i,cN,x,dA,fv] [2,1,1,3,3],p [i,cN,x,fx,fD] [2,1,1,3,3],p [J,fG,fI,dI,fP] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [J,b7,ca,ga,gd,dR] [1,1,2,-1,1,1],p [i,cX,gf,gg,gh,dA] [2,4,-2,1,2,4],p [J,gi,dS,ct,gk,gl] [2,1,4,5,4,5]]
@[reducible] def c5:List FQ.C:=[p [i,bh,ca,dT,dU,gm,gn] [3,2,4,1,1,3,6],p [J,b7,cY,cc,go,gp,gq] [5,3,3,3,1,-4,6],p [J,b7,ca,gr,gs,bt,gu] [19,6,8,2,3,3,12],p [J,cX,dV,dW,gw,bt,gx] [7,6,-5,1,9,5,5],p [J,cX,dV,dW,bt,gy,gz] [7,6,-5,1,5,5,9],p [J,b7,gA,gB,gC,dX] [2,1,1,1,-3,1],p [i,cu,dY,gE,gF,bu,cZ] [4,2,1,1,3,2,2],p [gG,gH,gI,gJ,dX] [1,1,1,-5,1]]
@[reducible] def c6:List FQ.C:=[p [i,bh,cd,ce,bu,d0,cv,cf] [10,4,6,2,8,2,10,5],p [i,bh,cd,ce,bu,d0,gL,cf] [10,4,6,2,8,2,10,5],p [i,bh,cd,ce,gM,bu,cv,cf] [10,6,4,2,2,8,10,5],p [i,bh,cd,ce,bu,cv,d0,cf] [10,4,6,2,8,10,2,5],p [i,b7,d1,gN,gO,gP,d2,gR] [14,2,2,6,4,6,10,3],p [gS,gT,bt,gU,gV,ct,gW,gX] [2,2,2,8,5,6,10,2],p [J,dZ,e0,e1,df,br,e3,e4] [7,5,6,-5,1,5,5,9],p [J,dZ,e0,e1,df,e5,br,e6] [7,5,6,-5,1,5,5,9],p [i,bh,ca,dT,dU,e7,e8,e9] [6,4,2,2,2,3,3,3],p [i,bh,cd,ce,ea,bu,cv,cf] [10,4,6,2,2,8,10,5]]
@[reducible] def c7:List FQ.C:=[p [i,bh,l,cc,ec,cm,ed,ee,ef] [7,3,3,1,1,6,-3,5,1],p [i,cu,dY,eg,eh,cJ,ei,bu,cZ] [8,6,3,1,3,4,9,6,6],p [i,cu,dg,ek,el,em,dh,en,eo] [5,7,5,7,1,3,18,12,7],p [i,cu,dg,ep,er,es,cZ] [3,1,3,1,2,2,1]]
@[reducible] def c8:List FQ.C:=[p [J,b7,cY,cc,di,cm,cK,dj,eu,cL] [5,7,3,1,1,6,-3,3,5,1],p [J,b7,cY,cc,di,cm,cK,dj,cL,ev] [5,7,3,1,1,6,-3,3,1,5],p [J,b7,l,cc,ew,cm,cK,ey,ez,cL] [10,1,7,3,3,8,-4,5,1,3],p [cM,dk,dl,dm,cJ,dn,dp,br,eB,eC] [6,-6,12,8,8,36,27,44,6,54],p [J,eD,eE,br,dS,eF,bt,dR,eH,eI] [62,-10,6,20,4,1,32,34,40,2],p [cM,dk,dl,dm,cJ,dn,dp,eJ,br,eK] [6,-6,12,8,8,36,27,6,44,54],p [eL,eM,eN,eO,eP,dh,x,eQ,eS,eT] [27,48,12,17,17,144,863,216,27,21],p [i,b7,d1,dq,eU,dr,ds,eV,dt,eW] [14,2,2,6,6,-3,3,3,4,4],p [i,bh,l,du,dq,eY,dr,ds,dt,eZ] [14,4,2,2,4,2,-2,2,2,1]]
@[reducible] def c9:List FQ.C:=[p [i,bh,l,du,f0,f1,f2,f3,f4,f5,f6] [21,8,3,3,1,1,-2,1,-4,1,6]]
@[reducible] def c10:List FQ.C:=[p [cM,ca,f7,f9,fa,fb,fc,fd,fe,ff,fg,fh] [99,64,28,12,6,3,99,67,12,120,3,216]]
@[reducible] def c11:List FQ.C:=[p [i,b7,d1,fi,fj,fk,fl,fm,fo,fp,bR,fq,fr] [960,240,240,80,1,4,15,160,160,78,160,16,80]]
@[reducible] def c12:List FQ.C:=[p [U,e,l,c,o,g,dv,f,b1,cO,dw,b0,bD,bE] [3,ch,61313796406,45953698837,14046301163,b4,2813827602,bl,28092601126,17111077013,3900,13884655822,22613266493,16985602889],p [U,e,be,l,dx,o,g,b6,t,b1,b0,bf,dy] [1,w,24932104287,bv,21021589350,M,N,bd,B,39999997000,-10689678405,cz,45953696237],p [U,e,i,c,g,cP,b6,t,cO,b0,bf,ct,dz] [1,w,3000,M,N,5067894213,20854295718,B,9999998500,cF,cz,14046303363,14046303763],p [U,e,l,c,o,g,b6,t,b1,bF,b0,bf,cQ] [4,14211001904,49481509717,66975288187,cx,2212902516,3417194872,3751775336,43160491239,17111079613,7105494954,7503551472,17111069213],p [U,e,be,l,dx,o,g,h,j,f,b1,b0,cR,dy] [1,w,24932104287,bv,22897477018,M,N,bz,bx,B,39999997000,-12565566073,B,46891640071],p [U,e,i,c,g,h,cP,b6,t,cO,b0,ct,dz] [1,w,3000,M,N,cz,5067894213,17102519982,B,9999998500,cF,14046303363,14046303763],p [U,e,l,c,g,h,j,f,b1,bF,b0,cR,cQ,ft] [2,bc,5203687139,bO,bn,bd,bm,cx,15067889713,15067895713,-22496676149,cx,28092602326,11148824145],p [U,e,l,y,c,o,g,h,j,f,b0,cR,br,fu] [3,ch,18650159574,26216710858,46891640071,13108359929,b4,bw,bA,bl,9194941852,bl,23402887156,cA],p [U,e,l,c,g,h,j,b1,bF,b0,cQ,cS,bs] [1,w,22138911289,M,N,bz,bx,14046300763,14046303763,-4735982168,1021589350,B,cx],p [U,e,l,c,o,g,h,j,f,b1,b0,bG,cn,dI] [2,bc,50407374278,24932104287,15067895713,bn,bd,bm,bb,30135785426,41526671639,39849811830,20862849749,18986967281],p [U,e,b8,c,g,h,j,f,b1,bF,b0,bG,cn,cT] [3,ch,5203687139,60000000000,b4,bw,bA,bl,19999991000,M,19688163889,14571030606,cE,19325079787],p [U,e,l,c,g,h,j,f,b1,bF,b0,bG,cn,cT] [2,bc,5203687139,bO,bn,bd,bm,bb,15067889713,15067895713,11390880213,9714020404,5794954036,11148824145],p [U,e,c,o,g,h,j,f,b1,bF,b0,bG,fw,cT] [63,223823279988,1198917552754,61082447246,10490864689,26910409617,91270526067,59090461542,761072710132,127298655942,0xeb5be02b41,915403535978,12181174969,758904177227],p [U,e,y,c,o,h,j,f,b1,b0,bG,cn,dB,dC] [6,bM,4361962993,111617738209,8382261791,bN,cE,ck,82108971843,327539488931,405577933837,199160947781,b4,103293680811],p [U,e,l,c,o,g,h,j,f,b1,b0,bG,dB,dD] [315,1119116399940,6245164052298,4328916918308,1971083081692,140043903509,134552048085,456352630335,295452307710,4660830780530,3938995340195,2173106952251,17111084813,1270783323051],p [U,e,l,y,c,b2,bS,j,f,fy,b1,dw,dE,fz] [27,95924262852,558559264550,703976633642,540000000000,12250553343,30664707414,29156663316,25324483518,895512880,394582549908,37575036861,504837540795,130848230240]]
@[reducible] def c13:List FQ.C:=[p [U,e,b8,l,c,o,g,h,dF,t,b1,fA,fB] [6,bM,15600,59597972638,97702346510,22297653490,3319353774,11255327208,17384862108,ck,90407340678,28427189590,30995732835]]
@[reducible] def c14:List FQ.C:=[p [b,e,l,c,o,g,h,cP,j,dF,t,D,q,fC] [1,w,6185209772,15953697997,4046302003,N,1380848236,5067891353,495039632,1907397754,B,200,9999998760,2632009796],p [b,e,l,y,c,g,h,b2,j,dv,t,D,q,dE,fE] [4,14211001904,21135146452,79363526124,80000000000,1191313166,3240981461,1021589350,4262570011,1021589350,3751775336,800,20750018978,68444287252,13558321736],p [b,l,y,co,c,b2,b6,t,b5,q,d,bT,fF,z,V] [1,167197661051,14159275591,652738159,M,bq,1792242652,B,w,cl,1776375338,41419290389,46561404351,ci,bp],p [b,e,l,c,g,b6,t,D,q,b9,d,bf,cU,fH,d2] [1,w,25792064056,4735978648,N,bd,B,15264021552,15264018352,7632010676,-7632010676,cz,cF,2699900269,10528039184],p [b,e,i,c,o,g,b6,t,D,q,b9,d,bf,I,cp] [9,31974754284,5314860984,131731563171,9959942843,bP,cC,cD,38308495786,63543213656,19154246993,-19154246993,16882990812,36916475756,58228411352],p [b,e,l,y,c,o,g,b6,f,q,d,bf,r,I,cq] [2,bc,56035021682,22147453080,23994163053,16005836947,bn,1708597436,bb,cH,bb,3751775736,3751774936,cw,cA],p [b,e,be,i,c,b2,b6,f,q,b3,d,bg,r,z,V] [1,w,1291010028,70182498,M,bq,1792242652,B,bk,10008286172,33391915847,1960749976,34593686710,ci,bp],p [b,l,y,c,g,b6,t,f,q,b3,b9,d,bf,bH,bI] [3,8535201696,cG,cB,b4,bN,794228901,2019602601,30537416201,8637120728,bC,20826991533,5627663604,d4,d3],p [b,l,y,c,g,b6,t,f,q,b3,b9,d,bf,bU,bV] [3,8535201696,cG,cB,b4,bN,794228901,2019602601,30537416201,8637120728,bC,20826991533,5627663604,-1398,w],p [b,l,y,c,g,b6,t,f,b5,q,b3,b9,d,bf,bW] [3,8535201696,cG,cB,b4,bN,794228901,2019602601,7105499554,30537416201,8637120728,bC,20826991533,5627663604,3552751874],p [b,e,i,c,ba,f,d,dG,W,cr,r,bJ,dH,fJ,z] [1,w,3000,M,bk,44473713358,47239841503,N,22634776272,92134995328,94479682806,43535769524,7698235552,8082173454,13432503664],p [b,e,i,c,b2,ba,f,d,W,V,cr,r,bJ,dH,z] [1,w,19898793894,M,bq,bk,40766552230,43195665727,21792239652,bp,85057687720,86391331254,39828608396,cl,ci],p [b,e,l,c,o,g,bS,f,D,q,d,bD,bX,I,cV] [7,24869253332,64277843698,105953692717,34046307283,3872579403,20282339126,6565606838,7629592416,68092593566,-3814795508,13131215076,10380402346,17470369695,cj],p [b,e,l,c,o,g,bS,f,D,q,d,bX,I,fK,cV] [7,24869253332,64277843698,105953692717,34046307283,3872579403,20282339126,6565606838,7629592416,68092593566,-3814795508,10380402346,17470369695,13131215076,cj],p [b,e,be,i,c,ba,f,d,W,V,r,bJ,bR,bE,I] [1,w,7698235552,26554833192,M,bk,2255333470,5021461615,21960746976,N,10042923030,1317389636,42218379888,337014648,7676686280],p [b,e,be,i,c,ba,f,d,W,V,r,bJ,cW,bE,z] [1,w,92134995328,26554833192,M,bk,44473713358,47239841503,21960746976,N,94479682806,43535769524,84436759776,337014648,13432503664]]
@[reducible] def c15:List FQ.C:=[p [b,e,be,i,c,b2,ba,f,d,W,V,r,bJ,bR,I] [1,w,cl,19898793894,M,bq,bk,1918318822,4347432319,21792239652,bp,8694864438,980374988,38848233408,7339671632],p [b,e,be,i,c,b2,ba,f,d,W,V,r,bJ,cW,z] [1,w,85057687720,19898793894,M,bq,bk,40766552230,43195665727,21792239652,bp,86391331254,39828608396,77696466816,ci],p [b,e,l,c,o,g,bS,cs,D,q,d,bD,bY,br,I] [5,bj,74685181256,70885803124,29114196876,bo,14487385090,17111071813,34222144626,58228378752,cg,9379439340,cA,cj,cy],p [b,e,be,i,c,o,b2,ba,f,d,W,V,r,fL,I] [1,w,cl,15977293942,18039250024,1960749976,bq,12156997096,B,3367057331,13949239748,bp,6734114462,33946358468,6849484138],p [b,e,be,c,b2,ba,f,q,d,bg,W,V,r,cW,z] [5,bj,46839107318,bv,421268310,350912490,bB,99649072510,16835286655,39828608396,9312125750,2344859835,192985005894,30024858516,60422225360],p [b,e,l,c,o,cs,D,q,d,W,V,bY,bs,bE,I] [5,bj,273846407696,15563240224,84436759776,30941712538,34222144626,36099353592,cg,9803749880,bo,35631431708,2391824168,1685073240,cy],p [b,e,c,o,bS,ba,f,d,dG,V,r,bs,bE,bR,I] [6,bM,104191324368,15808675632,5968681940,56765279472,ck,22224431874,2660659331,658694443,44448862548,46189413312,39271318522,213788590248,42107948772],p [b,e,c,ba,q,d,bg,W,V,cr,r,bY,bs,bE,z] [5,bj,bv,10405584170,89594400830,13830640725,44473713358,20209334050,bo,21920378658,205556133882,bB,37844203646,1685073240,67162518320],p [b,e,b8,l,c,o,g,cs,D,q,d,W,bY,bf,I] [5,bj,cj,74685181256,70885803124,29114196876,bo,17111071813,34222144626,58228378752,cg,4271493590,cA,9379439340,cy],p [b,e,i,c,o,b2,ba,f,d,W,V,r,bs,bR,I] [1,w,15977293942,18039250024,1960749976,bq,12156997096,B,3367057331,13949239748,bp,6734114462,cl,33946358468,6849484138],p [b,e,l,c,b2,q,d,bg,W,V,cr,r,bY,bs,z] [1,w,867761336,M,bq,20867758336,2429113497,8153310446,1792242652,bp,4316672802,37471468578,B,2800083460,ci],p [b,l,c,o,g,f,q,b3,d,bD,W,bX,V,bH,bI] [39,d8,dc,de,4889942792,36579809526,dd,d5,db,6416199896,53856963688,da,bL,-46185774362,-138557268564],p [b,l,c,o,g,f,q,b3,d,bD,W,bX,V,bU,bV] [39,d8,dc,de,4889942792,36579809526,dd,d5,db,6416199896,53856963688,da,bL,-18174,46185756188],p [b,l,c,o,g,f,b5,q,b3,d,bD,W,bX,V,bW] [39,d8,dc,de,4889942792,36579809526,92371494202,dd,d5,db,6416199896,53856963688,da,bL,46185774362],p [b,l,y,o,g,h,j,t,b5,D,q,b9,fM,d,fN] [1,57956821300,14046300243,5985607100,N,bz,bx,B,w,17567143576,11939303857,7007196450,17924910437,-7007196450,10624812466],p [b,i,c,g,h,j,t,b5,D,cU,cp,x,dJ,fO] [1,3000,M,N,bz,bx,B,w,3552750676,cF,4735982168,bk,15264018352,4932107407]]
@[reducible] def c16:List FQ.C:=[p [b,be,i,c,g,h,j,f,b5,D,d,cU,cp,x,cV] [1,16201962186,3000,M,N,bz,bx,B,w,1676863008,B,8372377761,4735982168,bk,cw],p [b,y,c,o,g,h,t,b5,D,q,d,I,dK,dL,bt] [5,cj,70885803124,29114196876,bo,9379439340,bB,bj,51985897006,24660537035,cg,cy,-74685181256,cg,14487385090],p [b,l,y,o,g,h,j,f,b5,D,q,d,I,cq,d2] [2,200000000000,70135779186,bO,bn,bd,bm,bb,bc,3353726016,cH,bb,cw,45794954036,47988326106],p [b,c,o,g,h,j,f,b5,D,q,d,I,cq,cp,x] [2,35067889593,4932110407,bn,bd,bm,bb,bc,3353726016,cH,bb,cw,10727064443,22147453080,10407337558],p [b,y,c,o,g,h,t,b5,q,d,I,cq,dK,dL,bt] [2,23824316088,23155731549,16844268451,bn,3751775736,bb,bc,cH,3552750676,12108286283,25992948503,-61065610706,3552750676,5794954036],p [b,e,b8,l,y,c,h,j,t,d,bZ,fQ,z,r,fR] [10,35527504760,262252681690,475758263446,675758233446,200000000000,4271493590,14487385090,9379438340,472468580390,311573755760,16089482463,345469560100,944937158780,26646708636],p [b,e,b8,y,co,c,h,j,t,d,bT,bZ,z,r,fS] [1,w,772624885,3999997000,1363160821,M,bz,bx,B,4341571471,4000000000,5704732292,2367991084,8683142742,N],p [b,y,co,c,g,h,j,t,q,b9,d,bT,bZ,bH,bI] [15,47909417435,15711430147,228960267480,8298384435,6407240385,21731077635,14069157510,40506430573,35519866260,17763750385,17376160488,68995046792,-17763759370,-53291257140],p [b,co,c,o,g,h,j,t,q,d,bT,bZ,bU,bV,fT] [60,38066618238,0xf650fa49b0,142079465040,33193537740,25628961540,86924310540,56276630040,353663392032,154484285235,69504641952,192550903473,166858539430,71055009520,250287851085],p [b,l,c,g,h,j,t,b5,q,b9,d,bT,bZ,dM,bW] [3,44457080608,cB,b4,bw,bA,bl,7105499554,39989222605,bC,3552750077,6617518127,1074839842,cG,3552751874],p [b,e,i,h,j,d,bi,fU,x,A,dN,r,dC,cS,z] [6,bM,319252956838,bN,cE,183858435798,101286146306,b4,254479666046,120000000000,340652869956,367716870396,200455204668,ck,47401484244],p [b,e,b8,l,b7,o,h,b2,j,f,D,d,bi,fV,I] [2,bc,136328510481,76729481341,5551786736,45551786736,bd,bn,bm,bb,92302999060,-46151499330,16343833347,49133838256,36389999536],p [b,e,i,h,j,f,d,bi,x,A,r,dD,z,dM,fW] [6,bM,16450405766,bN,cE,ck,70307479146,63435827422,103078390510,120000000000,140614957092,32274371640,47401484244,80357418912,b4],p [b,e,h,j,f,d,bg,bi,x,A,r,z,bK,bQ,fX] [18,63949508568,cC,26077293162,16882989012,-16179475866,d6,38906206730,498486765950,360000000000,421844871276,142204452732,bP,139900377122,16727841732],p [b,e,h,j,f,d,bg,x,A,r,z,bK,bQ,fY,fZ] [14,49738506664,5980091026,20282339126,13131213676,-77427714668,101286146306,357451546060,280000000000,250289153088,110603463236,3872579403,234175848336,116718620190,51833134314],p [b,e,b8,i,h,j,f,d,bg,x,A,r,bK,g0,dO] [18,63949508568,9685337794,98297104378,cC,26077293162,65211820240,15421513630,50348977660,459580559220,360000000000,232238934300,bP,48328831228,284408905464]]
@[reducible] def c17:List FQ.C:=[p [b,e,b8,i,h,j,cs,D,d,x,A,bK,g1,dO,g2] [2,bc,12264810346,38893554742,bd,bm,15131565600,41327644180,-20663821890,51064506580,bO,N,17007453268,31600989496,50348977660],p [b,e,b8,i,h,j,f,d,x,A,r,z,bK,g3,dJ] [2,bc,12264810346,38893554742,bd,bm,bb,61286145266,51064506580,bO,122572290132,15800494748,N,64942513888,d6],p [b,e,b8,i,h,j,f,d,x,A,r,z,bK,g4,g5] [2,bc,12264810346,38893554742,bd,bm,66818401556,61286145266,51064506580,bO,122572290132,15800494748,N,64942513888,d6],p [b,e,i,h,b2,j,f,d,bi,x,A,r,z,dP,g6] [3,ch,99878110487,bw,b4,bA,bl,62055033933,45664042492,105664033492,60000000000,124110067266,13742680800,120536128368,57581525544],p [b,e,h,b2,j,f,d,bg,bi,x,A,r,z,bQ,g7] [5,bj,2135746795,bo,7243692545,bB,7455847315,19193841848,31321106508,131321091508,bv,91687061022,22904468000,19076953719,28148970648],p [b,e,i,h,j,f,d,bg,x,A,r,g8,dP,g9,bs] [5,bj,58138126195,2135746795,7243692545,bB,bB,8372377761,99999985000,bv,42868948384,23679910840,22859762851,bo,64265055408],p [b,i,o,g,h,j,t,b3,b9,d,bi,x,A,bH,bI] [9,80112696427,6058807803,bP,3844344231,13038646581,cD,25911362184,15253111953,62480974599,28517813600,d7,d9,-10658255622,-31974754284],p [b,i,o,g,h,j,t,b3,b9,d,bi,x,A,bU,bV] [9,80112696427,6058807803,bP,3844344231,13038646581,cD,25911362184,15253111953,62480974599,28517813600,d7,d9,-4194,ch],p [b,i,o,g,h,j,t,b5,b3,b9,d,bi,x,A,bW] [9,80112696427,6058807803,bP,3844344231,13038646581,cD,21316498662,25911362184,15253111953,62480974599,28517813600,d7,d9,10658255622],p [b,e,l,y,b7,o,h,j,f,D,q,d,cb,dQ,I] [1,w,239481215069,43723803874,18266210980,38266210980,bz,bx,B,63854719658,62692564275,-31927359729,35631431708,N,24833707316],p [b,e,l,y,c,h,j,f,q,d,bg,dQ,dN,r,z] [5,bj,175767538665,23028448618,bv,2135746795,7243692545,bB,252739075047,18520359895,43535769524,bo,30361873164,211183796886,67162518320],p [b,l,y,c,o,g,h,j,f,q,b3,d,cb,bH,bI] [3,32229808155,bL,52896026748,bC,b4,bw,bA,bl,47128049408,16535322881,36623395839,15796404306,d4,d3],p [b,c,o,g,h,j,q,b3,d,cb,gb,bU,bV,cS,gc] [18,354299102421,5700897579,9958061322,cC,26077293162,298619451805,70021300963,185974397010,24089505879,38576903879,49230580856,bM,16882989012,73845883866],p [b,l,y,c,o,g,h,j,f,b5,q,b3,d,cb,bW] [3,32229808155,bL,52896026748,bC,b4,bw,bA,bl,7105499554,47128049408,16535322881,36623395839,15796404306,3552751874],p [b,b8,l,c,o,g,h,j,f,q,b3,d,cb,bH,bI] [3,bL,32229808155,52896026748,bC,b4,bw,bA,bl,63813906147,16535322881,36623395839,15796404306,d4,d3]]
end _F652_2
private theorem _k38:FQ.allOk 1 _F652_2.c0=true:=by decide +kernel
private theorem _k39:FQ.allOk 2 _F652_2.c1=true:=by decide +kernel
private theorem _k40:FQ.allOk 3 _F652_2.c2=true:=by decide +kernel
private theorem _k41:FQ.allOk 4 _F652_2.c3=true:=by decide +kernel
private theorem _k42:FQ.allOk 5 _F652_2.c4=true:=by decide +kernel
private theorem _k43:FQ.allOk 6 _F652_2.c5=true:=by decide +kernel
private theorem _k44:FQ.allOk 7 _F652_2.c6=true:=by decide +kernel
private theorem _k45:FQ.allOk 8 _F652_2.c7=true:=by decide +kernel
private theorem _k46:FQ.allOk 9 _F652_2.c8=true:=by decide +kernel
private theorem _k47:FQ.allOk 10 _F652_2.c9=true:=by decide +kernel
private theorem _k48:FQ.allOk 11 _F652_2.c10=true:=by decide +kernel
private theorem _k49:FQ.allOk 12 _F652_2.c11=true:=by decide +kernel
private theorem _k50:FQ.allOk 13 _F652_2.c12=true:=by decide +kernel
private theorem _k51:FQ.allOk 13 _F652_2.c13=true:=by decide +kernel
private theorem _k52:FQ.allOk 14 _F652_2.c14=true:=by decide +kernel
private theorem _k53:FQ.allOk 14 _F652_2.c15=true:=by decide +kernel
private theorem _k54:FQ.allOk 14 _F652_2.c16=true:=by decide +kernel
private theorem _k55:FQ.allOk 14 _F652_2.c17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x328p0r1:EvenRules53 128 ⟨20000003000,3000,-19999997000,4735982168,10331910945,-15067892713,-9310321595,937943834,3552750476,20000000120,553225629,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u0:=h.pay.pole.1;have u3:=h.pay.pos;have u6:=h.q.hv.1;have u8:=h.q.hc;have k7:=h.bi;have k9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·exact FQ.g13 _k50 0 u8 u6 k7 k9 u3 av ay ez ezr az q2 q1 q0
    ·rcases step53 r (0) with q5|q5
     ·rcases step53 k (-1) with q4|q4
      ·exact FQ.g13 _k50 1 u8 h.q.he.1 u6 h.q.hr k9 u3 un yn ez q2 q0 q4
      ·exact FQ.g13 _k50 2 u8 h.q.hi k7 u3 re un yn ezr q2 q0 q5 q4
     ·exact FQ.g13 _k50 3 u8 u6 k7 k9 u3 un yn ez erz q2 q0 q5
   ·rcases step53 r (0) with q0|q0
    ·rcases step53 k (-1) with q5|q5
     ·exact FQ.g13 _k50 4 u8 h.q.he.1 u6 h.q.hr k9 u3 u0 ut ay ez q2 j1 q5
     ·exact FQ.g13 _k50 5 u8 h.q.hi k7 u3 u0 re un yn ezr q2 q0 q5
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·exact FQ.g13 _k50 6 u8 u6 k7 u3 u0 ut ay ez erz q2 j1 q0 q5
     ·rcases step53 e (0) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
       ·exact False.elim (FQ.f2 _k39 0 q0 q4 q7)
       ·exact FQ.g13 _k50 7 u8 u6 h.q.hv.2 k7 k9 u3 u0 ut ay q2 j1 q4 q7
      ·exact FQ.g13 _k50 8 u8 u6 k7 u3 u0 ut ez erz q2 q0 q5 q4
   ·rcases step53 k (0) with q0|q0
    ·exact FQ.g13 _k50 9 u8 u6 k7 k9 u3 u0 ut ay ez q2 j1 y0 q0
    ·exact FQ.g13 _k50 10 u8 h.q.he.2 k7 u3 u0 ut ay ez erz q2 j1 y0 q0
   ·rcases step53 k (0) with q0|q0
    ·exact FQ.g13 _k50 9 u8 u6 k7 k9 u3 u0 ut ay ez q2 j1 y0 q0
    ·exact FQ.g13 _k50 11 u8 u6 k7 u3 u0 ut ay ez erz q2 j1 y0 q0
   ·rcases step53 k (0) with q0|q0
    ·exact FQ.g13 _k50 9 u8 u6 k7 k9 u3 u0 ut ay ez q2 j1 y0 q0
    ·exact FQ.g13 _k50 10 u8 h.q.he.2 k7 u3 u0 ut ay ez erz q2 j1 y0 q0
   ·rcases step53 k (0) with q0|q0
    ·exact FQ.g13 _k50 9 u8 u6 k7 k9 u3 u0 ut ay ez q2 j1 y0 q0
    ·exact FQ.g13 _k50 12 u8 k7 k9 u3 u0 ut ay ez erz q2 j1 y7 q0
   ·rcases step53 a (2) with q0|q0
    ·exact FQ.g13 _k50 13 u8 h.q.hv.2 k7 k9 u0 ut ay ez q2 j1 y0 y7 q0
    ·exact FQ.g13 _k50 14 u8 u6 k7 k9 u3 u0 ut ay ez q2 j1 y7 q0
  ·exact FQ.g13 _k50 15 u8 u6 h.q.hv.2 k7 h.pay.floor um ut ay rb ez az hz.hw q2
  ·exact FQ.g13 _k51 0 u8 h.q.he.2 u6 k7 k9 u3 u0 uk yn ez kwz q2
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
  ·exact FQ.g14 _k52 0 h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 re ut uk yn hg ie q2
  ·exact FQ.g14 _k52 1 h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.pos h.pay.pole.1 h.pay.floor ut av yn hg ie hw q2
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u0:=h.pay.pole.1;have u2:=h.pay.floor;have u3:=h.pay.pos;have u4:=h.q.he.1;have u5:=h.q.he.2;have u6:=h.q.hv.1;have u7:=h.q.hv.2;have u8:=h.q.hc;have k0:=h.q.hi;have k2:=h.q.ha;have k7:=h.bi;have k8:=h.b0;have k9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨q2,y2⟩|⟨q2,y2,o3,t5⟩|⟨q2,y2,o3,t5⟩|⟨q2,y2,o3,t5,w8⟩|⟨q2,y2,o3,t5,w8⟩
  ·rcases h.uCases with q1|⟨q1,j1,y0,y7,m0⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·exact False.elim (FQ.f2 _k39 1 q2 q1 q0)
    ·rcases step53 r (85) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·exact False.elim (FQ.f8 _k45 0 u6 u7 k2 k8 k9 hg high.eq q5 q4)
      ·rcases h.cash67 with q7|⟨q7,y1⟩
       ·exact False.elim (FQ.f1 _k38 0 q2 q7)
       ·exact FQ.g14 _k52 2 u6 u7 k2 k7 u2 un yn cm ie high.eq high.w2 q5 q4 y1
     ·rcases h.bucket hg with q4|⟨q4,y5⟩|⟨q4,y5⟩|⟨q4,y5⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with q7|q7
       ·exact False.elim (FQ.f2 _k39 2 u5 q5 q7)
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·rcases step53 w (154) with q3|q3
         ·rcases splitGap53 h.q.hp (by decide) (50) with q8|q8
          ·exact False.elim (FQ.f5 _k42 0 u5 k2 hg high.eq q3 q8)
          ·rcases step53 k (76) with q9|q9
           ·exact FQ.g14 _k52 3 u8 u6 k7 u3 un yn hg ie la high.eq q0 q3 q8 q9
           ·exact FQ.g14 _k52 4 u8 k0 k7 k9 u3 un yn hg ie la high.eq q0 q6 q9
         ·exact FQ.g14 _k52 5 u8 u6 u7 k7 k9 u3 un ay ie high.eq q0 q4 q6 q3
        ·rcases h.cash67 with q3|⟨q3,y9⟩
         ·exact False.elim (FQ.f1 _k38 0 q2 q3)
         ·exact FQ.g14 _k52 6 u8 u4 k0 k7 u2 un ay ie lm high.eq high.w5 q4 q6 y9
      ·exact FQ.g14 _k52 7 u6 u7 k7 u3 un yn ay ie lm la high.eq q0 q4 y5
      ·exact FQ.g14 _k52 8 u6 u7 k7 u3 un yn ay ie lm la high.eq q0 q4 y5
      ·exact FQ.g14 _k52 9 u6 u7 k7 u3 un yn ay cm ie lm la high.eq q0 y5
   ·rcases h.cash67 with q0|⟨q0,j3⟩
    ·exact False.elim (FQ.f1 _k38 0 q2 q0)
    ·rcases step53 r (86) with q5|q5
     ·exact False.elim (FQ.f6 _k43 0 u6 u7 hg ie lm y0 q5)
     ·rcases h.bucket hg with q4|⟨q4,y5⟩|⟨q4,y5⟩|⟨q4,y5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
       ·rcases splitGap53 h.q.hp (by decide) (43) with q6|q6
        ·rcases step53 T (2) with q3|q3
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·exact False.elim (FQ.f9 _k46 0 u5 u6 u7 k8 k9 hg high.eq y0 q6 q8)
          ·exact FQ.g14 _k52 10 u8 k0 k7 uv ay high.eq y2 q1 q5 q4 q7 q6 q3 q8
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·exact False.elim (FQ.f9 _k46 0 u5 u6 u7 k8 k9 hg high.eq y0 q6 q8)
          ·exact FQ.g14 _k52 11 u8 k0 k7 u2 uv ay high.eq q1 j3 q5 q4 q7 q6 q8
        ·rcases step53 k (85) with q3|q3
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·rcases step53 T (2) with q9|q9
           ·rcases splitGap53 h.q.hp (by decide) (51) with j0|j0
            ·exact False.elim (FQ.f9 _k46 1 u5 u6 u7 k8 k9 hg high.eq y0 q8 j0)
            ·exact FQ.g14 _k52 12 u8 u6 k7 k9 u3 um ay hg ie high.eq q2 y0 q8 j0
           ·rcases splitGap53 h.q.hp (by decide) (51) with j0|j0
            ·exact False.elim (FQ.f9 _k46 1 u5 u6 u7 k8 k9 hg high.eq y0 q8 j0)
            ·exact FQ.g14 _k52 13 u8 u6 k7 k9 u3 um ay hg ie high.eq y0 q8 q9 j0
          ·exact False.elim (FQ.f7 _k44 0 u6 u7 ie high.w5 q4 q6 q3 q8)
         ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
          ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
           ·exact FQ.g14 _k52 14 u8 u4 k0 k7 uv ay high.eq q1 j3 q4 q7 q3 q8 q9
           ·exact FQ.g14 _k52 15 u8 u4 k0 k7 uv ay high.eq q1 j3 q4 q7 q6 q8 q9
          ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
           ·exact FQ.g14 _k53 0 u8 u4 k0 k7 u2 uv ay high.eq q1 j3 q4 q7 q3 q9
           ·exact FQ.g14 _k53 1 u8 u4 k0 k7 u2 uv ay high.eq q1 j3 q4 q7 q6 q9
       ·rcases step53 e (0) with q6|q6
        ·rcases splitGap53 h.q.hp (by decide) (43) with q3|q3
         ·exact False.elim (FQ.f2 _k39 3 q5 q6 q3)
         ·rcases step53 k (86) with q8|q8
          ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
           ·exact FQ.g14 _k53 2 u8 u6 k7 k9 u3 um ya hg ie high.eq q2 q7 q6 q9
           ·exact False.elim (FQ.f7 _k44 1 u6 u7 ie high.w5 q4 q3 q8 q9)
          ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
           ·exact FQ.g14 _k53 3 u8 u4 k0 k7 k9 u2 uv ay high.eq q1 j3 q4 q8 q9
           ·exact FQ.g14 _k53 4 u8 u4 k7 u2 uv ay ie high.eq high.w5 q1 j3 q4 q3 q9
        ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
         ·rcases step53 k (85) with q8|q8
          ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
           ·exact FQ.g14 _k53 5 u8 u6 k7 k9 ya hg ie high.eq q1 j3 q7 q6 q3 q9
           ·exact False.elim (FQ.f7 _k44 2 u6 u7 ie high.w5 q5 q4 q8 q9)
          ·rcases step53 p (1) with q9|q9
           ·rcases step53 r (87) with j0|j0
            ·exact False.elim (FQ.f11 _k48 0 ya hg lm high.w5 q1 j3 q7 q6 q3 q8 q9 j0)
            ·rcases splitGap53 h.q.hp (by decide) (43) with j4|j4
             ·exact False.elim (FQ.f2 _k39 4 u5 j0 j4)
             ·exact False.elim (FQ.f12 _k49 0 u6 k8 k9 high.eq y2 q1 j3 q4 q6 q3 q8 q9 j4)
           ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
            ·exact FQ.g14 _k53 6 u8 k7 k9 um uv ay high.eq y2 j3 q4 q6 q3 q8 j0
            ·exact FQ.g14 _k53 7 u8 k7 uv ie high.eq high.w5 q1 j3 q5 q4 q7 q6 q3 j0
         ·rcases step53 k (85) with q8|q8
          ·rcases splitGap53 h.q.hp (by decide) (43) with q9|q9
           ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
            ·exact False.elim (FQ.f9 _k46 0 u5 u6 u7 k8 k9 hg high.eq y0 q9 j0)
            ·exact False.elim (FQ.f7 _k44 2 u6 u7 ie high.w5 q5 q4 q8 j0)
           ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
            ·exact FQ.g14 _k53 8 u8 u5 u6 k7 k9 u3 ya hg ie high.eq q1 q7 q3 j0
            ·exact False.elim (FQ.f7 _k44 3 u6 u7 ie high.w5 q4 q8 q9 j0)
          ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
           ·exact FQ.g14 _k53 9 u8 k0 k7 k9 u2 uv ay high.eq q1 j3 q4 q6 q8 q9
           ·exact FQ.g14 _k53 10 u8 u6 k7 u2 ie high.eq high.w5 q1 j3 q5 q4 q7 q6 q9
      ·exact FQ.g14 _k53 11 u6 k7 k9 u3 ay ie lm high.eq q2 q1 y0 j3 q4 y5
      ·exact FQ.g14 _k53 12 u6 k7 k9 u3 ay ie lm high.eq q2 q1 y0 j3 q4 y5
      ·exact FQ.g14 _k53 13 u6 k7 k9 u3 ay cm ie lm high.eq q2 q1 y0 j3 y5
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·rcases step53 w (154) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (50) with q5|q5
     ·exact False.elim (FQ.f5 _k42 0 u5 k2 hg high.eq q0 q5)
     ·rcases step53 k (76) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (1) with q7|q7
       ·exact FQ.g14 _k53 14 u6 u7 k9 u3 u0 ut yn cm hg ie la hw high.eq q7
       ·exact False.elim (FQ.f7 _k44 4 u6 k8 k9 ie q0 q5 q4 q7)
      ·rcases h.vCases with q7|⟨q7,y1,o8,o2,t6,w3⟩
       ·rcases step53 r (102) with q6|q6
        ·exact False.elim (FQ.f5 _k42 1 k2 hg high.eq q1 q4 q6)
        ·rcases splitGap53 h.q.hp (by decide) (51) with q3|q3
         ·exact FQ.g14 _k53 15 k0 k7 u3 u0 ut yn cm hg q0 q4 q7 q6 q3
         ·exact FQ.g14 _k54 0 u4 k0 k7 u3 u0 ut ay cm hg high.eq q0 q4 q7 q3
       ·exact FQ.g14 _k54 1 u7 k7 k9 u3 u0 yn cm hg ie high.eq q1 q7 y1 w3
    ·rcases step53 k (76) with q5|q5
     ·exact FQ.g14 _k54 2 u6 u7 k9 u3 u0 ut ay cm hg ie high.eq q1 q0 q5
     ·rcases h.vCases with q4|⟨q4,y5,o6,o1,w1,x0⟩
      ·exact FQ.g14 _k54 3 k7 k9 u3 u0 ut ay cm hg ie high.eq q1 q0 q5 q4
      ·exact FQ.g14 _k54 4 u7 k7 k9 u3 u0 yn cm ie high.eq q1 q0 q4 y5 x0
   ·rcases h.bucket hg with q0|⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3⟩
    ·rcases step53 p (373) with q5|q5
     ·exact FQ.g14 _k54 5 u8 u5 u6 u7 k7 u0 ut yn high.eq y2 t5 q1 q0 q5
     ·exact FQ.g14 _k54 6 u8 u5 u7 k2 k7 u0 ut yn high.eq high.w2 y2 q1 q0 q5
    ·exact FQ.g14 _k54 7 u7 k2 k7 u3 u0 ut yn ie la high.eq high.w2 y2 q0 j3
    ·rcases splitGap53 h.q.hp (by decide) (127) with q5|q5
     ·exact False.elim (FQ.f6 _k43 1 u5 u6 u7 k2 lm q0 q5)
     ·exact FQ.g14 _k54 8 k2 k7 k9 u3 u0 ut yn ie high.eq high.w2 y2 q0 j3 q5
    ·exact FQ.g14 _k54 9 u6 k7 u3 u0 ut yn cm ie la high.eq high.w2 y2 o3 j3
  ·rcases h.vCases with q1|⟨q1,j1,y0,y7,m0,m1⟩
   ·rcases step53 b (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (42) with q5|q5
     ·exact False.elim (FQ.f6 _k43 2 u5 k2 hg lm y2 q1 q5)
     ·rcases h.bucket hg with q4|⟨q4,y5⟩|⟨q4,y5⟩|⟨q4,y5⟩
      ·rcases step53 a (2) with q7|q7
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·exact False.elim (FQ.f8 _k45 1 k0 ay high.eq y2 o3 q1 q5 q4 q6)
        ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
         ·exact False.elim (FQ.f9 _k46 2 u5 k0 u6 k8 k9 hg high.eq o3 q7 q3)
         ·exact FQ.g14 _k54 10 u8 k0 u0 ut high.eq y2 t5 q1 q0 q5 q4 q7 q6 q3
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact FQ.g14 _k54 11 u8 u5 u6 k8 k9 u0 u2 ut ay hg high.eq y2 o3 q6
        ·rcases h.highCash64 high.toHigh53 with ⟨q3,y9⟩|q3|⟨q3,y9,w9,t8⟩|⟨q3,y9,w9,t8⟩
         ·exact False.elim (FQ.f1 _k38 1 q2 q3)
         ·exact False.elim (FQ.f1 _k38 2 q7 q3)
         ·exact FQ.g14 _k54 12 u8 k0 u0 ut ay high.eq y2 q1 q0 q4 q7 q6 w9 t8
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (17) with q8|q8
          ·rcases step53 r (104) with q9|q9
           ·rcases splitGap53 h.q.hp (by decide) (51) with j0|j0
            ·rcases step53 i (0) with j4|j4
             ·rcases step53 a (31) with j2|j2
              ·rcases step53 r (102) with j5|j5
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (14) with j6|j6
                ·rcases splitGap53 h.q.hp (by decide) (50) with j7|j7
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (13) with j9|j9
                  ·rcases step53 k (109) with y4|y4
                   ·rcases splitGap53 h.q.hp (by decide) (48) with y6|y6
                    ·rcases step53 a (20) with y8|y8
                     ·exact FQ.g14 _k54 13 u8 u0 ut ay high.eq high.w5 y2 q1 q0 q4 q6 t8 j4 y8
                     ·exact FQ.g14 _k54 14 u8 u0 ut ay high.eq high.w5 q1 q0 q4 q6 t8 j4 y6 y8
                    ·exact False.elim (FQ.f7 _k44 5 high.w5 y2 q1 q4 q6 j4 y4 y6)
                   ·exact FQ.g14 _k54 15 u8 u5 k0 u0 ut ay high.eq high.w5 q1 q0 q4 t8 j9 y4
                  ·rcases step53 k (109) with y4|y4
                   ·exact False.elim (FQ.f9 _k46 3 ya high.eq high.w5 y2 q1 q4 q6 j4 j9 y4)
                   ·rcases step53 p (196) with y6|y6
                    ·exact False.elim (FQ.f9 _k46 4 u5 high.eq high.w5 q1 q4 t8 j4 j7 y4 y6)
                    ·rcases step53 w (183) with y8|y8
                     ·exact FQ.g14 _k55 0 u8 u5 k0 u0 ut ya hg high.eq q1 q0 t8 j9 y4 y8
                     ·exact False.elim (FQ.f5 _k42 2 u5 high.w5 q4 j4 j7 y8)
                 ·exact False.elim (FQ.f4 _k41 0 k0 y2 q1 j5 j7)
                ·rcases step53 p (181) with j7|j7
                 ·rcases splitGap53 h.q.hp (by decide) (50) with j9|j9
                  ·exact False.elim (FQ.f7 _k44 6 u5 ya hg high.eq high.w5 j4 j6 j9)
                  ·exact False.elim (FQ.f4 _k41 0 k0 y2 q1 j5 j9)
                 ·rcases splitGap53 h.q.hp (by decide) (50) with j9|j9
                  ·exact False.elim (FQ.f7 _k44 6 u5 ya hg high.eq high.w5 j4 j6 j9)
                  ·exact False.elim (FQ.f4 _k41 0 k0 y2 q1 j5 j9)
               ·exact FQ.g14 _k55 1 u8 u5 k0 u0 ut ay high.eq q1 q0 q4 q6 t8 j2 j5
              ·exact False.elim (FQ.f6 _k43 3 u5 hg high.eq high.w5 j0 j4 j2)
             ·exact False.elim (FQ.f3 _k40 0 u5 y2 q1 j4)
            ·exact False.elim (FQ.f4 _k41 1 k0 y2 q1 q9 j0)
           ·exact FQ.g14 _k55 2 u8 u5 k0 u0 ut ay high.eq q1 q0 q4 q6 t8 q8 q9
          ·rcases step53 i (0) with q9|q9
           ·rcases step53 k (110) with j0|j0
            ·exact False.elim (FQ.f9 _k46 5 ya high.eq high.w5 y2 q1 q4 q6 q8 q9 j0)
            ·rcases splitGap53 h.q.hp (by decide) (52) with j4|j4
             ·exact False.elim (FQ.f7 _k44 7 u5 ya hg high.eq high.w5 q8 q9 j4)
             ·rcases step53 a (38) with j2|j2
              ·exact FQ.g14 _k55 3 u8 k0 u0 u2 ut ay high.eq y2 q1 q0 q4 q6 j4 j2
              ·rcases step53 p (141) with j5|j5
               ·rcases step53 a (39) with j6|j6
                ·exact False.elim (FQ.f9 _k46 6 u2 high.eq high.w5 y2 q1 q4 q9 j0 j5 j6)
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (19) with j7|j7
                 ·exact False.elim (FQ.f2 _k39 5 ay j6 j7)
                 ·rcases splitGap53 h.q.hp (by decide) (53) with j9|j9
                  ·exact False.elim (FQ.f6 _k43 4 u5 hg high.eq high.w5 q9 j6 j9)
                  ·exact FQ.g14 _k55 4 u8 u0 u2 ut ay high.eq high.w5 y2 q1 q0 q4 q6 q9 j9
               ·rcases step53 e (0) with j6|j6
                ·exact False.elim (FQ.f3 _k40 1 k0 y2 q1 j6)
                ·exact FQ.g14 _k55 5 u8 k0 u0 ut ay high.eq high.w5 q1 q0 q4 j0 j4 j5 j6
           ·exact False.elim (FQ.f3 _k40 0 u5 y2 q1 q9)
      ·exact FQ.g14 _k55 6 k0 k9 u3 u0 ut yn lm la high.eq y2 q1 q0 q4 y5
      ·exact FQ.g14 _k55 7 k0 k9 u3 u0 ut yn lm la high.eq y2 q1 q0 q4 y5
      ·exact FQ.g14 _k55 8 k0 k9 u3 u0 ut yn cm lm la high.eq y2 q1 q0 y5
    ·exact False.elim (FQ.f4 _k41 2 u5 k7 y2 q1 q0)
   ·exact False.elim (FQ.f6 _k43 5 u5 k0 high.w2 o3 q1 j1)
  ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
   ·exact False.elim (FQ.f7 _k44 8 u6 u7 hg ie lm high.eq y2 q1)
   ·rcases h.bucket hg with q0|⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·exact False.elim (FQ.f6 _k43 6 u4 ay high.eq y2 q1 q0 q5)
     ·rcases step53 k (85) with q4|q4
      ·rcases step53 w (172) with q7|q7
       ·exact False.elim (FQ.f9 _k46 7 u6 k8 k9 hg ie high.eq y2 q1 q4 q7)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·exact False.elim (FQ.f8 _k45 2 u6 ay ie high.eq high.w5 q1 q0 q7 q6)
        ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
         ·exact False.elim (FQ.f9 _k46 8 u6 u7 k8 k9 hg ie high.eq y2 q4 q3)
         ·exact False.elim (FQ.f7 _k44 9 u6 u7 ie high.w5 q1 q0 q4 q3)
      ·rcases h.vCases with q7|⟨q7,y1,o8,o2,t6,w3⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact FQ.g14 _k55 9 u8 u6 u7 k8 k9 u0 ut ay hg ie high.eq y2 t5 q6
        ·exact FQ.g14 _k55 10 u8 u6 u7 k7 u0 ut ay ie high.eq high.w5 t5 q1 q0 q6
       ·exact False.elim (FQ.f6 _k43 7 ie high.w2 y2 q7 y1)
    ·exact FQ.g14 _k55 11 u6 u7 k7 k9 u3 u0 ut ay ie lm high.eq y2 q0 j3
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·exact False.elim (FQ.f8 _k45 3 u6 ay ie lm high.eq y2 q5)
     ·rcases step53 k (255) with q4|q4
      ·exact False.elim (FQ.f10 _k47 0 u6 u7 k8 k9 ya ie high.eq y2 q0 q5 q4)
      ·exact FQ.g14 _k55 12 k7 k9 u3 u0 ut ie lm high.eq y2 o3 q0 j3 q5 q4
    ·exact FQ.g14 _k55 13 u6 u7 k7 k9 u3 u0 ut ay cm ie lm high.eq y2 j3
  ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
   ·exact False.elim (FQ.f7 _k44 8 u6 u7 hg ie lm high.eq y2 q1)
   ·rcases h.bucket hg with q0|⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·exact False.elim (FQ.f6 _k43 6 u4 ay high.eq y2 q1 q0 q5)
     ·rcases step53 k (85) with q4|q4
      ·rcases step53 w (172) with q7|q7
       ·exact False.elim (FQ.f9 _k46 7 u6 k8 k9 hg ie high.eq y2 q1 q4 q7)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·exact False.elim (FQ.f8 _k45 2 u6 ay ie high.eq high.w5 q1 q0 q7 q6)
        ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
         ·exact False.elim (FQ.f9 _k46 8 u6 u7 k8 k9 hg ie high.eq y2 q4 q3)
         ·exact False.elim (FQ.f7 _k44 9 u6 u7 ie high.w5 q1 q0 q4 q3)
      ·rcases h.vCases with q7|⟨q7,y1,o8,o2,t6,w3⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact FQ.g14 _k55 9 u8 u6 u7 k8 k9 u0 ut ay hg ie high.eq y2 t5 q6
        ·exact FQ.g14 _k55 10 u8 u6 u7 k7 u0 ut ay ie high.eq high.w5 t5 q1 q0 q6
       ·exact False.elim (FQ.f6 _k43 7 ie high.w2 y2 q7 y1)
    ·exact FQ.g14 _k55 14 u5 u6 k7 k9 u3 u0 ut ay ie lm high.eq y2 q0 j3
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·exact False.elim (FQ.f8 _k45 3 u6 ay ie lm high.eq y2 q5)
     ·rcases step53 k (255) with q4|q4
      ·exact False.elim (FQ.f10 _k47 0 u6 u7 k8 k9 ya ie high.eq y2 q0 q5 q4)
      ·exact FQ.g14 _k55 12 k7 k9 u3 u0 ut ie lm high.eq y2 o3 q0 j3 q5 q4
    ·exact FQ.g14 _k55 13 u6 u7 k7 k9 u3 u0 ut ay cm ie lm high.eq y2 j3
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x328p0r1
section ProofsLocalPay72PriceProofE6463x503tr2
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F652_3
open ProximityPrize.SubmissionBinaryLower.FQ.S
def gE:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)
def gF:=a (a (a (a (a (a (a (a (m 40000003000 (s v0 v1)) (m 40000003000 v1)) (m (-39999997000) v2)) (m 14665598443 v3)) (m 18249581226 (s v4 v5))) (m (-32915179269) v6)) (m (-19454822929) (s v7 v5))) (m 602620952 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 5960015932 v11)
def gG:=m 2 (a (s v3 v4) v7)
def gH:=s v4 v6
def gI:=s (a (m 3 v6) v2) (m 2 v0)
def gJ:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def gK:=s (a gE (m 15 v6)) (m 42 v0)
def gL:=m 3 (k 256)
def gM:=s v8 v9
def gN:=a z0 z1
def gO:=m 2 (k 256)
def gP:=s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)
def gQ:=a (k 2) z1
def gR:=s (s (s gE (m 42 v0)) (k 16)) (m 15 v8)
def gS:=m 2 (a (k 255) z1)
def gT:=s v4 v0
def gU:=m 2 v12
def gV:=s (a (a (s (m 2 v8) v5) z1) v0) v7
def cr:=L (k 2) v0
def bf:=L v0 z0
def M:=L v0 z1
def fL:=L (k 3) v0
def e3:=L v1 z0
def fZ:=L (s v0 (m 2 v1)) (m 4 z0)
def g8:=L v0 (a z1 (s v0 v1))
def gg:=L (s v0 v1) (m 2 z0)
def gn:=L (a (k 513) z1) v1
def ea:=L (s v1 v0) gO
def ee:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def en:=L gN v2
def ew:=L (k 4) (s (m 2 v1) v2)
def eC:=L (m 2 (a (s v1 v3) v2)) (m 256 z0)
def eK:=L (a (n z1) z1) v2
def eO:=L (s v3 v0) (m 2 z0)
def eQ:=E (a (s v1 v2) v3) z0
def eT:=L (a (s v4 (m 2 v3)) z1) v1
def eY:=L (a v2 (m 2 v3)) (m 2 v4)
def f3:=L (s v2 v0) (m 2 z0)
def h:=L z0 v0
def bm:=L (a v1 v0) z1
def dQ:=L v2 (a v3 v1)
def dT:=L v4 z0
def cv:=L (m 256 gN) (m 2 (a (s v4 v3) v2))
def dV:=L v4 (k 2)
def dW:=L (a v0 v1) z1
def dX:=L v2 (a v3 v0)
def dh:=E v1 z1
def e2:=L v4 (k 3)
def r:=L z0 v2
def cy:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def fM:=L (a (k 307) z1) v4
def fN:=L v3 (k 152)
def fO:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def fP:=E v2 gL
def fQ:=L (k 2) v3
def fR:=L (k 256) v1
def fS:=E v2 (s (a (m 2 v1) v3) v4)
def fT:=L (m 5 v2) (a (a (s (a (m 4 v1) (m 4 v4)) (m 2 v0)) (m 5 v5)) (k 2))
def b3:=L v5 z0
def e4:=L gT (m 2 (k 100))
def fU:=L (a (k 54) z1) v3
def i:=L z0 v1
def cz:=L (a v2 v1) z1
def ci:=L z0 v3
def fV:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def fW:=E v5 gL
def fX:=L gT (m 2 (k 255))
def fY:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v2)) v0)
def di:=E v4 gL
def g0:=L (k 3) v5
def g1:=L (s v3 v0) gO
def g2:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def g3:=E v4 z1
def dj:=E v5 z1
def g4:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def g5:=L (a v0 v1) v2
def g6:=L v3 (s (a (m 2 v4) v0) (m 4 v1))
def g7:=L (s (a (a (s (m 2 v4) v3) z1) v2) v5) z0
def g9:=L v5 v6
def e5:=L (a v1 v0) v5
def ga:=L v3 (n z1)
def gb:=L (m 256 (a (n z1) z1)) (m 2 (a (s v3 v6) v4))
def e6:=L (a (s (m 4 v1) (m 3 v3)) v2) (s (m 2 v4) v5)
def dk:=L (m 2 (a gH v5)) (m 256 (k 2))
def gc:=L (a (k 307) z1) v5
def cA:=L v3 z0
def gd:=L (s v6 v0) (m 2 (k 102))
def gf:=L gS (s v6 v5)
def gh:=L v3 (k 511)
def gi:=L (m 256 (a (k 7) z1)) (m 2 (a (s v3 v6) v4))
def e7:=L (a v1 v0) v2
def e8:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def e9:=E v6 (s (a (m 2 v4) v5) v3)
def gj:=L v3 (k 513)
def gk:=L (a (k 1025) z1) v6
def gl:=E v0 (s (a (m 2 v1) v2) v3)
def gm:=L (m 5 v0) (a (a (s (a (m 4 v1) (m 4 v3)) (m 2 v4)) (m 5 v5)) (k 2))
def br:=L v6 z0
def go:=E v1 gL
def gp:=L gS (s v3 v4)
def gq:=L v2 z1
def gr:=L (k 2) (s (a (m 3 v4) v6) (m 2 v5))
def gs:=L (a (k 1024) z1) v0
def dl:=L v5 z1
def gu:=L (s (a (a (s (m 2 v3) v6) z1) v2) v5) z0
def gv:=L (a v1 v2) z1
def gw:=E v3 (s (a (m 2 v4) v5) v6)
def gx:=L v3 (s (a (m 2 v6) v1) (m 4 v2))
def bh:=E v2 z1
def gy:=L (s v6 v0) gO
def eb:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def ec:=L (a v6 z1) v5
def ed:=E v5 (s (a (m 2 v7) v2) v6)
def gz:=E v7 gL
def gA:=L (m 4 (k 256)) v7
def gB:=L (k 256) v5
def gC:=E v4 (s (a (m 2 v5) v6) v7)
def gD:=L (m 2 (a (s v3 v7) v4)) (m 256 (k 2))
def ef:=L (k 2) v6
def eg:=L v7 (k 205)
def eh:=L z0 v4
def ei:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def ej:=L (k 256) v7
def ek:=E v6 (s (a (m 2 v7) v3) v8)
def el:=L (m 2 (a (s v5 v8) v6)) (m 256 (k 2))
def em:=L (s v8 v0) (m 2 (k 101))
def bX:=E v1 (s (a (m 2 v2) v3) v4)
def bY:=L (m 5 v1) (a (a (s (a (m 4 v2) (m 4 v4)) (m 2 v0)) (m 5 v5)) (k 2))
def bZ:=L (m 256 gQ) (m 2 (a (s v7 v4) v1))
def ca:=E v2 (k 256)
def cb:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v1)) v3) v0)) (m 15 v0)) (m 42 v5)) (k 21)) (m 15 v3)) (m 20 (s (a (m 3 v0) v6) (m 2 v5)))) (m 2 v8)
def eo:=L gT (m 2 (k 101))
def ep:=L v8 (k 402)
def er:=L v8 (k 428)
def es:=L gT (m 2 (k 99))
def et:=L v8 (k 454)
def eu:=L gT (m 2 (k 98))
def ev:=L v8 (k 480)
def ey:=L gT (m 2 (k 96))
def ez:=L v8 (k 532)
def cT:=L v1 (a z1 (s v1 v2))
def cU:=E v3 (s (a (m 2 v4) v1) v5)
def cV:=L (m 256 gQ) (m 2 (a (s v7 v5) v3))
def cW:=E v4 (k 256)
def cX:=L (k 2) (s (a (m 3 v8) v6) (m 2 v0))
def cY:=L v7 (k 220)
def eA:=L (s v1 v2) (m 2 (k 24))
def eB:=L (m 2 (a (k 98) z1)) (s v5 v8)
def eD:=L (s v1 v2) (m 2 (k 26))
def eE:=L (m 2 (a (k 99) z1)) (s v5 v8)
def eF:=L (s v1 v2) (m 2 (k 28))
def eG:=L (m 2 (a (k 100) z1)) (s v5 v8)
def dx:=E v5 (s (a (m 2 v6) v7) v8)
def dy:=E v6 gL
def eH:=L (k 2) v7
def eI:=L gV (s (a (m 3 v0) v1) (m 2 v3))
def cs:=L v4 (k 512)
def eJ:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def eL:=L gV (s (a (m 3 v0) v1) (m 2 v2))
def eM:=L v4 (k 511)
def eN:=L (m 2 (a (s v4 v8) v5)) (m 256 (k 7))
def bc:=T (a (a gF (m 516898034 v12)) (m 200 v10)) z0
def g:=L z0 v11
def o:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def d:=L z0 v12
def l:=L z0 gM
def t:=L v8 (a z1 gM)
def dz:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bu:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cc:=L (s (m 2 v7) (m 2 v0)) v8
def bv:=E (a (s v3 v4) v7) z0
def dA:=L (k 2) v10
def e:=L z0 v10
def z:=L z0 v5
def eP:=L v7 z0
def f:=L (m 2 v5) v10
def cZ:=L (a (a v6 v0) v2) z1
def dB:=L (m 2 v2) (a v3 v0)
def dC:=L v3 (s v8 (m 2 v7))
def eR:=L gN v7
def cd:=L gH (m 2 z0)
def bw:=L (m 2 gN) gH
def d0:=L gM (m 2 z1)
def c:=L v6 z1
def dD:=L (m 2 (a z1 z1)) gM
def ct:=L gM v8
def d1:=L (a (s v8 (m 2 v7)) z1) v3
def eS:=L (s gR (m 10 (a (s (s (m 7 v8) (m 12 v7)) (m 4 v4)) (k 3)))) gU
def eU:=L (s gR (m 20 (a (s (s (m 3 v8) (m 5 v7)) (m 2 v4)) z1))) gU
def eV:=L z0 v6
def b1:=L (a v0 v2) z1
def bF:=L (a (a gP v8) v6) v12
def eW:=L (k 256) gG
def d2:=L v5 (a v3 v0)
def eX:=L gG (n (k 256))
def b:=T (a (a (a (a gF (m 120 v6)) (m 516898034 v12)) (m 200 v10)) (m 22967305 v13)) z0
def dE:=L (n v0) v3
def x:=L (k 256) v13
def q:=L v2 z0
def dF:=L gG (m 256 (n z1))
def eZ:=L (a v6 v5) (a v4 v0)
def f0:=L (m 256 (a (n z1) z1)) gG
def bk:=L gN v0
def f1:=L (a (n z1) z1) v3
def bQ:=L gG (m 256 z0)
def d3:=L gN v3
def d4:=L v3 z1
def f2:=L v7 (k 3)
def bl:=L v7 (a v4 v0)
def f4:=L (a (k 3) z1) v7
def f5:=L (a (k 3) z1) v4
def dG:=L (a z1 z1) v3
def d5:=L gH (m 2 z1)
def dH:=L v3 (k 2)
def dI:=L (m 2 (a z1 z1)) gH
def dJ:=L z1 v4
def d6:=L (k 4) (s (m 2 v3) v7)
def f6:=L v7 (n z1)
def dK:=L (a v2 v5) z1
def d7:=L gQ v3
def ce:=L (a v2 (m 3 v5)) v8
def dL:=L (s (m 5 gP) (m 40 v4)) (m 3 (a (a v12 (m 8 v10)) (m 4 v5)))
def cf:=L (a v0 v2) v6
def dM:=L (m 256 gN) gG
def dN:=L (a (k 3) z1) v3
def f7:=L v3 (k 4)
def f8:=L (a (k 4) z1) v3
def f9:=L gH (m 2 (k 2))
def fa:=L (m 2 gQ) gH
def dO:=L z0 v8
def bn:=L (s v13 (k 256)) v11
def cg:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def j:=E v7 (s (a (m 2 v13) v8) v4)
def bx:=L gG (m 256 (k 2))
def fb:=L v7 (k 307)
def fc:=L (m 2 (a (k 102) z1)) gH
def bg:=L (m 4 gN) (s v10 (m 2 v5))
def dP:=L (a (k 152) z1) v3
def fd:=L (k 3) v8
def dR:=L (m 2 (a (k 101) z1)) gH
def cu:=L v8 z1
def U:=E v13 (k 256)
def d8:=E v13 gO
def d9:=E v11 v13
def bo:=L (m 2 gN) gM
def fe:=L (a (k 205) z1) v4
def dS:=L gJ gI
def bG:=G (m 2 (s (m 3 v4) (m 2 v13))) (a (m 3 (s v8 v0)) v6)
def b0:=L (m 5 v7) (a (a (s (a (m 4 v13) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def b8:=L (m 256 gQ) gG
def da:=L (s (a (a (s gE (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v12
def bp:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ff:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def db:=L gI gJ
def dU:=L (s (s (s gK (k 31)) (m 15 v8)) (m 20 gJ)) gU
def dc:=L (k 2) gI
def fg:=L (s (s (s gK (k 31)) (m 15 v8)) (m 20 gI)) gU
def dd:=L (k 2) v8
def fh:=L (s (s (s gK (k 21)) (m 15 v8)) (m 20 gJ)) gU
def bq:=L (s (s (s gK (k 21)) (m 15 v8)) (m 20 gI)) gU
def fi:=L (a (k 532) z1) v12
def fj:=L v3 (k 218)
def fk:=L (m 2 (a (k 96) z1)) gH
def fl:=L gH (m 2 (k 98))
def fm:=L (a (k 218) z1) v3
def fo:=L v8 (k 50)
def fp:=L (m 2 (a (k 24) z1)) gM
def fq:=L (a (k 454) z1) v12
def fr:=L (a (k 50) z1) v8
def fs:=L v8 (k 54)
def ft:=L (m 2 (a (k 26) z1)) gM
def fu:=L (a (k 402) z1) v12
def fv:=L (m 2 (a (k 28) z1)) gM
def fw:=L v3 (k 220)
def fx:=L gH (m 2 (k 104))
def de:=L (a (k 220) z1) v3
def fy:=L v12 (k 324)
def fz:=L v8 (k 68)
def fA:=L (a (k 324) z1) v12
def fB:=L (a (k 68) z1) v8
def fC:=L (m 2 (a (k 104) z1)) gH
def fD:=L (s (s (a gE (m 35 v6)) (k 25)) (m 21 v0)) v12
def A:=E v13 gL
def B:=L (m 2 v13) (m 3 v11)
def cw:=L gG (m 256 (k 7))
def bR:=L gS gH
def bz:=L (m 256 (a (k 7) z1)) gG
def fE:=L gM (m 2 z0)
def df:=L (a (k 512) z1) v4
def dg:=L v3 (k 512)
def dY:=L (a (k 511) z1) v3
def dZ:=L v7 (k 1025)
def bH:=L (m 2 (a (k 256) z1)) gH
def cx:=L (a (k 512) z1) v3
def e0:=L gH gO
def fF:=L z1 v5
def fG:=L v10 (k 3)
def fH:=L (a (k 3) z1) v10
def fI:=L v7 (k 1024)
def fJ:=L v7 (k 1026)
def fK:=L (a (k 1026) z1) v7
def e1:=L (m 4 (k 256)) v11
def ch:=E v8 z1
def w:Int:=11920031864
def y:Int:=3615725712
def D:Int:=3101388204
def I:Int:=7231452021
def J:Int:=1205241904
def N:Int:=603
def V:Int:=1033796068
def W:Int:=5960015932
def b2:Int:=19454822929
def b4:Int:=1205242104
def b5:Int:=2410484007
def b6:Int:=43996795329
def b7:Int:=516898034
def b9:Int:=602620952
def ba:Int:=35760095592
def bb:Int:=45934610
def bd:Int:=22967305
def be:Int:=59600159320
def bi:Int:=197491074894
def bj:Int:=2410483406
def bs:Int:=1550694102
def bt:Int:=204722528232
def bA:Int:=1205241703
def bB:Int:=18078628560
def bC:Int:=2410484208
def bD:Int:=68240842744
def bE:Int:=7231452624
def bI:Int:=134071202082
def bJ:Int:=14665598443
def bK:Int:=15506941020
def bL:Int:=18249581226
def bM:Int:=239999982000
def bN:Int:=24244047415
def bO:Int:=40000003000
def bP:Int:=402213606246
def bS:Int:=14665597923
def bT:Int:=182229629601
def bU:Int:=32915179149
def bV:Int:=39999997000
def bW:Int:=68240841704
def cj:Int:=14462904042
def ck:Int:=18364465787
def cl:Int:=20545180071
def cm:Int:=240000018000
def cn:Int:=35277489768
def co:Int:=5168980340
def cp:Int:=6026209520
def cq:Int:=60743209867
def cB:=-183028177578
def cC:=-23977867558
def cD:=-485945692946
def cE:=-61009392526
def cF:Int:=10847177136
def cG:Int:=11988932378
def cH:Int:=12052420035
def cI:Int:=183028177578
def cJ:Int:=21694356063
def cK:Int:=219983976645
def cL:Int:=24510230074
def cM:Int:=36157263120
def cN:Int:=4820968014
def cO:Int:=65830358298
def cP:Int:=732485542
def cQ:Int:=79999994000
def cR:Int:=80000006000
def cS:Int:=9124790613
def dm:Int:=107280286776
def dn:Int:=112003168870
def dp:Int:=113113211862
def dq:Int:=185761005482
def dr:Int:=223868533910
def ds:Int:=271013864040
def dt:Int:=329151791490
def du:Int:=385467188906
def dv:Int:=409445053344
def dw:Int:=578890130928
@[reducible] def c0:List FQ.C:=[p [cr,bf] [1,1],p [bf,cr] [1,1],p [M,fL] [1,1]]
@[reducible] def c1:List FQ.C:=[p [cr,e3,fZ] [1,2,1],p [g8,cr,gg] [1,1,1],p [M,gn,ea] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [M,e3,ee,en] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [M,ew,eC,eK,eO] [2,1,1,3,2]]
@[reducible] def c4:List FQ.C:=[p [M,eQ,eT,eY,f3] [1,2,2,1,1],p [h,bm,dQ,dT,cv] [2,2,2,2,1],p [h,bm,dQ,dV,cv] [2,2,2,2,1],p [dW,dX,dV,dh,cv] [2,2,2,-2,1],p [dW,dX,e2,dh,cv] [2,2,2,-2,1],p [h,bm,r,cy,fM,fN] [7,3,1,1,1,2],p [M,fO,fP,fQ,ea,dT] [5,1,-4,3,6,3]]
@[reducible] def c5:List FQ.C:=[p [M,fR,fS,fT,b3,e4,fU] [7,6,-5,1,5,9,5],p [M,i,cz,ci,fV,fW,fX] [5,3,3,3,1,-4,6],p [M,i,cz,fY,di,g0,g1] [5,3,3,1,-4,3,6],p [M,i,g2,g3,dj,g4] [2,1,1,-3,1,1],p [g5,g6,dh,dj,g7] [1,1,-5,1,1]]
@[reducible] def c6:List FQ.C:=[p [h,bm,r,cy,g9,e5,ga,gb] [14,4,2,2,2,2,6,1],p [M,i,r,e6,dk,gc,cA,gd] [2,4,1,1,1,3,3,2],p [h,bm,r,cy,e5,gf,gh,gi] [14,4,2,2,2,2,6,1],p [h,bm,e7,e8,e9,di,gj,gk] [3,2,1,1,3,2,3,3],p [gl,gm,br,go,gp,gq,gr,gs] [19,2,5,46,11,19,5,29],p [h,e7,e8,e9,dl,gu] [3,3,1,2,1,2],p [M,gv,gw,gx,bh,dj,di,gy] [3,1,-1,1,-5,-1,-2,3]]
@[reducible] def c7:List FQ.C:=[p [h,bm,r,ci,eb,ec,ed,dk,gz] [14,6,1,2,2,5,-1,2,-2],p [h,bm,r,ci,eb,ec,ed,dk,gA] [14,6,1,2,2,5,-1,2,2],p [h,bm,r,cy,gB,gC,gD,ef,eg] [7,3,1,1,6,-3,1,3,5]]
@[reducible] def c8:List FQ.C:=[p [M,i,cz,ci,eh,ei,ej,ek,el,em] [5,7,3,3,1,1,6,-3,1,5],p [M,bX,bY,br,bZ,ca,cb,b3,eo,ep] [38,-10,14,20,20,36,1,72,26,2],p [M,bX,bY,br,bZ,ca,cb,b3,e4,er] [38,-10,14,20,20,36,1,72,26,2],p [M,bX,bY,br,bZ,ca,cb,b3,es,et] [38,-10,14,20,20,36,1,72,26,2],p [M,bX,bY,br,bZ,ca,cb,b3,eu,ev] [38,-10,14,20,20,36,1,72,26,2],p [M,bX,bY,br,bZ,ca,cb,b3,ey,ez] [38,-10,14,20,20,36,1,72,26,2],p [h,cT,cU,br,cV,cW,cX,cY,eA,eB] [8,6,6,4,3,12,4,6,6,12],p [h,cT,cU,br,cV,cW,cX,cY,eD,eE] [8,6,6,4,3,12,4,6,6,12],p [h,cT,cU,br,cV,cW,cX,cY,eF,eG] [8,6,6,4,3,12,4,6,6,12],p [M,i,r,e6,dx,dy,eH,eI,cs,cA] [2,11,3,3,-2,-4,1,1,6,7],p [M,i,cz,ci,eJ,dx,dy,eL,eM,eN] [4,8,2,2,2,-2,-4,2,2,1]]
@[reducible] def c9:List FQ.C:=[p [bc,g,h,r,i,o,d,l,t,dz,bu,cc,bv,dA] [4,23840063728,23518326512,103321449352,800,800,2067592136,601,2410483207,402,131660716674,2410483207,-58662392172,4820968416],p [bc,g,h,r,i,o,d,e,z,l,dz,bv,eP] [1,W,40000002400,25830362338,200,200,b7,b4,65830358337,b9,32915179269,-14665598043,34120420772],p [bc,g,r,d,e,f,t,cZ,bu,dB,dC,eR,cd] [2,w,167993606258,V,b5,201,J,29331196086,78794763296,30536438790,J,42295601246,42295600844],p [bc,g,h,r,i,o,d,e,f,t,bu,bv,dC,bw] [2,w,12964405160,52865964976,602621352,602621352,V,b5,201,J,65227736784,-29331196086,J,602621754],p [bc,g,h,i,o,d,e,f,t,cZ,cc,bv,bw,d0] [6,ba,115277482168,39999997400,39999997400,D,I,N,42361268016,79999992400,42361268016,-7993595858,117491083214,38745542304],p [bc,g,c,h,r,i,o,d,e,f,bv,bw,dD] [6,ba,136481683088,cn,32963388976,bD,bD,D,I,N,48488094830,61009392526,y],p [bc,g,h,i,o,d,e,f,t,bu,cc,bv,bw,d0] [2,w,11759163256,400,400,V,b5,201,14120422672,39999996200,14120422672,-29331196086,25830362338,12915180768],p [bc,g,c,h,r,i,o,d,e,f,ct,bu,d1,dD] [10,be,146655980430,34285586206,209283163232,61072877178,61072877178,co,cH,1005,cL,182495812260,cL,30536439594],p [bc,g,r,d,e,f,t,bu,cc,bv,d1,eS,d0] [134,798642134888,3343676821532,45746011644,161502428469,13467,198342818661,4351838209766,257138684541,-1436027827242,999528862360,11759162456,117591611093],p [bc,g,r,i,o,d,e,f,t,cZ,bu,bv,d1,eU] [94,560241497608,3013862628212,235183214146,235183214146,25070091892,113292748329,9447,56646369488,237332596424,2797898446602,-612071345278,766494946152,11759161652],p [bc,g,eV,r,b1,i,o,e,bF,f,t,bu,cc,eW] [2,w,5168981944,100895529432,32694067668,2067591734,2067591734,b5,V,201,J,69965544414,2239037972,16733190981],p [bc,g,c,h,r,i,o,d,e,d2,l,dB,eX] [1,W,32915179269,5879581628,25830361936,bA,bA,b7,b4,201,b9,30504696062,cS]]
@[reducible] def c10:List FQ.C:=[p [b,g,c,h,dE,i,o,d,e,d2,l,x,q,dF] [1,W,bU,5879581628,30504696062,bA,bA,b7,b4,201,b9,bd,35179030188,cS],p [b,g,r,i,o,d,e,z,eZ,l,x,cA,bf,f0] [2,w,192963372816,bW,bW,V,bC,65830357896,cO,J,bb,136481682368,190552877410,bS],p [b,g,c,dE,i,o,d,e,d2,l,x,q,bk,dF] [1,W,bU,30504696062,bA,bA,b7,b4,201,b9,bd,35179030188,5879581628,cS],p [b,g,c,d,z,f,l,x,q,bk,f1,cd,bQ] [2,w,bW,V,cN,bC,J,bb,cQ,cR,bD,bj,b2],p [b,g,c,r,b1,i,o,d,z,f,l,x,cA,bw] [1,W,bS,56183760503,ck,b2,b2,b7,b5,b4,b9,bd,bN,bL],p [b,g,c,h,d,z,f,l,x,q,d3,cd,bQ] [2,w,bW,cR,V,cN,bC,J,bb,cQ,bD,bj,b2],p [b,g,c,r,i,o,d,z,f,l,x,bw,d4,bf] [1,W,bS,37819294716,b2,b2,b7,b5,b4,b9,bd,bL,bN,ck],p [b,g,c,d,z,f,l,x,q,d3,bw,f2,bk] [1,W,bS,b7,b5,b4,b9,bd,bV,bJ,bL,b2,bO],p [b,g,c,d,z,f,l,x,bl,q,d3,f4,e2] [1,W,bU,b7,b5,b4,b9,bd,bO,bV,bJ,cl,21750421774],p [b,g,c,r,i,o,d,z,f,l,x,bl,d4,f5] [2,w,cO,2180726284,cl,cl,V,cN,bC,J,bb,ck,11759163256,18134696665],p [b,g,c,h,d,z,f,l,x,q,dG,d5,bQ] [2,w,bW,cR,V,cN,bC,J,bb,cQ,bD,bj,b2],p [b,g,c,r,i,o,d,e,f,l,x,bl,dH,dI] [2,w,47695661633,2180726284,cl,cl,V,b5,201,J,bb,ck,11759163256,18134696665],p [b,g,c,h,d,e,l,x,bh,dJ,d6,b3,d4] [1,W,bU,bO,b7,b4,b9,bd,bV,bL,b2,201,bN],p [b,g,c,h,d,e,l,x,bh,dJ,b3,f6,dG] [1,W,bU,bO,b7,b4,b9,bd,bV,bL,201,b2,bJ],p [b,g,c,b1,i,o,d,e,l,x,dH,bh,b3,bw] [1,W,bS,ck,b2,b2,b7,b4,b9,bd,bN,-56183760503,201,bL],p [b,g,c,h,d,z,f,dK,l,x,d7,cd,bQ] [2,w,bW,cR,V,84820962014,bC,cQ,J,bb,bD,bj,b2]]
@[reducible] def c11:List FQ.C:=[p [b,g,c,h,bF,z,ce,l,dL,x,cf,bl,cd,dM] [2,w,155732017308,37935872378,cP,992214120,cP,J,100436842,bb,79267508458,83056879768,11366636094,19604277451],p [b,g,c,h,i,o,d,e,f,l,x,bl,d7,q] [2,w,cO,36269393330,bj,bj,V,b5,201,J,bb,36499162452,cL,70358060376],p [b,g,c,h,d,e,l,x,d7,bh,d6,b3,bQ] [1,W,bU,bO,b7,b4,b9,bd,30504696263,bV,bA,201,cS],p [b,g,c,h,bF,z,f,dK,ce,l,x,dN,d5,bQ] [2,w,71342229908,47952327892,V,86888554150,bC,78966197932,V,J,bb,80646395560,6545667678,21522415065],p [b,g,c,h,bF,z,ce,l,dL,x,cf,bl,d5,dM] [2,w,155732017308,37935872378,cP,992214120,cP,J,100436842,bb,79267508458,83056879768,11366636094,19604277451],p [b,g,c,h,i,o,d,e,f,l,x,bl,dN,q] [2,w,cO,36269393330,bj,bj,V,b5,201,J,bb,36499162452,cL,70358060376],p [b,g,c,h,d,e,l,x,dI,f7,bh,d6,b3] [1,W,bS,bO,b7,b4,b9,bd,bL,bN,bV,b2,201],p [b,g,c,h,b1,d,e,ce,l,t,x,bl,f8,f9] [1,W,34120420852,60545177004,39999996933,b7,b4,67,602620885,67,bd,b2,bJ,bA],p [b,g,c,h,b1,i,o,d,e,ce,l,t,x,bl,fa] [2,w,53575243261,33096763350,21337600094,bJ,bJ,V,bC,134,1205241770,134,bb,bN,12255115037],p [b,c,r,dO,i,d,e,f,l,bn,x,cg,j,bx,fb] [2,45830356798,12000,5830354838,bO,V,b5,201,J,w,63626679150,20000001500,-25830356338,5334403057,34071194582],p [b,c,h,r,i,o,d,e,f,t,bn,x,j,bx,fc] [2,43485157616,12964405160,9380807120,22345200280,22345200280,V,b5,201,J,w,9555482666,J,7679601837,22345200682],p [b,c,d,z,l,t,bn,x,j,q,bx,bk,bg,dP] [4,131660716596,2067592136,9641936028,402,bj,23840063728,19110966136,bj,159999988000,37704404155,160000012000,4820968416,bI],p [b,c,r,b1,i,o,d,dl,t,bn,x,j,bx,dA,fd] [10,dt,138498414574,2213576246,bI,bI,co,2010,cp,be,181848617422,cE,cq,12052421040,67035602046],p [b,g,d,z,f,l,cf,j,q,dR,bk,cu,U,dP] [1,W,b7,b5,b4,b9,4789225006,b2,35210771994,37704404155,44789228006,b2,38886678553,bJ],p [b,c,r,b1,dO,i,o,d,e,f,l,j,bx,d8,d9] [10,dt,138498414574,2213576246,61009392526,bI,bI,co,cH,1005,cp,cE,cq,-181848617422,-59600159320],p [b,c,r,i,o,d,e,f,bn,x,bx,bk,bo,fe] [6,bi,32963388976,bD,bD,D,I,N,ba,35897899422,bN,cn,y,61009392526]]
@[reducible] def c12:List FQ.C:=[p [b,c,r,b1,i,o,e,bF,f,t,bn,x,j,bx,dS] [2,209205727002,175339149790,30455029696,74272174120,74272174120,b5,V,201,J,w,151897055302,-69965544414,55471391405,72204582386],p [b,g,c,b1,bF,z,t,bG,j,b0,q,b8,U,da] [6,ba,75346990040,28089878628,1293525048,18078630354,y,70479883126,225388215918,20665680450,211910103372,85328158641,251381817302,1807863156],p [b,g,c,r,e,f,l,j,bp,b8,U,ff,db,dU] [6,ba,119057347558,51313585430,I,N,y,dn,58250895592,75010677369,dr,38186242788,58309985062,bs],p [b,g,c,e,f,l,bG,j,q,b8,U,dc,fg,cu] [12,71520191184,458505307747,cj,1206,7231451424,dq,595528348704,583770606507,150021354738,447737067820,41742878427,D,69259214298],p [b,g,c,e,f,t,j,q,b8,U,dc,dd,db,fh] [6,ba,89931899762,I,N,y,dn,152564549142,75010677369,dr,67311690584,61866621304,154747123442,bs],p [b,g,c,e,f,t,j,b0,q,b8,U,bq,bf,fi] [26,154960414232,587652256926,31336292091,2613,15668144752,-51367458098,268142406174,1174071127700,324723985459,969237558570,6703560285,314119073440,32228314],p [b,g,e,f,t,j,b0,q,b8,U,bq,bf,fj,fk] [6,ba,I,N,y,-11891215308,107182200616,ds,188138484079,404808568018,bs,299012373284,226255613420,45154437742],p [b,g,c,h,e,f,t,j,b0,q,U,bq,fl,fm] [10,be,376276968158,128774324790,cH,1005,cp,-19818692180,53211344974,451689773400,172978322486,2584490170,50168259816,250035591230],p [b,g,c,e,f,j,b0,q,b8,U,bq,bf,fo,fp] [18,dm,407034505958,cJ,1809,-35512504354,dq,813041592120,225032032107,671605601730,4652082306,218109138022,11008318706,cF],p [b,g,c,h,e,f,t,j,b0,q,b8,U,fq,fr] [6,ba,108110273506,16548014530,I,N,y,-18729475238,44690400694,bM,b6,141164848470,D,22345200950],p [b,g,c,e,f,j,b0,q,b8,U,bq,bf,fs,ft] [18,dm,407034505958,cJ,1809,-35512504354,dq,813041592120,225032032107,671605601730,4652082306,218109138022,11008318706,cF],p [b,g,c,e,f,j,b0,q,b8,U,bq,bf,fu,fv] [130,774802071160,2841841932310,156681460455,13065,-280942128570,1280449935670,5761883867140,1515148155935,4556929735890,28094212857,1258437714064,11008318706,78340723760],p [b,g,e,f,t,j,b0,q,b8,U,bq,fw,bf,dR] [6,ba,I,N,y,-11891215308,107182200616,ds,188138484079,404808568018,bs,226255613420,299012373284,45154437742],p [b,g,c,e,f,t,j,b0,q,U,bq,fx,de,fy] [160,953602549120,0x91b33aa326a,192838720560,16080,96419352320,-960970698830,1237704493954,8514779622300,3025201809356,105739005115,2991855678486,6576055955480,128774324790],p [b,g,c,h,e,f,t,j,b0,q,U,bq,de,fz] [6,ba,202354326314,93987348146,I,N,y,4831537964,28582256330,ds,123854297418,bs,150021354738,16722753272],p [b,g,c,h,e,f,t,j,b0,q,U,de,fA,fB] [18,dm,441655608062,342956012450,cJ,1809,cF,-26857228828,75408808310,719999946000,247507364094,263980771974,9304164612,37704405964]]
@[reducible] def c13:List FQ.C:=[p [b,g,c,e,bF,f,t,j,b0,q,b8,U,dc,fC] [10,be,327511419776,cH,co,1005,cp,11195189860,78407357588,476137544240,94003913575,335790137022,76137574240,68069398918],p [b,g,b1,e,f,t,cf,bG,j,b0,q,b8,U,fD] [6,ba,136015489900,I,N,y,60796798124,72204583190,235736416302,31013880834,43187693976,106024559409,306572219350,D],p [b,c,i,o,d,e,f,l,bG,cg,j,bp,q,d8,d9] [6,150224652748,61635540213,26358050445,D,I,N,y,29627677262,17638744884,71244286902,1487855343,58061379312,-11920034666,-35760095592],p [b,c,r,b1,i,o,d,z,l,cg,j,A,B,bg,cw] [30,804427196892,598523421300,189668906316,585241783824,219185428668,bK,72314520210,bB,cI,cB,cD,be,cM,bT],p [b,h,r,d,z,l,bp,A,B,bR,bg,bz,cs] [6,cn,dw,D,cj,y,bt,cC,w,bi,bE,b6,dv],p [b,c,h,d,z,t,j,q,A,B,bg,fE,bz,df] [6,bi,cm,D,cj,bt,bt,bM,du,w,bE,201106802520,b6,bP],p [b,c,r,i,o,d,z,ct,j,A,B,bg,bo,dg,bf] [3,98745537447,332452858860,113113212465,113113212465,bs,I,54748743678,-54748743678,-121486421135,W,3615726312,56556606534,bT,219339628395],p [b,c,r,b1,i,o,d,z,ct,j,A,B,bg,bo,cw] [30,987455374470,415495243722,6640728738,bP,bP,bK,72314520210,cI,cB,cD,be,cM,201106806138,bT],p [b,c,d,z,q,A,B,bR,bg,bo,bk,dY,dZ] [3,43996793769,bs,I,119999991000,-11988933779,W,54748743678,3615726312,1807862856,120000009000,b6,58364468787],p [b,c,r,b1,i,o,d,z,t,j,A,B,bg,dg,bH] [3,42188930913,155896241517,49669808793,56556605931,56556605931,bs,I,1807862856,1807862856,-8373208067,W,3615726312,69116416533,56556606534],p [b,c,d,z,ct,bG,j,q,A,B,bo,cx,e0,da] [3,235348576772,646762524,9039315177,91465282287,54462908248,76443100347,119999991000,-76954366077,W,93273145143,80154058449,195585605463,903931578],p [b,c,h,i,o,d,z,t,j,b0,q,A,B,bg,bH] [30,560122142196,194466077400,cK,cK,bK,72314520210,bB,bB,69116416533,320064003420,192733585462,be,cM,289100399208],p [b,c,h,r,i,o,t,j,b0,A,B,fF,bH,da,fG] [30,374038849956,85917490260,920491278180,530122797045,530122797045,bB,95613333660,53609475513,285775231582,be,155069404170,428662868388,bK,25870500960],p [b,c,h,i,o,d,dl,t,j,b0,q,A,B,bH,fH] [30,560122142196,194466077400,cK,cK,bK,6030,bB,bB,69116416533,320064003420,192733585462,be,289100399208,cM],p [b,c,r,b1,i,o,d,e,f,l,cg,j,A,B,cw] [30,804427196892,598523421300,189668906316,585241783824,219185428668,bK,36157260105,3015,bB,cI,cB,cD,be,bT],p [b,h,r,d,z,l,bp,A,B,bR,bz,bg,cs] [6,cn,dw,D,cj,y,bt,cC,w,bi,b6,bE,dv]]
@[reducible] def c14:List FQ.C:=[p [b,c,h,d,z,l,j,q,A,B,cu,bz,bg,df] [6,bi,cm,D,cj,y,bt,bM,du,w,bt,b6,bE,bP],p [b,h,r,d,e,f,l,bp,A,B,bR,bz,cs] [6,cn,dw,D,I,N,y,bt,cC,w,bi,b6,dv],p [b,c,h,d,e,f,l,j,q,A,B,cu,bz,df] [6,bi,cm,D,I,N,y,bt,bM,du,w,bt,b6,bP],p [b,h,d,e,f,l,j,q,A,B,bR,bz,dS,fI] [6,240000024240,D,I,N,y,-3120,239999985120,-23977873798,w,197491081134,b6,3120,204722534472],p [b,c,r,b1,i,o,d,e,f,j,A,B,dd,bo,cw] [30,987455374470,415495243722,6640728738,bP,bP,bK,36157260105,3015,cB,cD,be,cI,bB,bT],p [b,i,o,d,e,f,cf,j,q,A,B,dd,db,bo,bz] [18,42508943106,42508943106,9304164612,cJ,1809,70257510790,155275387642,148341295050,238617172610,ba,176089980094,331365367736,cF,89481442881],p [b,c,d,e,f,q,A,B,bR,bo,bk,dY,dZ] [6,87993587538,D,I,N,bM,cC,w,109497487356,y,cm,87993590658,116728937574],p [b,c,r,b1,i,o,d,e,f,t,j,A,B,dg,bH] [6,84377861826,311792483034,99339617586,dp,dp,D,I,N,y,y,-16746416134,w,138232833066,113113213068],p [b,c,d,e,f,bG,j,q,A,B,bo,cx,e0,bk] [6,165812879254,D,I,N,38909645858,116728937574,bM,53841424158,w,y,87993590658,7231450218,123271080426],p [b,c,h,d,e,f,t,j,q,A,B,cx,bH,fJ] [6,84377861826,cm,D,I,N,y,y,bM,-16746416134,w,87993590658,113113213068,dp],p [b,c,i,o,d,e,f,t,j,b0,q,A,B,cx,fK] [6,140934468360,32869500555,32869500555,D,I,N,y,y,28278303267,108521979780,96366796934,w,22254589548,61147805028],p [b,c,i,o,d,e,f,l,bn,bG,cg,j,bp,q,e1] [6,150224652748,61635540213,26358050445,D,I,N,y,23840060926,29627677262,17638744884,71244286902,1487855343,58061379312,11920034666],p [b,c,b1,i,o,d,e,l,bn,x,j,bh,ch,b3,bx] [10,dt,2213576246,bI,bI,co,12052421040,cp,be,181848617422,cE,-138498414574,cE,2010,cq],p [b,g,c,h,e,l,j,bp,bh,ch,b3,b8,U,dU] [6,ba,bi,20123742274,bE,y,dn,154747123442,-378988511768,96496227850,1206,75010677369,dr,bs],p [b,c,h,i,o,d,e,l,j,bp,bh,ch,b3,d8,d9] [6,bi,47266422146,b6,b6,D,bE,y,cG,cq,-178960038784,cG,1206,-11920034666,-35760095592],p [b,c,h,i,o,d,e,l,j,bh,ch,b3,A,B,bH] [6,15261445293,108009632013,b6,b6,D,bE,y,72732142245,64012800684,72732142245,1206,121486416932,w,bT]]
@[reducible] def c15:List FQ.C:=[p [b,c,h,i,o,d,e,l,bn,j,bp,bh,ch,b3,e1] [6,bi,47266422146,b6,b6,D,bE,y,23840060926,cG,cq,-178960038784,cG,1206,11920034666]]
end _F652_3
private theorem _k56:FQ.allOk 1 _F652_3.c0=true:=by decide +kernel
private theorem _k57:FQ.allOk 2 _F652_3.c1=true:=by decide +kernel
private theorem _k58:FQ.allOk 3 _F652_3.c2=true:=by decide +kernel
private theorem _k59:FQ.allOk 4 _F652_3.c3=true:=by decide +kernel
private theorem _k60:FQ.allOk 5 _F652_3.c4=true:=by decide +kernel
private theorem _k61:FQ.allOk 6 _F652_3.c5=true:=by decide +kernel
private theorem _k62:FQ.allOk 7 _F652_3.c6=true:=by decide +kernel
private theorem _k63:FQ.allOk 8 _F652_3.c7=true:=by decide +kernel
private theorem _k64:FQ.allOk 9 _F652_3.c8=true:=by decide +kernel
private theorem _k65:FQ.allOk 13 _F652_3.c9=true:=by decide +kernel
private theorem _k66:FQ.allOk 14 _F652_3.c10=true:=by decide +kernel
private theorem _k67:FQ.allOk 14 _F652_3.c11=true:=by decide +kernel
private theorem _k68:FQ.allOk 14 _F652_3.c12=true:=by decide +kernel
private theorem _k69:FQ.allOk 14 _F652_3.c13=true:=by decide +kernel
private theorem _k70:FQ.allOk 14 _F652_3.c14=true:=by decide +kernel
private theorem _k71:FQ.allOk 14 _F652_3.c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE6463x503tr2:EvenRules53 256 ⟨40000003000,40000003000,-39999997000,14665598443,18249581226,-32915179269,-19454822929,602620952,5960015932,120,516898034,200,22967305,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u0:=h.pay.pole.1;have u3:=h.pay.pos;have u5:=h.q.he.2;have u6:=h.q.hv.1;have u8:=h.q.hc;have k0:=h.q.hi;have k8:=h.b0;have k9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩
   ·exact FQ.g13 _k65 0 u8 k0 u6 k8 k9 u3 yn ay ezr erz az q2 q1
   ·rcases step53 w (0) with q0|q0
    ·exact FQ.g13 _k65 1 u8 k0 u6 k8 k9 u3 u0 un yn ezr q2 q0
    ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
     ·exact FQ.g13 _k65 2 u8 u6 u3 u0 ut ay ez erz kz j1 q0 q5
     ·exact FQ.g13 _k65 3 u8 k0 u6 k8 k9 u3 u0 ut ay erz q2 j1 q5
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact False.elim (FQ.f5 _k60 0 u5 q2 j1 y0 q0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
     ·exact FQ.g13 _k65 4 u8 k0 k8 k9 u3 u0 ut ay ez az q2 q0 q5
     ·exact FQ.g13 _k65 5 u8 u5 k0 u6 k8 k9 u3 u0 ut q2 q0 q5
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact False.elim (FQ.f5 _k60 0 u5 q2 j1 y0 q0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
     ·exact FQ.g13 _k65 6 u8 k0 k8 k9 u3 u0 ut ay erz az q2 q0 q5
     ·exact FQ.g13 _k65 7 u8 u5 k0 u6 k8 k9 u3 u0 ut ya erz j1 q5
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact False.elim (FQ.f5 _k60 0 u5 q2 j1 y0 q0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
     ·exact FQ.g13 _k65 4 u8 k0 k8 k9 u3 u0 ut ay ez az q2 q0 q5
     ·exact FQ.g13 _k65 5 u8 u5 k0 u6 k8 k9 u3 u0 ut q2 q0 q5
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·exact FQ.g13 _k65 8 u8 u6 u3 u0 ut ay erz az q2 j1 y7 q0
    ·exact FQ.g13 _k65 7 u8 u5 k0 u6 k8 k9 u3 u0 ut ya erz j1 q0
   ·exact FQ.g13 _k65 9 u8 u6 k8 k9 u3 u0 ut ay ez erz q2 j1 y7
  ·exact FQ.g13 _k65 10 u8 h.q.he.1 u6 h.q.hv.2 k8 k9 u0 h.pay.floor ut ay erz az q2
  ·exact FQ.g13 _k65 11 u8 u5 k0 u6 k8 k9 u3 u0 uk yn kz q2
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u0:=h.pay.pole.1;have u2:=h.pay.floor;have u3:=h.pay.pos;have u5:=h.q.he.2;have u6:=h.q.hv.1;have u7:=h.q.hv.2;have u8:=h.q.hc;have k0:=h.q.hi;have k8:=h.b0;have k9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q2|q2
  ·rcases h.vCases with q1|⟨q1,j1,y0,y7,m0,m1⟩
   ·rcases step53 k (0) with q0|q0
    ·rcases step53 i (0) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (-1) with q4|q4
      ·exact FQ.g14 _k66 0 u8 u5 k0 h.q.hK k8 k9 u3 u0 uk yn hg q1 q4
      ·exact FQ.g14 _k66 1 u8 u6 k8 k9 u3 u0 un ue yn hg q0 q5 q4
     ·rcases step53 k (-1) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (-1) with q7|q7
       ·exact FQ.g14 _k66 2 u8 u5 h.q.hK k8 k9 u3 u0 uk yn hg q1 q5 q7
       ·exact False.elim (FQ.f7 _k62 0 u6 u7 k8 k9 re ie q4 q7)
      ·rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
       ·rcases splitMultiple53 hb0 (by decide) (0) with q6|q6
        ·exact FQ.g14 _k66 3 u8 u5 u3 un ut yn hg q1 q5 q4 q7 q6
        ·exact False.elim (FQ.f5 _k60 1 u6 u7 hw q0 q6)
       ·exact FQ.g14 _k66 4 u8 u5 u6 u7 k8 k9 u3 un ut yn hg q0 q7
    ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·exact FQ.g14 _k66 5 u8 u5 k0 u3 un ut yn hg q1 q0 q5 q4
      ·exact False.elim (FQ.f5 _k60 2 u6 u7 hw q2 q4)
     ·rcases step53 k (1) with q4|q4
      ·rcases step53 w (3) with q7|q7
       ·rcases step53 i (0) with q6|q6
        ·exact FQ.g14 _k66 6 u8 u5 u6 k8 k9 u3 un ut yn hg q5 q4 q6
        ·exact FQ.g14 _k66 7 u8 u5 u3 un ut yn hg q1 q0 q5 q7 q6
       ·rcases step53 r (3) with q6|q6
        ·exact FQ.g14 _k66 8 u8 u5 u3 un ut yn hg hw q1 q0 q7 q6
        ·exact FQ.g14 _k66 9 u8 u5 u6 k8 k9 u3 un ut yn hg hw q4 q6
      ·rcases splitGap53 h.q.hp (by decide) (1) with q7|q7
       ·rcases splitMultiple53 hb0 (by decide) (0) with q6|q6
        ·exact FQ.g14 _k66 10 u8 u5 k0 u3 un ut yn hg q1 q4 q7 q6
        ·exact False.elim (FQ.f5 _k60 2 u6 u7 hw q2 q6)
       ·exact FQ.g14 _k66 11 u8 u5 u6 k8 k9 u3 u0 ut yn hg hw q2 q7
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·rcases step53 w (-1) with q5|q5
     ·rcases step53 k (1) with q4|q4
      ·exact FQ.g14 _k66 12 u8 u5 k0 u3 u0 yn hg q1 y0 y7 m1 q4
      ·exact FQ.g14 _k66 13 u8 u5 k0 u3 u0 yn hg q1 y0 m1 q5 q4
     ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
      ·exact False.elim (FQ.f4 _k59 0 u5 y7 q0 q5 q4)
      ·exact FQ.g14 _k66 14 u8 u5 u7 k8 k9 u3 u0 yn hg q2 q1 m1 q4
    ·exact False.elim (FQ.f5 _k60 3 u7 hw q2 q1 q0)
  ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·exact FQ.g14 _k66 15 u8 u5 k0 u3 un ut uv yn hg q2 q1 q0
    ·exact FQ.g14 _k67 0 u8 u5 k0 u2 un av yn rb hg ie hw q1 q0
   ·rcases step53 k (3) with q0|q0
    ·rcases h.vCases with q5|⟨q5,y3,o5,o0,t7,m3⟩
     ·exact FQ.g14 _k67 1 u8 u5 k0 k8 k9 u3 u0 ut yn hg hw q2 q5
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·exact FQ.g14 _k67 2 u8 u5 k0 u3 u0 yn hg q2 q5 o0 m3 q4
      ·exact False.elim (FQ.f5 _k60 4 u7 hw q0 q5 q4)
    ·rcases splitGap53 h.q.hp (by decide) (1) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·exact FQ.g14 _k67 3 u8 u5 k0 u2 un ut uv av yn hg q0 q5 q4
      ·exact FQ.g14 _k67 4 u8 u5 k0 u2 un av yn rb hg ie hw q5 q4
     ·rcases step53 k (4) with q4|q4
      ·rcases h.vCases with q7|⟨q7,y1,o8,o2,t6,w3⟩
       ·exact FQ.g14 _k67 5 u8 u5 k0 k8 k9 u3 u0 ut yn hg hw q0 q7
       ·exact FQ.g14 _k67 6 u8 u5 k0 u3 u0 yn hg q5 q4 q7 o2 w3
      ·rcases splitGap53 h.q.hp (by decide) (2) with q7|q7
       ·exact FQ.g14 _k67 7 u8 u5 k0 u7 u3 u0 av yn ay hg hw q4 q7
       ·exact FQ.g14 _k67 8 u8 u5 k0 u7 k8 k9 u3 u0 av yn ay hg hw q7
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u0:=h.pay.pole.1;have u2:=h.pay.floor;have u3:=h.pay.pos;have u5:=h.q.he.2;have u6:=h.q.hv.1;have u7:=h.q.hv.2;have u8:=h.q.hc;have k0:=h.q.hi;have k2:=h.q.ha;have k8:=h.b0;have k9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q2|⟨q2,y2,o3,t5,w8,m2⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·rcases splitGap53 h.q.hp (by decide) (101) with q0|q0
    ·exact False.elim (FQ.f9 _k64 0 u5 u6 u7 k2 k8 k9 hg high.eq q1 q0)
    ·rcases step53 w (307) with q5|q5
     ·exact FQ.g14 _k67 9 u5 u6 k2 k8 u3 u0 ut yn cm hg la high.eq q1 q5
     ·rcases step53 i (0) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (102) with q7|q7
       ·exact False.elim (FQ.f7 _k62 1 u5 u6 k8 k9 q1 q5 q4 q7)
       ·exact FQ.g14 _k67 10 u5 k0 u6 k8 k9 u3 u0 ut ay cm hg high.eq q1 q7
      ·rcases h.highCash64 high.toHigh53 with ⟨q7,y1⟩|q7|⟨q7,y1,o8,o2⟩|⟨q7,y1,o8,o2⟩
       ·rcases h.uCases with q6|⟨q6,j8,t2,t3,w6⟩
        ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
         ·exact False.elim (FQ.f2 _k57 0 q7 q6 q3)
         ·rcases step53 k (152) with q8|q8
          ·exact False.elim (FQ.f5 _k60 5 u6 u7 k8 k9 q5 q8)
          ·exact FQ.g14 _k67 11 u5 u3 un yn ay cm hg high.eq q2 q1 q4 q3 q8
        ·exact FQ.g14 _k67 12 u5 u6 u7 k8 k9 u3 um ay cm hg high.eq q1 q7 t2
       ·rcases h.bucket hg with q6|⟨q6,j8⟩|⟨q6,j8⟩|⟨q6,j8⟩
        ·rcases step53 k (152) with q3|q3
         ·exact False.elim (FQ.f5 _k60 5 u6 u7 k8 k9 q5 q3)
         ·exact FQ.g14 _k67 13 u8 u3 un ut yn ie high.eq q2 q0 q4 q7 q6 q3
        ·exact FQ.g14 _k67 14 u5 u6 u7 k2 k8 k9 u3 u0 ut yn high.eq q1 q6 j8
        ·exact False.elim (FQ.f8 _k63 0 u6 u7 k2 k8 k9 hw high.eq q1 q6)
        ·exact False.elim (FQ.f8 _k63 1 u6 u7 k2 k8 k9 hw high.eq q1 q6)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·exact False.elim (FQ.f2 _k57 1 ay y1 q6)
        ·rcases step53 r (205) with q3|q3
         ·exact False.elim (FQ.f8 _k63 2 u6 u7 k8 k9 hg high.eq q1 y1 q3)
         ·exact FQ.g14 _k67 15 u5 u6 k8 k9 u3 u0 ut cm hg q1 q4 q6 q3
       ·exact FQ.g14 _k68 0 u5 u6 u7 k8 k9 u0 u2 ut ay cm hg high.eq q1 o8
   ·rcases h.bucket hg with q0|⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q5,y3⟩|⟨q5,y3,o5,o0⟩|⟨q5,y3,o5,o0⟩|⟨q5,y3,o5,o0,t7⟩|⟨q5,y3,o5,o0,t7⟩
     ·rcases h.cash67 with q4|⟨q4,y5⟩
      ·exact False.elim (FQ.f1 _k56 0 q5 q4)
      ·exact FQ.g14 _k68 1 u8 u5 u7 u2 un ay lm high.eq high.w5 q2 q1 q0 y5
     ·exact FQ.g14 _k68 2 u8 u5 u6 u0 ut yn high.eq high.w2 q1 q0 y3 o5 o0
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,y5⟩|q4|⟨q4,y5,o6,o1⟩|⟨q4,y5,o6,o1⟩
      ·exact False.elim (FQ.f1 _k56 1 q5 q4)
      ·exact FQ.g14 _k68 3 u8 u5 u0 ut yn lm high.eq q2 q1 q0 y3 o0 q4
      ·exact FQ.g14 _k68 4 u8 u5 u0 ut ay high.eq q2 q1 q0 y3 y5 o6 o1
      ·rcases splitGap53 h.q.hp (by decide) (104) with q7|q7
       ·rcases step53 k (220) with q6|q6
        ·rcases step53 i (0) with q3|q3
         ·rcases splitGap53 h.q.hp (by decide) (101) with q8|q8
          ·rcases step53 p (402) with q9|q9
           ·exact False.elim (FQ.f9 _k64 1 u5 high.eq high.w5 q2 q1 q0 o1 q3 q8 q9)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (28) with j0|j0
            ·rcases splitGap53 h.q.hp (by decide) (100) with j4|j4
             ·rcases step53 p (428) with j2|j2
              ·exact False.elim (FQ.f9 _k64 2 u5 high.eq high.w5 q2 q1 q0 o1 q3 j4 j2)
              ·rcases step53 a (54) with j5|j5
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (26) with j6|j6
                ·rcases splitGap53 h.q.hp (by decide) (99) with j7|j7
                 ·rcases step53 p (454) with j9|j9
                  ·exact False.elim (FQ.f9 _k64 3 u5 high.eq high.w5 q2 q1 q0 o1 q3 j7 j9)
                  ·rcases step53 a (50) with y4|y4
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (24) with y6|y6
                    ·rcases splitGap53 h.q.hp (by decide) (98) with y8|y8
                     ·rcases step53 p (480) with o9|o9
                      ·exact False.elim (FQ.f9 _k64 4 u5 high.eq high.w5 q2 q1 q0 o1 q3 y8 o9)
                      ·rcases step53 k (218) with t4|t4
                       ·rcases splitGap53 h.q.hp (by decide) (96) with t9|t9
                        ·rcases step53 p (532) with w7|w7
                         ·exact False.elim (FQ.f9 _k64 5 u5 high.eq high.w5 q2 q1 q0 o1 q3 t9 w7)
                         ·exact FQ.g14 _k68 5 u8 u5 u0 ut ay high.eq high.w5 q2 q1 q0 o1 q3 w7
                        ·exact FQ.g14 _k68 6 u8 u0 ut ay high.eq high.w5 q2 q1 q0 o1 q3 t4 t9
                       ·exact FQ.g14 _k68 7 u8 u5 k0 u0 ut ay high.eq high.w5 q2 q0 o1 y8 t4
                     ·exact False.elim (FQ.f9 _k64 6 k0 ay high.eq q2 q1 q0 y3 q6 y6 y8)
                    ·exact FQ.g14 _k68 8 u8 u5 u0 ut high.eq high.w5 q2 q1 q0 o1 q3 y4 y6
                   ·exact FQ.g14 _k68 9 u8 u5 k0 u0 ut ay high.eq high.w5 q2 q1 q0 j9 y4
                 ·exact False.elim (FQ.f9 _k64 7 k0 ay high.eq q2 q1 q0 y3 q6 j6 j7)
                ·exact FQ.g14 _k68 10 u8 u5 u0 ut high.eq high.w5 q2 q1 q0 o1 q3 j5 j6
               ·exact False.elim (FQ.f6 _k61 0 u5 hg high.eq high.w5 q3 j4 j5)
             ·exact False.elim (FQ.f9 _k64 8 k0 ay high.eq q2 q1 q0 y3 q6 j0 j4)
            ·exact FQ.g14 _k68 11 u8 u5 u0 ut high.eq high.w5 q2 q1 q0 o1 q3 q9 j0
          ·exact FQ.g14 _k68 12 u8 u0 ut ay high.eq high.w5 q2 q1 q0 o1 q6 q3 q8
         ·exact False.elim (FQ.f3 _k58 0 u5 q2 y3 q3)
        ·rcases step53 p (324) with q3|q3
         ·exact FQ.g14 _k68 13 u8 u5 u0 ut ay high.eq high.w5 q2 q0 o1 q7 q6 q3
         ·rcases step53 a (68) with q8|q8
          ·exact FQ.g14 _k68 14 u8 u5 k0 u0 ut ay high.eq high.w5 q2 q0 o1 q6 q8
          ·exact FQ.g14 _k68 15 u8 u5 k0 u0 ut ay high.eq high.w5 q2 q0 q6 q3 q8
       ·exact FQ.g14 _k69 0 u8 u5 u0 u2 ut ay high.eq high.w5 q2 q1 q0 y3 q7
     ·exact FQ.g14 _k69 1 u8 u7 u0 ut ay ie lm high.eq high.w5 q2 q1 q0 o0
     ·exact FQ.g14 _k69 1 u8 u7 u0 ut ay ie lm high.eq high.w5 q2 q1 q0 o0
    ·exact FQ.g14 _k69 2 u5 k8 k9 u3 u0 ut yn lm la high.eq high.w2 q2 q0 j3
    ·rcases splitGap53 h.q.hp (by decide) (255) with q5|q5
     ·exact False.elim (FQ.f6 _k61 1 u5 u6 u7 k2 lm q0 q5)
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,y5⟩|q4|⟨q4,y5,o6,o1⟩|⟨q4,y5,o6,o1⟩
      ·rcases h.uCases with q7|⟨q7,y1,o8,o2,t6⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
        ·exact False.elim (FQ.f2 _k57 0 q4 q7 q6)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
         ·rcases splitMultiple53 hb0 (by decide) (7) with q8|q8
          ·exact FQ.g14 _k69 3 u5 u6 u7 k8 k9 u3 un yn la high.eq q0 j3 q6 q8
          ·rcases step53 r (512) with q9|q9
           ·exact FQ.g14 _k69 4 k0 u6 u3 un yn high.w2 q0 j3 q5 q6 q8 q9
           ·exact FQ.g14 _k69 5 u5 k0 u3 un ay high.eq q2 q0 j3 q6 q3 q8 q9
         ·rcases step53 k (512) with q8|q8
          ·rcases step53 i (0) with q9|q9
           ·exact FQ.g14 _k69 6 u5 u6 k8 k9 u3 un ya high.eq q0 j3 q6 q3 q8 q9
           ·rcases step53 k (511) with j0|j0
            ·rcases splitMultiple53 hb0 (by decide) (7) with j4|j4
             ·exact FQ.g14 _k69 7 u5 u6 u7 k8 k9 u3 un ya high.eq q0 j3 q6 q3 j4
             ·exact False.elim (FQ.f7 _k62 2 u6 u7 k8 k9 ie q5 j0 j4)
            ·rcases step53 r (513) with j4|j4
             ·rcases step53 w (1025) with j2|j2
              ·exact FQ.g14 _k69 8 u5 u3 un q2 q0 j3 q5 q6 q3 q9 j0 j2
              ·exact False.elim (FQ.f7 _k62 3 u6 u7 ie lm high.eq q0 j4 j2)
             ·rcases splitGap53 h.q.hp (by decide) (256) with j2|j2
              ·exact False.elim (FQ.f2 _k57 2 u5 j4 j2)
              ·exact FQ.g14 _k69 9 u5 u6 u7 k8 k9 u3 un ay high.eq q0 j3 q6 q8 j2
          ·rcases splitGap53 h.q.hp (by decide) (256) with q9|q9
           ·rcases h.cash67 with j0|⟨j0,m4⟩
            ·exact False.elim (FQ.f1 _k56 0 q4 j0)
            ·exact FQ.g14 _k69 10 u5 u3 un ya lm high.eq q2 q0 j3 q3 q8 q9 m4
           ·exact FQ.g14 _k69 11 u5 k0 k8 k9 u3 un ay high.eq high.w5 q2 q0 j3 q6 q9
       ·rcases splitGap53 h.q.hp (by decide) (256) with q6|q6
        ·exact False.elim (FQ.f6 _k61 2 u5 u6 u7 lm q0 o8 q6)
        ·rcases h.cash67 with q3|⟨q3,y9⟩
         ·exact False.elim (FQ.f1 _k56 0 q4 q3)
         ·rcases step53 T (3) with q8|q8
          ·exact FQ.g14 _k69 12 u5 k0 u6 k8 k9 ay high.eq high.w5 q0 j3 q7 q6 y9 q8
          ·exact FQ.g14 _k69 13 u5 k0 k8 k9 u3 um ay high.eq high.w5 q2 q0 j3 q6 q8
      ·rcases splitMultiple53 hb0 (by decide) (7) with q7|q7
       ·exact FQ.g14 _k69 14 u5 u6 u7 k8 k9 u3 u0 ut yn la high.eq q0 j3 q7
       ·rcases h.mains60 high.toHigh53 with ⟨q6,j8⟩|⟨q6,j8,t2,t3⟩|⟨q6,j8,t2,t3⟩|⟨q6,j8,t2,t3,w6⟩|⟨q6,j8,t2,t3,w6⟩
        ·rcases h.uCases with q3|⟨q3,y9,w9,t8,x1⟩
         ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
          ·exact False.elim (FQ.f2 _k57 0 q6 q3 q8)
          ·rcases step53 r (512) with q9|q9
           ·exact FQ.g14 _k69 15 k0 u6 u3 un yn high.w2 q0 j3 q5 q7 q8 q9
           ·exact FQ.g14 _k70 0 u5 k0 u3 un yn high.eq q2 q0 j3 q4 q7 q8 q9
         ·exact False.elim (FQ.f1 _k56 2 q4 w9)
        ·rcases step53 r (512) with q3|q3
         ·exact FQ.g14 _k70 1 k0 u6 u3 u0 ut yn high.w2 q0 j3 q5 q7 q3
         ·exact FQ.g14 _k70 2 u5 k0 u3 u0 ut yn high.eq q2 q0 j3 q4 q7 q3
        ·rcases step53 w (1024) with q3|q3
         ·exact FQ.g14 _k70 3 k0 u3 u0 ut yn high.eq q2 q0 j3 q5 q7 t2 q3
         ·exact False.elim (FQ.f7 _k62 4 high.eq high.w5 q2 q0 q5 q4 j8 q3)
        ·exact False.elim (FQ.f7 _k62 5 u6 ie lm high.eq q4 j8)
        ·exact False.elim (FQ.f7 _k62 5 u6 ie lm high.eq q4 j8)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·exact False.elim (FQ.f2 _k57 1 ay y5 q7)
       ·rcases splitMultiple53 hb0 (by decide) (7) with q6|q6
        ·exact FQ.g14 _k70 4 u5 u6 u7 k8 k9 u3 u0 ut high.eq q0 j3 y5 q7 q6
        ·exact FQ.g14 _k70 5 k8 k9 u3 u0 ut ie high.eq q2 q0 j3 y5 o6 q7 q6
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·exact False.elim (FQ.f2 _k57 1 ay y5 q7)
       ·rcases step53 k (512) with q6|q6
        ·rcases step53 i (0) with q3|q3
         ·exact False.elim (FQ.f9 _k64 9 u5 u6 k8 k9 high.eq q0 y5 o6 q6 q3)
         ·rcases step53 k (511) with q8|q8
          ·rcases splitMultiple53 hb0 (by decide) (7) with q9|q9
           ·exact False.elim (FQ.f9 _k64 10 u5 u6 u7 k8 k9 high.eq q0 o6 q8 q9)
           ·exact False.elim (FQ.f7 _k62 2 u6 u7 k8 k9 ie q5 q8 q9)
          ·rcases step53 r (513) with q9|q9
           ·rcases step53 w (1025) with j0|j0
            ·exact FQ.g14 _k70 6 u5 u3 u0 ut q2 q0 j3 q5 q7 q3 q8 j0
            ·exact False.elim (FQ.f7 _k62 3 u6 u7 ie lm high.eq q0 q9 j0)
           ·rcases splitGap53 h.q.hp (by decide) (256) with j0|j0
            ·exact False.elim (FQ.f2 _k57 2 u5 q9 j0)
            ·exact FQ.g14 _k70 7 u5 u6 u7 k8 k9 u3 u0 ut ay high.eq q0 j3 q6 j0
        ·rcases splitGap53 h.q.hp (by decide) (256) with q3|q3
         ·rcases step53 i (0) with q8|q8
          ·exact False.elim (FQ.f5 _k60 6 u5 lm q0 y5 q3 q8)
          ·exact FQ.g14 _k70 8 u5 u3 u0 ut lm high.eq q2 q0 j3 q7 q6 q3 q8
         ·rcases step53 w (1026) with q8|q8
          ·exact FQ.g14 _k70 9 u5 k0 u3 u0 ut ay high.eq q2 q0 j3 q6 q3 q8
          ·exact FQ.g14 _k70 10 u5 k8 k9 u3 u0 ut ay high.eq high.w5 q2 q0 j3 q6 q8
    ·exact FQ.g14 _k70 11 u5 k8 k9 u3 u0 ut yn cm lm la high.eq high.w2 q2 j3
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·exact FQ.g14 _k70 12 u5 u7 k8 k9 u3 u0 yn cm hg high.eq q2 y2 m2 q1
   ·rcases h.bucket hg with q0|⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q5,y3⟩|⟨q5,y3,o5,o0⟩|⟨q5,y3,o5,o0⟩|⟨q5,y3,o5,o0,t7⟩|⟨q5,y3,o5,o0,t7⟩
     ·exact False.elim (FQ.f1 _k56 1 w8 q5)
     ·exact FQ.g14 _k70 13 u8 u5 k0 u0 yn high.eq high.w2 q2 y2 m2 q1 q0 o0
     ·exact False.elim (FQ.f6 _k61 3 u5 k0 high.w2 q2 y2 o5)
     ·exact False.elim (FQ.f6 _k61 4 ie high.w2 q2 y2 y3)
     ·exact False.elim (FQ.f6 _k61 4 ie high.w2 q2 y2 y3)
    ·exact FQ.g14 _k70 14 u5 k0 k8 k9 u3 u0 yn high.eq high.w2 q2 y2 m2 q0 j3
    ·rcases splitGap53 h.q.hp (by decide) (256) with q5|q5
     ·exact False.elim (FQ.f7 _k62 6 u5 u7 high.eq high.w2 q2 y2 q0 q5)
     ·exact FQ.g14 _k70 15 u5 k0 k8 k9 u3 u0 yn high.eq q2 y2 m2 q0 j3 q5
    ·exact FQ.g14 _k71 0 u5 k0 k8 k9 u3 u0 yn cm high.eq high.w2 q2 y2 m2 j3
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE6463x503tr2
section ProofsLocalPay72PriceProofE6463x227tr3
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F652_4
open ProximityPrize.SubmissionBinaryLower.FQ.S
def g5:=a (a (a (a (a (a (a (m 10000003000 (s v0 v1)) (m 9790651988 v1)) (m (-9398112841) v2)) (m 3384421588 v3)) (m 4291782581 (s v4 v5))) (m (-7171101552) v6)) (m (-4544333489) (s v7 v5))) (m 1409638232 v8)
def g6:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v12) v6)
def g7:=m 2 (a (s v3 v4) v7)
def g8:=s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)
def g9:=s v4 v6
def ga:=s v12 v13
def gb:=s (a (a (s (m 2 v4) v7) z1) v6) v12
def gc:=a z0 z1
def gd:=s (a g6 (m 15 v6)) (m 42 v0)
def gf:=m 3 (k 512)
def gg:=m 2 (k 512)
def gh:=s (a (m 3 v6) v2) (m 2 v0)
def gi:=m 2 (s (m 3 v5) (m 2 v6))
def gj:=s v10 (m 2 v5)
def gk:=a (k 2) z1
def gl:=s v0 v1
def cE:=L (k 2) v0
def bw:=L v0 z0
def eJ:=L v0 (a z1 gl)
def fb:=L gl (m 2 z0)
def D:=L v0 z1
def b4:=L v1 z0
def fx:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def fH:=L gc v2
def fP:=L (k 4) (s (m 2 v1) v2)
def fY:=L (m 2 (a (s v1 v3) v2)) (m 512 z0)
def dI:=L (a (n z1) z1) v2
def dP:=L (s v3 v0) (m 2 z0)
def g:=L z0 v0
def e6:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def ed:=L v3 (k 418)
def ei:=L (m 2 (a (k 208) z1)) (s v3 v2)
def el:=L v1 v2
def ci:=L v3 z0
def eA:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def dh:=L gc v1
def eK:=L v2 (k 1024)
def eL:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def eM:=L (m 2 (a (k 511) z1)) (s v2 v3)
def bB:=L (a v1 v0) z1
def du:=L v2 (a v3 v1)
def cU:=L v4 z0
def cn:=L (m 512 gc) (m 2 (a (s v4 v3) v2))
def dB:=L v4 (k 2)
def dC:=L (a v0 v1) z1
def dD:=L v2 (a v3 v0)
def cW:=E v1 z1
def dE:=L v4 (k 3)
def fc:=L (m 5 v1) (a (a (s (a (m 4 v2) (m 4 v3)) (m 2 v0)) (m 5 v4)) (k 2))
def bD:=E v2 (k 512)
def fd:=L (s v3 v0) (m 2 (k 208))
def fe:=L (a (k 743) z1) v1
def w:=L z0 v2
def ff:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def fg:=L (a (k 2049) z1) v4
def fh:=L v3 (k 1023)
def fi:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def fj:=E v2 gf
def fk:=L (k 2) v3
def fl:=L (s v1 v0) gg
def i:=L z0 v1
def cX:=L (k 512) v2
def fm:=G (m 2 (s (m 3 v3) (m 2 v2))) (a (m 3 (s v1 v4)) v0)
def bs:=L v5 z0
def fo:=L (s v3 v0) (m 2 (k 170))
def fp:=L (k 2) (s (a (m 3 v0) v5) (m 2 v4))
def fq:=L (k 512) v1
def fr:=E v2 (s (a (m 2 v1) v3) v4)
def fs:=L (m 5 v2) (a (a (s (a (m 4 v1) (m 4 v4)) (m 2 v0)) (m 5 v5)) (k 2))
def dF:=L (s v4 v0) (m 2 (k 207))
def ft:=L (a (k 132) z1) v3
def bS:=L (a v2 v1) z1
def cY:=L z0 v3
def fu:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def fv:=E v5 gf
def fw:=L (s v4 v0) (m 2 (k 511))
def fy:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def fz:=E v4 z1
def cZ:=E v5 z1
def fA:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def fB:=L (a v0 v1) v2
def fC:=L v3 (s (a (m 2 v4) v0) (m 4 v1))
def fD:=L (s (a (a (s (m 2 v4) v3) z1) v2) v5) z0
def fE:=L (a v1 v0) v3
def fF:=G (m 2 (s (m 3 v4) (m 2 v2))) (a (m 3 (s v5 v1)) v3)
def fG:=E v6 (s (a (m 2 v2) v5) v4)
def fI:=L (s v4 v3) (m 2 (k 170))
def fJ:=L (s (a (a (s (m 2 v4) v6) z1) v3) v5) z0
def bT:=E v1 (s (a (m 2 v2) v3) v4)
def bU:=L (m 2 (a (k 170) z1)) g9
def fK:=L (k 2) (s (a (m 3 v6) v5) (m 2 v0))
def fL:=L (s (a (a (s (m 2 v4) v1) z1) v6) v3) (s (a (m 3 v6) v5) (m 2 v0))
def co:=L v3 z1
def fM:=G (m 2 (s (m 3 v2) (m 2 v3))) (a (m 3 (s v1 v4)) v0)
def fN:=E v5 (s (a (m 2 v3) v1) v2)
def fO:=L v5 (s (a (m 2 v2) v4) (m 4 v6))
def fQ:=E v3 gf
def fR:=L (k 2) (s (a (m 3 v0) v6) (m 2 v4))
def fS:=L (s v2 v0) (m 2 (k 511))
def fT:=L (a v1 v0) v2
def fU:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def fV:=E v6 (s (a (m 2 v4) v5) v3)
def dG:=E v4 gf
def cp:=L v3 (k 1024)
def fW:=L (s (a (a (s (m 2 v3) v6) z1) v2) v5) z0
def fX:=L (s v3 v4) v3
def fZ:=G gi (a (m 3 (s v3 v2)) v0)
def bE:=E v6 gf
def g0:=L (m 2 (a z1 z1)) (s v3 v4)
def dH:=L (s v5 v0) gg
def g1:=L (a v1 v2) z1
def g2:=E v3 (s (a (m 2 v4) v5) v6)
def g3:=L v3 (s (a (m 2 v6) v1) (m 4 v2))
def b7:=E v2 z1
def g4:=L (s v6 v0) gg
def d0:=L gl v0
def dJ:=E v3 (s (a (m 2 v2) v0) v4)
def dK:=L (m 5 v3) (a (a (s (a (m 4 v2) (m 4 v4)) (m 2 v5)) (m 5 v6)) (k 2))
def cF:=L v7 z0
def cG:=L (k 2) (s (a (m 3 v5) v7) (m 2 v6))
def bm:=L v6 z0
def dL:=L (m 2 (a (k 65) z1)) gl
def dM:=L v4 (k 414)
def dN:=L (a v1 (m 3 v3)) v4
def dO:=G gi (a (m 3 (s v4 v2)) v0)
def cH:=L (k 2) v7
def dQ:=L (s v7 (m 2 v3)) (m 4 z0)
def dR:=L v2 (a z1 (s v2 v3))
def dS:=L (a v1 v0) v4
def dT:=G gi (a (m 3 (s v2 v1)) v4)
def dU:=E v7 (s (a (m 2 v6) v2) v5)
def dV:=L (a (k 2049) z1) v7
def dW:=L (s v2 v3) (m 2 z1)
def dX:=L z0 v4
def dY:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def dZ:=L (k 512) v7
def e0:=E v6 (s (a (m 2 v7) v3) v8)
def e1:=L (s v8 v0) (m 2 (k 170))
def e2:=L (m 2 (a (s v5 v8) v6)) (m 512 (k 2))
def cf:=L (m 5 v1) (a (a (s (a (m 4 v2) (m 4 v4)) (m 2 v0)) (m 5 v5)) (k 2))
def cI:=L (m 512 gk) (m 2 (a (s v7 v4) v1))
def cg:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v1)) v3) v0)) (m 15 v0)) (m 42 v5)) (k 21)) (m 15 v3)) (m 20 (s (a (m 3 v0) v6) (m 2 v5)))) (m 2 v8)
def d4:=L (s v4 v0) (m 2 (k 208))
def e3:=L v8 (k 692)
def e4:=L v8 (k 718)
def e5:=L (s v4 v0) (m 2 (k 206))
def e7:=L v8 (k 744)
def d5:=E v2 (s (a (m 2 v3) v0) v4)
def d6:=L (m 5 v2) (a (a (s (a (m 4 v3) (m 4 v4)) (m 2 v5)) (m 5 v6)) (k 2))
def d7:=E v3 (k 512)
def d8:=L (m 512 gk) (m 2 (a (s v8 v4) v2))
def e8:=L (m 2 (a (k 67) z1)) gl
def e9:=L v8 (k 441)
def ea:=L (a (k 441) z1) v7
def eb:=L v8 (k 696)
def ec:=L (m 2 (a (k 69) z1)) gl
def ee:=L v8 (k 442)
def ef:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def cJ:=E v5 (s (a (m 2 v6) v7) v8)
def eg:=L (s v8 v0) gg
def d9:=L (m 2 (a (s v4 v8) v5)) (m 512 (k 7))
def da:=L (a (s (m 4 v1) (m 3 v3)) v2) (s (m 2 v4) v5)
def db:=L (s (a (a (s (m 2 v8) v5) z1) v0) v7) (s (a (m 3 v0) v1) (m 2 v3))
def cK:=L v4 (k 1024)
def ch:=L gc v3
def eh:=L v5 (k 2049)
def cL:=T (a (a g5 (m 139567346 v9)) (m 158883565 v10)) z0
def h:=L z0 v8
def ej:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def o:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def f:=L z0 v9
def e:=L z0 v10
def b:=L z0 v5
def dc:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def ek:=E (a (s v3 v4) v7) z0
def d:=L v6 z1
def dd:=L (n v0) v3
def em:=L (m 2 v2) (a v3 v0)
def en:=L g7 (n (k 512))
def eo:=L z0 v6
def b0:=L (a v0 v2) z1
def ep:=L (a (a g8 v11) v6) v9
def er:=L (s (m 2 v7) (m 2 v0)) v11
def es:=L (k 512) g7
def c:=T (a (a (a (a g5 (m 120 v6)) (m 139567346 v9)) (m 158883565 v10)) (m 1883518 v11)) z0
def t:=L (k 512) v11
def j:=L v2 z0
def et:=L g7 (m 512 (n z1))
def eu:=L (a v6 v5) (a v4 v0)
def ev:=L (m 512 (a (n z1) z1)) g7
def ew:=L v6 v4
def ey:=L v3 (n z1)
def r:=L v1 v0
def bx:=L gc v0
def ez:=L (a (n z1) z1) v3
def cj:=L g9 (m 2 z0)
def bz:=L g7 (m 512 z0)
def ck:=L (m 2 gc) g9
def eB:=L v7 (k 3)
def bd:=L v7 (a v4 v0)
def eC:=L (a (k 3) z1) v7
def eD:=L (a (k 3) z1) v4
def de:=L (a z1 z1) v3
def cM:=L g9 (m 2 z1)
def df:=L v3 (k 2)
def dg:=L (m 2 (a z1 z1)) g9
def di:=L z1 v4
def cN:=L (k 4) (s (m 2 v3) v7)
def eE:=L v7 (n z1)
def bA:=L (a v2 v5) z1
def cO:=L gk v3
def dj:=L (a (k 3) z1) v3
def eF:=L v3 (k 4)
def eG:=L (a (k 4) z1) v3
def eH:=L g9 (m 2 (k 2))
def eI:=L (m 2 gk) g9
def y:=E v11 gf
def z:=L (m 2 v11) (m 3 v8)
def bL:=L (a (k 1024) z1) v4
def bg:=L (m 4 gc) gj
def dk:=L v7 (k 2049)
def bM:=L (m 512 (a (k 7) z1)) g7
def bn:=L (m 2 (a (k 512) z1)) g9
def bo:=L (a (k 1024) z1) v3
def dl:=L v7 (k 2050)
def be:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dm:=L (a (k 2050) z1) v7
def bh:=L (a (a g8 v12) v6) v9
def cP:=L (a v2 (m 3 v5)) v12
def dn:=L (s (m 5 g8) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def dp:=L (m 512 gc) g7
def bN:=L (s v11 (k 512)) v8
def q:=E v7 (s (a (m 2 v11) v12) v4)
def bp:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def dq:=L g9 (m 2 (k 170))
def N:=L (m 512 gk) g7
def bO:=L (s (a (a (s g6 (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def dr:=L z0 (s (a (s (m 2 v4) v7) v6) v12)
def cQ:=L (s (s (s gd (k 31)) (m 15 v12)) (m 20 gb)) (m 2 v9)
def cR:=L z0 v12
def bq:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v12) v0)
def ds:=L g7 (m 512 (k 2))
def W:=E v11 (k 512)
def cl:=L gh gb
def cS:=L (k 2) gh
def dt:=L (k 2) v12
def eN:=L (s (s (s gd (k 21)) (m 15 v12)) (m 20 gb)) (m 2 v9)
def br:=L (s (s (s gd (k 21)) (m 15 v12)) (m 20 gh)) (m 2 v9)
def eO:=L v12 (k 128)
def eP:=L (a (k 744) z1) v9
def eQ:=L (a (k 128) z1) v12
def eR:=L v12 (k 132)
def eS:=L (a (k 414) z1) v4
def eT:=L (a (k 442) z1) v3
def bP:=L (a v0 v2) v6
def eU:=L (s (s (a g6 (m 35 v6)) (k 25)) (m 21 v0)) v9
def ba:=G (m 2 (s (m 3 v4) (m 2 v11))) (a (m 3 (s v12 v0)) v6)
def dv:=E v11 gg
def dw:=E v8 v11
def dx:=L (k 2) v10
def dy:=L (m 2 (a (k 511) z1)) g9
def eV:=L (a (s g6 (m 18 v10)) (m 10 v5)) v9
def eW:=L gj (m 4 z0)
def cT:=L g7 (m 512 (k 7))
def eX:=L v12 z1
def cm:=L g9 gg
def dz:=L (m 4 (k 512)) v8
def bQ:=E v12 z1
def bR:=L v12 (a z1 ga)
def eY:=L ga (m 2 z1)
def bC:=L ga v12
def dA:=L (m 2 (a z1 z1)) ga
def eZ:=L gj (m 4 (k 173))
def f0:=L (m 4 (a (k 173) z1)) gj
def f1:=L ga (m 2 (k 65))
def f2:=L (m 2 (a (k 206) z1)) g9
def f3:=L ga (m 2 (k 67))
def f4:=L (m 2 (a (k 207) z1)) g9
def f5:=L (m 2 (a (k 67) z1)) ga
def f6:=L (a (k 441) z1) v3
def f7:=L v7 (k 743)
def f8:=L ga (m 2 (k 69))
def f9:=L (a (k 418) z1) v4
def fa:=L ga (m 2 z0)
def cV:=L (m 2 gc) ga
def l:Int:=1409638232
def x:Int:=158883565
def A:Int:=252550908
def B:Int:=476650695
def I:Int:=418702038
def J:Int:=757652724
def M:Int:=139567346
def U:Int:=4544333489
def V:Int:=505101816
def b1:Int:=1883518
def b2:Int:=279134692
def b3:Int:=4291782581
def b5:Int:=209351012
def b6:Int:=2819276464
def b8:Int:=317767130
def b9:Int:=5076632382
def bb:Int:=3767036
def bc:Int:=628053036
def bf:Int:=23786265231
def bi:Int:=12875347743
def bj:Int:=21513304296
def bk:Int:=28194338523
def bl:Int:=8556368085
def bt:=-2824927018
def bu:Int:=12813612187
def bv:Int:=2879318851
def bF:Int:=14847304680
def bG:Int:=3632997467
def bH:Int:=418702024
def bI:Int:=5704245390
def bJ:Int:=69783673
def bK:Int:=7048191160
def bV:Int:=13633000467
def bW:Int:=1710954114
def bX:Int:=18796225682
def bY:Int:=19581303976
def bZ:Int:=22583326546
def ca:Int:=29371955964
def cb:Int:=3087884254
def cc:Int:=5638552928
def cd:Int:=7171101432
def ce:Int:=9398112841
def cq:Int:=10153264764
def cr:Int:=12115775457
def cs:Int:=1412462809
def ct:Int:=14342202864
def cu:Int:=15857510154
def cv:Int:=21431715828
def cw:Int:=24229667396
def cx:Int:=2872965609
def cy:Int:=4142495846
def cz:Int:=4334982477
def cA:Int:=4950567695
def cB:Int:=7143905276
def cC:Int:=8637956553
def cD:Int:=9790651988
def d1:=-21513307059
def d2:=-57151249208
def d3:=-7171102353
@[reducible] def c0:List FQ.C:=[p [cE,bw] [1,1],p [bw,cE] [1,1]]
@[reducible] def c1:List FQ.C:=[p [eJ,cE,fb] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [D,b4,fx,fH] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [D,fP,fY,dI,dP] [2,1,1,3,2],p [g,b4,e6,ed,ei] [2,1,1,3,3],p [D,el,ci,eA,dh] [3,2,1,1,2],p [g,b4,eK,eL,eM] [2,1,3,1,3]]
@[reducible] def c4:List FQ.C:=[p [g,bB,du,cU,cn] [2,2,2,2,1],p [g,bB,du,dB,cn] [2,2,2,2,1],p [dC,dD,dB,cW,cn] [2,2,2,-2,1],p [dC,dD,dE,cW,cn] [2,2,2,-2,1],p [D,fc,bD,cU,fd,fe] [2,1,4,5,4,5],p [g,bB,w,ff,fg,fh] [7,3,1,1,1,2],p [D,fi,fj,fk,fl,cU] [5,1,-4,3,6,3]]
@[reducible] def c5:List FQ.C:=[p [D,i,cX,fm,bs,fo,fp] [19,6,8,2,3,12,3],p [D,fq,fr,fs,bs,dF,ft] [7,6,-5,1,5,9,5],p [D,i,bS,cY,fu,fv,fw] [5,3,3,3,1,-4,6],p [D,i,fy,fz,cZ,fA] [2,1,1,-3,1,1],p [fB,fC,cW,cZ,fD] [1,1,-5,1,1]]
@[reducible] def c6:List FQ.C:=[p [g,bB,cX,fE,fF,fG,fI,fJ] [6,4,2,2,2,3,3,3],p [g,bT,bs,bU,bD,fK,fL,co] [8,3,4,9,6,1,3,6],p [D,i,fM,fN,fO,fQ,fR,fS] [80,24,7,-3,3,-34,12,51],p [g,bB,fT,fU,fV,dG,cp,fW] [6,1,5,2,3,-2,3,3],p [D,i,bS,fX,fZ,bE,g0,dH] [5,3,3,3,1,-4,3,6],p [D,g1,g2,g3,b7,cZ,dG,g4] [3,1,-1,1,-5,-1,-2,3]]
@[reducible] def c7:List FQ.C:=[p [d0,cX,dJ,dK,cF,cG,bm,dL,dM] [15,18,-15,3,2,2,11,15,27],p [D,i,bS,dN,dO,bE,cH,dQ,dH] [10,12,6,6,2,-8,9,9,12],p [g,bB,dR,dS,dT,dU,bE,dV,dW] [3,2,3,1,1,6,8,6,3]]
@[reducible] def c8:List FQ.C:=[p [D,i,bS,cY,dX,dY,dZ,e0,e1,e2] [5,7,3,3,1,1,6,-3,5,1],p [D,bT,cf,bm,bD,cI,cg,bs,d4,e3] [38,-10,14,20,36,20,1,72,26,2],p [D,bT,cf,bm,bD,cI,cg,bs,dF,e4] [38,-10,14,20,36,20,1,72,26,2],p [D,bT,cf,bm,bD,cI,cg,bs,e5,e7] [38,-10,14,20,36,20,1,72,26,2],p [d0,d5,d6,cF,d7,d8,cG,bm,e8,e9] [6,-6,12,8,36,27,8,44,6,54],p [D,bT,cf,bm,bD,cg,bs,d4,ea,eb] [62,-10,6,20,4,1,32,34,40,2],p [d0,d5,d6,cF,d7,d8,cG,bm,ec,ee] [6,-6,12,8,36,27,8,44,6,54],p [D,i,bS,cY,ef,cJ,bE,cH,eg,d9] [5,7,3,1,1,-3,-6,3,5,1],p [D,i,w,da,cJ,bE,cH,db,cK,ci] [2,11,3,3,-2,-4,1,1,6,7],p [D,i,w,da,cJ,bE,db,ch,eh,d9] [4,2,1,1,-2,-4,2,1,1,1]]
@[reducible] def c9:List FQ.C:=[p [cL,h,g,w,ej,i,o,f,e,b,dc,ek] [1,l,2071247923,5954292827,267,43199629,252550641,M,x,A,7171101552,-2879319238],p [cL,h,d,g,dd,i,o,f,e,b,em,en] [2,b6,14342203104,cy,5954295497,86399792,V,b2,b8,V,8387909209,b3]]
@[reducible] def c10:List FQ.C:=[p [cL,h,eo,w,b0,i,o,e,ep,b,dc,er,es] [1,l,697837531,12117520988,3930147955,322334588,531685600,x,M,A,7729371737,M,1718794578],p [c,h,d,g,dd,i,o,f,e,b,t,j,et] [2,b6,ct,cy,14342204706,86399792,V,b2,b8,V,bb,16775818418,b3],p [c,h,w,i,o,f,e,b,eu,t,ci,bw,ev] [2,b6,40592993038,14428602656,bF,b2,b8,bF,ct,bb,28684403886,38884110904,bv],p [c,h,d,w,b0,i,o,f,e,ew,b,t,ey] [1,l,bv,12412218582,bG,cz,U,M,x,b3,A,b1,bI],p [c,h,d,r,f,e,b,t,j,bx,ez,cj,bz] [2,b6,bF,bH,b2,b8,V,bb,bX,bY,cu,V,U],p [c,h,d,w,b0,i,o,f,e,b,t,ci,ck] [1,l,bv,12412218582,bG,cz,U,M,x,A,b1,bI,b3],p [c,h,d,g,r,f,e,b,t,j,ch,cj,bz] [2,b6,bF,bY,bH,b2,b8,V,bb,bX,cu,V,U],p [c,h,d,w,i,o,f,e,b,t,ck,co,bw] [1,l,bv,8779221115,cz,U,M,x,A,b1,b3,bI,bG],p [c,h,d,r,f,e,b,t,j,ch,ck,eB,bx] [1,l,bv,b5,M,x,A,b1,ce,3384421588,b3,U,cD],p [c,h,d,o,f,e,b,t,bd,j,ch,eC,dE] [1,l,cd,b5,M,x,A,b1,9371949964,8560708793,2965719564,5036967487,5080167383],p [c,h,d,w,i,o,f,e,b,t,bd,co,eD] [2,b6,ct,3026452362,5036967487,5455669511,b2,b8,V,bb,bG,cy,cA],p [c,h,d,g,r,f,e,b,t,j,de,cM,bz] [2,b6,bF,bY,bH,b2,b8,V,bb,bX,cu,V,U],p [c,h,d,w,i,o,f,e,b,t,bd,df,dg] [2,b6,9391635169,3026452362,5036967487,5455669511,b2,b8,V,bb,bG,cy,cA],p [c,h,d,g,r,f,e,b,t,b7,di,cN,co] [1,l,cd,cD,b5,M,x,A,b1,ce,b3,U,bI],p [c,h,d,g,r,f,e,b,t,b7,di,eE,de] [1,l,cd,cD,b5,M,x,A,b1,ce,b3,U,3384421588],p [c,h,d,b0,i,o,f,e,b,t,df,b7,ck] [1,l,bv,bG,cz,U,M,x,A,b1,bI,-12412218582,b3]]
@[reducible] def c11:List FQ.C:=[p [c,h,d,g,r,f,e,b,bA,t,cO,cj,bz] [2,b6,bF,bY,bH,b2,b8,19301327498,bX,bb,cu,V,U],p [c,h,d,g,i,o,f,e,b,t,bd,cO,j] [1,l,cd,cA,43199896,A,M,x,A,b1,b3,2879319772,8387909209],p [c,h,d,g,r,f,e,b,t,cO,b7,cN,bz] [2,b6,ct,bY,bH,b2,b8,V,bb,14342204706,bX,V,b3],p [c,h,d,g,i,o,f,e,b,t,bd,dj,j] [1,l,cd,cA,43199896,A,M,x,A,b1,b3,2879319772,8387909209],p [c,h,d,g,r,f,e,b,t,dg,eF,b7,cN] [1,l,bv,cD,b5,M,x,A,b1,b3,bI,ce,U],p [c,h,d,g,r,f,e,b,bA,t,bd,eG,eH] [1,l,7423652340,5246318499,b5,M,x,9650663749,ce,b1,U,3384421588,A],p [c,h,d,g,i,o,f,e,b,bA,t,bd,eI] [1,l,5731441546,2071247923,1482859782,1692210794,M,x,2881820573,2629269665,b1,2852122695,1439659886],p [c,d,r,f,b,j,y,z,bL,bg,bx,dk,bM] [3,bj,bc,I,bW,bk,bt,l,23028612507,B,ca,bf,b9],p [c,d,w,b0,i,o,f,b,y,z,bg,cp,bn] [3,cC,37236655746,10898992401,13004947431,bV,I,bW,bt,l,B,17112736170,bi],p [c,d,g,r,f,b,j,y,z,bg,bo,bn,dl] [3,cC,ca,bc,I,bW,bk,bt,l,B,cq,bi,bV],p [c,d,i,o,f,b,be,j,y,z,bg,bo,dm] [12,60302521698,16028886951,18541099095,1674808152,6843816456,bi,38612957712,40201682900,cc,1906602780,3530860866,28385835942],p [c,d,r,f,e,b,j,y,z,bL,bx,dk,bM] [3,bj,bc,I,B,J,bk,bt,l,23028612507,ca,bf,b9],p [c,d,w,b0,i,o,f,e,b,y,z,cp,bn] [3,cC,37236655746,10898992401,13004947431,bV,I,B,J,bt,l,17112736170,bi],p [c,d,g,o,f,e,b,j,y,z,bo,bn,dl] [3,cC,28115849892,bc,I,B,J,25682126379,bt,l,8897158692,bi,13004947431],p [c,d,i,o,f,e,b,be,j,y,z,bo,dm] [12,60302521698,16028886951,18541099095,1674808152,1906602780,3030610896,bi,38612957712,40201682900,cc,3530860866,28385835942]]
@[reducible] def c12:List FQ.C:=[p [c,h,d,b0,r,bh,b,bA,cP,dn,t,bd,cj,dp] [24,33831317568,196319566887,113011961798,5024424288,cx,122443296616,109669780777,cx,x,45204432,234298723056,27086098128,55282592792],p [c,h,d,g,r,e,bh,b,bA,cP,t,dj,cM,bz] [2,b6,15684708756,10928128524,bH,b8,b2,19859596882,18517090990,b2,bb,19207126458,1621640584,5102602873],p [c,h,d,b0,r,bh,b,bA,cP,dn,t,bd,cM,dp] [24,33831317568,196319566887,113011961798,5024424288,cx,122443296616,109669780777,cx,x,45204432,234298723056,27086098128,55282592792],p [c,d,w,b0,r,bh,b,bN,t,q,bp,dq,N,bO] [4,75735273396,152233791913,10438801709,837404048,399385819,2599039282,cc,3258479712,1193803644,44846860392,48244671312,11544057752,x],p [c,d,w,b0,r,e,b,bN,q,bp,dq,N,dr,cQ] [1,18825742777,33774234322,3146679255,b5,x,A,l,705760875,10006416977,11646717200,cb,7924145,bJ],p [c,h,d,w,cR,i,o,f,e,b,t,bq,q,ds] [5,bK,32670369898,15429272779,3985965091,17743341448,12419821984,697836730,794417825,1262754540,14351622296,3185137262,d3,cB],p [c,h,g,r,e,b,q,j,bU,W,N,dr,cl,cQ] [6,8457829392,5881123132,1256106072,953301390,1515305448,34253816181,38750025446,20177449593,68496331254,18527305524,12428144201,17638651600,I],p [c,h,r,e,b,q,j,bU,W,N,cS,dt,cl,eN] [4,cc,837404048,635534260,1010203632,21365596671,23872975920,9040790713,42723659270,12351537016,7795335873,2940561566,21514811317,b2],p [c,h,d,e,b,q,be,j,W,N,br,b4,bw,eO] [9,12686744088,44495382076,1429952085,2272958172,-3874653617,bZ,97144076709,82567047288,27790958286,628053057,1884159108,24172711844,2405876953],p [c,h,d,g,e,b,q,be,j,W,N,b4,eP,eQ] [3,4228914696,11109998132,3991743590,B,J,-2222000179,5201653082,bk,16356961416,b9,bc,I,2222000179],p [c,h,d,g,e,b,q,j,W,N,br,b4,eR,eS] [1,l,9962448352,9860435654,x,A,cr,10793786301,cw,cb,bJ,b5,bu,bZ],p [c,h,d,g,e,bh,b,q,be,j,W,br,b4,eT] [52,73301188064,287298394802,64595037168,8261945380,5721096974,13132647216,-1960928116,55302941524,504065917912,217191966928,768202509,10886252624,252486798728],p [c,h,b0,r,e,b,bP,q,be,j,bU,W,N,eU] [5,bK,13094389404,1046755060,794417825,1262754540,30631717521,3489183650,15604959107,3264457280,7363837267,69388786138,22417788570,697836730],p [c,d,g,i,o,f,e,b,ba,bq,q,j,dv,dw] [3,15781861829,1894764111,6608069175,2917142553,I,B,J,3571952638,2159489829,bl,7887808995,-1409639632,-4228914696],p [c,w,i,f,b,bP,ba,bq,bp,y,z,cK,dx,dy] [3,30277184340,9525211728,I,J,3939520995,1692210794,b9,bl,-9593770194,l,33074635306,B,18683982115],p [c,w,i,f,e,b,bP,ba,bq,bp,y,z,cK,dy] [3,30277184340,9525211728,I,B,J,3939520995,1692210794,b9,bl,-9593770194,l,33074635306,18683982115]]
@[reducible] def c13:List FQ.C:=[p [c,d,w,i,o,q,be,y,z,dx,eV,eW,bn,bO] [48,112577269296,409733664720,205161921696,215210770272,33496163040,20681145264,104518074848,22554211712,5066994506,1094276501,39557384832,156777145872,5604956107],p [c,d,w,cR,i,o,f,b,bq,q,y,z,bg,cT] [15,98011109694,46287818337,11957895273,53230024344,37259465952,2093510190,8554770570,9555411786,d1,d2,bK,2383253475,cv],p [c,d,w,cR,i,o,f,e,b,bq,q,y,z,cT] [15,98011109694,46287818337,11957895273,53230024344,37259465952,2093510190,2383253475,3788263620,9555411786,d1,d2,bK,cv],p [c,d,g,r,f,e,b,q,j,y,z,bL,eX,bM] [3,bj,ca,bc,I,B,J,bf,bk,44747603444,l,46814877738,bf,b9],p [c,w,b0,r,f,e,b,y,z,bL,dt,cl,cm,bM] [3,13792501206,18200574498,bc,I,B,J,bt,l,1515308211,bf,bf,26059226166,b9],p [c,d,g,i,o,f,e,b,q,j,y,z,cl,bn] [6,8719545021,12427487538,8897158692,cq,837404076,953301390,1515305448,bl,7219249905,11462882134,b6,bl,17194327401],p [c,d,f,e,b,ba,q,j,y,z,bo,cm,b4,bx] [3,17726623531,I,B,J,U,bV,bk,6263739960,l,cq,J,bc,16367008533],p [c,d,r,f,e,b,ba,q,j,y,z,bo,cm,dh] [3,17726623531,16367008533,I,B,J,U,bV,bk,6263739960,l,cq,J,15738955497],p [c,d,g,i,o,f,e,b,bN,ba,bq,q,j,dz] [3,15781861829,1894764111,6608069175,2917142553,I,B,J,2819275064,3571952638,2159489829,bl,7887808995,1409639632],p [c,d,g,i,o,f,e,b,bN,t,q,b7,bQ,ds] [5,35855507160,3185137262,14558204186,15604959246,697836730,794417825,1262754540,bK,21399813456,d3,-15429272779,d3,cB],p [c,h,d,g,r,e,b,q,bp,b7,bQ,N,W,cQ] [3,4228914696,bj,2182907000,bc,B,J,13763999825,18396306166,-45390886141,11670489635,9263652762,27522349096,209351019],p [c,d,g,i,o,f,e,b,q,bp,b7,bQ,dv,dw] [3,bj,7626206578,4448579346,b9,I,B,J,cs,cB,-20687812109,cs,-1409639632,-4228914696],p [c,d,g,i,o,f,e,b,q,b7,bQ,y,z,bn] [3,81588468,14770111854,4448579346,b9,I,B,J,bl,7887808995,bl,14287809152,l,cv],p [c,d,g,i,o,f,e,b,bN,q,bp,b7,bQ,dz] [3,bj,7626206578,4448579346,b9,I,B,J,2819275064,cs,cB,-20687812109,cs,1409639632]]
@[reducible] def c14:List FQ.C:=[p [c,h,r,bh,b,bR,bP,ba,q,j,bU,W,N,bO,eY] [32,45108423424,6699232384,3195086552,20792314256,79134783747,4375629925,93213366463,368325312288,296363980987,131087080134,363736886148,92352462016,1271068520,79134783747],p [c,h,r,bh,b,bC,bP,ba,be,j,W,N,bO,dA,eZ] [338,476457722416,70760642056,976331672,285162359396,271703515761,6770308999,13246675903,0xfe69c50c02,3169791831259,4317161525424,1499821200580,46197431276,271703515761,131087080134],p [c,h,d,b0,r,bh,b,bC,ba,be,j,W,N,dA,f0] [30,42289146960,90153802063,140833354317,6280530360,4187020380,17109541140,20835405687,5549461769,57621379374,141110030913,208231164880,67514405340,20835405687,4766506950],p [c,h,g,e,b,bR,q,j,W,N,cS,br,b4,f1,f2] [1,l,18274354450,x,A,bu,cr,15000745699,cw,cb,4206959398,bJ,b5,bu,bZ],p [c,h,g,e,b,bR,q,j,W,N,cS,br,b4,f3,f4] [1,l,18274354450,x,A,bu,cr,15000745699,cw,cb,4206959398,bJ,b5,bu,bZ],p [c,h,d,g,e,b,bC,t,q,j,br,b4,f5,f6,f7] [1,l,9962448352,9860435654,x,A,3593945851,8585448680,-4291782581,10793786301,bJ,b5,3593945851,6175768508,10231789530],p [c,h,d,g,e,b,bR,q,j,W,N,br,b4,f8,f9] [1,l,9962448352,9860435654,x,A,bu,cr,10793786301,cw,cb,bJ,b5,bu,bZ],p [c,d,g,r,f,b,bR,q,j,y,z,bL,bg,fa,bM] [3,bj,ca,bc,I,bW,bf,bf,bk,44747603444,l,46814877738,B,bf,b9],p [c,d,w,i,o,f,b,bC,q,y,z,bg,cV,cp,bw] [3,bj,77839054317,25880295174,26508348210,I,bW,bi,-12875347743,-28575622504,l,B,bi,42863431656,49525035630],p [c,d,w,i,o,f,b,bC,q,y,z,bg,cV,bx,cT] [15,107566521480,46287818337,43674612558,46814877738,2093510190,8554770570,21513307059,d1,d2,bK,2383253475,21513307059,9555411786,cv],p [c,d,r,f,b,bC,ba,q,j,y,z,cV,bo,cm,bO] [12,202048652329,2512212144,1198157457,7797117846,78685294923,46789019072,64065015768,112777354092,-70325752824,cc,78685294923,59679086856,165167707692,B]]
end _F652_4
private theorem _k72:FQ.allOk 1 _F652_4.c0=true:=by decide +kernel
private theorem _k73:FQ.allOk 2 _F652_4.c1=true:=by decide +kernel
private theorem _k74:FQ.allOk 3 _F652_4.c2=true:=by decide +kernel
private theorem _k75:FQ.allOk 4 _F652_4.c3=true:=by decide +kernel
private theorem _k76:FQ.allOk 5 _F652_4.c4=true:=by decide +kernel
private theorem _k77:FQ.allOk 6 _F652_4.c5=true:=by decide +kernel
private theorem _k78:FQ.allOk 7 _F652_4.c6=true:=by decide +kernel
private theorem _k79:FQ.allOk 8 _F652_4.c7=true:=by decide +kernel
private theorem _k80:FQ.allOk 9 _F652_4.c8=true:=by decide +kernel
private theorem _k81:FQ.allOk 11 _F652_4.c9=true:=by decide +kernel
private theorem _k82:FQ.allOk 12 _F652_4.c10=true:=by decide +kernel
private theorem _k83:FQ.allOk 12 _F652_4.c11=true:=by decide +kernel
private theorem _k84:FQ.allOk 13 _F652_4.c12=true:=by decide +kernel
private theorem _k85:FQ.allOk 13 _F652_4.c13=true:=by decide +kernel
private theorem _k86:FQ.allOk 14 _F652_4.c14=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE6463x227tr3:EvenRules53 512 ⟨10000003000,9790651988,-9398112841,3384421588,4291782581,-7171101552,-4544333489,0,1409638232,120,139567346,158883565,1883518,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·exact FQ.g11 _k81 0 h.q.hc h.q.hi h.q.hv.1 h.q.hs h.b0 h.so h.pay.pos h.pay.pole.1 un erz q2
  ·exact FQ.g12 _k82 0 h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 h.pay.floor un erz az q2
  ·exact FQ.g11 _k81 1 h.q.hc h.q.he.2 h.q.hi h.q.hK h.b0 h.so h.pay.pos h.pay.pole.1 un kz q2
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u0:=h.pay.pole.1;have u2:=h.pay.floor;have u3:=h.pay.pos;have u5:=h.q.he.2;have u6:=h.q.hv.1;have u7:=h.q.hv.2;have u8:=h.q.hc;have k0:=h.q.hi;have k7:=h.bi;have k8:=h.b0;have k9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q2|q2
  ·rcases h.vCases with q1|⟨q1,j1,y0,y7,m0,m1⟩
   ·rcases step53 k (0) with q0|q0
    ·rcases step53 i (0) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (-1) with q4|q4
      ·exact FQ.g12 _k82 1 u8 u5 k0 h.q.hK k8 k9 u3 u0 un hg q1 q4
      ·exact FQ.g12 _k82 2 u8 u6 k8 k9 u3 u0 un ue hg q0 q5 q4
     ·rcases step53 k (-1) with q4|q4
      ·exact FQ.g12 _k82 3 u8 u5 u6 u7 k8 k9 u3 u0 re un hg q4
      ·rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
       ·rcases splitMultiple53 hb0 (by decide) (0) with q6|q6
        ·exact FQ.g12 _k82 4 u8 u5 k7 u3 u0 un hg q1 q5 q4 q7 q6
        ·exact False.elim (FQ.f5 _k76 0 u6 u7 hw q0 q6)
       ·exact FQ.g12 _k82 5 u8 u5 u6 u7 k8 k9 u3 u0 un hg q0 q7
    ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·exact FQ.g12 _k82 6 u8 u5 k0 k7 u3 u0 un hg q1 q0 q5 q4
      ·exact False.elim (FQ.f5 _k76 1 u6 u7 hw q2 q4)
     ·rcases step53 k (1) with q4|q4
      ·rcases step53 w (3) with q7|q7
       ·rcases step53 i (0) with q6|q6
        ·exact FQ.g12 _k82 7 u8 u5 u6 k8 k9 u3 u0 un hg q5 q4 q6
        ·exact FQ.g12 _k82 8 u8 u5 k7 u3 u0 un hg q1 q0 q5 q7 q6
       ·rcases step53 r (3) with q6|q6
        ·exact FQ.g12 _k82 9 u8 u5 k9 u3 u0 un hg hw q1 q0 q7 q6
        ·exact FQ.g12 _k82 10 u8 u5 u6 k8 k9 u3 u0 un hg hw q4 q6
      ·rcases splitGap53 h.q.hp (by decide) (1) with q7|q7
       ·rcases splitMultiple53 hb0 (by decide) (0) with q6|q6
        ·exact FQ.g12 _k82 11 u8 u5 k0 k7 u3 u0 un hg q1 q4 q7 q6
        ·exact False.elim (FQ.f5 _k76 1 u6 u7 hw q2 q6)
       ·exact FQ.g12 _k82 12 u8 u5 u6 k8 k9 u3 u0 un hg hw q2 q7
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·rcases step53 w (-1) with q5|q5
     ·rcases step53 k (1) with q4|q4
      ·exact FQ.g12 _k82 13 u8 u5 k0 k7 u3 u0 un hg q1 y0 y7 q4
      ·exact FQ.g12 _k82 14 u8 u5 k0 k7 u3 u0 un hg q1 y0 q5 q4
     ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
      ·exact False.elim (FQ.f4 _k75 0 u5 y7 q0 q5 q4)
      ·exact FQ.g12 _k82 15 u8 u5 u7 k8 k9 u3 u0 un hg q2 q1 q4
    ·exact False.elim (FQ.f5 _k76 2 u7 hw q2 q1 q0)
  ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·exact FQ.g12 _k83 0 u8 u5 k0 k7 u3 u0 un uv hg q2 q1 q0
    ·exact FQ.g13 _k84 0 u8 u5 u7 k7 u2 un uv av rb hg hw q1 q0
   ·rcases step53 k (3) with q0|q0
    ·rcases h.vCases with q5|⟨q5,y3,o5,o0,t7,m3⟩
     ·exact FQ.g12 _k83 1 u8 u5 k0 k8 k9 u3 u0 un hg hw q2 q5
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·exact FQ.g12 _k83 2 u8 u5 k0 k7 u3 u0 un hg q2 q5 o0 q4
      ·exact False.elim (FQ.f5 _k76 3 u7 hw q0 q5 q4)
    ·rcases splitGap53 h.q.hp (by decide) (1) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·exact FQ.g13 _k84 1 u8 u5 k0 k7 u0 u2 un uv av hg q0 q5 q4
      ·exact FQ.g13 _k84 2 u8 u5 u7 k7 u2 un uv av rb hg hw q5 q4
     ·rcases step53 k (4) with q4|q4
      ·rcases h.vCases with q7|⟨q7,y1,o8,o2,t6,w3⟩
       ·exact FQ.g12 _k83 3 u8 u5 k0 k8 k9 u3 u0 un hg hw q0 q7
       ·exact FQ.g12 _k83 4 u8 u5 k0 k7 u3 u0 un hg q5 q4 q7 o2
      ·rcases splitGap53 h.q.hp (by decide) (2) with q7|q7
       ·exact FQ.g12 _k83 5 u8 u5 k0 k7 u3 u0 un uv hg hw q4 q7
       ·exact FQ.g12 _k83 6 u8 u5 k0 k8 k9 u3 u0 un uv hg hw q7
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u0:=h.pay.pole.1;have u2:=h.pay.floor;have u3:=h.pay.pos;have u5:=h.q.he.2;have u6:=h.q.hv.1;have u7:=h.q.hv.2;have u8:=h.q.hc;have k0:=h.q.hi;have k2:=h.q.ha;have k7:=h.bi;have k8:=h.b0;have k9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q2|⟨q2,y2,o3,t5,w8,m2⟩
  ·rcases splitGap53 h.q.hp (by decide) (170) with q1|q1
   ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
    ·exact False.elim (FQ.f9 _k80 0 u5 u6 u7 k2 k8 k9 hg high.eq q1 q0)
    ·rcases h.mains60 high.toHigh53 with ⟨q5,y3⟩|⟨q5,y3,o5,o0⟩|⟨q5,y3,o5,o0⟩|⟨q5,y3,o5,o0,t7⟩|⟨q5,y3,o5,o0,t7⟩
     ·rcases h.cash67 with q4|⟨q4,y5⟩
      ·exact False.elim (FQ.f1 _k72 0 q5 q4)
      ·exact FQ.g13 _k84 3 u5 u6 u7 k7 u2 un cm hg high.eq high.w2 q1 q0 y5
     ·exact FQ.g13 _k84 4 u5 u6 u7 k7 u0 un cm high.eq high.w2 q1 q0 y3 o0
     ·exact False.elim (FQ.f6 _k77 0 u5 k2 hg lm q2 q1 y3)
     ·exact False.elim (FQ.f7 _k78 0 u6 u7 hg ie lm high.eq q1 y3)
     ·exact False.elim (FQ.f7 _k78 0 u6 u7 hg ie lm high.eq q1 y3)
   ·rcases h.bucket hg with q0|⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
     ·exact FQ.g13 _k84 5 u8 u5 u6 k2 k8 k9 u3 u0 un hg la high.eq q5
     ·rcases h.mains60 high.toHigh53 with ⟨q4,y5⟩|⟨q4,y5,o6,o1⟩|⟨q4,y5,o6,o1⟩|⟨q4,y5,o6,o1,w1⟩|⟨q4,y5,o6,o1,w1⟩
      ·rcases h.cash67 with q7|⟨q7,y1⟩
       ·exact False.elim (FQ.f1 _k72 0 q4 q7)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·exact FQ.g14 _k86 0 u8 k7 u2 un ay ie lm high.eq q2 q1 q0 q5 y1 q6
        ·rcases splitGap53 h.modT (by decide) (173) with q3|q3
         ·exact FQ.g14 _k86 1 u8 k7 u2 un ya ie lm high.w5 q2 q0 q5 y1 q6 q3
         ·exact FQ.g14 _k86 2 u8 u5 u7 k7 u2 un ya lm high.w5 q2 q0 q5 q6 q3
      ·exact FQ.g13 _k84 6 u8 k0 k7 u0 un high.eq q2 q1 q0 q5 y5 o6 o1
      ·rcases h.highCash64 high.toHigh53 with ⟨q7,y1⟩|q7|⟨q7,y1,o8,o2⟩|⟨q7,y1,o8,o2⟩
       ·exact False.elim (FQ.f1 _k72 1 q4 q7)
       ·exact False.elim (FQ.f7 _k78 1 k0 high.eq q2 q1 q0 y5 o6 q7)
       ·exact FQ.g13 _k84 7 u8 k7 u0 un high.eq q2 q1 q0 q5 y5 y1 o8 o2
       ·rcases step53 b (0) with q6|q6
        ·rcases step53 i (0) with q3|q3
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (69) with q8|q8
          ·rcases step53 r (418) with q9|q9
           ·rcases splitGap53 h.q.hp (by decide) (208) with j0|j0
            ·rcases step53 p (692) with j4|j4
             ·exact False.elim (FQ.f9 _k80 1 u5 high.eq high.w5 q2 q0 q5 o2 q3 j0 j4)
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (67) with j2|j2
              ·rcases splitGap53 h.q.hp (by decide) (207) with j5|j5
               ·rcases step53 p (718) with j6|j6
                ·exact False.elim (FQ.f9 _k80 2 u5 high.eq high.w5 q2 q0 q5 o2 q3 j5 j6)
                ·rcases step53 a (132) with j7|j7
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (65) with j9|j9
                  ·rcases splitGap53 h.q.hp (by decide) (206) with y4|y4
                   ·rcases step53 p (744) with y6|y6
                    ·exact False.elim (FQ.f9 _k80 3 u5 high.eq high.w5 q2 q0 q5 o2 q3 y4 y6)
                    ·rcases step53 a (128) with y8|y8
                     ·exact FQ.g13 _k84 8 u8 u5 u0 un high.eq high.w5 q2 q0 q5 o2 q6 q3 y8
                     ·exact FQ.g13 _k84 9 u8 u5 k0 u0 un high.eq high.w5 q2 q0 q5 q6 y6 y8
                   ·exact FQ.g14 _k86 3 u8 k0 u0 un ay high.eq q2 q0 q5 y5 o2 q6 j9 y4
                  ·rcases step53 r (414) with y4|y4
                   ·exact False.elim (FQ.f8 _k79 0 ya hg high.eq high.w5 q2 y5 q3 j9 y4)
                   ·exact FQ.g13 _k84 10 u8 u5 k0 u0 un high.eq q2 q0 q5 o2 q6 j7 y4
                 ·exact False.elim (FQ.f6 _k77 1 u5 hg high.eq high.w5 q3 j5 j7)
               ·exact FQ.g14 _k86 4 u8 k0 u0 un ay high.eq q2 q0 q5 y5 o2 q6 j2 j5
              ·rcases step53 k (441) with j5|j5
               ·exact False.elim (FQ.f9 _k80 4 ya high.eq high.w5 q2 q0 q5 y5 q3 j2 j5)
               ·rcases step53 p (696) with j6|j6
                ·exact False.elim (FQ.f9 _k80 5 u5 high.eq high.w5 q2 q0 o2 q3 j0 j5 j6)
                ·rcases step53 w (743) with j7|j7
                 ·exact FQ.g14 _k86 5 u8 u5 k0 u0 un ya hg high.eq q2 o2 q6 j2 j5 j7
                 ·exact False.elim (FQ.f5 _k76 4 u5 high.w5 q0 q3 j0 j7)
            ·exact False.elim (FQ.f4 _k75 1 k0 q2 y5 q9 j0)
           ·exact FQ.g14 _k86 6 u8 u5 k0 u0 un ay high.eq q2 q0 q5 o2 q6 q8 q9
          ·rcases step53 k (442) with q9|q9
           ·exact False.elim (FQ.f9 _k80 6 ya high.eq high.w5 q2 q0 q5 y5 q3 q8 q9)
           ·exact FQ.g13 _k84 11 u8 u5 k0 u0 u2 un high.eq high.w5 q2 q0 o2 q6 q9
         ·exact False.elim (FQ.f3 _k74 0 u5 q2 y5 q3)
        ·exact False.elim (FQ.f4 _k75 2 u5 k7 q2 y5 q6)
      ·exact FQ.g13 _k84 12 u8 u7 k7 u0 un ie high.eq high.w5 q2 q1 q0 q5 o1
      ·exact FQ.g13 _k84 12 u8 u7 k7 u0 un ie high.eq high.w5 q2 q1 q0 q5 o1
    ·exact FQ.g13 _k84 13 u5 k0 k8 k9 u3 u0 un lm la high.eq q2 q0 j3
    ·rcases step53 r (1024) with q5|q5
     ·rcases h.mains60 high.toHigh53 with ⟨q4,y5⟩|⟨q4,y5,o6,o1⟩|⟨q4,y5,o6,o1⟩|⟨q4,y5,o6,o1,w1⟩|⟨q4,y5,o6,o1,w1⟩
      ·rcases splitGap53 h.q.hp (by decide) (511) with q7|q7
       ·exact False.elim (FQ.f6 _k77 2 u5 u6 u7 k2 lm q0 q7)
       ·exact FQ.g13 _k84 14 u6 k8 u3 un ie lm la high.w2 q0 j3 q5 q4 q7
      ·rcases splitGap53 h.q.hp (by decide) (511) with q7|q7
       ·exact False.elim (FQ.f6 _k77 2 u5 u6 u7 k2 lm q0 q7)
       ·exact FQ.g13 _k84 15 u6 k8 u3 u0 un ie lm la high.w2 q0 j3 q5 q7
      ·rcases splitGap53 h.q.hp (by decide) (511) with q7|q7
       ·exact False.elim (FQ.f7 _k78 2 u5 k2 lm high.eq high.w2 q0 y5 q7)
       ·exact False.elim (FQ.f4 _k75 3 k0 q2 q5 y5 q7)
      ·exact False.elim (FQ.f7 _k78 3 u6 u7 ie lm high.eq q0 q5 y5)
      ·exact False.elim (FQ.f7 _k78 3 u6 u7 ie lm high.eq q0 q5 y5)
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,y5⟩|q4|⟨q4,y5,o6,o1⟩|⟨q4,y5,o6,o1⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
       ·rcases splitGap53 h.q.hp (by decide) (512) with q6|q6
        ·exact False.elim (FQ.f8 _k79 1 u5 u6 u7 av lm q0 q4 q7 q6)
        ·rcases h.cash67 with q3|⟨q3,y9⟩
         ·exact False.elim (FQ.f1 _k72 0 q4 q3)
         ·exact FQ.g13 _k85 0 u5 u6 k8 k9 high.eq high.w5 q0 j3 q4 y5 q7 q6 y9
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (7) with q3|q3
         ·exact FQ.g13 _k85 1 u5 u6 k2 k8 k9 u3 un la high.eq q0 j3 q7 q3
         ·exact FQ.g14 _k86 7 u5 k0 k7 u3 un ay high.eq q2 q0 j3 q5 q7 q6 q3
        ·rcases step53 k (1024) with q3|q3
         ·rcases step53 i (0) with q8|q8
          ·exact FQ.g14 _k86 8 u5 u6 k8 k9 u3 un ya high.eq q0 j3 q7 q6 q3 q8
          ·rcases step53 w (2049) with q9|q9
           ·rcases splitMultiple53 hb0 (by decide) (7) with j0|j0
            ·exact FQ.g14 _k86 9 u5 u6 k8 k9 u3 un ya high.eq q0 j3 q7 q6 q8 j0
            ·exact FQ.g12 _k83 7 u5 k7 u3 un q2 q0 j3 q5 q7 q8 q9 j0
           ·rcases step53 k (1023) with j0|j0
            ·exact False.elim (FQ.f5 _k76 5 u6 u7 k8 k9 q9 j0)
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j4|j4
             ·exact False.elim (FQ.f8 _k79 2 u6 u7 ay ie lm high.eq q0 q9 j4)
             ·rcases splitGap53 h.q.hp (by decide) (512) with j2|j2
              ·exact False.elim (FQ.f7 _k78 4 u5 u6 u7 ya lm q0 j4 j2)
              ·exact FQ.g12 _k83 8 u5 u6 u7 k8 k9 u3 un q0 j3 q7 q3 j2
         ·rcases splitGap53 h.q.hp (by decide) (512) with q8|q8
          ·rcases h.cash67 with q9|⟨q9,t1⟩
           ·exact False.elim (FQ.f1 _k72 0 q4 q9)
           ·exact FQ.g14 _k86 10 u5 k7 u3 un ya lm high.eq q2 q0 j3 q6 q3 q8 t1
          ·rcases step53 w (2050) with q9|q9
           ·exact FQ.g12 _k83 9 u5 k0 k7 u3 un q2 q0 j3 q7 q3 q8 q9
           ·exact FQ.g12 _k83 10 u5 k8 k9 u3 un high.w5 q2 q0 j3 q7 q3 q9
      ·rcases splitMultiple53 hb0 (by decide) (7) with q7|q7
       ·exact FQ.g13 _k85 2 u5 u6 k2 k8 k9 u3 u0 un la high.eq q0 j3 q7
       ·exact FQ.g13 _k85 3 u5 k0 k7 u3 u0 un high.eq q2 q0 j3 q5 q4 q7
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·exact False.elim (FQ.f2 _k73 0 ay y5 q7)
       ·rcases splitGap53 h.q.hp (by decide) (512) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (7) with q3|q3
         ·exact False.elim (FQ.f9 _k80 7 u5 u6 u7 k8 k9 high.eq q0 y5 q6 q3)
         ·exact FQ.g13 _k85 4 u6 u7 k7 u3 u0 un q0 j3 q5 y5 o6 q6 q3
        ·exact FQ.g13 _k85 5 u5 k0 k8 k9 u3 u0 un high.eq q2 q0 j3 o6 q6
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·exact False.elim (FQ.f2 _k73 0 ay y5 q7)
       ·rcases step53 k (1024) with q6|q6
        ·rcases step53 i (0) with q3|q3
         ·exact False.elim (FQ.f9 _k80 8 u5 u6 k8 k9 high.eq q0 y5 o6 q6 q3)
         ·rcases step53 w (2049) with q8|q8
          ·rcases splitMultiple53 hb0 (by decide) (7) with q9|q9
           ·exact False.elim (FQ.f9 _k80 9 u5 u6 k8 k9 high.eq q0 o6 q3 q8 q9)
           ·exact FQ.g12 _k83 11 u5 k7 u3 u0 un q2 q0 j3 q5 q3 q8 q9
          ·rcases step53 k (1023) with q9|q9
           ·exact False.elim (FQ.f5 _k76 5 u6 u7 k8 k9 q8 q9)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j0|j0
            ·exact False.elim (FQ.f8 _k79 2 u6 u7 ay ie lm high.eq q0 q8 j0)
            ·rcases splitGap53 h.q.hp (by decide) (512) with j4|j4
             ·exact False.elim (FQ.f7 _k78 4 u5 u6 u7 ya lm q0 j0 j4)
             ·exact FQ.g12 _k83 12 u5 u6 u7 k8 k9 u3 u0 un q0 j3 q6 j4
        ·rcases splitGap53 h.q.hp (by decide) (512) with q3|q3
         ·rcases step53 b (0) with q8|q8
          ·rcases step53 i (0) with q9|q9
           ·exact False.elim (FQ.f5 _k76 6 u5 lm q0 y5 q3 q9)
           ·exact FQ.g13 _k85 6 u5 u3 u0 un lm high.eq q2 q0 j3 q6 q3 q8 q9
          ·exact FQ.g13 _k85 7 u5 k7 u3 u0 un lm high.eq q2 q0 j3 q6 q3 q8
         ·rcases step53 w (2050) with q8|q8
          ·exact FQ.g12 _k83 13 u5 k0 k9 u3 u0 un q2 q0 j3 q6 q3 q8
          ·exact FQ.g12 _k83 14 u5 k8 k9 u3 u0 un high.w5 q2 q0 j3 q6 q8
    ·exact FQ.g13 _k85 8 u5 k0 k8 k9 u3 u0 un cm lm la high.eq q2 j3
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·exact FQ.g13 _k85 9 u5 k0 k8 k9 u3 u0 un cm hg high.eq q2 y2 q1
   ·rcases h.bucket hg with q0|⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q5,y3⟩|⟨q5,y3,o5,o0⟩|⟨q5,y3,o5,o0⟩|⟨q5,y3,o5,o0,t7⟩|⟨q5,y3,o5,o0,t7⟩
     ·exact False.elim (FQ.f1 _k72 1 w8 q5)
     ·exact FQ.g13 _k85 10 u8 u5 k0 k7 u0 un high.eq high.w2 q2 y2 q1 q0 o0
     ·exact False.elim (FQ.f6 _k77 3 u5 k0 high.w2 q2 y2 o5)
     ·exact False.elim (FQ.f6 _k77 4 ie high.w2 q2 y2 y3)
     ·exact False.elim (FQ.f6 _k77 4 ie high.w2 q2 y2 y3)
    ·exact FQ.g13 _k85 11 u5 k0 k8 k9 u3 u0 un high.eq high.w2 q2 y2 q0 j3
    ·rcases splitGap53 h.q.hp (by decide) (512) with q5|q5
     ·exact False.elim (FQ.f7 _k78 5 u5 u7 high.eq high.w2 q2 y2 q0 q5)
     ·exact FQ.g13 _k85 12 u5 k0 k8 k9 u3 u0 un high.eq q2 y2 q0 j3 q5
    ·exact FQ.g13 _k85 13 u5 k0 k8 k9 u3 u0 un cm high.eq high.w2 q2 y2 j3
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE6463x227tr3
section ProofsLocalPay71PriceProofE6463x300p0r1
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F652_5
open ProximityPrize.SubmissionBinaryLower.FQ.S
def fq:=a (a (a (a (a (a (a (a (m 20000003000 (s v0 v1)) (m 3000 v1)) (m (-19999997000) v2)) (m 4257456668 v3)) (m 10844002953 (s v4 v5))) (m 20000000000 v6)) (m (-9489103300) (s v7 v5))) (m 732008685 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 3876747379 v11)
def fr:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)
def fs:=m 128 (a (k 2) z1)
def ft:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def fu:=m 2 (a (s v3 v4) v7)
def fv:=s (a (m 3 v6) v2) (m 2 v0)
def fw:=s v4 v6
def fx:=s v8 v9
def fy:=s (a fr (m 15 v6)) (m 42 v0)
def fz:=s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)
def fA:=s v1 v2
def fB:=a z0 z1
def fC:=m 2 (a (k 42) z1)
def bs:=L (k 2) v0
def cl:=L v0 z0
def dT:=E v0 z1
def U:=L v1 z0
def eG:=L (s v0 (m 2 v1)) (m 4 z0)
def cV:=L v0 (a z1 (s v0 v1))
def eV:=L (s v0 v1) (m 2 z0)
def f1:=L (a (k 31) z1) v0
def fb:=L (s v0 v1) (m 2 (k 15))
def N:=L v0 z1
def cZ:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def d8:=L fB v2
def f:=L z0 v0
def bT:=L (k 2) (s (a (m 3 v1) v2) (m 2 v0))
def I:=L v2 z0
def dB:=L v3 (k 102)
def dC:=L (m 2 (a (k 50) z1)) (s v3 v1)
def dG:=L v1 v2
def dO:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def dS:=L v3 z0
def dU:=L fB v1
def dW:=L v3 (k 104)
def e1:=L (m 2 (a (k 51) z1)) (s v3 v1)
def bH:=E v1 (s (a (m 2 v2) v3) v4)
def eb:=L fC (s v4 v0)
def bI:=E v2 (k 128)
def cQ:=L v3 z1
def ew:=L (s (a (a (s (m 2 v4) v1) z1) v0) v3) z0
def cR:=E v0 (s (a (m 2 v1) v2) v3)
def cf:=E v1 (k 128)
def ey:=L fs (m 2 (a (s v4 v3) v0))
def ez:=L v4 (k 109)
def eA:=L v2 (k 20)
def eB:=L (a (k 96) z1) v3
def cS:=L (k 128) v1
def cT:=E v2 (s (a (m 2 v1) v3) v4)
def eC:=L (k 3) v3
def eD:=L (s v4 v0) (m 2 (k 43))
def eE:=L (a (k 85) z1) v5
def eF:=L (m 2 (a (s v5 v4) v2)) (m 128 (k 2))
def eH:=L (m 5 v2) (a (a (s (a (m 4 v1) (m 4 v4)) (m 2 v0)) (m 5 v5)) (k 2))
def eI:=L (s v4 v0) (m 2 (k 51))
def eJ:=L (a (k 31) z1) v3
def cg:=L v5 z0
def ba:=L z0 v1
def cU:=L (k 128) v2
def eK:=G (m 2 (s (m 3 v3) (m 2 v2))) (a (m 3 (s v1 v4)) v0)
def eL:=E v5 (s (a (m 2 v2) v1) v3)
def eM:=L v5 (s (a (m 2 v3) v4) (m 4 v6))
def eN:=L (s v3 v0) (m 2 (k 42))
def eO:=L (k 2) (s (a (m 3 v0) v6) (m 2 v4))
def bw:=L (a v1 v0) z1
def eP:=L (a v1 v0) v3
def eQ:=G (m 2 (s (m 3 v4) (m 2 v2))) (a (m 3 (s v5 v1)) v3)
def eR:=E v6 (s (a (m 2 v2) v5) v4)
def eS:=L (s v4 v3) (m 2 (k 42))
def eT:=L (s (a (a (s (m 2 v4) v6) z1) v3) v5) z0
def ch:=L (a v1 v0) v2
def ci:=L (m 5 v3) (a (a (s (a (m 4 v4) (m 4 v5)) (m 2 v2)) (m 5 v1)) (k 2))
def eU:=L fC (s v5 v2)
def bm:=E v4 (k 128)
def cW:=L v6 (k 85)
def bJ:=L fs (m 2 (a (s v6 v5) v3))
def cX:=L (m 2 (a (k 43) z1)) (s v5 v2)
def eW:=L v6 (k 86)
def eX:=L v1 (s (a (m 2 v4) v0) (m 4 v5))
def bK:=L fC fw
def eY:=L (k 2) (s (a (m 3 v6) v5) (m 2 v0))
def eZ:=L (s (a (a (s (m 2 v4) v1) z1) v6) v3) (s (a (m 3 v6) v5) (m 2 v0))
def f0:=L (m 5 v0) (a (a (s (a (m 4 v1) (m 4 v2)) (m 2 v3)) (m 5 v4)) (k 2))
def f2:=L fs (m 2 (a (s v5 v2) v0))
def f3:=L (k 2) (s (a (m 3 v3) v6) (m 2 v4))
def f4:=L v6 z0
def f5:=L v5 (k 109)
def f6:=L (m 2 (a (k 48) z1)) (s v2 v3)
def f7:=L v4 z0
def q:=L z0 v2
def f8:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def f9:=L (k 128) v5
def fa:=L (a v6 z1) v4
def fc:=E v4 (s (a (m 2 v5) v7) v6)
def fd:=L (k 2) v7
def fe:=L (m 2 (a (s v3 v6) v4)) (m 128 z1)
def bn:=L fA v1
def bL:=L (k 128) v3
def bM:=E v4 (s (a (m 2 v3) v1) v5)
def bN:=L (m 5 v4) (a (a (s (a (m 4 v3) (m 4 v5)) (m 2 v0)) (m 5 v6)) (k 2))
def bO:=L (k 2) (s (a (m 3 v0) v7) (m 2 v6))
def bc:=L v7 z0
def ff:=L (m 2 (a (k 9) z1)) fA
def fg:=L v5 (k 96)
def fh:=L (m 5 v1) (a (a (s (a (m 4 v2) (m 4 v4)) (m 2 v0)) (m 5 v5)) (k 2))
def fi:=L fs (m 2 (a (s v6 v4) v1))
def fj:=L (k 2) (s (a (m 3 v0) v7) (m 2 v5))
def fk:=L (a (k 20) z1) v3
def fl:=L v6 (k 108)
def cY:=L (m 2 (a (k 13) z1)) fA
def fm:=L v5 (k 100)
def fo:=L (m 2 (a (k 14) z1)) fA
def fp:=L (s v5 v0) (m 2 (k 50))
def cm:=L (m 2 (a (k 17) z1)) fA
def d0:=L (s v5 v0) (m 2 (k 52))
def d1:=L fs (m 2 (a (s v5 v4) v1))
def d2:=L (k 2) (s (a (m 3 v6) v7) (m 2 v0))
def bg:=L (m 2 (a (k 52) z1)) fw
def d3:=L v3 (k 38)
def d4:=L v5 (k 111)
def d5:=L (a (a (s (s (s (m 8 v0) (m 4 v1)) (k 34)) (m 31 v2)) v3) v4) v5
def d6:=E v1 (s (a (m 2 v6) v3) v7)
def d7:=L (m 5 v1) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v2)) (k 2))
def d9:=E v6 (k 128)
def da:=L fs (m 2 (a (s v0 v7) v1))
def db:=L v5 (k 141)
def dc:=L fB v4
def dd:=L (a (k 188) z1) v1
def cn:=L (a v2 v1) z1
def co:=L z0 v3
def bt:=L z0 v4
def de:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def df:=L (k 128) v7
def dg:=E v6 (s (a (m 2 v7) v3) v8)
def dh:=L (s v8 v0) (m 2 (k 42))
def di:=L (m 2 (a (s v5 v8) v6)) (m 128 (k 2))
def dj:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def dk:=L (k 128) v6
def dl:=E v5 (s (a (m 2 v6) v7) v8)
def dm:=L (k 3) v7
def dn:=L (s v8 v0) (m 2 (k 43))
def dp:=L (m 2 (a (s v4 v8) v5)) (m 128 (k 2))
def dq:=L v1 (a z1 fA)
def bU:=E v3 (s (a (m 2 v4) v1) v5)
def dr:=L (k 2) (s (a (m 3 v7) v8) (m 2 v0))
def bV:=L v8 z0
def cp:=L v6 (k 109)
def ds:=L fA (m 2 (k 9))
def dt:=L (m 2 (a (k 47) z1)) (s v5 v7)
def du:=L (m 5 v0) (a (a (s (a (m 4 v1) (m 4 v3)) (m 2 v4)) (m 5 v5)) (k 2))
def dv:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v6) (m 4 v0)) v2) v4)) (m 15 v4)) (m 42 v5)) (k 21)) (m 15 v2)) (m 20 (s (a (m 3 v4) v7) (m 2 v5)))) (m 2 v8)
def dw:=L fs (m 2 (a (s v6 v3) v0))
def dx:=L (k 2) (s (a (m 3 v4) v7) (m 2 v5))
def dy:=L v8 (k 208)
def cq:=L (m 5 v3) (a (a (s (a (m 4 v4) (m 4 v5)) (m 2 v0)) (m 5 v6)) (k 2))
def cr:=L fs (m 2 (a (s v7 v5) v3))
def cs:=L (k 2) (s (a (m 3 v0) v8) (m 2 v6))
def dz:=L v7 (k 109)
def dA:=L v7 (k 110)
def b5:=T (a (a fq (m 586261469 v12)) (m 200 v10)) z0
def b:=L z0 v11
def j:=L z0 v6
def b2:=L (a v0 v2) z1
def e:=L v1 v0
def w:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def r:=L z0 v12
def bB:=L (a v2 (m 3 v5)) v8
def o:=L v8 (a z1 fx)
def ct:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bb:=E (a (s v3 v4) v7) z0
def bW:=L (k 2) v10
def cu:=L (s v10 (m 2 v5)) (m 4 z0)
def W:=L z0 v5
def x:=L z0 fx
def bh:=L (m 4 fB) (s v10 (m 2 v5))
def cv:=L v3 (n z1)
def cw:=L (a (n z1) z1) v3
def g:=L z0 v10
def h:=L (m 2 v5) v10
def cx:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dD:=L v3 (s v8 (m 2 v7))
def dE:=E v2 z1
def dF:=E v8 z1
def dH:=L (k 2) v4
def dI:=L (a (s v8 (m 2 v7)) z1) v3
def dJ:=L (a v4 (m 2 v7)) (m 2 v8)
def b0:=L (a (a fz v8) v6) v12
def bC:=L v5 z1
def dK:=L (s (m 5 fz) (m 40 v4)) (m 3 (a (a v12 (m 8 v10)) (m 4 v5)))
def dL:=L (s (m 2 v7) (m 2 v0)) v8
def dM:=L (k 128) fu
def cy:=L v5 (a v3 v0)
def dN:=L z0 (a (a v3 v7) v0)
def dP:=L fu (n (k 128))
def c:=T (a (a (a (a fq (m 20000000120 v6)) (m 586261469 v12)) (m 200 v10)) (m 200 v13)) z0
def dQ:=L (m 2 v5) (a v4 v0)
def b3:=L (k 128) v13
def l:=L (a v0 v2) v6
def dR:=L v7 (a v4 v0)
def cz:=L v6 z1
def bD:=L z0 v8
def bX:=L (s v13 (k 128)) v11
def d:=E v7 (s (a (m 2 v13) v8) v4)
def bu:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cA:=L fw (m 2 (k 42))
def D:=L fs fu
def b9:=L (s (a (a (s fr (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v12
def cB:=L (s (s (s fy (k 31)) (m 15 v8)) (m 20 ft)) (m 2 v12)
def cC:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def J:=L fu (m 128 (k 2))
def cD:=L v4 (k 102)
def i:=E v13 (k 128)
def bY:=L (a (k 102) z1) v4
def bZ:=L fw (m 2 (k 51))
def cE:=L (m 2 (a (k 51) z1)) fw
def cF:=L v7 (k 154)
def ca:=L (a (k 154) z1) v7
def bi:=G (m 2 (s (m 3 v4) (m 2 v13))) (a (m 3 (s v8 v0)) v6)
def b6:=L (m 5 v7) (a (a (s (a (m 4 v13) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def bj:=L z1 v5
def cb:=L (k 3) v8
def dV:=L fw (m 2 (k 43))
def cG:=L v3 (k 77)
def bE:=L (a v2 v5) z1
def cH:=L (a (s fr (m 18 v10)) (m 10 v5)) v12
def cI:=L (a (k 77) z1) v3
def cJ:=L fx (m 2 z1)
def cc:=L (a (k 85) z1) v3
def cK:=L fx v8
def dX:=L (m 2 (a z1 z1)) fx
def dY:=L fw (m 2 (k 52))
def dZ:=L (a (k 86) z1) v3
def e0:=L (m 2 (a (k 43) z1)) fw
def bF:=L v8 z1
def e2:=L v12 (k 399)
def cd:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def e3:=L (a (k 399) z1) v12
def bG:=L (k 2) v8
def bk:=L (m 2 fB) fx
def e4:=L (m 128 (a z1 z1)) fu
def cL:=L (s (s (s fy (k 21)) (m 15 v8)) (m 20 ft)) (m 2 v12)
def ce:=L fv ft
def bl:=L (k 2) fv
def cM:=L (s (s (a fr (m 35 v6)) (k 25)) (m 21 v0)) v12
def e5:=L ft fv
def b7:=L (s (s (s fy (k 21)) (m 15 v8)) (m 20 fv)) (m 2 v12)
def e6:=L v3 (k 108)
def e7:=L fw (m 2 (k 47))
def cN:=L (a (k 108) z1) v3
def e8:=L fw (m 2 (k 48))
def e9:=L (a (k 20) z1) v8
def ea:=L fx (m 2 (k 13))
def cO:=L (a (k 109) z1) v3
def bv:=L fB v6
def ec:=L fw (m 2 (k 50))
def ed:=L (m 2 (a (k 13) z1)) fx
def ee:=L (a (k 100) z1) v4
def ef:=L v8 (k 31)
def eg:=L fx (m 2 (k 17))
def eh:=L (a (k 104) z1) v4
def ei:=L fx (m 2 (k 18))
def ej:=L v8 (k 38)
def ek:=L (m 2 (a (k 18) z1)) fx
def el:=L (a (k 111) z1) v3
def em:=L (a (k 110) z1) v3
def cP:=L (a (k 38) z1) v8
def en:=L v12 (k 141)
def eo:=L v7 (k 188)
def ep:=L (a (k 141) z1) v12
def er:=E v13 (m 2 (k 128))
def es:=E v11 v13
def et:=E v13 (m 3 (k 128))
def eu:=L (m 2 v13) (m 3 v11)
def ev:=L (m 4 (k 128)) v11
def t:Int:=109118117
def y:Int:=2818917023
def z:Int:=40000000000
def A:Int:=1464017370
def B:Int:=7753494758
def M:Int:=586261469
def V:Int:=732008685
def b1:Int:=1172522938
def b4:Int:=3876747379
def b8:Int:=1464017570
def bd:Int:=120000000000
def be:Int:=15506989516
def bf:Int:=23260484274
def bo:Int:=1758784407
def bp:Int:=327354351
def bq:Int:=39999994000
def br:Int:=4392052110
def bx:Int:=15982686048
def bz:Int:=80000000000
def bA:Int:=8456751069
def bP:Int:=13746559968
def bQ:Int:=20000000000
def bR:Int:=2345045876
def bS:Int:=2928034740
def cj:Int:=125337615752
def ck:Int:=200000000000
@[reducible] def c0:List FQ.C:=[p [bs,cl] [1,1],p [cl,bs] [1,1],p [bs,dT] [1,1]]
@[reducible] def c1:List FQ.C:=[p [bs,U,eG] [1,2,1],p [cV,bs,eV] [1,1,1],p [cV,f1,fb] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [N,cZ,U,d8] [3,1,1,2],p [f,bT,I,U] [2,1,1,3]]
@[reducible] def c3:List FQ.C:=[p [f,bT,I,dB,dC] [2,1,1,3,3],p [N,dG,dO,dS,dU] [3,2,1,1,2],p [f,bT,I,dW,e1] [2,1,1,3,3]]
@[reducible] def c4:List FQ.C:=[p [f,bH,eb,bI,cQ,ew] [4,1,3,2,2,1],p [cR,cf,ey,ez,eA,eB] [2,4,1,2,2,4]]
@[reducible] def c5:List FQ.C:=[p [N,cS,cT,eC,eD,eE,eF] [4,4,-2,2,4,2,1],p [N,cS,cT,eH,eI,eJ,cg] [7,6,-5,1,9,5,5]]
@[reducible] def c6:List FQ.C:=[p [N,ba,cU,eK,eL,eM,eN,eO] [80,24,34,7,-3,3,51,12],p [f,bw,cU,eP,eQ,eR,eS,eT] [6,4,2,2,2,3,3,3],p [f,bw,ch,ci,eU,bm,cW,bJ] [10,4,6,2,2,8,10,5],p [f,bw,ch,ci,bm,cX,cW,bJ] [10,4,6,2,8,2,10,5],p [f,bw,ch,ci,bm,cX,eW,bJ] [10,4,6,2,8,2,10,5],p [f,bH,eX,bK,bI,cQ,eY,eZ] [28,11,4,33,22,26,1,15],p [f0,cf,f2,f3,f4,f5,f6,f7] [2,8,5,2,2,10,2,6]]
@[reducible] def c7:List FQ.C:=[p [f,bw,q,f8,f9,fa,fc,fd,fe] [14,6,2,2,2,5,-1,1,2],p [N,bn,bL,bM,bN,bO,bc,ff,fg] [11,10,12,-10,2,5,5,10,18],p [N,bH,fh,bI,fi,fj,bc,fk,fl] [22,-2,4,12,9,10,10,2,18],p [N,bn,bL,bM,bN,bO,bc,cY,fm] [11,10,12,-10,2,5,5,10,18],p [N,bn,bL,bM,bN,bO,bc,fo,fp] [29,10,12,-10,2,5,5,10,18],p [N,bn,bL,bM,bN,bO,bc,cm,d0] [29,10,12,-10,2,5,5,10,18],p [f,bH,bI,d1,d2,bc,bg,d3,d4] [8,6,12,3,4,4,12,6,6],p [d5,d6,d7,d9,da,db,dc,dd,I] [4,4,9,44,16,4,22,1,169]]
@[reducible] def c8:List FQ.C:=[p [N,ba,cn,co,bt,de,df,dg,dh,di] [5,7,3,3,1,1,6,-3,5,1],p [N,ba,cn,co,dj,dk,dl,dm,dn,dp] [5,7,3,1,1,6,-3,3,5,1],p [f,dq,bU,bm,bJ,dr,bV,cp,ds,dt] [8,6,6,12,3,4,4,6,6,12],p [cR,du,cf,dv,dw,dx,bc,cp,dy,cg] [-30,120,420,3,255,40,100,390,6,526],p [N,bn,bU,cq,bm,cr,cs,bV,cY,dz] [22,2,-2,4,12,9,10,10,2,18],p [N,bn,bU,cq,bm,cr,cs,bV,cm,dA] [22,2,-2,4,12,9,10,10,2,18]]
@[reducible] def c9:List FQ.C:=[p [b5,b,j,q,b2,e,w,r,bB,o,ct,bb,bW,cu] [1,b4,25937086309,20099301239,9164370312,15417813344,4582186656,M,V,V,5937086309,4906916644,7089658395,5625640825],p [b5,b,j,q,b2,bt,w,r,W,x,bb,bh,cv] [1,b4,bQ,100000000000,39999997000,21354899653,bQ,M,t,V,-10510896700,b8,46253440032],p [b5,b,j,b2,e,w,r,W,x,ct,bb,bh,cw] [4,be,94064698959,17290188694,71354899653,8645100347,bR,28565870386,bS,14064698959,29311312853,5856070280,29050938831],p [b5,b,j,q,b2,bt,w,r,g,h,x,bb,cv] [2,B,z,ck,79999994000,42709799306,z,b1,t,y,A,-21021793400,92506880064],p [b5,b,j,bt,e,r,g,h,x,cx,bb,cw,I] [2,B,40000006000,2709799306,z,b1,t,y,A,6000,18978200600,27493113936,39999982000],p [b5,b,j,f,e,r,g,x,bb,dD,dE,dF,cg,dH] [1,b4,bQ,3000,bQ,M,b8,V,-18004016636,bP,19999997000,bP,y,28848019589],p [b5,b,j,q,b2,e,w,r,g,h,o,bb,dI,dJ] [2,B,z,12058205132,17352729044,31323632478,8676367522,b1,t,y,A,36002207474,27164385766,14314201568],p [b5,b,j,q,b2,e,b0,bC,h,o,dK,cx,dL,dM] [54,209344358466,2135949253173,3223663892804,2245203098600,0xfb75043000,26718937071,92891266782,39543490740,39528468990,1646394085,0xefa2e84a46,66247406061,254754960020],p [b5,b,j,q,b2,e,w,r,g,cy,x,dN,dP] [6,bf,bd,58029901286,90608739726,98144714110,21855285890,3517568814,8784105420,16913502138,br,29984683808,32532008859]]
@[reducible] def c10:List FQ.C:=[p [c,b,j,bt,e,w,r,g,cy,dQ,x,b3,l,dR] [8,31013979032,215781703796,16593355804,146054580291,13945419709,4690091752,11712140560,6168813926,8191261129,5856069480,1600,104218297164,61967406691],p [c,cz,q,bD,e,b0,W,x,bX,l,d,bu,cA,D,b9] [2,46004029179,302634863528,223810499,z,440514153,1682253804,A,B,51342580356,3876747579,72823069293,78762007141,20659688980,732008785],p [c,q,b2,bD,e,g,h,x,bX,l,d,bu,cA,D,cB] [2,219957137283,51743801988,1985867111,z,t,y,A,B,19946004827,3876747579,47066831117,60053995413,bx,M],p [c,b,q,bD,ba,r,W,x,b3,l,cC,d,bh,J,cD] [1,b4,120000008320,26253442112,20000002080,M,t,V,92506886504,60000001160,20000001040,-46253443152,b8,17871272706,71151985611],p [c,b,q,b2,e,w,r,W,o,d,i,bh,J,bY,bZ] [1,b4,6029102566,8676364522,15661816239,4338183761,M,t,V,V,1464017170,b8,2209455427,47157100904,40000000120],p [c,b,j,f,e,w,r,W,o,l,d,i,bh,cE,cF] [1,b4,40090928094,7227629996,17871271666,2128728334,M,t,V,11485083664,V,1464017170,b8,11576011638,6628366281],p [c,b,j,q,e,w,r,W,o,l,d,i,bh,J,ca] [1,b4,24166534814,27500404918,12083265847,7916734153,M,t,V,15833465306,V,1464017170,b8,5788005819,10735651176],p [c,b,j,q,e,b0,W,o,l,bi,d,b6,i,D,b9] [6,bf,177035941027,28964275461,bd,1321542459,5046761412,br,148964257461,58318830874,191650218966,7689846330,180784498556,61979066940,2196026355],p [c,b,q,e,b0,o,l,bi,d,i,bj,cb,dV,b9,D] [16,62027958064,244020880483,320000000000,3524113224,11712138960,564020832483,245288247993,613598534976,246044074780,13458030432,166782812587,354071882054,5856070280,165277511840],p [c,b,q,ba,w,r,bC,o,b3,l,d,bW,cb,J,cG] [4,be,400000029120,4160,80000004160,bR,11275668092,bS,85419603572,160000000480,-42709801386,5856070280,45637836126,333105213,142303971222],p [c,b,j,f,e,r,bE,o,d,i,cH,bj,cb,J,cI] [36,139562905644,1454640180020,108000,720000000000,18177377744,719999892000,26352312660,4892157646,9784308092,2928035140,647799230572,36100330714,197638131977,665666109602],p [c,b,j,f,e,bE,o,d,i,bj,cJ,cc,b9,cu,J] [4,be,171725229860,112562214048,bz,79999988000,9015430074,20740659454,41481318108,85126552220,6087395334,174948332978,bR,3524113224,32058335633],p [c,b,j,f,e,b0,bE,o,d,i,bj,cJ,cc,b9,J] [4,be,168201116636,42960977874,bz,881028306,79999988000,5491316850,13692433006,27384865212,83364495608,2563282110,139707200738,b8,28534222409],p [c,b,q,e,w,r,bC,cK,b3,l,d,bW,dX,J,dY] [7,27137231653,273088136254,71151977291,68848022709,4103830283,19732419161,110318148351,220636298102,137696024418,-110318148351,10248122990,115442209146,53946924371,142303976422],p [c,b,j,q,e,w,r,bC,o,l,d,i,cH,J,bg] [27,104672179233,987739267364,404348668332,382608555278,157391444722,13633033308,54150496071,19764234495,314782808444,30744366270,61488727140,2196026355,55995252604,211541940793],p [c,b,j,f,e,w,b0,bE,o,d,i,bj,dZ,b9,J] [2,B,84100558318,16353924717,37436717890,2563282110,440514153,29746865560,A,5564575448,11129150496,31429119364,63445395094,732008785,13626290677]]
@[reducible] def c11:List FQ.C:=[p [c,b,j,q,e,b0,o,l,d,b6,i,bj,e0,b9,D] [10,38767473790,372818342877,48273792435,ck,2202570765,7320086850,248273762435,27822877240,71135241424,340186718176,8411269020,58318830874,3660043925,103298444900],p [c,b,q,bD,ba,r,W,h,x,b3,l,cC,d,J,cD] [1,b4,120000008320,26253442112,20000002080,M,t,b8,V,92506886504,60000001160,20000001040,-46253443152,17871272706,71151985611],p [c,b,b2,e,w,r,W,h,x,d,i,bF,J,bY,bZ] [3,11630242137,19999991000,50000000000,10000000000,bo,bp,4392052710,2196026055,11239679904,22479359208,11239679904,3613814998,156544059127,120000000360],p [c,b,j,f,e,w,r,W,h,x,l,d,i,bF,cE] [1,b4,46719294375,7227629996,17871271666,2128728334,M,t,b8,V,11485083664,7360374966,14720749732,7360374966,18204377919],p [c,b,j,f,e,g,b0,h,bB,x,l,d,i,cc,J] [4,be,82709811786,6938824414,bz,765366379,bR,5090703901,364753430,bS,79635234570,1980292446,3960584092,81146497938,22678152129],p [c,b,j,f,e,b0,W,x,l,d,bK,i,bF,D,b9] [2,B,183807765056,61480482937,z,440514153,1682253804,A,bq,76699816872,139707200738,153399633344,72599258794,20659688980,732008785],p [c,b,q,e,g,h,x,l,d,bK,i,bF,D,cB,e2] [2,B,2851616953778,z,t,y,A,2891616947778,2781414028296,2811616947538,5562828056192,2092933801206,1381217910848,68848022709,136523522480],p [c,b,j,f,e,g,h,x,l,d,bK,i,D,cd,e3] [2,B,42709805546,z,z,t,y,A,bq,bP,16456359274,27493119536,4257456668,bP,b1],p [c,b,j,f,e,r,g,h,b3,l,d,bG,bk,cF,e4] [2,B,40000006240,z,z,b1,t,y,60405838884,bq,-30202919242,30202919242,A,57696039178,4257456668],p [c,b,q,ba,w,r,g,h,b3,l,bk,J,ca,cG] [2,B,200000014560,2080,40000002080,b1,t,y,400,80000000240,A,10844002953,42709801386,49797084918],p [c,b,j,f,e,r,g,h,o,l,d,i,J,ca,cI] [2,B,40000006240,z,z,b1,t,y,A,bq,A,2928034340,11576011638,5637834046,31666936612],p [c,b,j,f,e,g,h,l,d,i,bG,cL,bk,D,cd] [2,B,12951173594,15377018302,z,t,y,bq,23894746050,47789491700,9016701286,M,A,bx,27048832646],p [c,b,f,e,g,h,cK,l,d,i,ce,cL,bk,D,bl] [4,be,50180796995,bz,218236234,5637834046,18033402572,86475574797,47789492100,95578983400,54097665292,b1,20961437312,31965372096,60573252089],p [c,b,j,q,e,g,h,l,d,i,bG,ce,bk,D,cM] [6,bf,306833826186,478713944028,bd,bp,bA,423765593050,118585155670,237170310140,73951021378,174948332978,br,83123746284,3517568814],p [c,b,cz,q,ba,w,g,b0,h,o,b3,l,d,e5,J] [2,B,51712975572,128519571464,5512431224,45512431224,t,b1,y,A,92337358572,35275059962,-46168679086,48805219394,36564882804],p [c,b,f,e,g,h,l,d,i,bG,b7,bk,D,cd,ce] [4,be,50180796995,bz,218236234,5637834046,86475574797,47789492100,95578983400,18033402572,b1,bS,31965372096,60573252089,16974871963]]
@[reducible] def c12:List FQ.C:=[p [c,b,f,g,h,o,d,b6,i,b7,D,bl,I,U,e6] [6,bf,33642660292,bp,bA,br,-13195791960,53437874142,187359911448,bo,80941635405,92174790908,247350461048,bd,65987154522],p [c,b,f,g,h,o,d,b6,i,b7,bl,I,U,e7,cN] [6,bf,130772622778,bp,bA,br,-13195791960,21061219980,57853294800,bo,59798136746,214973806886,bd,32376654162,95896116288],p [c,b,g,h,o,b3,d,b6,b7,bl,I,U,e8,e9,cN] [58,224851347982,3164425393,81748593667,42456503730,225387220268,-781422436170,334364415918,17001582601,272912535396,1772944013416,1160000000000,1489927928568,653863113890,926995790784],p [c,b,f,g,h,o,d,b6,i,b7,I,U,ea,cO,bv] [6,bf,29163379376,bp,bA,22379082200,4791238130,17463813962,79437730908,bo,155175670140,bd,17987030090,95896116288,204576252364],p [c,b,f,g,h,d,b6,i,b7,I,U,ec,ed,cO,ee] [2,B,2261432392,t,y,-5862614690,7313210134,17527610756,M,51725223380,z,71175961748,A,31965372096,57748512428],p [c,b,f,g,h,o,d,i,b7,D,I,bZ,U,ef,bY] [2,B,38827483062,t,y,A,62668808076,cj,M,bx,51725223380,56549541480,z,67067405396,172871727558],p [c,b,e,g,h,o,d,i,b7,D,bl,I,eg,eh,bv] [2,B,z,t,y,68531422766,62668808076,cj,M,bx,586258469,52311481849,67067405396,116322186078,54790766073],p [c,b,f,g,h,o,d,i,b7,D,bl,I,U,bg,ei] [2,B,154075301434,t,y,68531422766,62668808076,cj,M,bx,57623909186,109349132566,z,116322186078,67067405396],p [c,b,f,g,b0,h,d,i,I,U,bg,ej,ek,el,bv] [2,B,3651794922,t,b1,y,23668298352,47336596304,bq,z,45356304258,22495775414,A,17895096840,126528827436],p [c,b,g,b0,h,o,b3,I,U,em,bg,cP,en,bv,eo] [62,240358337498,3382661627,40000006000,87386427713,45384538470,12400,1239999814000,1240000000000,583962361416,672328183086,85384544470,3651794922,3192328196526,748324428600],p [c,b,f,g,h,o,b6,i,D,I,U,bg,cP,ep,bv] [10,38767473790,62534430320,545590585,14094585115,7320086850,27493119936,109972477744,21287283340,199999970000,ck,41042116466,7320086850,5862614690,496028357538],p [c,b,j,q,e,g,h,o,l,bi,d,b6,i,D,cM] [6,bf,131885493208,225422537562,bd,bp,bA,br,345422519562,60080887486,202222558638,18262186002,237170310140,83123746284,3517568814],p [c,j,q,e,w,r,g,bB,x,l,bi,d,bu,er,es] [3,89023261437,25288268616,53613814998,6386185002,bo,4392052710,y,2196026055,37672402925,6695664002,17268074983,4813049915,-3876748779,-11630242137],p [c,j,q,e,w,r,g,bB,x,l,bi,d,bu,et,eu] [3,89023261437,25288268616,53613814998,6386185002,bo,4392052710,y,2196026055,37672402925,6695664002,17268074983,4813049915,-1400,b4],p [c,j,q,e,w,r,g,h,x,bX,l,bi,d,bu,ev] [2,59348840958,28134513836,35742543332,4257456668,b1,t,y,A,5168995572,23235657268,2584497986,7753493958,6967255974,2584499186]]
end _F652_5
private theorem _k87:FQ.allOk 1 _F652_5.c0=true:=by decide +kernel
private theorem _k88:FQ.allOk 2 _F652_5.c1=true:=by decide +kernel
private theorem _k89:FQ.allOk 3 _F652_5.c2=true:=by decide +kernel
private theorem _k90:FQ.allOk 4 _F652_5.c3=true:=by decide +kernel
private theorem _k91:FQ.allOk 5 _F652_5.c4=true:=by decide +kernel
private theorem _k92:FQ.allOk 6 _F652_5.c5=true:=by decide +kernel
private theorem _k93:FQ.allOk 7 _F652_5.c6=true:=by decide +kernel
private theorem _k94:FQ.allOk 8 _F652_5.c7=true:=by decide +kernel
private theorem _k95:FQ.allOk 9 _F652_5.c8=true:=by decide +kernel
private theorem _k96:FQ.allOk 13 _F652_5.c9=true:=by decide +kernel
private theorem _k97:FQ.allOk 14 _F652_5.c10=true:=by decide +kernel
private theorem _k98:FQ.allOk 14 _F652_5.c11=true:=by decide +kernel
private theorem _k99:FQ.allOk 14 _F652_5.c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x300p0r1:EvenRules53 128 ⟨20000003000,3000,-19999997000,4257456668,10844002953,20000000000,-9489103300,732008685,3876747379,20000000120,586261469,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u0:=h.pay.pole.1;have u3:=h.pay.pos;have u4:=h.q.he.1;have u6:=h.q.hv.1;have u7:=h.q.hv.2;have u8:=h.q.hc;have k7:=h.bi;have k9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·exact FQ.g13 _k96 0 u8 u4 u6 u7 k7 k9 u3 av ay ezr q2 q1 q0
    ·rcases step53 k (-1) with q5|q5
     ·exact FQ.g13 _k96 1 u8 u4 u6 u7 h.q.hr k9 u3 un yn q2 q0 q5
     ·exact FQ.g13 _k96 2 u8 u4 u7 k7 k9 u3 un yn ezr q2 q0 q5
   ·rcases step53 k (-1) with q0|q0
    ·exact FQ.g13 _k96 3 u8 u4 u6 u7 h.q.hr k9 u3 u0 ut yn q2 q0
    ·rcases h.vCases with q5|⟨q5,y3,o5,o0,t7,m3⟩
     ·exact FQ.g13 _k96 4 u8 u4 h.q.hr k7 u3 u0 ut yn erz q2 q0 q5
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      exact FQ.g13 _k96 5 u8 u4 h.q.hi k7 u3 u0 yn q2 j1 q5 y3 m3 vr
   ·exact FQ.g13 _k96 6 u8 u4 u6 u7 k7 k9 u3 u0 ut ay q2 j1 y0
   ·exact FQ.g13 _k96 6 u8 u4 u6 u7 k7 k9 u3 u0 ut ay q2 j1 y0
   ·exact FQ.g13 _k96 6 u8 u4 u6 u7 k7 k9 u3 u0 ut ay q2 j1 y0
   ·exact FQ.g13 _k96 6 u8 u4 u6 u7 k7 k9 u3 u0 ut ay q2 j1 y0
   ·exact FQ.g13 _k96 6 u8 u4 u6 u7 k7 k9 u3 u0 ut ay q2 j1 y0
  ·exact FQ.g13 _k96 7 u8 u4 u6 u7 k7 h.pay.floor um ut ay rb erz az q2
  ·exact FQ.g13 _k96 8 u8 u4 u6 u7 k7 k9 u3 u0 uk yn kwz q2
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact FQ.g14 _k97 0 h.q.hc h.q.he.1 h.q.hr h.bi h.so h.pay.pos h.pay.pole.1 uk ur yn hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u0:=h.pay.pole.1;have u2:=h.pay.floor;have u3:=h.pay.pos;have u4:=h.q.he.1;have u5:=h.q.he.2;have u6:=h.q.hv.1;have u7:=h.q.hv.2;have u8:=h.q.hc;have k0:=h.q.hi;have k2:=h.q.ha;have k7:=h.bi;have k8:=h.b0;have k9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·exact False.elim (FQ.f9 _k95 0 u5 u6 u7 k2 k8 k9 hg high.eq q2 q1)
   ·rcases h.mains60 high.toHigh53 with ⟨q0,j3⟩|⟨q0,j3,o7,o4⟩|⟨q0,j3,o7,o4⟩|⟨q0,j3,o7,o4,w4⟩|⟨q0,j3,o7,o4,w4⟩
    ·rcases h.cash67 with q5|⟨q5,y3⟩
     ·exact False.elim (FQ.f1 _k87 0 q0 q5)
     ·exact FQ.g14 _k97 1 u5 u6 k2 k7 u2 un yn cm ie high.eq high.w2 q2 q1 y3
    ·exact FQ.g14 _k97 2 u6 u7 k2 k7 u0 ut yn cm ie high.eq high.w2 q2 q1 o4
    ·exact False.elim (FQ.f7 _k93 0 u5 k2 hg lm high.eq high.w2 q2 j3)
    ·exact False.elim (FQ.f7 _k93 1 u6 u7 hg ie lm high.eq q2 j3)
    ·exact False.elim (FQ.f7 _k93 1 u6 u7 hg ie lm high.eq q2 j3)
  ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨q0,j3⟩|q0|⟨q0,j3,o7,o4⟩|⟨q0,j3,o7,o4⟩
    ·rcases h.uCases with q5|⟨q5,y3,o5,o0,t7⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·exact False.elim (FQ.f2 _k88 0 q0 q5 q4)
      ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
       ·rcases step53 r (102) with q6|q6
        ·exact FQ.g14 _k97 3 u8 u6 k2 k8 u3 un yn hg ie la high.eq q4 q7 q6
        ·rcases splitGap53 h.q.hp (by decide) (51) with q3|q3
         ·exact FQ.g14 _k97 4 u8 u6 u7 k7 k9 u3 un ay high.eq q1 q4 q7 q6 q3
         ·rcases step53 w (154) with q8|q8
          ·exact FQ.g14 _k97 5 u8 u4 k0 k7 k9 u3 un ay ie high.eq q1 q4 q3 q8
          ·exact FQ.g14 _k97 6 u8 u4 u6 k7 k9 u3 un ay ie high.eq q1 q4 q7 q8
       ·rcases h.cash67 with q6|⟨q6,j8⟩
        ·exact False.elim (FQ.f1 _k87 0 q0 q6)
        ·exact FQ.g14 _k97 7 u8 u4 u6 k7 u2 un ay ie lm high.eq high.w5 q1 q7 j8
     ·rcases splitGap53 h.q.hp (by decide) (43) with q4|q4
      ·rcases step53 k (85) with q7|q7
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact False.elim (FQ.f9 _k95 1 u5 u6 u7 k8 k9 hg high.eq o5 q4 q6)
        ·exact False.elim (FQ.f7 _k93 2 u6 u7 ie high.w5 q2 q1 q7 q6)
       ·rcases h.cash67 with q6|⟨q6,j8⟩
        ·exact False.elim (FQ.f1 _k87 0 q0 q6)
        ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
         ·exact False.elim (FQ.f6 _k92 0 u5 hg high.eq o5 q4 q7 q3)
         ·exact FQ.g14 _k97 8 u8 u6 k7 u2 ay ie lm high.eq q1 q5 o5 q4 j8 q3
      ·rcases step53 k (86) with q7|q7
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·rcases step53 k (85) with q3|q3
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·rcases step53 k (77) with q9|q9
           ·exact FQ.g14 _k97 9 u8 u6 k8 k9 u3 um ay hg ie high.eq q0 o5 q8 q9
           ·exact FQ.g14 _k97 10 u8 u4 k0 k7 u3 uv ay high.eq q1 j3 q5 o5 q8 q9
          ·exact False.elim (FQ.f7 _k93 3 u6 u7 ie high.w5 q1 q4 q3 q8)
         ·rcases h.cash67 with q8|⟨q8,t0⟩
          ·exact False.elim (FQ.f1 _k87 0 q0 q8)
          ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
           ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
            ·exact FQ.g14 _k97 11 u8 u4 k0 k7 uv ay high.eq q1 q5 q6 q3 t0 q9 j0
            ·exact False.elim (FQ.f7 _k93 4 u6 u7 ie high.w5 q1 q4 q7 j0)
           ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
            ·exact FQ.g14 _k97 12 u8 u4 k0 k7 u2 uv ay high.eq q1 q5 q6 q3 t0 j0
            ·exact False.elim (FQ.f7 _k93 4 u6 u7 ie high.w5 q1 q4 q7 j0)
        ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
         ·rcases splitGap53 h.q.hp (by decide) (52) with q8|q8
          ·exact FQ.g14 _k97 13 u8 u6 k7 k9 u3 um ya hg ie high.eq q0 q6 q3 q8
          ·exact FQ.g14 _k97 14 u8 u4 u6 k7 k9 u3 um ay ie high.eq q1 j3 q3 q8
         ·exact False.elim (FQ.f7 _k93 4 u6 u7 ie high.w5 q1 q4 q7 q3)
       ·rcases h.cash67 with q6|⟨q6,j8⟩
        ·exact False.elim (FQ.f1 _k87 0 q0 q6)
        ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
         ·exact FQ.g14 _k97 15 u8 u4 k0 k7 k9 u2 uv ay high.eq q1 q5 q7 j8 q3
         ·exact FQ.g14 _k98 0 u8 u4 u6 k7 u2 ay ie high.eq high.w5 q1 q5 q4 j8 q3
    ·rcases step53 k (85) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·rcases step53 r (102) with q7|q7
       ·exact FQ.g14 _k98 1 u8 u6 k2 k8 u3 un ut yn hg ie la high.eq q4 q7
       ·rcases splitGap53 h.q.hp (by decide) (51) with q6|q6
        ·exact FQ.g14 _k98 2 u8 u7 k7 k9 u3 un ut yn high.eq q1 q0 q4 q7 q6
        ·exact FQ.g14 _k98 3 u8 u4 k0 k7 k9 u3 un ut yn ie high.eq q1 q0 q6
      ·exact False.elim (FQ.f7 _k93 2 u6 u7 ie high.w5 q2 q1 q5 q4)
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·exact FQ.g14 _k98 4 u8 u4 k0 k7 u0 u2 ut av yn ie high.eq q1 q5 q4
      ·rcases h.mains60 high.toHigh53 with ⟨q7,y1⟩|⟨q7,y1,o8,o2⟩|⟨q7,y1,o8,o2⟩|⟨q7,y1,o8,o2,t6⟩|⟨q7,y1,o8,o2,t6⟩
       ·rcases h.cash67 with q6|⟨q6,j8⟩
        ·exact False.elim (FQ.f1 _k87 0 q7 q6)
        ·exact FQ.g14 _k98 5 u8 u4 k0 k7 u2 un yn ie high.eq q2 q1 q0 q4 j8
       ·rcases step53 p (399) with q6|q6
        ·exact FQ.g14 _k98 6 u8 u6 k7 u0 ut yn ie high.eq q2 q1 q0 q4 o2 q6
        ·exact FQ.g14 _k98 7 u8 u4 k0 k7 u0 ut yn ie high.eq q2 q1 q4 y1 q6
       ·exact False.elim (FQ.f7 _k93 5 k0 high.eq high.w2 q2 q1 q0 y1 o8)
       ·exact False.elim (FQ.f5 _k91 0 u4 high.eq q2 q1 q0 y1)
       ·exact False.elim (FQ.f5 _k91 0 u4 high.eq q2 q1 q0 y1)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·exact False.elim (FQ.f2 _k88 1 ay j3 q5)
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·rcases step53 w (154) with q7|q7
       ·rcases splitMultiple53 hb0 (by decide) (1) with q6|q6
        ·exact False.elim (FQ.f8 _k94 0 u6 u7 k8 k9 hg hw high.eq j3 q6)
        ·exact FQ.g14 _k98 8 u8 u4 k0 k7 u3 u0 ut hg ie high.eq j3 q5 q7 q6
       ·rcases step53 k (77) with q6|q6
        ·exact FQ.g14 _k98 9 u8 u6 k8 k9 u3 u0 ut hg ie q5 q4 q7 q6
        ·exact FQ.g14 _k98 10 u8 u4 k0 k7 u3 u0 ut ay ie high.eq q1 q4 q7 q6
      ·rcases h.mains60 high.toHigh53 with ⟨q7,y1⟩|⟨q7,y1,o8,o2⟩|⟨q7,y1,o8,o2⟩|⟨q7,y1,o8,o2,t6⟩|⟨q7,y1,o8,o2,t6⟩
       ·exact False.elim (FQ.f1 _k87 1 q0 q7)
       ·exact FQ.g14 _k98 11 u8 u4 k0 k7 u0 ut ie high.eq q1 j3 o4 q5 q4 y1
       ·exact FQ.g14 _k98 12 u8 k0 k7 u0 ut ya ie high.eq q1 o7 o4 q5 q4 y1
       ·exact FQ.g14 _k98 13 u8 u4 u6 k7 u0 ut ie high.eq q1 j3 o7 q5 q4 o2
       ·exact FQ.g14 _k98 13 u8 u4 u6 k7 u0 ut ie high.eq q1 j3 o7 q5 q4 o2
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·exact False.elim (FQ.f2 _k88 1 ay j3 q5)
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·exact FQ.g14 _k98 14 u8 u5 u6 k8 k9 u0 u2 ut ay hg ie high.eq o7 q4
      ·rcases h.mains60 high.toHigh53 with ⟨q7,y1⟩|⟨q7,y1,o8,o2⟩|⟨q7,y1,o8,o2⟩|⟨q7,y1,o8,o2,t6⟩|⟨q7,y1,o8,o2,t6⟩
       ·exact False.elim (FQ.f1 _k87 1 q0 q7)
       ·exact FQ.g14 _k98 15 u8 k0 k7 u0 ut ie high.eq q1 j3 o4 q5 q4 y1 o8
       ·rcases h.vCases with q6|⟨q6,j8,t2,t3,w6,x7⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (17) with q3|q3
         ·rcases step53 r (104) with q8|q8
          ·rcases splitGap53 h.q.hp (by decide) (51) with q9|q9
           ·rcases step53 b (0) with j0|j0
            ·rcases step53 a (31) with j4|j4
             ·rcases step53 r (102) with j2|j2
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (14) with j5|j5
               ·rcases splitGap53 h.q.hp (by decide) (50) with j6|j6
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (13) with j7|j7
                 ·rcases step53 k (109) with j9|j9
                  ·rcases splitGap53 h.q.hp (by decide) (48) with y4|y4
                   ·rcases step53 a (20) with y6|y6
                    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (9) with y8|y8
                     ·rcases splitGap53 h.q.hp (by decide) (47) with o9|o9
                      ·rcases step53 k (108) with t4|t4
                       ·exact FQ.g14 _k99 0 u8 k0 u0 ut ay high.eq high.w5 q1 o4 q4 y1 q6 j0 t4
                       ·exact FQ.g14 _k99 1 u8 k0 u0 ut ay high.eq high.w5 q1 o4 y1 q6 j0 o9 t4
                      ·exact False.elim (FQ.f9 _k95 2 k0 ay high.eq q1 q4 y1 q6 j9 y8 o9)
                     ·rcases step53 r (96) with o9|o9
                      ·exact False.elim (FQ.f8 _k94 1 u5 ya hg high.eq high.w5 y1 q6 y8 o9)
                      ·exact False.elim (FQ.f5 _k91 1 high.eq q1 q4 j9 y6 o9)
                    ·rcases step53 k (108) with y8|y8
                     ·exact False.elim (FQ.f8 _k94 2 u5 high.eq high.w5 q1 q4 y1 q6 y6 y8)
                     ·exact FQ.g14 _k99 2 u8 u0 ut ay hg high.eq high.w5 o4 y1 q6 j0 y4 y6 y8
                   ·rcases step53 p (208) with y6|y6
                    ·rcases step53 i (0) with y8|y8
                     ·exact False.elim (FQ.f9 _k95 3 high.eq high.w5 q1 o4 q4 y1 q6 j9 y6 y8)
                     ·exact False.elim (FQ.f3 _k89 0 u5 y1 q6 y8)
                    ·rcases step53 i (0) with y8|y8
                     ·exact False.elim (FQ.f7 _k93 6 high.w5 q1 q4 y1 q6 j9 y4 y8)
                     ·exact False.elim (FQ.f3 _k89 0 u5 y1 q6 y8)
                  ·rcases step53 e (0) with y4|y4
                   ·exact False.elim (FQ.f3 _k89 1 k0 y1 q6 y4)
                   ·exact FQ.g14 _k99 3 u8 k0 u0 ut ay high.eq high.w5 q1 o4 q6 j0 j7 j9 y4
                 ·rcases step53 k (109) with j9|j9
                  ·exact False.elim (FQ.f9 _k95 4 u5 ya high.eq high.w5 q1 q4 y1 q6 j7 j9)
                  ·rcases step53 r (100) with y4|y4
                   ·exact False.elim (FQ.f8 _k94 3 u5 ya hg high.eq high.w5 y1 q6 j7 y4)
                   ·exact FQ.g14 _k99 4 u8 k0 u0 ut high.eq high.w5 q1 o4 q6 j0 j6 j7 j9 y4
                ·exact False.elim (FQ.f4 _k90 0 k0 y1 q6 j2 j6)
               ·rcases step53 p (181) with j6|j6
                ·rcases splitGap53 h.q.hp (by decide) (50) with j7|j7
                 ·exact False.elim (FQ.f8 _k94 4 u5 ya hg high.eq high.w5 y1 q6 j5 j7)
                 ·exact False.elim (FQ.f4 _k90 0 k0 y1 q6 j2 j7)
                ·rcases splitGap53 h.q.hp (by decide) (50) with j7|j7
                 ·exact False.elim (FQ.f8 _k94 4 u5 ya hg high.eq high.w5 y1 q6 j5 j7)
                 ·exact False.elim (FQ.f4 _k90 0 k0 y1 q6 j2 j7)
              ·exact FQ.g14 _k99 5 u8 k0 u0 ut ay high.eq q1 o4 q4 q6 q9 j0 j4 j2
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (15) with j2|j2
              ·exact False.elim (FQ.f2 _k88 2 ay j4 j2)
              ·rcases step53 i (0) with j5|j5
               ·exact False.elim (FQ.f6 _k92 1 u5 hg high.eq high.w5 q9 j4 j5)
               ·exact False.elim (FQ.f3 _k89 0 u5 y1 q6 j5)
            ·exact False.elim (FQ.f4 _k90 1 u5 k7 y1 q6 j0)
           ·exact False.elim (FQ.f4 _k90 2 k0 y1 q6 q8 q9)
          ·rcases step53 e (0) with q9|q9
           ·exact False.elim (FQ.f3 _k89 1 k0 y1 q6 q9)
           ·exact FQ.g14 _k99 6 u8 k7 u0 ut ay high.eq q1 o4 q4 y1 q6 q3 q8 q9
         ·rcases step53 b (0) with q8|q8
          ·rcases step53 k (110) with q9|q9
           ·exact False.elim (FQ.f9 _k95 5 u5 ya high.eq high.w5 q1 q4 y1 q6 q3 q9)
           ·rcases splitGap53 h.q.hp (by decide) (52) with j0|j0
            ·exact False.elim (FQ.f8 _k94 5 u5 ya hg high.eq high.w5 y1 q6 q3 j0)
            ·rcases step53 a (38) with j4|j4
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (18) with j2|j2
              ·exact FQ.g14 _k99 7 u8 k0 u0 ut ay high.eq q1 o4 q4 y1 q6 q8 j0 j2
              ·rcases step53 k (111) with j5|j5
               ·exact False.elim (FQ.f8 _k94 6 k0 high.eq q1 q4 y1 q6 j0 j4 j5)
               ·rcases step53 e (0) with j6|j6
                ·exact False.elim (FQ.f3 _k89 1 k0 y1 q6 j6)
                ·exact FQ.g14 _k99 8 u8 k0 u0 u2 ut high.eq q1 q6 q8 j0 j4 j2 j5 j6
             ·rcases step53 p (141) with j2|j2
              ·rcases step53 e (0) with j5|j5
               ·exact False.elim (FQ.f3 _k89 1 k0 y1 q6 j5)
               ·rcases step53 w (188) with j6|j6
                ·exact FQ.g14 _k99 9 u8 u0 u2 ut ay hg q6 q8 q9 j0 j4 j2 j5 j6
                ·rcases step53 i (0) with j7|j7
                 ·exact False.elim (FQ.f8 _k94 7 u2 high.eq high.w5 q1 q4 j2 j5 j6 j7)
                 ·exact False.elim (FQ.f3 _k89 0 u5 y1 q6 j7)
              ·rcases step53 e (0) with j5|j5
               ·exact False.elim (FQ.f3 _k89 1 k0 y1 q6 j5)
               ·exact FQ.g14 _k99 10 u8 k0 u0 ut ay high.w5 q1 q4 q6 q8 j0 j4 j2 j5
          ·exact False.elim (FQ.f4 _k90 1 u5 k7 y1 q6 q8)
        ·exact False.elim (FQ.f1 _k87 2 j3 j8)
       ·exact FQ.g14 _k99 11 u8 u4 u6 k7 u0 ut ay ie lm high.eq high.w5 q1 q4 o2
       ·exact FQ.g14 _k99 11 u8 u4 u6 k7 u0 ut ay ie lm high.eq high.w5 q1 q4 o2
   ·exact FQ.g14 _k99 12 u4 u6 k7 k9 u3 u0 av yn ie lm high.eq high.w2 q1 j1
   ·exact FQ.g14 _k99 13 u4 u6 k7 k9 u3 u0 av yn ie lm high.eq high.w2 q1 j1
   ·exact FQ.g14 _k99 14 u4 u6 k7 k9 u3 u0 ut yn cm ie lm high.eq high.w2 j1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x300p0r1
section ProofsLocalPay72PriceProofE6463x167tr6
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F652_6
open ProximityPrize.SubmissionBinaryLower.FQ.S
def ft:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)
def fu:=a (a (a (a (a (a (a (a (m 11107612636 (s v0 v1)) (m 10344408945 v1)) (m (-9941775957) v2)) (m 3650254108 v3)) (m 4465253909 (s v4 v5))) (m (-7624556054) v6)) (m (-4818956657) (s v7 v5))) (m 54113583 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 1522405697 v11)
def fv:=m 128 (a (k 2) z1)
def fw:=s (a ft (m 15 v6)) (m 42 v0)
def fx:=s (a (m 3 v6) v2) (m 2 v0)
def fy:=s v4 v6
def fz:=s v10 (m 2 v5)
def fA:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def fB:=m 2 (a (s v3 v4) v7)
def fC:=s v8 v9
def fD:=s (s (s ft (m 42 v0)) (k 16)) (m 15 v8)
def fE:=m 2 v12
def fF:=m 2 (a (k 43) z1)
def bW:=L (k 2) v0
def bv:=L v0 z0
def dJ:=L (a (k 168) z1) v0
def ew:=L (s v0 (m 2 v1)) (m 4 (k 42))
def W:=L v1 z0
def eM:=L v0 (a z1 (s v0 v1))
def eX:=L (a (k 5) z1) v0
def f2:=L (s v0 v1) (m 2 (k 2))
def b0:=L v0 z1
def fj:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def cA:=L (a z0 z1) v2
def e:=L z0 v0
def bM:=L (k 2) (s (a (m 3 v1) v2) (m 2 v0))
def h:=L v2 z0
def dc:=L v3 (k 102)
def di:=L (m 2 (a (k 50) z1)) (s v3 v1)
def dm:=L v1 v2
def dr:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def dy:=L v3 z0
def dG:=L (a z0 z1) v1
def dK:=L v3 (k 104)
def dP:=L (m 2 (a (k 51) z1)) (s v3 v1)
def dU:=E v0 (s (a (m 2 v1) v2) v3)
def dY:=L fv (m 2 (a (s v4 v3) v0))
def cm:=E v1 (k 128)
def ee:=L v4 (k 109)
def em:=L v2 (k 20)
def eu:=L (a (k 96) z1) v3
def ev:=L (m 5 v1) (a (a (s (a (m 4 v2) (m 4 v3)) (m 2 v0)) (m 5 v4)) (k 2))
def bD:=E v2 (k 128)
def cq:=L v4 z0
def ey:=L (s v3 v0) (m 2 (k 50))
def ez:=L (a (k 183) z1) v1
def cr:=L (k 128) v1
def eA:=E v2 (s (a (m 2 v1) v3) v4)
def eB:=L (m 5 v2) (a (a (s (a (m 4 v1) (m 4 v4)) (m 2 v0)) (m 5 v5)) (k 2))
def eC:=L (s v4 v0) (m 2 (k 51))
def bT:=L v5 z0
def eD:=L (a (k 31) z1) v3
def V:=L z0 v1
def eE:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def eF:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def eG:=E v4 z1
def eH:=E v5 z1
def eI:=L (a v1 v0) z1
def eJ:=L (a v1 v0) v2
def eK:=L (m 5 v3) (a (a (s (a (m 4 v4) (m 4 v5)) (m 2 v2)) (m 5 v1)) (k 2))
def cs:=L fv (m 2 (a (s v6 v5) v3))
def bU:=E v4 (k 128)
def eL:=L fF (s v5 v2)
def eN:=L v6 (k 106)
def eO:=L (a v2 v0) v3
def eP:=E v4 (s (a (m 2 v1) v5) v6)
def eQ:=L (m 5 v4) (a (a (s (a (m 4 v1) (m 4 v6)) (m 2 v3)) (m 5 v2)) (k 2))
def eR:=L fF (s v6 v3)
def eS:=L (a (k 5) z1) v5
def eT:=L v6 (k 88)
def eU:=L (m 5 v0) (a (a (s (a (m 4 v1) (m 4 v2)) (m 2 v3)) (m 5 v4)) (k 2))
def eV:=L fv (m 2 (a (s v5 v2) v0))
def eW:=L (k 2) (s (a (m 3 v3) v6) (m 2 v4))
def bj:=L v6 z0
def eY:=L v5 (k 109)
def eZ:=L (m 2 (a (k 48) z1)) (s v2 v3)
def bV:=L (s v1 v2) v1
def ct:=L (k 128) v3
def cu:=E v4 (s (a (m 2 v3) v1) v5)
def cv:=L (m 5 v4) (a (a (s (a (m 4 v3) (m 4 v5)) (m 2 v0)) (m 5 v6)) (k 2))
def f0:=L (m 2 (a (k 14) z1)) (s v1 v2)
def f1:=L (s v5 v0) (m 2 (k 50))
def cw:=L (s v0 v1) v0
def f3:=L (k 128) v2
def f4:=E v3 (s (a (m 2 v2) v0) v4)
def f5:=L (m 5 v3) (a (a (s (a (m 4 v2) (m 4 v4)) (m 2 v5)) (m 5 v6)) (k 2))
def f6:=L (k 2) (s (a (m 3 v5) v7) (m 2 v6))
def bE:=L v7 z0
def f7:=L (m 2 (a (k 9) z1)) (s v0 v1)
def f8:=L v4 (k 96)
def f9:=L (k 2) (s (a (m 3 v0) v7) (m 2 v6))
def cx:=L (m 2 (a (k 17) z1)) (s v1 v2)
def fa:=L (s v5 v0) (m 2 (k 52))
def fb:=L (a v2 v1) z1
def fc:=L z0 v3
def cy:=L z0 v4
def fd:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def fe:=L (k 128) v7
def ff:=E v6 (s (a (m 2 v7) v3) v8)
def fg:=L (m 2 (a (s v5 v8) v6)) (m 128 (k 2))
def fh:=L (s v8 v0) (m 2 (k 50))
def r:=L z0 v2
def fi:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def fk:=L (k 128) v6
def fl:=L (a v3 v0) v7
def fm:=E v5 (s (a (m 2 v6) v1) v8)
def fo:=L (m 2 (a (s v4 v8) v5)) (m 128 (k 2))
def fp:=L v8 (k 102)
def fq:=L (m 2 (a (k 50) z1)) (s v8 v7)
def fr:=L v1 (a z1 (s v1 v2))
def cz:=E v3 (s (a (m 2 v4) v1) v5)
def fs:=L (k 2) (s (a (m 3 v7) v8) (m 2 v0))
def bF:=L v8 z0
def cB:=L v6 (k 109)
def cC:=L (s v1 v2) (m 2 (k 9))
def cD:=L (m 2 (a (k 47) z1)) (s v5 v7)
def bK:=E v1 (s (a (m 2 v2) v3) v4)
def bL:=L (m 5 v1) (a (a (s (a (m 4 v2) (m 4 v4)) (m 2 v0)) (m 5 v5)) (k 2))
def cE:=L fv (m 2 (a (s v6 v4) v1))
def cF:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v6) (m 4 v1)) v3) v0)) (m 15 v0)) (m 42 v5)) (k 21)) (m 15 v3)) (m 20 (s (a (m 3 v0) v7) (m 2 v5)))) (m 2 v8)
def cG:=L (s v4 v0) (m 2 (k 48))
def cH:=L v8 (k 244)
def cI:=E v2 (s (a (m 2 v3) v0) v4)
def cJ:=L (m 5 v2) (a (a (s (a (m 4 v3) (m 4 v4)) (m 2 v5)) (m 5 v6)) (k 2))
def cK:=L fv (m 2 (a (s v7 v4) v2))
def cL:=E v3 (k 128)
def cM:=L (k 2) (s (a (m 3 v5) v8) (m 2 v6))
def cN:=L (m 2 (a (k 13) z1)) (s v0 v1)
def cO:=L v7 (k 109)
def bX:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v1)) v3) v0)) (m 15 v0)) (m 42 v5)) (k 21)) (m 15 v3)) (m 20 (s (a (m 3 v0) v6) (m 2 v5)))) (m 2 v8)
def cP:=L (s v4 v0) (m 2 (k 50))
def cQ:=L (a (k 109) z1) v7
def cR:=L v8 (k 196)
def cS:=L (m 5 v3) (a (a (s (a (m 4 v4) (m 4 v5)) (m 2 v0)) (m 5 v6)) (k 2))
def cT:=L fv (m 2 (a (s v7 v5) v3))
def cU:=L (k 2) (s (a (m 3 v0) v8) (m 2 v6))
def cV:=L v7 (k 110)
def cW:=L (k 2) (s (a (m 3 v0) v6) (m 2 v5))
def cX:=L v8 (k 132)
def cY:=L (a (k 110) z1) v7
def cZ:=L (s v4 v0) (m 2 (k 52))
def d0:=L (a (a (s (s (s (m 8 v0) (m 4 v1)) (k 34)) (m 31 v2)) v3) v4) v5
def d1:=E v1 (s (a (m 2 v6) v3) v7)
def d2:=L (m 5 v1) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v2)) (k 2))
def d3:=L fv (m 2 (a (s v0 v7) v1))
def d4:=E v6 (k 128)
def d5:=L (k 2) (s (a (m 3 v4) v8) (m 2 v2))
def d6:=L v5 (k 132)
def d7:=L (a (k 110) z1) v0
def d8:=L (a v3 v1) v0
def d9:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v3)) v0)
def da:=E v7 (s (a (m 2 v5) v6) v4)
def db:=L fv (m 2 (a (s v8 v4) v7))
def dd:=E v5 (k 128)
def de:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v0)) (m 4 v9)) (m 10 v2)) (m 48 v3)) (k 28)) v10
def df:=L (s v4 v0) (m 2 (k 43))
def dg:=L (s v9 (m 2 v2)) (m 4 (k 42))
def dh:=L v10 (k 146)
def b2:=T (a (a fu (m 139567346 v12)) (m 72598392 v10)) z0
def c:=L z0 v11
def g:=L v1 v0
def I:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def x:=L z0 v12
def b:=L z0 v5
def M:=L z0 fC
def j:=L v8 (a z1 fC)
def b6:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def bw:=L (s (m 2 v7) (m 2 v0)) v8
def bc:=E (a (s v3 v4) v7) z0
def dj:=L (k 2) v10
def l:=L z0 v10
def dk:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def dl:=L z0 (a (a v3 v7) v0)
def bY:=L (a (a v6 v0) v2) z1
def bZ:=L (m 2 v2) (a v3 v0)
def ca:=L v3 (s v8 (m 2 v7))
def dn:=L (a z0 z1) v7
def dp:=L fy (m 2 z0)
def b4:=L v6 z1
def dq:=L (m 2 (a z0 z1)) fy
def bx:=L (a (s v8 (m 2 v7)) z1) v3
def bl:=L fC (m 2 z1)
def bz:=L fC v8
def b7:=L (m 2 (a z1 z1)) fC
def ds:=L (s fD (m 10 (a (s (s (m 7 v8) (m 12 v7)) (m 4 v4)) (k 3)))) fE
def dt:=L (s fD (m 20 (a (s (s (m 3 v8) (m 5 v7)) (m 2 v4)) z1))) fE
def y:=L z0 v6
def du:=L (a v0 v2) z1
def N:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v8) v6) v12
def dv:=L (k 128) fB
def dw:=L (n v0) v3
def dx:=L fB (n (k 128))
def d:=T (a (a (a (a fu (m 8753198393 v6)) (m 139567346 v12)) (m 72598392 v10)) (m 200 v13)) z0
def dz:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def b8:=L (k 128) v13
def cb:=L v7 (a v4 v0)
def z:=L (a v0 v2) v6
def dA:=L v3 (k 2)
def dB:=E v2 z1
def dC:=L z1 v4
def dD:=L (k 4) (s (m 2 v3) v7)
def dE:=L (a v2 v5) z1
def dF:=L (a (k 2) z1) v3
def bN:=L (s v13 (k 128)) v11
def cc:=L fB (m 128 (k 2))
def cd:=L (a (k 102) z1) v4
def dH:=L fy (m 2 (k 51))
def f:=E v7 (s (a (m 2 v13) v8) v4)
def dI:=L (m 2 (a (k 51) z1)) fy
def U:=G (m 2 (s (m 3 v4) (m 2 v13))) (a (m 3 (s v8 v0)) v6)
def o:=L fv fB
def i:=E v13 (k 128)
def w:=L (s (a (a (s ft (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v12
def bA:=L fz (m 4 (k 42))
def ce:=L v3 (k 106)
def bh:=L fy (m 2 (k 43))
def b3:=L (a (k 106) z1) v3
def cf:=L v10 (k 173)
def dL:=L v7 (k 171)
def q:=L (m 5 v7) (a (a (s (a (m 4 v13) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dM:=L (a (k 171) z1) v7
def dN:=L (a v2 (m 3 v5)) v8
def dO:=L (a (k 173) z1) v10
def dQ:=L fz (m 4 (k 43))
def dR:=L (m 4 (a (k 43) z1)) fz
def bm:=L fF fy
def dS:=L fz (m 4 (k 45))
def dT:=L (m 4 (a (k 45) z1)) fz
def bO:=L v10 (k 168)
def bP:=L v7 (k 173)
def bn:=L fy (m 2 (k 44))
def bQ:=L (a (k 173) z1) v7
def bo:=L (m 2 (a (k 44) z1)) fy
def cg:=L z1 v5
def ch:=L v12 (k 132)
def ci:=L v8 (k 5)
def dV:=L (a (k 88) z1) v4
def bB:=L (m 4 (a (k 42) z1)) fz
def cj:=L v12 (k 134)
def dW:=L (a (k 5) z1) v8
def ck:=L (m 2 (a (k 2) z1)) fC
def dX:=L (a (k 132) z1) v12
def bR:=L (a (k 134) z1) v12
def bC:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def dZ:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def cl:=L fx fA
def e0:=L (s (s (s fw (k 31)) (m 15 v8)) (m 20 fA)) fE
def bp:=L (k 2) fx
def e1:=L (s (s (s fw (k 31)) (m 15 v8)) (m 20 fx)) fE
def e2:=L v8 z1
def e3:=L (k 2) v8
def e4:=L (s (s (s fw (k 21)) (m 15 v8)) (m 20 fA)) fE
def bi:=L (s (s (s fw (k 21)) (m 15 v8)) (m 20 fx)) fE
def e5:=L v3 (k 108)
def e6:=L fy (m 2 (k 47))
def e7:=L (a (k 108) z1) v3
def e8:=L fy (m 2 (k 48))
def e9:=L (a (k 20) z1) v8
def ea:=L (a (k 244) z1) v12
def eb:=L fC (m 2 (k 13))
def cn:=L (a (k 109) z1) v3
def ec:=L (m 2 (a (k 13) z1)) fC
def ed:=L v7 (k 183)
def ef:=L v8 (k 31)
def eg:=L fC (m 2 (k 17))
def eh:=L (a (k 104) z1) v4
def bS:=L (m 2 (a (k 52) z1)) fy
def ei:=L v8 (k 38)
def co:=L (a (k 110) z1) v3
def ej:=L v12 (k 141)
def cp:=L (a z0 z1) v6
def ek:=L (a (k 38) z1) v8
def el:=L (a (k 141) z1) v12
def en:=L (s (s (a ft (m 35 v6)) (k 25)) (m 21 v0)) v12
def eo:=E v13 (m 2 (k 128))
def ep:=E v11 v13
def er:=E v13 (m 3 (k 128))
def es:=L (m 2 v13) (m 3 v11)
def et:=L (m 4 (k 128)) v11
def t:Int:=1522405697
def A:Int:=139567346
def B:Int:=180825558
def D:Int:=54113583
def J:Int:=763203691
def b1:Int:=245475582
def b5:Int:=270567915
def b9:Int:=162340749
def ba:Int:=697836730
def bb:Int:=7612028485
def bd:Int:=3816018455
def be:Int:=418702038
def bf:Int:=542476674
def bg:Int:=904127790
def bk:Int:=736426746
def bq:Int:=108227166
def br:Int:=2289611073
def bs:Int:=3044811394
def bt:Int:=4567217091
def bu:Int:=49708879785
def bG:Int:=1128642339
def bH:Int:=377443826
def bI:Int:=4465253909
def bJ:Int:=9941775957
@[reducible] def c0:List FQ.C:=[p [bW,bv] [1,1],p [bv,bW] [1,1]]
@[reducible] def c1:List FQ.C:=[p [dJ,ew,W] [1,1,2],p [eM,eX,f2] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [b0,fj,W,cA] [3,1,1,2],p [e,bM,h,W] [2,1,1,3]]
@[reducible] def c3:List FQ.C:=[p [e,bM,h,dc,di] [2,1,1,3,3],p [b0,dm,dr,dy,dG] [3,2,1,1,2],p [e,bM,h,dK,dP] [2,1,1,3,3]]
@[reducible] def c4:List FQ.C:=[p [dU,dY,cm,ee,em,eu] [2,1,4,2,2,4],p [b0,ev,bD,cq,ey,ez] [2,1,4,5,4,5]]
@[reducible] def c5:List FQ.C:=[p [b0,cr,eA,eB,eC,bT,eD] [7,6,-5,1,9,5,5],p [b0,V,eE,eF,eG,eH] [2,1,1,1,-3,1]]
@[reducible] def c6:List FQ.C:=[p [e,eI,eJ,eK,cs,bU,eL,eN] [10,4,6,2,5,8,2,10],p [e,cr,eO,eP,eQ,eR,eS,eT] [5,6,5,-5,1,3,5,12],p [eU,eV,cm,eW,bj,cq,eY,eZ] [2,5,8,2,2,6,10,2],p [b0,bV,ct,cu,cv,bj,f0,f1] [7,5,6,-5,1,5,5,9]]
@[reducible] def c7:List FQ.C:=[p [cw,f3,f4,f5,f6,bE,bj,f7,f8] [15,18,-15,3,2,2,11,15,27],p [b0,bV,ct,cu,cv,f9,bE,cx,fa] [29,10,12,-10,2,5,5,10,18]]
@[reducible] def c8:List FQ.C:=[p [b0,V,fb,fc,cy,fd,fe,ff,fg,fh] [5,7,3,3,1,1,6,-3,1,5],p [e,V,r,fi,fk,fl,fm,fo,fp,fq] [7,3,1,1,6,3,-3,1,8,3],p [e,fr,cz,cs,bU,fs,bF,cB,cC,cD] [8,6,6,3,12,4,4,6,6,12],p [b0,bK,bL,cE,bD,bE,cF,bT,cG,cH] [38,-10,14,20,36,20,1,72,26,2],p [cw,cI,cJ,cK,cL,cM,bF,bj,cN,cO] [6,-6,12,27,36,8,8,44,6,54],p [b0,bK,bL,bD,bj,bX,bT,cP,cQ,cR] [62,-10,6,4,20,1,32,34,40,2],p [b0,bV,cz,cS,cT,bU,cU,bF,cx,cV] [22,2,-2,4,9,12,10,10,2,18],p [b0,bK,bL,bD,cW,bj,bX,cX,cY,cZ] [110,-10,6,4,16,36,1,2,40,34],p [d0,d1,d2,d3,d4,d5,bF,d6,d7,h] [6,6,12,21,60,10,10,6,6,226]]
@[reducible] def c9:List FQ.C:=[p [e,V,r,d8,d9,da,db,dd,de,df,dg,dh] [19,21,6,21,55,180,60,140,3,30,12,3]]
@[reducible] def c10:List FQ.C:=[p [b2,c,e,r,g,I,x,b,M,j,b6,bw,bc,dj] [4,6089622788,8482696646,25156960308,2070910838,981903926,558269384,981902328,799,216453533,30498224216,216453533,-12637208580,723302232],p [b2,c,e,r,g,x,l,b,M,dk,dl,bc,bE] [1,t,9853456982,5307336151,J,A,B,15494587690,D,7624556054,490951963,-3159302145,8469210765],p [b2,c,r,I,x,l,b,j,bY,b6,bZ,ca,dn,dp] [1,t,20224948368,J,A,B,b1,D,3159302145,9799343399,2177960309,D,5851817599,5334089490],p [b2,c,b4,e,r,V,I,x,l,b,j,b6,ca,dq] [2,bs,6318604290,5385030908,6368101432,2177960309,3704367691,279134692,361651116,490951164,bq,5717091291,bq,3213416527],p [b2,c,e,r,g,x,l,b,j,b6,bw,bc,bx,bl] [1,t,1384246217,5307336151,J,A,B,b1,176851374,7624556054,667803337,-3159302145,490951963,122737791],p [b2,c,b4,e,r,V,I,x,l,b,bz,bc,bx,b7] [5,bb,38122780270,5783906834,16629995343,12768700327,16584718782,ba,bg,1227377910,7408102521,22326269545,7408102521,7678670436],p [b2,c,b4,e,r,g,I,x,l,b,b6,bc,b7] [1,t,216453533,2228900928,6289240077,409500943,353702748,A,B,b1,7408102521,-2942848612,D],p [b2,c,r,g,x,l,b,j,b6,bw,bc,bx,ds,bl] [67,102001181699,341749059947,51134647297,6582519748,12115312386,16446863994,25691504228,503924024533,65506516834,-149382163950,150554709966,1384246217,22065894167],p [b2,c,r,V,I,x,l,b,j,bY,b6,bc,bx,dt] [47,71553067759,416865632707,28434800317,64305373794,1282863118,8498801226,11537352354,2543338401,63416650846,281745478332,33657498271,182144736639,2638401072],p [b2,c,y,r,du,g,I,l,N,b,j,b6,bw,dv] [1,t,697837529,12123905037,3601587424,238593417,524610274,B,A,b1,D,8182826237,193680929,1858786164],p [b2,c,b4,e,dw,g,I,x,l,b,M,bZ,dx] [2,bs,15249112108,4457801856,6289240077,819001886,707405496,279134692,361651116,490951164,bq,8526964965,bI]]
@[reducible] def c11:List FQ.C:=[p [d,c,y,e,cy,dz,g,x,l,b,M,b8,cb,h] [1,t,bG,1875198180,558860779,912563527,J,A,B,b1,D,200,2993829603,bJ],p [d,c,e,g,x,l,b,M,b8,z,dA,dB,dC,dD] [1,t,11473051284,J,A,B,b1,D,200,bG,5987659206,8813133618,bI,4818956657],p [d,c,e,g,I,x,l,b,dE,M,b8,z,cb,dF] [1,t,6300391879,409500943,353702748,A,B,7643798208,7398322626,D,200,bG,bI,2942848612],p [d,e,r,V,I,x,l,b,M,bN,b8,cc,cd,dH] [1,2638401871,1350505063,2059866564,2823070255,A,B,b1,D,t,1522405897,997943201,3598009846,bG],p [d,y,e,r,V,I,x,l,b,j,bN,b8,f,cc,dI] [1,3688199151,2692515454,1278353619,2041828703,2805032394,A,B,b1,D,t,1414178731,D,979905340,2559556812],p [d,c,r,g,b,j,z,U,f,o,i,w,bl,bA,ce] [1,t,1319763423,J,886261390,874688104,11261539380,9435060311,29877705767,11133701095,22015170090,A,820574521,bH,13034454242],p [d,c,y,e,g,b,j,U,f,i,w,h,bh,bA,b3] [3,bt,7414343345,30555864867,br,2658784170,b9,6858353264,22830910731,18228407806,be,29825327871,4923447126,1132331478,27698843844],p [d,c,g,N,b,j,z,U,f,o,i,w,h,bl,ce] [8,12179245576,6105629528,754887652,5580315816,3977954224,55744926874,44152644930,138999032246,45097403031,101387483172,361651116,23789280782,3545045560,40487627342],p [d,c,y,e,g,b,M,U,f,i,w,h,b3,cf,dL] [1,t,3547509282,11880550914,J,1641149042,D,1721030213,5860927369,4837733686,A,bJ,9232947948,bH,1749376208],p [d,c,g,b,j,U,f,q,i,w,h,bh,b3,cf,dM] [4,6089622788,3052814764,6564596168,216454332,1131133349,6401201299,12956233233,60102801334,558269384,39767103828,34349516091,36931791792,1509775304,40741153156],p [d,c,e,g,dN,j,U,f,i,w,h,bh,b3,dO,dQ] [2,bs,17404839240,1526407382,2965737338,bq,5560814622,15220607154,8197955420,279134692,16917814576,9213772760,18465895896,5334867397,6089755049],p [d,c,y,e,g,N,b,j,U,f,i,h,bh,b3,dR] [3,bt,7414343345,2502828321,br,be,1821380094,b9,5183545112,16131678123,11529175198,29825327871,1573830822,14300378628,bf],p [d,c,y,e,g,N,b,j,f,o,i,w,h,bl,bm] [2,bs,48883224210,19178251979,1526407382,188721913,1395078954,23987065418,24627851226,6213397340,49255702052,90412779,19883551914,23878838252,45985153724],p [d,c,g,b,bz,z,f,q,o,i,w,h,b7,bh,dS] [1,t,J,886261390,4442741040,3544514282,-3744904310,4117631167,4616473974,8980715848,A,6397261675,4496854623,6517227121,bH],p [d,c,g,N,b,bz,z,f,q,o,i,h,b7,bh,dT] [6,9134434182,4579222146,837404076,3642760188,6628532089,30548314201,-5791128013,13331048303,14300378628,41741935986,29102341541,6953213587,3723040515,1084953348],p [d,c,y,e,g,b,f,i,w,h,b7,bm,bO,b3,bP] [1,t,6989569708,17043641553,J,1641149042,ba,1395673260,A,bJ,D,5163090639,bH,9232947948,6912466847]]
@[reducible] def c12:List FQ.C:=[p [d,c,g,b,j,z,f,q,i,w,h,bO,b3,bn,bQ] [7,10656839879,5342425837,11488043294,378795081,1131133349,5263652191,24087324844,106876602358,976971422,68461298350,2642106782,64630635636,59828869822,72428151372],p [d,c,y,e,g,b,j,f,q,o,i,w,h,bO,bo] [5,bb,49200553771,4761701705,bd,8205745210,b5,3759751565,16091301212,23082369870,71884706978,ba,bu,1887219130,7885556002],p [d,c,y,e,g,j,f,q,i,w,h,bA,cg,b3,bn] [5,bb,21501709927,50926441445,bd,b5,3759751565,6858353264,34952915186,ba,bu,1887219130,4431306950,46164739740,1347391946],p [d,c,y,e,g,j,f,q,o,i,w,h,bA,cg,bo] [5,bb,49200553771,4761701705,bd,b5,3759751565,16091301212,23082369870,71884706978,ba,bu,1887219130,4431306950,7885556002],p [d,c,r,g,N,b,z,f,o,i,w,b7,bm,ch,ci] [20,30448113940,1719287722929,15264073820,69948695319,13950789540,1918123242069,0xf780b45ee0,334379878156,2126032449056,bg,1082271660,1821081061020,68061476189,988546892259],p [d,c,g,N,b,j,z,f,q,o,i,w,h,dV,bn] [10,15224056970,7632036910,943609565,6975394770,541135830,23502931365,3745064870,23878838252,31066986700,103005480748,452063895,75914828205,53761321921,38745097569],p [d,c,g,N,b,j,z,f,q,o,i,h,bB,ch,bo] [91,138538918427,69451535881,19653842073,55248529518,4924336053,649893996633,24578178126,196393221273,244701930206,834729223144,254807615454,16455125778,6953213587,134747259165],p [d,c,r,g,N,b,z,f,o,i,w,b7,bm,cj,ci] [20,30448113940,1719287722929,15264073820,69948695319,13950789540,1918123242069,0xf780b45ee0,334379878156,2126032449056,bg,1082271660,1821081061020,68061476189,988546892259],p [d,c,g,N,b,b8,z,f,o,w,h,cj,dW,ck,bP] [4,6089622788,3052814764,1849198657,2790157908,108977288088,7267895803,-54488643644,18313814004,B,32499208025,1471754831,57241970091,216454332,121405404068],p [d,c,g,b,z,f,q,i,w,h,dX,b3,ck,bQ,bn] [14,21313679758,10684851674,9765552678,10402338866,3164447265,37120551568,154811098002,632889453,128782524532,1321053391,76419135632,757590162,108644022847,82804204281],p [d,c,y,g,N,b,j,z,f,q,o,i,h,bB,bo] [5,bb,13906427174,bd,ba,3035633490,b5,19662583845,968404645,9950337988,11916982190,41738160242,30046295940,bg,7327286618],p [d,c,y,e,g,b,b8,h,b7,bm,bB,b3,bR,bP] [1,t,5593896248,10344408945,J,607126698,200,bJ,D,bI,B,3650254108,A,4818956657],p [d,c,g,b,j,z,f,q,i,w,h,b3,bR,bQ,bn] [2,bs,1526407382,1395078954,bq,1563353528,560291061,5318396962,22394169570,90412779,18320198386,10917019376,188721913,15706106977,11782788969],p [d,c,y,e,g,b,j,f,q,o,i,h,bB,bR,bo] [5,bb,29661125331,9646558815,bd,3035633490,b5,b5,8415097182,9125635270,34201523558,bu,bg,ba,7187719272],p [d,c,e,g,l,b,M,U,f,bC,o,i,dZ,cl,e0] [6,9134434182,18049774706,4579222146,1084953348,1472853492,324681498,602544143,30016302992,13525392935,19324803084,57622428212,18472566181,5549084002,be],p [d,c,b4,g,l,b,M,U,f,o,i,bp,e1,h,e2] [3,bt,301727191,br,bf,bk,b9,11781543041,37968693435,9662401542,28811214106,2365052163,209351019,36377400414,4717574502]]
@[reducible] def c13:List FQ.C:=[p [d,c,e,g,l,b,j,f,o,i,bp,h,e3,cl,e4] [9,13701651273,34741174741,6868833219,1627430022,2209280238,487022247,43216822059,28987204626,86433642318,42138058421,73485844928,21678927864,58128197106,628053057],p [d,c,l,b,j,f,q,o,i,bp,h,bi,W,bv,e5] [3,bt,bf,bk,b9,-1931169441,9110467506,12488638869,32579530542,4410940423,38423288674,209351019,br,3826320814,5652474654],p [d,c,b4,e,l,b,j,f,q,i,h,bi,W,e6,e7] [5,bb,2922575623,20548460130,bg,1227377910,b5,-3218615735,6858353264,20996180586,56687247085,348918365,bd,8325759246,32208005140],p [d,c,l,b,j,f,q,o,i,h,W,bv,e8,e9,ea] [7,10656839879,1265778906,1718329074,378795081,-29282330250,17713361121,12775889378,12288782584,69592431699,5342425837,10813517153,43327218615,29661125331,976971422],p [d,c,e,l,b,j,f,q,i,bp,h,bi,W,eb,cn] [9,13701651273,49576605362,1627430022,2209280238,8812781493,2532250923,10679884026,47784036150,2131808941,104168853694,628053057,6868833219,8325759246,57974409252],p [d,c,b4,e,l,b,bz,b8,f,h,bi,W,ec,cn,ed] [1,t,1662704581,10968045290,B,b1,3767417179,8930508018,-4465253909,11337449417,69783673,J,3821530762,6441601028,10679884026],p [d,c,b4,e,l,b,j,f,o,i,h,bi,W,ef,cd] [1,t,1662704581,10968045290,B,b1,D,12656231145,3220800514,25312462090,11337449417,69783673,J,13299954292,23563086082],p [d,c,b4,e,g,l,b,j,f,o,i,h,bi,eg,eh] [1,t,1662704581,10204841599,J,B,b1,13354067875,12656231145,3220800514,25312462090,11337449417,69783673,13299954292,23563086082],p [d,c,e,l,N,b,j,f,o,i,bp,h,W,bS,ei] [1,t,20543875168,B,A,b1,D,10144018917,2383396438,20288037634,6881425129,16823201086,J,19376065702,9950337988],p [d,c,l,N,b,j,f,q,i,h,W,co,bS,ej,cp] [85,129404484245,15370172430,15856923905,20865424470,4599654555,20456578460,90516486601,402979086324,845050956345,64872313735,437126990420,37937214321,3993699495,330761710243],p [d,c,e,l,b,j,q,i,h,W,co,bS,ek,el,cp] [5,bb,31443279895,bg,1227377910,b5,4818956657,19275825628,bu,bd,18251270540,3050442917,b5,ba,18331567926],p [d,c,y,e,g,l,b,j,z,U,f,q,o,i,en] [3,bt,8041130920,3791908272,br,bf,bk,b9,29825327871,7885556002,25912518945,4923447126,13849421922,39976601786,be],p [d,y,e,r,V,I,x,l,b,M,U,f,bC,eo,ep] [3,4908332314,7915205613,9733288449,3185770089,5475381162,be,bf,bk,b9,1522405297,4567215891,4414272918,-1522407097,-4567217091],p [d,y,e,r,V,I,x,l,b,M,U,f,bC,er,es] [3,4908332314,7915205613,9733288449,3185770089,5475381162,be,bf,bk,b9,1522405297,4567215891,4414272918,-1400,t],p [d,e,r,V,I,x,l,b,M,bN,z,U,f,bC,et] [3,12823537927,14641620763,3185770089,5475381162,be,bf,bk,b9,3044809994,4908332314,1522405297,4567215891,4414272918,1522407097]]
end _F652_6
private theorem _k100:FQ.allOk 1 _F652_6.c0=true:=by decide +kernel
private theorem _k101:FQ.allOk 2 _F652_6.c1=true:=by decide +kernel
private theorem _k102:FQ.allOk 3 _F652_6.c2=true:=by decide +kernel
private theorem _k103:FQ.allOk 4 _F652_6.c3=true:=by decide +kernel
private theorem _k104:FQ.allOk 5 _F652_6.c4=true:=by decide +kernel
private theorem _k105:FQ.allOk 6 _F652_6.c5=true:=by decide +kernel
private theorem _k106:FQ.allOk 7 _F652_6.c6=true:=by decide +kernel
private theorem _k107:FQ.allOk 8 _F652_6.c7=true:=by decide +kernel
private theorem _k108:FQ.allOk 9 _F652_6.c8=true:=by decide +kernel
private theorem _k109:FQ.allOk 11 _F652_6.c9=true:=by decide +kernel
private theorem _k110:FQ.allOk 13 _F652_6.c10=true:=by decide +kernel
private theorem _k111:FQ.allOk 14 _F652_6.c11=true:=by decide +kernel
private theorem _k112:FQ.allOk 14 _F652_6.c12=true:=by decide +kernel
private theorem _k113:FQ.allOk 14 _F652_6.c13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE6463x167tr6:EvenRules53 128 ⟨11107612636,10344408945,-9941775957,3650254108,4465253909,-7624556054,-4818956657,54113583,1522405697,8753198393,139567346,72598392,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u0:=h.pay.pole.1;have u3:=h.pay.pos;have u5:=h.q.he.2;have u6:=h.q.hv.1;have u8:=h.q.hc;have k0:=h.q.hi;have k7:=h.bi;have k9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩|⟨q1,j1,y0,y7⟩
   ·exact FQ.g13 _k110 0 u8 k0 u6 k7 k9 u3 un yn ay erz az q2 q1
   ·rcases step53 w (0) with q0|q0
    ·exact FQ.g13 _k110 1 u8 k0 u6 k7 u3 u0 un yn ezr kwz q2 q0
    ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
     ·exact FQ.g13 _k110 2 u8 u6 k9 u3 u0 un ay ez erz kz j1 q0 q5
     ·exact FQ.g13 _k110 3 u8 u5 k0 u6 h.b0 k9 u3 u0 un ay erz j1 q5
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·exact FQ.g13 _k110 4 u8 k0 u6 k7 u3 u0 un ay erz az q2 j1 q0
    ·exact FQ.g13 _k110 5 u8 u5 k0 u6 h.b0 k9 u3 u0 un ya q2 j1 q0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·exact FQ.g13 _k110 4 u8 k0 u6 k7 u3 u0 un ay erz az q2 j1 q0
    ·exact FQ.g13 _k110 6 u8 u5 k0 u6 k7 k9 u3 u0 un erz q2 q0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·exact FQ.g13 _k110 4 u8 k0 u6 k7 u3 u0 un ay erz az q2 j1 q0
    ·exact FQ.g13 _k110 6 u8 u5 k0 u6 k7 k9 u3 u0 un erz q2 q0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·exact FQ.g13 _k110 7 u8 u6 k7 u3 u0 un ay erz az q2 j1 y7 q0
    ·exact FQ.g13 _k110 5 u8 u5 k0 u6 h.b0 k9 u3 u0 un ya q2 j1 q0
   ·exact FQ.g13 _k110 8 u8 u6 h.b0 k9 u3 u0 un ay ez erz q2 j1 y7
  ·exact FQ.g13 _k110 9 u8 h.q.he.1 u6 h.q.hv.2 k7 k9 u0 h.pay.floor un ay erz az q2
  ·exact FQ.g13 _k110 10 u8 u5 k0 h.q.hK k7 k9 u3 u0 un yn kz q2
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q2|q2
  ·rcases h.vCases with q1|⟨q1,j1,y0,y7,m0,m1⟩
   ·exact FQ.g14 _k111 0 h.q.hc h.q.he.1 h.q.hi h.q.hr h.q.hs h.bi h.pay.pos h.pay.pole.1 un yn hg hw q1
   ·exact FQ.g14 _k111 1 h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un yn hg ie q2 q1 y0 y7
  ·exact FQ.g14 _k111 2 h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un uv yn hg ie hw q2
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u0:=h.pay.pole.1;have u2:=h.pay.floor;have u3:=h.pay.pos;have u4:=h.q.he.1;have u5:=h.q.he.2;have u6:=h.q.hv.1;have u7:=h.q.hv.2;have u8:=h.q.hc;have k0:=h.q.hi;have k7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
  ·rcases step53 r (102) with q1|q1
   ·rcases splitGap53 h.q.hp (by decide) (50) with q0|q0
    ·exact False.elim (FQ.f9 _k108 0 u5 u6 u7 h.q.ha h.b0 h.so hg high.eq q2 q0)
    ·exact False.elim (FQ.f9 _k108 1 u6 h.q.ha h.b0 h.so hg ie high.eq q2 q1 q0)
   ·rcases splitGap53 h.q.hp (by decide) (51) with q0|q0
    ·exact FQ.g14 _k111 3 k0 u6 h.b0 h.so u3 u0 un yn cm hg q2 q1 q0
    ·exact FQ.g14 _k111 4 u4 k0 u6 h.b0 h.so u3 u0 un ay cm hg high.eq q2 q0
  ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨q0,j3⟩|⟨q0,j3,o7,o4⟩|⟨q0,j3,o7,o4⟩|⟨q0,j3,o7,o4,w4⟩|⟨q0,j3,o7,o4,w4⟩
    ·rcases h.cash67 with q5|⟨q5,y3⟩
     ·exact False.elim (FQ.f1 _k100 0 q0 q5)
     ·rcases h.vCases with q4|⟨q4,y5,o6,o1,w1,x0⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
       ·rcases splitGap53 h.q.hp (by decide) (43) with q6|q6
        ·rcases splitGap53 h.modT (by decide) (42) with q3|q3
         ·rcases step53 p (146) with q8|q8
          ·exact False.elim (FQ.f11 _k109 0 u4 u6 un ie lm high.eq q2 q1 y3 q6 q3 q8)
          ·rcases step53 k (106) with q9|q9
           ·exact FQ.g14 _k111 5 u8 u6 k7 un ay ie lm high.eq q2 q1 y3 q7 q3 q9
           ·exact FQ.g14 _k111 6 u8 u4 k0 k7 un ay lm high.eq q1 y3 q4 q6 q3 q9
         ·rcases step53 k (106) with q8|q8
          ·exact FQ.g14 _k111 7 u8 k7 u2 un ay ie lm high.eq q2 q1 y3 q4 q7 q8
          ·rcases step53 T (173) with q9|q9
           ·rcases step53 w (171) with j0|j0
            ·exact FQ.g14 _k111 8 u8 u4 k0 k7 un yn lm high.eq q1 y3 q4 q8 q9 j0
            ·exact FQ.g14 _k111 9 u8 k7 un ay lm high.eq high.w5 q1 y3 q4 q6 q8 q9 j0
           ·rcases splitGap53 h.modT (by decide) (43) with j0|j0
            ·exact FQ.g14 _k111 10 u8 k0 k7 av ay lm high.eq q1 y3 q4 q6 q8 q9 j0
            ·exact FQ.g14 _k111 11 u8 u4 k0 k7 u2 un ay lm high.eq q1 q4 q6 q8 j0
        ·exact FQ.g14 _k111 12 u8 u4 k0 k7 u2 un ay high.eq q2 q1 y3 q4 q7 q6
       ·rcases splitGap53 h.q.hp (by decide) (43) with q6|q6
        ·rcases splitGap53 h.modT (by decide) (45) with q3|q3
         ·exact FQ.g14 _k111 13 u8 k7 un ya ie high.eq high.w5 q2 q1 y3 q4 q7 q6 q3
         ·exact FQ.g14 _k111 14 u8 k7 u2 un ya ie high.eq high.w5 q2 q1 q4 q7 q6 q3
        ·rcases step53 T (168) with q3|q3
         ·rcases step53 k (106) with q8|q8
          ·exact False.elim (FQ.f7 _k106 0 u6 u7 ie high.w5 q2 q1 q6 q8)
          ·rcases splitGap53 h.q.hp (by decide) (44) with q9|q9
           ·rcases step53 w (173) with j0|j0
            ·exact FQ.g14 _k111 15 u8 u4 k0 k7 un high.eq q1 y3 q4 q7 q6 q3 q8 j0
            ·exact FQ.g14 _k112 0 u8 k7 un ay ie high.eq high.w5 q1 y3 q4 q3 q8 q9 j0
           ·exact FQ.g14 _k112 1 u8 u4 k0 k7 un ay high.eq high.w5 q2 q1 y3 q4 q3 q9
         ·rcases splitGap53 h.modT (by decide) (42) with q8|q8
          ·rcases h.uCases with q9|⟨q9,t1,x2,x8,x9⟩
           ·exact False.elim (FQ.f2 _k101 0 q3 q8 q9)
           ·rcases step53 k (106) with j0|j0
            ·exact False.elim (FQ.f7 _k106 0 u6 u7 ie high.w5 q2 q1 q6 j0)
            ·rcases splitGap53 h.q.hp (by decide) (44) with j4|j4
             ·exact FQ.g14 _k112 2 u8 u4 k0 k7 ay high.eq high.w5 q1 y3 q4 q8 q9 j0 j4
             ·exact FQ.g14 _k112 3 u8 u4 k0 k7 ay high.eq high.w5 q2 q1 y3 q4 q8 q9 j4
          ·rcases step53 p (132) with q9|q9
           ·rcases step53 a (5) with j0|j0
            ·exact FQ.g14 _k112 4 u8 u6 k7 u2 un ie high.eq q2 q1 y3 q7 q6 q9 j0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j4|j4
             ·exact False.elim (FQ.f2 _k101 1 ay j0 j4)
             ·rcases step53 r (88) with j2|j2
              ·exact False.elim (FQ.f7 _k106 1 u6 hg ie high.eq high.w5 q6 j0 j2)
              ·rcases splitGap53 h.q.hp (by decide) (44) with j5|j5
               ·exact FQ.g14 _k112 5 u8 k7 u2 un ay ie high.eq high.w5 q2 q1 y3 q4 j2 j5
               ·exact FQ.g14 _k112 6 u8 k7 u2 un ay ie high.eq high.w5 q2 q1 q4 q8 q9 j5
           ·rcases step53 k (106) with j0|j0
            ·exact False.elim (FQ.f7 _k106 0 u6 u7 ie high.w5 q2 q1 q6 j0)
            ·rcases step53 p (134) with j4|j4
             ·rcases step53 a (5) with j2|j2
              ·exact FQ.g14 _k112 7 u8 u6 k7 u2 un ie high.eq q2 q1 y3 q7 q6 j4 j2
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j5|j5
               ·exact False.elim (FQ.f2 _k101 1 ay j2 j5)
               ·rcases step53 w (173) with j6|j6
                ·exact FQ.g14 _k112 8 u8 k7 u2 un hg ie high.eq q2 y3 q4 j4 j2 j5 j6
                ·rcases splitGap53 h.q.hp (by decide) (44) with j7|j7
                 ·exact FQ.g14 _k112 9 u8 k7 un ie high.eq high.w5 q1 y3 q4 q9 j0 j5 j6 j7
                 ·exact FQ.g14 _k112 10 u8 u4 k7 u2 un ay ie high.eq high.w5 q2 q1 q4 q8 j7
             ·rcases step53 w (173) with j2|j2
              ·exact FQ.g14 _k112 11 u8 u4 k0 k7 un hg q4 q7 q6 q8 j0 j4 j2
              ·rcases splitGap53 h.q.hp (by decide) (44) with j5|j5
               ·exact FQ.g14 _k112 12 u8 k7 un ay ie high.eq high.w5 q1 y3 q4 j0 j4 j2 j5
               ·exact FQ.g14 _k112 13 u8 u4 k0 k7 un ay high.eq high.w5 q2 q1 q4 q8 j4 j5
      ·exact False.elim (FQ.f1 _k100 0 q0 w1)
    ·exact FQ.g14 _k112 14 u8 k0 k7 u0 un yn lm high.eq high.w2 q2 q1 j3 o7 o4
    ·rcases h.vCases with q5|⟨q5,y3,o5,o0,t7,m3⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,y5⟩|q4|⟨q4,y5,o6,o1⟩|⟨q4,y5,o6,o1⟩
      ·exact False.elim (FQ.f1 _k100 1 q0 q4)
      ·exact FQ.g14 _k112 15 u8 u5 k7 u0 un yn lm high.eq q2 q1 j3 o4 q5 q4
      ·exact FQ.g14 _k113 0 u8 k0 k7 u0 un ay high.eq q2 q1 j3 q5 y5 o6 o1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (17) with q7|q7
       ·rcases step53 r (104) with q6|q6
        ·rcases splitGap53 h.q.hp (by decide) (51) with q3|q3
         ·rcases step53 b (0) with q8|q8
          ·rcases step53 i (0) with q9|q9
           ·rcases step53 a (31) with j0|j0
            ·rcases step53 r (102) with j4|j4
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (14) with j2|j2
              ·rcases splitGap53 h.q.hp (by decide) (50) with j5|j5
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (13) with j6|j6
                ·rcases step53 k (109) with j7|j7
                 ·rcases splitGap53 h.q.hp (by decide) (48) with j9|j9
                  ·rcases step53 a (20) with y4|y4
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (9) with y6|y6
                    ·rcases splitGap53 h.q.hp (by decide) (47) with y8|y8
                     ·rcases step53 k (108) with o9|o9
                      ·exact FQ.g14 _k113 1 u8 u0 un ay high.eq high.w5 q2 q1 j3 q5 o1 q8 q9 o9
                      ·exact FQ.g14 _k113 2 u8 u5 k0 u0 un ay high.eq high.w5 q1 q5 o1 q8 y8 o9
                     ·exact False.elim (FQ.f9 _k108 2 k0 ay high.eq q2 q1 j3 q5 j7 y6 y8)
                    ·rcases step53 r (96) with y8|y8
                     ·exact False.elim (FQ.f8 _k107 0 ya hg high.eq high.w5 j3 q5 q9 y6 y8)
                     ·exact False.elim (FQ.f5 _k104 0 high.eq q2 q1 j7 y4 y8)
                   ·rcases step53 p (244) with y6|y6
                    ·exact False.elim (FQ.f9 _k108 3 u5 high.eq high.w5 q2 q1 q5 o1 q9 j9 y6)
                    ·exact FQ.g14 _k113 3 u8 u0 un ay high.eq high.w5 q2 q1 q5 q8 q9 j9 y4 y6
                  ·exact False.elim (FQ.f7 _k106 2 high.w5 q2 q1 j3 q5 q9 j7 j9)
                 ·exact FQ.g14 _k113 4 u8 k0 u0 un ay high.eq high.w5 q1 j3 q5 o1 q8 j6 j7
                ·rcases step53 k (109) with j7|j7
                 ·exact False.elim (FQ.f9 _k108 4 ya high.eq high.w5 q2 q1 j3 q5 q9 j6 j7)
                 ·rcases step53 p (196) with j9|j9
                  ·exact False.elim (FQ.f9 _k108 5 u5 high.eq high.w5 q1 q5 o1 q9 j5 j7 j9)
                  ·rcases step53 w (183) with y4|y4
                   ·exact FQ.g14 _k113 5 u8 u5 k0 u0 un ya hg high.eq q5 o1 q8 j6 j7 y4
                   ·exact False.elim (FQ.f5 _k104 1 u5 high.w5 q1 q9 j5 y4)
               ·exact False.elim (FQ.f4 _k103 0 k0 j3 q5 j4 j5)
              ·rcases step53 p (181) with j5|j5
               ·rcases splitGap53 h.q.hp (by decide) (50) with j6|j6
                ·exact False.elim (FQ.f7 _k106 3 u5 ya hg high.eq high.w5 q9 j2 j6)
                ·exact False.elim (FQ.f4 _k103 0 k0 j3 q5 j4 j6)
               ·rcases splitGap53 h.q.hp (by decide) (50) with j6|j6
                ·exact False.elim (FQ.f7 _k106 3 u5 ya hg high.eq high.w5 q9 j2 j6)
                ·exact False.elim (FQ.f4 _k103 0 k0 j3 q5 j4 j6)
             ·exact FQ.g14 _k113 6 u8 u5 k0 u0 un ay high.eq q2 q1 q5 o1 q8 j0 j4
            ·exact False.elim (FQ.f6 _k105 0 u5 hg high.eq high.w5 q3 q9 j0)
           ·exact False.elim (FQ.f3 _k102 0 u5 j3 q5 q9)
          ·exact False.elim (FQ.f4 _k103 1 u5 k7 j3 q5 q8)
         ·exact False.elim (FQ.f4 _k103 2 k0 j3 q5 q6 q3)
        ·exact FQ.g14 _k113 7 u8 u5 k0 k7 u0 un ay high.eq q2 q1 q5 o1 q7 q6
       ·rcases step53 b (0) with q6|q6
        ·rcases step53 p (132) with q3|q3
         ·rcases step53 k (110) with q8|q8
          ·exact False.elim (FQ.f9 _k108 6 u5 ya high.eq high.w5 q2 q1 j3 q5 q7 q8)
          ·rcases splitGap53 h.q.hp (by decide) (52) with q9|q9
           ·exact False.elim (FQ.f9 _k108 7 u5 high.eq high.w5 q1 j3 q5 o1 q3 q8 q9)
           ·rcases step53 i (0) with j0|j0
            ·exact False.elim (FQ.f9 _k108 8 u2 high.eq high.w5 q2 q1 j3 q5 q3 q8 j0)
            ·exact False.elim (FQ.f3 _k102 0 u5 j3 q5 j0)
         ·rcases step53 k (110) with q8|q8
          ·exact False.elim (FQ.f9 _k108 6 u5 ya high.eq high.w5 q2 q1 j3 q5 q7 q8)
          ·rcases splitGap53 h.q.hp (by decide) (52) with q9|q9
           ·exact False.elim (FQ.f8 _k107 1 u5 ya hg high.eq high.w5 j3 q5 q7 q9)
           ·rcases step53 a (38) with j0|j0
            ·exact FQ.g14 _k113 8 u8 k0 u0 u2 un ay high.eq q2 q1 j3 q5 q6 q9 j0
            ·rcases step53 p (141) with j4|j4
             ·rcases step53 e (0) with j2|j2
              ·exact False.elim (FQ.f3 _k102 1 k0 j3 q5 j2)
              ·exact FQ.g14 _k113 9 u8 u0 u2 un ay high.eq high.w5 q1 q5 q6 q8 q9 j4 j2
             ·rcases step53 e (0) with j2|j2
              ·exact False.elim (FQ.f3 _k102 1 k0 j3 q5 j2)
              ·exact FQ.g14 _k113 10 u8 k0 u0 un ay high.w5 q1 q5 q6 q8 q9 j0 j4 j2
        ·exact False.elim (FQ.f4 _k103 1 u5 k7 j3 q5 q6)
     ·exact False.elim (FQ.f6 _k105 1 u5 k0 high.w2 o7 q5 y3)
    ·exact FQ.g14 _k113 11 u8 u4 k0 k7 u0 un ay ie lm high.eq high.w5 q2 q1 o4
    ·exact FQ.g14 _k113 11 u8 u4 k0 k7 u0 un ay ie lm high.eq high.w5 q2 q1 o4
   ·exact FQ.g14 _k113 12 u4 k0 u6 h.b0 h.so u3 u0 un yn lm high.eq high.w2 q1 j1
   ·exact FQ.g14 _k113 13 u4 k0 u6 h.b0 h.so u3 u0 un yn lm high.eq high.w2 q1 j1
   ·exact FQ.g14 _k113 14 k0 u6 h.b0 h.so u3 u0 un yn cm ie lm high.eq high.w2 j1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE6463x167tr6

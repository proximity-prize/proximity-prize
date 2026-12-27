import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F645_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def ih:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def ii:=m 4 (a (s v3 v4) v7)
def ij:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def ik:=a (a (a (a (a (a (a (m 15720087338 (s v0 v1)) (m 15720087338 v1)) (m (-29999997000) v2)) (m (-1313537963) v3)) (m 23995711741 (s v4 v5))) (m (-22682173378) v6)) (m (-1313538163) (s v7 v5))) (m 693533151 v8)
def il:=s (m 8 v3) (m 4 v7)
def im:=m 2 (k 512)
def io:=a (a ih (k 21)) (m 15 v15)
def ip:=a (a ih (k 31)) (m 15 v15)
def iq:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def ir:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def it:=m 3 (k 512)
def iu:=m 5 (a (a il v16) v6)
def iv:=m 4 (a (s v4 v7) v5)
def iw:=m (-2) (k 512)
def ix:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def iy:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def iz:=m 4 (a (s v0 v1) v2)
def iA:=m 4 v11
def iB:=s (s (s (a iu (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def iC:=s (a (m 3 v6) v2) (m 2 v0)
def iD:=s (s il (k 34)) (m 31 v0)
def iE:=s v4 v6
def iF:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def iG:=m 5 (k 512)
def iH:=m (-6) (k 512)
def iI:=m (-3) (k 512)
def iJ:=s v10 (m 2 v5)
def iK:=m 2 v11
def iL:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def iM:=s iA (m 2 (a v4 v0))
def fR:=L (k 2) v0
def f3:=L v0 z0
def gN:=L im v0
def hB:=E v0 (k 512)
def fc:=L (k 512) v0
def fd:=L (m 4 v0) v1
def hX:=L v1 (k 512)
def i4:=L v1 im
def ib:=L v1 it
def cf:=L v0 z1
def gs:=L (k 2) v1
def gx:=L (s v1 v0) (m 2 z0)
def gz:=L (a (s v0 (m 2 v1)) z1) v2
def gB:=L v2 (s v0 (m 2 v1))
def gD:=L im iz
def gE:=L iz (k 512)
def fX:=E iz im
def g0:=L it iz
def gH:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def gJ:=L v1 z0
def gO:=L (a z0 z1) v2
def g6:=L (k 512) v1
def g8:=E v2 (s (a (m 2 v1) v3) v4)
def h2:=E (m 4 (a (s v5 v4) v2)) it
def h9:=L (s v4 v0) (m 2 (k 230))
def ga:=E v3 z1
def gc:=L (k 4) (s (m 2 v5) v2)
def hs:=E (m 4 (a (s v5 v4) v2)) iG
def hy:=L (s v4 v0) (m 2 (k 179))
def b1:=L z0 v1
def hC:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def hD:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def hE:=E v4 z1
def hF:=E v5 z1
def cB:=L (a v2 v1) z1
def cn:=L z0 v3
def hG:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def hH:=E v5 im
def hI:=L (s v4 v0) (m 2 (k 340))
def hJ:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v2)) v0)
def hK:=E v4 im
def hL:=L (k 3) v5
def hM:=L (s v3 v0) (m 2 (k 341))
def I:=L z0 v0
def e1:=L (a v1 v0) z1
def l:=L z0 v2
def hN:=L (n v1) v3
def hO:=L (a (a (s (s (s (m 8 v3) (m 4 v4)) (k 34)) (m 31 v1)) v2) v5) v6
def hP:=L (a v1 v0) v5
def hQ:=L v6 (k 20429)
def hR:=L v4 (n (k 5126))
def e2:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fe:=L (s (m 2 v5) (m 2 v2)) v6
def ff:=L v5 (a v7 v2)
def hS:=E iv (k 512)
def fg:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def hT:=E iv im
def hU:=L it iv
def hV:=L (m 2 v2) v3
def hW:=L (a (s (m 5 (s (s (s (m 8 v4) (m 4 v5)) (k 34)) (m 31 v1))) (m 40 v6)) (k 66)) (m 3 (a (a v7 (m 8 v3)) (m 4 v2)))
def hY:=L v3 z0
def hZ:=L v5 (n (k 5126))
def i0:=L v7 (k 20433)
def i1:=L (m 512 (a (n (k 49)) z1)) (m 4 (a iE v5))
def gl:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def fh:=L (k 512) v6
def gm:=L (a v7 z1) v5
def gn:=E v5 (s (a (m 2 v6) v2) v7)
def i2:=E iv (m 0 (k 512))
def i3:=E iv (m 1 (k 512))
def o:=L z0 v4
def go:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def gp:=L (k 512) v7
def gq:=E v6 (s (a (m 2 v7) v3) v8)
def i5:=E (m 4 (a (s v5 v8) v6)) it
def i6:=L (s v8 v0) (m 2 (k 229))
def i7:=E (m 4 (a (s v5 v8) v6)) iG
def i8:=L (s v8 v0) (m 2 (k 178))
def i9:=E v5 (s (a (m 2 v6) v7) v8)
def ia:=E (m 4 (a (s v4 v8) v5)) iG
def ic:=L (s v8 v0) (m 2 (k 179))
def ie:=L (k 3) v7
def h:=T (a (a (a (a (a (a ik (m 1098117631 v9)) (m 1634626723 v10)) (m 10 v11)) (m 1290930650 v12)) (m 276697135 v13)) (m 878825125 v14)) z0
def b:=L z0 v8
def j:=L z0 v6
def bF:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def r:=L z0 v11
def J:=L z0 v9
def b6:=L z0 v5
def c:=L (m 2 v5) v10
def cM:=L (a v6 v5) (a v4 v0)
def N:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def gr:=E (a (s v3 v4) v7) z0
def d:=L z0 v12
def bq:=L z0 v13
def ig:=L z0 v14
def bb:=L (k 512) v11
def bX:=L (m 0 (k 512)) v14
def i:=L (n (k 512)) v12
def cN:=L v5 z1
def bm:=L (a v2 v5) z1
def cQ:=L v5 (a v3 v0)
def q:=L (a (a v6 v0) v2) z1
def f4:=L z0 (a (a v3 v7) v0)
def fS:=L ii (n (k 512))
def f5:=L (m 3 ii) v13
def gu:=L iw v14
def g:=L v6 z1
def gv:=L ii iw
def gw:=L (a iH (m 1 ii)) v14
def d4:=L (a (a iD v15) v6) v9
def cR:=L (a v2 (m 3 v5)) v15
def U:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def A:=E ii (k 512)
def M:=L (m (-4) (k 512)) v13
def cs:=L (s (a (a (s (m 5 (a (a il v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def z:=L iI v14
def gy:=L iJ (m 4 (k 258))
def W:=L (a v0 v2) z1
def fT:=L z0 v15
def gA:=L (m 4 (a (k 258) z1)) iJ
def d5:=L (s (m 2 v7) (m 2 v0)) v15
def bD:=L (s (a (s (m 5 (a (a il v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def ba:=L v15 (a (a (m 2 v4) v0) z1)
def f:=L v10 z0
def dI:=L v3 (s v15 (m 2 v7))
def cS:=L (a v4 (m 2 v7)) (m 2 v15)
def dJ:=L (s ij (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bP:=L v15 z1
def fU:=L z0 (a io iL)
def cT:=L v7 (a v4 v0)
def f6:=L z0 (a io iF)
def d6:=L z0 (a io iy)
def fV:=L z0 (a (m 6 io) iq)
def fW:=L z0 (a (m 12 io) ir)
def D:=L z0 v10
def ce:=L (s ij (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dK:=L z0 (a ip iL)
def dL:=L z0 (a ip iF)
def gC:=L z0 (a io (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def d7:=L z0 (a ip iy)
def dM:=L z0 (a (m 6 ip) iq)
def dN:=L z0 (a (m 12 ip) ir)
def dO:=L (s ij (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def ch:=L (s ij (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def ci:=L (s ij (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bQ:=E ii im
def bW:=L (m (-8) (k 512)) v13
def bg:=L iH v14
def cj:=L it ii
def ct:=L (m (-12) (k 512)) v13
def e:=T (a (a (a (a (a (a (a (a ik (m 120 v6)) (m 1098117631 v9)) (m 1634626723 v10)) (m (-12926947363) v11)) (m 10 v12)) (m 1290930650 v13)) (m 276697135 v14)) (m 878825125 v15)) z0
def B:=L (n (k 512)) v13
def ck:=L (n v0) v3
def cU:=L (a (s (m 5 iD) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bR:=L (a (m (-12) (k 512)) (m 3 ii)) v14
def bL:=L (s iK v0) v4
def bS:=L (a iH (m 1 ii)) v15
def b5:=E v11 (k 512)
def dP:=L ii (m 512 (n (k 49)))
def gF:=L v7 (n (k 5126))
def f7:=L (m 512 (a (n (k 49)) z1)) ii
def fY:=L (a (k 20429) z1) v9
def fZ:=L (a (n (k 5126)) z1) v7
def bx:=L v2 z0
def bz:=L (s v11 (k 512)) v8
def b0:=L (a v0 v2) v6
def bT:=L (m (-12) (k 512)) v14
def bj:=L iH v15
def cu:=L im v11
def bE:=E v8 v11
def cV:=E v11 it
def cW:=L iK (m 3 v8)
def dQ:=L (m 4 (k 512)) v11
def dR:=L (m 4 (k 512)) v8
def dS:=L v11 v4
def dT:=L (a (k 512) v6) v4
def gG:=L im ii
def g1:=L (s (m 3 ii) (m 15 (k 512))) v14
def g2:=L v6 v4
def bp:=E v3 (s v4 v7)
def bA:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def d8:=L (m 4 (k 512)) v13
def cv:=L (m 9 (k 512)) v14
def cX:=L (m 6 (k 512)) v15
def d9:=E v2 z1
def cw:=L v5 z0
def gI:=L (m 2 (a z0 z1)) iE
def g3:=E ii it
def dU:=L (m (-4) (k 512)) v15
def gK:=L (m 2 (a (k 230) z1)) iE
def g4:=E ii iG
def cY:=L (m 0 (k 512)) v15
def gL:=L (m 2 (a (k 179) z1)) iE
def bk:=L z0 v16
def bn:=L (a (a iD v16) v6) v9
def gM:=L v9 (k 20433)
def f8:=E v16 z1
def bU:=E v11 im
def b2:=L (a v2 (m 3 v5)) v16
def gP:=L (a (s iu (m 18 v10)) (m 10 v5)) v9
def gQ:=L ii z0
def da:=L (a iK v16) (a v7 v4)
def f9:=L v7 v4
def gR:=L iG ii
def cl:=L (m (-4) (k 512)) v14
def db:=L (m 7 (k 512)) ii
def g5:=L (m (-5) (k 512)) v14
def dc:=L iM v16
def gS:=L v16 (k 512)
def dV:=L im v13
def g7:=L im v14
def gT:=L v16 im
def fa:=L v16 (s iA (k 512))
def gU:=L (m 2 v5) (a v4 v0)
def dd:=L (s (a (a (s iu (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def gV:=L z1 v5
def gW:=L (k 3) v16
def cx:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def gX:=L (a v4 z1) v7
def V:=E v7 (s (a iK v16) v4)
def gY:=L (m (-9) (k 512)) v14
def gZ:=L (m 2 (a (k 229) z1)) iE
def h0:=E ii (m 4 (k 512))
def bs:=L iw v15
def bt:=G (m 2 (s (m 3 v4) iK)) (a (m 3 (s v16 v0)) v6)
def bZ:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cK:=E ii (m 6 (k 512))
def cy:=L iI v15
def h1:=L iJ (m 4 (k 174))
def h3:=L (m 4 (a (k 174) z1)) iJ
def cL:=L iC ix
def cm:=L (s iB (m 20 ix)) (m 2 v9)
def h4:=L v9 (k 1653)
def h5:=L (a (k 1653) z1) v9
def h6:=L v3 (k 426)
def h7:=L (a (k 426) z1) v3
def h8:=L (k 2) iC
def dW:=L (s iB (m 20 iC)) (m 2 v9)
def de:=L ix z0
def df:=L (s (s (a iu (m 35 v6)) (k 25)) (m 21 v0)) v9
def dX:=L (m (-8) (k 512)) v14
def fb:=L (m 5 v7) (a (a (s (a iA (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dY:=L (m 8 (k 512)) ii
def ha:=L ii (m 9 (k 512))
def hb:=E ii (m 10 (k 512))
def cz:=L (m 11 (k 512)) ii
def g9:=L (m 2 (a (k 340) z1)) iE
def hc:=L (a (k 355) z1) v10
def hd:=L (m 2 (a (k 341) z1)) iE
def he:=L v9 (k 798)
def hf:=L v16 z0
def hg:=L (a (k 798) z1) v9
def gb:=L (a z0 z1) v16
def hh:=L v3 (k 725)
def hi:=L (a (k 725) z1) v3
def hj:=L ii (m 15 (k 512))
def hk:=E ii (m 16 (k 512))
def hl:=L (m 17 (k 512)) ii
def cA:=L (m 4 (s (s (a v16 iK) v7) v4)) v17
def hm:=L v17 (k 512)
def hn:=L v17 im
def ho:=L v17 it
def dZ:=L (m 2 v2) v4
def dg:=L (s v17 (k 512)) v13
def hp:=L (s v16 v17) (a (m 2 v4) (m 2 v0))
def gd:=L z0 (s v16 v17)
def hq:=L (k 2) v10
def hr:=L (s v16 (k 512)) v13
def gf:=L (a iw (m 2 v16)) v15
def e0:=L (a iI (m 3 v17)) v14
def gg:=L iM v17
def ht:=L iA v13
def hu:=L iA v16
def hv:=L (s v16 v17) v16
def hw:=L (m 2 (a (k 178) z1)) iE
def gh:=L (a iw (m 2 v17)) v15
def gi:=L (a iI (m 3 v18)) v14
def hx:=L (m 4 (s (s (a v16 iK) v7) v4)) v18
def gj:=L iM v18
def gk:=L (a iw (m 2 v18)) v15
def hz:=L v18 (s iA (k 512))
def hA:=L iA v18
def t:Int:=1106788540
def w:Int:=2774132604
def x:Int:=3515300500
def y:Int:=5163722600
def b3:Int:=15491167800
def b4:Int:=200
def b7:Int:=10545901500
def b8:Int:=120
def b9:Int:=3320365620
def bc:Int:=38825840264
def bd:Int:=4392470524
def be:Int:=45364347156
def bf:Int:=2196235262
def bh:=-20648814657
def bi:Int:=8322397812
def bl:Int:=800
def bo:Int:=3294352893
def br:Int:=21962352620
def bu:Int:=3872791950
def bv:Int:=830091405
def bw:Int:=95248590312
def bB:Int:=13177411572
def bC:Int:=2636475375
def bG:Int:=1098117631
def bH:Int:=17576502500
def bI:Int:=2080599453
def bJ:Int:=25818613000
def bK:Int:=5533942700
def bM:Int:=34023260467
def bN:Int:=4903880169
def bO:Int:=90728695912
def bV:Int:=3940613889
def bY:Int:=272186083736
def ca:Int:=116477520792
def cb:Int:=136093041468
def cc:Int:=140411967216
def cd:Int:=19615520676
def cg:Int:=6538506892
def co:Int:=1634626723
def cp:Int:=32692534460
def cq:Int:=3940614289
def cr:Int:=90728694312
def cC:Int:=10327445200
def cD:Int:=13870663020
def cE:Int:=20648814657
def cF:Int:=2213577080
def cG:Int:=51932037771
def cH:Int:=5395968749
def cI:Int:=65887058660
def cJ:Int:=7030601000
def cO:Int:=131774116520
def cP:Int:=272186082936
def cZ:Int:=108354541084
def d0:Int:=263548233840
def d1:Int:=2879283832
def d2:Int:=43924705240
def d3:Int:=43924706040
def dh:=-13870663020
def di:Int:=107022719632
def dj:Int:=1098117611
def dk:Int:=1129657433
def dl:Int:=13177411692
def dm:Int:=13860460142
def dn:Int:=194129201320
def dp:Int:=194872130112
def dq:Int:=226821735780
def dr:Int:=237085156352
def ds:Int:=257611997496
def dt:Int:=32943528930
def du:Int:=335193857764
def dv:Int:=35100927384
def dw:Int:=363149959484
def dx:Int:=38780842089
def dy:Int:=42215659024
def dz:Int:=453643465160
def dA:Int:=52709647088
def dB:Int:=5548265208
def dC:Int:=55627768528
def dD:Int:=68046520734
def dE:Int:=7114731640
def dF:Int:=733666204248
def dG:Int:=87813877864
def dH:Int:=931056663936
def e3:=-123892887942
def e4:=-272186083736
def e5:=-8322397812
def e6:Int:=0xfea3955db8
def e7:Int:=1067209946
def e8:Int:=10981176310
def e9:Int:=118542578176
def ea:Int:=127833501831
def eb:Int:=128805998748
def ec:Int:=13135379630
def ed:Int:=132531072568
def ee:Int:=147760877084
def ef:Int:=16346267230
def eg:Int:=16601828100
def eh:Int:=16644795624
def ei:Int:=167296158740
def ej:Int:=17550463692
def ek:Int:=176061417315
def el:Int:=181457387824
def em:Int:=181457391824
def en:Int:=19225551062
def eo:Int:=197661175980
def ep:Int:=21091803000
def er:Int:=21107829512
def es:Int:=226821732580
def et:Int:=22682173578
def eu:Int:=24967193436
def ev:Int:=2736801558
def ew:Int:=2757843801
def ey:Int:=2766971350
def ez:Int:=28323375816
def eA:Int:=308838297101
def eB:Int:=30982335600
def eC:Int:=31637704500
def eD:Int:=359999956960
def eE:Int:=41611989060
def eF:Int:=417519886656
def eG:Int:=418542537776
def eH:Int:=4268839784
def eI:Int:=441236374846
def eJ:Int:=45364347956
def eK:Int:=46473503400
def eL:Int:=52729507500
def eM:Int:=57519922656
def eN:Int:=59526035464
def eO:Int:=658870587400
def eP:Int:=6640731240
def eQ:Int:=68046519774
def eR:Int:=6935331510
def eS:Int:=77455839000
def eT:Int:=77651680528
def eU:Int:=81388131770
def eV:Int:=8352886948
def eW:Int:=8788251250
def eX:Int:=90728691912
def eY:Int:=90728693032
def eZ:Int:=919281267
def f0:Int:=92094067648
def f1:Int:=97385205975
def f2:Int:=9961096860
def fi:=-103244073285
def fj:=-105871149811
def fk:=-227136961227
def fl:=-24225541937
def fm:=-61946443971
def fo:Int:=111541403518
def fp:Int:=131774118120
def fq:Int:=135397304032
def fr:Int:=142916610106
def fs:Int:=147275189630
def ft:Int:=1554140028070
def fu:Int:=172164212520
def fv:Int:=174022711216
def fw:Int:=177268349856
def fx:Int:=201236398846
def fy:Int:=231010774548
def fz:Int:=234019945360
def fA:Int:=285745770936
def fB:Int:=299703883232
def fC:Int:=329435293300
def fD:Int:=329435294100
def fE:Int:=351397646720
def fF:Int:=427084242904
def fG:Int:=476242951560
def fH:Int:=499007818716
def fI:Int:=507515785632
def fJ:Int:=514843879792
def fK:Int:=535113598160
def fL:Int:=571491541872
def fM:Int:=676461265172
def fN:Int:=725463192288
def fO:Int:=752847712615
def fP:Int:=979588742372
def fQ:Int:=981847435572
@[reducible] def c0:List FQ.C:=[p [fR,f3] [1,1],p [f3,fR] [1,1],p [gN,hB] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fc,fd,hX] [4,1,1],p [fc,fd,i4] [4,1,1],p [fc,fd,ib] [4,1,1],p [cf,gs,gx] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [gz,gB] [1,1],p [gD,gE] [1,1],p [fX,g0] [1,1],p [g0,fX] [1,1],p [cf,gH,gJ,gO] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [cf,g6,g8,h2,h9,ga,gc] [10,12,-6,1,10,-6,2],p [cf,g6,g8,hs,hy,ga,gc] [10,12,-6,1,10,-6,2],p [cf,b1,hC,hD,hE,hF] [2,1,1,1,-3,1],p [cf,b1,cB,cn,hG,hH,hI] [5,3,3,3,1,-4,6],p [cf,b1,cB,hJ,hK,hL,hM] [5,3,3,1,-4,3,6]]
@[reducible] def c4:List FQ.C:=[p [I,e1,l,hN,hO,hP,hQ,hR] [39,38,1,8,1,1,1,4]]
@[reducible] def c5:List FQ.C:=[p [I,b1,cB,cn,e2,fe,ff,hS,fg] [1,51,43,2,2,1,4,-1,1],p [I,b1,cB,cn,e2,fe,ff,hT,fg] [1,51,43,2,2,1,4,-1,1],p [I,b1,cB,cn,e2,fe,ff,hU,fg] [1,51,43,2,2,1,4,1,1],p [I,e1,hV,hW,hY,hZ,i0,i1] [155,155,6,1,30,60,3,10],p [I,e1,l,cn,gl,fh,gm,gn,i2] [14,6,1,2,2,2,5,-1,1],p [I,e1,l,cn,gl,fh,gm,gn,i3] [14,6,1,2,2,2,5,-1,1]]
@[reducible] def c6:List FQ.C:=[p [cf,b1,cB,cn,o,go,gp,gq,i5,i6] [10,14,6,6,2,2,12,-6,1,10],p [cf,b1,cB,cn,o,go,gp,gq,i7,i8] [10,14,6,6,2,2,12,-6,1,10],p [cf,b1,cB,cn,e2,fh,i9,ia,ic,ie] [10,14,6,2,2,12,-6,1,10,6]]
@[reducible] def c7:List FQ.C:=[p [h,b,j,I,b1,bF,r,J,b6,c,cM,N,gr,d,bq,ig] [3,bI,bl,24113735580,b4,b4,30,bo,54807755638,bN,23046525834,44999995100,cq,bu,bv,bC],p [h,b,j,I,b1,bF,J,b6,c,cM,N,gr,d,bq,bb,bX] [3,bI,bl,24113735580,b4,b4,bo,54807755638,bN,23046525834,44999995100,cq,bu,bv,30,bC],p [h,b,i,I,r,J,cN,c,bm,cQ,q,f4,fS,f5,gu] [4,w,y,62880347752,40,bd,48380385240,cg,29271294488,bl,90728693512,cr,20675346121,t,x],p [h,b,i,I,J,cN,c,bm,cQ,q,f4,fS,f5,bb,bX] [4,w,y,62880347752,bd,48380385240,cg,29271294488,bl,90728693512,cr,20675346121,t,40,x],p [h,b,i,g,I,r,J,c,bm,cQ,q,f4,f5,gv,gw] [4,w,y,48380385240,14499962512,40,bd,cg,77651679728,bl,42348308272,cr,t,17160045621,x]]
@[reducible] def c8:List FQ.C:=[p [h,b,i,j,l,o,r,d4,cR,N,U,A,M,cs,z,gy] [124,85998110724,160075400600,5626742095018,0xb62b18bebb0,134609054058,1240,10170702264,640150122164,117379980958,7681801490768,-1239580567475,34310444740,125995883980,108974315500,301289822268],p [h,b,i,j,l,W,o,fT,r,d4,N,U,A,M,z,gA] [4,w,y,5199264364,189066870684,125995883980,34332971952,bd,40,bd,bc,dA,-7471403085,t,x,cg],p [h,b,i,j,l,o,fT,d4,q,N,U,A,M,cs,bb,bX] [4,w,y,163887682804,292048354233,9813571107,10930977416,ew,75322455567,37191213541,131171729792,-20548416869,t,co,40,x],p [h,b,i,j,l,r,cR,q,N,U,d5,A,M,bD,cs,z] [4,w,y,175539816445,eA,40,en,f1,eV,ee,ev,fl,t,eZ,co,x],p [h,b,i,j,l,cR,q,N,U,d5,A,M,bD,cs,bb,bX] [4,w,y,175539816445,eA,en,f1,eV,ee,ev,fl,t,eZ,co,40,x],p [h,b,i,j,l,o,r,ba,c,q,A,M,bD,f,dI,z] [12,bi,b3,ei,eM,cc,b8,eo,cb,eF,fj,b9,bd,ca,d0,b7],p [h,b,i,j,l,o,ba,c,q,A,M,bD,f,dI,bb,bX] [12,bi,b3,ei,eM,cc,eo,cb,eF,fj,b9,bd,ca,d0,b8,b7],p [h,b,i,j,o,r,c,N,U,A,M,f,cS,dJ,z,bP] [4,w,y,2214829418,133258877818,40,21889879364,23474467792,58487878828,bh,t,15351372472,36643118846,bf,x,bw],p [h,b,i,j,l,o,r,ba,c,q,U,A,M,f,z,fU] [4,w,y,246105776420,dp,d1,40,br,be,bw,cO,bh,t,bc,x,bf],p [h,b,i,j,o,r,ba,c,q,N,cT,A,M,f,z,f6] [4,w,y,82782653504,34428290228,40,br,32988648312,bw,12375698844,d3,bh,t,26450141420,x,bf],p [h,b,i,j,l,o,r,c,q,U,A,M,f,cS,z,d6] [4,w,y,180218718560,di,dm,40,be,bw,cI,bh,t,bc,dt,x,bf],p [h,b,i,j,l,o,r,ba,c,q,U,A,M,f,z,fV] [12,bi,b3,364957334720,189294043176,cc,b8,d2,cb,fA,fp,fm,b9,ca,b7,bG],p [h,b,i,j,l,o,r,ba,c,q,U,A,M,f,z,fW] [24,eh,eB,817764079920,554286907312,280823934432,240,d2,cP,fL,fE,e3,eP,232955041584,ep,bG],p [h,b,i,j,l,o,ba,c,q,U,A,M,f,dJ,bb,bX] [4,w,y,fs,dp,d1,br,be,bw,cO,bh,t,bc,bf,40,x],p [h,b,i,j,o,r,D,b6,q,N,A,M,ce,z,dK,bP] [8,dB,cC,28300601633,233574226506,80,13077013784,65706580732,14798358864,123581984678,-41297629314,cF,3294352913,cJ,dj,109811763500],p [h,b,i,j,o,r,c,q,N,cT,A,M,f,ce,z,d6] [4,w,y,66310889039,45409466538,40,22007472002,73286237692,23356875154,d3,bh,t,15468965110,bG,x,bG]]
@[reducible] def c9:List FQ.C:=[p [h,b,i,j,o,r,ba,c,q,N,cT,A,M,f,z,fV] [12,bi,b3,270310313132,103284870684,b8,d2,98965944936,fA,37127096532,fp,fm,b9,79350424260,b7,bG],p [h,b,i,j,o,r,ba,c,q,N,cT,A,M,f,z,fW] [24,eh,eB,540620626264,206569741368,240,d2,197931889872,fL,74254193064,fE,e3,eP,158700848520,ep,bG],p [h,b,i,j,o,r,D,c,q,N,A,M,ce,z,dL,bP] [4,w,y,22386182899,111296525198,40,6493387910,45118982,29361531652,45319228174,bh,t,1098117651,x,dj,43924705640],p [h,b,i,j,r,ba,c,q,N,U,cT,A,M,f,z,fU] [4,w,y,148669711364,40,br,42485063324,bw,d1,31458767632,100315348888,bh,t,35946556432,x,bf],p [h,b,i,j,o,r,ba,c,q,N,A,M,f,z,gC,f6] [4,w,y,71801476994,45409466738,40,43924705640,22007471802,73286237292,23356875354,bh,t,15468964910,x,1098117651,dj],p [h,b,i,j,l,o,r,c,q,U,A,M,f,ce,z,d6] [4,w,y,86878719925,41135661772,68766341692,40,be,73286237692,d3,bh,t,bc,bG,x,bG],p [h,b,i,j,l,o,r,c,q,U,A,M,f,ce,z,d7] [4,w,y,86878719925,41135661772,68766341692,40,be,73286237692,d3,bh,t,bc,bG,x,bG],p [h,b,i,j,o,r,D,c,q,N,A,M,ce,z,dM,bP] [24,eh,eB,167260625724,634835622858,240,27979151350,11251890002,198131542132,260934192934,e3,eP,6588705906,ep,dj,241585881620],p [h,b,i,j,o,r,D,c,q,N,A,M,ce,z,dN,bP] [56,38837856456,72292116400,302425384476,1514226648332,560,90907430740,631665748,411061443128,634469194436,-289083405198,15495039560,17569882336,49214207000,dj,571021174520],p [h,b,i,j,o,ba,c,q,N,A,M,bD,f,ce,bb,bX] [36,eu,eK,fv,fI,fD,fy,fN,fw,-163876979693,f2,4392470444,fu,dl,360,eC],p [h,b,i,j,l,o,r,c,q,U,A,M,f,cS,dO,z] [4,w,y,eU,di,dm,40,be,bw,cI,bh,t,bc,dt,bf,x],p [h,b,i,j,l,o,c,q,U,A,M,f,cS,dO,bb,bX] [4,w,y,eU,di,dm,be,bw,cI,bh,t,bc,dt,bf,40,x],p [h,b,i,j,o,r,D,b6,N,U,A,M,ch,z,dK,bP] [80,55482652080,103274452000,0xebe8c540f7,2848393150590,bl,130770137840,223698390820,0xed493f5d22,436895199640,-412976293140,22135770800,18321559423,70306010000,25603145817,1721756212010],p [h,b,i,j,l,o,r,ba,c,q,U,A,M,f,z,f6] [4,w,y,114331660700,63098014392,46803989072,40,br,be,bw,d3,bh,t,bc,x,bf],p [h,b,i,j,l,o,r,c,q,U,A,M,f,ch,z,d6] [44,30515458644,56800948600,ft,fP,fJ,440,fH,fQ,eO,fk,12174673940,fF,6588705786,38668305500,17569882096],p [h,b,i,j,o,r,D,c,q,N,A,M,ch,z,dL,bP] [8,dB,cC,72225307073,244555403416,80,12986775820,90237964,58723063304,90638456348,-41297629314,cF,1098117651,cJ,3294352873,120792940810]]
@[reducible] def c10:List FQ.C:=[p [h,b,i,j,l,o,r,c,q,U,A,M,f,ch,z,d7] [44,30515458644,56800948600,ft,fP,fJ,440,fH,fQ,eO,fk,12174673940,fF,6588705786,38668305500,17569882096],p [h,b,i,j,o,r,D,c,q,N,A,M,ch,z,dM,bP] [48,33289591248,61964671200,532182428628,1368501834306,480,44977126190,33484956514,418225437284,510887209358,-247785775884,13281462480,6588705906,42183606000,3294352873,eO],p [h,b,i,j,o,r,D,c,q,N,A,M,ch,z,dN,bP] [104,72127447704,134256787600,988344285044,3113333186948,1040,168828085660,1173093532,763399822952,1178299932524,-536869181082,28776502040,17569882336,91397813000,3294352873,1537364701800],p [h,b,i,j,o,ba,c,q,N,A,M,bD,f,ch,bb,bX] [60,eE,eS,516982164500,648198467340,856531762980,626603838600,1692277082520,53861368740,-243845162395,eg,13177411492,528526235220,dl,600,eL],p [h,b,i,j,o,r,D,b6,N,U,A,M,ci,z,dK,bP] [60,eE,eS,507995474855,2365314355730,600,98077603380,442597184460,901763799570,144455805500,-309732219855,eg,18321559423,eL,14621969507,1428728854680],p [h,b,i,j,l,o,r,c,q,U,A,M,f,ci,z,d6] [20,cD,bJ,fO,fK,fz,b4,dq,fG,fC,fi,bK,dn,bo,bH,7686823417],p [h,b,i,j,o,r,D,c,q,N,A,M,ci,z,dL,bP] [4,w,y,31537163324,133258878218,40,6493387910,45118982,29361531652,45319228174,bh,t,732078434,x,1464156828,cI],p [h,b,i,j,l,o,r,c,q,U,A,M,f,ci,z,d7] [20,cD,bJ,fO,fK,fz,b4,dq,fG,fC,fi,bK,dn,bo,bH,7686823417],p [h,b,i,j,o,r,D,c,q,N,A,M,ci,z,dM,bP] [4,w,y,38857947464,125938094078,40,4053126530,2485380362,34242054412,42878966794,bh,t,732078434,x,244026138,61006535900],p [h,b,i,j,o,r,D,c,q,N,A,M,ci,z,dN,bP] [40,27741326040,51637226000,322692417380,1332588782180,400,64933879100,451189820,293615316520,453192281740,-206488146570,11067885400,8784941168,35153005000,1098117621,658870586600],p [h,b,i,j,o,ba,c,q,N,A,M,bD,f,ci,bb,bX] [4,w,y,37027752129,45409466438,cI,43969824522,117210942732,1394522634,-16988422587,t,732078414,37431317630,1098117641,40,x],p [h,b,i,l,W,o,r,d4,q,N,d5,cT,bQ,bW,cs,bg] [4,w,y,29704894649,32715953012,31675525939,40,ew,42606502555,37191213541,10930977416,109309774960,-20548416869,t,co,x],p [h,b,i,j,l,W,r,cR,N,U,d5,bQ,bW,bD,cs,bg] [4,w,y,78154610470,eA,f1,40,en,eV,ee,ev,fl,t,eZ,co,x],p [h,b,i,j,l,o,r,ba,c,q,bQ,bW,bD,f,dI,bg] [12,bi,b3,ei,eM,cc,b8,eo,cb,eF,fj,b9,bd,ca,d0,b7],p [h,b,i,j,l,o,r,ba,c,q,U,bQ,bW,f,dJ,bg] [4,w,y,fs,dp,d1,40,br,be,bw,cO,bh,t,bc,bf,x],p [h,b,i,j,o,r,ba,c,q,N,bQ,bW,bD,f,ce,bg] [36,eu,eK,fv,fI,360,fD,fy,fN,fw,-163876979693,f2,4392470444,fu,dl,eC]]
@[reducible] def c11:List FQ.C:=[p [h,b,i,j,l,o,r,c,q,U,bQ,bW,f,cS,dO,bg] [4,w,y,eU,di,dm,40,be,bw,cI,bh,t,bc,dt,bf,x],p [h,b,i,j,l,o,r,ba,c,q,U,bQ,bW,f,bg,dK] [4,w,y,246105776420,dp,d1,40,br,be,bw,cO,bh,t,bc,x,bf],p [h,b,i,j,l,o,r,ba,c,q,U,bQ,bW,f,bg,dL] [4,w,y,114331660700,63098014392,46803989072,40,br,be,bw,d3,bh,t,bc,x,bf],p [h,b,i,j,l,o,r,c,q,U,bQ,bW,f,ch,bg,d7] [44,30515458644,56800948600,ft,fP,fJ,440,fH,fQ,eO,fk,12174673940,fF,6588705786,38668305500,17569882096],p [h,b,i,j,l,o,r,ba,c,q,U,bQ,bW,f,bg,dM] [12,bi,b3,364957334720,189294043176,cc,b8,d2,cb,fA,fp,fm,b9,ca,b7,bG],p [h,b,i,j,l,o,r,ba,c,q,U,bQ,bW,f,bg,dN] [24,eh,eB,817764079920,554286907312,280823934432,240,d2,cP,fL,fE,e3,eP,232955041584,ep,bG],p [h,b,i,j,l,o,r,c,q,U,bQ,bW,f,ci,bg,d7] [20,cD,bJ,fO,fK,fz,b4,dq,fG,fC,fi,bK,dn,bo,bH,7686823417],p [h,b,i,j,l,W,o,r,d4,cR,N,U,cj,ct,cs,bg] [4,w,y,72168761113,270186399401,75322455567,26210037231,40,ew,10930977416,20794747417,131171729792,20548416869,t,co,x],p [h,b,i,j,l,W,r,cR,N,U,d5,cj,ct,bD,cs,bg] [4,w,y,78154610470,eA,f1,40,en,eV,ee,ev,24225541937,t,eZ,co,x],p [h,b,i,j,l,o,r,ba,c,q,cj,ct,bD,f,dI,bg] [12,bi,b3,ei,eM,cc,b8,eo,cb,eF,105871149811,b9,bd,ca,d0,b7],p [h,b,i,j,l,o,r,ba,c,q,U,cj,ct,f,dJ,bg] [4,w,y,fs,dp,d1,40,br,be,bw,cO,cE,t,bc,bf,x],p [h,b,i,j,o,r,ba,c,q,N,cj,ct,bD,f,ce,bg] [36,eu,eK,fv,fI,360,fD,fy,fN,fw,163876979693,f2,4392470444,fu,dl,eC],p [h,b,i,j,l,o,r,c,q,U,cj,ct,f,cS,dO,bg] [4,w,y,eU,di,dm,40,be,bw,cI,cE,t,bc,dt,bf,x],p [h,b,i,j,o,r,ba,c,q,N,cj,ct,bD,f,ch,bg] [60,eE,eS,516982164500,648198467340,600,856531762980,626603838600,1692277082520,53861368740,243845162395,eg,13177411492,528526235220,dl,eL],p [h,b,i,j,o,r,ba,c,q,N,cj,ct,bD,f,ci,bg] [4,w,y,37027752129,45409466438,40,cI,43969824522,117210942732,1394522634,16988422587,t,732078414,37431317630,1098117641,x],p [e,b,B,g,l,W,ck,d,c,cU,bR,bL,bS,f,b5,dP] [12,bi,b3,272186079096,404378004500,764377968500,d0,b8,162447864612,bd,b9,8637851496,b7,248251636512,137847665364,cH]]
@[reducible] def c12:List FQ.C:=[p [e,b,B,g,l,W,d,c,bb,cU,bR,bL,bS,f,gF,f7] [12,bi,b3,272186079096,404378004500,764377968500,b8,162447864612,389248802316,bd,b9,272186085336,b7,248251636512,d0,60491089711],p [e,b,B,g,W,ck,d,c,bR,bS,f,fY,b5,fZ,bx,dP] [4,w,y,eY,27848345760,90728695112,40,be,t,x,bc,bd,51707789452,cr,92151642240,17160045621],p [e,b,B,g,W,ck,d,c,bb,bR,bL,bS,f,fY,bx,f7] [4,w,y,eY,27848345760,bl,40,be,129749599172,t,cr,x,bc,bd,92151642240,5522127957],p [e,B,g,I,b1,bF,d,J,D,bm,bz,bb,b0,A,bT,bL,bj] [12,b3,eD,eH,bl,bl,b8,bB,cd,cP,bi,397571196928,dG,cq,b9,bY,b7],p [e,B,g,I,b1,bF,d,J,D,bm,b0,A,bT,bL,cu,bE,bj] [12,b3,eD,eH,bl,bl,b8,bB,cd,cP,dG,cq,b9,bY,397571196928,e5,b7],p [e,B,g,I,b1,bF,d,J,D,bm,b0,A,bT,bL,cV,cW,bj] [12,b3,eD,eH,bl,bl,b8,bB,cd,cP,dG,cq,b9,bY,-394797064324,w,b7],p [e,B,g,I,b1,bF,d,J,D,bm,b0,A,bT,bL,dQ,dR,bj] [12,b3,eD,eH,bl,bl,b8,bB,cd,cP,dG,cq,b9,bY,389248799116,bi,b7],p [e,g,I,b1,bF,d,J,D,b6,bm,bz,dS,dT,gG,g1,bq,bj] [12,146800965904,188641045656,bl,bl,b8,bB,cd,dG,359999960800,bi,146800970544,125385113192,6020482571,b9,b3,b7],p [e,b,o,d,J,g2,c,cM,bp,bA,b5,d8,cv,cX,bx,f] [3,bI,1160,30,bo,20886258360,10443129660,47160261414,bV,b4,dx,bu,bv,bC,89999990200,5539249491],p [e,b,I,d,J,D,b0,bp,bA,b5,d8,cv,cX,d9,cw,gI] [3,bI,47160262574,30,bo,bN,1160,bV,b4,dx,bu,bv,bC,89999989040,dD,68046520934],p [e,b,B,I,b1,bF,d,J,D,b6,bm,b0,b5,g3,bg,dU,gK] [12,bi,b3,188641050296,bl,bl,b8,bB,cd,87813873224,359999956160,4640,155123368356,cq,b9,b7,bY],p [e,b,B,I,b1,bF,d,J,D,b6,bm,b0,b5,g4,bX,cY,gL] [12,bi,b3,188641050296,bl,bl,b8,bB,cd,87813873224,359999956160,4640,155123368356,cq,b9,b7,bY]]
@[reducible] def c13:List FQ.C:=[p [e,B,g,l,W,bk,ck,d,bn,c,bz,bR,bL,bS,f,fZ,dP] [4,y,86336222508,79154708196,199154696196,bd,101401630880,40,bd,be,w,t,24466828424,x,bc,48691983792,11043338515],p [e,B,g,l,W,bk,ck,d,bn,c,bz,bb,bR,bL,bS,f,f7] [4,y,86336222508,79154708196,199154696196,bd,dA,40,bd,be,w,97383967584,t,73158812216,x,bc,dk],p [e,b,B,g,l,W,bk,ck,d,bn,c,bR,bS,f,b5,gM,dP] [4,w,y,68046519454,792453127302,912453115302,et,bY,40,et,be,t,x,bc,51707789452,18289703054,17160045621],p [e,b,B,g,W,d,bn,cQ,bb,cU,bR,bL,bS,f,d9,f8,cw] [8,dB,cC,ek,eI,80,cH,ed,80772556392,dk,cF,f0,cJ,14034764608,-201236398846,-5395968749,62482205252],p [e,B,g,l,W,bk,ck,d,bn,c,cU,bR,bL,bS,f,bU,bE] [8,cC,ek,fx,eI,cH,ed,80,cH,97506638910,dk,cF,f0,cJ,fo,-86320821600,-5548265208],p [e,B,g,l,W,bk,ck,d,bn,c,cU,bR,bL,bS,f,cV,cW] [8,cC,ek,fx,eI,cH,ed,80,cH,97506638910,dk,cF,f0,cJ,fo,-84471399864,1849421736],p [e,B,g,l,W,bk,ck,d,bn,c,cU,bR,bL,bS,f,dQ,dR] [8,cC,ek,fx,eI,cH,ed,80,cH,97506638910,dk,cF,f0,cJ,fo,80772556392,dB],p [e,B,g,l,W,d,J,bn,cN,b2,cQ,bz,bb,bR,bL,bS,gP] [36,eK,766859085675,651867000230,1682167740617,360,2910096887,33352884383,38378432953,49699151613,596389826556,eu,795120373080,f2,617761642356,eC,3269253446],p [e,B,g,I,bk,b1,bF,d,J,D,b6,b2,bz,bb,gQ,bR,da,bS] [20,bJ,dz,dy,dv,bO,bO,b4,br,cp,ds,dr,cD,fB,17753707171,bK,bY,bH],p [e,B,g,I,bk,b1,bF,d,J,D,b6,b2,bz,bb,A,bT,da,bj] [20,bJ,dz,dy,dv,bO,bO,b4,br,cp,ds,dr,cD,fB,cG,bK,bY,bH],p [e,B,g,I,bk,b1,bF,d,J,D,b6,b2,A,bT,da,cu,bE,bj] [20,bJ,dz,dy,dv,bO,bO,b4,br,cp,ds,dr,cG,bK,bY,fB,dh,bH],p [e,B,g,I,bk,b1,bF,d,J,D,b6,b2,A,bT,da,cV,cW,bj] [20,bJ,dz,dy,dv,bO,bO,b4,br,cp,ds,dr,cG,bK,bY,-295080328892,4623554340,bH],p [e,B,g,I,bk,b1,bF,d,J,D,b6,b2,A,bT,da,dQ,dR,bj] [20,bJ,dz,dy,dv,bO,bO,b4,br,cp,ds,dr,cG,bK,bY,285833220212,cD,bH],p [e,B,g,d,bn,cN,c,bm,b2,bz,b0,dS,dT,f9,g1,cj,bj] [4,y,fq,40,bd,22152988372,cg,42321280584,bd,w,73286236892,48933656848,24225155368,dA,t,10791768705,x],p [e,B,g,d,bn,cN,c,bm,b2,bz,b0,dS,dT,f9,gR,cl,bj] [4,y,fq,40,bd,22152988372,cg,42321280584,bd,w,73286236892,48933656848,24225155368,dA,7471403085,t,x],p [e,B,g,d,bn,cN,c,bm,b2,bz,b0,dS,dT,f9,db,bT,bj] [4,y,fq,40,bd,22152988372,cg,42321280584,bd,w,73286236892,48933656848,24225155368,dA,7471403085,t,x]]
@[reducible] def c14:List FQ.C:=[p [e,b,g,I,W,d,J,D,bm,bb,bp,bA,bq,g5,dc,gS,dU] [3,bI,eQ,e7,21953469466,30,bo,bN,dD,97312199779,bV,b4,bu,bv,bM,bM,bC],p [e,b,g,I,W,d,J,D,bm,bb,bp,bA,dV,g7,dc,gT,cY] [3,bI,eQ,e7,21953469466,30,bo,bN,dD,97312199779,bV,b4,bu,bv,bM,bM,bC],p [e,b,g,I,W,d,J,D,bm,bp,bA,b5,dV,cv,dc,fa,cY] [3,bI,eQ,e7,21953469466,30,bo,bN,dD,bV,b4,dx,bu,bv,bM,bM,bC],p [e,b,g,W,d,J,cQ,gU,bp,b5,d8,cv,cX,bx,dd,gV,gW] [4,w,82555559417,14771331976,40,ew,98077604180,58036159852,37946687112,51707789452,y,t,x,105228656024,co,139767496802,8173133615],p [e,b,g,W,d,J,D,bp,bA,b5,d8,cv,dc,cX,d9,cw,fa] [3,bI,eQ,20886259520,30,bo,bN,bV,b4,dx,bu,bv,bM,bC,69113730680,dD,bM],p [e,b,g,W,b1,d,J,D,b6,b2,bb,cx,gX,V,bQ,bq,gY,bj] [60,eE,0xfcd496dbf0,156922681288,550063960784,600,65887057860,98077603380,267917236752,542949217144,860345553292,275031980392,dE,-817981197536,157219059641,eS,eg,eL],p [e,b,B,g,I,b1,d,J,c,b2,bb,cx,V,g3,bg,dU,bx,gZ] [12,bi,b3,155303357216,33337682200,77651682928,b8,bB,cd,eT,77831675628,38825841464,-116477521992,23353534621,b9,b7,127044917616,78056880416],p [e,b,g,I,b1,d,J,D,b6,b2,bb,b0,cx,V,h0,bq,z,bs] [20,cD,eG,dE,em,b4,br,cp,eX,el,285833220212,dC,bO,e4,cG,bJ,bK,bH],p [e,b,d,bn,b2,b0,bt,V,bZ,b5,cK,bq,cl,dd,cy,h1,bx] [12,bi,b8,1506781668,69871260592,26209454320,238535602228,705595477280,12723699376,612171914004,-115779248487,b3,b9,11670629904,b7,27066998940,213024451584],p [e,b,g,l,d,bn,b2,b0,bt,V,bZ,b5,cK,bq,cl,cy,h3] [12,bi,657445484592,522225232368,b8,bB,eT,442461920896,44025103828,67601042528,90527898736,114225038100,-22414209255,b3,b9,b7,cd],p [e,b,g,l,d,c,b0,V,b5,cK,bq,cl,f,cL,cm,cy,h4] [20,cD,3949846896304,6978994759184,b4,dq,6218064276504,2268217369800,4794973686860,-900719257305,bJ,bK,dn,1360930422680,90728694712,bH,159495036804],p [e,b,g,W,bk,d,c,bb,V,bq,cl,f,cL,cy,h5,bx,h6] [3,bI,17428019966,3458237794,46677885319,30,34023260367,3956428741,-21368635415,bu,bv,29119380198,25309249904,bC,bo,61232503302,bV],p [e,b,g,W,bk,d,c,V,b5,cK,bq,cl,f,cm,cy,bx,h7] [2,1387066302,45364346516,14680765826,11700997268,20,et,-719820958,24414252810,836724321,2581861300,553394270,19412920132,bG,1757650250,45319228174,44644526598],p [e,b,g,W,d,D,V,bZ,b5,cK,bq,cl,cm,cy,d9,f8,cw] [4,w,eY,88887567116,40,cg,ez,eN,cZ,bh,y,t,bf,x,-206991720972,6361023196,cr],p [e,b,g,bk,d,c,bt,V,b5,cK,bq,cl,f,h8,dW,cy,bx] [4,w,271885081502,1439641916,40,be,51725370352,cO,cZ,bh,y,t,bc,48344116114,bf,x,212268809354],p [e,b,g,l,d,c,b0,bt,V,b5,cK,bq,cl,f,de,df,cy] [12,bi,dw,dF,b8,cb,e6,du,dH,fM,-127833501831,b3,b9,ca,cc,bB,b7]]
@[reducible] def c15:List FQ.C:=[p [e,b,B,g,l,W,d,bn,b2,bt,V,bZ,b5,db,dX,dd,bj] [12,bi,b3,113636706870,213280781721,267556861535,b8,8273531403,74382427082,125756439978,335679825100,57835364276,323457258644,61645250607,b9,bN,b7],p [e,b,B,g,l,bk,d,c,b0,V,b5,db,dX,f,cL,cm,bj] [4,w,y,120090224684,87939650044,53165012268,40,be,148413602580,ez,cZ,cE,t,bc,eN,bf,x],p [e,b,B,g,d,c,b0,bt,V,bZ,fb,b5,db,dX,f,dW,bj] [4,w,y,223540965388,40,be,bw,21706244636,43156381288,17169025732,14289741900,cZ,cE,t,bc,bf,x],p [e,b,B,g,l,d,c,b0,bt,V,b5,db,dX,f,de,df,bj] [12,bi,b3,dw,dF,b8,cb,e6,du,dH,fM,ea,b9,ca,cc,bB,b7],p [e,b,B,g,l,d,bn,b2,b0,bt,V,bZ,b5,bT,dY,dd,bj] [12,bi,b3,381193568405,213280781721,b8,8273531403,74382427082,267556861535,125756439978,335679825100,57835364276,323457258644,b9,61645250607,bN,b7],p [e,b,B,l,W,bk,d,c,b0,V,b5,bT,dY,f,cL,cm,bj] [4,w,y,87939650044,120090224684,53165012268,40,be,28323377896,ez,cZ,t,cE,bc,eN,bf,x],p [e,b,B,g,d,c,b0,bt,V,bZ,fb,b5,bT,dY,f,dW,bj] [4,w,y,223540965388,40,be,bw,21706244636,43156381288,17169025732,14289741900,cZ,t,cE,bc,bf,x],p [e,b,B,g,l,d,c,b0,bt,V,b5,bT,dY,f,de,df,bj] [12,bi,b3,dw,dF,b8,cb,e6,du,dH,fM,b9,ea,ca,cc,bB,b7],p [e,B,g,I,b1,d,J,D,b6,b2,b0,cx,V,bU,bE,z,bs,ha] [20,bJ,eG,dE,em,b4,br,cp,eX,el,dC,bO,e4,-299703883232,dh,bK,bH,cG],p [e,g,I,b1,d,J,D,b6,b2,b0,cx,V,bU,bE,z,bs,hb,bq] [20,eG,dE,em,b4,br,cp,eX,el,dC,bO,e4,-299703883232,dh,bK,bH,cG,bJ],p [e,B,l,W,d,bn,b0,bt,V,bU,bE,z,bs,cz,g9,cw,hc] [12,b3,4810276368,329670471536,b8,bB,35139768832,48317176564,158128941264,269790146816,e5,b9,b7,22414209255,245831259792,cP,cd],p [e,B,W,d,bn,cN,b0,V,fb,bU,bE,z,bs,cz,dd,bx,hd] [20,bJ,15890014307,b4,13789219005,371912135410,306067376448,54654887080,120240752376,834941067904,dh,bK,bH,102742084345,8173133615,278042549245,464574449776],p [e,B,g,l,d,c,b0,V,bU,bE,z,bs,cz,f,cL,cm,he] [20,bJ,3949846896304,6978994759184,b4,dq,6218064276504,2268217369800,4781103023840,dh,bK,bH,900719257305,dn,1360930422680,90728694712,159495036804],p [e,B,d,c,b0,bt,V,bU,bE,z,bs,cz,f,cm,g9,bx,hf] [8,cC,80,cr,102588974585,14621970427,175698822560,390777077108,-5548265208,cF,cJ,41297629314,eT,bd,269424390222,137411001415,87908206039],p [e,B,g,W,d,c,V,bU,bE,z,bs,f,cL,hg,bx,gb,hh] [3,bu,17428019966,3458237794,30,34023260367,-21368635415,-6037028194,-2080599453,bv,bC,29119380198,25309249904,bo,61232503302,46677885319,bV],p [e,B,g,W,d,c,V,bU,bE,z,bs,f,cL,cm,bx,gb,hi] [2,2581861300,40901816804,19143295538,20,et,395811470,25258451364,-1387066302,553394270,1757650250,19412920132,2231264856,bG,38625433606,12816629696,41297629314]]
@[reducible] def c16:List FQ.C:=[p [e,B,g,W,d,D,V,bZ,bU,bE,z,bs,cz,cm,d9,f8,cw] [4,y,eY,88887567116,40,cg,ez,eN,105580408480,-2774132604,t,x,cE,bf,-206991720972,6361023196,cr],p [e,B,g,bk,d,c,bt,V,bU,bE,z,bs,cz,f,dW,bx,f3] [4,y,126852733160,1439641916,40,be,51725370352,cO,105580408480,-2774132604,t,x,cE,bc,bf,163924693240,96688232228],p [e,B,l,W,d,c,b0,bt,V,bU,bE,z,bs,cz,f,de,df] [12,b3,dF,dw,b8,cb,730516208764,du,dH,668138867360,e5,b9,b7,ea,ca,cc,bB],p [e,B,g,l,d,c,b0,bt,V,bU,bE,z,bs,cz,f,de,df] [12,b3,dw,dF,b8,cb,e6,du,dH,668138867360,e5,b9,b7,ea,ca,cc,bB],p [e,B,g,I,b1,d,J,D,b6,b2,b0,cx,V,cV,cW,z,bs,hj] [20,bJ,eG,dE,em,b4,br,cp,eX,el,dC,bO,e4,-295080328892,4623554340,bK,bH,cG],p [e,g,I,b1,d,J,D,b6,b2,cx,V,bZ,cV,cW,z,bs,hk,bq] [28,541457338064,9960624296,187287026320,280,30747293668,45769548244,93643507560,242914789248,93643513160,-336558302408,dC,-324108030804,6472976076,7747519780,24607103500,56016522321,36146058200],p [e,B,g,l,d,bn,c,b2,b0,bt,V,bZ,cV,cW,z,bs,hl] [12,b3,657445484592,522225232368,b8,bB,cd,eT,442461920896,44025103828,67601042528,90527898736,108676772892,w,b9,b7,22414209255],p [e,B,g,I,d,J,D,bn,b6,b2,bt,V,bZ,dQ,dR,z,bs] [8,cC,167034606680,2689063402,80,7471403085,13077013784,1313537963,22251729144,67903039256,13109241421,-27261777030,43024234186,3544940840,dB,cF,cJ]]
@[reducible] def c17:List FQ.C:=[p [e,b,g,I,bk,d,J,D,b6,b2,bb,bp,bA,bq,g5,cA,hm,dU] [10,eR,es,er,ej,100,e8,ef,eb,e9,fr,ec,eJ,12909306500,ey,bM,bM,eW],p [e,b,g,I,bk,d,J,D,b6,b2,bb,bp,bA,dV,g7,cA,hn,cY] [10,eR,es,er,ej,100,e8,ef,eb,e9,fr,ec,eJ,12909306500,ey,bM,bM,eW],p [e,b,g,I,bk,d,J,D,b6,b2,bb,bp,bA,dV,cv,cA,ho,cY] [10,eR,es,er,ej,100,e8,ef,eb,e9,fr,ec,eJ,12909306500,ey,bM,bM,eW],p [e,b,g,I,d,J,D,c,b2,cM,bp,bA,dZ,dg,b5,cv,cA,cX] [3,bI,52745577840,16368151680,30,bo,1767842469,3136037700,b3,15300941934,bV,5163722800,26926966000,bu,7798506489,bv,bu,bC],p [e,b,d,J,hp,g2,cM,gd,bp,bA,b5,d8,cv,cX,bx,hq,cw] [3,bI,30,bo,580,20886259520,47160260254,580,bV,b4,dx,bu,bv,bC,89999990200,bN,20886260480],p [e,g,b1,bF,d,J,D,b6,bm,bz,b0,bp,hr,cu,gf,e0,dc,fa,gg] [3,88932779294,b4,b4,30,bo,bN,e7,69113730680,bI,20886259520,cq,bu,9843825024,bC,bv,31532986252,22387243552,2490274215],p [e,g,I,d,J,c,bm,cM,bz,bp,bA,dZ,cu,gf,e0,ht,hu,gg] [3,36589614706,10722807916,30,bo,bN,26781855328,31456905068,bI,bV,b4,31609067436,9843825024,bC,bv,bu,5272950750,2490274215],p [e,b,B,I,b1,d,J,D,gd,hv,cx,V,b5,g4,bX,cY,bx,hw,cw] [4,w,y,62880346472,1440,40,bd,cg,640,640,720,-1360,51707786732,1313538323,t,x,119999985120,90728692312,cr]]
@[reducible] def c18:List FQ.C:=[p [e,g,I,bk,d,J,D,b6,b2,bz,bp,bA,bq,dg,cu,gh,gi,cA,hx] [10,es,er,ej,100,e8,ef,eb,e9,eR,ec,eJ,4763462583,8145843917,149851941616,eW,ey,25722346417,8300914050],p [e,g,I,d,J,D,b6,bm,b2,bz,bp,bA,dZ,dg,cu,gh,gi,cA,gj] [1,22682173258,1865580728,10,bG,co,14051135886,150338664,12194323600,693533151,1313537963,4064774600,698118168,1290930650,15475598608,878825125,276697135,3048580900,bv],p [e,g,I,d,J,D,b6,b2,bz,b0,bp,bA,dg,cu,gk,e0,gj,hz,cA] [3,98657892434,26693289580,30,bo,bN,8310273246,25452264660,bI,30611372660,bV,8484088420,bu,35296089684,bC,bv,12813039917,7540089167,6363066165],p [e,g,I,d,J,D,b6,b2,cM,bz,bp,bA,dZ,dg,cu,gk,e0,hA,cA] [3,57726126270,11387603250,30,bo,bN,18630666750,25452264660,10320393504,bI,bV,8484088420,15305686330,bu,35296089684,bC,bv,5272950750,6363066165]]
end _F645_0
private theorem _k0:FQ.allOk 1 _F645_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F645_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F645_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 6 _F645_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 7 _F645_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 8 _F645_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 9 _F645_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 15 _F645_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 16 _F645_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 16 _F645_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 16 _F645_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 16 _F645_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _F645_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 17 _F645_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 17 _F645_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 17 _F645_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 17 _F645_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 18 _F645_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 19 _F645_0.c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x97y0r12:MixRules62 .psi 512 ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.pole.1;have w0:=h.pay.floor;have w1:=h.pay.pos;have w3:=h.q.he.1;have w6:=h.q.hv.1;have w7:=h.q.hv.2;have w8:=h.q.hc;have w9:=h.q.hL;have m0:=h.q.hi;have m1:=h.q.hr;have m5:=h.limit;have m6:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,y8,o7⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·have fee73:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,y5⟩
   ·exact FQ.g15 _k7 0 w8 w3 m0 h.b0 h.so m6 w1 un ut ue ezr q3 q5 o7 j6
   ·exact FQ.g15 _k7 1 w8 w3 m0 h.b0 h.so w1 un ut ue ezr q3 q5 o7 j6 y5
  ·have fee73:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,j1⟩|q4
   ·exact False.elim (FQ.f8 _k5 0 w3 w6 w7 h.b0 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k0 0 q4 q0)
    ·rcases fee73 with ⟨q7,q2⟩|⟨q7,q2,j4⟩
     ·rcases splitGap53 h.modT (by decide) (258) with q6|q6
      ·exact FQ.g16 _k8 0 w8 w9 w3 w6 m1 m6 w0 av ezr erz q3 q5 q8 q2 q6
      ·exact FQ.g16 _k8 1 w8 w9 w3 w6 w7 m1 h.q.ha m6 w0 ezr erz q3 q5 q2 q6
     ·exact FQ.g16 _k8 2 w8 w9 w3 w6 m1 h.q.ha w0 ez ezr erz q3 q5 q8 q2 j4
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩
    ·rcases h.cash67 with q7|⟨q7,q2⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q7)
     ·rcases fee73 with ⟨q6,j5⟩|⟨q6,j5,y0⟩
      ·exact FQ.g16 _k8 3 w8 w9 w3 w6 m6 av ez ezr erz az q3 q5 q4 q2 j5
      ·exact FQ.g16 _k8 4 w8 w9 w3 w6 av ez ezr erz az q3 q5 q4 q2 j5 y0
    ·rcases fee73 with ⟨q7,q2⟩|⟨q7,q2,j4⟩
     ·exact FQ.g16 _k8 5 w8 w9 w3 w6 m1 m6 m5 ut ez q3 q5 q4 q0 q8 q2
     ·exact FQ.g16 _k8 6 w8 w9 w3 w6 m1 m5 ut ez q3 q5 q4 q0 q8 q2 j4
    ·rcases fee73 with ⟨q7,q2⟩|⟨q7,q2,j4⟩
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k0 1 q0 q6)
      ·exact False.elim (FQ.f3 _k2 0 q8 q6)
      ·exact FQ.g16 _k8 7 w8 w9 w3 m1 m6 ut ezr erz q3 q5 q0 j2 q9 q2 q6
      ·exact FQ.g16 _k8 8 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q6
      ·exact FQ.g16 _k8 9 w8 w9 w3 m1 m6 m5 ut ez ezr hz.hw q3 q5 q0 q2 j5
      ·exact FQ.g16 _k8 10 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 j2 q2 q6
      ·exact FQ.g16 _k8 11 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q6
      ·exact FQ.g16 _k8 12 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q6
     ·exact FQ.g16 _k8 13 w8 w9 w3 w6 m1 m5 ut ez erz q3 q5 q0 q9 q2 j4
    ·rcases fee73 with ⟨q7,q2⟩|⟨q7,q2,j4⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k0 1 q0 q6)
      ·exact False.elim (FQ.f3 _k2 0 q8 q6)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q8 q1)
       ·exact FQ.g16 _k8 14 w8 w9 w3 m1 m6 t8 un ez ezr q3 q5 q9 q2 q6 q1
       ·exact FQ.g16 _k8 8 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k8 9 w8 w9 w3 m1 m6 m5 ut ez ezr hz.hw q3 q5 q0 q2 j3
       ·exact FQ.g16 _k8 15 w8 w9 w3 m1 m6 ut ez ezr hz.hw q3 q5 q0 q9 q2 q1
       ·exact FQ.g16 _k9 0 w8 w9 w3 m1 m6 m5 ut ez ezr hz.hw q3 q5 q0 q2 q1
       ·exact FQ.g16 _k9 1 w8 w9 w3 m1 m6 m5 ut ez ezr hz.hw q3 q5 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q8 q1)
       ·exact FQ.g16 _k9 2 w8 w9 w3 m1 m6 t8 ut ez ezr q3 q5 q9 q2 j5 q1
       ·exact FQ.g16 _k9 3 w8 w9 w3 m6 m5 ut ez ezr erz hz.hw q3 q5 q0 q2 q1
       ·exact FQ.g16 _k9 4 w8 w9 w3 m1 m6 m5 ut ez ezr q3 q5 q0 q2 q1 j3
       ·exact FQ.g16 _k9 5 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 q9 q2 q1
       ·exact FQ.g16 _k9 0 w8 w9 w3 m1 m6 m5 ut ez ezr hz.hw q3 q5 q0 q2 q1
       ·exact FQ.g16 _k8 12 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
      ·exact FQ.g16 _k9 6 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 q9 q2 q6
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q8 q1)
       ·exact FQ.g16 _k9 7 w8 w9 w3 m1 m6 t8 ut ez ezr q3 q5 q9 q2 q6 q1
       ·exact FQ.g16 _k9 3 w8 w9 w3 m6 m5 ut ez ezr erz hz.hw q3 q5 q0 q2 q1
       ·exact FQ.g16 _k9 4 w8 w9 w3 m1 m6 m5 ut ez ezr q3 q5 q0 q2 q1 j3
       ·exact FQ.g16 _k9 5 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 q9 q2 q1
       ·exact FQ.g16 _k8 11 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k8 12 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q8 q1)
       ·exact FQ.g16 _k9 8 w8 w9 w3 m1 m6 t8 ut ez ezr q3 q5 q9 q2 q6 q1
       ·exact FQ.g16 _k9 3 w8 w9 w3 m6 m5 ut ez ezr erz hz.hw q3 q5 q0 q2 q1
       ·exact FQ.g16 _k9 4 w8 w9 w3 m1 m6 m5 ut ez ezr q3 q5 q0 q2 q1 j3
       ·exact FQ.g16 _k9 5 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 q9 q2 q1
       ·exact FQ.g16 _k9 0 w8 w9 w3 m1 m6 m5 ut ez ezr hz.hw q3 q5 q0 q2 q1
       ·exact FQ.g16 _k8 12 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
     ·exact FQ.g16 _k9 9 w8 w9 w3 m1 m5 ut ez ezr q3 q5 q4 q0 q9 q2 j4
    ·rcases fee73 with ⟨q7,q2⟩|⟨q7,q2,j4⟩
     ·exact FQ.g16 _k9 10 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 j2 q9 q2
     ·exact FQ.g16 _k9 11 w8 w9 w3 w6 m1 ut ez erz q3 q5 q0 j2 q9 q2 j4
    ·rcases fee73 with ⟨q7,q2⟩|⟨q7,q2,j4⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k0 1 q0 q6)
      ·exact False.elim (FQ.f3 _k2 0 q8 q6)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q8 q1)
       ·exact FQ.g16 _k9 12 w8 w9 w3 m1 m6 t8 un ezr erz q3 q5 q9 q2 q6 q1
       ·exact FQ.g16 _k8 8 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k9 13 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 j3
       ·exact FQ.g16 _k9 14 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 q9 q2 q1
       ·exact FQ.g16 _k8 11 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k8 12 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q8 q1)
       ·exact FQ.g16 _k9 15 w8 w9 w3 m1 m6 t8 ut ez ezr q3 q5 q9 q2 j5 q1
       ·exact FQ.g16 _k8 8 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k9 13 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 j3
       ·exact FQ.g16 _k9 14 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 q9 q2 q1
       ·exact FQ.g16 _k8 11 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k8 12 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
      ·exact FQ.g16 _k10 0 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 q9 q2 q6
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q8 q1)
       ·exact FQ.g16 _k10 1 w8 w9 w3 m1 m6 t8 ut ez ezr q3 q5 q9 q2 q6 q1
       ·exact FQ.g16 _k8 8 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k9 13 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 j3
       ·exact FQ.g16 _k9 14 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 q9 q2 q1
       ·exact FQ.g16 _k8 11 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k8 12 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q8 q1)
       ·exact FQ.g16 _k10 2 w8 w9 w3 m1 m6 t8 ut ez ezr q3 q5 q9 q2 q6 q1
       ·exact FQ.g16 _k8 8 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k9 13 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 j3
       ·exact FQ.g16 _k9 14 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 q9 q2 q1
       ·exact FQ.g16 _k8 11 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k8 12 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
     ·exact FQ.g16 _k10 3 w8 w9 w3 m1 m5 ut ez ezr q3 q5 q4 q0 q9 q2 j4
    ·rcases fee73 with ⟨q7,q2⟩|⟨q7,q2,j4⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k0 1 q0 q6)
      ·exact False.elim (FQ.f3 _k2 0 q8 q6)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q8 q1)
       ·exact FQ.g16 _k10 4 w8 w9 w3 m1 m6 t8 un ezr erz q3 q5 q9 q2 q6 q1
       ·exact FQ.g16 _k8 8 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k9 13 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 j3
       ·exact FQ.g16 _k10 5 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 q9 q2 q1
       ·exact FQ.g16 _k8 11 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k8 12 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q8 q1)
       ·exact FQ.g16 _k10 6 w8 w9 w3 m1 m6 t8 ut ez ezr q3 q5 q9 q2 j5 q1
       ·exact FQ.g16 _k8 8 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k9 13 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 j3
       ·exact FQ.g16 _k10 5 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 q9 q2 q1
       ·exact FQ.g16 _k8 11 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k8 12 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
      ·exact FQ.g16 _k10 7 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 q9 q2 q6
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q8 q1)
       ·exact FQ.g16 _k10 8 w8 w9 w3 m1 m6 t8 ut ez ezr q3 q5 q9 q2 q6 q1
       ·exact FQ.g16 _k8 8 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k9 13 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 j3
       ·exact FQ.g16 _k10 5 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 q9 q2 q1
       ·exact FQ.g16 _k8 11 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k8 12 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q8 q1)
       ·exact FQ.g16 _k10 9 w8 w9 w3 m1 m6 t8 ut ez ezr q3 q5 q9 q2 q6 q1
       ·exact FQ.g16 _k8 8 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k9 13 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 j3
       ·exact FQ.g16 _k10 5 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 q9 q2 q1
       ·exact FQ.g16 _k8 11 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
       ·exact FQ.g16 _k8 12 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q1
     ·exact FQ.g16 _k10 10 w8 w9 w3 m1 m5 ut ez ezr q3 q5 q4 q0 q9 q2 j4
  ·have fee73:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,j1⟩|q4
   ·exact False.elim (FQ.f8 _k5 1 w3 w6 w7 h.b0 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k0 0 q4 q0)
    ·rcases fee73 with ⟨q7,q2⟩
     ·exact FQ.g16 _k10 11 w8 w9 w6 w7 m1 m6 w0 ez ezr az hz.hw q3 q5 q8 q2
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩
    ·rcases h.cash67 with q7|⟨q7,q2⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q7)
     ·rcases fee73 with ⟨q6,j5⟩
      ·exact FQ.g16 _k10 12 w8 w9 w3 w6 w7 m6 av ezr erz az q3 q5 q4 q2 j5
    ·rcases fee73 with ⟨q7,q2⟩
     ·exact FQ.g16 _k10 13 w8 w9 w3 w6 m1 m6 m5 ut ez q3 q5 q4 q0 q8 q2
    ·rcases fee73 with ⟨q7,q2⟩
     ·exact FQ.g16 _k10 14 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q9 q2
    ·rcases fee73 with ⟨q7,q2⟩
     ·exact FQ.g16 _k10 15 w8 w9 w3 m1 m6 m5 ut ez ezr q3 q5 q4 q0 q9 q2
    ·rcases fee73 with ⟨q7,q2⟩
     ·exact FQ.g16 _k11 0 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 j2 q9 q2
    ·rcases fee73 with ⟨q7,q2⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k0 1 q0 q6)
      ·exact False.elim (FQ.f3 _k2 0 q8 q6)
      ·exact FQ.g16 _k11 1 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q6
      ·exact FQ.g16 _k11 2 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 j5
      ·exact FQ.g16 _k11 3 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 q9 q2 q6
      ·exact FQ.g16 _k11 4 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q6
      ·exact FQ.g16 _k11 5 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q6
    ·rcases fee73 with ⟨q7,q2⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k0 1 q0 q6)
      ·exact False.elim (FQ.f3 _k2 0 q8 q6)
      ·exact FQ.g16 _k11 1 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q6
      ·exact FQ.g16 _k11 2 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 j5
      ·exact FQ.g16 _k11 6 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 q9 q2 q6
      ·exact FQ.g16 _k11 4 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q6
      ·exact FQ.g16 _k11 5 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q2 q6
  ·have fee73:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,j1⟩|q4
   ·exact False.elim (FQ.f8 _k5 2 w3 w6 w7 h.b0 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k0 0 q4 q0)
    ·rcases fee73 with ⟨q7,q2⟩
     ·exact FQ.g16 _k11 7 w8 w9 w3 w6 w7 m1 m6 w0 av ezr erz q3 q5 q8 q2
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩
    ·rcases h.cash67 with q7|⟨q7,q2⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q7)
     ·rcases fee73 with ⟨q6,j5⟩
      ·exact FQ.g16 _k11 8 w8 w9 w3 w6 w7 m6 av ezr erz az q3 q5 q4 q2 j5
    ·rcases fee73 with ⟨q7,q2⟩
     ·exact FQ.g16 _k11 9 w8 w9 w3 w6 m1 m6 m5 ut ez q3 q5 q4 q0 q8 q2
    ·rcases fee73 with ⟨q7,q2⟩
     ·exact FQ.g16 _k11 10 w8 w9 w3 w6 m1 m6 m5 ut ez erz q3 q5 q0 q9 q2
    ·rcases fee73 with ⟨q7,q2⟩
     ·exact FQ.g16 _k11 11 w8 w9 w3 m1 m6 m5 ut ez ezr q3 q5 q4 q0 q9 q2
    ·rcases fee73 with ⟨q7,q2⟩
     ·exact FQ.g16 _k11 12 w8 w9 w3 w6 m1 m6 ut ez erz q3 q5 q0 j2 q9 q2
    ·rcases fee73 with ⟨q7,q2⟩
     ·exact FQ.g16 _k11 13 w8 w9 w3 m1 m6 m5 ut ez ezr q3 q5 q4 q0 q9 q2
    ·rcases fee73 with ⟨q7,q2⟩
     ·exact FQ.g16 _k11 14 w8 w9 w3 m1 m6 m5 ut ez ezr q3 q5 q4 q0 q9 q2
  ·have fee73:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,j1,j7⟩|⟨q4,j1,j7⟩|⟨q4,j1⟩
   ·exact FQ.g15 _k7 2 w8 w9 m0 m6 w1 um ut uv uk ez kwz q3 q5 j7
   ·exact FQ.g15 _k7 3 w8 w9 m0 w1 um ut uv uk ez kwz q3 q5 j1 j7
   ·exact FQ.g15 _k7 4 w8 w9 h.q.he.2 m0 m6 w1 ut uv uk ez kwz q5 q4 j1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.pole.1;have w0:=h.pay.floor;have w1:=h.pay.pos;have w4:=h.q.he.2;have w6:=h.q.hv.1;have w7:=h.q.hv.2;have w8:=h.q.hc;have w9:=h.q.hL;have m0:=h.q.hi;have m2:=h.q.ha;have m6:=h.cz;have m8:=h.b0;have m9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,y8⟩|⟨q3,q5,y8⟩|⟨q3,q5⟩
  ·have fee73:=LocalBands73.low mix q3
   rcases hf with q4|q4
   ·rcases fee73 with ⟨q0,q8⟩
    ·rcases h.fix with q7|⟨q7,q2,j4⟩
     ·rcases step53 p (20429) with q6|q6
      ·rcases step53 w (-5126) with q1|q1
       ·exact False.elim (FQ.f7 _k4 0 w6 w7 m2 h.q.hK w0 ie q6 q1)
       ·rcases splitMultiple53 hb0 (by decide) (-49) with j8|j8
        ·exact FQ.g17 _k13 0 w9 w4 w6 w7 m2 h.q.hK m6 w0 ut cm q5 q4 q8 q7 q1 j8
        ·exact FQ.g17 _k13 1 w9 w4 w6 w7 m2 h.q.hK m6 w0 ut cm hg q5 q4 q8 q7 j8
      ·rcases h.bucket hg with q1|⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3⟩
       ·rcases step53 w (-5126) with j8|j8
        ·rcases step53 p (20433) with j9|j9
         ·rcases splitMultiple53 hb0 (by decide) (-49) with y3|y3
          ·exact FQ.g17 _k13 2 w8 w9 w4 w6 w7 m2 h.q.hK m6 w0 ut q5 q8 q7 q1 j9 y3
          ·exact False.elim (FQ.f8 _k5 3 w6 w7 ut lf q7 j8 j9 y3)
         ·rcases splitMultiple53 hb0 (by decide) (-49) with y3|y3
          ·exact FQ.g16 _k11 15 w8 w9 w4 w6 w7 h.q.hK m6 ut lf q5 q4 q8 q7 q1 y3
          ·exact FQ.g16 _k12 0 w8 w9 w4 w6 w7 m6 ut hg lf q5 q4 q8 q7 j8 y3
        ·rcases h.vCases with j9|⟨j9,o8,t5,t6,t7,o9⟩
         ·rcases splitMultiple53 hb0 (by decide) (-49) with y3|y3
          ·exact FQ.g16 _k12 1 w8 w9 w4 w7 h.q.hK m6 ut q5 q8 q7 q6 q1 j8 j9 y3
          ·exact FQ.g16 _k12 2 w8 w9 w4 w7 h.q.hK m6 ut hg q5 q4 q8 q7 q6 j9 y3
         ·exact FQ.g17 _k13 3 w8 w9 w4 w7 m6 w0 uk hg lf q5 q4 q8 q7 j9 o8 o9
       ·exact FQ.g17 _k13 4 w9 w4 w6 w7 m2 h.q.hK m6 w0 ut lf q5 q4 q8 q7 q1 j3
       ·exact FQ.g17 _k13 5 w9 w4 w6 w7 m2 h.q.hK m6 w0 ut lf q5 q4 q8 q7 q1 j3
       ·exact FQ.g17 _k13 6 w9 w4 w6 w7 m2 h.q.hK m6 w0 ut lf q5 q4 q8 q7 q1 j3
     ·exact FQ.g17 _k13 7 w9 w4 w6 w7 m6 w1 w0 um av uk cm hg q5 q4 q8 j4
   ·rcases fee73 with ⟨q0,q8⟩
    ·exact FQ.g17 _k13 8 w9 w4 m0 m2 m8 m9 m6 w1 t8 un av cm hg q3 q5 q4 q8
  ·have fee73:=LocalBands73.one mix q3 (by decide)
   rcases hf with q4|q4
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q7,q2,j4⟩
     ·exact FQ.g16 _k12 3 w9 w4 m0 m8 m9 m6 w1 t8 uv cm hg ie q3 q5 q4 j4
    ·rcases h.bucket hg with q7|⟨q7,q2⟩|⟨q7,q2⟩|⟨q7,q2⟩
     ·exact False.elim (FQ.f1 _k0 2 q0 q7)
     ·rcases fee73 with ⟨q6,j5,y0⟩
      ·exact FQ.g16 _k12 4 w9 w4 m0 m8 m9 m6 w1 t8 uv ie q3 q5 q4 q0 q2 y0
     ·rcases fee73 with ⟨q6,j5,y0⟩
      ·exact FQ.g16 _k12 5 w9 w4 m0 m8 m9 m6 w1 t8 uv ie q3 q5 q4 q7 q2 y0
     ·rcases fee73 with ⟨q6,j5,y0⟩
      ·exact FQ.g16 _k12 6 w9 w4 m0 m8 m9 m6 w1 t8 uv ie q3 q5 q4 q7 q2 y0
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q7,q2,j4⟩
     ·exact FQ.g17 _k13 9 w9 w4 m0 m2 m8 m9 m6 w1 t8 un av cm hg q3 q5 q4 j4
    ·rcases h.bucket hg with q7|⟨q7,q2⟩|⟨q7,q2⟩|⟨q7,q2⟩
     ·exact False.elim (FQ.f1 _k0 2 q0 q7)
     ·rcases fee73 with ⟨q6,j5,y0⟩
      ·exact FQ.g17 _k13 10 w9 w4 m0 m2 m8 m9 m6 w1 t8 un av q3 q5 q4 q0 q2 y0
     ·rcases fee73 with ⟨q6,j5,y0⟩
      ·exact FQ.g17 _k13 11 w9 w4 m0 m2 m8 m9 m6 w1 t8 un av q3 q5 q4 q7 q2 y0
     ·rcases fee73 with ⟨q6,j5,y0⟩
      ·exact FQ.g17 _k13 12 w9 w4 m0 m2 m8 m9 m6 w1 t8 un av q3 q5 q4 q7 q2 y0
  ·have fee73:=LocalBands73.middle mix q3 (by decide) hp
   rcases id hp with q4|⟨q4,j1⟩|q4
   ·exact False.elim (FQ.f3 _k2 1 q3 q4)
   ·rcases fee73 with ⟨q0,q8,j2⟩|⟨q0,q8⟩
    ·exact FQ.g16 _k12 7 w4 m0 m8 m9 m6 w1 t8 un uv cm gr her q3 y8 j1 j2
    ·exact False.elim (FQ.f3 _k2 2 q4 q0)
   ·rcases fee73 with ⟨q0,q8,j2⟩|⟨q0,q8⟩
    ·exact False.elim (FQ.f3 _k2 3 q4 q0)
    ·exact FQ.g17 _k13 13 w9 w4 m6 w0 um ut uv av cm ie gr her hw y8 q4 q8
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,j1⟩
   ·exact FQ.g17 _k13 14 w9 w4 m6 w0 um ut uv av cm ie gr her hw q3 y8 j1
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,j1⟩
   ·exact FQ.g17 _k13 15 w9 w4 m6 w0 um ut uv av cm ie gr her hw q3 q5 j1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.pole.1;have w1:=h.pay.pos;have w4:=h.q.he.2;have w7:=h.q.hv.2;have w8:=h.q.hc;have m0:=h.q.hi;have m6:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q7,q2⟩:=mixCell
     exact FQ.g18 _k17 0 w8 w4 m0 h.q.ha m6 w1 t8 un av hg hk hs hL wax1 q4 q7 q2
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q7:=q4
      obtain ⟨q6,j5⟩:=mixCell
      exact FQ.g17 _k14 0 w8 w4 m0 w7 m6 w1 t8 uv hg hk hs hL wax1 q4 q6 j5
     ·have q7:=q4
      obtain ⟨q6,j5⟩:=mixCell
      exact False.elim (FQ.f2 _k1 0 hg q8 q6)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q7,q2,j4,y4⟩:=mixCell
     exact FQ.g18 _k17 1 w8 w4 m0 h.q.ha m6 w1 t8 un av hg hk hs wax1 wax3 q4 q7 y4
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q7:=q4
      obtain ⟨q6,j5,y0,y6⟩:=mixCell
      exact FQ.g17 _k14 1 w8 w4 m0 w7 m6 w1 t8 uv hg hk hs wax1 wax3 q4 q6 y6
     ·have q7:=q4
      obtain ⟨q6,j5,y0,y6⟩:=mixCell
      exact False.elim (FQ.f2 _k1 1 hg q8 q6)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q7,q2,j4,y4⟩:=mixCell
     exact FQ.g18 _k17 2 w8 w4 m0 h.q.ha m6 w1 t8 un av hg hk hs wax1 wax3 q4 q7 y4
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q7:=q4
      obtain ⟨q6,j5,y0,y6⟩:=mixCell
      exact FQ.g17 _k14 2 w8 w4 m0 w7 m6 w1 t8 uv hk hs j0 wax1 wax3 q4 q0 y6
     ·have q7:=q4
      obtain ⟨q6,j5,y0,y6⟩:=mixCell
      exact False.elim (FQ.f2 _k1 2 hg q8 q6)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q7,q2,j4⟩:=mixCell
     exact FQ.g18 _k17 3 w8 w4 m0 m6 w1 t8 ut av ue hk hs rv lmu j0 wax2 q4 j4
    ·have q0:=q4
     obtain ⟨q7,q2,j4⟩:=mixCell
     rcases h.vCases with q6|⟨q6,j5,y0,y6,t0,o0⟩
     ·rcases h.cash67 with q1|⟨q1,j3⟩
      ·exact FQ.g16 _k12 8 w8 h.q.hr m6 w1 re ut ue hk hs j0 wax0 wax2 j4 q6 q1
      ·rcases h.uCases with j8|⟨j8,t1,o2,t2,t3⟩
       ·exact FQ.g18 _k17 4 w8 m6 w1 h.oddLimit re ue yn hk hs j0 wax0 wax2 j4 q6 q1 j8
       ·exact FQ.g17 _k14 3 w8 w4 w7 m6 w1 uk ur hk j0 wax0 wax2 j4 q6 j3 j8 o2
     ·have vr:=hv q6
      rcases nearDiv53 nuq with q1|⟨q1,j3⟩
      ·exact FQ.g17 _k14 4 w8 w4 w7 m6 w1 t8 hk hs j0 wax0 wax2 q4 j4 q6 o0 q1
      ·rcases splitGap53 h.q.hp (by decide) (0) with j8|j8
       ·exact False.elim (FQ.f2 _k1 3 w4 vr j8)
       ·exact FQ.g16 _k12 9 w8 m0 m6 w1 t8 ie hk hs j0 wax0 wax2 j4 q6 o0 j8
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k18 0 w4 m0 h.q.ha m6 w1 t8 un av cm hk hs hL lmu2 j0 y2 y q4 q0
    ·exact FQ.g19 _k18 1 w4 m0 m6 w1 t8 un uv av cm hk hs rv lmu2 j0 y2 y q4 q0
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q8⟩
    ·rcases nu with q7|q7
     ·exact FQ.g19 _k18 2 w4 m0 m6 w1 t8 un av cm ie hk hs lmu j0 y2 y q4 q0 q7
     ·exact FQ.g18 _k17 5 w4 h.b0 h.so m6 w1 t8 un uv cm ie hk lmu2 j0 y2 y q4 q0 q7
    ·rcases nu with q7|q7
     ·exact FQ.g19 _k18 3 w4 m0 m6 w1 t8 un av ue cm hk hs rv lmu j0 y2 y q8 q7
     ·exact FQ.g18 _k17 6 w4 m0 m6 w1 ut uv ue cm hk hs rv j0 y2 y q0 q8 q7
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.pole.1;have w0:=h.pay.floor;have w1:=h.pay.pos;have w4:=h.q.he.2;have w6:=h.q.hv.1;have w7:=h.q.hv.2;have w8:=h.q.hc;have w9:=h.q.hL;have m0:=h.q.hi;have m2:=h.q.ha;have m6:=h.cz;have m8:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,y1⟩|⟨j0,y1⟩|⟨j0,y1⟩
  ·have both73:=mainBands73 (by decide) (one j0) (mainY j0) (mainY j0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k5 4 w6 w7 m2 m8 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k5 5 w6 w7 m2 m8 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨q4,j1,j7⟩
    ·exact FQ.g17 _k14 5 w8 w4 w7 m8 m6 w1 t8 un av hg la hw high.eq wax0 wax1 wax2 j7
   ·rcases fee73 with ⟨q4,j1⟩
    ·rcases splitGap53 h.q.hp (by decide) (230) with q0|q0
     ·rcases h.vCases with q7|⟨q7,q2,j4,y4,o3,o4⟩
      ·rcases splitGap53 h.q.hp (by decide) (229) with q6|q6
       ·exact False.elim (FQ.f9 _k6 0 w4 w6 w7 m2 m8 h.so hg high.eq wax0 q6)
       ·exact FQ.g17 _k14 6 w8 w9 w4 m0 m8 m6 w1 ut av hg la high.eq wax0 wax1 j1 q7 q6
      ·exact False.elim (FQ.f6 _k3 0 w4 hg high.eq wax0 q0 q2 y4)
     ·exact FQ.g16 _k12 10 w8 w9 m0 m8 h.so m6 w1 t8 un uv ie j0 wax0 wax1 j1 q0
   ·rcases fee73 with ⟨q4,j1,j7,j6⟩
    ·exact FQ.g17 _k14 7 w8 w4 m0 m8 m6 w1 t8 un av hg ie la high.eq wax0 wax1 wax3 j6
   ·rcases fee73 with ⟨q4,j1,j7⟩
    ·rcases splitGap53 h.q.hp (by decide) (179) with q0|q0
     ·rcases h.vCases with q7|⟨q7,q2,j4,y4,o3,o4⟩
      ·rcases splitGap53 h.q.hp (by decide) (178) with q6|q6
       ·exact False.elim (FQ.f9 _k6 1 w4 w6 w7 m2 m8 h.so hg high.eq wax0 q6)
       ·rcases h.uCases with q1|⟨q1,j3,o1,o5,y9⟩
        ·exact FQ.g18 _k17 7 w8 w9 m0 m8 m6 w1 t8 yn ya la high.eq j0 wax0 wax2 j7 q7 q6 q1
        ·exact False.elim (FQ.f9 _k6 2 w4 w6 w7 m8 h.so hg high.eq wax0 q0 o1)
      ·exact False.elim (FQ.f6 _k3 1 w4 hg high.eq wax0 q0 q2 y4)
     ·exact FQ.g16 _k12 11 w8 w9 m0 m8 h.so m6 w1 t8 un uv ie j0 wax0 wax2 j7 q0
   ·rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,y5⟩|⟨q4,j1,j7,j6,y5⟩
    ·rcases h.cash67 with q0|⟨q0,q8⟩
     ·exact False.elim (FQ.f1 _k0 0 q4 q0)
     ·rcases fee73 with ⟨q7,q2,j4,_⟩
      ·rcases splitGap53 h.modT (by decide) (174) with q6|q6
       ·rcases h.vCases with q1|⟨q1,j3,o1,o5,y9,o6⟩
        ·exact FQ.g17 _k14 8 w8 m6 w0 av ie lm high.eq high.w2 j0 wax0 wax1 wax2 q8 j4 q6 q1
        ·exact False.elim (FQ.f1 _k0 0 q4 y9)
       ·exact FQ.g17 _k14 9 w8 w4 w6 m6 w0 av ie lm high.eq high.w2 j0 wax0 wax1 wax2 j4 q6
    ·rcases fee73 with ⟨q0,q8,j2,_⟩
     ·rcases step53 p (1653) with q7|q7
      ·exact FQ.g17 _k14 10 w8 w4 w6 m6 ut ie high.eq j0 wax0 wax1 wax2 q4 j7 j6 j2 q7
      ·rcases h.vCases with q6|⟨q6,j5,y0,y6,t0,o0⟩
       ·rcases step53 k (426) with q1|q1
        ·exact FQ.g17 _k14 11 w8 w4 w7 m2 m6 ut hg high.eq wax1 wax2 q4 j7 j2 q7 q6 q1
        ·exact FQ.g17 _k14 12 w8 w4 w7 m2 m6 ut high.eq j0 wax0 wax1 wax2 q4 j6 j2 q6 q1
       ·exact FQ.g17 _k14 13 w8 w4 w7 m6 t8 high.eq high.w2 j0 wax0 wax1 wax2 j6 j2 q6 j5 o0
    ·rcases fee73 with ⟨q0,q8,j2,_⟩
     ·rcases h.vCases with q7|⟨q7,q2,j4,y4,o3,o4⟩
      ·exact FQ.g17 _k14 14 w8 w4 m2 m6 ut lm high.eq j0 wax0 wax1 wax2 q4 j1 j6 j2 q7
      ·exact False.elim (FQ.f6 _k3 2 w4 m0 high.w2 j7 q7 q2)
    ·rcases fee73 with ⟨q0,q8,j2,_⟩
     ·exact FQ.g17 _k14 15 w8 w4 w6 m6 ut ie lm high.eq j0 wax0 wax1 wax2 q4 j1 j6 j2
    ·rcases fee73 with ⟨q0,q8,j2,_⟩
     ·exact FQ.g17 _k14 15 w8 w4 w6 m6 ut ie lm high.eq j0 wax0 wax1 wax2 q4 j1 j6 j2
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,y5⟩|⟨q4,j1,j7,j6,y5⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k0 0 q4 q0)
      ·rcases fee73 with ⟨q7,q2⟩
       ·exact FQ.g17 _k15 0 w8 w9 w4 w6 w7 m6 w0 av lm high.eq high.w2 j0 wax0 y7 q8 q2
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k15 1 w8 w9 w4 w6 m2 m6 ut ie high.eq j0 wax0 y7 q4 j7 j6 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k15 2 w8 w9 w4 m6 ut ie lm high.eq high.w2 high.w5 j0 wax0 y7 q4 j6 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k15 3 w8 w9 w4 w6 m6 ut ie lm high.eq j0 wax0 y7 q4 j1 j6 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k15 3 w8 w9 w4 w6 m6 ut ie lm high.eq j0 wax0 y7 q4 j1 j6 q8
    ·rcases h.mains60 high with ⟨q4,j1⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6⟩|⟨q4,j1,j7,j6,y5⟩|⟨q4,j1,j7,j6,y5⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k0 0 q4 q0)
      ·rcases fee73 with ⟨q7,q2⟩
       ·exact FQ.g17 _k15 4 w8 w9 w4 w6 m6 w0 av ie lm high.eq high.w2 j0 wax1 ge8 q8 q2
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k15 5 w8 w9 w6 w7 m2 m6 ut ie high.eq j0 wax1 ge8 q4 j7 j6 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k15 6 w8 w9 w4 m6 ut ie lm high.eq high.w2 high.w5 j0 wax1 ge8 q4 j6 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k15 7 w8 w9 w4 w6 m6 ut ie lm high.eq j0 wax1 ge8 q4 j1 j6 q8
     ·rcases fee73 with ⟨q0,q8⟩
      ·exact FQ.g17 _k15 7 w8 w9 w4 w6 m6 ut ie lm high.eq j0 wax1 ge8 q4 j1 j6 q8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j0 with q4|⟨q4,j1⟩|q4
   ·exact FQ.g17 _k15 8 w9 w4 m0 m8 m6 w1 t8 un av ie la high.eq j0 y1 y y2 q4
   ·exact FQ.g17 _k15 9 w4 m0 m8 m6 w1 t8 un av ie la high.eq j0 y1 y y2 q4 j1
   ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9,t4⟩|⟨q0,q8,j2,q9,t4⟩
    ·rcases h.cash67 with q7|⟨q7,q2⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q7)
     ·rcases splitGap53 h.q.hp (by decide) (340) with q6|q6
      ·exact False.elim (FQ.f6 _k3 3 w4 w6 w7 m2 lm j0 q6)
      ·rcases h.vCases with q1|⟨q1,j3,o1,o5,y9,o6⟩
       ·rcases h.uCases with j8|⟨j8,t1,o2,t2,t3⟩
        ·rcases step53 T (355) with j9|j9
         ·linarith only[w9,m6,w0,ie,lm,high.eq,j0,y1,y,y2,q4,q2,q6,q1,j8,j9]
         ·exact FQ.g17 _k15 10 w9 w6 w7 m6 w0 ie lm high.eq j0 y1 y y2 q4 q6 j8 j9
        ·rcases splitGap53 h.q.hp (by decide) (341) with j9|j9
         ·exact False.elim (FQ.f6 _k3 4 w4 w6 w7 lm j0 o2 j9)
         ·exact FQ.g17 _k15 11 w9 w7 m6 w0 um ie high.eq high.w5 j0 y1 y y2 q4 q2 q1 j9
       ·exact False.elim (FQ.f1 _k0 0 q0 y9)
    ·rcases splitGap53 h.q.hp (by decide) (340) with q7|q7
     ·exact False.elim (FQ.f6 _k3 3 w4 w6 w7 m2 lm j0 q7)
     ·rcases step53 p (798) with q6|q6
      ·exact FQ.g17 _k15 12 w9 w4 w6 m6 ut ie high.eq j0 y1 y y2 q4 q0 j2 q9 q6
      ·rcases h.vCases with q1|⟨q1,j3,o1,o5,y9,o6⟩
       ·rcases step53 a (0) with j8|j8
        ·exact FQ.g17 _k15 13 w9 m6 ut ie lm high.eq j0 y1 y y2 q4 q0 q9 q7 q1 j8
        ·rcases step53 k (725) with j9|j9
         ·exact FQ.g17 _k15 14 w9 w4 w7 m6 ut high.eq j0 y1 y y2 q0 j2 q6 q1 j8 j9
         ·exact FQ.g17 _k15 15 w9 w4 w7 m6 ut high.eq j0 y1 y y2 q0 j2 q9 q1 j8 j9
       ·exact FQ.g17 _k16 0 w9 w4 w7 m6 t8 high.eq high.w2 j0 y1 y y2 q4 q9 q1 j3 o6
    ·rcases h.vCases with q7|⟨q7,q2,j4,y4,o3,o4⟩
     ·rcases step53 i (0) with q6|q6
      ·exact FQ.g17 _k16 1 w9 w4 m2 m6 ut lm high.eq j0 y1 y y2 q4 q0 q9 q7 q6
      ·exact False.elim (FQ.f3 _k2 4 w4 q8 q7 q6)
     ·exact False.elim (FQ.f6 _k3 2 w4 m0 high.w2 j2 q7 q2)
    ·exact FQ.g17 _k16 2 w9 w6 w7 m6 ut ie lm high.eq j0 y1 y y2 q4 q0 q8 q9
    ·exact FQ.g17 _k16 3 w9 w4 w6 m6 ut ie lm high.eq j0 y1 y y2 q4 q0 q8 q9
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j0 with q4|⟨q4,j1,j7⟩|q4
   ·exact FQ.g17 _k16 4 w9 w4 m0 m8 m6 w1 t8 un av ie la high.eq j0 y1 y y2 q4
   ·exact FQ.g17 _k16 5 w4 m0 m8 m6 w1 t8 un av la high.eq high.w2 j0 y1 y y2 q4 j1
   ·exact FQ.g17 _k16 6 w9 w4 w6 m6 w0 ut av ie lm high.eq high.w2 j0 y1 y y2 q4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k16 7 w9 w4 m0 m6 w1 t8 w0 un av lm high.eq high.w2 j0 y1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

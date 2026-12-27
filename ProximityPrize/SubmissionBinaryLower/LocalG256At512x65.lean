import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
namespace ProximityPrize.SubmissionBinaryLower
namespace _F626_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def Vt:=s (m 8 v3) (m 4 v7)
def Vu:=m 4 (a (s v3 v4) v7)
def Vv:=a (a (a (s (s (m 2 v9) (m 5 (a (a Vt v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)
def Vw:=a (a (a (s (s (m 2 v9) (m 5 (a (a Vt v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14)
def Vx:=m 2 (k 512)
def Vy:=m 5 (a (a Vt v15) v6)
def Vz:=s (s (s (m 5 (a (a Vt v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def VA:=s (s (s (m 5 (a (a Vt v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)
def VB:=a (a (s (m 2 v4) v7) z1) v6
def VC:=s v0 v1
def VD:=a (a (a (a (a (a (a (m 1790044105 VC) (m 1773050284 v1)) (m (-1665436117) v2)) (m 345977566 v3)) (m 1030038372 (s v4 v5))) (m (-1376015833) v6)) (m (-430725405) (s v7 v5))) (m 15000000020 v8)
def VE:=a (a (a (a (a (a (a (m 1791594112 VC) (m 1772573279 v1)) (m (-1664926590) v2)) (m 345922992 v3)) (m 1029705196 (s v4 v5))) (m (-1375621168) v6)) (m (-431475292) (s v7 v5))) (m 131029922 v8)
def VF:=a (a (a (a (a (a (a (m 1768152009 VC) (m 1780391464 v1)) (m (-1672322880) v2)) (m 374013507 v3)) (m 1007701024 (s v4 v5))) (m (-1381707511) v6)) (m (-277161092) (s v7 v5))) (m 30648866 v8)
def VG:=a (a (a (a (a (a (a (m 1754015519 VC) (m 1861176161 v1)) (m (-1748795582) v2)) (m 359080969 v3)) (m 1085558767 (s v4 v5))) (m (-1444623736) v6)) (m (-275547253) (s v7 v5))) (m 37660526 v8)
def VH:=a (a (a (a (a (a (a (m 1771240425 VC) (m 1855431476 v1)) (m (-1743360899) v2)) (m 381649224 v3)) (m 1058518359 (s v4 v5))) (m (-1440151583) v6)) (m (-279160715) (s v7 v5))) (m 33699160 v8)
def VI:=m 3 (k 512)
def VJ:=a (a (a (a (a (a (a (m 1774880742 VC) (m 1778147362 v1)) (m (-1670199877) v2)) (m 558127555 v3)) (m 821839975 (s v4 v5))) (m (-1379960510) v6)) (m (-82056819) (s v7 v5))) (m 235777788 v8)
def VK:=a (a (a (a (a (a (a (m 1865435965 VC) (m 1747946257 v1)) (m (-1641628520) v2)) (m 484701530 v3)) (m 871754878 (s v4 v5))) (m (-1356449388) v6)) (m (-7576514) (s v7 v5))) (m 396340163 v8)
def VL:=s (a (m 3 v6) v2) (m 2 v0)
def VM:=a (a (a (a (a (a (a (m 17491843 VC) (m 17867274 v1)) (m (-16783322) v2)) (m 3998760 v3)) (m 9868150 (s v4 v5))) (m (-13866311) v6)) (m (-2823186) (s v7 v5))) (m 448575 v8)
def VN:=a (a (a (a (a (a (a (m 17490731 VC) (m 17867645 v1)) (m (-16783673) v2)) (m 4003096 v3)) (m 9864103 (s v4 v5))) (m (-13866599) v6)) (m (-2820666) (s v7 v5))) (m 431926 v8)
def VO:=a (a (a (a (a (a (a (m 17496592 VC) (m 17865690 v1)) (m (-16781823) v2)) (m 4002486 v3)) (m 9863192 (s v4 v5))) (m (-13865078) v6)) (m (-2811703) (s v7 v5))) (m 424846 v8)
def VP:=s (s (s Vy (m 42 v0)) (k 16)) (m 15 v15)
def VQ:=m (-3) (k 512)
def VR:=s v4 v6
def VS:=s (s Vt (k 34)) (m 31 v0)
def VT:=m (-2) (k 512)
def VU:=s (m 4 v11) (m 2 (a v4 v0))
def VV:=m 2 v11
def VW:=m 5 (a (a Vt v16) v6)
def VX:=m 4 (a (s v3 v4) v6)
def VY:=s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1
def VZ:=s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)
def W0:=m (-4) (k 512)
def W1:=m (-6) (k 512)
def W2:=s (a Vy (m 15 v6)) (m 42 v0)
def W3:=s (s (s (a (m 5 (a (a Vt v17) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)
def W4:=s z1 v6
def W5:=s v2 v3
def W6:=m 4 v11
def W7:=m 3 (a (a v9 (k 34)) (m 31 v0))
def W8:=m 20 (s (a (k 3) v2) (m 2 v0))
def W9:=m (-12) (k 512)
def Wa:=m 4 (a (s v3 v4) v5)
def Wb:=s v10 (m 2 v5)
def Wc:=n (k 512)
def Wd:=m 2 (a (k 170) z1)
def We:=a (a (s (m 2 v2) v4) z1) v3
def Wf:=s (s (s (a VW (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def Wg:=a (s (m 4 v2) (m 3 v0)) v1
def Wh:=s (a (m 3 v3) v1) (m 2 v0)
def Wi:=s (a (m 3 v4) v1) (m 2 v0)
def Wj:=m 4 (a VC v2)
def Wk:=m 5 (k 512)
def Wl:=m 4 (k 512)
def Wm:=a (a (m 2 v4) v0) z1
def Wn:=m 20 (s (a (a (m 2 W4) v4) z1) (m 2 v7))
def Wo:=a (s (m 2 v4) v7) v6
def Wp:=m 5 (a (a (s (m 8 v2) (m 4 v6)) v10) v5)
def Wq:=a v2 (m 3 v5)
def Wr:=s (m 2 v3) v5
def Ws:=m 4 (a W5 v5)
def Wt:=s (m 2 v7) (m 2 v0)
def Wu:=m 2 (s (m 3 v4) VV)
def Wv:=m 15 (k 512)
def Ww:=s W6 (k 512)
def Wx:=m 10 v5
def Wy:=a z0 z1
def eZ:=T (a (a (a (a (a VM (m 252280 v9)) (m 1836973 v10)) (m 538224 v11)) (m 355293 v12)) (m 235265 v13)) z0
def d:=L z0 v8
def c:=L z0 v0
def b:=L z0 v1
def o:=L Wg (s (m 2 v3) v7)
def g:=L z0 v9
def f:=L z0 v10
def I:=L z0 v5
def bm:=L (a v6 v5) (a v4 v0)
def J:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def D:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def fv:=E (a (s v3 v4) v7) z0
def y:=L z0 v11
def e:=L z0 v12
def N:=L z0 v13
def h:=L z0 v2
def br:=L (a v0 v2) z1
def jZ:=L Wg (s (m 2 v3) v6)
def Iz:=L (s (m 2 v6) (m 2 v0)) v7
def IA:=L v6 (a v4 v0)
def N9:=E VX (k 512)
def IE:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def cd:=L Wc v11
def bz:=L VT v12
def bc:=L z0 v4
def gF:=L (a (a VS v14) v6) v9
def IK:=L Wq v14
def b1:=L (a (a v6 v0) v2) z1
def ce:=L v7 (a v4 v0)
def x:=E Vu (k 512)
def b0:=L W0 v13
def l1:=L (a (s (m 5 (a (a Vt v14) v6)) (m 18 v10)) Wx) v9
def gh:=L Wt v14
def iU:=L (s (a (s (m 5 (a (a Vt v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) W7
def j:=L v6 z1
def d2:=L v14 Wm
def yV:=L v3 (s v14 (m 2 v7))
def q:=L z0 v6
def i:=L (m 2 v5) v10
def A:=L v10 z0
def yX:=L (s Vz W8) (m 2 v9)
def yY:=L (s Vz (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def ck:=L z0 v14
def cV:=L v6 v4
def z2:=L (a v4 (m 2 v7)) (m 2 v14)
def z4:=L (s Vz (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def oB:=L v0 z0
def IU:=L (k 2) v0
def U5:=L (a (s v2 (m 2 v1)) z1) v0
def U6:=L v0 (s v2 (m 2 v1))
def MD:=L z0 (a Vw (m 20 (s (a (m 3 W4) v2) (m 2 v0))))
def MF:=L z0 (a Vw Wn)
def i5:=L (s Vz (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def MN:=L z0 (a Vw (m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 W4)) v6) z1)))
def MO:=L z0 (a (m 6 Vw) (m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 W4)) (m 3 v6)) v0) (k 8))))
def MQ:=L z0 (a (m 12 Vw) (m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 W4)) (m 7 v6)) (k 16))))
def za:=L (s Vz (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bp:=L v5 z1
def cm:=L (s (m 5 VS) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bv:=E Vu Vx
def df:=L (m (-8) (k 512)) v13
def bV:=L VI Vu
def dg:=L W9 v13
def cv:=L v5 (a v3 v0)
def ei:=L (m 2 v2) (a v3 v0)
def dA:=L z0 (a (a v3 v7) v0)
def d3:=L Vu Wc
def go:=L (m 3 Vu) v13
def bW:=T (a (a (a (a (a (a (a VM (m 27732771 v6)) (m 252280 v9)) (m 1836973 v10)) (m (-5336112) v11)) (m 538224 v12)) (m 355293 v13)) (m 235265 v14)) z0
def l:=L Wc v12
def B:=L VT v13
def W:=L (a v2 v5) z1
def V:=L (s v11 (k 512)) v8
def w:=L (k 512) v11
def t:=L (a v0 v2) v6
def dR:=L (a W9 (m 3 Vu)) v14
def cu:=L (s VV v0) v4
def bB:=L z0 v15
def bd:=L Wq v15
def fB:=L Vu z0
def oH:=L (a VV v15) (a v7 v4)
def bn:=L W9 v14
def wD:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def cB:=L v11 v4
def gp:=L Vx Vu
def i6:=L (s (m 3 Vu) Wv) v14
def bY:=L (a (a VS v15) v6) v9
def dB:=L v7 v4
def i7:=L Wk Vu
def b9:=L W0 v14
def bw:=L (m 7 (k 512)) Vu
def b7:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def r:=L Wc v13
def hd:=L v16 (k 512)
def eS:=L (m (-5) (k 512)) v14
def f8:=L (m 4 (s (s (a v15 VV) v7) v4)) v16
def zd:=L v15 (k 512)
def f9:=L VU v15
def he:=L v16 Vx
def gK:=L Vx v12
def eO:=L Vx v14
def yD:=L v15 Vx
def wc:=L v16 VI
def jX:=L (k 512) v13
def cx:=L (m 9 (k 512)) v14
def yE:=L v15 VI
def cS:=L (m 2 v5) (a v4 v0)
def z:=E v11 (k 512)
def jY:=L Wl v12
def iR:=L VI v13
def Is:=L (s v16 (k 512)) v12
def yF:=L (s v16 Vx) v13
def bP:=L Vx v11
def yG:=L (a VQ (m 3 v16)) v14
def It:=L (s v15 (k 512)) v12
def yH:=L (s v15 Vx) v13
def yI:=L (a VQ (m 3 v15)) v14
def ol:=L z0 v7
def wd:=L Wg Wr
def wf:=L (k 512) v6
def Iu:=L (a v4 z1) v5
def wg:=E v5 (s (a (m 2 v6) v7) v4)
def MZ:=E Wa (m 0 (k 512))
def N0:=E Wa (m 1 (k 512))
def hU:=L (a v4 z1) v7
def b3:=E v7 (s (a VV v15) v4)
def om:=L (m (-9) (k 512)) v14
def N1:=E Wa VI
def N2:=L v4 (k 460)
def dd:=L (a v6 v1) (a (a VY v15) v0)
def es:=E Vu VI
def bu:=L W1 v14
def wh:=L VR (m 2 (k 230))
def wi:=L (a (k 460) z1) v4
def wj:=L (m 2 (a (k 230) z1)) VR
def b5:=L v5 z0
def di:=L (k 2) v10
def oo:=L (k 3) v15
def et:=E Vu Wl
def M:=L VQ v14
def yJ:=L (k 512) v7
def wk:=E v6 (s (a (m 2 v7) v8) v4)
def Iv:=E VX Wk
def N3:=L (s v4 v5) (m 2 (k 178))
def Iw:=L (a v0 v2) v5
def N4:=L v4 (k 358)
def N5:=L (m 2 (a (k 178) z1)) (s v4 v5)
def cq:=E Vu Wk
def bA:=L (m 0 (k 512)) v14
def hV:=L (a (k 358) z1) v4
def qO:=L VR (m 2 (k 179))
def b8:=L v2 z0
def JS:=L v2 z1
def wl:=L (k 512) v4
def JT:=E v3 (s (a (m 2 v4) v5) v1)
def JU:=E (m 4 (a VC v3)) Wk
def JV:=L (s v1 v2) (m 2 (k 179))
def Ix:=E v5 z1
def JW:=L (k 4) (s (m 2 v0) v3)
def h8:=L (m 2 (a (k 179) z1)) VR
def wm:=L v7 (k 666)
def wn:=L (a (k 666) z1) v7
def op:=L v3 (k 333)
def gC:=L z1 v5
def qP:=L (a (k 333) z1) v3
def bG:=L (a (m 3 (s v15 v0)) v6) Wu
def ba:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bs:=E Vu (m 6 (k 512))
def e1:=L (a (s Vy (m 18 v10)) Wx) v9
def e2:=L (s (s (s W2 (k 31)) (m 15 v15)) (m 20 (s VB v15))) (m 2 v9)
def hW:=L VR (m 2 (k 170))
def hX:=L z0 (s Wo v15)
def dj:=L Wd VR
def eu:=L (k 2) VL
def hY:=L (s (s (s W2 (k 31)) (m 15 v15)) (m 20 VL)) (m 2 v9)
def l0:=L v3 z1
def Iy:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def N6:=L (s We v5) Wh
def wo:=E v1 z1
def h9:=L (s VB v15) z0
def ha:=L (s (s (a Vy (m 35 v6)) (k 25)) (m 21 v0)) v9
def bE:=L (m (-8) (k 512)) v14
def dH:=L (m 5 v7) (a (a (s (a W6 (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cU:=L (m 8 (k 512)) Vu
def bx:=E v11 Vx
def bo:=E v8 v11
def oq:=L Vu (m 9 (k 512))
def os:=E Vu (m 10 (k 512))
def d0:=L (m 11 (k 512)) Vu
def eP:=L (s (a (a (s Vy (m 4 v10)) Wx) (m 48 v0)) (k 28)) v9
def iS:=L (a v0 v1) z1
def yK:=L (a (m 3 (s v6 v0)) v3) (m 2 (s (m 3 v2) (m 2 v5)))
def qQ:=E v4 (s (a (m 2 v5) v6) v2)
def IB:=E v5 Vx
def N7:=L z0 (s (a (s (m 2 v2) v4) v3) v6)
def JX:=L v2 (k 682)
def fS:=L VL (s VB v15)
def N8:=L VR (m 2 (k 341))
def yL:=L (a (k 682) z1) v4
def IC:=L (m 2 (a (k 341) z1)) VR
def Na:=L v15 z1
def yM:=L (s (s (s W2 (k 21)) (m 15 v15)) (m 20 (s VB v15))) (m 2 v9)
def yN:=L (s (s (s W2 (k 21)) (m 15 v15)) (m 20 VL)) (m 2 v9)
def ID:=L v4 z1
def Nb:=L (a (m 3 (s v7 v0)) v4) (m 2 (s (m 3 v3) (m 2 v6)))
def Nc:=E v5 (s (a (m 2 v6) v7) v3)
def Nd:=E v6 Vx
def JY:=L (m 11 (k 512)) Ws
def Ne:=L (k 2) Wi
def qR:=L v1 z0
def Nf:=L v2 (k 725)
def hZ:=L (a (k 725) z1) v3
def bJ:=E v11 VI
def bK:=L VV (m 3 v8)
def ot:=L Vu Wv
def fw:=E Vu (m 16 (k 512))
def ou:=L (m 17 (k 512)) Vu
def e3:=L Wl v11
def dw:=L Wl v8
def f0:=T (a (a (a (a (a VN (m 252285 v9)) (m 1835228 v10)) (m 527383 v11)) (m 361712 v12)) (m 235055 v13)) z0
def bQ:=T (a (a (a (a (a (a (a VN (m 7203980 v6)) (m 252285 v9)) (m 1835228 v10)) (m (-5310117) v11)) (m 527383 v12)) (m 361712 v13)) (m 235055 v14)) z0
def db:=L (a (k 512) v6) v4
def wp:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def cw:=E v2 z1
def i0:=L (k 2) v4
def gD:=L (m 2 v2) v4
def gE:=E v15 z1
def IF:=L v9 (k 1653)
def IG:=L (a (k 1653) z1) v9
def yO:=L Wy v0
def wq:=L (a (m 3 (s v5 v0)) v3) (m 2 (s (m 3 v2) (m 2 v4)))
def wr:=L (k 2) Wh
def Ng:=L v2 (k 341)
def IH:=L (a (k 341) z1) v4
def Nh:=E v4 Vx
def Ni:=L W5 (m 2 (k 340))
def Nj:=E v2 (s (a (m 2 v3) v4) v0)
def Nk:=E v3 Vx
def Nl:=L z0 (s (a (s (m 2 v0) v2) v1) v4)
def Nm:=L (m 2 (a (k 340) z1)) VC
def Nn:=L v0 (k 682)
def JZ:=L v3 (k 725)
def II:=E v5 (s (a (m 2 v7) v8) v3)
def No:=E v7 Vx
def Np:=L (s (a (a Wr z1) v4) v8) Wi
def Nq:=L (s VZ (m 20 Wi)) (m 2 v6)
def M0:=L (a (k 725) z1) v2
def Nr:=L v6 (k 832)
def Ns:=L v5 (k 1365)
def M1:=E v6 (s (a (m 2 v9) v10) v3)
def M2:=L (m 5 v6) (a (a (s (a (m 4 v9) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def Nt:=E v9 Vx
def Nu:=L (m 11 (k 512)) (m 4 (a W5 v6))
def Nv:=L v8 z0
def Nw:=L (k 2) (s (a (m 3 v5) v1) (m 2 v0))
def Nx:=L v7 (k 832)
def Ny:=L (a (s Wp (m 18 v8)) (m 10 v4)) v7
def Nz:=L (a (k 1365) z1) v4
def IJ:=L (a (k 1365) z1) v7
def ws:=L (k 2) v15
def M3:=L v7 (k 1365)
def M4:=L (a (k 832) z1) v9
def fx:=T (a (a (a (a (a VO (m 252257 v9)) (m 1844428 v10)) (m 527271 v11)) (m 362991 v12)) (m 234309 v13)) z0
def wt:=L v3 (k 144)
def qS:=L v9 (k 2009)
def M5:=E Ws (k 512)
def M6:=L (s (s (s (s (m 5 (a (a (s (m 8 v2) (m 4 v5)) v7) v4)) (m 42 v0)) (k 16)) (m 15 v7)) (m 10 (a (s (s (m 7 v7) (m 12 v5)) (m 4 v3)) (k 3)))) (m 2 v6)
def NA:=L v2 (k 144)
def M7:=L v6 (k 2009)
def M8:=E v7 z1
def M9:=L (k 2) v3
def yP:=L v3 (k 143)
def yQ:=L (a (k 2009) z1) v9
def yR:=L (a (k 143) z1) v3
def IL:=L (a (k 144) z1) v3
def bL:=T (a (a (a (a (a (a (a VO (m 50 v6)) (m 252257 v9)) (m 1844428 v10)) (m (-5306785) v11)) (m 527271 v12)) (m 362991 v13)) (m 234309 v14)) z0
def hb:=L (n v0) v3
def bD:=E v3 (s v4 v7)
def qT:=L v7 z0
def qU:=L Wy v7
def IM:=L v1 z1
def Ma:=L VC (m 2 z0)
def yS:=L (m 2 Wy) VR
def NB:=L (m 2 (a (k 340) z1)) VR
def Mb:=L v15 z0
def Mc:=L Wy v15
def NC:=L z0 (s v15 v16)
def ND:=L (s v15 v16) v15
def f1:=T (a (a (a (a (a (a VD (m 25034378 v9)) (m 167221836 v10)) (m 15000000000 v11)) (m 1170533 v12)) (m 52536119 v13)) (m 25133492 v14)) z0
def U:=L v1 v0
def gG:=L Wt v15
def dx:=L (s (a (s Vy (m 40 v4)) (m 10 v15)) (k 2)) W7
def bg:=L v15 Wm
def eQ:=L v3 (s v15 (m 2 v7))
def gc:=L (s VP W8) (m 2 v9)
def Md:=L (s v15 v16) (a (m 2 v4) (m 2 v0))
def Me:=L v15 (a z1 (s v15 v16))
def fy:=L (s VP (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def gd:=L (a v4 (m 2 v7)) (m 2 v15)
def gf:=L (s VP (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def ov:=L z0 (a Vv (m 20 (s (a (m 3 W4) v2) (m 2 v0))))
def qV:=L z0 (a Vv Wn)
def f2:=L (s VP (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def iT:=L z0 (a Vv (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 W4)) v6) z1)))
def ow:=L z0 (a (m 6 Vv) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 W4)) (m 3 v6)) v0) (k 8))))
def ox:=L z0 (a (m 12 Vv) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 W4)) (m 7 v6)) (k 16))))
def gg:=L (s VP (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def d1:=L (m 3 Vu) v14
def cj:=T (a (a (a (a (a (a (a (a VD (m 2752031716 v6)) (m 25034378 v9)) (m 167221836 v10)) (m (-388491912) v11)) (m 15000000000 v12)) (m 1170533 v13)) (m 52536119 v14)) (m 25133492 v15)) z0
def bb:=L VT v14
def i1:=L (a W9 (m 3 Vu)) v15
def bl:=L z0 v16
def b6:=L Wq v16
def ev:=L (a VV v16) (a v7 v4)
def cy:=L W9 v15
def fz:=L (s (m 3 Vu) Wv) v15
def bM:=L (a (a VS v16) v6) v9
def be:=L W0 v15
def f3:=L Wc v14
def l2:=L v17 (k 512)
def l3:=L (m (-5) (k 512)) v15
def cI:=L (m 4 (s (s (a v16 VV) v7) v4)) v17
def dy:=L VU v16
def l4:=L v17 Vx
def cr:=L Vx v13
def l5:=L Vx v15
def l6:=L v17 VI
def gi:=L (k 512) v14
def dQ:=L (m 9 (k 512)) v15
def gj:=L Wl v13
def oy:=L VI v14
def eE:=L (s v17 (k 512)) v13
def gk:=L (s v17 Vx) v14
def wu:=L (a VQ (m 3 v17)) v15
def yT:=L (s v16 (k 512)) v13
def NE:=L (s v16 Vx) v14
def NF:=L (a VQ (m 3 v16)) v15
def b4:=E v7 (s (a VV v16) v4)
def IN:=L (m (-9) (k 512)) v15
def dI:=L (a v6 v1) (a (a VY v16) v0)
def b2:=L W1 v15
def gH:=L (k 3) v16
def bN:=L VQ v15
def Mf:=L v4 (k 409)
def yU:=L (a (k 409) z1) v4
def NG:=L v16 z0
def Mg:=L v3 (k 307)
def NH:=L Wy v16
def Mh:=L (a (k 307) z1) v3
def bX:=L (m 0 (k 512)) v15
def bH:=L (a (m 3 (s v16 v0)) v6) Wu
def fA:=L (m (-8) (k 512)) v15
def eR:=L (a (s VW (m 18 v10)) Wx) v9
def dz:=L (s (a (a (s VW (m 4 v10)) Wx) (m 48 v0)) (k 28)) v9
def ew:=L (s Wf (m 20 (s VB v16))) (m 2 v9)
def fT:=L z0 (s Wo v16)
def Mi:=L v9 (k 4239)
def NI:=L (a v0 v1) v4
def Mj:=E v7 (k 512)
def Mk:=L (m 7 (k 512)) Ws
def Ml:=L (s VZ (m 20 (s (a (a Wr z1) v4) v8))) (m 2 v6)
def NJ:=L Wd (s v3 v4)
def NK:=L v6 (k 4239)
def NL:=E v8 z1
def Mm:=L (a (k 4239) z1) v9
def fU:=L (s Wf (m 20 VL)) (m 2 v9)
def fV:=L (s VB v16) z0
def fW:=L (s (s (a VW (m 35 v6)) (k 25)) (m 21 v0)) v9
def bT:=T (a (a (a (a (a (a (a VK (m 24678674 v9)) (m 366179461 v10)) (m 3471623153 v11)) (m 47180442 v12)) (m 4876016 v13)) (m 9664837 v14)) (m 34221813 v15)) z0
def NM:=L Vx Wj
def cb:=L v16 Wm
def fX:=L v3 (s v16 (m 2 v7))
def l7:=L (s VA W8) (m 2 v9)
def i2:=L (s VA (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def f4:=L (a v4 (m 2 v7)) (m 2 v16)
def l8:=L (s VA (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def f5:=L (s VA (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def IO:=L (s (a (s VW (m 40 v4)) (m 10 v16)) (k 2)) W7
def IP:=L v7 (n (k 16))
def yW:=L (a (n (k 16)) z1) v7
def NN:=L v16 (k 3)
def NO:=L (a (k 3) z1) v16
def NP:=L (a (n (k 16)) z1) v5
def i3:=L (s VA (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def IQ:=E Wj Vx
def Mn:=L VI Wj
def NQ:=L (a (a v4 v0) v1) z1
def NR:=L z0 (a (a v2 v5) v0)
def NS:=L Ws Wc
def NT:=L (s v3 v4) (m 2 (k 63))
def l9:=E Vu Wc
def iV:=L (m 2 (a (k 63) z1)) VR
def Mo:=L v4 (k 128)
def Mp:=L v16 (a z1 (s v16 v17))
def Mq:=L (s v16 v17) (m 2 z0)
def Mr:=L (a (k 128) z1) v4
def la:=L (a (s v16 (m 2 v7)) z1) v3
def Ms:=L (k 4) (s (m 2 v3) v7)
def gl:=E v6 z0
def Mt:=L v7 (n z1)
def Mu:=L v2 (a v3 v7)
def wv:=L Vu VT
def Mv:=L (a W1 (m 0 Vu)) v15
def bq:=T (a (a (a (a (a (a (a (a (a VK (m 2712898826 v6)) (m 24678674 v9)) (m 366179461 v10)) (m (-803652539) v11)) (m 3471623153 v12)) (m 47180442 v13)) (m 4876016 v14)) (m 9664837 v15)) (m 34221813 v16)) z0
def fY:=L (a (a VS v17) v6) v9
def bt:=L Wq v17
def IR:=L (a (s (m 5 VS) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def yZ:=L (a W1 (m 0 Vu)) v16
def ww:=L z0 Vu
def bi:=L W1 v16
def bU:=L z0 v17
def dJ:=L (a VV v17) (a v7 v4)
def NU:=L Vx v0
def NV:=E v0 (k 512)
def NW:=L VR (m 2 (k 281))
def Mw:=L (m 2 (a (k 281) z1)) VR
def NX:=L v3 (k 230)
def NY:=L (a (k 230) z1) v3
def wx:=L (k 3) v17
def NZ:=L Wj (k 512)
def eh:=L (m 4 (s (s (a v17 VV) v7) v4)) v18
def Mx:=L v18 (k 512)
def fZ:=L VT v16
def lb:=L (m 0 (k 512)) v16
def gm:=L VI v16
def lc:=L Wv v16
def dK:=L VU v17
def IS:=L (k 512) v0
def IT:=L (m 4 v0) v1
def U0:=L v1 (k 512)
def U1:=L v1 Vx
def U2:=L v1 VI
def gn:=L W6 v13
def My:=L v18 Vx
def z3:=L v18 VI
def oz:=L v18 Ww
def iW:=L v17 Ww
def Mz:=L v7 (k 170)
def f6:=L VU v18
def oA:=L (a (s (m 5 (a (a Vt v17) v6)) (m 18 v10)) Wx) v9
def U3:=L (a (k 170) z1) v7
def gI:=L (s v18 (k 512)) v13
def i4:=L (s v18 Vx) v14
def ld:=L (a W0 (m 2 v18)) v16
def z5:=L (a VQ (m 3 v19)) v15
def MA:=L (m 4 (s (s (a v17 VV) v7) v4)) v19
def wy:=L VU v19
def z6:=L (a W0 (m 2 v19)) v16
def gJ:=L (a VQ (m 3 v18)) v15
def MB:=L v19 Ww
def lf:=L (a W0 (m 2 v17)) v16
def iX:=L W6 v17
def cl:=E v7 (s (a VV v17) v4)
def U4:=E Wj Wk
def qW:=L (a v6 v1) (a (a VY v17) v0)
def de:=L (a (m 3 (s v17 v0)) v6) Wu
def iY:=L (s W3 (m 20 (s VB v17))) (m 2 v9)
def z7:=L z0 (s Wo v17)
def IV:=L v9 (k 1679)
def IW:=L (a (k 1679) z1) v9
def qX:=L (s W3 (m 20 VL)) (m 2 v9)
def lg:=L (s VB v17) z0
def lh:=L (s (s (a (m 5 (a (a Vt v17) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def qY:=L W0 v16
def cs:=T (a (a (a (a (a (a VF (m 25137912 v9)) (m 213482628 v10)) (m 10000 v11)) (m 51649531 v12)) (m 9651048 v13)) (m 40337128 v14)) z0
def IX:=L (a W1 (m 1 Vu)) v14
def bj:=T (a (a (a (a (a (a (a (a VF (m 272700282 v6)) (m 25137912 v9)) (m 213482628 v10)) (m (-535472328) v11)) (m 10000 v12)) (m 51649531 v13)) (m 9651048 v14)) (m 40337128 v15)) z0
def li:=L (a W1 (m 1 Vu)) v15
def iZ:=L (m 6 (k 512)) v15
def oC:=L v16 Ww
def oD:=L (a VT (m 2 v17)) v15
def oE:=L (a VQ (m 3 v18)) v14
def z8:=L (m 4 (s (s (a v16 VV) v7) v4)) v18
def wz:=L (a VT (m 2 v18)) v15
def hc:=L (a VQ (m 3 v17)) v14
def qZ:=L (a VT (m 2 v16)) v15
def wA:=L W6 v18
def U7:=L W6 v16
def ct:=L VT v15
def oF:=E v16 z1
def r0:=L VL (s VB v16)
def U8:=E v4 VI
def U9:=L W5 (m 2 (k 511))
def wB:=L (m 2 (a (k 511) z1)) VR
def MC:=L v16 z1
def Ua:=L v4 (k 1024)
def Ub:=L (a (k 1024) z1) v4
def Uc:=E v7 VI
def Ud:=E VX (m 16 (k 512))
def Ue:=L (m 2 (a (k 511) z1)) (s v4 v5)
def Uf:=L v8 z1
def Ug:=L (k 2) (s (a (m 3 v5) v2) (m 2 v0))
def Uh:=L v3 (k 1024)
def Ui:=L (a (k 1024) z1) v3
def ME:=L (a v0 v1) v3
def Uj:=L (s We v6) z0
def MG:=L (k 2) v16
def Uk:=E v5 VI
def Ul:=E v6 z1
def Um:=L W5 Vx
def Un:=L (m 2 (a (k 512) z1)) VR
def f7:=T (a (a (a (a (a VE (m 25027251 v9)) (m 168021180 v10)) (m 10000 v11)) (m 52610867 v12)) (m 25376411 v13)) z0
def MH:=L v9 (k 2459)
def Uo:=L v14 (k 3)
def Up:=L (a (k 3) z1) v14
def Uq:=E v14 z1
def Ur:=L (a (k 2459) z1) v9
def Us:=L (s v14 v15) (a (m 2 v4) (m 2 v0))
def Ut:=L v14 (a z1 (s v14 v15))
def bF:=T (a (a (a (a (a (a (a VE (m 1628822535 v6)) (m 25027251 v9)) (m 168021180 v10)) (m (-386212303) v11)) (m 10000 v12)) (m 52610867 v13)) (m 25376411 v14)) z0
def MI:=L Wb (m 4 (k 95))
def MJ:=L (m 4 (a (k 95) z1)) Wb
def Uu:=L v3 (k 554)
def MK:=E Vu (m 7 (k 512))
def ML:=L (a (k 554) z1) v3
def MM:=L Wd W5
def Uv:=L (k 3) v5
def Uw:=L v2 (k 342)
def IY:=L VR (m 2 (k 171))
def Ux:=L (a (k 342) z1) v4
def IZ:=L (m 2 (a (k 171) z1)) VR
def Uy:=L z0 (s (a Wr v4) v8)
def Uz:=L (s v3 v4) (m 2 (k 170))
def UA:=L v6 (k 4213)
def UB:=L (a (k 4213) z1) v9
def UC:=L W5 (m 2 (k 170))
def UD:=E v5 (k 512)
def UE:=L (s We v6) Wh
def bI:=T (a (a (a (a (a (a (a VJ (m 25106149 v9)) (m 224044042 v10)) (m 133721999 v11)) (m 51254573 v12)) (m 44549383 v13)) (m 6838068 v14)) (m 22285333 v15)) z0
def z9:=L Wt v16
def bf:=T (a (a (a (a (a (a (a (a (a VJ (m 256076803 v6)) (m 25106149 v9)) (m 224044042 v10)) (m (-734481054) v11)) (m 133721999 v12)) (m 51254573 v13)) (m 44549383 v14)) (m 6838068 v15)) (m 22285333 v16)) z0
def UF:=L v3 (k 256)
def UG:=L (a (k 256) z1) v3
def MP:=L (k 512) v3
def UH:=L (a (m 2 v3) v4) (a v2 v1)
def UI:=E v4 z1
def UJ:=L (k 4) (s (m 2 v0) v2)
def UK:=L v1 (k 513)
def UL:=L (a (k 513) z1) v0
def UM:=L VC (m 2 (k 256))
def UN:=L (m 2 (a (k 256) z1)) VR
def wC:=E v17 z1
def UO:=L (s v19 Vx) v14
def UP:=L W6 v19
def MR:=E Wa Vx
def UQ:=L v4 (k 511)
def UR:=L (a (k 511) z1) v4
def US:=L (k 3) v7
def zb:=L VL (s VB v17)
def UT:=L (a (k 341) z1) v0
def UU:=L VC (m 2 (k 170))
def bR:=T (a (a (a (a (a (a VG (m 26282194 v9)) (m 39313941 v10)) (m 100 v11)) (m 57411669 v12)) (m 28916263 v13)) (m 15297580 v14)) z0
def oG:=L v6 z0
def lj:=L v15 (m 2 v4)
def UV:=E VX Vx
def UW:=L VI VX
def bh:=T (a (a (a (a (a (a (a (a VG (m 2889252472 v6)) (m 26282194 v9)) (m 39313941 v10)) (m (-581672522) v11)) (m 100 v12)) (m 57411669 v13)) (m 28916263 v14)) (m 15297580 v15)) z0
def UX:=L VR (m 2 (k 511))
def UY:=E VX VI
def UZ:=L (m 2 (a (k 230) z1)) (s v4 v5)
def MS:=L (k 3) v8
def V0:=L v4 (k 462)
def MT:=L (a (k 462) z1) v4
def MU:=L Wy v6
def V1:=E v2 (s (a (m 2 v3) v4) v1)
def V2:=L (k 3) v4
def V3:=L (a (k 333) z1) v0
def V4:=L v1 (k 360)
def MV:=L (a (k 360) z1) v4
def V5:=L z0 v3
def V6:=E v5 (s (a (m 2 v8) v9) v2)
def V7:=E v8 (k 512)
def V8:=E (m 4 (a (s v1 v2) v5)) (m 6 (k 512))
def V9:=L (s (a (a (s (m 5 (a (a (s (m 8 v1) (m 4 v5)) v9) v4)) (m 4 v7)) (m 10 v3)) (m 48 v0)) (k 28)) v6
def Va:=L Wd (s v2 v4)
def Vb:=L (s v7 (m 2 v3)) (m 4 (k 170))
def Vc:=L v6 (k 658)
def Vd:=L v9 z1
def Ve:=L v0 (a z1 VC)
def Vf:=L (a z1 z1) v0
def Vg:=L (a v0 v1) v5
def Vh:=L (a (m 3 (s v10 v0)) v5) (m 2 (s (m 3 v3) (m 2 v9)))
def Vi:=E v9 (k 512)
def Vj:=E (m 4 (a W5 v6)) (m 6 (k 512))
def Vk:=L (s (a (a (s Wp (m 4 v8)) (m 10 v4)) (m 48 v0)) (k 28)) v7
def Vl:=L (s v8 (m 2 v4)) (m 4 (k 170))
def Vm:=L v7 (k 658)
def Vn:=L v2 (k 426)
def r1:=L Wb (m 4 (k 170))
def MW:=L v9 (k 658)
def lk:=L (a (k 426) z1) v3
def zc:=L v3 (k 426)
def MX:=L Wb (m 4 (k 171))
def Vo:=L v1 (k 686)
def Vp:=L (m 4 (a (k 171) z1)) (s v1 (m 2 v0))
def Vq:=L (a (k 686) z1) v1
def Vr:=L (s v1 (m 2 v0)) (m 4 (k 171))
def MY:=L (m 4 (a (k 171) z1)) Wb
def bS:=T (a (a (a (a (a (a VH (m 26200882 v9)) (m 39192327 v10)) (m 100 v11)) (m 57701251 v12)) (m 8571999 v13)) (m 44074183 v14)) z0
def Vs:=L z0 (a Vv (m 20 (s (a (a v15 (m 3 W4)) v6) (m 4 v7))))
def bk:=T (a (a (a (a (a (a (a (a VH (m 2880308165 v6)) (m 26200882 v9)) (m 39192327 v10)) (m (-572392089) v11)) (m 100 v12)) (m 57701251 v13)) (m 8571999 v14)) (m 44074183 v15)) z0
def bC:Int:=1200
def bO:Int:=400
def bZ:Int:=122595464
def ca:Int:=40000
def cc:Int:=150642104
def cf:Int:=115665052
def cg:Int:=161348512
def ch:Int:=229646676
def ci:Int:=61190320
def cn:Int:=206598124
def co:Int:=38604192
def cp:Int:=428642568
def cz:Int:=183570960
def cA:Int:=48957820
def cC:Int:=346995156
def cD:Int:=600
def cE:Int:=688940028
def cF:Int:=68443626
def cG:Int:=792680326
def cH:Int:=943111152
def cJ:Int:=178197532
def cK:Int:=19329674
def cL:Int:=205018292
def cM:Int:=27352272
def cN:Int:=534887996
def cO:Int:=6943246306
def cP:Int:=89141332
def cQ:Int:=94360884
def cR:Int:=9752032
def cT:Int:=484045536
def cW:Int:=115812576
def cX:Int:=120000
def cY:Int:=13066480
def cZ:Int:=267423996
def d4:Int:=100
def d5:Int:=1604663988
def d6:Int:=451926312
def d7:Int:=534592596
def d8:Int:=615054876
def d9:Int:=619794372
def da:Int:=82056816
def dc:Int:=234979416
def dh:Int:=13100441
def dk:Int:=100424596
def dl:Int:=50275824
def dm:Int:=2829333456
def dn:Int:=301654944
def dp:Int:=33699160
def dq:Int:=44074183
def dr:Int:=49357348
def ds:Int:=525643880
def dt:Int:=57701251
def du:Int:=84191051
def dv:Int:=8571999
def dC:Int:=1285927704
def dD:Int:=52564388
def dE:Int:=2561791536
def dF:Int:=264445098
def dG:Int:=896176168
def dL:Int:=10000
def dM:Int:=20000
def dN:Int:=24678674
def dO:Int:=2959132624
def dP:Int:=30000000040
def dS:Int:=105072238
def dT:Int:=1728356728
def dU:Int:=2341066
def dV:Int:=2922159728
def dW:Int:=30000
def dX:Int:=30000000000
def dY:Int:=346207506
def dZ:Int:=50266984
def e0:Int:=51431994
def e4:Int:=1010292612
def e5:Int:=102863988
def e6:Int:=1054766
def e7:Int:=13308086748
def e8:Int:=235265
def e9:Int:=300
def ea:Int:=355293
def eb:Int:=470110
def ec:Int:=528890196
def ed:Int:=538224
def ee:Int:=692415012
def ef:Int:=723424
def eg:Int:=732358922
def ej:Int:=105128776
def ek:Int:=205330878
def el:Int:=20829738918
def em:Int:=283082652
def en:Int:=29256096
def eo:Int:=404389920
def ep:Int:=50212298
def er:Int:=57989022
def ey:=-884724849
def ez:Int:=202194960
def eA:Int:=25027251
def eB:Int:=33987642
def eC:Int:=448575
def eD:Int:=753828
def eF:Int:=100551648
def eG:Int:=157255764
def eH:Int:=1836973
def eI:Int:=252280
def eJ:Int:=252285
def eK:Int:=2560737496
def eL:Int:=367786392
def eM:Int:=39199440
def eN:Int:=863852
def eT:=-394013917
def eU:Int:=11438135368
def eV:Int:=1461079864
def eW:Int:=235153962
def eX:Int:=471767292
def eY:Int:=756771
def fa:Int:=1098538383
def fb:Int:=117576981
def fc:Int:=13707688248
def fd:Int:=1405854
def fe:Int:=1429766921
def ff:Int:=157205292
def fg:Int:=157693164
def fh:Int:=2177946
def fi:Int:=2214588
def fj:Int:=2307865678
def fk:Int:=2378040978
def fl:Int:=301273788
def fm:Int:=315386328
def fo:Int:=3163626
def fp:Int:=4205837940
def fq:Int:=4388301792
def fr:Int:=607149352
def fs:Int:=75081753
def ft:Int:=75318447
def fu:Int:=984556088
def fC:Int:=131029922
def fD:Int:=133648149
def fE:Int:=153763719
def fF:Int:=157832601
def fG:Int:=180308677
def fH:Int:=192013537
def fI:Int:=20514204
def fJ:Int:=28994511
def fK:Int:=401165997
def fL:Int:=5173685882
def fM:Int:=66855999
def fN:Int:=672132126
def fO:Int:=74036022
def fP:Int:=76129233
def fQ:Int:=853930512
def fR:Int:=8996648613
def g0:=-226416716
def g1:=-876771747
def g2:Int:=102665439
def g3:Int:=10414869459
def g4:Int:=141541326
def g5:Int:=14628048
def g6:Int:=2000
def g7:Int:=21154467
def g8:Int:=25376411
def g9:Int:=52610867
def ga:Int:=640184374
def gb:Int:=740360220
def gq:Int:=1189020489
def gr:Int:=12258651056
def gs:Int:=148072044
def gu:Int:=1910941881
def gv:Int:=2197076766
def gw:Int:=26200882
def gx:Int:=3240046056
def gy:Int:=393013230
def gz:Int:=60000
def gA:Int:=6581022372
def gB:Int:=7043437
def gL:=-1060250535
def gM:Int:=103299062
def gN:Int:=105221734
def gO:Int:=126882055
def gP:Int:=2363131071
def gQ:Int:=2449862135
def gR:Int:=25034378
def gS:Int:=262059844
def gT:Int:=2842794395
def gU:Int:=2998882871
def gV:Int:=344470014
def gW:Int:=3467253610
def gX:Int:=366179461
def gY:Int:=375431
def gZ:Int:=3900546820
def h0:Int:=393089766
def h1:Int:=50000
def h2:Int:=502122980
def h3:Int:=50752822
def h4:Int:=649984234
def h5:Int:=707333364
def h6:Int:=779357644
def h7:Int:=840105900
def hf:Int:=1026654390
def hg:Int:=104148694590
def hh:Int:=1137470536
def hi:Int:=1148233380
def hj:Int:=125136255
def hk:Int:=1321619878
def hl:Int:=1410330
def hm:Int:=1415413260
def hn:Int:=1462767264
def ho:Int:=146280480
def hp:Int:=1506368940
def hq:Int:=150800952
def hr:Int:=150827472
def hs:Int:=1542406568
def ht:Int:=173497578
def hu:Int:=1750170432
def hv:Int:=19020833
def hw:Int:=19302096
def hx:Int:=2170272
def hy:Int:=225963156
def hz:Int:=2370020816
def hA:Int:=2599936936
def hB:Int:=263054335
def hC:Int:=2688528504
def hD:Int:=289945110
def hE:Int:=305951600
def hF:Int:=315216714
def hG:Int:=3164298
def hH:Int:=3371651121
def hI:Int:=3372981
def hJ:Int:=39192327
def hK:Int:=57062499
def hL:Int:=578325260
def hM:Int:=5838503056
def hN:Int:=61297732
def hO:Int:=655149610
def hP:Int:=6566274888
def hQ:Int:=7023198
def hR:Int:=80674256
def hS:Int:=90000000000
def hT:Int:=91785480
def i8:Int:=10087899
def i9:Int:=104803528
def ia:Int:=1077242907
def ib:Int:=10985383830
def ic:Int:=11092406712
def ie:Int:=1532331382
def ig:Int:=1620023028
def ih:Int:=1705676637
def ii:Int:=1720206759
def ij:Int:=183893196
def ik:Int:=2153026472
def il:Int:=22685858814
def im:Int:=2313609852
def io:Int:=235883646
def ip:Int:=242022768
def iq:Int:=252257
def ir:Int:=2538512888
def it:Int:=3064662764
def iu:Int:=30648866
def iv:Int:=309897186
def iw:Int:=3762554888
def ix:Int:=3896788220
def iy:Int:=40693483140
def iz:Int:=4289300763
def iA:Int:=4438698936
def iB:Int:=4860069084
def iC:Int:=492278044
def iD:Int:=50068756
def iE:Int:=504063540
def iF:Int:=5099860393
def iG:Int:=544555262
def iH:Int:=5533284
def iI:Int:=57906288
def iJ:Int:=65814835
def iK:Int:=753210520
def iL:Int:=7567715472
def iM:Int:=8080607616
def iN:Int:=8641783640
def iO:Int:=8766479184
def iP:Int:=876771747
def iQ:Int:=9867095176
def j0:=-4524398
def j1:=-489137505
def j2:Int:=1025091460
def j3:Int:=1054542
def j4:Int:=10831495432
def j5:Int:=1088973
def j6:Int:=1122040521
def j7:Int:=1195477251
def j8:Int:=126140
def j9:Int:=1266006835
def ja:Int:=1274538
def jb:Int:=1280895768
def jc:Int:=128579985
def jd:Int:=136761360
def je:Int:=146873460
def jf:Int:=150206268
def jg:Int:=150636894
def jh:Int:=1572052920
def ji:Int:=1581813
def jj:Int:=168021180
def jk:Int:=173103753
def jl:Int:=1826766184
def jm:Int:=213482628
def jn:Int:=2549076
def jo:Int:=2604698396
def jp:Int:=26282194
def jq:Int:=2674439980
def jr:Int:=27954073
def js:Int:=2958104999
def jt:Int:=334443672
def ju:Int:=34221813
def jv:Int:=3471623153
def jw:Int:=38041666
def jx:Int:=3824440592
def jy:Int:=40337128
def jz:Int:=445706660
def jA:Int:=448088084
def jB:Int:=468618
def jC:Int:=4715555760
def jD:Int:=47180442
def jE:Int:=4876016
def jF:Int:=51649531
def jG:Int:=587884905
def jH:Int:=5997765742
def jI:Int:=6169626272
def jJ:Int:=661112745
def jK:Int:=67398320
def jL:Int:=702927
def jM:Int:=725982
def jN:Int:=756855
def jO:Int:=786278820
def jP:Int:=848050312
def jQ:Int:=849692
def jR:Int:=865518765
def jS:Int:=88336103
def jT:Int:=890987660
def jU:Int:=950640704
def jV:Int:=9651048
def jW:Int:=9664837
def ll:=-2572087996
def lm:Int:=1065879
def ln:Int:=115402502
def lo:Int:=131004410
def lp:Int:=132222549
def lq:Int:=1337119980
def lr:Int:=13486604484
def ls:Int:=139808920
def lu:Int:=14795663120
def lv:Int:=1576931640
def lw:Int:=1614672
def lx:Int:=16758608
def ly:Int:=17143998
def lz:Int:=1720281693
def lA:Int:=18508878816
def lB:Int:=1916643248
def lC:Int:=2188758296
def lD:Int:=2261484
def lE:Int:=24478910
def lF:Int:=246170448
def lG:Int:=25137912
def lH:Int:=2522850
def lI:Int:=255340004
def lJ:Int:=25715997
def lK:Int:=264869295
def lL:Int:=2672962980
def lM:Int:=2751571856
def lN:Int:=3075274380
def lO:Int:=3514635
def lP:Int:=3522482
def lQ:Int:=3692452448
def lR:Int:=370166070
def lS:Int:=3783855
def lT:Int:=39313941
def lU:Int:=395458326
def lV:Int:=396340163
def lW:Int:=410284080
def lX:Int:=4824540488
def lY:Int:=4878933912
def lZ:Int:=504514
def o0:Int:=517348824
def o1:Int:=524017640
def o2:Int:=5400076760
def o3:Int:=5415747716
def o4:Int:=5915109144
def o5:Int:=599312967
def o6:Int:=6858574296
def o7:Int:=692913252
def o8:Int:=705795
def o9:Int:=738196
def oa:Int:=753156390
def ob:Int:=78602646
def oc:Int:=7909065
def od:Int:=790916652
def oe:Int:=794607885
def og:Int:=8023319940
def oh:Int:=88148366
def oi:Int:=90000000120
def oj:Int:=911126768
def oI:=-2654174547
def oJ:Int:=10129094884
def oK:Int:=1016275670
def oL:Int:=11371177580
def oM:Int:=11890204890
def oN:Int:=125171890
def oO:Int:=125667460
def oP:Int:=1317426435
def oQ:Int:=13442642520
def oR:Int:=1345725
def oS:Int:=13984328
def oT:Int:=1479566312
def oU:Int:=1513542
def oV:Int:=167198734
def oW:Int:=168382102
def oX:Int:=173967066
def oY:Int:=196833603
def oZ:Int:=20976492
def q0:Int:=21130311
def q1:Int:=2114814744
def q2:Int:=23088713
def q3:Int:=24241822848
def q4:Int:=24437820048
def q5:Int:=246786740
def q6:Int:=2591556
def q7:Int:=2592535092
def q8:Int:=262187544
def q9:Int:=262680595
def qa:Int:=27666420
def qb:Int:=279617840
def qc:Int:=3213114477
def qd:Int:=3252024700
def qe:Int:=3283257040
def qf:Int:=33767375976
def qg:Int:=34314406104
def qh:Int:=350486495
def qi:Int:=3784200
def qj:Int:=389678822
def qk:Int:=41935257
def ql:Int:=470307924
def qm:Int:=5025807372
def qn:Int:=504570
def qo:Int:=5444865
def qp:Int:=6002745970
def qq:Int:=615992634
def qr:Int:=6208185888
def qs:Int:=62489216754
def qt:Int:=643021999
def qu:Int:=643660468
def qv:Int:=6654043374
def qw:Int:=67433022420
def qx:Int:=6822706548
def qy:Int:=6880079415
def qz:Int:=7044964
def qA:Int:=704938248
def qB:Int:=7134122934
def qC:Int:=75000000000
def qD:Int:=75000000100
def qE:Int:=753184470
def qF:Int:=754109280
def qG:Int:=776702971
def qH:Int:=777398284
def qI:Int:=836109180
def qJ:Int:=83862219
def qK:Int:=849247956
def qL:Int:=87768288
def qM:Int:=884724849
def qN:Int:=9799448540
def r2:=-11438135368
def r3:=-2549076
def r4:=-423234006
def r5:=-423332563
def r6:=-469548502
def r7:=-6105550687
def r8:=-931559253
def r9:Int:=101097480
def ra:Int:=10460284672
def rb:Int:=10567446
def rc:Int:=1076448
def rd:Int:=1085136
def re:Int:=11255791992
def rf:Int:=1126293
def rg:Int:=1144947672
def rh:Int:=11449476720
def ri:Int:=117489708
def rj:Int:=117598320
def rk:Int:=11832419996
def rl:Int:=1198625934
def rm:Int:=12239455
def rn:Int:=1286043998
def ro:Int:=1287320936
def rp:Int:=1295778
def rq:Int:=131819442
def rr:Int:=134796640
def rs:Int:=13762253544
def rt:Int:=14446287360
def ru:Int:=1513710
def rv:Int:=152975800
def rw:Int:=1537637190
def rx:Int:=15587152880
def ry:Int:=1574776919
def rz:Int:=1582149
def rA:Int:=1603777788
def rB:Int:=1626311304
def rC:Int:=1650093978
def rD:Int:=16500939780
def rE:Int:=1685509
def rF:Int:=16883687988
def rG:Int:=176296732
def rH:Int:=176672206
def rI:Int:=1795404845
def rJ:Int:=1845164628
def rK:Int:=1846226224
def rL:Int:=196490615
def rM:Int:=2021949600
def rN:Int:=20399441572
def rO:Int:=205142040
def rP:Int:=207975420
def rQ:Int:=2152718909
def rR:Int:=21602348730
def rS:Int:=2244081042
def rT:Int:=22477674140
def rU:Int:=230805004
def rV:Int:=2351539620
def rW:Int:=235777788
def rX:Int:=2390954502
def rY:Int:=262821940
def rZ:Int:=2634852870
def t0:Int:=2644450980
def t1:Int:=2700038380
def t2:Int:=27554595
def t3:Int:=2867011265
def t4:Int:=28892574720
def t5:Int:=289162630
def t6:Int:=2916950720
def t7:Int:=3003092432
def t8:Int:=30639234708
def t9:Int:=31688504
def ta:Int:=31741262
def tb:Int:=336042360
def tc:Int:=3371018
def td:Int:=33716511210
def te:Int:=34287996
def tf:Int:=3429287148
def tg:Int:=35224820
def th:Int:=35257445
def ti:Int:=3528975
def tj:Int:=3670456
def tk:Int:=3688856
def tl:Int:=370180110
def tm:Int:=376605260
def tn:Int:=393139410
def tp:Int:=4011659970
def tq:Int:=4320891820
def tr:Int:=4480880840
def ts:Int:=455563384
def tt:Int:=4611625704
def tu:Int:=4659473
def tv:Int:=470530
def tw:Int:=4813991964
def tx:Int:=48645694
def ty:Int:=48648523
def tz:Int:=505146306
def tA:Int:=5056527
def tB:Int:=5064547442
def tC:Int:=514319940
def tD:Int:=5329395
def tE:Int:=5505684
def tF:Int:=5621247836
def tG:Int:=5852665
def tH:Int:=598229904
def tI:Int:=6003729
def tJ:Int:=6302932566
def tK:Int:=6372690
def tL:Int:=644109496
def tM:Int:=6504049400
def tN:Int:=668559990
def tO:Int:=6721321260
def tP:Int:=705165
def tQ:Int:=7073333640
def tR:Int:=710586
def tS:Int:=7111023
def tT:Int:=739783159
def tU:Int:=75103134
def tV:Int:=7565798331
def tW:Int:=76330077
def tX:Int:=7659808677
def tY:Int:=78036671
def tZ:Int:=788401820
def w0:Int:=802271988
def w1:Int:=8073360
def w2:Int:=810460
def w3:Int:=8145940016
def w4:Int:=8256095298
def w5:Int:=8317071832
def w6:Int:=8488000368
def w7:Int:=86409394920
def w8:Int:=864178364
def w9:Int:=8776603584
def wa:Int:=882601792
def wb:Int:=9041174
def wE:=-122595464
def wF:=-2261090
def wG:=-2274235516
def wH:=-27968656
def wI:=-55908146
def wJ:Int:=10118943
def wK:Int:=101962926
def wL:Int:=10683221
def wM:Int:=10851360
def wN:Int:=11342929407
def wO:Int:=1171545
def wP:Int:=117941823
def wQ:Int:=11993863604
def wR:Int:=12005491940
def wS:Int:=12120911424
def wT:Int:=12218910024
def wU:Int:=1261285
def wV:Int:=1261400
def wW:Int:=1282549996
def wX:Int:=1284522778
def wY:Int:=1294600106
def wZ:Int:=1336481490
def x0:Int:=133711998
def x1:Int:=1398983087
def x2:Int:=14086874
def x3:Int:=14240252332
def x4:Int:=1446836399
def x5:Int:=144972555
def x6:Int:=1451964
def x7:Int:=1508274720
def x8:Int:=1575038156
def x9:Int:=1575786927
def xa:Int:=157608357
def xb:Int:=15821490
def xc:Int:=16037934
def xd:Int:=16050950072
def xe:Int:=16783322
def xf:Int:=1814955
def xg:Int:=1844428
def xh:Int:=1872915855
def xi:Int:=1881277444
def xj:Int:=190219410
def xk:Int:=1934246
def xl:Int:=19518742984
def xm:Int:=1954886664
def xn:Int:=1999380
def xo:Int:=20346741570
def xp:Int:=2057922307
def xq:Int:=20679867
def xr:Int:=2109084
def xs:Int:=2124230
def xt:Int:=2350550
def xu:Int:=2374811
def xv:Int:=24084917752
def xw:Int:=25106149
def xx:Int:=2574641872
def xy:Int:=262008820
def xz:Int:=2636355
def xA:Int:=2712898776
def xB:Int:=27968656
def xC:Int:=31623299760
def xD:Int:=3206824184
def xE:Int:=325296728
def xF:Int:=336764204
def xG:Int:=3412411608
def xH:Int:=3462075060
def xI:Int:=3511599
def xJ:Int:=3589800648
def xK:Int:=3617120
def xL:Int:=3635261475
def xM:Int:=3748998099
def xN:Int:=3758668655
def xO:Int:=39301323
def xP:Int:=41381922
def xQ:Int:=41595084
def xR:Int:=4319260
def xS:Int:=439142145
def xT:Int:=44570666
def xU:Int:=45000000000
def xV:Int:=45000000060
def xW:Int:=455733280
def xX:Int:=4586900824
def xY:Int:=4676145864
def xZ:Int:=471555576
def y0:Int:=482552492
def y1:Int:=4933547588
def y2:Int:=501665508
def y3:Int:=513327195
def y4:Int:=52074347295
def y5:Int:=52401764
def y6:Int:=5273830
def y7:Int:=5336826
def y8:Int:=5492691915
def y9:Int:=5510919
def ya:Int:=5519842040
def yb:Int:=5613223320
def yc:Int:=5692376168
def yd:Int:=574116690
def ye:Int:=583390144
def yf:Int:=5864659992
def yg:Int:=5945102445
def yh:Int:=6680799508
def yi:Int:=6995182328
def yj:Int:=7051489
def yk:Int:=7051650
def yl:Int:=707706630
def ym:Int:=7219745160
def yn:Int:=73140240
def yo:Int:=741209768
def yp:Int:=7497996198
def yq:Int:=75400476
def yr:Int:=7568550
def ys:Int:=7687394
def yt:Int:=786562632
def yu:Int:=839381953
def yv:Int:=8561178950
def yw:Int:=8877397872
def yx:Int:=9379622
def yy:Int:=95104165
def yz:Int:=9649080976
def yA:Int:=967372932
def yB:Int:=997049840
def yC:Int:=998854945
def ze:=-1729614960
def zf:=-234774251
def zg:=-4523813
def zh:=-452833432
def zi:=-7464936088
def zj:=-83870514
def zk:=-863852
def zl:=-8996648613
def zm:Int:=100109004
def zn:Int:=1003331016
def zo:Int:=10082493024
def zp:Int:=101505644
def zq:Int:=10164189828
def zr:Int:=1017844384
def zs:Int:=102509146
def zt:Int:=1037932698
def zu:Int:=1045518699
def zv:Int:=1051287760
def zw:Int:=10554440524
def zx:Int:=1060250535
def zy:Int:=1081567076
def zz:Int:=10826853836
def zA:Int:=1094888582
def zB:Int:=1095113282
def zC:Int:=1096468088
def zD:Int:=110113680
def zE:Int:=11075656388
def zF:Int:=11550961892
def zG:Int:=1155421632
def zH:Int:=1169036466
def zI:Int:=120092880
def zJ:Int:=121668216
def zK:Int:=1218557132
def zL:Int:=12279974484
def zM:Int:=1228045378
def zN:Int:=122968596
def zO:Int:=12341355300
def zP:Int:=12344364503
def zQ:Int:=12346333584
def zR:Int:=1234783248
def zS:Int:=1234868196
def zT:Int:=124145766
def zU:Int:=12645878028
def zV:Int:=12698112160
def zW:Int:=127014488
def zX:Int:=128198652
def zY:Int:=12908181462
def zZ:Int:=130117200
def A0:Int:=1314173700
def A1:Int:=133721999
def A2:Int:=13403728920
def A3:Int:=134338818
def A4:Int:=13637062192
def A5:Int:=13923265224
def A6:Int:=140868740
def A7:Int:=14146667280
def A8:Int:=14217930948
def A9:Int:=142321752
def Aa:Int:=142707720
def Ab:Int:=1449725550
def Ac:Int:=1453525684
def Ad:Int:=1478777286
def Ae:Int:=14905187716
def Af:Int:=1509033256
def Ag:Int:=1515180008
def Ah:Int:=1519936476
def Ai:Int:=152355882
def Aj:Int:=15471476838
def Ak:Int:=1553405942
def Al:Int:=1556491536
def Am:Int:=156769308
def An:Int:=1580160268
def Ao:Int:=159333192
def Ap:Int:=1599181916
def Aq:Int:=16559526120
def Ar:Int:=1662183160
def As:Int:=166631736
def At:Int:=1666535028
def Au:Int:=1668674152
def Av:Int:=16891831544
def Aw:Int:=172173295
def Ax:Int:=1724944388
def Ay:Int:=17252401670
def Az:Int:=17623456200
def AA:Int:=1797938901
def AB:Int:=1824709284
def AC:Int:=1832192192
def AD:Int:=1846685088
def AE:Int:=1853566792
def AF:Int:=1875728307
def AG:Int:=1908933976
def AH:Int:=1915534194
def AI:Int:=1927745976
def AJ:Int:=193296740
def AK:Int:=194580136
def AL:Int:=1947675933
def AM:Int:=197250814
def AN:Int:=19734373024
def AO:Int:=200275024
def AP:Int:=20042398524
def AQ:Int:=2045656456
def AR:Int:=207996900
def AS:Int:=2102918970
def AT:Int:=210443468
def AU:Int:=2135525191
def AV:Int:=2178221048
def AW:Int:=2203443162
def AX:Int:=2219349468
def AY:Int:=2223629304
def AZ:Int:=224044042
def B0:Int:=226416716
def B1:Int:=2324691970
def B2:Int:=2338072932
def B3:Int:=2349794160
def B4:Int:=2350448812
def B5:Int:=2353391768
def B6:Int:=235402467
def B7:Int:=23669263140
def B8:Int:=2390568856
def B9:Int:=2403786979
def Ba:Int:=246462881
def Bb:Int:=2465276528
def Bc:Int:=248082176
def Bd:Int:=2492063798
def Be:Int:=2516724464
def Bf:Int:=252573153
def Bg:Int:=25546121860
def Bh:Int:=2560315058
def Bi:Int:=2572087996
def Bj:Int:=2590035044
def Bk:Int:=2636142072
def Bl:Int:=267443998
def Bm:Int:=2683716156
def Bn:Int:=2696173700
def Bo:Int:=2714384688
def Bp:Int:=2724316679
def Bq:Int:=2750211683
def Br:Int:=2763415022
def Bs:Int:=278174098
def Bt:Int:=278338200
def Bu:Int:=2809717612
def Bv:Int:=28204866916
def Bw:Int:=28480504664
def Bx:Int:=2851922112
def By:Int:=2880750172
def Bz:Int:=290313984
def BA:Int:=2948153696
def BB:Int:=2991149520
def BC:Int:=3018066512
def BD:Int:=30267298608
def BE:Int:=30274001440
def BF:Int:=3033159067
def BG:Int:=303574676
def BH:Int:=304569264
def BI:Int:=304694826
def BJ:Int:=3064080048
def BK:Int:=3083307007
def BL:Int:=31768212504
def BM:Int:=318010584
def BN:Int:=3180751605
def BO:Int:=3212833968
def BP:Int:=327527025
def BQ:Int:=328536216
def BR:Int:=3301580428
def BS:Int:=33104993232
def BT:Int:=3336947256
def BU:Int:=3344645760
def BV:Int:=3360210896
def BW:Int:=339019901
def BX:Int:=3434352534
def BY:Int:=345796912
def BZ:Int:=3461905284
def D0:Int:=347450538
def D1:Int:=3514860860
def D2:Int:=3515624522
def D3:Int:=3519307680
def D4:Int:=3547687672
def D5:Int:=3594975685
def D6:Int:=3615285456
def D7:Int:=364736966
def D8:Int:=37629663564
def D9:Int:=3765832648
def Da:Int:=3811318172
def Db:Int:=388699142
def Dc:Int:=389831129
def Dd:Int:=3963401630
def De:Int:=3989441844
def Df:Int:=399757140
def Dg:Int:=4067162596
def Dh:Int:=415993800
def Di:Int:=423332563
def Dj:Int:=44786976317
def Dk:Int:=463877908
def Dl:Int:=483142354
def Dm:Int:=4836167641
def Dn:Int:=489193546
def Do:Int:=490982608
def Dp:Int:=496956455
def Dq:Int:=502758240
def Dr:Int:=505487400
def Ds:Int:=5071294740
def Dt:Int:=5120630116
def Du:Int:=512554512
def Dv:Int:=5133271950
def Dw:Int:=520743472950
def Dx:Int:=524119688
def Dy:Int:=526518680
def Dz:Int:=5288812652
def DA:Int:=5402512512
def DB:Int:=5405458255
def DC:Int:=552245576
def DD:Int:=5573475376
def DE:Int:=5632746832
def DF:Int:=567362820
def DG:Int:=572473836
def DH:Int:=5732756524
def DI:Int:=578551224
def DJ:Int:=593665436
def DK:Int:=59451024450
def DL:Int:=603309888
def DM:Int:=609390326
def DN:Int:=616980890
def DO:Int:=636980627
def DP:Int:=640184365
def DQ:Int:=6441925836
def DR:Int:=6454090731
def DS:Int:=647924212
def DT:Int:=651174599
def DU:Int:=662301152
def DV:Int:=665049876
def DW:Int:=6777873684
def DX:Int:=684436260
def DY:Int:=69432463060
def DZ:Int:=7007302104
def I0:Int:=700972990
def I1:Int:=7077066300
def I2:Int:=7148332144
def I3:Int:=731402400
def I4:Int:=7318407476
def I5:Int:=734443818
def I6:Int:=734471898
def I7:Int:=7366237980
def I8:Int:=7396552448
def I9:Int:=749166342
def Ia:Int:=7587531552
def Ib:Int:=7852997208
def Ic:Int:=788405968
def Id:Int:=7926803260
def Ie:Int:=8149859800
def If:Int:=8158343612
def Ig:Int:=8186649656
def Ih:Int:=825046989
def Ii:Int:=8503959012
def Ij:Int:=8768615924
def Ik:Int:=9215544688
def Il:Int:=922050668
def Im:Int:=923443856
def In:Int:=923500016
def Io:Int:=935969772
def Ip:Int:=938719778
def Iq:Int:=943608840
def Ir:Int:=972497824
def J0:=-1029130256
def J1:=-1037768976
def J2:=-1037932698
def J3:=-10415495395
def J4:=-12157313190
def J5:=-12258651056
def J6:=-1358500296
def J7:=-1408645506
def J8:=-1729887830
def J9:=-198778326
def Ja:=-2699403061
def Jb:=-2714384688
def Jc:=-2717000592
def Jd:=-2914809487
def Je:=-2976829492
def Jf:=-35444901995
def Jg:=-367786392
def Jh:=-451926312
def Ji:=-4890295520
def Jj:=-505487400
def Jk:=-558127555
def Jl:=-5609346973
def Jm:=-5747465689
def Jn:=-5999024837
def Jo:=-6822706548
def Jp:=-753210520
def Jq:=-883850049
def Jr:=-954641475
def Js:Int:=118302182880
def Jt:Int:=119240093738
def Ju:Int:=120000000000
def Jv:Int:=120000000160
def Jw:Int:=137570477940
def Jx:Int:=139836494040
def Jy:Int:=144314181044
def Jz:Int:=155204647200
def JA:Int:=164156872200
def JB:Int:=180000000000
def JC:Int:=180000000240
def JD:Int:=187467650262
def JE:Int:=196324930200
def JF:Int:=212598975300
def JG:Int:=221386975020
def JH:Int:=226555908120
def JI:Int:=273850176540
def JJ:Int:=273871331280
def JK:Int:=274153764960
def JL:Int:=276943881360
def JM:Int:=280602123330
def JN:Int:=290790431610
def JO:Int:=300736676296
def JP:Int:=302743635836
def JQ:Int:=407288031232
def JR:Int:=475291199784
@[reducible] def c0:List FQ.C:=[p [oB,IU] [1,1],p [IU,oB] [1,1],p [NU,NV] [1,1]]
@[reducible] def c1:List FQ.C:=[p [IM,IU,Ma] [1,1,1],p [IS,IT,U0] [4,1,1],p [IS,IT,U1] [4,1,1],p [IS,IT,U2] [4,1,1],p [IM,UL,UM] [1,1,1],p [IM,UT,UU] [1,1,1],p [Ve,Vf,Ma] [1,1,1],p [c,Vo,Vp] [2,1,1],p [oB,Vq,Vr] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [U5,U6] [1,1],p [NM,NZ] [1,1],p [IQ,Mn] [1,1],p [Mn,IQ] [1,1]]
@[reducible] def c3:List FQ.C:=[p [bc,Nj,Nk,Nl,Nm,Nn] [2,-1,-2,1,1,4],p [MP,IQ,UH,UI,UJ,UK] [12,1,6,-6,2,10],p [MP,V1,U4,V2,V3,V4] [8,-4,1,4,4,8]]
@[reducible] def c4:List FQ.C:=[p [JS,wl,JT,JU,JV,Ix,JW] [10,12,-6,1,10,-6,2],p [l0,c,Iy,N6,wo,Ix] [2,1,1,1,-3,1],p [JS,wl,JT,JU,Ix,JW,JV] [10,12,-6,1,-6,2,10],p [l0,I,wl,wq,wr,qR,Ng] [7,6,8,2,3,3,12],p [l0,b,iS,I,wq,Nh,Ni] [5,3,3,3,1,-4,6],p [b,NQ,NR,NS,NT] [4,4,4,1,4],p [l0,b,iS,I,wq,U8,U9] [5,3,3,3,1,-4,6],p [b,wl,ME,wq,MM,Uv,Uw] [3,4,3,1,2,3,8],p [l0,I,wl,wq,wr,qR,UC] [19,6,8,2,3,3,12]]
@[reducible] def c5:List FQ.C:=[p [b,iS,q,yK,qQ,IB,N7,JX] [3,3,5,1,-1,-6,1,9],p [l0,yK,qQ,IB,wr,qR,Nz,j] [7,2,12,16,3,3,12,6],p [l0,q,yK,qQ,Iy,IB,wr,JX] [29,24,7,-3,3,-34,12,51],p [b,ME,yK,qQ,j,Uj] [3,3,1,2,1,2],p [l0,iS,qQ,Iy,Uk,wo,Ul,Um] [3,1,-1,1,-2,-5,-1,3],p [c,qQ,UD,wr,UE,qR,MM,j] [8,3,6,1,3,4,9,6]]
@[reducible] def c6:List FQ.C:=[p [I,h,br,b,jZ,Iz,IA,N9,IE] [1,51,43,2,2,1,4,-1,1],p [h,br,ol,b,wd,wf,Iu,wg,MZ] [14,6,1,2,2,2,5,-1,1],p [h,br,ol,b,wd,wf,Iu,wg,N0] [14,6,1,2,2,2,5,-1,1],p [h,br,ol,b,wd,wf,wg,N1,N2] [14,6,6,2,2,12,-6,1,10],p [ID,Nb,Nc,Nd,JY,Ne,qR,Nf] [14,4,12,8,3,6,6,12],p [bc,iS,M5,M6,NA,M7,wo,M8,M9] [5,42,-25,1,60,2,-42,80,140],p [bc,iS,M5,M6,NP,M7,wo,M8,M9] [5,42,-10,1,60,2,-42,80,80],p [h,br,ol,b,wd,wf,wg,MR,UQ] [14,6,6,2,2,12,-6,1,10],p [h,br,b,wd,wf,Iu,wg,MR,US] [14,6,2,2,2,5,-1,1,1],p [I,h,br,b,jZ,Iz,IA,UV,IE] [1,51,43,2,2,1,4,-1,1],p [I,h,br,b,jZ,Iz,IA,UW,IE] [1,51,43,2,2,1,4,1,1]]
@[reducible] def c7:List FQ.C:=[p [bp,h,br,d,b,jZ,yJ,wk,Iv,N3] [10,14,6,6,2,2,12,-6,1,10],p [h,d,b,jZ,yJ,Iw,wk,Iv,N4,N5] [14,6,2,2,12,6,-6,1,16,6],p [ID,II,No,JY,Np,Nq,qR,M0,Nr,Ns] [168,-44,-88,9,4,4,84,124,8,164],p [iS,NI,II,Mj,Mk,Ml,NJ,NK,wo,NL] [2,40,40,80,10,1,40,2,-42,30],p [h,b,jZ,wk,Uc,Ud,Ue,Uf,Ug,Uh] [40,16,16,28,56,-11,72,28,24,76],p [ID,b,iS,II,Mj,Mk,Uy,Ml,Uz,UA] [20,42,42,25,50,10,15,1,5,2],p [h,b,jZ,yJ,Iw,wk,UY,UZ,MS,V0] [14,2,2,12,6,-6,1,6,6,16],p [h,b,jZ,yJ,Iw,wk,Iv,MS,op,b5] [56,8,8,8,24,-4,-1,4,20,24]]
@[reducible] def c8:List FQ.C:=[p [bc,c,V5,V6,V7,V8,V9,Va,Vb,Vc,Vd] [105,48,2,60,120,-10,1,d4,4,1,55]]
@[reducible] def c9:List FQ.C:=[p [b,iS,bc,M1,M2,Nt,Nu,Nv,Nw,M0,Nx,Ny] [e9,bO,120,60,120,cD,105,216,d4,60,12,12],p [b,bc,Vg,Vh,M1,M2,Vi,Vj,Vk,Vl,Vm,Vn] [292,16,292,92,316,80,584,-139,8,32,8,236]]
@[reducible] def c10:List FQ.C:=[p [eZ,d,c,b,o,g,f,I,bm,J,D,fv,y,e,N] [2,897150,10389296,751461,599,504560,3673946,3140628,10950498,3140029,13642095,-7996322,rc,tR,tv],p [eZ,d,cd,bz,j,c,b,g,i,cv,b1,ei,dA,d3,go] [2,897150,rc,tR,7969690,27012798,750862,504560,3673946,6742036,19762932,6901856,14089928,3522485,tv],p [f0,d,c,b,o,g,f,I,bm,J,D,fv,y,e,N] [2,eN,10383213,754428,cD,qn,tj,3137349,10950725,3136749,13645724,-8004992,e6,ef,eb],p [f0,d,cd,bz,j,c,b,g,i,cv,b1,ei,dA,d3,go] [4,1727704,2109532,1446848,15937952,54022572,1507656,1009140,7340912,13491924,39528444,13803124,28173748,7043443,940220],p [fx,d,c,b,o,g,f,I,bm,J,D,fv,y,e,N] [2,jQ,10415273,738796,cD,lZ,tk,3154645,10949533,3154045,13626578,-8003772,j3,jM,jB],p [fx,d,cd,bz,j,c,b,f,I,b1,J,x,b0,yQ,yR] [4,1699384,xr,x6,16538976,80701748,1476392,7377712,28205956,10715380,28205956,2811703,937236,1009028,27256756],p [fx,d,cd,bz,j,c,b,g,i,cv,b1,ei,dA,d3,go] [1,424846,527271,362991,3986367,13509625,369098,iq,xg,3362633,9878711,3451556,yj,1762871,234309],p [f7,d,c,h,wp,U,y,g,f,I,J,D,fv,e,N] [1,fC,995174995,1086315746,1404,hv,dL,eA,jj,598232712,598231308,777389860,-345917376,g9,g8],p [f7,d,bz,c,U,y,g,f,I,cv,b1,ei,dA,d3,go] [1,fC,g9,1772566259,hv,dL,eA,jj,34515669,632745573,1375621168,144652711,tH,181297066,g8]]
@[reducible] def c11:List FQ.C:=[p [eZ,d,cd,bz,h,bc,b,gF,IK,b1,J,D,ce,x,b0,l1] [18,8074350,9688032,6395274,150763353,42867211,6757758,2704067,11888932,34435115,36386413,166883138,98579074,-41772284,4234770,eH],p [eZ,d,cd,bz,h,b,I,b1,J,D,gh,ce,x,b0,iU,l1] [54,24223050,29064096,19185822,340909387,20273274,163074846,168202953,244196856,295306055,68115600,429746989,-136133120,12704310,2704067,y9],p [eZ,d,cd,bz,j,c,b,d2,f,I,b1,J,x,b0,iU,yV] [6,2691450,3229344,2131758,7108118,40824066,2252586,63636876,11021838,11996184,46433964,27132984,-28845059,1411590,504560,71205276],p [eZ,d,cd,bz,q,c,h,bc,b,d2,i,D,x,b0,A,yX] [1,eC,ed,ea,1154735,1587817,9474570,1999364,gY,wV,lP,14390346,wF,e8,rE,j8],p [eZ,d,cd,bz,j,c,h,b,d2,f,I,J,D,x,b0,yY] [1,eC,ed,ea,1891501,4110617,5904898,gY,qi,eH,qz,qz,4299146,wF,e8,j8],p [eZ,d,cd,bz,h,ck,b,cV,i,bm,D,x,b0,A,z2,z4] [2,897150,rc,tR,8862732,2396,750862,2083296,5458345,3173238,21214688,-4522180,tv,1784399,3783002,eI],p [eZ,d,cd,bz,q,c,h,bc,b,d2,i,D,x,b0,A,MD] [1,eC,ed,ea,6831035,1587817,9474570,1999364,gY,wV,lP,14390346,wF,e8,rE,j8],p [eZ,d,cd,bz,c,h,bc,b,d2,i,bm,D,x,b0,A,MF] [2,897150,rc,tR,1700904,3812340,7569598,750862,2522800,6307599,1474730,18689492,-4522180,tv,2633653,eI],p [eZ,d,cd,bz,c,h,bc,b,i,D,ce,x,b0,A,i5,MN] [11,4934325,5920464,3908223,21250187,15746100,49743804,4129741,38747302,100181321,12702085,-24871990,2587915,18540599,378420,1009120],p [eZ,d,cd,bz,c,h,bc,b,d2,i,bm,D,x,b0,A,MO] [6,2691450,3229344,2131758,7625512,11437020,25231594,2252586,5045600,20184197,1901390,56068476,-13566540,1411590,9162359,j8],p [eZ,d,cd,bz,c,h,bc,b,d2,i,D,ce,x,b0,A,MQ] [3,oR,lw,lm,4763451,7619900,13566492,rf,wV,rb,28984933,1572105,-6783270,o8,tA,31535],p [eZ,d,cd,bz,j,c,b,d2,f,I,b1,J,D,x,b0,za] [1,eC,ed,ea,2750799,5774119,gY,8829800,eH,1999364,4186302,4522164,1776346,wF,e8,j8],p [eZ,d,cd,bz,h,b,gF,bp,cm,b1,J,D,gh,ce,bv,df] [24,10765800,12917376,8527032,99440488,9010344,543801,75576504,eH,162255110,57773154,112219399,543801,167163695,-43449892,5646360],p [eZ,d,cd,bz,q,h,br,b,gF,bp,cm,J,D,gh,bV,dg] [24,10765800,12917376,8527032,4908585,433767878,162255110,9010344,543801,75576504,eH,57773154,279383094,543801,43449892,5646360],p [bW,l,B,c,br,b,o,g,f,W,cv,V,w,t,dR,cu] [1,ed,ea,20185189,2693802,375437,6,eI,eH,223036,6821928,eC,9202403,13866460,e8,7044970],p [bW,l,B,q,c,b,o,g,bp,i,V,w,t,x,bn,cu] [1,ed,ea,6179066,9038345,2649413,2273982,eI,tc,eH,eC,13750355,ys,137301,e8,9318946],p [bW,l,B,q,c,b,g,i,W,V,w,t,wD,cB,gp,i6] [4,2152896,1421172,35926354,69041020,8323670,1009120,7347892,13484072,1794300,15451654,26361432,6821946,35001802,3410967,941060],p [bW,d,q,c,bc,b,o,g,f,cS,t,b7,z,jY,iR,cx] [1,eC,6179066,14834809,5796464,xu,xn,eI,eH,lP,ys,274602,5336112,ed,ea,e8],p [bW,d,l,B,q,c,b,o,g,f,t,z,es,bu,wj,b5] [1,eC,ed,ea,15498012,18357291,2649413,2273982,eI,eH,ys,5336112,137301,e8,9318946,qz],p [bW,d,l,c,b,o,g,f,z,cq,N,bA,hV,b5,qO,b8] [1,eC,ed,10669897,2649413,2273982,eI,eH,5336112,137301,ea,e8,23185406,qz,13866460,ys],p [bW,d,l,q,c,b,g,f,t,z,cq,N,bA,b5,h8,wm] [1,eC,ed,10950048,34275165,gY,eI,eH,xe,5336112,-999690,ea,e8,qz,13866910,6821946],p [bW,d,l,q,h,b,o,g,f,t,z,cq,N,bA,b5,wn] [2,897150,rc,21115876,28518040,14617772,13866910,504560,3673946,6617044,10672224,4934075,tR,tv,14089928,27956838],p [f0,d,cd,bz,h,bc,b,gF,IK,b1,J,D,ce,x,b0,l1] [9,3887334,4746447,3255408,75373692,21430984,3392226,1352951,5941021,17231012,18195865,83431493,49274617,-20889008,2115495,917614],p [f0,d,cd,bz,h,b,I,b1,J,D,gh,ce,x,b0,iU,l1] [27,11662002,14239341,9766224,170415385,10176678,81467319,84163860,122055849,147649499,34058475,214822705,-68078828,6346485,1352951,2752842],p [f0,d,cd,bz,j,c,b,d2,f,I,b1,J,x,b0,iU,yV] [2,eN,e6,ef,2366076,13608716,eD,21216074,tj,3995474,15484998,wb,-9618179,eb,168190,23738924],p [f0,d,cd,bz,q,c,h,bc,b,d2,i,D,x,b0,A,yX] [2,eN,e6,ef,2312851,3169418,18956202,3995474,eD,lH,gB,28784624,j0,eb,hI,eJ],p [f0,d,cd,bz,j,c,h,b,d2,f,I,J,D,x,b0,yY] [2,eN,e6,ef,3783075,8215118,11810050,eD,yr,tj,x2,x2,8601824,j0,eb,eJ],p [f0,d,cd,bz,h,ck,b,cV,i,bm,D,x,b0,A,z2,z4] [2,eN,e6,ef,8869602,2400,eD,2086281,5459928,3167018,21218474,j0,eb,1789472,3783075,eJ],p [f0,d,cd,bz,q,c,h,bc,b,d2,i,D,x,b0,A,MD] [2,eN,e6,ef,13665676,3169418,18956202,3995474,eD,lH,gB,28784624,j0,eb,hI,eJ],p [f0,d,cd,bz,c,h,bc,b,d2,i,bm,D,x,b0,A,MF] [2,eN,e6,ef,1697994,3819102,7569750,eD,lH,6307725,1471424,18693224,j0,eb,2637269,eJ],p [f0,d,cd,bz,c,h,bc,b,i,D,ce,x,b0,A,i5,MN] [2,eN,e6,ef,3857468,2863000,wb,eD,gB,18215173,2312851,j0,eb,hI,68805,183480],p [f0,d,cd,bz,c,h,bc,b,d2,i,bm,D,x,b0,A,MO] [4,1727704,2109532,1446848,5077888,7638204,16821400,1507656,3363800,13456400,1260948,37386448,-9048796,940220,6115488,84095]]
@[reducible] def c12:List FQ.C:=[p [f0,d,cd,bz,q,c,h,bc,b,d2,i,D,x,b0,A,MQ] [8,3455408,4219064,2893696,4205704,12677672,28731608,36164696,3015312,3363800,28173748,81500496,-18097592,1880440,13491924,84095],p [f0,d,cd,bz,j,c,b,d2,f,I,b1,J,D,x,b0,za] [2,eN,e6,ef,5501725,11542168,eD,17659950,tj,3995474,8372750,wb,3556124,j0,eb,eJ],p [f0,d,cd,bz,h,b,gF,bp,cm,b1,J,D,gh,ce,bv,df] [6,q6,hG,hx,24877454,lD,137289,18851058,458807,40545118,14457624,28059563,137289,41784319,-10867292,hl],p [f0,d,cd,bz,q,h,br,b,gF,bp,cm,J,D,gh,bV,dg] [6,q6,hG,hx,1239201,108446092,40545118,lD,137289,18851058,458807,14457624,69843882,137289,10867292,hl],p [bQ,l,B,j,c,br,b,o,g,f,i,cv,V,w,dR,cu] [2,e6,ef,13325238,40814350,33567298,753840,12,qn,3450763,219693,13647488,eN,18417390,eb,14086886],p [bQ,l,B,j,c,br,b,o,g,f,W,V,w,x,bn,cu] [3,rz,rd,19987857,5972494,1925660,7954504,6823762,jN,tE,q0,rp,41273573,409559,tP,jr],p [bQ,l,B,j,c,br,b,o,g,i,W,V,cB,db,gp,i6] [3,rz,rd,6668357,44937935,12937028,7954504,6823762,jN,tE,wJ,rp,14634573,13319500,1705936,tP],p [bQ,d,c,bc,wp,b,g,f,cS,bm,b7,z,jY,iR,cx,b8] [3,rp,11441823,4392667,3002322,1130742,jN,tE,571227,19987857,819118,15930351,rz,rd,tP,47074547],p [bQ,d,j,c,b,o,g,f,b7,z,jY,iR,cx,cw,b5,i0] [3,rp,19987857,32000907,7135386,6004644,jN,tE,819118,15930351,rz,rd,tP,23055971,q0,jr],p [bQ,d,l,j,c,b,o,g,f,z,cq,N,bA,hV,b5,b8] [3,rp,rz,19987857,32000907,7954504,6823762,jN,tE,15930351,409559,rd,tP,jr,q0,23055971],p [fx,d,cd,bz,h,bc,b,gF,IK,b1,J,D,ce,x,b0,l1] [18,7647228,9490878,6533838,150832716,42889696,6643764,2696198,11918338,34318940,36363754,166970372,98705086,-41847863,4217562,xg],p [fx,d,cd,bz,h,b,I,b1,J,D,gh,ce,x,b0,iU,l1] [54,22941684,28472634,19601514,341249590,19931292,163675686,167665572,244561626,295339604,68109390,430176742,-136328381,12652686,2696198,iH],p [fx,d,cd,bz,j,c,b,d2,f,I,b1,J,x,b0,iU,yV] [12,5098152,6327252,4355892,14300948,81630792,4429176,127176528,22133136,24076188,92687820,54347028,-57675725,2811708,1009028,142311948],p [fx,d,cd,bz,q,c,h,bc,b,d2,i,D,x,b0,A,yX] [2,jQ,j3,jM,2294927,3202302,18918810,4012698,o9,2522570,yj,28763798,zg,jB,3362633,iq],p [fx,d,cd,bz,j,c,h,b,d2,f,I,J,D,x,b0,yY] [2,jQ,j3,jM,3782655,8247442,11808786,o9,7567710,tk,14102978,14102978,8583238,zg,jB,iq],p [fx,d,cd,bz,h,ck,b,cV,i,bm,D,x,b0,A,z2,z4] [2,jQ,j3,jM,8833330,2400,o9,2070481,5451538,3199902,21198488,zg,jB,1762682,3782655,iq],p [fx,d,cd,bz,b,d2,cV,i,b1,x,b0,A,i5,wt,qS,b8] [428,181834088,225671988,155360148,157973944,7779257920,1073222812,1509018646,4374826952,-2130165879,100284252,719603462,97240724,2917970548,86515452,2807793292],p [fx,d,cd,bz,j,c,b,d2,f,I,b1,J,x,b0,i5,yP] [4,1699384,xr,x6,3926126,39331600,1476392,40361120,7377712,8025396,30895940,18115676,-9801147,937236,lZ,3014084],p [fx,d,cd,bz,j,c,b,f,I,b1,J,x,b0,iU,i5,IL] [108,45883368,56945268,39203028,126185962,1909536720,39862584,199198224,216685692,834190380,489123252,78438551,25305372,8072224,oU,1129453332],p [fx,d,cd,bz,j,c,b,d2,f,I,b1,J,D,x,b0,za] [2,jQ,j3,jM,5501161,11574076,o9,17657990,tk,4012698,8371774,9057838,3538098,zg,jB,iq],p [fx,d,cd,bz,h,b,gF,bp,cm,b1,J,D,gh,ce,bv,df] [6,jn,fo,fh,24786466,fi,130221,19078074,461107,40643090,14382072,28035085,130221,41818679,-10875241,fd],p [fx,d,cd,bz,q,h,br,b,gF,bp,cm,J,D,gh,bV,dg] [6,jn,fo,fh,1175589,108423824,40643090,fi,130221,19078074,461107,14382072,69853764,130221,10875241,fd],p [bL,l,B,j,c,br,b,o,g,f,W,V,w,x,bn,cu] [3,ji,j5,xQ,6012799,xk,7921483,6814189,eY,iH,g7,ja,41291495,405230,jL,xB],p [bL,l,B,j,c,b,o,g,f,I,W,V,cB,db,gp,i6] [3,ji,j5,28272245,32047209,7921483,6814189,eY,iH,xk,q2,ja,14645817,13322839,1703551,jL],p [bL,d,c,b,g,cV,i,cv,bm,bD,z,jY,iR,cx,b8,qT] [1,424846,14133959,369098,iq,10503045,xg,650,3361983,-4001836,5306785,527271,362991,234309,16781823,6813539],p [bL,d,j,h,b,o,g,f,b7,z,jY,iR,cx,qU,b5,oB] [1,424846,13865028,10949533,2370341,2001243,iq,xg,4931596,5306785,527271,362991,234309,oS,yj,3301925],p [bL,d,j,b,o,g,f,cV,b7,z,jY,iR,cx,b8,b5,yO] [3,ja,13626428,tS,tI,eY,iH,xB,w2,15920355,ji,j5,jL,q2,g7,32047209],p [bL,d,j,c,b,g,cv,cS,bD,z,jY,iR,cx,b8,gC,di] [1,424846,13865028,3630914,369098,iq,6814189,yj,2811703,5306785,527271,362991,234309,16781823,13865678,xg],p [bL,d,j,c,b,o,g,f,b7,z,jY,iR,cx,cw,b5,yS] [3,ja,13626428,32047209,tS,tI,eY,iH,w2,15920355,ji,j5,jL,q2,g7,xB],p [bL,d,l,j,c,b,o,g,f,z,cq,N,bA,hV,b5,b8] [3,ja,ji,xQ,32047209,7921483,6814189,eY,iH,15920355,405230,j5,jL,xB,g7,q2],p [f1,d,c,h,wp,U,y,g,f,I,J,D,fv,e,N,ck] [1,15000000020,996347313,1086595549,21,16993821,15000000000,gR,167221836,599313009,599312988,776702845,-345977482,1170533,52536119,25133492],p [f1,d,l,B,j,c,U,y,g,i,cv,b1,ei,dA,d3,d1] [1,15000000020,1170533,52536119,734247068,1038803111,16993821,15000000000,gR,167221836,lK,641768765,511833676,o5,182109117,25133492]]
@[reducible] def c13:List FQ.C:=[p [cs,d,c,b,y,g,f,I,bm,J,D,dA,fv,e,N,ck] [1,iu,571424319,rm,dL,lG,jm,184979821,545546071,184986841,DT,7020,-374006487,jF,jV,jy],p [cs,d,c,b,g,f,I,bm,J,D,dA,fv,e,N,w,bA] [1,iu,571424319,rm,lG,jm,184979821,545546071,184986841,DT,7020,-374006487,jF,jV,dL,jy],p [cs,d,l,j,c,b,y,f,I,b1,J,x,b0,M,yQ,yR] [1,iu,jF,439924563,1979395025,rm,dL,jm,730539932,211243016,730539932,69290273,jV,jy,lG,DT],p [cs,d,l,j,c,b,o,y,g,i,cv,b1,dA,d3,go,bb] [1,iu,jF,172851195,1479427153,128106096,115866641,dL,lG,jm,BG,1208856316,846406573,222972112,jV,jy],p [cs,d,l,j,c,b,o,g,i,cv,b1,dA,d3,go,w,bA] [1,iu,jF,172851195,1479427153,128106096,115866641,lG,jm,BG,1208856316,846406573,222972112,jV,dL,jy],p [cs,d,l,j,c,b,y,g,i,cv,b1,ei,dA,go,wv,IX] [1,iu,jF,404584477,1363560512,rm,dL,lG,jm,BG,977123034,347599923,730539932,jV,182634984,jy],p [f7,d,bz,h,U,y,gF,cV,b1,J,D,gh,ce,x,b0,l1] [1,fC,g9,279787856,hv,dL,15692741,221056920,239683468,252442402,600073087,62365291,800978107,-211211330,g8,9334510],p [f7,d,bz,h,U,y,I,b1,J,D,gh,ce,x,b0,iU,l1] [3,h0,fF,1726308340,hK,dW,573089952,1095676188,1043872182,1768833779,375408765,2434319803,-696404954,fP,15692741,28003530],p [f7,d,bz,j,c,U,y,d2,f,I,b1,J,x,b0,iU,yV] [1,fC,g9,16939887,812933251,hv,dL,1152807049,jj,97684884,969011802,347957394,-489390744,g8,8342417,1277943304],p [f7,d,bz,q,c,h,bc,U,y,d2,i,D,x,b0,A,yX] [2,gS,gN,430325547,188387918,2282465056,195369768,jw,dM,250272510,tH,3056431628,r4,h3,q8,eA],p [f7,d,bz,j,c,h,U,y,d2,f,I,J,D,x,b0,yY] [2,gS,gN,375394725,688932938,1171569532,jw,dM,750817530,tb,1196459808,1196459808,1054251548,r4,h3,eA],p [f7,d,bz,h,bc,U,y,cV,i,bm,D,x,b0,A,z2,z4] [2,gS,gN,1281375016,14040,jw,dM,132104065,504035945,188387918,2305614098,r4,h3,167993585,375408765,eA],p [f7,d,bz,U,y,d2,i,b1,x,b0,A,i5,MH,b8,ol,Uo] [87,11399603214,4577145429,1654812471,870000,158255040298,26023000824,107377139851,-32127628606,2207747757,11405158164,2460380353,2743389869,37471473479,79989170472,38575387942],p [f7,d,bz,j,c,U,y,d2,i,D,x,b0,A,i5,b8,Up] [2,gS,gN,2572944573,90703034,jw,dM,2350137474,tH,53161508,r4,h3,q8,eA,3223530164,347957394],p [f7,d,bz,j,U,y,d2,f,i,bm,b1,x,b0,i5,b8,Mt] [2,gS,gN,1619775425,jw,dM,2002180080,112350604,223691756,749076296,257254360,r4,h3,eA,3072598820,53161508],p [f7,d,bz,c,U,y,f,x,b0,i5,MH,cw,Uq,b5,gl,i0] [15,1965448830,789163005,18425917203,285312495,150000,2520317700,-3240706930,380646165,194349571,13290377,24973898850,15547965680,8973448560,19662569665,36182388500],p [f7,d,bz,c,h,U,y,d2,f,I,J,D,x,b0,i5,Ur] [5,hO,hB,4975845959,5431574050,yy,h1,37440,h7,2991130800,2991140160,3886963340,-432408420,gO,468,125135319],p [f7,d,bz,h,U,y,gF,bp,cm,b1,J,D,gh,ce,bv,df] [2,gS,gN,790387692,jw,dM,8049207,683970000,14001765,1366145386,340255494,1036792249,8049207,1438602289,-329077560,h3],p [f7,d,bz,q,h,U,y,gF,bp,cm,b1,J,D,gh,bV,dg] [2,gS,gN,1438602289,3667592270,jw,dM,8049207,683970000,14001765,1366145386,340255494,2475394538,8049207,329077560,h3],p [bF,B,c,br,b,o,e,g,f,i,cv,V,w,t,dR,cu] [1,g9,1446100714,903891783,107937527,126958360,dL,eA,67167830,100853350,396523204,fC,1195194147,253201367,g8,725188264],p [bF,B,c,b,o,e,g,i,W,V,w,t,cB,db,x,bn] [3,fF,4141211486,720335785,qH,dW,fs,iE,yt,h0,1467520952,1098624002,2233068095,BW,129256898,fP],p [bF,B,c,b,e,g,i,W,V,w,t,wD,cB,db,gp,i6] [2,gN,3279073180,350657476,dM,50054502,tb,524375088,gS,719214540,1250681524,Db,1229579302,355579648,130870391,h3],p [bF,d,q,c,wp,U,e,g,f,cv,cS,b7,gD,z,iR,cx] [9,1179269298,2278812303,7394663181,213265335,171187497,90000,225245259,1512190620,2260245588,1561911774,1152248986,5187671683,3475910727,473497803,228387699],p [bF,d,h,b,o,e,g,f,t,z,et,r,M,yU,b5,Mg] [4,Dx,5258674996,2650310640,2726393972,ca,zm,672084720,1012805468,1544849212,-250123201,AT,zp,5119313588,2392919616,5069588780],p [bF,d,q,c,b,o,e,g,f,z,cq,N,bA,b8,b5,h8] [3,h0,3331692097,3042587484,720335785,qH,dW,fs,iE,1158636909,129256898,fF,fP,1885186634,1794689712,Bi],p [bR,d,c,b,y,g,f,I,bm,J,D,dA,fv,e,N,ck] [1,37660526,549145352,107160642,d4,jp,lT,239753569,570225945,239769569,634628222,16000,-359064969,57411669,28916263,15297580],p [bR,d,c,b,g,f,I,bm,J,D,dA,fv,e,N,w,bA] [1,37660526,549145352,107160642,jp,lT,239753569,570225945,239769569,634628222,16000,-359064969,57411669,28916263,d4,15297580],p [bR,d,l,c,b,y,g,i,W,cv,b1,ei,dA,d3,go,bb] [4,cc,ch,7015998076,cp,bO,ej,eG,663576888,2261957640,5778494944,276555248,gx,738563611,cf,ci],p [bR,d,l,c,b,g,i,W,cv,b1,ei,dA,d3,go,w,bA] [4,cc,ch,7015998076,cp,ej,eG,663576888,2261957640,5778494944,276555248,gx,738563611,cf,bO,ci],p [bR,d,l,c,b,y,g,i,W,cv,b1,ei,dA,go,wv,IX] [4,cc,ch,7015998076,cp,bO,ej,eG,663576888,2261957640,5778494944,276555248,gx,cf,677373291,ci],p [bS,d,c,b,y,g,f,I,bm,J,D,dA,fv,e,N,ck] [2,jK,1083886705,oW,200,y5,78384654,421709021,1136942267,421741021,hk,32000,-763266448,ln,ly,oh],p [bS,d,c,b,g,f,I,bm,J,D,dA,fv,e,N,w,bA] [2,jK,1083886705,oW,y5,78384654,421709021,1136942267,421741021,hk,32000,-763266448,ln,ly,200,oh]]
@[reducible] def c14:List FQ.C:=[p [bS,d,l,c,b,y,g,i,W,cv,b1,ei,dA,d3,go,bb] [12,eo,ee,21254693100,e4,bC,314410584,ql,1534141672,6877534208,17281818996,1052185060,9352291728,2866963113,e5,ec],p [bS,d,l,c,b,g,i,W,cv,b1,ei,dA,d3,go,w,bA] [12,eo,ee,21254693100,e4,314410584,ql,1534141672,6877534208,17281818996,1052185060,9352291728,2866963113,e5,bC,ec],p [bS,d,l,c,b,y,g,i,W,cv,b1,ei,dA,go,wv,IX] [12,eo,ee,21254693100,e4,bC,314410584,ql,1534141672,6877534208,17281818996,1052185060,9352291728,e5,2338072917,ec]]
@[reducible] def c15:List FQ.C:=[p [bW,l,B,q,c,h,bB,b,o,g,f,bd,V,w,fB,dR,oH] [15,w1,tD,AR,76177941,ta,tx,67698033,62066568,qi,t2,tg,6728625,94427973,5451009,ti,83870514],p [bW,l,B,q,c,h,bB,b,o,g,f,bd,V,w,x,bn,oH] [15,w1,tD,AR,76177941,ta,tx,67698033,62066568,qi,t2,tg,6728625,94427973,xc,ti,83870514],p [bW,l,B,q,c,b,bY,i,W,bd,V,w,t,cB,dB,i7,b9] [1,ed,ea,201876,23588027,gY,eI,eH,2614178,eI,eC,1148307,13916864,6035844,9849306,1504250,e8],p [bW,l,B,q,c,b,bY,i,W,bd,V,w,t,cB,dB,bw,bn] [1,ed,ea,201876,23588027,gY,eI,eH,2614178,eI,eC,1148307,13916864,6035844,9849306,1504250,e8],p [bW,d,q,c,b,o,g,i,W,w,t,b7,e,r,zd,eS,f9] [1,eC,9550084,5667327,xu,xn,eI,eH,tc,13301780,4316376,274602,ed,ea,tu,e8,tu],p [bW,d,q,c,b,o,g,i,W,w,t,b7,yD,gK,N,eO,f9] [1,eC,9550084,5667327,xu,xn,eI,eH,tc,13301780,4316376,274602,tu,ed,ea,e8,tu],p [bW,d,q,c,b,o,g,i,W,w,t,b7,yE,gK,jX,cx,f9] [1,eC,9550084,5667327,xu,xn,eI,eH,tc,13301780,4316376,274602,tu,ed,ea,e8,tu],p [bW,q,c,b,o,g,f,I,cS,V,t,b7,It,yH,bP,yI,f9] [1,6179066,9038345,xu,xn,eI,eH,5195680,6120322,eC,ys,274602,ed,ea,1509711,e8,1599312],p [bW,d,B,h,bB,b,o,g,f,bd,w,t,hU,b3,bv,e,om] [6,2691450,2131758,247455180,38403267,64969192,62716606,1513680,11021838,14089928,72969718,83198760,94724947,-52493195,25360163,3229344,1411590],p [bW,d,l,B,c,h,b,g,i,bd,w,dd,b3,es,bu,wh,wi] [3,oR,lw,lm,4801817,694764,24963149,756840,y9,tc,14570556,11918428,-15289446,2960144,o8,53517808,55992236],p [bW,d,l,B,q,c,b,o,g,bp,W,w,b3,es,bu,di,oo] [5,2242875,2691120,1776465,69332300,25392647,22566011,20688856,wV,34063634,1161186,29233116,-27956838,5345978,1176325,9184865,27956838],p [bW,d,q,c,h,bB,b,o,g,f,bd,w,b3,et,e,r,M] [15,6728625,AR,76177941,ta,tx,67698033,62066568,qi,t2,tg,87699348,zj,xc,w1,tD,ti],p [bW,d,l,h,b,o,g,bp,w,t,b3,cq,N,bA,di,oo,op] [24,10765800,12917376,933461008,259876768,250866424,6054720,169079136,291878872,332795040,-209972780,6715705,8527032,5646360,44087352,209972780,378899788],p [bW,d,l,q,c,b,g,W,w,b3,cq,N,bA,gC,di,oo,qP] [1,eC,ed,13866460,17491843,gY,eI,xe,1708852,-3522482,1586417,ea,e8,9738358,eH,lP,10344428],p [bW,d,B,q,c,b,bY,bd,t,bG,b3,ba,z,bs,e,b9,e1] [54,24223050,19185822,614438164,252920715,20273274,8112201,108439622,428998886,258981414,704171416,92215220,660567224,-125316852,29064096,12704310,y9],p [bW,d,B,h,bB,b,i,t,b3,ba,z,bs,e,b9,A,e2,hW] [4,1794300,1421172,143065255,9370295,1501724,14089928,3019027,-4324695,51794879,12695058,-9044360,2152896,941060,6742036,504560,52446813],p [bW,d,B,q,c,b,i,t,b3,z,bs,e,b9,A,hX,e2,dj] [1,eC,ea,1605302,28977285,gY,lP,xe,6564473,18465058,wF,ed,e8,rE,5303073,j8,9825237],p [bW,d,B,c,bB,b,i,bG,b3,z,bs,e,b9,A,eu,hY,b8] [3,oR,lm,30507077,2999046,rf,rb,16651428,43171038,35744700,-6783270,lw,o8,tA,14371336,378420,72289702],p [bW,d,B,q,h,b,i,t,bG,b3,z,bs,e,b9,A,h9,ha] [3,oR,lm,62538013,2293167,rf,rb,52643133,29741674,79442730,55927100,-10567470,lw,o8,tA,13566492,756840],p [bW,d,l,B,q,c,b,bY,bd,t,bG,b3,ba,z,bw,bE,e1] [54,24223050,29064096,19185822,614438164,252920715,20273274,8112201,108439622,428998886,258981414,704171416,92215220,660567224,125316852,12704310,y9],p [bW,d,l,B,q,c,h,b,i,b3,ba,z,bw,bE,A,hX,e2] [1,eC,ed,ea,11838466,5643805,9417310,gY,lP,3289394,6550158,11914900,2261090,e8,rE,2027994,j8],p [bW,d,l,B,c,b,i,t,bG,ba,dH,z,bw,bE,A,eu,hY] [3,oR,lw,lm,37135681,rf,rb,16886766,wV,12193583,6195491,35744700,6783270,o8,tA,7742732,378420],p [bW,d,l,B,q,h,b,i,t,bG,b3,z,bw,bE,A,h9,ha] [3,oR,lw,lm,62538013,2293167,rf,rb,52643133,29741674,79442730,55927100,10567470,o8,tA,13566492,756840],p [bW,d,l,B,q,b,f,bY,i,bd,t,bG,b3,ba,z,bn,cU] [12,5382900,6458688,4263516,182541012,4505172,7686363,3027360,14357313,18608314,17718670,30834802,76923452,41268220,94541040,2823180,18051000],p [bW,l,B,q,c,h,b,o,g,f,bd,dd,b3,bx,bo,M,oq] [15,w1,tD,256642594,27532247,ta,116343727,13420874,qi,t2,tg,tx,zj,-94427973,-6728625,ti,xc],p [bW,B,q,c,h,bB,b,o,g,f,bd,b3,bx,bo,M,os,e] [15,tD,AR,76177941,ta,tx,67698033,62066568,qi,t2,tg,zj,-94427973,-6728625,ti,xc,w1],p [bW,l,B,q,c,b,bd,t,bG,b3,ba,bx,bo,M,d0,e1,eP] [42,22605408,14922306,536784920,579792270,15768102,63310296,388348044,289762844,858957036,63310296,764139250,-18840150,9881130,147944580,2483559,8112201],p [bW,l,B,b,f,i,bd,b3,ba,bx,bo,M,d0,fS,e2,N8,yL] [14,7535136,4974102,5256034,9747031,15970591,22229438,62590856,36394094,193607230,-6280050,3293710,31655260,67160694,1765960,328451828,378069848],p [bW,l,B,q,c,b,i,t,b3,bx,bo,M,d0,A,e2,IC,Na] [1,ed,ea,22817594,28977285,gY,lP,xe,11867546,28622629,-448575,e8,2261090,rE,j8,25734456,10606146],p [bW,l,B,q,c,b,i,t,b3,bx,bo,M,d0,A,hX,IC,yM] [1,ed,ea,1605302,28977285,gY,lP,xe,6564473,18016483,-448575,e8,2261090,rE,5303073,9825237,j8],p [bW,l,B,c,b,i,t,b3,bx,bo,M,d0,A,hX,fS,IC,yN] [2,rc,tR,60362523,750862,qz,34369295,13128946,36032966,-897150,tv,4522180,tc,11408797,4242949,19650474,eI],p [bW,l,B,c,bB,b,i,bG,b3,bx,bo,M,A,eu,hY,b8,hZ] [9,4844016,3197637,154831751,8997138,3378879,31702338,22821204,48113874,48930765,-4037175,2117385,15169581,34069648,1135260,207824746,81399240]]
@[reducible] def c16:List FQ.C:=[p [bW,l,B,q,h,b,i,t,bG,b3,bx,bo,M,d0,A,h9,ha] [3,lw,lm,62538013,2293167,rf,rb,52643133,29741674,79442730,54581375,-1345725,o8,10567470,tA,13566492,756840],p [bW,l,B,q,c,h,b,o,g,f,bd,dd,b3,bJ,bK,M,ot] [15,w1,tD,256642594,27532247,ta,116343727,13420874,qi,t2,tg,tx,zj,-92185098,2242875,ti,xc],p [bW,q,c,bB,b,o,g,f,bd,bG,ba,bJ,bK,M,fw,e,r] [72,1078178036,528853836,70299612,142706082,115675050,18164160,132262056,169079136,79792916,144154962,43496800,10765800,16939080,-14140155,38752128,25581096],p [bW,l,B,q,b,f,bY,i,bd,t,bG,b3,ba,bJ,bK,M,ou] [12,6458688,4263516,182541012,4505172,7686363,3027360,14357313,18608314,17718670,30834802,76923452,41268220,90952440,1794300,2823180,18051000],p [bW,l,B,q,c,h,bB,b,o,g,f,bd,b3,ba,e3,dw,M] [3,lw,lm,41599380,23789153,23455382,1175574,7124433,5998140,756840,y9,qz,-8220538,10691956,432740,oR,o8],p [bQ,l,B,j,c,h,bB,b,o,g,f,bd,V,w,fB,dR,oH] [30,xb,wM,199878570,152284632,63507244,97290068,135453186,zT,yr,55056840,70434370,12957780,189103146,10894713,yk,167724438],p [bQ,l,B,j,c,h,bB,b,o,g,f,bd,V,w,x,bn,oH] [30,xb,wM,199878570,152284632,63507244,97290068,135453186,zT,yr,55056840,70434370,12957780,189103146,32049663,yk,167724438],p [bQ,l,B,j,c,b,f,bY,I,W,bd,V,cB,db,dB,i7,b9] [1,527383,361712,5254228,9669896,376914,1835228,eJ,10244806,16531388,eJ,431926,4878191,1156106,9851182,1505344,235055],p [bQ,l,B,j,c,b,f,bY,I,W,bd,V,cB,db,dB,bw,bn] [1,527383,361712,5254228,9669896,376914,1835228,eJ,10244806,16531388,eJ,431926,4878191,1156106,9851182,1505344,235055],p [bQ,d,j,c,b,o,g,f,I,W,w,b7,e,r,zd,eS,f9] [6,q6,39975714,8093668,14270772,12009288,ru,11011368,3851320,46111942,79955590,1638236,hG,hx,jr,hl,jr],p [bQ,d,j,c,b,o,g,f,I,W,w,b7,yD,gK,N,eO,f9] [6,q6,39975714,8093668,14270772,12009288,ru,11011368,3851320,46111942,79955590,1638236,jr,hG,hx,hl,jr],p [bQ,d,j,c,b,o,g,f,I,W,w,b7,yE,gK,jX,cx,f9] [6,q6,39975714,8093668,14270772,12009288,ru,11011368,3851320,46111942,79955590,1638236,jr,hG,hx,hl,jr],p [bQ,j,c,b,o,g,i,W,bm,V,b7,gD,It,yH,bP,yI,f9] [3,12041191,14488681,7135386,6004644,jN,tE,2172277,7946666,rp,819118,10441847,rz,rd,4496547,tP,4782780],p [bQ,d,B,j,h,b,g,f,i,bd,w,dd,hU,b3,bv,e,om] [16,6910816,5787392,36638980,32678962,145956472,4036560,5065203,24298445,21366034,97696044,69962924,yx,-91328958,18969078,8438128,3760880],p [bQ,d,l,B,j,c,h,b,g,f,i,bd,w,dd,b3,es,bu] [10,xR,y6,xK,25244268,yx,12217182,86532984,lH,4924431,13427849,14526224,58715122,xP,wI,wL,xt],p [bQ,d,j,c,h,b,g,f,i,bd,w,dd,b3,et,e,r,M] [10,xR,25244268,yx,12217182,86532984,lH,4924431,13427849,14526224,58715122,xP,wI,wL,y6,xK,xt],p [bQ,d,l,c,b,f,bY,t,b3,z,cq,N,bA,b5,cw,gE,h8] [1,431926,527383,28996223,376914,1835228,eJ,19326327,9851182,25012481,-1505344,361712,235055,gB,-2542654,9598897,25736661],p [bQ,d,l,j,c,b,o,g,bp,W,w,b3,cq,N,bA,di,oo] [10,xR,y6,66626190,50761544,45151062,xP,lH,68125328,2309042,58715122,wI,wL,xK,xt,18352280,55908146],p [bQ,d,B,j,br,b,bY,W,bd,bG,b3,ba,z,bs,e,b9,e1] [81,34986006,29298672,139947065,222097210,30530034,12176559,126471264,120487291,346255885,971749553,222605437,988595043,-188001072,42718023,19039455,8258526],p [bQ,d,B,h,br,b,i,b3,z,bs,e,b9,A,hX,fS,e2,IF] [30,12957780,wM,2849721636,2938827286,11307420,105651555,1670654130,3500611770,-657342300,xb,yk,50594715,628930510,414404540,62731908,117895266],p [bQ,d,B,bB,b,i,bG,b3,z,bs,e,b9,A,fS,e2,b8,oB] [2,eN,ef,6102704,eD,gB,6996770,20574690,23782534,j0,e6,eb,hI,3164234,eJ,30403112,2933286],p [bQ,d,B,j,bB,b,i,bG,b3,z,bs,e,b9,A,IG,b8,yO] [2,eN,ef,6428251,gB,eD,gB,6896987,13647524,10327334,-2001548,e6,eb,hI,qn,33567346,14290501],p [bQ,d,B,j,c,b,f,b3,ba,z,bs,e,b9,e2,cw,gE,b5] [2,eN,ef,13325238,7227718,eD,tj,6581150,17157774,23782534,j0,e6,eb,eJ,-35063750,4058300,x2],p [bQ,d,B,j,c,b,i,bG,b3,z,bs,e,b9,A,hY,b8,IH] [6,q6,hx,38942440,9508254,lD,q0,31307474,86353872,79338550,-13573194,hG,hl,wJ,jN,115839138,11986422],p [bQ,d,B,q,h,b,i,t,bG,b3,z,bs,e,b9,A,h9,ha] [2,eN,ef,630080,1528384,eD,gB,35095730,19827074,52962898,37237734,-7047248,e6,eb,hI,wb,qn],p [bQ,d,l,B,j,br,b,bY,W,bd,bG,b3,ba,z,bw,bE,e1] [81,34986006,42718023,29298672,139947065,222097210,30530034,12176559,126471264,120487291,346255885,971749553,222605437,988595043,188001072,19039455,8258526],p [bQ,d,l,B,h,bB,b,i,bG,b3,ba,z,bw,bE,A,fS,e2] [2,eN,e6,ef,7729606,3169418,eD,gB,1130198,8841546,8799858,23782534,4524398,eb,hI,6097520,eJ],p [bQ,d,l,B,j,c,b,i,W,b3,ba,dH,z,bw,bE,A,hY] [2,eN,e6,ef,14312638,3169418,eD,4831862,4423150,-2522850,8547474,4552000,23782534,4524398,eb,1161406,eJ],p [bQ,d,l,B,q,h,b,i,t,bG,b3,z,bw,bE,A,h9,ha] [2,eN,e6,ef,630080,1528384,eD,gB,35095730,19827074,52962898,37237734,7047248,eb,hI,wb,qn],p [bQ,d,l,B,j,br,b,f,bY,i,bd,bG,b3,ba,z,bn,cU] [6,q6,hG,hx,23041148,8874802,lD,3832251,ru,7179117,9300796,15420856,38475482,20631610,47128242,hl,9032064],p [bQ,l,B,j,c,h,b,g,f,i,bd,dd,b3,bx,bo,M,oq] [10,y6,xK,25244268,yx,12217182,86532984,lH,4924431,13427849,14526224,xP,wI,-63034382,-4319260,xt,wL],p [bQ,B,j,c,h,b,g,f,i,bd,dd,b3,bx,bo,M,os,e] [10,xK,25244268,yx,12217182,86532984,lH,4924431,13427849,14526224,xP,wI,-63034382,-4319260,xt,wL,y6]]
@[reducible] def c17:List FQ.C:=[p [bQ,l,B,j,br,b,bY,W,bd,bG,b3,ba,bx,bo,M,d0,e1] [81,42718023,29298672,139947065,222097210,30530034,12176559,126471264,120487291,346255885,971749553,222605437,953609037,-34986006,19039455,188001072,8258526],p [bQ,l,B,b,i,b3,bx,bo,M,d0,A,hX,fS,e2,b8,JZ,yL] [4,2109532,1446848,1507656,x2,51551700,122616164,-1727704,940220,21693759,6745962,22120508,24385492,qn,42749200,50579852,64588348],p [bQ,l,B,j,c,bB,b,i,b3,bx,bo,M,A,fS,e2,b8,hZ] [6,hG,hx,9419438,42600200,21200830,lD,q0,1645858,32560862,-2591556,hl,wJ,15278138,jN,85423900,54292776],p [bQ,l,B,j,c,b,f,b3,ba,bx,bo,M,d0,e2,cw,gE,b5] [2,e6,ef,13325238,7227718,eD,tj,6581150,17157774,22918682,zk,eb,4524398,eJ,-35063750,4058300,x2],p [bQ,l,B,b,i,b3,bx,bo,M,d0,A,eu,b8,IJ,ws,fS,yM] [2,e6,ef,eD,gB,18771602,47299586,zk,eb,4524398,hI,11060254,21374600,18285678,7004248,23253000,eJ],p [bQ,l,B,j,c,b,i,bG,b3,bx,bo,M,A,b8,hZ,ws,yN] [6,hG,hx,55042295,57807819,lD,q0,15207619,32061096,32560862,-2591556,hl,wJ,115839138,54292776,5993211,jN],p [bQ,l,B,j,c,b,i,b3,bx,bo,M,A,hY,b8,hZ,yL,M3] [2,e6,ef,23416638,34476892,eD,gB,-2522850,4710682,zk,eb,hI,eJ,38613046,18097592,17205356,13209882],p [bQ,l,B,j,c,b,i,bG,b3,bx,bo,M,A,b8,hZ,M4,IJ] [6,hG,hx,20247508,45759768,lD,q0,19728206,59184618,68725558,-2591556,hl,wJ,100702038,24018576,ru,42260622],p [bQ,l,B,q,h,b,i,t,bG,b3,bx,bo,M,d0,A,h9,ha] [2,e6,ef,630080,1528384,eD,gB,35095730,19827074,52962898,36373882,zk,eb,7047248,hI,wb,qn],p [bQ,l,B,j,c,h,b,g,f,i,bd,dd,b3,bJ,bK,M,ot] [30,xb,wM,75732804,28138866,36651546,259598952,yr,14773293,40283547,43578672,zT,-167724438,-184783886,xR,yk,32049663],p [bQ,j,c,h,b,g,f,i,bd,dd,b3,bJ,bK,M,fw,e,r] [30,75732804,28138866,36651546,259598952,yr,14773293,40283547,43578672,zT,-167724438,-184783886,xR,yk,32049663,xb,wM],p [bQ,l,B,j,br,b,f,bY,i,bd,bG,b3,ba,bJ,bK,M,ou] [6,hG,hx,23041148,8874802,lD,3832251,ru,7179117,9300796,15420856,38475482,20631610,45400538,eN,hl,9032064],p [bQ,l,B,j,c,b,g,f,i,bd,bG,dd,b3,ba,e3,dw,M] [21,11075043,7595952,79260827,105771108,91980210,5297985,15839037,22700751,34170225,18621664,42032508,-20337741,37539219,3649681,9070446,4936155],p [bL,l,B,j,c,br,hb,b,g,f,bY,W,bd,V,w,dR,cu] [4,xr,x6,55460107,53444807,38921346,27256816,1476392,1009023,7377712,5,28205941,5,1699384,36884116,937236,28205936],p [bL,l,B,j,c,h,bB,b,o,g,f,bd,V,w,fB,dR,oH] [15,oc,qo,rP,tW,t9,ty,67576071,62039601,lS,qa,th,tK,94582851,5466573,lO,83905968],p [bL,l,B,j,c,h,bB,b,o,g,f,bd,V,w,x,bn,oH] [15,oc,qo,rP,tW,t9,ty,67576071,62039601,lS,qa,th,tK,94582851,16010478,lO,83905968],p [bL,l,B,j,c,br,b,f,bY,W,bd,V,cB,db,dB,i7,b9] [2,j3,jM,24904498,39822946,20469696,o9,tk,lZ,12589436,lZ,jQ,9763878,2321044,19682546,3010271,jB],p [bL,l,B,j,c,br,b,f,bY,W,bd,V,cB,db,dB,bw,bn] [2,j3,jM,24904498,39822946,20469696,o9,tk,lZ,12589436,lZ,jQ,9763878,2321044,19682546,3010271,jB],p [bL,d,j,c,b,o,g,f,I,W,w,b7,e,r,zd,eS,f9] [3,ja,xQ,4078553,tS,tI,eY,iH,xk,q2,40016957,w2,ji,j5,oS,jL,oS],p [bL,d,j,c,b,o,g,f,I,W,w,b7,yD,gK,N,eO,f9] [3,ja,xQ,4078553,tS,tI,eY,iH,xk,q2,40016957,w2,oS,ji,j5,jL,oS],p [bL,d,j,c,b,o,g,f,I,W,w,b7,yE,gK,jX,cx,f9] [3,ja,xQ,4078553,tS,tI,eY,iH,xk,q2,40016957,w2,oS,ji,j5,jL,oS],p [bL,j,c,b,o,g,i,W,bm,V,b7,gD,It,yH,bP,yI,f9] [3,33655674,14548665,tS,tI,eY,iH,2148489,7939410,ja,w2,10470112,ji,j5,4472451,jL,4779567],p [bL,d,B,j,h,b,g,f,i,bd,w,dd,hU,b3,bv,e,om] [4,1699384,x6,37963520,8213758,36469576,1009028,1306757,6070955,5354682,24475408,17496592,2381746,-22851274,4745810,xr,937236],p [bL,d,l,B,j,c,h,b,g,f,i,bd,w,dd,b3,es,bu] [5,xs,xz,xf,48645273,4763492,6099142,43205224,wU,2526601,6695539,7288789,29403387,xq,wH,y7,wO],p [bL,d,j,c,h,b,g,f,i,bd,w,dd,b3,et,e,r,M] [5,xs,48645273,4763492,6099142,43205224,wU,2526601,6695539,7288789,29403387,xq,wH,y7,xz,xf,wO],p [bL,d,l,c,b,f,bY,t,b3,z,cq,N,bA,b5,cw,gE,h8] [2,jQ,j3,43577722,o9,tk,lZ,24224472,19682546,49978662,-3010271,jM,jB,14102978,9339174,19178032,51450014],p [bL,d,l,j,c,b,o,g,bp,W,w,b3,cq,N,bA,di,oo] [5,xs,xz,69325140,25443359,22525357,xq,wU,34067798,1189647,29403387,wH,y7,xf,wO,9222140,xB],p [bL,d,B,j,br,b,bY,W,bd,bG,b3,ba,z,bs,e,b9,e1] [162,68825052,58804542,1445697698,442776232,59793876,24265782,252830256,241170814,693171796,1945609616,445469506,1978231218,-376630767,85417902,37958058,16599852],p [bL,d,B,j,h,bB,b,i,b3,ba,z,bs,e,b9,A,fS,e2] [6,jn,fh,39699856,39873650,9606906,fi,g7,19705960,29704858,71252630,-13571439,fo,fd,i8,21745156,eY],p [bL,d,B,j,c,b,i,bG,b3,z,bs,e,b9,A,hY,b8,IH] [6,jn,fh,82174640,9606906,fi,g7,31286368,86291394,79278026,-13571439,fo,fd,i8,eY,115826358,12038094],p [bL,d,B,j,h,b,i,t,bG,b3,z,bs,e,b9,A,h9,ha] [6,jn,fh,41264452,4590864,fi,g7,105281802,59492324,158871168,111613750,-21139149,fo,fd,i8,27173514,oU],p [bL,d,l,B,j,br,b,bY,W,bd,bG,b3,ba,z,bw,bE,e1] [162,68825052,85417902,58804542,1445697698,442776232,59793876,24265782,252830256,241170814,693171796,1945609616,445469506,1978231218,376630767,37958058,16599852]]
@[reducible] def c18:List FQ.C:=[p [bL,d,l,B,j,h,bB,b,i,b3,ba,z,bw,bE,A,fS,e2] [6,jn,fo,fh,39699856,39873650,9606906,fi,g7,19705960,29704858,71252630,13571439,fd,i8,21745156,eY],p [bL,d,l,B,j,c,b,i,W,b3,ba,dH,z,bw,bE,A,hY] [6,jn,fo,fh,86187338,9606906,fi,14591146,13126642,-7567710,25674929,13636835,71252630,13571439,fd,3524578,eY],p [bL,d,l,B,j,h,b,i,t,bG,b3,z,bw,bE,A,h9,ha] [6,jn,fo,fh,41264452,4590864,fi,g7,105281802,59492324,158871168,111613750,21139149,fd,i8,27173514,oU],p [bL,d,l,B,j,br,b,f,bY,i,bd,bG,b3,ba,z,bn,cU] [6,jn,fo,fh,66274076,8792814,fi,3889803,oU,7176765,9318468,15402550,38402724,20644914,47035958,fd,9030813],p [bL,l,B,j,c,h,b,g,f,i,bd,dd,b3,bx,bo,M,oq] [5,xz,xf,48645273,4763492,6099142,43205224,wU,2526601,6695539,7288789,xq,wH,-31527617,-2124230,wO,y7],p [bL,B,j,c,h,b,g,f,i,bd,dd,b3,bx,bo,M,os,e] [5,xf,48645273,4763492,6099142,43205224,wU,2526601,6695539,7288789,xq,wH,-31527617,-2124230,wO,y7,xz],p [bL,l,B,j,br,b,bY,W,bd,bG,b3,ba,bx,bo,M,d0,e1] [162,85417902,58804542,1445697698,442776232,59793876,24265782,252830256,241170814,693171796,1945609616,445469506,1909406166,-68825052,37958058,376630767,16599852],p [bL,l,B,h,b,i,b3,ba,bx,bo,M,d0,A,e2,NB,JZ,Mb] [4,xr,x6,128059828,1476392,14102978,48115748,48796780,115759252,-1699384,937236,21416429,6725266,lZ,55460112,49475212,43070608],p [bL,l,B,j,b,i,b3,bx,bo,M,d0,A,hX,fS,e2,b8,Mc] [6,fo,fh,24847427,fi,g7,19705960,68703554,r3,fd,13571439,i8,14852429,36597585,eY,64093353,39311764],p [bL,l,B,j,c,bB,b,i,b3,bx,bo,M,A,fS,e2,b8,hZ] [6,fo,fh,52671148,42676150,21216512,fi,g7,1610708,32513050,r3,fd,i8,15259510,eY,85431428,54285756],p [bL,l,B,j,c,b,f,b3,ba,bx,bo,M,d0,e2,cw,gE,b5] [6,fo,fh,83190168,21745156,fi,11066568,19705960,51450014,68703554,r3,fd,13571439,eY,-105109118,12138250,42308934],p [bL,l,B,j,b,i,b3,bx,bo,M,d0,A,b8,hZ,ws,fS,yM] [16,8436336,5807856,26653328,5905568,56411912,32745988,143603000,-6797536,3748944,21338075,26901064,170915608,59409716,85028132,97593560,2018056],p [bL,l,B,j,c,b,i,bG,b3,bx,bo,M,A,b8,hZ,ws,yN] [6,fo,fh,98263543,57873615,fi,g7,15197465,32005638,32513050,r3,fd,i8,115826358,54285756,6019047,eY],p [bL,l,B,j,c,b,i,b3,bx,bo,M,A,hY,b8,hZ,yL,M3] [2,j3,jM,37820336,34488670,o9,yj,-2522570,4718738,-849692,jB,3362633,iq,38608786,18095252,17203814,13191116],p [bL,l,B,j,c,b,i,bG,b3,bx,bo,M,A,b8,hZ,M4,IJ] [6,fo,fh,63463784,45800400,fi,g7,19726384,59179152,68744402,r3,fd,i8,100690938,24014916,oU,42308934],p [bL,l,B,j,h,b,i,t,bG,b3,bx,bo,M,d0,A,h9,ha] [6,fo,fh,41264452,4590864,fi,g7,105281802,59492324,158871168,109064674,r3,fd,21139149,i8,27173514,oU],p [bL,l,B,j,c,h,b,g,f,i,bd,dd,b3,bJ,bK,M,ot] [15,oc,qo,145935819,14290476,18297426,129615672,lS,7579803,20086617,21866367,62039601,-83905968,-92458621,xs,lO,16010478],p [bL,l,B,j,br,b,f,bY,i,bd,bG,b3,ba,bJ,bK,M,ou] [6,fo,fh,66274076,8792814,fi,3889803,oU,7176765,9318468,15402550,38402724,20644914,45336574,jQ,fd,9030813],p [bL,l,B,j,c,b,g,f,i,bd,bG,dd,b3,ba,e3,dw,M] [1,527271,362991,10977947,5047898,4371584,iq,766712,1077716,1632019,885838,2001243,-975748,1786208,188063,424846,234309],p [f1,d,l,B,h,bB,U,y,bY,I,b1,J,D,ce,x,b9,e1] [2,dP,dU,dS,1448286604,124389572,eB,dX,31488552,389311398,476125350,701067646,1450449098,1595631708,-421767927,dZ,18580204],p [f1,d,l,B,h,U,y,I,b1,J,D,gG,ce,x,b9,dx,e1] [2,dP,dU,dS,1154393452,eB,dX,383052854,728033766,697938374,1180677586,250343780,1616624076,-463752663,dZ,10496184,18580204],p [f1,d,l,B,j,c,U,y,bg,f,I,b1,J,x,b9,dx,eQ] [12,JC,14046396,630433428,213899276,9747164016,203925852,JB,13826623692,2006662032,1183504884,11609972916,4187630244,-5871479411,301601904,100137512,15328686372],p [f1,d,l,B,c,h,U,y,bg,i,J,D,ce,x,b9,A,gc] [2,dP,dU,dS,xj,1422159758,eB,dX,250343780,402062153,AM,2429608962,625859660,r5,dZ,67618481,gR],p [f1,d,l,B,c,h,bc,U,y,cV,i,D,x,b9,A,gd,gf] [2,dP,dU,dS,xj,1278002330,210,eB,dX,322422494,o5,2304437282,r5,dZ,lK,375515670,gR],p [f1,d,l,B,c,h,U,y,bg,f,I,J,D,ce,x,b9,qV] [2,dP,dU,dS,xj,671128418,eB,dX,250343780,jt,AM,697938374,1303061952,751031550,r5,dZ,gR],p [f1,d,l,B,c,h,U,y,f,I,J,D,ce,x,b9,f2,iT] [22,330000000440,25751726,1155794618,2843444850,3126568338,373864062,330000000000,3678880392,2169758954,7677322114,12205759342,12392019420,-4656658193,552936824,tU,AO],p [f1,d,l,B,q,c,h,bc,U,y,bg,i,D,x,b9,A,ow] [6,oi,hQ,hF,409623308,570658230,2331944310,2093815122,wK,hS,500687560,AA,6162280506,-1269997689,hq,oe,12517189],p [f1,d,l,B,q,c,h,U,y,bg,f,I,J,D,x,b9,ox] [12,JC,14046396,630433428,6008251980,1141316460,15041899348,203925852,JB,500687560,2006662032,1183504884,4187630244,13325936132,-2539995378,301601904,12517189],p [f1,d,l,B,j,c,U,y,bg,f,I,b1,J,D,x,b9,gg] [2,dP,dU,dS,545956738,1021153252,eB,dX,1752406460,jt,AM,830933842,697938374,552030822,r5,dZ,gR],p [f1,d,l,B,h,U,y,bY,bp,cm,b1,J,D,gG,ce,bv,bE] [2,dP,dU,dS,797979464,eB,dX,8263297,673867450,13935153,1358685040,345990160,1039093169,8263297,1433054923,-328866907,dZ],p [f1,d,l,B,q,h,br,U,y,bY,bp,cm,J,D,gG,bV,bn] [2,dP,dU,dS,74369883,3664089310,1358685040,eB,dX,8263297,673867450,13935153,345990160,2472148092,8263297,328866907,dZ],p [cj,r,bb,q,c,b,o,e,g,f,i,cv,V,w,t,i1,cu] [2,dU,dS,454147540,2867693558,224259360,258247002,dX,iD,124463173,209980499,778664936,dP,32136762088,2297884226,dZ,1456872936]]
@[reducible] def c19:List FQ.C:=[p [cj,r,bb,q,c,b,o,e,g,i,W,V,w,t,cB,x,cy] [3,xI,xa,BF,4134911984,725721508,qG,xU,tU,y2,oe,xV,46409166196,zA,xx,128868311,yq],p [cj,r,bb,q,c,b,e,g,i,W,V,w,t,wD,cB,gp,fz] [8,9364264,420288952,7570622198,13097639880,1417455374,Ju,AO,1337774688,2118954360,Jv,123239974542,4990910808,Ak,6347909678,518455969,201067936],p [cj,d,q,c,wp,U,e,g,f,cv,cS,b7,gD,z,gj,oy,dQ] [6,oi,w4,4935467223,141305226,wK,hS,jf,zn,1510644492,1042616655,767247326,3461813699,2330951472,hQ,hF,hq],p [cj,d,r,bb,q,c,b,o,e,g,f,t,z,es,b2,wj,b5] [3,xV,xI,xa,4813193054,4929519869,725721508,qG,xU,tU,y2,1889496467,1165475736,128868311,yq,xx,AA],p [cj,d,h,b,o,e,g,f,t,z,et,N,f3,bN,yU,b5,Mg] [12,JC,47183917000,12460314100,12664239952,JB,300412536,2006662032,16512190596,4661902944,-1873883773,14046396,630433428,301601904,19855995556,7191755604,28672284204],p [cj,d,r,c,h,U,e,g,f,t,z,cq,ck,bX,b5,h8,wm] [2,dP,dU,9050164210,2173191408,eB,dX,iD,jt,5504063642,776983824,-172988783,dS,dZ,rl,2752031876,Ak],p [cj,d,r,h,b,o,e,g,f,t,z,cq,ck,bX,b5,h8,op] [8,Jv,9364264,77786600964,14925541252,15061491820,Ju,AO,1337774688,30864122620,3107935296,-2903922145,420288952,201067936,4794503736,19855995556,38970851692],p [cj,d,r,c,b,o,e,g,f,t,z,cq,ck,bX,b5,wn,qP] [2,dP,dU,5897989625,110722475,144710117,dX,iD,jt,2752031766,776983824,515019186,dS,dZ,rl,1343336051,2462611642],p [bT,d,c,U,y,g,f,I,bm,J,D,ei,fv,e,N,ck,bB] [1,lV,720026065,ri,jv,dN,gX,BQ,535642148,BQ,492271024,7020,-484694510,jD,jE,jW,ju],p [bT,d,c,U,g,f,I,bm,J,D,ei,fv,e,N,ck,w,b2] [1,lV,720026065,ri,dN,gX,BQ,535642148,BQ,492271024,7020,-484694510,jD,jE,jW,jv,ju],p [bT,d,l,B,j,c,U,y,f,I,J,x,b9,be,yW,yQ,yR] [2,cG,cQ,cR,1071270256,3495892514,dc,cO,eg,1554900312,1641628520,25470309,cK,cF,86728208,dr,1071284296],p [bT,d,l,j,c,b,o,y,g,d1,l9,r,be,iV,b8,b5,di] [6,fk,em,1969070056,8238947526,qb,fu,el,gs,er,-408741317,en,ek,jI,5911546768,5185070184,gv],p [bT,d,l,c,hb,U,y,g,f,d1,l9,r,be,iV,b8,b5,Mo] [2,cG,cQ,2511336426,fu,dc,cO,dr,eg,cK,-54200765,cR,cF,xA,qe,dT,984542048],p [bT,d,l,q,c,U,y,g,f,d1,l9,r,be,iV,b8,b5,qT] [2,cG,cQ,14040,3495892514,dc,cO,dr,eg,cK,-300339787,cR,cF,2712912816,qe,dT,fu],p [bT,d,l,j,h,b,o,y,g,f,b1,d3,d1,r,be,b5,qU] [2,cG,cQ,2374401482,2481065886,1121476992,1356456408,cO,dr,eg,338497294,377888417,cK,cR,cF,dT,3084813136],p [bT,d,l,c,U,y,g,f,d3,d1,r,be,ol,cw,Ms,b5,gl] [2,cG,cQ,3495892514,dc,cO,dr,eg,377888417,cK,cR,cF,3084813136,qe,1356456408,dT,xA],p [bT,d,l,c,U,y,g,bp,i,dA,d1,l9,r,be,iV,Mt,b8] [2,cG,cQ,3495878474,dc,cO,dr,263638884,eg,14040,cK,-300336277,cR,cF,xA,fu,qe],p [bT,d,l,c,U,y,g,f,ei,d3,d1,r,be,Mu,cw,b5,gl] [2,cG,cQ,2511336426,dc,cO,dr,eg,fu,377888417,cK,cR,cF,dT,-414211864,dT,xA],p [bT,d,l,B,j,c,b,o,g,i,cv,b1,dA,d3,d1,w,b2] [6,fk,em,en,1172594024,9299062442,15978956,720917204,gs,gv,od,6966102304,5905987388,1133665251,er,el,ek],p [bT,d,l,B,j,c,b,o,y,g,i,cv,b1,dA,d1,wv,Mv] [6,fk,em,en,1172594024,9299062442,15978956,720917204,el,gs,gv,od,6966102304,5905987388,er,1133665251,ek],p [cs,d,l,h,bc,b,y,bY,bd,b1,J,D,ce,x,b0,e1,M] [4,bZ,cn,3411753432,Ir,cA,ca,53111064,Bz,DU,Ic,3785808940,2302657264,Jr,co,47440584,cg],p [cs,d,l,h,bc,b,bY,bd,b1,J,D,ce,x,b0,e1,w,bA] [4,bZ,cn,3411753432,Ir,cA,53111064,Bz,DU,Ic,3785808940,2302657264,Jr,co,47440584,ca,cg],p [cs,d,l,j,b,y,bg,i,bm,cm,b1,x,b0,A,eQ,b8,M] [2,hN,gM,Dl,lE,dM,fj,DL,ts,lx,AB,r8,hw,DI,fj,Ah,hR],p [cs,d,l,j,b,bg,i,bm,cm,b1,x,b0,A,eQ,b8,w,bA] [2,hN,gM,Dl,lE,fj,DL,ts,lx,AB,r8,hw,DI,fj,Ah,dM,hR],p [cs,d,l,c,b,y,f,cm,x,b0,eQ,cw,gE,b5,gl,i0,M] [2,hN,gM,Ip,lE,dM,24758664,lx,r8,hw,fj,BU,fj,Ar,Br,Ds,hR],p [cs,d,l,c,b,f,cm,x,b0,eQ,cw,gE,b5,gl,i0,w,bA] [2,hN,gM,Ip,lE,24758664,lx,r8,hw,fj,BU,fj,Ar,Br,Ds,dM,hR],p [cs,d,l,q,c,h,bc,b,y,bg,i,D,x,b0,A,gc,M] [4,bZ,cn,BY,jP,D4,oj,cA,ca,Dq,eV,tF,g1,co,fr,dl,cg],p [cs,d,l,q,c,h,bc,b,bg,i,D,x,b0,A,gc,w,bA] [4,bZ,cn,BY,jP,D4,oj,cA,Dq,eV,tF,g1,co,fr,dl,ca,cg],p [cs,d,l,j,c,h,b,y,bg,f,I,J,D,x,b0,fy,M] [4,bZ,cn,qF,AE,B5,cA,ca,x7,fQ,dV,dV,Ap,g1,co,dl,cg],p [cs,d,l,j,c,h,b,bg,f,I,J,D,x,b0,fy,w,bA] [4,bZ,cn,qF,AE,B5,cA,x7,fQ,dV,dV,Ap,g1,co,dl,ca,cg],p [cs,d,l,h,bB,b,y,cV,i,bm,D,x,b0,A,gd,gf,M] [4,bZ,cn,1536767032,56160,cA,ca,314427496,1037082788,847994152,4113029276,g1,co,183152276,qF,dl,cg],p [cs,d,l,h,bB,b,cV,i,bm,D,x,b0,A,gd,gf,w,bA] [4,bZ,cn,1536767032,56160,cA,314427496,1037082788,847994152,4113029276,g1,co,183152276,qF,dl,ca,cg]]
@[reducible] def c20:List FQ.C:=[p [cs,d,l,h,b,y,bg,f,I,J,b0,f2,x,M,wt,qS,IP] [488,14956646608,25204971128,461726884936,5972854040,4880000,565808642880,104179522464,921316963560,638910225188,4709711424,7072608036,-248966272449,19684518464,530442176940,1877915016,423858899092],p [cs,d,l,b,y,bg,i,b1,x,b0,A,f2,M,wt,qS,b8,yW] [127,3892405982,6559490437,1554410785,1270000,251988761600,46389285682,159727556297,-62501278088,1225683096,19276991926,3149859520,5122815256,76511016163,3107204216,52657449463,29781380964],p [cs,d,l,j,c,b,y,bg,f,I,b1,J,x,b0,f2,M,yP] [1,iu,jF,125700663,948740633,rm,dL,1005516480,jm,227781692,714001256,479160812,-244933627,jV,12568956,jy,102962761],p [cs,d,l,j,c,b,y,f,I,b1,J,x,b0,f2,M,dx,IL] [9,275839794,464845779,1298892047,15577281057,110155095,90000,1921343652,2050035228,6426011304,4312447308,644560717,86859432,12568956,363034152,67034432,9128499951],p [cs,d,l,j,c,b,bg,f,I,cm,b1,J,x,b0,f2,w,bA] [e9,9194659800,15494859300,33076874655,JP,3671836500,JL,59102575872,53507870016,205925522,JH,Jw,-64728253415,2895314400,3461798517,3000000,12101138400],p [cs,d,l,j,c,b,y,bg,f,I,b1,J,D,x,b0,gg,M] [4,bZ,cn,zC,Be,cA,ca,D3,fQ,oj,Au,lB,DJ,g1,co,dl,cg],p [cs,d,l,j,c,b,bg,f,I,b1,J,D,x,b0,gg,w,bA] [4,bZ,cn,zC,Be,cA,D3,fQ,oj,Au,lB,DJ,g1,co,dl,ca,cg],p [cs,d,l,h,bc,b,y,bY,bd,b1,J,D,ce,bv,df,e1,bu] [4,bZ,cn,3411753432,Ir,cA,ca,53111064,Bz,DU,Ic,3785808940,2302657264,Jr,co,47440584,cg],p [cs,d,l,j,b,y,bg,i,bm,cm,b1,bv,df,A,eQ,b8,bu] [2,hN,gM,Dl,lE,dM,fj,DL,ts,lx,AB,r8,hw,DI,fj,Ah,hR],p [cs,d,l,c,b,y,f,cm,bv,df,eQ,cw,gE,b5,gl,i0,bu] [2,hN,gM,Ip,lE,dM,24758664,lx,r8,hw,fj,BU,fj,Ar,Br,Ds,hR],p [cs,d,l,q,c,h,bc,b,y,bg,i,D,bv,df,A,gc,bu] [4,bZ,cn,BY,jP,D4,oj,cA,ca,Dq,eV,tF,g1,co,fr,dl,cg],p [cs,d,l,j,c,h,b,y,bg,f,I,J,D,bv,df,fy,bu] [4,bZ,cn,qF,AE,B5,cA,ca,x7,fQ,dV,dV,Ap,g1,co,dl,cg],p [cs,d,l,c,h,bB,b,y,cV,i,D,bv,df,A,gd,gf,bu] [4,bZ,cn,847994152,1536767032,56160,cA,ca,1162421648,eV,4113029276,g1,co,fr,qF,dl,cg],p [cs,d,l,j,c,b,y,bg,f,I,cm,b1,J,bv,df,f2,bu] [e9,9194659800,15494859300,33076874655,JP,3671836500,3000000,JL,59102575872,53507870016,205925522,JH,Jw,-64728253415,2895314400,3461798517,12101138400],p [cs,d,l,j,c,b,y,bg,f,I,b1,J,D,bv,df,gg,bu] [4,bZ,cn,zC,Be,cA,ca,D3,fQ,oj,Au,lB,DJ,g1,co,dl,cg],p [cs,d,l,q,h,br,bc,b,y,bY,bd,J,D,bV,dg,e1,bu] [4,bZ,cn,1640356112,8017067960,DU,Ir,cA,ca,53111064,Bz,Ic,6088466204,954641475,co,47440584,cg],p [cs,d,l,j,b,y,bg,i,bm,cm,b1,bV,dg,A,eQ,b8,bu] [2,hN,gM,Dl,lE,dM,fj,DL,ts,lx,AB,931559253,hw,DI,fj,Ah,hR],p [cs,d,l,c,b,y,f,cm,bV,dg,eQ,cw,gE,b5,gl,i0,bu] [2,hN,gM,Ip,lE,dM,24758664,lx,931559253,hw,fj,BU,fj,Ar,Br,Ds,hR],p [cs,d,l,q,c,h,bc,b,y,bg,i,D,bV,dg,A,gc,bu] [4,bZ,cn,BY,jP,D4,oj,cA,ca,Dq,eV,tF,iP,co,fr,dl,cg],p [cs,d,l,j,c,h,b,y,bg,f,I,J,D,bV,dg,fy,bu] [4,bZ,cn,qF,AE,B5,cA,ca,x7,fQ,dV,dV,Ap,iP,co,dl,cg],p [cs,d,l,c,h,bc,b,y,f,i,J,D,bV,dg,gd,gf,bu] [4,bZ,cn,jP,3861610328,28080,cA,ca,555328456,298602056,1162477808,4112973116,iP,co,754137360,dl,cg],p [cs,d,l,j,c,b,y,bg,f,I,cm,b1,J,bV,dg,f2,bu] [e9,9194659800,15494859300,33076874655,JP,3671836500,3000000,JL,59102575872,53507870016,205925522,JH,Jw,64728253415,2895314400,3461798517,12101138400],p [cs,d,l,j,c,b,y,bg,f,I,b1,J,D,bV,dg,gg,bu] [4,bZ,cn,zC,Be,cA,ca,D3,fQ,oj,Au,lB,DJ,iP,co,dl,cg],p [bj,r,j,c,br,hb,b,o,e,g,i,W,V,w,dR,cu,li] [1,jF,1109007229,1755185662,1368748188,651174587,12239459,4,dL,lG,jm,BG,iu,956256410,jV,730539936,jy],p [bj,r,j,c,br,b,o,e,g,f,W,V,w,dR,cu,ww,b2] [12,d9,e7,2915153132,wa,lM,jo,cX,dn,dE,iO,eL,16684473616,cW,oL,167129051,cT],p [bj,r,j,c,br,b,o,e,g,f,W,V,w,x,bn,cu,b2] [12,d9,e7,2915153132,wa,lM,jo,cX,dn,dE,iO,eL,16684473616,fG,cW,oL,cT],p [bj,r,j,c,b,o,e,g,f,I,W,x,bn,cu,bP,bo,b2] [12,d9,e7,2032551340,lM,jo,cX,dn,dE,wa,yz,fG,cW,oL,16684473616,Jg,cT],p [bj,r,j,c,b,o,e,g,f,I,W,x,bn,cu,bJ,bK,b2] [12,d9,e7,2032551340,lM,jo,cX,dn,dE,wa,yz,fG,cW,oL,-16561878152,bZ,cT],p [bj,r,j,c,br,b,o,e,g,f,W,x,bn,cu,e3,dw,b2] [12,d9,e7,2915153132,wa,lM,jo,cX,dn,dE,iO,fG,cW,oL,16316687224,eL,cT],p [bj,j,c,b,o,e,g,f,I,W,V,cB,db,gp,i6,N,b2] [12,7994790712,A2,lM,jo,cX,dn,dE,wa,yz,eL,6057881544,5313296036,167129051,cW,d9,cT],p [bj,d,c,b,e,g,f,I,cv,bm,bD,z,gj,cx,iZ,b8,qT] [1,iu,386437478,rm,dL,lG,jm,DT,272707302,1109007229,-101306205,535472328,jF,jV,jy,1672322880,378467297],p [bj,d,j,h,b,o,e,g,cV,i,cv,b7,z,gj,cx,iZ,qU] [6,ij,6043513576,1682681384,284753223,211316493,gz,hr,610529798,jb,1821448056,2717838173,BO,iv,iI,ip,6701864460]]
@[reducible] def c21:List FQ.C:=[p [bj,d,j,c,b,o,e,g,f,b7,z,gj,cx,iZ,cw,b5,yS] [6,ij,968454584,6701864460,j7,j6,gz,hr,jb,fG,BO,iv,iI,ip,lX,4383239592,5685588790],p [bj,d,r,j,c,b,o,e,g,f,z,cq,bA,bX,hV,b8,b5] [12,eL,d9,e7,A2,lM,jo,cX,dn,dE,6425667936,fG,cW,cT,oL,yz,iO],p [bj,j,c,b,o,e,g,bJ,bK,M,ct,fw,N,wB,b8,b5,di] [12,1936909168,A2,lM,jo,cX,dn,6180477008,bZ,cW,cT,fG,d9,oL,yz,iO,dE],p [bj,c,h,b,e,g,f,ba,bJ,bK,M,ct,fw,N,wB,b5,Ua] [12,A2,11188506192,je,cX,dn,dE,7814095188,6180477008,bZ,cW,cT,-1122040521,d9,e7,iO,12355702752],p [bj,j,c,b,e,g,f,bJ,bK,M,ct,fw,N,wB,b8,b5,Ui] [3,1135401891,5304456027,36718365,dW,75413736,640447884,1545119252,iu,28953144,121011384,207870819,154948593,2191619796,5016968640,2191619796,1953523797],p [f7,d,bz,j,U,y,d2,f,Us,I,Ut,b1,J,D,x,b0,za] [2,gS,gN,545874217,jw,dM,732909104,tb,1018998466,195369768,1018998466,830610548,695914788,553706528,r4,h3,eA],p [bF,B,q,c,h,bB,b,o,e,g,f,bd,V,w,fB,dR,oH] [5,hB,j9,2498891144,wX,x8,xp,ik,h1,hj,h7,yB,hO,3868264087,263463331,gO,Bi],p [bF,B,c,br,U,e,bY,i,W,bd,V,t,cB,db,dB,i7,b9] [1,g9,2449522046,931626411,hv,dL,eA,jj,187105791,eA,fC,521167137,255182381,242938519,1077725296,136535250,g8],p [bF,B,c,br,U,e,bY,i,W,bd,V,t,cB,db,dB,bw,bn] [1,g9,2449522046,931626411,hv,dL,eA,jj,187105791,eA,fC,521167137,255182381,242938519,1077725296,136535250,g8],p [bF,d,c,br,U,e,g,i,W,w,t,bD,b7,r,zd,eS,f9] [3,h0,1512060991,BW,hK,dW,fs,iE,yt,3985539083,759604101,J1,qH,fF,rn,fP,rn],p [bF,d,c,br,U,e,g,i,W,w,t,bD,b7,yD,N,eO,f9] [3,h0,1512060991,BW,hK,dW,fs,iE,yt,3985539083,759604101,J1,qH,rn,fF,fP,rn],p [bF,d,c,br,U,e,g,i,W,w,t,bD,b7,yE,jX,cx,f9] [3,h0,1512060991,BW,hK,dW,fs,iE,yt,3985539083,759604101,J1,qH,rn,fF,fP,rn],p [bF,q,c,U,e,g,f,i,cv,V,bD,b7,gD,yH,bP,yI,f9] [6,1519208202,4426168770,114124998,gz,150163506,70491447,937635633,1714108158,786179532,-361429794,983427182,3027925406,315665202,1558668114,152258466,772440600],p [bF,d,B,h,b,o,e,g,i,bd,w,t,dd,hU,b3,bv,om] [2,gS,gN,3909165895,2430192021,258160285,dM,50054502,tb,174791696,1787232188,1611439435,1105036701,1254965993,-1279828397,508636997,h3],p [bF,d,B,c,h,b,e,g,i,bd,w,dd,b3,es,bu,wh,wi] [1,fC,g9,62005848,152057522,845773299,dL,eA,jj,87395848,653373525,432397066,-519792914,129717785,g8,685598433,676639575],p [bF,d,B,q,c,b,o,e,g,i,bd,t,b3,z,es,bu,wj] [3,h0,fF,1621297159,4053815638,807731633,864794132,dW,fs,iE,q8,1273415698,-262187544,634261821,172954822,fP,2135108756],p [bF,d,h,b,e,g,f,I,bd,w,t,dd,b3,et,r,M,Mf] [2,gS,5164131888,2688352306,dM,50054502,tb,2318332404,1171597404,4297164174,1869599720,1363196986,-2534794390,508636997,gN,h3,2509931986],p [bF,d,q,c,U,e,g,f,b3,z,et,r,M,yU,b8,b5,Mb] [1,fC,253201367,1772573279,hv,dL,eA,jj,qH,1941008871,-86480748,g9,g8,ik,1664926590,tH,qH],p [bF,d,q,c,U,e,g,f,w,b3,et,r,M,b8,b5,Mc,Mh] [1,fC,253201367,1772573279,hv,dL,eA,jj,212017601,-299114952,182647561,g9,g8,1664926590,tH,299114952,1076513236],p [bF,d,q,c,h,b,o,e,g,bp,w,b3,et,r,M,di,oo] [5,hO,j9,2498891144,287472938,xp,ik,h1,hj,BB,qc,ll,tL,hB,gO,h7,Bi],p [bF,d,c,b,o,e,g,f,w,t,b3,et,r,M,cw,gE,b5] [5,hO,3764897979,xp,ik,h1,hj,h7,qc,j9,ll,tL,hB,gO,-1553479773,ll,BB],p [bF,d,c,b,e,g,f,w,dd,b3,cq,N,bA,hV,b8,b5,qO] [1,fC,236797544,758377451,dL,eA,jj,391185981,Db,-388699142,107868823,g9,g8,851431271,110130022,tH,641900509],p [bF,d,q,c,h,b,o,e,g,bp,w,b3,cq,N,bA,di,oo] [5,hO,j9,2498891144,287472938,xp,ik,h1,hj,BB,qc,ll,tL,hB,gO,h7,Bi],p [bF,d,c,b,o,e,g,f,w,t,b3,cq,N,bA,cw,gE,b5] [5,hO,3764897979,xp,ik,h1,hj,h7,qc,j9,ll,tL,hB,gO,-1553479773,ll,BB],p [bF,d,B,j,h,U,e,bd,t,bG,ba,z,bw,bE,e1,hW,MI] [3,h0,fF,8361712189,25323383928,hK,dW,912896070,2056867500,179162435,6837100032,441987169,1010259774,fP,fs,7619019990,847408014],p [bF,d,B,j,h,U,e,bY,bd,t,bG,ba,z,bw,bE,hW,MJ] [3,h0,fF,1646066504,8630207511,hK,dW,fs,q8,430096185,62368597,3233175888,909162521,409605750,fP,2113024770,iE],p [bF,d,B,h,U,e,bY,t,b3,dH,z,bw,bE,e1,dj,b5,Uu] [4,Dx,AT,8947543288,76083332,ca,62770964,15607249648,249461164,4150328576,18645085844,4569339555,zp,37338040,6044325864,2019539216,14897976940],p [bF,d,B,q,c,U,e,b3,z,MK,bE,e1,b8,dj,b5,ML,MI] [4,Dx,AT,2905180064,7090293116,76083332,ca,500545020,2545939252,806884057,zp,zm,6659706360,1391829576,3651584280,8615588356,1129877352],p [bF,d,B,q,c,U,e,bY,b3,z,MK,bE,b8,dj,b5,ML,MJ] [4,Dx,AT,3305616080,3986913992,76083332,ca,zm,zm,1745067220,506557045,zp,6659706360,2192701608,1048750176,4210792180,672084720],p [bF,d,B,br,U,e,bY,bp,bG,b3,z,bw,bE,e1,b8,IY,Ux] [1,fC,g9,177318177,hv,dL,15692741,504884804,487805495,1525781776,1486553875,211211330,g8,9334510,1487608413,803372153,1276871475],p [bF,d,B,q,U,e,bY,bp,t,b3,dH,z,bw,bE,e1,b8,IZ] [1,fC,g9,1489797694,hv,dL,15692741,504884804,177318177,62365291,292683297,1681676073,211211330,g8,9334510,1487608413,766182619],p [bF,d,B,j,h,bB,U,e,i,w,bG,ba,bw,bE,A,hW,UB] [3,h0,fF,4753776014,4333999638,2985524985,hK,dW,897344856,2822063071,995174995,2332194852,259442244,fP,393281316,6508555110,fs]]
@[reducible] def c22:List FQ.C:=[p [bF,d,B,U,e,i,t,b3,z,bw,bE,A,hX,e2,dj,b8,Mi] [31,4061927582,1630936877,589645823,310000,9272563512,154323901,44849730277,101672041947,15800925938,786668741,4063906932,31729707527,1312002275,24034789051,51458400389,1848159769],p [bF,d,B,q,c,U,e,i,b3,z,bw,bE,A,hX,dj,b8,Mm] [1,fC,g9,851431271,1772573279,hv,dL,299114952,Db,1163610587,86480748,g8,131093772,Db,986929046,1664926590,eA],p [bF,d,B,c,U,e,f,t,b3,z,bw,bE,e2,dj,cw,gE,b5] [2,gS,gN,8307547734,jw,dM,tb,5813545718,2555886608,5884197822,423234006,h3,eA,5307142984,-2483692538,2305614098,1196459808],p [bF,d,B,c,U,e,i,b3,z,bw,bE,A,eu,b8,ws,fS,yM] [18,2358538596,946995606,14870148580,342374994,180000,5384069136,7081550520,21114922494,3809106054,456775398,2359687896,12133494170,26180743838,11092331022,15921428952,225245259],p [bF,d,B,c,U,e,i,bG,b3,z,bw,bE,A,eu,b8,dj,yN] [18,2358538596,946995606,6512994310,342374994,180000,5384069136,9920112414,27507884652,22287141102,3809106054,456775398,2359687896,2408751524,36882335324,1758327912,225245259],p [bF,d,B,q,c,U,e,i,t,bG,b3,z,bw,bE,A,h9,ha] [3,h0,fF,2661778510,186347163,hK,dW,897344856,4994779770,2849811877,7880972214,5521333829,1010259774,fP,393281316,1043872182,fs],p [bF,d,B,c,U,e,bY,W,bd,t,bG,b3,ba,z,bn,cU,e1] [27,3537807894,1420493409,12641963454,513562491,270000,423704007,1216438779,4138483643,21568037876,13047738110,36688593544,4507514408,31613966829,685163097,5702705910,252031770],p [bF,d,B,c,h,U,e,i,bG,b3,ba,z,bn,cU,A,hX,e2] [6,786179532,315665202,3694071266,4619232940,114124998,gz,1794689712,45245554,2451007948,3652198120,7038307498,152258466,1269702018,yt,1564453756,fs],p [bF,d,B,c,U,e,i,W,t,b3,ba,dH,z,bn,cU,A,hY] [6,786179532,315665202,2192436206,114124998,gz,1146281616,1296816192,1627272452,-750817530,2141776489,1555667185,7038307498,152258466,1269702018,138154536,fs],p [bF,d,B,q,c,U,e,i,t,bG,b3,z,bn,cU,A,h9,ha] [3,h0,fF,2661778510,186347163,hK,dW,897344856,4994779770,2849811877,7880972214,5521333829,fP,1010259774,393281316,1043872182,fs],p [bF,B,q,c,h,b,o,e,g,i,bd,dd,b3,bx,bo,M,oq] [5,hB,3401115591,363782388,724452178,4193031063,17917716,h1,hj,h7,436979240,2135108756,ll,-3868264087,-655149610,gO,tL],p [bF,B,q,c,h,b,o,e,g,i,bd,dd,b3,bx,bo,M,os] [5,hB,3401115591,363782388,724452178,4193031063,17917716,h1,hj,h7,436979240,2135108756,ll,-3868264087,-655149610,gO,tL],p [bF,B,q,h,U,e,bY,i,bd,t,bG,b3,ba,bx,bo,M,d0] [3,fF,1171299856,178108431,hK,dW,fs,iE,q8,430096185,766710187,2113024770,1120151118,1924755935,-393089766,fP,409605750],p [bF,B,q,c,h,b,o,e,g,i,bd,dd,b3,bJ,bK,M,ot] [15,789163005,10203346773,1091347164,2173356534,12579093189,53753148,150000,375408765,2520317700,1310937720,6405326268,-7716263988,-10949642651,hO,380646165,1932328488],p [bF,q,c,e,g,f,i,bd,bG,dd,b3,ba,bJ,bK,M,fw,r] [84,35554129104,74858783268,840000,2102289084,2091997620,12021781500,8735916312,13486339290,798874986,30924226572,31980604326,33007253804,3668837816,2131618524,-6864945339,4419312828],p [bF,B,q,h,U,e,bY,i,bd,t,bG,b3,ba,bJ,bK,M,ou] [3,fF,1171299856,178108431,hK,dW,fs,iE,q8,430096185,766710187,2113024770,1120151118,2055785857,fC,fP,409605750],p [bF,B,q,c,h,b,e,g,i,bd,V,bG,dd,b3,ba,dw,M] [3,fF,1546883017,1742630964,348666270,980706477,dW,fs,iE,q8,133281701,268394428,518884488,24111252,751430136,259808065,fP],p [bI,d,c,b,y,g,f,I,bm,J,D,ei,fv,e,N,ck,bB] [2,xZ,1179657553,6533240,Bl,ep,jA,Dc,1089735183,Dc,1280354708,14040,-1116241070,zs,89098766,13676136,xT],p [bI,d,c,b,g,f,I,bm,J,D,ei,fv,e,N,ck,w,b2] [2,xZ,1179657553,6533240,ep,jA,Dc,1089735183,Dc,1280354708,14040,-1116241070,zs,89098766,13676136,Bl,xT],p [bI,d,l,B,j,c,b,y,f,I,b1,J,x,b9,be,yQ,yR] [4,cH,cL,cJ,1798175156,7862057228,cY,cN,dG,dO,762534260,dO,82056819,cM,cP,dk,eK],p [bI,d,l,j,c,b,o,y,g,d1,l9,r,be,iV,b8,b5,di] [12,dm,d8,5121390752,13616356416,hA,eK,d5,fl,da,-640184365,d7,cZ,eU,qN,yw,hC],p [bI,d,l,c,hb,b,y,g,f,d3,d1,r,be,iV,b8,b5,Mo] [4,cH,cL,4538785472,eK,cY,cN,dk,dG,3,cM,cJ,cP,ya,yh,dO,2560709416],p [bI,d,l,c,hb,b,y,g,f,d1,l9,r,be,iV,b8,b5,qT] [4,cH,cL,7099494888,28080,cY,cN,dk,dG,cM,-640177351,cJ,cP,ya,yh,dO,2560709416],p [bI,d,l,j,h,b,o,y,g,f,b1,d3,d1,r,be,b5,qU] [4,cH,cL,4339559828,5539222944,2773001540,2759935060,cN,dk,dG,1180282212,tT,cM,cJ,cP,dO,5719067684],p [bI,d,l,c,b,y,g,f,d3,d1,r,be,cw,Ms,b5,gl,ol] [4,cH,cL,7099522968,cY,cN,dk,dG,tT,cM,cJ,cP,yh,2759935060,dO,ya,5719067684],p [bI,d,l,c,b,y,g,f,ei,d3,d1,r,be,cw,b5,gl,Mu] [4,cH,cL,4538785472,cY,cN,dk,dG,eK,tT,cM,cJ,cP,-1399808108,dO,ya,dO],p [bI,d,l,B,j,c,b,g,i,cv,b1,ei,dA,d3,d1,w,b2] [4,cH,cL,cJ,1626956948,5472537940,cY,dk,dG,1166780288,3892885092,1393957208,dO,tT,cM,cN,cP],p [bI,d,l,B,j,c,b,y,g,i,cv,b1,ei,dA,d1,wv,Mv] [4,cH,cL,cJ,1626956948,5472537940,cY,cN,dk,dG,1166780288,3892885092,1393957208,dO,cM,tT,cP],p [bR,d,l,q,h,bc,bB,b,y,bY,cS,J,D,x,b0,eP,M] [4,cc,ch,418726296,4874491072,767054573,262384540,cp,bO,iJ,1175743991,247709332,5687127368,Jq,cf,lT,ci],p [bR,d,l,q,h,bc,bB,b,bY,cS,J,D,x,b0,eP,w,bA] [4,cc,ch,418726296,4874491072,767054573,262384540,cp,iJ,1175743991,247709332,5687127368,Jq,cf,lT,bO,ci],p [bR,d,l,h,bc,b,y,cS,J,D,gG,ce,x,b0,dx,eP,M] [12,d6,cE,11847856100,2295914919,dC,bC,AL,2322684036,14094017506,lv,1393057358,Jd,cC,iJ,wP,cz],p [bR,d,l,h,bc,b,cS,J,D,gG,ce,x,b0,dx,eP,w,bA] [12,d6,cE,11847856100,2295914919,dC,AL,2322684036,14094017506,lv,1393057358,Jd,cC,iJ,wP,bC,cz]]
@[reducible] def c23:List FQ.C:=[p [bR,d,l,j,c,b,y,bg,f,I,b1,J,x,b0,dx,eQ,M] [12,d6,cE,B8,DW,dC,bC,zQ,eX,xG,Ib,hP,Jl,cC,ej,A5,cz],p [bR,d,l,j,c,b,bg,f,I,b1,J,x,b0,dx,eQ,w,bA] [12,d6,cE,B8,DW,dC,zQ,eX,xG,Ib,hP,Jl,cC,ej,A5,bC,cz],p [bR,d,l,q,c,h,b,y,bg,i,J,D,x,b0,A,gc,M] [4,cc,ch,A0,o7,yb,cp,bO,ds,y0,hh,yc,ey,cf,xE,dD,ci],p [bR,d,l,q,c,h,b,bg,i,J,D,x,b0,A,gc,w,bA] [4,cc,ch,A0,o7,yb,cp,ds,y0,hh,yc,ey,cf,xE,dD,bO,ci],p [bR,d,l,q,c,bc,b,y,bg,i,D,ce,x,b0,A,M,ov] [4,cc,ch,872959500,o7,hh,cp,bO,ds,ig,4023235044,1669141124,ey,cf,hn,ci,dD],p [bR,d,l,c,h,bc,b,y,bg,i,D,x,b0,A,M,oG,qV] [4,cc,ch,o7,184418968,lC,cp,bO,ds,ig,xJ,ey,cf,hn,ci,611762656,dD],p [bR,d,l,c,h,bc,b,y,i,D,x,b0,A,fy,M,oG,iT] [4,cc,ch,zK,184418968,2714402176,cp,bO,ig,xJ,ey,cf,hn,jp,ci,743173626,jp],p [bR,d,l,c,h,bc,b,y,bg,i,D,x,b0,A,M,oG,ow] [12,d6,cE,2078739756,553256904,hP,dC,bC,zv,iB,10769401944,oI,cC,fq,cz,1309644088,jp],p [bR,d,l,c,h,bc,b,y,bg,i,D,x,b0,A,M,oG,ox] [12,d6,cE,2078739756,2655832424,hP,dC,bC,ds,iB,11820689704,oI,cC,fq,cz,258356328,13141097],p [bR,d,l,q,c,b,y,i,J,D,ce,x,b0,A,M,lj,ov] [4,cc,ch,872959500,zK,cp,bO,y0,hh,2885764508,2806611660,ey,cf,xE,ci,ds,dD],p [bR,d,l,q,c,h,b,y,f,I,J,D,x,b0,M,lj,qV] [4,cc,ch,1576995640,zK,4561935560,cp,bO,eG,hh,lC,xJ,ey,cf,ci,ds,dD],p [bR,d,l,q,c,h,b,y,f,I,J,D,x,b0,fy,M,iT] [4,cc,ch,1971228550,zK,yb,cp,bO,eG,lC,2714402176,xJ,ey,cf,jp,ci,jp],p [bR,d,l,q,c,h,b,y,f,I,J,D,x,b0,M,lj,ow] [12,d6,cE,5256630800,3130027516,13685806680,dC,bC,eX,xG,hP,10769401944,oI,cC,cz,zv,jp],p [bR,d,l,c,h,bc,b,y,i,bm,D,x,b0,A,M,lj,ox] [12,d6,cE,2346027308,2655832424,6307918560,dC,bC,4730890920,258356328,11820689704,oI,cC,4259123628,cz,ds,13141097],p [bR,d,l,j,c,h,b,bg,f,I,J,D,x,b0,fy,w,bA] [4,cc,ch,tZ,1744201012,2459360040,cp,lv,eG,gx,gx,1487225128,ey,cf,dD,bO,ci],p [bR,d,l,h,bB,b,y,cV,i,bm,D,x,b0,A,gd,gf,M] [4,cc,ch,1235962728,128000,cp,bO,707315224,1273630402,692785252,4115572528,ey,cf,1116374638,tZ,dD,ci],p [bR,d,l,h,bB,b,cV,i,bm,D,x,b0,A,gd,gf,w,bA] [4,cc,ch,1235962728,128000,cp,707315224,1273630402,692785252,4115572528,ey,cf,1116374638,tZ,dD,bO,ci],p [bR,d,l,q,c,h,bc,b,y,bg,i,D,x,b0,A,M,ov] [4,cc,ch,2542100624,o7,3338282248,hh,cp,bO,ds,ig,yc,ey,cf,hn,ci,dD],p [bR,d,l,c,h,bc,b,y,bg,i,bm,D,x,b0,A,M,qV] [4,cc,ch,81150596,184418968,1576995640,cp,bO,ds,1314141700,611762656,xJ,ey,cf,1156885936,ci,dD],p [bR,d,l,c,h,bc,b,y,i,D,ce,x,b0,A,f2,M,iT] [44,1657063144,2526113436,9198977412,6551441120,24076341256,4715068248,4400,17820253308,41749223364,1943734804,-9731973339,1272315572,16090439904,fg,673093520,420515104],p [bR,d,l,c,h,bc,b,y,bg,i,bm,D,x,b0,A,M,ow] [12,d6,cE,769095668,553256904,5256630800,dC,bC,zv,4205247040,1309644088,10769401944,oI,cC,3733479748,cz,jp],p [bR,d,l,c,h,bc,b,y,bg,i,bm,D,x,b0,A,M,ox] [12,d6,cE,1820383428,2655832424,6307918560,dC,bC,ds,4730890920,258356328,11820689704,oI,cC,4259123628,cz,13141097],p [bR,d,l,j,c,b,bg,f,I,b1,J,x,b0,dx,f2,w,bA] [e9,11298157800,17223500700,53962860890,JJ,32148192600,JI,11794182300,85310290200,JE,JA,-64815987695,8674878900,307675196,3480816306,dW,4589274000],p [bR,d,l,c,h,bc,b,y,i,D,ce,x,b0,A,gg,M,iT] [20,iK,hi,3464566260,3623036180,10943791480,2143212840,g6,8100115140,19299473910,1277748730,-4423624245,hL,7313836320,78846582,hE,183975358],p [bR,d,l,j,c,b,bg,f,I,b1,J,D,x,b0,gg,w,bA] [4,cc,ch,1145186340,2438704252,cp,3679507160,eG,hh,1745791000,lC,435937368,ey,cf,dD,bO,ci],p [bR,d,l,q,h,bc,bB,b,y,bY,cS,J,D,bv,df,eP,bu] [4,cc,ch,418726296,4874491072,767054573,262384540,cp,bO,iJ,1175743991,247709332,5687127368,Jq,cf,lT,ci],p [bR,d,l,h,bc,b,y,cS,J,D,gG,ce,bv,df,dx,eP,bu] [12,d6,cE,11847856100,2295914919,dC,bC,AL,2322684036,14094017506,lv,1393057358,Jd,cC,iJ,wP,cz],p [bR,d,l,j,c,b,y,bg,f,I,b1,J,bv,df,dx,eQ,bu] [12,d6,cE,B8,DW,dC,bC,zQ,eX,xG,Ib,hP,Jl,cC,ej,A5,cz],p [bR,d,l,q,c,h,b,y,bg,i,J,D,bv,df,A,gc,bu] [4,cc,ch,A0,o7,yb,cp,bO,ds,y0,hh,yc,ey,cf,xE,dD,ci],p [bR,d,l,j,c,h,b,y,bg,f,I,J,D,bv,df,fy,bu] [4,cc,ch,tZ,1744201012,2459360040,cp,bO,lv,eG,gx,gx,1487225128,ey,cf,dD,ci],p [bR,d,l,h,bB,b,y,cV,i,bm,D,bv,df,A,gd,gf,bu] [4,cc,ch,1235962728,128000,cp,bO,707315224,1273630402,692785252,4115572528,ey,cf,1116374638,tZ,dD,ci],p [bR,d,l,j,c,b,y,bg,f,I,b1,J,bv,df,dx,f2,bu] [e9,11298157800,17223500700,53962860890,JJ,32148192600,dW,JI,11794182300,85310290200,JE,JA,-64815987695,8674878900,307675196,3480816306,4589274000]]
@[reducible] def c24:List FQ.C:=[p [bR,d,l,j,c,b,y,bg,f,I,b1,J,D,bv,df,gg,bu] [4,cc,ch,1145186340,2438704252,cp,bO,3679507160,eG,hh,1745791000,lC,435937368,ey,cf,dD,ci],p [bR,d,l,q,h,bc,bB,b,y,bY,bd,cS,D,bV,dg,eP,bu] [12,d6,cE,513050892,13632635888,3044291715,291734956,dC,bC,197444505,495418664,3527231973,17061382104,2651550147,cC,wP,cz],p [bR,d,l,q,h,bc,bB,b,y,bd,cS,D,bV,dg,dx,eP,bu] [12,d6,cE,2224236602,17844785328,1464735675,28475616,dC,bC,1548456024,AL,18640938144,2914809487,cC,iJ,wP,cz],p [bR,d,l,j,c,b,y,bg,f,I,b1,J,bV,dg,dx,eQ,bu] [12,d6,cE,B8,DW,dC,bC,zQ,eX,xG,Ib,hP,5609346973,cC,ej,A5,cz],p [bR,d,l,q,c,h,b,y,bg,i,J,D,bV,dg,A,gc,bu] [4,cc,ch,A0,o7,yb,cp,bO,ds,y0,hh,yc,qM,cf,xE,dD,ci],p [bR,d,l,j,c,h,b,y,bg,f,I,J,D,bV,dg,fy,bu] [4,cc,ch,tZ,1744201012,2459360040,cp,bO,lv,eG,gx,gx,1487225128,qM,cf,dD,ci],p [bR,d,l,c,h,bc,b,y,cV,i,D,bV,dg,A,gd,gf,bu] [4,cc,ch,o7,1235706728,64000,cp,bO,1400228476,ig,4115444528,qM,cf,hn,788465820,dD,ci],p [bR,d,l,j,c,b,y,bg,f,I,b1,J,bV,dg,dx,f2,bu] [e9,11298157800,17223500700,53962860890,JJ,32148192600,dW,JI,11794182300,85310290200,JE,JA,64815987695,8674878900,307675196,3480816306,4589274000],p [bR,d,l,j,c,b,y,bg,f,I,b1,J,D,bV,dg,gg,bu] [4,cc,ch,1145186340,2438704252,cp,bO,3679507160,eG,hh,1745791000,lC,435937368,qM,cf,dD,ci],p [bh,r,q,c,b,o,e,g,bp,i,V,w,t,dR,cu,ww,b2] [12,cE,tM,wR,jx,ir,bC,fm,w9,eX,d6,17989158160,j4,cC,gr,848971931,cz],p [bh,r,q,c,b,o,e,g,bp,i,V,w,t,x,bn,cu,b2] [12,cE,tM,wR,jx,ir,bC,fm,w9,eX,d6,17989158160,j4,fH,cC,gr,cz],p [bh,r,q,c,b,o,e,g,bp,i,t,x,bn,cu,bP,bo,b2] [12,cE,tM,wR,jx,ir,bC,fm,w9,eX,j4,fH,cC,gr,17989158160,Jh,cz],p [bh,r,q,c,b,o,e,g,bp,i,t,x,bn,cu,bJ,bK,b2] [12,cE,tM,wR,jx,ir,bC,fm,w9,eX,j4,fH,cC,gr,-17838516056,cc,cz],p [bh,r,q,c,b,o,e,g,bp,i,t,x,bn,cu,e3,dw,b2] [12,cE,tM,wR,jx,ir,bC,fm,w9,eX,j4,fH,cC,gr,17537231848,d6,cz],p [bh,q,c,b,o,e,g,bp,i,V,w,t,cB,gp,i6,N,b2] [12,tM,24264142996,jx,ir,bC,fm,w9,eX,d6,5730507104,j4,gr,848971931,cC,cE,cz],p [bh,d,q,c,bc,b,o,e,g,f,cS,t,b7,z,gj,cx,iZ] [6,hy,qd,9702036956,3699290986,ii,ia,cD,fg,io,2430034542,o3,fH,3490035132,gV,ht,hT],p [bh,d,r,q,c,b,o,e,g,f,t,z,es,bu,be,wj,b5] [12,d6,cE,18762700456,24264142996,jx,ir,bC,fm,eX,j4,6980070264,fH,cC,cz,gr,9720138168],p [bh,d,r,q,c,b,o,e,g,W,z,es,bu,be,gC,di,MT] [12,d6,cE,17335544832,13432647564,jx,ir,bC,fm,j4,6980070264,fH,cC,cz,1111357264,eX,gr],p [bh,d,r,c,b,o,e,g,f,z,cq,bA,bX,hV,b5,qO,b8] [12,d6,cE,13432647564,jx,ir,bC,fm,eX,6980070264,fH,cC,cz,29594195888,9720138168,17335544832,j4],p [bh,d,r,q,c,b,e,g,f,t,z,cq,bA,bX,b5,h8,wm] [4,cc,ch,4561891560,14011244404,cp,bO,ej,eG,yi,2326690088,-359080969,cf,ci,gx,5778558944,ir],p [bh,d,r,q,h,b,o,e,g,f,t,z,cq,bA,bX,b5,wn] [4,cc,ch,4126738604,6213711900,3317922040,2889279472,bO,ej,eG,1651776340,2326690088,1085558767,cf,ci,gx,6129325528],p [bS,d,l,h,bc,b,y,bY,cS,bm,J,D,gG,x,b0,eP,M] [12,eo,ee,11964093772,3667149649,e4,bC,oY,3395508923,54888208,665307932,15776904348,784718508,Jb,e5,fb,ec],p [bS,d,l,h,bc,b,bY,cS,bm,J,D,gG,x,b0,eP,w,bA] [12,eo,ee,11964093772,3667149649,e4,oY,3395508923,54888208,665307932,15776904348,784718508,Jb,e5,fb,bC,ec],p [bS,d,l,h,bc,b,y,cS,J,D,gG,ce,x,b0,dx,eP,M] [12,eo,ee,11811425384,2119924929,e4,bC,AF,2212532652,14153345434,jh,1623558914,Je,e5,65611201,fb,ec],p [bS,d,l,h,bc,b,cS,J,D,gG,ce,x,b0,dx,eP,w,bA] [12,eo,ee,11811425384,2119924929,e4,AF,2212532652,14153345434,jh,1623558914,Je,e5,65611201,fb,bC,ec],p [bS,d,l,j,c,b,y,bg,f,I,b1,J,x,b0,dx,eQ,M] [12,eo,ee,AQ,I7,e4,bC,zU,ql,BJ,Ii,qr,Jm,e5,i9,A8,ec],p [bS,d,l,j,c,b,bg,f,I,b1,J,x,b0,dx,eQ,w,bA] [12,eo,ee,AQ,I7,e4,zU,ql,BJ,Ii,qr,Jm,e5,i9,A8,bC,ec],p [bS,d,l,q,c,h,b,y,bg,i,J,D,x,b0,A,gc,M] [1,dp,dt,BP,oV,x1,du,d4,lo,A3,lI,x4,g0,dv,95146491,dh,dq],p [bS,d,l,q,c,h,b,bg,i,J,D,x,b0,A,gc,w,bA] [1,dp,dt,BP,oV,x1,du,lo,A3,lI,x4,g0,dv,95146491,dh,d4,dq],p [bS,d,l,q,c,bc,b,y,bg,i,D,ce,x,b0,A,M,ov] [2,jK,ln,435110653,334397468,510680008,oW,200,xy,h6,2005369719,888303079,zh,ly,I0,oh,gw],p [bS,d,l,c,h,bc,b,y,bg,i,D,x,b0,A,M,oG,qV] [1,dp,dt,oV,102276619,o0,du,d4,lo,qj,922818759,g0,dv,qh,dq,124319594,dh],p [bS,d,l,c,h,bc,b,y,i,D,x,b0,A,fy,M,oG,iT] [2,jK,ln,596406288,204553238,1296706468,oW,200,h6,1845637518,zh,ly,I0,dh,oh,314141393,dh]]
@[reducible] def c25:List FQ.C:=[p [bS,d,l,c,h,bc,b,y,bg,i,D,x,b0,A,M,oG,ow] [6,ez,dY,1003192404,613659714,3104092944,tz,cD,o1,B2,5536912554,J6,e0,AS,dF,483908744,dh],p [bS,d,l,q,c,h,bc,b,y,bg,i,D,x,b0,A,M,ox] [12,eo,ee,80217792,2006384808,3323389988,qr,e4,bC,o1,xY,12121860388,Jc,e5,fp,ec,dh],p [bS,d,l,q,c,b,y,i,J,D,ce,x,b0,A,M,lj,ov] [2,jK,ln,435110653,596406288,oW,200,268677636,510680008,1494689711,x1,zh,ly,190292982,oh,xy,gw],p [bS,d,l,c,h,b,y,f,I,J,D,ce,x,b0,M,lj,Vs] [1,dp,dt,822220784,350915807,du,d4,hJ,h6,h6,267780709,131020410,g0,dv,dq,gy,dh],p [bS,d,l,q,c,h,b,y,f,I,J,D,x,b0,fy,M,iT] [2,jK,ln,982565075,596406288,2797966174,oW,200,78384654,1034697648,1296706468,1845637518,zh,ly,dh,oh,dh],p [bS,d,l,q,c,h,b,y,f,I,J,D,x,b0,M,lj,ow] [6,ez,dY,2620184200,1527210044,6821845602,tz,cD,eW,1532040024,3104092944,5536912554,J6,e0,dF,o1,dh],p [bS,d,l,q,c,h,bc,b,y,i,D,x,b0,A,M,lj,ox] [12,eo,ee,80217792,2530402448,3323389988,qr,e4,bC,xY,12121860388,Jc,e5,fp,ec,o1,dh],p [bS,d,l,j,c,h,b,bg,f,I,J,D,x,b0,fy,w,bA] [1,dp,dt,rL,429207554,612956627,du,gy,hJ,h6,h6,398801119,g0,dv,dh,d4,dq],p [bS,d,l,h,bB,b,y,cV,i,bm,D,x,b0,A,gd,gf,M] [1,dp,dt,364349439,32000,du,d4,153627475,306095455,167166734,1053855169,g0,dv,266903128,rL,dh,dq],p [bS,d,l,h,bB,b,cV,i,bm,D,x,b0,A,gd,gf,w,bA] [1,dp,dt,364349439,32000,du,153627475,306095455,167166734,1053855169,g0,dv,266903128,rL,dh,d4,dq],p [bS,d,l,q,c,h,bc,b,y,bg,i,D,x,b0,A,M,ov] [1,dp,dt,661706866,oV,888303079,lI,du,d4,lo,qj,x4,g0,dv,qh,dq,dh],p [bS,d,l,c,h,bc,b,y,bg,i,bm,D,x,b0,A,M,qV] [1,dp,dt,42879140,102276619,393029230,du,d4,lo,327519025,124319594,922818759,g0,dv,288326698,dq,dh],p [bS,d,l,c,h,bc,b,y,i,D,ce,x,b0,A,f2,M,iT] [11,370690760,634713761,2232199304,1632998907,5690837064,926101561,1100,4286467042,10404984398,794057231,-2490583876,94291989,3855351445,xO,484816013,i9],p [bS,d,l,c,h,bc,b,y,bg,i,bm,D,x,b0,A,M,ow] [6,ez,dY,519283660,613659714,2620184200,tz,cD,o1,2096118560,483908744,5536912554,J6,e0,1860964598,dF,dh],p [bS,d,l,c,h,bc,b,y,bg,i,D,ce,x,b0,A,M,ox] [12,eo,ee,2006384808,3162954404,qr,e4,bC,o1,xY,12041642596,80217792,Jc,e5,fp,ec,dh],p [bS,d,l,j,c,b,bg,f,I,b1,J,x,b0,dx,f2,w,bA] [e9,10109748000,17310375300,45217273505,JN,25257315300,JM,11757698100,76602001200,JF,Jz,-66672849590,2571599700,250433042,3554482737,dW,13222254900],p [bS,d,l,c,h,bc,b,y,i,D,ce,x,b0,A,gg,M,iT] [10,336991600,577012510,1671987340,1806100740,5173488240,841910510,1000,ix,9619854865,918376825,-2264167160,85719990,3504864950,xO,440741830,91703087],p [bS,d,l,j,c,b,bg,f,I,b1,J,D,x,b0,gg,w,bA] [1,dp,dt,285429602,602277387,du,917030870,hJ,lI,435078653,o0,136792299,g0,dv,dh,d4,dq],p [bS,d,l,h,bc,b,y,bY,cS,bm,J,D,gG,bv,df,eP,bu] [12,eo,ee,11964093772,3667149649,e4,bC,oY,3395508923,54888208,665307932,15776904348,784718508,Jb,e5,fb,ec],p [bS,d,l,h,bc,b,y,cS,J,D,gG,ce,bv,df,dx,eP,bu] [12,eo,ee,11811425384,2119924929,e4,bC,AF,2212532652,14153345434,jh,1623558914,Je,e5,65611201,fb,ec],p [bS,d,l,j,c,b,y,bg,f,I,b1,J,bv,df,dx,eQ,bu] [12,eo,ee,AQ,I7,e4,bC,zU,ql,BJ,Ii,qr,Jm,e5,i9,A8,ec],p [bS,d,l,q,c,h,b,y,bg,i,J,D,bv,df,A,gc,bu] [1,dp,dt,BP,oV,x1,du,d4,lo,A3,lI,x4,g0,dv,95146491,dh,dq],p [bS,d,l,j,c,h,b,y,bg,f,I,J,D,bv,df,fy,bu] [1,dp,dt,rL,429207554,612956627,du,d4,gy,hJ,h6,h6,398801119,g0,dv,dh,dq],p [bS,d,l,h,bB,b,y,cV,i,bm,D,bv,df,A,gd,gf,bu] [1,dp,dt,364349439,32000,du,d4,153627475,306095455,167166734,1053855169,g0,dv,266903128,rL,dh,dq],p [bS,d,l,j,c,b,y,bg,f,I,b1,J,bv,df,dx,f2,bu] [e9,10109748000,17310375300,45217273505,JN,25257315300,dW,JM,11757698100,76602001200,JF,Jz,-66672849590,2571599700,250433042,3554482737,13222254900],p [bS,d,l,j,c,b,y,bg,f,I,b1,J,D,bv,df,gg,bu] [1,dp,dt,285429602,602277387,du,d4,917030870,hJ,lI,435078653,o0,136792299,g0,dv,dh,dq],p [bS,d,l,q,h,bc,bB,b,y,bY,bd,cS,D,bV,dg,eP,bu] [12,eo,ee,849240876,14197594492,2763020565,359475956,e4,bC,oY,425242552,3450397131,17346341364,Bo,e5,fb,ec],p [bS,d,l,q,h,bc,bB,b,y,bd,cS,D,bV,dg,dx,eP,bu] [12,eo,ee,2555132102,18396711356,1188351741,97031152,e4,bC,1475021768,AF,18921010188,2976829492,e5,65611201,fb,ec],p [bS,d,l,j,c,b,y,bg,f,I,b1,J,bV,dg,dx,eQ,bu] [12,eo,ee,AQ,I7,e4,bC,zU,ql,BJ,Ii,qr,5747465689,e5,i9,A8,ec],p [bS,d,l,q,c,h,b,y,bg,i,J,D,bV,dg,A,gc,bu] [1,dp,dt,BP,oV,x1,du,d4,lo,A3,lI,x4,B0,dv,95146491,dh,dq],p [bS,d,l,j,c,h,b,y,bg,f,I,J,D,bV,dg,fy,bu] [1,dp,dt,rL,429207554,612956627,du,d4,gy,hJ,h6,h6,398801119,B0,dv,dh,dq],p [bS,d,l,c,h,bc,b,y,cV,i,D,bV,dg,A,gd,gf,bu] [1,dp,dt,oV,364285439,16000,du,d4,320826209,qj,1053823169,B0,dv,qh,196506615,dh,dq]]
@[reducible] def c26:List FQ.C:=[p [bS,d,l,j,c,b,y,bg,f,I,b1,J,bV,dg,dx,f2,bu] [e9,10109748000,17310375300,45217273505,JN,25257315300,dW,JM,11757698100,76602001200,JF,Jz,66672849590,2571599700,250433042,3554482737,13222254900],p [bS,d,l,j,c,b,y,bg,f,I,b1,J,D,bV,dg,gg,bu] [1,dp,dt,285429602,602277387,du,d4,917030870,hJ,lI,435078653,o0,136792299,B0,dv,dh,dq],p [bk,r,q,c,b,o,e,g,bp,i,V,w,t,dR,cu,ww,b2] [6,dY,gW,hM,jl,hk,cD,ff,fp,eW,ez,8763373910,fL,e0,jH,65959879,dF],p [bk,r,q,c,b,o,e,g,bp,i,V,w,t,x,bn,cu,b2] [6,dY,gW,hM,jl,hk,cD,ff,fp,eW,ez,8763373910,fL,jS,e0,jH,dF],p [bk,r,q,c,b,o,e,g,bp,i,t,x,bn,cu,bP,bo,b2] [6,dY,gW,hM,jl,hk,cD,ff,fp,eW,fL,jS,e0,jH,8763373910,-202194960,dF],p [bk,r,q,c,b,o,e,g,bp,i,t,x,bn,cu,bJ,bK,b2] [6,dY,gW,hM,jl,hk,cD,ff,fp,eW,fL,jS,e0,jH,-8695975590,jK,dF],p [bk,r,q,c,b,o,e,g,bp,i,t,x,bn,cu,e3,dw,b2] [6,dY,gW,hM,jl,hk,cD,ff,fp,eW,fL,jS,e0,jH,yv,ez,dF],p [bk,q,c,b,o,e,g,bp,i,V,w,t,cB,gp,i6,N,b2] [6,gW,11836268798,jl,hk,cD,ff,fp,eW,ez,2765608168,fL,jH,65959879,e0,dY,dF],p [bk,d,q,c,bc,b,o,e,g,f,cS,t,b7,z,gj,cx,iZ] [3,r9,1733626805,4749097933,1829846405,Ih,DG,e9,ob,fb,zH,2586842941,jS,1717176267,jk,lJ,lp],p [bk,d,r,q,c,b,o,e,g,f,t,z,es,bu,be,wj,b5] [6,ez,dY,9465019352,11836268798,jl,hk,cD,ff,eW,fL,BX,jS,e0,dF,jH,xY],p [bk,d,r,q,c,b,o,e,g,W,z,es,bu,be,gC,di,MT] [6,ez,dY,8640939492,6662582916,jl,hk,cD,ff,fL,BX,jS,e0,dF,497540018,eW,jH],p [bk,d,r,c,b,o,e,g,f,z,cq,bA,bX,hV,b5,qO,b8] [6,ez,dY,6662582916,jl,hk,cD,ff,eW,BX,jS,e0,dF,14638705234,xY,8640939492,fL],p [bk,d,r,q,c,b,e,g,f,t,z,cq,bA,bX,b5,h8,wm] [1,dp,dt,1136963266,3514601324,du,d4,gw,hJ,1743360899,572392089,-95412306,dv,dq,h6,1440167583,660809939],p [bk,d,r,q,h,b,o,e,g,f,t,z,cq,bA,bX,b5,wn] [4,rr,rU,4204582530,6103940866,3217099370,2880335166,bO,i9,Am,1556043798,2289568356,1058518359,te,rG,3117430576,jH]]
@[reducible] def c27:List FQ.C:=[p [bW,d,q,c,h,bB,b,o,g,f,bd,w,b7,e,r,hd,eS,f8] [30,13457250,Dh,Ai,63482524,97291388,71244330,59981400,7568400,55109190,70449640,175398696,64151736,16146720,10658790,qk,7057950,qk],p [bW,d,q,c,h,bB,b,o,g,f,bd,w,b7,he,gK,N,eO,f8] [30,13457250,Dh,Ai,63482524,97291388,71244330,59981400,7568400,55109190,70449640,175398696,64151736,qk,16146720,10658790,7057950,qk],p [bW,d,q,c,h,bB,b,o,g,f,bd,w,b7,wc,gK,jX,cx,f8] [30,13457250,Dh,Ai,63482524,97291388,71244330,59981400,7568400,55109190,70449640,175398696,64151736,qk,16146720,10658790,7057950,qk],p [bW,q,c,h,bB,b,o,g,f,bd,V,b7,r,Is,yF,bP,yG,f8] [30,Dh,Ai,63482524,97291388,71244330,59981400,7568400,55109190,70449640,13457250,64151736,6044103,16146720,4614687,188855946,7057950,qk],p [bQ,d,j,c,h,bB,b,o,g,f,bd,w,b7,e,r,hd,eS,f8] [60,25915560,Df,BH,zW,AK,Aa,zI,15137100,zD,A6,352290732,zX,31642980,21702720,qJ,14103300,qJ],p [bQ,d,j,c,h,bB,b,o,g,f,bd,w,b7,he,gK,N,eO,f8] [60,25915560,Df,BH,zW,AK,Aa,zI,15137100,zD,A6,352290732,zX,qJ,31642980,21702720,14103300,qJ],p [bQ,d,j,c,h,bB,b,o,g,f,bd,w,b7,wc,gK,jX,cx,f8] [60,25915560,Df,BH,zW,AK,Aa,zI,15137100,zD,A6,352290732,zX,qJ,31642980,21702720,14103300,qJ],p [bQ,j,c,h,bB,b,o,g,f,bd,V,b7,r,Is,yF,bP,yG,f8] [60,Df,BH,zW,AK,Aa,zI,15137100,zD,A6,25915560,zX,11793381,31642980,9909339,378206292,14103300,qJ],p [bL,d,j,c,h,bB,b,o,g,f,bd,w,b7,e,r,hd,eS,f8] [15,tK,rP,tW,t9,ty,35555115,30018645,lS,qa,th,88210161,32020956,oc,qo,oZ,lO,oZ],p [bL,d,j,c,h,bB,b,o,g,f,bd,w,b7,he,gK,N,eO,f8] [15,tK,rP,tW,t9,ty,35555115,30018645,lS,qa,th,88210161,32020956,oZ,oc,qo,lO,oZ],p [bL,d,j,c,h,bB,b,o,g,f,bd,w,b7,wc,gK,jX,cx,f8] [15,tK,rP,tW,t9,ty,35555115,30018645,lS,qa,th,88210161,32020956,oZ,oc,qo,lO,oZ],p [bL,j,c,h,bB,b,o,g,f,bd,V,b7,r,Is,yF,bP,yG,f8] [15,rP,tW,t9,ty,35555115,30018645,lS,qa,th,tK,32020956,2921343,oc,2523522,94582851,lO,oZ],p [bL,j,c,h,b,g,i,bd,NC,ND,dd,b3,bJ,bK,M,fw,e,r] [15,145935819,14290476,13244224,129615672,lS,qa,16813165,5053202,5053202,62039601,-83905968,-92458621,xs,lO,16010478,oc,qo],p [f1,d,l,B,j,h,U,y,f,Md,I,Me,b1,J,D,x,b9,fy] [2,dP,dU,dS,315391090,1231940768,eB,dX,jt,751031340,rl,751031340,60124370,rl,1052718382,r5,dZ,gR],p [f1,d,l,B,q,h,bc,U,y,bg,Md,i,Me,D,x,b9,A,ov] [2,dP,dU,dS,1555155856,2279377450,AM,eB,dX,60124370,xj,o5,xj,3055468622,r5,dZ,lK,gR],p [cj,r,bb,q,c,h,bl,b,o,e,g,f,b6,V,w,fB,i1,ev] [5,tG,q9,qy,Bd,wW,x9,2067749804,rQ,qC,oN,qI,yC,qD,78206824284,266885117,oO,xx],p [cj,r,bb,c,U,e,bM,i,W,b6,V,w,t,cB,db,dB,i7,be] [2,dU,dS,4895240288,eB,dX,iD,jt,379532322,iD,dP,30122196492,2901271156,899180276,99170634,2154231014,273126295,dZ],p [cj,r,bb,c,U,e,bM,i,W,b6,V,w,t,cB,db,dB,bw,cy] [2,dU,dS,4895240288,eB,dX,iD,jt,379532322,iD,dP,30122196492,2901271156,899180276,99170634,2154231014,273126295,dZ],p [cj,d,q,c,U,e,g,i,W,w,t,bD,b7,N,f3,hd,l3,dy] [3,xV,BF,1509288649,50981463,xU,tU,y2,oe,3983808008,zA,J2,qG,xI,xa,ro,yq,ro],p [cj,d,q,c,U,e,g,i,W,w,t,bD,b7,he,cr,ck,l5,dy] [3,xV,BF,1509288649,50981463,xU,tU,y2,oe,3983808008,zA,J2,qG,ro,xI,xa,yq,ro],p [cj,d,q,c,U,e,g,i,W,w,t,bD,b7,wc,cr,gi,dQ,dy] [3,xV,BF,1509288649,50981463,xU,tU,y2,oe,3983808008,zA,J2,qG,ro,xI,xa,yq,ro],p [cj,q,c,bc,b,o,e,g,i,cS,V,t,b7,yT,NE,bP,NF,dy] [6,4477102364,7515146317,2805390323,Io,zt,hS,jf,zn,oe,oi,3778992934,515473244,hQ,hF,90767619720,hq,774642768],p [cj,d,bb,h,bl,b,o,e,g,f,b6,w,t,hU,b4,bv,N,IN] [6,oi,hF,24790584434,3765372955,6230157050,6332119976,hS,jf,zn,rl,7597046306,w4,9372143213,-4963998889,2647093639,hQ,hq],p [cj,d,r,bb,c,h,b,e,g,i,b6,w,dI,b4,es,b2,wh,wi] [2,dP,dU,dS,120117266,305678240,1695997830,dX,iD,jt,176579530,1306160708,864992736,-1041572266,259507585,dZ,3617024502,3597498640],p [cj,d,r,bb,q,c,h,b,o,e,g,bp,w,b4,es,b2,di,gH] [5,qD,tG,q9,qy,Bd,283695051,2067749804,rQ,qC,oN,2996564835,xD,-2574641872,643887497,oO,qI,xx],p [cj,d,h,bl,b,o,e,g,f,b6,w,t,b4,et,N,f3,bN,Mf] [6,oi,24790584434,13137516168,6230157050,6332119976,hS,jf,zn,rl,26341332732,w4,-14336142102,2647093639,hQ,hF,hq,18744286426],p [cj,d,q,c,U,e,g,f,I,b6,b4,z,et,N,f3,bN,yU,NG] [2,dP,2752031766,3546100568,eB,dX,iD,jt,8793990768,3330872234,Ak,3883795708,-172988783,dU,dS,dZ,4305437818,4884278176],p [cj,d,c,b,o,e,g,f,w,t,b4,et,N,f3,bN,b5,NH,Mh] [16,240000000320,47183917000,885779800,1157680936,240000000000,400550048,2675549376,4530817816,22016254128,-5373344204,2776817437,18728528,840577904,402135872,9589007472,5373344204,14327548932],p [cj,d,q,c,h,b,o,e,g,bp,w,b4,et,N,f3,bN,di,gH] [5,qD,qy,Bd,283695051,2067749804,rQ,qC,oN,2996564835,xD,-2574641872,643887497,tG,q9,oO,qI,xx],p [cj,d,r,c,b,e,g,f,w,dI,b4,cq,ck,bX,hV,b5,qO,b8] [4,60000000080,4682132,946552652,3038836600,60000000000,100137512,668887344,1552844236,Ak,-1553405942,430725405,210144476,100533968,7901315400,2397251868,7057469474,448120700],p [cj,d,r,h,b,o,e,g,bp,w,t,b4,cq,ck,bX,di,gH,op] [24,360000000480,28092792,94367834000,24920628200,25328479904,360000000000,600825072,14383511208,30388185224,33024381192,-19855995556,1216231343,1260866856,603203808,4013324064,19855995556,37488572852],p [cj,d,r,q,c,U,e,g,W,w,b4,cq,ck,bX,gC,di,gH,qP] [8,Jv,9364264,11008127064,14184402272,135950568,Ju,AO,13323488936,1686568440,-2397251868,1460763777,420288952,201067936,8528985200,1337774688,2397251868,8610875636]]
@[reducible] def c28:List FQ.C:=[p [cj,d,r,bb,q,c,U,e,b6,t,bH,b4,ba,z,bw,fA,eR,dz] [42,630000000840,49162386,2206516998,47679725296,65461242564,713740482,630000000000,4885568618,45520473824,30150312654,90822588724,4885568618,77360587136,14147203203,1055606664,201252972,850190904],p [cj,d,r,bb,h,br,bl,U,e,i,b4,ba,z,bw,fA,A,ew,hW] [2,dP,dU,dS,7605878914,191624876,381844286,eB,dX,o5,-131500506,2686281568,513982812,Di,dZ,lK,gR,2752031766],p [cj,d,r,bb,U,e,i,t,b4,z,bw,fA,A,fT,ew,dj,Mi,b8] [62,930000001240,72573046,3257239378,1053616902,930000000000,18578701977,47502806020,117787270451,259661039446,42846443613,1558276504,8210948145,80303479111,3748379134,42493300385,5944626832,55754233234],p [cj,d,r,bb,q,c,U,e,i,t,b4,z,bw,fA,A,fT,dj,Mm] [2,dP,dU,dS,619785466,6876972802,eB,dX,o5,3330872234,qG,2330389766,172988783,dZ,lK,qG,1975328905,iD],p [cj,d,r,bb,c,bl,U,e,i,bH,b4,z,bw,fA,A,eu,fU,b8] [2,dP,dU,dS,2015240169,98625407,eB,dX,o5,1134812603,3055468622,2348670656,Di,dZ,lK,961823083,gR,4793382877],p [cj,d,r,bb,q,c,U,e,i,t,bH,b4,z,bw,fA,A,fV,fW] [6,oi,hQ,hF,12068608708,367393968,wK,hS,AA,9992616702,5703064270,15766409028,11051512448,2021029029,hq,oe,2093815122,jf],p [cj,d,r,bb,q,c,U,e,bM,b6,t,bH,b4,ba,z,cy,cU,eR] [6,oi,hQ,hF,5929709872,3616191252,wK,hS,94465656,1012823894,5684222480,2984668338,8314349836,823892582,7020977792,hq,1265303781,55740612],p [cj,d,r,bb,q,c,h,U,e,i,b4,ba,z,cy,cU,A,fT,ew] [2,dP,dU,dS,2216532130,1261218682,1602879806,eB,dX,o5,785843416,1233438010,2348670656,dZ,Di,lK,535499636,gR],p [cj,d,r,bb,c,U,e,i,t,b4,ba,dH,z,cy,cU,A,eu,fU] [2,dP,dU,dS,2522897828,eB,dX,o5,1424347570,-250343780,715344412,518093598,2348670656,dZ,Di,lK,454165424,gR],p [cj,d,r,bb,q,c,U,e,i,t,bH,b4,z,cy,cU,A,fV,fW] [6,oi,hQ,hF,12068608708,367393968,wK,hS,AA,9992616702,5703064270,15766409028,11051512448,hq,2021029029,oe,2093815122,jf],p [cj,r,bb,q,c,h,b,o,e,g,f,i,b6,b4,ba,bx,bo,bN] [6,hQ,hF,w4,5050916548,5490444298,Io,zt,hS,jf,749087499,254243517,1029130256,J0,2575549988,-89727309160,-90000000120,hq],p [cj,r,bb,q,c,h,b,o,e,g,f,i,b6,b4,ba,bJ,bK,bN] [6,hQ,hF,w4,5050916548,5490444298,Io,zt,hS,jf,749087499,254243517,1029130256,J0,2575549988,-59727309120,dP,hq],p [cj,r,bb,q,c,h,b,o,e,g,f,i,b6,V,b4,ba,dw,bN] [6,hQ,hF,w4,5050916548,5490444298,Io,zt,hS,jf,749087499,254243517,1029130256,272690960,J0,2575549988,89727309160,hq],p [bT,d,l,B,q,h,br,bc,U,y,bM,b6,J,D,x,b9,eR,be] [18,qB,qK,qL,zP,Dj,Bp,Dm,q1,qs,tY,AG,BK,BL,Jn,oX,gX,qq],p [bT,d,l,B,q,h,br,bc,U,bM,b6,J,D,x,b9,eR,w,b2] [18,qB,qK,qL,zP,Dj,Bp,Dm,q1,tY,AG,BK,BL,Jn,oX,gX,qs,qq],p [bT,d,l,B,j,c,U,y,cb,f,i,cm,b1,J,x,b9,fX,be] [6,fk,em,en,Du,B1,qA,el,o4,D0,DV,dr,DA,AY,Ja,er,o4,ek],p [bT,d,l,B,j,c,U,cb,f,i,cm,b1,J,x,b9,fX,w,b2] [6,fk,em,en,Du,B1,qA,o4,D0,DV,dr,DA,AY,Ja,er,o4,el,ek],p [bT,d,l,B,q,c,h,U,y,cb,f,i,J,D,x,b9,l7,be] [2,cG,cQ,cR,DN,I6,Bk,dc,cO,q5,DM,zN,yo,Bb,j1,cK,dN,cF],p [bT,d,l,B,q,c,h,U,cb,f,i,J,D,x,b9,l7,w,b2] [2,cG,cQ,cR,DN,I6,Bk,dc,q5,DM,zN,yo,Bb,j1,cK,dN,cO,cF],p [bT,d,l,B,j,c,h,U,y,cb,f,I,J,D,x,b9,i2,be] [2,cG,cQ,cR,lR,zM,zG,dc,cO,gb,eg,dT,dT,Do,j1,cK,dN,cF],p [bT,d,l,B,j,c,h,U,cb,f,I,J,D,x,b9,i2,w,b2] [2,cG,cQ,cR,lR,zM,zG,dc,gb,eg,dT,dT,Do,j1,cK,dN,cO,cF],p [bT,d,l,B,h,bl,U,y,f,cV,i,bm,D,x,b9,f4,l8,be] [2,cG,cQ,cR,As,28080,dc,cO,B6,zZ,Dp,I5,Ax,j1,cK,lR,dN,cF],p [bT,d,l,B,h,bl,U,f,cV,i,bm,D,x,b9,f4,l8,w,b2] [2,cG,cQ,cR,As,28080,dc,B6,zZ,Dp,I5,Ax,j1,cK,lR,dN,cO,cF],p [bT,d,l,B,c,U,y,cb,f,I,bm,J,x,b9,f5,be,IO,IP] [118,46768139234,5567292156,575369888,48582173510,13863785544,409651532054,16535469740,43209176398,149514741192,57775622784,96856082680,-25157339775,1140450766,345509860,4038173934,740354604,81779493832],p [bT,d,l,B,U,y,cb,i,b1,x,b9,A,f5,be,yW,qS,b8,NN] [174,68963188362,8209396908,848426784,20443209192,604062428622,312105102776,75183517668,211760519102,-69607865375,1681681638,11468291454,4852334882,5954595462,205483713264,5410580488,73882843378,76081687784],p [bT,d,l,B,j,c,U,y,cb,i,x,b9,A,f5,be,IO,b8,NO] [150,DK,I1,I3,194833110890,16126328130,Az,Dw,160885322040,64813377300,Jf,Ab,9886458150,Ad,Dv,Bc,246244278000,46304371800],p [bT,d,l,B,j,c,U,y,cb,f,I,b1,J,x,b9,f5,be,yP] [2,cG,cQ,cR,541031614,1298784830,dc,cO,1974293920,eg,yo,813690544,zR,-613178593,cK,dN,cF,496164352],p [bT,d,l,B,j,c,U,cb,f,I,cm,b1,J,x,b9,f5,w,b2] [150,DK,I1,I3,34995522090,Jt,Az,Js,48972946926,37728815928,Bc,75911721360,85166278320,Jf,Ab,Ad,Dw,Dv],p [bT,d,l,B,j,c,U,y,cb,f,I,cm,b1,J,x,b9,i3,be] [20,Id,Iq,97520320,DB,Aj,B3,DY,Ay,I4,I8,215906,Ie,zO,Ji,AJ,Ba,DX],p [bT,d,l,B,j,c,U,cb,f,I,cm,b1,J,x,b9,i3,w,b2] [20,Id,Iq,97520320,DB,Aj,B3,Ay,I4,I8,215906,Ie,zO,Ji,AJ,Ba,DY,DX],p [bT,d,l,B,q,h,br,bc,U,y,bM,b6,J,D,bv,bE,eR,b2] [18,qB,qK,qL,zP,Dj,Bp,Dm,q1,qs,tY,AG,BK,BL,Jn,oX,gX,qq],p [bT,d,l,B,j,c,U,y,cb,f,i,cm,b1,J,bv,bE,fX,b2] [6,fk,em,en,Du,B1,qA,el,o4,D0,DV,dr,DA,AY,Ja,er,o4,ek]]
@[reducible] def c29:List FQ.C:=[p [bT,d,l,B,q,c,h,U,y,cb,f,i,J,D,bv,bE,l7,b2] [2,cG,cQ,cR,DN,I6,Bk,dc,cO,q5,DM,zN,yo,Bb,j1,cK,dN,cF],p [bT,d,l,B,j,c,h,U,y,cb,f,I,J,D,bv,bE,i2,b2] [2,cG,cQ,cR,lR,zM,zG,dc,cO,gb,eg,dT,dT,Do,j1,cK,dN,cF],p [bT,d,l,B,h,bl,U,y,f,cV,i,bm,D,bv,bE,f4,l8,b2] [2,cG,cQ,cR,As,28080,dc,cO,B6,zZ,Dp,I5,Ax,j1,cK,lR,dN,cF],p [bT,d,l,B,j,c,U,y,cb,f,I,cm,b1,J,bv,bE,f5,b2] [150,DK,I1,I3,34995522090,Jt,Az,Dw,Js,48972946926,37728815928,Bc,75911721360,85166278320,Jf,Ab,Ad,Dv],p [bT,d,l,B,j,c,U,y,cb,f,I,cm,b1,J,bv,bE,i3,b2] [20,Id,Iq,97520320,DB,Aj,B3,DY,Ay,I4,I8,215906,Ie,zO,Ji,AJ,Ba,DX],p [bT,d,l,B,q,h,br,bc,U,y,bM,b6,J,D,bV,bn,eR,b2] [18,qB,qK,qL,zP,Dj,Bp,Dm,q1,qs,tY,AG,BK,BL,5999024837,oX,gX,qq],p [bT,d,l,B,j,c,U,y,cb,f,i,cm,b1,J,bV,bn,fX,b2] [6,fk,em,en,Du,B1,qA,el,o4,D0,DV,dr,DA,AY,2699403061,er,o4,ek],p [bT,d,l,B,q,c,h,U,y,cb,f,i,J,D,bV,bn,l7,b2] [2,cG,cQ,cR,DN,I6,Bk,dc,cO,q5,DM,zN,yo,Bb,489137505,cK,dN,cF],p [bT,d,l,B,j,c,h,U,y,cb,f,I,J,D,bV,bn,i2,b2] [2,cG,cQ,cR,lR,zM,zG,dc,cO,gb,eg,dT,dT,Do,489137505,cK,dN,cF],p [bT,d,l,B,h,bl,U,y,f,cV,i,bm,D,bV,bn,f4,l8,b2] [2,cG,cQ,cR,As,28080,dc,cO,B6,zZ,Dp,I5,Ax,489137505,cK,lR,dN,cF],p [bT,d,l,B,j,c,U,y,cb,f,I,cm,b1,J,bV,bn,f5,b2] [150,DK,I1,I3,34995522090,Jt,Az,Dw,Js,48972946926,37728815928,Bc,75911721360,85166278320,35444901995,Ab,Ad,Dv],p [bT,d,l,B,j,c,U,y,cb,f,I,cm,b1,J,bV,bn,i3,b2] [20,Id,Iq,97520320,DB,Aj,B3,DY,Ay,I4,I8,215906,Ie,zO,4890295520,AJ,Ba,DX],p [bT,d,l,j,c,b,o,y,f,bM,d3,d1,r,be,b8,b5,la,f4] [3,gq,g4,3995312142,1009960839,411274334,763743458,g3,fa,fO,1368884252,fJ,g5,g2,1869911728,q7,6342376990,3208206506],p [bT,d,l,j,c,b,o,y,f,d3,d1,r,be,b8,b5,la,f4,i2] [3,gq,g4,3884258109,2194537191,263202290,615671414,g3,fa,1368884252,fJ,g5,g2,2462199904,q7,7526953342,3208206506,37018011],p [bT,d,l,j,c,b,o,y,f,d3,d1,r,be,b8,b5,la,f4,f5] [2,cG,cQ,2589505406,1216238054,257730440,492709856,cO,eg,1056548433,cK,cR,cF,1312417616,dT,5429280128,1727493104,dN],p [bT,d,l,j,c,b,o,y,f,d3,d1,r,be,b8,b5,la,f4,i3] [3,gq,g4,3884258109,1454176971,509989030,862458154,g3,fa,1615670992,fJ,g5,g2,1475052944,q7,8020526822,2714633026,37018011],p [bT,d,l,j,c,U,y,g,cv,d3,d1,r,be,iV,b8,gC,gH,eR] [18,qB,qK,14353570347,631260174,q1,qs,tY,30831772452,1343090420,oX,qL,qq,8231621332,29549313360,18938356510,1830897305,gX],p [bq,r,bb,q,c,b,o,e,g,i,W,V,w,t,i1,cu,ww,bi] [6,em,en,BC,7189951370,qb,fu,el,gs,gv,od,fk,9895378288,Dt,er,jI,408741317,ek],p [bq,r,q,c,b,o,e,g,i,W,V,w,t,x,cy,cu,ck,bi] [6,em,BC,7189951370,qb,fu,el,gs,gv,od,fk,9895378288,Dt,zf,er,jI,en,ek],p [bq,r,bb,q,c,b,o,e,g,bp,i,t,x,cy,cu,bP,bo,bi] [6,em,en,2227149860,7980868022,qb,fu,el,gs,od,gv,5911546768,zf,er,jI,9895378288,-2378040978,ek],p [bq,r,bb,q,c,b,o,e,g,bp,i,t,x,cy,cu,bJ,bK,bi] [6,em,en,2227149860,7980868022,qb,fu,el,gs,od,gv,5911546768,zf,er,jI,-9102697962,cG,ek],p [bq,r,bb,q,c,b,o,e,g,i,W,t,x,cy,cu,e3,dw,bi] [6,em,en,BC,7189951370,qb,fu,el,gs,gv,od,Dt,zf,er,jI,7517337310,fk,ek],p [bq,d,r,h,b,o,e,g,f,t,x,cy,ck,bi,Mw,z,b5,NX] [8,3170721304,377443536,86353269596,15404337404,16344255068,27772985224,197429392,2929435688,34109277484,-4070910739,77318696,39008128,273774504,23257681980,6429220312,6913426912,45094540852],p [bq,d,r,q,c,U,e,g,f,t,x,cy,ck,bi,Mw,z,b5,NY] [2,cG,cQ,1157998564,6779149554,dc,cO,dr,eg,qe,3788257,cK,cR,cF,dT,1607305078,dT,fu],p [bq,bb,q,c,b,o,e,g,i,W,V,w,t,cB,gp,fz,N,bi] [6,en,BC,13359577642,qb,fu,el,gs,gv,od,fk,3725752016,Dt,jI,408741317,er,em,ek],p [bq,d,q,h,b,o,e,g,bp,i,t,b7,z,cr,gi,dQ,gm,U3] [1,lV,1187200791,1240532943,124861057,242350765,jv,dN,rq,gX,169248647,435877439,803652539,jD,jE,jW,ju,hs],p [bq,d,q,c,bc,o,e,g,f,i,cv,t,bD,z,gj,oy,dQ,lc] [1,lV,184779750,2544827609,981668072,ri,jv,dN,3994739,362184722,ls,1171669688,-109913194,803652539,jD,jE,jW,ju],p [bq,d,r,q,c,U,e,g,f,t,z,cq,ck,bX,fZ,b5,h8,wm] [2,cG,cQ,2142554652,6779149554,dc,cO,dr,eg,qe,1607305078,-242350765,cR,cK,cF,dT,2712912816,fu],p [bq,d,r,q,h,b,o,e,g,f,t,z,cq,ck,bX,fZ,b5,wn] [2,cG,cQ,2374401582,2481065886,1121476992,1356456408,cO,dr,eg,338497294,1607305078,435877439,cR,cK,cF,dT,3084813136],p [bj,r,j,c,h,b,o,e,g,f,I,b6,V,w,fB,dR,ev,li] [4,cn,4436028916,2193674124,2090189212,1675269124,rB,ca,eF,fQ,gZ,2274235516,bZ,2529177184,161981057,co,2274235516,cg],p [bj,r,j,c,h,bl,b,o,e,g,f,b6,V,w,fB,dR,ev,b2] [12,d9,e7,gA,hz,gZ,qm,lY,cX,dn,dE,dV,eL,Ia,969988707,cW,qx,cT],p [bj,r,j,c,h,bl,b,o,e,g,f,b6,V,w,x,bn,ev,b2] [12,d9,e7,gA,hz,gZ,qm,lY,cX,dn,dE,dV,eL,Ia,oP,cW,qx,cT]]
@[reducible] def c30:List FQ.C:=[p [bj,r,j,c,h,bl,b,o,e,g,f,b6,x,bn,ev,bP,bo,b2] [12,d9,e7,gA,hz,gZ,qm,lY,cX,dn,dE,dV,oP,cW,qx,Ia,Jg,cT],p [bj,r,j,c,h,bl,b,o,e,g,f,b6,x,bn,ev,bJ,bK,b2] [12,d9,e7,gA,hz,gZ,qm,lY,cX,dn,dE,dV,oP,cW,qx,zi,bZ,cT],p [bj,r,j,c,h,bl,b,o,e,g,f,b6,x,bn,ev,e3,dw,b2] [12,d9,e7,gA,hz,gZ,qm,lY,cX,dn,dE,dV,oP,cW,qx,ym,eL,cT],p [bj,r,j,c,b,e,f,bM,I,W,b6,V,cB,db,dB,i6,bV,b2] [4,cn,3834817980,3955506948,cA,ca,fQ,eF,3968235088,6588739872,eF,bZ,2019293848,500659288,Da,co,690929379,cg],p [bj,r,j,c,b,e,f,bM,I,W,b6,V,cB,db,dB,i7,b9,b2] [4,cn,3834817980,3955506948,cA,ca,fQ,eF,3968235088,6588739872,eF,bZ,2019293848,500659288,Da,575116803,co,cg],p [bj,r,j,c,b,e,f,bM,I,W,b6,V,cB,db,dB,bw,bn,b2] [4,cn,3834817980,3955506948,cA,ca,fQ,eF,3968235088,6588739872,eF,bZ,2019293848,500659288,Da,575116803,co,cg],p [bj,d,j,c,b,o,e,g,I,i,W,w,b7,N,hd,eS,dy,be] [6,ij,qv,oK,j7,j6,gz,hr,t7,jb,lX,If,fG,iv,gT,iI,gT,ip],p [bj,d,j,c,b,o,e,g,I,i,W,w,b7,N,eS,dy,hd,be] [6,ij,qv,oK,j7,j6,gz,hr,t7,jb,lX,If,fG,iv,iI,gT,gT,ip],p [bj,d,j,c,b,o,e,g,I,i,W,w,b7,he,cr,eO,dy,bX] [6,ij,qv,oK,j7,j6,gz,hr,t7,jb,lX,If,fG,gT,iv,iI,gT,ip],p [bj,d,j,c,b,o,e,g,I,i,W,w,b7,cr,eO,dy,he,bX] [6,ij,qv,oK,j7,j6,gz,hr,t7,jb,lX,If,fG,iv,iI,gT,gT,ip],p [bj,d,j,c,b,o,e,g,I,i,W,b7,z,cr,cx,dy,oC,bX] [6,ij,qv,oK,j7,j6,gz,hr,t7,jb,lX,fG,BO,iv,iI,gT,gT,ip],p [bj,d,j,c,b,o,e,g,f,b7,z,gj,cx,dy,iZ,cw,b5,oC] [6,ij,qv,oK,j7,j6,gz,hr,jb,fG,BO,iv,iI,gT,ip,lX,4383239592,gT],p [bj,d,j,h,b,e,g,f,i,b6,w,dI,hU,b4,bv,N,om,b2] [16,490381856,10671507628,3841281502,14341047352,160000,402206592,1033425749,2382296299,2308015438,10193689700,7072608036,1418407050,-9380623474,2040249990,826392496,154416768,645394048],p [bj,d,r,j,c,h,b,e,g,f,i,b6,w,dI,b4,es,bu,be] [4,bZ,cn,Bu,DF,Dk,BR,ca,eF,D7,Dn,DS,2406581720,rB,wG,xS,co,cg],p [bj,d,j,c,h,b,e,g,f,i,b6,w,dI,b4,et,N,M,ct] [4,bZ,Bu,DF,Dk,BR,ca,eF,D7,Dn,DS,2406581720,rB,wG,xS,cn,co,cg],p [bj,d,r,j,c,b,o,e,g,bp,w,b4,cq,bA,bX,b8,di,gH] [4,bZ,cn,4436028916,2193674124,1675269124,rB,ca,eF,dV,2406581720,wG,xS,co,cg,184046304,fQ,2274235516],p [bj,d,r,c,b,e,f,bM,t,b4,z,cq,bA,bX,cw,oF,b5,h8] [4,bZ,cn,9762619160,cA,ca,fQ,eF,5807112212,Da,9764525656,-575116803,co,cg,882179308,3710766524,dV,10142589480],p [bj,d,j,br,b,e,bM,W,b6,bH,b4,ba,z,bs,N,b9,eR,bN] [12,eL,I2,BA,je,cX,Ao,AD,AC,Dz,Ae,BV,15080792760,-2863924425,d9,cW,A9,cT]]
@[reducible] def c31:List FQ.C:=[p [bj,d,h,br,b,e,i,b4,z,bs,N,b9,A,fT,r0,ew,bN,IF] [60,1838931960,602038204716,610318053056,734367300,600000,21916197960,336373407420,704875154520,-132345470385,3098971860,579062880,9107240280,117578615180,92059524460,12673526778,2420227680,23838778836],p [bj,d,bl,b,e,i,bH,b4,z,bs,N,b9,A,r0,ew,bN,b8,oB] [4,bZ,1873520736,cA,ca,eV,775232468,2785333132,tt,g1,cn,co,fr,1830398224,dl,cg,4858893296,1025470424],p [bj,d,j,bl,b,e,i,bH,b4,z,bs,N,b9,A,bN,IG,b8,yO] [4,bZ,3080769496,eV,cA,ca,eV,1355259420,jo,1930248424,-374013507,cn,co,fr,cg,eF,6689291520,3006829776],p [bj,d,j,c,b,e,f,b4,ba,z,bs,N,b9,ew,bN,cw,oF,b5] [4,bZ,4436028916,An,cA,ca,fQ,zS,3380863160,tt,g1,cn,co,dl,cg,-6834161120,732109956,dV],p [bj,d,j,c,b,e,i,bH,b4,z,bs,N,b9,A,fU,b8,bN,IH] [12,eL,13217179552,2544150936,je,cX,4383239592,6124006076,16863743508,15657130648,-2630315241,d9,cW,1821448056,hr,23084424000,cT,2733380304],p [bj,d,j,h,b,e,i,t,bH,b4,z,bs,N,b9,A,fV,fW,bN] [4,bZ,Ag,BM,cA,ca,eV,DZ,De,zw,7293002984,-1379529987,cn,co,fr,lB,eF,cg],p [bj,d,r,j,br,b,e,bM,W,b6,bH,b4,ba,z,bw,bE,eR,b2] [12,eL,d9,I2,BA,je,cX,Ao,AD,AC,Dz,Ae,BV,15080792760,2863924425,cW,A9,cT],p [bj,d,r,j,h,bl,b,e,i,b4,ba,z,bw,bE,A,r0,ew,b2] [4,bZ,cn,1275708380,2093680316,jP,cA,ca,eV,zS,1800702892,tt,iP,co,fr,An,dl,cg],p [bj,d,r,j,c,bl,b,e,i,bH,b4,z,bw,bE,A,fU,b8,b2] [4,bZ,cn,4253872056,392486928,ts,cA,ca,eV,2193189820,tF,tt,iP,co,fr,dl,7694808000,cg],p [bj,d,r,j,h,b,e,i,t,bH,b4,z,bw,bE,A,fV,fW,b2] [4,bZ,cn,Ag,BM,cA,ca,eV,DZ,De,zw,7293002984,1379529987,co,fr,lB,eF,cg],p [bj,d,r,j,br,b,e,bM,W,b6,bH,b4,ba,z,bn,cU,eR,b2] [12,eL,d9,I2,BA,je,cX,Ao,AD,AC,Dz,Ae,BV,15080792760,cW,2863924425,A9,cT],p [bj,d,r,j,h,bl,b,e,i,b4,ba,z,bn,cU,A,r0,ew,b2] [4,bZ,cn,1275708380,2093680316,jP,cA,ca,eV,zS,1800702892,tt,co,iP,fr,An,dl,cg],p [bj,d,r,j,c,bl,b,e,i,bH,b4,z,bn,cU,A,fU,b8,b2] [4,bZ,cn,4253872056,392486928,ts,cA,ca,eV,2193189820,tF,tt,co,iP,fr,dl,7694808000,cg],p [bj,d,r,j,h,b,e,i,t,bH,b4,z,bn,cU,A,fV,fW,b2] [4,bZ,cn,Ag,BM,cA,ca,eV,DZ,De,zw,7293002984,co,1379529987,fr,lB,eF,cg],p [bj,r,j,c,h,b,e,g,f,i,b6,dI,b4,bx,bo,M,ct,oq] [4,cn,Bu,DF,Dk,BR,ca,eF,D7,Dn,DS,rB,wG,-2529177184,wE,co,cg,xS],p [bj,j,c,h,b,e,g,f,i,b6,dI,b4,bx,bo,M,ct,os,N] [4,Bu,DF,Dk,BR,ca,eF,D7,Dn,DS,rB,wG,-2529177184,wE,co,cg,xS,cn],p [bj,r,j,br,b,e,bM,W,b6,bH,b4,ba,bx,bo,M,ct,d0,eR] [12,d9,I2,BA,je,cX,Ao,AD,AC,Dz,Ae,BV,14713006368,Jg,cW,cT,2863924425,A9],p [bj,r,j,h,bl,b,e,i,b4,ba,bx,bo,M,ct,d0,A,r0,ew] [4,cn,1275708380,2093680316,jP,cA,ca,eV,zS,1800702892,4489030240,wE,co,cg,iP,fr,An,dl],p [bj,r,j,c,b,e,i,W,b4,ba,dH,bx,bo,M,ct,d0,A,fU] [4,cn,4709435440,jP,cA,ca,1173555836,575048056,-502758240,1779939986,868813218,4489030240,wE,co,cg,iP,319625324,dl],p [bj,r,j,h,b,e,i,t,bH,b4,bx,bo,M,ct,d0,A,fV,fW] [4,cn,Ag,BM,cA,ca,eV,DZ,De,zw,7170407520,wE,co,cg,1379529987,fr,lB,eF],p [bj,r,j,c,h,b,e,g,f,i,b6,dI,b4,bJ,bK,M,ct,ot] [12,d9,8429152836,1702088460,1391633724,9904741284,cX,dn,1094210898,1467580638,1943772636,lY,Jo,zi,bZ,cW,cT,oP],p [bj,c,b,o,e,g,b4,bJ,bK,M,ct,fw,N,wB,b8,b5,MC,di] [60,72829372104,11820950112,11086582812,600000,x7,5810727504,42523840048,612977320,579062880,2420227680,-66911199,3098971860,66540433740,55993041552,43832395920,5810727504,12808957680],p [bj,j,c,b,e,g,f,b4,bJ,bK,M,ct,fw,N,b8,b5,MC,Ub] [12,e7,21217824108,je,cX,dn,dE,7814095188,21808667384,bZ,cW,cT,-1122040521,d9,20067874560,iO,7814095188,24394669560],p [bj,c,b,o,e,g,f,b4,bJ,bK,M,ct,fw,N,b8,b5,MG,r0] [30,13125534243,2583453369,2216269719,300000,754137360,6404478840,-3748679622,7953833276,306488660,289531440,1210113840,-1696966443,1549485930,24669499089,21916197960,20383788057,16635108435],p [bj,j,c,b,o,e,g,f,b4,bJ,bK,M,ct,fw,N,b8,b5,MG] [12,e7,gA,qm,lY,cX,dn,dE,Jo,zi,bZ,cW,cT,oP,d9,552138912,iO,qx],p [bj,j,c,b,o,e,g,bp,b4,bJ,bK,M,ct,fw,N,b8,di,gH] [12,e7,gA,qm,lY,cX,dn,iO,Jo,zi,bZ,cW,cT,oP,d9,552138912,dE,qx],p [bj,c,b,e,f,bM,t,b4,bJ,bK,M,ct,fw,N,cw,oF,b5,Un] [12,29287857480,je,cX,dE,dn,17421336636,11433954516,29048386040,bZ,cW,cT,-1725350409,d9,2646537924,11132299572,iO,30427768440],p [bj,r,j,b,e,f,bM,i,b6,t,bH,b4,ba,bJ,bK,M,ct,ou] [12,d9,11282500440,je,cX,1141197282,dn,1420594254,1975096892,1240875620,2964806984,7220979004,4212975512,8763207080,bZ,cW,cT,1725350409],p [bj,r,j,c,b,e,g,f,i,b6,bH,dI,b4,ba,e3,dw,M,ct] [14,723093434,11651402698,7901820946,5407541468,140000,351930768,1624487812,1364268980,2499673696,1256603959,2618094549,-1347956368,2610117107,225715980,429084124,135114672,564719792],p [bF,d,q,c,h,bB,U,e,g,f,bd,w,bD,b7,r,hd,eS,f8] [5,hO,j9,B9,wX,x8,yy,h1,hj,h7,yB,qc,ze,ik,hB,qt,gO,qt],p [bF,d,q,c,h,bB,U,e,g,f,bd,w,bD,b7,he,N,eO,f8] [5,hO,j9,B9,wX,x8,yy,h1,hj,h7,yB,qc,ze,ik,qt,hB,gO,qt],p [bF,d,q,c,h,bB,U,e,g,f,bd,w,bD,b7,wc,jX,cx,f8] [5,hO,j9,B9,wX,x8,yy,h1,hj,h7,yB,qc,ze,ik,qt,hB,gO,qt]]
@[reducible] def c32:List FQ.C:=[p [bF,q,c,h,bB,U,e,g,f,bd,V,bD,b7,r,yF,bP,yG,f8] [5,j9,B9,wX,x8,yy,h1,hj,h7,yB,hO,ze,ik,678501,262375834,3868264087,gO,qt],p [bI,d,l,B,h,bc,b,y,bM,b1,J,D,z9,ce,x,b9,eR,be] [36,w6,rJ,rA,Bv,zq,rj,tw,xW,DE,zE,BE,Bn,AN,J3,lF,jA,w0],p [bI,d,l,B,h,bc,b,bM,b1,J,D,z9,ce,x,b9,eR,w,b2] [36,w6,rJ,rA,Bv,zq,rj,xW,DE,zE,BE,Bn,AN,J3,lF,jA,tw,w0],p [bI,d,l,B,j,b,y,cb,i,bm,cm,b1,x,b9,A,fX,b8,be] [12,dm,d8,d7,By,eM,d5,fc,D6,Bx,dk,zz,r7,da,BT,fc,Ik,cZ],p [bI,d,l,B,j,b,cb,i,bm,cm,b1,x,b9,A,fX,b8,w,b2] [12,dm,d8,d7,By,eM,fc,D6,Bx,dk,zz,r7,da,BT,fc,Ik,d5,cZ],p [bI,d,l,B,c,b,y,f,cm,x,b9,fX,cw,oF,b5,gl,i0,be] [12,dm,d8,d7,DH,eM,d5,Bt,dk,r7,da,fc,AP,fc,zo,Aq,BD,cZ],p [bI,d,l,B,c,b,f,cm,x,b9,fX,cw,oF,b5,gl,i0,w,b2] [12,dm,d8,d7,DH,eM,Bt,dk,r7,da,fc,AP,fc,zo,Aq,BD,d5,cZ],p [bI,d,l,B,q,c,h,bc,b,y,cb,i,D,x,b9,A,l7,be] [4,cH,cL,cJ,BI,In,BZ,jU,cY,cN,h2,oT,DD,gL,cM,ye,ep,cP],p [bI,d,l,B,q,c,h,bc,b,cb,i,D,x,b9,A,l7,w,b2] [4,cH,cL,cJ,BI,In,BZ,jU,cY,h2,oT,DD,gL,cM,ye,ep,cN,cP],p [bI,d,l,B,j,c,h,b,y,cb,f,I,J,D,x,b9,i2,be] [4,cH,cL,cJ,oa,AI,B4,cY,cN,hp,dG,dO,dO,Al,gL,cM,ep,cP],p [bI,d,l,B,j,c,h,b,cb,f,I,J,D,x,b9,i2,w,b2] [4,cH,cL,cJ,oa,AI,B4,cY,hp,dG,dO,dO,Al,gL,cM,ep,cN,cP],p [bI,d,l,B,h,bl,b,y,cV,i,bm,D,x,b9,A,f4,l8,be] [4,cH,cL,cJ,Ac,56160,cY,cN,Bs,zr,Im,Dg,gL,cM,zJ,oa,ep,cP],p [bI,d,l,B,h,bl,b,cV,i,bm,D,x,b9,A,f4,l8,w,b2] [4,cH,cL,cJ,Ac,56160,cY,Bs,zr,Im,Dg,gL,cM,zJ,oa,ep,cN,cP],p [bI,d,l,B,h,b,y,cb,f,I,J,b9,f5,x,be,wt,qS,IP] [61,14382445068,3126528953,2717512363,57598586013,199263820,8157041939,70995229680,13666686562,114354005994,79740389255,417122148,887440371,-34025248825,1359405313,66557599605,243405653,52362424159],p [bI,d,l,B,b,y,cb,i,b1,x,b9,A,f5,be,wt,qS,b8,yW] [508,119775116304,26037323084,22631086564,1659442960,67930775492,0xeb0dd24d00,187904921624,637923114040,-274207273415,3473738544,74090548288,12619365008,11320949164,308525695400,12484806324,210538423476,123422543088],p [bI,d,l,B,j,c,b,y,cb,f,I,b1,J,x,b9,f5,be,yP] [4,cH,cL,cJ,542867706,3744648792,cY,cN,4016983840,dG,jU,2771026180,xm,-1173250631,cM,ep,cP,452000384],p [bI,d,l,B,j,c,b,y,f,I,b1,J,x,b9,f5,be,IO,IL] [108,25464001104,5535493884,4811333364,16665919982,185462178024,352794960,14441975892,24196756536,25667299008,74817706860,52781939928,2466595603,738511344,jg,2406815964,803396768,108305504832],p [bI,d,l,B,j,c,b,cb,f,I,cm,b1,J,x,b9,f5,w,b2] [e9,70733336400,15376371900,13364814900,35630073630,JO,979986000,JK,61789207992,55026038976,226000192,JG,Jx,-78388789165,2051420400,3426922062,40116599700,6685599900],p [bI,d,l,B,j,c,b,y,cb,f,I,b1,J,D,x,b9,i3,be] [4,cH,cL,cJ,zB,Bj,cY,cN,D1,dG,jU,At,xm,DC,gL,cM,ep,cP],p [bI,d,l,B,j,c,b,cb,f,I,b1,J,D,x,b9,i3,w,b2] [4,cH,cL,cJ,zB,Bj,cY,D1,dG,jU,At,xm,DC,gL,cM,ep,cN,cP],p [bI,d,l,B,h,bc,b,y,bM,b1,J,D,z9,ce,bv,bE,eR,b2] [36,w6,rJ,rA,Bv,zq,rj,tw,xW,DE,zE,BE,Bn,AN,J3,lF,jA,w0],p [bI,d,l,B,j,b,y,cb,i,bm,cm,b1,bv,bE,A,fX,b8,b2] [12,dm,d8,d7,By,eM,d5,fc,D6,Bx,dk,zz,r7,da,BT,fc,Ik,cZ],p [bI,d,l,B,c,b,y,f,cm,bv,bE,fX,cw,oF,b5,gl,i0,b2] [12,dm,d8,d7,DH,eM,d5,Bt,dk,r7,da,fc,AP,fc,zo,Aq,BD,cZ],p [bI,d,l,B,q,c,h,bc,b,y,cb,i,D,bv,bE,A,l7,b2] [4,cH,cL,cJ,BI,In,BZ,jU,cY,cN,h2,oT,DD,gL,cM,ye,ep,cP],p [bI,d,l,B,j,c,h,b,y,cb,f,I,J,D,bv,bE,i2,b2] [4,cH,cL,cJ,oa,AI,B4,cY,cN,hp,dG,dO,dO,Al,gL,cM,ep,cP],p [bI,d,l,B,h,bl,b,y,cV,i,bm,D,bv,bE,A,f4,l8,b2] [4,cH,cL,cJ,Ac,56160,cY,cN,Bs,zr,Im,Dg,gL,cM,zJ,oa,ep,cP],p [bI,d,l,B,j,c,b,y,cb,f,I,cm,b1,J,bv,bE,f5,b2] [e9,70733336400,15376371900,13364814900,35630073630,JO,979986000,40116599700,JK,61789207992,55026038976,226000192,JG,Jx,-78388789165,2051420400,3426922062,6685599900],p [bI,d,l,B,j,c,b,y,cb,f,I,b1,J,D,bv,bE,i3,b2] [4,cH,cL,cJ,zB,Bj,cY,cN,D1,dG,jU,At,xm,DC,gL,cM,ep,cP],p [bI,d,l,B,h,bc,b,y,bM,b1,J,D,z9,ce,bV,bn,eR,b2] [36,w6,rJ,rA,Bv,zq,rj,tw,xW,DE,zE,BE,Bn,AN,10415495395,lF,jA,w0],p [bI,d,l,B,j,b,y,cb,i,bm,cm,b1,bV,bn,A,fX,b8,b2] [12,dm,d8,d7,By,eM,d5,fc,D6,Bx,dk,zz,6105550687,da,BT,fc,Ik,cZ],p [bI,d,l,B,c,b,y,f,cm,bV,bn,fX,cw,oF,b5,gl,i0,b2] [12,dm,d8,d7,DH,eM,d5,Bt,dk,6105550687,da,fc,AP,fc,zo,Aq,BD,cZ],p [bI,d,l,B,q,c,h,bc,b,y,cb,i,D,bV,bn,A,l7,b2] [4,cH,cL,cJ,BI,In,BZ,jU,cY,cN,h2,oT,DD,zx,cM,ye,ep,cP]]
@[reducible] def c33:List FQ.C:=[p [bI,d,l,B,j,c,h,b,y,cb,f,I,J,D,bV,bn,i2,b2] [4,cH,cL,cJ,oa,AI,B4,cY,cN,hp,dG,dO,dO,Al,zx,cM,ep,cP],p [bI,d,l,B,h,bl,b,y,cV,i,bm,D,bV,bn,A,f4,l8,b2] [4,cH,cL,cJ,Ac,56160,cY,cN,Bs,zr,Im,Dg,zx,cM,zJ,oa,ep,cP],p [bI,d,l,B,j,c,b,y,cb,f,I,cm,b1,J,bV,bn,f5,b2] [e9,70733336400,15376371900,13364814900,35630073630,JO,979986000,40116599700,JK,61789207992,55026038976,226000192,JG,Jx,78388789165,2051420400,3426922062,6685599900],p [bI,d,l,B,j,c,b,y,cb,f,I,b1,J,D,bV,bn,i3,b2] [4,cH,cL,cJ,zB,Bj,cY,cN,D1,dG,jU,At,xm,DC,zx,cM,ep,cP],p [bI,d,l,j,c,b,o,y,f,bM,d3,d1,r,be,b8,b5,la,f4] [1,rW,51254573,1354854361,80238110,308717291,305450671,A1,AZ,xw,433701172,6838068,44549383,22285333,448397193,739783156,1964936909,995021529],p [bI,d,l,j,c,b,o,y,f,d3,d1,r,be,b8,b5,la,f4,i2] [2,xZ,zs,2634390275,963872988,517009986,510476746,Bl,jA,867402344,13676136,89098766,xT,1298492770,oT,4733270586,1990043058,xw],p [bI,d,l,j,c,b,o,y,f,d3,d1,r,be,b8,b5,la,f4,f5] [12,dm,d8,15806341650,4276868988,3604182896,3564983456,d5,hC,6083129279,da,d7,cZ,5782464700,yw,30910238416,9429643448,jg],p [bI,d,l,j,c,b,o,y,f,d3,d1,r,be,b8,b5,la,f4,i3] [6,1414666728,307527438,7903170825,1385250024,2053152938,2033553218,802331994,1344264252,3104330012,41028408,267296298,x0,1886986390,iA,15204057718,4965883214,ft],p [bI,d,l,j,c,b,y,g,cv,d3,d1,r,be,iV,b8,gC,gH,eR] [36,w6,rJ,29767706004,13963784208,rj,tw,xW,49931922504,2240440447,lF,rA,w0,17670431936,60127195572,27780609728,2240440420,jA],p [bf,r,bb,j,c,br,hb,b,o,e,g,i,W,V,w,i1,cu,yZ] [1,51254573,44549383,1123883707,1773418002,1378504793,DP,3266623,3,A1,xw,AZ,291695072,rW,980863052,6838068,tT,22285333],p [bf,r,bb,j,c,br,b,o,e,g,i,W,V,w,i1,cu,ww,bi] [12,d8,d7,lr,8477328724,6299107676,hA,eK,d5,fl,hC,3500340864,dm,Av,da,eU,DP,cZ],p [bf,r,j,c,b,o,e,g,f,I,W,V,w,x,cy,cu,ck,bi] [12,d8,lr,AV,hA,eK,d5,fl,hC,Il,qN,dm,Av,eT,da,eU,d7,cZ],p [bf,r,bb,j,c,b,o,e,g,f,I,W,x,cy,cu,bP,bo,bi] [12,d8,d7,lr,AV,hA,eK,d5,fl,hC,Il,qN,eT,da,eU,Av,-2829333456,cZ],p [bf,r,bb,j,c,b,o,e,g,f,I,W,x,cy,cu,bJ,bK,bi] [12,d8,d7,lr,AV,hA,eK,d5,fl,hC,Il,qN,eT,da,eU,-15948720392,cH,cZ],p [bf,r,bb,j,c,b,o,e,g,f,I,W,x,cy,cu,e3,dw,bi] [12,d8,d7,lr,AV,hA,eK,d5,fl,hC,Il,qN,eT,da,eU,14062498088,dm,cZ],p [bf,bb,j,c,br,b,o,e,g,i,W,V,w,gp,fz,N,bi,cu] [12,d7,lr,8477328724,6299107676,hA,eK,d5,fl,hC,3500340864,dm,Av,DP,da,d8,cZ,eU],p [bf,d,bb,c,b,e,g,f,wD,db,gp,fz,N,bi,b8,z,b5,UF] [2,xZ,89098766,2013359280,390633791,Bl,ep,jA,384100551,1863666863,192050274,13676136,zs,xT,1803997550,1468962108,oT,256033456],p [bf,d,bb,j,c,b,e,g,f,db,fz,bv,N,bi,b8,z,b5,UG] [4,cH,cJ,1536402204,7099522968,cY,cN,dk,dG,dO,cM,3,cL,cP,yh,2937924216,dO,eK],p [bf,d,bb,j,c,b,o,e,g,f,gp,fz,N,bi,cw,b5,z,UN] [12,dm,d7,2048469116,13616356416,hA,eK,d5,fl,hC,DP,da,d8,cZ,qN,yw,8813772648,eU],p [bf,d,c,bc,b,e,g,f,I,bm,bD,z,gj,oy,dQ,lc,b8,qT] [1,rW,650997035,256083823,3266620,A1,xw,AZ,384100551,1123883707,Jk,734481054,51254573,44549383,6838068,22285333,1670199877,ga],p [bf,d,j,h,b,o,e,g,cV,i,bm,b7,z,gj,oy,dQ,lc,qU] [6,1414666728,4396239742,1844286098,1693982385,1674382665,802331994,jg,596892068,1344264252,hu,1291988675,4406886324,307527438,267296298,41028408,x0,5058007776],p [bf,d,j,c,b,o,e,g,f,bD,z,gj,oy,dQ,lc,cw,b5,yS] [3,h5,512117279,3404089104,h4,ga,fK,ft,fN,eT,AW,fE,fD,fI,fM,gQ,AX,2859533842],p [bf,d,bb,j,h,b,o,e,g,f,hU,z,bv,N,IN,bi,UR,b5] [4,cH,cJ,4495534828,2785231116,2379574136,2366507656,cN,dk,dG,4538785472,2937924216,625126273,cL,cM,cP,5325640280,dO],p [bf,d,r,j,c,b,o,e,g,f,z,cq,ck,bX,fZ,hV,b8,b5] [12,dm,d8,lr,13616356416,hA,eK,d5,fl,hC,8813772648,eT,d7,da,cZ,eU,qN,yw],p [bh,r,j,bl,hb,b,e,bM,i,V,w,t,IR,dR,cu,li,A,UX] [8,459293352,9525572963,127729211,8260343128,857285136,800,127729211,3405102738,301284208,18725055740,13990364656,27509447,231330104,11538575854,122380640,3750817938,7219967406],p [bh,r,c,hb,b,e,bM,i,W,b6,V,t,IR,dR,cu,li,A,wB] [16,918586704,18398965554,16520686256,1714570272,1600,255458422,6391701961,70631764,255458422,602568416,27654639126,55018894,462660208,4352095968,244761280,7083132361,4285120928],p [bh,r,q,bl,hb,b,e,g,bM,cv,V,w,t,dR,cu,li,b8,eR] [12,cE,9989737376,397914669,2932469464,dC,bC,22308835,266868199,9458045228,d6,9728815032,7743722125,cC,8128479492,cz,13241824859,26209294],p [bh,r,q,c,h,bl,b,o,e,g,f,b6,V,w,fB,dR,ev,li] [20,hi,t4,oJ,lQ,o6,ra,w5,g6,ds,jO,o2,iK,A4,322203691,hL,gr,hE],p [bh,r,q,c,h,bl,b,o,e,g,f,b6,V,w,fB,dR,ev,b2] [20,hi,t4,oJ,lQ,o6,ra,w5,g6,ds,jO,o2,iK,A4,628155291,hL,gr,hE],p [bh,r,q,c,h,bl,b,o,e,g,f,b6,V,w,x,bn,ev,b2] [20,hi,t4,oJ,lQ,o6,ra,w5,g6,ds,jO,o2,iK,A4,gP,hL,gr,hE],p [bh,r,q,c,h,bl,b,o,e,g,f,b6,x,bn,ev,bP,bo,b2] [20,hi,t4,oJ,lQ,o6,ra,w5,g6,ds,jO,o2,gP,hL,gr,A4,Jp,hE],p [bh,r,q,c,h,bl,b,o,e,g,f,b6,x,bn,ev,bJ,bK,b2] [60,3444700140,86677724160,30387284652,11077357344,20575722888,31380854016,24951215496,6000,lv,2358836460,16200230280,7089393213,1734975780,36775953168,-40157976056,iK,917854800]]
@[reducible] def c34:List FQ.C:=[p [bh,r,q,c,h,bl,b,o,e,g,f,b6,x,bn,ev,e3,dw,b2] [20,hi,t4,oJ,lQ,o6,ra,w5,g6,ds,jO,o2,gP,hL,gr,12883851672,iK,hE],p [bh,r,c,b,e,bM,bp,i,W,b6,V,w,t,cB,dB,i6,bV,b2] [4,ch,9640713740,cp,bO,ej,1603738368,eG,1006409832,ej,cc,643482968,5883643720,2819530952,3800058200,cf,916333677,ci],p [bh,r,c,b,e,bM,bp,i,W,b6,V,t,cB,db,dB,i7,b9,b2] [4,ch,10284196708,cp,bO,ej,2247221336,eG,362926864,ej,cc,6527126688,2176047984,643482968,3800058200,569338521,cf,ci],p [bh,r,c,b,e,bM,bp,i,W,b6,V,t,cB,db,dB,bw,bn,b2] [4,ch,10284196708,cp,bO,ej,2247221336,eG,362926864,ej,cc,6527126688,2176047984,643482968,3800058200,569338521,cf,ci],p [bh,d,q,c,b,o,e,g,bp,i,w,t,b7,N,hd,eS,dy,be] [6,hy,qd,qp,ii,ia,cD,fg,fq,io,Ij,o3,fH,gV,it,ht,it,hT],p [bh,d,q,c,b,o,e,g,bp,i,w,t,b7,N,eS,dy,hd,be] [6,hy,qd,qp,ii,ia,cD,fg,fq,io,Ij,o3,fH,gV,ht,it,it,hT],p [bh,d,q,c,b,o,e,g,bp,i,w,t,b7,he,cr,eO,dy,bX] [6,hy,qd,qp,ii,ia,cD,fg,fq,io,Ij,o3,fH,it,gV,ht,it,hT],p [bh,d,q,c,b,o,e,g,bp,i,w,t,b7,cr,eO,dy,he,bX] [6,hy,qd,qp,ii,ia,cD,fg,fq,io,Ij,o3,fH,gV,ht,it,it,hT],p [bh,d,q,c,b,o,e,g,bp,i,t,b7,z,cr,cx,dy,oC,bX] [6,hy,qd,qp,ii,ia,cD,fg,fq,io,o3,fH,3490035132,gV,ht,it,it,hT],p [bh,d,h,b,o,e,g,f,b6,w,t,dI,hU,b4,bv,N,om,b2] [12,d6,58785663522,22097816262,4777265482,bC,fm,eX,gx,15534644924,25352856370,8017311538,19510834802,-11257357594,5320045603,cE,cC,cz],p [bh,d,r,h,b,o,e,g,i,b6,w,dI,b4,es,bu,be,wh,wi] [6,hy,gV,1499746912,5902180396,5660026,cD,fg,io,hn,4689055914,2626778259,-4089545523,777597689,ht,hT,11294550675,10607966998],p [bh,d,q,c,h,b,o,e,g,f,b6,w,dI,b4,et,N,M,ct] [20,iK,35751149016,3270520588,lQ,17318858968,1458497536,g6,ds,jO,o2,12883851672,o6,J5,gP,hi,hL,hE],p [bh,d,r,h,b,o,e,g,bp,w,b4,cq,bA,bX,di,gH,op,MU] [24,903852624,1377880056,14157402640,16603979560,14032124152,2400,630772656,19440276336,19512259960,-16736200244,2329302541,693990312,367141920,943534584,16736200244,oJ,34671089664],p [bh,d,r,q,c,b,e,g,bp,b4,z,cq,bA,bX,qP,b8,dz,MV] [16,602568416,918586704,23900338596,35612524976,1714570272,1600,263259340,11387626584,jO,10879317992,1691898127,462660208,244761280,18803118572,27980729312,eG,11387626584],p [bh,d,h,bl,b,e,bM,b6,t,bH,ba,z,bs,N,b9,dz,bN,hW] [32,1205136832,135372488289,5667397273,3429140544,3200,Dy,7591751056,1754120081,3720024003,45497018944,3733424692,-7070800392,1837173408,925320416,314511528,489522560,50293099794],p [bh,d,q,c,b,e,t,b4,z,bs,N,b9,dz,bN,b5,r1,MW,lk] [5,188302630,504194555,36954331841,535803210,500,8743977910,2025028785,6958420180,1863205655,287058345,144581315,405005757,76487900,2846906646,1423453323,273594787,25448457745],p [bh,d,h,b,e,t,b4,dH,z,bs,N,b9,dz,bN,dj,b5,r1,zc] [8,301284208,64660950916,857285136,800,78651315572,zv,20555160444,88976597472,-24354390229,459293352,231330104,210257552,122380640,24932677036,5430553952,Dy,86134611084],p [bh,d,q,c,b,e,t,b4,z,bs,N,b9,dz,bN,dj,b5,r1,lk] [4,cc,1497734792,19057425652,cp,bO,yi,ds,3377977848,669780163,ch,cf,ej,ci,lC,2715276976,263259340,8320595568]]
@[reducible] def c35:List FQ.C:=[p [bh,d,h,b,e,bM,t,b4,dH,z,bs,N,b9,dz,bN,dj,b5,zc] [32,1205136832,201516526884,3429140544,3200,Dy,257477985508,2099076320,62476191276,272716438448,-74316553831,1837173408,925320416,314511528,489522560,84198407084,22775253168,268983013756],p [bh,d,q,c,b,e,t,b4,z,bs,N,b9,dz,bN,dj,b5,lk,MX] [4,cc,1497734792,19057425652,cp,bO,yi,ds,3377977848,669780163,ch,cf,ej,ci,lC,2715276976,8320595568,263259340],p [bh,d,q,c,b,e,bM,t,b4,z,bs,N,b9,bN,dj,b5,lk,MY] [4,cc,1918249896,10752252348,cp,bO,ej,yi,ej,2536947640,354393835,ch,cf,ci,3029788504,2925534528,3694929424,eG],p [bh,d,b,e,bM,W,t,bH,b4,z,bs,N,b9,dz,bN,gC,gH,IY] [32,1205136832,3429140544,3200,Dy,31458829071,24502629553,26468533475,45497018944,3733424692,-7070800392,1837173408,925320416,314511528,489522560,8683575903,36007657801,50293099794],p [bh,d,q,c,b,e,bM,W,b4,dH,z,bs,N,b9,dz,bN,gC,IZ] [20,iK,60055110784,7190642655,2143212840,g6,329074175,34975911640,1311922700,5424742828,35956267152,-4419250245,hi,hL,196569705,hE,20741378410,19001127708],p [bh,d,h,bl,b,e,i,t,b4,ba,z,bs,N,b9,A,ew,bN,hW] [4,cc,14454609987,1136185491,cp,bO,ig,443272239,-610541611,5251630019,1105606866,ey,ch,cf,hn,dD,ci,5335242705],p [bh,d,c,b,e,i,t,b4,z,bs,N,b9,A,fT,ew,bN,dj,IV] [20,iK,48810745964,2143212840,g6,8100115140,34975911640,18992398920,49618248280,-6853851525,hi,hL,7313836320,13933952240,505844668,hE,20017289160,486045456],p [bh,d,q,c,b,e,i,t,b4,z,bs,N,b9,A,fT,bN,dj,IW] [4,cc,2023378672,14011244404,cp,bO,ig,yi,1269256444,4865202976,-359080969,ch,cf,hn,1269256444,ci,4509302500,ej],p [bh,d,c,bl,b,e,i,bH,b4,z,bs,N,b9,A,eu,fU,bN,b8] [12,d6,12248916344,1706205804,dC,bC,iB,6786755316,17077128504,13987306008,oI,cE,cC,fq,5938191196,fg,cz,30077601460],p [bh,d,q,h,b,e,i,t,bH,b4,z,bs,N,b9,A,fV,fW,bN] [12,d6,Bg,Bm,dC,bC,iB,B7,zV,BS,22397608088,-4231106187,cE,cC,fq,hP,fm,cz],p [bh,d,r,q,c,b,e,bM,b6,t,bH,b4,ba,z,bw,bE,dz,b2] [4,cc,ch,5116167052,3266016247,cp,bO,iJ,948968882,2776856598,1852124166,4869788156,817339212,4657769736,883850049,cf,lT,ci],p [bh,d,r,q,c,h,b,e,i,b4,ba,z,bw,bE,A,fT,ew,b2] [4,cc,ch,5136286200,1977370740,4328765832,cp,bO,ig,1167872624,2830987040,4662435336,qM,cf,hn,642228744,dD,ci],p [bh,d,r,c,b,e,i,t,bH,ba,dH,z,bw,bE,A,eu,fU,b2] [12,d6,cE,14505003736,dC,bC,iB,5062056372,ds,5689864424,2277452816,13987306008,2654174547,cC,fq,3682103804,fg,cz],p [bh,d,r,q,h,b,e,i,t,bH,b4,z,bw,bE,A,fV,fW,b2] [12,d6,cE,Bg,Bm,dC,bC,iB,B7,zV,BS,22397608088,4231106187,cC,fq,hP,fm,cz],p [bh,d,r,q,c,b,e,bM,b6,t,bH,b4,ba,z,bn,cU,dz,b2] [4,cc,ch,5116167052,3266016247,cp,bO,iJ,948968882,2776856598,1852124166,4869788156,817339212,4657769736,cf,883850049,lT,ci],p [bh,d,r,q,c,h,b,e,i,b4,ba,z,bn,cU,A,fT,ew,b2] [4,cc,ch,5136286200,1977370740,4328765832,cp,bO,ig,1167872624,2830987040,4662435336,cf,qM,hn,642228744,dD,ci],p [bh,d,r,c,b,e,i,t,bH,ba,dH,z,bn,cU,A,eu,fU,b2] [12,d6,cE,14505003736,dC,bC,iB,5062056372,ds,5689864424,2277452816,13987306008,cC,2654174547,fq,3682103804,fg,cz],p [bh,d,r,q,h,b,e,i,t,bH,b4,z,bn,cU,A,fV,fW,b2] [12,d6,cE,Bg,Bm,dC,bC,iB,B7,zV,BS,22397608088,cC,4231106187,fq,hP,fm,cz],p [bh,r,q,c,h,bl,b,o,e,g,f,b6,b4,bx,bo,M,ct,oq] [20,hi,t4,oJ,lQ,o6,ra,w5,g6,ds,jO,o2,J5,-13637062192,Jp,hL,hE,gP],p [bh,q,c,h,b,o,e,g,f,b6,dI,b4,bx,bo,M,ct,os,N] [20,35751149016,3270520588,lQ,17318858968,1458497536,g6,ds,jO,o2,o6,J5,-13637062192,Jp,hL,hE,gP,hi],p [bh,r,q,c,b,e,bM,b6,t,bH,b4,ba,bx,bo,M,ct,d0,dz] [4,ch,5116167052,3266016247,cp,bO,iJ,948968882,2776856598,1852124166,4869788156,817339212,4507127632,-150642104,cf,ci,883850049,lT],p [bh,r,q,c,h,b,e,i,b4,ba,bx,bo,M,ct,d0,A,fT,ew] [4,ch,5136286200,1977370740,4328765832,cp,bO,ig,1167872624,2830987040,4511793232,-150642104,cf,ci,qM,hn,642228744,dD],p [bh,r,c,b,e,i,t,bH,ba,dH,bx,bo,M,ct,d0,A,eu,fU] [12,cE,14505003736,dC,bC,iB,5062056372,ds,5689864424,2277452816,13535379696,Jh,cC,cz,2654174547,fq,3682103804,fg],p [bh,r,q,h,b,e,i,t,bH,b4,bx,bo,M,ct,d0,A,fV,fW] [12,cE,Bg,Bm,dC,bC,iB,B7,zV,BS,21945681776,Jh,cC,cz,4231106187,fq,hP,fm],p [bh,r,q,c,h,b,o,e,g,f,b6,dI,b4,bJ,bK,M,ct,ot] [60,3444700140,107253447048,9811561764,11077357344,51956576904,4375492608,6000,lv,2358836460,16200230280,20575722888,-36775953168,-40157976056,iK,1734975780,917854800,7089393213],p [bh,q,c,b,o,e,g,f,b6,bH,dI,ba,bJ,bK,M,ct,fw,N] [12,19737449688,8209767252,3866926548,598164588,bC,fm,eX,gx,1410487728,991417128,2846793516,1036835144,cc,cC,cz,-282452049,cE],p [bh,r,q,c,b,e,bM,i,b6,t,bH,b4,ba,bJ,bK,M,ct,ou] [12,cE,16134779976,2367713892,dC,bC,fm,eX,2925534528,5106826632,3590675448,8161878144,3238296456,8639840552,cc,cC,cz,1708015563],p [bh,r,q,c,b,o,e,g,f,b6,bH,dI,b4,ba,e3,dw,M,ct] [2,114823338,3352342070,1179993176,832789124,99694098,200,dD,78627882,540007676,203697727,259386871,-188301366,380314903,28048596,75321052,57832526,30595160],p [bk,r,c,hb,b,e,g,f,bM,W,b6,cv,V,w,t,dR,cu,li] [4,rU,7084917506,738626513,xF,bO,104803523,Am,5,1212817258,5,1904613303,rr,4080089396,5760626333,te,3117430556,rG],p [bk,r,q,c,h,b,o,e,g,f,I,b6,V,w,fB,dR,ev,li] [5,288506255,7200782910,2553269559,2685988464,2521932777,2100977522,500,lo,195961635,iF,gU,168495800,3304301097,224476331,42859995,gU,220370915],p [bk,r,q,c,h,bl,b,o,e,g,f,b6,V,w,fB,dR,ev,b2] [15,jR,rR,tX,js,iF,tV,tJ,1500,gy,jG,ix,Dr,9912903291,1334541738,jc,fR,jJ],p [bk,r,q,c,h,bl,b,o,e,g,f,b6,V,w,x,bn,ev,b2] [15,jR,rR,tX,js,iF,tV,tJ,1500,gy,jG,ix,Dr,9912903291,lz,jc,fR,jJ]]
@[reducible] def c36:List FQ.C:=[p [bk,r,q,c,h,bl,b,o,e,g,f,b6,x,bn,ev,bP,bo,b2] [15,jR,rR,tX,js,iF,tV,tJ,1500,gy,jG,ix,lz,jc,fR,9912903291,Jj,jJ],p [bk,r,q,c,h,bl,b,o,e,g,f,b6,x,bn,ev,bJ,bK,b2] [15,jR,rR,tX,js,iF,tV,tJ,1500,gy,jG,ix,lz,jc,fR,-9744407491,168495800,jJ],p [bk,r,q,c,h,bl,b,o,e,g,f,b6,x,bn,ev,e3,dw,b2] [15,jR,rR,tX,js,iF,tV,tJ,1500,gy,jG,ix,lz,jc,fR,9407415891,Dr,jJ],p [bk,r,c,b,e,bM,bp,i,W,b6,V,t,cB,db,dB,i6,bV,b2] [1,dt,2561231734,du,d4,gw,507428978,hJ,114941366,gw,dp,1602218651,538692929,135861187,975220523,dv,173530067,dq],p [bk,r,c,b,e,bM,bp,i,W,b6,V,t,cB,db,dB,i7,b9,b2] [1,dt,2561231734,du,d4,gw,507428978,hJ,114941366,gw,dp,1602218651,538692929,135861187,975220523,147814070,dv,dq],p [bk,r,c,b,e,bM,bp,i,W,b6,V,t,cB,db,dB,bw,bn,b2] [1,dt,2561231734,du,d4,gw,507428978,hJ,114941366,gw,dp,1602218651,538692929,135861187,975220523,147814070,dv,dq],p [bk,d,q,c,b,o,e,g,bp,i,w,t,b7,N,hd,eS,dy,be] [6,ez,gW,hM,rC,rg,cD,ff,fp,eW,yv,fL,rH,dY,gU,e0,gU,dF],p [bk,d,q,c,b,o,e,g,bp,i,w,t,b7,N,eS,dy,hd,be] [6,ez,gW,hM,rC,rg,cD,ff,fp,eW,yv,fL,rH,dY,e0,gU,gU,dF],p [bk,d,q,c,b,o,e,g,bp,i,w,t,b7,he,cr,eO,dy,bX] [6,ez,gW,hM,rC,rg,cD,ff,fp,eW,yv,fL,rH,gU,dY,e0,gU,dF],p [bk,d,q,c,b,o,e,g,bp,i,w,t,b7,cr,eO,dy,he,bX] [6,ez,gW,hM,rC,rg,cD,ff,fp,eW,yv,fL,rH,dY,e0,gU,gU,dF],p [bk,d,q,c,b,o,e,g,bp,i,t,b7,z,cr,cx,dy,oC,bX] [6,ez,gW,hM,rC,rg,cD,ff,fp,eW,fL,rH,BX,dY,e0,gU,gU,dF],p [bk,d,h,b,o,e,g,f,b6,w,t,dI,hU,b4,bv,N,om,b2] [6,ez,29421420093,10918694971,2432039363,cD,ff,eW,1558715288,7664587344,12631694143,3990754651,9754052469,-5549469939,2638923171,dY,e0,dF],p [bk,d,r,h,b,o,e,g,i,b6,w,dI,b4,es,bu,be,wh,wi] [18,606584880,1038622518,4813838086,17403518404,106168678,1800,471615876,705461886,fp,13890529086,7890955404,-12096793344,2281140533,154295982,793335294,33813773880,31645748866],p [bk,d,q,c,h,b,o,e,g,f,b6,w,dI,b4,et,N,M,ct] [15,Dr,26702209123,2559948284,js,12665658724,1203072173,1500,gy,jG,ix,9407415891,iF,zl,lz,jR,jc,jJ],p [bk,d,r,h,b,o,e,g,bp,w,b4,cq,bA,bX,di,gH,op,MU] [8,269593280,461610008,4946344008,5396836208,4723307800,800,209607056,6234861152,6379032240,-5479084476,747265599,68575992,352593464,313538616,5479084476,3404359412,11521252656],p [bk,d,r,q,c,b,e,g,bp,b4,z,cq,bA,bX,qP,b8,dz,MV] [16,539186560,923220016,23826351852,35864773584,1347056816,1600,262444804,10902029224,783846540,10725966504,1704527765,137151984,705186928,19195270964,27893774384,Am,10902029224],p [bk,d,h,bl,b,e,bM,b6,t,bH,ba,z,bs,N,b9,dz,bN,hW] [96,3235119360,413073371609,15625902481,8082340896,9600,1574668824,21804058448,3549035817,10384070955,138770730912,13413356724,-21715077504,5539320096,822911904,940615848,4231121568,151367815074],p [bk,d,q,c,b,e,t,b4,z,bs,N,b9,dz,bN,b5,r1,MW,lk] [20,673983200,1729490100,145110360304,1683821020,g6,34867217980,7793576440,27034994660,7240985905,1154025020,171439980,1558715288,881483660,10902029224,5451014612,1034697648,98945539620]]
@[reducible] def c37:List FQ.C:=[p [bk,d,h,b,e,t,b4,dH,z,bs,N,b9,dz,bN,dj,b5,r1,zc] [8,269593280,64169902260,673528408,800,78116789452,1048035280,20469570308,88553488504,-24242614995,461610008,68575992,209607056,352593464,24608360900,5188569808,524889608,85532983948],p [bk,d,q,c,b,e,t,b4,z,bs,N,b9,dz,bN,dj,b5,r1,lk] [4,rr,1380595668,19088974640,xF,bO,6973443596,o1,3337603636,672173945,rU,te,i9,rG,2069395296,2594284904,262444804,8407433796],p [bk,d,h,b,e,bM,t,b4,dH,z,bs,N,b9,dz,bN,dj,b5,zc] [32,1078373120,199729086572,2694113632,3200,524889608,255516635340,2092582688,62194920932,271281395952,-73940928429,1846440032,274303968,313538616,1410373856,82949200164,21804058448,266810277044],p [bk,d,q,c,b,e,t,b4,z,bs,N,b9,dz,bN,dj,b5,lk,MX] [4,rr,1380595668,19088974640,xF,bO,6973443596,o1,3337603636,672173945,rU,te,i9,rG,2069395296,2594284904,8407433796,262444804],p [bk,d,q,c,b,e,bM,t,b4,z,bs,N,b9,bN,dj,b5,lk,MY] [4,rr,1799809780,10809495928,xF,bO,i9,6973443596,i9,2499175412,357763361,rU,te,rG,2907823520,2803891960,3796078564,Am],p [bk,d,b,e,bM,W,t,bH,b4,z,bs,N,b9,dz,bN,gC,gH,IY] [32,1078373120,2694113632,3200,524889608,31476081677,24311467091,26589812137,46256910304,4471118908,-7238359168,1846440032,274303968,313538616,1410373856,9672023229,35605108795,50455938358],p [bk,d,q,c,b,e,bM,W,b4,dH,z,bs,N,b9,dz,bN,gC,IZ] [20,673983200,59644043196,7058526065,1683821020,g6,328056005,34867217980,1307864180,5520540952,36145733948,-4523974480,1154025020,171439980,195961635,881483660,21239681450,18491965472],p [bk,d,h,bl,b,e,i,t,b4,ba,z,bs,N,b9,A,ew,bN,hW] [4,rr,14573337027,1070880971,xF,bO,1558715288,402086035,-546863331,5286173647,1195841694,-905666864,rU,te,1401945980,y5,rG,5358540293],p [bk,d,c,b,e,i,t,b4,z,bs,N,b9,A,fT,ew,bN,dj,IV] [20,673983200,50293586746,1683821020,g6,7793576440,34867217980,18511932565,48471706910,-6669779390,1154025020,171439980,7009729900,13750399295,476153327,881483660,19814485635,428289014],p [bk,d,q,c,b,e,i,t,b4,z,bs,N,b9,A,fT,bN,dj,IW] [2,jK,952306654,7029202648,oW,200,h6,3486721798,660809939,2466404056,-190824612,ln,ly,I0,660809939,oh,2219525227,y5],p [bk,d,c,bl,b,e,i,bH,b4,z,bs,N,b9,A,eu,fU,bN,b8] [9,303292440,9263613862,1149030018,757719459,900,3507109398,5116532433,13021527591,10728454251,-2037750444,519311259,77147991,3154378455,4453927637,117903969,396667647,22502255108],p [bk,d,q,h,b,e,i,t,bH,b4,z,bs,N,b9,A,fV,fW,bN] [1,dp,AU,Aw,du,d4,qj,AH,zu,Bq,1890740659,-357421126,dt,dv,qh,o0,gw,dq],p [bk,d,r,q,c,b,e,bM,b6,t,bH,b4,ba,z,bw,bE,dz,b2] [12,eo,ee,14850897764,10377071415,e4,bC,oY,2725507306,8867463082,5651763354,15014501264,2331840100,14290654180,Bo,e5,fb,ec],p [bk,d,r,q,c,h,b,e,i,b4,ba,z,bw,bE,A,fT,ew,b2] [3,r9,jk,3783995401,1574544892,3124000571,Bf,e9,zH,929487575,2088520817,3576151417,679250148,lJ,1051459485,536474345,xO,lp],p [bk,d,r,c,b,e,i,t,bH,ba,dH,z,bw,bE,A,eu,fU,b2] [6,ez,dY,7394087010,tz,cD,B2,2889013294,xy,2723536419,1191496395,7152302834,1358500296,e0,AS,1750940656,ob,dF],p [bk,d,r,q,h,b,e,i,t,bH,b4,z,bw,bE,A,fV,fW,b2] [1,dp,dt,AU,Aw,du,d4,qj,AH,zu,Bq,1890740659,357421126,dv,qh,o0,gw,dq],p [bk,d,r,q,c,b,e,bM,b6,t,bH,b4,ba,z,bn,cU,dz,b2] [12,eo,ee,14850897764,10377071415,e4,bC,oY,2725507306,8867463082,5651763354,15014501264,2331840100,14290654180,e5,Bo,fb,ec],p [bk,d,r,q,c,h,b,e,i,b4,ba,z,bn,cU,A,fT,ew,b2] [3,r9,jk,3783995401,1574544892,3124000571,Bf,e9,zH,929487575,2088520817,3576151417,lJ,679250148,1051459485,536474345,xO,lp],p [bk,d,r,c,b,e,i,t,bH,ba,dH,z,bn,cU,A,eu,fU,b2] [6,ez,dY,7394087010,tz,cD,B2,2889013294,xy,2723536419,1191496395,7152302834,e0,1358500296,AS,1750940656,ob,dF],p [bk,d,r,q,h,b,e,i,t,bH,b4,z,bn,cU,A,fV,fW,b2] [1,dp,dt,AU,Aw,du,d4,qj,AH,zu,Bq,1890740659,dv,357421126,qh,o0,gw,dq],p [bk,r,q,c,h,bl,b,o,e,g,f,b6,b4,bx,bo,M,ct,oq] [15,jR,rR,tX,js,iF,tV,tJ,1500,gy,jG,ix,zl,-9912903291,Jj,jc,jJ,lz],p [bk,q,c,h,b,o,e,g,f,b6,dI,b4,bx,bo,M,ct,os,N] [15,26702209123,2559948284,js,12665658724,1203072173,1500,gy,jG,ix,iF,zl,-9912903291,Jj,jc,jJ,lz,jR],p [bk,r,q,c,b,e,bM,b6,t,bH,b4,ba,bx,bo,M,ct,d0,dz] [12,ee,14850897764,10377071415,e4,bC,oY,2725507306,8867463082,5651763354,15014501264,2331840100,13886264260,-404389920,e5,ec,Bo,fb],p [bk,r,q,c,h,b,e,i,b4,ba,bx,bo,M,ct,d0,A,fT,ew] [3,jk,3783995401,1574544892,3124000571,Bf,e9,zH,929487575,2088520817,3475053937,-101097480,lJ,lp,679250148,1051459485,536474345,xO],p [bk,r,c,b,e,i,t,bH,ba,dH,bx,bo,M,ct,d0,A,eu,fU] [6,dY,7394087010,tz,cD,B2,2889013294,xy,2723536419,1191496395,6950107874,-202194960,e0,dF,1358500296,AS,1750940656,ob],p [bk,r,q,h,b,e,i,t,bH,b4,bx,bo,M,ct,d0,A,fV,fW] [1,dt,AU,Aw,du,d4,qj,AH,zu,Bq,1857041499,-33699160,dv,dq,357421126,qh,o0,gw],p [bk,r,q,c,h,b,o,e,g,f,b6,dI,b4,bJ,bK,M,ct,ot] [15,jR,26702209123,2559948284,js,12665658724,1203072173,1500,gy,jG,ix,iF,zl,-9744407491,168495800,jc,jJ,lz],p [bk,q,c,b,o,e,g,f,b6,bH,dI,ba,bJ,bK,M,ct,fw,N] [144,237017868016,96744426216,45871675062,7999766862,14400,3772927008,5643695088,37409166912,16761121780,12874198428,32534735346,12144854336,1617559680,1234367856,6346682352,-3302389419,8308980144],p [bk,r,q,c,b,e,bM,i,b6,t,bH,b4,ba,bJ,bK,M,ct,ou] [3,jk,3908686076,742430403,Bf,e9,ob,fb,I0,1413423067,923036751,2146739909,778921660,2251110761,dp,lJ,lp,443442210],p [bk,r,q,c,b,o,e,g,f,b6,bH,dI,b4,ba,e3,dw,M,ct] [24,1384830024,40236842318,13922478090,9846872123,1333294477,2400,628821168,940615848,6234861152,2426588139,3246496211,-2201592946,4321659418,372128312,808779840,205727976,1057780392]]
@[reducible] def c38:List FQ.C:=[p [cj,d,q,c,h,bl,U,e,g,f,b6,w,bD,b7,N,f3,l2,l3,cI] [5,qD,qy,2407094693,wW,x9,84969105,qC,oN,qI,yC,xD,J8,rQ,tG,q9,qu,oO,qu],p [cj,d,q,c,h,bl,U,e,g,f,b6,w,bD,b7,l4,cr,ck,l5,cI] [5,qD,qy,2407094693,wW,x9,84969105,qC,oN,qI,yC,xD,J8,rQ,qu,tG,q9,oO,qu],p [cj,d,q,c,h,bl,U,e,g,f,b6,w,bD,b7,l6,cr,gi,dQ,cI] [5,qD,qy,2407094693,wW,x9,84969105,qC,oN,qI,yC,xD,J8,rQ,qu,tG,q9,oO,qu],p [cj,q,c,h,bl,b,o,e,g,f,b6,V,b7,N,eE,gk,bP,wu,cI] [5,qy,Bd,wW,x9,779974810,864943915,qC,oN,qI,yC,qD,1287774994,1875172,3977493,q9,78206824284,oO,qu],p [bT,d,l,c,U,y,g,f,Mp,b1,d1,l9,r,be,b8,b5,fX,Mq,Mr] [2,cG,cQ,6208791290,dc,cO,dr,eg,fu,xA,cK,-546478809,cR,cF,570358264,dT,fu,fu,3697468904],p [bq,r,bb,c,br,U,e,f,fY,I,bt,cv,V,w,t,IR,i1,cu,yZ] [4,188721768,19504064,4014366041,972347438,469958832,13886492612,1348475836,84184445,7649411,84184445,3269930536,1585360652,4029491808,5509982197,4843417,38659348,2829370656,136887252],p [bq,r,bb,q,c,h,bU,b,o,e,g,f,bt,V,w,fB,i1,dJ,yZ] [30,hm,ho,iy,il,iw,iQ,iL,ic,hg,gb,ib,iN,oM,24798386352,1041106551,hD,lA,hf],p [bq,r,bb,q,c,h,bU,b,o,e,g,f,bt,V,w,fB,i1,dJ,bi] [30,hm,ho,iy,il,iw,iQ,iL,ic,hg,gb,ib,iN,oM,24798386352,1041106551,hD,lA,hf],p [bq,r,h,bU,b,o,e,g,f,bt,V,w,t,x,cy,dJ,ck,bi,NW] [48,2264661216,58453792454,53814957454,24784213146,30423719130,166637911344,1184576352,17576614128,13826853824,19024327824,115732628508,1730231070,9395441205,463912176,67641811278,234048768,1642647024,63379341954],p [bq,d,r,q,c,b,o,e,g,bp,W,w,x,cy,dJ,ck,bi,di,wx] [10,Dd,471804420,13564494380,7561952938,2522571824,3697468904,34716231530,q5,7015374056,1626409584,4302727154,DO,96648370,jI,48760160,342218130,3661794610,jI],p [bq,r,q,c,h,bU,b,o,e,g,f,bt,x,cy,dJ,ck,bi,bx,bo] [30,hm,iy,il,iw,iQ,iL,ic,hg,gb,ib,iN,gu,hD,lA,ho,hf,-24798386352,-11890204890],p [bq,r,q,c,h,bU,b,o,e,g,f,bt,x,cy,dJ,ck,bi,bJ,bK] [30,hm,iy,il,iw,iQ,iL,ic,hg,gb,ib,iN,gu,hD,lA,ho,hf,-20834984722,Dd],p [bq,r,q,c,h,bU,b,o,e,g,f,bt,x,cy,dJ,ck,bi,e3,dw] [30,hm,iy,il,iw,iQ,iL,ic,hg,gb,ib,iN,gu,hD,lA,ho,hf,zY,oM],p [bq,r,bb,q,c,h,bU,b,o,e,g,f,bt,x,cy,dJ,bP,bo,bi] [30,hm,ho,iy,il,iw,iQ,iL,ic,hg,gb,ib,iN,gu,hD,lA,24798386352,-11890204890,hf],p [bq,r,bb,q,c,h,bU,b,o,e,g,f,bt,x,cy,dJ,bJ,bK,bi] [30,hm,ho,iy,il,iw,iQ,iL,ic,hg,gb,ib,iN,gu,hD,lA,-20834984722,Dd,hf],p [bq,r,bb,q,c,h,bU,b,o,e,g,f,bt,x,cy,dJ,e3,dw,bi] [30,hm,ho,iy,il,iw,iQ,iL,ic,hg,gb,ib,iN,gu,hD,lA,zY,oM,hf],p [bq,r,bb,c,U,e,fY,i,W,bt,V,w,t,cB,db,dB,fz,bV,bi] [2,cQ,cR,5084147578,dc,cO,dr,eg,115566840,dr,cG,360225956,3118332852,1174850708,356076628,1576844264,cK,399054483,cF],p [bq,r,bb,c,U,e,fY,i,W,bt,V,w,t,cB,db,dB,i7,be,bi] [2,cQ,cR,5084147578,dc,cO,dr,eg,115566840,dr,cG,360225956,3118332852,1174850708,356076628,1576844264,341065461,cK,cF],p [bq,r,bb,c,U,e,fY,i,W,bt,V,w,t,cB,db,dB,bw,cy,bi] [2,cQ,cR,5084147578,dc,cO,dr,eg,115566840,dr,cG,360225956,3118332852,1174850708,356076628,1576844264,341065461,cK,cF],p [bq,d,q,c,b,o,e,g,i,W,w,t,bD,N,f3,l2,l3,dK,fZ] [3,gq,Af,D5,ls,iC,g3,fO,fa,lU,xN,Bh,r6,g4,g5,hs,fJ,hs,g2],p [bq,d,q,c,b,o,e,g,i,W,w,t,bD,N,f3,l3,dK,l2,fZ] [3,gq,Af,D5,ls,iC,g3,fO,fa,lU,xN,Bh,r6,g4,g5,fJ,hs,hs,g2],p [bq,d,q,c,b,o,e,g,i,W,w,t,bD,l4,cr,ck,l5,dK,lb] [3,gq,Af,D5,ls,iC,g3,fO,fa,lU,xN,Bh,r6,hs,g4,g5,fJ,hs,g2],p [bq,d,q,c,b,o,e,g,i,W,w,t,bD,cr,ck,l5,dK,l4,lb] [3,gq,Af,D5,ls,iC,g3,fO,fa,lU,xN,Bh,r6,g4,g5,fJ,hs,hs,g2]]
@[reducible] def c39:List FQ.C:=[p [bq,d,q,c,U,e,g,i,bD,z,cr,gi,dQ,dK,iW,gm,Mz,b8,A] [1,lV,1356449438,391489849,ri,jv,dN,432089182,-484701530,803652539,jD,jE,jW,678228204,678228204,ju,iC,1641628520,65909721],p [bq,d,c,b,o,e,g,f,w,t,bD,l6,cr,gi,dQ,dK,gm,cw,b5] [3,gq,5104008941,ls,iC,g3,fO,fa,xN,4069348314,r6,hs,g4,g5,fJ,hs,g2,-1113574930,q7],p [bq,d,bb,h,bU,b,o,e,g,f,bt,w,t,hU,cl,bv,N,IN,bi] [6,fk,en,25792365460,4086063767,5738832558,6443770806,el,gs,gv,dT,6806925756,8138696628,10563223659,-5814420495,2494833108,em,er,ek],p [bq,d,r,bb,q,c,h,bU,b,o,e,g,f,bt,w,cl,es,b2,lb] [30,oM,hm,ho,iy,il,iw,iQ,iL,ic,hg,gb,ib,iN,zY,-18508878816,gu,hD,hf],p [bq,d,q,c,h,bU,b,o,e,g,f,bt,w,cl,et,N,f3,bN,gm] [30,oM,iy,il,iw,iQ,iL,ic,hg,gb,ib,iN,zY,-18508878816,gu,hm,ho,hD,hf],p [bq,d,r,c,b,e,g,f,qW,cl,z,cq,ck,bX,fZ,hV,b5,qO,b8] [2,cG,cQ,1761759754,749576672,cO,dr,eg,iC,-492278044,622748990,3788257,cR,cK,cF,4441255604,dT,3205176920,1314144864],p [bq,d,r,h,b,o,e,g,bp,w,t,cl,cq,ck,bX,fZ,di,wx,op] [8,3170721304,377443536,32085344976,7651776744,8591694408,27772985224,197429392,6913426912,9075901008,10851595504,-7752560660,-194630409,39008128,77318696,273774504,2929435688,7752560660,14084298212],p [bq,d,r,q,c,U,e,g,W,w,cl,cq,ck,bX,fZ,gC,di,wx,qP] [1,lV,jD,1356449438,1747946257,ri,jv,dN,1641628520,60525825,-432089182,109916424,jE,jW,ju,777450156,gX,432089182,924367226],p [bq,d,bb,q,c,bU,U,e,fY,bt,t,de,cl,z,bs,N,be,oA,bi] [54,21402368802,263304864,37948497270,56702362129,5712597958,6344444232,JD,234110013,11893415942,76754524138,35727949828,95304637512,91094712818,-17997074511,2547743868,521901198,fa,1847977902],p [bq,d,bb,h,bU,U,e,i,t,de,ba,z,bs,N,be,A,iY,bi,hW] [8,3170721304,39008128,19418616107,3942283091,939917664,27772985224,3456713456,1004395499,985045377,7886812192,2489038804,-1956550020,377443536,77318696,527277768,98714696,273774504,10832245382],p [bq,d,bb,c,U,e,i,t,cl,z,bs,N,be,A,z7,iY,bi,dj,IV] [10,Dd,48760160,21736762848,1174897080,34716231530,tq,16416285200,9698881245,27434287880,-4106750235,471804420,96648370,659097210,6803884835,289499641,342218130,9655675655,332212542],p [bq,d,bb,q,c,U,e,i,t,cl,z,bs,N,be,A,z7,bi,dj,IW] [2,cG,cR,1157998564,6779149554,dc,cO,w8,qe,iC,2591861166,-242350765,cQ,cK,rq,iC,cF,2220634772,dr],p [bq,d,bb,c,bU,U,e,i,de,cl,z,bs,N,be,A,eu,qX,bi,b8] [18,qB,qL,19794650926,3335443956,q1,qs,7777605276,9248004456,22187488752,21848705382,-4402237545,qK,oX,1186374978,8259923900,222108066,qq,42251398580],p [bq,d,bb,q,h,U,e,i,t,de,cl,z,bs,N,be,A,lg,lh,bi] [2,cG,cR,4268846434,426131478,dc,cO,w8,3709388518,2056258908,5180780216,3743829878,-735924245,cQ,cK,rq,zR,dr,cF],p [bq,d,r,bb,q,c,bU,U,e,fY,bt,t,de,cl,z,bw,fA,oA,bi] [54,21402368802,2547743868,263304864,37948497270,56702362129,5712597958,6344444232,JD,234110013,11893415942,76754524138,35727949828,95304637512,91094712818,17997074511,521901198,fa,1847977902],p [bq,d,r,bb,q,c,h,U,e,i,cl,ba,z,bw,fA,A,z7,iY,bi] [6,fk,em,en,7648563568,3183681814,6928160096,qA,el,q7,1230493280,4194482804,7282901794,1467412515,er,lU,490133060,fO,ek],p [bq,d,r,bb,c,U,e,i,t,de,ba,dH,z,bw,fA,A,eu,qX,bi] [6,fk,em,en,7311457836,qA,el,q7,1027907930,q5,3085662684,862033380,7282901794,1467412515,er,lU,2040067106,fO,ek],p [bq,d,r,bb,q,h,U,e,i,t,de,cl,z,bw,fA,A,lg,lh,bi] [2,cG,cQ,cR,4268846434,426131478,dc,cO,w8,3709388518,2056258908,5180780216,3743829878,735924245,cK,rq,zR,dr,cF],p [bq,d,r,bb,q,c,bU,U,e,fY,bt,t,de,cl,z,cy,cU,oA,bi] [54,21402368802,2547743868,263304864,37948497270,56702362129,5712597958,6344444232,JD,234110013,11893415942,76754524138,35727949828,95304637512,91094712818,521901198,17997074511,fa,1847977902],p [bq,d,r,bb,c,bU,U,e,i,t,cl,ba,z,cy,cU,A,z7,iY,bi] [30,oM,hm,ho,54161226910,14576723664,3524691240,hg,12962675460,23666094176,6152466400,6395690356,36414508970,hD,7337062575,1977291630,17027388964,tl,hf],p [bq,d,r,bb,c,U,e,i,t,de,ba,dH,z,cy,cU,A,eu,qX,bi] [6,fk,em,en,7311457836,qA,el,q7,1027907930,q5,3085662684,862033380,7282901794,er,1467412515,lU,2040067106,fO,ek],p [bq,d,r,bb,q,h,U,e,i,t,de,cl,z,cy,cU,A,lg,lh,bi] [2,cG,cQ,cR,4268846434,426131478,dc,cO,w8,3709388518,2056258908,5180780216,3743829878,cK,735924245,rq,zR,dr,cF],p [bq,r,bb,q,c,b,o,e,g,f,I,bt,t,de,cl,bx,bo,bN,qY] [6,em,en,8061911882,5633125512,I9,1454104590,el,gs,gv,4773691977,3319587387,713765373,DO,J7,-2921339264,-2378040978,er,ek],p [bq,r,bb,q,c,b,o,e,g,f,I,bt,t,de,cl,bJ,bK,bN,qY] [6,em,en,8061911882,5633125512,I9,1454104590,el,gs,gv,4773691977,3319587387,713765373,DO,J7,-2128658938,cG,er,ek],p [bq,r,bb,q,c,b,o,e,g,f,I,bt,t,de,cl,e3,dw,bN,qY] [6,em,en,8061911882,5633125512,I9,1454104590,el,gs,gv,4773691977,3319587387,713765373,DO,J7,543298286,fk,er,ek]]
@[reducible] def c40:List FQ.C:=[p [bj,d,j,c,h,bl,b,o,e,g,f,b6,w,b7,N,eS,cI,l2,be] [12,eL,e7,gA,hz,gZ,rX,rS,cX,dn,dE,dV,ym,rZ,d9,cW,ih,ih,cT],p [bj,d,j,c,h,bl,b,o,e,g,f,b6,w,b7,cr,eO,cI,l4,bX] [12,eL,e7,gA,hz,gZ,rX,rS,cX,dn,dE,dV,ym,rZ,d9,cW,ih,ih,cT],p [bj,d,j,c,h,bl,b,o,e,g,f,b6,w,b7,cr,cx,cI,l6,bX] [12,eL,e7,gA,hz,gZ,rX,rS,cX,dn,dE,dV,ym,rZ,d9,cW,ih,ih,cT],p [bj,d,j,c,h,bl,b,o,e,g,f,b6,w,b7,cr,cx,cI,iW,bX] [12,eL,e7,gA,hz,gZ,rX,rS,cX,dn,dE,dV,397038612,rZ,d9,cW,ih,ih,cT],p [bj,d,j,c,h,bl,b,o,e,g,f,b6,w,b7,l6,cr,cx,cI,bX] [12,eL,e7,gA,hz,gZ,rX,rS,cX,dn,dE,dV,ym,rZ,ih,d9,cW,ih,cT],p [bj,d,j,c,b,o,e,g,f,I,b6,bm,b7,gD,eE,z,cx,cI,iZ] [2,hN,1333506400,936250514,398492417,374013507,dM,dl,426965256,663016938,413196248,884508058,197834975,322027792,gM,244552160,hw,gM,hR],p [bj,j,c,b,o,e,g,I,i,W,V,b7,yT,bP,qZ,hc,dy,oC,dK] [6,qv,oK,j7,j6,gz,hr,t7,jb,lX,ij,fG,iv,841705572,ip,iI,2669075531,1875132809,173718864],p [bj,j,c,b,o,e,g,f,i,bm,V,b7,gD,bP,qZ,hc,gn,U7,dK] [6,3728162556,3428545914,j7,j6,gz,hr,552216381,728679387,2925880818,ij,fG,2412270244,841705572,ip,iI,iv,cT,173718864],p [bI,d,l,j,c,b,y,g,f,Mp,d1,l9,r,be,b8,b5,fX,Mq,Mr] [4,cH,cL,ya,7099522968,cY,cN,dk,dG,eK,cM,-1280368745,cJ,cP,yh,dO,eK,eK,iM],p [bf,r,bb,j,c,h,b,o,e,g,f,I,bt,V,w,fB,i1,dJ,yZ] [20,j2,jT,rT,re,10356568292,w3,iM,jq,h2,tr,xl,eU,jC,12902205416,yu,jd,eU,jz],p [bf,r,bb,j,c,h,b,o,e,g,I,i,bt,V,w,fB,i1,dJ,bi] [20,j2,jT,rT,re,10356568292,w3,iM,jq,h2,Bw,tr,eU,jC,12902205416,yu,jd,eU,jz],p [bf,r,j,c,h,bU,b,o,e,g,f,bt,V,w,x,cy,dJ,ck,bi] [60,lN,qw,qf,zF,xl,q4,q3,og,hp,oQ,lu,A7,38706616248,xM,lW,qg,lL,lq],p [bf,r,bb,j,c,h,bU,b,o,e,g,f,bt,x,cy,dJ,bP,bo,bi] [60,lN,lL,qw,qf,zF,xl,q4,q3,og,hp,oQ,lu,xM,lW,qg,38706616248,-14146667280,lq],p [bf,r,bb,j,c,h,bU,b,o,e,g,f,bt,x,cy,dJ,bJ,bK,bi] [60,lN,lL,qw,qf,zF,xl,q4,q3,og,hp,oQ,lu,xM,lW,qg,-33991060488,jC,lq],p [bf,r,bb,j,c,h,bU,b,o,e,g,f,bt,x,cy,dJ,e3,dw,bi] [60,lN,lL,qw,qf,zF,xl,q4,q3,og,hp,oQ,lu,xM,lW,qg,24559948968,A7,lq],p [bf,d,bb,j,c,b,e,g,bp,w,wD,gp,fz,N,bi,dJ,b8,di,wx] [28,6601778064,1247382724,23388136180,17374230312,8172072976,3744215972,702972172,20713928368,8229066472,iM,440986789,191465904,1435128044,623989324,14397267992,14443166092,6273233176,14397267992],p [bf,bb,j,c,h,bU,b,o,e,g,i,bt,fz,bv,N,bi,dJ,bx,bo] [60,lL,qw,qf,2589200212,Bw,q4,q3,og,hp,oQ,5833901440,lW,2518145859,lN,lq,qg,-38706616248,-14146667280]]
@[reducible] def c41:List FQ.C:=[p [bf,bb,j,c,h,bU,b,o,e,g,i,bt,fz,bv,N,bi,dJ,bJ,bK] [60,lL,qw,qf,2589200212,Bw,q4,q3,og,hp,oQ,5833901440,lW,2518145859,lN,lq,qg,-33991060488,jC],p [bf,bb,j,c,h,bU,b,o,e,g,i,bt,fz,bv,N,bi,dJ,e3,dw] [60,lL,qw,qf,2589200212,Bw,q4,q3,og,hp,oQ,5833901440,lW,2518145859,lN,lq,qg,24559948968,A7],p [bf,bb,j,c,b,o,e,g,f,fz,bv,N,bi,dJ,cw,wC,b5,bx,bo] [20,jT,rT,re,w3,iM,jq,h2,tr,jd,yu,j2,jz,eU,zy,r2,lu,-12902205416,-4715555760],p [bf,bb,j,c,b,o,e,g,f,fz,bv,N,bi,dJ,cw,wC,b5,bJ,bK] [20,jT,rT,re,w3,iM,jq,h2,tr,jd,yu,j2,jz,eU,zy,r2,lu,-11330353496,1571851920],p [bf,bb,j,c,b,o,e,g,f,fz,bv,N,bi,dJ,cw,wC,b5,e3,dw] [20,jT,rT,re,w3,iM,jq,h2,tr,jd,yu,j2,jz,eU,zy,r2,lu,Ig,jC],p [bf,r,bb,j,c,br,b,e,fY,i,W,bt,V,cB,db,dB,fz,bV,bi] [4,cL,cJ,3832489056,9701228904,5714868412,cY,cN,dk,dG,865506500,dk,cH,1994813064,562621176,D9,cM,841033563,cP],p [bf,r,bb,j,c,br,b,e,f,fY,W,bt,V,cB,db,dB,i7,be,bi] [4,cL,cJ,3832489056,7908876568,3922516076,cY,cN,dG,dk,2657858836,dk,cH,1994813064,562621176,D9,758976747,cM,cP],p [bf,r,bb,j,c,br,b,e,f,fY,W,bt,V,cB,db,dB,bw,cy,bi] [4,cL,cJ,3832489056,7908876568,3922516076,cY,cN,dG,dk,2657858836,dk,cH,1994813064,562621176,D9,758976747,cM,cP],p [bf,d,j,c,b,o,e,g,I,i,W,w,bD,N,f3,l2,l3,dK,fZ] [3,h5,hH,iG,h4,ga,fK,ft,ry,fN,gQ,D2,eT,fE,fD,fe,fI,fe,fM],p [bf,d,j,c,b,o,e,g,I,i,W,w,bD,N,f3,l3,dK,l2,fZ] [3,h5,hH,iG,h4,ga,fK,ft,ry,fN,gQ,D2,eT,fE,fD,fI,fe,fe,fM],p [bf,d,j,c,b,o,e,g,I,i,W,w,bD,l4,cr,ck,l5,dK,lb] [3,h5,hH,iG,h4,ga,fK,ft,ry,fN,gQ,D2,eT,fe,fE,fD,fI,fe,fM],p [bf,d,j,c,b,o,e,g,I,i,W,w,bD,cr,ck,l5,dK,l4,lb] [3,h5,hH,iG,h4,ga,fK,ft,ry,fN,gQ,D2,eT,fE,fD,fI,fe,fe,fM],p [bf,d,j,c,b,o,e,g,I,i,W,bD,z,cr,gi,dQ,dK,iW,gm] [3,h5,hH,iG,h4,ga,fK,ft,ry,fN,gQ,eT,AW,fE,fD,fI,fe,fe,fM],p [bf,d,j,c,b,o,e,g,bp,i,bD,z,gj,oy,dQ,dK,lc,b8,iW] [3,h5,hH,iG,h4,ga,fK,ft,875085216,fN,eT,AW,fE,fD,fI,fe,fM,gQ,fe],p [bf,d,j,c,b,o,e,g,f,bD,z,gj,oy,dQ,dK,lc,cw,b5,iW] [3,h5,hH,iG,h4,ga,fK,ft,fN,eT,AW,fE,fD,fI,fe,fM,gQ,AX,fe],p [bf,d,r,bb,j,c,h,b,e,g,f,i,bt,w,qW,cl,es,b2,lb] [20,jC,j2,jT,14397066524,3175184376,2275960676,16226547632,jq,h2,2119340908,2361539932,3357527752,Ig,iM,r2,1249666033,jd,jz]]
@[reducible] def c42:List FQ.C:=[p [bf,d,j,c,h,b,e,g,f,i,bt,w,qW,cl,et,N,f3,bN,gm] [20,jC,14397066524,3175184376,2275960676,16226547632,jq,h2,2119340908,2361539932,3357527752,Ig,iM,r2,1249666033,j2,jT,jd,jz],p [bf,d,r,j,c,b,o,e,g,bp,w,cl,cq,ck,bX,fZ,b8,di,wx] [20,jC,j2,rT,re,w3,iM,jq,h2,lu,Ig,r2,1249666033,jT,jd,jz,zy,tr,eU],p [bf,d,r,c,b,e,f,fY,t,cl,z,cq,ck,bX,fZ,cw,wC,b5,h8] [4,cH,cL,9680349796,cY,cN,dG,dk,5693989304,D9,10469589512,-758976747,cJ,cM,cP,986810204,3665408052,dO,10089099536],p [bf,d,bb,j,b,e,fY,W,bt,t,de,cl,ba,z,bs,N,be,oA,bi] [324,76392003312,14434000092,271907810112,1058384880,43325927676,4101599520,49601589384,49920075200,76349233388,Jy,JQ,91318465544,JR,-93739458555,16606481652,2215534032,4032792756,7220447892],p [bf,d,bb,h,br,b,e,i,t,cl,z,bs,N,be,A,zb,iY,bi,IF] [20,jC,jT,319140538204,165039116924,65332400,jq,7397831560,117511054500,112389378040,239468377160,-45185651495,j2,jd,t6,69994364320,4239501372,jz,7976879764],p [bf,d,bb,bU,b,e,i,de,cl,z,bs,N,be,A,zb,iY,bi,b8,oB] [36,w6,rA,17239044704,rj,tw,13316096808,6691594588,24238955312,48152850216,-9542254815,rJ,lF,5250511296,16884109432,451910682,w0,43243086140,8927544560],p [bf,d,bb,j,h,bU,b,e,i,cl,ba,z,bs,N,be,A,bi,IG,yO] [4,cH,cJ,4495534828,4093343980,132798376,cY,cN,oT,-132798376,2693535872,2672327464,Jk,cL,cM,ye,cP,dk,4405987096],p [bf,d,bb,j,c,b,e,f,cl,ba,z,bs,N,be,iY,bi,cw,wC,b5] [12,dm,d7,lr,4882719820,eM,d5,hC,3618588712,10089099536,xd,-3180751605,d8,da,jg,cZ,-20313999620,2112219772,yw],p [bf,d,bb,j,c,b,e,i,de,dH,z,bs,N,be,A,qX,b8,bi,dj] [60,A7,lL,30628897376,13852500240,195997200,og,22193494680,2510614900,16720426128,100908108152,-15903758025,lN,lW,8750852160,qE,115275682020,lq,30980036688],p [bf,d,bb,h,br,b,e,i,t,de,cl,z,bs,N,be,A,lg,lh,bi] [12,dm,d7,yA,xX,eM,d5,iA,16422870632,wQ,xC,xv,-4687120545,d8,da,hu,yf,fl,cZ],p [bf,d,bb,j,h,b,e,i,t,de,cl,z,bs,N,be,A,lg,lh,bi] [12,dm,d7,xX,yA,eM,d5,iA,21009771456,wQ,xC,xv,-4687120545,d8,da,hu,yf,fl,cZ],p [bf,d,r,bb,j,b,e,fY,W,bt,t,de,cl,ba,z,bw,fA,oA,bi] [324,76392003312,16606481652,14434000092,271907810112,1058384880,43325927676,4101599520,49601589384,49920075200,76349233388,Jy,JQ,91318465544,JR,93739458555,2215534032,4032792756,7220447892],p [bf,d,r,bb,j,h,bU,b,e,i,cl,ba,z,bw,fA,A,zb,iY,bi] [12,dm,d8,d7,3721164844,5665840160,2770500048,eM,d5,iA,3618588712,5206379716,xd,BN,da,hu,4882719820,jg,cZ],p [bf,d,r,bb,j,c,bU,b,e,i,de,cl,z,bw,fA,A,qX,b8,bi] [12,dm,d8,d7,12961161536,1344538992,1425961056,eM,d5,iA,6550918708,16720426128,xd,BN,da,hu,jg,23055136404,cZ],p [bf,d,r,bb,j,h,b,e,i,t,de,cl,z,bw,fA,A,lg,lh,bi] [12,dm,d8,d7,xX,yA,eM,d5,iA,21009771456,wQ,xC,xv,4687120545,da,hu,yf,fl,cZ],p [bf,d,r,bb,h,br,b,e,i,t,de,cl,z,bw,fA,A,lg,lh,bi] [12,dm,d8,d7,yA,xX,eM,d5,iA,16422870632,wQ,xC,xv,4687120545,da,hu,yf,fl,cZ],p [bf,d,r,bb,j,br,b,e,fY,W,bt,de,cl,ba,z,cy,cU,oA,bi] [324,76392003312,16606481652,14434000092,195558576724,76349233388,1058384880,43325927676,4101599520,49601589384,49920075200,Jy,JQ,91318465544,JR,2215534032,93739458555,4032792756,7220447892],p [bf,d,r,bb,j,h,bU,b,e,i,cl,ba,z,cy,cU,A,zb,iY,bi] [12,dm,d8,d7,3721164844,5665840160,2770500048,eM,d5,iA,3618588712,5206379716,xd,da,BN,hu,4882719820,jg,cZ],p [bf,d,r,bb,j,c,bU,b,e,i,de,cl,z,cy,cU,A,qX,b8,bi] [12,dm,d8,d7,12961161536,1344538992,1425961056,eM,d5,iA,6550918708,16720426128,xd,da,BN,hu,jg,23055136404,cZ],p [bf,d,r,bb,j,h,b,e,i,t,de,cl,z,cy,cU,A,lg,lh,bi] [12,dm,d8,d7,xX,yA,eM,d5,iA,21009771456,wQ,xC,xv,da,4687120545,hu,yf,fl,cZ],p [bf,r,bb,j,c,b,e,g,f,i,bt,de,qW,cl,ba,bx,bo,bN,qY] [42,2152692066,1871074086,33050116390,16482293664,23578555350,5616323958,1054458258,5474798211,3935051553,7733596482,2432320649,11720678655,J4,3883020933,-13098371804,-9902667096,287198856,935983986],p [bf,r,bb,j,c,b,e,g,f,i,bt,de,qW,cl,ba,bJ,bK,bN,qY] [42,2152692066,1871074086,33050116390,16482293664,23578555350,5616323958,1054458258,5474798211,3935051553,7733596482,2432320649,11720678655,J4,3883020933,-9797482772,3300889032,287198856,935983986],p [bf,r,bb,j,c,b,e,g,f,i,bt,de,qW,cl,ba,e3,dw,bN,qY] [42,2152692066,1871074086,33050116390,16482293664,23578555350,5616323958,1054458258,5474798211,3935051553,7733596482,2432320649,11720678655,J4,3883020933,3195704708,9902667096,287198856,935983986],p [bh,d,q,c,h,bl,b,o,e,g,f,b6,w,b7,N,eS,cI,l2,be] [10,tm,rt,tB,rK,tf,t3,rI,1000,rY,tn,t1,DQ,gP,yd,t5,ie,ie,rv],p [bh,d,q,c,h,bl,b,o,e,g,f,b6,w,b7,cr,eO,cI,l4,bX] [10,tm,rt,tB,rK,tf,t3,rI,1000,rY,tn,t1,DQ,gP,yd,t5,ie,ie,rv]]
@[reducible] def c43:List FQ.C:=[p [bh,d,q,c,h,bl,b,o,e,g,f,b6,w,b7,cr,cx,cI,l6,bX] [10,tm,rt,tB,rK,tf,t3,rI,1000,rY,tn,t1,DQ,gP,yd,t5,ie,ie,rv],p [bh,d,q,c,h,bl,b,o,e,g,f,b6,w,b7,cr,cx,cI,iW,bX] [10,tm,rt,tB,rK,tf,t3,rI,1000,rY,tn,t1,312600308,gP,yd,t5,ie,ie,rv],p [bh,d,q,c,h,bl,b,o,e,g,f,b6,w,b7,l6,cr,cx,cI,bX] [10,tm,rt,tB,rK,tf,t3,rI,1000,rY,tn,t1,DQ,gP,ie,yd,t5,ie,rv],p [bh,d,q,c,bl,b,o,e,g,f,I,cS,t,b7,eE,z,cx,cI,iZ] [6,hy,5089198108,5084159266,1377880056,ii,ia,cD,fg,io,2805648452,3832858768,3578574308,651306889,gV,734275020,ht,gV,hT],p [bh,q,c,b,o,e,g,bp,i,V,t,b7,yT,bP,qZ,hc,dy,oC,dK] [6,qd,qp,ii,ia,cD,fg,fq,io,hy,o3,fH,gV,930062856,hT,ht,2544170030,2016129056,520492734],p [bh,q,c,b,o,e,g,f,i,bm,V,t,b7,bP,qZ,hc,dy,gn,dK] [6,7973222840,qp,ii,ia,cD,fg,166448174,69435472,4721198140,hy,o3,fH,930062856,hT,ht,cz,gV,520492734],p [bk,d,q,c,h,bl,b,o,e,g,f,b6,w,b7,N,eS,cI,l2,be] [60,rM,w7,t8,rk,rN,rD,rh,6000,jh,rV,rx,D8,rs,xH,tC,fR,fR,t0],p [bk,d,q,c,h,bl,b,o,e,g,f,b6,w,b7,cr,eO,cI,l4,bX] [60,rM,w7,t8,rk,rN,rD,rh,6000,jh,rV,rx,D8,rs,xH,tC,fR,fR,t0],p [bk,d,q,c,h,bl,b,o,e,g,f,b6,w,b7,cr,cx,cI,l6,bX] [60,rM,w7,t8,rk,rN,rD,rh,6000,jh,rV,rx,D8,rs,xH,tC,fR,fR,t0],p [bk,d,q,c,h,bl,b,o,e,g,f,b6,w,b7,cr,cx,cI,iW,bX] [60,rM,w7,t8,rk,rN,rD,rh,6000,jh,rV,rx,1643069112,rs,xH,tC,fR,fR,t0],p [bk,d,q,c,h,bl,b,o,e,g,f,b6,w,b7,l6,cr,cx,cI,bX] [60,rM,w7,t8,rk,rN,rD,rh,6000,jh,rV,rx,D8,rs,fR,xH,tC,fR,t0]]
@[reducible] def c44:List FQ.C:=[p [bk,d,q,c,bl,b,o,e,g,f,b6,bm,t,b7,eE,z,cx,cI,iZ] [3,r9,4666109699,2293236493,528009985,Ih,DG,e9,ob,fb,164405027,1844857851,1499217898,319141107,jk,332346243,lJ,jk,lp],p [bk,q,c,b,o,e,g,bp,i,V,t,b7,yT,bP,qZ,hc,dy,oC,dK] [6,gW,hM,rC,rg,cD,ff,fp,eW,ez,fL,rH,dY,885417162,dF,e0,2844586889,1969489187,154295982],p [bk,q,c,b,o,e,g,f,I,cS,V,t,b7,bP,qZ,hc,dy,gn,dK] [3,1733626805,2919251528,Ih,DG,e9,ob,fb,2293320454,2315696693,r9,2586842941,jS,442708581,lp,lJ,dF,jk,77147991]]
@[reducible] def c45:List FQ.C:=[p [bq,d,q,c,h,bU,b,o,e,g,f,bt,w,b7,N,f3,l3,eh,Mx,fZ] [15,yg,xo,wN,xi,y1,xh,xL,y4,tl,y8,tq,DR,gu,yl,yn,x5,im,im,y3],p [bq,d,q,c,h,bU,b,o,e,g,f,bt,w,b7,cr,ck,l5,eh,My,lb] [15,yg,xo,wN,xi,y1,xh,xL,y4,tl,y8,tq,DR,gu,yl,yn,x5,im,im,y3],p [bq,d,q,c,h,bU,b,o,e,g,f,bt,w,b7,cr,gi,dQ,eh,z3,gm] [15,yg,xo,wN,xi,y1,xh,xL,y4,tl,y8,tq,DR,gu,yl,yn,x5,im,im,y3],p [bq,d,q,c,h,bU,b,o,e,g,f,bt,b7,z,cr,gi,dQ,eh,oz,gm] [15,yg,xo,wN,xi,y1,xh,xL,y4,tl,y8,tq,gu,2800348677,yl,yn,x5,im,im,y3],p [bq,d,q,c,h,bU,b,o,e,g,f,bt,w,b7,z3,cr,gi,dQ,eh,gm] [15,yg,xo,wN,xi,y1,xh,xL,y4,tl,y8,tq,DR,gu,im,yl,yn,x5,im,y3],p [bq,d,q,U,e,g,bp,bt,t,bD,z,cr,gi,dQ,f6,oz,gm,Mz,b8,oA] [18,qB,18646626031,q1,qs,tY,6400724027,1830897305,7600361158,-23371805980,14465745702,qK,qL,oX,19531696892,19531696892,qq,30831772452,20118054897,gX],p [bq,d,q,c,bc,o,e,g,f,I,bt,cv,t,b7,gI,i4,z,dQ,eh,lc] [3,gq,1572267298,5991877283,1793961862,352469124,g3,fO,fa,30663738,624677496,I9,2497081016,98312638,g4,g5,1161602625,fJ,156169374,g2],p [bq,q,c,b,o,e,g,bp,i,V,t,bD,eE,gk,bP,lf,gJ,dK,iW,f6] [3,1113574930,3990434011,ls,iC,g3,fO,lU,fa,gq,2955773384,r6,g4,g5,571998012,g2,fJ,1455423035,1093922783,86983533],p [bq,q,c,bc,o,e,g,f,i,cv,t,bD,gk,bP,lf,gJ,gn,iX,f6,bo] [1,184779750,2486838587,923679050,ri,jv,dN,3994739,362184722,ls,1171669688,-109913194,jE,190666004,ju,jW,jD,73319642,fJ,-396340163],p [bq,q,c,bc,o,e,g,f,i,cv,t,bD,gk,lf,gJ,gn,iX,f6,bJ,bK] [3,554339250,7460515761,2771037150,352469124,g3,fO,11984217,1086554166,419426760,3515009064,-329739582,g5,g2,fJ,g4,219958926,86983533,-175657849,lV],p [bq,q,c,hb,U,o,e,g,i,cv,V,t,gD,gk,ld,wu,f6,gn,dK,dw] [1,1079380118,1335685741,337729060,109913194,7576514,jv,dN,gX,rq,205674159,277069320,667126572,jE,ju,jW,cF,jD,33870527,190666004],p [bj,j,c,h,bl,b,o,e,g,f,b6,V,b7,N,eE,bP,oD,oE,cI,z8] [12,e7,gA,hz,gZ,rX,rS,cX,dn,dE,dV,eL,rZ,229646535,390147837,Ia,cT,cW,1358238909,347437728],p [bj,j,c,h,bl,b,o,e,g,f,b6,bm,V,b7,eE,bP,oD,oE,cI,f6] [18,19826531376,9400368786,2567502098,5189272654,3586431753,3366121563,180000,452482416,3842687304,4338040010,135598746,551679588,3716696919,929691558,12052429380,726068304,173718864,2381828166,521156592],p [bj,j,c,br,b,o,e,g,f,I,b6,V,b7,eE,bP,wz,hc,f6,oz,cI] [2,2218014458,872236386,103596896,398492417,374013507,dM,dl,426965256,473384336,644821400,hN,275043359,gM,925389924,hR,hw,410246965,248898453,161205350],p [bj,j,c,b,o,e,g,f,I,b6,bm,V,b7,gD,eE,bP,wz,hc,wA,cI] [2,1449318976,820437938,398492417,374013507,dM,dl,426965256,1242079818,644821400,768695482,hN,275043359,51798448,gM,925389924,hR,hw,cg,161205350],p [bf,d,j,c,h,bU,b,o,e,g,i,bt,w,bD,N,f3,l3,eh,Mx,fZ] [30,tQ,td,rF,wY,x3,wT,wS,tp,qE,tO,t6,zL,yp,rw,wZ,rO,iz,iz,tN]]
@[reducible] def c46:List FQ.C:=[p [bf,d,j,c,h,bU,b,o,e,g,i,bt,w,bD,cr,ck,l5,eh,My,lb] [30,tQ,td,rF,wY,x3,wT,wS,tp,qE,tO,t6,zL,yp,rw,wZ,rO,iz,iz,tN],p [bf,d,j,c,h,bU,b,o,e,g,i,bt,w,bD,cr,gi,dQ,eh,z3,gm] [30,tQ,td,rF,wY,x3,wT,wS,tp,qE,tO,t6,zL,yp,rw,wZ,rO,iz,iz,tN],p [bf,d,j,c,h,bU,b,o,e,g,i,bt,bD,z,cr,gi,dQ,eh,oz,gm] [30,tQ,td,rF,wY,x3,wT,wS,tp,qE,tO,t6,yp,4877228568,rw,wZ,rO,iz,iz,tN],p [bf,d,j,c,h,bU,b,o,e,g,i,bt,w,bD,z3,cr,gi,dQ,eh,gm] [30,tQ,td,rF,wY,x3,wT,wS,tp,qE,tO,t6,zL,yp,iz,rw,wZ,rO,iz,tN],p [bf,d,j,c,bU,b,o,e,g,f,I,bt,bm,w,bD,gI,i4,dQ,eh,lc] [3,h5,2428196399,1310986910,232648633,1033200058,1023400198,fK,ft,fN,1475101771,916998839,943454722,95851782,372417731,fE,fD,fI,287411868,fM],p [bf,j,c,b,o,e,g,I,i,W,V,bD,eE,gk,bP,lf,gJ,dK,iW,f6] [3,hH,iG,h4,ga,fK,ft,ry,fN,gQ,h5,eT,fE,fD,434556114,fM,fI,1368224309,947100443,61542612],p [bf,j,c,b,o,e,g,f,i,bm,bD,gD,gk,bP,lf,gJ,gn,iX,f6,bo] [12,7440534282,7077945318,hA,eK,d5,fl,1272864669,1415663835,6046070202,-1576055668,4899724270,d7,1738224456,cZ,da,d8,1069440588,lF,-2829333456],p [bf,j,c,b,o,e,g,bp,i,bD,gk,lf,gJ,gn,iX,f6,bJ,bK,b8,oz] [3,hH,iG,h4,ga,fK,ft,875085216,fN,eT,fD,fM,fI,fE,267360147,fe,J9,rW,gQ,1368224309],p [bf,c,bc,b,e,g,f,I,bm,bD,gk,ld,wu,wA,bJ,bK,b8,gn,iX,qT] [1,650997035,256083823,3266620,A1,xw,AZ,384100551,1123883707,Jk,44549383,22285333,6838068,xT,-66259442,78592596,1670199877,51254573,65063587,ga],p [bf,j,h,b,o,e,g,cV,i,bm,b7,gk,ld,wu,wA,bJ,bK,gn,iX,qU] [6,4396239742,1844286098,1693982385,1674382665,802331994,jg,596892068,1344264252,hu,1291988675,267296298,x0,41028408,cZ,-397556652,xZ,307527438,390381522,5058007776]]
@[reducible] def c47:List FQ.C:=[p [bf,j,c,b,o,e,g,f,bD,gk,lf,gJ,gn,iX,f6,bJ,bK,cw,b5,oz] [3,hH,iG,h4,ga,fK,ft,fN,eT,fD,fM,fI,fE,267360147,fe,J9,rW,gQ,AX,1368224309],p [bf,j,c,b,o,e,g,f,bD,gk,ld,wu,wA,bJ,bK,cw,b5,gn,iX,yS] [3,512117279,3404089104,h4,ga,fK,ft,fN,eT,fD,fM,fI,x0,J9,rW,gQ,AX,fE,195190761,2859533842],p [bf,j,c,b,o,e,g,f,i,bm,V,bD,gD,gk,lf,gJ,gn,iX,f6,dw] [12,7440534282,7077945318,hA,eK,d5,fl,1272864669,1415663835,6046070202,1091109000,-1576055668,4899724270,d7,cZ,da,d8,1069440588,lF,1738224456],p [bh,q,c,h,bl,b,o,e,g,f,b6,V,b7,N,eE,bP,oD,oE,cI,z8] [10,rt,tB,rK,tf,t3,rI,1000,rY,tn,t1,tm,gP,215224798,358891892,6818531096,rv,t5,664843492,867487890],p [bh,q,c,b,o,e,g,f,I,b6,cS,V,t,b7,eE,bP,oD,oE,cI,f6] [6,8180407124,2482472810,ii,ia,cD,fg,io,4612556404,2112163896,1568066900,hy,487365292,896068169,gV,3042226752,hT,ht,528040974,520492734],p [bh,q,c,h,bl,b,o,e,g,f,b6,V,b7,eE,gI,bP,oD,oE,dK,z8] [14,20224802304,6746006742,1895997360,4284462492,4013815771,2513566783,1400,367950716,550395174,3780053732,527247364,3136203661,2117356,801646010,10234662888,214166120,404827682,430449596,2016129056],p [bh,q,c,bl,b,o,e,g,f,b6,cv,cS,V,b7,eE,bP,wz,hc,wA,cI] [26,37560347136,13114256018,9212810388,6591021545,3804844853,2600,683337044,1022162466,5779877244,1726415488,997126072,979173676,6117357119,1492703394,19022960008,397737080,751822838,795474160,3748171908],p [bk,q,c,h,bl,b,o,e,g,f,b6,V,b7,N,eE,bP,oD,oE,cI,z8] [60,w7,t8,rk,rN,rD,rh,6000,jh,rV,rx,rM,rs,1297288227,2164786833,39651613164,t0,tC,7453688793,1542959820],p [bk,q,c,h,bl,b,o,e,g,f,b6,V,b7,eE,gI,bP,oD,oE,cI,f6] [42,60486576444,20409633714,6207032834,12722863228,11550657846,8014633704,4200,1100437044,1646077734,10911007016,1415364720,9114662190,2206236189,217216353,29831790378,1851115686,360023958,5908467561,1297288227],p [bk,q,c,b,o,e,g,f,I,b6,V,t,b7,eE,bP,wz,hc,f6,oz,cI] [2,2712873166,833937712,550031326,381649224,200,y5,78384654,443298664,667337984,jK,167439998,281336730,ln,962477038,oh,ly,443512637,267215905,166834496],p [bk,q,c,bl,b,o,e,g,f,b6,cS,V,t,b7,eE,bP,wz,hc,f6,cI] [3,3313228607,2006987710,756081142,Ih,DG,e9,ob,fb,244925834,801647715,r9,1007241139,422005095,jk,1443715557,lp,lJ,dF,250251744]]
@[reducible] def c48:List FQ.C:=[p [bq,q,c,h,bU,b,o,e,g,f,bt,cS,V,b7,gI,i4,bP,ld,z5,eh,MA] [3,4069348314,2230617387,237037676,993037600,374583171,727052295,g3,fO,fa,800897540,94921236,gq,363204129,g4,g5,2365933152,g2,fJ,361500252,86983533],p [bq,q,c,bc,bU,b,o,e,g,f,bt,V,t,bD,gI,i4,bP,ld,z5,eh,wy] [3,3905754638,2663099365,500844390,581822644,621809256,974278380,g3,fO,fa,w8,gq,163593676,494452170,g4,g5,2017999020,g2,fJ,361500252,86983533],p [bq,q,c,bU,b,o,e,g,f,bt,V,t,bD,gI,i4,bP,z6,gJ,wy,MB,eh] [3,3274568798,2477847895,108433264,464012796,816481920,g3,fO,fa,w8,gq,794779516,178859250,g4,g5,1544609640,g2,fJ,731896878,526566000,243152907],p [bq,q,c,b,o,e,g,f,I,bt,cS,V,b7,gD,gI,i4,bP,z6,gJ,wy,eh] [1,1356449438,675413835,124861057,242350765,jv,dN,gX,581739180,324203876,236652958,lV,29809875,114391042,jD,jE,514869880,ju,jW,cF,81050969],p [bf,j,c,h,bU,b,o,e,g,f,bt,V,b7,f3,gI,i4,bP,ld,z5,eh,MA] [30,td,rF,5775480946,9759371492,8469911925,8371913325,tp,qE,tO,7397831560,tQ,xM,537364017,rw,799117473,19353308124,tN,rO,3673874643,615426120],p [bf,j,c,h,bU,b,o,e,g,f,bt,V,bD,gI,i4,UO,bP,ld,z5,eh,wy] [21,23601557847,11388690378,3183054235,6186723224,8338291410,8269692390,2808161979,527229129,4704924882,5178482092,4951333548,4818706125,1076346033,828971310,106565733,14407098114,467991993,143599428,2841301329,537364017],p [bf,j,c,h,bU,b,o,e,g,f,bt,V,bD,gI,i4,bP,z6,gJ,wy,MB,eh] [3,hH,1475100542,151011581,656034764,1115256874,1105457014,fK,ft,fN,739783156,h5,536531363,fE,fD,1830374034,fM,fI,266585321,132873323,348954480],p [bf,j,c,bU,b,o,e,g,f,I,bt,bm,V,bD,gI,i4,bP,z6,gJ,UP,eh] [3,2838480479,1475100542,807046345,1115256874,1105457014,fK,ft,fN,80135899,588771575,533170642,h5,536531363,fE,fD,1830374034,fM,fI,x0,348954480]]
end _F626_0
private theorem _k0:FQ.allOk 1 _F626_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F626_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F626_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F626_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F626_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F626_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F626_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F626_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 10 _F626_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _F626_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 14 _F626_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _F626_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 15 _F626_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 15 _F626_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 15 _F626_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F626_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F626_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F626_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _F626_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _F626_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _F626_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 16 _F626_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 16 _F626_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 16 _F626_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 16 _F626_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 16 _F626_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 16 _F626_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 17 _F626_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 17 _F626_0.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 17 _F626_0.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 17 _F626_0.c30=true:=by decide +kernel
private theorem _k31:FQ.allOk 17 _F626_0.c31=true:=by decide +kernel
private theorem _k32:FQ.allOk 17 _F626_0.c32=true:=by decide +kernel
private theorem _k33:FQ.allOk 17 _F626_0.c33=true:=by decide +kernel
private theorem _k34:FQ.allOk 17 _F626_0.c34=true:=by decide +kernel
private theorem _k35:FQ.allOk 17 _F626_0.c35=true:=by decide +kernel
private theorem _k36:FQ.allOk 17 _F626_0.c36=true:=by decide +kernel
private theorem _k37:FQ.allOk 17 _F626_0.c37=true:=by decide +kernel
private theorem _k38:FQ.allOk 18 _F626_0.c38=true:=by decide +kernel
private theorem _k39:FQ.allOk 18 _F626_0.c39=true:=by decide +kernel
private theorem _k40:FQ.allOk 18 _F626_0.c40=true:=by decide +kernel
private theorem _k41:FQ.allOk 18 _F626_0.c41=true:=by decide +kernel
private theorem _k42:FQ.allOk 18 _F626_0.c42=true:=by decide +kernel
private theorem _k43:FQ.allOk 18 _F626_0.c43=true:=by decide +kernel
private theorem _k44:FQ.allOk 18 _F626_0.c44=true:=by decide +kernel
private theorem _k45:FQ.allOk 19 _F626_0.c45=true:=by decide +kernel
private theorem _k46:FQ.allOk 19 _F626_0.c46=true:=by decide +kernel
private theorem _k47:FQ.allOk 19 _F626_0.c47=true:=by decide +kernel
private theorem _k48:FQ.allOk 20 _F626_0.c48=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalG256At512x65_5:MixRules62 .aux 512 ⟨1865435965,1747946257,-1641628520,484701530,871754878,-1356449388,-7576514,0,396340163,2712898826,24678674,366179461,-803652539,3471623153,47180442,4876016,9664837⟩ 34221813:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have n9:=h.pay.floor;have Q0:=h.pay.pos;have Q1:=h.q.he.1;have Q2:=h.q.he.2;have Q3:=h.q.hv.1;have Q4:=h.q.hv.2;have Q5:=h.q.hc;have Q6:=h.q.hL;have Q7:=h.q.hi;have F0:=h.q.hX;have F2:=h.limit;have F3:=h.cz;have F4:=h.bi;have F5:=h.b0;have F6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m2,m7,k3,p5⟩|⟨m2,m7⟩|⟨m2,m7⟩|⟨m2,m7⟩|⟨m2,m7⟩
  ·rcases compatibleZero67x0 (mix) m2 (by decide) with ⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩
   ·exact FQ.g16 _k19 8 Q5 Q7 F4 F3 Q0 n7 un ue ezr erz kz m2 m7 k3 p5 u0
   ·exact FQ.g16 _k19 9 Q5 Q7 F4 Q0 n7 un ue ezr erz kz m2 m7 k3 p5 u0 k6
  ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩
   ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g17 _k28 13 Q5 Q6 F0 Q1 Q3 Q4 h.q.hr F4 F3 n9 av ezr erz m2 m7 m8 m4
    ·exact FQ.g17 _k28 14 Q5 Q6 F0 Q1 Q3 Q4 h.q.hr F4 n9 av ezr erz m2 m7 m8 m4 u3
   ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g17 _k28 15 Q5 Q6 F0 Q2 Q7 F4 F3 F2 n7 ut rb ez ezr m2 m7 m8 m4
    ·exact FQ.g17 _k28 16 Q5 Q6 F0 Q2 Q7 F4 F2 n7 ut rb ez ezr m2 m7 m8 m4 u3
   ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g17 _k28 17 Q5 Q6 F0 Q1 Q7 Q3 F4 F3 F2 n7 ut ezr erz m2 m7 u0 m4
    ·exact FQ.g17 _k28 18 Q5 Q6 F0 Q1 Q7 Q3 F4 F2 n7 ut ezr erz m2 m7 u0 m4 u3
   ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g17 _k28 19 Q5 Q6 F0 Q2 Q7 Q3 F4 F3 F2 n7 un ezr erz m2 m7 u0 m4
    ·exact FQ.g17 _k28 20 Q5 Q6 F0 Q2 Q7 Q3 F4 F2 n7 un ezr erz m2 m7 u0 m4 u3
   ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g17 _k28 21 Q5 Q6 F0 Q3 h.q.ha F4 F3 n7 re ut ue erz m2 m7 u2 u0 m4
    ·exact FQ.g17 _k28 22 Q5 Q6 F0 Q3 h.q.ha F4 n7 re ut ue erz m2 m7 u2 u0 m4 u3
   ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·rcases h.noGPay with m3|⟨m3,m6⟩|m3
     ·exact _P fun z=>FQ.f8 _k6 0 Q1 Q3 Q4 F5 F6 az hz.hw m2 m3
     ·exact _P fun z=>FQ.f1 _k0 0 m0 m3
     ·rcases step53 w (-16) with m5|m5
      ·exact FQ.g17 _k28 23 Q5 Q6 F0 Q7 F4 F3 F2 n7 un ue ezr m2 m7 u0 m4 m3 m5
      ·rcases step53 p (2009) with u1|u1
       ·rcases h.vCases with u7|⟨u7,k4,p0,p7,n3,n4⟩
        ·rcases step53 a (3) with u9|u9
         ·exact FQ.g17 _k28 24 Q5 Q6 F0 F4 F3 F2 ut ez m2 m7 m0 u0 m4 m5 u1 u7 u9
         ·exact FQ.g17 _k28 25 Q5 Q6 F0 Q2 Q7 F4 F3 F2 ut m2 m7 m0 u0 m4 m3 u7 u9
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u7
         exact _P fun z=>FQ.f8 _k6 6 Q1 Q4 m2 u0 m5 u1 u7 k4 vr
       ·rcases step53 k (143) with u7|u7
        ·exact FQ.g17 _k28 26 Q5 Q6 F0 Q2 Q7 F4 F3 F2 n7 un ez ezr m2 m7 u0 m4 u7
        ·exact FQ.g16 _k19 10 Q5 Q6 F0 Q2 Q7 F4 F3 n7 un ezr m2 m7 m4 m5 u1 u7
    ·exact FQ.g17 _k28 27 Q5 Q6 F0 Q2 Q7 F4 F2 n7 un rb ez ezr m2 m7 u0 m4 u3
   ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g17 _k28 28 Q5 Q6 F0 Q2 Q7 F4 F3 F2 n7 un rb ez ezr m2 m7 u0 m4
    ·exact FQ.g17 _k28 29 Q5 Q6 F0 Q2 Q7 F4 F2 n7 un rb ez ezr m2 m7 u0 m4 u3
  ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩
   ·obtain ⟨m1,m4⟩:=compatibleZero67x2 (mix) m2 (by decide)
    exact FQ.g17 _k28 30 Q5 Q6 F0 Q1 Q3 Q4 h.q.hr F4 F3 n9 av ezr erz m2 m7 m8 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x2 (mix) m2 (by decide)
    exact FQ.g17 _k28 31 Q5 Q6 F0 Q2 Q7 F4 F3 F2 n7 ut rb ez ezr m2 m7 m8 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x2 (mix) m2 (by decide)
    exact FQ.g17 _k29 0 Q5 Q6 F0 Q1 Q7 Q3 F4 F3 F2 n7 ut ezr erz m2 m7 u0 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x2 (mix) m2 (by decide)
    exact FQ.g17 _k29 1 Q5 Q6 F0 Q2 Q7 Q3 F4 F3 F2 n7 un ezr erz m2 m7 u0 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x2 (mix) m2 (by decide)
    exact FQ.g17 _k29 2 Q5 Q6 F0 Q3 h.q.ha F4 F3 n7 re ut ue erz m2 m7 u2 u0 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x2 (mix) m2 (by decide)
    exact FQ.g17 _k29 3 Q5 Q6 F0 Q2 Q7 F4 F3 F2 n7 un rb ez ezr m2 m7 u0 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x2 (mix) m2 (by decide)
    exact FQ.g17 _k29 4 Q5 Q6 F0 Q2 Q7 F4 F3 F2 n7 un rb ez ezr m2 m7 u0 m4
  ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩
   ·obtain ⟨m1,m4⟩:=compatibleZero67x3 (mix) m2 (by decide)
    exact FQ.g17 _k29 5 Q5 Q6 F0 Q1 Q3 Q4 h.q.hr F4 F3 n9 av ezr erz m2 m7 m8 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x3 (mix) m2 (by decide)
    exact FQ.g17 _k29 6 Q5 Q6 F0 Q2 Q7 F4 F3 F2 n7 ut rb ez ezr m2 m7 m8 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x3 (mix) m2 (by decide)
    exact FQ.g17 _k29 7 Q5 Q6 F0 Q1 Q7 Q3 F4 F3 F2 n7 ut ezr erz m2 m7 u0 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x3 (mix) m2 (by decide)
    exact FQ.g17 _k29 8 Q5 Q6 F0 Q2 Q7 Q3 F4 F3 F2 n7 un ezr erz m2 m7 u0 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x3 (mix) m2 (by decide)
    exact FQ.g17 _k29 9 Q5 Q6 F0 Q3 h.q.ha F4 F3 n7 re ut ue erz m2 m7 u2 u0 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x3 (mix) m2 (by decide)
    exact FQ.g17 _k29 10 Q5 Q6 F0 Q2 Q7 F4 F3 F2 n7 un rb ez ezr m2 m7 u0 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x3 (mix) m2 (by decide)
    exact FQ.g17 _k29 11 Q5 Q6 F0 Q2 Q7 F4 F3 F2 n7 un rb ez ezr m2 m7 u0 m4
  ·rcases compatibleZero67x4 (mix) m2 (by decide) with ⟨m0,m8,u2⟩|⟨m0,m8,u2⟩|⟨m0,m8⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with m1|m1
    ·exact _P fun z=>FQ.f6 _k4 5 Q3 ez kwz m2 m1
    ·rcases h.neg hz with m3|⟨m3,m6⟩
     ·rcases h.vCases with m5|⟨m5,u5,u8,k0,p9,p2⟩
      ·rcases h.uCases with u1|⟨u1,k1,k8,p1,n1⟩
       ·rcases h.zeros60 with ⟨u7,k4⟩|⟨u7,k4⟩|⟨u7,k4,p0,p7⟩|⟨u7,k4,p0,p7⟩|⟨u7,k4,p0,p7⟩|⟨u7,k4,p0,p7⟩|⟨u7,k4,p0,p7⟩
        ·exact FQ.g16 _k19 11 Q5 Q6 Q2 Q7 F5 F6 F3 Q0 m7 m0 m8 u2 m1 m5 u1 u7
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u9|u9
         ·rcases step53 r (128) with k7|k7
          ·exact FQ.g16 _k19 12 Q5 Q6 Q7 h.q.hK F4 F3 Q0 n7 m7 m0 m8 u2 m1 m5 u1 k7
          ·exact FQ.g18 _k38 4 Q5 Q6 Q7 F4 F3 Q0 n7 ay ez m7 m0 m8 u2 m5 u1 k4 u9 k7
         ·rcases step53 w (0) with k7|k7
          ·exact FQ.g16 _k19 13 Q5 Q6 Q1 Q7 F4 F3 Q0 n7 m7 m0 m8 u2 m1 m5 u1 k7
          ·exact FQ.g16 _k19 14 Q5 Q6 Q2 Q3 F5 F6 F3 Q0 n7 ez m2 m7 m8 u2 u1 k7
        ·exact FQ.g17 _k29 12 Q5 Q6 Q2 Q7 F5 F6 F3 n7 n9 m2 m7 m8 u2 m5 u1 k4 p0
        ·exact FQ.g17 _k29 13 Q5 Q6 Q2 Q7 F5 F6 F3 n7 m2 m7 m8 u2 m5 u1 k4 p0 p7
        ·exact FQ.g17 _k29 12 Q5 Q6 Q2 Q7 F5 F6 F3 n7 n9 m2 m7 m8 u2 m5 u1 k4 p0
        ·exact FQ.g17 _k29 14 Q5 Q6 Q2 Q7 F5 F6 F3 n7 m2 m7 m8 u2 m5 u1 k4 p0 p7
        ·exact FQ.g17 _k29 15 Q5 Q6 Q2 Q7 F5 F6 F3 n7 m2 m7 m8 u2 m5 u1 k4 p0 p7
       ·rcases h.fix with u7|⟨u7,k4,p0⟩
        ·exact _P fun z=>FQ.f1 _k0 1 k1 u7
        ·exact FQ.g17 _k29 16 Q5 Q6 Q2 Q7 F4 F3 Q0 uk m2 m7 m8 u2 m1 m5 u1 k8 p0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m5
       exact FQ.g16 _k19 15 Q5 Q6 Q7 F4 F3 Q0 n7 m2 m7 m8 u2 m3 m5 k0 p2 ve
     ·rcases h.vCases with m5|⟨m5,u5,u8,k0,p9,p2⟩
      ·exact FQ.g16 _k19 16 Q5 Q6 Q7 F4 F3 Q0 um ut kwz m7 m0 m8 u2 m1 m3 m5
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m5
       exact FQ.g16 _k19 17 Q5 Q6 Q7 F4 F3 Q0 n7 kz m2 m7 m8 u2 m6 m5 p2 ve
   ·exact FQ.g16 _k19 18 Q5 Q6 F0 Q2 Q7 F5 F6 Q0 ut uk ez kwz m2 m7 m8 u2
   ·exact FQ.g16 _k19 19 Q5 Q6 F0 Q2 Q7 F5 F6 F3 Q0 ut uk ez kwz m7 m0 m8
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have n9:=h.pay.floor;have Q0:=h.pay.pos;have Q1:=h.q.he.1;have Q3:=h.q.hv.1;have Q6:=h.q.hL;have Q7:=h.q.hi;have Q9:=h.q.ha;have F0:=h.q.hX;have F3:=h.cz;have F5:=h.b0;have F6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m2,m7⟩|⟨m2,m7⟩|⟨m2,m7,k3⟩|⟨m2,m7,k3⟩|⟨m2,m7⟩
  ·rcases hf with m0|m0
   ·rcases compatibleFar67x0 (costs53 mix hp) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g18 _k38 5 Q6 F0 Q7 h.q.hv.2 h.bi F3 n7 n9 un av uk cm hg ie lf m7 m0 m4
    ·exact FQ.g17 _k29 17 Q6 F0 Q1 Q7 F5 F6 F3 Q0 ut uv cm hg ie m7 m0 m1 u3
   ·rcases compatibleFar67x0 (costs53 mix hp) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g18 _k38 6 Q6 F0 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av cm hg m2 m7 m0 m4
    ·exact FQ.g18 _k38 7 Q6 F0 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av cm hg m2 m7 m0 u3
  ·rcases hf with m0|m0
   ·rcases h.far1 hg more m2 with m1|m1
    ·obtain ⟨m3,m6,u4⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
     exact FQ.g17 _k29 18 Q6 Q1 Q7 F5 F6 F3 Q0 ut uv cm hg ie m2 m7 m0 m1 u4
    ·rcases h.bucket hg with m3|⟨m3,m6⟩|⟨m3,m6⟩|⟨m3,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m3
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g17 _k29 19 Q6 F0 Q1 Q7 F5 F6 F3 Q0 um ut ie m2 m7 m0 m1 m6 u8
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g17 _k29 20 Q6 F0 Q1 Q7 F5 F6 F3 Q0 um ut ie m2 m7 m0 m3 m6 u8
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g17 _k29 21 Q6 F0 Q1 Q7 F5 F6 F3 Q0 ut uv ie m2 m7 m0 m3 m6 u8
   ·rcases h.far1 hg more m2 with m1|m1
    ·obtain ⟨m3,m6,u4⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
     rcases splitGap53 h.q.hp (by decide) (281) with m5|m5
     ·exact FQ.g18 _k38 8 Q6 Q3 Q9 F5 F6 F3 Q0 n7 av cm hg ie m2 m7 m0 m1 u4 m5
     ·rcases h.bucket hg with u1|⟨u1,k1⟩|⟨u1,k1⟩|⟨u1,k1⟩
      ·rcases h.uCases with u7|⟨u7,k4,p0,p7,n3⟩
       ·rcases step53 k (230) with u9|u9
        ·exact FQ.g17 _k29 22 h.q.hc Q6 Q3 F5 F6 F3 Q0 n7 ie m2 m7 m1 u4 m5 u1 u7 u9
        ·exact FQ.g17 _k29 23 h.q.hc Q6 Q1 Q7 h.bi F3 Q0 n7 ie m2 m7 m1 u4 m5 u1 u7 u9
       ·exact FQ.g18 _k38 9 h.q.hc Q6 Q1 Q7 F5 F6 F3 Q0 um uv hg m2 m7 m0 m1 u4 k4 p0
      ·exact FQ.g18 _k38 10 Q6 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av m2 m7 m0 m1 u4 u1 k1
      ·exact FQ.g18 _k38 11 Q6 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av m2 m7 m0 m1 u4 u1 k1
      ·exact FQ.g18 _k38 12 Q6 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av m2 m7 m0 m1 u4 u1 k1
    ·rcases h.bucket hg with m3|⟨m3,m6⟩|⟨m3,m6⟩|⟨m3,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m3
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g18 _k38 13 Q6 F0 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av m2 m7 m0 m1 m6 u8
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g18 _k38 14 Q6 F0 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av m2 m7 m0 m3 m6 u8
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g18 _k38 15 Q6 F0 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av m2 m7 m0 m3 m6 u8
  ·rcases id hp with m0|⟨m0,m8⟩|m0
   ·exact _P fun z=>FQ.f3 _k2 1 m2 m0
   ·rcases compatibleFar67x2 (costs53 mix hp) m2 (by decide) with ⟨m1,m4,u3⟩|⟨m1,m4⟩
    ·exact FQ.g17 _k29 24 F0 Q1 Q7 F5 F6 F3 Q0 ut uv cm hg ie gr m2 k3 m8 u3
    ·exact _P fun z=>FQ.f3 _k2 2 m0 m1
   ·rcases compatibleFar67x2 (costs53 mix hp) m2 (by decide) with ⟨m1,m4,u3⟩|⟨m1,m4⟩
    ·exact _P fun z=>FQ.f3 _k2 3 m0 m1
    ·exact FQ.g18 _k38 16 Q6 F0 Q7 h.bi F3 n9 ut uv av cm hg ie gr her hw k3 m0 m4
  ·obtain ⟨m0,m8⟩:=compatibleFar67x3 (costs53 mix hp) m2 (by decide)
   exact FQ.g18 _k38 17 Q6 F0 Q7 h.bi F3 n9 ut uv av cm hg ie gr her hw m2 k3 m8
  ·obtain ⟨m0,m8⟩:=compatibleFar67x4 (costs53 mix hp) m2 (by decide)
   exact FQ.g18 _k38 18 Q6 F0 Q7 h.bi F3 n9 ut uv av cm hg ie gr her hw m2 m7 m8
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have Q0:=h.pay.pos;have Q1:=h.q.he.1;have Q3:=h.q.hv.1;have Q5:=h.q.hc;have Q7:=h.q.hi;have Q8:=h.q.hr;have Q9:=h.q.ha;have F3:=h.cz;have F5:=h.b0;have F6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=Q8;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m9|m9
  ·specialize eqn2 m9
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn m9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6⟩:=eqn2
      exact FQ.g19 _k45 0 Q5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hg hs hL hX wax1 m0 m3 m6
     ·obtain ⟨m3,m6⟩:=eqn2
      exact FQ.g18 _k38 19 Q5 Q1 Q7 F5 F6 F3 Q0 ut uv hg ie hk hL hX wax0 wax1 m1 m6
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m4⟩
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5⟩:=eqn2
       exact FQ.g18 _k38 20 Q5 Q1 Q7 F5 F6 F3 Q0 ut uv hg ie hk hL hX wax1 m0 m5 u5
      ·obtain ⟨m5,u5⟩:=eqn2
       exact FQ.g18 _k38 20 Q5 Q1 Q7 F5 F6 F3 Q0 ut uv hg ie hk hL hX wax1 m0 m5 u5
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m4 m5
      ·obtain ⟨m5,u5⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m4 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6,u4,k5⟩:=eqn2
      exact FQ.g19 _k45 1 Q5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hg hs wax1 wax2 wax3 m0 m3 k5
     ·obtain ⟨m3,m6,u4,k5⟩:=eqn2
      exact FQ.g18 _k38 21 Q5 Q1 Q7 F5 F6 F3 Q0 ut uv hg ie hk wax0 wax1 wax2 wax3 m1 k5
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m4⟩
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g18 _k38 22 Q5 Q1 Q7 F5 F6 F3 Q0 ut uv hg ie hk wax1 wax2 wax3 m0 m5 k0
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g18 _k38 22 Q5 Q1 Q7 F5 F6 F3 Q0 ut uv hg ie hk wax1 wax2 wax3 m0 m5 k0
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m4 m5
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m4 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6,u4,k5⟩:=eqn2
      exact FQ.g19 _k45 2 Q5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hg hs wax1 wax2 wax3 m0 m3 k5
     ·rcases nearDiv53 nuq2 with m3|⟨m3,m6⟩
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g19 _k45 3 Q5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hs m9 wax1 wax2 wax3 m0 m3 k0
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 3 hg m6 m5
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m4⟩
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g19 _k45 4 Q5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hg hs wax0 wax1 wax2 wax3 m3 k0
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       rcases step53 w (170) with u1|u1
       ·rcases h.vCases with u7|⟨u7,k4,p0,p7,n3,n4⟩
        ·rcases h.fix with u9|⟨u9,n6,n5⟩
         ·exact FQ.g18 _k39 0 Q5 Q1 Q7 h.bi F3 Q0 ut hk m9 wax1 wax2 wax3 m0 m1 k0 u1 u7 u9
         ·exact FQ.g19 _k45 5 Q5 Q1 h.bi F3 Q0 um av ie hk m9 wax1 wax2 wax3 m0 m1 k0 u1 u7 n5
        ·have vr:=hv u7
         exact FQ.g18 _k39 1 Q5 Q7 F5 F6 F3 Q0 n7 hg ie hk wax0 wax1 wax2 wax3 m3 k0 u7 n4
       ·exact FQ.g17 _k29 25 Q5 Q1 Q3 F5 F6 F3 Q0 um ut ie hs m9 wax1 wax2 wax3 k0 u1
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 3 hg m4 m5
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 3 hg m4 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6,u4⟩:=eqn2
      exact FQ.g19 _k45 6 Q5 Q1 Q7 Q8 F6 F3 Q0 n7 un av uk ie hs lmu2 xmu2 m9 wax2 m0 u4
     ·obtain ⟨m3,m6,u4⟩:=eqn2
      exact FQ.g19 _k45 6 Q5 Q1 Q7 Q8 F6 F3 Q0 n7 un av uk ie hs lmu2 xmu2 m9 wax2 m0 u4
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6,u4⟩:=eqn2
      exact FQ.g19 _k45 6 Q5 Q1 Q7 Q8 F6 F3 Q0 n7 un av uk ie hs lmu xmu m9 wax2 m1 u4
     ·obtain ⟨m3,m6,u4⟩:=eqn2
      exact FQ.g17 _k29 26 Q5 Q1 Q7 Q8 F6 F3 Q0 n7 ut uk ie hk m9 wax0 wax1 wax2 u4
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m0|m0
   ·rcases nu with m1|m1
    ·exact FQ.g20 _k48 0 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av ur cm hs lmu2 xmu2 m9 y2 y m0 m1
    ·exact FQ.g20 _k48 1 Q1 Q7 Q8 Q9 F5 F6 F3 Q0 n7 av cm ie hk lmu2 xmu2 m9 y2 y m0 m1
   ·rcases nearDiv53 nuq2 with m1|⟨m1,m4⟩
    ·rcases nu with m3|m3
     ·exact FQ.g20 _k48 2 Q1 Q7 Q9 F5 F6 F3 Q0 n7 av cm ie hk lmu xmu m9 y2 y m0 m1 m3
     ·exact FQ.g19 _k45 7 Q1 Q7 F5 F6 F3 Q0 um ut cm ie hk lmu2 xmu2 m9 y2 y m0 m1 m3
    ·rcases nu with m3|m3
     ·exact FQ.g20 _k48 3 Q1 Q7 F5 F6 F3 Q0 n7 un av ur cm hs rv lmu xmu m9 y2 y m0 m3
     ·rcases h.bucket hg with m5|⟨m5,u5⟩|⟨m5,u5⟩|⟨m5,u5⟩
      ·exact _P fun z=>FQ.f1 _k0 2 m9 m5
      ·exact FQ.g19 _k45 8 Q1 Q7 Q8 F6 F3 Q0 n7 ut uk ie hk xmu2 m9 y2 y m1 m4 m3 u5
      ·exact FQ.g19 _k45 9 Q1 Q7 Q8 F6 F3 Q0 n7 ut uk ie hk xmu2 y2 y m1 m4 m3 m5 u5
      ·exact FQ.g19 _k45 10 Q1 Q7 h.q.hK h.bi F6 F3 Q0 ut uk cm ie rv xmu y2 y m0 m1 m3 u5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have n9:=h.pay.floor;have Q0:=h.pay.pos;have Q1:=h.q.he.1;have Q3:=h.q.hv.1;have Q5:=h.q.hc;have Q6:=h.q.hL;have Q7:=h.q.hi;have Q9:=h.q.ha;have F0:=h.q.hX;have F3:=h.cz;have F4:=h.bi;have F5:=h.b0;have F6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m9|⟨m9,k2⟩|⟨m9,k2⟩|⟨m9,k2⟩
  ·have extra:=mainY m9
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one m9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k6 1 Q3 h.q.hv.2 Q9 F5 F6 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k6 2 Q3 h.q.hv.2 Q9 F5 F6 hg hw high.eq wax0
   ·obtain ⟨m0,m8,u2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact FQ.g18 _k39 2 Q5 F0 Q3 Q9 F5 F6 F3 Q0 n7 av hg ie hw high.eq wax0 wax1 wax2 u2
   ·obtain ⟨m0,m8⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact FQ.g18 _k39 3 Q5 Q6 F0 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hg high.eq wax0 wax1 m8
   ·obtain ⟨m0,m8,u2,u0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g18 _k39 4 Q5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hg high.eq wax0 wax1 wax2 wax3 u0
   ·obtain ⟨m0,m8,u2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (358) with m1|m1
    ·rcases splitGap53 h.q.hp (by decide) (178) with m3|m3
     ·exact _P fun z=>FQ.f9 _k7 0 h.q.he.2 Q3 h.q.hv.2 Q9 F5 F6 hg high.eq wax0 m3
     ·exact _P fun z=>FQ.f9 _k7 1 Q3 Q9 F5 F6 hg ie high.eq wax0 m1 m3
    ·rcases h.uCases with m3|⟨m3,m6,u4,k5,p6⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with m5|m5
      ·rcases h.vCases with u1|⟨u1,k1,k8,p1,n1,n2⟩
       ·exact FQ.g18 _k39 5 Q5 Q6 Q7 F5 F3 Q0 n7 la high.eq m9 wax0 wax1 wax2 u2 m1 m3 m5 u1
       ·exact _P fun z=>FQ.f6 _k4 0 h.q.he.2 hg high.eq wax0 m5 k1 p1
      ·rcases step53 w (666) with u1|u1
       ·exact FQ.g17 _k29 27 Q5 Q6 Q1 Q7 F4 F3 Q0 n7 ie m9 wax0 wax1 wax2 u2 m3 m5 u1
       ·exact FQ.g17 _k29 28 Q5 Q6 Q1 Q3 F5 F6 F3 Q0 n7 ie m9 wax0 wax1 wax2 u2 m3 u1
     ·rcases step53 k (333) with m5|m5
      ·exact FQ.g18 _k39 6 Q5 Q6 Q3 F5 F6 F3 Q0 um hg ie high.eq wax0 wax1 wax2 u2 m6 u4 m5
      ·exact FQ.g18 _k39 7 Q5 Q6 Q1 Q7 F4 F3 Q0 uv hg high.eq wax0 wax1 wax2 u2 m3 m6 u4 m5
   ·rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩|⟨m0,m8,u2,u0,k6⟩
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g18 _k39 8 Q5 F0 Q1 Q7 Q9 F4 F3 n9 av ie lm high.eq m9 wax0 wax1 wax2 m8 u3
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (170) with m3|m3
     ·exact FQ.g18 _k39 9 Q5 F0 Q3 Q9 F4 F3 ut ie lm high.w2 m9 wax0 wax1 wax2 m0 u0 u3 m3
     ·rcases step53 p (1679) with m5|m5
      ·exact FQ.g18 _k39 10 Q5 F0 Q7 F4 F3 ut ie high.eq m9 wax0 wax1 wax2 m0 m8 u0 u3 m3 m5
      ·exact FQ.g18 _k39 11 Q5 F0 Q1 Q7 F4 F3 ut ie high.eq m9 wax0 wax1 wax2 m0 m8 u3 m3 m5
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with m3|⟨m3,m6,u4,k5,p6,p8⟩
     ·exact FQ.g18 _k39 12 Q5 F0 Q7 Q9 F4 F3 ut lm high.eq m9 wax0 wax1 wax2 m0 m8 u0 u3 m3
     ·exact _P fun z=>FQ.f6 _k4 1 h.q.he.2 Q7 high.w2 u2 m3 m6
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g18 _k39 13 Q5 F0 Q1 Q3 F4 F3 ut ie lm high.eq m9 wax0 wax1 wax2 m0 m8 u0 u3
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g18 _k39 13 Q5 F0 Q1 Q3 F4 F3 ut ie lm high.eq m9 wax0 wax1 wax2 m0 m8 u0 u3
   ·rcases se m9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩|⟨m0,m8,u2,u0,k6⟩
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k39 14 Q5 Q6 F0 Q1 Q7 Q9 F4 F3 n9 av ie lm high.eq m9 wax0 y7 m8 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k39 15 Q5 Q6 F0 Q1 Q7 Q3 F4 F3 ut high.eq high.w2 m9 wax0 y7 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k39 16 Q5 Q6 F0 Q7 F4 F3 ut ie lm high.w2 high.w5 m9 wax0 y7 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k39 17 Q5 Q6 F0 Q1 Q3 F4 F3 ut ie lm high.eq m9 wax0 y7 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k39 17 Q5 Q6 F0 Q1 Q3 F4 F3 ut ie lm high.eq m9 wax0 y7 m0 m8 u0 m4
    ·rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩|⟨m0,m8,u2,u0,k6⟩
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k39 18 Q5 Q6 F0 Q1 Q7 Q9 F4 F3 n9 av ie lm high.eq m9 wax1 ge8 m8 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k39 19 Q5 Q6 F0 Q7 Q9 F4 F3 ut ie high.eq high.w2 m9 wax1 ge8 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k39 20 Q5 Q6 F0 Q7 F4 F3 ut ie lm high.w2 high.w5 m9 wax1 ge8 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k39 21 Q5 Q6 F0 Q1 Q3 F4 F3 ut ie lm high.eq m9 wax1 ge8 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k39 21 Q5 Q6 F0 Q1 Q3 F4 F3 ut ie lm high.eq m9 wax1 ge8 m0 m8 u0 m4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k39 22 Q6 F0 Q1 Q7 F5 F6 F3 Q0 n7 un av ie lm high.eq m9 k2 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k39 23 Q6 F0 Q1 Q7 F5 F6 F3 Q0 n7 un av ie lm high.eq m9 k2 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k39 24 Q6 F0 Q1 Q7 F5 F6 F3 Q0 n7 un av ie lm high.eq m9 k2 y y2
theorem cLocalG256At512x65_9:MixRules62 .skip 512 ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have n9:=h.pay.floor;have Q2:=h.q.he.2;have Q3:=h.q.hv.1;have Q5:=h.q.hc;have Q7:=h.q.hi;have F0:=h.q.hX;have F2:=h.limit;have F3:=h.cz;have F4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m2,m7,k3,p5⟩|⟨m2,m7⟩|⟨m2,m7⟩|⟨m2,m7⟩|⟨m2,m7⟩
  ·exact FQ.g14 _k10 7 Q5 Q7 Q3 h.q.hs F4 F3 h.pay.pos n7 un ezr erz m2 k3 p5
  ·rcases h.noGPay with m0|⟨m0,m8⟩|m0
   ·exact _P fun z=>FQ.f8 _k6 0 h.q.he.1 Q3 h.q.hv.2 h.b0 h.so az hz.hw m2 m0
   ·exact FQ.g15 _k13 6 Q5 F0 Q3 F4 F3 n9 re ez ezr erz az hz.hw m2 m7 m8
   ·rcases h.zeros60 with ⟨m1,m4⟩|⟨m1,m4⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩
    ·exact FQ.g15 _k13 7 Q5 F0 Q3 F4 F3 un ez ezr erz az hz.hw m2 m7 m0 m4
    ·exact FQ.g15 _k13 8 Q5 F0 Q2 Q7 F4 F3 F2 n7 un ez ezr m2 m7 m0 m4
    ·exact FQ.g15 _k13 9 Q5 F0 h.q.he.1 Q7 Q3 h.q.hr F4 F3 F2 ut erz m2 m7 m1 u6
    ·exact FQ.g15 _k13 10 Q5 F0 Q2 Q7 Q3 F4 F3 F2 n7 un ezr erz m2 m7 u6
    ·exact FQ.g15 _k13 11 Q5 F0 Q3 h.q.hr F4 F3 re ut ue erz m2 m7 m1 u3 u6
    ·rcases step53 p (2459) with m3|m3
     ·rcases h.vCases with m5|⟨m5,u5,u8,k0,p9,p2⟩
      ·rcases h.neg hz with u1|⟨u1,k1⟩
       ·rcases step53 a (3) with u7|u7
        ·exact FQ.g15 _k13 12 Q5 F0 F4 F3 F2 ut ez m2 m7 m1 u6 m3 m5 u1 u7
        ·exact FQ.g15 _k13 13 Q5 F0 Q2 Q7 F4 F3 F2 ut erz m2 m7 m1 u6 m5 u7
       ·exact FQ.g15 _k13 14 Q5 F0 Q2 F4 F3 F2 n7 ut ue ez m2 m7 u6 m5 u1
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m5
       exact FQ.g15 _k13 15 Q5 F0 Q7 F4 F3 n7 m2 m7 u6 m3 m5 u5 p2 ve vr
     ·exact FQ.g15 _k13 16 Q5 F0 Q7 Q3 F4 F3 F2 n7 un ezr erz m2 m7 u6 m3
    ·exact FQ.g16 _k21 5 Q5 F0 Q2 F4 F3 F2 n7 h.oddLimit un ay ez ezr erz m2 m7 u6
  ·exact FQ.g15 _k13 17 Q5 F0 Q3 F4 F3 n9 um rb ez ezr erz az hz.hw m2 m7
  ·exact FQ.g15 _k13 18 Q5 F0 h.q.he.1 Q3 F4 F3 n9 um rb ez ezr erz az m2 m7
  ·exact FQ.g14 _k10 8 Q5 F0 Q7 F4 F3 h.pay.pos n7 un uk ez kz kwz m2 m7
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q0:=h.pay.pos;have Q7:=h.q.hi;have F0:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m2,m7⟩|⟨m2,m7⟩|⟨m2,m7,k3⟩|⟨m2,m7,k3⟩|⟨m2,m7⟩
  ·rcases hf with m0|m0
   ·exact FQ.g15 _k13 19 F0 Q7 h.q.hv.2 h.b0 h.so h.cz Q0 h.pay.pole.1 ut uk cm hg ie m7 m0
   ·exact FQ.g16 _k21 6 F0 h.q.he.1 Q7 h.q.hv.1 h.q.ha h.b0 h.so h.cz Q0 h.pay.pole.1 av cm hg m2 m7 m0
  ·exact FQ.g15 _k13 20 F0 Q7 h.b0 h.so h.cz Q0 ut uv cm hg ie gr her m2 m7
  ·exact FQ.g15 _k13 21 F0 Q7 h.b0 h.cz Q0 ut uv cm hg ie ef gr her m2 k3
  ·exact FQ.g16 _k21 7 F0 Q7 h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw m2 k3
  ·exact FQ.g16 _k21 8 F0 Q7 h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw m2 m7
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have Q0:=h.pay.pos;have Q1:=h.q.he.1;have Q3:=h.q.hv.1;have Q5:=h.q.hc;have Q7:=h.q.hi;have F3:=h.cz;have F4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m9|m9
  ·specialize eqn m9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact FQ.g17 _k31 29 Q5 Q1 Q7 Q3 h.q.ha F4 F3 Q0 n7 av hg hk hs hX wax0 wax1 m0
    ·exact FQ.g16 _k21 9 Q5 Q7 h.q.hv.2 F4 F3 Q0 ut uv hg ie hk hs hX wax0 wax1 m0
   ·rcases nu with m0|m0
    ·exact FQ.g17 _k31 30 Q5 Q1 Q7 Q3 h.q.ha F4 F3 Q0 n7 av hg hk hs wax0 wax2 wax3 m0
    ·exact FQ.g16 _k21 10 Q5 Q7 h.q.hv.2 F4 F3 Q0 ut uv hg ie hk hs wax0 wax2 wax3 m0
   ·rcases nu with m0|m0
    ·exact FQ.g17 _k31 31 Q5 Q1 Q7 Q3 h.q.ha F4 F3 Q0 n7 av hg hk hs wax0 wax2 wax3 m0
    ·exact FQ.g16 _k21 11 Q5 Q7 h.q.hv.2 F4 F3 Q0 ut uv hg ie hk hs wax0 wax2 wax3 m0
   ·exact FQ.g15 _k13 22 Q5 Q1 Q7 h.q.hs F4 F3 Q0 n7 uk ur hs rv m9 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact FQ.g17 _k32 0 Q1 Q7 Q3 h.q.ha F4 F3 Q0 n7 av cm hk hs hX xmu m9 y m0
   ·exact FQ.g16 _k21 12 Q1 Q7 F4 F3 Q0 n7 ut uk cm hk hs rv xmu m9 y m0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have n9:=h.pay.floor;have Q0:=h.pay.pos;have Q1:=h.q.he.1;have Q2:=h.q.he.2;have Q3:=h.q.hv.1;have Q4:=h.q.hv.2;have Q5:=h.q.hc;have Q7:=h.q.hi;have Q9:=h.q.ha;have F0:=h.q.hX;have F3:=h.cz;have F4:=h.bi;have F5:=h.b0;have F6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m9|⟨m9,k2⟩|⟨m9,k2⟩|⟨m9,k2⟩
  ·have extra:=mainY m9
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one m9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k6 1 Q3 Q4 Q9 F5 F6 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k6 2 Q3 Q4 Q9 F5 F6 hg hw high.eq wax0
   ·exact FQ.g16 _k21 13 Q5 F0 Q3 F5 F6 F3 Q0 ut av hg ie la hw high.eq wax0 wax2
   ·rcases splitGap53 h.q.hp (by decide) (230) with m0|m0
    ·rcases step53 r (460) with m1|m1
     ·exact _P fun z=>FQ.f8 _k6 3 Q3 Q4 Q9 F5 F6 hg high.eq wax0 m1
     ·exact FQ.g16 _k21 14 Q5 F0 Q7 Q3 F5 F3 Q0 ut av hg la high.eq wax0 wax1 m0 m1
    ·exact FQ.g16 _k21 15 Q5 F0 Q1 Q7 F5 F6 F3 Q0 ut av ie high.eq m9 wax0 wax1 m0
   ·rcases step53 r (409) with m0|m0
    ·exact FQ.g16 _k21 16 Q5 Q3 F5 F3 Q0 n7 un av hg ie la high.eq wax0 wax2 wax3 m0
    ·rcases h.vCases with m1|⟨m1,m4,u3,u6,p4,p3⟩
     ·rcases h.uCases with m3|⟨m3,m6,u4,k5,p6⟩
      ·rcases step53 a (0) with m5|m5
       ·exact FQ.g16 _k21 17 Q5 Q1 Q7 F4 F3 Q0 n7 high.eq m9 wax0 wax2 wax3 m0 m1 m3 m5
       ·rcases step53 k (307) with u1|u1
        ·exact FQ.g15 _k13 23 Q5 Q3 F5 F6 F3 Q0 n7 ie m9 wax0 wax2 wax3 m0 m3 u1
        ·exact FQ.g16 _k21 18 Q5 Q1 Q7 F4 F3 Q0 n7 hg high.eq wax0 wax2 wax3 m1 m3 m5 u1
      ·exact FQ.g16 _k21 19 Q5 Q1 Q7 Q3 F5 F6 F3 Q0 um hg high.eq wax0 wax2 wax3 m6 u4
     ·exact FQ.g16 _k21 20 Q5 Q7 F5 F6 F3 Q0 n7 hg ie high.eq wax0 wax2 wax3 m1 m4 p3
   ·rcases step53 r (358) with m0|m0
    ·rcases splitGap53 h.q.hp (by decide) (178) with m1|m1
     ·exact _P fun z=>FQ.f9 _k7 0 Q2 Q3 Q4 Q9 F5 F6 hg high.eq wax0 m1
     ·exact _P fun z=>FQ.f9 _k7 1 Q3 Q9 F5 F6 hg ie high.eq wax0 m0 m1
    ·rcases h.vCases with m1|⟨m1,m4,u3,u6,p4,p3⟩
     ·rcases h.uCases with m3|⟨m3,m6,u4,k5,p6⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with m5|m5
       ·exact FQ.g16 _k21 21 Q5 Q7 F5 F3 Q0 n7 hg la high.eq wax0 wax1 wax2 m0 m1 m3 m5
       ·exact FQ.g15 _k13 24 Q5 Q1 Q7 F5 F6 F3 Q0 n7 m9 wax0 wax1 wax2 m1 m3 m5
      ·exact FQ.g16 _k21 22 Q5 Q1 Q7 Q3 F5 F6 F3 Q0 um hg high.eq wax0 wax1 wax2 m6 u4
     ·exact FQ.g16 _k21 23 Q5 Q7 F5 F6 F3 Q0 n7 hg ie high.eq wax0 wax1 wax2 m1 m4 p3
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se m9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩|⟨m0,m8,u2,u0,k6⟩
     ·rcases h.vCases with m1|⟨m1,m4,u3,u6,p4,p3⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with m3|m3
       ·rcases splitGap53 h.modT (by decide) (95) with m5|m5
        ·exact FQ.g16 _k21 24 Q5 F0 Q2 Q3 F4 F3 av ie lm high.w2 m9 wax0 y7 m8 m3 m5
        ·exact FQ.g16 _k21 25 Q5 F0 Q2 Q3 F4 F3 n9 av ie lm high.w2 m9 wax0 y7 m3 m5
       ·rcases h.uCases with m5|⟨m5,u5,u8,k0,p9⟩
        ·rcases step53 k (554) with u1|u1
         ·exact FQ.g16 _k21 26 Q5 F0 Q3 F4 F3 n9 ie high.eq high.w5 m9 wax0 y7 m8 m3 m5 u1
         ·rcases splitGap53 h.modT (by decide) (95) with u7|u7
          ·exact FQ.g16 _k21 27 Q5 F0 Q1 Q7 F4 F3 high.eq m9 eq7 y7 m8 m1 m3 m5 u1 u7
          ·exact FQ.g16 _k21 28 Q5 F0 Q1 Q7 F4 F3 n9 high.eq m9 eq7 y7 m1 m3 m5 u1 u7
        ·rcases splitGap53 h.q.hp (by decide) (171) with u1|u1
         ·rcases step53 r (342) with u7|u7
          ·exact _P fun z=>FQ.f6 _k4 7 Q3 hg ie lm m3 u8 u7
          ·exact FQ.g16 _k21 29 Q5 F0 Q4 F4 F3 n9 um lm high.eq m9 wax0 y7 m8 m1 u1 u7
         ·exact FQ.g16 _k21 30 Q5 F0 Q1 F4 F3 n9 um ie high.eq high.w5 m9 wax0 y7 m8 m1 u1
      ·exact _P fun z=>FQ.f1 _k0 1 m0 p4
     ·rcases splitGap53 h.q.hp (by decide) (170) with m1|m1
      ·rcases step53 p (4213) with m3|m3
       ·exact _P fun z=>FQ.f9 _k7 5 Q2 Q3 Q4 high.eq m9 wax0 m8 u0 m1 m3
       ·exact FQ.g16 _k21 31 Q5 F0 Q2 Q3 Q9 F4 F3 ut hg lm high.w2 wax0 y7 m0 m1 m3
      ·rcases h.vCases with m3|⟨m3,m6,u4,k5,p6,p8⟩
       ·rcases step53 p (4239) with m5|m5
        ·exact FQ.g16 _k22 0 Q5 F0 F4 F3 ut ie high.eq m9 wax0 y7 m0 m8 u0 m1 m3 m5
        ·exact FQ.g16 _k22 1 Q5 F0 Q1 Q7 F4 F3 ut high.eq m9 wax0 y7 m0 m8 m1 m3 m5
       ·exact FQ.g16 _k22 2 Q5 F0 Q7 F4 F3 n7 ie high.eq m9 wax0 y7 u0 m1 m3 m6 p8
     ·rcases h.vCases with m1|⟨m1,m4,u3,u6,p4,p3⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with m3|m3
       ·exact _P fun z=>FQ.f6 _k4 8 Q2 Q9 hg lm m8 m1 m3
       ·rcases h.highCash64 high with ⟨m5,u5⟩|m5|⟨m5,u5,u8,k0⟩|⟨m5,u5,u8,k0⟩
        ·exact _P fun z=>FQ.f1 _k0 0 m0 m5
        ·exact _P fun z=>FQ.f7 _k5 5 Q7 high.eq m9 m8 u2 m1 m3 m5
        ·exact FQ.g16 _k22 3 Q5 F0 Q7 F4 F3 ut high.eq m9 wax0 y7 m0 m8 m1 u5 u8 k0
        ·exact FQ.g16 _k22 4 Q5 F0 Q7 F4 F3 ut lm high.eq m9 wax0 y7 m0 m8 m1 m3 k0
      ·exact _P fun z=>FQ.f6 _k4 1 Q2 Q7 high.w2 u2 m1 m4
     ·exact FQ.g16 _k22 5 Q5 F0 Q1 Q7 F4 F3 ut ie lm high.eq m9 wax0 y7 m0 m8 u0
     ·exact FQ.g16 _k22 5 Q5 F0 Q1 Q7 F4 F3 ut ie lm high.eq m9 wax0 y7 m0 m8 u0
    ·rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩|⟨m0,m8,u2,u0,k6⟩
     ·exact FQ.g16 _k22 6 Q5 F0 Q7 F4 F3 n9 uv av ie lm high.eq high.w2 m9 wax1 ge8 m8
     ·exact FQ.g16 _k22 7 Q5 F0 Q7 Q3 F4 F3 ut lm high.eq high.w2 m9 wax1 ge8 m0 m8 u0
     ·exact FQ.g16 _k22 8 Q5 F0 Q7 F4 F3 ut uv ie high.eq high.w2 high.w5 m9 wax1 ge8 m0 u0
     ·exact FQ.g16 _k22 9 Q5 F0 Q1 Q7 F4 F3 ut ie lm high.eq m9 wax1 ge8 m0 m8 u0
     ·exact FQ.g16 _k22 9 Q5 F0 Q1 Q7 F4 F3 ut ie lm high.eq m9 wax1 ge8 m0 m8 u0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m9 with m0|⟨m0,m8⟩|m0
   ·exact FQ.g16 _k22 10 F0 Q1 Q7 Q3 F5 F6 F3 Q0 ut av la high.eq m9 k2 y m0
   ·exact FQ.g16 _k22 11 F0 Q1 Q7 Q3 F5 F6 F3 Q0 ut av la high.eq m9 k2 y m0
   ·exact FQ.g16 _k22 12 F0 Q1 Q3 F4 F3 n9 ut av ie lm high.eq high.w2 m9 k2 y m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m9 with m0|⟨m0,m8,u2⟩|m0
   ·exact FQ.g16 _k22 13 F0 Q1 Q7 Q3 F5 F6 F3 Q0 ut av la high.eq m9 k2 y m0
   ·exact FQ.g16 _k22 14 Q1 Q7 F3 Q0 n7 ut av lm la high.eq high.w2 m9 k2 y m0 u2
   ·exact FQ.g16 _k22 15 F0 Q1 Q3 F4 F3 n9 ut av ie lm high.eq high.w2 m9 k2 y m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k22 16 F0 Q1 Q7 Q3 F5 F3 Q0 ut av cm lm la high.eq high.w2 k2 y
theorem cLocalG256At512x65_10:MixRules62 .aux 512 ⟨1774880742,1778147362,-1670199877,558127555,821839975,-1379960510,-82056819,0,235777788,256076803,25106149,224044042,-734481054,133721999,51254573,44549383,6838068⟩ 22285333:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have n9:=h.pay.floor;have Q0:=h.pay.pos;have Q1:=h.q.he.1;have Q2:=h.q.he.2;have Q3:=h.q.hv.1;have Q5:=h.q.hc;have Q6:=h.q.hL;have Q7:=h.q.hi;have Q8:=h.q.hr;have F0:=h.q.hX;have F2:=h.limit;have F3:=h.cz;have F5:=h.b0;have F6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m2,m7,k3,p5⟩|⟨m2,m7⟩|⟨m2,m7⟩|⟨m2,m7⟩|⟨m2,m7⟩
  ·rcases compatibleZero67x0 (mix) m2 (by decide) with ⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩
   ·exact FQ.g16 _k22 17 Q5 Q7 F5 F3 Q0 n7 un ue ezr erz kz m2 m7 k3 p5 u0
   ·exact FQ.g16 _k22 18 Q5 Q7 F5 Q0 n7 un ue ezr erz kz m2 m7 k3 p5 u0 k6
  ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩
   ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g17 _k32 1 Q5 Q6 F0 Q3 Q8 F5 F3 n9 ez ezr erz az hz.hw m2 m7 m8 m4
    ·exact FQ.g17 _k32 2 Q5 Q6 F0 Q3 Q8 F5 n9 ez ezr erz az hz.hw m2 m7 m8 m4 u3
   ·rcases h.vCases with m1|⟨m1,m4,u3,u6,p4,p3⟩
    ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m3,m6⟩|⟨m3,m6,u4⟩
     ·exact FQ.g17 _k32 3 Q5 Q6 F0 Q2 F5 F3 F2 ut ue rb ez m2 m7 m0 m8 m1 m6
     ·exact FQ.g17 _k32 4 Q5 Q6 F0 Q2 F5 F2 ut ue rb ez m2 m7 m0 m8 m1 m6 u4
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m1
     rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m3,m6⟩|⟨m3,m6,u4⟩
     ·exact FQ.g17 _k32 5 Q5 Q6 F0 Q7 F5 F3 n7 rb m2 m7 m8 m1 m4 p3 ve vr m6
     ·exact FQ.g17 _k32 6 Q5 Q6 F0 Q7 F5 n7 rb m2 m7 m8 m1 m4 p3 ve vr m6 u4
   ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g17 _k32 7 Q5 Q6 F0 Q1 Q7 Q3 Q8 F5 F3 F2 ut erz m2 m7 m0 u0 m4
    ·exact FQ.g17 _k32 8 Q5 Q6 F0 Q1 Q7 Q3 Q8 F5 F2 ut erz m2 m7 m0 u0 m4 u3
   ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g17 _k32 9 Q5 Q6 F0 Q2 Q7 Q3 F5 F3 F2 n7 un ezr erz m2 m7 u0 m4
    ·exact FQ.g17 _k32 10 Q5 Q6 F0 Q2 Q7 Q3 F5 F2 n7 un ezr erz m2 m7 u0 m4 u3
   ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g17 _k32 11 Q5 Q6 F0 Q3 h.q.ha F5 F3 re ut ue erz m2 m7 m0 u2 u0 m4
    ·exact FQ.g17 _k32 12 Q5 Q6 F0 Q3 h.q.ha F5 re ut ue erz m2 m7 m0 u2 u0 m4 u3
   ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·rcases h.noGPay with m3|⟨m3,m6⟩|m3
     ·exact _P fun z=>FQ.f8 _k6 0 Q1 Q3 h.q.hv.2 F5 F6 az hz.hw m2 m3
     ·exact _P fun z=>FQ.f1 _k0 0 m0 m3
     ·rcases step53 k (144) with m5|m5
      ·rcases step53 p (2009) with u1|u1
       ·rcases h.vCases with u7|⟨u7,k4,p0,p7,n3,n4⟩
        ·rcases step53 w (-16) with u9|u9
         ·exact FQ.g17 _k32 13 Q5 Q6 F0 Q3 F5 F3 F2 n7 un ezr m7 u0 m1 m4 m5 u1 u9
         ·exact FQ.g17 _k32 14 Q5 Q6 F0 F5 F3 F2 ut ez m2 m7 m0 u0 m4 m5 u1 u7 u9
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u7
         exact _P fun z=>FQ.f8 _k6 5 Q1 h.q.hv.2 m2 u0 m5 u1 u7 k4 vr
       ·rcases step53 k (143) with u7|u7
        ·exact FQ.g17 _k32 15 Q5 Q6 F0 Q2 Q7 F5 F3 F2 n7 un ez ezr m2 m7 u0 m4 u7
        ·exact FQ.g16 _k22 19 Q5 Q6 F0 Q2 Q7 F5 F3 n7 un ez ezr m2 m7 m4 u1 u7
      ·exact FQ.g17 _k32 16 Q5 Q6 F0 Q2 Q7 F5 F3 n7 un ez ezr m2 m7 u0 m4 m3 m5
    ·exact FQ.g17 _k32 17 Q5 Q6 F0 Q2 Q7 F5 F2 n7 un rb ez ezr m2 m7 u0 m4 u3
   ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g17 _k32 18 Q5 Q6 F0 Q2 Q7 F5 F3 F2 n7 un ez ezr erz m2 m7 u0 m4
    ·exact FQ.g17 _k32 19 Q5 Q6 F0 Q2 Q7 F5 F2 n7 un ez ezr erz m2 m7 u0 m4 u3
  ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩
   ·obtain ⟨m1,m4⟩:=compatibleZero67x2 (mix) m2 (by decide)
    exact FQ.g17 _k32 20 Q5 Q6 F0 Q3 Q8 F5 F3 n9 ez ezr erz az hz.hw m2 m7 m8 m4
   ·rcases h.vCases with m1|⟨m1,m4,u3,u6,p4,p3⟩
    ·obtain ⟨m3,m6⟩:=compatibleZero67x2 (mix) m2 (by decide)
     exact FQ.g17 _k32 21 Q5 Q6 F0 Q2 F5 F3 F2 ut ue rb ez m2 m7 m0 m8 m1 m6
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m1
     obtain ⟨m3,m6⟩:=compatibleZero67x2 (mix) m2 (by decide)
     exact FQ.g17 _k32 22 Q5 Q6 F0 Q7 F5 F3 n7 rb m2 m7 m8 m1 m4 p3 ve vr m6
   ·obtain ⟨m1,m4⟩:=compatibleZero67x2 (mix) m2 (by decide)
    exact FQ.g17 _k32 23 Q5 Q6 F0 Q1 Q7 Q3 Q8 F5 F3 F2 ut erz m2 m7 m0 u0 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x2 (mix) m2 (by decide)
    exact FQ.g17 _k32 24 Q5 Q6 F0 Q2 Q7 Q3 F5 F3 F2 n7 un ezr erz m2 m7 u0 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x2 (mix) m2 (by decide)
    exact FQ.g17 _k32 25 Q5 Q6 F0 Q3 h.q.ha F5 F3 re ut ue erz m2 m7 m0 u2 u0 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x2 (mix) m2 (by decide)
    exact FQ.g17 _k32 26 Q5 Q6 F0 Q2 Q7 F5 F3 F2 n7 un rb ez ezr m2 m7 u0 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x2 (mix) m2 (by decide)
    exact FQ.g17 _k32 27 Q5 Q6 F0 Q2 Q7 F5 F3 F2 n7 un ez ezr erz m2 m7 u0 m4
  ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩
   ·obtain ⟨m1,m4⟩:=compatibleZero67x3 (mix) m2 (by decide)
    exact FQ.g17 _k32 28 Q5 Q6 F0 Q3 Q8 F5 F3 n9 ez ezr erz az hz.hw m2 m7 m8 m4
   ·rcases h.vCases with m1|⟨m1,m4,u3,u6,p4,p3⟩
    ·obtain ⟨m3,m6⟩:=compatibleZero67x3 (mix) m2 (by decide)
     exact FQ.g17 _k32 29 Q5 Q6 F0 Q2 F5 F3 F2 ut ue rb ez m2 m7 m0 m8 m1 m6
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m1
     obtain ⟨m3,m6⟩:=compatibleZero67x3 (mix) m2 (by decide)
     exact FQ.g17 _k32 30 Q5 Q6 F0 Q7 F5 F3 n7 rb m2 m7 m8 m1 m4 p3 ve vr m6
   ·obtain ⟨m1,m4⟩:=compatibleZero67x3 (mix) m2 (by decide)
    exact FQ.g17 _k32 31 Q5 Q6 F0 Q1 Q7 Q3 Q8 F5 F3 F2 ut erz m2 m7 m0 u0 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x3 (mix) m2 (by decide)
    exact FQ.g17 _k33 0 Q5 Q6 F0 Q2 Q7 Q3 F5 F3 F2 n7 un ezr erz m2 m7 u0 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x3 (mix) m2 (by decide)
    exact FQ.g17 _k33 1 Q5 Q6 F0 Q3 h.q.ha F5 F3 re ut ue erz m2 m7 m0 u2 u0 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x3 (mix) m2 (by decide)
    exact FQ.g17 _k33 2 Q5 Q6 F0 Q2 Q7 F5 F3 F2 n7 un rb ez ezr m2 m7 u0 m4
   ·obtain ⟨m1,m4⟩:=compatibleZero67x3 (mix) m2 (by decide)
    exact FQ.g17 _k33 3 Q5 Q6 F0 Q2 Q7 F5 F3 F2 n7 un ez ezr erz m2 m7 u0 m4
  ·rcases compatibleZero67x4 (mix) m2 (by decide) with ⟨m0,m8,u2⟩|⟨m0,m8,u2⟩|⟨m0,m8⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with m1|m1
    ·exact _P fun z=>FQ.f6 _k4 5 Q3 ez kwz m2 m1
    ·rcases h.vCases with m3|⟨m3,m6,u4,k5,p6,p8⟩
     ·rcases h.uCases with m5|⟨m5,u5,u8,k0,p9⟩
      ·rcases h.zeros60 with ⟨u1,k1⟩|⟨u1,k1⟩|⟨u1,k1,k8,p1⟩|⟨u1,k1,k8,p1⟩|⟨u1,k1,k8,p1⟩|⟨u1,k1,k8,p1⟩|⟨u1,k1,k8,p1⟩
       ·exact FQ.g16 _k22 20 Q5 Q6 Q2 Q7 F5 F6 F3 Q0 m7 m0 m8 u2 m1 m3 m5 u1
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u7|u7
        ·rcases step53 r (128) with u9|u9
         ·exact FQ.g16 _k22 21 Q5 Q6 Q7 h.q.hK F5 F3 Q0 n7 m2 m7 m8 u2 m1 m3 m5 u9
         ·exact FQ.g18 _k40 8 Q5 Q6 Q2 Q7 F5 F3 Q0 n7 ay m7 m0 m8 u2 m3 m5 k1 u7 u9
        ·rcases step53 w (0) with u9|u9
         ·exact FQ.g16 _k22 22 Q5 Q6 Q7 h.q.hK F5 F3 Q0 n7 m7 m0 m8 u2 m1 m3 m5 u9
         ·exact FQ.g16 _k22 23 Q5 Q6 Q2 Q3 F5 F6 F3 Q0 n7 ez m2 m7 m8 u2 m5 u9
       ·exact FQ.g17 _k33 4 Q5 Q6 Q2 Q7 F5 F6 F3 n7 n9 m2 m7 m8 u2 m3 m5 k1 k8
       ·exact FQ.g17 _k33 5 Q5 Q6 Q2 Q7 F5 F6 F3 n7 m2 m7 m8 u2 m3 m5 k1 k8 p1
       ·exact FQ.g17 _k33 4 Q5 Q6 Q2 Q7 F5 F6 F3 n7 n9 m2 m7 m8 u2 m3 m5 k1 k8
       ·exact FQ.g17 _k33 6 Q5 Q6 Q2 Q7 F5 F6 F3 n7 m2 m7 m8 u2 m3 m5 k1 k8 p1
       ·exact FQ.g17 _k33 7 Q5 Q6 Q2 Q7 F5 F6 F3 n7 m2 m7 m8 u2 m3 m5 k1 k8 p1
      ·rcases h.fix with u1|⟨u1,k1,k8⟩
       ·exact _P fun z=>FQ.f1 _k0 1 u5 u1
       ·exact FQ.g17 _k33 8 Q5 Q6 Q2 Q7 F5 F3 Q0 uk m2 m7 m8 u2 m1 m3 m5 u8 k8
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m3
      rcases h.neg hz with m5|⟨m5,u5⟩
      ·exact FQ.g16 _k22 24 Q5 Q6 Q7 F5 F3 Q0 n7 m2 m7 m8 u2 m3 k5 p8 ve m5
      ·exact FQ.g16 _k22 25 Q5 Q6 Q7 F5 F3 Q0 n7 kz m2 m7 m8 u2 m3 p8 ve u5
   ·exact FQ.g16 _k22 26 Q5 Q6 F0 Q2 Q7 F5 Q0 ut uk ez kz kwz m2 m7 m8 u2
   ·exact FQ.g16 _k22 27 Q5 Q6 F0 Q2 Q7 F5 F3 Q0 ut uk ez kz kwz m7 m0 m8
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have n9:=h.pay.floor;have Q0:=h.pay.pos;have Q2:=h.q.he.2;have Q3:=h.q.hv.1;have Q4:=h.q.hv.2;have Q6:=h.q.hL;have Q7:=h.q.hi;have Q9:=h.q.ha;have F0:=h.q.hX;have F3:=h.cz;have F5:=h.b0;have F6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m2,m7⟩|⟨m2,m7⟩|⟨m2,m7,k3⟩|⟨m2,m7,k3⟩|⟨m2,m7⟩
  ·rcases hf with m0|m0
   ·rcases compatibleFar67x0 (costs53 mix hp) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g17 _k33 9 Q6 F0 Q2 Q7 Q4 h.q.hK F5 F6 F3 Q0 ut uv cm hg m7 m0 m4
    ·exact FQ.g17 _k33 10 Q6 F0 Q2 Q7 Q4 F5 F6 F3 Q0 ut uv cm hg m7 m0 m1 u3
   ·rcases compatibleFar67x0 (costs53 mix hp) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g18 _k40 9 Q6 F0 Q2 Q7 Q3 F5 F6 F3 Q0 n7 un av cm hg m2 m7 m0 m4
    ·exact FQ.g18 _k40 10 Q6 F0 Q2 Q7 Q3 F5 F6 F3 Q0 un ut av cm hg m2 m7 m0 u3
  ·rcases hf with m0|m0
   ·rcases h.far1 hg more m2 with m1|m1
    ·obtain ⟨m3,m6,u4⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
     exact FQ.g17 _k33 11 Q6 Q2 Q7 F5 F6 F3 Q0 n7 un uv cm hg m2 m7 m0 m1 u4
    ·rcases h.bucket hg with m3|⟨m3,m6⟩|⟨m3,m6⟩|⟨m3,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m3
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g17 _k33 12 Q6 F0 Q2 Q7 F5 F6 F3 Q0 n7 un uv m2 m7 m0 m1 m6 u8
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g17 _k33 13 Q6 F0 Q2 Q7 F5 F6 F3 Q0 n7 un uv m2 m7 m0 m3 m6 u8
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g17 _k33 14 Q6 F0 Q2 Q7 F5 F6 F3 Q0 n7 un uv m2 m7 m0 m3 m6 u8
   ·rcases h.far1 hg more m2 with m1|m1
    ·obtain ⟨m3,m6,u4⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
     exact FQ.g18 _k40 11 Q6 Q2 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av cm hg m2 m7 m0 m1 u4
    ·rcases h.bucket hg with m3|⟨m3,m6⟩|⟨m3,m6⟩|⟨m3,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m3
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g18 _k40 12 Q6 F0 Q2 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av m2 m7 m0 m1 m6 u8
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g18 _k40 13 Q6 F0 Q2 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av m2 m7 m0 m3 m6 u8
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g18 _k40 14 Q6 F0 Q2 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av m2 m7 m0 m3 m6 u8
  ·rcases id hp with m0|⟨m0,m8⟩|m0
   ·exact _P fun z=>FQ.f3 _k2 1 m2 m0
   ·rcases compatibleFar67x2 (costs53 mix hp) m2 (by decide) with ⟨m1,m4,u3⟩|⟨m1,m4⟩
    ·rcases hf with m3|m3
     ·exact FQ.g17 _k33 15 F0 Q2 Q7 Q4 F5 F6 F3 Q0 ut uv cm hg m2 k3 m8 u3 m3
     ·rcases h.vCases with m5|⟨m5,u5,u8,k0,p9,p2⟩
      ·rcases h.bucket hg with u1|⟨u1,k1⟩|⟨u1,k1⟩|⟨u1,k1⟩
       ·rcases h.uCases with u7|⟨u7,k4,p0,p7,n3⟩
        ·rcases step53 k (256) with u9|u9
         ·exact FQ.g17 _k33 16 h.q.hc F0 Q7 F5 F3 Q0 n7 ef her m2 k3 m8 u3 m5 u1 u7 u9
         ·exact FQ.g17 _k33 17 h.q.hc F0 Q2 Q7 F5 F3 Q0 n7 her k3 m0 m8 u3 m5 u1 u7 u9
        ·exact FQ.g18 _k40 15 h.q.hc F0 Q2 Q7 F5 F3 Q0 um hg ef m2 k3 m8 u3 m3 m5 k4 p0
       ·exact FQ.g18 _k40 16 F0 Q2 Q7 Q3 Q9 F5 F6 F3 Q0 ut av k3 m0 m8 u3 m3 u1 k1
       ·exact FQ.g18 _k41 0 F0 Q2 Q7 Q3 Q9 F5 F6 F3 Q0 ut av k3 m0 m8 u3 m3 u1 k1
       ·exact FQ.g18 _k41 1 F0 Q2 Q7 Q3 Q9 F5 F6 F3 Q0 ut av k3 m0 m8 u3 m3 u1 k1
      ·rcases step53 r (513) with u1|u1
       ·exact _P fun z=>FQ.f5 _k3 1 hg m0 m3 u5 k0 u1
       ·rcases h.bucket hg with u7|⟨u7,k4⟩|⟨u7,k4⟩|⟨u7,k4⟩
        ·rcases splitGap53 h.q.hp (by decide) (256) with u9|u9
         ·exact _P fun z=>FQ.f2 _k1 4 Q2 u1 u9
         ·exact FQ.g17 _k33 18 h.q.hc F0 Q2 Q7 F5 F6 F3 Q0 n7 m2 k3 m8 u3 m5 p2 u7 u9
        ·exact FQ.g18 _k41 2 F0 Q2 Q7 F5 F6 F3 Q0 n7 k3 m0 m8 u3 m3 m5 u5 p2 u7 k4
        ·exact FQ.g18 _k41 3 F0 Q2 Q7 F5 F6 F3 Q0 n7 k3 m0 m8 u3 m3 m5 u5 p2 u7 k4
        ·exact FQ.g18 _k41 4 F0 Q2 Q7 F5 F6 F3 Q0 n7 k3 m0 m8 u3 m3 m5 u5 p2 u7 k4
    ·exact _P fun z=>FQ.f3 _k2 2 m0 m1
   ·rcases compatibleFar67x2 (costs53 mix hp) m2 (by decide) with ⟨m1,m4,u3⟩|⟨m1,m4⟩
    ·exact _P fun z=>FQ.f3 _k2 3 m0 m1
    ·exact FQ.g18 _k41 5 Q6 F0 Q2 Q7 Q4 F5 F3 n9 ut uv av cm gr her hw k3 m0 m4
  ·obtain ⟨m0,m8⟩:=compatibleFar67x3 (costs53 mix hp) m2 (by decide)
   exact FQ.g18 _k41 6 Q6 F0 Q2 Q7 Q4 F5 F3 n7 n9 uv av cm gr her hw m2 k3 m8
  ·obtain ⟨m0,m8⟩:=compatibleFar67x4 (costs53 mix hp) m2 (by decide)
   exact FQ.g18 _k41 7 Q6 F0 Q2 Q7 Q4 F5 F3 n7 n9 uv av cm gr her hw m2 m7 m8
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have Q0:=h.pay.pos;have Q2:=h.q.he.2;have Q3:=h.q.hv.1;have Q5:=h.q.hc;have Q7:=h.q.hi;have Q9:=h.q.ha;have F3:=h.cz;have F5:=h.b0;have F6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m9|m9
  ·specialize eqn2 m9
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn m9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6⟩:=eqn2
      exact FQ.g19 _k45 15 Q5 Q2 Q7 Q3 Q9 F5 F6 F3 Q0 ut av hg hk hL hX wax1 m0 m3 m6
     ·obtain ⟨m3,m6⟩:=eqn2
      exact FQ.g18 _k41 8 Q5 Q2 Q7 F5 F6 F3 Q0 un ut uv hg hk hL hX wax0 wax1 m1 m6
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m4⟩
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5⟩:=eqn2
       exact FQ.g18 _k41 9 Q5 Q2 Q7 F5 F6 F3 Q0 un ut uv hg hk hL hX wax1 m0 m5 u5
      ·obtain ⟨m5,u5⟩:=eqn2
       exact FQ.g18 _k41 9 Q5 Q2 Q7 F5 F6 F3 Q0 un ut uv hg hk hL hX wax1 m0 m5 u5
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m4 m5
      ·obtain ⟨m5,u5⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m4 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6,u4,k5⟩:=eqn2
      exact FQ.g19 _k46 0 Q5 Q2 Q7 Q3 Q9 F5 F6 F3 Q0 ut av hg hk wax1 wax2 wax3 m0 m3 k5
     ·obtain ⟨m3,m6,u4,k5⟩:=eqn2
      exact FQ.g18 _k41 10 Q5 Q2 Q7 F5 F6 F3 Q0 un ut uv hg hk wax0 wax1 wax2 wax3 m1 k5
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m4⟩
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g18 _k41 11 Q5 Q2 Q7 F5 F6 F3 Q0 un ut uv hg hk wax1 wax2 wax3 m0 m5 k0
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g18 _k41 11 Q5 Q2 Q7 F5 F6 F3 Q0 un ut uv hg hk wax1 wax2 wax3 m0 m5 k0
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m4 m5
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m4 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6,u4,k5⟩:=eqn2
      exact FQ.g19 _k46 1 Q5 Q2 Q7 Q3 Q9 F5 F6 F3 Q0 ut av hg hk wax1 wax2 wax3 m0 m3 k5
     ·rcases nearDiv53 nuq2 with m3|⟨m3,m6⟩
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g19 _k46 2 Q5 Q2 Q7 Q3 Q9 F5 F6 F3 Q0 ut av hk m9 wax1 wax2 wax3 m0 m3 k0
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 3 hg m6 m5
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m4⟩
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g19 _k46 3 Q5 Q2 Q7 Q3 Q9 F5 F6 F3 Q0 ut av hg hk wax0 wax1 wax2 wax3 m3 k0
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g18 _k41 12 Q5 Q2 Q7 F5 F6 F3 Q0 un ut uv hk m9 wax1 wax2 wax3 m0 m1 k0
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 3 hg m4 m5
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 3 hg m4 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6,u4⟩:=eqn2
      exact FQ.g19 _k46 4 Q5 Q2 Q7 Q9 F5 F6 F3 Q0 n7 un av ue hg hk lmu2 xmu2 wax2 m0 u4
     ·obtain ⟨m3,m6,u4⟩:=eqn2
      exact FQ.g19 _k46 4 Q5 Q2 Q7 Q9 F5 F6 F3 Q0 n7 un av ue hg hk lmu2 xmu2 wax2 m0 u4
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6,u4⟩:=eqn2
      exact FQ.g19 _k46 4 Q5 Q2 Q7 Q9 F5 F6 F3 Q0 n7 un av ue hg hk lmu xmu wax2 m1 u4
     ·obtain ⟨m3,m6,u4⟩:=eqn2
      rcases h.vCases with m5|⟨m5,u5,u8,k0,p9,p2⟩
      ·rcases nearDiv53 nuq2 with u1|⟨u1,k1⟩
       ·exact FQ.g18 _k41 13 Q5 Q2 Q7 F5 F6 F3 Q0 um ut hk m9 wax0 wax1 wax2 m0 u4 m5 u1
       ·rcases nearDiv53 nuq with u7|⟨u7,k4⟩
        ·exact FQ.g18 _k41 13 Q5 Q2 Q7 F5 F6 F3 Q0 um ut hk m9 wax0 wax1 wax2 m1 u4 m5 u7
        ·rcases step53 w (0) with u9|u9
         ·exact FQ.g17 _k33 19 Q5 Q7 h.q.hr F5 F3 Q0 n7 un ue hk m9 wax0 wax1 wax2 u4 m5 u9
         ·exact FQ.g17 _k33 20 Q5 Q2 Q3 F5 F6 F3 Q0 re ut ue hs m9 wax0 wax1 wax2 u4 u9
      ·have vr:=hv m5
       rcases nearDiv53 nuq2 with u1|⟨u1,k1⟩
       ·exact FQ.g18 _k41 14 Q5 Q2 Q7 F5 F6 F3 Q0 n7 hk m9 wax0 wax1 wax2 m0 u4 m5 p2 u1
       ·rcases nearDiv53 nuq with u7|⟨u7,k4⟩
        ·exact FQ.g18 _k41 14 Q5 Q2 Q7 F5 F6 F3 Q0 n7 hk m9 wax0 wax1 wax2 m1 u4 m5 p2 u7
        ·rcases splitGap53 h.q.hp (by decide) (0) with u9|u9
         ·exact _P fun z=>FQ.f2 _k1 0 Q2 vr u9
         ·exact FQ.g17 _k33 21 Q5 Q2 Q7 F5 F6 F3 Q0 n7 hk m9 wax0 wax1 wax2 u4 m5 p2 u9
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m0|m0
   ·rcases nu with m1|m1
    ·exact FQ.g20 _k48 4 Q2 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av cm hs hX lmu2 xmu2 m9 y2 y m0 m1
    ·exact FQ.g20 _k48 5 Q2 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av cm hk lmu2 xmu2 xmu m9 y2 y m0 m1
   ·rcases nearDiv53 nuq2 with m1|⟨m1,m4⟩
    ·rcases nu with m3|m3
     ·exact FQ.g20 _k48 6 Q2 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av cm hk lmu xmu m9 y2 y m0 m1 m3
     ·exact FQ.g19 _k46 5 Q2 Q7 F5 F6 F3 Q0 un ut uv cm hk lmu2 xmu2 m9 y2 y m0 m1 m3
    ·rcases nu with m3|m3
     ·exact FQ.g20 _k48 7 Q2 Q7 Q9 F5 F6 F3 Q0 n7 un av ue cm hk lmu xmu m9 y2 y m4 m3
     ·rcases h.bucket hg with m5|⟨m5,u5⟩|⟨m5,u5⟩|⟨m5,u5⟩
      ·exact _P fun z=>FQ.f1 _k0 2 m9 m5
      ·exact FQ.g19 _k46 6 Q2 Q7 F5 F6 F3 Q0 n7 ut ue hk rv xmu2 m9 y2 y m1 m4 m3 u5
      ·rcases h.vCases with u1|⟨u1,k1,k8,p1,n1,n2⟩
       ·rcases nearDiv53 nuq with u7|⟨u7,k4⟩
        ·exact FQ.g19 _k46 7 Q2 Q7 F5 F6 F3 Q0 um ut hk xmu2 y2 y m1 m4 m3 m5 u5 u1 u7
        ·rcases step53 w (0) with u9|u9
         ·exact FQ.g19 _k46 8 Q7 h.q.hr F5 F3 Q0 n7 un ue hk xmu y2 y m4 m5 u5 u1 u7 k4 u9
         ·exact FQ.g19 _k46 9 Q2 Q3 F5 F6 F3 Q0 re ut ue hs xmu y2 y m4 m5 u5 u7 k4 u9
       ·have vr:=hv u1
        rcases nearDiv53 nuq with u7|⟨u7,k4⟩
        ·exact FQ.g19 _k47 0 Q2 Q7 F5 F6 F3 Q0 n7 hk xmu2 y2 y m1 m4 m3 m5 u5 u1 n2 u7
        ·rcases splitGap53 h.q.hp (by decide) (0) with u9|u9
         ·exact _P fun z=>FQ.f2 _k1 0 Q2 vr u9
         ·exact FQ.g19 _k47 1 Q2 Q7 F5 F6 F3 Q0 n7 hk xmu y2 y m4 m5 u5 u1 n2 u7 k4 u9
      ·exact FQ.g19 _k47 2 Q2 Q7 F5 F6 F3 Q0 n7 ut ue cm hk rv xmu2 y2 y m1 m4 m3 u5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have n9:=h.pay.floor;have Q0:=h.pay.pos;have Q2:=h.q.he.2;have Q3:=h.q.hv.1;have Q4:=h.q.hv.2;have Q5:=h.q.hc;have Q6:=h.q.hL;have Q7:=h.q.hi;have Q9:=h.q.ha;have F0:=h.q.hX;have F3:=h.cz;have F5:=h.b0;have F6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m9|⟨m9,k2⟩|⟨m9,k2⟩|⟨m9,k2⟩
  ·have extra:=mainY m9
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one m9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k6 1 Q3 Q4 Q9 F5 F6 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k6 2 Q3 Q4 Q9 F5 F6 hg hw high.eq wax0
   ·obtain ⟨m0,m8,u2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases step53 r (511) with m1|m1
    ·exact _P fun z=>FQ.f8 _k6 7 Q3 Q4 Q9 F5 F6 hg high.eq wax0 m1
    ·rcases h.uCases with m3|⟨m3,m6,u4,k5,p6⟩
     ·exact FQ.g17 _k33 22 Q5 F0 Q2 Q3 F5 F6 F3 Q0 n7 hw m9 wax0 wax1 wax2 u2 m1 m3
     ·exact _P fun z=>FQ.f8 _k6 8 Q3 Q4 F5 F6 hg hw high.eq wax0 u4
   ·obtain ⟨m0,m8⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact FQ.g18 _k41 15 Q5 Q6 F0 Q2 Q7 Q3 F5 F3 Q0 n7 ut av hg la high.eq wax0 wax1 m8
   ·obtain ⟨m0,m8,u2,u0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g18 _k42 0 Q5 Q2 Q7 Q3 F5 F3 Q0 n7 ut av hg la high.eq wax0 wax1 wax2 wax3 u0
   ·obtain ⟨m0,m8,u2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (358) with m1|m1
    ·rcases splitGap53 h.q.hp (by decide) (178) with m3|m3
     ·exact _P fun z=>FQ.f9 _k7 0 Q2 Q3 Q4 Q9 F5 F6 hg high.eq wax0 m3
     ·exact _P fun z=>FQ.f9 _k7 1 Q3 Q9 F5 F6 hg ie high.eq wax0 m1 m3
    ·rcases h.vCases with m3|⟨m3,m6,u4,k5,p6,p8⟩
     ·rcases h.uCases with m5|⟨m5,u5,u8,k0,p9⟩
      ·exact FQ.g17 _k33 23 Q5 Q6 Q2 Q7 F5 F6 F3 Q0 n7 m9 wax0 wax1 wax2 u2 m1 m3 m5
      ·exact FQ.g18 _k42 1 Q5 Q6 Q2 Q7 F5 F6 F3 Q0 um hg high.eq wax0 wax1 wax2 u2 m3 u5 u8
     ·rcases splitGap53 h.q.hp (by decide) (179) with m5|m5
      ·exact _P fun z=>FQ.f6 _k4 2 Q2 hg high.eq wax0 m6 k5 m5
      ·exact FQ.g18 _k42 2 Q5 Q6 Q7 F5 F3 n7 n9 ie high.eq m9 wax0 wax1 wax2 u2 m3 m6 p8 m5
   ·rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩|⟨m0,m8,u2,u0,k6⟩
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g18 _k42 3 Q5 F0 Q2 F5 F3 n9 uv av ie lm high.eq high.w2 m9 wax0 wax1 wax2 m8 u3
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (1653) with m3|m3
     ·exact FQ.g18 _k42 4 Q5 F0 Q3 Q4 F5 F3 ut ie high.eq m9 wax0 wax1 wax2 m0 u2 u0 u3 m3
     ·rcases h.vCases with m5|⟨m5,u5,u8,k0,p9,p2⟩
      ·rcases step53 i (0) with u1|u1
       ·exact FQ.g18 _k42 5 Q5 F0 Q9 F5 F3 ut lm high.eq m9 wax0 wax1 wax2 m0 u2 u0 u3 m5 u1
       ·exact FQ.g18 _k42 6 Q5 F0 Q2 Q3 Q9 F5 F3 ut high.eq high.w2 m9 wax0 wax1 wax2 m0 u3 m3 u1
      ·exact FQ.g18 _k42 7 Q5 F0 Q2 Q7 F5 F3 n7 high.eq high.w2 m9 wax0 wax1 wax2 u0 u3 m5 u5 p2
    ·rcases h.vCases with m1|⟨m1,m4,u3,u6,p4,p3⟩
     ·obtain ⟨m3,m6,u4,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases step53 r (341) with m5|m5
      ·exact _P fun z=>FQ.f6 _k4 3 Q2 Q9 hg lm m8 m1 m5
      ·rcases splitGap53 h.q.hp (by decide) (170) with u1|u1
       ·exact _P fun z=>FQ.f2 _k1 5 Q2 m5 u1
       ·exact FQ.g18 _k42 8 Q5 F0 Q2 Q7 F5 F3 ut lm high.w5 m9 wax0 wax1 wax2 m0 u0 m1 u4 u1
     ·exact _P fun z=>FQ.f6 _k4 1 Q2 Q7 high.w2 u2 m1 m4
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g18 _k42 9 Q5 F0 Q3 Q4 F5 F3 ut ie lm high.eq m9 wax0 wax1 wax2 m0 m8 u0 u3
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g18 _k42 10 Q5 F0 Q2 Q3 F5 F3 ut ie lm high.eq m9 wax0 wax1 wax2 m0 m8 u0 u3
   ·rcases se m9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩|⟨m0,m8,u2,u0,k6⟩
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k42 11 Q5 Q6 F0 Q2 F5 F3 n9 uv av ie lm high.eq high.w2 m9 wax0 y7 m8 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k42 12 Q5 Q6 F0 Q2 Q3 Q9 F5 F3 ut high.eq high.w2 m9 wax0 y7 m0 u2 u0 m4
     ·rcases h.vCases with m1|⟨m1,m4,u3,u6,p4,p3⟩
      ·obtain ⟨m3,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g18 _k42 13 Q5 Q6 F0 Q2 Q7 Q9 F5 F3 ut lm high.eq m9 wax0 y7 m0 u0 m1 m6
      ·exact _P fun z=>FQ.f6 _k4 1 Q2 Q7 high.w2 u2 m1 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k42 14 Q5 Q6 F0 Q2 Q3 F5 F3 ut ie lm high.eq m9 wax0 y7 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k42 15 Q5 Q6 F0 Q3 Q4 F5 F3 ut ie lm high.eq m9 wax0 y7 m0 m8 u0 m4
    ·rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩|⟨m0,m8,u2,u0,k6⟩
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k42 16 Q5 Q6 F0 Q2 Q4 F5 F3 n9 uv av lm high.eq high.w2 m9 wax1 ge8 m8 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k42 17 Q5 Q6 F0 Q2 Q3 Q9 F5 F3 ut high.eq high.w2 m9 wax1 ge8 m0 u2 u0 m4
     ·rcases h.vCases with m1|⟨m1,m4,u3,u6,p4,p3⟩
      ·obtain ⟨m3,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g18 _k42 18 Q5 Q6 F0 Q2 Q7 Q9 F5 F3 ut lm high.eq m9 wax1 ge8 m0 u0 m1 m6
      ·exact _P fun z=>FQ.f6 _k4 1 Q2 Q7 high.w2 u2 m1 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k42 19 Q5 Q6 F0 Q2 Q3 F5 F3 ut ie lm high.eq m9 wax1 ge8 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k42 19 Q5 Q6 F0 Q2 Q3 F5 F3 ut ie lm high.eq m9 wax1 ge8 m0 m8 u0 m4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k42 20 Q6 F0 Q2 Q7 F5 F3 Q0 n7 ut av lm la high.eq high.w2 m9 k2 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k42 21 Q6 F0 Q2 Q7 F5 F3 Q0 n7 ut av lm la high.eq high.w2 m9 k2 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k42 22 Q6 F0 Q2 Q7 F5 F3 Q0 n7 ut av lm la high.eq high.w2 m9 k2 y y2
theorem cLocalG256At512x65_11:MixRules62 .psi 512 ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have n9:=h.pay.floor;have Q0:=h.pay.pos;have Q1:=h.q.he.1;have Q2:=h.q.he.2;have Q3:=h.q.hv.1;have Q5:=h.q.hc;have Q6:=h.q.hL;have Q7:=h.q.hi;have Q8:=h.q.hr;have Q9:=h.q.ha;have F2:=h.limit;have F3:=h.cz;have F5:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m2,m7,k3,p5⟩|⟨m2,m7⟩|⟨m2,m7⟩|⟨m2,m7⟩|⟨m2,m7⟩
  ·rcases compatibleZero67x0 (mix) m2 (by decide) with ⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩
   ·exact FQ.g15 _k13 25 Q5 Q7 F5 F3 Q0 n7 un ue ezr erz kwz m2 m7 p5 u0
   ·exact FQ.g15 _k13 26 Q5 Q7 F5 Q0 n7 un ue ezr erz kwz m2 m7 p5 u0 k6
  ·rcases h.noGPay with m0|⟨m0,m8⟩|m0
   ·exact _P fun z=>FQ.f8 _k6 0 Q1 Q3 h.q.hv.2 F5 h.so az hz.hw m2 m0
   ·rcases h.cash67 with m1|⟨m1,m4⟩
    ·exact _P fun z=>FQ.f1 _k0 1 m0 m1
    ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m3,m6⟩|⟨m3,m6,u4⟩
     ·exact FQ.g16 _k22 28 Q5 Q6 Q1 Q3 Q8 Q9 F5 F3 n9 ur ezr erz m2 m7 m4 m6
     ·exact FQ.g16 _k22 29 Q5 Q6 Q1 Q3 Q8 Q9 F5 n9 ur ezr erz m2 m7 m4 m6 u4
   ·rcases h.zeros60 with ⟨m1,m4⟩|⟨m1,m4⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩
    ·rcases h.cash67 with m3|⟨m3,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m1 m3
     ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m5,u5⟩|⟨m5,u5,u8⟩
      ·exact FQ.g16 _k22 30 Q5 Q6 Q3 Q8 F5 F3 ur ezr erz az hz.hw m2 m7 m0 m6 u5
      ·exact FQ.g16 _k22 31 Q5 Q6 Q3 Q8 F5 ur ezr erz az hz.hw m2 m7 m0 m6 u5 u8
    ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m3,m6⟩|⟨m3,m6,u4⟩
     ·exact FQ.g16 _k23 0 Q5 Q6 Q2 Q7 F5 F3 F2 n7 un ez ezr m2 m7 m0 m4 m6
     ·exact FQ.g16 _k23 1 Q5 Q6 Q2 Q7 F5 F2 n7 un ez ezr m2 m7 m0 m4 m6 u4
    ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m3,m6⟩|⟨m3,m6,u4⟩
     ·exact FQ.g16 _k23 2 Q5 Q6 Q1 Q7 Q3 F5 F3 F2 ut ezr erz m2 m7 m1 u6 m6
     ·exact FQ.g16 _k23 3 Q5 Q6 Q1 Q7 Q3 F5 F2 ut ezr erz m2 m7 m1 u6 m6 u4
    ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m3,m6⟩|⟨m3,m6,u4⟩
     ·rcases h.zero66 with m5|m5|m5|m5
      ·exact _P fun z=>FQ.f1 _k0 0 m1 m5
      ·exact _P fun z=>FQ.f3 _k2 0 m4 m5
      ·rcases h.zero67 with u1|u1|u1|⟨u1,k1⟩|u1|u1|u1
       ·exact _P fun z=>FQ.f1 _k0 0 m1 u1
       ·exact _P fun z=>FQ.f3 _k2 0 m4 u1
       ·exact FQ.g16 _k23 4 Q5 Q6 Q1 Q7 Q8 F5 F3 F2 ut erz hz.hw m2 m7 m1 m6 u1
       ·exact FQ.g16 _k23 5 Q5 Q6 Q7 Q3 Q8 F5 F3 F2 ut erz m2 m7 m1 m6 m5 k1
       ·exact FQ.g16 _k23 6 Q5 Q6 Q7 Q3 Q8 F5 F3 ut erz m2 m7 m1 u6 m6 m5 u1
       ·exact FQ.g16 _k23 7 Q5 Q6 Q7 Q3 Q8 F5 F3 F2 ut erz m2 m7 m1 m6 m5 u1
       ·exact FQ.g16 _k23 8 Q5 Q6 Q7 Q3 Q8 F5 F3 F2 ut erz m2 m7 m1 m6 m5 u1
      ·rcases h.zero67 with u1|u1|u1|⟨u1,k1⟩|u1|u1|u1
       ·exact _P fun z=>FQ.f1 _k0 0 m1 u1
       ·exact _P fun z=>FQ.f3 _k2 0 m4 u1
       ·exact FQ.g16 _k23 9 Q5 Q6 Q1 Q7 F5 F3 ut ezr erz hz.hw m2 m7 m1 m6 m5 u1
       ·exact FQ.g16 _k23 10 Q5 Q6 Q1 Q7 Q3 F5 F3 n7 un ezr erz m2 m7 m6 m5 k1
       ·exact FQ.g16 _k23 11 Q5 Q6 Q1 Q7 Q3 F5 F3 n7 un ezr erz m2 m7 u6 m6 u1
       ·exact FQ.g16 _k23 12 Q5 Q6 Q1 Q7 Q3 F5 F3 n7 un ezr erz m2 m7 m6 m5 u1
       ·exact FQ.g16 _k23 13 Q5 Q6 Q7 Q3 Q8 F5 F3 ut ue erz m2 m7 m1 m6 m5 u1
     ·exact FQ.g16 _k23 14 Q5 Q6 Q2 Q7 Q3 F5 F2 n7 un ezr erz m2 m7 u6 m6 u4
    ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m3,m6⟩|⟨m3,m6,u4⟩
     ·exact FQ.g16 _k23 15 Q5 Q6 Q3 Q9 F5 F3 re ut ue erz m2 m7 m1 u3 u6 m6
     ·exact FQ.g16 _k23 16 Q5 Q6 Q3 Q9 F5 re ut ue erz m2 m7 m1 u3 u6 m6 u4
    ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m3,m6⟩|⟨m3,m6,u4⟩
     ·rcases h.zero67 with m5|m5|m5|⟨m5,u5⟩|m5|m5|m5
      ·exact _P fun z=>FQ.f1 _k0 0 m1 m5
      ·exact _P fun z=>FQ.f3 _k2 0 m4 m5
      ·exact FQ.g16 _k23 17 Q5 Q6 Q1 Q7 Q3 Q8 F5 F3 F2 ut erz m2 m7 m1 m6 m5
      ·exact FQ.g16 _k23 18 Q5 Q6 Q7 Q3 Q8 F5 F3 F2 ut ue erz m2 m7 m1 m6 u5
      ·exact FQ.g16 _k23 19 Q5 Q6 Q7 Q3 Q8 F5 F3 ut erz hz.hw m2 m7 m1 u6 m6 m5
      ·exact FQ.g16 _k23 20 Q5 Q6 Q7 Q3 Q8 F5 F3 F2 ut ue erz m2 m7 m1 m6 m5
      ·exact FQ.g16 _k23 21 Q5 Q6 Q7 Q3 Q8 F5 F3 F2 ut ue erz m2 m7 m1 m6 m5
     ·exact FQ.g16 _k23 22 Q5 Q6 Q2 Q7 F5 F2 n7 un ez ezr m2 m7 m0 u6 m6 u4
    ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m3,m6⟩|⟨m3,m6,u4⟩
     ·rcases h.zero67 with m5|m5|m5|⟨m5,u5⟩|m5|m5|m5
      ·exact _P fun z=>FQ.f1 _k0 0 m1 m5
      ·exact _P fun z=>FQ.f3 _k2 0 m4 m5
      ·exact FQ.g16 _k23 17 Q5 Q6 Q1 Q7 Q3 Q8 F5 F3 F2 ut erz m2 m7 m1 m6 m5
      ·exact FQ.g16 _k23 18 Q5 Q6 Q7 Q3 Q8 F5 F3 F2 ut ue erz m2 m7 m1 m6 u5
      ·exact FQ.g16 _k23 23 Q5 Q6 Q7 Q3 Q8 F5 F3 ut erz hz.hw m2 m7 m1 u6 m6 m5
      ·exact FQ.g16 _k23 20 Q5 Q6 Q7 Q3 Q8 F5 F3 F2 ut ue erz m2 m7 m1 m6 m5
      ·exact FQ.g16 _k23 21 Q5 Q6 Q7 Q3 Q8 F5 F3 F2 ut ue erz m2 m7 m1 m6 m5
     ·exact FQ.g16 _k23 24 Q5 Q6 Q2 Q7 F5 F2 n7 un ez ezr erz m2 m7 u6 m6 u4
  ·rcases h.noGPay with m0|⟨m0,m8⟩|m0
   ·exact _P fun z=>FQ.f8 _k6 9 Q1 Q3 h.q.hv.2 F5 h.so az hz.hw m2 m0
   ·rcases h.cash67 with m1|⟨m1,m4⟩
    ·exact _P fun z=>FQ.f1 _k0 1 m0 m1
    ·obtain ⟨m3,m6⟩:=compatibleZero67x2 (mix) m2 (by decide)
     exact FQ.g16 _k23 25 Q5 Q6 Q1 Q3 Q8 Q9 F5 F3 n9 ur ezr erz m2 m7 m4 m6
   ·rcases h.zeros60 with ⟨m1,m4⟩|⟨m1,m4⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩
    ·rcases h.cash67 with m3|⟨m3,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m1 m3
     ·obtain ⟨m5,u5⟩:=compatibleZero67x2 (mix) m2 (by decide)
      exact FQ.g16 _k23 26 Q5 Q6 Q3 Q8 F5 F3 ur ezr erz az hz.hw m2 m7 m0 m6 u5
    ·obtain ⟨m3,m6⟩:=compatibleZero67x2 (mix) m2 (by decide)
     exact FQ.g16 _k23 27 Q5 Q6 Q2 Q7 F5 F3 F2 n7 un ez ezr m2 m7 m0 m4 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x2 (mix) m2 (by decide)
     exact FQ.g16 _k23 28 Q5 Q6 Q1 Q7 Q3 F5 F3 F2 ut ezr erz m2 m7 m1 u6 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x2 (mix) m2 (by decide)
     exact FQ.g16 _k23 29 Q5 Q6 Q2 Q7 Q3 F5 F3 F2 n7 un ezr erz m2 m7 u6 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x2 (mix) m2 (by decide)
     exact FQ.g16 _k23 30 Q5 Q6 Q3 Q9 F5 F3 re ut ue erz m2 m7 m1 u3 u6 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x2 (mix) m2 (by decide)
     exact FQ.g16 _k23 31 Q5 Q6 Q2 Q7 F5 F3 F2 n7 un ez ezr m2 m7 m0 u6 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x2 (mix) m2 (by decide)
     exact FQ.g16 _k24 0 Q5 Q6 Q2 Q7 F5 F3 F2 n7 un ez ezr erz m2 m7 u6 m6
  ·rcases h.noGPay with m0|⟨m0,m8⟩|m0
   ·exact _P fun z=>FQ.f8 _k6 10 Q1 Q3 h.q.hv.2 F5 h.so az hz.hw m2 m0
   ·rcases h.cash67 with m1|⟨m1,m4⟩
    ·exact _P fun z=>FQ.f1 _k0 1 m0 m1
    ·obtain ⟨m3,m6⟩:=compatibleZero67x3 (mix) m2 (by decide)
     exact FQ.g16 _k24 1 Q5 Q6 Q1 Q3 Q8 Q9 F5 F3 n9 av ur erz m2 m7 m4 m6
   ·rcases h.zeros60 with ⟨m1,m4⟩|⟨m1,m4⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩
    ·rcases h.cash67 with m3|⟨m3,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m1 m3
     ·obtain ⟨m5,u5⟩:=compatibleZero67x3 (mix) m2 (by decide)
      exact FQ.g16 _k24 2 Q5 Q6 Q1 Q3 Q8 Q9 F5 F3 av ur erz m2 m7 m0 m6 u5
    ·obtain ⟨m3,m6⟩:=compatibleZero67x3 (mix) m2 (by decide)
     exact FQ.g16 _k24 3 Q5 Q6 Q2 Q7 F5 F3 F2 n7 un ez ezr m2 m7 m0 m4 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x3 (mix) m2 (by decide)
     exact FQ.g16 _k24 4 Q5 Q6 Q1 Q7 Q3 F5 F3 F2 ut ezr erz m2 m7 m1 u6 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x3 (mix) m2 (by decide)
     exact FQ.g16 _k24 5 Q5 Q6 Q2 Q7 Q3 F5 F3 F2 n7 un ezr erz m2 m7 u6 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x3 (mix) m2 (by decide)
     exact FQ.g16 _k24 6 Q5 Q6 Q7 Q3 Q8 F5 F3 re ut erz m2 m7 m1 u3 u6 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x3 (mix) m2 (by decide)
     exact FQ.g16 _k24 7 Q5 Q6 Q2 Q7 F5 F3 F2 n7 un ez ezr m2 m7 m0 u6 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x3 (mix) m2 (by decide)
     exact FQ.g16 _k24 8 Q5 Q6 Q2 Q7 F5 F3 F2 n7 un ez ezr erz m2 m7 u6 m6
  ·rcases compatibleZero67x4 (mix) m2 (by decide) with ⟨m0,m8,u2⟩|⟨m0,m8,u2⟩|⟨m0,m8⟩
   ·exact FQ.g15 _k13 27 Q5 Q6 Q7 F5 F3 Q0 ut uv uk ez kz kwz m2 m7 u2
   ·exact FQ.g15 _k13 28 Q5 Q6 Q7 F5 Q0 ut uv uk ez kz kwz m2 m7 m8 u2
   ·exact FQ.g15 _k13 29 Q5 Q6 Q7 F5 F3 Q0 ut uv uk ez kz kwz m7 m0 m8
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have n9:=h.pay.floor;have Q0:=h.pay.pos;have Q1:=h.q.he.1;have Q3:=h.q.hv.1;have Q6:=h.q.hL;have Q7:=h.q.hi;have Q9:=h.q.ha;have F3:=h.cz;have F5:=h.b0;have F6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m2,m7⟩|⟨m2,m7⟩|⟨m2,m7,k3⟩|⟨m2,m7,k3⟩|⟨m2,m7⟩
  ·rcases hf with m0|m0
   ·rcases compatibleFar67x0 (costs53 mix hp) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·rcases h.fix with m3|⟨m3,m6,u4⟩
     ·rcases splitGap53 h.q.hp (by decide) (511) with m5|m5
      ·exact FQ.g17 _k33 24 Q6 h.q.he.2 Q9 h.q.hK F5 F3 n9 ut cm hg ie lf m7 m0 m4 m3 m5
      ·exact FQ.g17 _k33 25 Q6 Q7 h.q.hK F5 F3 n9 ut uv av cm ie lf m7 m0 m4 m3 m5
     ·exact FQ.g17 _k33 26 Q6 Q1 Q9 h.q.hK F5 F3 Q0 n9 uk cm hg ie m7 m0 m4 m6 u4
    ·exact FQ.g16 _k24 9 Q6 Q1 Q7 F5 F6 F3 Q0 um ut cm hg ie m7 m0 m1 u3
   ·rcases compatibleFar67x0 (costs53 mix hp) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g17 _k33 27 Q6 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av cm hg m2 m7 m0 m4
    ·exact FQ.g17 _k33 28 Q6 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av cm hg m2 m7 m0 u3
  ·rcases hf with m0|m0
   ·rcases h.far1 hg more m2 with m1|m1
    ·obtain ⟨m3,m6,u4⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
     exact FQ.g16 _k24 10 Q6 Q1 Q7 F5 F6 F3 Q0 um ut cm hg ie m2 m7 m0 u4
    ·rcases h.bucket hg with m3|⟨m3,m6⟩|⟨m3,m6⟩|⟨m3,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m3
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g16 _k24 11 Q6 Q1 Q7 F5 F6 F3 Q0 um ut ie m2 m7 m0 m1 m6 u8
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g16 _k24 12 Q6 Q1 Q7 F5 F6 F3 Q0 um ut ie m2 m7 m0 m3 m6 u8
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g16 _k24 13 Q6 Q1 Q7 F5 F6 F3 Q0 um ut ie m2 m7 m0 m3 m6 u8
   ·rcases h.far1 hg more m2 with m1|m1
    ·obtain ⟨m3,m6,u4⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
     exact FQ.g17 _k33 29 Q6 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av cm hg m2 m7 m0 u4
    ·rcases h.bucket hg with m3|⟨m3,m6⟩|⟨m3,m6⟩|⟨m3,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m3
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g17 _k33 30 Q6 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av m2 m7 m0 m1 m6 u8
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g17 _k33 31 Q6 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av m2 m7 m0 m3 m6 u8
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g17 _k34 0 Q6 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av m2 m7 m0 m3 m6 u8
  ·rcases id hp with m0|⟨m0,m8⟩|m0
   ·exact _P fun z=>FQ.f3 _k2 1 m2 m0
   ·rcases compatibleFar67x2 (costs53 mix hp) m2 (by decide) with ⟨m1,m4,u3⟩|⟨m1,m4⟩
    ·exact FQ.g16 _k24 14 Q1 Q7 F5 F6 F3 Q0 um ut cm hg ie gr m2 k3 m8 u3
    ·exact _P fun z=>FQ.f3 _k2 2 m0 m1
   ·rcases compatibleFar67x2 (costs53 mix hp) m2 (by decide) with ⟨m1,m4,u3⟩|⟨m1,m4⟩
    ·exact _P fun z=>FQ.f3 _k2 3 m0 m1
    ·exact FQ.g17 _k34 1 Q6 Q7 F5 F3 n9 um ut uv av cm hg ie gr hw k3 m0 m4
  ·obtain ⟨m0,m8⟩:=compatibleFar67x3 (costs53 mix hp) m2 (by decide)
   exact FQ.g17 _k34 2 Q6 Q7 F5 F3 n9 um ut uv av cm ie gr her hw m2 k3 m8
  ·obtain ⟨m0,m8⟩:=compatibleFar67x4 (costs53 mix hp) m2 (by decide)
   exact FQ.g17 _k34 3 Q6 Q7 F5 F3 n9 um ut uv av cm ie gr her hw m2 m7 m8
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have Q0:=h.pay.pos;have Q1:=h.q.he.1;have Q3:=h.q.hv.1;have Q5:=h.q.hc;have Q7:=h.q.hi;have Q9:=h.q.ha;have F3:=h.cz;have F5:=h.b0;have F6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m9|m9
  ·specialize eqn2 m9
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn m9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6⟩:=eqn2
      exact FQ.g18 _k42 23 Q5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hg hs hL wax1 m0 m3 m6
     ·obtain ⟨m3,m6⟩:=eqn2
      exact FQ.g17 _k34 4 Q5 Q1 Q7 F5 F6 F3 Q0 um ut hg ie hs hL wax0 wax1 m1 m6
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m4⟩
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5⟩:=eqn2
       exact FQ.g17 _k34 5 Q5 Q1 Q7 F5 F6 F3 Q0 um ut hg ie hs hL wax1 m0 m5 u5
      ·obtain ⟨m5,u5⟩:=eqn2
       exact FQ.g17 _k34 5 Q5 Q1 Q7 F5 F6 F3 Q0 um ut hg ie hs hL wax1 m0 m5 u5
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m4 m5
      ·obtain ⟨m5,u5⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m4 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6,u4,k5⟩:=eqn2
      exact FQ.g18 _k42 24 Q5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hg hs wax1 wax3 m0 m3 k5
     ·obtain ⟨m3,m6,u4,k5⟩:=eqn2
      exact FQ.g17 _k34 6 Q5 Q1 Q7 F5 F6 F3 Q0 um ut hg ie hs wax0 wax1 wax3 m1 k5
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m4⟩
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g17 _k34 7 Q5 Q1 Q7 F5 F6 F3 Q0 um ut hg ie hs wax1 wax3 m0 m5 k0
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g17 _k34 7 Q5 Q1 Q7 F5 F6 F3 Q0 um ut hg ie hs wax1 wax3 m0 m5 k0
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m4 m5
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m4 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6,u4,k5⟩:=eqn2
      exact FQ.g18 _k43 0 Q5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hg hs wax1 wax3 m0 m3 k5
     ·rcases nearDiv53 nuq2 with m3|⟨m3,m6⟩
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g18 _k43 1 Q5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hg hs wax1 wax3 m0 m3 k0
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 3 hg m6 m5
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m4⟩
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g18 _k43 2 Q5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hg hs wax0 wax1 wax3 m3 k0
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g17 _k34 8 Q5 Q1 Q7 F5 F6 F3 Q0 um ut ie hs m9 wax1 wax3 m0 m1 k0
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 3 hg m4 m5
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 3 hg m4 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6,u4⟩:=eqn2
      exact FQ.g18 _k43 3 Q5 Q1 Q7 Q9 F5 F6 F3 Q0 n7 un ur ie hs lmu2 m9 wax2 m0 u4
     ·obtain ⟨m3,m6,u4⟩:=eqn2
      exact FQ.g18 _k43 3 Q5 Q1 Q7 Q9 F5 F6 F3 Q0 n7 un ur ie hs lmu2 m9 wax2 m0 u4
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6,u4⟩:=eqn2
      exact FQ.g18 _k43 3 Q5 Q1 Q7 Q9 F5 F6 F3 Q0 n7 un ur ie hs lmu m9 wax2 m1 u4
     ·obtain ⟨m3,m6,u4⟩:=eqn2
      exact FQ.g16 _k24 15 Q5 Q1 Q7 h.q.hr F5 F6 F3 Q0 n7 ur ie hs m9 wax0 wax2 u4
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m0|m0
   ·rcases nu with m1|m1
    ·exact FQ.g19 _k47 3 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av cm hs hL lmu2 m9 y2 y m0 m1
    ·exact FQ.g19 _k47 4 Q1 Q7 F5 F6 F3 Q0 n7 un av ur cm ie hs lmu2 m9 y2 y m0 m1
   ·rcases nearDiv53 nuq2 with m1|⟨m1,m4⟩
    ·rcases nu with m3|m3
     ·exact FQ.g19 _k47 5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av cm hs lmu2 lmu m9 y2 y m0 m3
     ·exact FQ.g18 _k43 4 Q1 Q7 F5 F6 F3 Q0 um ut cm ie hs lmu2 m9 y2 y m0 m1 m3
    ·rcases nu with m3|m3
     ·exact FQ.g19 _k47 6 Q1 Q7 Q9 F5 F6 F3 Q0 n7 av uk ur cm hs lmu m9 y2 y m4 m3
     ·exact FQ.g18 _k43 5 Q1 Q7 F5 F6 F3 Q0 n7 ut ue cm ie hs m9 y2 y m0 m1 m3
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have n9:=h.pay.floor;have Q0:=h.pay.pos;have Q1:=h.q.he.1;have Q3:=h.q.hv.1;have Q4:=h.q.hv.2;have Q5:=h.q.hc;have Q6:=h.q.hL;have Q7:=h.q.hi;have Q9:=h.q.ha;have F3:=h.cz;have F5:=h.b0;have F6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m9|⟨m9,k2⟩|⟨m9,k2⟩|⟨m9,k2⟩
  ·have extra:=mainY m9
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one m9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k6 1 Q3 Q4 Q9 F5 F6 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k6 2 Q3 Q4 Q9 F5 F6 hg hw high.eq wax0
   ·obtain ⟨m0,m8,u2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact FQ.g17 _k34 9 Q5 Q3 F5 F6 F3 Q0 n7 av hg ie la hw high.eq wax0 wax1 wax2 u2
   ·obtain ⟨m0,m8⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (230) with m1|m1
    ·rcases step53 r (460) with m3|m3
     ·exact _P fun z=>FQ.f8 _k6 3 Q3 Q4 Q9 F5 F6 hg high.eq wax0 m3
     ·exact FQ.g17 _k34 10 Q5 Q6 Q3 F5 F6 F3 Q0 ut av hg la high.eq wax0 wax1 m8 m1 m3
    ·rcases h.uCases with m3|⟨m3,m6,u4,k5,p6⟩
     ·exact FQ.g16 _k24 16 Q5 Q6 Q1 Q7 F5 F6 F3 Q0 n7 ie m9 wax0 wax1 m8 m1 m3
     ·rcases step53 r (462) with m5|m5
      ·exact _P fun z=>FQ.f9 _k7 6 Q3 F5 F6 hg ie high.eq wax0 m1 u4 m5
      ·exact FQ.g16 _k24 17 Q5 Q6 Q1 Q7 F5 F6 F3 Q0 uv m9 wax0 wax1 m8 m3 m6 m5
   ·obtain ⟨m0,m8,u2,u0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g17 _k34 11 Q5 Q1 Q7 Q3 F5 F6 F3 Q0 n7 av hg la high.eq wax0 wax1 wax3 u0
   ·obtain ⟨m0,m8,u2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (358) with m1|m1
    ·rcases splitGap53 h.q.hp (by decide) (178) with m3|m3
     ·exact _P fun z=>FQ.f9 _k7 0 h.q.he.2 Q3 Q4 Q9 F5 F6 hg high.eq wax0 m3
     ·exact _P fun z=>FQ.f9 _k7 1 Q3 Q9 F5 F6 hg ie high.eq wax0 m1 m3
    ·rcases h.uCases with m3|⟨m3,m6,u4,k5,p6⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with m5|m5
      ·rcases h.vCases with u1|⟨u1,k1,k8,p1,n1,n2⟩
       ·exact FQ.g16 _k24 18 Q5 Q6 Q7 F5 F6 F3 Q0 n7 m9 wax0 wax2 u2 m1 m3 m5 u1
       ·exact _P fun z=>FQ.f6 _k4 0 h.q.he.2 hg high.eq wax0 m5 k1 p1
      ·rcases step53 w (666) with u1|u1
       ·exact FQ.g16 _k24 19 Q5 Q6 Q1 Q7 F5 F3 Q0 n7 ie m9 wax0 wax2 u2 m3 m5 u1
       ·exact FQ.g16 _k24 20 Q5 Q6 Q1 Q3 F5 F6 F3 Q0 n7 ie m9 wax0 wax2 u2 m3 u1
     ·rcases step53 k (333) with m5|m5
      ·rcases step53 e (0) with u1|u1
       ·exact _P fun z=>FQ.f9 _k7 7 Q3 F5 F6 hg ie high.eq wax0 u4 m5 u1
       ·exact FQ.g17 _k34 12 Q5 Q6 Q3 F5 F6 F3 Q0 um hg high.eq wax0 wax2 u2 m6 u4 m5 u1
      ·rcases h.fix with u1|⟨u1,k1,k8⟩
       ·exact _P fun z=>FQ.f1 _k0 1 m6 u1
       ·rcases h.cash67 with u7|⟨u7,k4⟩
        ·exact _P fun z=>FQ.f1 _k0 1 m6 u7
        ·rcases step53 r (360) with u9|u9
         ·exact _P fun z=>FQ.f5 _k3 2 hg high.eq wax0 u4 m5 u9
         ·exact FQ.g17 _k34 13 Q5 Q6 Q1 Q7 F5 F3 Q0 um high.eq m9 wax0 wax2 u2 m5 k1 k4 u9
   ·rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩|⟨m0,m8,u2,u0,k6⟩
    ·rcases h.cash67 with m1|⟨m1,m4⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m0 m1
     ·obtain ⟨m3,m6,u4,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (170) with m5|m5
      ·exact FQ.g17 _k34 14 Q5 Q3 Q9 F5 F3 n9 av ie lm high.w2 m9 wax0 wax1 wax2 m4 u4 m5
      ·rcases h.uCases with u1|⟨u1,k1,k8,p1,n1⟩
       ·rcases splitGap53 h.modT (by decide) (170) with u7|u7
        ·rcases step53 p (658) with u9|u9
         ·rcases step53 a (1) with k7|k7
          ·exact _P fun z=>FQ.f10 _k8 0 Q1 Q7 un high.eq m9 wax0 m4 m5 u7 u9 k7
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with k9|k9
           ·exact _P fun z=>FQ.f2 _k1 6 ay k7 k9
           ·rcases step53 k (426) with n0|n0
            ·exact _P fun z=>FQ.f11 _k9 1 Q3 un ie lm high.eq high.w5 m9 wax0 m4 u7 u9 n0
            ·exact FQ.g17 _k34 15 Q5 Q1 Q7 F5 F3 ie high.eq m9 wax0 wax1 wax2 m4 u4 u1 u7 u9 n0
         ·rcases step53 k (426) with k7|k7
          ·exact FQ.g17 _k34 16 Q5 Q3 F5 F3 ie high.eq high.w5 m9 wax0 wax1 wax2 m4 u4 m5 u1 u7 k7
          ·exact FQ.g17 _k34 17 Q5 Q1 Q7 F5 F3 ie high.eq m9 wax0 wax1 wax2 m4 u4 m5 u1 u7 k7
        ·rcases step53 k (426) with u9|u9
         ·exact FQ.g17 _k35 0 Q5 Q3 F5 F3 n9 ie high.eq high.w5 m9 wax0 wax1 wax2 m4 u4 m5 u1 u9
         ·rcases step53 T (686) with k7|k7
          ·rcases splitGap53 h.modT (by decide) (171) with k9|k9
           ·exact FQ.g17 _k35 1 Q5 Q1 Q7 F5 F3 ie high.eq m9 wax0 wax1 wax2 m4 u4 m5 u1 u9 k9
           ·exact _P fun z=>FQ.f2 _k1 7 un k7 k9
          ·rcases splitGap53 h.modT (by decide) (171) with k9|k9
           ·exact _P fun z=>FQ.f2 _k1 8 u1 k7 k9
           ·exact FQ.g17 _k35 2 Q5 Q1 Q7 F5 F3 n9 ie high.eq m9 wax0 wax1 wax2 u4 m5 u1 u9 k9
       ·rcases splitGap53 h.q.hp (by decide) (171) with u7|u7
        ·exact FQ.g17 _k35 3 Q5 F5 F3 n9 uv ie lm high.eq m9 wax0 wax1 wax2 m4 u4 u1 k8 u7
        ·exact FQ.g17 _k35 4 Q5 Q1 Q7 F5 F3 n9 uv high.eq high.w5 m9 wax0 wax1 wax2 m4 u4 u1 u7
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (170) with m3|m3
     ·exact FQ.g17 _k35 5 Q5 Q3 Q9 F5 F3 ut ie high.eq high.w2 m9 wax0 wax1 wax2 m0 u0 u3 m3
     ·rcases step53 p (1679) with m5|m5
      ·exact FQ.g17 _k35 6 Q5 Q7 F5 F3 ut ie high.eq m9 wax0 wax1 wax2 m0 m8 u0 u3 m3 m5
      ·exact FQ.g17 _k35 7 Q5 Q1 Q7 F5 F3 ut ie high.eq m9 wax0 wax1 wax2 m0 m8 u3 m3 m5
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with m3|⟨m3,m6,u4,k5,p6,p8⟩
     ·exact FQ.g17 _k35 8 Q5 Q7 Q9 F5 F3 ut lm high.eq m9 wax0 wax1 wax2 m0 m8 u0 u3 m3
     ·exact _P fun z=>FQ.f6 _k4 1 h.q.he.2 Q7 high.w2 u2 m3 m6
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g17 _k35 9 Q5 Q1 Q3 F5 F3 ut ie lm high.eq m9 wax0 wax1 wax2 m0 m8 u0 u3
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g17 _k35 9 Q5 Q1 Q3 F5 F3 ut ie lm high.eq m9 wax0 wax1 wax2 m0 m8 u0 u3
   ·rcases se m9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩|⟨m0,m8,u2,u0,k6⟩
     ·rcases h.cash67 with m1|⟨m1,m4⟩
      ·exact _P fun z=>FQ.f1 _k0 1 m0 m1
      ·obtain ⟨m3,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k35 10 Q5 Q6 Q1 Q7 F5 F3 n9 av ie lm high.eq high.w2 m9 wax0 y7 m4 m6
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k35 11 Q5 Q6 Q1 Q7 Q3 F5 F3 ut high.eq high.w2 m9 wax0 y7 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k35 12 Q5 Q6 Q7 F5 F3 ut ie lm high.w2 high.w5 m9 wax0 y7 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k35 13 Q5 Q6 Q1 Q3 F5 F3 ut ie lm high.eq m9 wax0 y7 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k35 13 Q5 Q6 Q1 Q3 F5 F3 ut ie lm high.eq m9 wax0 y7 m0 m8 u0 m4
    ·rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩|⟨m0,m8,u2,u0,k6⟩
     ·rcases h.cash67 with m1|⟨m1,m4⟩
      ·exact _P fun z=>FQ.f1 _k0 1 m0 m1
      ·obtain ⟨m3,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k35 14 Q5 Q6 Q1 Q7 F5 F3 n9 av ie lm high.eq high.w2 m9 wax1 ge8 m4 m6
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k35 15 Q5 Q6 Q1 Q7 Q3 F5 F3 ut high.eq high.w2 m9 wax1 ge8 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k35 16 Q5 Q6 Q7 F5 F3 ut ie lm high.w2 high.w5 m9 wax1 ge8 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k35 17 Q5 Q6 Q1 Q3 F5 F3 ut ie lm high.eq m9 wax1 ge8 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k35 17 Q5 Q6 Q1 Q3 F5 F3 ut ie lm high.eq m9 wax1 ge8 m0 m8 u0 m4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 m9 with m0|⟨m0,m8⟩|m0
   ·exact FQ.g17 _k35 18 Q6 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av high.eq m9 k2 y y2 m0
   ·exact FQ.g17 _k35 19 Q1 Q7 Q3 F5 F6 F3 Q0 n7 av la high.eq m9 k2 y y2 m0 m8
   ·rcases h.mains60 high with ⟨m1,m4⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6,p4⟩|⟨m1,m4,u3,u6,p4⟩
    ·rcases h.cash67 with m3|⟨m3,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m1 m3
     ·exact FQ.g17 _k35 20 Q6 Q1 Q7 F5 F3 n9 av ie lm high.eq high.w2 m9 k2 y y2 m0 m6
    ·exact FQ.g17 _k35 21 Q6 Q1 Q7 Q3 F5 F3 ut high.eq high.w2 m9 k2 y y2 m0 m1 m4 u6
    ·exact FQ.g17 _k35 22 Q6 Q7 F5 F3 ut ie lm high.w2 high.w5 m9 k2 y y2 m0 m1 m4 u6
    ·exact FQ.g17 _k35 23 Q6 Q1 Q3 F5 F3 ut ie lm high.eq m9 k2 y y2 m0 m1 m4 u6
    ·exact FQ.g17 _k35 23 Q6 Q1 Q3 F5 F3 ut ie lm high.eq m9 k2 y y2 m0 m1 m4 u6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 m9 with m0|⟨m0,m8,u2⟩|m0
   ·exact FQ.g17 _k35 24 Q6 Q1 Q7 Q3 F5 F6 F3 Q0 n7 av la high.eq m9 k2 y y2 m0
   ·exact FQ.g17 _k35 25 Q1 Q7 F5 F6 F3 Q0 n7 av lm la high.w2 m9 k2 y y2 m0 m8
   ·exact FQ.g17 _k35 26 Q6 Q1 Q7 F5 F3 n9 ut av ie lm high.eq high.w2 m9 k2 y y2 m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k35 27 Q6 Q1 Q7 F5 F6 F3 Q0 n7 av lm la high.eq high.w2 m9 k2 y y2
theorem cLocalG256At512x65_12:MixRules62 .psi 512 ⟨1771240425,1855431476,-1743360899,381649224,1058518359,-1440151583,-279160715,0,33699160,2880308165,26200882,39192327,-572392089,100,57701251,0,8571999⟩ 44074183:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have n9:=h.pay.floor;have Q0:=h.pay.pos;have Q1:=h.q.he.1;have Q2:=h.q.he.2;have Q3:=h.q.hv.1;have Q5:=h.q.hc;have Q6:=h.q.hL;have Q7:=h.q.hi;have Q8:=h.q.hr;have Q9:=h.q.ha;have F2:=h.limit;have F3:=h.cz;have F5:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m2,m7,k3,p5⟩|⟨m2,m7⟩|⟨m2,m7⟩|⟨m2,m7⟩|⟨m2,m7⟩
  ·rcases compatibleZero67x0 (mix) m2 (by decide) with ⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩
   ·exact FQ.g15 _k13 30 Q5 Q7 F5 F3 Q0 n7 un ue ezr erz kwz m2 m7 p5 u0
   ·exact FQ.g15 _k13 31 Q5 Q7 F5 Q0 n7 un ue ezr erz kwz m2 m7 p5 u0 k6
  ·rcases h.noGPay with m0|⟨m0,m8⟩|m0
   ·exact _P fun z=>FQ.f8 _k6 0 Q1 Q3 h.q.hv.2 F5 h.so az hz.hw m2 m0
   ·rcases h.cash67 with m1|⟨m1,m4⟩
    ·exact _P fun z=>FQ.f1 _k0 1 m0 m1
    ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m3,m6⟩|⟨m3,m6,u4⟩
     ·exact FQ.g16 _k24 21 Q5 Q6 Q3 Q8 F5 F3 n9 ur ue ezr erz az m2 m7 m4 m6
     ·exact FQ.g16 _k24 22 Q5 Q6 Q3 Q8 F5 n9 ur ue ezr erz az m2 m7 m4 m6 u4
   ·rcases h.zeros60 with ⟨m1,m4⟩|⟨m1,m4⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩
    ·rcases h.cash67 with m3|⟨m3,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m1 m3
     ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m5,u5⟩|⟨m5,u5,u8⟩
      ·exact FQ.g16 _k24 23 Q5 Q6 Q3 Q8 F5 F3 ur ezr erz az hz.hw m2 m7 m0 m6 u5
      ·exact FQ.g16 _k24 24 Q5 Q6 Q3 Q8 F5 ur ezr erz az hz.hw m2 m7 m0 m6 u5 u8
    ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m3,m6⟩|⟨m3,m6,u4⟩
     ·exact FQ.g16 _k24 25 Q5 Q6 Q2 Q7 F5 F3 F2 n7 un ez ezr m2 m7 m0 m4 m6
     ·exact FQ.g16 _k24 26 Q5 Q6 Q2 Q7 F5 F2 n7 un ez ezr m2 m7 m0 m4 m6 u4
    ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m3,m6⟩|⟨m3,m6,u4⟩
     ·exact FQ.g16 _k24 27 Q5 Q6 Q1 Q7 Q3 F5 F3 F2 ut ezr erz m2 m7 m1 u6 m6
     ·exact FQ.g16 _k24 28 Q5 Q6 Q1 Q7 Q3 F5 F2 ut ezr erz m2 m7 m1 u6 m6 u4
    ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m3,m6⟩|⟨m3,m6,u4⟩
     ·rcases h.zero66 with m5|m5|m5|m5
      ·exact _P fun z=>FQ.f1 _k0 0 m1 m5
      ·exact _P fun z=>FQ.f3 _k2 0 m4 m5
      ·rcases h.zero67 with u1|u1|u1|⟨u1,k1⟩|u1|u1|u1
       ·exact _P fun z=>FQ.f1 _k0 0 m1 u1
       ·exact _P fun z=>FQ.f3 _k2 0 m4 u1
       ·exact FQ.g16 _k24 29 Q5 Q6 Q1 Q7 Q8 F5 F3 F2 ut erz hz.hw m2 m7 m1 m6 u1
       ·exact FQ.g16 _k24 30 Q5 Q6 Q7 Q3 Q8 F5 F3 F2 ut erz m2 m7 m1 m6 m5 k1
       ·exact FQ.g16 _k24 31 Q5 Q6 Q7 Q3 Q8 F5 F3 ut erz m2 m7 m1 u6 m6 m5 u1
       ·exact FQ.g16 _k25 0 Q5 Q6 Q7 Q3 Q8 F5 F3 F2 ut erz m2 m7 m1 m6 m5 u1
       ·exact FQ.g16 _k25 1 Q5 Q6 Q1 Q7 Q3 Q8 F5 F3 F2 ut erz m2 m7 m1 m6 u1
      ·rcases h.zero67 with u1|u1|u1|⟨u1,k1⟩|u1|u1|u1
       ·exact _P fun z=>FQ.f1 _k0 0 m1 u1
       ·exact _P fun z=>FQ.f3 _k2 0 m4 u1
       ·exact FQ.g16 _k25 2 Q5 Q6 Q1 Q7 F5 F3 ut ezr erz hz.hw m2 m7 m1 m6 m5 u1
       ·exact FQ.g16 _k25 3 Q5 Q6 Q7 Q3 F5 F3 n7 un ezr erz hz.hw m2 m7 m6 m5 u1
       ·exact FQ.g16 _k25 4 Q5 Q6 Q1 Q7 Q3 F5 F3 n7 un ezr erz m2 m7 u6 m6 u1
       ·exact FQ.g16 _k25 5 Q5 Q6 Q1 Q7 Q3 F5 F3 n7 un ezr erz m2 m7 m6 m5 u1
       ·exact FQ.g16 _k25 6 Q5 Q6 Q1 Q7 Q3 Q8 F5 F3 ut erz m2 m7 m1 m6 m5 u1
     ·exact FQ.g16 _k25 7 Q5 Q6 Q2 Q7 Q3 F5 F2 n7 un ezr erz m2 m7 u6 m6 u4
    ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m3,m6⟩|⟨m3,m6,u4⟩
     ·exact FQ.g16 _k25 8 Q5 Q6 Q3 Q9 F5 F3 re ut ue erz m2 m7 m1 u3 u6 m6
     ·exact FQ.g16 _k25 9 Q5 Q6 Q3 Q9 F5 re ut ue erz m2 m7 m1 u3 u6 m6 u4
    ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m3,m6⟩|⟨m3,m6,u4⟩
     ·rcases h.zero67 with m5|m5|m5|⟨m5,u5⟩|m5|m5|m5
      ·exact _P fun z=>FQ.f1 _k0 0 m1 m5
      ·exact _P fun z=>FQ.f3 _k2 0 m4 m5
      ·exact FQ.g16 _k25 10 Q5 Q6 Q1 Q7 Q3 Q8 F5 F3 F2 ut erz m2 m7 m1 m6 m5
      ·exact FQ.g16 _k25 11 Q5 Q6 Q7 Q3 Q8 F5 F3 F2 ut ue erz m2 m7 m1 m6 u5
      ·exact FQ.g16 _k25 12 Q5 Q6 Q7 Q3 Q8 F5 F3 ut erz hz.hw m2 m7 m1 u6 m6 m5
      ·exact FQ.g16 _k25 13 Q5 Q6 Q7 Q3 Q8 F5 F3 F2 ut ue erz m2 m7 m1 m6 m5
      ·exact FQ.g16 _k25 14 Q5 Q6 Q7 Q3 Q8 F5 F3 F2 ut erz hz.hw m2 m7 m1 m6 m5
     ·exact FQ.g16 _k25 15 Q5 Q6 Q2 Q7 F5 F2 n7 un ez ezr m2 m7 m0 u6 m6 u4
    ·rcases compatibleZero67x1 (mix) m2 (by decide) with ⟨m3,m6⟩|⟨m3,m6,u4⟩
     ·rcases h.zero67 with m5|m5|m5|⟨m5,u5⟩|m5|m5|m5
      ·exact _P fun z=>FQ.f1 _k0 0 m1 m5
      ·exact _P fun z=>FQ.f3 _k2 0 m4 m5
      ·exact FQ.g16 _k25 10 Q5 Q6 Q1 Q7 Q3 Q8 F5 F3 F2 ut erz m2 m7 m1 m6 m5
      ·exact FQ.g16 _k25 11 Q5 Q6 Q7 Q3 Q8 F5 F3 F2 ut ue erz m2 m7 m1 m6 u5
      ·exact FQ.g16 _k25 16 Q5 Q6 Q7 Q3 Q8 F5 F3 ut erz hz.hw m2 m7 m1 u6 m6 m5
      ·exact FQ.g16 _k25 13 Q5 Q6 Q7 Q3 Q8 F5 F3 F2 ut ue erz m2 m7 m1 m6 m5
      ·exact FQ.g16 _k25 1 Q5 Q6 Q1 Q7 Q3 Q8 F5 F3 F2 ut erz m2 m7 m1 m6 m5
     ·exact FQ.g16 _k25 17 Q5 Q6 Q2 Q7 F5 F2 n7 un ez ezr erz m2 m7 u6 m6 u4
  ·rcases h.noGPay with m0|⟨m0,m8⟩|m0
   ·exact _P fun z=>FQ.f8 _k6 9 Q1 Q3 h.q.hv.2 F5 h.so az hz.hw m2 m0
   ·rcases h.cash67 with m1|⟨m1,m4⟩
    ·exact _P fun z=>FQ.f1 _k0 1 m0 m1
    ·obtain ⟨m3,m6⟩:=compatibleZero67x2 (mix) m2 (by decide)
     exact FQ.g16 _k25 18 Q5 Q6 Q3 Q8 F5 F3 n9 ur ue ezr erz az m2 m7 m4 m6
   ·rcases h.zeros60 with ⟨m1,m4⟩|⟨m1,m4⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩
    ·rcases h.cash67 with m3|⟨m3,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m1 m3
     ·obtain ⟨m5,u5⟩:=compatibleZero67x2 (mix) m2 (by decide)
      exact FQ.g16 _k25 19 Q5 Q6 Q3 Q8 F5 F3 ur ezr erz az hz.hw m2 m7 m0 m6 u5
    ·obtain ⟨m3,m6⟩:=compatibleZero67x2 (mix) m2 (by decide)
     exact FQ.g16 _k25 20 Q5 Q6 Q2 Q7 F5 F3 F2 n7 un ez ezr m2 m7 m0 m4 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x2 (mix) m2 (by decide)
     exact FQ.g16 _k25 21 Q5 Q6 Q1 Q7 Q3 F5 F3 F2 ut ezr erz m2 m7 m1 u6 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x2 (mix) m2 (by decide)
     exact FQ.g16 _k25 22 Q5 Q6 Q2 Q7 Q3 F5 F3 F2 n7 un ezr erz m2 m7 u6 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x2 (mix) m2 (by decide)
     exact FQ.g16 _k25 23 Q5 Q6 Q3 Q9 F5 F3 re ut ue erz m2 m7 m1 u3 u6 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x2 (mix) m2 (by decide)
     exact FQ.g16 _k25 24 Q5 Q6 Q2 Q7 F5 F3 F2 n7 un ez ezr m2 m7 m0 u6 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x2 (mix) m2 (by decide)
     exact FQ.g16 _k25 25 Q5 Q6 Q2 Q7 F5 F3 F2 n7 un ez ezr erz m2 m7 u6 m6
  ·rcases h.noGPay with m0|⟨m0,m8⟩|m0
   ·exact _P fun z=>FQ.f8 _k6 10 Q1 Q3 h.q.hv.2 F5 h.so az hz.hw m2 m0
   ·rcases h.cash67 with m1|⟨m1,m4⟩
    ·exact _P fun z=>FQ.f1 _k0 1 m0 m1
    ·obtain ⟨m3,m6⟩:=compatibleZero67x3 (mix) m2 (by decide)
     exact FQ.g16 _k25 26 Q5 Q6 Q1 Q3 Q8 Q9 F5 F3 n9 av ur erz m2 m7 m4 m6
   ·rcases h.zeros60 with ⟨m1,m4⟩|⟨m1,m4⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩
    ·rcases h.cash67 with m3|⟨m3,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m1 m3
     ·obtain ⟨m5,u5⟩:=compatibleZero67x3 (mix) m2 (by decide)
      exact FQ.g16 _k25 27 Q5 Q6 Q1 Q3 Q8 Q9 F5 F3 av ur erz m2 m7 m0 m6 u5
    ·obtain ⟨m3,m6⟩:=compatibleZero67x3 (mix) m2 (by decide)
     exact FQ.g16 _k25 28 Q5 Q6 Q2 Q7 F5 F3 F2 n7 un ez ezr m2 m7 m0 m4 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x3 (mix) m2 (by decide)
     exact FQ.g16 _k25 29 Q5 Q6 Q1 Q7 Q3 F5 F3 F2 ut ezr erz m2 m7 m1 u6 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x3 (mix) m2 (by decide)
     exact FQ.g16 _k25 30 Q5 Q6 Q2 Q7 Q3 F5 F3 F2 n7 un ezr erz m2 m7 u6 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x3 (mix) m2 (by decide)
     exact FQ.g16 _k25 31 Q5 Q6 Q7 Q3 Q8 F5 F3 re ut erz m2 m7 m1 u3 u6 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x3 (mix) m2 (by decide)
     exact FQ.g16 _k26 0 Q5 Q6 Q2 Q7 F5 F3 F2 n7 un ez ezr m2 m7 m0 u6 m6
    ·obtain ⟨m3,m6⟩:=compatibleZero67x3 (mix) m2 (by decide)
     exact FQ.g16 _k26 1 Q5 Q6 Q2 Q7 F5 F3 F2 n7 un ez ezr erz m2 m7 u6 m6
  ·rcases compatibleZero67x4 (mix) m2 (by decide) with ⟨m0,m8,u2⟩|⟨m0,m8,u2⟩|⟨m0,m8⟩
   ·exact FQ.g15 _k14 0 Q5 Q6 Q7 F5 F3 Q0 ut uv uk ez kz kwz m2 m7 u2
   ·exact FQ.g15 _k14 1 Q5 Q6 Q7 F5 Q0 ut uv uk ez kz kwz m2 m7 m8 u2
   ·exact FQ.g15 _k14 2 Q5 Q6 Q7 F5 F3 Q0 ut uv uk ez kz kwz m7 m0 m8
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have n9:=h.pay.floor;have Q0:=h.pay.pos;have Q1:=h.q.he.1;have Q3:=h.q.hv.1;have Q6:=h.q.hL;have Q7:=h.q.hi;have Q9:=h.q.ha;have F3:=h.cz;have F5:=h.b0;have F6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m2,m7⟩|⟨m2,m7⟩|⟨m2,m7,k3⟩|⟨m2,m7,k3⟩|⟨m2,m7⟩
  ·rcases hf with m0|m0
   ·rcases compatibleFar67x0 (costs53 mix hp) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g17 _k35 28 Q6 Q7 h.q.hK F5 F3 Q0 n7 n9 uv av uk cm hg ie m7 m0 m4
    ·exact FQ.g16 _k26 2 Q6 Q1 Q7 F5 F6 F3 Q0 um ut cm hg ie m7 m0 m1 u3
   ·rcases compatibleFar67x0 (costs53 mix hp) m2 (by decide) with ⟨m1,m4⟩|⟨m1,m4,u3⟩
    ·exact FQ.g17 _k35 29 Q6 Q1 Q7 Q3 F5 F6 F3 Q0 n7 un av cm hg m2 m7 m0 m4
    ·exact FQ.g17 _k35 30 Q6 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av cm hg m2 m7 m0 u3
  ·rcases hf with m0|m0
   ·rcases h.far1 hg more m2 with m1|m1
    ·obtain ⟨m3,m6,u4⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
     exact FQ.g16 _k26 3 Q6 Q1 Q7 F5 F6 F3 Q0 um ut cm hg ie m2 m7 m0 u4
    ·rcases h.bucket hg with m3|⟨m3,m6⟩|⟨m3,m6⟩|⟨m3,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m3
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g16 _k26 4 Q6 Q1 Q7 F5 F6 F3 Q0 um ut ie m2 m7 m0 m1 m6 u8
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g16 _k26 5 Q6 Q1 Q7 F5 F6 F3 Q0 um ut ie m2 m7 m0 m3 m6 u8
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g16 _k26 6 Q6 Q1 Q7 F5 F6 F3 Q0 um ut ie m2 m7 m0 m3 m6 u8
   ·rcases h.far1 hg more m2 with m1|m1
    ·obtain ⟨m3,m6,u4⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
     exact FQ.g17 _k35 31 Q6 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av cm hg m2 m7 m0 u4
    ·rcases h.bucket hg with m3|⟨m3,m6⟩|⟨m3,m6⟩|⟨m3,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m3
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g17 _k36 0 Q6 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av m2 m7 m0 m1 m6 u8
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g17 _k36 1 Q6 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av m2 m7 m0 m3 m6 u8
     ·obtain ⟨m5,u5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m2 (by decide)
      exact FQ.g17 _k36 2 Q6 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av m2 m7 m0 m3 m6 u8
  ·rcases id hp with m0|⟨m0,m8⟩|m0
   ·exact _P fun z=>FQ.f3 _k2 1 m2 m0
   ·rcases compatibleFar67x2 (costs53 mix hp) m2 (by decide) with ⟨m1,m4,u3⟩|⟨m1,m4⟩
    ·exact FQ.g16 _k26 7 Q1 Q7 F5 F6 F3 Q0 um ut cm hg ie gr m2 k3 m8 u3
    ·exact _P fun z=>FQ.f3 _k2 2 m0 m1
   ·rcases compatibleFar67x2 (costs53 mix hp) m2 (by decide) with ⟨m1,m4,u3⟩|⟨m1,m4⟩
    ·exact _P fun z=>FQ.f3 _k2 3 m0 m1
    ·exact FQ.g17 _k36 3 Q6 Q7 F5 F3 n9 um ut uv av cm ie gr her hw k3 m0 m4
  ·obtain ⟨m0,m8⟩:=compatibleFar67x3 (costs53 mix hp) m2 (by decide)
   exact FQ.g17 _k36 4 Q6 Q7 F5 F3 n9 um ut uv av cm ie gr her hw m2 k3 m8
  ·obtain ⟨m0,m8⟩:=compatibleFar67x4 (costs53 mix hp) m2 (by decide)
   exact FQ.g17 _k36 5 Q6 Q7 F5 F3 n9 um ut uv av cm ie gr her hw m2 m7 m8
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have Q0:=h.pay.pos;have Q1:=h.q.he.1;have Q3:=h.q.hv.1;have Q5:=h.q.hc;have Q7:=h.q.hi;have Q9:=h.q.ha;have F3:=h.cz;have F5:=h.b0;have F6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m9|m9
  ·specialize eqn2 m9
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn m9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6⟩:=eqn2
      exact FQ.g18 _k43 6 Q5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hg hs hL wax1 m0 m3 m6
     ·obtain ⟨m3,m6⟩:=eqn2
      exact FQ.g17 _k36 6 Q5 Q1 Q7 F5 F6 F3 Q0 um ut hg ie hs hL wax0 wax1 m1 m6
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m4⟩
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5⟩:=eqn2
       exact FQ.g17 _k36 7 Q5 Q1 Q7 F5 F6 F3 Q0 um ut hg ie hs hL wax1 m0 m5 u5
      ·obtain ⟨m5,u5⟩:=eqn2
       exact FQ.g17 _k36 7 Q5 Q1 Q7 F5 F6 F3 Q0 um ut hg ie hs hL wax1 m0 m5 u5
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m4 m5
      ·obtain ⟨m5,u5⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m4 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6,u4,k5⟩:=eqn2
      exact FQ.g18 _k43 7 Q5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hg hs wax1 wax3 m0 m3 k5
     ·obtain ⟨m3,m6,u4,k5⟩:=eqn2
      exact FQ.g17 _k36 8 Q5 Q1 Q7 F5 F6 F3 Q0 um ut hg ie hs wax0 wax1 wax3 m1 k5
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m4⟩
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g17 _k36 9 Q5 Q1 Q7 F5 F6 F3 Q0 um ut hg ie hs wax1 wax3 m0 m5 k0
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g17 _k36 9 Q5 Q1 Q7 F5 F6 F3 Q0 um ut hg ie hs wax1 wax3 m0 m5 k0
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m4 m5
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m4 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6,u4,k5⟩:=eqn2
      exact FQ.g18 _k43 8 Q5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hg hs wax1 wax3 m0 m3 k5
     ·rcases nearDiv53 nuq2 with m3|⟨m3,m6⟩
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g18 _k43 9 Q5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hg hs wax1 wax3 m0 m3 k0
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 3 hg m6 m5
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m4⟩
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g18 _k43 10 Q5 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av hg hs wax0 wax1 wax3 m3 k0
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact FQ.g17 _k36 10 Q5 Q1 Q7 F5 F6 F3 Q0 um ut ie hs m9 wax1 wax3 m0 m1 k0
     ·rcases nu with m3|m3
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 3 hg m4 m5
      ·obtain ⟨m5,u5,u8,k0⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 3 hg m4 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6,u4⟩:=eqn2
      exact FQ.g18 _k44 0 Q5 Q1 Q7 Q9 F5 F6 F3 Q0 n7 av ue ie hs lmu2 m9 wax2 m0 u4
     ·obtain ⟨m3,m6,u4⟩:=eqn2
      exact FQ.g18 _k44 0 Q5 Q1 Q7 Q9 F5 F6 F3 Q0 n7 av ue ie hs lmu2 m9 wax2 m0 u4
    ·rcases nu with m1|m1
     ·obtain ⟨m3,m6,u4⟩:=eqn2
      exact FQ.g18 _k44 0 Q5 Q1 Q7 Q9 F5 F6 F3 Q0 n7 av ue ie hs lmu m9 wax2 m1 u4
     ·obtain ⟨m3,m6,u4⟩:=eqn2
      exact FQ.g16 _k26 8 Q5 Q1 Q7 h.q.hr F5 F6 F3 Q0 n7 ur ie hs m9 wax0 wax2 u4
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m0|m0
   ·rcases nu with m1|m1
    ·exact FQ.g19 _k47 7 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av cm hs hL lmu2 m9 y2 y m0 m1
    ·exact FQ.g19 _k47 8 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av cm hs lmu2 lmu m9 y2 y m0 m1
   ·rcases nearDiv53 nuq2 with m1|⟨m1,m4⟩
    ·rcases nu with m3|m3
     ·exact FQ.g19 _k47 9 Q1 Q7 F5 F6 F3 Q0 n7 un av cm ie hs lmu m9 y2 y m0 m1 m3
     ·exact FQ.g18 _k44 1 Q1 Q7 F5 F6 F3 Q0 um ut cm ie hs lmu2 m9 y2 y m0 m1 m3
    ·rcases nu with m3|m3
     ·exact FQ.g19 _k47 10 Q1 Q7 Q9 F5 F6 F3 Q0 n7 av ur cm ie hs lmu m9 y2 y m0 m3
     ·exact FQ.g18 _k44 2 Q1 Q7 F5 F6 F3 Q0 n7 un ur cm ie hs m9 y2 y m0 m1 m3
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n7:=h.pay.pole.1;have n9:=h.pay.floor;have Q0:=h.pay.pos;have Q1:=h.q.he.1;have Q3:=h.q.hv.1;have Q4:=h.q.hv.2;have Q5:=h.q.hc;have Q6:=h.q.hL;have Q7:=h.q.hi;have Q9:=h.q.ha;have F3:=h.cz;have F5:=h.b0;have F6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m9|⟨m9,k2⟩|⟨m9,k2⟩|⟨m9,k2⟩
  ·have extra:=mainY m9
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one m9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k6 1 Q3 Q4 Q9 F5 F6 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k6 2 Q3 Q4 Q9 F5 F6 hg hw high.eq wax0
   ·obtain ⟨m0,m8,u2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact FQ.g17 _k36 11 Q5 Q3 F5 F6 F3 Q0 n7 av hg ie la hw high.eq wax0 wax1 wax2 u2
   ·obtain ⟨m0,m8⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (230) with m1|m1
    ·rcases step53 r (460) with m3|m3
     ·exact _P fun z=>FQ.f8 _k6 3 Q3 Q4 Q9 F5 F6 hg high.eq wax0 m3
     ·exact FQ.g17 _k36 12 Q5 Q6 Q3 F5 F6 F3 Q0 ut av hg la high.eq wax0 wax1 m8 m1 m3
    ·rcases h.uCases with m3|⟨m3,m6,u4,k5,p6⟩
     ·exact FQ.g16 _k26 9 Q5 Q6 Q1 Q7 F5 F6 F3 Q0 n7 ie m9 wax0 wax1 m8 m1 m3
     ·rcases step53 r (462) with m5|m5
      ·exact _P fun z=>FQ.f9 _k7 6 Q3 F5 F6 hg ie high.eq wax0 m1 u4 m5
      ·exact FQ.g16 _k26 10 Q5 Q6 Q1 Q7 F5 F6 F3 Q0 uv m9 wax0 wax1 m8 m3 m6 m5
   ·obtain ⟨m0,m8,u2,u0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g17 _k36 13 Q5 Q1 Q7 Q3 F5 F6 F3 Q0 n7 av hg la high.eq wax0 wax1 wax3 u0
   ·obtain ⟨m0,m8,u2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (358) with m1|m1
    ·rcases splitGap53 h.q.hp (by decide) (178) with m3|m3
     ·exact _P fun z=>FQ.f9 _k7 0 h.q.he.2 Q3 Q4 Q9 F5 F6 hg high.eq wax0 m3
     ·exact _P fun z=>FQ.f9 _k7 1 Q3 Q9 F5 F6 hg ie high.eq wax0 m1 m3
    ·rcases h.uCases with m3|⟨m3,m6,u4,k5,p6⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with m5|m5
      ·rcases h.vCases with u1|⟨u1,k1,k8,p1,n1,n2⟩
       ·exact FQ.g16 _k26 11 Q5 Q6 Q7 F5 F6 F3 Q0 n7 m9 wax0 wax2 u2 m1 m3 m5 u1
       ·exact _P fun z=>FQ.f6 _k4 0 h.q.he.2 hg high.eq wax0 m5 k1 p1
      ·rcases step53 w (666) with u1|u1
       ·exact FQ.g16 _k26 12 Q5 Q6 Q1 Q7 F5 F3 Q0 n7 ie m9 wax0 wax2 u2 m3 m5 u1
       ·exact FQ.g16 _k26 13 Q5 Q6 Q1 Q3 F5 F6 F3 Q0 n7 ie m9 wax0 wax2 u2 m3 u1
     ·rcases step53 k (333) with m5|m5
      ·rcases step53 e (0) with u1|u1
       ·exact _P fun z=>FQ.f9 _k7 7 Q3 F5 F6 hg ie high.eq wax0 u4 m5 u1
       ·exact FQ.g17 _k36 14 Q5 Q6 Q3 F5 F6 F3 Q0 um hg high.eq wax0 wax2 u2 m6 u4 m5 u1
      ·rcases h.fix with u1|⟨u1,k1,k8⟩
       ·exact _P fun z=>FQ.f1 _k0 1 m6 u1
       ·rcases h.cash67 with u7|⟨u7,k4⟩
        ·exact _P fun z=>FQ.f1 _k0 1 m6 u7
        ·rcases step53 r (360) with u9|u9
         ·exact _P fun z=>FQ.f5 _k3 2 hg high.eq wax0 u4 m5 u9
         ·exact FQ.g17 _k36 15 Q5 Q6 Q1 Q7 F5 F3 Q0 um high.eq m9 wax0 wax2 u2 m5 k1 k4 u9
   ·rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩|⟨m0,m8,u2,u0,k6⟩
    ·rcases h.cash67 with m1|⟨m1,m4⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m0 m1
     ·obtain ⟨m3,m6,u4,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (170) with m5|m5
      ·exact FQ.g17 _k36 16 Q5 Q3 Q9 F5 F3 n9 av ie lm high.w2 m9 wax0 wax1 wax2 m4 u4 m5
      ·rcases h.uCases with u1|⟨u1,k1,k8,p1,n1⟩
       ·rcases splitGap53 h.modT (by decide) (170) with u7|u7
        ·rcases step53 p (658) with u9|u9
         ·rcases step53 a (1) with k7|k7
          ·exact _P fun z=>FQ.f10 _k8 0 Q1 Q7 un high.eq m9 wax0 m4 m5 u7 u9 k7
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with k9|k9
           ·exact _P fun z=>FQ.f2 _k1 6 ay k7 k9
           ·rcases step53 k (426) with n0|n0
            ·exact _P fun z=>FQ.f11 _k9 1 Q3 un ie lm high.eq high.w5 m9 wax0 m4 u7 u9 n0
            ·exact FQ.g17 _k36 17 Q5 Q1 Q7 F5 F3 ie high.eq m9 wax0 wax1 wax2 m4 u4 u1 u7 u9 n0
         ·rcases step53 k (426) with k7|k7
          ·exact FQ.g17 _k37 0 Q5 Q3 F5 F3 ie high.eq high.w5 m9 wax0 wax1 wax2 m4 u4 m5 u1 u7 k7
          ·exact FQ.g17 _k37 1 Q5 Q1 Q7 F5 F3 ie high.eq m9 wax0 wax1 wax2 m4 u4 m5 u1 u7 k7
        ·rcases step53 k (426) with u9|u9
         ·exact FQ.g17 _k37 2 Q5 Q3 F5 F3 n9 ie high.eq high.w5 m9 wax0 wax1 wax2 m4 u4 m5 u1 u9
         ·rcases step53 T (686) with k7|k7
          ·rcases splitGap53 h.modT (by decide) (171) with k9|k9
           ·exact FQ.g17 _k37 3 Q5 Q1 Q7 F5 F3 ie high.eq m9 wax0 wax1 wax2 m4 u4 m5 u1 u9 k9
           ·exact _P fun z=>FQ.f2 _k1 7 un k7 k9
          ·rcases splitGap53 h.modT (by decide) (171) with k9|k9
           ·exact _P fun z=>FQ.f2 _k1 8 u1 k7 k9
           ·exact FQ.g17 _k37 4 Q5 Q1 Q7 F5 F3 n9 ie high.eq m9 wax0 wax1 wax2 u4 m5 u1 u9 k9
       ·rcases splitGap53 h.q.hp (by decide) (171) with u7|u7
        ·exact FQ.g17 _k37 5 Q5 F5 F3 n9 uv ie lm high.eq m9 wax0 wax1 wax2 m4 u4 u1 k8 u7
        ·exact FQ.g17 _k37 6 Q5 Q1 Q7 F5 F3 n9 uv high.eq high.w5 m9 wax0 wax1 wax2 m4 u4 u1 u7
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (170) with m3|m3
     ·exact FQ.g17 _k37 7 Q5 Q3 Q9 F5 F3 ut ie high.eq high.w2 m9 wax0 wax1 wax2 m0 u0 u3 m3
     ·rcases step53 p (1679) with m5|m5
      ·exact FQ.g17 _k37 8 Q5 Q7 F5 F3 ut ie high.eq m9 wax0 wax1 wax2 m0 m8 u0 u3 m3 m5
      ·exact FQ.g17 _k37 9 Q5 Q1 Q7 F5 F3 ut ie high.eq m9 wax0 wax1 wax2 m0 m8 u3 m3 m5
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with m3|⟨m3,m6,u4,k5,p6,p8⟩
     ·exact FQ.g17 _k37 10 Q5 Q7 Q9 F5 F3 ut lm high.eq m9 wax0 wax1 wax2 m0 m8 u0 u3 m3
     ·exact _P fun z=>FQ.f6 _k4 1 h.q.he.2 Q7 high.w2 u2 m3 m6
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g17 _k37 11 Q5 Q1 Q3 F5 F3 ut ie lm high.eq m9 wax0 wax1 wax2 m0 m8 u0 u3
    ·obtain ⟨m1,m4,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g17 _k37 11 Q5 Q1 Q3 F5 F3 ut ie lm high.eq m9 wax0 wax1 wax2 m0 m8 u0 u3
   ·rcases se m9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩|⟨m0,m8,u2,u0,k6⟩
     ·rcases h.cash67 with m1|⟨m1,m4⟩
      ·exact _P fun z=>FQ.f1 _k0 1 m0 m1
      ·obtain ⟨m3,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k37 12 Q5 Q6 Q1 Q7 F5 F3 n9 av ie lm high.eq high.w2 m9 wax0 y7 m4 m6
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k37 13 Q5 Q6 Q1 Q7 Q3 F5 F3 ut high.eq high.w2 m9 wax0 y7 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k37 14 Q5 Q6 Q7 F5 F3 ut ie lm high.w2 high.w5 m9 wax0 y7 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k37 15 Q5 Q6 Q1 Q3 F5 F3 ut ie lm high.eq m9 wax0 y7 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k37 15 Q5 Q6 Q1 Q3 F5 F3 ut ie lm high.eq m9 wax0 y7 m0 m8 u0 m4
    ·rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0⟩|⟨m0,m8,u2,u0,k6⟩|⟨m0,m8,u2,u0,k6⟩
     ·rcases h.cash67 with m1|⟨m1,m4⟩
      ·exact _P fun z=>FQ.f1 _k0 1 m0 m1
      ·obtain ⟨m3,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k37 16 Q5 Q6 Q1 Q7 F5 F3 n9 av ie lm high.eq high.w2 m9 wax1 ge8 m4 m6
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k37 17 Q5 Q6 Q1 Q7 Q3 F5 F3 ut high.eq high.w2 m9 wax1 ge8 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k37 18 Q5 Q6 Q7 F5 F3 ut ie lm high.w2 high.w5 m9 wax1 ge8 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k37 19 Q5 Q6 Q1 Q3 F5 F3 ut ie lm high.eq m9 wax1 ge8 m0 m8 u0 m4
     ·obtain ⟨m1,m4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k37 19 Q5 Q6 Q1 Q3 F5 F3 ut ie lm high.eq m9 wax1 ge8 m0 m8 u0 m4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 m9 with m0|⟨m0,m8⟩|m0
   ·exact FQ.g17 _k37 20 Q6 Q1 Q7 Q3 Q9 F5 F6 F3 Q0 n7 av high.eq m9 k2 y y2 m0
   ·exact FQ.g17 _k37 21 Q1 Q7 Q3 F5 F6 F3 Q0 n7 av la high.eq m9 k2 y y2 m0 m8
   ·rcases h.mains60 high with ⟨m1,m4⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6⟩|⟨m1,m4,u3,u6,p4⟩|⟨m1,m4,u3,u6,p4⟩
    ·rcases h.cash67 with m3|⟨m3,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m1 m3
     ·exact FQ.g17 _k37 22 Q6 Q1 Q7 F5 F3 n9 av ie lm high.eq high.w2 m9 k2 y y2 m0 m6
    ·exact FQ.g17 _k37 23 Q6 Q1 Q7 Q3 F5 F3 ut high.eq high.w2 m9 k2 y y2 m0 m1 m4 u6
    ·exact FQ.g17 _k37 24 Q6 Q7 F5 F3 ut ie lm high.w2 high.w5 m9 k2 y y2 m0 m1 m4 u6
    ·exact FQ.g17 _k37 25 Q6 Q1 Q3 F5 F3 ut ie lm high.eq m9 k2 y y2 m0 m1 m4 u6
    ·exact FQ.g17 _k37 25 Q6 Q1 Q3 F5 F3 ut ie lm high.eq m9 k2 y y2 m0 m1 m4 u6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 m9 with m0|⟨m0,m8,u2⟩|m0
   ·exact FQ.g17 _k37 26 Q6 Q1 Q7 Q3 F5 F6 F3 Q0 n7 av la high.eq m9 k2 y y2 m0
   ·exact FQ.g17 _k37 27 Q1 Q7 F5 F6 F3 Q0 n7 av lm la high.w2 m9 k2 y y2 m0 m8
   ·exact FQ.g17 _k37 28 Q6 Q1 Q7 F5 F3 n9 ut av ie lm high.eq high.w2 m9 k2 y y2 m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k37 29 Q6 Q1 Q7 F5 F6 F3 Q0 n7 av lm la high.eq high.w2 m9 k2 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section
set_option maxHeartbeats 8000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower
namespace _F11_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def VS:=m 4 (a (s v3 v4) v7)
def VT:=s (m 8 v3) (m 4 v7)
def VU:=a (s (s (m 2 v9) (m 5 (a (a VT v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def VV:=a (s (s (m 2 v9) (m 5 (a (a VT v14) v6))) (m 15 (s z1 v6))) (m 42 v0)
def VW:=a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)
def VX:=a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)
def VY:=s v3 v4
def VZ:=s v10 (m 2 v5)
def W0:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def W1:=s z1 v6
def W2:=s (s (s (m 5 (a (a VT v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def W3:=s (s (s (m 5 (a (a VT v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def W4:=a (a (s (m 2 v4) v7) z1) v6
def W5:=a (a (a (a (a (a (a (a (m 466400316 (s v0 v1)) (m 20939660 v1)) (m (-568547085) v2)) (m 192647041 v3)) (m 260892369 (s v4 v5))) (m (-437385501) v6)) (m (-273752075) (s v7 v5))) (m 2399376 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 93980740 v11)
def W6:=s (a (m 3 v6) v2) (m 2 v0)
def W7:=a (a (a (a (a (a (a (m 1562889371 (s v0 v1)) (m 1232795705 v1)) (m (-1697965266) v2)) (m 362751892 v3)) (m 1030821100 (s v4 v5))) (m (-1393556992) v6)) (m (-109560689) (s v7 v5))) (m 234552576 v8)
def W8:=a (a (a (a (a (a (a (m 1897938076 (s v0 v1)) (m 1812213825 v1)) (m (-1702480109) v2)) (m 397649944 v3)) (m 1008875006 (s v4 v5))) (m (-1406508949) v6)) (m (-459617478) (s v7 v5))) (m 143788392 v8)
def W9:=a (a (a (a (a (a (a (m 1507417512 (s v0 v1)) (m 1251296145 v1)) (m (-1715467362) v2)) (m 342288099 v3)) (m 1065687217 (s v4 v5))) (m (-718932668) v6)) (m (-45326947) (s v7 v5))) (m 338442508 v8)
def Wa:=a (a (a (a (a (a (a (m 1911556461 (s v0 v1)) (m 1807671952 v1)) (m (-1698183330) v2)) (m 461997758 v3)) (m 940991410 (s v4 v5))) (m 1402973168 v6)) (m (-414035670) (s v7 v5))) (m 156487125 v8)
def Wb:=a (a (a (a (a (a (a (m 1314582838 (s v0 v1)) (m 795421664 v1)) (m (-1286980293) v2)) (m 380685263 v3)) (m 673396329 (s v4 v5))) (m (-1054065592) v6)) (m 2832986 (s v7 v5))) (m 335320407 v8)
def Wc:=a (a (a (a (a (a (a (m 336678728 (s v0 v1)) (m 3000 v1)) (m (-539874901) v2)) (m 96724126 v3)) (m 340065584 (s v4 v5))) (m (-141366857) v6)) (m (-29303976) (s v7 v5))) (m 60122042 v8)
def Wd:=s v4 v6
def We:=m 20 (s (a (m 3 W1) v2) (m 2 v0))
def Wf:=a (a (a (a (a (a (m 1630545684 (s v0 v1)) (m 1210231624 v1)) (m (-1676618815) v2)) (m 492780433 v3)) (m 883226749 (s v4 v5))) (m (-1375991182) v6)) (m 405588424 v7)
def Wg:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 W1)) v6) z1)
def Wh:=s (a (m 5 (a (a VT v8) v6)) (m 15 v6)) (m 42 v0)
def Wi:=s v1 (m 2 v0)
def Wj:=m 4 (a VY v15)
def Wk:=a (s (m 4 v2) (m 3 v0)) v1
def Wl:=a (a VU (k 21)) (m 15 v15)
def Wm:=a (a VU (k 31)) (m 15 v15)
def Wn:=a (a VV (k 21)) (m 15 v14)
def Wo:=m 31 v0
def Wp:=m 20 (s (a (a (m 2 W1) v4) z1) (m 2 v7))
def Wq:=m 2 (k 32)
def Wr:=m 4 (a VY v5)
def Ws:=m 2 (k 64)
def Wt:=m 2 (k 1024)
def Wu:=a (a VV (k 31)) (m 15 v14)
def Wv:=m 4 (a (s v2 v3) v5)
def Ww:=m 2 (k 128)
def Wx:=s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def Wy:=s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1
def Wz:=m 3 (k 32)
def WA:=m 2 (k 512)
def WB:=m 5 (a (a VT v15) v6)
def WC:=a z0 z1
def WD:=m 2 v11
def WE:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 W1)) (m 3 v6)) v0) (k 8))
def WF:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 W1)) (m 7 v6)) (k 16))
def WG:=m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 W1)) (m 3 v6)) v0) (k 8))
def WH:=m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 W1)) (m 7 v6)) (k 16))
def WI:=m 3 (k 64)
def WJ:=m (-2) (k 32)
def WK:=s (s (s (a (m 5 (a (a VT v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def WL:=m (-6) (k 1024)
def WM:=s (s VT (k 34)) Wo
def WN:=m 2 (k 21)
def WO:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def WP:=m 64 (a (k 2) z1)
def WQ:=m 3 (k 128)
def WR:=m 4 (a VY v6)
def WS:=a v4 v0
def WT:=m 4 v10
def WU:=m 4 v11
def WV:=m 2 v10
def WW:=s v8 v9
def WX:=m 20 (s (a (k 3) v2) (m 2 v0))
def WY:=m 3 (k 1024)
def WZ:=s (m 8 v3) (m 4 v15)
def r_0:=s (m 8 v3) (m 4 v14)
def r_1:=m 5 (a (a VT v8) v6)
def r_2:=s (m 8 v2) (m 4 v5)
def r_3:=m 48 v0
def r_4:=s v4 v5
def r_5:=s v0 v1
def r_6:=m 2 v14
def r_7:=m (-6) (k 128)
def r_8:=m 4 (a VY v14)
def r_9:=m 4 (a VY v16)
def r_10:=a (k 10) z1
def r_11:=a (k 21) z1
def r_12:=s (a (k 34) Wo) z1
def r_13:=s (s (s (a WB (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def r_14:=a (m 2 v4) v0
def r_15:=s (a (m 3 v3) v1) (m 2 v0)
def r_16:=s (a (m 3 v4) v1) (m 2 v0)
def r_17:=s v2 v3
def r_18:=m 20 (a (s (a (s (m 3 v4) r_6) (m 2 W1)) v6) z1)
def r_19:=m 3 (k 512)
def r_20:=m 4 (k 512)
def r_21:=a (k 42) z1
def r_22:=a (k 25) z1
def r_23:=m 10 v5
def r_24:=a (a v15 (m 3 W1)) v6
def r_25:=m (-2) (k 128)
def r_26:=m (-4) (k 128)
def r_27:=m 15 v8
def r_28:=m 4 (k 64)
def r_29:=a (s (m 2 v4) v7) v6
def r_30:=a v6 (m 2 v2)
def r_31:=a v2 (m 3 v5)
def r_32:=s (m 2 v3) v5
def r_33:=m (-6) (k 64)
def r_34:=m (-2) (k 64)
def r_35:=m (-4) (k 64)
def r_36:=m 2 (a VY v7)
def r_37:=m (-3) (k 32)
def r_38:=m (-6) (k 32)
def r_39:=s (m 2 v7) (m 2 v0)
def r_40:=m 20 (a (s (m 3 v4) (m 2 v15)) (k 3))
def r_41:=k (-1024)
def r_42:=m 4 (k 1024)
def r_43:=s (a (a (s (m 2 v4) v16) z1) v6) v15
def r_44:=m 42 v0
def r_45:=k (-64)
def r_46:=m 2 v12
def cr:=E (a VY v7) z0
def z:=L (a r_30 (m 2 v5)) v4
def w:=L Wk (s (m 2 v3) v7)
def t:=L r_30 (a (s v4 v7) v0)
def cs:=L (a v6 v5) WS
def h:=L z0 v0
def i:=L z0 v10
def d:=L z0 v11
def f:=L z0 v12
def W:=L z0 v13
def bO:=L z0 v14
def A:=L z0 v5
def c:=L z0 v8
def o:=L z0 v9
def b:=L v1 v0
def b6:=T (a (a (a (a (a (a W7 (m 28272478 v9)) (m 42030433 v10)) (m 100 v11)) (m 58353341 v12)) (m 23917947 v13)) (m 13695086 v14)) z0
def y1:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) r_12
def fB:=L Wk (s (m 2 v3) v6)
def q:=L (a v0 v2) z1
def y:=L z0 v1
def e:=L z0 v2
def I6:=L (k 512) WR
def y7:=L (s (m 2 v6) (m 2 v0)) v7
def y9:=L v6 WS
def zU:=L (k 2) v0
def fD:=L v0 z0
def cW:=L (a (a WM v15) v6) v9
def b7:=L (k (-512)) v12
def cf:=L z0 v15
def j:=L z0 v4
def l:=L z0 v6
def bo:=L (k 512) VS
def b8:=L (m (-2) (k 512)) v13
def U:=L (m (-9) VS) v14
def cl:=L (m 2 v5) WS
def cv:=L (s (a (a (s WB WT) r_23) r_3) (k 28)) v9
def cO:=L v1 z0
def o1:=L WC v1
def hv:=L r_39 v15
def IW:=L VZ (m 4 (k 258))
def bp:=L v7 WS
def D:=L (a (a v6 v0) v2) z1
def J4:=L (m 4 (a (k 258) z1)) VZ
def hz:=L (s (a (s WB (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) Wo))
def b1:=L v15 (a r_14 z1)
def jJ:=L v3 (s v15 (m 2 v7))
def x:=L v6 z1
def Jq:=L (a (s v2 (m 2 v1)) z1) v0
def Jy:=L v0 (s v2 (m 2 v1))
def dC:=L (a v4 (m 2 v7)) (m 2 v15)
def g:=L (m 2 v5) v10
def o5:=L (s W2 WX) (m 2 v9)
def r:=L v10 z0
def bx:=L v15 z1
def fI:=L z0 (a Wl We)
def g8:=L z0 (a Wl Wp)
def jM:=L z0 (a Wl (m 20 (s r_24 (m 4 v7))))
def dD:=L z0 (a Wl Wg)
def fj:=L z0 (a (m 6 Wl) WE)
def eQ:=L z0 (a (m 12 Wl) WF)
def fk:=L z0 (a Wm We)
def eB:=L (s W2 (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def cy:=L v6 z0
def g9:=L z0 (a Wm Wp)
def eR:=L z0 (a Wm Wg)
def ga:=L z0 (a (m 6 Wm) WE)
def gb:=L z0 (a (m 12 Wm) WF)
def yX:=L v15 (m 2 v4)
def oc:=L (s W2 r_40) (m 2 v9)
def bF:=L v6 v4
def cB:=L (s W2 (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def N9:=L z0 (a Wm (m 20 (s r_24 (m 4 v7))))
def cC:=L (s W2 (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def rQ:=L (a WS v1) z1
def rR:=L z0 (a (a v2 v5) v0)
def NC:=L Wv (k (-512))
def NH:=L VY (m 2 (k 63))
def dM:=L z0 (a (a v3 v7) v0)
def d4:=L (m 11 VS) v14
def eC:=L (m 2 v2) (a v3 v0)
def rY:=L VS (m 512 (k (-2)))
def ol:=L (m 2 (a (k 63) z1)) Wd
def om:=L (m 512 (a (k (-2)) z1)) VS
def B:=L v2 z0
def cd:=E v2 z1
def dN:=E v6 z0
def I:=L z0 v7
def zd:=L (k 4) (s (m 2 v3) v7)
def iJ:=L VS (k (-512))
def b5:=L v5 z0
def t2:=L v2 (a v3 v7)
def gd:=L v7 (k (-1))
def Vh:=L (k 2) v1
def Vm:=L Wi (m 4 z0)
def f1:=L (m 4 WC) VZ
def zk:=L (n v0) v3
def eT:=L z1 v5
def gi:=L (k 3) v15
def BR:=L v10 (k 10)
def bN:=L v5 (a v3 v0)
def BW:=L r_10 v1
def D7:=L Wi (m 4 (k 2))
def xX:=L v0 z1
def zA:=L (m 4 (a (k 2) z1)) VZ
def zC:=L VZ (m 4 (k 3))
def bD:=L v5 z1
def zD:=L z1 v0
def Dx:=L (m 4 (a (k 3) z1)) Wi
def Dy:=L v1 (k 15)
def Dz:=L (a (k 15) z1) v1
def DA:=L Wi (m 4 (k 3))
def zE:=L (m 4 (a (k 3) z1)) VZ
def jv:=L (a v16 WD) (a v3 (m 2 v7))
def V:=L r_31 v16
def b3:=L (a v2 v5) z1
def dY:=L (k (-512)) v13
def dZ:=L (k 512) v11
def dp:=L (m (-2) (k 512)) v14
def jw:=L (s (m 11 VS) (m 15 (k 512))) v15
def fd:=L (s WD v0) v4
def g4:=L (s v11 (k 512)) v8
def bW:=T (a (a (a (a (a (a (a (a W7 (m 1020054973 v6)) (m 28272478 v9)) (m 42030433 v10)) (m (-716013786) v11)) (m 100 v12)) (m 58353341 v13)) (m 23917947 v14)) (m 13695086 v15)) z0
def J:=L (a v0 v2) v6
def jx:=L (s (a WD v4) v0) (a (m 2 v3) (m 2 v7))
def bE:=L z0 v16
def dq:=L (k 2) v10
def ew:=L (s (a (a (s (m 5 (a (a VT v16) v6)) WT) r_23) r_3) (k 28)) v9
def DB:=L (a (k 512) v6) v4
def rb:=L z0 VS
def zF:=L (m (-15) (k 512)) v15
def fz:=L v11 v4
def bi:=E v3 (s v4 v7)
def xY:=L (k (-512)) v14
def zG:=L (m (-10) (k 512)) v15
def e0:=L (m 4 (s (s (a v16 WD) v7) v4)) v17
def DC:=L v17 (k 512)
def e1:=L (s WU (m 2 WS)) v16
def DD:=L v16 (k 512)
def xZ:=L (m (-2) (k 512)) v15
def rc:=L WA v13
def DE:=L v17 WA
def DF:=L v16 WA
def zH:=L (k 512) v14
def zI:=L (m 6 (k 512)) v15
def DG:=L v17 r_19
def DH:=L v16 r_19
def fA:=E v11 (k 512)
def zJ:=L r_19 v14
def zK:=L (m 30 (k 512)) v15
def zL:=L r_20 v13
def lO:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def cV:=L (k 2) v4
def DI:=L (a (m (-6) (k 512)) (m 5 v17)) v15
def y0:=L WA v11
def DJ:=L (s v17 (k 512)) v13
def DK:=L (s v17 WA) v14
def lP:=L (a (m (-6) (k 512)) (m 5 v16)) v15
def DL:=L (s v16 (k 512)) v13
def lQ:=L (s v16 WA) v14
def DM:=L v16 (s WU (k 512))
def DN:=E v0 (k 512)
def DO:=L WA v0
def g5:=E v8 v11
def eK:=L (m 2 v2) v4
def dr:=L WU v13
def ey:=L WU v16
def y2:=E v11 r_19
def d0:=L WD (m 3 v8)
def zM:=L r_20 v8
def DP:=E Wr (m 0 (k 512))
def g6:=E v5 (s (a (m 2 v6) v7) v4)
def fC:=L Wk r_32
def hk:=L (a v4 z1) v5
def zN:=L (k 512) v6
def DQ:=E Wr (m 1 (k 512))
def DR:=E VS WA
def b0:=E v7 (s (a WD v16) v4)
def hl:=L (a v4 z1) v7
def d8:=L (a v6 v1) (a (a Wy v16) v0)
def DS:=L (m 0 (k 512)) v15
def DT:=E VS r_19
def DU:=L (m (-13) (k 512)) v15
def DV:=E VS r_20
def zO:=E WR (m 5 (k 512))
def jy:=E v6 (s (a (m 2 v7) v8) v4)
def zP:=L (k 512) v7
def DW:=L r_4 (m 2 (k 178))
def rd:=L (a v0 v2) v5
def DX:=L (m 2 (a (k 178) z1)) r_4
def DY:=L v4 (k 358)
def y3:=E VS (m 5 (k 512))
def DZ:=L (a (k 358) z1) v4
def y4:=L (m (-3) (k 512)) v15
def I0:=E (m 4 (a r_5 v3)) (m 5 (k 512))
def I1:=E v3 (s (a (m 2 v4) v5) v1)
def re:=E v5 z1
def I2:=L (k 4) (s (m 2 v0) v3)
def I3:=L (k 512) v4
def I4:=L (s v1 v2) (m 2 (k 179))
def lR:=L v2 z1
def lS:=E v16 z1
def d1:=L (a (a WM v16) v6) v9
def I5:=L (m 2 (a (k 179) z1)) Wd
def it:=L (k 3) v16
def lT:=E VS (m 6 (k 512))
def bX:=G (m 2 (s (m 3 v4) WD)) (a (m 3 (s v16 v0)) v6)
def lU:=L (m (-12) (k 512)) v15
def bl:=L v7 (s r_14 (m 4 v2))
def y5:=L W6 (s W4 v16)
def iu:=L (s WK (m 20 (s W4 v16))) (m 2 v9)
def fe:=L (m 5 v7) (a (a (s (a WU (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def lV:=L (s WK (m 20 W6)) (m 2 v9)
def jz:=L (s W4 v16) z0
def jA:=L (s (s (a (m 5 (a (a VT v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def I7:=L (m (-9) (k 512)) v15
def I8:=L (m 7 (k 512)) VS
def I9:=L (m 8 (k 512)) VS
def Ia:=E v11 WA
def y6:=L (m (-6) (k 512)) v15
def Ib:=L r_20 v11
def y8:=L VZ (m 4 z0)
def bj:=T (a (a (a (a (a (a Wc (m 10865626 v9)) (m 16229704 v10)) (m 100 v11)) (m 21381814 v12)) (m 11623815 v13)) (m 3662997 v14)) z0
def rf:=L v3 (k (-1))
def rg:=L (a (k (-1)) z1) v3
def hm:=L (a (s v15 (m 2 v7)) z1) v3
def Ic:=L (k 1024) WR
def M:=L r_41 v12
def N:=L (k 1024) VS
def bz:=L (m (-2) (k 1024)) v13
def zQ:=L VZ (m 4 (k 514))
def zR:=L (m 4 (a (k 514) z1)) VZ
def Id:=L Wv r_41
def Ie:=L VY (m 2 (k 127))
def zS:=L VS (m 1024 (k (-2)))
def zT:=L (m 1024 (a (k (-2)) z1)) VS
def ya:=L (m 2 (a (k 127) z1)) Wd
def ff:=L VS r_41
def If:=L VZ (m 4 (k 2))
def ck:=L r_41 v13
def cb:=L (k 1024) v11
def d2:=L (m (-2) (k 1024)) v14
def jB:=L (s (m 11 VS) (m 15 (k 1024))) v15
def d9:=L (s v11 (k 1024)) v8
def bJ:=T (a (a (a (a (a (a (a (a Wc (m 5000 v6)) (m 10865626 v9)) (m 16229704 v10)) (m (-230282616) v11)) (m 100 v12)) (m 21381814 v13)) (m 11623815 v14)) (m 3662997 v15)) z0
def iv:=L (a WD v16) (a v7 v4)
def zV:=L (a (k 1024) v6) v4
def zW:=L (m (-15) (k 1024)) v15
def yb:=L r_41 v14
def zX:=L (m (-10) (k 1024)) v15
def Ig:=L v17 (k 1024)
def zY:=L v16 (k 1024)
def yc:=L (m (-2) (k 1024)) v15
def hn:=L Wt v13
def Ih:=L v17 Wt
def zZ:=L v16 Wt
def A0:=L (k 1024) v14
def A1:=L (m 6 (k 1024)) v15
def Ii:=L v17 WY
def A2:=L v16 WY
def da:=E v11 (k 1024)
def lW:=L WY v14
def lX:=L (m 30 (k 1024)) v15
def iw:=L r_42 v13
def A3:=L v10 (k 7)
def Ij:=L (a (k 7) z1) v1
def Ik:=L Wi (m 4 z1)
def Il:=L (m 4 (a z1 z1)) VZ
def Im:=L (a WL (m 5 v17)) v15
def jC:=L Wt v11
def In:=L (s v17 (k 1024)) v13
def Io:=L (s v17 Wt) v14
def ho:=L (a WL (m 5 v16)) v15
def A4:=L (s v16 (k 1024)) v13
def hp:=L (s v16 Wt) v14
def Ip:=L v16 (s WU (k 1024))
def Iq:=E v0 (k 1024)
def Ir:=L Wt v0
def gH:=E v11 WY
def Is:=L (k 3) v17
def It:=L (s (a (a (s (m 5 (a (a VT v17) v6)) WT) r_23) r_3) (k 28)) v9
def Iu:=L (a (k 7) z1) v10
def rh:=L r_42 v8
def Iv:=E Wr (m 0 (k 1024))
def yd:=L (k 1024) v6
def Iw:=E Wr (m 1 (k 1024))
def A5:=E VS Wt
def Ix:=L (m 0 (k 1024)) v15
def ye:=E VS WY
def Iy:=L (m (-13) (k 1024)) v15
def A6:=E VS r_42
def Iz:=E Wr (m 5 (k 1024))
def IA:=L v4 (k 716)
def ri:=E VS (m 5 (k 1024))
def IB:=L (a (k 716) z1) v4
def yf:=L (m (-3) (k 1024)) v15
def hq:=E VS (m 6 (k 1024))
def rj:=L (m (-12) (k 1024)) v15
def fg:=L (k 2) W6
def IC:=L (m (-9) (k 1024)) v15
def A7:=L (m 7 (k 1024)) VS
def A8:=L (m 8 (k 1024)) VS
def A9:=E v11 Wt
def yg:=L WL v15
def Aa:=L r_42 v11
def be:=T (a (a (a (a (a W9 (m 28534339 v9)) (m 42612462 v10)) (m 4394152 v11)) (m 57799392 v12)) (m 18802362 v13)) z0
def bg:=L (m (-9) VS) v13
def fE:=L (s (a (a (s (m 5 (a (a VT v14) v6)) WT) r_23) r_3) (k 28)) v9
def Ab:=L VZ r_20
def jD:=L v7 z0
def ID:=L (m 4 (a (k 512) z1)) Wi
def IE:=L v1 (k 2049)
def IF:=L (a (k 2049) z1) v10
def jE:=L r_31 v14
def jF:=L (a (a WM v14) v6) v9
def IG:=L (m 4 (a (k 512) z1)) VZ
def Ac:=L WC v7
def rk:=L r_39 v14
def lY:=L (s (a (s (m 5 (a (a VT v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) Wo))
def bq:=L v14 (a r_14 z1)
def yh:=L v3 (s v14 (m 2 v7))
def hr:=L (a v4 (m 2 v7)) r_6
def yi:=L (s W3 WX) (m 2 v9)
def eZ:=L v14 z1
def yj:=L z0 (a Wn We)
def lZ:=L z0 (a Wn Wp)
def yk:=L z0 (a Wn (m 20 (s (a (a v14 (m 3 W1)) v6) (m 4 v7))))
def ix:=L z0 (a Wn r_18)
def rl:=L z0 (a (m 6 Wn) WG)
def yl:=L z0 (a (m 12 Wn) WH)
def gI:=L z0 (a Wu We)
def fh:=L (s W3 (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def gJ:=L z0 (a Wu Wp)
def fi:=L z0 (a Wu r_18)
def gK:=L z0 (a (m 6 Wu) WG)
def hs:=L z0 (a (m 12 Wu) WH)
def ym:=L (s W3 (m 20 (a (s (m 3 v4) r_6) (k 3)))) (m 2 v9)
def eL:=L (s W3 (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def g7:=E v14 z1
def ez:=L (s W3 (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def IH:=L (m 11 VS) v13
def rm:=L (a v15 WD) (a v3 (m 2 v7))
def bm:=L r_31 v15
def jG:=L (s (m 11 VS) (m 15 (k 1024))) v14
def cc:=T (a (a (a (a (a (a (a W9 (m 300850424 v6)) (m 28534339 v9)) (m 42612462 v10)) (m (-795262416) v11)) (m 4394152 v12)) (m 57799392 v13)) (m 18802362 v14)) z0
def Ad:=L (m (-15) (k 1024)) v14
def Ae:=L (m (-10) (k 1024)) v14
def cz:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def ht:=L (m 4 (s (s (a v15 WD) v7) v4)) v16
def hu:=L (s WU (m 2 WS)) v15
def II:=L v15 (k 1024)
def IJ:=L v15 Wt
def Af:=L (m 6 (k 1024)) v14
def IK:=L v15 WY
def Ag:=L (m 30 (k 1024)) v14
def IL:=L (a WL (m 5 v16)) v14
def o0:=L (a WL (m 5 v15)) v14
def IM:=L (s v15 (k 1024)) v13
def IN:=L v15 (s WU (k 1024))
def rn:=L WU v15
def bA:=E v7 (s (a WD v15) v4)
def f0:=L (a v6 v1) (a (a Wy v15) v0)
def IO:=L (m 0 (k 1024)) v14
def Ah:=L (m (-13) (k 1024)) v14
def IP:=L Wd (m 2 (k 460))
def IQ:=L (m 2 (a (k 460) z1)) Wd
def IR:=L (m (-3) (k 1024)) v14
def d3:=G (m 2 (s (m 3 v4) WD)) (a (m 3 (s v15 v0)) v6)
def ro:=L (m (-12) (k 1024)) v14
def Ai:=L W6 (s W4 v15)
def rp:=L (s r_13 (m 20 (s W4 v15))) (m 2 v9)
def yn:=L (s r_13 (m 20 W6)) (m 2 v9)
def yo:=L (s W4 v15) z0
def yp:=L (s (s (a WB (m 35 v6)) (k 25)) (m 21 v0)) v9
def IS:=L (m (-9) (k 1024)) v14
def yq:=L WL v14
def Aj:=E (a VY v14) z0
def gL:=L Wk (s (m 2 v3) v14)
def cw:=L r_30 (a (s v4 v14) v0)
def bb:=T (a (a (a (a (a (a Wf (m 27953100 v8)) (m 82737355 v9)) (m 202265692 v10)) (m 54364509 v11)) (m 31596451 v12)) (m 33710932 v13)) z0
def db:=L (k 128) v10
def rq:=L r_7 v13
def dc:=E Wj (k 128)
def bc:=L (k (-128)) v11
def bv:=L r_25 v12
def bh:=L r_26 v13
def b4:=L (m 2 v5) v9
def IT:=L (s (m 5 (s (s WZ (k 34)) Wo)) (m 40 v4)) (m 3 (a (a v8 (m 8 v9)) (m 4 v5)))
def IU:=L v3 (s v14 (m 2 v15))
def bs:=L v9 z0
def IV:=L (a (s v1 (m 2 v2)) z1) v0
def IX:=L v0 (s v1 (m 2 v2))
def cA:=E r_8 (k 128)
def iy:=L (a v4 r_6) (m 2 v15)
def IY:=L (s W0 WX) (m 2 v8)
def ds:=L r_30 (a (s v4 v15) v0)
def yr:=L z0 (a VX We)
def o2:=L z0 (a VX (m 20 (s (a (a (m 2 W1) v4) z1) (m 2 v15))))
def jH:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a r_0 v15) v6))) (m 15 W1)) r_44) (k 21)) (m 15 v15)) Wg)
def o3:=L z0 (a (m 6 VX) (m 20 (a (a (s (a (a (s (n v14) (m 12 v15)) (m 8 v4)) (m 10 W1)) (m 3 v6)) v0) (k 8))))
def rr:=L z0 (a (m 12 VX) (m 20 (a (s (a (a (s (m (-4) v14) (m 20 v15)) (m 16 v4)) (m 19 W1)) (m 7 v6)) (k 16))))
def ys:=L z0 (a VW We)
def hw:=L (s W0 (m 20 (s (a v15 (k 3)) (m 4 v14)))) (m 2 v8)
def hx:=L v14 WS
def yt:=L z0 (a VW (m 20 (s (a (a (m 2 W1) v4) z1) r_6)))
def yu:=L z0 (a VW Wg)
def yv:=L z0 (a (m 6 VW) (m 20 (a (a (s (a (a (s (n v15) (m 12 v14)) (m 8 v4)) (m 10 W1)) (m 3 v6)) v0) (k 8))))
def yw:=L z0 (a (m 12 VW) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v14)) (m 16 v4)) (m 19 W1)) (m 7 v6)) (k 16))))
def yx:=L z0 (a VX (m 20 (s (a (a v14 (m 3 W1)) v6) (m 4 v15))))
def IZ:=L (s W0 r_40) (m 2 v8)
def J0:=E WR (k 128)
def iz:=L (s W0 (m 10 (a (s (s (m 7 v15) (m 12 v14)) (m 4 v4)) (k 3)))) (m 2 v8)
def J1:=L z0 (a VW (m 20 (s r_24 (m 4 v14))))
def hy:=L (s W0 (m 20 (a (s (s (m 3 v15) (m 5 v14)) (m 2 v4)) z1))) (m 2 v8)
def rs:=L v15 WS
def rt:=L (a (a (s (s r_0 (k 34)) Wo) v15) v6) v8
def Ak:=L (s (a (a (s (m 5 (a (a r_0 v15) v6)) (m 4 v9)) r_23) r_3) (k 28)) v8
def Al:=L (s r_6 (m 2 v0)) v15
def Am:=L (s (m 5 (s (s r_0 (k 34)) Wo)) (m 40 v4)) (m 3 (a (a v8 (m 8 v9)) (m 4 v5)))
def J2:=L Ww r_8
def J3:=E Wv (k (-128))
def J5:=L VY (m 2 (k 15))
def fF:=E r_8 (k (-128))
def cx:=L (k (-128)) v12
def yy:=L z0 (a (a v3 v14) v0)
def o4:=L (m 2 (a (k 15) z1)) Wd
def J6:=L v14 z0
def An:=L WC v14
def Ao:=L (s v15 v16) (m 2 z0)
def Ap:=L v15 (a z1 (s v15 v16))
def J7:=L v3 (s v15 r_6)
def ru:=L (a (s v15 r_6) z1) v3
def J8:=L (m 4 WC) (s v9 (m 2 v5))
def J9:=L v9 (k 10)
def Ja:=L r_10 v9
def Jb:=L (k 4) (s (m 2 v3) v14)
def Jc:=L v2 (a v3 v14)
def Jd:=L (a r_7 (m 0 r_8)) v13
def Je:=L r_8 r_25
def Jf:=L (a r_7 (m 0 Wj)) v14
def dd:=L r_25 v13
def Aq:=L (s WV v0) v4
def gM:=L (s v10 (k 128)) v7
def bY:=T (a (a (a (a (a (a (a (a Wf (m 1075365550 v6)) (m 27953100 v8)) (m 82737355 v9)) (m (-817905366) v10)) (m 202265692 v11)) (m 54364509 v12)) (m 31596451 v13)) (m 33710932 v14)) z0
def Jg:=L (a r_7 (m 0 r_9)) v14
def Ar:=L (a WV v15) (a v16 v4)
def jI:=L Wk (s (m 2 v3) v16)
def Jh:=L r_9 z0
def eA:=L Wk (s (m 2 v3) v15)
def Ji:=L z0 Wj
def eM:=L r_7 v14
def Jj:=L r_9 (k 128)
def As:=E Wj Ww
def At:=L (a (k 128) v6) v4
def Au:=L v10 v4
def rv:=L (a (a (s (s WZ (k 34)) Wo) v16) v6) v8
def Jk:=L WQ Wj
def Jl:=L v15 v4
def yz:=E v3 (s v4 v16)
def yA:=L (k (-128)) v13
def jK:=L r_25 v14
def rw:=L (m 4 (s (s (a v15 WV) v16) v4)) v17
def Jm:=L v17 (k 128)
def hA:=E v3 (s v4 v15)
def rx:=L (s WT (m 2 WS)) v16
def Jn:=L v16 (k 128)
def yB:=L (m 0 (k 128)) v14
def ry:=L Ww v12
def Jo:=L v17 Ww
def Jp:=L v16 Ww
def Av:=L (k 128) v13
def Aw:=L (m 7 (k 128)) v14
def Jr:=L v17 WQ
def Js:=L v16 WQ
def fG:=E v10 (k 128)
def Jt:=L (m 15 (k 128)) v14
def Ju:=L WQ v13
def Jv:=L (m 4 (k 128)) v12
def Jw:=L (a r_26 (m 2 v17)) v14
def yC:=L Ww v10
def Jx:=L (m 3 v16) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def Jz:=L (s v17 (k 128)) v12
def JA:=L (s v17 Ww) v13
def rz:=L (a r_26 (m 2 v16)) v14
def JB:=L (s v16 (k 128)) v12
def rA:=L (s v16 Ww) v13
def JC:=L v16 (s WT (k 128))
def JD:=E v0 (k 128)
def JE:=L Ww v0
def Ax:=E v7 v10
def yD:=L WT v12
def yE:=L WT v16
def Ay:=E v10 WQ
def Az:=L WV (m 3 v7)
def AA:=L (m 4 (k 128)) v7
def JF:=E VS (m 0 (k 128))
def AB:=E v7 (s (a (m 2 v5) v6) v4)
def AC:=L (k 128) v5
def JG:=E VS (m 1 (k 128))
def fH:=E v15 (s (a WV v16) v4)
def JH:=L (a v4 z1) v15
def rB:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v15) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def JI:=E Wj WQ
def JJ:=E Wj (m 4 (k 128))
def JK:=L WQ v14
def JL:=E r_9 (m 5 (k 128))
def hB:=E v16 (s (a WV v15) v4)
def rC:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v16) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def JM:=L v4 (k 89)
def JN:=L (a (k 89) z1) v4
def AD:=E Wj (m 5 (k 128))
def JO:=L (k 2) v9
def yF:=E Wj (m 6 (k 128))
def yG:=G (m 2 (s (m 3 v4) WV)) (a (m 3 (s v16 v0)) v6)
def JP:=L (s (a (a (s (m 5 (a (a WZ v16) v6)) (m 4 v9)) r_23) r_3) (k 28)) v8
def rD:=L v15 (s r_14 (m 4 v2))
def JQ:=L z0 (s (a (s (m 2 v4) v15) v6) v16)
def AE:=L (s (s (s (s (a (m 5 (a (a WZ v16) v6)) (m 15 v6)) r_44) (k 31)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v15) z1) v6) v16))) (m 2 v8)
def JR:=L v8 (k 373)
def rE:=E r_9 (m 6 (k 128))
def iA:=G (m 2 (s (m 3 v4) WV)) (a (m 3 (s v15 v0)) v6)
def AF:=L (a (k 373) z1) v8
def JS:=L (s Wx (m 20 r_43)) (m 2 v8)
def rF:=L v16 (s r_14 (m 4 v2))
def JT:=L (s Wx (m 20 W6)) (m 2 v8)
def rG:=E v1 z1
def yH:=L WO r_15
def eN:=L v3 z1
def yI:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def JU:=L r_43 z0
def JV:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v8
def JW:=L (m 7 (k 128)) Wj
def JX:=L (m 8 (k 128)) Wj
def JY:=E v10 Ww
def yJ:=L r_26 v14
def JZ:=L (m 4 (k 128)) v10
def bd:=T (a (a (a (a (a (a Wb (m 22096229 v9)) (m 63208986 v10)) (m 165340445 v11)) (m 39842895 v12)) (m 18277291 v13)) (m 27556724 v14)) z0
def dJ:=L (k 64) v11
def rH:=L r_33 v14
def bK:=E VS (k 64)
def eO:=L (a (a VT v15) v6) r_12
def bf:=L r_45 v12
def bB:=L r_34 v13
def bn:=L r_35 v14
def jL:=E v15 z1
def yK:=L (s (m 5 WM) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def M0:=L Ws VS
def M1:=E Wv r_45
def M2:=L VY (m 2 (k 7))
def eP:=E VS r_45
def cE:=L r_45 v13
def o6:=L (m 2 (a (k 7) z1)) Wd
def M3:=L v4 (k 16)
def M4:=L (a (k 16) z1) v4
def M5:=L r_10 v10
def M6:=L (a r_33 (m 0 VS)) v14
def M7:=L VS r_34
def AG:=L (a r_33 (m 0 VS)) v15
def dK:=L r_34 v14
def gN:=L (s v11 (k 64)) v8
def cj:=T (a (a (a (a (a (a (a (a Wb (m 768694958 v6)) (m 22096229 v9)) (m 63208986 v10)) (m (-627548314) v11)) (m 165340445 v12)) (m 39842895 v13)) (m 18277291 v14)) (m 27556724 v15)) z0
def yL:=L VS z0
def fJ:=L r_33 v15
def M8:=L VS (k 64)
def AH:=E VS Ws
def AI:=L (a (k 64) v6) v4
def M9:=L WI VS
def o7:=L v7 v4
def yM:=L r_45 v14
def yN:=L r_34 v15
def Ma:=L v17 (k 64)
def Mb:=L v16 (k 64)
def yO:=L (m 0 (k 64)) v15
def rI:=L Ws v13
def Mc:=L v17 Ws
def Md:=L v16 Ws
def AJ:=L (k 64) v14
def AK:=L (m 7 (k 64)) v15
def Me:=L v17 WI
def Mf:=L v16 WI
def hC:=E v11 (k 64)
def AL:=L (m 15 (k 64)) v15
def AM:=L WI v14
def AN:=L r_28 v13
def Mg:=L (a r_35 (m 2 v17)) v15
def yP:=L Ws v11
def Mh:=L (s v17 (k 64)) v13
def Mi:=L (s v17 Ws) v14
def o8:=L (a r_35 (m 2 v16)) v15
def Mj:=L (s v16 (k 64)) v13
def o9:=L (s v16 Ws) v14
def Mk:=L v16 (s WU (k 64))
def Ml:=E v0 (k 64)
def Mm:=L Ws v0
def yQ:=E v11 WI
def AO:=L r_28 v8
def Mn:=E Wr (m 0 (k 64))
def jN:=L (k 64) v6
def Mo:=E Wr (m 1 (k 64))
def Mp:=E VS WI
def Mq:=E VS r_28
def Mr:=L WI v15
def Ms:=E VS (m 5 (k 64))
def rJ:=E VS (m 6 (k 64))
def yR:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def de:=L (a v0 v1) z1
def AP:=L (k 64) v4
def Mt:=L r_17 (m 2 (k 20))
def rK:=L z0 (s r_29 v16)
def Mu:=L (m 2 (a (k 20) z1)) Wd
def Mv:=L (m 7 (k 64)) VS
def Mw:=L (m 8 (k 64)) VS
def Mx:=E v11 Ws
def yS:=L r_35 v15
def AQ:=L r_28 v11
def AR:=L r_31 v8
def oa:=L r_39 v8
def bP:=L v8 (a z1 WW)
def df:=T (a (a W5 (m 10209092 v12)) (m 10122906 v10)) z0
def e2:=L z0 WW
def AS:=L v4 z0
def AT:=L WC v0
def AU:=L r_5 (m 2 z0)
def AV:=L (m 2 WC) Wd
def rL:=L WC v6
def rM:=L v3 (s v8 (m 2 v7))
def My:=L WC v4
def Mz:=L WW (m 2 z0)
def jO:=L (a (s v8 (m 2 v7)) z1) v3
def AW:=L (a v4 (m 2 v7)) (m 2 v8)
def AX:=L v3 z0
def hD:=L WC v3
def yT:=L WW (m 2 z1)
def iB:=L (m 2 (a z1 z1)) WW
def AY:=L WW v8
def MA:=L (s (s (s (s r_1 r_44) (k 16)) r_27) (m 10 (a (s (s (m 7 v8) (m 12 v7)) (m 4 v4)) (k 3)))) r_46
def AZ:=L (s (s (s (s r_1 r_44) (k 16)) r_27) (m 20 (a (s (s (m 3 v8) (m 5 v7)) (m 2 v4)) z1))) r_46
def MB:=L v8 (k 2)
def MC:=L (a (k 2) z1) v8
def e3:=L (a (a WM v8) v6) v12
def MD:=L (k 64) r_36
def ME:=L r_36 r_45
def fK:=L (k 64) v13
def bC:=T (a (a (a (a W5 (m 923095711 v6)) (m 10209092 v12)) (m 10122906 v10)) (m 6000 v13)) z0
def MF:=G (m 2 (s (m 3 v2) (m 2 v7))) (a (m 3 (s v5 v0)) v4)
def MG:=L (a v1 (m 3 v3)) v5
def MH:=L (k 2) v6
def yU:=L (k 64) v7
def MI:=L (s v2 v4) WN
def MJ:=L (s v6 (m 2 v3)) (m 4 z0)
def iC:=L v4 z1
def yV:=E v6 (s (a (m 2 v8) v7) v4)
def yW:=L (k 64) v8
def B0:=L (m 2 (a VY v6)) (m 64 (k 2))
def MK:=L r_4 WN
def B1:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v6 v0)) v4)
def B2:=L (m 5 v5) (a (a (s (a (m 4 v7) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def gO:=L WP (m 2 (a r_17 v5))
def ML:=L VY WN
def B3:=L v2 (k 42)
def B4:=E v2 (s (a (m 2 v4) v3) v0)
def MM:=L z0 (s (a (s (m 2 v0) v2) v1) v3)
def B5:=L z0 v3
def B6:=L r_5 WN
def MN:=L z0 (s (a (s (m 2 v1) v3) v2) v4)
def MO:=L WP (m 2 (a r_5 v3))
def B7:=L (s v1 v2) WN
def MP:=L v0 (k 42)
def MQ:=L (a v5 v1) (a (a (s (s (a (s (m 2 v3) v6) (m 3 v0)) (m 4 v2)) v1) v7) v0)
def MR:=L (s (a (a (s (m 2 v4) v6) z1) v5) v7) (s (a (m 3 v5) v2) (m 2 v0))
def B8:=L v3 (k 42)
def MS:=L v6 (k 85)
def MT:=L (a (k 85) z1) v5
def MU:=L (k 2) (s (a (m 3 v4) v2) (m 2 v0))
def iD:=E v4 (s (a (m 2 v6) v5) v2)
def MV:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def ob:=L (a v0 v1) v3
def MW:=L WO z0
def iE:=L r_17 WN
def jP:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def rN:=L (k 64) v5
def MX:=E v3 (s (a (m 2 v5) v4) v1)
def B9:=L r_21 v0
def MY:=L (m 2 (a r_5 v3)) (m 64 (k 2))
def ct:=E v13 (k 64)
def bL:=E v7 (s (a (m 2 v13) v8) v4)
def gc:=G (m 2 (s (m 3 v4) (m 2 v13))) (a (m 3 (s v8 v0)) v6)
def iF:=L r_21 v4
def dL:=L WP r_36
def fl:=L (s (a (a (s r_1 WT) r_23) r_3) (k 28)) v12
def MZ:=L VZ (m 4 z1)
def hE:=L Wd WN
def od:=E v10 (k 64)
def oe:=E v6 (s (a WV v7) v3)
def N0:=G (m 2 (s (m 3 v3) WV)) (a (m 3 (s v7 v0)) v5)
def N1:=L r_21 v3
def og:=L (a v0 v1) v5
def oh:=L WP (m 2 (a r_17 v6))
def jQ:=L (s (a (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v7) v5)) (m 4 v8)) (m 10 v4)) r_3) (k 28)) v9
def N2:=L (s v3 v5) WN
def N3:=L v8 (k 99)
def N4:=L v9 (k 15)
def yY:=E v5 (s (a (m 2 v7) v6) v3)
def rO:=E v7 (k 64)
def iG:=L (a v0 v1) v4
def yZ:=L v2 (k 52)
def gP:=L (a (k 52) z1) v3
def N5:=L v10 (k 99)
def N6:=L VZ (m 4 (k 25))
def N7:=L (m 4 r_22) VZ
def N8:=L (a v0 (m 3 v1)) v2
def Ba:=L (k 2) v3
def Na:=L (s v3 (m 2 v1)) (m 4 z0)
def Nb:=L (m 4 WC) Wi
def Nc:=L v1 (k 3)
def Nd:=L v10 (k 3)
def rP:=L v8 z1
def Bb:=L (s (s (s Wh (k 31)) r_27) (m 20 (s W4 v8))) r_46
def Ne:=L r_21 v2
def Nf:=L (m 2 (a r_17 v5)) (m 64 (k 2))
def Ng:=L (s (a (a r_32 z1) v4) v6) r_16
def Nh:=L (s (s (s Wh (k 31)) r_27) (m 20 W6)) r_46
def Ni:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def Nj:=E v4 (k 64)
def Nk:=L (s (a (a (s (m 2 v0) v2) z1) v1) v3) z0
def Nl:=L (k 2) v5
def Nm:=L r_15 WO
def Nn:=E v5 Ws
def No:=E v5 WI
def Np:=L r_28 v5
def Nq:=L (a v6 v1) (a (a Wy v8) v0)
def iH:=L r_36 (m 64 (k 2))
def z2:=L Wd (m 2 (k 25))
def oi:=L (m 2 r_22) Wd
def Bc:=L v3 (k 38)
def Bd:=L (a (k 38) z1) v3
def Nr:=L v0 (a z1 r_5)
def Ns:=L (k 2) v7
def Nt:=L (m 2 r_22) r_4
def Nu:=L v4 (k 52)
def Nv:=L (a (k 52) z1) v4
def Nw:=L Wd (m 2 (k 26))
def Nx:=L (m 2 (a (k 26) z1)) Wd
def Ny:=L (s W4 v8) W6
def rS:=E v5 (s (a (m 2 v8) v6) v3)
def rT:=E v8 (k 64)
def Nz:=G (m 2 (s (m 3 v3) (m 2 v8))) (a (m 3 (s v6 v0)) v4)
def rU:=L (m 2 r_11) VY
def NA:=L (s v6 v7) (m 2 z1)
def Be:=L v2 (k 53)
def NB:=L v6 (a z1 (s v6 v7))
def rV:=L (a (k 53) z1) v3
def ND:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v4 v0)) v3)
def NE:=L (m 2 (a z1 z1)) r_4
def rW:=L (m 2 r_11) r_17
def NF:=L r_4 v4
def Bf:=L v2 (k 44)
def oj:=L (a (k 44) z1) v4
def fm:=L (m 5 v7) (a (a (s (a (m 4 v13) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def NG:=L VZ (m 4 (k 22))
def jR:=L Wd (m 2 (k 22))
def Bg:=L (a (a (s (s r_2 (k 34)) Wo) v6) v4) v7
def NI:=L v6 (k 4)
def NJ:=L v7 (k 23)
def z3:=L (a (a (s (s (s (m 8 v2) (m 4 v6)) (k 34)) Wo) v7) v5) v9
def NK:=L (m 2 r_11) (s v3 v5)
def rX:=L (m 5 v6) (a (a (s (a WT (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def NL:=L v8 (k 96)
def Bh:=L v9 (k 13)
def z4:=L (a (k 4) z1) v7
def NM:=L (a (k 96) z1) v8
def Bi:=L (s v8 (m 2 v4)) (m 4 (k 24))
def Bj:=L (m 5 v5) (a (a (s (a (m 4 v8) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def NN:=L v7 (k 10)
def iI:=E v6 (k 64)
def z5:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def z6:=L (a (k 4) z1) v8
def z7:=L (m 4 (a (k 24) z1)) VZ
def NO:=L v12 (k 13)
def z8:=L v7 (k 88)
def NP:=E v5 (k 64)
def NQ:=L (a (k 88) z1) v4
def NR:=L (m 5 v4) (a (a (s (a (m 4 v5) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def NS:=L r_17 (m 2 (k 22))
def Bk:=L (s v3 v5) (m 2 (k 22))
def NT:=L (s v8 (m 2 v4)) (m 4 (k 23))
def Bl:=L v9 (k 23)
def NU:=L (m 4 (a (k 23) z1)) Wi
def NV:=L v1 (k 95)
def NW:=L (a (k 4) z1) v4
def NX:=E v5 (s (a (m 2 v9) v6) v2)
def NY:=E v9 (k 64)
def NZ:=L (a (a (s (s (s (m 8 v1) (m 4 v5)) (k 34)) Wo) v6) v4) v8
def U0:=L (a (k 44) z1) v2
def U1:=L (a (k 52) z1) v1
def U2:=L (m 5 v5) (a (a (s (a (m 4 v9) (m 4 v2)) (m 2 v4)) (m 5 v0)) (k 2))
def U3:=L (s (a (a (s (m 5 (a (a (s (m 8 v1) (m 4 v5)) v6) v4)) (m 4 v7)) (m 10 v3)) r_3) (k 28)) v8
def U4:=L (s v2 v4) (m 2 (k 22))
def U5:=L (s v7 (m 2 v3)) (m 4 (k 24))
def U6:=L v8 (k 17)
def U7:=L (a (k 17) z1) v12
def U8:=L (a (k 95) z1) v10
def Bm:=L (s v13 (k 64)) v11
def Bn:=L (a (k 44) z1) v3
def U9:=L (a (k 52) z1) v2
def Ua:=L v6 (k 88)
def Ub:=L (a (k 13) z1) v12
def Uc:=L (a (k 15) z1) v12
def Ud:=L (a (k 95) z1) v0
def Ue:=L VZ (m 4 (k 23))
def Uf:=L (a (k 23) z1) v12
def Ug:=L (m 4 (a (k 23) z1)) VZ
def Uh:=L (m 4 (a (k 22) z1)) Wi
def Bo:=L (m 2 (a (k 22) z1)) Wd
def Bp:=L v12 (k 47)
def Ui:=L v8 (k 6)
def Uj:=L (a (k 6) z1) v7
def Uk:=L v8 (k 83)
def Ul:=L v9 (k 47)
def Um:=L (m 2 (a (k 22) z1)) VY
def Un:=L v12 (k 45)
def Uo:=L (a (k 83) z1) v10
def Up:=L z0 (s r_29 v8)
def Bq:=L (m 2 r_11) Wd
def Br:=L W6 (s W4 v8)
def rZ:=L (k 2) r_15
def Uq:=L (s (s (s Wh (k 21)) r_27) (m 20 (s W4 v8))) r_46
def jS:=L (s (s (s Wh (k 21)) r_27) (m 20 W6)) r_46
def Ur:=L v3 (k 54)
def Bs:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def Bt:=L (a (k 54) z1) v3
def Us:=L Wd (m 2 (k 24))
def Ut:=L (m 2 (a (k 24) z1)) Wd
def Uu:=L WW (m 2 (k 6))
def z9:=E v4 (s (a (m 2 v7) v5) v2)
def Uv:=L (m 2 (a (k 6) z1)) (s v5 v6)
def za:=L (m 5 v4) (a (a (s (a (m 4 v7) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def Uw:=L (s v5 v6) v5
def Ux:=L v2 (k 50)
def Uy:=L (a (k 50) z1) v4
def Uz:=L (m 2 (a (k 6) z1)) WW
def UA:=L v8 (k 14)
def UB:=L (a (k 14) z1) v6
def UC:=L (k 2) r_16
def UD:=L v2 (k 54)
def UE:=L (a (k 54) z1) v2
def UF:=L (s (s (s (s (a (m 5 (a (a r_2 v6) v4)) (m 15 v4)) r_44) (k 21)) (m 15 v6)) (m 20 r_16)) (m 2 v7)
def UG:=L VY (m 2 (k 25))
def UH:=L v7 (k 74)
def UI:=L (a (k 14) z1) v8
def UJ:=L (a (k 74) z1) v12
def UK:=L WW (m 2 (k 8))
def UL:=L (m 2 (a (k 8) z1)) WW
def UM:=L v7 (k 93)
def UN:=L (a (k 93) z1) v4
def Bu:=L (m 5 v4) (a (a (s (a (m 4 v6) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def UO:=L v5 (k 18)
def Bv:=L (a (a (s (s (s (m 8 v1) (m 4 v4)) (k 34)) Wo) v5) v3) v6
def zb:=L (a (k 18) z1) v5
def zc:=L WP (m 2 (a (s v1 v2) v4))
def UP:=L v6 (k 52)
def UQ:=L v6 (k 54)
def UR:=L v1 (k 55)
def US:=L (a (k 18) z1) v8
def UT:=L (a (k 55) z1) v3
def UU:=L (s (s (a r_1 (m 35 v6)) (k 25)) (m 21 v0)) v12
def UV:=E v11 v13
def UW:=E v13 Ws
def UX:=E v13 WI
def UY:=L (m 2 v13) (m 3 v11)
def ca:=T (a (a (a (a (a (a Wa (m 25524905 v9)) (m 37608918 v10)) (m 100 v11)) (m 29357377 v12)) (m 25780519 v13)) (m 42634210 v14)) z0
def bG:=L (k 32) v11
def jT:=L (m 0 (k 32)) v14
def b9:=E VS (k 32)
def cg:=L (k (-32)) v12
def ba:=L WJ v13
def bZ:=L r_37 v14
def UZ:=E Wv (k 32)
def V0:=L (a (a r_2 v6) v4) r_12
def V1:=L (a v3 (m 2 v5)) (m 2 v6)
def oo:=L r_38 v14
def t0:=L Wq VS
def Bw:=E VS (k (-32))
def bH:=L (k (-32)) v13
def ce:=L WJ v14
def V2:=L (a r_38 (m 1 VS)) v14
def V3:=L VS WJ
def Bx:=L (a r_38 (m 1 VS)) v15
def dg:=L (s v11 (k 32)) v8
def bk:=T (a (a (a (a (a (a (a (a Wa (m 5000 v6)) (m 25524905 v9)) (m 37608918 v10)) (m (-450570322) v11)) (m 100 v12)) (m 29357377 v13)) (m 25780519 v14)) (m 42634210 v15)) z0
def cX:=L r_38 v15
def By:=L VS (k 32)
def iK:=E VS Wq
def Bz:=L Wz VS
def gQ:=L (k (-32)) v14
def BA:=L (m (-4) (k 32)) v15
def V4:=L v17 (k 32)
def BB:=L v16 (k 32)
def BC:=L (m 1 (k 32)) v15
def t1:=L Wq v13
def V5:=L v17 Wq
def BD:=L v16 Wq
def BE:=L (k 32) v14
def ze:=L (m 6 (k 32)) v15
def V6:=L v17 Wz
def BF:=L v16 Wz
def bw:=E v11 (k 32)
def V7:=L Wz v14
def V8:=L (m 4 (k 32)) v13
def V9:=L (a WJ (m 2 v17)) v15
def op:=L Wq v11
def Va:=L (s v17 (k 32)) v13
def Vb:=L (s v17 Wq) v14
def Vc:=L (a WJ (m 2 v16)) v15
def Vd:=L (s v16 (k 32)) v13
def Ve:=L (s v16 Wq) v14
def Vf:=E Wr (m 0 (k 32))
def zf:=L (k 32) v6
def Vg:=E Wr (m 1 (k 32))
def t3:=E VS Wz
def BG:=L r_37 v15
def BH:=L Wd (m 2 (k 14))
def BI:=L (m 2 (a (k 14) z1)) Wd
def gf:=E VS (m 4 (k 32))
def gg:=L WJ v15
def BJ:=L v4 (k 25)
def zg:=L r_22 v4
def Vi:=L v16 z0
def Vj:=L v3 (k 19)
def Vk:=L WC v16
def Vl:=L (a (k 19) z1) v3
def zh:=E WR (m 5 (k 32))
def t4:=L (k 32) v7
def Vn:=L r_4 (m 2 (k 10))
def Vo:=L (m 2 r_10) r_4
def Vp:=L v4 (k 22)
def gR:=E VS (m 5 (k 32))
def zi:=L (a (k 22) z1) v4
def gh:=L (m 0 (k 32)) v15
def t5:=L Wd (m 2 (k 11))
def oq:=L (m 2 (a (k 11) z1)) Wd
def Vq:=L v7 (k 42)
def zj:=L v3 (k 21)
def BK:=L r_11 v3
def Vr:=L r_21 v7
def BL:=L (k 3) v8
def Vs:=E (m 4 (a r_5 v2)) (m 5 (k 32))
def Vt:=E v2 (s (a (m 2 v3) v4) v1)
def BM:=L r_11 v0
def Vu:=L (k 3) v4
def Vv:=L (k 32) v3
def Vw:=L v1 (k 24)
def Vx:=L (a (k 24) z1) v4
def t6:=E VS (m 6 (k 32))
def cF:=L (m 7 (k 32)) VS
def t7:=L Wd (m 2 (k 10))
def eS:=L (m 2 r_10) Wd
def os:=L VZ (m 4 (k 26))
def t8:=L v3 (k 34)
def ot:=E VS (m 7 (k 32))
def ou:=L (a (k 34) z1) v3
def Vy:=L VZ (m 4 (k 27))
def Vz:=L (m 4 (a (k 27) z1)) Wi
def VA:=L v1 (k 110)
def VB:=L (a (k 110) z1) v1
def VC:=L Wi (m 4 (k 27))
def VD:=L (m 4 (a (k 27) z1)) VZ
def VE:=L (m 4 (a (k 26) z1)) VZ
def VF:=L v9 (k 239)
def VG:=L (a (k 239) z1) v9
def ov:=L (m 8 (k 32)) VS
def BN:=E v11 Wq
def jU:=E v11 Wz
def BO:=L VS (m 15 (k 32))
def BP:=L (m 17 (k 32)) VS
def BQ:=L (m 4 (k 32)) v8
def bM:=T (a (a (a (a (a W8 (m 25589192 v9)) (m 36738154 v10)) (m 100 v11)) (m 37028755 v12)) (m 29727907 v13)) z0
def dE:=L (a (a VT v14) v6) r_12
def bQ:=L WJ v12
def ch:=L (m (-4) (k 32)) v13
def iL:=L v14 (m 2 v4)
def zl:=L (m (-8) (k 32)) v13
def VH:=L (m (-12) (k 32)) v13
def VI:=L (m 3 VS) v13
def VJ:=L VS (k (-32))
def BS:=L (a (m (-12) (k 32)) (m 3 VS)) v14
def bt:=T (a (a (a (a (a (a (a W8 (m 1272423880 v6)) (m 25589192 v9)) (m 36738154 v10)) (m (-378631432) v11)) (m 100 v12)) (m 37028755 v13)) (m 29727907 v14)) z0
def VK:=L (a WD v15) (a v7 v4)
def t9:=L (a (k 32) v6) v4
def iM:=L (m (-12) (k 32)) v14
def VL:=L (s (m 3 VS) (m 15 (k 32))) v14
def VM:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def VN:=L (m (-4) (k 32)) v14
def VO:=L (m 5 (k 32)) VS
def BT:=L (m (-5) (k 32)) v14
def VP:=L v15 (k 32)
def BU:=L Wq v14
def VQ:=L v15 Wq
def BV:=L (k 32) v13
def zm:=L (m 9 (k 32)) v14
def VR:=L v15 Wz
def BX:=L Wz v13
def BY:=L (a r_37 (m 3 v16)) v14
def BZ:=L (s v16 Wq) v13
def D0:=L (a r_37 (m 3 v15)) v14
def D1:=L (s v15 Wq) v13
def D2:=L (m (-9) (k 32)) v14
def D3:=E Wr Wz
def D4:=L v4 (k 28)
def D5:=L (a (k 28) z1) v4
def D6:=E WR Wz
def D8:=L r_4 (m 2 (k 14))
def D9:=L r_22 v0
def Da:=L r_5 (m 2 (k 12))
def zx:=L v1 z1
def zy:=L (m 2 (a (k 12) z1)) Wd
def Db:=L v15 z0
def Dc:=L WC v15
def eJ:=L (m (-8) (k 32)) v14
def Dd:=L VZ (m 4 (k 30))
def De:=L (m 4 (a (k 30) z1)) VZ
def Df:=L VZ (m 4 (k 28))
def Dg:=L (m 4 (a (k 28) z1)) Wi
def Dh:=L v1 (k 116)
def Di:=L (k 3) v5
def zz:=L (k 32) v4
def Dj:=L (m 2 r_10) r_17
def Dk:=L v2 (k 22)
def Dl:=L (a (k 116) z1) v10
def Dm:=E v5 (s (a (m 2 v7) v8) v3)
def Dn:=E v7 (k 32)
def Do:=L z0 (s (a r_32 v4) v8)
def Dp:=L (m 7 (k 32)) Wv
def Dq:=L (s (s (s (s (a (m 5 (a (a r_2 v8) v4)) (m 15 v4)) r_44) (k 31)) r_27) (m 20 (s (a (a r_32 z1) v4) v8))) (m 2 v6)
def Dr:=L VY (m 2 (k 10))
def Ds:=L v6 (k 213)
def Dt:=L (a (k 213) z1) v9
def zB:=L z0 (s r_29 v15)
def Du:=L v2 (k 21)
def Dv:=L r_5 (m 2 (k 10))
def Dw:=E VS (m 16 (k 32))
def b2:Int:=200
def br:Int:=600
def bu:Int:=100
def bI:Int:=300
def bR:Int:=126385804
def bS:Int:=134843728
def bT:Int:=1622353696
def bU:Int:=217458036
def bV:Int:=809062768
def ci:Int:=1681256240
def cm:Int:=110226896
def cn:Int:=1341281628
def co:Int:=159371580
def cp:Int:=661361780
def cq:Int:=73109164
def cu:=-1051842433
def cD:Int:=1766453498
def cG:Int:=116706682
def cH:Int:=1353770032
def cI:Int:=17576608
def cJ:Int:=2076644696
def cK:Int:=231197568
def cL:Int:=27390172
def cM:Int:=47835894
def cN:Int:=75209448
def cP:Int:=28272478
def cQ:Int:=10865626
def cR:Int:=1435504078
def cS:Int:=22096229
def cT:Int:=469105152
def cU:Int:=921260411
def cY:Int:=1000
def cZ:Int:=1024485468
def d5:Int:=400
def d6:Int:=44192458
def d7:Int:=4798752
def dh:Int:=111086265
def di:Int:=120244084
def dj:Int:=128290884
def dk:Int:=187961480
def dl:Int:=21977982
def dm:Int:=69742890
def dn:Int:=89183721
def dt:Int:=1200
def du:Int:=1352458630
def dv:Int:=23247630
def dw:Int:=29843316
def dx:Int:=3000
def dy:Int:=32596878
def dz:Int:=42763628
def dA:Int:=55906200
def dB:Int:=7325994
def dF:Int:=1155441636
def dG:Int:=312974250
def dH:Int:=431365176
def dI:Int:=660187332
def dO:=-822609843
def dP:Int:=14136239
def dQ:Int:=143788392
def dR:Int:=16121908
def dS:Int:=236089847
def dT:Int:=25524905
def dU:Int:=51561038
def dV:Int:=58714754
def dW:Int:=60122042
def dX:Int:=85268420
def e4:Int:=10988991
def e5:Int:=1099622686
def e6:Int:=13695086
def e7:Int:=154683114
def e8:Int:=176144262
def e9:Int:=20418184
def ea:Int:=207769018
def eb:Int:=225628344
def ec:Int:=23917947
def ed:Int:=2427188304
def ee:Int:=255805260
def ef:Int:=28534339
def eg:Int:=29727907
def eh:Int:=34871445
def ei:Int:=360732252
def ej:Int:=37028755
def ek:Int:=379157412
def el:Int:=404531184
def em:Int:=4061310096
def en:Int:=42030433
def eo:Int:=4867061088
def ep:Int:=52729824
def er:Int:=58353341
def es:Int:=64145442
def et:Int:=652374108
def eu:Int:=693592704
def ev:Int:=837199545
def eD:Int:=234552576
def eE:Int:=3532906996
def eF:Int:=56544956
def eG:Int:=673351456
def eH:Int:=85724251
def eI:Int:=938922750
def eU:Int:=10209092
def eV:Int:=2414782996
def eW:Int:=3073456404
def eX:Int:=4200
def eY:Int:=88384916
def f2:Int:=110214462
def f3:Int:=2399376
def f4:Int:=252835944
def f5:Int:=25589192
def f6:Int:=274628764
def f7:Int:=335437200
def f8:Int:=441924580
def f9:Int:=565449560
def fa:Int:=623307054
def fb:Int:=65193756
def fc:Int:=883999082
def fo:Int:=1053911480
def fp:Int:=11623815
def fq:Int:=126028102
def fr:Int:=127945960
def fs:Int:=21381814
def ft:Int:=330949420
def fu:Int:=3662997
def fv:Int:=48689112
def fw:Int:=570686780
def fx:Int:=76767576
def fy:Int:=85603017
def fL:=-128783745
def fM:Int:=108656260
def fN:Int:=111812400
def fO:Int:=143507682
def fP:Int:=153149430
def fQ:Int:=180366126
def fR:Int:=217589178
def fS:Int:=237890610
def fT:Int:=257172753
def fU:Int:=282724780
def fV:Int:=33735491
def fW:Int:=350120046
def fX:Int:=526955740
def fY:Int:=63208986
def fZ:Int:=82170516
def g0:Int:=834906600
def g1:Int:=91084377
def g2:Int:=932284824
def g3:Int:=992848260
def gj:=-38116174
def gk:Int:=1155987840
def gl:Int:=127837386
def gm:Int:=165340445
def gn:Int:=167718600
def go:Int:=18277291
def gp:Int:=1870270692
def gq:Int:=2040720540
def gr:Int:=27556724
def gs:Int:=285370634
def gu:Int:=310761608
def gv:Int:=3306808900
def gw:Int:=365545820
def gx:Int:=376047240
def gy:Int:=39842895
def gz:Int:=51049810
def gA:Int:=551134480
def gB:Int:=6706408140
def gC:Int:=6768850160
def gD:Int:=796857900
def gE:Int:=87883040
def gF:Int:=890921312
def gG:Int:=97378224
def gS:Int:=13182456
def gT:Int:=136950860
def gU:Int:=1407315456
def gV:Int:=14921658
def gW:Int:=173398176
def gX:Int:=1984085340
def gY:Int:=2020054368
def gZ:Int:=219327492
def h0:Int:=225653508
def h1:Int:=2345525760
def h2:Int:=239179470
def h3:Int:=287576784
def h4:Int:=3089245732
def h5:Int:=330680688
def h6:Int:=336675728
def h7:Int:=380749055
def h8:Int:=4023844884
def h9:Int:=478114740
def ha:Int:=5432813
def hb:Int:=56407086
def hc:Int:=57068678
def hd:Int:=583533410
def he:Int:=59455814
def hf:Int:=625948500
def hg:Int:=74057510
def hh:Int:=883226749
def hi:Int:=883849160
def hj:Int:=93980740
def hF:=-251634205
def hG:=-486247929
def hH:=-492780433
def hI:=-9616525714
def hJ:Int:=103122076
def hK:Int:=114137356
def hL:Int:=11534408088
def hM:Int:=116238150
def hN:Int:=117429508
def hO:Int:=1248572094
def hP:Int:=1254246732
def hQ:Int:=125950759
def hR:Int:=12794596
def hS:Int:=1511579428
def hT:Int:=1555207710
def hU:Int:=157437527
def hV:Int:=164341032
def hW:Int:=170536840
def hX:Int:=171448502
def hY:Int:=1767998164
def hZ:Int:=1962661260
def i0:Int:=1980561996
def i1:Int:=213818140
def i2:Int:=252047204
def i3:Int:=252056204
def i4:Int:=255249050
def i5:Int:=2704917260
def i6:Int:=2814630912
def i7:Int:=287015364
def i8:Int:=330093666
def i9:Int:=3600418542
def ia:Int:=36629970
def ib:Int:=387615046
def ic:Int:=393210415
def ie:Int:=424085571
def ig:Int:=451737904
def ih:Int:=492780433
def ii:Int:=514652168
def ij:Int:=529156463
def ik:Int:=601220420
def il:Int:=6039112464
def im:Int:=654220420
def io:Int:=700240092
def ip:Int:=75217836
def iq:Int:=863465091
def ir:Int:=9991405620
def iN:Int:=101132796
def iO:Int:=1034375276
def iP:Int:=1141373560
def iQ:Int:=1216765272
def iR:Int:=1355213712
def iS:Int:=1543956504
def iT:Int:=1571230340
def iU:Int:=163093527
def iV:Int:=1724347928
def iW:Int:=172656139
def iX:Int:=1842675486
def iY:Int:=21731252
def iZ:Int:=217312520
def j0:Int:=309366228
def j1:Int:=314875054
def j2:Int:=330680890
def j3:Int:=345312278
def j4:Int:=352288524
def j5:Int:=36554582
def j6:Int:=3757560009
def j7:Int:=3961123992
def j8:Int:=401090037
def j9:Int:=402255207
def ja:Int:=415538036
def jb:Int:=4162956588
def jc:Int:=4216262368
def jd:Int:=4606302055
def je:Int:=511610520
def jf:Int:=539348969
def jg:Int:=55113448
def jh:Int:=559062000
def ji:Int:=606797076
def jj:Int:=6229934088
def jk:Int:=670640814
def jl:Int:=6762293150
def jm:Int:=764203839
def jn:Int:=76574715
def jo:Int:=79685790
def jp:Int:=83859300
def jq:Int:=84060866
def jr:Int:=84817434
def js:Int:=857267422
def jt:Int:=901876896
def ju:Int:=94789353
def jV:=-227358446
def jW:=-2505040006
def jX:=-4113049215
def jY:=-47876838
def jZ:Int:=1015327524
def l0:Int:=102099620
def l1:Int:=1038322348
def l2:Int:=10383223480
def l3:Int:=107059329
def l4:Int:=1098515056
def l5:Int:=1180449235
def l6:Int:=1228450324
def l7:Int:=1252520003
def l8:Int:=1305535068
def l9:Int:=1587469389
def la:Int:=1647772584
def lb:Int:=1669813200
def lc:Int:=183036791
def ld:Int:=1971121732
def lf:Int:=2116625852
def lg:Int:=2395258268
def lh:Int:=25483888
def li:Int:=2691833744
def lj:Int:=2746287640
def lk:Int:=278302200
def ll:Int:=3061080810
def lm:Int:=30627276
def ln:Int:=321007497
def lo:Int:=325968780
def lp:Int:=335320407
def lq:Int:=3372084603
def lr:Int:=3609810333
def ls:Int:=373502019
def lu:Int:=409967091
def lv:Int:=471369102
def lw:Int:=4854140721
def lx:Int:=511349544
def ly:Int:=51178384
def lz:Int:=5122427340
def lA:Int:=5610812076
def lB:Int:=563884440
def lC:Int:=57981847
def lD:Int:=6122161620
def lE:Int:=627457840
def lF:Int:=652767534
def lG:Int:=708269541
def lH:Int:=713671830
def lI:Int:=718941960
def lJ:Int:=7662427572
def lK:Int:=8060954
def lL:Int:=811176848
def lM:Int:=823886292
def lN:Int:=862173964
def ow:=-10236690397
def ox:=-2116625852
def oy:=-45243604
def oz:=-4935659058
def oA:Int:=10191347452
def oB:Int:=10203602700
def oC:Int:=1082781798
def oD:Int:=108729018
def oE:Int:=1087945890
def oF:Int:=11066070540
def oG:Int:=112826754
def oH:Int:=113089912
def oI:Int:=11996880
def oJ:Int:=12253884554
def oK:Int:=1233009834
def oL:Int:=12459868176
def oM:Int:=12741944
def oN:Int:=127902630
def oO:Int:=1296658996
def oP:Int:=1310360130
def oQ:Int:=142671695
def oR:Int:=148639535
def oS:Int:=1572841660
def oT:Int:=1590416278
def oU:Int:=16139247928
def oV:Int:=16229704
def oW:Int:=1692212540
def oX:Int:=170449848
def oY:Int:=171206034
def oZ:Int:=1750600230
def q0:Int:=1790636820
def q1:Int:=185143775
def q2:Int:=194847835
def q3:Int:=2090411220
def q4:Int:=2107822960
def q5:Int:=213062310
def q6:Int:=21970760
def q7:Int:=224742933
def q8:Int:=233413364
def q9:Int:=2511598635
def qa:Int:=2672763936
def qb:Int:=2710427424
def qc:Int:=2763781233
def qd:Int:=27953100
def qe:Int:=288996960
def qf:Int:=306298860
def qg:Int:=3087913008
def qh:Int:=3107616080
def qi:Int:=3161734440
def qj:Int:=3298868058
def qk:Int:=3300936660
def ql:Int:=3396366660
def qm:Int:=342412068
def qn:Int:=36738154
def qo:Int:=372708000
def qp:Int:=37904270
def qq:Int:=3831213786
def qr:Int:=3968170680
def qs:Int:=404531384
def qt:Int:=4057375890
def qu:Int:=4081441080
def qv:Int:=410852580
def qw:Int:=4185997725
def qx:Int:=424087170
def qy:Int:=4363149378
def qz:Int:=438654984
def qA:Int:=44723429
def qB:Int:=451307016
def qC:Int:=4530224166
def qD:Int:=469461375
def qE:Int:=48365724
def qF:Int:=503803036
def qG:Int:=5339994829
def qH:Int:=536023005
def qI:Int:=537373032
def qJ:Int:=54780344
def qK:Int:=5492575280
def qL:Int:=621523216
def qM:Int:=63192902
def qN:Int:=6572459250
def qO:Int:=661361376
def qP:Int:=662886870
def qQ:Int:=673396329
def qR:Int:=67421864
def qS:Int:=70238326
def qT:Int:=7036577280
def qU:Int:=711621702
def qV:Int:=717538410
def qW:Int:=747004038
def qX:Int:=767675760
def qY:Int:=77341557
def qZ:Int:=8047689768
def r0:Int:=82737355
def r1:Int:=88072131
def r2:Int:=89529948
def r3:Int:=89816400
def r4:Int:=9317700
def r5:Int:=9351353460
def r6:Int:=938210304
def r7:Int:=94011810
def r8:Int:=9486495984
def r9:Int:=956229480
def ra:Int:=95671788
def ta:=-2467829529
def tb:=-682075338
def tc:=-9048708273
def td:=-95753676
def te:=-985560866
def tf:Int:=10460445392
def tg:Int:=1087290180
def th:Int:=109889910
def ti:Int:=1102144620
def tj:Int:=1125635624
def tk:Int:=113560846
def tl:Int:=1167066820
def tm:Int:=1191916445
def tn:Int:=12095849546
def tp:Int:=1212495856
def tq:Int:=1213594152
def tr:Int:=1251897000
def ts:Int:=126417972
def tt:Int:=1320374664
def tu:Int:=132577374
def tv:Int:=1325773740
def tw:Int:=1353842320
def tx:Int:=13794783424
def ty:Int:=139485780
def tz:Int:=141366857
def tA:Int:=1422432855
def tB:Int:=14754097908
def tC:Int:=14877044930
def tD:Int:=149094909
def tE:Int:=150435672
def tF:Int:=1536323494
def tG:Int:=156487125
def tH:Int:=1564871250
def tI:Int:=1580867220
def tJ:Int:=16154926451
def tK:Int:=16189879584
def tL:Int:=162984390
def tM:Int:=1700600450
def tN:Int:=1702480109
def tO:Int:=171053634
def tP:Int:=1752066856
def tQ:Int:=1753087380
def tR:Int:=178367442
def tS:Int:=1803661260
def tT:Int:=1803753792
def tU:Int:=1821068100
def tV:Int:=1835171117
def tW:Int:=183690770
def tX:Int:=186354000
def tY:Int:=1877845500
def tZ:Int:=189578706
def w0:Int:=1906715550
def w1:Int:=1930425544
def w2:Int:=202265592
def w3:Int:=204075961
def w4:Int:=204199240
def w5:Int:=206244152
def w6:Int:=2064081365
def w7:Int:=21044672520
def w8:Int:=2157395876
def w9:Int:=222172530
def wa:Int:=2240084729
def wb:Int:=2251241248
def wc:Int:=2263792372
def wd:Int:=22843091656
def wf:Int:=231015613
def wg:Int:=2347306875
def wh:Int:=234859016
def wi:Int:=2505040006
def wj:Int:=255891920
def wk:Int:=2561408039
def wl:Int:=256581768
def wm:Int:=2573960586
def wn:Int:=257962808
def wo:Int:=258659928
def wp:Int:=260792506
def wq:Int:=2634778700
def wr:Int:=265154748
def ws:Int:=2698313264
def wt:Int:=273253131
def wu:Int:=273901720
def wv:Int:=2881324269
def ww:Int:=2890124920
def wx:Int:=293365608
def wy:Int:=3058734713
def wz:Int:=3116922852
def wA:Int:=325370496
def wB:Int:=326187054
def wC:Int:=3271102100
def wD:Int:=3366757280
def wE:Int:=339302163
def wF:Int:=3393021630
def wG:Int:=341073680
def wH:Int:=3461953732
def wI:Int:=3464983185
def wJ:Int:=348714450
def wK:Int:=366105323
def wL:Int:=381343110
def wM:Int:=382180151
def wN:Int:=382873575
def wO:Int:=396828881
def wP:Int:=4008998636
def wQ:Int:=4022552070
def wR:Int:=4040108736
def wS:Int:=4045313840
def wT:Int:=422662335
def wU:Int:=4306512234
def wV:Int:=4313651760
def wW:Int:=440360655
def wX:Int:=4510299902
def wY:Int:=455421885
def wZ:Int:=4691051520
def x0:Int:=469368724
def x1:Int:=4735923244
def x2:Int:=478358940
def x3:Int:=486891120
def x4:Int:=497326674
def x5:Int:=504094408
def x6:Int:=5043768720
def x7:Int:=5171876380
def x8:Int:=524517329
def x9:Int:=5269557400
def xa:Int:=5299360494
def xb:Int:=5347488106
def xc:Int:=534861092
def xd:Int:=5463204300
def xe:Int:=546506262
def xf:Int:=5498113430
def xg:Int:=564133770
def xh:Int:=5707412680
def xi:Int:=596474916
def xj:Int:=5964749160
def xk:Int:=6206251656
def xl:Int:=631929020
def xm:Int:=634833756
def xn:Int:=639513150
def xo:Int:=641454420
def xp:Int:=6597736116
def xq:Int:=6601873320
def xr:Int:=670425345
def xs:Int:=673348456
def xt:Int:=674218640
def xu:Int:=676132775
def xv:Int:=676229315
def xw:Int:=692996637
def xx:Int:=7182361448
def xy:Int:=7185774804
def xz:Int:=721464504
def xA:Int:=7274979580
def xB:Int:=755704554
def xC:Int:=7557897140
def xD:Int:=7618005072
def xE:Int:=765747150
def xF:Int:=768161747
def xG:Int:=804200804
def xH:Int:=806776627
def xI:Int:=8075501232
def xJ:Int:=8111768480
def xK:Int:=8114751780
def xL:Int:=8162143551
def xM:Int:=8406281200
def xN:Int:=862730352
def xO:Int:=8749188938
def xP:Int:=880096824
def xQ:Int:=891837210
def xR:Int:=903475808
def xS:Int:=9069476568
def xT:Int:=9212604110
def xU:Int:=9537664756
def xV:Int:=960441423
def xW:Int:=985560866
def zn:=-10518424330
def zo:=-11570266763
def zp:=-12559714950
def zq:=-1463781684
def zr:=-14820065286
def zs:=-2513968544
def zt:=-3835124346
def zu:=-5259212165
def zv:=-6472187628
def zw:=-9626160888
@[reducible] def c0:List FQ.C:=[p [zU,fD] [1,1],p [DN,DO] [1,1],p [JD,JE] [1,1],p [Ml,Mm] [1,1],p [Ud,fD] [1,1]]
@[reducible] def c1:List FQ.C:=[p [Vh,Vm,fD] [1,1,2],p [BW,D7,xX] [1,1,2],p [zD,Dx,Dy] [2,1,1],p [Dz,DA,xX] [1,1,2],p [Ij,Ik,xX] [1,1,2],p [AT,AU,cO] [1,1,1],p [h,Nb,Nc] [2,1,1],p [zU,AU,Nr] [1,1,1],p [h,NU,NV] [2,1,1],p [h,Uh,cO] [2,1,1],p [h,Vz,VA] [2,1,1],p [VB,VC,fD] [1,1,2],p [D9,Da,zx] [1,1,1],p [zD,Dg,Dh] [2,1,1],p [BM,Dv,zx] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [Jq,Jy] [1,1],p [IV,IX] [1,1],p [AT,Bs,cO,lR] [2,1,1,3],p [h,Bs,cO,B] [2,1,1,3]]
@[reducible] def c3:List FQ.C:=[p [N8,h,Ba,Na,lR] [2,2,3,3,2],p [o1,Ni,b,B,eN] [2,1,2,1,3]]
@[reducible] def c4:List FQ.C:=[p [B4,MM,B5,AP,B6,cO] [-1,1,2,2,3,4],p [MN,j,MO,B7,MP,lR] [2,2,1,2,2,4],p [B4,Nj,B9,Nk,B6,eN] [1,2,4,1,1,2],p [Vs,Vt,BM,Vu,Vv,Vw] [1,-4,4,4,8,8]]
@[reducible] def c5:List FQ.C:=[p [rQ,rR,y,NC,NH] [4,4,4,1,4],p [J3,rQ,rR,y,J5] [1,4,4,4,4],p [rG,re,h,yH,eN,yI] [-3,1,1,1,2,1],p [M1,rQ,rR,y,M2] [1,4,4,4,4],p [yR,de,y,A,AP,Mt,eN] [1,3,3,3,4,6,5],p [MT,fC,y,e,MU,B8,iC] [2,2,2,5,3,4,9],p [jP,de,ob,y,j,rN,B3] [1,2,1,3,3,4,6],p [MX,B9,j,rN,MY,B7,lR] [-2,2,2,4,1,4,4],p [jP,de,y,cV,rN,iE,eN] [1,3,3,3,4,6,5],p [Nn,jP,de,y,j,iE,eN] [-4,1,3,3,3,6,5],p [No,jP,de,y,j,iE,eN] [-4,1,3,3,3,6,5],p [jP,de,y,j,Np,iE,eN] [1,3,3,3,4,6,5],p [NP,NQ,de,y,NR,NS,eN] [4,5,5,5,1,4,2],p [jP,NW,ob,y,rN,rW,Bf] [1,3,3,3,4,2,8],p [yR,ob,y,Di,zz,Dj,Dk] [1,3,3,3,4,2,8],p [yR,A,rZ,zz,cO,Du,eN] [2,6,3,8,3,12,7]]
@[reducible] def c6:List FQ.C:=[p [iD,MV,de,ob,y,jN,MW,iE] [3,2,4,2,6,2,3,3],p [iD,de,y,Nl,jN,Nm,iE,eN] [-1,2,3,2,2,1,3,1],p [rG,iD,re,de,jN,iE,eN,yI] [-5,-1,-1,1,2,3,3,1],p [ND,ob,y,jN,NE,rW,NF,Bf] [1,3,3,4,3,2,3,8],p [iD,iI,h,rZ,rW,yH,cO,bD] [3,6,8,1,9,3,4,6],p [rG,iD,re,iI,h,rW,yH,yI] [-1,2,5,4,5,6,3,1],p [UZ,rG,V0,de,V1,j,Ba,b5] [-4,-62,2,62,1,2,17,22]]
@[reducible] def c7:List FQ.C:=[p [y1,fB,q,y,e,A,I6,y7,y9] [1,2,43,2,51,1,1,1,4],p [DP,g6,fC,q,hk,y,e,I,zN] [1,-1,2,6,5,2,14,1,2],p [DQ,g6,fC,q,hk,y,e,I,zN] [1,-1,2,6,5,2,14,1,2],p [y1,fB,q,y,e,A,Ic,y7,y9] [1,2,43,2,51,1,1,1,4],p [J0,y1,fB,q,y,e,A,y7,y9] [-1,1,2,43,2,51,1,1,4],p [JF,AB,w,q,hl,y,e,l,AC] [1,-1,2,6,5,2,14,1,2],p [JG,AB,w,q,hl,y,e,l,AC] [1,-1,2,6,5,2,14,1,2],p [Mn,g6,fC,q,hk,y,e,I,jN] [1,-1,2,6,5,2,14,1,2],p [Mo,g6,fC,q,hk,y,e,I,jN] [1,-1,2,6,5,2,14,1,2],p [MF,de,MG,y,MH,yU,MI,MJ,iC] [2,6,6,12,9,8,12,9,10],p [yY,rO,B1,de,iG,y,gO,yZ] [6,4,2,4,2,6,3,6],p [yY,Ne,h,yU,Nf,Ng,cO,iC,x] [-2,6,8,4,3,4,4,8,2],p [Vf,g6,fC,q,hk,y,e,I,zf] [1,-1,2,6,5,2,14,1,2],p [Vg,g6,fC,q,hk,y,e,I,zf] [1,-1,2,6,5,2,14,1,2],p [D3,g6,fC,q,y,e,I,zf,D4] [1,-6,2,6,2,14,6,12,10]]
@[reducible] def c8:List FQ.C:=[p [yV,fB,q,y,e,I,yW,B0,MK,bD] [-3,1,3,1,7,3,6,1,5,5],p [yV,MQ,y,e,I,yW,MR,B8,bD,MS] [-4,1,2,2,1,8,2,2,3,5],p [yV,fB,rd,y,e,Ns,yW,Nt,B0,Nu] [-3,1,3,1,7,3,6,3,1,8],p [rS,rT,Nz,iG,y,rU,gO,NA,Be,NB] [4,4,1,3,3,2,2,1,4,1],p [zh,jy,fB,q,y,e,c,t4,Vn,bD] [1,-6,2,6,2,14,6,12,10,10],p [zh,jy,fB,rd,y,e,c,t4,Vo,Vp] [1,-6,2,6,2,14,6,12,6,16],p [zh,jy,fB,rd,y,e,BL,t4,zj,b5] [-1,-4,8,24,8,56,4,8,20,24],p [D6,jy,fB,q,y,e,BL,t4,D8,bD] [1,-6,2,6,2,14,6,12,10,10]]
@[reducible] def c9:List FQ.C:=[p [zO,jy,fB,q,y,e,c,zP,DW,bD] [1,-6,2,6,2,14,6,12,10,10],p [zO,jy,fB,rd,y,e,c,zP,DX,DY] [1,-6,2,6,2,14,6,12,6,16],p [I0,I1,re,I2,I3,I4,lR] [1,-6,-6,2,12,10,10],p [rQ,rR,y,Id,Ie] [4,4,4,1,4],p [Iq,Ir] [1,1],p [Iv,g6,fC,q,hk,y,e,I,yd] [1,-1,2,6,5,2,14,1,2],p [Iw,g6,fC,q,hk,y,e,I,yd] [1,-1,2,6,5,2,14,1,2],p [Iz,g6,fC,q,y,e,I,yd,IA] [1,-6,2,6,2,14,6,12,10],p [h,ID,IE] [2,1,1],p [B1,de,y,l,B2,gO,ML,B3,iC] [2,16,16,6,2,5,10,10,4],p [od,oe,N0,N1,og,y,j,oh,jQ,N2,N3,N4] [140,180,55,19,21,21,30,60,3,49,12,3],p [rS,rT,Bg,de,iG,y,rU,gO,NI,NJ] [12,24,1,10,21,31,20,4,11,1],p [od,oe,z3,og,y,j,NK,rX,oh,jQ,NL,Bh] [1566,145,15,812,812,260,29,319,580,26,104,41],p [od,oe,z3,z4,NM,og,y,rX,oh,jQ,Bi,Bh] [19488,1624,177,203,330,9947,9947,4060,7308,330,1650,507],p [rS,rT,Bg,de,iG,y,rU,Bj,gO,NN] [5,54,5,182,28,210,1,11,20,5],p [iI,de,iG,y,rU,z5,gO,yZ] [8,4,6,10,2,2,5,10],p [od,oe,z4,og,y,j,rX,oh,jQ,Bk,NT,Bl] [174,-15,35,63,63,8,51,80,4,59,16,4],p [NX,NY,NZ,U0,U1,B5,U2,U3,U4,U5,U6] [1015,4466,165,812,8120,340,609,170,2233,680,335],p [o1,z4,Bn,U9,j,jQ,Bk,Bi,b,Ua,Bl] [48,5,5,40,2,1,5,4,48,20,1],p [iI,Bn,de,iG,y,z5,gO,yZ] [8,2,6,4,10,2,5,10],p [od,oe,z3,Uj,og,y,j,rX,oh,jQ,Uk,Ul] [19488,1624,177,203,9947,9947,3300,4060,7308,330,1320,507],p [iI,de,iG,y,Um,z5,gO,Be] [8,4,6,10,2,2,5,10],p [z9,rZ,yU,Uv,za,Uw,cO,Ux,eN] [-10,5,12,10,2,10,5,18,11],p [yY,rO,UB,UC,B2,gO,cO,UD,iC] [-2,12,2,10,4,9,10,18,22]]
@[reducible] def c10:List FQ.C:=[p [rS,rT,UE,Bj,UF,UG,fD,cO,iC,UH] [-10,4,40,6,1,34,32,20,62,2],p [iD,iI,UN,rZ,Bu,cO,eN,UO] [8,24,18,5,2,5,11,8],p [z9,rO,Bv,hD,zb,za,zc,fD,UP] [8,96,9,49,1,20,36,379,9],p [z9,rO,Bv,hD,zb,za,zc,fD,UQ] [8,96,9,49,1,20,36,379,9],p [iD,iI,hD,zb,Bu,zc,fD,UR] [-2,12,8,2,4,9,20,18],p [Dm,Dn,de,Do,y,Dp,Dq,Dr,iC,Ds] [25,50,42,15,42,10,1,5,20,2]]
@[reducible] def c11:List FQ.C:=[p [cr,z,D,w,AR,d,f,e,dq,oa,y8,b,bP,df] [1381142428,1749566000,3499060012,1846453460,78006,1127768880,122509104,7561518838,1977108629,28714506,1798048733,3499074412,28792512,12],p [cr,D,w,e2,d,f,e,j,A,l,f1,rf,df] [-171708581,869981652,445460656,f3,hj,eU,2083277191,432600950,qp,432596151,gV,869982852,1],p [cr,z,rg,e2,h,d,f,A,f1,b,AS,bF,df] [547504150,568547085,932798232,d7,41879320,dk,e9,1212902710,dw,gF,900490414,306223917,2],p [cr,w,q,d,f,e,A,AV,f1,oa,b,cy,bP,df] [115086535,153866788,291592668,hj,eU,338512735,qp,145805834,gV,f3,291593868,291579667,f3,1],p [cr,D,rL,w,t,d,f,e,A,f1,oa,b,bP,df] [-176525133,437398502,437430503,lK,437417502,hj,eU,775930237,qp,gV,f3,437399702,f3,1],p [cr,D,w,i,d,f,e,j,A,l,rf,rM,bP,df] [-176507333,869981652,445460656,gV,hj,eU,2083277191,437399702,lK,432596151,872382228,f3,f3,1],p [cr,z,rg,e2,h,i,d,f,A,b,AS,bF,df] [547504150,568547085,932798232,d7,41879320,dw,dk,e9,1153216078,gF,900490414,306223917,2],p [cr,D,My,t,i,d,f,e,A,Mz,b,rM,bP,df] [-859767153,416445841,923226730,458325161,dw,dk,e9,196001993,dR,469674319,gF,474473071,474473071,2],p [cr,w,q,i,d,f,e,A,AV,b,rM,cy,bP,df] [114286743,154666580,288393500,gV,hj,eU,338512735,lK,146605626,290794076,f3,290779875,f3,1],p [cr,D,rL,w,t,i,d,f,e,A,b,rM,bP,df] [-178924509,434999126,437430503,lK,439816878,gV,hj,eU,778329613,lK,437399702,f3,f3,1],p [cr,D,w,jO,AW,i,d,f,e,A,b,AX,bP,df] [963987991,874771002,458325161,879607754,442203253,dw,dk,e9,1570977476,dR,432596151,446976003,d7,2],p [cr,D,hD,t,i,d,f,A,oa,yT,b,x,bP,df] [68683356,184129059,261330397,192209013,gV,hj,eU,lK,6429853,4030477,445460656,61047429,6429853,1],p [cr,D,hD,w,jO,i,d,f,A,iB,AY,b,x,df] [3130708428,2106671060,2572197431,1178973490,512328509,179059896,1127768880,122509104,96731448,541121021,512328509,4166554382,3141954952,12],p [cr,D,hD,w,t,i,d,f,A,iB,b,x,df] [270348598,526667765,771131485,38579118,512328509,44764974,281942220,lm,24182862,7198128,1297802850,273160229,3],p [cr,D,hD,w,jO,t,i,d,A,MA,yT,b,bP,df] [4460335772,3821798516,4536836295,189914258,4305617533,1120554736,179059896,1127768880,96731448,61254552,565954115,5155613614,594746627,12],p [cr,D,w,jO,AW,t,i,d,A,AZ,b,bP,MB,df] [7379549701,1910899258,94957129,9570608729,5149381815,560277368,r2,lB,qE,lm,2577806807,14396256,2857667965,6],p [cr,D,MC,w,jO,i,d,f,e,A,b,AX,bP,df] [1043569476,1749542004,442203253,916650322,432605749,59686632,375922960,40836368,3141954952,32243816,865192302,451748753,9597504,4],p [cr,D,hD,w,jO,i,d,f,e,A,AZ,b,bP,df] [40385766223,35841522322,24997970796,9545368058,30745481998,1298184246,8176324380,3784498,24559398159,701302998,442203253,29209709014,208745712,87],p [e3,w,q,t,i,d,e,A,l,MD,oa,b,bP,df] [e9,56958276,1711942548,956507740,dw,dk,2715696962,dR,102154922,217361501,25216936,833963036,d7,2],p [D,w,dM,e2,i,d,f,e,A,ME,b,x,df] [865199500,310932744,285213332,d7,dw,dk,e9,971836306,dR,260892369,579988568,9571502,2]]
@[reducible] def c12:List FQ.C:=[p [z,t,cs,h,i,d,f,W,A,c,o,eC,cl,b,be] [470118635,45326947,203487086,313439464,42612462,4394152,57799392,18802362,816873184,338442508,ef,342288099,346754549,256121367,1],p [D,b3,M,dM,h,d,c,o,IH,eC,g,ff,b,bN,be] [8627192016,8366301176,eu,12244323240,6747041964,ep,em,qm,eb,1796057576,lx,715149867,eW,2855322976,12],p [Ja,bc,cx,h,i,I,c,bh,o4,b,B,bN,bD,x,bb] [r0,54364509,31596451,717451191,202265692,405588424,qd,33710932,hh,420314060,1676618815,ih,390446316,492764433,1],p [w,J,e2,i,d,f,e,j,A,l,fK,b,bp,bC] [192647041,698271871,d7,dw,dk,e9,331765865,166927629,dR,273148549,12000,698274271,354857109,2],p [ct,bL,gc,iF,q,d,A,dL,fl,MZ,hE,b,B,bP,bC] [4743301232,6473667816,2050999600,4610622376,3087142344,lB,349934724,1803032163,61254552,155488260,5271533620,qa,324140166,14396256,6],p [ct,bL,gc,e3,iF,gP,d,A,fl,hE,b,N5,B,bP,bC] [74213778802,91913341059,27402924329,259460991,114188131289,112500403209,18890128740,19545916764,1792566501,134252970035,89537591856,4171012746,114277964085,482274576,201],p [ct,bL,gc,e3,iF,gP,d,A,fl,N6,hE,b,B,bP,bC] [74213778802,91913341059,27402924329,259460991,114188131289,112500403209,18890128740,11203891272,1792566501,4171012746,134252970035,89537591856,114277964085,482274576,201],p [ct,bL,gc,e3,iF,gP,q,d,e,A,N7,hE,b,bP,bC] [679592758,943765329,301979975,lm,1704300467,822959331,1792566501,281942220,86925246,113712810,44764974,1789737881,1336381968,7198128,3],p [ct,bL,o1,iF,e2,d,A,dL,fl,hE,b,Nd,B,rP,bC] [4315766544,2157889272,1021952152,4955206792,d7,dk,220303748,601010721,e9,1073511340,1912873464,51829420,1137094170,2055798352,2],p [ct,bL,e3,iF,q,e2,d,A,dL,fl,hE,b,B,rP,bC] [3071860464,1535936232,12957355,3866788972,1678893,d7,dk,90730198,393693041,7460829,1021681920,gF,1135415277,1485674732,2],p [ct,bL,iF,q,e2,i,d,A,dL,Bb,hE,b,B,rP,bC] [2682311824,1341161912,3219661152,386902544,d7,dw,dk,dR,wO,eU,971420420,gF,750191626,1239070992,2],p [ct,bL,gc,e2,i,d,A,fg,dL,Nh,hE,cO,B,x,bC] [2682287824,4636031256,1647434672,14396256,r2,lB,qE,1102578336,1190486643,lm,1302249276,qa,5126406366,1273379392,6],p [bL,w,J,Nq,e2,i,d,f,e,A,c,fK,iH,z2,bC] [-471238557,45103214,894145206,422909049,d7,dw,dk,e9,1629100088,dR,48329508,942489114,275365222,500184263,2],p [bL,w,J,AR,d,f,e,l,dq,fK,iH,y8,b,bP,bC] [-855639996,1839877052,3470357504,879633756,939807400,102090920,6024028618,1386744596,1508971984,1711339992,876641847,1359755404,2614729508,23993760,10],p [w,J,e2,d,f,e,A,l,fK,oi,f1,b,Bc,bC] [273752075,526564490,f3,hj,eU,1053025705,qp,220038089,6000,260892369,gV,171708581,354857109,1],p [ct,bL,Bd,w,J,h,d,f,A,oi,iH,f1,b,bP,bC] [23963760,oI,2047305213,90897829,2479144109,2402046751,469903700,51045460,189521350,50593059,632932833,74608290,2136405451,oI,5],p [w,J,e2,d,f,e,A,l,fK,oi,g,b,Bc,bC] [273752075,526564490,f3,hj,eU,1053025705,qp,220038089,6000,260892369,gV,171708581,354857109,1],p [ct,bL,Bd,J,e2,h,i,d,f,A,oi,iH,b,rP,bC] [382762324,191393162,1674203302,2274188340,9597504,2357946980,59686632,375922960,40836368,32243816,331347500,451807569,1781842624,191393162,4],p [ct,bL,Nv,w,q,i,d,f,e,A,iH,Nw,b,bP,bC] [9585504,d7,1264631672,309333160,576787000,dw,dk,e9,677025470,dR,116686119,971420420,581588152,d7,2],p [ct,bL,w,J,i,d,f,e,A,l,Nx,iH,b,bP,bC] [9585504,d7,309333160,576787000,dw,dk,e9,677025470,dR,687844672,293211252,116686119,581588152,d7,2],p [bL,e3,w,J,y,i,d,e,A,fK,iH,Ny,x,bP,bC] [-956507740,e9,1038682952,852762576,147761640,dw,dk,2888675538,dR,1913027480,764363175,981724676,1824373324,d7,2],p [ct,bL,gc,e3,rV,J,h,d,A,l,fl,yT,b,bP,bC] [1950595124,2245650450,635167444,38872065,2362158246,3411282510,1500743499,lB,272190594,288930694,22382487,174967362,qa,189363618,6],p [ct,bL,oj,J,d,A,iB,fm,dL,fl,NG,jR,b,bl,bC] [18281589276,1020909200,10019437112,10338462000,1879614800,1166449080,47987520,4059972719,6010107210,204181840,518294200,8516596838,8909213120,258119925,20],p [bL,e3,z6,gP,q,J,d,A,fK,iB,z7,b,NO,z8,bC] [-8087663439,589486745,8677150184,10687952231,1978456380,15646503255,2913402940,1175032370,16175512878,74380656,462571398,13809280336,273004893,18931924744,31]]
@[reducible] def c13:List FQ.C:=[p [ct,bL,e3,U7,oj,gP,U8,A,fm,Bm,jR,cO,B,bP,bC] [26033056678,1383132005,975238085,760307555,109658539286,40551901650,2536681860,1370362180,9811134617,15976725800,103168243019,75728311520,96653004450,407893920,170],p [bL,e3,Ub,z6,gP,d,A,fK,iB,z7,jR,b,B,z8,bC] [-23165619609,20939660,295542192,23186559269,6139575551,2913402940,1175032370,46331425218,74380656,462571398,15077956170,13809280336,17624959635,31735692574,31],p [e3,Uc,z6,oj,gP,d,A,fK,iB,z7,jR,b,B,z8,bC] [20939660,295542192,20939660,23165619609,6139575551,2913402940,1175032370,186000,74380656,462571398,15077956170,13809280336,17624959635,8570072965,31],p [ct,bL,oj,gP,d,A,iB,fm,dL,fl,Ue,jR,b,B,bC] [5108657808,510454600,7283906896,5169231000,939807400,583224540,23993760,1021952152,420438105,102090920,259147100,7411461004,4454606560,5685470850,10],p [ct,bL,Uf,oj,gP,q,d,A,Ug,fm,jR,b,B,bP,bC] [1109374556,oI,51045460,3202304377,963235205,1252065195,469903700,189521350,74608290,271352699,2971256448,2227303280,1590670230,oI,5],p [ct,bL,e3,J,d,e,A,Bo,dL,fl,b,Bp,bP,Ui,bC] [123481246536,61740683268,3994683629,119835201379,1879614800,108464259679,907301980,105753272100,19397370726,74608290,8909213120,3865110079,47987520,57324970669,20],p [ct,bL,e3,rV,J,d,e,A,fm,dL,fl,b,Un,bP,bC] [18307637284,1768158250,757688722,21990346762,32352882674,4511075520,5062622594,2177524752,3692902196,240308411,179059896,21382111488,446712202,115170048,48],p [ct,bL,e3,rV,Uo,J,d,e,A,fm,fl,b,Bp,bP,bC] [74522322714,7187463269,3171492521,92710468851,205978638,135373869659,19078090220,19958811404,8694168502,15037153544,705779484,90428513168,1804826329,487073328,203],p [ct,bL,e3,rV,J,h,d,A,l,Bo,fm,fl,b,bP,bC] [3324502112,275301260,64786775,3936930410,5685470850,2209626895,939807400,453650990,920183904,110265358,693489898,37304145,4454606560,23993760,10],p [ct,bL,J,Up,h,i,d,A,Bq,dL,Br,Bb,b,bP,bC] [2896079168,1448051584,2081199591,1041283491,921417005,59686632,375922960,32243816,793664744,793657762,192988749,e9,1781842624,9597504,4],p [ct,bL,h,i,d,A,fg,Bq,dL,Br,Uq,b,B,bP,bC] [1448039584,724025792,113841904,dw,dk,dR,867508344,396832372,wO,617136120,eU,gF,1387466394,d7,2],p [ct,bL,i,d,A,fg,fm,dL,jS,fD,cO,B,Ur,bP,bC] [1503346016,-97292168,dw,dk,dR,470675972,424485588,636724891,eU,268693548,gF,1811951982,479792020,d7,2],p [ct,bL,Bt,h,i,d,A,fg,fm,jS,Us,cO,B,bP,bC] [1211465476,-243230420,1984144405,1238440803,74608290,469903700,40304770,539965039,424489079,25522730,636724891,2227303280,3893155064,oI,5],p [ct,bL,h,i,d,A,fg,Ut,dL,jS,Uu,cO,B,bP,bC] [9272026512,4636031256,9584833328,r2,lB,qE,3423842992,8582358756,1190486643,lm,4927907760,qa,7447671022,4942304016,6],p [ct,bL,Uy,h,i,d,A,Uz,dL,jS,z2,cO,B,UA,bC] [3090675504,1545343752,3423842992,912382448,dw,dk,dR,d7,wO,eU,563056740,gF,1341276010,1647434672,2],p [bL,UI,Bt,UJ,i,d,A,fK,fm,z2,fD,cO,B,bP,bC] [-3185508745,3202304377,1348529287,71463644,104451606,657865180,56426678,2289640874,1020354654,5440680778,1836971058,3118224592,3979829595,16795632,7],p [ct,bL,h,i,d,A,fg,oi,dL,jS,UK,cO,B,bP,bC] [9272026512,4636031256,9584833328,r2,lB,qE,3423842992,8582358756,1190486643,lm,4927907760,qa,7447671022,4942304016,6],p [bL,h,i,d,A,fg,fK,UL,dL,jS,AY,cO,B,UM,bC] [-1315442500,1287753608,dw,dk,dR,187685580,2630897000,1218150332,wO,eU,1213351580,gF,1528961590,2860786252,2],p [ct,bL,e3,rL,US,UT,i,d,A,fm,fD,cO,B,bP,bC] [2209653102,-46108073,91881828,5614235342,159584285,2468877993,134294922,845826660,72548586,575480812,1528137884,4009145904,5116923765,21594384,9],p [ct,bL,gc,J,i,d,e,A,l,fm,dL,UU,b,bP,bC] [1727969576,1056370532,316493620,2437902144,dw,dk,1300807974,dR,107346752,220303748,601010721,e9,gF,d7,2],p [UV,UW,bL,gc,w,J,e2,i,f,e,A,l,b,bl,bC] [-187961480,-62687160,187929480,62643160,192647041,698271871,d7,dw,e9,999476381,dR,335791709,698274271,166927629,2],p [UX,bL,gc,w,J,e2,i,f,e,A,l,UY,b,bl,bC] [-100000,563788440,187929480,577941123,2094815613,14396256,r2,61254552,2998429143,qE,1007375127,dk,2094822813,500782887,6],p [bL,gc,w,J,e2,i,f,e,A,l,AQ,Bm,b,bl,bC] [187929480,62643160,192647041,698271871,d7,dw,e9,999476381,dR,335791709,62687160,125274320,698274271,166927629,2],p [cr,t,cs,dM,h,i,d,f,W,e,c,o,b,bN,bM] [-795267886,1714518843,1098499055,16001,811377750,73476308,b2,hg,he,24077468,h3,ly,hX,16001,2]]
@[reducible] def c14:List FQ.C:=[p [D,dM,h,i,d,c,o,bQ,eC,VI,VJ,b,bN,x,bM] [2172920642,l4,2984298392,73476308,b2,h3,ly,hg,616019788,he,326070061,hX,l4,640097256,2]]
@[reducible] def c15:List FQ.C:=[p [cr,z,w,t,cs,h,i,d,f,W,bO,A,c,o,b,b6] [-362735892,376678052,8000,472288581,544590359,215900765,en,bu,er,ec,e6,376686052,eD,cP,330085666,1],p [D,b7,dM,h,d,c,o,b8,d4,eC,g,rY,b,r,x,b6] [1506680208,cG,1842520822,1185125634,b2,cT,eF,cM,cL,944625162,cU,214118658,dI,ev,1280433776,2],p [w,b7,h,d,c,o,b8,d4,ol,g,om,b,r,B,x,b6] [j1,cG,1835841302,b2,cT,eF,cM,cL,w8,cU,325230311,j3,ev,2136430316,629718108,2],p [cd,dN,b7,h,i,d,I,c,o,zd,b8,d4,iJ,b,b5,b6] [1697965266,1393556992,er,1232795705,en,bu,1618046907,eD,cP,696786496,ec,e6,l3,i8,cU,1],p [D,b7,h,d,c,o,b8,d4,ol,g,om,b,r,t2,gd,b6] [3395898532,q8,8327081352,d5,r6,oH,ra,qJ,2178329436,1842520822,116345043,tt,1674399090,3395962532,1889250324,4],p [D,b7,dM,d,c,o,b8,d4,f1,rY,zk,b,B,b5,x,b6] [160777287,er,cU,bu,eD,cP,ec,e6,en,l3,472312581,i8,1537187979,ev,1232779705,1],p [w,b7,h,d,c,o,b8,d4,ol,f1,om,b,B,b5,x,b6] [j1,cG,1835841302,b2,cT,eF,cM,cL,w8,jq,325230311,j3,2136430316,1674399090,629718108,2],p [D,b7,d,I,c,o,eT,b8,d4,zA,iJ,b,B,bN,x,b6] [160777287,er,bu,cU,eD,cP,556373447,ec,e6,en,l3,i8,1537187979,1393572992,1232779705,1],p [D,b7,dM,d,c,o,b8,d4,zE,rY,b,B,bN,bD,x,b6] [160777287,er,cU,bu,eD,cP,ec,e6,en,l3,i8,1537187979,472312581,364886964,1232779705,1],p [b7,h,d,c,o,b8,d4,ol,zE,om,b,B,bN,bD,x,b6] [q8,3041932496,d5,r6,oH,ra,qJ,3685041644,168121732,493023095,tt,6791861064,1889250324,1459547856,1889186324,4],p [z,w,q,d,f,W,bO,e,l,c,o,dq,y8,b,bN,bj] [340065584,29303976,96721126,bu,fs,fp,fu,354193297,198698727,dW,cQ,219972571,203742867,307371752,38116174,1],p [cr,z,w,q,d,f,W,bO,e,j,c,o,f1,rf,bF,bj] [-307371752,139151100,h6,xs,bu,fs,fp,fu,1758478667,506070479,dW,cQ,oV,fc,2215757,1],p [cr,z,rg,w,d,f,W,bO,j,A,l,c,o,f1,b,bj] [58604952,539868901,i2,dx,b2,dz,dv,dB,81657315,523133402,257135187,di,iY,32459408,xs,2],p [cr,z,w,q,i,d,f,W,bO,e,j,c,o,g,rf,bj] [-307371752,tz,h6,xs,2215757,bu,fs,fp,fu,1762910181,506070479,dW,cQ,14013947,fc,1],p [cr,z,rg,w,i,d,f,W,bO,j,A,l,c,o,b,bj] [58604952,539868901,i2,dx,32459408,b2,dz,dv,dB,81657315,458214586,257135187,di,iY,xs,2],p [D,M,d,e,l,I,c,o,bz,d4,eC,g,zS,b,r,bj] [436786710,fs,bu,770491229,295419853,gu,dW,cQ,fp,fu,436789710,155380804,qA,h6,139151100,1],p [w,q,M,d,l,c,o,bz,zT,d4,ya,g,b,r,B,bj] [i3,x5,dj,br,1268424710,ei,fb,dm,260815889,dl,lf,g2,hY,g0,1726930182,6],p [cd,dN,M,h,i,d,I,c,o,zd,bz,d4,ff,b,b5,bj] [539874901,tz,fs,dx,oV,bu,ij,dW,cQ,218394855,fp,fu,qA,h6,gu,1],p [D,M,h,d,c,o,bz,d4,ya,g,ff,b,r,t2,gd,bj] [488904096,85527256,488916096,d5,240488168,43462504,46495260,14651988,76563332,qL,159752883,1346702912,556604400,1670595508,504112408,4],p [D,w,q,M,dM,d,e,c,o,bz,d4,f1,zS,b,b5,bj] [424100571,fq,886259559,es,1058312926,bI,q2,fQ,dy,eh,e4,fv,134170287,fc,g0,3],p [w,q,M,d,l,c,o,bz,zT,d4,ya,f1,b,B,b5,bj] [i3,x5,dj,br,1268424710,ei,fb,dm,260815889,dl,lf,gG,hY,1726930182,lb,6],p [D,q,M,d,I,c,o,eT,bz,d4,zA,ff,b,B,bN,bj] [tz,295419853,fs,bu,gu,dW,cQ,158487510,fp,fu,oV,qA,h6,103088191,436789710,1],p [z,M,h,d,bO,j,A,l,c,N,bg,fE,Ab,b,jD,be] [3430934724,cK,10483777668,cI,fw,6766460780,3349602776,1125890832,cH,xH,cN,hK,286099576,cZ,8398701544,4],p [z,IF,jE,M,h,d,e,l,c,N,bg,fE,Ab,b,jD,be] [10197395504,9297292338,fw,cK,10483777668,cI,14103608340,7892351612,cH,xH,cN,hK,9583391914,cZ,8398701544,4]]
@[reducible] def c16:List FQ.C:=[p [jF,z,M,h,d,bO,j,A,l,c,bg,IG,fE,b,jD,be] [xH,27447477792,1849580544,20134867811,140612864,1338387732,28314834176,25183268954,5780020148,10830160256,601675584,938309900,106322221,8195883744,28464334256,32],p [z,Ac,t,M,d,l,c,N,bg,fE,rk,zQ,b,b5,bp,be] [854991396,2085076124,2575943328,cK,cI,1125890832,cH,xH,cN,hK,fw,286099576,cZ,1802283880,6766460780,4],p [jF,z,q,M,d,e,l,c,eT,N,bg,fE,rk,b,bp,be] [71524894,3512266672,132195590,cK,cI,294859486,921123204,cH,3369216884,234577475,cN,42612462,284587204,cZ,4396332224,4],p [jF,z,q,t,M,d,j,l,c,bg,zR,fE,rk,b,bp,be] [1613553254,29711686630,16658932890,16853802509,3699161088,281225728,30237819722,3230573851,21660320512,1203351168,1876619800,212644442,2676775464,16391767488,34721315075,64],p [z,q,jE,t,M,d,j,l,c,N,bg,fE,lY,b,bp,be] [2914884180,2113184226,1712060340,5465297709,eu,ep,2481197700,749801273,em,989832001,eb,gl,71524894,eW,11147819643,12],p [z,D,M,i,d,j,A,l,c,N,bg,lY,b,bq,yh,be] [7599413202,5386781940,eu,lx,ep,1220789358,2954503164,4929689906,em,3012488239,eb,hK,eW,9787561572,11499621912,12],p [z,hr,t,M,i,d,A,l,c,N,bg,yi,b,eZ,bp,be] [3065367980,41766820,936253524,cK,oX,cI,2049294880,1411234222,cH,dS,cN,hc,cZ,im,3954793700,4],p [q,t,M,yj,d,e,j,l,c,N,bg,g,b,r,bq,be] [im,4974580864,cK,hc,cI,2600139140,1798693960,4952284092,cH,dS,cN,gq,cZ,gp,fw,4],p [z,t,M,lZ,yk,i,d,j,A,l,c,N,bg,b,bq,be] [2047541820,1383392904,cK,24357657,32711021,oX,cI,1546746120,13642560,2267264392,cH,dS,cN,cZ,1224907200,4],p [q,hr,t,M,ix,d,e,j,l,c,N,bg,g,b,r,be] [im,856030170,3262520524,cK,hc,cI,317392020,2084037350,3240223752,cH,dS,cN,gq,cZ,gp,4],p [z,q,t,M,rl,d,j,l,c,N,bg,g,b,r,bq,be] [1235972310,hZ,xI,eu,ef,ep,7584230250,6391149326,em,lG,eb,4886189310,eW,4374839766,iP,12],p [z,q,t,M,yl,d,j,l,c,N,bg,g,b,r,bq,be] [189197500,3925322520,18433749584,1387185408,ef,105459648,17451207620,12782298652,8122620192,1416539082,451256688,12055125740,6146912808,11032426652,iP,24],p [t,M,gI,d,e,j,l,c,N,bg,g,fh,b,r,eZ,be] [4807513584,cK,54980337,cI,1653550980,3107134800,4691241467,cH,dS,cN,gq,2088341,cZ,gp,612453600,4],p [z,D,M,ix,i,d,j,A,l,c,N,bg,fh,b,bp,be] [3389167904,83533640,cK,ef,oX,cI,121586396,2696894728,2166359517,cH,dS,cN,ef,cZ,li,4],p [z,t,M,gJ,d,j,l,c,N,bg,g,fh,b,r,eZ,be] [822634620,2608300104,cK,54980337,cI,3384106920,2215055867,cH,dS,cN,1218085920,2088341,cZ,1047636072,612453600,4],p [z,D,t,M,lZ,d,j,l,c,N,bg,g,b,r,bq,be] [411990770,im,li,cK,hc,cI,2528076750,2594374602,cH,dS,cN,1628729770,cZ,1458279922,fw,4],p [z,D,t,M,ix,d,j,l,c,N,bg,g,fh,b,r,be] [697334160,83533640,li,cK,ef,cI,2813420140,2166359517,cH,dS,cN,1343386380,ef,cZ,1172936532,4],p [z,D,t,M,rl,d,j,l,c,N,bg,g,b,r,bq,be] [1235972310,hZ,xI,eu,ef,ep,7584230250,8353810586,em,lG,eb,4886189310,eW,4374839766,iP,12],p [z,D,t,M,yl,d,j,l,c,N,bg,g,b,r,bq,be] [189197500,3925322520,18433749584,1387185408,ef,105459648,17451207620,16707621172,8122620192,1416539082,451256688,12055125740,6146912808,11032426652,iP,24],p [z,D,t,M,fi,d,j,l,c,N,bg,g,fh,b,r,be] [697334160,83533640,li,cK,ef,cI,2813420140,2166359517,cH,dS,cN,1343386380,ef,cZ,1172936532,4],p [z,t,M,gK,d,j,l,c,N,bg,g,fh,b,r,eZ,be] [12893463540,31708687872,3005568384,109960674,228495904,40694569740,29620431326,17599010416,3069168011,977722824,13635903480,82128770,13318311084,11420055456,6862290060,52],p [z,t,M,hs,d,j,l,c,N,bg,g,fh,b,r,eZ,be] [11516884680,36516201456,3236765952,54980337,246072512,45178283400,30460978768,18952780448,3305257858,1052932272,17053202880,139197448,14342796552,14666905008,6375136920,56],p [q,t,M,yj,d,j,l,c,N,bg,g,b,r,bq,bp,be] [im,3674511294,cK,hc,cI,1798693960,3652214522,cH,dS,cN,gq,cZ,gp,fw,1300069570,4],p [z,q,t,M,ix,d,j,l,c,N,bg,g,fh,b,r,be] [697334160,83533640,li,cK,ef,cI,2813420140,2082825877,cH,dS,cN,1343386380,ef,cZ,1172936532,4]]
@[reducible] def c17:List FQ.C:=[p [q,hr,t,M,d,e,j,l,c,N,bg,g,ym,b,r,be] [im,856030170,3262520524,cK,cI,317392020,2084037350,672133242,cH,dS,cN,gq,hc,cZ,gp,4],p [t,M,gI,d,e,j,l,c,N,bg,g,eL,b,r,eZ,be] [9698560808,462395136,112049015,35153216,3432402420,6214269600,9559991919,2707540064,472179694,150418896,qu,2088341,2048970936,3740541384,1287557430,8],p [M,lZ,yk,d,j,c,N,bg,g,b,r,bq,B,bF,bp,be] [cK,24357657,32711021,cI,2430617608,cH,dS,cN,gq,cZ,gp,1224907200,6861869448,1163670332,1383392904,4],p [q,t,M,ix,d,j,l,c,N,bg,g,eL,b,r,B,be] [5484364280,34175665424,2543173248,456549424,193342688,32340742720,26226129402,14891470352,2596988317,827303928,22447925940,oY,11269340148,20572977612,1644868800,44],p [q,M,rl,d,j,c,N,bg,g,b,r,bq,B,bF,bp,be] [hZ,eu,ef,ep,5899878344,em,lG,eb,lD,eW,lA,iP,18622947084,2920324216,xI,12],p [q,t,M,yl,d,j,l,c,N,bg,g,b,r,bq,B,be] [3925322520,18433749584,1387185408,ef,105459648,17640405120,12593101152,8122620192,1416539082,451256688,12244323240,6146912808,11221624152,iP,378395000,24],p [t,M,gJ,d,j,l,c,N,bg,g,eL,b,r,eZ,B,be] [5216600208,462395136,112049015,35153216,8455249900,2837051019,2707540064,472179694,150418896,qu,2088341,2048970936,3740541384,1287557430,3290538480,8],p [q,M,yj,d,j,c,N,bg,g,b,r,bq,B,bF,bp,be] [im,cK,hc,cI,1776397188,cH,dS,cN,gq,cZ,gp,fw,7349022588,22296772,4974580864,4],p [q,t,M,lZ,d,j,l,c,N,bg,g,b,r,bq,B,be] [im,li,cK,hc,cI,2940067520,1528163412,cH,dS,cN,gq,cZ,gp,fw,823981540,4],p [q,t,M,rl,d,j,l,c,N,bg,g,b,r,bq,B,be] [hZ,xI,eu,ef,ep,8820202560,5155177016,em,lG,eb,lD,eW,lA,iP,2471944620,12],p [q,t,M,fi,d,j,l,c,N,bg,g,eL,b,r,B,be] [5484364280,34175665424,2543173248,456549424,193342688,32340742720,26226129402,14891470352,2596988317,827303928,22447925940,oY,11269340148,20572977612,1644868800,44],p [t,M,gK,d,j,l,c,N,bg,g,eL,b,r,eZ,B,be] [12145108400,gk,44819606,gE,20914026720,6812505010,gC,l5,gx,oB,16425754,lz,r5,3106844560,10019130440,20],p [t,M,hs,d,j,l,c,N,bg,g,eL,b,r,eZ,B,be] [5216600208,462395136,8619155,35153216,8282866800,2966338344,2707540064,472179694,150418896,qu,10707496,2048970936,3740541384,1201365880,3290538480,8],p [g7,cd,dN,M,gI,h,i,d,c,N,cV,bg,eL,b,b5,be] [52087884260,107612192960,28316468940,3467963520,234207562,48492804040,2556747720,263649120,20306550480,3541347705,143592630080,1128141720,621822608,15367282020,61221616200,60],p [g7,cd,dN,M,gJ,h,i,d,c,N,cV,bg,eL,b,b5,be] [14630206530,34309347240,10024341885,gk,117103781,13041500520,852249240,gE,gC,l5,43960750660,gx,168239609,lz,20407205400,20],p [g7,cd,dN,M,fi,h,i,d,c,N,cV,bg,eL,b,b5,be] [42719581780,102928041720,28316468940,3467963520,234207562,39124501560,2556747720,263649120,20306550480,3541347705,129540176360,1128141720,621822608,15367282020,61221616200,60],p [g7,cd,dN,M,gK,h,i,d,c,N,cV,bg,eL,b,b5,be] [85439163560,205856083440,57803975690,6935927040,117103781,75906927500,5113495440,527298240,40613100960,7082695410,259080352720,2256283440,1009437654,30734564040,122443232400,120],p [g7,cd,dN,M,hs,h,i,d,c,N,cV,bg,eL,b,b5,be] [189021647080,446021514120,128559887790,15027841920,117103781,169539506760,11079240120,1142479520,87995052080,15345840055,569147682960,4888614120,2304218698,66591555420,265293670200,260],p [t,M,gI,d,e,j,l,c,N,bg,g,ez,b,r,eZ,be] [14506074392,eu,167029352,ep,5085953400,9404938040,14251233386,em,lG,eb,lD,4176682,eW,lA,hZ,12],p [t,M,lZ,yk,d,j,l,c,N,bg,g,b,r,bq,B,be] [1383392904,cK,24357657,32711021,cI,3594287940,219722572,cH,dS,cN,gq,cZ,gp,1224907200,4095083640,4],p [q,M,ix,d,j,c,N,bg,g,ez,b,r,B,bF,bp,be] [wC,gk,199740373,gE,10736717975,gC,l5,gx,oB,fy,lz,r5,31038245140,3963619625,16312602620,20],p [t,M,gJ,d,j,l,c,N,bg,g,ez,b,r,eZ,B,be] [7824900312,eu,167029352,ep,12745525080,4229472266,em,lG,eb,lD,4176682,eW,lA,hZ,4935807720,12],p [q,t,M,ix,d,e,j,l,c,N,bg,g,ez,b,r,be] [wC,16312602620,gk,199740373,gE,1586960100,14700337600,12348982995,gC,l5,gx,oB,fy,lz,r5,20],p [q,t,M,fi,d,e,j,l,c,N,bg,g,ez,b,r,be] [wC,16312602620,gk,199740373,gE,1586960100,14700337600,12348982995,gC,l5,gx,oB,fy,lz,r5,20]]
@[reducible] def c18:List FQ.C:=[p [t,M,gK,d,j,l,c,N,bg,g,ez,b,r,eZ,B,be] [46217114936,4392753792,167029352,333955552,80721658840,25394746418,25721630608,4485707093,1428979512,38773690260,82128770,19465223892,35535143148,12430187980,37941289640,76],p [t,M,hs,d,j,l,c,N,bg,g,ez,b,r,eZ,B,be] [13041500520,gk,20878669,gE,21242541800,7188311570,gC,l5,gx,oB,34799362,lz,r5,wC,8226346200,20],p [g7,cd,dN,M,gI,h,i,d,c,N,cV,bg,ez,b,b5,be] [88885882460,175208170880,56521454020,5779939200,183071734,72530371960,4261246200,439415200,33844250800,5902246175,247612018240,1880236200,1243645216,25612136700,102036027000,bu],p [g7,cd,dN,M,gJ,h,i,d,c,N,cV,bg,ez,b,b5,be] [48937807860,102928041720,34279015880,3467963520,183071734,39124501560,2556747720,263649120,20306550480,3541347705,141976628520,1128141720,672958436,15367282020,61221616200,60],p [g7,cd,dN,M,fi,h,i,d,c,N,cV,bg,ez,b,b5,be] [81563013100,171546736200,56521454020,5779939200,183071734,65207502600,4261246200,439415200,33844250800,5902246175,236627714200,1880236200,1243645216,25612136700,102036027000,bu],p [g7,cd,dN,M,gK,h,i,d,c,N,cV,bg,ez,b,b5,be] [144982706240,308784125160,101006330300,10403890560,91535867,115542787340,7670243160,790947360,60919651440,10624043115,422268450880,3384425160,2018875308,46101846060,183664848600,180],p [g7,cd,dN,M,hs,h,i,d,c,N,cV,bg,ez,b,b5,be] [326252052400,686186944800,227916533420,23119756800,91535867,260830010400,17044984800,1757660800,135377003200,23608984700,946510856800,7520944800,4608437396,102448546800,408144108000,d5],p [w,J,b3,ck,i,f,A,o,cb,ff,jx,jG,d9,b,x,cc] [1550460184,1880150052,12503617556,eu,lx,ep,259294316,qm,22107727952,4163845723,tx,eb,em,1522996220,6897136980,12],p [zV,w,J,b3,ck,rb,h,f,o,cb,Ad,g,d9,b,fz,cc] [8179130384,1550460184,3162143456,11221624152,eu,251634205,15076776828,ep,qm,133814144,eb,lx,em,1522996220,5615653040,12],p [da,cs,h,i,f,j,c,o,cl,Ag,iw,lO,b,B,bN,cc] [1590524832,836164488,540553889,85224924,8788304,899239178,676885016,hc,350643821,37604724,115598784,45326947,512242734,3430934724,503268410,2],p [da,cd,bi,w,h,i,f,c,o,cV,Ag,iw,b,b5,x,cc] [2385787248,3595941902,hF,ib,2978658343,gl,gS,jZ,fy,3448695856,hb,gW,h7,ll,hP,3],p [Aj,z,gL,cw,cs,h,i,d,f,W,A,I,c,o,b,bb] [-985528866,691073949,16000,985512866,1075395549,359522833,qs,oD,qM,qR,691089949,lL,dA,165474710,840612120,2],p [Aj,z,gL,cw,cs,h,d,f,A,I,c,o,db,rq,b,bb] [-985528866,691073949,16000,985512866,1075395549,359522833,oD,qM,691089949,lL,dA,165474710,qs,qR,840612120,2],p [fF,bc,cx,yy,h,i,I,c,bh,o4,b4,b,J6,B,bs,bb] [-492764433,bU,bR,64000,4840862496,bV,bT,fN,bS,5503964728,cD,ci,ld,6706475260,cR,4],p [fF,D,An,gL,bc,cx,y,i,e,I,c,bh,b4,x,bs,bb] [hh,1733860356,6284921360,2752014364,bU,bR,1070758124,bV,6035442552,bT,fN,bS,cD,3770104372,cR,4],p [fF,gL,bc,cx,h,i,I,c,bh,o4,J8,b,B,b5,x,bb] [hH,ld,et,ek,10580536024,ed,eo,f7,el,12569842720,g3,3072646988,12234938852,8613024468,3942051464,12],p [fF,cd,dN,bc,cx,h,i,bO,I,c,o,Jb,bh,b,b5,bb] [hh,6706475260,5503964728,bU,bR,4840926496,bV,6284921360,bT,fN,ft,2752014364,bS,ci,eE,4],p [fF,cd,dN,bc,cx,h,i,I,c,o,bh,eC,b,Jc,b5,bb] [hh,-768675200,5503964728,bU,bR,2869804764,bV,bT,fN,ft,bS,ld,ci,eE,eE,4],p [fF,D,b3,bc,yy,h,I,c,db,bv,rq,eC,b4,b,bN,bb] [2649680247,16511894184,3002283380,et,10598720988,14522587488,eo,f7,ed,ek,el,302624108,g3,x6,5610741088,12],p [D,Jd,b3,bc,yy,h,i,I,c,bv,eC,b4,Je,b,bN,bb] [16511894184,el,3002283380,et,10598720988,14522587488,ed,eo,f7,ek,302624108,g3,2649680247,x6,5610741088,12],p [cr,z,t,h,i,d,f,W,bO,e,c,o,b,bN,bF,bd] [-761338526,676213315,755672554,835138774,ts,j2,jo,j5,jg,289811152,jk,d6,l1,32000,676245315,2],p [cr,z,t,h,i,f,W,e,c,o,dJ,rH,b,bN,bF,bd] [-761338526,676213315,755672554,835138774,ts,jo,j5,289811152,jk,d6,j2,jg,l1,32000,676245315,2],p [eP,w,bf,cE,h,d,c,o,bn,o6,g,b,r,B,M3,bd] [fL,qF,co,cq,2174080584,cp,cn,eY,cm,jc,du,oS,e5,3132709028,1007542072,4],p [eP,bf,cE,h,d,c,o,bn,o6,g,zk,b,r,B,jD,bd] [-380669263,co,cq,3181622656,cp,cn,eY,cm,jc,du,64000,cJ,e5,5147921172,1511345108,4]]
@[reducible] def c19:List FQ.C:=[p [eP,D,Ac,w,bf,cE,y,d,e,c,o,bn,g,r,x,bd] [qQ,1066158200,4813080444,2108163184,co,cq,31518488,cp,4350889764,cn,eY,cm,du,e5,3150104168,4],p [eP,w,bf,cE,h,d,c,o,bn,o6,f1,b,B,b5,x,bd] [fL,qF,co,cq,2174080584,cp,cn,eY,cm,3208720296,f4,oS,3132709028,2199245372,1007542072,4],p [eP,M5,bf,cE,h,d,c,o,bn,o6,b,B,bN,bD,x,bd] [-1416493,ts,jo,j5,835138774,j2,jk,d6,jg,du,l1,wm,xB,596754076,755672554,2],p [eP,cd,dN,bf,cE,h,i,d,I,c,o,zd,bn,b,b5,bd] [qQ,5147921172,jc,co,cq,3181686656,f4,cp,4813080444,cn,eY,2108163184,cm,cJ,i5,4],p [eP,cd,dN,bf,cE,h,i,d,c,o,bn,eC,b,t2,b5,bd] [qQ,-579814304,jc,co,cq,1670277548,f4,cp,cn,eY,cm,1511409108,cJ,i5,i5,4],p [eP,D,b3,bf,dM,h,c,o,dJ,bB,rH,eC,g,b,bN,bd] [qQ,jc,769110444,co,i5,3181622656,cn,eY,cp,cq,cm,81274180,f4,cJ,1430134928,4],p [D,M6,b3,bf,dM,h,d,c,o,bB,eC,g,M7,b,bN,bd] [jc,cm,769110444,co,i5,3181622656,cp,cn,eY,cq,81274180,f4,qQ,cJ,1430134928,4],p [z,t,dM,h,i,d,f,W,bO,l,c,o,cl,b,bN,ca] [105404829,743686836,329651166,510087613,37608918,bu,29357377,25780519,42634210,2252064833,tG,dT,91899745,103884509,132346592,1],p [z,t,dM,h,i,f,W,l,c,o,bG,jT,cl,b,bN,ca] [105404829,743686836,329651166,510087613,37608918,29357377,25780519,2252064833,tG,dT,bu,42634210,91899745,103884509,132346592,1],p [Bw,b3,cg,bH,dM,h,d,l,c,o,ce,eC,g,b,bN,ca] [1411487115,1699184564,e8,e7,qi,2428096704,br,8417839008,eI,fP,ee,4244957708,h0,fa,1011242860,6],p [Bw,b3,cg,dM,h,l,c,o,bG,ba,jT,eC,g,b,bN,ca] [1411487115,1699184564,e8,qi,2428096704,8417839008,eI,fP,br,e7,ee,4244957708,h0,fa,1011242860,6],p [V2,b3,cg,dM,h,d,l,c,o,ba,eC,g,V3,b,bN,ca] [ee,1699184564,e8,qi,2428096704,br,8417839008,eI,fP,e7,4244957708,h0,1155681855,fa,1011242860,6],p [b9,dE,z,jE,t,d,e,j,l,c,o,bQ,ch,fE,b,bM] [-39654209340,3378927764,22420997987,11277630874,282781567072,17200,328856182244,26940773333,74560656705,24731603424,2821600402,6368945860,5113200004,1579740622,14744571172,172],p [b9,dE,D,w,d,e,l,c,o,bQ,ch,g,r,bq,yh,bM] [-7176113901,1269963558,49175786820,342897004,d5,43737454400,44819714582,575153568,102356768,148115020,118911628,l4,951562440,16369977814,17639941372,4],p [b9,dE,t,d,e,j,l,c,bQ,ch,g,yi,b,r,bq,bM] [hI,fV,68652439536,eX,55053253854,1506423914,12299664329,il,hT,hO,hL,qI,i9,ir,qG,42],p [b9,dE,t,gI,d,j,l,c,bQ,ch,g,b,r,bq,bp,bM] [hI,fV,41125812609,qI,eX,1506423914,8954823842,il,hT,hO,hL,i9,ir,qG,27526626927,42],p [b9,dE,t,gJ,d,j,c,bQ,ch,g,b,r,bq,cy,bp,bM] [hI,fV,35752082289,qI,eX,oJ,il,hT,hO,hL,i9,ir,qG,7166367118,11405435967,42],p [b9,dE,t,fi,d,j,c,bQ,ch,g,fh,b,r,cy,bp,bM] [-587797889120,9700887060,2128100136250,15831563549,250000,0xf1789e8c74,359470980000,92571887500,74319767500,686571910000,tJ,214310627500,594726525000,506118539485,758274347390,2500],p [b9,dE,t,gK,d,j,c,bQ,ch,g,b,r,bq,cy,bp,bM] [hI,fV,35752082289,89562172,eX,oJ,il,hT,hO,hL,i9,ir,3548751389,5375123678,11405435967,42],p [b9,dE,t,hs,d,e,j,l,c,bQ,ch,g,b,r,bq,bM] [hI,fV,50740005136,44781086,eX,29975845694,oJ,9612799169,il,hT,hO,hL,i9,ir,1757507949,42],p [b9,dE,D,q,hr,t,d,c,bQ,ch,g,fh,b,r,iL,bM] [-26898796362,4468739564,69365793729,678518366,34453865584,32225808258,7900,11359282968,2925271645,2348504653,21695672356,1010773084,6772215829,18793358190,94762184124,79],p [b9,dE,z,hr,t,d,e,j,c,bQ,ch,g,ym,b,r,bM] [-19233051428,67470982,7710524244,tJ,104995026170,8400,82402771672,642318413,12078224928,3110415420,2497144188,15358291932,1074746064,7200837084,12272286996,84],p [b9,dE,t,gI,d,e,j,l,c,bQ,ch,g,b,r,bq,bM] [hI,fV,68652439536,qI,eX,55053253854,1506423914,36481450769,il,hT,hO,hL,i9,ir,qG,42],p [b9,dE,t,gJ,d,e,j,l,c,bQ,ch,g,b,r,bq,bM] [hI,fV,47157518256,qI,eX,22810871934,oJ,4239068849,il,hT,hO,hL,i9,ir,qG,42]]
@[reducible] def c20:List FQ.C:=[p [b9,dE,t,fi,d,e,j,l,c,bQ,ch,g,eL,b,r,bM] [-0xf78ce8fdd0,7549282810,5642988288620,42828161109,461000,3437543274750,1337316887260,1388714004245,662864487120,170702560550,137045651270,1266038602040,tJ,395188797110,0xff56f75c64,4610],p [b9,dE,t,gK,d,e,j,l,c,bQ,ch,g,b,r,bq,bM] [hI,fV,47157518256,89562172,eX,22810871934,oJ,6030312289,il,hT,hO,hL,i9,ir,3548751389,42],p [b9,dE,D,q,hr,t,d,c,bQ,ch,g,eL,b,r,iL,bM] [-26898796362,4468739564,69365793729,678518366,14238403904,32225808258,7900,11359282968,2925271645,2348504653,21695672356,1010773084,6772215829,18793358190,104869914964,79],p [b9,dE,t,fi,d,e,j,l,c,bQ,ch,g,ez,b,r,bM] [-961652571400,3373549100,5249751308500,37582376749,420000,3349086159200,1225388455400,1305680741505,603911246400,155520771000,124857209400,1153440808800,tJ,360041854200,999140562000,eX],p [b9,dE,D,hr,t,d,e,c,bQ,ch,g,ez,b,r,iL,bM] [-10375342302,1549936015,24332163041,6287827426,17079051952,3200,4010903457,4601228544,1184920160,951293024,8788120448,409427072,2743176032,7612499520,39685613877,32],p [b9,jF,z,jE,t,h,d,e,j,l,c,bQ,ch,fE,b,bM] [-448134356,32809307,270430105,124654692,3210391148,278663681,b2,3681336980,329466183,792458047,h3,hg,he,18369077,hX,2],p [b9,z,jE,t,d,e,j,l,c,bQ,ch,cl,fE,lY,b,bM] [-1475640296,172155114,qX,10418596812,br,11734298958,4119339,2591280922,xN,w9,tR,48567675,55107231,32809307,514345506,6],p [b9,z,D,b3,h,i,d,A,c,bQ,ch,lY,b,bq,yh,bM] [-3161835649,1760193648,6422968126,271525232,5090029552,220428924,br,496367360,xN,w9,tR,ly,514345506,7446631812,8214307572,6],p [b9,t,h,d,e,j,l,c,bQ,ch,g,yi,b,r,bq,bM] [jV,1624943182,fV,bu,1291514335,37473688,282407213,dQ,ej,eg,f6,hR,eH,fS,fr,1],p [b9,t,gI,h,d,e,j,l,c,bQ,ch,g,b,r,bq,bM] [jV,1624943182,hR,fV,bu,1291514335,37473688,858164033,dQ,ej,eg,f6,eH,fS,fr,1],p [b9,t,gJ,h,d,e,j,l,c,bQ,ch,g,b,r,bq,bM] [jV,1113159342,hR,fV,bu,523838575,wx,90488273,dQ,ej,eg,f6,eH,fS,fr,1],p [b9,t,fi,h,d,e,j,l,c,bQ,ch,g,fh,b,r,bM] [jV,1113159342,6397298,161681451,bu,523838575,421311568,58501783,dQ,ej,eg,f6,6397298,eH,fS,1],p [b9,t,gK,h,d,e,j,l,c,bQ,ch,g,b,r,bq,bM] [tb,3339478026,6397298,101206473,bI,1571515725,xP,399410779,dH,dh,dn,lM,fT,lH,wj,3],p [b9,t,hs,h,d,e,j,l,c,bQ,ch,g,b,r,bq,bM] [tb,3595369946,3198649,101206473,bI,2083299565,xP,655302699,dH,dh,dn,lM,fT,lH,fr,3],p [b9,t,gI,h,d,e,j,l,c,bQ,ch,g,b,r,iL,bM] [jV,1624943182,hR,161681451,bu,1291514335,37473688,858164033,dQ,ej,eg,f6,eH,fS,fr,1],p [b9,t,gJ,h,d,e,j,l,c,bQ,ch,g,b,r,iL,bM] [jV,1113159342,hR,161681451,bu,523838575,wx,90488273,dQ,ej,eg,f6,eH,fS,fr,1],p [b9,t,cs,fi,d,e,j,l,c,bQ,ch,g,fh,b,r,bM] [-454716892,2226318684,323362902,hR,b2,1047677150,519260234,440366468,h3,hg,he,387576077,hR,hX,314099769,2],p [b9,t,gK,h,d,e,j,l,c,bQ,ch,g,b,r,iL,bM] [tb,3339478026,6397298,357098393,bI,1571515725,xP,399410779,dH,dh,dn,lM,fT,lH,wj,3],p [b9,t,hs,h,d,e,j,l,c,bQ,ch,g,b,r,iL,bM] [tb,3595369946,3198649,229152433,bI,2083299565,xP,655302699,dH,dh,dn,lM,fT,lH,fr,3],p [b9,hr,t,cs,d,bO,e,c,bQ,ch,g,ym,b,r,bF,bM] [-454716892,383805878,2482274608,67406978,b2,64004,1559588998,h3,hg,he,515554039,f5,hX,442077731,135390352,2],p [b9,t,fi,h,d,e,j,l,c,bQ,ch,g,eL,b,r,bM] [-2500942906,13268320442,102356768,754928281,1100,7809359685,3227021688,3106479343,1581672312,407316305,327006977,3020916404,38383788,942966761,2616796710,11],p [b9,t,fi,h,d,e,j,l,c,bQ,ch,g,ez,b,r,bM] [-1136792230,6205526510,44781086,168677455,500,3898652475,1466828040,1507995535,lI,q1,oR,1373143820,19191894,428621255,1189453050,5],p [iK,dE,q,t,d,e,l,c,o,bQ,zl,g,rk,b,r,bM] [-648670014,f6,10854090449,3603555062,bu,16358720464,2471674877,dQ,f5,ej,eg,f6,f6,eH,fS,1],p [iK,q,t,d,bO,e,j,l,c,bQ,zl,g,lY,b,r,bM] [-554129378,1050307167,4107153786,bI,383837880,4157174412,112421064,15572899,dH,dh,dn,lM,f5,fT,lH,3]]
@[reducible] def c21:List FQ.C:=[p [iK,jF,z,t,d,bO,e,j,l,c,bQ,zl,cl,fE,b,bM] [-448134356,32809307,178748462,3210391148,b2,124654692,3373319002,142484145,700776404,h3,hg,he,278663681,18369077,hX,2],p [jF,z,D,jE,t,d,e,j,l,c,VH,bQ,Bz,yK,b,bM] [503926146,6055630041,6648813716,503926146,28825821120,2400,36056119568,2906556807,8277976247,3450921408,713469768,888690120,3761133496,qn,2057382024,24],p [BS,w,q,b3,h,y,i,f,o,bG,ba,fd,dg,bN,x,bt] [eg,102882594,1290311845,637888,1678842377,17158343,qn,bu,f5,1069437204,ej,652140122,dQ,548619640,134085069,1],p [b9,t9,w,J,b3,h,y,f,W,o,bG,iM,g,dg,fz,bt] [130396253,653282186,js,251026979,1427343660,3373038941,600094669,bI,dh,fx,1147228700,dn,f2,dH,1851757820,3],p [b9,w,q,b3,h,y,i,f,o,iM,ba,op,dg,fz,x,bt] [130396253,js,30598055,la,3152610017,600094669,f2,bI,fx,dn,dh,1800510886,dH,wi,j9,3],p [t9,J,b3,h,y,f,o,bG,ba,t0,g,VL,dg,fz,VM,bt] [1156798722,1477725868,1903124880,5640408484,514370418,d5,102356768,958126652,148115020,325751117,146952616,118911628,575153568,1897498812,js,4],p [bw,cs,h,i,f,c,o,eK,cl,BX,cz,zm,lO,b,bN,bt] [6815365776,2413531242,14440337877,661286772,1800,2588191056,460605456,9925220245,335166135,666517590,2698550368,535102326,88731750,1543036518,6802771992,18],p [gR,bw,zi,w,h,y,i,f,W,c,o,jT,B,b5,x,bt] [130396253,1135894296,wi,js,3122011962,600094669,f2,bI,dh,dH,fx,dn,1678370639,la,j9,3]]
@[reducible] def c22:List FQ.C:=[p [cW,z,t,b7,d,cf,e,j,l,c,bo,b8,U,cl,cv,cO,b6] [71059479,829984290,5263790052,q8,d5,281211644,5395687620,927826411,800758018,r6,432152084,ra,qJ,802384367,en,tt,4],p [z,o1,t,b7,d,cf,e,c,bo,b8,U,cv,hv,IW,b,bp,b6] [1561309178,1684853552,3447469230,q8,d5,496416673,3225695752,r6,1000627916,ra,qJ,oH,69032887,284237916,3005228216,5089110040,4],p [cW,z,D,t,b7,d,cf,e,j,l,c,bo,b8,U,J4,b,b6] [eF,ev,910466860,1623164634,cG,b2,eF,2435264686,779141453,640262011,cT,47954310,cM,cL,jq,dI,2],p [z,D,t,b7,d,e,j,c,bo,b8,U,cv,hz,hv,b,bp,b6] [1632368657,1086466129,2526808552,q8,d5,2612959483,921773867,r6,526898056,ra,qJ,en,23686493,f9,tt,2174558212,4],p [z,D,b7,i,d,e,A,c,bo,b8,U,hz,b,b1,jJ,x,b6] [lJ,6480610368,io,504365196,dt,1429882320,4269730212,i6,3853371931,i7,hV,oH,j7,10756797012,12453145692,2014196404,12],p [D,dC,t,b7,d,e,j,c,bo,b8,U,g,o5,b,r,bx,b6] [118352570,56787409,2527399024,cG,b2,1211770526,1447433489,cT,fR,cM,cL,cU,cP,dI,ev,396299598,2],p [z,D,t,b7,fI,d,l,c,bo,b8,U,g,b,r,b1,bp,b6] [qU,ii,1011742260,cG,cP,b2,864526046,cT,fR,cM,cL,209638709,dI,125577843,fU,1629231582,2],p [z,t,b7,g8,jM,i,d,e,j,A,c,bo,b8,U,b,b1,b6] [3645423145,1201925965,291766705,6349674,64331521,210152165,500,1204871890,833885430,2684544235,1172762880,543972945,119589735,68475430,1650468330,1993442370,5],p [z,q,dC,t,b7,dD,i,d,l,c,bo,b8,U,g,b,bp,b6] [852984092,ii,qx,587655090,cG,cP,15784547,b2,67149098,cT,fR,cM,cL,68276319,dI,1205144412,2],p [z,q,t,b7,fj,d,e,j,c,bo,b8,U,g,b,r,b1,b6] [1003869986,iS,qC,fW,dP,br,2424353212,2827343800,gU,lF,fO,fZ,1759911247,i0,1507728649,f9,6],p [z,q,t,b7,eQ,d,e,j,c,bo,b8,U,g,b,r,b1,b6] [876840852,qg,oA,io,dP,dt,4848706424,6785586720,i6,l8,i7,hV,4650721614,j7,4146356418,f9,12],p [t,b7,fk,d,j,l,c,bo,b8,U,g,eB,b,r,bx,bp,b6] [19227081990,tl,q7,2000,17409260380,2882998035,wZ,2175891780,x2,wu,xT,lC,xq,8371995450,3986884740,2544108670,20],p [q,t,b7,fI,d,e,j,l,c,bo,b8,U,g,b,r,b1,b6] [ii,2640973842,cG,cP,b2,1835219760,qU,1267483758,cT,fR,cM,cL,cU,dI,ev,fU,2],p [z,t,b7,g8,jM,i,d,j,A,c,bo,b8,U,b,b1,cy,b6] [3042987200,1201925965,291766705,6349674,64331521,210152165,500,1436321375,1479672345,1172762880,543972945,119589735,68475430,1650468330,1993442370,602435945,5],p [z,q,t,b7,dD,d,j,c,bo,b8,U,g,eB,b,r,cy,b6] [71926850,231927388,1510074722,cG,dP,b2,1487869192,cT,fR,cM,cL,849333561,dP,dI,765272695,427619267,2],p [q,t,b7,fj,d,e,j,c,bo,b8,U,g,b,r,b1,cy,b6] [iS,qC,fW,dP,br,416613240,qq,gU,lF,fO,fZ,qc,i0,q9,f9,1003869986,6],p [q,t,b7,eQ,d,e,j,c,bo,b8,U,g,b,r,b1,cy,b6] [qg,oA,io,dP,dt,3095024720,lJ,i6,l8,i7,hV,5527562466,j7,5023197270,f9,876840852,12],p [z,t,b7,g9,d,j,c,bo,b8,U,g,eB,b,r,bx,cy,b6] [4198179320,12781473340,tl,q7,2000,17705939720,wZ,2175891780,x2,wu,5014424790,lC,xq,4173816130,3986884740,3859289955,20],p [q,t,b7,fI,d,j,l,c,bo,b8,U,g,b,r,b1,bp,b6] [ii,1723363962,cG,cP,b2,qU,349873878,cT,fR,cM,cL,cU,dI,ev,fU,917609880,2],p [q,t,b7,g8,jM,d,j,c,bo,b8,U,g,b,r,b1,cy,b6] [2434389760,7272631450,hd,134418836,6943554,cY,6524227390,h1,oE,h2,gT,jd,qk,qw,1552494980,2422066770,10],p [z,q,t,b7,eR,d,j,c,bo,b8,U,g,eB,b,r,cy,b6] [71926850,231927388,1510074722,cG,dP,b2,1487869192,cT,fR,cM,cL,849333561,dP,dI,765272695,427619267,2],p [z,t,b7,ga,d,j,c,bo,b8,U,g,eB,b,r,bx,cy,b6] [31783024240,78584718050,7585934330,q7,13000,108346320190,30491834880,14143296570,3109333110,1780361180,28098902475,489253472,42912176580,22634946185,23667321480,23399812710,130],p [z,t,b7,gb,d,j,c,bo,b8,U,g,eB,b,r,bx,cy,b6] [58774510480,178940626760,16338935480,q7,28000,238893438760,65674721280,30462484920,6697025160,3834624080,70201947060,1261231724,92426226480,58433425820,46826669040,56277488700,280],p [z,t,b7,h,i,d,e,A,c,bo,b8,U,eB,b,yX,x,b6] [cU,189587801,er,449485866,en,bu,523731158,cU,eD,108794589,ec,e6,dP,i8,qx,212027585,1]]
@[reducible] def c23:List FQ.C:=[p [D,dC,t,b7,d,e,j,c,bo,b8,U,g,oc,b,r,bF,b6] [ii,qx,1792799502,cG,b2,704320640,514684168,cT,fR,cM,cL,cU,cP,dI,ev,338299924,2],p [t,b7,fk,d,e,j,l,c,bo,b8,U,g,cB,b,r,bx,b6] [45861655200,2334133640,507467713,4000,13655345500,34818520760,15782670405,9382103040,4351783560,956717880,547803440,18425208220,lC,13203746640,16743990900,9713224890,40],p [D,t,b7,fI,d,e,j,l,c,bo,b8,U,g,b,r,b1,b6] [ii,2640973842,cG,cP,b2,1835219760,qU,1782135926,cT,fR,cM,cL,cU,dI,ev,fU,2],p [D,t,b7,g8,d,e,j,l,c,bo,b8,U,g,b,r,b1,b6] [ii,1510074722,cG,cP,b2,138871080,1277071262,85787246,cT,fR,cM,cL,cU,dI,ev,fU,2],p [z,D,t,b7,dD,i,d,A,l,c,bo,b8,U,cB,b,bp,b6] [7023891941,2406499754,1111667145,641886751,oH,462334763,1100,3913919361,1079471113,2580078336,1196740479,263097417,150645946,42408717,3631030326,8324642946,11],p [z,D,t,b7,fj,i,d,e,A,l,c,bo,b8,U,b,b1,b6] [qq,iS,qC,fW,dP,252182598,br,8079040812,2134865106,4371300304,gU,lF,fO,fZ,i0,f9,6],p [z,D,t,b7,eQ,i,d,A,l,c,bo,b8,U,b,b1,bp,b6] [lJ,qg,981407520,io,dP,504365196,dt,4269730212,663559796,i6,l8,i7,hV,j7,f9,9209939932,12],p [z,t,b7,g9,N9,d,e,j,c,bo,b8,U,g,b,r,bx,b6] [6607923100,12781473340,tl,q7,lC,2000,4819487560,15296195940,wZ,2175891780,x2,wu,2604681010,xq,1764072350,3986884740,20],p [D,t,b7,g8,jM,d,j,l,c,bo,b8,U,g,b,r,b1,b6] [2434389760,7272631450,hd,134418836,6943554,cY,6524227390,12322990,h1,oE,h2,gT,jd,qk,qw,1552494980,10],p [D,t,b7,dD,d,e,j,l,c,bo,b8,U,g,cB,b,r,b6] [4812999508,18872620182,1283773502,226179824,2200,5203004020,14047783882,4760444236,5160156672,2393480958,526194834,301291892,10133864521,jr,7262060652,9209194995,22],p [D,t,b7,fj,d,e,j,l,c,bo,b8,U,g,b,r,b1,b6] [iS,qC,fW,dP,br,416613240,qq,540086518,gU,lF,fO,fZ,qc,i0,q9,f9,6],p [D,t,b7,eQ,d,e,j,l,c,bo,b8,U,g,b,r,b1,b6] [qg,oA,io,dP,dt,3095024720,lJ,2211072156,i6,l8,i7,hV,5527562466,j7,5023197270,f9,12],p [D,q,t,b7,eR,d,e,j,c,bo,b8,U,g,cB,b,r,b6] [52555272,4760444236,18872620182,1283773502,226179824,2200,5203004020,14047783882,5160156672,2393480958,526194834,301291892,10133864521,jr,7262060652,9209194995,22],p [z,t,b7,ga,d,e,j,c,bo,b8,U,g,cB,b,r,bx,b6] [94830375550,149619062490,14588335250,507467713,25000,64407559580,183681504760,58638144000,27198647250,5979486750,3423771500,20327175825,489253472,82523416500,9819567575,59438986280,250],p [z,D,t,b7,fI,d,e,l,c,bo,b8,U,g,b,r,b1,b6] [qU,ii,2640973842,cG,cP,b2,3258463164,2493757628,cT,fR,cM,cL,209638709,dI,125577843,fU,2],p [D,q,t,b7,dD,d,e,j,c,bo,b8,U,g,cB,b,r,b6] [52555272,4760444236,18872620182,1283773502,226179824,2200,5203004020,14047783882,5160156672,2393480958,526194834,301291892,10133864521,jr,7262060652,9209194995,22],p [D,q,t,b7,fj,d,e,j,c,bo,b8,U,g,b,r,b1,b6] [1003869986,540086518,qC,fW,dP,br,416613240,qq,gU,lF,fO,fZ,qc,i0,q9,f9,6],p [D,q,t,b7,eQ,d,e,j,c,bo,b8,U,g,b,r,b1,b6] [876840852,2211072156,oA,io,dP,dt,3095024720,lJ,i6,l8,i7,hV,5527562466,j7,5023197270,f9,12],p [z,t,b7,gb,d,j,c,bo,b8,U,g,cB,b,r,bx,bF,b6] [109152662320,332318306840,30343737320,507467713,52000,391394935820,121967339520,56573186280,12437332440,7121444720,130375044540,1261231724,171648706320,108519219380,121197246440,73885422860,520],p [t,b7,fk,d,e,j,l,c,bo,b8,U,g,cC,b,r,bx,b6] [33816422930,oZ,wK,dx,9371781420,27273527510,10604888555,qT,3263837670,qV,qv,13818906165,lC,9902809980,12557993175,7719782520,30],p [D,t,b7,dD,d,e,j,l,c,bo,b8,U,g,cC,b,r,b6] [2573260840,8963997510,hd,98953673,cY,3521603200,6385356310,2761415665,h1,oE,h2,gT,jd,42408717,qk,qw,10],p [z,D,t,b7,fj,i,d,A,l,c,bo,b8,U,b,b1,bp,b6] [qq,iS,490703760,fW,dP,252182598,br,2134865106,331779898,gU,lF,fO,fZ,i0,f9,4039520406,6],p [z,D,t,b7,eQ,i,d,e,A,l,c,bo,b8,U,b,b1,b6] [lJ,qg,oA,io,dP,504365196,dt,18419879864,4269730212,9873499728,i6,l8,i7,hV,j7,f9,12],p [z,t,b7,g9,d,e,j,c,bo,b8,U,g,cC,b,r,bx,b6] [11361430825,19172210010,oZ,wK,dx,10128323690,23234203145,qT,3263837670,qV,qv,2457475340,lC,9902809980,1196562350,7719782520,30]]
@[reducible] def c24:List FQ.C:=[p [q,t,b7,eR,d,e,j,l,c,bo,b8,U,g,cC,b,r,b6] [2573260840,8963997510,hd,98953673,cY,3521603200,6385356310,188154825,h1,oE,h2,gT,jd,42408717,qk,qw,10],p [z,t,b7,ga,d,e,j,c,bo,b8,U,g,cC,b,r,bx,b6] [75006606250,114101890270,11087134790,wK,19000,55603592500,144099075560,44564989440,20670971910,4544409930,2602066340,12513132795,489253472,62717796540,4527350525,48891955960,190],p [q,t,b7,dD,d,e,j,l,c,bo,b8,U,g,cC,b,r,b6] [2573260840,8963997510,hd,98953673,cY,3521603200,6385356310,188154825,h1,oE,h2,gT,jd,42408717,qk,qw,10],p [z,t,b7,gb,d,j,c,bo,b8,U,g,cC,b,r,bx,bF,b6] [83963586400,255629466800,23341336400,wK,40000,312230077420,93821030400,43517835600,9567178800,5478034400,100288495800,1261231724,132037466400,83476322600,102930433600,65081455780,d5],p [b7,h,d,I,c,eT,gi,b8,d4,iJ,cv,b,BR,B,bN,x,b6] [er,65402537,bu,355810851,eD,1885936481,141362390,ec,e6,l3,cP,i8,71059479,1697965266,2524472112,1252194602,1],p [b7,dM,h,d,c,gi,b8,d4,rY,cv,zC,b,B,bD,x,gd,b6] [er,2524472112,65402537,bu,eD,141362390,ec,e6,l3,cP,71059479,i8,1697965266,780654589,1252194602,2168661261,1],p [b7,dM,h,d,c,gi,b8,d4,ol,om,cv,zC,b,B,bD,gd,b6] [cG,2544555020,2635194278,b2,cT,fU,cM,cL,2504389204,411978643,eF,142118958,dI,3395930532,1561309178,4337322522,2],p [w,J,b3,dY,i,f,o,dZ,dp,g,iJ,jx,jw,g4,b,x,bW] [j1,321554574,1814875742,cG,qS,b2,eF,3351869332,cM,13822540,753467627,w8,cL,cT,j3,1068558612,2],p [DB,w,J,b3,dY,rb,h,i,f,o,zF,dp,g,g4,b,fz,bW] [1194473456,j1,447469418,1688960898,cG,23938419,2283310720,7280904,b2,eF,cL,cM,76779962,cT,j3,962922420,2],p [fA,bi,h,i,f,j,c,o,cl,zJ,zK,zL,lO,b,B,bF,bW] [1432027572,td,599705837,jq,b2,331693900,cT,eF,cU,cM,cL,cG,hU,dI,3395930532,qW,2],p [fA,cd,bi,w,h,i,f,c,o,cV,zJ,zK,zL,b,b5,x,bW] [716013786,1068215158,jY,hU,917920651,en,bu,eD,cP,1078697938,ec,e6,er,iW,cU,ls,1],p [y3,fA,DZ,w,dY,h,i,f,bO,c,o,y4,b,B,b5,x,bW] [-23938419,1432027572,w8,j1,cG,1835841302,jq,b2,cM,cT,eF,cL,j3,2136430316,1842520822,qW,2],p [cr,z,w,hm,q,dC,i,d,f,W,bO,c,o,eC,g,b,bj] [408406851,tz,40313373,419416248,85711729,209708124,2215757,bu,fs,fp,fu,dW,cQ,5087983,14013947,296362355,1],p [cr,z,w,hm,q,dC,i,d,f,W,bO,l,c,o,g,b,bj] [2430089174,iq,i3,2506321522,x5,1253160761,28558491,br,dj,dm,dl,15263949,ei,fb,68819733,hY,6],p [cr,D,w,hm,q,dC,d,f,W,bO,c,o,g,cB,b,r,bj] [193463529356,30458921367,16090738304,219614791384,37987351063,75268792052,24600,5259926244,2859458490,901097262,14790022332,946013814,38223677784,iq,66731490784,34231170600,246],p [cr,D,w,hm,q,dC,d,f,W,bO,c,o,g,cC,b,r,bj] [79303979962,12980310929,7163172438,86356363818,13434239221,33104422514,10200,2180945028,1185629130,373625694,6132448284,532650458,15848842008,287821697,27177751818,14193412200,102],p [z,q,t,M,d,j,l,c,N,bz,U,cv,hv,zQ,b,bp,bj] [256570948,512825228,26891339,dz,b2,147639748,109384833,di,199740637,dv,dB,iY,fM,54465600,eG,1311727465,2],p [cW,z,q,M,d,e,j,l,c,N,bz,U,zR,hv,b,bp,bj] [iY,lk,1186494040,dz,b2,663348638,299758512,17299738,di,25890621,dv,dB,32459408,iY,eG,x0,2],p [z,q,M,d,e,j,l,c,N,bz,U,cv,hz,hv,b,bp,bj] [270187348,1043864828,dz,b2,504489722,134023348,50721894,di,108964637,dv,dB,8114852,4538800,fM,eG,793962804,2],p [q,M,d,e,j,c,N,bz,U,g,hz,b,r,b1,jJ,bF,bj] [1877531694,es,bI,257906991,236543603,fQ,339803902,eh,e4,466142412,cQ,1010027184,417453300,867037476,1030021866,369772441,3],p [q,dC,t,M,d,j,l,c,N,bz,U,g,o5,b,r,bx,bj] [1340512826,718322111,1275337070,dj,br,3367598421,590120318,ei,wt,dm,dl,g2,dy,gY,g0,1762613002,6],p [q,t,M,fI,d,e,j,l,c,N,bz,U,g,b,r,b1,bj] [iO,903993764,dz,cQ,b2,1545300482,186898176,1164541350,di,g1,dv,dB,gu,eG,lk,fM,2],p [z,q,M,jM,d,j,l,c,N,bz,U,g,b,r,b1,bp,bj] [131343523,817062756,dz,cQ,b2,490179693,174578589,di,g1,dv,dB,179418085,eG,146958677,lo,34743684,2],p [z,q,dC,M,dD,d,j,l,c,N,bz,U,g,b,r,bp,bj] [22687263,iO,tL,dz,cQ,b2,218539043,283234849,di,g1,dv,dB,288074345,eG,255614937,578024984,2]]
@[reducible] def c25:List FQ.C:=[p [z,q,M,fj,i,d,e,A,l,c,N,bz,U,b,b1,bp,bj] [1212632088,3103125828,dj,ha,gG,br,2289140598,560694528,1450993546,ei,wt,dm,dl,gY,iZ,1408106172,6],p [z,D,M,eQ,d,j,l,c,N,bz,U,g,b,r,b1,bp,bj] [136123578,xk,wl,ha,dt,2289140598,6819098150,xz,xe,ty,43955964,1728446070,wR,1533689622,iZ,3250837384,12],p [z,q,M,i,d,j,l,c,N,bz,U,g,eB,b,bx,bp,bj] [294327913,491093976,dz,16025713,b2,979132863,65922329,di,g1,dv,dB,16433695,cQ,eG,lo,34743684,2],p [D,t,M,fI,d,e,j,l,c,N,bz,U,g,b,r,b1,bj] [iO,903993764,dz,cQ,b2,1545300482,186898176,2198916626,di,g1,dv,dB,gu,eG,lk,fM,2],p [z,q,M,g8,d,j,l,c,N,bz,U,g,b,r,b1,bp,bj] [22687263,iO,dz,cQ,b2,381523433,65922329,di,g1,dv,dB,288074345,eG,255614937,fM,x0,2],p [z,q,M,dD,d,j,l,c,N,bz,U,g,eB,b,r,bp,bj] [77015393,925719016,dz,ha,b2,435851563,93086394,di,g1,dv,dB,233746215,ha,eG,201286807,x0,2],p [z,q,M,fj,d,j,l,c,N,bz,U,g,b,r,b1,bp,bj] [68061789,3103125828,dj,ha,br,1144570299,306423247,ei,wt,dm,dl,864223035,gY,766844811,iZ,1408106172,6],p [q,t,M,eQ,d,e,j,l,c,N,bz,U,g,b,r,b1,bj] [xk,3250837384,wl,ha,dt,6229427612,2425264176,3727560300,xz,xe,ty,43955964,1864569648,wR,lb,iZ,12],p [q,dC,t,M,d,e,j,c,N,bz,U,g,oc,b,r,bp,bj] [iO,tL,228405584,dz,b2,411436642,241226306,di,g1,dv,dB,gu,cQ,eG,lk,349619400,2],p [z,q,M,fk,i,d,j,A,l,c,N,bz,U,cB,b,bx,bj] [12350102820,9691695200,1282908840,99970339,973782240,6000,35935968620,6054509160,9996600555,3607322520,2732531310,697428900,219779820,225998441,20200543680,19079578670,60],p [q,t,M,g8,d,e,j,l,c,N,bz,U,g,b,r,b1,bj] [iO,x0,dz,cQ,b2,893362922,404210696,512603790,di,g1,dv,dB,gu,eG,lk,fM,2],p [q,t,M,dD,d,e,j,l,c,N,bz,U,g,cB,b,r,bj] [11052159256,6032306044,470399908,86925008,2200,11239523522,4446317656,7431469980,1322684924,1001928147,255723930,80585934,3418377688,dy,7406866016,3061324200,22],p [z,q,M,g9,i,d,j,A,l,c,N,bz,U,cB,b,bx,bj] [6233995100,9127005840,855272560,99970339,649188160,4000,22624374560,37525880,4165141895,2404881680,1821687540,464952600,146519880,117342181,13467029120,10387077870,40],p [q,t,M,fj,d,e,j,l,c,N,bz,U,g,b,r,b1,bj] [3103125828,1408106172,dj,ha,br,2680088766,1212632088,1646467630,ei,wt,dm,dl,g2,gY,g0,iZ,6],p [q,t,M,eR,d,e,j,l,c,N,bz,U,g,cB,b,r,bj] [11052159256,6032306044,470399908,86925008,2200,11239523522,4446317656,7431469980,1322684924,1001928147,255723930,80585934,3418377688,dy,7406866016,3061324200,22],p [z,q,M,ga,i,d,j,l,c,N,bz,U,g,cB,b,bx,bj] [36404267210,56761441820,5131635360,99970339,3008003210,24000,132747137190,25990554760,14429290080,10930125240,2789715600,879119280,887125750,704053086,80802174720,60323060440,240],p [z,q,M,fI,d,j,l,c,N,bz,U,g,b,r,b1,bp,bj] [131343523,iO,dz,cQ,b2,55554653,391891109,di,g1,dv,dB,179418085,eG,146958677,fM,903993764,2],p [z,q,M,gb,i,d,j,A,l,c,N,bz,U,cB,b,bx,bj] [81041936300,118651075920,11118543280,99970339,8439446080,52000,292117462500,487836440,55646399720,31263461840,23681938020,6044383800,1904758440,1625418692,175071378560,134032308920,520],p [z,q,M,fk,i,d,j,A,l,c,N,bz,U,cC,b,bx,bj] [9161760145,9583068940,1069090700,45642209,811485200,5000,32583288995,2785439890,5505519950,3006102100,2277109425,581190750,183149850,225998441,16833786400,16276312960,50],p [z,q,t,M,jM,d,j,l,c,N,bz,U,g,b,r,b1,bj] [96599839,817062756,34743684,dz,cQ,b2,524923377,174578589,di,g1,dv,dB,214161769,eG,181702361,lo,2],p [D,t,M,dD,d,e,j,l,c,N,bz,U,g,cC,b,r,bj] [x7,ww,i1,38029691,cY,5553377210,2021053480,8631309475,ik,wY,hM,ia,1553808040,16298439,wD,1391511000,10],p [z,q,M,eQ,d,j,l,c,N,bz,U,g,b,r,b1,bp,bj] [136123578,xk,wl,ha,dt,2289140598,612846494,xz,xe,ty,43955964,1728446070,wR,1533689622,iZ,3250837384,12],p [z,q,M,g9,i,d,j,A,l,c,N,bz,U,cC,b,bx,bj] [4675496325,6845254380,xo,45642209,x3,dx,18728413635,28144410,2390467790,tS,1366265655,wJ,th,117342181,10100271840,8670374760,30],p [z,q,M,dD,d,j,l,c,N,bz,U,g,cC,b,r,bp,bj] [113436315,x7,i1,38029691,cY,1907617165,682744490,ik,wY,hM,ia,1440371725,16298439,wD,1278074685,ww,10]]
@[reducible] def c26:List FQ.C:=[p [z,q,M,eR,d,j,l,c,N,bz,U,g,cC,b,r,bp,bj] [113436315,x7,i1,38029691,cY,1907617165,682744490,ik,wY,hM,ia,1440371725,16298439,wD,1278074685,ww,10],p [z,q,M,ga,i,d,j,l,c,N,bz,U,g,cC,b,bx,bj] [27596555860,41984370460,3848726520,45642209,2549357860,18000,111001215540,14799228830,10821967560,8197593930,2092286700,659339460,371988860,704053086,60601631040,51109404380,180],p [z,q,M,gb,i,d,j,A,l,c,N,bz,U,cC,b,bx,bj] [62339951000,91270058400,8552725600,45642209,6491881600,40000,249712181800,375258800,32177185260,24048816800,18216875400,4649526000,1465198800,1625418692,134670291200,115604996800,d5],p [q,t,M,dD,d,e,j,l,c,N,bz,U,g,cC,b,r,bj] [x7,ww,i1,38029691,cY,5553377210,2021053480,3459433095,ik,wY,hM,ia,1553808040,16298439,wD,1391511000,10],p [q,t,M,eQ,d,j,l,c,N,bz,U,g,b,r,b1,bp,bj] [xk,136123578,wl,ha,dt,2425264176,612846494,xz,xe,ty,43955964,1864569648,wR,lb,iZ,3114713806,12],p [D,q,M,d,I,c,eT,gi,bz,d4,ff,cv,If,b,B,bN,bj] [87038727,262822975,fs,bu,93449088,dW,614843802,54328130,fp,fu,qA,cQ,27232800,h6,190013199,871414750,1],p [M,h,d,e,c,o,gi,bz,d4,ff,cv,b,t2,bD,x,gd,bj] [fs,194759448,bu,59211849,dW,6808200,20287130,fp,fu,qA,4057426,h6,599086750,270187348,121079727,369473662,1],p [w,J,ck,f,e,o,cb,d2,g,ff,jx,jB,d9,b,r,x,bJ] [i3,2620720260,dj,br,389695670,fb,3212288260,dm,g2,797497037,lf,dl,ei,hY,g0,3468891402,6],p [zV,w,J,b3,ck,rb,h,f,o,zW,d2,g,d9,b,fz,x,bJ] [1095662408,i3,561211390,lb,dj,19058087,57116982,br,fb,dl,dm,gG,ei,hY,1020963444,313720124,6],p [da,bi,w,J,f,j,c,o,g,lW,lX,iw,b,r,B,bF,bJ] [690847848,gj,fq,i2,bI,wM,fQ,dy,466142412,eh,e4,es,fc,417453300,iq,xu,3],p [da,bi,w,J,f,j,c,o,dq,lW,lX,iw,b,B,b5,bF,bJ] [690847848,gj,fq,i2,bI,wM,fQ,dy,fv,eh,e4,es,fc,iq,g2,xu,3],p [da,bi,q,f,c,o,eT,cl,lW,lX,Il,iw,b,B,bN,x,bJ] [230282616,29303976,436786710,bu,dW,cQ,469249118,gu,fp,fu,oV,fs,h6,103088191,fq,141361857,1],p [da,cd,bi,w,q,i,f,c,o,cV,lW,lX,iw,b,b5,x,bJ] [690847848,iq,gj,fq,i2,fv,bI,fQ,dy,1058312926,eh,e4,es,fc,g2,ie,3],p [ri,da,IB,w,q,ck,i,f,bO,c,o,yf,b,B,b5,x,bJ] [-19058087,1381695696,lf,i3,x5,dj,gG,br,dm,ei,fb,dl,hY,1726930182,1864569648,848171142,6],p [w,rm,bm,ck,h,y,i,f,cf,A,o,cb,jG,fd,d9,x,cc] [1557207073,2733545989,2348508518,qe,1673549896,276600238,q5,q6,385037471,1943724204,oQ,5566825328,r7,tm,oW,q3,5],p [w,rm,bm,ck,h,y,f,cf,o,cb,g,ff,jG,d9,r,x,cc] [xx,tx,5579901448,gk,8601265896,2059934108,gE,8214881976,fw,18453168688,1833750528,tm,gx,gC,981501288,8361644880,20],p [w,rm,bm,ck,h,y,f,cf,o,cb,dq,jG,fd,d9,B,x,cc] [1557207073,2733545989,tM,qe,1673549896,276600238,q6,1032945539,oQ,5566825328,q5,r7,tm,oW,647908068,q3,5],p [w,q,bm,ck,f,o,cb,dq,ff,cv,jx,jG,d9,B,bD,x,cc] [eW,1270951564,h7,eu,ep,266262257,22107727952,206750300,4163845723,76149811,tx,eb,em,6640082109,10340577965,4636237873,12],p [w,rm,bm,ck,h,y,f,cf,e,o,cb,dq,ff,jG,d9,x,cc] [xx,tx,6802401800,gk,8601265896,2059934108,gE,6992381624,1222500352,fw,18453168688,852249240,tm,gx,gC,8361644880,20],p [bi,w,q,b3,h,i,f,W,c,o,cb,Ae,hu,b,II,x,cc] [hF,ib,xc,ll,64823579,gl,gS,gW,jZ,fy,4511604464,hb,iV,h7,iV,hP,3],p [bi,w,q,b3,h,i,f,c,o,cb,d2,hn,hu,b,IJ,x,cc] [hF,ib,xc,ll,64823579,gl,gS,jZ,fy,4511604464,hb,gW,iV,h7,iV,hP,3],p [bi,w,q,b3,h,i,f,c,o,cb,hn,Af,hu,b,IK,x,cc] [hF,ib,xc,ll,64823579,gl,gS,jZ,fy,4511604464,gW,hb,iV,h7,iV,hP,3],p [bi,o0,w,q,b3,h,i,f,o,jC,hu,d9,IM,b,IN,x,cc] [hF,hb,ib,xc,ll,64823579,gl,gS,fy,451274700,iV,jZ,gW,h7,1268914322,hP,3],p [bi,g5,o0,w,b3,cs,h,f,o,jC,eK,cl,g,dr,rn,b,cc] [hF,-1015327524,hb,ib,379101480,hP,1138382698,gS,fy,451274700,1608420211,586028913,gl,gW,282035430,h7,3]]
@[reducible] def c27:List FQ.C:=[p [gH,o0,cs,h,i,f,j,o,d0,cl,dr,rn,lO,b,B,bN,cc] [-225664384,112814172,2508493464,1621661667,255674772,26364912,2697717534,oY,676885016,1051931463,346796352,564070860,135980841,1536728202,10292804172,1509805230,6],p [gH,cd,bi,o0,w,h,i,f,o,cV,d0,dr,rn,b,b5,x,cc] [-112832192,3595941902,hF,hb,ib,2978658343,gl,gS,fy,3448695856,338442508,gW,282035430,h7,ll,hP,3],p [bi,o0,w,b3,cs,h,f,o,eK,cl,g,rh,dr,rn,d9,b,cc] [hF,hb,ib,379101480,hP,1138382698,gS,fy,1608420211,586028913,gl,451274700,gW,282035430,564052824,h7,3],p [A5,bA,bm,hl,f0,y,i,f,W,e,c,o,cb,IO,g,x,cc] [411420657,-2794429296,1287011784,177363056,1507417512,1990349556,60246984,cI,cK,454812384,cH,hK,2407808928,cN,110202864,164911464,4],p [ye,bA,bm,f0,ck,y,i,f,cf,e,c,o,cb,Ah,IP,x,cc] [411420657,-2971792352,1360480360,1507417512,cK,1990349556,oX,cI,103894480,528280960,cH,hK,2762535040,cN,354726112,519637576,4],p [ye,bA,w,bm,ck,h,y,i,f,A,c,o,cb,Ah,IQ,x,cc] [258592589,-2054823944,1201761376,2054823944,cK,2424385920,177275908,oX,cI,2083030752,cH,hK,928598224,cN,1173554568,498774408,4],p [A6,bA,bm,f0,h,y,i,f,W,e,c,o,cb,d2,g,x,cc] [1879740229,-13794783424,6612421976,xx,1418904448,9242295556,567279504,gE,gk,1032520528,gC,fw,11684318528,gx,284969736,1179283432,20],p [ri,bA,bm,f0,ck,h,y,i,f,e,c,o,cb,IR,g,x,cc] [1879740229,-13794783424,6612421976,xx,gk,1418904448,9242295556,567279504,gE,1032520528,gC,fw,11684318528,gx,284969736,1179283432,20],p [hq,da,bA,d3,cW,q,J,bm,b3,f,W,c,ro,cv,b,bl,cc] [-8203162563,40763933184,34459403812,14196080354,643724046,7612193154,1706404406,10690122086,827481882,158189472,2080778112,12183930288,676885032,383512158,9220369212,10230155876,36],p [hq,da,bA,q,f,W,e,c,ro,g,Ai,rp,b,r,x,bl,cc] [-2738924637,13612175680,2034513344,hZ,ep,eu,18270128176,em,eb,lD,322453004,oY,eW,lA,4372080920,9142655564,12],p [hq,da,bA,d3,J,f,W,c,ro,g,fe,yn,b,r,x,bl,cc] [-2738924637,13612175680,8833550346,3515203562,hZ,ep,eu,em,eb,lD,115685061,oY,eW,lA,10081315864,5511766941,12],p [hq,da,bA,d3,q,J,f,W,e,c,ro,g,yo,yp,b,r,cc] [-1483661659,7581054720,11338769064,4569383268,697233648,10402616052,cI,cK,4237980252,cH,cN,gq,2940067520,hK,cZ,gp,4],p [da,bA,d3,cW,q,bm,ck,i,f,e,c,IS,A7,b,x,bl,cc] [8133582592,5363708424,3034245812,qm,8098574748,qu,eu,lx,ep,5180875260,em,eb,1711688433,eW,1640329048,3396616944,12],p [da,bA,d3,cW,q,bm,ck,i,f,e,c,Ad,A8,b,x,bl,cc] [8133582592,5363708424,3034245812,qm,8098574748,qu,eu,lx,ep,5180875260,em,eb,1711688433,eW,1640329048,3396616944,12],p [A9,bA,g5,d3,bm,f0,ck,h,y,i,f,o,yq,g,x,bl,cc] [-17698563680,zp,-14214585336,2941392479,14195842308,7188050079,2427574464,18459761106,3619002744,1655921196,184554384,1198442238,789699204,133802208,7430011690,7275396645,42],p [gH,bA,d3,bm,f0,ck,h,y,i,f,o,yq,d0,g,x,bl,cc] [-12960368568,zp,2941392479,14195842308,7188050079,2427574464,18459761106,3619002744,1655921196,184554384,1198442238,789699204,4738195112,133802208,7430011690,7275396645,42],p [bA,d3,bm,f0,ck,h,y,i,f,o,yq,g,Aa,rh,x,bl,cc] [zp,2941392479,14195842308,7188050079,2427574464,18459761106,3619002744,1655921196,184554384,1198442238,789699204,133802208,3483978344,14214585336,7430011690,7275396645,42],p [dc,z,D,q,bc,i,e,I,bv,bh,b4,IT,b,bq,IU,bs,bb] [-958665433,648329498,2103652866,468055752,oD,qs,515129984,lL,qM,qR,346709651,18635400,840628120,2103684866,2103684866,628484541,2],p [cA,D,iy,cw,bc,i,e,j,I,bv,bh,b4,IY,b,bx,bs,bb] [cu,247659816,174359910,4976773912,bU,bV,2376608380,2937862726,bT,bR,bS,cD,dA,ci,907781820,cR,4],p [dc,D,ds,bc,yr,i,e,j,l,I,bv,bh,b4,b,bq,bs,bb] [cu,dF,5325493732,bU,dA,bV,3981829840,oO,3772280640,bT,bR,bS,cD,ci,jh,cR,4],p [dc,z,q,ds,bc,o2,i,e,j,I,bv,bh,b4,b,bq,bs,bb] [cu,737532996,dF,h4,bU,dA,bV,2102523832,1677250000,bT,bR,bS,1028920502,ci,jh,697971082,4],p [cA,q,iy,cw,bc,jH,i,e,j,l,I,bv,bh,b4,b,bs,bb] [cu,dF,838593000,3648307732,bU,dA,bV,1745581840,1576189996,939653004,bT,bR,bS,cD,ci,cR,4],p [dc,q,ds,bc,o3,i,e,j,I,bv,bh,b4,b,bq,bF,bs,bb] [cu,dF,h4,bU,r4,bV,lE,1863604000,bT,bR,bS,cD,ci,qo,551178996,cR,4],p [dc,z,q,ds,bc,rr,i,e,j,I,bv,bh,b4,b,bq,bs,bb] [cu,178470996,dF,wH,bU,4658850,bV,1729815832,2236312000,bT,bR,bS,1587982502,ci,tX,1257033082,4]]
@[reducible] def c28:List FQ.C:=[p [cA,cw,bc,ys,i,j,l,I,bv,bh,b4,hw,b,hx,bx,bs,bb] [zn,37632047210,2174580360,lu,8090627680,36075422680,3836229025,16223536960,1263858040,1348437280,17664534980,tD,16812562400,3695297390,8572518180,14355040780,40],p [cA,z,cw,bc,yt,i,j,I,bv,bh,b4,hw,b,bx,cy,bs,bb] [zn,8603715340,24928660960,2174580360,lu,8090627680,35671049160,16223536960,1263858040,1348437280,9060819640,tD,16812562400,8572518180,8462783705,5751325440,40],p [cA,z,cw,bc,yu,i,j,I,bv,bh,b4,hw,b,bx,cy,bs,bb] [-21036848660,17207430680,49857321920,4349160720,lu,16181255360,63142756500,32447073920,2527716080,2696874560,18121639280,708156909,33625124800,8945694540,18975402865,11502650880,80],p [cA,z,cw,bc,yv,i,j,I,bv,bh,b4,hw,b,bx,cy,bs,bb] [-68369758145,64123491530,153836954420,14134772340,lu,52589079920,219562806810,105452990240,8215077260,8764842320,50695985840,1174100454,109281655600,51621697260,51933340900,29184273540,260],p [cA,z,cw,bc,yw,i,j,I,bv,bh,b4,hw,b,bx,cy,bs,bb] [-147257940620,120452014760,349001253440,30444125040,lu,113268787520,482996004600,227129517440,17694012560,18878121920,126851474960,2907262908,235375873600,103616570880,122578642780,80518556160,560],p [dc,q,ds,bc,yr,i,e,j,l,I,bv,bh,b4,b,bq,bs,bb] [cu,dF,5325493732,bU,dA,bV,3981829840,oO,2616839004,bT,bR,bS,cD,ci,jh,cR,4],p [dc,q,ds,bc,o2,yx,i,j,I,bv,bh,b4,b,bq,cy,bs,bb] [zu,5149750340,14191312980,tg,248158108,31372892,wS,12701372820,xJ,xl,xt,8832267490,xM,3422767840,4942580660,7177520390,20],p [cA,q,cw,bc,jH,i,e,j,I,bv,bh,b4,hw,b,cy,bs,bb] [cu,596379636,h4,bU,qd,bV,68395840,2973844996,bT,bR,bS,cD,qd,ci,877298496,cR,4],p [dc,q,ds,bc,o3,i,e,j,I,bv,bh,b4,b,bq,cy,bs,bb] [cu,dF,h4,bU,r4,bV,lE,eV,bT,bR,bS,cD,ci,qo,551178996,cR,4],p [dc,q,ds,bc,rr,i,e,j,I,bv,bh,b4,b,bq,cy,bs,bb] [cu,dF,wH,bU,4658850,bV,1372873840,eV,bT,bR,bS,cD,ci,tX,178470996,cR,4],p [cA,z,cw,bc,h,i,e,A,I,o,bv,bh,hw,b,yX,x,bb] [cu,eE,852997732,bU,1639868364,bV,2065334196,eE,bT,ft,bR,bS,dA,ci,1677186000,838529000,4],p [cA,z,D,iy,cw,bc,i,e,I,o,bv,bh,b4,IZ,b,hx,bb] [cu,1576189996,dF,838593000,2492802096,bU,bV,2586950560,bT,140685918,bR,bS,190263502,dA,ci,1155505636,4],p [cA,cw,bc,ys,i,e,j,l,I,bv,bh,b4,iz,b,bx,bs,bb] [-21036848660,88618485560,4349160720,969029091,16181255360,23726884100,72150845360,27736120095,32447073920,2527716080,2696874560,35329069960,tD,33625124800,21617883630,28710081560,80],p [dc,D,ds,bc,o2,i,e,j,l,I,bv,bh,b4,b,bq,bs,bb] [cu,dF,h4,bU,dA,bV,lE,eV,417908640,bT,bR,bS,cD,ci,jh,cR,4],p [cA,D,cw,bc,jH,i,e,j,l,I,bv,bh,b4,iz,b,bs,bb] [zo,11032671996,38454199052,2392038396,447249600,8899690448,14169842240,26562612956,12144332040,17845890656,1390243844,1483281008,19430988478,gn,18493818640,15790544858,44],p [dc,D,ds,bc,o3,i,e,j,l,I,bv,bh,b4,b,bq,bs,bb] [cu,dF,h4,bU,r4,bV,lE,eV,604262640,bT,bR,bS,cD,ci,qo,cR,4],p [dc,D,ds,bc,rr,i,e,j,l,I,bv,bh,b4,b,bq,bs,bb] [cu,dF,wH,bU,4658850,bV,1372873840,eV,976970640,bT,bR,bS,cD,ci,tX,cR,4],p [cA,z,cw,bc,yt,J1,i,j,I,bv,bh,b4,b,bx,bF,bs,bb] [zn,8603715340,24928660960,2174580360,lu,tD,8090627680,30935638180,16223536960,1263858040,1348437280,9060819640,16812562400,8572518180,4735410980,5751325440,40],p [dc,D,q,ds,bc,o2,i,e,j,I,bv,bh,b4,b,bq,bs,bb] [cu,737532996,417908640,h4,bU,dA,bV,lE,eV,bT,bR,bS,cD,ci,jh,cR,4],p [cA,q,cw,bc,jH,i,e,j,I,bv,bh,b4,iz,b,hx,bs,bb] [zo,11032671996,37342539008,2392038396,447249600,8899690448,11946522152,26562612956,17845890656,1390243844,1483281008,19430988478,gn,18493818640,1111660044,15790544858,44],p [dc,D,q,ds,bc,o3,i,e,j,I,bv,bh,b4,b,bq,bs,bb] [cu,551178996,604262640,h4,bU,r4,bV,lE,eV,bT,bR,bS,cD,ci,qo,cR,4],p [dc,D,q,ds,bc,rr,i,e,j,I,bv,bh,b4,b,bq,bs,bb] [cu,178470996,976970640,wH,bU,4658850,bV,1372873840,eV,bT,bR,bS,cD,ci,tX,cR,4],p [cA,q,cw,bc,yu,i,e,j,I,bv,bh,b4,iz,b,hx,bs,bb] [zo,11032671996,37342539008,2392038396,447249600,8899690448,11946522152,26562612956,17845890656,1390243844,1483281008,19430988478,gn,18493818640,1111660044,15790544858,44],p [cA,z,cw,bc,yv,i,j,I,bv,bh,b4,iz,b,bx,bF,bs,bb] [-131480304125,126927023570,292227680180,27182254500,969029091,101132846000,371134684070,202794212000,15798225500,16855466000,93879663680,1174100454,210157030000,132689199960,69164566780,52510986180,500]]
@[reducible] def c29:List FQ.C:=[p [cA,z,cw,bc,yw,i,j,I,bv,bh,b4,iz,b,bx,bF,bs,bb] [-273479032580,223696598840,648145184960,56539089360,969029091,210356319680,789790278140,421811960960,32860309040,35059369280,235581310640,2907262908,437126622400,271342196280,157041094540,149534461440,1040],p [cA,cw,bc,ys,i,e,j,l,I,bv,bh,b4,hy,b,bx,bs,bb] [zu,21657638360,tg,229832697,wS,5186246480,19031677400,5877941085,xJ,xl,xt,8832267490,49698303,xM,5777208180,7177520390,20],p [dc,z,D,ds,bc,yx,i,e,j,A,I,o,bv,bh,b,bq,bb] [cu,2936463360,37317636,852997732,bU,dA,bV,909764560,596443636,2340019724,bT,ft,bR,bS,ci,1677186000,4],p [cA,D,cw,bc,jH,i,e,j,l,I,bv,bh,b4,hy,b,bs,bb] [cu,dF,3648307732,bU,39134340,bV,1745581840,eV,1340360940,bT,bR,bS,cD,16771860,ci,cR,4],p [cA,z,cw,bc,yt,i,j,I,bv,bh,b4,hy,b,bx,bF,bs,bb] [zu,4301857670,12464330480,tg,229832697,wS,15716310605,xJ,xl,xt,4530409820,49698303,xM,5777208180,3610163065,2875662720,20],p [dc,D,ds,bc,yr,i,j,l,I,bv,bh,b4,b,bq,rs,bs,bb] [cu,dF,3334578812,bU,dA,bV,oO,1781365720,bT,bR,bS,cD,ci,jh,1990914920,cR,4],p [dc,z,D,ds,bc,yx,i,e,A,I,o,bv,bh,b,bq,rs,bb] [cu,eE,37317636,256554096,bU,dA,bV,909764560,eE,bT,ft,bR,bS,ci,1677186000,596443636,4],p [cA,q,cw,bc,jH,i,e,j,I,bv,bh,b4,hy,b,hx,bs,bb] [cu,dF,3463388428,bU,39134340,bV,1375743232,eV,bT,bR,bS,cD,16771860,ci,184919304,cR,4],p [dc,z,q,ds,bc,o3,i,e,A,I,o,bv,bh,b,bq,rs,bb] [cu,eV,dF,1225641732,bU,r4,bV,1729815832,oO,bT,ft,bR,bS,ci,qo,1863604000,4],p [cA,q,cw,bc,yu,i,e,j,I,bv,bh,b4,hy,b,hx,bs,bb] [cu,dF,3463388428,bU,39134340,bV,1375743232,eV,bT,bR,bS,cD,16771860,ci,184919304,cR,4],p [cA,z,cw,bc,yv,i,j,I,bv,bh,b4,hy,b,bx,bF,bs,bb] [-99925031135,95525257550,223032317300,20658513420,689498091,76860962960,292864084070,154123601120,12006651380,12810154160,72287824760,1174100454,159719342800,109766955420,60548953840,40847629860,380],p [dc,z,q,ds,bc,o2,i,e,A,I,o,bv,bh,b,bq,rs,bb] [cu,eV,dF,1411995732,bU,dA,bV,2102523832,oO,bT,ft,bR,bS,ci,jh,1677250000,4],p [cA,z,cw,bc,yw,i,j,I,bv,bh,b4,hy,b,bx,bF,bs,bb] [-210368486600,172074306800,498573219200,43491607200,689498091,161812553600,633249078140,324470739200,25277160800,26968745600,181216392800,2907262908,336251248000,231088327200,139809868660,115026508800,800],p [cA,rt,z,bm,cw,bc,i,e,j,l,I,bv,bh,cl,Ak,b,bb] [-1378304073,29075045,61894424,442761820,7284263572,bU,bV,8428602552,1073235723,2284955088,bT,bR,bS,626729569,r0,ci,4],p [cA,rt,z,D,q,bc,e,I,db,bv,rq,Al,Am,b,hx,bF,bb] [-4629380818,wT,11095145118,17213250027,1530933119,1304748216,695621822,9734122176,4854376608,758314824,809062368,wT,r0,10087537440,21017595042,4292730888,24],p [rt,z,D,q,bc,i,e,I,bv,rq,J2,Al,Am,b,hx,bF,bb] [wT,11095145118,17213250027,1530933119,1304748216,4854376608,695621822,9734122176,758314824,809062368,4629380818,wT,r0,10087537440,21017595042,4292730888,24],p [fF,rt,D,gL,ru,iy,bc,cx,i,I,bh,b4,b,B,x,bs,bb] [5931906427,f7,2277889976,3201058132,25922372240,13128904720,et,ek,ed,eo,el,xa,1842710588,5037303276,13898567008,wU,12],p [fF,gL,ru,iy,bc,cx,h,i,I,bh,b4,hw,b,B,x,bs,bb] [5931906427,2530183732,31289367440,13128904720,et,ek,2418230824,ed,eo,el,xa,gn,2513584988,9998690852,15673301184,wU,12],p [fF,gL,ru,iy,bc,cx,h,i,I,bh,b4,iz,b,B,x,bs,bb] [6910264927,h4,34084677440,10333594720,et,ek,1300106824,ed,eo,el,xa,gn,1954522988,7762442852,15673301184,wU,12],p [fF,gL,ru,iy,bc,cx,h,i,I,bh,b4,hy,b,B,x,bs,bb] [7050030427,3648307732,33525615440,10892656720,et,ek,181982824,ed,eo,el,xa,gn,1395460988,5526194852,15673301184,wU,12],p [fF,bc,cx,h,i,I,eT,gi,bh,o4,Ak,b,B,bN,x,J9,bb] [139765500,54364509,31596451,382013991,202265692,405588424,1566270684,139765500,33710932,324164749,qd,420314060,1676618815,2169966433,912060933,29075045,1],p [Jf,q,b3,cx,h,d,c,o,db,dd,Aq,gM,b,bN,x,bY] [33710932,1286172499,390446316,54364509,1120396941,202265692,qd,r0,1354136556,31596451,hh,405588424,420314060,ih,300625632,1],p [eA,q,b3,cx,Ji,d,c,o,db,dd,eM,b4,Aq,gM,b,x,bY] [ld,1989306696,10245632156,et,ih,ed,f7,816303844,20191882136,ek,el,176544416,12569842720,eo,3072646988,3607507584,12],p [As,At,eA,J,b3,h,d,f,c,db,dd,eM,b4,gM,b,Au,bY] [hH,7229421968,ld,3621914384,8613024468,14202450408,ed,et,f7,392617448,ek,el,g3,eo,3072646988,5340420752,12]]
@[reducible] def c30:List FQ.C:=[p [fG,hA,eA,cs,h,d,I,c,o,Jt,eK,cl,b4,Ju,Jv,b,bY] [4907432196,te,xW,tT,w6,tq,2433530544,gn,tO,w2,wy,tA,wA,tZ,wB,tF,6],p [bK,eO,D,t,bf,d,e,l,c,o,bB,bn,g,hv,b,r,bd] [-3085602523,du,56485443542,15035995408,co,cp,81409513186,68657635212,cn,eY,cq,cm,du,du,cJ,e5,4],p [bK,z,D,bf,i,d,e,j,A,c,bB,bn,hz,b,b1,jJ,bd] [-1121308880,1255144190,1796571441,119528685,189626958,496021335,445918942,110656885,481600435,1005961221,54831873,82670172,cS,1557483522,2127887136,2459330571,3],p [bK,D,t,bf,d,e,j,l,c,bB,bn,g,o5,b,r,bx,bd] [dO,1069654848,jb,co,cp,3363797692,tU,1237311358,cn,cq,cm,du,d6,cJ,e5,f8,4],p [bK,D,t,bf,fI,d,e,j,l,c,bB,bn,g,b,r,b1,bd] [dO,hS,jb,co,d6,cp,3805722272,937218940,3667896548,cn,cq,cm,du,cJ,e5,f8,4],p [bK,D,t,bf,g8,d,e,j,l,c,bB,bn,g,b,r,b1,bd] [dO,hS,lg,co,d6,cp,1154174792,tU,1016349068,cn,cq,cm,du,cJ,e5,f8,4],p [bK,D,dC,t,bf,dD,d,e,j,l,c,bB,bn,g,b,r,bd] [dO,hS,qP,2837182848,co,d6,cp,2038023952,1158181230,2342122808,cn,cq,cm,du,cJ,e5,4],p [bK,D,t,bf,fj,d,e,j,l,c,bB,bn,g,b,r,b1,bd] [ta,4534738284,xy,h9,cS,gX,3462524376,xd,3490971784,h8,gZ,h5,qt,jj,qj,hi,12],p [bK,D,t,bf,eQ,d,e,j,l,c,bB,bn,g,b,r,b1,bd] [oz,xS,oU,r9,cS,qr,tf,10926408600,8749641888,qZ,qz,qO,xK,oL,xp,hi,24],p [bK,z,t,bf,h,i,d,j,A,c,bB,bn,eB,b,bx,cy,bd] [dO,1946400638,627559948,co,698043472,f4,cp,3410064102,1187884016,cn,cq,cm,d6,cJ,tv,1421339492,4],p [bK,q,t,bf,fI,d,e,j,l,c,bB,bn,g,b,r,b1,bd] [dO,hS,jb,co,d6,cp,3805722272,937218940,2156317120,cn,cq,cm,du,cJ,e5,f8,4],p [bK,q,t,bf,g8,d,e,j,c,bB,bn,g,b,r,b1,cy,bd] [dO,hS,lg,co,d6,cp,1154174792,tU,cn,cq,cm,du,cJ,e5,f8,495230360,4],p [bK,q,t,bf,dD,d,e,j,c,bB,bn,g,eB,b,r,cy,bd] [dO,1069654848,lg,co,cS,cp,712250212,2262992680,cn,cq,cm,du,cS,cJ,e5,605711505,4],p [bK,q,t,bf,fj,d,e,j,c,bB,bn,g,b,r,b1,cy,bd] [ta,4534738284,xy,h9,cS,gX,3462524376,xd,h8,gZ,h5,qt,jj,qj,hi,1043766500,12],p [bK,q,t,bf,eQ,d,e,j,c,bB,bn,g,b,r,b1,cy,bd] [oz,xS,oU,r9,cS,qr,tf,10926408600,qZ,qz,qO,xK,oL,xp,hi,319834680,24],p [bK,z,t,bf,h,i,d,e,A,c,bB,bn,eB,b,yX,x,bd] [dO,i5,627559948,co,698043472,f4,cp,1517033244,i5,cn,cq,cm,d6,cJ,tv,662822870,4],p [bK,D,dC,t,bf,d,e,j,l,c,bB,bn,g,oc,b,r,bd] [dO,hS,qP,2837182848,co,cp,2038023952,1158181230,353462198,cn,cq,cm,du,d6,cJ,e5,4],p [bK,bf,fk,d,j,c,bB,bn,g,cB,b,r,bx,B,bF,bp,bd] [jX,gD,154108862,gv,6760287380,gB,gw,gA,jl,66853428,l2,xf,6889362860,28821783100,13041601600,12792371580,20],p [bK,D,t,bf,fI,d,e,l,c,bB,bn,g,b,r,b1,bF,bd] [dO,hS,jb,co,d6,cp,3805722272,4605115488,cn,cq,cm,du,cJ,e5,f8,937218940,4],p [bK,D,t,bf,g8,d,e,l,c,bB,bn,g,b,r,b1,bF,bd] [dO,hS,lg,co,d6,cp,1154174792,2837417168,cn,cq,cm,du,cJ,e5,f8,tU,4],p [bK,q,t,bf,dD,d,e,j,l,c,bB,bn,g,cB,b,r,bd] [tc,15301599968,29883237588,tQ,353539664,xA,18440942252,20031749100,1844221610,tB,xG,tp,tC,tu,wd,tn,44],p [bK,D,t,bf,fj,d,e,l,c,bB,bn,g,b,r,b1,bF,bd] [ta,4534738284,xy,h9,cS,gX,3462524376,8954176084,h8,gZ,h5,qt,jj,qj,hi,xd,12],p [bK,q,t,bf,eQ,d,e,j,c,bB,bn,g,b,r,b1,bF,bd] [oz,xS,oU,r9,cS,qr,tf,10606573920,qZ,qz,qO,xK,oL,xp,hi,319834680,24],p [bK,bf,g9,d,j,c,bB,bn,g,cB,b,r,bx,B,bF,bp,bd] [jX,gD,154108862,gv,6760287380,gB,gw,gA,jl,66853428,l2,xf,6889362860,25739605860,16123778840,6628017100,20]]
@[reducible] def c31:List FQ.C:=[p [bK,D,t,bf,dD,d,e,l,c,bB,bn,g,cB,b,r,bF,bd] [tc,15301599968,29883237588,tQ,353539664,xA,18440942252,37177570678,tB,xG,tp,tC,tu,wd,tn,20031749100,44],p [bK,D,t,bf,eQ,d,e,l,c,bB,bn,g,b,r,b1,bF,bd] [oz,xS,oU,r9,cS,qr,tf,19676050488,qZ,qz,qO,xK,oL,xp,hi,10926408600,24],p [bK,D,t,bf,eR,d,e,l,c,bB,bn,g,cB,b,r,bF,bd] [tc,15301599968,29883237588,tQ,353539664,xA,18440942252,37177570678,tB,xG,tp,tC,tu,wd,tn,20031749100,44],p [bK,bf,ga,d,j,c,bB,bn,g,cB,b,r,bx,B,bF,bp,bd] [-102826230375,19921447500,616435448,82670222500,174400994670,167660203500,9138645500,13778362000,169057328750,1825444562,259580587000,137452835750,170692982880,643490146500,394618483590,153371718540,500],p [bK,bf,gb,d,j,c,bB,bn,g,cB,b,r,bx,B,bF,bp,bd] [-53469639795,10359152700,154108862,42988515700,87113191630,87183305820,4752095660,7164748240,87909810950,1023203426,134981905240,71475474590,88020628560,334614876180,207297491990,86164222300,260],p [bK,jL,cd,dN,bf,h,i,d,I,c,cV,bB,bn,cB,b,b5,bd] [dO,3535396640,5147921172,3995300078,co,1325603420,f4,cp,1140138372,cn,7751723008,cq,cm,d6,cJ,i5,4],p [bK,z,bf,fk,h,i,d,j,A,l,c,bB,bn,b,b1,gd,bd] [dO,3015885166,co,d6,2651377160,f4,cp,2084290362,3326853072,1009245698,cn,cq,cm,cJ,f8,jb,4],p [bK,z,bf,g9,h,i,d,e,j,A,c,bB,bn,b,b1,gd,bd] [dO,2890488628,co,d6,883678840,f4,cp,633056084,1325837740,3076059996,cn,cq,cm,cJ,f8,lg,4],p [bK,z,bf,eR,h,i,d,cf,j,A,l,c,bB,bn,b,gd,bd] [dO,wm,co,d6,1325603420,f4,cp,tv,758516622,2443003912,567321118,cn,cq,cm,cJ,jb,4],p [bK,z,bf,ga,h,i,d,e,j,A,c,bB,bn,b,b1,gd,bd] [ta,8229541304,h9,cS,2651036520,758507832,gX,1015319092,4419437800,8344330828,h8,gZ,h5,jj,hi,xy,12],p [bK,z,bf,gb,h,i,d,e,j,A,c,bB,bn,b,b1,gd,bd] [oz,16459082608,r9,cS,7069771360,1517015664,qr,2030638184,10606573920,16688661656,qZ,qz,qO,oL,hi,oU,24],p [bK,z,bf,fk,i,d,j,A,l,c,bB,bn,cC,b,bx,bp,bd] [jX,14188046790,gD,131824386,1264179720,gv,7396600270,14851507280,143643770,gB,gw,gA,89137904,l2,xC,11900992540,20],p [bK,D,t,bf,dD,d,e,j,l,c,bB,bn,g,cC,b,r,bd] [jX,xC,14185914240,gD,154673603,gv,10190119760,9105340500,8727623125,gB,gw,gA,jl,66288687,l2,xf,20],p [bK,z,bf,g9,i,d,e,j,A,c,bB,bn,cC,b,bx,bp,bd] [jX,16680890740,gD,131824386,1264179720,gv,7622175620,7540244040,19837195180,gB,gw,gA,89137904,l2,xC,6628017100,20],p [bK,D,t,bf,eR,d,e,j,l,c,bB,bn,g,cC,b,r,bd] [jX,xC,14185914240,gD,154673603,gv,10190119760,9105340500,8727623125,gB,gw,gA,jl,66288687,l2,xf,20],p [bK,z,bf,ga,i,d,e,j,A,c,bB,bn,cC,b,bx,bp,bd] [-78147935085,312323070550,15140300100,395473158,24019414680,62829369100,135593629760,147878490270,367679001400,127421754660,6945370580,10471555120,1825444562,197281246120,143600045660,118022861740,380],p [bK,z,bf,gb,i,d,e,j,A,c,bB,bn,cC,b,bx,bp,bd] [-82260984300,332299570940,15937158000,197736579,25283594400,66136178000,149807024680,152123124660,394107415880,134128162800,7310916400,11022689600,2046406852,207664469600,151157942800,132560342000,d5],p [bK,cW,z,q,t,bf,d,cf,e,j,l,c,bB,bn,cv,b,bd] [-1063126983,25175930,1036413700,170795274,5606059428,co,cp,341220860,8307820358,303620120,2767431620,cn,cq,cm,fY,cJ,4],p [bK,cW,z,D,bm,t,bf,e,j,l,c,dJ,bB,rH,yK,b,bd] [-1199188838,tk,2660993963,6072538612,tk,5649728088,318743160,12511701216,1030417453,6064296773,2682563256,1322723560,146218328,220453792,21069662,4153289392,8],p [cW,z,D,bm,t,bf,d,e,j,l,c,bB,rH,M0,yK,b,bd] [tk,2660993963,6072538612,tk,5649728088,318743160,1322723560,12511701216,1030417453,6064296773,2682563256,146218328,220453792,1199188838,21069662,4153289392,8],p [eP,w,hm,dC,bf,cE,h,d,c,o,bn,g,b,r,B,x,bd] [1475576403,qF,6417440592,3208720296,co,cq,2174080584,cp,cn,eY,cm,du,oS,e5,3132709028,jc,4],p [eP,w,hm,dC,bf,cE,h,d,c,bn,g,eB,b,r,B,x,bd] [2268605177,976666844,12056746078,5034042734,239057370,109663746,35071442,992042670,2011922442,165340344,2028687945,66288687,2138300200,1649434029,3815214382,5992950117,6],p [eP,D,w,hm,dC,bf,cE,d,c,bn,g,cB,b,r,B,x,bd] [5310578369,813706276,lg,26323115056,7858462568,h9,gZ,gX,h8,h5,qt,tu,3834675820,qj,5049024168,11172193958,12],p [eP,D,w,hm,dC,bf,cE,d,c,bn,g,cC,b,r,B,x,bd] [903509919,282925906,472863808,4313531746,1383397858,jo,j5,j2,jk,jg,xv,cS,565458540,549811343,399579448,1714724133,2]]
@[reducible] def c32:List FQ.C:=[p [eP,bf,cE,h,d,c,eT,gi,bn,o6,cv,b,BR,B,bN,x,bd] [219545797,jo,j5,304829278,j2,jk,2496717984,220962290,jg,468609470,d6,l1,50351860,wm,3407252034,1418559424,2],p [w,q,b3,cE,rb,f,o,dJ,dK,fJ,g,fd,gN,b,bD,x,cj] [qF,1034639712,2098069316,co,128783745,cp,eY,5248528964,cq,cm,f4,3208720296,cn,oS,101176056,1141482536,4],p [AH,AI,w,J,b3,h,i,f,W,o,dK,fJ,g,gN,b,fz,cj] [fL,2039808668,qF,898326132,2234382896,3072406716,17568762,cp,co,eY,cq,cm,235267182,cn,oS,1168911628,4],p [hC,bi,cs,h,i,f,j,c,o,AL,cl,AM,AN,b,B,bN,cj] [627548314,-2832986,gs,125695551,fY,gm,384355479,lp,cS,gr,6503202,go,gy,519161174,1286980293,377852277,1],p [hC,cd,bi,w,h,i,f,c,o,cV,AL,AM,AN,b,b5,x,cj] [627548314,783177257,fL,hQ,543520146,fY,gm,lp,cS,802180074,gr,go,gy,ic,xv,gs,1],p [b9,eO,z,t,cg,d,cf,e,j,l,c,o,ba,bZ,cv,b,ca] [-21294116247,1637623540,18616138135,143505861508,2524734422,8600,5680582225,178200232906,3979726605,288458274316,13457892750,1386550093,2217124634,3666542060,808591737,8934067774,86],p [b9,eO,w,q,cg,d,e,l,c,o,ba,bZ,g,r,b1,jJ,ca] [-7127011131,1261680498,ja,48848488784,hN,d5,43717907608,6873573170,hf,l0,hJ,hW,fo,xR,16136005082,17397685580,4],p [b9,eO,t,cg,d,e,j,l,c,ba,bZ,g,o5,b,r,b1,ca] [ow,oM,69107687604,oK,eX,56171215248,665736992,130725417629,qN,oC,q0,oF,qH,qy,r8,xb,42],p [b9,eO,t,cg,fk,d,j,l,c,ba,bZ,g,b,r,b1,bp,ca] [ow,oM,41022079980,oK,qH,eX,665736992,126760845230,qN,oC,q0,oF,qy,r8,xb,28085607624,42],p [b9,eO,t,cg,g9,d,e,j,l,c,ba,bZ,g,b,r,b1,ca] [ow,oM,47666767404,oK,qH,eX,24009834948,11386197092,122685072554,qN,oC,q0,oF,qy,r8,xb,42],p [b9,eO,t,cg,eR,d,e,j,l,c,ba,bZ,g,eB,b,r,ca] [-312326943765,4210994070,1459020367580,36696721250,7906349578,125000,795311572660,492145695300,3652498880785,195608906250,32225648750,53292762500,329347337500,8046716047,129855636250,282336190000,1250],p [b9,eO,t,cg,ga,d,e,j,l,c,ba,bZ,g,b,r,b1,ca] [-20473380794,lh,95333534808,2466019668,178674335,8400,48019669896,22772394184,248943631808,13144918500,2165563596,3581273640,22132141080,8726298756,18972991968,7121489512,84],p [b9,eO,t,cg,gb,d,e,j,l,c,ba,bZ,g,b,r,b1,ca] [-40946761588,50967776,204961016416,4932039336,178674335,16800,124627233392,45544788368,512181210416,26289837000,4331127192,7162547280,44264282160,17452597512,37945983936,7096005624,168],p [b9,eO,dC,t,cg,d,e,j,l,c,ba,bZ,g,oc,b,r,ca] [ow,oM,8046716047,53014255510,oK,eX,34704811160,3339481045,114631985535,qN,oC,q0,oF,qH,qy,r8,42],p [b9,eO,t,cg,fk,d,e,j,l,c,ba,bZ,g,b,r,b1,ca] [ow,oM,69107687604,oK,qH,eX,56171215248,665736992,154846452854,qN,oC,q0,oF,qy,r8,xb,42],p [b9,eO,t,cg,eR,d,e,j,l,c,ba,bZ,g,cB,b,r,ca] [-1131262175525,5230349590,5700160808380,135337507970,42741473931,461000,3571696465460,1242107141720,0xd1694e2976e,721405646250,118848192590,196543708100,1214632980700,16093432094,478907586490,0xf26fafa930,4610],p [b9,eO,t,cg,eR,d,e,j,l,c,ba,bZ,g,cC,b,r,ca] [-511834519850,637097200,2650712775500,61650491700,18754434203,210000,1735240558000,569309854600,6575548815885,328622962500,54139089900,89531841000,553303527000,8046716047,218157468900,474324799200,2100],p [b9,cW,bm,t,cg,h,d,e,j,l,c,ba,bZ,cl,cv,b,ca] [-483534171,32245351,126267646,3267278608,dV,7541471,b2,3264458202,305308920,6199492590,dG,dU,dX,243531976,18804459,ea,2],p [b9,z,q,bm,t,cg,d,e,l,c,ba,bZ,cv,hz,hv,b,ca] [-1579583917,304480920,20668083,662879610,10369989168,e8,br,11843387889,19535602736,eI,e7,ee,56413377,32245351,102867540,fa,6],p [b9,z,q,b3,cg,i,d,A,l,c,ba,bZ,hz,b,b1,jJ,ca] [-3283292029,1630240140,1455042636,5473577064,e8,h0,br,5572322904,10303328198,eI,e7,ee,gz,fa,7553442018,8319189168,6],p [b9,t,cg,h,d,e,j,l,c,ba,bZ,g,o5,b,r,b1,ca] [hG,3283561156,dV,lh,b2,2660257552,32915280,6217132017,dG,dU,dX,fX,dT,ea,ig,i4,2],p [b9,t,cg,fk,h,d,j,l,c,ba,bZ,g,b,r,b1,bp,ca] [hG,1953432380,dV,dT,lh,b2,32915280,6035623966,dG,dU,dX,fX,ea,ig,i4,1330128776,2],p [b9,t,cg,g9,h,d,e,j,l,c,ba,bZ,g,b,r,b1,ca] [hG,2262564956,dV,dT,lh,b2,1128763252,543413380,5834258442,dG,dU,dX,fX,ea,ig,i4,2],p [b9,t,cg,eR,h,d,e,j,l,c,ba,bZ,g,eB,b,r,ca] [-972495858,4525129912,hN,dT,561465876,d5,2257526504,1597324860,11540892359,hf,hJ,hW,fo,dT,ja,xR,4]]
@[reducible] def c33:List FQ.C:=[p [b9,t,cg,ga,h,d,e,j,l,c,ba,bZ,g,b,r,b1,ca] [-2917487574,13575389736,j4,dT,152903328,dt,6772579512,3260480280,35516048752,tY,j0,je,qi,1246614108,qb,1020996200,12],p [b9,t,cg,gb,h,d,e,j,l,c,ba,bZ,g,b,r,b1,ca] [-5834975148,29192771872,704577048,dT,305806656,2400,17629143824,6520960560,73074089904,3755691000,618732456,1023221040,6323468880,2493228216,5420854848,1020996200,24],p [b9,dC,t,cg,d,cf,e,j,l,c,ba,bZ,g,oc,b,r,ca] [hG,370131631,2543297894,dV,b2,lh,1690229128,122313973,5476868755,dG,dU,dX,fX,dT,ea,ig,2],p [b9,t,cg,fk,h,d,e,j,l,c,ba,bZ,g,b,r,b1,ca] [hG,3283561156,dV,dT,lh,b2,2660257552,32915280,7365752742,dG,dU,dX,fX,ea,ig,i4,2],p [b9,t,cg,eR,h,d,e,j,l,c,ba,bZ,g,cB,b,r,ca] [-5348727219,26930206916,645862294,w4,1046069918,2200,16500380572,5977547180,68388452187,3442716750,567171418,937952620,5796513140,jn,2285459198,4969116944,22],p [b9,jL,cd,cg,h,i,d,l,c,cV,ba,bZ,cB,b,b5,jD,ca] [hG,2041992400,ql,dV,2543297894,ip,b2,2933570861,dG,4847970736,dU,dX,dT,ea,fo,220572556,2],p [b9,t,cg,eR,h,d,e,j,l,c,ba,bZ,g,cC,b,r,ca] [-972495858,5035628012,hN,35734867,50967776,d5,3278522704,1086826760,12510838749,hf,hJ,hW,fo,15314943,ja,xR,4],p [b9,jL,cd,cg,h,i,d,l,c,cV,ba,bZ,cC,b,b5,jD,ca] [hG,1786743350,ql,dV,2543297894,ip,b2,2933570861,dG,4847970736,dU,dX,dT,ea,fo,731070656,2],p [b9,cW,z,bm,t,cg,i,e,j,l,c,o,bG,ba,jT,b,ca] [-13659505893,1863277048,19864181248,1863277048,97698199384,2524734422,3234366948,90944271932,18000904200,240081350128,13457892750,331864782,8600,2217124634,3666542060,8934067774,86],p [eO,q,t,cg,d,e,l,c,o,ba,oo,t0,g,hv,b,r,ca] [fX,20795819772,7021624256,dV,b2,31442701624,10354526332,dG,gz,dU,dX,1284910359,fX,fX,ea,ig,2],p [q,t,cg,d,cf,e,j,l,c,ba,oo,t0,g,hz,b,r,ca] [2220789786,8319189168,e8,br,xE,8670068142,98745840,16992277226,eI,e7,ee,1203494737,tI,gz,fa,iR,6],p [cW,z,t,cg,h,d,cf,e,j,l,c,ba,oo,t0,cv,b,ca] [32245351,432933445,3267278608,dV,251073447,b2,126267646,4004057446,115907451,6632426035,dG,dU,dX,483534171,18804459,ea,2],p [Bx,w,J,bH,h,y,f,l,o,bG,ce,g,fd,dg,bN,bD,bk] [42634210,243498830,724188010,29357377,989256473,139614321,bu,678790158,dT,1246825943,25780519,37608918,770454570,tG,145536938,306200966,1],p [w,J,bH,h,y,f,l,o,bG,ce,cX,g,By,fd,dg,bD,bk] [tP,3180832556,e8,4480169458,1128759802,br,5237036452,fP,8063103410,e7,ee,h0,lc,4913801296,eI,qb,6],p [iK,w,J,h,y,f,W,l,o,bG,ce,cX,g,fd,dg,bD,bk] [lc,tP,3180832556,4480169458,1128759802,br,e8,5237036452,fP,8063103410,e7,ee,h0,4913801296,eI,qb,6],p [bw,w,J,cs,h,y,i,f,A,l,c,o,V7,cz,V8,ze,bk] [1351710966,xw,oT,2456900648,wa,wL,oG,bI,876033428,5075418874,qD,jn,qY,lc,r1,oN,3],p [gf,bw,zg,w,J,gQ,y,i,f,W,e,c,o,gg,Vj,b5,bk] [-2072427619,5406843864,19581607396,13258138516,16835738016,j0,12011524408,qB,dt,j4,49490092120,tY,qf,je,29262014412,6323468880,12],p [gR,bw,J,bH,h,i,f,bO,l,c,o,gh,oq,b,b5,Vq,bk] [-230998879,901140644,ql,dV,7011710564,ip,b2,dU,2215568012,dG,gz,dX,2805978336,ea,fo,tP,2],p [gR,bw,w,J,bH,y,i,f,bO,e,c,o,gh,oq,zj,b5,bk] [-3013419029,3604562576,15365961476,30805432740,wh,14534885404,300871344,800,w5,78683812004,tr,w4,wG,19581607396,39089617004,4215645920,8],p [gR,bw,BK,Vr,w,J,bH,h,i,f,bO,c,o,gh,b,b5,bk] [470495705,901140644,2510773174,1201514061,147602581,2805956336,dV,6126095078,ip,b2,dU,dG,gz,dX,60166437,fo,2],p [BS,VK,w,bm,h,y,i,f,cf,e,o,bG,ba,yL,dg,x,bt] [445918605,7515120018,6791377116,lj,8094939792,5505513351,551072310,1500,4768832378,4374594469,383837880,11507594436,555431325,566745453,2156825880,2011276035,15],p [cW,t9,q,J,bm,b3,h,i,f,ba,VN,VO,dg,b,fz,o7,bt] [f5,212057720,1100839122,103561843,f5,472489952,2223349838,qn,bu,ej,eg,150590870,dQ,eH,234843040,1164337726,1],p [cW,t9,q,J,bm,b3,h,i,f,iM,ba,cF,dg,b,fz,o7,bt] [f5,212057720,1100839122,103561843,f5,472489952,2223349838,qn,bu,eg,ej,150590870,dQ,eH,234843040,1164337726,1],p [w,q,b3,bH,h,y,i,f,c,o,bG,BT,cz,hu,VP,x,bt] [xi,30598055,la,dh,647570011,wE,f2,bI,dH,fx,3874185716,dn,wp,l7,l7,j9,3]]
@[reducible] def c34:List FQ.C:=[p [w,q,b3,h,y,i,f,W,c,o,bG,BU,cz,hu,VQ,x,bt] [xi,30598055,la,647570011,wE,f2,bI,dh,dH,fx,3874185716,dn,wp,l7,l7,j9,3],p [w,q,b3,h,y,i,f,c,o,bG,BV,cz,zm,hu,VR,x,bt] [xi,30598055,la,647570011,wE,f2,bI,dH,fx,3874185716,dh,wp,dn,l7,l7,j9,3],p [D0,w,b3,cs,h,y,f,o,op,eK,cl,g,cz,hu,dg,D1,bt] [dn,xi,6219603,j9,1453047474,wE,bI,fx,810020592,836075518,509434425,f2,wp,378637428,dH,dh,3],p [iK,bA,w,J,bm,hl,f0,y,i,f,e,c,o,bG,ba,D2,bt] [1167378091,-3411625591,1214595479,1508600121,l4,2027887919,2313110535,5326471043,220428924,br,6503058579,xN,153535152,4551462590,w9,tR,6],p [t3,bA,D5,f0,h,y,i,f,e,c,o,bG,ba,oo,BH,b5,bt] [229808739,-857267422,830344918,js,366806464,1543086342,73476308,b2,24109470,h3,ly,957271980,hg,he,589097284,l4,2],p [t3,bw,bA,w,J,bm,h,y,f,l,c,o,ba,oo,BI,g,bt] [209693123,184331856,-475781220,1015861162,568214459,475781220,3214445201,758688409,bI,741601640,dH,fx,dh,dn,1712071306,f2,3],p [gf,bA,w,bm,f0,bH,y,i,f,e,A,c,o,bG,bZ,BJ,bt] [1167378091,-5439513510,2723195600,4635003096,804510414,w9,3817870922,220428924,br,8530946498,10609464120,xN,153535152,8607238428,tR,4055775838,6],p [gf,bw,bA,zg,bH,h,i,f,c,o,bZ,zy,b,Db,B,b5,bt] [-99412486,2093166276,js,2129707303,ej,1812213825,qn,bu,dQ,f5,eg,134085069,eH,js,tN,549257528,1],p [gf,bA,Dc,w,bH,h,y,i,f,e,c,o,bG,bZ,zy,b5,bt] [1135582443,-4205569598,4205569598,4259414606,370287550,6201136942,3402172096,367381540,cY,12857334,1437883920,wj,4624824876,297279070,1340850690,qK,10],p [gf,bA,w,bH,h,y,f,e,c,o,dq,gi,bG,bZ,bD,x,bt] [xm,jW,wc,q1,ws,tV,500,542768943,lI,fr,tW,wi,wz,oR,lj,xr,5],p [gf,jL,cd,bA,w,bH,h,y,i,f,c,o,bG,bZ,b5,x,bt] [xm,jW,-542768943,jW,wc,q1,ws,tV,tW,500,lI,fr,wz,oR,lj,xr,5],p [gR,bA,w,h,y,f,W,e,c,o,dq,gi,bG,jT,bD,x,bt] [xm,jW,wc,ws,tV,500,q1,542768943,lI,fr,tW,wi,wz,oR,lj,xr,5],p [gR,jL,cd,bA,w,h,y,i,f,W,c,o,bG,jT,b5,x,bt] [xm,jW,-542768943,jW,wc,ws,tV,tW,500,q1,lI,fr,wz,oR,lj,xr,5],p [d3,bm,f,cf,e,c,bG,ba,eJ,cF,cv,Dd,t7,b,x,bl,bt] [647876099,424602836,bI,1902863341,24028589813,dH,1455610100,dh,dn,1065913218,fx,196855842,10952692356,fT,10323233584,7177856826,3],p [bw,bA,d3,cW,q,J,bm,f,c,ba,eJ,De,cF,b,B,bl,bt] [2570768228,2950338186,1116450610,fx,44217224,790962979,475781220,bI,dH,dh,dn,f2,451772610,fT,1625778936,542674992,3],p [bw,bA,J,f,e,c,ba,eJ,eS,fe,cF,cv,os,b,t8,b5,bt] [7289966432,fr,5278808809,bu,3576328700,dQ,ej,eg,1957226378,1663860770,1868962123,f5,65618614,eH,6054630868,424602836,1],p [ot,bw,bA,ou,h,f,l,c,ba,eJ,eS,cv,os,b,B,b5,bt] [421727679,1269046704,wj,4529345964,6080990082,b2,574452998,h3,hg,he,586731216,ly,131237228,hX,3404960218,849205672,2],p [bw,bA,cW,J,f,e,c,ba,eJ,eS,fe,cF,cv,b,t8,b5,bt] [75168498864,997237536,262474456,55982462468,1600,28742780724,2300614272,592460080,475646512,23572625596,16778980220,18387327211,146952616,1371588016,59209009452,7318594288,16],p [ot,bw,bA,cW,ou,h,f,l,c,ba,eJ,eS,cv,b,B,b5,bt] [323299758,1006572248,124654692,32809307,3085736456,3489054829,b2,705690226,h3,hg,he,849205672,18369077,hX,3404960218,914824286,2],p [bw,bA,d3,cW,f,c,gi,ba,eJ,cF,cv,Df,t5,b,B,bD,bt] [165737997320,306012133538,125107641133,752757816,14300,20561740056,84596030877,5295111965,4251090701,44786467530,2906496640,6372430538,121218717282,12258567893,243454655587,62223721180,143],p [bw,bA,d3,cW,Dl,zi,f,c,ba,eJ,cF,cv,t5,b,B,bD,bt] [46086663364,46502204138,15042461258,775822059,806636746,28198676959,3500,5032593720,1296006425,1040476745,6229077738,119799661,11724304207,3000348785,59586803815,18026016870,35],p [bw,bA,cW,h,f,l,c,ba,eJ,oq,fe,cF,cv,b,B,bD,bt] [17375807064,623273460,164046535,2016591865,cY,12785660498,1437883920,370287550,297279070,7331764816,3085736456,2240671780,91845385,857242510,17024801090,4574121430,10],p [bA,Dt,f,cf,e,c,bG,ba,eJ,g,cF,t7,b,r,x,bl,bt] [-954946403,f5,bu,954946403,5546375191,dQ,1531261374,ej,eg,f6,99412486,3172849103,eH,fS,3306934172,1812213825,1],p [bw,bA,zB,h,f,l,c,ba,eJ,eS,g,cF,rp,b,r,B,bt] [1875628654,748498611,620552651,1274840793,bu,159280539,dQ,ej,eg,913918259,f6,227358446,hR,eH,fS,tN,1]]
@[reducible] def c35:List FQ.C:=[p [bw,jL,cd,bA,h,i,f,c,ba,eJ,cF,rp,b,b5,x,bl,bt] [3799049444,947739694,-5994864521,1331577574,1048946167,f2,bI,dH,dh,dn,682075338,38383788,fT,la,j9,2775576212,3],p [bw,bA,d3,h,f,c,ba,eJ,eS,g,fe,cF,yn,b,r,B,bt] [5213526774,6138290123,2216691321,134941964,d5,575153568,148115020,118911628,222191273,l4,72296521,909433784,ly,342897004,951562440,7833488116,4],p [bw,bA,d3,J,h,f,l,c,ba,eJ,g,cF,yo,yp,b,r,bt] [1948728268,2685984550,950468066,tN,125916704,bu,430836176,dQ,ej,eg,f6,355304406,wx,f5,eH,fS,1],p [bw,bA,d3,cW,J,bm,b3,h,f,c,iM,ba,ov,cv,b,bl,bt] [67435004808,72804097280,24654821770,885851289,20779904728,4526044714,11122121580,27143456085,5400,7764573168,1605306978,1999552770,12099627612,495965079,4629109554,13876463716,54],p [bw,bA,d3,zB,h,f,c,iM,ba,g,ov,Ai,rp,b,r,bl,bt] [3799049444,2468965022,568693724,308176819,717560111,bI,dH,dn,dh,lM,682075338,70869151,38383788,fT,lH,1259142794,3],p [bw,bA,b3,h,i,f,A,c,iM,ba,fe,ov,yn,b,x,bl,bt] [3799049444,-383837880,1994600923,101206473,f2,bI,346828339,dH,dn,dh,857707727,682075338,38383788,fT,222191273,970128791,3],p [bw,bA,d3,J,h,f,l,c,iM,ba,g,ov,yo,yp,b,r,bt] [1948728268,2685984550,950468066,tN,125916704,bu,430836176,dQ,eg,ej,f6,355304406,wx,f5,eH,fS,1],p [BN,g5,d3,w,bm,f0,h,y,i,f,e,l,o,ba,bZ,bl,bt] [-270050868,-431365176,243644997,414797453,549257528,181677463,2209399508,520979626,f2,bI,957226937,23067253,fx,dh,dn,782377518,3],p [jU,bA,w,bm,f0,h,y,i,f,e,l,o,ba,bZ,d0,BO,bt] [-10788652476,-7515120018,2022544738,lj,4768832378,3326107414,10274345729,551072310,1500,4374594469,2757556343,383837880,555431325,445918605,lI,1904501268,15],p [Dw,jU,bA,d3,w,bm,bH,h,y,i,f,l,o,bZ,d0,bl,bt] [-7231939923,32509747408,40414482936,22259614760,14166916122,26364361344,5332140720,123492212832,1822623978,5290294176,14400,2951364824,3684843648,4280818608,6901842816,40531277466,144],p [jU,bA,d3,cW,J,bm,b3,f,ba,bZ,BP,d0,g,b,x,bl,bt] [2283191444,2589053978,935808506,fx,654538099,295139116,541926312,bI,dh,dn,451772610,dQ,f2,fT,44217224,903959200,3],p [bA,d3,w,bm,f0,h,y,i,f,l,o,ba,bZ,BQ,dg,bl,bt] [1914453874,2906386913,2361152687,4394060224,2410646641,15760742190,5125063945,881715696,2400,2098991898,614140608,888690120,713469768,2160406944,1290514464,4344566270,24]]
@[reducible] def c36:List FQ.C:=[p [w,jv,V,b3,dY,h,i,f,A,o,dZ,dp,jw,fd,g4,b,x,bW] [1437648257,1951381866,1951381866,787851436,291766705,1147495431,210152165,500,2035694979,141362390,5777830842,119589735,68475430,2141186580,1172762880,212820073,1867510095,5],p [w,jv,V,dY,h,y,f,bE,o,dZ,dp,g,iJ,jw,g4,r,x,bW] [3731771146,6472187628,2052568076,hd,4433580272,430834486,cY,4419619552,fU,8129763156,h2,1527449941,1070593290,gT,h1,1107145611,3735020190,10],p [w,jv,V,dY,h,f,bE,o,dq,dZ,dp,jw,fd,g4,b,B,x,bW] [4312944771,5854145598,jd,875300115,3442486293,1500,1247843543,qx,630456495,17333492526,358769205,205426290,6423559740,3518288640,638460219,3611397851,5602530285,15],p [w,q,V,dY,f,o,dq,dZ,dp,iJ,ew,jx,jw,g4,B,bD,x,bW] [xq,1834296628,863280695,tl,2000,392793421,149984104,33518693320,x2,7534676270,iW,21573958760,wu,wZ,4854234717,14108804745,6606759685,20],p [w,jv,V,dY,h,y,f,bE,e,o,dq,dZ,dp,iJ,jw,g4,x,bW] [5597656719,9708281442,jd,875300115,6650370408,646251729,1500,5101979387,1527449941,qx,630456495,12194644734,358769205,1605889935,205426290,3518288640,5602530285,15],p [bi,w,q,b3,xY,h,f,W,c,o,dZ,zG,g,e1,b,DD,x,bW] [jY,hU,wf,ev,ec,qS,bu,er,eD,cP,1441382090,e6,en,jf,iW,jf,ls,1],p [bi,w,q,b3,h,f,bO,c,o,dZ,xZ,rc,g,e1,b,DF,x,bW] [jY,hU,wf,ev,qS,bu,ec,eD,cP,1441382090,e6,er,en,jf,iW,jf,ls,1],p [bi,w,q,b3,h,f,c,o,dZ,zH,rc,g,zI,e1,b,DH,x,bW] [jY,hU,wf,ev,qS,bu,eD,cP,1441382090,ec,er,en,e6,jf,iW,jf,ls,1],p [bi,lP,w,q,b3,h,f,o,y0,g,e1,g4,DL,lQ,b,DM,x,bW] [jY,e6,hU,wf,ev,qS,bu,cP,121525662,en,jf,eD,er,ec,iW,388602251,ls,1],p [bi,g5,lP,w,b3,cs,h,f,o,y0,eK,cl,g,dr,ey,lQ,b,bW] [td,-469105152,cL,j1,121520846,qW,685900161,b2,eF,243051324,1007454735,402937103,jq,cG,184786754,cM,j3,2],p [y2,bi,lP,h,i,f,j,o,d0,cl,dr,ey,lO,lQ,b,B,bF,bW] [-86682940,td,cL,599705837,jq,b2,331693900,eF,156368384,cU,cG,184786754,hU,cM,dI,3395930532,qW,2],p [y2,cd,bi,lP,w,h,i,f,o,cV,d0,dr,ey,lQ,b,b5,x,bW] [-43341470,1068215158,jY,e6,hU,917920651,en,bu,cP,1078697938,78184192,er,92393377,ec,iW,cU,ls,1],p [bi,lP,w,b3,cs,h,f,o,eK,cl,g,zM,dr,ey,g4,lQ,b,bW] [td,cL,j1,121520846,qW,685900161,b2,eF,1007454735,402937103,jq,243051324,cG,184786754,226053828,cM,j3,2],p [DR,b0,w,V,hl,d8,y,i,f,W,e,c,o,dZ,dp,DS,g,bW] [1290519028,-7906337170,275525180,3424312942,698560082,4482024228,5278449644,113272143,dt,io,2078927382,i6,339269736,7220508908,i7,hV,391093053,12],p [DT,b0,w,V,d8,dY,h,y,f,e,c,o,dZ,DU,dp,g,x,bW] [959005843,zv,50248668,2790665150,3681522478,hd,752057794,4112356964,cY,738097074,h1,fU,5784237396,gT,h2,420304330,53497712,10],p [DV,b0,w,V,d8,xY,h,y,f,W,e,c,o,dZ,xZ,g,x,bW] [959005843,zv,50248668,2790665150,3681522478,h2,752057794,4112356964,cY,hd,738097074,h1,fU,5784237396,gT,420304330,53497712,10],p [y3,fA,lS,cd,b0,d1,J,dY,h,i,f,bO,c,y4,I5,b,b5,bW] [-147232929,2339178420,783309839,-388140326,811582317,cP,2086105592,er,2442454479,en,bu,ec,eD,e6,2431335133,i8,cU,1],p [y3,b0,w,b3,dY,h,y,f,bO,c,o,dq,it,dZ,y4,bD,x,bW] [959005843,zv,3731771146,2052568076,hd,4433580272,430834486,cY,h2,h1,fU,420304330,6472187628,5784237396,gT,7160036034,3735020190,10],p [lT,fA,b0,bX,d1,q,J,V,b3,f,W,c,lU,dp,ew,b,bl,bW] [-8326576620,41998066200,37670801918,14780008483,639535311,7466295609,3864840595,9200128327,1782250845,3600,2100720276,8443892736,493023096,861046092,378273897,11883371976,9703308550,36],p [lT,fA,b0,q,f,W,e,c,lU,dp,g,y5,iu,b,r,x,bl,bW] [-1392302178,7023887876,1363902580,iS,br,fW,9259661252,gU,fZ,fO,qc,515728240,jr,i0,q9,1209555634,4346942026,6],p [lT,fA,b0,bX,J,f,W,c,lU,dp,g,fe,lV,b,r,x,bl,bW] [-1392302178,7023887876,3086971398,1311715246,iS,br,fW,gU,fZ,fO,qc,450180837,jr,i0,q9,4965589058,2585045943,6],p [lT,fA,b0,bX,q,J,f,W,e,c,lU,dp,g,jz,jA,b,r,bW] [-746825506,3849161452,5614393784,2202913422,335814046,4994778886,b2,cG,1934662400,cT,cL,cM,cU,1277071262,eF,dI,ev,2],p [lT,fA,b0,bX,J,f,W,e,c,lU,dp,g,jz,jA,b,r,x,bW] [-746825506,3849161452,5614393784,2202913422,5330592932,b2,cG,1934662400,cT,cL,cM,cU,1277071262,eF,dI,ev,335814046,2],p [fA,b0,bX,d1,q,V,dY,i,f,bE,c,dp,I7,I8,b,x,bl,bW] [2154864994,1979124280,987856231,jr,2350144703,cU,175060023,126091299,bI,148001436,703657728,71753841,41085258,441698787,990280998,47832392,455622671,3]]
@[reducible] def c37:List FQ.C:=[p [fA,b0,bX,d1,q,V,dY,i,f,bE,c,zF,dp,I9,b,x,bl,bW] [2154864994,1979124280,987856231,jr,2350144703,cU,175060023,126091299,bI,148001436,703657728,41085258,71753841,441698787,990280998,47832392,455622671,3],p [Ia,b0,g5,bX,V,d8,dY,h,y,i,f,o,dp,y6,g,x,bl,bW] [-1809039196,zq,-1407315456,442560772,1703208324,1088255676,fW,2663741064,195949356,43213851,br,169634868,fO,fZ,208968747,710195666,1032890142,6],p [y2,b0,bX,V,d8,dY,h,y,i,f,o,dp,y6,d0,g,x,bl,bW] [-1339934044,zq,442560772,1703208324,1088255676,fW,2663741064,195949356,43213851,br,169634868,fO,fZ,cT,208968747,710195666,1032890142,6],p [b0,bX,V,d8,dY,h,y,i,f,o,dp,y6,g,Ib,zM,x,bl,bW] [zq,442560772,1703208324,1088255676,fW,2663741064,195949356,43213851,br,169634868,fO,fZ,208968747,401723740,gU,710195666,1032890142,6],p [w,J,jv,ck,f,bE,e,o,cb,d2,g,jB,fd,d9,b,r,x,bJ] [383924096,1662301772,521631778,106909070,500,521631778,498623651,54328130,1981397846,58119075,776904020,18314985,894468580,300610210,1299454544,695755500,2369111057,5],p [iv,w,J,V,ck,i,f,bE,o,cb,d2,g,zk,jB,d9,b,x,bJ] [357787432,94051648,515785988,187757222,dz,3333633,b2,170030210,iY,375253716,dv,29125775,327688692,dB,di,579299808,798509702,2],p [w,q,jv,V,ck,f,bE,e,o,cb,dq,d2,jB,fd,d9,b,x,bJ] [1151772288,4986905316,1564895334,1553808040,320727210,1500,11087294,3049678993,tL,5944193538,243445560,174357225,54944955,2683405740,901830630,3898363632,2120427855,15],p [w,q,V,ck,f,e,o,cb,d2,ff,ew,jx,jB,d9,b,bD,x,bJ] [738947324,2425963812,121722780,dj,br,2264226482,40849200,3212288260,dm,797497037,24344556,lf,dl,ei,1281107044,1255955748,726448362,6],p [iv,w,q,V,ck,f,bE,o,cb,dq,d2,jB,d9,b,B,bN,x,bJ] [536681148,141077472,773678982,146917262,es,bI,389763886,dy,562880574,fv,eh,e4,fQ,868949712,134718571,491533038,ie,3],p [bi,w,q,yb,f,W,e,c,o,cb,zX,g,e1,b,zY,bD,x,bJ] [gj,fq,oP,eh,bI,es,q2,fQ,dy,1425778004,e4,fv,ij,fc,ij,g0,ie,3],p [bi,w,q,f,bO,e,c,o,cb,yc,hn,g,e1,b,zZ,bD,x,bJ] [gj,fq,oP,bI,eh,q2,fQ,dy,1425778004,e4,es,fv,ij,fc,ij,g0,ie,3],p [bi,w,q,f,e,c,o,cb,A0,hn,g,A1,e1,b,A2,bD,x,bJ] [gj,fq,oP,bI,q2,fQ,dy,1425778004,eh,es,fv,e4,ij,fc,ij,g0,ie,3],p [da,bi,q,f,c,eT,it,cl,lW,lX,iw,ew,b,A3,B,bN,x,bJ] [230282616,246616496,349861702,bu,dW,762758490,54328130,93449088,fp,fu,fs,cQ,h6,27232800,190013199,777965662,87033727,1],p [bi,ho,w,q,f,e,o,jC,g,e1,d9,A4,hp,b,Ip,bD,x,bJ] [gj,e4,fq,oP,bI,q2,dy,105365646,fv,ij,fQ,es,eh,fc,375194621,g0,ie,3],p [bi,g5,ho,w,q,J,cs,f,o,jC,eK,g,dr,ey,hp,b,bF,bJ] [-76232348,-360732252,dl,i3,934011389,1239896219,lb,br,fb,210731292,28558491,gG,dj,179632800,dm,hY,418254161,6],p [gH,bi,ho,w,J,f,j,o,d0,g,dr,ey,hp,b,r,B,bF,bJ] [oy,gj,e4,fq,i2,bI,wM,dy,dW,466142412,es,r3,eh,fc,417453300,iq,xu,3],p [gH,bi,ho,w,J,f,j,o,dq,d0,dr,ey,hp,b,B,b5,bF,bJ] [oy,gj,e4,fq,i2,bI,wM,dy,fv,dW,es,r3,eh,fc,iq,g2,xu,3],p [gH,bi,Iu,ho,q,f,o,eT,d0,cl,dr,ey,hp,b,B,bN,x,bJ] [oy,87911928,fv,e4,oP,bI,dy,1310369130,dW,g2,es,r3,eh,1010027184,309264573,378084306,ie,3],p [gH,cd,bi,ho,w,q,i,f,o,cV,d0,dr,ey,hp,b,b5,x,bJ] [oy,iq,gj,e4,fq,i2,fv,bI,dy,1058312926,dW,es,r3,eh,fc,g2,ie,3],p [bi,ho,w,q,J,cs,f,o,eK,g,rh,dr,ey,d9,hp,b,bF,bJ] [-76232348,dl,i3,934011389,1239896219,lb,br,fb,28558491,gG,210731292,dj,179632800,150000960,dm,hY,418254161,6],p [A5,b0,w,q,J,V,hl,d8,f,W,e,c,o,cb,d2,Ix,g,bJ] [134346153,-493469824,57481408,705615554,25211310,185534800,350723268,307935024,b2,dz,1298277590,di,iY,526374416,dv,dB,32459408,2],p [ye,b0,q,V,d8,ck,i,f,e,c,o,cb,Iy,d2,g,b,x,bJ] [ln,ox,wb,990990228,tj,i1,94974342,cY,2346024962,ik,fM,w1,ia,hM,67322698,1115486032,287982946,10],p [A6,b0,q,V,d8,yb,i,f,W,e,c,o,cb,yc,g,b,x,bJ] [ln,ox,wb,990990228,tj,hM,94974342,cY,i1,2346024962,ik,fM,w1,ia,67322698,1115486032,287982946,10],p [ri,lS,cd,b0,w,q,ck,i,f,bO,c,o,cb,yf,b,b5,x,bJ] [ln,ox,-1355034734,ox,tj,wb,i1,162297040,cY,hM,ik,fM,w1,ia,2241121656,qh,1413618570,10]]
@[reducible] def c38:List FQ.C:=[p [ri,b0,w,q,ck,f,bO,e,c,o,cb,dq,it,yf,b,bD,x,bJ] [ln,ox,tj,wb,i1,cY,hM,1355034734,ik,fM,w1,162297040,lf,ia,2241121656,qh,1413618570,10],p [hq,da,b0,bX,d1,q,J,V,f,W,e,c,rj,d2,ew,b,bl,bJ] [-470230149,2376862792,2248356076,875386264,40849200,2992816498,189787102,540374696,br,dj,2318434074,ei,dl,dm,24344556,gY,458676296,6],p [hq,da,b0,q,f,W,bE,e,c,rj,d2,g,y5,iu,b,r,bl,bJ] [-157018323,793753944,166594356,1117799037,b2,dz,83423761,1694311216,di,dB,dv,gu,141361857,cQ,eG,lk,378725031,2],p [hq,da,b0,bX,J,f,W,c,fg,rj,d2,g,lV,b,r,x,bl,bJ] [-471054969,2381261832,2151286764,825751848,2133314512,br,dj,ei,484905658,dl,dm,g2,dy,gY,g0,4914325900,560694528,6],p [hq,da,b0,bX,q,J,f,W,e,c,rj,d2,g,jz,jA,b,r,bJ] [-797023749,4119761992,5880426060,2255696456,2908232602,5227907642,br,dj,4896890838,ei,dl,dm,g2,1212632088,fb,gY,g0,6],p [da,b0,bX,d1,q,V,ck,i,f,e,c,d2,IC,A7,b,x,bl,bJ] [1338161736,1047357980,534562480,fb,4115811580,qL,dj,gG,br,3462628206,ei,dm,dl,275473701,gY,248414906,491135704,6],p [da,b0,bX,d1,q,V,ck,i,f,e,c,zW,d2,A8,b,x,bl,bJ] [1338161736,1047357980,534562480,fb,4115811580,qL,dj,gG,br,3462628206,ei,dl,dm,275473701,gY,248414906,491135704,6],p [A9,b0,g5,bX,q,V,d8,ck,i,f,bE,e,o,d2,yg,b,x,bJ] [-491763588,-114348522,-360732252,ln,1543349247,qL,290172378,dj,gG,br,165675419,86312569,fb,dm,dl,1439709612,236991267,6],p [gH,b0,bX,q,V,d8,ck,i,f,bE,e,o,d2,yg,d0,b,x,bJ] [-371519504,-114348522,ln,1543349247,qL,290172378,dj,gG,br,165675419,86312569,fb,dm,dl,di,1439709612,236991267,6],p [b0,bX,q,V,d8,ck,f,e,o,d2,yg,g,Aa,rh,b,x,bl,bJ] [-95922832,15068877,218792502,92767400,48362063,fs,bu,272592233,cQ,fp,fu,oV,21838556,dW,239951602,77930917,76864745,1],p [bi,w,bm,h,i,f,W,cf,e,c,o,cb,Ae,cz,ht,zY,x,cc] [849773175,1280606835,tM,2150316474,q5,q6,qe,1748095406,305625088,oW,oQ,2921079632,r7,514983527,lN,lN,q3,5],p [bi,w,bm,h,i,f,cf,e,c,o,cb,d2,hn,cz,ht,zZ,x,cc] [849773175,1280606835,tM,2150316474,q5,q6,1748095406,305625088,oW,oQ,2921079632,r7,qe,514983527,lN,lN,q3,5],p [bi,w,bm,h,i,f,cf,e,c,o,cb,hn,cz,ht,Af,A2,x,cc] [849773175,1280606835,tM,2150316474,q5,q6,1748095406,305625088,oW,oQ,2921079632,qe,514983527,lN,r7,lN,q3,5],p [bi,IL,w,bm,cs,h,i,f,cf,A,o,jC,cz,ht,d9,A4,x,cc] [509863905,hb,768364101,1166962670,412471816,1125201158,gl,gS,654771754,852279016,fy,2273009124,226495753,455433606,jZ,gW,841774916,3],p [D,An,gL,bc,cx,y,i,e,I,c,bh,o4,b4,Ao,Ap,J7,bs,bb] [985528866,5106578658,1415540078,oD,qM,574911958,qs,3294451548,lL,dA,qR,cD,hh,1845519290,1845519290,1845519290,717752039,2],p [Jg,Ar,jI,bm,cx,h,d,cf,e,c,o,db,dd,Jh,gM,b,x,bY] [el,7541905632,4485090276,eE,et,5552598936,ed,wP,tw,f7,g3,10136007960,ek,jm,eo,558678444,3607507584,12],p [Ar,jI,bm,cx,h,d,cf,e,c,o,db,dd,eM,Jj,gM,b,x,bY] [7541905632,4485090276,eE,et,5552598936,ed,wP,tw,f7,g3,10136007960,ek,el,jm,eo,558678444,3607507584,12],p [rv,At,J,V,b3,cx,h,d,o,dd,eM,Jk,gM,b,Au,Jl,x,bY] [fN,1436389628,3397193064,fN,3197469796,bU,4771935160,bV,ft,bR,bS,716405233,bT,ci,1649267768,3312870532,3051493564,4],p [hA,eA,q,b3,yA,d,f,I,c,o,db,jK,b4,rx,b,Jn,x,bY] [hH,ih,x4,wk,ju,ji,iU,iQ,jp,w3,3831205262,iN,44136104,iT,xF,iT,jt,3],p [hA,eA,q,b3,d,W,I,c,o,db,yB,ry,b4,rx,b,Jp,x,bY] [hH,ih,x4,wk,ji,ju,iQ,jp,w3,3831205262,iN,iU,44136104,iT,xF,iT,jt,3],p [hA,eA,q,b3,d,I,c,o,db,Av,ry,b4,Aw,rx,b,Js,x,bY] [hH,ih,x4,wk,ji,iQ,jp,w3,3831205262,ju,iU,44136104,iN,iT,xF,iT,jt,3],p [hA,rz,eA,q,b3,d,c,o,yC,b4,rx,gM,JB,rA,b,JC,x,bY] [hH,iN,ih,x4,wk,ji,jp,w3,603643062,44136104,iT,iQ,iU,ju,xF,1111081868,jt,3],p [hA,Ax,rz,eA,cs,h,d,c,o,yC,eK,cl,b4,yD,yE,rA,b,bY] [te,-2433530544,w2,xW,tT,w6,tq,gn,tO,1207286124,wy,tA,wA,wB,594109890,tZ,tF,6],p [Ay,hA,rz,eA,cs,h,d,c,o,Az,eK,cl,b4,yD,yE,rA,b,bY] [-396109276,te,w2,xW,tT,w6,tq,gn,tO,lL,wy,tA,wA,wB,594109890,tZ,tF,6]]
@[reducible] def c39:List FQ.C:=[p [hA,rz,eA,cs,h,d,c,o,eK,cl,b4,AA,yD,yE,gM,rA,b,bY] [te,w2,xW,tT,w6,tq,gn,tO,wy,tA,wA,1207286124,wB,594109890,1226244420,tZ,tF,6],p [As,fH,eA,J,V,JH,rB,y,d,f,e,I,c,o,db,dd,eM,bY] [1181498805,-7959200598,893386606,818786018,eE,2086474830,4426293602,4702205090,ed,et,5510988066,eo,f7,g3,6103536804,ek,el,12],p [JI,fH,eA,V,rB,cx,h,y,d,e,l,I,c,o,db,dd,yB,bY] [jm,-7541905632,476091640,eE,wP,et,2102278744,3450320192,ed,tw,401491052,eo,f7,g3,5268946872,ek,el,12],p [JJ,fH,eA,V,rB,yA,h,y,d,f,e,l,I,c,o,db,JK,bY] [jm,-7541905632,476091640,eE,wP,ek,2102278744,3450320192,ed,et,tw,401491052,eo,f7,g3,5268946872,el,12],p [JL,hB,J,bm,rC,cx,y,d,W,e,A,I,c,o,db,jK,JM,bY] [393832935,-3348558476,570724208,1575331740,1773226736,bU,1865197232,bV,bR,2532487632,1193088224,bT,fN,ft,3425495488,bS,1390983220,4],p [fG,fH,JN,rB,cx,h,y,d,W,I,c,o,jK,B,b5,x,bY] [650249866,hH,1273673065,ih,oD,1289969636,144932746,qs,qM,lL,dA,165474710,qR,1382115898,cD,108470831,2],p [AD,fH,eA,cx,h,d,W,I,c,db,JO,it,jK,b,B,bD,x,bY] [254734613,zs,1495030092,bU,1850866312,bV,bR,bT,fN,1756315624,ft,2513968544,bS,186226148,726354892,eE,1202502528,4],p [AD,fH,lS,cd,eA,cx,h,d,W,I,c,o,db,jK,b,b5,x,bY] [254734613,zs,zs,726354892,1495030092,bU,1850866312,bV,bR,bT,fN,ft,1756315624,bS,186226148,eE,1202502528,4],p [yF,fG,fH,yG,rv,J,V,b3,h,d,f,I,dd,eM,JP,b,rD,bY] [-37214209971,187737048936,168557108036,59427736666,785026215,38914737550,21680671102,8007389736,46110333951,21844694736,5871366972,43803549792,3412416708,3640780656,2233908585,45393918480,28118008408,108],p [yF,fG,fH,q,JQ,d,f,e,I,dd,eM,b4,AE,b,x,JR,bs,bY] [-47648580785,252137109080,117889500880,165571017724,72704822260,wS,tg,132038641424,xJ,xl,xt,8832267490,4518467862,xM,78717334900,8477873724,7177520390,20],p [rE,fG,hB,iA,AF,d,f,cf,I,dd,eM,b4,JS,cO,rF,B,bs,bY] [-83320226759,411362867944,269524562864,99807709824,796539036,67152209744,18049016988,72318017428,134655356768,10490021732,11192029424,146615640334,4241945082,139544267920,63756344172,301612069892,119146838474,332],p [rE,fG,hB,iA,o1,AF,J,d,f,cf,I,dd,eM,b4,b,B,bs,bY] [hH,2230431288,ld,1245858410,1146707148,fN,43355882,bV,bU,cD,bT,bR,bS,cD,2827963388,6663119378,cR,4],p [yF,fG,fH,lS,cd,q,d,f,I,o,dd,eM,AE,b,rD,b5,x,bY] [cu,5212095288,970236912,411174912,-6986322744,744266724,bV,bU,bT,ft,bR,bS,dA,ci,3237132820,eE,1202502528,4],p [rE,fG,hB,iA,d,f,cf,I,fg,dd,eM,b4,JT,b,B,x,bs,bY] [cu,5212095288,5325493732,2177628410,bV,bU,648329498,bT,901885567,bR,bS,cD,dA,ci,8726484827,3966778819,cR,4],p [rE,fG,hB,iA,q,J,d,f,e,I,dd,eM,b4,JU,JV,b,bs,bY] [-1610904433,8193759288,11094648728,4316789908,455937252,10001566376,bV,bU,3751028368,bT,bR,bS,cD,eV,fN,ci,cR,4],p [fG,fH,yG,rv,q,V,cx,d,e,I,dd,eM,b4,JW,b,rD,x,bY] [10269290664,5752781320,2762784092,f7,8349956264,2871008156,et,ed,7844859744,eo,ek,el,g3,2149215699,x6,4185830276,509286292,12],p [fG,fH,yG,rv,q,V,cx,d,e,I,dd,eM,b4,JX,b,rD,x,bY] [10269290664,5752781320,2762784092,f7,8349956264,2871008156,et,ed,7844859744,eo,ek,el,g3,2149215699,x6,4185830276,509286292,12],p [JY,hB,Ax,iA,bm,rC,cx,h,y,d,c,o,dd,yJ,b4,rF,x,bY] [-21210889532,zr,-17034713808,2222017631,11137729086,10348389093,2283309378,15951633270,3043587666,8495159064,1174030200,1633800810,1327050942,1415859144,1841168100,4471676193,55869820,42],p [Ay,hB,iA,bm,rC,cx,h,y,d,c,o,dd,yJ,Az,b4,rF,x,bY] [-15532651596,zr,2222017631,11137729086,10348389093,2283309378,15951633270,3043587666,8495159064,1174030200,1633800810,1327050942,1415859144,5678237936,1841168100,4471676193,55869820,42],p [hB,iA,bm,rC,cx,h,y,d,c,o,dd,yJ,b4,JZ,AA,rF,x,bY] [zr,2222017631,11137729086,10348389093,2283309378,15951633270,3043587666,8495159064,1174030200,1633800810,1327050942,1415859144,1841168100,4176175724,17034713808,4471676193,55869820,42],p [eP,M4,bf,cE,h,d,c,o,bn,g,Ao,b,r,Ap,B,jJ,x,bd] [-379268770,2863867738,jo,j5,1590843328,j2,jk,d6,jg,xv,xB,l1,549811343,xB,wm,xB,2108131184,2],p [d1,AG,q,V,b3,cE,h,i,f,o,dJ,dK,fd,gN,b,bN,x,cj] [1416493,jg,1997037412,1416493,575506681,jo,1424474329,ts,j2,42775965,2109129502,j5,1346792658,jk,l1,772702470,569324775,2],p [AG,iv,w,V,cE,h,i,f,bE,e,o,dJ,dK,yL,gN,b,x,cj] [1653403440,28878482664,17183206428,13524586300,2390573700,13358886984,3792539160,9920426700,15353896364,5038594432,tv,40223290908,1096637460,wv,20119224420,13966464012,17122238040,60],p [iv,w,V,cE,h,i,f,e,A,o,dJ,dK,fJ,M8,gN,b,x,cj] [9626160888,5727735476,9626160888,gD,4452962328,1264179720,gv,6797496932,15353896364,f8,13407763636,gw,gA,xV,gB,4655488004,xh,20]]
@[reducible] def c40:List FQ.C:=[p [d1,AI,q,J,V,b3,cE,h,i,f,dK,fJ,M9,gN,b,fz,o7,cj] [eY,1182465968,2490405396,129368348,eY,2439762512,co,3061528004,f4,cp,cq,cm,557455095,cn,cJ,1168911628,2572028100,4],p [bi,w,q,b3,yM,f,W,c,o,dJ,yN,g,e1,b,Mb,bD,x,cj] [fL,hQ,wo,x8,go,gm,gy,lp,cS,976811834,gr,fY,j8,ic,j8,25294014,gs,1],p [bi,w,q,b3,f,bO,c,o,dJ,yO,rI,g,e1,b,Md,bD,x,cj] [fL,hQ,wo,x8,gm,go,lp,cS,976811834,gr,gy,fY,j8,ic,j8,25294014,gs,1],p [bi,w,q,b3,f,c,o,dJ,AJ,rI,g,AK,e1,b,Mf,bD,x,cj] [fL,hQ,wo,x8,gm,lp,cS,976811834,go,gy,fY,gr,j8,ic,j8,25294014,gs,1],p [bi,o8,w,q,b3,f,o,yP,g,e1,gN,Mj,o9,b,Mk,bD,x,cj] [fL,gr,hQ,wo,x8,gm,cS,160706629,fY,j8,lp,gy,go,ic,287856403,25294014,gs,1],p [bi,g5,o8,w,b3,cs,h,f,o,yP,eK,cl,g,dr,ey,o9,b,cj] [fL,-335320407,gr,hQ,6999543,gs,129428929,gm,cS,160706629,388088857,128720583,fY,gy,73390739,go,ic,1],p [yQ,bi,o8,cs,h,i,f,j,o,d0,cl,dr,ey,o9,b,B,bN,cj] [-48933160,-2832986,gr,gs,125695551,fY,gm,384355479,cS,111773469,6503202,gy,73390739,go,519161174,1286980293,377852277,1],p [yQ,cd,bi,o8,w,h,i,f,o,cV,d0,dr,ey,o9,b,b5,x,cj] [-48933160,783177257,fL,gr,hQ,543520146,fY,gm,cS,802180074,111773469,gy,73390739,go,ic,xv,gs,1],p [bi,o8,w,b3,cs,h,f,o,eK,cl,g,AO,dr,ey,gN,o9,b,cj] [fL,gr,hQ,6999543,gs,129428929,gm,cS,388088857,128720583,fY,160706629,gy,73390739,174613778,go,ic,1],p [AH,b0,w,V,hl,d8,y,i,f,W,e,c,o,dJ,dK,fJ,g,cj] [916368619,-6115800298,692401208,2691352690,1700518826,3424447608,1311362336,738160977,gX,h9,3714984438,h8,wr,4701020828,gZ,h5,20346855,12],p [Mp,b0,w,V,d8,cE,h,y,i,f,e,c,o,dJ,dK,yO,g,cj] [xV,zw,20322796,3918748208,xh,gD,3401037652,1051924676,380008882,gv,1090084252,gB,f8,6701355496,gw,gA,884170838,20],p [Mq,b0,w,V,d8,yM,h,y,i,f,W,e,c,o,dJ,g,Mr,cj] [xV,zw,20322796,3918748208,xh,gw,3401037652,1051924676,380008882,gv,gD,1090084252,gB,f8,6701355496,884170838,gA,20],p [Ms,b0,w,V,d8,cE,h,y,i,f,bO,e,c,o,dJ,yN,g,cj] [xV,zw,20322796,3918748208,xh,gD,3401037652,1051924676,380008882,gv,gw,1090084252,gB,f8,6701355496,gA,884170838,20],p [rJ,hC,b0,bX,d1,J,V,b3,h,f,W,c,dK,fJ,ew,b,bl,cj] [-9568142847,48187892952,42842923768,15022423472,226583370,7820068388,5295334388,2769443436,4058564274,5952256020,1434344220,12071534652,657982476,992042064,568880874,18689802264,7611611084,36],p [rJ,hC,b0,J,rK,f,W,c,dK,fJ,Mu,g,y5,iu,b,r,bl,cj] [tc,56054386360,14221130272,3749662452,6438855628,xA,tQ,tB,xG,tp,16902617448,tC,2921104264,486117038,wd,tn,12489091544,44],p [rJ,hC,b0,bX,f,W,bE,c,fg,dK,fJ,g,lV,b,r,B,x,cj] [dO,4071452248,jb,1691163546,cp,co,468609470,cn,990094449,cq,cm,du,d6,cJ,e5,7021864781,4188300657,4],p [rJ,hC,b0,bX,q,J,f,W,e,c,dK,fJ,g,jz,jA,b,r,cj] [-3793603269,19285150024,25906716504,10014715688,3407674504,22659662300,gX,h9,10623573288,h8,gZ,h5,qt,xd,wr,jj,qj,12],p [hC,b0,bX,d1,q,V,cE,f,e,c,dK,fJ,g,Mv,b,x,bl,cj] [7971880776,4530132760,2154741128,wr,8324912144,2199245372,h9,gX,7824200160,h8,gZ,h5,758507832,1672365285,jj,1004551732,3185951540,12],p [hC,b0,bX,d1,q,V,cE,f,e,c,dK,fJ,g,Mw,b,x,bl,cj] [7971880776,4530132760,2154741128,wr,8324912144,2199245372,h9,gX,7824200160,h8,gZ,h5,758507832,1672365285,jj,1004551732,3185951540,12],p [Mx,b0,g5,bX,V,d8,cE,h,i,f,o,dK,yS,g,b,x,bl,cj] [-5799786566,zt,-4694485698,555182143,2835873934,2664796841,557800530,3010097484,405131500,2314766230,309347206,255882074,385794136,479794304,1938662754,775209892,1130665701,14],p [yQ,b0,bX,V,d8,cE,h,i,f,o,dK,yS,d0,g,b,x,bl,cj] [-4234958000,zt,555182143,2835873934,2664796841,557800530,3010097484,405131500,2314766230,309347206,255882074,385794136,1564828566,479794304,1938662754,775209892,1130665701,14],p [b0,bX,V,d8,cE,h,i,f,o,dK,yS,g,AQ,AO,b,x,bl,cj] [zt,555182143,2835873934,2664796841,557800530,3010097484,405131500,2314766230,309347206,255882074,385794136,479794304,1105300868,4694485698,1938662754,775209892,1130665701,14],p [Bx,iv,w,V,bH,h,y,i,f,bE,e,l,o,bG,ce,yL,dg,bk] [1279026300,14741403888,13674135576,x9,880721310,16324287102,10557600306,1128267540,dx,9471846488,9020599804,42089345040,xE,20660311866,773415570,2093058303,4694613750,30],p [iv,w,V,bH,h,y,i,f,bE,e,l,o,bG,ce,cX,By,dg,bk] [14741403888,13674135576,x9,880721310,16324287102,10557600306,1128267540,dx,9471846488,9020599804,42089345040,xE,20660311866,773415570,1279026300,lq,4694613750,30]]
@[reducible] def c41:List FQ.C:=[p [iK,iv,w,V,h,y,i,f,W,bE,l,o,bG,ce,cX,dg,o7,bk] [897803851,5445531565,4567594250,q4,9235894782,3320980142,qB,dt,j4,3337708605,16835738016,qf,7362064766,j0,je,tY,2255149951,12],p [d1,J,V,b3,bH,h,f,bG,ce,cX,g,Bz,dg,b,fz,bD,o7,bk] [gz,2857006146,gz,488310704,dV,4889805940,b2,261545846,dU,dX,ip,333098499,dG,ea,849712240,262015674,2364664576,2],p [w,J,gQ,h,y,f,W,l,c,o,bG,BA,g,cz,e1,BB,bD,bk] [xw,oT,qY,wa,wL,bI,r1,2618518226,qD,jn,3562090330,oN,oG,lc,l6,l6,iR,3],p [w,J,h,y,f,bO,l,c,o,bG,BC,t1,g,cz,e1,BD,bD,bk] [xw,oT,wa,wL,bI,qY,2618518226,qD,jn,3562090330,oN,r1,oG,lc,l6,l6,iR,3],p [w,J,h,y,f,l,c,o,bG,BE,t1,g,cz,ze,e1,BF,bD,bk] [xw,oT,wa,wL,bI,2618518226,qD,jn,3562090330,qY,r1,oG,lc,oN,l6,l6,iR,3],p [Vc,J,h,i,f,j,l,o,op,cl,cz,e1,dg,Vd,Ve,b,bN,bk] [42634210,1146135770,1764482671,37608918,bu,351676007,256842398,dT,267542067,32478991,138011890,140406316,tG,29357377,25780519,103884509,461997758,1],p [iK,b0,w,J,V,hl,y,i,f,W,bE,e,c,o,bG,ce,cX,bk] [2621537992,-4895401849,6629069258,8417869008,fo,9735605357,6005762204,h0,br,e8,3841490369,25798957540,eI,fP,7087381766,e7,ee,6],p [t3,b0,w,J,V,bH,y,i,f,bE,e,c,o,bG,ce,BG,BH,bk] [11236698579,-58634425506,33561343350,8929319922,8431291840,1409154096,28574886918,1805228064,4800,50203133666,70093185322,7511382000,1225195440,95641475556,1237464912,2046442080,58413632142,48],p [t3,bw,b0,w,J,V,bH,h,y,f,l,c,o,ce,BG,BI,g,bk] [1000848277,2689410948,-2710427424,6159676376,3218167012,qb,528432786,19147154182,4289755214,1800,32259464860,2816768250,459448290,464049342,767415780,10224024848,676960524,18],p [gf,b0,w,J,V,gQ,y,i,f,W,bE,e,c,o,bG,gg,BJ,bk] [1310768996,-7315503603,3314534629,4208934504,fX,qY,3002881102,oG,bI,r1,6788547863,12899478770,qD,jn,13279296240,oN,9735605357,3],p [gf,bw,b0,zg,V,gQ,h,i,f,W,A,l,c,o,gg,b,Vi,bk] [-230998879,4405274356,tP,4558045192,ql,dU,3615343904,ip,b2,dV,9135188500,2805956336,dG,gz,dX,ea,5148433516,2],p [gf,b0,Vk,Vl,w,J,gQ,h,i,f,W,c,o,bG,gg,b,b5,bk] [2562451579,-4806056244,4806056244,15280129148,1180820648,22447650688,412488304,49008760624,601742688,1600,469718032,2503794000,408398480,2402987336,682147360,481331496,8431291840,16],p [gf,b0,w,gQ,h,y,f,W,e,l,c,o,dq,it,bG,gg,bD,bk] [1124028201,-4913801296,4558045192,257805190,5441429034,3519200102,cY,293573770,1250347468,14029781680,tH,i4,376089180,4913801296,5321899372,426342100,x9,10],p [gR,b0,zi,w,d8,bH,h,y,i,f,bO,c,o,bG,gh,t5,b5,bk] [387093907,-1590416278,7827502684,107767052,oT,hN,961259576,2873061572,tE,d5,hJ,hf,l0,1378551268,hW,7202328950,q4,4],p [gR,b0,rL,w,bH,y,f,bO,e,c,o,dq,it,bG,gh,zj,bD,bk] [717841593,-4656564908,11223825344,5097483896,wh,4266407824,800,w5,6804468944,tr,w4,300871344,4656564908,5708567240,wG,3627619356,4215645920,8],p [gR,bw,b0,BK,Vx,bH,h,f,bO,l,c,o,gh,ew,b,B,bD,bk] [1110138225,4356740936,376089180,11145248404,3463467560,wh,18071831744,800,w5,11599914524,tr,128981404,wG,ip,831076072,13585466640,3463467560,8],p [t6,bw,b0,bX,d1,J,V,h,f,W,l,c,ce,gh,ew,b,bl,bk] [-1450602513,8140297356,9129441040,3205501664,96736053,6633653954,865866890,6899810343,br,e8,5368519656,eI,e7,ee,56413377,fa,672394784,6],p [t6,bw,b0,rK,h,f,W,e,l,c,ce,gh,g,iu,b,r,bl,bk] [hG,2727905828,913382592,658133542,1341750972,b2,dV,1409821028,2147822794,dG,dU,dX,fX,dT,ea,ig,1201546922,2],p [t6,bw,bX,J,h,f,W,c,fg,ce,gh,g,fe,lV,b,r,bl,bk] [-2917487574,16367434968,510498100,11666866419,15856225913,dt,j4,tY,2018228083,j0,je,qi,3250645876,fP,1246614108,qb,3448137556,12],p [t6,bw,b0,bX,J,h,f,W,l,c,ce,gh,g,jz,jA,b,r,bk] [-2224490937,12267702284,16075406508,5646633166,10189099980,879094164,br,e8,11631619534,eI,e7,ee,tI,1630240140,fP,fa,iR,6],p [bw,bX,d1,V,bH,f,bE,e,c,ce,cX,cF,ew,t7,b,x,bl,bk] [1699128144,251073447,96736053,865866890,e8,br,266156389,29884110206,eI,e7,ee,1450602513,56413377,9661753818,fa,614008425,9801835824,6],p [bw,b0,J,bH,f,e,c,ce,cX,eS,fe,cF,ew,os,b,t8,b5,bk] [83009383376,1020996200,72440596364,wh,800,58855129724,tr,w5,wG,21514360620,19340707100,22582065385,w4,515925616,831076072,78464309876,3205504752,8],p [ot,bw,b0,ou,J,bH,h,f,l,c,ce,cX,eS,ew,os,b,b5,bk] [796909245,2823277488,510498100,9119612812,6792733320,hN,18924202888,d5,416504212,hf,hJ,hW,1086826760,l0,wn,ja,1602752376,4],p [bw,b0,d1,J,bH,f,e,c,ce,cX,eS,fe,cF,ew,b,t8,b5,bk] [125260643088,1010141168,wn,116892228060,469718032,1600,89721294780,2503794000,412488304,682147360,35418818404,29007808900,33846012569,tE,1662152144,119910956804,6926935120,16]]
@[reducible] def c42:List FQ.C:=[p [ot,bw,b0,ou,J,bH,h,f,l,c,ce,cX,eS,ew,Vy,b,b5,bk] [796909245,2823277488,510498100,9119612812,6792733320,hN,18924202888,d5,416504212,hf,hJ,hW,1086826760,l0,wn,ja,1602752376,4],p [ot,bw,b0,d1,ou,J,bH,h,f,l,c,ce,cX,eS,VD,b,b5,bk] [490610385,2006480528,l0,l0,4627229532,6792733320,hN,10858332908,d5,824902692,hf,hJ,hW,1903623720,tE,ja,1806951616,4],p [bw,b0,bX,d1,J,b3,bH,f,c,eT,it,ce,cX,cF,ew,t5,b,bk] [5349686284,26138228864,13533974149,wn,12455106007,14715827273,469718032,1600,2503794000,7788892153,15473834751,412488304,682147360,3868273368,tE,24536659998,1662152144,16],p [bw,b0,b3,bH,h,f,l,c,eT,ce,cX,oq,fe,cF,ew,os,b,bk] [25297419344,1276245250,16981833300,293573770,7529641890,cY,31702513048,tH,12974952360,257805190,426342100,7276873306,4559806406,3707484895,i4,644907020,1038845090,10],p [bw,b0,d1,J,b3,bH,f,l,c,eT,ce,cX,oq,VE,fe,cF,b,bk] [14270660384,i4,i4,1404074860,15577758440,293573770,cY,24580859468,tH,11060379400,257805190,426342100,7072674066,376089180,2313614766,1665492495,1038845090,10],p [bw,b0,J,bH,f,bE,e,c,ce,cX,g,cF,iu,t7,b,r,bl,bk] [1966237890,81978301,377552023,hN,d5,428519799,15441409947,hf,hJ,hW,fo,972495858,gz,5234360649,ja,xR,5464147811,4],p [bw,b0,J,bH,rK,f,c,ce,cX,eS,g,cF,iu,b,r,B,VF,bk] [269129725500,120597182768,44903785096,1820157374,83221124168,6200,9702201750,1598392178,2643321020,41140262848,16335627940,44537023849,3737605860,6440839558,14003875024,60383581364,5892667610,62],p [bw,b0,VG,bH,rK,h,f,l,c,ce,cX,eS,g,cF,b,r,B,bk] [2653207500,876033428,gz,dV,876033428,3615343904,b2,3859867816,dG,dU,dX,1929944908,fX,230998879,ea,ig,ql,2],p [bw,lS,cd,b0,J,bH,h,i,f,c,ce,cX,eS,cF,iu,b,b5,bk] [6447266756,2517814006,-4988631068,2773063056,8384997728,dV,10928295622,ip,b2,dG,dU,dX,5579041392,486247929,dT,ea,fo,2],p [bw,b0,bX,bH,h,f,bE,c,fg,ce,cX,g,cF,lV,b,r,B,bk] [8183717484,9850683468,3555267846,e8,5967177580,br,49372920,eI,2970049418,e7,ee,tI,1458743787,jn,fa,iR,14690643698,6],p [bw,b0,bX,J,bH,h,f,l,c,ce,cX,g,cF,jz,jA,b,r,bk] [12267702284,16075406508,5646633166,10189099980,e8,879094164,br,11631619534,eI,e7,ee,tI,2224490937,1630240140,fP,fa,iR,6],p [bw,b0,bX,d1,J,V,bH,h,i,f,l,c,ce,cX,ov,b,bl,bk] [5733326604,6346381108,2415714386,fP,6144738020,fo,e8,4248381624,h0,br,4841994804,eI,e7,ee,999295497,fa,747612620,6],p [BN,b0,g5,bX,w,V,bH,h,y,i,f,bE,l,o,ce,gg,bl,bk] [-1070344260,400833790,-1877845500,1350252551,2771986548,q4,j4,8776352533,1525372440,qB,dt,1542100903,18185990567,qf,j0,je,1795607702,12],p [jU,b0,w,V,bH,h,y,i,f,bE,e,l,o,ce,gg,d0,BO,bk] [-19095440616,-14741403888,13674135576,x9,880721310,16324287102,10557600306,1128267540,dx,9471846488,9020599804,42089345040,xE,773415570,1279026300,tH,lq,30],p [jU,b0,bX,w,V,gQ,h,y,i,f,W,bE,l,o,gg,d0,bl,bk] [-444395760,400833790,1350252551,2771986548,q4,j0,8776352533,1525372440,qB,dt,j4,1542100903,18185990567,qf,je,hf,1795607702,12],p [jU,b0,bX,d1,J,V,bH,h,i,f,l,ce,gg,BP,d0,b,bl,bk] [5107378104,6346381108,2415714386,fP,6144738020,fo,e8,4248381624,h0,br,4841994804,e7,ee,999295497,dG,fa,747612620,6],p [b0,bX,w,V,bH,h,y,i,f,bE,l,o,ce,gg,BQ,dg,bl,bk] [400833790,1350252551,2771986548,q4,j4,8776352533,1525372440,qB,dt,1542100903,18185990567,qf,j0,je,1070344260,807501240,1795607702,12],p [w,bm,bH,h,y,i,f,cf,e,c,o,bG,BT,cz,ht,BB,x,bt] [xj,qK,1110862650,tK,wF,ti,dx,xU,xO,wV,qX,18701537112,xQ,xD,j6,j6,wQ,30],p [w,bm,h,y,i,f,W,cf,e,c,o,bG,BU,cz,ht,BD,x,bt] [xj,qK,tK,wF,ti,dx,1110862650,xU,xO,wV,qX,18701537112,xQ,xD,j6,j6,wQ,30],p [w,bm,h,y,i,f,cf,e,c,o,bG,BV,cz,ht,zm,BF,x,bt] [xj,qK,tK,wF,ti,dx,xU,xO,wV,qX,18701537112,1110862650,xD,j6,xQ,j6,wQ,30],p [BY,w,bm,bH,h,y,i,f,cf,e,o,op,cz,ht,dg,BZ,x,bt] [xQ,xj,qK,28814271,tK,wF,ti,dx,xU,xO,qX,23015188872,xD,j6,wV,1082048379,wQ,30]]
@[reducible] def c43:List FQ.C:=[p [bi,w,V,xY,h,y,i,f,W,bE,e,c,o,dZ,zG,e0,DC,x,bW] [11508070116,11195313438,xT,qV,13300740816,1292503458,1260912990,dx,oZ,10203958774,3054899882,qT,848174340,17352712188,qv,lw,lw,11205060570,30],p [bi,w,V,h,y,i,f,bO,bE,e,c,o,dZ,xZ,rc,e0,DE,x,bW] [11508070116,11195313438,xT,13300740816,1292503458,1260912990,dx,qV,10203958774,3054899882,qT,848174340,17352712188,qv,oZ,lw,lw,11205060570,30],p [bi,w,V,h,y,i,f,bE,e,c,o,dZ,zH,rc,e0,zI,DG,x,bW] [11508070116,11195313438,xT,13300740816,1292503458,1260912990,dx,10203958774,3054899882,qT,848174340,17352712188,qV,oZ,lw,qv,lw,11205060570,30],p [bi,DI,w,V,cs,h,y,i,f,bE,e,o,y0,e0,g4,DJ,DK,x,bW] [354114410,e6,358433151,282513531,73719818,413870100,28339485,en,bu,320473341,18280869,cP,724512534,150746718,eD,er,ec,299782201,1],p [bi,w,q,V,yb,i,f,W,bE,e,c,o,cb,zX,e0,b,Ig,x,bJ] [3852089964,3376906872,6753723744,qh,wJ,x3,dx,xo,3242261476,7172720282,tS,lo,5791276632,th,l9,6723364968,l9,4240855710,30],p [bi,w,q,V,i,f,bO,bE,e,c,o,cb,yc,hn,e0,b,Ih,x,bJ] [3852089964,3376906872,6753723744,qh,x3,dx,wJ,3242261476,7172720282,tS,lo,5791276632,th,xo,l9,6723364968,l9,4240855710,30],p [bi,w,q,V,i,f,bE,e,c,o,cb,A0,hn,e0,A1,b,Ii,x,bJ] [3852089964,3376906872,6753723744,qh,x3,dx,3242261476,7172720282,tS,lo,5791276632,wJ,xo,l9,th,6723364968,l9,4240855710,30],p [bi,Im,w,q,V,i,f,bE,e,o,jC,e0,d9,In,Io,b,x,bF,bJ] [372448738,e4,331310558,662612116,gu,fv,bI,305085760,678991253,dy,721213014,153961842,fQ,es,eh,678716626,392184925,31900646,3],p [gH,bi,ho,q,f,eT,Is,d0,cl,dr,ey,It,hp,b,A3,B,bN,x,bJ] [oy,739849488,e4,1049585106,bI,2288275470,tL,dW,280347264,es,r3,dy,eh,1010027184,81698400,570039597,2333896986,261101181,3],p [yz,jI,bm,yA,h,d,f,cf,e,I,c,o,db,jK,rw,b,Jm,x,bY] [jm,1121272569,hh,ju,1388149734,ji,iU,1002249659,338460580,iQ,jp,248212065,1317236718,iN,lv,139669611,lv,jt,3],p [yz,jI,bm,h,d,W,cf,e,I,c,o,db,yB,ry,rw,b,Jo,x,bY] [jm,1121272569,hh,1388149734,ji,ju,1002249659,338460580,iQ,jp,248212065,1317236718,iN,iU,lv,139669611,lv,jt,3],p [yz,jI,bm,h,d,cf,e,I,c,o,db,Av,ry,rw,Aw,b,Jr,x,bY] [jm,1121272569,hh,1388149734,ji,1002249659,338460580,iQ,jp,248212065,1317236718,ju,iU,lv,iN,139669611,lv,jt,3],p [Jw,jI,bm,cs,h,d,cf,e,c,o,yC,Jx,rw,gM,Jz,JA,b,x,bY] [606796776,4435023897,5149752094,448825200,5856756807,3640782456,5893811234,1522094920,503155800,1489272390,14665421700,2202846477,2760890832,7300591632,978561162,568736118,3130629183,4962436176,18],p [w,V,yM,h,i,f,W,bE,e,c,o,dJ,yN,cz,e0,b,Ma,x,cj] [5710278945,jl,548318730,3798119223,1896269580,4960213350,1195286850,7676948182,2519297216,10059612210,qP,10052033244,826701720,wv,lr,9864556275,lr,8561119020,30],p [w,V,h,i,f,bO,bE,e,c,o,dJ,yO,rI,cz,e0,b,Mc,x,cj] [5710278945,jl,3798119223,1896269580,4960213350,548318730,7676948182,2519297216,10059612210,qP,10052033244,826701720,1195286850,wv,lr,9864556275,lr,8561119020,30],p [w,V,h,i,f,bE,e,c,o,dJ,AJ,rI,cz,e0,AK,b,Me,x,cj] [5710278945,jl,3798119223,1896269580,4960213350,7676948182,2519297216,10059612210,qP,10052033244,548318730,1195286850,wv,lr,826701720,9864556275,lr,8561119020,30],p [Mg,w,V,cs,h,i,f,bE,e,o,yP,cz,e0,gN,Mh,Mi,b,x,cj] [496021032,3426167367,3773640806,851205252,1938389433,1137761748,2976128010,4379180842,546879044,397732122,11045540970,1558553511,2038205412,6035767326,717172110,328991238,5918733765,4285466160,18],p [w,V,gQ,h,y,i,f,W,bE,e,l,c,o,bG,BA,cz,e0,V4,bk] [wI,wq,386707785,xL,w0,xg,1500,wW,x1,wX,w7,wg,wN,7982849058,xn,lq,iX,iX,15],p [w,V,h,y,i,f,bO,bE,e,l,c,o,bG,BC,t1,cz,e0,V5,bk] [wI,wq,xL,w0,xg,1500,386707785,x1,wX,w7,wg,wN,7982849058,xn,wW,lq,iX,iX,15],p [w,V,h,y,i,f,bE,e,l,c,o,bG,BE,t1,cz,e0,ze,V6,bk] [wI,wq,xL,w0,xg,1500,x1,wX,w7,wg,wN,7982849058,386707785,wW,lq,iX,xn,iX,15],p [V9,w,V,gQ,h,y,i,f,bE,e,l,o,op,cz,e0,dg,Va,Vb,bk] [xn,wI,wq,263419254,xL,w0,xg,1500,x1,wX,w7,wN,10330155933,lq,iX,wg,wW,123288531,15]]
end _F11_0
private theorem _k0:FQ.allOk 1 _F11_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F11_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F11_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F11_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F11_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F11_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _F11_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _F11_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _F11_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _F11_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _F11_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 13 _F11_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 14 _F11_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 14 _F11_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 14 _F11_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 15 _F11_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 15 _F11_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 15 _F11_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 15 _F11_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 15 _F11_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 15 _F11_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 15 _F11_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 16 _F11_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 16 _F11_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 16 _F11_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 16 _F11_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 16 _F11_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 16 _F11_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 16 _F11_0.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 16 _F11_0.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 16 _F11_0.c30=true:=by decide +kernel
private theorem _k31:FQ.allOk 16 _F11_0.c31=true:=by decide +kernel
private theorem _k32:FQ.allOk 16 _F11_0.c32=true:=by decide +kernel
private theorem _k33:FQ.allOk 16 _F11_0.c33=true:=by decide +kernel
private theorem _k34:FQ.allOk 16 _F11_0.c34=true:=by decide +kernel
private theorem _k35:FQ.allOk 16 _F11_0.c35=true:=by decide +kernel
private theorem _k36:FQ.allOk 17 _F11_0.c36=true:=by decide +kernel
private theorem _k37:FQ.allOk 17 _F11_0.c37=true:=by decide +kernel
private theorem _k38:FQ.allOk 17 _F11_0.c38=true:=by decide +kernel
private theorem _k39:FQ.allOk 17 _F11_0.c39=true:=by decide +kernel
private theorem _k40:FQ.allOk 17 _F11_0.c40=true:=by decide +kernel
private theorem _k41:FQ.allOk 17 _F11_0.c41=true:=by decide +kernel
private theorem _k42:FQ.allOk 17 _F11_0.c42=true:=by decide +kernel
private theorem _k43:FQ.allOk 18 _F11_0.c43=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashF1024x68p90f6fabd81:Rules53 .f 1024 ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G1:=h.pay.floor;have G3:=h.q.he.1;have G5:=h.q.hv.1;have G6:=h.q.hv.2;have G7:=h.q.hc;have G8:=h.q.hL;have G9:=h.q.hi;have Y0:=h.q.hr;have Y4:=h.limit;have Y5:=h.cz;have Y6:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact _P fun z=>FQ.f14 _k12 0 ezr erz ue G9 F9 Y5 l0 y0 un G7 h.pay.pos kz ur Y6 z
  ·rcases h.noGPay with m0|⟨m0,u5⟩|m0
   ·exact False.elim (FQ.f8 _k7 3 m0 h.so G6 h.b0 G5 G3 t0 az hz.hw)
   ·rcases h.cash67 with m1|⟨m1,m7⟩
    ·exact False.elim (FQ.f1 _k0 0 m0 m1)
    ·rcases splitGap53 h.modT (by decide) (514) with m2|m2
     ·rcases step53 w (0) with m3|m3
      ·rcases step53 T (2049) with m4|m4
       ·rcases splitGap53 h.modT (by decide) (512) with u0|u0
        ·exact _P fun z=>FQ.f15 _k15 22 ezr G8 G9 Y5 h.q.ha Y0 un G3 G7 t0 y0 m7 u0 Y6 m3 z
        ·exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 8 un u0 m4)
       ·rcases splitGap53 h.modT (by decide) (512) with u0|u0
        ·exact _P fun z=>FQ.f15 _k15 23 ezr m4 av G8 G9 Y5 G5 G3 G7 t0 y0 m7 u0 Y6 m3 z
        ·exact _P fun z=>FQ.f15 _k16 0 G1 ezr G8 G9 Y5 h.q.ha Y0 un G3 G7 y0 u0 m7 Y6 m3 z
      ·rcases h.uCases with m4|⟨m4,u6,n2,n6,Q2⟩
       ·exact _P fun z=>FQ.f15 _k16 1 ezr m3 erz G8 Y5 G3 G7 t0 y0 m7 az m2 Y6 m4 hz.hw z
       ·exact _P fun z=>FQ.f15 _k16 2 G1 ezr G6 G8 Y5 G5 G3 G7 m4 t0 y0 m7 az Y6 hz.hw z
     ·exact _P fun z=>FQ.f15 _k16 3 G1 ezr G6 erz G8 Y5 Y0 G3 G7 y0 m2 m7 az Y6 hz.hw z
   ·rcases h.zeros60 with ⟨m1,m7⟩|⟨m1,m7⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩
    ·rcases h.cash67 with m2|⟨m2,u2⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·exact _P fun z=>FQ.f15 _k16 4 ezr G6 av erz G8 Y5 Y0 G3 G7 t0 y0 u2 m0 Y6 hz.hw z
    ·exact _P fun z=>FQ.f15 _k16 5 ezr ez G8 F9 Y5 Y0 un G3 G7 t0 y0 m0 Y6 Y4 m7 z
    ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,u2⟩|m2|m2|m2
     ·exact False.elim (FQ.f1 _k0 0 m2 m1)
     ·exact False.elim (FQ.f3 _k2 0 m7 m2)
     ·exact _P fun z=>FQ.f15 _k16 6 ezr u3 erz G8 F9 Y5 un G3 G7 t0 y0 m9 Y6 m2 hz.hw z
     ·exact _P fun z=>FQ.f15 _k16 7 G6 erz G8 m2 Y5 G5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
     ·exact _P fun z=>FQ.f15 _k16 8 ezr erz G8 u2 m2 F9 Y5 Y0 un G3 G7 t0 y0 Y6 Y4 z
     ·exact _P fun z=>FQ.f15 _k16 9 G6 u3 erz G8 m2 Y5 G5 Y0 G3 G7 t0 y0 ut Y6 m1 z
     ·exact _P fun z=>FQ.f15 _k16 10 ezr G6 erz G8 m2 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
     ·exact _P fun z=>FQ.f15 _k16 11 ezr G6 erz G8 m2 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
    ·rcases h.zero67 with m2|m2|m2|⟨m2,u2⟩|m2|m2|m2
     ·exact False.elim (FQ.f1 _k0 0 m2 m1)
     ·exact False.elim (FQ.f3 _k2 0 m7 m2)
     ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m7 m3)
      ·exact _P fun z=>FQ.f15 _k16 12 erz G8 m2 Y5 G5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m3 z
      ·exact _P fun z=>FQ.f15 _k16 7 G6 erz G8 m3 Y5 G5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f15 _k16 8 ezr erz G8 u1 m3 F9 Y5 Y0 un G3 G7 t0 y0 Y6 Y4 z
      ·exact _P fun z=>FQ.f15 _k16 13 ezr ez G8 m3 F9 Y5 Y0 un G3 G7 t0 y0 m9 Y6 hz.hw z
      ·exact _P fun z=>FQ.f15 _k16 10 ezr G6 erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f15 _k16 11 ezr G6 erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
     ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m7 m3)
      ·exact _P fun z=>FQ.f15 _k16 14 ezr erz G8 u2 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m3 z
      ·exact _P fun z=>FQ.f15 _k16 7 G6 erz G8 m3 Y5 G5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f15 _k16 15 ezr ez erz G8 u1 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f15 _k16 16 ezr ez erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 z
      ·exact _P fun z=>FQ.f15 _k16 17 ezr ez erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f15 _k16 18 ezr ez erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
     ·exact _P fun z=>FQ.f15 _k16 19 ezr ez erz G8 m2 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 z
     ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m7 m3)
      ·exact _P fun z=>FQ.f15 _k16 20 ezr erz G8 m2 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m3 z
      ·exact _P fun z=>FQ.f15 _k16 7 G6 erz G8 m3 Y5 G5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f15 _k16 15 ezr ez erz G8 u1 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f15 _k16 16 ezr ez erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 z
      ·exact _P fun z=>FQ.f15 _k16 17 ezr ez erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f15 _k16 18 ezr ez erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
     ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m7 m3)
      ·exact _P fun z=>FQ.f15 _k16 21 ezr erz G8 m2 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m3 z
      ·exact _P fun z=>FQ.f15 _k16 22 G6 erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 hz.hw z
      ·exact _P fun z=>FQ.f15 _k16 15 ezr ez erz G8 u1 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f15 _k16 23 ezr G6 erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 z
      ·exact _P fun z=>FQ.f15 _k16 17 ezr ez erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f15 _k16 18 ezr ez erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
    ·exact _P fun z=>FQ.f15 _k17 0 G6 u3 erz G8 Y5 G5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 z
    ·rcases h.vCases with m2|⟨m2,u2,k7,p1,p2,k8⟩
     ·rcases h.zero67 with m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m7 m3)
      ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m1)
       ·exact False.elim (FQ.f3 _k2 0 m7 m4)
       ·exact _P fun z=>FQ.f15 _k17 1 erz G8 m3 Y5 G5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m4 z
       ·exact _P fun z=>FQ.f15 _k16 7 G6 erz G8 m4 Y5 G5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
       ·exact _P fun z=>FQ.f15 _k17 2 G8 u6 m4 Y5 Y0 G7 t0 y0 ut Y6 m1 Y4 m2 re hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 3 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m2 z
       ·exact _P fun z=>FQ.f15 _k17 4 G6 G8 m4 Y5 Y0 G7 t0 y0 ut Y6 m1 Y4 m2 re hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 5 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
      ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m1)
       ·exact False.elim (FQ.f3 _k2 0 m7 m4)
       ·exact _P fun z=>FQ.f15 _k17 6 erz G8 u1 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m4 m2 z
       ·exact _P fun z=>FQ.f15 _k17 7 G6 G8 m4 Y5 Y0 G7 t0 y0 ut Y6 m1 Y4 m2 re hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 8 G6 erz G8 u6 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
       ·exact _P fun z=>FQ.f15 _k17 3 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m2 z
       ·exact _P fun z=>FQ.f15 _k17 9 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
       ·exact _P fun z=>FQ.f15 _k17 5 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
      ·exact _P fun z=>FQ.f15 _k17 10 G6 erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m2 z
      ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m1)
       ·exact False.elim (FQ.f3 _k2 0 m7 m4)
       ·exact _P fun z=>FQ.f15 _k17 11 erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m4 m2 z
       ·exact _P fun z=>FQ.f15 _k17 7 G6 G8 m4 Y5 Y0 G7 t0 y0 ut Y6 m1 Y4 m2 re hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 8 G6 erz G8 u6 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
       ·exact _P fun z=>FQ.f15 _k17 3 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m2 z
       ·exact _P fun z=>FQ.f15 _k17 9 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
       ·exact _P fun z=>FQ.f15 _k17 5 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
      ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m1)
       ·exact False.elim (FQ.f3 _k2 0 m7 m4)
       ·exact _P fun z=>FQ.f15 _k17 12 erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m4 m2 z
       ·exact _P fun z=>FQ.f15 _k16 7 G6 erz G8 m4 Y5 G5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
       ·exact _P fun z=>FQ.f15 _k17 8 G6 erz G8 u6 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
       ·exact _P fun z=>FQ.f15 _k17 3 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m2 z
       ·exact _P fun z=>FQ.f15 _k17 9 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
       ·exact _P fun z=>FQ.f15 _k17 5 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m2
      rcases h.zero67 with m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m7 m3)
      ·exact _P fun z=>FQ.f15 _k17 13 u2 m2 ve G8 m3 G9 F9 Y5 G7 t0 vr y0 m9 Y6 k8 z
      ·exact _P fun z=>FQ.f15 _k17 14 u2 m2 ve G8 u1 G9 F9 Y5 G7 t0 vr y0 m9 Y6 k8 z
      ·exact _P fun z=>FQ.f15 _k17 15 u2 m2 ve G8 m3 G9 F9 Y5 G7 t0 vr y0 m9 Y6 k8 z
      ·exact _P fun z=>FQ.f15 _k17 16 u2 m2 ve G8 m3 G9 F9 Y5 G7 t0 vr y0 m9 Y6 k8 z
      ·exact _P fun z=>FQ.f15 _k17 17 u2 m2 ve G8 m3 G9 F9 Y5 G7 t0 vr y0 m9 Y6 k8 z
    ·rcases h.vCases with m2|⟨m2,u2,k7,p1,p2,k8⟩
     ·rcases h.zero67 with m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m7 m3)
      ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m1)
       ·exact False.elim (FQ.f3 _k2 0 m7 m4)
       ·exact _P fun z=>FQ.f15 _k17 18 erz G8 m3 Y5 G5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m4 z
       ·exact _P fun z=>FQ.f15 _k16 7 G6 erz G8 m4 Y5 G5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
       ·exact _P fun z=>FQ.f15 _k17 19 erz G8 u6 m4 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
       ·exact _P fun z=>FQ.f15 _k17 20 G6 G8 m4 Y5 Y0 G7 t0 y0 ut m9 Y6 m1 m2 re hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 4 G6 G8 m4 Y5 Y0 G7 t0 y0 ut Y6 m1 Y4 m2 re hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 5 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
      ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m1)
       ·exact False.elim (FQ.f3 _k2 0 m7 m4)
       ·exact _P fun z=>FQ.f15 _k17 21 erz G8 u1 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m4 m2 z
       ·exact _P fun z=>FQ.f15 _k16 7 G6 erz G8 m4 Y5 G5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
       ·exact _P fun z=>FQ.f15 _k17 8 G6 erz G8 u6 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
       ·exact _P fun z=>FQ.f15 _k17 22 G6 erz G8 m4 Y5 G5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 z
       ·exact _P fun z=>FQ.f15 _k17 9 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
       ·exact _P fun z=>FQ.f15 _k17 5 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
      ·exact _P fun z=>FQ.f15 _k17 23 G6 erz G8 m3 Y5 G5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 z
      ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m1)
       ·exact False.elim (FQ.f3 _k2 0 m7 m4)
       ·exact _P fun z=>FQ.f15 _k18 0 erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m4 m2 z
       ·exact _P fun z=>FQ.f15 _k17 7 G6 G8 m4 Y5 Y0 G7 t0 y0 ut Y6 m1 Y4 m2 re hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 8 G6 erz G8 u6 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
       ·exact _P fun z=>FQ.f15 _k17 22 G6 erz G8 m4 Y5 G5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 z
       ·exact _P fun z=>FQ.f15 _k17 9 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
       ·exact _P fun z=>FQ.f15 _k17 5 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
      ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m1)
       ·exact False.elim (FQ.f3 _k2 0 m7 m4)
       ·exact _P fun z=>FQ.f15 _k18 1 erz G8 m3 Y5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 m4 m2 z
       ·exact _P fun z=>FQ.f15 _k16 7 G6 erz G8 m4 Y5 G5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 z
       ·exact _P fun z=>FQ.f15 _k17 8 G6 erz G8 u6 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
       ·exact _P fun z=>FQ.f15 _k17 22 G6 erz G8 m4 Y5 G5 Y0 G3 G7 t0 y0 ut m9 Y6 m1 z
       ·exact _P fun z=>FQ.f15 _k17 9 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
       ·exact _P fun z=>FQ.f15 _k17 5 G6 erz G8 m4 Y5 Y0 G3 G7 t0 y0 ut Y6 m1 Y4 m2 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m2
      rcases h.zero67 with m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m7 m3)
      ·exact _P fun z=>FQ.f15 _k18 2 u2 m2 ve G8 m3 G9 F9 Y5 G7 t0 vr y0 m9 Y6 k8 z
      ·exact _P fun z=>FQ.f15 _k18 3 u2 m2 ve G8 u1 G9 F9 Y5 G7 t0 vr y0 m9 Y6 k8 z
      ·exact _P fun z=>FQ.f15 _k18 4 u2 m2 ve G8 m3 G9 F9 Y5 G7 t0 vr y0 m9 Y6 k8 z
      ·exact _P fun z=>FQ.f15 _k18 5 u2 m2 ve G8 m3 G9 F9 Y5 G7 t0 vr y0 m9 Y6 k8 z
      ·exact _P fun z=>FQ.f15 _k18 6 u2 m2 ve G8 m3 G9 F9 Y5 G7 t0 vr y0 m9 Y6 k8 z
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   exact _P fun z=>FQ.f14 _k12 1 ez uv G8 kwz G9 Y5 G7 h.pay.pos y0 kz ut tf Y6 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G2:=h.pay.pos;have G4:=h.q.he.2;have G8:=h.q.hL;have G9:=h.q.hi;have Y5:=h.cz;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m5,m6⟩|⟨m5,m6⟩
  ·rcases h.fix with m0|⟨m0,u5,k5⟩
   ·rcases hf with m1|m1
    ·rcases more (by omega) with m2|m2
     ·exact _P fun z=>FQ.f16 _k26 14 Y8 m2 av G8 G9 h.b0 F9 Y5 h.q.ha un G2 hg m6 m1 cm G4 z
     ·exact _P fun z=>FQ.f15 _k18 7 Y8 ie uv G8 F9 Y5 un G2 hg m5 m2 m6 cm h.bi G4 z
    ·rcases more (by omega) with m2|m2
     ·exact _P fun z=>FQ.f16 _k26 15 Y8 m2 av G8 G9 h.b0 Y5 h.q.ha G2 hg ut m5 m6 cm m0 G4 z
     ·exact _P fun z=>FQ.f15 _k18 7 Y8 ie uv G8 F9 Y5 un G2 hg m5 m2 m6 cm h.bi G4 z
   ·rcases h.cash67 with m1|⟨m1,m7⟩
    ·exact False.elim (FQ.f1 _k0 0 m0 m1)
    ·rcases hf with m2|m2
     ·rcases more (by omega) with m3|m3
      ·exact _P fun z=>FQ.f16 _k26 16 Y8 m3 av G8 G9 h.b0 Y5 h.q.ha G2 hg m0 m6 m2 cm u5 G4 z
      ·exact _P fun z=>FQ.f16 _k26 17 Y8 h.q.hv.2 av G8 Y5 G2 hg m0 m5 m7 m3 m6 cm u5 um G4 z
     ·rcases more (by omega) with m3|m3
      ·exact _P fun z=>FQ.f16 _k26 18 Y8 m3 av G8 G9 h.b0 Y5 h.q.ha h.q.hv.1 G2 hg m0 m5 m6 cm G4 z
      ·exact _P fun z=>FQ.f16 _k26 17 Y8 h.q.hv.2 av G8 Y5 G2 hg m0 m5 m7 m3 m6 cm u5 um G4 z
  ·exact _P fun z=>FQ.f15 _k18 8 her Y8 ie uv G8 m5 G9 Y5 G2 hg m6 ut cm h.bi gr z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G2:=h.pay.pos;have G4:=h.q.he.2;have G6:=h.q.hv.2;have G7:=h.q.hc;have G9:=h.q.hi;have Y5:=h.cz;have Y6:=h.bi;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m8|m8
  ·specialize eqn m8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f17 _k38 10 hk Y8 av G9 F9 Y5 hL h.q.ha h.q.hv.1 G7 G2 hg wax1 hs m0 wax0 G4 z
    ·exact _P fun z=>FQ.f16 _k26 19 hk Y8 G6 uv G9 F9 Y5 hL G7 G2 hg wax1 m0 Y6 wax0 G4 z
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f17 _k38 11 hk Y8 av G9 F9 Y5 h.q.ha h.q.hv.1 G7 G2 hg wax3 wax1 hs m0 wax0 G4 z
    ·exact _P fun z=>FQ.f16 _k26 20 hk Y8 G6 uv G9 F9 Y5 G7 G2 hg wax3 wax1 m0 Y6 wax0 G4 z
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f17 _k38 12 hk Y8 av G9 F9 Y5 h.q.ha h.q.hv.1 G7 G2 hg wax1 hs m0 wax3 wax0 G4 z
    ·exact _P fun z=>FQ.f16 _k26 21 hk Y8 G6 uv G9 F9 Y5 G7 G2 hg wax1 wax3 m0 Y6 wax0 G4 z
   ·rcases h.vCases with m0|⟨m0,u5,k5,u7,p4,Q0⟩
    ·exact _P fun z=>FQ.f15 _k18 9 m8 ue G9 F9 Y5 h.q.hr G7 G2 ur wax2 wax0 h.q.hs Y6 m0 uk z
    ·have vr:=hv m0
     exact _P fun z=>FQ.f15 _k18 10 m8 m0 hk Y8 G9 F9 Y5 G7 G2 vr wax2 wax0 Y6 Q0 G4 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact _P fun z=>FQ.f17 _k38 13 hk y Y8 av ue G9 F9 Y5 h.q.ha un G2 m8 hs m0 cm lmu G4 z
   ·rcases nearDiv53 nuq with m1|⟨m1,m7⟩
    ·exact _P fun z=>FQ.f16 _k26 22 hk y Y8 G6 uv G9 F9 Y5 G2 m8 m0 cm lmu Y6 m1 G4 z
    ·rcases h.bucket hg with m2|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 4 m2 m8)
     ·exact _P fun z=>FQ.f16 _k26 23 hk u2 y Y8 uv ue G9 Y5 G2 m8 rv ur ut m1 m7 Y6 z
     ·rcases h.vCases with m3|⟨m3,u1,k9,p0,n7,Q3⟩
      ·exact _P fun z=>FQ.f16 _k27 0 m2 y ue G9 F9 Y5 h.q.hr G2 u2 ur m1 m7 h.q.hs Y6 m3 uk z
      ·have vr:=hv m3
       exact _P fun z=>FQ.f16 _k27 1 m2 m3 hk y Y8 G9 F9 Y5 G2 vr u2 m1 m7 Y6 Q3 G4 z
     ·exact _P fun z=>FQ.f16 _k27 2 hk y Y8 uv ue G9 Y5 G2 rv ur ut u2 m1 m7 cm Y6 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G1:=h.pay.floor;have G2:=h.pay.pos;have G4:=h.q.he.2;have G5:=h.q.hv.1;have G6:=h.q.hv.2;have G7:=h.q.hc;have G8:=h.q.hL;have G9:=h.q.hi;have Y5:=h.cz;have Y7:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m8|⟨m8,k6⟩|⟨m8,k6⟩|⟨m8,k6⟩
  ·specialize one m8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 5 wax0 high.eq h.so G6 hw Y7 G5 h.q.ha hg)
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 6 wax0 high.eq h.so G6 hw Y7 G5 h.q.ha hg)
   ·exact _P fun z=>FQ.f16 _k27 3 wax0 high.eq av hw la Y7 F9 Y5 wax1 G5 G7 G2 hg wax2 ut G4 z
   ·rcases splitGap53 h.q.hp (by decide) (460) with m0|m0
    ·exact _P fun z=>FQ.f16 _k27 4 wax0 high.eq av la G8 Y7 F9 Y5 h.q.ha G5 G7 G2 hg wax1 m0 G4 z
    ·exact _P fun z=>FQ.f16 _k27 5 wax0 high.eq h.so av G8 G9 Y7 F9 Y5 un G7 G2 hg wax1 m0 G4 z
   ·exact _P fun z=>FQ.f16 _k27 6 wax0 high.eq av la G9 Y7 F9 Y5 wax1 G5 G7 G2 hg wax3 ut G4 z
   ·exact _P fun z=>FQ.f16 _k27 7 wax0 high.eq av la G8 G9 Y7 F9 Y5 G5 G7 G2 hg wax2 ut G4 z
   ·rcases h.mains60 high with ⟨m0,u5⟩|⟨m0,u5,k5,u7⟩|⟨m0,u5,k5,u7⟩|⟨m0,u5,k5,u7,p4⟩|⟨m0,u5,k5,u7,p4⟩
    ·rcases h.cash67 with m1|⟨m1,m7⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m1)
     ·exact _P fun z=>FQ.f16 _k27 8 wax0 m8 high.eq lm G1 G6 ie av uv Y5 wax1 G7 wax2 m7 h.bi high.w2 z
    ·exact _P fun z=>FQ.f16 _k27 9 wax0 m8 high.eq G6 Y5 wax1 G5 G7 wax2 ut k5 u7 h.bi m0 G4 high.w2 z
    ·exact _P fun z=>FQ.f16 _k27 10 wax0 m8 high.eq lm ie Y5 wax1 G7 wax2 ut high.w5 u7 h.bi m0 G4 high.w2 z
    ·exact _P fun z=>FQ.f16 _k27 11 wax0 m8 high.eq lm G6 ie Y5 wax1 G5 G7 wax2 ut u5 u7 h.bi m0 z
    ·exact _P fun z=>FQ.f16 _k27 11 wax0 m8 high.eq lm G6 ie Y5 wax1 G5 G7 wax2 ut u5 u7 h.bi m0 z
   ·rcases se m8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f16 _k27 12 m8 high.eq lm G1 G6 av G8 F9 Y5 G5 G7 y7 wax0 h.bi G4 high.w2 z
    ·exact _P fun z=>FQ.f16 _k27 13 m8 high.eq lm G1 G6 av G8 F9 Y5 G5 G7 wax1 ge8 h.bi G4 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f16 _k27 14 m8 high.eq k6 lm av la G8 G9 Y7 F9 Y5 G2 y ut G4 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f16 _k27 15 m8 high.eq lm av la G8 G9 Y7 F9 Y5 G2 y k6 ut G4 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f16 _k27 16 high.eq lm av la G8 G9 Y7 F9 Y5 G2 y ut m8 k6 G4 high.w2 z
theorem cashA128x68p7fe7469eb5:Rules53 .a 128 ⟨1630545684,1210231624,-1676618815,492780433,883226749,-1375991182,0,0,405588424,1075365550,27953100,82737355,-817905366,202265692,54364509,31596451,33710932⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G1:=h.pay.floor;have G2:=h.pay.pos;have G3:=h.q.he.1;have G4:=h.q.he.2;have G5:=h.q.hv.1;have G6:=h.q.hv.2;have G7:=h.q.hc;have G8:=h.q.hL;have G9:=h.q.hi;have Y0:=h.q.hr;have Y2:=h.q.hX;have Y4:=h.limit;have Y5:=h.cz;have Y6:=h.bi;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨m5,m6,u9,n1⟩|⟨m5,m6,u9,n1,Q4⟩|⟨m5,m6⟩|⟨m5,m6,u9⟩|⟨m5,m6⟩|⟨m5,m6,u9⟩|⟨m5,m6,u9⟩|⟨m5,m6⟩
  ·exact _P fun z=>FQ.f15 _k18 11 m5 ezr Y8 erz ue G9 Y5 m6 u9 n1 un G7 G2 F9 Y6 z
  ·exact _P fun z=>FQ.f15 _k18 12 m5 ezr Y8 erz ue G9 m6 u9 un G7 G2 F9 n1 Q4 Y6 z
  ·rcases h.fix with m0|⟨m0,u5,k5⟩
   ·rcases h.zeros60 with ⟨m1,m7⟩|⟨m1,m7⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m0)
    ·exact _P fun z=>FQ.f16 _k27 17 m5 ezr ez G6 G8 Y5 G5 G7 Y2 m6 ut rb Y6 Y4 m7 m0 z
    ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,u2⟩|m2|m2|m2
     ·exact False.elim (FQ.f1 _k0 0 m2 m0)
     ·exact False.elim (FQ.f3 _k2 1 m7 m2)
     ·exact _P fun z=>FQ.f16 _k27 18 m5 ez u3 erz G8 Y5 G5 Y0 G7 Y2 m6 ut m9 Y6 m2 m0 z
     ·exact _P fun z=>FQ.f16 _k27 19 m5 ez erz G8 m2 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 Y4 m0 z
     ·exact _P fun z=>FQ.f16 _k27 20 m5 ezr G6 erz G8 u2 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m0 z
     ·exact _P fun z=>FQ.f16 _k27 21 m5 G6 u3 erz G8 m2 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m0 z
     ·exact _P fun z=>FQ.f16 _k27 22 m5 G6 erz G8 m2 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 re m0 z
     ·exact _P fun z=>FQ.f16 _k27 23 m5 ezr G6 erz G8 m2 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m0 z
    ·rcases h.zero66 with m2|m2|m2|m2
     ·exact False.elim (FQ.f1 _k0 0 m2 m0)
     ·exact False.elim (FQ.f3 _k2 1 m7 m2)
     ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m0)
      ·exact False.elim (FQ.f3 _k2 1 m7 m3)
      ·rcases h.zero67 with m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m0)
       ·exact False.elim (FQ.f3 _k2 1 m7 m4)
       ·exact _P fun z=>FQ.f16 _k28 0 m5 erz G8 m4 Y5 Y0 G3 G7 Y2 m6 ut m9 Y6 hz.hw m3 m0 z
       ·exact _P fun z=>FQ.f16 _k28 1 m5 ezr erz G8 u6 Y5 Y0 G7 Y2 m6 ut m9 Y6 m3 m2 m0 z
       ·exact _P fun z=>FQ.f16 _k28 2 m5 ezr erz G8 m4 Y5 Y0 G7 Y2 m6 ut m9 Y6 m3 m2 m0 z
       ·exact _P fun z=>FQ.f16 _k28 3 m5 ezr erz G8 m4 Y5 Y0 G7 Y2 m6 ut m9 Y6 m3 m2 m0 z
       ·exact _P fun z=>FQ.f16 _k28 4 m5 ezr erz G8 m4 Y5 Y0 G7 Y2 m6 ut m9 Y6 m3 m2 m0 z
      ·exact _P fun z=>FQ.f16 _k28 5 m5 G6 erz G8 m3 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 Y4 m0 z
      ·exact _P fun z=>FQ.f16 _k28 6 m5 G6 erz G8 u1 m3 Y5 Y0 G7 Y2 m6 ut Y6 Y4 m2 m0 z
      ·exact _P fun z=>FQ.f16 _k28 7 m5 G6 erz G8 m3 Y5 G5 Y0 G7 Y2 m6 ut m9 Y6 m2 m0 z
      ·exact _P fun z=>FQ.f16 _k28 8 m5 G6 erz G8 m3 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m2 m0 z
      ·exact _P fun z=>FQ.f16 _k28 9 m5 G6 erz G8 m3 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m2 m0 z
     ·exact _P fun z=>FQ.f16 _k28 10 m5 ezr erz G8 G9 Y5 G5 un G7 F9 Y2 m6 m9 Y6 m2 G4 z
    ·exact _P fun z=>FQ.f16 _k28 11 m5 ezr ez u3 erz G8 Y5 G5 G7 F9 Y2 m6 ut m9 Y6 hz.hw z
    ·rcases h.noGPay with m2|⟨m2,u2⟩|m2
     ·exact False.elim (FQ.f8 _k7 4 m5 m2 Y8 G6 h.b0 G5 G3 az hz.hw)
     ·exact False.elim (FQ.f1 _k0 0 m2 m0)
     ·rcases h.zero67 with m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m0)
      ·exact False.elim (FQ.f3 _k2 1 m7 m3)
      ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m0)
       ·exact False.elim (FQ.f3 _k2 1 m7 m4)
       ·exact _P fun z=>FQ.f16 _k28 12 m5 erz G8 m3 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m4 m0 z
       ·exact _P fun z=>FQ.f16 _k27 19 m5 ez erz G8 m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k28 13 m5 ez erz G8 u6 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k28 14 m5 ez erz G8 m4 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m0 z
       ·exact _P fun z=>FQ.f16 _k28 15 m5 ez erz G8 m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k28 16 m5 ez erz G8 m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 Y4 m0 z
      ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m0)
       ·exact False.elim (FQ.f3 _k2 1 m7 m4)
       ·exact _P fun z=>FQ.f16 _k28 17 m5 ezr erz G8 u1 m3 Y5 Y0 G7 Y2 m6 ut Y6 m4 re m0 z
       ·exact _P fun z=>FQ.f16 _k27 19 m5 ez erz G8 m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k28 18 m5 ez G6 erz G8 u6 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k28 19 m5 G6 erz G8 m4 Y5 G5 Y0 G7 Y2 m6 ut m9 Y6 hz.hw m0 z
       ·exact _P fun z=>FQ.f16 _k28 20 m5 ez G6 erz G8 m4 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k28 21 m5 ez G6 erz G8 m4 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m0 z
      ·exact _P fun z=>FQ.f16 _k28 22 m5 G6 erz G8 m3 Y5 G5 Y0 G7 Y2 m6 ut m9 Y6 hz.hw m0 z
      ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m0)
       ·exact False.elim (FQ.f3 _k2 1 m7 m4)
       ·exact _P fun z=>FQ.f16 _k28 23 m5 ezr erz G8 m3 Y5 Y0 G7 Y2 m6 ut m9 Y6 m4 re m0 z
       ·exact _P fun z=>FQ.f16 _k27 19 m5 ez erz G8 m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k28 18 m5 ez G6 erz G8 u6 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k28 19 m5 G6 erz G8 m4 Y5 G5 Y0 G7 Y2 m6 ut m9 Y6 hz.hw m0 z
       ·exact _P fun z=>FQ.f16 _k28 20 m5 ez G6 erz G8 m4 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k28 21 m5 ez G6 erz G8 m4 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m0 z
      ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m0)
       ·exact False.elim (FQ.f3 _k2 1 m7 m4)
       ·exact _P fun z=>FQ.f16 _k29 0 m5 ezr erz G8 m3 Y5 Y0 G7 Y2 m6 ut m9 Y6 m4 re m0 z
       ·exact _P fun z=>FQ.f16 _k27 19 m5 ez erz G8 m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k28 18 m5 ez G6 erz G8 u6 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k28 19 m5 G6 erz G8 m4 Y5 G5 Y0 G7 Y2 m6 ut m9 Y6 hz.hw m0 z
       ·exact _P fun z=>FQ.f16 _k28 20 m5 ez G6 erz G8 m4 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k28 21 m5 ez G6 erz G8 m4 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m0 z
    ·rcases h.noGPay with m2|⟨m2,u2⟩|m2
     ·exact False.elim (FQ.f8 _k7 4 m5 m2 Y8 G6 h.b0 G5 G3 az hz.hw)
     ·exact False.elim (FQ.f1 _k0 0 m2 m0)
     ·rcases h.zero67 with m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m0)
      ·exact False.elim (FQ.f3 _k2 1 m7 m3)
      ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m0)
       ·exact False.elim (FQ.f3 _k2 1 m7 m4)
       ·exact _P fun z=>FQ.f16 _k29 1 m5 erz G8 m3 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m4 m0 z
       ·exact _P fun z=>FQ.f16 _k28 5 m5 G6 erz G8 m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k29 2 m5 ezr ez erz G8 m4 Y5 G5 Y0 un G7 F9 Y2 m6 Y6 Y4 z
       ·exact _P fun z=>FQ.f16 _k29 3 m5 ez erz G8 m4 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m0 z
       ·exact _P fun z=>FQ.f16 _k28 15 m5 ez erz G8 m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k28 16 m5 ez erz G8 m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 Y4 m0 z
      ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m0)
       ·exact False.elim (FQ.f3 _k2 1 m7 m4)
       ·exact _P fun z=>FQ.f16 _k29 4 m5 ezr erz G8 u1 Y5 Y0 G7 Y2 m6 ut m9 Y6 m4 re m0 z
       ·exact _P fun z=>FQ.f16 _k29 5 m5 ez erz G8 m4 Y5 Y0 G3 G7 Y2 m6 ut Y6 Y4 hz.hw m0 z
       ·exact _P fun z=>FQ.f16 _k29 6 m5 ezr ez erz G8 m4 Y5 G5 un G7 F9 Y2 m6 Y6 Y4 hz.hw z
       ·exact _P fun z=>FQ.f16 _k29 7 m5 G6 erz G8 m4 Y5 G5 Y0 G7 Y2 m6 ut m9 Y6 hz.hw m0 z
       ·exact _P fun z=>FQ.f16 _k29 8 m5 ezr G6 erz G8 m4 Y5 G5 un G7 F9 Y2 m6 Y6 Y4 hz.hw z
       ·exact _P fun z=>FQ.f16 _k28 21 m5 ez G6 erz G8 m4 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m0 z
      ·exact _P fun z=>FQ.f16 _k29 9 m5 G6 erz G8 m3 Y5 G5 Y0 G7 Y2 m6 ut m9 Y6 hz.hw m0 z
      ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m0)
       ·exact False.elim (FQ.f3 _k2 1 m7 m4)
       ·exact _P fun z=>FQ.f16 _k29 10 m5 ezr erz G8 m3 Y5 Y0 G7 Y2 m6 ut m9 Y6 m4 re m0 z
       ·exact _P fun z=>FQ.f16 _k27 19 m5 ez erz G8 m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k29 11 m5 ezr G6 erz G8 u6 Y5 G5 un G7 F9 Y2 m6 Y6 Y4 hz.hw z
       ·exact _P fun z=>FQ.f16 _k29 7 m5 G6 erz G8 m4 Y5 G5 Y0 G7 Y2 m6 ut m9 Y6 hz.hw m0 z
       ·exact _P fun z=>FQ.f16 _k29 8 m5 ezr G6 erz G8 m4 Y5 G5 un G7 F9 Y2 m6 Y6 Y4 hz.hw z
       ·exact _P fun z=>FQ.f16 _k28 21 m5 ez G6 erz G8 m4 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m0 z
      ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m0)
       ·exact False.elim (FQ.f3 _k2 1 m7 m4)
       ·exact _P fun z=>FQ.f16 _k29 12 m5 ezr erz G8 m3 Y5 Y0 G7 Y2 m6 ut m9 Y6 m4 re m0 z
       ·exact _P fun z=>FQ.f16 _k27 19 m5 ez erz G8 m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k28 18 m5 ez G6 erz G8 u6 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k29 7 m5 G6 erz G8 m4 Y5 G5 Y0 G7 Y2 m6 ut m9 Y6 hz.hw m0 z
       ·exact _P fun z=>FQ.f16 _k28 20 m5 ez G6 erz G8 m4 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m0 z
       ·exact _P fun z=>FQ.f16 _k28 21 m5 ez G6 erz G8 m4 Y5 G5 Y0 G7 Y2 m6 ut Y6 Y4 m0 z
   ·rcases h.cash67 with m1|⟨m1,m7⟩
    ·exact False.elim (FQ.f1 _k0 0 m0 m1)
    ·exact _P fun z=>FQ.f16 _k29 13 m5 G1 ezr av erz G8 Y5 G5 Y0 G3 G7 Y2 m6 ur m7 Y6 z
  ·exact _P fun z=>FQ.f16 _k29 14 m5 G1 ezr ez G6 G8 G5 G7 m6 Y2 u9 az rb Y6 hz.hw re z
  ·exact _P fun z=>FQ.f16 _k29 15 G1 ezr ez G6 G8 Y5 G5 G7 Y2 m6 m5 az rb Y6 hz.hw re z
  ·rcases h.vCases with m0|⟨m0,u5,k5,u7,p4,Q0⟩
   ·rcases h.fix with m1|⟨m1,m7,u3⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with m2|m2
     ·exact False.elim (FQ.f6 _k5 1 m5 ez kwz G5 m2)
     ·rcases h.zeros60 with ⟨m3,u1⟩|⟨m3,u1⟩|⟨m3,u1,k9,p0⟩|⟨m3,u1,k9,p0⟩|⟨m3,u1,k9,p0⟩|⟨m3,u1,k9,p0⟩|⟨m3,u1,k9,p0⟩
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m4|m4
       ·rcases step53 w (0) with u0|u0
        ·exact _P fun z=>FQ.f15 _k18 13 m5 G8 m6 kwz G9 Y5 G7 G2 u9 m2 ut Y6 u0 m0 m1 z
        ·exact _P fun z=>FQ.f17 _k38 14 ez u0 Y8 G8 m6 h.b0 Y5 G5 G7 G2 u9 m2 ut m4 ay u1 m1 z
       ·rcases step53 w (0) with u0|u0
        ·exact _P fun z=>FQ.f15 _k18 13 m5 G8 m6 kwz G9 Y5 G7 G2 u9 m2 ut Y6 u0 m0 m1 z
        ·exact _P fun z=>FQ.f15 _k18 14 m5 ez u0 Y8 G8 m6 h.b0 Y5 G5 G7 G2 u9 ut G4 m1 z
      ·exact _P fun z=>FQ.f16 _k29 16 m5 G1 ez Y8 u1 k9 G8 m6 Y5 G7 u9 ut Y6 m0 G4 m1 z
      ·exact _P fun z=>FQ.f16 _k29 17 m5 Y8 u1 k9 G8 m6 G9 Y5 G7 u9 ut p0 Y6 m0 G4 m1 z
      ·exact _P fun z=>FQ.f16 _k29 16 m5 G1 ez Y8 u1 k9 G8 m6 Y5 G7 u9 ut Y6 m0 G4 m1 z
      ·exact _P fun z=>FQ.f16 _k29 18 m5 Y8 u1 k9 G8 m6 G9 Y5 G7 u9 ut p0 Y6 m0 G4 m1 z
      ·exact _P fun z=>FQ.f16 _k29 19 m5 Y8 u1 k9 G8 m6 G9 Y5 G7 u9 ut p0 Y6 m0 G4 m1 z
    ·rcases h.uCases with m2|⟨m2,u2,k7,p1,p2⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with m3|m3
      ·exact False.elim (FQ.f6 _k5 1 m5 ez kwz G5 m3)
      ·rcases splitGap53 h.modT (by decide) (0) with m4|m4
       ·exact False.elim (FQ.f2 _k1 0 m1 m4 m2)
       ·exact _P fun z=>FQ.f15 _k18 15 m5 Y8 G8 m6 G9 Y5 G7 G2 u9 m3 m4 Y6 m0 m2 G4 z
     ·rcases h.cash67 with m3|⟨m3,u1⟩
      ·exact False.elim (FQ.f1 _k0 0 m1 m3)
      ·rcases splitGap53 h.q.hp (by decide) (15) with m4|m4
       ·exact False.elim (FQ.f6 _k5 1 m5 ez kwz G5 m4)
       ·rcases step53 T (10) with u0|u0
        ·exact _P fun z=>FQ.f16 _k29 20 m5 G8 m6 G9 Y5 G7 m2 k7 u9 m4 u1 Y6 m0 uk G4 u0 z
        ·exact _P fun z=>FQ.f14 _k12 2 u0 G8 m6 G9 Y5 G7 G2 u9 m4 Y6 m0 uk um G4 z
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
    rcases h.neg hz with m1|⟨m1,m7⟩
    ·exact _P fun z=>FQ.f15 _k18 16 m5 m0 ve G8 m6 G9 Y5 m1 G7 G2 F9 u7 u9 Y6 Q0 z
    ·exact _P fun z=>FQ.f15 _k18 17 m5 m0 ve G8 m6 G9 Y5 G7 G2 F9 u9 kz Y6 m7 Q0 z
  ·exact _P fun z=>FQ.f15 _k18 18 m5 ez uv G8 kwz G9 G7 G2 m6 Y2 u9 kz ut Y6 uk z
  ·exact _P fun z=>FQ.f15 _k18 19 ez m6 uv G8 kwz G9 Y5 G7 G2 Y2 kz ut m5 Y6 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G2:=h.pay.pos;have G4:=h.q.he.2;have G8:=h.q.hL;have G9:=h.q.hi;have Y2:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨m5,m6⟩|⟨m5,m6,u9⟩|⟨m5,m6,u9⟩|⟨m5,m6⟩
  ·rcases hf with m0|m0
   ·exact _P fun z=>FQ.f16 _k29 21 m6 h.q.hv.2 uv G8 G9 h.cz G2 F9 hg Y2 m0 cm h.bi uk G4 z
   ·exact _P fun z=>FQ.f17 _k38 15 m6 m0 h.so av G8 G9 h.cz h.q.ha h.q.hv.1 G2 F9 hg Y2 m5 cm h.bi G4 z
  ·rcases hf with m0|m0
   ·exact _P fun z=>FQ.f16 _k29 22 h.so h.q.hv.2 uv G8 m5 h.cz G2 F9 hg Y2 u9 ut m0 cm h.bi G4 z
   ·exact _P fun z=>FQ.f17 _k38 16 m0 h.so av G8 G9 h.cz h.q.ha h.q.hv.1 G2 F9 hg Y2 u9 m6 cm h.bi G4 z
  ·exact _P fun z=>FQ.f16 _k29 23 m5 her h.so ie uv G9 h.cz m6 G2 hg Y2 u9 ut cm h.bi gr z
  ·exact _P fun z=>FQ.f17 _k38 17 h.pay.floor her ie av uv G8 G9 h.cz F9 Y2 m6 m5 cm h.bi gr hw G4 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G2:=h.pay.pos;have G4:=h.q.he.2;have G5:=h.q.hv.1;have G6:=h.q.hv.2;have G7:=h.q.hc;have G9:=h.q.hi;have Y5:=h.cz;have Y6:=h.bi;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m8|m8
  ·specialize eqn m8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f18 _k43 9 hk Y8 av hX G9 Y5 hL h.q.ha G5 G7 G2 F9 hg wax1 m0 Y6 wax0 G4 z
    ·exact _P fun z=>FQ.f17 _k38 18 hk Y8 G6 uv hX Y5 hL G7 G2 F9 hg wax1 ut m0 Y6 wax0 G4 z
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f18 _k43 10 hk Y8 av G9 Y5 wax2 h.q.ha G5 G7 G2 F9 hg wax3 wax1 m0 Y6 wax0 G4 z
    ·exact _P fun z=>FQ.f17 _k38 19 hk Y8 G6 uv Y5 wax2 G7 G2 F9 hg wax3 wax1 ut m0 Y6 wax0 G4 z
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f18 _k43 11 hk Y8 av G9 Y5 h.q.ha G5 G7 G2 F9 hg wax2 wax1 m0 wax3 Y6 wax0 G4 z
    ·exact _P fun z=>FQ.f17 _k38 20 hk Y8 G6 uv Y5 G7 G2 F9 hg wax2 wax1 ut wax3 m0 Y6 wax0 G4 z
   ·exact _P fun z=>FQ.f16 _k30 0 m8 hk Y8 ue G9 Y5 G7 G2 F9 wax2 rv ur ut wax1 wax0 Y6 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact _P fun z=>FQ.f18 _k43 12 y Y8 av ue G9 Y5 h.q.ha G5 G2 F9 m8 hs m0 cm lmu xmu Y6 G4 z
   ·rcases nearDiv53 nuq with m1|⟨m1,m7⟩
    ·exact _P fun z=>FQ.f17 _k38 21 hk y Y8 G6 uv Y5 G2 F9 m8 ut m0 cm lmu xmu Y6 m1 G4 z
    ·rcases h.bucket hg with m2|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩
     ·exact False.elim (FQ.f1 _k0 2 m2 m8)
     ·exact _P fun z=>FQ.f17 _k38 22 hk u2 y Y8 ue G9 Y5 G2 F9 m8 rv ur ut m1 m7 xmu Y6 z
     ·exact _P fun z=>FQ.f17 _k38 23 m2 hk y Y8 ue G9 Y5 G2 F9 u2 rv ur ut m1 m7 xmu Y6 z
     ·exact _P fun z=>FQ.f17 _k39 0 hk y Y8 ue G9 Y5 G2 F9 rv ur ut u2 m1 m7 cm xmu Y6 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G1:=h.pay.floor;have G2:=h.pay.pos;have G4:=h.q.he.2;have G5:=h.q.hv.1;have G6:=h.q.hv.2;have G7:=h.q.hc;have G8:=h.q.hL;have G9:=h.q.hi;have Y1:=h.q.ha;have Y2:=h.q.hX;have Y5:=h.cz;have Y6:=h.bi;have Y7:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m8|⟨m8,k6⟩|⟨m8,k6⟩|⟨m8,k6⟩
  ·specialize one m8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 5 wax0 high.eq h.so G6 hw Y7 G5 Y1 hg)
   ·exact False.elim (FQ.f8 _k7 6 wax0 high.eq h.so G6 hw Y7 G5 Y1 hg)
   ·exact _P fun z=>FQ.f17 _k39 1 wax0 high.eq h.so ie av hw la Y7 Y5 wax1 G5 G7 G2 F9 hg Y2 wax2 z
   ·exact _P fun z=>FQ.f17 _k39 2 wax0 high.eq h.so av la G8 G9 Y7 Y5 G5 h.q.he.1 G7 G2 F9 hg Y2 wax1 z
   ·exact _P fun z=>FQ.f17 _k39 3 wax0 high.eq h.so av la wax2 G9 Y7 Y5 wax1 G5 h.q.he.1 G7 G2 F9 hg wax3 z
   ·rcases step53 r (89) with m0|m0
    ·exact _P fun z=>FQ.f17 _k39 4 wax0 high.eq ie av la G8 Y7 Y5 wax1 G5 un G7 G2 F9 hg wax2 m0 z
    ·rcases h.vCases with m1|⟨m1,m7,u3,m9,n3,n0⟩
     ·rcases h.uCases with m2|⟨m2,u2,k7,p1,p2⟩
      ·exact _P fun z=>FQ.f17 _k39 5 m8 high.eq m0 la G8 G9 Y7 Y5 wax1 G7 G2 F9 wax2 m1 m2 G4 z
      ·exact _P fun z=>FQ.f17 _k39 6 wax0 high.eq h.so G8 G9 Y5 wax1 G7 G2 hg u2 k7 wax2 Y6 m1 um G4 z
     ·exact _P fun z=>FQ.f17 _k39 7 wax0 high.eq m7 m1 h.so G8 G9 Y5 wax1 G7 G2 F9 hg wax2 Y6 n0 G4 z
   ·rcases h.mains60 high with ⟨m0,u5⟩|⟨m0,u5,k5,u7⟩|⟨m0,u5,k5,u7⟩|⟨m0,u5,k5,u7,p4⟩|⟨m0,u5,k5,u7,p4⟩
    ·rcases h.cash67 with m1|⟨m1,m7⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m1)
     ·exact _P fun z=>FQ.f17 _k39 8 wax0 m8 high.eq lm G1 ie av uv G9 Y5 wax1 G7 Y2 wax2 m7 Y6 high.w2 z
    ·rcases step53 p (373) with m1|m1
     ·exact _P fun z=>FQ.f17 _k39 9 wax0 m8 high.eq G6 u5 Y5 wax1 G5 G7 Y2 wax2 ut u7 Y6 G4 m1 m0 z
     ·rcases h.vCases with m2|⟨m2,u2,k7,p1,p2,k8⟩
      ·rcases step53 b (0) with m3|m3
       ·exact _P fun z=>FQ.f17 _k39 10 wax0 m8 high.eq lm m1 Y5 wax1 Y1 G7 Y2 wax2 ut u7 m3 high.w2 m2 m0 z
       ·exact _P fun z=>FQ.f17 _k39 11 wax0 m8 high.eq lm m3 m1 ie Y5 wax1 Y1 G7 Y2 wax2 ut Y6 m2 m0 z
      ·exact _P fun z=>FQ.f17 _k39 12 wax0 m8 high.eq u2 m2 G6 Y5 wax1 G7 F9 Y2 wax2 u7 Y6 high.w2 k8 G4 z
    ·rcases h.vCases with m1|⟨m1,m7,u3,m9,n3,n0⟩
     ·exact _P fun z=>FQ.f17 _k39 13 wax0 m8 high.eq lm Y5 wax1 Y1 G7 u5 Y2 wax2 ut u7 Y6 m1 G4 m0 z
     ·exact False.elim (FQ.f6 _k5 2 m1 m7 G9 k5 G4 high.w2)
    ·exact _P fun z=>FQ.f17 _k39 14 wax0 m8 high.eq lm G6 ie Y5 wax1 G5 G7 Y2 wax2 ut u5 u7 Y6 m0 z
    ·exact _P fun z=>FQ.f17 _k39 14 wax0 m8 high.eq lm G6 ie Y5 wax1 G5 G7 Y2 wax2 ut u5 u7 Y6 m0 z
   ·rcases se m8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f17 _k39 15 m8 high.eq lm G1 G6 av G8 Y5 G5 G7 Y2 wax1 ut wax0 Y6 high.w2 G4 z
    ·exact _P fun z=>FQ.f17 _k39 16 m8 high.eq lm G1 G6 av G8 Y5 G5 G7 Y2 wax1 ut ge8 Y6 high.w2 G4 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k39 17 m8 high.eq k6 lm av la G8 G9 Y7 Y5 G2 F9 Y2 y ut high.w2 G4 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k39 18 m8 high.eq lm av la G8 G9 Y7 Y5 G2 F9 Y2 y k6 ut high.w2 G4 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k39 19 high.eq lm av la G8 G9 Y7 Y5 G2 F9 Y2 y ut m8 k6 high.w2 G4 z
theorem cashE64x68p7e9c8d0cf3:EvenRules53 64 ⟨466400316,20939660,-568547085,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G2:=h.pay.pos;have G4:=h.q.he.2;have G5:=h.q.hv.1;have G7:=h.q.hc;have Y6:=h.bi;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with m0|m0|m0
  ·rcases h.zeros60 with ⟨m1,m7⟩|⟨m1,m7⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩
   ·rcases splitGap53 h.modT (by decide) (0) with m2|m2
    ·exact _P fun z=>FQ.f13 _k11 0 m0 ezr ez Y8 av G7 G2 G5 m1 az m2 Y6 ay z
    ·rcases step53 r (0) with m3|m3
     ·rcases step53 k (-1) with m4|m4
      ·exact _P fun z=>FQ.f13 _k11 1 m0 ez Y8 yn G7 G2 G5 h.q.hr un h.q.he.1 m2 m4 z
      ·exact _P fun z=>FQ.f13 _k11 2 m0 ezr m4 yn h.q.hi G7 G2 un m2 Y6 m3 re z
     ·rcases step53 e (0) with m4|m4
      ·rcases splitGap53 h.q.hp (by decide) (0) with u0|u0
       ·exact False.elim (FQ.f2 _k1 5 m3 u0 m4)
       ·exact _P fun z=>FQ.f13 _k11 3 m0 Y8 h.q.hv.2 G7 G2 G5 un u0 m2 az Y6 m4 ay z
      ·exact _P fun z=>FQ.f13 _k11 4 m0 ez m4 Y8 erz G7 G2 G5 un m2 az Y6 ay z
   ·rcases step53 r (0) with m2|m2
    ·rcases step53 k (-1) with m3|m3
     ·exact _P fun z=>FQ.f13 _k11 5 m0 ez Y8 F9 G7 G2 G5 h.q.hr un h.q.he.1 m3 m7 ay z
     ·exact _P fun z=>FQ.f13 _k11 6 m0 ezr m3 yn h.q.hi F9 G7 G2 un Y6 m2 re z
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m3|m3
     ·exact _P fun z=>FQ.f13 _k11 7 m0 ez m2 erz F9 G7 G2 G5 un m3 Y6 m7 ay z
     ·rcases step53 e (0) with m4|m4
      ·rcases splitGap53 h.q.hp (by decide) (0) with u0|u0
       ·exact False.elim (FQ.f2 _k1 5 m2 u0 m4)
       ·exact _P fun z=>FQ.f13 _k11 8 m0 Y8 h.q.hv.2 F9 G7 G2 G5 un u0 Y6 m7 m4 ay z
      ·exact _P fun z=>FQ.f13 _k11 9 m0 ez m4 Y8 erz F9 G7 G2 G5 un Y6 m7 ay z
   ·rcases step53 k (0) with m2|m2
    ·exact _P fun z=>FQ.f13 _k11 10 m0 ez Y8 m7 u3 F9 G7 G2 G5 un Y6 m2 ay z
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m3|m3
     ·exact _P fun z=>FQ.f13 _k11 11 m0 ez m2 erz F9 G7 G2 un az m3 Y6 G4 ay z
     ·exact _P fun z=>FQ.f13 _k11 12 m0 ez m2 Y8 m7 F9 G7 G2 un m3 ya Y6 G4 z
   ·rcases step53 k (0) with m2|m2
    ·exact _P fun z=>FQ.f13 _k11 10 m0 ez Y8 m7 u3 F9 G7 G2 G5 un Y6 m2 ay z
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m3|m3
     ·exact _P fun z=>FQ.f13 _k11 11 m0 ez m2 erz F9 G7 G2 un az m3 Y6 G4 ay z
     ·exact _P fun z=>FQ.f13 _k11 13 m0 ez m2 Y8 erz F9 G7 G2 un m3 Y6 G4 z
   ·rcases step53 k (0) with m2|m2
    ·exact _P fun z=>FQ.f13 _k11 10 m0 ez Y8 m7 u3 F9 G7 G2 G5 un Y6 m2 ay z
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m3|m3
     ·exact _P fun z=>FQ.f13 _k11 11 m0 ez m2 erz F9 G7 G2 un az m3 Y6 G4 ay z
     ·exact _P fun z=>FQ.f13 _k11 12 m0 ez m2 Y8 m7 F9 G7 G2 un m3 ya Y6 G4 z
   ·rcases step53 k (0) with m2|m2
    ·exact _P fun z=>FQ.f13 _k11 10 m0 ez Y8 m7 u3 F9 G7 G2 G5 un Y6 m2 ay z
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m3|m3
     ·exact _P fun z=>FQ.f13 _k11 14 m0 ez m2 Y8 m7 erz F9 G7 un m9 m3 Y6 ay z
     ·exact _P fun z=>FQ.f13 _k11 13 m0 ez m2 Y8 erz F9 G7 G2 un m3 Y6 G4 z
   ·rcases step53 a (2) with m2|m2
    ·exact _P fun z=>FQ.f13 _k11 15 m0 ez Y8 m7 u3 erz F9 G7 un m9 Y6 ay m2 z
    ·rcases step53 k (0) with m3|m3
     ·exact _P fun z=>FQ.f13 _k11 16 m0 ez m2 Y8 m7 F9 G7 G2 G5 un Y6 m3 ay z
     ·exact _P fun z=>FQ.f13 _k11 17 m0 ez m3 Y8 m7 F9 G7 G2 G5 un m9 Y6 ay z
  ·exact _P fun z=>FQ.f13 _k11 18 h.pay.floor Y8 h.q.hv.2 erz F9 G7 G5 un h.q.he.1 m0 az Y6 ay z
  ·exact _P fun z=>FQ.f13 _k11 19 ez Y8 kwz yn F9 G7 G2 G5 un m0 Y6 G4 z
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact _P fun z=>FQ.f14 _k12 3 h.so ie yn h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 h.q.hr un h.q.he.1 hg h.bi hw z
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G1:=h.pay.floor;have G2:=h.pay.pos;have G3:=h.q.he.1;have G4:=h.q.he.2;have G5:=h.q.hv.1;have G6:=h.q.hv.2;have G7:=h.q.hc;have G9:=h.q.hi;have Y1:=h.q.ha;have Y6:=h.bi;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with m0|m0
  ·rcases step53 k (42) with m1|m1
   ·rcases h.mains60 high.toHigh53 with ⟨m2,u2⟩|⟨m2,u2,k7,p1⟩|⟨m2,u2,k7,p1⟩|⟨m2,u2,k7,p1,p2⟩|⟨m2,u2,k7,p1,p2⟩
    ·rcases splitGap53 h.modT (by decide) (0) with m3|m3
     ·exact False.elim (FQ.f8 _k7 9 lm G6 av G5 m2 hg m0 m3 G4)
     ·rcases splitMultiple53 hb0 (by decide) (2) with m4|m4
      ·exact False.elim (FQ.f9 _k8 0 high.eq Y8 G6 h.b0 G5 Y1 hg m4 m0 G4)
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 9 lm G6 G5 Y1 high.w5 m4 m0 m1 G4)
    ·rcases step53 e (0) with m3|m3
     ·exact False.elim (FQ.f5 _k4 0 high.eq u2 Y1 hg m0 m3)
     ·rcases splitMultiple53 hb0 (by decide) (2) with m4|m4
      ·exact False.elim (FQ.f9 _k8 0 high.eq Y8 G6 h.b0 G5 Y1 hg m4 m0 G4)
      ·exact False.elim (FQ.f5 _k4 1 u2 Y1 m4 m0 m1 G4)
    ·rcases step53 w (85) with m3|m3
     ·exact False.elim (FQ.f9 _k8 1 high.eq la h.b0 G5 Y1 hg k7 m1 G4 m3)
     ·exact False.elim (FQ.f6 _k5 5 m3 Y8 h.b0 G5 u2 m1 G4)
    ·exact False.elim (FQ.f7 _k6 0 high.eq lm G6 ie G5 hg u2 m0)
    ·exact False.elim (FQ.f7 _k6 0 high.eq lm G6 ie G5 hg u2 m0)
   ·rcases step53 r (42) with m2|m2
    ·exact False.elim (FQ.f6 _k5 6 lm G6 ie G5 Y1 hg m2)
    ·rcases h.bucket hg with m3|⟨m3,u1⟩|⟨m3,u1⟩|⟨m3,u1⟩
     ·rcases h.vCases with m4|⟨m4,u6,n2,n6,Q2,Q7⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨u0,n4⟩|u0|⟨u0,n4,n8,p8⟩|⟨u0,n4,n8,p8⟩
       ·rcases h.cash67 with u4|⟨u4,p5⟩
        ·exact False.elim (FQ.f1 _k0 0 u0 u4)
        ·rcases splitGap53 h.modT (by decide) (1) with k0|k0
         ·rcases splitMultiple53 hb0 (by decide) (2) with k2|k2
          ·exact False.elim (FQ.f6 _k5 7 high.eq m1 Y1 hg k2 m0 G4)
          ·exact _P fun z=>FQ.f14 _k12 4 m3 high.eq lm m2 G6 G7 un k2 p5 k0 m0 Y6 m4 ay z
         ·rcases splitMultiple53 hb0 (by decide) (2) with k2|k2
          ·exact False.elim (FQ.f6 _k5 7 high.eq m1 Y1 hg k2 m0 G4)
          ·rcases step53 T (99) with u8|u8
           ·rcases step53 p (15) with k1|k1
            ·exact False.elim (FQ.f11 _k9 10 m3 high.eq lm m2 ie G5 un k2 p5 m0 u8 k1)
            ·rcases step53 k (52) with k3|k3
             ·exact False.elim (FQ.f8 _k7 10 high.eq m3 lm G6 ie G5 k2 k3)
             ·exact _P fun z=>FQ.f14 _k12 5 m3 high.eq lm G1 m2 k3 G7 un p5 m0 Y6 u8 m4 ay z
           ·rcases step53 k (52) with k1|k1
            ·exact False.elim (FQ.f8 _k7 10 high.eq m3 lm G6 ie G5 k2 k1)
            ·rcases splitGap53 h.modT (by decide) (25) with k3|k3
             ·exact _P fun z=>FQ.f14 _k12 6 m3 high.eq lm G1 m2 k1 G7 un p5 k3 m0 Y6 m4 ay z
             ·exact _P fun z=>FQ.f14 _k12 7 m3 high.eq lm G1 m2 k1 G6 G7 G5 un k3 m0 Y6 ay z
       ·rcases h.mains60 high.toHigh53 with ⟨u4,p5⟩|⟨u4,p5,Q1,n9⟩|⟨u4,p5,Q1,n9⟩|⟨u4,p5,Q1,n9,Q8⟩|⟨u4,p5,Q1,n9,Q8⟩
        ·rcases h.cash67 with k0|⟨k0,Q6⟩
         ·exact False.elim (FQ.f1 _k0 0 u4 k0)
         ·rcases step53 T (3) with k2|k2
          ·rcases step53 b (0) with u8|u8
           ·rcases splitGap53 h.modT (by decide) (0) with k1|k1
            ·exact False.elim (FQ.f4 _k3 0 av G5 u4 k1 u0)
            ·exact False.elim (FQ.f2 _k1 6 un k1 k2)
           ·rcases splitMultiple53 hb0 (by decide) (2) with k1|k1
            ·exact False.elim (FQ.f6 _k5 7 high.eq m1 Y1 hg k1 m0 G4)
            ·exact _P fun z=>FQ.f14 _k12 8 m3 high.eq u8 m2 yn G7 un k1 Q6 m0 Y6 k2 m4 u0 z
          ·rcases splitMultiple53 hb0 (by decide) (2) with u8|u8
           ·exact False.elim (FQ.f6 _k5 7 high.eq m1 Y1 hg u8 m0 G4)
           ·exact _P fun z=>FQ.f14 _k12 9 m3 high.eq G1 m2 G6 yn G7 un u8 Q6 m0 Y6 m4 u0 z
        ·rcases splitMultiple53 hb0 (by decide) (2) with k0|k0
         ·exact False.elim (FQ.f6 _k5 7 high.eq m1 Y1 hg k0 m0 G4)
         ·exact _P fun z=>FQ.f14 _k12 10 m3 high.eq m2 G6 yn F9 G7 un k0 n9 m0 Y6 m4 u0 z
        ·rcases step53 b (0) with k0|k0
         ·rcases splitMultiple53 hb0 (by decide) (2) with k2|k2
          ·exact False.elim (FQ.f8 _k7 11 high.eq m1 G9 hg k2 Q1 m4 G4 u0)
          ·exact _P fun z=>FQ.f14 _k12 11 m3 high.eq lm yn F9 G7 un p5 k2 n9 m0 k0 m4 G4 z
         ·exact False.elim (FQ.f4 _k3 1 k0 p5 Y6 m4 G4)
        ·exact False.elim (FQ.f5 _k4 2 high.eq m3 m2 p5 m0 u0)
        ·exact False.elim (FQ.f5 _k4 2 high.eq m3 m2 p5 m0 u0)
       ·exact False.elim (FQ.f7 _k6 1 high.eq G6 G5 n4 hg n8 m0 G4)
       ·exact False.elim (FQ.f6 _k5 8 lm G6 G5 n4 hg m0 G4)
      ·exact False.elim (FQ.f7 _k6 2 m4 high.eq u6 G6 hg m0 G4 high.w2)
     ·exact False.elim (FQ.f6 _k5 9 m3 lm G6 G5 Y1 m0 G4)
     ·exact False.elim (FQ.f6 _k5 10 m3 lm G6 G5 Y1 m0 G4)
     ·exact False.elim (FQ.f6 _k5 11 lm G6 G5 Y1 m3 m0 G4)
  ·rcases h.bucket hg with m1|⟨m1,m7⟩|⟨m1,m7⟩|⟨m1,m7⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with m2|m2
    ·rcases splitGap53 h.q.hp (by decide) (25) with m3|m3
     ·exact _P fun z=>FQ.f14 _k12 12 high.eq Y8 ie la yn F9 G7 G2 G5 un Y1 hg m2 m3 z
     ·rcases h.highCash64 high.toHigh53 with ⟨m4,u6⟩|m4|⟨m4,u6,n2,n6⟩|⟨m4,u6,n2,n6⟩
      ·rcases splitGap53 h.modT (by decide) (0) with u0|u0
       ·exact _P fun z=>FQ.f14 _k12 13 high.eq Y8 ie av G7 G2 G5 G3 m4 hg m2 u0 Y6 ay z
       ·rcases step53 k (38) with u4|u4
        ·exact _P fun z=>FQ.f14 _k12 14 Y8 ie yn G7 G2 G5 un G3 hg m3 u0 Y6 u4 z
        ·exact _P fun z=>FQ.f14 _k12 15 m1 high.eq u4 Y8 ie G9 G7 G2 un m3 m2 u0 Y6 ay z
      ·rcases step53 k (38) with u0|u0
       ·exact _P fun z=>FQ.f14 _k12 16 Y8 ie yn G7 G2 G5 un G3 hg m3 ut Y6 u0 z
       ·exact _P fun z=>FQ.f14 _k12 17 m1 high.eq u0 ie yn G9 F9 G7 G2 un m3 m2 Y6 m4 z
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u0|u0
       ·exact False.elim (FQ.f2 _k1 7 u6 u0 ay)
       ·rcases step53 r (52) with u4|u4
        ·exact False.elim (FQ.f9 _k8 2 high.eq Y8 ie h.b0 G5 u6 hg m3 m2 u4)
        ·rcases splitGap53 h.q.hp (by decide) (26) with k0|k0
         ·exact _P fun z=>FQ.f14 _k12 18 m1 high.eq u4 Y8 G6 F9 G7 G2 G5 un m2 k0 Y6 ay z
         ·exact _P fun z=>FQ.f14 _k12 19 m1 high.eq Y8 ie F9 G7 G2 G5 un G3 k0 m2 Y6 ay z
      ·exact _P fun z=>FQ.f14 _k12 20 high.eq G1 Y8 ie h.b0 F9 G7 G5 un hg m2 n2 G4 ay z
    ·rcases h.mains60 high.toHigh53 with ⟨m3,u1⟩|⟨m3,u1,k9,p0⟩|⟨m3,u1,k9,p0⟩|⟨m3,u1,k9,p0,n7⟩|⟨m3,u1,k9,p0,n7⟩
     ·rcases h.cash67 with m4|⟨m4,u6⟩
      ·exact False.elim (FQ.f1 _k0 0 m3 m4)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u0|u0
       ·rcases step53 k (53) with u4|u4
        ·exact False.elim (FQ.f9 _k8 3 high.eq m1 lm ie G5 m0 m2 u0 u4 ay)
        ·exact _P fun z=>FQ.f14 _k12 21 m1 high.eq lm G1 u4 ie G9 G7 un G3 u6 u0 Y6 ay z
       ·rcases splitGap53 h.q.hp (by decide) (22) with u4|u4
        ·rcases splitGap53 h.modT (by decide) (22) with k0|k0
         ·rcases step53 r (44) with k2|k2
          ·exact False.elim (FQ.f7 _k6 3 lm ie G5 hg u0 m0 ya k2)
          ·exact _P fun z=>FQ.f14 _k12 22 m1 high.eq k2 ie G7 un u0 high.w5 m2 u6 k0 u4 Y6 high.w2 z
         ·rcases step53 p (23) with k2|k2
          ·rcases step53 a (4) with u8|u8
           ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 11 high.eq m1 G1 G6 ie G5 m0 m2 u8 k2)
           ·rcases step53 p (13) with k1|k1
            ·rcases step53 T (96) with k3|k3
             ·exact False.elim (FQ.f11 _k9 12 m1 high.eq G1 ie G5 un m0 high.w5 m2 u6 k3 k1)
             ·rcases splitGap53 h.modT (by decide) (24) with k4|k4
              ·exact False.elim (FQ.f11 _k9 13 m1 high.eq G1 u8 k3 ie G5 high.w5 m2 u6 k4 k1)
              ·rcases step53 p (10) with p3|p3
               ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 14 high.eq m1 G1 G6 ie G5 m0 high.w5 m2 p3)
               ·rcases step53 k (52) with p6|p6
                ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 15 m1 G6 ie G5 m0 high.w5 m2 p6)
                ·rcases step53 w (88) with p7|p7
                 ·exact _P fun z=>FQ.f14 _k12 23 high.eq G1 u8 p6 G6 ie G7 un hg u0 k4 Y6 k1 p7 z
                 ·exact False.elim (FQ.f6 _k5 12 m1 p7 G6 G5 high.w5 u4 G4)
            ·rcases step53 T (95) with k3|k3
             ·rcases splitGap53 h.modT (by decide) (23) with k4|k4
              ·exact False.elim (FQ.f11 _k9 16 m1 high.eq u8 ie G5 un high.w5 m2 u6 u4 k4 k2)
              ·exact False.elim (FQ.f2 _k1 8 un k4 k3)
             ·rcases step53 k (52) with k4|k4
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 15 m1 G6 ie G5 m0 high.w5 m2 k4)
              ·rcases h.vCases with p3|⟨p3,F1,F2,F3,Q9,F4⟩
               ·rcases splitGap53 h.modT (by decide) (24) with p6|p6
                ·rcases step53 r (44) with p7|p7
                 ·exact False.elim (FQ.f6 _k5 13 lm u8 ie G5 hg m0 p7)
                 ·rcases step53 p (17) with p9|p9
                  ·exact False.elim (FQ.f11 (x10:=0) _k9 17 high.eq m1 G1 p7 k4 un high.w5 u6 u4 p6 p9)
                  ·rcases step53 b (0) with n5|n5
                   ·exact _P fun z=>FQ.f14 _k13 0 m1 high.eq G1 p9 p7 k4 k3 un high.w5 cm u4 n5 p3 ay z
                   ·rcases step53 w (88) with Q5|Q5
                    ·exact False.elim (FQ.f11 (x10:=0) _k9 18 n5 u8 p7 k4 un u6 u4 p6 Y6 Q5 k2)
                    ·exact False.elim (FQ.f6 _k5 12 m1 Q5 G6 G5 high.w5 u4 G4)
                ·rcases step53 p (15) with p7|p7
                 ·rcases step53 w (88) with p9|p9
                  ·exact _P fun z=>FQ.f14 _k13 1 high.eq G1 k1 u8 k4 G7 un hg u0 p6 u4 Y6 p3 p9 z
                  ·exact False.elim (FQ.f6 _k5 12 m1 p9 G6 G5 high.w5 u4 G4)
                 ·rcases step53 r (44) with p9|p9
                  ·exact False.elim (FQ.f6 _k5 13 lm u8 ie G5 hg m0 p9)
                  ·rcases step53 w (88) with n5|n5
                   ·exact _P fun z=>FQ.f14 _k13 2 G1 p7 u8 p9 k4 G7 un hg u0 p6 u4 Y6 p3 n5 z
                   ·exact False.elim (FQ.f6 _k5 12 m1 n5 G6 G5 high.w5 u4 G4)
               ·exact False.elim (FQ.f1 _k0 4 k3 Q9)
          ·rcases step53 r (44) with u8|u8
           ·exact False.elim (FQ.f7 _k6 3 lm ie G5 hg u0 m0 ya u8)
           ·rcases h.vCases with k1|⟨k1,F5,F6,F7,F0,F8⟩
            ·rcases splitGap53 h.modT (by decide) (23) with k3|k3
             ·rcases step53 k (52) with k4|k4
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 19 m1 u8 G6 ie G5 high.w5 m2 k4)
              ·exact _P fun z=>FQ.f14 _k13 3 m1 high.eq u8 k4 G7 un u0 high.w5 m2 u6 k3 u4 Y6 k1 z
             ·rcases step53 k (52) with k4|k4
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 19 m1 u8 G6 ie G5 high.w5 m2 k4)
              ·exact _P fun z=>FQ.f14 _k13 4 m1 high.eq k2 u8 k4 G6 G7 un k3 high.w5 u4 Y6 k1 ay z
            ·exact False.elim (FQ.f2 _k1 9 un k0 F0)
        ·rcases step53 p (47) with k0|k0
         ·rcases step53 a (6) with k2|k2
          ·exact _P fun z=>FQ.f14 _k13 5 m1 high.eq G1 ie G7 G5 un u4 m2 u6 Y6 k0 ay k2 z
          ·rcases step53 T (83) with u8|u8
           ·exact False.elim (FQ.f11 _k9 20 m1 high.eq G1 k2 ie G5 un high.w5 m2 u6 u8 k0)
           ·rcases step53 p (45) with k1|k1
            ·rcases step53 k (53) with k3|k3
             ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 21 m1 G6 ie G5 u4 high.w5 m2 k3)
             ·exact _P fun z=>FQ.f14 _k13 6 m1 high.eq G1 k3 ie G7 G5 un high.w5 m2 u6 Y6 k1 ay z
            ·rcases step53 k (53) with k3|k3
             ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 21 m1 G6 ie G5 u4 high.w5 m2 k3)
             ·exact _P fun z=>FQ.f14 _k13 7 m1 high.eq G1 k3 u8 ie G7 G5 un high.w5 u6 Y6 k0 ay z
         ·rcases step53 k (53) with k2|k2
          ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 21 m1 G6 ie G5 u4 high.w5 m2 k2)
          ·exact _P fun z=>FQ.f14 _k13 8 m1 high.eq G1 k2 ie G9 G7 un G3 u4 high.w5 u6 Y6 ay z
     ·exact _P fun z=>FQ.f14 _k13 9 m1 high.eq ie u1 G9 F9 G7 un m0 m2 k9 p0 Y6 ay z
     ·rcases h.vCases with m4|⟨m4,u6,n2,n6,Q2,Q7⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨u0,n4⟩|u0|⟨u0,n4,n8,p8⟩|⟨u0,n4,n8,p8⟩
       ·exact False.elim (FQ.f1 _k0 0 u0 m3)
       ·exact False.elim (FQ.f7 _k6 4 high.eq m1 G9 u1 m0 k9 m4 u0)
       ·exact _P fun z=>FQ.f14 _k13 10 m1 high.eq G9 F9 G7 un u1 m0 m2 n8 p8 Y6 m4 ay z
       ·rcases step53 b (0) with u4|u4
        ·rcases step53 a (18) with k0|k0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with k2|k2
          ·rcases splitGap53 h.q.hp (by decide) (25) with u8|u8
           ·rcases step53 a (14) with k1|k1
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with k3|k3
             ·rcases splitGap53 h.q.hp (by decide) (24) with k4|k4
              ·rcases step53 k (54) with p3|p3
               ·rcases step53 i (0) with p6|p6
                ·exact _P fun z=>FQ.f14 _k13 11 m1 high.eq F9 G7 un u1 high.w5 m2 p8 p6 u4 m4 p3 ay z
                ·exact False.elim (FQ.f3 _k2 2 p6 u1 m4 G4)
               ·exact _P fun z=>FQ.f14 _k13 12 m1 high.eq p3 G9 F9 G7 un u1 high.w5 p8 k4 u4 m4 ay z
              ·exact _P fun z=>FQ.f14 _k13 13 m1 high.eq G9 F9 G7 un u1 k4 m2 p8 k3 u4 m4 ay z
             ·rcases step53 r (50) with k4|k4
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 22 high.eq u1 hg k3 high.w5 ya m4 k4 G4)
              ·exact _P fun z=>FQ.f14 _k13 14 m1 high.eq k4 G9 F9 G7 un k3 m2 p8 u8 u4 m4 k1 z
            ·rcases step53 k (54) with k3|k3
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 23 high.eq m1 k1 u1 high.w5 m2 m4 k3 G4)
             ·rcases step53 i (0) with k4|k4
              ·rcases step53 p (74) with p3|p3
               ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k10 0 high.eq m1 k3 high.w5 p8 u8 k4 m4 G4 p3)
               ·exact _P fun z=>FQ.f14 _k13 15 high.eq k1 k3 p3 F9 G7 un hg high.w5 u8 k4 u4 m4 ay z
              ·exact False.elim (FQ.f3 _k2 2 k4 u1 m4 G4)
           ·exact _P fun z=>FQ.f14 _k13 16 m1 high.eq G9 F9 G7 un u1 u8 m2 p8 k2 u4 m4 ay z
          ·rcases step53 w (93) with u8|u8
           ·exact _P fun z=>FQ.f14 _k13 17 high.eq G9 F9 G7 un u1 hg k2 m2 p8 ya u4 m4 u8 z
           ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 1 high.eq m1 u8 u1 high.w5 m4 G4 k0)
         ·rcases step53 p (52) with k2|k2
          ·rcases step53 e (0) with u8|u8
           ·exact False.elim (FQ.f3 _k2 3 G9 u1 m4 u8)
           ·rcases step53 i (0) with k1|k1
            ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 2 high.eq m1 G1 u8 k0 high.w5 m2 k1 k2)
            ·exact False.elim (FQ.f3 _k2 2 k1 u1 m4 G4)
          ·rcases step53 e (0) with u8|u8
           ·exact False.elim (FQ.f3 _k2 3 G9 u1 m4 u8)
           ·rcases step53 i (0) with k1|k1
            ·rcases step53 p (54) with k3|k3
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 3 high.eq m1 G1 u8 k0 high.w5 m2 k1 k3)
             ·rcases step53 k (55) with k4|k4
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 4 high.eq m1 u8 k0 high.w5 m2 k1 k4)
              ·exact _P fun z=>FQ.f14 _k13 18 m1 high.eq G1 u8 k0 k4 F9 G7 un high.w5 k1 u4 m4 ay z
            ·exact False.elim (FQ.f3 _k2 2 k1 u1 m4 G4)
        ·exact False.elim (FQ.f4 _k3 1 u4 u1 Y6 m4 G4)
      ·exact False.elim (FQ.f7 _k6 5 m4 high.eq u6 m1 G9 m0 k9 high.w2)
     ·exact _P fun z=>FQ.f14 _k13 19 m1 high.eq lm ie F9 G7 G5 un G3 high.w5 m2 p0 Y6 ay z
     ·exact _P fun z=>FQ.f14 _k13 19 m1 high.eq lm ie F9 G7 G5 un G3 high.w5 m2 p0 Y6 ay z
   ·exact _P fun z=>FQ.f14 _k13 20 m7 m1 high.eq lm Y8 ie yn F9 G2 G5 un G3 Y6 high.w2 z
   ·exact _P fun z=>FQ.f14 _k13 21 m1 high.eq lm Y8 ie yn F9 G2 G5 un G3 m7 Y6 high.w2 z
   ·exact _P fun z=>FQ.f14 _k13 22 high.eq lm Y8 ie yn F9 G2 G5 un G3 m7 cm Y6 high.w2 z
theorem cashP32x68p95578096ce:Rules53 .p 32 ⟨1911556461,1807671952,-1698183330,461997758,940991410,1402973168,-414035670,0,156487125,5000,25524905,37608918,-450570322,100,29357377,25780519,42634210⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G1:=h.pay.floor;have G2:=h.pay.pos;have G3:=h.q.he.1;have G5:=h.q.hv.1;have G6:=h.q.hv.2;have G7:=h.q.hc;have G8:=h.q.hL;have G9:=h.q.hi;have Y0:=h.q.hr;have Y2:=h.q.hX;have Y4:=h.limit;have Y5:=h.cz;have Y6:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨m5,m6,u9,n1⟩|⟨m5,m6,u9,n1,Q4⟩|⟨m5,m6⟩|⟨m5,m6,u9⟩|⟨m5,m6⟩|⟨m5,m6,u9⟩|⟨m5,m6,u9⟩|⟨m5,m6⟩
  ·exact _P fun z=>FQ.f15 _k19 7 ezr erz kwz G9 F9 Y5 m6 u9 n1 G3 G7 G2 ur Y6 uk z
  ·exact _P fun z=>FQ.f15 _k19 8 ezr erz kwz G9 F9 m6 u9 G3 G7 G2 n1 Q4 ur Y6 uk z
  ·rcases h.noGPay with m0|⟨m0,u5⟩|m0
   ·rcases h.zeros60 with ⟨m1,m7⟩|⟨m1,m7⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩
    ·rcases h.cash67 with m2|⟨m2,u2⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·exact _P fun z=>FQ.f16 _k32 5 m5 m0 ezr erz G8 Y5 h.q.ha G5 Y0 G3 G7 G2 Y2 m6 u2 Y6 z
    ·exact _P fun z=>FQ.f16 _k32 6 m5 m0 h.so G6 G8 Y5 G5 G3 G7 G2 Y2 m6 ut m1 Y4 m7 z
    ·exact _P fun z=>FQ.f16 _k32 7 m5 m0 erz G8 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 Y4 z
    ·rcases h.zero67 with m2|m2|m2|⟨m2,u2⟩|m2|m2|m2
     ·exact False.elim (FQ.f1 _k0 0 m2 m1)
     ·exact False.elim (FQ.f3 _k2 0 m7 m2)
     ·exact _P fun z=>FQ.f16 _k32 8 m5 m0 erz G8 m2 Y5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 hz.hw z
     ·exact _P fun z=>FQ.f16 _k32 9 m5 m0 erz G8 u2 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
     ·exact _P fun z=>FQ.f16 _k32 10 m5 m0 erz G8 m2 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 z
     ·exact _P fun z=>FQ.f16 _k32 11 m5 m0 erz G8 m2 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
     ·exact _P fun z=>FQ.f16 _k32 12 m5 m0 erz G8 m2 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
    ·exact _P fun z=>FQ.f16 _k32 13 m5 m0 u3 erz G8 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 z
    ·rcases h.vCases with m2|⟨m2,u2,k7,p1,p2,k8⟩
     ·rcases h.zero67 with m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m7 m3)
      ·exact _P fun z=>FQ.f16 _k32 14 m5 m0 erz G8 m3 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f16 _k32 9 m5 m0 erz G8 u1 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f16 _k32 15 m5 m0 erz G8 m3 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 z
      ·exact _P fun z=>FQ.f16 _k32 11 m5 m0 erz G8 m3 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f16 _k32 12 m5 m0 erz G8 m3 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m2
      exact False.elim (FQ.f7 _k6 6 m5 m2 m0 G6 u3 G3 vr vw)
    ·rcases h.vCases with m2|⟨m2,u2,k7,p1,p2,k8⟩
     ·rcases h.zero67 with m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m7 m3)
      ·exact _P fun z=>FQ.f16 _k32 14 m5 m0 erz G8 m3 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f16 _k32 9 m5 m0 erz G8 u1 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f16 _k32 16 m5 m0 erz G8 m3 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 z
      ·exact _P fun z=>FQ.f16 _k32 11 m5 m0 erz G8 m3 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f16 _k32 12 m5 m0 erz G8 m3 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m2
      exact False.elim (FQ.f7 _k6 6 m5 m2 m0 G6 u3 G3 vr vw)
   ·rcases h.cash67 with m1|⟨m1,m7⟩
    ·exact False.elim (FQ.f1 _k0 0 m0 m1)
    ·exact _P fun z=>FQ.f16 _k32 17 m5 G1 av erz G8 G9 Y5 G5 Y0 G3 G7 Y2 m6 ur m7 Y6 z
   ·rcases h.zeros60 with ⟨m1,m7⟩|⟨m1,m7⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩
    ·rcases h.cash67 with m2|⟨m2,u2⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·exact _P fun z=>FQ.f16 _k32 18 m5 ezr G6 av erz G8 Y5 G5 G3 G7 Y2 m6 u2 m0 az Y6 z
    ·exact _P fun z=>FQ.f16 _k32 19 m5 ezr G6 uv G8 F9 Y5 un G3 G7 Y2 m6 m0 Y6 Y4 m7 z
    ·exact _P fun z=>FQ.f16 _k32 20 m5 erz G8 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 Y4 z
    ·rcases h.zero67 with m2|m2|m2|⟨m2,u2⟩|m2|m2|m2
     ·exact False.elim (FQ.f1 _k0 0 m2 m1)
     ·exact False.elim (FQ.f3 _k2 0 m7 m2)
     ·exact _P fun z=>FQ.f16 _k32 21 m5 erz G8 m2 G9 Y5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 hz.hw z
     ·exact _P fun z=>FQ.f16 _k32 22 m5 erz G8 u2 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
     ·exact _P fun z=>FQ.f16 _k32 23 m5 erz G8 m2 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 z
     ·exact _P fun z=>FQ.f16 _k33 0 m5 erz G8 m2 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
     ·exact _P fun z=>FQ.f16 _k33 1 m5 erz G8 m2 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
    ·exact _P fun z=>FQ.f16 _k33 2 m5 u3 erz G8 Y5 h.q.ha G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 z
    ·rcases h.vCases with m2|⟨m2,u2,k7,p1,p2,k8⟩
     ·rcases h.zero67 with m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m7 m3)
      ·exact _P fun z=>FQ.f16 _k33 3 m5 erz G8 m3 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f16 _k32 22 m5 erz G8 u1 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f16 _k33 4 m5 erz G8 m3 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 z
      ·exact _P fun z=>FQ.f16 _k33 0 m5 erz G8 m3 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f16 _k33 1 m5 erz G8 m3 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m2
      exact _P fun z=>FQ.f16 _k33 5 m5 u2 m2 G8 G9 F9 Y5 G3 G7 vr Y2 m6 m9 Y6 k8 vw z
    ·rcases h.vCases with m2|⟨m2,u2,k7,p1,p2,k8⟩
     ·rcases h.zero67 with m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m7 m3)
      ·exact _P fun z=>FQ.f16 _k33 3 m5 erz G8 m3 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f16 _k32 22 m5 erz G8 u1 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f16 _k33 6 m5 erz G8 m3 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 z
      ·exact _P fun z=>FQ.f16 _k33 0 m5 erz G8 m3 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f16 _k33 1 m5 erz G8 m3 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m2
      exact _P fun z=>FQ.f16 _k33 7 m5 u2 m2 G8 G9 F9 Y5 G3 G7 vr Y2 m6 m9 Y6 k8 vw z
  ·exact _P fun z=>FQ.f16 _k33 8 m5 G1 ezr av erz G8 F9 G5 Y0 G3 G7 G2 m6 Y2 u9 Y6 z
  ·rcases h.fix with m0|⟨m0,u5,k5⟩
   ·rcases h.noGPay with m1|⟨m1,m7⟩|m1
    ·exact _P fun z=>FQ.f16 _k33 9 m1 G6 erz G8 Y5 G5 G3 G7 G2 Y2 m6 m5 ut az Y6 m0 z
    ·exact False.elim (FQ.f1 _k0 0 m1 m0)
    ·exact _P fun z=>FQ.f16 _k33 10 G6 erz G8 Y5 h.q.ha G5 Y0 G3 G7 Y2 m6 m5 ut m1 Y6 m0 z
   ·rcases h.cash67 with m1|⟨m1,m7⟩
    ·exact False.elim (FQ.f1 _k0 0 m0 m1)
    ·exact _P fun z=>FQ.f16 _k33 11 G1 ezr erz G8 G9 Y5 h.q.ha G5 Y0 G3 G7 Y2 m6 m5 m7 Y6 z
  ·exact _P fun z=>FQ.f15 _k19 9 m5 uv G8 m6 kwz G9 Y5 G3 G7 G2 u9 kz ut Y6 uk z
  ·exact _P fun z=>FQ.f15 _k19 10 m5 uv G8 kwz G9 G3 G7 G2 m6 Y2 u9 kz ut Y6 uk z
  ·exact _P fun z=>FQ.f15 _k19 11 m6 uv G8 kwz G9 Y5 G3 G7 G2 Y2 kz ut m5 Y6 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G2:=h.pay.pos;have G3:=h.q.he.1;have G8:=h.q.hL;have G9:=h.q.hi;have Y2:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨m5,m6⟩|⟨m5,m6,u9⟩|⟨m5,m6,u9⟩|⟨m5,m6⟩
  ·rcases hf with m0|m0
   ·exact _P fun z=>FQ.f16 _k33 12 m6 h.so ie G8 G9 h.b0 h.cz G3 G2 hg Y2 ut m0 cm uk um z
   ·exact _P fun z=>FQ.f17 _k40 22 m6 m0 h.so av G8 G9 h.b0 F9 h.cz h.q.ha h.q.hv.1 G3 G2 hg Y2 m5 cm z
  ·rcases hf with m0|m0
   ·exact _P fun z=>FQ.f16 _k33 13 h.so ie G8 G9 h.b0 h.cz G3 G2 hg Y2 u9 ut m6 m0 cm um z
   ·exact _P fun z=>FQ.f17 _k40 23 m0 h.so av G8 G9 h.b0 F9 h.cz h.q.ha h.q.hv.1 G3 G2 hg Y2 u9 m6 cm z
  ·rcases hf with m0|m0
   ·exact _P fun z=>FQ.f16 _k33 14 m5 h.so ie G9 h.b0 h.cz m6 G3 G2 hg Y2 u9 ut m0 cm um z
   ·exact _P fun z=>FQ.f17 _k41 0 m5 m0 h.so av G9 h.b0 F9 h.cz m6 h.q.ha G3 G2 hg Y2 u9 cm hw z
  ·exact _P fun z=>FQ.f17 _k41 1 h.pay.floor ie av uv G8 G9 h.cz hg Y2 m6 ut m5 cm h.bi gr um hw z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G2:=h.pay.pos;have G3:=h.q.he.1;have G5:=h.q.hv.1;have G7:=h.q.hc;have G9:=h.q.hi;have Y5:=h.cz;have Y7:=h.b0;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m8|m8
  ·specialize eqn m8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f18 _k43 17 Y8 av hX G9 Y7 F9 Y5 hL h.q.ha G5 G3 G7 G2 hg wax1 hs m0 wax0 z
    ·exact _P fun z=>FQ.f17 _k41 2 Y8 ie hX G9 Y7 Y5 hL G3 G7 G2 hg wax1 ut hs m0 wax0 um z
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f18 _k43 18 Y8 av G9 Y7 F9 Y5 wax2 h.q.ha G5 G3 G7 G2 hg wax3 wax1 hs m0 wax0 z
    ·exact _P fun z=>FQ.f17 _k41 3 Y8 ie G9 Y7 Y5 wax2 G3 G7 G2 hg wax3 wax1 ut hs m0 wax0 um z
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f18 _k43 19 Y8 av G9 Y7 F9 Y5 h.q.ha G5 G3 G7 G2 hg wax2 wax1 hs m0 wax3 wax0 z
    ·exact _P fun z=>FQ.f17 _k41 4 Y8 ie G9 Y7 Y5 G3 G7 G2 hg wax2 wax1 ut hs wax3 m0 wax0 um z
   ·exact _P fun z=>FQ.f16 _k33 15 m8 Y8 ie ue G9 Y7 F9 Y5 un G3 G7 G2 wax1 hs wax0 wax2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact _P fun z=>FQ.f18 _k43 20 y Y8 av hX G9 Y7 F9 Y5 h.q.ha G5 G3 G2 m8 hs m0 cm lmu xmu z
   ·exact _P fun z=>FQ.f17 _k41 5 y ie G9 F9 Y5 h.q.hr G3 G2 m8 ur hs m0 cm lmu xmu h.bi uk z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G1:=h.pay.floor;have G2:=h.pay.pos;have G3:=h.q.he.1;have G5:=h.q.hv.1;have G7:=h.q.hc;have G8:=h.q.hL;have G9:=h.q.hi;have Y1:=h.q.ha;have Y2:=h.q.hX;have Y5:=h.cz;have Y6:=h.bi;have Y7:=h.b0;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m8|⟨m8,k6⟩|⟨m8,k6⟩|⟨m8,k6⟩
  ·specialize one m8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 12 wax0 high.eq Y8 h.q.hv.2 hw Y7 G5 Y1 hg)
   ·exact False.elim (FQ.f8 _k7 13 wax0 high.eq Y8 h.q.hv.2 hw Y7 G5 Y1 hg)
   ·exact _P fun z=>FQ.f17 _k41 6 wax0 high.eq Y8 ie av hw Y7 F9 Y5 wax1 Y1 G5 G7 G2 hg Y2 wax2 z
   ·rcases splitGap53 h.q.hp (by decide) (14) with m0|m0
    ·exact _P fun z=>FQ.f17 _k41 7 wax0 high.eq Y8 ie av G8 Y7 F9 Y5 Y1 G5 G7 G2 hg Y2 wax1 m0 z
    ·exact _P fun z=>FQ.f17 _k41 8 wax0 m8 high.eq Y8 ie av G8 G9 Y7 Y5 G3 G7 G2 Y2 wax1 m0 ut z
   ·rcases step53 r (25) with m0|m0
    ·exact _P fun z=>FQ.f17 _k41 9 wax0 high.eq Y8 ie av wax2 Y7 F9 Y5 wax1 Y1 G5 G7 G2 hg wax3 m0 z
    ·rcases h.uCases with m1|⟨m1,m7,u3,m9,n3⟩
     ·rcases step53 a (0) with m2|m2
      ·exact _P fun z=>FQ.f17 _k41 10 wax0 m8 high.eq m0 av wax2 G9 F9 Y5 wax1 un G3 G7 G2 wax3 Y6 m2 z
      ·rcases step53 k (19) with m3|m3
       ·exact _P fun z=>FQ.f16 _k33 16 wax0 m8 m0 Y8 ie wax2 Y7 F9 Y5 wax1 G5 G7 G2 wax3 m3 m1 z
       ·exact _P fun z=>FQ.f17 _k41 11 wax0 high.eq m2 m3 Y8 ie wax2 G9 F9 Y5 wax1 G7 G2 hg wax3 Y6 m1 z
     ·exact _P fun z=>FQ.f17 _k41 12 wax0 high.eq Y8 wax2 G9 Y7 Y5 wax1 G5 G3 G7 G2 m7 u3 hg wax3 um z
   ·rcases step53 r (22) with m0|m0
    ·rcases splitGap53 h.q.hp (by decide) (10) with m1|m1
     ·exact False.elim (FQ.f9 _k8 4 wax0 high.eq Y8 h.q.hv.2 Y7 G5 Y1 hg m1 h.q.he.2)
     ·exact False.elim (FQ.f9 _k8 5 wax0 high.eq Y8 ie Y7 G5 Y1 hg m1 m0)
    ·rcases h.uCases with m1|⟨m1,m7,u3,m9,n3⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with m2|m2
      ·exact _P fun z=>FQ.f17 _k41 13 wax0 high.eq m0 Y8 la G8 G9 Y7 F9 Y5 wax1 G7 G2 hg wax2 m2 m1 z
      ·rcases step53 w (42) with m3|m3
       ·exact _P fun z=>FQ.f16 _k33 17 wax0 m8 ie G8 G9 F9 Y5 wax1 G3 G7 G2 wax2 m2 Y6 m1 m3 z
       ·rcases step53 k (21) with m4|m4
        ·exact _P fun z=>FQ.f16 _k33 18 wax0 m8 Y8 ie G8 Y7 F9 Y5 wax1 G5 G7 G2 wax2 m2 m4 m1 z
        ·exact _P fun z=>FQ.f16 _k33 19 wax0 m8 m4 m3 Y8 ie G8 G9 F9 Y5 wax1 G7 G2 wax2 Y6 m1 z
     ·rcases step53 k (21) with m2|m2
      ·rcases step53 e (0) with m3|m3
       ·exact False.elim (FQ.f9 _k8 6 wax0 high.eq Y8 ie Y7 G5 u3 hg m2 m3)
       ·exact _P fun z=>FQ.f17 _k41 14 wax0 high.eq m3 Y8 G8 Y7 Y5 wax1 G5 G7 G2 m7 u3 hg wax2 m2 um z
      ·rcases h.fix with m3|⟨m3,u1,k9⟩
       ·exact False.elim (FQ.f1 _k0 0 m7 m3)
       ·rcases h.cash67 with m4|⟨m4,u6⟩
        ·exact False.elim (FQ.f1 _k0 0 m7 m4)
        ·rcases step53 r (24) with u0|u0
         ·exact False.elim (FQ.f5 _k4 3 wax0 high.eq m2 u3 hg u0)
         ·exact _P fun z=>FQ.f17 _k41 15 wax0 m8 high.eq m2 u0 G8 G9 Y5 wax1 G3 G7 G2 wax2 u6 Y6 u1 um z
   ·rcases h.mains60 high with ⟨m0,u5⟩|⟨m0,u5,k5,u7⟩|⟨m0,u5,k5,u7⟩|⟨m0,u5,k5,u7,p4⟩|⟨m0,u5,k5,u7,p4⟩
    ·rcases h.cash67 with m1|⟨m1,m7⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m1)
     ·exact _P fun z=>FQ.f17 _k41 16 wax0 m8 high.eq lm G1 ie av G9 Y5 wax1 G3 G7 Y2 wax2 m7 Y6 high.w2 z
    ·exact _P fun z=>FQ.f17 _k41 17 wax0 m8 high.eq u5 G9 Y5 wax1 G5 G3 G7 Y2 wax2 ut u7 Y6 m0 high.w2 z
    ·exact _P fun z=>FQ.f17 _k41 18 wax0 m8 lm ie G9 Y5 wax1 G7 u5 Y2 wax2 ut high.w5 u7 Y6 m0 high.w2 z
    ·exact _P fun z=>FQ.f17 _k41 19 wax0 m8 high.eq lm ie G9 Y5 wax1 G3 G7 Y2 wax2 ut u5 u7 Y6 m0 z
    ·exact _P fun z=>FQ.f17 _k41 19 wax0 m8 high.eq lm ie G9 Y5 wax1 G3 G7 Y2 wax2 ut u5 u7 Y6 m0 z
   ·rcases se m8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,u5⟩|⟨m0,u5,k5,u7⟩|⟨m0,u5,k5,u7⟩|⟨m0,u5,k5,u7,p4⟩|⟨m0,u5,k5,u7,p4⟩
     ·rcases h.cash67 with m1|⟨m1,m7⟩
      ·exact False.elim (FQ.f1 _k0 0 m0 m1)
      ·rcases splitGap53 h.q.hp (by decide) (10) with m2|m2
       ·exact _P fun z=>FQ.f17 _k41 20 m8 lm G1 av G8 Y5 Y1 G5 G7 Y2 wax1 wax0 m7 m2 Y6 h.q.he.2 high.w2 z
       ·rcases h.uCases with m3|⟨m3,u1,k9,p0,n7⟩
        ·rcases splitGap53 h.modT (by decide) (26) with m4|m4
         ·rcases step53 k (34) with u0|u0
          ·exact _P fun z=>FQ.f17 _k41 21 m8 high.eq ie G8 Y5 G5 G7 Y2 wax1 m2 high.w5 wax0 m7 m4 Y6 u0 m3 z
          ·exact _P fun z=>FQ.f17 _k41 22 eq7 m8 high.eq u0 ie G8 G9 Y5 G3 G7 Y2 wax1 m2 m7 m4 Y6 m3 z
         ·rcases step53 k (34) with u0|u0
          ·exact _P fun z=>FQ.f17 _k41 23 m8 high.eq G1 ie G8 Y5 G5 G7 Y2 wax1 m2 high.w5 wax0 m7 Y6 u0 m3 z
          ·rcases step53 T (110) with u4|u4
           ·rcases splitGap53 h.modT (by decide) (27) with k0|k0
            ·exact _P fun z=>FQ.f17 _k42 0 eq7 m8 high.eq u0 ie G8 G9 Y5 G3 G7 Y2 wax1 m2 m7 k0 Y6 m3 z
            ·exact False.elim (FQ.f2 _k1 10 un k0 u4)
           ·rcases splitGap53 h.modT (by decide) (27) with k0|k0
            ·exact False.elim (FQ.f2 _k1 11 u4 k0 m3)
            ·exact _P fun z=>FQ.f17 _k42 1 eq7 m8 high.eq G1 u0 ie G8 G9 Y5 G3 G7 Y2 wax1 m2 k0 Y6 m3 z
        ·rcases splitGap53 h.q.hp (by decide) (11) with m4|m4
         ·exact _P fun z=>FQ.f17 _k42 2 m8 high.eq lm G1 ie uv G8 Y5 G7 m3 k9 Y2 wax1 wax0 m7 m4 Y6 z
         ·rcases splitGap53 h.modT (by decide) (26) with u0|u0
          ·exact _P fun z=>FQ.f17 _k42 3 m8 high.eq uv G8 G9 Y5 G3 G7 m3 Y2 wax1 m4 high.w5 wax0 m7 u0 Y6 z
          ·exact _P fun z=>FQ.f17 _k42 4 m8 high.eq G1 ie uv G8 Y5 G3 G7 m3 Y2 wax1 m4 u0 high.w5 wax0 Y6 z
     ·rcases splitGap53 h.q.hp (by decide) (10) with m1|m1
      ·exact _P fun z=>FQ.f17 _k42 5 m8 high.eq ie G8 Y5 Y1 G5 G7 Y2 wax1 ut wax0 u7 m1 Y6 m0 high.w2 z
      ·rcases h.vCases with m2|⟨m2,u2,k7,p1,p2,k8⟩
       ·rcases step53 p (239) with m3|m3
        ·exact _P fun z=>FQ.f17 _k42 6 m8 high.eq ie G8 u5 Y5 G7 Y2 wax1 m1 ut wax0 u7 Y6 m0 m2 m3 z
        ·exact _P fun z=>FQ.f17 _k42 7 m8 high.eq m3 G8 u5 G9 Y5 G3 G7 Y2 wax1 m1 ut wax0 Y6 m0 m2 z
       ·exact _P fun z=>FQ.f17 _k42 8 m8 u2 m2 high.eq ie G8 G9 F9 Y5 G7 Y2 wax1 m1 wax0 u7 Y6 k8 z
     ·rcases h.vCases with m1|⟨m1,m7,u3,m9,n3,n0⟩
      ·exact _P fun z=>FQ.f17 _k42 9 m8 high.eq lm G8 G9 Y5 Y1 G7 u5 Y2 wax1 ut wax0 u7 Y6 m0 m1 z
      ·exact False.elim (FQ.f6 _k5 2 m1 m7 G9 k5 h.q.he.2 high.w2)
     ·exact _P fun z=>FQ.f17 _k42 10 m8 high.eq lm ie G8 G9 Y5 G3 G7 Y2 wax1 ut wax0 u5 u7 Y6 m0 z
     ·exact _P fun z=>FQ.f17 _k42 10 m8 high.eq lm ie G8 G9 Y5 G3 G7 Y2 wax1 ut wax0 u5 u7 Y6 m0 z
    ·exact _P fun z=>FQ.f17 _k42 11 m8 high.eq lm G1 ie av G8 G9 F9 Y5 G3 G7 Y2 wax1 ge8 Y6 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k42 12 m8 high.eq k6 lm Y8 av G8 G9 Y7 F9 Y5 Y1 G3 G2 Y2 y high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m8 with m0|⟨m0,u5,k5⟩|m0
   ·exact _P fun z=>FQ.f17 _k42 13 m8 high.eq Y8 av G8 G9 Y7 F9 Y5 Y1 G5 G3 G2 Y2 y k6 m0 z
   ·exact _P fun z=>FQ.f17 _k42 14 m8 high.eq lm Y8 av k5 G9 Y7 F9 Y5 u5 Y1 G3 G2 y k6 high.w2 z
   ·exact _P fun z=>FQ.f17 _k42 15 m8 high.eq lm G1 ie av G8 G9 F9 Y5 G3 Y2 y m0 k6 Y6 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k42 16 high.eq lm Y8 av G8 G9 Y7 F9 Y5 Y1 G3 G2 Y2 y k6 cm high.w2 z
theorem cashG32x68pf2cd2723a3:MixRules62 .skip 32 ⟨1897938076,1812213825,-1702480109,397649944,1008875006,-1406508949,-459617478,0,143788392,1272423880,25589192,36738154,-378631432,100,0,37028755,29727907⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G1:=h.pay.floor;have G2:=h.pay.pos;have G3:=h.q.he.1;have G5:=h.q.hv.1;have G6:=h.q.hv.2;have G7:=h.q.hc;have G9:=h.q.hi;have Y0:=h.q.hr;have Y2:=h.q.hX;have Y4:=h.limit;have Y5:=h.cz;have Y6:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m5,m6,u9,n1⟩|⟨m5,m6⟩|⟨m5,m6⟩|⟨m5,m6⟩|⟨m5,m6⟩
  ·exact _P fun z=>FQ.f14 _k13 23 m5 erz ue kwz G9 F9 Y5 u9 n1 G5 G7 G2 Y6 uk z
  ·rcases h.noGPay with m0|⟨m0,u5⟩|m0
   ·rcases h.zeros60 with ⟨m1,m7⟩|⟨m1,m7⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩
    ·rcases h.cash67 with m2|⟨m2,u2⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·exact _P fun z=>FQ.f15 _k19 12 m5 m0 ezr av erz Y5 G5 Y0 G3 G7 G2 Y2 m6 u2 Y6 z
    ·exact _P fun z=>FQ.f15 _k19 13 m5 m0 ez h.so Y5 G5 G3 G7 G2 Y2 m6 ut m1 Y4 m7 z
    ·exact _P fun z=>FQ.f15 _k19 14 m5 m0 erz Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 Y4 z
    ·rcases h.zero66 with m2|m2|m2|m2
     ·exact False.elim (FQ.f1 _k0 0 m2 m1)
     ·exact False.elim (FQ.f3 _k2 0 m7 m2)
     ·rcases h.zero67 with m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m7 m3)
      ·exact _P fun z=>FQ.f15 _k19 15 m5 m0 erz m3 Y5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 hz.hw z
      ·exact _P fun z=>FQ.f15 _k19 16 m5 m0 erz u1 Y5 Y0 G7 Y2 m6 ut Y6 m1 Y4 m2 hz.hw z
      ·exact _P fun z=>FQ.f15 _k19 17 m5 m0 erz m3 Y5 Y0 G7 Y2 m6 ut m9 Y6 m1 m2 hz.hw z
      ·exact _P fun z=>FQ.f15 _k19 18 m5 m0 erz m3 Y5 Y0 G7 Y2 m6 ut Y6 m1 Y4 m2 hz.hw z
      ·exact _P fun z=>FQ.f15 _k19 19 m5 m0 erz m3 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
     ·exact _P fun z=>FQ.f15 _k19 20 m5 m0 ez G6 u3 erz Y5 G7 Y2 m6 ut m9 Y6 m1 m2 z
    ·exact _P fun z=>FQ.f15 _k19 21 m5 m0 ezr u3 erz Y5 G5 Y0 G7 Y2 m6 ut m9 Y6 m1 z
    ·rcases h.zero66 with m2|m2|m2|m2
     ·exact False.elim (FQ.f1 _k0 0 m2 m1)
     ·exact False.elim (FQ.f3 _k2 0 m7 m2)
     ·rcases h.vCases with m3|⟨m3,u1,k9,p0,n7,Q3⟩
      ·rcases h.zero67 with m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m1)
       ·exact False.elim (FQ.f3 _k2 0 m7 m4)
       ·exact _P fun z=>FQ.f15 _k19 22 m5 m0 erz m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
       ·exact _P fun z=>FQ.f15 _k19 23 m5 m0 erz u6 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
       ·exact _P fun z=>FQ.f15 _k20 0 m5 m0 erz m4 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 z
       ·exact _P fun z=>FQ.f15 _k20 1 m5 m0 erz m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
       ·exact _P fun z=>FQ.f15 _k19 19 m5 m0 erz m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m3
       exact False.elim (FQ.f7 _k6 6 m5 m3 m0 G6 u3 G3 vr vw)
     ·exact _P fun z=>FQ.f15 _k20 2 m5 m0 ez G6 u3 erz Y5 G7 Y2 m6 ut m9 Y6 m1 m2 z
    ·rcases h.zero66 with m2|m2|m2|m2
     ·exact False.elim (FQ.f1 _k0 0 m2 m1)
     ·exact False.elim (FQ.f3 _k2 0 m7 m2)
     ·rcases h.vCases with m3|⟨m3,u1,k9,p0,n7,Q3⟩
      ·rcases h.zero67 with m4|m4|m4|⟨m4,u6⟩|m4|m4|m4
       ·exact False.elim (FQ.f1 _k0 0 m4 m1)
       ·exact False.elim (FQ.f3 _k2 0 m7 m4)
       ·exact _P fun z=>FQ.f15 _k19 22 m5 m0 erz m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
       ·exact _P fun z=>FQ.f15 _k19 23 m5 m0 erz u6 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
       ·exact _P fun z=>FQ.f15 _k20 3 m5 m0 erz m4 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 z
       ·exact _P fun z=>FQ.f15 _k20 1 m5 m0 erz m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
       ·exact _P fun z=>FQ.f15 _k19 19 m5 m0 erz m4 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m3
       exact False.elim (FQ.f7 _k6 6 m5 m3 m0 G6 u3 G3 vr vw)
     ·exact _P fun z=>FQ.f15 _k20 4 m5 m0 ez u3 erz Y5 G5 G7 Y2 m6 ut m9 Y6 m1 m2 z
   ·rcases h.cash67 with m1|⟨m1,m7⟩
    ·exact False.elim (FQ.f1 _k0 0 m0 m1)
    ·exact _P fun z=>FQ.f15 _k20 5 m5 G1 ezr av erz G9 Y5 G5 Y0 G3 G7 Y2 m6 m7 Y6 z
   ·rcases h.zeros60 with ⟨m1,m7⟩|⟨m1,m7⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩|⟨m1,m7,u3,m9⟩
    ·rcases h.cash67 with m2|⟨m2,u2⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·exact _P fun z=>FQ.f15 _k20 6 m5 ezr av erz Y5 G5 Y0 G3 G7 Y2 m6 ur u2 m0 Y6 z
    ·exact _P fun z=>FQ.f15 _k20 7 m5 ezr ez uv G9 F9 Y5 un G7 Y2 m6 m0 Y6 Y4 m7 z
    ·exact _P fun z=>FQ.f15 _k20 8 m5 erz G9 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 Y4 z
    ·rcases h.zero66 with m2|m2|m2|m2
     ·exact False.elim (FQ.f1 _k0 0 m2 m1)
     ·exact False.elim (FQ.f3 _k2 0 m7 m2)
     ·rcases h.zero67 with m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m7 m3)
      ·exact _P fun z=>FQ.f15 _k20 9 m5 erz m3 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f15 _k20 10 m5 erz u1 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f15 _k20 11 m5 erz m3 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 z
      ·exact _P fun z=>FQ.f15 _k20 12 m5 erz m3 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
      ·exact _P fun z=>FQ.f15 _k20 13 m5 erz m3 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
     ·rcases h.zero67 with m3|m3|m3|⟨m3,u1⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m7 m3)
      ·exact _P fun z=>FQ.f15 _k20 14 m5 erz m3 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 m2 z
      ·exact _P fun z=>FQ.f15 _k20 15 m5 erz u1 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 m2 z
      ·exact _P fun z=>FQ.f15 _k20 16 m5 erz ue m3 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 z
      ·exact _P fun z=>FQ.f15 _k20 17 m5 erz m3 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 m2 z
      ·exact _P fun z=>FQ.f15 _k20 18 m5 erz m3 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 m2 z
    ·exact _P fun z=>FQ.f15 _k20 19 m5 u3 erz ue Y5 h.q.ha G5 G7 Y2 m6 ut m9 Y6 m1 re z
    ·rcases h.zero67 with m2|m2|m2|⟨m2,u2⟩|m2|m2|m2
     ·exact False.elim (FQ.f1 _k0 0 m2 m1)
     ·exact False.elim (FQ.f3 _k2 0 m7 m2)
     ·exact _P fun z=>FQ.f15 _k20 9 m5 erz m2 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
     ·exact _P fun z=>FQ.f15 _k20 10 m5 erz u2 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
     ·exact _P fun z=>FQ.f15 _k20 20 m5 erz m2 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 z
     ·exact _P fun z=>FQ.f15 _k20 12 m5 erz m2 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
     ·exact _P fun z=>FQ.f15 _k20 13 m5 erz m2 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
    ·rcases h.zero67 with m2|m2|m2|⟨m2,u2⟩|m2|m2|m2
     ·exact False.elim (FQ.f1 _k0 0 m2 m1)
     ·exact False.elim (FQ.f3 _k2 0 m7 m2)
     ·exact _P fun z=>FQ.f15 _k20 9 m5 erz m2 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
     ·exact _P fun z=>FQ.f15 _k20 10 m5 erz u2 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
     ·exact _P fun z=>FQ.f15 _k20 21 m5 erz m2 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut m9 Y6 m1 z
     ·exact _P fun z=>FQ.f15 _k20 12 m5 erz m2 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
     ·exact _P fun z=>FQ.f15 _k20 13 m5 erz m2 G9 Y5 G5 Y0 G3 G7 Y2 m6 ut Y6 m1 Y4 z
  ·rcases h.fix with m0|⟨m0,u5,k5⟩
   ·rcases h.noGPay with m1|⟨m1,m7⟩|m1
    ·exact _P fun z=>FQ.f15 _k20 22 m5 m1 G6 erz Y5 G5 G3 G7 G2 Y2 m6 ut az Y6 m0 z
    ·exact False.elim (FQ.f1 _k0 0 m1 m0)
    ·exact _P fun z=>FQ.f15 _k20 23 m5 G6 erz Y5 h.q.ha G5 Y0 G3 G7 Y2 m6 ut m1 Y6 m0 z
   ·rcases h.cash67 with m1|⟨m1,m7⟩
    ·exact False.elim (FQ.f1 _k0 0 m0 m1)
    ·exact _P fun z=>FQ.f15 _k21 0 m5 G1 ezr erz Y5 h.q.ha G5 Y0 G3 G7 Y2 m6 ur m7 Y6 z
  ·exact _P fun z=>FQ.f15 _k21 1 G1 ezr ez av erz Y5 G5 Y0 G3 G7 m6 Y2 m5 rb Y6 z
  ·exact _P fun z=>FQ.f14 _k14 0 ez kwz G9 F9 Y5 G7 G2 Y2 kz m6 m5 Y6 uk h.q.he.2 z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G2:=h.pay.pos;have G6:=h.q.hv.2;have G9:=h.q.hi;have Y2:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m5,m6⟩|⟨m5,m6⟩|⟨m5,m6,u9⟩|⟨m5,m6,u9⟩|⟨m5,m6⟩
  ·rcases hf with m0|m0
   ·exact _P fun z=>FQ.f15 _k21 2 m6 h.so G6 uv G9 h.b0 F9 h.cz G2 hg Y2 m0 cm uk h.q.he.2 z
   ·exact _P fun z=>FQ.f16 _k33 20 m6 m0 h.so av G9 h.b0 F9 h.cz h.q.ha h.q.hv.1 G2 hg Y2 m5 cm h.q.he.2 z
  ·rcases h.far1 hg more m5 with m0|m0
   ·exact _P fun z=>FQ.f15 _k21 3 m5 her h.so ie uv G9 h.b0 h.cz m0 G2 hg m6 ut cm gr z
   ·exact _P fun z=>FQ.f15 _k21 4 m5 h.so G6 uv G9 h.b0 F9 h.cz G2 m6 Y2 m0 cm gr h.q.he.2 z
  ·exact _P fun z=>FQ.f15 _k21 5 her ie uv G9 h.b0 h.cz G2 hg Y2 m5 ut u9 cm gr ef z
  ·exact _P fun z=>FQ.f16 _k33 21 h.pay.floor her G6 ie av uv G9 F9 h.cz Y2 u9 m5 cm h.bi gr hw z
  ·exact _P fun z=>FQ.f16 _k33 22 h.pay.floor her G6 ie av uv G9 F9 h.cz m6 Y2 m5 cm h.bi gr hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G2:=h.pay.pos;have G4:=h.q.he.2;have G5:=h.q.hv.1;have G7:=h.q.hc;have G9:=h.q.hi;have Y5:=h.cz;have Y7:=h.b0;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m8|m8
  ·specialize eqn m8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f17 _k42 17 Y8 av hX G9 Y7 F9 Y5 h.q.ha G5 G7 G2 hg wax1 hs m0 wax0 G4 z
    ·exact _P fun z=>FQ.f16 _k33 23 Y8 h.q.hv.2 uv hX G9 Y7 F9 Y5 G7 G2 hg wax1 hs m0 wax0 G4 z
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f17 _k42 18 Y8 av G9 Y7 F9 Y5 wax2 h.q.ha G5 G7 G2 hg wax3 hs m0 wax0 G4 z
    ·exact _P fun z=>FQ.f16 _k34 0 Y8 h.q.hv.2 uv G9 Y7 F9 Y5 wax2 G7 G2 hg wax3 hs m0 wax0 G4 z
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f17 _k42 19 Y8 av G9 Y7 F9 Y5 h.q.ha G5 G7 G2 hg wax2 hs m0 wax3 wax0 G4 z
    ·exact _P fun z=>FQ.f16 _k34 1 Y8 h.q.hv.2 uv G9 Y7 F9 Y5 G7 G2 hg wax2 hs wax3 m0 wax0 G4 z
   ·exact _P fun z=>FQ.f15 _k21 6 m8 ue G9 F9 Y5 G7 G2 rv ur wax1 hs wax2 h.q.hs h.bi uk z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact _P fun z=>FQ.f17 _k42 20 y Y8 av hX G9 Y7 F9 Y5 h.q.ha G5 G2 m8 hs m0 cm xmu G4 z
   ·exact _P fun z=>FQ.f16 _k34 2 y Y8 uv ue G9 Y7 Y5 G2 m8 rv ur ut hs m0 cm xmu z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have F9:=h.pay.pole.1;have G1:=h.pay.floor;have G2:=h.pay.pos;have G3:=h.q.he.1;have G4:=h.q.he.2;have G5:=h.q.hv.1;have G6:=h.q.hv.2;have G7:=h.q.hc;have G9:=h.q.hi;have Y1:=h.q.ha;have Y2:=h.q.hX;have Y5:=h.cz;have Y6:=h.bi;have Y7:=h.b0;have Y8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m8|⟨m8,k6⟩|⟨m8,k6⟩|⟨m8,k6⟩
  ·have extra:=mainY m8
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one m8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 12 wax0 high.eq Y8 G6 hw Y7 G5 Y1 hg)
   ·exact False.elim (FQ.f8 _k7 13 wax0 high.eq Y8 G6 hw Y7 G5 Y1 hg)
   ·exact _P fun z=>FQ.f16 _k34 3 wax0 high.eq Y8 ie av hw la Y7 F9 Y5 G5 G7 G2 hg Y2 wax2 z
   ·rcases splitGap53 h.q.hp (by decide) (14) with m0|m0
    ·rcases step53 r (28) with m1|m1
     ·exact False.elim (FQ.f8 _k7 14 wax0 high.eq Y8 G6 Y7 G5 Y1 hg m1)
     ·rcases h.uCases with m2|⟨m2,u2,k7,p1,p2⟩
      ·exact _P fun z=>FQ.f16 _k34 4 wax0 high.eq m1 la G9 Y7 F9 Y5 G5 G7 G2 hg Y2 wax1 m0 m2 z
      ·exact False.elim (FQ.f9 _k8 7 wax0 high.eq Y8 G6 Y7 G5 k7 hg m0 G4)
    ·exact _P fun z=>FQ.f16 _k34 5 wax0 m8 high.eq Y8 ie av G9 Y7 Y5 G3 G7 G2 Y2 wax1 m0 ut z
   ·rcases step53 r (25) with m0|m0
    ·exact _P fun z=>FQ.f16 _k34 6 wax0 high.eq Y8 av la wax2 Y7 F9 Y5 G5 un G7 G2 hg wax3 m0 z
    ·rcases h.vCases with m1|⟨m1,m7,u3,m9,n3,n0⟩
     ·rcases h.uCases with m2|⟨m2,u2,k7,p1,p2⟩
      ·rcases splitGap53 h.q.hp (by decide) (12) with m3|m3
       ·exact False.elim (FQ.f2 _k1 12 m0 m3 G4)
       ·rcases step53 a (0) with m4|m4
        ·exact _P fun z=>FQ.f16 _k34 7 wax0 m8 high.eq m0 wax2 G9 F9 Y5 G7 G2 wax3 m3 Y6 m4 m1 m2 z
        ·exact _P fun z=>FQ.f16 _k34 8 wax0 high.eq m4 Y8 wax2 G9 Y7 F9 Y5 G5 G7 G2 hg wax3 m3 m2 z
      ·exact _P fun z=>FQ.f16 _k34 9 wax0 high.eq Y8 wax2 G9 Y7 Y5 G5 G7 G2 u2 k7 hg wax3 um G4 z
     ·exact _P fun z=>FQ.f16 _k34 10 wax0 m7 m1 high.eq Y8 wax2 G9 Y7 F9 Y5 G7 G2 hg wax3 n0 G4 z
   ·rcases step53 r (22) with m0|m0
    ·rcases splitGap53 h.q.hp (by decide) (10) with m1|m1
     ·exact False.elim (FQ.f9 _k8 4 wax0 high.eq Y8 G6 Y7 G5 Y1 hg m1 G4)
     ·exact False.elim (FQ.f9 _k8 5 wax0 high.eq Y8 ie Y7 G5 Y1 hg m1 m0)
    ·rcases h.vCases with m1|⟨m1,m7,u3,m9,n3,n0⟩
     ·rcases h.uCases with m2|⟨m2,u2,k7,p1,p2⟩
      ·exact _P fun z=>FQ.f15 _k21 7 wax0 m8 m0 Y8 G9 Y7 F9 Y5 wax1 G7 G2 wax2 m1 m2 G4 z
      ·exact _P fun z=>FQ.f16 _k34 11 wax0 high.eq Y8 G9 Y7 Y5 wax1 G5 G7 G2 u2 k7 hg wax2 um G4 z
     ·exact _P fun z=>FQ.f16 _k34 12 wax0 m7 m1 high.eq Y8 G9 Y7 F9 Y5 wax1 G7 G2 hg wax2 n0 G4 z
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se m8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,u5⟩|⟨m0,u5,k5,u7⟩|⟨m0,u5,k5,u7⟩|⟨m0,u5,k5,u7,p4⟩|⟨m0,u5,k5,u7,p4⟩
     ·rcases h.cash67 with m1|⟨m1,m7⟩
      ·exact False.elim (FQ.f1 _k0 0 m0 m1)
      ·rcases h.vCases with m2|⟨m2,u2,k7,p1,p2,k8⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with m3|m3
        ·rcases splitGap53 h.modT (by decide) (30) with m4|m4
         ·exact _P fun z=>FQ.f16 _k34 13 lm av Y5 Y1 G5 G7 hg Y2 y7 wax0 m7 m4 m3 Y6 G4 high.w2 z
         ·exact _P fun z=>FQ.f16 _k34 14 m8 high.eq lm G1 G6 ie av Y5 G7 Y2 y7 m4 wax0 Y6 m2 high.w2 z
        ·rcases h.uCases with m4|⟨m4,u6,n2,n6,Q2⟩
         ·rcases splitGap53 h.modT (by decide) (26) with u0|u0
          ·rcases step53 k (34) with u4|u4
           ·exact _P fun z=>FQ.f16 _k34 15 m8 high.eq ie Y5 G5 G7 Y2 y7 m3 high.w5 wax0 m7 u0 Y6 u4 m4 z
           ·exact _P fun z=>FQ.f16 _k34 16 eq7 m8 high.eq u4 G9 Y5 G3 G7 Y2 y7 m3 m7 u0 Y6 m2 m4 z
          ·rcases step53 k (34) with u4|u4
           ·exact _P fun z=>FQ.f16 _k34 17 m8 high.eq G1 ie Y5 G5 G7 Y2 y7 m3 high.w5 wax0 m7 Y6 u4 m4 z
           ·exact _P fun z=>FQ.f16 _k34 18 eq7 m8 high.eq G1 u4 G9 Y5 G3 G7 Y2 y7 m3 m7 Y6 m2 m4 z
         ·rcases splitGap53 h.q.hp (by decide) (11) with u0|u0
          ·rcases step53 T (116) with u4|u4
           ·rcases splitGap53 h.modT (by decide) (28) with k0|k0
            ·exact _P fun z=>FQ.f16 _k34 19 m8 high.eq lm G1 Y5 G7 n2 Y2 y7 wax0 m7 k0 u0 Y6 m2 um z
            ·exact False.elim (FQ.f2 _k1 13 m4 k0 u4)
           ·rcases step53 r (22) with k0|k0
            ·exact False.elim (FQ.f6 _k5 14 lm ie G5 n2 hg m3 k0)
            ·exact _P fun z=>FQ.f16 _k34 20 m8 high.eq lm G1 u4 k0 Y5 G7 Y2 y7 wax0 m7 u0 Y6 m2 um z
          ·exact _P fun z=>FQ.f16 _k34 21 m8 high.eq G1 G9 Y5 G3 G7 Y2 y7 u0 high.w5 wax0 m7 Y6 m2 um z
       ·exact False.elim (FQ.f1 _k0 0 m0 p2)
     ·rcases h.vCases with m1|⟨m1,m7,u3,m9,n3,n0⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with m2|m2
       ·rcases step53 p (213) with m3|m3
        ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k10 5 high.eq m8 G6 u5 G5 wax0 u7 m2 G4 m3)
        ·exact _P fun z=>FQ.f16 _k34 22 high.eq m3 Y5 Y1 G5 G7 hg Y2 y7 ut wax0 m2 Y6 m0 G4 high.w2 z
       ·exact _P fun z=>FQ.f16 _k34 23 m8 high.eq u5 G9 Y5 G3 G7 Y2 y7 m2 ut wax0 u7 Y6 m0 m1 z
      ·exact _P fun z=>FQ.f16 _k35 0 m8 m7 m1 high.eq G9 F9 Y5 G7 Y2 y7 wax0 u7 Y6 n0 G4 high.w2 z
     ·rcases h.vCases with m1|⟨m1,m7,u3,m9,n3,n0⟩
      ·rcases step53 r (21) with m2|m2
       ·exact False.elim (FQ.f6 _k5 15 lm Y1 u5 hg m1 m2 G4)
       ·rcases splitGap53 h.q.hp (by decide) (10) with m3|m3
        ·exact False.elim (FQ.f2 _k1 14 m2 m3 G4)
        ·exact _P fun z=>FQ.f16 _k35 1 m8 high.eq lm G9 Y5 G7 Y2 y7 m3 ut high.w5 wax0 u7 Y6 m0 m1 z
      ·exact False.elim (FQ.f6 _k5 2 m1 m7 G9 k5 G4 high.w2)
     ·exact _P fun z=>FQ.f16 _k35 2 m8 high.eq lm ie G9 Y5 G3 G7 Y2 y7 ut wax0 u5 u7 Y6 m0 z
     ·exact _P fun z=>FQ.f16 _k35 2 m8 high.eq lm ie G9 Y5 G3 G7 Y2 y7 ut wax0 u5 u7 Y6 m0 z
    ·rcases h.mains60 high with ⟨m0,u5⟩|⟨m0,u5,k5,u7⟩|⟨m0,u5,k5,u7⟩|⟨m0,u5,k5,u7,p4⟩|⟨m0,u5,k5,u7,p4⟩
     ·rcases h.cash67 with m1|⟨m1,m7⟩
      ·exact False.elim (FQ.f1 _k0 0 m0 m1)
      ·exact _P fun z=>FQ.f16 _k35 3 m8 high.eq lm G1 ie av uv G9 Y5 G7 wax1 Y2 ge8 m7 Y6 high.w2 z
     ·exact _P fun z=>FQ.f16 _k35 4 m8 high.eq lm u5 G9 Y5 G7 wax1 Y2 ut ge8 k5 u7 Y6 m0 high.w2 z
     ·exact _P fun z=>FQ.f16 _k35 5 m8 high.eq uv G9 F9 Y5 un G7 wax1 Y2 high.w5 ge8 u7 Y6 G4 high.w2 z
     ·exact _P fun z=>FQ.f16 _k35 6 m8 high.eq lm ie G9 Y5 G3 G7 wax1 Y2 ut ge8 u5 u7 Y6 m0 z
     ·exact _P fun z=>FQ.f16 _k35 6 m8 high.eq lm ie G9 Y5 G3 G7 wax1 Y2 ut ge8 u5 u7 Y6 m0 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f16 _k35 7 m8 k6 lm Y8 av la G9 Y7 F9 Y5 G5 G3 G2 Y2 y high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m8 with m0|⟨m0,u5,k5⟩|m0
   ·exact _P fun z=>FQ.f16 _k35 8 m8 high.eq Y8 av la G9 Y7 F9 Y5 G5 G3 G2 Y2 y k6 m0 z
   ·exact _P fun z=>FQ.f16 _k35 9 m0 m8 high.eq lm Y8 av k5 G9 Y7 F9 Y5 G3 G2 y k6 high.w2 z
   ·exact _P fun z=>FQ.f16 _k35 10 m8 high.eq lm G1 ie av uv Y5 Y2 y m0 k6 ut Y6 G4 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f16 _k35 11 high.eq lm Y8 av la G9 Y7 F9 Y5 G3 G2 Y2 y k6 cm high.w2 z
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

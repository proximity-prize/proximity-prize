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
namespace _F10_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def Vq:=m 4 (a (s v3 v4) v7)
def Vr:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def Vs:=a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)
def Vt:=a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)
def Vu:=s v3 v4
def Vv:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def Vw:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def Vx:=s v10 (m 2 v5)
def Vy:=m 2 (k 512)
def Vz:=a (a (a (a (a (a (a (m 1566444763 (s v0 v1)) (m 1231609945 v1)) (m (-1696843493) v2)) (m 363079448 v3)) (m 1029570447 (s v4 v5))) (m (-1392633895) v6)) (m (-115391810) (s v7 v5))) (m 248892663 v8)
def VA:=a (a (a (a (a (a (a (m 1640108357 (s v0 v1)) (m 1207042374 v1)) (m (-1740671180) v2)) (m 389589183 v3)) (m 983935214 (s v4 v5))) (m (-1373508397) v6)) (m (-121789568) (s v7 v5))) (m 266501138 v8)
def VB:=a (a (a (a (a (a (a (m 1731242079 (s v0 v1)) (m 1176648334 v1)) (m (-1644847786) v2)) (m 389837557 v3)) (m 960025521 (s v4 v5))) (m (-1349847078) v6)) (m (-337864643) (s v7 v5))) (m 88595797 v8)
def VC:=a (a (a (a (a (a (a (m 1734708982 (s v0 v1)) (m 1175492085 v1)) (m (-1643753933) v2)) (m 390097254 v3)) (m 958865701 (s v4 v5))) (m (-514571812) v6)) (m (-343501516) (s v7 v5))) (m 92622134 v8)
def VD:=a (a (a (a (a (a (a (m 1046053521 (s v0 v1)) (m 344636632 v1)) (m (-428701581) v2)) (m 204871876 v3)) (m 499203123 (s v4 v5))) (m (-704058999) v6)) (m (-184621741) (s v7 v5))) (m 46488901 v8)
def VE:=s (m 8 v3) (m 4 v7)
def VF:=a (a (a (a (a (a (a (m 713353792 (s v0 v1)) (m 3000 v1)) (m (-556301200) v2)) (m 107701964 v3)) (m 328951469 (s v4 v5))) (m (-436637433) v6)) (m (-33520483) (s v7 v5))) (m 70989115 v8)
def VG:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def VH:=a (s (m 4 v2) (m 3 v0)) v1
def VI:=a (a (a (a (a (a (m 1575128074 (s v0 v1)) (m 1228713971 v1)) (m (-1694103795) v2)) (m 490793641 v3)) (m 899601780 (s v4 v5))) (m (-1390379421) v6)) (m 393908558 v7)
def VJ:=m 4 (a Vu v5)
def VK:=s (a (m 3 v6) v2) (m 2 v0)
def VL:=s v4 v6
def VM:=m 3 (k 512)
def VN:=s z1 v6
def VO:=m 2 (k 256)
def VP:=a (a Vr (k 21)) (m 15 v15)
def VQ:=a (a Vr (k 31)) (m 15 v15)
def VR:=m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)
def VS:=m 4 (a (s v2 v3) v5)
def VT:=m 4 (a Vu v6)
def VU:=m 4 (a Vu v15)
def VV:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def VW:=m 2 (k 64)
def VX:=s (m 8 v3) (m 4 v15)
def VY:=m 20 (s (a (m 3 VN) v2) (m 2 v0))
def VZ:=m (-2) (k 512)
def W0:=m (-6) (k 512)
def W1:=m 2 (k 128)
def W2:=a z0 z1
def W3:=s v0 v1
def W4:=m 5 (a (a VE v16) v6)
def W5:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 VN)) (m 3 v6)) v0) (k 8))
def W6:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 VN)) (m 7 v6)) (k 16))
def W7:=s v1 (m 2 v0)
def W8:=m (-2) (k 64)
def W9:=m 4 (k 512)
def Wa:=s (a (a (s (m 2 v4) v16) z1) v6) v15
def Wb:=m 31 v0
def Wc:=m (-2) (k 256)
def Wd:=m (-6) (k 256)
def We:=s v2 v3
def Wf:=m 4 (a Vu v16)
def Wg:=m 3 (k 256)
def Wh:=m (-6) (k 64)
def Wi:=s (a (m 2 v4) (m 3 v0)) (m 4 v2)
def Wj:=a (a (m 2 VN) v4) z1
def Wk:=m 3 (k 64)
def Wl:=s (m 8 v3) (m 4 v14)
def Wm:=a v4 v0
def Wn:=m (-4) (k 512)
def Wo:=m 4 (a Vu v14)
def Wp:=s (s (s (a W4 (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def Wq:=s (s (s (a VR (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def Wr:=a (m 2 v4) v0
def Ws:=s v9 (m 2 v5)
def Wt:=m 2 (a (k 84) z1)
def Wu:=m 10 v5
def Wv:=m 48 v0
def Ww:=m 2 v11
def Wx:=m 4 v11
def Wy:=m 2 v10
def Wz:=k (-512)
def WA:=m 5 (k 512)
def WB:=m 3 (k 128)
def WC:=a (a v15 (m 3 VN)) v6
def WD:=k (-256)
def WE:=a v6 (m 2 v2)
def WF:=s (m 2 v3) v7
def WG:=a (m 2 v3) v4
def WH:=m 20 (a (s (m 3 v4) (m 2 v15)) (k 3))
def WI:=s (s VE (k 34)) Wb
def WJ:=s (a (a (s (m 2 v4) v15) z1) v6) v16
def WK:=m 4 v10
def WL:=k (-64)
def WM:=m 2 (a (k 85) z1)
def dd:=E (a Vu v7) z0
def A:=L (a WE (m 2 v5)) v4
def w:=L VH WF
def r:=L z0 v0
def j:=L z0 v10
def e:=L z0 v11
def f:=L z0 v12
def M:=L z0 v13
def bm:=L z0 v14
def d:=L z0 v2
def l:=L z0 v4
def W:=L z0 v5
def c:=L z0 v8
def h:=L z0 v9
def b:=L v1 v0
def bO:=T (a (a (a (a (a (a VC (m 27461387 v9)) (m 40756444 v10)) (m 100 v11)) (m 18872519 v12)) (m 34686396 v13)) (m 46789896 v14)) z0
def bN:=L (k 256) v11
def zB:=L (m 0 (k 256)) v14
def Ir:=E VT (k 256)
def jq:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) Wb) z1)
def gc:=L VH (s (m 2 v3) v6)
def i:=L (a v0 v2) z1
def b4:=L z0 v1
def js:=L (s (m 2 v6) (m 2 v0)) v7
def jt:=L v6 Wm
def zT:=L (k 2) v0
def hs:=L v0 z0
def ce:=E Vq (k 256)
def em:=L (a (a WI v15) v6) v9
def cQ:=L (a v2 (m 3 v5)) v15
def t:=L WE (a (s v4 v7) v0)
def b2:=L WD v12
def x:=L z0 v6
def b3:=L Wc v13
def ci:=L (m (-3) (k 256)) v14
def d3:=L (s (a (a (s (m 5 (a (a VE v15) v6)) WK) Wu) Wv) (k 28)) v9
def bu:=L v7 Wm
def eM:=L (s (a (s (m 5 (a (a VE v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) Wb))
def y:=L (a (a v6 v0) v2) z1
def bx:=L (a v2 v5) z1
def N:=L v15 (a Wr z1)
def gF:=L v3 (s v15 (m 2 v7))
def M5:=L (a (s v2 (m 2 v1)) z1) v0
def M6:=L v0 (s v2 (m 2 v1))
def bZ:=L (a v4 (m 2 v7)) (m 2 v15)
def g:=L (m 2 v5) v10
def jy:=L (s Vw (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def o:=L v10 z0
def b5:=L v15 z1
def cR:=L z0 (a VP VY)
def ea:=L z0 (a VP (m 20 (s WC (m 4 v7))))
def cg:=L z0 (a VP VG)
def cJ:=L z0 (a (m 6 VP) W5)
def dU:=L z0 (a (m 12 VP) W6)
def cK:=L (s Vw (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dp:=L z0 (a VP (m 20 (s Wj (m 2 v7))))
def jC:=L (s Vw WH) (m 2 v9)
def eO:=L z0 (a VQ VY)
def bG:=L (s Vw (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def eX:=L z0 (a VQ (m 20 (s Wj (m 2 v7))))
def J:=L v2 z0
def eo:=L z0 (a VQ VG)
def ep:=L z0 (a (m 6 VQ) W5)
def er:=L z0 (a (m 12 VQ) W6)
def tT:=E v15 z1
def cs:=E v2 z1
def gi:=E v6 z0
def lF:=L (k 2) v4
def b0:=L v5 z0
def bE:=L (s Vw (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def ba:=L v6 v4
def jF:=L v7 z0
def lG:=L (s (m 2 v7) (m 2 v0)) v15
def tZ:=L (s (m 5 WI) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def Uk:=L VO VT
def DO:=L Wd v14
def DP:=L VO Vq
def DR:=E Vq WD
def bb:=L WD v13
def cU:=L z0 (a (a v3 v7) v0)
def b9:=L Wc v14
def fF:=L (m 2 v2) (a v3 v0)
def cd:=L v5 (a v3 v0)
def UT:=L (a Wd (m 1 Vq)) v14
def UZ:=L Vq Wc
def Ia:=L (a Wd (m 1 Vq)) v15
def b1:=L (a v0 v2) v6
def fk:=L (s Ww v0) v4
def du:=L (s v11 (k 256)) v8
def q:=L v6 z1
def bc:=T (a (a (a (a (a (a (a (a VC (m 5000 v6)) (m 27461387 v9)) (m 40756444 v10)) (m (-460282642) v11)) (m 100 v12)) (m 18872519 v13)) (m 34686396 v14)) (m 46789896 v15)) z0
def fl:=L (a Ww v16) (a v7 v4)
def U:=L (a v2 (m 3 v5)) v16
def b7:=L z0 v16
def AE:=L Vq z0
def wc:=L (a (k 256) v6) v4
def bX:=L Wd v15
def Vp:=L Vq (k 256)
def iz:=L v11 v4
def qK:=E Vq VO
def bh:=L v5 z1
def tt:=L v6 (s (a (s (s (a WF (m 4 v0)) (m 4 v2)) v1) v4) v7)
def ff:=E v16 z1
def bC:=L (a (a WI v16) v6) v9
def Ic:=L Wg Vq
def zy:=L v7 v4
def gb:=L WD v14
def AO:=L (m (-4) (k 256)) v15
def fg:=L (m 3 v7) Wi
def cY:=L (m 4 (s (s (a v16 Ww) v7) v4)) v17
def AP:=L v17 (k 256)
def bp:=E v3 (s v4 v7)
def cO:=L (s Wx (m 2 Wm)) v16
def AQ:=L v16 (k 256)
def AR:=L (m 1 (k 256)) v15
def it:=L VO v13
def AS:=L v17 VO
def AT:=L v16 VO
def tu:=L (k 256) v14
def qb:=L (m 6 (k 256)) v15
def AU:=L v17 Wg
def AV:=L v16 Wg
def bv:=E v11 (k 256)
def d2:=L (a v6 v5) Wm
def eU:=L (m 2 v2) v4
def dL:=L (m 2 v5) Wm
def AW:=L Wg v14
def AX:=L (m 4 (k 256)) v13
def Id:=L (a Wc (m 2 v17)) v15
def qc:=L VO v11
def AY:=L (s v17 (k 256)) v13
def AZ:=L (s v17 VO) v14
def Ie:=L (a Wc (m 2 v16)) v15
def B0:=L (s v16 (k 256)) v13
def qd:=L (s v16 VO) v14
def If:=E VJ (m 0 (k 256))
def e5:=E v5 (s (a (m 2 v6) v7) v4)
def dS:=L VH (s (m 2 v3) v5)
def gz:=L (a v4 z1) v5
def V:=L z0 v7
def jn:=L (k 256) v6
def Ig:=E VJ (m 1 (k 256))
def B1:=E VJ VO
def Ih:=L v4 (k 255)
def Ii:=L (a (k 255) z1) v4
def jo:=L (a v4 z1) v7
def B2:=L (k 3) v7
def B3:=E Vq Wg
def z:=E v7 (s (a Ww v16) v4)
def cE:=L (a v6 v1) (a (a (s (s (a WF (m 3 v0)) (m 4 v2)) v1) v16) v0)
def jp:=L (m (-3) (k 256)) v15
def zz:=E Vq (m 4 (k 256))
def eV:=L Wc v15
def cP:=L (k 2) v10
def eJ:=L (k 3) v16
def tv:=E VJ (m 5 (k 256))
def B4:=L v4 (k 179)
def Ij:=L v4 (k 178)
def fh:=E Vq (m 5 (k 256))
def qe:=L W2 v0
def Ik:=L (a (k 178) z1) v4
def hp:=L (m 0 (k 256)) v15
def Il:=L v7 (k 333)
def Im:=L (a (k 333) z1) v5
def B5:=L (a (k 179) z1) v4
def tw:=L v16 z1
def qf:=L (k 2) v16
def zA:=L VV VK
def In:=E (m 4 (a W3 v2)) (m 5 (k 256))
def Io:=E v2 (s WG v1)
def B6:=E v4 z1
def B7:=L (k 256) v3
def B8:=L (k 4) (s (m 2 v0) v2)
def Ip:=L v1 (k 180)
def Iq:=L (a (k 180) z1) v4
def el:=E Vq (m 6 (k 256))
def bi:=G (m 2 (s (m 3 v4) Ww)) (a (m 3 (s v16 v0)) v6)
def bH:=L v7 (s Wr (m 4 v2))
def gA:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def fx:=L (a v0 v1) z1
def qg:=L (k 256) v4
def Is:=L We (m 2 (k 84))
def gB:=L v3 z1
def dM:=L (m 7 (k 256)) Vq
def ck:=L (s (a (a (s W4 WK) Wu) Wv) (k 28)) v9
def zC:=L Vx (m 4 (k 215))
def B9:=L v7 (k 341)
def tx:=E v4 (s (a (m 2 v5) v6) v2)
def zD:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v6 v0)) v3)
def It:=L (a (k 341) z1) v4
def qh:=L (a v0 v1) v3
def Ba:=L We (m 2 (k 85))
def zE:=L v3 z0
def gC:=L WM VL
def Iu:=L (a (k 853) z1) v1
def Iv:=L W7 (m 4 (k 213))
def ty:=L (a (k 341) z1) v7
def Iw:=L (m 4 (a (k 213) z1)) Vx
def cn:=L v6 z0
def zF:=L W2 v6
def fy:=L v1 z0
def hq:=L W2 v1
def qi:=L Wt VL
def Ix:=L Wt We
def zG:=L v2 (k 170)
def qj:=L (a (k 170) z1) v4
def zH:=L (m 4 (a (k 215) z1)) Vx
def Iy:=L v16 z0
def jr:=L W2 v16
def zI:=L Vx (m 4 (k 216))
def zJ:=E v6 (s (a (m 2 v9) v10) v3)
def zK:=E v9 (k 256)
def Iz:=L W2 v5
def IA:=L Wt (s v3 v5)
def Bb:=L (m 7 (k 256)) (m 4 (a We v6))
def zL:=L (s (a (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v10) v5)) (m 4 v8)) (m 10 v4)) Wv) (k 28)) v7
def IB:=L (s v8 (m 2 v4)) (m 4 (k 216))
def IC:=L v10 z1
def ID:=L v7 (k 795)
def IE:=L (a z1 z1) v0
def zM:=L W3 (m 2 z0)
def zN:=L v0 (a z1 W3)
def tz:=E v5 (s (a (m 2 v6) v7) v3)
def zO:=E v6 (k 256)
def tA:=G (m 2 (s (m 3 v3) (m 2 v6))) (a (m 3 (s v7 v0)) v4)
def Bc:=L (a v0 v1) v4
def zP:=L (m 7 (k 256)) VS
def IF:=L v2 (k 276)
def gD:=E Vq (m 7 (k 256))
def ls:=L (a (k 276) z1) v3
def zQ:=L v9 (k 795)
def Bd:=L (m 4 (a (k 216) z1)) Vx
def IG:=L Vx (m 4 (k 217))
def IH:=L (m 4 (a (k 217) z1)) W7
def II:=L v1 (k 871)
def IJ:=L (a (k 871) z1) v10
def Be:=L (a (k 795) z1) v9
def Bf:=L (k 3) v5
def Bg:=G (m 2 (s (m 3 v3) (m 2 v9))) (a (m 3 (s v10 v0)) v5)
def Bh:=L (a v0 v1) v5
def IK:=L z1 v4
def Bi:=L (m 5 v6) (a (a (s (a (m 4 v9) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def IL:=L (s v8 (m 2 v4)) (m 4 (k 213))
def zR:=L v2 (k 277)
def IM:=L v7 (k 817)
def tB:=L (a (k 277) z1) v3
def hr:=L (m 5 v7) (a (a (s (a Wx (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def zS:=L Vx (m 4 (k 213))
def IN:=L v9 (k 817)
def IO:=L v3 (k 277)
def IP:=L WM Vu
def IQ:=L v7 (k 3)
def IR:=L (a (k 3) z1) v0
def IS:=L W3 (m 2 z1)
def IT:=L (a (k 3) z1) v5
def IU:=L WM We
def IV:=L v2 (k 172)
def IW:=L (a (k 172) z1) v4
def Bj:=E v2 (s WG v0)
def Bk:=L z0 (s (a (s (m 2 v0) v2) v1) v4)
def IX:=L Wt W3
def IY:=L v0 (k 170)
def ht:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def fi:=L (s Wp (m 20 VV)) (m 2 v9)
def IZ:=L v9 (k 2078)
def gE:=L VK VV
def J0:=L (a (k 2078) z1) v9
def Bl:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def ju:=L (s Wp (m 20 VK)) (m 2 v9)
def J1:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def Bm:=L v2 z1
def J2:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def Bn:=E v1 z1
def Bo:=E v5 z1
def J3:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def Bp:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def hu:=L VV z0
def hv:=L (s (s (a W4 (m 35 v6)) (k 25)) (m 21 v0)) v9
def Bq:=L (m 8 (k 256)) Vq
def tC:=E v11 VO
def e6:=E v8 v11
def J4:=L Vq (m 9 (k 256))
def J5:=E Vq (m 10 (k 256))
def J6:=L (m 11 (k 256)) Vq
def jv:=E v11 Wg
def cf:=L Ww (m 3 v8)
def J7:=L Vq (m 15 (k 256))
def J8:=E v4 Wg
def J9:=L We (m 2 (k 255))
def Ja:=L (m 2 (a (k 255) z1)) VL
def Br:=E Vq (m 16 (k 256))
def Jb:=L (m 17 (k 256)) Vq
def zU:=L (m 4 (k 256)) v8
def be:=T (a (a (a (a (a (a Vz (m 28255695 v9)) (m 41628075 v10)) (m 100 v11)) (m 54046862 v12)) (m 21477819 v13)) (m 14423976 v14)) z0
def Jc:=L (k 256) VT
def bD:=L (k 256) Vq
def B:=L (m (-9) Vq) v14
def Jd:=L Vx (m 4 (k 130))
def Je:=L v3 (k 63)
def Jf:=L (a (k 63) z1) v3
def eK:=L z0 v15
def Jg:=L (m 4 (a (k 130) z1)) Vx
def zV:=L v15 (m 2 v4)
def tD:=L z0 (a VQ (m 20 (s WC (m 4 v7))))
def qk:=L (a Wm v1) z1
def ql:=L z0 (a (a v2 v5) v0)
def Jh:=L VS WD
def Ji:=L Vu (m 2 (k 31))
def bB:=L (m 11 Vq) v14
def tE:=L Vq (m 256 (k (-2)))
def qm:=L (m 2 (a (k 31) z1)) VL
def qn:=L (m 256 (a (k (-2)) z1)) Vq
def zW:=L (k 4) WF
def jw:=L Vq WD
def qo:=L v2 (a v3 v7)
def e7:=L v7 (k (-1))
def Jj:=L (k 2) v1
def Jk:=L W7 (m 4 z0)
def en:=L (m 4 W2) Vx
def zX:=L (n v0) v3
def fz:=L z1 v5
def gd:=L (k 3) v15
def tF:=L v10 (k 10)
def Jl:=L (a (k 10) z1) v1
def Jm:=L W7 (m 4 (k 2))
def Bs:=L v0 z1
def Bt:=L (m 4 (a (k 2) z1)) Vx
def qp:=L Vx (m 4 (k 3))
def Jn:=L z1 v0
def Jo:=L (m 4 (a (k 3) z1)) W7
def Jp:=L v1 (k 15)
def Jq:=L (a (k 15) z1) v1
def Jr:=L W7 (m 4 (k 3))
def tG:=L (m 4 (a (k 3) z1)) Vx
def fA:=L (a v16 Ww) (a v3 (m 2 v7))
def lu:=L (s (m 11 Vq) (m 15 (k 256))) v15
def bF:=T (a (a (a (a (a (a (a (a Vz (m 2245028980 v6)) (m 28255695 v9)) (m 41628075 v10)) (m (-713334192) v11)) (m 100 v12)) (m 54046862 v13)) (m 21477819 v14)) (m 14423976 v15)) z0
def lv:=L (s (a Ww v4) v0) (a (m 2 v3) (m 2 v7))
def zY:=L z0 Vq
def Bu:=L (m (-15) (k 256)) v15
def Bv:=L (m (-10) (k 256)) v15
def Js:=L (m 30 (k 256)) v15
def Jt:=L (a Wd (m 5 v17)) v15
def tH:=L (a Wd (m 5 v16)) v15
def Ju:=L v16 (s Wx (k 256))
def Jv:=E v0 (k 256)
def Jw:=L VO v0
def gf:=L Wx v13
def hw:=L Wx v16
def Jx:=L (m (-13) (k 256)) v15
def Jy:=L v3 (k 165)
def Jz:=L (a (k 165) z1) v3
def JA:=L VL (m 2 (k 89))
def Bw:=L (m 2 (a (k 89) z1)) VL
def eL:=L (m (-12) (k 256)) v15
def JB:=L Vx (m 4 (k 87))
def qq:=L VL (m 2 (k 85))
def JC:=L (m 4 (a (k 87) z1)) Vx
def JD:=L Vx (m 4 (k 88))
def JE:=L (m 4 (a (k 88) z1)) Vx
def JF:=L (m 4 (a (k 87) z1)) W7
def JG:=E (m 4 (a We v6)) (m 6 (k 256))
def JH:=L v2 (k 213)
def JI:=L v7 (k 304)
def JJ:=L v8 (k 340)
def tI:=L (a (k 213) z1) v3
def JK:=L v10 (k 340)
def Bx:=L v9 (k 304)
def zZ:=L v3 (k 213)
def JL:=L (a (k 304) z1) v9
def JM:=L z0 (s (a (s (m 2 v2) v4) v3) v6)
def JN:=L (k 256) v5
def lw:=L (k 2) VK
def JO:=L (m (-9) (k 256)) v15
def JP:=L (m 4 (k 256)) v11
def bK:=T (a (a (a (a (a (a VB (m 27477753 v9)) (m 41094374 v10)) (m 3345678127 v11)) (m 19233006 v12)) (m 36643033 v13)) (m 46410039 v14)) z0
def e8:=L (k 512) v11
def lx:=L (m 0 (k 512)) v14
def JQ:=E VT (k 512)
def cb:=E Vq (k 512)
def bj:=L Wz v12
def bo:=L VZ v13
def cc:=L (m (-3) (k 512)) v14
def JR:=L Vy VT
def eN:=L W0 v14
def By:=L Vy Vq
def Bz:=E Vq Wz
def cT:=L Wz v13
def bY:=L VZ v14
def JS:=L (a W0 (m 1 Vq)) v14
def JT:=L Vq VZ
def BA:=L (a W0 (m 1 Vq)) v15
def iu:=L (s v11 (k 512)) v8
def bf:=T (a (a (a (a (a (a (a (a VB (m 5000 v6)) (m 27477753 v9)) (m 41094374 v10)) (m (-465315356) v11)) (m 3345678127 v12)) (m 19233006 v13)) (m 36643033 v14)) (m 46410039 v15)) z0
def ly:=L (a (k 512) v6) v4
def de:=L W0 v15
def JU:=L Vq (k 512)
def gg:=E Vq Vy
def dm:=E v11 (k 512)
def JV:=L v3 (k 256)
def JW:=L (a (k 256) z1) v3
def JX:=L WG (a v2 v0)
def JY:=L (k 3) v4
def A0:=L (k 512) v3
def BB:=L W3 VO
def qr:=L v1 z1
def JZ:=L v2 v0
def BC:=L (m 2 (a (k 256) z1)) VL
def qs:=E v11 Vy
def e9:=E v11 VM
def BD:=L W9 v11
def A1:=L W9 v8
def M0:=E (m 4 (a W3 v2)) Vy
def M1:=L WG (a v2 v1)
def M2:=L v1 (k 513)
def M3:=L (a (k 513) z1) v0
def M4:=L VM Vq
def dT:=L Wz v14
def BE:=L Wn v15
def BF:=L v17 (k 512)
def BG:=L v16 (k 512)
def BH:=L (m 1 (k 512)) v15
def tJ:=L Vy v13
def BI:=L v17 Vy
def BJ:=L v16 Vy
def BK:=L (k 512) v14
def jx:=L (m 6 (k 512)) v15
def BL:=L v17 VM
def BM:=L v16 VM
def lz:=L VM v14
def qt:=L W9 v13
def A2:=L W2 v4
def M7:=L VH (s (m 2 v3) v4)
def BN:=L W2 v3
def iv:=L W2 v7
def A3:=L (m 2 W2) VL
def M8:=L (a VZ (m 2 v17)) v15
def BO:=L Vy v11
def M9:=L (s v17 (k 512)) v13
def Ma:=L (s v17 Vy) v14
def Mb:=L (a VZ (m 2 v16)) v15
def Mc:=L (s v16 (k 512)) v13
def Md:=L (s v16 Vy) v14
def Me:=E VJ (m 0 (k 512))
def lA:=L (k 512) v6
def Mf:=E VJ (m 1 (k 512))
def BP:=E VJ Vy
def Mg:=L v4 (k 511)
def Mh:=L (a (k 511) z1) v0
def Mi:=L W3 (m 2 (k 255))
def Mj:=E VT Vy
def A4:=L (a v0 v2) v5
def Mk:=L (a v4 z1) v6
def Ml:=L (m 2 (a (k 255) z1)) (s v4 v5)
def Mm:=E Vq VM
def Mn:=L (m (-3) (k 512)) v15
def A5:=E Vq W9
def da:=L VZ v15
def Mo:=L VL (m 2 (k 204))
def Mp:=L (m 2 (a (k 204) z1)) VL
def BQ:=E VT WA
def A6:=E v6 (s (a (m 2 v7) v8) v4)
def BR:=L (k 512) v7
def BS:=L (s v4 v5) (m 2 (k 178))
def BT:=L (m 2 (a (k 178) z1)) (s v4 v5)
def BU:=L v4 (k 358)
def A7:=E Vq WA
def BV:=L (a (k 358) z1) v4
def tK:=L (m 0 (k 512)) v15
def Mq:=E Vq (m 6 (k 512))
def jz:=L (m 7 (k 512)) Vq
def Mr:=L Vx (m 4 (k 430))
def Ms:=L (m 4 (a (k 430) z1)) Vx
def Mt:=L v9 (k 4213)
def Mu:=L (a (k 4213) z1) v9
def Mv:=L (m 8 (k 512)) Vq
def Mw:=L Vq (m 9 (k 512))
def Mx:=E Vq (m 10 (k 512))
def My:=L (m 11 (k 512)) Vq
def Mz:=L Vq (m 15 (k 512))
def BW:=E v4 VM
def MA:=L We (m 2 (k 511))
def fj:=E Vq (m 16 (k 512))
def tL:=L (m 2 (a (k 511) z1)) VL
def BX:=L v4 (k 1024)
def A8:=L (a (k 1024) z1) v4
def MB:=L (s v16 v17) (m 2 z0)
def MC:=L v16 (a z1 (s v16 v17))
def BY:=L (m 2 W2) (s v16 v17)
def BZ:=L (s v16 v17) v16
def A9:=L v3 (k 1024)
def Aa:=L (a (k 1024) z1) v3
def MD:=E VT (m 16 (k 512))
def ME:=E v7 VM
def MF:=L (k 2) (s (a (m 3 v5) v2) (m 2 v0))
def MG:=L (m 2 (a (k 511) z1)) (s v4 v5)
def MH:=L v8 z1
def MI:=L (s (a (a (s (m 2 v2) v4) z1) v3) v6) z0
def MJ:=E VJ (m 16 (k 512))
def MK:=E v6 VM
def ML:=L (k 2) v7
def D0:=L We Vy
def D1:=L (m 2 (a (k 512) z1)) VL
def MM:=E v5 VM
def MN:=E v6 z1
def MO:=L (m 17 (k 512)) Vq
def b8:=T (a (a (a (a (a (a VD (m 15729169 v9)) (m 28317604 v10)) (m 54667214 v11)) (m 9874632 v12)) (m 8961198 v13)) (m 27725067 v14)) z0
def D2:=L v4 z0
def dN:=L (a (s v15 (m 2 v7)) z1) v3
def bU:=L (k 64) v11
def Ab:=L (m 0 (k 64)) v14
def bJ:=E Vq (k 64)
def D3:=L (a (a VE v15) v6) (s (a (k 34) Wb) z1)
def D:=L WL v12
def I:=L W8 v13
def bL:=L (m (-3) (k 64)) v14
def MP:=L VW VT
def jA:=L Wh v14
def jB:=L VW Vq
def D4:=E Vq WL
def bS:=L WL v13
def bz:=L W8 v14
def MQ:=L VS W8
def D5:=L Vu (m 2 (k 15))
def eW:=L (a Wh (m 1 Vq)) v14
def MR:=L Vq (m 64 (k (-3)))
def fB:=L (m 2 (a (k 15) z1)) VL
def D6:=L (m 64 (a (k (-3)) z1)) Vq
def gh:=L Vq W8
def D7:=L (s v15 v16) (m 2 z0)
def D8:=L v15 (a z1 (s v15 v16))
def MS:=E v0 z1
def MT:=L (m 2 W2) W3
def MU:=L W3 v0
def D9:=L (a Wh (m 1 Vq)) v15
def dn:=L (s v11 (k 64)) v8
def bW:=T (a (a (a (a (a (a (a (a VD (m 531315192 v6)) (m 15729169 v9)) (m 28317604 v10)) (m (-232726524) v11)) (m 54667214 v12)) (m 9874632 v13)) (m 8961198 v14)) (m 27725067 v15)) z0
def eb:=L Wh v15
def Da:=L Vq (k 64)
def tM:=E Vq VW
def Ac:=L (a (k 64) v6) v4
def MV:=L Wk Vq
def hx:=L WL v14
def Db:=L (m (-4) (k 64)) v15
def Dc:=L v17 (k 64)
def Dd:=L v16 (k 64)
def De:=L (m 1 (k 64)) v15
def iw:=L VW v13
def Df:=L v17 VW
def Dg:=L v16 VW
def tN:=L (k 64) v14
def qu:=L (m 6 (k 64)) v15
def Dh:=L v17 Wk
def Di:=L v16 Wk
def cZ:=E v11 (k 64)
def Dj:=L Wk v14
def Dk:=L (m 4 (k 64)) v13
def MW:=L (a W8 (m 2 v17)) v15
def qv:=L VW v11
def Dl:=L (s v17 (k 64)) v13
def Dm:=L (s v17 VW) v14
def MX:=L (a W8 (m 2 v16)) v15
def Dn:=L (s v16 (k 64)) v13
def qw:=L (s v16 VW) v14
def MY:=E VJ (m 0 (k 64))
def Ad:=L (k 64) v6
def MZ:=E VJ (m 1 (k 64))
def qx:=E Vq Wk
def Ae:=L (m (-3) (k 64)) v15
def Do:=E Vq (m 4 (k 64))
def fC:=L W8 v15
def N0:=E VJ (m 5 (k 64))
def N1:=L v4 (k 44)
def tO:=E Vq (m 5 (k 64))
def Dp:=L (a (k 44) z1) v4
def tP:=L (m 0 (k 64)) v15
def gG:=E Vq (m 6 (k 64))
def qy:=L (m 7 (k 64)) Vq
def N2:=L (k 64) v4
def N3:=L We (m 2 (k 20))
def N4:=L (m 2 (a (k 20) z1)) VL
def N5:=L (a (s W4 (m 18 v10)) Wu) v9
def qz:=L (m 8 (k 64)) Vq
def tQ:=E v11 VW
def N6:=L Vq (m 9 (k 64))
def N7:=E Vq (m 10 (k 64))
def N8:=L (m 11 (k 64)) Vq
def lB:=E v11 Wk
def N9:=L Vq (m 15 (k 64))
def Na:=E v4 Wk
def Nb:=L We (m 2 (k 63))
def lC:=L (m 2 (a (k 63) z1)) VL
def Nc:=E Vq (m 16 (k 64))
def Nd:=L (m 17 (k 64)) Vq
def Af:=L (m 4 (k 64)) v8
def b6:=T (a (a (a (a (a (a VA (m 27907958 v9)) (m 80638273 v10)) (m 100 v11)) (m 48419587 v12)) (m 15050780 v13)) (m 15223696 v14)) z0
def bq:=L (k 64) Vq
def Ne:=L VS WL
def Nf:=L Vu (m 2 (k 7))
def Ag:=L Vq (m 64 (k (-2)))
def qA:=L (m 2 (a (k 7) z1)) VL
def qB:=L (m 64 (a (k (-2)) z1)) Vq
def Ng:=L v4 (k 16)
def Nh:=L (a (k 16) z1) v4
def eY:=L Vq WL
def Dq:=L (a (k 10) z1) v10
def lD:=L (s (m 11 Vq) (m 15 (k 64))) v15
def bP:=T (a (a (a (a (a (a (a (a VA (m 1379376942 v6)) (m 27907958 v9)) (m 80638273 v10)) (m (-695535570) v11)) (m 100 v12)) (m 48419587 v13)) (m 15050780 v14)) (m 15223696 v15)) z0
def Dr:=L (m (-15) (k 64)) v15
def Ds:=L (m (-10) (k 64)) v15
def Ni:=L (m 30 (k 64)) v15
def Nj:=L (a Wh (m 5 v17)) v15
def tR:=L (a Wh (m 5 v16)) v15
def Nk:=L v16 (s Wx (k 64))
def Nl:=E v0 (k 64)
def Nm:=L VW v0
def tS:=L (m (-13) (k 64)) v15
def Nn:=L v4 (k 57)
def No:=L (a (k 57) z1) v4
def Np:=L VL (m 2 (k 22))
def Nq:=L (m 2 (a (k 22) z1)) VL
def hy:=L (m (-12) (k 64)) v15
def Nr:=L (k 64) v3
def Ns:=L (m 2 (a (k 20) z1)) W3
def Nt:=L v0 (k 42)
def Dt:=E VS (m 6 (k 64))
def Nu:=E v5 (s (a (m 2 v7) v8) v3)
def Nv:=E v7 (k 64)
def Nw:=L z0 (s (a (s (m 2 v3) v5) v4) v8)
def Nx:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v3) v5) z1) v4) v8))) (m 2 v6)
def Ny:=L Vu (m 2 (k 21))
def Nz:=L v4 z1
def NA:=L v6 (k 158)
def NB:=L (a (k 158) z1) v9
def Du:=L (a (k 42) z1) v4
def Ah:=L VL (m 2 (k 21))
def NC:=L v3 (k 53)
def Dv:=L (a (k 53) z1) v3
def ND:=L v9 (k 185)
def Dw:=L (m 2 (a (k 21) z1)) VL
def Dx:=L (a (k 185) z1) v9
def NE:=E v6 (k 64)
def NF:=L v2 (k 53)
def NG:=L (m (-9) (k 64)) v15
def NH:=L (m 4 (k 64)) v11
def NI:=L Vx (m 4 z0)
def bd:=T (a (a (a (a (a (a VF (m 10863650 v9)) (m 27375668 v10)) (m 64197625 v11)) (m 18414465 v12)) (m 8865367 v13)) (m 4190061 v14)) z0
def Dy:=L v3 (k (-1))
def Dz:=L (a (k (-1)) z1) v3
def br:=L (k (-128)) v12
def ca:=L (k 128) Vq
def bs:=L (m (-2) (k 128)) v13
def NJ:=L (k 128) VT
def NK:=L VS (k (-128))
def DA:=L Vq (m 128 (k (-2)))
def qC:=L (m 128 (a (k (-2)) z1)) Vq
def NL:=L v4 (k 32)
def Ai:=L (a (k 32) z1) v4
def fD:=L Vq (k (-128))
def NM:=L (a (k 15) z1) v10
def dq:=L (k (-128)) v13
def dr:=L (k 128) v11
def dO:=L (m (-2) (k 128)) v14
def lE:=L (s (m 11 Vq) (m 15 (k 128))) v15
def gH:=L (s v11 (k 128)) v8
def bM:=T (a (a (a (a (a (a (a (a VF (m 357939577 v6)) (m 10863650 v9)) (m 27375668 v10)) (m (-225950254) v11)) (m 64197625 v12)) (m 18414465 v13)) (m 8865367 v14)) (m 4190061 v15)) z0
def NN:=L (a (k 128) v6) v4
def DB:=L (m (-15) (k 128)) v15
def Aj:=L (k (-128)) v14
def DC:=L (m (-10) (k 128)) v15
def NO:=L v17 (k 128)
def NP:=L v16 (k 128)
def Ak:=L (m (-2) (k 128)) v15
def tU:=L W1 v13
def NQ:=L v17 W1
def NR:=L v16 W1
def DD:=L (k 128) v14
def DE:=L (m 6 (k 128)) v15
def NS:=L v17 WB
def NT:=L v16 WB
def fE:=E v11 (k 128)
def Al:=L WB v14
def Am:=L (m 30 (k 128)) v15
def An:=L (m 4 (k 128)) v13
def DF:=L (a (m (-6) (k 128)) (m 5 v17)) v15
def Ao:=L W1 v11
def NU:=L (s v17 (k 128)) v13
def DG:=L (s v17 W1) v14
def qD:=L (a (m (-6) (k 128)) (m 5 v16)) v15
def NV:=L (s v16 (k 128)) v13
def qE:=L (s v16 W1) v14
def NW:=L v16 (s Wx (k 128))
def NX:=E v0 (k 128)
def NY:=L W1 v0
def tV:=E v11 WB
def NZ:=L Wx v17
def DH:=L (m 4 (k 128)) v8
def U0:=E VJ (m 0 (k 128))
def DI:=L (k 128) v6
def U1:=E VJ (m 1 (k 128))
def U2:=E Vq W1
def U3:=L (m 0 (k 128)) v15
def U4:=E Vq WB
def U5:=L (m (-13) (k 128)) v15
def U6:=E Vq (m 4 (k 128))
def jD:=E Vq (m 5 (k 128))
def jE:=L (m (-3) (k 128)) v15
def U7:=L v4 (k 89)
def U8:=L (a (k 89) z1) v0
def U9:=L W3 (m 2 (k 44))
def DJ:=L (a (k 89) z1) v4
def DK:=L (m 2 (a (k 44) z1)) VL
def qF:=E Vq (m 6 (k 128))
def qG:=L (m (-12) (k 128)) v15
def Ua:=L v9 (k 373)
def Ub:=L (a (k 373) z1) v9
def Uc:=L (m (-9) (k 128)) v15
def Ud:=L (m 7 (k 128)) Vq
def Ue:=L (m 8 (k 128)) Vq
def Uf:=E v11 W1
def Ap:=L (m (-6) (k 128)) v15
def Ug:=L (m 4 (k 128)) v11
def DL:=E (a Vu v14) z0
def tW:=L VH (s (m 2 v3) v14)
def cj:=L WE (a (s v4 v14) v0)
def bg:=T (a (a (a (a (a (a VI (m 28214704 v8)) (m 42004858 v9)) (m 197970351 v10)) (m 55032830 v11)) (m 37058930 v12)) (m 32995042 v13)) z0
def ec:=L (k 512) v10
def tX:=L W0 v13
def ct:=E Wo (k 512)
def tY:=L (a (a (s (s Wl (k 34)) Wb) v15) v6) v8
def bk:=L Wz v11
def bw:=L VZ v12
def bt:=L Wn v13
def DM:=L (s (a (a (s (m 5 (a (a Wl v15) v6)) (m 4 v9)) Wu) Wv) (k 28)) v8
def Aq:=L (s (m 2 v14) (m 2 v0)) v15
def Uh:=L Ws (m 4 (k 258))
def gj:=L v14 Wm
def Ui:=L (m 4 (a (k 258) z1)) Ws
def df:=E VU (k 512)
def Uj:=L (a v2 (m 3 v5)) v14
def ds:=L WE (a (s v4 v15) v0)
def Ul:=L (s (a (a (s (m 5 (a (a VX v14) v6)) (m 4 v9)) Wu) Wv) (k 28)) v8
def DN:=L (s (a (s (m 5 (a (a VX v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v8 (k 34)) Wb))
def w0:=L v15 Wm
def dt:=L v14 (a Wr z1)
def Um:=L v3 (s v14 (m 2 v15))
def Un:=L (a (s v1 (m 2 v2)) z1) v0
def Uo:=L v0 (s v1 (m 2 v2))
def Ar:=L (a v4 (m 2 v14)) (m 2 v15)
def bl:=L (m 2 v5) v9
def Up:=L (s Vv (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v8)
def bI:=L v9 z0
def As:=L z0 (a Vt VY)
def jG:=L z0 (a Vt (m 20 (s Wj (m 2 v15))))
def hz:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a Wl v15) v6))) (m 15 VN)) (m 42 v0)) (k 21)) (m 15 v15)) VG)
def w1:=L z0 (a (m 6 Vt) (m 20 (a (a (s (a (a (s (n v14) (m 12 v15)) (m 8 v4)) (m 10 VN)) (m 3 v6)) v0) (k 8))))
def qH:=L z0 (a (m 12 Vt) (m 20 (a (s (a (a (s (m (-4) v14) (m 20 v15)) (m 16 v4)) (m 19 VN)) (m 7 v6)) (k 16))))
def At:=L z0 (a Vs VY)
def jH:=L (s Vv (m 20 (s (a v15 (k 3)) (m 4 v14)))) (m 2 v8)
def w2:=L z0 (a Vt (m 20 (s (a (a v14 (m 3 VN)) v6) (m 4 v15))))
def Au:=L z0 (a Vs (m 20 (s Wj (m 2 v14))))
def Av:=L z0 (a Vs VG)
def Aw:=L z0 (a (m 6 Vs) (m 20 (a (a (s (a (a (s (n v15) (m 12 v14)) (m 8 v4)) (m 10 VN)) (m 3 v6)) v0) (k 8))))
def Ax:=L z0 (a (m 12 Vs) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v14)) (m 16 v4)) (m 19 VN)) (m 7 v6)) (k 16))))
def Uq:=L (s Vv WH) (m 2 v8)
def jI:=L (s Vv (m 10 (a (s (s (m 7 v15) (m 12 v14)) (m 4 v4)) (k 3)))) (m 2 v8)
def Ur:=L z0 (a Vs (m 20 (s WC (m 4 v14))))
def hA:=L (s Vv (m 20 (a (s (s (m 3 v15) (m 5 v14)) (m 2 v4)) z1))) (m 2 v8)
def DQ:=L (s (m 5 (s (s Wl (k 34)) Wb)) (m 40 v4)) (m 3 (a (a v8 (m 8 v9)) (m 4 v5)))
def Us:=L Vy Wo
def Ut:=E VS Wz
def Uu:=L Vu (m 2 (k 63))
def lH:=E Wo Wz
def Uv:=L (k 4) (s (m 2 v3) v14)
def Uw:=L v14 (k (-1))
def Ux:=L v2 (a v3 v14)
def DS:=L (k 2) v9
def Uy:=L v9 (k 10)
def Uz:=L (m 4 (a (k 2) z1)) Ws
def DT:=L z0 (a (a v3 v14) v0)
def UA:=L (a W0 (m 0 Wo)) v13
def UB:=L Wo VZ
def UC:=L (a W0 (m 0 VU)) v14
def DU:=L (s Wy v0) v4
def hB:=L (s v10 (k 512)) v7
def bQ:=T (a (a (a (a (a (a (a (a VI (m 5000 v6)) (m 28214704 v8)) (m 42004858 v9)) (m (-826227739) v10)) (m 197970351 v11)) (m 55032830 v12)) (m 37058930 v13)) (m 32995042 v14)) z0
def UD:=L (a W0 (m 0 Wf)) v14
def DV:=L (a Wy v15) (a v16 v4)
def lI:=L VH (s (m 2 v3) v16)
def UE:=L Wf z0
def ed:=L VH (s (m 2 v3) v15)
def UF:=L z0 VU
def UG:=L Wf (k 512)
def DW:=E VU Vy
def DX:=L v10 v4
def Ay:=L (a (a (s (s VX (k 34)) Wb) v16) v6) v8
def UH:=L VM VU
def UI:=L v15 v4
def w3:=E v3 (s v4 v16)
def w4:=L (m 4 (s (s (a v15 Wy) v16) v4)) v17
def eZ:=E v3 (s v4 v15)
def w5:=L (s WK (m 2 Wm)) v16
def w6:=L Vy v12
def DY:=L (k 512) v13
def DZ:=L (m 7 (k 512)) v14
def f0:=E v10 (k 512)
def w7:=L (m 15 (k 512)) v14
def w8:=L VM v13
def w9:=L W9 v12
def I0:=L v15 z0
def I1:=L W2 v15
def I2:=L (m 3 v15) Wi
def UJ:=L (s (a (a (s (m 5 (a (a VX v16) v6)) (m 4 v9)) Wu) Wv) (k 28)) v8
def UK:=L (a Wn (m 2 v17)) v14
def Az:=L Vy v10
def UL:=L (m 3 v16) Wi
def UM:=L (s v17 (k 512)) v12
def UN:=L (s v17 Vy) v13
def jJ:=L (a Wn (m 2 v16)) v14
def UO:=L (s v16 (k 512)) v12
def jK:=L (s v16 Vy) v13
def UP:=L v16 (s WK (k 512))
def UQ:=E v0 (k 512)
def UR:=L Vy v0
def I3:=E v7 v10
def lJ:=L WK v12
def lK:=L WK v16
def qI:=E v10 VM
def qJ:=L Wy (m 3 v7)
def US:=L (k 3) v17
def UU:=L (s (a (a (s (m 5 (a (a VX v17) v6)) (m 4 v9)) Wu) Wv) (k 28)) v8
def I4:=L W9 v7
def UV:=E Vq (m 0 (k 512))
def I5:=E v7 (s (a (m 2 v5) v6) v4)
def I6:=L (k 512) v5
def UW:=E Vq (m 1 (k 512))
def ix:=E v15 (s (a Wy v16) v4)
def UX:=L (a v4 z1) v15
def wa:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v15) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def UY:=E VU VM
def V0:=E VU W9
def I7:=E (m 4 (a Vu v8)) WA
def I8:=E v8 (s (a (m 2 v6) v7) v4)
def I9:=L VH (s (m 2 v3) v8)
def AA:=E VU WA
def V1:=E (m 4 (a W3 v4)) WA
def V2:=E v4 (s (a (m 2 v3) v5) v1)
def V3:=L (k 4) (s (m 2 v0) v4)
def V4:=L (s v1 v2) (m 2 (k 179))
def V5:=L (m 2 (a (k 179) z1)) VL
def wb:=E Wf (m 6 (k 512))
def hC:=E v16 (s (a Wy v15) v4)
def iy:=G (m 2 (s (m 3 v4) Wy)) (a (m 3 (s v15 v0)) v6)
def AB:=L (a (a (s (s (s (m 8 v3) (m 4 v16)) (k 34)) Wb) v15) v6) v8
def V6:=L (s (a (a (s VR (m 4 v9)) Wu) Wv) (k 28)) v8
def V7:=L Ws (m 4 (k 174))
def Ib:=E VU (m 6 (k 512))
def V8:=G (m 2 (s (m 3 v4) Wy)) (a (m 3 (s v16 v0)) v6)
def V9:=L (m 4 (a (k 174) z1)) Ws
def Va:=L v15 (s Wr (m 4 v2))
def Vb:=L z0 (s (a (s (m 2 v4) v15) v6) v16)
def Vc:=L VK WJ
def Vd:=L (s (s (s (s (a (m 5 (a (a VX v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 WJ)) (m 2 v8)
def Ve:=L v8 (k 1653)
def Vf:=L (a (k 1653) z1) v8
def Vg:=L VK Wa
def Vh:=L (s Wq (m 20 Wa)) (m 2 v8)
def lL:=L v16 (s Wr (m 4 v2))
def Vi:=L (s Wq (m 20 VK)) (m 2 v8)
def Vj:=L Wa z0
def Vk:=L (s (s (a VR (m 35 v6)) (k 25)) (m 21 v0)) v8
def Vl:=L (m 7 (k 512)) Wf
def Vm:=L (m 8 (k 512)) Wf
def Vn:=E v10 Vy
def AC:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v16) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def AD:=L Wn v14
def Vo:=L W9 v10
def bn:Int:=400
def bA:Int:=200
def bR:Int:=354383188
def bT:Int:=15729169
def bV:Int:=1200
def ch:Int:=600
def cl:Int:=55815916
def cm:Int:=70989115
def co:Int:=18414465
def cp:Int:=4190061
def cq:Int:=64197625
def cr:Int:=8865367
def cu:Int:=1066004552
def cv:Int:=13382712508
def cw:Int:=146572132
def cx:Int:=185640156
def cy:Int:=193678348
def cz:Int:=27461387
def cA:Int:=60203120
def cB:Int:=60894784
def cC:Int:=76932024
def cD:Int:=1732263932
def cF:Int:=180609360
def cG:Int:=182684352
def cH:Int:=3198013656
def cI:Int:=581035044
def cL:Int:=100
def cM:Int:=1724291292
def cN:Int:=300
def cS:Int:=185244268
def cV:Int:=37745038
def cW:Int:=69372792
def cX:Int:=93579792
def d0:Int:=10863650
def d1:Int:=558159160
def d4:Int:=109334428
def d5:Int:=1118433794
def d6:Int:=17922396
def d7:Int:=19749264
def d8:Int:=55450134
def d9:Int:=92977802
def db:Int:=1402833778
def dc:Int:=314581382
def dg:Int:=1339339272
def dh:Int:=164377496
def di:Int:=216187448
def dj:Int:=57695904
def dk:Int:=85911276
def dl:Int:=995570652
def dv:Int:=1100656600
def dw:Int:=128395250
def dx:Int:=1401738200
def dy:Int:=141978230
def dz:Int:=17730734
def dA:Int:=230796072
def dB:Int:=36828930
def dC:Int:=3959407020
def dD:Int:=399695287
def dE:Int:=40148137524
def dF:Int:=439716396
def dG:Int:=556920468
def dH:Int:=659900840
def dI:Int:=741178600
def dJ:Int:=7878171160
def dK:Int:=8380122
def dP:Int:=2000
def dQ:Int:=2218374980
def dR:Int:=5431825
def dV:Int:=131980168
def dW:Int:=148235720
def dX:Int:=1575634232
def dY:Int:=220131320
def dZ:Int:=329733036
def e0:Int:=47187507
def e1:Int:=5196791796
def e2:Int:=6655124940
def e3:Int:=713350792
def e4:Int:=791881404
def ee:=-259727628
def ef:Int:=1385656412
def eg:Int:=257946174
def eh:Int:=28255695
def ei:Int:=295430986
def ej:Int:=564294080
def ek:Int:=84767085
def es:Int:=108093724
def et:Int:=113235114
def eu:Int:=208118376
def ev:Int:=2375644212
def ew:Int:=2488643512
def ey:Int:=280739376
def ez:Int:=28847952
def eA:Int:=3097815689
def eB:Int:=3189598981
def eC:Int:=395940504
def eD:Int:=42955638
def eE:Int:=444707160
def eF:Int:=4726902696
def eG:Int:=493132488
def eH:Int:=497785326
def eI:Int:=660393960
def eP:Int:=109911012
def eQ:Int:=1199085861
def eR:Int:=555732804
def eS:Int:=615364185
def eT:Int:=92622134
def f1:Int:=1022757502
def f2:Int:=12570183
def f3:Int:=167447748
def f4:Int:=192592875
def f5:Int:=26596101
def f6:Int:=28214704
def f7:Int:=43454600
def f8:Int:=54922774
def f9:Int:=549555060
def fa:Int:=55243395
def fb:Int:=56429408
def fc:Int:=6928282060
def fd:Int:=82384161
def fe:Int:=967659276
def fm:=-5275438605
def fo:=-939392617
def fp:Int:=120339825
def fq:Int:=124884225
def fr:Int:=147715493
def fs:Int:=4205214600
def ft:Int:=4893552384
def fu:Int:=5172873876
def fv:Int:=669669636
def fw:Int:=914178637
def fG:=-1055087721
def fH:Int:=107534376
def fI:Int:=118495584
def fJ:Int:=162140586
def fK:Int:=164001642
def fL:Int:=164768322
def fM:Int:=1771915940
def fN:Int:=18872519
def fO:Int:=21727300
def fP:Int:=26883594
def fQ:Int:=29623896
def fR:Int:=332700804
def fS:Int:=34686396
def fT:Int:=384660120
def fU:Int:=41094374
def fV:Int:=4156969236
def fW:Int:=43271928
def fX:Int:=46488901
def fY:Int:=46789896
def fZ:Int:=481359300
def g0:Int:=515938265
def g1:Int:=533851297
def g2:Int:=54955506
def g3:Int:=557866812
def g4:Int:=64433457
def g5:Int:=656006568
def g6:Int:=66913562540
def g7:Int:=732860660
def g8:Int:=83175201
def g9:Int:=84644112
def ga:Int:=928200780
def gk:Int:=1467197540
def gl:Int:=1547677044
def gm:Int:=1828357274
def gn:Int:=27375668
def go:Int:=27477753
def gp:Int:=27907958
def gq:Int:=32590950
def gr:Int:=3656714548
def gs:Int:=3708274380
def gu:Int:=533002276
def gv:Int:=62916676
def gw:Int:=81512888
def gx:Int:=821887480
def gy:Int:=95297243
def gI:=-3165263163
def gJ:=-469662497
def gK:Int:=104059188
def gL:Int:=113022780
def gM:Int:=122269332
def gN:Int:=1236091460
def gO:Int:=12443217560
def gP:Int:=1258325528
def gQ:Int:=140369688
def gR:Int:=16760244
def gS:Int:=212967345
def gT:Int:=2161011896
def gU:Int:=244538664
def gV:Int:=256790500
def gW:Int:=27725067
def gX:Int:=283956460
def gY:Int:=30101560
def gZ:Int:=301015600
def h0:Int:=30447392
def h1:Int:=304473920
def h2:Int:=3287507866
def h3:Int:=334895496
def h4:Int:=342505135
def h5:Int:=3448582584
def h6:Int:=35461468
def h7:Int:=376742600
def h8:Int:=3999713289
def h9:Int:=408930212
def ha:Int:=490793641
def hb:Int:=5330022760
def hc:Int:=54667214
def hd:Int:=54751336
def he:Int:=56617557
def hf:Int:=590861972
def hg:Int:=6996792792
def hh:Int:=73657860
def hi:Int:=830922487
def hj:Int:=8732426400
def hk:Int:=8961198
def hl:Int:=9418565
def hm:Int:=96839174
def hn:Int:=968391740
def ho:Int:=9874632
def hD:=-10376739336
def hE:Int:=110900268
def hF:Int:=1153980360
def hG:Int:=1230728370
def hH:Int:=128866914
def hI:Int:=139466703
def hJ:Int:=144588785
def hK:Int:=1493355978
def hL:Int:=157290691
def hM:Int:=1631184128
def hN:Int:=1648665180
def hO:Int:=166350402
def hP:Int:=169288224
def hQ:Int:=1799203560
def hR:Int:=185955604
def hS:Int:=19233006
def hT:Int:=200740687620
def hU:Int:=204465106
def hV:Int:=217273000
def hW:Int:=218668856
def hX:Int:=2198581980
def hY:Int:=240679650
def hZ:Int:=2784602340
def i0:Int:=278933406
def i1:Int:=290517522
def i2:Int:=3221007169
def i3:Int:=324281172
def i4:Int:=328003284
def i5:Int:=3345678127
def i6:Int:=35844792
def i7:Int:=36643033
def i8:Int:=393908558
def i9:Int:=39498528
def ia:Int:=40756444
def ib:Int:=43533192
def ic:Int:=46410039
def ie:Int:=478471258
def ig:Int:=53767188
def ih:Int:=5397610680
def ii:Int:=59247792
def ij:Int:=6617828313
def ik:Int:=7409456880
def il:Int:=746677989
def im:Int:=82127004
def io:Int:=86543856
def ip:Int:=88595797
def iq:Int:=90304680
def ir:Int:=91342176
def iA:=-490793641
def iB:Int:=1063149564
def iC:Int:=106384404
def iD:Int:=1111236056
def iE:Int:=113270416
def iF:Int:=115391808
def iG:Int:=1332553286
def iH:Int:=1389533392
def iI:Int:=1426701584
def iJ:Int:=157046295
def iK:Int:=1661844974
def iL:Int:=169534170
def iM:Int:=171822552
def iN:Int:=187159584
def iO:Int:=1991141304
def iP:Int:=2205942771
def iQ:Int:=220973580
def iR:Int:=226470228
def iS:Int:=24930783336
def iT:Int:=2526486748
def iU:Int:=2678678544
def iV:Int:=282556950
def iW:Int:=290423272
def iX:Int:=322553092
def iY:Int:=3355301382
def iZ:Int:=370488536
def j0:Int:=416236752
def j1:Int:=432374896
def j2:Int:=483829638
def j3:Int:=50280732
def j4:Int:=528132666
def j5:Int:=561478752
def j6:Int:=56511390
def j7:Int:=629162764
def j8:Int:=701416889
def j9:Int:=7465930536
def ja:Int:=75490076
def jb:Int:=770371500
def jc:Int:=8155920640
def jd:Int:=83723874
def je:Int:=840097160
def jf:Int:=8417002668
def jg:Int:=84952812
def jh:Int:=851869380
def ji:Int:=866131966
def jj:Int:=8996017800
def jk:Int:=94148298
def jl:Int:=94375014
def jm:Int:=956942516
def jL:Int:=1052066392
def jM:Int:=1056265332
def jN:Int:=109845548
def jO:Int:=110486790
def jP:Int:=1111465608
def jQ:Int:=111176790
def jR:Int:=1116318320
def jS:Int:=112858816
def jT:Int:=1181723944
def jU:Int:=126014574
def jV:Int:=1333237763
def jW:Int:=138745584
def jX:Int:=165098490
def jY:Int:=1746549732
def jZ:Int:=2045515004
def l0:Int:=2159888520
def l1:Int:=235937535
def l2:Int:=2465662440
def l3:Int:=25140366
def l4:Int:=2805667556
def l5:Int:=3044112832
def l6:Int:=3087400872
def l7:Int:=3333708168
def l8:Int:=35211270
def l9:Int:=3692185110
def la:Int:=385185750
def lb:Int:=3891277251
def lc:Int:=394915503
def ld:Int:=42004858
def lf:Int:=425934690
def lg:Int:=471875070
def lh:Int:=526033196
def li:Int:=53192202
def lj:Int:=54318250
def lk:Int:=5556180280
def ll:Int:=593911053
def lm:Int:=629166760
def ln:Int:=6710602764
def lo:Int:=83256150
def lp:Int:=87066384
def lq:Int:=9485499972
def lr:Int:=98985126
def lM:=-1169512671
def lN:Int:=10376739336
def lO:Int:=1080937240
def lP:Int:=10871814112
def lQ:Int:=1093344280
def lR:Int:=1093433234
def lS:Int:=1098455480
def lT:Int:=111631832
def lU:Int:=1121707068
def lV:Int:=117370900
def lW:Int:=1187822106
def lX:Int:=1215945944
def lY:Int:=1244321756
def lZ:Int:=12758395924
def o0:Int:=138625335
def o1:Int:=13953979
def o2:Int:=14028337780
def o3:Int:=141222447
def o4:Int:=1572906910
def o5:Int:=157291690
def o6:Int:=1575638396
def o7:Int:=1599006828
def o8:Int:=1612765460
def o9:Int:=166512300
def oa:Int:=168019432
def ob:Int:=169905624
def oc:Int:=179223960
def od:Int:=1861261424
def oe:Int:=1887476304
def og:Int:=1887488292
def oh:Int:=1888103842
def oi:Int:=197492640
def oj:Int:=197970252
def ol:Int:=197970351
def om:Int:=222353580
def oo:Int:=232444505
def op:Int:=249768450
def oq:Int:=2579691325
def os:Int:=273336070
def ot:Int:=27807488420
def ou:Int:=2853403168
def ov:Int:=288479520
def ow:Int:=314579384
def ox:Int:=32995042
def oy:Int:=330196980
def oz:Int:=3323689948
def oA:Int:=33896615
def oB:Int:=346414103
def oC:Int:=3481342360
def oD:Int:=366370040
def oE:Int:=37058930
def oF:Int:=389493617
def oG:Int:=4148130810
def oH:Int:=416512345
def oI:Int:=4280104752
def oJ:Int:=429556380
def oK:Int:=432364139
def oL:Int:=44805990
def oM:Int:=47074149
def oN:Int:=471872073
def oO:Int:=49373160
def oP:Int:=4977853260
def oQ:Int:=5114370510
def oR:Int:=5394469964
def oS:Int:=55032830
def oT:Int:=554501340
def oU:Int:=565113900
def oV:Int:=56635208
def oW:Int:=596474188
def oX:Int:=616509243
def oY:Int:=6442014338
def oZ:Int:=666276643
def q0:Int:=6962684720
def q1:Int:=698129474
def q2:Int:=7524756248
def q3:Int:=7539612592
def q4:Int:=817860424
def q5:Int:=824332590
def q6:Int:=8310261112
def q7:Int:=8928292736
def q8:Int:=9159251
def q9:Int:=929778020
def qa:Int:=9663021507
def qL:=-1333237763
def qM:=-13553666
def qN:=-1547814795
def qO:=-1558365768
def qP:=-2597276280
def qQ:=-292020094
def qR:=-515938265
def qS:Int:=1036462842
def qT:Int:=1067702594
def qU:Int:=1079944260
def qV:Int:=110731859
def qW:Int:=11447171552
def qX:Int:=1222214138
def qY:Int:=12349094800
def qZ:Int:=1238920384
def r0:Int:=1248105380
def r1:Int:=128973087
def r2:Int:=1341230800
def r3:Int:=1349842078
def r4:Int:=1378482528
def r5:Int:=14107352
def r6:Int:=141588020
def r7:Int:=142704552
def r8:Int:=1499153682
def r9:Int:=1510188356
def ra:Int:=161276546
def rb:Int:=16198104936
def rc:Int:=16295475
def rd:Int:=163025776
def re:Int:=164866518
def rf:Int:=177191594
def rg:Int:=1791220164
def rh:Int:=1821860381
def ri:Int:=18283572740
def rj:Int:=1846092555
def rk:Int:=197502928
def rl:Int:=2044651060
def rm:Int:=20737333368
def rn:Int:=2104250667
def ro:Int:=2140052376
def rp:Int:=2156630202
def rq:Int:=221163021
def rr:Int:=2214294292
def rs:Int:=226045560
def rt:Int:=2363451348
def ru:Int:=248892663
def rv:Int:=2492767461
def rw:Int:=249858947
def rx:Int:=252029148
def ry:Int:=2557185255
def rz:Int:=2579461740
def rA:Int:=261199152
def rB:Int:=26996841560
def rC:Int:=2700369652
def rD:Int:=277866402
def rE:Int:=2781613788
def rF:Int:=28317604
def rG:Int:=290694463
def rH:Int:=309147042
def rI:Int:=31130218008
def rJ:Int:=3145813820
def rK:Int:=3151276792
def rL:Int:=3161833324
def rM:Int:=328508016
def rN:Int:=332195577
def rO:Int:=333024600
def rP:Int:=338576448
def rQ:Int:=339811248
def rR:Int:=342467395
def rS:Int:=3429514100
def rT:Int:=3598407120
def rU:Int:=374632558
def rV:Int:=3774976584
def rW:Int:=388302855
def rX:Int:=4009918920
def rY:Int:=467131947
def rZ:Int:=4875017896
def t0:Int:=489077328
def t1:Int:=504058296
def t2:Int:=5052973496
def t3:Int:=514566812
def t4:Int:=5315747820
def t5:Int:=532310847
def t6:Int:=5354104934
def t7:Int:=548448668
def t8:Int:=5997345200
def t9:Int:=6221608780
def ta:Int:=6291627640
def tb:Int:=6696696360
def tc:Int:=6761050724
def td:Int:=6912444456
def te:Int:=70422540
def tf:Int:=708766376
def tg:Int:=77735217
def th:Int:=778987234
def ti:Int:=78645845
def tj:Int:=787817116
def tk:Int:=80990524680
def tl:Int:=820485580
def tm:Int:=823841610
def tn:Int:=8344841364
def tp:Int:=886292958
def tq:Int:=9061622296
def tr:Int:=9141786370
def ts:Int:=970269600
def wd:=-11605964931
def wf:=-12391262756
def wg:=-1298638140
def wh:=-132295828
def wi:=-146010047
def wj:=-1878785234
def wk:=-205503081
def wl:=-264591656
def wm:=-27107332
def wn:=-2817974982
def wo:=-981587282
def wp:Int:=100370343810
def wq:Int:=1013963498
def wr:Int:=1017257256
def ws:Int:=1029133624
def wt:Int:=10403876332
def wu:Int:=1040825220
def wv:Int:=10530714376
def ww:Int:=10601818292
def wx:Int:=1064621694
def wy:Int:=10790248995
def wz:Int:=10860045392
def wA:Int:=1092664408
def wB:Int:=10950077416
def wC:Int:=1096897336
def wD:Int:=1099290990
def wE:Int:=110065660
def wF:Int:=11091874900
def wG:Int:=1120766916
def wH:Int:=1128588160
def wI:Int:=11528719944
def wJ:Int:=11661321320
def wK:Int:=1189030964
def wL:Int:=1232831220
def wM:Int:=12391262756
def wN:Int:=1243267480
def wO:Int:=1284313028
def wP:Int:=1288669140
def wQ:Int:=130363800
def wR:Int:=13122823392
def wS:Int:=134417970
def wT:Int:=1344721258
def wU:Int:=13475483744
def wV:Int:=137291658
def wW:Int:=1386902112
def wX:Int:=13895677114
def wY:Int:=1392301170
def wZ:Int:=13953334224
def x0:Int:=14119780008
def x1:Int:=144239760
def x2:Int:=1451781848
def x3:Int:=145258761
def x4:Int:=148119480
def x5:Int:=148452889
def x6:Int:=14933559780
def x7:Int:=150980152
def x8:Int:=15242220532
def x9:Int:=153864048
def xa:Int:=157395712
def xb:Int:=1630592920
def xc:Int:=1663504020
def xd:Int:=1674477480
def xe:Int:=1695341700
def xf:Int:=1699056240
def xg:Int:=17331976552
def xh:Int:=17943025408
def xi:Int:=181231058
def xj:Int:=1828978743
def xk:Int:=1829177440
def xl:Int:=18687000448
def xm:Int:=190241143
def xn:Int:=195355706
def xo:Int:=1963174564
def xp:Int:=19738173432
def xq:Int:=19791239160
def xr:Int:=1998476435
def xs:Int:=20368513288
def xt:Int:=2058267248
def xu:Int:=2112530664
def xv:Int:=2126270828
def xw:Int:=214778190
def xx:Int:=2155537919
def xy:Int:=2193794672
def xz:Int:=22453453836
def xA:Int:=2249116166
def xB:Int:=235573537
def xC:Int:=2363364756
def xD:Int:=241914819
def xE:Int:=2421444520
def xF:Int:=242567400
def xG:Int:=2469818960
def xH:Int:=2488926630
def xI:Int:=2497684500
def xJ:Int:=250199564
def xK:Int:=2657873910
def xL:Int:=26626324272
def xM:Int:=26765425016
def xN:Int:=2698312744
def xO:Int:=2698805340
def xP:Int:=27168008560
def xQ:Int:=2766054136
def xR:Int:=277250670
def xS:Int:=2773768224
def xT:Int:=277491168
def xU:Int:=2789334060
def xV:Int:=279079580
def xW:Int:=2827486216
def xX:Int:=285578820
def xY:Int:=28962189948
def xZ:Int:=293144264
def y0:Int:=2952908218
def y1:Int:=304894175
def y2:Int:=3091762724
def y3:Int:=312026345
def y4:Int:=3124630921
def y5:Int:=317327472
def y6:Int:=3176645447
def y7:Int:=3203107782
def y8:Int:=3239832780
def y9:Int:=3242811720
def ya:Int:=3280032840
def yb:Int:=329536644
def yc:Int:=334834818
def yd:Int:=3432853364
def ye:Int:=344522899
def yf:Int:=3458913112
def yg:Int:=371280312
def yh:Int:=3732965268
def yi:Int:=374319168
def yj:Int:=3746614538
def yk:Int:=3750838371
def yl:Int:=38628275212
def ym:Int:=395940702
def yn:Int:=402864209
def yo:Int:=40495262340
def yp:Int:=415876005
def yq:Int:=421468381
def yr:Int:=424345634
def ys:Int:=424764060
def yt:Int:=429910290
def yu:Int:=4339651956
def yv:Int:=441552343
def yw:Int:=4436749960
def yx:Int:=451435264
def yy:Int:=458262771
def yz:Int:=464403854
def yA:Int:=464889010
def yB:Int:=472512018
def yC:Int:=4961788476
def yD:Int:=511378751
def yE:Int:=51143705100
def yF:Int:=529736938
def yG:Int:=540468620
def yH:Int:=546672140
def yI:Int:=5475638586
def yJ:Int:=5567448864
def yK:Int:=564889788
def yL:Int:=571593888
def yM:Int:=5747637640
def yN:Int:=5847563355
def yO:Int:=585849842
def yP:Int:=592477920
def yQ:Int:=600737638
def yR:Int:=6180457300
def yS:Int:=622160878
def yT:Int:=6286778504
def yU:Int:=6560599404
def yV:Int:=6561423684
def yW:Int:=6643625116
def yX:Int:=6691356254
def yY:Int:=6737741872
def yZ:Int:=6787373972
def z2:Int:=681500630
def z3:Int:=6841710864
def z4:Int:=696245911
def z5:Int:=7008691000
def z6:Int:=7014168890
def z7:Int:=7173307392
def z8:Int:=722038950
def z9:Int:=733598770
def za:Int:=7366365996
def zb:Int:=7384370220
def zc:Int:=740977072
def zd:Int:=820008210
def ze:Int:=8560209504
def zf:Int:=8621456460
def zg:Int:=865438560
def zh:Int:=8661319660
def zi:Int:=8710695444
def zj:Int:=873300866
def zk:Int:=8992237068
def zl:Int:=899601780
def zm:Int:=903327473
def zn:Int:=907630758
def zo:Int:=909667368
def zp:Int:=9275288172
def zq:Int:=9343500224
def zr:Int:=943744146
def zs:Int:=943750140
def zt:Int:=944374272
def zu:Int:=963680868
def zv:Int:=9686967784
def zw:Int:=9707225516
def zx:Int:=981587282
def AF:=-13219087492
def AG:=-14931634860
def AH:=-1771915940
def AI:=-195048627
def AJ:=-206116027
def AK:=-344088728
def AL:=-37885346536
def AM:=-4696624970
def AN:=-4696963085
@[reducible] def c0:List FQ.C:=[p [zT,hs] [1,1],p [Jv,Jw] [1,1],p [Nl,Nm] [1,1],p [NX,NY] [1,1],p [UQ,UR] [1,1]]
@[reducible] def c1:List FQ.C:=[p [Iu,Iv,hs] [1,1,2],p [IE,zM,zN] [1,1,1],p [r,IH,II] [2,1,1],p [IR,IS,zN] [1,1,1],p [Jj,Jk,hs] [1,1,2],p [Jl,Jm,Bs] [1,1,2],p [Jn,Jo,Jp] [2,1,1],p [Jq,Jr,Bs] [1,1,2],p [r,JF,fy] [2,1,1],p [M3,BB,qr] [1,1,1],p [zT,zM,qr] [1,1,1],p [Mh,Mi,qr] [1,1,1],p [zT,zM,zN] [1,1,1],p [MS,MT,MU] [1,1,1],p [U8,U9,qr] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [M5,M6] [1,1],p [qe,J1,fy,Bm] [2,1,1,3],p [Un,Uo] [1,1]]
@[reducible] def c3:List FQ.C:=[p [hq,J2,b,J,gB] [2,1,2,1,3]]
@[reducible] def c4:List FQ.C:=[p [Bj,Bk,l,B7,IX,IY] [-1,1,2,2,1,4],p [A2,M7,b4,d,hs,zE] [1,1,1,4,3,2],p [Bj,Bk,l,Nr,Ns,Nt] [-1,1,2,2,1,4]]
@[reducible] def c5:List FQ.C:=[p [Bn,Bo,r,J3,gB,Bp] [-3,1,1,1,2,1],p [qk,ql,b4,Jh,Ji] [4,4,4,1,4],p [qk,ql,b4,MQ,D5] [4,4,4,1,4],p [gA,fx,b4,W,N2,N3,gB] [1,3,3,3,4,6,5],p [Na,gA,fx,b4,W,Nb,gB] [-4,1,3,3,3,6,5],p [qk,ql,b4,Ne,Nf] [4,4,4,1,4],p [qk,ql,b4,NK,D5] [4,4,4,1,4],p [Ut,qk,ql,b4,Uu] [1,4,4,4,4]]
@[reducible] def c6:List FQ.C:=[p [tx,zD,It,qh,b4,x,Ba,zE] [2,1,2,3,3,1,4,6],p [tx,zD,qh,b4,MI,q] [2,1,3,3,2,1]]
@[reducible] def c7:List FQ.C:=[p [Ir,jq,gc,i,b4,d,W,js,jt] [-1,1,2,43,2,51,1,1,4],p [jq,gc,i,b4,d,W,Uk,js,jt] [1,2,43,2,51,1,1,1,4],p [If,e5,dS,i,gz,b4,d,V,jn] [1,-1,2,6,5,2,14,1,2],p [Ig,e5,dS,i,gz,b4,d,V,jn] [1,-1,2,6,5,2,14,1,2],p [B1,e5,dS,i,gz,b4,d,jn,B2] [1,-1,2,6,5,2,14,2,1],p [jq,gc,i,b4,d,W,Jc,js,jt] [1,2,43,2,51,1,1,1,4],p [JQ,jq,gc,i,b4,d,W,js,jt] [-1,1,2,43,2,51,1,1,4],p [jq,gc,i,b4,d,W,JR,js,jt] [1,2,43,2,51,1,1,1,4],p [Me,e5,dS,i,gz,b4,d,V,lA] [1,-1,2,6,5,2,14,1,2],p [Mf,e5,dS,i,gz,b4,d,V,lA] [1,-1,2,6,5,2,14,1,2],p [jq,gc,i,b4,d,W,MP,js,jt] [1,2,43,2,51,1,1,1,4],p [MY,e5,dS,i,gz,b4,d,V,Ad] [1,-1,2,6,5,2,14,1,2],p [MZ,e5,dS,i,gz,b4,d,V,Ad] [1,-1,2,6,5,2,14,1,2],p [N0,e5,dS,i,b4,d,V,Ad,N1] [1,-6,2,6,2,14,6,12,10],p [jq,gc,i,b4,d,W,NJ,js,jt] [1,2,43,2,51,1,1,1,4],p [U0,e5,dS,i,gz,b4,d,V,DI] [1,-1,2,6,5,2,14,1,2],p [U1,e5,dS,i,gz,b4,d,V,DI] [1,-1,2,6,5,2,14,1,2],p [UV,I5,w,i,jo,b4,d,x,I6] [1,-1,2,6,5,2,14,1,2],p [UW,I5,w,i,jo,b4,d,x,I6] [1,-1,2,6,5,2,14,1,2]]
@[reducible] def c8:List FQ.C:=[p [B1,e5,dS,i,b4,d,V,jn,Ih] [1,-6,2,6,2,14,6,12,10],p [tv,e5,dS,b4,d,V,jn,hs,B4] [1,-6,2,2,8,6,12,6,10],p [tv,e5,dS,i,b4,d,V,jn,Ij] [1,-6,2,6,2,14,6,12,10],p [tv,Im,dS,i,b4,d,B4] [1,6,2,6,2,14,4],p [In,Io,B6,B7,B8,Ip] [1,-6,-6,12,2,10],p [gA,fx,b4,W,qg,Is,gB] [1,3,3,3,4,6,5],p [gA,qh,b4,W,qg,Ix,zG] [1,3,3,3,4,2,8],p [zJ,zK,hq,Iz,l,IA,Bb,zL,IB,b,IC,ID] [60,120,48,105,2,cL,10,1,4,48,55,1],p [tz,zO,tA,fx,Bc,b4,zP,IF] [12,8,4,8,4,12,3,12],p [gA,fx,b4,qg,Bf,Ba,gB] [1,3,3,4,3,6,5],p [zJ,zK,Bg,Bh,b4,IK,Bi,Bb,zL,IL,zR,IM] [316,584,92,292,292,16,80,139,8,32,236,8],p [tz,zO,tA,Bc,b4,IP,zP,zR,IQ] [4,4,1,3,3,2,1,4,1],p [gA,IT,qh,b4,qg,IU,IV] [1,3,3,3,4,2,8],p [tz,zO,tA,Bl,zP,hs,fy,zR] [36,24,12,4,9,28,4,36],p [J8,gA,fx,b4,W,J9,gB] [-4,1,3,3,3,6,5],p [tv,e5,dS,i,b4,d,V,jn,Jy] [-1,-4,8,24,8,56,4,8,20],p [gA,fx,qh,b4,W,qg,zG] [1,2,1,3,3,4,6],p [JG,zJ,zK,Bg,Bh,b4,l,Bi,zL,JH,JI,JJ] [-139,316,584,92,292,292,80,80,8,236,8,32],p [tx,zD,fx,JM,b4,x,JN,zG] [-1,1,3,1,3,5,6,9],p [JX,JY,A0,BB,qr,JZ] [1,1,2,2,2,1],p [M0,B6,M1,B8,A0,M2] [1,-6,6,2,12,10],p [BP,e5,dS,i,b4,d,V,lA,Mg] [1,-6,2,6,2,14,6,12,10],p [Mj,gc,i,A4,Mk,b4,d,Ml] [1,2,4,2,6,2,14,2],p [BP,e5,dS,i,gz,b4,d,B2,lA] [1,-1,2,6,5,2,14,1,2]]
@[reducible] def c9:List FQ.C:=[p [BQ,A6,gc,i,b4,d,c,BR,BS,bh] [1,-6,2,6,2,14,6,12,10,10],p [BQ,A6,gc,A4,b4,d,c,BR,BT,BU] [1,-6,2,6,2,14,6,12,6,16],p [BW,gA,fx,b4,W,MA,gB] [-4,1,3,3,3,6,5],p [MD,A6,ME,gc,b4,d,MF,MG,A9,MH] [-11,28,56,16,16,40,24,72,76,28],p [MJ,e5,MK,dS,b4,d,ML,hs,A9] [-1,-4,-8,8,8,32,4,24,20],p [BW,gA,fx,b4,Bf,D0,gB] [-4,1,3,3,3,6,5],p [Bn,tx,MM,MN,fx,D0,gB,Bp] [-5,-1,-2,-1,1,3,3,1],p [Dt,Nu,Nv,fx,Nw,b4,Nx,Ny,Nz,NA] [-10,25,50,42,15,42,1,5,20,2],p [Dt,tz,NE,tA,Bl,hs,fy,NF] [-9,36,24,12,4,28,4,36],p [I7,I8,I9,i,b4,d,V,lA,BS,bh] [1,-6,2,6,2,14,6,12,10,10],p [I7,I8,I9,A4,b4,d,V,lA,BT,BU] [1,-6,2,6,2,14,6,12,6,16],p [V1,V2,Bo,V3,A0,V4,Bm] [1,-6,-6,2,12,10,10]]
@[reducible] def c10:List FQ.C:=[p [bk,bj,r,j,V,c,bt,lC,Uz,b,J,cd,bh,q,bg] [oS,oE,737920330,ol,i8,f6,ox,zl,ld,oB,1694103795,ha,324798423,490777641,1]]
@[reducible] def c11:List FQ.C:=[p [dd,A,w,r,j,e,f,M,bm,d,l,W,c,h,b,bO] [296905778,1543715436,z9,2059278715,gM,cN,he,gK,gQ,1090564153,1035975889,1241338317,rD,fd,944051921,3],p [dd,A,w,r,j,f,M,d,l,W,c,h,bN,zB,b,bO] [296905778,1543715436,z9,2059278715,gM,he,gK,1090564153,1035975889,1241338317,rD,fd,cN,gQ,944051921,3],p [DR,y,bx,b2,bb,cU,r,e,c,h,b9,fF,g,b,cd,bO] [2876597103,6174861744,2918748700,iR,j0,zb,4093211304,bV,jP,yb,j5,5315718376,t0,ln,3487466864,12],p [DR,y,bx,b2,cU,r,c,h,bN,b3,zB,fF,g,b,cd,bO] [2876597103,6174861744,2918748700,iR,zb,4093211304,jP,yb,bV,j0,j5,5315718376,t0,ln,3487466864,12],p [y,UT,bx,b2,cU,r,e,c,h,b3,fF,g,UZ,b,cd,bO] [6174861744,j5,2918748700,iR,zb,4093211304,bV,jP,yb,j0,5315718376,t0,2315118351,ln,3487466864,12],p [dd,A,w,t,d2,r,j,e,f,M,bm,W,c,h,b,be] [-726126896,739916977,16000,956894516,1088456297,417837077,lo,bA,es,eD,ez,739932977,eH,j6,669653636,2],p [y,b2,cU,r,e,c,h,b3,bB,fF,g,tE,b,o,q,be] [2959603908,di,gr,2315444108,bn,dl,gL,dk,dj,1913885032,gm,lc,dg,iK,2610931672,4],p [w,b2,r,e,c,h,b3,bB,qm,g,qn,b,o,J,q,be] [jm,i3,5475774638,ch,hK,iL,hH,io,oY,2742535911,1018130330,jL,rv,6353290894,1913789032,6],p [cs,gi,b2,r,j,e,V,c,h,zW,b3,bB,jw,b,b0,be] [yZ,5570535580,di,4926439780,o9,bn,oY,dl,gL,2785299790,dk,dj,lc,dg,gr,4],p [y,b2,r,e,c,h,b3,bB,qm,g,qn,b,o,qo,e7,be] [6787309972,j1,16640189532,800,iO,rs,iM,iF,4353761188,gr,298609291,iU,oz,6787437972,3827770064,8],p [y,b2,cU,e,c,h,b3,bB,en,tE,zX,b,J,b0,q,be] [644159800,di,gr,bn,dl,gL,dk,dj,o9,lc,1913885032,dg,6143214172,oz,4926375780,4],p [w,b2,r,e,c,h,b3,bB,qm,qn,en,b,J,b0,q,be] [ie,fJ,2737887319,cN,il,ek,g4,fW,i2,509065165,fq,lh,y6,rv,956894516,3],p [y,b2,e,V,c,h,fz,b3,bB,Bt,jw,b,J,cd,q,be] [644159800,di,bn,gr,dl,gL,2246909632,dk,dj,o9,lc,dg,6143214172,5570599580,4926375780,4],p [y,b2,cU,e,c,h,b3,bB,tG,tE,b,J,cd,bh,q,be] [644159800,di,gr,bn,dl,gL,dk,dj,o9,lc,dg,6143214172,1913885032,1409804916,4926375780,4],p [b2,r,e,c,h,b3,bB,qm,qn,tG,b,J,cd,bh,q,be] [es,1506277374,bA,eH,j6,eD,ez,gm,259631567,lo,fv,3393686986,jm,704902458,956910516,2],p [dd,A,w,t,r,j,e,f,M,bm,d,c,h,b,ba,bK] [-389821557,311080439,8000,727678200,448954134,fU,i5,hS,i7,ic,432701492,ip,go,554585745,311088439,1],p [dd,A,w,t,r,j,f,M,d,c,h,e8,lx,b,ba,bK] [-389821557,311080439,8000,727678200,448954134,fU,hS,i7,432701492,ip,go,i5,ic,554585745,311088439,1],p [Bz,y,w,bj,cT,cU,r,e,c,h,bY,fF,g,b,cd,bK] [960025521,5399388312,160918864,cC,cw,2649562376,4706529336,cv,bR,eP,cx,268163688,dh,2057456116,l0,4],p [Bz,y,w,bj,cU,r,c,h,e8,bo,lx,fF,g,b,cd,bK] [960025521,5399388312,160918864,cC,2649562376,4706529336,bR,eP,cv,cw,cx,268163688,dh,2057456116,l0,4],p [y,JS,w,bj,cU,r,e,c,h,bo,fF,g,JT,b,cd,bK] [5399388312,cx,160918864,cC,2649562376,4706529336,cv,bR,eP,cw,268163688,dh,774385365,2057456116,l0,4],p [dd,A,y,w,t,e,f,M,bm,d,c,h,cP,b,ba,b8] [-524869658,oN,89697970,44872985,1033861896,fK,fQ,fP,g8,1994553105,hI,e0,jg,2059377682,516745058,3],p [dd,w,r,e,f,M,bm,d,c,h,g,b,o,D2,ba,b8] [164371606,oF,254922662,fK,fQ,fP,g8,271869725,hI,e0,oN,1714757050,386919261,778939234,2112176997,3],p [dd,y,A2,t,e,f,M,bm,d,c,h,g,b,o,q,b8] [-204871876,44856985,dc,oF,hc,ho,hk,gW,395142638,fX,bT,hL,j8,r1,269708397,1],p [dd,A,y,w,t,j,f,M,d,c,h,bU,Ab,b,ba,b8] [-524869658,oN,89697970,44872985,1033861896,jg,fQ,fP,1994553105,hI,e0,fK,g8,2059377682,516745058,3]]
@[reducible] def c12:List FQ.C:=[p [D4,y,D,bS,cU,j,e,W,c,h,bz,fF,b,cd,q,b8] [499203123,1437753468,i9,i6,gP,iE,hW,161122512,hR,gv,hE,138526428,l4,1419448040,r4,4],p [D4,y,D,cU,j,W,c,h,bU,I,Ab,fF,b,cd,q,b8] [499203123,1437753468,i9,gP,iE,161122512,hR,gv,hW,i6,hE,138526428,l4,1419448040,r4,4],p [y,eW,w,D,cU,j,e,d,c,h,I,MR,b,b0,q,b8] [4313260404,fR,1557974468,fI,5332951052,rQ,g5,5400739304,g3,188750028,fH,1164908565,6859028200,rV,4135447584,12],p [eW,D,cU,r,e,c,h,I,fB,en,D6,b,J,b0,jF,b8] [gW,ho,16000,344620632,hc,fX,bT,hk,704058999,rF,78939036,j8,428701581,eg,oF,1],p [y,iv,eW,w,D,e,d,c,h,I,en,gh,b,b0,q,b8] [1437753468,2666475526,hE,1408149998,i9,hW,5355547136,hR,gv,i6,iE,rW,1397517558,1031784696,r4,4],p [eW,D,cU,r,j,e,c,h,I,fB,D6,b,J,b0,jF,b8] [gW,ho,16000,344620632,rF,hc,fX,bT,hk,704058999,78939036,j8,428701581,dc,oF,1],p [cs,gi,eW,i,D,j,e,c,h,I,fB,fF,gh,b,b0,b8] [-1580570552,1557910468,hE,179427940,i9,iE,hW,hR,gv,i6,gP,1557974468,73721473,l4,gP,4],p [y,iv,eW,w,D,j,e,d,c,h,I,gh,b,zE,b0,b8] [2816235996,3355716790,hE,2097391262,i9,iE,hW,9490994720,hR,gv,i6,rW,708276294,r4,gP,4],p [y,BN,iv,eW,D,r,j,e,c,h,I,gh,b,b0,q,b8] [1714806324,2816299996,gP,hE,i9,3093352852,iE,hW,hR,gv,i6,rW,l4,gP,1101429672,4],p [y,eW,D,e,c,h,fz,I,fB,Bt,gh,b,J,cd,q,b8] [179427940,hE,i9,hW,hR,gv,526189772,i6,gP,iE,73721473,l4,1535378384,1557974468,r4,4],p [dd,A,w,t,d2,r,j,e,f,M,bm,W,c,h,b,b6] [-389573183,358964839,8000,511354751,503188807,192482816,80638273,cL,48419587,15050780,15223696,358972839,266501138,gp,433057983,1],p [y,w,D,cU,e,c,h,I,bB,g,Ag,b,o,J,q,b6] [998892138,f1,i1,6195631378,ch,o7,f3,iq,ir,2586436938,471138885,o6,2102607300,t6,7242158244,6],p [w,D,r,e,c,h,I,bB,qA,g,qB,b,o,J,Ng,b6] [jZ,cI,10393478480,bV,cH,h3,cF,cG,16482100764,fu,xx,rK,fs,12705994144,4090838008,12],p [D,cU,r,e,c,h,I,bB,qA,g,qB,b,o,J,jF,b6] [cy,64000,4828105496,bn,cu,lT,cA,cB,5494033588,cM,1059415807,cD,dx,q0,jZ,4],p [y,iv,w,D,b4,e,d,c,h,I,bB,g,eY,o,q,b6] [840356477,eA,1373524397,hm,507392431,bA,2853111705,gu,cl,gY,h0,862145646,iJ,700869100,1906660317,2],p [y,D,cU,e,c,h,I,bB,en,Ag,zX,b,J,b0,q,b6] [332964046,hm,cM,bA,gu,cl,gY,h0,ra,iJ,f1,ji,3148378314,dx,2414052748,2],p [D,cU,r,e,c,h,I,bB,qA,en,qB,b,J,b0,jF,b6] [cy,64000,4828105496,bn,cu,lT,cA,cB,5494033588,iX,1059415807,cD,q0,2803476400,jZ,4],p [y,iv,w,D,b4,e,d,c,h,I,bB,en,eY,b0,q,b6] [840356477,eA,1373524397,hm,507392431,bA,2853111705,gu,cl,gY,h0,ra,iJ,dx,1906660317,2],p [y,Dq,D,e,V,c,h,fz,I,bB,eY,b,J,cd,q,b6] [332964046,ra,hm,bA,cM,gu,cl,f1,gY,h0,iJ,ji,3148378314,2747048794,2414052748,2],p [D,cU,r,e,c,h,I,bB,qA,tG,b,J,cd,bh,q,b6] [48419587,548053056,147610567,cL,266501138,gp,15050780,15223696,314092590,80638273,433065983,1740671180,yD,189490349,1059415807,1],p [cs,gi,D,r,j,e,V,c,h,zW,I,bB,eY,b,b0,b6] [oC,2747016794,hm,2414084748,ra,bA,eA,gu,cl,1373524397,gY,h0,iJ,ji,cM,2],p [cs,gi,D,r,j,e,c,h,I,bB,fF,eY,b,qo,b0,b6] [-288463936,2747016794,hm,1391327246,ra,bA,gu,cl,gY,h0,f1,iJ,ji,cM,cM,2],p [A,y,w,i,e,f,M,bm,d,c,h,cP,NI,b,cd,bd] [328951469,107685964,33520483,13000,cq,co,cr,cp,343382634,cm,d0,228942143,201566475,679830309,40660998,1],p [dd,A,y,w,e,f,M,bm,l,W,c,h,en,b,ba,bd] [qM,136929653,94145298,oM,cq,co,cr,cp,13000,33179656,cm,d0,gn,oZ,205562482,1]]
@[reducible] def c13:List FQ.C:=[p [dd,y,w,i,e,f,M,bm,d,l,c,h,g,o,Dy,bd] [-679830309,436637433,e3,990061151,cq,co,cr,cp,3723800552,1008781778,cm,d0,fr,fp,1998829929,1],p [dd,A,Dz,r,j,e,f,M,bm,W,c,h,b,D2,ba,bd] [33520483,278150600,o3,3000,gn,cq,co,cr,cp,260870214,cm,d0,e3,141206447,158486833,1],p [dd,A,y,A2,t,e,f,M,bm,c,h,g,b,o,q,bd] [-215403928,132636859,282438894,458225113,282444894,dw,dB,dz,dK,dy,fO,162794127,iI,108042791,175754219,2],p [y,w,i,br,cU,e,d,c,h,bs,bB,g,DA,b,o,bd] [jY,188296596,52000,hh,1370020540,gV,274583316,gX,f7,h6,gR,hf,hJ,2665106572,fZ,4],p [w,i,br,e,d,x,c,h,bs,bB,qC,fB,g,o,Dy,bd] [ou,5706794336,hh,gV,14895202208,2288577380,gX,f7,h6,gR,864192993,4035127112,hf,fZ,7995319716,4],p [Dz,br,r,e,c,h,bs,bB,qC,fB,g,b,o,J,NL,bd] [yK,hh,12000,gV,gX,f7,h6,gR,150842201,jY,hf,ou,fZ,2225204800,564825788,4],p [Ai,br,r,e,c,h,bs,bB,qC,g,b,o,J,q,jF,bd] [436653433,co,3000,cq,cm,d0,cr,cp,73016162,fr,e3,fp,556301200,436637433,o3,1],p [y,iv,Ai,w,br,e,d,c,h,bs,bB,g,fD,b,o,bd] [jY,2054952810,52000,873280866,hh,gV,3014468396,gX,f7,h6,gR,hf,144575785,1980122302,fZ,4],p [y,w,i,br,cU,e,d,c,h,bs,bB,en,DA,b,b0,bd] [jY,188296596,52000,hh,1370020540,gV,274583316,gX,f7,h6,gR,109502672,hJ,2665106572,962718600,4],p [y,w,i,br,e,c,h,bs,bB,qC,fB,en,b,J,b0,bd] [188264596,jk,26000,dB,dw,dy,fO,dz,dK,98958175,685010270,hd,iG,547718612,fZ,2],p [y,NM,i,br,e,V,c,h,bs,bB,fB,b,J,cd,bh,bd] [292048648,gn,13000,co,cq,150842201,cm,d0,cr,cp,hJ,e3,264239552,292064648,3366338,1],p [br,r,e,c,h,bs,bB,fB,tG,b,qo,J,bh,q,e7,bd] [co,3000,cq,cm,d0,cr,cp,hJ,gn,e3,292064648,264236552,hY,292048648,o3,1],p [cs,gi,br,r,j,e,V,c,h,zW,bs,bB,fD,b,b0,bd] [2225204800,jY,hh,12000,109502672,gV,2055030810,gX,f7,873306866,h6,gR,hJ,ou,jT,4],p [cs,gi,i,br,j,e,c,h,bs,bB,fF,fD,b,qo,b0,bd] [-651176508,jY,564877788,hh,109502672,gV,gX,f7,h6,gR,yK,hJ,ou,jT,jT,4],p [DL,A,tW,cj,d2,r,j,e,f,M,W,V,c,h,b,bg] [-981555282,712532513,16000,981539282,1086687047,389169613,ym,wE,74117860,65990084,712548513,tj,fb,84009716,692812206,2],p [DL,A,tW,cj,d2,r,e,f,W,V,c,h,ec,tX,b,bg] [-981555282,712532513,16000,981539282,1086687047,389169613,wE,74117860,712548513,tj,fb,84009716,ym,65990084,692812206,2],p [lH,tW,bk,bj,r,j,V,c,bt,lC,bl,b,J,q,bI,bg] [iA,xo,eI,eE,10818218524,ev,eF,rP,eC,lZ,ih,xy,12476547284,3926157128,ft,12],p [lH,cs,gi,bk,bj,r,j,bm,V,c,h,Uv,bt,b,b0,bg] [449800890,3388207590,2780758842,wE,74117860,2457427942,ym,eB,tj,fb,84009716,1390395421,65990084,692828206,hQ,2],p [lH,y,bk,bj,r,j,V,c,bt,lC,bl,b,Uw,Ux,bI,bg] [712532513,6776351180,440262640,296471440,16606062948,1583762808,3151268464,225717632,263960336,4346684188,rT,2771312824,3926349128,6776479180,3262368256,8],p [lH,tW,bk,bj,r,j,V,c,DS,bt,lC,b,J,b0,q,bg] [iA,xo,eI,eE,10818218524,ev,eF,rP,t1,eC,lZ,xy,12476547284,10795221360,3926157128,12],p [lH,y,bx,bk,DT,r,V,c,ec,bw,tX,bl,b,cd,bh,bg] [224900445,1390379421,303724374,oS,zl,1228697971,i8,f6,ol,oE,ox,ld,oB,ha,21074049,1],p [y,UA,bx,bk,DT,r,j,V,c,bw,bl,UB,b,cd,bh,bg] [1390379421,ox,303724374,oS,zl,1228697971,ol,i8,f6,oE,ld,224900445,oB,ha,21074049,1]]
@[reducible] def c14:List FQ.C:=[p [ce,em,A,i,cQ,t,b2,e,l,x,c,b3,ci,d3,b,bu,bO] [-467919951,34544552,308819582,846167770,136435662,843632635,cV,bA,376166140,259744255,cS,cW,cX,20378222,d5,2260792849,2],p [ce,A,i,cQ,t,b2,e,l,x,c,b3,ci,d3,eM,b,bu,bO] [-1541938061,304656810,3367572558,tm,2530897905,et,ch,92161860,226519933,eR,eu,ey,61134666,34544552,iY,7611447795,6],p [ce,A,y,bx,b2,j,e,W,x,c,b3,ci,eM,b,N,gF,bO] [-1529306693,1022250945,2463991461,422768448,he,gM,cN,621177783,2079833905,rD,gK,gQ,cz,1677650691,3436558725,3848479530,3],p [ce,bZ,t,b2,e,d,l,x,c,b3,ci,g,jy,b,o,b5,bO] [gJ,409409682,2296061396,cV,bA,755387186,1909729676,1404224707,cS,cW,cX,eS,cz,d5,g1,lR,2],p [ce,i,t,b2,cR,e,d,l,x,c,b3,ci,g,b,o,N,bO] [gJ,lR,3114880760,cV,cz,bA,3486459148,132272890,3458806486,cS,cW,cX,eS,d5,g1,274613870,2],p [ce,A,i,t,b2,ea,j,e,W,x,c,b3,ci,b,N,bu,bO] [gJ,hG,544205494,140922816,cV,cz,gw,bA,hG,1166349172,cS,cW,cX,d5,tm,777046984,2],p [ce,A,i,bZ,t,b2,cg,e,x,c,b3,ci,g,b,o,bu,bO] [gJ,269579825,lR,411920805,827457491,cV,cz,bA,1440963042,cS,cW,cX,345784360,d5,264271472,1463581659,2],p [ce,A,i,t,b2,cJ,j,e,W,x,c,b3,ci,b,N,bu,bO] [wn,4089003780,yU,2493220116,iR,cz,t0,bV,793637340,5899639552,jP,j0,j5,ln,lS,9605331564,12],p [ce,i,t,b2,dU,e,d,l,x,c,b3,ci,g,b,o,N,bO] [-5635949964,13121198808,26394014320,452940456,cz,2400,26459133056,8178007560,25028845632,2222931216,832473504,1122957504,zb,13421205528,6406215564,lS,24],p [ce,A,t,b2,r,j,e,l,W,x,c,b3,ci,cK,b,b5,bO] [gJ,725784133,917969800,cV,279636116,gw,bA,2152627457,220839896,751917244,cS,cW,cX,cz,d5,tm,2],p [ce,y,t,b2,dp,e,d,l,x,c,b3,ci,g,b,o,N,bO] [gJ,lR,2016425280,cV,cz,bA,1838775928,z2,2904556500,cS,cW,cX,eS,d5,g1,274613870,2],p [ce,y,t,b2,cg,e,d,l,x,c,b3,ci,g,cK,b,o,bO] [-939324994,1637638728,4032850560,ja,cz,bn,3128324116,1912229000,5122578325,iZ,jW,iN,hG,cz,2236867588,qT,4],p [ce,y,t,b2,cJ,e,d,l,x,c,b3,ci,g,b,o,N,bO] [wn,yU,12098551680,iR,cz,bV,11032655568,4089003780,17976566740,jP,j0,j5,l9,ln,y7,lS,12],p [ce,y,bZ,t,b2,e,d,l,x,c,b3,ci,g,jC,b,o,bO] [gJ,lR,411920805,2291039150,cV,bA,2388003668,269579825,2492635695,cS,cW,cX,eS,cz,d5,g1,2],p [ce,t,b2,eO,e,d,l,x,c,b3,ci,g,bG,b,o,b5,bO] [-9393249940,37733034280,754900760,ye,4000,2825453260,46382787160,35399830955,3704885360,1387455840,1871595840,12307283700,204704841,22368675880,10677025940,19821616270,40],p [ce,i,t,b2,dp,e,d,l,x,c,b3,ci,g,b,o,N,bO] [gJ,lR,2016425280,cV,cz,bA,1838775928,z2,1811123266,cS,cW,cX,eS,d5,g1,274613870,2],p [ce,i,t,b2,cg,e,d,l,x,c,b3,ci,g,bG,b,o,bO] [-5166287467,11203923964,24377589040,415195418,219691096,2200,23796515518,7496506930,24453484781,2037686948,763100712,1029377712,6769006035,fd,12302771734,5872364267,22],p [ce,i,t,b2,cJ,e,d,l,x,c,b3,ci,g,b,o,N,bO] [wn,yU,12098551680,iR,cz,bV,11032655568,4089003780,11415967336,jP,j0,j5,l9,ln,y7,lS,12],p [ce,t,b2,eX,e,l,c,b3,ci,g,bG,b,o,b5,J,bu,bO] [-9393249940,9223661305,754900760,ye,4000,53273245140,3704885360,1387455840,1871595840,12307283700,204704841,22368675880,10677025940,19821616270,47302834710,14728457015,40],p [ce,i,t,b2,eo,e,d,l,x,c,b3,ci,g,bG,b,o,bO] [-5166287467,11203923964,24377589040,415195418,219691096,2200,23796515518,7496506930,24453484781,2037686948,763100712,1029377712,6769006035,fd,12302771734,5872364267,22],p [ce,t,b2,ep,e,l,c,b3,ci,g,bG,b,o,b5,J,bu,bO] [-58707812125,52910693295,4718129750,ye,25000,331235167630,23155533500,8671599000,11697474000,76920523125,1365535981,139804224250,66731412125,123023794440,305117096660,89899588225,250],p [ce,t,b2,er,e,l,x,c,b3,ci,g,bG,b,o,b5,J,bO] [-122112249220,311377538160,9813709880,ye,52000,685661728840,196637784680,48163509680,18036925920,24330745920,159994688100,3005685832,290792786440,138801337220,254235782520,231996968840,520],p [ce,tT,cs,gi,b2,r,j,e,c,lF,b3,ci,eM,bG,b,b0,bO] [-6954694615,30517107720,49312617990,13422671755,566175570,17422631700,1222693320,3000,2778664020,71256724890,1040591880,1403696880,18048568,384847953,16776506910,18460925550,30],p [ce,t,b2,eO,e,l,x,c,b3,ci,g,bE,b,o,b5,J,bO] [-2348312485,8750909100,188725190,69071988,1000,12960395730,7399965115,926221340,346863960,467898960,3076820925,68234947,5592168970,2669256485,5467166170,317160890,10]]
@[reducible] def c15:List FQ.C:=[p [ce,i,t,b2,cg,e,d,l,x,c,b3,ci,g,bE,b,o,bO] [AM,10934332340,22910391500,377450380,192229709,dP,23880036680,6815006300,22642361515,1852442680,693727920,935797920,6153641850,fd,11184337940,5338512970,20],p [ce,b2,eX,e,l,c,b3,ci,g,bE,b,o,b5,J,ba,bu,bO] [-2348312485,188725190,69071988,1000,11609451745,926221340,346863960,467898960,3076820925,68234947,5592168970,2669256485,5467166170,16437539330,2732383745,5988029580,10],p [ce,i,b2,ea,e,l,c,b3,ci,g,b,o,N,J,ba,bu,bO] [gJ,544205494,cV,cz,bA,1025426356,cS,cW,cX,eS,d5,g1,tm,2743302372,205302014,917969800,2],p [ce,i,b2,cg,e,l,c,b3,ci,g,bE,b,o,J,ba,bu,bO] [AM,10934332340,377450380,192229709,dP,6546976315,1852442680,693727920,935797920,6153641850,fd,11184337940,5338512970,21940746320,268029985,22910391500,20],p [ce,i,b2,cJ,e,l,c,b3,ci,g,b,o,N,J,ba,bu,bO] [wn,yU,iR,cz,bV,3406419436,jP,j0,j5,l9,ln,y7,lS,13164447792,682584344,12098551680,12],p [ce,i,b2,eo,e,l,c,b3,ci,g,bE,b,o,J,ba,bu,bO] [AM,10934332340,377450380,192229709,dP,6546976315,1852442680,693727920,935797920,6153641850,fd,11184337940,5338512970,21940746320,268029985,22910391500,20],p [ce,b2,ep,e,l,c,b3,ci,g,bE,b,o,b5,J,ba,bu,bO] [-44617937215,3585778610,207215964,19000,222997102735,17598205460,6590415240,8890080240,58459597575,1365535981,106251210430,50715873215,103876157230,312313247270,49497771575,109628242740,190],p [ce,t,b2,er,e,l,x,c,b3,ci,g,bE,b,o,b5,J,bO] [-23483124850,59880295800,1887251900,51803991,10000,143418354900,32901818290,9262213400,3468639600,4678989600,30768209250,751421458,55921689700,26692564850,54671661700,44614801700,cL],p [ce,tT,cs,gi,b2,r,j,e,c,lF,b3,ci,bE,b,b0,jF,bO] [gJ,1922297090,h2,891836689,cV,1197605916,gw,bA,cS,4894836870,cW,cX,cz,d5,hG,368742060,2],p [ce,em,A,i,t,b2,l,c,bN,b3,zB,lG,tZ,b,ba,bu,bO] [-955438969,134200989,1907227221,5309941502,369063827,et,228270416,eR,ch,eu,ey,134200989,10189111,iY,676938835,5985885343,6],p [em,A,i,t,b2,e,l,x,c,b3,DO,DP,d3,lG,b,bu,bO] [34544552,513473075,846167770,707196973,cV,bA,444383971,327962086,cS,cW,cX,467919951,20378222,136435662,d5,2124357187,2],p [A,y,i,t,b2,j,e,c,b3,DO,DP,eM,lG,b,ba,bu,bO] [rj,559058134,5192766398,209256978,et,gU,ch,eR,eu,ey,1134373621,f8,tm,iY,198409335,5840018862,6],p [Ia,w,b1,bx,bb,r,j,f,h,bN,b9,fk,du,b,cd,q,bc] [fY,156341932,667594994,350791211,fN,494124124,ia,cL,cz,1175751726,fS,771706117,eT,402874965,264572974,1182161806,1],p [wc,w,i,bx,bb,r,j,f,h,b9,bX,Vp,du,b,iz,q,bc] [2953419602,gk,301548328,l9,et,4420105758,gU,ch,fL,eu,ey,x5,eR,oh,2205963048,133981270,6],p [qK,w,b1,bx,f,M,h,bN,b9,bX,g,fk,du,b,bh,q,bc] [x5,gk,wu,y0,ch,et,fL,8112802252,eu,ey,gU,5159382650,eR,oh,xJ,4128226092,6],p [bv,w,d2,r,j,f,c,h,eU,dL,g,AW,fg,AX,qb,b,bc] [2761695852,1170291762,l6,659135721,17261604,ch,eR,fL,1996866719,75115059,227277060,eu,296905778,et,ey,2185009620,6],p [qK,bv,Ii,w,jo,b4,j,f,M,d,c,h,b9,bX,b0,q,bc] [1149563101,2761695852,7161603074,3469417964,6006661272,114116582,gU,ch,et,4015148258,eR,fL,eu,ey,l9,l6,6],p [fh,bv,qe,Ik,i,bb,j,f,bm,c,h,hp,b,b0,q,Il,bc] [AI,920565284,5638492036,2697925910,h2,cV,gw,bA,cW,cS,f8,cX,d5,hG,ws,gk,2],p [fh,bv,B5,w,bb,r,f,bm,c,h,cP,hp,b,J,b0,q,bc] [x5,2761695852,5159382650,gk,et,4118557430,ch,eu,eR,fL,gU,ey,oh,3993733438,l9,l6,6],p [A,cQ,t,b2,e,d,l,x,c,bD,b3,B,d3,Jd,b,Je,be] [701151344,oU,10351533220,di,bn,15883109056,695107604,6047262884,dl,1388114459,dk,dj,gL,xX,dg,1656281388,4],p [em,A,Jf,t,d2,b2,e,eK,d,l,c,b3,B,dL,d3,b,be] [214184115,2765491352,4834637664,10970280312,2137229836,648562344,bV,838605240,7109421412,1686457069,2986711956,257733828,173087712,1026544427,fq,4018017816,12],p [em,A,y,t,b2,e,eK,d,l,x,c,bD,b3,B,Jg,b,be] [j6,hi,923712396,1635079196,es,bA,j6,2462028776,771389227,660957679,eH,34930936,eD,ez,lo,fv,2],p [A,y,t,b2,e,d,l,c,bD,b3,B,d3,eM,lG,b,bu,be] [1620216899,1128112107,2495075024,di,bn,2571321981,906269849,dl,498079412,dk,dj,41628075,23798235,oU,dg,2214160808,4],p [A,y,b2,j,e,d,W,c,bD,b3,B,eM,b,N,gF,q,be] [1263243374,1093246566,es,lo,bA,226046328,q1,eH,632072035,eD,ez,18837130,fv,1804613366,2087170316,334592200,2]]
@[reducible] def c16:List FQ.C:=[p [y,bZ,t,b2,e,d,l,c,bD,b3,B,g,jy,b,o,b5,be] [474561630,253870617,10101395630,j1,800,4842149346,5814585347,iO,q4,iM,iF,gr,gL,iU,oz,1637969034,8],p [y,t,b2,cR,e,d,l,x,c,bD,b3,B,g,b,o,N,be] [j4,2652284216,es,eh,bA,1873900212,q1,1807933842,eH,hU,eD,ez,fw,fv,hi,iV,2],p [A,t,b2,dp,ea,j,e,d,l,W,c,bD,b3,B,b,N,be] [14718058560,4657910840,lO,18490617,264066333,832561500,dP,4815068940,3195701840,11152544380,oP,rl,oJ,ov,tb,8106896160,20],p [i,bZ,t,b2,cg,e,d,l,x,c,bD,b3,B,g,b,o,be] [j4,423835425,1804613366,es,eh,bA,743672412,839407949,432130326,eH,hU,eD,ez,fw,fv,hi,2],p [A,i,t,b2,cJ,j,e,d,W,x,c,bD,b3,B,b,N,be] [iT,jM,l5,di,hl,o9,bn,5410090520,1396258948,1883777000,dl,h9,dk,dj,dg,h7,4],p [A,i,t,b2,dU,j,e,d,W,x,c,bD,b3,B,b,N,be] [t2,xu,z3,j1,hl,rO,800,12327151440,2792517896,4521039200,iO,q4,iM,iF,iU,h7,8],p [t,b2,eO,e,l,x,c,bD,b3,B,g,cK,b,o,b5,bu,be] [19180065140,lO,rq,dP,17543948060,2692507935,oP,rl,oJ,ov,tr,61393929,tb,8309224870,4053448080,2431262700,20],p [i,t,b2,cR,e,l,x,c,bD,b3,B,g,b,o,N,bu,be] [j4,1715334110,es,eh,bA,q1,342851070,eH,hU,eD,ez,fw,fv,hi,iV,936950106,2],p [A,t,b2,dp,ea,j,e,l,W,c,bD,b3,B,b,N,cn,be] [12310524090,4657910840,lO,18490617,264066333,832561500,dP,5603236310,6337475440,oP,rl,oJ,ov,tb,8106896160,2407534470,20],p [A,i,t,b2,cg,e,l,c,bD,b3,B,g,cK,b,o,cn,be] [103998438,491151432,l5,di,eh,bn,2987602210,dl,h9,dk,dj,1724358836,eh,dg,1557846536,868361085,4],p [i,t,b2,cJ,e,d,l,c,bD,b3,B,g,b,o,N,cn,be] [jM,l5,di,hl,bn,357117024,iT,dl,h9,dk,dj,gm,dg,iK,h7,642709748,4],p [i,t,b2,dU,e,d,l,c,bD,b3,B,g,b,o,N,cn,be] [xu,z3,j1,hl,800,2221204448,t2,iO,q4,iM,iF,gr,iU,oz,h7,531934296,8],p [A,t,b2,eX,e,l,c,bD,b3,B,g,cK,b,o,b5,cn,be] [4203627930,12764807000,lO,rq,dP,17763580550,oP,rl,oJ,ov,4938158440,61393929,tb,4105596940,4053448080,3942382695,20],p [i,t,b2,dp,ea,e,l,c,bD,b3,B,g,b,o,N,cn,be] [12310524090,36265825280,2702343100,661752747,44639628,5000,32473876910,12444633150,5111627650,1073890950,721198800,22854465925,16741740900,20773062175,7956716310,12174098220,50],p [A,i,t,b2,eo,e,l,c,bD,b3,B,g,cK,b,o,cn,be] [103998438,491151432,l5,di,eh,bn,2987602210,dl,h9,dk,dj,1724358836,eh,dg,1557846536,868361085,4],p [A,t,b2,ep,e,l,c,bD,b3,B,g,cK,b,o,b5,cn,be] [31746841965,78547985080,7026092060,rq,13000,108828382945,32356046190,13290231890,2792116470,1875116880,27674769440,509642049,43528526340,22263119690,24135782310,23966764860,130],p [i,t,b2,cR,e,d,l,x,c,bD,b3,B,g,b,o,N,be] [j4,2652284216,es,eh,bA,1873900212,q1,1279801176,eH,hU,eD,ez,fw,fv,hi,iV,2],p [A,t,b2,er,e,l,c,bD,b3,B,g,cK,b,o,b5,cn,be] [58850791020,178707298000,15133121360,rq,28000,239843606860,69689945640,28625114840,6013789320,4038713280,69134218160,1301841048,93753749040,57478357160,47901752280,57404987940,280],p [A,t,d2,b2,r,j,e,W,c,bD,b3,B,cK,b,zV,q,be] [1305014877,391828616,523342397,es,361309687,lo,bA,1305014877,eH,hU,eD,ez,eh,fv,847670850,423803425,2],p [y,bZ,t,b2,e,d,l,c,bD,b3,B,g,jC,b,o,ba,be] [j4,423835425,1804613366,es,bA,743672412,528164666,eH,hU,eD,ez,fw,eh,fv,hi,311243283,2],p [t,b2,eO,e,d,l,x,c,bD,b3,B,g,bG,b,o,b5,be] [45678412840,2161874480,503719971,4000,13408686540,35087896120,15466025235,9955706520,4089302120,859112760,576959040,ri,61393929,13393392720,16618449740,9948714030,40],p [y,t,b2,dp,e,d,l,x,c,bD,b3,B,g,b,o,N,be] [j4,1522056416,es,eh,bA,178558512,1263243374,112592142,eH,hU,eD,ez,fw,fv,hi,iV,2],p [A,y,t,b2,cg,j,e,W,x,c,bD,b3,B,bG,b,bu,be] [wX,yC,2288707071,wK,rs,915817650,2200,7679424214,2234340396,yI,xA,yB,y5,ek,za,16714369105,22],p [A,y,t,b2,cJ,j,e,d,W,x,c,bD,b3,B,b,N,be] [iT,jM,l5,di,hl,o9,bn,5410090520,1396258948,2940042332,dl,h9,dk,dj,dg,h7,4]]
@[reducible] def c17:List FQ.C:=[p [A,y,t,b2,dU,j,e,W,x,c,bD,b3,B,b,N,bu,be] [t2,xu,678135144,j1,hl,rO,800,2792517896,469994144,iO,q4,iM,iF,iU,h7,6163575720,8],p [A,t,b2,eX,tD,e,d,l,c,bD,b3,B,g,b,o,b5,be] [6611162400,12764807000,lO,rq,61393929,dP,4815068940,15356046080,oP,rl,oJ,ov,2530623970,tb,1698062470,4053448080,20],p [y,t,b2,dp,ea,e,l,x,c,bD,b3,B,g,b,o,N,be] [12310524090,36265825280,2702343100,661752747,44639628,5000,32473876910,136425870,12444633150,5111627650,1073890950,721198800,22854465925,16741740900,20773062175,7956716310,50],p [y,t,b2,cg,e,d,l,x,c,bD,b3,B,g,bG,b,o,be] [yC,19003076176,wK,rs,2200,5637383982,wX,5053032387,yI,xA,yB,y5,10055965007,ek,za,9140147357,22],p [y,t,b2,cJ,e,d,l,x,c,bD,b3,B,g,b,o,N,be] [jM,l5,di,hl,bn,357117024,iT,413555584,dl,h9,dk,dj,gm,dg,iK,h7,4],p [y,t,b2,dU,e,d,l,x,c,bD,b3,B,g,b,o,N,be] [xu,z3,j1,hl,800,2221204448,t2,1580596368,iO,q4,iM,iF,gr,iU,oz,h7,8],p [i,t,b2,eo,e,d,l,x,c,bD,b3,B,g,bG,b,o,be] [yC,19003076176,wK,rs,2200,5637383982,wX,91243911,yI,xA,yB,y5,10055965007,ek,za,9140147357,22],p [A,t,b2,ep,e,d,l,c,bD,b3,B,g,bG,b,o,b5,be] [95380581225,149485688080,13511715500,503719971,25000,65521665360,184365166045,62223165750,25558138250,5369454750,3605994000,18891748400,509642049,83708704500,8484729650,60920162760,250],p [A,y,t,b2,cR,e,d,x,c,bD,b3,B,g,b,o,N,be] [q1,j4,2652284216,es,eh,bA,3270159160,2506063316,eH,hU,eD,ez,216049163,fv,132793013,iV,2],p [i,t,b2,cg,e,d,l,x,c,bD,b3,B,g,bG,b,o,be] [yC,19003076176,wK,rs,2200,5637383982,wX,91243911,yI,xA,yB,y5,10055965007,ek,za,9140147357,22],p [y,i,t,b2,cJ,e,d,l,c,bD,b3,B,g,b,o,N,be] [642709748,413555584,l5,di,hl,bn,357117024,iT,dl,h9,dk,dj,gm,dg,iK,h7,4],p [y,i,t,b2,dU,e,d,l,c,bD,b3,B,g,b,o,N,be] [531934296,1580596368,z3,j1,hl,800,2221204448,t2,iO,q4,iM,iF,gr,iU,oz,h7,8],p [A,t,b2,er,e,l,c,bD,b3,B,g,bG,b,o,b5,ba,be] [109294326180,331884982000,28104368240,503719971,52000,392747992840,129424184760,53160927560,11168465880,7500467520,128392119440,1301841048,174114105360,106745520440,124296082680,74993123580,520],p [A,y,t,b2,cR,e,x,c,bD,b3,B,g,b,o,N,bu,be] [q1,j4,1017204636,es,eh,bA,870983736,eH,hU,eD,ez,216049163,fv,132793013,iV,1635079580,2],p [t,b2,eO,e,d,l,x,c,bD,b3,B,g,bE,b,o,b5,be] [11214956780,yG,120813832,1000,3045201990,9181266890,3431632645,xH,1022325530,xw,x1,4570893185,20464643,3348348180,4154612435,2640663330,10],p [y,t,b2,cg,e,d,l,x,c,bD,b3,B,g,bE,b,o,be] [jM,3609226732,di,39557973,bn,1487344824,iT,1157622219,dl,h9,dk,dj,gm,16953417,dg,iK,4],p [A,t,b2,eX,e,d,l,c,bD,b3,B,g,bE,b,o,b5,be] [3817197275,6382403500,yG,120813832,1000,3430766620,7780346255,xH,1022325530,xw,x1,753695910,20464643,3348348180,337415160,2640663330,10],p [i,t,b2,eo,e,d,l,x,c,bD,b3,B,g,bE,b,o,be] [jM,3609226732,di,39557973,bn,1487344824,iT,101356887,dl,h9,dk,dj,gm,16953417,dg,iK,4],p [A,t,b2,ep,e,d,l,c,bD,b3,B,g,bE,b,o,b5,be] [75547094025,114016836580,10268903780,362441496,19000,56727597540,144806233045,47289605970,19424185070,4080785610,2740555440,11299876490,509642049,63618615420,3390542240,50172603270,190],p [i,t,b2,cg,e,d,l,x,c,bD,b3,B,g,bE,b,o,be] [jM,3609226732,di,39557973,bn,1487344824,iT,101356887,dl,h9,dk,dj,gm,16953417,dg,iK,4],p [A,t,b2,er,e,l,c,bD,b3,B,g,bE,b,o,b5,ba,be] [10509069825,31912017500,2702343100,45305187,5000,39203765855,12444633150,5111627650,1073890950,721198800,12345396100,162730131,16741740900,10263992350,13203316650,8274881970,50],p [b2,r,e,V,c,fz,gd,b3,bB,jw,d3,b,tF,J,cd,q,be] [di,260022440,bn,1396258948,dl,7565024032,oU,dk,dj,lc,gL,dg,xX,yZ,10091510780,5005421680,4],p [b2,cU,r,e,c,gd,b3,bB,tE,d3,qp,b,J,bh,q,e7,be] [di,10091510780,260022440,bn,dl,oU,dk,dj,lc,gL,xX,dg,yZ,3097644388,5005421680,8695251832,4],p [b2,cU,r,e,c,gd,b3,bB,qm,qn,d3,qp,b,J,bh,e7,be] [di,5086089100,5265444120,bn,dl,oU,dk,dj,5005421680,856439917,gL,xX,dg,yZ,3097644388,8695251832,4]]
@[reducible] def c18:List FQ.C:=[p [w,b1,bx,bb,r,f,h,bN,b9,g,jw,lv,lu,du,b,o,bF] [jm,oQ,qZ,i3,oG,ch,iL,10097379502,hH,2123075719,2202876839,oY,io,hK,jL,1873307269,6],p [w,b1,bb,f,x,h,cP,bN,b9,jw,lv,lu,du,b,J,bh,bF] [jm,966239700,i3,ch,oG,iL,op,10097379502,hH,2202876839,oY,io,hK,jL,5387051194,5485071822,6],p [wc,w,b1,bb,zY,r,f,h,bN,Bu,b9,g,du,b,iz,bh,bF] [619460192,ie,y6,fJ,33073957,5914532766,cN,ek,1208222390,fW,g4,fq,il,lh,2601546977,rv,3],p [bv,bp,w,b1,r,j,f,W,c,h,eU,dL,AW,Js,AX,b,bF] [2140002576,wh,ie,ry,2383795501,fq,cN,3080018235,il,ek,309730096,2911277073,g4,fW,fJ,lh,3],p [fh,bv,w,b1,bb,r,f,bm,x,c,h,jp,Bw,en,b,b0,bF] [-33073957,2140002576,ie,y6,fJ,5914532766,cN,g4,2601546977,il,ek,fW,i2,fq,lh,rv,3],p [cb,em,A,i,cQ,t,bj,e,d,l,x,c,bo,cc,d3,b,bK] [-938414573,68816638,627417124,1656463386,274288508,6202270896,cC,cv,9010736790,764072356,1704588216,bR,cw,cx,fU,dQ,4],p [cb,A,i,cQ,t,bj,e,d,l,x,c,bo,cc,d3,eM,b,bK] [-3090510271,643551888,6620989470,hN,20258412000,dA,dE,30335408994,227717928,5664297752,iB,dF,dG,123283122,68816638,e2,12],p [cb,A,y,bj,r,j,e,W,c,bo,cc,eM,b,N,gF,q,bK] [-2033464857,iH,3800324360,cC,540202344,dh,cv,iW,bR,cw,cx,36637004,dQ,4559473980,5109029040,26345540,4],p [cb,y,bZ,t,bj,e,d,l,c,bo,cc,g,jy,b,o,b5,bK] [wj,527928458,1347492607,9721293106,x9,xM,4613512142,6821544605,tf,xZ,yg,ew,eP,yw,l0,3794095334,8],p [cb,y,t,bj,cR,e,d,l,x,c,bo,cc,g,b,o,N,bK] [fo,gT,6208139160,cC,g2,cv,6898788952,iW,5717538044,bR,cw,cx,lY,dQ,qU,f9,4],p [cb,A,y,t,bj,dp,j,e,W,x,c,bo,cc,b,N,bu,bK] [fo,iH,gT,819656232,cC,g2,dh,cv,iW,619478388,bR,cw,cx,dQ,f9,3190262688,4],p [cb,y,bZ,t,bj,cg,e,l,x,c,bo,cc,g,b,o,bu,bK] [fo,gT,q5,2209189624,cC,g2,cv,565200802,1718588508,bR,cw,cx,lY,dQ,qU,2350284356,4],p [cb,A,y,t,bj,cJ,j,e,W,x,c,bo,cc,b,N,bu,bK] [fo,iH,gT,819656232,cC,q8,dh,cv,iW,802663408,bR,cw,cx,dQ,oD,3190262688,4],p [cb,A,y,t,bj,dU,j,e,W,x,c,bo,cc,b,N,bu,bK] [wj,2779066784,4322023792,1639312464,x9,q8,328754992,xM,580846544,1605326816,tf,xZ,yg,yw,oD,7113265456,8],p [cb,A,bj,r,j,e,d,l,W,c,bo,cc,cK,b,b5,bu,bK] [fo,5124610782,cC,586763404,dh,cv,3669830420,661363090,7760578052,bR,cw,cx,g2,dQ,hN,1811698680,4],p [cb,A,i,t,bj,ea,j,e,d,W,x,c,bo,cc,b,N,bK] [fo,ew,1061901776,1811698680,cC,g2,dh,cv,3083195016,ew,549619060,bR,cw,cx,dQ,hN,4],p [cb,A,i,t,bj,cg,j,e,d,W,x,c,bo,cc,cK,b,bK] [fo,1939088452,1611456836,rX,cC,go,dh,cv,6930080436,iH,2060895475,bR,cw,cx,go,dQ,4],p [cb,A,i,t,bj,cJ,j,e,d,W,x,c,bo,cc,b,N,bK] [fo,iH,gT,rX,cC,q8,dh,cv,6380525376,iW,1831914200,bR,cw,cx,dQ,oD,4],p [cb,y,t,bj,dU,e,d,l,x,c,bo,cc,g,b,o,N,bK] [wj,4322023792,8752577920,x9,q8,xM,8668397344,2779066784,5939525488,tf,xZ,yg,ew,yw,l0,oD,8],p [cb,A,y,bZ,t,bj,e,d,c,bo,cc,g,jC,b,o,bu,bK] [fo,565200802,gT,q5,2398398084,cC,cv,1508818524,bR,cw,cx,679120954,g2,dQ,514743458,2161075896,4],p [cb,t,bj,eO,e,d,l,x,c,bo,cc,g,bG,b,o,b5,bK] [-18787852340,75819078120,1538640480,z4,267654250160,6125415140,92248941280,4657928475,7087663760,2931442640,3712803120,24886435120,yn,44367499600,21598885200,39191595830,80],p [cb,i,t,bj,cR,e,d,l,x,c,bo,cc,g,b,o,N,bK] [fo,gT,6208139160,cC,g2,cv,6898788952,iW,3556526148,bR,cw,cx,lY,dQ,qU,f9,4],p [cb,i,t,bj,dp,e,d,l,x,c,bo,cc,g,b,o,N,bK] [fo,gT,rX,cC,g2,cv,3601458592,iH,259195788,bR,cw,cx,lY,dQ,qU,f9,4],p [cb,i,t,bj,cg,e,d,l,x,c,bo,cc,g,bG,b,o,bK] [-10333318787,22122465676,48505548600,846252264,439644048,147209837588,46760260292,15284867312,11918812158,3898215068,1612293452,2042041716,13687539316,re,24402124780,11879386860,44]]
@[reducible] def c19:List FQ.C:=[p [cb,i,t,bj,cJ,e,d,l,x,c,bo,cc,g,b,o,N,bK] [fo,gT,rX,cC,q8,cv,3601458592,iH,442380808,bR,cw,cx,lY,dQ,qU,oD,4],p [cb,i,t,bj,dU,e,d,l,x,c,bo,cc,g,b,o,N,bK] [wj,4322023792,8752577920,x9,q8,xM,8668397344,2779066784,1617501696,tf,xZ,yg,ew,yw,l0,oD,8],p [cb,t,bj,eX,e,l,c,bo,cc,g,bG,b,o,b5,J,ba,bK] [-18787852340,47969241680,1538640480,z4,267654250160,69057033315,7087663760,2931442640,3712803120,24886435120,yn,44367499600,21598885200,39191595830,35649339520,37116826185,80],p [cb,i,t,bj,eo,e,d,l,x,c,bo,cc,g,bG,b,o,bK] [-10333318787,22122465676,48505548600,846252264,439644048,147209837588,46760260292,15284867312,11918812158,3898215068,1612293452,2042041716,13687539316,re,24402124780,11879386860,44],p [cb,t,bj,ep,e,l,c,bo,cc,g,bG,b,o,b5,J,ba,bK] [-117424077125,285882842280,9616503000,z4,1672839063500,423773691720,44297898500,18321516500,23205019500,155540219500,2691962784,277296872500,134993032500,243206859160,250658208440,236331700600,500],p [cb,t,bj,er,e,l,c,bo,cc,g,bG,b,o,b5,J,ba,bK] [-244242080420,623600141840,20002326240,z4,3479505252080,894260203540,92139628880,38108754320,48266440560,323523656560,5933480628,576777494800,280785507600,502528286680,463441413760,472075051740,1040],p [cb,tT,cs,gi,bj,r,j,e,c,lF,bo,cc,eM,bG,b,b0,bK] [-4632542825,20242855380,32896955720,25655264040,fT,11605788860,gx,g6,fM,47433377720,g7,ga,12884052,255451452,wF,gO,20],p [cb,A,t,bj,eO,e,d,l,c,bo,cc,g,bE,b,o,b5,bK] [-14090889255,5067418085,52835666500,hF,yq,hT,8685934390,72176572055,t4,hX,hZ,13597408255,yn,33275624700,11131745815,32415178440,60],p [cb,y,t,bj,dp,ea,e,l,x,c,bo,cc,g,b,o,N,bK] [-23484815425,36018004440,64233387080,1923300600,473523002,900364648,334567812700,52745627760,6483313220,8859579700,3664303300,4641003900,31108043900,55459374500,26998606500,31746169460,cL],p [cb,y,t,bj,cg,e,d,l,x,c,bo,cc,g,bE,b,o,bK] [AN,10805059480,22797369900,fT,192344271,g6,23502843560,6947666960,16634867665,fM,g7,ga,t9,82433259,wF,5399721300,20],p [cb,A,bj,eX,j,e,d,l,W,c,bo,cc,bE,b,b5,bu,bK] [-14090889255,66332452205,hF,yq,l2,hT,33974037250,19340905555,95335251730,t4,hX,hZ,yn,33275624700,32415178440,35976931260,60],p [cb,A,i,t,bj,dp,j,e,d,W,x,c,bo,cc,b,N,bK] [fo,iH,gT,rX,cC,g2,dh,cv,6380525376,iW,1648729180,bR,cw,cx,dQ,f9,4],p [cb,A,i,t,bj,cg,j,e,d,W,x,c,bo,cc,bE,b,bK] [AN,6947666960,10805059480,22797369900,fT,192344271,gx,g6,37398177480,1452116360,12777475145,fM,g7,ga,82433259,wF,20],p [cb,A,i,t,bj,eo,j,e,d,W,x,c,bo,cc,bE,b,bK] [AN,6947666960,10805059480,22797369900,fT,192344271,gx,g6,37398177480,1452116360,12777475145,fM,g7,ga,82433259,wF,20],p [cb,A,bj,ep,j,e,d,l,W,c,bo,cc,bE,b,b5,bu,bK] [-89242298615,415188399520,7308542280,yq,15615862120,1271357688260,205334640360,127409532960,593955665400,33666402860,13924352540,17635814820,2691962784,210745623100,205296130120,219424530360,380],p [cb,A,t,bj,er,j,e,d,l,W,c,bo,cc,bE,b,b5,bK] [-187878523400,401930490060,479692416800,15386404800,yq,32875499200,2676542501600,447367584920,740380946740,306132277720,70876637600,29314426400,37128031200,5933480628,443674996000,432202379200,800],p [cb,em,A,y,i,cQ,t,bj,c,e8,bo,lx,tZ,b,ba,bu,bK] [-3822334982,536182950,6908222355,19535045510,1581404534,536182950,2003634580,461592144,2126299128,80296275048,879432792,1113840936,fU,13310249880,3413244477,24361076060,24],p [em,A,i,cQ,t,bj,e,d,l,x,c,bo,eN,By,d3,b,bK] [68816638,627417124,1656463386,274288508,6202270896,cC,cv,9010736790,764072356,1704588216,bR,cw,cx,938414573,fU,dQ,4],p [A,y,cQ,t,bj,j,e,d,c,bo,eN,By,g,eM,b,bu,bK] [iW,3809677076,f9,1116102944,cC,34811602,cv,592893424,bR,cw,cx,756207597,129565894,36637004,dQ,3992926096,4],p [BA,w,i,bx,cT,r,j,f,h,e8,bY,zX,fk,iu,b,q,bf] [ic,152224487,413788960,yS,hS,240574216,fU,i5,go,1172051171,i7,271028739,774385365,ip,402369258,r3,1],p [ly,w,bx,cT,r,j,f,W,h,bY,de,JU,iu,b,iz,q,bf] [1952034876,ts,xN,cC,xQ,dh,cv,209669232,eP,cw,cx,gy,bR,r0,1506878236,3447333436,4],p [gg,w,i,bx,f,M,h,e8,bY,de,g,fk,iu,b,bh,q,bf] [gy,ts,692858976,2005453768,cv,cC,eP,5410947988,cw,cx,dh,yf,bR,r0,154434752,5399368312,4],p [gg,dm,ly,w,j,f,M,d,c,h,bY,de,b,JV,b0,tt,bf] [-389816557,od,4284512048,681012272,dh,cv,cC,604083000,bR,eP,cw,cx,422506444,3591653072,ew,1114856264,4],p [gg,dm,JW,ly,r,j,f,M,c,h,bY,de,b,J,b0,q,bf] [337864643,od,2910808800,ew,4706593336,dh,cv,cC,bR,eP,cw,cx,dQ,6579391144,ew,2910724800,4]]
@[reducible] def c20:List FQ.C:=[p [gg,dm,r,f,M,c,h,cP,bY,de,BC,b,J,bh,q,tt,bf] [-25986457,od,2523486736,cv,cC,bR,eP,dh,cw,cx,3216345712,1490672780,3668582344,ew,1455320400,727702200,4],p [gg,dm,cs,w,r,j,f,M,c,h,bY,de,BC,b,b0,q,bf] [gy,od,xN,ts,xQ,dh,cv,cC,bR,eP,cw,cx,yf,r0,ew,1940455200,4],p [dm,bp,d2,r,j,f,c,h,lz,qt,jx,b,J,cd,ba,jF,bf] [465315356,-389816557,622139878,554487456,fU,i5,ip,go,i7,hS,ic,554593745,1644847786,21000,727702200,727681200,1],p [dm,bp,BN,iv,r,j,f,c,h,lz,qt,jx,b,J,b0,q,bf] [465315356,960025521,1349863078,yS,1176648334,fU,i5,ip,go,i7,hS,ic,554593745,1644847786,yS,r3,1],p [dm,bp,qe,w,j,f,c,h,lz,qt,jx,b,J,b0,q,ba,bf] [465315356,gy,691513534,xF,fU,i5,ip,go,i7,hS,ic,y3,674578186,yS,485113800,864728278,1],p [dm,cs,w,r,j,f,c,h,A3,lz,fg,qt,jx,b,b0,q,bf] [930630712,1349156372,389837557,1287729825,82188748,yX,rf,g2,1729456556,73286066,gy,38466012,92820078,719349933,lY,970227600,2],p [A5,dm,w,bx,dT,r,j,f,M,W,c,h,da,Mp,b,q,bf] [gy,od,ts,xN,cw,xQ,dh,cv,cC,209669232,bR,eP,cx,yf,r0,1940455200,4],p [A7,dm,BV,w,cT,r,j,f,bm,c,h,tK,b,J,b0,q,bf] [gy,od,yf,ts,cC,xQ,dh,cv,cw,bR,eP,cx,r0,xN,ew,5399368312,4],p [fj,e9,dT,r,f,M,d,h,da,tL,cf,en,b,BX,b0,bH,bf] [lM,rZ,dF,5387353608,dE,dA,15191532168,dZ,dG,rb,bR,eG,e2,17464600800,6479665560,hj,12],p [fj,e9,dT,r,j,f,M,d,h,da,tL,cf,b,BX,b0,bH,bf] [lM,rZ,dF,5387353608,eG,dE,dA,15191532168,dZ,dG,rb,bR,e2,17464600800,j9,hj,12],p [fj,e9,Aa,dT,r,j,f,M,h,da,tL,cf,b,J,b0,q,bf] [1013593929,rZ,hj,dF,x0,eG,dE,dA,dZ,dG,j9,bR,e2,xp,j9,8732174400,12],p [fj,e9,qe,w,dT,j,f,M,h,da,tL,cf,b,J,b0,q,bf] [285891729,rZ,8298162408,2910808800,dF,eG,dE,dA,dZ,dG,lN,bR,3744316140,8094938232,j9,5821365600,12],p [fj,e9,w,dT,r,f,M,h,cP,da,D1,cf,b,J,bh,q,bf] [285891729,rZ,2910808800,dF,8298162408,dE,dA,dZ,eG,dG,lN,bR,3744316140,8094938232,j9,5821365600,12],p [dd,y,dN,bZ,t,e,f,M,bm,d,c,h,g,b,o,q,b8] [424290888,44856985,j7,dc,oF,hc,ho,hk,gW,395142638,fX,bT,hL,j8,r1,269708397,1],p [dd,y,dN,bZ,t,r,e,f,M,bm,d,c,h,g,b,o,b8] [424290888,314565382,j7,dc,oF,269708397,hc,ho,hk,gW,664851035,fX,bT,hL,j8,r1,1],p [dd,y,dN,bZ,t,e,f,M,bm,d,c,h,g,bG,b,o,b8] [12304435752,6874826103,21841832116,7324804098,13093370873,1585349206,286364328,259874742,804026943,20629222000,1348178129,276340303,4561430039,89902799,20341089781,3740219523,29],p [dd,y,w,dN,bZ,t,e,f,M,bm,d,c,g,bE,b,o,b8] [7339577500,3745252263,1143604289,9208010970,2401921825,1572636349,437337712,78997056,71689584,221800536,8035329469,371911208,gP,gv,4467730823,1031784696,8],p [bJ,D3,i,t,D,e,d,x,c,h,I,bL,g,lG,b,o,b8] [-365799351,hL,6808356698,1962400527,ho,hc,10304456171,1415632219,fX,bT,hk,gW,hL,hL,j8,r1,1],p [bJ,y,i,D,e,d,l,c,I,bL,g,eM,b,o,N,gF,b8] [-3356013379,8134124608,1086660500,fI,g5,4076366136,oe,g3,fH,fR,og,gv,jf,gl,7505173824,8448923964,12],p [bJ,i,t,D,e,d,l,x,c,I,bL,g,jy,b,o,b5,b8] [ee,1064922448,1722737374,d7,d4,3338410654,ow,393265221,d9,d6,d8,dc,bT,db,eg,o5,2],p [bJ,em,y,t,D,cR,e,d,x,c,I,bL,g,b,o,N,b8] [-129863481,111,611107735,861366689,ho,7864529,hc,1747848952,1161641986,fX,hk,gW,hL,j8,r1,78645179,1],p [bJ,i,t,D,ea,e,d,l,c,I,bL,g,b,o,N,ba,b8] [ee,zn,yz,d7,bT,d4,979035304,157323690,d9,d6,d8,dc,db,eg,lg,471839074,2],p [bJ,i,bZ,t,D,cg,e,d,l,x,c,I,bL,g,b,o,b8] [ee,qX,l1,1250862304,d7,bT,d4,2866535584,78641849,629202756,d9,d6,d8,dc,db,eg,2],p [bJ,i,t,D,cJ,e,d,l,x,c,I,bL,g,b,o,N,b8] [qO,7333284828,yV,fI,bT,g5,15311713224,oe,1258549496,g3,fH,fR,og,jf,gl,lm,12]]
@[reducible] def c21:List FQ.C:=[p [bJ,i,t,D,dU,e,d,l,x,c,I,bL,g,b,o,N,b8] [-3116731536,14666569656,14381180888,236991168,bT,1312013136,33140093488,3774952608,3775432512,1115733624,215068752,665401608,rV,16834005336,3095354088,lm,24],p [bJ,y,t,D,e,d,l,c,I,bL,g,cK,b,o,b5,ba,b8] [ee,435755688,yz,d7,d4,507160234,1143600293,d9,d6,d8,dc,bT,db,eg,lg,429312611,2],p [bJ,i,t,D,cR,e,d,x,c,I,bL,g,cK,b,o,N,b8] [qP,12222121400,17227293820,oi,hL,lQ,34956863600,11010653385,q9,oc,oT,rJ,999,o2,rz,1572936880,20],p [bJ,y,t,D,ea,e,d,l,c,I,bL,g,b,o,N,bu,b8] [ee,zn,28612170,d7,bT,d4,107451936,j7,d9,d6,d8,dc,db,eg,lg,435791684,2],p [bJ,y,i,D,cg,e,d,l,c,I,bL,g,cK,b,o,bu,b8] [-519455256,1951131701,178713195,i9,bT,hW,415038572,943742148,hR,i6,hE,j7,bT,l4,515892348,2187141228,4],p [bJ,y,D,cJ,e,d,l,x,c,I,bL,g,b,o,N,bu,b8] [qO,7333284828,fI,bT,g5,2188865856,oe,2030410640,g3,fH,fR,og,jf,gl,lm,yV,12],p [bJ,y,i,bZ,t,D,e,d,l,c,I,bL,g,jC,b,o,b8] [ee,78609849,1143604289,l1,1250862304,d7,d4,2866535584,78641849,d9,d6,d8,dc,bT,db,eg,2],p [bJ,A,t,D,eO,j,e,l,W,c,I,bL,bG,b,b5,ba,b8] [wg,1637621315,626768510,98746320,12088192,283176040,yH,6745497785,129428810,yA,89611980,xR,66557653,z6,5445494160,3839002300,10],p [bJ,i,t,D,cR,e,d,x,c,I,bL,g,bG,b,o,N,b8] [wg,6111060700,8613566990,98746320,78644846,yH,17478281950,5505224295,yA,89611980,xR,o4,999,z6,1289730870,786528380,10],p [bJ,y,t,D,dp,e,d,l,x,c,I,bL,g,b,o,N,b8] [ee,qX,1093570614,d7,bT,d4,2551952204,ow,1379541824,d9,d6,d8,dc,db,eg,o5,2],p [bJ,i,t,D,cg,e,d,l,x,c,I,bL,g,bG,b,o,b8] [-2857003908,12972480448,13287610274,217241904,125833352,1202678708,30116266214,3460373224,4325917431,1022755822,197146356,609951474,3460395202,e0,15431171558,2837407914,22],p [bJ,A,t,D,tD,j,e,l,W,c,I,bL,bG,b,b5,ba,b8] [wg,2000267075,143240830,98746320,24176384,283176040,yH,6322411065,854720330,yA,89611980,xR,54469461,z6,5082848400,3899443260,10],p [bJ,y,t,D,cR,tD,e,d,x,c,I,bL,g,b,o,N,b8] [qP,12222121400,17227293820,oi,hL,999,lQ,34956863600,23232799760,q9,oc,oT,rJ,o2,rz,1572936880,20],p [bJ,y,i,t,D,ea,e,d,l,c,I,bL,g,b,o,N,b8] [ee,471839074,435791684,yz,d7,bT,d4,979035304,j7,d9,d6,d8,dc,db,eg,lg,2],p [bJ,i,t,D,cJ,e,d,l,c,I,bL,g,b,o,N,bu,b8] [qO,7333284828,5302874188,fI,bT,g5,12794614232,oe,g3,fH,fR,og,jf,gl,lm,1258549496,12],p [bJ,i,t,D,eo,e,d,l,x,c,I,bL,g,bG,b,o,b8] [-2857003908,12972480448,13287610274,217241904,125833352,1202678708,30116266214,3460373224,4325917431,1022755822,197146356,609951474,3460395202,e0,15431171558,2837407914,22],p [bJ,A,t,D,ep,j,e,l,W,c,I,bL,bG,b,b5,ba,b8] [-32465953500,50973732235,2613965390,2468658000,48352768,7079401000,13666803500,156005283985,23302118970,11622225250,2240299500,6931266750,1676029517,175354222250,136016472080,104376350940,250],p [bJ,i,t,D,cR,ep,e,d,x,c,I,bL,g,b,o,N,b8] [qP,12222141380,17227293820,oi,157289692,333,lQ,34956903560,11010665040,q9,oc,oT,rJ,o2,rz,1572910240,20],p [bJ,i,t,D,dp,e,d,l,c,I,bL,g,b,o,N,bu,b8] [ee,qX,936242928,d7,bT,d4,2237296832,ow,d9,d6,d8,dc,db,eg,o5,157327686,2],p [bJ,A,t,D,er,j,e,l,W,c,I,bL,bG,b,b5,ba,b8] [-16882295820,26003471975,1862130790,1283702160,12088192,3681288520,7106737820,81345170405,11111364290,6043557130,1164955740,3604258710,877337681,91184195570,70670542160,54440101900,130],p [bJ,i,t,D,cR,er,e,d,x,c,I,bL,g,b,o,N,b8] [-5194552560,24444282760,34454614280,394985280,ow,333,2186688560,69913860400,22021356720,1859556040,358447920,1109002680,ta,28056675560,5158923480,3145807160,40],p [bJ,i,t,D,dp,e,d,l,x,c,I,bL,g,b,o,N,b8] [ee,qX,1093570614,d7,bT,d4,2551952204,ow,157327686,d9,d6,d8,dc,db,eg,o5,2],p [bJ,A,D,eO,r,j,e,d,l,W,c,I,bL,b,N,e7,b8] [ee,621659548,d7,bT,500523236,oV,d4,71332554,1101073830,614156332,d9,d6,d8,db,o5,1722737374,2],p [bJ,A,y,D,eX,j,e,l,W,c,I,bL,b,N,ba,e7,b8] [ee,364379819,128643524,d7,bT,oV,d4,600550594,99596874,d9,d6,d8,db,o5,443219585,1093570614,2]]
@[reducible] def c22:List FQ.C:=[p [bJ,A,d2,D,eo,j,e,eK,l,W,c,I,bL,b,ba,e7,b8] [ee,428701581,28648166,d7,bT,oV,d4,lg,471907070,256888564,d9,d6,d8,db,164309801,1722737374,2],p [bJ,A,y,D,ep,j,e,l,W,c,I,bL,b,N,ba,e7,b8] [qO,2186278914,771861144,fI,bT,rQ,g5,3917886944,597581244,g3,fH,fR,jf,lm,2344734130,yV,12],p [bJ,A,y,D,er,j,e,l,W,c,I,bL,b,N,ba,e7,b8] [-3116731536,5001724588,285388768,236991168,bT,679622496,1312013136,7835773888,2453496008,1115733624,215068752,665401608,16834005336,lm,5318635020,14381180888,24],p [bJ,A,bZ,t,D,j,e,d,l,W,c,I,bL,bE,b,b5,b8] [ee,1300823987,60586154,28648166,d7,oV,d4,1801541144,1397597519,1972485210,d9,d6,d8,bT,db,qX,2],p [bJ,i,t,D,cR,e,d,x,c,I,bL,g,bE,b,o,N,b8] [wg,6111070690,8613586970,98746320,78644846,yH,17478331900,5505244275,yA,89611980,xR,o4,999,z6,1289730870,786518390,10],p [bJ,y,t,D,ea,e,d,l,x,c,I,bL,g,b,o,N,b8] [ee,zn,yz,d7,bT,d4,979035304,j7,435791684,d9,d6,d8,dc,db,eg,lg,2],p [bJ,i,t,D,cg,e,d,l,x,c,I,bL,g,bE,b,o,b8] [qP,12222141380,12508623040,oi,110104183,lQ,28665355840,3145793840,4168589745,q9,oc,oT,rJ,e0,o2,rz,20],p [bJ,A,y,t,D,j,e,d,l,W,c,I,bL,bE,b,b5,b8] [ee,1058479371,121172308,149820474,d7,oV,d4,1680368836,1458183673,1487795978,d9,d6,d8,bT,db,1101041830,2],p [bJ,i,t,D,eo,e,d,l,x,c,I,bL,g,bE,b,o,b8] [qP,12222141380,12508623040,oi,110104183,lQ,28665355840,3145793840,4168589745,q9,oc,oT,rJ,e0,o2,rz,20],p [bJ,A,y,t,D,e,l,c,I,bL,g,bE,b,o,b5,ba,b8] [ee,218294953,121172308,149820474,d7,d4,1458183673,d9,d6,d8,96286429,bT,db,39651221,1101041830,840184418,2],p [bJ,y,i,D,cJ,e,d,l,c,I,bL,g,b,o,N,bu,b8] [qO,5302874188,2030410640,fI,bT,g5,2188865856,oe,g3,fH,fR,og,jf,gl,lm,yV,12],p [bJ,em,A,i,cQ,t,D,e,d,l,x,c,I,bL,d3,b,b8] [-278623030,17299536,111647053,1003499642,88093546,1836109786,d7,d4,4129703704,165141527,627732387,d9,d6,d8,14158802,db,2],p [bJ,em,A,y,cQ,t,D,d,l,x,c,bU,I,Ab,tZ,b,b8] [-1048750892,146273622,1753030671,9872191996,146273622,7278734988,fI,22937577964,587323305,10601523289,g3,g5,fH,fR,14158802,jf,12],p [y,i,D,e,d,l,c,I,jA,jB,g,eM,b,o,N,gF,b8] [8134124608,1086660500,fI,g5,4076366136,oe,g3,fH,fR,3356013379,og,gv,jf,gl,7505173824,8448923964,12],p [i,t,D,e,d,x,c,I,jA,jB,g,eM,jy,b,o,N,b8] [3055545335,4306833445,oO,os,8739255860,983152230,oo,oL,o0,649317405,786453455,333,39322423,3507084445,644865435,393219235,5],p [y,t,D,e,d,l,c,I,jA,jB,g,cK,b,o,N,bu,b8] [zn,421841395,d7,d4,893910386,j7,d9,d6,d8,259727628,dc,bT,db,eg,lg,42562459,2],p [y,i,bZ,t,D,e,d,l,c,I,jA,jB,g,jC,b,o,b8] [78609849,1143604289,l1,1250862304,d7,d4,2866535584,78641849,d9,d6,d8,259727628,dc,bT,db,eg,2],p [A,y,D,e,d,l,c,I,jA,jB,g,eM,bG,b,o,N,b8] [32680032245,167152697970,2962389600,16400164200,103902288160,14506875355,13946670300,2688359400,8317520100,38135329670,14507175055,164762906,2112230991,210425066700,6011893855,166507035690,cN],p [y,i,t,D,e,d,l,c,I,jA,jB,g,bE,b,o,N,b8] [1179651679,42562459,149820474,d7,d4,664451924,ow,d9,d6,d8,259727628,dc,bT,db,eg,1101041830,2],p [em,A,i,cQ,t,D,e,d,l,x,c,I,jA,jB,d3,b,b8] [17299536,111647053,1003499642,88093546,1836109786,d7,d4,4129703704,165141527,627732387,d9,d6,d8,278623030,14158802,db,2],p [em,y,eW,w,dN,bZ,D,j,e,d,c,I,gh,b,b0,q,b8] [188750028,6215727092,fR,2250057904,11106318836,5647534432,fI,rQ,g5,10071539736,g3,fH,2576792173,6166944764,rV,2044230868,12],p [y,eW,w,dN,bZ,D,j,e,d,c,I,gh,cK,b,b0,q,b8] [3573226700,fR,1872557848,14126319284,5647534432,fI,rQ,g5,5919039120,g3,fH,2576792173,jl,6544444820,rV,4403606218,12],p [y,eW,w,dN,bZ,D,j,e,d,c,I,gh,bG,b,b0,q,b8] [700398910,d8,364523538,2616539364,679102922,d7,oV,d4,1301089900,d9,d6,521218848,bT,1038310240,j7,629073243,2],p [y,eW,w,dN,bZ,D,j,e,d,c,I,gh,bE,b,b0,q,b8] [4831560220,fR,2501724608,15384652804,4389200912,fI,rQ,g5,9694039680,g3,fH,3205958933,jl,5915278060,rV,3145272698,12]]
@[reducible] def c23:List FQ.C:=[p [y,eW,D,e,c,h,fz,gd,I,gh,d3,b,tF,J,cd,q,b8] [4672116284,oT,oi,lQ,q9,1998,23518941440,o4,oc,1941514275,dc,o2,691973448,3901915336,26664755260,7836156786,20],p [D9,w,i,bS,f,d,h,bU,bz,g,fk,dn,b,cd,bh,q,bW] [gW,73721473,359438367,ho,hc,225622678,bT,590368087,hk,rF,rW,fX,627695416,168329198,89616976,172743807,1],p [w,i,bS,f,d,h,bU,bz,eb,g,Da,fk,dn,b,bh,q,bW] [th,rp,ii,i4,rC,jl,4215525314,ig,hO,ob,82185803,2666475526,i0,rS,gl,qS,6],p [tM,w,i,f,M,d,h,bU,bz,eb,g,fk,dn,b,bh,q,bW] [82185803,th,rp,i4,ii,rC,jl,4215525314,ig,hO,ob,2666475526,i0,rS,gl,qS,6],p [cZ,w,b1,j,f,d,l,c,h,dL,Dj,fg,Dk,qu,b,ba,bW] [698179572,307307814,299135214,jg,fK,571004939,43999055,hI,e0,oN,fP,82185803,fQ,g8,1796942853,817366635,3],p [D3,i,t,D,e,d,x,c,h,bq,I,B,g,lG,b,o,b6] [cM,71361871064,19288427924,cy,bn,102976042192,15518685628,cu,lT,3290118711,cA,cB,cM,cM,cD,dx,4],p [A,y,D,j,e,d,W,c,bq,I,B,eM,b,N,gF,q,b6] [3498396396,3528614670,i1,j2,ch,81380382,1823918916,o7,1924770217,iq,ir,cl,2598395898,5579988726,6417227466,934959736,6],p [i,t,D,e,d,l,x,c,bq,I,B,g,jy,b,o,b5,b6] [677932300,oR,cy,bn,3387869188,2332264264,179515956,cu,dD,cA,cB,cM,cl,cD,dx,d1,4],p [y,t,D,cR,e,d,l,x,c,bq,I,B,g,b,o,N,b6] [gN,oR,cy,cl,bn,3946028348,lX,3927323636,cu,dD,cA,cB,cM,cD,dx,d1,4],p [A,i,t,D,ea,j,e,d,l,W,c,bq,I,B,b,N,b6] [2890359424,119773140,929196684,cy,cl,iX,bn,796200636,558223160,2332136264,cu,dD,cA,cB,cD,xd,4],p [i,bZ,t,D,cg,e,d,l,x,c,bq,I,B,g,b,o,b6] [gN,837238740,3719992484,cy,cl,bn,1713391708,1495025524,1016754696,cu,dD,cA,cB,cM,cD,dx,4],p [A,i,t,D,cJ,j,e,d,W,x,c,bq,I,B,b,N,b6] [hg,gs,lq,cI,gp,fe,bV,15784805748,3647837832,5581783600,cH,eQ,cF,cG,e1,jR,12],p [A,i,t,D,dU,j,e,d,W,x,c,bq,I,B,b,N,b6] [hg,gs,ww,cI,o1,fe,bV,18017442388,3647837832,6698101920,cH,eQ,cF,cG,e1,d1,12],p [t,D,eO,e,l,x,c,bq,I,B,g,cK,b,o,b5,bu,b6] [7740036890,387356696,tg,800,7376257728,808213639,2132009104,799390574,120406240,121789568,h5,oA,3464527864,2803476400,1794250620,337173838,8],p [A,t,D,eX,e,l,c,bq,I,B,g,cK,b,o,b5,cn,b6] [1994882672,4967802048,387356696,tg,800,6936079396,2132009104,799390574,120406240,121789568,1453699912,oA,3464527864,808593728,1794250620,1523842871,8],p [A,t,D,eo,e,l,c,bq,I,B,g,cK,b,o,b5,cn,b6] [3989765344,9935604096,774713392,tg,1600,12317454452,4264018208,1598781148,240812480,243579136,2907399824,145528447,6929055728,1617187456,2033796900,3436361827,16],p [A,t,D,ep,e,l,c,bq,I,B,g,cK,b,o,b5,cn,b6] [14521441708,30736008972,2517818524,tg,5200,42752459564,13858059176,5196038731,782640560,791632192,7894345088,259195606,22519431116,3701154892,10885276860,9321964534,52],p [A,t,D,er,e,l,c,bq,I,B,g,cK,b,o,b5,cn,b6] [3989765344,9935604096,774713392,11105031,1600,13427957552,4264018208,1598781148,240812480,243579136,2907399824,90003292,6929055728,1617187456,3144300000,3158736052,16],p [i,t,D,cR,e,l,x,c,bq,I,B,g,b,o,N,bu,b6] [gN,3421455790,cy,cl,bn,lX,718218002,cu,dD,cA,cB,cM,cD,dx,d1,1973014174,4],p [i,t,D,dp,ea,e,l,c,bq,I,B,g,b,o,N,cn,b6] [27916919560,73075099220,4841958700,1246129553,149268347,10000,61291973540,26650113800,9992382175,1505078000,1522369600,43107282300,43306598300,35043455000,16939345940,22413803480,cL],p [i,t,D,cg,e,d,l,c,bq,I,B,g,cK,b,o,cn,b6] [677932300,rL,cy,gp,bn,38914228,2890423424,cu,dD,cA,cB,cM,gp,cD,dx,797262574,4],p [i,t,D,cJ,e,d,l,c,bq,I,B,g,b,o,N,cn,b6] [gs,lq,cI,gp,bV,rg,hg,cH,eQ,cF,cG,fu,e1,fs,jR,1415009192,12],p [i,t,D,dU,e,d,l,c,bq,I,B,g,b,o,N,cn,b6] [gs,ww,cI,o1,bV,4023856804,hg,cH,eQ,cF,cG,fu,e1,fs,d1,298690872,12],p [A,t,D,r,j,e,d,W,c,bq,I,B,cK,b,zV,q,b6] [h5,929196684,cy,1554704340,iX,bn,1792873816,h5,cu,dD,cA,cB,cl,cD,xd,837174740,4]]
@[reducible] def c24:List FQ.C:=[p [y,bZ,t,D,e,d,l,c,bq,I,B,g,jC,b,o,ba,b6] [gN,837238740,3719992484,cy,bn,1713391708,1236155460,cu,dD,cA,cB,cM,cl,cD,dx,258870064,4],p [t,D,eO,e,d,l,x,c,bq,I,B,g,bG,b,o,b5,b6] [17510286056,774713392,189367049,1600,3382492252,14752515456,5171987229,4264018208,1598781148,240812480,243579136,6897165168,oA,6929055728,5606952800,4605399690,16],p [i,t,D,cR,e,d,l,x,c,bq,I,B,g,b,o,N,b6] [gN,oR,cy,cl,bn,3946028348,lX,2691232176,cu,dD,cA,cB,cM,cD,dx,d1,4],p [i,t,D,dp,e,d,l,c,bq,I,B,g,b,o,N,ba,b6] [gN,rL,cy,cl,bn,597073388,1674541480,cu,dD,cA,cB,cM,cD,dx,d1,657722784,4],p [i,t,D,cg,e,d,l,x,c,bq,I,B,g,bG,b,o,b6] [11922528580,39245439844,2130461828,446527328,4400,13823876348,25654906904,1974675516,11726050072,4396648157,662234320,669842624,18967204212,f3,19054903252,15419120200,44],p [y,t,D,cJ,e,d,x,c,bq,I,B,g,b,o,N,ba,b6] [gs,lq,cI,gp,bV,rg,9290057980,cH,eQ,cF,cG,fu,e1,fs,jR,hg,12],p [y,t,D,dU,e,c,bq,I,B,g,b,o,N,J,ba,bu,b6] [gs,195441992,cI,o1,bV,cH,eQ,cF,cG,fu,e1,fs,d1,16788895796,hg,10406376300,12],p [t,D,eX,tD,e,l,c,bq,I,B,g,b,o,b5,J,ba,b6] [4967802048,387356696,tg,oA,800,6259651900,2132009104,799390574,120406240,121789568,h5,3464527864,2803476400,1794250620,3989765344,2671310168,8],p [y,t,D,dp,ea,e,l,c,bq,I,B,g,b,o,N,J,b6] [15649528520,41643813100,2905175220,692646571,144592169,6000,37875807340,15990068280,5995429305,903046800,913421760,25864369380,25983958980,21026073000,11264230780,5503116080,60],p [i,t,D,cg,e,d,l,c,bq,I,B,g,bG,b,o,bu,b6] [11922528580,37270764328,2130461828,446527328,4400,9874525316,25654906904,11726050072,4396648157,662234320,669842624,18967204212,f3,19054903252,15419120200,1974675516,44],p [y,t,D,cJ,e,d,l,x,c,bq,I,B,g,b,o,N,b6] [gs,lq,cI,gp,bV,rg,hg,2293265188,cH,eQ,cF,cG,fu,e1,fs,jR,12],p [y,i,t,D,dU,e,d,l,c,bq,I,B,g,b,o,N,b6] [298690872,3409583508,ww,cI,o1,bV,4023856804,hg,cH,eQ,cF,cG,fu,e1,fs,d1,12],p [i,t,D,eo,e,d,l,x,c,bq,I,B,g,bG,b,o,b6] [11922528580,39245439844,2130461828,446527328,4400,13823876348,25654906904,1974675516,11726050072,4396648157,662234320,669842624,18967204212,f3,19054903252,15419120200,44],p [t,D,ep,e,l,c,bq,I,B,g,bG,b,o,b5,J,ba,b6] [58310184620,4841958700,189367049,10000,75056000230,26650113800,9992382175,1505078000,1522369600,43107282300,259195606,43306598300,35043455000,28310330440,57446748760,39871267250,cL],p [y,t,D,cR,e,d,x,c,bq,I,B,g,b,o,N,ba,b6] [gN,oR,cy,cl,bn,3946028348,5143269580,cu,dD,cA,cB,cM,cD,dx,d1,lX,4],p [y,i,t,D,cJ,e,d,l,c,bq,I,B,g,b,o,N,b6] [1415009192,2293265188,lq,cI,gp,bV,rg,hg,cH,eQ,cF,cG,fu,e1,fs,jR,12],p [t,D,er,e,l,c,bq,I,B,g,bG,b,o,b5,J,ba,b6] [129162853248,10071274096,189367049,20800,159600834180,55432236704,20784154924,3130562240,3166528768,89663147184,630023044,90077724464,72890386400,57976525480,103733898944,77629958508,208],p [y,t,D,cR,e,c,bq,I,B,g,b,o,N,J,ba,bu,b6] [gN,251200384,cy,cl,bn,cu,dD,cA,cB,cM,cD,dx,d1,6340510812,lX,5143269580,4],p [tT,cs,gi,D,r,j,e,V,c,lF,bq,I,B,bG,b,b0,b6] [4465273280,q0,5214954008,cy,2483901024,iX,bn,1303439956,cu,9959370868,dD,cA,cB,cl,cD,h5,4],p [A,D,eO,r,j,e,l,W,x,c,bq,I,B,b,N,e7,b6] [4039501520,cy,cl,4158378504,iX,bn,2570914388,4630420456,1336263732,cu,dD,cA,cB,cD,d1,oR,4],p [A,d2,D,eX,j,e,l,W,x,c,bq,I,B,b,N,e7,b6] [oC,1925741864,cy,cl,iX,bn,87013364,5439844000,1587528116,cu,dD,cA,cB,cD,d1,rL,4],p [A,D,eo,r,j,e,eK,l,W,x,c,bq,I,B,b,e7,b6] [oC,cy,cl,2483901024,iX,bn,xd,896436908,3514102136,778104572,cu,dD,cA,cB,cD,oR,4],p [A,d2,D,ep,j,e,l,W,x,c,bq,I,B,b,N,e7,b6] [10444027080,5777225592,cI,gp,fe,bV,261040092,16319532000,5320743508,cH,eQ,cF,cG,e1,jR,lq,12],p [A,d2,D,er,j,e,l,W,x,c,bq,I,B,b,N,e7,b6] [10444027080,6893543912,cI,o1,fe,bV,261040092,17435850320,6437061828,cH,eQ,cF,cG,e1,d1,ww,12]]
@[reducible] def c25:List FQ.C:=[p [t,D,eO,e,d,l,x,c,bq,I,B,g,bE,b,o,b5,b6] [12793748392,cI,133551133,bV,2028419964,11742318892,3158687353,cH,eQ,cF,cG,fu,oA,e1,fs,gs,12],p [A,y,t,D,ea,j,e,d,l,W,c,bq,I,B,b,N,b6] [2770586284,119773140,929196684,cy,cl,iX,bn,556654356,677996300,2092589984,cu,dD,cA,cB,cD,xd,4],p [y,t,D,cg,e,d,l,x,c,bq,I,B,g,bE,b,o,b6] [yR,18599962420,hn,xn,dP,8566958540,wJ,7496656450,hb,xr,gZ,h1,zf,jd,zh,z5,20],p [i,t,D,cJ,e,d,l,c,bq,I,B,g,b,o,N,ba,b6] [gs,lq,cI,gp,bV,rg,5581783600,cH,eQ,cF,cG,fu,e1,fs,jR,1415009192,12],p [A,y,t,D,dU,j,e,W,x,c,bq,I,B,b,N,bu,b6] [hg,gs,1593097098,cI,o1,fe,bV,3647837832,1397655106,cH,eQ,cF,cG,e1,d1,9008721194,12],p [A,t,D,eX,j,e,d,l,c,bq,I,B,g,bE,b,b5,b6] [4854380627,7451703072,cI,133551133,649166027,bV,3724113238,9558960925,cH,eQ,cF,cG,318493249,oA,e1,gs,12],p [y,i,t,D,dp,e,d,l,c,bq,I,B,g,b,o,N,b6] [657722784,578368676,rL,cy,cl,bn,597073388,2332264264,cu,dD,cA,cB,cM,cD,dx,d1,4],p [i,t,D,cg,e,d,l,c,bq,I,B,g,bE,b,o,bu,b6] [yR,17283763270,hn,xn,dP,5934560240,wJ,hb,xr,gZ,h1,zf,jd,zh,z5,1316199150,20],p [y,t,D,eo,e,d,l,x,c,bq,I,B,g,bE,b,o,b6] [yR,18599962420,hn,xn,dP,8566958540,wJ,7496656450,hb,xr,gZ,h1,zf,jd,zh,z5,20],p [A,t,D,ep,e,l,c,bq,I,B,g,bE,b,o,b5,ba,b6] [1138021476,2343320884,cy,7029007,bn,3127745250,cu,dD,cA,cB,586269816,13641874,cD,263716724,gN,538680458,4],p [i,t,D,cg,e,d,l,x,c,bq,I,B,g,bE,b,o,b6] [yR,18599962420,hn,xn,dP,8566958540,wJ,1316199150,hb,xr,gZ,h1,zf,jd,zh,z5,20],p [A,t,D,er,e,l,c,bq,I,B,g,bE,b,o,b5,ba,b6] [39897653440,99356040960,7747133920,133551133,16000,128343153220,42640182080,15987811480,2408124800,2435791360,29073998240,630023044,69290557280,16171874560,49443658400,23937080700,160],p [A,y,t,D,cR,e,x,c,bq,I,B,g,b,o,N,bu,b6] [lX,gN,2205509846,cy,cl,bn,1954309462,cu,dD,cA,cB,508345348,cD,185792256,d1,3188960118,4],p [em,A,cQ,t,D,e,d,l,x,c,bq,I,B,dL,d3,b,b6] [30993559,187550362,434184924,7255734092,cy,bn,8358069112,1042020347,2383435790,cu,709905975,cA,cB,482272179,80638273,cD,4],p [w,dN,bZ,D,r,e,c,h,I,bB,g,eY,b,o,J,q,b6] [jZ,24782525512,wM,cI,10393478480,bV,cH,h3,cF,cG,fu,4040093459,rK,fs,12705994144,16482100764,12],p [w,dN,bZ,D,r,e,c,I,bB,g,eY,cK,b,o,J,q,b6] [867891388,10307425424,4316473972,cy,748118248,bn,cu,cA,cB,cM,1393211083,cl,864372544,dx,3491119168,5214954008,4],p [w,dN,bZ,D,r,e,c,I,bB,g,eY,bG,b,o,J,q,b6] [rL,33713072072,10158626116,cI,1128036424,bV,cH,cF,cG,fu,5156411779,f3,2034958472,fs,8240720864,15644862024,12],p [w,dN,bZ,D,r,e,c,I,bB,g,eY,bE,b,o,J,q,b6] [3719992484,33154912912,10716785276,cI,11718104,bV,cH,cF,cG,fu,5295951569,f3,1476799312,fs,6008084224,15644862024,12],p [D,r,e,V,c,fz,gd,I,bB,eY,d3,b,tF,J,cd,q,b6] [hm,113563282,bA,607972972,gu,3813553302,xV,gY,h0,iJ,cl,ji,61987118,oC,4979685434,2467937214,2],p [D,cU,r,e,c,gd,I,bB,Ag,d3,qp,b,J,bh,q,e7,b6] [hm,4979685434,113563282,bA,gu,xV,gY,h0,iJ,cl,61987118,ji,oC,1290106368,2467937214,4371712462,2],p [D,cU,r,e,c,gd,I,bB,qA,qB,d3,qp,b,J,bh,e7,b6] [cy,5023496440,5163000992,bn,cu,d1,cA,cB,4935874428,919876017,lT,123974236,cD,q0,2580212736,8743424924,4],p [w,i,b1,bx,bS,j,f,W,h,bU,bz,eY,lv,lD,dn,b,bP] [jZ,1927361736,te,10708209868,cI,fe,bV,362462116,h3,19634112328,cF,4040093459,wM,cG,cH,rK,12],p [Ac,w,b1,bx,bS,zY,r,f,h,bU,Dr,bz,g,dn,b,iz,bP] [4225142404,jZ,4295564944,8410429200,cI,146010047,14689043424,bV,h3,3017707168,cG,cF,fe,cH,rK,8166120352,12],p [cZ,bp,w,r,f,l,x,c,h,eU,dL,g,Dj,Ni,Dk,b,bP] [2086606710,wi,yD,1547065970,cN,yy,17605635,799503414,jd,1588249268,1051303650,xD,45152340,45671088,x3,787819198,3]]
@[reducible] def c26:List FQ.C:=[p [qx,cZ,No,w,bS,r,j,f,x,c,h,tS,bz,b,J,b0,bP] [wi,8346426840,wM,jZ,cI,10393478480,fe,bV,te,cH,h3,cG,cF,rK,12705994144,10345747752,12],p [dd,y,dN,bZ,t,r,e,f,M,bm,c,h,g,b,o,q,bd] [483160008,273856306,hf,ei,o3,132636859,cq,co,cr,cp,cm,d0,fr,e3,fp,21558680,1],p [dd,y,dN,bZ,t,e,f,M,bm,d,c,h,g,bG,b,o,bd] [14011640232,7282071769,19190937708,7539528334,5123421223,1861731125,534019485,257095643,121511769,1396179415,2058684335,212248824,4283749297,51398513,20687172968,3489854925,29],p [dd,y,w,dN,bZ,e,f,M,bm,d,c,h,g,bE,b,o,bd] [55262356518,27542247336,6578889333,63020294840,19522922695,4301240875,1233769155,593979589,280734087,16585624268,4756270705,42880280,9896938031,342492135,41215613731,8062768275,67],p [y,br,e,d,l,x,c,ca,bs,B,g,tZ,b,o,N,gF,bd] [11037372364,iQ,jb,4361757964,937895832,5797723168,jh,1380611645,iC,j3,2033313516,f7,ze,2747715900,4301945364,4301945364,12],p [A,y,bZ,br,j,e,d,l,W,c,ca,bs,B,jy,b,b5,bd] [797235316,21721300,rY,dB,hd,dw,286316532,977749497,1003608660,dy,lp,dz,dK,d0,iI,1042900394,2],p [y,t,br,cR,e,d,l,x,c,ca,bs,B,g,b,o,N,bd] [t5,rY,co,dR,cq,801637041,78157986,834396611,cm,ib,cr,cp,fr,e3,fp,lj,1],p [A,y,t,br,ea,e,l,x,c,ca,bs,B,g,b,o,N,bd] [67454959,847348694,65171894,dB,d0,dw,523407013,432610181,dy,lp,dz,dK,227976027,iI,173224691,325909500,2],p [y,bZ,t,br,cg,e,d,l,x,c,ca,bs,B,g,b,o,bd] [t5,81477375,304177197,co,dR,cq,584364041,105317111,671441861,cm,ib,cr,cp,fr,e3,fp,1],p [A,y,br,cJ,e,l,x,c,ca,bs,B,g,b,o,N,bu,bd] [71971059,3193865082,jO,dR,la,1048795857,1732376543,lf,rA,li,l3,814321899,oI,650067891,hV,r8,6],p [y,t,br,dU,e,d,l,x,c,ca,bs,B,g,b,o,N,bd] [6387730164,yd,iQ,dR,jb,6577822492,2241533832,6753664332,jh,522398304,iC,j3,1772585916,ze,1444077900,hV,12],p [A,y,t,br,e,d,l,c,ca,bs,B,g,cK,b,o,b5,bd] [116172764,260719597,32585947,co,cq,1935819,505167722,cm,ib,cr,cp,31542729,dR,e3,4167061,162954750,1],p [i,t,br,cR,e,d,l,x,c,ca,bs,B,g,b,o,N,bd] [t5,rY,co,dR,cq,801637041,78157986,302085764,cm,ib,cr,cp,fr,e3,fp,lj,1],p [y,t,br,dp,e,d,l,x,c,ca,bs,B,g,b,o,N,bd] [t5,rw,co,dR,cq,475727541,186794486,508487111,cm,ib,cr,cp,fr,e3,fp,lj,1],p [y,t,br,cg,e,d,l,x,c,ca,bs,B,g,cK,b,o,bd] [955985194,499717894,dB,dR,dw,842818582,482225472,881178597,dy,lp,dz,dK,ei,dR,iI,hY,2],p [y,t,br,cJ,e,d,l,x,c,ca,bs,B,g,b,o,N,bd] [3193865082,r8,jO,dR,la,2854365246,wG,3159559166,lf,rA,li,l3,tp,oI,z8,hV,6],p [y,i,bZ,t,br,e,d,l,c,ca,bs,B,g,jC,b,o,bd] [105301111,427009736,81477375,304177197,co,cq,584364041,105317111,cm,ib,cr,cp,fr,dR,e3,fp,1],p [A,i,br,eO,j,e,d,l,W,c,ca,bs,B,bG,b,b5,bd] [13608826525,6662851960,736578600,61562351,1095026720,2567905000,10397209990,18776656755,15400413610,2839564600,1741327680,354614680,167602440,155710649,28534031680,13072475430,40],p [A,y,br,cR,e,l,x,c,ca,bs,B,g,b,o,N,bu,bd] [132626853,wx,dB,d0,dw,23689119,867156181,dy,lp,dz,dK,162804133,iI,108052797,108636500,934263894,2],p [A,i,t,br,cg,j,e,d,W,c,ca,bs,B,bG,b,bu,bd] [2054739346,5692464567,494065042,202559115,f7,301132348,706173875,4670760143,859737846,780880265,478865112,97519037,46090671,rc,7846858712,2688929375,11],p [A,y,i,br,cJ,j,e,d,W,c,ca,bs,B,b,N,bu,bd] [wG,412692682,2781172400,jO,dR,164254008,la,2097591714,468947916,lf,rA,li,l3,oI,hV,r8,6],p [i,t,br,dU,e,d,l,x,c,ca,bs,B,g,b,o,N,bd] [6387730164,yd,iQ,dR,jb,6577822492,2241533832,365934168,jh,522398304,iC,j3,1772585916,ze,1444077900,hV,12],p [A,y,i,br,eX,j,e,l,W,c,ca,bs,B,bG,b,b5,bd] [13126702000,15014386315,3236305685,1473157200,184687053,2190053440,5135810000,45488029460,2618925120,5679129200,3482655360,709229360,335204880,rw,57068063360,21835586290,80],p [y,i,t,br,dp,e,d,l,c,ca,bs,B,g,b,o,N,bd] [23823736,508487111,rw,co,dR,cq,475727541,186794486,cm,ib,cr,cp,fr,e3,fp,lj,1]]
@[reducible] def c27:List FQ.C:=[p [i,t,br,cg,e,d,l,x,c,ca,bs,B,g,bG,b,o,bd] [5692464567,3182994417,202559115,f7,706173875,5939140201,2054739346,634190029,780880265,478865112,97519037,46090671,1624870423,rc,7846858712,1323738075,11],p [y,i,t,br,cJ,e,d,l,c,ca,bs,B,g,b,o,N,bd] [34305916,3159559166,r8,jO,dR,la,2854365246,wG,lf,rA,li,l3,tp,oI,z8,hV,6],p [i,t,br,eo,e,d,l,x,c,ca,bs,B,g,bG,b,o,bd] [5692464567,3182994417,202559115,f7,706173875,5939140201,2054739346,634190029,780880265,478865112,97519037,46090671,1624870423,rc,7846858712,1323738075,11],p [A,y,i,br,ep,j,e,l,W,c,ca,bs,B,bG,b,b5,bd] [25637780490,29413149120,8319481900,2946314400,61562351,4380106880,10271620000,89129188390,4006603220,11358258400,6965310720,1418458720,670409760,499717894,114136126720,42439925560,160],p [A,y,i,br,cR,e,d,c,ca,bs,B,g,b,o,N,bu,bd] [78157986,86888197,445422650,co,dR,cq,23689119,cm,ib,cr,cp,69557507,e3,42181839,lj,rY,1],p [A,y,i,br,er,j,e,l,W,c,ca,bs,B,bG,b,b5,bd] [170647126000,192416716300,44842279700,19151043600,184687053,28470694720,66765530000,587650641920,34046026560,73828679600,45274519680,9219981680,4357663440,yd,741884823680,282015751240,1040],p [A,i,br,eO,j,e,d,l,W,c,ca,bs,B,bE,b,b5,bd] [37525555915,19771342880,1841446500,76050553,2737566800,6419762500,37671323650,46552365265,45508013230,7098911500,4353319200,886536700,419006100,rY,71335079200,33459741820,cL],p [i,t,br,cg,e,d,l,x,c,ca,bs,B,g,bE,b,o,bd] [wx,608354394,dB,7604555,dw,1168728082,373588972,131602753,dy,lp,dz,dK,ei,3259095,iI,hY,2],p [A,i,t,br,cJ,j,e,d,W,c,ca,bs,B,b,N,bu,bd] [wG,3193865082,412692682,jO,dR,164254008,la,2922977078,468947916,lf,rA,li,l3,oI,hV,1086461000,6],p [A,i,t,br,dU,j,e,d,W,c,ca,bs,B,b,N,bu,bd] [2241533832,6387730164,825385364,iQ,dR,rM,jb,5845954156,937895832,jh,522398304,iC,j3,ze,hV,2607468000,12],p [A,y,i,br,eX,j,e,l,W,c,ca,bs,B,bE,b,b5,bd] [9845026500,12822408155,865610845,1104867900,76050553,1642540080,3851857500,37863906300,1964193840,4259346900,2611991520,531922020,251403660,rw,42801047520,18250631820,60],p [i,t,br,eo,e,d,l,x,c,ca,bs,B,g,bE,b,o,bd] [wx,608354394,dB,7604555,dw,1168728082,373588972,131602753,dy,lp,dz,dK,ei,3259095,iI,hY,2],p [A,y,i,br,ep,j,e,l,W,c,ca,bs,B,bE,b,b5,bd] [58309653470,76173943400,7475181660,6629207400,76050553,9855240480,23111145000,224901921210,10264151980,25556081400,15671949120,3191532120,1508421960,r8,256806285120,107982779860,360],p [A,i,t,br,cR,e,d,c,ca,bs,B,g,b,o,N,bu,bd] [78157986,t5,86888197,co,dR,cq,197465513,cm,ib,cr,cp,69557507,e3,42181839,lj,380243750,1],p [A,y,i,br,er,j,e,l,W,c,ca,bs,B,bE,b,b5,bd] [131267020000,170458438380,12048481620,14731572000,76050553,21900534400,51358100000,504852084000,26189251200,56791292000,34826553600,7092293600,3352048800,yd,570680633600,243341757600,800],p [y,t,br,cg,e,d,l,x,c,ca,bs,B,g,bE,b,o,bd] [wx,608354394,dB,7604555,dw,1168728082,373588972,1196224447,dy,lp,dz,dK,ei,3259095,iI,hY,2],p [em,A,i,t,br,e,eK,d,l,x,c,ca,bs,B,d3,b,bd] [4019733,113495908,396194970,600094263,co,cq,38239318,1267074112,28977806,315192056,cm,65693578,cr,cp,6843917,e3,1],p [Ai,br,r,e,c,h,bs,bB,qC,g,b,o,b5,J,gF,q,bd] [2311503520,hh,12000,gV,gX,f7,h6,gR,433287095,hf,ou,fZ,yK,2225204800,yK,jY,4],p [em,y,w,dN,bZ,br,e,d,c,h,bs,bB,g,fD,b,o,bd] [4109905620,201982962756,37288652268,332914627220,168512266420,8691627480,30301279000,88563405428,33506862280,1017737180,4184453224,1977708792,69721712696,59189543235,299412921556,56800397400,472],p [y,w,dN,bZ,br,e,d,c,bs,bB,g,fD,cK,b,o,q,bd] [2150964688,391081394,5305063120,2163667310,jO,la,377483064,lf,li,l3,tp,757800005,gq,3889023358,z8,305905160,6],p [y,w,dN,bZ,br,e,d,c,bs,bB,g,fD,bG,b,o,q,bd] [1184118844,rw,2924122810,810242405,fa,f4,514651032,gS,f5,f2,443146479,473956940,rc,1890193429,361019475,44316080,3],p [y,w,dN,i,bZ,br,e,d,c,bs,bB,g,fD,bE,b,o,bd] [818956616,202784798,1913203040,42880280,576373770,dB,dw,560373688,dy,dz,dK,ei,325024335,d0,1223916786,hY,2],p [y,br,r,e,c,fz,gd,bs,bB,fB,fD,d3,b,tF,J,cd,bd] [1216644788,hh,130311800,gV,gX,2424987844,hV,h6,gR,312631944,66430799,f7,ou,64315728,1008560012,3172165788,4],p [y,Dq,br,e,V,c,h,gd,bs,bB,fB,d3,b,J,cd,bh,bd] [876080944,82075004,fa,f4,452266603,gS,32577950,65000,f5,f2,433766355,13000,ro,792822656,876713944,9449014,3]]
@[reducible] def c28:List FQ.C:=[p [br,r,e,d,c,gd,bs,bB,fB,d3,qp,b,qo,bh,q,e7,bd] [co,521458200,cq,170309448,cm,lj,cr,cp,hJ,d0,16078932,e3,726610648,218952350,237730398,793041447,1],p [w,b1,dq,f,d,h,dr,dO,g,fD,lv,lE,gH,b,o,q,bM] [oM,436650433,co,cq,68645829,d0,530049131,cr,fr,121773480,h4,cp,cm,oZ,fp,515348289,1],p [NN,w,i,b1,bx,dq,zY,r,f,h,DB,dO,g,gH,b,iz,bM] [375087992,jk,36957628,217692280,fZ,dB,6776833,66359312,dw,fO,dK,dz,hd,dy,iG,309922278,2],p [fE,bp,w,b1,f,l,c,h,g,Al,Am,An,b,o,J,ba,bM] [225950254,qM,oM,94145298,cq,169661981,cm,d0,fr,cr,cp,co,oZ,fp,273859306,172843154,1],p [fE,cs,bp,w,i,j,f,c,h,lF,Al,Am,An,b,b0,q,bM] [225950254,273859306,qM,oM,94145298,gn,cq,cm,d0,h4,cr,cp,co,oZ,ei,78697856,1],p [jD,fE,DJ,w,b1,dq,f,bm,c,h,cP,jE,DK,b,J,b0,bM] [-6776833,451900508,339323962,jk,188290596,dB,dw,dz,dy,fO,hd,dK,345686308,iG,547718612,hf,2],p [jD,fE,DJ,w,b1,dq,j,f,bm,c,h,jE,DK,b,J,b0,bM] [-6776833,451900508,339323962,jk,188290596,dB,hd,dw,dz,dy,fO,dK,345686308,iG,547718612,hf,2],p [ct,tY,A,cj,bk,j,d,l,V,bw,bt,DM,Aq,Uh,b,gj,bg] [-37421831607,1597375528,48665460200,112637973636,6824070920,24548323524,112537997092,40677931784,48844661192,4595307320,4091385208,1901247768,11103614368,2396388680,42955348772,59256581528,124],p [ct,tY,A,y,cj,bk,j,d,l,V,bw,bt,Ui,Aq,b,gj,bg] [-716511273,jS,hM,1901247768,1916226972,dY,e4,2219654788,1741505360,dX,dW,dV,oa,jS,ef,1175535752,4],p [df,A,y,Uj,ds,bk,j,bm,d,V,bw,bt,Ul,DN,b,w0,bg] [-1147022081,r2,1165928834,165298980,2726243830,dY,e4,398995100,2689761894,dX,dW,dV,ld,23617986,ef,3174301374,4],p [df,A,y,bk,j,d,W,V,h,bw,bt,DN,b,dt,Um,q,bg] [-2883116123,3704728440,3359736324,oy,lW,604570434,2011846200,rt,rx,om,oj,fb,2078484618,5484085206,6330526326,995664722,6],p [ct,y,Ar,cj,bk,j,d,l,V,bw,bt,bl,Up,b,b5,bI,bg] [fG,238686788,154127594,5040683856,dY,e4,2415051160,2932201742,dX,dW,dV,hQ,fb,ef,872549268,hM,4],p [df,i,ds,bk,As,j,d,l,x,V,bw,bt,bl,b,dt,bI,bg] [fG,iD,5348939044,dY,fb,e4,3904110804,r2,2608891760,dX,dW,dV,hQ,ef,ej,hM,4],p [df,A,i,ds,bk,jG,j,d,W,x,V,h,bw,bt,b,dt,bg] [fG,xG,iD,y2,dY,fb,e4,5457984244,r2,1692946240,dX,oa,dW,dV,ef,ej,4],p [ct,i,Ar,cj,bk,hz,j,d,l,x,V,bw,bt,bl,b,bI,bg] [fG,iD,846441120,3656056804,dY,fb,e4,1646934484,1623377840,916009520,dX,dW,dV,hQ,ef,hM,4],p [df,A,i,ds,bk,w1,j,d,W,x,V,h,bw,bt,b,dt,bg] [gI,ik,l7,zp,eI,f6,ev,16373952732,4023692400,5643132800,eF,t1,eE,eC,fV,wH,12],p [df,A,i,ds,bk,qH,j,d,W,x,V,h,bw,bt,b,dt,bg] [gI,ik,l7,wt,eI,r5,ev,18631129052,4023692400,6771720960,eF,t1,eE,eC,fV,ej,12],p [ct,cj,bk,At,j,l,x,V,bw,bt,bl,jH,b,gj,b5,bI,bg] [fm,19078830880,dv,213779293,dC,17818514560,2302045845,dJ,dI,dH,jj,68367747,fc,2196444580,4188825340,jc,20],p [df,i,ds,bk,As,j,l,x,V,bw,bt,bl,b,dt,w0,bI,bg] [fG,iD,3396883642,dY,fb,e4,r2,656836358,dX,dW,dV,hQ,ef,ej,1952055402,hM,4],p [df,A,ds,bk,jG,w2,j,l,W,V,h,bw,bt,b,dt,cn,bg] [fm,12594584890,4346453060,dv,4338026,277809014,dC,5310690190,7197134180,dJ,je,dI,dH,fc,8377650680,2402139270,20],p [ct,A,i,cj,bk,hz,j,l,V,bw,bt,bl,jH,b,cn,bI,bg] [fG,22973878,546941976,y2,dY,f6,e4,3011139162,dX,dW,dV,1776229682,f6,ef,894972362,1608210250,4],p [df,i,ds,bk,w1,j,d,l,V,bw,bt,bl,b,dt,cn,bI,bg] [gI,l7,zp,eI,f6,ev,1555038972,ik,eF,eE,eC,ih,fV,wH,1766324080,ft,12],p [df,i,ds,bk,qH,j,d,l,V,bw,bt,bl,b,dt,cn,bI,bg] [gI,l7,wt,eI,r5,ev,3812215292,ik,eF,eE,eC,ih,fV,ej,637735920,ft,12],p [ct,A,cj,bk,Au,j,l,V,bw,bt,bl,jH,b,b5,cn,bI,bg] [fm,4216934210,12724103740,dv,213779293,dC,17877166210,dJ,dI,dH,4779083590,68367747,fc,4188825340,4111332945,3938986430,20]]
@[reducible] def c29:List FQ.C:=[p [df,i,ds,bk,jG,w2,j,l,V,bw,bt,bl,b,dt,cn,bI,bg] [-26377193025,25189169780,72110604860,5503283000,1281148619,129586581,19797035100,64337205620,39390855800,3705893000,3299504200,44980089000,34641410300,16699083620,24605281240,40779603200,cL],p [df,i,ds,bk,qH,j,l,V,bw,bt,bl,b,dt,w0,cn,bI,bg] [gI,l7,8497768686,eI,r5,ev,ik,eF,eE,eC,ih,fV,ej,1906107646,2543843566,ft,12],p [ct,A,i,cj,bk,Av,j,l,V,bw,bt,bl,jH,b,cn,bI,bg] [fG,22973878,546941976,y2,dY,f6,e4,3011139162,dX,dW,dV,1776229682,f6,ef,894972362,1608210250,4],p [ct,A,cj,bk,Aw,j,l,V,bw,bt,bl,jH,b,b5,cn,bI,bg] [fm,4874716650,12066321300,dv,32889122,dC,16890492550,dJ,dI,dH,4121301150,84812308,fc,3859934120,3864664530,3281203990,20],p [df,i,ds,bk,jG,j,d,l,V,bw,bt,bl,b,dt,cn,bI,bg] [fG,iD,y2,dY,fb,e4,518346324,xG,dX,dW,dV,hQ,ef,ej,776872720,hM,4],p [ct,A,cj,bk,Ax,j,l,V,bw,bt,bl,jH,b,b5,cn,bI,bg] [-10550877210,8433868420,25448207480,2201313200,30539899,7918814040,34532736460,15756342320,1482357200,1319801680,9558167180,197815292,13856564120,7156054720,8528064880,7877972860,40],p [df,i,ds,bk,jG,j,l,V,bw,bt,bl,b,dt,w0,cn,bI,bg] [fG,iD,2832589562,dY,fb,e4,xG,dX,dW,dV,hQ,ef,ej,259173162,1036045882,hM,4],p [ct,A,cj,bk,r,j,d,W,V,h,bw,bt,jH,b,zV,q,bg] [fG,rT,834586404,dY,1710234344,e4,2089571868,rT,dX,oa,dW,dV,fb,ef,1692882240,846377120,4],p [ct,A,y,Ar,cj,bk,j,d,V,bw,bt,bl,Uq,b,gj,bI,bg] [fG,1623377840,iD,846441120,2544756748,dY,e4,2671090052,dX,dW,dV,175825720,fb,ef,1111300056,7806288,4],p [ct,cj,bk,At,j,d,l,x,V,bw,bt,bl,jI,b,b5,bI,bg] [-10550877210,45285260800,2201313200,495926333,7918814040,12887843140,35637029120,14808239345,15756342320,1482357200,1319801680,17992035600,68367747,13856564120,10428683090,16311841280,40],p [df,A,ds,bk,jG,w2,j,d,l,W,V,h,bw,bt,b,dt,bg] [fm,14996724160,4346453060,dv,4338026,277809014,dC,4804278540,2908550920,12001412720,dJ,je,dI,dH,fc,8377650680,20],p [ct,y,cj,bk,hz,j,d,l,x,V,bw,bt,bl,jI,b,bI,bg] [wd,wv,38523742604,xE,yx,zi,13037632604,xP,11295966776,xg,xb,x2,xq,hP,x8,xh,44],p [df,y,ds,bk,w1,j,d,l,x,V,bw,bt,bl,b,dt,bI,bg] [gI,l7,zp,eI,f6,ev,1555038972,ik,1567384088,eF,eE,eC,ih,fV,wH,ft,12],p [df,y,ds,bk,qH,j,d,l,x,V,bw,bt,bl,b,dt,bI,bg] [gI,l7,wt,eI,r5,ev,3812215292,ik,2695972248,eF,eE,eC,ih,fV,ej,ft,12],p [ct,A,cj,bk,Au,Ur,j,d,l,V,bw,bt,bl,b,b5,bI,bg] [fm,6619073480,12724103740,dv,213779293,68367747,dC,4804278540,15475026940,dJ,dI,dH,2376944320,fc,4188825340,1536847160,20],p [df,y,ds,bk,jG,w2,j,l,x,V,bw,bt,bl,b,dt,bI,bg] [-26377193025,25189169780,72110604860,5503283000,1281148619,129586581,19797035100,64337205620,583888540,39390855800,3705893000,3299504200,44980089000,34641410300,16699083620,40779603200,cL],p [ct,y,cj,bk,hz,j,l,x,V,bw,bt,bl,jI,b,gj,bI,bg] [wd,wv,32004926302,xE,yx,zi,xP,4777150474,xg,xb,x2,xq,hP,x8,6518816302,xh,44],p [ct,i,cj,bk,Av,j,d,l,V,bw,bt,bl,jI,b,gj,bI,bg] [wd,wv,37758490204,xE,yx,zi,11507127804,xP,xg,xb,x2,xq,hP,x8,765252400,xh,44],p [ct,A,cj,bk,Aw,j,l,V,bw,bt,bl,jI,b,b5,ba,bI,bg] [-131885965125,125260408570,298265540180,27516415000,991852666,98985175500,371444346820,196954279000,18529465000,16497521000,99640036430,1102560004,173207051500,127878906960,67780428530,78637607430,500],p [df,y,ds,bk,As,j,d,l,x,V,bw,bt,bl,b,dt,bI,bg] [fG,iD,5348939044,dY,fb,e4,3904110804,r2,3720127816,dX,dW,dV,hQ,ef,ej,hM,4],p [ct,i,cj,bk,hz,j,d,l,x,V,bw,bt,bl,jI,b,bI,bg] [wd,wv,38523742604,xE,yx,zi,13037632604,xP,765252400,xg,xb,x2,xq,hP,x8,xh,44],p [df,y,i,ds,bk,w1,j,d,l,V,bw,bt,bl,b,dt,bI,bg] [gI,1766324080,1567384088,zp,eI,f6,ev,1555038972,ik,eF,eE,eC,ih,fV,wH,ft,12],p [df,y,i,ds,bk,qH,j,d,l,V,bw,bt,bl,b,dt,bI,bg] [gI,637735920,2695972248,wt,eI,r5,ev,3812215292,ik,eF,eE,eC,ih,fV,ej,ft,12],p [ct,A,cj,bk,Ax,j,l,V,bw,bt,bl,jI,b,b5,ba,bI,bg] [-137161403730,109640289460,330826697240,28617071600,495926333,102944582520,395427165220,204832450160,19270643600,17157421840,124256173340,1384707044,180135333560,130613616840,77236243800,102413647180,520]]
@[reducible] def c30:List FQ.C:=[p [ct,cj,bk,At,j,d,l,x,V,bw,bt,bl,hA,b,b5,bI,bg] [fm,22186845420,dv,236568542,dC,5760244100,18730084520,6435576590,dJ,dI,dH,jj,45578498,fc,lk,jc,20],p [ct,y,cj,bk,hz,j,d,l,x,V,bw,bt,bl,hA,b,bI,bg] [fm,lk,18280284020,dv,rk,dC,8234672420,qY,6327242840,dJ,dI,dH,jj,g9,fc,jc,20],p [ct,A,cj,bk,Au,j,d,l,V,bw,bt,bl,hA,b,b5,bI,bg] [fm,7758535930,12724103740,dv,236568542,dC,7083203440,15702919430,dJ,dI,dH,1237481870,45578498,fc,lk,397384710,20],p [ct,y,cj,bk,hz,j,l,x,V,bw,bt,bl,hA,b,gj,bI,bg] [fm,lk,14162947810,dv,rk,dC,qY,2209906630,dJ,dI,dH,jj,g9,fc,4117336210,jc,20],p [ct,i,cj,bk,Av,j,d,l,V,bw,bt,bl,hA,b,gj,bI,bg] [fm,lk,17509221460,dv,rk,dC,6692547300,qY,dJ,dI,dH,jj,g9,fc,771062560,jc,20],p [ct,A,cj,bk,Aw,j,l,V,bw,bt,bl,hA,b,b5,ba,bI,bg] [-100233333495,94315862510,227563858540,20912475400,709705626,75228733380,292441255620,149685252040,14082393400,12538115960,76608475690,1102560004,131637359140,105567425320,59010533710,60646629650,380],p [ct,i,cj,bk,hz,j,d,l,V,bw,bt,bl,hA,b,gj,bI,bg] [fm,lk,17509221460,dv,rk,dC,6692547300,qY,dJ,dI,dH,jj,g9,fc,771062560,jc,20],p [ct,A,cj,bk,Ax,j,l,V,bw,bt,bl,hA,b,b5,ba,bI,bg] [-105508772100,84338684200,254482074800,22013132000,354852813,79188140400,316424074020,157563423200,14823572000,13198016800,95581671800,1384707044,138565641200,111123605600,68466348980,78779728600,bn],p [ct,i,cj,bk,hz,j,d,l,x,V,bw,bt,bl,hA,b,bI,bg] [fm,lk,18280284020,dv,rk,dC,8234672420,qY,771062560,dJ,dI,dH,jj,g9,fc,jc,20],p [ct,tY,A,y,cj,bk,l,V,ec,bw,tX,Aq,DQ,b,gj,ba,bg] [-2233543535,275569161,5523625254,7509952198,886021417,eI,970927022,eF,ev,eE,eC,275569161,21002429,fV,9019339625,2489385022,12],p [tY,A,y,cQ,cj,bk,j,l,V,bw,tX,Us,DQ,b,gj,ba,bg] [551138322,10220543025,15019904396,551138322,2323181156,1320787920,4751288424,1390715722,9453805392,889414320,791881008,4467087070,ld,8313938472,18589817572,5254339205,24],p [lH,bk,bj,r,j,V,fz,gd,bt,lC,DM,b,J,cd,q,Uy,bg] [141073520,oS,oE,399343882,ol,i8,1566221141,141073520,ox,335307700,f6,oB,1694103795,2183675881,913998201,70853958,1],p [UC,i,bx,bj,r,e,c,h,ec,bo,DU,hB,b,cd,q,bQ] [ox,1285295656,408808139,oS,1123614206,ol,f6,ld,1366884379,oE,zl,i8,oB,ha,1390374421,1],p [ed,i,bx,bj,UF,e,c,h,ec,bo,eN,bl,DU,hB,b,q,bQ] [xo,1940177400,10536369884,eI,ha,ev,rP,rU,20328961676,eE,eC,129425738,lZ,eF,xy,16684493052,12],p [DW,ly,ed,i,bx,r,e,f,c,h,bo,eN,hB,b,DX,q,bQ] [iA,7570565752,xo,1681325924,10795221360,12499544448,ev,eI,rP,t1,eE,eC,eF,xy,5187830172,9113927300,12],p [f0,eZ,d2,r,e,V,c,h,w7,dL,w8,w9,b,I0,J,ba,bQ] [826227739,iA,899559780,329133191,ol,i8,f6,ld,ox,21000,oE,oS,oB,ha,1694103795,490814641,1],p [f0,eZ,I1,ed,e,d,V,c,h,w7,w8,I2,w9,b0,q,ba,bQ] [2478683217,606103695,3253003299,1039242309,ll,1218200911,1181725674,g9,jU,lr,jQ,535885765,jX,xO,3150193148,1020930115,3],p [f0,cs,eZ,ed,r,e,V,c,h,w7,A3,w8,w9,b,b0,q,bQ] [2478683217,3119136821,iA,ha,2704554631,ll,1181725674,g9,jU,lr,eB,jQ,jX,t7,xO,981524282,3]]
@[reducible] def c31:List FQ.C:=[p [Ia,fl,w,U,bb,r,j,f,b7,d,h,bN,b9,AE,du,b,q,bc] [fY,g0,oH,205121395,fN,rR,ia,cL,310816870,227416842,cz,664216022,fS,63941963,eT,r7,t3,1],p [qK,wc,fl,U,r,j,f,M,b7,h,bN,b9,bX,du,b,J,tt,bc] [132567717,1012937306,1246924688,tl,1565978514,rd,bn,ja,426439108,jN,1023207344,jW,iN,iZ,1191537646,1573210384,1045329942,4],p [qK,ff,cs,fl,w,r,j,f,M,h,bN,b9,bX,du,b,b0,q,bc] [qV,qR,-22295447,g0,oH,rR,ia,cL,fN,cz,664216022,fS,fY,eT,r7,eS,t3,1],p [bC,wc,i,U,bx,bb,r,j,f,b9,bX,Ic,du,b,iz,q,zy,bc] [f8,275716258,2166625044,f8,1065960048,cV,2815003220,gw,bA,cW,cX,y1,cS,d5,735321016,698494592,xv,2],p [bp,w,i,bx,gb,f,M,c,h,bN,AO,g,cO,b,AQ,bh,q,bc] [593811556,gk,wu,y0,eu,ch,et,eR,fL,7557069448,ey,gU,oq,oh,oq,xJ,l6,6],p [bp,w,i,bx,f,bm,c,h,bN,AR,it,g,cO,b,AT,bh,q,bc] [593811556,gk,wu,y0,ch,eu,eR,fL,7557069448,ey,et,gU,oq,oh,oq,xJ,l6,6],p [bp,w,i,bx,f,c,h,bN,tu,it,g,qb,cO,b,AV,bh,q,bc] [593811556,gk,wu,y0,ch,eR,fL,7557069448,eu,et,gU,ey,oq,oh,oq,xJ,l6,6],p [Ie,w,bx,d2,r,f,h,qc,eU,g,fg,cO,du,B0,qd,b,q,bc] [gQ,585145881,602085445,999468446,28525138,cN,fd,662682960,697390637,gM,x5,441416121,rD,he,gK,1092504810,544231990,3],p [B3,z,w,U,cE,bb,r,b4,f,d,c,h,bN,b9,jp,g,q,bc] [rN,qN,xB,g1,wq,he,yv,yO,cN,yQ,rD,fd,1714781664,gK,gQ,gM,yF,3],p [zz,z,cE,gb,r,b4,j,f,M,b7,d,c,h,bN,eV,b0,q,bc] [qV,qR,oH,fS,68659602,273807793,ia,cL,fN,99425920,22295447,eT,cz,yL,fY,eS,98054467,1],p [zz,z,w,gb,r,f,M,d,c,h,cP,bN,eJ,eV,b,bh,q,bc] [qV,qR,oH,fS,rR,cL,fN,22295447,eT,cz,ia,yL,g0,fY,r7,eS,t3,1],p [fh,bv,z,B5,bb,r,j,f,bm,c,h,hp,b,tw,J,b0,q,bc] [AI,3854960364,gk,4165123450,cV,2350984170,gw,bA,cW,cS,f8,cX,d5,gk,h2,hG,ws,2],p [fh,z,w,bb,r,j,f,bm,d,c,h,qf,bN,hp,b,b0,q,bc] [qV,qR,oH,fN,rR,ia,cL,fS,22295447,eT,cz,g0,yL,fY,r7,eS,t3,1],p [fh,z,bC,w,i,bb,b4,j,f,bm,d,c,bN,hp,zA,b0,q,bc] [925831337,-2689536873,cz,2156556849,152268042,fN,1597339952,ia,cL,fS,4417743245,eT,4918791104,fY,2716998260,eS,5921101945,1],p [fh,bv,ff,cs,z,Iq,bb,r,j,f,bm,c,h,hp,b,b0,q,bc] [AI,3854960364,gk,h2,gk,4165123450,cV,2350984170,gw,bA,cW,cS,f8,cX,d5,hG,ws,2],p [fh,z,w,bb,r,f,bm,d,c,h,cP,bN,eJ,hp,b,bh,q,bc] [qV,qR,oH,fN,rR,cL,fS,22295447,eT,cz,ia,yL,g0,fY,r7,eS,t3,1],p [el,bv,z,bi,bC,i,U,j,f,M,b7,c,b9,hp,b,q,bH,bc] [-2134259225,11648380240,13096188222,5246988298,384459418,12990025236,2871699530,570590216,1400,264215266,157536560,1296709876,485609544,655058544,7829036558,1572487652,1787707574,14],p [z,bb,r,f,b7,c,bN,b9,bX,dM,ck,zC,b,J,b0,q,B9,bc] [-4894836870,cV,4987277322,bA,5169450740,cS,8869108456,cW,cX,744276367,f8,138178208,d5,h2,957857046,754519754,9657400850,2],p [bv,z,bi,bC,b1,bb,f,x,c,b9,bX,gC,dM,ck,b,J,b0,bc] [9516289468,9313276452,2967989822,103633656,2129196324,et,ch,1034270750,eR,eu,ey,2873571138,1403759853,61134666,iY,7733327274,3080838450,6],p [bv,z,bi,bC,ty,b1,bb,f,c,b9,bX,Iw,dM,b,J,b0,cn,bc] [9475694248,9741460950,3192230876,fL,3362648466,7631558100,et,ch,eR,eu,ey,gU,914682525,iY,2230965498,y7,7361959774,6],p [bv,z,bi,bC,zF,ty,bb,f,c,b9,bX,dM,ck,zC,fy,J,b0,bc] [544295067640,589933089570,188581008284,2808781128,80012835506,110383830294,4869109902,25800,23896510572,8949090168,12071793168,73541402319,4276256718,6589864320,144277959426,424088514714,129181121190,258],p [bv,z,bi,hq,zF,bb,f,c,b9,bX,qi,dM,ck,zC,b,J,b0,bc] [4461759764,4762563980,1495983370,499327212,1422964246,cV,bA,cS,cW,cX,z2,744276367,f8,138178208,1617761006,h2,957857046,2],p [bv,z,bC,qj,bb,r,f,c,b9,bX,zH,dM,b,Iy,J,b0,q,bc] [5173106940,xv,f8,5263578930,cV,648378176,bA,cS,cW,cX,gw,y1,d5,2071348054,h2,qT,974210850,2],p [bv,z,bi,bC,jr,b1,bb,f,c,b9,bX,zH,dM,b,J,b0,cn,bc] [1664054320,xv,877263155,f8,560441411,1983411289,cV,bA,cS,cW,cX,gw,y1,d5,1304096577,qT,2080358984,2]]
@[reducible] def c32:List FQ.C:=[p [bv,z,bi,bC,jr,bb,f,c,b9,bX,zH,dM,hs,fy,J,b0,q,bc] [1664054320,xv,877263155,f8,560441411,cV,bA,cS,cW,cX,gw,y1,864977495,d5,h2,qT,96947695,2],p [bv,z,bi,qe,zF,bb,f,c,b9,bX,qi,dM,ck,zI,fy,J,b0,bc] [4461759764,4762563980,1495983370,1617761006,1422964246,cV,bA,cS,cW,cX,z2,744276367,f8,138178208,d5,h2,957857046,2],p [gD,bv,z,hq,ls,bb,f,c,b9,bX,ck,zI,b,J,b0,q,zQ,bc] [2533095587,8605174616,2461456740,33033921384,32944814300,x7,800,zc,xT,yi,492291348,1643113840,37507656560,13150031464,3286227680,1655077756,272600252,8],p [gD,bv,hq,jr,ls,bb,f,c,b9,bX,qi,ck,zI,b,J,b0,q,bc] [223182314,460282642,2493638661,137306935,2381281990,fN,cL,eT,fS,fY,66136445,cz,69089104,3052855558,1643753933,478928523,311123432,1],p [gD,bv,z,bC,jr,ls,bb,f,c,b9,bX,Bd,fy,J,b0,q,zQ,bc] [47312219655,17050464760,-48549815228,13877671856,62427487084,397014372460,4680384712,24800,22970289232,8602226208,11603894208,10107598112,138685790456,407650975384,132395121656,113734897520,7067247880,248],p [gD,bv,z,hq,ls,bb,f,c,b9,bX,ck,IG,b,J,b0,q,zQ,bc] [2533095587,8605174616,2461456740,33033921384,32944814300,x7,800,zc,xT,yi,492291348,1643113840,37507656560,13150031464,3286227680,1655077756,272600252,8],p [gD,bv,bC,hq,jr,ls,IJ,b1,bb,f,c,b9,bX,qi,b,J,b0,bc] [113336766,460282642,cz,342602300,cz,1063135414,ia,18413212,fN,cL,eT,fS,fY,505518637,901819197,1625340721,eS,1],p [bv,z,bi,bC,jr,Be,bb,f,c,b9,bX,Bd,dM,fy,J,b0,q,bc] [176999401520,230392122024,99253593115,4160568717,71529226038,2594932485,4642639674,24600,22785044964,8532853416,11510314416,10026085224,32312118555,137567356662,404363467518,131327419062,23169273920,246],p [gD,bv,hq,jr,ls,Be,bb,f,c,b9,bX,qi,ck,b,J,b0,q,bc] [136820934,460282642,1664569413,50945555,1344945430,17272276,fN,cL,eT,fS,fY,411581965,10189111,2223786310,1643753933,513473075,52039292,1],p [gD,bv,z,tB,bb,r,f,c,b9,bX,hr,ck,zS,b,J,bh,IN,bc] [24422729655,148941626600,34905903640,415947873140,1887251900,411268939544,10000,9262213400,3468639600,4678989600,8275388780,6981180728,23849078512,55921689700,164375393300,39422768244,4235042028,cL],p [bv,z,b1,bb,f,d,c,b9,bX,gC,hr,dM,ck,zS,b,IO,bh,bc] [45193237680,lS,29193472692,x7,800,16043441228,zc,xT,yi,12554518916,9828516396,10774800853,219691096,552712832,4473735176,31190781540,3831428184,8],p [gD,bv,z,tB,bb,r,f,c,b9,bX,gC,ck,zS,b,J,bh,q,bc] [755422321,2939586048,549227740,8975900220,ja,9974554644,bn,iZ,jW,iN,1363001260,jN,276356416,2236867588,6575015732,1915714092,146038248,4],p [gD,bv,z,bC,tB,bb,r,f,c,eJ,b9,bX,gC,ck,b,J,bh,bc] [141111195,564138762,51928060,17272276,1500284682,fN,1129128857,cL,eT,16289771,fS,fY,446348981,10189111,559216897,1643753933,513473075,1],p [bv,z,bC,IW,i,b1,bb,f,c,b9,bX,hr,dM,ck,b,J,bh,bc] [17839142328,682178310,172722760,7757275052,2076170706,1472489834,188725190,1000,926221340,346863960,467898960,2967989822,2339599755,101891110,5592168970,12888878790,5134730750,10],p [bv,z,i,bb,ht,f,d,c,b9,bX,g,dM,fi,b,o,q,IZ,bc] [22031034224,10555234470,14149363806,cV,6626580190,bA,10861855940,cS,cW,cX,eS,4123702907,392865428,d5,g1,7655713814,730808082,2],p [bv,z,bi,qj,bb,r,f,c,b9,bX,g,dM,gE,fi,fy,o,J,bc] [6259758822,4733125179,1261905526,1761182121,ja,50001120,bn,iZ,jW,iN,hG,939324994,398180861,f8,2236867588,qT,6176834871,4],p [bv,z,hq,qj,J0,bb,ht,f,c,b9,bX,g,dM,b,o,J,q,bc] [2387762824,z9,2350984170,1964327140,f8,cV,z9,bA,cS,cW,cX,eS,195048627,3469417964,g1,h2,1762732394,2],p [bv,ff,cs,z,i,bb,j,f,c,b9,bX,dM,fi,b,b0,q,bH,bc] [2542818704,536512840,-4287517768,811126710,556920394,cV,gw,bA,cS,cW,cX,469662497,cz,d5,hG,ws,1754526310,2],p [gD,bv,z,tB,bb,r,f,b7,c,b9,bX,g,ju,fy,o,J,q,bc] [1576981087,956258616,-1363001260,13822524300,x7,13657980760,800,264545780,zc,xT,yi,2461456740,jN,4473735176,2135405188,15346942424,8510356416,8],p [bv,z,bi,i,b1,bb,f,d,c,b9,bX,g,dM,hu,hv,b,o,bc] [12022278032,16332193830,5850951370,2561251094,11398785268,et,ch,4097512764,eR,eu,ey,rj,2232829101,2044501890,fL,iY,1601553891,6],p [bv,z,bi,b1,bb,f,d,c,b9,bX,g,dM,hu,hv,b,o,q,bc] [12022278032,16332193830,5850951370,13960036362,et,ch,4097512764,eR,eu,ey,rj,2232829101,2044501890,fL,iY,1601553891,2561251094,6],p [bv,z,bi,bC,i,U,bb,j,f,b7,c,b9,bX,Bq,b,q,bH,bc] [11648380240,13096188222,5246988298,384459418,12990025236,2871699530,264215266,570590216,1400,157536560,1296709876,485609544,655058544,2134259225,7829036558,1572487652,1787707574,14],p [tC,z,e6,w,U,cE,bb,r,b4,f,d,h,b9,eV,g,J4,q,bc] [-1992648066,qN,-277866402,xB,g1,wq,he,yv,yO,cN,yQ,fd,gK,gQ,gM,rN,yF,3],p [J5,tC,z,e6,w,U,cE,r,b4,f,M,d,h,b9,eV,g,q,bc] [rN,-1992648066,qN,-277866402,xB,g1,wq,yv,yO,cN,he,yQ,fd,gK,gQ,gM,yF,3]]
@[reducible] def c33:List FQ.C:=[p [tC,z,e6,bi,bC,i,U,bb,j,f,b7,b9,eV,J6,b,q,bH,bc] [10351670364,13096188222,-1296709876,5246988298,384459418,12990025236,2871699530,264215266,570590216,1400,157536560,485609544,655058544,2134259225,7829036558,1572487652,1787707574,14],p [jv,z,w,U,cE,bb,r,b4,f,d,h,b9,eV,cf,g,J7,q,bc] [-1900025932,qN,xB,g1,wq,he,yv,yO,cN,yQ,fd,gK,gQ,eT,gM,rN,yF,3],p [jv,z,w,gb,r,j,f,M,b7,h,eV,Ja,cf,b,J,b0,bH,bc] [900817436,-147393111,585145881,gK,1763432715,gM,cN,he,147393111,fd,gQ,1543700436,eT,1092504810,219671163,rj,592751778,3],p [Br,jv,z,w,gb,r,f,M,d,h,cP,eJ,eV,cf,b,bh,q,bc] [rN,-1900025932,qN,1249537035,gK,1027402185,cN,he,66886341,fd,gM,1547814795,gQ,eT,428113656,rj,1543700436,3],p [Br,jv,ff,cs,z,gb,r,j,f,M,h,eV,cf,b,b0,q,bH,bc] [-585145881,2864145656,236469170,-6797970202,236469170,eu,2887829060,gU,ch,et,fL,ey,cS,iY,l9,l6,4165123450,6],p [jv,z,bi,bC,i,U,bb,j,f,b7,b9,eV,Jb,cf,b,q,bH,bc] [32351720968,39288564666,15740964894,1153378254,38970075708,8615098590,792645798,1711770648,4200,472609680,1456828632,1965175632,6402777675,1296709876,23487109674,4717462956,5363122722,42],p [z,bi,w,U,cE,bb,r,f,h,b9,eV,g,zU,du,b,q,bH,bc] [-275392310,1186223691,641925329,2135405188,1698658195,iR,3809239921,bV,yb,j0,j5,t0,883753288,227712320,2671361045,3289919858,2056826978,12],p [w,b1,fA,bb,r,f,b7,x,h,bN,b9,g,lu,fk,du,b,o,bF] [590482260,1031757946,814504264,es,1524182310,bA,814504264,673032224,j6,2279787482,eD,fw,ez,789831006,eH,79187376,hi,2],p [w,b1,fA,bb,r,b4,f,b7,x,h,bN,b9,g,jw,lu,du,o,bF] [7484484612,3998931412,12884028676,lO,12874372836,787788252,dP,12884028676,13048970288,oU,16479226772,oJ,tr,1974577515,ov,oP,8309224870,20],p [w,fA,U,bb,r,f,b7,x,h,cP,bN,b9,lu,fk,du,b,J,bF] [885723390,1221756396,fw,fJ,738636546,cN,307577759,ry,ek,fq,3419681223,g4,fW,1184746509,il,118781064,633458282,3],p [w,fA,U,bb,r,b4,f,b7,d,x,h,cP,bN,b9,jw,lu,du,bF] [xz,38652086028,ri,y9,xL,xC,6000,xs,yT,yE,xe,xI,49437680316,wP,5923732545,zg,x6,60],p [bp,w,b1,bx,gb,r,f,M,c,h,bN,Bv,g,cO,b,AQ,bh,bF] [wl,jm,oQ,qZ,hH,oG,ch,i3,hK,iL,8604023524,io,op,i2,jL,i2,yj,6],p [bp,w,b1,bx,r,f,bm,c,h,bN,eV,it,g,cO,b,AT,bh,bF] [wl,jm,oQ,qZ,oG,ch,hH,hK,iL,8604023524,io,i3,op,i2,jL,i2,yj,6],p [bp,w,b1,bx,r,f,c,h,bN,tu,it,g,qb,cO,b,AV,bh,bF] [wl,jm,oQ,qZ,oG,ch,hK,iL,8604023524,hH,i3,op,io,i2,jL,i2,yj,6],p [bp,tH,w,b1,bx,r,f,h,qc,g,cO,du,B0,qd,b,Ju,bh,bF] [wl,io,jm,oQ,qZ,oG,ch,iL,756820290,op,i2,hK,i3,hH,jL,2335139803,yj,6],p [bp,e6,tH,w,b1,r,j,f,W,h,qc,eU,dL,gf,hw,qd,b,bF] [wh,-746677989,fW,ie,ry,2383795501,fq,cN,3080018235,ek,378410145,309730096,2911277073,fJ,280793097,g4,lh,3],p [jv,bp,tH,w,b1,r,j,f,W,h,cf,eU,dL,gf,hw,qd,b,bF] [-129517482,wh,fW,ie,ry,2383795501,fq,cN,3080018235,ek,ru,309730096,2911277073,fJ,280793097,g4,lh,3],p [bp,tH,w,b1,d2,r,j,f,x,h,g,zU,gf,cO,du,qd,b,bF] [wh,fW,ie,y6,2659420975,2693525597,83326757,cN,2039960783,ek,41557468,378410145,fJ,280793097,368267844,g4,lh,3],p [qK,z,w,b1,U,jo,b4,j,f,M,b7,d,c,h,bN,b9,hp,bF] [1874220676,-5161375759,4837679696,oQ,gm,6480835781,2828670788,op,ch,i3,3333018485,16112385610,hK,iL,6042746366,hH,io,6],p [B3,z,w,U,bb,r,b4,j,f,b7,d,x,c,h,bN,Jx,b9,bF] [2890267599,-19326043014,11226726918,tr,1621405860,13313162136,1181682378,1248842250,3000,10184256644,3143389252,25571852550,7466779890,847670850,17252060268,432719280,644334570,30],p [zz,z,w,U,gb,r,b4,j,f,M,b7,d,x,c,h,bN,eV,bF] [2890267599,-19326043014,11226726918,tr,644334570,13313162136,1181682378,1248842250,3000,1621405860,10184256644,3143389252,25571852550,7466779890,847670850,17252060268,432719280,30],p [fh,z,Jz,U,cE,bb,b4,j,f,bm,b7,d,c,h,bN,jp,JA,bF] [2996036013,-15298776621,6942428850,gr,4699334289,648562344,5380650762,499536900,bV,257733828,6942727784,2091929788,2986711956,339068340,22037542938,173087712,14928075309,12],p [fh,bv,z,b1,bb,r,j,f,bm,x,c,h,jp,Bw,b,tw,b0,bF] [-90769862,1670276708,ie,1696843493,54046862,2928453438,41628075,cL,21477819,1026672745,ru,eh,14423976,1871121153,yc,ie,fw,1],p [fh,z,w,b1,bb,r,b4,j,f,bm,x,c,h,qf,bN,jp,b0,bF] [963422533,-6442014338,3742242306,1999465706,yG,6437186418,393894126,416280750,1000,xw,6524485144,xH,iV,oY,5750686756,x1,tr,10]]
@[reducible] def c34:List FQ.C:=[p [fh,z,bC,w,i,bb,b4,j,f,bm,d,c,bN,jp,zA,b0,q,bF] [2210055893,-6668059898,j6,5009236794,197531370,es,4339567158,lo,bA,eD,10116220272,eH,11909451412,ez,6724571288,gm,11687841016,2],p [fh,z,w,bx,bb,r,b4,f,bm,x,c,h,cP,bN,eJ,jp,bh,bF] [963422533,-6442014338,3742242306,1999465706,yG,4437720712,393894126,1000,xw,8523950850,xH,iV,416280750,5750686756,oY,x1,7142320664,10],p [el,bv,z,bi,bC,qj,U,f,M,c,eL,b9,ck,JB,qq,b,bH,bF] [-98438657796,465246346604,454388090598,168127527556,2674906107,416246034253,84645258117,32100,17349042702,79894544823,4630096296,6894379899,6395171988,12218075877,476397115888,107481976578,115010375784,321],p [el,z,bC,U,r,f,M,d,W,c,bN,eL,b9,JC,qq,b,B9,bF] [-147281252,-2499346235,eh,2527601930,355683400,cL,54046862,830758437,6751883303,ru,4285358278,14423976,21477819,41628075,880650780,yc,3316885833,1],p [el,bv,z,bi,ty,b1,f,M,c,eL,b9,ck,JD,qq,b,J,b0,bF] [-373326812,3494176356,3888706296,1249142607,1714893338,1159544516,cL,54046862,ru,14423976,21477819,eh,71394705,1083271651,yc,537298977,774411097,1],p [el,bv,z,bi,bC,ty,b1,f,M,c,eL,b9,JE,qq,b,J,b0,bF] [-147281252,1923159714,1758226893,576657066,eh,940687295,1374287798,cL,54046862,ru,14423976,21477819,41628075,83020048,yc,322555695,hi,1],p [el,bv,z,bC,tI,b1,f,M,c,eL,b9,hr,ck,b,JK,b0,Bx,bF] [33052496407,336312341120,74838559096,25122490236,781749581116,237558089020,14000,7566560680,34844972820,2019356640,3006894660,21692109012,9943213772,46876874520,33944924588,28552871460,31109906708,140],p [el,bv,z,bC,b1,f,M,d,c,eL,b9,gC,hr,ck,b,zZ,b0,bF] [-54890211705,211269036752,2236280640,571157640,192271414460,3200,1729499584,137972422684,7964565216,461567232,687290208,70773600436,45992445332,rO,10714714176,190052059364,25923470384,32],p [el,bv,z,bC,tI,i,b1,f,M,c,eL,b9,gC,ck,b,b0,Bx,bF] [74801523371,515128263048,80657251908,54847845408,1124551514956,46071058324,795563314204,49600,26807243552,123450760848,7154292096,10652998224,292118100136,5161881300,166078069728,401813790952,45994901988,496],p [el,bv,z,JL,b1,f,M,d,c,eL,b9,gC,hr,ck,b,zZ,b0,bF] [-66741732735,246680810432,1665123000,571157640,220258138820,3200,1729499584,165959147044,7964565216,461567232,687290208,81054437956,55130967572,rO,10714714176,242027404604,25923470384,32],p [el,bv,z,bC,tI,b1,r,f,M,c,eL,b9,gC,ck,b,b0,bH,bF] [974975819,10237220784,838605240,214184115,14965698572,20359665260,34493105671,bV,648562344,2986711956,173087712,257733828,9292319000,fq,4018017816,9721301394,614164,12],p [el,bv,z,bC,b1,f,M,d,c,eL,b9,gC,hr,ck,b,zZ,bh,bF] [-54890211705,211269036752,2236280640,571157640,192271414460,3200,1729499584,137972422684,7964565216,461567232,687290208,70773600436,45992445332,rO,10714714176,190052059364,25923470384,32],p [el,bv,z,bC,tI,bx,r,f,M,x,c,fz,eJ,eL,b9,ck,b,bF] [1424497337,629525080,-2538574228,142789410,13075186212,13574747944,9422703050,800,j1,7378230840,iO,7093880348,3097644388,iF,iM,lo,iU,8],p [el,bv,z,qj,i,f,M,c,eL,b9,g,gE,fi,qq,b,o,bH,bF] [-3248676718,22648274276,6330797794,29908436966,3696928662,1400,756656068,3484497282,201935664,300689466,6399250459,4352899144,197789865,20639329478,4687687452,5816457409,3926495274,14],p [el,bv,z,b1,ht,r,f,M,c,eL,b9,gC,g,gE,fi,b,o,bF] [-928193348,7592791300,2369727266,6574547251,1591786645,8701855209,bn,di,dl,dj,dk,4331100114,gm,212826721,j6,dg,iK,4],p [el,bv,z,bi,r,f,M,b7,c,lw,eL,b9,g,ju,b,o,J,bF] [-1392290022,7058086836,7956852648,3283905903,706803133,ch,i3,1047194211,hK,1669197671,io,hH,2742535911,ek,2009008908,rv,13545600329,6],p [el,bv,z,bi,b1,f,M,d,x,c,eL,b9,g,hu,hv,b,o,bF] [-746653624,3859666012,5610869290,2197185238,5315075014,bA,es,1921388028,2110599368,eH,ez,eD,fw,1263243374,j6,fv,hi,2],p [bv,z,bi,bC,b1,U,bb,j,f,d,x,c,b9,JO,dM,b,bH,bF] [2172770058,1707974327,845795293,ek,2214980146,fw,fJ,fq,cN,1017206172,1272767487,il,g4,fW,441843756,1004504454,744644467,3],p [bv,z,bi,bC,b1,U,bb,j,f,d,x,c,Bu,b9,Bq,b,bH,bF] [2172770058,1707974327,845795293,ek,2214980146,fw,fJ,fq,cN,1017206172,1272767487,il,fW,g4,441843756,1004504454,744644467,3],p [tC,z,e6,bi,w,U,bb,r,j,f,W,x,h,b9,bX,b,bH,bF] [-6512855741,-3926058693,-5226745923,2103502616,3812334204,10236566541,1134984102,9391680090,874189575,2100,11511948246,20003799401,593369595,451034199,302903496,3219196974,2536952499,21],p [jv,z,bi,w,U,bb,r,j,f,W,x,h,b9,bX,cf,b,bH,bF] [-4770607100,-3926058693,2103502616,3812334204,10236566541,1134984102,9391680090,874189575,2100,11511948246,20003799401,593369595,451034199,302903496,1742248641,3219196974,2536952499,21],p [z,w,U,bb,r,j,f,b7,d,x,h,b9,bX,JP,zU,b,bH,bF] [-1161866275,544619172,fw,fJ,1642168958,fq,cN,247687638,1855814978,ry,ek,g4,fW,183729974,il,459885282,963422533,3],p [BA,fl,w,U,cT,r,j,f,b7,d,h,e8,bY,AE,iu,b,q,bf] [hZ,rI,iS,gO,hF,rm,l2,hT,xl,wU,hN,39657262476,hX,3833225973,t4,tn,tk,60],p [gg,qs,e6,fl,w,U,r,j,f,M,b7,d,h,bY,de,b,q,bf] [ij,-39657262476,-5315747820,rI,iS,gO,rm,l2,hT,hF,xl,wU,hN,hX,hZ,tn,tk,60]]
@[reducible] def c35:List FQ.C:=[p [gg,e9,fl,w,U,r,j,f,M,b7,d,h,bY,de,cf,b,q,bf] [ij,AL,rI,iS,gO,rm,l2,hT,hF,xl,wU,hN,hX,hZ,fM,tn,tk,60],p [gg,fl,w,U,r,j,f,M,b7,d,h,bY,de,BD,A1,b,q,bf] [ij,rI,iS,gO,rm,l2,hT,hF,xl,wU,hN,hX,hZ,34341514656,t4,tn,tk,60],p [gg,qs,ff,cs,e6,fl,w,r,j,f,M,h,bY,de,b,b0,q,bf] [iP,AF,hD,AK,AH,lN,q6,td,gx,g6,fT,f9,g7,ga,rE,gO,rB,20],p [gg,e9,ff,cs,fl,w,r,j,f,M,h,bY,de,cf,b,b0,q,bf] [ij,AL,-31130218008,-1032266184,rI,iS,rm,l2,hT,hF,hN,hX,hZ,fM,tn,37329652680,tk,60],p [gg,ff,cs,fl,w,r,j,f,M,h,bY,de,BD,A1,b,b0,q,bf] [iP,hD,AK,lN,q6,td,gx,g6,fT,f9,g7,ga,qW,fM,rE,gO,rB,20],p [bC,ly,i,U,bx,cT,r,j,f,bY,de,M4,iu,b,iz,q,zy,bf] [eP,542121228,4310569656,eP,2158910476,cC,5609921620,dh,cv,cw,cx,609659581,bR,dQ,1506878236,4747336072,4229740944,4],p [bp,w,i,bx,dT,f,M,c,h,e8,BE,g,cO,b,BG,bh,q,bf] [gy,xF,173214744,501363442,i7,i5,hS,ip,go,1264141200,ic,fU,oK,y3,oK,38608688,r3,1],p [bp,w,i,bx,f,bm,c,h,e8,BH,tJ,g,cO,b,BJ,bh,q,bf] [gy,xF,173214744,501363442,i5,i7,ip,go,1264141200,ic,hS,fU,oK,y3,oK,38608688,r3,1],p [bp,w,i,bx,f,c,h,e8,BK,tJ,g,jx,cO,b,BM,bh,q,bf] [gy,xF,173214744,501363442,i5,ip,go,1264141200,i7,hS,fU,ic,oK,y3,oK,38608688,r3,1],p [dm,bp,i,f,c,h,fz,eJ,dL,lz,qt,jx,ck,b,J,cd,q,bf] [930630712,1086673026,182051992,yX,rf,34408319,3316141766,102735935,833378016,73286066,38466012,92820078,20547187,1109187490,3107643580,2688235620,2596948221,2],p [Mb,w,bx,d2,r,f,h,BO,eU,g,fg,cO,iu,Mc,Md,b,q,bf] [92820078,389837557,413233572,666710688,26234669,yX,g2,436129818,467961400,82188748,gy,297392234,rf,38466012,73286066,719349933,2032973468,2],p [Mm,z,w,U,cE,cT,r,b4,f,d,c,h,e8,bY,Mn,g,q,bf] [iP,hD,1533335976,3599814200,6776925136,fT,2917133108,3995311348,g6,3943902928,fM,f9,qW,g7,ga,gx,20219916424,20],p [A5,z,w,dT,b4,j,f,M,b7,d,c,h,e8,da,Mo,b0,q,bf] [764323829,-4014159516,2308322772,cw,89947792,dh,cv,cC,4014159516,2653899944,bR,eP,6167057608,cx,3231352748,ew,8630721060,4],p [A5,z,w,dT,r,f,M,d,c,h,cP,eJ,e8,da,b,bh,q,bf] [iP,hD,q6,g7,td,g6,fT,344088728,fM,f9,gx,lN,qW,ga,rE,gO,rB,20],p [A7,ff,cs,z,w,cT,r,j,f,bm,c,h,e8,tK,b,b0,q,bf] [iP,hD,AK,hD,q6,fT,td,gx,g6,g7,fM,f9,qW,ga,rE,gO,rB,20],p [A7,z,w,cT,r,f,bm,d,c,h,cP,eJ,e8,tK,b,bh,q,bf] [iP,hD,q6,fT,td,g6,g7,344088728,fM,f9,gx,lN,qW,ga,rE,gO,rB,20],p [Mq,dm,z,bi,bC,i,U,j,f,M,d,c,bY,tK,b,q,bH,bf] [-1828978743,9945267232,wz,yu,dZ,wB,ew,eG,dE,dA,wr,iB,dF,dG,e2,wI,xk,12],p [dm,z,bi,bC,U,cT,f,b7,c,bY,de,jz,ck,Mr,b,J,q,bf] [894091177184,0xf7d235d350,363110934844,994922268,76325874856,9001046808,1565777363436,8941517648,41462832996,17148939444,21719898252,166247500065,11864666136,28226497512,259549872660,693462888992,208296904712,468],p [dm,z,bi,bC,i,U,cT,f,d,c,bY,de,Ms,jz,b,q,bH,bf] [9945267232,10202535408,4010896964,dZ,10621322424,l0,dA,dE,2989787208,iB,dF,dG,eG,xj,e2,11857474936,2486687424,12],p [dm,z,i,cT,ht,f,d,c,bY,de,g,jz,gE,fi,b,o,Mt,bf] [663188240160,317634659400,613220301352,hF,105878639800,hT,607964016432,t4,hX,hZ,18664826340,124169000715,93434582240,11832143736,33275624700,16199163900,22015622292,60],p [dm,z,Mu,U,cT,j,f,b7,W,c,bY,de,jz,gE,b,q,bH,bf] [6428114848,422165288,dZ,3925685672,dA,eG,dE,1461667936,4311126480,iB,dF,dG,1169512671,5809518896,e2,4579067144,2500742216,12],p [dm,z,bi,cT,f,b7,c,lw,bY,de,g,jz,ju,b,o,J,q,bf] [15220995808,18624417480,6902905856,dA,dE,435634908,iB,3459335298,dF,dG,yh,2818177851,re,e2,y8,26494839090,26267865694,12],p [dm,z,bi,i,b1,cT,f,d,c,bY,de,g,jz,hu,hv,b,o,bf] [24013876768,32685008736,11734981244,15114759556,12894797924,dA,dE,8271384048,iB,dF,dG,yh,4466843031,4168600176,dZ,e2,y8,12],p [dm,z,bi,b1,cT,f,d,c,bY,de,g,jz,hu,hv,b,o,q,bf] [24013876768,32685008736,11734981244,28009557480,dA,dE,8271384048,iB,dF,dG,yh,4466843031,4168600176,dZ,e2,y8,15114759556,12]]
@[reducible] def c36:List FQ.C:=[p [dm,z,bi,bC,i,U,cT,j,f,d,c,bY,de,Mv,b,q,bH,bf] [9945267232,wz,yu,dZ,wB,ew,dA,eG,dE,wr,iB,dF,dG,xj,e2,wI,xk,12],p [qs,z,e6,w,U,cE,cT,r,b4,f,d,h,bY,da,g,Mw,q,bf] [AF,hD,AH,1533335976,3599814200,6776925136,fT,2917133108,3995311348,g6,3943902928,f9,g7,ga,gx,iP,20219916424,20],p [Mx,qs,z,e6,w,U,cE,r,b4,f,M,d,h,bY,da,g,q,bf] [iP,AF,hD,AH,1533335976,3599814200,6776925136,2917133108,3995311348,g6,fT,3943902928,f9,g7,ga,gx,20219916424,20],p [qs,z,e6,bi,bC,i,U,cT,j,f,d,bY,da,My,b,q,bH,bf] [8882117668,wz,-1063149564,yu,dZ,wB,ew,dA,eG,dE,wr,dF,dG,xj,e2,wI,xk,12],p [e9,z,w,U,cE,cT,r,b4,f,d,h,bY,da,cf,g,Mz,q,bf] [AL,-31130218008,4600007928,10799442600,20330775408,hF,8751399324,11985934044,hT,11831708784,hN,hX,hZ,fM,l2,ij,60659749272,60],p [fj,e9,z,A8,dT,r,f,M,h,da,cf,en,b,tw,J,b0,q,bf] [lM,22339870696,hj,iS,dF,x0,dE,dA,dZ,dG,bR,eG,e2,hj,xp,6479665560,rb,12],p [fj,e9,z,A8,dT,r,j,f,M,h,da,cf,b,tw,J,b0,q,bf] [lM,22339870696,hj,iS,dF,x0,eG,dE,dA,dZ,dG,bR,e2,hj,xp,j9,rb,12],p [fj,e9,z,i,b1,dT,j,f,M,h,qf,da,cf,gE,b,J,b0,bf] [lM,5719348472,422165288,2078324928,422417288,dF,eG,dE,dA,dZ,7888095824,dG,bR,q6,e2,8927170104,j9,12],p [fj,e9,z,Aa,dT,r,j,f,M,h,qf,da,cf,b,J,b0,q,bf] [973417623,-1295456320,-1866482634,6232695834,219858198,7059890004,246566244,20074068762,115398036,re,1866482634,278460234,rf,3327562470,9869086716,yh,8099052468,6],p [fj,e9,ff,cs,z,bC,b1,dT,r,j,f,M,da,D1,cf,b,b0,bf] [-1828978743,30253463560,12359489796,4081101276,12689222832,dZ,15657072156,dF,19555128048,eG,dE,dA,dG,31525444056,bR,e2,j9,12],p [e9,z,bi,bC,i,U,cT,j,f,d,bY,da,MO,cf,b,q,bH,bf] [9236500856,wz,yu,dZ,wB,ew,dA,eG,dE,wr,dF,dG,xj,bR,e2,wI,xk,12],p [z,bi,w,U,cE,cT,r,f,h,bY,da,g,A1,iu,b,q,bH,bf] [-56699252,196361638,104034811,359981420,285802746,38466012,641945659,yX,g2,73286066,92820078,82188748,145405938,31785656,433547187,2217519772,342590981,2],p [y,iv,eW,w,i,D,j,e,d,c,h,I,gh,D7,D8,gF,b0,b8] [2816235996,9654063316,hE,l4,1416552588,i9,iE,hW,13740652484,hR,gv,i6,rW,2795035116,2795035116,2795035116,gP,4],p [D9,fl,w,i,U,bS,j,f,b7,d,h,bU,bz,AE,dn,b,q,bW] [yp,h8,3280705848,1391862216,o4,x4,ys,zd,2426806379,9657068803,l1,5205862233,wS,456207384,697333515,7240547487,2591157105,15],p [fl,w,i,U,bS,j,f,b7,d,h,bU,bz,eb,Da,dn,b,q,bW] [h8,3280705848,1391862216,o4,x4,ys,zd,2426806379,9657068803,l1,5205862233,wS,yp,872083389,697333515,7240547487,2591157105,15],p [tM,Ac,fl,b1,U,j,f,M,d,x,h,bU,bz,eb,dn,b,tt,bW] [253830977,5482775522,2516651056,627094230,2516651056,679622496,1312013136,236991168,4719405206,3675954390,377500056,563599160,215068752,665401608,1115733624,13867880870,2966124466,24],p [bC,Ac,i,U,bx,bS,r,j,f,bz,eb,MV,dn,b,iz,q,zy,bW] [bT,65427083,145578537,bT,267393875,ho,2610930,rF,hc,hk,gW,82676307,fX,j8,186237623,91587555,578243645,1],p [bp,w,i,hx,f,M,d,c,h,bU,Db,g,cO,b,Dd,bh,q,bW] [328743212,th,rp,ig,i4,ii,rC,i0,jl,3936591908,hO,ob,jV,rS,jV,gl,qS,6],p [bp,w,i,f,bm,d,c,h,bU,De,iw,g,cO,b,Dg,bh,q,bW] [328743212,th,rp,i4,ig,rC,i0,jl,3936591908,hO,ii,ob,jV,rS,jV,gl,qS,6],p [bp,w,i,f,d,c,h,bU,tN,iw,g,qu,cO,b,Di,bh,q,bW] [328743212,th,rp,i4,rC,i0,jl,3936591908,ig,ii,ob,hO,jV,rS,jV,gl,qS,6],p [bp,MX,w,i,b1,d2,f,h,qv,g,cO,dn,Dn,qw,b,cd,ba,bW] [740910335,hO,366820111,778515049,326413993,311175675,i4,jl,665437398,ob,445715784,i0,ii,ig,3841681223,1236501369,1051701160,6],p [tM,z,w,i,b1,U,jo,cE,f,M,d,c,h,bU,bz,eb,g,bW] [476454349,-1101980329,416182357,1160720394,325802734,eg,r9,844034155,fK,fQ,5499230607,hI,e0,1505781086,fP,g8,jg,3],p [qx,z,w,i,b1,U,cE,bS,f,d,c,h,bU,bz,Ae,g,b,bW] [rG,qL,xm,yr,39608438,yt,zm,oO,os,y4,oo,ti,1502842906,oL,o0,r6,r9,5],p [Do,z,w,i,b1,U,cE,hx,f,M,d,c,h,bU,fC,g,b,bW] [rG,qL,xm,yr,39608438,yt,zm,oL,os,oO,y4,oo,ti,1502842906,o0,r6,r9,5]]
@[reducible] def c37:List FQ.C:=[p [tO,z,Dp,w,cE,bS,j,f,bm,d,c,h,bU,tP,b,b0,q,bW] [34941189,-127461331,231977036,44856985,127461331,ho,rF,hc,hk,260571683,fX,bT,22196138,gW,401637242,dc,45282476,1],p [tO,z,w,i,bS,f,bm,d,c,h,cP,eJ,bU,tP,b,bh,q,bW] [rG,qL,1093568616,463954072,oO,os,oL,2694720631,oo,ti,r6,jV,1502842906,o0,2413515829,o4,863719035,5],p [gG,cZ,z,bi,bC,i,b1,U,j,f,M,d,c,bz,tP,b,bH,bW] [-248028921,1351337450,1514524567,593972814,e0,2308098731,122928900,dc,jg,fK,fQ,2340329742,hI,fP,g8,rn,220206368,3],p [cZ,z,bi,bC,i,b1,U,bS,f,d,c,bz,eb,qy,ck,b,bH,bW] [2257500778,2562275915,891307656,25949304,1111679962,505216554,243787372,fQ,fK,1342134201,hI,fP,g8,417934545,21238203,rn,191888764,3],p [cZ,z,b1,bS,ht,f,c,bz,eb,N4,g,qy,gE,fi,b,o,bH,bW] [21460614916,8170315694,4130947262,217241904,4656704128,1202678708,1022755822,197146356,609951474,9021209192,3460395202,2857003908,1783402976,173020859,15431171558,2837407914,879271136,22],p [cZ,z,bi,bS,f,c,lw,bz,eb,g,hr,qy,ju,b,o,J,q,bW] [4212675124,5168152182,1880009084,ii,i4,i0,1833321207,ig,hO,zr,11988,779182884,e0,4208501334,773838522,5349280833,6543893683,6],p [cZ,z,bi,i,b1,bS,f,d,c,bz,eb,g,qy,hu,hv,b,o,bW] [3364671082,4471600347,1569177296,1254244408,3410315231,fQ,fK,3378454896,hI,fP,g8,oN,625528977,471869076,e0,rn,386919261,3],p [cZ,z,bi,bC,N5,i,b1,U,bS,f,d,c,bz,eb,qz,b,bH,bW] [13974363706,15726223799,5940425010,382211157,42476406,20418918529,1870935408,2689644418,266615064,1476014778,21105444084,1255200327,241952346,748576809,2572071537,18938256003,1925222104,27],p [cZ,z,i,bS,ht,f,b7,c,bz,eb,g,qz,gE,fi,b,o,q,bW] [4212675124,1408157990,1686158158,ii,1930252664,i4,1880021072,i0,ig,hO,zr,779182884,886051328,e0,4208501334,773838522,1194612850,6],p [cZ,z,bi,i,bS,f,c,lw,bz,eb,g,hr,qz,ju,b,o,q,bW] [4212675124,5168152182,1880009084,3566187222,ii,i4,i0,50227596,ig,hO,zr,11988,779182884,e0,4208501334,773838522,1194612850,6],p [cZ,z,bi,i,b1,bS,f,d,c,bz,eb,g,qz,hu,hv,b,o,bW] [3364671082,4471600347,1569177296,1254244408,3410315231,fQ,fK,3378454896,hI,fP,g8,oN,625528977,471869076,e0,rn,386919261,3],p [tQ,z,e6,w,i,b1,U,cE,bS,f,d,h,bz,fC,g,N6,b,bW] [-1735287411,qL,-232444505,xm,yr,39608438,yt,zm,oO,os,y4,ti,oL,o0,r6,rG,r9,5],p [N7,tQ,z,e6,w,i,b1,U,cE,f,M,d,h,bz,fC,g,b,bW] [rG,-1735287411,qL,-232444505,xm,yr,39608438,yt,zm,os,oO,y4,ti,oL,o0,r6,r9,5],p [tQ,z,e6,bi,i,U,bS,j,f,b7,h,bz,fC,N8,b,q,bH,bW] [4959761373,7449205291,-976266921,3462409823,3880020863,2202069674,207367272,594669684,1148011494,735954504,330312549,188185158,582226407,1075577349,14729754669,165210124,730160666,21],p [lB,z,w,i,b1,U,cE,bS,f,d,h,bz,fC,cf,g,N9,b,bW] [-4973417728,-3999713289,570723429,1273036902,118825314,1289730870,2709982419,x4,zd,9373892763,l1,wS,yp,oo,ys,872083389,4530565068,15],p [lB,z,bi,w,b1,hx,j,f,M,b7,x,h,fC,lC,cf,b,b0,bW] [463426248,246557409,158722585,307307814,56873487,fP,jg,fK,fQ,229610346,375448945,e0,g8,791831268,fX,1796942853,zr,3],p [Nc,lB,z,w,i,hx,f,M,d,h,cP,eJ,fC,cf,b,bh,q,bW] [872083389,-4973417728,-3999713289,3280705848,1391862216,wS,zd,x4,8084161893,l1,ys,h8,yp,oo,7240547487,4718720730,2591157105,15],p [lB,z,bi,bC,i,b1,U,bS,j,f,d,bz,fC,Nd,cf,b,bH,bW] [1258359648,1514524567,593972814,e0,2308098731,122928900,dc,fQ,jg,fK,2340329742,fP,g8,248028921,fX,rn,220206368,3],p [z,bi,i,b1,U,cE,bS,f,d,h,bz,fC,g,Af,dn,b,bH,bW] [126013425,230422471,373018265,19498864,eg,307307814,fQ,fK,1075765752,e0,fP,g8,jg,110950165,28516538,1489635039,120543984,3],p [Nh,D,r,e,c,h,I,bB,g,qB,D7,b,o,D8,J,gF,q,b6] [3769806296,hm,2414084748,bA,gu,cl,gY,h0,862145646,785405279,f1,ji,700869100,f1,oC,f1,2747016794,2],p [w,b1,fA,U,bx,bS,r,j,f,W,h,bU,bz,lD,fk,dn,b,bP] [1570810558,29342725,xx,xx,235233024,242097935,1352470529,403191365,500,2391118551,139539790,5306829578,75253900,76118480,1570462950,1332505690,594519357,5],p [w,fA,U,bS,r,f,b7,x,h,bU,bz,g,eY,lD,dn,b,o,bP] [3769806296,6195631378,2327486616,484195870,4530811148,1000,3868144762,58685450,xV,8100918436,150507800,819498306,785231475,152236960,2665011380,560853534,13115576,10],p [w,fA,U,bS,r,f,b7,x,h,cP,bU,bz,lD,fk,dn,b,J,bP] [1570810558,xx,1436909410,242097935,1323127804,500,718628509,29342725,139539790,403191365,5306829578,75253900,76118480,1570462950,1332505690,594519357,983204258,5],p [w,b1,U,bS,f,d,h,cP,bU,bz,eY,ck,lv,lD,dn,b,bh,bP] [65138929772,10552301700,9636808680,7553455572,15600,9200125388,2426279712,4870123644,255243460264,2347921680,52521214967,1927361736,161086415828,2374896576,41574177528,2419363576,86310677376,156]]
@[reducible] def c38:List FQ.C:=[p [w,fA,U,bS,r,f,b7,d,x,h,cP,bU,bz,eY,lD,dn,b,bP] [3769806296,6195631378,2873818820,484195870,4530811148,1000,3321812558,546332204,58685450,xV,806382730,8100918436,150507800,785231475,152236960,2665011380,560853534,10],p [bp,w,i,b1,bx,hx,j,f,M,W,c,h,bU,Ds,cO,b,Dd,bP] [qQ,f1,zu,l8,t6,iq,j2,ch,i1,xi,o7,f3,8218049336,ir,eA,o6,eA,6],p [bp,w,i,b1,bx,j,f,bm,W,c,h,bU,fC,iw,cO,b,Dg,bP] [qQ,f1,zu,l8,t6,j2,ch,iq,xi,o7,f3,8218049336,ir,i1,eA,o6,eA,6],p [bp,w,i,b1,bx,j,f,W,c,h,bU,tN,iw,qu,cO,b,Di,bP] [qQ,f1,zu,l8,t6,j2,ch,xi,o7,f3,8218049336,iq,i1,ir,eA,o6,eA,6],p [bp,tR,w,i,b1,bx,j,f,W,h,qv,cO,dn,Dn,qw,b,Nk,bP] [qQ,ir,f1,zu,l8,t6,j2,ch,xi,f3,775925736,eA,o7,i1,iq,o6,2260282607,6],p [bp,e6,tR,w,r,f,l,x,h,qv,eU,dL,g,gf,hw,qw,b,bP] [wi,-799503414,45671088,yD,1547065970,cN,yy,17605635,jd,387962868,1588249268,1051303650,xD,x3,273507780,45152340,787819198,3],p [lB,bp,tR,w,r,f,l,x,h,cf,eU,dL,g,gf,hw,qw,b,bP] [-121461730,wi,45671088,yD,1547065970,cN,yy,17605635,jd,266501138,1588249268,1051303650,xD,x3,273507780,45152340,787819198,3],p [bp,tR,w,r,f,x,h,eU,dL,g,Af,gf,hw,cO,dn,qw,b,bP] [qQ,ir,f1,2177606398,ch,l8,f3,3176498536,2102607300,j2,775925736,i1,88752789,yy,823081092,iq,o6,6],p [tM,z,w,b1,U,jo,b4,j,f,M,b7,d,c,h,bU,bz,tP,bP] [2123186255,-8464827680,6583907608,te,h5,5150350132,1387115812,fe,bV,cI,5016245096,8966581396,cH,h3,8583228520,cF,cG,12],p [qx,z,w,b1,U,bS,b4,j,f,b7,d,c,h,bU,tS,bz,Nn,bP] [2123186255,-13615177812,6583907608,te,h5,cI,1387115812,fe,bV,10166595228,8966581396,cH,h3,18883928784,cG,cF,10300700264,12],p [qx,z,w,bS,r,f,x,c,h,cP,eJ,bU,tS,bz,b,J,bh,bP] [rh,wf,q3,hn,tq,dP,lV,hb,d1,o8,wM,lP,h1,gZ,lU,4654973232,17242912920,20],p [qx,ff,cs,z,w,b1,bS,r,j,f,c,h,bU,tS,bz,b,b0,bP] [rh,wf,4537602332,wf,q3,lV,hn,9178993196,o8,dP,hb,d1,lP,h1,gZ,lU,17242912920,20],p [Do,z,w,U,hx,r,j,f,M,b7,d,x,c,h,bU,fC,b,bP] [rh,wf,q3,yM,gZ,tq,o8,dP,hn,yW,wA,lV,hb,d1,lP,h1,lU,20],p [tO,z,Dp,U,cE,bS,b4,f,bm,b7,d,c,h,bU,Ae,g,Np,bP] [2582789973,-17248860402,6015920064,5606952800,9840650142,1162070088,9287716692,2400,361218720,1801257460,3193445048,6396027312,669790992,17804867124,365368704,1935318552,9981495222,24],p [tO,cZ,z,w,b1,U,bS,r,f,bm,x,c,h,Ae,Nq,g,b,bP] [963708059,8218422120,-8410429200,8940021412,18493647632,8410429200,1743105132,44067130272,3600,541828080,4874026256,9594040968,1004686488,548053056,23156406268,2902977828,6650353976,36],p [gG,cZ,z,bi,bC,b1,U,bx,r,f,M,c,hy,bz,ck,b,bH,bP] [-33964893837,174907883232,173469900568,61787439866,836826093,74144235674,23615411978,493160124,75273165477,10800,5229315396,28782122904,1644159168,1625484240,2177233371,46771126164,22434919916,108],p [gG,cZ,z,NB,Du,f,M,c,hy,bz,g,gE,Ah,b,o,J,NC,bP] [-542626403,3805155888,1207042374,cl,5357155504,bA,hm,gu,h0,gY,862145646,1207042374,2425821838,ji,700869100,2274299986,1391327246,2],p [gG,cZ,Dv,f,M,b7,c,hy,bz,g,fi,Ah,b,o,J,q,ND,bP] [213131744,4868748990,11626600417,700,338937109,2011737290,1865507966,106565872,105355460,3017509761,201173729,2011929638,3031461881,2453041850,12184698260,1970849823,206991752,7],p [gG,cZ,z,ht,r,f,M,x,c,hy,bz,Dw,g,fi,b,o,J,bP] [-947748343,7618453084,2418155402,1859996242,2483901024,bn,cy,2355738444,cu,cB,cA,4192260506,cM,cl,cD,dx,q0,4],p [gG,cZ,z,Dx,Du,f,M,c,hy,bz,g,gE,fi,Ah,b,o,J,bP] [-13969241524,121681012262,35801225611,618045730,135117517435,7200,3486210264,19188081936,1096106112,1083656160,31037243256,28844589381,695663623,58111714002,31180750776,25231287600,96483735579,72],p [gG,cZ,z,Dx,ht,r,f,M,x,c,hy,bz,Dw,g,b,o,J,bP] [-389589183,4827657284,f1,lT,f1,4828169496,bn,cy,3472056764,cu,cB,cA,4471340086,cM,cD,dx,q0,4],p [gG,cZ,ff,cs,z,i,b1,j,f,M,c,hy,bz,fi,b,b0,bH,bP] [-2843245029,14470838240,1387728220,-20521488928,3062205700,2250123620,te,fe,bV,cI,cH,cG,cF,f3,e1,10345747752,9772249232,12],p [gG,cZ,z,Dv,r,f,M,b7,c,hy,bz,g,ju,fy,o,J,q,bP] [692402181,449878016,-1166132132,6560602096,6448801596,bn,cy,607972972,cu,cB,cA,cM,cl,cD,dx,8079003040,2209162460,4],p [gG,cZ,z,bi,b1,f,M,d,x,c,hy,bz,g,hu,hv,b,o,bP] [-1505907503,7800461600,11075689188,4283264764,10365893268,bn,cy,3403208548,738383220,cu,cB,cA,cM,2332264264,lT,cD,dx,4]]
@[reducible] def c39:List FQ.C:=[p [cZ,z,bi,bC,i,b1,U,bS,j,f,d,c,bz,NG,qy,b,bH,bP] [9112510304,7376499372,3496728820,h3,5264183084,3902046856,h5,cI,fe,bV,2841924732,cH,cF,cG,1838558541,e1,2778791592,12],p [cZ,z,bi,bC,i,b1,U,bS,j,f,d,c,Dr,bz,qz,b,bH,bP] [9112510304,7376499372,3496728820,h3,5264183084,3902046856,h5,cI,fe,bV,2841924732,cH,cG,cF,1838558541,e1,2778791592,12],p [tQ,z,e6,w,U,bS,r,j,f,b7,d,x,h,bz,eb,b,bH,bP] [-1945574452,-2259890522,-1599006828,1168767549,cM,i1,3082858765,j2,ch,535599230,3242775932,l8,f3,iq,ir,1429628349,rh,6],p [lB,z,w,U,bS,r,j,f,b7,d,x,h,bz,eb,cf,b,bH,bP] [-1412572176,-2259890522,1168767549,cM,i1,3082858765,j2,ch,535599230,3242775932,l8,f3,iq,ir,gu,1429628349,rh,6],p [z,bi,w,U,bS,r,j,f,b7,x,h,bz,eb,NH,Af,b,bH,bP] [-2898393078,810693983,2337535098,h5,cI,5355023547,fe,bV,1881892443,881116523,h3,cF,cG,693135248,cH,2859256698,2022332796,12],p [w,b1,fA,dq,f,b7,d,h,dr,dO,g,lE,fk,gH,b,o,q,bM] [86657419,317900623,118749810,co,cq,118749810,108229099,d0,371716051,cr,fr,cp,hJ,cm,626693373,fp,396598479,1],p [w,i,fA,dq,f,b7,d,h,dr,dO,g,fD,lE,gH,b,o,q,bM] [462300704,924589408,822012324,hh,gV,822012324,548587424,f7,1024180092,h6,hf,hJ,gR,gX,2391102464,fZ,314791424,4],p [w,i,fA,U,dq,f,b7,d,h,dr,cP,dO,lE,fk,gH,b,q,bM] [259972257,953701869,356249430,ei,fa,f4,60818444,620118283,gq,1115148153,im,f5,f2,433766355,gS,1880080119,236093568,3],p [w,i,U,dq,f,d,h,dr,dO,fD,ck,lv,lE,gH,b,bh,q,bM] [183952489,381899097,34219585,co,cq,595627438,4019733,530049131,cr,121773480,6843917,h4,cp,cm,529398303,124333061,44478271,1],p [w,i,fA,U,dq,f,b7,d,h,dr,cP,dO,fD,lE,gH,b,q,bM] [wW,xS,2466036972,jT,iQ,jb,wO,xW,wQ,3072540276,rM,iC,433766355,j3,jh,z7,zt,12],p [bp,w,i,Aj,f,M,d,c,h,dr,DC,g,cO,b,NP,bh,q,bM] [wm,jk,zj,dz,dw,dB,wV,dy,fO,918120032,dK,hd,h4,iG,h4,fZ,xa,2],p [bp,w,i,f,bm,d,c,h,dr,Ak,tU,g,cO,b,NR,bh,q,bM] [wm,jk,zj,dw,dz,wV,dy,fO,918120032,dK,dB,hd,h4,iG,h4,fZ,xa,2],p [bp,w,i,f,d,c,h,dr,DD,tU,g,DE,cO,b,NT,bh,q,bM] [wm,jk,zj,dw,wV,dy,fO,918120032,dz,dB,hd,dK,h4,iG,h4,fZ,xa,2],p [fE,bp,b1,U,f,c,h,cP,dL,Al,Am,An,ck,b,J,cd,ba,bM] [13105114732,3518085134,10262582449,393474280,3723462250,4117368670,551396844,1273009320,1127516251,514191286,243023538,1068038970,78694856,41374345936,21609412871,12912593286,14433583817,58],p [bp,qD,w,i,f,d,h,Ao,g,cO,gH,NV,qE,b,NW,bh,q,bM] [wm,dK,jk,zj,dw,wV,fO,75918818,hd,h4,dy,dB,dz,iG,246044861,fZ,xa,2],p [bp,e6,qD,w,i,b1,d2,f,h,Ao,eU,g,gf,hw,qE,b,ba,bM] [qM,-70989115,cp,oM,87607497,247217451,hY,cq,d0,37959409,16589828,gn,co,29815672,cr,oZ,85235657,1],p [tV,bp,qD,w,b1,f,l,h,cf,g,gf,hw,qE,b,o,J,ba,bM] [-42889112,-40660998,f2,o3,282435894,f4,508985943,gq,cm,443146479,fa,89447016,f5,1998829929,361019475,821577918,518529462,3],p [tV,cs,bp,qD,w,i,j,f,h,lF,cf,gf,hw,qE,b,b0,q,bM] [-42889112,821577918,-40660998,f2,o3,282435894,im,f4,gq,1027515405,cm,fa,89447016,f5,1998829929,tp,236093568,3],p [bp,qD,w,i,b1,d2,f,h,eU,g,DH,gf,hw,gH,qE,b,ba,bM] [qM,cp,oM,87607497,247217451,hY,cq,d0,16589828,gn,37959409,co,29815672,33029706,cr,oZ,85235657,1],p [U2,z,w,i,b1,U,jo,cE,f,M,d,c,h,dr,dO,U3,g,bM] [188361792,-363002776,147798340,657067762,204078370,80226550,787498475,282776226,cq,co,2107369746,cm,d0,500055298,cr,cp,gn,1],p [U4,z,i,b1,U,cE,dq,j,f,d,c,h,dr,U5,dO,g,b,bM] [61724194,-411006162,388540064,73754640,179855810,231150352,dB,29104065,dw,454149522,dy,fO,370111816,dK,dz,25647271,964400880,2],p [U6,z,i,b1,U,cE,Aj,j,f,M,d,c,h,dr,Ak,g,b,bM] [61724194,-411006162,388540064,73754640,179855810,231150352,dz,29104065,dw,dB,454149522,dy,fO,370111816,dK,25647271,964400880,2],p [jD,z,i,b1,U,cE,dq,j,f,bm,b7,d,c,h,dr,jE,U7,bM] [454236621,-2786411223,1306110756,833932620,ei,1070026188,fa,im,f4,f5,1420954049,5046675514,gS,gq,4894971684,f2,3616503300,3],p [jD,z,w,i,dq,j,f,bm,d,c,h,dr,qf,jE,b,b0,q,bM] [30862097,wk,115575176,231147352,co,gn,cq,cr,137146856,cm,d0,185055908,205503081,cp,597775616,ei,78697856,1]]
@[reducible] def c40:List FQ.C:=[p [jD,z,bC,w,dq,r,b4,j,f,bm,d,c,dr,jE,zA,b0,q,bM] [710824387,-2141940010,fO,1616259938,dB,231716090,189558354,hd,dw,dz,3188770042,dy,3831979512,dK,2163667310,hf,4463003032,2],p [jD,z,w,i,dq,f,bm,d,c,h,dr,cP,eJ,jE,b,bh,q,bM] [30862097,wk,115575176,231147352,co,cq,cr,137146856,cm,d0,185055908,gn,205503081,cp,597775616,ei,78697856,1],p [jD,ff,cs,z,w,i,dq,j,f,bm,c,h,dr,jE,b,b0,q,bM] [30862097,wk,-137146856,wk,115575176,231147352,co,gn,cq,cr,cm,d0,185055908,cp,597775616,ei,78697856,1],p [qF,fE,z,bi,bC,i,b1,U,f,M,d,c,qG,dO,ck,b,bH,bM] [-310212381,1593091860,1597409371,569894411,12059199,852339975,448518797,226991816,f4,fa,670440660,gS,f2,f5,20531751,ro,202873418,3],p [qF,fE,z,i,ht,f,M,d,c,qG,dO,g,fi,b,o,q,Ua,bM] [-7590099100,40275947960,19008222710,30747515598,11687378520,641976250,184144650,25184503598,709891150,41900610,88653670,1477154930,732084419,7133507920,1203398250,12474357080,1355532338,10],p [qF,fE,bi,Ub,i,f,M,b7,d,c,qG,dO,g,b,o,q,bH,bM] [-161552946,738867368,154208539,65181900,1309942299,la,jO,462625617,1361473827,lf,l3,li,tp,oI,z8,317978597,847334682,6],p [qF,fE,z,bi,b1,f,M,c,lw,qG,dO,g,ju,b,o,q,bH,bM] [-243731223,1238525684,1166921883,443292211,1236922359,f4,fa,gS,180005091,f2,f5,443146479,rc,ro,361019475,2221557989,234473958,3],p [qF,fE,z,bi,i,b1,f,M,d,c,qG,dO,g,hu,hv,b,o,bM] [-135561991,702539228,979835933,370770723,427032466,913413353,cq,co,784144619,cm,cp,cr,fr,186794486,d0,e3,fp,1],p [fE,z,bi,bC,i,b1,U,dq,j,f,d,c,dO,Uc,Ud,b,bH,bM] [717070484,584509655,282449897,gq,2008961948,78947279,ei,fa,im,f4,1635432957,gS,f5,f2,145958373,ro,230249086,3],p [fE,z,bi,bC,i,b1,U,dq,j,f,d,c,DB,dO,Ue,b,bH,bM] [717070484,584509655,282449897,gq,2008961948,78947279,ei,fa,im,f4,1635432957,gS,f2,f5,145958373,ro,230249086,3],p [Uf,z,e6,bi,i,b1,U,cE,dq,j,f,b7,d,h,dO,Ap,b,bM] [-274341517,-60991497,-212967345,154310485,706258484,79769863,ei,161552946,fa,im,f4,66939020,58767517,gq,f5,f2,1816946484,3],p [tV,z,bi,i,b1,U,cE,dq,j,f,b7,d,h,dO,Ap,cf,b,bM] [-203352402,-60991497,154310485,706258484,79769863,ei,161552946,fa,im,f4,66939020,58767517,gq,f5,f2,cm,1816946484,3],p [z,bi,i,U,cE,dq,f,d,h,dO,Ap,g,Ug,DH,b,q,bH,bM] [-304372209,32620129,664337991,hY,161552946,fa,f4,855848673,gq,f5,f2,im,61374172,gS,1816946484,41920493,243380712,3],p [UD,DV,lI,cQ,bj,r,b4,e,eK,d,c,h,ec,bo,UE,hB,q,bQ] [dH,lZ,q2,t8,dv,q7,oW,dC,tc,rr,ej,je,16870408228,dI,1308409919,dJ,ot,20],p [DV,lI,cQ,bj,r,b4,e,eK,d,c,h,ec,bo,eN,UG,hB,q,bQ] [lZ,q2,t8,dv,q7,oW,dC,tc,rr,ej,je,16870408228,dI,dH,1308409919,dJ,ot,20],p [Ay,ly,i,U,bx,bj,r,e,h,bo,eN,UH,hB,b,DX,UI,q,bQ] [jS,1417695132,3403725692,jS,3259830672,dY,4819958280,e4,oa,dW,dV,716511273,dX,ef,1729276724,3317480356,4030943736,4],p [eZ,ed,b1,bx,cT,r,e,f,V,c,ec,bY,bl,w5,b,BG,q,bQ] [wo,zx,wT,ft,om,rU,lW,oy,rt,hP,7801029490,oj,rx,eB,wC,eB,zv,6],p [eZ,ed,b1,bx,r,e,M,V,c,ec,lx,w6,bl,w5,b,BJ,q,bQ] [wo,zx,wT,ft,rU,lW,om,rt,hP,7801029490,oj,oy,rx,eB,wC,eB,zv,6],p [eZ,ed,b1,bx,r,e,V,c,ec,DY,w6,bl,DZ,w5,b,BM,q,bQ] [wo,zx,wT,ft,rU,lW,rt,hP,7801029490,om,oy,rx,oj,eB,wC,eB,zv,6],p [f0,eZ,i,e,V,c,fz,eJ,w7,dL,w8,w9,UJ,b,J,cd,q,bQ] [1652455478,420048580,155343468,ym,tj,35426979,3410863712,105012145,65990084,1379154980,74117860,wE,21002429,692828206,3232864122,2241733022,2675736697,2],p [eZ,jJ,ed,b1,bx,r,e,c,Az,bl,w5,hB,UO,jK,b,UP,q,bQ] [wo,oj,zx,wT,ft,rU,lW,hP,1200049170,rx,eB,rt,oy,om,wC,2241107917,zv,6],p [eZ,I3,jJ,ed,bx,d2,r,e,c,Az,eU,bl,lJ,lK,jK,b,q,bQ] [iA,-1181725674,lr,ha,544497081,1902279111,802275520,ll,g9,600024585,1287319870,jU,jX,rH,jQ,t7,2268844152,3],p [qI,eZ,jJ,d2,r,e,c,h,qJ,dL,lJ,lK,jK,b,I0,J,ba,bQ] [AJ,-1472380923,lr,2698679340,987399573,ll,g9,jU,i8,63000,jX,rH,jQ,1039242309,1472380923,5082311385,1472443923,3],p [qI,eZ,I1,jJ,ed,e,d,c,h,qJ,I2,lJ,lK,jK,b0,q,ba,bQ] [AJ,606103695,3253003299,lr,1039242309,ll,1218200911,g9,jU,i8,535885765,jX,rH,jQ,xO,3150193148,1020930115,3]]
@[reducible] def c41:List FQ.C:=[p [qI,cs,eZ,jJ,ed,r,e,c,h,A3,qJ,lJ,lK,jK,b,b0,q,bQ] [AJ,3119136821,iA,lr,ha,2704554631,ll,g9,jU,eB,i8,jX,rH,jQ,t7,xO,981524282,3],p [eZ,jJ,ed,bx,d2,r,e,c,eU,bl,I4,lJ,lK,hB,jK,b,q,bQ] [iA,lr,ha,544497081,1902279111,802275520,ll,g9,1287319870,jU,600024585,jX,rH,581701089,jQ,t7,2268844152,3],p [DW,ix,ed,U,UX,wa,b4,e,f,d,V,c,ec,bo,eN,bl,q,bQ] [6459628003,-54549569224,1819597496,22836577792,4821531716,31712991432,36146795708,16629509484,4622757720,14662214724,33088318872,2370035136,39696008372,3112950120,2771583528,3528408072,85078459932,84],p [UY,ix,ed,U,wa,bj,r,b4,e,d,V,c,ec,bo,lx,bl,q,bQ] [3925229757,-38275187772,610922252,16311841280,21963346492,3301969800,4821531716,23752769056,11878221060,4962688556,23634513480,1692882240,26976711204,2223535800,1979702520,2520291480,61459118768,60],p [V0,ix,ed,U,wa,cT,r,b4,e,f,d,V,c,ec,bl,lz,q,bQ] [3925229757,-38275187772,610922252,16311841280,21963346492,2223535800,4821531716,23752769056,11878221060,3301969800,4962688556,23634513480,1692882240,26976711204,2520291480,1979702520,61459118768,60],p [AA,f0,ix,BV,ed,wa,bj,r,e,M,V,c,h,bY,J,b0,q,bQ] [-72189769,2208013620,-548448668,3338717528,288759076,t7,dY,3240440396,e4,dW,dX,jS,oa,dV,3427584204,rT,5013049016,4],p [AA,f0,ix,ff,cs,Ay,b1,bj,r,e,M,V,h,bY,V5,b,b0,bQ] [-716511273,9939871668,3317480356,3204621540,2443121480,jS,4333293700,dY,5749526288,e4,dW,dX,oa,dV,9781932568,ef,rT,4],p [AA,ix,ed,bx,bj,r,b4,e,M,V,c,DS,eJ,ec,bY,bh,q,bQ] [1308409919,-12758395924,q2,3783050908,dv,q7,oW,dC,dI,dJ,ej,je,lZ,zk,dH,14208984692,ot,20],p [wb,f0,hC,iy,AB,cQ,e,f,eK,V,bo,eN,V6,V7,b,J,q,bQ] [-167225427645,844740157940,888506853876,329737032916,2780280384,120282894592,92650124268,25755364440,35322636104,184349205144,17343579240,15441679656,10424201088,22038530808,162121800204,672557681468,266056910288,468],p [Ib,f0,ix,V8,Ay,i,U,e,f,d,V,bo,eN,V9,b,Va,q,bQ] [-2149533819,10255749868,6359109116,3094300308,rP,8627535112,3262368256,ev,eI,5933985636,eF,eE,eC,t1,fV,3593331952,13251616296,12],p [Ib,f0,ix,i,Vb,e,f,d,V,bo,eN,bl,Vc,Vd,b,Ve,bI,bQ] [-48253912225,255340147700,119407796460,235395712704,39802738820,dC,dv,235318750424,dJ,dI,dH,jj,33805113620,4579994402,fc,8595694724,jc,20],p [wb,f0,hC,Vf,cQ,e,f,W,V,h,bo,eN,Vg,Vh,b,lL,q,bQ] [-9510649897,43875693284,-6153896484,1685168272,41775044840,13461983868,3742232440,64152213480,26785781944,2856330344,2520007240,2243662856,34453990356,116715800,23556159004,9742505716,25637479916,68],p [wb,f0,hC,iy,e,f,eK,V,lw,bo,eN,bl,Vi,b,J,q,bI,bQ] [gI,15672973036,16046817132,6583848524,ev,eI,2011846200,eF,2672777184,eE,eC,ih,hP,fV,26387787204,24890505040,ft,12],p [wb,f0,hC,iy,b1,e,f,d,V,bo,eN,bl,Vj,Vk,b,q,bI,bQ] [-1619381801,8233892772,11204522484,4370015788,10565226616,e4,dY,3788811436,dX,dW,dV,hQ,xG,jS,ef,4772536912,hM,4],p [f0,hC,iy,AB,b1,cQ,bj,e,eK,V,h,bo,eN,Vl,b,lL,q,bQ] [71790249076,57053812812,27930126656,2370035136,66662770284,25188849840,4622757720,16629509484,3917752452,33088318872,3528408072,3112950120,2771583528,15046736733,29098784652,12613274664,153154059856,84],p [f0,hC,iy,AB,b1,cQ,bj,e,eK,V,h,bo,eN,Vm,b,lL,q,bQ] [71790249076,57053812812,27930126656,2370035136,66662770284,25188849840,4622757720,16629509484,3917752452,33088318872,3528408072,3112950120,2771583528,15046736733,29098784652,12613274664,153154059856,84],p [Vn,hC,I3,iy,cQ,AC,bj,r,b4,e,c,h,bo,AD,bl,lL,q,bQ] [-20773666186,AG,-16544159436,2266950517,11425819950,10306666461,2311378860,13502893314,6063940596,8314754742,1185017568,11296581,1556475060,1385791764,1752907455,4624968399,45822108704,42],p [qI,hC,iy,cQ,AC,bj,r,b4,e,c,h,bo,AD,qJ,bl,lL,q,bQ] [-15258946374,AG,2266950517,11425819950,10306666461,2311378860,13502893314,6063940596,8314754742,1185017568,11296581,1556475060,1385791764,5514719812,1752907455,4624968399,45822108704,42],p [hC,iy,cQ,AC,bj,r,b4,e,c,h,bo,AD,bl,Vo,I4,lL,q,bQ] [AG,2266950517,11425819950,10306666461,2311378860,13502893314,6063940596,8314754742,1185017568,11296581,1556475060,1385791764,1752907455,4229506750,16544159436,4624968399,45822108704,42]]
@[reducible] def c42:List FQ.C:=[p [w,U,gb,r,j,f,M,b7,d,c,h,bN,AO,fg,cY,b,AP,q,bc] [780194508,tl,jW,484014708,rd,bn,ja,wN,zo,iZ,jN,2286375552,iN,885854872,g0,1456673080,g0,xt,4],p [w,U,r,j,f,bm,b7,d,c,h,bN,AR,it,fg,cY,b,AS,q,bc] [780194508,tl,484014708,rd,bn,jW,wN,zo,iZ,jN,2286375552,iN,ja,885854872,g0,1456673080,g0,xt,4],p [w,U,r,j,f,b7,d,c,h,bN,tu,it,fg,cY,qb,b,AU,q,bc] [780194508,tl,484014708,rd,bn,wN,zo,iZ,jN,2286375552,jW,ja,885854872,g0,iN,1456673080,g0,xt,4],p [bp,Id,w,U,gb,r,j,f,b7,d,h,qc,cY,du,AY,AZ,b,q,bc] [1771709744,iN,1666049380,tl,72616563,1369869580,rd,bn,wN,zo,jN,2656864088,g0,iZ,ja,66129021,570818208,xt,4],p [bp,w,U,gb,r,b4,j,f,M,b7,d,x,c,h,bN,Bv,cY,AP,bF] [23122140792,xz,ri,wP,xL,xC,xI,6000,y9,xs,yT,yE,x6,xe,34504120536,zg,qa,qa,60],p [bp,w,U,r,b4,j,f,bm,b7,d,x,c,h,bN,eV,it,cY,AS,bF] [23122140792,xz,ri,xL,xC,xI,6000,wP,xs,yT,yE,x6,xe,34504120536,zg,y9,qa,qa,60],p [bp,w,U,r,b4,j,f,b7,d,x,c,h,bN,tu,it,cY,qb,AU,bF] [23122140792,xz,ri,xL,xC,xI,6000,xs,yT,yE,x6,xe,34504120536,wP,y9,qa,zg,qa,60],p [Jt,w,b1,U,r,j,f,b7,x,h,qc,dL,fg,cY,du,AY,AZ,b,bF] [fW,544619172,78897800,735434671,843082352,fq,cN,1036300061,2478287455,ek,2150144877,268115949,524430330,442933683,il,fJ,g4,459885282,3],p [w,U,dT,r,j,f,M,b7,d,c,h,e8,BE,fg,cY,b,BF,q,bf] [yN,t9,wD,yk,wL,wp,576990180,zq,yY,xK,q5,17170757328,wY,ij,lb,wy,lb,yo,30],p [w,U,r,j,f,bm,b7,d,c,h,e8,BH,tJ,fg,cY,b,BI,q,bf] [yN,t9,yk,wL,wp,wD,zq,yY,xK,q5,17170757328,wY,576990180,ij,lb,wy,lb,yo,30],p [w,U,r,j,f,b7,d,c,h,e8,BK,tJ,fg,cY,jx,b,BL,q,bf] [yN,t9,yk,wL,wp,zq,yY,xK,q5,17170757328,wD,576990180,ij,lb,wY,wy,lb,yo,30],p [M8,w,U,r,j,f,M,b7,d,h,BO,fg,cY,iu,M9,Ma,b,q,bf] [wY,yN,t9,yk,wL,wp,569606259,zq,yY,q5,19828631238,ij,lb,xK,7383921,wD,wy,yo,30],p [fj,e9,z,A8,dT,r,f,M,h,da,cf,en,MB,b,MC,J,b0,q,bf] [lM,22339870696,hj,iS,dF,x0,dE,dA,dZ,dG,bR,eG,hj,e2,hj,xp,6479665560,rb,12],p [fj,e9,z,bi,w,dT,f,M,d,h,da,BY,cf,en,BZ,A9,b0,q,bf] [1825124193,-17412701656,-12501995220,539686752,13310249880,879432792,80296275048,461592144,13764652656,659466072,1113840936,14121055476,tf,986264976,14121055476,9963901620,12959331120,31856523120,24],p [fj,e9,z,Aa,dT,r,f,M,h,da,BY,cf,en,BZ,b,J,b0,q,bf] [973417623,-1295456320,-1866482634,6232695834,219858198,7059890004,20074068762,115398036,re,278460234,1866482634,rf,246566244,1866482634,3327562470,9869086716,y8,8099052468,6],p [bp,w,i,U,hx,j,f,M,b7,d,c,h,bU,Db,cY,b,Dc,q,bW] [wZ,wR,yJ,ta,537671880,xf,ya,yP,zw,yl,xU,zs,18034114872,xc,h8,xY,h8,10364628420,60],p [bp,w,i,U,j,f,bm,b7,d,c,h,bU,De,iw,cY,b,Df,q,bW] [wZ,wR,yJ,ta,xf,ya,537671880,zw,yl,xU,zs,18034114872,xc,yP,h8,xY,h8,10364628420,60],p [bp,w,i,U,j,f,b7,d,c,h,bU,tN,iw,cY,qu,b,Dh,q,bW] [wZ,wR,yJ,ta,xf,ya,zw,yl,xU,zs,18034114872,537671880,yP,h8,xc,xY,h8,10364628420,60],p [bp,MW,w,b1,U,hx,j,f,b7,d,h,qv,cY,dn,Dl,Dm,b,q,bW] [wZ,xc,wR,yJ,ta,457444551,xf,ya,zw,yl,zs,20823448932,h8,xU,yP,80227329,xY,15932077284,60],p [bp,w,U,hx,r,j,f,M,b7,d,x,c,h,bU,Ds,cY,b,Dc,bP] [7287441524,q3,yM,gZ,tq,o8,dP,hn,yW,wA,lV,hb,d1,lP,h1,eA,lU,eA,20],p [bp,w,U,r,j,f,bm,b7,d,x,c,h,bU,fC,iw,cY,b,Df,bP] [7287441524,q3,yM,tq,o8,dP,gZ,yW,wA,lV,hb,d1,lP,h1,hn,eA,lU,eA,20],p [bp,w,U,r,j,f,b7,d,x,c,h,bU,tN,iw,cY,qu,b,Dh,bP] [7287441524,q3,yM,tq,o8,dP,yW,wA,lV,hb,d1,lP,gZ,hn,eA,h1,lU,eA,20],p [bp,Nj,w,U,r,j,f,b7,l,W,x,h,qv,cY,dn,Dl,Dm,b,bP] [970700729,45671088,1069734139,943076984,1481658844,xD,cN,731989180,306038749,242794014,17605635,jd,2063029032,418766541,799503414,x3,45152340,229463810,3],p [bp,w,i,U,Aj,j,f,M,b7,d,c,h,dr,DC,cY,b,NO,q,bM] [1481380656,wW,xS,jT,iC,rM,jb,iQ,wO,xW,jh,wQ,2220670896,j3,oX,z7,oX,zt,12]]
@[reducible] def c43:List FQ.C:=[p [bp,w,i,U,j,f,bm,b7,d,c,h,dr,Ak,tU,cY,b,NQ,q,bM] [1481380656,wW,xS,jT,rM,jb,iC,wO,xW,jh,wQ,2220670896,j3,iQ,oX,z7,oX,zt,12],p [bp,w,i,U,j,f,b7,d,c,h,dr,DD,tU,cY,DE,b,NS,q,bM] [1481380656,wW,xS,jT,rM,jb,wO,xW,jh,wQ,2220670896,iC,iQ,oX,j3,z7,oX,zt,12],p [bp,DF,w,b1,U,j,f,b7,d,h,Ao,cY,gH,NU,DG,b,q,ba,bM] [345180098,f2,334142995,668276990,ei,im,f4,283330658,631376356,gq,692639871,144690411,gS,fa,f5,1805909381,841457893,62912665,3],p [tV,bp,DF,b1,U,f,h,cP,cf,dL,gf,NZ,ck,DG,b,J,cd,ba,bM] [-2487568496,10554255402,729070614,30787747347,1180422840,11170386750,1654190532,3819027960,4117368670,3382548753,3204116910,5187926928,236084568,1542573858,124123037808,64828238613,38737779858,43300751451,174],p [w3,lI,cQ,cT,r,b4,e,f,eK,d,V,c,h,ec,bY,w4,BF,q,bQ] [5233639676,q2,t8,dI,q7,oW,dC,dv,tc,rr,dJ,ej,je,zk,dH,eB,eB,ot,20],p [w3,lI,cQ,r,b4,e,M,eK,d,V,c,h,ec,lx,w6,w4,BI,q,bQ] [5233639676,q2,t8,q7,oW,dC,dI,tc,rr,dJ,ej,je,zk,dH,dv,eB,eB,ot,20],p [w3,lI,cQ,r,b4,e,eK,d,V,c,h,ec,DY,w6,w4,DZ,BL,q,bQ] [5233639676,q2,t8,q7,oW,dC,tc,rr,dJ,ej,je,zk,dI,dv,eB,dH,eB,ot,20],p [w3,UK,lI,cQ,d2,r,e,eK,d,c,h,Az,UL,w4,hB,UM,UN,q,bQ] [1818311085,296955378,3117726927,2670843239,83886303,3984177210,1781733159,3020103145,901361288,253932336,378043722,7491020139,251636124,1422736596,3545177022,495295470,333530370,12429483486,9],p [qI,eZ,jJ,i,e,c,fz,US,qJ,dL,lJ,lK,UU,jK,b,J,cd,q,bQ] [-412232054,1260145740,oj,466030404,lW,106280937,10232591136,315036435,tj,4137464940,oy,618294084,63007287,om,2078484618,9698592366,6725199066,8027210091,6]]
end _F10_0
private theorem _k0:FQ.allOk 1 _F10_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F10_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F10_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F10_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F10_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F10_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _F10_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _F10_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 11 _F10_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _F10_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 14 _F10_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _F10_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 15 _F10_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 15 _F10_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _F10_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F10_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F10_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F10_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _F10_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _F10_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _F10_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 16 _F10_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 16 _F10_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 16 _F10_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 16 _F10_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 16 _F10_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 16 _F10_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 16 _F10_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 16 _F10_0.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 16 _F10_0.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 16 _F10_0.c30=true:=by decide +kernel
private theorem _k31:FQ.allOk 17 _F10_0.c31=true:=by decide +kernel
private theorem _k32:FQ.allOk 17 _F10_0.c32=true:=by decide +kernel
private theorem _k33:FQ.allOk 17 _F10_0.c33=true:=by decide +kernel
private theorem _k34:FQ.allOk 17 _F10_0.c34=true:=by decide +kernel
private theorem _k35:FQ.allOk 17 _F10_0.c35=true:=by decide +kernel
private theorem _k36:FQ.allOk 17 _F10_0.c36=true:=by decide +kernel
private theorem _k37:FQ.allOk 17 _F10_0.c37=true:=by decide +kernel
private theorem _k38:FQ.allOk 17 _F10_0.c38=true:=by decide +kernel
private theorem _k39:FQ.allOk 17 _F10_0.c39=true:=by decide +kernel
private theorem _k40:FQ.allOk 17 _F10_0.c40=true:=by decide +kernel
private theorem _k41:FQ.allOk 17 _F10_0.c41=true:=by decide +kernel
private theorem _k42:FQ.allOk 18 _F10_0.c42=true:=by decide +kernel
private theorem _k43:FQ.allOk 18 _F10_0.c43=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashF256x68p3adbdd4aa1:Rules53 .f 256 ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q4:=h.pay.pos;have Q5:=h.q.he.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F2:=h.q.hr;have F4:=h.q.hX;have F6:=h.limit;have F7:=h.cz;have F8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact _P fun z=>FQ.f15 _k11 5 t0 ezr h.so erz ue F1 Q1 F7 l0 x0 y0 un Q9 Q4 F8 z
  ·rcases h.noGPay with m1|⟨m1,u1⟩|m1
   ·exact False.elim (FQ.f8 _k7 5 m1 h.so Q8 h.b0 Q7 Q5 t0 az hz.hw)
   ·rcases h.cash67 with m2|⟨m2,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m2)
    ·rcases splitGap53 h.modT (by decide) (130) with m4|m4
     ·rcases step53 k (63) with m0|m0
      ·exact _P fun z=>FQ.f16 _k15 19 ezr av erz F0 F7 Q7 F2 Q5 Q9 t0 F4 y0 m9 m4 F8 m0 z
      ·exact _P fun z=>FQ.f16 _k15 20 h.pay.floor ezr m0 erz ue F0 F7 h.q.ha Q7 F2 Q9 F4 y0 ur m9 F8 z
     ·exact _P fun z=>FQ.f16 _k15 21 h.pay.floor ezr ez erz F0 F7 h.q.ha Q7 F2 Q5 Q9 t0 F4 y0 m4 F8 z
   ·rcases h.zeros60 with ⟨m2,m9⟩|⟨m2,m9⟩|⟨m2,m9,k3,u3⟩|⟨m2,m9,k3,u3⟩|⟨m2,m9,k3,u3⟩|⟨m2,m9,k3,u3⟩|⟨m2,m9,k3,u3⟩
    ·rcases h.cash67 with m4|⟨m4,u2⟩
     ·exact False.elim (FQ.f1 _k0 0 m2 m4)
     ·exact _P fun z=>FQ.f16 _k15 22 ezr ez erz F0 F7 Q7 F2 Q9 t0 F4 y0 u2 m1 az F8 hz.hw z
    ·exact _P fun z=>FQ.f16 _k15 23 ezr ez F0 Q1 F7 Q7 un Q9 t0 F4 y0 m1 F8 F6 m9 Q6 z
    ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u2⟩|m4|m4|m4
     ·exact False.elim (FQ.f1 _k0 0 m4 m2)
     ·exact False.elim (FQ.f3 _k2 0 m9 m4)
     ·exact _P fun z=>FQ.f16 _k16 0 ez k3 erz F0 F7 Q7 F2 Q9 t0 F4 y0 ut u3 F8 m2 m4 z
     ·exact _P fun z=>FQ.f16 _k16 1 ez erz F0 m4 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
     ·exact _P fun z=>FQ.f16 _k16 2 ezr erz F0 u2 m4 Q1 F7 Q7 F2 un Q9 t0 F4 y0 F8 F6 z
     ·exact _P fun z=>FQ.f16 _k16 3 Q8 k3 erz F0 m4 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 z
     ·exact _P fun z=>FQ.f16 _k16 4 ezr Q8 erz F0 m4 Q1 F7 Q7 un Q5 Q9 t0 F4 y0 F8 F6 z
     ·exact _P fun z=>FQ.f16 _k16 5 ezr Q8 erz F0 m4 Q1 F7 Q7 un Q5 Q9 t0 F4 y0 F8 F6 z
    ·rcases h.zero66 with m4|m4|m4|m4
     ·exact False.elim (FQ.f1 _k0 0 m4 m2)
     ·exact False.elim (FQ.f3 _k2 0 m9 m4)
     ·rcases h.zero67 with m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 0 m9 m0)
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m2)
       ·exact False.elim (FQ.f3 _k2 0 m9 m3)
       ·exact _P fun z=>FQ.f16 _k16 6 erz F0 m0 F7 F2 Q5 Q9 t0 F4 y0 ut u3 F8 m2 m3 hz.hw z
       ·exact _P fun z=>FQ.f16 _k16 7 Q8 erz F0 m3 F7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 hz.hw z
       ·exact _P fun z=>FQ.f16 _k16 8 ezr erz F0 u8 m3 Q1 F7 F2 un Q9 t0 F4 y0 F8 F6 m4 z
       ·exact _P fun z=>FQ.f16 _k16 9 ezr Q8 erz F0 m3 F7 F2 Q9 t0 F4 y0 ut u3 F8 m2 m4 z
       ·exact _P fun z=>FQ.f16 _k16 10 Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 F6 m4 z
       ·exact _P fun z=>FQ.f16 _k16 11 Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 F6 m4 z
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m2)
       ·exact False.elim (FQ.f3 _k2 0 m9 m3)
       ·exact _P fun z=>FQ.f16 _k16 12 ezr erz F0 u4 F7 F2 Q9 t0 F4 y0 ut u3 F8 m2 m3 m4 z
       ·exact _P fun z=>FQ.f16 _k16 7 Q8 erz F0 m3 F7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 hz.hw z
       ·exact _P fun z=>FQ.f16 _k16 13 Q8 erz F0 u8 m3 F7 F2 Q9 t0 F4 y0 ut F8 m2 F6 m4 z
       ·exact _P fun z=>FQ.f16 _k16 9 ezr Q8 erz F0 m3 F7 F2 Q9 t0 F4 y0 ut u3 F8 m2 m4 z
       ·exact _P fun z=>FQ.f16 _k16 10 Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 F6 m4 z
       ·exact _P fun z=>FQ.f16 _k16 11 Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 F6 m4 z
      ·exact _P fun z=>FQ.f16 _k16 14 ezr Q8 erz F0 m0 F7 F2 Q9 t0 F4 y0 ut u3 F8 m2 m4 z
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m2)
       ·exact False.elim (FQ.f3 _k2 0 m9 m3)
       ·exact _P fun z=>FQ.f16 _k16 15 ezr erz F0 m0 F7 F2 Q9 t0 F4 y0 ut u3 F8 m2 m3 m4 z
       ·exact _P fun z=>FQ.f16 _k16 16 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
       ·exact _P fun z=>FQ.f16 _k16 13 Q8 erz F0 u8 m3 F7 F2 Q9 t0 F4 y0 ut F8 m2 F6 m4 z
       ·exact _P fun z=>FQ.f16 _k16 9 ezr Q8 erz F0 m3 F7 F2 Q9 t0 F4 y0 ut u3 F8 m2 m4 z
       ·exact _P fun z=>FQ.f16 _k16 10 Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 F6 m4 z
       ·exact _P fun z=>FQ.f16 _k16 11 Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 F6 m4 z
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m2)
       ·exact False.elim (FQ.f3 _k2 0 m9 m3)
       ·exact _P fun z=>FQ.f16 _k16 17 ezr erz F0 m0 F7 F2 Q9 t0 F4 y0 ut u3 F8 m2 m3 m4 z
       ·exact _P fun z=>FQ.f16 _k16 16 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
       ·exact _P fun z=>FQ.f16 _k16 13 Q8 erz F0 u8 m3 F7 F2 Q9 t0 F4 y0 ut F8 m2 F6 m4 z
       ·exact _P fun z=>FQ.f16 _k16 9 ezr Q8 erz F0 m3 F7 F2 Q9 t0 F4 y0 ut u3 F8 m2 m4 z
       ·exact _P fun z=>FQ.f16 _k16 10 Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 F6 m4 z
       ·exact _P fun z=>FQ.f16 _k16 11 Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 F6 m4 z
     ·exact _P fun z=>FQ.f16 _k16 18 ezr erz ue F0 F1 Q1 F7 un Q9 t0 F4 y0 u3 F8 m4 Q6 z
    ·exact _P fun z=>FQ.f16 _k16 19 ez k3 erz F0 F7 Q7 F2 Q9 t0 F4 y0 ut u3 F8 m2 re z
    ·rcases h.zero67 with m4|m4|m4|⟨m4,u2⟩|m4|m4|m4
     ·exact False.elim (FQ.f1 _k0 0 m4 m2)
     ·exact False.elim (FQ.f3 _k2 0 m9 m4)
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 0 m9 m0)
      ·exact _P fun z=>FQ.f16 _k16 20 erz F0 m4 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u3 F8 m2 m0 z
      ·exact _P fun z=>FQ.f16 _k16 1 ez erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k16 21 ez erz F0 u4 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k16 22 ezr ez erz F0 m0 Q1 F7 un Q5 Q9 t0 F4 y0 u3 F8 hz.hw z
      ·exact _P fun z=>FQ.f16 _k16 23 ezr ez erz F0 m0 Q1 F7 Q7 un Q5 Q9 t0 F4 y0 F8 F6 z
      ·exact _P fun z=>FQ.f16 _k17 0 ezr ez erz F0 m0 Q1 F7 un Q5 Q9 t0 F4 y0 F8 F6 hz.hw z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 0 m9 m0)
      ·exact _P fun z=>FQ.f16 _k17 1 ezr erz F0 u2 m4 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 m0 z
      ·exact _P fun z=>FQ.f16 _k16 1 ez erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k17 2 ez erz F0 u4 m0 F7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k17 3 ez erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u3 F8 m2 z
      ·exact _P fun z=>FQ.f16 _k17 4 ez erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k17 5 ez erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
     ·exact _P fun z=>FQ.f16 _k17 6 Q8 erz F0 m4 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u3 F8 m2 z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 0 m9 m0)
      ·exact _P fun z=>FQ.f16 _k17 7 ezr erz F0 m4 F7 Q7 F2 Q9 t0 F4 y0 ut u3 F8 m2 m0 z
      ·exact _P fun z=>FQ.f16 _k17 8 ezr ez erz F0 m0 F7 Q7 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k17 2 ez erz F0 u4 m0 F7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k17 9 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u3 F8 m2 z
      ·exact _P fun z=>FQ.f16 _k17 10 ez Q8 erz F0 m0 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k17 11 ez Q8 erz F0 m0 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 F6 z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 0 m9 m0)
      ·exact _P fun z=>FQ.f16 _k17 12 ezr erz F0 m4 F7 F2 Q9 t0 F4 y0 ut u3 F8 m2 m0 re z
      ·exact _P fun z=>FQ.f16 _k17 13 ezr ez erz F0 m0 F7 Q5 Q9 t0 F4 y0 ut F8 m2 F6 hz.hw z
      ·exact _P fun z=>FQ.f16 _k17 2 ez erz F0 u4 m0 F7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k17 9 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u3 F8 m2 z
      ·exact _P fun z=>FQ.f16 _k17 10 ez Q8 erz F0 m0 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k17 11 ez Q8 erz F0 m0 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 F6 z
    ·rcases h.zero67 with m4|m4|m4|⟨m4,u2⟩|m4|m4|m4
     ·exact False.elim (FQ.f1 _k0 0 m4 m2)
     ·exact False.elim (FQ.f3 _k2 0 m9 m4)
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 0 m9 m0)
      ·exact _P fun z=>FQ.f16 _k17 14 erz F0 m4 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u3 F8 m2 m0 z
      ·exact _P fun z=>FQ.f16 _k16 1 ez erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k16 2 ezr erz F0 u4 m0 Q1 F7 Q7 F2 un Q9 t0 F4 y0 F8 F6 z
      ·exact _P fun z=>FQ.f16 _k17 15 ez erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u3 F8 m2 z
      ·exact _P fun z=>FQ.f16 _k17 4 ez erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k17 0 ezr ez erz F0 m0 Q1 F7 un Q5 Q9 t0 F4 y0 F8 F6 hz.hw z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 0 m9 m0)
      ·exact _P fun z=>FQ.f16 _k17 16 ezr erz F0 u2 F7 Q7 F2 Q9 t0 F4 y0 ut u3 F8 m2 m0 z
      ·exact _P fun z=>FQ.f16 _k16 7 Q8 erz F0 m0 F7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 hz.hw z
      ·exact _P fun z=>FQ.f16 _k17 2 ez erz F0 u4 m0 F7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k17 15 ez erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u3 F8 m2 z
      ·exact _P fun z=>FQ.f16 _k17 4 ez erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k17 5 ez erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
     ·exact _P fun z=>FQ.f16 _k17 17 Q8 erz F0 m4 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u3 F8 m2 z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 0 m9 m0)
      ·exact _P fun z=>FQ.f16 _k17 18 ezr erz F0 m4 F7 Q7 F2 Q9 t0 F4 y0 ut u3 F8 m2 m0 z
      ·exact _P fun z=>FQ.f16 _k16 1 ez erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k17 2 ez erz F0 u4 m0 F7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k17 19 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u3 F8 m2 z
      ·exact _P fun z=>FQ.f16 _k17 10 ez Q8 erz F0 m0 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k17 11 ez Q8 erz F0 m0 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 F6 z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 0 m9 m0)
      ·exact _P fun z=>FQ.f16 _k17 20 ezr erz F0 m4 F7 F2 Q9 t0 F4 y0 ut u3 F8 m2 m0 re z
      ·exact _P fun z=>FQ.f16 _k17 13 ezr ez erz F0 m0 F7 Q5 Q9 t0 F4 y0 ut F8 m2 F6 hz.hw z
      ·exact _P fun z=>FQ.f16 _k17 2 ez erz F0 u4 m0 F7 F2 Q5 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k17 19 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u3 F8 m2 z
      ·exact _P fun z=>FQ.f16 _k17 10 ez Q8 erz F0 m0 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k17 11 ez Q8 erz F0 m0 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m2 F6 z
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.fix with m1|⟨m1,u1,u5⟩
   ·rcases splitGap53 h.q.hp (by decide) (31) with m2|m2
    ·exact False.elim (FQ.f6 _k5 1 ez kwz Q7 tf m2)
    ·rcases splitMultiple53 hb0 (by decide) (-2) with m4|m4
     ·exact _P fun z=>FQ.f15 _k11 6 ez F0 kwz F1 F7 Q9 Q4 F4 y0 kz ut m4 F8 m1 Q6 z
     ·rcases h.neg hz with m0|⟨m0,u4⟩
      ·rcases h.vCases with m3|⟨m3,u8,k8,p3,n8,n3⟩
       ·exact _P fun z=>FQ.f15 _k11 7 h.so F0 F1 F7 Q9 Q4 F4 y0 m2 ut m4 F8 m1 m3 Q6 z
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m3
        exact _P fun z=>FQ.f15 _k11 8 m3 ve F0 F1 Q1 F7 m0 Q9 Q4 p3 F4 y0 tf F8 n3 z
      ·exact _P fun z=>FQ.f15 _k11 9 ez F0 F1 F7 Q9 Q4 F4 y0 m2 ut m4 F8 m1 u4 m0 z
   ·rcases h.cash67 with m2|⟨m2,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m2)
    ·rcases h.uCases with m4|⟨m4,u2,k1,u6,p0⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with m0|m0
      ·exact False.elim (FQ.f6 _k5 1 ez kwz Q7 tf m0)
      ·rcases splitGap53 h.modT (by decide) (0) with m3|m3
       ·exact False.elim (FQ.f2 _k1 4 m1 m3 m4)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with m8|m8
        ·exact _P fun z=>FQ.f15 _k11 10 ez F0 kwz F7 Q9 Q4 F4 y0 m3 m8 h.q.hK F8 u1 m4 Q6 z
        ·exact _P fun z=>FQ.f15 _k11 11 h.so F0 F1 F7 Q9 Q4 F4 y0 m0 m8 m3 F8 u1 m4 Q6 z
     ·rcases splitGap53 h.q.hp (by decide) (31) with m0|m0
      ·exact False.elim (FQ.f6 _k5 1 ez kwz Q7 tf m0)
      ·rcases step53 T (15) with m3|m3
       ·rcases h.neg hz with m8|⟨m8,k4⟩
        ·rcases step53 T (10) with u0|u0
         ·exact _P fun z=>FQ.f16 _k17 21 F0 F1 F7 m8 Q9 m4 k1 F4 y0 tf m9 F8 u0 u1 uk Q6 z
         ·rcases splitGap53 h.modT (by decide) (2) with k2|k2
          ·exact False.elim (FQ.f2 _k1 5 u0 k2 um)
          ·exact _P fun z=>FQ.f15 _k11 12 ez F0 F7 m8 Q9 Q4 m4 F4 y0 k2 tf F8 u1 uk Q6 z
        ·rcases splitGap53 h.modT (by decide) (3) with u0|u0
         ·rcases splitMultiple53 hb0 (by decide) (-2) with k2|k2
          ·exact _P fun z=>FQ.f16 _k17 22 F0 kwz F1 F7 Q9 k1 F4 y0 k2 m9 u0 F8 u1 um Q6 m8 z
          ·exact _P fun z=>FQ.f16 _k17 23 F0 kwz F1 F7 Q9 k1 F4 y0 m0 k2 m9 u0 F8 u1 um m8 z
         ·exact False.elim (FQ.f2 _k1 6 m4 u0 m3)
       ·rcases splitGap53 h.modT (by decide) (3) with m8|m8
        ·exact False.elim (FQ.f2 _k1 7 m3 m8 um)
        ·rcases splitMultiple53 hb0 (by decide) (-2) with u0|u0
         ·exact _P fun z=>FQ.f15 _k11 13 ez F0 kwz F7 Q9 Q4 F4 y0 m8 u0 F8 u1 uk um Q6 z
         ·exact _P fun z=>FQ.f15 _k11 14 F0 F1 F7 Q9 Q4 F4 y0 m0 u0 m8 F8 u1 uk um Q6 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q4:=h.pay.pos;have Q5:=h.q.he.1;have F0:=h.q.hL;have F1:=h.q.hi;have F4:=h.q.hX;have F7:=h.cz;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m6,m5⟩|⟨m6,m5⟩
  ·rcases h.fix with m1|⟨m1,u1,u5⟩
   ·rcases hf with m2|m2
    ·rcases more (by omega) with m4|m4
     ·exact _P fun z=>FQ.f17 _k33 7 G0 ie m4 F0 F1 F7 h.q.ha Q5 Q4 hg F4 ut m5 m2 cm h.bi m1 z
     ·exact _P fun z=>FQ.f16 _k18 0 G0 ie uv F0 F1 F7 Q4 hg F4 ut m6 m4 m5 cm h.bi m1 z
    ·rcases more (by omega) with m4|m4
     ·exact _P fun z=>FQ.f17 _k33 8 G0 ie m4 F0 F1 h.b0 F7 h.q.ha Q5 Q4 hg F4 ut m6 m5 cm m1 z
     ·exact _P fun z=>FQ.f16 _k18 0 G0 ie uv F0 F1 F7 Q4 hg F4 ut m6 m4 m5 cm h.bi m1 z
   ·rcases h.cash67 with m2|⟨m2,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m2)
    ·rcases hf with m4|m4
     ·rcases more (by omega) with m0|m0
      ·exact _P fun z=>FQ.f17 _k33 9 G0 m0 av F0 F1 F7 h.q.ha Q5 Q4 m1 hg F4 m5 m4 cm h.bi u1 z
      ·exact _P fun z=>FQ.f16 _k18 1 G0 ie F0 F7 Q5 Q4 m1 hg F4 m6 m0 m5 cm h.bi u1 um z
     ·rcases more (by omega) with m0|m0
      ·exact _P fun z=>FQ.f17 _k33 10 G0 m0 av F0 F1 h.b0 F7 h.q.ha h.q.hv.1 Q5 Q4 m1 hg F4 m6 m5 cm z
      ·exact _P fun z=>FQ.f16 _k18 1 G0 ie F0 F7 Q5 Q4 m1 hg F4 m6 m0 m5 cm h.bi u1 um z
  ·exact _P fun z=>FQ.f16 _k18 2 her G0 ie F0 m6 F1 F7 Q4 hg m5 F4 ut cm h.bi gr um z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q4:=h.pay.pos;have Q5:=h.q.he.1;have Q9:=h.q.hc;have F1:=h.q.hi;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m7|m7
  ·specialize eqn m7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f18 _k42 4 hk G0 av hX F1 h.b0 Q1 F7 hL h.q.ha h.q.hv.1 Q5 Q9 Q4 hg wax1 m1 wax0 z
    ·exact _P fun z=>FQ.f17 _k33 11 hk G0 ie uv hX F1 F7 hL Q9 Q4 hg wax1 ut m1 F8 wax0 um z
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f18 _k42 5 hk G0 av F1 h.b0 Q1 F7 wax2 h.q.ha h.q.hv.1 Q5 Q9 Q4 hg wax3 wax1 m1 wax0 z
    ·exact _P fun z=>FQ.f17 _k33 12 hk G0 ie uv F1 F7 wax2 Q9 Q4 hg wax3 wax1 ut m1 F8 wax0 um z
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f18 _k42 6 hk G0 av F1 h.b0 Q1 F7 h.q.ha h.q.hv.1 Q5 Q9 Q4 hg wax2 wax1 m1 wax3 wax0 z
    ·exact _P fun z=>FQ.f17 _k33 13 hk G0 ie uv F1 F7 Q9 Q4 hg wax2 wax1 ut wax3 m1 F8 wax0 um z
   ·exact _P fun z=>FQ.f16 _k18 3 m7 hk G0 ie F1 Q1 F7 un Q9 Q4 rv ur wax1 wax2 wax0 F8 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m1|m1
   ·exact _P fun z=>FQ.f18 _k42 7 y G0 ie av F1 Q1 F7 h.q.ha Q5 Q4 m7 ur hs m1 cm lmu xmu F8 z
   ·rcases nearDiv53 nuq with m2|⟨m2,m9⟩
    ·exact _P fun z=>FQ.f17 _k33 14 hk y G0 ie uv F1 F7 Q4 m7 ut m1 cm lmu xmu F8 m2 um z
    ·rcases h.bucket hg with m4|⟨m4,u2⟩|⟨m4,u2⟩|⟨m4,u2⟩
     ·exact False.elim (FQ.f1 _k0 1 m4 m7)
     ·exact _P fun z=>FQ.f17 _k33 15 hk u2 y G0 ie F1 Q1 F7 un Q4 m7 rv ur m2 m9 xmu F8 z
     ·exact _P fun z=>FQ.f17 _k33 16 m4 hk y G0 ie F1 Q1 F7 un Q4 u2 rv ur m2 m9 xmu F8 z
     ·exact _P fun z=>FQ.f17 _k33 17 hk y G0 ie ue F1 Q1 F7 Q5 Q4 ut u2 m2 m1 cm xmu F8 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q3:=h.pay.floor;have Q4:=h.pay.pos;have Q5:=h.q.he.1;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F4:=h.q.hX;have F7:=h.cz;have F8:=h.bi;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k0⟩|⟨m7,k0⟩|⟨m7,k0⟩
  ·specialize one m7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 2 wax0 high.eq G0 Q8 hw F9 Q7 F3 hg)
   ·exact False.elim (FQ.f8 _k7 3 wax0 high.eq G0 Q8 hw F9 Q7 F3 hg)
   ·exact _P fun z=>FQ.f17 _k33 18 wax0 high.eq G0 ie av hw F9 Q1 F7 wax1 F3 Q7 Q9 Q4 hg F4 wax2 z
   ·exact _P fun z=>FQ.f17 _k33 19 wax0 high.eq G0 av F0 F1 F9 Q1 F7 F3 Q7 Q5 Q9 Q4 hg wax1 F4 z
   ·exact _P fun z=>FQ.f17 _k33 20 wax0 high.eq G0 av wax2 F1 F9 Q1 F7 wax1 F3 Q7 Q5 Q9 Q4 hg wax3 z
   ·rcases splitGap53 h.q.hp (by decide) (89) with m1|m1
    ·rcases step53 k (165) with m2|m2
     ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 15 wax0 high.eq G0 Q8 F9 Q7 F3 hg m2)
     ·exact _P fun z=>FQ.f17 _k33 21 wax0 high.eq m2 av la F0 F9 Q1 F7 wax1 F3 Q7 Q9 Q4 hg wax2 m1 z
    ·rcases h.uCases with m2|⟨m2,m9,k3,u3,p4⟩
     ·rcases h.highCash64 high with ⟨m4,u2⟩|m4|⟨m4,u2,k1,u6⟩|⟨m4,u2,k1,u6⟩
      ·rcases splitGap53 h.modT (by decide) (0) with m0|m0
       ·exact False.elim (FQ.f2 _k1 4 m4 m0 m2)
       ·exact _P fun z=>FQ.f16 _k18 4 wax0 m7 G0 ie F0 F1 F7 wax1 Q5 Q9 Q4 wax2 m1 m0 F8 m2 z
      ·exact _P fun z=>FQ.f17 _k33 22 wax0 m7 high.eq ie F0 F1 Q1 F7 wax1 Q5 Q9 Q4 wax2 m1 F8 m4 m2 z
      ·exact _P fun z=>FQ.f17 _k33 23 wax0 high.eq G0 ie F0 F1 F9 Q1 F7 wax1 Q5 Q9 Q4 u2 hg wax2 m2 z
      ·exact _P fun z=>FQ.f17 _k34 0 wax0 high.eq Q3 G0 Q8 F0 F9 Q1 F7 wax1 Q7 Q9 hg wax2 k1 m2 h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k34 1 wax0 high.eq G0 uv F0 F1 F9 F7 wax1 Q5 Q9 Q4 m9 hg k3 wax2 um z
   ·rcases h.mains60 high with ⟨m1,u1⟩|⟨m1,u1,u5,u7⟩|⟨m1,u1,u5,u7⟩|⟨m1,u1,u5,u7,k5⟩|⟨m1,u1,u5,u7,k5⟩
    ·rcases h.cash67 with m2|⟨m2,m9⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·rcases splitGap53 h.q.hp (by decide) (85) with m4|m4
      ·rcases splitGap53 h.modT (by decide) (87) with m0|m0
       ·rcases step53 r (170) with m3|m3
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 16 lm Q8 ie Q7 F3 hg m3)
        ·exact _P fun z=>FQ.f17 _k34 2 wax0 m7 high.eq lm Q3 m3 av F7 wax1 Q9 wax2 F4 m9 m0 m4 F8 high.w2 z
       ·rcases step53 w (341) with m3|m3
        ·exact _P fun z=>FQ.f17 _k34 3 wax0 high.eq Q3 av F1 F7 wax1 Q7 un Q9 hg wax2 F4 m0 m4 F8 m3 z
        ·rcases h.vCases with m8|⟨m8,k4,p5,p6,p8,n9⟩
         ·rcases h.uCases with u0|⟨u0,k9,n4,n7,n5⟩
          ·rcases splitGap53 h.modT (by decide) (88) with k2|k2
           ·exact _P fun z=>FQ.f17 _k34 4 wax0 m7 high.eq lm m3 ie F7 wax1 Q9 wax2 F4 m9 k2 m4 F8 m8 u0 z
           ·exact _P fun z=>FQ.f17 _k34 5 wax0 m7 high.eq lm Q3 m3 ie F7 wax1 Q9 wax2 F4 k2 m4 F8 m8 u0 z
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 9 lm Q8 Q7 hg n4 m4 h.q.he.2)
         ·exact False.elim (FQ.f2 _k1 8 un m0 p8)
      ·rcases h.uCases with m0|⟨m0,u4,k7,p1,n2⟩
       ·rcases step53 p (304) with m3|m3
        ·rcases step53 T (340) with m8|m8
         ·rcases step53 k (213) with u0|u0
          ·exact False.elim (FQ.f11 _k8 17 wax0 high.eq m7 lm ie Q7 un high.w5 m9 u0 m3 m8)
          ·exact _P fun z=>FQ.f17 _k34 6 wax0 m7 high.eq Q3 u0 ie F7 wax1 Q9 wax2 F4 high.w5 m9 F8 m8 m0 m3 z
         ·rcases step53 k (213) with u0|u0
          ·exact _P fun z=>FQ.f17 _k34 7 wax0 m7 high.eq Q3 ie F7 wax1 Q7 Q9 wax2 F4 m4 high.w5 m9 F8 u0 m0 z
          ·exact _P fun z=>FQ.f17 _k34 8 wax0 m7 high.eq Q3 u0 Q8 ie F7 wax1 Q9 wax2 F4 m4 m9 F8 m0 m3 z
        ·rcases step53 k (213) with m8|m8
         ·exact _P fun z=>FQ.f17 _k34 9 wax0 m7 high.eq m3 ie F7 wax1 Q7 Q9 wax2 F4 m4 high.w5 m9 F8 m8 m0 z
         ·exact _P fun z=>FQ.f17 _k34 10 wax0 m7 high.eq Q3 m8 ie F1 F7 wax1 Q9 wax2 F4 m4 m9 F8 m0 high.w2 z
       ·rcases step53 k (213) with m3|m3
        ·exact _P fun z=>FQ.f17 _k34 11 wax0 m7 high.eq Q3 ie F7 wax1 Q7 Q9 wax2 F4 m4 high.w5 m9 F8 m3 um z
        ·exact _P fun z=>FQ.f17 _k34 12 wax0 m7 high.eq Q3 m3 uv F1 F7 wax1 Q5 Q9 m0 k7 wax2 F4 m9 F8 z
    ·rcases splitGap53 h.q.hp (by decide) (85) with m2|m2
     ·rcases step53 r (170) with m4|m4
      ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 18 high.eq lm Q8 u1 Q7 F3 hg m4)
      ·exact _P fun z=>FQ.f17 _k34 13 wax0 m7 high.eq m4 Q8 F7 wax1 Q9 wax2 F4 ut u5 u7 m2 F8 m1 high.w2 z
     ·exact _P fun z=>FQ.f17 _k34 14 wax0 m7 high.eq ie u1 F1 F7 wax1 Q9 wax2 F4 m2 ut u5 u7 F8 m1 z
    ·rcases h.vCases with m2|⟨m2,m9,k3,u3,p4,p2⟩
     ·exact _P fun z=>FQ.f17 _k34 15 wax0 m7 high.eq lm F1 F7 wax1 F3 Q9 u1 wax2 F4 ut u7 F8 m1 m2 z
     ·exact False.elim (FQ.f6 _k5 0 m2 m9 F1 u5 h.q.he.2 high.w2)
    ·exact _P fun z=>FQ.f17 _k34 16 wax0 m7 high.eq lm ie F7 wax1 Q7 Q5 Q9 wax2 F4 ut u1 u7 F8 m1 z
    ·exact _P fun z=>FQ.f17 _k34 16 wax0 m7 high.eq lm ie F7 wax1 Q7 Q5 Q9 wax2 F4 ut u1 u7 F8 m1 z
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f17 _k34 17 m7 high.eq lm Q3 ie av F0 Q1 F7 Q7 Q5 Q9 F4 y7 wax0 F8 high.w2 z
    ·exact _P fun z=>FQ.f17 _k34 18 m7 high.eq lm Q3 ie av F0 Q1 F7 Q7 Q5 Q9 wax1 F4 ge8 F8 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k34 19 m7 high.eq k0 lm G0 av F0 F1 Q1 F7 un Q5 Q4 F4 y F8 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k34 20 m7 high.eq lm G0 av F0 F1 Q1 F7 un Q5 Q4 F4 y k0 F8 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k34 21 high.eq G0 av F0 F1 Q1 F7 F3 Q7 Q5 Q4 F4 y m7 k0 F8 high.w2 z
theorem cashP512x68p46387853e5:Rules53 .p 512 ⟨1731242079,1176648334,-1644847786,389837557,960025521,-1349847078,-337864643,0,88595797,5000,27477753,41094374,-465315356,3345678127,19233006,36643033,46410039⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q3:=h.pay.floor;have Q4:=h.pay.pos;have Q5:=h.q.he.1;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F2:=h.q.hr;have F4:=h.q.hX;have F6:=h.limit;have F7:=h.cz;have F8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨m6,m5,u9,k6⟩|⟨m6,m5,u9,k6,p9⟩|⟨m6,m5⟩|⟨m6,m5,u9⟩|⟨m6,m5⟩|⟨m6,m5,u9⟩|⟨m6,m5,u9⟩|⟨m6,m5⟩
  ·exact _P fun z=>FQ.f15 _k11 15 m6 ezr h.so erz F1 Q1 F7 m5 u9 k6 Q7 Q9 Q4 F8 re z
  ·exact _P fun z=>FQ.f15 _k11 16 m6 ezr h.so erz F1 Q1 m5 u9 Q7 Q9 Q4 k6 p9 F8 re z
  ·rcases h.noGPay with m1|⟨m1,u1⟩|m1
   ·exact False.elim (FQ.f8 _k7 6 m6 m1 h.so Q8 h.b0 Q7 Q5 az hz.hw)
   ·rcases h.cash67 with m2|⟨m2,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m2)
    ·exact _P fun z=>FQ.f16 _k18 5 m6 Q3 ezr Q8 av erz F0 F7 Q7 F2 Q5 Q9 F4 m5 m9 F8 z
   ·rcases h.zeros60 with ⟨m2,m9⟩|⟨m2,m9⟩|⟨m2,m9,k3,u3⟩|⟨m2,m9,k3,u3⟩|⟨m2,m9,k3,u3⟩|⟨m2,m9,k3,u3⟩|⟨m2,m9,k3,u3⟩
    ·rcases h.cash67 with m4|⟨m4,u2⟩
     ·exact False.elim (FQ.f1 _k0 0 m2 m4)
     ·exact _P fun z=>FQ.f16 _k18 6 m6 ezr Q8 av erz F0 F7 Q7 F2 Q5 Q9 F4 m5 u2 m1 F8 z
    ·exact _P fun z=>FQ.f16 _k18 7 m6 ezr ez F0 F1 Q1 F7 un Q9 F4 m5 m1 F8 F6 m9 h.q.he.2 z
    ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u2⟩|m4|m4|m4
     ·exact False.elim (FQ.f1 _k0 0 m4 m2)
     ·exact False.elim (FQ.f3 _k2 0 m9 m4)
     ·exact _P fun z=>FQ.f16 _k18 8 m6 ez k3 erz F0 F7 Q7 F2 Q9 F4 m5 ut u3 F8 m2 m4 z
     ·exact _P fun z=>FQ.f16 _k18 9 m6 ez erz F0 m4 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
     ·exact _P fun z=>FQ.f16 _k18 10 m6 ezr ez erz F0 u2 Q1 F7 un Q5 Q9 F4 m5 F8 F6 hz.hw z
     ·exact _P fun z=>FQ.f16 _k18 11 m6 ez k3 erz F0 m4 F7 F2 Q5 Q9 F4 m5 ut F8 m2 hz.hw z
     ·exact _P fun z=>FQ.f16 _k18 12 m6 ezr ez erz F0 m4 Q1 F7 un Q5 Q9 F4 m5 F8 F6 hz.hw z
     ·exact _P fun z=>FQ.f16 _k18 13 m6 ezr ez erz F0 m4 Q1 F7 un Q5 Q9 F4 m5 F8 F6 hz.hw z
    ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u2⟩|m4|m4|m4
     ·exact False.elim (FQ.f1 _k0 0 m4 m2)
     ·exact False.elim (FQ.f3 _k2 0 m9 m4)
     ·exact _P fun z=>FQ.f16 _k18 14 m6 ezr F0 F1 Q1 F7 Q7 F2 un Q9 F4 m5 u3 F8 m4 hz.hw z
     ·exact _P fun z=>FQ.f16 _k18 9 m6 ez erz F0 m4 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
     ·exact _P fun z=>FQ.f16 _k18 15 m6 ezr Q8 erz F0 m4 Q1 F7 Q7 un Q5 Q9 F4 m5 F8 F6 z
     ·exact _P fun z=>FQ.f16 _k18 16 m6 ezr Q8 erz F0 m4 Q1 F7 Q7 un Q5 Q9 F4 m5 u3 F8 z
     ·exact _P fun z=>FQ.f16 _k18 17 m6 ezr Q8 erz F0 m4 Q1 F7 Q7 un Q5 Q9 F4 m5 F8 F6 z
     ·exact _P fun z=>FQ.f16 _k18 18 m6 ez erz F0 m4 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
    ·exact _P fun z=>FQ.f16 _k18 19 m6 ezr ez k3 erz F0 F7 Q7 Q9 F4 m5 ut u3 F8 m2 hz.hw z
    ·rcases h.vCases with m4|⟨m4,u2,k1,u6,p0,n0⟩
     ·rcases h.zero67 with m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 0 m9 m0)
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m2)
       ·exact False.elim (FQ.f3 _k2 0 m9 m3)
       ·exact _P fun z=>FQ.f16 _k18 20 m6 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut u3 F8 m2 m3 z
       ·exact _P fun z=>FQ.f16 _k18 21 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
       ·exact _P fun z=>FQ.f16 _k18 22 m6 Q8 erz F0 u8 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
       ·exact _P fun z=>FQ.f16 _k18 23 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut u3 F8 m2 z
       ·exact _P fun z=>FQ.f16 _k19 0 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
       ·exact _P fun z=>FQ.f16 _k19 1 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m2)
       ·exact False.elim (FQ.f3 _k2 0 m9 m3)
       ·exact _P fun z=>FQ.f16 _k19 2 m6 erz F0 u4 F7 F2 Q9 F4 m5 ut u3 F8 m2 m3 m4 re z
       ·exact _P fun z=>FQ.f16 _k18 21 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
       ·exact _P fun z=>FQ.f16 _k18 22 m6 Q8 erz F0 u8 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
       ·exact _P fun z=>FQ.f16 _k18 23 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut u3 F8 m2 z
       ·exact _P fun z=>FQ.f16 _k19 0 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
       ·exact _P fun z=>FQ.f16 _k19 1 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k19 3 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut u3 F8 m2 z
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m2)
       ·exact False.elim (FQ.f3 _k2 0 m9 m3)
       ·exact _P fun z=>FQ.f16 _k19 4 m6 erz F0 m0 F7 F2 Q9 F4 m5 ut u3 F8 m2 m3 m4 re z
       ·exact _P fun z=>FQ.f16 _k18 21 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
       ·exact _P fun z=>FQ.f16 _k18 22 m6 Q8 erz F0 u8 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
       ·exact _P fun z=>FQ.f16 _k18 23 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut u3 F8 m2 z
       ·exact _P fun z=>FQ.f16 _k19 0 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
       ·exact _P fun z=>FQ.f16 _k19 1 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m2)
       ·exact False.elim (FQ.f3 _k2 0 m9 m3)
       ·exact _P fun z=>FQ.f16 _k19 5 m6 erz F0 m0 F7 F2 Q9 F4 m5 ut u3 F8 m2 m3 m4 re z
       ·exact _P fun z=>FQ.f16 _k18 21 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
       ·exact _P fun z=>FQ.f16 _k18 22 m6 Q8 erz F0 u8 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
       ·exact _P fun z=>FQ.f16 _k18 23 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut u3 F8 m2 z
       ·exact _P fun z=>FQ.f16 _k19 0 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
       ·exact _P fun z=>FQ.f16 _k19 1 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m4
      exact _P fun z=>FQ.f16 _k19 6 m6 u2 m4 ve F0 F1 Q1 F7 Q9 vr F4 m5 m1 u3 F8 n0 z
    ·rcases h.zero67 with m4|m4|m4|⟨m4,u2⟩|m4|m4|m4
     ·exact False.elim (FQ.f1 _k0 0 m4 m2)
     ·exact False.elim (FQ.f3 _k2 0 m9 m4)
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 0 m9 m0)
      ·exact _P fun z=>FQ.f16 _k19 7 m6 ezr erz F0 m4 F7 Q7 F2 Q9 F4 m5 ut u3 F8 m2 m0 z
      ·exact _P fun z=>FQ.f16 _k18 9 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k19 8 m6 ez erz F0 u4 m0 F7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k19 9 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut u3 F8 m2 z
      ·exact _P fun z=>FQ.f16 _k19 0 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k19 1 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 0 m9 m0)
      ·exact _P fun z=>FQ.f16 _k19 10 m6 ezr F0 u2 Q1 F7 Q7 F2 un Q9 F4 m5 u3 F8 m0 hz.hw z
      ·exact _P fun z=>FQ.f16 _k18 9 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k19 11 m6 ezr Q8 erz F0 u4 Q1 F7 Q7 un Q5 Q9 F4 m5 F8 F6 z
      ·exact _P fun z=>FQ.f16 _k19 12 m6 ezr Q8 erz F0 m0 Q1 F7 Q7 un Q5 Q9 F4 m5 u3 F8 z
      ·exact _P fun z=>FQ.f16 _k18 17 m6 ezr Q8 erz F0 m0 Q1 F7 Q7 un Q5 Q9 F4 m5 F8 F6 z
      ·exact _P fun z=>FQ.f16 _k19 1 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
     ·exact _P fun z=>FQ.f16 _k19 13 m6 ezr Q8 erz F0 m4 Q1 F7 Q7 un Q5 Q9 F4 m5 u3 F8 z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 0 m9 m0)
      ·exact _P fun z=>FQ.f16 _k19 14 m6 ezr F0 m4 Q1 F7 Q7 F2 un Q9 F4 m5 u3 F8 m0 hz.hw z
      ·exact _P fun z=>FQ.f16 _k18 21 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k19 11 m6 ezr Q8 erz F0 u4 Q1 F7 Q7 un Q5 Q9 F4 m5 F8 F6 z
      ·exact _P fun z=>FQ.f16 _k19 12 m6 ezr Q8 erz F0 m0 Q1 F7 Q7 un Q5 Q9 F4 m5 u3 F8 z
      ·exact _P fun z=>FQ.f16 _k18 17 m6 ezr Q8 erz F0 m0 Q1 F7 Q7 un Q5 Q9 F4 m5 F8 F6 z
      ·exact _P fun z=>FQ.f16 _k19 1 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 0 m9 m0)
      ·exact _P fun z=>FQ.f16 _k19 15 m6 ezr erz F0 m4 Q1 F7 Q7 F2 un Q9 F4 m5 u3 F8 m0 z
      ·exact _P fun z=>FQ.f16 _k18 21 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k18 22 m6 Q8 erz F0 u4 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k19 9 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut u3 F8 m2 z
      ·exact _P fun z=>FQ.f16 _k19 0 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
      ·exact _P fun z=>FQ.f16 _k19 1 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 F6 z
  ·exact _P fun z=>FQ.f16 _k19 16 m6 Q3 ezr ez Q8 av erz F0 Q9 m5 F4 u9 rb F8 re hz.hw z
  ·rcases h.noGPay with m1|⟨m1,u1⟩|m1
   ·exact False.elim (FQ.f8 _k7 7 m1 h.so Q8 h.b0 Q7 Q5 m6 az hz.hw)
   ·rcases h.cash67 with m2|⟨m2,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m2)
    ·exact _P fun z=>FQ.f16 _k19 17 Q3 ezr Q8 av erz F0 F7 Q7 F2 Q5 Q9 F4 m5 m6 m9 F8 z
   ·exact _P fun z=>FQ.f16 _k19 18 ezr ez av erz F0 Q1 F7 Q7 Q9 F4 m5 m6 ut m1 F8 hz.hw z
  ·exact _P fun z=>FQ.f15 _k11 17 m6 ez h.so F0 m5 kwz F1 F7 Q9 Q4 u9 kz ut F8 uk z
  ·exact _P fun z=>FQ.f15 _k11 18 m6 ez h.so F0 kwz F1 Q9 Q4 m5 F4 u9 kz ut F8 uk z
  ·exact _P fun z=>FQ.f15 _k11 19 ez m5 h.so F0 kwz F1 F7 Q9 Q4 F4 kz ut m6 F8 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q4:=h.pay.pos;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have F1:=h.q.hi;have F4:=h.q.hX;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨m6,m5⟩|⟨m6,m5,u9⟩|⟨m6,m5,u9⟩|⟨m6,m5⟩
  ·rcases hf with m1|m1
   ·exact _P fun z=>FQ.f16 _k19 19 m5 G0 h.q.hv.2 uv h.q.hL F1 Q1 F7 Q4 hg F4 h.q.hK m1 cm F8 Q6 z
   ·exact _P fun z=>FQ.f17 _k34 22 m5 m1 G0 av h.q.hL F1 Q1 F7 h.q.ha Q7 Q4 hg F4 m6 cm F8 Q6 z
  ·exact _P fun z=>FQ.f16 _k19 20 her G0 uv h.q.hL F1 Q1 F7 un Q4 F4 u9 m5 cm F8 gr Q6 z
  ·rcases hf with m1|m1
   ·exact _P fun z=>FQ.f16 _k19 21 m6 G0 h.q.hv.2 uv F7 m5 Q4 hg F4 u9 ut m1 cm F8 um Q6 z
   ·rcases h.vCases with m2|⟨m2,m9,k3,u3,p4,p2⟩
    ·rcases h.bucket hg with m4|⟨m4,u2⟩|⟨m4,u2⟩|⟨m4,u2⟩
     ·rcases h.uCases with m0|⟨m0,u4,k7,p1,n2⟩
      ·rcases step53 k (256) with m3|m3
       ·exact _P fun z=>FQ.f16 _k19 22 m6 m4 her G0 Q1 F7 m5 Q7 h.q.hc Q4 F4 u9 F8 m3 m0 ef z
       ·exact _P fun z=>FQ.f16 _k19 23 m6 m4 m3 her F1 Q1 F7 m5 h.q.hc Q4 F4 u9 F8 m2 m0 Q6 z
      ·rcases splitGap53 h.q.hp (by decide) (256) with m3|m3
       ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 19 m1 k7 hg m3 Q6 hw)
       ·exact _P fun z=>FQ.f16 _k20 0 m6 m4 F1 F7 m5 h.q.hc Q4 u4 F4 u9 m3 F8 m2 um Q6 ef z
     ·exact _P fun z=>FQ.f17 _k34 23 m6 m4 u2 m1 G0 av F1 Q1 F7 m5 h.q.ha Q7 Q4 F4 u9 F8 Q6 z
     ·exact _P fun z=>FQ.f17 _k35 0 m6 m4 m1 G0 av F1 Q1 F7 m5 h.q.ha Q7 Q4 F4 u9 u2 F8 Q6 z
     ·exact _P fun z=>FQ.f17 _k35 1 m6 m1 G0 av F1 Q1 F7 m5 h.q.ha Q7 Q4 F4 u9 m4 u2 F8 Q6 z
    ·rcases step53 r (513) with m4|m4
     ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 20 m6 m9 m1 u3 hg m4)
     ·rcases h.bucket hg with m0|⟨m0,u4⟩|⟨m0,u4⟩|⟨m0,u4⟩
      ·rcases splitGap53 h.q.hp (by decide) (256) with m3|m3
       ·exact False.elim (FQ.f2 _k1 9 m4 m3 Q6)
       ·exact _P fun z=>FQ.f16 _k20 1 m6 m0 m2 G0 F1 Q1 F7 m5 h.q.hc Q4 F4 u9 m3 F8 p2 Q6 z
      ·exact _P fun z=>FQ.f17 _k35 2 m6 m0 m9 m2 u4 m1 G0 F1 Q1 F7 m5 Q4 F4 u9 F8 p2 Q6 z
      ·exact _P fun z=>FQ.f17 _k35 3 m6 m0 m9 m2 m1 G0 F1 Q1 F7 m5 Q4 F4 u9 u4 F8 p2 Q6 z
      ·exact _P fun z=>FQ.f17 _k35 4 m6 m9 m2 m1 G0 F1 Q1 F7 m5 Q4 F4 u9 m0 u4 F8 p2 Q6 z
  ·exact _P fun z=>FQ.f17 _k35 5 h.pay.floor her h.q.hv.2 av uv h.q.hL F1 Q1 F7 F4 m5 m6 cm F8 gr Q6 hw z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q4:=h.pay.pos;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F1:=h.q.hi;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m7|m7
  ·specialize eqn m7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f18 _k42 8 G0 av hX F1 Q1 F7 hL h.q.ha Q7 Q9 Q4 hg wax1 hs m1 F8 wax0 Q6 z
    ·exact _P fun z=>FQ.f17 _k35 6 hk G0 Q8 uv hX F7 hL Q9 Q4 hg wax1 ut m1 F8 wax0 um Q6 z
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f18 _k42 9 G0 av F1 Q1 F7 wax2 h.q.ha Q7 Q9 Q4 hg wax3 wax1 hs m1 F8 wax0 Q6 z
    ·exact _P fun z=>FQ.f17 _k35 7 hk G0 Q8 uv F7 wax2 Q9 Q4 hg wax3 wax1 ut m1 F8 wax0 um Q6 z
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f18 _k42 10 G0 av F1 Q1 F7 h.q.ha Q7 Q9 Q4 hg wax2 wax1 hs m1 wax3 F8 wax0 Q6 z
    ·exact _P fun z=>FQ.f17 _k35 8 hk G0 Q8 uv F7 Q9 Q4 hg wax2 wax1 ut wax3 m1 F8 wax0 um Q6 z
   ·rcases h.vCases with m1|⟨m1,u1,u5,u7,k5,p7⟩
    ·rcases step53 w (0) with m2|m2
     ·exact _P fun z=>FQ.f16 _k20 2 m7 hk ue F1 Q1 F7 Q9 Q4 wax1 wax0 wax2 F8 m1 uk re m2 z
     ·rcases h.uCases with m4|⟨m4,u2,k1,u6,p0⟩
      ·rcases step53 i (0) with m0|m0
       ·rcases step53 k (0) with m3|m3
        ·exact False.elim (FQ.f5 _k4 1 m2 G0 h.b0 Q7 m0 m3)
        ·exact _P fun z=>FQ.f16 _k20 3 m7 hk m3 m2 F1 Q1 F7 Q9 Q4 wax1 wax0 wax2 F8 m1 m4 Q6 z
       ·exact _P fun z=>FQ.f16 _k20 4 m7 hk m0 G0 Q1 F7 Q9 Q4 wax1 wax0 wax2 F8 m1 m4 Q6 re z
      ·rcases h.cash67 with m0|⟨m0,u4⟩
       ·exact False.elim (FQ.f1 _k0 0 u2 m0)
       ·exact _P fun z=>FQ.f17 _k35 9 m7 hk Q8 F7 Q9 Q4 m4 k1 ur wax1 wax0 wax2 u4 F8 m1 uk Q6 z
    ·have vr:=hv m1
     rcases splitGap53 h.q.hp (by decide) (0) with m2|m2
     ·exact False.elim (FQ.f2 _k1 10 vr m2 Q6)
     ·exact _P fun z=>FQ.f16 _k20 5 m7 m1 G0 F1 Q1 F7 Q9 Q4 m2 wax1 hs wax0 wax2 F8 p7 Q6 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m1|m1
   ·exact _P fun z=>FQ.f18 _k42 11 y G0 av F1 Q1 F7 hL h.q.ha Q7 Q4 m7 hs m1 cm lmu xmu F8 Q6 z
   ·exact _P fun z=>FQ.f17 _k35 10 y G0 uv ue F1 F7 Q4 m7 rv ut hs m1 cm lmu xmu F8 Q6 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q3:=h.pay.floor;have Q4:=h.pay.pos;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F4:=h.q.hX;have F7:=h.cz;have F8:=h.bi;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k0⟩|⟨m7,k0⟩|⟨m7,k0⟩
  ·specialize one m7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 8 wax0 high.eq G0 Q8 hw F9 Q7 F3 hg)
   ·exact False.elim (FQ.f8 _k7 9 wax0 high.eq G0 Q8 hw F9 Q7 F3 hg)
   ·rcases h.uCases with m1|⟨m1,u1,u5,u7,k5⟩
    ·rcases step53 r (511) with m2|m2
     ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 21 wax0 high.eq G0 Q8 F9 Q7 F3 hg m2)
     ·rcases splitGap53 h.q.hp (by decide) (255) with m4|m4
      ·exact False.elim (FQ.f2 _k1 11 m2 m4 Q6)
      ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 22 wax0 G0 Q8 ie hw F9 Q7 m4)
    ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 23 wax0 high.eq G0 Q8 hw F9 Q7 u5 hg)
   ·exact _P fun z=>FQ.f17 _k35 11 wax0 high.eq G0 av la F0 F1 F9 F7 Q7 Q9 Q4 hg F4 wax1 ut Q6 z
   ·rcases h.uCases with m1|⟨m1,u1,u5,u7,k5⟩
    ·rcases splitGap53 h.q.hp (by decide) (204) with m2|m2
     ·exact _P fun z=>FQ.f17 _k35 12 wax0 high.eq G0 wax2 F9 Q1 F7 wax1 F3 Q7 Q9 Q4 hg wax3 m2 m1 Q6 z
     ·exact _P fun z=>FQ.f16 _k20 6 wax0 m7 G0 uv wax2 F1 Q1 F7 wax1 un Q9 Q4 wax3 m2 F8 Q6 z
    ·exact _P fun z=>FQ.f17 _k35 13 wax0 high.eq G0 wax2 F1 F7 wax1 Q7 Q9 Q4 u1 u5 hg wax3 F8 um Q6 z
   ·rcases h.uCases with m1|⟨m1,u1,u5,u7,k5⟩
    ·rcases step53 r (358) with m2|m2
     ·rcases splitGap53 h.q.hp (by decide) (178) with m4|m4
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 0 wax0 high.eq G0 Q8 F9 Q7 F3 hg m4 Q6)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 1 wax0 high.eq G0 ie F9 Q7 F3 hg m4 m2)
     ·rcases h.vCases with m4|⟨m4,u2,k1,u6,p0,n0⟩
      ·exact _P fun z=>FQ.f16 _k20 7 wax0 m7 m2 G0 F0 F1 Q1 F7 wax1 Q9 Q4 wax2 F8 m4 m1 Q6 z
      ·exact _P fun z=>FQ.f17 _k35 14 wax0 u2 m4 high.eq G0 F0 F1 Q1 F7 wax1 Q9 Q4 hg wax2 F8 m1 Q6 z
    ·exact _P fun z=>FQ.f17 _k35 15 wax0 high.eq G0 F0 F1 F7 wax1 Q7 Q9 Q4 u1 u5 hg wax2 F8 um Q6 z
   ·exact _P fun z=>FQ.f17 _k35 16 wax0 m7 high.eq lm Q3 Q8 av Q1 F7 wax1 Q7 Q9 F4 wax2 F8 Q6 high.w2 z
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m1,u1⟩|⟨m1,u1,u5,u7⟩|⟨m1,u1,u5,u7⟩|⟨m1,u1,u5,u7,k5⟩|⟨m1,u1,u5,u7,k5⟩
     ·rcases h.cash67 with m2|⟨m2,m9⟩
      ·exact False.elim (FQ.f1 _k0 0 m1 m2)
      ·rcases h.vCases with m4|⟨m4,u2,k1,u6,p0,n0⟩
       ·rcases splitGap53 h.modT (by decide) (430) with m0|m0
        ·exact _P fun z=>FQ.f17 _k35 17 m7 high.eq lm Q3 av F0 F7 F3 Q9 F4 wax1 wax0 m9 m0 F8 m4 Q6 z
        ·exact _P fun z=>FQ.f17 _k35 18 m7 high.eq lm Q3 Q8 av F0 F7 Q7 Q9 F4 wax1 m0 wax0 F8 Q6 high.w2 z
       ·exact False.elim (FQ.f1 _k0 0 m1 p0)
     ·rcases step53 p (4213) with m2|m2
      ·exact _P fun z=>FQ.f17 _k35 19 m7 high.eq Q8 F0 u1 F7 Q7 Q9 F4 wax1 ut wax0 u5 u7 F8 m1 m2 z
      ·exact _P fun z=>FQ.f17 _k35 20 m7 high.eq m2 av F0 Q1 F7 F3 un Q9 F4 wax1 wax0 u5 F8 Q6 high.w2 z
     ·rcases h.vCases with m2|⟨m2,m9,k3,u3,p4,p2⟩
      ·exact _P fun z=>FQ.f17 _k35 21 m7 high.eq lm F0 F7 F3 Q9 u1 F4 wax1 ut wax0 u7 F8 m1 m2 Q6 z
      ·exact False.elim (FQ.f6 _k5 0 m2 m9 F1 u5 Q6 high.w2)
     ·exact _P fun z=>FQ.f17 _k35 22 m7 high.eq lm Q8 ie F0 F7 Q7 Q9 F4 wax1 ut wax0 u1 u7 F8 m1 z
     ·exact _P fun z=>FQ.f17 _k35 23 m7 high.eq lm ie F0 F7 Q7 Q9 F4 wax1 ut wax0 u1 u7 F8 m1 Q6 z
    ·exact _P fun z=>FQ.f17 _k36 0 m7 high.eq lm Q3 Q8 av F0 Q1 F7 Q7 Q9 F4 wax1 ge8 F8 Q6 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m7 with m1|⟨m1,u1⟩|m1
   ·exact _P fun z=>FQ.f17 _k36 1 m7 high.eq k0 G0 av la F0 F1 F9 F7 Q7 Q4 F4 y ut m1 Q6 z
   ·exact _P fun z=>FQ.f17 _k36 2 m1 m7 high.eq k0 G0 av la F1 F9 F7 u1 Q7 Q4 F4 y ut Q6 z
   ·exact _P fun z=>FQ.f17 _k36 3 m7 high.eq k0 lm Q3 Q8 av F0 Q1 F7 Q7 F4 y m1 F8 Q6 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m7 with m1|⟨m1,u1,u5⟩|m1
   ·exact _P fun z=>FQ.f17 _k36 4 m7 high.eq G0 av la F0 F1 F9 F7 Q7 Q4 F4 y k0 ut m1 Q6 z
   ·rcases h.vCases with m2|⟨m2,m9,k3,u3,p4,p2⟩
    ·rcases h.uCases with m4|⟨m4,u2,k1,u6,p0⟩
     ·rcases splitGap53 h.q.hp (by decide) (511) with m0|m0
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 2 m7 lm Q8 Q7 F3 m0 Q6)
      ·rcases h.highCash64 high with ⟨m3,u8⟩|m3|⟨m3,u8,k8,p3⟩|⟨m3,u8,k8,p3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with m8|m8
        ·exact False.elim (FQ.f2 _k1 4 m3 m8 m4)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u0|u0
         ·rcases step53 r (1024) with k2|k2
          ·exact _P fun z=>FQ.f16 _k20 8 m1 m7 u5 F1 F7 u1 Q7 Q4 y m0 k0 m8 F8 k2 m4 high.w2 z
          ·exact _P fun z=>FQ.f18 _k42 12 m1 m7 high.eq k2 u5 F1 F7 u1 Q4 y k0 m8 u0 F8 ay m2 m4 Q6 z
         ·rcases step53 k (1024) with k2|k2
          ·exact _P fun z=>FQ.f18 _k42 13 m1 m7 high.eq lm G0 u5 F7 u1 Q7 Q4 y u0 k0 m8 ya k2 m4 Q6 z
          ·exact _P fun z=>FQ.f18 _k42 14 m1 m7 high.eq k2 u5 F1 F7 u1 Q4 y u0 k0 m8 ya F8 m2 m4 Q6 z
       ·rcases h.mains60 high with ⟨m8,k4⟩|⟨m8,k4,p5,p6⟩|⟨m8,k4,p5,p6⟩|⟨m8,k4,p5,p6,p8⟩|⟨m8,k4,p5,p6,p8⟩
        ·rcases splitGap53 h.modT (by decide) (0) with u0|u0
         ·exact False.elim (FQ.f2 _k1 4 m8 u0 m4)
         ·rcases step53 r (1024) with k2|k2
          ·exact _P fun z=>FQ.f16 _k20 8 m1 m7 u5 F1 F7 u1 Q7 Q4 y m0 k0 u0 F8 k2 m4 high.w2 z
          ·exact _P fun z=>FQ.f17 _k36 5 m1 m7 high.eq k2 u5 F1 F7 u1 Q4 y k0 u0 F8 m3 m2 m4 Q6 z
        ·rcases step53 r (1024) with u0|u0
         ·exact _P fun z=>FQ.f16 _k20 9 m1 m7 u5 F1 Q1 F7 u1 Q7 Q4 y m0 k0 F8 u0 m4 high.w2 z
         ·exact _P fun z=>FQ.f17 _k36 6 m1 m7 high.eq u0 u5 F1 Q1 F7 u1 Q4 y k0 F8 m3 m2 m4 Q6 z
        ·rcases step53 k (1024) with u0|u0
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 3 m1 high.eq m7 G0 F9 Q7 k4 m0 u0 m3)
         ·exact _P fun z=>FQ.f16 _k20 10 m1 m7 u0 u5 F1 Q1 F7 u1 Q4 y m0 k0 F8 m2 m4 Q6 z
        ·exact False.elim (FQ.f7 _k6 1 high.eq lm ie Q7 k4 m3)
        ·exact False.elim (FQ.f7 _k6 1 high.eq lm ie Q7 k4 m3)
       ·exact _P fun z=>FQ.f17 _k36 7 m1 m7 high.eq Q8 ie u5 Q1 F7 u1 Q4 u8 y k0 k8 F8 m2 m4 z
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m8|m8
        ·exact False.elim (FQ.f2 _k1 12 u8 m8 ay)
        ·rcases step53 k (1024) with u0|u0
         ·rcases step53 i (0) with k2|k2
          ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 4 m1 high.eq m7 G0 F9 Q7 u8 k2 u0)
          ·exact _P fun z=>FQ.f16 _k20 11 m1 m7 k2 G0 u5 Q1 F7 u1 Q4 y m0 k0 F8 m2 m4 Q6 z
         ·exact _P fun z=>FQ.f17 _k36 8 m1 m7 high.eq u0 u5 F1 Q1 F7 u1 Q4 u8 y k0 F8 m2 m4 Q6 z
     ·rcases splitGap53 h.q.hp (by decide) (512) with m0|m0
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 5 m7 lm Q8 Q7 k1 m0 Q6)
      ·exact _P fun z=>FQ.f16 _k20 12 m1 m7 G0 u5 F1 F7 u1 Q4 u2 y m0 k0 F8 m2 um Q6 z
    ·rcases splitGap53 h.q.hp (by decide) (512) with m4|m4
     ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 6 m2 high.eq m7 m9 Q8 m4 Q6 high.w2)
     ·exact _P fun z=>FQ.f17 _k36 9 m1 m7 m9 m2 high.eq Q3 ie u5 F1 Q1 F7 u1 y m4 k0 F8 p2 z
   ·exact _P fun z=>FQ.f17 _k36 10 m7 high.eq lm Q3 Q8 av F0 Q1 F7 Q7 F4 y m1 k0 F8 Q6 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k36 11 high.eq lm G0 av la F0 F1 F7 Q4 F4 y ut k0 cm F8 Q6 high.w2 z
theorem cashP64x68paa323b16d4:Rules53 .p 64 ⟨1046053521,344636632,-428701581,204871876,499203123,-704058999,-184621741,0,46488901,531315192,15729169,28317604,-232726524,54667214,9874632,8961198,27725067⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q3:=h.pay.floor;have Q4:=h.pay.pos;have Q5:=h.q.he.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F2:=h.q.hr;have F4:=h.q.hX;have F6:=h.limit;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨m6,m5,u9,k6⟩|⟨m6,m5,u9,k6,p9⟩|⟨m6,m5⟩|⟨m6,m5,u9⟩|⟨m6,m5⟩|⟨m6,m5,u9⟩|⟨m6,m5,u9⟩|⟨m6,m5⟩
  ·rcases h.zeros60 with ⟨m1,u1⟩|⟨m1,u1⟩|⟨m1,u1,u5,u7⟩|⟨m1,u1,u5,u7⟩|⟨m1,u1,u5,u7⟩|⟨m1,u1,u5,u7⟩|⟨m1,u1,u5,u7⟩
   ·exact _P fun z=>FQ.f15 _k11 20 m6 ezr ez G0 erz F7 m5 u9 k6 Q7 Q9 Q4 m1 F8 re z
   ·rcases step53 r (0) with m2|m2
    ·exact _P fun z=>FQ.f15 _k11 21 m6 G0 F1 F7 m5 u9 k6 Q7 Q9 Q4 ut F8 m1 m2 re z
    ·exact _P fun z=>FQ.f15 _k11 22 m6 ez m2 erz F7 m5 u9 k6 Q7 Q9 Q4 ut F8 m1 Q6 z
   ·exact _P fun z=>FQ.f16 _k20 13 m6 ez u1 u5 erz F7 m5 u9 k6 Q7 Q9 Q4 ut F8 m1 Q6 z
   ·exact _P fun z=>FQ.f16 _k20 14 m6 ez u1 u5 erz F1 F7 m5 u9 k6 Q7 Q9 Q4 ut F8 m1 z
   ·exact _P fun z=>FQ.f16 _k20 14 m6 ez u1 u5 erz F1 F7 m5 u9 k6 Q7 Q9 Q4 ut F8 m1 z
   ·exact _P fun z=>FQ.f16 _k20 15 m6 ez u1 u5 erz F7 m5 u9 k6 Q7 Q9 Q4 ut u7 F8 m1 z
   ·exact _P fun z=>FQ.f16 _k20 16 m6 ez G0 u1 u5 erz F7 m5 u9 k6 Q7 Q9 ut u7 F8 m1 z
  ·exact _P fun z=>FQ.f15 _k11 23 m6 ezr ez G0 erz Q1 m5 u9 Q7 Q9 Q4 k6 p9 F8 re z
  ·rcases h.fix with m1|⟨m1,u1,u5⟩
   ·rcases h.noGPay with m2|⟨m2,m9⟩|m2
    ·exact _P fun z=>FQ.f16 _k20 17 m6 m2 Q8 erz F0 F7 Q7 Q5 Q9 Q4 F4 m5 ut az F8 m1 z
    ·exact False.elim (FQ.f1 _k0 0 m2 m1)
    ·rcases h.zeros60 with ⟨m4,u2⟩|⟨m4,u2⟩|⟨m4,u2,k1,u6⟩|⟨m4,u2,k1,u6⟩|⟨m4,u2,k1,u6⟩|⟨m4,u2,k1,u6⟩|⟨m4,u2,k1,u6⟩
     ·exact False.elim (FQ.f1 _k0 0 m4 m1)
     ·exact _P fun z=>FQ.f16 _k20 18 m6 ez Q8 F0 F7 Q7 F2 Q9 F4 m5 ut m2 F8 m1 F6 u2 z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m1)
      ·exact False.elim (FQ.f3 _k2 0 u2 m0)
      ·exact _P fun z=>FQ.f16 _k20 19 m6 Q8 erz F0 F7 Q7 F2 Q5 Q9 F4 m5 ut u6 F8 m1 m0 z
      ·exact _P fun z=>FQ.f16 _k20 20 m6 Q3 ez erz F0 m0 F7 Q7 Q5 Q9 F4 m5 ut F8 m1 F6 z
      ·exact _P fun z=>FQ.f16 _k20 21 m6 Q8 erz F0 m0 F7 Q7 F2 Q9 F4 m5 ut F8 m1 F6 re z
      ·exact _P fun z=>FQ.f16 _k20 22 m6 Q8 k1 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 z
      ·exact _P fun z=>FQ.f16 _k20 23 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
      ·exact _P fun z=>FQ.f16 _k21 0 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m1)
      ·exact False.elim (FQ.f3 _k2 0 u2 m0)
      ·exact _P fun z=>FQ.f16 _k21 1 m6 ez erz F0 F7 Q7 F2 Q9 F4 m5 ut u6 F8 m1 m0 re z
      ·exact _P fun z=>FQ.f16 _k21 2 m6 Q8 erz F0 m0 F7 Q7 Q5 Q9 F4 m5 ut u6 F8 m1 F6 z
      ·exact _P fun z=>FQ.f16 _k21 3 m6 ez erz F0 m0 F7 Q7 F2 Q9 F4 m5 ut F8 m1 F6 hz.hw z
      ·exact _P fun z=>FQ.f16 _k21 4 m6 ez Q8 F0 m0 F7 Q7 F2 Q9 F4 m5 ut u6 F8 m1 hz.hw z
      ·exact _P fun z=>FQ.f16 _k21 5 m6 ez F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 hz.hw z
      ·exact _P fun z=>FQ.f16 _k21 0 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
     ·exact _P fun z=>FQ.f16 _k21 6 m6 ez Q8 k1 erz F0 F7 Q7 F2 Q9 F4 m5 ut u6 F8 m1 z
     ·rcases h.neg hz with m0|⟨m0,u4⟩
      ·rcases h.zero67 with m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m1)
       ·exact False.elim (FQ.f3 _k2 0 u2 m3)
       ·rcases h.zero67plus with m8|m8|m8|m8|⟨m8,k4⟩|m8|m8|m8
        ·exact False.elim (FQ.f1 _k0 0 m8 m1)
        ·exact False.elim (FQ.f3 _k2 0 u2 m8)
        ·exact _P fun z=>FQ.f16 _k21 7 m6 ezr erz F0 m3 Q1 F7 F2 un Q9 F4 m5 u6 F8 m8 re z
        ·exact _P fun z=>FQ.f16 _k21 8 m6 Q8 erz F0 m8 F7 Q7 Q5 Q9 F4 m5 ut u6 F8 m1 F6 z
        ·exact _P fun z=>FQ.f16 _k21 9 m6 ez erz F0 k4 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
        ·exact _P fun z=>FQ.f16 _k21 10 m6 Q8 erz F0 m8 F7 Q7 F2 Q5 Q9 F4 m5 ut u6 F8 m1 z
        ·exact _P fun z=>FQ.f16 _k20 23 m6 Q8 erz F0 m8 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
        ·exact _P fun z=>FQ.f16 _k21 0 m6 Q8 erz F0 m8 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
       ·rcases h.zero67plus with m8|m8|m8|m8|⟨m8,k4⟩|m8|m8|m8
        ·exact False.elim (FQ.f1 _k0 0 m8 m1)
        ·exact False.elim (FQ.f3 _k2 0 u2 m8)
        ·exact _P fun z=>FQ.f16 _k21 11 m6 ezr erz F0 m3 Q1 F7 F2 un Q9 F4 m5 u6 F8 m8 re z
        ·exact _P fun z=>FQ.f16 _k21 12 m6 ez erz F0 m8 m3 F7 Q7 Q5 Q9 F4 m5 ut F8 m1 F6 z
        ·exact _P fun z=>FQ.f16 _k21 13 m6 ez Q8 erz F0 m8 F7 Q7 F2 Q9 F4 m5 ut F8 m1 F6 z
        ·exact _P fun z=>FQ.f16 _k21 10 m6 Q8 erz F0 m8 F7 Q7 F2 Q5 Q9 F4 m5 ut u6 F8 m1 z
        ·exact _P fun z=>FQ.f16 _k21 14 m6 Q8 erz F0 m8 F7 Q7 F2 Q9 F4 m5 ut F8 m1 F6 hz.hw z
        ·exact _P fun z=>FQ.f16 _k21 0 m6 Q8 erz F0 m8 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k21 15 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut u6 F8 m1 z
       ·rcases h.zero67plus with m8|m8|m8|m8|⟨m8,k4⟩|m8|m8|m8
        ·exact False.elim (FQ.f1 _k0 0 m8 m1)
        ·exact False.elim (FQ.f3 _k2 0 u2 m8)
        ·exact _P fun z=>FQ.f16 _k21 16 m6 ezr erz F0 m3 Q1 F7 F2 un Q9 F4 m5 u6 F8 m8 re z
        ·exact _P fun z=>FQ.f16 _k21 17 m6 Q8 erz F0 m8 m3 F7 Q7 Q5 Q9 F4 m5 ut F8 m1 F6 z
        ·exact _P fun z=>FQ.f16 _k21 18 m6 Q8 erz F0 k4 F7 Q7 F2 Q9 F4 m5 ut F8 m1 F6 hz.hw z
        ·exact _P fun z=>FQ.f16 _k21 10 m6 Q8 erz F0 m8 F7 Q7 F2 Q5 Q9 F4 m5 ut u6 F8 m1 z
        ·exact _P fun z=>FQ.f16 _k21 14 m6 Q8 erz F0 m8 F7 Q7 F2 Q9 F4 m5 ut F8 m1 F6 hz.hw z
        ·exact _P fun z=>FQ.f16 _k21 0 m6 Q8 erz F0 m8 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
       ·rcases h.zero67plus with m8|m8|m8|m8|⟨m8,k4⟩|m8|m8|m8
        ·exact False.elim (FQ.f1 _k0 0 m8 m1)
        ·exact False.elim (FQ.f3 _k2 0 u2 m8)
        ·exact _P fun z=>FQ.f16 _k21 19 m6 ezr erz F0 m3 Q1 F7 F2 un Q9 F4 m5 u6 F8 m8 re z
        ·exact _P fun z=>FQ.f16 _k21 20 m6 Q8 erz F0 m8 m3 F7 Q7 Q5 Q9 F4 m5 ut F8 m1 F6 z
        ·exact _P fun z=>FQ.f16 _k21 21 m6 Q8 erz F0 k4 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
        ·exact _P fun z=>FQ.f16 _k21 10 m6 Q8 erz F0 m8 F7 Q7 F2 Q5 Q9 F4 m5 ut u6 F8 m1 z
        ·exact _P fun z=>FQ.f16 _k20 23 m6 Q8 erz F0 m8 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
        ·exact _P fun z=>FQ.f16 _k21 0 m6 Q8 erz F0 m8 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
      ·rcases h.zero67 with m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m1)
       ·exact False.elim (FQ.f3 _k2 0 u2 m3)
       ·exact _P fun z=>FQ.f16 _k21 22 m6 ezr F0 m3 F1 Q1 F7 Q7 F2 un Q9 F4 m5 F8 F6 m0 z
       ·exact _P fun z=>FQ.f16 _k21 23 m6 ezr ez F0 u8 Q1 F7 F2 un Q9 F4 m5 F8 F6 re m0 z
       ·exact _P fun z=>FQ.f16 _k22 0 m6 ezr ue F0 m3 Q1 F7 h.q.ha F2 un Q9 F4 m5 F8 re m0 z
       ·exact _P fun z=>FQ.f16 _k22 1 m6 ezr ez F0 m3 Q1 F7 F2 un Q9 F4 m5 F8 F6 re m0 z
       ·exact _P fun z=>FQ.f16 _k22 2 m6 ezr ez F0 m3 Q1 F7 F2 un Q9 F4 m5 F8 F6 re m0 z
     ·rcases h.zero67 with m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m1)
      ·exact False.elim (FQ.f3 _k2 0 u2 m0)
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m1)
       ·exact False.elim (FQ.f3 _k2 0 u2 m3)
       ·exact _P fun z=>FQ.f16 _k22 3 m6 ezr k1 erz F0 Q1 F7 Q7 F2 un Q9 F4 m5 u6 F8 m3 z
       ·exact _P fun z=>FQ.f16 _k22 4 m6 Q8 erz F0 m3 F7 Q7 Q5 Q9 F4 m5 ut u6 F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k22 5 m6 ez erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k22 6 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut u6 F8 m1 z
       ·exact _P fun z=>FQ.f16 _k20 23 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k21 0 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m1)
       ·exact False.elim (FQ.f3 _k2 0 u2 m3)
       ·exact _P fun z=>FQ.f16 _k22 7 m6 ezr ez erz F0 Q1 F7 Q7 F2 un Q9 F4 m5 u6 F8 m3 z
       ·exact _P fun z=>FQ.f16 _k21 12 m6 ez erz F0 m3 m0 F7 Q7 Q5 Q9 F4 m5 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k21 13 m6 ez Q8 erz F0 m3 F7 Q7 F2 Q9 F4 m5 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k22 6 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut u6 F8 m1 z
       ·exact _P fun z=>FQ.f16 _k21 14 m6 Q8 erz F0 m3 F7 Q7 F2 Q9 F4 m5 ut F8 m1 F6 hz.hw z
       ·exact _P fun z=>FQ.f16 _k21 0 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
      ·exact _P fun z=>FQ.f16 _k22 8 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut u6 F8 m1 z
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m1)
       ·exact False.elim (FQ.f3 _k2 0 u2 m3)
       ·exact _P fun z=>FQ.f16 _k22 9 m6 ezr ez erz F0 F7 F2 Q9 F4 m5 ut u6 F8 m1 m3 re z
       ·exact _P fun z=>FQ.f16 _k21 17 m6 Q8 erz F0 m3 m0 F7 Q7 Q5 Q9 F4 m5 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k21 18 m6 Q8 erz F0 u8 F7 Q7 F2 Q9 F4 m5 ut F8 m1 F6 hz.hw z
       ·exact _P fun z=>FQ.f16 _k22 6 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut u6 F8 m1 z
       ·exact _P fun z=>FQ.f16 _k22 10 m6 ez Q8 F0 m3 F7 Q7 F2 Q9 F4 m5 ut F8 m1 F6 hz.hw z
       ·exact _P fun z=>FQ.f16 _k21 0 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m1)
       ·exact False.elim (FQ.f3 _k2 0 u2 m3)
       ·exact _P fun z=>FQ.f16 _k22 9 m6 ezr ez erz F0 F7 F2 Q9 F4 m5 ut u6 F8 m1 m3 re z
       ·exact _P fun z=>FQ.f16 _k21 20 m6 Q8 erz F0 m3 m0 F7 Q7 Q5 Q9 F4 m5 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k21 21 m6 Q8 erz F0 u8 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k22 6 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut u6 F8 m1 z
       ·exact _P fun z=>FQ.f16 _k20 23 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k21 0 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m1 F6 z
   ·rcases h.cash67 with m2|⟨m2,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m2)
    ·exact _P fun z=>FQ.f16 _k22 11 m6 Q3 ezr Q8 av erz F0 F7 Q7 F2 Q5 Q9 F4 m5 m9 F8 z
  ·exact _P fun z=>FQ.f16 _k22 12 m6 Q3 ezr ez av erz F0 Q7 F2 Q5 Q9 m5 F4 u9 rb F8 z
  ·rcases h.fix with m1|⟨m1,u1,u5⟩
   ·rcases h.noGPay with m2|⟨m2,m9⟩|m2
    ·exact False.elim (FQ.f8 _k7 10 m2 G0 Q8 h.b0 Q7 Q5 m6 az hz.hw)
    ·exact False.elim (FQ.f1 _k0 0 m2 m1)
    ·rcases h.zeros60 with ⟨m4,u2⟩|⟨m4,u2⟩|⟨m4,u2,k1,u6⟩|⟨m4,u2,k1,u6⟩|⟨m4,u2,k1,u6⟩|⟨m4,u2,k1,u6⟩|⟨m4,u2,k1,u6⟩
     ·exact False.elim (FQ.f1 _k0 0 m4 m1)
     ·exact _P fun z=>FQ.f16 _k22 13 ez Q8 F0 F7 Q7 F2 Q9 F4 m5 m6 ut m2 F8 m1 F6 u2 z
     ·exact _P fun z=>FQ.f16 _k22 14 Q8 erz F0 F7 Q7 Q5 Q9 F4 m5 m6 ut m2 u6 F8 m1 F6 z
     ·exact _P fun z=>FQ.f16 _k22 15 ez erz F0 F7 Q7 F2 Q9 F4 m5 m6 ut u6 F8 m1 F6 hz.hw z
     ·exact _P fun z=>FQ.f16 _k22 16 ez Q8 k1 erz F0 F7 Q7 F2 Q9 F4 m5 m6 ut u6 F8 m1 z
     ·exact _P fun z=>FQ.f16 _k22 17 ezr ez F0 F7 Q7 F2 Q9 F4 m5 m6 ut m2 u6 F8 m1 F6 z
     ·exact _P fun z=>FQ.f16 _k22 18 ez Q8 erz F0 F7 Q7 F2 Q9 F4 m5 m6 ut u6 F8 m1 F6 z
   ·rcases h.cash67 with m2|⟨m2,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m2)
    ·exact _P fun z=>FQ.f16 _k22 19 Q3 ezr Q8 av erz F0 F7 Q7 F2 Q5 Q9 F4 m5 m6 m9 F8 z
  ·exact _P fun z=>FQ.f15 _k12 0 m6 ez F0 m5 kwz Q1 F7 un Q9 Q4 u9 kz F8 uk Q6 z
  ·exact _P fun z=>FQ.f15 _k12 1 m6 ez F0 kwz Q1 un Q9 Q4 m5 F4 u9 kz F8 uk Q6 z
  ·rcases splitGap53 h.q.hp (by decide) (15) with m1|m1
   ·exact False.elim (FQ.f6 _k5 2 ez kwz Q7 m6 m1)
   ·rcases h.uCases with m2|⟨m2,m9,k3,u3,p4⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with m4|m4
     ·exact _P fun z=>FQ.f15 _k12 2 ez m5 G0 F0 kwz Q1 F7 Q7 Q9 Q4 F4 m4 F8 m2 Q6 z
     ·rcases h.zeros60 with ⟨m0,u4⟩|⟨m0,u4⟩|⟨m0,u4,k7,p1⟩|⟨m0,u4,k7,p1⟩|⟨m0,u4,k7,p1⟩|⟨m0,u4,k7,p1⟩|⟨m0,u4,k7,p1⟩
      ·rcases splitGap53 h.modT (by decide) (0) with m3|m3
       ·exact False.elim (FQ.f2 _k1 4 m0 m3 m2)
       ·rcases step53 w (0) with m8|m8
        ·rcases h.vCases with u0|⟨u0,k9,n4,n7,n5,Q0⟩
         ·exact _P fun z=>FQ.f15 _k12 3 m5 F0 kwz F1 F7 Q9 Q4 F4 m1 m3 m4 F8 u0 m2 m8 z
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u0
          exact False.elim (FQ.f1 _k0 0 m0 n5)
        ·exact _P fun z=>FQ.f15 _k12 4 ez m8 m5 G0 F0 F7 Q7 Q9 Q4 F4 m3 m6 F8 m2 Q6 z
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m3|m3
       ·rcases h.vCases with m8|⟨m8,k4,p5,p6,p8,n9⟩
        ·rcases step53 w (0) with u0|u0
         ·exact _P fun z=>FQ.f15 _k12 5 m5 F0 kwz F1 Q1 F7 Q9 Q4 F4 m1 m4 F8 m8 m2 u0 z
         ·exact _P fun z=>FQ.f17 _k36 12 ez u0 m5 G0 Q8 F0 Q1 F7 Q7 Q9 Q4 F4 m6 m3 ay u4 m2 z
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m8
         exact _P fun z=>FQ.f15 _k12 6 m8 ve m5 Q8 F0 Q1 F7 Q9 Q4 F4 m1 kz m6 F8 m2 z
       ·rcases step53 w (0) with m8|m8
        ·rcases h.vCases with u0|⟨u0,k9,n4,n7,n5,Q0⟩
         ·exact _P fun z=>FQ.f15 _k12 5 m5 F0 kwz F1 Q1 F7 Q9 Q4 F4 m1 m4 F8 u0 m2 m8 z
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u0
          exact False.elim (FQ.f2 _k1 13 k9 m3 ya)
        ·rcases step53 k (0) with u0|u0
         ·exact _P fun z=>FQ.f15 _k12 7 ez m8 m5 G0 F0 Q1 F7 Q7 Q9 Q4 F4 m6 F8 u0 m2 z
         ·exact _P fun z=>FQ.f15 _k12 8 ez u0 m8 m5 F0 F1 Q1 F7 Q9 Q4 F4 m6 F8 m2 Q6 z
      ·exact _P fun z=>FQ.f16 _k22 20 Q3 ez m5 G0 u4 k7 F0 Q1 F7 Q7 Q9 F4 m6 F8 m2 Q6 z
      ·exact _P fun z=>FQ.f16 _k22 21 ez m5 G0 u4 k7 F0 Q1 F7 Q7 Q9 F4 m6 p1 F8 m2 Q6 z
      ·exact _P fun z=>FQ.f16 _k22 20 Q3 ez m5 G0 u4 k7 F0 Q1 F7 Q7 Q9 F4 m6 F8 m2 Q6 z
      ·exact _P fun z=>FQ.f16 _k22 22 ez m5 G0 u4 k7 F0 Q1 F7 Q7 Q9 F4 m6 p1 F8 m2 Q6 z
      ·exact _P fun z=>FQ.f16 _k22 23 ez m5 G0 u4 k7 F0 Q1 F7 Q7 Q9 F4 m6 p1 F8 m2 Q6 z
    ·rcases h.fix with m4|⟨m4,u2,k1⟩
     ·exact False.elim (FQ.f1 _k0 0 m9 m4)
     ·rcases h.cash67 with m0|⟨m0,u4⟩
      ·exact False.elim (FQ.f1 _k0 0 m9 m0)
      ·rcases step53 T (10) with m3|m3
       ·exact _P fun z=>FQ.f16 _k23 0 ez m5 F0 F7 Q9 Q4 m2 k3 F4 m6 u4 F8 m3 u2 uk Q6 z
       ·rcases splitGap53 h.modT (by decide) (2) with m8|m8
        ·exact False.elim (FQ.f2 _k1 5 m3 m8 um)
        ·exact _P fun z=>FQ.f15 _k12 9 ez m5 F0 F7 Q9 Q4 m2 F4 m1 m8 m6 F8 u2 uk Q6 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q4:=h.pay.pos;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have F0:=h.q.hL;have F4:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨m6,m5⟩|⟨m6,m5,u9⟩|⟨m6,m5,u9⟩|⟨m6,m5⟩
  ·rcases hf with m1|m1
   ·exact _P fun z=>FQ.f16 _k23 1 m5 h.so Q8 F0 h.cz Q7 Q4 hg F4 ut m1 cm h.bi uk um Q6 z
   ·exact _P fun z=>FQ.f17 _k36 13 m5 m1 h.so Q8 av F0 Q1 h.cz h.q.ha Q7 Q4 hg F4 m6 cm h.bi Q6 z
  ·rcases hf with m1|m1
   ·exact _P fun z=>FQ.f16 _k23 2 h.so Q8 F0 h.cz Q7 Q4 hg F4 u9 ut m5 m1 cm h.bi um Q6 z
   ·exact _P fun z=>FQ.f17 _k36 14 m1 h.so Q8 av F0 Q1 h.cz h.q.ha Q7 Q4 hg F4 u9 m5 cm h.bi Q6 z
  ·rcases hf with m1|m1
   ·exact _P fun z=>FQ.f16 _k23 3 m6 h.so Q8 h.cz m5 Q7 Q4 hg F4 u9 ut m1 cm h.bi um Q6 z
   ·exact _P fun z=>FQ.f17 _k36 15 m6 her m1 ie av Q1 h.cz m5 Q7 h.q.he.1 Q4 hg F4 u9 cm h.bi ef z
  ·exact _P fun z=>FQ.f17 _k36 16 h.pay.floor her Q8 av uv F0 h.q.hi Q1 h.cz F4 m5 m6 cm h.bi gr Q6 hw z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q4:=h.pay.pos;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m7|m7
  ·specialize eqn m7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f18 _k42 15 hk G0 Q8 av hX Q1 F7 hL h.q.ha Q7 Q9 Q4 hg wax1 m1 F8 wax0 Q6 z
    ·exact _P fun z=>FQ.f17 _k36 17 hk G0 Q8 hX F7 hL Q7 Q9 Q4 hg wax1 ut m1 F8 wax0 um Q6 z
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f18 _k42 16 hk G0 Q8 av Q1 F7 wax2 h.q.ha Q7 Q9 Q4 hg wax3 wax1 m1 F8 wax0 Q6 z
    ·exact _P fun z=>FQ.f17 _k36 18 hk G0 Q8 F7 wax2 Q7 Q9 Q4 hg wax3 wax1 ut m1 F8 wax0 um Q6 z
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f18 _k42 17 hk G0 Q8 av Q1 F7 h.q.ha Q7 Q9 Q4 hg wax2 wax1 m1 wax3 F8 wax0 Q6 z
    ·exact _P fun z=>FQ.f17 _k36 19 hk G0 Q8 F7 Q7 Q9 Q4 hg wax2 wax1 ut wax3 m1 F8 wax0 um Q6 z
   ·exact _P fun z=>FQ.f16 _k23 4 m7 G0 ie Q1 F7 Q7 h.q.hr Q9 Q4 ur wax1 hs wax0 wax2 F8 re z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m1|m1
   ·exact _P fun z=>FQ.f18 _k42 18 hk y G0 ie av hX Q1 F7 h.q.ha Q7 Q4 m7 m1 cm lmu xmu F8 Q6 z
   ·exact _P fun z=>FQ.f17 _k36 20 hk y G0 Q8 ie ue F7 Q4 m7 ut m1 cm lmu xmu F8 uk re z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q3:=h.pay.floor;have Q4:=h.pay.pos;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F3:=h.q.ha;have F4:=h.q.hX;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k0⟩|⟨m7,k0⟩|⟨m7,k0⟩
  ·specialize one m7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 11 wax0 high.eq G0 Q8 hw h.b0 Q7 F3 hg)
   ·exact False.elim (FQ.f8 _k7 12 wax0 high.eq G0 Q8 hw h.b0 Q7 F3 hg)
   ·exact _P fun z=>FQ.f17 _k36 21 wax0 high.eq G0 Q8 ie av hw la F7 wax1 Q7 Q9 Q4 hg F4 wax2 ut z
   ·exact _P fun z=>FQ.f17 _k36 22 wax0 high.eq G0 Q8 ie av la F0 F7 Q7 Q9 Q4 hg F4 wax1 ut F8 z
   ·exact _P fun z=>FQ.f17 _k36 23 wax0 high.eq G0 Q8 ie av la wax2 F7 wax1 Q7 Q9 Q4 hg wax3 ut F8 z
   ·rcases h.uCases with m1|⟨m1,u1,u5,u7,k5⟩
    ·rcases step53 r (44) with m2|m2
     ·exact False.elim (FQ.f8 _k7 13 wax0 high.eq G0 Q8 h.b0 Q7 F3 hg m2)
     ·exact _P fun z=>FQ.f17 _k37 0 wax0 high.eq m2 G0 la F0 Q1 F7 wax1 Q7 Q9 Q4 hg wax2 F8 m1 Q6 z
    ·exact _P fun z=>FQ.f17 _k37 1 wax0 high.eq G0 Q8 F0 F7 wax1 Q7 Q9 Q4 u1 u5 hg wax2 F8 um Q6 z
   ·exact _P fun z=>FQ.f17 _k37 2 wax0 m7 high.eq lm Q3 Q8 ie av Q1 F7 wax1 Q7 Q9 F4 wax2 F8 high.w2 z
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m1,u1⟩|⟨m1,u1,u5,u7⟩|⟨m1,u1,u5,u7⟩|⟨m1,u1,u5,u7,k5⟩|⟨m1,u1,u5,u7,k5⟩
     ·rcases h.cash67 with m2|⟨m2,m9⟩
      ·exact False.elim (FQ.f1 _k0 0 m1 m2)
      ·exact _P fun z=>FQ.f17 _k37 3 m7 high.eq lm Q3 Q8 ie av F0 F7 Q7 Q9 F4 wax1 wax0 m9 F8 high.w2 z
     ·rcases splitGap53 h.q.hp (by decide) (20) with m2|m2
      ·exact False.elim (FQ.f6 _k5 3 lm Q8 Q7 F3 hg m2 Q6)
      ·exact _P fun z=>FQ.f17 _k37 4 m7 high.eq ie F0 u1 F7 Q9 F4 wax1 m2 ut wax0 u5 u7 F8 m1 high.w2 z
     ·rcases h.vCases with m2|⟨m2,m9,k3,u3,p4,p2⟩
      ·exact _P fun z=>FQ.f17 _k37 5 m7 high.eq lm F0 F7 Q9 u1 F4 wax1 ut high.w5 wax0 u7 F8 m1 m2 Q6 z
      ·exact False.elim (FQ.f6 _k5 0 m2 m9 h.q.hi u5 Q6 high.w2)
     ·exact _P fun z=>FQ.f17 _k37 6 m7 high.eq lm Q8 ie F0 F7 Q7 Q9 F4 wax1 ut wax0 u1 u7 F8 m1 z
     ·exact _P fun z=>FQ.f17 _k37 6 m7 high.eq lm Q8 ie F0 F7 Q7 Q9 F4 wax1 ut wax0 u1 u7 F8 m1 z
    ·rcases h.mains60 high with ⟨m1,u1⟩|⟨m1,u1,u5,u7⟩|⟨m1,u1,u5,u7⟩|⟨m1,u1,u5,u7,k5⟩|⟨m1,u1,u5,u7,k5⟩
     ·exact _P fun z=>FQ.f17 _k37 7 m7 high.eq lm Q3 u1 Q8 ie av F0 F7 Q7 Q9 F4 wax1 ge8 F8 high.w2 z
     ·exact _P fun z=>FQ.f17 _k37 8 m7 high.eq Q8 F0 u1 F7 F3 Q9 F4 wax1 ut ge8 u5 u7 F8 m1 Q6 z
     ·exact _P fun z=>FQ.f17 _k37 9 m7 high.eq lm Q8 F0 F7 Q9 u1 F4 wax1 ut high.w5 ge8 u7 F8 m1 Q6 z
     ·exact _P fun z=>FQ.f17 _k37 10 m7 high.eq lm Q8 ie F0 F7 Q7 Q9 F4 wax1 ut ge8 u1 u7 F8 m1 z
     ·exact _P fun z=>FQ.f17 _k37 10 m7 high.eq lm Q8 ie F0 F7 Q7 Q9 F4 wax1 ut ge8 u1 u7 F8 m1 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m7 with m1|⟨m1,u1⟩|m1
   ·exact _P fun z=>FQ.f17 _k37 11 m7 high.eq k0 G0 Q8 ie av la F0 F7 Q7 Q4 F4 y ut m1 F8 z
   ·exact _P fun z=>FQ.f17 _k37 12 m1 m7 high.eq k0 G0 Q8 ie av la F7 u1 Q7 Q4 F4 y ut F8 z
   ·exact _P fun z=>FQ.f17 _k37 13 m7 high.eq k0 lm Q8 av F0 Q1 F7 F3 Q4 F4 y m1 F8 Q6 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m7 with m1|⟨m1,u1,u5⟩|m1
   ·exact _P fun z=>FQ.f17 _k37 14 m7 high.eq G0 Q8 ie av la F0 F7 Q7 Q4 F4 y k0 ut m1 F8 z
   ·rcases h.uCases with m2|⟨m2,m9,k3,u3,p4⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with m4|m4
     ·exact False.elim (FQ.f6 _k5 4 m7 lm Q8 Q7 F3 m4 Q6)
     ·exact _P fun z=>FQ.f17 _k37 15 m7 high.eq lm G0 ie u5 Q1 F7 u1 F3 h.q.he.1 Q4 y m4 k0 F8 m2 z
    ·exact _P fun z=>FQ.f17 _k37 16 m1 m7 high.eq G0 Q8 u5 F7 u1 Q7 Q4 m9 k3 y k0 F8 um Q6 z
   ·exact _P fun z=>FQ.f17 _k37 17 m7 high.eq lm Q3 Q8 ie av F0 Q1 F7 Q7 F4 y m1 k0 F8 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k37 18 high.eq lm Q8 ie av la F0 F7 Q7 Q4 F4 y ut k0 cm F8 high.w2 z
theorem cashF64x68p25939a5650:Rules53 .f 64 ⟨1640108357,1207042374,-1740671180,389589183,983935214,-1373508397,-121789568,0,266501138,1379376942,27907958,80638273,-695535570,100,48419587,15050780,15223696⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q4:=h.pay.pos;have Q5:=h.q.he.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F2:=h.q.hr;have F4:=h.q.hX;have F6:=h.limit;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact _P fun z=>FQ.f15 _k12 10 t0 ezr G0 erz ue F1 Q1 F7 l0 x0 y0 un Q9 Q4 F8 z
  ·rcases h.fix with m1|⟨m1,u1,u5⟩
   ·rcases h.noGPay with m2|⟨m2,m9⟩|m2
    ·exact _P fun z=>FQ.f16 _k23 5 m2 Q8 erz F0 F7 Q7 Q5 Q9 Q4 t0 F4 y0 ut az F8 m1 z
    ·exact False.elim (FQ.f1 _k0 0 m2 m1)
    ·rcases h.zeros60 with ⟨m4,u2⟩|⟨m4,u2⟩|⟨m4,u2,k1,u6⟩|⟨m4,u2,k1,u6⟩|⟨m4,u2,k1,u6⟩|⟨m4,u2,k1,u6⟩|⟨m4,u2,k1,u6⟩
     ·exact False.elim (FQ.f1 _k0 0 m4 m1)
     ·exact _P fun z=>FQ.f16 _k23 6 ezr ez F0 Q1 F7 Q7 un Q9 t0 F4 y0 m2 F8 F6 u2 Q6 z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m1)
      ·exact False.elim (FQ.f3 _k2 0 u2 m0)
      ·exact _P fun z=>FQ.f16 _k23 7 Q8 erz F0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u6 F8 m1 m0 z
      ·exact _P fun z=>FQ.f16 _k23 8 ez erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m1 F6 z
      ·exact _P fun z=>FQ.f16 _k23 9 ezr Q8 erz F0 m0 Q1 F7 Q7 F2 un Q9 t0 F4 y0 F8 F6 z
      ·exact _P fun z=>FQ.f16 _k23 10 Q8 k1 erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m1 z
      ·exact _P fun z=>FQ.f16 _k23 11 ezr Q8 erz F0 m0 Q1 F7 Q7 un Q5 Q9 t0 F4 y0 F8 F6 z
      ·exact _P fun z=>FQ.f16 _k23 12 ezr Q8 erz F0 m0 Q1 F7 Q7 un Q5 Q9 t0 F4 y0 F8 F6 z
     ·rcases h.zero66 with m0|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m1)
      ·exact False.elim (FQ.f3 _k2 0 u2 m0)
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m1)
       ·exact False.elim (FQ.f3 _k2 0 u2 m3)
       ·rcases h.zero67 with m8|m8|m8|⟨m8,k4⟩|m8|m8|m8
        ·exact False.elim (FQ.f1 _k0 0 m8 m1)
        ·exact False.elim (FQ.f3 _k2 0 u2 m8)
        ·exact _P fun z=>FQ.f16 _k23 13 erz F0 m8 F7 F2 Q5 Q9 t0 F4 y0 ut u6 F8 m1 m3 hz.hw z
        ·exact _P fun z=>FQ.f16 _k23 14 ezr erz F0 k4 F7 F2 Q9 t0 F4 y0 ut u6 F8 m1 m3 m0 z
        ·exact _P fun z=>FQ.f16 _k23 15 ezr erz F0 m8 F7 F2 Q9 t0 F4 y0 ut u6 F8 m1 m3 m0 z
        ·exact _P fun z=>FQ.f16 _k23 16 ezr erz F0 m8 F7 F2 Q9 t0 F4 y0 ut u6 F8 m1 m3 m0 z
        ·exact _P fun z=>FQ.f16 _k23 17 ezr erz F0 m8 F7 F2 Q9 t0 F4 y0 ut u6 F8 m1 m3 m0 z
       ·exact _P fun z=>FQ.f16 _k23 18 Q8 erz F0 m3 F7 F2 Q5 Q9 t0 F4 y0 ut F8 m1 F6 hz.hw z
       ·exact _P fun z=>FQ.f16 _k23 19 Q8 erz F0 u8 m3 F7 F2 Q9 t0 F4 y0 ut F8 m1 F6 m0 z
       ·exact _P fun z=>FQ.f16 _k23 20 Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut u6 F8 m1 m0 z
       ·exact _P fun z=>FQ.f16 _k23 21 Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 m0 z
       ·exact _P fun z=>FQ.f16 _k23 22 Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 m0 z
      ·exact _P fun z=>FQ.f16 _k23 23 ezr erz F0 F1 Q1 F7 Q7 un Q9 t0 F4 y0 u6 F8 m0 Q6 z
     ·exact _P fun z=>FQ.f16 _k24 0 ez k1 erz F0 F7 Q7 F2 Q9 t0 F4 y0 ut u6 F8 m1 re z
     ·rcases h.neg hz with m0|⟨m0,u4⟩
      ·rcases h.vCases with m3|⟨m3,u8,k8,p3,n8,n3⟩
       ·rcases h.zero67 with m8|m8|m8|⟨m8,k4⟩|m8|m8|m8
        ·exact False.elim (FQ.f1 _k0 0 m8 m1)
        ·exact False.elim (FQ.f3 _k2 0 u2 m8)
        ·rcases h.zero67plus with u0|u0|u0|u0|⟨u0,k9⟩|u0|u0|u0
         ·exact False.elim (FQ.f1 _k0 0 u0 m1)
         ·exact False.elim (FQ.f3 _k2 0 u2 u0)
         ·exact _P fun z=>FQ.f16 _k24 1 erz F0 m8 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u6 F8 m1 u0 z
         ·exact _P fun z=>FQ.f16 _k24 2 Q8 erz F0 u0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m1 F6 z
         ·exact _P fun z=>FQ.f16 _k24 3 Q8 erz F0 k9 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 re z
         ·exact _P fun z=>FQ.f16 _k24 4 Q8 erz F0 u0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u6 F8 m1 z
         ·exact _P fun z=>FQ.f16 _k24 5 ez erz F0 u0 F7 Q7 Q5 Q9 t0 F4 y0 ut F8 m1 F6 re z
         ·exact _P fun z=>FQ.f16 _k24 6 ez erz F0 u0 F7 Q9 t0 F4 y0 ut F8 m1 F6 m3 re hz.hw z
        ·rcases h.zero67plus with u0|u0|u0|u0|⟨u0,k9⟩|u0|u0|u0
         ·exact False.elim (FQ.f1 _k0 0 u0 m1)
         ·exact False.elim (FQ.f3 _k2 0 u2 u0)
         ·exact _P fun z=>FQ.f16 _k24 7 erz F0 k4 m8 F7 F2 Q9 t0 F4 y0 ut F8 m1 u0 m3 re z
         ·exact _P fun z=>FQ.f16 _k24 2 Q8 erz F0 u0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m1 F6 z
         ·exact _P fun z=>FQ.f16 _k24 8 ez erz F0 k9 u0 F7 F2 Q9 t0 F4 y0 ut F8 m1 F6 m3 z
         ·exact _P fun z=>FQ.f16 _k24 9 Q8 erz F0 u0 F7 Q7 F2 Q9 t0 F4 y0 ut u6 F8 m1 hz.hw z
         ·exact _P fun z=>FQ.f16 _k24 10 ez erz F0 u0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m1 F6 z
         ·exact _P fun z=>FQ.f16 _k24 11 ez Q8 erz F0 u0 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 z
        ·exact _P fun z=>FQ.f16 _k24 12 Q8 erz F0 m8 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u6 F8 m1 z
        ·rcases h.zero67plus with u0|u0|u0|u0|⟨u0,k9⟩|u0|u0|u0
         ·exact False.elim (FQ.f1 _k0 0 u0 m1)
         ·exact False.elim (FQ.f3 _k2 0 u2 u0)
         ·exact _P fun z=>FQ.f16 _k24 13 erz F0 m8 F7 F2 Q9 t0 F4 y0 ut u6 F8 m1 u0 m3 re z
         ·exact _P fun z=>FQ.f16 _k24 14 ez erz F0 u0 F7 Q7 Q5 Q9 t0 F4 y0 ut F8 m1 F6 re z
         ·exact _P fun z=>FQ.f16 _k24 8 ez erz F0 k9 u0 F7 F2 Q9 t0 F4 y0 ut F8 m1 F6 m3 z
         ·exact _P fun z=>FQ.f16 _k24 4 Q8 erz F0 u0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u6 F8 m1 z
         ·exact _P fun z=>FQ.f16 _k24 15 ez Q8 erz F0 u0 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 z
         ·exact _P fun z=>FQ.f16 _k24 11 ez Q8 erz F0 u0 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 z
        ·rcases h.zero67plus with u0|u0|u0|u0|⟨u0,k9⟩|u0|u0|u0
         ·exact False.elim (FQ.f1 _k0 0 u0 m1)
         ·exact False.elim (FQ.f3 _k2 0 u2 u0)
         ·exact _P fun z=>FQ.f16 _k24 16 erz F0 m8 F7 F2 Q9 t0 F4 y0 ut u6 F8 m1 u0 m3 re z
         ·exact _P fun z=>FQ.f16 _k24 17 ez erz F0 u0 F7 Q9 t0 F4 y0 ut F8 m1 F6 m3 re hz.hw z
         ·exact _P fun z=>FQ.f16 _k24 8 ez erz F0 k9 u0 F7 F2 Q9 t0 F4 y0 ut F8 m1 F6 m3 z
         ·exact _P fun z=>FQ.f16 _k24 4 Q8 erz F0 u0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u6 F8 m1 z
         ·exact _P fun z=>FQ.f16 _k24 15 ez Q8 erz F0 u0 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 z
         ·exact _P fun z=>FQ.f16 _k24 11 ez Q8 erz F0 u0 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 z
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m3
        exact _P fun z=>FQ.f16 _k24 18 u8 m3 ve F0 F1 Q1 F7 m0 Q9 vr t0 F4 y0 u6 F8 n3 z
      ·rcases h.zero67 with m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m1)
       ·exact False.elim (FQ.f3 _k2 0 u2 m3)
       ·exact _P fun z=>FQ.f16 _k24 19 ezr F0 m3 F1 Q1 F7 F2 un Q5 Q9 t0 F4 y0 F8 F6 m0 z
       ·exact _P fun z=>FQ.f16 _k24 20 ezr ue F0 u8 Q1 F7 F2 un Q5 Q9 t0 F4 y0 F8 F6 m0 z
       ·exact _P fun z=>FQ.f16 _k24 21 ezr F0 m3 F1 Q1 F7 h.q.ha F2 un Q5 Q9 t0 F4 y0 F8 m0 z
       ·exact _P fun z=>FQ.f16 _k24 22 ezr ue F0 m3 Q1 F7 F2 un Q5 Q9 t0 F4 y0 F8 F6 m0 z
       ·exact _P fun z=>FQ.f16 _k24 23 ezr ue F0 m3 Q1 F7 F2 un Q5 Q9 t0 F4 y0 F8 F6 m0 z
     ·rcases h.zero67 with m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m1)
      ·exact False.elim (FQ.f3 _k2 0 u2 m0)
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m1)
       ·exact False.elim (FQ.f3 _k2 0 u2 m3)
       ·exact _P fun z=>FQ.f16 _k25 0 erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u6 F8 m1 m3 z
       ·exact _P fun z=>FQ.f16 _k23 8 ez erz F0 m3 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k25 1 ezr ez erz F0 m3 Q1 F7 Q7 F2 un Q9 t0 F4 y0 F8 F6 z
       ·exact _P fun z=>FQ.f16 _k25 2 ez erz F0 m3 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u6 F8 m1 z
       ·exact _P fun z=>FQ.f16 _k25 3 Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 re z
       ·exact _P fun z=>FQ.f16 _k25 4 ezr ez erz F0 m3 Q1 F7 un Q5 Q9 t0 F4 y0 F8 F6 hz.hw z
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m1)
       ·exact False.elim (FQ.f3 _k2 0 u2 m3)
       ·exact _P fun z=>FQ.f16 _k25 5 ezr erz F0 u4 Q1 F7 Q7 F2 Q9 t0 F4 y0 ut u6 F8 m3 z
       ·exact _P fun z=>FQ.f16 _k23 8 ez erz F0 m3 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k25 6 ez Q8 erz F0 u8 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k25 7 Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut u6 F8 m1 hz.hw z
       ·exact _P fun z=>FQ.f16 _k24 15 ez Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k24 11 ez Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 z
      ·exact _P fun z=>FQ.f16 _k25 8 ez erz F0 m0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u6 F8 m1 z
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m1)
       ·exact False.elim (FQ.f3 _k2 0 u2 m3)
       ·exact _P fun z=>FQ.f16 _k25 9 ezr erz F0 m0 F7 F2 Q9 t0 F4 y0 ut u6 F8 m1 m3 re z
       ·exact _P fun z=>FQ.f16 _k23 8 ez erz F0 m3 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k25 6 ez Q8 erz F0 u8 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k25 10 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u6 F8 m1 z
       ·exact _P fun z=>FQ.f16 _k24 15 ez Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k24 11 ez Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 z
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m1)
       ·exact False.elim (FQ.f3 _k2 0 u2 m3)
       ·exact _P fun z=>FQ.f16 _k25 11 ezr erz F0 m0 F7 F2 Q9 t0 F4 y0 ut u6 F8 m1 m3 re z
       ·exact _P fun z=>FQ.f16 _k25 12 ezr ez erz F0 m3 F7 Q5 Q9 t0 F4 y0 ut F8 m1 F6 hz.hw z
       ·exact _P fun z=>FQ.f16 _k25 6 ez Q8 erz F0 u8 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k25 10 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 t0 F4 y0 ut u6 F8 m1 z
       ·exact _P fun z=>FQ.f16 _k24 15 ez Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 z
       ·exact _P fun z=>FQ.f16 _k24 11 ez Q8 erz F0 m3 F7 Q7 F2 Q9 t0 F4 y0 ut F8 m1 F6 z
   ·rcases h.cash67 with m2|⟨m2,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m2)
    ·exact _P fun z=>FQ.f16 _k25 13 h.pay.floor ezr av erz F0 F7 Q7 F2 Q5 Q9 t0 F4 y0 ur m9 F8 z
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with m1|⟨m1,u1,u5,u7,k5,p7⟩
   ·rcases h.fix with m2|⟨m2,m9,k3⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with m4|m4
     ·exact False.elim (FQ.f6 _k5 5 ez kwz Q7 tf m4)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with m0|m0
      ·exact _P fun z=>FQ.f15 _k12 11 ez G0 F0 kwz F7 Q9 Q4 F4 y0 ut m0 F8 m2 m1 Q6 z
      ·rcases h.zeros60 with ⟨m3,u8⟩|⟨m3,u8⟩|⟨m3,u8,k8,p3⟩|⟨m3,u8,k8,p3⟩|⟨m3,u8,k8,p3⟩|⟨m3,u8,k8,p3⟩|⟨m3,u8,k8,p3⟩
       ·exact False.elim (FQ.f1 _k0 0 m3 m2)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m8|m8
        ·rcases step53 r (16) with u0|u0
         ·exact _P fun z=>FQ.f15 _k12 12 G0 F0 F1 F7 Q9 Q4 F4 y0 m4 ut m0 F8 m2 m1 u0 z
         ·exact _P fun z=>FQ.f17 _k37 19 u0 F0 F1 F7 Q9 Q4 F4 y0 ut m0 m8 F8 m2 ay m1 u8 Q6 z
        ·rcases step53 w (0) with u0|u0
         ·exact _P fun z=>FQ.f15 _k12 13 F0 kwz F1 F7 Q9 Q4 F4 y0 m4 ut m0 F8 m2 m1 u0 z
         ·exact _P fun z=>FQ.f15 _k12 14 ez u0 G0 F0 h.b0 F7 Q7 Q9 Q4 F4 y0 ut tf m2 Q6 z
       ·exact _P fun z=>FQ.f16 _k25 14 G0 u8 k8 F0 F1 F7 Q9 Q4 F4 y0 ut tf F8 m2 m1 Q6 z
       ·exact _P fun z=>FQ.f16 _k25 15 G0 u8 k8 F0 F1 F7 Q9 F4 y0 ut tf p3 F8 m2 m1 Q6 z
       ·exact _P fun z=>FQ.f16 _k25 14 G0 u8 k8 F0 F1 F7 Q9 Q4 F4 y0 ut tf F8 m2 m1 Q6 z
       ·exact _P fun z=>FQ.f16 _k25 16 G0 u8 k8 F0 F1 F7 Q9 F4 y0 ut tf p3 F8 m2 m1 Q6 z
       ·exact _P fun z=>FQ.f16 _k25 17 G0 u8 k8 F0 F1 F7 Q9 F4 y0 ut tf p3 F8 m2 m1 Q6 z
    ·rcases h.uCases with m4|⟨m4,u2,k1,u6,p0⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with m0|m0
      ·exact False.elim (FQ.f6 _k5 5 ez kwz Q7 tf m0)
      ·rcases splitGap53 h.modT (by decide) (0) with m3|m3
       ·exact False.elim (FQ.f2 _k1 4 m2 m3 m4)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with m8|m8
        ·exact _P fun z=>FQ.f15 _k12 15 ez F0 kwz F7 Q9 Q4 F4 y0 m3 m8 h.q.hK F8 m1 m4 Q6 z
        ·rcases step53 w (0) with u0|u0
         ·exact _P fun z=>FQ.f15 _k12 16 F0 kwz F1 F7 Q9 Q4 F4 y0 m0 m3 m8 F8 m1 m4 u0 z
         ·exact _P fun z=>FQ.f15 _k12 17 ez u0 G0 F0 h.b0 F7 Q7 Q9 Q4 F4 y0 m3 tf m4 Q6 z
     ·rcases h.cash67 with m0|⟨m0,u4⟩
      ·exact False.elim (FQ.f1 _k0 0 m2 m0)
      ·rcases splitGap53 h.q.hp (by decide) (7) with m3|m3
       ·exact False.elim (FQ.f6 _k5 5 ez kwz Q7 tf m3)
       ·rcases step53 T (15) with m8|m8
        ·rcases h.neg hz with u0|⟨u0,k9⟩
         ·rcases step53 T (10) with k2|k2
          ·exact _P fun z=>FQ.f16 _k25 18 F0 F1 F7 u0 Q9 m4 k1 F4 y0 tf u4 F8 k2 m1 uk Q6 z
          ·exact _P fun z=>FQ.f15 _k12 18 ez k2 F0 F7 u0 Q9 Q4 m4 F4 y0 tf F8 m1 uk Q6 z
         ·rcases splitGap53 h.modT (by decide) (3) with k2|k2
          ·rcases splitMultiple53 hb0 (by decide) (-2) with n6|n6
           ·exact _P fun z=>FQ.f16 _k25 19 F0 kwz F1 F7 Q9 k1 F4 y0 n6 u4 k2 F8 m1 um Q6 u0 z
           ·exact _P fun z=>FQ.f16 _k25 20 F0 kwz F1 F7 Q9 k1 F4 y0 m3 n6 u4 k2 F8 m1 um u0 z
          ·exact False.elim (FQ.f2 _k1 6 m4 k2 m8)
        ·rcases splitGap53 h.modT (by decide) (3) with u0|u0
         ·exact False.elim (FQ.f2 _k1 7 m8 u0 um)
         ·exact _P fun z=>FQ.f15 _k12 19 F0 kwz F1 F7 Q9 Q4 F4 y0 m3 u0 F8 m1 uk um Q6 z
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m1
    rcases h.neg hz with m2|⟨m2,m9⟩
    ·exact _P fun z=>FQ.f15 _k12 20 m1 ve F0 F1 Q1 F7 m2 Q9 Q4 u7 F4 y0 tf F8 p7 z
    ·exact _P fun z=>FQ.f15 _k12 21 m1 ve F0 F1 Q1 F7 Q9 Q4 F4 y0 kz tf F8 m9 p7 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q4:=h.pay.pos;have F0:=h.q.hL;have F1:=h.q.hi;have F4:=h.q.hX;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m6,m5⟩|⟨m6,m5⟩
  ·rcases h.fix with m1|⟨m1,u1,u5⟩
   ·rcases hf with m2|m2
    ·rcases more (by omega) with m4|m4
     ·exact _P fun z=>FQ.f17 _k37 20 G0 ie m4 av uv F0 F1 Q1 F7 un Q4 hg F4 m5 m2 cm F8 z
     ·exact _P fun z=>FQ.f16 _k25 21 G0 h.q.hv.2 ie uv F0 Q1 F7 un Q4 hg F4 m6 m4 m5 cm F8 z
    ·rcases more (by omega) with m4|m4
     ·exact _P fun z=>FQ.f17 _k37 21 G0 m4 av F0 F1 F7 h.q.ha h.q.he.1 Q4 hg F4 ut m6 m5 cm F8 m1 z
     ·exact _P fun z=>FQ.f16 _k25 21 G0 h.q.hv.2 ie uv F0 Q1 F7 un Q4 hg F4 m6 m4 m5 cm F8 z
   ·rcases h.cash67 with m2|⟨m2,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m2)
    ·rcases hf with m4|m4
     ·rcases more (by omega) with m0|m0
      ·exact _P fun z=>FQ.f17 _k37 22 G0 m0 av F0 F1 F7 h.q.ha h.q.he.1 Q4 m1 hg F4 m5 m4 cm F8 u1 z
      ·exact _P fun z=>FQ.f17 _k37 23 G0 ie av F0 F7 h.q.hv.1 Q4 m1 hg F4 m6 m9 m0 m5 cm F8 um z
     ·rcases more (by omega) with m0|m0
      ·exact _P fun z=>FQ.f17 _k38 0 G0 m0 av F0 F1 F7 h.q.ha h.q.hv.1 h.q.he.1 Q4 m1 hg F4 m6 m5 cm F8 z
      ·exact _P fun z=>FQ.f17 _k37 23 G0 ie av F0 F7 h.q.hv.1 Q4 m1 hg F4 m6 m9 m0 m5 cm F8 um z
  ·exact _P fun z=>FQ.f16 _k25 22 her G0 ie uv F0 m6 F1 F7 Q4 hg m5 F4 ut cm F8 gr z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q4:=h.pay.pos;have Q5:=h.q.he.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F1:=h.q.hi;have F2:=h.q.hr;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F2;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m7|m7
  ·specialize eqn m7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f18 _k42 19 hk G0 av hX F1 Q1 F7 hL h.q.ha h.q.hv.1 Q5 Q9 Q4 hg wax1 m1 F8 wax0 z
    ·exact _P fun z=>FQ.f17 _k38 1 hk G0 Q8 ie uv hX Q1 F7 hL un Q9 Q4 hg wax1 m1 F8 wax0 z
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f18 _k42 20 hk G0 av F1 Q1 F7 wax2 h.q.ha h.q.hv.1 Q5 Q9 Q4 hg wax3 wax1 m1 F8 wax0 z
    ·exact _P fun z=>FQ.f17 _k38 2 hk G0 Q8 ie uv Q1 F7 wax2 un Q9 Q4 hg wax3 wax1 m1 F8 wax0 z
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f18 _k42 21 hk G0 av F1 Q1 F7 h.q.ha h.q.hv.1 Q5 Q9 Q4 hg wax2 wax1 m1 wax3 F8 wax0 z
    ·exact _P fun z=>FQ.f17 _k38 3 hk G0 Q8 ie uv Q1 F7 un Q9 Q4 hg wax2 wax1 wax3 m1 F8 wax0 z
   ·exact _P fun z=>FQ.f16 _k25 23 m7 hk G0 F1 F7 F2 Q5 Q9 Q4 rv ur ut wax1 wax2 wax0 F8 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m1|m1
   ·exact _P fun z=>FQ.f18 _k42 22 hk y G0 av F1 Q1 F7 h.q.ha F2 un Q5 Q4 m7 m1 cm lmu xmu F8 z
   ·rcases nearDiv53 nuq with m2|⟨m2,m9⟩
    ·exact _P fun z=>FQ.f17 _k38 4 hk y G0 Q8 ie uv Q1 F7 un Q4 m7 m1 cm lmu xmu F8 m2 z
    ·rcases h.bucket hg with m4|⟨m4,u2⟩|⟨m4,u2⟩|⟨m4,u2⟩
     ·exact False.elim (FQ.f1 _k0 2 m4 m7)
     ·exact _P fun z=>FQ.f17 _k38 5 hk u2 y G0 F1 F7 F2 Q5 Q4 m7 rv ur ut m2 m9 xmu F8 z
     ·exact _P fun z=>FQ.f17 _k38 6 m4 hk y G0 F1 F7 F2 Q5 Q4 u2 rv ur ut m2 m9 xmu F8 z
     ·exact _P fun z=>FQ.f17 _k38 7 hk y G0 F1 F7 Q5 Q4 rv ur ut u2 m2 m9 m1 cm xmu F8 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q3:=h.pay.floor;have Q4:=h.pay.pos;have Q5:=h.q.he.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F4:=h.q.hX;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k0⟩|⟨m7,k0⟩|⟨m7,k0⟩
  ·specialize one m7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 11 wax0 high.eq G0 Q8 hw h.b0 Q7 F3 hg)
   ·exact False.elim (FQ.f8 _k7 12 wax0 high.eq G0 Q8 hw h.b0 Q7 F3 hg)
   ·exact _P fun z=>FQ.f17 _k38 8 wax0 high.eq G0 ie av hw h.b0 Q1 F7 wax1 F3 Q7 Q9 Q4 hg F4 wax2 z
   ·rcases step53 r (57) with m1|m1
    ·exact _P fun z=>FQ.f17 _k38 9 wax0 high.eq G0 ie av F0 h.b0 Q1 F7 F3 Q7 Q9 Q4 hg wax1 F4 m1 z
    ·rcases h.vCases with m2|⟨m2,m9,k3,u3,p4,p2⟩
     ·rcases h.uCases with m4|⟨m4,u2,k1,u6,p0⟩
      ·exact _P fun z=>FQ.f16 _k26 0 wax0 m7 m1 G0 F0 F1 Q1 F7 Q5 Q9 Q4 wax1 F4 F8 m2 m4 z
      ·exact _P fun z=>FQ.f17 _k38 10 wax0 high.eq G0 F0 F1 F7 Q5 Q9 Q4 u2 k1 hg wax1 F4 F8 m2 um z
     ·exact _P fun z=>FQ.f17 _k38 11 wax0 m9 m2 high.eq G0 ie F0 F1 Q1 F7 Q9 Q4 hg wax1 F4 F8 p2 z
   ·exact _P fun z=>FQ.f17 _k38 12 wax0 high.eq G0 av wax2 F1 Q1 F7 wax1 F3 Q7 Q5 Q9 Q4 hg wax3 F8 z
   ·rcases splitGap53 h.q.hp (by decide) (22) with m1|m1
    ·rcases step53 r (44) with m2|m2
     ·exact False.elim (FQ.f8 _k7 13 wax0 high.eq G0 Q8 h.b0 Q7 F3 hg m2)
     ·exact _P fun z=>FQ.f17 _k38 13 wax0 high.eq m2 av la F0 h.b0 F7 wax1 F3 Q7 Q9 Q4 hg wax2 ut m1 z
    ·exact _P fun z=>FQ.f17 _k38 14 wax0 m7 high.eq G0 ie av F0 F1 F7 wax1 Q5 Q9 Q4 wax2 m1 ut F8 z
   ·rcases h.mains60 high with ⟨m1,u1⟩|⟨m1,u1,u5,u7⟩|⟨m1,u1,u5,u7⟩|⟨m1,u1,u5,u7,k5⟩|⟨m1,u1,u5,u7,k5⟩
    ·rcases h.cash67 with m2|⟨m2,m9⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·exact _P fun z=>FQ.f17 _k38 15 wax0 m7 high.eq lm Q3 ie av uv F1 F7 wax1 Q9 wax2 F4 m9 F8 high.w2 z
    ·rcases splitGap53 h.q.hp (by decide) (20) with m2|m2
     ·exact False.elim (FQ.f6 _k5 3 lm Q8 Q7 F3 hg m2 Q6)
     ·rcases step53 r (42) with m4|m4
      ·exact False.elim (FQ.f5 _k4 2 high.eq u1 F3 hg m2 m4)
      ·rcases h.vCases with m0|⟨m0,u4,k7,p1,n2,n1⟩
       ·rcases step53 p (185) with m3|m3
        ·rcases splitGap53 h.q.hp (by decide) (21) with m8|m8
         ·rcases step53 p (158) with u0|u0
          ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 7 wax0 high.eq m7 Q8 u1 Q7 u7 m8 Q6 u0)
          ·rcases step53 k (53) with k2|k2
           ·exact _P fun z=>FQ.f17 _k38 16 wax0 m7 high.eq u0 m4 F7 wax1 Q9 wax2 F4 ut u5 m8 F8 m1 m0 k2 z
           ·exact _P fun z=>FQ.f17 _k38 17 wax0 m7 k2 F7 wax1 F3 Q9 wax2 F4 ut u7 m8 F8 m1 m0 Q6 m3 z
         ·exact _P fun z=>FQ.f17 _k38 18 wax0 m7 high.eq u1 F1 F7 wax1 Q5 Q9 wax2 F4 m8 ut u7 F8 m1 m0 z
        ·rcases splitGap53 h.q.hp (by decide) (21) with m8|m8
         ·exact _P fun z=>FQ.f17 _k38 19 wax0 m7 high.eq m3 m4 F7 wax1 Q9 wax2 F4 ut u5 u7 m8 F8 m1 m0 z
         ·exact _P fun z=>FQ.f17 _k38 20 wax0 m7 high.eq m3 u1 F1 F7 wax1 Q5 Q9 wax2 F4 m8 ut F8 m1 m0 z
       ·exact _P fun z=>FQ.f17 _k38 21 wax0 m7 u4 m0 high.eq Q8 ie Q1 F7 wax1 Q9 wax2 F4 u7 F8 n1 high.w2 z
    ·rcases h.vCases with m2|⟨m2,m9,k3,u3,p4,p2⟩
     ·rcases step53 b (0) with m4|m4
      ·rcases step53 i (0) with m0|m0
       ·rcases step53 k (53) with m3|m3
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 8 wax0 high.eq m7 lm u1 m0 m2 m3)
        ·exact _P fun z=>FQ.f17 _k38 22 wax0 m7 high.eq m3 F1 F7 wax1 F3 Q9 wax2 F4 ut u7 m4 m1 m2 Q6 z
       ·exact False.elim (FQ.f3 _k2 1 m0 u1 m2 Q6)
      ·exact False.elim (FQ.f4 _k3 0 m4 u1 F8 m2 Q6)
     ·exact False.elim (FQ.f6 _k5 0 m2 m9 F1 u5 Q6 high.w2)
    ·exact _P fun z=>FQ.f17 _k38 23 wax0 m7 high.eq lm ie F7 wax1 Q7 Q5 Q9 wax2 F4 ut u1 u7 F8 m1 z
    ·exact _P fun z=>FQ.f17 _k38 23 wax0 m7 high.eq lm ie F7 wax1 Q7 Q5 Q9 wax2 F4 ut u1 u7 F8 m1 z
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f17 _k39 0 m7 high.eq lm Q3 Q8 ie av F0 Q1 F7 Q7 Q9 F4 y7 wax0 F8 high.w2 z
    ·exact _P fun z=>FQ.f17 _k39 1 m7 high.eq lm Q3 Q8 ie av F0 Q1 F7 Q7 Q9 wax1 F4 ge8 F8 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k39 2 m7 high.eq k0 G0 av F0 F1 Q1 F7 F3 Q7 Q5 Q4 F4 y F8 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k39 3 m7 high.eq G0 av F0 F1 Q1 F7 F3 Q7 Q5 Q4 F4 y k0 F8 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k39 4 high.eq lm G0 av F0 F1 Q1 F7 F3 Q5 Q4 F4 y m7 k0 F8 high.w2 z
theorem cashA512x68p9fc0872810:Rules53 .a 512 ⟨1575128074,1228713971,-1694103795,490793641,899601780,-1390379421,0,0,393908558,5000,28214704,42004858,-826227739,197970351,55032830,37058930,32995042⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q3:=h.pay.floor;have Q4:=h.pay.pos;have Q5:=h.q.he.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F2:=h.q.hr;have F4:=h.q.hX;have F6:=h.limit;have F7:=h.cz;have F8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨m6,m5,u9,k6⟩|⟨m6,m5,u9,k6,p9⟩|⟨m6,m5⟩|⟨m6,m5,u9⟩|⟨m6,m5⟩|⟨m6,m5,u9⟩|⟨m6,m5,u9⟩|⟨m6,m5⟩
  ·exact _P fun z=>FQ.f15 _k13 14 m6 ezr h.so erz ue F1 F7 m5 u9 k6 un Q9 Q4 Q1 F8 z
  ·exact _P fun z=>FQ.f15 _k13 15 m6 ezr h.so erz ue F1 m5 u9 un Q9 Q4 Q1 k6 p9 F8 z
  ·rcases h.noGPay with m1|⟨m1,u1⟩|m1
   ·exact False.elim (FQ.f8 _k7 6 m6 m1 h.so Q8 h.b0 Q7 Q5 az hz.hw)
   ·rcases h.cash67 with m2|⟨m2,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m2)
    ·rcases splitGap53 h.modT (by decide) (258) with m4|m4
     ·exact _P fun z=>FQ.f16 _k28 7 m6 Q3 ezr erz F0 F7 Q7 F2 Q9 F4 m5 m9 az m4 F8 hz.hw z
     ·exact _P fun z=>FQ.f16 _k28 8 m6 Q3 ezr ez erz F0 F7 Q7 F2 Q9 F4 m5 m4 az F8 hz.hw z
   ·rcases h.zeros60 with ⟨m2,m9⟩|⟨m2,m9⟩|⟨m2,m9,k3,u3⟩|⟨m2,m9,k3,u3⟩|⟨m2,m9,k3,u3⟩|⟨m2,m9,k3,u3⟩|⟨m2,m9,k3,u3⟩
    ·rcases h.cash67 with m4|⟨m4,u2⟩
     ·exact False.elim (FQ.f1 _k0 0 m2 m4)
     ·exact _P fun z=>FQ.f16 _k28 9 m6 ezr ez av erz F0 F7 h.q.ha Q7 Q9 F4 m5 u2 m1 F8 hz.hw z
    ·exact _P fun z=>FQ.f16 _k28 10 m6 ezr ez F0 F7 Q7 un Q9 Q1 F4 m5 m1 F8 F6 m9 Q6 z
    ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,u2⟩|m4|m4|m4
     ·exact False.elim (FQ.f1 _k0 0 m4 m2)
     ·exact False.elim (FQ.f3 _k2 2 m9 m4)
     ·exact _P fun z=>FQ.f16 _k28 11 m6 ez k3 erz F0 F7 Q7 F2 Q9 F4 m5 ut u3 F8 m4 m2 z
     ·exact _P fun z=>FQ.f16 _k28 12 m6 Q8 erz F0 m4 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
     ·exact _P fun z=>FQ.f16 _k28 13 m6 ezr Q8 erz F0 u2 F7 Q7 un Q5 Q9 Q1 F4 m5 F8 F6 z
     ·exact _P fun z=>FQ.f16 _k28 14 m6 Q8 k3 erz F0 m4 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 m2 z
     ·exact _P fun z=>FQ.f16 _k28 15 m6 ezr Q8 erz F0 m4 F7 Q7 un Q5 Q9 Q1 F4 m5 F8 F6 z
     ·exact _P fun z=>FQ.f16 _k28 16 m6 ezr Q8 erz F0 m4 F7 Q7 un Q5 Q9 Q1 F4 m5 F8 F6 z
    ·rcases h.zero66 with m4|m4|m4|m4
     ·exact False.elim (FQ.f1 _k0 0 m4 m2)
     ·exact False.elim (FQ.f3 _k2 2 m9 m4)
     ·rcases h.zero67 with m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 2 m9 m0)
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m2)
       ·exact False.elim (FQ.f3 _k2 2 m9 m3)
       ·exact _P fun z=>FQ.f16 _k28 17 m6 erz F0 m0 F7 F2 Q5 Q9 F4 m5 ut u3 F8 hz.hw m3 m2 z
       ·exact _P fun z=>FQ.f16 _k28 18 m6 Q8 erz F0 m3 F7 F2 Q5 Q9 F4 m5 ut F8 F6 hz.hw m2 z
       ·exact _P fun z=>FQ.f16 _k28 19 m6 ezr erz F0 u8 m3 F7 F2 un Q9 Q1 F4 m5 F8 F6 m4 z
       ·exact _P fun z=>FQ.f16 _k28 20 m6 ezr Q8 erz F0 m3 F7 F2 Q9 F4 m5 ut u3 F8 m4 m2 z
       ·exact _P fun z=>FQ.f16 _k28 21 m6 Q8 erz F0 m3 F7 Q7 F2 Q9 F4 m5 ut F8 F6 m4 m2 z
       ·exact _P fun z=>FQ.f16 _k28 22 m6 Q8 erz F0 m3 F7 Q7 F2 Q9 F4 m5 ut F8 F6 m4 m2 z
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m2)
       ·exact False.elim (FQ.f3 _k2 2 m9 m3)
       ·exact _P fun z=>FQ.f16 _k28 23 m6 ezr erz F0 u4 F7 F2 Q9 F4 m5 ut u3 F8 m3 m4 m2 z
       ·exact _P fun z=>FQ.f16 _k28 18 m6 Q8 erz F0 m3 F7 F2 Q5 Q9 F4 m5 ut F8 F6 hz.hw m2 z
       ·exact _P fun z=>FQ.f16 _k29 0 m6 Q8 erz F0 u8 m3 F7 F2 Q9 F4 m5 ut F8 F6 m4 m2 z
       ·exact _P fun z=>FQ.f16 _k28 20 m6 ezr Q8 erz F0 m3 F7 F2 Q9 F4 m5 ut u3 F8 m4 m2 z
       ·exact _P fun z=>FQ.f16 _k28 21 m6 Q8 erz F0 m3 F7 Q7 F2 Q9 F4 m5 ut F8 F6 m4 m2 z
       ·exact _P fun z=>FQ.f16 _k29 1 m6 Q8 erz F0 m3 F7 F2 Q9 F4 m5 ut F8 F6 hz.hw m4 m2 z
      ·exact _P fun z=>FQ.f16 _k29 2 m6 ezr Q8 erz F0 m0 F7 F2 Q9 F4 m5 ut u3 F8 m4 m2 z
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m2)
       ·exact False.elim (FQ.f3 _k2 2 m9 m3)
       ·exact _P fun z=>FQ.f16 _k29 3 m6 ezr erz F0 m0 F7 F2 Q9 F4 m5 ut u3 F8 m3 m4 m2 z
       ·exact _P fun z=>FQ.f16 _k28 18 m6 Q8 erz F0 m3 F7 F2 Q5 Q9 F4 m5 ut F8 F6 hz.hw m2 z
       ·exact _P fun z=>FQ.f16 _k29 4 m6 Q8 erz F0 u8 F7 Q7 F2 Q9 F4 m5 ut F8 F6 m4 m2 z
       ·exact _P fun z=>FQ.f16 _k28 20 m6 ezr Q8 erz F0 m3 F7 F2 Q9 F4 m5 ut u3 F8 m4 m2 z
       ·exact _P fun z=>FQ.f16 _k28 21 m6 Q8 erz F0 m3 F7 Q7 F2 Q9 F4 m5 ut F8 F6 m4 m2 z
       ·exact _P fun z=>FQ.f16 _k28 22 m6 Q8 erz F0 m3 F7 Q7 F2 Q9 F4 m5 ut F8 F6 m4 m2 z
      ·rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u8⟩|m3|m3|m3
       ·exact False.elim (FQ.f1 _k0 0 m3 m2)
       ·exact False.elim (FQ.f3 _k2 2 m9 m3)
       ·exact _P fun z=>FQ.f16 _k29 5 m6 ezr erz F0 m0 F7 F2 Q9 F4 m5 ut u3 F8 m3 m4 m2 z
       ·exact _P fun z=>FQ.f16 _k28 12 m6 Q8 erz F0 m3 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
       ·exact _P fun z=>FQ.f16 _k29 6 m6 Q8 erz F0 u8 F7 F2 Q9 F4 m5 ut F8 F6 hz.hw m4 m2 z
       ·exact _P fun z=>FQ.f16 _k28 20 m6 ezr Q8 erz F0 m3 F7 F2 Q9 F4 m5 ut u3 F8 m4 m2 z
       ·exact _P fun z=>FQ.f16 _k28 21 m6 Q8 erz F0 m3 F7 Q7 F2 Q9 F4 m5 ut F8 F6 m4 m2 z
       ·exact _P fun z=>FQ.f16 _k28 22 m6 Q8 erz F0 m3 F7 Q7 F2 Q9 F4 m5 ut F8 F6 m4 m2 z
     ·exact _P fun z=>FQ.f16 _k29 7 m6 ezr erz F0 F1 F7 Q7 un Q9 Q1 F4 m5 u3 F8 m4 Q6 z
    ·exact _P fun z=>FQ.f16 _k29 8 m6 ezr ez k3 erz F0 F7 Q7 Q9 F4 m5 ut u3 F8 hz.hw m2 z
    ·rcases h.zero67 with m4|m4|m4|⟨m4,u2⟩|m4|m4|m4
     ·exact False.elim (FQ.f1 _k0 0 m4 m2)
     ·exact False.elim (FQ.f3 _k2 2 m9 m4)
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 2 m9 m0)
      ·exact _P fun z=>FQ.f16 _k29 9 m6 erz F0 m4 F7 Q7 F2 Q5 Q9 F4 m5 ut u3 F8 m0 m2 z
      ·exact _P fun z=>FQ.f16 _k28 12 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 10 m6 ezr erz F0 u4 m0 F7 Q7 F2 un Q9 Q1 F4 m5 F8 F6 z
      ·exact _P fun z=>FQ.f16 _k29 11 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut u3 F8 m2 z
      ·exact _P fun z=>FQ.f16 _k29 12 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 13 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 2 m9 m0)
      ·exact _P fun z=>FQ.f16 _k29 14 m6 ezr erz F0 u2 m4 F7 Q7 F2 Q9 F4 m5 ut F8 m0 m2 z
      ·exact _P fun z=>FQ.f16 _k28 18 m6 Q8 erz F0 m0 F7 F2 Q5 Q9 F4 m5 ut F8 F6 hz.hw m2 z
      ·exact _P fun z=>FQ.f16 _k29 15 m6 ez erz F0 u4 m0 F7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 16 m6 ez erz F0 m0 F7 F2 Q5 Q9 F4 m5 ut u3 F8 hz.hw m2 z
      ·exact _P fun z=>FQ.f16 _k29 12 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 13 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
     ·exact _P fun z=>FQ.f16 _k29 17 m6 Q8 erz F0 m4 F7 Q7 F2 Q9 F4 m5 ut u3 F8 hz.hw m2 z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 2 m9 m0)
      ·exact _P fun z=>FQ.f16 _k29 18 m6 ezr erz F0 m4 F7 F2 Q9 F4 m5 ut u3 F8 m0 re m2 z
      ·exact _P fun z=>FQ.f16 _k29 19 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 15 m6 ez erz F0 u4 m0 F7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 20 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut u3 F8 m2 z
      ·exact _P fun z=>FQ.f16 _k29 21 m6 ez Q8 erz F0 m0 F7 Q7 F2 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 22 m6 ez Q8 erz F0 m0 F7 Q7 F2 Q9 F4 m5 ut F8 F6 m2 z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 2 m9 m0)
      ·exact _P fun z=>FQ.f16 _k29 23 m6 ezr erz F0 m4 F7 F2 Q9 F4 m5 ut u3 F8 m0 re m2 z
      ·exact _P fun z=>FQ.f16 _k29 19 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 15 m6 ez erz F0 u4 m0 F7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 20 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut u3 F8 m2 z
      ·exact _P fun z=>FQ.f16 _k29 21 m6 ez Q8 erz F0 m0 F7 Q7 F2 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 22 m6 ez Q8 erz F0 m0 F7 Q7 F2 Q9 F4 m5 ut F8 F6 m2 z
    ·rcases h.zero67 with m4|m4|m4|⟨m4,u2⟩|m4|m4|m4
     ·exact False.elim (FQ.f1 _k0 0 m4 m2)
     ·exact False.elim (FQ.f3 _k2 2 m9 m4)
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 2 m9 m0)
      ·exact _P fun z=>FQ.f16 _k30 0 m6 erz F0 m4 F7 Q7 F2 Q5 Q9 F4 m5 ut u3 F8 m0 m2 z
      ·exact _P fun z=>FQ.f16 _k29 19 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 10 m6 ezr erz F0 u4 m0 F7 Q7 F2 un Q9 Q1 F4 m5 F8 F6 z
      ·exact _P fun z=>FQ.f16 _k30 1 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut u3 F8 m2 z
      ·exact _P fun z=>FQ.f16 _k29 12 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 13 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 2 m9 m0)
      ·exact _P fun z=>FQ.f16 _k30 2 m6 ezr erz F0 u2 F7 Q7 F2 Q9 F4 m5 ut u3 F8 m0 m2 z
      ·exact _P fun z=>FQ.f16 _k28 12 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 15 m6 ez erz F0 u4 m0 F7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k30 3 m6 ez erz F0 m0 F7 F2 Q5 Q9 F4 m5 ut u3 F8 hz.hw m2 z
      ·exact _P fun z=>FQ.f16 _k29 12 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 13 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
     ·exact _P fun z=>FQ.f16 _k30 4 m6 Q8 erz F0 m4 F7 Q7 F2 Q9 F4 m5 ut u3 F8 hz.hw m2 z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 2 m9 m0)
      ·exact _P fun z=>FQ.f16 _k30 5 m6 ezr erz F0 m4 F7 F2 Q9 F4 m5 ut u3 F8 m0 re m2 z
      ·exact _P fun z=>FQ.f16 _k29 19 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 15 m6 ez erz F0 u4 m0 F7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k30 6 m6 Q8 erz F0 m0 F7 Q7 F2 Q9 F4 m5 ut u3 F8 hz.hw m2 z
      ·exact _P fun z=>FQ.f16 _k29 21 m6 ez Q8 erz F0 m0 F7 Q7 F2 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 22 m6 ez Q8 erz F0 m0 F7 Q7 F2 Q9 F4 m5 ut F8 F6 m2 z
     ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u4⟩|m0|m0|m0
      ·exact False.elim (FQ.f1 _k0 0 m0 m2)
      ·exact False.elim (FQ.f3 _k2 2 m9 m0)
      ·exact _P fun z=>FQ.f16 _k30 7 m6 ezr erz F0 m4 F7 F2 Q9 F4 m5 ut u3 F8 m0 re m2 z
      ·exact _P fun z=>FQ.f16 _k29 19 m6 ez erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 15 m6 ez erz F0 u4 m0 F7 F2 Q5 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k30 8 m6 Q8 erz F0 m0 F7 Q7 F2 Q5 Q9 F4 m5 ut u3 F8 m2 z
      ·exact _P fun z=>FQ.f16 _k29 21 m6 ez Q8 erz F0 m0 F7 Q7 F2 Q9 F4 m5 ut F8 F6 m2 z
      ·exact _P fun z=>FQ.f16 _k29 22 m6 ez Q8 erz F0 m0 F7 Q7 F2 Q9 F4 m5 ut F8 F6 m2 z
  ·exact _P fun z=>FQ.f16 _k30 9 m6 Q3 ezr ez erz F0 F2 Q9 m5 F4 u9 az rb F8 hz.hw re z
  ·exact _P fun z=>FQ.f16 _k30 10 Q3 ezr ez av erz F0 F7 F2 Q9 F4 m5 m6 rb F8 hz.hw re z
  ·rcases h.fix with m1|⟨m1,u1,u5⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with m2|m2
    ·exact False.elim (FQ.f6 _k5 7 m6 ez kwz Q7 m2)
    ·rcases h.neg hz with m4|⟨m4,u2⟩
     ·rcases h.vCases with m0|⟨m0,u4,k7,p1,n2,n1⟩
      ·exact _P fun z=>FQ.f15 _k13 16 m6 h.so F0 m5 F1 F7 Q9 Q4 u9 m2 ut F8 m0 Q6 m1 z
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
       exact _P fun z=>FQ.f15 _k13 17 m6 m0 ve F0 m5 F1 F7 m4 Q9 Q4 Q1 p1 u9 F8 n1 z
     ·exact _P fun z=>FQ.f15 _k13 18 m6 ez F0 m5 F1 F7 Q9 Q4 u9 m2 ut F8 m4 u2 m1 z
   ·rcases h.cash67 with m2|⟨m2,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m2)
    ·rcases h.uCases with m4|⟨m4,u2,k1,u6,p0⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with m0|m0
      ·exact False.elim (FQ.f6 _k5 7 m6 ez kwz Q7 m0)
      ·exact _P fun z=>FQ.f15 _k13 19 m6 h.so F0 m5 F1 F7 Q9 Q4 m1 u9 m0 F8 u1 m4 Q6 z
     ·rcases splitGap53 h.q.hp (by decide) (63) with m0|m0
      ·exact False.elim (FQ.f6 _k5 7 m6 ez kwz Q7 m0)
      ·rcases step53 T (10) with m3|m3
       ·exact _P fun z=>FQ.f16 _k30 11 m6 F0 m5 F1 F7 Q9 m4 k1 u9 m0 m9 F8 u1 uk Q6 m3 z
       ·rcases splitGap53 h.modT (by decide) (2) with m8|m8
        ·exact False.elim (FQ.f2 _k1 5 m3 m8 um)
        ·exact _P fun z=>FQ.f14 _k10 0 F0 m5 F1 F7 Q9 Q4 u9 m0 m8 F8 u1 uk um Q6 z
  ·exact _P fun z=>FQ.f15 _k13 20 m6 ez uv F0 kwz F1 Q9 Q4 m5 F4 u9 ut F8 uk um z
  ·exact _P fun z=>FQ.f15 _k13 21 ez m5 uv F0 kwz F1 F7 Q9 Q4 F4 ut m6 F8 uk um z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q4:=h.pay.pos;have Q6:=h.q.he.2;have Q8:=h.q.hv.2;have F0:=h.q.hL;have F1:=h.q.hi;have F4:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨m6,m5⟩|⟨m6,m5,u9⟩|⟨m6,m5,u9⟩|⟨m6,m5⟩
  ·rcases hf with m1|m1
   ·exact _P fun z=>FQ.f16 _k30 12 m5 Q8 uv F0 F1 h.cz Q4 Q1 hg F4 m1 cm h.bi uk Q6 z
   ·exact _P fun z=>FQ.f17 _k40 13 m5 m1 h.so av F0 F1 h.b0 h.cz h.q.ha h.q.hv.1 Q4 Q1 hg F4 m6 cm Q6 z
  ·rcases hf with m1|m1
   ·exact _P fun z=>FQ.f16 _k30 13 h.so Q8 uv F0 m6 h.cz Q4 Q1 hg F4 u9 ut m1 cm h.bi Q6 z
   ·exact _P fun z=>FQ.f17 _k40 14 m1 h.so av F0 F1 h.b0 h.cz h.q.ha h.q.hv.1 Q4 Q1 hg F4 u9 m5 cm Q6 z
  ·exact _P fun z=>FQ.f16 _k30 14 m6 her h.so Q8 uv F1 h.cz m5 Q4 Q1 F4 u9 cm h.bi gr Q6 z
  ·exact _P fun z=>FQ.f17 _k40 15 h.pay.floor her Q8 av uv F0 F1 h.cz Q1 F4 m5 m6 cm h.bi gr hw Q6 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q4:=h.pay.pos;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q9:=h.q.hc;have F1:=h.q.hi;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m7|m7
  ·specialize eqn m7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f18 _k43 4 hk G0 av hX F1 h.b0 F7 hL h.q.ha Q7 Q9 Q4 Q1 hg wax1 m1 wax0 Q6 z
    ·exact _P fun z=>FQ.f17 _k40 16 hk G0 ie uv hX F1 F7 hL Q9 Q4 hg wax1 ut m1 F8 wax0 Q6 z
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f18 _k43 5 hk G0 av F1 h.b0 F7 wax2 h.q.ha Q7 Q9 Q4 Q1 hg wax3 wax1 m1 wax0 Q6 z
    ·exact _P fun z=>FQ.f17 _k40 17 hk G0 ie uv F1 F7 wax2 Q9 Q4 hg wax3 wax1 ut m1 F8 wax0 Q6 z
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f18 _k43 6 hk G0 av F1 h.b0 F7 h.q.ha Q7 Q9 Q4 Q1 hg wax2 wax1 m1 wax3 wax0 Q6 z
    ·exact _P fun z=>FQ.f17 _k40 18 hk G0 ie uv F1 F7 Q9 Q4 hg wax2 wax1 ut wax3 m1 F8 wax0 Q6 z
   ·rcases h.vCases with m1|⟨m1,u1,u5,u7,k5,p7⟩
    ·rcases step53 w (0) with m2|m2
     ·exact _P fun z=>FQ.f16 _k30 15 m7 hk ue F1 F7 Q9 Q4 Q1 wax2 ur wax1 wax0 F8 m2 m1 re z
     ·rcases h.uCases with m4|⟨m4,u2,k1,u6,p0⟩
      ·exact _P fun z=>FQ.f16 _k30 16 m7 hk m2 G0 F7 Q7 Q9 Q4 Q1 wax2 wax1 hs wax0 m4 Q6 re z
      ·rcases h.cash67 with m0|⟨m0,u4⟩
       ·exact False.elim (FQ.f1 _k0 0 u2 m0)
       ·exact _P fun z=>FQ.f17 _k40 19 m7 hk h.q.hv.2 F7 Q9 Q4 m4 k1 wax2 ur wax1 wax0 u4 F8 m1 uk Q6 z
    ·have vr:=hv m1
     rcases splitGap53 h.q.hp (by decide) (0) with m2|m2
     ·exact False.elim (FQ.f2 _k1 10 vr m2 Q6)
     ·exact _P fun z=>FQ.f16 _k30 17 m7 m1 hk G0 F1 F7 Q9 Q4 Q1 wax2 m2 wax1 wax0 F8 p7 Q6 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m1|m1
   ·exact _P fun z=>FQ.f18 _k43 7 hk y G0 av ue F1 F7 h.q.ha Q7 Q4 Q1 m7 hs m1 cm lmu xmu Q6 z
   ·rcases nearDiv53 nuq with m2|⟨m2,m9⟩
    ·exact _P fun z=>FQ.f17 _k40 20 hk y G0 ie uv F1 F7 Q4 m7 ut m1 cm lmu xmu F8 m2 Q6 z
    ·rcases h.bucket hg with m4|⟨m4,u2⟩|⟨m4,u2⟩|⟨m4,u2⟩
     ·exact False.elim (FQ.f1 _k0 4 m4 m7)
     ·exact _P fun z=>FQ.f17 _k40 21 hk u2 y G0 uv ue F1 F7 Q4 m7 rv ut m2 m9 xmu F8 Q6 z
     ·rcases h.vCases with m0|⟨m0,u4,k7,p1,n2,n1⟩
      ·rcases step53 w (0) with m3|m3
       ·exact _P fun z=>FQ.f17 _k40 22 m4 hk y ue F1 F7 Q4 Q1 u2 ur m2 m9 xmu F8 m3 m0 re z
       ·rcases h.uCases with m8|⟨m8,k4,p5,p6,p8⟩
        ·exact _P fun z=>FQ.f17 _k40 23 m4 hk m3 y G0 F7 Q7 Q4 Q1 u2 hs m2 m9 xmu m8 Q6 re z
        ·rcases h.cash67 with u0|⟨u0,k9⟩
         ·exact False.elim (FQ.f1 _k0 0 k4 u0)
         ·exact _P fun z=>FQ.f18 _k43 8 m4 hk y h.q.hv.2 F7 Q4 m8 p5 u2 ur m2 m9 k9 xmu F8 m0 uk Q6 z
      ·have vr:=hv m0
       rcases splitGap53 h.q.hp (by decide) (0) with m3|m3
       ·exact False.elim (FQ.f2 _k1 10 vr m3 Q6)
       ·exact _P fun z=>FQ.f17 _k41 0 m4 m0 hk y G0 F1 F7 Q4 Q1 m3 u2 m2 m9 xmu F8 n1 Q6 z
     ·exact _P fun z=>FQ.f17 _k41 1 hk y G0 uv ue F1 F7 Q4 rv ut u2 m2 m9 cm xmu F8 Q6 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q3:=h.pay.floor;have Q4:=h.pay.pos;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F4:=h.q.hX;have F7:=h.cz;have F8:=h.bi;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k0⟩|⟨m7,k0⟩|⟨m7,k0⟩
  ·specialize one m7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 17 wax0 high.eq G0 Q8 hw F9 Q7 F3 hg)
   ·exact False.elim (FQ.f8 _k7 18 wax0 high.eq G0 Q8 hw F9 Q7 F3 hg)
   ·exact _P fun z=>FQ.f17 _k41 2 wax0 high.eq G0 av hw la F9 F7 wax1 Q7 Q9 Q4 hg F4 wax2 ut Q6 z
   ·exact _P fun z=>FQ.f17 _k41 3 wax0 high.eq G0 av la F0 F1 F9 F7 Q7 Q9 Q4 hg F4 wax1 ut Q6 z
   ·exact _P fun z=>FQ.f17 _k41 4 wax0 high.eq G0 av la wax2 F1 F9 F7 wax1 Q7 Q9 Q4 hg ut wax3 Q6 z
   ·rcases h.uCases with m1|⟨m1,u1,u5,u7,k5⟩
    ·rcases step53 r (358) with m2|m2
     ·rcases splitGap53 h.q.hp (by decide) (178) with m4|m4
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 9 wax0 high.eq G0 Q8 F9 Q7 F3 hg m4 Q6)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 10 wax0 high.eq G0 ie F9 Q7 F3 hg m4 m2)
     ·rcases h.vCases with m4|⟨m4,u2,k1,u6,p0,n0⟩
      ·exact _P fun z=>FQ.f17 _k41 5 wax0 m7 high.eq m2 G0 la F0 F1 F7 wax1 Q9 Q4 Q1 wax2 m4 m1 Q6 z
      ·rcases splitGap53 h.q.hp (by decide) (179) with m0|m0
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 11 wax0 high.eq u2 u6 hg m0 Q6)
       ·exact _P fun z=>FQ.f17 _k41 6 wax0 m7 high.eq u2 m4 Q3 ie F0 F1 F7 wax1 Q9 Q1 wax2 m0 F8 m1 z
    ·exact _P fun z=>FQ.f17 _k41 7 wax0 high.eq G0 uv F0 F1 F9 F7 wax1 Q9 Q4 u1 u5 hg wax2 um Q6 z
   ·rcases h.mains60 high with ⟨m1,u1⟩|⟨m1,u1,u5,u7⟩|⟨m1,u1,u5,u7⟩|⟨m1,u1,u5,u7,k5⟩|⟨m1,u1,u5,u7,k5⟩
    ·rcases h.cash67 with m2|⟨m2,m9⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·rcases h.vCases with m4|⟨m4,u2,k1,u6,p0,n0⟩
      ·rcases splitGap53 h.modT (by decide) (174) with m0|m0
       ·exact _P fun z=>FQ.f17 _k41 8 wax0 m7 high.eq lm Q3 av F7 wax1 F3 Q9 F4 wax2 m9 m0 F8 m4 Q6 z
       ·exact _P fun z=>FQ.f17 _k41 9 wax0 m7 high.eq lm Q3 Q8 av F7 wax1 Q7 Q9 F4 wax2 m0 F8 high.w2 Q6 z
      ·exact False.elim (FQ.f1 _k0 0 m1 p0)
    ·rcases step53 p (1653) with m2|m2
     ·exact _P fun z=>FQ.f17 _k41 10 wax0 m7 high.eq Q8 u1 F7 wax1 Q7 Q9 F4 wax2 ut u5 u7 F8 m2 m1 z
     ·exact _P fun z=>FQ.f17 _k41 11 wax0 m7 high.eq m2 av F7 wax1 un Q9 Q1 F4 wax2 u5 u7 F8 high.w2 Q6 z
    ·rcases h.vCases with m2|⟨m2,m9,k3,u3,p4,p2⟩
     ·exact _P fun z=>FQ.f17 _k41 12 wax0 m7 high.eq lm F7 wax1 F3 Q9 u1 F4 wax2 ut u7 F8 m2 Q6 m1 z
     ·exact False.elim (FQ.f6 _k5 0 m2 m9 F1 u5 Q6 high.w2)
    ·exact _P fun z=>FQ.f17 _k41 13 wax0 m7 high.eq lm ie F7 wax1 Q7 Q9 F4 wax2 ut u1 u7 F8 Q6 m1 z
    ·exact _P fun z=>FQ.f17 _k41 13 wax0 m7 high.eq lm ie F7 wax1 Q7 Q9 F4 wax2 ut u1 u7 F8 Q6 m1 z
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f17 _k41 14 m7 high.eq lm Q3 ie av F0 F7 F3 Q9 Q1 F4 wax1 wax0 F8 high.w2 Q6 z
    ·exact _P fun z=>FQ.f17 _k41 15 m7 high.eq lm Q3 ie av F0 F7 F3 Q9 Q1 F4 wax1 ge8 F8 high.w2 Q6 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k41 16 m7 high.eq k0 lm av la F0 F1 F9 F7 Q4 Q1 F4 y ut high.w2 Q6 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k41 17 m7 high.eq lm av la F0 F1 F9 F7 Q4 Q1 F4 y k0 ut high.w2 Q6 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k41 18 high.eq lm av la F0 F1 F9 F7 Q4 Q1 F4 y ut m7 k0 high.w2 Q6 z
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

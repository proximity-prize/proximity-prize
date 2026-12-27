import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
namespace ProximityPrize.SubmissionBinaryLower
namespace _F622_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def DG:=m 4 (a (s v3 v4) v7)
def DH:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)
def DI:=a (a (a (s (s (m 2 v9) DH) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)
def DJ:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)
def DK:=m 2 (k 128)
def DL:=a (a (m 1834375331 (s v0 v1)) (m 1834375331 v1)) (m (-1723441011) v2)
def DM:=a (a (a (a (a (a (a (m 1802593089 (s v0 v1)) (m 1768905007 v1)) (m (-1743951436) v2)) (m 363839649 v3)) (m 1008932842 (s v4 v5))) (m (-1372765471) v6)) (m (-437178894) (s v7 v5))) (m 136399384 v8)
def DN:=a (a (a (a (a (a (a (m 1789390868 (s v0 v1)) (m 1849378115 v1)) (m (-1737634197) v2)) (m 376005476 v3)) (m 1059449653 (s v4 v5))) (m (-1435439129) v6)) (m (-280149330) (s v7 v5))) (m 40367016 v8)
def DO:=a (a (a (a (a (a (a (m 1785591692 (s v0 v1)) (m 1850645180 v1)) (m (-1738832886) v2)) (m 396746604 v3)) (m 1039694916 (s v4 v5))) (m (-1436425521) v6)) (m (-286540127) (s v7 v5))) (m 39194404 v8)
def DP:=a (a (a (a (a (a (a (m 1809478829 (s v0 v1)) (m 1842678572 v1)) (m (-1731296182) v2)) (m 395033048 v3)) (m 1035206584 (s v4 v5))) (m (-1430223632) v6)) (m (-285302699) (s v7 v5))) (m 39025186 v8)
def DQ:=a (a (a (a (a (a (a (m 1752136721 (s v0 v1)) (m 1785732728 v1)) (m (-1677375912) v2)) (m 390810479 v3)) (m 995062149 (s v4 v5))) (m 311086734 v6)) (m (-286522328) (s v7 v5))) (m 15000000020 v8)
def DR:=s (s (s DH (m 42 v0)) (k 16)) (m 15 v15)
def DS:=s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)
def DT:=a (a (a (a (a DL (m 397118013 v3)) (m 1026657666 (s v4 v5))) (m (-1423759679) v6)) (m (-273962957) (s v7 v5))) (m 25136404 v8)
def DU:=a (a (a (a (a DL (m 374817038 v3)) (m 1048958641 (s v4 v5))) (m (-1423759679) v6)) (m (-269648316) (s v7 v5))) (m 28788253 v8)
def DV:=m 3 (k 128)
def DW:=s v10 (m 2 v5)
def DX:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def DY:=m 4 (a (s v3 v4) v6)
def DZ:=s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)
def I0:=m (-2) (k 128)
def I1:=s v4 v6
def I2:=s (a DJ (m 15 v6)) (m 42 v0)
def I3:=m 4 (a (s v0 v1) v2)
def I4:=s (a (m 3 v6) v2) (m 2 v0)
def I5:=m (-3) (k 128)
def I6:=m 4 v11
def I7:=m (-12) (k 128)
def I8:=m 4 (k 128)
def I9:=a (s (m 4 v2) (m 3 v0)) v1
def Ia:=s v1 (m 2 v0)
def Ib:=s (a (m 3 v4) v1) (m 2 v0)
def Ic:=m 2 (a (k 42) z1)
def Id:=a z0 z1
def Ie:=m 6 (k 128)
def If:=a v4 v0
def Ig:=m (-6) (k 128)
def Ih:=m 2 v11
def Ii:=m 4 (a (s v3 v4) v5)
def Ij:=s (m 2 v3) v5
def Ik:=m 25902847 v9
def Il:=m 100 v11
def Im:=m 100 v12
def In:=s v2 v3
def Io:=s v0 v1
def Ip:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def cn:=T (a (a (a (a (a (a DQ (m 25213514 v9)) (m 188345043 v10)) (m 15000010000 v11)) (m 51389283 v12)) (m 11355087 v13)) (m 37565320 v14)) z0
def d:=L z0 v8
def j:=L z0 v6
def b:=L z0 v0
def c:=L z0 v1
def o:=L I9 (s (m 2 v3) v7)
def t:=L z0 v11
def g:=L z0 v9
def h:=L z0 v10
def co:=L (m 2 v5) If
def b5:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def B:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cF:=L z0 (a (a v3 v7) v0)
def e:=L z0 v12
def N:=L z0 v13
def fr:=L z0 v14
def A:=L (k 128) v11
def bt:=L (m 0 (k 128)) v14
def AO:=L DK I3
def gJ:=L v0 z0
def tH:=L (k 2) v0
def r:=L (n (k 128)) v12
def bc:=L (a v0 v2) z1
def b3:=L v15 (a (a (m 2 v4) v0) z1)
def b0:=L z0 v5
def M:=L (a v2 v5) z1
def eD:=L (s (m 5 DS) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def I:=E DG (k 128)
def b2:=L (m (-4) (k 128)) v13
def w:=L v10 z0
def J:=L I5 v14
def dr:=L v3 (s v15 (m 2 v7))
def f:=L z0 v2
def W:=L z0 v4
def i:=L (m 2 v5) v10
def dS:=L (s DR (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def d2:=L (s DR (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def cI:=L z0 v15
def dT:=L (a v4 (m 2 v7)) (m 2 v15)
def dU:=L (s DR (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def jO:=L I9 (s (m 2 v3) v6)
def zn:=L (s (m 2 v6) (m 2 v0)) v7
def zo:=L v6 If
def Dz:=E DY (k 128)
def zp:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def d0:=L (s DR (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def b9:=L v2 z0
def DA:=L v3 (k 35)
def cf:=L (s (a (s DH (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def DB:=L (a (k 35) z1) v3
def cO:=E v2 z1
def iH:=E v15 z1
def bb:=L v5 z0
def iI:=L (k 2) v4
def ds:=L (s DR (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def d1:=L (a (a DS v15) v6) v9
def f8:=L (a v2 (m 3 v5)) v15
def jP:=L (a (s DH (m 18 v10)) (m 10 v5)) v9
def DC:=E DY DK
def Ax:=E I3 DK
def bw:=E DG DK
def bF:=L (m (-8) (k 128)) v13
def V:=L Ig v14
def fV:=L (s (m 2 v7) (m 2 v0)) v15
def cP:=L v7 If
def qp:=L v7 z0
def DD:=L DV DY
def Ay:=L DV I3
def bz:=L DV DG
def bG:=L I7 v13
def bW:=L v5 (a v3 v0)
def em:=L (m 2 v2) (a v3 v0)
def gn:=L DG (n (k 128))
def eE:=L (m 3 DG) v13
def bS:=L I0 v14
def lN:=L DG I0
def lO:=L (a Ig (m 1 DG)) v14
def bs:=T (a (a (a (a (a (a (a (a DQ (m 10 v6)) (m 25213514 v9)) (m 188345043 v10)) (m (-533136835) v11)) (m 15000010000 v12)) (m 51389283 v13)) (m 11355087 v14)) (m 37565320 v15)) z0
def l:=L (n (k 128)) v13
def gN:=L (n v0) v3
def ba:=L (s v11 (k 128)) v8
def y:=L (a v0 v2) v6
def cv:=L (a I7 (m 3 DG)) v14
def bP:=L (s Ih v0) v4
def dt:=L (a Ig (m 1 DG)) v15
def lP:=L z0 DG
def U:=L Ig v15
def b1:=L z0 v16
def x:=L (a v2 (m 3 v5)) v16
def go:=L DG z0
def cp:=L (a Ih v16) (a v7 v4)
def bm:=L I7 v14
def DE:=L DK v0
def DF:=E v0 (k 128)
def bH:=L DK v11
def bv:=E v8 v11
def cD:=E v11 DV
def cE:=L Ih (m 3 v8)
def e6:=L I8 v11
def dP:=L I8 v8
def Az:=L I3 (k 128)
def dg:=L v11 v4
def da:=L (a (k 128) v6) v4
def jz:=L DK DG
def gE:=L (s (m 3 DG) (m 15 (k 128))) v14
def bg:=L (a (a DS v16) v6) v9
def e7:=L v7 v4
def z:=L v6 z1
def jA:=L (m 5 (k 128)) DG
def bf:=L (m (-4) (k 128)) v14
def bL:=L (m 7 (k 128)) DG
def b8:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def e8:=L (m (-5) (k 128)) v14
def bx:=L (m 4 (s (s (a v16 Ih) v7) v4)) v17
def jB:=L v17 (k 128)
def bA:=L (m (-4) (k 128)) v15
def bQ:=L DK v13
def bn:=L (m 0 (k 128)) v15
def eS:=L I8 v13
def dE:=L Ie v15
def fp:=L v16 (k 128)
def bO:=L (s I6 (m 2 If)) v16
def yV:=L (k 128) v0
def yW:=L (m 4 v0) v1
def AA:=L v1 (k 128)
def AB:=L v1 DK
def AC:=L v1 DV
def lD:=L I6 v13
def e9:=L DK v14
def jC:=L v17 DK
def fq:=L v16 DK
def bZ:=L (m 9 (k 128)) v14
def gg:=L v17 DV
def AD:=L v17 (s I6 (k 128))
def AE:=L v16 DV
def D:=E v11 (k 128)
def fU:=L v16 (s I6 (k 128))
def eA:=L (m 2 v2) v4
def cM:=L (s v17 (k 128)) v13
def bC:=L (a v6 v5) If
def gh:=L (a I0 (m 2 v17)) v15
def gi:=L (a I5 (m 3 v18)) v14
def jD:=L (m 4 (s (s (a v16 Ih) v7) v4)) v18
def gj:=L (s I6 (m 2 If)) v18
def h2:=L (a I0 (m 2 v18)) v15
def dp:=L (a I5 (m 3 v17)) v14
def qg:=L v18 (s I6 (k 128))
def jE:=L (s v16 (k 128)) v13
def gF:=L (a I0 (m 2 v16)) v15
def gk:=L (s I6 (m 2 If)) v17
def AF:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def tz:=L I6 v18
def lE:=L I6 v16
def qh:=L z0 v7
def jF:=L I9 Ij
def jG:=L (k 128) v6
def zT:=L (a v4 z1) v5
def jH:=E v5 (s (a (m 2 v6) v7) v4)
def AG:=E Ii (m 0 (k 128))
def AH:=E Ii (m 1 (k 128))
def jI:=L (a v4 z1) v7
def q:=E v7 (s (a Ih v16) v4)
def lF:=L (m (-9) (k 128)) v14
def AI:=E I3 DV
def qi:=E Ii DV
def AJ:=L v3 (k 69)
def ca:=L v5 z1
def tA:=L (k 128) v7
def AK:=L (a v5 v1) (a (a (s (s (a (s (m 2 v3) v6) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def tB:=E v6 (s (a (m 2 v7) v8) v4)
def zU:=E DY DV
def AL:=L (s v4 v5) (m 2 (k 57))
def cb:=E DG DV
def qj:=L (a (k 69) z1) v3
def gl:=L Id v0
def eT:=L (m 2 (a (k 57) z1)) I1
def dQ:=L (k 2) v10
def jJ:=L v16 z1
def hq:=L (k 2) v16
def AM:=L (a v4 z1) v6
def AN:=L (s (a (a (s (m 2 v4) v6) z1) v5) v8) (s (a (m 3 v5) v2) (m 2 v0))
def eB:=L (k 3) v16
def hr:=E DG I8
def bo:=L I0 v15
def cG:=E DG (m 5 (k 128))
def qk:=L v4 (k 89)
def h3:=L (a (k 89) z1) v4
def jK:=L v16 z0
def i0:=L Id v16
def lG:=L v3 (k 83)
def ql:=L (a (k 83) z1) v3
def eC:=E v16 z1
def b7:=L (a (m 3 (s v16 v0)) v6) (m 2 (s (m 3 v4) Ih))
def bk:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bp:=E DG Ie
def gG:=L (a (s DJ (m 18 v10)) (m 10 v5)) v9
def bl:=L I5 v15
def cc:=L (s (s (s I2 (k 31)) (m 15 v16)) (m 20 DX)) (m 2 v9)
def gH:=L I1 (m 2 (k 42))
def db:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def cd:=L Ic I1
def yX:=L v9 (k 399)
def yY:=L (a (k 399) z1) v9
def jL:=L v3 z1
def tC:=L (k 128) v4
def tD:=L (a (m 3 (s v5 v0)) v3) (m 2 (s (m 3 v2) (m 2 v4)))
def tE:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def lH:=L v1 z0
def AP:=L In (m 2 (k 42))
def gI:=L (k 2) I4
def dq:=L (s (s (s I2 (k 31)) (m 15 v16)) (m 20 I4)) (m 2 v9)
def tF:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def zV:=L Ip (s (a (m 3 v3) v1) (m 2 v0))
def yZ:=E v1 z1
def tG:=E v5 z1
def cQ:=L DX z0
def cR:=L (s (s (a DJ (m 35 v6)) (k 25)) (m 21 v0)) v9
def cW:=L (m (-8) (k 128)) v14
def dh:=L (m 5 v7) (a (a (s (a I6 (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cX:=L (m 8 (k 128)) DG
def bM:=E v11 DK
def gm:=T (a (a (a (a (a (a DM (m 24975330 v9)) (m 164492572 v10)) (m 10000 v11)) (m 228835 v12)) (m 40767809 v13)) (m 28639667 v14)) z0
def ce:=L v1 v0
def h4:=E (a (s v3 v4) v7) z0
def gK:=L I0 v13
def bu:=L (a (a v6 v0) v2) z1
def dc:=L v6 v4
def AQ:=L (a (s v2 (m 2 v1)) z1) v0
def AR:=L v0 (s v2 (m 2 v1))
def eU:=L v6 z0
def dR:=L v15 (m 2 v4)
def AS:=E v6 z0
def AT:=L (m 3 DG) v14
def bB:=T (a (a (a (a (a (a (a (a DM (m 1743981446 v6)) (m 24975330 v9)) (m 164492572 v10)) (m (-380967774) v11)) (m 10000 v12)) (m 228835 v13)) (m 40767809 v14)) (m 28639667 v15)) z0
def zW:=L (a I7 (m 3 DG)) v15
def jM:=L I7 v15
def AU:=L (s (m 3 DG) (m 15 (k 128))) v15
def iG:=L (n (k 128)) v14
def zX:=L (m (-5) (k 128)) v15
def zY:=L DK v15
def zZ:=L (k 128) v14
def z2:=L (m 9 (k 128)) v15
def AV:=L DV v14
def AW:=L (s v17 DK) v14
def AX:=L (a I5 (m 3 v17)) v15
def AY:=L (s v16 DK) v14
def AZ:=L (a I5 (m 3 v16)) v15
def B0:=L (m (-9) (k 128)) v15
def A0:=E DY I8
def B1:=L (s v4 v5) (m 2 (k 50))
def A1:=L (a v0 v2) v5
def B2:=L v4 (k 102)
def B3:=L (m 2 (a (k 50) z1)) (s v4 v5)
def cx:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def B4:=L (a (k 102) z1) v4
def B5:=L I1 (m 2 (k 51))
def A2:=L (m 2 (a (k 51) z1)) I1
def B6:=L v2 z1
def B7:=E v3 (s (a (m 2 v4) v5) v1)
def B8:=E (m 4 (a Io v3)) I8
def B9:=L (k 4) (s (m 2 v0) v3)
def Ba:=L (s v1 v2) (m 2 (k 51))
def Bb:=E DY (m 5 (k 128))
def Bc:=L Id v6
def f7:=L (m (-8) (k 128)) v15
def Bd:=L DW (m 4 (k 24))
def A3:=L (m 4 (a (k 24) z1)) DW
def A4:=L z0 v3
def Be:=E v4 (s (a (m 2 v7) v8) v1)
def A5:=E v7 (k 128)
def Bf:=L (m 7 (k 128)) (m 4 (a Io v4))
def Bg:=L (a (s (m 5 (a (a (s (m 8 v0) (m 4 v4)) v8) v3)) (m 18 v6)) (m 10 v2)) v5
def Bh:=L Ic (s v1 v3)
def Bi:=L v6 (k 96)
def Bj:=L v5 (k 398)
def Bk:=L v8 z1
def A6:=L v0 (a z1 Io)
def Bl:=L (a z1 z1) v0
def z3:=L Io (m 2 z0)
def z4:=L v10 (k 96)
def z5:=L v3 (k 138)
def z6:=E DG (m 7 (k 128))
def Bm:=L v9 (k 398)
def z7:=L (a (k 138) z1) v3
def Bn:=L (a (k 398) z1) v9
def Bo:=L (a (k 96) z1) v10
def Bp:=L (a (k 96) z1) v1
def Bq:=L Ia (m 4 (k 24))
def A7:=L (a v0 v1) v3
def Br:=L Ic In
def Bs:=L (k 3) v5
def Bt:=L v2 (k 86)
def jN:=L I1 (m 2 (k 43))
def tI:=L (a (k 86) z1) v4
def tJ:=L (m 2 (a (k 43) z1)) I1
def Bu:=L v9 (k 1039)
def Bv:=L (a (k 1039) z1) v9
def lI:=L DG (m 15 (k 128))
def lJ:=E DG (m 16 (k 128))
def lK:=L (m 17 (k 128)) DG
def bN:=T (a (a (a (a (a (a DN (m 26115201 v9)) (m 38066788 v10)) Il) (m 55429383 v12)) (m 29017543 v13)) (m 14766804 v14)) z0
def fs:=L z0 (a DI (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def ft:=L z0 (a DI (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def ea:=L z0 (a DI (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def fu:=L z0 (a (m 6 DI) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def gL:=L z0 (a (m 12 DI) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def cN:=L (s (a (a (s DH (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bd:=T (a (a (a (a (a (a (a (a DN (m 1552814539 v6)) (m 26115201 v9)) (m 38066788 v10)) (m (-571470244) v11)) Im) (m 55429383 v13)) (m 29017543 v14)) (m 14766804 v15)) z0
def hs:=L (a (s (m 5 DS) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def A8:=L I1 (m 2 (k 127))
def tK:=L (m 2 (a (k 127) z1)) I1
def A9:=L DG (m 128 (n (k 49)))
def Aa:=L (m 128 (a (n (k 49)) z1)) DG
def z8:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def h5:=E v3 (s v4 v7)
def tL:=L (s v18 (k 128)) v13
def Bw:=L (k 2) v1
def Bx:=L Ia (m 4 z0)
def lL:=L (m 4 Id) DW
def z9:=L v7 (k 141)
def za:=L (a (k 141) z1) v7
def bT:=L (s (a (a (s DJ (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def By:=L DW (m 4 (k 46))
def Bz:=L (m 4 (a (k 46) z1)) DW
def BA:=E v5 (s (a (m 2 v8) v9) v2)
def BB:=E v8 (k 128)
def BC:=E (m 4 (a (s v1 v2) v5)) Ie
def BD:=L (s (a (a (s (m 5 (a (a (s (m 8 v1) (m 4 v5)) v9) v4)) (m 4 v7)) (m 10 v3)) (m 48 v0)) (k 28)) v6
def BE:=L Ic (s v2 v4)
def BF:=L (s v7 (m 2 v3)) (m 4 (k 42))
def BG:=L v6 (k 146)
def BH:=L v9 z1
def BI:=L (a v0 v1) v5
def BJ:=L (a (m 3 (s v10 v0)) v5) (m 2 (s (m 3 v3) (m 2 v9)))
def BK:=E v6 (s (a (m 2 v9) v10) v3)
def BL:=L (m 5 v6) (a (a (s (a (m 4 v9) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def BM:=E v9 (k 128)
def BN:=E (m 4 (a In v6)) Ie
def BO:=L (s (a (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v10) v5)) (m 4 v8)) (m 10 v4)) (m 48 v0)) (k 28)) v7
def BP:=L (s v8 (m 2 v4)) (m 4 (k 42))
def BQ:=L v7 (k 146)
def BR:=L v2 (k 106)
def i1:=L DW (m 4 (k 42))
def zb:=L v9 (k 146)
def h6:=L (a (k 106) z1) v3
def lM:=L v3 (k 106)
def zc:=L DW (m 4 (k 44))
def BS:=L z1 v0
def BT:=L v1 (k 180)
def BU:=L (m 4 (a (k 44) z1)) Ia
def zd:=L (a (k 180) z1) v10
def tM:=L v4 z1
def Ab:=L (a v0 v1) z1
def ze:=E v5 (s (a (m 2 v7) v8) v3)
def BV:=E (m 4 (a In v5)) Ie
def BW:=L z0 (s (a Ij v4) v8)
def BX:=L (s DZ (m 20 (s (a (a Ij z1) v4) v8))) (m 2 v6)
def BY:=L (s v3 v4) (m 2 (k 42))
def BZ:=L v6 (k 373)
def eV:=L I4 DX
def qm:=L (a (k 373) z1) v9
def qn:=L DG (m 9 (k 128))
def qo:=E DG (m 10 (k 128))
def dd:=L (m 11 (k 128)) DG
def D0:=L Ip z0
def bR:=T (a (a (a (a (a (a DO (m 26133136 v9)) (m 38759511 v10)) Il) (m 55899316 v12)) (m 9947103 v13)) (m 41793723 v14)) z0
def bh:=T (a (a (a (a (a (a (a (a DO (m 1770546081 v6)) (m 26133136 v9)) (m 38759511 v10)) (m (-563877528) v11)) Im) (m 55899316 v13)) (m 9947103 v14)) (m 41793723 v15)) z0
def Ac:=L DW (m 4 (k 43))
def D1:=L v1 (k 174)
def D2:=L (m 4 (a (k 43) z1)) Ia
def D3:=L (a (k 174) z1) v1
def D4:=L Ia (m 4 (k 43))
def Ad:=L (m 4 (a (k 43) z1)) DW
def bU:=T (a (a (a (a (a (a DT Ik) (m 81593331 v10)) Il) (m 55141914 v12)) (m 8105292 v13)) (m 44174863 v14)) z0
def bj:=T (a (a (a (a (a (a (a (a DT (m 5000 v6)) Ik) (m 81593331 v10)) (m (-558558463) v11)) Im) (m 55141914 v13)) (m 8105292 v14)) (m 44174863 v15)) z0
def zf:=L Id v7
def Ae:=L z1 v5
def zg:=L v1 z1
def Af:=L (m 2 Id) I1
def zh:=L v4 (k 115)
def D5:=L v4 (k 114)
def Ag:=L (a (k 114) z1) v4
def D6:=L (s v7 v8) v7
def D7:=L (m 2 Id) (s v7 v8)
def D8:=L (a (k 115) z1) v0
def D9:=L Io (m 2 (k 57))
def Da:=L (k 128) v3
def Db:=E v2 (s (a (m 2 v3) v4) v1)
def Dc:=E v4 z1
def Dd:=L (k 4) (s (m 2 v0) v2)
def De:=L v1 (k 116)
def zi:=L (a (k 116) z1) v4
def Ah:=L I1 (m 2 (k 44))
def Ai:=L (m 2 (a (k 44) z1)) I1
def Aj:=L v9 (k 373)
def Df:=L v2 (k 85)
def Dg:=L (a (k 85) z1) v0
def Dh:=L Io (m 2 (k 42))
def Di:=E v4 DK
def Dj:=L In (m 2 (k 84))
def zj:=L (a (m 3 (s v6 v0)) v3) (m 2 (s (m 3 v2) (m 2 v5)))
def zk:=E v4 (s (a (m 2 v5) v6) v2)
def zl:=E v5 DK
def Dk:=L (m 11 (k 128)) (m 4 (a (s v1 v2) v4))
def Dl:=L z0 (s (a (s (m 2 v2) v4) v3) v6)
def Dm:=L v1 (k 181)
def Ak:=L (m 2 (a (k 84) z1)) I1
def gM:=L (a (k 181) z1) v3
def Al:=L v9 (k 194)
def tN:=L (a (k 194) z1) v9
def Dn:=L (a (m 3 (s v7 v0)) v4) (m 2 (s (m 3 v3) (m 2 v6)))
def Do:=E v5 (s (a (m 2 v6) v7) v3)
def Dp:=E v6 DK
def zm:=L (m 11 (k 128)) (m 4 (a In v5))
def Dq:=L (k 2) Ib
def Dr:=L v2 (k 181)
def Am:=E v7 DK
def An:=L (s (a (a Ij z1) v4) v8) Ib
def Ao:=L (s DZ (m 20 Ib)) (m 2 v6)
def Ap:=L (a (k 181) z1) v2
def Ds:=L v6 (k 192)
def Aq:=L v5 (k 341)
def Dt:=L (a (k 341) z1) v4
def Ar:=L (s (s (s I2 (k 21)) (m 15 v16)) (m 20 DX)) (m 2 v9)
def As:=L (s (s (s I2 (k 21)) (m 15 v16)) (m 20 I4)) (m 2 v9)
def Du:=L v2 (k 170)
def Dv:=L v6 (k 194)
def At:=L (a (k 170) z1) v4
def Au:=L v7 (k 341)
def Av:=L (a (k 192) z1) v9
def Aw:=L (a (k 341) z1) v7
def bJ:=T (a (a (a (a (a (a DU Ik) (m 94901139 v10)) Il) (m 54622078 v12)) (m 27456196 v13)) (m 16688521 v14)) z0
def be:=T (a (a (a (a (a (a (a (a DU (m 5000 v6)) Ik) (m 94901139 v10)) (m (-565719207) v11)) Im) (m 54622078 v13)) (m 27456196 v14)) (m 16688521 v15)) z0
def Dw:=L (s v16 v17) v16
def Dx:=L (m 2 Id) (s v16 v17)
def Dy:=L v4 (k 116)
def bV:=T (a (a (a (a (a (a DP (m 26020374 v9)) (m 38592290 v10)) Il) (m 55658002 v12)) (m 9904089 v13)) (m 41613407 v14)) z0
def bi:=T (a (a (a (a (a (a (a (a DP (m 1731304182 v6)) (m 26020374 v9)) (m 38592290 v10)) (m (-561443253) v11)) Im) (m 55658002 v13)) (m 9904089 v14)) (m 41613407 v15)) z0
def b4:Int:=200
def b6:Int:=600
def bq:Int:=400
def br:Int:=300
def bD:Int:=100
def bE:Int:=1200
def bI:Int:=25902847
def bK:Int:=155417082
def bX:Int:=109244156
def bY:Int:=51805694
def cg:Int:=33377042
def ch:Int:=54912392
def ci:Int:=80734032
def cj:Int:=110858766
def ck:Int:=57576506
def cl:Int:=29533608
def cm:Int:=58035086
def cq:Int:=60000000080
def cr:Int:=150261280
def cs:Int:=205557132
def ct:Int:=45420348
def cu:Int:=60000040000
def cw:Int:=26115201
def cy:Int:=100545616
def cz:Int:=119974494
def cA:Int:=176699452
def cB:Int:=220567656
def cC:Int:=32421168
def cH:Int:=3000
def cJ:Int:=100131126
def cK:Int:=134384028
def cL:Int:=530098356
def cS:Int:=164737176
def cT:Int:=327732468
def cU:Int:=661702968
def cV:Int:=97263504
def cY:Int:=1191354039
def cZ:Int:=450783840
def d3:Int:=136261044
def d4:Int:=174105258
def d5:Int:=180000120000
def d6:Int:=332576298
def d7:Int:=6000
def d8:Int:=616671396
def d9:Int:=88600824
def de:Int:=26020374
def df:Int:=301636848
def di:Int:=116278533
def dj:Int:=1554170820
def dk:Int:=249680442
def dl:Int:=50427028
def dm:Int:=78050372
def dn:Int:=78399408
def du:Int:=111316004
def dv:Int:=1288930708
def dw:Int:=1558600646
def dx:Int:=19808178
def dy:Int:=333948012
def dz:Int:=59424534
def dA:Int:=68130522
def dB:Int:=78061122
def dC:Int:=83226814
def dD:Int:=8542528074
def dF:Int:=156691206
def dG:Int:=180000000240
def dH:Int:=225391920
def dI:Int:=26133136
def dJ:Int:=308335698
def dK:Int:=545597536
def dL:Int:=66399486
def dM:Int:=753154789
def dN:Int:=90000000120
def dO:Int:=90000060000
def dV:Int:=103611388
def dW:Int:=114558668
def dX:Int:=151281084
def dY:Int:=163071236
def dZ:Int:=172729518
def e0:Int:=38759511
def e1:Int:=40000
def e2:Int:=569406834
def e3:Int:=589508047
def e4:Int:=749903885
def e5:Int:=915340
def eb:Int:=250762338
def ec:Int:=2834159284
def ed:Int:=335395896
def ee:Int:=39025186
def ef:Int:=39194404
def eg:Int:=55658002
def eh:Int:=55899316
def ei:Int:=59682618
def ej:Int:=753380172
def ek:Int:=76133576
def el:Int:=779310325
def en:Int:=1505389418
def eo:Int:=261331360
def ep:Int:=265049178
def er:Int:=2684323880
def es:Int:=330851484
def et:Int:=41613407
def eu:Int:=41793723
def ev:Int:=48631752
def ew:Int:=489559986
def ey:Int:=9904089
def ez:Int:=9947103
def eF:=-449154748
def eG:Int:=100854056
def eH:Int:=1124451114
def eI:Int:=125381169
def eJ:Int:=150818424
def eK:Int:=167697948
def eL:Int:=242202096
def eM:Int:=2650491780
def eN:Int:=29841309
def eO:Int:=302562168
def eP:Int:=38592290
def eQ:Int:=486317520
def eR:Int:=65053488
def eW:Int:=117583212
def eX:Int:=1179016094
def eY:Int:=199198458
def eZ:Int:=234151116
def f0:Int:=2982396329
def f1:Int:=3308514840
def f2:Int:=33199743
def f3:Int:=4895599860
def f4:Int:=7499038850
def f5:Int:=7531547890
def f6:Int:=780611220
def f9:=-446436989
def fa:Int:=115776870
def fb:Int:=1172431437
def fc:Int:=124840221
def fd:Int:=134752328
def fe:Int:=1374007479
def ff:Int:=166974006
def fg:Int:=189802278
def fh:Int:=235166424
def fi:Int:=29712267
def fj:Int:=49950660
def fk:Int:=513992606
def fl:Int:=78345603
def fm:Int:=83587446
def fo:Int:=85425280740
def fv:Int:=10081245562
def fw:Int:=10124958698
def fx:Int:=111798632
def fy:Int:=1157768700
def fz:Int:=1162785330
def fA:Int:=117075558
def fB:Int:=1248402210
def fC:Int:=1253811690
def fD:Int:=130106976
def fE:Int:=150807901
def fF:Int:=166288149
def fG:Int:=1866520464
def fH:Int:=19894206
def fI:Int:=2259464367
def fJ:Int:=297122670
def fK:Int:=298413090
def fL:Int:=2994055775
def fM:Int:=44300412
def fN:Int:=6240039334
def fO:Int:=675635767
def fP:Int:=77708541
def fQ:Int:=78388808
def fR:Int:=783994080
def fS:Int:=87052629
def fT:Int:=99901320
def fW:Int:=116070172
def fX:Int:=1465023701
def fY:Int:=1471375549
def fZ:Int:=1669740060
def g0:Int:=1676979480
def g1:Int:=2018157915
def g2:Int:=2026907301
def g3:Int:=221717532
def g4:Int:=2249711655
def g5:Int:=310834164
def g6:Int:=3537048282
def g7:Int:=390320928
def g8:Int:=4516168254
def g9:Int:=59067216
def ga:Int:=6213962486
def gb:Int:=657970288
def gc:Int:=704252460
def gd:Int:=8947188987
def gf:Int:=979119972
def gp:=-457720264
def gq:=-915174953
def gr:Int:=1000
def gs:Int:=1130070258
def gu:Int:=1417079642
def gv:Int:=1423517085
def gw:Int:=1508184240
def gx:Int:=182234177
def gy:Int:=228400728
def gz:Int:=2287015792
def gA:Int:=239948988
def gB:Int:=2929165097
def gC:Int:=3733040928
def gD:Int:=518056940
def gO:Int:=121101048
def gP:Int:=13066568
def gQ:Int:=15053894180
def gR:Int:=156122244
def gS:Int:=161468064
def gT:Int:=2337930975
def gU:Int:=25138279788
def gV:Int:=260203740
def gW:Int:=388542705
def gX:Int:=6204723099
def gY:Int:=672719305
def gZ:Int:=779300323
def h0:Int:=87786175
def h1:Int:=88166825
def h7:=-895080759
def h8:Int:=10023616800
def h9:Int:=1036113880
def ha:Int:=11435078960
def hb:Int:=12200552672
def hc:Int:=13010187
def hd:Int:=1303415085
def he:Int:=15412642242
def hf:Int:=1558620650
def hg:Int:=20096086984
def hh:Int:=2400
def hi:Int:=261152010
def hj:Int:=2709331228
def hk:Int:=326373324
def hl:Int:=34647680496
def hm:Int:=403152084
def hn:Int:=501524676
def ho:Int:=52230402
def hp:Int:=9032416500
def ht:Int:=1040563710
def hu:Int:=11244511140
def hv:Int:=1170755580
def hw:Int:=1172523152
def hx:Int:=1175832120
def hy:Int:=11913540390
def hz:Int:=119365236
def hA:Int:=120000
def hB:Int:=16294008048
def hC:Int:=1768524141
def hD:Int:=1974664956
def hE:Int:=2034266284
def hF:Int:=222632008
def hG:Int:=2260140516
def hH:Int:=250327815
def hI:Int:=259028470
def hJ:Int:=2746020
def hK:Int:=2802952270
def hL:Int:=343676004
def hM:Int:=40367016
def hN:Int:=411842940
def hO:Int:=489213708
def hP:Int:=522506770
def hQ:Int:=592549572
def hR:Int:=656154806
def hS:Int:=668469640
def hT:Int:=670791792
def hU:Int:=692148801
def hV:Int:=703166747
def hW:Int:=7074096564
def hX:Int:=819331170
def hY:Int:=840885681
def hZ:Int:=86364759
def i2:Int:=11716660388
def i3:Int:=132798972
def i4:Int:=14766804
def i5:Int:=156100744
def i6:Int:=156777616
def i7:Int:=1636792608
def i8:Int:=163866234
def i9:Int:=166453628
def ia:Int:=177201648
def ib:Int:=200262252
def ic:Int:=223597264
def ie:Int:=2337900969
def ig:Int:=284703417
def ih:Int:=29017543
def ii:Int:=3117201292
def ij:Int:=32000
def ik:Int:=329474352
def il:Int:=390251860
def im:Int:=39616356
def io:Int:=4251238926
def ip:Int:=4971998306
def iq:Int:=50065563
def ir:Int:=5184923234
def it:Int:=55429383
def iu:Int:=595119906
def iv:Int:=59987247
def iw:Int:=64000
def ix:Int:=655464936
def iy:Int:=680335747
def iz:Int:=683286731
def iA:Int:=780641856
def iB:Int:=790280370
def iC:Int:=82239797
def iD:Int:=82368588
def iE:Int:=8379426596
def iF:Int:=938551076
def iJ:=-459704662
def iK:Int:=1001311260
def iL:Int:=1143507896
def iM:Int:=12663452274
def iN:Int:=1498519800
def iO:Int:=156798816
def iP:Int:=1647371760
def iQ:Int:=167174892
def iR:Int:=1696797657
def iS:Int:=170172713
def iT:Int:=1727295180
def iU:Int:=1796433465
def iV:Int:=20000
def iW:Int:=231553740
def iX:Int:=232557066
def iY:Int:=2356917652
def iZ:Int:=260213952
def j0:Int:=272798768
def j1:Int:=2779072552
def j2:Int:=313382412
def j3:Int:=3368978277
def j4:Int:=3383585223
def j5:Int:=3446882022
def j6:Int:=345459036
def j7:Int:=348210516
def j8:Int:=352126230
def j9:Int:=359923482
def ja:Int:=38066788
def jb:Int:=384819236
def jc:Int:=386177652
def jd:Int:=39788412
def je:Int:=404256984
def jf:Int:=4395071103
def jg:Int:=4414126647
def jh:Int:=448854007
def ji:Int:=456801456
def jj:Int:=457670
def jk:Int:=458992810
def jl:Int:=470332848
def jm:Int:=484404192
def jn:Int:=499506600
def jo:Int:=514814970
def jp:Int:=545917247
def jq:Int:=562225557
def jr:Int:=57279334
def js:Int:=5860094804
def jt:Int:=5885502196
def ju:Int:=6612369699
def jv:Int:=690957747
def jw:Int:=70459407
def jx:Int:=81535618
def jy:Int:=8787495291
def jQ:=-229852331
def jR:=-863346249
def jS:Int:=1002361680
def jT:Int:=1036296626
def jU:Int:=104532544
def jV:Int:=11139962432
def jW:Int:=1121435972
def jX:Int:=1174667204
def jY:Int:=12718369506
def jZ:Int:=13659444564
def l0:Int:=13730100
def l1:Int:=14669974146
def l2:Int:=164479594
def l3:Int:=1718380020
def l4:Int:=179961741
def l5:Int:=18760285684
def l6:Int:=1991098410
def l7:Int:=2109500241
def l8:Int:=22272958500
def l9:Int:=24975330
def la:Int:=2512420516
def lb:Int:=29899108116
def lc:Int:=3010778836
def ld:Int:=3112483312
def lf:Int:=323024130
def lg:Int:=3277324680
def lh:Int:=3668750662
def li:Int:=3892926164
def lj:Int:=391944040
def lk:Int:=416134070
def ll:Int:=4675861950
def lm:Int:=4951693044
def ln:Int:=522315774
def lo:Int:=5354845128
def lp:Int:=556580020
def lq:Int:=5964792658
def lr:Int:=600000
def ls:Int:=6170561520
def lu:Int:=663699470
def lv:Int:=665152596
def lw:Int:=7548841161
def lx:Int:=783760155
def ly:Int:=8695164136
def lz:Int:=923167476
def lA:Int:=94901139
def lB:Int:=9869554320
def lC:Int:=99040890
def lQ:=-10065121548
def lR:=-242202096
def lS:Int:=101743832
def lT:Int:=10875672116
def lU:Int:=110283828
def lV:Int:=11211809080
def lW:Int:=1128016428
def lX:Int:=1256210258
def lY:Int:=126656896
def lZ:Int:=1300134332
def o0:Int:=1360671494
def o1:Int:=136399384
def o2:Int:=1366573462
def o3:Int:=1373160792
def o4:Int:=1379113986
def o5:Int:=1487939910
def o6:Int:=1515557282
def o7:Int:=158145226
def o8:Int:=16210584
def o9:Int:=1647874952
def oa:Int:=17085056148
def ob:Int:=17580284412
def oc:Int:=17656506588
def od:Int:=18317271234
def oe:Int:=18396687336
def og:Int:=184293184
def oh:Int:=1881078974
def oi:Int:=191658188
def oj:Int:=1946463082
def ol:Int:=195160464
def om:Int:=1958800580
def oo:Int:=2073123766
def op:Int:=21356320185
def oq:Int:=228835
def os:Int:=235036809
def ot:Int:=2446068540
def ou:Int:=2509931922
def ov:Int:=2635756152
def ow:Int:=265802472
def ox:Int:=2709439408
def oy:Int:=2727987680
def oz:Int:=276853912
def oA:Int:=2847509358
def oB:Int:=2863828856
def oC:Int:=28639667
def oD:Int:=2869855404
def oE:Int:=2869900048
def oF:Int:=3085280760
def oG:Int:=3206549442
def oH:Int:=32744603
def oI:Int:=34579145
def oJ:Int:=3487566882
def oK:Int:=35149981164
def oL:Int:=3592866930
def oM:Int:=363839649
def oN:Int:=36786454548
def oO:Int:=388510705
def oP:Int:=3896551625
def oQ:Int:=391696015
def oR:Int:=393987071
def oS:Int:=40767809
def oT:Int:=4110760044
def oU:Int:=4175765045
def oV:Int:=41854454
def oW:Int:=4193869612
def oX:Int:=4472314274
def oY:Int:=455830052
def oZ:Int:=460984138
def q0:Int:=502728080
def q1:Int:=5050637362
def q2:Int:=509061284
def q3:Int:=52266272
def q4:Int:=5437836058
def q5:Int:=6533284
def q6:Int:=65773033
def q7:Int:=6727085448
def q8:Int:=684133353
def q9:Int:=7089618522
def qa:Int:=736083187
def qb:Int:=81593331
def qc:Int:=8183963040
def qd:Int:=838760129
def qe:Int:=88349726
def qf:Int:=8901460668
def qq:=-1197622310
def qr:=-1379113986
def qs:=-172729518
def qt:=-2242361816
def qu:=-228860132
def qv:=-234151116
def qw:=-2745524859
def qx:=-5860094804
def qy:=-5885502196
def qz:=-898309496
def qA:Int:=10078802100
def qB:Int:=1079770446
def qC:Int:=1091834494
def qD:Int:=109824784
def qE:Int:=1122992759
def qF:Int:=11269596000
def qG:Int:=1127861741
def qH:Int:=11287860272
def qI:Int:=11333799
def qJ:Int:=114200364
def qK:Int:=11455315424
def qL:Int:=115153012
def qM:Int:=1244346976
def qN:Int:=12510887616
def qO:Int:=13224739398
def qP:Int:=1339310967
def qQ:Int:=13574381256
def qR:Int:=1408504920
def qS:Int:=14269654920
def qT:Int:=14338702684
def qU:Int:=1472166374
def qV:Int:=149851980
def qW:Int:=15416784900
def qX:Int:=15586206500
def qY:Int:=1559869952
def qZ:Int:=1641216436
def r0:Int:=164492572
def r1:Int:=16598504
def r2:Int:=1721264094
def r3:Int:=173469160
def r4:Int:=17410134
def r5:Int:=1756894390
def r6:Int:=1760870930
def r7:Int:=1823538974
def r8:Int:=19488026814
def r9:Int:=19572519456
def ra:Int:=201576042
def rb:Int:=20202549448
def rc:Int:=205074347
def rd:Int:=2068241033
def re:Int:=2072593252
def rf:Int:=209065088
def rg:Int:=218488312
def rh:Int:=22018057
def ri:Int:=2236157137
def rj:Int:=2256032856
def rk:Int:=2345046304
def rl:Int:=244779993
def rm:Int:=2528383823
def rn:Int:=2745524859
def ro:Int:=2763830988
def rp:Int:=2815653228
def rq:Int:=2822542156
def rr:Int:=2843101528
def rs:Int:=28550091
def rt:Int:=2879221672
def ru:Int:=2901811916
def rv:Int:=296463485
def rw:Int:=2975879820
def rx:Int:=299703960
def ry:Int:=328985144
def rz:Int:=3289851440
def rA:Int:=33688082
def rB:Int:=3406526100
def rC:Int:=348202680
def rD:Int:=3529891960
def rE:Int:=3544809261
def rF:Int:=35605842672
def rG:Int:=3669227264
def rH:Int:=3714615466
def rI:Int:=374817038
def rJ:Int:=38294638788
def rK:Int:=385922900
def rL:Int:=4036315830
def rM:Int:=4053814602
def rN:Int:=4068532568
def rO:Int:=417937230
def rP:Int:=431823795
def rQ:Int:=4336729
def rR:Int:=446436989
def rS:Int:=4500000006000
def rT:Int:=4500003000000
def rU:Int:=4576700
def rV:Int:=4851233900
def rW:Int:=485537608
def rX:Int:=503212773600
def rY:Int:=504270280
def rZ:Int:=50871916
def t0:Int:=5112771992
def t1:Int:=5418878816
def t2:Int:=5558145104
def t3:Int:=558993160
def t4:Int:=5694068340
def t5:Int:=572793340
def t6:Int:=57888435
def t7:Int:=63328448
def t8:Int:=6413098884
def t9:Int:=66754084
def ta:Int:=6709503648
def tb:Int:=692250108
def tc:Int:=6999390878
def td:Int:=7337501324
def te:Int:=7542537908
def tf:Int:=757778641
def tg:Int:=787974142
def th:Int:=8021402496
def ti:Int:=815356180
def tj:Int:=836116547
def tk:Int:=8535270074
def tl:Int:=8705067
def tm:Int:=8710249
def tn:Int:=895080759
def tp:Int:=897708014
def tq:Int:=9032336508
def tr:Int:=903241650
def ts:Int:=908775286
def tt:Int:=912888866
def tu:Int:=915174953
def tv:Int:=983646858
def tw:Int:=99471030
def tx:Int:=99599229
def ty:Int:=997728894
def tO:=-17580284412
def tP:=-17656506588
def tQ:=-35149981164
def tR:=-3592866930
def tS:=-57576506
def tT:=-8947188987
def tU:Int:=10065121548
def tV:Int:=102778566
def tW:Int:=104081496
def tX:Int:=1068024724
def tY:Int:=1073861908
def tZ:Int:=10915189470
def w0:Int:=10966833792
def w1:Int:=1102838280
def w2:Int:=111840792635
def w3:Int:=1124078347
def w4:Int:=11326895040
def w5:Int:=1138813668
def w6:Int:=1142940488
def w7:Int:=1172283158
def w8:Int:=11790160940
def w9:Int:=12204371851
def wa:Int:=1252304132
def wb:Int:=1310929872
def wc:Int:=1323405936
def wd:Int:=1347464244
def wf:Int:=1360623494
def wg:Int:=1366525465
def wh:Int:=14216310388
def wi:Int:=1433231893
def wj:Int:=143941265
def wk:Int:=14471393412
def wl:Int:=1456612824
def wm:Int:=1480990054
def wn:Int:=15170302938
def wo:Int:=1523871096
def wp:Int:=15356671433
def wq:Int:=154369160
def wr:Int:=1569303908
def ws:Int:=162105840
def wt:Int:=16387549992
def wu:Int:=16447291074
def wv:Int:=1650564348
def ww:Int:=1723441011
def wx:Int:=1778459564
def wy:Int:=1784948376
def wz:Int:=1802537818
def wA:Int:=1860788024
def wB:Int:=1868794752
def wC:Int:=187056529116
def wD:Int:=19113662062
def wE:Int:=1914817466
def wF:Int:=195982521
def wG:Int:=197319099
def wH:Int:=20148575498
def wI:Int:=2069504046
def wJ:Int:=2077122438
def wK:Int:=208162992
def wL:Int:=2095765642
def wM:Int:=2118655544
def wN:Int:=230319249
def wO:Int:=23359820224
def wP:Int:=234750820
def wQ:Int:=2352176292
def wR:Int:=23740690126
def wS:Int:=24794932844
def wT:Int:=2569897318
def wU:Int:=257254694
def wV:Int:=2582206712
def wW:Int:=25912995048
def wX:Int:=2593410808
def wY:Int:=259570588
def wZ:Int:=2625024046
def x0:Int:=268271872
def x1:Int:=2685242277
def x2:Int:=2738518744
def x3:Int:=2769502428
def x4:Int:=281212562490
def x5:Int:=2911375430
def x6:Int:=2921893934
def x7:Int:=2922254432
def x8:Int:=2934561622
def x9:Int:=2938200870
def xa:Int:=2947540235
def xb:Int:=2950940574
def xc:Int:=299565584
def xd:Int:=30000000040
def xe:Int:=30000020000
def xf:Int:=301080550
def xg:Int:=3108889878
def xh:Int:=312201488
def xi:Int:=313555232
def xj:Int:=3204074172
def xk:Int:=322936128
def xl:Int:=332907256
def xm:Int:=334349784
def xn:Int:=3351350778
def xo:Int:=3394315242
def xp:Int:=3430523688
def xq:Int:=3528264438
def xr:Int:=3569729931
def xs:Int:=3655453116
def xt:Int:=3720437760
def xu:Int:=3734920466
def xv:Int:=37634359476
def xw:Int:=3818000564
def xx:Int:=387595110
def xy:Int:=3999114492
def xz:Int:=400524504
def xA:Int:=4150160048
def xB:Int:=4221150758
def xC:Int:=4239456502
def xD:Int:=429984712
def xE:Int:=4309276563
def xF:Int:=434471695
def xG:Int:=436976624
def xH:Int:=443435064
def xI:Int:=445264016
def xJ:Int:=447194528
def xK:Int:=449154748
def xL:Int:=454387643
def xM:Int:=4553148188
def xN:Int:=456444433
def xO:Int:=475665638
def xP:Int:=4802972908
def xQ:Int:=483215944
def xR:Int:=48498100012
def xS:Int:=4889991382
def xT:Int:=4890611708
def xU:Int:=4904121688
def xV:Int:=491823429
def xW:Int:=5011470512
def xX:Int:=5033332172
def xY:Int:=5180761400
def xZ:Int:=522662720
def y0:Int:=5287683544
def y1:Int:=5486196640
def y2:Int:=579056700
def y3:Int:=5792665520
def y4:Int:=5923994868
def y5:Int:=5925495720
def y6:Int:=5928593692
def y7:Int:=5951199060
def y8:Int:=5999648752
def y9:Int:=6105757078
def ya:Int:=6132229112
def yb:Int:=6181713214
def yc:Int:=6204453352
def yd:Int:=62065460516
def ye:Int:=6212762486
def yf:Int:=6257574974
def yg:Int:=6328500723
def yh:Int:=6333213102
def yi:Int:=658948704
def yj:Int:=6737956554
def yk:Int:=6767170446
def yl:Int:=6893764044
def ym:Int:=690918072
def yn:Int:=6921488010
def yo:Int:=6975805744
def yp:Int:=7013702907
def yq:Int:=705465459
def yr:Int:=7253646806
def ys:Int:=726606288
def yt:Int:=7285094696
def yu:Int:=742431950
def yv:Int:=7424319500
def yw:Int:=749034470
def yx:Int:=7513824792
def yy:Int:=752694709
def yz:Int:=777021410
def yA:Int:=777085410
def yB:Int:=7775789206
def yC:Int:=7902803700
def yD:Int:=8012988070
def yE:Int:=805399564
def yF:Int:=820608218
def yG:Int:=8246612064
def yH:Int:=8365309610
def yI:Int:=836643974
def yJ:Int:=8547401636
def yK:Int:=883497260
def yL:Int:=8893904550
def yM:Int:=8936819432
def yN:Int:=901089858
def yO:Int:=911769487
def yP:Int:=933272396
def yQ:Int:=9351723900
def yR:Int:=955672232
def yS:Int:=956618468
def yT:Int:=979400290
def yU:Int:=9840413664
def zq:=-1170755580
def zr:=-11716660388
def zs:=-1175832120
def zt:=-1257087437
def zu:=-1341248926
def zv:=-1412032969
def zw:=-1498471368
def zx:=-1508184240
def zy:=-162210420
def zz:=-187408519
def zA:=-222365347
def zB:=-235166424
def zC:=-2678621934
def zD:=-2862890629
def zE:=-301636848
def zF:=-390810479
def zG:=-397118013
def zH:=-431823795
def zI:=-455967180
def zJ:=-5357243868
def zK:=-66340330795
def zL:=-915887780
def zM:=-927354223
def zN:=-951333491
def zO:Int:=105017760522
def zP:Int:=105863904620
def zQ:Int:=196025976380
def zR:Int:=630000420000
def zS:Int:=699346529280
@[reducible] def c0:List FQ.C:=[p [gJ,tH] [1,1],p [DE,DF] [1,1],p [tH,gJ] [1,1]]
@[reducible] def c1:List FQ.C:=[p [yV,yW,AA] [4,1,1],p [yV,yW,AB] [4,1,1],p [yV,yW,AC] [4,1,1],p [A6,Bl,z3] [1,1,1],p [gJ,Bp,Bq] [2,1,1],p [gJ,Bw,Bx] [2,1,1],p [BS,BT,BU] [2,1,1],p [b,D1,D2] [2,1,1],p [gJ,D3,D4] [2,1,1],p [zg,tH,z3] [1,1,1],p [zg,D8,D9] [1,1,1],p [zg,Dg,Dh] [1,1,1],p [A6,tH,z3] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [AO,Az] [1,1],p [Ax,Ay] [1,1],p [Ay,Ax] [1,1]]
@[reducible] def c3:List FQ.C:=[p [AQ,AR] [1,1]]
@[reducible] def c4:List FQ.C:=[p [Da,Db,AI,Dc,Dd,De] [12,-6,1,-6,2,10]]
@[reducible] def c5:List FQ.C:=[p [jL,b0,tC,tD,tE,lH,AP] [19,6,8,2,3,3,12],p [jL,b,tF,zV,yZ,tG] [2,1,1,1,-3,1],p [B6,tC,B7,B8,tG,B9,Ba] [10,12,-6,1,-6,2,10],p [c,tC,A7,tD,Br,Bs,Bt] [3,4,3,1,2,3,8],p [jL,b,tF,yZ,tG,zV] [2,1,1,-3,1,1],p [A7,tF,yZ,tG,D0] [1,1,-5,1,1],p [jL,b0,tC,tD,tE,lH,Df] [7,6,8,2,3,3,12],p [jL,c,Ab,b0,tD,Di,Dj] [5,3,3,3,1,-4,6]]
@[reducible] def c6:List FQ.C:=[p [f,c,jO,A1,Bb,h3,lG,bb] [28,4,4,12,-1,4,12,12],p [j,zj,zk,zl,Dk,Dl,Dm,gJ] [4,8,28,24,9,8,36,24],p [jL,zj,zk,zl,lH,tE,Dt,z] [7,2,12,16,3,3,12,6],p [jL,j,zj,zk,tF,zl,tE,Du] [29,24,7,-3,3,-34,12,51]]
@[reducible] def c7:List FQ.C:=[p [b0,f,bc,c,jO,zn,zo,Dz,zp] [1,51,43,2,2,1,4,-1,1],p [b0,f,bc,c,jO,zn,zo,DC,zp] [1,51,43,2,2,1,4,-1,1],p [b0,f,bc,c,jO,zn,zo,DD,zp] [1,51,43,2,2,1,4,1,1],p [f,bc,qh,c,jF,jG,zT,jH,AG] [14,6,1,2,2,2,5,-1,1],p [f,bc,qh,c,jF,jG,zT,jH,AH] [14,6,1,2,2,2,5,-1,1],p [f,bc,qh,c,jF,jG,jH,qi,AJ] [56,24,4,8,8,8,-4,-1,20],p [f,qh,c,jF,jG,jH,qi,zh,gJ] [8,6,2,2,12,-6,1,10,6],p [f,bc,qh,c,jF,jG,jH,qi,D5] [14,6,6,2,2,12,-6,1,10],p [f,bc,c,jF,jG,jH,qi,zh,zf] [14,6,2,2,12,-6,1,10,6],p [tM,Dn,Do,Dp,zm,lH,Dq,Dr] [14,4,12,8,3,6,6,12]]
@[reducible] def c8:List FQ.C:=[p [ca,f,d,c,tA,AK,tB,zU,AL,gJ] [8,8,4,4,12,2,-6,1,10,8],p [ca,f,bc,c,jO,tA,AM,tB,zU,AN] [4,8,2,2,2,4,2,-2,1,2],p [ca,f,bc,d,c,jO,tA,tB,A0,B1] [10,14,6,6,2,2,12,-6,1,10],p [f,d,c,jO,tA,A1,tB,A0,B2,B3] [14,6,2,2,12,6,-6,1,16,6],p [A4,f,Be,A5,Bf,Bg,Bh,Bi,Bj,Bk] [105,10,60,120,10,1,bD,18,1,55],p [tM,c,Ab,ze,A5,BV,BW,BX,BY,BZ] [20,42,42,25,50,-10,15,1,5,2],p [f,bc,c,jF,D6,jG,jH,qi,zh,D7] [14,6,2,2,6,12,-6,1,10,6],p [tM,ze,Am,zm,lH,An,Ao,Ap,Ds,Aq] [168,-44,-88,9,84,4,4,124,8,164],p [tM,ze,Am,zm,lH,An,Ao,Ap,Aq,Dv] [168,-44,-88,9,84,4,4,124,164,8]]
@[reducible] def c9:List FQ.C:=[p [W,b,A4,BA,BB,BC,BD,BE,BF,BG,BH] [105,48,2,60,120,-10,1,bD,4,1,55]]
@[reducible] def c10:List FQ.C:=[p [c,W,BI,BJ,BK,BL,BM,BN,BO,BP,BQ,BR] [292,16,292,92,316,80,584,-139,8,32,8,236]]
@[reducible] def c11:List FQ.C:=[p [cn,d,j,b,c,o,t,g,h,co,b5,B,cF,e,N,fr] [2,xd,2250828622,1055238484,91552393,24360379,xe,dl,376690086,361469144,347070677,1281584477,732900200,tV,22710174,75130640],p [cn,d,j,b,c,o,g,h,co,b5,B,cF,e,N,A,bt] [2,xd,2250828622,1055238484,91552393,24360379,dl,376690086,361469144,347070677,1281584477,732900200,tV,22710174,xe,75130640],p [cn,d,r,j,f,bc,W,c,i,eD,B,I,b2,w,A,bt] [12,dG,d8,17912277852,17015938216,8785975072,2451234492,hm,4856363262,eG,14179237044,-2180971997,d3,5016720090,d5,cZ],p [cn,d,r,j,b,c,t,g,i,M,bW,em,cF,gn,eE,bS] [4,cq,cs,1244346936,1465056372,cK,cu,eG,ej,1315213024,12185916,2697145312,ec,858801105,ct,cr],p [cn,d,r,j,b,c,g,i,M,bW,em,cF,gn,eE,A,bt] [4,cq,cs,1244346936,1465056372,cK,eG,ej,1315213024,12185916,2697145312,ec,858801105,ct,cu,cr],p [cn,d,r,j,b,c,t,g,i,M,bW,em,cF,eE,lN,lO] [4,cq,cs,1244346936,1465056372,cK,cu,eG,ej,1315213024,12185916,2697145312,ec,ct,708539825,cr],p [gm,d,b,ce,t,g,h,b0,bC,b5,B,cF,h4,e,N,fr] [1,o1,467089691,rA,10000,l9,r0,70950155,500789753,70957175,801018543,7020,-363832629,oq,oS,oC],p [gm,d,r,gK,z,b,ce,t,g,i,bW,bu,em,cF,gn,AT] [2,j0,jj,jx,1490627026,2047168948,67376164,iV,fj,ry,rW,1254903916,1116499478,iL,332628419,jr],p [bN,d,b,c,t,g,h,b0,bC,b5,B,cF,h4,e,N,fr] [2,ci,1133196063,cz,b4,ho,ek,425292585,1133244061,425324585,1312309612,ij,-751978952,cj,cm,cl],p [bN,d,b,c,g,h,b0,bC,b5,B,cF,h4,e,N,A,bt] [2,ci,1133196063,cz,ho,ek,425292585,1133244061,425324585,1312309612,ij,-751978952,cj,cm,b4,cl],p [bN,d,r,b,c,t,g,i,M,bW,bu,em,cF,gn,eE,bS] [12,jm,lv,21472498416,719846964,bE,j2,ji,1584875800,6853125164,17225269548,1020732508,9351603876,2133717411,j7,ia],p [bN,d,r,b,c,g,i,M,bW,bu,em,cF,gn,eE,A,bt] [12,jm,lv,21472498416,719846964,j2,ji,1584875800,6853125164,17225269548,1020732508,9351603876,2133717411,j7,bE,ia],p [bN,d,r,b,c,t,g,i,M,bW,bu,em,cF,eE,lN,lO] [12,jm,lv,21472498416,719846964,bE,j2,ji,1584875800,6853125164,17225269548,1020732508,9351603876,j7,1956515763,ia],p [bR,d,b,c,t,g,h,b0,bC,b5,B,cF,h4,e,N,fr] [1,ef,535279884,eR,bD,dI,e0,186113713,567009078,186129712,iz,15999,-396730605,eh,ez,eu],p [bR,d,b,c,g,h,b0,bC,b5,B,cF,h4,e,N,A,bt] [1,ef,535279884,eR,dI,e0,186113713,567009078,186129712,iz,15999,-396730605,eh,ez,bD,eu],p [bR,d,r,f,bc,W,c,dc,i,eD,B,I,b2,w,A,bt] [6,fh,ed,8661814810,4623418714,95994,g7,1382856420,2573061999,q3,7235696706,-1117782626,ei,3594895461,b6,eb],p [bR,d,r,b,c,t,g,i,M,bW,bu,em,cF,gn,eE,bS] [3,eW,eK,5356727079,ol,br,dn,di,287105437,1739801864,xE,310058329,fI,690247260,eN,eI],p [bR,d,r,b,c,g,i,M,bW,bu,em,cF,gn,eE,A,bt] [3,eW,eK,5356727079,ol,dn,di,287105437,1739801864,xE,310058329,fI,690247260,eN,br,eI],p [bR,d,r,b,c,t,g,i,M,bW,bu,em,cF,eE,lN,lO] [3,eW,eK,5356727079,ol,br,dn,di,287105437,1739801864,xE,310058329,fI,eN,564866091,eI],p [bU,d,b,t,g,h,b0,bC,b5,B,cF,h4,e,N,fr] [2,50272808,1202478375,b4,bY,163186662,381247071,w3,381279071,1342161940,ij,-794204026,lU,o8,qe],p [bU,d,b,g,h,b0,bC,b5,B,cF,h4,e,N,A,bt] [2,50272808,1202478375,bY,163186662,381247071,w3,381279071,1342161940,ij,-794204026,lU,o8,b4,qe],p [bU,d,r,f,bc,W,i,eD,bu,B,I,b2,w,A,bt] [12,df,cU,16174933796,5501454860,rp,5137836582,dV,2815461228,qS,-2227467919,cV,6645389922,bE,cL],p [bU,d,r,b,t,g,i,M,bW,bu,em,cF,gn,eE,bS] [6,eJ,es,11006155986,b6,bK,ew,273070972,3263977310,8542558074,762508510,g8,1394091243,ev,ep],p [bU,d,r,b,g,i,M,bW,bu,em,cF,gn,eE,A,bt] [6,eJ,es,11006155986,bK,ew,273070972,3263977310,8542558074,762508510,g8,1394091243,ev,b6,ep],p [bU,d,r,b,t,g,i,M,bW,bu,em,cF,eE,lN,lO] [6,eJ,es,11006155986,b6,bK,ew,273070972,3263977310,8542558074,762508510,g8,ev,1129042065,ep],p [bJ,d,b,t,g,h,b0,bC,b5,B,cF,h4,e,N,fr] [2,ck,1255709607,b4,bY,fg,434478303,w3,434510303,dv,ij,-749602076,bX,ch,cg],p [bJ,d,b,g,h,b0,bC,b5,B,cF,h4,e,N,A,bt] [2,ck,1255709607,bY,fg,434478303,w3,434510303,dv,ij,-749602076,bX,ch,b4,cg],p [bJ,d,r,b,t,g,i,M,bW,bu,em,cF,gn,eE,bS] [12,j6,ix,22012311972,bE,g5,w5,759066872,6315029692,17085116148,1418554556,yQ,2158452867,ik,ib],p [bJ,d,r,b,g,i,M,bW,bu,em,cF,gn,eE,A,bt] [12,j6,ix,22012311972,g5,w5,759066872,6315029692,17085116148,1418554556,yQ,2158452867,ik,bE,ib],p [bJ,d,r,b,t,g,i,M,bW,bu,em,cF,eE,lN,lO] [12,j6,ix,22012311972,bE,g5,w5,759066872,6315029692,17085116148,1418554556,yQ,ik,1958190615,ib],p [bV,d,b,c,t,g,h,b0,bC,b5,B,cF,h4,e,N,fr] [1,ee,564551541,f2,bD,de,eP,185296344,564575541,185312344,iy,16000,-395017048,eg,ey,et],p [bV,d,b,c,g,h,b0,bC,b5,B,cF,h4,e,N,A,bt] [1,ee,564551541,f2,de,eP,185296344,564575541,185312344,iy,16000,-395017048,eg,ey,bD,et]]
@[reducible] def c12:List FQ.C:=[p [bV,d,r,f,bc,W,c,i,eD,bu,B,I,b2,w,A,bt] [2,dm,du,2811681320,1012339966,jk,dL,853985381,17346916,458960810,2401486454,-370985684,dx,1193126785,b4,dC],p [bV,d,r,b,c,t,g,i,M,bW,bu,em,cF,gn,eE,bS] [3,fA,ff,5428388487,tx,br,dB,fa,285839666,1732318249,4290670896,308688992,g4,687268137,fi,fc],p [bV,d,r,b,c,g,i,M,bW,bu,em,cF,gn,eE,A,bt] [3,fA,ff,5428388487,tx,dB,fa,285839666,1732318249,4290670896,308688992,g4,687268137,fi,br,fc],p [bV,d,r,b,c,t,g,i,M,bW,bu,em,cF,eE,lN,lO] [3,fA,ff,5428388487,tx,br,dB,fa,285839666,1732318249,4290670896,308688992,g4,fi,562427916,fc]]
@[reducible] def c13:List FQ.C:=[p [cn,d,r,j,bc,c,t,b3,b0,M,eD,b5,I,b2,w,J,dr] [6,dN,dJ,3092137650,4392987536,ra,dO,q9,814904674,3220033444,dl,1225617246,zD,dA,80178414,dH,q9],p [cn,d,r,j,b,f,W,c,t,b3,i,B,I,b2,w,J,dS] [4,cq,cs,7231434984,hS,3751861608,817078164,cK,cu,rY,gu,5734952908,h7,ct,lu,cr,dl],p [cn,d,r,j,b,W,c,t,b3,h,b0,b5,B,I,b2,J,d2] [4,cq,cs,rV,1677010200,1180198128,cK,cu,1512810840,ej,473763028,1653961156,1700790668,h7,ct,cr,dl],p [cn,d,r,j,f,W,cI,c,t,i,B,I,b2,w,J,dT,dU] [4,cq,cs,6387093784,3071719768,66508844,hS,cK,cu,gu,xT,h7,ct,lu,cr,422170600,dl],p [cn,d,r,j,b,W,c,t,b3,i,I,b2,w,J,d0,b9,DA] [2,xd,tV,748241038,428224734,912809362,67192014,xe,2017081120,708539821,-487076686,22710174,331849735,75130640,25213514,3354751824,o7],p [cn,d,r,j,b,W,c,t,i,I,b2,w,J,d0,b9,cf,DB] [54,810000001080,2775021282,19193967466,53920771338,24645852774,1814184378,810000540000,19130575167,3994118998,613174698,8959942845,2028527280,75640542,90578299248,403416224,56242512498],p [cn,d,r,j,b,c,t,h,eD,I,b2,J,d0,cO,iH,bb,iI] [br,rS,qW,111050066505,352246517308,qA,rT,52708027476,o7,zK,rB,qF,rE,rX,283584740880,214459689012,zS],p [cn,d,r,j,b,c,t,b3,h,b0,M,b5,B,I,b2,J,ds] [4,cq,cs,4014350908,hS,cK,cu,rD,ej,2490844148,1673765984,1825618724,tb,h7,ct,cr,dl],p [cn,d,r,j,f,bc,W,c,t,d1,f8,b5,B,I,b2,jP,J] [4,cq,cs,yG,yB,yw,yR,cK,cu,58999602,x0,yE,y6,zM,ct,oV,cr],p [cn,d,r,j,f,bc,W,c,d1,f8,b5,B,I,b2,jP,A,bt] [4,cq,cs,yG,yB,yw,yR,cK,58999602,x0,yE,y6,zM,ct,oV,cu,cr],p [cn,d,r,j,f,bc,W,c,t,d1,f8,b5,B,bw,bF,jP,V] [4,cq,cs,yG,yB,yw,yR,cK,cu,58999602,x0,yE,y6,zM,ct,oV,cr],p [cn,d,r,j,f,bc,W,c,t,f8,b5,B,bw,bF,cf,jP,V] [4,cq,cs,8403944336,8719782838,1221031286,365676212,cK,cu,rY,451401952,6400590508,-1006020359,ct,19666534,oV,cr],p [cn,d,r,j,bc,W,c,t,b3,i,bw,bF,cf,w,dr,b9,V] [6,dN,dJ,wM,510106380,2738428086,ra,dO,yh,2125619463,zD,dA,dl,995549205,q9,9554149092,dH],p [cn,d,r,j,b,c,t,h,bw,bF,cf,dr,cO,iH,bb,iI,V] [6,dN,dJ,wM,5823106722,ra,dO,gs,zD,dA,dl,q9,10064255472,yh,io,15404854290,dH],p [cn,d,r,j,b,f,W,c,t,b3,i,B,bw,bF,w,dS,V] [4,cq,cs,7231434984,hS,3751861608,817078164,cK,cu,rY,gu,5734952908,h7,ct,lu,dl,cr],p [cn,d,r,j,b,W,c,t,b3,h,b0,b5,B,bw,bF,d2,V] [4,cq,cs,rV,1677010200,1180198128,cK,cu,1512810840,ej,473763028,1653961156,1700790668,h7,ct,dl,cr],p [cn,d,r,j,c,t,h,i,b5,B,fV,cP,bw,bF,dT,dU,V] [4,cq,cs,rV,cK,cu,739748654,13631518,1403448124,1951303700,hS,1602368728,h7,ct,422170600,dl,cr],p [cn,d,r,j,b,W,c,t,b3,i,bw,bF,cf,w,d0,b9,V] [br,rS,qW,w2,80838958830,136921404300,qA,rT,x4,106280973150,zK,rB,o7,49777460250,rE,rX,qF],p [cn,d,r,j,b,c,t,h,bw,bF,cf,d0,cO,iH,bb,iI,V] [br,rS,qW,w2,362051521320,qA,rT,56503512900,zK,rB,o7,rE,rX,x4,212561946300,zS,qF],p [cn,d,r,j,b,W,c,t,b3,i,B,bw,bF,w,ds,b9,V] [4,cq,cs,2188732184,hS,1825618724,cK,cu,rD,gu,tb,h7,ct,lu,dl,5325003432,cr],p [cn,d,r,j,b,c,t,h,bw,bF,ds,cO,iH,bb,iI,qp,V] [4,cq,cs,1496482076,xT,cK,cu,ej,h7,ct,dl,ta,rD,ec,9577652752,tb,cr],p [cn,d,r,j,f,bc,W,c,t,d1,f8,b5,B,bz,bG,jP,V] [4,cq,cs,yG,yB,yw,yR,cK,cu,58999602,x0,yE,y6,927354223,ct,oV,cr],p [cn,d,r,j,f,bc,W,c,t,f8,b5,B,bz,bG,cf,jP,V] [4,cq,cs,8403944336,8719782838,1221031286,365676212,cK,cu,rY,451401952,6400590508,1006020359,ct,19666534,oV,cr],p [cn,d,r,j,bc,W,c,t,b3,i,bz,bG,cf,w,dr,b9,V] [6,dN,dJ,wM,510106380,2738428086,ra,dO,yh,2125619463,2862890629,dA,dl,995549205,q9,9554149092,dH],p [cn,d,r,j,b,c,t,h,bz,bG,cf,dr,cO,iH,bb,iI,V] [6,dN,dJ,wM,5823106722,ra,dO,gs,2862890629,dA,dl,q9,10064255472,yh,io,15404854290,dH],p [cn,d,r,j,b,f,c,t,b3,h,i,b5,B,bz,bG,dS,V] [4,cq,cs,8048513148,hS,5386017936,cK,cu,rY,153378694,600001478,817078164,5734952908,tn,ct,dl,cr],p [cn,d,r,j,b,W,c,t,b3,h,b0,b5,B,bz,bG,d2,V] [4,cq,cs,rV,1677010200,1180198128,cK,cu,1512810840,ej,473763028,1653961156,1700790668,tn,ct,dl,cr],p [cn,d,r,j,c,t,h,i,b5,B,fV,cP,bz,bG,dT,dU,V] [4,cq,cs,rV,cK,cu,739748654,13631518,1403448124,1951303700,hS,1602368728,tn,ct,422170600,dl,cr],p [cn,d,r,j,b,W,c,t,b3,i,bz,bG,cf,w,d0,b9,V] [br,rS,qW,w2,80838958830,136921404300,qA,rT,x4,106280973150,66340330795,rB,o7,49777460250,rE,rX,qF],p [cn,d,r,j,b,c,t,h,bz,bG,cf,d0,cO,iH,bb,iI,V] [br,rS,qW,w2,362051521320,qA,rT,56503512900,66340330795,rB,o7,rE,rX,x4,212561946300,zS,qF],p [cn,d,r,j,b,W,c,t,b3,i,B,bz,bG,w,ds,b9,V] [4,cq,cs,2188732184,hS,1825618724,cK,cu,rD,gu,tb,tn,ct,lu,dl,5325003432,cr],p [cn,d,r,j,b,c,t,h,bz,bG,ds,cO,iH,bb,iI,qp,V] [4,cq,cs,1496482076,xT,cK,cu,ej,tn,ct,dl,ta,rD,ec,9577652752,tb,cr]]
@[reducible] def c14:List FQ.C:=[p [bs,l,b,bc,gN,c,o,e,g,h,M,ba,A,y,cv,bP,dt] [1,51389283,1335100164,657749331,677332795,33596011,4,15000010000,25213514,188345043,708539821,15000000020,15883942835,311086744,11355087,708539825,37565320],p [bs,l,b,c,o,e,g,h,i,M,ba,A,y,cv,bP,lP,U] [12,d8,t1,ld,hj,d5,eO,tg,qU,t2,dG,zQ,gC,d3,lV,226548955,cZ],p [bs,l,b,c,o,e,g,h,i,M,ba,A,y,I,bm,bP,U] [12,d8,t1,ld,hj,d5,eO,tg,qU,t2,dG,zQ,gC,gx,d3,lV,cZ],p [bs,l,b,c,o,e,g,h,i,M,y,I,bm,bP,bH,bv,U] [12,d8,t1,ld,hj,d5,eO,tg,qU,t2,gC,gx,d3,lV,zQ,-180000000240,cZ],p [bs,l,b,c,o,e,g,h,i,M,y,I,bm,bP,cD,cE,U] [12,d8,t1,ld,hj,d5,eO,tg,qU,t2,gC,gx,d3,lV,-136025976300,cq,cZ],p [bs,l,b,c,o,e,g,h,i,M,y,I,bm,bP,e6,dP,U] [12,d8,t1,ld,hj,d5,eO,tg,qU,t2,gC,gx,d3,lV,16025976140,dG,cZ],p [bs,b,c,o,e,g,i,M,ba,A,y,dg,da,jz,gE,N,U] [12,18206636180,ld,hj,d5,eO,hG,3982196820,dG,183238219016,5308989212,9635860796,1575948284,226548955,d3,d8,cZ],p [bs,d,b,c,o,e,g,h,b0,co,bC,y,b8,D,eS,bZ,dE] [6,dN,5488511960,fe,fb,dO,dX,gs,4181497602,2826831988,j1,4645593016,gx,3198821010,dJ,dA,dH],p [bs,d,l,j,b,c,o,e,g,y,D,cb,V,bA,eT,bb,dQ] [12,dG,d8,5653663976,22188833000,ld,hj,d5,eO,9291186032,6397642020,gx,d3,cZ,lV,8502477852,hG],p [gm,d,r,gK,b,ce,t,b3,i,M,eD,bu,b5,I,bf,w,dr] [2,j0,jj,jx,957011874,67376164,iV,2601050286,228221955,597877234,16650220,2601036246,144494696,-998684596,jr,298842091,2601050286],p [gm,d,r,gK,j,b,f,W,ce,t,b3,i,B,I,bf,w,dS] [4,dK,e5,dY,959805188,275098336,4427408600,288989392,fd,e1,jn,iL,6201113772,jR,dW,rW,fj],p [gm,d,r,gK,z,b,f,ce,t,b3,h,b0,b5,B,I,bf,d2] [4,dK,e5,dY,749231820,1274111536,2008347784,fd,e1,iN,gb,gz,gz,2205060972,jR,dW,fj],p [gm,d,r,gK,f,cI,ce,t,dc,i,bC,B,I,bf,w,dT,dU] [4,dK,e5,dY,2429494520,56160,fd,e1,263616276,1005986808,275042176,4702650132,jR,dW,348016520,749231820,fj],p [gm,d,r,gK,b,W,ce,t,b3,i,B,I,bf,w,d0,b9,eU] [4,dK,e5,dY,774604936,1288002592,fd,e1,3996052800,iL,207034572,jR,dW,rW,fj,6561736600,5034274012],p [gm,d,r,gK,z,b,ce,t,h,i,bC,B,I,bf,d0,b9,dR] [4,dK,e5,dY,3746271420,3482655144,fd,e1,158463688,jn,1288002592,207034572,jR,dW,fj,6561736600,3996052800],p [gm,d,r,gK,b,ce,t,h,I,bf,d0,cO,iH,bb,AS,iI,qp] [4,dK,e5,dY,4977692308,fd,e1,gb,jR,dW,fj,yo,3996052800,gz,5241308584,9487142764,207034572],p [gm,d,r,gK,z,b,ce,t,b3,h,b0,bu,b5,B,I,bf,ds] [4,dK,e5,dY,759553204,2262803352,fd,e1,3496546200,gb,288989392,1987705016,1288002592,1206047772,jR,dW,fj],p [gm,d,r,gK,j,f,bc,W,ce,t,d1,f8,b5,B,I,bf,jP] [36,4910377824,8238060,1467641124,13536859180,70326173704,9410645584,6398865644,1212770952,360000,570126736,2215052456,5324066660,55417297020,-7704661753,1031028012,ry],p [gm,d,r,gK,j,f,ce,t,d1,ca,eD,bu,b5,B,fV,bw,cW] [12,i7,hJ,hO,8822583466,21212377492,je,hA,52965102,4207322784,82246286,8345813308,1820340012,15076650696,52965102,-2019912011,hL],p [gm,d,r,gK,j,f,ce,t,d1,ca,eD,bu,b5,B,fV,bz,bm] [12,i7,hJ,hO,8822583466,21212377492,je,hA,52965102,4207322784,82246286,8345813308,1820340012,15076650696,52965102,2019912011,hL],p [bB,l,bS,b,bc,c,o,e,g,h,M,bW,ba,A,y,zW,bP] [1,oq,oS,1655013509,947479826,59814808,93502890,10000,l9,r0,51244075,520509873,o1,1085945286,371215975,oC,665256838],p [bB,l,bS,b,c,o,e,g,h,i,M,ba,A,y,I,jM,bP] [4,e5,dY,2136121568,yP,tX,e1,fT,123883866,534086422,1218842948,dK,5731807472,1484863900,iS,dW,3355040516],p [bB,l,bS,b,c,o,e,g,i,M,ba,A,y,dg,da,jz,AU] [4,e5,dY,5738929816,yP,tX,e1,fT,gb,971075216,dK,2128999224,1732631632,3107272784,247767732,173503291,dW],p [bB,d,j,b,c,o,e,g,h,b0,co,b8,eA,D,eS,AV,z2] [2,j0,yu,1001555546,rv,oM,iV,fj,ry,859679196,1001593546,iS,675926712,761935548,jj,jx,jr],p [bB,d,l,bS,j,b,c,o,e,g,y,D,cb,U,eT,bb,dQ] [4,dK,e5,dY,2136197568,6710005032,yP,tX,e1,fT,2703706848,wo,iS,dW,3355040516,gz,gb],p [bB,d,j,b,c,o,e,g,h,D,hr,N,iG,bl,b9,bb,A2] [4,dK,4839904416,4006298184,yP,tX,e1,fT,gb,wo,iS,e5,dY,dW,2703706848,gz,3355040516],p [bB,d,l,f,c,o,e,g,h,D,cG,fr,bn,h3,bb,lG,Bc] [4,dK,e5,2638024064,2268705124,2403457452,e1,fT,gb,wo,-163685469,dY,dW,4690473244,gz,4006298184,1484863900],p [bN,d,r,b,c,t,b3,i,M,eD,bu,b5,I,b2,w,J,dr] [2,ci,cj,880178966,cz,b4,iY,324569756,90397530,r4,2356885652,fk,zN,cm,666279396,cl,iY],p [bN,d,r,j,b,f,W,c,t,b3,i,B,I,b2,w,J,dS] [2,ci,cj,138919419,jc,r6,fk,cz,b4,hi,gZ,rt,eF,cm,hV,cl,cw],p [bN,d,r,j,b,W,c,t,b3,i,B,cP,I,b2,w,J,fs] [2,ci,cj,433667999,jc,fk,cz,b4,hi,gZ,1998786207,880435465,eF,cm,hV,cl,cw],p [bN,d,r,b,f,W,c,t,b3,i,B,I,b2,w,J,eU,ft] [2,ci,cj,jc,193958870,jT,cz,b4,hi,gZ,1834613632,eF,cm,hV,cl,252808596,cw],p [bN,d,r,b,f,W,c,t,i,B,I,b2,w,J,d2,eU,ea] [4,gS,g3,1294659324,387917740,2594897272,gA,bq,dw,rG,qz,fW,1406333494,g9,cw,636193197,cw]]
@[reducible] def c15:List FQ.C:=[p [bN,d,r,b,f,W,c,t,b3,i,B,I,b2,w,J,eU,fu] [4,gS,g3,772355304,387917740,re,gA,bq,rC,dw,rG,qz,fW,1406333494,g9,331515852,tl],p [bN,d,r,j,b,f,W,c,t,b3,i,B,I,b2,w,J,gL] [8,xk,xH,33373656,1544710608,2168646200,4145186504,479897976,800,rC,ii,8034859888,-1796618992,232140344,2812666988,118134432,tl],p [bN,d,r,j,b,f,W,c,t,i,B,I,b2,w,J,dR,fs] [2,ci,cj,1314103464,647329662,r6,fk,cz,b4,gZ,rt,eF,cm,hV,cl,hi,cw],p [bN,d,r,j,b,f,c,t,h,b0,b5,B,I,b2,J,dR,ft] [2,ci,cj,783488030,647329662,2266552122,cz,b4,ek,fk,jT,1834613632,eF,cm,cl,hi,cw],p [bN,d,r,j,b,f,c,t,h,b0,b5,B,I,b2,J,d2,ea] [4,gS,g3,1958704075,1294659324,5577712284,gA,bq,152267152,re,2594897272,rG,qz,fW,g9,cw,cw],p [bN,d,r,j,b,f,c,t,h,b0,b5,B,I,b2,J,dR,fu] [4,gS,g3,1741077400,1120557984,4533104244,gA,bq,152267152,1027985212,re,rG,qz,fW,g9,rC,tl],p [bN,d,r,j,b,f,W,c,t,i,B,I,b2,w,J,dR,gL] [8,xk,xH,33373656,1892913288,2168646200,4145186504,479897976,800,ii,8034859888,-1796618992,232140344,2812666988,118134432,rC,tl],p [bN,d,r,f,cI,c,t,dc,i,bC,B,I,b2,w,J,dT,dU] [2,ci,cj,716390890,iw,cz,b4,258358959,586243497,386113652,2095829642,eF,cm,510109921,cl,oQ,cw],p [bN,d,r,j,b,f,W,c,t,b3,i,B,I,b2,w,J,fs] [2,ci,cj,1314103464,jc,r6,fk,cz,b4,hi,gZ,rt,eF,cm,hV,cl,cw],p [bN,d,r,b,f,W,c,t,b3,i,bC,B,I,b2,w,J,ft] [2,ci,cj,133369056,193958870,783488030,cz,b4,hi,652896025,252808596,1834613632,eF,cm,576762449,cl,cw],p [bN,d,r,b,f,W,c,t,i,B,cP,I,b2,w,J,d0,ea] [22,888074352,1219446426,5031410202,3255752512,11399262886,1319719434,2200,8572303553,20741852423,1528113609,-4940702228,638385946,7734834217,324869688,fl,208921608],p [bN,d,r,b,f,W,c,t,b3,i,bC,B,I,b2,w,J,fu] [4,gS,g3,440839452,387917740,1741077400,gA,bq,rC,1392842720,331515852,rG,qz,fW,1240575568,g9,tl],p [bN,d,r,j,b,f,W,c,t,i,B,I,b2,w,J,ds,ea] [20,807340320,1108587660,1780922205,3861776520,7162628900,10362966260,1199744940,2000,7793003230,20957656420,-4491547480,580350860,7031667470,295336080,fl,182806407],p [bN,d,r,b,c,b3,i,M,eD,bu,b5,I,b2,w,A,bt,dr] [2,ci,cj,880178966,cz,iY,324569756,90397530,r4,2356885652,fk,zN,cm,666279396,b4,cl,iY],p [bN,d,r,j,b,f,W,c,b3,i,B,I,b2,w,A,bt,dS] [2,ci,cj,138919419,jc,r6,fk,cz,hi,gZ,rt,eF,cm,hV,b4,cl,cw],p [bN,d,r,z,b,f,c,b3,h,b0,b5,B,I,b2,A,bt,d2] [2,ci,cj,oQ,908481672,1221944082,cz,783456030,ek,dw,dw,790005592,eF,cm,b4,cl,cw],p [bN,d,r,f,cI,c,dc,i,bC,B,I,b2,w,A,bt,dT,dU] [2,ci,cj,716390890,iw,cz,258358959,586243497,386113652,2095829642,eF,cm,510109921,b4,cl,oQ,cw],p [bN,d,r,z,b,c,b3,h,b0,eD,bu,b5,I,b2,A,bt,d0] [150,6055052400,8314407450,19735508835,145857684412,8998087050,141415059120,2654788824,29383757322,127301224,112838709090,73903210230,-33050099980,4352631450,15000,2215020600,1767688239],p [bN,d,r,z,b,c,b3,h,b0,bu,b5,B,I,b2,A,bt,ds] [2,ci,cj,569032057,1253449650,cz,1828064070,ek,fk,867271998,jT,267701572,eF,cm,b4,cl,cw],p [bN,d,r,f,c,t,d1,dc,f8,bC,b5,B,cP,I,b2,cN,J] [1,hM,it,210204698,iv,bD,r1,124128661,64181989,305300026,93143680,848684773,577653901,zA,ih,9516697,i4],p [bN,d,r,f,c,d1,dc,f8,bC,b5,B,cP,I,b2,cN,A,bt] [1,hM,it,210204698,iv,r1,124128661,64181989,305300026,93143680,848684773,577653901,zA,ih,9516697,bD,i4],p [bN,d,r,j,b,f,W,cI,c,t,d1,b5,B,bw,bF,cN,V] [2,ci,cj,794296421,610600052,3598353008,361011381,128363978,cz,b4,33197008,q8,2852677348,-444730694,cm,19033394,cl],p [bN,d,r,j,b,f,W,c,t,f8,b5,B,bw,bF,cf,cN,V] [3,gO,fF,1035413713,517535982,5410801674,332380902,l4,br,391728015,438608007,4677380118,-733490057,fS,r1,rs,fM],p [bN,d,r,z,b,c,t,b3,h,b0,bu,b5,bw,bF,cf,dr,V] [2,ci,cj,344855820,1266548774,cz,b4,wL,ek,fk,1402675142,jT,zN,cm,r4,iY,cl],p [bN,d,r,j,b,f,W,c,t,b3,i,B,bw,bF,w,dS,V] [2,ci,cj,138919419,jc,r6,fk,cz,b4,hi,gZ,rt,eF,cm,hV,cw,cl],p [bN,d,r,z,b,f,c,t,b3,h,b0,b5,B,bw,bF,d2,V] [2,ci,cj,oQ,908481672,1221944082,cz,b4,783456030,ek,dw,dw,790005592,eF,cm,cw,cl],p [bN,d,r,f,cI,c,t,i,bC,b5,B,bw,bF,w,dT,dU,V] [2,ci,cj,1233108808,iw,cz,b4,327884538,386113652,258358959,2095829642,eF,cm,251750962,oQ,cw,cl],p [bN,d,r,z,b,c,t,b3,h,b0,bu,b5,bw,bF,cf,d0,V] [150,6055052400,8314407450,22918039435,148021805220,8998087050,15000,139505540760,5710018200,38549445450,105200635650,77722246950,-33050099980,4352631450,127301224,1767688239,2215020600],p [bN,d,r,z,b,c,t,b3,h,b0,bu,b5,B,bw,bF,ds,V] [2,ci,cj,569032057,1253449650,cz,b4,1828064070,ek,fk,867271998,jT,267701572,eF,cm,cw,cl],p [bN,d,r,j,b,f,W,cI,c,t,d1,b5,B,bz,bG,cN,V] [2,ci,cj,794296421,610600052,3598353008,361011381,128363978,cz,b4,33197008,q8,2852677348,444730694,cm,19033394,cl],p [bN,d,r,j,b,f,W,c,t,f8,b5,B,bz,bG,cf,cN,V] [3,gO,fF,1035413713,517535982,5410801674,332380902,l4,br,391728015,438608007,4677380118,733490057,fS,r1,rs,fM],p [bN,d,r,z,b,c,t,b3,h,b0,bu,b5,bz,bG,cf,dr,V] [2,ci,cj,344855820,1266548774,cz,b4,wL,ek,fk,1402675142,jT,951333491,cm,r4,iY,cl]]
@[reducible] def c16:List FQ.C:=[p [bN,d,r,b,f,c,t,b3,i,b5,B,cP,bz,bG,w,dS,V] [2,ci,cj,jc,1483032092,cz,b4,hi,265307717,fk,2226309647,652912025,xK,cm,189174141,cw,cl],p [bN,d,r,z,b,f,c,t,b3,h,b0,b5,B,bz,bG,d2,V] [2,ci,cj,oQ,908481672,1221944082,cz,b4,783456030,ek,dw,dw,790005592,xK,cm,cw,cl],p [bN,d,r,b,f,W,c,t,dc,i,B,bz,bG,w,dT,dU,V] [2,ci,cj,jc,716262890,ij,cz,b4,644536611,gZ,wL,xK,cm,hV,391728015,cw,cl],p [bN,d,r,z,b,c,t,b3,h,b0,bu,b5,bz,bG,cf,d0,V] [150,6055052400,8314407450,22918039435,148021805220,8998087050,15000,139505540760,5710018200,38549445450,105200635650,77722246950,33050099980,4352631450,127301224,1767688239,2215020600],p [bN,d,r,z,b,c,t,b3,h,b0,bu,b5,B,bz,bG,ds,V] [2,ci,cj,569032057,1253449650,cz,b4,1828064070,ek,fk,867271998,jT,267701572,xK,cm,cw,cl],p [bd,d,l,bc,gN,c,e,b0,M,y,hs,cv,dt,w,tK,D,A9] [2,ci,cj,727963260,iY,cz,b4,231039454,1998561708,748743426,r4,cm,cl,341709640,fk,w6,23486469],p [bd,l,b,c,o,e,g,h,i,M,ba,A,y,cv,bP,lP,U] [3,fF,tf,tj,hR,br,fl,t7,rZ,ri,gO,4394801866,j8,fS,fL,215084591,fM],p [bd,l,b,c,o,e,g,h,i,M,ba,A,y,I,bm,bP,U] [3,fF,tf,tj,hR,br,fl,t7,rZ,ri,gO,4394801866,j8,46073296,fS,fL,fM],p [bd,l,b,c,o,e,g,h,i,M,y,I,bm,bP,bH,bv,U] [3,fF,tf,tj,hR,br,fl,t7,rZ,ri,j8,46073296,fS,fL,4394801866,-121101048,fM],p [bd,l,b,c,o,e,g,h,i,M,y,I,bm,bP,cD,cE,U] [3,fF,tf,tj,hR,br,fl,t7,rZ,ri,j8,46073296,fS,fL,-4354434850,hM,fM],p [bd,l,b,c,o,e,g,h,i,M,y,I,bm,bP,e6,dP,U] [3,fF,tf,tj,hR,br,fl,t7,rZ,ri,j8,46073296,fS,fL,4273700818,gO,fM],p [bd,b,c,e,g,i,M,ba,A,y,z8,dg,da,jz,gE,N,U] [4,6046194824,896103794,bq,104460804,152267152,2812666988,gS,1261349056,1513250576,hR,3385761968,387594130,396138589,fW,g3,g9],p [bd,d,j,b,c,e,g,h,bW,co,y,b8,eA,D,eS,bZ,dE] [2,ci,190691344,1907236753,cz,b4,ho,ek,752010952,403294847,44059476,186766220,1342072019,w6,cj,cm,cl],p [bd,d,l,b,c,o,e,g,y,D,cb,V,bA,eT,bb,lL,z9] [2,ci,cj,5760424524,304778152,184803658,b4,ho,2736053762,w6,-95600909,cm,cl,2501302942,1406333494,ek,757898638],p [bd,d,l,f,c,o,e,g,y,D,cb,V,bA,eT,bb,lL,za] [10,403670160,554293830,11520849048,7284315284,6684442814,gr,hi,2159419762,5714702440,2402207717,290175430,147668040,985665662,7031667470,380667880,13491780382],p [bR,d,r,b,c,t,b3,i,M,eD,bu,b5,I,b2,w,J,dr] [12,jl,hT,5224363996,iA,bE,wk,1948727394,862983552,jU,14471201424,2765904828,-5853413605,hz,3992394318,hn,wk],p [bR,d,r,j,b,f,W,c,t,b3,i,B,I,b2,w,J,dS] [2,fQ,fx,192376260,lf,wB,oZ,fD,b4,eo,dM,x8,iJ,fH,fO,fm,dI],p [bR,d,r,j,b,W,c,t,b3,i,B,cP,I,b2,w,J,fs] [2,fQ,fx,433970004,lf,oZ,fD,b4,eo,dM,2000164246,934397376,iJ,fH,fO,fm,dI],p [bR,d,r,b,f,W,c,t,b3,i,B,I,b2,w,J,eU,ft] [2,fQ,fx,lf,300806592,tv,fD,b4,eo,dM,1889236182,iJ,fH,fO,fm,199620780,dI],p [bR,d,r,b,f,W,c,t,i,B,I,b2,w,J,d2,eU,ea] [2,fQ,fx,584355490,300806592,1244978218,fD,b4,dM,1889236182,iJ,fH,fO,fm,gP,264953620,gP],p [bR,d,r,b,f,W,c,t,b3,i,B,I,b2,w,J,eU,fu] [6,fh,ed,969072390,902419776,xb,g7,b6,xZ,fI,5667708546,qr,ei,g2,eb,337530980,gP],p [bR,d,r,j,b,f,W,c,t,b3,i,B,I,b2,w,J,gL] [6,fh,ed,185131740,969072390,1947745216,xb,g7,b6,eo,fI,6190371266,qr,ei,g2,eb,q5],p [bR,d,r,j,b,f,W,c,t,i,B,I,b2,w,J,dR,fs] [2,fQ,fx,1368367380,584355490,wB,oZ,fD,b4,dM,x8,iJ,fH,fO,fm,eo,dI],p [bR,d,r,j,b,f,c,t,h,b0,b5,B,I,b2,J,dR,ft] [1,ef,eh,392013039,292177745,1134050154,eR,bD,e0,230492069,xV,944618091,jQ,ez,eu,130665680,gP],p [bR,d,r,j,b,f,c,t,h,b0,b5,B,I,b2,J,d2,ea] [1,ef,eh,490012299,292177745,1395381514,eR,bD,e0,xV,622489109,944618091,jQ,ez,eu,q5,q5],p [bR,d,r,j,b,f,c,t,h,b0,b5,B,I,b2,J,dR,fu] [3,eW,eK,1306704797,745867555,3402150462,ol,br,di,691476207,1475470287,2833854273,-689556993,eN,eI,eo,q5],p [bR,d,r,j,b,f,W,c,t,i,B,I,b2,w,J,dR,gL] [6,fh,ed,185131740,1230403750,1947745216,xb,g7,b6,fI,6190371266,qr,ei,g2,eb,eo,q5],p [bR,d,r,f,cI,c,t,dc,i,bC,B,I,b2,w,J,dT,dU] [1,ef,eh,411798652,31998,eR,bD,134296845,295837361,161480067,1075315769,jQ,ez,257077850,eu,wF,gP],p [bR,d,r,j,b,f,W,c,t,b3,i,B,I,b2,w,J,fs] [2,fQ,fx,1368367380,lf,wB,oZ,fD,b4,eo,dM,x8,iJ,fH,fO,fm,dI],p [bR,d,r,b,f,W,c,t,b3,i,bC,B,I,b2,w,J,ft] [2,fQ,fx,123403350,300806592,784026078,fD,b4,eo,653344399,199620780,1889236182,iJ,fH,575825377,fm,dI],p [bR,d,r,b,f,W,c,t,i,B,cP,I,b2,w,J,d0,ea] [22,862276888,1229784952,4337259510,3257896552,10820115438,1431176736,2200,8284702679,20756110022,2116138860,-5056751282,218836266,7431993437,919461906,dn,rf],p [bR,d,r,b,f,W,c,t,b3,i,bC,B,I,b2,w,J,fu] [6,fh,ed,631541410,902419776,2613409594,g7,b6,xZ,2090698877,337530980,5667708546,qr,ei,1858141811,eb,gP]]
@[reducible] def c17:List FQ.C:=[p [bR,d,r,b,f,W,c,t,b3,i,B,cP,I,b2,w,J,gL] [6,fh,ed,969072390,1577481736,xb,g7,b6,eo,fI,6005239526,185131740,qr,ei,g2,eb,q5],p [bR,d,r,b,f,W,c,t,i,B,cP,I,b2,w,J,ds,ea] [10,lj,t3,1615120650,1801586920,4918234290,650534880,gr,3765773945,9594957890,1157879820,-2298523310,tw,3378178835,rO,39199704,91465976],p [bR,d,r,j,b,f,W,c,t,d1,f8,co,B,I,b2,cN,J] [4,i6,ic,361862484,192709152,5000227004,1051180663,iZ,bq,q6,wY,923156141,5847993980,zL,jd,e0,iQ],p [bR,d,r,j,b,f,W,c,d1,f8,co,B,I,b2,cN,A,bt] [4,i6,ic,361862484,192709152,5000227004,1051180663,iZ,q6,wY,923156141,5847993980,zL,jd,e0,bq,iQ],p [bR,d,r,f,W,c,t,d1,co,b5,B,fV,cP,bw,bF,cN,V] [4,i6,ic,4016931448,1180965957,iZ,bq,q6,1115865293,196646730,5289484766,wY,39368038,zL,jd,e0,iQ],p [bR,d,r,f,cI,c,t,f8,co,b5,B,cP,bw,bF,cf,cN,V] [12,jl,hT,12568789706,786900666,iA,bE,781087494,1769043087,996861741,15329986681,3792548051,-3010755472,hz,q6,di,hn],p [bR,d,r,z,b,c,t,b3,h,b0,bu,b5,bw,bF,cf,dr,V] [12,jl,hT,1750330048,7864400796,iA,bE,12903405252,465114132,2765904828,9062232336,5901881148,-5853413605,hz,jU,wk,hn],p [bR,d,r,j,b,f,W,c,t,b3,i,B,bw,bF,w,dS,V] [2,fQ,fx,192376260,lf,wB,oZ,fD,b4,eo,dM,x8,iJ,fH,fO,dI,fm],p [bR,d,r,z,b,f,c,t,b3,h,b0,b5,B,bw,bF,d2,V] [1,ef,eh,wF,422843425,611387434,eR,bD,391997040,e0,dM,dM,421955371,jQ,ez,gP,eu],p [bR,d,r,f,cI,c,t,i,bC,b5,B,bw,bF,w,dT,dU,V] [1,ef,eh,680392342,31998,eR,bD,161540516,161480067,134296845,1075315769,jQ,ez,122781005,wF,gP,eu],p [bR,d,r,z,b,c,t,b3,h,b0,bu,b5,bw,bF,cf,d0,V] [br,11758321200,16769794800,37728503945,305145470490,19516046400,30000,286406647770,11627853300,69147620700,226555808400,147547028700,-67948625810,2984130900,201414698,3617848353,12538116900],p [bR,d,r,z,b,c,t,b3,h,b0,bu,b5,B,bw,bF,ds,V] [1,ef,eh,284707235,595450071,eR,bD,914659760,e0,230492069,433938006,xV,160624011,jQ,ez,gP,eu],p [bR,d,r,j,f,W,cI,c,t,d1,co,b5,B,bz,bG,cN,V] [4,i6,ic,558509214,5133949876,661824781,wY,iZ,bq,q6,1115865293,196646730,5847993980,915887780,jd,e0,iQ],p [bR,d,r,j,f,W,cI,c,t,f8,co,B,bz,bG,cf,cN,V] [12,jl,hT,2795686310,18824736820,996861741,122326172,iA,bE,1445661988,1769043087,19122534732,3010755472,hz,q6,di,hn],p [bR,d,r,z,b,c,t,b3,h,b0,bu,b5,bz,bG,cf,dr,V] [12,jl,hT,1750330048,7864400796,iA,bE,12903405252,465114132,2765904828,9062232336,5901881148,5853413605,hz,jU,wk,hn],p [bR,d,r,b,f,c,t,b3,i,b5,B,cP,bz,bG,w,dS,V] [2,fQ,fx,lf,1484042232,fD,b4,eo,292170651,oZ,2281201224,653360398,459704662,fH,214651629,dI,fm],p [bR,d,r,z,b,f,c,t,b3,h,b0,b5,B,bz,bG,d2,V] [1,ef,eh,wF,422843425,611387434,eR,bD,391997040,e0,dM,dM,421955371,229852331,ez,gP,eu],p [bR,d,r,b,f,W,c,t,dc,i,B,bz,bG,w,dT,dU,V] [2,fQ,fx,lf,823469312,31998,fD,b4,591617820,dM,2150567542,459704662,fH,fO,391997040,dI,fm],p [bR,d,r,z,b,c,t,b3,h,b0,bu,b5,bz,bG,cf,d0,V] [br,11758321200,16769794800,37728503945,305145470490,19516046400,30000,286406647770,11627853300,69147620700,226555808400,147547028700,67948625810,2984130900,201414698,3617848353,12538116900],p [bR,d,r,z,b,c,t,b3,h,b0,bu,b5,B,bz,bG,ds,V] [1,ef,eh,284707235,595450071,eR,bD,914659760,e0,230492069,433938006,xV,160624011,229852331,ez,gP,eu],p [bh,l,j,b,c,o,e,g,i,M,ba,A,y,cv,bP,lP,U] [6,ed,qC,qZ,r5,o2,b6,iO,iX,rM,fh,8622905648,tt,ei,jt,90881029,eb],p [bh,l,j,b,c,o,e,g,i,M,ba,A,y,I,bm,bP,U] [6,ed,qC,qZ,r5,o2,b6,iO,iX,rM,fh,8622905648,tt,h1,ei,jt,eb],p [bh,l,j,b,c,o,e,g,i,M,y,I,bm,bP,bH,bv,U] [6,ed,qC,qZ,r5,o2,b6,iO,iX,rM,tt,h1,ei,jt,8622905648,zB,eb],p [bh,l,j,b,c,o,e,g,i,M,y,I,bm,bP,cD,cE,U] [6,ed,qC,qZ,r5,o2,b6,iO,iX,rM,tt,h1,ei,jt,-8544516840,fQ,eb],p [bh,l,j,b,c,o,e,g,i,M,y,I,bm,bP,e6,dP,U] [6,ed,qC,qZ,r5,o2,b6,iO,iX,rM,tt,h1,ei,jt,8387739224,fh,eb],p [bh,b,c,e,g,ca,i,M,ba,A,y,z8,dg,jz,gE,N,U] [8,12857977630,1887001366,800,rf,1000254838,310076088,4404831298,xi,3194346782,4039537942,o2,7391811774,348936949,79576824,xJ,xm],p [bh,d,j,b,c,e,g,h,bW,co,y,b8,eA,D,eS,bZ,dE] [6,fh,1909615926,5639712645,g7,b6,iO,iX,2380479624,1069224555,95107434,573080254,4022784433,3383265168,ed,ei,eb],p [bh,d,l,j,b,c,e,g,y,D,cb,V,bA,eT,bb,lL,z9] [1,ef,eh,31729194,3524424578,eR,bD,dI,1738832886,563877528,-99186651,ez,eu,1436441520,fO,e0,iz],p [bh,d,l,f,c,o,e,g,y,D,cb,V,bA,eT,bb,lL,za] [5,195972020,279496580,7270953514,3881421212,3556153772,500,130665680,1740502856,2819387640,1282143631,49735515,208968615,69900056,3378178835,193797555,7252027661],p [bU,d,r,b,t,b3,i,M,eD,bu,b5,I,b2,w,J,dr] [12,df,cU,5952546832,bE,qS,1931921976,780522756,dV,14269462920,rp,-5794881649,cV,3439475316,cL,qS],p [bU,d,r,j,b,f,W,t,b3,i,B,I,b2,w,J,dS] [4,cy,cB,356655274,lz,xs,iF,bq,gD,en,y3,gq,cC,eX,cA,bY],p [bU,d,r,j,b,W,t,b3,i,B,cP,I,b2,w,J,fs] [4,cy,cB,860184946,lz,iF,bq,gD,en,3964938962,1827726558,gq,cC,eX,cA,bY]]
@[reducible] def c18:List FQ.C:=[p [bU,d,r,b,f,W,t,b3,i,B,I,b2,w,J,eU,ft] [4,cy,cB,lz,547111476,hD,bq,gD,en,xt,gq,cC,eX,cA,420430136,bY],p [bU,d,r,b,f,W,t,i,B,I,b2,w,J,d2,eU,ea] [4,cy,cB,1441224416,547111476,2492721896,bq,en,xt,gq,cC,eX,cA,bI,549944371,bI],p [bU,d,r,b,f,W,t,b3,i,B,I,b2,w,J,eU,fu] [12,df,cU,x3,1641334428,y4,bE,h9,g8,11161313280,qw,cV,g6,cL,743233468,bI],p [bU,d,r,j,b,f,W,t,b3,i,B,I,b2,w,J,gL] [24,603273696,wc,585760824,5539004856,7427124376,11847989736,hh,h9,tq,24394854320,-5491049718,194527008,hW,1060196712,bI],p [bU,d,r,j,b,f,W,t,i,B,I,b2,w,J,dR,fs] [4,cy,cB,2687911504,1441224416,xs,iF,bq,en,y3,gq,cC,eX,cA,gD,bY],p [bU,d,r,j,b,f,t,h,b0,b5,B,I,b2,J,dR,ft] [4,cy,cB,1554234820,1441224416,4496441388,bq,hk,iF,hD,xt,gq,cC,cA,gD,bY],p [bU,d,r,b,f,W,cI,t,i,B,I,b2,w,J,d2,ea] [500,12568202000,27570957000,136157502320,156380033860,234598025060,32996662260,50000,188173677250,509050269680,-114396869125,4052646000,147377011750,22087431500,2687911504,3787800246],p [bU,d,r,j,b,f,t,h,b0,b5,B,I,b2,J,dR,fu] [12,df,cU,xY,3805616308,13489324164,bE,gf,rp,y4,11161313280,qw,cV,cL,h9,bI],p [bU,d,r,j,b,f,W,t,i,B,I,b2,w,J,dR,gL] [24,603273696,wc,585760824,6575118736,7427124376,11847989736,hh,tq,24394854320,-5491049718,194527008,hW,1060196712,h9,bI],p [bU,d,r,b,f,cI,t,dc,i,B,I,b2,w,J,dT,dU] [4,cy,cB,923039476,1583481356,128000,bq,1197387546,en,4238622700,gq,cC,eX,cA,yz,bY],p [bU,d,r,j,b,f,W,t,b3,i,B,I,b2,w,J,fs] [4,cy,cB,2687911504,lz,xs,iF,bq,gD,en,y3,gq,cC,eX,cA,bY],p [bU,d,r,b,f,W,t,b3,i,bC,B,I,b2,w,J,ft] [4,cy,cB,502737340,547111476,1554234820,bq,gD,1295174350,420430136,xt,gq,cC,968801026,cA,bY],p [bU,d,r,b,f,W,t,i,B,cP,I,b2,w,J,d0,ea] [44,1106001776,2426244216,11709013056,6460721248,21721314516,4400,16559283598,41146062866,3923208014,-10066924483,356632848,12969177034,1943693972,bK,414445552],p [bU,d,r,b,f,W,t,b3,i,bC,B,I,b2,w,J,fu] [12,df,cU,2026268960,1641334428,xY,bE,h9,4144551520,743233468,11161313280,qw,cV,3165431548,cL,bI],p [bU,d,r,j,b,f,W,t,i,B,I,b2,w,J,ds,ea] [20,q0,w1,2171819075,4615837380,7916126780,9873324780,2000,7526947090,21192473500,-4575874765,ws,5895080470,yK,fP,181319929],p [bU,d,r,j,b,f,W,cI,t,d1,co,B,I,b2,cN,J] [4,cy,cB,2579086420,1629858258,8794516804,193417225,xD,bq,rh,1097422763,7844140424,zt,cC,qb,cA],p [bU,d,r,j,b,f,W,cI,d1,co,B,I,b2,cN,A,bt] [4,cy,cB,2579086420,1629858258,8794516804,193417225,xD,rh,1097422763,7844140424,zt,cC,qb,bq,cA],p [bU,d,r,b,W,t,d1,co,bC,B,fV,cP,bw,bF,cN,V] [4,cy,cB,720772267,144300658,bq,rh,188336772,1818171982,j5,xD,3537288978,zt,cC,qb,cA],p [bU,d,r,b,f,t,dc,co,B,fV,cP,bw,bF,cf,cN,V] [12,df,cU,4361141406,5557506506,bE,2631726579,3292268289,13119399319,dj,7833113681,-3859334539,cV,rh,rl,cL],p [bU,d,r,z,b,t,b3,h,b0,bu,b5,bw,bF,cf,dr,V] [12,df,cU,1809761944,8494463184,bE,12715484100,gf,rp,8833302396,y4,-5794881649,cV,dV,qS,cL],p [bU,d,r,j,b,f,W,t,b3,i,B,bw,bF,w,dS,V] [4,cy,cB,356655274,lz,xs,iF,bq,gD,en,y3,gq,cC,eX,bY,cA],p [bU,d,r,z,b,f,t,b3,h,b0,b5,B,bw,bF,d2,V] [4,cy,cB,yz,1959281356,2424213628,bq,dj,hk,lc,lc,1648210000,gq,cC,bY,cA],p [bU,d,r,f,cI,t,dc,i,bC,B,bw,bF,w,dT,dU,V] [4,cy,cB,1583481356,128000,bq,274348070,1043869680,923039476,4238622700,gq,cC,717496356,yz,bY,cA],p [bU,d,r,z,b,t,b3,h,b0,bu,b5,bw,bF,cf,d0,V] [60,gw,f1,7859671810,63876798300,d7,56442593040,f3,14078266140,44166511980,29619974340,-13515615415,eQ,42401776,713482746,eM],p [bU,d,r,z,b,t,b3,h,b0,bu,b5,B,bw,bF,ds,V] [4,cy,cB,1129007278,2643409368,bq,3626398580,hk,iF,1720241892,hD,612096120,gq,cC,bY,cA],p [bU,d,r,j,b,f,W,cI,t,d1,co,B,bz,bG,cN,V] [4,cy,cB,2579086420,1629858258,8794516804,193417225,xD,bq,rh,1097422763,7844140424,1257087437,cC,qb,cA],p [bU,d,r,j,b,f,cI,t,co,B,fV,bz,bG,cf,cN,V] [24,603273696,wc,15666227362,8722282812,52974374052,2631726579,hh,6584536578,47168479158,476615061,7718669078,194527008,44036114,ew,1060196712],p [bU,d,r,z,b,t,b3,h,b0,bu,b5,bz,bG,cf,dr,V] [12,df,cU,1809761944,8494463184,bE,12715484100,gf,rp,8833302396,y4,5794881649,cV,dV,qS,cL],p [bU,d,r,b,f,t,b3,i,b5,B,cP,bz,bG,w,dS,V] [4,cy,cB,lz,2942142568,bq,gD,566838342,iF,4497459170,1295206350,tu,cC,240465018,bY,cA],p [bU,d,r,z,b,f,t,b3,h,b0,b5,B,bz,bG,d2,V] [4,cy,cB,yz,1959281356,2424213628,bq,dj,hk,lc,lc,1648210000,tu,cC,bY,cA],p [bU,d,r,b,f,W,t,dc,i,B,bz,bG,w,dT,dU,V] [4,cy,cB,lz,1583225356,iw,bq,1197515546,en,4238494700,tu,cC,eX,yA,bY,cA],p [bU,d,r,z,b,t,b3,h,b0,bu,b5,bz,bG,cf,d0,V] [60,gw,f1,7859671810,63876798300,d7,56442593040,f3,14078266140,44166511980,29619974340,13515615415,eQ,42401776,713482746,eM]]
@[reducible] def c19:List FQ.C:=[p [bU,d,r,z,b,t,b3,h,b0,bu,b5,B,bz,bG,ds,V] [4,cy,cB,1129007278,2643409368,bq,3626398580,hk,iF,1720241892,hD,612096120,tu,cC,bY,cA],p [bj,l,z,b,bc,c,o,e,g,h,i,bW,ba,A,cv,bP,dt] [1,55141914,1423754679,2134040658,1723441007,1,1,bD,bI,40786460,40806871,671080967,25136404,971967361,8105292,752694710,44174863],p [bj,l,z,b,bc,c,o,e,g,i,M,ba,A,cv,bP,lP,U] [12,cU,oa,t0,oE,er,er,bE,g5,gf,hW,df,17032256068,cV,i2,140982611,cL],p [bj,l,z,b,bc,c,o,e,g,i,M,ba,A,I,bm,bP,U] [12,cU,oa,t0,oE,er,er,bE,g5,gf,hW,df,17032256068,fE,cV,i2,cL],p [bj,l,z,b,bc,c,o,e,g,i,M,I,bm,bP,bH,bv,U] [12,cU,oa,t0,oE,er,er,bE,g5,gf,hW,fE,cV,i2,17032256068,zE,cL],p [bj,l,z,b,bc,c,o,e,g,i,M,I,bm,bP,cD,cE,U] [12,cU,oa,t0,oE,er,er,bE,g5,gf,hW,fE,cV,i2,-16931710452,cy,cL],p [bj,l,z,b,c,o,e,g,i,M,y,I,bm,bP,e6,dP,U] [12,cU,19954956196,t0,er,er,bE,g5,gf,hW,oE,fE,cV,i2,16730619220,df,cL],p [bj,z,b,bc,c,o,e,g,i,M,ba,dg,da,jz,gE,N,U] [12,11769460468,16829432380,oE,er,er,bE,g5,gf,hW,df,6401064708,5315595680,140982611,cV,cU,cL],p [bj,d,b,e,g,h,dc,bW,bC,h5,D,eS,bZ,dE,b9,qp] [1,25136404,1081680622,bD,bI,qb,671080970,21000,752673709,-397097013,558558463,55141914,8105292,44174863,ww,671059970],p [bj,d,z,f,c,o,e,g,h,b8,D,eS,bZ,dE,zf,bb,gJ] [2,50272808,oA,2248220694,397118013,397118013,b4,bY,163186662,1026657666,1117116926,lU,o8,qe,gB,en,602576375],p [bj,d,z,c,o,e,g,h,dc,b8,D,eS,bZ,dE,b9,bb,gl] [6,eJ,2684197880,cY,cY,b6,bK,ew,5858330194,fE,xn,es,ev,ep,ip,g8,6979766166],p [bj,d,z,b,e,g,bW,co,h5,D,eS,bZ,dE,b9,Ae,dQ] [1,25136404,1423754679,410599652,bD,bI,671080970,yy,273962957,558558463,55141914,8105292,44174863,ww,1423775679,qb],p [bj,d,z,b,c,o,e,g,h,b8,D,eS,bZ,dE,cO,bb,Af] [6,eJ,2684197880,6979766166,cY,cY,b6,bK,ew,fE,xn,es,ev,ep,ip,g8,5858330194],p [bj,d,l,z,b,c,o,e,g,D,cb,V,bA,bb,b9,dQ,eT] [12,df,cU,5368395760,13959532332,er,er,bE,g5,6702701556,fE,cV,cL,tq,9943996612,gf,i2],p [bj,l,z,b,e,i,bM,bv,J,bo,b9,w,gM,At,Au,tN] [2,lU,oA,lh,b4,yy,1066844118,-50272808,o8,qe,j5,e3,794236026,2053315332,547925914,bY],p [bJ,d,r,b,t,b3,i,M,eD,bu,b5,I,b2,w,J,dr] [3,hZ,i8,1488136708,br,oJ,482980494,115283841,bI,3487518882,lx,zv,iD,819945405,iq,oJ],p [bJ,d,r,j,b,f,W,t,b3,i,B,I,b2,w,J,dS] [2,ck,bX,125096405,jo,r2,hP,b4,hI,el,rr,f9,ch,e3,cg,bI],p [bJ,d,r,j,b,W,t,b3,i,B,cP,I,b2,w,J,fs] [2,ck,bX,430092473,jo,hP,b4,hI,el,1982469481,860632047,f9,ch,e3,cg,bI],p [bJ,d,r,b,f,W,t,b3,i,B,I,b2,w,J,eU,ft] [2,ck,bX,jo,167093274,ht,b4,hI,el,1806987648,f9,ch,e3,cg,263446300,bI],p [bJ,d,r,b,f,W,t,i,B,I,b2,w,J,d2,eU,ea] [4,qL,rg,1547686880,334186548,2599184360,bq,hf,3613975296,-892873978,qD,eX,t9,bI,656406835,bI],p [bJ,d,r,b,f,W,t,b3,i,B,I,b2,w,J,eU,fu] [12,j6,ix,3088889820,1002559644,6243382260,bE,h9,ll,10841925888,zC,ik,g6,ib,1062620860,bI],p [bJ,d,r,b,f,W,t,b3,i,B,I,b2,w,J,eU,gL] [24,ym,wb,6177779640,6149574808,12486764520,hh,h9,yQ,23756079536,zJ,yi,hW,xz,53013960,bI],p [bJ,d,r,j,b,f,W,t,i,B,I,b2,w,J,dR,fs] [2,ck,bX,1290724520,773843440,r2,hP,b4,el,rr,f9,ch,e3,cg,hI,bI],p [bJ,d,r,b,f,W,t,i,bC,B,I,b2,w,J,dR,ft] [2,ck,bX,510397140,167093274,777117410,b4,647587175,263446300,1806987648,f9,ch,457784897,cg,hI,bI],p [bJ,d,r,b,f,W,cI,t,i,B,I,b2,w,J,d2,ea] [50,1439412650,2731103900,14094831320,14679841210,23300108810,3938441010,5000,19482758125,50425945880,-11160924725,1372809800,14737701175,834426050,258144904,389426271],p [bJ,d,r,b,f,W,t,i,bC,B,I,b2,w,J,dR,fu] [12,j6,ix,3062382840,1002559644,xY,bE,4144551520,1062620860,10841925888,zC,ik,3005737852,ib,h9,bI],p [bJ,d,r,b,f,W,t,i,bC,B,I,b2,w,J,dR,gL] [24,ym,wb,7160879560,6149574808,12433750560,hh,9325216920,53013960,23756079536,zJ,yi,7047589584,xz,h9,bI],p [bJ,d,r,b,f,cI,t,dc,i,B,I,b2,w,J,dT,dU] [2,ck,bX,514750970,685278214,iw,b4,651925005,el,2066080118,f9,ch,e3,cg,oO,bI],p [bJ,d,r,j,b,f,W,t,b3,i,B,I,b2,w,J,fs] [2,ck,bX,1290724520,jo,r2,hP,b4,hI,el,rr,f9,ch,e3,cg,bI],p [bJ,d,r,b,f,W,t,b3,i,bC,B,I,b2,w,J,ft] [2,ck,bX,251368670,167093274,777117410,b4,hI,647587175,263446300,1806987648,f9,ch,457784897,cg,bI],p [bJ,d,r,b,f,W,t,i,B,cP,I,b2,w,J,d0,ea] [22,633341566,1201685716,6440050080,3230360624,11446200810,2200,8572413575,20573031433,1376060455,-4910806879,604036312,6484588517,367147462,fP,207222776],p [bJ,d,r,b,f,W,t,b3,i,bC,B,I,b2,w,J,fu] [12,j6,ix,2026268960,1002559644,xY,bE,h9,4144551520,1062620860,10841925888,zC,ik,3005737852,ib,bI]]
@[reducible] def c20:List FQ.C:=[p [bJ,d,r,b,f,W,t,b3,i,bC,B,I,b2,w,J,gL] [24,ym,wb,6124765680,6149574808,12433750560,hh,h9,9325216920,53013960,23756079536,zJ,yi,7047589584,xz,bI],p [bJ,d,r,j,b,f,W,t,i,B,I,b2,w,J,ds,ea] [20,575765060,1092441560,1639506755,5148149700,6851502140,10405637100,2000,7793103250,20660161180,-4464369890,549123920,5895080470,333770420,fP,181319929],p [bJ,d,r,b,b3,i,M,eD,bu,b5,I,b2,w,A,bt,dr] [3,hZ,i8,1488136708,oJ,482980494,115283841,bI,3487518882,lx,zv,iD,819945405,br,iq,oJ],p [bJ,d,r,j,b,f,W,b3,i,B,I,b2,w,A,bt,dS] [2,ck,bX,125096405,jo,r2,hP,hI,el,rr,f9,ch,e3,b4,cg,bI],p [bJ,d,r,z,b,f,b3,h,b0,b5,B,I,b2,A,bt,d2] [2,ck,bX,oO,1032871910,1212106814,yA,fg,hf,hf,770873768,f9,ch,b4,cg,bI],p [bJ,d,r,b,f,cI,dc,i,B,I,b2,w,A,bt,dT,dU] [2,ck,bX,514750970,685278214,iw,651925005,el,2066080118,f9,ch,e3,b4,cg,oO,bI],p [bJ,d,r,z,b,b3,h,b0,eD,bu,b5,I,b2,A,bt,d0] [150,4318237950,8193311700,20392559565,152247409678,139502675280,11052289506,29639363718,132620056,110388798510,74063676570,-32819673895,4118429400,15000,2503278150,1743783441],p [bJ,d,r,z,b,b3,h,b0,bu,b5,B,I,b2,A,bt,ds] [2,ck,bX,564503639,1374935916,1813199290,fg,hP,860120946,ht,252816828,f9,ch,b4,cg,bI],p [bJ,d,r,b,t,d1,co,bC,B,fV,cP,I,b2,b9,cN,J] [4,qL,rg,1095476121,bq,tm,17420498,2133388914,3078433858,xQ,4331586998,zu,qD,736896328,lA,t9],p [bJ,d,r,b,d1,co,bC,B,fV,cP,I,b2,b9,cN,A,bt] [4,qL,rg,1095476121,tm,17420498,2133388914,3078433858,xQ,4331586998,zu,qD,736896328,lA,bq,t9],p [bJ,d,r,j,b,f,W,cI,t,d1,co,B,bw,bF,cN,V] [4,qL,rg,3164629972,2162170578,9859141444,100262569,xQ,bq,tm,1084114955,8376452744,zu,qD,lA,t9],p [bJ,d,r,b,W,t,co,bC,B,fV,cP,bw,bF,cf,cN,V] [12,j6,ix,3638764882,352336519,bE,613643989,5277401752,10340646066,dj,11889416502,-4058587774,ik,tm,ig,ib],p [bJ,d,r,z,b,t,b3,h,b0,bu,b5,bw,bF,cf,dr,V] [3,hZ,i8,532287334,2043768948,br,3099024177,ig,lx,2048631903,1560845565,zv,iD,bI,oJ,iq],p [bJ,d,r,j,b,f,W,t,b3,i,B,bw,bF,w,dS,V] [2,ck,bX,125096405,jo,r2,hP,b4,hI,el,rr,f9,ch,e3,bI,cg],p [bJ,d,r,z,b,f,t,b3,h,b0,b5,B,bw,bF,d2,V] [2,ck,bX,oO,1032871910,1212106814,b4,yA,fg,hf,hf,770873768,f9,ch,bI,cg],p [bJ,d,r,f,cI,t,dc,i,bC,B,bw,bF,w,dT,dU,V] [2,ck,bX,685278214,iw,b4,137174035,521934840,514750970,2066080118,f9,ch,332132562,oO,bI,cg],p [bJ,d,r,z,b,t,b3,h,b0,bu,b5,bw,bF,cf,d0,V] [150,4318237950,8193311700,23708060965,154501950630,15000,137513374440,14235170850,39188007750,102431595150,78042278250,-32819673895,4118429400,132620056,1743783441,2503278150],p [bJ,d,r,z,b,t,b3,h,b0,bu,b5,B,bw,bF,ds,V] [2,ck,bX,564503639,1374935916,b4,1813199290,fg,hP,860120946,ht,252816828,f9,ch,bI,cg],p [bJ,d,r,j,b,f,W,cI,t,d1,co,B,bz,bG,cN,V] [4,qL,rg,3164629972,2162170578,9859141444,100262569,xQ,bq,tm,1084114955,8376452744,1341248926,qD,lA,t9],p [bJ,d,r,j,b,f,cI,t,co,B,fV,bz,bG,cf,cN,V] [24,ym,wb,19206104290,12554931516,59521815588,2991037395,hh,6504689730,50442199926,117304245,8117175548,yi,17420498,e2,xz],p [bJ,d,r,z,b,t,b3,h,b0,bu,b5,bz,bG,cf,dr,V] [3,hZ,i8,532287334,2043768948,br,3099024177,ig,lx,2048631903,1560845565,1412032969,iD,bI,oJ,iq],p [bJ,d,r,b,f,t,b3,i,b5,B,cP,bz,bG,w,dS,V] [2,ck,bX,jo,1471071284,b4,hI,256803555,hP,2195498353,647603175,rR,ch,67001277,bI,cg],p [bJ,d,r,z,b,f,t,b3,h,b0,b5,B,bz,bG,d2,V] [2,ck,bX,oO,1032871910,1212106814,b4,yA,fg,hf,hf,770873768,rR,ch,bI,cg],p [bJ,d,r,b,f,W,t,dc,i,B,bz,bG,w,dT,dU,V] [2,ck,bX,jo,685150214,ij,b4,651989005,el,2066016118,rR,ch,e3,gW,bI,cg],p [bJ,d,r,z,b,t,b3,h,b0,bu,b5,bz,bG,cf,d0,V] [150,4318237950,8193311700,23708060965,154501950630,15000,137513374440,14235170850,39188007750,102431595150,78042278250,32819673895,4118429400,132620056,1743783441,2503278150],p [bJ,d,r,z,b,t,b3,h,b0,bu,b5,B,bz,bG,ds,V] [2,ck,bX,564503639,1374935916,b4,1813199290,fg,hP,860120946,ht,252816828,rR,ch,bI,cg],p [be,l,z,b,c,o,e,g,i,M,ba,A,y,cv,bP,lP,U] [6,cT,10190403026,rq,dv,dv,b6,bK,e2,g6,dZ,8707999592,o9,cS,lq,411971731,cJ],p [be,l,z,b,bc,c,o,e,g,i,M,ba,A,I,bm,bP,U] [6,cT,dD,rq,o9,dv,dv,b6,bK,e2,g6,dZ,8707999592,iC,cS,lq,cJ],p [be,l,z,b,bc,c,o,e,g,i,M,I,bm,bP,bH,bv,U] [6,cT,dD,rq,o9,dv,dv,b6,bK,e2,g6,iC,cS,lq,8707999592,qs,cJ],p [be,l,z,b,bc,c,o,e,g,i,M,I,bm,bP,cD,cE,U] [6,cT,dD,rq,o9,dv,dv,b6,bK,e2,g6,iC,cS,lq,-8650423086,ck,cJ],p [be,l,z,b,c,o,e,g,i,M,y,I,bm,bP,e6,dP,U] [6,cT,10190403026,rq,dv,dv,b6,bK,e2,g6,o9,iC,cS,lq,tk,dZ,cJ],p [be,z,b,bc,c,o,e,g,i,M,ba,dg,da,jz,gE,N,U] [6,5799321140,8787334814,o9,dv,dv,b6,bK,e2,g6,dZ,3221585724,2743206934,411971731,cS,cT,cJ]]
@[reducible] def c21:List FQ.C:=[p [be,d,b,e,g,h,dc,bW,bC,h5,D,eS,bZ,dE,b9,qp] [1,28788253,1055065006,bD,bI,lA,644465354,21000,779289325,-374796038,565719207,54622078,27456196,16688521,ww,644444354],p [be,d,z,f,c,o,e,g,h,b8,D,eS,bZ,dE,zf,bb,gJ] [2,ck,oA,2248220694,rI,rI,b4,bY,fg,1048958641,1131438414,bX,ch,cg,f0,hf,602576375],p [be,d,z,c,o,e,g,h,dc,b8,D,eS,bZ,dE,b9,bb,gl] [3,hZ,1288867708,jq,jq,br,fP,ig,f0,iC,1697157621,i8,iD,iq,2592461617,gT,xr],p [be,d,z,b,e,g,bW,co,h5,D,eS,bZ,dE,b9,Ae,dQ] [1,28788253,1423754679,410599652,bD,bI,644465354,el,269648316,565719207,54622078,27456196,16688521,ww,1423775679,lA],p [be,d,z,b,c,o,e,g,h,b8,D,eS,bZ,dE,cO,bb,Af] [3,hZ,1288867708,xr,jq,jq,br,fP,ig,iC,1697157621,i8,iD,iq,2592461617,gT,f0],p [be,d,l,z,b,c,o,e,g,D,cb,V,bA,bb,b9,dQ,eT] [6,dZ,cT,2577735416,7139459862,dv,dv,b6,bK,xo,iC,cS,cJ,ll,ir,e2,lq],p [be,d,l,z,b,c,o,e,g,h,D,cb,V,bA,bb,b9,zi] [6,dZ,cT,dD,7139459862,dv,dv,b6,bK,e2,xo,iC,cS,cJ,ll,ir,lq],p [be,l,z,b,e,i,bM,bv,J,bo,b9,w,gM,At,Au,tN] [2,bX,oA,lh,b4,el,tY,tS,ch,cg,j5,e3,749634076,2097917282,539296632,bY],p [bV,d,r,b,c,t,b3,i,M,eD,bu,b5,I,b2,w,J,dr] [4,i5,hF,1860307356,i3,bq,xP,646832852,286304580,34693832,4802908908,917985620,-1942714595,im,1325115660,i9,xP],p [bV,d,r,j,b,f,W,c,t,b3,i,B,I,b2,w,J,dS] [2,dm,du,191548540,jb,wA,jk,dL,b4,gV,e4,x6,gp,dx,gY,dC,de],p [bV,d,r,j,b,W,c,t,b3,i,B,cP,I,b2,w,J,fs] [2,dm,du,432071358,jb,jk,dL,b4,gV,e4,1991499922,930394012,gp,dx,gY,dC,de],p [bV,d,r,b,f,W,c,t,b3,i,B,I,b2,w,J,eU,ft] [2,dm,du,jb,xc,yT,dL,b4,gV,e4,oh,gp,dx,gY,dC,198757070,de],p [bV,d,r,b,f,W,c,t,i,B,I,b2,w,J,d2,eU,ea] [2,dm,du,645022976,xc,1239604030,dL,b4,e4,oh,gp,dx,gY,dC,hc,263808005,hc],p [bV,d,r,b,f,W,c,t,b3,i,B,I,b2,w,J,eU,fu] [2,dm,du,jb,xc,yT,dL,b4,r3,e4,oh,gp,dx,gY,dC,112022490,rQ],p [bV,d,r,j,b,f,W,c,t,b3,i,B,I,b2,w,J,gL] [4,i5,hF,122893340,769638472,1293007808,om,i3,bq,r3,1499807770,4109096268,-915440528,im,1345438610,i9,rQ],p [bV,d,r,j,b,f,W,c,t,i,B,I,b2,w,J,dR,fs] [2,dm,du,1362465370,645022976,wA,jk,dL,b4,e4,x6,gp,dx,gY,dC,gV,de],p [bV,d,r,j,b,f,c,t,h,b0,b5,B,I,b2,J,dR,ft] [1,ee,eg,390321610,322511488,1129183082,f2,bD,eP,229496405,489700145,940539487,qu,ey,et,130101870,hc],p [bV,d,r,j,b,f,c,t,h,b0,b5,B,I,b2,J,d2,ea] [2,dm,du,975796025,645022976,2778773644,dL,b4,77184580,yT,1239604030,oh,gp,dx,dC,hc,hc],p [bV,d,r,j,b,f,c,t,h,b0,b5,B,I,b2,J,dR,fu] [2,dm,du,867377800,558288396,2258366164,dL,b4,77184580,jk,yT,oh,gp,dx,dC,r3,rQ],p [bV,d,r,j,b,f,W,c,t,i,B,I,b2,w,J,dR,gL] [4,i5,hF,122893340,943107632,1293007808,om,i3,bq,1499807770,4109096268,-915440528,im,1345438610,i9,r3,rQ],p [bV,d,r,f,cI,c,t,dc,i,bC,B,I,b2,w,J,dT,dU] [2,dm,du,820101064,iw,dL,b4,204243444,557526267,384755236,2141346714,gp,dx,480341687,dC,390273610,de],p [bV,d,r,j,b,f,W,c,t,b3,i,B,I,b2,w,J,fs] [2,dm,du,1362465370,jb,wA,jk,dL,b4,gV,e4,x6,gp,dx,gY,dC,de],p [bV,d,r,b,f,W,c,t,b3,i,bC,B,I,b2,w,J,ft] [1,ee,eg,93031083,149782792,390321610,f2,bD,130101870,325262675,99378535,940539487,qu,ey,286670385,et,hc],p [bV,d,r,b,f,W,c,t,i,B,cP,I,b2,w,J,d0,ea] [22,858554092,1224476044,5013622816,3244413384,10773403190,730394346,2200,8248942735,20666464694,2107033940,-5034922904,217889958,7399912355,915494954,dB,wK],p [bV,d,r,b,f,W,c,t,b3,i,bC,B,I,b2,w,J,fu] [2,dm,du,272796746,xc,867377800,dL,b4,r3,693892640,112022490,oh,gp,dx,616708060,dC,rQ],p [bV,d,r,j,b,f,W,c,t,i,B,I,b2,w,J,ds,ea] [10,il,lp,1152895505,1924096180,4099865320,4897001450,331997430,gr,3749519425,10706413570,-2288601320,lC,3363596525,lk,39030561,91071309],p [bV,d,r,j,f,W,cI,c,t,d1,co,b5,B,I,b2,cN,J] [2,dm,du,214862159,2429575826,329483298,129225328,dL,b4,oH,618714495,34708665,x5,zI,dx,19296145,dC],p [bV,d,r,j,f,W,cI,c,d1,co,b5,B,I,b2,cN,A,bt] [2,dm,du,214862159,2429575826,329483298,129225328,dL,oH,618714495,34708665,x5,zI,dx,19296145,b4,dC],p [bV,d,r,f,W,c,t,d1,bC,b5,B,fV,cP,bw,bF,cN,V] [4,i5,hF,1524845036,557153413,i3,bq,65489206,1237428990,688131825,3536883057,258450656,1768966491,-911934360,im,eP,i9],p [bV,d,r,f,c,t,b0,bC,b5,B,fV,cP,bw,bF,cf,cN,V] [6,eZ,dy,3728030086,eY,b6,885589767,1070273013,1867927857,5189975732,f6,2768798590,-1498879952,dz,oH,t6,dk],p [bV,d,r,z,b,c,t,b3,h,b0,bu,b5,bw,bF,cf,dr,V] [4,i5,hF,581041220,2736407080,i3,bq,4282565428,wq,917985620,3007583568,om,-1942714595,im,34693832,xP,i9],p [bV,d,r,j,b,f,W,c,t,b3,i,B,bw,bF,w,dS,V] [2,dm,du,191548540,jb,wA,jk,dL,b4,gV,e4,x6,gp,dx,gY,de,dC]]
@[reducible] def c22:List FQ.C:=[p [bV,d,r,z,b,f,c,t,b3,h,b0,b5,B,bw,bF,d2,V] [1,ee,eg,195136805,452613358,608775602,f2,bD,390305610,eP,e4,e4,420132007,qu,ey,hc,et],p [bV,d,r,f,cI,c,t,i,bC,b5,B,bw,bF,w,dT,dU,V] [2,dm,du,1228587952,iw,dL,b4,353282823,384755236,204243444,2141346714,gp,dx,276098243,390273610,de,dC],p [bV,d,r,z,b,c,t,b3,h,b0,bu,b5,bw,bF,cf,d0,V] [br,11707555800,16697400600,37574375365,313297421430,9959922900,30000,285170110290,11577687000,68848921500,225568767600,146910043500,-67655284870,2971226700,200550946,3602229681,12484022100],p [bV,d,r,z,b,c,t,b3,h,b0,bu,b5,B,bw,bF,ds,V] [1,ee,eg,283504927,624448976,f2,bD,910713090,eP,229496405,432039358,489700145,159928267,qu,ey,hc,et],p [bV,d,r,j,b,f,W,cI,c,t,d1,b5,B,bz,bG,cN,V] [2,dm,du,833576654,618714495,3667004816,329483298,129225328,dL,b4,oH,653423160,x5,455967180,dx,19296145,dC],p [bV,d,r,j,b,f,W,c,t,f8,b5,B,bz,bG,cf,cN,V] [6,eZ,dy,2181172810,1070273013,11011532952,587625780,eY,b6,f6,789352650,9519996762,1498879952,dz,oH,t6,dk],p [bV,d,r,z,b,c,t,b3,h,b0,bu,b5,bz,bG,cf,dr,V] [4,i5,hF,581041220,2736407080,i3,bq,4282565428,wq,917985620,3007583568,om,1942714595,im,34693832,xP,i9],p [bV,d,r,b,f,c,t,b3,i,b5,B,cP,bz,bG,w,dS,V] [2,dm,du,jb,1477690944,dL,b4,gV,290911075,jk,2271352584,650541350,457720264,dx,213726495,de,dC],p [bV,d,r,z,b,f,c,t,b3,h,b0,b5,B,bz,bG,d2,V] [1,ee,eg,195136805,452613358,608775602,f2,bD,390305610,eP,e4,e4,420132007,228860132,ey,hc,et],p [bV,d,r,b,f,W,c,t,dc,i,B,bz,bG,w,dT,dU,V] [2,dm,du,jb,819973064,ij,dL,b4,589062680,e4,2141282714,457720264,dx,gY,390305610,de,dC],p [bV,d,r,z,b,c,t,b3,h,b0,bu,b5,bz,bG,cf,d0,V] [br,11707555800,16697400600,37574375365,313297421430,9959922900,30000,285170110290,11577687000,68848921500,225568767600,146910043500,67655284870,2971226700,200550946,3602229681,12484022100],p [bV,d,r,z,b,c,t,b3,h,b0,bu,b5,B,bz,bG,ds,V] [1,ee,eg,283504927,624448976,f2,bD,910713090,eP,229496405,432039358,489700145,159928267,228860132,ey,hc,et],p [bi,l,b,bc,gN,c,o,e,g,h,M,ba,A,y,cv,bP,dt] [1,eg,1360631479,680311735,680335738,33199746,3,bD,de,eP,e4,ee,977389709,xf,ey,749903888,et],p [bi,l,j,b,c,o,e,g,i,M,ba,A,y,cv,bP,lP,U] [6,dy,tp,r7,qY,o0,b6,gR,iW,rL,eZ,8585681206,ts,dz,js,90487427,dk],p [bi,l,j,b,c,o,e,g,i,M,ba,A,y,I,bm,bP,U] [6,dy,tp,r7,qY,o0,b6,gR,iW,rL,eZ,8585681206,ts,h0,dz,js,dk],p [bi,l,j,b,c,o,e,g,i,M,y,I,bm,bP,bH,bv,U] [6,dy,tp,r7,qY,o0,b6,gR,iW,rL,ts,h0,dz,js,8585681206,qv,dk],p [bi,l,j,b,c,o,e,g,i,M,y,I,bm,bP,cD,cE,U] [6,dy,tp,r7,qY,o0,b6,gR,iW,rL,ts,h0,dz,js,-8507630834,dm,dk],p [bi,l,j,b,c,o,e,g,i,M,y,I,bm,bP,e6,dP,U] [6,dy,tp,r7,qY,o0,b6,gR,iW,rL,ts,h0,dz,js,8351530090,eZ,dk],p [bi,b,c,e,g,ca,i,M,ba,A,y,z8,dg,jz,gE,N,U] [8,12802460550,1626269438,800,wK,743386854,308738320,4638367586,xh,3180558038,3769315894,o0,7359902574,347428485,79232712,xI,xl],p [bi,d,j,b,c,e,g,h,bW,co,y,b8,eA,D,eS,bZ,dE] [6,eZ,1711960194,5804769087,eY,b6,gR,iW,2370198288,1064612511,94523106,570605398,4005416197,3368659518,dy,dz,dk],p [bi,d,l,j,b,c,e,g,y,D,cb,V,bA,eT,bb,lL,z9] [1,ee,eg,24000,3540775011,f2,bD,de,1731296182,561443253,-98758262,ey,et,1430239632,gY,eP,iy],p [bi,d,l,f,c,o,e,g,y,D,cb,V,bA,eT,bb,lL,za] [10,il,lp,14163436044,7413595452,7081598022,gr,gV,3150005776,5614432530,2553216391,lC,lk,139200276,6727193050,rK,14441436596]]
@[reducible] def c23:List FQ.C:=[p [bs,l,j,b,f,b1,c,o,e,g,h,x,ba,A,go,cv,cp,dt] [12,d8,gC,ls,la,li,lo,lm,d5,eO,hG,ec,dG,wC,443848113,d3,q7,cZ],p [bs,l,j,b,f,b1,c,o,e,g,h,x,ba,A,go,cv,cp,U] [12,d8,gC,ls,la,li,lo,lm,d5,eO,hG,ec,dG,wC,894631953,d3,q7,cZ],p [bs,l,j,b,f,b1,c,o,e,g,h,x,ba,A,I,bm,cp,U] [12,d8,gC,ls,la,li,lo,lm,d5,eO,hG,ec,dG,wC,hd,d3,q7,cZ],p [bs,l,j,b,f,b1,c,o,e,g,h,x,I,bm,cp,bH,bv,U] [12,d8,gC,ls,la,li,lo,lm,d5,eO,hG,ec,hd,d3,q7,wC,-180000000240,cZ],p [bs,l,j,b,f,b1,c,o,e,g,h,x,I,bm,cp,cD,cE,U] [12,d8,gC,ls,la,li,lo,lm,d5,eO,hG,ec,hd,d3,q7,-127056529036,cq,cZ],p [bs,l,j,b,f,b1,c,o,e,g,h,x,I,bm,cp,e6,dP,U] [12,d8,gC,ls,la,li,lo,lm,d5,eO,hG,ec,hd,d3,q7,7056528876,dG,cZ],p [bs,l,b,bc,c,e,h,bg,M,x,ba,A,y,da,e7,gE,bz,U] [4,cs,7959123624,301108384,cK,cu,ej,eG,2531597116,eG,cq,57867452740,3775944092,2430743060,3919579900,ct,728779635,cr],p [bs,l,z,b,c,e,h,bg,M,x,ba,A,y,da,e7,jA,bf,U] [4,cs,301108384,7959123624,cK,cu,ej,eG,2531597116,eG,cq,57867452740,4077052476,2430743060,3919579900,592518591,ct,cr],p [bs,l,z,b,c,e,h,bg,M,x,ba,A,y,da,e7,bL,bm,U] [4,cs,301108384,7959123624,cK,cu,ej,eG,2531597116,eG,cq,57867452740,4077052476,2430743060,3919579900,592518591,ct,cr],p [bs,d,b,c,o,e,g,h,i,M,A,y,b8,N,fp,e8,bO,bA] [6,dN,ox,fe,fb,dO,dX,oR,qa,j1,yD,fG,gx,dJ,hK,dA,hK,dH],p [bs,d,b,c,o,e,g,h,i,M,A,y,b8,N,e8,bO,fp,bA] [6,dN,ox,fe,fb,dO,dX,oR,qa,j1,yD,fG,gx,dJ,dA,hK,hK,dH],p [bs,d,b,c,o,e,g,h,i,M,A,y,b8,fq,bQ,e9,bO,bn] [6,dN,ox,fe,fb,dO,dX,oR,qa,j1,yD,fG,gx,hK,dJ,dA,hK,dH],p [bs,d,b,c,o,e,g,h,i,M,A,y,b8,bQ,e9,bO,fq,bn] [6,dN,ox,fe,fb,dO,dX,oR,qa,j1,yD,fG,gx,dJ,dA,hK,hK,dH],p [bs,d,b,c,o,e,g,h,i,M,y,b8,D,bQ,bZ,bO,fU,bn] [6,dN,ox,fe,fb,dO,dX,oR,qa,j1,fG,gx,3198821010,dJ,dA,hK,hK,dH],p [bs,d,f,b1,c,o,e,g,h,x,A,y,jI,q,bw,N,lF,U] [12,dG,19450264708,5543526572,8656045944,8252893860,d5,eO,hG,ec,10357729692,gC,8253002040,-8377685856,2954015493,d8,d3,cZ],p [bs,d,l,bc,b1,c,e,g,i,x,A,y,q,cb,V,bA,qj,gl] [24,360000000480,1233342792,30136142152,5847679972,806304168,360000240000,605124336,4520281032,2654797880,4209671664,7466081856,-8502477852,3844753431,272522088,901567680,24758465220,79653505312],p [bs,d,l,j,b,c,e,g,h,y,q,D,cb,V,bA,eT,bb,jJ] [4,cq,cs,2787665068,13718050532,cK,cu,eG,ej,ta,hj,7551209796,zF,ct,cr,8252821740,ec,hj],p [bs,d,l,j,b,c,o,e,g,h,A,y,q,cb,V,bA,bb,hq] [4,cq,cs,1137100720,2164100096,wy,wv,cu,eG,ej,wQ,107246256,qt,xF,ct,cr,ec,2242361816]]
@[reducible] def c24:List FQ.C:=[p [bs,d,l,j,b,c,o,e,g,ca,M,A,q,cb,V,bA,dQ,eB] [4,cq,cs,qM,2056853840,wy,wv,cu,eG,2726913028,107246256,wQ,qt,xF,ct,cr,ej,2242361816],p [bs,d,j,b,f,b1,c,o,e,g,h,x,A,q,hr,N,J,bo] [12,dG,gC,ls,la,li,lo,lm,d5,eO,hG,ec,7056528876,-6727085448,hd,d8,d3,cZ],p [bs,d,l,f,c,o,e,g,h,b0,x,A,y,q,cG,bt,bn,qk] [4,cq,cs,11082264440,2885348648,2750964620,cu,eG,ej,13796528612,5543562632,8954577924,qM,-5543562632,984671831,ct,cr,5502001360],p [bs,d,l,j,b,c,e,g,h,q,D,cG,bt,bn,h3,b9,bb,jK] [4,cq,cs,qM,7008546884,cK,cu,eG,ej,hj,7551209796,zF,ct,cr,8252821740,ta,ec,hj],p [bs,d,l,f,c,o,e,g,h,A,y,q,bt,bn,h3,bb,i0,lG] [1,15000000020,51389283,1384675452,721337162,687741155,15000010000,25213514,188345043,269300819,311086744,-401218827,11355087,37565320,593843322,708539821,401218827,984671831],p [bs,d,l,j,b,c,e,g,h,A,q,cG,bt,bn,b9,bb,i0,ql] [8,120000000160,411114264,2488693952,14017093768,268768056,120000080000,201708112,1506760344,1403223888,-2834159284,1281584477,90840696,300522560,13419007296,5668318568,ec,8252821740],p [bs,d,l,j,b,c,o,e,g,ca,A,q,cG,bt,bn,b9,dQ,eB] [4,cq,cs,qM,2056853840,wy,wv,cu,eG,ec,wQ,qt,xF,ct,cr,107246256,ej,2242361816],p [bs,d,l,b,c,o,e,g,h,A,y,q,cG,bt,bn,cO,eC,bb] [4,cq,cs,3301200816,wy,wv,cu,eG,ej,wQ,qM,qt,xF,ct,cr,-1137100720,qt,ec],p [bs,d,j,b,c,e,bg,x,y,b7,q,bk,D,bp,N,bf,gG,bl] [12,dG,849749896,5608525134,hm,d5,176998806,2415614744,9466427672,5778321024,15724163944,2061617132,14732685812,-2782062669,d8,d3,125563362,cZ],p [bs,d,z,f,b1,c,e,i,q,bk,D,bp,N,bf,w,cc,bl,gH] [4,cq,3157585288,12852943184,hS,cK,cu,gu,-164199360,xT,1804148620,h7,cs,ct,lu,dl,cr,4401932264],p [bs,d,c,e,i,y,q,D,bp,N,bf,w,db,cc,bl,cd,b9,yX] [124,1860000002480,4165904868,1860001240000,43929468902,15563162620,180582798334,427274564208,-67550390569,6372271092,1408030788,20574683570,125147532614,5543526572,4658099680,102135938978,192431450468,7960577408],p [bs,d,j,b,c,e,i,q,D,bp,N,bf,w,db,bl,cd,b9,yY] [4,cq,4078506260,7008546884,cK,cu,gu,1354665614,4841878568,zF,cs,ct,lu,1354665614,cr,4188824898,ta,eG],p [bs,d,b,c,e,h,y,q,D,bp,N,bf,cc,bl,cd,cO,eC,bb] [4,cq,16404861544,cK,cu,ej,11514249836,4726412348,11585372036,h7,cs,ct,dl,cr,10269902860,-4804746188,4222142068,ec],p [bs,d,b,c,e,i,b7,q,D,bp,N,bf,w,gI,dq,bl,b9,cd] [36,540000000720,18760737256,1209456252,540000360000,12753716778,18717669564,51614576172,47551400148,-8055726831,1850014188,408783132,5973295230,6372255248,453843252,1352351520,75834653120,7353703476],p [bs,d,j,f,c,e,i,y,b7,q,D,bp,N,bf,w,cQ,cR,bl] [12,dG,12169135432,922279200,hm,d5,io,21050790144,11907541756,31758579936,22284634868,-4198053117,d8,d3,l6,5476856172,eO,cZ],p [bs,d,l,j,b,c,e,bg,x,y,b7,q,bk,D,bL,cW,gG,U] [12,dG,d8,849749896,5608525134,hm,d5,176998806,2415614744,9466427672,5778321024,15724163944,2061617132,14732685812,2782062669,d3,125563362,cZ],p [bs,d,l,j,b,f,c,e,i,q,bk,D,bL,cW,w,db,cc,U] [12,dG,d8,1336517584,6798455608,11365007120,hm,d5,io,3909334184,7873379516,wh,x1,d3,l6,2396523344,dX,cZ],p [bs,d,l,b,c,e,i,y,b7,q,bk,dh,D,bL,cW,w,dq,U] [12,dG,d8,5109351512,hm,d5,io,3103942592,299518992,-614253864,5012547508,2561313016,wh,x1,d3,l6,dX,cZ],p [bs,d,l,j,f,c,e,i,y,b7,q,D,bL,cW,w,cQ,cR,U] [12,dG,d8,12169135432,922279200,hm,d5,io,21050790144,11907541756,31758579936,22284634868,4198053117,d3,l6,5476856172,eO,cZ],p [bs,d,l,j,b,c,e,bg,x,y,b7,q,bk,D,bm,cX,gG,U] [12,dG,d8,849749896,5608525134,hm,d5,176998806,2415614744,9466427672,5778321024,15724163944,2061617132,14732685812,d3,2782062669,125563362,cZ],p [bs,d,l,j,b,f,c,e,i,q,bk,D,bm,cX,w,db,cc,U] [12,dG,d8,1336517584,6798455608,11365007120,hm,d5,io,3909334184,7873379516,wh,d3,x1,l6,2396523344,dX,cZ],p [bs,d,l,b,c,e,i,y,q,bk,dh,D,bm,cX,w,gI,dq,U] [12,dG,d8,4959592016,hm,d5,io,2654664104,-1512810840,5162307004,2711072512,wh,d3,x1,l6,149759496,dX,cZ],p [bs,d,l,j,f,c,e,i,y,b7,q,D,bm,cX,w,cQ,cR,U] [12,dG,d8,12169135432,922279200,hm,d5,io,21050790144,11907541756,31758579936,22284634868,d3,4198053117,l6,5476856172,eO,cZ],p [bs,l,j,b,c,o,e,g,h,b0,x,b7,q,bk,bM,bv,J,bo] [42,2158349886,18006203368,28821612660,9618052353,8207020059,zR,1058967588,7910491806,19201782702,16320151728,4940560120,zw,5325389085,-630367436986,-630000000840,476913654,1577743440],p [bs,l,j,b,c,o,e,g,h,b0,x,b7,q,bk,cD,cE,J,bo] [42,2158349886,18006203368,28821612660,9618052353,8207020059,zR,1058967588,7910491806,19201782702,16320151728,4940560120,zw,5325389085,-420367436706,210000000280,476913654,1577743440],p [bs,l,j,b,c,o,e,g,h,b0,x,b7,q,bk,e6,dP,J,bo] [42,2158349886,18006203368,28821612660,9618052353,8207020059,zR,1058967588,7910491806,19201782702,16320151728,4940560120,zw,5325389085,367436146,630000000840,476913654,1577743440],p [bB,l,bS,j,b,f,b1,c,o,e,g,h,x,ba,A,go,zW,cp] [60,l0,ot,l8,lb,jV,l5,24064207488,26085492408,lr,iN,lB,ha,qc,45716625888,2430011409,l3,30195364644],p [bB,l,bS,j,b,f,b1,c,o,e,g,h,x,ba,A,I,jM,cp] [60,l0,ot,l8,lb,jV,l5,24064207488,26085492408,lr,iN,lB,ha,qc,45716625888,7585151469,l3,30195364644],p [bB,l,bS,b,bc,ce,e,bg,i,M,x,ba,y,dg,da,e7,jA,bA] [4,e5,dY,10183212276,3710630996,fd,e1,fT,gb,671371256,fT,dK,2493902172,978273560,909136952,4402890012,563642289,dW],p [bB,l,bS,b,bc,ce,e,bg,i,M,x,ba,y,dg,da,e7,bL,jM] [4,e5,dY,10183212276,3710630996,fd,e1,fT,gb,671371256,fT,dK,2493902172,978273560,909136952,4402890012,563642289,dW],p [bB,d,b,c,o,e,g,h,i,M,A,y,b8,N,iG,fp,zX,bO] [2,j0,1068060784,rv,oM,iV,fj,61941933,267043211,609421474,2593104968,yu,iS,jj,jx,qd,jr,qd],p [bB,d,b,c,o,e,g,h,i,M,A,y,b8,fq,bQ,fr,zY,bO] [2,j0,1068060784,rv,oM,iV,fj,61941933,267043211,609421474,2593104968,yu,iS,qd,jj,jx,jr,qd]]
@[reducible] def c25:List FQ.C:=[p [bB,d,b,c,o,e,g,h,i,M,A,y,b8,AE,bQ,zZ,z2,bO] [2,j0,1068060784,rv,oM,iV,fj,61941933,267043211,609421474,2593104968,yu,iS,qd,jj,jx,jr,qd],p [bB,j,b,c,o,e,g,h,co,ba,y,b8,eA,jE,AY,bH,AZ,bO] [2,586785986,1079378528,rv,oM,iV,fj,ry,571753948,j0,155645964,iS,598103730,jj,jx,526188380,jr,253831290],p [bB,d,bS,f,b1,c,o,e,g,h,x,A,y,jI,q,bw,N,B0] [12,i7,hO,20595135284,5491126024,8290979272,8695236256,hA,rx,1973910864,gz,10984670344,4454591700,8695344436,-7778141816,3256099181,hJ,hL],p [bB,d,l,bS,bc,b1,ce,e,g,i,x,A,y,q,cb,U,qj,gl] [3,409198152,686505,122303427,3875437579,614862118,101064246,30000,74925990,493477716,242768804,572358522,1113647925,-857630922,542291901,85919001,3260686551,10295800525],p [bB,d,l,bS,j,b,ce,e,g,h,y,q,D,cb,U,eT,bb,jJ] [4,dK,e5,dY,3204222292,14051425772,fd,e1,fT,gb,yo,xj,7932019440,-363839649,dW,ly,gz,xj],p [bB,d,l,bS,j,b,c,o,e,g,h,A,y,q,cb,U,bb,hq] [20,oy,rU,ti,7325947324,10064741548,th,ly,200000,jn,rz,qN,98372176,lQ,rm,t5,ha,tU],p [bB,d,l,bS,j,b,c,o,e,g,ca,M,A,q,cb,U,dQ,eB] [20,oy,rU,ti,yv,9966369372,th,ly,200000,jn,11336706784,98372176,qN,lQ,rm,t5,rz,tU],p [bB,d,b,c,e,g,h,A,cx,q,hr,N,iG,bl,B4,b9,bb,B5] [2,j0,401112006,1534660922,iV,fj,ry,840101538,801018543,-801018543,218589447,jj,jx,jr,1885939846,283828700,iL,1543450493],p [bB,d,j,b,c,o,e,g,ca,A,q,hr,N,iG,bl,b9,dQ,eB] [20,oy,yv,9966369372,th,ly,200000,jn,ha,qN,lQ,rm,rU,ti,t5,98372176,rz,tU],p [bB,d,b,ce,e,h,bg,y,q,D,hr,N,iG,bl,cO,eC,bb,A2] [4,dK,16256634864,fd,e1,gb,fT,12277955756,4402890012,10329651120,-563642289,e5,dY,dW,-5302150012,4302988692,gz,10693190536],p [bB,d,l,f,b1,c,o,e,g,h,x,A,y,q,cG,fr,bn,qk] [12,i7,hJ,20595135284,14186470460,8290979272,8695236256,hA,rx,1973910864,gz,28375359216,4454591700,-16473486252,3256099181,hO,hL,17390688872],p [bB,d,l,j,b,ce,e,g,h,q,D,cG,fr,bn,h3,b9,bb,jK] [4,dK,e5,1484863900,7075620028,fd,e1,fT,gb,xj,7932019440,-363839649,dY,dW,ly,yo,gz,xj],p [bB,d,l,j,b,ce,e,g,h,A,q,cG,fr,bn,b9,bb,i0,ql] [1,o1,oq,371215975,1768905007,rA,10000,l9,r0,190786174,-285876974,180763967,oS,oC,1743951436,571753948,285876974,1086895517],p [bB,d,l,j,b,c,o,e,g,ca,A,q,cG,fr,bn,b9,dQ,eB] [20,oy,rU,yv,9966369372,th,ly,200000,jn,ha,qN,lQ,rm,ti,t5,98372176,rz,tU],p [bB,d,l,b,c,o,e,g,h,A,y,q,cG,fr,bn,cO,eC,bb] [20,oy,rU,17390688872,th,ly,200000,jn,rz,qN,yv,lQ,rm,ti,t5,-7325947324,lQ,ha],p [bB,d,l,bS,z,f,ce,e,x,y,b7,bk,D,bL,f7,gG,gH,Bd] [36,4910377824,8238060,1467641124,97985859304,304369567608,1212770952,360000,10705528608,25312769304,2069989736,82783380348,5434880920,12265675641,1031028012,899111880,92602414236,10262281248],p [bB,d,l,bS,z,f,ce,e,bg,x,y,b7,bk,D,bL,f7,gH,A3] [36,4910377824,8238060,1467641124,17565296704,104467026288,1212770952,360000,899111880,2913225648,5832011904,671371256,39626010108,11029354840,5072780601,1031028012,26667543036,5921732592],p [bB,d,l,bS,f,ce,e,y,q,dh,D,bL,f7,gG,cd,bb,z4,z5] [1,o1,oq,oS,2954639257,rA,10000,4698590693,124876650,1293499140,5804717634,1413921714,oC,l9,1615499788,322000648,285063368,4292834007],p [bB,d,l,bS,j,b,ce,e,q,D,z6,f7,gG,b9,z4,Bm,z7] [5,681996920,1144175,203839045,3285464745,8844525035,168440410,50000,1429384870,4763608610,1618512270,143198335,285876974,8719757180,4323322672,161000324,19728326285],p [bB,d,l,bS,f,ce,e,y,q,dh,D,bL,f7,gG,cd,bb,Bn,z5] [18,2455188912,4119030,733820562,56746798726,606385476,180000,88137924574,822462860,23995642940,104484917412,27410401507,515514006,r0,32642288284,8646645344,285063368,96512789466],p [bB,d,l,bS,j,b,ce,e,q,D,z6,f7,gG,b9,cd,bb,z4,z7] [1,o1,oq,oS,818093273,1768905007,rA,10000,124876650,630721074,202952211,oC,l9,1743951436,322000648,322000648,285063368,2174661693],p [bB,d,l,bS,f,ce,e,bg,y,q,dh,D,bL,f7,cd,bb,Bo,z5] [4,dK,e5,dY,8172158848,fd,e1,fT,15147964592,fT,3825328740,17024988696,4269556041,dW,5912541892,gz,gb,14823655008],p [bB,d,l,bS,j,b,ce,e,bg,q,D,z6,f7,b9,cd,bb,z7,A3] [1,o1,oq,oS,917994593,994669777,rA,10000,l9,l9,430918434,128026221,oC,1743951436,521803288,242768804,1075747173,r0],p [bB,d,l,bS,bc,ce,e,bg,ca,b7,q,D,bL,f7,gG,b9,jN,tI] [108,14731133472,24714180,4402923372,21586779384,3638312856,1080000,1710380208,51879872064,53202244564,166251891060,160839323456,23113985259,3093084036,986955432,166759975704,99938727232,148397838880],p [bB,d,l,bS,j,ce,e,bg,ca,y,q,dh,D,bL,f7,gG,b9,tJ] [180,24551889120,41190300,7338205620,282288091912,6063854760,1800000,2850633680,86466453440,35977965640,11075262280,53202244564,303533702136,38523308765,5155140060,1644925720,277933292840,133967430644],p [bB,d,l,bS,z,f,bc,b1,ce,e,i,bk,D,bL,f7,w,cc,gH] [4,dK,e5,dY,3428247280,14057004808,224408264,jn,fd,e1,iL,5202100572,wo,863346249,dW,rW,fj,4913111180],p [bB,d,l,bS,ce,e,i,y,q,D,bL,f7,w,db,cc,cd,b9,Bu] [124,16913523616,28375540,5055208316,4177322168,1240000,35448744776,8453273252,185256896166,417753796308,65516527719,3551318708,15051665848,131019397566,5423749860,93441889918,207796704812,7750558800],p [bB,d,l,bS,j,b,ce,e,i,q,D,bL,f7,w,db,cd,b9,Bv] [4,dK,e5,dY,3771879692,7075620028,fd,e1,iL,1602037086,4727945268,oM,dW,rW,1602037086,3889052878,yo,fT],p [bB,d,l,bS,b,ce,e,h,y,q,D,bL,f7,cc,cd,cO,eC,bb] [4,dK,e5,dY,17155746744,fd,e1,gb,12178054436,5202100572,11928072240,863346249,dW,fj,10693190536,-5202248692,4702593972,gz],p [bB,d,l,bS,b,ce,e,i,b7,q,D,bL,f7,w,gI,dq,b9,cd] [12,i7,hJ,hO,4844029040,je,hA,xp,6700620372,18603341316,14975814432,2590038747,hL,wl,2009367016,qV,25933823848,866968176],p [bB,d,l,bS,j,b,ce,e,i,y,b7,q,D,bL,f7,w,cQ,cR] [12,i7,hJ,hO,10653992600,2036538288,je,hA,xp,20927417232,11274651956,31458467892,22389941248,4088558547,hL,wl,3864007776,rx],p [bB,d,l,bS,b,ce,e,bg,M,x,y,b7,q,bk,D,jM,cX,gG] [972,132580201248,222427620,39626310348,559790195688,32744815704,9720000,15393421872,43453087824,141155253584,895226463728,474598119716,1342445521876,153821497664,1156799241216,27837756324,208025867331,8882598888]]
@[reducible] def c26:List FQ.C:=[p [bB,d,l,bS,j,b,f,ce,e,i,q,bk,D,jM,cX,w,db,cc] [12,i7,hJ,hO,1040000320,7654477768,8186979392,je,hA,xp,4913111180,7278599156,14397835648,hL,2590038747,wl,3414591380,qV],p [bB,d,l,bS,b,ce,e,i,M,y,q,bk,dh,D,jM,cX,w,dq] [12,i7,hJ,hO,5697438488,je,hA,2049934344,2761178688,4872143480,-1498519800,4072783666,3205815490,14397835648,hL,2590038747,76023480,qV],p [bB,d,l,bS,j,b,ce,e,i,y,b7,q,D,jM,cX,w,cQ,cR] [12,i7,hJ,hO,10653992600,2036538288,je,hA,xp,20927417232,11274651956,31458467892,22389941248,hL,4088558547,wl,3864007776,rx],p [bB,l,bS,j,b,f,b1,c,o,e,g,h,x,b7,bk,bM,bv,bl] [6,1373010,244606854,2725710553,4514203167,1172092736,351736213,889390455,1091518947,60000,qV,986955432,iL,498414703,1531554417,-526248472,-818396304,171838002],p [bB,l,bS,j,b,f,b1,c,o,e,g,h,x,q,cD,cE,bl,lI] [60,l0,ot,l8,lb,jV,l5,24064207488,26085492408,lr,iN,lB,ha,-30195364644,-42988638208,oy,l3,7585151469],p [bB,j,b,c,o,e,g,h,b0,x,b7,bk,cD,cE,bl,lJ,N,iG] [72,34740298568,48075122208,13720343358,16145885262,720000,1798223760,11843465184,30948451056,24038245104,8012748368,9235679310,-11168484176,3273585216,2062056024,1523828949,16476120,2935282248],p [bB,l,bS,j,b,ce,e,bg,i,x,y,b7,q,bk,cD,cE,bl,lK] [12,hJ,hO,5262760496,734381952,je,hA,rx,1973910864,971075216,2678385920,3186850756,8889181012,4319489024,8511377216,dK,hL,1690926867],p [bB,l,bS,j,b,f,b1,c,o,e,g,h,x,ba,b7,bk,dP,bl] [6,1373010,244606854,2725710553,4514203167,1172092736,351736213,889390455,1091518947,60000,qV,986955432,iL,292147832,498414703,1531554417,526248472,171838002],p [bd,l,z,bc,b1,gN,c,e,bg,i,ba,A,hs,cv,bP,dt,w,A8] [4,g3,3321662979,6950536788,jw,xA,gA,bq,jw,1626603440,gS,9909506588,qI,fW,6016959750,g9,1746347464,3861624026],p [bd,d,l,b,gN,c,e,h,bg,b0,M,x,y,cv,dt,tK,D,Aa] [2,ci,cj,1657225098,1939074436,cz,b4,ek,ho,384468292,1786377732,ho,1636660260,cm,cl,1349679038,w6,qI],p [bd,l,bc,gN,c,e,bg,b0,M,x,y,hs,cv,bP,dt,w,bM,bv] [4,g3,2548951715,xA,gA,bq,jw,749335960,3791164619,jw,539961047,qI,fW,2155335724,g9,119744024,-2186258536,-161468064],p [bd,l,bc,gN,c,e,bg,b0,M,x,y,hs,cv,bP,dt,w,cD,cE] [4,g3,2548951715,xA,gA,bq,jw,749335960,3791164619,jw,539961047,qI,fW,2155335724,g9,119744024,-2132435848,53822688],p [bd,l,bc,gN,c,e,bg,b0,M,x,y,hs,cv,bP,dt,w,e6,dP] [4,g3,2548951715,xA,gA,bq,jw,749335960,3791164619,jw,539961047,qI,fW,2155335724,g9,119744024,2024790472,gS],p [bd,l,bc,b1,gN,c,e,g,bg,bW,ba,A,y,cv,bP,dt,b9,gG] [18,ty,7355003920,572077809,5028982282,qB,1800,50262961,381743869,13646737934,ys,13918331052,2684835189,ln,11739094578,ow,21237576437,ja],p [bd,l,j,b,f,b1,c,o,e,g,h,x,ba,A,go,cv,cp,dt] [6,d6,gc,oG,hw,hE,oD,ou,b6,dF,gy,dw,eL,xy,80041149,d4,oL,d9],p [bd,l,j,b,f,b1,c,o,e,g,h,x,ba,A,go,cv,cp,U] [6,d6,gc,oG,hw,hE,oD,ou,b6,dF,gy,dw,eL,xy,168641973,d4,oL,d9],p [bd,l,j,b,f,b1,c,o,e,g,h,x,ba,A,I,bm,cp,U] [6,d6,gc,oG,hw,hE,oD,ou,b6,dF,gy,dw,eL,xy,jv,d4,oL,d9],p [bd,l,j,b,f,b1,c,o,e,g,h,x,I,bm,cp,bH,bv,U] [6,d6,gc,oG,hw,hE,oD,ou,b6,dF,gy,dw,jv,d4,oL,xy,lR,d9],p [bd,l,j,b,f,b1,c,o,e,g,h,x,I,bm,cp,cD,cE,U] [6,d6,gc,oG,hw,hE,oD,ou,b6,dF,gy,dw,jv,d4,oL,-3918380460,ci,d9],p [bd,l,j,b,f,b1,c,o,e,g,h,x,I,bm,cp,e6,dP,U] [6,d6,gc,oG,hw,hE,oD,ou,b6,dF,gy,dw,jv,d4,oL,3756912396,eL,d9],p [bd,l,b,bc,c,e,h,bg,M,x,ba,y,dg,da,e7,gE,bz,U] [1,it,1990383913,723337374,iv,bD,ja,cw,700954720,cw,hM,287226902,531103228,143736291,969537218,ih,233284400,i4],p [bd,l,b,bc,c,e,h,bg,M,x,ba,y,dg,da,e7,jA,bf,U] [1,it,1990383913,723337374,iv,bD,ja,cw,700954720,cw,hM,287226902,531103228,143736291,969537218,146231771,ih,i4],p [bd,l,b,bc,c,e,h,bg,M,x,ba,y,dg,da,e7,bL,bm,U] [1,it,1990383913,723337374,iv,bD,ja,cw,700954720,cw,hM,287226902,531103228,143736291,969537218,146231771,ih,i4],p [bd,d,b,c,o,e,g,h,i,M,A,y,b8,N,fp,e8,bO,bA] [6,eL,o6,o5,lW,b6,dF,lY,lS,oX,yJ,gc,og,d6,fL,d4,fL,d9],p [bd,d,b,c,o,e,g,h,i,M,A,y,b8,N,e8,bO,fp,bA] [6,eL,o6,o5,lW,b6,dF,lY,lS,oX,yJ,gc,og,d6,d4,fL,fL,d9],p [bd,d,b,c,o,e,g,h,i,M,A,y,b8,fq,bQ,e9,bO,bn] [6,eL,o6,o5,lW,b6,dF,lY,lS,oX,yJ,gc,og,fL,d6,d4,fL,d9],p [bd,d,b,c,o,e,g,h,i,M,A,y,b8,bQ,e9,bO,fq,bn] [6,eL,o6,o5,lW,b6,dF,lY,lS,oX,yJ,gc,og,d6,d4,fL,fL,d9]]
@[reducible] def c27:List FQ.C:=[p [bd,d,b,c,o,e,g,h,i,M,y,b8,D,bQ,bZ,bO,fU,bn] [6,eL,o6,o5,lW,b6,dF,lY,lS,oX,gc,og,3428821464,d6,d4,fL,fL,d9],p [bd,d,f,c,o,e,g,h,x,A,y,cx,jI,q,bw,N,lF,U] [6,eL,9777244749,6859522639,1127465955,b6,dF,gy,dw,5060513030,3390319061,2686066601,3259001585,-4244667247,1342758064,d6,d4,d9],p [bd,d,l,bc,b1,c,e,g,i,x,A,y,q,cb,V,bA,qj,gl] [24,968808384,1330305192,33260876912,3726269900,1439693928,hh,626764824,913602912,5625333976,4987921896,2817009840,-9351603876,4018796949,696421032,354403296,25099319220,79023267584],p [bd,d,l,j,b,c,e,g,h,y,q,D,cb,V,bA,eT,bb,jJ] [1,hM,it,471351148,3527025065,iv,bD,cw,ja,1737634197,hR,1883779856,-94001369,ih,i4,2091609935,gZ,hR],p [bd,d,l,j,b,c,o,e,g,h,A,y,q,cb,V,bA,bb,hq] [2,ci,cj,106058322,1197542312,yS,yI,b4,ho,ek,wa,128692498,qq,wN,cm,cl,dw,1197622310],p [bd,d,l,j,b,c,o,e,g,ca,M,A,q,cb,V,bA,dQ,eB] [2,ci,cj,wP,1068849814,yS,yI,b4,ho,1429908148,128692498,wa,qq,wN,cm,cl,ek,1197622310],p [bd,d,j,b,f,c,o,e,g,h,x,A,cx,q,hr,N,J,bo] [6,eL,x2,w7,hw,xU,xO,b6,dF,gy,dw,3756912396,hE,tR,jv,d6,d4,d9],p [bd,d,l,f,c,o,e,g,h,b0,x,A,y,q,cG,bt,bn,qk] [3,gO,fF,6518123167,2086728019,1906766278,br,fl,qJ,8917602279,3751834416,5789258100,j8,-3751834416,671379032,fS,fM,3259001585],p [bd,d,l,j,b,c,e,g,h,q,D,cG,bt,bn,h3,b9,bb,jK] [1,hM,it,117375410,1789390868,iv,bD,cw,ja,hR,1883779856,-94001369,ih,i4,2091609935,1737634197,gZ,hR],p [bd,d,l,f,c,o,e,g,h,A,y,q,bt,bn,h3,bb,i0,lG] [3,gO,fF,2766288751,2086728019,1906766278,br,fl,qJ,418225844,j8,-1066318288,fS,fM,2112030671,ie,1066318288,2685516128],p [bd,d,l,j,b,c,e,g,h,A,q,cG,bt,bn,b9,bb,i0,ql] [8,xk,xH,939003280,14315126944,479897976,800,208921608,304534304,1662640632,-3117201292,1339598983,232140344,118134432,13901073576,6234402584,ii,8366439740],p [bd,d,l,j,b,c,o,e,g,ca,A,q,cG,bt,bn,b9,dQ,eB] [2,ci,cj,wP,1068849814,yS,yI,b4,ho,dw,wa,qq,wN,cm,cl,128692498,ek,1197622310],p [bd,d,l,b,c,o,e,g,h,A,y,q,cG,bt,bn,cO,eC,bb] [2,ci,cj,1303600634,yS,yI,b4,ho,ek,wa,wP,qq,wN,cm,cl,-106058322,qq,dw],p [bd,d,z,f,c,e,b0,x,A,q,bk,bp,N,bf,bT,bl,gH,By] [1,hM,4177680098,11384477522,iv,bD,2200352620,950429655,1068237056,-819853650,3042920516,-355153379,it,ih,cw,i4,4425631513,66394016],p [bd,d,z,f,bc,c,e,bg,x,q,bk,D,bp,N,bf,bl,gH,Bz] [3,gO,2328084696,10217969235,593973887,l4,br,fl,hV,-624821144,3533432798,464768444,-438695313,fF,fS,fM,2758556529,qJ],p [bd,d,j,b,c,e,q,D,bp,N,bf,bT,bl,b9,bb,i1,zb,h6] [40,1614680640,20281022860,221201296736,2399489880,4000,15586006460,54030822680,14490998145,2217175320,1160701720,ii,590672160,69505367880,21892267296,10946133648,re,197692263300],p [bd,d,f,c,e,y,q,dh,D,bp,N,bf,bT,bl,cd,bb,i1,lM] [4,gS,18967983588,gA,bq,25918520376,522304020,7618040488,33802650968,-8850673265,g3,fW,104460804,g9,9690633740,2603745380,265576064,29720238996],p [bd,d,j,b,c,e,q,D,bp,N,bf,bT,bl,b9,cd,bb,i1,h6] [4,gS,3064398912,12171682064,gA,bq,522304020,3330489016,671877345,g3,fW,104460804,g9,6950536788,re,2603745380,265576064,8369963444],p [bd,d,f,c,e,bg,y,q,dh,D,bp,N,bf,bT,bl,cd,bb,lM] [4,gS,11764232852,gA,bq,66394016,18714769640,256727956,5128264888,23312396440,-5937635813,g3,fW,ja,g9,7732010268,2736533412,20192697700],p [bd,d,j,b,c,e,bg,q,D,bp,N,bf,bT,bl,b9,cd,bb,h6] [4,gS,3329974976,6926554800,gA,bq,66394016,256727956,2799336888,472695297,g3,fW,ja,g9,6950536788,2603745380,2736533412,5448626740],p [bd,d,c,e,bg,ca,b7,q,D,bp,N,bf,bT,bl,b9,eB,jN,zc] [143,5772483288,8578176321,14300,361358230,93806613795,135530111206,300553366798,140706533664,-47896067357,7926401769,4149508649,3373115513,2111652972,248481690171,123263902615,169541730631,8048911368],p [bd,d,b,c,e,bg,ca,b7,q,D,bp,N,bf,bl,b9,jN,zd,tI] [3,gO,109192860,l4,br,fl,ie,943422017,2908611654,3757945972,-438695313,fF,fS,fM,5212902591,1373893850,qJ,3555103613],p [bd,d,j,b,c,e,bg,ca,q,dh,D,bp,N,bf,bT,bl,b9,tJ] [1,hM,1649787755,369482015,iv,bD,r1,q8,64181989,272431337,1789559570,zA,it,ih,9516697,i4,1737634197,923367682]]
@[reducible] def c28:List FQ.C:=[p [bd,d,b1,c,e,i,A,b7,q,bk,bp,N,bf,w,eV,bl,gH,qm] [16,645872256,18131776992,959795952,1600,6234402584,5904164510,2492667781,-2538508645,4921720537,-1504021904,886870128,464280688,5625333976,8115265004,236268864,20601204349,417843216],p [bd,d,j,b,c,e,i,q,D,bp,N,bf,w,db,cc,bl,cd,b9] [2,ci,1271047446,2481943294,cz,b4,gZ,1309034831,3761010150,eF,cj,cm,hV,1047882821,cw,cl,2084179447,3475268394],p [bd,d,b,c,e,h,y,q,D,bp,N,bf,cc,bl,cd,cO,eC,bb] [2,ci,7944522024,cz,b4,ek,5462578730,iY,5856775792,eF,cj,cm,cw,cl,5227827910,-1987310336,wL,dw],p [bd,d,b,c,e,i,b7,q,D,bp,N,bf,w,gI,dq,b9,bl,cd] [18,ys,7981158548,qB,1800,yp,9421121046,wW,24427970304,-4042392732,ty,ln,yg,2252779840,os,38230931566,ow,4625933454],p [bd,d,j,f,c,e,i,y,b7,q,D,bp,N,bf,w,cQ,cR,bl] [6,eL,xW,yN,j9,b6,ie,w4,yf,wu,11293103716,-2130920274,d6,d4,l7,xg,dF,d9],p [bd,d,l,z,f,b1,c,e,bg,x,b7,bk,D,bL,cW,bT,U,gH] [3,gO,fF,3693126854,12587294850,424312692,l4,br,49795512,q8,305300026,4279016022,493210628,667096041,fS,rs,fM,4543099077],p [bd,d,l,j,b,c,e,bg,x,b7,q,D,bL,cW,bT,U,b9,cd] [3,gO,fF,2719415662,424312692,l4,br,49795512,q8,1590201136,4279016022,3911638232,667096041,fS,rs,fM,4528769238,584542329],p [bd,d,l,b,f,c,e,i,b7,q,bk,D,bL,cW,w,db,cc,U] [6,eL,d6,x7,5537197282,j9,b6,ie,177608278,2198141602,3990750616,7114671556,wd,d4,l7,881860738,fl,d9],p [bd,d,l,b,b1,c,e,i,b7,q,D,bL,cW,w,gI,dq,b9,U] [18,ys,ty,3098228791,2312966727,qB,1800,yp,10192109955,wW,21344014668,4042392732,ln,yg,967798325,os,36945950051,ow],p [bd,d,l,j,f,c,e,i,y,b7,q,D,bL,cW,w,cQ,cR,U] [6,eL,d6,xW,yN,j9,b6,ie,w4,yf,wu,11293103716,2130920274,d4,l7,xg,dF,d9],p [bd,d,l,b,c,e,bg,M,x,y,b7,q,bk,D,bm,cX,bT,U] [27,1089909432,1496593341,21279047238,1619655669,2700,448159608,751722096,5906626145,17209658978,12307609205,32749115173,5762029025,31697490114,783473661,6003864369,256950819,398703708],p [bd,d,l,b,f,c,e,i,b7,q,bk,D,bm,cX,w,db,cc,U] [6,eL,d6,x7,5537197282,j9,b6,ie,177608278,2198141602,3990750616,7114671556,d4,wd,l7,881860738,fl,d9],p [bd,d,l,b,b1,c,e,i,b7,q,D,bm,cX,w,gI,dq,b9,U] [18,ys,ty,3098228791,2312966727,qB,1800,yp,10192109955,wW,21344014668,ln,4042392732,yg,967798325,os,36945950051,ow],p [bd,d,l,j,f,c,e,i,y,b7,q,D,bm,cX,w,cQ,cR,U] [6,eL,d6,xW,yN,j9,b6,ie,w4,yf,wu,11293103716,d4,2130920274,l7,xg,dF,d9],p [bd,l,j,b,f,c,o,e,g,h,x,cx,q,bM,bv,J,bo,qn] [6,d6,x2,w7,hw,xU,xO,b6,dF,gy,dw,hE,tR,-3999114492,lR,d4,d9,jv],p [bd,j,b,f,c,o,e,g,h,x,cx,q,bM,bv,J,bo,qo,N] [6,x2,w7,hw,xU,xO,b6,dF,gy,dw,hE,tR,-3999114492,lR,d4,d9,jv,d6],p [bd,l,j,b,c,e,bg,x,b7,q,bk,bM,bv,J,bo,dd,b9,bT] [3,fF,1940025890,424312692,l4,br,49795512,q8,1395353693,3694473693,584542329,3400842298,-121101048,fS,fM,667096041,2190599922,rs],p [bd,l,b,f,c,e,i,b7,q,bk,bM,bv,J,bo,dd,w,db,cc] [6,d6,x7,5537197282,j9,b6,ie,177608278,2198141602,3990750616,6872469460,lR,d4,d9,wd,l7,881860738,fl],p [bd,l,b,b1,c,e,i,b7,q,bM,bv,J,bo,dd,b9,w,gI,dq] [18,ty,3098228791,2312966727,qB,1800,yp,10192109955,wW,20617408380,-726606288,ln,ow,4042392732,36945950051,yg,967798325,os],p [bd,l,j,f,c,e,i,y,b7,q,bM,bv,J,bo,dd,w,cQ,cR] [6,d6,xW,yN,j9,b6,ie,w4,yf,wu,11050901620,lR,d4,d9,2130920274,l7,xg,dF],p [bd,l,b,c,e,h,y,q,bk,bM,bv,J,bo,dd,cO,eC,bb,cc] [6,d6,x7,j9,b6,gy,gc,1842925046,5227827910,6872469460,lR,d4,d9,wd,-11189758918,1059469016,4675801938,fl],p [bd,l,j,b,f,c,o,e,g,h,x,cx,q,cD,cE,J,bo,lI] [6,d6,x2,w7,hw,xU,xO,b6,dF,gy,dw,hE,tR,-3918380460,ci,d4,d9,jv],p [bd,j,b,c,o,e,g,h,b0,x,b7,bk,cD,cE,J,bo,lJ,N] [24,5839079336,18131457000,5233925070,3794231142,hh,626764824,913602912,8495417712,9066208488,3022069496,4365021918,981135616,xk,696421032,354403296,-358917285,1330305192],p [bd,l,b,c,e,bg,i,M,x,y,b7,q,bk,cD,cE,J,bo,lK] [27,1496593341,6804151101,1619655669,2700,705110427,1027803276,180720276,6268260631,12089675992,8215429495,19083138281,7094366605,20007648882,363303144,783473661,398703708,3948257817],p [bd,l,j,b,f,b1,c,o,e,g,h,x,q,bk,e6,dP,J,bo] [3,fF,j8,2524551717,2428815568,95856146,743969955,564008214,br,fl,qJ,gZ,-875156469,1151596245,35902206,gO,fS,fM],p [bh,l,b,bc,c,e,g,h,bg,M,x,bW,ba,A,y,cv,bP,dt] [4,ic,8072459975,5339377085,iZ,bq,104532543,155038044,1,279472217,1,2733146936,i6,3926505808,1336482241,jd,3012619152,iQ],p [bh,l,j,b,f,b1,c,o,e,g,h,x,ba,A,go,cv,cp,dt] [30,g0,h8,he,fN,fw,l1,jY,cH,fR,fz,f5,hx,r9,1234534263,fK,oc,fC],p [bh,l,j,b,f,b1,c,o,e,g,h,x,ba,A,go,cv,cp,U] [30,g0,h8,he,fN,fw,l1,jY,cH,fR,fz,f5,hx,r9,2488345953,fK,oc,fC],p [bh,l,j,b,f,b1,c,o,e,g,h,x,ba,A,I,bm,cp,U] [30,g0,h8,he,fN,fw,l1,jY,cH,fR,fz,f5,hx,r9,j4,fK,oc,fC],p [bh,l,j,b,f,b1,c,o,e,g,h,x,I,bm,cp,bH,bv,U] [30,g0,h8,he,fN,fw,l1,jY,cH,fR,fz,f5,j4,fK,oc,r9,zs,fC],p [bh,l,j,b,f,b1,c,o,e,g,h,x,I,bm,cp,cD,cE,U] [30,g0,h8,he,fN,fw,l1,jY,cH,fR,fz,f5,j4,fK,oc,-19180575416,lj,fC],p [bh,l,j,b,f,b1,c,o,e,g,h,x,I,bm,cp,e6,dP,U] [30,g0,h8,he,fN,fw,l1,jY,cH,fR,fz,f5,j4,fK,oc,oe,hx,fC]]
@[reducible] def c29:List FQ.C:=[p [bh,l,b,bc,c,e,h,bg,M,x,ba,y,dg,da,e7,gE,bz,U] [1,eh,2013408845,553751552,eR,bD,e0,dI,674755381,dI,ef,484192817,524683124,123939121,996884363,ez,181294232,eu],p [bh,l,b,bc,c,e,h,bg,M,x,ba,y,dg,da,e7,jA,bf,U] [1,eh,2013408845,553751552,eR,bD,e0,dI,674755381,dI,ef,484192817,524683124,123939121,996884363,151452923,ez,eu],p [bh,l,b,bc,c,e,h,bg,M,x,ba,y,dg,da,e7,bL,bm,U] [1,eh,2013408845,553751552,eR,bD,e0,dI,674755381,dI,ef,484192817,524683124,123939121,996884363,151452923,ez,eu],p [bh,d,b,c,o,e,g,ca,i,M,A,y,b8,N,fp,e8,bO,bA] [3,eW,wg,iB,iu,br,dn,jp,di,wm,oW,jS,h1,eK,fY,eN,fY,eI],p [bh,d,b,c,o,e,g,ca,i,M,A,y,b8,N,e8,bO,fp,bA] [3,eW,wg,iB,iu,br,dn,jp,di,wm,oW,jS,h1,eK,eN,fY,fY,eI],p [bh,d,j,b,c,o,e,g,i,M,A,y,b8,N,e8,bO,fp,bA] [3,eW,jp,yF,iB,iu,br,dn,di,g2,oW,xN,h1,eK,eN,fY,fY,eI],p [bh,d,b,c,o,e,g,ca,i,M,A,y,b8,fq,bQ,e9,bO,bn] [3,eW,wg,iB,iu,br,dn,jp,di,wm,oW,jS,h1,fY,eK,eN,fY,eI],p [bh,d,b,c,o,e,g,ca,i,M,A,y,b8,bQ,e9,bO,fq,bn] [3,eW,wg,iB,iu,br,dn,jp,di,wm,oW,jS,h1,eK,eN,fY,fY,eI],p [bh,d,j,b,c,o,e,g,i,M,A,y,b8,bQ,e9,bO,fq,bn] [3,eW,jp,yF,iB,iu,br,dn,di,g2,oW,xN,h1,eK,eN,fY,fY,eI],p [bh,d,j,b,c,o,e,g,i,M,y,b8,D,bQ,bZ,bO,fU,bn] [3,eW,jp,yF,iB,iu,br,dn,di,g2,xN,h1,1691632584,eK,eN,fY,fY,eI],p [bh,d,f,c,o,e,g,h,x,A,y,cx,jI,q,bw,N,lF,U] [6,fh,12908600679,7502612473,1366557463,b6,iO,iX,1506309578,5375088070,4877590401,2872867041,4239376507,-4379176619,1524592346,ed,ei,eb],p [bh,d,l,bc,b1,c,e,g,i,x,A,y,q,cb,V,bA,qj,gl] [24,940665696,1341583584,28308009688,3632771332,1561283712,hh,627195264,930228264,5405086136,4542654264,8018893440,-9037857468,3978705129,238730472,1003049352,25436739012,79181103736],p [bh,d,l,j,b,c,e,g,h,y,q,D,cb,V,bA,eT,bb,jJ] [1,ef,eh,715015925,3524424578,eR,bD,dI,e0,1738832886,iz,1930450990,-99186651,ez,eu,2119728251,dM,iz]]
@[reducible] def c30:List FQ.C:=[p [bh,d,l,j,b,c,o,e,g,h,A,y,q,cb,V,bA,bb,hq] [10,lj,t3,2910702748,5568050266,xS,xC,gr,eo,xx,ya,430502852,qy,qG,tw,rO,f5,jt],p [bh,d,l,j,b,c,o,e,g,ca,M,A,q,cb,V,bA,dQ,eB] [10,lj,t3,3341205600,5137547414,xS,xC,gr,eo,7101045038,430502852,ya,qy,qG,tw,rO,xx,jt],p [bh,d,j,b,f,c,o,e,g,h,x,A,cx,q,hr,N,J,bo] [30,hx,wH,y0,fN,wS,wX,cH,fR,fz,f5,oe,fw,tP,j4,g0,fK,fC],p [bh,d,l,f,c,o,e,g,h,b0,x,A,y,q,cG,bt,bn,qk] [3,eW,eK,8573988593,2314872716,2119712252,br,dn,di,10668365322,xE,6926920542,jS,-4309276563,762296173,eN,eI,4239376507],p [bh,d,l,j,b,c,e,g,h,q,D,cG,bt,bn,h3,bb,b9,jK] [1,ef,eh,334120560,1785591692,eR,bD,dI,e0,iz,1930450990,-99186651,ez,eu,2119728251,dM,1738832886,iz],p [bh,d,l,f,c,o,e,g,h,A,y,q,bt,bn,h3,bb,i0,lG] [3,eW,eK,4264712030,2314872716,2119712252,br,dn,di,828551158,jS,-1260091871,eN,eI,1858992877,fI,1260091871,3049184692],p [bh,d,l,j,b,c,e,g,h,A,q,cG,bt,bn,bb,b9,i0,ql] [8,xi,xJ,2672964480,14284733536,520427904,800,rf,310076088,1514218088,-3012619156,1326235043,79576824,xm,6025238312,13910663088,3012619156,8478913004],p [bh,d,l,b,c,o,e,g,h,A,y,q,cG,bt,bn,bb,cO,eC] [10,lj,t3,8478753014,xS,xC,gr,eo,xx,ya,3341205600,qy,qG,tw,rO,f5,-2910702748,qy],p [bh,d,l,j,b,c,o,e,g,ca,M,A,q,cG,bt,bn,dQ,eB] [10,lj,t3,3341205600,5137547414,xS,xC,gr,eo,7101045038,430502852,ya,qy,qG,tw,rO,xx,jt],p [bh,d,z,f,b1,c,e,bg,x,b7,bk,D,bp,N,bf,bT,bl,gH] [12,jl,12412139509,51934957174,1501283597,iA,bE,wG,wZ,1115865293,17543981940,2303069164,-2747663340,hT,hz,di,hn,18316163286],p [bh,d,j,b,c,e,q,D,bp,N,bf,bT,bl,b9,bb,i1,zb,h6] [40,1567776160,28427918180,216029387168,2602139520,4000,15063095780,52681292680,14162723105,2235972640,397884120,3012619156,1671748920,69553315440,21000192368,10500096184,1967293716,193025522820],p [bh,d,f,c,e,y,q,dh,D,bp,N,bf,bT,bl,cd,bb,i1,lM] [8,xi,41701316932,520427904,800,55611980020,1045325440,15986367556,70547141328,-18625885111,xJ,79576824,rf,xm,19920954988,4986955960,526184264,62966964092],p [bh,d,j,b,c,e,q,D,bp,N,bf,bT,bl,cd,b9,bb,i1,h6] [4,i6,3826438676,12159928880,iZ,bq,xZ,3300835552,678537167,ic,jd,jU,iQ,1967293716,6955331544,2493477980,263092132,8482436844],p [bh,d,f,c,e,bg,y,q,dh,D,bp,N,bf,bT,bl,cd,bb,lM] [32,1254220928,109714275084,2081711616,3200,526184264,165356927436,2076564704,44213560324,199051451600,-51417205861,1788778112,318307296,310076088,1337399136,64161384164,21000192368,176360414484],p [bh,d,j,b,c,e,q,D,bp,N,bf,bT,bl,cd,b9,bb,h6,Ac] [4,i6,3826438676,12159928880,iZ,bq,xZ,3300835552,678537167,ic,jd,jU,iQ,1967293716,6955331544,2493477980,8482436844,263092132],p [bh,d,j,b,c,e,bg,q,D,bp,N,bf,bl,cd,b9,bb,h6,Ad] [4,i6,4244568852,3901857904,iZ,bq,jU,jU,2464575200,364939535,ic,jd,iQ,2803554068,6955331544,2702543068,3883004908,155038044],p [bh,d,c,e,ca,y,b7,q,D,bp,N,bf,bT,bl,b9,eB,jN,zc] [8,xi,520427904,800,4986955960,393573173,8237810311,18010199128,7580177236,-2884144088,xJ,79576824,rf,xm,13517089915,7748557245,11562527058,526184264],p [bh,d,b,c,e,bg,ca,b7,q,D,bp,N,bf,bl,b9,jN,zd,tI] [3,eW,14139747,ol,br,dn,fI,970751227,2990653089,3789933854,-454358769,eK,eN,eI,5216498658,2051512315,di,4154177866],p [bh,d,j,b,c,e,bg,ca,q,dh,D,bp,N,bf,bT,bl,b9,tJ] [20,783888080,37212924216,6877179405,1301069760,2000,328865165,13125120230,1297852940,5588423392,36226950008,-4579438900,1117986320,198942060,193797555,835874460,34776657720,18055813292],p [bh,d,b1,c,e,i,A,b7,q,bk,bp,N,bf,w,eV,bl,gH,qm] [32,1254220928,35273758752,2081711616,3200,12050476624,12667106194,6697185555,-1961222435,10605418175,-3173972832,1788778112,318307296,10810172272,13220979652,1337399136,43831002779,836260352],p [bh,d,c,e,i,y,q,D,bp,N,bf,w,db,cc,bl,cd,b9,yX] [62,2430053048,4033316256,6200,23347798459,9953730818,93003564686,220967536108,-34878242772,3465757592,616720386,20944708777,64274894276,2872867041,2591210826,53513150374,97853908114,4125479650],p [bh,d,j,b,c,e,i,q,D,bp,N,bf,w,db,bl,cd,b9,yY] [2,fQ,2174550698,3571183384,fD,b4,dM,iz,2494328518,-198373302,fx,fH,fO,iz,fm,2189596309,3477665772,q3],p [bh,d,b,c,e,h,y,q,D,bp,N,bf,cc,bl,cd,cO,eC,bb] [1,ef,4213307367,eR,bD,e0,2976511531,1205949451,2975776430,jQ,eh,ez,gP,eu,2642390971,-1237678645,1075283771,dM],p [bh,d,b,c,e,i,b7,q,D,bp,N,bf,w,gI,dq,bl,b9,cd] [18,705499272,9802402042,1170962784,1800,6778393101,9587678946,26411054598,24621188916,-4137341958,1006187688,179047854,6080721903,3447592436,235198224,752287014,39450548864,4148857242],p [bh,d,j,f,c,e,i,y,b7,q,D,bp,N,bf,w,cQ,cR,bl] [2,fQ,wJ,wU,fD,b4,dM,xu,wI,y1,3822132152,-721036022,fx,fH,fO,tv,q3,fm],p [bh,d,l,j,b,c,e,bg,x,y,b7,q,bk,D,bL,cW,bT,U] [12,jl,hT,1188700748,10820710791,iA,bE,wG,wZ,9319427194,5719969458,15313596092,2230385848,14513844688,2747663340,hz,di,hn],p [bh,d,l,j,b,f,c,e,i,q,bk,D,bL,cW,w,db,cc,U] [6,fh,ed,837802676,3302913758,6038447716,g7,b6,fI,1950914764,4117861258,yt,o4,ei,g2,1166920684,dn,eb],p [bh,d,l,b,c,e,i,y,b7,bk,dh,D,bL,cW,w,gI,dq,U] [6,fh,ed,2552319516,g7,b6,fI,1542429610,eo,2619741156,1236788742,yt,o4,ei,g2,20408758,dn,eb],p [bh,d,l,j,f,c,e,i,y,b7,q,D,bL,cW,w,cQ,cR,U] [2,fQ,fx,wJ,wU,fD,b4,dM,xu,wI,y1,3822132152,721036022,fH,fO,tv,q3,fm],p [bh,d,l,j,b,c,e,bg,x,y,b7,q,bk,D,bm,cX,bT,U] [12,jl,hT,1188700748,10820710791,iA,bE,wG,wZ,9319427194,5719969458,15313596092,2230385848,14513844688,hz,2747663340,di,hn],p [bh,d,l,j,b,f,c,e,i,q,bk,D,bm,cX,w,db,cc,U] [6,fh,ed,837802676,3302913758,6038447716,g7,b6,fI,1950914764,4117861258,yt,ei,o4,g2,1166920684,dn,eb],p [bh,d,l,b,c,e,i,y,b7,bk,dh,D,bm,cX,w,gI,dq,U] [6,fh,ed,2552319516,g7,b6,fI,1542429610,eo,2619741156,1236788742,yt,ei,o4,g2,20408758,dn,eb]]
@[reducible] def c31:List FQ.C:=[p [bh,d,l,j,f,c,e,i,y,b7,q,D,bm,cX,w,cQ,cR,U] [2,fQ,fx,wJ,wU,fD,b4,dM,xu,wI,y1,3822132152,fH,721036022,fO,tv,q3,fm],p [bh,l,j,b,f,c,o,e,g,h,x,cx,q,bM,bv,J,bo,qn] [30,g0,wH,y0,fN,wS,wX,cH,fR,fz,f5,fw,tP,-19572519456,zs,fK,fC,j4],p [bh,j,b,f,c,o,e,g,h,x,cx,q,bM,bv,J,bo,qo,N] [30,wH,y0,fN,wS,wX,cH,fR,fz,f5,fw,tP,-19572519456,zs,fK,fC,j4,g0],p [bh,l,j,b,c,e,bg,x,y,b7,q,bk,bM,bv,J,bo,dd,bT] [12,hT,1188700748,10820710791,iA,bE,wG,wZ,9319427194,5719969458,15313596092,2230385848,14043511840,-470332848,hz,hn,2747663340,di],p [bh,l,j,b,f,c,e,i,q,bk,bM,bv,J,bo,dd,w,db,cc] [6,ed,837802676,3302913758,6038447716,g7,b6,fI,1950914764,4117861258,7049928272,zB,ei,eb,o4,g2,1166920684,dn],p [bh,l,b,c,e,i,y,b7,bk,dh,bM,bv,J,bo,dd,w,gI,dq] [6,ed,2552319516,g7,b6,fI,1542429610,eo,2619741156,1236788742,7049928272,zB,ei,eb,o4,g2,20408758,dn],p [bh,l,j,f,c,e,i,y,b7,q,bM,bv,J,bo,dd,w,cQ,cR] [2,fx,wJ,wU,fD,b4,dM,xu,wI,y1,3743743344,-78388808,fH,fm,721036022,fO,tv,q3],p [bh,l,j,b,f,c,o,e,g,h,x,cx,q,cD,cE,J,bo,lI] [30,g0,wH,y0,fN,wS,wX,cH,fR,fz,f5,fw,tP,-19180575416,lj,fK,fC,j4],p [bh,j,b,c,o,e,g,h,b0,x,b7,bk,cD,cE,J,bo,lJ,N] [12,5521513592,8691458916,2839137990,2058496134,bE,313597632,465114132,4570744380,4536200616,1512066872,2023952370,404707616,i6,hz,hn,-160991745,hT],p [bh,l,j,b,c,e,bg,i,x,y,b7,q,bk,cD,cE,J,bo,lK] [3,eK,490972742,873790803,ol,br,dn,di,fO,1535286823,945498477,2239259072,751394017,2309768012,ef,eN,eI,454358769],p [bh,l,j,b,f,b1,c,o,e,g,h,x,q,bk,e6,dP,J,bo] [3,eK,jS,2443553617,2428582719,110206477,iB,iu,br,dn,di,dM,-863361266,qG,35089948,eW,eN,eI],p [bj,l,z,b,f,b1,c,o,e,g,h,x,ba,A,go,cv,cp,dt] [60,f1,fo,hl,hb,hg,gU,gU,d7,dj,f3,gQ,gw,rJ,2502925359,eQ,oK,eM],p [bj,l,z,b,f,b1,c,o,e,g,h,x,ba,A,go,cv,cp,U] [60,f1,fo,hl,hb,hg,gU,gU,d7,dj,f3,gQ,gw,rJ,5153417139,eQ,oK,eM],p [bj,l,z,b,f,b1,c,o,e,g,h,x,ba,A,I,bm,cp,U] [60,f1,fo,hl,hb,hg,gU,gU,d7,dj,f3,gQ,gw,rJ,ju,eQ,oK,eM],p [bj,l,z,b,f,b1,c,o,e,g,h,x,I,bm,cp,bH,bv,U] [60,f1,fo,hl,hb,hg,gU,gU,d7,dj,f3,gQ,ju,eQ,oK,rJ,zx,eM],p [bj,l,z,b,f,b1,c,o,e,g,h,x,I,bm,cp,cD,cE,U] [60,f1,fo,hl,hb,hg,gU,gU,d7,dj,f3,gQ,ju,eQ,oK,-37791910708,q0,eM],p [bj,l,z,b,f,b1,c,o,e,g,h,x,I,bm,cp,e6,dP,U] [60,f1,fo,hl,hb,hg,gU,gU,d7,dj,f3,gQ,ju,eQ,oK,oN,gw,eM],p [bj,l,z,b,bc,e,bg,i,M,x,ba,dg,da,e7,gE,bz,U] [4,cB,5128762280,8868502928,4742954632,bq,dV,hk,2047198024,dV,cy,2133688236,462645048,3927660536,cC,701604293,cA],p [bj,l,z,b,bc,e,bg,i,M,x,ba,dg,da,e7,jA,bf,U] [4,cB,5128762280,8868502928,4742954632,bq,dV,hk,2047198024,dV,cy,2133688236,462645048,3927660536,604340789,cC,cA],p [bj,l,z,b,bc,e,bg,i,M,x,ba,dg,da,e7,bL,bm,U] [4,cB,5128762280,8868502928,4742954632,bq,dV,hk,2047198024,dV,cy,2133688236,462645048,3927660536,604340789,cC,cA],p [bj,d,z,b,c,o,e,g,h,b0,M,A,b8,N,fp,e8,bO,bA] [6,eJ,dD,jW,cY,cY,b6,bK,ew,oY,ip,yH,fE,es,gB,ev,gB,ep],p [bj,d,z,b,c,o,e,g,h,b0,M,A,b8,N,e8,bO,fp,bA] [6,eJ,dD,jW,cY,cY,b6,bK,ew,oY,ip,yH,fE,es,ev,gB,gB,ep],p [bj,d,z,b,c,o,e,g,h,b0,M,A,b8,fq,bQ,e9,bO,bn] [6,eJ,dD,jW,cY,cY,b6,bK,ew,oY,ip,yH,fE,gB,es,ev,gB,ep],p [bj,d,z,b,c,o,e,g,h,b0,M,A,b8,bQ,e9,bO,fq,bn] [6,eJ,dD,jW,cY,cY,b6,bK,ew,oY,ip,yH,fE,es,ev,gB,gB,ep]]
@[reducible] def c32:List FQ.C:=[p [bj,d,z,b,c,o,e,g,h,b0,M,b8,D,bQ,bZ,bO,fU,bn] [6,eJ,dD,jW,cY,cY,b6,bK,ew,oY,ip,fE,xn,es,ev,gB,gB,ep],p [bj,d,z,b,c,o,e,g,h,b8,D,eS,bZ,bO,dE,cO,bb,fU] [6,eJ,dD,jW,cY,cY,b6,bK,ew,fE,xn,es,ev,gB,ep,ip,g8,gB],p [bj,d,z,f,c,o,e,g,i,x,A,cx,jI,q,bw,N,lF,U] [84,2111457936,84634072668,30572123640,74670056180,4747415444,8400,2175839148,6853839804,16506225316,56016180476,34961320368,qH,-51467545684,11514889633,4631920776,680844528,3710688492],p [bj,d,l,z,e,g,h,b0,x,q,D,V,cb,bA,gl,Ag,jK] [4,cy,cB,5695018716,bq,dV,hk,17670513296,yl,er,7602881612,cC,zG,cA,td,iE,9578087924],p [bj,d,l,j,b,e,g,h,q,D,cb,V,bA,bb,b9,jJ,eT] [4,cy,cB,2684407880,td,bq,dV,hk,er,7602881612,zG,cC,cA,lc,yl,er,iE],p [bj,d,l,z,b,c,o,e,g,h,A,q,cb,V,bA,bb,b9,hq] [20,q0,w1,28475093580,11549226832,iE,iE,2000,gD,1631866620,12262151516,zr,2204123233,ws,yK,gQ,951113836,i2],p [bj,d,l,z,b,e,g,h,q,D,cb,V,bA,bb,cO,eC,zi] [4,cy,cB,5695018716,td,bq,dV,hk,er,7602881612,zG,cC,cA,lc,yl,er,iE],p [bj,d,l,z,b,c,o,e,g,ca,M,A,q,cb,V,bA,dQ,eB] [20,q0,w1,28475093580,11549226832,iE,iE,2000,gD,14102780344,951113836,12262151516,zr,2204123233,ws,yK,1631866620,i2],p [bj,d,z,b,f,c,o,e,g,i,x,A,cx,q,hr,N,J,bo] [60,gw,yd,qH,yM,xR,wx,d7,dj,f3,w8,oN,wO,tQ,ju,f1,eQ,eM],p [bj,d,l,z,f,b1,c,e,g,h,A,cx,q,cG,bt,bn,bb,Ah] [8,201091232,441135312,9306186888,887474560,1968853564,td,800,207222776,652746648,6806740748,lh,-5637604226,1040139305,64842336,353398904,6021557672,1584900118],p [bj,d,l,z,b,c,e,g,h,x,A,cx,q,cG,bt,bn,bb,Ai] [6,eJ,es,5551476104,1428164062,4789043962,b6,bK,ew,762558142,2962809468,2394521981,-3157080123,601583971,ev,ep,2228493828,596529989],p [bj,d,l,z,b,c,o,e,g,ca,M,A,q,cG,bt,bn,dQ,eB] [20,q0,w1,28475093580,11549226832,iE,iE,2000,gD,14102780344,951113836,12262151516,zr,2204123233,ws,yK,1631866620,i2],p [bj,d,z,b,e,bg,M,x,b7,q,bk,D,bp,N,bf,bT,bl] [12,df,9360459973,8300501460,bE,66054171,3070649361,1171295739,6434642039,19422584514,4109836758,19809302428,-3771262311,cU,cV,rl,cL],p [bj,d,f,bc,e,i,q,D,bp,N,bf,w,db,eV,cc,bl,Aj] [60,gw,636441602016,639368047756,d7,22580841270,346602987300,726719482380,-136544993475,f1,eQ,17685241410,115534749100,100480014920,13058822328,eM,24563473836],p [bj,d,b1,e,i,b7,q,D,bp,N,bf,w,eV,cc,bl,b9,gJ] [36,904910544,20745221272,3600,13548504762,3818252564,19090506820,43016108052,-8236574577,1985108904,291790512,10611144846,23718457940,466251246,1590295068,38325418456,12436713988],p [bj,d,z,b1,e,i,b7,q,D,bp,N,bf,w,bl,qm,b9,gl] [12,df,12895342850,g8,bE,g8,4189713298,8052971640,6049791644,-1191354039,cU,cV,g6,cL,g5,20681292132,9443364078],p [bj,d,z,b,e,h,q,bk,D,bp,N,bf,cc,bl,cO,eC,bb] [12,df,oa,xX,bE,gf,xw,10451654356,qT,qw,cU,cV,bK,cL,-21125325292,2263829744,tq],p [bj,d,z,b,e,i,b7,dh,D,bp,N,bf,w,dq,b9,bl,cd] [12,df,9541231324,x3,bE,g8,gD,3475599312,18532871044,qw,cU,cV,g6,bK,23789633772,cL,6291252540],p [bj,d,z,f,e,i,y,b7,q,D,bp,N,bf,w,cQ,cR,bl] [4,cy,ov,oz,bq,en,7170617956,oT,lT,te,-1433231893,cB,cC,eX,hD,dV,cA],p [bj,d,f,bc,e,i,y,b7,q,D,bp,N,bf,w,cQ,cR,bl] [4,cy,oz,ov,bq,en,4534861804,oT,lT,te,-1433231893,cB,cC,eX,hD,dV,cA],p [bj,d,l,z,b,e,bg,M,x,b7,q,bk,D,bL,cW,bT,U] [12,df,cU,9360459973,8300501460,bE,66054171,3070649361,1171295739,6434642039,19422584514,4109836758,19809302428,3771262311,cV,rl,cL],p [bj,d,l,z,f,b1,e,i,q,bk,D,bL,cW,w,eV,cc,U] [12,df,cU,7018391804,6025328776,x3,bE,g8,xw,5418322184,qT,rn,cV,g6,xX,bK,cL],p [bj,d,l,z,b,b1,e,i,b7,q,D,bL,cW,w,dq,b9,U] [12,df,cU,16521741430,1361675814,1407826614,bE,g8,6779997998,17377996560,qT,rn,cV,g6,bK,23789633772,cL],p [bj,d,l,f,bc,e,i,y,b7,q,D,bL,cW,w,cQ,cR,U] [4,cy,cB,oz,ov,bq,en,4534861804,oT,lT,te,wi,cC,eX,hD,dV,cA],p [bj,d,l,z,f,e,i,y,b7,q,D,bL,cW,w,cQ,cR,U] [4,cy,cB,ov,oz,bq,en,7170617956,oT,lT,te,wi,cC,eX,hD,dV,cA],p [bj,d,l,z,b,e,bg,M,x,b7,q,bk,D,bm,cX,bT,U] [12,df,cU,9360459973,8300501460,bE,66054171,3070649361,1171295739,6434642039,19422584514,4109836758,19809302428,cV,3771262311,rl,cL]]
@[reducible] def c33:List FQ.C:=[p [bj,d,l,z,f,b1,e,i,q,bk,D,bm,cX,w,eV,cc,U] [12,df,cU,7018391804,6025328776,x3,bE,g8,xw,5418322184,qT,cV,rn,g6,xX,bK,cL],p [bj,d,l,z,b,b1,e,i,b7,q,D,bm,cX,w,dq,b9,U] [12,df,cU,16521741430,1361675814,1407826614,bE,g8,6779997998,17377996560,qT,cV,rn,g6,bK,23789633772,cL],p [bj,d,l,z,f,e,i,y,b7,q,D,bm,cX,w,cQ,cR,U] [4,cy,cB,ov,oz,bq,en,7170617956,oT,lT,te,cC,wi,eX,hD,dV,cA],p [bj,l,z,b,f,c,o,e,g,i,x,cx,q,bM,bv,J,bo,qn] [60,f1,yd,qH,yM,xR,wx,d7,dj,f3,w8,wO,tQ,-38294638788,zx,eQ,eM,ju],p [bj,z,b,f,c,o,e,g,i,x,cx,q,bM,bv,J,bo,qo,N] [60,yd,qH,yM,xR,wx,d7,dj,f3,w8,wO,tQ,-38294638788,zx,eQ,eM,ju,f1],p [bj,l,z,b,b1,e,bg,x,b7,q,bM,bv,J,bo,dd,b9,bT] [12,cU,7305541594,6245583081,1031368592,bE,66054171,2194845526,8489560418,23532421272,19507665580,zE,cV,cL,3771262311,18486446606,rl],p [bj,l,z,e,i,q,bM,bv,J,bo,dd,b9,w,db,cc,Ak,gl] [4,cB,3720353760,bq,en,2637304290,7408296816,-100545616,cC,cA,tu,yl,eX,2119247350,bY,4093912306,5161662176],p [bj,l,z,e,i,q,bM,bv,J,bo,dd,b9,w,eV,cc,gM,Al] [82,4521636948,106599225994,8200,30860483069,38471976332,120684561502,-2061185128,664633944,3622338766,5270335675,136247834060,24169829927,5074328842,3339764749,145072924326,4555496044],p [bj,l,z,b,b1,e,i,q,bM,bv,J,bo,b9,w,eV,gM,tN] [6,es,3340045582,5803769494,3558704750,b6,2258084127,-957463504,1285605346,-150818424,ev,ep,7739404820,hC,2601241246,2382708078,bK],p [bj,l,z,e,i,q,bM,bv,J,bo,dd,b9,w,gM,hq,eV,Ar] [8,441135312,1066713080,800,lc,1642280012,7551936496,-201091232,64842336,353398904,1153059633,8625865912,2358032188,2709161092,4555496044,5161662176,dV],p [bj,l,z,b,e,i,b7,q,bM,bv,J,bo,b9,w,gM,hq,As] [2,lU,3363740207,2057295875,b4,yy,519883031,1065982854,1119277702,-50272808,o8,qe,3964938962,e3,1830349906,234637769,bI],p [bj,l,z,b,e,i,b7,q,bM,bv,J,bo,b9,w,gM,Av,Aw] [2,lU,2163070914,1615435330,b4,yy,684438444,2053315332,2435721006,-50272808,o8,qe,j5,e3,794236026,bY,en],p [bj,l,f,bc,e,i,y,b7,q,bM,bv,J,bo,dd,w,cQ,cR] [4,cB,oz,ov,bq,en,4534861804,oT,lT,7441992292,-100545616,cC,cA,wi,eX,hD,dV],p [bj,l,z,b,e,h,q,bk,bM,bv,J,bo,dd,cO,eC,bb,cc] [12,cU,oa,xX,bE,gf,xw,10451654356,14037065836,zE,cV,cL,rn,-21125325292,2263829744,tq,bK],p [bj,l,z,b,f,c,o,e,g,i,x,cx,q,cD,cE,J,bo,lI] [60,f1,yd,qH,yM,xR,wx,d7,dj,f3,w8,wO,tQ,-37791910708,q0,eQ,eM,ju],p [bj,z,b,c,o,e,g,i,x,b7,cx,q,cD,cE,J,bo,lJ,N] [36,36792435338,8113239078,27088075635,396814281,3600,932502492,2937359916,hW,1117102429,13345630677,-17068419954,-19100418652,df,291790512,1590295068,3297160362,1985108904],p [bj,l,z,bc,e,bg,i,M,x,b7,q,bk,cD,cE,J,bo,lK] [12,cU,13628064484,1221166968,bE,g5,gf,697103328,2125664412,3146157500,7623642252,4159339356,9164264828,cy,cV,cL,1813022367],p [bj,l,z,b,c,o,e,g,i,x,b7,cx,q,bk,e6,dP,J,bo] [12,cU,13729549718,7100626842,4633144729,132271427,bE,g5,gf,2358032188,1105069779,2250436651,-1293259502,2198106908,304096564,df,cV,cL],p [be,l,z,bc,gN,e,h,bg,x,bW,ba,A,hs,cv,bP,dt,A8] [2,bX,4807807374,3412302877,524622017,b4,51989886,oI,oI,1523789411,ck,5067438594,5742183,ch,3070650251,cg,1994877161],p [be,d,l,z,b,bc,e,bg,b0,x,bW,hs,cv,dt,tK,D,A9] [8,230306024,xG,7390542523,11563407581,13675206451,800,112321637,2124483011,112321637,8401605256,31633713,219649568,133508168,3887173272,4525753656,17329962],p [be,d,l,z,b,bc,gN,e,h,bg,x,bW,cv,dt,tK,D,Aa] [1,28788253,54622078,722152895,1773625720,1697538164,253697734,bD,lA,bI,bI,701601784,27456196,16688521,675698937,565719207,5742183],p [be,l,z,b,bc,e,h,bg,b0,x,bW,hs,cv,bP,dt,bM,bv] [2,bX,2812930213,1994877161,3412302877,b4,51989886,oI,524622017,oI,2048411428,5742183,ch,1075773090,cg,-1077684272,tS],p [be,l,z,b,bc,e,h,bg,b0,x,bW,hs,cv,bP,dt,cD,cE] [6,cT,8438790639,5984631483,10236908631,b6,155969658,103737435,1573866051,103737435,6145234284,17226549,cS,3227319270,cJ,-3175476310,ck],p [be,l,z,b,bc,gN,e,h,bg,x,bW,hs,cv,bP,dt,e6,dP] [2,bX,2812930213,1994877161,3412302877,524622017,b4,51989886,oI,oI,1523789411,5742183,ch,1075773090,cg,1020107766,ck],p [be,l,z,b,f,b1,c,o,e,g,h,x,ba,A,go,cv,cp,dt] [15,hX,op,qf,oB,q1,gX,gX,1500,gW,gv,oP,rP,yU,210941022,hN,gd,hH],p [be,l,z,b,f,b1,c,o,e,g,h,x,ba,A,go,cv,cp,U] [15,hX,op,qf,oB,q1,gX,gX,1500,gW,gv,oP,rP,yU,461268837,hN,gd,hH],p [be,l,z,b,f,b1,c,o,e,g,h,x,ba,A,I,bm,cp,U] [15,hX,op,qf,oB,q1,gX,gX,1500,gW,gv,oP,rP,yU,iR,hN,gd,hH],p [be,l,z,b,f,b1,c,o,e,g,h,x,I,bm,cp,bH,bv,U] [15,hX,op,qf,oB,q1,gX,gX,1500,gW,gv,oP,iR,hN,gd,yU,zH,hH],p [be,l,z,b,f,b1,c,o,e,g,h,x,I,bm,cp,cD,cE,U] [15,hX,op,qf,oB,q1,gX,gX,1500,gW,gv,oP,iR,hN,gd,-9696472399,wj,hH],p [be,l,z,b,f,b1,c,o,e,g,h,x,I,bm,cp,e6,dP,U] [15,hX,op,qf,oB,q1,gX,gX,1500,gW,gv,oP,iR,hN,gd,9408589869,rP,hH],p [be,l,z,b,bc,e,bg,i,M,x,ba,dg,da,e7,gE,bz,U] [2,bX,2518167698,4434251464,2371477316,b4,bY,fg,1023599012,bY,ck,tY,277535966,1910599036,ch,455757083,cg],p [be,l,z,b,bc,e,bg,i,M,x,ba,dg,da,e7,jA,bf,U] [2,bX,2518167698,4434251464,2371477316,b4,bY,fg,1023599012,bY,ck,tY,277535966,1910599036,291019907,ch,cg]]
@[reducible] def c34:List FQ.C:=[p [be,l,z,b,bc,e,bg,i,M,x,ba,dg,da,e7,bL,bm,U] [2,bX,2518167698,4434251464,2371477316,b4,bY,fg,1023599012,bY,ck,tY,277535966,1910599036,291019907,ch,cg],p [be,d,z,b,c,o,e,g,h,b0,M,A,b8,N,fp,e8,bO,bA] [6,dZ,dD,jX,eH,eH,b6,bK,e2,q2,ir,tk,l2,cT,f0,cS,f0,cJ],p [be,d,z,b,c,o,e,g,h,b0,M,A,b8,N,e8,bO,fp,bA] [6,dZ,dD,jX,eH,eH,b6,bK,e2,q2,ir,tk,l2,cT,cS,f0,f0,cJ],p [be,d,z,b,c,o,e,g,h,b0,M,A,b8,fq,bQ,e9,bO,bn] [6,dZ,dD,jX,eH,eH,b6,bK,e2,q2,ir,tk,l2,f0,cT,cS,f0,cJ],p [be,d,z,b,c,o,e,g,h,b0,M,A,b8,bQ,e9,bO,fq,bn] [6,dZ,dD,jX,eH,eH,b6,bK,e2,q2,ir,tk,l2,cT,cS,f0,f0,cJ],p [be,d,z,b,c,o,e,g,h,b0,M,b8,D,bQ,bZ,bO,fU,bn] [6,dZ,dD,jX,eH,eH,b6,bK,e2,q2,ir,l2,xo,cT,cS,f0,f0,cJ],p [be,d,z,b,c,o,e,g,h,b8,D,eS,bZ,bO,dE,cO,bb,fU] [6,dZ,dD,jX,eH,eH,b6,bK,e2,l2,xo,cT,cS,f0,cJ,ir,ll,f0],p [be,d,z,f,c,o,e,g,i,x,A,cx,jI,q,bw,N,lF,U] [21,604553313,20918977623,7323643518,18827207741,867466469,2100,543959787,1992923919,4126556329,14332750583,8979870636,ru,-13106426965,2955879103,1147063638,576580116,350458941],p [be,d,l,z,e,g,h,b0,x,q,D,V,cb,bA,gl,Ag,jK] [2,ck,bX,oA,b4,bY,fg,8782025416,j5,dv,3709299830,ch,zz,cg,lh,4136482066,4735812730],p [be,d,l,j,b,e,g,h,q,D,cb,V,bA,bb,b9,jJ,eT] [2,ck,bX,1288972708,lh,b4,bY,fg,dv,3709299830,zz,ch,cg,hf,j5,dv,4136482066],p [be,d,l,z,b,e,g,h,q,D,cb,V,bA,bb,cO,eC,zi] [2,ck,bX,oA,lh,b4,bY,fg,dv,3709299830,zz,ch,cg,hf,j5,dv,4136482066],p [be,d,l,z,b,c,o,e,g,ca,M,A,q,cb,V,bA,dQ,eB] [5,wj,273110390,7118773395,2967153556,rd,rd,500,129514235,3552310702,344240923,3136196623,-2982396329,565599219,137280980,83442605,474505695,f0],p [be,d,z,b,f,c,o,e,g,i,x,A,cx,q,hr,N,J,bo] [15,rP,wp,ru,wE,w9,rc,1500,gW,gv,xa,9408589869,y8,tT,iR,hX,hN,hH],p [be,d,l,z,f,b1,c,e,g,h,A,cx,q,cG,bt,bn,bb,Ah] [8,230306024,xG,9519111816,887474560,2181778492,td,800,207222776,759209112,7175304652,lh,-5850529154,1084741255,219649568,133508168,6234482600,1797825046],p [be,d,l,z,b,c,e,g,h,x,A,cx,q,cG,bt,bn,bb,Ai] [12,j6,ix,11209414672,3069253052,9471625460,bE,g5,w5,1738041212,6159077400,4735812730,-6473853942,1243455251,ik,ib,4137600264,1139828746],p [be,d,l,z,b,c,o,e,g,ca,M,A,q,cG,bt,bn,dQ,eB] [5,wj,273110390,7118773395,2967153556,rd,rd,500,129514235,3552310702,344240923,3136196623,-2982396329,565599219,137280980,83442605,474505695,f0],p [be,d,z,b,e,bg,M,x,b7,q,bk,D,bp,N,bf,bT,bl] [60,iT,43648349369,50125966884,d7,130653735,15073782837,5816555271,34528692211,zO,20629030638,zP,-20118733890,lg,iP,gv,iK],p [be,d,f,bc,e,i,q,D,bp,N,bf,w,db,eV,cc,bl,Aj] [30,863647590,322372837104,323569903814,cH,11689654875,174898430610,366768437430,-68903707905,1638662340,823685880,8842620705,58299686870,50506163620,6609258012,500655630,12441430614]]
@[reducible] def c35:List FQ.C:=[p [be,d,b1,e,i,b7,q,D,bp,N,bf,w,eV,cc,bl,b9,gJ] [18,518188554,10638766796,1800,7013792925,1802663818,9012941090,20998172634,-4017932901,983197404,494211528,5305572423,11912460202,233125623,300393378,19109477996,6005432066],p [be,d,z,b1,e,i,b7,q,D,bp,N,bf,w,bl,qm,b9,gl] [6,dZ,6474287041,gT,b6,gT,rd,3866792124,2854935358,-562225557,cT,cS,hC,cJ,bK,10340646066,4801528887],p [be,d,z,b,e,h,q,bk,D,bp,N,bf,cc,bl,cO,eC,bb] [6,dZ,dD,wT,b6,e2,wz,5172595946,tc,-1339310967,cT,cS,fP,cJ,-10349737718,1025452408,ll],p [be,d,z,b,e,i,b7,dh,D,bp,N,bf,w,dq,b9,bl,cd] [30,863647590,23533690918,7722224550,cH,11689654875,1295142350,8529304584,45908225146,-6696554835,1638662340,823685880,8842620705,gW,59474084430,500655630,16366906134],p [be,d,z,f,e,i,y,b7,q,D,bp,N,bf,w,cQ,cR,bl] [2,ck,lZ,oi,b4,el,3638540210,oo,q4,rH,-705465459,bX,ch,e3,ht,bY,cg],p [be,d,f,bc,e,i,y,b7,q,D,bp,N,bf,w,cQ,cR,bl] [2,ck,oi,lZ,b4,el,2338405878,oo,q4,rH,-705465459,bX,ch,e3,ht,bY,cg],p [be,d,l,z,b,e,bg,M,x,b7,q,bk,D,bL,cW,bT,U] [60,iT,lg,43648349369,50125966884,d7,130653735,15073782837,5816555271,34528692211,zO,20629030638,zP,20118733890,iP,gv,iK],p [be,d,l,z,f,b1,e,i,q,bk,D,bL,cW,w,eV,cc,U] [6,dZ,cT,3402733438,2640045764,1544444910,b6,gT,wz,2602698628,tc,qP,cS,hC,wT,fP,cJ],p [be,d,l,z,b,b1,e,i,b7,q,D,bL,cW,w,dq,b9,U] [6,dZ,cT,8287486331,760684755,lx,b6,gT,3363383383,8529304584,tc,qP,cS,hC,fP,11894816886,cJ],p [be,d,l,f,bc,e,i,y,b7,q,D,bL,cW,w,cQ,cR,U] [2,ck,bX,oi,lZ,b4,el,2338405878,oo,q4,rH,yq,ch,e3,ht,bY,cg],p [be,d,l,z,f,e,i,y,b7,q,D,bL,cW,w,cQ,cR,U] [2,ck,bX,lZ,oi,b4,el,3638540210,oo,q4,rH,yq,ch,e3,ht,bY,cg],p [be,d,l,z,b,e,bg,M,x,b7,q,bk,D,bm,cX,bT,U] [60,iT,lg,43648349369,50125966884,d7,130653735,15073782837,5816555271,34528692211,zO,20629030638,zP,iP,20118733890,gv,iK],p [be,d,l,z,f,b1,e,i,q,bk,D,bm,cX,w,eV,cc,U] [6,dZ,cT,3402733438,2640045764,1544444910,b6,gT,wz,2602698628,tc,cS,qP,hC,wT,fP,cJ],p [be,d,l,z,b,b1,e,i,b7,q,D,bm,cX,w,dq,b9,U] [6,dZ,cT,8287486331,760684755,lx,b6,gT,3363383383,8529304584,tc,cS,qP,hC,fP,11894816886,cJ],p [be,d,l,z,f,e,i,y,b7,q,D,bm,cX,w,cQ,cR,U] [2,ck,bX,lZ,oi,b4,el,3638540210,oo,q4,rH,ch,yq,e3,ht,bY,cg],p [be,l,z,b,f,c,o,e,g,i,x,cx,q,bM,bv,J,bo,qn] [15,hX,wp,ru,wE,w9,rc,1500,gW,gv,xa,y8,tT,-9840413664,zH,hN,hH,iR],p [be,z,b,f,c,o,e,g,i,x,cx,q,bM,bv,J,bo,qo,N] [15,wp,ru,wE,w9,rc,1500,gW,gv,xa,y8,tT,-9840413664,zH,hN,hH,iR,hX],p [be,l,z,b,b1,e,bg,x,b7,q,bM,bv,J,bo,dd,b9,bT] [12,ix,6666766810,7962290313,1057984208,bE,26130747,2168229910,8968641506,25129358232,20827321888,-345459036,ik,ib,4023746778,18513062222,ig],p [be,l,z,e,i,q,bM,bv,J,bo,dd,b9,w,db,cc,Ak,gl] [2,bX,1806945648,b4,el,1292036529,3657934966,tS,ch,cg,rR,j5,e3,1033008059,bI,2073571769,2580831088],p [be,l,z,e,i,q,bM,bv,J,bo,dd,b9,w,eV,cc,gM,Al] [164,8958020792,217669875476,16400,63903446650,75772865560,239602407576,-4721273492,4502816144,2736917444,9865871919,274731379864,48339659854,7912945940,6785991962,293446185036,9323917016],p [be,l,z,b,b1,e,i,q,bM,bv,J,bo,b9,w,eV,gM,tN] [6,cT,3268100246,5731824158,3656537932,b6,gT,-1019324018,1182937688,qs,cS,cJ,7703432152,hC,2637213914,2248902228,bK],p [be,l,z,e,i,q,bM,bv,J,bo,dd,b9,w,gM,hq,eV,Ar] [8,xG,1066713080,800,3117241300,1535817548,7367082728,-230306024,219649568,133508168,1135073299,8625865912,2358032188,2602698628,4661958508,5161662176,dV],p [be,l,z,b,e,i,b7,q,bM,bv,J,bo,b9,w,gM,hq,As] [6,cT,10073234287,6117928623,b6,gT,1577635427,3172060716,3255165448,qs,cS,cJ,11894816886,hC,5357243868,lx,fP],p [be,l,z,b,e,i,b7,q,bM,bv,J,bo,b9,w,gM,Av,Aw] [6,cT,6444610792,4712500140,b6,gT,2097917282,6293751846,7417420288,qs,cS,cJ,10340646066,hC,2248902228,bK,ll],p [be,l,f,bc,e,i,y,b7,q,bM,bv,J,bo,dd,w,cQ,cR] [2,bX,oi,lZ,b4,el,2338405878,oo,q4,3657038960,tS,ch,cg,yq,e3,ht,bY],p [be,l,z,b,e,h,q,bk,bM,bv,J,bo,dd,cO,eC,bb,cc] [6,cT,dD,wT,b6,e2,wz,5172595946,6826661360,qs,cS,cJ,qP,-10349737718,1025452408,ll,fP],p [be,l,z,b,f,c,o,e,g,i,x,cx,q,cD,cE,J,bo,lI] [15,hX,wp,ru,wE,w9,rc,1500,gW,gv,xa,y8,tT,-9696472399,wj,hN,hH,iR],p [be,z,b,f,c,e,g,i,x,b7,cx,q,cD,cE,J,bo,lJ,N] [9,9131973121,1987176366,164533614,6953489286,900,233125623,854110251,hC,rc,3476744643,-4630045743,-5161645529,hZ,247105764,150196689,895033986,491598702],p [be,l,z,bc,e,bg,i,M,x,b7,q,bk,cD,cE,J,bo,lK] [6,cT,6867263474,504121020,b6,bK,e2,188857968,1116063438,1519847518,3598896198,2132900910,4397564554,ck,cS,cJ,873059721],p [be,l,z,b,c,e,g,h,i,x,b7,cx,q,bk,e6,dP,J,bo] [1,54622078,1144649663,615978612,rI,bD,bI,3917467,90983672,199114327,91696497,187408519,-111433355,193673152,23933491,28788253,27456196,16688521],p [bi,l,b,f,b1,c,o,e,g,h,x,ba,A,y,go,cv,cp,dt] [30,fZ,25326424548,15246378986,fv,jZ,iM,cH,f6,fy,f4,hv,r8,hp,1229208057,fJ,ob,fB],p [bi,l,j,b,f,b1,c,o,e,g,h,x,ba,A,go,cv,cp,U] [30,fZ,hp,hB,ga,fv,jZ,iM,cH,f6,fy,f4,hv,r8,2477610267,fJ,ob,fB]]
@[reducible] def c36:List FQ.C:=[p [bi,l,j,b,f,b1,c,o,e,g,h,x,ba,A,I,bm,cp,U] [30,fZ,hp,hB,ga,fv,jZ,iM,cH,f6,fy,f4,hv,r8,j3,fJ,ob,fB],p [bi,l,j,b,f,b1,c,o,e,g,h,x,I,bm,cp,bH,bv,U] [30,fZ,hp,hB,ga,fv,jZ,iM,cH,f6,fy,f4,j3,fJ,ob,r8,zq,fB],p [bi,l,j,b,f,b1,c,o,e,g,h,x,I,bm,cp,cD,cE,U] [30,fZ,hp,hB,ga,fv,jZ,iM,cH,f6,fy,f4,j3,fJ,ob,-19097774954,il,fB],p [bi,l,j,b,f,b1,c,o,e,g,h,x,I,bm,cp,e6,dP,U] [30,fZ,hp,hB,ga,fv,jZ,iM,cH,f6,fy,f4,j3,fJ,ob,od,hv,fB],p [bi,l,b,bc,c,e,h,bg,M,x,ba,y,dg,da,e7,gE,bz,U] [1,eg,2036280280,582927799,f2,bD,eP,de,671842763,de,ee,450505246,522418067,123404322,992580235,ey,180511277,et],p [bi,l,b,bc,c,e,h,bg,M,x,ba,y,dg,da,e7,jA,bf,U] [1,eg,2036280280,582927799,f2,bD,eP,de,671842763,de,ee,450505246,522418067,123404322,992580235,150799010,ey,et],p [bi,l,b,bc,c,e,h,bg,M,x,ba,y,dg,da,e7,bL,bm,U] [1,eg,2036280280,582927799,f2,bD,eP,de,671842763,de,ee,450505246,522418067,123404322,992580235,150799010,ey,et],p [bi,d,b,c,o,e,g,ca,i,M,A,y,b8,N,fp,e8,bO,bA] [3,fA,wf,hU,hQ,br,dB,jh,fa,wr,oU,tr,h0,ff,fX,fi,fX,fc],p [bi,d,b,c,o,e,g,ca,i,M,A,y,b8,N,e8,bO,fp,bA] [3,fA,wf,hU,hQ,br,dB,jh,fa,wr,oU,tr,h0,ff,fi,fX,fX,fc],p [bi,d,j,b,c,o,e,g,i,M,A,y,b8,N,e8,bO,fp,bA] [3,fA,jh,yO,hU,hQ,br,dB,fa,g1,oU,xL,h0,ff,fi,fX,fX,fc],p [bi,d,b,c,o,e,g,ca,i,M,A,y,b8,fq,bQ,e9,bO,bn] [3,fA,wf,hU,hQ,br,dB,jh,fa,wr,oU,tr,h0,fX,ff,fi,fX,fc],p [bi,d,b,c,o,e,g,ca,i,M,A,y,b8,bQ,e9,bO,fq,bn] [3,fA,wf,hU,hQ,br,dB,jh,fa,wr,oU,tr,h0,ff,fi,fX,fX,fc],p [bi,d,j,b,c,o,e,g,i,M,A,y,b8,bQ,e9,bO,fq,bn] [3,fA,jh,yO,hU,hQ,br,dB,fa,g1,oU,xL,h0,ff,fi,fX,fX,fc],p [bi,d,j,b,c,o,e,g,i,M,y,b8,D,bQ,bZ,bO,fU,bn] [3,fA,jh,yO,hU,hQ,br,dB,fa,g1,xL,h0,1684329759,ff,fi,fX,fX,fc]]
@[reducible] def c37:List FQ.C:=[p [bi,d,f,c,o,e,g,h,x,A,y,cx,jI,q,bw,N,lF,U] [6,eZ,iM,7280780480,1360655494,b6,gR,iW,1499807770,5351882550,4666946564,2860463264,4221070758,-4360271034,1518009807,dy,dz,dk],p [bi,d,l,bc,b1,c,e,g,i,x,A,y,q,cb,V,bA,qj,gl] [24,936604464,1335792048,28943420728,3617092180,796793832,hh,624488976,926214960,5381754440,4523055168,7225933200,-8998846620,3961527849,237698136,998721768,25326904548,79596845824],p [bi,d,l,j,b,c,e,g,h,y,q,D,cb,V,bA,eT,bb,jJ] [1,ee,eg,680359747,3540775011,f2,bD,de,eP,1731296182,iy,1922114747,-98758262,ey,et,2110575379,e4,iy],p [bi,d,l,j,b,c,o,e,g,h,A,y,q,cb,V,bA,bb,hq] [10,il,lp,2582446712,5859694804,xM,xB,gr,gV,rK,y9,428358788,qx,qE,lC,lk,f4,js],p [bi,d,l,j,b,c,o,e,g,ca,M,A,q,cb,V,bA,dQ,eB] [10,il,lp,3010805500,5431336016,xM,xB,gr,gV,7070680062,428358788,y9,qx,qE,lC,lk,rK,js],p [bi,d,j,b,f,c,o,e,g,h,x,A,cx,q,hr,N,J,bo] [30,hv,wD,ye,ga,wR,wV,cH,f6,fy,f4,od,fv,tO,j3,fZ,fJ,fB],p [bi,d,l,f,c,o,e,g,h,b0,x,A,y,q,cG,bt,bn,qk] [2,dm,du,5628174344,1473439072,1407039586,b4,52040748,77184580,7081534022,2860447264,4598008022,602161100,-2860447264,506003269,dx,dC,2814047172],p [bi,d,l,j,b,c,e,g,h,q,D,cG,bt,bn,h3,bb,b9,jK] [1,ee,eg,xf,1809478829,f2,bD,de,eP,iy,1922114747,-98758262,ey,et,2110575379,e4,1731296182,iy],p [bi,d,l,f,c,o,e,g,h,A,y,q,bt,bn,h3,bb,i0,lG] [1,ee,eg,1383863540,736719536,703519793,bD,de,eP,274990935,xf,-418217094,ey,et,616989490,e4,418217094,1012006538],p [bi,d,l,j,b,c,e,g,h,A,q,cG,bt,bn,bb,b9,i0,ql] [8,xh,xI,2408644400,14475830632,265597944,800,wK,308738320,1507685056,-2999615540,1320509283,79232712,xl,5999231080,13850369456,2999615540,8442301516],p [bi,d,l,b,c,o,e,g,h,A,y,q,cG,bt,bn,bb,cO,eC] [10,il,lp,8442141516,xM,xB,gr,gV,rK,y9,3010805500,qx,qE,lC,lk,f4,-2582446712,qx],p [bi,d,l,j,b,c,o,e,g,ca,M,A,q,cG,bt,bn,dQ,eB] [10,il,lp,3010805500,5431336016,xM,xB,gr,gV,7070680062,428358788,y9,qx,qE,lC,lk,rK,js],p [bi,d,z,f,b1,c,e,bg,x,b7,bk,D,bp,N,bf,bT,bl,gH] [2,dm,2228273369,8618524796,312324383,dL,b4,oH,435615440,206238165,x5,297933846,zI,du,dx,19296145,dC,3165897962],p [bi,d,j,b,c,e,q,D,bp,N,bf,bT,bl,b9,bb,i1,zb,h6] [8,xh,5408259940,43272139816,265597944,800,2999615540,10490777104,2820317053,xI,79232712,599923108,xl,13850369456,4181908224,2090954112,391760116,38438456916],p [bi,d,f,c,e,y,q,dh,D,bp,N,bf,bT,bl,cd,bb,i1,lM] [1,ee,5158595402,f2,bD,6889891584,130101870,1989669673,8780325685,-2318185014,eg,ey,de,et,2479369818,620678557,65489206,7836892048],p [bi,d,j,b,c,e,q,D,bp,N,bf,bT,bl,cd,b9,bb,i1,h6] [4,i5,3683530260,12233827124,i3,bq,520407480,3286587972,675608309,hF,im,tW,i9,om,6925184728,2482714228,261956824,8445825268],p [bi,d,f,c,e,bg,y,q,dh,D,bp,N,bf,bT,bl,cd,bb,lM] [16,624402976,54115211028,531195888,1600,261956824,81815949940,1033802624,22011333868,99096032768,-25597604571,890528032,158465424,wq,665814512,31942190780,10454770560,87799468524],p [bi,d,j,b,c,e,q,D,bp,N,bf,bT,bl,cd,b9,bb,h6,Ac] [4,i5,3683530260,12233827124,i3,bq,520407480,3286587972,675608309,hF,im,tW,i9,om,6925184728,2482714228,8445825268,261956824],p [bi,d,j,b,c,e,bg,q,D,bp,N,bf,bl,cd,b9,bb,h6,Ad] [4,i5,4099856244,4011388940,i3,bq,tW,tW,2453936004,363363821,hF,im,i9,2791452548,6925184728,2690877220,3866239444,wq],p [bi,d,c,e,ca,y,b7,q,D,bp,N,bf,bT,bl,b9,eB,jN,zc] [2,dm,dL,b4,1241357114,34775423,2050562995,4483116374,1886867274,-717924004,du,dx,52040748,dC,3427816941,1928776351,2878152412,130978412],p [bi,d,b,c,e,bg,ca,b7,q,D,bp,N,bf,bl,b9,jN,zd,tI] [3,fA,108862122,tx,br,dB,g4,966559861,2977740705,3773571725,-452397030,ff,fi,fc,5193888546,1947862633,fa,4041452044],p [bi,d,j,b,c,e,bg,ca,q,dh,D,bp,N,bf,bT,bl,b9,tJ] [10,il,18210168016,3739699115,331997430,gr,163723015,6534231600,646126640,2782150102,18035286218,-2279835900,lp,lC,96480725,lk,17312961820,8988935672],p [bi,d,b1,c,e,i,A,b7,q,bk,bp,N,bf,w,eV,bl,gH,qm] [8,xh,9033144656,265597944,800,2999615540,3279482326,1603907941,-677698293,2576661729,-790066096,xI,79232712,2690877220,3543722540,xl,11099997421,wK],p [bi,d,c,e,i,y,q,D,bp,N,bf,w,db,cc,bl,cd,b9,yX] [62,2419561532,2058384066,6200,23247020435,7951769690,92601989757,220013461200,-34727644884,3450796124,614053518,20854298455,63997357117,2860463264,2580031234,53282132707,99388593594,4107663340],p [bi,d,j,b,c,e,i,q,D,bp,N,bf,w,db,bl,cd,b9,yY] [2,dm,2101968870,3618957658,dL,b4,e4,iy,2483558000,-197516524,du,dx,gY,iy,dC,2180143517,3462592364,52040748],p [bi,d,b,c,e,h,y,q,D,bp,N,bf,cc,bl,cd,cO,eC,bb] [1,ee,4195114384,f2,bD,eP,2932063409,1200743227,2962929707,qu,eg,ey,hc,et,2630982859,-1200767227,1070641357,e4],p [bi,d,b,c,e,i,b7,q,D,bp,N,bf,w,gI,dq,bl,b9,cd] [18,702453348,9949602172,597595374,1800,6749134965,9546293022,26297045406,24514897278,-4119482376,1001844036,178273602,6054473745,3243114524,234183366,749041326,39090113120,4130935290],p [bi,d,j,f,c,e,i,y,b7,q,D,bp,N,bf,w,cQ,cR,bl] [6,eZ,yc,y2,eY,b6,g4,w0,yb,wt,11416906646,-2153772012,dy,dz,g1,x9,gR,dk],p [bi,d,l,j,b,c,e,bg,x,y,b7,q,bk,D,bL,cW,bT,U] [6,eZ,dy,402382628,5576389113,eY,b6,98233809,1306846320,4639415964,2847639308,7623747588,1110378702,7225597462,1367901540,dz,t6,dk],p [bi,d,l,j,b,f,c,e,i,q,bk,D,bL,cW,w,db,cc,U] [6,eZ,dy,644600876,3478222556,6012556084,eY,b6,g4,1942493644,4100083294,yr,o3,dz,g1,1161882424,dB,dk],p [bi,d,l,b,c,e,i,y,b7,q,bk,dh,D,bL,cW,w,dq,U] [6,eZ,dy,2561600992,eY,b6,g4,1407143284,206133600,zy,2635464062,1258485632,yr,o3,dz,g1,dB,dk]]
@[reducible] def c38:List FQ.C:=[p [bi,d,l,j,f,c,e,i,y,b7,q,D,bL,cW,w,cQ,cR,U] [6,eZ,dy,yc,y2,eY,b6,g4,w0,yb,wt,11416906646,2153772012,dz,g1,x9,gR,dk],p [bi,d,l,j,b,c,e,bg,x,y,b7,q,bk,D,bm,cX,bT,U] [6,eZ,dy,402382628,5576389113,eY,b6,98233809,1306846320,4639415964,2847639308,7623747588,1110378702,7225597462,dz,1367901540,t6,dk],p [bi,d,l,j,b,f,c,e,i,q,bk,D,bm,cX,w,db,cc,U] [6,eZ,dy,644600876,3478222556,6012556084,eY,b6,g4,1942493644,4100083294,yr,dz,o3,g1,1161882424,dB,dk],p [bi,d,l,b,c,e,i,y,b7,q,bk,dh,D,bm,cX,w,dq,U] [6,eZ,dy,2561600992,eY,b6,g4,1407143284,206133600,zy,2635464062,1258485632,yr,dz,o3,g1,dB,dk],p [bi,d,l,j,f,c,e,i,y,b7,q,D,bm,cX,w,cQ,cR,U] [6,eZ,dy,yc,y2,eY,b6,g4,w0,yb,wt,11416906646,dz,2153772012,g1,x9,gR,dk],p [bi,l,j,b,f,c,o,e,g,h,x,cx,q,bM,bv,J,bo,qn] [30,fZ,wD,ye,ga,wR,wV,cH,f6,fy,f4,fv,tO,-19488026814,zq,fJ,fB,j3],p [bi,j,b,f,c,o,e,g,h,x,cx,q,bM,bv,J,bo,qo,N] [30,wD,ye,ga,wR,wV,cH,f6,fy,f4,fv,tO,-19488026814,zq,fJ,fB,j3,fZ],p [bi,l,j,b,c,e,bg,x,y,b7,q,bk,bM,bv,J,bo,dd,bT] [6,dy,402382628,5576389113,eY,b6,98233809,1306846320,4639415964,2847639308,7623747588,1110378702,6991446346,qv,dz,dk,1367901540,t6],p [bi,l,j,b,f,c,e,i,q,bk,bM,bv,J,bo,dd,w,db,cc] [6,dy,644600876,3478222556,6012556084,eY,b6,g4,1942493644,4100083294,7019495690,qv,dz,dk,o3,g1,1161882424,dB],p [bi,l,b,c,e,i,y,b7,q,bk,dh,bM,bv,J,bo,dd,w,dq] [6,dy,2561600992,eY,b6,g4,1407143284,206133600,zy,2635464062,1258485632,7019495690,qv,dz,dk,o3,g1,dB],p [bi,l,j,f,c,e,i,y,b7,q,bM,bv,J,bo,dd,w,cQ,cR] [6,dy,yc,y2,eY,b6,g4,w0,yb,wt,11182755530,qv,dz,dk,2153772012,g1,x9,gR],p [bi,l,j,b,f,c,o,e,g,h,x,cx,q,cD,cE,J,bo,lI] [30,fZ,wD,ye,ga,wR,wV,cH,f6,fy,f4,fv,tO,-19097774954,il,fJ,fB,j3],p [bi,j,b,c,o,e,g,h,b0,x,b7,bk,cD,cE,J,bo,lJ,N] [36,15355632128,27098953968,7344175998,6148985250,3600,936733464,1389322440,13654051092,13550196984,4516732328,6045131142,1208423332,468302232,356547204,1498082652,-480804807,2003688072],p [bi,l,j,b,c,e,bg,i,x,y,b7,q,bk,cD,cE,J,bo,lK] [3,ff,394152764,964708854,tx,br,dB,fa,gY,1528566037,941416029,2229589904,748150801,2299795079,ee,fi,fc,452397030],p [bi,l,j,b,f,b1,c,o,e,g,h,x,q,bk,e6,dP,J,bo] [3,ff,tr,2527795012,2418184663,109730349,hU,hQ,br,dB,fa,e4,-859634234,qE,34938709,fA,fi,fc]]
@[reducible] def c39:List FQ.C:=[p [bs,d,j,b,f,b1,c,o,e,g,h,x,A,b8,N,e8,bx,jB,bA] [6,dN,fG,oF,lX,oj,fe,fb,dO,dX,gs,gu,xq,hd,dJ,dA,hY,hY,dH],p [bs,d,j,b,f,b1,c,o,e,g,h,x,A,b8,bQ,e9,bx,jC,bn] [6,dN,fG,oF,lX,oj,fe,fb,dO,dX,gs,gu,xq,hd,dJ,dA,hY,hY,dH],p [bs,d,j,b,f,b1,c,o,e,g,h,x,A,b8,bQ,bZ,bx,gg,bn] [6,dN,fG,oF,lX,oj,fe,fb,dO,dX,gs,gu,xq,hd,dJ,dA,hY,hY,dH],p [bs,d,j,b,f,b1,c,o,e,g,h,x,A,b8,bQ,bZ,bx,AD,bn] [6,dN,fG,oF,lX,oj,fe,fb,dO,dX,gs,gu,164721714,hd,dJ,dA,hY,hY,dH],p [bs,d,j,b,f,b1,c,o,e,g,h,x,A,b8,gg,bQ,bZ,bx,bn] [6,dN,fG,oF,lX,oj,fe,fb,dO,dX,gs,gu,xq,hd,hY,dJ,dA,hY,dH],p [bs,d,j,b,c,o,e,g,h,b0,x,co,b8,eA,cM,D,bZ,bx,dE] [6,dN,fG,2549044056,fe,fb,dO,dX,gs,4781662722,1233342792,2666436636,593348441,883896584,dJ,732135426,dA,dJ,dH],p [bs,b,c,o,e,g,h,i,M,ba,y,b8,jE,bH,gF,dp,bO,fU,gk] [6,ox,fe,fb,dO,dX,oR,qa,j1,dN,fG,gx,dJ,90655223526,dH,dA,2598560704,1839441166,204391566],p [bs,b,c,o,e,g,h,b0,co,bC,ba,y,b8,bH,gF,dp,lD,lE,gk] [6,5488511960,fe,fb,dO,dX,gs,3363931338,2418048856,j1,dN,4645593016,gx,90655223526,dH,dA,dJ,cZ,204391566],p [bB,d,j,b,f,b1,c,o,e,g,h,x,A,b8,N,iG,jB,zX,bx] [60,qc,l8,lb,jV,l5,yL,tZ,lr,iN,lB,ha,37532662848,wn,l0,ot,lw,l3,lw],p [bB,d,j,b,f,b1,c,o,e,g,h,x,A,b8,jC,bQ,fr,zY,bx] [60,qc,l8,lb,jV,l5,yL,tZ,lr,iN,lB,ha,37532662848,wn,lw,l0,ot,l3,lw],p [bB,d,j,b,f,b1,c,o,e,g,h,x,A,b8,gg,bQ,zZ,z2,bx] [60,qc,l8,lb,jV,l5,yL,tZ,lr,iN,lB,ha,37532662848,wn,lw,l0,ot,l3,lw],p [bB,j,b,f,b1,c,o,e,g,h,x,ba,b8,N,iG,AW,bH,AX,bx] [60,l8,lb,jV,l5,yL,tZ,lr,iN,lB,ha,qc,wn,l0,52367439,2393701101,45716625888,l3,lw],p [bd,d,j,b,f,b1,c,o,e,g,h,x,A,b8,N,e8,bx,jB,bA] [12,jm,qR,t8,rk,rN,rw,rj,bE,j2,ji,ii,yx,ro,lv,j7,iU,iU,ia]]
@[reducible] def c40:List FQ.C:=[p [bd,d,j,b,f,b1,c,o,e,g,h,x,A,b8,bQ,e9,bx,jC,bn] [12,jm,qR,t8,rk,rN,rw,rj,bE,j2,ji,ii,yx,ro,lv,j7,iU,iU,ia],p [bd,d,j,b,f,b1,c,o,e,g,h,x,A,b8,bQ,bZ,bx,gg,bn] [12,jm,qR,t8,rk,rN,rw,rj,bE,j2,ji,ii,yx,ro,lv,j7,iU,iU,ia],p [bd,d,j,b,f,b1,c,o,e,g,h,x,A,b8,gg,bQ,bZ,bx,bn] [12,jm,qR,t8,rk,rN,rw,rj,bE,j2,ji,ii,yx,ro,iU,lv,j7,iU,ia],p [bd,d,j,b,W,c,e,g,h,b0,x,bW,b8,eA,cM,D,bZ,bx,dE] [2,ci,wP,1823037060,159547577,cz,b4,ho,ek,523715498,xH,752010952,334577908,846760849,cj,256070360,cm,cj,cl],p [bd,b,c,o,e,g,h,i,M,ba,y,b8,jE,bH,gF,dp,bO,fU,gk] [6,o6,o5,lW,b6,dF,lY,lS,oX,eL,gc,og,d6,941755512,d9,d4,2471740001,1961962055,ln],p [bd,b,c,o,e,g,h,bW,co,ba,y,b8,eA,bH,gF,dp,lD,lE,gk] [6,4490558211,1118518014,758594532,b6,dF,gy,738843792,1968479073,eL,gc,307433816,2728719665,941755512,d9,d4,d6,ia,ln],p [bh,d,j,b,f,b1,c,o,e,g,h,x,A,b8,N,e8,bx,jB,bA] [30,hx,h8,he,fN,fw,yC,y7,cH,fR,fz,f5,oe,yk,g0,fK,jg,jg,fC],p [bh,d,j,b,f,b1,c,o,e,g,h,x,A,b8,bQ,e9,bx,jC,bn] [30,hx,h8,he,fN,fw,yC,y7,cH,fR,fz,f5,oe,yk,g0,fK,jg,jg,fC],p [bh,d,j,b,f,b1,c,o,e,g,h,x,A,b8,bQ,bZ,bx,gg,bn] [30,hx,h8,he,fN,fw,yC,y7,cH,fR,fz,f5,oe,yk,g0,fK,jg,jg,fC],p [bh,d,j,b,f,b1,c,o,e,g,h,x,A,b8,gg,bQ,bZ,bx,bn] [30,hx,h8,he,fN,fw,yC,y7,cH,fR,fz,f5,oe,yk,jg,g0,fK,jg,fC]]
@[reducible] def c41:List FQ.C:=[p [bh,d,j,b,W,c,e,g,h,b0,x,bW,b8,eA,cM,D,bZ,bx,dE] [1,ef,334120560,878707697,58479841,eR,bD,dI,e0,314383607,ic,396746604,170045797,417526217,eh,116683000,ez,eh,eu],p [bh,j,b,c,o,e,g,i,M,ba,y,b8,jE,bH,gF,dp,bO,fU,gk] [3,jp,yF,iB,iu,br,dn,di,g2,eW,xN,h1,eK,457887480,eI,eN,1381851622,963391336,89523927],p [bh,j,b,c,e,g,h,bW,co,ba,y,b8,eA,bH,gF,dp,lD,lE,gk] [6,1193424510,5997808353,g7,b6,iO,iX,2380479624,1069224555,fh,811298850,573080254,3664688725,915774960,eb,ei,ed,hn,179047854],p [bj,d,z,b,f,b1,c,o,e,g,h,x,A,b8,N,e8,bx,jB,bA] [60,gw,fo,hl,hb,hg,hy,hy,d7,dj,f3,gQ,oN,qO,f1,eQ,jy,jy,eM],p [bj,d,z,b,f,b1,c,o,e,g,h,x,A,b8,bQ,e9,bx,jC,bn] [60,gw,fo,hl,hb,hg,hy,hy,d7,dj,f3,gQ,oN,qO,f1,eQ,jy,jy,eM],p [bj,d,z,b,f,b1,c,o,e,g,h,x,A,b8,bQ,bZ,bx,gg,bn] [60,gw,fo,hl,hb,hg,hy,hy,d7,dj,f3,gQ,oN,qO,f1,eQ,jy,jy,eM],p [bj,d,z,b,f,b1,c,o,e,g,h,x,A,b8,gg,bQ,bZ,bx,bn] [60,gw,fo,hl,hb,hg,hy,hy,d7,dj,f3,gQ,oN,qO,jy,f1,eQ,jy,eM],p [bj,d,z,b,c,o,e,g,h,b0,x,bC,b8,eA,cM,D,bZ,bx,dE] [6,eJ,5831900001,2945732157,cY,cY,b6,bK,ew,2164677627,wc,2710628073,591943213,942025561,es,704538906,ev,es,ep],p [bj,z,b,c,o,e,g,h,b0,M,ba,b8,jE,bH,gF,dp,bO,fU,gk] [6,dD,jW,cY,cY,b6,bK,ew,oY,ip,eJ,fE,es,826848030,ep,ev,2783269841,1922320001,145895256],p [bj,z,b,c,o,e,g,i,M,bC,ba,b8,eA,bH,gF,dp,lD,lE,gk] [6,5309818294,3455265874,cY,cY,b6,bK,ew,304338502,3232709780,eJ,fE,2333829902,826848030,ep,ev,es,cL,145895256],p [be,d,z,b,f,b1,c,o,e,g,h,x,A,b8,N,e8,bx,jB,bA] [60,iT,fo,rF,qK,rb,hu,hu,d7,dj,t4,qX,xv,qQ,lg,iP,gd,gd,iK],p [be,d,z,b,f,b1,c,o,e,g,h,x,A,b8,bQ,e9,bx,jC,bn] [60,iT,fo,rF,qK,rb,hu,hu,d7,dj,t4,qX,xv,qQ,lg,iP,gd,gd,iK]]
@[reducible] def c42:List FQ.C:=[p [be,d,z,b,f,b1,c,o,e,g,h,x,A,b8,bQ,bZ,bx,gg,bn] [60,iT,fo,rF,qK,rb,hu,hu,d7,dj,t4,qX,xv,qQ,lg,iP,gd,gd,iK],p [be,d,z,b,f,b1,c,o,e,g,h,x,A,b8,gg,bQ,bZ,bx,bn] [60,iT,fo,rF,qK,rb,hu,hu,d7,dj,t4,qX,xv,qQ,gd,lg,iP,gd,iK],p [be,d,z,b,c,o,e,g,h,b0,x,bC,b8,eA,cM,D,bZ,bx,dE] [2,ck,1941887323,1037221295,rI,rI,b4,bY,fg,657931257,xG,905622035,200485406,354347811,bX,257485166,ch,bX,cg],p [be,z,b,c,o,e,g,h,b0,M,ba,b8,jE,bH,gF,dp,bO,fU,gk] [6,dD,jX,eH,eH,b6,bK,e2,q2,ir,dZ,l2,cT,867239268,cJ,cS,2488184801,1960190081,494211528],p [be,z,b,c,o,e,g,i,M,bC,ba,b8,eA,bH,gF,dp,lD,lE,gk] [3,2887119995,1691374361,jq,jq,br,fP,ig,384380099,1384144042,hZ,iC,1104040759,433619634,iq,iD,i8,cJ,247105764],p [be,d,l,z,f,c,o,e,g,h,Dw,A,q,cb,V,bA,bb,Dx,Dy] [3,hZ,i8,4271264037,2167178291,1834375331,1834375331,br,fP,ig,xr,5442302241,-3569729931,636074887,iD,iq,gT,xr,2967153556],p [bi,d,j,b,f,b1,c,o,e,g,h,x,A,b8,N,e8,bx,jB,bA] [30,hv,hp,hB,ga,fv,yn,y5,cH,f6,fy,f4,od,yj,fZ,fJ,jf,jf,fB],p [bi,d,j,b,f,b1,c,o,e,g,h,x,A,b8,bQ,e9,bx,jC,bn] [30,hv,hp,hB,ga,fv,yn,y5,cH,f6,fy,f4,od,yj,fZ,fJ,jf,jf,fB],p [bi,d,j,b,f,b1,c,o,e,g,h,x,A,b8,bQ,bZ,bx,gg,bn] [30,hv,hp,hB,ga,fv,yn,y5,cH,f6,fy,f4,od,yj,fZ,fJ,jf,jf,fB],p [bi,d,j,b,f,b1,c,o,e,g,h,x,A,b8,gg,bQ,bZ,bx,bn] [30,hv,hp,hB,ga,fv,yn,y5,cH,f6,fy,f4,od,yj,jf,fZ,fJ,jf,fB]]
@[reducible] def c43:List FQ.C:=[p [bi,d,j,b,W,c,e,g,h,b0,x,bW,b8,eA,cM,D,bZ,bx,dE] [1,ee,xf,906511074,58242489,f2,bD,de,eP,313025187,hF,395033048,169311569,415708949,eg,116179237,ey,eg,et],p [bi,j,b,c,o,e,g,i,M,ba,y,b8,jE,bH,gF,dp,bO,fU,gk] [3,jh,yO,hU,hQ,br,dB,fa,g1,fA,xL,h0,ff,455910795,fc,fi,1375886900,959232452,89136801],p [bi,j,b,c,e,g,h,bW,co,ba,y,b8,eA,bH,gF,dp,lD,lE,gk] [6,998865786,6161316291,eY,b6,gR,iW,2370198288,1064612511,eZ,807617514,570605398,3648868993,911821590,dk,dz,dy,499360884,178273602]]
@[reducible] def c44:List FQ.C:=[p [bs,j,b,f,b1,c,o,e,g,h,x,ba,b8,N,cM,bH,gh,gi,bx,jD] [6,fG,oF,lX,oj,fe,fb,dO,dX,gs,gu,dN,hd,122625423,185710275,93528264558,dH,dA,636494115,204391566],p [bs,j,b,f,b1,c,o,e,g,h,x,co,ba,b8,cM,bH,gh,gi,bx,gj] [2,622173488,955745904,243080390,570093834,458002493,390810479,xe,dl,376690086,442065550,45441496,xd,398131187,tV,31230567226,75130640,22710174,253039846,dA],p [bs,j,b,b1,c,o,e,g,h,b0,x,ba,b8,cM,bH,h2,dp,gj,qg,bx] [6,fG,2210191648,139861448,fe,fb,dO,dX,gs,1481903898,1911047608,dN,865870529,dJ,92706132582,dH,dA,1093861390,643077550,512727264],p [bs,b,AF,c,o,e,g,h,b0,x,co,ba,y,b8,cM,bH,h2,dp,tz,bx] [6,4327509851,250797739,872412001,670835959,dO,dX,gs,5775338324,2050909056,1936925041,dN,fG,865870529,dJ,92706132582,dH,dA,cZ,512727264],p [bd,j,b,f,b1,c,o,e,g,h,x,ba,b8,N,cM,bH,gh,gi,bx,jD] [12,qR,t8,rk,rN,rw,rj,bE,j2,ji,ii,jm,ro,267753975,397398621,7998228984,ia,j7,751801917,1044631548],p [bd,j,b,b1,c,o,e,g,h,x,bC,ba,y,b8,cM,bH,gh,gi,bx,gj] [9,1252613488,5377274762,1493246888,2231909865,1692024642,900,os,342601092,1565420788,2317440543,363303144,2121205745,1295995668,498864447,4471300944,132901236,261157887,764666919,783473661],p [bd,j,b,f,b1,c,o,e,g,h,x,ba,h5,cM,tL,bH,gh,gi,gk,jD] [42,4929767220,21374830194,6065630264,12633340138,19553479878,17034015504,4200,1096838442,1598805096,10910204522,1695414672,18275801016,98358339,2229675747,30135833244,620205768,1218736806,1338769875,5885886165],p [bd,j,b,f,b1,c,o,e,g,h,x,co,ba,b8,cM,bH,h2,dp,tz,bx] [9,1056378690,4636525521,1123356374,3080282533,2231909865,1692024642,900,os,342601092,2049069899,433246605,363303144,1986223920,498864447,6541985700,132901236,261157887,ow,1282338108],p [bh,j,b,f,b1,c,o,e,g,h,x,ba,h5,N,cM,bH,gh,gi,bx,jD] [30,h8,he,fN,fw,l1,jY,cH,fR,fz,f5,hx,13534340892,665715483,1011263997,r9,fC,fK,3518887377,895239270],p [bh,j,b,f,b1,c,o,e,g,h,x,ba,h5,cM,tL,bH,gh,gi,bx,gj] [21,7016531760,10256277183,3302882761,6288612509,10002695709,8636572461,2100,548795856,813949731,5272083523,823082484,8941466238,1134837642,39047994,14765908392,877668183,208889163,2890174008,665715483],p [bh,j,b,b1,c,o,e,g,h,x,ba,y,h5,cM,bH,h2,dp,gj,qg,bx] [3,644014735,1408435730,275732711,1221409695,1026249231,br,dn,di,dM,eW,358346945,862258650,eK,1486774980,eI,eN,613969299,363206961,257221875],p [bh,j,b,c,o,e,g,h,b0,x,bC,ba,y,b8,cM,bH,h2,dp,gj,bx] [1,548720456,377567673,263426790,198373302,bD,dI,e0,517870685,342962500,242137974,ef,27538078,143709775,eh,495591660,eu,ez,fm,85740625],p [bj,z,b,f,b1,c,o,e,g,h,x,ba,b8,N,cM,bH,gh,gi,bx,jD] [60,fo,hl,hb,hg,hy,hy,d7,dj,f3,gQ,gw,qO,1280955669,2027559171,rJ,eM,eQ,7328542731,1458952560],p [bj,z,b,f,b1,c,o,e,g,h,x,ba,b8,cM,tL,bH,gh,gi,bx,gj] [6,dD,3318373116,927265400,1790016298,cY,cY,b6,bK,ew,en,eJ,1249276473,293753073,37098411,4122253746,ep,ev,823851429,182993667],p [bj,z,b,bc,c,o,e,g,h,b0,x,ba,b8,cM,bH,h2,dp,gj,qg,bx] [6,dD,2915122678,522362066,cY,cY,b6,bK,ew,1204792626,1906986960,eJ,786470221,es,2733834990,ep,ev,1340009297,809910941,476746740],p [bj,z,b,c,o,e,g,h,b0,x,bC,ba,b8,eA,cM,bH,h2,dp,tz,bx] [6,6123690513,2653941645,cY,cY,b6,bK,ew,3623630187,1906986960,2418837561,eJ,786470221,261181033,es,2733834990,ep,ev,cL,476746740],p [be,z,b,f,b1,c,o,e,g,h,x,ba,b8,N,cM,bH,gh,gi,bx,jD] [60,fo,rF,qK,rb,hu,hu,d7,dj,t4,qX,iT,qQ,1274873493,2002451187,39361654656,iK,iP,4005073707,4942115280],p [be,z,b,c,o,e,g,h,dc,b0,x,ba,b8,eA,cM,bH,gh,gi,bx,gj] [6,7214609529,4039057926,eH,eH,b6,bK,e2,1327918545,1660074690,2111978880,dZ,868472554,128486257,cT,2979218148,cJ,cS,527994720,494211528],p [be,z,b,f,b1,c,o,e,g,h,x,ba,b8,cM,bH,h2,dp,gj,qg,bx] [6,dD,3366517860,757398728,1729155334,eH,eH,b6,bK,e2,hf,dZ,1260404922,cT,4155015252,cJ,cS,242583009,42320757,821943996],p [be,z,b,f,b1,c,o,e,g,h,dc,x,ba,b8,cM,bH,h2,dp,tz,bx] [3,4028681028,1925841939,378699364,864577667,jq,jq,br,fP,ig,242583009,el,hZ,630202461,i8,2077507626,iq,iD,cJ,410971998],p [bi,j,b,f,b1,c,o,e,g,h,x,ba,h5,N,cM,bH,gh,gi,bx,jD] [30,hp,hB,ga,fv,jZ,iM,cH,f6,fy,f4,hv,13475913108,662841387,1006898673,r8,fB,fJ,3503703093,891368010],p [bi,j,b,f,b1,c,o,e,g,h,x,ba,h5,cM,tL,bH,gh,gi,bx,gj] [21,6322691550,10875532524,3289227521,6261462229,9296474640,8599280037,2100,546427854,810438090,5249327195,819528906,8902866066,1129934262,38883780,14702164989,873881547,207985869,2877697356,662841387],p [bi,j,b,b1,c,o,e,g,h,x,ba,y,h5,cM,bH,h2,dp,gj,qg,bx] [3,546524281,1497061365,274539343,1121416052,1021816823,br,dB,fa,e4,fA,356717369,858534502,ff,1480354023,fc,fi,611321011,361640569,256110807],p [bi,j,b,c,o,e,g,h,b0,x,bC,ba,y,b8,cM,bH,h2,dp,gj,bx] [3,1544344762,1222522022,hU,hQ,br,dB,fa,1546899167,1024443228,723281138,fA,82178026,429267251,ff,1480354023,fc,fi,dk,256110807]]
end _F622_0
private theorem _k0:FQ.allOk 1 _F622_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F622_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F622_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 3 _F622_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F622_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F622_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _F622_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _F622_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _F622_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 10 _F622_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _F622_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _F622_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 15 _F622_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 16 _F622_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _F622_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F622_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F622_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F622_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _F622_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _F622_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _F622_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 16 _F622_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 16 _F622_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 17 _F622_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 17 _F622_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 17 _F622_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 17 _F622_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 17 _F622_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 17 _F622_0.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 17 _F622_0.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 17 _F622_0.c30=true:=by decide +kernel
private theorem _k31:FQ.allOk 17 _F622_0.c31=true:=by decide +kernel
private theorem _k32:FQ.allOk 17 _F622_0.c32=true:=by decide +kernel
private theorem _k33:FQ.allOk 17 _F622_0.c33=true:=by decide +kernel
private theorem _k34:FQ.allOk 17 _F622_0.c34=true:=by decide +kernel
private theorem _k35:FQ.allOk 17 _F622_0.c35=true:=by decide +kernel
private theorem _k36:FQ.allOk 17 _F622_0.c36=true:=by decide +kernel
private theorem _k37:FQ.allOk 17 _F622_0.c37=true:=by decide +kernel
private theorem _k38:FQ.allOk 17 _F622_0.c38=true:=by decide +kernel
private theorem _k39:FQ.allOk 18 _F622_0.c39=true:=by decide +kernel
private theorem _k40:FQ.allOk 18 _F622_0.c40=true:=by decide +kernel
private theorem _k41:FQ.allOk 18 _F622_0.c41=true:=by decide +kernel
private theorem _k42:FQ.allOk 18 _F622_0.c42=true:=by decide +kernel
private theorem _k43:FQ.allOk 18 _F622_0.c43=true:=by decide +kernel
private theorem _k44:FQ.allOk 19 _F622_0.c44=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalG128At128x65_2:MixRules62 .skip 128 ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q0:=h.pay.floor;have Q2:=h.q.he.1;have Q3:=h.q.he.2;have Q4:=h.q.hv.1;have Q6:=h.q.hc;have Q7:=h.q.hL;have Q8:=h.q.hi;have J1:=h.q.hX;have J3:=h.limit;have J4:=h.cz;have J5:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m4,m8,k7,p3⟩|⟨m4,m8⟩|⟨m4,m8⟩|⟨m4,m8⟩|⟨m4,m8⟩
  ·exact FQ.g15 _k11 6 Q6 Q8 J5 J4 h.pay.pos n8 un ue ezr erz kwz m4 m8 k7 p3
  ·rcases h.fix with m0|⟨m0,u0,u5⟩
   ·rcases h.zeros60 with ⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩
    ·exact _P fun z=>FQ.f1 _k0 0 m0 m1
    ·exact FQ.g16 _k14 9 Q6 Q7 J1 Q8 J5 J4 J3 ut uv rb ez ezr m4 m8 m0 m3
    ·exact FQ.g16 _k14 10 Q6 Q7 J1 Q2 Q8 Q4 h.q.hr J5 J4 J3 ut erz m4 m8 m0 u8
    ·exact FQ.g16 _k14 11 Q6 Q7 J1 Q3 Q8 Q4 J5 J4 J3 n8 un ezr erz m4 m8 u8
    ·exact FQ.g16 _k14 12 Q6 Q7 J1 Q4 h.q.ha J5 J4 re ut ue erz m4 m8 m0 u2 u8
    ·rcases h.vCases with m2|⟨m2,m6,u1,u4,k9,p9⟩
     ·rcases h.zero66 with m5|m5|m5|m5
      ·exact _P fun z=>FQ.f1 _k0 0 m0 m5
      ·exact _P fun z=>FQ.f3 _k3 0 m3 m5
      ·exact FQ.g16 _k14 13 Q6 Q7 J1 Q8 h.q.hr J5 J4 J3 ut erz m4 m8 m0 u8 m2 m5
      ·exact FQ.g16 _k14 14 Q6 Q7 J1 Q3 Q8 J5 J4 n8 ut ue erz m4 m8 u8 m2 m5
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m2
      exact FQ.g16 _k14 15 Q6 Q7 J1 Q8 J5 J4 n8 m4 m8 u8 m2 m6 p9 ve vr vw
    ·exact FQ.g16 _k14 16 Q6 Q7 J1 Q3 Q8 J5 J4 J3 n8 un ez ezr erz m4 m8 u8
   ·exact FQ.g16 _k14 17 Q6 Q7 J1 Q2 Q4 h.q.hv.2 h.q.hr J5 J4 Q0 av ezr erz m4 m8 u5
  ·exact FQ.g16 _k14 18 Q6 Q7 J1 Q2 Q4 J5 J4 Q0 um rb ez ezr erz az m4 m8
  ·exact FQ.g16 _k14 19 Q6 Q7 J1 Q2 Q4 J5 J4 Q0 um rb ez ezr erz az m4 m8
  ·exact FQ.g15 _k11 7 Q6 Q7 J1 Q3 Q8 J5 J4 h.pay.pos ut uk ez kz kwz m4 m8
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q1:=h.pay.pos;have Q7:=h.q.hL;have Q8:=h.q.hi;have J1:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m4,m8⟩|⟨m4,m8⟩|⟨m4,m8,k7⟩|⟨m4,m8,k7⟩|⟨m4,m8⟩
  ·rcases hf with m0|m0
   ·exact FQ.g16 _k14 20 Q7 J1 Q8 h.q.hv.2 h.b0 h.so h.cz Q1 n8 uv uk cm hg ie m8 m0
   ·exact FQ.g17 _k24 26 Q7 J1 h.q.he.1 Q8 h.q.hv.1 h.q.ha h.b0 h.so h.cz Q1 n8 av cm hg m4 m8 m0
  ·rcases hf with m0|m0
   ·exact FQ.g16 _k14 21 Q7 J1 Q8 h.b0 h.so h.cz Q1 n8 ut uv cm hg ie m4 m8 m0
   ·exact FQ.g17 _k24 27 Q7 J1 h.q.he.1 Q8 h.q.hv.1 h.q.ha h.b0 h.so h.cz Q1 n8 av cm hg m4 m8 m0
  ·exact FQ.g16 _k14 22 Q7 J1 Q8 h.b0 h.so h.cz Q1 ut uv cm hg ie gr her m4 k7
  ·exact FQ.g17 _k24 28 Q7 J1 Q8 h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw m4 k7
  ·exact FQ.g17 _k24 29 Q7 J1 Q8 h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw m4 m8
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q1:=h.pay.pos;have Q2:=h.q.he.1;have Q4:=h.q.hv.1;have Q6:=h.q.hc;have Q8:=h.q.hi;have J4:=h.cz;have J6:=h.b0;have J7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m7|m7
  ·specialize eqn m7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact FQ.g18 _k39 8 Q6 Q2 Q8 Q4 h.q.ha J6 J7 J4 Q1 n8 av hg hs hL hX wax0 wax1 m0
    ·exact FQ.g17 _k24 30 Q6 Q8 J6 J7 J4 Q1 n8 ut uv hg ie hs hL hX wax0 wax1 m0
   ·rcases nu with m0|m0
    ·exact FQ.g18 _k39 9 Q6 Q2 Q8 Q4 h.q.ha J6 J7 J4 Q1 n8 av hg hs wax0 wax1 wax2 wax3 m0
    ·exact FQ.g17 _k24 31 Q6 Q8 J6 J7 J4 Q1 n8 ut uv hg ie hs wax0 wax1 wax2 wax3 m0
   ·rcases nu with m0|m0
    ·exact FQ.g18 _k39 10 Q6 Q2 Q8 Q4 h.q.ha J6 J7 J4 Q1 n8 av hg hs wax0 wax1 wax2 wax3 m0
    ·exact FQ.g17 _k25 0 Q6 Q8 J6 J7 J4 Q1 n8 ut uv hg ie hs wax0 wax1 wax2 wax3 m0
   ·exact FQ.g16 _k14 23 Q6 Q2 Q8 J6 J7 J4 Q1 n8 un ur hs rv m7 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact FQ.g18 _k39 11 Q2 Q8 Q4 h.q.ha J6 J7 J4 Q1 n8 av cm hs hL hX xmu m7 y m0
   ·exact FQ.g17 _k25 1 Q2 Q8 J6 J7 J4 Q1 n8 ur cm ie hs rv lmu xmu m7 y m0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q0:=h.pay.floor;have Q1:=h.pay.pos;have Q2:=h.q.he.1;have Q3:=h.q.he.2;have Q4:=h.q.hv.1;have Q5:=h.q.hv.2;have Q6:=h.q.hc;have Q7:=h.q.hL;have Q8:=h.q.hi;have J0:=h.q.ha;have J1:=h.q.hX;have J4:=h.cz;have J5:=h.bi;have J6:=h.b0;have J7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k1⟩|⟨m7,k1⟩|⟨m7,k1⟩
  ·have extra:=mainY m7
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one m7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k7 3 Q4 Q5 J0 J6 J7 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k7 4 Q4 Q5 J0 J6 J7 hg hw high.eq wax0
   ·exact FQ.g17 _k25 2 Q6 J1 Q4 J0 J6 J7 J4 Q1 n8 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (57) with m0|m0
    ·rcases step53 k (69) with m1|m1
     ·exact _P fun z=>FQ.f8 _k7 5 Q4 Q5 J0 J6 J7 hg high.eq wax0 m1
     ·rcases step53 i (0) with m2|m2
      ·exact _P fun z=>FQ.f9 _k8 0 Q3 Q4 J0 J6 hg la high.eq wax0 m0 m2
      ·exact FQ.g17 _k25 3 Q6 Q7 J1 Q5 J0 J5 J4 Q1 ut av hg ie high.eq wax0 wax1 m1 m2
    ·rcases h.uCases with m1|⟨m1,m3,u2,u8,k8⟩
     ·rcases h.highCash64 high with ⟨m2,m6⟩|m2|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩
      ·exact FQ.g16 _k14 24 Q6 Q7 J1 Q2 Q8 J6 J7 J4 Q1 ie m7 wax0 wax1 m0 m1 m2
      ·exact FQ.g17 _k25 4 Q6 Q7 J1 Q2 Q8 J5 J4 Q1 n8 ie high.eq m7 wax0 wax1 m0 m1 m2
      ·exact FQ.g17 _k25 5 Q6 Q7 J1 Q2 Q8 J6 J7 J4 Q1 n8 hg ie high.eq wax0 wax1 m1 m6
      ·exact _P fun z=>FQ.f9 _k8 1 Q3 Q4 Q5 J6 J7 hg hw high.eq wax0 u1
     ·exact FQ.g17 _k25 6 Q6 Q7 J1 Q2 Q8 J6 J7 J4 Q1 um uv hg high.eq wax0 wax1 m3 u2
   ·rcases step53 r (102) with m0|m0
    ·rcases splitGap53 h.q.hp (by decide) (50) with m1|m1
     ·exact _P fun z=>FQ.f9 _k8 2 Q3 Q4 Q5 J0 J6 J7 hg high.eq wax0 m1
     ·exact _P fun z=>FQ.f9 _k8 3 Q4 J0 J6 J7 hg ie high.eq wax0 m0 m1
    ·rcases h.vCases with m1|⟨m1,m3,u2,u8,k8,p0⟩
     ·rcases h.uCases with m2|⟨m2,m6,u1,u4,k9⟩
      ·rcases splitGap53 h.q.hp (by decide) (51) with m5|m5
       ·exact FQ.g17 _k25 7 Q6 Q8 J6 J4 Q1 n8 hg la high.eq wax0 wax1 wax2 wax3 m0 m1 m2 m5
       ·exact FQ.g16 _k14 25 Q6 Q2 Q8 J6 J7 J4 Q1 n8 m7 wax0 wax1 wax2 wax3 m1 m2 m5
      ·exact FQ.g17 _k25 8 Q6 Q2 Q8 J6 J7 J4 Q1 um hg high.eq wax0 wax1 wax2 wax3 m1 m6 u1
     ·rcases splitGap53 h.q.hp (by decide) (51) with m2|m2
      ·exact _P fun z=>FQ.f6 _k5 2 Q3 hg high.eq wax0 m3 u8 m2
      ·exact FQ.g17 _k25 9 Q6 Q8 J5 J4 n8 Q0 ie high.eq m7 wax0 wax1 wax2 wax3 m1 m3 p0 m2
   ·rcases step53 r (89) with m0|m0
    ·exact FQ.g17 _k25 10 Q6 Q7 Q4 J0 J6 J7 J4 Q1 n8 av hg ie high.eq wax0 wax1 wax2 m0
    ·rcases h.vCases with m1|⟨m1,m3,u2,u8,k8,p0⟩
     ·rcases h.uCases with m2|⟨m2,m6,u1,u4,k9⟩
      ·rcases step53 a (0) with m5|m5
       ·exact FQ.g17 _k25 11 Q6 Q7 Q2 Q8 J5 J4 Q1 n8 high.eq m7 wax0 wax1 wax2 m0 m1 m2 m5
       ·rcases step53 k (83) with m9|m9
        ·rcases step53 e (0) with u7|u7
         ·exact _P fun z=>FQ.f7 _k6 0 Q4 J6 J7 ie wax0 m0 m9 u7
         ·exact FQ.g16 _k14 26 Q6 Q7 Q4 J6 J7 J4 Q1 n8 m7 wax0 wax1 wax2 m0 m2 m9 u7
        ·exact FQ.g17 _k25 12 Q6 Q7 Q2 Q8 J5 J4 Q1 n8 hg high.eq wax0 wax1 wax2 m1 m2 m5 m9
      ·exact FQ.g17 _k25 13 Q6 Q7 Q2 Q8 J6 J7 J4 Q1 um hg high.eq wax0 wax1 wax2 m1 m6 u1
     ·exact FQ.g17 _k25 14 Q6 Q7 Q8 J6 J7 J4 Q1 n8 hg ie high.eq wax0 wax1 wax2 m1 m3 p0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩|⟨m0,u0,u5,u6,k6⟩
     ·rcases h.vCases with m1|⟨m1,m3,u2,u8,k8,p0⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with m2|m2
       ·rcases splitGap53 h.modT (by decide) (24) with m5|m5
        ·exact FQ.g17 _k25 15 Q6 Q7 J1 Q3 Q4 J5 J4 av ie lm high.w2 m7 wax0 y7 u0 m2 m5
        ·exact FQ.g17 _k25 16 Q6 Q7 J1 Q3 Q4 J5 J4 Q0 av ie lm high.w2 m7 wax0 y7 m2 m5
       ·rcases h.uCases with m5|⟨m5,u3,u9,k2,p2⟩
        ·rcases step53 T (96) with m9|m9
         ·rcases step53 p (398) with u7|u7
          ·rcases step53 a (1) with k0|k0
           ·exact _P fun z=>FQ.f9 _k8 4 Q2 un high.eq m7 wax0 u0 m2 m9 u7 k0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with k5|k5
            ·exact _P fun z=>FQ.f2 _k1 3 ay k0 k5
            ·rcases step53 k (138) with k4|k4
             ·exact FQ.g17 _k25 17 Q6 Q7 J1 Q4 J5 J4 ie high.eq high.w5 m7 wax0 y7 u0 m2 m5 m9 k4
             ·exact FQ.g17 _k25 18 Q6 Q7 J1 Q2 Q8 J5 J4 high.eq m7 eq7 y7 u0 m1 m9 u7 k4
          ·rcases step53 k (138) with k0|k0
           ·exact FQ.g17 _k25 19 Q6 Q7 J1 Q4 J5 J4 ie high.eq high.w5 m7 wax0 y7 u0 m2 m5 u7 k0
           ·exact FQ.g17 _k25 20 Q6 Q7 J1 Q2 Q8 J5 J4 high.eq m7 eq7 y7 u0 m1 m2 m5 m9 k0
         ·rcases step53 k (138) with u7|u7
          ·exact FQ.g17 _k25 21 Q6 Q7 J1 Q4 J5 J4 Q0 ie high.eq high.w5 m7 wax0 y7 m2 m5 m9 u7
          ·rcases splitGap53 h.modT (by decide) (24) with k0|k0
           ·exact _P fun z=>FQ.f2 _k1 4 m5 m9 k0
           ·exact FQ.g17 _k25 22 Q6 Q7 J1 Q2 Q8 J5 J4 Q0 high.eq m7 eq7 y7 m1 m2 m5 u7 k0
        ·rcases splitGap53 h.q.hp (by decide) (43) with m9|m9
         ·rcases step53 r (86) with u7|u7
          ·exact _P fun z=>FQ.f6 _k5 3 Q4 hg ie lm m2 u9 u7
          ·exact FQ.g17 _k25 23 Q6 Q7 J1 Q5 J5 J4 Q0 um lm high.eq m7 wax0 y7 u0 m1 m9 u7
         ·exact FQ.g17 _k25 24 Q6 Q7 J1 Q2 J5 J4 Q0 um ie high.eq high.w5 m7 wax0 y7 u0 m1 m9
      ·exact _P fun z=>FQ.f1 _k0 2 m0 k8
     ·rcases splitGap53 h.q.hp (by decide) (42) with m1|m1
      ·exact FQ.g17 _k25 25 Q6 Q7 J1 Q3 Q4 Q5 J0 J5 J4 ut high.w2 m7 wax0 y7 m0 u6 m1
      ·rcases h.vCases with m2|⟨m2,m6,u1,u4,k9,p9⟩
       ·rcases step53 p (1039) with m5|m5
        ·exact FQ.g17 _k25 26 Q6 Q7 J1 J5 J4 ut ie high.eq m7 wax0 y7 m0 u0 u6 m1 m2 m5
        ·exact FQ.g17 _k25 27 Q6 Q7 J1 Q2 Q8 J5 J4 ut high.eq m7 wax0 y7 m0 u0 m1 m2 m5
       ·exact FQ.g17 _k25 28 Q6 Q7 J1 Q8 J5 J4 n8 ie high.eq m7 wax0 y7 u6 m1 m2 m6 p9
     ·rcases h.vCases with m1|⟨m1,m3,u2,u8,k8,p0⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with m2|m2
       ·exact _P fun z=>FQ.f6 _k5 0 Q3 J0 hg lm u0 m1 m2
       ·exact FQ.g17 _k25 29 Q6 Q7 J1 Q8 J5 J4 ut lm high.eq m7 wax0 y7 m0 u0 u6 m1 m2
      ·exact _P fun z=>FQ.f6 _k5 1 Q3 Q8 high.w2 u5 m1 m3
     ·exact FQ.g17 _k25 30 Q6 Q7 J1 Q2 Q8 J5 J4 ut ie lm high.eq m7 wax0 y7 m0 u0 u6
     ·exact FQ.g17 _k25 30 Q6 Q7 J1 Q2 Q8 J5 J4 ut ie lm high.eq m7 wax0 y7 m0 u0 u6
    ·rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩|⟨m0,u0,u5,u6,k6⟩
     ·exact FQ.g17 _k25 31 Q6 Q7 J1 Q8 J5 J4 Q0 uv av ie lm high.eq high.w2 m7 wax1 ge8 u0
     ·exact FQ.g17 _k26 0 Q6 Q7 J1 Q2 Q8 Q4 J5 J4 ut high.eq high.w2 m7 wax1 ge8 m0 u0 u6
     ·exact FQ.g17 _k26 1 Q6 Q7 J1 Q8 J5 J4 ut uv ie high.eq high.w2 high.w5 m7 wax1 ge8 m0 u6
     ·exact FQ.g17 _k26 2 Q6 Q7 J1 Q2 Q8 J5 J4 ut ie lm high.eq m7 wax1 ge8 m0 u0 u6
     ·exact FQ.g17 _k26 2 Q6 Q7 J1 Q2 Q8 J5 J4 ut ie lm high.eq m7 wax1 ge8 m0 u0 u6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k26 3 Q7 J1 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av lm high.w2 m7 k1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m7 with m0|⟨m0,u0,u5⟩|m0
   ·exact FQ.g17 _k26 4 Q7 J1 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av high.eq m7 k1 y m0
   ·exact FQ.g17 _k26 5 Q2 Q8 J6 J7 J4 Q1 n8 un av lm high.w2 m7 k1 y m0 u0 u5
   ·exact FQ.g17 _k26 6 Q7 J1 Q2 Q8 J5 J4 Q0 ut av ie lm high.eq high.w2 m7 k1 y m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k26 7 Q7 J1 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm lm high.w2 k1 y
theorem cLocalG128At128x65_6:MixRules62 .psi 128 ⟨1789390868,1849378115,-1737634197,376005476,1059449653,-1435439129,-280149330,0,40367016,1552814539,26115201,38066788,-571470244,100,55429383,0,29017543⟩ 14766804:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q0:=h.pay.floor;have Q1:=h.pay.pos;have Q2:=h.q.he.1;have Q3:=h.q.he.2;have Q4:=h.q.hv.1;have Q6:=h.q.hc;have Q7:=h.q.hL;have Q8:=h.q.hi;have Q9:=h.q.hr;have J0:=h.q.ha;have J3:=h.limit;have J4:=h.cz;have J6:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m4,m8,k7,p3⟩|⟨m4,m8⟩|⟨m4,m8⟩|⟨m4,m8⟩|⟨m4,m8⟩
  ·rcases compatibleZero67x0 (mix) m4 (by decide) with ⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩
   ·exact FQ.g15 _k11 8 Q6 Q8 J6 J4 Q1 n8 un ue ezr erz kwz m4 m8 p3 u6
   ·exact FQ.g15 _k11 9 Q6 Q8 J6 Q1 n8 un ue ezr erz kwz m4 m8 p3 u6 k6
  ·rcases h.fix with m0|⟨m0,u0,u5⟩
   ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m1,m3⟩|⟨m1,m3,u2⟩
    ·rcases h.zeros60 with ⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩
     ·exact _P fun z=>FQ.f1 _k0 0 m0 m2
     ·exact FQ.g16 _k14 27 Q6 Q7 Q8 J6 J4 J3 ut uv rb ez ezr m4 m8 m0 m3 m6
     ·exact FQ.g16 _k14 28 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m0 m3 u4
     ·rcases h.zero66 with m5|m5|m5|m5
      ·exact _P fun z=>FQ.f1 _k0 0 m0 m5
      ·exact _P fun z=>FQ.f3 _k3 0 m6 m5
      ·rcases h.zero67 with m9|m9|m9|⟨m9,k3⟩|m9|m9|m9
       ·exact _P fun z=>FQ.f1 _k0 0 m0 m9
       ·exact _P fun z=>FQ.f3 _k3 0 m6 m9
       ·exact FQ.g16 _k14 29 Q6 Q7 Q2 Q8 Q9 J6 J4 J3 ut erz hz.hw m4 m8 m0 m3 m9
       ·exact FQ.g16 _k14 30 Q6 Q7 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m0 m3 m5 k3
       ·exact FQ.g16 _k14 31 Q6 Q7 Q8 Q4 Q9 J6 J4 ut erz m4 m8 m0 m3 u4 m5 m9
       ·exact FQ.g16 _k15 0 Q6 Q7 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m0 m3 m5 m9
       ·exact FQ.g16 _k15 1 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m0 m3 m9
      ·rcases h.zero67 with m9|m9|m9|⟨m9,k3⟩|m9|m9|m9
       ·exact _P fun z=>FQ.f1 _k0 0 m0 m9
       ·exact _P fun z=>FQ.f3 _k3 0 m6 m9
       ·exact FQ.g16 _k15 2 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 ut erz m4 m8 m0 m3 m5 m9
       ·exact FQ.g16 _k15 3 Q6 Q7 Q2 Q8 Q4 J6 J4 n8 un ezr erz m4 m8 m3 m5 k3
       ·exact FQ.g16 _k15 4 Q6 Q7 Q2 Q8 Q4 J6 J4 n8 un ezr erz m4 m8 m3 u4 m9
       ·exact FQ.g16 _k15 5 Q6 Q7 Q2 Q8 Q4 J6 J4 n8 un ezr erz m4 m8 m3 m5 m9
       ·exact FQ.g16 _k15 6 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 ut erz m4 m8 m0 m3 m5 m9
     ·exact FQ.g16 _k15 7 Q6 Q7 Q4 J0 J6 J4 re ut ue erz m4 m8 m0 m3 u1 u4
     ·rcases h.noGPay with m5|⟨m5,u3⟩|m5
      ·exact _P fun z=>FQ.f8 _k7 0 Q2 Q4 h.q.hv.2 J6 h.so az hz.hw m4 m5
      ·exact _P fun z=>FQ.f1 _k0 0 m0 m5
      ·rcases h.zero67 with m9|m9|m9|⟨m9,k3⟩|m9|m9|m9
       ·exact _P fun z=>FQ.f1 _k0 0 m0 m9
       ·exact _P fun z=>FQ.f3 _k3 0 m6 m9
       ·exact FQ.g16 _k15 8 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m0 m3 m9
       ·exact FQ.g16 _k15 9 Q6 Q7 Q8 Q4 Q9 J6 J4 J3 ut ue erz m4 m8 m0 m3 k3
       ·exact FQ.g16 _k15 10 Q6 Q7 Q8 Q4 Q9 J6 J4 ut erz hz.hw m4 m8 m0 m3 u4 m9
       ·exact FQ.g16 _k15 11 Q6 Q7 Q8 Q4 Q9 J6 J4 J3 ut ue erz m4 m8 m0 m3 m9
       ·exact FQ.g16 _k15 1 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m0 m3 m9
     ·rcases h.zero67 with m5|m5|m5|⟨m5,u3⟩|m5|m5|m5
      ·exact _P fun z=>FQ.f1 _k0 0 m0 m5
      ·exact _P fun z=>FQ.f3 _k3 0 m6 m5
      ·exact FQ.g16 _k15 8 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m0 m3 m5
      ·exact FQ.g16 _k15 9 Q6 Q7 Q8 Q4 Q9 J6 J4 J3 ut ue erz m4 m8 m0 m3 u3
      ·exact FQ.g16 _k15 12 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 ut erz m4 m8 m0 m3 u4 m5
      ·exact FQ.g16 _k15 11 Q6 Q7 Q8 Q4 Q9 J6 J4 J3 ut ue erz m4 m8 m0 m3 m5
      ·exact FQ.g16 _k15 1 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m0 m3 m5
    ·rcases h.zeros60 with ⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩
     ·exact _P fun z=>FQ.f1 _k0 0 m0 m2
     ·exact FQ.g16 _k15 13 Q6 Q7 Q8 J6 J3 ut uv rb ez ezr m4 m8 m0 m3 u2 m6
     ·exact FQ.g16 _k15 14 Q6 Q7 Q2 Q8 Q4 Q9 J6 J3 ut erz m4 m8 m0 m3 u2 u4
     ·exact FQ.g16 _k15 15 Q6 Q7 Q3 Q8 Q4 J6 J3 n8 un ezr erz m4 m8 m3 u2 u4
     ·exact FQ.g16 _k15 16 Q6 Q7 Q4 J0 J6 re ut ue erz m4 m8 m0 m3 u2 u1 u4
     ·exact FQ.g16 _k15 17 Q6 Q7 Q3 Q8 J6 J3 n8 un rb ez ezr m4 m8 m3 u2 u4
     ·exact FQ.g16 _k15 18 Q6 Q7 Q3 Q8 J6 J3 n8 un ez ezr erz m4 m8 m3 u2 u4
   ·rcases h.cash67 with m1|⟨m1,m3⟩
    ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u1⟩
     ·exact FQ.g16 _k15 19 Q6 Q7 Q4 J6 J4 Q0 re av ue ezr erz hz.hw m4 m8 m3 m6
     ·exact FQ.g16 _k15 20 Q6 Q7 Q4 J6 Q0 re av ue ezr erz hz.hw m4 m8 m3 m6 u1
  ·rcases h.noGPay with m0|⟨m0,u0⟩|m0
   ·exact _P fun z=>FQ.f8 _k7 1 Q2 Q4 h.q.hv.2 J6 h.so az hz.hw m4 m0
   ·rcases h.cash67 with m1|⟨m1,m3⟩
    ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k15 21 Q6 Q7 Q2 Q8 Q4 Q9 J0 J6 J4 Q0 ezr erz m4 m8 m3 m6
   ·rcases h.zeros60 with ⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m2
     ·obtain ⟨m5,u3⟩:=compatibleZero67x2 (mix) m4 (by decide)
      exact FQ.g16 _k15 22 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 av ezr erz m4 m8 m0 m6 u3
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k15 23 Q6 Q7 Q3 Q8 J6 J4 J3 n8 un ez ezr m4 m8 m0 m3 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k15 24 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m1 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k15 25 Q6 Q7 Q3 Q8 Q4 J6 J4 J3 n8 un ezr erz m4 m8 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k15 26 Q6 Q7 Q4 J0 J6 J4 ut ue ezr erz m4 m8 m1 u2 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k15 27 Q6 Q7 Q3 Q8 J6 J4 J3 n8 un ez ezr m4 m8 m0 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k15 28 Q6 Q7 Q3 Q8 J6 J4 J3 n8 un ez ezr erz m4 m8 u8 m6
  ·rcases h.noGPay with m0|⟨m0,u0⟩|m0
   ·exact _P fun z=>FQ.f8 _k7 2 Q2 Q4 h.q.hv.2 J6 h.so az hz.hw m4 m0
   ·rcases h.cash67 with m1|⟨m1,m3⟩
    ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k15 29 Q6 Q7 Q2 Q8 Q4 Q9 J0 J6 J4 Q0 ezr erz m4 m8 m3 m6
   ·rcases h.zeros60 with ⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m2
     ·obtain ⟨m5,u3⟩:=compatibleZero67x3 (mix) m4 (by decide)
      exact FQ.g16 _k15 30 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 av ezr erz m4 m8 m0 m6 u3
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k15 31 Q6 Q7 Q3 Q8 J6 J4 J3 n8 un ez ezr m4 m8 m0 m3 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k16 0 Q6 Q7 Q8 Q4 J6 J4 J3 ut ezr erz hz.hw m4 m8 m1 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k16 1 Q6 Q7 Q3 Q8 Q4 J6 J4 J3 n8 un ezr erz m4 m8 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k16 2 Q6 Q7 Q8 Q4 Q9 J6 J4 re ut erz m4 m8 m1 u2 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k16 3 Q6 Q7 Q3 Q8 J6 J4 J3 n8 un ez ezr m4 m8 m0 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k16 4 Q6 Q7 Q3 Q8 J6 J4 J3 n8 un ez ezr erz m4 m8 u8 m6
  ·rcases compatibleZero67x4 (mix) m4 (by decide) with ⟨m0,u0,u5⟩|⟨m0,u0,u5⟩|⟨m0,u0⟩
   ·exact FQ.g15 _k11 10 Q6 Q7 Q8 J6 J4 Q1 ut uv uk ez kz kwz m4 m8 u5
   ·exact FQ.g15 _k11 11 Q6 Q7 Q8 J6 Q1 ut uv uk ez kz kwz m4 m8 u0 u5
   ·exact FQ.g15 _k11 12 Q6 Q7 Q8 J6 J4 Q1 ut uv uk ez kz kwz m8 m0 u0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q0:=h.pay.floor;have Q1:=h.pay.pos;have Q2:=h.q.he.1;have Q4:=h.q.hv.1;have Q5:=h.q.hv.2;have Q7:=h.q.hL;have Q8:=h.q.hi;have J0:=h.q.ha;have J4:=h.cz;have J6:=h.b0;have J7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m4,m8⟩|⟨m4,m8⟩|⟨m4,m8,k7⟩|⟨m4,m8,k7⟩|⟨m4,m8⟩
  ·rcases hf with m0|m0
   ·rcases compatibleFar67x0 (costs53 mix hp) m4 (by decide) with ⟨m1,m3⟩|⟨m1,m3,u2⟩
    ·rcases h.fix with m2|⟨m2,m6,u1⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with m5|m5
      ·exact FQ.g17 _k26 8 Q7 h.q.he.2 Q5 J0 h.q.hK J6 J4 Q0 ut cm hg lf m8 m0 m3 m2 m5
      ·rcases h.bucket hg with m9|⟨m9,k3⟩|⟨m9,k3⟩|⟨m9,k3⟩
       ·rcases splitMultiple53 hb0 (by decide) (-49) with u7|u7
        ·exact FQ.g16 _k16 5 h.q.hc Q7 Q5 h.q.hK J6 J4 un uv ie lf m8 m3 m2 m5 m9 u7
        ·exact FQ.g17 _k26 9 h.q.hc Q7 Q8 h.q.hK J6 J4 n8 Q0 un uv av ie m8 m3 m5 m9 u7
       ·exact FQ.g17 _k26 10 Q7 Q5 h.q.hK J6 J4 Q0 un uv av ie lf m8 m0 m3 m2 m9 k3
       ·exact FQ.g17 _k26 11 Q7 Q5 h.q.hK J6 J4 Q0 un uv av ie lf m8 m0 m3 m2 m9 k3
       ·exact FQ.g17 _k26 12 Q7 Q5 h.q.hK J6 J4 Q0 un uv av ie lf m8 m0 m3 m2 m9 k3
     ·exact FQ.g17 _k26 13 Q7 Q5 J0 h.q.hK J6 J4 Q1 Q0 uk cm hg ie m8 m0 m3 m6 u1
    ·exact FQ.g16 _k16 6 Q7 Q8 J6 J7 J4 Q1 n8 ut uv cm hg ie m8 m0 m1 u2
   ·rcases compatibleFar67x0 (costs53 mix hp) m4 (by decide) with ⟨m1,m3⟩|⟨m1,m3,u2⟩
    ·exact FQ.g17 _k26 14 Q7 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hg m4 m8 m0 m3
    ·exact FQ.g17 _k26 15 Q7 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hg m4 m8 m0 u2
  ·rcases hf with m0|m0
   ·rcases h.far1 hg more m4 with m1|m1
    ·obtain ⟨m2,m6,u1⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
     exact FQ.g16 _k16 7 Q7 Q8 J6 J7 J4 Q1 n8 ut uv cm hg ie m4 m8 m0 u1
    ·rcases h.bucket hg with m2|⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m1 m2
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g16 _k16 8 Q7 Q8 J6 J7 J4 Q1 n8 ut uv ie m4 m8 m0 m1 m6 u9
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g16 _k16 9 Q7 Q8 J6 J7 J4 Q1 n8 ut uv ie m4 m8 m0 m2 m6 u9
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g16 _k16 10 Q7 Q8 J6 J7 J4 Q1 n8 ut uv ie m4 m8 m0 m2 m6 u9
   ·rcases h.far1 hg more m4 with m1|m1
    ·obtain ⟨m2,m6,u1⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
     exact FQ.g17 _k26 16 Q7 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hg m4 m8 m0 u1
    ·rcases h.bucket hg with m2|⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m1 m2
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g17 _k26 17 Q7 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av m4 m8 m0 m1 m6 u9
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g17 _k26 18 Q7 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av m4 m8 m0 m2 m6 u9
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g17 _k26 19 Q7 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av m4 m8 m0 m2 m6 u9
  ·rcases id hp with m0|⟨m0,u0⟩|m0
   ·exact _P fun z=>FQ.f3 _k2 0 m4 m0
   ·rcases compatibleFar67x2 (costs53 mix hp) m4 (by decide) with ⟨m1,m3,u2⟩|⟨m1,m3⟩
    ·exact FQ.g16 _k16 11 Q8 J6 J4 Q1 ut uv cm hg ie ef gr her m4 k7 u0 u2
    ·exact _P fun z=>FQ.f3 _k2 1 m0 m1
   ·rcases compatibleFar67x2 (costs53 mix hp) m4 (by decide) with ⟨m1,m3,u2⟩|⟨m1,m3⟩
    ·exact _P fun z=>FQ.f3 _k2 2 m0 m1
    ·exact FQ.g17 _k26 20 Q7 Q8 Q5 J6 J4 n8 Q0 uv av cm ie gr her hw k7 m0 m3
  ·obtain ⟨m0,u0⟩:=compatibleFar67x3 (costs53 mix hp) m4 (by decide)
   exact FQ.g17 _k26 21 Q7 Q8 Q5 J6 J4 n8 Q0 uv av cm ie gr her hw m4 k7 u0
  ·obtain ⟨m0,u0⟩:=compatibleFar67x4 (costs53 mix hp) m4 (by decide)
   exact FQ.g17 _k26 22 Q7 Q8 Q5 J6 J4 n8 Q0 uv av cm ie gr her hw m4 m8 u0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q1:=h.pay.pos;have Q2:=h.q.he.1;have Q4:=h.q.hv.1;have Q6:=h.q.hc;have Q8:=h.q.hi;have J0:=h.q.ha;have J4:=h.cz;have J6:=h.b0;have J7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m7|m7
  ·specialize eqn2 m7
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn m7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6⟩:=eqn2
      exact FQ.g18 _k39 12 Q6 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs hL wax1 m0 m2 m6
     ·obtain ⟨m2,m6⟩:=eqn2
      exact FQ.g17 _k26 23 Q6 Q8 J6 J7 J4 Q1 n8 ut uv hg ie hs hL wax0 wax1 m1 m6
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m3⟩
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3⟩:=eqn2
       exact FQ.g17 _k26 24 Q6 Q8 J6 J7 J4 Q1 n8 ut uv hg ie hs hL wax1 m0 m5 u3
      ·obtain ⟨m5,u3⟩:=eqn2
       exact FQ.g17 _k26 24 Q6 Q8 J6 J7 J4 Q1 n8 ut uv hg ie hs hL wax1 m0 m5 u3
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 0 hg m3 m5
      ·obtain ⟨m5,u3⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 0 hg m3 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6,u1,u4⟩:=eqn2
      exact FQ.g18 _k40 0 Q6 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs wax1 wax3 m0 m2 u4
     ·obtain ⟨m2,m6,u1,u4⟩:=eqn2
      exact FQ.g17 _k26 25 Q6 Q8 J6 J7 J4 Q1 n8 ut uv hg ie hs wax0 wax1 wax3 m1 u4
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m3⟩
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact FQ.g17 _k26 26 Q6 Q8 J6 J7 J4 Q1 n8 ut uv hg ie hs wax1 wax3 m0 m5 k2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact FQ.g17 _k26 26 Q6 Q8 J6 J7 J4 Q1 n8 ut uv hg ie hs wax1 wax3 m0 m5 k2
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m3 m5
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m3 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6,u1,u4⟩:=eqn2
      exact FQ.g18 _k40 1 Q6 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs wax1 wax3 m0 m2 u4
     ·obtain ⟨m2,m6,u1,u4⟩:=eqn2
      exact FQ.g18 _k40 1 Q6 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs wax1 wax3 m0 m2 u4
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m3⟩
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact FQ.g18 _k40 2 Q6 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs wax0 wax1 wax3 m2 k2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact FQ.g17 _k27 0 Q6 Q8 J6 J7 J4 Q1 n8 ut uv ie hs m7 wax1 wax3 m0 m1 k2
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m3 m5
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m3 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6,u1⟩:=eqn2
      exact FQ.g18 _k40 3 Q6 Q2 Q8 h.q.hr J6 J4 Q1 n8 un av uk hs rv lmu2 m7 wax2 m0 u1
     ·obtain ⟨m2,m6,u1⟩:=eqn2
      exact FQ.g18 _k40 3 Q6 Q2 Q8 h.q.hr J6 J4 Q1 n8 un av uk hs rv lmu2 m7 wax2 m0 u1
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6,u1⟩:=eqn2
      exact FQ.g18 _k40 3 Q6 Q2 Q8 h.q.hr J6 J4 Q1 n8 un av uk hs rv lmu m7 wax2 m1 u1
     ·obtain ⟨m2,m6,u1⟩:=eqn2
      exact FQ.g16 _k16 12 Q6 Q2 Q8 J6 J4 Q1 n8 uk ur ie hs rv m7 wax0 wax2 u1
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m0|m0
   ·rcases nu with m1|m1
    ·exact FQ.g19 _k44 4 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hs hL lmu2 m7 y2 y m0 m1
    ·exact FQ.g19 _k44 5 Q2 Q8 J0 J6 J7 J4 Q1 n8 av ue cm ie hs lmu2 m7 y2 y m0 m1
   ·rcases nearDiv53 nuq2 with m1|⟨m1,m3⟩
    ·rcases nu with m2|m2
     ·exact FQ.g19 _k44 6 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hk lmu2 lmu m7 y2 y m0 m2
     ·exact FQ.g18 _k40 4 Q8 J6 J7 J4 Q1 n8 ut uv cm ie hs lmu2 m7 y2 y m0 m1 m2
    ·rcases nu with m2|m2
     ·exact FQ.g19 _k44 7 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av ur cm hs lmu m7 y2 y m3 m2
     ·exact FQ.g18 _k40 5 Q8 J6 J7 J4 Q1 n8 uk ur cm ie hs rv m7 y2 y m1 m3 m2
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q0:=h.pay.floor;have Q1:=h.pay.pos;have Q2:=h.q.he.1;have Q3:=h.q.he.2;have Q4:=h.q.hv.1;have Q5:=h.q.hv.2;have Q6:=h.q.hc;have Q7:=h.q.hL;have Q8:=h.q.hi;have J0:=h.q.ha;have J4:=h.cz;have J6:=h.b0;have J7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k1⟩|⟨m7,k1⟩|⟨m7,k1⟩
  ·have extra:=mainY m7
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one m7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k7 3 Q4 Q5 J0 J6 J7 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k7 4 Q4 Q5 J0 J6 J7 hg hw high.eq wax0
   ·obtain ⟨m0,u0,u5⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact FQ.g17 _k27 1 Q6 Q4 J6 J7 J4 Q1 n8 av hg ie la hw high.eq wax0 wax1 wax2 u5
   ·obtain ⟨m0,u0⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (57) with m1|m1
    ·rcases step53 k (69) with m2|m2
     ·exact _P fun z=>FQ.f8 _k7 5 Q4 Q5 J0 J6 J7 hg high.eq wax0 m2
     ·rcases step53 i (0) with m5|m5
      ·exact _P fun z=>FQ.f9 _k8 0 Q3 Q4 J0 J6 hg la high.eq wax0 m1 m5
      ·exact FQ.g17 _k27 2 Q6 Q7 Q5 J0 J6 J4 Q1 ut av hg ie high.eq wax0 wax1 u0 m2 m5
    ·rcases h.uCases with m2|⟨m2,m6,u1,u4,k9⟩
     ·rcases h.highCash64 high with ⟨m5,u3⟩|m5|⟨m5,u3,u9,k2⟩|⟨m5,u3,u9,k2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with m9|m9
       ·exact _P fun z=>FQ.f2 _k1 5 m2 m5 m9
       ·rcases step53 w (141) with u7|u7
        ·exact FQ.g16 _k16 13 Q6 Q7 Q8 J6 J7 J4 Q1 ie m7 wax0 wax1 u0 m1 m2 m9 u7
        ·exact FQ.g16 _k16 14 Q6 Q7 Q4 J6 J7 J4 Q1 ie m7 wax0 wax1 u0 m1 m2 m9 u7
      ·exact FQ.g17 _k27 3 Q6 Q7 Q2 Q8 J6 J4 Q1 n8 ie high.eq m7 wax0 wax1 u0 m1 m2 m5
      ·exact FQ.g17 _k27 4 Q6 Q7 Q2 Q8 J6 J7 J4 Q1 n8 hg ie high.eq wax0 wax1 u0 m2 u3
      ·exact _P fun z=>FQ.f9 _k8 1 Q3 Q4 Q5 J6 J7 hg hw high.eq wax0 u9
     ·exact FQ.g17 _k27 5 Q6 Q7 Q2 Q8 J6 J7 J4 Q1 um uv hg high.eq wax0 wax1 u0 m6 u1
   ·obtain ⟨m0,u0,u5,u6⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g17 _k27 6 Q6 Q2 Q8 Q4 J6 J7 J4 Q1 n8 av hg la high.eq wax0 wax1 wax3 u6
   ·obtain ⟨m0,u0,u5⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (89) with m1|m1
    ·exact FQ.g17 _k27 7 Q6 Q7 Q4 J6 J7 J4 Q1 n8 un av hg ie high.eq wax0 wax2 u5 m1
    ·rcases h.vCases with m2|⟨m2,m6,u1,u4,k9,p9⟩
     ·rcases h.uCases with m5|⟨m5,u3,u9,k2,p2⟩
      ·rcases step53 a (0) with m9|m9
       ·exact FQ.g17 _k27 8 Q6 Q7 Q2 Q8 J6 J4 Q1 n8 high.eq m7 wax0 wax2 u5 m1 m2 m5 m9
       ·rcases step53 k (83) with u7|u7
        ·exact FQ.g17 _k27 9 Q6 Q7 Q4 J6 J7 J4 Q1 n8 hg ie high.eq wax2 u5 m1 m5 m9 u7
        ·exact FQ.g17 _k27 10 Q6 Q7 Q2 Q8 J6 J4 Q1 n8 hg high.eq wax0 wax2 u5 m2 m5 m9 u7
      ·exact FQ.g17 _k27 11 Q6 Q7 Q2 Q8 J6 J7 J4 Q1 um hg high.eq wax0 wax2 u5 m2 u3 u9
     ·exact FQ.g17 _k27 12 Q6 Q7 Q8 J6 J7 J4 Q1 n8 hg ie high.eq wax0 wax2 u5 m2 m6 p9
   ·rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩|⟨m0,u0,u5,u6,k6⟩
    ·rcases h.cash67 with m1|⟨m1,m3⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
     ·obtain ⟨m2,m6,u1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases h.vCases with m5|⟨m5,u3,u9,k2,p2,p1⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with m9|m9
       ·rcases splitGap53 h.modT (by decide) (46) with u7|u7
        ·exact FQ.g17 _k27 13 Q6 Q3 Q4 J6 J4 un av hg high.eq high.w2 wax0 wax1 wax2 m3 u1 m9 u7
        ·exact FQ.g17 _k27 14 Q6 Q3 Q4 Q5 J6 J4 Q0 av high.eq high.w2 m7 wax0 wax1 wax2 u1 m9 u7
       ·rcases h.uCases with u7|⟨u7,n1,p6,n4,n5⟩
        ·rcases splitGap53 h.modT (by decide) (42) with k0|k0
         ·rcases step53 p (146) with k5|k5
          ·rcases step53 a (1) with k4|k4
           ·exact _P fun z=>FQ.f10 _k9 0 Q2 Q8 un high.eq m7 wax0 m3 m9 k0 k5 k4
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with p4|p4
            ·exact _P fun z=>FQ.f2 _k1 3 ay k4 p4
            ·rcases step53 k (106) with p7|p7
             ·exact _P fun z=>FQ.f11 _k10 0 Q4 un ie lm high.eq high.w5 m7 wax0 m3 k0 k5 p7
             ·exact FQ.g17 _k27 15 Q6 Q2 Q8 J6 J4 high.eq m7 wax0 wax1 wax2 m3 u1 m5 u7 k0 k5 p7
          ·rcases step53 k (106) with k4|k4
           ·exact FQ.g17 _k27 16 Q6 Q4 J6 J4 ie high.eq high.w5 m7 wax0 wax1 wax2 m3 u1 m9 u7 k0 k4
           ·exact FQ.g17 _k27 17 Q6 Q2 Q8 J6 J4 high.eq m7 wax0 wax1 wax2 m3 u1 m5 m9 u7 k0 k4
         ·rcases step53 k (106) with k5|k5
          ·exact FQ.g17 _k27 18 Q6 Q4 J6 J4 Q0 ie high.eq high.w5 m7 wax0 wax1 wax2 m3 u1 m9 u7 k5
          ·exact FQ.g17 _k27 19 Q6 Q2 Q8 J6 J4 Q0 high.eq m7 wax0 wax1 wax2 m3 u1 m5 m9 u7 k5
        ·rcases splitGap53 h.q.hp (by decide) (43) with k0|k0
         ·rcases step53 T (180) with k5|k5
          ·rcases splitGap53 h.modT (by decide) (44) with k4|k4
           ·exact FQ.g17 _k27 20 Q6 J6 J4 Q0 um lm high.eq m7 wax0 wax1 wax2 m3 u1 m5 p6 k0 k4
           ·exact _P fun z=>FQ.f2 _k1 6 u7 k5 k4
          ·rcases step53 r (86) with k4|k4
           ·exact _P fun z=>FQ.f6 _k5 3 Q4 hg ie lm m9 p6 k4
           ·exact FQ.g17 _k27 21 Q6 Q8 J6 J4 Q0 um lm high.eq m7 wax0 wax1 wax2 u1 m5 k0 k5 k4
         ·exact FQ.g17 _k27 22 Q6 Q2 Q8 J6 J4 Q0 um high.eq high.w5 m7 wax0 wax1 wax2 m3 u1 m5 k0
      ·exact _P fun z=>FQ.f1 _k0 2 m0 p2
    ·obtain ⟨m1,m3,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (42) with m2|m2
     ·rcases step53 p (373) with m5|m5
      ·exact _P fun z=>FQ.f9 _k8 5 Q3 Q4 Q5 high.eq m7 wax0 u0 u6 m2 m5
      ·exact FQ.g17 _k28 0 Q6 J0 J6 J4 ut hg lm high.eq high.w2 wax0 wax1 wax2 m0 u5 u2 m2 m5
     ·rcases h.vCases with m5|⟨m5,u3,u9,k2,p2,p1⟩
      ·exact FQ.g17 _k28 1 Q6 Q2 Q8 J6 J4 ut high.eq m7 wax0 wax1 wax2 m0 u0 u6 u2 m2 m5
      ·exact FQ.g17 _k28 2 Q6 Q8 J6 J4 n8 ie high.eq m7 wax0 wax1 wax2 u6 u2 m2 m5 u3 p1
    ·rcases h.vCases with m1|⟨m1,m3,u2,u8,k8,p0⟩
     ·obtain ⟨m2,m6,u1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (42) with m5|m5
      ·exact _P fun z=>FQ.f6 _k5 0 Q3 J0 hg lm u0 m1 m5
      ·exact FQ.g17 _k28 3 Q6 Q8 J6 J4 ut lm high.eq m7 wax0 wax1 wax2 m0 u0 u6 m1 u1 m5
     ·exact _P fun z=>FQ.f6 _k5 1 Q3 Q8 high.w2 u5 m1 m3
    ·obtain ⟨m1,m3,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g17 _k28 4 Q6 Q2 Q4 J6 J4 ut ie lm high.eq m7 wax0 wax1 wax2 m0 u0 u6 u2
    ·obtain ⟨m1,m3,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g17 _k28 4 Q6 Q2 Q4 J6 J4 ut ie lm high.eq m7 wax0 wax1 wax2 m0 u0 u6 u2
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩|⟨m0,u0,u5,u6,k6⟩
     ·rcases h.cash67 with m1|⟨m1,m3⟩
      ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       rcases h.vCases with m5|⟨m5,u3,u9,k2,p2,p1⟩
       ·rcases splitGap53 h.q.hp (by decide) (42) with m9|m9
        ·exact FQ.g17 _k28 5 Q6 Q7 Q3 Q4 J0 J6 J4 Q0 av lm high.w2 m7 wax0 y7 m3 m6 m9
        ·exact FQ.g17 _k28 6 Q6 Q7 Q2 Q8 J6 J4 Q0 av lm high.eq m7 wax0 y7 m3 m6 m5 m9
       ·exact _P fun z=>FQ.f1 _k0 2 m0 p2
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k28 7 Q6 Q7 Q8 Q4 J6 J4 ut lm high.eq high.w2 m7 wax0 y7 m0 u0 u6 m3
     ·rcases h.vCases with m1|⟨m1,m3,u2,u8,k8,p0⟩
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k28 8 Q6 Q7 Q8 J0 J6 J4 ut lm high.eq m7 wax0 y7 m0 u0 u6 m1 m6
      ·exact _P fun z=>FQ.f6 _k5 1 Q3 Q8 high.w2 u5 m1 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k28 9 Q6 Q7 Q2 Q4 J6 J4 ut ie lm high.eq m7 wax0 y7 m0 u0 u6 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k28 9 Q6 Q7 Q2 Q4 J6 J4 ut ie lm high.eq m7 wax0 y7 m0 u0 u6 m3
    ·rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩|⟨m0,u0,u5,u6,k6⟩
     ·rcases h.cash67 with m1|⟨m1,m3⟩
      ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k28 10 Q6 Q7 Q8 J6 J4 Q0 uv av ie lm high.eq high.w2 m7 wax1 ge8 m3 m6
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k28 11 Q6 Q7 Q8 Q4 J6 J4 ut lm high.eq high.w2 m7 wax1 ge8 m0 u0 u6 m3
     ·rcases h.vCases with m1|⟨m1,m3,u2,u8,k8,p0⟩
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k28 12 Q6 Q7 Q8 J0 J6 J4 ut lm high.eq m7 wax1 ge8 m0 u0 u6 m1 m6
      ·exact _P fun z=>FQ.f6 _k5 1 Q3 Q8 high.w2 u5 m1 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k28 13 Q6 Q7 Q2 Q4 J6 J4 ut ie lm high.eq m7 wax1 ge8 m0 u0 u6 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k28 13 Q6 Q7 Q2 Q4 J6 J4 ut ie lm high.eq m7 wax1 ge8 m0 u0 u6 m3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 m7 with m0|⟨m0,u0⟩|m0
   ·exact FQ.g17 _k28 14 Q7 Q2 Q8 Q4 J6 J7 J4 Q1 n8 av la high.eq m7 k1 y y2 m0
   ·exact FQ.g17 _k28 15 Q2 Q8 Q4 J6 J7 J4 Q1 n8 av la high.eq m7 k1 y y2 m0 u0
   ·rcases h.vCases with m1|⟨m1,m3,u2,u8,k8,p0⟩
    ·rcases h.mains60 high with ⟨m2,m6⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4,k9⟩|⟨m2,m6,u1,u4,k9⟩
     ·rcases h.cash67 with m5|⟨m5,u3⟩
      ·exact _P fun z=>FQ.f1 _k0 2 m2 m5
      ·exact FQ.g17 _k28 16 Q7 Q2 Q8 J6 J4 Q0 av lm high.eq high.w2 m7 k1 y y2 m0 m1 u3
     ·exact FQ.g17 _k28 17 Q7 Q8 Q4 J6 J4 ut lm high.eq high.w2 m7 k1 y y2 m0 m2 m6 u4
     ·exact FQ.g17 _k28 18 Q7 Q8 J0 J6 J4 ut lm high.eq m7 k1 y y2 m0 m1 m2 m6 u4
     ·exact FQ.g17 _k28 19 Q7 Q2 Q4 J6 J4 ut ie lm high.eq m7 k1 y y2 m0 m2 m6 u4
     ·exact FQ.g17 _k28 19 Q7 Q2 Q4 J6 J4 ut ie lm high.eq m7 k1 y y2 m0 m2 m6 u4
    ·rcases h.mains60 high with ⟨m2,m6⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4,k9⟩|⟨m2,m6,u1,u4,k9⟩
     ·exact _P fun z=>FQ.f1 _k0 0 k8 m2
     ·exact FQ.g17 _k28 20 Q7 Q8 J6 J4 n8 ie high.eq high.w2 m7 k1 y y2 m0 m1 m3 p0 u4
     ·exact _P fun z=>FQ.f6 _k5 4 Q3 Q8 high.w2 m1 m3 u1
     ·exact _P fun z=>FQ.f6 _k5 5 ie high.w2 m1 m3 m6
     ·exact _P fun z=>FQ.f6 _k5 5 ie high.w2 m1 m3 m6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 m7 with m0|⟨m0,u0,u5⟩|m0
   ·exact FQ.g17 _k28 21 Q7 Q2 Q8 Q4 J6 J7 J4 Q1 n8 av la high.eq m7 k1 y y2 m0
   ·exact FQ.g17 _k28 22 Q2 Q8 J6 J7 J4 Q1 n8 un av lm high.w2 m7 k1 y y2 m0 u0
   ·exact FQ.g17 _k28 23 Q7 Q8 J6 J4 Q0 ut uv av ie lm high.eq high.w2 m7 k1 y y2 m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k28 24 Q7 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av high.eq high.w2 m7 k1 y y2
theorem cLocalG128At128x65_8:MixRules62 .psi 128 ⟨1834375331,1834375331,-1723441011,397118013,1026657666,-1423759679,-273962957,0,25136404,5000,25902847,81593331,-558558463,100,55141914,0,8105292⟩ 44174863:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q0:=h.pay.floor;have Q1:=h.pay.pos;have Q2:=h.q.he.1;have Q3:=h.q.he.2;have Q4:=h.q.hv.1;have Q5:=h.q.hv.2;have Q6:=h.q.hc;have Q7:=h.q.hL;have Q8:=h.q.hi;have Q9:=h.q.hr;have J0:=h.q.ha;have J3:=h.limit;have J4:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m4,m8,k7,p3⟩|⟨m4,m8⟩|⟨m4,m8⟩|⟨m4,m8⟩|⟨m4,m8⟩
  ·rcases compatibleZero67x0 (mix) m4 (by decide) with ⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩
   ·exact FQ.g15 _k11 19 Q6 Q8 J4 Q1 n8 un ue ezr erz kwz m4 m8 p3 u6
   ·exact FQ.g15 _k11 20 Q6 Q8 Q1 n8 un ue ezr erz kwz m4 m8 p3 u6 k6
  ·rcases h.fix with m0|⟨m0,u0,u5⟩
   ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m1,m3⟩|⟨m1,m3,u2⟩
    ·rcases h.zeros60 with ⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩
     ·exact _P fun z=>FQ.f1 _k0 0 m0 m2
     ·exact FQ.g16 _k17 29 Q6 Q7 Q8 J4 J3 ut uv rb ez ezr m4 m8 m0 m3 m6
     ·exact FQ.g16 _k17 30 Q6 Q7 Q2 Q8 Q4 Q9 J4 J3 ut erz m4 m8 m0 m3 u4
     ·rcases h.zero66 with m5|m5|m5|m5
      ·exact _P fun z=>FQ.f1 _k0 0 m0 m5
      ·exact _P fun z=>FQ.f3 _k3 0 m6 m5
      ·rcases h.zero67 with m9|m9|m9|⟨m9,k3⟩|m9|m9|m9
       ·exact _P fun z=>FQ.f1 _k0 0 m0 m9
       ·exact _P fun z=>FQ.f3 _k3 0 m6 m9
       ·exact FQ.g16 _k17 31 Q6 Q7 Q2 Q8 Q9 J4 J3 ut erz hz.hw m4 m8 m0 m3 m9
       ·exact FQ.g16 _k18 0 Q6 Q7 Q8 Q4 Q9 J4 J3 ut erz m4 m8 m0 m3 m5 k3
       ·exact FQ.g16 _k18 1 Q6 Q7 Q8 Q4 Q9 J4 ut erz m4 m8 m0 m3 u4 m5 m9
       ·exact FQ.g16 _k18 2 Q6 Q7 Q8 Q4 Q9 J4 J3 ut erz m4 m8 m0 m3 m5 m9
       ·exact FQ.g16 _k18 3 Q6 Q7 Q2 Q8 Q4 Q9 J4 J3 ut erz m4 m8 m0 m3 m9
      ·rcases h.zero67 with m9|m9|m9|⟨m9,k3⟩|m9|m9|m9
       ·exact _P fun z=>FQ.f1 _k0 0 m0 m9
       ·exact _P fun z=>FQ.f3 _k3 0 m6 m9
       ·exact FQ.g16 _k18 4 Q6 Q7 Q2 Q8 Q4 Q9 J4 ut erz m4 m8 m0 m3 m5 m9
       ·exact FQ.g16 _k18 5 Q6 Q7 Q2 Q8 Q4 J4 n8 un ezr erz m4 m8 m3 m5 k3
       ·exact FQ.g16 _k18 6 Q6 Q7 Q8 Q4 Q9 J0 J4 ut erz m4 m8 m0 m3 u4 m9
       ·exact FQ.g16 _k18 7 Q6 Q7 Q2 Q8 Q4 J4 n8 un ezr erz m4 m8 m3 m5 m9
       ·exact FQ.g16 _k18 8 Q6 Q7 Q2 Q8 Q4 Q9 J4 ut erz m4 m8 m0 m3 m5 m9
     ·exact FQ.g16 _k18 9 Q6 Q7 Q8 Q4 J0 J4 re ut erz m4 m8 m0 m3 u1 u4
     ·rcases h.noGPay with m5|⟨m5,u3⟩|m5
      ·exact _P fun z=>FQ.f8 _k7 0 Q2 Q4 Q5 h.b0 h.so az hz.hw m4 m5
      ·exact _P fun z=>FQ.f1 _k0 0 m0 m5
      ·rcases h.zero67 with m9|m9|m9|⟨m9,k3⟩|m9|m9|m9
       ·exact _P fun z=>FQ.f1 _k0 0 m0 m9
       ·exact _P fun z=>FQ.f3 _k3 0 m6 m9
       ·exact FQ.g16 _k18 10 Q6 Q7 Q2 Q8 Q4 Q9 J4 J3 ut erz m4 m8 m0 m3 m9
       ·exact FQ.g16 _k18 11 Q6 Q7 Q8 Q4 Q9 J4 J3 ut ue erz m4 m8 m0 m3 k3
       ·exact FQ.g16 _k18 12 Q6 Q7 Q8 Q4 Q9 J4 ut erz hz.hw m4 m8 m0 m3 u4 m9
       ·exact FQ.g16 _k18 13 Q6 Q7 Q8 Q4 Q9 J4 J3 ut ue erz m4 m8 m0 m3 m9
       ·exact FQ.g16 _k18 3 Q6 Q7 Q2 Q8 Q4 Q9 J4 J3 ut erz m4 m8 m0 m3 m9
     ·rcases h.zero67 with m5|m5|m5|⟨m5,u3⟩|m5|m5|m5
      ·exact _P fun z=>FQ.f1 _k0 0 m0 m5
      ·exact _P fun z=>FQ.f3 _k3 0 m6 m5
      ·exact FQ.g16 _k18 10 Q6 Q7 Q2 Q8 Q4 Q9 J4 J3 ut erz m4 m8 m0 m3 m5
      ·exact FQ.g16 _k18 11 Q6 Q7 Q8 Q4 Q9 J4 J3 ut ue erz m4 m8 m0 m3 u3
      ·exact FQ.g16 _k18 14 Q6 Q7 Q2 Q8 Q4 Q9 J4 ut erz m4 m8 m0 m3 u4 m5
      ·exact FQ.g16 _k18 13 Q6 Q7 Q8 Q4 Q9 J4 J3 ut ue erz m4 m8 m0 m3 m5
      ·exact FQ.g16 _k18 3 Q6 Q7 Q2 Q8 Q4 Q9 J4 J3 ut erz m4 m8 m0 m3 m5
    ·exact FQ.g15 _k11 21 Q6 Q7 Q4 Q5 Q9 ut rb ez erz m4 m8 m0 m3 u2
   ·rcases h.cash67 with m1|⟨m1,m3⟩
    ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u1⟩
     ·exact FQ.g16 _k18 15 Q6 Q7 Q2 Q8 Q4 Q9 J0 J4 Q0 ur erz m4 m8 m3 m6
     ·exact FQ.g16 _k18 16 Q6 Q7 Q2 Q8 Q4 Q9 J0 Q0 ur erz m4 m8 m3 m6 u1
  ·rcases h.noGPay with m0|⟨m0,u0⟩|m0
   ·exact _P fun z=>FQ.f8 _k7 1 Q2 Q4 Q5 h.b0 h.so az hz.hw m4 m0
   ·rcases h.cash67 with m1|⟨m1,m3⟩
    ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k18 17 Q6 Q7 Q8 Q9 J4 Q0 ur ue erz az hz.hw m4 m8 m3 m6
   ·rcases h.zeros60 with ⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m2
     ·obtain ⟨m5,u3⟩:=compatibleZero67x2 (mix) m4 (by decide)
      exact FQ.g16 _k18 18 Q6 Q7 Q8 Q4 J4 re ur erz az hz.hw m4 m8 m0 m6 u3
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k18 19 Q6 Q7 Q3 Q8 J4 J3 n8 un ez ezr m4 m8 m0 m3 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k18 20 Q6 Q7 Q2 Q8 Q4 Q9 J4 J3 ut erz m4 m8 m1 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k18 21 Q6 Q7 Q3 Q8 Q4 J4 J3 n8 un ezr erz m4 m8 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k18 22 Q6 Q7 Q4 J0 J4 re ut ue erz m4 m8 m1 u2 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k18 23 Q6 Q7 Q3 Q8 J4 J3 n8 un ez ezr m4 m8 m0 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k18 24 Q6 Q7 Q3 Q8 J4 J3 n8 un ez ezr erz m4 m8 u8 m6
  ·rcases h.noGPay with m0|⟨m0,u0⟩|m0
   ·exact _P fun z=>FQ.f8 _k7 2 Q2 Q4 Q5 h.b0 h.so az hz.hw m4 m0
   ·rcases h.cash67 with m1|⟨m1,m3⟩
    ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k18 25 Q6 Q7 Q2 Q8 Q4 Q9 J0 J4 Q0 ur erz m4 m8 m3 m6
   ·rcases h.zeros60 with ⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m2
     ·obtain ⟨m5,u3⟩:=compatibleZero67x3 (mix) m4 (by decide)
      exact FQ.g16 _k18 26 Q6 Q7 Q2 Q8 Q4 J0 J4 ur erz az m4 m8 m0 m6 u3
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k18 27 Q6 Q7 Q3 Q8 J4 J3 n8 un ez ezr m4 m8 m0 m3 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k18 28 Q6 Q7 Q8 Q4 J4 J3 ut ezr erz hz.hw m4 m8 m1 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k18 29 Q6 Q7 Q3 Q8 Q4 J4 J3 n8 un ezr erz m4 m8 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k18 30 Q6 Q7 Q8 Q4 Q9 J4 re ut erz m4 m8 m1 u2 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k18 31 Q6 Q7 Q3 Q8 J4 J3 n8 un ez ezr m4 m8 m0 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k19 0 Q6 Q7 Q3 Q8 J4 J3 n8 un ez ezr erz m4 m8 u8 m6
  ·rcases compatibleZero67x4 (mix) m4 (by decide) with ⟨m0,u0,u5⟩|⟨m0,u0,u5⟩|⟨m0,u0⟩
   ·exact FQ.g15 _k11 22 Q6 Q7 Q8 J4 Q1 ut uv uk ez kz kwz m4 m8 u5
   ·exact FQ.g15 _k11 23 Q6 Q7 Q8 Q1 ut uv uk ez kz kwz m4 m8 u0 u5
   ·exact FQ.g15 _k11 24 Q6 Q7 Q8 J4 Q1 ut uv uk ez kz kwz m8 m0 u0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q0:=h.pay.floor;have Q1:=h.pay.pos;have Q3:=h.q.he.2;have Q4:=h.q.hv.1;have Q5:=h.q.hv.2;have Q7:=h.q.hL;have Q8:=h.q.hi;have J0:=h.q.ha;have J4:=h.cz;have J6:=h.b0;have J7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m4,m8⟩|⟨m4,m8⟩|⟨m4,m8,k7⟩|⟨m4,m8,k7⟩|⟨m4,m8⟩
  ·rcases hf with m0|m0
   ·rcases compatibleFar67x0 (costs53 mix hp) m4 (by decide) with ⟨m1,m3⟩|⟨m1,m3,u2⟩
    ·exact FQ.g16 _k19 1 Q7 Q3 Q8 Q5 J6 J7 J4 Q1 n8 ut uk cm hg m8 m0 m3
    ·exact FQ.g16 _k19 2 Q7 Q3 Q8 Q5 J6 J7 J4 Q1 ut uv cm hg m8 m0 m1 u2
   ·rcases compatibleFar67x0 (costs53 mix hp) m4 (by decide) with ⟨m1,m3⟩|⟨m1,m3,u2⟩
    ·exact FQ.g17 _k31 11 Q7 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hg m4 m8 m0 m3
    ·exact FQ.g17 _k31 12 Q7 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hg m4 m8 m0 u2
  ·rcases hf with m0|m0
   ·rcases h.far1 hg more m4 with m1|m1
    ·obtain ⟨m2,m6,u1⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
     exact FQ.g16 _k19 3 Q7 Q3 Q8 Q5 J6 J7 J4 Q1 ut uv cm hg m4 m8 m0 u1
    ·rcases h.bucket hg with m2|⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m1 m2
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g16 _k19 4 Q7 Q3 Q8 Q5 J6 J7 J4 Q1 ut uv m4 m8 m0 m1 m6 u9
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g16 _k19 5 Q7 Q3 Q8 Q5 J6 J7 J4 Q1 ut uv m4 m8 m0 m2 m6 u9
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g16 _k19 6 Q7 Q3 Q8 J6 J7 J4 Q1 ut uv ie m4 m8 m0 m2 m6 u9
   ·rcases h.far1 hg more m4 with m1|m1
    ·obtain ⟨m2,m6,u1⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
     exact FQ.g17 _k31 13 Q7 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hg m4 m8 m0 u1
    ·rcases h.bucket hg with m2|⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m1 m2
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g17 _k31 14 Q7 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av m4 m8 m0 m1 m6 u9
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g17 _k31 15 Q7 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av m4 m8 m0 m2 m6 u9
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g17 _k31 16 Q7 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av m4 m8 m0 m2 m6 u9
  ·rcases id hp with m0|⟨m0,u0⟩|m0
   ·exact _P fun z=>FQ.f3 _k2 0 m4 m0
   ·rcases compatibleFar67x2 (costs53 mix hp) m4 (by decide) with ⟨m1,m3,u2⟩|⟨m1,m3⟩
    ·exact FQ.g16 _k19 7 Q3 Q8 Q5 J6 J7 J4 Q1 ut uv cm gr her m4 k7 u0 u2
    ·exact _P fun z=>FQ.f3 _k2 1 m0 m1
   ·rcases compatibleFar67x2 (costs53 mix hp) m4 (by decide) with ⟨m1,m3,u2⟩|⟨m1,m3⟩
    ·exact _P fun z=>FQ.f3 _k2 2 m0 m1
    ·exact FQ.g17 _k31 17 Q7 Q3 Q8 Q5 J4 Q0 ut uv av cm gr her hw k7 m0 m3
  ·obtain ⟨m0,u0⟩:=compatibleFar67x3 (costs53 mix hp) m4 (by decide)
   exact FQ.g17 _k31 18 Q7 Q3 Q8 Q5 J4 Q0 ut uv av cm gr her hw m4 k7 u0
  ·obtain ⟨m0,u0⟩:=compatibleFar67x4 (costs53 mix hp) m4 (by decide)
   exact FQ.g17 _k31 19 Q7 Q3 Q8 Q5 J4 Q0 ut uv av cm gr her hw m4 m8 u0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q1:=h.pay.pos;have Q3:=h.q.he.2;have Q4:=h.q.hv.1;have Q6:=h.q.hc;have Q8:=h.q.hi;have J0:=h.q.ha;have J4:=h.cz;have J6:=h.b0;have J7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m7|m7
  ·specialize eqn2 m7
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn m7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6⟩:=eqn2
      exact FQ.g18 _k41 3 Q6 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs hL wax1 m0 m2 m6
     ·obtain ⟨m2,m6⟩:=eqn2
      exact FQ.g17 _k31 20 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un uv hg hs hL wax0 wax1 m1 m6
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m3⟩
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3⟩:=eqn2
       exact FQ.g17 _k31 21 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un uv hg hs hL wax1 m0 m5 u3
      ·obtain ⟨m5,u3⟩:=eqn2
       exact FQ.g17 _k31 21 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un uv hg hs hL wax1 m0 m5 u3
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 0 hg m3 m5
      ·obtain ⟨m5,u3⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 0 hg m3 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6,u1,u4⟩:=eqn2
      exact FQ.g18 _k41 4 Q6 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs wax1 wax3 m0 m2 u4
     ·obtain ⟨m2,m6,u1,u4⟩:=eqn2
      exact FQ.g17 _k31 22 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un uv hg hs wax0 wax1 wax3 m1 u4
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m3⟩
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact FQ.g17 _k31 23 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un uv hg hs wax1 wax3 m0 m5 k2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact FQ.g17 _k31 23 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un uv hg hs wax1 wax3 m0 m5 k2
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m3 m5
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m3 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6,u1,u4⟩:=eqn2
      exact FQ.g18 _k41 5 Q6 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs wax1 wax3 m0 m2 u4
     ·obtain ⟨m2,m6,u1,u4⟩:=eqn2
      exact FQ.g18 _k41 5 Q6 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs wax1 wax3 m0 m2 u4
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m3⟩
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact FQ.g18 _k41 6 Q6 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs wax0 wax1 wax3 m2 k2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact FQ.g17 _k32 0 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un uv hs m7 wax1 wax3 m0 m1 k2
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m3 m5
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m3 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6,u1⟩:=eqn2
      exact FQ.g18 _k41 7 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un av ue hs rv lmu2 m7 wax2 m0 u1
     ·obtain ⟨m2,m6,u1⟩:=eqn2
      exact FQ.g18 _k41 7 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un av ue hs rv lmu2 m7 wax2 m0 u1
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6,u1⟩:=eqn2
      exact FQ.g18 _k41 7 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un av ue hs rv lmu m7 wax2 m1 u1
     ·obtain ⟨m2,m6,u1⟩:=eqn2
      rcases h.vCases with m5|⟨m5,u3,u9,k2,p2,p1⟩
      ·rcases step53 w (0) with m9|m9
       ·exact FQ.g16 _k19 8 Q6 Q8 J4 Q1 n8 re uk ue hk m7 wax0 wax2 u1 m5 m9
       ·rcases h.uCases with u7|⟨u7,n1,p6,n4,n5⟩
        ·rcases step53 i (0) with k0|k0
         ·exact FQ.g16 _k19 9 Q6 Q3 Q4 J6 J7 J4 Q1 n8 hs m7 wax0 wax2 u1 m9 u7 k0
         ·exact FQ.g16 _k19 10 Q6 Q3 J6 J7 J4 Q1 n8 re hs m7 wax0 wax2 u1 m5 u7 k0
        ·exact FQ.g16 _k19 11 Q6 Q3 Q8 J4 Q1 uk ur hk m7 wax0 wax2 u1 m5 u7 n1
      ·have vr:=hv m5
       rcases nearDiv53 nuq2 with m9|⟨m9,k3⟩
       ·exact FQ.g17 _k32 1 Q6 Q3 Q8 J6 J7 J4 Q1 n8 hs m7 wax0 wax2 m0 u1 m5 p1 m9
       ·rcases splitGap53 h.q.hp (by decide) (0) with u7|u7
        ·exact _P fun z=>FQ.f2 _k1 9 Q3 vr u7
        ·exact FQ.g16 _k19 12 Q6 Q3 Q8 J6 J7 J4 Q1 n8 hs m7 wax0 wax2 u1 m5 p1 u7
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m0|m0
   ·rcases nu with m1|m1
    ·exact FQ.g19 _k44 12 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hs hL lmu2 m7 y2 y m0 m1
    ·exact FQ.g19 _k44 13 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hs lmu2 lmu m7 y2 y m0 m1
   ·rcases nearDiv53 nuq2 with m1|⟨m1,m3⟩
    ·rcases nu with m2|m2
     ·exact FQ.g19 _k44 14 Q3 Q8 h.q.hv.2 J6 J7 J4 Q1 n8 un av cm hs lmu m7 y2 y m0 m1 m2
     ·exact FQ.g18 _k41 8 Q3 Q8 J6 J7 J4 Q1 n8 un uv cm hs lmu2 m7 y2 y m0 m1 m2
    ·rcases nu with m2|m2
     ·exact FQ.g19 _k44 15 Q3 Q8 J6 J7 J4 Q1 n8 un av ue cm hs rv lmu m7 y2 y m3 m2
     ·exact FQ.g18 _k41 9 Q3 Q8 J6 J7 J4 Q1 ut uv ue cm hs rv m7 y2 y m1 m3 m2
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q0:=h.pay.floor;have Q1:=h.pay.pos;have Q3:=h.q.he.2;have Q4:=h.q.hv.1;have Q5:=h.q.hv.2;have Q6:=h.q.hc;have Q7:=h.q.hL;have Q8:=h.q.hi;have J0:=h.q.ha;have J4:=h.cz;have J6:=h.b0;have J7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k1⟩|⟨m7,k1⟩|⟨m7,k1⟩
  ·have extra:=mainY m7
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one m7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k7 3 Q4 Q5 J0 J6 J7 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k7 4 Q4 Q5 J0 J6 J7 hg hw high.eq wax0
   ·obtain ⟨m0,u0,u5⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact FQ.g17 _k32 2 Q6 Q3 Q4 J6 J7 J4 Q1 ut av hg la hw high.eq wax0 wax1 wax2 u5
   ·obtain ⟨m0,u0⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with m1|⟨m1,m3,u2,u8,k8⟩
    ·rcases step53 r (115) with m2|m2
     ·rcases step53 i (0) with m5|m5
      ·exact _P fun z=>FQ.f8 _k7 6 Q4 J0 J6 J7 hg high.eq wax0 m2 m5
      ·rcases step53 r (114) with m9|m9
       ·exact _P fun z=>FQ.f8 _k7 7 Q4 Q5 J0 J6 J7 hg high.eq wax0 m9
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u7|u7
        ·rcases step53 a (0) with k0|k0
         ·exact FQ.g17 _k32 3 Q6 Q7 Q3 J4 Q1 n8 un av high.eq m7 wax1 m0 u0 m5 m9 k0
         ·exact _P fun z=>FQ.f8 _k7 8 Q4 Q5 J6 J7 hg high.eq wax0 m2 k0
        ·exact _P fun z=>FQ.f9 _k8 6 Q4 Q5 J6 J7 ya hg high.eq wax0 m2 u7
     ·rcases h.vCases with m5|⟨m5,u3,u9,k2,p2,p1⟩
      ·rcases h.highCash64 high with ⟨m9,k3⟩|m9|⟨m9,k3,n0,n3⟩|⟨m9,k3,n0,n3⟩
       ·rcases splitGap53 h.q.hp (by decide) (57) with u7|u7
        ·exact _P fun z=>FQ.f2 _k1 10 Q3 m2 u7
        ·exact FQ.g16 _k19 13 Q6 Q7 Q3 Q8 J6 J7 J4 Q1 m7 wax0 wax1 u0 m1 m5 m9 u7
       ·rcases splitGap53 h.q.hp (by decide) (57) with u7|u7
        ·exact _P fun z=>FQ.f2 _k1 10 Q3 m2 u7
        ·exact FQ.g17 _k32 4 Q6 Q7 h.q.he.1 Q8 J4 Q1 n8 high.eq m7 wax0 wax1 u0 m1 m5 m9 u7
       ·exact FQ.g17 _k32 5 Q6 Q7 Q3 Q8 J6 J7 J4 Q1 n8 hg high.eq wax0 wax1 u0 m1 m5 k3
       ·exact _P fun z=>FQ.f9 _k8 1 Q3 Q4 Q5 J6 J7 hg hw high.eq wax0 n0
      ·rcases step53 r (116) with m9|m9
       ·exact _P fun z=>FQ.f5 _k4 0 hg high.eq wax0 u3 k2 m9
       ·exact FQ.g17 _k32 6 Q6 Q7 Q3 Q8 J4 Q1 n8 high.eq m7 wax0 wax1 u0 m1 m5 u3 m9
    ·exact FQ.g17 _k32 7 Q6 Q7 Q3 Q8 J6 J7 J4 Q1 um uv hg high.eq wax0 wax1 u0 m3 u2
   ·obtain ⟨m0,u0,u5,u6⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g17 _k32 8 Q6 Q3 Q8 Q4 J6 J7 J4 Q1 ut av hg la high.eq wax0 wax1 wax3 u6
   ·obtain ⟨m0,u0,u5⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with m1|⟨m1,m3,u2,u8,k8⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with m2|m2
     ·exact FQ.g17 _k32 9 Q6 Q7 Q3 Q4 J0 J6 J4 Q1 n8 hg la high.eq wax0 wax2 u5 m1 m2
     ·exact FQ.g17 _k32 10 Q6 Q7 Q3 Q8 J6 J4 Q1 n8 av hg la high.eq wax0 wax2 u5 m1 m2
    ·exact FQ.g17 _k32 11 Q6 Q7 Q3 Q8 J6 J7 J4 Q1 um uv hg high.eq wax0 wax2 u5 m3 u2
   ·rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩|⟨m0,u0,u5,u6,k6⟩
    ·rcases h.cash67 with m1|⟨m1,m3⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
     ·obtain ⟨m2,m6,u1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      exact FQ.g17 _k32 12 Q6 Q3 Q8 J4 Q0 uv av lm high.eq high.w2 m7 wax0 wax1 wax2 m3 u1
    ·obtain ⟨m1,m3,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (373) with m2|m2
     ·exact FQ.g17 _k32 13 Q6 Q4 Q5 J4 ut high.eq m7 wax0 wax1 wax2 m0 u0 u5 u6 u2 m2
     ·rcases h.vCases with m5|⟨m5,u3,u9,k2,p2,p1⟩
      ·rcases step53 i (0) with m9|m9
       ·exact FQ.g17 _k32 14 Q6 J0 J4 ut lm high.eq m7 wax0 wax1 wax2 m0 u5 u6 u2 m5 m9
       ·exact FQ.g17 _k32 15 Q6 Q3 J0 J4 ut lm high.eq m7 wax0 wax1 wax2 m0 u2 m2 m5 m9
      ·exact FQ.g17 _k32 16 Q6 Q3 Q8 J4 n8 high.eq high.w2 m7 wax0 wax1 wax2 u6 u2 m5 u3 p1
    ·rcases h.vCases with m1|⟨m1,m3,u2,u8,k8,p0⟩
     ·obtain ⟨m2,m6,u1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases step53 r (85) with m5|m5
      ·exact _P fun z=>FQ.f6 _k5 6 Q3 J0 hg lm u0 m1 m5
      ·rcases splitGap53 h.q.hp (by decide) (42) with m9|m9
       ·exact _P fun z=>FQ.f2 _k1 11 Q3 m5 m9
       ·exact FQ.g17 _k32 17 Q6 Q3 Q8 J4 ut lm high.w5 m7 wax0 wax1 wax2 m0 u6 m1 u1 m9
     ·exact _P fun z=>FQ.f6 _k5 1 Q3 Q8 high.w2 u5 m1 m3
    ·obtain ⟨m1,m3,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g17 _k32 18 Q6 Q3 Q4 J4 ut ie lm high.eq m7 wax0 wax1 wax2 m0 u0 u6 u2
    ·obtain ⟨m1,m3,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g17 _k32 19 Q6 Q4 Q5 J4 ut ie lm high.eq m7 wax0 wax1 wax2 m0 u0 u6 u2
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩|⟨m0,u0,u5,u6,k6⟩
     ·rcases h.cash67 with m1|⟨m1,m3⟩
      ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k32 20 Q6 Q7 Q3 Q8 J4 Q0 uv av lm high.eq high.w2 m7 wax0 y7 m3 m6
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k32 21 Q6 Q7 Q3 Q4 J0 J4 ut high.eq high.w2 m7 wax0 y7 m0 u5 u6 m3
     ·rcases h.vCases with m1|⟨m1,m3,u2,u8,k8,p0⟩
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k32 22 Q6 Q7 Q3 Q8 J0 J4 ut lm high.eq m7 wax0 y7 m0 u6 m1 m6
      ·exact _P fun z=>FQ.f6 _k5 1 Q3 Q8 high.w2 u5 m1 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k32 23 Q6 Q7 Q4 Q5 J4 ut ie lm high.eq m7 wax0 y7 m0 u0 u6 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k32 24 Q6 Q7 Q3 Q4 J4 ut ie lm high.eq m7 wax0 y7 m0 u0 u6 m3
    ·rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩|⟨m0,u0,u5,u6,k6⟩
     ·rcases h.cash67 with m1|⟨m1,m3⟩
      ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k32 25 Q6 Q7 Q3 Q8 J4 Q0 uv av lm high.eq high.w2 m7 wax1 ge8 m3 m6
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k33 0 Q6 Q7 Q3 Q4 J0 J4 ut high.eq high.w2 m7 wax1 ge8 m0 u5 u6 m3
     ·rcases h.vCases with m1|⟨m1,m3,u2,u8,k8,p0⟩
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k33 1 Q6 Q7 Q3 Q8 J0 J4 ut lm high.eq m7 wax1 ge8 m0 u6 m1 m6
      ·exact _P fun z=>FQ.f6 _k5 1 Q3 Q8 high.w2 u5 m1 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k33 2 Q6 Q7 Q3 Q4 J4 ut ie lm high.eq m7 wax1 ge8 m0 u0 u6 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k33 2 Q6 Q7 Q3 Q4 J4 ut ie lm high.eq m7 wax1 ge8 m0 u0 u6 m3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 m7 with m0|⟨m0,u0⟩|m0
   ·exact FQ.g17 _k33 3 Q7 Q3 Q8 Q4 J6 J7 J4 Q1 ut av la high.eq m7 k1 y y2 m0
   ·exact FQ.g17 _k33 4 Q3 Q8 Q4 J6 J7 J4 Q1 ut av la high.eq m7 k1 y y2 m0 u0
   ·rcases h.vCases with m1|⟨m1,m3,u2,u8,k8,p0⟩
    ·rcases h.mains60 high with ⟨m2,m6⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4,k9⟩|⟨m2,m6,u1,u4,k9⟩
     ·rcases h.cash67 with m5|⟨m5,u3⟩
      ·exact _P fun z=>FQ.f1 _k0 2 m2 m5
      ·exact FQ.g17 _k33 5 Q7 Q3 Q8 J0 J4 Q0 av lm high.eq m7 k1 y y2 m0 m1 u3
     ·rcases splitGap53 h.q.hp (by decide) (84) with m5|m5
      ·exact _P fun z=>FQ.f6 _k5 7 Q3 Q4 Q5 J0 lm m7 m5
      ·rcases step53 k (181) with m9|m9
       ·rcases step53 i (0) with u7|u7
        ·exact _P fun z=>FQ.f7 _k6 1 J0 lm high.eq m7 m0 m6 m9 u7
        ·exact FQ.g17 _k33 6 Q7 Q3 J4 ut high.eq m7 k1 y y2 m0 m1 m2 m6 u4 m5 u7
       ·rcases step53 p (194) with u7|u7
        ·exact FQ.g17 _k33 7 Q7 Q3 J4 ut high.eq m7 k1 y y2 m0 m1 m2 u1 u4 m9 u7
        ·exact FQ.g17 _k33 8 Q7 Q3 Q8 J0 J4 ut high.eq m7 k1 y y2 m1 m2 u1 m9 u7
     ·rcases step53 k (181) with m5|m5
      ·exact _P fun z=>FQ.f8 _k7 9 Q3 lm high.eq m7 m0 m1 m6 m5
      ·rcases step53 p (192) with m9|m9
       ·rcases step53 w (341) with u7|u7
        ·exact _P fun z=>FQ.f9 _k8 7 Q3 high.eq m7 m0 m1 u1 u4 m5 m9 u7
        ·rcases h.highCash64 high with ⟨k0,p5⟩|k0|⟨k0,p5,n2,p8⟩|⟨k0,p5,n2,p8⟩
         ·exact _P fun z=>FQ.f1 _k0 0 m2 k0
         ·exact _P fun z=>FQ.f7 _k6 2 Q3 lm high.eq m7 m1 m6 u7 k0
         ·exact FQ.g17 _k33 9 Q7 Q3 J4 ut high.eq m7 k1 y y2 m0 m1 m2 m5 p5 n2 p8
         ·exact FQ.g17 _k33 10 Q7 Q3 Q8 J4 ut lm high.eq m7 k1 y y2 m1 m2 m5 p5 p8
       ·rcases step53 r (170) with u7|u7
        ·exact _P fun z=>FQ.f7 _k6 3 Q3 J0 lm high.eq high.w2 m7 m6 u7
        ·rcases step53 w (341) with k0|k0
         ·rcases step53 p (194) with k5|k5
          ·exact _P fun z=>FQ.f9 _k8 8 Q3 high.eq m7 m0 m1 u1 u4 m5 k0 k5
          ·exact FQ.g16 _k19 14 Q7 Q3 Q8 J4 ut m7 k1 y y2 m1 m2 m5 u7 k0 k5
         ·exact FQ.g17 _k33 11 Q7 Q3 Q8 J4 ut lm high.eq m7 k1 y y2 m1 m2 m5 m9 k0
     ·exact FQ.g17 _k33 12 Q7 Q4 Q5 J4 ut ie lm high.eq m7 k1 y y2 m0 m2 m6 u4
     ·exact FQ.g17 _k33 12 Q7 Q4 Q5 J4 ut ie lm high.eq m7 k1 y y2 m0 m2 m6 u4
    ·rcases h.mains60 high with ⟨m2,m6⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4,k9⟩|⟨m2,m6,u1,u4,k9⟩
     ·exact _P fun z=>FQ.f1 _k0 0 k8 m2
     ·exact FQ.g17 _k33 13 Q7 Q3 Q8 J4 n8 high.eq high.w2 m7 k1 y y2 m0 m1 m3 p0 u4
     ·exact _P fun z=>FQ.f6 _k5 4 Q3 Q8 high.w2 m1 m3 u1
     ·exact _P fun z=>FQ.f6 _k5 5 ie high.w2 m1 m3 m6
     ·exact _P fun z=>FQ.f6 _k5 5 ie high.w2 m1 m3 m6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 m7 with m0|⟨m0,u0,u5⟩|m0
   ·exact FQ.g17 _k33 14 Q7 Q3 Q8 Q4 J6 J7 J4 Q1 ut av la high.eq m7 k1 y y2 m0
   ·exact FQ.g17 _k33 15 Q3 Q8 J6 J7 J4 Q1 ut av lm la high.eq m7 k1 y y2 m0 u0
   ·exact FQ.g17 _k33 16 Q7 Q3 Q5 J4 Q0 ut uv av lm high.eq high.w2 m7 k1 y y2 m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k33 17 Q7 Q3 Q8 J6 J7 J4 Q1 ut av lm la high.eq high.w2 m7 k1 y y2
theorem cLocalG128At128x65_9:MixRules62 .psi 128 ⟨1834375331,1834375331,-1723441011,374817038,1048958641,-1423759679,-269648316,0,28788253,5000,25902847,94901139,-565719207,100,54622078,0,27456196⟩ 16688521:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q0:=h.pay.floor;have Q1:=h.pay.pos;have Q2:=h.q.he.1;have Q3:=h.q.he.2;have Q4:=h.q.hv.1;have Q6:=h.q.hc;have Q7:=h.q.hL;have Q8:=h.q.hi;have Q9:=h.q.hr;have J0:=h.q.ha;have J3:=h.limit;have J4:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m4,m8,k7,p3⟩|⟨m4,m8⟩|⟨m4,m8⟩|⟨m4,m8⟩|⟨m4,m8⟩
  ·rcases compatibleZero67x0 (mix) m4 (by decide) with ⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩
   ·exact FQ.g15 _k11 25 Q6 Q8 J4 Q1 n8 un ue ezr erz kwz m4 m8 p3 u6
   ·exact FQ.g15 _k11 26 Q6 Q8 Q1 n8 un ue ezr erz kwz m4 m8 p3 u6 k6
  ·rcases h.fix with m0|⟨m0,u0,u5⟩
   ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m1,m3⟩|⟨m1,m3,u2⟩
    ·rcases h.zeros60 with ⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩
     ·exact _P fun z=>FQ.f1 _k0 0 m0 m2
     ·exact FQ.g16 _k19 15 Q6 Q7 Q8 J4 J3 ut uv rb ez ezr m4 m8 m0 m3 m6
     ·exact FQ.g16 _k19 16 Q6 Q7 Q2 Q8 Q4 Q9 J4 J3 ut erz m4 m8 m0 m3 u4
     ·rcases h.zero66 with m5|m5|m5|m5
      ·exact _P fun z=>FQ.f1 _k0 0 m0 m5
      ·exact _P fun z=>FQ.f3 _k3 0 m6 m5
      ·rcases h.zero67 with m9|m9|m9|⟨m9,k3⟩|m9|m9|m9
       ·exact _P fun z=>FQ.f1 _k0 0 m0 m9
       ·exact _P fun z=>FQ.f3 _k3 0 m6 m9
       ·exact FQ.g16 _k19 17 Q6 Q7 Q2 Q8 Q9 J4 J3 ut erz hz.hw m4 m8 m0 m3 m9
       ·exact FQ.g16 _k19 18 Q6 Q7 Q8 Q4 Q9 J4 J3 ut erz m4 m8 m0 m3 m5 k3
       ·exact FQ.g16 _k19 19 Q6 Q7 Q8 Q4 Q9 J4 ut erz m4 m8 m0 m3 u4 m5 m9
       ·exact FQ.g16 _k19 20 Q6 Q7 Q8 Q4 Q9 J4 J3 ut erz m4 m8 m0 m3 m5 m9
       ·exact FQ.g16 _k19 21 Q6 Q7 Q8 Q4 Q9 J4 J3 ut erz m4 m8 m0 m3 m5 m9
      ·rcases h.zero67 with m9|m9|m9|⟨m9,k3⟩|m9|m9|m9
       ·exact _P fun z=>FQ.f1 _k0 0 m0 m9
       ·exact _P fun z=>FQ.f3 _k3 0 m6 m9
       ·exact FQ.g16 _k19 22 Q6 Q7 Q2 Q8 Q4 Q9 J4 ut erz m4 m8 m0 m3 m5 m9
       ·exact FQ.g16 _k19 23 Q6 Q7 Q8 Q4 Q9 J4 ut ue erz m4 m8 m0 m3 m5 k3
       ·exact FQ.g16 _k19 24 Q6 Q7 Q8 Q4 Q9 J0 J4 ut erz m4 m8 m0 m3 u4 m9
       ·exact FQ.g16 _k19 25 Q6 Q7 Q8 Q4 Q9 J4 ut ue erz m4 m8 m0 m3 m5 m9
       ·exact FQ.g16 _k19 26 Q6 Q7 Q8 Q4 Q9 J4 ut ue erz m4 m8 m0 m3 m5 m9
     ·exact FQ.g16 _k19 27 Q6 Q7 Q8 Q4 J0 J4 re ut erz m4 m8 m0 m3 u1 u4
     ·rcases h.noGPay with m5|⟨m5,u3⟩|m5
      ·exact _P fun z=>FQ.f8 _k7 0 Q2 Q4 h.q.hv.2 h.b0 h.so az hz.hw m4 m5
      ·exact _P fun z=>FQ.f1 _k0 0 m0 m5
      ·rcases h.zero67 with m9|m9|m9|⟨m9,k3⟩|m9|m9|m9
       ·exact _P fun z=>FQ.f1 _k0 0 m0 m9
       ·exact _P fun z=>FQ.f3 _k3 0 m6 m9
       ·exact FQ.g16 _k19 28 Q6 Q7 Q2 Q8 Q4 Q9 J4 J3 ut erz m4 m8 m0 m3 m9
       ·exact FQ.g16 _k19 29 Q6 Q7 Q8 Q4 Q9 J4 J3 ut ue erz m4 m8 m0 m3 k3
       ·exact FQ.g16 _k19 30 Q6 Q7 Q8 Q4 Q9 J4 ut erz hz.hw m4 m8 m0 m3 u4 m9
       ·exact FQ.g16 _k19 31 Q6 Q7 Q8 Q4 Q9 J4 J3 ut ue erz m4 m8 m0 m3 m9
       ·exact FQ.g16 _k20 0 Q6 Q7 Q8 Q4 Q9 J4 J3 ut ue erz m4 m8 m0 m3 m9
     ·rcases h.zero67 with m5|m5|m5|⟨m5,u3⟩|m5|m5|m5
      ·exact _P fun z=>FQ.f1 _k0 0 m0 m5
      ·exact _P fun z=>FQ.f3 _k3 0 m6 m5
      ·exact FQ.g16 _k19 28 Q6 Q7 Q2 Q8 Q4 Q9 J4 J3 ut erz m4 m8 m0 m3 m5
      ·exact FQ.g16 _k19 29 Q6 Q7 Q8 Q4 Q9 J4 J3 ut ue erz m4 m8 m0 m3 u3
      ·exact FQ.g16 _k20 1 Q6 Q7 Q2 Q8 Q4 Q9 J4 ut erz m4 m8 m0 m3 u4 m5
      ·exact FQ.g16 _k19 31 Q6 Q7 Q8 Q4 Q9 J4 J3 ut ue erz m4 m8 m0 m3 m5
      ·exact FQ.g16 _k20 0 Q6 Q7 Q8 Q4 Q9 J4 J3 ut ue erz m4 m8 m0 m3 m5
    ·rcases h.zeros60 with ⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩
     ·exact _P fun z=>FQ.f1 _k0 0 m0 m2
     ·exact FQ.g16 _k20 2 Q6 Q7 Q8 J3 ut uv rb ez ezr m4 m8 m0 m3 u2 m6
     ·exact FQ.g16 _k20 3 Q6 Q7 Q2 Q8 Q4 Q9 J3 ut erz m4 m8 m0 m3 u2 u4
     ·exact FQ.g16 _k20 4 Q6 Q7 Q3 Q8 Q4 J3 n8 un ezr erz m4 m8 m3 u2 u4
     ·exact FQ.g16 _k20 5 Q6 Q7 Q8 Q4 J0 re ut erz m4 m8 m0 m3 u2 u1 u4
     ·exact FQ.g16 _k20 6 Q6 Q7 Q3 Q8 J3 n8 un rb ez ezr m4 m8 m3 u2 u4
     ·exact FQ.g16 _k20 7 Q6 Q7 Q3 Q8 J3 n8 un ez ezr erz m4 m8 m3 u2 u4
   ·rcases h.cash67 with m1|⟨m1,m3⟩
    ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u1⟩
     ·exact FQ.g16 _k20 8 Q6 Q7 Q8 J4 Q0 ur ue erz az hz.hw m4 m8 u0 m3 m6
     ·exact FQ.g16 _k20 9 Q6 Q7 Q8 Q0 ur ue erz az hz.hw m4 m8 u0 m3 m6 u1
  ·rcases h.noGPay with m0|⟨m0,u0⟩|m0
   ·exact _P fun z=>FQ.f8 _k7 1 Q2 Q4 h.q.hv.2 h.b0 h.so az hz.hw m4 m0
   ·rcases h.cash67 with m1|⟨m1,m3⟩
    ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k20 10 Q6 Q7 Q2 Q8 Q4 Q9 J0 J4 Q0 ur erz m4 m8 m3 m6
   ·rcases h.zeros60 with ⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m2
     ·obtain ⟨m5,u3⟩:=compatibleZero67x2 (mix) m4 (by decide)
      exact FQ.g16 _k20 11 Q6 Q7 Q8 Q9 J4 ur ue erz az hz.hw m4 m8 m0 m6 u3
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k20 12 Q6 Q7 Q3 Q8 J4 J3 n8 un ez ezr m4 m8 m0 m3 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k20 13 Q6 Q7 Q2 Q8 Q4 Q9 J4 J3 ut erz m4 m8 m1 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k20 14 Q6 Q7 Q3 Q8 Q4 J4 J3 n8 un ezr erz m4 m8 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k20 15 Q6 Q7 Q4 J0 J4 re ut ue erz m4 m8 m1 u2 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k20 16 Q6 Q7 Q3 Q8 J4 J3 n8 un ez ezr m4 m8 m0 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k20 17 Q6 Q7 Q3 Q8 J4 J3 n8 un ez ezr erz m4 m8 u8 m6
  ·rcases h.noGPay with m0|⟨m0,u0⟩|m0
   ·exact _P fun z=>FQ.f8 _k7 2 Q2 Q4 h.q.hv.2 h.b0 h.so az hz.hw m4 m0
   ·rcases h.cash67 with m1|⟨m1,m3⟩
    ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k20 18 Q6 Q7 Q2 Q8 Q4 Q9 J0 J4 Q0 ur erz m4 m8 m3 m6
   ·rcases h.zeros60 with ⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m2
     ·obtain ⟨m5,u3⟩:=compatibleZero67x3 (mix) m4 (by decide)
      exact FQ.g16 _k20 19 Q6 Q7 Q2 Q8 Q4 J0 J4 ur erz az m4 m8 m0 m6 u3
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k20 20 Q6 Q7 Q3 Q8 J4 J3 n8 un ez ezr m4 m8 m0 m3 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k20 21 Q6 Q7 Q8 Q4 J4 J3 ut ezr erz hz.hw m4 m8 m1 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k20 22 Q6 Q7 Q3 Q8 Q4 J4 J3 n8 un ezr erz m4 m8 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k20 23 Q6 Q7 Q8 Q4 Q9 J4 re ut erz m4 m8 m1 u2 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k20 24 Q6 Q7 Q3 Q8 J4 J3 n8 un ez ezr m4 m8 m0 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k20 25 Q6 Q7 Q3 Q8 J4 J3 n8 un ez ezr erz m4 m8 u8 m6
  ·rcases compatibleZero67x4 (mix) m4 (by decide) with ⟨m0,u0,u5⟩|⟨m0,u0,u5⟩|⟨m0,u0⟩
   ·exact FQ.g15 _k11 27 Q6 Q7 Q8 J4 Q1 ut uv uk ez kz kwz m4 m8 u5
   ·exact FQ.g15 _k11 28 Q6 Q7 Q8 Q1 ut uv uk ez kz kwz m4 m8 u0 u5
   ·exact FQ.g15 _k11 29 Q6 Q7 Q8 J4 Q1 ut uv uk ez kz kwz m8 m0 u0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q0:=h.pay.floor;have Q1:=h.pay.pos;have Q3:=h.q.he.2;have Q4:=h.q.hv.1;have Q5:=h.q.hv.2;have Q7:=h.q.hL;have Q8:=h.q.hi;have J0:=h.q.ha;have J4:=h.cz;have J6:=h.b0;have J7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m4,m8⟩|⟨m4,m8⟩|⟨m4,m8,k7⟩|⟨m4,m8,k7⟩|⟨m4,m8⟩
  ·rcases hf with m0|m0
   ·rcases compatibleFar67x0 (costs53 mix hp) m4 (by decide) with ⟨m1,m3⟩|⟨m1,m3,u2⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with m2|m2
     ·exact FQ.g17 _k33 18 Q7 Q3 Q5 h.q.hK J4 n8 Q0 av uk cm hg lf m8 m0 m3 m2
     ·rcases h.bucket hg with m5|⟨m5,u3⟩|⟨m5,u3⟩|⟨m5,u3⟩
      ·rcases splitMultiple53 hb0 (by decide) (-49) with m9|m9
       ·exact FQ.g17 _k33 19 h.q.hc Q7 Q3 Q8 Q5 J4 Q0 un av uk lf m8 m3 m2 m5 m9
       ·exact FQ.g17 _k33 20 h.q.hc Q7 Q3 Q8 Q5 h.q.hK J4 n8 Q0 av uk m8 m3 m2 m5 m9
      ·exact FQ.g17 _k33 21 Q7 Q3 Q8 Q5 J4 n8 Q0 un av uk lf m8 m0 m3 m5 u3
      ·exact FQ.g17 _k33 22 Q7 Q3 Q8 Q5 J4 n8 Q0 un av uk lf m8 m0 m3 m5 u3
      ·exact FQ.g17 _k33 23 Q7 Q3 Q8 Q5 h.q.hK J4 n8 Q0 av uk lf m8 m0 m3 m5 u3
    ·exact FQ.g16 _k20 26 Q7 Q3 Q8 J6 J7 J4 Q1 ut uv cm hg ie m8 m0 m1 u2
   ·rcases compatibleFar67x0 (costs53 mix hp) m4 (by decide) with ⟨m1,m3⟩|⟨m1,m3,u2⟩
    ·exact FQ.g17 _k33 24 Q7 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hg m4 m8 m0 m3
    ·exact FQ.g17 _k33 25 Q7 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hg m4 m8 m0 u2
  ·rcases hf with m0|m0
   ·rcases h.far1 hg more m4 with m1|m1
    ·obtain ⟨m2,m6,u1⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
     exact FQ.g16 _k20 27 Q7 Q3 Q8 Q5 J6 J7 J4 Q1 ut uv cm hg m4 m8 m0 u1
    ·rcases h.bucket hg with m2|⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m1 m2
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g16 _k20 28 Q7 Q3 Q8 Q5 J6 J7 J4 Q1 ut uv m4 m8 m0 m1 m6 u9
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g16 _k20 29 Q7 Q3 Q8 Q5 J6 J7 J4 Q1 ut uv m4 m8 m0 m2 m6 u9
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g16 _k20 30 Q7 Q3 Q8 J6 J7 J4 Q1 ut uv ie m4 m8 m0 m2 m6 u9
   ·rcases h.far1 hg more m4 with m1|m1
    ·obtain ⟨m2,m6,u1⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
     exact FQ.g17 _k33 26 Q7 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hg m4 m8 m0 u1
    ·rcases h.bucket hg with m2|⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m1 m2
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g17 _k33 27 Q7 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av m4 m8 m0 m1 m6 u9
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g17 _k33 28 Q7 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av m4 m8 m0 m2 m6 u9
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g17 _k33 29 Q7 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av m4 m8 m0 m2 m6 u9
  ·rcases id hp with m0|⟨m0,u0⟩|m0
   ·exact _P fun z=>FQ.f3 _k2 0 m4 m0
   ·rcases compatibleFar67x2 (costs53 mix hp) m4 (by decide) with ⟨m1,m3,u2⟩|⟨m1,m3⟩
    ·exact FQ.g16 _k20 31 Q3 Q8 Q5 J6 J7 J4 Q1 ut uv cm gr her m4 k7 u0 u2
    ·exact _P fun z=>FQ.f3 _k2 1 m0 m1
   ·rcases compatibleFar67x2 (costs53 mix hp) m4 (by decide) with ⟨m1,m3,u2⟩|⟨m1,m3⟩
    ·exact _P fun z=>FQ.f3 _k2 2 m0 m1
    ·exact FQ.g17 _k33 30 Q7 Q3 Q8 Q5 J4 Q0 ut uv av cm gr her hw k7 m0 m3
  ·obtain ⟨m0,u0⟩:=compatibleFar67x3 (costs53 mix hp) m4 (by decide)
   exact FQ.g17 _k33 31 Q7 Q3 Q8 Q5 J4 Q0 ut uv av cm gr her hw m4 k7 u0
  ·obtain ⟨m0,u0⟩:=compatibleFar67x4 (costs53 mix hp) m4 (by decide)
   exact FQ.g17 _k34 0 Q7 Q3 Q8 Q5 J4 Q0 ut uv av cm gr her hw m4 m8 u0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q1:=h.pay.pos;have Q3:=h.q.he.2;have Q4:=h.q.hv.1;have Q6:=h.q.hc;have Q8:=h.q.hi;have J0:=h.q.ha;have J4:=h.cz;have J6:=h.b0;have J7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m7|m7
  ·specialize eqn2 m7
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn m7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6⟩:=eqn2
      exact FQ.g18 _k41 10 Q6 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs hL wax1 m0 m2 m6
     ·obtain ⟨m2,m6⟩:=eqn2
      exact FQ.g17 _k34 1 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un uv hg hs hL wax0 wax1 m1 m6
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m3⟩
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3⟩:=eqn2
       exact FQ.g17 _k34 2 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un uv hg hs hL wax1 m0 m5 u3
      ·obtain ⟨m5,u3⟩:=eqn2
       exact FQ.g17 _k34 2 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un uv hg hs hL wax1 m0 m5 u3
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 0 hg m3 m5
      ·obtain ⟨m5,u3⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 0 hg m3 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6,u1,u4⟩:=eqn2
      exact FQ.g18 _k41 11 Q6 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs wax1 wax3 m0 m2 u4
     ·obtain ⟨m2,m6,u1,u4⟩:=eqn2
      exact FQ.g17 _k34 3 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un uv hg hs wax0 wax1 wax3 m1 u4
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m3⟩
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact FQ.g17 _k34 4 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un uv hg hs wax1 wax3 m0 m5 k2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact FQ.g17 _k34 4 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un uv hg hs wax1 wax3 m0 m5 k2
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m3 m5
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m3 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6,u1,u4⟩:=eqn2
      exact FQ.g18 _k42 0 Q6 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs wax1 wax3 m0 m2 u4
     ·obtain ⟨m2,m6,u1,u4⟩:=eqn2
      exact FQ.g18 _k42 0 Q6 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs wax1 wax3 m0 m2 u4
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m3⟩
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact FQ.g18 _k42 1 Q6 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs wax0 wax1 wax3 m2 k2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact FQ.g17 _k34 5 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un uv hs m7 wax1 wax3 m0 m1 k2
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m3 m5
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m3 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6,u1⟩:=eqn2
      exact FQ.g18 _k42 2 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un av ue hs rv lmu2 m7 wax2 m0 u1
     ·obtain ⟨m2,m6,u1⟩:=eqn2
      exact FQ.g18 _k42 2 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un av ue hs rv lmu2 m7 wax2 m0 u1
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6,u1⟩:=eqn2
      exact FQ.g18 _k42 2 Q6 Q3 Q8 J6 J7 J4 Q1 n8 un av ue hs rv lmu m7 wax2 m1 u1
     ·obtain ⟨m2,m6,u1⟩:=eqn2
      rcases h.vCases with m5|⟨m5,u3,u9,k2,p2,p1⟩
      ·rcases step53 w (0) with m9|m9
       ·exact FQ.g16 _k21 0 Q6 Q8 J4 Q1 n8 re uk ue hk m7 wax0 wax2 u1 m5 m9
       ·rcases h.uCases with u7|⟨u7,n1,p6,n4,n5⟩
        ·rcases step53 i (0) with k0|k0
         ·exact FQ.g16 _k21 1 Q6 Q3 Q4 J6 J7 J4 Q1 n8 hs m7 wax0 wax2 u1 m9 u7 k0
         ·exact FQ.g16 _k21 2 Q6 Q3 J6 J7 J4 Q1 n8 re hs m7 wax0 wax2 u1 m5 u7 k0
        ·exact FQ.g16 _k21 3 Q6 Q3 Q8 J4 Q1 uk ur hk m7 wax0 wax2 u1 m5 u7 n1
      ·have vr:=hv m5
       rcases nearDiv53 nuq2 with m9|⟨m9,k3⟩
       ·exact FQ.g17 _k34 6 Q6 Q3 Q8 J6 J7 J4 Q1 n8 hs m7 wax0 wax2 m0 u1 m5 p1 m9
       ·rcases splitGap53 h.q.hp (by decide) (0) with u7|u7
        ·exact _P fun z=>FQ.f2 _k1 9 Q3 vr u7
        ·exact FQ.g16 _k21 4 Q6 Q3 Q8 J6 J7 J4 Q1 n8 hs m7 wax0 wax2 u1 m5 p1 u7
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m0|m0
   ·rcases nu with m1|m1
    ·exact FQ.g19 _k44 16 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hs hL lmu2 m7 y2 y m0 m1
    ·exact FQ.g19 _k44 17 Q3 Q8 J6 J7 J4 Q1 n8 re un av cm hs rv lmu2 m7 y2 y m0 m1
   ·rcases nearDiv53 nuq2 with m1|⟨m1,m3⟩
    ·rcases nu with m2|m2
     ·exact FQ.g19 _k44 18 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hs lmu m7 y2 y m0 m1 m2
     ·exact FQ.g18 _k42 3 Q3 Q8 J6 J7 J4 Q1 n8 un uv cm hs lmu2 m7 y2 y m0 m1 m2
    ·rcases nu with m2|m2
     ·exact FQ.g19 _k44 19 Q3 Q8 Q4 J0 J6 J7 J4 Q1 n8 re av cm hs lmu m7 y2 y m3 m2
     ·exact FQ.g18 _k42 4 Q3 Q8 J6 J7 J4 Q1 ut uv ue cm hs rv m7 y2 y m1 m3 m2
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q0:=h.pay.floor;have Q1:=h.pay.pos;have Q3:=h.q.he.2;have Q4:=h.q.hv.1;have Q5:=h.q.hv.2;have Q6:=h.q.hc;have Q7:=h.q.hL;have Q8:=h.q.hi;have J0:=h.q.ha;have J4:=h.cz;have J6:=h.b0;have J7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k1⟩|⟨m7,k1⟩|⟨m7,k1⟩
  ·have extra:=mainY m7
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one m7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k7 3 Q4 Q5 J0 J6 J7 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k7 4 Q4 Q5 J0 J6 J7 hg hw high.eq wax0
   ·obtain ⟨m0,u0,u5⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact FQ.g17 _k34 7 Q6 Q3 Q4 J6 J7 J4 Q1 ut av hg la hw high.eq wax0 wax1 wax2 u5
   ·obtain ⟨m0,u0⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with m1|⟨m1,m3,u2,u8,k8⟩
    ·rcases step53 r (115) with m2|m2
     ·rcases step53 i (0) with m5|m5
      ·exact _P fun z=>FQ.f8 _k7 6 Q4 J0 J6 J7 hg high.eq wax0 m2 m5
      ·rcases step53 r (114) with m9|m9
       ·exact _P fun z=>FQ.f8 _k7 7 Q4 Q5 J0 J6 J7 hg high.eq wax0 m9
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u7|u7
        ·rcases step53 a (0) with k0|k0
         ·exact FQ.g17 _k34 8 Q6 Q7 Q3 J4 Q1 n8 un av high.eq m7 wax1 m0 u0 m5 m9 k0
         ·exact _P fun z=>FQ.f8 _k7 8 Q4 Q5 J6 J7 hg high.eq wax0 m2 k0
        ·exact _P fun z=>FQ.f9 _k8 6 Q4 Q5 J6 J7 ya hg high.eq wax0 m2 u7
     ·rcases h.vCases with m5|⟨m5,u3,u9,k2,p2,p1⟩
      ·rcases h.highCash64 high with ⟨m9,k3⟩|m9|⟨m9,k3,n0,n3⟩|⟨m9,k3,n0,n3⟩
       ·rcases splitGap53 h.q.hp (by decide) (57) with u7|u7
        ·exact _P fun z=>FQ.f2 _k1 10 Q3 m2 u7
        ·exact FQ.g16 _k21 5 Q6 Q7 Q3 Q8 J6 J7 J4 Q1 m7 wax0 wax1 u0 m1 m5 m9 u7
       ·rcases splitGap53 h.q.hp (by decide) (57) with u7|u7
        ·exact _P fun z=>FQ.f2 _k1 10 Q3 m2 u7
        ·exact FQ.g17 _k34 9 Q6 Q7 h.q.he.1 Q8 J4 Q1 n8 high.eq m7 wax0 wax1 u0 m1 m5 m9 u7
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u7|u7
        ·exact _P fun z=>FQ.f2 _k1 12 ay k3 u7
        ·rcases step53 r (116) with k0|k0
         ·exact FQ.g18 _k42 5 Q6 Q7 Q3 Q4 J6 J7 J4 Q1 n8 ya hg high.eq wax0 wax1 u0 m1 u7 k0
         ·exact FQ.g16 _k21 6 Q6 Q7 Q3 Q8 J6 J7 J4 Q1 n8 m7 wax0 wax1 u0 m1 m5 k0
       ·exact _P fun z=>FQ.f9 _k8 1 Q3 Q4 Q5 J6 J7 hg hw high.eq wax0 n0
      ·rcases step53 r (116) with m9|m9
       ·exact _P fun z=>FQ.f5 _k4 0 hg high.eq wax0 u3 k2 m9
       ·exact FQ.g17 _k34 10 Q6 Q7 Q3 Q8 J4 Q1 n8 high.eq m7 wax0 wax1 u0 m1 m5 u3 m9
    ·exact FQ.g17 _k34 11 Q6 Q7 Q3 Q8 J6 J7 J4 Q1 um uv hg high.eq wax0 wax1 u0 m3 u2
   ·obtain ⟨m0,u0,u5,u6⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g17 _k34 12 Q6 Q3 Q8 Q4 J6 J7 J4 Q1 ut av hg la high.eq wax0 wax1 wax3 u6
   ·obtain ⟨m0,u0,u5⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with m1|⟨m1,m3,u2,u8,k8⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with m2|m2
     ·exact FQ.g17 _k34 13 Q6 Q7 Q3 Q4 J0 J6 J4 Q1 n8 hg la high.eq wax0 wax2 u5 m1 m2
     ·exact FQ.g17 _k34 14 Q6 Q7 Q3 Q8 J6 J4 Q1 n8 av hg la high.eq wax0 wax2 u5 m1 m2
    ·exact FQ.g17 _k34 15 Q6 Q7 Q3 Q8 J6 J7 J4 Q1 um uv hg high.eq wax0 wax2 u5 m3 u2
   ·rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩|⟨m0,u0,u5,u6,k6⟩
    ·rcases h.cash67 with m1|⟨m1,m3⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
     ·obtain ⟨m2,m6,u1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      exact FQ.g17 _k34 16 Q6 Q3 Q8 J4 Q0 uv av lm high.eq high.w2 m7 wax0 wax1 wax2 m3 u1
    ·obtain ⟨m1,m3,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (373) with m2|m2
     ·exact FQ.g17 _k34 17 Q6 Q4 Q5 J4 ut high.eq m7 wax0 wax1 wax2 m0 u0 u5 u6 u2 m2
     ·rcases h.vCases with m5|⟨m5,u3,u9,k2,p2,p1⟩
      ·rcases step53 i (0) with m9|m9
       ·exact FQ.g17 _k35 0 Q6 J0 J4 ut lm high.eq m7 wax0 wax1 wax2 m0 u5 u6 u2 m5 m9
       ·exact FQ.g17 _k35 1 Q6 Q3 J0 J4 ut lm high.eq m7 wax0 wax1 wax2 m0 u2 m2 m5 m9
      ·exact FQ.g17 _k35 2 Q6 Q3 Q8 J4 n8 high.eq high.w2 m7 wax0 wax1 wax2 u6 u2 m5 u3 p1
    ·rcases h.vCases with m1|⟨m1,m3,u2,u8,k8,p0⟩
     ·obtain ⟨m2,m6,u1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases step53 r (85) with m5|m5
      ·exact _P fun z=>FQ.f6 _k5 6 Q3 J0 hg lm u0 m1 m5
      ·rcases splitGap53 h.q.hp (by decide) (42) with m9|m9
       ·exact _P fun z=>FQ.f2 _k1 11 Q3 m5 m9
       ·exact FQ.g17 _k35 3 Q6 Q3 Q8 J4 ut lm high.w5 m7 wax0 wax1 wax2 m0 u6 m1 u1 m9
     ·exact _P fun z=>FQ.f6 _k5 1 Q3 Q8 high.w2 u5 m1 m3
    ·obtain ⟨m1,m3,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g17 _k35 4 Q6 Q3 Q4 J4 ut ie lm high.eq m7 wax0 wax1 wax2 m0 u0 u6 u2
    ·obtain ⟨m1,m3,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g17 _k35 5 Q6 Q4 Q5 J4 ut ie lm high.eq m7 wax0 wax1 wax2 m0 u0 u6 u2
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩|⟨m0,u0,u5,u6,k6⟩
     ·rcases h.cash67 with m1|⟨m1,m3⟩
      ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k35 6 Q6 Q7 Q3 Q8 J4 Q0 uv av lm high.eq high.w2 m7 wax0 y7 m3 m6
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k35 7 Q6 Q7 Q3 Q4 J0 J4 ut high.eq high.w2 m7 wax0 y7 m0 u5 u6 m3
     ·rcases h.vCases with m1|⟨m1,m3,u2,u8,k8,p0⟩
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k35 8 Q6 Q7 Q3 Q8 J0 J4 ut lm high.eq m7 wax0 y7 m0 u6 m1 m6
      ·exact _P fun z=>FQ.f6 _k5 1 Q3 Q8 high.w2 u5 m1 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k35 9 Q6 Q7 Q4 Q5 J4 ut ie lm high.eq m7 wax0 y7 m0 u0 u6 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k35 10 Q6 Q7 Q3 Q4 J4 ut ie lm high.eq m7 wax0 y7 m0 u0 u6 m3
    ·rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩|⟨m0,u0,u5,u6,k6⟩
     ·rcases h.cash67 with m1|⟨m1,m3⟩
      ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k35 11 Q6 Q7 Q3 Q8 J4 Q0 uv av lm high.eq high.w2 m7 wax1 ge8 m3 m6
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k35 12 Q6 Q7 Q3 Q4 J0 J4 ut high.eq high.w2 m7 wax1 ge8 m0 u5 u6 m3
     ·rcases h.vCases with m1|⟨m1,m3,u2,u8,k8,p0⟩
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k35 13 Q6 Q7 Q3 Q8 J0 J4 ut lm high.eq m7 wax1 ge8 m0 u6 m1 m6
      ·exact _P fun z=>FQ.f6 _k5 1 Q3 Q8 high.w2 u5 m1 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k35 14 Q6 Q7 Q3 Q4 J4 ut ie lm high.eq m7 wax1 ge8 m0 u0 u6 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k35 14 Q6 Q7 Q3 Q4 J4 ut ie lm high.eq m7 wax1 ge8 m0 u0 u6 m3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 m7 with m0|⟨m0,u0⟩|m0
   ·exact FQ.g17 _k35 15 Q7 Q3 Q8 Q4 J6 J7 J4 Q1 ut av la high.eq m7 k1 y y2 m0
   ·exact FQ.g17 _k35 16 Q3 Q8 Q4 J6 J7 J4 Q1 ut av la high.eq m7 k1 y y2 m0 u0
   ·rcases h.vCases with m1|⟨m1,m3,u2,u8,k8,p0⟩
    ·rcases h.mains60 high with ⟨m2,m6⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4,k9⟩|⟨m2,m6,u1,u4,k9⟩
     ·rcases h.cash67 with m5|⟨m5,u3⟩
      ·exact _P fun z=>FQ.f1 _k0 2 m2 m5
      ·exact FQ.g17 _k35 17 Q7 Q3 Q8 J0 J4 Q0 av lm high.eq m7 k1 y y2 m0 m1 u3
     ·rcases splitGap53 h.q.hp (by decide) (84) with m5|m5
      ·exact _P fun z=>FQ.f6 _k5 7 Q3 Q4 Q5 J0 lm m7 m5
      ·rcases step53 k (181) with m9|m9
       ·rcases step53 i (0) with u7|u7
        ·exact _P fun z=>FQ.f7 _k6 1 J0 lm high.eq m7 m0 m6 m9 u7
        ·exact FQ.g17 _k35 18 Q7 Q3 J4 ut high.eq m7 k1 y y2 m0 m1 m2 m6 u4 m5 u7
       ·rcases step53 p (194) with u7|u7
        ·exact FQ.g17 _k35 19 Q7 Q3 J4 ut high.eq m7 k1 y y2 m0 m1 m2 u1 u4 m9 u7
        ·exact FQ.g17 _k35 20 Q7 Q3 Q8 J0 J4 ut high.eq m7 k1 y y2 m1 m2 u1 m9 u7
     ·rcases step53 k (181) with m5|m5
      ·exact _P fun z=>FQ.f8 _k7 9 Q3 lm high.eq m7 m0 m1 m6 m5
      ·rcases step53 p (192) with m9|m9
       ·rcases step53 w (341) with u7|u7
        ·exact _P fun z=>FQ.f9 _k8 7 Q3 high.eq m7 m0 m1 u1 u4 m5 m9 u7
        ·rcases h.highCash64 high with ⟨k0,p5⟩|k0|⟨k0,p5,n2,p8⟩|⟨k0,p5,n2,p8⟩
         ·exact _P fun z=>FQ.f1 _k0 0 m2 k0
         ·exact _P fun z=>FQ.f7 _k6 2 Q3 lm high.eq m7 m1 m6 u7 k0
         ·exact FQ.g17 _k35 21 Q7 Q3 J4 ut high.eq m7 k1 y y2 m0 m1 m2 m5 p5 n2 p8
         ·exact FQ.g17 _k35 22 Q7 Q3 Q8 J4 ut lm high.eq m7 k1 y y2 m1 m2 m5 p5 p8
       ·rcases step53 r (170) with u7|u7
        ·exact _P fun z=>FQ.f7 _k6 3 Q3 J0 lm high.eq high.w2 m7 m6 u7
        ·rcases step53 w (341) with k0|k0
         ·rcases step53 p (194) with k5|k5
          ·exact _P fun z=>FQ.f9 _k8 8 Q3 high.eq m7 m0 m1 u1 u4 m5 k0 k5
          ·exact FQ.g16 _k21 7 Q7 Q3 Q8 J4 ut m7 k1 y y2 m1 m2 m5 u7 k0 k5
         ·exact FQ.g17 _k35 23 Q7 Q3 Q8 J4 ut lm high.eq m7 k1 y y2 m1 m2 m5 m9 k0
     ·exact FQ.g17 _k35 24 Q7 Q4 Q5 J4 ut ie lm high.eq m7 k1 y y2 m0 m2 m6 u4
     ·exact FQ.g17 _k35 24 Q7 Q4 Q5 J4 ut ie lm high.eq m7 k1 y y2 m0 m2 m6 u4
    ·rcases h.mains60 high with ⟨m2,m6⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4,k9⟩|⟨m2,m6,u1,u4,k9⟩
     ·exact _P fun z=>FQ.f1 _k0 0 k8 m2
     ·exact FQ.g17 _k35 25 Q7 Q3 Q8 J4 n8 high.eq high.w2 m7 k1 y y2 m0 m1 m3 p0 u4
     ·exact _P fun z=>FQ.f6 _k5 4 Q3 Q8 high.w2 m1 m3 u1
     ·exact _P fun z=>FQ.f6 _k5 5 ie high.w2 m1 m3 m6
     ·exact _P fun z=>FQ.f6 _k5 5 ie high.w2 m1 m3 m6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 m7 with m0|⟨m0,u0,u5⟩|m0
   ·exact FQ.g17 _k35 26 Q7 Q3 Q8 Q4 J6 J7 J4 Q1 ut av la high.eq m7 k1 y y2 m0
   ·exact FQ.g17 _k35 27 Q3 Q8 Q4 J6 J4 Q1 ut av lm la high.eq m7 k1 y y2 m0 u0
   ·exact FQ.g17 _k35 28 Q7 Q3 Q5 J4 Q0 ut uv av lm high.eq high.w2 m7 k1 y y2 m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k35 29 Q7 Q3 Q8 J6 J4 Q1 n8 ut av lm la high.eq high.w2 m7 k1 y y2
theorem cLocalG128At128x65_10:MixRules62 .psi 128 ⟨1809478829,1842678572,-1731296182,395033048,1035206584,-1430223632,-285302699,0,39025186,1731304182,26020374,38592290,-561443253,100,55658002,0,9904089⟩ 41613407:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q0:=h.pay.floor;have Q1:=h.pay.pos;have Q2:=h.q.he.1;have Q3:=h.q.he.2;have Q4:=h.q.hv.1;have Q5:=h.q.hv.2;have Q6:=h.q.hc;have Q7:=h.q.hL;have Q8:=h.q.hi;have Q9:=h.q.hr;have J0:=h.q.ha;have J3:=h.limit;have J4:=h.cz;have J6:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m4,m8,k7,p3⟩|⟨m4,m8⟩|⟨m4,m8⟩|⟨m4,m8⟩|⟨m4,m8⟩
  ·rcases compatibleZero67x0 (mix) m4 (by decide) with ⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩
   ·exact FQ.g15 _k11 30 Q6 Q8 J6 J4 Q1 n8 un ue ezr erz kwz m4 m8 p3 u6
   ·exact FQ.g15 _k11 31 Q6 Q8 J6 Q1 n8 un ue ezr erz kwz m4 m8 p3 u6 k6
  ·rcases h.fix with m0|⟨m0,u0,u5⟩
   ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m1,m3⟩|⟨m1,m3,u2⟩
    ·rcases h.zeros60 with ⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩|⟨m2,m6,u1,u4⟩
     ·exact _P fun z=>FQ.f1 _k0 0 m0 m2
     ·exact FQ.g16 _k21 8 Q6 Q7 Q8 J6 J4 J3 ut uv rb ez ezr m4 m8 m0 m3 m6
     ·exact FQ.g16 _k21 9 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m0 m3 u4
     ·rcases h.zero66 with m5|m5|m5|m5
      ·exact _P fun z=>FQ.f1 _k0 0 m0 m5
      ·exact _P fun z=>FQ.f3 _k3 0 m6 m5
      ·rcases h.zero67 with m9|m9|m9|⟨m9,k3⟩|m9|m9|m9
       ·exact _P fun z=>FQ.f1 _k0 0 m0 m9
       ·exact _P fun z=>FQ.f3 _k3 0 m6 m9
       ·exact FQ.g16 _k21 10 Q6 Q7 Q2 Q8 Q9 J6 J4 J3 ut erz hz.hw m4 m8 m0 m3 m9
       ·exact FQ.g16 _k21 11 Q6 Q7 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m0 m3 m5 k3
       ·exact FQ.g16 _k21 12 Q6 Q7 Q8 Q4 Q9 J6 J4 ut erz m4 m8 m0 m3 u4 m5 m9
       ·exact FQ.g16 _k21 13 Q6 Q7 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m0 m3 m5 m9
       ·exact FQ.g16 _k21 14 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m0 m3 m9
      ·rcases h.zero67 with m9|m9|m9|⟨m9,k3⟩|m9|m9|m9
       ·exact _P fun z=>FQ.f1 _k0 0 m0 m9
       ·exact _P fun z=>FQ.f3 _k3 0 m6 m9
       ·exact FQ.g16 _k21 15 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 ut erz m4 m8 m0 m3 m5 m9
       ·exact FQ.g16 _k21 16 Q6 Q7 Q2 Q8 Q4 J6 J4 n8 un ezr erz m4 m8 m3 m5 k3
       ·exact FQ.g16 _k21 17 Q6 Q7 Q2 Q8 Q4 J6 J4 n8 un ezr erz m4 m8 m3 u4 m9
       ·exact FQ.g16 _k21 18 Q6 Q7 Q2 Q8 Q4 J6 J4 n8 un ezr erz m4 m8 m3 m5 m9
       ·exact FQ.g16 _k21 19 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 ut erz m4 m8 m0 m3 m5 m9
     ·exact FQ.g16 _k21 20 Q6 Q7 Q4 J0 J6 J4 re ut ue erz m4 m8 m0 m3 u1 u4
     ·rcases h.noGPay with m5|⟨m5,u3⟩|m5
      ·exact _P fun z=>FQ.f8 _k7 0 Q2 Q4 Q5 J6 h.so az hz.hw m4 m5
      ·exact _P fun z=>FQ.f1 _k0 0 m0 m5
      ·rcases h.zero67 with m9|m9|m9|⟨m9,k3⟩|m9|m9|m9
       ·exact _P fun z=>FQ.f1 _k0 0 m0 m9
       ·exact _P fun z=>FQ.f3 _k3 0 m6 m9
       ·exact FQ.g16 _k21 21 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m0 m3 m9
       ·exact FQ.g16 _k21 22 Q6 Q7 Q8 Q4 Q9 J6 J4 J3 ut ue erz m4 m8 m0 m3 k3
       ·exact FQ.g16 _k21 23 Q6 Q7 Q8 Q4 Q9 J6 J4 ut erz hz.hw m4 m8 m0 m3 u4 m9
       ·exact FQ.g16 _k21 24 Q6 Q7 Q8 Q4 Q9 J6 J4 J3 ut ue erz m4 m8 m0 m3 m9
       ·exact FQ.g16 _k21 14 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m0 m3 m9
     ·rcases h.zero67 with m5|m5|m5|⟨m5,u3⟩|m5|m5|m5
      ·exact _P fun z=>FQ.f1 _k0 0 m0 m5
      ·exact _P fun z=>FQ.f3 _k3 0 m6 m5
      ·exact FQ.g16 _k21 21 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m0 m3 m5
      ·exact FQ.g16 _k21 22 Q6 Q7 Q8 Q4 Q9 J6 J4 J3 ut ue erz m4 m8 m0 m3 u3
      ·exact FQ.g16 _k21 25 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 ut erz m4 m8 m0 m3 u4 m5
      ·exact FQ.g16 _k21 24 Q6 Q7 Q8 Q4 Q9 J6 J4 J3 ut ue erz m4 m8 m0 m3 m5
      ·exact FQ.g16 _k21 14 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m0 m3 m5
    ·exact FQ.g15 _k12 0 Q6 Q7 Q4 Q5 Q9 J6 ut rb ez erz m4 m8 m0 m3 u2
   ·rcases h.cash67 with m1|⟨m1,m3⟩
    ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u1⟩
     ·exact FQ.g16 _k21 26 Q6 Q7 Q2 Q4 Q9 J0 J6 J4 Q0 ur ezr erz m4 m8 m3 m6
     ·exact FQ.g16 _k21 27 Q6 Q7 Q2 Q4 Q9 J0 J6 Q0 ur ezr erz m4 m8 m3 m6 u1
  ·rcases h.noGPay with m0|⟨m0,u0⟩|m0
   ·exact _P fun z=>FQ.f8 _k7 1 Q2 Q4 Q5 J6 h.so az hz.hw m4 m0
   ·rcases h.cash67 with m1|⟨m1,m3⟩
    ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k21 28 Q6 Q7 Q4 Q9 J6 J4 Q0 ue ezr erz az hz.hw m4 m8 m3 m6
   ·rcases h.zeros60 with ⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m2
     ·obtain ⟨m5,u3⟩:=compatibleZero67x2 (mix) m4 (by decide)
      exact FQ.g16 _k21 29 Q6 Q7 Q4 J6 J4 un ue ezr erz az hz.hw m4 m8 m0 m6 u3
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k21 30 Q6 Q7 Q3 Q8 J6 J4 J3 n8 un ez ezr m4 m8 m0 m3 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k21 31 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 J3 ut erz m4 m8 m1 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k22 0 Q6 Q7 Q3 Q8 Q4 J6 J4 J3 n8 un ezr erz m4 m8 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k22 1 Q6 Q7 Q4 J0 J6 J4 ut ue ezr erz m4 m8 m1 u2 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k22 2 Q6 Q7 Q3 Q8 J6 J4 J3 n8 un ez ezr m4 m8 m0 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact FQ.g16 _k22 3 Q6 Q7 Q3 Q8 J6 J4 J3 n8 un ez ezr erz m4 m8 u8 m6
  ·rcases h.noGPay with m0|⟨m0,u0⟩|m0
   ·exact _P fun z=>FQ.f8 _k7 2 Q2 Q4 Q5 J6 h.so az hz.hw m4 m0
   ·rcases h.cash67 with m1|⟨m1,m3⟩
    ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k22 4 Q6 Q7 Q2 Q8 Q4 Q9 J0 J6 J4 Q0 ezr erz m4 m8 m3 m6
   ·rcases h.zeros60 with ⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m2
     ·obtain ⟨m5,u3⟩:=compatibleZero67x3 (mix) m4 (by decide)
      exact FQ.g16 _k22 5 Q6 Q7 Q2 Q8 Q4 Q9 J6 J4 av ezr erz m4 m8 m0 m6 u3
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k22 6 Q6 Q7 Q3 Q8 J6 J4 J3 n8 un ez ezr m4 m8 m0 m3 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k22 7 Q6 Q7 Q8 Q4 J6 J4 J3 ut ezr erz hz.hw m4 m8 m1 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k22 8 Q6 Q7 Q3 Q8 Q4 J6 J4 J3 n8 un ezr erz m4 m8 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k22 9 Q6 Q7 Q8 Q4 Q9 J6 J4 re ut erz m4 m8 m1 u2 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k22 10 Q6 Q7 Q3 Q8 J6 J4 J3 n8 un ez ezr m4 m8 m0 u8 m6
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact FQ.g16 _k22 11 Q6 Q7 Q3 Q8 J6 J4 J3 n8 un ez ezr erz m4 m8 u8 m6
  ·rcases compatibleZero67x4 (mix) m4 (by decide) with ⟨m0,u0,u5⟩|⟨m0,u0,u5⟩|⟨m0,u0⟩
   ·exact FQ.g15 _k12 1 Q6 Q7 Q8 J6 J4 Q1 ut uv uk ez kz kwz m4 m8 u5
   ·exact FQ.g15 _k12 2 Q6 Q7 Q8 J6 Q1 ut uv uk ez kz kwz m4 m8 u0 u5
   ·exact FQ.g15 _k12 3 Q6 Q7 Q8 J6 J4 Q1 ut uv uk ez kz kwz m8 m0 u0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q0:=h.pay.floor;have Q1:=h.pay.pos;have Q2:=h.q.he.1;have Q4:=h.q.hv.1;have Q5:=h.q.hv.2;have Q7:=h.q.hL;have Q8:=h.q.hi;have J0:=h.q.ha;have J4:=h.cz;have J6:=h.b0;have J7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m4,m8⟩|⟨m4,m8⟩|⟨m4,m8,k7⟩|⟨m4,m8,k7⟩|⟨m4,m8⟩
  ·rcases hf with m0|m0
   ·rcases compatibleFar67x0 (costs53 mix hp) m4 (by decide) with ⟨m1,m3⟩|⟨m1,m3,u2⟩
    ·exact FQ.g16 _k22 12 Q7 Q8 Q5 h.q.hK J6 J7 J4 Q1 n8 uv cm hg ie m8 m0 m3
    ·exact FQ.g16 _k22 13 Q7 Q2 Q8 J6 J7 J4 Q1 ut uv cm hg ie m8 m0 m1 u2
   ·rcases compatibleFar67x0 (costs53 mix hp) m4 (by decide) with ⟨m1,m3⟩|⟨m1,m3,u2⟩
    ·exact FQ.g17 _k35 30 Q7 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hg ie m4 m8 m0 m3
    ·exact FQ.g17 _k35 31 Q7 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hg m4 m8 m0 u2
  ·rcases hf with m0|m0
   ·rcases h.far1 hg more m4 with m1|m1
    ·obtain ⟨m2,m6,u1⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
     exact FQ.g16 _k22 14 Q7 Q2 Q8 J6 J7 J4 Q1 ut uv cm hg ie m4 m8 m0 u1
    ·rcases h.bucket hg with m2|⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m1 m2
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g16 _k22 15 Q7 Q2 Q8 J6 J7 J4 Q1 ut uv ie m4 m8 m0 m1 m6 u9
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g16 _k22 16 Q7 Q2 Q8 J6 J7 J4 Q1 ut uv ie m4 m8 m0 m2 m6 u9
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g16 _k22 17 Q7 Q2 Q8 J6 J7 J4 Q1 ut uv ie m4 m8 m0 m2 m6 u9
   ·rcases h.far1 hg more m4 with m1|m1
    ·obtain ⟨m2,m6,u1⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
     exact FQ.g17 _k36 0 Q7 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hg m4 m8 m0 u1
    ·rcases h.bucket hg with m2|⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m1 m2
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g17 _k36 1 Q7 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av m4 m8 m0 m1 m6 u9
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g17 _k36 2 Q7 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av m4 m8 m0 m2 m6 u9
     ·obtain ⟨m5,u3,u9⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact FQ.g17 _k36 3 Q7 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av m4 m8 m0 m2 m6 u9
  ·rcases id hp with m0|⟨m0,u0⟩|m0
   ·exact _P fun z=>FQ.f3 _k2 0 m4 m0
   ·rcases compatibleFar67x2 (costs53 mix hp) m4 (by decide) with ⟨m1,m3,u2⟩|⟨m1,m3⟩
    ·exact FQ.g16 _k22 18 Q8 J6 J4 Q1 um ut uv cm hg ie ef gr m4 k7 u0 u2
    ·exact _P fun z=>FQ.f3 _k2 1 m0 m1
   ·rcases compatibleFar67x2 (costs53 mix hp) m4 (by decide) with ⟨m1,m3,u2⟩|⟨m1,m3⟩
    ·exact _P fun z=>FQ.f3 _k2 2 m0 m1
    ·exact FQ.g17 _k36 4 Q7 Q8 Q5 J6 J4 n8 Q0 uv av cm ie gr her hw k7 m0 m3
  ·obtain ⟨m0,u0⟩:=compatibleFar67x3 (costs53 mix hp) m4 (by decide)
   exact FQ.g17 _k36 5 Q7 Q8 Q5 J6 J4 n8 Q0 uv av cm ie gr her hw m4 k7 u0
  ·obtain ⟨m0,u0⟩:=compatibleFar67x4 (costs53 mix hp) m4 (by decide)
   exact FQ.g17 _k36 6 Q7 Q8 Q5 J6 J4 n8 Q0 uv av cm ie gr her hw m4 m8 u0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q1:=h.pay.pos;have Q2:=h.q.he.1;have Q4:=h.q.hv.1;have Q6:=h.q.hc;have Q8:=h.q.hi;have J0:=h.q.ha;have J4:=h.cz;have J6:=h.b0;have J7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m7|m7
  ·specialize eqn2 m7
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn m7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6⟩:=eqn2
      exact FQ.g18 _k42 6 Q6 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs hL wax1 m0 m2 m6
     ·obtain ⟨m2,m6⟩:=eqn2
      exact FQ.g17 _k36 7 Q6 Q8 J6 J7 J4 Q1 um ut uv hg ie hs hL wax0 wax1 m1 m6
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m3⟩
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3⟩:=eqn2
       exact FQ.g17 _k36 8 Q6 Q8 J6 J7 J4 Q1 um ut uv hg ie hs hL wax1 m0 m5 u3
      ·obtain ⟨m5,u3⟩:=eqn2
       exact FQ.g17 _k36 9 Q6 Q2 Q8 J6 J7 J4 Q1 ut uv hg ie hs hL wax1 m0 m5 u3
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 0 hg m3 m5
      ·obtain ⟨m5,u3⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 0 hg m3 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6,u1,u4⟩:=eqn2
      exact FQ.g18 _k42 7 Q6 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs wax1 wax3 m0 m2 u4
     ·obtain ⟨m2,m6,u1,u4⟩:=eqn2
      exact FQ.g17 _k36 10 Q6 Q8 J6 J7 J4 Q1 um ut uv hg ie hs wax0 wax1 wax3 m1 u4
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m3⟩
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact FQ.g17 _k36 11 Q6 Q8 J6 J7 J4 Q1 um ut uv hg ie hs wax1 wax3 m0 m5 k2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact FQ.g17 _k36 12 Q6 Q2 Q8 J6 J7 J4 Q1 ut uv hg ie hs wax1 wax3 m0 m5 k2
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m3 m5
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m3 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6,u1,u4⟩:=eqn2
      exact FQ.g18 _k42 8 Q6 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs wax1 wax3 m0 m2 u4
     ·obtain ⟨m2,m6,u1,u4⟩:=eqn2
      exact FQ.g18 _k42 8 Q6 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs wax1 wax3 m0 m2 u4
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m3⟩
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact FQ.g18 _k42 9 Q6 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av hg hs wax0 wax1 wax3 m2 k2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact FQ.g17 _k36 13 Q6 Q2 Q8 J6 J7 J4 Q1 ut uv ie hs m7 wax1 wax3 m0 m1 k2
     ·rcases nu with m2|m2
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m3 m5
      ·obtain ⟨m5,u3,u9,k2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m3 m5
   ·rcases nu2 with m0|m0
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6,u1⟩:=eqn2
      exact FQ.g18 _k43 0 Q6 Q2 Q8 h.q.hr J6 J4 Q1 n8 un av uk hs rv lmu2 m7 wax2 m0 u1
     ·obtain ⟨m2,m6,u1⟩:=eqn2
      exact FQ.g18 _k43 0 Q6 Q2 Q8 h.q.hr J6 J4 Q1 n8 un av uk hs rv lmu2 m7 wax2 m0 u1
    ·rcases nu with m1|m1
     ·obtain ⟨m2,m6,u1⟩:=eqn2
      exact FQ.g18 _k43 0 Q6 Q2 Q8 h.q.hr J6 J4 Q1 n8 un av uk hs rv lmu m7 wax2 m1 u1
     ·obtain ⟨m2,m6,u1⟩:=eqn2
      exact FQ.g16 _k22 19 Q6 Q2 Q8 J6 J4 Q1 n8 uk ur ie hs rv m7 wax0 wax2 u1
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m0|m0
   ·rcases nu with m1|m1
    ·exact FQ.g19 _k44 20 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hk hL lmu2 m7 y2 y m0 m1
    ·exact FQ.g19 _k44 21 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av cm hk lmu2 lmu m7 y2 y m0 m1
   ·rcases nearDiv53 nuq2 with m1|⟨m1,m3⟩
    ·rcases nu with m2|m2
     ·exact FQ.g19 _k44 22 Q2 Q8 J0 J6 J7 J4 Q1 n8 av cm ie hk lmu m7 y2 y m0 m1 m2
     ·exact FQ.g18 _k43 1 Q2 Q8 J6 J7 J4 Q1 ut uv cm ie hs lmu2 m7 y2 y m0 m1 m2
    ·rcases nu with m2|m2
     ·exact FQ.g19 _k44 23 Q2 Q8 J6 J7 J4 Q1 n8 un av ue cm ie hs lmu m7 y2 y m0 m2
     ·exact FQ.g18 _k43 2 Q2 Q8 J6 J4 Q1 n8 uk ur cm ie hs rv m7 y2 y m1 m3 m2
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n8:=h.pay.pole.1;have Q0:=h.pay.floor;have Q1:=h.pay.pos;have Q2:=h.q.he.1;have Q3:=h.q.he.2;have Q4:=h.q.hv.1;have Q5:=h.q.hv.2;have Q6:=h.q.hc;have Q7:=h.q.hL;have Q8:=h.q.hi;have J0:=h.q.ha;have J4:=h.cz;have J6:=h.b0;have J7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k1⟩|⟨m7,k1⟩|⟨m7,k1⟩
  ·have extra:=mainY m7
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one m7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k7 3 Q4 Q5 J0 J6 J7 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k7 4 Q4 Q5 J0 J6 J7 hg hw high.eq wax0
   ·obtain ⟨m0,u0,u5⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact FQ.g17 _k37 0 Q6 Q4 J6 J7 J4 Q1 n8 av hg ie la hw high.eq wax0 wax1 wax2 u5
   ·obtain ⟨m0,u0⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (57) with m1|m1
    ·rcases step53 k (69) with m2|m2
     ·exact _P fun z=>FQ.f8 _k7 5 Q4 Q5 J0 J6 J7 hg high.eq wax0 m2
     ·rcases step53 i (0) with m5|m5
      ·exact _P fun z=>FQ.f9 _k8 0 Q3 Q4 J0 J6 hg la high.eq wax0 m1 m5
      ·exact FQ.g17 _k37 1 Q6 Q7 Q5 J0 J6 J4 Q1 ut av hg ie high.eq wax0 wax1 u0 m2 m5
    ·rcases h.uCases with m2|⟨m2,m6,u1,u4,k9⟩
     ·rcases h.highCash64 high with ⟨m5,u3⟩|m5|⟨m5,u3,u9,k2⟩|⟨m5,u3,u9,k2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with m9|m9
       ·exact _P fun z=>FQ.f2 _k1 5 m2 m5 m9
       ·rcases step53 w (141) with u7|u7
        ·exact FQ.g16 _k22 20 Q6 Q7 Q2 Q8 J6 J4 Q1 ie m7 wax0 wax1 u0 m1 m2 m9 u7
        ·exact FQ.g16 _k22 21 Q6 Q7 Q4 J6 J7 J4 Q1 ie m7 wax0 wax1 u0 m1 m2 m9 u7
      ·exact FQ.g17 _k37 2 Q6 Q7 Q2 Q8 J6 J4 Q1 n8 ie high.eq m7 wax0 wax1 u0 m1 m2 m5
      ·exact FQ.g17 _k37 3 Q6 Q7 Q2 Q8 J6 J7 J4 Q1 n8 hg ie high.eq wax0 wax1 u0 m2 u3
      ·exact _P fun z=>FQ.f9 _k8 1 Q3 Q4 Q5 J6 J7 hg hw high.eq wax0 u9
     ·exact FQ.g17 _k37 4 Q6 Q7 Q2 Q8 J6 J7 J4 Q1 um uv hg high.eq wax0 wax1 u0 m6 u1
   ·obtain ⟨m0,u0,u5,u6⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g17 _k37 5 Q6 Q2 Q8 Q4 J6 J7 J4 Q1 n8 av hg la high.eq wax0 wax1 wax3 u6
   ·obtain ⟨m0,u0,u5⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (89) with m1|m1
    ·exact FQ.g17 _k37 6 Q6 Q7 Q4 J6 J7 J4 Q1 n8 un av hg ie high.eq wax0 wax2 u5 m1
    ·rcases h.uCases with m2|⟨m2,m6,u1,u4,k9⟩
     ·rcases h.vCases with m5|⟨m5,u3,u9,k2,p2,p1⟩
      ·rcases step53 a (0) with m9|m9
       ·exact FQ.g17 _k37 7 Q6 Q7 Q2 Q8 J6 J4 Q1 n8 high.eq m7 wax0 wax2 u5 m1 m2 m5 m9
       ·rcases step53 k (83) with u7|u7
        ·exact FQ.g17 _k37 8 Q6 Q7 Q4 J6 J7 J4 Q1 n8 hg ie high.eq wax2 u5 m1 m2 m9 u7
        ·exact FQ.g17 _k37 9 Q6 Q7 Q2 Q8 J6 J4 Q1 n8 hg high.eq wax0 wax2 u5 m2 m5 m9 u7
      ·exact FQ.g17 _k37 10 Q6 Q7 Q8 J6 J7 J4 Q1 n8 hg ie high.eq wax0 wax2 u5 m2 m5 u3
     ·exact FQ.g17 _k37 11 Q6 Q7 Q2 Q8 J6 J7 J4 Q1 um uv hg high.eq wax0 wax2 u5 m6 u1
   ·rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩|⟨m0,u0,u5,u6,k6⟩
    ·rcases h.cash67 with m1|⟨m1,m3⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
     ·obtain ⟨m2,m6,u1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (42) with m5|m5
      ·exact FQ.g17 _k37 12 Q6 Q3 Q4 J0 J6 J4 Q0 av lm high.w2 m7 wax0 wax1 wax2 m3 u1 m5
      ·rcases h.vCases with m9|⟨m9,k3,n0,n3,n6,n7⟩
       ·rcases h.uCases with u7|⟨u7,n1,p6,n4,n5⟩
        ·rcases splitGap53 h.modT (by decide) (42) with k0|k0
         ·rcases step53 p (146) with k5|k5
          ·rcases step53 a (1) with k4|k4
           ·exact _P fun z=>FQ.f10 _k9 0 Q2 Q8 un high.eq m7 wax0 m3 m5 k0 k5 k4
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with p4|p4
            ·exact _P fun z=>FQ.f2 _k1 3 ay k4 p4
            ·rcases step53 k (106) with p7|p7
             ·exact _P fun z=>FQ.f11 _k10 0 Q4 un ie lm high.eq high.w5 m7 wax0 m3 k0 k5 p7
             ·exact FQ.g17 _k37 13 Q6 Q2 Q8 J6 J4 high.eq m7 wax0 wax1 wax2 m3 u1 m9 u7 k0 k5 p7
          ·rcases step53 k (106) with k4|k4
           ·exact FQ.g17 _k37 14 Q6 Q4 J6 J4 ie high.eq high.w5 m7 wax0 wax1 wax2 m3 u1 m5 u7 k0 k4
           ·exact FQ.g17 _k37 15 Q6 Q2 Q8 J6 J4 high.eq m7 wax0 wax1 wax2 m3 u1 m5 m9 u7 k0 k4
         ·rcases step53 k (106) with k5|k5
          ·exact FQ.g17 _k37 16 Q6 Q4 J6 J4 Q0 ie high.eq high.w5 m7 wax0 wax1 wax2 m3 u1 m5 u7 k5
          ·rcases step53 T (174) with k4|k4
           ·rcases splitGap53 h.modT (by decide) (43) with p4|p4
            ·exact FQ.g17 _k37 17 Q6 Q2 Q8 J6 J4 high.eq m7 wax0 wax1 wax2 m3 u1 m5 m9 u7 k5 p4
            ·exact _P fun z=>FQ.f2 _k1 7 un k4 p4
           ·rcases splitGap53 h.modT (by decide) (43) with p4|p4
            ·exact _P fun z=>FQ.f2 _k1 8 u7 k4 p4
            ·exact FQ.g17 _k37 18 Q6 Q2 Q8 J6 J4 Q0 high.eq m7 wax0 wax1 wax2 u1 m5 m9 u7 k5 p4
        ·rcases splitGap53 h.q.hp (by decide) (43) with k0|k0
         ·rcases step53 T (180) with k5|k5
          ·rcases splitGap53 h.modT (by decide) (44) with k4|k4
           ·exact FQ.g17 _k37 19 Q6 J6 J4 um ie lm high.eq m7 wax0 wax1 wax2 m3 u1 m9 p6 k0 k4
           ·exact _P fun z=>FQ.f2 _k1 6 u7 k5 k4
          ·rcases step53 r (86) with k4|k4
           ·exact _P fun z=>FQ.f6 _k5 3 Q4 hg ie lm m5 p6 k4
           ·exact FQ.g17 _k37 20 Q6 Q8 J6 J4 Q0 um lm high.eq m7 wax0 wax1 wax2 u1 m9 k0 k5 k4
         ·exact FQ.g17 _k37 21 Q6 Q2 Q8 J6 J4 Q0 um high.eq high.w5 m7 wax0 wax1 wax2 m3 u1 m9 k0
       ·exact _P fun z=>FQ.f1 _k0 2 m0 n6
    ·obtain ⟨m1,m3,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (42) with m2|m2
     ·rcases step53 p (373) with m5|m5
      ·exact _P fun z=>FQ.f9 _k8 5 Q3 Q4 Q5 high.eq m7 wax0 u0 u6 m2 m5
      ·exact FQ.g17 _k37 22 Q6 J0 J6 J4 ut hg lm high.eq high.w2 wax0 wax1 wax2 m0 u5 u2 m2 m5
     ·rcases h.vCases with m5|⟨m5,u3,u9,k2,p2,p1⟩
      ·rcases step53 p (399) with m9|m9
       ·exact FQ.g17 _k37 23 Q6 J6 J4 ut ie high.eq m7 wax0 wax1 wax2 m0 u0 u6 u2 m2 m5 m9
       ·exact FQ.g17 _k37 24 Q6 Q2 Q8 J6 J4 ut high.eq m7 wax0 wax1 wax2 m0 u0 u2 m2 m5 m9
      ·exact FQ.g17 _k37 25 Q6 Q8 J6 J4 n8 ie high.eq m7 wax0 wax1 wax2 u6 u2 m2 m5 u3 p1
    ·obtain ⟨m1,m3,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with m2|⟨m2,m6,u1,u4,k9,p9⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with m5|m5
      ·exact _P fun z=>FQ.f6 _k5 0 Q3 J0 hg lm u0 m2 m5
      ·exact FQ.g17 _k37 26 Q6 Q8 J6 J4 ut lm high.eq m7 wax0 wax1 wax2 m0 u0 u6 u2 m2 m5
     ·exact _P fun z=>FQ.f6 _k5 1 Q3 Q8 high.w2 u5 m2 m6
    ·obtain ⟨m1,m3,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g17 _k37 27 Q6 Q2 Q4 J6 J4 ut ie lm high.eq m7 wax0 wax1 wax2 m0 u0 u6 u2
    ·obtain ⟨m1,m3,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g17 _k37 27 Q6 Q2 Q4 J6 J4 ut ie lm high.eq m7 wax0 wax1 wax2 m0 u0 u6 u2
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩|⟨m0,u0,u5,u6,k6⟩
     ·rcases h.cash67 with m1|⟨m1,m3⟩
      ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k37 28 Q6 Q7 Q2 Q8 J6 J4 Q0 av ie lm high.eq high.w2 m7 wax0 y7 m3 m6
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k37 29 Q6 Q7 Q2 Q8 Q4 J6 J4 ut high.eq high.w2 m7 wax0 y7 m0 u0 u6 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k37 30 Q6 Q7 Q8 J6 J4 ut ie lm high.eq high.w2 high.w5 m7 wax0 y7 m0 u6 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k38 0 Q6 Q7 Q2 Q4 J6 J4 ut ie lm high.eq m7 wax0 y7 m0 u0 u6 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k38 0 Q6 Q7 Q2 Q4 J6 J4 ut ie lm high.eq m7 wax0 y7 m0 u0 u6 m3
    ·rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6⟩|⟨m0,u0,u5,u6,k6⟩|⟨m0,u0,u5,u6,k6⟩
     ·rcases h.cash67 with m1|⟨m1,m3⟩
      ·exact _P fun z=>FQ.f1 _k0 2 m0 m1
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k38 1 Q6 Q7 Q2 Q8 J6 J4 Q0 av ie lm high.eq high.w2 m7 wax1 ge8 m3 m6
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k38 2 Q6 Q7 Q2 Q8 Q4 J6 J4 ut high.eq high.w2 m7 wax1 ge8 m0 u0 u6 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k38 3 Q6 Q7 Q8 J6 J4 ut ie lm high.eq high.w2 high.w5 m7 wax1 ge8 m0 u6 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k38 4 Q6 Q7 Q2 Q4 J6 J4 ut ie lm high.eq m7 wax1 ge8 m0 u0 u6 m3
     ·obtain ⟨m1,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k38 4 Q6 Q7 Q2 Q4 J6 J4 ut ie lm high.eq m7 wax1 ge8 m0 u0 u6 m3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 m7 with m0|⟨m0,u0⟩|m0
   ·exact FQ.g17 _k38 5 Q7 Q2 Q8 Q4 J6 J7 J4 Q1 n8 av la high.eq m7 k1 y y2 m0
   ·exact FQ.g17 _k38 6 Q2 Q8 Q4 J6 J7 J4 Q1 n8 av la high.eq m7 k1 y y2 m0 u0
   ·rcases h.mains60 high with ⟨m1,m3⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8⟩|⟨m1,m3,u2,u8,k8⟩|⟨m1,m3,u2,u8,k8⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact _P fun z=>FQ.f1 _k0 2 m1 m2
     ·exact FQ.g17 _k38 7 Q7 Q2 Q8 J6 J4 Q0 av ie lm high.eq high.w2 m7 k1 y y2 m0 m6
    ·exact FQ.g17 _k38 8 Q7 Q2 Q8 Q4 J6 J4 ut high.eq high.w2 m7 k1 y y2 m0 m1 m3 u8
    ·exact FQ.g17 _k38 9 Q7 Q8 J6 J4 ut ie lm high.eq high.w2 high.w5 m7 k1 y y2 m0 m1 u8
    ·exact FQ.g17 _k38 10 Q7 Q2 Q4 J6 J4 ut ie lm high.eq m7 k1 y y2 m0 m1 m3 u8
    ·exact FQ.g17 _k38 10 Q7 Q2 Q4 J6 J4 ut ie lm high.eq m7 k1 y y2 m0 m1 m3 u8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 m7 with m0|⟨m0,u0,u5⟩|m0
   ·exact FQ.g17 _k38 11 Q7 Q2 Q8 Q4 J6 J7 J4 Q1 n8 av la high.eq m7 k1 y y2 m0
   ·exact FQ.g17 _k38 12 Q2 Q8 J6 J7 J4 Q1 n8 un av lm high.w2 m7 k1 y y2 m0 u0
   ·exact FQ.g17 _k38 13 Q7 Q2 Q8 J6 J4 Q0 ut av ie lm high.eq high.w2 m7 k1 y y2 m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k38 14 Q7 Q2 Q8 Q4 J0 J6 J7 J4 Q1 n8 av high.eq high.w2 m7 k1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

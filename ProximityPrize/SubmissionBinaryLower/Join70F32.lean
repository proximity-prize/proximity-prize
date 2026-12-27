import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F545_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def Nc:=m 4 (a (s v3 v4) v7)
def Nd:=s (a (s v8 v9) (m 2 v10)) (m 2 v5)
def Ne:=s v0 v1
def Nf:=s v4 v6
def Ng:=m 5000000000 v9
def Nh:=s v4 v5
def Ni:=s v7 v5
def Nj:=m 5000000000 v10
def Nk:=a (a (a (a (a (a (a (a (m 430872275 Ne) (m 443132935 v1)) (m (-499999900) v2)) (m 215316931 v3)) (m 160710009 Nh)) (m (-277103578) v6)) (m (-215555093) Ni)) (m 2692026 Nd)) (m 55083846 v11)
def Nl:=a (a (a (a (a (a (a (a (m 83707998 Ne) (m 72780253 v1)) (m (-135474716) v2)) (m 39326998 v3)) (m 28410960 Nh)) (m (-9290281) v6)) (m (-38604974) Ni)) (m (-2887888) Nd)) (m 9472589 v11)
def Nm:=a (a (a (a (a (a (a (a (m 86774549 Ne) (m 38383218 v1)) (m (-47500848) v2)) (m 14066687 v3)) (m 24316731 Nh)) (m (-27838845) v6)) (m (-13772407) Ni)) (m (-5271987) Nd)) (m 1649294 v11)
def Nn:=a (a (a (a (a (a (a (a (m 69400428 Ne) (m 29696908 v1)) (m (-38972872) v2)) (m 7330552 v3)) (m 24161883 Nh)) (m (-11020369) v6)) (m (-10233386) Ni)) (m (-6120820) Nd)) (m 3328937 v11)
def No:=m 2 (a (s v3 v4) v7)
def Np:=a (a (a (a (a (a (a (a (m 34805262 Ne) (m 2399847 v1)) (m (-30426064) v2)) (m 7331990 v3)) (m 7881642 Nh)) (m (-15213032) v6)) (m (-4595526) Ni)) (m 2357837 Nd)) (m 1054845 v11)
def Nq:=a (a (m 150000450 Ne) (m 87223937 v1)) (m (-134840195) v2)
def Nr:=a (a (a (a (a (a (a (a (m 32402856 Ne) (m 16200099 v1)) (m (-25212982) v2)) (m 5595685 v3)) (m 7011406 Nh)) (m 6939190 v6)) (m (-2429754) Ni)) (m 1178919 Nd)) (m 2153049 v11)
def Ns:=a (a (m 31204381 Ne) (m 15602316 v1)) (m (-24569925) v2)
def Nt:=a (a (m 34911842 Ne) (m 2456046 v1)) (m (-30632811) v2)
def Nu:=a (a (a (a (a (a (a (m 275626986 Ne) (m 87813618 v1)) (m (-134840195) v2)) (m 33710274 v3)) (m 33710424 Nh)) (m (-67420097) v6)) (m (-5769009) Ni)) (m 19752046 v8)
def Nv:=a (a (a (a (a (a (a (a (m 1008817 Ne) (m 350 v1)) (m (-1793259) v2)) (m 484840 v3)) (m 412390 Nh)) (m 3466807 v6)) (m (-523727) Ni)) (m 370137 Nd)) (m 150826 v11)
def Nw:=a (a (s (m 2 v4) v7) z1) v6
def Nx:=s (a (m 3 v6) v2) (m 2 v0)
def Ny:=a (a (a (a (a (a (a (m 22557412 Ne) (m 6278831 v1)) (m (-25316356) v2)) (m 5656995 v3)) (m 7001783 Nh)) (m (-4221496) v6)) (m (-2346552) Ni)) (m 2155822 v8)
def Nz:=s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 35 v6)) (k 25)) (m 21 v0)
def NA:=a (a (a (a (a (a (a (m 10000450 Ne) (m 350 v1)) (m (-9438278) v2)) (m 3809261 v3)) (m 3991601 Nh)) (m (-7800262) v6)) (m (-1722341) Ni)) (m 1071348 v8)
def NB:=m (-6) (k 64)
def NC:=m 2 (k 32)
def ND:=m 2 (k 64)
def NE:=a (a (a (a (a Nq (m 33166565 v3)) (m 34254132 Nh)) (m (-67420097) v6)) (m (-21748423) Ni)) (m 150000050 v8)
def NF:=a z0 z1
def NG:=a (a (a (a (a Nq (m 33166563 v3)) (m 34254135 Nh)) (m (-67420097) v6)) (m (-21748435) Ni)) (m 3262315 v8)
def NH:=a (a (a (a (a Nt (m 7186716 v3)) (m 8130290 Nh)) (m (-15316406) v6)) (m (-3117082) Ni)) (m 2145535 v8)
def NI:=a (a (a (a (a Nt (m 6982769 v3)) (m 8334237 Nh)) (m (-5032273) v6)) (m (-2950296) Ni)) (m 2585462 v8)
def NJ:=a (a (a (a (a Ns (m 6043689 v3)) (m 6241874 Nh)) (m (-12284962) v6)) (m (-3962981) Ni)) (m 594662 v8)
def NK:=a (a (a (a (a Ns (m 6043698 v3)) (m 6241864 Nh)) (m (-12284962) v6)) (m (-3963022) Ni)) (m 594707 v8)
def NL:=m 3 (k 64)
def NM:=s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1
def NN:=m 2 v10
def NO:=m 2 (a (k 43) z1)
def NP:=m 4 (a (s v4 v7) v5)
def NQ:=m (-2) (k 64)
def NR:=m (-6) (k 32)
def NS:=s v8 v9
def NT:=m 7 (k 64)
def NU:=a (k 2) z1
def NV:=m 3 (k 32)
def NW:=m (-4) (k 32)
def NX:=n (k 32)
def NY:=n (k 64)
def NZ:=m 4 (a (s v3 v5) v4)
def U0:=m 6 (k 64)
def U1:=m 4 (k 64)
def U2:=m 2 v12
def U3:=a v2 (m 3 v5)
def U4:=m 5 (k 32)
def U5:=m 4 (k 32)
def U6:=s v1 v2
def U7:=s v3 v4
def U8:=a (s v4 v8) v5
def U9:=m 4 v12
def Ua:=m 4 v10
def Ub:=m (-12) (k 32)
def Uc:=m 2 v15
def Ud:=a (s (m 2 v4) v7) v6
def Ue:=a (m 2 v6) v1
def Uf:=m 2 (a v4 v0)
def Ug:=m (-4) (k 64)
def Uh:=a z1 z1
def Ui:=a v3 v0
def Uj:=m 50 v6
def Uk:=m 2 v16
def Bt:=L NC v0
def Bu:=E v0 (k 32)
def xS:=L (k 2) v0
def tp:=E v0 z1
def J9:=L ND v0
def JK:=E v0 (k 64)
def yu:=L v0 z0
def yL:=L (a (m 4 z0) (k 4)) v0
def cf:=L v0 z1
def hn:=L v0 (a z1 Ne)
def Bv:=L Uh v0
def zj:=L Ne (m 2 z0)
def BK:=L (k 2) v1
def BV:=L (s v1 v0) (m 2 z0)
def zm:=L Ne v0
def zo:=L (m 2 NF) Ne
def xP:=L Ne (m 2 z1)
def De:=L (a (k 3) z1) v0
def Dn:=L (a (k 5) z1) v0
def Dv:=L Ne (m 2 (k 2))
def DB:=L (a (m 4 z1) (k 4)) v0
def DH:=L Ne (m 2 (k 3))
def DJ:=L (a (m 4 (k 2)) (k 4)) v0
def DT:=L Ne (m 2 (k 5))
def I0:=L NC (m 4 (a Ne v2))
def I9:=L (m 4 (a Ne v2)) (k 32)
def e:=L z0 v0
def Ip:=L (k 2) (s (a (m 3 v1) v2) (m 2 v0))
def z:=L v2 z0
def xW:=L v1 z0
def IH:=L v1 v2
def jM:=L v3 z0
def IT:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def IU:=L NF v1
def IW:=L (k 4) (s (m 2 v1) v2)
def IY:=L (m 2 (a (s v1 v3) v2)) (m 128 z0)
def J1:=L (a (n z1) z1) v2
def J2:=L (s v3 v0) (m 2 z0)
def J3:=L (k 32) v0
def J6:=E v1 (s (a (m 2 v0) v2) v3)
def Ja:=E (m 4 (a (s v4 v3) v1)) U4
def Jc:=L (k 2) v2
def Jd:=L (a (k 20) z1) v4
def Je:=L v3 (k 23)
def tx:=L (k 64) v1
def Aa:=E v2 (s (a (m 2 v1) v0) v3)
def Jq:=L z0 (s (a (s (m 2 v3) v2) v4) v0)
def Jr:=L (m 2 (a (k 20) z1)) U7
def Jw:=L v3 (k 42)
def JF:=L NT (m 4 (a (s v4 v3) v2))
def JL:=L v4 (k 69)
def JM:=L v2 (k 85)
def tE:=E v1 (s (a (m 2 v2) v3) v4)
def tG:=E v2 (k 64)
def Ah:=L (s (a (a (s (m 2 v4) v1) z1) v0) v3) z0
def yi:=L (a (k 43) z1) v4
def yj:=L v3 (k 2)
def JV:=E (m 4 (a Ne v2)) NX
def JX:=L v3 (a v0 v2)
def tK:=E v3 z1
def JY:=E v4 z0
def M0:=L (s v1 v4) (m 2 (k 4))
def As:=L (a v0 v1) z1
def Ax:=L v2 Ui
def qj:=E v1 z1
def M3:=L v4 (k 2)
def AD:=L (m 128 NF) (m 2 (a (s v4 v3) v2))
def Ma:=L v4 (k 3)
def tX:=E v2 (k 128)
def Me:=L NO (s v4 v0)
def AJ:=L v3 (m 4 z1)
def Mj:=E (a U6 v3) z0
def Mk:=L (a (s v4 (m 2 v3)) z1) v1
def Ml:=L (a v2 (m 2 v3)) (m 2 v4)
def Mm:=L (s v2 v0) (m 2 z0)
def w4:=L (a (a v1 v2) v0) z1
def w6:=L z0 (a (a v3 v4) v2)
def MB:=L NZ NX
def AU:=L (s v5 v1) (m 2 (k 3))
def MO:=L (s (s (m 2 v1) v2) (m 6 v3)) (m 4 v4)
def MR:=L v5 v2
def MS:=L Ui v5
def MT:=E v4 (s v2 v1)
def MU:=L v1 z1
def MV:=L v4 (n z1)
def MX:=L (k 32) v1
def yX:=E v2 (s (a (m 2 v1) v3) v4)
def N1:=E (m 4 (a (s v5 v4) v2)) U4
def N7:=L (s v4 v0) (m 2 (k 11))
def z2:=L (k 4) (s (m 2 v5) v2)
def U:=L z0 v1
def Bo:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def Bp:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def Bq:=E v4 z1
def iB:=E v5 z1
def Na:=L U6 v1
def qr:=L (k 64) v3
def Br:=E v4 (s (a (m 2 v3) v1) v5)
def Bs:=L (s (a (a (s (m 2 v5) v4) z1) v0) v1) z0
def Nb:=L (m 2 NF) U6
def Bw:=L v4 (k 86)
def xL:=L (a v0 v1) v2
def zh:=L v3 (s (a (m 2 v4) v0) (m 4 v1))
def zi:=L (s (a (a (s (m 2 v4) v3) z1) v2) v5) z0
def Bx:=L NZ NY
def By:=L (s v5 v1) (m 2 (k 7))
def Bz:=E (m 4 (a (s v5 v4) v2)) (m 5 (k 64))
def BA:=L (s v4 v0) (m 2 (k 22))
def jK:=L (a v2 v1) z1
def dU:=L z0 v3
def xM:=L (k 64) v4
def BB:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def BC:=L (s v5 v0) (m 2 (k 20))
def BD:=L NZ NQ
def BE:=L (s v5 v1) (m 2 (k 15))
def BF:=L U6 (a (m 2 v3) (m 2 v4))
def BG:=L (a (a v5 v4) v0) z1
def BH:=L (m 2 (a (k 33) z1)) U6
def BI:=L (s v3 v5) (m 2 (k 16))
def BJ:=E v2 (s (a (m 2 v3) v0) v4)
def BL:=E v3 (k 64)
def BM:=L (s (a (a (s (m 2 v4) v2) z1) v5) v0) z0
def BN:=L NF v5
def BO:=L (m 2 (a (k 21) z1)) Nh
def BP:=E NZ NX
def BQ:=E v3 Nh
def BR:=L (k 4) (s (m 2 v3) v5)
def BS:=L (m 2 NF) (s v4 v2)
def BT:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def BU:=E v5 (m 3 (k 128))
def BW:=L (s v4 v0) (m 2 (k 127))
def td:=L (k 128) v1
def BX:=L (m 2 (a (s v5 v4) v2)) (m 128 (k 2))
def BY:=L (s v4 v0) (m 2 (k 51))
def zk:=L (k 128) v2
def BZ:=G (m 2 (s (m 3 v3) (m 2 v2))) (a (m 3 (s v1 v4)) v0)
def xN:=L (k 2) (s (a (m 3 v0) v5) (m 2 v4))
def bh:=L v5 z0
def D0:=L (s v3 v0) (m 2 (k 42))
def zl:=G (m 2 (s (m 3 v2) (m 2 v1))) (a (m 3 U7) v0)
def zn:=L (a (k 3) z1) v3
def D1:=L v2 (k 87)
def D2:=L (a (m 4 z0) (k 4)) v3
def D3:=L (s v2 v0) (m 2 (k 43))
def dm:=L (a v1 v0) z1
def t:=L z0 v2
def D4:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def D5:=E v6 (s (a (m 2 v3) v2) v4)
def D6:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def D7:=L v4 (k 42)
def xO:=L (a v1 v2) z1
def zp:=E v4 (s (a (m 2 v3) v5) v6)
def zq:=L v4 (s Ue (m 4 v2))
def zr:=L (s v6 v0) (m 2 (k 21))
def b3:=E v2 z1
def gf:=L (a v1 v0) v2
def te:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def oW:=E v6 (s (a (m 2 v4) v5) v3)
def zs:=L v5 (m 4 z0)
def zt:=L (s (a (a (s (m 2 v3) v6) z1) v2) v5) z0
def zu:=L (k 64) v2
def D8:=L (a v3 v1) v0
def D9:=G (m 2 (s (m 3 v4) (m 2 v2))) (a (m 3 (s v5 v3)) v0)
def Da:=L (s (a (a (s (m 2 v4) v6) z1) v0) v5) z0
def xQ:=L v6 (k 86)
def Db:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v2)) v0)
def tf:=E v4 (k 64)
def Dc:=L (a (k 86) z1) v6
def Dd:=L (s v3 v0) (m 2 (k 21))
def zv:=L (s v2 v3) v2
def Df:=L (a v1 v0) v5
def Dg:=G (m 2 (s (m 3 v6) (m 2 v4))) (a (m 3 (s v2 v1)) v5)
def Dh:=L (m 2 Uh) (s v2 v3)
def Di:=L v6 (k 44)
def Dj:=L (m 5 v3) (a (a (s (a (m 4 v4) (m 4 v5)) (m 2 v2)) (m 5 v1)) (k 2))
def Dk:=L NT (m 4 (a (s v6 v5) v3))
def Dl:=L (m 2 (a (k 22) z1)) (s v5 v2)
def zw:=L v6 (k 69)
def zx:=L (a v1 v0) v3
def Dm:=G (m 2 (s (m 3 v4) (m 2 v2))) (a (m 3 (s v5 v1)) v3)
def Do:=E v6 (s (a (m 2 v2) v5) v4)
def zy:=L (s (a (a (s (m 2 v4) v6) z1) v3) v5) z0
def Dp:=L v4 (k 43)
def xR:=L v1 (a z1 U6)
def Dq:=E (m 4 (a (s v6 v5) v4)) NT
def zz:=L U6 (m 2 z1)
def Dr:=L (a (k 69) z1) v6
def Ds:=E v4 (s (a (m 2 v2) v5) v6)
def Dt:=L (m 5 v4) (a (a (s (a (m 4 v2) (m 4 v6)) (m 2 v3)) (m 5 v1)) (k 2))
def Du:=L (a (m 4 z1) (k 4)) v5
def Dw:=L v6 (k 89)
def oX:=E v3 (s (a (m 2 v4) v5) v6)
def Dx:=L v3 (s Ue (m 4 v2))
def Dy:=E v4 (m 3 (k 128))
def Dz:=L (s v6 v0) (m 2 (k 128))
def zA:=L (k 2) (s (a (m 3 v5) v6) (m 2 v0))
def zB:=L (s (a (a (s (m 2 v4) v1) z1) v5) v3) (s (a (m 3 v5) v6) (m 2 v0))
def oY:=L v6 z0
def zC:=L v3 z1
def DA:=L (m 2 (a (k 42) z1)) Nh
def DC:=L NO Nh
def gg:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def tg:=L (k 32) v6
def th:=L (a v7 z1) v5
def oZ:=E v5 (s (a (m 2 v6) v2) v7)
def DD:=E NP (m 0 (k 32))
def DE:=E NP (m 1 (k 32))
def xT:=L (k 64) v6
def DF:=E NP (m 0 (k 64))
def DG:=E NP (m 1 (k 64))
def ti:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 U7) v0)
def tj:=E v5 (s (a (m 2 v2) v3) v1)
def zD:=E (m 4 (a (s v6 v1) v5)) U0
def tk:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def cF:=L v7 z0
def zE:=L v6 (k 53)
def zF:=L Ui v4
def zG:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def zH:=E v7 (s Ue v5)
def DI:=L (s (a (a (s (m 2 v5) v7) z1) v4) v1) z0
def DK:=L U6 (m 2 z0)
def DL:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def zI:=L (k 64) v5
def DM:=E v3 (s v6 v4)
def DN:=L v7 NL
def DO:=L (s (m 4 v5) (m 2 (a v6 v1))) v7
def DP:=L v3 (k 9)
def DQ:=E NP (m 5 (k 64))
def DR:=L v7 (k 44)
def DS:=E (m 4 (a (s v7 v3) v6)) U0
def DU:=L v7 (k 52)
def zJ:=L (a v6 z1) v5
def zK:=E v5 (s (a (m 2 v7) v2) v6)
def zL:=L (m 2 (a Nf v5)) (m 64 (k 2))
def DV:=E v7 NL
def DW:=L U1 v7
def zM:=L (a v2 v0) v3
def DX:=G (m 2 (s (m 3 v4) (m 2 v1))) (a (m 3 (s v5 v2)) v3)
def DY:=E v6 (s (a (m 2 v1) v5) v4)
def DZ:=L (m 5 v6) (a (a (a (m 4 v1) (m 4 v4)) (m 7 v2)) (m 2 v7))
def I1:=L NT (m 4 (a (s v6 v1) v5))
def I2:=E v6 (k 64)
def tl:=L (a (k 86) z1) v7
def jL:=L v4 z0
def I3:=L U7 v3
def I4:=E v6 (s (a (m 2 v5) v3) v7)
def I5:=L (m 5 v6) (a (a (s (a (m 4 v5) (m 4 v7)) (m 2 v0)) (m 5 v2)) (k 2))
def I6:=L (s v7 v0) (m 2 (k 22))
def I7:=L (m 2 NU) U7
def I8:=L NT (m 4 (a (s v7 v3) v6))
def Ia:=L v7 (k 69)
def Ib:=L (m 128 NU) (m 2 (a (s v6 v1) v5))
def Ic:=L v6 (k 106)
def Id:=E v4 (s (a (m 2 v1) v5) v6)
def Ie:=L (m 5 v4) (a (a (a (m 4 v1) (m 4 v6)) (m 7 v2)) (m 2 v7))
def If:=L NO (s v6 v3)
def Ig:=L (a (k 5) z1) v5
def Ih:=L v6 (k 88)
def Ii:=L (m 128 NU) (m 2 (a U7 v5))
def Ij:=E v6 (k 128)
def Ik:=L NO (s v4 v2)
def Il:=L (m 5 v5) (a (a (a (m 4 v6) (m 4 v4)) (m 7 v1)) (m 2 v7))
def xU:=L v3 (k 107)
def bk:=L z0 v4
def zN:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def Im:=L (k 32) v7
def zO:=E v6 (s (a (m 2 v7) v3) v8)
def In:=E (m 4 (a (s v5 v8) v6)) U4
def Io:=L (s v8 v0) (m 2 (k 10))
def zP:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def zQ:=L Ui v7
def zR:=E v5 (s Ue v8)
def zS:=E (m 4 U8) U4
def Iq:=L v8 (k 22)
def Ir:=L (m 2 (a (k 10) z1)) (s v8 v7)
def Is:=L (a (s (m 4 v1) (m 3 v3)) v2) (s (m 2 v4) v5)
def It:=E v5 (s (a (m 2 v6) v7) v8)
def Iu:=L (s v8 v0) (m 2 (k 11))
def Iv:=L (s (a (a (s (m 2 v8) v5) z1) v0) v7) (s (a (m 3 v0) v1) (m 2 v3))
def xV:=L (k 128) v6
def zT:=L v6 v7
def zU:=L (a v8 z1) v5
def zV:=E v5 (s (a (m 2 v7) v2) v8)
def Iw:=E (m 4 U8) (m 0 v6)
def Ix:=E (m 4 U8) (m 1 v6)
def Iy:=L (k 128) v7
def Iz:=L (m 2 (a (s v5 v8) v6)) (m 128 (k 2))
def IA:=L (s v8 v0) (m 2 (k 50))
def IB:=L (m 2 U8) (m 128 (k 2))
def IC:=L v8 (k 102)
def ID:=L (m 2 (a (k 50) z1)) (s v8 v7)
def tm:=L (m 128 NU) (m 2 (a (s v7 v6) v3))
def tn:=E v4 (k 128)
def xX:=L v8 z0
def xY:=L (m 5 v3) (a (a (a (m 4 v4) (m 4 v6)) (m 7 v1)) (m 2 v8))
def xZ:=L NO (s v6 v2)
def y0:=L v5 (k 5)
def IE:=L v7 (k 107)
def IF:=L (a v2 v1) v0
def IG:=L (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 35 v0)) (k 25)) (m 21 v2)) v8
def II:=L v8 (k 810)
def IJ:=L (a (k 89) z1) v6
def IK:=L v5 (m 4 (k 2))
def IL:=L (a v5 v1) v0
def IM:=E v6 (s (a (m 2 v4) v2) v7)
def IN:=E (m 4 (a (s v8 v7) v6)) U0
def IO:=L (s (s (a (m 5 (a (a (s (m 8 v8) (m 4 v6)) v2) v0)) (m 35 v0)) (k 25)) (m 21 v5)) v9
def IP:=L (m 2 NF) (s v2 v3)
def IQ:=L v9 (k 391)
def zW:=L (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v2)) (m 35 v2)) (k 25)) (m 21 v1)) v9
def IR:=L v9 (k 821)
def IS:=L v9 (k 827)
def h2:=T (a Nv Nj) z0
def c:=L z0 v11
def r:=L z0 v6
def w:=L (a v0 v2) z1
def b:=L v1 v0
def f:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bX:=L U3 v8
def D:=L z0 NS
def b8:=L v8 (a z1 NS)
def bq:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def ba:=E (a U7 v7) z0
def dV:=L (k 2) v10
def q:=L z0 v10
def j:=L (m 2 v5) v10
def ie:=L v3 (n z1)
def dF:=L (a (n z1) z1) v3
def ig:=L v3 (s v8 (m 2 v7))
def eJ:=L NF v4
def cm:=E v8 z1
def eK:=L (k 2) v4
def zX:=L (a (s v8 (m 2 v7)) z1) v3
def zY:=L (a v4 (m 2 v7)) (m 2 v8)
def d:=L z0 v5
def b5:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def tq:=L (s (m 2 v7) (m 2 v0)) v8
def d5:=L v7 (a v4 v0)
def IV:=L (k 64) No
def bS:=L z0 (a (a v3 v7) v0)
def IX:=L No NY
def zZ:=T (a Nl Nj) z0
def eL:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def bb:=L NS (a (m 2 v4) (m 2 v0))
def bG:=L (m 2 v2) Ui
def ed:=E v6 z0
def cn:=L NS (m 2 z0)
def h3:=T (a Nk Nj) z0
def b6:=L (a (a v6 v0) v2) z1
def eM:=L NF v7
def q0:=L Nf (m 2 z0)
def l:=L v6 z1
def dG:=L (m 2 NF) Nf
def h4:=L NS (m 2 z1)
def ih:=L (m 2 Uh) NS
def IZ:=L (k 128) No
def J0:=L No (n (k 128))
def d6:=T (a (a (a (a NA Ng) (m 20 v10)) (m 243760 v11)) (m 59517 v12)) z0
def h:=L z0 v8
def bv:=L v6 v4
def A:=L z0 v12
def dW:=L (k 2) v9
def W:=L z0 v9
def g:=L (m 2 v5) v9
def jN:=L NF v6
def bT:=L NX v11
def A0:=L (k 32) Nc
def tr:=L (m (-9) Nc) v12
def jO:=L v5 Ui
def d0:=L (m 11 Nc) v12
def A1:=L Nc (m 32 (n (k 2)))
def ft:=L (m 2 (a (k 3) z1)) Nf
def jP:=L (m 32 (a (n (k 2)) z1)) Nc
def A2:=L v4 (k 8)
def y1:=L (a (k 8) z1) v4
def gh:=L Nc NX
def dX:=T (a (a (a (a NH Ng) (m 20 v10)) (m 478639 v11)) (m 119194 v12)) z0
def q1:=L (k 4) (s (m 2 v3) v7)
def q2:=L z0 v7
def q3:=L v2 (a v3 v7)
def gi:=T (a (a (a (a NI Ng) (m 20 v10)) (m 336105 v11)) (m 143634 v12)) z0
def ii:=L NY v11
def y2:=L (k 64) Nc
def J4:=L Nc (m 64 (n (k 2)))
def y3:=L (m 2 (a (k 7) z1)) Nf
def J5:=L (m 64 (a (n (k 2)) z1)) Nc
def y:=L (a v2 v5) z1
def eN:=L Nc NY
def jQ:=L v7 (n z1)
def ci:=T (a (a (a Nv Uj) Nj) (m 50 v12)) z0
def b0:=L (k 64) v12
def i:=L (a v0 v2) v6
def M:=L NS v8
def bQ:=L (s v12 (k 64)) v11
def bJ:=L (a v6 v1) (a (a NM v8) v0)
def x:=E v7 (s (a U2 v8) v4)
def y4:=L No (m 64 (k 2))
def J7:=L Nf (m 2 (k 25))
def A3:=L (m 2 (a (k 25) z1)) Nf
def J8:=L v3 (k 38)
def b7:=E v12 (k 64)
def Jb:=L (a (k 38) z1) v3
def dH:=L (a v4 z1) v7
def fu:=E v12 ND
def cV:=E v11 v12
def bl:=G (m 2 (s (m 3 v4) U2)) (a (m 3 (s v8 v0)) v6)
def d7:=L (m 64 NU) No
def I:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ts:=L Nf (m 2 (k 21))
def gj:=L (m 2 (a (k 21) z1)) Nf
def y5:=L v8 z1
def ee:=L z0 (s Ud v8)
def ef:=L (m 2 NF) NS
def y6:=L (s Nw v8) Nx
def eg:=L (m 5 v7) (a (a (a U9 (m 4 v4)) (m 7 v0)) NN)
def dx:=L (k 2) Nx
def tt:=L (s Nw v8) z0
def y7:=L v3 (k 53)
def A4:=L v4 (k 44)
def ij:=L (a (k 53) z1) v3
def jR:=L (a (k 44) z1) v4
def tu:=L v8 (m 4 z0)
def bA:=L (m 5 v7) (a (a (s (a U9 (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def q4:=L (a (m 4 z0) (k 4)) v8
def dY:=E v12 NL
def cW:=L U2 (m 3 v11)
def ik:=L U1 v11
def tv:=T (a (a (a (a Ny Ng) (m 20 v10)) (m 309362 v11)) (m 119765 v12)) z0
def d8:=T (a (a (a (a Nu Ng) (m 9480978 v10)) (m 2106880 v11)) (m 1580160 v12)) z0
def bg:=L (k 32) v10
def tw:=L NR v12
def il:=E Nc (k 32)
def eO:=L NW v12
def A5:=L NC Nc
def eP:=E Nc NX
def eQ:=L (n v0) v3
def y8:=L NF v3
def Jf:=L (m 2 (a (k 4) z1)) Nf
def Jg:=L Nc (m (-2) (k 32))
def Jh:=L (a NR (m 0 Nc)) v12
def bt:=T (a (a (a Nl Uj) Nj) (m 50 v12)) z0
def cj:=L (k 128) v12
def A6:=L NF v0
def jS:=L v8 (a (a (m 2 v4) v0) z1)
def A7:=L z1 v4
def Ji:=L Uh v3
def ty:=L NU v3
def y9:=L No (m 128 z0)
def A8:=L (m 128 NF) No
def A9:=L Nf (m 2 z1)
def Jj:=L (m 2 Uh) Nf
def Jk:=L v3 (k 4)
def Jl:=L (a (k 4) z1) v3
def Jm:=L Nf (m 2 (k 2))
def Jn:=L (m 2 NU) Nf
def gk:=L (s v12 (k 128)) v11
def jT:=L No (m 128 (k 2))
def Jo:=L (m 2 (a (k 50) z1)) Nf
def Jp:=L v3 (k 76)
def Ab:=L (a (k 76) z1) v3
def bM:=L (m 128 NU) No
def bD:=E v12 (k 128)
def gl:=L Nx (s Nw v8)
def ya:=L Nf (m 2 (k 43))
def yb:=L NO Nf
def q5:=L (a (k 89) z1) v4
def h5:=L Nx z1
def Ac:=L v8 (m 4 (k 2))
def Ad:=L (a (m 4 (k 2)) (k 4)) v8
def q6:=L (a (k 107) z1) v3
def yc:=E v12 (m 2 (k 128))
def yd:=E v12 (m 3 (k 128))
def Js:=L (m 2 (a (k 127) z1)) Nf
def ye:=L (m 4 (k 128)) v11
def Ae:=L (m 2 (a (k 51) z1)) Nf
def Jt:=L (m 2 (a (k 128) z1)) Nf
def bR:=T (a (a (a Nk (m 340104832 v6)) Nj) (m 50 v12)) z0
def q7:=L (a v6 v5) (a v4 v0)
def Ju:=L (a (k 102) z1) v4
def Jv:=L Nf (m 2 (k 51))
def Jx:=L Nf (m 2 (k 42))
def Jy:=L (m 2 (a (k 42) z1)) Nf
def yf:=L (k 2) v8
def Jz:=L (a (k 87) z1) v4
def JA:=L (a (m 4 z1) (k 4)) v8
def JB:=L v3 (k 106)
def tz:=L (a (k 106) z1) v3
def JC:=L (a (k 88) z1) v4
def JD:=L Nf (m 2 (k 44))
def JE:=L (m 2 (a (k 44) z1)) Nf
def JG:=L v8 (k 5)
def JH:=L (m 2 (a (k 5) z1)) NS
def JI:=L (m 2 (a (k 3) z1)) NS
def q8:=L (a (s v13 (m 2 v7)) z1) v3
def q9:=L (a v4 (m 2 v7)) (m 2 v13)
def jU:=L v3 (s v13 (m 2 v7))
def JJ:=L v13 z1
def bK:=T (a (a (a (a (a (a NA (m 10200682 v6)) Ng) (m (-2760486) v10)) (m 20 v11)) (m 243760 v12)) (m 59517 v13)) z0
def bm:=L NX v12
def cG:=L (s v10 (k 32)) v8
def jV:=L (s (m 11 Nc) (m 15 (k 32))) v13
def tA:=L (s (a NN v4) v0) (a (m 2 v3) (m 2 v7))
def fv:=L v10 v4
def tB:=L (a (k 32) v6) v4
def jW:=L z0 Nc
def tC:=L (m (-15) (k 32)) v13
def B:=E v3 (s v4 v7)
def bU:=E v10 (k 32)
def cX:=L NC v12
def im:=L (m 6 (k 32)) v13
def Af:=L (a (k 10) z1) v7
def bV:=L (m 2 v2) v4
def io:=L U5 v12
def tD:=L (m 30 (k 32)) v13
def cv:=E Nc U4
def eh:=L (m (-3) (k 32)) v13
def JN:=L (a (k 20) z1) v3
def JO:=L (a (k 23) z1) v4
def Ag:=E v13 z1
def JP:=L U3 v13
def bB:=T (a (a (a (a (a (a NH (m 10779273 v6)) Ng) (m (-5490316) v10)) (m 20 v11)) (m 478639 v12)) (m 119194 v13)) z0
def yg:=L Nf (m 2 (k 7))
def bd:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def tF:=L Uh v7
def jX:=L (m 2 (a (k 11) z1)) Nf
def bE:=T (a (a (a (a (a (a NI Uj) Ng) (m (-5653392) v10)) (m 20 v11)) (m 336105 v12)) (m 143634 v13)) z0
def co:=L NY v12
def dI:=L (s v10 (k 64)) v8
def cd:=L (k 64) v10
def jY:=L (s (m 11 Nc) (m 15 (k 64))) v13
def ip:=L (a (k 64) v6) v4
def tH:=L (m (-15) (k 64)) v13
def cp:=E v10 (k 64)
def cY:=L ND v12
def iq:=L U0 v13
def jZ:=L (m 2 (a (k 15) z1)) Nf
def ir:=L U1 v12
def qa:=L (m 30 (k 64)) v13
def dZ:=E Nc (m 5 (k 64))
def qb:=L (m (-3) (k 64)) v13
def it:=L (m 2 (a (k 22) z1)) Nf
def h6:=T (a (a (a (a (a NJ Ng) (m 681746 v10)) (m 123867 v11)) (m 247734 v12)) (m 297179 v13)) z0
def o:=L z0 v13
def h7:=T (a (a (a (a (a NK Ng) (m 742901 v10)) (m 123862 v11)) (m 247752 v12)) (m 297170 v13)) z0
def h8:=T (a (a (a (a (a NG Ng) (m 3742280 v10)) (m 679639 v11)) (m 1359277 v12)) (m 1631133 v13)) z0
def h9:=T (a (a (a (a (a NE Ng) (m 387933 v10)) (m 679645 v11)) (m 1359275 v12)) (m 1631132 v13)) z0
def yh:=L Nz v13
def JQ:=L v13 (k 403)
def bC:=T (a (a (a (a (a (a Ny Uj) Ng) (m (-4830350) v10)) (m 20 v11)) (m 309362 v12)) (m 119765 v13)) z0
def JR:=L v3 (k 12)
def JS:=L (a (k 12) z1) v3
def ck:=L (m 5 v7) (a (a (s (a Ua (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def fw:=L NT Nc
def Ai:=L (m (-9) (k 64)) v13
def qc:=L (m 8 (k 64)) Nc
def bF:=T (a (a (a (a (a (a Nu (m 23182935 v6)) Ng) (m (-32129864) v10)) (m 9480978 v11)) (m 2106880 v12)) (m 1580160 v13)) z0
def Aj:=L (a NR (m 0 Nc)) v13
def dn:=L (s NN v0) v4
def dy:=L NR v13
def l0:=E Nc NC
def eR:=L v7 v4
def yk:=L NV Nc
def yl:=L (m 7 (k 32)) v13
def ym:=L (m 15 (k 32)) v13
def eS:=L (m (-2) (k 32)) v13
def qd:=L (m 7 (k 32)) Nc
def tI:=L (m 8 (k 32)) Nc
def Ak:=L v13 (k 810)
def JT:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v8)) (m 20 Nx)) (m 2 v13)
def JU:=L v8 (k 3)
def JW:=L v13 (k 373)
def yn:=L v13 (a z1 (s v13 v14))
def yo:=L (s v13 v14) (m 2 z0)
def bu:=L U3 v14
def ha:=L (a v14 NN) (a v3 (m 2 v7))
def N:=L z0 v14
def yp:=L v14 (k 32)
def tJ:=L (m (-10) (k 32)) v13
def cl:=L (s Ua Uf) v14
def yq:=L v14 NC
def yr:=L v14 NV
def Al:=L v7 (k 10)
def gm:=L (s v14 (k 32)) v12
def l1:=L NC v10
def fx:=L (a NR (m 5 v14)) v13
def cH:=E v8 v10
def e0:=E v10 NV
def cI:=L NN (m 3 v8)
def ys:=L v14 (s Ua (k 32))
def dp:=L Ua v12
def dq:=L Ua v14
def l2:=L U5 v8
def ce:=L (a v6 v1) (a (a NM v14) v0)
def b2:=E v7 (s (a NN v14) v4)
def qe:=L (m 0 (k 32)) v13
def iu:=E Nc NV
def Am:=L (m (-13) (k 32)) v13
def qf:=E Nc U5
def iv:=L (a (k 22) z1) v4
def yt:=L v14 z1
def qg:=L Nf (m 2 (k 11))
def l3:=E v14 z1
def JZ:=L (s Nw v14) Nx
def cw:=G (m 2 (s (m 3 v4) NN)) (a (m 3 (s v14 v0)) v6)
def eT:=E Nc (m 6 (k 32))
def yv:=L Ub v13
def An:=L (m (-9) (k 32)) v13
def yw:=E v10 NC
def yx:=L U5 v10
def yy:=L v4 (k 22)
def M1:=L (k 2) v14
def tL:=T (a (a (a (a Nr Nj) (m 20 v12)) (m 322372 v13)) (m 119611 v14)) z0
def cA:=L NY v13
def M2:=L (m (-9) Nc) v14
def Ao:=L (m 11 Nc) v14
def Ap:=L v14 (k 64)
def tM:=L (m (-10) (k 64)) v13
def Aq:=L v14 ND
def l4:=L NQ v13
def Ar:=L v14 NL
def yz:=L Nf (m 2 (k 15))
def At:=L (a (k 9) z1) v3
def Au:=L (s v14 (k 64)) v12
def l5:=L ND v10
def eU:=L (a NB (m 5 v14)) v13
def Av:=L v14 (s Ua (k 64))
def iw:=E v10 NL
def tN:=L U1 v8
def gn:=E Nc ND
def Aw:=L (m 0 (k 64)) v13
def ix:=E Nc NL
def Ay:=L (m (-13) (k 64)) v13
def qh:=E Nc U1
def bW:=E Nc U0
def eV:=L (m (-12) (k 64)) v13
def Az:=L z0 (s Ud v14)
def AA:=L Nx (s Nw v14)
def qi:=L (a (k 42) z1) v4
def AB:=E v10 ND
def l6:=L NB v13
def AC:=L U1 v10
def ca:=L (k 128) v14
def ei:=L v14 v10
def ej:=L (m 0 v14) v13
def cq:=L (n v14) v11
def cJ:=L (m (-2) v14) v12
def hb:=E Nc v14
def tO:=L (m (-3) v14) v13
def tP:=L (m 2 v14) Nc
def tQ:=L (m (-6) v14) v13
def hc:=E Nc (n v14)
def tR:=L (n v14) v12
def tS:=L (m (-2) v14) v13
def tT:=L Nc (m (-2) v14)
def tU:=L (a (m (-6) v14) (m 1 Nc)) v13
def eW:=T (a (a (a (a Np Nj) (m 20 v12)) (m 586583 v13)) (m 237155 v14)) z0
def tV:=L NX v13
def M4:=L NW v14
def M5:=L (m (-8) (k 32)) v14
def M6:=L Ub v14
def M7:=L (m 3 Nc) v14
def fy:=L Nc z0
def AE:=L (a NN v14) (a v7 v4)
def M8:=L Nc (k 32)
def l7:=L (a NW (m 2 v14)) v13
def M9:=L NV v13
def yA:=L NW v13
def eX:=T (a (a (a (a Nn Nj) (m 1597886 v12)) (m 765644 v13)) (m 266311 v14)) z0
def qk:=L NB v14
def ql:=E Nc (k 64)
def yB:=L Ug v14
def AF:=L ND Nc
def tW:=E Nc NY
def qm:=L Nc NQ
def Mb:=L (a NB (m 0 Nc)) v14
def yC:=L v15 (k 32)
def cK:=L (m 4 (s (s (a v14 NN) v7) v4)) v15
def yD:=L v15 NC
def yE:=L v15 NV
def yF:=L (s v15 (k 32)) v12
def AG:=L (a NR (m 5 v15)) v13
def yG:=L (s v14 v15) v14
def yH:=L (m 2 NF) (s v14 v15)
def Mc:=L v3 (k 20)
def bx:=T (a (a (a (a (a (a Nr Uj) Nj) (m (-4877768) v12)) (m 20 v13)) (m 322372 v14)) (m 119611 v15)) z0
def b9:=L NY v14
def yI:=L (s (m 11 Nc) (m 15 (k 64))) v15
def eY:=L (s U2 v0) v4
def AH:=L (a v8 U2) (a v3 (m 2 v7))
def Md:=L (s (a U2 v4) v0) (a (m 2 v3) (m 2 v7))
def l8:=L v12 v4
def AI:=L (m (-15) (k 64)) v15
def dz:=L ND v14
def yJ:=L U0 v15
def hd:=L U1 v14
def Mf:=L (m 30 (k 64)) v15
def iy:=L (m 0 (k 64)) v15
def yK:=L (m (-13) (k 64)) v15
def Mg:=L v4 (k 57)
def Mh:=L (a (k 57) z1) v4
def bz:=L NQ v15
def tY:=L (m (-3) (k 64)) v15
def yM:=L Nf (m 2 (k 22))
def go:=L (m (-12) (k 64)) v15
def Mi:=L (m (-9) (k 64)) v15
def cx:=L NB v15
def AK:=L v15 (k 64)
def AL:=L v15 ND
def AM:=L v15 NL
def AN:=L (s v15 (k 64)) v12
def AO:=L (a NB (m 5 v15)) v13
def AP:=L (s Nw v14) z0
def AQ:=L (a (k 52) z1) v3
def bH:=T (a (a (a (a (a (a (a NJ (m 15672942 v6)) Ng) (m (-3021694) v10)) (m 681746 v11)) (m 123867 v12)) (m 247734 v13)) (m 297179 v14)) z0
def b1:=L (n v15) v12
def V:=L (m (-2) v15) v13
def J:=L (k 128) v15
def bp:=L v15 v10
def he:=L (a (m (-6) v15) (m 1 Nc)) v14
def l9:=L Nc v15
def bn:=L (m (-6) v15) v14
def ek:=E Nc Uc
def cy:=L (s v10 v15) v8
def gp:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def tZ:=L (m 3 v15) Nc
def bN:=E v10 v15
def w0:=L (m 4 v15) v12
def w1:=L (m 3 v15) v13
def hf:=L (m 6 v15) v14
def w2:=E Nc (m 6 v15)
def hg:=L (m 0 v15) v14
def cL:=L (m 7 v15) Nc
def w3:=L (m 8 v15) Nc
def fz:=E v10 Uc
def cr:=L (m (-2) v15) v14
def yN:=L (m 11 v15) Nc
def hh:=E v10 (m 3 v15)
def yO:=L (m 17 v15) Nc
def bL:=T (a (a (a (a (a (a (a NK (m 18403019 v6)) Ng) (m (-3021671) v10)) (m 742901 v11)) (m 123862 v12)) (m 247752 v13)) (m 297170 v14)) z0
def iz:=L (a v15 v6) v4
def bI:=T (a (a (a (a (a (a (a NG (m 85906367 v6)) Ng) (m (-16583131) v10)) (m 3742280 v11)) (m 679639 v12)) (m 1359277 v13)) (m 1631133 v14)) z0
def bY:=T (a (a (a (a (a (a (a NE (m 85907344 v6)) Ng) (m (-16583148) v10)) (m 387933 v11)) (m 679645 v12)) (m 1359275 v13)) (m 1631132 v14)) z0
def be:=T (a (a (a (a (a (a Np (m 35141889 v6)) Nj) (m (-4480678) v12)) (m 20 v13)) (m 586583 v14)) (m 237155 v15)) z0
def cb:=L NX v14
def e1:=L (s v12 (k 32)) v11
def d1:=L (k 32) v12
def AR:=L (a Ub (m 3 Nc)) v15
def eZ:=L (a U2 v8) (a v7 v4)
def la:=L Ub v15
def Mn:=L Nf (m 2 (k 17))
def Mo:=L (m 2 (a (k 17) z1)) Nf
def AS:=L (s (m 3 Nc) (m 15 (k 32))) v15
def Mp:=L U4 Nc
def iA:=L NW v15
def d9:=E v12 (k 32)
def Mq:=L U5 v14
def yP:=L (m 9 (k 32)) v15
def Mr:=L (m (-9) (k 32)) v15
def w5:=L NR v15
def Ms:=L v3 (k 17)
def Mt:=L Nf (m 2 (k 14))
def Mu:=L (a (k 17) z1) v3
def Mv:=L (m 2 (a (k 14) z1)) Nf
def gq:=L (m (-3) (k 32)) v15
def Mw:=L v4 (k 25)
def Mx:=L (a (k 25) z1) v4
def hi:=L (m 0 (k 32)) v15
def My:=L v7 (k 42)
def Mz:=L v3 (k 21)
def MA:=L (a (k 42) z1) v7
def MC:=L (a (k 21) z1) v3
def MD:=L Nf (m 2 (k 10))
def AT:=L (m 2 (a (k 10) z1)) Nf
def ME:=L (m (-8) (k 32)) v15
def yQ:=E v12 NC
def MF:=L Nc (m 9 (k 32))
def MG:=E Nc (m 10 (k 32))
def MH:=L (m 11 (k 32)) Nc
def yR:=E v12 NV
def MI:=L Nc (m 15 (k 32))
def MJ:=L (m 17 (k 32)) Nc
def MK:=L U5 v11
def e2:=T (a (a (a (a (a Nm Nj) (m 20 v12)) (m 574557 v13)) (m 460158 v14)) (m 673916 v15)) z0
def fA:=L z0 v15
def fB:=L NQ v14
def lb:=L (a NB (m 1 Nc)) v15
def ML:=L Nc (m 64 (n (k 3)))
def MM:=L (m 64 (a (n (k 3)) z1)) Nc
def AV:=L NS (m 2 (k 33))
def MN:=L (m 2 (a (k 16) z1)) Nf
def MP:=L (a NW Uc) v13
def bf:=T (a (a (a (a (a (a Nn Uj) Nj) (m (-7057190) v12)) (m 1597886 v13)) (m 765644 v14)) (m 266311 v15)) z0
def AW:=L (a NB (m 0 Nc)) v15
def w7:=L Nc (k 64)
def AX:=L NL Nc
def w8:=L NT v15
def MQ:=L (a (k 21) z1) v7
def w9:=L (m 15 (k 64)) v15
def wa:=L NL v15
def yS:=L Ug v15
def wb:=L v16 (k 64)
def AY:=L (m (-10) (k 64)) v15
def el:=L (m 4 (s (s (a v8 U2) v7) v4)) v16
def dr:=L (s U9 Uf) v16
def wc:=L v16 ND
def qn:=L v16 NL
def lc:=L (s v16 (k 64)) v14
def qo:=L (a NB (m 5 v16)) v15
def wd:=L v16 (s U9 (k 64))
def gr:=L U9 v14
def hj:=L U9 v16
def cs:=L U3 v16
def fC:=L (a NN v16) (a v7 v4)
def em:=L (s v16 Uc) v13
def wf:=L v16 v15
def wg:=L (m (-4) v15) v14
def ds:=L (s Ua Uf) v16
def wh:=L v16 Uc
def wi:=L Uc v12
def wj:=L (m 1 v15) v14
def hk:=L (s v16 v15) v12
def wk:=L v16 (m 3 v15)
def wl:=L Uc v10
def wm:=L (a (m (-2) v15) Uk) v14
def dt:=L (a v6 v1) (a (a NM v16) v0)
def bo:=E v7 (s (a NN v16) v4)
def wn:=E Nc (m 3 v15)
def wo:=L (m (-3) v15) v14
def cM:=L U3 v15
def cN:=L (k 128) v16
def dJ:=L v16 v10
def wp:=E v7 (s (a NN v15) v4)
def AZ:=E Nc (m 4 v16)
def en:=L (n v16) v13
def wq:=L (m (-2) v16) v14
def wr:=E Nc (m 5 v15)
def ws:=L z0 (s Ud v16)
def wt:=E v16 z1
def wu:=L z0 v16
def dK:=G (m 2 (s (m 3 v4) NN)) (a (m 3 (s v16 v0)) v6)
def wv:=L (s Nw v16) z0
def yT:=L Nc (m 9 v15)
def yU:=E Nc (m 10 v15)
def yV:=L Nc (m 15 v15)
def ld:=L (s v10 v16) v8
def B0:=E v10 (m 3 v16)
def ww:=L (m 4 v15) v8
def B1:=E Nc (m 4 v15)
def yW:=L (n v15) v13
def MW:=E Nc (m 16 v15)
def B2:=L v16 (k 32)
def B3:=L (m (-5) (k 32)) v15
def B4:=L v16 NC
def wx:=L NC v14
def B5:=L NC v15
def B6:=L v16 NV
def B7:=L (s v16 (k 32)) v14
def B8:=L (a (m (-3) (k 32)) (m 3 v16)) v15
def bi:=T (a (a (a (a (a (a (a Nm (m 16911715 v6)) Nj) (m (-7722151) v12)) (m 20 v13)) (m 574557 v14)) (m 460158 v15)) (m 673916 v16)) z0
def B9:=L (a NB (m 1 Nc)) v16
def da:=L NB v16
def qp:=L U0 v16
def MY:=L (m (-3) (k 64)) v16
def qq:=L NY v15
def eo:=L NQ v16
def wy:=L (m 0 (k 64)) v16
def MZ:=L (a (k 85) z1) v7
def yY:=E Nc NT
def yZ:=L (a (k 69) z1) v3
def N0:=L NS (m 2 (k 2))
def Ba:=L Nc (m 9 (k 64))
def Bb:=E Nc (m 10 (k 64))
def Bc:=L (m 11 (k 64)) Nc
def N2:=L Nc (m 15 (k 64))
def Bd:=E Nc (m 16 (k 64))
def N3:=L (m 17 (k 64)) Nc
def N4:=L v7 (k 21)
def fD:=L (a Ug Uk) v15
def N5:=L Nz v16
def N6:=L v16 (k 391)
def wz:=L v17 v16
def wA:=L (m (-4) v16) v14
def du:=L (m 4 (s (s (a v15 NN) v7) v4)) v17
def hl:=L (s v17 Uk) v13
def wB:=L v17 Uk
def wC:=L Uk v12
def wD:=L (m 1 v16) v14
def hm:=L (s v17 v16) v12
def wE:=L v17 (m 3 v16)
def wF:=L (m 6 v16) v14
def wG:=L Uk v10
def wH:=L (a (m (-2) v16) (m 2 v17)) v14
def z3:=L z0 (s v16 v17)
def z4:=L (s v16 v17) v16
def Be:=L v16 v13
def Bf:=L v17 (k 64)
def Bg:=L Ug v16
def wI:=L (m 4 (s (s (a v8 U2) v7) v4)) v17
def wJ:=L (s U9 Uf) v17
def Bh:=L v17 ND
def Bi:=L (m 1 (k 64)) v16
def Bj:=L v17 NL
def Bk:=L (k 64) v15
def Bl:=L (s v17 (k 64)) v14
def Bm:=L (s v17 ND) v15
def Bn:=L (a NQ (m 2 v17)) v16
def N8:=L Nz v17
def N9:=L v17 (k 1031)
def b4:Int:=5000000000
def bc:Int:=20000000000
def bj:Int:=15000000000
def br:Int:=60000000000
def bs:Int:=10000000000
def bw:Int:=240
def bO:Int:=120
def bP:Int:=30000000000
def bZ:Int:=4994224224
def cc:Int:=2887888
def cg:Int:=100000000000
def ch:Int:=9472589
def ct:Int:=6120820
def cu:Int:=6597176
def cz:Int:=50000000000
def cB:Int:=1840632
def cC:Int:=2298228
def cD:Int:=2695664
def cE:Int:=3328937
def cO:Int:=15969790
def cP:Int:=1597886
def cQ:Int:=19752046
def cR:Int:=21087948
def cS:Int:=266311
def cT:Int:=4987758360
def cU:Int:=765644
def cZ:Int:=2145535
def d2:Int:=1580160
def d3:Int:=2106880
def d4:Int:=9480978
def db:Int:=10303798
def dc:Int:=1289488
def dd:Int:=1486404
def de:Int:=18961956
def df:Int:=23855032
def dg:Int:=3160320
def dh:Int:=39504092
def di:Int:=4213760
def dj:Int:=4715676
def dk:Int:=478444
def dl:Int:=8612196
def dv:Int:=10927745
def dw:Int:=19957824104
def dA:Int:=119194
def dB:Int:=25000000000
def dC:Int:=478639
def dD:Int:=5384052
def dE:Int:=67373396
def dL:Int:=1435917
def dM:Int:=1551732
def dN:Int:=2109690
def dO:Int:=2718580
def dP:Int:=357582
def dQ:Int:=628937
def dR:Int:=6524528
def dS:Int:=753318156
def dT:Int:=87063590
def e3:Int:=10000851611
def e4:Int:=1173166
def e5:Int:=1237448
def e6:Int:=32455796
def e7:Int:=369728392
def e8:Int:=38604974
def e9:Int:=474310
def ea:Int:=479060
def eb:Int:=5437100
def ec:Int:=8623288
def ep:Int:=10004418238
def er:Int:=12671711
def es:Int:=13634920
def et:Int:=1486512
def eu:Int:=1783020
def ev:Int:=20009431352
def ew:Int:=238068
def ey:Int:=2477340
def ez:Int:=33686492
def eA:Int:=39915646808
def eB:Int:=410224
def eC:Int:=4457406
def eD:Int:=5943580
def eE:Int:=600000200
def eF:Int:=6169691
def eG:Int:=743172
def eH:Int:=7541503
def eI:Int:=975040
def f0:Int:=10010768104
def f1:Int:=1054845
def f2:Int:=119765
def f3:Int:=1238620
def f4:Int:=16311324
def f5:Int:=1686857
def f6:Int:=193565324
def f7:Int:=19573596
def f8:Int:=200156542328
def f9:Int:=2357837
def fa:Int:=27506068
def fb:Int:=2971700
def fc:Int:=301652
def fd:Int:=309362
def fe:Int:=32101756
def ff:Int:=3568242
def fg:Int:=375626736
def fh:Int:=44907360
def fi:Int:=4954680
def fj:Int:=532622
def fk:Int:=62111589
def fl:Int:=6320640
def fm:Int:=64810830
def fo:Int:=67349376
def fp:Int:=740274
def fq:Int:=7429010
def fr:Int:=8155668
def fs:Int:=9290231
def fE:Int:=100078271056
def fF:Int:=10009431348
def fG:Int:=111356376
def fH:Int:=11893240
def fI:Int:=12856176
def fJ:Int:=14066687
def fK:Int:=14147022
def fL:Int:=1597866
def fM:Int:=18131067
def fN:Int:=2016934
def fO:Int:=2155822
def fP:Int:=237155
def fQ:Int:=2477520
def fR:Int:=25343422
def fS:Int:=264890048
def fT:Int:=2925120
def fU:Int:=2972808
def fV:Int:=33674502
def fW:Int:=3566148
def fX:Int:=39147780
def fY:Int:=4285392
def fZ:Int:=44237162
def g0:Int:=46216049
def g1:Int:=4715674
def g2:Int:=5521896
def g3:Int:=586583
def g4:Int:=59873472312
def g5:Int:=63263844
def g6:Int:=6436605
def g7:Int:=64811028
def g8:Int:=64911592
def g9:Int:=6894684
def ga:Int:=714204
def gb:Int:=78838577
def gc:Int:=8086992
def gd:Int:=8180952
def gs:=-3665995
def gu:Int:=1071348
def gv:Int:=10997985
def gw:Int:=110167692
def gx:Int:=11491140
def gy:Int:=13478320
def gz:Int:=1422930
def gA:Int:=14366021
def gB:Int:=1531288
def gC:Int:=16843349
def gD:Int:=1723608
def gE:Int:=1759749
def gF:Int:=19663499
def gG:Int:=20002859116
def gH:Int:=237884264
def gI:Int:=251106052
def gJ:Int:=31025544
def gK:Int:=3195772
def gL:Int:=3519498
def gM:Int:=38582880
def gN:Int:=39703520
def gO:Int:=4033260
def gP:Int:=5531602
def gQ:Int:=5947070
def gR:Int:=60008577348
def gS:Int:=6657874
def gT:Int:=711465
def gU:Int:=7135944
def gV:Int:=8421623
def gW:Int:=89168932
def gX:Int:=9065547
def gY:Int:=9203160
def gZ:Int:=9933065
def h0:Int:=9972058585
def h1:Int:=99789120520
def ho:Int:=1008315
def hp:Int:=10543974
def hq:Int:=105439740
def hr:Int:=11020319
def hs:Int:=12241640
def ht:Int:=13159761
def hu:Int:=135474716
def hv:Int:=13592780
def hw:Int:=15014147022
def hx:Int:=174653607
def hy:Int:=178551
def hz:Int:=187224780
def hA:Int:=1934232
def hB:Int:=19995461480
def hC:Int:=201057832
def hD:Int:=21028
def hE:Int:=22126408
def hF:Int:=222872368
def hG:Int:=243760
def hH:Int:=2667849
def hI:Int:=27185540
def hJ:Int:=27941415
def hK:Int:=287268
def hL:Int:=30014147028
def hM:Int:=30028294044
def hN:Int:=3164535
def hO:Int:=32622660
def hP:Int:=37156274
def hQ:Int:=387933
def hR:Int:=430902
def hS:Int:=44584564
def hT:Int:=495468
def hU:Int:=5004715674
def hV:Int:=54282296
def hW:Int:=580695972
def hX:Int:=59517
def hY:Int:=7073511
def hZ:Int:=7073514
def i0:Int:=717666
def i1:Int:=7183037
def i2:Int:=731280
def i3:Int:=73945692
def i4:Int:=74312912
def i5:Int:=743202
def i6:Int:=74845600
def i7:Int:=78958566
def i8:Int:=8811173
def i9:Int:=93612390
def ia:Int:=98922064
def ib:Int:=99499689
def ic:Int:=9973829863
def iC:=-1082177
def iD:=-237888264
def iE:=-321297
def iF:=-5595685
def iG:=-736177
def iH:=-952552
def iI:Int:=100528534
def iJ:Int:=10330307
def iK:Int:=10534400
def iL:Int:=106899981
def iM:Int:=111436086
def iN:Int:=1149114
def iO:Int:=123303528
def iP:Int:=13049260
def iQ:Int:=132448524
def iR:Int:=1347832
def iS:Int:=1359275
def iT:Int:=14969120
def iU:Int:=150000050
def iV:Int:=150826
def iW:Int:=156446532
def iX:Int:=16311300
def iY:Int:=1631132
def iZ:Int:=16855137
def j0:Int:=1783074
def j1:Int:=1800000600
def j2:Int:=19573584
def j3:Int:=22040638
def j4:Int:=2228703
def j5:Int:=225268128
def j6:Int:=24468698
def j7:Int:=2585462
def j8:Int:=2718556
def j9:Int:=32014188
def ja:Int:=370137
def jb:Int:=37118792
def jc:Int:=37120192
def jd:Int:=371586
def je:Int:=37443783
def jf:Int:=37882950
def jg:Int:=39326998
def jh:Int:=4090476
def ji:Int:=42200061
def jj:Int:=43571728
def jk:Int:=4492709
def jl:Int:=4593864
def jm:Int:=4655196
def jn:Int:=47404890
def jo:Int:=49357528
def jp:Int:=5170924
def jq:Int:=5437108
def jr:Int:=5446466
def js:Int:=59349429
def jt:Int:=6329070
def ju:Int:=6524532
def jv:Int:=672210
def jw:Int:=679645
def jx:Int:=743256
def jy:Int:=7900800
def jz:Int:=8155740
def jA:Int:=81558792
def jB:Int:=85737674
def jC:Int:=891510
def jD:Int:=920316
def jE:Int:=929531
def jF:Int:=9587316
def jG:Int:=98760230
def jH:Int:=99499695
def jI:Int:=9975516720
def jJ:Int:=9994986792
def lf:=-16855137
def lg:=-33686492
def lh:=-364579
def li:=-369728392
def lj:=-67373396
def lk:Int:=10001429558
def ll:Int:=10006720
def lm:Int:=10054259736
def ln:Int:=100743588
def lo:Int:=1008567
def lp:Int:=10194014
def lq:Int:=10892932
def lr:Int:=109543232
def ls:Int:=1098462
def lu:Int:=1188716
def lv:Int:=11927516
def lw:Int:=119614392
def lx:Int:=119972768880
def ly:Int:=12918294
def lz:Int:=129823184
def lA:Int:=13042444
def lB:Int:=13611399
def lC:Int:=14963275080
def lD:Int:=1505225936
def lE:Int:=15978860
def lF:Int:=1649294
def lG:Int:=17563938
def lH:Int:=1784121
def lI:Int:=18362460
def lJ:Int:=18486423
def lK:Int:=18620924
def lL:Int:=19957823404
def lM:Int:=199578234040
def lN:Int:=199749886000
def lO:Int:=19995552372
def lP:Int:=20120458272
def lQ:Int:=215316931
def lR:Int:=21770395
def lS:Int:=219659992
def lT:Int:=2296932
def lU:Int:=2378648
def lV:Int:=2663110
def lW:Int:=2692026
def lX:Int:=2722264
def lY:Int:=2726984
def lZ:Int:=28410960
def o0:Int:=28442934
def o1:Int:=29736033
def o2:Int:=29926550160
def o3:Int:=29993192220
def o4:Int:=30004288674
def o5:Int:=30729993
def o6:Int:=30810705
def o7:Int:=30825882
def o8:Int:=31204130
def o9:Int:=3214044
def oa:Int:=3298588
def ob:Int:=32985880
def oc:Int:=33289370
def od:Int:=3567972
def oe:Int:=3591054
def og:Int:=36724920
def oh:Int:=396459084
def oi:Int:=39668181
def oj:Int:=39732260
def ol:Int:=40000400
def om:Int:=41527424
def oo:Int:=4221446
def op:Int:=4306098
def oq:Int:=4311644
def os:Int:=4354079
def ot:Int:=4538520
def ou:Int:=460158
def ov:Int:=4740480
def ow:Int:=47909370
def ox:Int:=4793658
def oy:Int:=484840
def oz:Int:=49041538
def oA:Int:=49877583600
def oB:Int:=4989456026
def oC:Int:=5000740274
def oD:Int:=5271987
def oE:Int:=538271956
def oF:Int:=538272008
def oG:Int:=574557
def oH:Int:=65114324
def oI:Int:=6521222
def oJ:Int:=65246300
def oK:Int:=673916
def oL:Int:=739432764
def oM:Int:=7656440
def oN:Int:=798933
def oO:Int:=82201151
def oP:Int:=87434323
def oQ:Int:=9280048
def oR:Int:=9431348
def oS:Int:=98082544
def oT:Int:=990936
def oU:Int:=99738298630
def oV:Int:=9978912052
def qs:=-49357528
def qt:=-7390752
def qu:Int:=10000100
def qv:Int:=104233696
def qw:Int:=1134630
def qx:Int:=1189414
def qy:Int:=123297523
def qz:Int:=1317364
def qA:Int:=132711486
def qB:Int:=1359290
def qC:Int:=13610732
def qD:Int:=138714620
def qE:Int:=13878980
def qF:Int:=14147028
def qG:Int:=1435332
def qH:Int:=1485802
def qI:Int:=14982672672
def qJ:Int:=15007073514
def qK:Int:=15096669
def qL:Int:=15321560
def qM:Int:=15455554
def qN:Int:=15586297
def qO:Int:=15602065
def qP:Int:=157917132
def qQ:Int:=16050878
def qR:Int:=16152156
def qS:Int:=16218443
def qT:Int:=16506024
def qU:Int:=16970985
def qV:Int:=1795527
def qW:Int:=1856172
def qX:Int:=1882346
def qY:Int:=1905797
def qZ:Int:=194432490
def r0:Int:=19484245
def r1:Int:=19791528
def r2:Int:=19866130
def r3:Int:=19944117170
def r4:Int:=19973622
def r5:Int:=19990689538
def r6:Int:=20013340
def r7:Int:=20607596
def r8:Int:=21785864
def r9:Int:=218542600
def ra:Int:=221185810
def rb:Int:=2220822
def rc:Int:=234886996
def rd:Int:=2357838
def re:Int:=2371550
def rf:Int:=2456046
def rg:Int:=2565334
def rh:Int:=25836588
def ri:Int:=2607935
def rj:Int:=269771854
def rk:Int:=2718550
def rl:Int:=2732227
def rm:Int:=27677229
def rn:Int:=300000100
def ro:Int:=30002554833
def rp:Int:=30032304312
def rq:Int:=32129864
def rr:Int:=32405415
def rs:Int:=3262264
def rt:Int:=330503076
def ru:Int:=33848874
def rv:Int:=3536757
def rw:Int:=3661540
def rx:Int:=36799475
def ry:Int:=37923912
def rz:Int:=3868464
def rA:Int:=389469552
def rB:Int:=391472432
def rC:Int:=407794164
def rD:Int:=42802270
def rE:Int:=4291070
def rF:Int:=43568128
def rG:Int:=4378740
def rH:Int:=4537133
def rI:Int:=4998865370
def rJ:Int:=50022800
def rK:Int:=50047156740
def rL:Int:=5013208
def rM:Int:=50353501032
def rN:Int:=52164098
def rO:Int:=55882830
def rP:Int:=570488048
def rQ:Int:=57490658
def rR:Int:=5854646
def rS:Int:=5865830
def rT:Int:=59986657116
def rU:Int:=60852128
def rV:Int:=61208200
def rW:Int:=702936572
def rX:Int:=71566868
def rY:Int:=72780253
def rZ:Int:=7330552
def t0:Int:=7756386
def t1:Int:=779179700
def t2:Int:=79008184
def t3:Int:=82715975
def t4:Int:=832166859
def t5:Int:=8427520
def t6:Int:=84818596
def t7:Int:=85957736
def t8:Int:=86218260
def t9:Int:=8663664
def ta:Int:=8735754
def tb:Int:=96668670
def tc:Int:=9994616059
def wK:=-118698858
def wL:=-14066687
def wM:=-1472354
def wN:=-32985880
def wO:=-354319388
def wP:=-43571728
def wQ:=-5656995
def wR:=-6320900
def wS:=-63263844
def wT:=-715430
def wU:Int:=100020184686
def wV:Int:=10004715676
def wW:Int:=100851928
def wX:Int:=101000284
def wY:Int:=103689600
def wZ:Int:=114722448
def x0:Int:=120001200
def x1:Int:=120024716436
def x2:Int:=120136993524
def x3:Int:=125802160
def x4:Int:=132441524
def x5:Int:=132442924
def x6:Int:=132444324
def x7:Int:=133414541
def x8:Int:=134601300
def x9:Int:=15002220822
def xa:Int:=162331328
def xb:Int:=166825816
def xc:Int:=169637116
def xd:Int:=169637192
def xe:Int:=170577458
def xf:Int:=174868646
def xg:Int:=187813368
def xh:Int:=1937852379
def xi:Int:=197844128
def xj:Int:=19989232118
def xk:Int:=231023972
def xl:Int:=238221120
def xm:Int:=239838251
def xn:Int:=25023578370
def xo:Int:=251604410
def xp:Int:=269680388
def xq:Int:=269680390
def xr:Int:=273316352
def xs:Int:=287061924
def xt:Int:=296766192
def xu:Int:=29921489589
def xv:Int:=29993163474
def xw:Int:=29993328558
def xx:Int:=29997060737
def xy:Int:=361749676
def xz:Int:=39895319452
def xA:Int:=39990922960
def xB:Int:=39991104744
def xC:Int:=40171814240
def xD:Int:=4997493396
def xE:Int:=50007147790
def xF:Int:=5005384052
def xG:Int:=59986326642
def xH:Int:=59995978680
def xI:Int:=60028294056
def xJ:Int:=9978911702
def xK:Int:=999999800
def z5:=-121653426
def z6:=-473040464
def z7:=-489550016
def z8:Int:=100021991582
def z9:Int:=100429535588
def za:Int:=119746940424
def zb:Int:=119935392708
def zc:Int:=120050730588
def zd:Int:=199476597260
def ze:Int:=199954614800
def zf:Int:=210000000000
def zg:Int:=419773874478
@[reducible] def c0:List FQ.C:=[p [Bt,Bu] [1,1],p [xS,tp] [1,1],p [J9,JK] [1,1],p [yu,xS] [1,1],p [yL,cf] [1,1],p [yL,tp] [1,1]]
@[reducible] def c1:List FQ.C:=[p [hn,Bv,zj] [1,1,1],p [hn,xS,zj] [1,1,1],p [cf,BK,BV] [1,1,1],p [zm,zo,tp] [1,1,1],p [hn,yL,xP] [1,1,1],p [zm,tp,zo] [1,1,1],p [hn,De,xP] [1,1,1],p [hn,Dn,Dv] [1,1,1],p [hn,DB,DH] [1,1,1],p [hn,DJ,DT] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [I0,I9] [1,1],p [e,Ip,z,xW] [2,1,1,3]]
@[reducible] def c3:List FQ.C:=[p [cf,IH,jM,IT,IU] [3,2,1,1,2],p [cf,IW,IY,J1,J2] [2,1,1,3,2]]
@[reducible] def c4:List FQ.C:=[p [J3,J6,Ja,Jc,Jd,Je] [8,-4,1,4,4,8],p [e,tx,Aa,Jq,Jr,Jw] [2,2,-1,1,1,4],p [e,tx,Aa,JF,JL,JM] [4,8,-4,1,4,8],p [e,tE,tG,Ah,yi,yj] [1,1,2,1,3,2],p [JV,JX,tK,JY,M0] [1,4,-4,4,4],p [As,Ax,qj,M3,AD] [2,2,-2,2,1],p [As,Ax,qj,Ma,AD] [2,2,-2,2,1],p [e,tE,tX,Ah,Me,AJ] [4,1,2,1,3,2],p [cf,Mj,Mk,Ml,Mm] [1,2,2,1,1]]
@[reducible] def c5:List FQ.C:=[p [e,w4,w6,MB,AU] [4,4,4,1,4],p [e,MO,MR,MS,MT,MU,MV] [6,1,6,6,-7,5,11],p [cf,MX,yX,N1,N7,tK,z2] [10,12,-6,1,10,-6,2],p [cf,U,Bo,Bp,Bq,iB] [2,1,1,1,-3,1],p [e,Na,qr,Br,Bs,Nb,Bw] [1,1,4,-2,1,1,3],p [xL,zh,zi,qj,iB] [1,1,1,-5,1],p [e,w4,w6,Bx,By] [4,4,4,1,4],p [cf,tx,yX,Bz,BA,tK,z2] [10,12,-6,1,10,-6,2],p [cf,U,jK,dU,xM,BB,BC] [5,3,3,3,4,1,6],p [cf,U,Bo,Bq,iB,Bp] [2,1,1,-3,1,1],p [xL,zh,qj,iB,zi] [1,1,-5,1,1],p [e,w4,w6,BD,BE] [4,4,4,1,4],p [e,BF,BG,BH,BI] [2,1,2,1,2],p [hn,BJ,BL,BM,xP,BN,BO] [2,1,2,1,2,4,3],p [e,w4,w6,BP,AU] [4,4,4,1,4],p [e,xL,BQ,qj,BR,BS,yj] [1,1,-1,-1,1,1,3],p [cf,U,jK,dU,BT,BU,BW] [5,3,3,3,1,-4,6],p [cf,td,yX,tK,z2,BX,BY] [5,6,-3,-3,1,1,5],p [cf,U,zk,BZ,xN,bh,D0] [19,6,8,2,3,3,12],p [cf,td,zl,xN,bh,zn,D1] [7,8,2,3,3,6,12],p [cf,td,zl,xN,bh,D2,D3] [19,8,2,3,3,6,12]]
@[reducible] def c6:List FQ.C:=[p [e,dm,t,qr,D4,D5,D6,D7] [3,3,5,6,1,-1,1,9],p [cf,xO,qr,zp,zq,zr,b3,iB] [3,1,2,-1,1,3,-5,-1],p [e,gf,te,oW,zs,zt] [3,3,1,2,1,2],p [cf,xO,qr,zp,zq,b3,iB,zr] [3,1,2,-1,1,-5,-1,3],p [e,U,zu,D8,D9,Da,xQ] [1,3,4,3,1,3,3],p [cf,U,jK,Db,oW,tf,Dc,Dd] [2,3,3,1,3,2,3,3],p [e,dm,zv,xM,Df,Dg,Dh,Di] [3,2,3,4,1,1,3,6],p [e,dm,gf,Dj,tf,Dk,Dl,zw] [20,8,12,4,16,5,4,20],p [e,dm,zu,zx,Dm,Do,zy,Dp] [6,1,2,5,2,3,3,3],p [e,xR,qr,Br,Dq,Bs,zz,Dr] [8,4,8,-4,3,8,4,12],p [e,dm,zk,zx,Ds,Dt,Du,Dw] [5,3,6,2,-5,1,5,9],p [cf,xO,oX,Dx,b3,iB,Dy,Dz] [3,1,-1,1,-5,-1,-2,3],p [e,tE,tX,zA,zB,oY,zC,DA] [8,3,6,1,3,4,6,9],p [e,tE,tX,zA,zB,oY,DC,AJ] [8,3,6,1,3,4,9,6],p [e,gf,te,oW,zt,zs] [3,3,1,2,2,1]]
@[reducible] def c7:List FQ.C:=[p [e,dm,t,dU,gg,tg,th,oZ,DD] [14,6,1,2,2,2,5,-1,1],p [e,dm,t,dU,gg,tg,th,oZ,DE] [14,6,1,2,2,2,5,-1,1],p [e,dm,t,dU,gg,xT,th,oZ,DF] [14,6,1,2,2,2,5,-1,1],p [e,dm,t,dU,gg,xT,th,oZ,DG] [14,6,1,2,2,2,5,-1,1],p [cf,ti,tj,tG,zD,tk,cF,zE] [14,4,12,8,-3,6,6,12],p [e,xR,zF,zG,zH,DI,DK] [3,1,3,1,2,2,1],p [e,dm,t,DL,zI,DM,DN,DO,DP] [16,8,2,2,4,-2,1,1,6],p [e,dm,t,dU,gg,xT,oZ,DQ,DR] [14,6,6,2,2,12,-6,1,10],p [e,dm,gf,te,oW,tf,DS,DU] [12,8,4,4,12,8,-3,12],p [e,dm,t,dU,gg,zJ,zK,zL,DV] [14,6,1,2,2,5,-1,2,-2],p [e,dm,t,dU,gg,zJ,zK,zL,DW] [14,6,1,2,2,5,-1,2,2],p [e,tx,zM,DX,DY,DZ,cF,zy,xQ] [16,16,16,3,-4,1,2,13,12],p [cf,ti,tj,tG,zD,cF,tk,zE] [14,4,12,8,-3,6,6,12],p [cf,ti,tj,tG,I1,tk,cF,zw] [14,4,12,8,3,6,6,12],p [e,xR,zF,zG,zH,I2,tl,zz,jL] [3,3,3,1,6,8,6,3,2],p [cf,U,jK,I3,zI,I4,I5,I6,I7] [7,5,5,5,6,-5,1,9,5],p [e,gf,te,oW,tf,I8,Ia,z] [12,12,4,12,8,3,12,8],p [cf,ti,tj,Ib,tX,tk,cF,Ic] [7,2,6,3,4,3,3,6],p [e,td,zM,Id,cF,Ie,If,Ig,Ih] [7,6,7,-5,2,1,7,5,16],p [e,gf,Ii,Ij,cF,Ik,Il,z,xU] [14,14,5,8,4,2,2,12,10]]
@[reducible] def c8:List FQ.C:=[p [cf,U,jK,dU,bk,zN,Im,zO,In,Io] [10,14,6,6,2,2,12,-6,1,10],p [e,U,t,zP,tg,zQ,zR,zS,Iq,Ir] [14,6,2,2,12,6,-6,1,16,6],p [cf,U,t,Is,tg,It,zS,Iu,Iv] [7,5,2,2,6,-3,1,1,3],p [e,dm,t,dU,gg,xV,zT,zU,zV,Iw] [14,6,1,2,2,2,2,5,-1,1],p [e,dm,t,dU,gg,xV,zT,zU,zV,Ix] [14,6,1,2,2,1,2,5,-1,1],p [cf,U,jK,dU,bk,zN,Iy,zO,Iz,IA] [5,7,3,3,1,1,6,-3,1,5],p [e,U,t,zP,xV,zQ,zR,IB,IC,ID] [7,3,1,1,6,3,-3,1,8,3],p [e,gf,oX,tm,tn,xX,xY,xZ,y0,IE] [7,7,3,4,10,2,1,7,3,8],p [e,U,IF,oX,tm,tn,IG,II,IJ,IK] [19,21,21,60,20,bO,1,1,100,55]]
@[reducible] def c9:List FQ.C:=[p [e,U,zv,xM,IL,IM,IN,IO,IP,IQ,xQ] [19,21,45,80,21,-40,-10,1,45,1,100],p [e,gf,oX,tm,tn,xX,zW,xY,xZ,IR,y0] [1169,1169,365,320,1206,238,16,119,529,16,285],p [e,gf,oX,tm,tn,xX,zW,xY,xZ,y0,IS] [1169,1169,365,320,1206,238,16,119,529,285,16]]
@[reducible] def c10:List FQ.C:=[p [h2,c,r,t,w,b,f,bX,D,b8,bq,ba,dV] [3,452478,11074977,2198920,2016084,2016834,lo,179233,931178,179233,674556,562614,x9],p [h2,c,r,t,w,bk,f,q,j,D,ba,ie] [2,fc,6933614,8514386,4033168,1794260,fN,e3,dQ,fp,-969480,4033668],p [h2,c,r,e,b,q,j,D,ba,dF,z,jL] [2,fc,6933614,700,fN,e3,dQ,fp,1047454,2017134,3586518,222674],p [h2,c,r,b,f,q,j,b8,ba,ig,dF,z,eJ] [2,fc,6933614,2016584,350,e3,dQ,fp,-433444,fp,1275810,3585118,1258224],p [h2,c,r,e,b,q,D,ba,ig,b3,cm,bh,eK] [1,iV,3466807,350,1008467,oC,ja,-1493407,lo,1793259,lo,dQ,qY],p [h2,c,r,w,b,f,q,j,D,b8,ba,zX,zY] [6,904956,20800842,3585118,4257193,1793609,ro,1886811,1550247,670575,4941077,4262899,2466737],p [h2,c,r,w,b,d,j,D,b8,b5,tq,d5,IV] [2,fc,7718656,2016434,fN,20001703222,10001480548,dQ,111337,785042,111337,1009418,oy],p [h2,c,r,t,w,b,f,d,j,D,bS,IX] [1,iV,3466807,448377,896880,672278,336189,e3,oC,ja,224852,206195],p [zZ,c,e,eL,U,f,bb,d,j,b5,d5,z] [1,ch,250,3693709,1348336,12276081,cc,ep,bZ,9290281,9651194,67789830],p [zZ,c,e,b,q,d,bG,b3,ed,eK,cF,cn] [1,ch,33453255,dv,bZ,cO,jg,56820720,9290281,lZ,e8,cc],p [h3,c,e,t,U,f,d,D,b8,b5,tq,ba,dV] [2,gw,502,504107960,123444682,98923362,ia,649,5383403,554207156,5383403,-232787138,f0],p [h3,c,e,t,U,q,d,D,bq,bS,ba,cF] [1,55083846,331948913,54207256,12260660,xF,603668188,lW,277103578,98923362,-116393569,430872024],p [h3,c,t,U,q,d,b8,b6,b5,bG,ig,eM,q0] [1,55083846,710925357,12260660,xF,49461032,lW,116393569,329256887,218008957,lW,119085846,168546878],p [h3,c,l,e,t,U,f,q,d,b8,ba,ig,dG] [1,55083846,183837944,2692277,70906764,154987326,142726666,xF,49461032,lW,67444375,lW,93265634],p [h3,c,e,U,f,q,d,b8,b6,tq,ba,dG,h4] [6,rt,604307858,672487222,598923262,rp,xt,394231179,604306352,394231179,-94055062,1058315116,378079023],p [h3,c,l,e,t,U,f,q,d,ba,dG,ih] [1,55083846,188324654,251,74496132,155884668,143624008,xF,49461032,71931085,88778924,lW],p [h3,c,r,e,t,U,f,d,j,b8,b5,tq,IZ] [2,gw,2596,502,504107960,123443384,ia,lP,f0,dD,554209752,dD,116394867],p [h3,c,l,t,U,f,d,j,D,b6,bS,J0] [2,gw,376649810,326549610,311769336,287248016,lP,f0,dD,177557346,177557848,160710009]]
@[reducible] def c11:List FQ.C:=[p [d6,h,t,w,b,f,q,bv,b6,bq,ba,c,A,dW] [3,o9,11681508,750,j6,gP,60,8935492,11061404,3403890,lh,i2,hy,bj],p [d6,h,t,w,bk,f,q,W,bv,g,ba,c,A,ie] [1,gu,50561972,19999850,4469098,qu,20,rI,7800262,qw,-8277759,hG,hX,j6],p [d6,h,e,b,q,W,bv,d,bq,ba,c,A,dF,jL] [1,gu,350,qu,20,b4,3081123,7169018,4719139,1722341,hG,hX,gP,5531002],p [d6,h,w,b,f,q,W,g,ba,c,A,dF,eJ,oY] [3,o9,9437578,25280986,4719314,60,14996596110,3403890,447709,i2,hy,2436864,11527094,23400786],p [d6,h,t,b,q,W,g,b6,b5,ba,c,A,eJ,jN] [1,gu,7156178,qu,20,rI,qw,5531252,gP,-3809261,hG,hX,2269260,3262592],p [d6,h,bT,r,t,w,b,q,d,g,bq,b5,A0,tr] [4,fY,eI,2400,46778792,22125008,ol,80,40009077040,bc,9077040,hE,1666649,ew],p [d6,h,bT,w,b,q,d,g,jO,b6,bG,bS,d0,A1] [4,fY,eI,1000,ol,80,40009773836,bc,18850876,31201048,3275532,9077040,ew,1372853],p [d6,h,bT,r,b,f,q,jO,b6,bG,d0,ft,jP,dW] [12,fI,fT,3000,109530568,10470632,bw,27231120,55904392,7736208,ga,37701752,5306879,br],p [d6,h,bT,r,t,f,q,W,g,b6,d0,ft,jP,ie] [4,fY,eI,97875792,202247888,ol,80,hB,ot,79999400,ew,49077440,10896507,97874792],p [d6,h,bT,w,b,q,W,bG,bS,d0,ft,b3,bh,ed] [1,gu,hG,6427659,qu,20,b4,gP,896407,hX,1372853,-8052585,2269260,6427409],p [d6,h,bT,w,b,q,W,g,bG,d0,ft,jP,dF,A2] [12,fI,fT,37750312,x0,bw,59986384440,13615560,37754512,ga,93603144,2689221,28624712,66372024],p [d6,h,bT,U,b,q,W,g,b6,bG,d0,jP,y1,cF] [4,fY,eI,27926416,67926816,80,hB,ot,31201048,3276032,ew,5609001,27927416,18850376],p [d6,h,bT,t,b,f,q,W,g,b6,gh,d0,y1,eM] [4,fY,eI,55852832,24399176,15601224,80,hB,ot,31201048,1372603,ew,1000,24677264],p [dX,h,b,f,q,bv,d,b6,bq,b5,ba,c,A,dW] [6,12873210,179038072,15696704,bO,15698507,30075642,31389808,30077445,14732676,-11726888,2871834,715164,bP],p [dX,h,r,t,bk,f,q,W,g,b6,ba,c,A,ie] [1,cZ,47139140,161645919,37469004,e6,20,xD,2506604,62455546,-29338714,dC,dA,dT],p [dX,h,e,b,q,W,bv,d,bq,ba,c,A,jL,dF] [2,rE,4912092,g8,40,bs,1,51239206,30632811,6234164,957278,238388,20606396,r7],p [dX,h,w,b,f,q,W,g,ba,c,A,eJ,z,oY] [3,g6,13239458,dT,db,60,14992480188,7519812,iH,dL,dP,fR,je,45949218],p [dX,h,b,q,W,g,b6,b5,ba,c,A,eJ,z,jN] [1,cZ,e6,20,xD,2506604,7847752,db,-7186716,dC,dA,rL,2177463,2835144],p [dX,h,bT,r,t,w,b,q,d,g,bq,b5,A0,tr] [1,cZ,dC,600,7848953,7847752,e6,20,10005013208,b4,rL,db,723933,dA],p [dX,h,bT,l,b,q,d,g,jO,b6,bG,bS,d0,A1] [2,rE,957278,4910892,g8,40,19992809329,bs,2835745,25721920,17771851,10026416,238388,1442877],p [dX,h,bT,l,b,f,q,d,g,b6,d0,ft,jP,z] [3,g6,dL,7366338,dT,db,60,29984960376,bj,13239458,dP,fR,4171540,je],p [dX,h,bT,e,b,q,W,gh,d0,b3,q1,bh,ed,q2] [2,rE,957278,4912092,g8,40,bs,1442877,238388,61265622,15317006,10026416,30632812,fR],p [dX,h,bT,w,b,q,W,bG,gh,d0,b3,bh,ed,q3] [2,rE,957278,15695504,g8,40,bs,r7,1442877,238388,-5671490,10026416,30632812,10026416],p [gi,h,r,w,bk,b,f,q,d,bq,ba,c,A,dW] [6,15512772,9474543,24995984,12501595,xf,r2,bO,47032716,oi,-2164354,2016630,861804,bP],p [gi,h,t,w,bk,f,q,W,bv,g,ba,c,A,ie] [2,jp,323291838,124911092,65614928,g8,40,tc,10064546,5383941,-59011000,jv,hK,xf],p [gi,h,bk,b,q,W,bv,g,b5,ba,c,A,dF,z] [2,jp,5615428,g8,40,tc,5152454,5383941,4912092,988500,jv,hK,14954038,51441438],p [gi,h,ii,r,w,bk,b,q,d,g,bq,b5,y2,tr] [4,10341848,1344420,26182492,29908076,14956440,lz,80,39991622884,bc,6579324,oj,1811945,574536],p [gi,h,ii,w,b,q,d,g,jO,b6,bG,bS,d0,J4] [4,10341848,1344420,31314748,lz,80,39982652794,bc,4188558,20129092,35543702,21535764,574536,2014341],p [gi,h,ii,w,b,f,q,d,g,b6,d0,y3,J5,q2] [2,jp,jv,15657374,53881973,11029619,40,xj,bs,1489772,hK,8574774,1136523,13222727],p [gi,h,ii,e,b,q,d,g,y,b6,eN,d0,jQ,q3] [4,10341848,1344420,29953276,lz,80,40019598364,bc,41134128,20129092,2014341,574536,oj,61268024],p [ci,c,r,e,bk,b,f,d,j,D,b0,i,d5] [1,iV,2643278,57782,131083,766047,242420,e3,oC,ja,50,823579,281307],p [ci,t,f,d,j,D,M,bQ,b0,i,bJ,x,y4,J7] [8,23939954,4695206,80006812888,40005922192,12350708,9389612,1206608,23358762,12760142,1686265,-11075877,4442111,16660979]]
@[reducible] def c12:List FQ.C:=[p [ci,c,r,t,f,d,j,D,b0,i,bJ,x,A3,J8] [1,iV,2347403,2802973,523727,e3,oC,ja,484790,1531844,242370,-242370,170020,1047354],p [ci,c,r,e,b,d,j,b8,i,x,y4,A3,b7,Jb] [1,iV,2302535,1793609,1008467,e3,oC,ja,1793259,ja,76795,dQ,740224,638430],p [ci,t,U,f,d,j,D,i,bJ,dH,x,y4,fu,cV] [6,49988643,7042209,4809685,60005109666,30004441644,rb,24942805,4141663,16660979,-4141663,7496828,-9188582,-904956],p [ci,c,r,e,b,bX,D,b8,i,bl,x,d7,b7,dV] [6,904956,13205259,3786389,6050802,1257874,dQ,1591885,9501680,qY,6051402,1454520,4479316,30004441644],p [ci,c,t,b,q,j,D,M,b0,i,x,I,d7,ts] [2,fc,9845292,fN,e3,dQ,1409642,669368,1338836,2685802,-669368,2686502,oy,4247912],p [ci,c,r,e,b,q,j,D,i,x,d7,b7,gj,y5] [2,fc,7158790,3587218,fN,e3,dQ,fp,3586518,2017134,oy,4034168,3811594,2017134],p [ci,c,r,e,b,q,j,i,x,d7,b7,ee,gj,ef] [2,fc,3124522,3587218,fN,e3,dQ,3586518,lo,oy,2017034,lo,785893,fp],p [ci,c,e,b,q,j,b8,i,x,d7,b7,ee,gj,y6] [4,603304,14082041,4033868,20001703222,1257874,1480548,9475571,2757408,969680,5514616,3579395,3792608,2302535],p [ci,c,e,b,q,j,b8,i,x,I,d7,b7,eg,dx] [6,904956,10660164,6050802,30002535847,1886811,rb,1920606,rb,3783115,1454520,4479316,9493,6293512],p [ci,c,t,b,q,j,b8,i,bl,x,d7,b7,tt,y7] [2,fc,8701214,fN,e3,dQ,fp,12287732,4096144,11770832,4732752,7156988,1257874,8495824],p [ci,c,t,b,q,j,b8,i,bl,x,b7,A4,ij,tl] [2,fc,6814403,fN,e3,dQ,fp,10400921,3467207,11141895,8414862,8836567,969680,10094441],p [ci,c,r,e,b,q,j,b8,i,x,d7,b7,eg,jR] [2,fc,3347196,1799614,fN,10000340867,dQ,fp,3586518,fp,oy,2501936,255372,1513246],p [ci,c,r,b,d,bX,D,i,bl,x,d7,b7,tu,dV] [6,904956,16991648,6050802,11359167,5044263,rb,5715291,qY,6051402,1454520,4479316,5378274,30004441644],p [ci,c,t,h,b,q,j,D,b0,i,bl,x,d7,ts] [2,fc,442535,2012619,fN,e3,dQ,fp,1338836,4029053,1343251,2017134,oy,4247912],p [ci,c,r,e,b,q,d,bX,D,x,d7,b7,tu,gj] [1,iV,5372654,350,1008467,oC,4750840,1793259,ja,lo,242420,2017084,2801826,qY],p [ci,c,e,b,q,d,bX,D,bl,x,d7,b7,tu,dx] [18,2714868,28268005,18152406,90013324932,153635937,54985601,6662466,5717391,18154206,4363560,13437948,55987634,22706939],p [ci,c,r,e,b,y,b8,i,x,bA,d7,b7,q4,dV] [9,1357434,24534409,953063,9076203,5660433,3331233,10478898,-451882,qY,2181780,6718974,3783115,45006662466],p [ci,c,r,e,b,q,j,b8,i,x,d7,b7,q4,ee] [6,904956,6229994,10761654,6050802,ro,1886811,rb,10759554,2239808,1454520,4479316,3792608,3811594],p [ci,c,e,b,q,j,b8,i,x,bA,d7,b7,q4,dx] [18,2714868,41537956,18152406,90007664499,5660433,6662466,41715650,-903764,3811594,4363560,13437948,7566230,9436988],p [ci,c,r,e,b,q,j,M,i,bl,bA,d7,b7,ih] [30,4524780,62762626,22195614,30254010,150012774165,9434055,1355646,53797770,451882,6051402,7272600,22396580,12459756],p [ci,r,t,b,f,d,j,D,i,bl,x,I,fu,cV] [3,8253404,1399650,2298141,727260,ro,x9,1110411,2297391,150224,450672,393249,-152180,-452478],p [ci,r,t,b,f,d,j,D,i,bl,x,I,dY,cW] [3,8253404,1399650,2298141,727260,ro,x9,1110411,2297391,150224,450672,393249,-1354,iV],p [ci,r,t,b,f,d,j,D,bQ,i,bl,x,I,ik] [3,8253404,1399650,2298141,727260,ro,x9,1110411,300298,2297391,150224,450672,393249,152180],p [tv,h,r,U,b,f,q,d,g,bq,bS,ba,c,A] [1,fO,3100984,942533,14553265,hH,20,10009989729,b4,7322480,600,-320697,fd,f2],p [tv,h,ii,r,w,bk,b,q,d,g,bq,b5,y2,tr] [4,ec,e5,30297296,6898864,3451832,oH,80,40011717260,bc,15169092,j9,1345455,ea],p [tv,h,ii,t,w,b,f,q,d,g,b6,eN,d0,q2] [4,ec,e5,25524588,8633804,39796768,25317556,80,39981379076,bc,16885984,1732123,ea,43938480],p [tv,h,ii,e,b,q,d,g,y,b6,eN,d0,jQ,q3] [4,ec,e5,42001308,oH,80,40015123404,bc,33744328,16885984,1732123,ea,j9,50635112],p [d8,h,e,t,b,f,q,d,g,bq,b5,ba,c,A] [2,dh,96669271,2402,375626135,601,de,20055884032,bs,55883431,78956763,-67419346,di,dg],p [d8,h,e,t,b,f,d,g,bq,b5,ba,c,bg,tw] [2,dh,96669271,2402,375626135,601,20055884032,bs,55883431,78956763,-67419346,di,de,dg],p [d8,h,bT,r,e,bk,b,q,d,g,bq,b5,il,eO] [2,dh,di,1,tb,1201,fg,de,20055880428,bs,55881629,i7,lf,dg],p [d8,h,bT,r,e,bk,b,d,g,bq,b5,il,bg,tw] [2,dh,di,1,tb,1201,fg,20055880428,bs,55881629,i7,lf,de,dg],p [d8,h,bT,r,e,bk,b,q,d,g,bq,b5,A5,tw] [2,dh,di,1,tb,1201,fg,de,20055880428,bs,55881629,i7,iZ,dg]]
@[reducible] def c13:List FQ.C:=[p [d8,h,bT,l,e,b,f,q,jO,eP,eO,ft,z,dW] [4,t2,t5,142530904,208721164,735869648,15383824,ry,111765660,1923053,fl,127149484,477825484,bc],p [d8,h,bT,e,eQ,b,q,W,g,eP,eO,ft,z,A2] [4,t2,t5,193337340,qP,751253472,ry,r3,rO,5769009,fl,xp,539360780,157914728],p [d8,h,bT,r,e,b,q,W,g,eP,eO,ft,z,cF] [2,dh,di,1202,175627236,fg,de,h0,hJ,lf,dg,134841396,xq,i7],p [d8,h,bT,t,b,f,q,W,g,b6,eP,eO,eM,jM] [2,dh,di,486094664,220393021,155233715,de,h0,hJ,134840194,16855212,dg,211116545,175626034],p [d8,h,bT,e,b,q,W,g,b6,eP,eO,z,eM,y8] [2,dh,di,310467430,fg,de,h0,hJ,134840194,16855212,dg,134840196,rO,134841396],p [d8,h,bT,e,b,q,W,eP,eO,q2,b3,q1,bh,ed] [1,cQ,d3,87813618,xg,d4,b4,8427606,d2,61651764,134840195,33710349,hJ,67420097],p [d8,h,bT,e,b,q,d,g,eP,eO,ft,jQ,q3,z] [4,t2,t5,351254472,751253472,ry,39888234340,bc,-33709673,fl,xp,qP,2404,539358376],p [d8,h,bT,r,e,b,q,W,eP,eO,jQ,b3,bh,Jf] [2,dh,di,1202,175627236,fg,de,bs,lf,dg,i7,xq,rO,134841396],p [d8,h,bT,e,b,f,d,g,b6,bG,bS,eP,bg,tw] [1,cQ,d3,87813017,182044134,5769234,h0,b4,67420097,22171581,33710649,8427606,d4,d2],p [d8,h,bT,e,b,f,q,d,g,b6,bG,bS,Jg,Jh] [1,cQ,d3,87813017,182044134,5769234,d4,h0,b4,67420097,22171581,33710649,8427606,d2],p [bt,c,b,bb,bv,d,j,jO,cj,i,d5,z,jL] [1,ch,dv,cc,20217726,10043745236,bZ,jg,50,10927495,e8,124547221,36187516],p [bt,c,l,t,U,f,d,j,cj,jM,h4,eJ,yu] [1,ch,fs,18945180,rm,e8,ep,bZ,50,jf,cc,lZ,32106924],p [bt,c,l,U,f,d,j,cj,d5,z,h4,eJ,A6] [1,ch,fs,ta,gF,ep,bZ,50,18941475,56820720,cc,9469485,5776026],p [bt,c,l,t,w,U,f,jS,d,j,M,cj,ih,ie] [1,ch,fs,65257584,46312404,rm,e8,14205480,ep,bZ,14205480,50,11317592,jf],p [bt,c,l,t,U,f,bb,d,j,cj,jM,ih,yu] [1,ch,fs,18945180,rm,e8,14205480,ep,bZ,50,jf,11317592,60517884],p [bt,c,l,b,bb,d,j,cj,d5,z,dF,A6,q0] [1,ch,25260021,dv,cc,ep,bZ,50,e8,hu,jg,28399503,cO],p [bt,c,t,w,U,f,jS,d,j,M,cj,i,jM,dG] [1,ch,53939992,21649859,rm,e8,cc,ep,bZ,cc,50,13344953,jf,22635184],p [bt,c,l,e,b,bb,d,j,cj,d5,z,y8,q0] [1,ch,25260021,28399503,dv,cc,ep,bZ,50,e8,hu,jg,cO],p [bt,c,l,e,U,f,bb,d,j,cj,d5,z,dG] [1,ch,5596522,250,ta,gF,cc,ep,bZ,50,18941475,56820720,3693709],p [bt,c,l,e,b,q,d,cj,b3,A7,q1,cn,zC] [1,ch,fs,rY,dv,bZ,cO,50,hu,lZ,e8,cc,jf],p [bt,c,l,e,b,q,d,cj,b3,A7,cn,jQ,Ji] [1,ch,fs,rY,dv,bZ,cO,50,hu,lZ,cc,e8,jg],p [bt,c,w,U,f,q,d,cj,i,b3,cn,yj,dG] [1,ch,12986195,rm,e8,bZ,cO,50,19120729,-51052104,cc,jf,lZ],p [bt,c,l,e,b,q,d,cj,b3,cn,ty,q0,y9] [1,ch,r0,rY,dv,bZ,cO,50,hu,cc,77931972,lp,19302487],p [bt,c,l,w,b,q,d,cj,d5,b3,cn,q0,A8] [1,ch,r0,5151719,dv,bZ,cO,50,77931972,130322997,cc,lp,gF],p [bt,c,l,e,b,q,d,cj,b3,q1,cn,ty,y9] [1,ch,fs,rY,dv,bZ,cO,50,hu,lp,cc,47349930,14205480],p [bt,c,l,e,b,q,d,cj,b3,cn,zn,A9,y9] [1,ch,r0,rY,dv,bZ,cO,50,hu,cc,77931972,lp,19302487],p [bt,c,l,w,b,q,d,cj,d5,b3,cn,A9,A8] [1,ch,r0,5151719,dv,bZ,cO,50,77931972,130322997,cc,lp,gF],p [bt,c,e,b,q,d,cj,i,b3,q1,cn,Jj,Jk] [1,ch,91900982,dv,bZ,cO,50,19120729,116353987,e8,cc,lZ,jf],p [bt,c,l,e,b,q,d,cj,d5,b3,cn,Jl,Jm] [1,ch,r0,34175279,dv,bZ,cO,50,e8,hu,cc,jg,lp],p [bt,c,e,U,f,q,d,cj,i,d5,b3,cn,Jn] [1,ch,5955280,ta,gF,bZ,cO,50,179254,18941475,56641466,cc,9469485],p [bt,U,f,d,j,M,gk,cj,i,x,z,jT,Jo,Jp] [4,73184974,116895954,40017672952,19976896896,11551552,37890356,60993660,15855870,-11551552,58459178,24537747,53016794,27408422],p [bt,l,e,f,d,j,gk,cj,bJ,x,z,jT,Ab,cn] [2,18091308,102827834,20877182,20008836476,9988448448,18945178,19923586,489154,-489154,185484088,28166383,92254090,5775776]]
@[reducible] def c14:List FQ.C:=[p [bt,l,U,f,d,j,M,gk,cj,x,z,jT,Ab,ef] [1,fs,16974921,27902666,ep,bZ,8854326,ch,27181291,-8854326,23864052,9778317,3078300,5966438],p [bt,c,r,b,d,M,i,bl,x,bA,z,bM,bD,dV] [3,28417767,44800136,32783235,ow,t9,24118821,970910,-5750934,ow,382305327,58990497,176251822,qI],p [bt,c,e,b,q,d,M,bl,x,z,bM,bD,ee,gl] [9,85253301,161300191,98349705,44948018016,143728110,25990992,146640840,557659638,1192372661,176971491,528755466,116828327,26899783],p [bt,c,e,b,q,d,M,bl,x,bA,z,bM,bD,dx] [9,85253301,65481451,98349705,44948018016,143728110,25990992,2912730,-17252802,143728110,1288191401,176971491,528755466,68918957],p [bt,c,b,q,d,M,i,bl,x,bA,z,bM,bD,ya] [1,ch,dv,bZ,cO,cc,8039607,18990360,54083192,4769756,127435109,gF,51283918,11200034],p [bt,c,b,q,d,M,i,x,bA,z,bM,bD,yb,eg] [1,ch,dv,4986628080,cO,cc,15635751,-2887888,12365900,119838965,gF,58880062,194182,3798072],p [bt,c,b,q,d,M,i,x,bA,z,bM,bD,q5,eg] [2,18945178,21855490,9973450342,31939580,5775776,31077320,-5775776,24828891,239872112,jg,117760124,388364,7499053],p [bt,c,e,b,q,d,M,x,z,bM,bD,h5,q5,Ac] [3,28417767,199760297,32783235,qI,ow,t9,233795916,397133917,58990497,467591682,fs,437009790,242459580],p [bt,c,b,q,d,M,i,x,bA,z,bM,bD,Ad,xU] [3,28417767,32783235,qI,ow,t9,99109351,-16453990,63490022,307314797,92590599,221051958,7790326,67200204],p [bt,c,r,b,q,d,M,i,x,bA,z,bM,bD,q6] [1,ch,15580652,dv,bZ,cO,cc,7068697,-2887888,cO,128406019,19178044,58103334,970910],p [bt,l,U,f,d,j,M,bl,bJ,x,I,z,yc,cV] [1,356875,10179823,18219430,ep,bZ,cc,7489287,1444069,18135904,805571,53598436,-3157979,-9472589],p [bt,U,f,d,j,M,bl,bJ,x,I,z,yd,cW,Js] [12,122157876,218633160,120053018856,59930690688,34654656,90942069,17328828,220842723,6454977,656028732,2135858,37890356,3211875],p [bt,l,U,f,d,j,M,gk,bl,bJ,x,I,z,ye] [1,356875,10179823,18219430,ep,bZ,cc,6314610,7489287,1444069,18135904,805571,53598436,3157979],p [bt,e,U,f,q,d,gk,i,x,b3,cm,cn,jT,Ae] [6,149395742,80824835,146391305,29965345344,95818740,56835534,86321669,28417917,140961407,28417917,17327328,28410311,142063055],p [bt,c,l,e,b,q,d,x,I,b3,cm,cn,bM,bD] [3,28417767,27870693,72670829,32783235,qI,ow,88125986,145669930,-176255572,88125986,t9,58990497,176251822],p [bt,l,e,U,f,q,d,x,I,b3,cm,cn,yc,cV] [1,fs,8933356,ta,gF,bZ,cO,3157330,15784145,-6315860,3157330,cc,-3157979,-9472589],p [bt,e,U,f,q,d,i,x,b3,cm,cn,yd,cW,Jt] [3,188339115,26207262,58990497,qI,ow,114186612,56824425,56275548,56824425,t9,94703522,ch,142057305],p [bt,l,e,U,f,q,d,gk,x,I,b3,cm,cn,ye] [1,fs,8933356,ta,gF,bZ,cO,6314610,3157330,15784145,-6315860,3157330,cc,3157979],p [bR,c,e,bk,U,f,d,j,q7,D,cj,i,d5] [2,gw,126003010,92897195,xm,lQ,20133187840,f0,12729568,dD,100,138732076,215793255],p [bR,t,U,f,d,j,b8,gk,cj,bJ,x,jT,Ju,Jv] [6,436209692,940693064,850975442,60361374816,rp,qR,rt,314352726,8076831,8075325,213101480,932216774,386084355],p [bR,r,e,t,U,f,d,j,b8,gk,cj,x,jT,Ae] [2,312533776,5384554,141813528,309974652,285453332,lP,f0,dD,gw,99399688,dD,70136401,186531268],p [bR,c,e,U,d,y,b8,i,x,I,bA,bM,bD,dV] [6,rt,1349443246,73563960,1239976656,943210464,qR,1333289584,qR,180874838,477641030,645950793,1942868132,rp],p [bR,c,h,U,q,d,D,x,bM,bD,ee,gl,z,Jx] [8,440670768,2617858330,98085280,40043072416,395688256,21536208,414558931,861267724,829117462,1308928161,1723489100,2276510100,2642060071],p [bR,c,r,e,U,q,d,D,x,bM,bD,ee,z,Jy] [2,gw,16312340,861744550,24521320,f0,ia,dD,430872024,lQ,861743948,430872024,xK,321181856],p [bR,c,e,U,q,d,D,i,x,I,bM,bD,b3,cm] [6,rt,1349443246,73563960,rp,xt,qR,378007524,971434216,1613797928,645950793,1942868132,-3833199836,971434216],p [bR,c,e,U,q,d,b8,x,bM,bD,dx,z,yf,gl] [18,991509228,5284120142,220691880,90096912936,890298576,48456468,2914302648,xh,5828604396,3605603380,7764207796,1975547604,4841393784],p [bR,c,e,U,q,d,b8,bl,x,bA,bM,bD,z,jN] [6,rt,16153662,73563960,rp,xt,qR,xy,1101401184,xt,645950793,1942868132,2999999400,1333289584],p [bR,c,U,q,d,b8,x,bA,bM,bD,dx,z,eg,Jz] [50,2754192300,613033000,245502969226,2473051600,x8,x8,1898683293,5382923275,17396400020,2315809762,27315804762,2383116687,1808748380],p [bR,c,e,U,q,d,D,bl,x,bM,bD,dx,z,tu] [18,991509228,2863423250,220691880,90096912936,890298576,48456468,2420696892,7755696432,xh,5828604396,1184906488,10184904688,493605756],p [bR,c,e,U,q,d,b8,x,bM,bD,dx,z,q4,gl] [18,991509228,5284120142,220691880,90096912936,890298576,48456468,2914302648,xh,5828604396,3605603380,7764207796,1975547604,4841393784],p [bR,c,U,q,d,b8,x,bA,bM,bD,dx,z,yb,eg] [50,2754192300,613033000,244779469874,2473051600,x8,x8,1536933617,5382923275,17396400020,2677559438,27677554438,1808748380,2744866363],p [bR,c,e,U,q,d,b8,x,bA,bM,bD,dx,z,JA] [54,2974527684,7783370786,662075640,270290738808,2670895728,145369404,-939879624,4841393784,5813557137,17485813188,4361618428,31361613028,1085249028]]
@[reducible] def c15:List FQ.C:=[p [bR,c,U,q,d,b8,i,bl,x,bA,bM,bD,z,JB] [4,220335384,49042640,20021536208,xi,10768104,1338674138,690980866,2083710702,xi,1105355485,2194874252,661325462,1349443246],p [bR,c,U,q,d,i,x,bD,tt,eg,z,ef,tz,ya] [4,220335384,49042640,19436164948,xi,325310310,-300603889,569534542,300603889,292685630,1674689290,10768104,861267724,227298595],p [bR,c,U,q,d,b8,x,bA,bD,h5,z,tz,JC,JD] [5,275419230,61303300,25026920260,247305160,13460130,13460130,212863067,878372278,545023020,1954976480,1076584655,2341359371,2375801464],p [bR,c,U,q,d,b8,i,x,bM,bD,eg,z,tz,JE] [4,220335384,49042640,19428986212,xi,10768104,350435886,10768104,314961361,1206636000,296274998,1649563714,231345002,98430870],p [bR,c,r,e,U,q,d,b8,x,bD,eg,z,JG,q6] [9,495754614,567011286,1243994761,110345940,44295926264,445149288,24228234,58670327,1622400612,376265102,4499999100,34442093,xh],p [bR,c,U,q,d,i,bl,bA,bM,bD,q4,z,ih,ya] [40,2203353840,490426400,200215362080,1978441280,4000184491,1333398177,3446976192,4306338620,8454310060,4000194531,15999811509,107681040,6747216230],p [bR,c,r,e,U,q,d,b8,x,bM,bD,z,eg,q6] [2,gw,126002508,169290102,24521320,9812923976,ia,dD,dD,34442093,406456260,xK,ia,xy],p [bR,c,U,q,d,b8,x,bA,bM,bD,h5,z,yb,jN] [10,550838460,122606600,50053840520,494610320,26920260,26920260,856359996,1076584655,3479280004,13461385,4986537615,xy,2744866363],p [bR,c,U,q,d,b8,i,x,bA,bM,bD,z,q5,eg] [20,1101676920,245213200,97738025738,989220640,53840520,2315809762,53840520,527892341,2153169310,6958560008,7684188238,723499352,1184827651],p [bR,c,U,q,d,i,x,bA,bM,bD,z,Ad,JH,xU] [12,661006152,147127920,60064608624,593532384,4707003280,-658676554,1975494116,3316066455,6584622756,1292995520,658676554,32304312,4048329738],p [bR,c,r,e,U,q,d,x,bM,bD,z,JI,q5,Ac] [2,gw,126002508,861744550,24521320,f0,ia,861744048,lQ,1723487996,xK,dD,1613797928,861744048],p [bR,c,r,e,U,q,d,b8,x,bA,bM,bD,z,q6] [2,gw,323846636,367134230,24521320,f0,ia,dD,dD,ia,34442093,406456260,xK,xy],p [bR,r,e,t,U,f,d,j,D,bl,x,I,yc,cV] [2,162724672,502,283774976,xm,lQ,lP,f0,dD,36722164,110166492,105626763,-36723464,-110167692],p [bR,r,e,t,U,f,d,j,D,bl,x,I,yd,cW] [2,162724672,502,283774976,xm,lQ,lP,f0,dD,36722164,110166492,105626763,-900,36722564],p [bR,r,e,t,U,f,d,j,D,gk,bl,x,I,ye] [2,162724672,502,283774976,xm,lQ,lP,f0,dD,73444228,36722164,110166492,105626763,36723464]]
@[reducible] def c16:List FQ.C:=[p [d6,h,t,b,f,q,W,g,b6,b5,ba,c,A,q8,q9] [1,gu,4709234,9184452,815648,20,rI,qw,4715604,3084658,3991851,hG,hX,6169816,3084908],p [d6,h,bT,b,f,q,W,g,d0,ft,jP,jU,dF,JJ,z] [4,fY,eI,39999700,700,80,hB,ot,ew,31201048,6427409,11061654,11062654,11061654,37750312],p [d6,h,bT,l,t,b,f,q,W,g,b6,gh,d0,q8,q9] [12,fI,fT,49354528,19494912,97874792,hE,bw,59986384440,13615560,44248616,16457941,ga,98715056,jo],p [bK,bm,t,w,b,f,c,d,g,cG,bg,i,gh,jV,tA] [12,fT,68852440,64801104,97874792,hE,bw,lx,br,fI,78445400,28805040,16457941,ga,jo],p [bK,bm,t,b,f,c,d,g,cG,bg,i,fv,tB,jW,tC] [12,fT,19494912,97874792,hE,bw,lx,br,fI,13644296,44248616,33913952,15443576,364579,ga],p [bK,h,t,w,b,f,c,d,g,i,B,bU,cX,im,Af] [1,gu,13963958,5400092,6099669,3900431,20,9997730740,b4,2400420,3991601,2760486,hG,hX,eF],p [bK,h,eL,b,f,c,bv,d,g,i,B,bV,bU,io,tD] [9,9642132,5457676,84321446,5679454,180,22498034,89979576660,45000000000,44101814,-1093737,9062436,24844374,2193840,535653],p [bK,h,bm,b,f,c,W,g,i,bU,cv,eh,JN,z,JO] [1,gu,hG,8799715,1200385,20,rI,qw,2400420,2760486,130489,hX,1930447,2236318,3469645],p [dX,h,e,b,q,W,ba,c,A,jU,b3,Ag,bh,ed,eK] [1,cZ,rf,e6,20,b4,-17490514,dC,dA,db,30632811,db,rL,15316406,25620804],p [dX,h,w,b,q,W,g,JP,b6,b5,ba,c,A,q8,q9] [8,17164280,31391004,259646368,160,39986479557,13520443,4354926,35745938,86785310,9652822,3829112,953552,67146550,31395812],p [bB,bm,l,w,b,f,c,d,g,y,cG,bg,gh,jV,tA] [3,dL,lB,gM,dT,db,60,xx,bj,12100361,g6,40652501,8500171,dP,fR],p [bB,bm,w,b,f,c,d,g,y,cG,i,fv,tB,jW,tC] [3,dL,11541778,dT,db,60,30022404159,bj,je,g6,1697680,10034343,15309079,238138,dP],p [bB,h,l,t,w,f,c,d,g,B,bU,cX,im,yg,Af] [1,cZ,54131719,161645919,62455546,e6,20,jJ,b4,57724876,5490316,dC,dA,49594586,dT],p [bB,h,w,b,f,c,d,g,y,i,B,bU,cX,im,y3] [3,g6,1507435,dT,db,60,30022404159,bj,je,11732023,iH,16470948,dL,dP,fR],p [bB,h,bk,b,c,bv,d,g,B,bd,bU,io,tD,z,dF] [1,cZ,1294757,e6,20,rH,jJ,b4,661036,818682,5490316,dC,dA,27358083,7847752],p [bB,h,l,t,w,b,f,c,d,g,B,bU,io,tD,tF] [1,cZ,rH,12862161,12860960,24797293,7658503,20,jJ,b4,8130290,5490316,dC,dA,er],p [bB,h,w,b,f,c,W,i,B,bU,io,tD,b3,bh,dG] [3,g6,1507435,dT,db,60,bj,11732023,iH,16470948,dL,dP,je,15039624,fR],p [bB,h,bm,w,b,f,c,d,g,y,i,bU,cv,eh,jX] [3,g6,dL,1507435,dT,db,60,30022404159,bj,je,11732023,16470948,-238138,dP,fR],p [gi,h,e,b,q,W,ba,c,A,jU,b3,Ag,bh,ed,eK] [1,j7,rf,e6,20,b4,-16915834,336105,143634,gZ,30632811,gZ,5383941,5032273,25250071],p [gi,h,w,b,q,W,g,bq,b5,bG,ba,c,A,q8,q9] [2,jp,14954038,g8,40,9997905721,2094279,3289662,6774884,13091246,14082148,jv,hK,14956440,7478220],p [bE,co,l,w,b,f,c,d,g,y,dI,cd,eN,jY,tA] [12,gO,60386676,154331520,349737292,oj,bw,119989725880,br,54333172,gJ,171863944,32127911,gD,104339552],p [bE,co,w,b,f,c,d,g,y,dI,i,fv,ip,jW,tH] [12,gO,42854252,349737292,oj,bw,120094065432,br,158672724,gJ,7137716,36815160,67524392,1082177,gD],p [bE,h,w,b,f,c,d,g,y,i,B,cp,cY,iq,jZ] [3,t0,1509773,oP,gZ,60,30023516358,bj,oi,10988219,iC,16960176,ho,hR,26084888],p [bE,h,bk,b,c,bv,d,g,B,bd,cp,ir,qa,z,dF] [1,j7,1170400,e6,20,5032223,tc,b4,494250,818682,5653392,336105,143634,27358083,7477019],p [bE,h,l,t,w,b,f,c,d,g,B,cp,ir,qa,tF] [1,j7,5032223,12862161,12860960,24797293,7658503,20,tc,b4,8334237,5653392,336105,143634,lA],p [bE,h,w,b,f,c,W,i,B,cp,ir,qa,b3,bh,dG] [3,t0,1509773,oP,gZ,60,bj,10988219,iC,16960176,ho,hR,oi,16151823,26084888],p [bE,h,co,w,b,f,c,d,g,y,i,cp,dZ,qb,it] [12,gJ,gO,6039092,349737292,oj,bw,120094065432,br,158672724,43952876,67840704,iC,gD,104339552],p [h6,h,e,t,b,q,d,g,bq,b5,bG,ba,c,A,o] [1,594662,5595646,1201,qO,681746,10002278893,b4,2278893,10006069,601,-6043088,123867,247734,297179],p [h7,h,e,t,b,q,d,g,bq,b5,bG,ba,c,A,o] [1,594707,5595596,1199,qO,742901,10002278842,b4,2278842,10006120,600,-6043098,123862,247752,297170],p [h8,h,e,t,b,f,q,d,g,bq,b5,ba,c,A,o] [2,6524630,64618479,2402,125552425,601,7484560,20025012602,bs,25012001,109828193,-66331924,1359278,2718554,3262266],p [h9,h,e,t,b,f,q,d,g,bq,b5,ba,c,A,o] [1,iU,32309249,1199,62776213,300,hQ,10012506309,b4,12506009,54914088,-33165965,jw,iS,iY],p [ci,c,t,b,q,j,b8,i,x,d7,b7,eg,yh,JQ,ij] [102,15384252,800288276,102863634,509856944669,32075787,37753974,983200694,116451634,107229785,605873152,93243746,15739532,15739532,464575390]]
@[reducible] def c17:List FQ.C:=[p [bC,co,l,w,b,f,c,d,g,y,dI,cd,eN,jY,tA] [4,e5,16885784,25519788,54442928,10671396,80,40014439128,bc,33060052,ec,47886528,9055203,ea,29292320],p [bC,co,U,b,f,c,d,g,y,dI,i,fv,ip,jW,tH] [4,e5,5480956,59923884,10671396,80,40038250492,bc,56871416,ec,1708424,10698112,18594208,321297,ea],p [bC,h,U,b,f,c,d,g,i,B,cp,cY,iq,jZ,JR] [5,10779110,8680509,65190843,24882571,100,49976723845,dB,27051496,-13149811,24151750,1546810,598825,48158726,34629978],p [bC,h,e,b,c,d,g,y,i,B,cp,cY,iq,jZ,JS] [1,fO,6712616,16278581,20,10020227340,b4,24882571,433785,2346552,4830350,fd,f2,4655231,8003547],p [bC,h,bk,eL,b,c,bv,d,g,i,B,cp,ir,qa,z] [2,oq,85987,hH,32557162,40,11892324,r5,bs,3449432,-642594,9660700,618724,239530,47183280],p [bC,h,e,b,f,c,W,i,B,cp,ir,qa,b3,bh,dG] [1,fO,4044767,qC,hH,20,b4,3101634,iE,4830350,fd,f2,11543326,4655231,7323080],p [bC,h,co,r,e,b,f,c,d,g,cp,dZ,qb,it,z] [4,ec,e5,12406536,3772532,54442928,10671396,80,39981379076,bc,19321400,iE,ea,29292320,58579840],p [bC,h,co,l,w,b,c,d,g,y,I,ck,cp,fw,Ai] [12,25869864,3712344,37264088,20696592,195342972,bw,119976999292,br,32862064,62559404,6696632,84750728,qU,1437180],p [bC,h,co,l,w,b,c,d,g,y,I,ck,cp,tH,qc] [12,25869864,3712344,37264088,20696592,195342972,bw,119976999292,br,32862064,62559404,6696632,84750728,1437180,qU],p [d8,h,bT,l,e,b,f,q,W,g,eP,eO,z,q8,q9] [2,dh,di,134840194,122988192,349307214,26319522,de,h0,hJ,37405800,dg,164402302,164404704,82202352],p [bF,bm,l,e,eQ,b,f,c,d,g,y,cG,bg,Aj,dn] [1,d3,fZ,20392920,22172256,182044359,5769009,d4,10083822744,b4,111764159,cQ,55043030,d2,33710424],p [bF,bm,l,e,b,f,c,d,g,y,cG,bg,jW,dy,dn] [1,d3,fZ,20392920,hx,ht,d4,lm,b4,oO,cQ,69824534,1847688,d2,41101176],p [bF,l,e,b,f,c,d,g,y,cG,fv,tB,l0,A,dy] [1,15513804,61494096,hx,ht,d4,lm,b4,oO,cQ,12377818,28723358,-1847688,d3,d2],p [bF,bm,l,e,b,c,d,g,y,cG,fv,tB,eR,yk,dy] [2,di,57347130,175627236,fg,de,20213797560,bs,xq,dh,24755636,31127194,i7,iZ,dg],p [bF,h,l,e,b,f,c,d,g,y,B,bU,cX,yl,y3] [1,cQ,3135986,61494096,hx,ht,d4,lm,b4,oO,qt,rq,d3,d2,41101176],p [bF,h,e,bk,b,c,bv,d,g,B,bU,io,ym,z,cF] [1,cQ,87813618,23183536,xg,d4,fZ,h0,b4,-33710274,rq,d3,d2,134840195,39479283],p [bF,h,l,t,U,b,f,c,d,g,bd,bU,io,ym,eM] [1,cQ,fZ,1201,3537708,174495939,iZ,d4,h0,b4,16855212,rq,d3,d2,61651764],p [bF,h,l,e,b,c,W,B,bU,io,ym,b3,bh,dG,ty] [1,cQ,16295747,87813618,xg,d4,b4,5769009,rq,d3,d2,134840195,hJ,hJ,39479283],p [bF,h,bm,l,e,b,f,c,d,g,y,bU,cv,eS,jX] [1,cQ,d3,3135986,61494096,hx,ht,d4,lm,b4,oO,rq,-1847688,d2,41101176],p [bF,h,bm,l,e,b,c,d,g,y,I,ck,bU,qd,dy] [2,dh,di,80782412,tb,fg,de,19974882416,bs,30765246,59728786,3845956,79643552,iZ,dg],p [bF,h,bm,l,e,b,c,d,g,y,I,ck,bU,dy,tI] [2,dh,di,80782412,tb,fg,de,19974882416,bs,30765246,59728786,3845956,79643552,dg,iZ],p [bt,c,b,q,d,M,i,x,bA,z,bM,bD,yh,Ak,q5] [7,66308123,76494215,34959569568,111788530,20215216,626205277,17280049,195637387,322117735,287625553,817109296,7499053,7499053,8858327],p [bR,c,l,U,q,d,b8,bl,x,bD,z,JT,JU,JW,tz] [9,495754614,5543933471,110345940,45048456468,445149288,24228234,1171246963,5581091697,6477195092,8141094960,182054793,3863670504,364109586,9220044099],p [bR,c,t,U,q,d,b8,i,x,bA,bM,bD,yh,Ak,q6] [11,605922306,17010583578,134867260,55059224572,544071352,29612286,22510582478,1757064451,3998975682,6235514089,19510031080,345490433,345490433,3717075383]]
@[reducible] def c18:List FQ.C:=[p [d6,h,t,b,q,W,g,yn,b6,b5,ba,c,A,jU,eJ,yo] [1,gu,2262290,qu,20,rI,qw,1631296,3899956,3900306,-5440557,hG,hX,1631296,5531852,1631296],p [bK,bm,t,w,b,f,c,d,g,bu,cG,bg,i,jV,dn,ha] [5,1218800,39649614,18779637,38040889,11959611,100,50013316169,dB,8220823,5356740,21724486,12002100,297585,6864265,8220823],p [bK,bm,t,w,N,b,f,c,d,g,cG,bg,i,gh,jV,ha] [20,4875200,131206576,58644312,jo,146672144,53329856,400,ze,cg,21426960,64932296,48008400,6864265,1190340,jo],p [bK,h,t,w,b,f,c,d,g,bg,i,B,A,yp,tJ,cl] [3,o9,17213110,16200276,j6,gP,60,o3,bj,16397306,7201260,lh,i2,eF,hy,eF],p [bK,h,t,w,b,f,c,d,g,bg,i,B,yq,cX,eS,cl] [3,o9,17213110,16200276,j6,gP,60,o3,bj,16397306,7201260,lh,eF,i2,hy,eF],p [bK,h,w,b,f,c,d,g,bg,i,B,yr,cX,im,cl,Al] [2,2142696,10800184,19181317,818883,40,hB,bs,22406944,4800840,-5980756,6981979,487520,119034,6981979,8606555],p [bK,t,bk,b,f,c,bv,d,g,i,B,gm,l1,fx,cl,cH] [3,8121798,1982348,j6,gP,60,7108964,o3,bj,14310224,lh,i2,1428726,hy,1624035,-3214044],p [bK,l,t,b,f,c,d,g,i,B,gm,fx,cl,e0,cI,ys] [3,16200276,17213110,j6,gP,60,o3,bj,23401536,lh,i2,hy,eF,-357378,gu,4545656],p [bK,eL,b,f,c,bv,d,g,i,B,bV,fx,e0,cI,dp,dq] [9,5457676,84321446,5679454,180,22498034,89979576660,45000000000,44101814,-1093737,9062436,535653,-1072134,o9,2193840,2678265],p [bK,t,bk,b,f,c,bv,d,g,cG,i,B,gm,fx,cl,l2] [3,8121798,1982348,j6,gP,60,7108964,o3,bj,1785318,14310224,lh,i2,hy,1624035,1428726],p [bK,h,t,w,f,c,d,g,bg,i,ce,dH,b2,l0,A,qe] [12,fI,312279024,63960840,21846320,bw,lx,br,65029048,77882480,49077440,97314616,-49077440,24034097,fT,ga],p [bK,h,bm,t,w,b,f,c,d,g,bg,i,ce,b2,iu,Am] [20,21426960,4875200,131206576,9286784,97314616,3972328,400,ze,cg,43505336,97365928,jo,qs,7618623,1190340],p [bK,h,t,w,b,f,c,d,g,bg,i,ce,b2,qf,A,eS] [20,21426960,131206576,9286784,97314616,3972328,400,ze,cg,43505336,97365928,jo,qs,7618623,4875200,1190340],p [bK,h,bm,t,w,b,f,c,bu,i,b2,bU,cv,eh,iv,dW] [12,fI,fT,46726032,21494936,94849112,25152088,bw,9077040,28805040,-9077040,14971752,1148261,ga,34229128,br],p [bK,h,bm,e,b,c,d,g,b2,bU,cv,eh,iv,yt,z,qg] [4,fY,eI,1400,ol,80,xA,bc,hE,55294760,-3809261,ew,62931536,hE,37753112,9601680],p [bK,h,bm,e,t,b,c,d,g,i,b2,bU,cv,eh,yt,jX] [4,fY,eI,62932936,25178424,ol,80,xA,bc,62931536,hE,55294760,-3809261,ew,hE,53329856],p [bK,h,bm,w,b,f,c,W,bg,i,b2,cv,eh,b3,l3,bh] [20,21426960,4875200,58644312,146672144,53329856,400,cg,43505336,48008400,qs,7618623,1190340,-131206576,qs,45385200],p [bK,h,bm,l,t,U,b,f,c,W,g,bg,b2,cv,eh,JZ] [4,fY,eI,89113376,74011312,18155480,17875392,40280488,80,hB,ot,87673112,qs,16330983,ew,jo],p [bK,h,t,w,b,c,d,g,i,cw,b2,I,bU,eT,A,yv] [12,fI,62040168,24520616,x0,bw,lx,br,41854408,13049368,39148104,27231120,59224568,-11427783,fT,ga],p [bK,h,bm,t,w,b,c,d,g,i,cw,b2,I,bU,qd,An] [12,fI,fT,62040168,24520616,x0,bw,lx,br,41854408,13049368,39148104,27231120,59224568,11427783,ga],p [bK,h,bm,t,w,b,c,d,g,i,cw,b2,I,bU,tC,tI] [12,fI,fT,62040168,24520616,x0,bw,lx,br,41854408,13049368,39148104,27231120,59224568,ga,11427783],p [bK,bm,t,w,N,b,c,d,g,i,cw,ce,b2,yw,cH,dy] [4,eI,15575243,3094524,729259,24763356,80,xA,bc,19759743,2539541,7618522,-729158,-4859928,-4285392,ew],p [bK,bm,t,w,N,b,c,d,g,i,cw,ce,b2,e0,cI,dy] [4,eI,15575243,3094524,729259,24763356,80,xA,bc,19759743,2539541,7618522,-729158,-3431464,1428464,ew],p [bK,bm,t,w,b,c,d,g,i,cw,ce,b2,I,yx,l2,dy] [2,487520,10340028,1547262,12381678,40,hB,bs,9515242,905141,3809261,-1093838,729259,hK,2142696,119034],p [dX,h,b,q,W,g,yn,b6,b5,ba,c,A,jU,eJ,z,yo] [1,cZ,e6,20,xD,2506604,1417572,6430180,8886226,-8604288,dC,dA,1417572,7848352,6430179,1417572],p [bB,bm,l,t,w,b,f,c,d,g,bu,cG,bg,jV,dn,ha] [1,dC,rH,416189,9523728,27908786,4547010,20,10004998488,b4,3337232,cZ,9101191,dA,2885754,3337232],p [bB,bm,l,w,N,b,f,c,d,g,bu,cG,bg,gh,jV,ha] [10,4786390,45371330,77922756,27247922,xr,51241608,200,wU,cz,23438922,21455350,67925878,7214385,1191940,50686844],p [bB,h,l,w,b,f,c,d,g,y,bg,B,A,yp,tJ,cl] [3,g6,lB,gM,dT,db,60,xx,bj,12100361,34215896,iH,dL,er,dP,er],p [bB,h,l,w,b,f,c,d,g,y,bg,B,yq,cX,eS,cl] [3,g6,lB,gM,dT,db,60,xx,bj,12100361,34215896,iH,er,dL,dP,er],p [bB,h,l,w,b,c,d,g,bg,B,yr,cX,im,cl,yg,Al] [2,rE,44617968,61265622,g8,40,19989973584,bs,121374796,-14373432,33088857,957278,238388,33088857,35543702,r7],p [bB,l,w,b,f,c,bv,d,g,B,bV,gm,l1,fx,cl,cH] [6,20427391,39374224,174127180,r7,bO,6795407,59969920752,bP,-1905104,30996129,2871834,5721930,715164,6447654,-12873210],p [bB,l,w,b,f,c,d,g,y,B,gm,fx,cl,e0,cI,ys] [3,lB,gM,dT,db,60,xx,bj,12100361,iH,dL,dP,er,wT,cZ,9447884]]
@[reducible] def c19:List FQ.C:=[p [bB,bk,b,c,bv,d,g,B,bd,fx,e0,cI,dp,dq,z,dF] [3,3884271,97367388,60,lB,29984960376,bj,1983108,rf,dP,wT,cZ,dL,1787910,82074249,23543256],p [bB,l,t,w,b,f,c,d,g,B,fx,e0,cI,dp,dq,tF] [3,lB,38586483,gM,74391879,22975509,60,29984960376,bj,24390870,dP,wT,cZ,dL,1787910,38015133],p [bB,w,b,f,c,W,i,B,fx,e0,cI,dp,dq,b3,bh,dG] [3,1507435,dT,db,60,bj,11732023,iH,dP,wT,cZ,dL,1787910,je,15039624,fR],p [bB,l,w,b,f,c,bv,d,g,cG,B,bV,gm,fx,cl,l2] [6,20427391,39374224,174127180,r7,bO,6795407,59969920752,bP,7151280,-1905104,30996129,2871834,715164,6447654,5721930],p [bB,h,t,w,f,c,d,g,bg,i,ce,dH,b2,l0,A,qe] [1,cZ,86707911,29523675,7476460,20,jJ,b4,19489020,7952535,12489668,37104918,-12489668,8186385,dC,dA],p [bB,h,bm,w,b,f,c,d,g,y,bg,i,ce,b2,iu,Am] [5,10727675,2393195,36303621,111314754,277382,100,49986653421,dB,11719461,23235264,2657757,fR,-25343422,3827007,595970],p [bB,h,w,b,f,c,d,g,y,bg,i,ce,b2,qf,A,eS] [5,10727675,36303621,111314754,277382,100,49986653421,dB,11719461,23235264,2657757,fR,-25343422,3827007,2393195,595970],p [bB,h,bm,t,w,N,c,d,g,bg,i,ce,b2,cv,eh,yy] [1,cZ,dC,64278531,18308985,22151998,20,jJ,b4,71269476,11690765,16227898,-38379896,6317270,dA,55518686],p [bB,h,bm,l,w,b,f,c,bu,b2,bU,cv,eh,z,iv,dW] [9,19309815,4307751,40834197,49744790,256177562,35924602,180,15039624,-15039624,19333596,1792190,1072746,67212477,50964226,45000000000],p [bB,h,bm,l,e,b,c,d,g,b2,bU,cv,eh,z,iv,yt] [1,cZ,dC,rH,rf,e6,20,jJ,b4,db,26097912,-1796679,dA,30632811,25620804,db],p [bB,h,bm,l,t,w,f,c,W,g,bg,b2,cv,eh,qg,M1] [1,cZ,dC,141195309,161645919,62455546,e6,20,xD,2506604,168636864,-87063590,14431219,dA,136658176,dT],p [bB,h,l,w,b,c,d,g,cw,b2,I,bU,eT,A,yv,z] [1,cZ,2773603,7847752,e6,20,jJ,b4,1763530,5290590,rL,9017376,-1796679,dC,dA,rl],p [bB,h,l,w,b,c,W,b2,I,bU,eT,A,yv,b3,l3,bh] [1,cZ,rH,6084222,e6,20,b4,1763530,8540268,9017376,-1796679,dC,dA,-9612483,1763530,rL],p [bB,h,bm,l,w,b,c,d,g,cw,b2,I,ck,bU,qd,An] [4,8582140,1914556,11094412,31391008,lz,80,39979947168,bc,1589666,4768998,22785059,rl,36069504,7186716,476776],p [bB,h,bm,l,w,b,c,d,g,cw,b2,I,ck,bU,tC,tI] [4,8582140,1914556,11094412,31391008,lz,80,39979947168,bc,1589666,4768998,22785059,rl,36069504,476776,7186716],p [bB,bm,l,w,b,f,c,d,g,cw,ce,b2,I,yw,cH,dy] [7,3350473,8110671,52202037,179615787,rl,140,69964907544,35000000000,1227981,22421279,-18737336,15403404,-18973129,-15018745,834358],p [bB,bm,l,w,b,f,c,d,g,cw,ce,b2,I,e0,cI,dy] [21,10051419,24332013,156606111,538847361,8196681,420,209894722632,105000000000,3683943,67263837,-56212008,46210212,-41900642,15018745,2503074],p [bB,bm,l,w,b,f,c,d,g,cw,ce,b2,I,yx,l2,dy] [7,3350473,8110671,52202037,179615787,rl,140,69964907544,35000000000,1227981,22421279,-18737336,15403404,3954384,15018745,834358],p [tL,c,r,e,eL,b,f,A,d,j,D,bq,bG,o,N] [1,2153049,13950476,10604174,bO,13773243,2429514,20,10011798758,5002357838,1178919,7011286,736177,322372,119611],p [tL,c,cA,r,e,bk,b,A,d,j,D,bq,b5,y2,M2] [4,dl,dc,78182724,32698640,2400,g7,80,40027753160,ev,dj,18324208,fe,1289689,dk],p [tL,c,cA,r,e,t,b,A,d,j,D,bG,eN,Ao,q2] [2,op,644744,13878380,7186016,2400,32405514,40,lO,wV,rd,25214182,874261,239222,9163304],p [tL,c,cA,r,e,b,A,d,j,y,D,eN,Ao,jQ,q3] [2,op,644744,13878380,32400198,32405514,40,20020764154,wV,25211782,rd,874261,239222,qQ,25214182],p [bE,co,l,t,w,b,f,c,d,g,bu,dI,cd,jY,dn,ha] [1,336105,5032223,816733,8852587,27808650,4647146,20,10006641178,b4,4008373,j7,8977498,143634,2014341,4008373],p [bE,co,l,w,N,b,f,c,d,g,bu,dI,cd,eN,jY,ha] [20,6722100,100644460,152879648,48564116,548115636,wX,400,200059647488,cg,55775436,51709240,147320504,10071705,2872680,104339552],p [bE,h,l,w,b,f,c,d,g,y,cd,B,A,Ap,tM,cl] [3,t0,qK,gM,oP,gZ,60,29997431470,bj,13583293,35209600,iC,ho,lA,hR,lA],p [bE,h,l,w,b,f,c,d,g,y,cd,B,Aq,cY,l4,cl] [3,t0,qK,gM,oP,gZ,60,29997431470,bj,13583293,35209600,iC,lA,ho,hR,lA],p [bE,h,l,w,b,c,d,g,cd,B,Ar,cY,iq,cl,yz,At] [2,jp,65474278,61265622,g8,40,xj,bs,121048644,5900592,33088857,jv,hK,33088857,55409832,r2],p [bE,l,w,b,f,c,d,g,y,dI,B,Au,l5,eU,cl,Av] [3,qK,gM,oP,gZ,60,29997431470,bj,13583293,t0,iC,ho,3447510,hR,lA,9879619],p [bE,l,w,b,f,c,bv,d,g,B,bV,l5,eU,dp,dq,cH] [6,17691743,24995984,xf,r2,bO,12501595,59967696354,bP,-2164354,oi,6895020,861804,2016630,4309020,-15512772],p [bE,bk,b,c,bv,d,g,B,bd,eU,dp,dq,iw,cI,z,dF] [3,3511200,97367388,60,qK,29983848177,bj,1482750,rf,hR,ho,2154510,-862048,j7,82074249,22431057],p [bE,l,t,w,b,f,c,d,g,B,eU,dp,dq,iw,cI,tF] [3,qK,38586483,gM,74391879,22975509,60,29983848177,bj,25002711,hR,ho,2154510,-862048,j7,39127332],p [bE,w,b,f,c,W,i,B,eU,dp,dq,iw,cI,b3,bh,dG] [3,1509773,oP,gZ,60,bj,10988219,iC,hR,ho,2154510,-862048,j7,oi,16151823,26084888]]
@[reducible] def c20:List FQ.C:=[p [bE,l,w,b,f,c,bv,d,g,dI,B,bV,eU,dp,dq,tN] [6,17691743,24995984,xf,r2,bO,12501595,59967696354,bP,8617752,-2164354,oi,861804,2016630,4309020,6895020],p [bE,h,t,w,f,c,d,g,cd,i,ce,dH,b2,gn,A,Aw] [12,gJ,1031597340,355776384,86751656,bw,zb,br,234877192,90972272,151358948,443776084,-151358948,98106995,gO,gD],p [bE,h,co,w,b,c,d,g,y,bu,cd,i,ce,b2,ix,Ay] [20,51709240,6722100,152523824,447115352,400,199954775152,cg,52436168,3339268,95611264,355824,wX,-104339552,qN,2872680],p [bE,h,w,b,c,d,g,y,bu,cd,i,ce,b2,qh,A,l4] [20,51709240,152523824,447115352,400,199954775152,cg,52436168,3339268,95611264,355824,wX,-104339552,qN,6722100,2872680],p [bE,h,co,l,w,b,c,d,g,cd,ce,b2,dZ,qb,z,jR] [2,jp,jv,131381,14954038,45045462,40,xj,bs,8559346,gZ,-9933065,1475148,hK,6579324,834817],p [bE,h,l,w,b,c,bu,cw,b2,I,cp,bW,A,eV,z,dW] [12,gJ,20654416,111259992,rA,bw,21535764,oj,97661016,21535764,qv,-20948307,gO,gD,148654920,br],p [bE,h,l,b,c,W,g,b2,cp,bW,A,eV,z,Az,AA,qi] [4,10341848,25258746,lz,80,xj,10767882,r2,62345828,-6982769,1344420,574536,117619152,14954038,4912092,41401894],p [bE,h,l,e,N,c,W,g,cw,b2,cp,bW,A,eV,z,xW] [12,gJ,9886534,267441678,32303646,bw,59967696354,32303646,50500142,119196780,qv,-20948307,gO,gD,367593732,rA],p [bE,h,l,w,b,c,W,b2,I,cp,bW,A,eV,b3,l3,bh] [12,gJ,60386676,71527732,rA,bw,br,18196496,wX,qv,-20948307,gO,gD,-107935136,18196496,64607292],p [bE,h,co,l,w,b,c,d,g,cw,b2,I,ck,cp,fw,Ai] [12,gJ,gO,42190180,89724228,rA,bw,zb,br,8476328,25428984,69467376,4860084,qv,20948307,gD],p [bE,h,co,l,w,b,c,d,g,cw,b2,I,ck,cp,tH,qc] [12,gJ,gO,42190180,89724228,rA,bw,zb,br,8476328,25428984,69467376,4860084,qv,gD,20948307],p [bE,co,l,w,b,f,c,d,g,cw,ce,b2,I,AB,cH,l6] [42,14116410,69347200,304314630,1079587302,9720168,840,zg,zf,5088185,136917981,z5,98927709,-134806532,-108589404,6032628],p [bE,co,l,w,b,f,c,d,g,cw,ce,b2,I,iw,cI,l6] [42,14116410,69347200,304314630,1079587302,9720168,840,zg,zf,5088185,136917981,z5,98927709,-98610064,36196468,6032628],p [bE,co,l,w,b,f,c,d,g,cw,ce,b2,I,AC,tN,l6] [42,14116410,69347200,304314630,1079587302,9720168,840,zg,zf,5088185,136917981,z5,98927709,26217128,108589404,6032628],p [h6,h,e,t,b,d,g,ca,bq,b5,bG,ba,c,A,ei,ej] [1,594662,5595646,1201,qO,10002278893,b4,681746,2278893,10006069,601,-6043088,123867,247734,681746,297179],p [h6,h,cq,cJ,r,e,bk,b,q,d,g,ca,bq,b5,hb,tO] [4,lU,hT,oT,2,22382584,2402,62408260,lY,40009110768,bc,201,9113170,40026680,-6043689,lu],p [h6,h,cq,cJ,r,e,bk,b,d,g,ca,bq,b5,hb,ei,ej] [4,lU,hT,oT,2,22382584,2402,62408260,40009110768,bc,6293333,9113170,40026680,-6043689,lY,lu],p [h6,h,cq,cJ,r,e,b,q,d,g,ca,bq,b5,d5,tP,tQ] [4,lU,hT,oT,2,22382584,62408260,lY,40009115572,bc,2477742,9115572,40024278,2402,6043689,lu],p [h6,h,cq,l,e,b,f,q,d,g,ca,b6,bS,hc,tR,tS] [6,od,i5,6343582,87266708,73599050,r6,jh,xG,bP,3567057,67366190,33686698,9362811,dd,j0],p [h6,h,cq,cJ,l,e,b,d,g,ca,b6,bG,bS,hc,ei,ej] [2,1189324,247734,hT,15456754,15746676,o8,19995442214,bs,3245759,9113170,r6,4557786,3120937,1363492,594358],p [h6,h,cq,cJ,e,eQ,b,q,d,g,ca,b6,bG,bS,tT,tU] [2,1189324,247734,hT,31203430,7728377,o8,1363492,19995442214,bs,248340,24569924,12284963,4557786,2526579,594358],p [h7,h,e,t,b,d,g,ca,bq,b5,bG,ba,c,A,ei,ej] [1,594707,5595596,1199,qO,10002278842,b4,742901,2278842,10006120,600,-6043098,123862,247752,742901,297170],p [h7,h,cq,cJ,r,e,bk,b,q,d,g,ca,bq,b5,hb,tO] [2,qx,247724,495504,1,11191192,1199,o8,qH,20004555286,bs,97,4556485,20013440,-3021849,594340],p [h7,h,cq,cJ,r,e,bk,b,d,g,ca,bq,b5,hb,ei,ej] [2,qx,247724,495504,1,11191192,1199,o8,20004555286,bs,3268919,4556485,20013440,-3021849,qH,594340],p [h7,h,cq,cJ,r,e,b,q,d,g,ca,bq,b5,d5,tP,tQ] [2,qx,247724,495504,1,11191192,o8,qH,20004557684,bs,1238926,4557684,20012241,1199,3021849,594340],p [h7,h,cq,l,e,b,f,q,d,g,ca,b6,bS,hc,tR,tS] [3,lH,jd,3171991,43633157,rx,ll,j4,xv,bj,1783536,33682895,16843246,4681398,jx,jC],p [h7,h,cq,cJ,l,e,b,d,g,ca,b6,bG,bS,hc,ei,ej] [1,594707,123862,247752,7728477,7873239,qO,9997721158,b4,1684001,4556485,ll,2278842,1560466,742901,297170],p [h7,h,cq,cJ,e,eQ,b,q,d,g,ca,b6,bG,bS,tT,tU] [2,qx,247724,495504,31203432,7728477,o8,qH,19995442316,bs,248412,24569924,12284963,4557684,2526592,594340],p [h8,h,e,t,b,f,d,g,ca,bq,b5,ba,c,A,ei,ej] [2,6524630,64618479,2402,125552425,601,20025012602,bs,7484560,25012001,109828193,-66331924,1359278,2718554,7484560,3262266],p [h8,h,cq,cJ,r,e,t,b,q,d,g,ca,bq,b5,hb,tO] [4,iP,j8,jq,2404,129235756,4804,gI,iT,40050022800,bc,195,rJ,lS,-33166563,ju],p [h8,h,cq,cJ,r,e,t,b,d,g,ca,bq,b5,hb,ei,ej] [4,iP,j8,jq,2404,129235756,4804,gI,40050022800,bc,34542911,rJ,lS,-33166563,iT,ju],p [h8,h,cq,cJ,r,e,b,q,d,g,ca,bq,b5,d5,tP,tQ] [4,iP,j8,jq,2,129235756,gI,iT,40050022800,bc,13593162,rJ,219657590,2402,33166563,ju]]
@[reducible] def c21:List FQ.C:=[p [h8,h,cq,l,e,b,f,q,d,g,ca,b6,bS,hc,tR,tS] [12,fX,fr,69598792,977081240,533658164,lS,fh,119849931600,br,39148221,739442372,e7,102762405,f4,f7],p [h8,h,cq,cJ,l,e,b,d,g,ca,b6,bG,bS,hc,ei,ej] [4,iP,j8,jq,169639592,179253752,gI,39949977200,bc,35630483,100040796,lS,rJ,34254135,iT,ju],p [h8,h,cq,cJ,e,eQ,b,q,d,g,ca,b6,bG,bS,tT,tU] [4,iP,j8,jq,348893344,84819796,gI,iT,39949977200,bc,2719242,xp,134840196,rJ,27729603,ju],p [h9,h,e,t,b,f,d,g,ca,bq,b5,ba,c,A,ei,ej] [1,iU,32309249,1199,62776213,300,10012506309,b4,hQ,12506009,54914088,-33165965,jw,iS,hQ,iY],p [h9,h,cq,cJ,r,e,t,b,q,d,g,ca,bq,b5,hb,tO] [4,eE,dO,eb,2400,129235796,4796,gI,dM,40050022836,bc,201,50022836,219659952,-33166565,dR],p [h9,h,cq,cJ,r,e,t,b,d,g,ca,bq,b5,hb,ei,ej] [4,eE,dO,eb,2400,129235796,4796,gI,40050022836,bc,21125517,50022836,219659952,-33166565,dM,dR],p [h9,h,cq,cJ,r,e,b,q,d,g,ca,bq,b5,d5,tP,tQ] [4,eE,dO,eb,2,129235796,gI,dM,40050022836,bc,13593182,50022836,219657554,2398,33166565,dR],p [h9,h,cq,l,e,b,f,q,d,g,ca,b6,bS,hc,tR,tS] [1,iU,jw,5799886,81423451,44471517,18304996,hQ,9987494291,b4,3262349,61620211,o6,8563533,iS,iY],p [h9,h,cq,cJ,l,e,b,f,d,g,ca,b6,bS,hc,ei,ej] [1,iU,jw,iS,5799886,81423451,44471517,18304996,9987494291,b4,5553271,61620211,o6,8563533,hQ,iY],p [h9,h,cq,cJ,e,eQ,b,q,d,g,ca,b6,bG,bS,tT,tU] [1,iU,jw,iS,87223337,21204939,62776513,hQ,9987494291,b4,679815,67420097,33710049,12505709,6932401,iY],p [bC,co,l,w,b,f,c,d,g,y,bu,dI,cd,jY,dn,ha] [5,1546810,21107230,15126864,62462703,18930202,100,50046003695,dB,18961237,16772871,10779110,37494332,598825,8660615,16772871],p [bC,co,l,w,b,f,c,d,g,y,bu,dI,cd,eN,jY,ha] [4,e5,16885784,7944396,48584464,16529860,80,40043731448,bc,9626196,17575392,ec,24452672,1732123,ea,17575392],p [bC,h,l,w,b,f,c,d,g,y,cd,B,A,Ap,tM,cl] [1,fO,oo,6379947,qC,hH,20,10003609782,b4,8265013,9815810,iE,fd,rw,f2,rw],p [bC,h,l,w,b,f,c,d,g,y,cd,B,Aq,cY,l4,cl] [1,fO,oo,6379947,qC,hH,20,10003609782,b4,8265013,9815810,iE,rw,fd,f2,rw],p [bC,h,l,w,b,f,c,d,g,cd,B,Ar,cY,iq,cl,yz] [2,oq,24972918,29289920,27221464,5335698,40,r5,bs,52691672,-642594,15588093,618724,239530,15588093,16530026],p [bC,l,w,b,f,c,d,g,y,dI,B,Au,l5,eU,cl,Av] [1,oo,6379947,qC,hH,20,10003609782,b4,8265013,fO,iE,fd,958220,f2,rw,2753353],p [bC,l,U,b,f,c,bv,d,g,B,bV,l5,eU,dp,dq,cH] [1,4220846,943133,14553865,hH,20,600,9995344769,b4,iE,7322480,958220,f2,fd,598825,-2155822],p [bC,bk,eL,b,c,bv,d,g,i,B,eU,dp,dq,iw,cI,z] [6,257961,8003547,97671486,bO,35676972,59972068614,bP,10348296,-1927782,718590,qW,3592950,-1437676,oq,141549840],p [bC,e,b,f,c,W,i,B,eU,dp,dq,iw,cI,b3,bh,dG] [3,12134301,40832196,8003547,60,bj,9304902,-963891,359295,928086,1796475,-718838,fO,34629978,13965693,21969240],p [bC,l,e,b,f,c,bv,d,g,dI,B,bV,eU,dp,dq,tN] [1,4220846,943133,qC,hH,20,600,9995344769,b4,1197602,iE,7322480,f2,fd,598825,958220],p [bC,h,t,w,f,c,d,g,cd,i,ce,dH,b2,gn,A,Aw] [12,25869864,290504100,114791580,27872476,bw,119944137228,br,109506296,33077896,83735248,155045360,-83735248,38832877,3712344,1437180],p [bC,h,co,l,w,b,f,c,d,g,y,bu,cd,b2,ix,Ay] [4,ec,e5,16885784,7944396,48584464,16529860,80,40043731448,bc,9626196,17575392,15829384,-17575392,ri,ea],p [bC,h,l,w,b,f,c,d,g,y,bu,cd,b2,qh,A,l4] [4,ec,16885784,7944396,48584464,16529860,80,40043731448,bc,9626196,17575392,15829384,-17575392,ri,e5,ea],p [bC,h,co,l,w,b,c,d,g,cd,ce,b2,dZ,qb,z,jR] [2,oq,618724,439345,3449432,16550068,40,r5,bs,6346394,8003547,-8003547,1173276,239530,15169092,1306915],p [bC,h,co,e,b,c,W,i,b2,cp,dZ,qb,it,b3,l3,bh] [4,ec,e5,90878840,oH,80,bc,65763516,j9,83349776,wQ,ea,82649300,35501908,j9,lK],p [bC,h,l,w,b,c,bu,cw,b2,I,cp,bW,A,eV,z,dW] [12,25869864,18643164,39317516,195342972,bw,lK,j9,77421640,lK,84750728,-16970985,3712344,1437180,171374136,br],p [bC,h,e,b,c,W,g,b2,cp,bW,A,eV,z,Az,qi,oY] [4,ec,25115324,oH,80,r5,9310462,16007094,51335588,wQ,e5,ea,101265424,16007094,34628018,32892878],p [bC,h,w,b,c,W,g,b2,cp,bW,A,eV,z,AA,qi,jN] [4,ec,6898864,oH,80,r5,9310462,16007094,51335588,wQ,e5,ea,78359466,16007094,34628018,15128404],p [bC,h,l,e,N,c,W,g,b2,cp,bW,A,eV,z,xW,ij] [8,17246576,33771568,180459296,lK,160,39981379076,lK,-18620924,1400952,9348335,2474896,958120,202530848,130228648,82649300],p [bC,h,e,b,c,W,i,b2,cp,bW,A,eV,b3,l3,bh,gj] [4,ec,90878840,oH,80,bc,65763516,j9,83349776,wQ,e5,ea,35501908,j9,lK,82649300],p [bC,co,l,w,b,f,c,d,g,y,bu,b2,I,AB,cH,l6] [6,qW,25328676,9308659,80700501,qU,bO,60026478147,bP,6615489,15931348,-15931348,13039675,-15815528,-12934932,718590],p [bC,co,l,w,b,f,c,d,g,y,bu,b2,I,iw,cI,l6] [6,qW,25328676,9308659,80700501,qU,bO,60026478147,bP,6615489,15931348,-15931348,13039675,-11503884,oq,718590]]
@[reducible] def c22:List FQ.C:=[p [bC,co,l,w,b,f,c,d,g,y,bu,b2,I,AC,tN,l6] [6,qW,25328676,9308659,80700501,qU,bO,60026478147,bP,6615489,15931348,-15931348,13039675,2880596,12934932,718590],p [eW,c,t,b,f,A,bv,D,b6,bq,b5,ba,o,N,dV] [3,hN,4290474,87687976,9528269,60,7383932,hY,19054738,12002685,7197741,-2939432,gE,gT,hw],p [eW,c,r,t,bk,f,A,q,j,b8,b6,ba,o,N,ig,ie] [1,f1,47197951,161606579,40407205,rr,20,5000714779,4000895,f9,62410983,-32525563,g3,fP,f9,87646566],p [eW,c,e,b,A,q,d,D,bq,ba,o,N,jL,dF] [1,f1,2399847,rr,20,hU,22424274,f9,15213032,4595526,g3,fP,11926916,lv],p [eW,c,b,A,q,j,b8,b6,b5,ba,o,N,ig,eJ,z,cn] [2,dN,fm,40,lk,8001790,6242153,12813185,17612879,-20906133,e4,e9,6242153,19056538,12813185,1526479],p [eW,c,b,f,A,q,j,b6,b5,ba,o,N,eJ,z,ef] [4,4219380,123379507,6242153,80,gG,16003580,31868523,28983605,-16843654,2346332,948620,19386617,6899911,oR],p [eW,c,e,b,A,q,D,ba,o,N,ig,b3,cm,bh,ed,eK] [1,f1,2399847,rr,20,hU,f9,-19259506,g3,fP,lv,30426064,lv,8001790,15213032,27141148],p [eW,c,b,f,A,q,j,D,b6,b5,bG,ba,o,N,zX,zY] [3,hN,94259608,2956637,60,15002144337,12002685,hY,25626370,20012726,6899911,16447185,gE,gT,25629970,12814985],p [eW,c,tV,t,w,bk,b,A,d,j,D,b6,b5,il,M4] [2,dN,e4,5913274,12484306,6572232,fm,40,gG,fF,g1,6571032,df,gs,e9],p [eW,c,tV,t,w,bk,b,A,d,j,D,b6,b5,l0,M5] [2,dN,e4,5913274,12484306,6572232,fm,40,gG,fF,g1,6571032,df,gs,e9],p [eW,c,tV,t,w,bk,b,A,d,j,D,b6,b5,yk,M6] [2,dN,e4,5913274,12484306,6572232,fm,40,gG,fF,g1,6571032,df,3665995,e9],p [eW,c,tV,l,e,b,f,A,d,j,D,b6,bS,gh,M7] [6,jt,gL,4141936,10253546,xe,df,bO,gR,hM,fK,87136256,jj,7553673,gz],p [d8,h,bT,e,b,q,W,g,yn,b6,eP,eO,z,jU,yo,y1] [4,t2,t5,620934860,751253472,ry,r3,rO,qP,xp,-73189557,fl,269680392,qP,qP,427599924],p [bF,bm,l,e,b,f,c,d,g,y,bu,cG,bg,fy,Aj,AE] [5,iK,ra,j5,t4,iL,jn,rM,dB,qy,iO,jG,184717966,11312148,jy,iO],p [bF,bm,l,e,b,f,c,d,g,y,bu,cG,bg,M8,dy,AE] [5,iK,ra,j5,t4,iL,jn,rM,dB,qy,iO,jG,184717966,11312148,jy,iO],p [bF,h,l,e,b,f,c,d,g,y,bg,B,A,yp,eS,cl] [1,cQ,fZ,20392920,hx,ht,d4,lm,b4,oO,50072488,qt,d3,20550588,d2,20550588],p [bF,h,l,e,b,f,c,d,g,y,bg,B,yq,cX,qe,cl] [1,cQ,fZ,20392920,hx,ht,d4,lm,b4,oO,50072488,qt,20550588,d3,d2,20550588],p [bF,h,l,w,b,f,c,d,g,bg,B,yr,cX,yl,cl,yg] [2,dh,293662466,164402302,349307214,26319522,de,r3,bs,510521260,-14781504,143695247,di,dg,143695247,205188142],p [bF,l,e,b,f,c,d,g,y,B,bV,gm,l1,l7,cl,cH] [1,fZ,50959696,hx,ht,d4,9993126184,b4,21067599,qt,30566776,d3,8690982,d2,5267200,-19752046],p [bF,l,e,b,f,c,d,g,y,B,gm,l7,cl,e0,cI,ys] [3,qA,61178760,523960821,39479283,o0,30162779208,bj,246603453,-22172256,fl,ov,61651764,wR,cQ,45850164],p [bF,e,bk,b,c,bv,d,g,B,l7,e0,cI,dp,dq,z,cF] [3,263440854,69550608,563440104,o0,qA,29916175755,bj,-101130822,ov,wR,cQ,fl,9480960,404520585,118437849],p [bF,l,t,U,b,f,c,d,g,bd,l7,e0,cI,dp,dq,eM] [3,qA,3603,10613124,523487817,50565411,o0,29916175755,bj,50565636,ov,wR,cQ,fl,9480960,184955292],p [bF,l,e,b,c,W,B,l7,e0,cI,dp,dq,b3,bh,dG,ty] [3,48887241,263440854,563440104,o0,bj,17307027,ov,wR,cQ,fl,9480960,404520585,83824245,83824245,118437849],p [bF,l,e,b,f,c,d,g,y,cG,B,bV,gm,l7,cl,l2] [1,fZ,50959696,hx,ht,d4,9993126184,b4,21067599,11061064,qt,30566776,d3,d2,5267200,8690982],p [bF,h,t,w,f,c,d,g,bg,i,ce,dH,b2,l0,A,dy] [1,cQ,472716829,116295497,43976846,d4,h0,b4,111706658,27681099,71918261,236287777,-71918261,49519985,d3,d2],p [bF,h,bm,l,e,b,c,d,g,y,bu,bg,ce,b2,iu,qe] [5,jG,iK,114285829,j5,725266878,jn,50139701070,dB,230197504,16403547,t7,iL,-123303528,11312148,jy],p [bF,h,l,e,b,c,d,g,y,bu,bg,ce,b2,qf,A,M9] [5,jG,114285829,j5,725266878,jn,50139701070,dB,230197504,16403547,t7,iL,-123303528,11312148,iK,jy],p [bF,h,bm,t,w,N,c,d,g,bg,i,ce,b2,cv,eS,yy] [2,dh,di,681572582,100660456,296668170,de,r3,bs,904703348,99339044,xg,-484481538,77051547,dg,725266878],p [bF,h,bm,l,e,b,c,d,g,bg,ce,b2,cv,eS,z,iv] [4,t2,t5,97990082,193337340,593336340,ry,39888234340,bc,29397676,i7,-78958566,5769009,fl,223526516,32807094],p [bF,h,l,e,N,b,c,d,g,cw,b2,bU,eT,A,dy,z] [2,dh,52840997,68727255,hJ,fg,de,r3,bs,35633327,i7,79643552,lf,di,dg,xq],p [bF,h,l,e,b,c,W,b2,I,bU,eT,A,dy,b3,l3,bh] [2,dh,88474324,104360582,fg,de,bs,7691912,71266654,79643552,lf,di,dg,-15386226,7691912,rO],p [bF,bm,l,e,b,f,c,d,g,y,bu,b2,I,yw,cH,yA] [1,d3,fZ,46561912,170958231,iZ,d4,10046567624,b4,18626359,18627560,-18627560,7541432,-24877302,-19752046,d2]]
@[reducible] def c23:List FQ.C:=[p [bF,bm,l,e,b,f,c,d,g,y,bu,b2,I,e0,cI,yA] [3,fl,qA,139685736,512874693,50565411,o0,30139702872,bj,55879077,55882680,-55882680,22624296,-54879860,cQ,ov],p [bF,bm,l,e,b,f,c,d,g,y,bu,b2,I,yx,l2,yA] [1,d3,fZ,46561912,170958231,iZ,d4,10046567624,b4,18626359,18627560,-18627560,7541432,5125256,cQ,d2],p [eX,c,eL,b,f,A,bb,bv,d,j,b5,ba,o,N,z] [5,16644685,8013086,197974250,543350,7989430,30604100,16990721,49869149315,24938791800,38111124,-3513716,3828220,1331555,116468712],p [eX,c,e,b,A,q,M,bG,o,N,b3,cm,bh,ed,eK,cF] [1,cE,22366356,gN,cP,cT,ct,rZ,cU,cS,24311768,ct,f5,11020369,24161883,10233386],p [eX,c,eL,b,f,bb,bv,d,j,b5,ba,o,b0,qk,z] [5,16644685,8013086,197974250,543350,30604100,16990721,49869149315,24938791800,38111124,-3513716,3828220,7989430,1331555,116468712],p [eX,c,e,b,q,M,bG,o,b0,qk,b3,cm,bh,ed,eK,cF] [1,cE,22366356,gN,cT,ct,rZ,cU,cP,cS,24311768,ct,f5,11020369,24161883,10233386],p [eX,c,cA,r,bk,b,A,jS,bb,d,j,M,b5,ql,yB,z] [1,cE,cU,6543569,f5,gN,cP,108670,6012150,ic,cT,108670,lG,-1832638,cS,3844996],p [eX,c,cA,e,b,A,q,M,ql,yB,b3,cm,bh,ed,eK,cF] [1,cE,cU,29696908,gN,cP,cT,ct,-1832638,cS,38972872,ct,f5,11020369,31492435,lG],p [eX,c,cA,r,w,b,bb,d,j,y,bq,b5,ql,b0,qk] [1,cE,cU,8230426,108670,gN,ct,9977566189,cT,362612,f5,lG,-1832638,cP,cS],p [eX,c,cA,r,w,b,A,bb,d,j,y,bq,b5,AF,qk] [1,cE,cU,8230426,108670,gN,cP,ct,9977566189,cT,362612,f5,lG,1832638,cS],p [eX,c,cA,e,b,f,A,bb,d,j,b6,bG,bS,tW,yB] [4,13315748,3062576,36899368,144463334,14350746,6391544,24483280,xz,19951033440,44081476,27203514,21098174,11920243,1065244],p [eX,c,cA,e,b,f,bb,d,j,b6,bG,bS,tW,b0,qk] [4,13315748,3062576,36899368,144463334,14350746,24483280,xz,19951033440,44081476,27203514,21098174,11920243,6391544,1065244],p [eX,c,cA,e,b,f,A,bb,d,j,b6,bG,bS,qm,Mb] [4,13315748,3062576,36899368,144463334,14350746,6391544,24483280,xz,19951033440,44081476,27203514,21098174,11920243,1065244]]
@[reducible] def c24:List FQ.C:=[p [bK,h,t,w,N,b,f,c,d,g,bg,i,B,A,yC,tJ,cK] [10,10713480,65603288,29322156,24678764,73336072,26664928,200,99977307400,cz,21752668,24004200,15237246,2437600,eF,595170,eF],p [bK,h,t,w,N,b,f,c,d,g,bg,i,B,yD,cX,eS,cK] [10,10713480,65603288,29322156,24678764,73336072,26664928,200,99977307400,cz,21752668,24004200,15237246,eF,2437600,595170,eF],p [bK,h,t,w,N,b,f,c,d,g,bg,i,B,yE,cX,im,cK] [10,10713480,65603288,29322156,24678764,73336072,26664928,200,99977307400,cz,21752668,24004200,15237246,eF,2437600,595170,eF],p [bK,t,w,N,b,f,c,bv,d,g,cG,i,B,yF,l1,AG,cK] [3,17866008,6679172,6496140,22303318,7696982,60,1512482,o3,bj,o9,8713742,3966181,i2,7924866,hy,1624035],p [bK,h,bm,t,w,f,c,W,g,yG,bg,i,b2,cv,eh,yH,Mc] [4,fY,eI,202247888,70397720,ol,80,hB,ot,24538720,38035496,9601680,-24538720,-2143079,ew,24538720,73336072],p [bB,h,l,w,N,b,f,c,d,g,bu,bg,B,A,yC,tJ,cK] [10,21455350,45371330,77922756,27247922,xr,51241608,200,wU,cz,23438922,46470528,30616056,4786390,er,1191940,er],p [bB,h,l,w,N,b,f,c,d,g,bu,bg,B,yD,cX,eS,cK] [10,21455350,45371330,77922756,27247922,xr,51241608,200,wU,cz,23438922,46470528,30616056,er,4786390,1191940,er],p [bB,h,l,w,N,b,f,c,d,g,bu,bg,B,yE,cX,im,cK] [10,21455350,45371330,77922756,27247922,xr,51241608,200,wU,cz,23438922,46470528,30616056,er,4786390,1191940,er],p [bB,l,w,N,b,f,c,bv,d,g,bu,cG,B,yF,l1,AG,cK] [3,9760157,21836330,1242141,82765154,14602234,60,3851242,30019919877,bj,11653167,g6,7644320,dL,15756273,dP,3223827],p [bx,b9,r,e,b,f,o,d,j,bX,D,bQ,b0,i,yI,eY,AH] [5,1611860,692151,68493918,62129777,18884008,100,50038455417,25011789190,16524829,5894595,10765245,36911283,34004049,598055,8742610,16524829],p [bx,b9,e,b,f,o,d,j,y,D,bQ,b0,i,eN,yI,Md] [12,rz,126386976,xa,fe,bw,120064192112,xI,90877880,qF,rh,141466532,83270880,27015961,qG,87081580],p [bx,b9,r,e,b,f,o,d,j,bX,D,bQ,b0,i,eN,yI,AH] [2,644744,5172722,24599932,24152502,8253012,40,20021676846,wV,8708158,rd,op,11966878,8705758,874261,239222,8708158],p [bx,b9,e,b,f,o,d,j,y,D,bQ,i,l8,ip,jW,AI] [12,rz,267853508,xa,fe,bw,120009807160,xI,36492928,qF,rh,137655832,32696628,54384952,736177,qG],p [bx,c,e,b,f,o,d,j,y,D,i,B,b7,dz,yJ,jZ] [3,6459147,75137534,40582832,8025439,60,29994277633,qJ,949075,rv,42588115,iG,14633304,967116,358833,lR],p [bx,c,r,e,eL,b,f,o,d,j,D,B,bV,b7,hd,Mf] [3,6459147,20817720,32548699,360,40583552,8024719,60,xw,qJ,rv,iG,21770035,14633304,967116,358833],p [bx,c,t,h,f,o,d,j,D,b0,i,bJ,dH,x,gn,N,iy] [4,dl,149084444,23036468,40101228,80,xB,ev,dj,51271664,40111860,12354900,89875260,-35391368,20632379,dc,dk],p [bx,c,b9,t,f,o,d,j,bX,D,b0,i,bJ,x,ix,yK,Mg] [4,dl,dc,261996172,40101228,80,40329839928,ev,112911728,dj,231022184,40111860,12354900,-125266628,20632379,dk,179750520],p [bx,c,b9,r,e,b,f,o,d,j,D,b7,ix,yK,Mh,z] [12,rh,rz,83270880,130197676,xa,fe,bw,119973314232,xI,qF,58533216,iG,qG,87081580,174148760],p [bx,c,b9,e,b,f,o,q,D,b0,i,x,ix,yK,b3,cm,bh] [4,dl,dc,59545308,48305004,qT,80,ev,dj,qL,27756960,-17416316,2657327,dk,7070872,-17416316,27757960],p [bx,c,r,e,b,o,d,j,bX,D,b0,i,bJ,x,qh,N,bz] [4,dl,10345444,65705888,31798980,80,39993835620,ev,910292,dj,qL,33917540,qT,-17416316,2657327,dc,dk],p [bx,c,b9,e,t,b,o,d,j,bX,D,b0,bJ,x,dZ,tY,yM] [2,op,644744,4828428,16238468,4833744,40,20030115048,wV,11520892,rd,40858018,13785885,-25306777,4095100,239222,27664365],p [bx,c,b9,r,e,b,o,d,j,b8,i,x,b7,dZ,tY,it,cn] [4,dl,dc,9435152,165652324,g7,80,xB,ev,fe,wW,fe,83714584,iF,dk,82530120,27386080],p [bx,c,b9,r,e,b,f,o,d,j,b7,dZ,tY,it,ef,z] [12,rh,rz,170352460,130197676,xa,fe,bw,119973314232,xI,58533216,iG,qG,87081580,qF,174148760],p [bx,c,e,b,o,y,bX,b8,i,bl,x,I,b7,bW,N,go,dV] [36,77509764,585425844,583299252,720,53109024,65570872,42441084,314267872,64455232,170235908,118679896,258250536,-50361165,11605392,4305996,180084882168],p [bx,c,h,b,o,q,j,D,x,b7,bW,N,go,gl,ts,z,qi] [4,dl,32698640,g7,80,lO,qE,dj,-298442,18914188,iF,dc,dk,32400198,92557356,68451730,77886882],p [bx,c,r,e,b,o,q,j,D,x,b7,bW,N,go,gj,z,y5] [4,dl,110287080,64800396,g7,80,lO,qE,dj,fe,83714584,iF,dc,dk,82530120,wW,fe],p [bx,c,r,e,b,o,q,j,x,b7,bW,N,go,ee,z,yf,ef] [4,dl,246920,64800396,g7,80,lO,qE,4591716,28694504,iF,dc,dk,27510040,wW,22918324,dj],p [bx,c,e,b,o,q,j,b8,x,b7,bW,N,go,ee,gj,z,y6] [12,rh,305431028,194433084,bw,rT,41636940,qF,55226148,168985512,-16787055,rz,qG,96594040,124353000,358070704,55514920],p [bx,c,e,b,o,q,D,i,x,b7,bW,N,go,gj,b3,cm,bh] [4,dl,175087476,g7,80,ev,dj,110287080,fe,83714584,iF,dc,dk,82530120,-9435152,fe,27757960],p [bx,c,e,h,b,o,q,j,D,b0,x,bW,N,go,y6,z,ij] [2,op,46278678,1112032,32405514,40,9997776186,6939490,rd,6347008,-8051272,4962505,644744,239222,6939240,57365204,31041390],p [bx,c,b,o,q,j,i,bl,x,b7,bW,N,go,z,ef,tl,A4] [4,dl,g7,80,lO,qE,74035638,46278678,138836034,112068428,iF,dc,dk,26816290,dj,106734278,88407670],p [bx,c,r,e,b,o,q,j,b8,x,bA,b7,bW,N,go,z,jR] [4,dl,38711392,37414316,g7,80,lO,qE,dj,dj,5477216,50851288,iF,dc,dk,wW,33235176]]
@[reducible] def c25:List FQ.C:=[p [bx,c,b9,r,e,b,o,d,j,D,i,bl,x,I,b7,fw,Mi] [4,dl,dc,4803180,60244136,g7,80,xB,ev,dj,27545496,4591716,13775148,18326608,28694504,5595685,dk],p [bx,c,b9,r,e,b,o,d,j,D,i,bl,x,I,b7,AI,qc] [4,dl,dc,4803180,60244136,g7,80,xB,ev,dj,27545496,4591716,13775148,18326608,28694504,dk,5595685],p [bx,b9,r,e,b,f,o,d,j,D,i,bJ,x,I,fu,cV,cx] [6,hA,26147474,81322981,64934321,1291889,bO,rT,hL,hZ,30983132,15495166,-15495166,13286635,-14642018,-12918294,i0],p [bx,b9,r,e,b,f,o,d,j,D,i,bJ,x,I,dY,cW,cx] [6,hA,26147474,81322981,64934321,1291889,bO,rT,hL,hZ,30983132,15495166,-15495166,13286635,-10335920,op,i0],p [bx,b9,r,e,b,f,o,d,j,D,i,bJ,x,I,ir,ik,cx] [6,hA,26147474,81322981,64934321,1291889,bO,rT,hL,hZ,30983132,15495166,-15495166,13286635,1723724,ly,i0],p [bE,h,l,w,N,b,f,c,d,g,bu,cd,B,A,AK,tM,cK] [5,12927310,25161115,38219912,12141029,137028909,25250071,100,50014911872,dB,13943859,23902816,qN,1680525,oI,718170,oI],p [bE,h,l,w,N,b,f,c,d,g,bu,cd,B,AL,cY,l4,cK] [5,12927310,25161115,38219912,12141029,137028909,25250071,100,50014911872,dB,13943859,23902816,qN,oI,1680525,718170,oI],p [bE,h,l,w,N,b,f,c,d,g,bu,cd,B,AM,cY,iq,cK] [5,12927310,25161115,38219912,12141029,137028909,25250071,100,50014911872,dB,13943859,23902816,qN,oI,1680525,718170,oI],p [bE,l,w,b,f,c,bv,d,g,bu,dI,B,bV,AN,l5,AO,cK] [6,21908843,41864384,166434446,28300330,bO,8284495,60043604154,bP,25302600,15512772,14704046,1714281,2016630,32197620,861804,6325650],p [bE,h,b,c,W,g,yG,cd,cw,b2,bW,A,eV,z,AP,yH,AQ] [2,jp,g8,40,tc,5383941,1170400,4613452,1637364,-4685390,4753266,jv,hK,61265622,8427082,1170400,32978602],p [bH,h,b1,V,e,eQ,b,f,c,d,g,y,J,bp,i,he,dn] [1,594662,123867,247734,6704733,1683875,12827800,2774265,681746,10007805992,b4,10084885,4682213,7084622,3387980,297179,5053158],p [bH,h,b1,V,e,b,f,c,d,g,y,J,bp,i,l9,bn,dn] [12,gU,dd,fU,80456796,147198100,40026680,gd,120066729904,br,94076620,67775283,98486464,40655760,1882273,fW,dE],p [bH,h,V,e,b,f,c,d,g,y,J,bp,i,ek,A,bn,dn] [12,gU,fU,80456796,147198100,40026680,gd,120066729904,br,94076620,67379414,98486464,40655760,1882273,dd,fW,dE],p [bH,b1,V,e,b,c,d,g,y,cy,J,i,gp,fv,eR,tZ,bn] [4,hT,oT,74776072,61815704,lY,40072649428,bc,81765000,lU,5253949,14144476,592556,9708128,37656456,5747411,lu],p [bH,h,r,e,bk,b,f,c,d,g,J,bd,bV,bN,w0,w1,hf] [6,od,20327880,51704943,3603,75481323,fM,jh,xG,bP,300,1882273,33683095,18130164,i5,dd,j0],p [bH,h,V,e,b,c,d,g,y,J,i,I,ck,bN,w2,A,hg] [12,gU,fU,qD,hz,gd,x1,br,52063152,4758242,rX,rD,qM,oS,-18131067,dd,fW],p [bH,h,b1,V,e,w,b,c,y,J,i,I,ck,bN,cL,bn,dW] [12,gU,dd,fU,163431056,24716436,hz,gd,27346716,6017,rX,rD,qM,oS,fM,fW,br],p [bH,h,b1,V,e,b,c,d,g,y,J,i,I,ck,bN,bn,w3] [12,gU,dd,fU,qD,hz,gd,x1,br,52063152,18137084,rX,rD,qM,oS,fW,fM],p [bH,b1,V,e,b,c,d,g,y,J,i,I,ck,fz,cH,cr,yN] [12,dd,fU,qD,hz,gd,x1,br,52063152,2984221,rX,rD,qM,90946600,-7135944,fW,fM],p [bH,b1,V,e,b,c,d,g,y,cy,J,i,I,ck,hh,cr,yO] [12,dd,fU,qD,hz,gd,x1,br,52063152,gU,13688079,rX,rD,qM,90946600,fW,fM],p [bL,h,b1,V,e,eQ,b,f,c,d,g,y,J,bp,i,he,dn] [1,594707,123862,247752,9434811,1683694,12827723,2774342,742901,10005075658,b4,7354500,4682311,7084697,6118057,297170,5053184],p [bL,b1,V,e,b,f,c,d,g,y,cy,J,i,fv,iz,l9,bn] [6,eG,et,109420066,73598950,20013440,eC,59997859688,bP,11532740,ff,200977,55833050,14561784,19124708,941173,eu],p [bL,h,V,e,b,f,c,d,g,y,J,bp,i,ek,A,bn,dn] [6,ff,et,56608866,73598950,20013440,eC,60016984396,bP,30657448,33689468,49242958,36708342,941173,eG,eu,ez],p [bL,b1,V,e,b,c,d,g,y,cy,J,i,gp,fv,eR,tZ,bn] [2,247724,495504,42848258,30907886,qH,20030864832,bs,35422516,qx,2626995,12532358,296244,4853928,18828464,2873727,594340],p [bL,h,r,e,bk,b,f,c,d,g,J,bd,bV,bN,w0,w1,hf] [6,ff,36708342,51704670,3597,75481296,18131094,eC,59986326948,bP,318,qX,33682895,18130026,eG,et,eu],p [bL,h,V,e,b,c,d,g,y,J,i,I,ck,bN,w2,A,hg] [6,ff,et,jB,i9,eC,xH,bP,9651732,2378720,rN,21400930,7727878,oz,-9065547,eG,eu],p [bL,h,b1,V,e,b,c,d,g,y,J,i,I,ck,bN,bn,w3] [6,ff,eG,et,jB,i9,eC,xH,bP,9651732,9068522,rN,21400930,7727878,oz,eu,gX],p [bL,b1,V,e,b,c,d,g,y,J,i,I,ck,fz,cH,cr,yN] [6,eG,et,jB,i9,eC,xH,bP,9651732,1492189,rN,21400930,7727878,45473296,-3568242,eu,gX],p [bL,b1,V,e,b,c,d,g,y,cy,J,i,I,ck,hh,cr,yO] [6,eG,et,jB,i9,eC,xH,bP,9651732,ff,6843933,rN,21400930,7727878,45473296,eu,gX],p [bI,h,b1,V,e,eQ,b,f,c,d,g,y,J,bp,i,he,dn] [1,3262315,679639,1359277,38289509,9243289,47552610,15223903,3742280,10042952613,b4,55458313,25691084,38876075,18486270,1631133,27729603],p [bI,h,b1,V,e,b,f,c,d,g,y,J,bp,i,l9,bn,dn] [12,fX,fr,f4,459474108,533658164,lS,fh,120367538732,br,517607132,371909013,540459212,221835240,iJ,f7,e7],p [bI,h,V,e,b,f,c,d,g,y,J,bp,i,ek,A,bn,dn] [12,fX,f4,459474108,533658164,lS,fh,120367538732,br,517607132,369734374,540459212,221835240,iJ,fr,f7,e7]]
@[reducible] def c26:List FQ.C:=[p [bI,b1,V,e,b,c,d,g,y,cy,J,i,gp,fv,eR,tZ,bn] [4,j8,jq,416319900,247845588,iT,40399090580,bc,449113380,iP,28819769,77205544,3260464,53283264,206618136,31536331,ju],p [bI,h,r,e,bk,b,f,c,d,g,J,bd,bV,bN,w0,w1,hf] [6,19573890,110917620,293353323,3603,277159389,ib,22453680,59924965800,bP,324,iJ,184860593,99498786,4077834,8155662,9786798],p [bI,h,V,e,b,c,d,g,y,J,i,I,ck,bN,w2,A,hg] [12,fX,f4,t1,dS,fh,x2,br,xs,26103530,rB,rc,t6,oE,-99499689,fr,f7],p [bI,h,b1,V,e,w,b,c,y,J,i,I,ck,bN,cL,bn,dW] [12,fX,fr,f4,916173224,136993524,dS,fh,150068400,5975,rB,rc,t6,oE,ib,f7,br],p [bI,h,b1,V,e,b,c,d,g,y,J,i,I,ck,bN,bn,w3] [12,fX,fr,f4,t1,dS,fh,x2,br,xs,99505664,rB,rc,t6,oE,f7,ib],p [bI,b1,V,e,b,c,d,g,y,J,i,I,ck,fz,cH,cr,yN] [12,fr,f4,t1,dS,fh,x2,br,xs,16322719,rB,rc,t6,499124176,-39147780,f7,ib],p [bI,b1,V,e,b,c,d,g,y,cy,J,i,I,ck,hh,cr,yO] [12,fr,f4,t1,dS,fh,x2,br,xs,fX,75048897,rB,rc,t6,499124176,f7,ib],p [bY,h,b1,V,e,eQ,b,f,c,d,g,y,J,bp,i,he,dn] [1,iU,jw,iS,38290487,9243303,47552618,15223895,hQ,10042951659,b4,55457368,25691073,38876060,18487247,iY,27729604],p [bY,h,b1,V,e,b,f,c,d,g,y,cy,J,i,iz,l9,bn] [4,533667608,dO,eb,399647588,177886068,73219984,dM,39999266200,bc,49289036,66332592,726853,197191808,123242820,3443427,dR],p [bY,h,V,e,b,f,c,d,g,y,J,bp,i,ek,A,bn,dn] [4,eE,eb,153161948,177886068,73219984,dM,40122509020,bc,172531856,123244826,180153048,73948988,3443427,dO,dR,123242820],p [bY,h,b1,V,e,b,c,d,g,y,cy,J,i,iz,eR,tZ,bn] [4,533667608,dO,eb,472867572,gI,dM,40365366120,bc,415388956,66332592,30449991,123971824,50022836,219659952,33166565,dR],p [bY,h,r,e,bk,b,f,c,d,g,J,bd,bV,bN,w0,w1,hf] [2,rn,36974494,97784463,1199,92386461,33166565,775866,19974988582,bs,98,3443427,61620211,33166296,qB,rk,rs],p [bY,h,V,e,b,c,d,g,y,J,i,I,ck,bN,w2,A,hg] [12,j1,iX,779191468,dS,jm,120136981488,br,287049996,26103562,391484080,234887066,84818558,oF,-99499695,jz,j2],p [bY,h,b1,V,e,w,b,c,y,J,i,I,ck,bN,cL,bn,dW] [12,j1,jz,iX,916172956,136981488,dS,jm,150068508,6013,391484080,234887066,84818558,oF,jH,j2,br],p [bY,h,b1,V,e,b,c,d,g,y,J,i,I,ck,bN,bn,w3] [12,j1,jz,iX,779191468,dS,jm,120136981488,br,287049996,99505708,391484080,234887066,84818558,oF,j2,jH],p [bC,h,l,w,b,f,c,d,g,y,bu,cd,B,A,AK,tM,cK] [1,fO,oo,1986099,12146116,4132465,20,10010932862,b4,2406549,4393848,3957346,ri,fd,ls,f2,ls],p [bC,h,l,w,b,f,c,d,g,y,bu,cd,B,AL,cY,l4,cK] [1,fO,oo,1986099,12146116,4132465,20,10010932862,b4,2406549,4393848,3957346,ri,ls,fd,f2,ls],p [bC,h,l,w,b,f,c,d,g,y,bu,cd,B,AM,cY,iq,cK] [1,fO,oo,1986099,12146116,4132465,20,10010932862,b4,2406549,4393848,3957346,ri,ls,fd,f2,ls],p [bC,l,w,b,f,c,d,g,y,bu,dI,bd,bV,AN,l5,AO,cK] [2,8442892,5057933,26900167,5656995,40,20014691189,bs,2205163,7265496,oq,2100535,2537000,618724,9181936,239530,1816374],p [bC,h,b,c,W,g,yG,cw,b2,cp,bW,A,eV,z,AP,yH,AQ] [6,12934932,97671486,bO,29986034307,13965693,7580186,12557662,17321786,13395024,2382135,qW,718590,151898136,12771014,7580186,43470510],p [be,cb,e,eQ,b,f,o,d,j,y,D,e1,d1,i,AR,eY] [1,g3,7115072,6678518,30655749,1749666,20,10004928101,hU,3498543,f9,f1,6645731,19928857,fP,5035782],p [be,cb,r,e,h,b,f,o,d,j,D,e1,d1,i,fy,AR,eZ] [10,rS,112157114,rg,jj,rj,hV,200,100014295580,rK,23578370,10548450,52885126,87131456,1696523,re,jj],p [be,cb,r,e,b,f,o,d,j,D,e1,d1,i,il,la,eY] [6,gL,32436886,10253546,xe,df,bO,gR,hM,fK,jt,66588458,87136256,jE,gz,jj],p [be,cb,t,b,f,o,d,j,bX,D,e1,d1,i,il,la,eZ,Mn] [14,8212162,263909358,354736106,98939704,280,140409515476,70066019436,129833888,33009718,14767830,211706114,164281550,23807887,3320170,129833888,wZ],p [be,cb,r,e,b,f,o,d,j,bX,D,e1,i,il,la,eZ,Mo] [12,7038996,165720560,45985554,334303250,54561730,bw,120078819690,60056588088,20554998,28294044,12658140,126310850,5284895,2845860,20554998,52885126],p [be,cb,r,e,b,f,o,d,j,D,e1,i,l8,il,la,cX] [6,gL,32436886,53825274,xe,df,bO,gR,hM,fK,jt,87136256,jj,jE,gz,23016730],p [be,r,e,b,o,d,j,D,e1,d1,i,gp,l8,A5,AS,N] [1,4412188,11952758,29423536,20,lk,hU,f9,f1,2842162,18498548,2981879,6267995,1053523,fP,g3],p [be,cb,l,e,b,o,d,j,D,e1,i,gp,l8,eR,AS,yk] [1,g3,9798622,31847892,32265698,20,lk,hU,f9,f1,29867196,139717,3425833,11368648,fP,2474604],p [be,cb,e,b,o,d,j,y,D,e1,i,gp,l8,eR,Mp,iA] [1,g3,22049270,32265698,20,10011228180,hU,9798622,f9,f1,20068574,139717,3425833,11368648,1763139,fP],p [be,cb,e,b,o,d,j,y,D,e1,i,gp,l8,eR,qd,la] [1,g3,22049270,32265698,20,10011228180,hU,9798622,f9,f1,20068574,139717,3425833,11368648,1763139,fP],p [be,c,r,e,bk,b,f,o,d,j,D,i,bd,d9,Mq,yP] [3,hN,qS,25983106,r8,t8,gv,60,o4,hw,hY,rF,jE,13442034,gE,gT],p [be,c,l,t,f,o,d,j,D,d1,i,bJ,dH,x,l0,N,Mr] [2,dN,13581190,180447034,17222122,40,gG,fF,g1,38627352,77233258,23794354,75400042,-23794354,16842243,e4,e9]]
@[reducible] def c27:List FQ.C:=[p [be,c,cb,t,b,f,o,d,j,b8,d1,i,bJ,x,iu,w5,Ms] [4,4219380,2346332,289969940,8299684,19102552,80,40005718232,20018862696,oR,65434016,130825140,51109712,-41678364,-2537949,948620,121248364],p [be,c,cb,l,b,o,d,j,bX,D,d1,bJ,x,iu,w5,Mt,Mu] [2,dN,e4,56075534,60011136,40,20156617336,fF,51252740,g1,98343818,2399847,-53652587,15110948,e9,98333095,70308078],p [be,c,cb,r,e,b,o,d,j,b8,i,x,d9,iu,w5,Mv,cn] [2,dN,e4,33287882,65651822,fm,40,gG,fF,df,rU,df,56671420,gs,e9,hV,19139358],p [be,c,cb,r,e,b,f,o,d,j,M,d1,i,x,iu,w5,ef] [10,10548450,rS,112157114,rg,rj,hV,200,100014295580,rK,jj,42336676,87131456,wP,i8,re,67150098],p [be,c,l,t,h,f,o,d,j,D,d1,i,x,qf,N,gq,Mw] [1,f1,42482126,161606579,85288729,rr,20,lk,hU,f9,166096780,62410983,-85288729,14369710,g3,fP,134885927],p [be,c,r,e,b,f,o,d,j,D,i,d9,qf,N,gq,Mx] [6,jt,32436886,53825274,xe,df,bO,gR,hM,fK,87136256,26884068,jE,gL,gz,jj],p [be,c,cb,t,f,o,d,j,bX,D,d1,i,bJ,x,cv,hi,yy] [3,hN,gE,315864664,12251993,60,30262101723,hw,85937683,hY,243397584,102268697,42482126,-128419809,21868067,gT,192247151],p [be,c,cb,b,f,o,bX,b8,i,x,d9,cv,hi,iv,qg,z,dV] [9,9493605,5279247,254937908,36710827,180,24005370,21220533,51823031,-2784837,34756428,1858436,2134395,188252879,127536682,51162867,45042441066],p [be,c,cb,e,b,o,d,j,D,x,d9,cv,hi,iv,qg,z,y5] [2,dN,e4,4799694,fm,40,gG,fF,g1,df,56671420,gs,e9,94140010,39857714,rU,df],p [be,c,cb,l,t,f,o,q,j,b8,d1,i,x,cv,hi,qg,yf] [1,f1,g3,177368053,161606579,rr,20,5000714779,4000895,f9,166096780,62410983,-85288729,14369710,fP,134885927,87646566],p [be,c,cb,r,e,b,o,d,j,b8,i,x,d9,cv,hi,jX,cn] [2,dN,e4,33287882,65651822,fm,40,gG,fF,df,rU,df,56671420,gs,e9,hV,19139358],p [be,c,cb,r,e,b,o,d,j,i,d9,cv,hi,jX,My,ef] [2,dN,e4,9432850,65651822,fm,40,gG,fF,rU,8961356,gs,e9,30427264,df,g1],p [be,c,cb,t,b,f,o,d,j,b8,i,x,d9,cv,hi,jX,Mz] [4,4219380,2346332,596628212,8299684,121321976,80,40005718232,20018862696,oR,233044564,oR,36785408,-28092805,948620,153329136,325687212],p [be,c,cb,e,b,f,o,d,j,b8,i,x,d9,cv,hi,MA,MC] [4,4219380,2346332,68320402,119124453,10497207,80,40005718232,20018862696,oR,79715428,oR,36785408,10239479,948620,42504367,49291462],p [be,c,U,b,o,bX,D,b8,i,bl,x,I,d9,eT,N,iA,dV] [42,44303490,557829496,1918856926,840,112025060,36174016,62855138,1007161516,170149522,461278644,39677028,430147676,-76985895,24636486,9960510,210198058308],p [be,c,t,h,b,o,q,j,D,i,bl,I,d9,eT,N,iA,MD] [2,dN,54943179,1319841,fm,40,lk,8001790,g1,20375179,439947,df,7201568,gs,e4,e9,19922482],p [be,c,r,e,b,o,q,j,D,x,d9,eT,N,iA,ee,AT,z] [2,dN,46429946,4799694,fm,40,lk,8001790,g1,lv,32816388,gs,e4,e9,lv,18499748,rU],p [be,c,e,b,o,q,D,i,x,d9,eT,N,iA,AT,b3,cm,bh] [2,dN,98939704,fm,40,fF,g1,94140010,df,56671420,gs,e4,e9,hV,-33287882,df,16003580],p [be,c,e,b,o,q,j,b8,i,x,I,bA,d9,eT,N,iA,dx] [6,jt,45073165,qZ,bO,o4,24005370,fK,18858631,fK,49578629,1567889,61449668,-10997985,gL,gz,34616763],p [be,c,e,b,o,q,j,i,bl,x,d9,eT,N,iA,tt,h5,ef] [12,12658140,162513381,388864980,bw,gR,48010740,361979243,73998992,182563584,122899336,-21995970,7038996,2845860,39433392,3133525,28294044],p [be,c,cb,r,e,b,o,d,j,D,i,bl,x,I,d9,qd,ME] [6,jt,gL,33166342,46523586,qZ,bO,gR,hM,fK,wY,17282800,51848400,19716696,61449668,gv,gz],p [be,c,cb,r,e,b,o,d,j,D,i,bl,x,I,d9,la,tI] [6,jt,gL,33166342,46523586,qZ,bO,gR,hM,fK,wY,17282800,51848400,19716696,61449668,gz,gv],p [be,cb,r,h,b,f,o,d,j,bX,D,i,x,yQ,cV,gq,MF] [10,rS,wZ,41006394,rj,hV,200,z8,rK,rg,23578370,84566122,wP,-52885126,-10548450,re,i8],p [be,r,h,b,f,o,d,j,bX,D,i,x,yQ,cV,gq,MG,N] [10,wZ,41006394,rj,hV,200,z8,rK,rg,23578370,84566122,wP,-52885126,-10548450,re,i8,rS],p [be,cb,r,e,b,o,d,j,D,i,bl,x,I,yQ,cV,gq,MH] [6,gL,33166342,46523586,qZ,bO,gR,hM,fK,wY,17282800,51848400,19716696,55120598,-6329070,gz,gv],p [be,cb,r,h,b,f,o,d,j,bX,D,i,x,yR,cW,gq,MI] [10,rS,wZ,41006394,rj,hV,200,z8,rK,rg,23578370,84566122,wP,-49368976,3516150,re,i8],p [be,r,t,b,f,o,d,j,bX,D,i,x,I,yR,cW,gq,N] [3,36178969,17588622,t8,gv,60,30022356414,hw,6022580,hY,23607602,-6022580,i8,-712816,f1,gT,gE],p [be,cb,r,e,b,o,d,j,D,i,bl,x,I,yR,cW,gq,MJ] [6,gL,33166342,46523586,qZ,bO,gR,hM,fK,wY,17282800,51848400,19716696,57230288,dN,gz,gv],p [be,cb,r,b,f,o,d,j,D,e1,i,bl,bJ,x,I,MK,gq] [21,12318243,306976885,549803718,23261793,420,210030020718,105099029154,49514577,9778118,176819256,11566042,53724102,-19025976,38546127,12373627,4980255],p [e2,c,t,b,A,bb,bv,d,j,q7,b5,bG,ba,o,N,fA] [1,lF,8177340,48391331,20,oD,200,9978911852,oB,150,27838495,599,-14066088,oG,ou,oK],p [e2,c,t,b,bb,bv,d,j,q7,b5,bG,ba,o,N,b0,iy] [1,lF,8177340,48391331,oD,200,9978911852,oB,150,27838495,599,-14066088,oG,ou,20,oK],p [e2,c,cA,fB,r,e,t,bk,b,A,bb,d,j,b5,ql,tY] [4,cu,cC,cB,996,600,32709360,1400,f6,80,cR,eA,dw,fG,wL,cD]]
@[reducible] def c28:List FQ.C:=[p [e2,c,cA,fB,r,e,t,bk,b,bb,d,j,b5,ql,b0,iy] [4,cu,cC,cB,996,600,32709360,1400,f6,cR,eA,dw,fG,wL,80,cD],p [e2,c,cA,fB,r,e,t,bk,b,A,bb,d,j,b5,AF,cx] [4,cu,cC,cB,996,600,32709360,1400,f6,80,cR,eA,dw,fG,fJ,cD],p [e2,c,cA,l,e,b,f,A,bb,d,j,b6,bS,tW,b9,bz] [4,cu,cC,69827156,om,iW,jb,80,cR,eA,dw,41528224,jc,13772757,cB,cD],p [e2,c,cA,fB,l,e,b,f,bb,d,j,b6,bS,tW,b0,iy] [4,cu,cC,cB,69827156,om,iW,jb,cR,eA,dw,41528224,jc,13772757,80,cD],p [e2,c,cA,fB,l,e,b,f,A,bb,d,j,b6,bS,lb,ML] [4,cu,cC,cB,69827156,om,iW,jb,80,cR,eA,dw,41528224,jc,cD,11077093],p [e2,c,cA,fB,e,b,A,bb,d,j,bS,lb,jZ,cF,MM,z] [1,lF,oG,ou,27838645,48391331,20,oD,xJ,oB,599,oK,27838845,27839094,4190438,47500848],p [e2,c,cA,fB,e,b,A,q,M,bG,qm,lb,jZ,b3,cm,bh,ed] [4,cu,cC,cB,42176496,f6,80,dw,cR,fG,11076743,cD,42177296,-32709360,cR,1400,69178084],p [e2,c,cA,fB,t,b,f,A,d,j,b6,qm,lb,eM,AV,jM] [4,cu,cC,cB,451128492,61121198,132444126,80,eA,dw,111355380,21621067,cD,174621422,cR,111354580],p [e2,c,cA,fB,e,b,f,A,d,j,b6,qm,lb,eM,AV,y8] [4,cu,cC,cB,225564246,173903321,19662003,80,eA,dw,111355380,21621067,cD,61839299,cR,114209666],p [e2,c,cA,fB,l,e,b,f,A,bb,d,j,b6,qm,lb,MN] [4,cu,cC,cB,32706964,78647616,iW,jb,80,cR,eA,dw,41528224,1797045,cD,jc],p [bF,h,l,e,b,f,c,d,g,y,bu,bg,B,A,yC,eS,cK] [5,jG,ra,j5,t4,iL,jn,rM,dB,qy,iO,t7,45248592,iK,o7,jy,o7],p [bF,h,l,e,b,f,c,d,g,y,bu,bg,B,yD,cX,qe,cK] [5,jG,ra,j5,t4,iL,jn,rM,dB,qy,iO,t7,45248592,o7,iK,jy,o7],p [bF,h,l,e,b,f,c,d,g,y,bu,bg,B,yE,cX,yl,cK] [5,jG,ra,j5,t4,iL,jn,rM,dB,qy,iO,t7,45248592,o7,iK,jy,o7],p [bF,l,e,b,f,c,d,g,y,bu,cG,B,bV,yF,l1,MP,cK] [3,qA,142344688,502892021,60548083,o0,30168997752,bj,63202797,63206400,59256138,19965344,17959528,fl,89279346,ov,15801600],p [bf,b9,l,w,b,f,o,bb,d,j,y,bQ,b0,fy,AW,eY] [1,cU,hr,qV,ru,rR,cP,ct,9987588624,cT,13758761,cE,11354753,1094685,cS,eH],p [bf,b9,l,e,t,h,b,f,o,d,j,M,bQ,b0,fy,AW,eZ] [10,oM,110203190,ln,lX,rQ,298922454,98112746,lE,oU,oA,rV,oc,200115186,o5,lV,118698858],p [bf,b9,l,w,b,f,o,bb,d,j,y,bQ,b0,w7,cx,eY] [1,cU,hr,qV,ru,rR,cP,ct,9987588624,cT,13758761,cE,11354753,1094685,cS,eH],p [bf,b9,l,e,t,h,b,f,o,d,j,M,bQ,b0,w7,cx,eZ] [10,oM,110203190,ln,lX,rQ,298922454,98112746,lE,oU,oA,rV,oc,200115186,o5,lV,118698858],p [bf,l,w,b,f,o,bb,d,j,y,bQ,b0,gn,N,cx,eY] [1,hr,qV,ru,rR,cP,ct,9987588624,cT,13758761,cE,11354753,1094685,cU,cS,eH],p [bf,l,e,b,f,o,d,j,bX,M,bQ,b0,ip,gn,N,cx,eZ] [1,6719396,11794728,30752430,8951090,cP,9983335399,cT,3168512,ct,cE,14850411,4300923,2642907,cU,cS,9289332],p [bf,b9,l,e,b,o,bb,d,j,y,bQ,b0,gp,eR,cx,eY] [1,cU,7355043,1107307,36038244,cP,ct,9998141631,cT,24311768,cE,6976013,3665276,2902834,cS,5352133],p [bf,b9,l,e,b,o,d,j,y,M,bQ,b0,ip,eR,AX,cx,eZ] [1,cU,9333462,29696908,gN,cP,10012802735,cT,38972872,ct,cE,8513387,f5,23684758,1832638,cS,ct],p [bf,c,l,b,f,o,jS,bb,d,j,M,B,b7,dz,w8,z,MQ] [2,gS,j3,60156245,19250795,gK,oe,8650586,19947659726,jI,oe,23840486,14114380,gB,fj,942564,22624509],p [bf,c,e,bk,b,o,bb,bv,d,j,B,b7,hd,w9,z,cF] [1,cE,17455268,8230476,gN,cP,ct,hr,ic,cT,-7330552,7057190,cU,cS,38972872,lG],p [bf,c,l,t,b,f,o,bv,d,j,B,b7,hd,w9,eM,h4] [1,cE,9224792,20420944,24855066,14848454,cP,qV,ic,cT,22366356,7057190,cU,cS,26981424,ct],p [bf,c,l,b,f,o,jS,bb,d,j,M,B,b7,hd,w9,z,ih] [2,gS,j3,67697748,11709292,gK,oe,16192089,19947659726,jI,oe,8757480,14114380,gB,fj,31108576,eH],p [bf,c,l,e,b,f,o,q,M,B,b7,hd,w9,b3,cm,bh,eK] [1,cE,hr,17987616,ru,rR,cP,cT,ct,rG,7057190,cU,cS,15554288,ct,f5,19783143],p [bf,c,t,w,f,o,d,j,M,b0,i,bJ,dH,x,gn,N,cx] [6,r4,520623516,116040444,72659612,jF,59842979178,o2,og,196668208,16658840,82780754,241431796,-119505674,66724355,jl,fL],p [bf,c,b9,l,e,t,b,f,o,d,j,M,b0,bJ,x,ix,iy] [10,oc,oM,52712532,ln,lX,241431796,40622088,lE,oU,oA,rV,xb,rQ,wK,o5,lV],p [bf,c,l,e,t,b,f,o,d,j,M,b0,bJ,x,qh,N,wa] [10,oc,52712532,ln,lX,241431796,40622088,lE,oU,oA,rV,xb,rQ,wK,o5,oM,lV],p [bf,c,b9,l,e,t,h,b,o,d,j,b0,bJ,x,dZ,bz,cn] [10,oc,oM,12090444,ln,lX,20586112,200809708,lE,oU,oA,xb,98112746,wK,o5,lV,rV],p [bf,c,b9,l,e,t,b,f,o,d,j,M,b0,x,dZ,bz,ef] [10,oc,oM,110203190,ln,lX,298922454,98112746,lE,oU,oA,118698858,xb,wK,o5,lV,rQ]]
@[reducible] def c29:List FQ.C:=[p [bf,c,l,e,h,b,o,bX,M,bl,x,b7,bW,N,cx,z,dV] [6,r4,17065541,31012329,f5,xl,jF,3373714,og,49056373,105383628,56884904,-10995828,jl,fL,230463518,o2],p [bf,c,b,o,q,j,M,x,b7,bW,N,cx,z,ee,gl,y7,qi] [2,gS,79407040,gK,ic,f5,hs,54808446,123731272,-25347940,gB,fj,48248836,37353178,29696908,86730656,70423800],p [bf,c,e,h,b,o,q,j,M,b0,x,bW,N,cx,z,gl,ij] [16,53262992,298825424,57576132,635256320,25566176,79790638904,13494856,97933120,21778360,-67346700,35729581,12250304,4260976,535403400,88162552,260207156],p [bf,c,l,e,h,b,o,q,j,M,b0,x,bW,N,cx,z,ij] [8,26631496,88162552,237575264,6747428,317628160,12783088,xz,6747428,48966560,54970456,-55713988,34395269,6125152,2130488,311782976,196225492],p [bf,c,l,w,b,o,q,j,bl,x,b7,bW,N,cx,z,h4,tl] [6,r4,3137044,10773162,xl,jF,xu,5060571,62984870,188954610,168312880,-10995828,jl,fL,223064070,og,83570982],p [bf,c,b,o,q,j,M,i,x,bA,b7,bW,N,cx,z,y7,jR] [12,39947244,476442240,19174632,59842979178,10121142,73449840,17168884,-73449840,74706356,236612024,-44320327,9187728,3195732,450505580,89314684,94948640],p [bf,c,e,b,o,q,j,M,b0,x,bW,N,cx,z,tt,h5,ij] [2,gS,46949200,79407040,gK,ic,f5,hs,17116328,-15615354,9863960,gB,fj,71723436,3373714,6222308,54116944],p [bf,c,l,e,b,o,q,M,x,I,b7,bW,N,cx,b3,cm,bh] [3,9986811,33060957,40034351,119110560,ox,lC,lI,3635441,49056373,28442452,-5497914,lT,oN,-79306876,21997901,5060571],p [bf,c,b9,l,e,b,o,d,j,y,M,x,I,bA,b7,fw,cx] [6,r4,jl,22126112,36072900,xl,jF,59948340238,o2,105361060,og,-36724920,32119043,21997901,56884904,10995828,fL],p [bf,c,b9,l,e,b,o,d,j,y,M,x,I,bA,b7,cx,qc] [6,r4,jl,22126112,36072900,xl,jF,59948340238,o2,105361060,og,-36724920,32119043,21997901,56884904,fL,10995828],p [bf,b9,l,e,b,f,o,d,j,M,bl,x,I,bA,fu,cV,yS] [1,cU,8574720,9677426,36038244,3665276,cP,ic,cT,ct,993981,-3138877,6077942,725809,-3622189,-3328937,cS],p [bf,b9,l,e,b,f,o,d,j,M,bl,x,I,bA,dY,cW,yS] [3,lT,25724160,29032278,108114732,10995828,ox,xu,lC,lI,2981943,-9416631,18233826,2177427,-7537630,cE,oN],p [bf,b9,l,e,b,f,o,d,j,M,bl,x,I,bA,ir,ik,yS] [1,cU,8574720,9677426,36038244,3665276,cP,ic,cT,ct,993981,-3138877,6077942,725809,293252,cE,cS]]
@[reducible] def c30:List FQ.C:=[p [bx,c,r,e,b,f,o,d,j,bX,D,b0,i,B,N,wb,AY,el] [4,dl,10345444,49199864,48305004,qT,80,40043353692,ev,17416316,dj,qL,17411516,10629308,dc,os,dk,os],p [bx,c,e,b,f,o,d,j,y,D,b0,i,B,N,wb,AY,dr] [6,ly,63193488,81165664,qQ,bO,60032096056,hL,45438940,hZ,57814972,41635440,wM,hA,lR,i0,lR],p [bx,c,r,e,b,f,o,d,j,bX,D,b0,i,B,wc,dz,bz,el] [4,dl,10345444,49199864,48305004,qT,80,40043353692,ev,17416316,dj,qL,17411516,10629308,os,dc,dk,os],p [bx,c,e,b,f,o,d,j,y,D,b0,i,B,wc,dz,bz,dr] [6,ly,63193488,81165664,qQ,bO,60032096056,hL,45438940,hZ,57814972,41635440,wM,lR,hA,i0,lR],p [bx,c,r,e,b,f,o,d,j,bX,D,b0,i,B,qn,dz,yJ,el] [4,dl,10345444,49199864,48305004,qT,80,40043353692,ev,17416316,dj,qL,17411516,10629308,os,dc,dk,os],p [bx,c,l,b,f,o,d,j,D,b0,i,B,qn,dz,yJ,dr,yz] [6,ly,154071368,81165664,qQ,bO,rT,hL,hZ,275079828,87074380,wM,76086609,hA,i0,76086609,108632428],p [bx,e,h,b,f,o,d,j,bX,D,bQ,i,bd,bV,lc,cY,qo,el] [6,85380207,19552392,80429487,16787055,bO,59994270684,hL,2537856,hZ,ly,41635440,6627239,6723710,hA,27832182,i0,5522562],p [bx,e,b,f,o,d,j,y,D,bQ,i,B,lc,cY,qo,dr,wd] [6,63193488,81165664,qQ,bO,60032096056,hL,45438940,hZ,ly,41635440,wM,hA,5741934,i0,lR,16247833],p [bx,r,e,eL,b,f,o,d,j,D,B,bV,cY,qo,gr,hj,cV] [3,20817720,32548699,360,40583552,8024719,60,xw,qJ,rv,iG,21770035,2870967,358833,967116,1794165,-6459147],p [bx,r,e,eL,b,f,o,d,j,D,B,bV,qo,gr,hj,dY,cW] [3,20817720,32548699,360,40583552,8024719,60,xw,qJ,rv,iG,21770035,358833,967116,1794165,-717918,2153049],p [bx,r,e,b,f,o,d,j,D,bQ,i,B,bV,qo,dr,gr,ik] [3,13644660,36134149,40582832,8025439,60,xw,qJ,rv,3588180,7173060,iG,18182065,358833,1794165,967116,2870967],p [bH,h,b1,V,r,e,b,f,c,d,g,cs,J,bp,i,fy,he,fC] [20,fH,ey,fi,eB,hC,hF,gW,es,f8,cg,dE,26264732,i4,fo,8422441,eD,dE],p [bH,h,b1,V,r,e,b,f,c,d,g,cs,J,bp,i,l9,bn,fC] [20,fH,ey,fi,eB,hC,hF,gW,es,f8,cg,dE,11898711,i4,fo,gA,eD,dE],p [bH,h,V,e,b,f,c,d,g,cs,J,bp,i,iz,ek,A,bn,fC] [4,lU,oT,40580768,44615496,17792764,lY,40030939264,bc,13351612,2006,14616448,13757032,205112,2852693,hT,lu,13351612],p [bH,h,e,b,f,c,d,g,y,J,bp,i,B,A,em,wf,wg,ds] [6,od,40228398,73599050,r6,jh,60033364952,bP,47038310,23781183,49243232,20327880,3764546,i5,dd,15356945,j0,gC],p [bH,h,e,b,f,c,d,g,y,J,bp,i,B,wh,wi,o,wj,ds] [6,od,40228398,73599050,r6,jh,60033364952,bP,47038310,18826012,49243232,20327880,3764546,gC,i5,dd,j0,gC],p [bH,h,e,b,f,c,d,g,y,J,bp,i,B,hk,em,wk,hf,ds] [6,od,40228398,73599050,r6,jh,60033364952,bP,47038310,12384437,49243232,20327880,3764546,i5,dd,14613743,j0,gC],p [bH,e,b,f,c,d,g,y,cy,J,i,B,bV,hk,em,wl,wm,ds] [3,31161794,36799525,10006670,2045238,29994587286,bj,1423965,1783986,3195759,10163940,1882273,11047595,371601,i5,4310412,891537,2897877],p [bH,h,V,t,U,f,c,d,g,J,bp,i,dt,dH,bo,ek,A,bn] [4,lU,oT,127384172,11334248,18503788,lY,39990884428,bc,2006,43151944,41171280,27619360,70723404,-27619360,17017885,hT,lu],p [bH,h,b1,V,r,e,b,f,c,d,g,cs,J,bp,i,bo,wn,wo] [20,fH,ey,fi,eB,hC,hF,gW,es,f8,cg,dE,997409,i4,fo,lj,gA,eD],p [bH,h,r,e,b,f,c,d,g,cM,cN,dJ,i,wp,AZ,A,en,wq] [20,fH,eB,hC,hF,gW,es,f8,cg,dE,6988,i4,fo,lj,gA,ey,fi,eD],p [bH,h,b1,r,e,b,f,c,d,g,cs,J,bp,i,bo,wr,o,hg] [20,fH,ey,eB,hC,hF,gW,es,f8,cg,dE,5467,i4,fo,lj,gA,fi,eD],p [bH,h,b1,V,r,e,b,c,W,g,J,bo,I,bN,cL,bn,ws,z] [12,gU,dd,fU,9744652,128969968,hz,gd,xG,13673358,6017,30911108,58257824,oS,fM,fW,30911108,61807804],p [bH,h,b1,V,e,b,c,W,J,i,bo,I,bN,cL,bn,b3,wt,bh] [12,gU,dd,fU,qD,hz,gd,br,6017,40655760,30911108,gW,oS,fM,fW,-102492388,30911108,27346716],p [bH,h,b1,V,e,wu,b,c,W,g,J,dK,bo,bN,cL,bn,dx,z] [36,21407832,4459212,8918424,330903634,41020074,561674340,24542856,179958979926,41020074,18051,133753398,360240120,294247632,54393201,10698444,85240226,969757526],p [bH,h,b1,V,r,e,b,c,W,g,J,dK,bo,bN,cL,bn,wv,z] [12,gU,dd,fU,126260300,12454320,hz,gd,xG,13673358,6017,58257824,147426756,oS,fM,fW,27346716,294839100],p [bH,b1,V,r,e,b,f,c,d,g,cs,J,i,bo,fz,cH,cr,yT] [20,ey,fi,eB,hC,hF,gW,es,f8,cg,dE,18844255,fo,lj,-86206152,-11893240,eD,gA],p [bH,V,r,e,b,f,c,d,g,cs,J,i,bo,fz,cH,cr,yU,A] [20,fi,eB,hC,hF,gW,es,f8,cg,dE,6955574,fo,lj,-86206152,-11893240,eD,gA,ey],p [bH,b1,V,r,e,b,f,c,d,g,cs,cy,J,i,bo,hh,cr,yV] [20,ey,fi,eB,hC,hF,gW,es,f8,cg,dE,fH,6961041,fo,lj,-86206152,eD,gA],p [bH,r,e,b,f,c,d,g,cM,ld,cN,i,wp,I,B0,wq,A,en] [6,11615884,51697737,75481323,fM,jh,60012484248,bP,8719202,od,8112,8711996,-8719202,gA,-2876212,j0,i5,dd],p [bH,b1,V,r,e,b,f,c,d,g,cs,cy,J,i,bo,I,ww,cr] [6,i5,dd,11615884,51697737,75481323,fM,jh,60012484248,bP,8719202,691760,3530930,8711996,-8719202,gA,2876212,j0],p [bL,h,b1,V,r,e,b,f,c,d,g,cs,J,bp,i,fy,he,fC] [10,gQ,f3,fQ,fa,iI,iM,hS,fq,fE,cz,ez,13132414,hP,fV,4211337,fb,ez]]
@[reducible] def c31:List FQ.C:=[p [bL,h,V,r,e,b,f,c,d,g,cs,J,i,iz,ek,A,bn,fC] [12,7136484,2973024,18144772,187515534,141154558,46070222,8914812,120027043974,br,18130026,5952,92428186,hP,4904017,1486344,3566040,18130026],p [bL,h,e,b,f,c,d,g,y,J,bp,i,B,A,em,wf,wg,ds] [3,lH,28304433,rx,ll,j4,30008492198,bj,15328724,11890560,24621479,18354171,qX,jd,jx,7678367,jC,gV],p [bL,h,e,b,f,c,d,g,y,J,bp,i,B,wh,wi,o,wj,ds] [3,lH,28304433,rx,ll,j4,30008492198,bj,15328724,9412915,24621479,18354171,qX,gV,jd,jx,jC,gV],p [bL,h,e,b,f,c,d,g,y,J,bp,i,B,hk,em,wk,hf,ds] [3,lH,28304433,rx,ll,j4,30008492198,bj,15328724,6192098,24621479,18354171,qX,jd,jx,7306781,jC,gV],p [bL,r,e,b,f,c,d,g,cy,J,i,B,bV,hk,em,wl,wm,ds] [3,6766320,32585635,rx,ll,j4,xv,bj,lH,3195873,11587851,qX,11047522,jd,jx,4310556,jC,2897862],p [bL,h,V,t,U,f,c,d,g,J,bp,i,dt,dH,bo,ek,A,bn] [6,ff,et,232027260,25191450,30485912,eC,59986326948,bP,2976,70187902,80867306,44158964,119735344,-44158964,28256891,eG,eu],p [bL,h,b1,V,r,e,b,f,c,d,g,cs,J,bp,i,bo,wn,wo] [10,gQ,f3,fQ,fa,iI,iM,hS,fq,fE,cz,ez,498403,hP,fV,lg,i1,fb],p [bL,h,r,e,b,f,c,d,g,cM,cN,dJ,i,wp,AZ,A,en,wq] [10,gQ,fa,iI,iM,hS,fq,fE,cz,ez,3206,hP,fV,lg,i1,f3,fQ,fb],p [bL,h,b1,r,e,b,f,c,d,g,cs,J,bp,i,bo,wr,o,hg] [10,gQ,f3,fa,iI,iM,hS,fq,fE,cz,ez,2469,hP,fV,lg,i1,fQ,fb],p [bL,h,b1,V,e,b,c,y,J,i,dK,bo,I,ck,bN,cL,bn,dW] [6,ff,eG,et,jB,i9,eC,13673052,2975,rN,2010660,6031980,20395600,6722548,oz,gX,eu,bP],p [bL,h,b1,V,e,b,c,W,J,i,bo,I,bN,cL,bn,b3,wt,bh] [6,ff,eG,et,jB,i9,eC,bP,2975,36708342,15455756,hS,oz,gX,eu,-67627048,15455756,13673052],p [bL,h,b1,V,e,wu,b,c,W,g,J,dK,bo,bN,cL,bn,dx,z] [18,10704726,2229516,4459536,198212398,20509578,280837170,13372218,89979490422,20509578,8925,66876846,180120960,147124614,27196641,5349060,59000624,501259274],p [bL,h,b1,V,r,e,b,c,W,g,J,dK,bo,bN,cL,bn,wv,z] [6,ff,eG,et,79510202,6227472,i9,eC,xv,6836526,2975,29128808,73713372,oz,gX,eu,13673052,147419550],p [bL,b1,V,r,e,b,f,c,d,g,cs,J,i,bo,fz,cH,cr,yT] [10,f3,fQ,fa,iI,iM,hS,fq,fE,cz,ez,9422295,fV,lg,-43103344,-5947070,fb,i1],p [bL,V,r,e,b,f,c,d,g,cs,J,i,bo,fz,cH,cr,yU,A] [10,fQ,fa,iI,iM,hS,fq,fE,cz,ez,3477878,fV,lg,-43103344,-5947070,fb,i1,f3],p [bL,b1,V,r,e,b,f,c,d,g,cs,cy,J,i,bo,hh,cr,yV] [10,f3,fQ,fa,iI,iM,hS,fq,fE,cz,ez,gQ,3480347,fV,lg,-43103344,fb,i1],p [bL,r,e,b,f,c,d,g,cM,ld,cN,i,wp,I,B0,wq,A,en] [3,13998250,25848738,37740648,gX,j4,30006242028,bj,4359518,lH,4035,4355921,-4359518,i1,-1438144,jC,jd,jx],p [bL,b1,V,r,e,b,f,c,d,g,cs,cy,J,i,bo,I,ww,cr] [3,jd,jx,13998250,25848738,37740648,gX,j4,30006242028,bj,4359518,345977,1765481,4355921,-4359518,i1,1438144,jC],p [bI,h,b1,V,r,e,b,f,c,d,g,cs,J,bp,i,fy,he,fC] [20,oJ,hv,hI,hD,1135497544,766187476,489342784,i6,200859071176,cg,e7,144094344,rC,369704372,46215917,hO,e7],p [bI,h,b1,V,r,e,b,f,c,d,g,cs,J,bp,i,l9,bn,fC] [20,oJ,hv,hI,hD,1135497544,766187476,489342784,i6,200859071176,cg,e7,65255767,rC,369704372,gb,hO,e7],p [bI,h,V,e,b,f,c,d,g,cs,J,bp,i,iz,ek,A,bn,fC] [2,6524630,2718554,113559217,76619799,48933227,7484560,20085897655,bs,36969685,997,40773108,36977797,5257,7883332,1359278,3262266,36969685],p [bI,h,e,b,f,c,d,g,y,J,bp,i,B,A,em,wf,wg,ds] [3,9786945,114868527,x7,54914998,11226840,30091884683,bj,129401783,65247327,135114803,55458810,iJ,2038917,4077831,42138218,4893399,g0],p [bI,h,e,b,f,c,d,g,y,J,bp,i,B,wh,wi,o,wj,ds] [3,9786945,114868527,x7,54914998,11226840,30091884683,bj,129401783,51653938,135114803,55458810,iJ,g0,2038917,4077831,4893399,g0],p [bI,h,e,b,f,c,d,g,y,J,bp,i,B,hk,em,wk,hf,ds] [3,9786945,114868527,x7,54914998,11226840,30091884683,bj,129401783,33982715,135114803,55458810,iJ,2038917,4077831,40099301,4893399,g0],p [bI,e,b,f,c,d,g,y,cy,J,i,B,bV,hk,em,wl,wm,ds] [3,175493533,x7,54914998,11226840,29970634671,bj,8151771,9786945,17535150,55458810,iJ,60625006,2038917,4077831,23651736,4893399,15903546],p [bI,h,b1,V,r,e,b,f,c,d,g,J,bp,i,dt,bo,wn,wo] [20,oJ,hv,hI,hD,lD,oh,lw,i6,lN,cg,5446593,rC,oL,e7,li,gb,hO],p [bI,h,r,e,b,f,c,d,g,J,bp,i,dt,bo,B1,A,yW,cr] [20,oJ,hD,lD,oh,lw,i6,lN,cg,8996,rC,oL,e7,li,gb,hv,hI,hO],p [bI,h,b1,r,e,b,f,c,d,g,J,bp,i,dt,bo,wr,o,hg] [20,oJ,hv,hD,lD,oh,lw,i6,lN,cg,8499,rC,oL,e7,li,gb,hI,hO],p [bI,h,b1,V,r,e,b,c,W,g,J,bo,I,bN,cL,bn,ws,z] [12,fX,fr,f4,52198048,726981652,dS,fh,59924965800,75034200,5975,xd,319705592,oE,ib,f7,xd,339259972],p [bI,h,b1,V,e,b,c,W,J,i,bo,I,bN,cL,bn,b3,wt,bh] [12,fX,fr,f4,t1,dS,fh,br,5975,221835240,xd,489342784,oE,ib,f7,-561124036,xd,150068400],p [bI,h,b1,V,e,wu,b,c,W,g,J,dK,bo,bN,cL,bn,dx,z] [36,117443340,24467004,48933972,1871032468,225102600,2259954468,134722080,179774897400,225102600,17925,734014176,1976939928,1614815868,298499067,58720788,466506632,5320753652],p [bI,h,b1,V,r,e,b,c,W,g,J,dK,bo,bN,cL,bn,wv,z] [12,fX,fr,f4,691609232,87570468,dS,fh,59924965800,75034200,5975,319705592,809048376,oE,ib,f7,150068400,1618082340]]
@[reducible] def c32:List FQ.C:=[p [bI,b1,V,r,e,b,f,c,d,g,J,i,dt,bo,fz,cH,cr,yT] [20,hv,hI,hD,lD,oh,lw,i6,lN,cg,103324555,oL,e7,li,z6,-65246300,hO,gb],p [bI,V,r,e,b,f,c,d,g,J,i,dt,bo,fz,cH,cr,yU,A] [20,hI,hD,lD,oh,lw,i6,lN,cg,38078758,oL,e7,li,z6,-65246300,hO,gb,hv],p [bI,b1,V,r,e,b,f,c,d,g,cy,J,i,dt,bo,hh,cr,yV] [20,hv,hI,hD,lD,oh,lw,i6,lN,cg,oJ,38087257,oL,e7,li,z6,hO,gb],p [bI,r,e,b,f,c,d,g,cy,J,dK,dt,I,hh,cr,MW,A,yW] [48,887360176,2059733442,2504339430,508904370,179629440,479399726400,240000000000,156591120,64800,4804,14412,1109163558,639379952,78294384,-143539365,32622672,65245296],p [bI,b1,V,e,b,f,c,d,g,cy,J,i,dK,dt,bo,I,ww,cr] [18,12233502,24466986,1244351414,656396614,123417514,67361040,179774897400,90000000000,11410422,57946308,539372998,31538585,175081553,-80465798,173438561,47311248,29360394],p [bY,h,b1,V,r,e,b,f,c,d,g,cs,J,bp,i,fy,he,fC] [4,eE,dO,eb,8092,227099548,153237504,97868548,dM,xC,bc,i3,28818844,jA,73940896,9243181,dR,i3],p [bY,h,V,e,b,f,c,d,g,cs,J,bp,i,iz,ek,A,bn,fC] [2,rn,rk,113567981,76620775,48932251,775866,20085888913,bs,36966777,1003,40767258,36984609,10115,7882843,qB,rs,36966777],p [bY,h,e,b,f,c,d,g,y,J,bp,i,B,A,em,wf,wg,ds] [2,rn,76580974,88943034,36609992,775866,20061254510,bs,86265928,43498213,90076524,36974494,6886854,qB,rk,28092155,rs,o6],p [bY,h,e,b,f,c,d,g,y,J,bp,i,B,wh,wi,o,wj,ds] [2,rn,76580974,88943034,36609992,775866,20061254510,bs,86265928,34435958,90076524,36974494,6886854,o6,qB,rk,rs,o6],p [bY,h,e,b,f,c,d,g,y,J,bp,i,B,hk,em,wk,hf,ds] [2,rn,76580974,88943034,36609992,775866,20061254510,bs,86265928,22655123,90076524,36974494,6886854,qB,rk,26732865,rs,o6],p [bY,e,b,f,c,d,g,y,cy,J,i,B,bV,hk,em,wl,wm,ds] [1,58498824,44471517,18304996,hQ,9990210581,b4,2716290,iU,152582767,18487247,3443427,20208337,jw,iS,154621638,iY,5301184],p [bY,h,b1,V,r,e,b,f,c,d,g,J,bp,i,dt,bo,wn,wo] [4,eE,dO,eb,8092,301045240,79291812,23922856,dM,39949977164,bc,1089301,jA,147886588,i3,-73945692,15767709,dR],p [bY,h,r,e,b,f,c,d,g,J,bp,i,dt,bo,B1,A,yW,cr] [4,eE,8092,301045240,79291812,23922856,dM,39949977164,bc,1800,jA,147886588,i3,-73945692,15767709,dO,eb,dR],p [bY,h,b1,r,e,b,f,c,d,g,J,bp,i,dt,bo,wr,o,hg] [4,eE,dO,8092,301045240,79291812,23922856,dM,39949977164,bc,1667,jA,147886588,i3,-73945692,15767709,eb,dR],p [bY,h,b1,V,r,e,b,c,W,g,J,bo,I,bN,cL,bn,ws,z] [12,j1,jz,iX,52209848,726981620,dS,jm,59924965746,75034254,6013,xc,319705624,oF,jH,j2,xc,339259844],p [bY,h,b1,V,e,b,c,W,J,i,bo,I,bN,cL,bn,b3,wt,bh] [12,j1,jz,iX,779191468,dS,jm,br,6013,221846964,xc,489342740,oF,jH,j2,-561135584,xc,150068508],p [bY,h,b1,V,e,wu,b,c,W,g,J,dK,bo,bN,cL,bn,dx,z] [36,5400001800,24467220,48933900,1871056070,225102762,2259954468,13965588,179774897238,225102762,18039,734014110,1976939568,1614816024,298499085,58720752,466518334,5320765354],p [bY,h,b1,V,r,e,b,c,W,g,J,dK,bo,bN,cL,bn,wv,z] [12,j1,jz,iX,691621096,87570372,dS,jm,59924965746,75034254,6013,319705624,809048364,oF,jH,j2,150068508,1618082340],p [bY,b1,V,e,b,f,c,d,g,cs,J,i,dK,bo,I,fz,cH,cr] [6,4077870,8155650,356429169,277159383,jH,2327598,60100050339,bP,58361531,1752430878,121437311,10513829,-26820044,57810887,-896196816,-900000300,9786792],p [bY,b1,V,e,b,f,c,d,g,cs,cy,J,i,dK,bo,I,hh,cr] [6,4077870,8155650,356429169,277159383,jH,2327598,60100050339,bP,58361531,900000300,1748627394,121437311,10513829,-26820044,57810887,-896196816,9786792],p [bY,b1,V,e,b,f,c,d,g,cy,J,i,dK,dt,bo,I,ww,cr] [6,4077870,8155650,414790700,218797852,41138164,2327598,59924965746,bP,3803484,3541021026,179798842,10513829,58361531,-26820044,57810887,896196816,9786792],p [be,c,r,t,h,b,f,o,d,j,D,d1,i,bd,N,B2,B3,el] [5,5274225,48550051,7528506,r8,143697100,18329975,100,xE,xn,11789185,21168338,51094234,i8,2932915,jr,1185775,jr],p [be,c,r,e,b,f,o,d,j,D,d1,i,bd,N,B2,B3,dr] [3,hN,qS,4197242,t8,gv,60,o4,hw,hY,30129694,rF,jE,gE,lq,gT,lq],p [be,c,r,t,h,b,f,o,d,j,D,d1,i,bd,B4,wx,B5,el] [5,5274225,48550051,7528506,r8,143697100,18329975,100,xE,xn,11789185,21168338,51094234,i8,jr,2932915,1185775,jr],p [be,c,r,e,b,f,o,d,j,D,d1,i,bd,B4,wx,B5,dr] [3,hN,qS,4197242,t8,gv,60,o4,hw,hY,30129694,rF,jE,lq,gE,gT,lq],p [be,c,r,t,h,b,f,o,d,j,D,d1,i,bd,B6,wx,yP,el] [5,5274225,48550051,7528506,r8,143697100,18329975,100,xE,xn,11789185,21168338,51094234,i8,jr,2932915,1185775,jr],p [be,c,r,e,b,f,o,d,j,D,d1,i,bd,B6,wx,yP,dr] [3,hN,qS,4197242,t8,gv,60,o4,hw,hY,30129694,rF,jE,lq,gE,gT,lq],p [be,r,e,h,b,f,o,d,j,D,e1,i,B,N,B7,cX,B8,el] [5,56078557,1282667,r8,134885927,27141148,100,xE,xn,11789185,5274225,43565728,17622346,1043774,1889141,26442563,1185775,jr],p [be,r,e,b,f,o,bb,d,j,D,e1,i,B,B7,cX,B8,dr] [3,qS,5126773,85288729,lv,60,6998788,o4,hw,14072299,hN,rF,1859062,gE,5299077,gT,3894144],p [bi,b9,bz,l,w,b,f,o,bb,d,j,y,bQ,b0,fy,B9,eY] [4,cC,cB,43708520,800,iW,jb,80,cR,39957174232,dw,om,cu,49948956,1797045,cD,jc],p [bi,b9,bz,l,e,t,b,f,o,d,j,bX,M,bQ,b0,fy,B9,eZ] [20,gx,gY,r9,gH,241991756,rW,fS,400,199975579612,h1,iQ,hq,ob,354319388,48633269,gy,237888264],p [bi,b9,bz,l,w,b,f,o,bb,d,j,y,bQ,b0,w7,da,eY] [4,cC,cB,43708520,800,iW,jb,80,cR,39957174232,dw,om,cu,49948956,jk,cD,jc]]
@[reducible] def c33:List FQ.C:=[p [bi,b9,bz,l,e,t,h,b,f,o,d,j,M,bQ,b0,w7,da,eZ] [20,gx,gY,r9,gH,lr,iQ,rW,fS,400,lM,h1,hq,ob,354319388,fk,gy,237888264],p [bi,bz,l,w,b,f,o,bb,d,j,y,bQ,b0,gn,N,da,eY] [4,cB,43708520,800,iW,jb,80,cR,39957174232,dw,om,cu,49948956,jk,cC,cD,jc],p [bi,bz,l,e,b,f,o,d,j,bX,M,bQ,b0,ip,gn,N,da,eZ] [28,12884424,63967884,429834672,1032509552,322447716,560,279530226296,139704768728,40232880,147615636,46180232,205657036,241991756,62757049,16087596,18869648,187848516],p [bi,b9,bz,l,w,b,f,o,bb,d,j,y,bQ,b0,gp,da,eY] [2,iN,jD,8376133,400,t3,588560,40,hp,19996557952,oV,38734548,oa,15989060,13478127,iR,14067387],p [bi,b9,bz,l,e,b,o,d,j,y,M,bQ,b0,ip,eR,AX,da,eZ] [4,cC,cB,43707120,153532872,f6,80,40105650200,dw,190003392,cR,cu,17884468,1400,x6,fJ,cD,cR],p [bi,c,e,bk,b,o,bb,bv,d,j,B,b7,hd,wa,qp,z,cF] [1,lF,27839244,16912314,48391331,20,oD,10927130,xJ,oB,wL,7722151,oG,ou,oK,47500848,27839094],p [bi,c,l,t,b,f,o,bb,bv,d,j,B,b7,hd,wa,qp,eM] [1,lF,10926930,8177640,34471709,13919622,20,oD,200,xJ,oB,13772557,7722151,oG,ou,oK,13919772],p [bi,c,l,e,b,f,o,q,M,bd,b7,hd,wa,qp,b3,cm,bh,eK] [2,oa,21854260,35154935,t3,fJ,40,oV,hp,jk,15444302,iN,jD,iR,20764112,hp,700,39648044],p [bi,c,bz,t,w,f,o,d,j,M,b0,i,bJ,dH,x,gn,N,da] [12,r1,g2,1292166696,251218716,193562524,bw,za,g4,g5,420995324,62441164,193566724,rP,-256830568,151364563,g9,gc],p [bi,c,b9,bz,l,e,t,b,f,o,d,j,M,b0,bJ,x,ix,MY] [20,ob,gx,gY,86094076,gH,lr,rP,x4,400,lM,h1,hq,321333508,iQ,iD,fk,gy],p [bi,c,l,e,t,b,f,o,d,j,M,b0,bJ,x,qh,N,qq,eo] [20,ob,86094076,gH,lr,rP,x4,400,lM,h1,hq,321333508,iQ,iD,fk,gx,gY,gy],p [bi,c,b9,l,e,t,b,o,d,j,b0,bJ,x,dZ,fA,wy,cn,yM] [4,cu,cC,1531224,42176496,32709360,82208948,80,eA,dw,80467772,55678188,-55678188,13772407,cB,cD,cR,13500892],p [bi,c,b9,r,e,b,o,d,j,b8,i,x,b7,dZ,fA,wy,cn,it] [4,cu,cC,31178136,343536264,f6,80,eA,dw,fG,190003392,fG,253601356,wL,cB,cD,x6,fS],p [bi,c,b9,l,e,t,b,f,o,d,j,M,b0,x,dZ,fA,wy,ef] [20,ob,gx,r9,gH,lr,rW,fS,400,lM,h1,237888264,321333508,iD,fk,gY,gy,iQ],p [bi,c,bz,e,b,o,d,j,y,M,i,x,I,bA,b7,bW,N,wy] [12,r1,g2,64583008,hW,bw,zc,g4,303790164,g5,qz,wS,66225662,66221462,xk,-42200061,g9,gc],p [bi,c,b9,bz,e,w,b,o,y,M,i,x,I,bA,b7,fw,da,dV] [12,r1,g9,g2,368368972,303785964,hW,bw,4200,g5,qz,wS,66225662,66221462,xk,ji,gc,g4],p [bi,c,b9,bz,b,o,q,j,M,x,b7,fw,da,ee,gl,z,ts,MZ] [4,cu,cC,cB,f6,80,lL,700,cR,138430308,307749220,fJ,cD,82751820,76766436,113236956,27072532,186592188],p [bi,c,b9,bz,l,e,h,b,o,q,j,M,b0,x,da,yY,z,yZ] [4,cu,cC,cB,43708520,153532872,700,f6,80,lL,700,cR,11288692,-21088648,cD,19044569,190003392,132445024],p [bi,c,b9,bz,e,b,o,q,j,M,x,b7,fw,da,ee,gl,z,gj] [4,cu,cC,cB,124394792,f6,80,lL,700,cR,45134214,121157032,fJ,cD,51653122,14569040,175434352,66223562],p [bi,c,b9,bz,l,e,b,o,q,M,x,I,b7,fw,da,b3,cm,bh] [12,r1,g9,g2,131125560,195708568,hW,bw,g4,g5,69179080,fS,xk,ji,gc,z7,x5,4200],p [bi,c,b9,bz,b,o,q,j,b8,x,b7,fw,da,h5,z,yM,jR,N0] [4,cu,cC,cB,f6,80,lL,700,fG,fG,253601356,fJ,cD,76766436,113236956,186590788,451480836,x6],p [bi,c,b9,bz,b,o,q,j,b8,x,b7,fw,da,h5,z,yi,h4,jN] [4,cu,cC,cB,f6,80,lL,700,fG,fG,253601356,fJ,cD,76766436,113236956,fS,x6,186590788],p [bi,c,b9,bz,e,b,o,q,j,M,b0,x,da,yY,h5,z,it,yZ] [2,oa,iN,jD,62197396,96782662,40,xJ,350,hp,5643646,-10543974,iR,9522197,7284520,87717176,700,66222162],p [bi,c,b9,bz,e,b,o,d,j,y,M,i,x,I,bA,b7,da,qc] [12,r1,g9,g2,64583008,hW,bw,zc,g4,303790164,g5,qz,wS,66225662,66221462,xk,gc,ji],p [bi,b9,bz,l,e,t,b,f,o,d,j,M,bJ,x,fu,cV,eo,Ba] [20,gx,gY,86094076,gH,lr,rP,x4,400,lM,h1,hq,iQ,iD,wO,wN,gy,fk],p [bi,bz,l,e,t,b,f,o,d,j,M,bJ,x,fu,cV,eo,Bb,N] [20,gY,86094076,gH,lr,rP,x4,400,lM,h1,hq,iQ,iD,wO,wN,gy,fk,gx],p [bi,b9,bz,r,e,b,o,d,j,M,bl,x,I,fu,cV,eo,z,Bc] [12,g9,g2,qz,63265644,hW,bw,za,g4,g5,x5,334064928,4200,211232444,-19791528,gc,569993376,ji],p [bi,b9,bz,l,e,b,f,o,q,M,x,fu,cV,eo,b3,cm,bh,Ba] [20,gx,gY,r9,gH,rW,fS,400,h1,hq,iD,wO,wN,gy,-109543232,-132448524,7000,fk],p [bi,bz,l,e,b,f,o,q,M,x,fu,cV,eo,b3,cm,bh,Bb,N] [20,gY,r9,gH,rW,fS,400,h1,hq,iD,wO,wN,gy,-109543232,-132448524,7000,fk,gx],p [bi,b9,bz,l,e,b,o,q,M,x,I,fu,cV,eo,b3,cm,bh,Bc] [12,g9,g2,131125560,195708568,hW,bw,g4,g5,69179080,fS,211232444,-19791528,gc,z7,x5,4200,ji],p [bi,b9,bz,l,e,t,b,f,o,d,j,M,bJ,x,dY,cW,eo,N2] [60,34473420,27609480,258282228,713652792,328629696,1711464144,397324572,1200,598734702120,299367361560,316319220,397345572,-713664792,-1029972284,ob,40434960,186334767],p [bi,e,b,f,o,d,j,M,bl,bJ,x,dY,cW,eo,Bd,N,qq,z] [12,65245890,574746834,1980246,bw,za,g4,g5,129141114,1984446,322175052,207257108,cu,gc,-40217715,g9,g2,554151408]]
@[reducible] def c34:List FQ.C:=[p [bi,l,e,b,o,q,M,x,I,dY,cW,eo,Bd,N,qq,b3,cm,bh] [12,131125560,195708568,hW,bw,g4,g5,69179080,fS,217829620,cu,gc,-42200061,g9,g2,z7,x5,4200],p [bi,b9,bz,e,b,o,d,j,y,M,i,x,I,bA,dY,cW,eo,N3] [12,g9,g2,64583008,hW,bw,zc,g4,303790164,g5,qz,wS,66225662,66221462,217829620,cu,gc,ji],p [bi,b9,bz,l,e,b,f,o,d,j,M,bQ,bl,bJ,x,I,ik,eo] [2,iN,jD,14152372,22419136,80524150,11874862,40,lL,oV,hp,992830,5510063,2191825,3794390,9683737,2305758,iR],p [bf,c,l,e,t,h,b,f,o,d,j,M,b0,bd,N,wb,bz,el] [20,66578740,220406380,78567204,5444528,114981316,720764880,73305520,31957720,zd,99755167200,122416400,333651632,122919972,15312880,js,5326220,js],p [bf,c,l,w,b,f,o,bb,d,j,y,b0,bd,N,wb,bz,dr] [2,gS,j3,7969794,72076488,rZ,gK,hs,19970798508,jI,23138782,16051632,rG,gB,eH,fj,eH],p [bf,c,l,e,t,h,b,f,o,d,j,M,b0,bd,wc,dz,iy,el] [20,66578740,220406380,78567204,5444528,114981316,720764880,73305520,31957720,zd,99755167200,122416400,333651632,122919972,js,15312880,5326220,js],p [bf,c,l,w,b,f,o,bb,d,j,y,b0,bd,wc,dz,iy,dr] [2,gS,j3,7969794,72076488,rZ,gK,hs,19970798508,jI,23138782,16051632,rG,eH,gB,fj,eH],p [bf,c,l,e,t,h,b,f,o,d,j,M,b0,bd,qn,dz,w8,el] [20,66578740,220406380,78567204,5444528,114981316,720764880,73305520,31957720,zd,99755167200,122416400,333651632,122919972,js,15312880,5326220,js],p [bf,c,l,b,o,bb,d,j,b0,B,qn,dz,w8,dr,z,At,N4] [1,cE,hr,gN,cP,ct,ic,cT,27853346,-5535025,8727634,cU,cS,8727634,38972872,qV,15768411],p [bf,c,l,w,b,f,o,q,M,b0,B,qn,dz,w8,dr,b3,cm,bh] [2,gS,j3,oe,67697748,11709292,gK,jI,hs,65018192,8757480,19783143,gB,fj,19783143,27517522,hs,3373714],p [bf,l,e,b,f,o,bb,d,j,q7,M,bQ,bd,bV,lc,cY,fD,el] [3,18188688,11376741,108114732,10995828,ox,2783268,29936361858,lC,14872269,15579192,9986811,11761174,12945304,lT,19973625,oN,3894798],p [bf,l,w,b,f,o,bb,d,j,y,bd,lc,cY,fD,dr,wd,cV] [2,j3,7969794,72076488,rZ,gK,hs,19970798508,jI,23138782,rG,gB,2929622,fj,eH,4944971,-6657874],p [bf,l,w,b,f,o,bb,d,j,y,bd,lc,fD,dr,wd,dY,cW] [6,66121914,23909382,216229464,21991656,jF,og,59912395524,o2,69416346,13136220,jl,fL,22624509,14834913,-2130992,gS],p [bf,l,w,b,f,o,bb,d,j,y,bQ,B,lc,fD,dr,wd,ik] [2,j3,oe,67697748,11709292,gK,hs,19975177248,jI,27517522,3728252,8757480,gB,fj,eH,4944971,2929622],p [bf,l,e,b,f,o,bb,d,j,y,bd,bV,cY,fD,gr,hj,cV] [1,hr,3556606,36038244,3665276,cP,ct,9974301145,cT,471282,2189370,eH,1464811,cS,cU,fj,-3328937],p [bf,e,bk,b,o,bb,bv,d,j,B,fD,gr,hj,dY,cW,z,cF] [3,52365804,24691428,119110560,ox,lI,33060957,xu,lC,-21991656,oN,lT,fL,-1065496,cE,116918616,52691814],p [bf,l,t,b,f,o,bv,d,j,B,fD,gr,hj,dY,cW,eM,h4] [3,27674376,61262832,74565198,44545362,ox,5386581,xu,lC,67099068,oN,lT,fL,-1065496,cE,80944272,lI],p [bf,l,b,f,o,jS,bb,d,j,M,B,fD,gr,hj,dY,cW,z,ih] [6,66121914,203093244,35127876,jF,10773162,48576267,59842979178,o2,10773162,26272440,fL,jl,3195732,-2130992,gS,93325728,22624509],p [bf,l,e,b,f,o,q,M,B,fD,gr,hj,dY,cW,b3,cm,bh,eK] [3,33060957,53962848,101546622,lG,ox,lC,lI,13136220,oN,lT,fL,-1065496,cE,46662864,lI,5060571,js],p [bf,l,e,b,f,o,bb,d,j,y,bQ,B,bV,fD,gr,hj,ik] [1,hr,5745976,ru,rR,cP,ct,9974301145,cT,471282,1864126,rG,eH,cS,cU,fj,1464811],p [bf,c,e,b,o,q,j,bl,x,b7,bW,N,cx,z,N5,h4,N6,yi] [350,1165127950,1890992612,13896232000,559260100,1745420226025,295199975,2617350130,8007020580,8014657140,-951363680,267975400,93208850,13640505200,30994038,2142287000,30994038,4565033570]]
@[reducible] def c35:List FQ.C:=[p [bH,h,r,e,b,f,c,d,g,cM,cN,dJ,i,bd,A,en,wz,wA,du] [20,fH,eB,172325790,xo,60436890,es,f8,cg,dE,28740563,i4,fo,28732042,ey,fi,gC,eD,gC],p [bH,h,r,e,b,f,c,d,g,cM,cN,dJ,i,bd,hl,wB,wC,wD,du] [20,fH,eB,172325790,xo,60436890,es,f8,cg,dE,51524474,i4,fo,28732042,fi,11888669,ey,eD,gC],p [bH,h,r,e,b,f,c,d,g,cM,cN,dJ,i,bd,hm,hl,wE,wF,du] [20,fH,eB,172325790,xo,60436890,es,f8,cg,dE,69353705,i4,fo,28732042,ey,fi,9411329,eD,gC],p [bH,e,fA,b,f,c,d,g,cM,ld,cN,i,bd,en,hm,hl,wG,wH,du] [20,172736014,eB,xo,60436890,es,200155311656,cg,66963172,fH,138721035,67759600,28732042,2475831,ey,2478849,86206152,eD,gC],p [bL,h,r,e,b,f,c,d,g,cM,cN,dJ,i,bd,A,en,wz,wA,du] [10,gQ,fa,86162460,x3,30218490,fq,fE,cz,ez,14370331,hP,fV,14366074,f3,fQ,gV,fb,gV],p [bL,h,r,e,b,f,c,d,g,cM,cN,dJ,i,bd,hl,wB,wC,wD,du] [10,gQ,fa,86162460,x3,30218490,fq,fE,cz,ez,25761968,hP,fV,14366074,fQ,5944103,f3,fb,gV],p [bL,h,r,e,b,f,c,d,g,cM,cN,dJ,i,bd,hm,hl,wE,wF,du] [10,gQ,fa,86162460,x3,30218490,fq,fE,cz,ez,34676365,hP,fV,14366074,f3,fQ,4705483,fb,gV],p [bL,e,fA,b,f,c,d,g,cM,ld,cN,i,bd,en,hm,hl,wG,wH,du] [10,113668528,fa,x3,30218490,fq,99995752852,cz,6180424,gQ,69360475,61180570,14366074,1237917,f3,1239603,43103344,fb,gV],p [bL,h,b1,V,e,b,c,W,g,z3,z4,J,bo,I,bN,cL,bn,ws,z] [6,ff,eG,et,jB,i9,eC,xv,6836526,21252586,21252586,2975,15455756,7876222,oz,gX,eu,36708342,115914662],p [bI,h,r,e,b,f,c,d,g,cM,cN,dJ,i,bd,A,en,wz,wA,du] [10,32623150,10514,488910195,461932315,165832815,37422800,z9,cz,184864196,78842943,203897082,184852186,gb,6796390,13592770,g0,16311330,g0],p [bI,h,r,e,b,f,c,d,g,cM,cN,dJ,i,bd,wB,wC,o,wD,du] [10,32623150,10514,488910195,461932315,165832815,37422800,z9,cz,184864196,141369094,203897082,184852186,gb,g0,6796390,13592770,16311330,g0],p [bI,h,r,e,b,f,c,d,g,cM,cN,dJ,i,bd,hm,wE,Be,wF,du] [10,32623150,10514,488910195,461932315,165832815,37422800,z9,cz,184864196,190302465,203897082,184852186,gb,6796390,39419659,13592770,16311330,g0],p [bI,e,fA,b,f,c,d,g,cM,ld,cN,i,B,en,hm,hl,wG,wH,du] [10,567759286,10514,383093738,244671392,37422800,100429504046,cz,184853682,32623150,380608495,184862700,157677154,6795771,6796390,6796999,236520232,16311330,g0],p [bI,h,V,t,f,c,d,g,z3,z4,J,bp,i,dt,dH,bo,ek,A,bn] [4,iP,jq,459637232,198191868,iT,39949977200,bc,110878788,110878788,1994,208339236,100402172,26457092,316951008,-137335880,79157917,j8,ju],p [bY,h,r,e,b,f,c,d,g,cM,cN,dJ,i,bd,A,en,wz,wA,du] [4,eE,8092,195564130,184772922,66333130,dM,xC,bc,i3,31537157,jA,73940896,31535418,dO,eb,lJ,dR,lJ],p [bY,h,r,e,b,f,c,d,g,cM,cN,dJ,i,bd,wB,wC,o,wD,du] [4,eE,8092,195564130,184772922,66333130,dM,xC,bc,i3,56547634,jA,73940896,31535418,lJ,dO,eb,dR,lJ],p [bY,h,r,e,b,f,c,d,g,cM,cN,dJ,i,bd,hm,wE,Be,wF,du] [4,eE,8092,195564130,184772922,66333130,dM,xC,bc,i3,76120951,jA,73940896,31535418,dO,15767843,eb,dR,lJ],p [bY,e,fA,b,f,c,d,g,cM,ld,cN,i,B,en,hm,hl,wG,wH,du] [4,227107640,8092,153237504,97868548,dM,40171789964,bc,73937600,eE,739194261,73948988,63070836,2718313,dO,2718787,681558992,dR,lJ],p [bY,h,V,t,f,c,d,g,z3,z4,J,bp,i,dt,dH,bo,ek,A,bn] [12,j1,iX,1378935144,594583420,jm,119849931492,br,332642280,332642280,6018,625021520,301214332,79367368,950862860,-412009648,237475699,jz,j2],p [bi,c,l,e,t,h,b,f,o,d,j,M,b0,bd,N,qq,Bf,Bg,wI] [10,16492940,109271300,56830543,54771616,66224262,413579875,70333435,200,99789117020,49894560260,52719870,160666754,fk,5745570,4601580,o1,6739160,o1],p [bi,c,l,w,b,f,o,bb,d,j,y,b0,bd,N,qq,Bf,Bg,wJ] [2,oa,21854260,4493109,t3,fJ,40,hp,19974094407,oV,16271003,21675890,jk,iN,jD,oQ,iR,oQ],p [bi,c,l,e,t,h,b,f,o,d,j,M,b0,bd,Bh,dz,fA,Bi,wI] [10,16492940,109271300,56830543,54771616,66224262,413579875,70333435,200,99789117020,49894560260,52719870,160666754,fk,o1,5745570,4601580,6739160,o1],p [bi,c,l,w,b,f,o,bb,d,j,y,b0,bd,Bh,dz,fA,Bi,wJ] [2,oa,21854260,4493109,t3,fJ,40,hp,19974094407,oV,16271003,21675890,jk,oQ,iN,jD,iR,oQ],p [bi,c,l,e,t,h,b,f,o,d,j,M,b0,bd,Bj,dz,Bk,qp,wI] [10,16492940,109271300,56830543,54771616,66224262,413579875,70333435,200,99789117020,49894560260,52719870,160666754,fk,o1,5745570,4601580,6739160,o1],p [bi,c,l,w,b,f,o,bb,d,j,y,b0,bd,Bj,dz,Bk,qp,wJ] [2,oa,21854260,4493109,t3,fJ,40,hp,19974094407,oV,16271003,21675890,jk,oQ,iN,jD,iR,oQ],p [bi,l,e,t,h,b,f,o,d,j,q7,M,bQ,bd,Bl,Bm,cY,Bn,wI] [6,41920528,24641425,13949168,25549206,248147925,ji,bO,59897112464,29936736156,23642252,31631922,9895764,32538503,3447342,2760948,77925114,4043496,14295282],p [bi,l,e,b,f,o,bb,d,j,y,bQ,B,bV,Bl,Bm,cY,Bn,wJ] [1,10927130,4514754,39111633,9279698,20,oD,9980263850,oB,1352148,lF,jk,4514954,oG,ou,3457331,oK,2382547],p [bi,c,b9,bz,e,b,o,q,j,M,x,bA,b7,da,yY,N8,z,N9,yZ] [8,13194352,4596456,3681264,203629620,387130648,160,eA,1400,42175896,-34890676,14567640,50266416,5391328,25343153,1457044,380006784,1457044,272187868]]
end _F545_0
private theorem _k0:W.ok 1 _F545_0.c0=true:=by decide +kernel
private theorem _k1:W.ok 2 _F545_0.c1=true:=by decide +kernel
private theorem _k2:W.ok 3 _F545_0.c2=true:=by decide +kernel
private theorem _k3:W.ok 4 _F545_0.c3=true:=by decide +kernel
private theorem _k4:W.ok 5 _F545_0.c4=true:=by decide +kernel
private theorem _k5:W.ok 6 _F545_0.c5=true:=by decide +kernel
private theorem _k6:W.ok 7 _F545_0.c6=true:=by decide +kernel
private theorem _k7:W.ok 8 _F545_0.c7=true:=by decide +kernel
private theorem _k8:W.ok 9 _F545_0.c8=true:=by decide +kernel
private theorem _k9:W.ok 10 _F545_0.c9=true:=by decide +kernel
private theorem _k10:W.ok 12 _F545_0.c10=true:=by decide +kernel
private theorem _k11:W.ok 13 _F545_0.c11=true:=by decide +kernel
private theorem _k12:W.ok 13 _F545_0.c12=true:=by decide +kernel
private theorem _k13:W.ok 13 _F545_0.c13=true:=by decide +kernel
private theorem _k14:W.ok 13 _F545_0.c14=true:=by decide +kernel
private theorem _k15:W.ok 13 _F545_0.c15=true:=by decide +kernel
private theorem _k16:W.ok 14 _F545_0.c16=true:=by decide +kernel
private theorem _k17:W.ok 14 _F545_0.c17=true:=by decide +kernel
private theorem _k18:W.ok 15 _F545_0.c18=true:=by decide +kernel
private theorem _k19:W.ok 15 _F545_0.c19=true:=by decide +kernel
private theorem _k20:W.ok 15 _F545_0.c20=true:=by decide +kernel
private theorem _k21:W.ok 15 _F545_0.c21=true:=by decide +kernel
private theorem _k22:W.ok 15 _F545_0.c22=true:=by decide +kernel
private theorem _k23:W.ok 15 _F545_0.c23=true:=by decide +kernel
private theorem _k24:W.ok 16 _F545_0.c24=true:=by decide +kernel
private theorem _k25:W.ok 16 _F545_0.c25=true:=by decide +kernel
private theorem _k26:W.ok 16 _F545_0.c26=true:=by decide +kernel
private theorem _k27:W.ok 16 _F545_0.c27=true:=by decide +kernel
private theorem _k28:W.ok 16 _F545_0.c28=true:=by decide +kernel
private theorem _k29:W.ok 16 _F545_0.c29=true:=by decide +kernel
private theorem _k30:W.ok 17 _F545_0.c30=true:=by decide +kernel
private theorem _k31:W.ok 17 _F545_0.c31=true:=by decide +kernel
private theorem _k32:W.ok 17 _F545_0.c32=true:=by decide +kernel
private theorem _k33:W.ok 17 _F545_0.c33=true:=by decide +kernel
private theorem _k34:W.ok 17 _F545_0.c34=true:=by decide +kernel
private theorem _k35:W.ok 18 _F545_0.c35=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70F32u1078:Rules53 .f 32 ⟨10000450,350,-9438278,3809261,3991601,-7800262,-1722341,0,1071348,10200682,0,5000000000,-2760486,20,243760,0,59517⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩
   ·exact W.g13 _k11 0 Q9 Q7 Q8 F8 G0 F7 re ez ezr t0 l0 y0 m0
   ·rcases step53 k (-1) with m1|m1
    ·exact W.g13 _k11 1 Q9 Q7 Q8 h.q.hr G0 F7 Q1 re ut t0 l0 y0 m1
    ·rcases step53 r (0) with m2|m2
     ·exact W.g13 _k11 2 Q9 h.q.hi F8 F7 Q1 re un ezr t0 l0 y0 m1 m2
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m4|m4
      ·exact W.g15 _k18 0 Q9 Q7 F8 F7 Q1 ut ay ez erz t0 l0 y0 m8 m2 m4
      ·rcases step53 e (0) with m5|m5
       ·exact W.g13 _k11 3 Q9 Q8 F8 G0 F7 Q1 ut t0 l0 y0 m1 m2 m5
       ·exact W.g13 _k11 4 Q9 Q7 F8 F7 Q1 ut ez erz t0 l0 y0 m2 m5
   ·exact W.g14 _k16 0 Q9 Q7 F8 G0 F7 Q1 ut ez erz t0 l0 y0 m8 u5
   ·exact W.g14 _k16 0 Q9 Q7 F8 G0 F7 Q1 ut ez erz t0 l0 y0 m8 u5
   ·exact W.g14 _k16 0 Q9 Q7 F8 G0 F7 Q1 ut ez erz t0 l0 y0 m8 u5
   ·exact W.g14 _k16 0 Q9 Q7 F8 G0 F7 Q1 ut ez erz t0 l0 y0 m8 u5
   ·exact W.g14 _k16 0 Q9 Q7 F8 G0 F7 Q1 ut ez erz t0 l0 y0 m8 u5
  ·exact W.g13 _k11 5 Q9 F0 h.q.he.1 Q7 Q8 F8 F7 un ut ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with m0|m0
   ·exact False.elim (W.f6 _k5 0 Q7 ez kwz tf m0)
   ·rcases splitMultiple53 hb0 (by decide) (-2) with m1|m1
    ·exact W.g13 _k11 6 Q9 F0 Q8 F8 F7 un ut uk ez kz kwz y0 m1
    ·rcases h.zeros60 with ⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2,k8,p2⟩|⟨m2,u2,k8,p2⟩|⟨m2,u2,k8,p2⟩|⟨m2,u2,k8,p2⟩|⟨m2,u2,k8,p2⟩
     ·exact W.g13 _k11 7 Q9 F0 h.q.he.1 F8 G0 F7 uk ez kz y0 m0 m1 m2
     ·rcases step53 k (-1) with m4|m4
      ·exact W.g13 _k11 8 Q9 F0 h.q.he.1 Q7 G0 F7 Q1 ut ez y0 m0 m1 m4
      ·rcases step53 a (1) with m5|m5
       ·rcases h.vCases with u0|⟨u0,n1,n2,n4,Q0,n9⟩
        ·exact W.g14 _k16 1 Q9 F0 F8 G0 F7 Q1 ut y0 m0 m1 u2 m4 m5 u0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u0
         exact W.g13 _k11 9 Q9 F0 Q8 F8 F7 Q1 kz kwz y0 m0 u0 n9 ve
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u0|u0
        ·exact False.elim (W.f2 _k1 0 ay m5 u0)
        ·rcases step53 r (8) with u1|u1
         ·exact W.g13 _k11 10 Q9 F0 Q8 F8 F7 Q1 ut kz y0 m0 m1 m4 u1
         ·rcases step53 w (0) with u4|u4
          ·exact W.g13 _k11 11 Q9 F0 h.b0 F8 F7 Q1 ut ez kz y0 m1 u1 u4
          ·exact W.g13 _k11 12 Q9 F0 Q7 F8 G0 F7 Q1 ut ez tf y0 u1 u4
     ·exact W.g14 _k16 2 Q9 F0 Q6 Q7 F8 G0 F7 Q1 ut ez tf y0 u2 k8
     ·exact W.g14 _k16 2 Q9 F0 Q6 Q7 F8 G0 F7 Q1 ut ez tf y0 u2 k8
     ·exact W.g14 _k16 2 Q9 F0 Q6 Q7 F8 G0 F7 Q1 ut ez tf y0 u2 k8
     ·exact W.g14 _k16 2 Q9 F0 Q6 Q7 F8 G0 F7 Q1 ut ez tf y0 u2 k8
     ·exact W.g14 _k16 2 Q9 F0 Q6 Q7 F8 G0 F7 Q1 ut ez tf y0 u2 k8
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have F0:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m7,m6⟩|⟨m7,m6⟩
  ·rcases hf with m0|m0
   ·rcases more (by omega) with m1|m1
    ·exact W.g15 _k18 1 F0 Q7 Q8 h.bi h.so h.cz un ut av cm hg ie m6 m0 m1
    ·exact W.g14 _k16 3 F0 Q7 Q8 h.bi h.so h.cz un ut cm hg ie m7 m6 m1
   ·rcases more (by omega) with m1|m1
    ·exact W.g15 _k18 2 F0 Q7 Q8 h.q.ha h.bi h.so h.cz un ut cm hg ie m7 m6 m1
    ·exact W.g14 _k16 3 F0 Q7 Q8 h.bi h.so h.cz un ut cm hg ie m7 m6 m1
  ·exact W.g14 _k16 4 F0 Q7 h.bi h.so h.cz un ut cm hg ie gr her m7 m6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g16 _k24 0 Q9 Q7 Q8 h.q.ha F8 G0 F7 un ut hg ie hk hL wax0 wax1 m0
    ·exact W.g15 _k18 3 Q9 Q7 Q8 F8 G0 F7 un ut hg ie hk hL wax0 wax1 m0
   ·rcases nu with m0|m0
    ·exact W.g16 _k24 1 Q9 Q7 Q8 h.q.ha F8 G0 F7 un ut hg ie hk wax0 wax1 wax3 m0
    ·exact W.g15 _k18 4 Q9 Q7 Q8 F8 G0 F7 un ut hg ie hk wax0 wax1 wax3 m0
   ·rcases nu with m0|m0
    ·exact W.g16 _k24 2 Q9 Q7 Q8 h.q.ha F8 G0 F7 un ut hg ie hk wax0 wax1 wax3 m0
    ·rcases step53 w (10) with m1|m1
     ·exact W.g15 _k18 5 Q9 Q8 F8 G0 F7 un ut hg ie hk wax0 wax1 wax3 m0 m1
     ·exact W.g14 _k16 5 Q9 Q7 Q8 F8 G0 F7 un ut ie hk m3 wax1 wax3 m1
   ·exact W.g14 _k16 6 Q9 h.q.hs F8 G0 F7 re un ut ie hk rv m3 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g16 _k24 3 Q7 Q8 h.q.ha F8 G0 F7 re un ut cm ie hk lmu m3 y m0
   ·rcases h.bucket hg with m1|⟨m1,m9⟩|⟨m1,m9⟩|⟨m1,m9⟩
    ·exact False.elim (W.f1 _k0 0 m3 m1)
    ·exact W.g15 _k18 6 Q7 h.q.hr F8 G0 F7 re un ut ie hk lmu m3 y m0 m9
    ·rcases nearDiv53 nuq with m2|⟨m2,u2⟩
     ·exact W.g15 _k18 7 h.q.he.2 Q7 F8 G0 F7 un ut ie hk lmu y m0 m1 m9 m2
     ·exact W.g15 _k18 8 h.q.hs F8 G0 F7 re un ut ie hk rv y m1 m9 m2 u2
    ·exact W.g15 _k18 9 Q7 h.q.hr F8 G0 F7 re un ut cm ie hk lmu y m0 m9
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F3:=h.q.ha;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u7⟩|⟨m3,u7⟩|⟨m3,u7⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k7 0 Q7 Q8 F3 h.b0 G0 hg hw high.eq wax0)
   ·exact False.elim (W.f8 _k7 1 Q7 Q8 F3 h.b0 G0 hg hw high.eq wax0)
   ·exact W.g15 _k18 10 Q9 Q7 Q8 G0 F7 un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact W.g15 _k18 11 Q9 F0 Q7 Q8 F8 G0 F7 un ut hg ie la high.eq wax0 wax1
   ·exact W.g15 _k18 12 Q9 Q7 Q8 F8 G0 F7 un ut hg ie la high.eq wax0 wax1 wax3
   ·rcases step53 r (22) with m0|m0
    ·rcases splitGap53 h.q.hp (by decide) (10) with m1|m1
     ·exact False.elim (W.f9 _k8 0 h.q.he.2 Q7 Q8 F3 h.b0 G0 hg high.eq wax0 m1)
     ·exact False.elim (W.f9 _k8 1 Q7 F3 h.b0 G0 hg ie high.eq wax0 m0 m1)
    ·rcases h.highCash64 high with ⟨m1,m9⟩|m1|⟨m1,m9,u8,k0⟩|⟨m1,m9,u8,k0⟩
     ·exact W.g15 _k18 13 Q9 F0 Q7 Q8 F8 G0 F7 av ie high.eq m3 wax0 wax2 m0 m1
     ·rcases h.vCases with m2|⟨m2,u2,k8,p2,p9,p5⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with m4|m4
       ·exact W.g15 _k18 14 Q9 F0 h.q.hi F8 F7 un ut high.eq m3 wax0 wax2 m0 m1 m2 m4
       ·exact W.g15 _k18 15 Q9 F0 h.q.hi Q7 F8 F7 un ut ie high.eq m3 wax0 wax2 m1 m4
      ·exact W.g15 _k18 16 Q9 F0 Q8 F8 G0 F7 Q1 hg ie high.eq wax0 wax2 m2 u2 p5
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
      ·exact False.elim (W.f2 _k1 1 ay m9 m2)
      ·rcases step53 k (20) with m4|m4
       ·exact W.g16 _k24 4 Q9 F0 Q7 Q8 G0 F7 Q1 ut ya hg ie high.eq wax0 wax2 m2 m4
       ·rcases h.vCases with m5|⟨m5,n3,n5,n6,n7,n8⟩
        ·rcases step53 r (23) with u0|u0
         ·exact False.elim (W.f5 _k4 0 hg high.eq wax0 m9 m4 u0)
         ·exact W.g14 _k16 7 Q9 F0 F8 G0 F7 Q1 ut ie m3 wax0 wax2 m4 m5 u0
        ·exact False.elim (W.f1 _k0 1 m9 n3)
     ·exact W.g15 _k18 17 Q9 F0 h.q.he.2 Q7 h.b0 F8 G0 F7 Q1 ut hg high.eq wax0 wax2 u8
   ·exact W.g15 _k18 18 Q9 Q7 Q8 F8 F7 un ut ie lm high.eq high.w2 m3 wax0 wax1 wax2
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact W.g15 _k18 19 Q9 F0 Q7 Q8 F8 F7 un ut ie lm high.eq high.w2 m3 wax0 y7
    ·exact W.g15 _k18 20 Q9 F0 Q7 Q8 F8 F7 un ut ie lm high.eq high.w2 m3 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g15 _k18 21 F0 Q7 Q8 F3 F8 F7 un ut ie lm la high.eq m3 u7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g15 _k18 22 F0 Q7 Q8 F3 F8 F7 un ut ie lm la high.eq m3 u7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g15 _k18 23 F0 Q7 Q8 F8 F7 un ut ie lm la high.eq high.w2 m3 u7 y
theorem certJoin70F32u1088:Rules53 .f 32 ⟨34911842,2456046,-30632811,7186716,8130290,-15316406,-3117082,0,2145535,10779273,0,5000000000,-5490316,20,478639,0,119194⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F7:=h.cz;have F8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩
   ·exact W.g13 _k11 13 Q9 F8 h.so F7 re un ez ezr erz t0 l0 y0 m0
   ·rcases step53 r (0) with m1|m1
    ·rcases step53 k (-1) with m2|m2
     ·exact W.g13 _k11 14 Q9 h.q.he.1 h.q.hv.1 h.q.hr h.so F7 Q1 ut ez t0 l0 y0 m2
     ·exact W.g13 _k11 15 Q9 h.q.hi F8 F7 Q1 re un ezr t0 l0 y0 m1 m2
    ·rcases h.vCases with m2|⟨m2,u2,k8,p2,p9,p5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m4|m4
      ·exact W.g15 _k18 24 Q9 F8 F7 Q1 ut ay ez erz t0 l0 y0 m8 m1 m2 m4
      ·rcases step53 e (0) with m5|m5
       ·exact W.g13 _k11 16 Q9 Q8 F8 h.so F7 Q1 ut t0 l0 y0 m1 m2 m5
       ·exact W.g13 _k11 17 Q9 F8 F7 Q1 ut ez erz t0 l0 y0 m1 m2 m5
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m2
      exact W.g14 _k16 8 Q9 h.q.hi F8 F7 Q1 t0 l0 y0 m8 m2 u2 p5 ve vr
   ·exact W.g14 _k16 9 Q9 Q8 F8 F7 Q1 ut av ez erz t0 l0 y0 m8 u5
   ·exact W.g14 _k16 9 Q9 Q8 F8 F7 Q1 ut av ez erz t0 l0 y0 m8 u5
   ·exact W.g14 _k16 9 Q9 Q8 F8 F7 Q1 ut av ez erz t0 l0 y0 m8 u5
   ·exact W.g14 _k16 9 Q9 Q8 F8 F7 Q1 ut av ez erz t0 l0 y0 m8 u5
   ·exact W.g14 _k16 9 Q9 Q8 F8 F7 Q1 ut av ez erz t0 l0 y0 m8 u5
  ·exact W.g13 _k11 18 Q9 F0 h.q.he.1 h.q.hv.1 Q8 F8 F7 un ut ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with m0|m0
   ·exact False.elim (W.f6 _k5 0 h.q.hv.1 ez kwz tf m0)
   ·rcases splitMultiple53 hb0 (by decide) (-2) with m1|m1
    ·exact W.g13 _k11 19 Q9 F0 h.q.he.2 F8 F7 un ut uk ez kz kwz y0 m1
    ·rcases h.vCases with m2|⟨m2,u2,k8,p2,p9,p5⟩
     ·exact W.g13 _k11 20 Q9 F0 h.q.he.2 F8 h.so F7 un ut ez y0 m0 m1 m2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m2
      rcases h.neg hz with m4|⟨m4,u6⟩
      ·exact W.g13 _k11 21 Q9 F0 h.q.hi F8 F7 Q1 tf y0 m2 p2 p5 ve m4
      ·exact W.g13 _k11 22 Q9 F0 Q8 F8 F7 Q1 kz tf y0 m2 p5 ve u6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q8:=h.q.hv.2;have F0:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m7,m6⟩|⟨m7,m6⟩
  ·rcases hf with m0|m0
   ·rcases more (by omega) with m1|m1
    ·exact W.g15 _k18 25 F0 Q6 h.q.hv.1 Q8 h.bi h.so h.cz un ut av cm hg m6 m0 m1
    ·exact W.g14 _k16 10 F0 Q6 Q8 h.bi h.so h.cz un ut uv cm hg m7 m6 m1
   ·rcases more (by omega) with m1|m1
    ·exact W.g15 _k18 26 F0 Q6 Q8 h.q.ha h.bi h.so h.cz un ut av cm hg m7 m6 m1
    ·exact W.g14 _k16 10 F0 Q6 Q8 h.bi h.so h.cz un ut uv cm hg m7 m6 m1
  ·exact W.g14 _k16 11 F0 Q8 h.bi h.so h.cz un ut uv cm ie gr her m7 m6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g16 _k24 5 Q9 Q6 Q8 h.q.ha F8 G0 F7 un ut av hg hk hL wax0 wax1 m0
    ·exact W.g15 _k18 27 Q9 Q6 Q8 F8 G0 F7 un ut uv hg hk hL wax0 wax1 m0
   ·rcases nu with m0|m0
    ·exact W.g16 _k24 6 Q9 Q6 Q8 h.q.ha F8 G0 F7 un ut av hg hk wax0 wax1 wax3 m0
    ·exact W.g15 _k18 28 Q9 Q6 Q8 F8 G0 F7 un ut uv hg hk wax0 wax1 wax3 m0
   ·rcases nu with m0|m0
    ·exact W.g16 _k24 7 Q9 Q6 Q8 h.q.ha F8 G0 F7 un ut av hg hk wax0 wax1 wax3 m0
    ·rcases splitGap53 h.q.hp (by decide) (7) with m1|m1
     ·rcases step53 w (10) with m2|m2
      ·exact W.g15 _k18 29 Q9 Q6 Q8 F8 F7 un ut hg hk wax0 wax1 wax3 m0 m1 m2
      ·exact W.g14 _k16 12 Q9 Q6 Q7 Q8 G0 F7 un ut hk m3 wax1 wax3 m1 m2
     ·exact W.g14 _k16 13 Q9 Q8 F8 G0 F7 un ut uv ie hk m3 wax1 wax3 m1
   ·rcases h.vCases with m0|⟨m0,m8,u5,u9,p4,p3⟩
    ·rcases step53 w (1) with m1|m1
     ·rcases step53 k (-1) with m2|m2
      ·exact False.elim (W.f6 _k5 1 Q7 h.q.hs re ie hk m1 m2)
      ·exact W.g14 _k16 14 Q9 h.q.hr F8 F7 re un ut hk hs m3 wax0 wax2 m0 m2
     ·exact W.g14 _k16 15 Q9 Q6 Q7 Q8 F8 G0 F7 un ut hk m3 wax0 wax2 m1
    ·have vr:=hv m0
     rcases splitGap53 h.q.hp (by decide) (0) with m1|m1
     ·exact False.elim (W.f2 _k1 2 Q6 vr m1)
     ·exact W.g14 _k16 16 Q9 Q8 F8 G0 F7 h.pay.pole.1 ie hk m3 wax0 wax2 m0 p3 m1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g16 _k24 8 Q6 Q8 h.q.ha F8 G0 F7 re un ut av cm hk lmu m3 y m0
   ·rcases h.bucket hg with m1|⟨m1,m9⟩|⟨m1,m9⟩|⟨m1,m9⟩
    ·exact False.elim (W.f1 _k0 0 m3 m1)
    ·exact W.g15 _k18 30 Q6 Q8 F8 G0 F7 re un ut hk rv lmu m3 y m0 m9
    ·rcases nearDiv53 nuq with m2|⟨m2,u2⟩
     ·exact W.g15 _k18 31 Q6 Q8 F8 G0 F7 un ut uv hk lmu y m0 m1 m9 m2
     ·rcases h.vCases with m4|⟨m4,u6,k4,k5,p6,p8⟩
      ·rcases step53 w (1) with m5|m5
       ·rcases step53 k (-1) with u0|u0
        ·exact False.elim (W.f6 _k5 1 Q7 h.q.hs re ie hk m5 u0)
        ·exact W.g15 _k19 0 h.q.hr F8 F7 re un ut hk hs y m1 m9 m2 u2 m4 u0
       ·exact W.g15 _k19 1 Q6 Q7 Q8 F8 G0 F7 un ut hk y m1 m9 m2 u2 m5
      ·have vr:=hv m4
       rcases splitGap53 h.q.hp (by decide) (0) with m5|m5
       ·exact False.elim (W.f2 _k1 2 Q6 vr m5)
       ·exact W.g15 _k19 2 Q8 F8 G0 F7 h.pay.pole.1 ie hk y m1 m9 m2 u2 m4 p8 m5
    ·exact W.g15 _k19 3 Q6 Q8 F8 G0 F7 re un ut cm hk rv lmu y m0 m9
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u7⟩|⟨m3,u7⟩|⟨m3,u7⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k7 0 Q7 Q8 h.q.ha h.b0 G0 hg hw high.eq wax0)
   ·exact False.elim (W.f8 _k7 1 Q7 Q8 h.q.ha h.b0 G0 hg hw high.eq wax0)
   ·exact W.g15 _k19 4 Q9 Q7 Q8 G0 F7 un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact W.g15 _k19 5 Q9 F0 Q8 F8 G0 F7 un ut uv hg ie la high.eq wax0 wax1
   ·exact W.g15 _k19 6 Q9 Q8 F8 G0 F7 un ut uv hg ie la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (11) with m0|m0
    ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
     ·rcases step53 r (22) with m2|m2
      ·exact W.g15 _k19 7 Q9 F0 Q7 Q8 h.q.ha F7 un ut hg ie la high.eq wax0 wax2 m2
      ·rcases h.highCash64 high with ⟨m4,u6⟩|m4|⟨m4,u6,k4,k5⟩|⟨m4,u6,k4,k5⟩
       ·exact W.g15 _k19 8 Q9 F0 Q6 Q8 F8 G0 F7 av high.eq m3 wax0 wax2 m1 m2 m4
       ·exact W.g15 _k19 9 Q9 F0 Q6 h.q.hi F8 F7 un ut high.eq m3 wax0 wax2 m1 m2 m4
       ·exact W.g15 _k19 10 Q9 F0 Q6 Q7 Q8 G0 F7 h.pay.pole.1 ut hg high.eq wax0 wax2 m0 u6
       ·exact False.elim (W.f9 _k8 2 Q6 Q7 h.b0 G0 hg high.eq wax0 m0 k4)
     ·exact False.elim (W.f6 _k5 2 Q6 hg high.eq wax0 m0 m9 k0)
    ·exact W.g14 _k16 17 Q9 F0 Q8 F8 G0 F7 un ut uv ie m3 wax0 wax2 m0
   ·rcases h.vCases with m0|⟨m0,m8,u5,u9,p4,p3⟩
    ·exact W.g15 _k19 11 Q9 Q6 Q8 F8 F7 un ut lm high.eq high.w2 m3 wax0 wax1 wax2 m0
    ·exact W.g15 _k19 12 Q9 Q6 Q8 F8 F7 h.pay.pole.1 high.eq high.w2 m3 wax0 wax1 wax2 m0 m8 p3
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact W.g15 _k19 13 Q9 F0 Q6 Q8 F8 F7 un ut lm high.eq high.w2 high.w5 m3 wax0 y7
    ·exact W.g15 _k19 14 Q9 F0 Q6 Q8 F8 F7 un ut lm high.eq high.w2 high.w5 m3 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g15 _k19 15 F0 Q6 Q8 F8 G0 F7 un ut lm la high.eq high.w2 m3 u7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g15 _k19 16 F0 Q6 Q8 F8 G0 F7 un ut lm la high.eq high.w2 m3 u7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g15 _k19 17 F0 Q6 Q8 F8 G0 F7 un ut lm la high.eq high.w2 m3 u7 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70F64u354w0:Rules53 .f 64 ⟨32402856,16200099,-25212982,5595685,7011406,6939190,-2429754,1178919,2153049,50,0,5000000000,-4877768,20,322372,0,119611⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact W.g15 _k19 18 h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.so h.cz un ut yn ezr kz l0 y0
  ·exact W.g15 _k19 19 h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut yn ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.neg hz with m0|⟨m0,m8⟩
   ·exact W.g15 _k19 20 h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz un ut yn kz tf y0 m0
   ·exact W.g15 _k19 21 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut uv yn tf y0 m0 m8
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m7,m6⟩|⟨m7,m6⟩
  ·rcases hf with m0|m0
   ·rcases more (by omega) with m1|m1
    ·exact W.g16 _k24 9 h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av yn cm hg ie m6 m0 m1
    ·exact W.g16 _k24 10 h.q.hL h.q.hi h.bi h.so h.cz un ut uv yn cm hg ie m7 m6 m1
   ·rcases more (by omega) with m1|m1
    ·exact W.g16 _k24 11 h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av yn cm hg ie m7 m6 m1
    ·exact W.g16 _k24 10 h.q.hL h.q.hi h.bi h.so h.cz un ut uv yn cm hg ie m7 m6 m1
  ·exact W.g16 _k24 12 h.q.hL h.q.hi h.bi h.so h.cz un ut uv yn cm ie gr her m7 m6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q5:=h.q.he.1;have Q9:=h.q.hc;have F1:=h.q.hi;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g17 _k30 0 Q9 Q5 F1 F8 G0 F7 un ut av yn hg ie hk hL wax0 wax1 m0
    ·exact W.g17 _k30 1 Q9 F1 F8 G0 F7 un ut uv yn hg ie hk hL wax0 wax1 m0
   ·rcases nu with m0|m0
    ·exact W.g17 _k30 2 Q9 Q5 F1 F8 G0 F7 un ut av yn hg ie hk wax0 wax1 wax3 m0
    ·exact W.g17 _k30 3 Q9 F1 F8 G0 F7 un ut uv yn hg ie hk wax0 wax1 wax3 m0
   ·rcases nu with m0|m0
    ·exact W.g17 _k30 4 Q9 Q5 F1 F8 G0 F7 un ut av yn hg ie hk wax0 wax1 wax3 m0
    ·rcases splitGap53 h.q.hp (by decide) (15) with m1|m1
     ·exact W.g17 _k30 5 Q9 h.q.he.2 F8 G0 F7 un ut yn hg ie hk wax0 wax1 wax3 m0 m1
     ·exact W.g16 _k24 13 Q9 F1 F8 G0 F7 un ut uv yn ie hk m3 wax1 wax3 m1
   ·exact W.g16 _k24 14 Q9 Q5 F1 h.q.hs F8 G0 F7 un ut yn hk rv m3 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g17 _k30 6 F1 h.q.ha F8 G0 F7 un ut av yn cm ie hs rv lmu m3 y m0
   ·rcases nearDiv53 nuq with m1|⟨m1,m9⟩
    ·exact W.g17 _k30 7 F1 F8 G0 F7 un ut uv yn cm ie hk lmu m3 y m0 m1
    ·rcases h.bucket hg with m2|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩
     ·exact False.elim (W.f1 _k0 2 m3 m2)
     ·exact W.g17 _k30 8 Q5 F1 h.q.hs F8 G0 F7 un ut yn hk rv m3 y m1 m9 u2
     ·exact W.g17 _k30 9 Q5 F1 h.q.hs F8 G0 F7 un ut yn hk rv y m1 m9 m2 u2
     ·exact W.g17 _k30 10 Q5 F1 F8 G0 F7 un ut yn cm ie hk rv y m0 m1 u2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q5:=h.q.he.1;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u7⟩|⟨m3,u7⟩|⟨m3,u7⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k7 2 Q7 Q8 F3 h.b0 G0 hg hw high.eq wax0)
   ·exact False.elim (W.f8 _k7 3 Q7 Q8 F3 h.b0 G0 hg hw high.eq wax0)
   ·exact W.g16 _k24 15 Q9 Q7 F3 G0 F7 un ut yn hg ie la hw high.eq wax0 wax1 wax2
   ·rcases step53 r (57) with m0|m0
    ·exact W.g16 _k24 16 Q9 F0 Q7 G0 F7 un ut av yn hg ie la high.eq wax0 wax1 m0
    ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
     ·exact W.g16 _k24 17 Q9 F0 Q5 F1 F8 G0 F7 un ut yn m3 wax0 wax1 m0 m1
     ·exact W.g16 _k24 18 Q9 F0 F1 F8 G0 F7 Q1 yn hg ie high.eq wax0 wax1 m1 m9 k9
   ·exact W.g16 _k24 19 Q9 Q5 F1 F8 F7 un ut av yn hg ie la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with m0|m0
    ·exact W.g16 _k24 20 Q9 F0 F1 Q7 F8 F7 un ut av yn hg la high.eq wax0 wax2 m0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m1|m1
     ·exact W.g16 _k24 21 Q9 F0 Q5 F1 F8 F7 un ut ay ie high.eq m3 wax0 wax2 m0 m1
     ·rcases h.vCases with m2|⟨m2,u2,k8,p2,p9,p5⟩
      ·exact W.g16 _k24 22 Q9 F0 Q5 F1 F8 G0 F7 un ut m3 wax0 wax2 m0 m1 m2
      ·exact False.elim (W.f2 _k1 3 ya m1 u2)
   ·rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9,p4⟩|⟨m0,m8,u5,u9,p4⟩
    ·exact W.g16 _k24 23 Q9 F1 F8 F7 uv av ay ie lm high.eq high.w2 m3 wax0 wax1 wax2 m0
    ·rcases splitGap53 h.q.hp (by decide) (21) with m1|m1
     ·rcases h.vCases with m2|⟨m2,u2,k8,p2,p9,p5⟩
      ·rcases step53 r (42) with m4|m4
       ·exact False.elim (W.f7 _k6 0 Q7 Q8 F3 hg lm high.eq m8 m4)
       ·exact W.g16 _k24 24 Q9 F3 F8 F7 Q1 ut yn high.eq m3 wax0 wax1 wax2 u5 m1 m2 m4
      ·exact False.elim (W.f7 _k6 1 h.q.he.2 Q8 hg high.eq high.w2 m1 m2 u2)
     ·rcases h.vCases with m2|⟨m2,u2,k8,p2,p9,p5⟩
      ·rcases h.highCash64 high with ⟨m4,u6⟩|m4|⟨m4,u6,k4,k5⟩|⟨m4,u6,k4,k5⟩
       ·exact False.elim (W.f1 _k0 3 m0 m4)
       ·exact W.g16 _k24 25 Q9 Q5 F1 F8 F7 Q1 ut yn high.eq m3 wax0 wax1 wax2 m1 m2 m4
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m5|m5
        ·exact False.elim (W.f2 _k1 1 ay u6 m5)
        ·exact W.g16 _k24 26 Q9 Q5 F1 F8 F7 Q1 ut high.eq m3 wax0 wax1 wax2 m8 m2 u6 m5
       ·exact W.g16 _k24 27 Q9 F1 F8 F7 Q1 ut ay high.eq m3 wax0 wax1 wax2 m8 m1 m2 k4
      ·exact W.g16 _k24 28 Q9 F1 F8 F7 Q1 yn ie high.eq m3 wax0 wax1 wax2 m1 m2 u2 p5
    ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
     ·rcases step53 k (53) with m2|m2
      ·exact False.elim (W.f8 _k7 4 h.q.he.2 lm high.eq m3 wax0 m8 m1 m2)
      ·exact W.g16 _k24 29 Q9 F1 F3 F8 F7 Q1 ut yn hg high.eq wax0 wax1 wax2 u5 m1 m2
     ·exact False.elim (W.f6 _k5 3 h.q.he.2 F1 high.w2 u5 m1 m9)
    ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
      ·exact False.elim (W.f8 _k7 5 Q7 ay ie lm high.eq m8 m2)
      ·rcases step53 p (391) with m4|m4
       ·rcases step53 w (86) with m5|m5
        ·exact False.elim (W.f10 _k9 0 Q5 Q7 ya hg ie high.eq wax0 u9 m2 m4 m5)
        ·rcases step53 r (44) with u0|u0
         ·exact W.g16 _k24 30 Q9 F8 F7 Q1 ut ie lm high.eq m3 wax0 wax1 wax2 m1 m2 m5 u0
         ·exact W.g16 _k24 31 Q9 Q5 F1 F8 F7 Q1 ut ay high.eq high.w5 m3 wax0 wax1 wax2 m1 u0
       ·rcases step53 w (86) with m5|m5
        ·exact False.elim (W.f6 _k5 4 Q5 ya hg high.eq m8 m2 m5)
        ·rcases step53 r (44) with u0|u0
         ·exact W.g16 _k24 30 Q9 F8 F7 Q1 ut ie lm high.eq m3 wax0 wax1 wax2 m1 m2 m5 u0
         ·exact W.g16 _k24 31 Q9 Q5 F1 F8 F7 Q1 ut ay high.eq high.w5 m3 wax0 wax1 wax2 m1 u0
     ·exact False.elim (W.f6 _k5 5 ie high.w2 m8 m1 m9)
    ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
      ·exact False.elim (W.f8 _k7 5 Q7 ay ie lm high.eq m8 m2)
      ·rcases step53 p (391) with m4|m4
       ·rcases step53 w (86) with m5|m5
        ·exact False.elim (W.f10 _k9 0 Q5 Q7 ya hg ie high.eq wax0 u9 m2 m4 m5)
        ·rcases step53 r (44) with u0|u0
         ·exact W.g16 _k24 30 Q9 F8 F7 Q1 ut ie lm high.eq m3 wax0 wax1 wax2 m1 m2 m5 u0
         ·exact W.g16 _k24 31 Q9 Q5 F1 F8 F7 Q1 ut ay high.eq high.w5 m3 wax0 wax1 wax2 m1 u0
       ·rcases step53 w (86) with m5|m5
        ·exact False.elim (W.f6 _k5 4 Q5 ya hg high.eq m8 m2 m5)
        ·rcases step53 r (44) with u0|u0
         ·exact W.g16 _k24 30 Q9 F8 F7 Q1 ut ie lm high.eq m3 wax0 wax1 wax2 m1 m2 m5 u0
         ·exact W.g16 _k24 31 Q9 Q5 F1 F8 F7 Q1 ut ay high.eq high.w5 m3 wax0 wax1 wax2 m1 u0
     ·exact False.elim (W.f6 _k5 5 ie high.w2 m8 m1 m9)
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact W.g16 _k25 0 Q9 F0 Q5 F1 F8 F7 un ut yn ie lm high.eq high.w2 m3 wax0 y7
    ·exact W.g16 _k25 1 Q9 F0 Q5 F1 F8 F7 un ut yn ie lm high.eq high.w2 m3 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g16 _k25 2 F0 Q5 F1 F8 G0 F7 un ut yn ie la high.eq high.w2 m3 u7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g16 _k25 3 F0 Q5 F1 F8 G0 F7 un ut yn ie la high.eq high.w2 m3 u7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g16 _k25 4 F0 Q5 F1 F8 G0 F7 un ut yn ie la high.eq high.w2 m3 u7 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70P128u76big {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨31204381,15602316,-24569925,6043689,6241874,-12284962,-3962981,0,594662,15672942,0,5000000000,-3021694,681746,123867,247734,297179⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F4:=h.q.hX;have F8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨m7,m6,u3,k6⟩|⟨m7,m6,u3,k6,n0⟩|⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩
  ·exact W.g14 _k16 27 Q9 F1 h.q.hv.1 F8 h.cz un ut ezr erz kz m7 m6 u3 k6
  ·exact W.g15 _k20 14 Q9 F1 h.q.hv.1 F8 un ut hmin ezr erz kz m7 m6 u3 k6 n0
  ·exact W.g15 _k20 15 Q9 F0 F4 h.q.he.1 F1 h.q.hr F8 h.cz un ut hmin ezr erz m7 m6
  ·exact W.g15 _k20 16 Q9 F0 F4 h.q.he.1 F1 h.q.hr F8 un ut hmin ezr erz m7 m6 u3
  ·exact W.g15 _k20 17 Q9 F0 F4 h.q.he.1 F1 F8 h.cz un ut hmin ezr erz hz.hw m7 m6
  ·exact W.g15 _k20 18 Q9 F0 h.q.he.2 F1 F8 h.so h.cz un ut hmin ez kwz m7 m6 u3
  ·exact W.g15 _k20 19 Q9 F0 F4 h.q.he.2 F1 F8 un ut hmin ez kz kwz m7 m6 u3
  ·exact W.g15 _k20 20 Q9 F0 F4 F1 h.q.hK F8 h.cz un ut hmin ez kz kwz m7 m6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F4:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩
  ·rcases hf with m0|m0
   ·exact W.g16 _k25 10 Q9 F0 F4 F1 h.q.hK h.bi h.so h.cz un ut uv hmin hg ie m6 m0
   ·exact W.g17 _k30 11 Q9 F0 F4 h.q.he.1 F1 h.bi h.so h.cz un ut av hmin hg ie m7 m6 m0
  ·rcases hf with m0|m0
   ·exact W.g16 _k25 11 Q9 F0 F4 F1 h.bi h.so h.cz un ut uv hmin hg ie m6 u3 m0
   ·exact W.g17 _k30 12 Q9 F0 F4 h.q.he.1 F1 h.bi h.so h.cz un ut av hmin hg ie m6 u3 m0
  ·rcases hf with m0|m0
   ·exact W.g16 _k25 12 Q9 F4 F1 h.bi h.so h.cz un ut uv hmin hg ie m7 m6 u3 m0
   ·exact W.g17 _k30 13 Q9 F4 F1 h.bi h.so h.cz un ut av hmin hg ie her m7 m6 u3 m0
  ·exact W.g16 _k25 13 F0 F4 F1 h.bi h.cz un ut uv cm hmin ie ef gr hw m7 m6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q5:=h.q.he.1;have Q9:=h.q.hc;have F1:=h.q.hi;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g18 _k35 0 Q9 Q5 F1 F8 G0 F7 un ut av hmin hg ie hs hL hX wax0 wax1 m0
    ·exact W.g17 _k30 14 Q9 F1 F8 G0 F7 un ut uv hmin hg ie hk hL xmu wax0 wax1 m0
   ·rcases nu with m0|m0
    ·exact W.g18 _k35 1 Q9 Q5 F1 F8 G0 F7 un ut av hmin hg ie hs xmu wax0 wax1 wax3 m0
    ·exact W.g17 _k30 15 Q9 F1 F8 G0 F7 un ut uv hmin hg ie hk wax0 wax1 wax2 wax3 m0
   ·rcases nu with m0|m0
    ·exact W.g18 _k35 2 Q9 Q5 F1 F8 G0 F7 un ut av hmin hg ie hs lmu xmu wax0 wax3 m0
    ·exact W.g17 _k30 16 Q9 F1 F8 G0 F7 un ut uv hmin hg ie hk lmu xmu wax0 wax3 m0
   ·exact W.g16 _k25 14 Q9 Q5 F1 h.q.hr F8 G0 F7 un ut hmin hs rv m3 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g18 _k35 3 F1 h.q.ha F8 G0 F7 un ut av cm hmin ie hs hX lmu xmu m3 y m0
   ·exact W.g17 _k30 17 F1 F8 G0 F7 un ut uv cm hmin ie hk rv lmu xmu m3 y m0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q5:=h.q.he.1;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F4:=h.q.hX;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u7⟩|⟨m3,u7⟩|⟨m3,u7⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f9 _k8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 G0 hmin hg hw high.eq wax0)
   ·exact False.elim (W.f9 _k8 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 G0 hmin hg hw high.eq wax0)
   ·exact W.g17 _k30 18 Q9 F4 h.q.hv.1 h.b0 G0 F7 un ut hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact W.g17 _k30 19 Q9 F0 F4 Q5 F1 F8 G0 F7 un ut av hmin hg ie high.eq wax0 wax1
   ·exact W.g17 _k30 20 Q9 Q5 F1 F8 G0 F7 un ut av hmin hg ie high.eq wax0 wax1 wax2 wax3
   ·exact W.g17 _k30 21 Q9 F0 Q5 F1 F8 G0 F7 un ut av hmin hg ie high.eq wax0 wax1 wax2
   ·exact W.g16 _k25 15 Q9 F4 F1 F8 F7 un ut uv hmin ie high.w2 high.w5 m3 wax0 wax1 wax2
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9,p4⟩|⟨m0,m8,u5,u9,p4⟩
     ·exact W.g16 _k25 16 Q9 F0 F4 F1 h.q.hv.2 F8 F7 uv hmin ie high.w2 high.w5 m3 wax0 wax1 m0
     ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
      ·exact W.g17 _k30 22 Q9 F0 F4 Q5 F1 F8 F7 Q1 ut hmin high.eq high.w2 m3 wax0 wax1 m8 m1
      ·exact W.g17 _k30 23 Q9 F0 F4 F1 F8 F7 Q1 hmin ie high.eq high.w2 m3 wax0 wax1 m1 m9 k9
     ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
      ·exact W.g17 _k30 24 Q9 F0 F4 F1 h.q.ha F8 F7 Q1 ut hmin lm high.eq m3 wax0 wax1 m8 m1
      ·exact False.elim (W.f6 _k5 3 h.q.he.2 F1 high.w2 u5 m1 m9)
     ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
      ·exact W.g17 _k30 25 Q9 F0 F4 Q5 F1 F8 F7 Q1 ut hmin lm high.eq m3 wax0 wax1 m8 m1
      ·exact False.elim (W.f6 _k5 5 ie high.w2 m8 m1 m9)
     ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
      ·exact W.g17 _k30 25 Q9 F0 F4 Q5 F1 F8 F7 Q1 ut hmin lm high.eq m3 wax0 wax1 m8 m1
      ·exact False.elim (W.f6 _k5 5 ie high.w2 m8 m1 m9)
    ·exact W.g16 _k25 17 Q9 F0 F4 F1 F8 F7 un ut uv hmin ie high.w2 high.w5 m3 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m3 with m0|⟨m0,m8⟩|m0
   ·exact W.g17 _k30 26 F0 F4 Q5 F1 F8 G0 F7 un ut av hmin ie high.eq m3 u7 y m0
   ·exact W.g17 _k30 27 F4 Q5 F1 F8 G0 F7 un ut av hmin ie high.eq m3 u7 y m0 m8
   ·exact W.g16 _k25 18 F0 F4 F1 F8 F7 un ut uv hmin ie high.w2 high.w5 m3 u7 y m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m3 with m0|⟨m0,m8,u5⟩|m0
   ·exact W.g17 _k30 28 F0 F4 Q5 F1 F8 G0 F7 un ut av cm hmin ie high.eq m3 y m0
   ·exact W.g17 _k30 29 Q5 F1 F8 G0 F7 un ut av cm hmin ie high.eq high.w2 m3 y m8 u5
   ·exact W.g16 _k25 19 F0 F4 F1 F8 F7 un ut uv cm hmin ie high.w2 high.w5 m3 y m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g17 _k30 30 F0 F4 Q5 F1 F8 G0 F7 un ut av cm hmin ie high.eq high.w2 u7 y
theorem certJoin70P128u89big {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q7:=h.q.hv.1;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F4:=h.q.hX;have F8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨m7,m6,u3,k6⟩|⟨m7,m6,u3,k6,n0⟩|⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩
  ·exact W.g14 _k16 29 Q9 F1 Q7 F8 h.so h.cz un ut ezr erz m7 m6 u3 k6
  ·exact W.g15 _k20 28 Q9 F1 Q7 F8 h.so un ut hmin ezr erz m7 m6 u3 k6 n0
  ·exact W.g15 _k20 29 Q9 F0 F4 h.q.he.1 F1 Q7 F8 h.cz un ut hmin ezr erz m7 m6
  ·exact W.g15 _k20 30 Q9 F0 F4 h.q.he.1 F1 Q7 F8 un ut hmin ezr erz m7 m6 u3
  ·exact W.g15 _k20 31 Q9 F0 F4 h.q.he.1 F1 F8 h.cz un ut hmin ezr erz hz.hw m7 m6
  ·exact W.g15 _k21 0 Q9 F0 h.q.he.2 F1 F8 h.so h.cz un ut hmin ez kwz m7 m6 u3
  ·exact W.g15 _k21 1 Q9 F0 F4 h.q.he.2 F1 F8 un ut hmin ez kz kwz m7 m6 u3
  ·exact W.g15 _k21 2 Q9 F0 F4 F1 h.q.hK F8 h.cz un ut hmin ez kz kwz m7 m6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F4:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩
  ·rcases hf with m0|m0
   ·exact W.g16 _k25 29 Q9 F0 F4 F1 h.q.hK h.bi h.so h.cz un ut uv hmin hg ie m6 m0
   ·exact W.g17 _k31 18 Q9 F0 F4 h.q.he.1 F1 h.bi h.so h.cz un ut av hmin hg ie m7 m6 m0
  ·rcases hf with m0|m0
   ·exact W.g16 _k25 30 Q9 F0 F4 F1 h.bi h.so h.cz un ut uv hmin hg ie m6 u3 m0
   ·exact W.g17 _k31 19 Q9 F0 F4 h.q.he.1 F1 h.bi h.so h.cz un ut av hmin hg ie m6 u3 m0
  ·rcases hf with m0|m0
   ·exact W.g16 _k25 31 Q9 F4 F1 h.bi h.so h.cz un ut uv hmin hg ie m7 m6 u3 m0
   ·exact W.g17 _k31 20 Q9 F4 F1 h.bi h.so h.cz un ut av hmin hg ie her m7 m6 u3 m0
  ·exact W.g16 _k26 0 F0 F4 F1 h.bi h.cz un ut uv cm hmin ie ef gr hw m7 m6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q5:=h.q.he.1;have Q9:=h.q.hc;have F1:=h.q.hi;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g18 _k35 9 Q9 Q5 F1 F8 G0 F7 un ut av hmin hg ie hs hL hX wax0 wax1 m0
    ·exact W.g17 _k31 21 Q9 F1 F8 G0 F7 un ut uv hmin hg ie hk hL xmu wax0 wax1 m0
   ·rcases nu with m0|m0
    ·exact W.g18 _k35 10 Q9 Q5 F1 F8 G0 F7 un ut av hmin hg ie hs wax0 wax1 wax2 wax3 m0
    ·exact W.g17 _k31 22 Q9 F1 F8 G0 F7 un ut uv hmin hg ie hk wax0 wax1 wax2 wax3 m0
   ·rcases nu with m0|m0
    ·exact W.g18 _k35 11 Q9 Q5 F1 F8 G0 F7 un ut av hmin hg ie hs lmu wax0 wax2 wax3 m0
    ·exact W.g17 _k31 23 Q9 F1 F8 G0 F7 un ut uv hmin hg ie hk lmu xmu wax0 wax3 m0
   ·exact W.g16 _k26 1 Q9 Q5 F1 h.q.hr F8 G0 F7 un ut hmin hs rv m3 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g18 _k35 12 F1 h.q.ha F8 G0 F7 un ut av cm hmin ie hk hX lmu xmu m3 y m0
   ·exact W.g17 _k31 24 F1 F8 G0 F7 un ut uv cm hmin ie hk rv lmu xmu m3 y m0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q5:=h.q.he.1;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F4:=h.q.hX;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u7⟩|⟨m3,u7⟩|⟨m3,u7⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f9 _k8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 G0 hmin hg hw high.eq wax0)
   ·exact False.elim (W.f9 _k8 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 G0 hmin hg hw high.eq wax0)
   ·exact W.g18 _k35 13 Q9 F4 h.q.hv.1 G0 F7 un ut yn ya hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact W.g17 _k31 25 Q9 F0 F4 Q5 F1 F8 G0 F7 un ut hmin hg ie la high.eq wax0 wax1
   ·exact W.g17 _k31 26 Q9 Q5 F1 F8 G0 F7 un ut hmin hg ie la high.eq wax0 wax1 wax2 wax3
   ·exact W.g17 _k31 27 Q9 F0 Q5 F1 F8 G0 F7 un ut hmin hg ie la high.eq wax0 wax1 wax2
   ·exact W.g16 _k26 2 Q9 F4 F1 F8 F7 un ut uv hmin ie high.w2 high.w5 m3 wax0 wax1 wax2
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9,p4⟩|⟨m0,m8,u5,u9,p4⟩
     ·exact W.g16 _k26 3 Q9 F0 F4 F1 h.q.hv.2 F8 F7 uv hmin ie high.w2 high.w5 m3 wax0 wax1 m0
     ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
      ·exact W.g17 _k31 28 Q9 F0 F4 Q5 F1 F8 F7 Q1 ut hmin high.eq high.w2 m3 wax0 wax1 m8 m1
      ·exact W.g17 _k31 29 Q9 F0 F4 F1 F8 F7 Q1 hmin ie high.eq high.w2 m3 wax0 wax1 m1 m9 k9
     ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
      ·exact W.g17 _k31 30 Q9 F0 F4 F1 h.q.ha F8 F7 Q1 ut hmin lm high.eq m3 wax0 wax1 m8 m1
      ·exact False.elim (W.f6 _k5 3 h.q.he.2 F1 high.w2 u5 m1 m9)
     ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
      ·exact W.g17 _k31 31 Q9 F0 F4 Q5 F1 F8 F7 Q1 ut hmin lm high.eq m3 wax0 wax1 m8 m1
      ·exact False.elim (W.f6 _k5 5 ie high.w2 m8 m1 m9)
     ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
      ·exact W.g17 _k31 31 Q9 F0 F4 Q5 F1 F8 F7 Q1 ut hmin lm high.eq m3 wax0 wax1 m8 m1
      ·exact False.elim (W.f6 _k5 5 ie high.w2 m8 m1 m9)
    ·exact W.g16 _k26 4 Q9 F0 F4 F1 F8 F7 un ut uv hmin ie high.w2 high.w5 m3 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m3 with m0|⟨m0,m8⟩|m0
   ·exact W.g17 _k32 0 F0 F4 Q5 F1 F8 G0 F7 un ut hmin ie la high.eq m3 u7 y m0
   ·exact W.g17 _k32 1 F4 Q5 F1 F8 G0 F7 un ut hmin ie la high.eq m3 u7 y m0 m8
   ·exact W.g16 _k26 5 F0 F4 F1 F8 F7 un ut uv hmin ie high.w2 high.w5 m3 u7 y m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m3 with m0|⟨m0,m8,u5⟩|m0
   ·exact W.g17 _k32 2 F0 F4 Q5 F1 F8 G0 F7 un ut cm hmin ie la high.eq m3 y m0
   ·exact W.g17 _k32 3 Q5 F1 F8 G0 F7 un ut cm hmin lm la high.w2 m3 y m0 m8 u5
   ·exact W.g16 _k26 6 F0 F4 F1 F8 F7 un ut uv cm hmin ie high.w2 high.w5 m3 y m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g17 _k32 4 F0 F4 F1 F8 G0 F7 un ut cm hmin ie lm la high.eq high.w2 u7 y
theorem certJoin70P128u89tiny {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨150000450,87223937,-134840195,33166565,34254132,-67420097,-21748423,0,150000050,85907344,0,5000000000,-16583148,387933,679645,1359275,1631132⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q7:=h.q.hv.1;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F4:=h.q.hX;have F8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨m7,m6,u3,k6⟩|⟨m7,m6,u3,k6,n0⟩|⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩
  ·exact W.g14 _k16 30 Q9 F1 Q7 F8 h.so h.cz un ut ezr erz m7 m6 u3 k6
  ·exact W.g15 _k21 3 Q9 F1 Q7 F8 h.so un ut hmin ezr erz m7 m6 u3 k6 n0
  ·exact W.g15 _k21 4 Q9 F0 F4 h.q.he.1 F1 Q7 F8 h.cz un ut hmin ezr erz m7 m6
  ·exact W.g15 _k21 5 Q9 F0 F4 h.q.he.1 F1 Q7 F8 un ut hmin ezr erz m7 m6 u3
  ·exact W.g15 _k21 6 Q9 F0 F4 h.q.he.1 F1 F8 h.cz un ut hmin ezr erz hz.hw m7 m6
  ·exact W.g15 _k21 7 Q9 F0 h.q.he.2 F1 F8 h.so h.cz un ut hmin ez kwz m7 m6 u3
  ·exact W.g15 _k21 8 Q9 F0 F4 h.q.he.2 F1 F8 h.so un ut hmin ez kwz m7 m6 u3
  ·exact W.g15 _k21 9 Q9 F0 F4 F1 h.q.hK F8 h.cz un ut hmin ez kz kwz m7 m6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q9:=h.q.hc;have F1:=h.q.hi;have F4:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩
  ·rcases hf with m0|m0
   ·exact W.g16 _k26 7 Q9 h.q.hL F4 F1 h.q.hK h.bi h.so h.cz un ut uv hmin hg ie m6 m0
   ·exact W.g17 _k32 5 Q9 h.q.hL F4 h.q.he.1 F1 h.bi h.so h.cz un ut av hmin hg ie m7 m6 m0
  ·exact W.g16 _k26 8 Q9 h.q.hL F4 F1 h.bi h.so h.cz un ut uv cm hmin ie her m6 u3
  ·rcases hf with m0|m0
   ·exact W.g16 _k26 9 Q9 F4 F1 h.bi h.so h.cz un ut uv hmin hg ie m7 m6 u3 m0
   ·exact W.g17 _k32 6 Q9 F4 F1 h.bi h.so h.cz un ut av hmin hg ie her m7 m6 u3 m0
  ·exact W.g16 _k26 10 Q9 h.q.hL F4 F1 h.bi h.cz un ut uv cm hmin ie her hw m7 m6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q5:=h.q.he.1;have Q9:=h.q.hc;have F1:=h.q.hi;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g18 _k35 14 Q9 Q5 F1 F8 G0 F7 un ut av hmin hg ie hs hL hX wax0 wax1 m0
    ·exact W.g17 _k32 7 Q9 F1 F8 G0 F7 un ut uv hmin hg ie hk hL xmu wax0 wax1 m0
   ·rcases nu with m0|m0
    ·exact W.g18 _k35 15 Q9 Q5 F1 F8 G0 F7 un ut av hmin hg ie hs wax0 wax1 wax2 wax3 m0
    ·exact W.g17 _k32 8 Q9 F1 F8 G0 F7 un ut uv hmin hg ie hk wax0 wax1 wax2 wax3 m0
   ·rcases nu with m0|m0
    ·exact W.g18 _k35 16 Q9 Q5 F1 F8 G0 F7 un ut av hmin hg ie hs lmu wax0 wax2 wax3 m0
    ·exact W.g17 _k32 9 Q9 F1 F8 G0 F7 un ut uv hmin hg ie hk lmu xmu wax0 wax3 m0
   ·exact W.g16 _k26 11 Q9 Q5 F1 h.q.hr F8 G0 F7 un ut hmin hs rv m3 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g18 _k35 17 F1 h.q.ha F8 G0 F7 un ut av cm hmin ie hk hX lmu xmu m3 y m0
   ·exact W.g17 _k32 10 F1 F8 G0 F7 un ut uv cm hmin ie hk rv lmu xmu m3 y m0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q5:=h.q.he.1;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F4:=h.q.hX;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u7⟩|⟨m3,u7⟩|⟨m3,u7⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f9 _k8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 G0 hmin hg hw high.eq wax0)
   ·exact False.elim (W.f9 _k8 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 G0 hmin hg hw high.eq wax0)
   ·exact W.g18 _k35 18 Q9 F4 h.q.hv.1 G0 F7 un ut yn ya hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact W.g17 _k32 11 Q9 F0 F4 Q5 F1 F8 G0 F7 un ut hmin hg ie la high.eq wax0 wax1
   ·exact W.g17 _k32 12 Q9 Q5 F1 F8 G0 F7 un ut hmin hg ie la high.eq wax0 wax1 wax2 wax3
   ·exact W.g17 _k32 13 Q9 F0 Q5 F1 F8 G0 F7 un ut hmin hg ie la high.eq wax0 wax1 wax2
   ·exact W.g16 _k26 12 Q9 F4 F1 F8 F7 un ut uv hmin ie high.w2 high.w5 m3 wax0 wax1 wax2
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9,p4⟩|⟨m0,m8,u5,u9,p4⟩
     ·exact W.g16 _k26 13 Q9 F0 F4 F1 h.q.hv.2 F8 F7 uv hmin ie high.w2 high.w5 m3 wax0 wax1 m0
     ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
      ·exact W.g17 _k32 14 Q9 F0 F4 Q5 F1 F8 F7 Q1 ut hmin high.eq high.w2 m3 wax0 wax1 m8 m1
      ·exact W.g17 _k32 15 Q9 F0 F4 F1 F8 F7 Q1 hmin ie high.eq high.w2 m3 wax0 wax1 m1 m9 k9
     ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
      ·exact W.g17 _k32 16 Q9 F0 F4 F1 h.q.ha F8 F7 Q1 ut hmin lm high.eq m3 wax0 wax1 m8 m1
      ·exact False.elim (W.f6 _k5 3 h.q.he.2 F1 high.w2 u5 m1 m9)
     ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
      ·exact W.g17 _k32 17 Q9 F0 F4 Q5 F1 F8 F7 Q1 ut hmin lm high.eq m3 wax0 wax1 m8 m1
      ·exact False.elim (W.f6 _k5 5 ie high.w2 m8 m1 m9)
     ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
      ·exact W.g17 _k32 17 Q9 F0 F4 Q5 F1 F8 F7 Q1 ut hmin lm high.eq m3 wax0 wax1 m8 m1
      ·exact False.elim (W.f6 _k5 5 ie high.w2 m8 m1 m9)
    ·exact W.g16 _k26 14 Q9 F0 F4 F1 F8 F7 un ut uv hmin ie high.w2 high.w5 m3 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g17 _k32 18 F0 F4 F1 F8 G0 F7 un ut av hmin ie lm high.eq high.w2 m3 u7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g17 _k32 19 F0 F4 F1 F8 G0 F7 un ut av cm hmin ie lm high.eq high.w2 m3 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g17 _k32 20 F0 F4 F1 F8 G0 F7 un ut cm hmin ie lm la high.eq high.w2 u7 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
section UnitBranchE64areai0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceE64areai0b0x68:EvenRules53 64 ⟨1008817,350,-1793259,484840,412390,3466807,-523727,370137,150826,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q5:=h.q.he.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with m0|m0|m0
  ·rcases h.zeros60 with ⟨m1,m9⟩|⟨m1,m9⟩|⟨m1,m9,u8,k0⟩|⟨m1,m9,u8,k0⟩|⟨m1,m9,u8,k0⟩|⟨m1,m9,u8,k0⟩|⟨m1,m9,u8,k0⟩
   ·exact W.g12 _k10 0 Q9 Q5 h.q.hv.1 Q8 F8 G0 av yn ay ezr m0 m1
   ·rcases step53 k (-1) with m2|m2
    ·exact W.g12 _k10 1 Q9 Q5 h.q.hv.1 Q8 h.q.hr G0 Q1 ut yn m0 m2
    ·rcases h.vCases with m4|⟨m4,u6,k4,k5,p6,p8⟩
     ·rcases step53 r (0) with m5|m5
      ·exact W.g12 _k10 2 Q9 Q5 h.q.hi F8 Q1 ut yn m0 m2 m4 m5
      ·exact W.g12 _k10 3 Q9 Q5 F8 G0 Q1 ut ay m0 m9 m2 m4 m5
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m4
      exact W.g12 _k10 4 Q9 Q5 h.q.hi F8 Q1 yn m0 m9 m4 u6 p8 vr
   ·exact W.g12 _k10 5 Q9 Q5 Q8 F8 G0 Q1 ut yn ay m0 m9 u8
   ·exact W.g12 _k10 5 Q9 Q5 Q8 F8 G0 Q1 ut yn ay m0 m9 u8
   ·exact W.g12 _k10 5 Q9 Q5 Q8 F8 G0 Q1 ut yn ay m0 m9 u8
   ·exact W.g12 _k10 5 Q9 Q5 Q8 F8 G0 Q1 ut yn ay m0 m9 u8
   ·exact W.g12 _k10 5 Q9 Q5 Q8 F8 G0 Q1 ut yn ay m0 m9 u8
  ·exact W.g12 _k10 6 Q9 Q5 Q8 F8 un ut yn ay erz az hz.hw m0
  ·exact W.g12 _k10 7 Q9 Q5 h.q.hv.1 Q8 F8 G0 un ut yn kwz m0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact W.g13 _k11 30 h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so un ut yn hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q5:=h.q.he.1;have Q7:=h.q.hv.1;have Q9:=h.q.hc;have F1:=h.q.hi;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with m0|m0
  ·rcases splitGap53 h.q.hp (by decide) (25) with m1|m1
   ·exact W.g13 _k11 31 Q7 G0 un ut yn ya cm hg ie la high.eq m0 m1
   ·rcases h.bucket hg with m2|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩
    ·rcases step53 k (38) with m4|m4
     ·exact W.g13 _k12 0 Q9 Q5 Q7 G0 un ut yn hg ie la high.eq m1 m4
     ·exact W.g13 _k12 1 Q9 Q5 F1 F8 un ut ay ie high.eq m0 m1 m2 m4
    ·exact W.g13 _k12 2 Q7 h.b0 G0 un ut yn ie la hw high.eq m0 m2 u2
    ·exact False.elim (W.f8 _k7 9 Q7 h.q.hv.2 h.q.ha h.b0 G0 hw high.eq m0 m2)
    ·exact False.elim (W.f8 _k7 10 Q7 h.q.hv.2 h.q.ha h.b0 G0 hw high.eq m0 m2)
  ·rcases h.bucket hg with m1|⟨m1,m9⟩|⟨m1,m9⟩|⟨m1,m9⟩
   ·rcases high.step66 (0) F1 Q5 Q1 with m2|m2|m2
    ·rcases h.mains60 high.toHigh53 with ⟨m4,u6⟩|⟨m4,u6,k4,k5⟩|⟨m4,u6,k4,k5⟩|⟨m4,u6,k4,k5,p6⟩|⟨m4,u6,k4,k5,p6⟩
     ·exact W.g13 _k12 3 Q9 Q5 F1 F8 av yn ay ie lm high.eq m0 m1 m4
     ·rcases splitGap53 h.q.hp (by decide) (21) with m5|m5
      ·exact W.g13 _k12 4 Q9 Q7 F8 Q1 ut yn ya hg ie high.eq high.w2 m0 m5
      ·rcases h.highCash64 high.toHigh53 with ⟨u0,n1⟩|u0|⟨u0,n1,n2,n4⟩|⟨u0,n1,n2,n4⟩
       ·exact False.elim (W.f1 _k0 3 m4 u0)
       ·exact W.g13 _k12 5 Q9 Q5 F1 F8 Q1 ut yn ie high.eq m0 m1 m5 u0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u1|u1
        ·exact False.elim (W.f2 _k1 1 ay n1 u1)
        ·exact W.g13 _k12 6 Q9 Q5 F1 F8 Q1 ut ie high.eq m0 m1 u6 m5 u1
       ·exact W.g13 _k12 7 Q9 F1 F8 Q1 ut ay ie high.eq m0 m1 u6 m5 n2
     ·exact W.g13 _k12 8 Q9 F1 F8 Q1 ut ay ie high.eq high.w2 m0 m1 m2 u6
     ·rcases step53 p (403) with m5|m5
      ·rcases step53 k (53) with u0|u0
       ·exact W.g13 _k12 9 Q9 Q7 F8 Q1 ut ay ie lm high.eq m0 m1 u6 u0
       ·exact W.g14 _k16 31 Q9 Q7 F8 Q1 ut ay ie high.eq m0 m1 m2 k5 m5 u0
      ·rcases step53 r (44) with u0|u0
       ·rcases step53 k (53) with u1|u1
        ·exact W.g13 _k12 9 Q9 Q7 F8 Q1 ut ay ie lm high.eq m0 m1 u6 u1
        ·rcases step53 w (86) with u4|u4
         ·exact False.elim (W.f8 _k7 11 Q7 hg ie lm high.eq m2 m4 u6 u4)
         ·exact W.g13 _k12 10 Q9 Q7 F8 Q1 ut ay ie lm high.eq m1 u0 u1 u4
       ·exact W.g13 _k12 11 Q9 Q5 F1 F8 Q1 ut ay ie high.eq m0 m1 m2 u0
     ·rcases step53 p (403) with m5|m5
      ·rcases step53 k (53) with u0|u0
       ·exact W.g13 _k12 9 Q9 Q7 F8 Q1 ut ay ie lm high.eq m0 m1 u6 u0
       ·exact W.g14 _k16 31 Q9 Q7 F8 Q1 ut ay ie high.eq m0 m1 m2 k5 m5 u0
      ·rcases step53 r (44) with u0|u0
       ·rcases step53 k (53) with u1|u1
        ·exact W.g13 _k12 9 Q9 Q7 F8 Q1 ut ay ie lm high.eq m0 m1 u6 u1
        ·rcases step53 w (86) with u4|u4
         ·exact False.elim (W.f8 _k7 11 Q7 hg ie lm high.eq m2 m4 u6 u4)
         ·exact W.g13 _k12 10 Q9 Q7 F8 Q1 ut ay ie lm high.eq m1 u0 u1 u4
       ·exact W.g13 _k12 11 Q9 Q5 F1 F8 Q1 ut ay ie high.eq m0 m1 m2 u0
    ·rcases h.mains60 high.toHigh53 with ⟨m4,u6⟩|⟨m4,u6,k4,k5⟩|⟨m4,u6,k4,k5⟩|⟨m4,u6,k4,k5,p6⟩|⟨m4,u6,k4,k5,p6⟩
     ·exact W.g13 _k12 12 Q9 Q5 F8 un av yn ie lm high.eq m0 m1 m2 m4
     ·rcases splitGap53 h.q.hp (by decide) (21) with m5|m5
      ·exact W.g13 _k12 13 Q9 Q7 h.q.ha F8 Q1 ut yn hg ie lm high.eq m0 m5
      ·exact W.g13 _k12 14 Q9 Q5 F1 F8 Q1 un av yn high.eq m0 m1 m2 m5
     ·exact W.g13 _k12 15 Q9 F1 F8 Q1 un av yn lm high.eq m0 m1 m2 u6
     ·exact False.elim (W.f7 _k6 2 Q7 ie lm high.eq m2 u6)
     ·exact False.elim (W.f7 _k6 2 Q7 ie lm high.eq m2 u6)
    ·rcases h.mains60 high.toHigh53 with ⟨m4,u6⟩|⟨m4,u6,k4,k5⟩|⟨m4,u6,k4,k5⟩|⟨m4,u6,k4,k5,p6⟩|⟨m4,u6,k4,k5,p6⟩
     ·exact W.g13 _k12 16 Q9 Q5 F1 F8 uv ay ie high.eq high.w5 m0 m1 m2 m4
     ·exact W.g13 _k12 17 Q9 Q5 F1 F8 Q1 ut ay ie high.eq m0 m1 m2 u6
     ·exact W.g13 _k12 18 Q9 F1 F8 Q1 ut ay ie high.eq high.w5 m0 m1 m2 u6
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m5|m5
      ·exact False.elim (W.f2 _k1 4 ay m2 m5)
      ·exact W.g13 _k12 19 Q9 Q5 F1 F8 Q1 ut ya ie lm high.w5 m0 m1 m5
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m5|m5
      ·exact False.elim (W.f2 _k1 4 ay m2 m5)
      ·exact W.g13 _k12 19 Q9 Q5 F1 F8 Q1 ut ya ie lm high.w5 m0 m1 m5
   ·exact W.g13 _k12 20 Q5 Q7 F8 G0 un ut yn ie lm high.eq high.w2 m1 m9
   ·exact W.g13 _k12 21 Q5 Q7 F8 G0 un ut yn ie lm high.eq high.w2 m1 m9
   ·exact W.g13 _k12 22 Q5 Q7 F8 G0 un ut yn cm ie lm high.eq high.w2 m9
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchE64areai0b068
section UnitBranchF64areai0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceF64areai0b0x68:Rules53 .f 64 ⟨22557412,6278831,-25316356,5656995,7001783,-4221496,-2346552,0,2155822,50,0,5000000000,-4830350,20,309362,0,119765⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact W.g13 _k12 23 h.q.hc h.q.he.1 h.b0 h.bi h.so h.cz un ut ezr kwz t0 l0 y0
  ·exact W.g13 _k12 24 h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz un ut ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.neg hz with m0|⟨m0,m8⟩
   ·exact W.g13 _k12 25 h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut ez tf y0 m0
   ·exact W.g13 _k12 26 h.q.hc h.q.hL h.q.hi h.bi h.cz un ut uv ez tf y0 m0 m8
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m7,m6⟩|⟨m7,m6⟩
  ·rcases hf with m0|m0
   ·rcases more (by omega) with m1|m1
    ·exact W.g15 _k21 10 h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv av cm hg m6 m0 m1
    ·exact W.g14 _k17 0 h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm hg m7 m6 m1
   ·rcases more (by omega) with m1|m1
    ·exact W.g15 _k21 11 h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv av cm hg m7 m6 m1
    ·exact W.g14 _k17 0 h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm hg m7 m6 m1
  ·exact W.g14 _k17 1 h.q.hL h.b0 h.bi h.so h.cz un ut uv cm ie gr her m7 m6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g16 _k26 15 Q9 Q6 Q8 F8 G0 F7 un ut uv av hg hk hL wax0 wax1 m0
    ·exact W.g15 _k21 12 Q9 Q6 Q8 F8 G0 F7 un ut uv hg hk hL wax0 wax1 m0
   ·rcases nu with m0|m0
    ·exact W.g16 _k26 16 Q9 Q6 Q8 F8 G0 F7 un ut uv av hg hk wax0 wax1 wax3 m0
    ·exact W.g15 _k21 13 Q9 Q6 Q8 F8 G0 F7 un ut uv hg hk wax0 wax1 wax3 m0
   ·rcases nu with m0|m0
    ·exact W.g16 _k26 17 Q9 Q6 Q8 F8 G0 F7 un ut uv av hg hk wax0 wax1 wax3 m0
    ·rcases splitGap53 h.q.hp (by decide) (15) with m1|m1
     ·exact W.g15 _k21 14 Q9 Q6 Q8 F8 G0 F7 un ut hg hk wax0 wax1 wax3 m0 m1
     ·rcases step53 k (12) with m2|m2
      ·exact W.g14 _k17 2 Q9 h.b0 F8 G0 F7 un ut ie hk m3 wax1 wax3 m1 m2
      ·exact W.g14 _k17 3 Q9 h.q.hi F8 F7 un ut uv ie hk m3 wax1 wax3 m1 m2
   ·rcases h.vCases with m0|⟨m0,m8,u5,u9,p4,p3⟩
    ·exact W.g14 _k17 4 Q9 h.q.hr h.q.hs F8 F7 re un ut ie hk m3 wax0 wax2 m0
    ·have vr:=hv m0
     rcases splitGap53 h.q.hp (by decide) (0) with m1|m1
     ·exact False.elim (W.f2 _k1 2 Q6 vr m1)
     ·exact W.g14 _k17 5 Q9 h.q.hi F8 G0 F7 h.pay.pole.1 ie hk m3 wax0 wax2 m0 p3 m1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g16 _k26 18 Q6 Q8 F8 G0 F7 un ut uv av cm hs rv lmu m3 y m0
   ·rcases nearDiv53 nuq with m1|⟨m1,m9⟩
    ·exact W.g15 _k21 15 Q6 Q8 F8 G0 F7 un ut uv cm hk lmu m3 y m0 m1
    ·rcases h.bucket hg with m2|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩
     ·exact False.elim (W.f1 _k0 2 m3 m2)
     ·exact W.g15 _k21 16 Q6 h.b0 F8 G0 F7 re un ut hk rv m3 y m1 m9 u2
     ·rcases h.vCases with m4|⟨m4,u6,k4,k5,p6,p8⟩
      ·exact W.g15 _k21 17 h.q.hr h.q.hs F8 F7 re un ut ie hk y m1 m9 m2 u2 m4
      ·have vr:=hv m4
       rcases splitGap53 h.q.hp (by decide) (0) with m5|m5
       ·exact False.elim (W.f2 _k1 2 Q6 vr m5)
       ·exact W.g15 _k21 18 h.q.hi F8 G0 F7 h.pay.pole.1 ie hk y m1 m9 m2 u2 m4 p8 m5
     ·exact W.g15 _k21 19 Q6 h.q.hi F8 G0 F7 re un ut cm hk rv y m1 m9 u2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u7⟩|⟨m3,u7⟩|⟨m3,u7⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k7 2 Q7 Q8 F3 h.b0 G0 hg hw high.eq wax0)
   ·exact False.elim (W.f8 _k7 3 Q7 Q8 F3 h.b0 G0 hg hw high.eq wax0)
   ·exact W.g15 _k21 20 Q9 Q7 Q8 G0 F7 un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact W.g15 _k21 21 Q9 F0 Q6 Q8 F8 G0 F7 un ut uv av hg high.eq wax0 wax1
   ·exact W.g15 _k21 22 Q9 Q6 Q8 F8 G0 F7 un ut uv av hg high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with m0|m0
    ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
     ·rcases step53 r (44) with m2|m2
      ·exact False.elim (W.f8 _k7 7 Q7 Q8 F3 h.b0 G0 hg high.eq wax0 m2)
      ·exact W.g15 _k21 23 Q9 F0 Q6 Q8 F8 F7 un ut hg la high.eq wax0 wax2 m1 m2
     ·exact False.elim (W.f6 _k5 7 Q6 hg high.eq wax0 m0 m9 k0)
    ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
     ·exact W.g14 _k17 6 Q9 F0 h.q.he.1 F1 F8 G0 F7 un ut m3 wax0 wax2 m0 m1
     ·exact W.g15 _k21 24 Q9 F0 F1 F8 F7 Q1 ie high.eq m3 wax0 wax2 m0 m1 m9 k9
   ·rcases h.vCases with m0|⟨m0,m8,u5,u9,p4,p3⟩
    ·rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u8,k0⟩|⟨m1,m9,u8,k0⟩|⟨m1,m9,u8,k0,p0⟩|⟨m1,m9,u8,k0,p0⟩
     ·exact W.g15 _k21 25 Q9 Q6 Q8 F8 F7 av lm high.eq high.w2 m3 wax0 wax1 wax2 m0 m1
     ·rcases splitGap53 h.q.hp (by decide) (20) with m2|m2
      ·exact False.elim (W.f6 _k5 8 Q6 Q7 Q8 F3 hg lm m2)
      ·rcases step53 r (42) with m4|m4
       ·exact False.elim (W.f5 _k4 1 F3 hg high.eq m9 m2 m4)
       ·rcases step53 e (0) with m5|m5
        ·exact W.g15 _k21 26 Q9 F1 F8 F7 Q1 ut high.eq m3 wax0 wax1 wax2 m0 m9 m4 m5
        ·exact W.g15 _k21 27 Q9 Q8 F8 F7 Q1 ut high.eq m3 wax0 wax1 wax2 m0 u8 m4 m5
     ·rcases step53 b (0) with m2|m2
      ·rcases step53 k (53) with m4|m4
       ·exact False.elim (W.f8 _k7 12 Q6 lm high.eq m3 wax0 m0 m9 m4)
       ·exact W.g15 _k21 28 Q9 Q6 F1 F3 F7 Q1 ut high.eq m3 wax0 wax1 wax2 m0 m2 m4
      ·exact False.elim (W.f4 _k3 0 Q6 F8 m0 m9 m2)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
      ·exact False.elim (W.f8 _k7 5 Q7 ay ie lm high.eq m9 m2)
      ·rcases step53 k (52) with m4|m4
       ·exact False.elim (W.f8 _k7 8 Q7 Q8 ie lm high.eq m3 wax0 m4)
       ·exact W.g16 _k26 19 Q9 F8 F7 Q1 ut ya lm high.eq m3 wax0 wax1 wax2 m0 m9 m2 m4
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
      ·exact False.elim (W.f8 _k7 5 Q7 ay ie lm high.eq m9 m2)
      ·rcases step53 k (52) with m4|m4
       ·exact False.elim (W.f8 _k7 8 Q7 Q8 ie lm high.eq m3 wax0 m4)
       ·exact W.g16 _k26 19 Q9 F8 F7 Q1 ut ya lm high.eq m3 wax0 wax1 wax2 m0 m9 m2 m4
    ·rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u8,k0⟩|⟨m1,m9,u8,k0⟩|⟨m1,m9,u8,k0,p0⟩|⟨m1,m9,u8,k0,p0⟩
     ·exact False.elim (W.f1 _k0 3 p4 m1)
     ·rcases splitGap53 h.q.hp (by decide) (21) with m2|m2
      ·exact False.elim (W.f7 _k6 3 Q6 Q8 hg high.eq high.w2 m0 m8 m2)
      ·exact W.g15 _k21 29 Q9 F1 F8 F7 Q1 ie high.eq m3 wax0 wax1 wax2 m0 m8 p3 m2
     ·exact False.elim (W.f6 _k5 9 Q6 F1 high.w2 m0 m8 u8)
     ·exact False.elim (W.f6 _k5 10 ie high.w2 m0 m8 m9)
     ·exact False.elim (W.f6 _k5 10 ie high.w2 m0 m8 m9)
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact W.g14 _k17 7 Q9 F0 Q6 Q8 F8 F7 un ut uv high.w2 high.w5 m3 wax0 y7
    ·exact W.g14 _k17 8 Q9 F0 Q6 Q8 F8 F7 un ut uv high.w2 high.w5 m3 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g15 _k21 30 F0 Q6 Q8 F8 G0 F7 un ut uv av high.eq high.w2 m3 u7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g15 _k21 31 F0 Q6 Q8 F8 G0 F7 un ut uv av high.eq high.w2 m3 u7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g15 _k22 0 F0 Q6 Q8 F8 G0 F7 un ut uv av high.eq high.w2 m3 u7 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchF64areai0b068
section UnitBranchG32rangei0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceG32rangei0b0x68:Rules53 .g 32 ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q7:=h.q.hv.1;have Q9:=h.q.hc;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m7,m6,u3,k6⟩|⟨m7,m6⟩|⟨m7,m6⟩|⟨m7,m6⟩|⟨m7,m6⟩
  ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩
   ·exact W.g15 _k22 1 Q9 Q7 F8 G0 F7 re yn ez ezr erz m7 m6 k6 m0
   ·rcases step53 r (0) with m1|m1
    ·rcases step53 k (-1) with m2|m2
     ·exact W.g15 _k22 2 Q9 h.q.he.1 Q7 h.q.hr G0 F7 Q1 ut ay ez m7 m6 k6 m8 m2
     ·exact W.g15 _k22 3 Q9 h.q.hi F8 F7 Q1 un yn ezr m7 m6 k6 m1 m2
    ·rcases h.vCases with m2|⟨m2,u2,k8,p2,p9,p5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m4|m4
      ·exact W.g15 _k22 4 Q9 F8 F7 Q1 ut ay ez erz m7 m6 k6 m8 m1 m2 m4
      ·exact W.g15 _k22 5 Q9 F8 G0 F7 Q1 ut ez erz m7 m6 k6 m1 m2 m4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m2
      exact W.g15 _k22 6 Q9 h.q.hi F8 F7 Q1 yn m7 m6 k6 m8 m2 u2 p5 ve vr
   ·exact W.g15 _k22 7 Q9 F8 G0 F7 Q1 ut yn ez erz kz m7 m6 k6 m8 u5
   ·exact W.g15 _k22 7 Q9 F8 G0 F7 Q1 ut yn ez erz kz m7 m6 k6 m8 u5
   ·exact W.g15 _k22 7 Q9 F8 G0 F7 Q1 ut yn ez erz kz m7 m6 k6 m8 u5
   ·exact W.g15 _k22 7 Q9 F8 G0 F7 Q1 ut yn ez erz kz m7 m6 k6 m8 u5
   ·exact W.g15 _k22 7 Q9 F8 G0 F7 Q1 ut yn ez erz kz m7 m6 k6 m8 u5
  ·exact W.g15 _k22 8 Q9 h.q.hL Q7 h.q.hv.2 h.q.hr F8 F7 un ut yn ez erz m7 m6
  ·exact W.g15 _k22 9 Q9 h.q.hL Q7 h.q.hv.2 h.q.hr F8 F7 un ut yn ez erz m7 m6
  ·exact W.g15 _k22 10 Q9 h.q.hL Q7 h.q.hv.2 h.q.hr F8 F7 un ut yn ez erz m7 m6
  ·exact W.g15 _k22 11 Q9 h.q.hL h.q.he.2 h.q.hi F8 G0 F7 un ut yn ez kwz m7 m6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q5:=h.q.he.1;have F0:=h.q.hL;have F1:=h.q.hi;have F7:=h.cz;have F8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m7,m6⟩|⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩
  ·rcases hf with m0|m0
   ·exact W.g16 _k26 20 F0 F1 h.q.hK F8 h.so F7 un ut uv yn cm hg ie m6 m0
   ·exact W.g16 _k26 21 F0 Q5 F1 h.q.ha F8 h.so F7 un ut yn cm hg ie m7 m6 m0
  ·rcases h.far1 hg more m7 with m0|m0
   ·rcases hf with m1|m1
    ·exact W.g16 _k26 22 F0 Q5 F1 F8 h.so F7 un ut yn cm hg ie m7 m6 m1
    ·rcases splitGap53 h.q.hp (by decide) (17) with m2|m2
     ·exact W.g16 _k26 23 F0 h.q.hv.1 F8 h.so F7 un ut av yn cm hg ie m7 m6 m1 m2
     ·exact W.g16 _k26 24 F0 Q5 F1 F8 h.so F7 un ut av yn cm ie m7 m6 m1 m2
   ·exact W.g16 _k26 25 F0 Q5 F1 F8 h.so F7 un ut yn cm ie gr m7 m6 m0
  ·rcases hp with m0|⟨m0,m8⟩|m0
   ·exact False.elim (W.f3 _k2 0 m7 m0)
   ·exact W.g16 _k26 26 Q5 F1 F8 F7 un ut yn cm hg ie ef gr m7 u3 m8
   ·exact W.g16 _k26 27 F0 h.q.he.2 F1 F8 F7 un ut yn cm ie ef gr hw u3 m0
  ·exact W.g16 _k26 28 F0 F1 F8 F7 un ut uv yn cm ie ef gr hw m7 u3
  ·exact W.g16 _k26 29 F0 F1 F8 F7 un ut uv yn cm ie ef gr hw m7 m6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q5:=h.q.he.1;have Q9:=h.q.hc;have F1:=h.q.hi;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g17 _k32 21 Q9 Q5 h.q.hv.1 h.q.ha F8 G0 F7 un ut yn hg ie hs hL wax0 wax1 m0
    ·exact W.g17 _k32 22 Q9 Q5 F1 F8 G0 F7 un ut yn hg ie hs hL wax0 wax1 m0
   ·rcases nu with m0|m0
    ·exact W.g17 _k32 23 Q9 Q5 h.q.hv.1 h.q.ha F8 G0 F7 un ut yn hg ie hs wax0 wax1 wax3 m0
    ·exact W.g17 _k32 24 Q9 Q5 F1 F8 G0 F7 un ut yn hg ie hs wax0 wax1 wax3 m0
   ·rcases nu with m0|m0
    ·exact W.g17 _k32 25 Q9 Q5 h.q.hv.1 h.q.ha F8 G0 F7 un ut yn hg ie hs wax0 wax1 wax3 m0
    ·exact W.g17 _k32 26 Q9 Q5 F1 F8 G0 F7 un ut yn hg ie hs wax0 wax1 wax3 m0
   ·exact W.g16 _k26 30 Q9 Q5 F1 h.q.hr F8 G0 F7 un ut yn ie hs m3 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g17 _k32 27 Q5 F1 h.q.ha F8 G0 F7 un ut yn cm ie hk hL lmu m3 y m0
   ·exact W.g17 _k32 28 Q5 F1 F8 G0 F7 h.oddLimit un ut yn cm ie hk lmu m3 y m0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q5:=h.q.he.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u7⟩|⟨m3,u7⟩|⟨m3,u7⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k7 0 Q7 h.q.hv.2 F3 h.b0 G0 hg hw high.eq wax0)
   ·exact False.elim (W.f8 _k7 1 Q7 h.q.hv.2 F3 h.b0 G0 hg hw high.eq wax0)
   ·exact W.g16 _k26 31 Q9 Q6 Q7 G0 F7 un ut yn hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with m0|m0
    ·rcases step53 k (17) with m1|m1
     ·exact W.g16 _k27 0 Q9 F0 Q7 F8 G0 F7 un ut ay hg ie la high.eq wax0 wax1 m1
     ·exact W.g16 _k27 1 Q9 F0 Q6 F8 F7 un ut av yn hg la high.eq wax0 wax1 m0 m1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m1|m1
     ·exact W.g16 _k27 2 Q9 F0 Q5 F1 F8 F7 un ut ay ie high.eq m3 wax0 wax1 m0 m1
     ·exact W.g16 _k27 3 Q9 F0 Q5 F1 F8 G0 F7 un ut ya hg ie high.eq wax0 wax1 m1
   ·rcases step53 r (25) with m0|m0
    ·exact W.g16 _k27 4 Q9 Q6 Q7 F3 G0 F7 un ut yn hg ie high.eq wax0 wax1 wax3 m0
    ·exact W.g16 _k27 5 Q9 Q5 F1 F8 G0 F7 un ut yn ie m3 wax0 wax1 wax3 m0
   ·rcases step53 r (22) with m0|m0
    ·exact W.g16 _k27 6 Q9 F0 Q7 G0 F7 un ut av yn hg ie la high.eq wax0 wax2 m0
    ·rcases splitGap53 h.q.hp (by decide) (11) with m1|m1
     ·rcases h.vCases with m2|⟨m2,u2,k8,p2,p9,p5⟩
      ·rcases h.highCash64 high with ⟨m4,u6⟩|m4|⟨m4,u6,k4,k5⟩|⟨m4,u6,k4,k5⟩
       ·exact W.g16 _k27 7 Q9 F0 F8 G0 F7 av ay ie high.eq m3 wax0 wax2 m0 m1 m2 m4
       ·exact W.g16 _k27 8 Q9 F0 F1 F8 F7 un ut yn high.eq m3 wax0 wax2 m0 m1 m2 m4
       ·exact W.g16 _k27 9 Q9 F0 Q6 Q7 G0 F7 Q1 ut ay hg ie high.eq wax0 wax2 m1 u6
       ·exact False.elim (W.f9 _k8 2 Q6 Q7 h.b0 G0 hg high.eq wax0 m1 k4)
      ·exact False.elim (W.f6 _k5 2 Q6 hg high.eq wax0 m1 u2 p2)
     ·rcases step53 w (42) with m2|m2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m4|m4
       ·exact W.g16 _k27 10 Q9 F0 Q5 F1 F8 F7 un ut ay ie high.eq m3 wax0 wax2 m1 m4
       ·exact W.g16 _k27 11 Q9 F0 Q5 F1 F8 F7 un ut ie m3 wax0 wax2 m1 m2 m4
      ·rcases step53 k (21) with m4|m4
       ·exact W.g16 _k27 12 Q9 F0 Q7 F8 G0 F7 un ut ay ie high.eq m3 wax0 wax2 m1 m4
       ·exact W.g16 _k27 13 Q9 F0 F1 F8 G0 F7 un ut ay ie high.eq m3 wax0 wax2 m2 m4
   ·rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9,p4⟩|⟨m0,m8,u5,u9,p4⟩
    ·exact W.g16 _k27 14 Q9 h.b0 F8 F7 av yn ay ie lm high.eq high.w2 m3 wax0 wax1 wax2 m0
    ·rcases splitGap53 h.q.hp (by decide) (10) with m1|m1
     ·exact W.g16 _k27 15 Q9 Q7 F3 F8 F7 Q1 ut yn ie lm high.w2 m3 wax0 wax1 wax2 m1
     ·rcases h.vCases with m2|⟨m2,u2,k8,p2,p9,p5⟩
      ·exact W.g16 _k27 16 Q9 Q5 F1 F8 F7 Q1 ut yn high.eq m3 wax0 wax1 wax2 m8 m1 m2
      ·exact W.g16 _k27 17 Q9 F1 F8 F7 Q1 yn ie high.eq m3 wax0 wax1 wax2 m1 m2 u2 p5
    ·exact W.g16 _k27 18 Q9 F1 F8 F7 Q1 ut ay ie high.eq high.w2 high.w5 m3 wax0 wax1 wax2 m8
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m1|m1
     ·exact False.elim (W.f8 _k7 5 Q7 ay ie lm high.eq m8 m1)
     ·exact W.g16 _k27 19 Q9 F1 F8 F7 Q1 ut ie lm high.eq m3 wax0 wax1 wax2 m8 u5 m1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m1|m1
     ·exact False.elim (W.f8 _k7 5 Q7 ay ie lm high.eq m8 m1)
     ·exact W.g16 _k27 19 Q9 F1 F8 F7 Q1 ut ie lm high.eq m3 wax0 wax1 wax2 m8 u5 m1
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact W.g16 _k27 20 Q9 F0 Q5 F1 F8 F7 un ut yn ie lm high.eq high.w2 m3 wax0 y7
    ·exact W.g16 _k27 21 Q9 F0 Q5 F1 F8 F7 un ut yn ie lm high.eq high.w2 m3 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m3 with m0|⟨m0,m8⟩|m0
   ·exact W.g16 _k27 22 F0 Q5 F3 F8 G0 F7 un ut av yn ie high.eq m3 u7 y m0
   ·exact W.g16 _k27 23 Q5 F3 F8 G0 F7 un ut av yn ie high.eq m3 u7 y m0 m8
   ·exact W.g16 _k27 24 F0 Q5 F1 F8 F7 un ut yn ie lm high.eq high.w2 m3 u7 y m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m3 with m0|⟨m0,m8,u5⟩|m0
   ·exact W.g16 _k27 25 F0 Q5 F3 F8 G0 F7 un ut av yn ie high.eq m3 u7 y m0
   ·exact W.g16 _k27 26 Q5 Q7 F8 G0 F7 un ut av yn ie high.eq high.w2 m3 u7 y m8
   ·exact W.g16 _k27 27 F0 Q5 F1 F8 F7 un ut yn ie lm high.eq high.w2 m3 u7 y m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g16 _k27 28 F0 Q5 F8 G0 F7 un ut yn cm ie lm la high.eq high.w2 u7 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchG32rangei0b068
section UnitBranchP64gapi0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceP64gapi0b0x68:Rules53 .p 64 ⟨86774549,38383218,-47500848,14066687,24316731,-27838845,-13772407,-5271987,1649294,16911715,0,5000000000,-7722151,20,574557,460158,673916⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F4:=h.q.hX;have F5:=h.oddLimit;have F7:=h.cz;have F8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨m7,m6,u3,k6⟩|⟨m7,m6,u3,k6,n0⟩|⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩
  ·exact W.g16 _k27 29 Q9 Q7 F8 F7 F5 re un ut ue erz kz m7 m6 u3 k6
  ·exact W.g16 _k27 30 Q9 Q7 F8 F5 re un ut ue erz kz m7 m6 u3 k6 n0
  ·exact W.g16 _k27 31 Q9 F0 F4 h.q.he.1 F1 Q7 h.q.hr F8 F7 F5 un ut erz m7 m6
  ·exact W.g16 _k28 0 Q9 F0 F4 h.q.he.1 F1 Q7 h.q.hr F8 F5 un ut erz m7 m6 u3
  ·exact W.g16 _k28 1 Q9 F0 F4 h.q.he.1 F1 Q7 h.q.hr F8 F7 F5 un ut erz m7 m6
  ·exact W.g16 _k28 2 Q9 F0 Q6 F1 F8 h.so F7 F5 un ut ez kwz m7 m6 u3
  ·exact W.g16 _k28 3 Q9 F0 F4 Q6 F1 F8 h.so F5 un ut ez kwz m7 m6 u3
  ·rcases splitGap53 h.q.hp (by decide) (15) with m0|m0
   ·exact False.elim (W.f6 _k5 11 Q7 ez kwz m7 m0)
   ·rcases step53 w (0) with m1|m1
    ·rcases splitMultiple53 hb0 (by decide) (-3) with m2|m2
     ·exact W.g16 _k28 4 Q9 F0 F4 Q6 F1 F8 h.so F7 F5 un ut ez kwz m6 m2
     ·rcases h.vCases with m4|⟨m4,u6,k4,k5,p6,p8⟩
      ·exact W.g16 _k28 5 Q9 F0 F4 F1 F8 F7 F5 un ut kwz m6 m0 m1 m2 m4
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m4
       exact W.g16 _k28 6 Q9 F0 F4 F1 F8 F7 h.pay.pole.1 ya kz m7 m6 m0 m4 u6 p8 ve
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (33) with m2|m2
     ·rcases step53 k (0) with m4|m4
      ·exact W.g16 _k28 7 Q9 F0 F4 Q7 F8 h.so F7 un ut ez m7 m6 m1 m2 m4
      ·exact W.g16 _k28 8 Q9 F0 F4 F1 F8 h.so F7 un ut ez m7 m6 m1 m2 m4
     ·rcases splitGap53 h.q.hp (by decide) (16) with m4|m4
      ·exact False.elim (W.f6 _k5 12 Q7 F5 ez m2 m4)
      ·exact W.g16 _k28 9 Q9 F0 F4 Q6 F1 F8 h.so F7 F5 un ut ez m7 m6 m4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q8:=h.q.hv.2;have F0:=h.q.hL;have F4:=h.q.hX;have F5:=h.oddLimit;have F7:=h.cz;have F8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩
  ·rcases hf with m0|m0
   ·exact W.g17 _k32 29 F0 F4 Q6 Q8 F8 h.so F7 F5 un ut uv cm hg m7 m6 m0
   ·exact W.g17 _k32 30 F0 F4 Q6 h.q.hi h.q.hv.1 F8 h.so F7 un ut av ya cm hg m7 m6 m0
  ·rcases hf with m0|m0
   ·exact W.g17 _k32 31 F0 F4 Q6 Q8 F8 h.so F7 F5 un ut uv cm hg m6 u3 m0
   ·exact W.g17 _k33 0 F0 F4 Q6 h.q.hi h.q.hv.1 h.q.ha F8 h.so F7 un ut ya cm hg m6 u3 m0
  ·rcases hf with m0|m0
   ·exact W.g17 _k33 1 F4 Q6 Q8 F8 h.so F7 F5 un ut uv cm hg m7 m6 u3 m0
   ·exact W.g17 _k33 2 F4 Q6 h.q.hi F8 h.so F7 un ut av ya cm hg her m7 m6 u3 m0
  ·rcases hf with m0|m0
   ·exact W.g17 _k33 3 F0 F4 Q6 Q8 F8 h.so F7 F5 un ut uv cm hg ef m6 m0
   ·exact W.g17 _k33 4 F0 F4 Q6 h.q.hi F8 F7 un ut uv ya cm hg her hw m7 m6 m0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q9:=h.q.hc;have F1:=h.q.hi;have F5:=h.oddLimit;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g18 _k35 19 Q9 Q6 F1 Q7 h.q.ha F8 G0 F7 un ut ya hg hs hL hX wax0 wax1 m0
    ·exact W.g18 _k35 20 Q9 Q6 h.q.hv.2 F8 G0 F7 F5 un ut uv hg hs hL hX wax0 wax1 m0
   ·rcases nu with m0|m0
    ·exact W.g18 _k35 21 Q9 Q6 F1 Q7 h.q.ha F8 G0 F7 un ut ya hg hs wax0 wax1 wax2 wax3 m0
    ·exact W.g18 _k35 22 Q9 Q6 h.q.hv.2 F8 G0 F7 F5 un ut uv hg hs wax0 wax1 wax2 wax3 m0
   ·rcases nu with m0|m0
    ·exact W.g18 _k35 23 Q9 Q6 F1 Q7 h.q.ha F8 G0 F7 un ut ya hg hs wax0 wax1 wax2 wax3 m0
    ·exact W.g18 _k35 24 Q9 Q6 h.q.hv.2 F8 G0 F7 F5 un ut uv hg hs wax0 wax1 wax2 wax3 m0
   ·rcases h.vCases with m0|⟨m0,m8,u5,u9,p4,p3⟩
    ·rcases step53 w (0) with m1|m1
     ·exact W.g17 _k33 5 Q9 F1 h.q.hr F8 F7 F5 re un ut hk m3 wax0 wax1 wax2 m0 m1
     ·exact W.g17 _k33 6 Q9 Q6 Q7 F8 G0 F7 F5 re un ut hk m3 wax0 wax1 wax2 m1
    ·have vr:=hv m0
     exact W.g17 _k33 7 Q9 Q6 F1 F8 G0 F7 h.pay.pole.1 ya hs m3 wax0 wax1 wax2 m0 m8 p3 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g18 _k35 25 Q6 F1 Q7 h.q.ha F8 G0 F7 un ut ue ya cm hs lmu xmu m3 y m0
   ·exact W.g18 _k35 26 Q6 F1 F8 G0 F7 F5 un ut uv cm hk rv lmu xmu m3 y m0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q5:=h.q.he.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F4:=h.q.hX;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u7⟩|⟨m3,u7⟩|⟨m3,u7⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k7 2 Q7 Q8 F3 h.b0 G0 hg hw high.eq wax0)
   ·exact False.elim (W.f8 _k7 3 Q7 Q8 F3 h.b0 G0 hg hw high.eq wax0)
   ·exact W.g17 _k33 8 Q9 F4 Q7 Q8 G0 F7 un ut ya hg ie la hw high.eq wax0 wax1 wax2
   ·exact W.g17 _k33 9 Q9 F0 F4 Q6 F1 Q7 F8 G0 F7 un ut ya hg la high.eq wax0 wax1
   ·exact W.g17 _k33 10 Q9 Q6 F1 Q7 F8 G0 F7 un ut ya hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m0|m0
    ·rcases splitGap53 h.q.hp (by decide) (22) with m1|m1
     ·exact W.g17 _k33 11 Q9 F0 Q6 F1 Q7 F8 F7 un ut hg la high.eq wax0 wax1 wax2 m0 m1
     ·exact W.g17 _k33 12 Q9 F0 Q5 F1 F8 F7 un ut ay ie high.eq m3 wax0 wax1 wax2 m0 m1
    ·exact W.g17 _k33 13 Q9 F0 Q6 F1 Q7 F8 G0 F7 un ut ya hg high.eq wax0 wax1 wax2 m0
   ·exact W.g17 _k33 14 Q9 F4 F1 F8 F7 un ut uv ya ie high.eq high.w2 high.w5 m3 wax0 wax1 wax2
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9⟩|⟨m0,m8,u5,u9,p4⟩|⟨m0,m8,u5,u9,p4⟩
     ·exact W.g17 _k33 15 Q9 F0 F4 F1 Q8 F8 F7 uv ya ie high.eq high.w2 high.w5 m3 wax0 wax1 m0
     ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with m2|m2
       ·rcases step53 k (69) with m4|m4
        ·rcases step53 w (85) with m5|m5
         ·exact False.elim (W.f5 _k4 2 F3 hg high.eq wax0 m4 m5)
         ·exact W.g17 _k33 16 Q9 F0 F4 F8 F7 Q1 ut ya high.eq m3 wax0 wax1 m8 u5 m1 m2 m5
        ·exact W.g17 _k33 17 Q9 F0 F4 Q6 F1 F3 F8 F7 Q1 ut ya hg high.eq wax1 eq7 m1 m4
       ·exact W.g17 _k33 18 Q9 F0 F4 F1 F8 F7 Q1 ut ya high.eq m3 wax0 wax1 m8 u5 m1 m2
      ·exact W.g17 _k33 19 Q9 F0 F4 Q6 F1 F8 F7 Q1 ya high.eq high.w2 m3 wax0 wax1 m1 m9 k9
     ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
      ·rcases step53 k (69) with m2|m2
       ·exact False.elim (W.f8 _k7 13 Q6 lm high.eq m3 wax0 m8 m1 m2)
       ·exact W.g17 _k33 17 Q9 F0 F4 Q6 F1 F3 F8 F7 Q1 ut ya hg high.eq wax1 eq7 m1 m2
      ·exact False.elim (W.f6 _k5 3 Q6 F1 high.w2 u5 m1 m9)
     ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
      ·rcases step53 p (1031) with m2|m2
       ·rcases step53 w (86) with m4|m4
        ·exact False.elim (W.f7 _k6 4 Q5 Q7 hg ie lm m8 m4)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m5|m5
         ·rcases step53 e (0) with u0|u0
          ·exact False.elim (W.f8 _k7 14 Q7 ay ie lm high.eq m3 m4 m5 u0)
          ·rcases splitGap53 h.q.hp (by decide) (21) with u1|u1
           ·exact False.elim (W.f7 _k6 5 Q6 Q7 Q8 lm high.eq m3 m4 u1)
           ·exact False.elim (W.f6 _k5 13 ay high.eq m3 m8 m5 u0 u1)
         ·rcases splitGap53 h.q.hp (by decide) (22) with u0|u0
          ·rcases step53 r (44) with u1|u1
           ·exact False.elim (W.f7 _k6 6 Q7 Q8 ya hg ie lm m5 u1)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with u4|u4
            ·exact W.g17 _k33 20 Q9 F0 F4 F8 F7 Q1 ut ay high.eq m3 wax0 wax1 u5 m1 u0 u1 u4
            ·exact False.elim (W.f8 _k7 15 Q6 Q7 Q8 ya hg high.eq high.w5 u0 u4)
          ·rcases step53 k (69) with u1|u1
           ·exact False.elim (W.f7 _k6 7 Q7 Q8 ie high.w5 m3 wax0 u0 u1)
           ·exact W.g18 _k35 27 Q9 F0 F4 F1 F8 F7 Q1 ut ya high.eq high.w5 m3 wax1 eq7 u9 m1 m2 u1
       ·rcases step53 r (43) with m4|m4
        ·exact False.elim (W.f7 _k6 8 Q7 Q8 hg ie lm high.eq m8 m4)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m5|m5
         ·rcases step53 a (2) with u0|u0
          ·exact False.elim (W.f5 _k4 3 Q5 high.eq m3 m8 m4 u0)
          ·rcases step53 k (69) with u1|u1
           ·rcases step53 e (0) with u4|u4
            ·exact False.elim (W.f8 _k7 16 Q7 ie lm high.eq m3 wax0 u1 u4)
            ·exact W.g17 _k33 21 Q9 F0 F4 F8 F7 Q1 ut ay high.eq m3 wax0 wax1 u5 m1 m4 m5 u4
           ·exact False.elim (W.f7 _k6 9 Q5 ay hg high.eq eq7 m8 m5 u1)
         ·rcases splitGap53 h.q.hp (by decide) (22) with u0|u0
          ·rcases step53 r (44) with u1|u1
           ·exact False.elim (W.f7 _k6 6 Q7 Q8 ya hg ie lm m5 u1)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with u4|u4
            ·exact W.g17 _k33 20 Q9 F0 F4 F8 F7 Q1 ut ay high.eq m3 wax0 wax1 u5 m1 u0 u1 u4
            ·exact False.elim (W.f8 _k7 15 Q6 Q7 Q8 ya hg high.eq high.w5 u0 u4)
          ·rcases step53 k (69) with u1|u1
           ·exact False.elim (W.f7 _k6 7 Q7 Q8 ie high.w5 m3 wax0 u0 u1)
           ·exact W.g17 _k33 22 Q9 F0 F4 F1 F8 F7 Q1 ut ya hg high.eq wax1 eq7 u5 m1 u0 u1
      ·exact False.elim (W.f6 _k5 5 ie high.w2 m8 m1 m9)
     ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
      ·rcases step53 p (1031) with m2|m2
       ·rcases step53 w (86) with m4|m4
        ·exact False.elim (W.f7 _k6 4 Q5 Q7 hg ie lm m8 m4)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m5|m5
         ·rcases step53 e (0) with u0|u0
          ·exact False.elim (W.f8 _k7 14 Q7 ay ie lm high.eq m3 m4 m5 u0)
          ·rcases splitGap53 h.q.hp (by decide) (21) with u1|u1
           ·exact False.elim (W.f7 _k6 5 Q6 Q7 Q8 lm high.eq m3 m4 u1)
           ·exact False.elim (W.f6 _k5 13 ay high.eq m3 m8 m5 u0 u1)
         ·rcases splitGap53 h.q.hp (by decide) (22) with u0|u0
          ·rcases step53 r (44) with u1|u1
           ·exact False.elim (W.f7 _k6 6 Q7 Q8 ya hg ie lm m5 u1)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with u4|u4
            ·exact W.g17 _k33 20 Q9 F0 F4 F8 F7 Q1 ut ay high.eq m3 wax0 wax1 u5 m1 u0 u1 u4
            ·exact False.elim (W.f8 _k7 15 Q6 Q7 Q8 ya hg high.eq high.w5 u0 u4)
          ·rcases step53 k (69) with u1|u1
           ·exact False.elim (W.f7 _k6 7 Q7 Q8 ie high.w5 m3 wax0 u0 u1)
           ·exact W.g18 _k35 27 Q9 F0 F4 F1 F8 F7 Q1 ut ya high.eq high.w5 m3 wax1 eq7 u9 m1 m2 u1
       ·rcases step53 r (43) with m4|m4
        ·exact False.elim (W.f7 _k6 8 Q7 Q8 hg ie lm high.eq m8 m4)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m5|m5
         ·rcases step53 a (2) with u0|u0
          ·exact False.elim (W.f5 _k4 3 Q5 high.eq m3 m8 m4 u0)
          ·rcases step53 k (69) with u1|u1
           ·rcases step53 e (0) with u4|u4
            ·exact False.elim (W.f8 _k7 16 Q7 ie lm high.eq m3 wax0 u1 u4)
            ·exact W.g17 _k33 21 Q9 F0 F4 F8 F7 Q1 ut ay high.eq m3 wax0 wax1 u5 m1 m4 m5 u4
           ·exact False.elim (W.f7 _k6 9 Q5 ay hg high.eq eq7 m8 m5 u1)
         ·rcases splitGap53 h.q.hp (by decide) (22) with u0|u0
          ·rcases step53 r (44) with u1|u1
           ·exact False.elim (W.f7 _k6 6 Q7 Q8 ya hg ie lm m5 u1)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with u4|u4
            ·exact W.g17 _k33 20 Q9 F0 F4 F8 F7 Q1 ut ay high.eq m3 wax0 wax1 u5 m1 u0 u1 u4
            ·exact False.elim (W.f8 _k7 15 Q6 Q7 Q8 ya hg high.eq high.w5 u0 u4)
          ·rcases step53 k (69) with u1|u1
           ·exact False.elim (W.f7 _k6 7 Q7 Q8 ie high.w5 m3 wax0 u0 u1)
           ·exact W.g17 _k33 22 Q9 F0 F4 F1 F8 F7 Q1 ut ya hg high.eq wax1 eq7 u5 m1 u0 u1
      ·exact False.elim (W.f6 _k5 5 ie high.w2 m8 m1 m9)
    ·exact W.g17 _k33 23 Q9 F0 F4 F1 F8 F7 un ut uv ya ie high.eq high.w2 high.w5 m3 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with m0|⟨m0,m8,u5,u9,p4,p3⟩
   ·rcases hb2 m3 with m1|⟨m1,m9⟩|m1
    ·exact W.g17 _k33 24 F0 F4 Q6 F1 Q7 F8 G0 F7 un ut ya la high.eq m3 u7 y m1
    ·exact W.g17 _k33 25 F4 Q6 F1 Q7 F8 G0 F7 un ut ya la high.eq m3 u7 y m1 m9
    ·exact W.g17 _k33 26 F0 F4 Q5 F1 F8 F7 un ut ya lm high.eq high.w2 m3 u7 y m0 m1
   ·rcases hb2 m3 with m1|⟨m1,m9⟩|m1
    ·exact W.g17 _k33 27 F0 F4 Q6 F1 F8 G0 F7 Q1 ya high.eq m3 u7 y m0 m8 p3 m1
    ·exact W.g17 _k33 28 F4 Q6 F1 F8 G0 F7 Q1 ya high.eq m3 u7 y m0 m8 p3 m1 m9
    ·exact W.g17 _k33 29 F0 F4 Q6 F1 F8 F7 Q1 ya high.eq high.w2 m3 u7 y m0 m8 p3 m1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m3 with m0|⟨m0,m8,u5⟩|m0
   ·exact W.g17 _k33 30 F0 F4 Q6 F1 Q7 F8 G0 F7 un ut ya la high.eq m3 u7 y m0
   ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
    ·exact W.g17 _k33 31 F1 F8 G0 F7 un ut ya lm la high.eq m3 u7 y m0 m8 u5 m1
    ·exact W.g17 _k34 0 Q6 F1 F8 F7 Q1 ya high.eq high.w2 m3 u7 y m0 m8 u5 m1 m9 k9
   ·exact W.g17 _k34 1 F0 F4 F1 F8 F7 un ut uv ya ie high.eq high.w2 high.w5 m3 u7 y m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g17 _k34 2 F0 F4 Q6 F1 F8 G0 F7 un ut ya cm lm la high.eq high.w2 u7 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchP64gapi0b068
end
section
section UnitBranchA32variationi0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceA32variationi0b0x68:Rules53 .a 32 ⟨275626986,87813618,-134840195,33710274,33710424,-67420097,-5769009,0,19752046,23182935,0,5000000000,-32129864,9480978,2106880,0,1580160⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q5:=h.q.he.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨m7,m6,u3,k6⟩|⟨m7,m6,u3,k6,n0⟩|⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩
  ·exact W.g13 _k12 27 Q9 F1 Q7 F8 G0 F7 un ut ezr erz m7 m6 k6
  ·exact W.g13 _k12 28 Q9 F1 Q7 F8 G0 un ut ezr erz m7 m6 k6 n0
  ·exact W.g13 _k12 29 Q9 F0 Q5 F1 h.q.hr F8 F7 un ut ezr erz m7 m6
  ·exact W.g13 _k12 30 Q9 F0 Q5 F1 h.q.hr F8 un ut ezr erz m7 m6 u3
  ·exact W.g13 _k12 31 Q9 F0 Q5 F1 h.q.hr F8 F7 un ut ezr erz m7 m6
  ·rcases splitGap53 h.q.hp (by decide) (3) with m0|m0
   ·exact False.elim (W.f6 _k5 14 Q7 ez kwz m7 m0)
   ·rcases h.neg hz with m1|⟨m1,m9⟩
    ·rcases h.vCases with m2|⟨m2,u2,k8,p2,p9,p5⟩
     ·rcases h.zeros60 with ⟨m4,u6⟩|⟨m4,u6⟩|⟨m4,u6,k4,k5⟩|⟨m4,u6,k4,k5⟩|⟨m4,u6,k4,k5⟩|⟨m4,u6,k4,k5⟩|⟨m4,u6,k4,k5⟩
      ·exact W.g13 _k13 0 Q9 F0 Q6 F1 F8 G0 F7 uk m7 u3 m0 m2 m4
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m5|m5
       ·rcases step53 r (8) with u0|u0
        ·exact W.g13 _k13 1 Q9 F0 F1 h.q.hK F8 F7 Q1 ut m7 u3 m0 m2 u0
        ·exact W.g15 _k22 12 Q9 F0 F1 F8 F7 Q1 ut ay ez m7 u3 m2 u6 m5 u0
       ·rcases step53 w (0) with u0|u0
        ·exact W.g13 _k13 2 Q9 F0 Q5 F1 F8 F7 Q1 ut m7 u3 m0 m2 u0
        ·rcases step53 k (0) with u1|u1
         ·exact W.g13 _k13 3 Q9 F0 Q7 F8 G0 F7 Q1 ut ez m7 u3 u0 u1
         ·exact W.g13 _k13 4 Q9 F0 F1 F8 F7 Q1 ut ez m7 u3 m2 u0 u1
      ·exact W.g14 _k17 9 Q9 F0 Q6 F1 F8 G0 F7 Q1 ut m7 u3 m2 u6 k4
      ·exact W.g14 _k17 9 Q9 F0 Q6 F1 F8 G0 F7 Q1 ut m7 u3 m2 u6 k4
      ·exact W.g14 _k17 9 Q9 F0 Q6 F1 F8 G0 F7 Q1 ut m7 u3 m2 u6 k4
      ·exact W.g14 _k17 9 Q9 F0 Q6 F1 F8 G0 F7 Q1 ut m7 u3 m2 u6 k4
      ·exact W.g14 _k17 9 Q9 F0 Q6 F1 F8 G0 F7 Q1 ut m7 u3 m2 u6 k4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m2
      exact W.g13 _k13 5 Q9 F0 F1 F8 F7 Q1 m7 u3 m1 m2 p2 p5 ve
    ·rcases h.vCases with m2|⟨m2,u2,k8,p2,p9,p5⟩
     ·exact W.g13 _k13 6 Q9 F0 F1 F8 F7 un ut m7 u3 m0 m1 m9 m2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m2
      rcases splitGap53 h.q.hp (by decide) (4) with m4|m4
      ·exact False.elim (W.f5 _k4 4 m7 m9 m2 ve m4)
      ·exact W.g13 _k13 7 Q9 F0 Q5 F1 F8 F7 Q1 m7 u3 m1 m2 p5 m4
  ·exact W.g13 _k13 8 Q9 F0 F1 F8 G0 un ut ez kz kwz m7 m6 u3
  ·exact W.g13 _k13 9 Q9 F0 F1 F8 G0 F7 un ut ez kz kwz m7 m6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have F0:=h.q.hL;have F1:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩
  ·rcases hf with m0|m0
   ·exact W.g14 _k17 10 F0 Q6 F1 h.q.hK h.bi h.so h.cz un ut uv cm hg m6 m0
   ·exact W.g15 _k22 13 F0 Q6 F1 h.bi h.so h.cz un ut uv av cm hg m7 m6 m0
  ·rcases hf with m0|m0
   ·exact W.g14 _k17 11 F0 Q6 F1 h.bi h.so h.cz un ut uv cm hg m7 u3 m0
   ·exact W.g15 _k22 14 F0 Q6 F1 h.bi h.so h.cz un ut uv av cm hg m6 u3 m0
  ·exact W.g14 _k17 12 Q6 F1 h.bi h.so h.cz un ut uv cm gr her m7 m6 u3
  ·exact W.g14 _k17 13 F0 Q6 F1 h.bi h.cz un ut uv cm gr her hw m7 m6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q9:=h.q.hc;have F1:=h.q.hi;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g16 _k28 10 Q9 Q6 F1 F8 G0 F7 un ut uv av hg hk hL wax0 wax1 m0
    ·exact W.g15 _k22 15 Q9 Q6 F1 F8 G0 F7 un ut uv hg hk hL wax0 wax1 m0
   ·rcases nu with m0|m0
    ·exact W.g16 _k28 11 Q9 Q6 F1 F8 G0 F7 un ut uv av hg hk wax0 wax1 wax3 m0
    ·exact W.g15 _k22 16 Q9 Q6 F1 F8 G0 F7 un ut uv hg hk wax0 wax1 wax3 m0
   ·rcases nu with m0|m0
    ·exact W.g16 _k28 12 Q9 Q6 F1 F8 G0 F7 un ut uv av hg hk wax0 wax1 wax3 m0
    ·rcases splitGap53 h.q.hp (by decide) (7) with m1|m1
     ·exact W.g15 _k22 17 Q9 Q6 h.q.hv.2 F8 G0 F7 un ut hg hk wax0 wax1 wax3 m0 m1
     ·exact W.g14 _k17 14 Q9 Q6 F1 F8 G0 F7 un ut uv hk m3 wax1 wax3 m1
   ·rcases h.vCases with m0|⟨m0,m8,u5,u9,p4,p3⟩
    ·rcases step53 w (0) with m1|m1
     ·exact W.g14 _k17 15 Q9 F1 h.q.hr F8 F7 re un ut hk m3 wax0 wax2 m0 m1
     ·exact W.g14 _k17 16 Q9 Q6 h.q.hv.1 h.b0 F8 G0 F7 un ut hs m3 wax0 wax2 m1
    ·have vr:=hv m0
     rcases splitGap53 h.q.hp (by decide) (0) with m1|m1
     ·exact False.elim (W.f2 _k1 2 Q6 vr m1)
     ·rcases step53 k (2) with m2|m2
      ·exact False.elim (W.f6 _k5 15 F1 ie hk m0 u9 m1 m2)
      ·exact W.g14 _k17 17 Q9 Q6 F1 F8 F7 h.pay.pole.1 hk m3 wax0 wax2 m0 p3 m1 m2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g16 _k28 13 Q6 F1 F8 G0 F7 un ut uv av cm hk rv lmu m3 y m0
   ·rcases h.bucket hg with m1|⟨m1,m9⟩|⟨m1,m9⟩|⟨m1,m9⟩
    ·exact False.elim (W.f1 _k0 0 m3 m1)
    ·exact W.g15 _k22 18 Q6 F1 F8 G0 F7 un ut uv hk rv lmu m3 y m0 m9
    ·rcases nearDiv53 nuq with m2|⟨m2,u2⟩
     ·exact W.g15 _k22 19 Q6 F1 F8 G0 F7 un ut uv hk lmu y m0 m1 m9 m2
     ·rcases h.vCases with m4|⟨m4,u6,k4,k5,p6,p8⟩
      ·rcases step53 w (0) with m5|m5
       ·exact W.g15 _k22 20 F1 h.q.hr F8 F7 re un ut hk y m1 m9 m2 u2 m4 m5
       ·exact W.g15 _k22 21 Q6 h.q.hv.1 h.b0 F8 G0 F7 un ut hs y m1 m9 m2 u2 m5
      ·have vr:=hv m4
       rcases splitGap53 h.q.hp (by decide) (0) with m5|m5
       ·exact False.elim (W.f2 _k1 2 Q6 vr m5)
       ·rcases step53 k (2) with u0|u0
        ·exact False.elim (W.f6 _k5 15 F1 ie hk m4 k5 m5 u0)
        ·exact W.g15 _k22 22 Q6 F1 F8 F7 h.pay.pole.1 hk y m1 m9 m2 u2 m4 p8 m5 u0
    ·exact W.g15 _k22 23 Q6 F1 F8 G0 F7 un ut uv cm hk rv lmu y m0 m9
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F7:=h.cz;have F8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u7⟩|⟨m3,u7⟩|⟨m3,u7⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k7 0 Q7 Q8 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (W.f8 _k7 1 Q7 Q8 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact W.g15 _k22 24 Q9 Q7 Q8 h.so F7 un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact W.g15 _k22 25 Q9 F0 Q6 F1 F8 F7 un ut uv av hg la high.eq wax0 wax1
   ·exact W.g15 _k22 26 Q9 Q6 F1 F8 F7 un ut uv av hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (11) with m0|m0
    ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
     ·rcases step53 r (22) with m2|m2
      ·exact W.g15 _k22 27 Q9 F0 Q7 Q8 h.q.ha F7 un ut hg ie la high.eq wax0 wax2 m2
      ·exact W.g15 _k22 28 Q9 F0 Q6 F1 F8 F7 un ut hg la high.eq wax0 wax2 m1 m2
     ·exact False.elim (W.f6 _k5 2 Q6 hg high.eq wax0 m0 m9 k0)
    ·exact W.g14 _k17 18 Q9 F0 Q6 F1 F8 h.so F7 un ut uv m3 wax0 wax2 m0
   ·rcases h.vCases with m0|⟨m0,m8,u5,u9,p4,p3⟩
    ·exact W.g15 _k22 29 Q9 Q6 F1 h.q.ha F8 F7 un ut lm high.eq m3 wax0 wax1 wax2 m0
    ·exact W.g15 _k22 30 Q9 Q6 F1 F8 F7 h.pay.pole.1 high.eq high.w2 m3 wax0 wax1 wax2 m0 m8 p3
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact W.g14 _k17 19 Q9 F0 Q6 F1 F8 F7 un ut uv high.w2 high.w5 m3 wax0 wax1
    ·exact W.g14 _k17 20 Q9 F0 Q6 F1 F8 F7 un ut uv high.w2 high.w5 m3 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g15 _k22 31 F0 Q6 F1 F8 h.so F7 un ut uv av high.eq high.w2 m3 u7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g15 _k23 0 F0 Q6 F1 F8 h.so F7 un ut uv av high.eq high.w2 m3 u7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g15 _k23 1 F0 Q6 F1 F8 h.so F7 un ut uv av high.eq high.w2 m3 u7 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchA32variationi0b068
section UnitBranchA64gapi0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceA64gapi0b0x68:Rules53 .a 64 ⟨69400428,29696908,-38972872,7330552,24161883,-11020369,-10233386,-6120820,3328937,50,0,5000000000,-7057190,1597886,765644,0,266311⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F5:=h.oddLimit;have F8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨m7,m6,u3,k6⟩|⟨m7,m6,u3,k6,n0⟩|⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩
  ·rcases h.vCases with m0|⟨m0,m8,u5,u9,p4,p3⟩
   ·exact W.g15 _k23 2 Q9 h.q.hs F8 h.so h.cz F5 re un ut erz m7 m6 k6 m0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
    exact W.g15 _k23 3 Q9 F1 F8 h.cz Q1 ya kz m6 k6 m0 m8 p3 ve vr vw
  ·rcases h.vCases with m0|⟨m0,m8,u5,u9,p4,p3⟩
   ·exact W.g15 _k23 4 Q9 h.q.hs F8 h.so F5 re un ut erz m7 m6 k6 n0 m0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
    exact W.g15 _k23 5 Q9 F1 F8 Q1 ya kz m6 k6 n0 m0 m8 p3 ve vr vw
  ·rcases h.vCases with m0|⟨m0,m8,u5,u9,p4,p3⟩
   ·exact W.g15 _k23 6 Q9 F0 h.q.he.1 h.q.hr F8 h.cz h.limit F5 un ut ya erz m7 m6 m0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
    exact W.g15 _k23 7 Q9 F0 F1 F8 h.cz Q1 ya m7 m6 m0 m8 p3 ve vr vw
  ·exact W.g15 _k23 8 Q9 F0 h.q.he.1 h.q.hv.2 F8 F5 un ut uv ezr erz m7 m6 u3
  ·exact W.g15 _k23 9 Q9 F0 h.q.he.1 h.q.hv.2 F8 h.cz F5 un ut uv ezr erz m7 m6
  ·exact W.g15 _k23 10 Q9 F0 F1 F8 h.so h.cz F5 un ut ez kz kwz m7 u3
  ·exact W.g15 _k23 11 Q9 F0 F1 F8 h.so F5 un ut ez kz kwz m7 m6 u3
  ·exact W.g15 _k23 12 Q9 F0 F1 F8 h.so h.cz F5 un ut ez kz kwz m7 m6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have F0:=h.q.hL;have F1:=h.q.hi;have F5:=h.oddLimit;have F7:=h.cz;have F8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨m7,m6⟩|⟨m7,m6,u3⟩|⟨m7,m6,u3⟩|⟨m7,m6⟩
  ·rcases hf with m0|m0
   ·exact W.g16 _k28 14 F0 Q6 h.q.hv.2 F8 h.so F7 F5 un ut uv cm hg m7 m6 m0
   ·exact W.g16 _k28 15 F0 Q6 F1 h.q.hv.1 h.q.ha F8 h.so F7 un ut ya cm hg m7 m6 m0
  ·rcases hf with m0|m0
   ·exact W.g16 _k28 16 F0 Q6 h.q.hv.2 F8 h.so F7 F5 un ut uv cm hg m6 u3 m0
   ·exact W.g16 _k28 17 F0 Q6 F1 h.q.hv.1 h.q.ha F8 h.so F7 un ut ya cm hg m6 u3 m0
  ·rcases hf with m0|m0
   ·exact W.g16 _k28 18 Q6 h.q.hv.2 F8 h.so F7 F5 un ut uv cm hg m7 m6 u3 m0
   ·exact W.g16 _k28 19 Q6 F1 F8 h.so F7 un ut av ya cm hg her m7 m6 u3 m0
  ·rcases hf with m0|m0
   ·exact W.g16 _k28 20 F0 Q6 F1 F8 F7 F5 un ut uv cm hg ef hw m6 m0
   ·exact W.g16 _k28 21 F0 Q6 F1 F8 F7 un ut uv ya cm hg her hw m7 m6 m0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F1:=h.q.hi;have F5:=h.oddLimit;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g17 _k34 3 Q9 Q6 F1 Q7 h.q.ha F8 G0 F7 un ut ya hg hs hL wax0 wax1 m0
    ·exact W.g17 _k34 4 Q9 Q6 Q8 F8 G0 F7 F5 un ut uv hg hs hL wax0 wax1 m0
   ·rcases nu with m0|m0
    ·exact W.g17 _k34 5 Q9 Q6 F1 Q7 h.q.ha F8 G0 F7 un ut ya hg hs wax0 wax1 wax3 m0
    ·exact W.g17 _k34 6 Q9 Q6 Q8 F8 G0 F7 F5 un ut uv hg hs wax0 wax1 wax3 m0
   ·rcases nu with m0|m0
    ·exact W.g17 _k34 7 Q9 Q6 F1 Q7 h.q.ha F8 G0 F7 un ut ya hg hs wax0 wax1 wax3 m0
    ·rcases h.vCases with m1|⟨m1,m9,u8,k0,p0,k9⟩
     ·rcases step53 k (9) with m2|m2
      ·exact False.elim (W.f8 _k7 6 Q7 Q8 h.b0 G0 hg hk wax0 m0 m2)
      ·rcases step53 w (21) with m4|m4
       ·exact W.g17 _k34 8 Q9 Q6 F8 F7 F5 un ut hg hk wax0 wax1 wax3 m0 m1 m2 m4
       ·exact W.g16 _k28 22 Q9 Q6 F8 G0 F7 h.limit F5 un ut ya hk m3 wax1 wax3 m1 m4
     ·have vr:=hv m1
      exact W.g17 _k34 9 Q9 Q6 Q8 F8 G0 F7 Q1 ya hg hk wax0 wax1 wax3 m0 m1 m9 k9
   ·rcases h.vCases with m0|⟨m0,m8,u5,u9,p4,p3⟩
    ·rcases step53 w (0) with m1|m1
     ·exact W.g16 _k28 23 Q9 F1 h.q.hr F8 F7 F5 re un ut hk m3 wax0 wax2 m0 m1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m2|m2
      ·exact W.g16 _k28 24 Q9 Q6 Q7 F8 G0 F7 re un ut hk m3 wax0 wax2 m1 m2
      ·exact W.g16 _k28 25 Q9 Q6 F8 G0 F7 h.limit F5 un ut ya hk m3 wax0 wax2 m0 m2
    ·have vr:=hv m0
     exact W.g16 _k28 26 Q9 Q6 F1 F8 G0 F7 Q1 ya hk m3 wax0 wax2 m0 m8 p3 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g17 _k34 10 Q6 F1 F8 G0 F7 F5 un ut ue ya cm hs rv lmu m3 y m0
   ·rcases nearDiv53 nuq with m1|⟨m1,m9⟩
    ·rcases h.bucket hg with m2|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩
     ·exact False.elim (W.f1 _k0 2 m3 m2)
     ·exact W.g17 _k34 11 Q6 Q8 F8 G0 F7 F5 un ut uv hs lmu m3 y m0 m1 u2
     ·exact W.g17 _k34 12 Q6 Q8 F8 G0 F7 F5 un ut uv hs lmu y m0 m1 m2 u2
     ·exact W.g17 _k34 13 Q6 Q8 F8 G0 F7 F5 un ut uv cm hk lmu y m0 m1 u2
    ·rcases h.bucket hg with m2|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩
     ·exact False.elim (W.f1 _k0 2 m3 m2)
     ·exact W.g17 _k34 14 Q6 F1 F8 G0 F7 F5 un ut uv hs rv m3 y m1 m9 u2
     ·rcases h.vCases with m4|⟨m4,u6,k4,k5,p6,p8⟩
      ·rcases step53 w (0) with m5|m5
       ·exact W.g17 _k34 15 F1 h.q.hr F8 F7 F5 re un ut hk y m1 m9 m2 u2 m4 m5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u0|u0
        ·exact W.g17 _k34 16 Q6 Q7 F8 G0 F7 re un ut hk y m1 m9 m2 u2 m5 u0
        ·exact W.g17 _k34 17 Q6 F8 G0 F7 h.limit F5 un ut ya hk y m1 m9 m2 u2 m4 u0
      ·have vr:=hv m4
       exact W.g17 _k34 18 Q6 F1 F8 G0 F7 Q1 ya hk y m1 m9 m2 u2 m4 u6 p8 vr
     ·exact W.g17 _k34 19 Q6 F1 F8 G0 F7 F5 un ut uv cm hk rv y m1 m9 u2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F7:=h.cz;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u7⟩|⟨m3,u7⟩|⟨m3,u7⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k7 2 Q7 Q8 F3 h.b0 G0 hg hw high.eq wax0)
   ·exact False.elim (W.f8 _k7 3 Q7 Q8 F3 h.b0 G0 hg hw high.eq wax0)
   ·exact W.g16 _k28 27 Q9 Q7 Q8 G0 F7 un ut ya hg ie la hw high.eq wax0 wax1 wax2
   ·exact W.g16 _k28 28 Q9 F0 Q6 F1 Q7 F8 G0 F7 un ut ya hg la high.eq wax0 wax1
   ·exact W.g16 _k28 29 Q9 Q6 F1 Q7 F8 G0 F7 un ut ya hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m0|m0
    ·exact W.g16 _k28 30 Q9 F0 Q6 F1 Q7 F3 F8 F7 un ut hg la high.eq wax0 wax2 m0
    ·exact W.g16 _k28 31 Q9 F0 Q6 F1 Q7 F8 G0 F7 un ut ya hg high.eq wax0 wax2 m0
   ·rcases h.vCases with m0|⟨m0,m8,u5,u9,p4,p3⟩
    ·rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u8,k0⟩|⟨m1,m9,u8,k0⟩|⟨m1,m9,u8,k0,p0⟩|⟨m1,m9,u8,k0,p0⟩
     ·exact W.g16 _k29 0 Q9 Q6 F1 F3 F8 F7 av ya lm high.eq m3 wax0 wax1 wax2 m0 m1
     ·rcases step53 k (53) with m2|m2
      ·rcases step53 r (42) with m4|m4
       ·exact False.elim (W.f7 _k6 0 Q7 Q8 F3 hg lm high.eq m9 m4)
       ·exact W.g16 _k29 1 Q9 F8 F7 Q1 ut ya high.eq m3 wax0 wax1 wax2 m0 m9 u8 m2 m4
      ·exact W.g16 _k29 2 Q9 F1 F3 F8 F7 Q1 ut ya hg high.eq wax0 wax1 wax2 m0 u8 m2
     ·rcases step53 k (53) with m2|m2
      ·exact False.elim (W.f8 _k7 12 Q6 lm high.eq m3 wax0 m0 m9 m2)
      ·exact W.g16 _k29 3 Q9 Q6 F1 F3 F8 F7 Q1 ut ya hg high.eq wax0 wax1 wax2 m0 m2
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m2|m2
      ·rcases step53 p (391) with m4|m4
       ·rcases step53 r (43) with m5|m5
        ·exact False.elim (W.f7 _k6 8 Q7 Q8 hg ie lm high.eq m9 m5)
        ·exact W.g17 _k34 20 Q9 F1 F8 F7 Q1 ut lm high.eq m3 wax0 wax1 wax2 m0 k0 m2 m4 m5
       ·rcases step53 w (86) with m5|m5
        ·exact False.elim (W.f7 _k6 4 h.q.he.1 Q7 hg ie lm m9 m5)
        ·exact W.g16 _k29 4 Q9 Q6 Q8 F8 F7 Q1 ut lm high.eq m3 wax0 wax1 wax2 m0 m2 m5
      ·rcases step53 k (53) with m4|m4
       ·rcases step53 r (44) with m5|m5
        ·exact False.elim (W.f7 _k6 6 Q7 Q8 ya hg ie lm m2 m5)
        ·exact W.g16 _k29 5 Q9 F8 F7 Q1 ut ya ie high.eq high.w5 m3 wax0 wax1 wax2 m0 m4 m5
       ·exact W.g16 _k29 6 Q9 F1 F8 F7 Q1 ut ya hg high.eq wax0 wax1 wax2 m0 m9 u8 m4
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m2|m2
      ·rcases step53 p (391) with m4|m4
       ·rcases step53 r (43) with m5|m5
        ·exact False.elim (W.f7 _k6 8 Q7 Q8 hg ie lm high.eq m9 m5)
        ·exact W.g17 _k34 20 Q9 F1 F8 F7 Q1 ut lm high.eq m3 wax0 wax1 wax2 m0 k0 m2 m4 m5
       ·rcases step53 w (86) with m5|m5
        ·exact False.elim (W.f7 _k6 4 h.q.he.1 Q7 hg ie lm m9 m5)
        ·exact W.g16 _k29 4 Q9 Q6 Q8 F8 F7 Q1 ut lm high.eq m3 wax0 wax1 wax2 m0 m2 m5
      ·rcases step53 k (53) with m4|m4
       ·rcases step53 r (44) with m5|m5
        ·exact False.elim (W.f7 _k6 6 Q7 Q8 ya hg ie lm m2 m5)
        ·exact W.g16 _k29 5 Q9 F8 F7 Q1 ut ya ie high.eq high.w5 m3 wax0 wax1 wax2 m0 m4 m5
       ·exact W.g16 _k29 6 Q9 F1 F8 F7 Q1 ut ya hg high.eq wax0 wax1 wax2 m0 m9 u8 m4
    ·exact W.g16 _k29 7 Q9 Q6 F1 F8 F7 Q1 ya high.eq high.w2 m3 wax0 wax1 wax2 m0 m8 p3
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact W.g16 _k29 8 Q9 F0 Q6 F1 F8 F7 un ut uv ya high.eq high.w2 high.w5 m3 wax0 wax1
    ·exact W.g16 _k29 9 Q9 F0 Q6 F1 F8 F7 un ut uv ya high.eq high.w2 high.w5 m3 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g16 _k29 10 F0 Q6 F1 F8 G0 F7 un ut ya lm high.eq high.w2 high.w5 m3 u7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g16 _k29 11 F0 Q6 F1 F8 G0 F7 un ut ya lm high.eq high.w2 high.w5 m3 u7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g16 _k29 12 F0 Q6 F1 F8 G0 F7 un ut ya lm high.eq high.w2 high.w5 m3 u7 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchA64gapi0b068
section UnitBranchE128den67
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceE128denx67:EvenRules53 128 ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases h.vCases with m0|⟨m0,m8,u5,u9,p4,p3⟩
  ·exact W.g12 _k10 8 h.q.hc h.q.hi h.q.hs h.b0 h.so h.oddLimit un ut erz hz.hw m0
  ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
   rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m1|m1
   ·exact W.g12 _k10 9 h.q.hc h.q.hi h.bi h.pay.pole.1 un kz m0 ve vr vw m1
   ·exact False.elim (W.f2 _k1 5 ya m8 m1)
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F1:=h.q.hi;have F5:=h.oddLimit;have F8:=h.bi;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with m0|⟨m0,m8,u5,u9,p4,p3⟩
  ·rcases step53 k (0) with m1|m1
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m2|m2
    ·rcases step53 r (0) with m4|m4
     ·exact W.g13 _k13 10 Q9 F8 F5 re un ut uk hg ie hw m0 m4
     ·rcases step53 i (0) with m5|m5
      ·exact W.g13 _k13 11 Q9 Q6 Q7 F9 G0 un ut hg m1 m2 m4 m5
      ·exact W.g13 _k13 12 Q9 Q6 F9 G0 un ut hg hw m0 m2 m4 m5
    ·rcases step53 k (-1) with m4|m4
     ·exact W.g13 _k13 13 Q9 Q6 Q7 Q8 F9 G0 h.limit un ut ya hg m2 m4
     ·rcases step53 i (0) with m5|m5
      ·exact W.g13 _k13 14 Q9 Q6 Q7 F9 G0 F5 un ut hg m1 m2 m5
      ·rcases splitGap53 h.q.hp (by decide) (0) with u0|u0
       ·exact W.g13 _k13 15 Q9 Q6 F8 F5 un ut hg hw m0 m4 m5 u0
       ·exact W.g13 _k13 16 Q9 Q7 Q8 F9 G0 h.limit un ut ya hg ie m1 u0
   ·rcases splitGap53 h.q.hp (by decide) (0) with m2|m2
    ·exact W.g13 _k13 17 Q9 Q6 F1 F8 F5 un ut hg hw m0 m1 m2
    ·exact W.g13 _k13 18 Q9 Q6 F1 F9 G0 F5 un ut hg hw m0 m2
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m1|m1
   ·rcases step53 k (2) with m2|m2
    ·rcases splitMultiple53 hb0 (by decide) (0) with m4|m4
     ·rcases step53 w (-1) with m5|m5
      ·rcases step53 k (1) with u0|u0
       ·exact W.g13 _k13 19 Q9 Q6 F1 F8 Q1 un hg m0 u5 u9 m1 u0
       ·exact W.g13 _k13 20 Q9 Q6 F1 F8 Q1 un hg m0 u5 m1 m5 u0
      ·rcases splitGap53 h.q.hp (by decide) (0) with u0|u0
       ·exact False.elim (W.f4 _k3 1 Q6 u9 m4 m5 u0)
       ·exact W.g13 _k13 21 Q9 Q8 F9 G0 Q1 un hg ie m0 m1 m2 u0
     ·exact False.elim (W.f5 _k4 5 Q8 hw m0 m2 m4)
    ·rcases splitGap53 h.q.hp (by decide) (0) with m4|m4
     ·rcases splitMultiple53 hb0 (by decide) (0) with m5|m5
      ·exact W.g13 _k13 22 Q9 Q6 F1 F8 Q1 un hg m0 m1 m2 m4 m5
      ·exact W.g13 _k13 23 Q9 Q6 Q8 F8 Q1 un hg hw m0 m1 m4 m5
     ·rcases step53 k (3) with m5|m5
      ·rcases splitMultiple53 hb0 (by decide) (0) with u0|u0
       ·exact W.g13 _k13 24 Q9 Q6 F1 F8 Q1 un hg m0 u9 m1 m2 u0
       ·exact False.elim (W.f5 _k4 6 Q8 hw m0 m5 u0)
      ·rcases splitGap53 h.q.hp (by decide) (1) with u0|u0
       ·rcases splitMultiple53 hb0 (by decide) (0) with u1|u1
        ·exact W.g13 _k13 25 Q9 Q6 F1 F8 Q1 un hg m0 m1 m5 u0 u1
        ·exact W.g13 _k13 26 Q9 Q6 Q8 F8 Q1 un hg hw m0 m1 u0 u1
       ·rcases step53 k (4) with u1|u1
        ·exact W.g13 _k13 27 Q9 F1 F8 Q1 un hg ie m0 u9 m1 u0 u1
        ·rcases splitGap53 h.q.hp (by decide) (2) with u4|u4
         ·exact W.g13 _k13 28 Q9 Q6 F1 F8 Q1 un hg hw m0 m1 u1 u4
         ·exact W.g13 _k13 29 Q9 F1 F9 G0 Q1 un hg ie hw m0 m1 u4
   ·exact False.elim (W.f2 _k1 5 ya m8 m1)
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q5:=h.q.he.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F1:=h.q.hi;have F8:=h.bi;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with m0|⟨m0,m8,u5,u9,p4,p3⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with m1|m1
   ·rcases splitGap53 h.q.hp (by decide) (50) with m2|m2
    ·exact False.elim (W.f9 _k8 5 Q6 Q7 Q8 h.q.ha F9 G0 hg high.eq m1 m2)
    ·rcases step53 k (76) with m4|m4
     ·exact W.g13 _k13 30 F9 G0 un ut ya cm hg ie high.eq m0 m1 m2 m4
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m5|m5
      ·exact W.g13 _k13 31 Q6 F1 G0 un ut cm hg la high.eq m0 m1 m4 m5
      ·exact W.g13 _k14 0 Q6 F9 G0 un ut ya cm hg high.eq m0 m1 m4 m5
   ·rcases h.bucket hg with m2|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩
    ·rcases h.mains60 high.toHigh53 with ⟨m4,u6⟩|⟨m4,u6,k4,k5⟩|⟨m4,u6,k4,k5⟩|⟨m4,u6,k4,k5,p6⟩|⟨m4,u6,k4,k5,p6⟩
     ·exact W.g13 _k14 1 Q9 Q5 F8 un ya ie lm high.eq high.w5 m0 m1 m2 m4
     ·exact W.g13 _k14 2 Q9 F1 F8 Q1 un ya lm high.eq m0 m1 m2 u6 k4
     ·exact W.g13 _k14 3 Q9 F1 F8 Q1 un ya lm high.eq high.w5 m0 m1 m2 u6
     ·rcases splitGap53 h.q.hp (by decide) (43) with m5|m5
      ·exact W.g13 _k14 4 Q9 F8 Q1 un ya ie lm high.eq high.w5 m0 m1 m2 m5
      ·rcases high.step66 (1) F1 Q5 Q1 with u0|u0|u0
       ·exact W.g13 _k14 5 Q9 F8 Q1 un ya ie high.eq high.w5 m0 m1 m2 m5 u0
       ·exact False.elim (W.f5 _k4 7 Q5 high.eq m2 u6 m5 u0)
       ·rcases step53 p (810) with u1|u1
        ·rcases step53 r (89) with u4|u4
         ·exact False.elim (W.f7 _k6 10 Q7 Q8 hg ie high.eq high.w5 u0 u4)
         ·exact W.g14 _k17 21 Q9 F8 Q1 un ya ie high.eq high.w5 m0 m1 m2 k5 u1 u4
        ·rcases step53 r (89) with u4|u4
         ·exact False.elim (W.f7 _k6 10 Q7 Q8 hg ie high.eq high.w5 u0 u4)
         ·rcases high.step66 (2) F1 Q5 Q1 with k1|k1|k1
          ·exact W.g13 _k14 6 Q9 F8 Q1 un ya ie high.eq high.w5 m0 m1 m2 u4 k1
          ·exact W.g13 _k14 7 Q9 F1 F8 Q1 un ya high.eq m0 m1 m2 k4 u4 k1
          ·rcases step53 k (107) with k3|k3
           ·exact W.g13 _k14 8 Q9 F8 Q1 un ya ie high.eq high.w5 m0 m1 m2 k1 k3
           ·exact W.g13 _k14 9 Q9 Q5 F8 Q1 un ya ie high.eq high.w5 m0 m1 m2 k3
     ·rcases splitGap53 h.q.hp (by decide) (43) with m5|m5
      ·exact W.g13 _k14 4 Q9 F8 Q1 un ya ie lm high.eq high.w5 m0 m1 m2 m5
      ·rcases high.step66 (1) F1 Q5 Q1 with u0|u0|u0
       ·exact W.g13 _k14 5 Q9 F8 Q1 un ya ie high.eq high.w5 m0 m1 m2 m5 u0
       ·exact False.elim (W.f5 _k4 7 Q5 high.eq m2 u6 m5 u0)
       ·rcases step53 p (810) with u1|u1
        ·rcases step53 r (89) with u4|u4
         ·exact False.elim (W.f7 _k6 10 Q7 Q8 hg ie high.eq high.w5 u0 u4)
         ·exact W.g14 _k17 21 Q9 F8 Q1 un ya ie high.eq high.w5 m0 m1 m2 k5 u1 u4
        ·rcases step53 r (89) with u4|u4
         ·exact False.elim (W.f7 _k6 10 Q7 Q8 hg ie high.eq high.w5 u0 u4)
         ·rcases high.step66 (2) F1 Q5 Q1 with k1|k1|k1
          ·exact W.g13 _k14 6 Q9 F8 Q1 un ya ie high.eq high.w5 m0 m1 m2 u4 k1
          ·exact W.g13 _k14 7 Q9 F1 F8 Q1 un ya high.eq m0 m1 m2 k4 u4 k1
          ·rcases step53 k (107) with k3|k3
           ·exact W.g13 _k14 8 Q9 F8 Q1 un ya ie high.eq high.w5 m0 m1 m2 k1 k3
           ·exact W.g13 _k14 9 Q9 Q5 F8 Q1 un ya ie high.eq high.w5 m0 m1 m2 k3
    ·exact W.g13 _k14 10 Q6 F9 G0 un ut ya lm la high.eq high.w2 m0 m2 u2
    ·rcases splitGap53 h.q.hp (by decide) (127) with m4|m4
     ·exact False.elim (W.f6 _k5 16 Q6 Q7 Q8 h.q.ha lm m2 m4)
     ·exact W.g13 _k14 11 F9 G0 un ut ya lm la high.eq high.w2 m0 m2 u2 m4
    ·exact W.g13 _k14 12 Q6 F9 G0 un ut ya cm lm la high.eq high.w2 m0 u2
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m1|m1
   ·rcases splitMultiple53 hb0 (by decide) (2) with m2|m2
    ·rcases splitGap53 h.q.hp (by decide) (51) with m4|m4
     ·exact False.elim (W.f6 _k5 17 Q6 hg high.eq m8 u9 m2 m4)
     ·exact W.g13 _k14 13 F1 F9 G0 Q1 un cm ie high.eq m0 m8 m1 m2 m4
    ·rcases h.bucket hg with m4|⟨m4,u6⟩|⟨m4,u6⟩|⟨m4,u6⟩
     ·exact W.g13 _k14 14 Q9 Q6 F1 F8 Q1 un high.eq high.w2 m0 m8 m1 m2 m4
     ·exact W.g13 _k14 15 Q6 F1 F9 G0 Q1 un high.eq high.w2 m0 m8 m1 m4 u6
     ·rcases splitGap53 h.q.hp (by decide) (128) with m5|m5
      ·exact False.elim (W.f7 _k6 11 Q6 Q8 high.eq high.w2 m0 m8 m4 m5)
      ·exact W.g13 _k14 16 F1 F9 G0 Q1 un ie high.eq m0 m8 m1 m4 u6 m5
     ·exact W.g13 _k14 17 Q6 F1 F9 G0 Q1 un cm high.eq high.w2 m0 m8 m1 u6
   ·exact False.elim (W.f2 _k1 5 ya m8 m1)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchE128den67
section UnitBranchE128spread67
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceE128spreadx67:EvenRules53 128 ⟨430872275,443132935,-499999900,215316931,160710009,-277103578,-215555093,2692026,55083846,340104832,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q9:=h.q.hc;have F1:=h.q.hi;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with m0|m0|m0
  ·rcases h.zeros60 with ⟨m1,m9⟩|⟨m1,m9⟩|⟨m1,m9,u8,k0⟩|⟨m1,m9,u8,k0⟩|⟨m1,m9,u8,k0⟩|⟨m1,m9,u8,k0⟩|⟨m1,m9,u8,k0⟩
   ·exact W.g12 _k10 10 Q9 F1 Q7 F9 G0 un yn ay erz az m0 m1
   ·rcases step53 w (0) with m2|m2
    ·exact W.g12 _k10 11 Q9 F1 Q7 F9 Q1 un yn ezr kwz m0 m2
    ·rcases splitGap53 h.q.hp (by decide) (0) with m4|m4
     ·exact W.g12 _k10 12 Q9 Q7 F9 Q1 un ay ez erz kz m9 m2 m4
     ·exact W.g12 _k10 13 Q9 Q6 F1 Q7 F9 G0 Q1 un ay m0 m9 m4
   ·rcases splitGap53 h.q.hp (by decide) (0) with m2|m2
    ·exact False.elim (W.f5 _k4 8 Q6 m0 m9 u8 m2)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m4|m4
     ·exact W.g12 _k10 14 Q9 F1 F9 G0 Q1 un ay ez az m0 m2 m4
     ·exact W.g12 _k10 15 Q9 Q6 F1 Q7 F9 G0 Q1 un m0 m2 m4
   ·rcases splitGap53 h.q.hp (by decide) (0) with m2|m2
    ·exact False.elim (W.f5 _k4 8 Q6 m0 m9 u8 m2)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m4|m4
     ·exact W.g12 _k10 14 Q9 F1 F9 G0 Q1 un ay ez az m0 m2 m4
     ·exact W.g12 _k10 15 Q9 Q6 F1 Q7 F9 G0 Q1 un m0 m2 m4
   ·rcases splitGap53 h.q.hp (by decide) (0) with m2|m2
    ·exact False.elim (W.f5 _k4 8 Q6 m0 m9 u8 m2)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m4|m4
     ·exact W.g12 _k10 14 Q9 F1 F9 G0 Q1 un ay ez az m0 m2 m4
     ·exact W.g12 _k10 15 Q9 Q6 F1 Q7 F9 G0 Q1 un m0 m2 m4
   ·rcases splitGap53 h.q.hp (by decide) (0) with m2|m2
    ·exact False.elim (W.f5 _k4 8 Q6 m0 m9 u8 m2)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m4|m4
     ·exact W.g12 _k10 14 Q9 F1 F9 G0 Q1 un ay ez az m0 m2 m4
     ·exact W.g12 _k10 15 Q9 Q6 F1 Q7 F9 G0 Q1 un m0 m2 m4
   ·rcases splitGap53 h.q.hp (by decide) (0) with m2|m2
    ·exact False.elim (W.f5 _k4 8 Q6 m0 m9 u8 m2)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m4|m4
     ·exact W.g12 _k10 14 Q9 F1 F9 G0 Q1 un ay ez az m0 m2 m4
     ·exact W.g12 _k10 15 Q9 Q6 F1 Q7 F9 G0 Q1 un m0 m2 m4
  ·exact W.g12 _k10 16 Q9 h.q.he.1 F1 Q7 F9 G0 un ut ay erz az m0
  ·exact W.g12 _k10 17 Q9 Q6 Q7 F9 G0 un ut yn ez kwz m0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact W.g13 _k14 18 h.q.hc h.q.hi h.q.hr h.b0 h.so un ut ue yn hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q5:=h.q.he.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F1:=h.q.hi;have F9:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with m0|m0
  ·rcases step53 r (102) with m1|m1
   ·rcases splitGap53 h.q.hp (by decide) (50) with m2|m2
    ·exact False.elim (W.f9 _k8 5 Q6 Q7 Q8 h.q.ha F9 h.so hg high.eq m0 m2)
    ·exact False.elim (W.f9 _k8 6 Q7 h.q.ha F9 h.so hg ie high.eq m0 m1 m2)
   ·rcases splitGap53 h.q.hp (by decide) (51) with m2|m2
    ·exact W.g13 _k14 19 Q7 F9 h.so un ut ay cm hg la high.eq m0 m1 m2
    ·exact W.g13 _k14 20 Q5 F1 Q7 F9 h.so un ut ay cm hg high.eq m0 m2
  ·rcases h.bucket hg with m1|⟨m1,m9⟩|⟨m1,m9⟩|⟨m1,m9⟩
   ·rcases h.mains60 high.toHigh53 with ⟨m2,u2⟩|⟨m2,u2,k8,p2⟩|⟨m2,u2,k8,p2⟩|⟨m2,u2,k8,p2,p9⟩|⟨m2,u2,k8,p2,p9⟩
    ·exact W.g13 _k14 21 Q9 F1 F9 un uv ay ie high.eq high.w2 high.w5 m0 m1 m2
    ·rcases h.vCases with m4|⟨m4,u6,k4,k5,p6,p8⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with m5|m5
      ·exact W.g13 _k14 22 Q9 h.q.ha F9 Q1 un yn high.eq m0 m1 u2 k8 m4 m5
      ·exact W.g13 _k14 23 Q9 Q5 F1 F9 Q1 un yn high.eq m0 m1 u2 m4 m5
     ·exact W.g13 _k14 24 Q9 F1 F9 Q1 un yn ie high.eq high.w2 m0 m1 m4 u6
    ·rcases h.vCases with m4|⟨m4,u6,k4,k5,p6,p8⟩
     ·rcases high.step66 (0) F1 Q5 Q1 with m5|m5|m5
      ·rcases h.highCash64 high.toHigh53 with ⟨u0,n1⟩|u0|⟨u0,n1,n2,n4⟩|⟨u0,n1,n2,n4⟩
       ·exact False.elim (W.f1 _k0 3 m2 u0)
       ·rcases splitGap53 h.q.hp (by decide) (42) with u1|u1
        ·exact False.elim (W.f6 _k5 18 Q6 h.q.ha hg lm u2 m4 u1)
        ·exact False.elim (W.f7 _k6 12 F1 high.eq m1 u2 k8 m4 u0 u1)
       ·exact W.g13 _k14 25 Q9 F1 F9 Q1 un ay high.eq m0 m1 u2 m4 n1 n2
       ·rcases step53 a (3) with u1|u1
        ·rcases step53 p (373) with u4|u4
         ·rcases step53 k (106) with k1|k1
          ·exact False.elim (W.f8 _k7 17 Q6 lm high.eq m0 m1 u2 m4 k1)
          ·exact W.g14 _k17 22 Q9 Q6 F9 Q1 un ay lm high.eq m1 m4 n4 u1 u4 k1
         ·rcases step53 e (0) with k1|k1
          ·exact False.elim (W.f3 _k2 1 F1 u2 m4 k1)
          ·exact W.g13 _k14 26 Q9 F1 F9 Q1 un ay lm high.eq high.w5 m0 m1 m4 k1
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u4|u4
         ·exact False.elim (W.f2 _k1 6 ay u1 u4)
         ·rcases step53 r (87) with k1|k1
          ·exact False.elim (W.f6 _k5 19 Q6 hg lm u2 m4 u1 k1)
          ·exact W.g13 _k14 27 Q9 F9 Q1 un ay high.eq high.w5 m0 m1 u2 m4 m5 k1
      ·exact W.g13 _k14 28 Q9 F1 F9 Q1 un yn lm high.eq m0 m1 u2 m4 m5
      ·rcases h.highCash64 high.toHigh53 with ⟨u0,n1⟩|u0|⟨u0,n1,n2,n4⟩|⟨u0,n1,n2,n4⟩
       ·exact False.elim (W.f1 _k0 3 m2 u0)
       ·exact False.elim (W.f1 _k0 4 m5 u0)
       ·exact W.g13 _k14 29 Q9 F1 F9 Q1 un ay high.eq m0 m1 u2 m4 m5 n2
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u1|u1
        ·exact False.elim (W.f2 _k1 4 ay m5 u1)
        ·rcases splitGap53 h.q.hp (by decide) (43) with u4|u4
         ·exact False.elim (W.f6 _k5 20 Q6 hg lm u2 m4 m5 u4)
         ·rcases high.step66 (1) F1 Q5 Q1 with k1|k1|k1
          ·exact W.g13 _k14 30 Q9 F9 Q1 un ay high.eq high.w5 m0 m1 u2 m4 u4 k1
          ·exact False.elim (W.f7 _k6 13 F1 high.eq m1 u2 k8 m4 u4 k1)
          ·exact W.g13 _k14 31 Q9 F1 F9 Q1 un ay high.eq high.w5 m0 m1 u2 m4 k1
     ·exact False.elim (W.f6 _k5 3 Q6 F1 high.w2 k8 m4 u6)
    ·rcases high.step66 (0) F1 Q5 Q1 with m4|m4|m4
     ·rcases h.vCases with m5|⟨m5,n3,n5,n6,n7,n8⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u0|u0
       ·exact False.elim (W.f8 _k7 5 Q7 ay ie lm high.eq u2 u0)
       ·rcases step53 k (106) with u1|u1
        ·exact W.g13 _k15 0 Q9 F9 Q1 un ay ie lm high.eq high.w5 m0 m1 m5 u1
        ·rcases splitGap53 h.q.hp (by decide) (43) with u4|u4
         ·exact W.g13 _k15 1 Q9 F9 Q1 un ie high.eq m1 u2 m4 m5 u0 u1 u4
         ·rcases step53 p (821) with k1|k1
          ·rcases step53 a (5) with k3|k3
           ·exact False.elim (W.f10 _k9 1 Q7 ie high.eq m0 m1 m2 p2 m4 u4 k1 k3)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with k7|k7
            ·exact False.elim (W.f2 _k1 7 ay k3 k7)
            ·rcases step53 r (88) with k2|k2
             ·exact False.elim (W.f8 _k7 18 Q7 hg ie high.eq m2 m4 u4 k3 k2)
             ·rcases splitGap53 h.q.hp (by decide) (44) with p1|p1
              ·exact W.g13 _k15 2 Q9 F9 Q1 un ay high.eq high.w5 m1 k8 m5 u1 k2 p1
              ·exact W.g13 _k15 3 Q9 F9 Q1 un ay ie high.eq m0 m1 m4 m5 u1 p1
          ·rcases step53 a (5) with k3|k3
           ·rcases step53 p (827) with k7|k7
            ·exact False.elim (W.f10 _k9 2 Q7 ie high.eq m0 m1 m2 p2 m4 u4 k3 k7)
            ·rcases step53 k (107) with k2|k2
             ·exact False.elim (W.f9 _k8 7 Q7 ie high.eq m0 m1 m2 m4 u4 k3 k2)
             ·exact W.g13 _k15 4 Q9 Q5 F1 F9 Q1 un ay high.eq m1 m4 m5 k3 k2
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with k7|k7
            ·exact False.elim (W.f2 _k1 7 ay k3 k7)
            ·rcases step53 r (88) with k2|k2
             ·exact False.elim (W.f8 _k7 18 Q7 hg ie high.eq m2 m4 u4 k3 k2)
             ·rcases splitGap53 h.q.hp (by decide) (44) with p1|p1
              ·exact W.g13 _k15 2 Q9 F9 Q1 un ay high.eq high.w5 m1 k8 m5 u1 k2 p1
              ·exact W.g13 _k15 3 Q9 F9 Q1 un ay ie high.eq m0 m1 m4 m5 u1 p1
      ·exact False.elim (W.f6 _k5 5 ie high.w2 u2 m5 n3)
     ·exact False.elim (W.f7 _k6 14 Q7 ie lm high.eq u2 m4)
     ·rcases h.vCases with m5|⟨m5,n3,n5,n6,n7,n8⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u0|u0
       ·exact False.elim (W.f2 _k1 4 ay m4 u0)
       ·rcases splitGap53 h.q.hp (by decide) (43) with u1|u1
        ·exact W.g13 _k15 5 Q9 F9 Q1 un ie lm high.w5 m0 m1 m4 m5 u0 u1
        ·rcases high.step66 (1) F1 Q5 Q1 with u4|u4|u4
         ·rcases step53 e (0) with k1|k1
          ·rcases step53 k (107) with k3|k3
           ·exact False.elim (W.f8 _k7 19 Q7 ie m0 m1 m2 u1 u4 k1 k3)
           ·exact W.g13 _k15 6 Q9 Q5 F1 F9 Q1 un ay high.eq m0 m1 m5 u4 k3
          ·exact W.g13 _k15 7 Q9 F9 Q1 un ay high.eq high.w5 m0 m1 k8 m5 u1 k1
         ·exact False.elim (W.f5 _k4 7 Q5 high.eq m1 u2 u1 u4)
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with k1|k1
          ·exact False.elim (W.f2 _k1 8 ay u4 k1)
          ·rcases step53 p (810) with k3|k3
           ·rcases step53 r (89) with k7|k7
            ·exact False.elim (W.f7 _k6 10 Q7 Q8 hg ie high.eq high.w5 u4 k7)
            ·rcases high.step66 (2) F1 Q5 Q1 with k2|k2|k2
             ·exact W.g13 _k15 8 Q9 F9 Q1 un ay ie high.eq high.w5 m0 m1 m5 k7 k2
             ·exact False.elim (W.f9 _k8 8 Q5 Q7 ie high.eq m0 m1 p2 k3 k7 k2)
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with p1|p1
              ·exact False.elim (W.f2 _k1 9 ay k2 p1)
              ·rcases step53 k (107) with p7|p7
               ·exact W.g13 _k15 9 Q9 F9 Q1 un ie high.eq high.w5 m0 m1 m5 k2 p1 p7
               ·exact W.g14 _k17 23 Q9 Q7 F9 Q1 un ay ie high.eq high.w5 m0 m1 p2 k3 p7
           ·rcases step53 r (89) with k7|k7
            ·exact False.elim (W.f7 _k6 10 Q7 Q8 hg ie high.eq high.w5 u4 k7)
            ·rcases high.step66 (2) F1 Q5 Q1 with k2|k2|k2
             ·exact W.g13 _k15 8 Q9 F9 Q1 un ay ie high.eq high.w5 m0 m1 m5 k7 k2
             ·exact W.g13 _k15 10 Q9 Q5 F1 F9 Q1 un high.eq m0 m1 m5 k1 k7 k2
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with p1|p1
              ·exact False.elim (W.f2 _k1 9 ay k2 p1)
              ·rcases step53 k (107) with p7|p7
               ·exact W.g13 _k15 9 Q9 F9 Q1 un ie high.eq high.w5 m0 m1 m5 k2 p1 p7
               ·exact W.g13 _k15 11 Q9 Q5 F1 F9 Q1 un ay high.eq high.w5 m0 m1 m5 p7
      ·exact False.elim (W.f1 _k0 5 m4 n3)
    ·rcases high.step66 (0) F1 Q5 Q1 with m4|m4|m4
     ·rcases h.vCases with m5|⟨m5,n3,n5,n6,n7,n8⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u0|u0
       ·exact False.elim (W.f8 _k7 5 Q7 ay ie lm high.eq u2 u0)
       ·rcases step53 k (106) with u1|u1
        ·exact W.g13 _k15 0 Q9 F9 Q1 un ay ie lm high.eq high.w5 m0 m1 m5 u1
        ·rcases splitGap53 h.q.hp (by decide) (43) with u4|u4
         ·exact W.g13 _k15 1 Q9 F9 Q1 un ie high.eq m1 u2 m4 m5 u0 u1 u4
         ·rcases step53 p (821) with k1|k1
          ·rcases step53 a (5) with k3|k3
           ·exact False.elim (W.f10 _k9 1 Q7 ie high.eq m0 m1 m2 p2 m4 u4 k1 k3)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with k7|k7
            ·exact False.elim (W.f2 _k1 7 ay k3 k7)
            ·rcases step53 r (88) with k2|k2
             ·exact False.elim (W.f8 _k7 18 Q7 hg ie high.eq m2 m4 u4 k3 k2)
             ·rcases splitGap53 h.q.hp (by decide) (44) with p1|p1
              ·exact W.g13 _k15 2 Q9 F9 Q1 un ay high.eq high.w5 m1 k8 m5 u1 k2 p1
              ·exact W.g13 _k15 3 Q9 F9 Q1 un ay ie high.eq m0 m1 m4 m5 u1 p1
          ·rcases step53 a (5) with k3|k3
           ·rcases step53 p (827) with k7|k7
            ·exact False.elim (W.f10 _k9 2 Q7 ie high.eq m0 m1 m2 p2 m4 u4 k3 k7)
            ·rcases step53 k (107) with k2|k2
             ·exact False.elim (W.f9 _k8 7 Q7 ie high.eq m0 m1 m2 m4 u4 k3 k2)
             ·exact W.g13 _k15 4 Q9 Q5 F1 F9 Q1 un ay high.eq m1 m4 m5 k3 k2
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with k7|k7
            ·exact False.elim (W.f2 _k1 7 ay k3 k7)
            ·rcases step53 r (88) with k2|k2
             ·exact False.elim (W.f8 _k7 18 Q7 hg ie high.eq m2 m4 u4 k3 k2)
             ·rcases splitGap53 h.q.hp (by decide) (44) with p1|p1
              ·exact W.g13 _k15 2 Q9 F9 Q1 un ay high.eq high.w5 m1 k8 m5 u1 k2 p1
              ·exact W.g13 _k15 3 Q9 F9 Q1 un ay ie high.eq m0 m1 m4 m5 u1 p1
      ·exact False.elim (W.f6 _k5 5 ie high.w2 u2 m5 n3)
     ·exact False.elim (W.f7 _k6 14 Q7 ie lm high.eq u2 m4)
     ·rcases h.vCases with m5|⟨m5,n3,n5,n6,n7,n8⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u0|u0
       ·exact False.elim (W.f2 _k1 4 ay m4 u0)
       ·rcases splitGap53 h.q.hp (by decide) (43) with u1|u1
        ·exact W.g13 _k15 5 Q9 F9 Q1 un ie lm high.w5 m0 m1 m4 m5 u0 u1
        ·rcases high.step66 (1) F1 Q5 Q1 with u4|u4|u4
         ·rcases step53 e (0) with k1|k1
          ·rcases step53 k (107) with k3|k3
           ·exact False.elim (W.f8 _k7 19 Q7 ie m0 m1 m2 u1 u4 k1 k3)
           ·exact W.g13 _k15 6 Q9 Q5 F1 F9 Q1 un ay high.eq m0 m1 m5 u4 k3
          ·exact W.g13 _k15 7 Q9 F9 Q1 un ay high.eq high.w5 m0 m1 k8 m5 u1 k1
         ·exact False.elim (W.f5 _k4 7 Q5 high.eq m1 u2 u1 u4)
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with k1|k1
          ·exact False.elim (W.f2 _k1 8 ay u4 k1)
          ·rcases step53 p (810) with k3|k3
           ·rcases step53 r (89) with k7|k7
            ·exact False.elim (W.f7 _k6 10 Q7 Q8 hg ie high.eq high.w5 u4 k7)
            ·rcases high.step66 (2) F1 Q5 Q1 with k2|k2|k2
             ·exact W.g13 _k15 8 Q9 F9 Q1 un ay ie high.eq high.w5 m0 m1 m5 k7 k2
             ·exact False.elim (W.f9 _k8 8 Q5 Q7 ie high.eq m0 m1 p2 k3 k7 k2)
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with p1|p1
              ·exact False.elim (W.f2 _k1 9 ay k2 p1)
              ·rcases step53 k (107) with p7|p7
               ·exact W.g13 _k15 9 Q9 F9 Q1 un ie high.eq high.w5 m0 m1 m5 k2 p1 p7
               ·exact W.g14 _k17 23 Q9 Q7 F9 Q1 un ay ie high.eq high.w5 m0 m1 p2 k3 p7
           ·rcases step53 r (89) with k7|k7
            ·exact False.elim (W.f7 _k6 10 Q7 Q8 hg ie high.eq high.w5 u4 k7)
            ·rcases high.step66 (2) F1 Q5 Q1 with k2|k2|k2
             ·exact W.g13 _k15 8 Q9 F9 Q1 un ay ie high.eq high.w5 m0 m1 m5 k7 k2
             ·exact W.g13 _k15 10 Q9 Q5 F1 F9 Q1 un high.eq m0 m1 m5 k1 k7 k2
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with p1|p1
              ·exact False.elim (W.f2 _k1 9 ay k2 p1)
              ·rcases step53 k (107) with p7|p7
               ·exact W.g13 _k15 9 Q9 F9 Q1 un ie high.eq high.w5 m0 m1 m5 k2 p1 p7
               ·exact W.g13 _k15 11 Q9 Q5 F1 F9 Q1 un ay high.eq high.w5 m0 m1 m5 p7
      ·exact False.elim (W.f1 _k0 5 m4 n3)
   ·exact W.g13 _k15 12 Q5 F1 Q7 F9 h.so un ut yn lm high.eq high.w2 m1 m9
   ·exact W.g13 _k15 13 Q5 F1 Q7 F9 h.so un ut yn lm high.eq high.w2 m1 m9
   ·exact W.g13 _k15 14 Q5 F1 Q7 F9 h.so un ut yn cm lm high.eq high.w2 m9
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchE128spread67
end

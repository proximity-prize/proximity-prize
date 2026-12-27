import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
namespace ProximityPrize.SubmissionBinaryLower
namespace _F623_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def MV:=s (m 8 v3) (m 4 v7)
def MW:=m 4 (a (s v3 v4) v7)
def MX:=a (a (a (s (s (m 2 v9) (m 5 (a (a MV v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)
def MY:=a (a (s (m 2 v4) v7) z1) v6
def MZ:=m 2 (k 1024)
def N0:=s (a (m 3 v6) v2) (m 2 v0)
def N1:=m 5 (a (a MV v15) v6)
def N2:=m 5 (a (a MV v16) v6)
def N3:=s (s (s (m 5 (a (a MV v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def N4:=m 3 (k 1024)
def N5:=a (a (a (a (a (a (a (m 1780659500 (s v0 v1)) (m 1776230100 v1)) (m (-1668401300) v2)) (m 356666300 v3)) (m 1021852800 (s v4 v5))) (m (-1378459100) v6)) (m (-274119100) (s v7 v5))) (m 15000005000 v8)
def N6:=a (a (a (a (a (a (a (m 1771003996 (s v0 v1)) (m 1779440297 v1)) (m (-2115392752) v2)) (m 370174275 v3)) (m 1010799786 (s v4 v5))) (m (-1380967041) v6)) (m (-276342096) (s v7 v5))) (m 15000000020 v8)
def N7:=a (a (a (a (a (a (a (m 1788226195 (s v0 v1)) (m 1773696515 v1)) (m (-1665989212) v2)) (m 342762827 v3)) (m 1033739784 (s v4 v5))) (m (-1376495590) v6)) (m (-429171883) (s v7 v5))) (m 127783123 v8)
def N8:=a (a (a (a (a (a (a (m 1771624699 (s v0 v1)) (m 1779233286 v1)) (m (-1671227201) v2)) (m 370509347 v3)) (m 1010303560 (s v4 v5))) (m (-1380805886) v6)) (m (-274993212) (s v7 v5))) (m 30779057 v8)
def N9:=a (a (a (a (a (a (a (m 1771487005 (s v0 v1)) (m 1855349239 v1)) (m (-1743283100) v2)) (m 380208232 v3)) (m 1059895330 (s v4 v5))) (m (-1440087563) v6)) (m (-280925635) (s v7 v5))) (m 32641154 v8)
def Na:=a (a (a (a (a (a (a (m 1752578300 (s v0 v1)) (m 1785595500 v1)) (m (-1677261300) v2)) (m 397218100 v3)) (m 988591800 (s v4 v5))) (m (-1385749900) v6)) (m (-279433000) (s v7 v5))) (m 43491500 v8)
def Nb:=a (a (a (a (a (a (a (m 1776834566 (s v0 v1)) (m 1777495741 v1)) (m (-2758876506) v2)) (m 555809358 v3)) (m 823650895 (s v4 v5))) (m (-1379453233) v6)) (m (-81183782) (s v7 v5))) (m 232966481 v8)
def Nc:=s (s (s N1 (m 42 v0)) (k 16)) (m 15 v15)
def Nd:=s (s (s N2 (m 42 v0)) (k 16)) (m 15 v16)
def Ne:=s v10 (m 2 v5)
def Nf:=s (s MV (k 34)) (m 31 v0)
def Ng:=m (-2) (k 1024)
def Nh:=m (-3) (k 1024)
def Ni:=s (m 4 v11) (m 2 (a v4 v0))
def Nj:=s v3 v4
def Nk:=m 2 v11
def Nl:=s v4 v6
def Nm:=m 4 (a (s v0 v1) v2)
def Nn:=s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1
def No:=s v2 v3
def Np:=m (-4) (k 1024)
def Nq:=m (-6) (k 1024)
def Nr:=s (a N1 (m 15 v6)) (m 42 v0)
def Ns:=s (a N2 (m 15 v6)) (m 42 v0)
def Nt:=s (s (s (a (m 5 (a (a MV v17) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)
def Nu:=m 7 (k 1024)
def Nv:=m 2 (a (k 340) z1)
def Nw:=n (k 1024)
def Nx:=a z0 z1
def Ny:=m (-12) (k 1024)
def Nz:=m 4 v11
def NA:=m 3 (a (a v9 (k 34)) (m 31 v0))
def NB:=m 20 (s (a (k 3) v2) (m 2 v0))
def NC:=m 4 (k 1024)
def ND:=m 6 (k 1024)
def NE:=a (s (m 4 v2) (m 3 v0)) v1
def NF:=m 4 (a Nj v6)
def NG:=m 4 (a No v5)
def NH:=m 4 (a Nj v5)
def NI:=s v1 (m 2 v0)
def NJ:=m 5 (k 1024)
def NK:=s v0 v1
def NL:=a (a (m 2 v4) v0) z1
def NM:=a (s (m 2 v4) v7) v6
def NN:=m 5 (a (a (s (m 8 v2) (m 4 v6)) v10) v5)
def NO:=m 4 (a (s v1 v2) v4)
def NP:=a v2 (m 3 v5)
def NQ:=m 15 (k 1024)
def NR:=s Nz (k 1024)
def NS:=s (m 2 v7) (m 2 v0)
def NT:=m 2 (s (m 3 v4) Nk)
def NU:=m 0 (k 1024)
def NV:=m 2 (a (k 341) z1)
def NW:=a v4 v0
def NX:=m 10 v5
def eT:=T (a (a (a (a (a Na (m 25212000 v9)) (m 189024500 v10)) (m 52997500 v11)) (m 37130900 v12)) (m 23286100 v13)) z0
def c:=L z0 v8
def d:=L z0 v0
def b:=L z0 v1
def o:=L NE (s (m 2 v3) v7)
def h:=L z0 v9
def f:=L z0 v10
def B:=L z0 v5
def bp:=L (a v6 v5) NW
def V:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def N:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def go:=E (a Nj v7) z0
def w:=L z0 v11
def e:=L z0 v12
def M:=L z0 v13
def l:=L z0 v2
def b0:=L (a v0 v2) z1
def lL:=L NE (s (m 2 v3) v6)
def Av:=L (s (m 2 v6) (m 2 v0)) v7
def Ax:=L v6 NW
def DU:=E NF (k 1024)
def Ay:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def d2:=L Nw v11
def bS:=L Ng v12
def br:=L z0 v4
def jv:=L (a (a Nf v14) v6) v9
def tG:=L NP v14
def b7:=L (a (a v6 v0) v2) z1
def dd:=L v7 NW
def y:=E MW (k 1024)
def b6:=L Np v13
def qK:=L (a (s (m 5 (a (a MV v14) v6)) (m 18 v10)) NX) v9
def qL:=L NS v14
def lV:=L (s (a (s (m 5 (a (a MV v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) NA
def g:=L v6 z1
def dY:=L v14 NL
def AR:=L v3 (s v14 (m 2 v7))
def I:=L z0 v6
def i:=L (m 2 v5) v10
def A:=L v10 z0
def AY:=L (s N3 NB) (m 2 v9)
def AZ:=L (s N3 (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def f0:=L z0 v14
def bH:=L v6 v4
def B0:=L (a v4 (m 2 v7)) (m 2 v14)
def B1:=L (s N3 (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def gw:=L (s N3 (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def iI:=L v3 (k 289)
def iJ:=L v9 (k 4059)
def x:=L v2 z0
def fj:=L (a v0 v1) z1
def Jl:=E NG (k 1024)
def Jt:=L (s (s (s (s (m 5 (a (a (s (m 8 v2) (m 4 v5)) v7) v4)) (m 42 v0)) (k 16)) (m 15 v7)) (m 10 (a (s (s (m 7 v7) (m 12 v5)) (m 4 v3)) (k 3)))) (m 2 v6)
def Jv:=L v2 (k 289)
def Jy:=L v6 (k 4059)
def jE:=E v1 z1
def JM:=E v7 z1
def JW:=L (k 2) v3
def qZ:=L v3 (k 288)
def r0:=L (a (k 4059) z1) v9
def r1:=L (a (k 288) z1) v3
def r2:=L (a (k 289) z1) v3
def Ba:=L (s N3 (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cj:=L v5 z1
def du:=L (s (m 5 Nf) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bv:=E MW MZ
def cN:=L (m (-8) (k 1024)) v13
def bK:=L N4 MW
def cO:=L Ny v13
def cs:=L v5 (a v3 v0)
def fl:=L (m 2 v2) (a v3 v0)
def dF:=L z0 (a (a v3 v7) v0)
def dZ:=L MW Nw
def g7:=L (m 3 MW) v13
def bI:=T (a (a (a (a (a (a (a Na (m 5000 v6)) (m 25212000 v9)) (m 189024500 v10)) (m (-532952600) v11)) (m 52997500 v12)) (m 37130900 v13)) (m 23286100 v14)) z0
def j:=L Nw v12
def z:=L Ng v13
def jG:=L (n v0) v3
def ch:=L (a (a Nf v15) v6) v9
def U:=L (a v2 v5) z1
def bg:=L NP v15
def b8:=L (s v11 (k 1024)) v8
def r:=L (k 1024) v11
def dO:=L (a Ny (m 3 MW)) v14
def cG:=L (s Nk v0) v4
def bz:=L z0 v15
def gx:=L MW z0
def r3:=L (a Nk v15) (a v7 v4)
def bi:=L Ny v14
def dv:=L v11 v4
def d9:=L (a (k 1024) v6) v4
def hN:=L MZ MW
def hO:=L (s (m 3 MW) NQ) v14
def e0:=L v7 v4
def jH:=L NJ MW
def b5:=L Np v14
def ce:=L Nu MW
def bb:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def t:=L Nw v13
def hP:=L v16 (k 1024)
def eU:=L (m (-5) (k 1024)) v14
def fT:=L (m 4 (s (s (a v15 Nk) v7) v4)) v16
def Ai:=L v15 (k 1024)
def fU:=L Ni v15
def hv:=L v16 MZ
def iC:=L MZ v12
def eV:=L MZ v14
def Aj:=L v15 MZ
def Ak:=L v16 N4
def lE:=L (k 1024) v13
def cb:=L (m 9 (k 1024)) v14
def Al:=L v15 N4
def bu:=E v3 (s v4 v7)
def q:=E v11 (k 1024)
def lF:=L NC v12
def gp:=L N4 v13
def es:=L v7 z0
def qD:=L Nx v7
def J:=L v5 z0
def e9:=L v0 z0
def ea:=L Nx v0
def dW:=L (m 2 v5) NW
def gq:=L z1 v5
def et:=L (k 2) v10
def Am:=L v1 z1
def tw:=L (k 2) v0
def An:=L NK (m 2 z0)
def bw:=E v2 z1
def qE:=L (m 2 Nx) Nl
def BI:=L (s v16 (k 1024)) v12
def BJ:=L (s v16 MZ) v13
def cg:=L MZ v11
def Ao:=L (a Nh (m 3 v16)) v14
def eu:=L (m 2 v2) v4
def BK:=L (s v15 (k 1024)) v12
def Ap:=L (s v15 MZ) v13
def Aq:=L (a Nh (m 3 v15)) v14
def jq:=L z0 v7
def lG:=L NE (s (m 2 v3) v5)
def qF:=L (k 1024) v6
def Ar:=L (a v4 z1) v5
def lH:=E v5 (s (a (m 2 v6) v7) v4)
def DM:=E NH NU
def DN:=E NH (m 1 (k 1024))
def dX:=L (a v6 v1) (a (a Nn v15) v0)
def lI:=L (a v4 z1) v7
def b9:=E v7 (s (a Nk v15) v4)
def lJ:=L (m (-9) (k 1024)) v14
def dC:=E MW N4
def bf:=L Nq v14
def As:=L Nl (m 2 (k 460))
def At:=L (m 2 (a (k 460) z1)) Nl
def hw:=E MW NC
def b2:=L Nh v14
def eW:=E MW NJ
def bM:=L NU v14
def cL:=L (a (m 3 (s v15 v0)) v6) NT
def bh:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def be:=E MW ND
def db:=L (a (s N1 (m 18 v10)) NX) v9
def gr:=L v3 z1
def jr:=L (k 1024) v4
def hx:=L (a (m 3 (s v5 v0)) v3) (m 2 (s (m 3 v2) (m 2 v4)))
def DO:=L No (m 2 (k 340))
def eX:=L (s (s (s Nr (k 31)) (m 15 v15)) (m 20 (s MY v15))) (m 2 v9)
def ev:=L Nv Nl
def hy:=L v3 (k 853)
def DP:=L v15 z0
def lK:=L z0 (s NM v15)
def js:=L N0 (s MY v15)
def BL:=L Nx v15
def dK:=L (a (k 853) z1) v3
def ew:=E v15 z1
def BM:=L v4 z1
def lM:=L (a (m 3 (s v7 v0)) v4) (m 2 (s (m 3 v3) (m 2 v6)))
def lN:=E v5 (s (a (m 2 v6) v7) v3)
def hz:=E v6 (k 1024)
def Au:=E NG ND
def BN:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def hA:=L v1 z0
def Aw:=L v2 (k 853)
def iD:=L (s (s (s Nr (k 31)) (m 15 v15)) (m 20 N0)) (m 2 v9)
def tx:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def DQ:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def BO:=E v5 z1
def D:=L (a v0 v2) v6
def hB:=L (s MY v15) z0
def hC:=L (s (s (a N1 (m 35 v6)) (k 25)) (m 21 v0)) v9
def bx:=L (m (-8) (k 1024)) v14
def dh:=L (m 5 v7) (a (a (s (a Nz (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cV:=L (m 8 (k 1024)) MW
def dc:=E v11 MZ
def cr:=E v8 v11
def ty:=L MW (m 9 (k 1024))
def tz:=E MW (m 10 (k 1024))
def fF:=L (m 11 (k 1024)) MW
def DR:=E v4 MZ
def DS:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def DT:=L v2 (k 1365)
def BP:=L (a (k 1365) z1) v4
def bB:=E v11 N4
def bC:=L Nk (m 3 v8)
def tA:=L MW NQ
def DV:=L z0 (s v15 v16)
def DW:=L (s v15 v16) v15
def dr:=E MW (m 16 (k 1024))
def tB:=L (m 17 (k 1024)) MW
def eY:=L NC v11
def ey:=L NC v8
def fg:=T (a (a (a (a (a N5 (m 25079400 v9)) (m 233100800 v10)) (m 51416600 v11)) (m 12150400 v12)) (m 33147400 v13)) z0
def b3:=L v1 v0
def bG:=T (a (a (a (a (a (a (a N5 (m 2274102800 v6)) (m 25079400 v9)) (m 233100800 v10)) (m (-540438800) v11)) (m 51416600 v12)) (m 12150400 v13)) (m 33147400 v14)) z0
def BQ:=L (a (s (m 5 Nf) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def DX:=L Nl (m 2 (k 1023))
def fV:=L (m 2 (a (k 1023) z1)) Nl
def DY:=L MW (m 1024 (n (k 49)))
def DZ:=L (m 1024 (a (n (k 49)) z1)) MW
def tC:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def tD:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def BR:=L v4 (k 921)
def tE:=L (a (k 921) z1) v4
def BS:=L v3 (k 563)
def BT:=L (a (k 563) z1) v3
def tF:=L (k 3) v15
def I0:=E NH NJ
def I1:=L v4 (k 716)
def Az:=L Nl (m 2 (k 358))
def AA:=L (a (k 716) z1) v4
def qG:=L (m 2 (a (k 358) z1)) Nl
def AB:=L (k 1024) v5
def jt:=L (a (m 3 (s v6 v0)) v3) (m 2 (s (m 3 v2) (m 2 v5)))
def gJ:=E v4 (s (a (m 2 v5) v6) v2)
def I2:=L z0 (s (a (s (m 2 v2) v4) v3) v6)
def AC:=L v2 (k 682)
def gs:=L Nl (m 2 (k 341))
def fG:=L (a (k 682) z1) v4
def d8:=L NV Nl
def AD:=L v15 z1
def AE:=L (k 2) v15
def I3:=L (s (s (s Nr (k 21)) (m 15 v15)) (m 20 (s MY v15))) (m 2 v9)
def AF:=L (s MY v15) N0
def I4:=L (s (s (s Nr (k 21)) (m 15 v15)) (m 20 N0)) (m 2 v9)
def ju:=L (k 2) N0
def bD:=T (a (a (a (a (a (a N6 (m 25124449 v9)) (m 217959104 v10)) (m 15000010000 v11)) (m 51980458 v12)) (m 9375383 v13)) (m 40959376 v14)) z0
def I5:=L MZ Nm
def bk:=L v15 NL
def eH:=L v3 (s v15 (m 2 v7))
def cE:=E v6 z0
def cM:=L (k 2) v4
def fW:=L (s Nc NB) (m 2 v9)
def fX:=L (s Nc (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def fY:=L (a v4 (m 2 v7)) (m 2 v15)
def fZ:=L (s Nc (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def ds:=L (s Nc (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def qH:=L v4 z0
def AG:=L Nx v4
def di:=L (s (a (s N1 (m 40 v4)) (m 10 v15)) (k 2)) NA
def eI:=L (s Nc (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def tH:=E Nm MZ
def BU:=L N4 Nm
def bq:=L Ng v14
def tI:=L MW Ng
def AH:=L (a Nq (m 1 MW)) v14
def bn:=T (a (a (a (a (a (a (a (a N6 (m 2115422762 v6)) (m 25124449 v9)) (m 217959104 v10)) (m (-538048530) v11)) (m 15000010000 v12)) (m 51980458 v13)) (m 9375383 v14)) (m 40959376 v15)) z0
def bT:=L (a (a Nf v16) v6) v9
def b4:=L NP v16
def lO:=L (a Nq (m 1 MW)) v15
def tJ:=L z0 MW
def b1:=L Nq v15
def bo:=L z0 v16
def eb:=L (a Nk v16) (a v7 v4)
def I6:=L MZ v0
def I7:=E v0 (k 1024)
def I8:=L Nm (k 1024)
def I9:=L Nu Nm
def cF:=L (m 4 (s (s (a v16 Nk) v7) v4)) v17
def qI:=L v17 (k 1024)
def bl:=L Np v15
def cW:=L MZ v13
def cx:=L NU v15
def eZ:=L NC v13
def gu:=L ND v15
def dL:=L Ni v16
def AI:=L (k 1024) v0
def AJ:=L (m 4 v0) v1
def Ia:=L v1 (k 1024)
def Ib:=L v1 MZ
def Ic:=L v1 N4
def g0:=L Nz v13
def qJ:=L v17 MZ
def lP:=L v17 N4
def jw:=L v17 NR
def jx:=L v16 NR
def eJ:=L (s v17 (k 1024)) v13
def lQ:=L (a Ng (m 2 v17)) v15
def lR:=L (a Nh (m 3 v18)) v14
def AK:=L (m 4 (s (s (a v16 Nk) v7) v4)) v18
def g1:=L Ni v18
def lS:=L (a Ng (m 2 v18)) v15
def g2:=L (a Nh (m 3 v17)) v14
def lT:=L v18 NR
def AL:=L (s v16 (k 1024)) v13
def lU:=L (a Ng (m 2 v16)) v15
def fh:=L Ni v17
def jy:=L Nz v18
def BV:=L Nz v16
def W:=E v7 (s (a Nk v16) v4)
def Id:=E Nm ND
def ez:=L (a v6 v1) (a (a Nn v16) v0)
def tK:=L (k 3) v16
def dD:=E v16 z1
def cq:=L Ng v15
def Ie:=L v2 z1
def If:=E v3 (s (a (m 2 v4) v5) v1)
def Ig:=E (m 4 (a NK v3)) NJ
def Ih:=L (s v1 v2) (m 2 (k 358))
def Ii:=L (k 4) (s (m 2 v0) v3)
def bJ:=L (a (m 3 (s v16 v0)) v6) NT
def dE:=L (a (s N2 (m 18 v10)) NX) v9
def bs:=L Nh v15
def iE:=L N0 (s MY v16)
def ec:=L (s (s (s Ns (k 31)) (m 15 v16)) (m 20 (s MY v16))) (m 2 v9)
def jz:=L No (m 2 (k 341))
def AM:=E v6 z1
def tL:=L v16 z1
def gK:=L z0 (s NM v16)
def BW:=L (s (s (s Ns (k 21)) (m 15 v16)) (m 20 (s MY v16))) (m 2 v9)
def qM:=L (s MY v16) N0
def BX:=L (s (s (s Ns (k 21)) (m 15 v16)) (m 20 N0)) (m 2 v9)
def gv:=L (s (s (s Ns (k 31)) (m 15 v16)) (m 20 N0)) (m 2 v9)
def g3:=L (s MY v16) z0
def g4:=L (s (s (a N2 (m 35 v6)) (k 25)) (m 21 v0)) v9
def bV:=T (a (a (a (a (a (a N8 (m 25121519 v9)) (m 167693982 v10)) (m 10000 v11)) (m 51882821 v12)) (m 9145429 v13)) (m 41312016 v14)) z0
def hD:=L NS v15
def BY:=E NF MZ
def Ij:=L N4 NF
def bc:=T (a (a (a (a (a (a (a (a N8 (m 10 v6)) (m 25121519 v9)) (m 167693982 v10)) (m (-537704240) v11)) (m 10000 v12)) (m 51882821 v13)) (m 9145429 v14)) (m 41312016 v15)) z0
def jA:=L (s v18 (k 1024)) v13
def AN:=L (a v0 v1) v5
def AO:=L (a (m 3 (s v10 v0)) v5) (m 2 (s (m 3 v3) (m 2 v9)))
def AP:=E v6 (s (a (m 2 v9) v10) v3)
def AQ:=E v9 (k 1024)
def BZ:=E (m 4 (a No v6)) ND
def D0:=L (a (s NN (m 18 v8)) (m 10 v4)) v7
def Ik:=L (s v8 (m 2 v4)) (m 4 (k 76))
def D1:=L Nv (s v3 v5)
def Il:=L v7 (k 1319)
def D2:=L v10 z1
def D3:=L v0 (a z1 NK)
def Im:=L (a z1 z1) v0
def lW:=L (a v0 v1) v4
def In:=L v2 (k 852)
def iF:=L Ne (m 4 (k 76))
def D4:=L v9 (k 1319)
def tM:=L (a (k 852) z1) v3
def Io:=L v7 (k 1365)
def qN:=L (a v0 v1) v3
def qO:=E v5 (k 1024)
def D5:=L Nv No
def Ip:=L v6 z0
def AS:=L Nx v16
def tN:=L v7 (k 1366)
def D6:=L (a (k 1319) z1) v9
def D7:=L (a (k 1366) z1) v7
def AT:=L (k 3) v5
def qP:=L z0 v3
def AU:=L (a (a (s (s (s (m 8 v1) (m 4 v4)) (k 34)) (m 31 v0)) v7) v3) v5
def AV:=E v4 (s (a (m 2 v6) v7) v2)
def AW:=L (m 5 v4) (a (a (s (a (m 4 v6) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def tO:=E NO ND
def D8:=L v5 (k 1307)
def iG:=L (m 4 (a (k 76) z1)) Ne
def D9:=L v1 (k 853)
def AX:=L (a (k 1307) z1) v9
def Iq:=L v16 z0
def Da:=E v4 N4
def Ir:=L No (m 2 (k 1023))
def Is:=L (k 2) v1
def It:=L NI (m 4 z0)
def tP:=L (m 4 Nx) Ne
def Db:=L v4 (k 2048)
def Dc:=L (a (k 2048) z1) v4
def Dd:=L v7 (k 4096)
def De:=E v6 (s (a (m 2 v7) v8) v4)
def Iu:=E v7 N4
def Iv:=E NF (m 16 (k 1024))
def Iw:=L (m 2 (a (k 1023) z1)) (s v4 v5)
def Ix:=L v8 z1
def Iy:=L (k 2) (s (a (m 3 v5) v2) (m 2 v0))
def Iz:=L (a (k 4096) z1) v6
def IA:=L (s (a (a (s (m 2 v2) v4) z1) v3) v6) z0
def Df:=L (k 2) v16
def IB:=E v6 N4
def IC:=E NH (m 16 (k 1024))
def ID:=L (k 2) v7
def IE:=L v3 (k 2048)
def Dg:=L (a (k 2048) z1) v3
def Dh:=L No MZ
def tQ:=L (m 2 (a (k 1024) z1)) Nl
def IF:=E v5 N4
def bj:=T (a (a (a (a (a (a (a Nb (m 25096925 v9)) (m 167529811 v10)) (m 132540264 v11)) (m 51578149 v12)) (m 45684619 v13)) (m 6765315 v14)) (m 22088377 v15)) z0
def dM:=L (s (a (s N2 (m 40 v4)) (m 10 v16)) (k 2)) NA
def dt:=L v16 NL
def hE:=L v3 (s v16 (m 2 v7))
def tR:=L (s Nd NB) (m 2 v9)
def hF:=L (s Nd (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def iH:=L (a v4 (m 2 v7)) (m 2 v16)
def tS:=L (s Nd (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def g5:=L (s Nd (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def hG:=L (s Nd (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def IG:=L NS v16
def IH:=L (a NW v1) z1
def II:=L z0 (a (a v2 v5) v0)
def IJ:=L NG Nw
def IK:=L Nj (m 2 (k 127))
def f1:=L (m 3 MW) v14
def tT:=E MW Nw
def qQ:=L (m 2 (a (k 127) z1)) Nl
def IL:=L v4 (k 256)
def Di:=L v16 (a z1 (s v16 v17))
def Dj:=L (s v16 v17) (m 2 z0)
def IM:=L (a (k 256) z1) v4
def tU:=L (a (s v16 (m 2 v7)) z1) v3
def IN:=L Ne (m 4 z0)
def IO:=L (k 4) (s (m 2 v3) v7)
def IP:=L NO Nw
def IQ:=E v0 z1
def IR:=E v3 z0
def IS:=L v0 (a v1 v4)
def IT:=L No (m 2 (k 128))
def Dk:=L v7 (n z1)
def IU:=L (m 2 (a (k 128) z1)) Nl
def IV:=L (a Nq (m 0 MW)) v15
def ba:=T (a (a (a (a (a (a (a (a (a Nb (m 10 v6)) (m 25096925 v9)) (m 167529811 v10)) (m (-735571952) v11)) (m 132540264 v12)) (m 51578149 v13)) (m 45684619 v14)) (m 6765315 v15)) (m 22088377 v16)) z0
def tV:=L (a Ny (m 3 MW)) v15
def Dl:=L (a Nq (m 0 MW)) v16
def bE:=L Nq v16
def ct:=L NP v17
def hH:=L (a Nk v17) (a v7 v4)
def fi:=L Ny v15
def hI:=L (s (m 3 MW) NQ) v15
def IW:=L v3 (k 512)
def IX:=L (a (k 512) z1) v3
def IY:=L (k 1024) v2
def IZ:=L (a (m 2 v2) v3) (a v1 v0)
def tW:=L v0 (k 1025)
def J0:=L (k 3) v3
def J1:=E v1 MZ
def J2:=E v1 N4
def J3:=L NC v1
def tX:=L (k 1024) v3
def J4:=L (a (m 2 v3) v4) (a v2 v1)
def J5:=L v1 (k 1025)
def Dm:=E v4 z1
def Dn:=L (k 4) (s (m 2 v0) v2)
def J6:=L (a (k 1025) z1) v0
def J7:=L NK (m 2 (k 512))
def Do:=L (m 2 (a (k 512) z1)) Nl
def J8:=L MZ NG
def J9:=L (m 2 (a (k 512) z1)) Nj
def Ja:=L v2 (k 514)
def Dp:=L (k 4) (s (m 2 v2) v5)
def Jb:=L (a (k 514) z1) v3
def hJ:=L (a (a Nf v17) v6) v9
def qR:=L Nw v14
def B2:=L (m (-5) (k 1024)) v15
def gL:=L (m 4 (s (s (a v17 Nk) v7) v4)) v18
def Jc:=L v18 (k 1024)
def lX:=L Ng v16
def tY:=L NU v16
def tZ:=L (k 1024) v14
def qS:=L N4 v16
def jB:=L N4 v14
def iK:=L NQ v16
def B3:=L MZ v15
def Jd:=L v18 MZ
def g6:=L (m 9 (k 1024)) v15
def Dq:=L v18 N4
def qT:=L (s v18 MZ) v14
def Je:=E v2 (s v3 v5)
def Jf:=L (m 2 Nx) Nj
def Jg:=L v2 (k 2)
def Dr:=L (a (k 2) z1) v3
def jC:=L (a Np (m 2 v18)) v16
def Ds:=L (a Nh (m 3 v19)) v15
def Jh:=L (m 4 (s (s (a v17 Nk) v7) v4)) v19
def Ji:=L (s v19 (k 1024)) v13
def Dt:=L Ni v19
def Du:=L (a Np (m 2 v19)) v16
def jD:=L (a Nh (m 3 v18)) v15
def Jj:=L v19 NR
def gM:=L (s v17 MZ) v14
def qU:=L (a Np (m 2 v17)) v16
def Jk:=L Nz v19
def hK:=L Nz v17
def qV:=L (a Nh (m 3 v17)) v15
def Dv:=E NH MZ
def Jm:=L v4 (k 1023)
def Jn:=L (a (k 1023) z1) v0
def Jo:=L NK (m 2 (k 511))
def Dw:=L (a v0 v2) v5
def Jp:=L (a v4 z1) v6
def Jq:=L (m 2 (a (k 511) z1)) (s v4 v5)
def Jr:=L (k 3) v7
def Js:=L (a v1 z1) v2
def B4:=E v2 (s (a (m 2 v3) v4) v1)
def qW:=L (a v6 v1) (a (a Nn v17) v0)
def cu:=E v7 (s (a Nk v17) v4)
def lY:=L z0 v17
def Dx:=E v17 z1
def iL:=L (a (s (m 5 (a (a MV v17) v6)) (m 18 v10)) NX) v9
def Dy:=L v17 z0
def fk:=L (a (m 3 (s v17 v0)) v6) NT
def B5:=L Nx v17
def lZ:=L (s Nt (m 20 (s MY v17))) (m 2 v9)
def Ju:=L z0 (s NM v17)
def w0:=L N0 (s MY v17)
def B6:=L (s Nt (m 20 N0)) (m 2 v9)
def o0:=L (s MY v17) z0
def hL:=L N0 z1
def o1:=L (s (s (a (m 5 (a (a MV v17) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def qX:=L (m (-8) (k 1024)) v15
def B7:=L Np v16
def eK:=T (a (a (a (a (a N7 (m 25043150 v9)) (m 168217142 v10)) (m 10000 v11)) (m 54315033 v12)) (m 24957319 v13)) z0
def Jw:=L (s v14 v15) (a (m 2 v4) (m 2 v0))
def Jx:=L v14 (a z1 (s v14 v15))
def Dz:=L v9 (k 5019)
def Jz:=L v14 (k 3)
def JA:=L (a (k 3) z1) v14
def JB:=E v14 z1
def JC:=L (a (k 5019) z1) v9
def bm:=T (a (a (a (a (a (a (a N7 (m 10 v6)) (m 25043150 v9)) (m 168217142 v10)) (m (-387552968) v11)) (m 10000 v12)) (m 54315033 v13)) (m 24957319 v14)) z0
def DA:=L v3 z0
def JD:=L (k 2) NW
def JE:=L Nx v3
def JF:=L v4 (k 819)
def JG:=L (a (k 819) z1) v4
def JH:=L Nu (m 4 (a No v6))
def JI:=L v8 (k 760)
def JJ:=L v7 (k 3351)
def B8:=L Nu NG
def DB:=L v2 (k 1108)
def hM:=E MW Nu
def w1:=L v10 (k 760)
def JK:=L v9 (k 3351)
def jF:=L (a (k 1108) z1) v3
def JL:=L Nv Nj
def JN:=L v5 (k 1366)
def DC:=L Nu NO
def JO:=L v1 (k 1109)
def JP:=E v4 (s (a (m 2 v7) v8) v1)
def JQ:=E v7 (k 1024)
def JR:=E (m 4 (a NK v4)) Nu
def JS:=L (a (s (m 5 (a (a (s (m 8 v0) (m 4 v4)) v8) v3)) (m 18 v6)) (m 10 v2)) v5
def JT:=L v6 (k 760)
def JU:=L v4 (k 1366)
def JV:=L v5 (k 3406)
def JX:=L (a (k 1109) z1) v0
def w2:=L (a (k 1109) z1) v3
def B9:=L Nx v1
def JY:=L (a (k 1366) z1) v4
def JZ:=L (a (k 3351) z1) v9
def M0:=L (a (k 1108) z1) v1
def M1:=L v5 (k 3355)
def DD:=L (a (k 760) z1) v1
def M2:=L NI (m 4 (k 190))
def qY:=L (m 4 (a (k 190) z1)) Ne
def DE:=L (a (k 3355) z1) v9
def M3:=L Ne (m 4 (k 189))
def M4:=L z1 v0
def M5:=L v1 (k 760)
def M6:=L (m 4 (a (k 189) z1)) NI
def M7:=L v0 z1
def M8:=L NI (m 4 (k 189))
def M9:=L (m 4 (a (k 189) z1)) Ne
def Ma:=E v2 (s (a (m 2 v3) v4) v0)
def Mb:=L z0 (s (a (s (m 2 v0) v2) v1) v4)
def Mc:=L Nv NK
def Md:=L v0 (k 682)
def Me:=E v3 (k 1024)
def Mf:=L v0 (k 1109)
def Mg:=L (a (k 682) z1) v1
def Mh:=L v2 (k 1109)
def bU:=T (a (a (a (a (a (a N9 (m 26199718 v9)) (m 39216022 v10)) (m 564 v11)) (m 56066134 v12)) (m 8522229 v13)) (m 44664720 v14)) z0
def iM:=L (s (a (a (s N1 (m 4 v10)) NX) (m 48 v0)) (k 28)) v9
def Mi:=L (a (s v2 (m 2 v1)) z1) v0
def Mj:=L v0 (s v2 (m 2 v1))
def Mk:=L z0 (a MX (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def Ml:=L z0 (a MX (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def DF:=L z0 (a MX (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def Mm:=L z0 (a (m 6 MX) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def DG:=L z0 (a (m 12 MX) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def bd:=T (a (a (a (a (a (a (a (a N9 (m 2219054258 v6)) (m 26199718 v9)) (m 39216022 v10)) (m (-568946921) v11)) (m 564 v12)) (m 56066134 v13)) (m 8522229 v14)) (m 44664720 v15)) z0
def Mn:=L v7 (k 1126)
def Mo:=L (a (k 1126) z1) v7
def Mp:=L (k 1024) v7
def Mq:=E NF NJ
def Mr:=L (m 2 (a (k 358) z1)) (s v4 v5)
def Ms:=L (k 3) v8
def Mt:=L v4 (k 718)
def Mu:=L (a (k 718) z1) v4
def dN:=L (s (a (a (s N2 (m 4 v10)) NX) (m 48 v0)) (k 28)) v9
def DH:=L Ne (m 4 (k 342))
def Mv:=L v9 (k 1346)
def Mw:=L (a (k 1346) z1) v9
def DI:=L Ne (m 4 (k 343))
def DJ:=L (a (k 682) z1) v2
def Mx:=L v10 (k 1376)
def My:=L (a (k 1376) z1) v10
def Mz:=L (m 4 (a (k 343) z1)) Ne
def MA:=L (m 4 (a (k 343) z1)) NI
def MB:=L (m 5 v6) (a (a (s (a (m 4 v9) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def MC:=L (s (a (a (s NN (m 4 v8)) (m 10 v4)) (m 48 v0)) (k 28)) v7
def MD:=L v7 (k 1328)
def ME:=L v8 (k 1364)
def DK:=L v9 (k 1328)
def MF:=L v10 (k 1364)
def MG:=L (a (k 1328) z1) v9
def MH:=L v10 (k 1371)
def MI:=L (a (k 1371) z1) v10
def MJ:=L v7 (a z1 (s v7 v8))
def MK:=L NV Nj
def ML:=L (s v7 v8) (m 2 z1)
def MM:=L (s v5 v6) v5
def MN:=L NV No
def MO:=L (m 2 (a z1 z1)) (s v5 v6)
def MP:=L v2 (k 684)
def DL:=L (a (k 684) z1) v4
def MQ:=L (k 3) v4
def MR:=L (a (k 853) z1) v0
def MS:=L v1 (k 684)
def MT:=L Nl (m 2 (k 342))
def MU:=L (m 2 (a (k 342) z1)) Nl
def bt:Int:=40000
def bA:Int:=120000
def bF:Int:=132530262
def bL:Int:=465932962
def bN:Int:=274107714
def bO:Int:=2864394479
def bP:Int:=309468894
def bQ:Int:=40591890
def bR:Int:=795241584
def bW:Int:=13530630
def bX:Int:=265080528
def bY:Int:=44176754
def bZ:Int:=50248898
def ca:Int:=91369238
def cc:Int:=103156298
def cd:Int:=123116228
def cf:Int:=1322350
def ci:Int:=1397798886
def ck:Int:=163837504
def cl:Int:=50193850
def cm:Int:=207921832
def cn:Int:=37501532
def co:Int:=60000000080
def cp:Int:=60000040000
def cv:Int:=25096925
def cw:Int:=50243038
def cy:Int:=1273986280
def cz:Int:=165248064
def cA:Int:=207531284
def cB:Int:=30434348
def cC:Int:=36581716
def cD:Int:=495744192
def cH:Int:=1005178866
def cI:Int:=109745148
def cJ:Int:=511132492
def cK:Int:=622593852
def cP:Int:=15000005000
def cQ:Int:=150581550
def cR:Int:=23286100
def cS:Int:=26199718
def cT:Int:=37130900
def cU:Int:=52997500
def cX:Int:=12150400
def cY:Int:=33147400
def cZ:Int:=43491500
def d0:Int:=51416600
def d1:Int:=89329440
def d3:Int:=112132268
def d4:Int:=1128
def d5:Int:=17044458
def d6:Int:=33745204
def d7:Int:=65282308
def da:Int:=167724468
def de:Int:=335059622
def df:Int:=36451200
def dg:Int:=99442200
def dj:Int:=1484934226
def dk:Int:=154249800
def dl:Int:=301458228
def dm:Int:=502488980
def dn:Int:=33017200
def dp:Int:=45000015000
def dq:Int:=600000
def dw:Int:=217260132
def dx:Int:=336396804
def dy:Int:=3967050
def dz:Int:=4429400
def dA:Int:=747733700
def dB:Int:=99829276
def dG:Int:=233100800
def dH:Int:=267988320
def dI:Int:=3384
def dJ:Int:=51133374
def dP:Int:=100172600
def dQ:Int:=1006163892
def dR:Int:=157198308
def dS:Int:=158992500
def dT:Int:=39216022
def dU:Int:=5517753012
def dV:Int:=69858300
def e1:=-872663255
def e2:Int:=111392700
def e3:Int:=2227401339
def e4:Int:=25079400
def e5:Int:=311296926
def e6:Int:=32641154
def e7:Int:=60000
def e8:Int:=91303044
def ed:Int:=1277953330
def ee:Int:=195846924
def ef:Int:=247872096
def eg:Int:=261997180
def eh:Int:=299487828
def ei:Int:=44664720
def ej:Int:=54872574
def ek:Int:=56066134
def el:Int:=651780396
def em:Int:=75238200
def en:Int:=75290775
def eo:Int:=75636000
def ep:Int:=778969695
def er:Int:=8522229
def eA:Int:=1507291140
def eB:Int:=184674342
def eC:Int:=25212000
def eD:Int:=369348684
def eE:Int:=56252298
def eF:Int:=58118720
def eG:Int:=871836416
def eL:=-528873929
def eM:Int:=130474500
def eN:Int:=179477077
def eO:Int:=2012327784
def eP:Int:=6894032106
def eQ:Int:=699302400
def eR:Int:=8276719338
def eS:Int:=8823724176
def f2:Int:=10000
def f3:Int:=100497796
def f4:Int:=13288200
def f5:Int:=14689114420
def f6:Int:=167529811
def f7:Int:=187507660
def f8:Int:=235296132
def f9:Int:=2937830760
def fa:Int:=300000000400
def fb:Int:=300000200000
def fc:Int:=311882748
def fd:Int:=4359182080
def fe:Int:=567073500
def ff:Int:=819187520
def fm:=-872939727
def fo:Int:=1039609160
def fp:Int:=11090194736
def fq:Int:=1222222473
def fr:Int:=1470620696
def fs:Int:=174356160
def ft:Int:=189024500
def fu:Int:=232966481
def fv:Int:=2444444946
def fw:Int:=245756256
def fx:Int:=2686931100
def fy:Int:=300517800
def fz:Int:=5996085904
def fA:Int:=672868568
def fB:Int:=83862234
def fC:Int:=90000000120
def fD:Int:=90000060000
def fE:Int:=9868008128
def fH:Int:=12606000
def fI:Int:=150729114
def fJ:Int:=2478720960
def fK:Int:=2851433603
def fL:Int:=50086300
def fM:Int:=503173404
def fN:Int:=548725740
def fO:Int:=670775928
def fP:Int:=709158800
def fQ:Int:=78599154
def fR:Int:=799844768
def fS:Int:=90821519
def g8:Int:=10061638920
def g9:Int:=1111528041
def ga:Int:=1150716849
def gb:Int:=1157179563
def gc:Int:=11695717268
def gd:Int:=14706206960
def gf:Int:=14914870584
def gg:Int:=1502589000
def gh:Int:=1531549636
def gi:Int:=19510996276
def gj:Int:=3112969260
def gk:Int:=33350125164
def gl:Int:=60836639
def gm:Int:=742467113
def gn:Int:=82848352560
def gy:=-452101296
def gz:Int:=104798872
def gA:Int:=13099859
def gB:Int:=133994160
def gC:Int:=150746694
def gD:Int:=168198402
def gE:Int:=1692
def gF:Int:=25566687
def gG:Int:=4406746140
def gH:Int:=502430380
def gI:Int:=50617806
def gN:=-786883588
def gO:Int:=100486076
def gP:Int:=10093028520
def gQ:Int:=103960916
def gR:Int:=132540264
def gS:Int:=137053857
def gT:Int:=1497439140
def gU:Int:=1499021476
def gV:Int:=154734447
def gW:Int:=1846743420
def gX:Int:=18750766
def gY:Int:=189662240
def gZ:Int:=19608011
def h0:Int:=2018605704
def h1:Int:=20295945
def h2:Int:=22088377
def h3:Int:=2582010236
def h4:Int:=2849889441
def h5:Int:=2948987178
def h6:Int:=30000000040
def h7:Int:=30000020000
def h8:Int:=3258901980
def h9:Int:=397620792
def ha:Int:=407407491
def hb:Int:=4157234700
def hc:Int:=4454802678
def hd:Int:=446647200
def he:Int:=45684619
def hf:Int:=502589433
def hg:Int:=51578149
def hh:Int:=535976640
def hi:Int:=560661340
def hj:Int:=5728788958
def hk:Int:=595827150
def hl:Int:=66265131
def hm:Int:=6765315
def hn:Int:=694878750
def ho:Int:=749510738
def hp:Int:=81918752
def hq:Int:=85222290
def hr:Int:=8554300809
def hs:Int:=872939727
def ht:Int:=949963147
def hu:Int:=97923462
def hQ:Int:=1006346808
def hR:Int:=10123128568
def hS:Int:=102266748
def hT:Int:=1072534468
def hU:Int:=1121600550
def hV:Int:=112504596
def hW:Int:=117648066
def hX:Int:=12038144928
def hY:Int:=127783123
def hZ:Int:=1307754624
def i0:Int:=1533397476
def i1:Int:=165554900
def i2:Int:=180000120000
def i3:Int:=182738476
def i4:Int:=20000
def i5:Int:=206312596
def i6:Int:=24957319
def i7:Int:=25043150
def i8:Int:=2673313280
def i9:Int:=27061260
def ia:Int:=2941241392
def ib:Int:=326411540
def ic:Int:=354579400
def ie:Int:=370174275
def ig:Int:=387046877
def ih:Int:=392160220
def ii:Int:=422298150
def ij:Int:=4411862088
def ik:Int:=4673818170
def il:Int:=4863342734
def im:Int:=491512512
def io:Int:=523994360
def ip:Int:=530161056
def iq:Int:=54315033
def ir:Int:=623765496
def it:Int:=672793608
def iu:Int:=700537651
def iv:Int:=8109961728
def iw:Int:=8278687748
def ix:Int:=8284835256
def iy:Int:=88353508
def iz:Int:=886989824
def iA:Int:=9012868970
def iB:Int:=931865924
def iN:Int:=101235612
def iO:Int:=110441885
def iP:Int:=11399557764
def iQ:Int:=11405734412
def iR:Int:=11457313916
def iS:Int:=1164832405
def iT:Int:=125484625
def iU:Int:=1322267734
def iV:Int:=1468911442
def iW:Int:=16569670512
def iX:Int:=1756784750
def iY:Int:=1791236892
def iZ:Int:=180000000240
def j0:Int:=2016453393
def j1:Int:=228423095
def j2:Int:=2418271604
def j3:Int:=24315785592
def j4:Int:=2499598282
def j5:Int:=250969250
def j6:Int:=25121519
def j7:Int:=257890745
def j8:Int:=2633421841
def j9:Int:=270109280
def ja:Int:=335387964
def jb:Int:=33826575
def jc:Int:=3517422860
def jd:Int:=391693848
def je:Int:=4673800170
def jf:Int:=472704252
def jg:Int:=576109564
def jh:Int:=6080682090
def ji:Int:=662701320
def jj:Int:=6833589840
def jk:Int:=7254814812
def jl:Int:=752907750
def jm:Int:=753705390
def jn:Int:=772047780
def jo:Int:=837649055
def jp:Int:=931519872
def jI:Int:=100387700
def jJ:Int:=1149005351
def jK:Int:=12022551820
def jL:Int:=1205582700
def jM:Int:=12539700
def jN:Int:=130564616
def jO:Int:=1370538570
def jP:Int:=1402063750
def jQ:Int:=1500000002000
def jR:Int:=1500001000000
def jS:Int:=1547344470
def jT:Int:=178658880
def jU:Int:=1825441138
def jV:Int:=1973634082
def jW:Int:=19835250
def jX:Int:=200000
def jY:Int:=2019759268
def jZ:Int:=202959450
def l0:Int:=2204109489
def l1:Int:=224264536
def l2:Int:=23182922
def l3:Int:=2336909085
def l4:Int:=246145700
def l5:Int:=2596565650
def l6:Int:=26986615530
def l7:Int:=281532100
def l8:Int:=2864174479
def l9:Int:=334326580
def la:Int:=335448936
def lb:Int:=3399520254
def lc:Int:=34088916
def ld:Int:=341679492
def lf:Int:=3976207920
def lg:Int:=4095937600
def lh:Int:=420619125
def li:Int:=431097975
def lj:Int:=435918208
def lk:Int:=4880847872
def ll:Int:=5198045800
def lm:Int:=564860600
def ln:Int:=568429678
def lo:Int:=5698987130
def lp:Int:=636993140
def lq:Int:=662651310
def lr:Int:=6973132400
def ls:Int:=6988994430
def lu:Int:=71478066
def lv:Int:=735310348
def lw:Int:=753617486
def lx:Int:=82766295180
def ly:Int:=8285802246
def lz:Int:=843630100
def lA:Int:=861879471
def lB:Int:=91920428080
def lC:Int:=937538300
def lD:Int:=976658200
def o2:=-214563575
def o3:=-225364525
def o4:=-226050648
def o5:=-2781258419
def o6:=-3044049997
def o7:=-843625827
def o8:Int:=1031562980
def o9:Int:=1037830406
def oa:Int:=1053865634
def ob:Int:=1110259598
def oc:Int:=11115280410
def od:Int:=111795988
def oe:Int:=1132373400
def og:Int:=11456697916
def oh:Int:=11457577916
def oi:Int:=11571795630
def oj:Int:=12091358020
def ol:Int:=121775670
def om:Int:=1298282825
def oo:Int:=130998590
def op:Int:=13200505182
def oq:Int:=135306300
def os:Int:=1545305100
def ot:Int:=15805839018
def ou:Int:=163205770
def ov:Int:=16553259036
def ow:Int:=167693982
def ox:Int:=168217142
def oy:Int:=1699760127
def oz:Int:=1790242466
def oA:Int:=1817960398
def oB:Int:=1853199206
def oC:Int:=19523391488
def oD:Int:=196080110
def oE:Int:=2016711812
def oF:Int:=215542487
def oG:Int:=220375721
def oH:Int:=223323600
def oI:Int:=22795948520
def oJ:Int:=2336900085
def oK:Int:=2399534304
def oL:Int:=24772300812
def oM:Int:=248413747
def oN:Int:=2507719992
def oO:Int:=25781247852
def oP:Int:=2644700
def oQ:Int:=2650805280
def oR:Int:=2669916547
def oS:Int:=2937822884
def oT:Int:=2969868452
def oU:Int:=30779057
def oV:Int:=32791425
def oW:Int:=329235444
def oX:Int:=3350596220
def oY:Int:=336434284
def oZ:Int:=34217203236
def q0:Int:=360000
def q1:Int:=3701742750
def q2:Int:=37619100
def q3:Int:=3870468770
def q4:Int:=3894833475
def q5:Int:=41312016
def q6:Int:=4202474858
def q7:Int:=42611145
def q8:Int:=4408218978
def q9:Int:=441767540
def qa:Int:=45651522
def qb:Int:=457038800
def qc:Int:=4590958216
def qd:Int:=4659329620
def qe:Int:=478997750
def qf:Int:=4973562268
def qg:Int:=501938500
def qh:Int:=5041097198
def qi:Int:=5107445476
def qj:Int:=51882821
def qk:Int:=536267234
def ql:Int:=5558093580
def qm:Int:=5571317080
def qn:Int:=570312348
def qo:Int:=6000639482
def qp:Int:=61558114
def qq:Int:=6203670180
def qr:Int:=6663956848
def qs:Int:=670119244
def qt:Int:=7608587
def qu:Int:=7756915239
def qv:Int:=7789666950
def qw:Int:=80823950
def qx:Int:=821899050
def qy:Int:=8461571008
def qz:Int:=862021828
def qA:Int:=895767032
def qB:Int:=902961292
def qC:Int:=9145429
def r4:=-1028288481
def r5:=-1111528041
def r6:=-11399557764
def r7:=-196720897
def r8:=-21459191045
def r9:=-451767076
def ra:=-7817194325
def rb:Int:=1022264984
def rc:Int:=103765642
def rd:Int:=1037656420
def re:Int:=1108046052
def rf:Int:=11901150
def rg:Int:=11981505680
def rh:Int:=1220070628
def ri:Int:=13513465680
def rj:Int:=1369831750
def rk:Int:=14529680
def rl:Int:=1471143904
def rm:Int:=1487232576
def rn:Int:=15000000020
def ro:Int:=15000010000
def rp:Int:=1507466940
def rq:Int:=18290858
def rr:Int:=182908580
def rs:Int:=1867781556
def rt:Int:=2101612953
def ru:Int:=210261800
def rv:Int:=217959104
def rw:Int:=21811760728
def rx:Int:=2325179500
def ry:Int:=2385724752
def rz:Int:=25124449
def rA:Int:=251586702
def rB:Int:=2555662460
def rC:Int:=262331400
def rD:Int:=27589064460
def rE:Int:=280330670
def rF:Int:=284214839
def rG:Int:=2894250814
def rH:Int:=2904570948
def rI:Int:=3010692560
def rJ:Int:=3087738840
def rK:Int:=312038145328
def rL:Int:=31642666284
def rM:Int:=3393771800
def rN:Int:=3553669132
def rO:Int:=36172152072
def rP:Int:=3706398412
def rQ:Int:=3799852588
def rR:Int:=38018895492
def rS:Int:=392995770
def rT:Int:=397590786
def rU:Int:=40959376
def rV:Int:=4193396658
def rW:Int:=4203225906
def rX:Int:=4284839528
def rY:Int:=451480646
def rZ:Int:=452101296
def t0:Int:=4766674506
def t1:Int:=496827494
def t2:Int:=509950670
def t3:Int:=51980458
def t4:Int:=528873929
def t5:Int:=5339833094
def t6:Int:=5596592516
def t7:Int:=5809141896
def t8:Int:=615581140
def t9:Int:=627281300
def ta:Int:=6600252591
def tb:Int:=7044146204
def tc:Int:=734457690
def td:Int:=735571952
def te:Int:=7666987380
def tf:Int:=7736337256
def tg:Int:=8007043820
def th:Int:=8105261864
def ti:Int:=822323142
def tj:Int:=82624032
def tk:Int:=826240320
def tl:Int:=8436301
def tm:Int:=8593183437
def tn:Int:=872663255
def tp:Int:=880029844
def tq:Int:=913692380
def tr:Int:=928406682
def ts:Int:=9375383
def tt:Int:=950520580
def tu:Int:=960917028
def tv:Int:=973317700
def w3:=-1069998900
def w4:=-11405734412
def w5:=-200042710
def w6:=-2608812401
def w7:=-31027660956
def w8:=-393441794
def w9:=-43491500
def wa:=-560825500
def wb:=-574797300
def wc:=-5996085904
def wd:Int:=101781072
def wf:Int:=102609500
def wg:Int:=1028924160
def wh:Int:=10342553652
def wi:Int:=1039079380
def wj:Int:=1052822956
def wk:Int:=106941575
def wl:Int:=1078698380
def wm:Int:=108630066
def wn:Int:=1095768898
def wo:Int:=1121863894
def wp:Int:=11488622760
def wq:Int:=116259236
def wr:Int:=117763074628
def ws:Int:=1183600800
def wt:Int:=1209135802
def wu:Int:=121040800
def wv:Int:=1237476600
def ww:Int:=1256250530
def wx:Int:=12649555644
def wy:Int:=12692356512
def wz:Int:=130831480
def wA:Int:=132079450
def wB:Int:=132351677345
def wC:Int:=1349769920
def wD:Int:=13552339500
def wE:Int:=1361859280
def wF:Int:=13641700381
def wG:Int:=137196920
def wH:Int:=13792875488
def wI:Int:=1380316835
def wJ:Int:=1385744900
def wK:Int:=1391812260
def wL:Int:=1397279808
def wM:Int:=14221538724
def wN:Int:=14314348512
def wO:Int:=1445590406
def wP:Int:=1468915380
def wQ:Int:=1474537536
def wR:Int:=148333300
def wS:Int:=1490819100
def wT:Int:=15054182714
def wU:Int:=15110351358
def wV:Int:=15179876472
def wW:Int:=15256996708
def wX:Int:=1550211872
def wY:Int:=156864088
def wZ:Int:=1577149476
def x0:Int:=1581087524
def x1:Int:=1586621787
def x2:Int:=1604630072
def x3:Int:=1608801702
def x4:Int:=161864486
def x5:Int:=16362695468
def x6:Int:=16465556292
def x7:Int:=16500536772
def x8:Int:=1665989212
def x9:Int:=1667570108
def xa:Int:=168295200
def xb:Int:=1707179256
def xc:Int:=1710838354
def xd:Int:=1711942200
def xe:Int:=171860313
def xf:Int:=1755881069
def xg:Int:=177363515
def xh:Int:=1808960328
def xi:Int:=1827467400
def xj:Int:=1871296488
def xk:Int:=1876312480
def xl:Int:=1885007804
def xm:Int:=1891850584
def xn:Int:=18936302936
def xo:Int:=190586981
def xp:Int:=1932852800
def xq:Int:=1936380632
def xr:Int:=19510855656
def xs:Int:=196481886
def xt:Int:=197703100
def xu:Int:=197941692
def xv:Int:=199658552
def xw:Int:=20080436816
def xx:Int:=2041329376
def xy:Int:=204918800
def xz:Int:=2075660812
def xA:Int:=21015643440
def xB:Int:=211539275200
def xC:Int:=211985274
def xD:Int:=2127476400
def xE:Int:=216286022
def xF:Int:=2200084197
def xG:Int:=22274013390
def xH:Int:=223135851
def xI:Int:=2296975984
def xJ:Int:=230017834180
def xK:Int:=230043976
def xL:Int:=2339529537
def xM:Int:=2351872932
def xN:Int:=2385544716
def xO:Int:=2402394658
def xP:Int:=24928243248
def xQ:Int:=251013250
def xR:Int:=25160379948
def xS:Int:=2553722738
def xT:Int:=2554559932
def xU:Int:=255566246
def xV:Int:=25664988616
def xW:Int:=2617989765
def xX:Int:=2648152996
def xY:Int:=265060524
def xZ:Int:=269019025
def y0:Int:=2723755528
def y1:Int:=2729918878
def y2:Int:=273909132
def y3:Int:=2752991160
def y4:Int:=2779801780
def y5:Int:=2797842408
def y6:Int:=2837444786
def y7:Int:=3011446524
def y8:Int:=301493388
def y9:Int:=3032397496
def ya:Int:=303706836
def yb:Int:=3059704020
def yc:Int:=3099236578
def yd:Int:=3101835090
def ye:Int:=313047469
def yf:Int:=313464999
def yg:Int:=3151351299
def yh:Int:=3215761603
def yi:Int:=3226225440
def yj:Int:=325324100
def yk:Int:=3300472548
def yl:Int:=330795876
def ym:Int:=337513788
def yn:Int:=348546516
def yo:Int:=349821700
def yp:Int:=3517012660
def yq:Int:=3627407406
def yr:Int:=3635920796
def ys:Int:=36798486570
def yt:Int:=369347436
def yu:Int:=3762797506
def yv:Int:=376423915
def yw:Int:=376439835
def yx:Int:=387552968
def yy:Int:=38802143832
def yz:Int:=39559284920
def yA:Int:=3973657452
def yB:Int:=399136687
def yC:Int:=4032906786
def yD:Int:=4041414906
def yE:Int:=404333154
def yF:Int:=4093588584
def yG:Int:=412492200
def yH:Int:=4126110321
def yI:Int:=414819604
def yJ:Int:=4218221310
def yK:Int:=4249636812
def yL:Int:=4289245141
def yM:Int:=429160470
def yN:Int:=429171883
def yO:Int:=431084974
def yP:Int:=4344748834
def yQ:Int:=434520264
def yR:Int:=440751442
def yS:Int:=4413431712
def yT:Int:=446983393
def yU:Int:=4521873420
def yV:Int:=465759936
def yW:Int:=468561956
def yX:Int:=470592264
def yY:Int:=4862510528
def yZ:Int:=4933938852
def z2:Int:=4977534452
def z3:Int:=4989060226
def z4:Int:=500863000
def z5:Int:=5009732916
def z6:Int:=5025894330
def z7:Int:=50574455668
def z8:Int:=512423137
def z9:Int:=5163936100
def za:Int:=5272623674
def zb:Int:=5362672340
def zc:Int:=540000000720
def zd:Int:=540000360000
def ze:Int:=541019190
def zf:Int:=541040540
def zg:Int:=5448399580
def zh:Int:=545822000
def zi:Int:=55052425308
def zj:Int:=5570440092
def zk:Int:=56557402400
def zl:Int:=56924746184
def zm:Int:=572288716
def zn:Int:=576265560
def zo:Int:=5821702088
def zp:Int:=5844554962
def zq:Int:=597078964
def zr:Int:=5992979346
def zs:Int:=604567901
def zt:Int:=612929664
def zu:Int:=6133952064
def zv:Int:=6206218424
def zw:Int:=6256528924
def zx:Int:=6272126774
def zy:Int:=638976665
def zz:Int:=641649450
def zA:Int:=643690725
def zB:Int:=646516371
def zC:Int:=655024948
def zD:Int:=6629114138
def zE:Int:=676651100
def zF:Int:=68718166950
def zG:Int:=6887597634
def zH:Int:=7064503910
def zI:Int:=7068417886
def zJ:Int:=7152904780
def zK:Int:=7243956932
def zL:Int:=730654020
def zM:Int:=7374050160
def zN:Int:=742445113
def zO:Int:=74303505792
def zP:Int:=748642180
def zQ:Int:=7746030708
def zR:Int:=7749181521
def zS:Int:=8025750148
def zT:Int:=808722468
def zU:Int:=8179508972
def zV:Int:=8203716792
def zW:Int:=82589734800
def zX:Int:=8441945090
def zY:Int:=8512056840
def zZ:Int:=8528311028
def A0:Int:=858001600
def A1:Int:=8601203520
def A2:Int:=871780800
def A3:Int:=8779446970
def A4:Int:=879973684
def A5:Int:=8847071594
def A6:Int:=891731618
def A7:Int:=895643700
def A8:Int:=910827868
def A9:Int:=9263216520
def Aa:Int:=927874840
def Ab:Int:=951484982
def Ac:Int:=9543808084
def Ad:Int:=973252700
def Ae:Int:=974642752
def Af:Int:=9761440594
def Ag:Int:=982995726
def Ah:Int:=986817041
def Bb:=-1057747858
def Bc:=-195846924
def Bd:=-20565769620
def Be:=-2339529537
def Bf:=-2780093809
def Bg:=-30742938106
def Bh:=-326411540
def Bi:=-356666300
def Bj:=-400085420
def Bk:=-4744869899
def Bl:=-495488976
def Bm:=-5743998097
def Bn:=-685525654
def Bo:=-830280900
def Bp:=-8585086163
def Bq:=-8627874467
def Br:Int:=104137272027
def Bs:Int:=119745523244
def Bt:Int:=129301430360
def Bu:Int:=136518362144
def Bv:Int:=145228547400
def Bw:Int:=145887352900
def Bx:Int:=155091754500
def By:Int:=1620000002160
def Bz:Int:=1620001080000
def BA:Int:=191204943728
def BB:Int:=210911065500
def BC:Int:=212801421000
def BD:Int:=272259615030
def BE:Int:=280685044290
def BF:Int:=291012794430
def BG:Int:=305384709810
def BH:Int:=405000135000
@[reducible] def c0:List FQ.C:=[p [e9,tw] [1,1],p [I6,I7] [1,1],p [tw,e9] [1,1]]
@[reducible] def c1:List FQ.C:=[p [Am,tw,An] [1,1,1],p [AI,AJ,Ia] [4,1,1],p [AI,AJ,Ib] [4,1,1],p [AI,AJ,Ic] [4,1,1],p [D3,Im,An] [1,1,1],p [e9,Is,It] [2,1,1],p [D3,tw,An] [1,1,1],p [b3,tW,J1] [1,1,-1],p [b3,tW,J2] [1,1,-1],p [b3,tW,J3] [1,1,1],p [Am,J6,J7] [1,1,1],p [Am,Jn,Jo] [1,1,1],p [e9,DD,M2] [2,1,1],p [M4,M5,M6] [2,1,1],p [M7,DD,M8] [2,1,1],p [d,MA,hA] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [I5,I8] [1,1],p [tH,BU] [1,1],p [BU,tH] [1,1]]
@[reducible] def c3:List FQ.C:=[p [Mi,Mj] [1,1]]
@[reducible] def c4:List FQ.C:=[p [IY,b3,IZ,tW,J0] [2,1,1,2,1]]
@[reducible] def c5:List FQ.C:=[p [IP,IQ,IR,IS,IT] [1,-4,4,4,4],p [tX,tH,J4,J5,Dm,Dn] [12,1,6,10,-6,2],p [tX,Js,B4,tH,Dm,Dn] [2,5,-1,1,-1,2],p [br,tX,Ma,Mb,Mc,Md] [2,2,-1,1,1,4],p [B4,Me,I9,Mf,qH,Mg] [4,8,1,4,4,8],p [tX,B4,Id,MQ,MR,MS] [8,-4,1,4,4,8]]
@[reducible] def c6:List FQ.C:=[p [gr,b,fj,B,jr,hx,DO] [5,3,3,3,4,1,6],p [gr,d,tx,DQ,jE,BO] [2,1,1,1,-3,1],p [gr,B,hx,DR,DS,hA,DT] [7,6,2,-8,3,3,12],p [Ie,jr,If,Ig,Ih,BO,Ii] [10,12,-6,1,10,-6,2],p [gr,b,fj,jr,hx,AT,jz] [5,3,3,4,1,3,6],p [gr,b,fj,B,hx,Da,Ir] [5,3,3,3,1,-4,6],p [gr,b,fj,hx,Da,AT,Dh] [5,3,3,1,-4,3,6],p [b,IH,II,IJ,IK] [4,4,4,1,4],p [d,lW,J8,J9,Ja,jE,Dp] [4,4,1,4,12,-4,4],p [d,lW,Je,jE,Dp,Jf,Jg] [1,1,-1,-1,1,1,3],p [b,B,jr,qN,hx,D5,AC] [3,3,4,3,1,2,8],p [b,fj,B,jr,qN,hx,AC] [3,2,3,4,1,1,6],p [gr,b,fj,jr,hx,jz,AT] [5,3,3,4,1,6,3]]
@[reducible] def c7:List FQ.C:=[p [b,fj,I,AB,jt,gJ,I2,AC] [3,3,5,6,1,-1,1,9],p [gr,fj,AB,gJ,tx,jz,jE,AM] [3,1,2,-1,1,3,-5,-1],p [b,qN,jt,gJ,qO,D5,Ip,BP] [3,3,1,8,12,2,5,8],p [qP,jt,gJ,qO,tO,D9,e9] [4,4,12,8,-3,12,12],p [b,qN,jt,gJ,g,IA] [3,3,1,2,1,2],p [gr,fj,gJ,tx,IF,jE,AM,Dh] [3,1,-1,1,-2,-5,-1,3],p [l,b0,b,lL,Dw,Jp,BY,Jq] [14,4,2,2,2,6,1,2],p [gr,fj,AB,gJ,tx,jE,AM,jz] [3,1,2,-1,1,-5,-1,3],p [qP,jt,gJ,qO,DC,e9,JO] [4,4,12,8,3,12,12],p [gr,b,fj,jt,gJ,qO,JY,jz] [2,3,3,1,3,2,3,3],p [jt,gJ,qO,tO,jz,DJ,D9,e9] [4,12,8,-3,4,4,12,12],p [b,MM,jr,qN,hx,MN,MO,MP] [3,3,4,3,1,2,3,8]]
@[reducible] def c8:List FQ.C:=[p [B,l,b0,b,lL,Av,Ax,DU,Ay] [1,51,43,2,2,1,4,-1,1],p [br,fj,Jl,Jt,Jv,Jy,jE,JM,JW] [5,42,-25,1,60,2,-42,80,140],p [l,b0,jq,b,lG,qF,Ar,lH,DM] [14,6,1,2,2,2,5,-1,1],p [l,b0,jq,b,lG,qF,Ar,lH,DN] [14,6,1,2,2,2,5,-1,1],p [BM,lM,lN,hz,Au,BN,hA,Aw] [14,4,12,8,-3,6,6,12],p [l,b0,jq,b,lG,qF,lH,I0,I1] [14,6,6,2,2,12,-6,1,10],p [B,l,b0,b,lL,Av,Ax,BY,Ay] [1,51,43,2,2,1,4,-1,1],p [B,l,b0,b,lL,Av,Ax,Ij,Ay] [1,51,43,2,2,1,4,1,1],p [b,fj,lW,lM,lN,hz,Au,In] [12,8,4,4,12,8,-3,12],p [qP,jq,AU,AV,AW,hz,tO,D8,e9] [49,1,9,8,20,96,-18,9,379],p [l,b,lG,lH,IB,IC,ID,IE,e9] [32,8,8,-4,-8,-1,4,20,24],p [l,b0,jq,b,lG,qF,lH,Dv,Jm] [14,6,6,2,2,12,-6,1,10],p [l,b0,b,lG,qF,Ar,lH,Dv,Jr] [14,6,2,2,2,5,-1,1,1],p [b,fj,lW,lM,lN,hz,B8,DB] [12,8,4,4,12,8,3,12],p [b,lW,lM,lN,hz,B8,JL,JN,DB] [12,12,4,12,8,5,8,8,20],p [qP,AU,AV,AW,hz,DC,M0,M1,e9] [20,4,4,8,40,7,4,4,164],p [BM,lM,lN,hz,B8,BN,hA,Mh] [14,4,12,8,3,6,6,12],p [AU,AV,AW,hz,tO,jz,DJ,D8,e9] [5,5,11,54,-10,27,28,5,210]]
@[reducible] def c9:List FQ.C:=[p [l,b,lL,De,Iu,Iv,Iw,Ix,Iy,Iz] [5,2,2,13,26,1,9,13,3,19],p [qP,l,JP,JQ,JR,JS,JT,JU,JV,JX] [20,40,20,40,5,4,72,40,4,180],p [l,b,lL,Mp,Dw,De,Mq,Mr,Ms,Mt] [14,2,2,12,6,-6,1,6,6,16],p [b,MJ,lW,lM,lN,hz,Au,MK,Aw,ML] [3,1,3,1,4,4,-1,2,4,1]]
@[reducible] def c10:List FQ.C:=[p [b,AN,AO,AP,AQ,BZ,D0,Ik,qH,D1,Il,D2] [315,315,105,480,540,-80,8,144,208,170,8,125],p [b,br,AN,AO,AP,AQ,JH,D0,D1,JI,JJ,D2] [315,80,315,105,480,540,80,8,170,144,8,125],p [b,br,AN,AO,AP,MB,AQ,BZ,MC,MD,ME,Aw] [292,80,292,92,316,80,584,-139,8,8,32,236]]
@[reducible] def c11:List FQ.C:=[p [eT,c,d,b,o,h,f,B,bp,V,N,go,w,e,M] [1,cZ,528747950,33047200,30000,eC,ft,162039550,547179250,162009550,676561100,-397158100,cU,cT,cR],p [eT,c,d2,bS,g,d,b,f,B,b7,V,y,b6,r0,r1] [1,cZ,cU,cT,417647400,2011522000,dn,ft,fP,258943700,fP,69858250,cR,eC,zE],p [eT,c,d2,bS,g,d,b,h,i,cs,b7,fl,dF,dZ,g7] [1,cZ,cU,cT,399571200,1352947100,dn,eC,ft,331109800,986178700,345541300,fP,177289650,cR],p [fg,c,d,l,b3,h,f,bH,cs,V,N,go,w,e,M] [1,cP,1145444700,340723200,dz,e4,dG,373896850,e7,373836850,630725400,-356606300,d0,cX,cY],p [fg,c,d2,bS,g,d,b3,f,B,b7,V,y,b6,r0,r1] [1,cP,d0,cX,457791500,1949164000,dz,dG,dA,172933900,dA,68529775,cY,e4,630785400],p [fg,c,d2,bS,I,l,b3,cj,i,du,b7,V,N,bv,cN] [1,cP,d0,cX,651972300,1740549200,dz,290828700,32465600,8359800,651912300,l4,oe,-172764575,cY],p [fg,c,d2,bS,I,l,b3,cj,i,du,b7,V,N,bK,cO] [1,cP,d0,cX,651972300,1740549200,dz,290828700,32465600,8359800,651912300,l4,oe,172764575,cY],p [fg,c,d2,bS,g,d,b3,h,i,cs,b7,fl,dF,dZ,g7] [1,cP,d0,cX,408564400,1367605700,dz,e4,dG,l7,969894700,349253300,dA,156021000,cY],p [eK,c,d,l,tD,b3,w,h,f,B,V,N,go,e,M] [5,638915615,5008809025,5435009840,7021,72648400,50000,125215750,841085710,3022853547,3022846526,3859631424,-1713786051,271575165,124786595],p [eK,c,bS,g,d,b3,w,h,i,cs,b7,fl,dF,dZ,g7] [1,hY,iq,718108564,1055580930,rk,f2,i7,ox,268133617,658387026,503801093,zs,183562989,i6]]
@[reducible] def c12:List FQ.C:=[p [eT,c,d2,bS,l,br,b,jv,tG,b7,V,N,dd,y,b6,qK] [9,391423500,476977500,334178100,7562782050,2151383350,297154800,132395750,604957000,1680407450,1811217850,8375166800,4974177100,-2103654725,209574900,94512250],p [eT,c,d2,bS,l,b,B,b7,V,N,qL,dd,y,b6,lV,qK] [27,1174270500,1430932500,1002534300,17166394150,891464400,8368175100,8218720350,12340047600,14776816850,3403620000,21641472850,-6840547175,628724700,132395750,283536750],p [eT,c,d2,bS,g,d,b,dY,f,B,b7,V,y,b6,lV,AR] [1,cZ,cU,cT,123507400,679358900,dn,1054831100,ft,xy,763183700,qb,-478567300,cR,8404000,1180891100],p [eT,c,d2,bS,I,d,l,br,b,dY,i,N,y,b6,A,AY] [1,cZ,cU,cT,110291200,xa,936640900,xy,dn,126060000,ic,1433011100,o3,cR,i1,fH],p [eT,c,d2,bS,g,d,l,b,dY,f,B,V,N,y,b6,AZ] [1,cZ,cU,cT,189030000,420415200,590118500,dn,378180000,ft,fP,fP,424531100,o3,cR,fH],p [eT,c,d2,bS,l,f0,b,bH,i,bp,N,y,b6,A,B0,B1] [1,cZ,cU,cT,432640900,bA,dn,99593600,270491800,168175200,1054951100,o3,cR,81467300,189030000,fH],p [eT,c,d2,bS,b,dY,bH,i,b7,y,b6,A,gw,iI,iJ,x] [107,4653590500,5670732500,3973006300,3532840400,194333552000,27296603600,37939995800,108832788700,-53254402250,2491612700,17714374300,2429169400,73348496300,2160654800,70634170400],p [eT,c,d2,bS,g,d,b,dY,f,B,b7,V,y,b6,gw,qZ] [1,cZ,cU,cT,102497400,977830000,dn,1008480000,ft,xy,763183700,qb,-245291750,cR,fH,79708900],p [eT,c,d2,bS,g,d,b,f,B,b7,V,y,b6,lV,gw,r2] [9,391423500,476977500,334178100,1090556600,15859830000,297154800,1701220500,1844269200,6868653300,4113349200,649734250,209574900,67232000,fH,9367419900],p [eT,c,d2,bS,g,d,b,dY,f,B,b7,V,N,y,b6,Ba] [1,cZ,cU,cT,274908500,586656700,dn,882420000,ft,xy,418361500,qb,172411100,o3,cR,fH],p [eT,c,d2,bS,l,b,jv,cj,du,b7,V,N,qL,dd,bv,cN] [6,260949000,317985000,222785400,2433264200,198103200,9503625,2020870200,47256125,4113159550,1400578050,2791258175,9503625,4199052175,-1087395650,139716600],p [eT,c,d2,bS,I,l,b0,b,jv,cj,du,V,N,qL,bK,cO] [6,260949000,317985000,222785400,85892625,10831368550,4113159550,198103200,9503625,2020870200,47256125,1400578050,6990310350,9503625,1087395650,139716600],p [bI,j,z,g,d,b0,b,o,h,f,U,b8,r,y,bi,cG] [3,dS,e2,hb,621357200,xt,775702700,zE,eo,fe,xD,eM,4139871700,40411975,dV,2804127500],p [bI,j,z,g,d,b0,b,o,h,i,U,b8,dv,d9,hN,hO] [3,dS,e2,2821490500,4559631700,1331850100,775702700,zE,eo,fe,993329400,eM,1468383300,1335744200,169162925,dV],p [bI,c,d,b,h,bH,i,cs,bp,bu,q,lF,gp,cb,x,es] [1,cZ,1421468500,dn,eC,1054700100,ft,65000,331044800,-397153100,532952600,cU,cT,cR,1677261300,676586100],p [bI,c,g,l,b,o,h,f,bb,q,lF,gp,cb,qD,J,e9] [1,cZ,wJ,1094358500,231626250,198609050,eC,ft,494295900,532952600,cU,cT,cR,jP,fP,326136550],p [bI,c,g,b,o,h,f,bH,bb,q,lF,gp,cb,x,J,ea] [3,eM,1353107200,hn,hk,eo,fe,2804127500,qw,1598857800,dS,e2,dV,rx,xD,3227781600],p [bI,c,g,d,b,h,cs,dW,bu,q,lF,gp,cb,x,gq,et] [1,cZ,wJ,366768400,dn,eC,zE,fP,279433000,532952600,cU,cT,cR,1677261300,1385809900,ft],p [bI,c,g,d,b,o,h,f,bb,q,lF,gp,cb,bw,J,qE] [3,eM,1353107200,3227781600,hn,hk,eo,fe,qw,1598857800,dS,e2,dV,rx,xD,2804127500],p [fg,c,d2,bS,I,l,br,b3,jv,tG,b7,V,N,y,b6,qK] [9,135000045000,462749400,109353600,5388104950,18502863500,2217763150,39864600,109164200,691916200,1378082300,1744175350,13980063000,-2186331575,298326600,116550400],p [fg,c,d2,bS,d,b3,dY,i,U,du,b7,V,y,b6,A,AR] [1,cP,d0,cX,480401100,dz,oe,155981700,43796500,8359800,1132313400,l4,-455857925,cY,123516100,oe],p [fg,c,d2,bS,I,d,l,br,b3,dY,i,N,y,b6,A,AY] [1,cP,d0,cX,67406800,242586300,847139500,l4,dz,125397000,373866850,1383167400,o2,cY,140766050,jM],p [fg,c,d2,bS,g,d,l,b3,dY,f,B,V,N,y,b6,AZ] [1,cP,d0,cX,188035500,493380300,587048900,dz,376191000,dG,dA,dA,379991400,o2,cY,jM],p [fg,c,d2,bS,l,f0,b3,bH,i,bp,N,y,b6,A,B0,B1] [1,cP,d0,cX,345791500,bA,dz,66197900,252633700,242466300,1007096400,o2,cY,19532900,188035500,jM],p [fg,c,d2,bS,d,b3,dY,f,B,b7,V,y,b6,gw,iI,iJ] [1,cP,d0,cX,447607880,dz,1464932800,dG,15267300,905400300,381500500,-389261725,cY,18311660,467914200,11543920],p [fg,c,d2,bS,g,d,b3,dY,f,B,b7,V,y,b6,gw,qZ] [1,cP,d0,cX,144299000,920908600,dz,1003176000,dG,l4,674521900,496939700,-244962725,cY,jM,121596600],p [fg,c,d2,bS,g,d,b3,f,B,b7,V,y,b6,gw,lV,r2] [3,dp,dk,df,488629000,5103469800,f4,eQ,738437100,2023565700,wS,212555825,dg,4179900,22292800,2979130200],p [fg,c,d2,bS,g,d,b3,dY,f,B,b7,V,N,y,b6,Ba] [1,cP,d0,cX,273496400,658713400,dz,877779000,dG,l4,416127100,496939700,129197400,o2,cY,jM],p [bG,j,z,d,jG,b3,i,U,cs,b8,r,D,BQ,dO,fV,DY] [1,d0,cX,489877100,875865200,dz,32465600,526611900,256508200,cP,14459566200,1141789400,8359800,cY,l4,10886575],p [bG,j,z,I,d,b,o,h,i,U,b8,r,D,y,bi,cG] [1,d0,cX,yo,737700600,205832400,ru,e4,dG,l7,cP,16375557200,zh,15964325,cY,957995500],p [bG,j,z,d,b,h,i,U,b8,r,D,tC,dv,e0,hN,hO] [1,d0,cX,2381567900,93815700,e4,dG,l7,cP,15305545000,993888800,98245100,845978800,237805000,139486225,cY],p [bG,c,I,d,tD,b3,h,i,cs,dW,bb,eu,q,lF,gp,cb] [9,135000045000,8060793300,9295790700,675657750,39864600,225714600,2097907200,507365700,1013211600,371918800,6763968250,4863949200,462749400,109353600,298326600]]
@[reducible] def c13:List FQ.C:=[p [bG,c,j,z,l,b,o,h,f,D,q,dC,bf,tE,J,BS] [3,dp,dk,df,8386940000,2663015000,2676303200,em,eQ,fx,1621316400,-463486475,dg,4919504300,2243201100,6136553400],p [bG,c,j,z,I,d,b3,h,f,q,dC,bf,tE,J,BT,x] [1,cP,d0,cX,A7,1776230100,dz,e4,dG,540438800,68529775,cY,dA,dA,630785400,1668401300],p [bG,c,j,I,d,b,o,h,f,D,q,eW,M,bM,qG,J] [1,cP,d0,1026285100,1977228200,205832400,ru,e4,dG,827354100,540438800,15964325,cX,cY,957995500,dA],p [bD,c,d,b,w,h,f,B,bp,V,N,dF,go,e,M,f0] [1,rn,801209940,tl,ro,rz,rv,411172985,323270665,411180005,zB,7020,-370167255,t3,ts,rU],p [bD,c,d,b,h,f,B,bp,V,N,dF,go,e,M,r,bM] [1,rn,801209940,tl,rz,rv,411172985,323270665,411180005,zB,7020,-370167255,t3,ts,ro,rU],p [bD,c,j,g,d,b,w,f,bp,y,b6,x,b2,r0,r1] [1,rn,t3,646509351,1036546306,tl,ro,rv,tc,69085524,ts,2115392752,rU,rz,zB],p [bD,c,j,d,b,w,h,i,U,cs,b7,fl,dF,dZ,g7,bq] [6,fC,fc,10625981856,gI,fD,gC,hZ,76943866,1714293026,ly,2164805200,gG,1347442785,eE,fw],p [bD,c,j,d,b,h,i,U,cs,b7,fl,dF,dZ,g7,r,bM] [6,fC,fc,10625981856,gI,gC,hZ,76943866,1714293026,ly,2164805200,gG,1347442785,eE,fD,fw],p [bD,c,j,d,b,w,h,i,U,cs,b7,fl,dF,g7,tI,AH] [6,fC,fc,10625981856,gI,fD,gC,hZ,76943866,1714293026,ly,2164805200,gG,eE,1101686529,fw],p [bV,c,d,b,w,h,f,B,bp,V,N,dF,go,e,M,f0] [2,qp,1161845667,15217174,i4,cw,ja,380208041,1090384571,380222083,1291005118,14042,-741004652,rc,rq,tj],p [bV,c,d,b,h,f,B,bp,V,N,dF,go,e,M,r,bM] [2,qp,1161845667,15217174,cw,ja,380208041,1090384571,380222083,1291005118,14042,-741004652,rc,rq,i4,tj],p [bV,c,j,g,d,b,w,f,B,b7,V,y,b6,b2,r0,r1] [1,oU,qj,444889033,1972231204,qt,f2,ow,lv,200606505,lv,68748303,qC,q5,j6,645502559],p [bV,c,j,g,d,b,o,w,h,i,cs,b7,dF,dZ,g7,bq] [3,92337171,155648463,111056755,4958216104,268405936,245580175,30000,75364557,503081946,1199767152,4031360903,2451511219,675418809,27436287,123936048],p [bV,c,j,g,d,b,o,h,i,cs,b7,dF,dZ,g7,r,bM] [3,92337171,155648463,111056755,4958216104,268405936,245580175,75364557,503081946,1199767152,4031360903,2451511219,675418809,27436287,30000,123936048],p [bV,c,j,g,d,b,w,h,i,cs,b7,fl,dF,g7,tI,AH] [1,oU,qj,200739035,1570878643,qt,f2,j6,ow,399922384,1180066851,245580175,lv,qC,183827587,q5],p [eK,c,bS,I,l,b0,br,b3,w,jv,tG,V,N,y,b6,qK] [36,4600192428,1955341188,13279700282,71866934924,8422754048,6946167298,523068480,q0,565119116,2247290536,5829114994,54757135992,-7579446515,898463484,oY],p [eK,c,bS,I,l,b0,br,b3,w,tG,V,N,y,b6,lV,qK] [108,13800577284,5866023564,44360053774,242726522340,38831120928,3884928414,1569205440,1080000,13523301000,7315200894,177834266760,-24998816009,2695390452,565119116,1009302852],p [eK,c,bS,g,d,b3,w,dY,f,B,b7,V,y,b6,lV,AR] [12,i0,el,274850348,9689919780,fs,bA,13770983520,h0,1244458812,11492596920,yK,-5848407611,eh,dP,15273572520],p [eK,c,bS,I,d,l,br,b3,w,dY,i,N,y,b6,A,AY] [4,cJ,dw,837365980,400833620,4520150832,yI,eF,bt,z4,wt,6092916840,o7,dB,qk,fL],p [eK,c,bS,l,br,b3,w,i,bp,V,N,y,b6,A,B0,B1] [4,cJ,dw,3045477632,28084,eF,bt,744329592,400833620,264389400,4590327840,o7,dB,71461024,751294500,fL],p [eK,c,bS,b3,w,dY,i,b7,y,b6,A,gw,Dz,x,jq,Jz] [348,44468526804,18901631484,5056328640,3480000,633421982234,105194814774,429781649330,-128297997929,8685147012,46655249358,9847763198,10980510196,149982596446,322232512800,154399073606],p [eK,c,bS,g,d,b3,w,dY,i,N,y,b6,A,gw,x,JA] [4,cJ,dw,5172990020,193423818,eF,bt,4715176802,wt,82560840,o7,dB,qk,fL,6498835168,708272802],p [eK,c,bS,g,b3,w,dY,f,i,bp,b7,y,b6,gw,x,Dk] [4,cJ,dw,3241595432,eF,bt,4006904000,213285988,459582580,1499106444,514848984,o7,dB,fL,6149107864,82560840],p [eK,c,bS,d,b3,w,f,y,b6,gw,Dz,bw,JB,J,cE,cM] [4,cJ,dw,4933368872,eF,bt,fA,-857385967,dB,51462314,2752028,qr,4116985120,j2,5248670790,9622995564],p [eK,c,bS,d,l,b3,w,dY,f,B,V,N,y,b6,gw,JC] [300,38334936900,16294509900,300526800292,326100309560,4358904000,3000000,2246720,50465142600,181369246940,181369808620,231578727960,-25707492865,7487195700,28084,7512888832],p [eK,c,bS,g,d,b3,w,dY,f,B,b7,V,N,y,b6,Ba] [4,cJ,dw,1092426456,2063125580,eF,bt,3506041000,fA,yI,1662291960,1416545604,1084286840,o7,dB,fL],p [eK,c,bS,l,b3,w,jv,cj,du,b7,V,N,qL,dd,bv,cN] [12,i0,el,4813178596,fs,bA,48192087,4040284908,84108571,8134460846,2111916378,6223377769,48192087,8568273881,-1965758365,eh],p [eK,c,bS,I,l,b0,b3,w,jv,cj,du,V,N,qL,bK,cO] [12,i0,el,433813035,21949726358,8134460846,fs,bA,48192087,4040284908,84108571,2111916378,14791651650,48192087,1965758365,eh],p [bm,z,g,d,b0,jG,b,o,e,h,i,U,b8,r,dO,cG] [1,iq,1376495580,1161158904,879119375,382882545,115154375,129684055,f2,i7,ox,268133617,hY,1208734067,i6,734251956],p [bm,z,g,d,b0,b,o,e,h,i,U,b8,dv,d9,y,bi] [4,dw,3097543816,5539603200,1474437260,971127560,1029246280,bt,dP,fA,hT,cJ,wi,2408438504,xe,dB],p [bm,z,g,d,b0,b,o,e,h,i,U,b8,dv,d9,hN,hO] [4,dw,3097543816,5539603200,1474437260,971127560,1029246280,bt,dP,fA,hT,cJ,wi,2408438504,127627515,dB],p [bm,c,l,b,o,e,h,f,B,bp,bu,q,gp,cb,DA,e9] [1,hY,1421721504,757397999,771927679,f2,i7,ox,771927679,1376495580,-342755796,yx,iq,i6,1543848327,1904052422]]
@[reducible] def c14:List FQ.C:=[p [bm,c,g,b,o,e,h,f,bH,bu,q,gp,cb,x,J,ea] [1,hY,514616109,242781890,257311570,f2,i7,ox,lA,xe,yx,iq,i6,636742932,zs,1016291485],p [bm,c,g,b3,e,h,cs,bu,q,gp,cb,x,DA,gq,et,JD] [1,hY,1376495580,rk,f2,i7,1169128614,yN,yx,iq,i6,x8,397193904,564560713,ox,zs],p [bm,c,g,d,b3,e,h,bH,i,bp,bu,q,gp,cb,x,JE] [1,hY,771927679,1505562898,rk,f2,i7,oY,ox,268133617,yN,yx,iq,i6,x8,771934710],p [bm,c,g,d,b,o,e,h,f,bb,q,gp,cb,bw,J,qE] [2,xU,1029232218,2032582970,313703467,342762827,i4,fL,oY,xe,775105936,wm,49914638,1273485864,wt,1723758942],p [bm,c,z,g,d,b,o,e,h,f,B,U,q,dC,bf,At] [4,cJ,dw,2058464436,4065165940,971127560,1029246280,bt,dP,fA,128700124,2546971728,wX,xe,dB,3447517884],p [bm,c,z,g,e,q,hM,bx,x,ev,J,jF,DE,hA,ea,qY] [4,cJ,dw,3087710716,bt,wX,yN,dB,qr,j2,hT,rJ,dP,eF,zJ,fA],p [bm,c,z,g,b3,e,q,hM,bx,x,ev,J,jF,DE,B9,qY] [4,cJ,dw,3087710716,zJ,bt,wX,yN,dB,qr,j2,hT,rJ,dP,7094786060,fA],p [bm,d,l,b3,e,h,f,bh,bB,bC,b2,dr,t,J,fV,Db] [12,12021141660,17060995536,fs,bA,fy,h0,A9,3628370632,cJ,eh,r4,el,jk,16517946960,18526348668],p [bm,g,b,o,e,h,f,bB,bC,b2,dr,t,J,fV,x,ea] [12,6175393308,2913382680,rJ,bA,fy,h0,3628370632,cJ,eh,515580939,el,jk,wh,7640915184,12195497820],p [bm,g,d,b,o,e,h,U,bB,bC,b2,dr,t,gq,et,tQ] [12,6175393308,12195497820,2913382680,rJ,bA,fy,7640915184,3628370632,cJ,eh,515580939,el,386100372,h0,wh],p [bU,c,d,b,w,h,f,B,bp,V,N,dF,go,e,M,f0] [1,e6,541891126,fB,564,cS,dT,210491684,568446013,210507683,661133867,15999,-380192233,ek,er,ei],p [bU,c,d,b,h,f,B,bp,V,N,dF,go,e,M,r,bM] [1,e6,541891126,fB,cS,dT,210491684,568446013,210507683,661133867,15999,-380192233,ek,er,564,ei],p [bU,c,j,d,b,w,h,i,U,cs,b7,fl,dF,dZ,g7,bq] [6,ee,dx,10628826036,fM,dI,dR,f8,764006210,3439219696,8640525378,527583506,ik,1436442873,dJ,dH],p [bU,c,j,d,b,h,i,U,cs,b7,fl,dF,dZ,g7,r,bM] [6,ee,dx,10628826036,fM,dR,f8,764006210,3439219696,8640525378,527583506,ik,1436442873,dJ,dI,dH],p [bU,c,j,d,b,w,h,i,U,cs,b7,fl,dF,g7,tI,AH] [6,ee,dx,10628826036,fM,dI,dR,f8,764006210,3439219696,8640525378,527583506,ik,dJ,1168454553,dH]]
@[reducible] def c15:List FQ.C:=[p [bI,j,z,g,d,b0,jG,b,h,ch,i,U,bg,b8,r,dO,cG] [1,cU,cT,1385744850,1712918050,1346151600,676651700,dn,25211950,50,ft,331109650,50,cZ,928856100,cR,709158600],p [bI,j,z,g,d,l,bz,b,o,h,i,bg,b8,r,gx,dO,r3] [3,dS,e2,hb,os,249232300,1351366700,1336528200,wv,eo,fe,331109800,eM,1896569700,111249825,dV,1682476500],p [bI,j,z,g,d,l,bz,b,o,h,f,bg,b8,r,y,bi,r3] [3,dS,e2,hb,os,t9,tv,1336528200,wv,eo,fe,fP,eM,1896569700,320824725,dV,1682476500],p [bI,j,z,g,d,b0,b,f,ch,U,bg,b8,dv,d9,e0,jH,b5] [1,cU,cT,1241683200,1989532800,1018526500,dn,ft,eC,633522800,eC,cZ,489461100,118849700,979195100,149728525,cR],p [bI,j,z,g,d,b0,b,f,ch,U,bg,b8,dv,d9,e0,ce,bi] [1,cU,cT,1241683200,1989532800,1018526500,dn,ft,eC,633522800,eC,cZ,489461100,118849700,979195100,149728525,cR],p [bI,c,g,d,b,o,h,f,B,U,r,bb,e,t,Ai,eU,fU] [3,eM,hb,423654100,hn,hk,eo,fe,xt,rx,4009397200,qw,dS,e2,jP,dV,jP],p [bI,c,g,d,b,o,h,f,B,U,r,bb,Aj,iC,M,eV,fU] [3,eM,hb,423654100,hn,hk,eo,fe,xt,rx,4009397200,qw,jP,dS,e2,dV,jP],p [bI,c,g,d,b,o,h,f,B,U,r,bb,Al,iC,lE,cb,fU] [3,eM,hb,423654100,hn,hk,eo,fe,xt,rx,4009397200,qw,jP,dS,e2,dV,jP],p [bI,g,d,b,o,h,i,U,bp,b8,bb,eu,BK,Ap,cg,Aq,fU] [3,3371713200,1482339900,hn,hk,eo,fe,207807900,785521500,eM,qw,1058685800,dS,e2,451457100,dV,479960100],p [bI,c,z,g,l,b,h,f,i,bg,r,dX,lI,b9,bv,e,lJ] [4,173966000,148523600,3790401300,843296450,3637225400,100848000,150823075,605274925,542028450,2457403100,1752578300,256523750,-2294606750,479071050,211990000,93144400],p [bI,c,j,z,g,l,b,o,h,f,bg,r,dX,b9,dC,bf,As] [9,391423500,476977500,334178100,10123738400,3025818700,8073512500,220489300,226908000,1701220500,xD,7014247800,3777934200,-5905410600,1105471025,209574900,1429968500],p [bI,c,j,z,g,d,b,o,h,f,bg,r,dX,b9,dC,bf,At] [6,260949000,317985000,222785400,5740552700,3025818700,3365129200,1155599100,151272000,1134147000,1418317600,1650346500,1005713450,-2424031050,484829125,139716600,1568203250],p [bI,c,g,d,l,b,h,f,i,bg,r,dX,b9,hw,e,t,b2] [1,cZ,Ad,wf,wu,A0,eC,56945050,wA,wR,588698400,yG,wa,wk,cU,cT,cR],p [bI,c,j,g,d,l,b,h,f,i,bg,r,dX,b9,eW,M,bM] [1,cZ,cU,Ad,wf,wu,A0,eC,56945050,wA,wR,588698400,yG,wa,wk,cT,cR],p [bI,c,z,g,b0,b,ch,U,bg,cL,b9,bh,q,be,e,b5,db] [81,3522811500,3007602900,71977642550,21786520300,2674393200,1191561750,12613361550,12107466250,34823081350,97806390800,22337704300,99489616800,-18932892525,4292797500,1886174100,850610250],p [bI,c,z,b,i,cL,b9,q,be,e,b5,A,eX,ev,x,hy,DP] [3,eM,e2,99051600,1063738200,1223126300,4829054900,6364462400,-997688975,dS,dV,496664700,37818000,2934108400,5031783900,1286381600,781496000],p [bI,c,z,g,b,i,b9,q,be,e,b5,A,lK,js,eX,x,BL] [1,cZ,cT,406622450,dn,ic,yj,ws,o3,cU,cR,i1,244003850,611563150,fH,1065698150,656302900],p [bI,c,z,g,d,bz,b,i,b9,q,be,e,b5,A,eX,x,dK] [1,cZ,cT,wJ,1223126300,228519400,dn,ic,-102459400,328033800,95473100,cU,cR,i1,fH,1677261300,1283350500],p [bI,c,z,g,d,b,f,b9,bh,q,be,e,b5,eX,bw,ew,J] [1,cZ,cT,wJ,367559300,dn,ft,yj,855567000,ws,o3,cU,cR,fH,-1745006700,199264100,fP],p [bI,c,z,g,d,bz,b,i,b9,q,be,e,b5,A,iD,x,dK] [1,cZ,cT,1889984900,1727366300,102459400,dn,ic,-228519400,75913800,190018100,cU,cR,i1,fH,1929381300,1661530500],p [bI,c,z,g,l,b,i,D,cL,b9,q,be,e,b5,A,hB,hC] [1,cZ,cT,682025600,77001100,dn,ic,1754262400,992462900,2646409900,1855920800,-351424525,cU,cR,i1,qb,eC],p [bI,c,j,z,g,b0,b,ch,U,bg,cL,b9,bh,q,ce,bx,db] [81,3522811500,4292797500,3007602900,71977642550,21786520300,2674393200,1191561750,12613361550,12107466250,34823081350,97806390800,22337704300,99489616800,18932892525,1886174100,850610250],p [bI,c,j,z,g,l,bz,b,i,b9,bh,q,ce,bx,A,js,eX] [1,cZ,cU,cT,650626300,642328800,xa,dn,ic,yj,488007700,ws,225364525,cR,i1,367559300,fH],p [bI,c,j,z,g,d,b,i,U,b9,bh,dh,q,ce,bx,A,iD] [1,cZ,cU,cT,1438600800,xa,dn,251110450,206937900,-126060000,430610850,225692050,ws,225364525,cR,62085950,fH],p [bI,c,j,z,g,l,b,i,D,cL,b9,q,ce,bx,A,hB,hC] [1,cZ,cU,cT,682025600,77001100,dn,ic,1754262400,992462900,2646409900,1855920800,351424525,cR,i1,qb,eC],p [bI,c,j,z,g,b0,b,f,ch,i,bg,cL,b9,bh,q,bi,cV] [3,eM,dS,e2,3316023050,419257750,99051600,208826325,eo,358247175,470327350,765575650,1902035600,1035549700,2340626400,dV,449185575],p [bI,j,z,g,d,l,b,h,f,i,bg,dX,b9,dc,cr,b2,ty] [1,cU,cT,Ad,wf,wu,A0,eC,56945050,wA,wR,yG,wa,-632189900,w9,cR,wk],p [bI,z,g,d,l,b,h,f,i,bg,dX,b9,dc,cr,b2,tz,e] [1,cT,Ad,wf,wu,A0,eC,56945050,wA,wR,yG,wa,-632189900,w9,cR,wk,cU],p [bI,j,z,g,b0,b,ch,U,bg,cL,b9,bh,dc,cr,b2,fF,db] [81,4292797500,3007602900,71977642550,21786520300,2674393200,1191561750,12613361550,12107466250,34823081350,97806390800,22337704300,95966805300,-3522811500,1886174100,18932892525,850610250],p [bI,j,z,g,l,bz,b,i,b9,bh,dc,cr,b2,fF,A,js,eX] [1,cU,cT,650626300,642328800,xa,dn,ic,yj,488007700,1140109300,w9,cR,225364525,i1,367559300,fH],p [bI,j,z,g,d,b,i,cL,b9,dc,cr,b2,fF,A,iD,x,BP] [3,dS,e2,4110883600,504885600,99051600,1063738200,1559071100,4299033300,3830165500,-130474500,dV,676093575,496664700,37818000,5788143900,614756400],p [bI,j,z,g,l,b,i,D,cL,b9,dc,cr,b2,fF,A,hB,hC] [1,cU,cT,682025600,77001100,dn,ic,1754262400,992462900,2646409900,1812429300,w9,cR,351424525,i1,qb,eC]]
@[reducible] def c16:List FQ.C:=[p [bI,j,z,g,d,l,b,h,f,i,bg,dX,b9,bB,bC,b2,tA] [3,dS,e2,2919758100,307828500,363122400,2574004800,eo,170835150,396238350,444999900,wv,-1682476500,-1853078200,cZ,dV,320824725],p [bI,j,z,g,b0,b,f,ch,i,bg,cL,b9,bh,bB,bC,b2,tB] [3,dS,e2,3316023050,419257750,99051600,208826325,eo,358247175,470327350,765575650,1902035600,1035549700,2253643400,cZ,dV,449185575],p [bI,j,z,g,d,b,h,f,i,bg,cL,dX,b9,bh,eY,ey,b2] [21,1112947500,779748900,23069548400,10774769400,9034941300,529452000,1740529650,2228984850,3478121700,1860304450,4170790050,-2067998400,3765301350,385210000,913321500,489008100],p [bG,j,z,g,b0,bz,b3,f,ch,B,cs,b8,r,BQ,dO,cG,DX] [2,102833200,24300800,130429325,3336802600,32659725,8858800,326209000,32659725,438005300,2003469000,30000010000,34857579300,5833025,66294800,2969223450,1954376450],p [bG,j,z,d,b0,b3,f,ch,B,bg,cs,b8,r,D,dO,fV,DZ] [1,d0,cX,1710352400,75182700,dz,dG,e4,259242700,e4,931738200,cP,14459566200,1568139200,cY,647416100,5833025],p [bG,j,z,I,d,l,bz,b,o,h,f,bg,b8,r,gx,dO,r3] [3,dk,df,fx,1725230400,lm,lD,1192294500,jL,em,eQ,dA,dp,46827482400,36965025,dg,1724391900],p [bG,j,z,I,d,l,bz,b,o,h,f,bg,b8,r,y,bi,r3] [3,dk,df,fx,1725230400,lm,lD,1192294500,jL,em,eQ,dA,dp,46827482400,335291625,dg,1724391900],p [bG,j,z,d,b3,ch,i,U,bg,b8,r,D,dv,d9,e0,jH,b5] [1,d0,cX,2435796700,dz,e4,dG,206293900,e4,cP,14590677400,1437028000,131111200,516304900,931738200,139325375,cY],p [bG,j,z,d,b3,ch,i,U,bg,b8,r,D,dv,d9,e0,ce,bi] [1,d0,cX,2435796700,dz,e4,dG,206293900,e4,cP,14590677400,1437028000,131111200,516304900,931738200,139325375,cY],p [bG,c,I,d,b3,h,i,U,r,D,bu,bb,e,t,Ai,eU,fU] [1,cP,yo,733271200,dz,e4,dG,l7,1375552200,zh,Bi,ru,d0,cX,qe,cY,qe],p [bG,c,I,d,b3,h,i,U,r,D,bu,bb,Aj,iC,M,eV,fU] [1,cP,yo,733271200,dz,e4,dG,l7,1375552200,zh,Bi,ru,qe,d0,cX,cY,qe],p [bG,c,I,d,b3,h,i,U,r,D,bu,bb,Al,iC,lE,cb,fU] [1,cP,yo,733271200,dz,e4,dG,l7,1375552200,zh,Bi,ru,qe,d0,cX,cY,qe],p [bG,I,d,b3,h,i,cs,dW,b8,bu,bb,eu,BK,Ap,cg,Aq,fU] [3,fx,2268582750,f4,em,eQ,465204000,189696150,dp,-604794900,475717400,1551167150,dk,df,45334809000,dg,489027600],p [bG,c,z,l,bz,b,o,h,f,bg,r,D,lI,b9,bv,e,lJ] [3,dp,df,9134673700,1712018450,2663015000,2676303200,em,eQ,dA,3298187900,fx,3676801250,-2459752150,1070651875,dk,dg],p [bG,c,j,z,l,bz,b,o,h,f,bg,r,D,b9,dC,bf,BR] [3,dp,dk,df,9134673700,5388819700,2663015000,2676303200,em,eQ,dA,10651790400,fx,-6136553400,1070651875,dg,7353602500],p [bG,c,j,z,d,b,o,h,f,r,D,b9,dC,bf,J,bw,ew] [1,cP,d0,cX,1470720500,397431500,401860900,e4,dG,609155800,A7,wb,111763875,cY,dA,-834686000,wb],p [bG,c,j,z,I,d,b,o,h,cj,U,r,b9,dC,bf,et,tF] [1,cP,d0,cX,A7,575076800,397431500,401860900,e4,686776000,60957700,609155800,wb,111763875,cY,dG,574797300],p [bG,c,I,d,l,bz,b,o,h,f,bg,r,b9,hw,e,t,b2] [3,dp,fx,1725230400,lm,lD,1192294500,jL,em,eQ,dA,xi,-1724391900,335291625,dk,df,dg],p [bG,c,j,d,bz,b,h,i,bg,r,dX,b9,eW,M,bM,Az,AA] [3,dp,dk,618306700,187947600,2348547700,em,eQ,l7,1679478900,1180917950,-1650397650,322959250,df,dg,3867849050,3991172800],p [bG,c,j,I,d,b,o,h,cj,U,r,b9,eW,M,bM,et,tF] [1,cP,d0,A7,575076800,397431500,401860900,e4,686776000,60957700,609155800,wb,111763875,cX,cY,dG,574797300],p [bG,c,z,I,d,b3,ch,bg,D,cL,b9,bh,q,be,e,b5,db] [27,BH,328060800,19918324300,12223681800,119593800,327492600,5564099300,19846279400,13506475200,37031074900,4909114100,34628096600,-6558994725,1388248200,894979800,349651200],p [bG,c,z,b3,f,i,bg,b9,bh,q,be,e,b5,js,eX,gs,fG] [7,105000035000,85052800,31005800,1561793800,69911800,1698104100,2752110700,1602067300,9287293000,-1501945025,359916200,232031800,3572435800,87777900,13414377500,15467115700],p [bG,c,z,I,d,b3,i,b9,q,be,e,b5,A,eX,d8,x,AD] [1,cP,cX,3406536200,1249562700,dz,373866850,oe,2805185600,o2,d0,cY,140766050,jM,2510892500,1668401300,1006976400],p [bG,c,z,I,d,b3,i,b9,q,be,e,b5,A,lK,x,AE,I3] [3,dp,df,176038600,3748688100,f4,hU,886227700,rM,-643690725,dk,dg,ii,2510892500,5005203900,2000855800,q2],p [bG,c,z,d,b3,i,b9,q,be,e,b5,A,lK,d8,x,AF,I4] [3,dp,df,6533854900,f4,hU,1886655600,5394627600,-643690725,dk,dg,ii,2903048000,3001283700,6397787300,640201400,q2],p [bG,c,z,d,b3,f,D,b9,q,be,e,b5,eX,d8,bw,ew,J] [1,cP,cX,4656098900,dz,dG,3406536200,oe,2805185600,o2,d0,cY,jM,2510892500,-1738134900,1006976400,dA],p [bG,c,z,d,bz,b3,i,r,b9,be,e,b5,A,AF,iD,x,dK] [4,60000020000,48601600,8580825600,98235700,17717600,1495467400,614115000,-1387935100,1068924725,205666400,132589600,563064200,788111400,50158800,8464892600,7708716100],p [bG,c,z,I,l,b3,i,D,cL,b9,q,be,e,b5,A,hB,hC] [3,dp,df,4927902700,258203400,f4,hU,5263407300,3004031800,7897467300,5400123800,-1019881725,dk,dg,ii,wS,em],p [bG,c,j,z,I,d,b3,ch,bg,D,cL,b9,bh,q,ce,bx,db] [27,BH,1388248200,328060800,19918324300,12223681800,119593800,327492600,5564099300,19846279400,13506475200,37031074900,4909114100,34628096600,6558994725,894979800,349651200],p [bG,c,j,z,I,d,l,b3,i,b9,bh,q,ce,bx,A,lK,eX] [3,dp,dk,df,2176894400,1747832300,2998219300,f4,hU,886227700,2000855800,rM,zA,dg,ii,510036700,q2],p [bG,c,j,z,d,b3,i,D,cL,bh,dh,q,ce,bx,A,ju,iD] [3,dp,dk,df,2693646775,f4,hU,1008492025,125397000,1306947950,568510850,rM,zA,dg,ii,478697925,q2],p [bG,c,j,z,I,l,b3,i,D,cL,b9,q,ce,bx,A,hB,hC] [3,dp,dk,df,4927902700,258203400,f4,hU,5263407300,3004031800,7897467300,5400123800,1019881725,dg,ii,wS,em]]
@[reducible] def c17:List FQ.C:=[p [bG,c,j,z,I,d,b3,ch,bg,D,cL,b9,bh,q,bi,cV,db] [27,BH,1388248200,328060800,19918324300,12223681800,119593800,327492600,5564099300,19846279400,13506475200,37031074900,4909114100,34628096600,894979800,6558994725,349651200],p [bG,c,j,z,I,d,l,b3,i,b9,bh,q,bi,cV,A,lK,eX] [3,dp,dk,df,2176894400,1747832300,2998219300,f4,hU,886227700,2000855800,rM,dg,zA,ii,510036700,q2],p [bG,c,j,z,d,b3,i,D,cL,bh,dh,q,bi,cV,A,ju,iD] [3,dp,dk,df,2693646775,f4,hU,1008492025,125397000,1306947950,568510850,rM,dg,zA,ii,478697925,q2],p [bG,c,j,z,I,l,b3,i,D,cL,b9,q,bi,cV,A,hB,hC] [3,dp,dk,df,4927902700,258203400,f4,hU,5263407300,3004031800,7897467300,5400123800,dg,1019881725,ii,wS,em],p [bG,j,z,I,d,l,bz,b,o,h,f,bg,b9,bh,dc,cr,b2] [3,dk,df,fx,2619341400,2353082600,82547200,521711250,534999450,em,eQ,dA,Bo,1117638750,-45039260400,-45000015000,dg],p [bG,j,z,I,d,l,bz,b,o,h,f,bg,b9,bh,bB,bC,b2] [3,dk,df,fx,2619341400,2353082600,82547200,521711250,534999450,em,eQ,dA,Bo,1117638750,-30039255400,cP,dg],p [bG,j,z,I,d,l,bz,b,o,h,f,bg,b9,bh,eY,ey,b2] [3,dk,df,fx,2619341400,2353082600,82547200,521711250,534999450,em,eQ,dA,Bo,1117638750,39245400,dp,dg],p [bD,c,j,I,l,b0,br,b,w,ch,bg,V,N,y,b6,db,b2] [36,zc,xj,wT,zk,zo,A3,ya,zd,yW,xX,zI,zi,Bq,ym,lj,wQ],p [bD,c,j,I,l,b0,br,b,ch,bg,V,N,y,b6,db,r,bM] [36,zc,xj,wT,zk,zo,A3,ya,yW,xX,zI,zi,Bq,ym,lj,zd,wQ],p [bD,c,j,g,b,w,bk,i,bp,du,b7,y,b6,A,eH,x,b2] [6,fC,fc,wO,gI,fD,eP,xh,wK,bZ,zg,o5,eE,xb,eP,zK,fw],p [bD,c,j,g,b,bk,i,bp,du,b7,y,b6,A,eH,x,r,bM] [6,fC,fc,wO,gI,eP,xh,wK,bZ,zg,o5,eE,xb,eP,zK,fD,fw],p [bD,c,j,d,b,w,f,du,y,b6,eH,bw,ew,J,cE,cM,b2] [6,fC,fc,y6,gI,fD,wd,bZ,o5,eE,eP,wy,eP,z5,ly,wV,fw],p [bD,c,j,d,b,f,du,y,b6,eH,bw,ew,J,cE,cM,r,bM] [6,fC,fc,y6,gI,wd,bZ,o5,eE,eP,wy,eP,z5,ly,wV,fD,fw],p [bD,c,j,d,l,b,w,bk,f,i,V,N,dd,y,b6,fW,b2] [4,co,cm,tp,wl,d6,cp,dm,yl,zf,Aa,yP,ww,e1,cn,bZ,ck],p [bD,c,j,d,l,b,bk,f,i,V,N,dd,y,b6,fW,r,bM] [4,co,cm,tp,wl,d6,dm,yl,zf,Aa,yP,ww,e1,cn,bZ,cp,ck],p [bD,c,j,g,d,l,b,w,bk,f,B,V,N,y,b6,fX,b2] [4,co,cm,jm,xl,zn,d6,cp,rp,eG,f9,f9,x0,e1,cn,bZ,ck],p [bD,c,j,g,d,l,b,bk,f,B,V,N,y,b6,fX,r,bM] [4,co,cm,jm,xl,zn,d6,rp,eG,f9,f9,x0,e1,cn,bZ,cp,ck],p [bD,c,j,bz,b,w,bH,i,bp,V,N,y,b6,A,fY,fZ,b2] [4,co,cm,56160,d6,cp,x4,A6,A4,wG,yF,e1,cn,19895202,jm,bZ,ck],p [bD,c,j,bz,b,bH,i,bp,V,N,y,b6,A,fY,fZ,r,bM] [4,co,cm,56160,d6,x4,A6,A4,wG,yF,e1,cn,19895202,jm,bZ,cp,ck],p [bD,c,j,b,w,bk,bH,i,y,b6,A,ds,x,b2,iI,iJ,qH] [61,915000001220,3170807938,514614361,915000610000,70840159840,79811479511,22400959545,-17923332986,571898363,9105454201,885501998,129038957872,2498521936,13692621249,238412607,52719600381],p [bD,c,j,b,w,bk,i,b7,y,b6,A,ds,x,b2,iI,iJ,AG] [127,1905000002540,6601518166,1071410227,1905001270000,252157682960,46638063315,159622959022,-70025414377,1190673641,18957257107,3151971037,109031920482,5201840752,107010683103,3113137051,30236705890],p [bD,c,j,g,b,w,bk,f,i,bp,b7,y,b6,ds,x,b2,qZ] [2,h6,gQ,1180284251,16872602,h7,2009955920,184673718,251244490,966426400,489601186,-489940177,gX,rz,3741184318,hp,214434198],p [bD,c,j,g,d,b,w,f,i,bp,y,b6,ds,x,b2,di,r2] [54,810000001080,2806944732,46091884759,28989842298,455560254,810000540000,4986190386,6783601230,26093512800,3856240541,506270682,75373347,114231208608,2211806304,401991184,54508954254],p [bD,c,j,g,b,bk,f,i,bp,du,b7,y,b6,ds,x,r,bM] [100,jQ,ll,65840367853,lz,lB,6017172930,14063263886,46176978020,lu,20334331472,r8,lC,jJ,BA,jR,lg],p [bD,c,j,d,b,w,f,du,y,b6,ds,bw,ew,J,cE,cM,b2] [100,jQ,ll,wr,lz,jR,xw,lu,r8,lC,jJ,xB,lB,zO,wB,xJ,lg],p [bD,c,j,d,b,f,du,y,b6,ds,bw,ew,J,cE,cM,r,bM] [100,jQ,ll,wr,lz,xw,lu,r8,lC,jJ,xB,lB,zO,wB,xJ,jR,lg],p [bD,c,j,g,b,w,bk,f,i,bp,b7,N,y,b6,eI,x,b2] [4,co,cm,xc,d6,cp,jc,yt,dm,xp,wj,jg,e1,cn,bZ,zw,ck],p [bD,c,j,g,b,bk,f,i,bp,b7,N,y,b6,eI,x,r,bM] [4,co,cm,xc,d6,jc,yt,dm,xp,wj,jg,e1,cn,bZ,zw,cp,ck],p [bD,c,j,d,b,w,f,y,b6,eI,bw,ew,J,cE,cM,es,b2] [4,co,cm,qf,d6,cp,eG,e1,cn,bZ,qy,jc,f9,za,Ac,jg,ck],p [bD,c,j,d,b,f,y,b6,eI,bw,ew,J,cE,cM,es,r,bM] [4,co,cm,qf,d6,eG,e1,cn,bZ,qy,jc,f9,za,Ac,jg,cp,ck],p [bD,c,j,I,l,b0,br,b,w,ch,bg,V,N,bv,cN,db,bf] [36,zc,xj,wT,zk,zo,A3,ya,zd,yW,xX,zI,zi,Bq,ym,lj,wQ],p [bD,c,j,g,b,w,bk,i,bp,du,b7,bv,cN,A,eH,x,bf] [6,fC,fc,wO,gI,fD,eP,xh,wK,bZ,zg,o5,eE,xb,eP,zK,fw]]
@[reducible] def c18:List FQ.C:=[p [bD,c,j,d,b,w,f,du,bv,cN,eH,bw,ew,J,cE,cM,bf] [6,fC,fc,y6,gI,fD,wd,bZ,o5,eE,eP,wy,eP,z5,ly,wV,fw],p [bD,c,j,d,l,b,w,bk,f,i,V,N,dd,bv,cN,fW,bf] [4,co,cm,tp,wl,d6,cp,dm,yl,zf,Aa,yP,ww,e1,cn,bZ,ck],p [bD,c,j,g,d,l,b,w,bk,f,B,V,N,bv,cN,fX,bf] [4,co,cm,jm,xl,zn,d6,cp,rp,eG,f9,f9,x0,e1,cn,bZ,ck],p [bD,c,j,bz,b,w,bH,i,bp,V,N,bv,cN,A,fY,fZ,bf] [4,co,cm,56160,d6,cp,x4,A6,A4,wG,yF,e1,cn,19895202,jm,bZ,ck],p [bD,c,j,g,b,w,bk,f,i,bp,du,b7,bv,cN,ds,x,bf] [100,jQ,ll,65840367853,lz,jR,lB,6017172930,14063263886,46176978020,lu,20334331472,r8,lC,jJ,BA,lg],p [bD,c,j,d,b,w,f,du,bv,cN,ds,bw,ew,J,cE,cM,bf] [100,jQ,ll,wr,lz,jR,xw,lu,r8,lC,jJ,xB,lB,zO,wB,xJ,lg],p [bD,c,j,g,b,w,bk,f,i,bp,b7,N,bv,cN,eI,x,bf] [4,co,cm,xc,d6,cp,jc,yt,dm,xp,wj,jg,e1,cn,bZ,zw,ck],p [bD,c,j,d,b,w,f,bv,cN,eI,bw,ew,J,cE,cM,es,bf] [4,co,cm,qf,d6,cp,eG,e1,cn,bZ,qy,jc,f9,za,Ac,jg,ck],p [bD,c,j,I,l,b0,br,b,w,ch,bg,V,N,bK,cO,db,bf] [36,zc,xj,wT,zk,zo,A3,ya,zd,yW,xX,zI,zi,8627874467,ym,lj,wQ],p [bD,c,j,g,b,w,bk,i,bp,du,b7,bK,cO,A,eH,x,bf] [6,fC,fc,wO,gI,fD,eP,xh,wK,bZ,zg,2781258419,eE,xb,eP,zK,fw],p [bD,c,j,d,b,w,f,du,bK,cO,eH,bw,ew,J,cE,cM,bf] [6,fC,fc,y6,gI,fD,wd,bZ,2781258419,eE,eP,wy,eP,z5,ly,wV,fw],p [bD,c,j,d,l,b,w,bk,f,i,V,N,dd,bK,cO,fW,bf] [4,co,cm,tp,wl,d6,cp,dm,yl,zf,Aa,yP,ww,tn,cn,bZ,ck],p [bD,c,j,g,d,l,b,w,bk,f,B,V,N,bK,cO,fX,bf] [4,co,cm,jm,xl,zn,d6,cp,rp,eG,f9,f9,x0,tn,cn,bZ,ck],p [bD,c,j,bz,b,w,bH,i,bp,V,N,bK,cO,A,fY,fZ,bf] [4,co,cm,56160,d6,cp,x4,A6,A4,wG,yF,tn,cn,19895202,jm,bZ,ck],p [bD,c,j,g,b,w,bk,f,i,bp,du,b7,bK,cO,ds,x,bf] [100,jQ,ll,65840367853,lz,jR,lB,6017172930,14063263886,46176978020,lu,20334331472,21459191045,lC,jJ,BA,lg],p [bD,c,j,d,b,w,f,du,bK,cO,ds,bw,ew,J,cE,cM,bf] [100,jQ,ll,wr,lz,jR,xw,lu,21459191045,lC,jJ,xB,lB,zO,wB,xJ,lg],p [bD,c,j,g,b,w,bk,f,i,bp,b7,N,bK,cO,eI,x,bf] [4,co,cm,xc,d6,cp,jc,yt,dm,xp,wj,jg,tn,cn,bZ,zw,ck],p [bD,c,j,d,b,w,f,bK,cO,eI,bw,ew,J,cE,cM,es,bf] [4,co,cm,qf,d6,cp,eG,tn,cn,bZ,qy,jc,f9,za,Ac,jg,ck],p [bn,t,d,b,o,e,h,f,i,U,b8,r,D,dO,cG,tJ,b1] [4,cm,yr,qA,qz,cp,f3,yR,yO,xz,co,65447511136,oS,cn,rQ,51667957,ck],p [bn,t,d,b,o,e,h,f,i,U,b8,r,D,y,bi,cG,b1] [4,cm,yr,qA,qz,cp,f3,yR,yO,xz,co,65447511136,oS,gl,cn,rQ,ck],p [bn,t,d,b,o,e,h,f,i,U,D,y,bi,cG,cg,cr,b1] [4,cm,yr,qA,qz,cp,f3,yR,yO,xz,oS,gl,cn,rQ,65447511136,-60000000080,ck],p [bn,t,d,b,o,e,h,f,i,U,D,y,bi,cG,bB,bC,b1] [12,ir,10907762388,2687301096,2586065484,i2,y8,1322254326,1293254922,6226982436,8813468652,182509917,hV,iP,-136342533328,co,im],p [bn,t,d,b,o,e,h,f,i,U,D,y,bi,cG,eY,ey,b1] [4,cm,yr,qA,qz,cp,f3,yR,yO,xz,oS,gl,cn,rQ,5447511056,co,ck],p [bn,d,b,o,e,h,i,U,b8,r,D,dv,d9,hN,hO,M,b1] [4,8317276268,qA,qz,cp,f3,eG,1194157928,co,60766155664,3819325768,2918349704,881502884,51667957,cn,cm,ck],p [bn,c,d,br,b,o,e,h,f,dW,D,bb,eu,q,eZ,cb,gu] [2,h6,2983429002,646553401,ig,ie,h7,bZ,lj,tc,iV,gl,518915203,1076097060,gQ,gX,hp],p [bn,c,t,l,b,o,e,h,f,D,q,dC,bf,bl,tE,J,BS] [4,co,cm,7838703700,3374358160,3340612956,cp,f3,eG,oS,2152194120,-558811143,cn,ck,6278443716,f9,7435773384],p [bn,c,t,I,d,b,e,h,f,q,dC,bf,bl,tE,x,J,BT] [1,rn,t3,734455721,1771003996,tl,ro,rz,rv,538048530,69085524,ts,rU,tc,2115392752,tc,zB],p [bn,c,t,I,d,b,o,e,h,f,D,q,eW,bM,cx,qG,J] [4,co,cm,1724191776,9511434196,qA,qz,cp,f3,eG,5013483696,2152194120,gl,cn,ck,rQ,f9],p [bV,c,j,l,br,b,w,ch,bg,b7,V,N,dd,y,b6,db,b2] [12,eD,cK,10986202752,yc,e8,bA,gY,zP,wC,y1,11741339654,4988397214,w6,cI,od,cD],p [bV,c,j,l,br,b,ch,bg,b7,V,N,dd,y,b6,db,r,bM] [12,eD,cK,10986202752,yc,e8,gY,zP,wC,y1,11741339654,4988397214,w6,cI,od,bA,cD],p [bV,c,j,l,b,w,bH,b7,V,N,hD,dd,y,b6,di,db,b2] [36,re,rs,13664580508,y2,q0,5868779244,A1,11558646444,21055131668,yU,24642225856,Bp,oW,gY,ja,rm],p [bV,c,j,l,b,bH,b7,V,N,hD,dd,y,b6,di,db,r,bM] [36,re,rs,13664580508,y2,5868779244,A1,11558646444,21055131668,yU,24642225856,Bp,oW,gY,ja,q0,rm]]
@[reducible] def c19:List FQ.C:=[p [bV,c,j,g,d,b,w,bk,f,B,b7,V,y,b6,di,eH,b2] [6,eB,e5,A8,yD,qa,e7,zu,dQ,wL,yJ,rH,Bf,ej,cw,zG,ef],p [bV,c,j,g,d,b,bk,f,B,b7,V,y,b6,di,eH,r,bM] [6,eB,e5,A8,yD,qa,zu,dQ,wL,yJ,rH,Bf,ej,cw,zG,e7,ef],p [bV,c,j,I,d,l,br,b,w,bk,i,N,y,b6,A,fW,b2] [4,cd,cA,324584162,iz,3503415468,jp,cB,bt,gH,fr,t6,fm,cC,fR,cw,cz],p [bV,c,j,I,d,l,br,b,bk,i,N,y,b6,A,fW,r,bM] [4,cd,cA,324584162,iz,3503415468,jp,cB,gH,fr,t6,fm,cC,fR,cw,bt,cz],p [bV,c,j,g,d,l,b,w,bk,f,B,V,N,y,b6,fX,b2] [4,cd,cA,lw,xm,xM,cB,bt,eA,fO,ia,ia,wZ,fm,cC,cw,cz],p [bV,c,j,g,d,l,b,bk,f,B,V,N,y,b6,fX,r,bM] [4,cd,cA,lw,xm,xM,cB,eA,fO,ia,ia,wZ,fm,cC,cw,bt,cz],p [bV,c,j,d,l,bz,b,w,bH,i,N,y,b6,A,fY,fZ,b2] [4,cd,cA,886933656,1493806284,56168,cB,bt,1182650810,fr,4089357544,fm,cC,fR,lw,cw,cz],p [bV,c,j,d,l,bz,b,bH,i,N,y,b6,A,fY,fZ,r,bM] [4,cd,cA,886933656,1493806284,56168,cB,1182650810,fr,4089357544,fm,cC,fR,lw,cw,bt,cz],p [bV,c,j,b,w,bk,bH,i,y,b6,A,ds,b2,iI,iJ,x,qH] [122,3755044954,6329704162,928247614,1220000,141729975920,159600194597,44853931228,-35903324509,1115742338,24395265424,1771624699,5040065952,27546169742,478424080,203889718522,105324826121],p [bV,c,j,b,w,bk,i,b7,y,b6,A,ds,b2,iI,iJ,x,AG] [127,3908940239,6589118267,966290549,1270000,252194446800,46692207098,159600194597,-70079730144,1161469483,25395071384,3152430585,5246626032,107167010107,3114428257,52645659930,30335802496],p [bV,c,j,g,d,b,w,bk,f,B,b7,V,y,b6,ds,b2,qZ] [2,qp,rc,261740091,1884497850,15217174,i4,2009721520,ja,yV,1406073770,968190316,-490541369,rq,j6,tj,xE],p [bV,c,j,g,d,b,w,f,B,b7,V,y,b6,di,ds,b2,r2] [54,1662069078,2801672334,8071843217,93085593870,410863698,540000,9055475028,12575518272,37963991790,26141138532,3838015957,493853166,401944304,75364557,2230848864,54451923006],p [bV,c,j,g,d,b,bk,f,B,b7,V,y,b6,di,ds,r,bM] [300,9233717100,15564846300,39801728705,BG,2282576100,BD,50308194600,69863990400,BB,Bv,-64389049415,2743628700,xE,3443798817,3000000,12393604800],p [bV,c,j,g,d,b,w,bk,f,B,b7,V,N,y,b6,eI,b2] [4,cd,cA,wn,xT,cB,bt,yp,fO,jp,x9,xq,zm,fm,cC,cw,cz],p [bV,c,j,g,d,b,bk,f,B,b7,V,N,y,b6,eI,r,bM] [4,cd,cA,wn,xT,cB,yp,fO,jp,x9,xq,zm,fm,cC,cw,bt,cz],p [bV,c,j,l,br,b,w,ch,bg,b7,V,N,dd,bv,cN,db,bf] [12,eD,cK,10986202752,yc,e8,bA,gY,zP,wC,y1,11741339654,4988397214,w6,cI,od,cD],p [bV,c,j,l,b,w,bH,b7,V,N,hD,dd,bv,cN,di,db,bf] [36,re,rs,13664580508,y2,q0,5868779244,A1,11558646444,21055131668,yU,24642225856,Bp,oW,gY,ja,rm],p [bV,c,j,g,d,b,w,bk,f,B,b7,V,bv,cN,di,eH,bf] [6,eB,e5,A8,yD,qa,e7,zu,dQ,wL,yJ,rH,Bf,ej,cw,zG,ef],p [bV,c,j,I,d,l,br,b,w,bk,i,N,bv,cN,A,fW,bf] [4,cd,cA,324584162,iz,3503415468,jp,cB,bt,gH,fr,t6,fm,cC,fR,cw,cz],p [bV,c,j,g,d,l,b,w,bk,f,B,V,N,bv,cN,fX,bf] [4,cd,cA,lw,xm,xM,cB,bt,eA,fO,ia,ia,wZ,fm,cC,cw,cz],p [bV,c,j,l,bz,b,w,i,bp,V,N,bv,cN,A,fY,fZ,bf] [4,cd,cA,2085240592,56168,cB,bt,731436714,886933656,295717154,4089357544,fm,cC,60660786,lw,cw,cz],p [bV,c,j,g,d,b,w,bk,f,B,b7,V,bv,cN,di,ds,bf] [300,9233717100,15564846300,39801728705,BG,2282576100,3000000,BD,50308194600,69863990400,BB,Bv,-64389049415,2743628700,xE,3443798817,12393604800],p [bV,c,j,g,d,b,w,bk,f,B,b7,V,N,bv,cN,eI,bf] [4,cd,cA,wn,xT,cB,bt,yp,fO,jp,x9,xq,zm,fm,cC,cw,cz],p [bV,c,j,I,l,b0,br,b,w,ch,bg,V,N,bK,cO,db,bf] [12,eD,cK,3638627294,20962997180,wC,yc,e8,bA,gY,zP,y1,16729736868,2608812401,cI,od,cD],p [bV,c,j,I,l,b0,br,b,w,bg,V,N,bK,cO,di,db,bf] [36,re,rs,12433179802,71992779060,A1,3607842534,y2,q0,yU,4775836314,54741104364,8585086163,oW,gY,ja,rm],p [bV,c,j,g,d,b,w,bk,f,B,b7,V,bK,cO,di,eH,bf] [6,eB,e5,A8,yD,qa,e7,zu,dQ,wL,yJ,rH,2780093809,ej,cw,zG,ef],p [bV,c,j,d,l,b,w,bk,f,i,V,N,dd,bK,cO,fW,bf] [4,cd,cA,iz,2854247144,cB,bt,gH,131675104,539100824,jp,4340488482,1256104034,hs,cC,cw,cz],p [bV,c,j,g,d,l,b,w,bk,f,B,V,N,bK,cO,fX,bf] [4,cd,cA,lw,xm,xM,cB,bt,eA,fO,ia,ia,wZ,hs,cC,cw,cz],p [bV,c,j,d,l,br,b,w,bH,i,N,bK,cO,A,fY,fZ,bf] [4,cd,cA,iz,1493693948,28084,cB,bt,1182706978,fr,4089301376,hs,cC,fR,753645570,cw,cz],p [bV,c,j,g,d,b,w,bk,f,B,b7,V,bK,cO,di,ds,bf] [300,9233717100,15564846300,39801728705,BG,2282576100,3000000,BD,50308194600,69863990400,BB,Bv,64389049415,2743628700,xE,3443798817,12393604800],p [bV,c,j,g,d,b,w,bk,f,B,b7,V,N,bK,cO,eI,bf] [4,cd,cA,wn,xT,cB,bt,yp,fO,jp,x9,xq,zm,hs,cC,cw,cz],p [bc,t,g,d,b0,jG,b,e,h,f,U,b8,r,dO,cG,lO] [1,qj,1380805876,1326728645,935916853,645502559,qt,f2,j6,ow,lv,oU,963695513,qC,lv,q5]]
@[reducible] def c20:List FQ.C:=[p [bc,t,g,d,b0,b,o,e,h,f,U,b8,r,dO,cG,tJ,b1] [12,cK,iW,rI,qB,i8,h3,bA,dl,eO,eS,eD,16728366628,cI,iQ,149758367,cD],p [bc,t,g,d,b0,b,o,e,h,f,U,b8,r,y,bi,cG,b1] [12,cK,iW,rI,qB,i8,h3,bA,dl,eO,eS,eD,16728366628,eN,cI,iQ,cD],p [bc,t,g,d,b0,b,o,e,h,f,U,y,bi,cG,cg,cr,b1] [12,cK,iW,rI,qB,i8,h3,bA,dl,eO,eS,eN,cI,iQ,16728366628,-369348684,cD],p [bc,t,g,d,b0,b,o,e,h,f,U,y,bi,cG,bB,bC,b1] [12,cK,iW,rI,qB,i8,h3,bA,dl,eO,eS,eN,cI,iQ,-16605250400,cd,cD],p [bc,t,g,d,b0,b,o,e,h,f,U,y,bi,cG,eY,ey,b1] [12,cK,iW,rI,qB,i8,h3,bA,dl,eO,eS,eN,cI,iQ,16359017944,eD,cD],p [bc,g,d,b0,b,o,e,h,f,U,b8,dv,d9,hN,hO,M,b1] [12,11247038296,14416426972,qB,i8,h3,bA,dl,eO,eS,eD,6083102196,5322632216,149758367,cI,cK,cD],p [bc,c,d,b,e,h,bH,i,cs,bp,bu,q,eZ,cb,gu,x,es] [1,oU,1371702315,qt,f2,j6,980890523,ow,7031,399915353,-370502316,537704240,qj,qC,q5,1671227201,645495528],p [bc,c,g,l,b,o,e,h,f,bb,q,eZ,cb,gu,qD,J,e9] [2,qp,2761611752,2180797226,385726521,370509347,i4,cw,ja,1010303560,1075408480,rc,rq,tj,fK,fr,599189323],p [bc,c,g,b,o,e,h,f,bH,bb,q,eZ,cb,gu,x,J,ea] [6,eB,2581968050,gb,g9,e7,fI,dQ,5702867206,eN,yi,e5,ej,ef,il,ij,6756732840],p [bc,c,g,d,b,e,h,cs,dW,bu,q,eZ,cb,gu,x,gq,et] [1,oU,1380805876,390811792,qt,f2,j6,645502559,lv,274993212,537704240,qj,qC,q5,1671227201,1380812907,ow],p [bc,c,g,d,b,o,e,h,f,bb,q,eZ,cb,gu,bw,J,qE] [6,eB,2581968050,6756732840,gb,g9,e7,fI,dQ,eN,yi,e5,ej,ef,il,ij,5702867206],p [bc,g,d,b,o,e,h,bB,bC,b2,cq,dr,M,fV,x,J,tP] [12,z9,ri,i8,h3,bA,dl,zv,cd,cI,cD,eN,cK,iQ,9726685468,4799068608,eO],p [bc,d,l,b,e,h,f,bh,bB,bC,b2,cq,dr,M,fV,J,Db] [12,ri,10929396420,e8,bA,dl,eO,zQ,zv,cd,cI,cD,r5,cK,iW,eS,15491977044],p [bc,g,b,o,e,h,f,bB,bC,b2,cq,dr,M,fV,x,J,ea] [12,z9,i8,h3,bA,dl,eO,zv,cd,cI,cD,eN,cK,iQ,9726685468,eS,ri],p [bc,g,d,b,o,e,h,cj,bB,bC,b2,cq,dr,M,x,et,tQ] [12,z9,ri,i8,h3,bA,dl,eS,zv,cd,cI,cD,eN,cK,9726685468,eO,iQ],p [bj,c,d,b,w,h,f,B,bp,V,N,fl,go,e,M,f0,bz] [1,fu,1139819426,661175,gR,cv,f6,zN,22000,zN,636986120,7020,-555802338,hg,he,hm,h2],p [bj,c,d,b,h,f,B,bp,V,N,fl,go,e,M,f0,r,b1] [1,fu,1139819426,661175,cv,f6,zN,22000,zN,636986120,7020,-555802338,hg,he,hm,gR,h2],p [bj,c,j,z,g,d,b,w,f,bp,y,b5,x,bl,r0,r1] [2,bL,cc,ca,1273972240,2068734906,cf,bX,de,dj,40591891,bW,dU,bY,cl,cy],p [bj,c,j,g,d,b,o,w,h,f1,tT,t,bl,x,qQ,J,tP] [6,ci,bP,2547930440,6839048556,ed,cy,bR,cQ,bQ,-318496567,bN,bF,iR,hj,fv,cH],p [bj,c,j,d,jG,b,w,h,f,dZ,f1,t,bl,x,qQ,J,IL] [2,bL,cc,2279682852,cy,cf,bX,cl,de,1,bW,ca,bY,dU,2758906466,dj,1273972240],p [bj,c,j,d,b,w,h,f,dF,f1,tT,t,bl,x,qQ,J,es] [2,bL,cc,3553655092,cf,bX,cl,de,14040,bW,-318493059,ca,bY,dU,2758906466,dj,cy],p [bj,c,j,g,l,b,o,w,h,f,b7,dZ,f1,t,bl,J,qD] [4,iB,i5,4348389678,1169599254,2761565206,2758920506,ip,jI,qs,1169423254,742467115,i9,i3,iy,oT,hj],p [bj,c,j,g,d,b,w,h,cs,dZ,f1,t,bl,x,qQ,gq,tP] [2,bL,cc,1273972240,2279682852,cf,bX,cl,cy,1,bW,ca,bY,dU,dj,459171298,de],p [bj,c,j,d,b,w,h,f,dZ,f1,t,bl,bw,IO,J,cE,jq] [4,iB,i5,7107338264,oP,ip,jI,qs,742467115,i9,i3,iy,11035506024,2758920506,oT,5517812932,hj],p [bj,c,j,I,d,b,w,h,f,f1,tT,t,bl,bw,J,Dk,IU] [2,bL,cc,14040,rN,cf,bX,cl,de,bW,-318496569,ca,bY,dU,dj,cy,2758920506],p [bj,c,j,z,d,b,h,i,U,cs,b7,fl,dF,dZ,f1,r,b1] [12,2795597772,618937788,548215428,21321930552,7934100,301163100,2010357732,3681007900,1207881992,16553438796,6436035688,8909605356,2227401345,81183780,1590483168,xY],p [bj,c,j,z,d,b,w,h,i,U,cs,b7,fl,dF,f1,tI,IV] [12,2795597772,618937788,548215428,21321930552,7934100,1590483168,301163100,2010357732,3681007900,1207881992,16553438796,6436035688,8909605356,81183780,2227401345,xY],p [eK,c,bS,g,l,b3,w,f,Jw,B,Jx,b7,V,N,y,b6,AZ] [4,cJ,dw,651237036,2444641420,eF,bt,fA,gg,j2,gg,100029380,j2,2086012840,o7,dB,fL],p [bm,z,g,d,l,bz,b,o,e,h,f,bg,b8,r,gx,dO,r3] [60,h8,zW,29949828144,wW,xn,24909467052,oO,dq,gg,gP,oj,te,46469131212,3256864101,gT,31027660956],p [bm,z,g,d,b0,b3,e,ch,i,U,bg,b8,dv,d9,e0,jH,b5] [4,dw,4427307896,9781203040,5791767580,eF,bt,dP,fA,772016668,dP,cJ,wi,978501824,4289810040,543108027,dB],p [bm,z,g,d,b0,b3,e,ch,i,U,bg,b8,dv,d9,e0,ce,bi] [4,dw,4427307896,9781203040,5791767580,eF,bt,dP,fA,772016668,dP,cJ,wi,978501824,4289810040,543108027,dB],p [bm,c,g,d,b0,b3,e,h,i,U,r,bu,bb,t,Ai,eU,fU] [2,xU,y3,1016983298,737218630,29059360,i4,fL,oY,qk,2672411948,Bn,514623140,wm,lA,49914638,lA]]
@[reducible] def c21:List FQ.C:=[p [bm,c,g,d,b0,b3,e,h,i,U,r,bu,bb,Aj,M,eV,fU] [2,xU,y3,1016983298,737218630,29059360,i4,fL,oY,qk,2672411948,Bn,514623140,lA,wm,49914638,lA],p [bm,c,g,d,b0,b3,e,h,i,U,r,bu,bb,Al,lE,cb,fU] [2,xU,y3,1016983298,737218630,29059360,i4,fL,oY,qk,2672411948,Bn,514623140,lA,wm,49914638,lA],p [bm,g,d,b3,e,h,f,i,bp,b8,bu,bb,eu,Ap,cg,Aq,fU] [1,1091361555,458253800,rk,f2,i7,8500204,159716938,285134025,hY,-342762827,257311570,318371466,iq,256978115,i6,129186990],p [bm,c,z,g,l,b,o,e,h,i,bg,r,dX,lI,b9,bv,lJ] [84,10733782332,4562462772,78837676752,18795378684,73375141652,1019730836,840000,2103624600,14130239928,7507741276,56036937176,36787951968,rX,-44295693244,11705822035,2096414796],p [bm,c,z,g,l,bz,b,o,e,h,f,r,b9,dC,bf,J,As] [12,i0,el,26501223008,8619748576,12195497820,6978548620,zJ,bA,fy,h0,19740360024,-12195497820,2548163909,eh,jk,9983276048],p [bm,c,z,g,d,l,b,o,e,h,cj,r,b9,dC,bf,et,tF] [20,rB,1086300660,27529911600,9983276048,1055212896,8303155684,8593749284,jX,z4,oj,12934047944,-10342553652,2583060507,499146380,3364342840,wh],p [bm,c,g,l,bz,b,e,h,f,r,dX,b9,hw,t,b2,J,JF] [8,rb,7435512250,977895864,977427100,7036667340,80000,200345200,1345737136,6007335236,3576452390,-4553879490,1102700541,yQ,xv,4836543208,694763382],p [bm,c,g,d,b,e,h,f,bg,r,dX,b9,hw,t,b2,J,JG] [12,i0,11642099116,1955322964,9577339528,bA,fy,h0,488479168,6078018408,4875847844,-5364327012,1409635441,el,eh,5789377308,1402008632],p [bm,c,g,d,l,b,o,e,h,cj,r,b9,hw,t,b2,et,tF] [20,rB,27529911600,9983276048,1055212896,8303155684,8593749284,jX,z4,oj,12934047944,-10342553652,2583060507,1086300660,499146380,3364342840,wh],p [bm,c,g,d,l,b,o,e,h,i,bg,r,dX,b9,eW,M,bM] [60,te,zl,rX,zZ,z7,wq,dq,gg,gP,zb,yy,xV,w7,zR,h8,gT],p [bm,c,z,g,b3,e,B,b9,dh,q,hM,bx,db,x,w1,JK,jF] [10,1277831230,543150330,1873633720,145296800,100000,3547393030,4796536020,3547393030,27658173840,236090435,249573190,959307204,16659892120,15585358252,708875704,42744278170],p [bm,c,z,g,d,bz,e,q,hM,bx,db,x,ev,J,w1,hA,w2] [4,cJ,dw,4590299716,zJ,z4,bt,wX,930034883,dB,dP,qr,yI,1416545604,1130238232,eF,9098094840],p [bm,c,z,g,e,b9,q,bx,db,x,ev,J,w1,tN,jF,hA,ea] [1,hY,iq,92324296,f2,125215750,637984468,i6,i7,x8,1158955534,354136401,282559558,804819133,1344488827,rk,1788226195],p [bm,c,z,g,b3,e,b9,q,bx,db,x,ev,J,w1,tN,jF,B9] [1,hY,iq,92324296,1788226195,f2,125215750,637984468,i6,i7,x8,1158955534,354136401,282559558,804819133,1344488827,1773696515],p [bm,c,z,b3,e,ch,D,b9,dh,q,ce,bx,db,x,J,JZ,d8] [3276,418617510948,177936048108,47599231680,32760000,39660231510,67811641660,192737830730,929794849598,5374278583020,666198416773,81760177044,30615519844,5389969016852,1674409245236,11765608046,2524883631814],p [bm,c,z,g,e,ch,b9,q,hM,bx,x,ev,J,jF,hA,ea,qY] [4,cJ,dw,3187883316,bt,dP,dP,1750557072,504301333,dB,qr,2217926404,hT,4189637440,eF,4047554180,fA],p [bm,c,z,g,b3,e,ch,b9,q,hM,bx,x,ev,J,jF,B9,qY] [4,cJ,dw,3187883316,4047554180,bt,dP,dP,1750557072,504301333,dB,qr,2217926404,hT,4189637440,3989435460,fA],p [bm,c,z,g,d,bz,e,ch,r,b9,hM,bx,x,J,hA,qY,w2] [8,rb,yQ,10811619440,8095108360,2217926404,80000,200345200,934738664,-2017581204,1563084267,xv,13327913696,2145068936,116237440,1345737136,10597201284],p [bm,c,z,b3,e,cj,D,cL,b9,dh,q,ce,bx,db,x,d8,M3] [4,cJ,dw,eF,bt,3677022068,1502445780,84149510,753311530,1668956662,9396063540,1344488827,dB,dP,5161511068,3085502266,1130238232],p [bm,c,z,g,b0,b3,e,ch,cj,b9,dh,q,ce,bx,x,d8,M9] [4,cJ,dw,674100852,200201980,eF,bt,dP,hT,dP,837927488,5102267024,543108027,dB,6463754868,3055853892,fA],p [bm,c,z,b0,b3,e,i,b9,q,ce,bx,A,lK,js,eX,x,BL] [12,i0,el,3103281116,fs,bA,yq,4676371236,14003378088,2530877481,eh,x3,1558818536,9038382748,150258900,7850206680,7423419048],p [bm,c,z,g,d,bz,b3,e,i,b9,q,hM,bx,A,eX,x,w2] [8,rb,yQ,11011964640,9982322920,1416545604,116237440,80000,j2,-414819604,2270784536,962048667,xv,hT,dP,13327913696,10597201284],p [bm,c,z,g,d,b3,e,f,b9,bh,q,ce,bx,eX,bw,ew,J] [4,cJ,dw,5505982320,1458761032,eF,bt,fA,1558790412,3532400428,4667792696,843625827,dB,fL,-7465644864,1057927412,j2],p [bm,c,z,g,d,bz,b3,e,i,b9,q,hM,bx,A,iD,x,w2] [8,rb,yQ,15018868640,13989226920,yI,116237440,80000,j2,-1416545604,267332536,1713343167,xv,hT,dP,15331365696,13602379284],p [bm,c,z,b0,b3,e,i,D,cL,b9,q,ce,bx,A,hB,hL,hC] [12,i0,el,7909964604,fs,bA,yq,11857110680,11430323048,31543921332,22017186088,4033466481,eh,x3,yK,224795260,fy],p [bm,c,z,g,b0,b3,e,ch,U,bg,cL,b9,bh,q,bi,cV,db] [324,41401731852,17598070692,286359599888,89258578540,4707616320,3240000,5086072044,64562693568,33679406932,139399353208,404744267516,88069956412,377458283832,8086171356,68215018635,3027908556],p [bm,c,z,l,b0,bz,b3,e,i,b9,bh,q,bi,cV,A,js,eX] [4,cJ,dw,500901512,1294230128,1695063748,eF,bt,wt,1558790412,779409268,4667792696,dB,843625827,qk,y3,fL],p [bm,c,z,g,d,b3,e,f,i,U,b9,bh,dh,q,bi,cV,iD] [4,cJ,dw,5449780908,400833620,eF,bt,407281570,265586998,1887097608,-500863000,1444646310,1029826706,4667792696,dB,843625827,fL],p [bm,c,z,b0,b3,e,i,D,cL,b9,q,bi,cV,A,hB,hL,hC] [12,i0,el,7909964604,fs,bA,yq,11857110680,11430323048,31543921332,22017186088,eh,4033466481,x3,yK,224795260,fy],p [bm,c,z,g,b3,e,i,D,cL,b9,q,bi,cV,A,hB,hL,hC] [12,i0,el,7909964604,fs,bA,yq,19767075284,11430323048,31543921332,22017186088,eh,4033466481,x3,yK,224795260,fy],p [bm,z,g,d,l,b,o,e,h,i,bg,dX,b9,dc,cr,b2,ty] [60,h8,zl,rX,zZ,z7,wq,dq,gg,gP,zb,xV,w7,-46469131212,-7666987380,gT,zR],p [bm,z,g,d,l,b,o,e,h,i,bg,dX,b9,dc,cr,b2,tz] [60,h8,zl,rX,zZ,z7,wq,dq,gg,gP,zb,xV,w7,-46469131212,-7666987380,gT,zR]]
@[reducible] def c22:List FQ.C:=[p [bm,z,g,b0,b3,e,f,ch,i,bg,cL,b9,bh,dc,cr,b2,fF] [12,el,13041742750,1804581314,fs,bA,197161359,fy,1821444345,1203975374,3175686410,8623601656,4245828464,7661695812,-1533397476,eh,1629324081],p [bm,z,g,d,l,b,o,e,h,i,bg,dX,b9,bB,bC,b2,tA] [60,h8,zl,rX,zZ,z7,wq,dq,gg,gP,zb,xV,w7,-43913468752,rB,gT,zR],p [bm,g,d,b3,e,h,cL,b9,bB,bC,b2,dr,t,J,fV,x,tP] [12,6175393308,12021141660,fs,bA,fy,rJ,A9,9803848312,cJ,eh,r4,el,3217603404,jk,19991870544,h0],p [bm,d,b3,e,h,cL,b9,bB,bC,b2,dr,t,J,fV,x,AD,et] [60,78631888224,A2,dq,gg,9263300892,46316082600,73720814792,rB,gT,-5141442405,h8,36274074060,73326433908,99959352720,18526179924,gP],p [bm,g,d,b3,e,h,f,b9,bB,bC,b2,dr,t,J,x,AD,Dc] [12,16517946960,21284358180,fs,bA,fy,h0,A9,22154803672,cJ,eh,r4,el,jk,19991870544,A9,oO],p [bm,d,b3,e,h,f,b9,bB,bC,b2,dr,t,J,fV,x,AF,Dd] [12,21284526924,fs,bA,fy,h0,-84372,3628201888,cJ,eh,r4,el,jk,16518115704,19991954916,84372,9263385264],p [bm,d,b,o,e,h,f,b9,bB,bC,b2,dr,t,J,x,AE,js] [60,21690854664,132546612,1004327412,dq,gg,gP,2008232964,22158319088,rB,gT,-4639278699,h8,36274074060,54647175672,39286634436,41294867400],p [bm,g,d,b3,e,h,f,b9,bB,bC,b2,dr,t,J,x,AE,Dg] [24,33035893920,42568716360,348712320,240000,601035600,4037211408,-7254814812,-7252888360,rb,598975656,4388735001,1303560792,14509629624,39983741088,jk,oO],p [bm,d,b3,e,f,ch,D,b9,bB,bC,b2,dr,t,J,bw,ew,tQ] [12,27542481072,fs,bA,h0,fy,15574174692,12869430120,29367230872,cJ,eh,-1629324081,el,jk,4417695852,12568912320,31791603852],p [bm,z,g,b0,b3,e,f,ch,i,bg,cL,b9,bh,bB,bC,b2,tB] [12,el,13041742750,1804581314,fs,bA,197161359,fy,1821444345,1203975374,3175686410,8623601656,4245828464,8172828304,cJ,eh,1629324081],p [bm,z,g,d,b,e,h,B,i,bg,b8,cL,dX,b9,bh,ey,b2] [14,760410462,15385768368,7924836428,4595264058,140000,350604100,759823714,2355039988,1504564784,589592332,1485829963,2399339789,553585316,3055481257,1199371390,349402466],p [bU,c,j,l,br,b,w,ch,dW,bp,V,N,hD,y,b6,iM,b2] [2,d7,d3,1994507304,610943343,da,d4,oV,566571975,8806894,109954218,2630582534,wz,r9,d5,gZ,d1],p [bU,c,j,l,br,b,ch,dW,bp,V,N,hD,y,b6,iM,r,bM] [2,d7,d3,1994507304,610943343,da,oV,566571975,8806894,109954218,2630582534,wz,r9,d5,gZ,d4,d1],p [bU,c,j,l,br,b,w,dW,V,N,hD,dd,y,b6,di,iM,b2] [2,d7,d3,1968399192,353015390,da,d4,ye,367882171,2359600525,eg,270982009,Bl,d5,10930475,gZ,d1],p [bU,c,j,l,br,b,dW,V,N,hD,dd,y,b6,di,iM,r,bM] [2,d7,d3,1968399192,353015390,da,ye,367882171,2359600525,eg,270982009,Bl,d5,10930475,gZ,d4,d1],p [bU,c,j,g,d,b,w,bk,f,B,b7,V,y,b6,di,eH,b2] [12,jd,it,xx,zM,hQ,6768,wx,yX,yb,zY,qq,Bm,hS,gz,wM,hh],p [bU,c,j,g,d,b,bk,f,B,b7,V,y,b6,di,eH,r,bM] [12,jd,it,xx,zM,hQ,wx,yX,yb,zY,qq,Bm,hS,gz,wM,6768,hh],p [bU,c,j,I,d,l,b,w,bk,i,V,N,y,b6,A,fW,b2] [2,d7,d3,zC,l9,y5,da,d4,eg,xZ,t2,rG,gy,d5,xo,cS,d1],p [bU,c,j,I,d,l,b,bk,i,V,N,y,b6,A,fW,r,bM] [2,d7,d3,zC,l9,y5,da,eg,xZ,t2,rG,gy,d5,xo,cS,d4,d1],p [bU,c,j,g,d,l,b,w,bk,f,B,V,N,y,b6,fX,b2] [1,e6,ek,xs,yM,zt,fB,564,rS,dT,ep,ep,yB,o4,er,gA,ei],p [bU,c,j,g,d,l,b,bk,f,B,V,N,y,b6,fX,r,bM] [1,e6,ek,xs,yM,zt,fB,rS,dT,ep,ep,yB,o4,er,gA,564,ei],p [bU,c,j,l,bz,b,w,bH,i,bp,N,y,b6,A,fY,fZ,b2] [2,d7,d3,730080340,63996,da,d4,306590682,611838403,334262584,2108323270,gy,d5,533406359,392963772,cS,d1],p [bU,c,j,l,bz,b,bH,i,bp,N,y,b6,A,fY,fZ,r,bM] [2,d7,d3,730080340,63996,da,306590682,611838403,334262584,2108323270,gy,d5,533406359,392963772,cS,d4,d1],p [bU,c,j,I,d,l,br,b,w,bk,i,N,y,b6,A,b2,Mk] [2,d7,d3,1324061588,l9,1777941068,t2,da,d4,eg,ep,rG,gy,d5,iu,d1,cS],p [bU,c,j,d,l,br,b,w,bk,i,bp,N,y,b6,A,b2,Ml] [2,d7,d3,86405088,205957988,786023538,da,d4,eg,655008949,247921492,1846262094,gy,d5,576576905,d1,cS],p [bU,c,j,d,l,br,b,w,i,N,dd,y,b6,A,ds,b2,DF] [22,718105388,1233454948,4463583920,3265858632,11373395330,1844969148,12408,8568666645,20809043416,1595817058,-4973114256,187489038,7705914161,fQ,982623840,209597744],p [bU,c,j,d,l,br,b,w,bk,i,bp,N,y,b6,A,b2,Mm] [6,ee,dx,521212444,617873964,2620067794,fM,dI,io,2096025437,481767296,5538786282,-1356303888,dJ,1860729305,dH,gA],p [bU,c,j,d,l,br,b,w,bk,i,N,dd,y,b6,A,b2,DG] [12,jd,it,2005959480,3162817112,qq,hQ,6768,io,ik,12041107156,84454128,-2712607776,hS,rW,hh,gA],p [bU,c,j,g,d,b,bk,f,B,b7,V,y,b6,di,ds,r,bM] [300,9792346200,16819840200,45107593265,BF,25158670200,BE,11764806600,76492600500,BC,Bx,-66566617670,2556668700,249715346,3555384681,169200,13399416000],p [bU,c,j,d,l,br,b,w,i,N,dd,y,b6,A,eI,b2,DF] [10,ib,hi,1671632900,1806023190,5169725150,838622340,5640,3894848475,9619427095,921869275,-2260506480,hq,3502688255,39299577,hd,91699013],p [bU,c,j,I,d,l,br,b,w,bk,i,N,y,b6,A,b2,DG] [12,jd,it,84454128,2005959480,3331725368,qq,hQ,6768,io,ik,12125561284,-2712607776,hS,rW,hh,gA],p [bU,c,j,g,d,b,bk,f,B,b7,V,N,y,b6,eI,r,bM] [1,e6,ek,285417190,602222346,fB,916990130,dT,254975335,435059056,516972515,137139507,o4,er,gA,564,ei]]
@[reducible] def c23:List FQ.C:=[p [bU,c,j,l,br,b,w,ch,dW,bp,V,N,hD,bv,cN,iM,bf] [2,d7,d3,1994507304,610943343,da,d4,oV,566571975,8806894,109954218,2630582534,wz,r9,d5,gZ,d1],p [bU,c,j,l,br,b,w,dW,V,N,hD,dd,bv,cN,di,iM,bf] [2,d7,d3,1968399192,353015390,da,d4,ye,367882171,2359600525,eg,270982009,Bl,d5,10930475,gZ,d1],p [bU,c,j,g,d,b,w,bk,f,B,b7,V,bv,cN,di,eH,bf] [12,jd,it,xx,zM,hQ,6768,wx,yX,yb,zY,qq,Bm,hS,gz,wM,hh],p [bU,c,j,I,d,l,b,w,bk,i,V,N,bv,cN,A,fW,bf] [2,d7,d3,zC,l9,y5,da,d4,eg,xZ,t2,rG,gy,d5,xo,cS,d1],p [bU,c,j,g,d,l,b,w,bk,f,B,V,N,bv,cN,fX,bf] [1,e6,ek,xs,yM,zt,fB,564,rS,dT,ep,ep,yB,o4,er,gA,ei],p [bU,c,j,l,bz,b,w,bH,i,bp,N,bv,cN,A,fY,fZ,bf] [2,d7,d3,730080340,63996,da,d4,306590682,611838403,334262584,2108323270,gy,d5,533406359,392963772,cS,d1],p [bU,c,j,g,d,b,w,bk,f,B,b7,V,bv,cN,di,ds,bf] [300,9792346200,16819840200,45107593265,BF,25158670200,169200,BE,11764806600,76492600500,BC,Bx,-66566617670,2556668700,249715346,3555384681,13399416000],p [bU,c,j,g,d,b,w,bk,f,B,b7,V,N,bv,cN,eI,bf] [1,e6,ek,285417190,602222346,fB,564,916990130,dT,254975335,435059056,516972515,137139507,o4,er,gA,ei],p [bU,c,j,I,l,br,bz,b,w,ch,dW,V,N,bK,cO,iM,bf] [2,d7,d3,248452619,2509026330,353683830,wz,da,d4,oV,575378869,105550771,2892245494,451767076,d5,gZ,d1],p [bU,c,j,I,l,bz,b,w,bg,dW,V,N,bK,cO,di,iM,bf] [2,d7,d3,623997399,3330379970,148011200,da,d4,113985980,ye,196903201,3154576894,495488976,d5,10930475,gZ,d1],p [bU,c,j,g,d,b,w,bk,f,B,b7,V,bK,cO,di,eH,bf] [12,jd,it,xx,zM,hQ,6768,wx,yX,yb,zY,qq,5743998097,hS,gz,wM,hh],p [bU,c,j,I,d,l,b,w,bk,i,V,N,bK,cO,A,fW,bf] [2,d7,d3,zC,l9,y5,da,d4,eg,xZ,t2,rG,rZ,d5,xo,cS,d1],p [bU,c,j,g,d,l,b,w,bk,f,B,V,N,bK,cO,fX,bf] [1,e6,ek,xs,yM,zt,fB,564,rS,dT,ep,ep,yB,226050648,er,gA,ei],p [bU,c,j,d,l,br,b,w,bH,i,N,bK,cO,A,fY,fZ,bf] [2,d7,d3,l9,729952348,31998,da,d4,640917262,ep,2108259274,rZ,d5,iu,rS,cS,d1],p [bU,c,j,g,d,b,w,bk,f,B,b7,V,bK,cO,di,ds,bf] [300,9792346200,16819840200,45107593265,BF,25158670200,169200,BE,11764806600,76492600500,BC,Bx,66566617670,2556668700,249715346,3555384681,13399416000],p [bU,c,j,g,d,b,w,bk,f,B,b7,V,N,bK,cO,eI,bf] [1,e6,ek,285417190,602222346,fB,564,916990130,dT,254975335,435059056,516972515,137139507,226050648,er,gA,ei],p [bd,t,d,b0,jG,b,o,e,h,f,U,b8,r,D,dO,cG,lO] [1,ek,1295696813,185346682,661133846,83862241,7,564,cS,dT,ep,e6,1021633637,778966695,er,778969702,ei],p [bd,t,d,b,o,e,h,cj,i,U,b8,r,D,dO,cG,tJ,b1] [6,dx,t5,jU,iU,dI,dR,rP,f8,t1,ee,8774337206,je,dJ,fz,62578603,dH],p [bd,t,d,b,o,e,h,cj,i,U,b8,r,D,y,bi,cG,b1] [6,dx,t5,jU,iU,dI,dR,rP,f8,t1,ee,8774337206,je,fS,dJ,fz,dH],p [bd,t,d,b,o,e,h,cj,i,U,D,y,bi,cG,cg,cr,b1] [6,dx,t5,jU,iU,dI,dR,rP,f8,t1,je,fS,dJ,fz,8774337206,Bc,dH],p [bd,t,d,b,o,e,h,cj,i,U,D,y,bi,cG,bB,bC,b1] [6,dx,t5,jU,iU,dI,dR,rP,f8,t1,je,fS,dJ,fz,-8709054898,d7,dH],p [bd,t,d,b,o,e,h,cj,i,U,D,y,bi,cG,eY,ey,b1] [6,dx,t5,jU,iU,dI,dR,rP,f8,t1,je,fS,dJ,fz,8578490282,ee,dH],p [bd,d,b,e,h,cj,i,b8,r,D,tC,dv,d9,hN,hO,M,b1] [8,17540018968,1993165606,4512,209597744,5604301208,313728176,261129232,2160386588,8657193864,iU,6450832724,1103192570,303816093,68177832,448529072,357317760],p [bd,c,d,br,tD,b,e,h,f,B,bp,D,bb,q,eZ,cb,gu] [3,hu,5667959499,183223639,285156174,rA,gE,fQ,hW,192754054,2529663139,4866563224,fS,1706840763,gD,gF,gB],p [bd,c,t,I,l,b,o,e,h,f,D,q,dC,bf,bl,Mo,J] [2,d7,d3,780596714,3051184724,1607828030,1440103562,d4,52399436,78432044,777336676,1137893842,529947665,d5,d1,2998042952,1557939390],p [bd,c,t,I,d,b,o,e,h,f,D,q,eW,bM,cx,qG,J] [6,ee,dx,5499258410,11832746492,jU,iU,dI,dR,f8,5170627664,3413681526,fS,dJ,dH,fz,ik],p [bd,c,t,I,d,b,o,e,h,U,q,eW,bM,cx,gq,et,Mu] [6,ee,dx,je,6662118828,jU,iU,dI,dR,5170627664,3413681526,fS,dJ,dH,496809494,f8,fz]]
@[reducible] def c24:List FQ.C:=[p [bI,c,g,d,l,bz,b,o,h,f,bg,r,bb,e,t,hP,eU,fT] [3,eM,hb,os,t9,tv,hn,hk,eo,fe,fP,1766095200,zz,dS,e2,lh,dV,lh],p [bI,c,g,d,l,bz,b,o,h,f,bg,r,bb,hv,iC,M,eV,fT] [3,eM,hb,os,t9,tv,hn,hk,eo,fe,fP,1766095200,zz,lh,dS,e2,dV,lh],p [bI,c,g,d,l,bz,b,o,h,f,bg,r,bb,Ak,iC,lE,cb,fT] [3,eM,hb,os,t9,tv,hn,hk,eo,fe,fP,1766095200,zz,lh,dS,e2,dV,lh],p [bI,g,d,l,bz,b,o,h,f,bg,b8,bb,t,BI,BJ,cg,Ao,fT] [3,hb,os,t9,tv,hn,hk,eo,fe,fP,eM,zz,59340975,dS,52051725,1896569700,dV,lh],p [bI,g,d,l,b,h,i,bg,DV,DW,dX,b9,bB,bC,b2,dr,e,t] [3,2919758100,307828500,249232300,2574004800,eo,fe,331109800,113890100,113890100,wv,-1682476500,-1853078200,cZ,dV,320824725,dS,e2],p [bG,c,I,d,l,bz,b3,h,f,bg,r,bu,bb,e,t,hP,eU,fT] [3,dp,fx,xd,lm,lD,f4,em,eQ,dA,xi,w3,jL,dk,df,li,dg,li],p [bG,c,I,d,l,bz,b3,h,f,bg,r,bu,bb,hv,iC,M,eV,fT] [3,dp,fx,xd,lm,lD,f4,em,eQ,dA,xi,w3,jL,li,dk,df,dg,li],p [bG,c,I,d,l,bz,b3,h,f,bg,r,bu,bb,Ak,iC,lE,cb,fT] [3,dp,fx,xd,lm,lD,f4,em,eQ,dA,xi,w3,jL,li,dk,df,dg,li],p [bG,I,d,l,bz,b3,h,f,bg,b8,bu,bb,e,t,BI,cg,Ao,fT] [3,fx,xd,lm,lD,f4,em,eQ,dA,dp,w3,jL,21478425,df,132771375,46827482400,dg,li],p [bn,t,d,b0,jG,b,e,h,bT,i,U,b4,b8,r,D,dO,cG,lO] [1,t3,2206883168,1082397550,646516383,tl,ro,25124448,1,rv,298539479,1,rn,15930866862,734455722,ts,734457686,rU],p [bn,t,I,d,bo,b,o,e,h,f,B,b4,b8,r,gx,dO,eb,lO] [20,fo,f5,fp,gh,iw,iv,fb,dm,fd,gf,fE,fa,rK,822398989,f7,iP,ff],p [bn,t,I,d,bo,b,o,e,h,f,B,b4,b8,r,gx,dO,eb,b1] [20,fo,f5,fp,gh,iw,iv,fb,dm,fd,gf,fE,fa,rK,1641586509,f7,iP,ff],p [bn,t,I,d,bo,b,o,e,h,f,B,b4,b8,r,y,bi,eb,b1] [20,fo,f5,fp,gh,iw,iv,fb,dm,fd,gf,fE,fa,rK,l0,f7,iP,ff],p [bn,t,I,d,bo,b,o,e,h,f,B,b4,y,bi,eb,cg,cr,b1] [20,fo,f5,fp,gh,iw,iv,fb,dm,fd,gf,fE,l0,f7,iP,rK,-300000000400,ff],p [bn,t,I,d,bo,b,o,e,h,f,B,b4,y,bi,eb,bB,bC,b1] [60,3118827480,44067343260,33270584208,4594648908,24836063244,24329885184,900000600000,rp,13077546240,44744611752,29604024384,6612328467,562522980,34198673292,-636114435584,fa,2457562560],p [bn,t,I,d,bo,b,o,e,h,f,B,b4,y,bi,eb,eY,ey,b1] [20,fo,f5,fp,gh,iw,iv,fb,dm,fd,gf,fE,l0,f7,iP,hX,fa,ff],p [bn,t,d,b0,b,e,f,bT,U,b4,b8,r,D,d9,e0,hO,bK,b1] [4,cm,9693320148,150575584,d6,cp,eG,f3,2636337372,f3,co,57847805960,5574160256,2535839576,3792039036,cn,683674463,ck],p [bn,t,d,b0,b,e,f,bT,U,b4,b8,r,D,d9,e0,jH,b5,b1] [4,cm,9693320148,150575584,d6,cp,eG,f3,2636337372,f3,co,57847805960,5574160256,2535839576,3792039036,571169867,cn,ck],p [bn,t,d,b0,b,e,f,bT,U,b4,b8,r,D,d9,e0,ce,bi,b1] [4,cm,9693320148,150575584,d6,cp,eG,f3,2636337372,f3,co,57847805960,5574160256,2535839576,3792039036,571169867,cn,ck],p [bn,c,d,b,o,e,h,f,i,U,r,D,bb,M,hP,eU,dL,bl] [2,h6,oA,ig,ie,h7,bZ,oG,oF,o9,y0,iV,gl,gQ,ht,gX,ht,hp],p [bn,c,d,b,o,e,h,f,i,U,r,D,bb,M,eU,dL,hP,bl] [2,h6,oA,ig,ie,h7,bZ,oG,oF,o9,y0,iV,gl,gQ,gX,ht,ht,hp],p [bn,c,d,b,o,e,h,f,i,U,r,D,bb,hv,cW,eV,dL,cx] [2,h6,oA,ig,ie,h7,bZ,oG,oF,o9,y0,iV,gl,ht,gQ,gX,ht,hp],p [bn,c,d,b,o,e,h,f,i,U,r,D,bb,cW,eV,dL,hv,cx] [2,h6,oA,ig,ie,h7,bZ,oG,oF,o9,y0,iV,gl,gQ,gX,ht,ht,hp]]
@[reducible] def c25:List FQ.C:=[p [bn,c,d,b,o,e,h,f,i,U,D,bb,q,cW,cb,dL,jx,cx] [2,h6,oA,ig,ie,h7,bZ,oG,oF,o9,iV,gl,1076097060,gQ,gX,ht,ht,hp],p [bn,c,l,bo,b,o,e,h,f,b4,r,D,lI,W,bv,M,lJ,b1] [4,co,8817980620,2159944938,3374358160,3340612956,cp,f3,eG,979276920,4126249596,oS,4296551526,-3139221858,1300132203,cm,cn,ck],p [bn,c,t,l,b,e,h,f,B,b4,r,D,ez,W,dC,bf,bl,BR] [4,co,cm,15274477084,6714971116,cp,f3,eG,9347650524,4095160428,12719352648,6278435840,3340612956,-7435773384,1300132203,cn,ck,8593103052],p [bn,c,t,I,d,b,o,e,h,cj,r,W,dC,bf,bl,x,et,tK] [20,fa,fo,f5,fp,iw,iv,fb,dm,14689153800,hX,r6,l0,f7,ff,fE,fd,iP],p [bn,c,t,d,b,o,e,h,f,r,D,W,dC,bf,bl,bw,dD,J] [20,fa,fo,25779309156,iw,iv,fb,dm,fd,hX,f5,r6,l0,f7,ff,-4821106292,r6,14689153800],p [bn,c,I,d,bo,b,o,e,h,f,B,b4,r,W,hw,M,b2,cq] [20,fa,f5,fp,gh,iw,iv,fb,dm,fd,gf,fE,hX,r6,l0,fo,f7,ff],p [bn,c,t,d,b,e,h,i,b4,r,ez,W,eW,bM,cx,Az,AA,x] [6,fC,fc,1673669596,4526794996,fD,gC,hZ,zq,2442043938,2238088595,-2835167559,563782885,eE,fw,6644822921,7619322538,3142923168],p [bn,c,t,I,d,b,o,e,h,cj,U,r,W,eW,bM,cx,et,tK] [20,fa,fo,f5,fp,iw,iv,fb,dm,4821145672,fE,hX,r6,l0,f7,ff,fd,iP],p [bn,c,I,d,b,e,bT,b4,D,bJ,W,bh,q,be,M,b5,dE,bs] [108,By,11305642720,97699488324,911120508,Bz,1405685868,22081294760,Bt,53341396224,Bw,19269923024,Bu,-25883623401,5613889464,1012541364,hZ,4423612608],p [bn,c,bo,b,e,i,W,q,be,M,b5,A,iE,ec,bs,gs,fG,x] [4,co,tp,d6,cp,wP,2109240270,6370674660,e1,cm,cn,zq,2486781134,bZ,ck,7911385152,10570959398,5974789874],p [bn,c,I,d,b,e,i,W,q,be,M,b5,A,ec,bs,d8,x,tL] [4,co,13057740532,qf,d6,cp,wP,4596021404,11344236928,e1,cm,cn,zq,bZ,ck,10119917648,qy,4093532424],p [bn,c,I,d,b,e,i,W,q,be,M,b5,A,gK,bs,d8,x,BW] [4,co,4870675684,qf,d6,cp,wP,2549255192,7250704504,e1,cm,cn,zq,2046766212,ck,3979619012,qy,bZ],p [bn,c,d,b,e,i,W,q,be,M,b5,A,gK,bs,d8,x,qM,BX] [12,iZ,24662038172,iN,i2,gG,7647765576,21752113512,-2617989765,ir,hV,iY,11010974320,im,11938857036,30255388708,1855741804,gC],p [bn,c,d,b,e,f,D,W,q,be,M,b5,ec,bs,d8,bw,dD,J] [4,co,18031302800,d6,cp,eG,13057740532,4596021404,11344236928,e1,cm,cn,bZ,ck,10119917648,-4596169524,4093532424,f9],p [bn,c,d,bo,b,e,i,r,W,be,M,b5,A,qM,gv,bs,x,dK] [16,240000000320,31645540608,927882716,134980816,240000160000,5875661520,978368648,-4793572564,3772672967,831687328,150006128,2388315856,1855733928,200995592,655350016,39721929800,29053303948],p [bn,c,I,d,b,e,i,D,bJ,W,q,be,M,b5,A,g3,g4,bs] [12,iZ,13266199412,4367950236,iN,i2,gG,25384713024,11979149864,31646358132,21832699168,-4125456705,ir,hV,iY,5798558400,y8,im],p [bn,c,t,I,d,b,e,bT,b4,D,bJ,W,bh,q,ce,bx,dE,b1] [108,By,5613889464,11305642720,97699488324,911120508,Bz,1405685868,22081294760,Bt,53341396224,Bw,19269923024,Bu,25883623401,1012541364,hZ,4423612608],p [bn,c,t,I,d,l,b,e,i,W,bh,q,ce,bx,A,gK,ec,b1] [12,iZ,ir,6652789028,6961448780,6452239072,iN,i2,gG,3668146564,7959238024,wH,xW,hV,iY,2160679624,gC,im],p [bn,c,t,d,b,e,i,D,bJ,bh,dh,q,ce,bx,A,ju,gv,b1] [12,iZ,ir,10589225273,iN,i2,gG,7928978431,dm,5120186782,2336562262,wH,xW,hV,iY,10078655,gC,im],p [bn,c,t,I,d,b,e,i,D,bJ,W,q,ce,bx,A,g3,g4,b1] [12,iZ,ir,13266199412,4367950236,iN,i2,gG,25384713024,11979149864,31646358132,21832699168,4125456705,hV,iY,5798558400,y8,im],p [bn,c,t,I,d,b,e,bT,b4,D,bJ,W,bh,q,bi,cV,dE,b1] [108,By,5613889464,11305642720,97699488324,911120508,Bz,1405685868,22081294760,Bt,53341396224,Bw,19269923024,Bu,1012541364,25883623401,hZ,4423612608],p [bn,c,t,I,d,l,b,e,i,W,bh,q,bi,cV,A,gK,ec,b1] [12,iZ,ir,6652789028,6961448780,6452239072,iN,i2,gG,3668146564,7959238024,wH,hV,xW,iY,2160679624,gC,im],p [bn,c,t,d,b,e,i,D,W,bh,dh,q,bi,cV,A,ju,gv,b1] [12,iZ,ir,10337980783,iN,i2,gG,7175244961,-1507466940,5371431272,2587806752,wH,hV,xW,iY,261323145,gC,im],p [bn,c,t,I,d,b,e,i,D,bJ,W,q,bi,cV,A,g3,g4,b1] [12,iZ,ir,13266199412,4367950236,iN,i2,gG,25384713024,11979149864,31646358132,21832699168,hV,4125456705,iY,5798558400,y8,im],p [bn,t,I,d,b,o,e,h,f,B,b4,bJ,W,bh,dc,cr,b2,cq] [14,727726412,11023297588,11136556534,2709328139,2591219925,210000140000,351742286,3051427456,3536402988,4606270216,740917494,-2383517734,3661087153,-210198026304,-210000000280,131255362,573431264],p [bn,t,I,d,b,o,e,h,f,B,b4,bJ,W,bh,bB,bC,b2,cq] [42,2183179236,33069892764,33409669602,8127984417,7773659775,630000420000,1055226858,9154282368,10609208964,13818810648,2222752482,-7150553202,10983261459,-420594078632,210000000280,393766086,1720293792],p [bn,t,I,d,b,o,e,h,f,B,b4,bJ,W,bh,eY,ey,b2,cq] [14,727726412,11023297588,11136556534,2709328139,2591219925,210000140000,351742286,3051427456,3536402988,4606270216,740917494,-2383517734,3661087153,198026024,210000000280,131255362,573431264]]
@[reducible] def c26:List FQ.C:=[p [bc,t,g,d,l,bo,b,o,e,h,f,b4,b8,r,gx,dO,eb,lO] [60,gj,gn,gk,gc,gi,oL,j3,dq,eA,g8,gd,gW,rR,2475354411,fN,oZ,fJ],p [bc,t,g,d,l,bo,b,o,e,h,f,b4,b8,r,gx,dO,eb,b1] [60,gj,gn,gk,gc,gi,oL,j3,dq,eA,g8,gd,gW,rR,4954075371,fN,oZ,fJ],p [bc,t,g,d,l,bo,b,o,e,h,f,b4,b8,r,y,bi,eb,b1] [60,gj,gn,gk,gc,gi,oL,j3,dq,eA,g8,gd,gW,rR,ta,fN,oZ,fJ],p [bc,t,g,d,l,bo,b,o,e,h,f,b4,y,bi,eb,cg,cr,b1] [60,gj,gn,gk,gc,gi,oL,j3,dq,eA,g8,gd,ta,fN,oZ,rR,-1846743420,fJ],p [bc,t,g,d,l,bo,b,o,e,h,f,b4,y,bi,eb,bB,bC,b1] [60,gj,gn,gk,gc,gi,oL,j3,dq,eA,g8,gd,ta,fN,oZ,-37403314352,t8,fJ],p [bc,t,g,d,l,bo,b,o,e,h,f,b4,y,bi,eb,eY,ey,b1] [60,gj,gn,gk,gc,gi,oL,j3,dq,eA,g8,gd,ta,fN,oZ,rO,gW,fJ],p [bc,t,g,d,b0,b,e,f,bT,U,b4,b8,dv,d9,e0,hO,bK,b1] [4,cA,4911141072,7916070004,3944639564,cB,bt,fO,gO,2639783164,gO,cd,2027700732,511596356,3787843148,cC,681226647,cz],p [bc,t,g,d,b0,b,e,f,bT,U,b4,b8,dv,d9,e0,jH,b5,b1] [4,cA,4911141072,7916070004,3944639564,cB,bt,fO,gO,2639783164,gO,cd,2027700732,511596356,3787843148,571481499,cC,cz],p [bc,t,g,d,b0,b,e,f,bT,U,b4,b8,dv,d9,e0,ce,bi,b1] [4,cA,4911141072,7916070004,3944639564,cB,bt,fO,gO,2639783164,gO,cd,2027700732,511596356,3787843148,571481499,cC,cz],p [bc,c,g,d,b,o,e,h,f,B,U,r,bb,M,hP,eU,dL,bl] [6,eB,ix,oa,gb,g9,e7,fI,dQ,rY,il,zU,eN,e5,fK,ej,fK,ef],p [bc,c,g,d,b,o,e,h,f,B,U,r,bb,M,eU,dL,hP,bl] [6,eB,ix,oa,gb,g9,e7,fI,dQ,rY,il,zU,eN,e5,ej,fK,fK,ef],p [bc,c,g,d,b,o,e,h,f,B,U,r,bb,hv,cW,eV,dL,cx] [6,eB,ix,oa,gb,g9,e7,fI,dQ,rY,il,zU,eN,fK,e5,ej,fK,ef],p [bc,c,g,d,b,o,e,h,f,B,U,r,bb,cW,eV,dL,hv,cx] [6,eB,ix,oa,gb,g9,e7,fI,dQ,rY,il,zU,eN,e5,ej,fK,fK,ef],p [bc,c,g,d,b,o,e,h,f,B,U,bb,q,cW,cb,dL,jx,cx] [6,eB,ix,oa,gb,g9,e7,fI,dQ,rY,il,eN,yi,e5,ej,fK,fK,ef],p [bc,c,g,d,b,o,e,h,f,bb,q,eZ,cb,dL,gu,bw,J,jx] [6,eB,ix,oa,gb,g9,e7,fI,dQ,eN,yi,e5,ej,fK,ef,il,ij,fK],p [bc,c,g,l,b,e,h,f,i,b4,r,ez,lI,W,bv,M,lJ,b1] [16,492464912,15006395220,3945593354,14294734984,160000,401944304,309471007,2373632705,2339233386,10248196524,7086498796,1505723262,-9425732182,2061212010,830125136,146326864,660992256],p [bc,c,t,g,l,b,o,e,h,f,b4,r,ez,W,dC,bf,bl,As] [36,re,rs,40770239548,12553081916,32105629808,115047812,q0,904374684,6036983352,eS,30006768576,15858336432,-24682060608,4652107999,oW,rm,6919564444],p [bc,c,t,g,d,b,o,e,h,f,b4,r,ez,W,dC,bf,bl,At] [24,738697368,1245187704,22995799060,12553081916,13035031928,4261059180,240000,602916456,4024655568,5882482784,7451430468,4295683330,-10178166114,2055315173,219490296,991488384,5847858634]]
@[reducible] def c27:List FQ.C:=[p [bc,c,g,d,l,b,e,h,f,i,b4,r,ez,W,hw,M,b2,cq] [20,t8,xr,y7,xI,x5,jX,gH,Ab,xO,yk,12057384024,th,w4,xF,rd,rr,tk],p [bc,c,t,g,d,l,b,e,h,f,i,b4,r,ez,W,eW,bM,cx] [20,t8,rd,xr,y7,xI,x5,jX,gH,Ab,xO,yk,12057384024,th,w4,xF,rr,tk],p [bc,c,g,b,e,W,dh,q,be,M,b5,dE,bs,x,iF,J,D4,tM] [200,6155811400,25467670500,1521717400,2000000,108963528780,70864987960,608927857400,6891072235,10376564200,1829085800,21792705756,8262403200,334245440200,358729907208,646594826456,16768401956,973374388580],p [bc,c,g,d,bo,b,e,r,W,be,M,b5,dE,bs,x,iF,J,Io] [4,cd,5020793124,7086498796,10045125048,cB,bt,16934572376,-9542694668,-1375370107,cA,cC,gO,cz,6684908804,1137973440,4212327512,18153869464],p [bc,c,g,b,e,bJ,W,q,be,M,b5,dE,bs,x,iF,J,AS,e9] [12,eD,5985444640,e8,bA,9076934732,25833524388,rw,-4126110321,cK,cI,dl,cD,20054726412,3413920320,12636982536,rH,5971307808],p [bc,c,b,e,D,q,be,M,b5,dE,bs,x,iF,J,ev,tN,AS,ea] [4,cd,cB,bt,4521901544,2150816960,-1375370107,cA,cC,gO,cz,2163007260,1137973440,4212327512,9542694668,8611174796,gH,11608400340],p [bc,c,g,b0,b,e,bJ,W,q,be,M,b5,dE,bs,x,J,D6,D7] [12,eD,8810499124,341077956,e8,bA,7200191448,22159554284,21970793656,-2229487921,cK,cI,od,cD,19713648456,7705764296,gY,7705764296],p [bc,c,b,e,bT,cj,D,bJ,W,dh,q,be,M,b5,dE,bs,x,d8] [12,eD,e8,bA,gY,7705764296,601127740,616175696,2597169268,2826513520,20488140712,w6,cK,cI,od,cD,19453598672,10152953336],p [bc,c,g,b,e,bT,W,q,be,M,b5,bs,x,iG,ev,J,ea,tM] [4,cd,2682468188,cB,bt,gO,gO,2351789112,350357769,cA,cC,cz,6684908804,fO,2740269240,1599689536,3971430440,3687357072],p [bc,c,g,b,e,bJ,W,q,be,M,b5,bs,x,iG,ev,J,AX,ea] [12,eD,z9,e8,bA,h3,zQ,11616471352,r5,cK,cI,cD,20054726412,eO,eS,4799068608,dl,ri],p [bc,c,g,d,bo,b,e,bT,r,W,be,M,b5,bs,x,iG,J,dK] [1,oU,1355684357,992857610,342533655,qt,f2,j6,97120032,-317412136,173222856,qj,qC,q5,1671227201,ow,399922384,1264372923],p [bc,c,g,d,b,e,bT,cj,W,dh,q,be,M,b5,bs,x,iG,d8] [20,t8,2350269724,1420366840,152171740,jX,gH,7998447680,gH,3687357072,26508373848,-2857407495,rd,rr,tk,33424544020,3353879640,17388703272],p [bc,c,b,e,i,bJ,W,q,be,M,b5,A,ec,bs,ev,x,hy,Iq] [6,eB,qa,e7,2205931044,2488145600,9664141724,12601926488,-2003545613,e5,ej,1199767152,75364557,ef,5796689656,10027363206,2776544090,1446059354],p [bc,c,g,b,e,i,W,q,be,M,b5,A,gK,iE,ec,bs,x,AS] [4,cd,1430447832,cB,bt,fr,rh,qc,fm,cA,cC,fR,883515528,2488145600,cw,cz,4196763204,2654020880],p [bc,c,g,d,bo,b,e,i,W,q,M,b5,A,iE,ec,bs,x,dK] [2,qp,1717789896,1444323744,745050622,15217174,i4,lv,28075496,1131559472,rc,rq,399922384,521910928,j6,tj,2820543474,1745879454],p [bc,c,g,d,b,e,f,W,bh,q,be,M,b5,ec,bs,bw,dD,J] [4,cd,5523223504,x2,cB,bt,fO,rh,3371661128,qc,fm,cA,cC,cw,cz,-6801735708,717640248,ia],p [bc,c,g,d,bo,b,e,i,W,q,be,M,b5,A,gv,x,bs,dK] [4,cd,7532945024,6986012720,yV,cB,bt,fr,-968190316,214436328,768255981,cA,cC,fR,cw,7689769564,cz,6564782832],p [bc,c,g,l,b,e,i,D,bJ,W,q,be,M,b5,A,g3,g4,bs] [12,eD,tf,tu,e8,bA,ij,xA,rg,rL,rw,-4126110321,cK,cI,oK,t7,dl,cD],p [bc,c,t,g,b0,b,e,bT,U,b4,bJ,W,bh,q,ce,bx,dE,b1] [108,3324138156,5603344668,98867365484,22968074548,821727396,1080000,1706960160,16678104000,17557924888,43521889504,Bs,30822108568,123475546392,23479311609,987706332,dQ,4461697728],p [bc,c,t,g,l,bo,b,e,i,W,bh,q,ce,bx,A,iE,ec,b1] [4,cd,cA,2313963360,1987845492,iz,cB,bt,fr,rh,1767031056,qc,hs,cC,fR,x2,cw,cz],p [bc,c,t,g,d,bo,b,e,i,bJ,W,q,ce,bx,A,gv,x,b1] [4,cd,cA,5344684080,421229888,yV,cB,bt,fr,2188260944,t6,qc,hs,cC,fR,cw,7689769564,cz],p [bc,c,t,g,l,b,e,i,D,bJ,W,q,ce,bx,A,g3,g4,b1] [12,eD,cK,tf,tu,e8,bA,ij,xA,rg,rL,rw,yH,cI,oK,t7,dl,cD],p [bc,c,t,g,b0,b,e,bT,U,b4,bJ,W,bh,q,bi,cV,dE,b1] [108,3324138156,5603344668,98867365484,22968074548,821727396,1080000,1706960160,16678104000,17557924888,43521889504,Bs,30822108568,123475546392,987706332,23479311609,dQ,4461697728],p [bc,c,t,g,l,bo,b,e,i,W,bh,q,bi,cV,A,iE,ec,b1] [4,cd,cA,2313963360,1987845492,iz,cB,bt,fr,rh,1767031056,qc,cC,hs,fR,x2,cw,cz],p [bc,c,t,g,d,bo,b,e,i,bJ,W,q,bi,cV,A,gv,x,b1] [4,cd,cA,5344684080,421229888,yV,cB,bt,fr,2188260944,t6,qc,cC,hs,fR,cw,7689769564,cz],p [bc,c,t,g,l,b,e,i,D,bJ,W,q,bi,cV,A,g3,g4,b1] [12,eD,cK,tf,tu,e8,bA,ij,xA,rg,rL,rw,cI,yH,oK,t7,dl,cD],p [bc,c,t,l,b0,b,e,i,D,bJ,W,q,bi,cV,A,g3,g4,b1] [12,eD,cK,tu,tf,e8,bA,ij,13279306184,rg,rL,rw,cI,yH,oK,t7,dl,cD],p [bc,t,g,d,l,b,e,h,f,i,b4,ez,W,dc,cr,b2,cq,ty] [20,rd,xr,y7,xI,x5,jX,gH,Ab,xO,yk,th,w4,-12672965164,-615581140,rr,tk,xF],p [bc,g,d,l,b,e,h,f,i,b4,ez,W,dc,cr,b2,cq,tz,M] [20,xr,y7,xI,x5,jX,gH,Ab,xO,yk,th,w4,-12672965164,-615581140,rr,tk,xF,rd],p [bc,t,g,b0,b,e,bT,U,b4,bJ,W,bh,dc,cr,b2,cq,fF,dE] [108,5603344668,98867365484,22968074548,821727396,1080000,1706960160,16678104000,17557924888,43521889504,Bs,30822108568,120151408236,-3324138156,987706332,4461697728,23479311609,dQ],p [bc,t,g,l,bo,b,e,i,W,bh,dc,cr,b2,cq,fF,A,iE,ec] [4,cA,2313963360,1987845492,iz,cB,bt,fr,rh,1767031056,4467841988,-123116228,cC,cz,hs,fR,x2,cw],p [bc,t,g,d,b,e,i,U,W,bh,dh,dc,cr,b2,cq,fF,A,gv] [4,cA,5810444016,iz,cB,bt,1211276666,518688060,-502430380,1792770376,861250504,4467841988,-123116228,cC,cz,hs,540500738,cw]]
@[reducible] def c28:List FQ.C:=[p [bc,t,g,l,b,e,i,D,bJ,W,dc,cr,b2,cq,fF,A,g3,g4] [12,cK,tf,tu,e8,bA,ij,xA,rg,rL,21442412044,-369348684,cI,cD,yH,oK,t7,dl],p [bc,t,g,d,l,b,e,h,f,i,b4,ez,W,bB,bC,b2,cq,tA] [60,gj,58532566968,9034339572,6890927952,49088086404,dq,eA,2854454946,7207183974,9901417644,j3,-34217203236,-37403314352,t8,fN,fJ,ta],p [bc,d,b,o,e,h,W,bB,bC,b2,cq,dr,M,fV,x,J,tL,et] [12,16611827340,1640526060,1549223016,bA,dl,3098361660,12402941744,cd,cI,cD,-336916533,cK,iW,13857834348,eS,3098361660,eO],p [bc,g,d,b,e,h,f,W,bB,bC,b2,cq,dr,M,x,J,tL,Dc] [12,iW,21259496388,e8,bA,dl,eO,zQ,21698279840,cd,cI,cD,r5,cK,20054726412,eS,zQ,j3],p [bc,d,b,e,h,f,W,bB,bC,b2,cq,dr,M,fV,x,J,qM,Dd] [12,21259665132,e8,bA,dl,eO,-84372,6206049680,cd,cI,cD,r5,cK,16569839256,20054810784,eS,84372,7746199452],p [bc,g,d,b,e,h,f,W,bB,bC,b2,cq,dr,M,x,J,Df,iE] [12,359146784,5048972660,e8,bA,dl,eO,-359231156,5487756112,cd,cI,cD,r5,cK,11949464548,eS,8464493020,th],p [bc,g,d,b,e,h,f,W,bB,bC,b2,cq,dr,M,x,J,Df,Dg] [6,ix,10629748194,qa,e7,fI,dQ,-2205931044,-1308752876,qp,ej,ef,963972579,e5,10027363206,ij,2205931044,6078946398],p [bc,d,b,e,f,bT,D,W,bB,bC,b2,cq,dr,M,bw,dD,J,tQ] [12,25991029188,e8,bA,eO,dl,14076737868,11363529444,28933277312,cd,cI,cD,-1714444497,cK,5977988544,11062071216,eS,30344950152],p [bc,t,g,b0,b,e,f,bT,i,b4,bJ,W,bh,bB,bC,b2,cq,tB] [12,cK,13325077058,1143827290,e8,bA,594536787,dl,1417790997,1996047394,2943135226,7134816512,4228712932,8703310544,cd,cI,cD,1714444497],p [bc,t,g,d,b,e,h,f,i,b4,bJ,ez,W,bh,eY,ey,b2,cq] [14,726359494,15481313278,8038550720,5293651076,140000,351701266,1010585885,1337129863,2540028382,1256403557,2593565429,-1364383140,2620722679,226521148,430906798,128036006,578368224],p [bj,c,j,z,I,l,b0,br,bo,b,w,bT,V,N,y,b5,dE,bl] [18,rV,tr,ti,zH,wF,xf,y9,wo,rf,ry,rF,zp,xP,Bk,ol,f6,rT],p [bj,c,j,z,I,l,b0,br,bo,b,bT,V,N,y,b5,dE,r,b1] [18,rV,tr,ti,zH,wF,xf,y9,wo,rf,rF,zp,xP,Bk,ol,f6,ry,rT],p [bj,c,j,z,b0,b,w,B,b4,b7,V,N,dd,y,b5,dM,dE,bl] [108,xR,zj,yZ,13179054473,71406900,wN,22476539364,wD,10998544213,25977090204,Br,59074499733,Bg,zL,ln,cH,xN],p [bj,c,j,z,b0,b,B,b4,b7,V,N,dd,y,b5,dM,dE,r,b1] [108,xR,zj,yZ,13179054473,71406900,22476539364,wD,10998544213,25977090204,Br,59074499733,Bg,zL,ln,cH,wN,xN],p [bj,c,j,z,g,b,w,dt,bH,i,b7,y,b5,dM,A,hE,x,bl] [6,ci,bP,bN,z3,dy,bR,jh,h5,e3,87702744,o6,bQ,cl,fq,jj,x6,bF],p [bj,c,j,z,g,b,dt,bH,i,b7,y,b5,dM,A,hE,x,r,b1] [6,ci,bP,bN,z3,dy,jh,h5,e3,87702744,o6,bQ,cl,fq,jj,x6,bR,bF],p [bj,c,j,z,d,b,w,f,y,b5,dM,hE,bw,dD,J,cE,cM,bl] [6,ci,bP,bN,zr,dy,bR,cH,o6,bQ,cl,jj,ov,jh,hc,zS,wU,bF],p [bj,c,j,z,d,b,f,y,b5,dM,hE,bw,dD,J,cE,cM,r,b1] [6,ci,bP,bN,zr,dy,cH,o6,bQ,cl,jj,ov,jh,hc,zS,wU,bR,bF],p [bj,c,j,z,I,d,br,b,w,dt,i,V,N,y,b5,A,tR,bl] [2,bL,cc,ca,yv,jf,xQ,cf,bX,j5,z8,xK,y4,eL,bW,xg,cv,bY],p [bj,c,j,z,I,d,br,b,dt,i,V,N,y,b5,A,tR,r,b1] [2,bL,cc,ca,yv,jf,xQ,cf,j5,z8,xK,y4,eL,bW,xg,cv,bX,bY],p [bj,c,j,z,g,d,b,w,dt,bH,i,N,y,b5,A,hF,x,bl] [2,bL,cc,ca,yw,Ae,cf,bX,jl,dj,gm,jn,eL,bW,ha,cv,yA,bY],p [bj,c,j,z,g,d,b,dt,bH,i,N,y,b5,A,hF,x,r,b1] [2,bL,cc,ca,yw,Ae,cf,jl,dj,gm,jn,eL,bW,ha,cv,yA,bX,bY],p [bj,c,j,z,d,b,w,f,y,b5,hF,bw,dD,J,cE,cM,es,bl] [2,bL,cc,ca,j4,cf,bX,de,eL,bW,cv,dU,jl,dj,j8,yu,jn,bY],p [bj,c,j,z,d,b,f,y,b5,hF,bw,dD,J,cE,cM,es,r,b1] [2,bL,cc,ca,j4,cf,de,eL,bW,cv,dU,jl,dj,j8,yu,jn,bX,bY],p [bj,c,j,z,d,b,w,f,i,U,b4,b7,N,y,b5,iH,tS,bl] [4,iB,i5,i3,ze,oP,ip,yT,xH,97429346,zT,yE,yY,Bb,i9,yn,cl,iy],p [bj,c,j,z,d,b,f,i,U,b4,b7,N,y,b5,iH,tS,r,b1] [4,iB,i5,i3,ze,oP,yT,xH,97429346,zT,yE,yY,Bb,i9,yn,cl,ip,iy],p [bj,c,j,z,b,w,dt,bH,i,y,b5,A,g5,x,bl,iI,iJ,qH] [122,28421910682,6292534178,5573523518,80663350,16169912208,142146765280,159409121596,45290493893,-41944758799,825368430,24851856951,1776834566,336582933732,2694781994,28896910880,491844282,104364825130],p [bj,c,j,z,b,w,dt,i,b7,y,b5,A,g5,x,bl,iI,iJ,AG] [254,59173486174,13100849846,11603893226,167938450,33665227056,505006047840,94293323351,318818243192,-152659219793,1718390010,51740751357,6312575598,381936389332,5610447758,216958278320,6250532246,62335134742],p [bj,c,j,z,g,b,w,dt,bH,i,bp,y,b5,A,g5,x,bl,qZ] [2,bL,cc,ca,1650426115,cf,bX,2007754000,491151444,496544972,491844282,-586831234,bW,161485350,cv,dU,bY,231829220],p [bj,c,j,z,g,d,b,w,bH,i,y,b5,dM,A,g5,x,bl,r2] [54,12580189974,2785220046,2466969426,45565382105,55442629614,35703450,7157174256,26540884602,20046612051,1221465682,365327010,401550800,11000002257,en,148979331324,1192772358,53973231060],p [bj,c,j,z,g,d,b,dt,bH,i,y,b5,dM,A,g5,x,r,b1] [30,ls,jS,jO,24814349030,9811871040,jW,l6,14744935890,11137006695,ra,jZ,l2,6111112365,ld,lx,lf,lq],p [bj,c,j,z,d,b,w,f,y,b5,dM,g5,bw,dD,J,cE,cM,bl] [30,ls,jS,jO,ys,jW,lf,z6,ra,jZ,l2,ld,lx,l6,xG,yz,zF,lq]]
@[reducible] def c29:List FQ.C:=[p [bj,c,j,z,d,b,f,y,b5,dM,g5,bw,dD,J,cE,cM,r,b1] [30,ls,jS,jO,ys,jW,z6,ra,jZ,l2,ld,lx,l6,xG,yz,zF,lf,lq],p [bj,c,j,z,g,d,b,w,dt,bH,i,N,y,b5,A,hG,x,bl] [2,bL,cc,ca,wI,jf,cf,bX,iX,Ag,gm,j9,eL,bW,ha,cv,z2,bY],p [bj,c,j,z,g,d,b,dt,bH,i,N,y,b5,A,hG,x,r,b1] [2,bL,cc,ca,wI,jf,cf,iX,Ag,gm,j9,eL,bW,ha,cv,z2,bX,bY],p [bj,c,j,z,d,b,w,f,y,b5,hG,bw,dD,J,cE,cM,es,bl] [2,bL,cc,ca,j4,cf,bX,de,eL,bW,cv,dU,iX,dj,j8,t0,j9,bY],p [bj,c,j,z,d,b,f,y,b5,hG,bw,dD,J,cE,cM,es,r,b1] [2,bL,cc,ca,j4,cf,de,eL,bW,cv,dU,iX,dj,j8,t0,j9,bX,bY],p [bj,c,j,z,I,l,b0,br,bo,b,w,bT,V,N,bv,bx,dE,b1] [18,rV,tr,ti,zH,wF,xf,y9,wo,rf,ry,rF,zp,xP,Bk,ol,f6,rT],p [bj,c,j,z,b0,b,w,B,b4,b7,V,N,dd,bv,bx,dM,dE,b1] [108,xR,zj,yZ,13179054473,71406900,wN,22476539364,wD,10998544213,25977090204,Br,59074499733,Bg,zL,ln,cH,xN],p [bj,c,j,z,g,b,w,dt,bH,i,b7,bv,bx,dM,A,hE,x,b1] [6,ci,bP,bN,z3,dy,bR,jh,h5,e3,87702744,o6,bQ,cl,fq,jj,x6,bF],p [bj,c,j,z,d,b,w,f,bv,bx,dM,hE,bw,dD,J,cE,cM,b1] [6,ci,bP,bN,zr,dy,bR,cH,o6,bQ,cl,jj,ov,jh,hc,zS,wU,bF],p [bj,c,j,z,I,d,br,b,w,dt,i,V,N,bv,bx,A,tR,b1] [2,bL,cc,ca,yv,jf,xQ,cf,bX,j5,z8,xK,y4,eL,bW,xg,cv,bY],p [bj,c,j,z,g,d,b,w,dt,bH,i,N,bv,bx,A,hF,x,b1] [2,bL,cc,ca,yw,Ae,cf,bX,jl,dj,gm,jn,eL,bW,ha,cv,yA,bY],p [bj,c,j,z,d,b,w,f,bv,bx,hF,bw,dD,J,cE,cM,es,b1] [2,bL,cc,ca,j4,cf,bX,de,eL,bW,cv,dU,jl,dj,j8,yu,jn,bY],p [bj,c,j,z,d,b,w,f,i,U,b4,b7,N,bv,bx,iH,tS,b1] [4,iB,i5,i3,ze,oP,ip,yT,xH,97429346,zT,yE,yY,Bb,i9,yn,cl,iy],p [bj,c,j,z,g,d,b,w,dt,bH,i,bv,bx,dM,A,g5,x,b1] [30,ls,jS,jO,24814349030,9811871040,jW,lf,l6,14744935890,11137006695,ra,jZ,l2,6111112365,ld,lx,lq],p [bj,c,j,z,d,b,w,f,bv,bx,dM,g5,bw,dD,J,cE,cM,b1] [30,ls,jS,jO,ys,jW,lf,z6,ra,jZ,l2,ld,lx,l6,xG,yz,zF,lq],p [bj,c,j,z,g,d,b,w,dt,bH,i,N,bv,bx,A,hG,x,b1] [2,bL,cc,ca,wI,jf,cf,bX,iX,Ag,gm,j9,eL,bW,ha,cv,z2,bY],p [bj,c,j,z,d,b,w,f,bv,bx,hG,bw,dD,J,cE,cM,es,b1] [2,bL,cc,ca,j4,cf,bX,de,eL,bW,cv,dU,iX,dj,j8,t0,j9,bY],p [bj,c,j,z,I,l,b0,br,bo,b,w,bT,V,N,bK,bi,dE,b1] [18,rV,tr,ti,zH,wF,xf,y9,wo,rf,ry,rF,zp,xP,4744869899,ol,f6,rT],p [bj,c,j,z,b0,b,w,B,b7,V,N,IG,dd,bK,bi,dM,dE,b1] [108,xR,zj,yZ,19955224223,71406900,wN,36028878864,4222374463,53081769204,83808762777,wD,52298329983,30742938106,zL,ln,cH,xN],p [bj,c,j,z,g,b,w,dt,bH,i,b7,bK,bi,dM,A,hE,x,b1] [6,ci,bP,bN,z3,dy,bR,jh,h5,e3,87702744,3044049997,bQ,cl,fq,jj,x6,bF],p [bj,c,j,z,d,b,w,f,bK,bi,dM,hE,bw,dD,J,cE,cM,b1] [6,ci,bP,bN,zr,dy,bR,cH,3044049997,bQ,cl,jj,ov,jh,hc,zS,wU,bF],p [bj,c,j,z,I,d,br,b,w,dt,i,V,N,bK,bi,A,tR,b1] [2,bL,cc,ca,yv,jf,xQ,cf,bX,j5,z8,xK,y4,t4,bW,xg,cv,bY],p [bj,c,j,z,g,d,b,w,dt,bH,i,N,bK,bi,A,hF,x,b1] [2,bL,cc,ca,yw,Ae,cf,bX,jl,dj,gm,jn,t4,bW,ha,cv,yA,bY],p [bj,c,j,z,d,b,w,f,bK,bi,hF,bw,dD,J,cE,cM,es,b1] [2,bL,cc,ca,j4,cf,bX,de,t4,bW,cv,dU,jl,dj,j8,yu,jn,bY],p [bj,c,j,z,d,b,w,f,i,U,b4,b7,N,bK,bi,iH,tS,b1] [4,iB,i5,i3,ze,oP,ip,yT,xH,97429346,zT,yE,yY,1057747858,i9,yn,cl,iy],p [bj,c,j,z,g,d,b,w,dt,bH,i,bK,bi,dM,A,g5,x,b1] [30,ls,jS,jO,24814349030,9811871040,jW,lf,l6,14744935890,11137006695,7817194325,jZ,l2,6111112365,ld,lx,lq],p [bj,c,j,z,d,b,w,f,bK,bi,dM,g5,bw,dD,J,cE,cM,b1] [30,ls,jS,jO,ys,jW,lf,z6,7817194325,jZ,l2,ld,lx,l6,xG,yz,zF,lq],p [bj,c,j,z,g,d,b,w,dt,bH,i,N,bK,bi,A,hG,x,b1] [2,bL,cc,ca,wI,jf,cf,bX,iX,Ag,gm,j9,t4,bW,ha,cv,z2,bY],p [bj,c,j,z,d,b,w,f,bK,bi,hG,bw,dD,J,cE,cM,es,b1] [2,bL,cc,ca,j4,cf,bX,de,t4,bW,cv,dU,iX,dj,j8,t0,j9,bY],p [bj,c,j,g,d,b,o,w,f,bT,dZ,f1,t,bl,x,J,tU,iH] [4,iB,i5,5417425232,343082304,1220057120,1217412420,ip,qs,jI,1739093483,i9,i3,iy,6165856344,oT,7872623244,3986505472],p [bj,c,j,g,d,b,o,w,f,dZ,f1,t,bl,x,J,tU,iH,hF] [4,iB,i5,5266843682,1949285504,1019281720,1016637020,ip,qs,1739093483,i9,i3,iy,6968957944,oT,9478826444,3986505472,cl],p [bj,c,j,g,d,b,o,w,f,dZ,f1,t,bl,x,J,tU,iH,g5] [6,ci,bP,7900265523,2171020506,1779891830,1775924780,bR,cH,3047836412,bQ,bN,bF,9449559916,hc,15473085916,4724911958,en]]
@[reducible] def c30:List FQ.C:=[p [bj,c,j,g,d,b,o,w,f,dZ,f1,t,bl,x,J,tU,iH,hG] [12,2795597772,618937788,15800531046,2836225512,4061722160,4053788060,1590483168,2010357732,6221157449,81183780,548215428,xY,16891365832,8909605356,30444233332,9951762416,cQ],p [bj,c,j,g,b,w,cs,b7,dZ,f1,t,bl,x,qQ,gq,tK,dE,IN] [2,bL,cc,1294931842,cf,bX,4285617280,731948148,250969251,bW,ca,bY,4785804864,481057226,2165762198,j5,cl,ln],p [ba,t,bq,g,d,b,o,e,h,f,U,cs,b8,r,D,tV,cG,Dl] [1,hg,he,4032855742,3050776830,661177,2,gR,cv,f6,105473979,636993134,fu,982328759,2653402519,hm,742467115,h2],p [ba,t,bq,g,d,b,o,e,h,f,B,U,b8,r,tV,cG,tJ,bE] [6,bP,bN,eR,ob,ed,cy,bR,cQ,cH,7002511238,iR,ci,zX,bQ,hj,318496567,bF],p [ba,t,g,d,b,o,e,h,i,U,b8,r,D,y,fi,cG,f0,bE] [6,bP,17289588308,hR,ed,cy,bR,cQ,cH,fv,ci,zX,iA,r7,bQ,hj,bN,bF],p [ba,t,bq,g,d,b0,b,o,e,h,i,U,y,fi,cG,cg,cr,bE] [6,bP,bN,eR,hR,iA,ed,cy,bR,cQ,cH,fv,r7,bQ,hj,zX,-1397798886,bF],p [ba,t,bq,g,d,b0,b,o,e,h,i,U,y,fi,cG,bB,bC,bE] [6,bP,bN,eR,hR,iA,ed,cy,bR,cQ,cH,fv,r7,bQ,hj,-7976012128,bL,bF],p [ba,t,bq,g,d,b,o,e,h,i,U,D,y,fi,cG,eY,ey,bE] [6,bP,bN,17289588308,hR,ed,cy,bR,cQ,cH,fv,iA,r7,bQ,hj,tb,ci,bF],p [ba,bq,g,d,b,o,e,h,f,B,U,b8,r,hN,hI,M,bE,cG] [6,bN,eR,ob,ed,cy,bR,cQ,cH,7002511238,iR,ci,zX,318496567,bQ,bP,bF,hj],p [ba,c,bq,d,b,e,h,f,tC,d9,hN,hI,M,bE,x,q,J,IW] [1,fu,he,502862346,319154230,gR,cv,f6,318493055,1060960168,159246527,hm,hg,h2,1484904286,td,gm,636979080],p [ba,c,bq,g,d,b,e,h,f,d9,hI,bv,M,bE,x,q,J,IX] [2,bL,ca,1273972220,rN,cf,bX,cl,de,dj,bW,1,cc,bY,dU,rl,dj,cy],p [ba,c,bq,g,d,b,e,h,cj,i,tC,hN,hI,M,bE,q,Do,x] [1,fu,he,318489540,1139841426,159909460,gR,cv,ha,f6,159248285,79624142,hm,hg,h2,td,901715398,2121883366],p [ba,c,bq,g,d,b,e,h,f,B,U,hI,bv,M,bE,q,Do,Jb] [2,bL,ca,1273972220,rN,cf,bX,cl,de,4032818786,dU,bW,1,cc,bY,rl,dj,cy],p [ba,c,d,b,e,h,f,B,cs,bp,bu,q,eZ,jB,g6,iK,x,es] [1,fu,397374313,661175,gR,cv,f6,lp,7030,1379453223,-555802328,td,hg,he,hm,h2,2758876506,636986110],p [ba,c,g,l,b,o,e,h,f,bu,q,eZ,jB,g6,iK,qD,J,e9] [2,bL,2758906446,88000,1380782603,1379460253,bX,cl,de,1647301790,rl,cc,ca,bW,bY,bO,dj,584711627],p [ba,c,g,b,o,e,h,f,bH,bu,q,eZ,jB,g6,iK,x,J,ea] [3,698899443,1273965190,zy,lp,h9,en,hf,bO,w8,2206715856,gV,gS,h1,hl,5728656958,e3,3419524278],p [ba,c,g,d,b,e,h,cs,dW,bu,q,eZ,jB,g6,iK,x,gq,et] [1,fu,1379453223,397374313,661175,gR,cv,lp,gm,81183782,td,hg,he,hm,h2,2758876506,1379460253,f6],p [ba,c,g,d,b,e,h,f,bu,q,eZ,jB,g6,iK,bw,J,qE,Dr] [1,fu,636986110,1776834566,661175,gR,cv,f6,81183782,td,hg,he,hm,h2,2758876506,gm,gm,lp],p [ba,c,t,g,d,b,o,e,h,cj,i,q,eW,f0,cx,lX,qG,x] [6,ci,bP,2547930380,6839048556,ed,cy,bR,cQ,fv,cH,yS,r7,bN,bQ,bF,hj,iR],p [bm,c,g,d,l,bz,b3,e,h,f,bg,r,bu,bb,t,hP,eU,fT] [60,te,zW,29078047344,wW,xn,A2,dq,gg,gP,oj,yy,Bd,oO,h8,qu,gT,qu],p [bm,c,g,d,l,bz,b3,e,h,f,bg,r,bu,bb,hv,M,eV,fT] [60,te,zW,29078047344,wW,xn,A2,dq,gg,gP,oj,yy,Bd,oO,qu,h8,gT,qu],p [bm,c,g,d,l,bz,b3,e,h,f,bg,r,bu,bb,Ak,lE,cb,fT] [60,te,zW,29078047344,wW,xn,A2,dq,gg,gP,oj,yy,Bd,oO,qu,h8,gT,qu],p [bm,g,d,l,bz,b3,e,h,f,bH,bg,b8,bu,bb,BJ,cg,Ao,fT] [3,4127588127,1455041535,761330945,945675979,43589040,30000,75129450,504651426,1898613,zs,383349369,r4,1288682670,162945099,2321178225,74871957,387560970],p [bd,t,I,d,l,b,o,e,h,f,B,b4,b8,r,gx,dO,eb,lO] [10,hi,qv,qi,5373154336,qh,q6,5640,eg,ih,10198560762,fz,ib,zD,448402779,hq,fz,hd],p [bd,t,I,d,l,bo,b,o,e,h,f,b4,b8,r,gx,dO,eb,b1] [10,hi,qv,qi,jV,lb,qh,q6,5640,eg,ih,l5,ib,zD,895049979,hq,fz,hd],p [bd,t,I,d,l,bo,b,o,e,h,f,b4,b8,r,y,bi,eb,b1] [10,hi,qv,qi,jV,lb,qh,q6,5640,eg,ih,l5,ib,zD,ga,hq,fz,hd],p [bd,t,I,d,l,bo,b,o,e,h,f,b4,y,bi,eb,cg,cr,b1] [10,hi,qv,qi,jV,lb,qh,q6,5640,eg,ih,l5,ga,hq,fz,zD,Bh,hd],p [bd,t,I,d,l,bo,b,o,e,h,f,b4,y,bi,eb,bB,bC,b1] [30,1681984020,23369000850,15322336428,5920902246,10198560762,15123291594,12607424574,16920,785991540,1176480660,7789696950,3452150547,255666870,17988257712,-19560930874,ib,1339941600],p [bd,t,I,d,l,bo,b,o,e,h,f,b4,y,bi,eb,eY,ey,b1] [10,hi,qv,qi,jV,lb,qh,q6,5640,eg,ih,l5,ga,hq,fz,6302702598,ib,hd],p [bd,t,g,d,b,e,f,bT,U,b4,b8,D,dv,d9,e0,hO,bK,b1] [1,ek,73681372,1976008588,fB,564,dT,cS,700370541,cS,e6,1016712841,536305767,137865056,975530483,er,173018181,ei],p [bd,t,g,d,b,e,f,bT,U,b4,b8,D,dv,d9,e0,jH,b5,b1] [1,ek,73681372,1976008588,fB,564,dT,cS,700370541,cS,e6,1016712841,536305767,137865056,975530483,147451494,er,ei],p [bd,t,g,d,b,e,f,bT,U,b4,b8,D,dv,d9,e0,ce,bi,b1] [1,ek,73681372,1976008588,fB,564,dT,cS,700370541,cS,e6,1016712841,536305767,137865056,975530483,147451494,er,ei]]
@[reducible] def c31:List FQ.C:=[p [bd,c,d,b,o,e,h,cj,i,U,r,D,bb,M,hP,eU,dL,bl] [3,hu,oR,qx,qn,gE,fQ,oB,hW,oM,yL,oJ,fS,gD,gU,gF,gU,gB],p [bd,c,d,b,o,e,h,cj,i,U,r,D,bb,M,eU,dL,hP,bl] [3,hu,oR,qx,qn,gE,fQ,oB,hW,oM,yL,oJ,fS,gD,gF,gU,gU,gB],p [bd,c,d,b,o,e,h,cj,i,U,r,D,bb,hv,cW,eV,dL,cx] [3,hu,oR,qx,qn,gE,fQ,oB,hW,oM,yL,oJ,fS,gU,gD,gF,gU,gB],p [bd,c,d,b,o,e,h,cj,i,U,r,D,bb,cW,eV,dL,hv,cx] [3,hu,oR,qx,qn,gE,fQ,oB,hW,oM,yL,oJ,fS,gD,gF,gU,gU,gB],p [bd,c,d,b,o,e,h,cj,i,U,D,bb,q,cW,cb,dL,jx,cx] [3,hu,oR,qx,qn,gE,fQ,oB,hW,oM,oJ,fS,1706840763,gD,gF,gU,gU,gB],p [bd,c,l,b,o,e,h,f,b4,r,D,ez,lI,W,bv,M,lJ,b1] [6,ee,19505093955,8933504199,1771484005,dI,dR,f8,1557939390,6361044044,8003223565,3329423395,6448556213,-4887362785,1980141352,dx,dJ,dH],p [bd,c,t,I,d,b,e,h,f,B,b4,r,D,W,dC,bf,bl,Mn] [1,e6,ek,475787157,2074666543,fB,564,cS,dT,3541340991,1440103562,2311260203,303179538,-1440103562,-95052058,er,ei,2101237429],p [bd,c,t,I,d,b,o,e,h,cj,U,r,W,dC,bf,bl,et,tK] [10,ib,hi,qv,qi,qh,q6,5640,eg,7166765382,622931568,6302702598,wc,ga,hq,hd,ih,fz],p [bd,c,I,d,l,b,o,e,h,f,b4,r,ez,W,hw,M,b2,cq] [10,ib,11189187204,1707925222,jV,8440617452,802954604,5640,eg,ih,l5,6302702598,lb,wc,ga,hi,hq,hd],p [bd,c,t,l,b,o,e,h,i,b4,r,ez,W,eW,bM,cx,Az,AA] [36,1175081544,2018380824,9635462348,34798971536,213669956,20304,943189848,1411776792,8406451812,27897075624,15783130578,-24189582390,4576526179,306800244,1607929920,43825931598,39486476372],p [bd,c,b,e,bJ,W,q,be,M,b5,dN,bs,gs,fG,x,J,DH,Mv] [21,685464234,1761106914,11844,65697359659,213747376047,176653198799,-35306687358,1177388814,178966809,3331059414,937959120,98710957324,81758726779,36608945100,8049171843,12500701194,2780865336],p [bd,c,b,e,bJ,W,q,be,M,b5,dN,bs,gs,fG,x,J,Mw,hy] [24,783387696,2012693616,13536,17936634152,54986383116,51880955728,-10884561309,1345587216,204533496,f8,1071953280,37808315492,54150626852,41838794400,16342311360,393497100,25001402388],p [bd,c,d,bo,b,e,q,M,b5,dN,be,bs,gs,fG,x,J,DH,dK] [4,jN,12116293876,io,la,2256,2275787684,l1,lc,gz,804919995,jT,3639861140,4659762480,lr,2592552860,rC,8932467788],p [bd,c,b,e,bJ,W,q,be,M,b5,dN,bs,gs,DI,fG,x,J,hy] [3,hu,rA,gE,3029073469,9480216177,8550979241,-1766364048,gD,gF,fQ,gB,5758969324,196748550,7309886869,5229849300,1944414645,2780865336],p [bd,c,d,bo,b,e,q,M,b5,dN,be,bs,gs,DI,fG,x,J,dK] [4,jN,12116293876,io,la,2256,2275787684,l1,lc,gz,804919995,jT,3639861140,rC,4659762480,lr,2592552860,8932467788],p [bd,c,b,e,bT,D,bJ,W,q,be,M,b5,dN,bs,fG,x,J,ea] [2,d7,da,d4,oV,2609236208,920471338,2892245494,3240499478,r9,d3,d5,gZ,d1,1296276430,877329992,wE,3315446557],p [bd,c,b,e,bJ,W,q,be,M,b5,dN,bs,gs,fG,x,J,hy,Mx] [3,hu,rA,gE,3029073469,9480216177,8550979241,-1766364048,gD,gF,fQ,gB,5758969324,7309886869,5229849300,1550917545,2780865336,196748550],p [bd,c,b,e,D,bJ,W,q,be,M,b5,bs,fG,x,J,AX,My,ea] [3,hu,rA,gE,2998033952,661133867,1983401601,3029108497,-285156174,gD,gF,gB,l3,2231815348,l3,fQ,hW,6329093366]]
@[reducible] def c32:List FQ.C:=[p [bd,c,d,bo,b,e,bT,q,M,b5,be,bs,gs,Mz,fG,x,J,dK] [4,jN,3837182988,gz,la,2256,gz,2275787684,l1,lc,385724507,jT,3220665652,wY,5917348944,lr,2802150604,3902121932],p [bd,c,b,e,bT,D,W,dh,q,be,M,b5,dN,bs,J,DK,MF,dK] [812,26504617048,68096134008,457968,144156762328,1415545877200,409614341108,186705289876,2028034741572,130857047391,45525700808,6920049948,53091515756,36267752640,101608234780,175974107068,180522653160,4109072002812],p [bd,c,l,b,e,bT,D,W,dh,q,be,M,b5,dN,bs,d8,J,hy] [16,522258464,73419788756,1341795744,9024,rC,101312318356,1046651840,25810662652,114439105024,-30354636895,897058144,136355664,wY,714635520,36180874092,10894874240,106962001148],p [bd,c,g,b,e,bT,D,W,q,be,M,b5,dN,bs,d8,J,DK,dK] [248,8095006192,90005849852,20797834032,139872,31882898952,432334208800,44039865772,229178567952,50447288699,13904401232,2113512792,2431393364,11076850560,105104752816,168870550720,27816762252,648399722508],p [bd,c,l,b,e,D,W,dh,q,be,M,b5,dN,bs,d8,J,MG,hy] [16,522258464,86274027356,1341795744,9024,114166556956,784320440,30007965052,130703651824,-35798013445,897058144,136355664,wY,714635520,40902839292,10894874240,rC,130834158548],p [bd,c,I,d,b,e,W,q,be,M,b5,dN,bs,d8,J,dK,x,MH] [4,jN,5707751200,12116293876,la,2256,io,3323776404,673921405,l1,lc,gz,jT,2067890060,2067890060,8408473428,lr,rC],p [bd,c,I,d,b,e,bT,W,q,be,M,b5,bs,d8,J,dK,x,MI] [4,jN,6126946688,3837182988,la,2256,gz,gz,2485385428,359524789,l1,lc,jT,2906281036,3115878780,3797323060,lr,wY],p [bd,c,l,b,e,bT,cj,D,W,dh,q,be,M,b5,dN,bs,hy,DL] [8,261129232,6559165968,670897872,4512,131165700,5447437120,20505430768,523325920,6875185644,33098969784,-7639636345,448529072,68177832,78432044,357317760,23330272164,12060291364],p [bd,c,d,b,e,bT,U,W,q,be,M,b5,dN,bs,gq,dK,DL,MT] [4,jN,6935248726,la,2256,65582850,lr,261662960,2799113604,477172855,l1,lc,dT,jT,4249413840,5522828028,5970082600,3377529740],p [bd,c,I,d,b,e,bT,U,W,q,be,M,b5,dN,bs,gq,dK,MU] [4,jN,5970082600,6935248726,la,2256,65582850,lr,261662960,2799113604,477172855,l1,lc,dT,jT,4249413840,5522828028,2592552860],p [bd,c,bo,b,e,i,W,q,be,M,b5,A,iE,ec,bs,gs,fG,x] [2,d7,l9,da,d4,ep,1148963527,3435820896,gy,d3,d5,iu,1221292927,cS,d1,4000519244,5587104041,2265273273],p [bd,c,I,d,b,e,i,W,q,be,M,b5,A,ec,bs,d8,x,tL] [2,d7,6808396968,2442585854,da,d4,ep,2370256454,5878406750,gy,d3,d5,iu,cS,d1,5250463578,3486566200,2108259274],p [bd,c,I,d,b,e,i,W,q,be,M,b5,A,gK,bs,d8,x,BW] [2,d7,2591878420,2442585854,da,d4,ep,1316126817,3770147476,gy,d3,d5,iu,1054129637,d1,2088074667,3486566200,cS],p [bd,c,d,b,e,i,W,q,be,M,b5,A,gK,bs,d8,x,qM,BX] [6,ee,12511514402,fM,dI,l3,3948380451,11310442428,-1356303888,dx,dJ,rt,5754267331,dH,6264224001,13051577020,1019895340,fQ],p [bd,c,d,b,e,f,D,W,q,be,M,b5,ec,bs,d8,bw,dD,J] [1,e6,4625491411,fB,564,dT,3404198484,1185128227,2939203375,o4,ek,er,gA,ei,2625231789,-1660915384,1054129637,ep],p [bd,c,d,bo,b,e,i,r,W,be,M,b5,A,qM,gv,bs,x,dK] [16,522258464,32004153952,1019913340,1341795744,9024,6231757560,1208188184,-5155669460,3970553295,897058144,136355664,5604301208,2039778680,209597744,714635520,34124263160,30349454652],p [bd,c,I,l,b,e,i,D,bJ,W,q,be,M,b5,A,g3,g4,bs] [6,ee,A5,wg,fM,dI,l3,wp,zx,x7,11326247974,-2142295428,dx,dJ,rt,yd,dR,dH],p [bd,c,t,l,bo,b,e,bT,b4,bJ,W,bh,q,ce,bx,dN,b1,gs] [24,783387696,1345587216,61834476748,3027087068,2012693616,13536,393497100,5447437120,5685011283,10150487421,24556458507,11215655814,5421204912,204533496,f8,1071953280,25950189723],p [bd,c,t,I,d,b,e,bT,b4,D,bJ,W,q,ce,bx,dN,b1,d8] [18,587540772,1009190412,1046799382,29563833261,1509520212,10152,295122825,4085577840,27293517960,9646101322,26030209446,23717058182,4065903684,153400122,176472099,803964960,3495332190],p [bd,c,t,I,d,l,b,e,i,W,bh,q,ce,bx,A,gK,ec,b1] [2,d7,d3,1199828642,1050536076,2081632912,da,d4,ep,620101928,1392049778,2378097698,rZ,d5,iu,358104748,cS,d1],p [bd,c,t,d,b,e,i,D,bJ,bh,dh,q,ce,bx,A,ju,gv,b1] [12,jd,it,8841993157,hQ,6768,ik,3803575695,io,5444004164,2384300144,14268586188,2712607776,hS,rW,1516228991,dR,hh],p [bd,c,t,I,l,b,e,i,D,bJ,W,q,ce,bx,A,g3,g4,b1] [6,ee,dx,A5,wg,fM,dI,l3,wp,zx,x7,11326247974,2142295428,dJ,rt,yd,dR,dH],p [bd,c,t,I,d,b,e,bT,b4,D,bJ,W,bh,q,bi,cV,dN,b1] [6,ee,dx,3455895074,5194168167,fM,dI,98374275,wE,4437396400,2826996864,7511625752,1165110730,7128945574,dJ,1355301228,58824033,dH],p [bd,c,t,I,d,l,b,e,i,W,bh,q,bi,cV,A,gK,ec,b1] [2,d7,d3,1199828642,1050536076,2081632912,da,d4,ep,620101928,1392049778,2378097698,d5,rZ,iu,358104748,cS,d1],p [bd,c,t,d,b,e,i,D,bJ,bh,dh,q,bi,cV,A,ju,gv,b1] [12,jd,it,8841993157,hQ,6768,ik,3803575695,io,5444004164,2384300144,14268586188,hS,2712607776,rW,1516228991,dR,hh],p [bd,c,t,I,l,b,e,i,D,bJ,W,q,bi,cV,A,g3,g4,b1] [6,ee,dx,A5,wg,fM,dI,l3,wp,zx,x7,11326247974,dJ,2142295428,rt,yd,dR,dH],p [bd,t,I,d,l,b,o,e,h,f,b4,ez,W,dc,cr,b2,cq,ty] [10,hi,11189187204,1707925222,jV,8440617452,802954604,5640,eg,ih,l5,lb,wc,-6629114138,Bh,hq,hd,ga],p [bd,I,d,l,b,o,e,h,f,b4,ez,W,dc,cr,b2,cq,tz,M] [10,11189187204,1707925222,jV,8440617452,802954604,5640,eg,ih,l5,lb,wc,-6629114138,Bh,hq,hd,ga,hi],p [bd,t,I,d,b,e,bT,b4,D,bJ,W,bh,dc,cr,b2,cq,fF,dN] [6,dx,3455895074,5194168167,fM,dI,98374275,wE,4437396400,2826996864,7511625752,1165110730,6933098650,Bc,dJ,dH,1355301228,58824033],p [bd,t,I,d,l,b,e,i,W,bh,dc,cr,b2,cq,fF,A,gK,ec] [2,d3,1199828642,1050536076,2081632912,da,d4,ep,620101928,1392049778,2312815390,-65282308,d5,d1,rZ,iu,358104748,cS],p [bd,t,d,b,e,i,D,bJ,bh,dh,dc,cr,b2,cq,fF,A,ju,gv] [12,it,8841993157,hQ,6768,ik,3803575695,io,5444004164,2384300144,13876892340,-391693848,hS,hh,2712607776,rW,1516228991,dR],p [bd,t,I,l,b,e,i,D,bJ,W,dc,cr,b2,cq,fF,A,g3,g4] [6,dx,A5,wg,fM,dI,l3,wp,zx,x7,11130401050,Bc,dJ,dH,2142295428,rt,yd,dR]]
@[reducible] def c33:List FQ.C:=[p [bd,t,I,d,l,b,o,e,h,f,b4,ez,W,bB,bC,b2,cq,tA] [30,1681984020,33567561612,5123775666,5920902246,25321852356,2408863812,16920,785991540,1176480660,7789696950,10198560762,-17988257712,-19560930874,ib,255666870,1339941600,3452150547],p [bd,I,d,b,o,e,h,f,B,b4,bJ,bh,bB,bC,b2,cq,dr,M] [18,16295248558,13164812340,4390031058,2880510846,10152,471594924,705888396,6443177922,6821544144,2273848048,3258877068,753958538,ee,153400122,803964960,-270681621,1009190412],p [bd,t,I,d,b,e,bT,i,b4,D,bJ,W,bh,bB,bC,b2,cq,tB] [3,gD,1924027647,744127044,rA,gE,fQ,hW,iu,1414769749,923298157,2147955974,778635475,2244277775,e6,gF,gB,442354482],p [bd,t,I,d,l,bo,b,o,e,h,f,b4,W,bh,eY,ey,b2,cq] [1,ek,778966695,817602374,811079061,33094199,273966350,190104116,564,cS,dT,259656565,-292750764,383572283,16554607,e6,er,ei]]
@[reducible] def c34:List FQ.C:=[p [bn,c,I,d,bo,b,o,e,h,f,B,b4,r,bb,M,eU,cF,qI,bl] [20,fa,f5,fp,gh,q3,q1,fb,dm,fd,gf,fE,hX,q8,fo,f7,h4,h4,ff],p [bn,c,I,d,bo,b,o,e,h,f,B,b4,r,bb,cW,eV,cF,qJ,cx] [20,fa,f5,fp,gh,q3,q1,fb,dm,fd,gf,fE,hX,q8,fo,f7,h4,h4,ff],p [bn,c,I,d,bo,b,o,e,h,f,B,b4,r,bb,cW,cb,cF,lP,cx] [20,fa,f5,fp,gh,q3,q1,fb,dm,fd,gf,fE,hX,q8,fo,f7,h4,h4,ff],p [bn,c,I,d,bo,b,o,e,h,f,B,b4,r,bb,cW,cb,cF,jw,cx] [20,fa,f5,fp,gh,q3,q1,fb,dm,fd,gf,fE,638587164,q8,fo,f7,h4,h4,ff],p [bn,c,I,d,bo,b,o,e,h,f,B,b4,r,bb,lP,cW,cb,cF,cx] [20,fa,f5,fp,gh,q3,q1,fb,dm,fd,gf,fE,hX,q8,h4,fo,f7,h4,ff],p [bn,c,d,br,b,o,e,h,f,b4,dW,D,bb,eu,eJ,q,cb,cF,gu] [6,fC,9574052502,3187191195,1161140631,1110522825,fD,gC,hZ,1247530992,332076582,4406734326,598353581,101292785,fc,733229196,eE,fc,fw],p [bn,d,b,o,e,h,f,i,U,b8,D,bb,AL,cg,lU,g2,dL,jx,fh] [2,oA,ig,ie,h7,bZ,oG,oF,o9,h6,iV,gl,gQ,30220105852,hp,gX,893710849,625912429,eE],p [bn,d,br,b,o,e,h,f,dW,b8,D,bb,eu,cg,lU,g2,g0,BV,fh] [2,2870924406,534048805,ig,ie,h7,bZ,lj,tc,h6,iV,gl,518915203,30220105852,hp,gX,gQ,ck,eE],p [bc,c,g,d,l,bo,b,o,e,h,f,b4,r,bb,M,eU,cF,qI,bl] [60,gW,gn,gk,gc,gi,oi,oc,dq,eA,g8,gd,rO,op,gj,fN,hr,hr,fJ],p [bc,c,g,d,l,bo,b,o,e,h,f,b4,r,bb,cW,eV,cF,qJ,cx] [60,gW,gn,gk,gc,gi,oi,oc,dq,eA,g8,gd,rO,op,gj,fN,hr,hr,fJ]]
@[reducible] def c35:List FQ.C:=[p [bc,c,g,d,l,bo,b,o,e,h,f,b4,r,bb,cW,cb,cF,lP,cx] [60,gW,gn,gk,gc,gi,oi,oc,dq,eA,g8,gd,rO,op,gj,fN,hr,hr,fJ],p [bc,c,g,d,l,bo,b,o,e,h,f,b4,r,bb,cW,cb,cF,jw,cx] [60,gW,gn,gk,gc,gi,oi,oc,dq,eA,g8,gd,1954948836,op,gj,fN,hr,hr,fJ],p [bc,c,g,d,l,bo,b,o,e,h,f,b4,r,bb,lP,cW,cb,cF,cx] [60,gW,gn,gk,gc,gi,oi,oc,dq,eA,g8,gd,rO,op,hr,gj,fN,hr,fJ],p [bc,c,g,d,b,o,e,h,f,B,b4,bp,bb,eu,eJ,q,cb,cF,gu] [6,eB,5636233269,2862943149,gb,g9,e7,fI,dQ,1972303011,1245187704,2648601987,594539645,978952379,e5,735850032,ej,e5,ef],p [bc,g,d,b0,b,o,e,h,i,U,b8,bb,AL,cg,lU,g2,dL,jx,fh] [6,ix,3517674064,2463808430,gb,g9,e7,fI,dQ,oK,eB,eN,e5,845084262,ef,ej,2686815881,1879774763,164617722],p [bc,g,d,b,o,e,h,f,i,bp,b8,bb,eu,cg,lU,g2,g0,BV,fh] [12,10685749722,6971074002,2314359126,2223056082,bA,dl,542426091,1469901693,5883920790,eD,358954154,il,1690168524,cD,cI,cK,991488384,oW],p [bj,c,j,g,d,b,w,h,f,Di,f1,tT,t,bl,x,J,hE,Dj,IM] [2,bL,cc,2758906466,rN,cf,bX,cl,de,cy,bW,-636993139,ca,bY,dU,dj,cy,cy,yC],p [ba,t,bq,g,d,b,o,e,h,f,B,ct,b8,r,D,gx,tV,hH,Dl] [5,j7,j1,Af,lo,jY,j0,ji,iT,jo,lk,bO,iS,yh,l8,xC,jb,bO,iO],p [ba,t,bq,g,d,b,o,e,h,f,B,ct,b8,r,D,gx,tV,hH,bE] [5,j7,j1,Af,lo,jY,j0,ji,iT,jo,lk,bO,iS,yh,l8,xC,jb,bO,iO],p [ba,t,g,d,b0,b,o,e,h,f,B,ct,b8,r,y,fi,hH,f0,bE] [5,j7,6897266115,lo,l8,jY,j0,ji,iT,jo,lk,bO,iS,yh,yf,jb,bO,j1,iO],p [ba,t,bq,g,d,b0,b,o,e,h,f,B,ct,y,fi,hH,cg,cr,bE] [5,j7,j1,6897266115,lo,l8,jY,j0,ji,iT,jo,lk,bO,yf,jb,bO,yh,-1164832405,iO],p [ba,t,bq,g,d,b0,b,o,e,h,f,B,ct,y,fi,hH,bB,bC,bE] [15,773672235,685269285,20691798345,17096961390,8592523437,6059277804,6049360179,1988103960,376453875,2512947165,14642543616,tm,940394997,101479725,tm,-8482452404,iS,331325655],p [ba,t,bq,g,d,b,o,e,h,f,B,ct,D,y,fi,hH,eY,ey,bE] [5,j7,j1,Af,lo,jY,j0,ji,iT,jo,lk,bO,l8,yf,jb,bO,2050929198,iS,iO],p [ba,bq,g,d,b0,b,o,e,h,f,B,ct,hI,bv,M,bE,hH,dc,cr] [5,j1,6897266115,lo,l8,jY,j0,ji,iT,jo,lk,bO,jb,xC,j7,iO,bO,-3215761603,-1164832405],p [ba,bq,g,d,b0,b,o,e,h,f,B,ct,hI,bv,M,bE,hH,bB,bC] [15,685269285,20691798345,17096961390,8592523437,6059277804,6049360179,1988103960,376453875,2512947165,14642543616,tm,101479725,635955822,773672235,331325655,tm,-8482452404,iS],p [ba,bq,g,d,b,o,e,h,f,B,ct,D,hI,bv,M,bE,hH,eY,ey] [5,j1,Af,lo,jY,j0,ji,iT,jo,lk,bO,l8,jb,xC,j7,iO,bO,2050929198,iS],p [ba,t,bq,g,d,b,e,f,hJ,B,U,ct,b8,dv,d9,e0,hI,bK,bE] [2,cc,ca,2429764712,1997659782,cf,bX,de,cl,4133206486,5467559162,cl,bL,1005210942,278947884,xk,bW,418884269,bY],p [ba,t,bq,g,d,b0,b,e,hJ,i,U,ct,b8,dv,d9,e0,jH,bl,bE] [2,cc,ca,2429764712,6800985512,4803325730,cf,bX,cl,de,664233432,cl,bL,1005210942,278947884,xk,378292379,bW,bY],p [ba,t,bq,g,d,b0,b,e,hJ,i,U,ct,b8,dv,d9,e0,ce,fi,bE] [2,cc,ca,2429764712,6800985512,4803325730,cf,bX,cl,de,664233432,cl,bL,1005210942,278947884,xk,378292379,bW,bY],p [ba,c,g,d,b0,b,o,e,h,i,U,r,bu,M,qR,qI,B2,fh,lX] [6,ci,eR,hR,iA,ed,cy,bR,cQ,cH,fv,tb,gN,bP,bN,bO,bQ,bO,bF],p [ba,c,g,d,b0,b,o,e,h,i,U,r,bu,M,qR,B2,fh,qI,lX] [6,ci,eR,hR,iA,ed,cy,bR,cQ,cH,fv,tb,gN,bP,bN,bQ,bO,bO,bF]]
@[reducible] def c36:List FQ.C:=[p [ba,c,g,d,b0,b,o,e,h,i,U,r,bu,qJ,cW,f0,B3,fh,tY] [6,ci,eR,hR,iA,ed,cy,bR,cQ,cH,fv,tb,gN,bO,bP,bN,bQ,bO,bF],p [ba,c,g,d,b0,b,o,e,h,i,U,r,bu,cW,f0,B3,fh,qJ,tY] [6,ci,eR,hR,iA,ed,cy,bR,cQ,cH,fv,tb,gN,bP,bN,bQ,bO,bO,bF],p [ba,c,g,d,b0,b,o,e,h,i,U,bu,q,cW,tZ,g6,fh,jw,qS] [6,ci,eR,hR,iA,ed,cy,bR,cQ,cH,fv,gN,yS,bP,bN,bQ,bO,bO,bF],p [ba,c,g,d,b,o,e,h,cj,i,bu,q,eZ,jB,g6,fh,iK,x,jw] [6,ci,eR,ob,ed,cy,bR,cQ,fv,cH,gN,yS,bP,bN,bQ,bO,bF,iR,bO],p [ba,c,g,d,b,o,e,h,f,bu,q,eZ,jB,g6,fh,iK,bw,J,jw] [6,ci,eR,ob,ed,cy,bR,cQ,cH,gN,yS,bP,bN,bQ,bO,bF,iR,hc,bO],p [ba,c,t,bq,g,d,b0,b,e,h,f,i,ct,r,qW,cu,dC,b1,tY] [10,2329664810,515781490,456846190,9761625444,11397974260,9761255744,8072425322,1325402640,j5,506785803,1168512307,1695882172,4101858396,yC,-5728788958,626929998,67653150,220883770],p [ba,c,g,d,b0,b,e,h,f,i,ct,r,qW,cu,hw,M,qR,bs,qS] [10,2329664810,9761625444,11397974260,9761255744,8072425322,1325402640,j5,506785803,1168512307,1695882172,4101858396,yC,-5728788958,626929998,515781490,456846190,67653150,220883770],p [ba,c,t,g,d,lY,b,e,h,i,ct,r,qW,cu,eW,f0,cx,lX,x] [5,iS,j7,4880812722,818359258,168928601,4036212661,ji,iT,jo,679012485,2050929198,j0,-2864394479,yf,j1,jb,iO,5049556473],p [ba,c,t,d,b,e,h,f,D,cu,q,eW,f0,cx,lX,qG,bw,Dx,J] [2,bL,cc,4827669472,cf,bX,cl,de,1274000340,cy,4019116464,-277904679,ca,bW,bY,yC,4243752672,cy,dj],p [ba,c,bq,g,b,e,cu,dh,q,be,M,bl,iL,bE,x,iF,J,D4,tM] [200,46593296200,9136923800,23960476700,132235000,26508052800,109783402620,71073382640,650974726200,-2444987235,10315629800,1353063000,21956680524,4417675400,551775301200,361714287232,652355191824,16937295524,979649143620],p [ba,c,bq,g,d,b,e,cu,q,be,M,bl,iL,bE,x,iF,J,Dy,fG] [2,bL,ca,2507937196,rN,cf,bX,4285617280,10042378464,-779843179,cc,bW,cl,bY,dU,ln,2119855082,4034648030,9052291786],p [ba,c,bq,g,b,e,fk,cu,q,be,M,bl,iL,bE,x,iF,J,B5,e9] [6,ci,bN,2997665695,dy,bR,4526145893,12856851840,jK,Be,bP,bQ,cQ,bF,ov,1705289034,6359565246,1474493589,2917430283],p [ba,c,bq,b,e,D,q,be,M,bl,iL,bE,x,iF,J,ev,tN,B5,ea] [2,bL,ca,cf,bX,2258737310,rl,-779843179,cc,bW,cl,bY,3259015702,ln,2119855082,t0,4285617280,j5,5812406442],p [ba,c,bq,g,b0,b,e,fk,cu,q,be,M,bl,iL,bE,x,J,D6,D7] [18,rV,ti,13202800276,386103861,rf,ry,10789708683,33206775104,36495010612,-4176440221,tr,ol,f6,rT,49273673247,11689109924,rF,11689109924]]
@[reducible] def c37:List FQ.C:=[p [ba,c,bq,b,e,hJ,cj,D,fk,cu,dh,q,be,M,bl,iL,bE,x,d8] [72,16773586632,3289292568,47604600,9542899008,1136859356,46756439696,2536068700,5310982817,20420404027,15858513793,135992112502,-18979479596,3713626728,487102680,qs,1590363144,196103039732,60341234777],p [ba,c,bq,g,b,e,hJ,cu,q,be,M,bl,bE,x,iG,ev,J,ea,tM] [4,iB,i3,2648332140,oP,ip,jI,jI,3143063208,156474557,i5,i9,iy,11035506024,qs,2769093052,1629629964,3995319564,3652237260],p [ba,c,bq,g,b,e,fk,cu,q,be,M,bl,bE,x,iG,ev,J,AX,ea] [6,ci,bN,2547930380,dy,bR,cy,3821958840,6961404272,-833714037,bP,bQ,bF,ov,cH,hc,fv,cQ,6839048556],p [ba,c,bq,g,d,lY,b,e,hJ,q,be,M,bl,bE,x,iG,ev,J,dK] [2,bL,ca,1424553770,1997659782,cl,cf,bX,cl,rl,90785741,cc,bW,bY,dU,de,1284158826,814814982,xk],p [ba,c,bq,g,d,b,e,hJ,cj,cu,dh,q,be,M,bl,bE,x,iG,d8] [2,bL,ca,228494892,171541152,cf,bX,cl,814814982,cl,365223726,3032426508,-378292379,cc,bW,bY,dU,de,1749770252],p [ba,c,bq,l,b,e,i,cu,bh,q,be,M,bl,A,lZ,bE,ev,hy,Dy] [8,1863731848,365476952,17922560464,5289400,1060322112,oT,9554895004,9998393128,24994365624,-4725954469,412625192,54122520,1629629964,jI,176707016,11035625784,10441835012,8551018004],p [ba,c,bq,g,b,e,i,cu,q,be,M,bl,A,Ju,w0,lZ,bE,x,B5] [6,ci,bN,2065310855,dy,bR,e3,1796806054,tg,-1586621787,bP,bQ,fq,1287386363,3749397423,en,bF,12803861613,3992885482],p [ba,c,bq,g,d,lY,b,e,i,cu,q,M,bl,A,w0,lZ,bE,x,dK] [6,ci,bN,6665134630,5887210138,1877389766,dy,bR,e3,-318689662,3776052388,bP,bQ,fq,805792354,en,bF,15747466682,6346487148],p [ba,c,bq,d,b,e,f,D,cu,q,be,M,bl,lZ,bE,bw,Dx,J,d8] [2,bL,ca,4777475622,cf,bX,de,2277877340,2277863280,6026870464,eL,cc,bW,cv,bY,3239875672,2026894030,dj,5036783786],p [ba,c,bq,g,d,lY,b,e,i,cu,q,be,M,bl,A,B6,x,bE,dK] [8,1863731848,365476952,15051133784,14013901128,962114452,5289400,1060322112,oT,-1965991452,1952592712,1155803927,412625192,54122520,1629629964,jI,24078766048,176707016,13085198572],p [ba,c,bq,b0,b,e,i,D,fk,cu,q,be,M,bl,A,o0,hL,o1,bE] [6,ci,bN,oz,dy,bR,e3,12746304758,qo,ot,jK,Be,bP,bQ,fq,h5,oE,cQ,bF],p [ba,c,bq,g,b,e,i,D,fk,cu,q,be,M,bl,A,o0,hL,o1,bE] [6,ci,bN,oz,dy,bR,e3,14536547224,qo,ot,jK,Be,bP,bQ,fq,h5,oE,cQ,bF],p [ba,c,t,bq,g,b0,b,e,hJ,U,ct,fk,cu,bh,q,ce,qX,iL,bE] [162,37740569922,8355660138,7400908278,168171478781,12852225550,107110350,21471522768,2557933551,83763776391,7146070975,45203168299,138560208968,85793980264,215470400964,42703829091,1095981030,1507768299,3578317074],p [ba,c,t,bq,g,d,b,e,i,ct,cu,bh,q,ce,qX,A,w0,lZ,bE] [6,ci,bP,bN,5726741534,1187022158,dy,bR,1880765442,231090598,1796806054,3761794884,tg,x1,bQ,875586576,1274988902,en,bF],p [ba,c,t,bq,g,d,lY,b,e,i,fk,cu,q,ce,qX,A,B6,x,bE] [6,ci,bP,bN,8017050695,696526917,721585839,dy,bR,e3,3271299643,8339405340,tg,x1,bQ,fq,en,18059074536,bF],p [ba,c,t,bq,b0,b,e,i,D,fk,cu,q,ce,qX,A,o0,hL,o1,bE] [6,ci,bP,bN,oz,dy,bR,e3,12746304758,qo,ot,jK,xL,bQ,fq,h5,oE,cQ,bF],p [ba,c,t,bq,g,b,e,i,D,fk,cu,q,ce,qX,A,o0,hL,o1,bE] [6,ci,bP,bN,oz,dy,bR,e3,14536547224,qo,ot,jK,xL,bQ,fq,h5,oE,cQ,bF],p [ba,c,t,bq,g,b0,b,e,hJ,U,ct,fk,cu,bh,q,fi,cV,iL,bE] [162,37740569922,8355660138,7400908278,168171478781,12852225550,107110350,21471522768,2557933551,83763776391,7146070975,45203168299,138560208968,85793980264,215470400964,1095981030,42703829091,1507768299,3578317074],p [ba,c,t,bq,g,d,b,e,i,ct,cu,bh,q,fi,cV,A,w0,lZ,bE] [6,ci,bP,bN,5726741534,1187022158,dy,bR,1880765442,231090598,1796806054,3761794884,tg,bQ,x1,875586576,1274988902,en,bF],p [ba,c,t,bq,g,d,lY,b,e,i,fk,cu,q,fi,cV,A,B6,x,bE] [6,ci,bP,bN,8017050695,696526917,721585839,dy,bR,e3,3271299643,8339405340,tg,bQ,x1,fq,en,18059074536,bF],p [ba,c,t,bq,b0,b,e,i,D,fk,cu,q,fi,cV,A,o0,hL,o1,bE] [6,ci,bP,bN,oz,dy,bR,e3,12746304758,qo,ot,jK,bQ,xL,fq,h5,oE,cQ,bF],p [ba,c,t,bq,g,b,e,i,D,fk,cu,q,fi,cV,A,o0,hL,o1,bE] [6,ci,bP,bN,oz,dy,bR,e3,14536547224,qo,ot,jK,bQ,xL,fq,h5,oE,cQ,bF],p [ba,t,bq,g,d,b0,b,o,e,h,i,ct,qW,cu,bh,dc,cr,bs,B7] [1,hg,he,1109558157,1139797426,675548629,548460920,8009613,gR,cv,f6,135802497,269895066,-405697563,208976666,-308789655,-232966481,hm,h2],p [ba,t,bq,g,d,b0,b,o,e,h,i,ct,qW,cu,bh,bB,bC,bs,B7] [3,gV,gS,3328674471,3419392278,2026645887,1645382760,24028839,h9,en,hf,ha,809685198,-1217092689,626929998,-693402484,fu,h1,hl],p [ba,t,bq,g,d,b0,b,o,e,h,f,B,ct,cu,bh,eY,ey,bs,B7] [1,hg,he,1379453223,1139797426,405653563,278565854,277904679,gR,cv,f6,474625576,405697563,-405697563,208976666,75823174,fu,hm,h2],p [bd,c,I,d,l,bo,b,o,e,h,f,b4,r,bb,M,eU,cF,qI,bl] [5,ou,q4,xS,Ah,oy,rj,tt,2820,oo,oD,om,yg,ga,rE,q7,ho,ho,oH]]
@[reducible] def c38:List FQ.C:=[p [bd,c,I,d,l,bo,b,o,e,h,f,b4,r,bb,cW,eV,cF,qJ,cx] [5,ou,q4,xS,Ah,oy,rj,tt,2820,oo,oD,om,yg,ga,rE,q7,ho,ho,oH],p [bd,c,I,d,l,bo,b,o,e,h,f,b4,r,bb,cW,cb,cF,lP,cx] [5,ou,q4,xS,Ah,oy,rj,tt,2820,oo,oD,om,yg,ga,rE,q7,ho,ho,oH],p [bd,c,d,l,bo,b,o,e,h,f,b4,r,D,bb,cW,cb,cF,jw,cx] [5,ou,6448556213,4881650516,oy,rj,tt,2820,oo,oD,om,153308347,q4,ga,rE,q7,ho,ho,oH],p [bd,c,d,l,bo,b,o,e,h,f,b4,r,D,bb,lP,cW,cb,cF,cx] [5,ou,6448556213,4881650516,oy,rj,tt,2820,oo,oD,om,yg,q4,ga,ho,rE,q7,ho,oH],p [bd,c,d,br,b,e,h,f,B,b4,cs,D,bb,eu,eJ,q,cb,cF,gu] [6,ee,9990331782,2793629157,fM,dI,dR,f8,1644192870,1345587216,2281249392,je,1010380342,199394923,dx,722507094,dJ,dx,dH],p [bd,d,b,o,e,h,cj,i,U,b8,D,bb,AL,cg,lU,g2,dL,jx,fh] [3,oR,qx,qn,gE,fQ,oB,hW,oM,hu,oJ,fS,gD,442629831,gB,gF,1422321415,986134693,76700061],p [bd,d,br,b,e,h,f,cs,dW,b8,D,bb,eu,cg,lU,g2,dL,g0,fh] [6,8760881085,891384852,fM,dI,dR,f8,2281249392,1196284389,ee,je,561851270,1769246675,885259662,dH,dJ,hh,dx,153400122],p [bd,c,I,d,b,e,bT,Di,W,q,be,M,b5,dN,bs,d8,J,x,Dj] [2,d7,8507869328,3467624363,da,d4,oV,2761414014,2892245494,6922384830,r9,d3,d5,gZ,d1,6819104458,wE,3486566200,2761414014]]
@[reducible] def c39:List FQ.C:=[p [bn,I,d,bo,b,o,e,h,f,B,b4,b8,bb,M,eJ,cg,lQ,lR,cF,AK] [20,f5,fp,gh,q3,q1,fb,dm,fd,gf,fE,fa,q8,390617739,648991421,rK,ff,f7,2287366461,562522980],p [bn,I,d,b,o,e,h,f,B,b4,b8,D,bb,eu,eJ,cg,lQ,lR,cF,g1] [2,1465819310,1068369106,ig,ie,h7,bZ,lj,1744665660,1071193680,h6,3092132,417901199,2098898,gQ,31291299532,hp,gX,267798420,eE],p [bn,I,d,bo,b,o,e,h,f,b4,b8,D,bb,eJ,cg,lS,g2,g1,lT,cF] [6,918835586,5816751320,453643188,1161140631,1110522825,fD,gC,hZ,wP,fC,3487898740,823362773,fc,92582876124,fw,eE,1247757301,756244789,480639642],p [bn,d,tD,b,o,e,h,f,B,b4,dW,b8,D,bb,eJ,cg,lS,g2,jy,cF] [24,27628587011,686239387,3272083750,3069612526,360000240000,602986776,5231018496,24035356298,7690234272,9295819021,360000000480,17626937304,3293451092,1247530992,370331504496,983025024,225009192,1966050048,1922558568],p [bc,g,d,l,bo,b,o,e,h,f,b4,b8,bb,M,eJ,cg,lQ,lR,cF,AK] [60,gn,gk,gc,gi,oi,oc,dq,eA,g8,gd,gW,op,1162287591,1950681669,rR,fJ,fN,6908123589,1646177220],p [bc,g,d,l,bo,b,o,e,h,f,b4,b8,bb,eJ,jA,cg,lQ,lR,cF,g1] [42,57993846792,22415257542,6327341942,12262952284,8100256941,7780696287,420000,1055103798,7043147244,10294344872,1292720394,8775438591,2169114945,9963537,28472886990,1735104672,384108018,5639324289,1162287591],p [bc,g,d,b0,b,o,e,h,f,B,b4,b8,bb,eJ,cg,lS,g2,g1,lT,cF] [6,ix,2744444048,421472686,gb,g9,e7,fI,dQ,1299113688,1903658592,eB,814029941,e5,2748742854,ef,ej,1265051443,769307251,475914648],p [bc,g,d,b,o,e,h,f,B,b4,bp,b8,bb,eu,eJ,cg,lS,g2,jy,cF] [6,5965468713,2533707705,gb,g9,e7,fI,dQ,3618480231,1903658592,2319366543,eB,814029941,210736343,e5,2748742854,ef,ej,cD,475914648],p [ba,c,g,d,b0,b,o,e,h,f,B,ct,r,bb,M,qR,B2,gL,Jc,lX] [20,qd,rD,oI,og,qm,ql,oQ,qg,oX,oC,oh,zV,oN,o8,tq,oq,bO,bO,q9],p [ba,c,g,d,b0,b,o,e,h,f,B,ct,r,bb,cW,f0,B3,gL,Jd,tY] [20,qd,rD,oI,og,qm,ql,oQ,qg,oX,oC,oh,zV,oN,o8,tq,oq,bO,bO,q9],p [ba,c,g,d,b0,b,o,e,h,f,B,ct,r,bb,cW,tZ,g6,gL,Dq,qS] [20,qd,rD,oI,og,qm,ql,oQ,qg,oX,oC,oh,zV,oN,o8,tq,oq,bO,bO,q9],p [ba,c,g,d,b0,b,o,e,h,f,B,ct,bb,q,cW,tZ,g6,gL,lT,qS] [20,qd,rD,oI,og,qm,ql,oQ,qg,oX,oC,oh,oN,3253861124,o8,tq,oq,bO,bO,q9],p [ba,c,g,d,b0,b,o,e,h,f,B,ct,r,bb,Dq,cW,tZ,g6,gL,qS] [20,qd,rD,oI,og,qm,ql,oQ,qg,oX,oC,oh,zV,oN,bO,o8,tq,oq,bO,q9],p [ba,c,g,d,b0,b,o,e,h,B,i,ct,r,bb,eu,jA,qT,g6,gL,iK] [3,698899443,4138359669,3419392278,1167021216,835697562,833714037,h9,en,2279237175,hf,1167153216,127590576,192330175,919139119,gV,gS,h1,291788304,hl]]
@[reducible] def c40:List FQ.C:=[p [ba,g,d,b0,b,o,e,h,f,U,b8,bu,eJ,gM,cg,qU,jD,fh,jw,g1] [6,eR,8112770836,7002511238,ed,cy,bR,cQ,cH,hc,ci,gN,bP,bN,866018382,bF,bQ,2742618809,1893981677,ol],p [ba,g,d,b,o,e,h,i,U,bp,bu,eu,gM,cg,qU,jD,g0,hK,g1,cr] [3,3812091958,2971480897,zy,lp,h9,en,hf,895954762,326267711,w8,2416351098,gS,433009191,hl,h1,gV,269584119,60887835,-698899443],p [ba,g,d,b,o,e,h,cj,i,bu,gM,qU,jD,g0,hK,g1,bB,bC,x,lT] [6,eR,ob,ed,cy,bR,cQ,fv,cH,gN,bN,bF,bQ,bP,539168238,bO,Bj,bL,iR,2742618809],p [ba,d,b,e,h,f,B,cs,bp,bu,gM,jC,qV,jy,bB,bC,x,g0,hK,es] [3,1192122939,1983525,h9,en,hf,1910979420,21090,4138359669,-1667406984,gS,hl,h1,bF,w5,fu,8276629518,gV,xu,1910958330],p [ba,g,l,b,o,e,h,f,bu,gM,jC,qV,jy,bB,bC,g0,hK,qD,J,e9] [6,eR,264000,4142347809,4138380759,bR,cQ,cH,4941905370,bN,bF,bQ,xY,Bj,bL,bP,395883384,tm,hc,1754134881],p [ba,g,b,o,e,h,f,bH,bu,gM,jC,qV,jy,bB,bC,x,g0,hK,J,ea] [3,1273965190,zy,lp,h9,en,hf,bO,w8,gS,hl,h1,bF,w5,fu,5728656958,gV,xu,e3,3419524278],p [ba,g,d,b,e,h,cs,dW,bu,gM,jC,qV,jy,bB,bC,x,g0,hK,gq,et] [3,4138359669,1192122939,1983525,h9,en,1910979420,e3,243551346,gS,hl,h1,bF,w5,fu,8276629518,gV,xu,4138380759,hf],p [ba,g,d,b,o,e,h,f,bu,gM,qU,jD,g0,hK,g1,bB,bC,bw,J,lT] [6,eR,ob,ed,cy,bR,cQ,cH,gN,bN,bF,bQ,bP,539168238,bO,Bj,bL,iR,hc,2742618809],p [ba,g,d,b,e,h,f,bu,gM,jC,qV,jy,bB,bC,bw,J,g0,hK,qE,Dr] [3,1910958330,5330503698,1983525,h9,en,hf,243551346,gS,hl,h1,bF,w5,fu,8276629518,e3,gV,xu,e3,1910979420],p [ba,g,d,b,o,e,h,i,U,bp,b8,bu,eu,gM,qU,jD,g0,hK,g1,ey] [3,3812091958,2971480897,zy,lp,h9,en,hf,895954762,326267711,265890252,w8,2416351098,gS,hl,h1,gV,269584119,60887835,433009191],p [bd,I,d,l,bo,b,o,e,h,f,b4,b8,bu,M,eJ,cg,lQ,lR,cF,AK] [5,q4,xS,Ah,oy,2520548599,2101237429,2820,oo,oD,om,ou,2301433698,105300567,175030103,3314557069,oH,q7,621677303,127833435],p [bd,I,d,l,bo,b,o,e,h,f,b4,b8,bu,eJ,jA,cg,lQ,lR,cF,g1] [7,5452766865,3406730926,1044582043,2126942817,3444527585,2857491947,3948,183398026,274512154,1817595955,228488078,3053526270,360828613,31634325,4977341711,312653040,59655603,986134693,210601134],p [bd,I,d,bo,b,o,e,h,f,b4,b8,D,bu,eJ,cg,lS,g2,g1,lT,cF] [1,612227028,495432677,66874719,413083951,329221717,564,cS,dT,259656565,e6,166739667,278235202,ek,474074561,ei,er,227564422,138234982,81632821],p [bd,I,d,b,o,e,h,f,B,b4,bp,b8,D,bb,eJ,cg,lS,g2,g1,cF] [1,955571711,428557958,273966350,190104116,564,cS,dT,477094121,326531284,276469964,e6,99864948,139117601,ek,474074561,ei,er,d1,81632821]]
@[reducible] def c41:List FQ.C:=[p [ba,g,d,b,o,e,h,f,B,ct,b8,D,bb,qR,jA,qT,cg,jC,Ds,gL,Jh] [20,39045762376,oI,qm,ql,oQ,qg,oX,oC,oh,qd,og,oN,370314861,o8,543377519,12863046412,q9,oq,2458475579,405918900],p [ba,g,d,b,o,e,h,f,B,U,ct,b8,bu,jA,qT,Ji,cg,jC,Ds,gL,Dt] [2,2758906446,1091603362,786742858,785420508,bX,cl,de,3055687242,1293795736,1082275244,bL,459222300,90846065,ca,12310233,1370948038,bY,bW,270568811,52902123],p [ba,g,d,b,o,e,h,f,B,U,ct,b8,bu,jA,qT,cg,Du,jD,Dt,Jj,gL] [6,eR,2991199006,2218423034,2214455984,bR,cQ,cH,8883450646,4874025988,2821409112,ci,1094055820,bP,bN,3687427494,bF,bQ,513220219,248159695,705352278],p [ba,g,d,b,o,e,h,f,B,ct,b8,D,bu,eu,jA,qT,cg,Du,jD,Jk,gL] [3,5548932225,3419392278,1109211517,1107227992,h9,en,hf,2004712329,1410704556,698899443,1410572556,547027910,513220219,gV,gS,1843713747,hl,h1,bF,352676139]]
end _F623_0
private theorem _k0:FQ.allOk 1 _F623_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F623_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F623_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 3 _F623_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 4 _F623_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 5 _F623_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 6 _F623_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 7 _F623_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 8 _F623_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 9 _F623_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _F623_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 14 _F623_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 15 _F623_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 15 _F623_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 15 _F623_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F623_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F623_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F623_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _F623_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _F623_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _F623_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 16 _F623_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 16 _F623_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 16 _F623_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 17 _F623_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 17 _F623_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 17 _F623_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 17 _F623_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 17 _F623_0.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 17 _F623_0.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 17 _F623_0.c30=true:=by decide +kernel
private theorem _k31:FQ.allOk 17 _F623_0.c31=true:=by decide +kernel
private theorem _k32:FQ.allOk 17 _F623_0.c32=true:=by decide +kernel
private theorem _k33:FQ.allOk 17 _F623_0.c33=true:=by decide +kernel
private theorem _k34:FQ.allOk 18 _F623_0.c34=true:=by decide +kernel
private theorem _k35:FQ.allOk 18 _F623_0.c35=true:=by decide +kernel
private theorem _k36:FQ.allOk 18 _F623_0.c36=true:=by decide +kernel
private theorem _k37:FQ.allOk 18 _F623_0.c37=true:=by decide +kernel
private theorem _k38:FQ.allOk 18 _F623_0.c38=true:=by decide +kernel
private theorem _k39:FQ.allOk 19 _F623_0.c39=true:=by decide +kernel
private theorem _k40:FQ.allOk 19 _F623_0.c40=true:=by decide +kernel
private theorem _k41:FQ.allOk 20 _F623_0.c41=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalG256At1024x65_1:Rules53 .g 1024 ⟨1780659500,1776230100,-1668401300,356666300,1021852800,-1378459100,-274119100,0,15000005000,2274102800,25079400,233100800,-540438800,0,51416600,12150400,33147400⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.pay.pole.1;have F0:=h.q.he.1;have F1:=h.q.he.2;have F2:=h.q.hv.1;have F4:=h.q.hc;have F5:=h.q.hL;have F6:=h.q.hi;have F9:=h.q.hX;have G1:=h.limit;have G3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m3,m7,k6,p8⟩|⟨m3,m7⟩|⟨m3,m7⟩|⟨m3,m7⟩|⟨m3,m7⟩
  ·exact FQ.g14 _k11 3 F4 F6 F2 G3 h.pay.pos Q6 re uk ezr erz m3 m7 k6 p8
  ·rcases h.zeros60 with ⟨m0,m6⟩|⟨m0,m6⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4⟩
   ·exact FQ.g15 _k12 19 F4 F5 F9 F0 F2 h.q.hr G3 h.pay.floor av ez ezr erz m3 m7 m6
   ·exact FQ.g15 _k12 20 F4 F5 F9 F6 G3 G1 ut uv rb ez ezr m3 m7 m0 m6
   ·exact FQ.g15 _k12 21 F4 F5 F9 F0 F6 F2 h.q.hr G3 G1 ut erz m3 m7 m0 u4
   ·exact FQ.g15 _k12 22 F4 F5 F9 F1 F6 F2 G3 G1 Q6 un ezr erz m3 m7 u4
   ·exact FQ.g15 _k12 23 F4 F5 F9 F2 h.q.ha G3 re ut ue erz m3 m7 m0 u2 u4
   ·rcases h.noGPay with m2|⟨m2,m8⟩|m2
    ·exact _P fun z=>FQ.f8 _k8 0 F0 F2 h.q.hv.2 h.b0 h.so az hz.hw m3 m2
    ·exact _P fun z=>FQ.f1 _k0 0 m0 m2
    ·rcases step53 k (289) with m1|m1
     ·rcases step53 p (4059) with m4|m4
      ·exact FQ.g15 _k12 24 F4 F5 F9 F6 G3 G1 Q6 un ez ezr m3 m7 u4 m1 m4
      ·rcases step53 k (288) with u0|u0
       ·exact FQ.g15 _k12 25 F4 F5 F9 F1 F6 G3 G1 Q6 un ez ezr m3 m7 u4 u0
       ·exact FQ.g14 _k11 4 F4 F5 F9 F1 F6 G3 Q6 un ez ezr m3 m7 m4 u0
     ·exact FQ.g15 _k12 26 F4 F5 F9 F1 F6 G3 Q6 un ez ezr m3 m7 u4 m2 m1
   ·exact FQ.g15 _k12 27 F4 F5 F9 F1 F6 G3 G1 Q6 un ez ezr erz m3 m7 u4
  ·exact FQ.g14 _k11 5 F4 F5 F9 F0 F2 G3 um ut rb ez ezr erz m3 m7
  ·exact FQ.g14 _k11 6 F4 F5 F9 F0 F2 G3 um ut rb ez ezr erz m3 m7
  ·exact FQ.g14 _k11 7 F4 F5 F9 F1 F6 G3 h.pay.pos ut uk ez kz kwz m3 m7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.pay.pole.1;have Q8:=h.pay.floor;have Q9:=h.pay.pos;have F5:=h.q.hL;have F6:=h.q.hi;have F9:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m3,m7⟩|⟨m3,m7⟩|⟨m3,m7,k6⟩|⟨m3,m7,k6⟩|⟨m3,m7⟩
  ·rcases hf with m0|m0
   ·rcases splitGap53 h.q.hp (by decide) (1023) with m2|m2
    ·exact FQ.g16 _k16 3 F5 F9 h.q.he.2 h.q.hv.2 h.q.ha h.bi Q6 Q8 un uk cm hg lf m7 m0 m2
    ·rcases splitMultiple53 hb0 (by decide) (-49) with m1|m1
     ·exact FQ.g15 _k12 28 F5 F9 F6 h.q.hK h.bi ut uv uk cm hg ie lf m7 m2 m1
     ·exact FQ.g16 _k16 4 F5 F9 F6 h.q.hv.2 h.bi Q6 Q8 un av uk cm hg ie m7 m2 m1
   ·exact FQ.g16 _k16 5 F5 F9 h.q.he.1 F6 h.q.hv.1 h.q.ha h.b0 h.so Q9 Q6 av cm hg m3 m7 m0
  ·rcases hf with m0|m0
   ·exact FQ.g15 _k12 29 F5 F9 h.q.he.1 F6 h.b0 h.so Q9 ut uv cm hg ie m3 m7 m0
   ·exact FQ.g16 _k16 6 F5 F9 h.q.he.1 F6 h.q.hv.1 h.q.ha h.b0 h.so Q9 Q6 av cm hg m3 m7 m0
  ·exact FQ.g15 _k12 30 F5 F9 F6 h.b0 Q9 ut uv cm hg ie ef gr hw m3 k6
  ·exact FQ.g16 _k16 7 F5 F9 F6 h.bi Q8 ut uv av cm hg ie gr her hw m3 k6
  ·exact FQ.g16 _k16 8 F5 F9 F6 h.bi Q8 ut uv av cm hg ie gr her hw m3 m7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.pay.pole.1;have Q9:=h.pay.pos;have F0:=h.q.he.1;have F2:=h.q.hv.1;have F4:=h.q.hc;have F6:=h.q.hi;have G3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m5|m5
  ·specialize eqn m5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact FQ.g17 _k24 5 F4 F0 F6 F2 h.q.ha G3 Q9 Q6 av hg hk hs hL hX wax0 wax1 m0
    ·exact FQ.g16 _k16 9 F4 F0 F6 G3 Q9 ut uv hg ie hk hs hL hX wax0 wax1 m0
   ·rcases nu with m0|m0
    ·exact FQ.g17 _k24 6 F4 F0 F6 F2 h.q.ha G3 Q9 Q6 av hg hk hs wax0 wax1 wax2 wax3 m0
    ·exact FQ.g16 _k16 10 F4 F0 F6 G3 Q9 ut uv hg ie hk hs wax0 wax1 wax2 wax3 m0
   ·rcases nu with m0|m0
    ·exact FQ.g17 _k24 7 F4 F0 F6 F2 h.q.ha G3 Q9 Q6 av hg hk hs wax0 wax1 wax2 wax3 m0
    ·exact FQ.g16 _k16 11 F4 F0 F6 G3 Q9 ut uv hg ie hk hs wax0 wax1 wax2 wax3 m0
   ·exact FQ.g15 _k12 31 F4 F0 F6 h.q.hs G3 Q9 ut uk ur hs rv m5 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact FQ.g17 _k24 8 F0 F6 F2 h.q.ha G3 Q9 Q6 av cm hk hs hL hX lmu m5 y m0
   ·exact FQ.g16 _k16 12 F0 F6 G3 Q9 ut uk ur cm hk hs rv lmu xmu m5 y m0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.pay.pole.1;have Q8:=h.pay.floor;have Q9:=h.pay.pos;have F0:=h.q.he.1;have F2:=h.q.hv.1;have F3:=h.q.hv.2;have F4:=h.q.hc;have F5:=h.q.hL;have F6:=h.q.hi;have F8:=h.q.ha;have F9:=h.q.hX;have G3:=h.bi;have G4:=h.b0;have G5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m5|⟨m5,k5⟩|⟨m5,k5⟩|⟨m5,k5⟩
  ·specialize one m5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k8 2 F2 F3 F8 G4 G5 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k8 3 F2 F3 F8 G4 G5 hg hw high.eq wax0
   ·exact FQ.g16 _k16 13 F4 F9 F2 F8 G4 G5 Q9 Q6 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases step53 r (921) with m0|m0
    ·exact FQ.g16 _k16 14 F4 F5 F9 F2 F8 G4 G5 Q9 Q6 av hg ie high.eq wax0 wax1 m0
    ·rcases h.uCases with m2|⟨m2,m8,u7,u6,p4⟩
     ·rcases step53 k (563) with m1|m1
      ·exact FQ.g15 _k13 0 F4 F5 F9 F2 G4 G5 Q9 Q6 ie m5 wax0 wax1 m0 m2 m1
      ·rcases h.vCases with m4|⟨m4,m9,u9,k7,p9,p6⟩
       ·exact FQ.g15 _k13 1 F4 F5 F9 F0 F6 G3 Q9 Q6 m5 wax0 wax1 m0 m2 m1 m4
       ·exact FQ.g16 _k16 15 F4 F5 F9 F6 G4 G5 Q9 Q6 hg ie high.eq wax0 wax1 m2 m4 m9
     ·exact FQ.g16 _k16 16 F4 F5 F9 F0 F6 G4 G5 Q9 um uv hg high.eq wax0 wax1 m8 u7
   ·exact FQ.g16 _k16 17 F4 F0 F6 F2 F8 G4 G5 Q9 Q6 av hg high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (358) with m0|m0
    ·rcases step53 r (716) with m2|m2
     ·exact _P fun z=>FQ.f8 _k8 5 F2 F3 F8 G4 G5 hg high.eq wax0 m2
     ·exact FQ.g16 _k16 18 F4 F5 F6 F8 G4 Q9 ut av hg la high.eq wax0 wax1 wax2 m0 m2
    ·rcases h.uCases with m2|⟨m2,m8,u7,u6,p4⟩
     ·exact FQ.g15 _k13 2 F4 F5 F0 F6 G4 G5 Q9 Q6 ie m5 wax0 wax1 wax2 m0 m2
     ·exact FQ.g16 _k16 19 F4 F5 F0 F6 G4 G5 Q9 um uv hg high.eq wax0 wax1 wax2 m8 u7
   ·rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4,k9⟩|⟨m0,m6,u2,u4,k9⟩
    ·exact FQ.g16 _k16 20 F4 F9 F0 F6 G3 Q8 av ie lm high.eq high.w2 m5 wax0 wax1 wax2 m6
    ·rcases splitGap53 h.q.hp (by decide) (341) with m2|m2
     ·rcases step53 r (682) with m1|m1
      ·exact _P fun z=>FQ.f7 _k7 0 F2 F3 F8 hg lm high.eq m6 m1
      ·exact FQ.g16 _k16 21 F4 F9 G3 Q6 ut av high.eq high.w2 m5 wax0 wax1 wax2 u2 u4 m2 m1
     ·rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
      ·rcases h.highCash64 high with ⟨m4,m9⟩|m4|⟨m4,m9,u9,k7⟩|⟨m4,m9,u9,k7⟩
       ·exact _P fun z=>FQ.f1 _k0 0 m0 m4
       ·exact FQ.g16 _k16 22 F4 F9 F0 F6 G3 ut high.eq m5 wax0 wax1 wax2 m0 u4 m2 m1 m4
       ·exact FQ.g16 _k16 23 F4 F9 F0 F6 G3 ut high.eq m5 wax0 wax1 wax2 m0 m6 m1 m9 k7
       ·exact FQ.g16 _k16 24 F4 F9 F6 G3 ut high.eq m5 wax0 wax1 wax2 m0 m6 m2 m1 u9 k7
      ·exact FQ.g16 _k16 25 F4 F9 F6 G3 Q6 ie high.eq m5 wax0 wax1 wax2 u4 m2 m1 u3 k2
    ·rcases h.vCases with m2|⟨m2,m8,u7,u6,p4,p5⟩
     ·rcases step53 k (853) with m1|m1
      ·exact _P fun z=>FQ.f8 _k8 4 h.q.he.2 lm high.eq m5 wax0 m6 m2 m1
      ·exact FQ.g16 _k16 26 F4 F9 F6 F8 G3 ut hg high.eq wax0 wax1 wax2 m0 u2 u4 m2 m1
     ·exact _P fun z=>FQ.f6 _k6 1 h.q.he.2 F6 high.w2 u2 m2 m8
    ·exact FQ.g16 _k16 27 F4 F9 F0 F2 G3 ut ie lm high.eq m5 wax0 wax1 wax2 m0 m6 u4
    ·exact FQ.g16 _k16 27 F4 F9 F0 F2 G3 ut ie lm high.eq m5 wax0 wax1 wax2 m0 m6 u4
   ·rcases se m5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4,k9⟩|⟨m0,m6,u2,u4,k9⟩
     ·exact FQ.g16 _k16 28 F4 F5 F9 F0 F6 G3 Q8 av ie lm high.eq high.w2 m5 wax0 y7 m6
     ·exact FQ.g16 _k16 29 F4 F5 F9 F0 F6 F2 G3 ut high.eq high.w2 m5 wax0 y7 m0 m6 u4
     ·exact FQ.g16 _k16 30 F4 F5 F9 F6 G3 ut ie lm high.w2 high.w5 m5 wax0 y7 m0 m6 u4
     ·exact FQ.g16 _k16 31 F4 F5 F9 F0 F2 G3 ut ie lm high.eq m5 wax0 y7 m0 m6 u4
     ·exact FQ.g16 _k16 31 F4 F5 F9 F0 F2 G3 ut ie lm high.eq m5 wax0 y7 m0 m6 u4
    ·rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4,k9⟩|⟨m0,m6,u2,u4,k9⟩
     ·exact FQ.g16 _k17 0 F4 F5 F9 F0 F6 G3 Q8 av ie lm high.eq high.w2 m5 wax1 ge8 m6
     ·exact FQ.g16 _k17 1 F4 F5 F9 F0 F6 F2 G3 ut high.eq high.w2 m5 wax1 ge8 m0 m6 u4
     ·exact FQ.g16 _k17 2 F4 F5 F9 F6 G3 ut ie lm high.w2 high.w5 m5 wax1 ge8 m0 m6 u4
     ·exact FQ.g16 _k17 3 F4 F5 F9 F0 F2 G3 ut ie lm high.eq m5 wax1 ge8 m0 m6 u4
     ·exact FQ.g16 _k17 3 F4 F5 F9 F0 F2 G3 ut ie lm high.eq m5 wax1 ge8 m0 m6 u4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k17 4 F5 F9 F0 F6 F2 F8 G4 G5 Q9 Q6 av high.eq high.w2 m5 k5 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k17 5 F5 F9 F0 F6 F2 F8 G4 G5 Q9 Q6 av high.eq high.w2 m5 k5 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k17 6 F5 F9 F0 F6 F2 F8 G4 G5 Q9 Q6 av high.eq high.w2 m5 k5 y
theorem cLocalG256At1024x65_7:MixRules62 .aux 1024 ⟨1776834566,1777495741,-2758876506,555809358,823650895,-1379453233,-81183782,0,232966481,10,25096925,167529811,-735571952,132540264,51578149,45684619,6765315⟩ 22088377:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.pay.pole.1;have Q8:=h.pay.floor;have Q9:=h.pay.pos;have F0:=h.q.he.1;have F1:=h.q.he.2;have F2:=h.q.hv.1;have F3:=h.q.hv.2;have F4:=h.q.hc;have F5:=h.q.hL;have F6:=h.q.hi;have F7:=h.q.hr;have F9:=h.q.hX;have G1:=h.limit;have G2:=h.cz;have G4:=h.b0;have G5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m3,m7,k6,p8⟩|⟨m3,m7⟩|⟨m3,m7⟩|⟨m3,m7⟩|⟨m3,m7⟩
  ·rcases compatibleZero67x0 (mix) m3 (by decide) with ⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4,k9⟩
   ·exact FQ.g16 _k20 15 F4 F6 G4 G2 Q9 Q6 un ue ezr erz kz m3 m7 k6 p8 u4
   ·exact FQ.g16 _k20 16 F4 F6 G4 Q9 Q6 un ue ezr erz kz m3 m7 k6 p8 u4 k9
  ·rcases h.noGPay with m0|⟨m0,m6⟩|m0
   ·exact _P fun z=>FQ.f8 _k8 0 F0 F2 F3 G4 G5 az hz.hw m3 m0
   ·rcases compatibleZero67x1 (mix) m3 (by decide) with ⟨m2,m8⟩|⟨m2,m8,u7⟩
    ·exact FQ.g17 _k28 10 F4 F5 F9 F0 F2 F3 F7 h.q.ha G4 G2 Q8 ezr erz m3 m7 m6 m8
    ·exact FQ.g17 _k28 11 F4 F5 F9 F0 F2 F3 F7 h.q.ha G4 Q8 ezr erz m3 m7 m6 m8 u7
   ·rcases h.zeros60 with ⟨m2,m8⟩|⟨m2,m8⟩|⟨m2,m8,u7,u6⟩|⟨m2,m8,u7,u6⟩|⟨m2,m8,u7,u6⟩|⟨m2,m8,u7,u6⟩|⟨m2,m8,u7,u6⟩
    ·rcases compatibleZero67x1 (mix) m3 (by decide) with ⟨m1,u3⟩|⟨m1,u3,k0⟩
     ·exact FQ.g17 _k28 12 F4 F5 F9 F3 G4 G2 un av ez ezr erz hz.hw m3 m7 m0 m8 u3
     ·exact FQ.g17 _k28 13 F4 F5 F9 F3 G4 un av ez ezr erz hz.hw m3 m7 m0 m8 u3 k0
    ·rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
     ·rcases compatibleZero67x1 (mix) m3 (by decide) with ⟨m4,m9⟩|⟨m4,m9,u9⟩
      ·exact FQ.g17 _k28 14 F4 F5 F9 F1 G4 G2 G1 re ut ez m3 m7 m0 m2 m8 m1 m9
      ·exact FQ.g17 _k28 15 F4 F5 F9 F1 G4 G1 re ut ez m3 m7 m0 m2 m8 m1 m9 u9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m1
      rcases compatibleZero67x1 (mix) m3 (by decide) with ⟨m4,m9⟩|⟨m4,m9,u9⟩
      ·exact FQ.g17 _k28 16 F4 F5 F9 F6 G4 G2 Q6 m3 m7 m0 m8 m1 u3 k2 ve vr m9
      ·exact FQ.g17 _k28 17 F4 F5 F9 F6 G4 Q6 m3 m7 m0 m8 m1 u3 k2 ve vr m9 u9
    ·rcases compatibleZero67x1 (mix) m3 (by decide) with ⟨m1,u3⟩|⟨m1,u3,k0⟩
     ·exact FQ.g17 _k28 18 F4 F5 F9 F0 F6 F7 G4 G2 G1 ut ezr erz m3 m7 m2 u6 u3
     ·exact FQ.g17 _k28 19 F4 F5 F9 F0 F6 F7 G4 G1 ut ezr erz m3 m7 m2 u6 u3 k0
    ·rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
     ·rcases compatibleZero67x1 (mix) m3 (by decide) with ⟨m4,m9⟩|⟨m4,m9,u9⟩
      ·exact FQ.g17 _k28 20 F4 F5 F9 F1 F6 G4 G2 G1 re ut erz m3 m7 m2 u6 m1 m9
      ·exact FQ.g17 _k28 21 F4 F5 F9 F1 F6 G4 G1 re ut erz m3 m7 m2 u6 m1 m9 u9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m1
      rcases compatibleZero67x1 (mix) m3 (by decide) with ⟨m4,m9⟩|⟨m4,m9,u9⟩
      ·exact FQ.g17 _k28 22 F4 F5 F9 F6 G4 G2 Q6 m3 m7 u6 m1 u3 k2 ve vr vw m9
      ·exact FQ.g17 _k28 23 F4 F5 F9 F6 G4 Q6 m3 m7 u6 m1 u3 k2 ve vr vw m9 u9
    ·rcases compatibleZero67x1 (mix) m3 (by decide) with ⟨m1,u3⟩|⟨m1,u3,k0⟩
     ·exact FQ.g17 _k28 24 F4 F5 F9 F6 G4 G2 Q6 ut uv av ez erz m3 m7 u7 u6 u3
     ·exact FQ.g17 _k28 25 F4 F5 F9 F6 G4 Q6 ut uv av ez erz m3 m7 u7 u6 u3 k0
    ·rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
     ·rcases compatibleZero67x1 (mix) m3 (by decide) with ⟨m4,m9⟩|⟨m4,m9,u9⟩
      ·rcases step53 k (289) with u0|u0
       ·rcases step53 p (4059) with u1|u1
        ·rcases step53 r (0) with u5|u5
         ·exact FQ.g17 _k28 26 F4 F5 F9 G4 G2 G1 re ut m3 m7 m2 u6 m1 m9 u0 u1 u5
         ·exact FQ.g17 _k28 27 F4 F5 F9 G4 G2 G1 ut ez m3 m7 m2 u6 m1 m9 u0 u1 u5
        ·rcases step53 k (288) with u5|u5
         ·exact FQ.g17 _k28 28 F4 F5 F9 F1 G4 G2 G1 re ut ue m3 m7 m2 u6 m1 m9 u5
         ·exact FQ.g16 _k20 17 F4 F5 F9 F1 F6 G4 G2 Q6 ue m3 m7 m1 m9 u1 u5
       ·exact FQ.g17 _k28 29 F4 F5 F9 F1 F6 G4 G2 re ut m3 m7 m0 m2 u6 m1 m9 u0
      ·exact FQ.g17 _k28 30 F4 F5 F9 F1 F6 G4 G1 re ut m3 m7 m0 m2 u6 m1 m9 u9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m1
      rcases compatibleZero67x1 (mix) m3 (by decide) with ⟨m4,m9⟩|⟨m4,m9,u9⟩
      ·exact FQ.g17 _k28 31 F4 F5 F9 F6 G4 G2 Q6 m3 m7 m0 u6 m1 u3 k2 ve vr m9
      ·exact FQ.g17 _k29 0 F4 F5 F9 F6 G4 Q6 m3 m7 m0 u6 m1 u3 k2 ve vr m9 u9
    ·rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
     ·rcases compatibleZero67x1 (mix) m3 (by decide) with ⟨m4,m9⟩|⟨m4,m9,u9⟩
      ·exact FQ.g17 _k29 1 F4 F5 F9 F1 F6 G4 G2 G1 re ut erz m3 m7 m2 u6 m1 m9
      ·exact FQ.g17 _k29 2 F4 F5 F9 F1 F6 G4 G1 re ut erz m3 m7 m2 u6 m1 m9 u9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m1
      rcases compatibleZero67x1 (mix) m3 (by decide) with ⟨m4,m9⟩|⟨m4,m9,u9⟩
      ·exact FQ.g17 _k29 3 F4 F5 F9 F6 G4 G2 Q6 m3 m7 u6 m1 u3 k2 ve vr vw m9
      ·exact FQ.g17 _k29 4 F4 F5 F9 F6 G4 Q6 m3 m7 u6 m1 u3 k2 ve vr vw m9 u9
  ·rcases h.noGPay with m0|⟨m0,m6⟩|m0
   ·exact _P fun z=>FQ.f8 _k8 6 F0 F2 F3 G4 G5 az hz.hw m3 m0
   ·obtain ⟨m2,m8⟩:=compatibleZero67x2 (mix) m3 (by decide)
    exact FQ.g17 _k29 5 F4 F5 F9 F0 F2 F3 F7 h.q.ha G4 G2 Q8 ezr erz m3 m7 m6 m8
   ·rcases h.zeros60 with ⟨m2,m8⟩|⟨m2,m8⟩|⟨m2,m8,u7,u6⟩|⟨m2,m8,u7,u6⟩|⟨m2,m8,u7,u6⟩|⟨m2,m8,u7,u6⟩|⟨m2,m8,u7,u6⟩
    ·obtain ⟨m1,u3⟩:=compatibleZero67x2 (mix) m3 (by decide)
     exact FQ.g17 _k29 6 F4 F5 F9 F3 G4 G2 un av ez ezr erz hz.hw m3 m7 m0 m8 u3
    ·rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
     ·obtain ⟨m4,m9⟩:=compatibleZero67x2 (mix) m3 (by decide)
      exact FQ.g17 _k29 7 F4 F5 F9 F1 G4 G2 G1 re ut ez m3 m7 m0 m2 m8 m1 m9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m1
      obtain ⟨m4,m9⟩:=compatibleZero67x2 (mix) m3 (by decide)
      exact FQ.g17 _k29 8 F4 F5 F9 F6 G4 G2 Q6 m3 m7 m0 m8 m1 u3 k2 ve vr m9
    ·obtain ⟨m1,u3⟩:=compatibleZero67x2 (mix) m3 (by decide)
     exact FQ.g17 _k29 9 F4 F5 F9 F0 F6 F7 G4 G2 G1 ut ezr erz m3 m7 m2 u6 u3
    ·rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
     ·obtain ⟨m4,m9⟩:=compatibleZero67x2 (mix) m3 (by decide)
      exact FQ.g17 _k29 10 F4 F5 F9 F1 F6 G4 G2 G1 re ut erz m3 m7 m2 u6 m1 m9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m1
      obtain ⟨m4,m9⟩:=compatibleZero67x2 (mix) m3 (by decide)
      exact FQ.g17 _k29 11 F4 F5 F9 F6 G4 G2 Q6 m3 m7 u6 m1 u3 k2 ve vr vw m9
    ·obtain ⟨m1,u3⟩:=compatibleZero67x2 (mix) m3 (by decide)
     exact FQ.g17 _k29 12 F4 F5 F9 F6 G4 G2 Q6 ut uv av ez erz m3 m7 u7 u6 u3
    ·rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
     ·obtain ⟨m4,m9⟩:=compatibleZero67x2 (mix) m3 (by decide)
      exact FQ.g17 _k29 13 F4 F5 F9 F1 F6 G4 G2 G1 re ut m3 m7 m0 m2 u6 m1 m9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m1
      obtain ⟨m4,m9⟩:=compatibleZero67x2 (mix) m3 (by decide)
      exact FQ.g17 _k29 14 F4 F5 F9 F6 G4 G2 Q6 m3 m7 m0 u6 m1 u3 k2 ve vr m9
    ·rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
     ·obtain ⟨m4,m9⟩:=compatibleZero67x2 (mix) m3 (by decide)
      exact FQ.g17 _k29 15 F4 F5 F9 F1 F6 G4 G2 G1 re ut erz m3 m7 m2 u6 m1 m9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m1
      obtain ⟨m4,m9⟩:=compatibleZero67x2 (mix) m3 (by decide)
      exact FQ.g17 _k29 16 F4 F5 F9 F6 G4 G2 Q6 m3 m7 u6 m1 u3 k2 ve vr vw m9
  ·rcases h.noGPay with m0|⟨m0,m6⟩|m0
   ·exact _P fun z=>FQ.f8 _k8 7 F0 F2 F3 G4 G5 az hz.hw m3 m0
   ·obtain ⟨m2,m8⟩:=compatibleZero67x3 (mix) m3 (by decide)
    exact FQ.g17 _k29 17 F4 F5 F9 F0 F2 F3 F7 h.q.ha G4 G2 Q8 ezr erz m3 m7 m6 m8
   ·rcases h.zeros60 with ⟨m2,m8⟩|⟨m2,m8⟩|⟨m2,m8,u7,u6⟩|⟨m2,m8,u7,u6⟩|⟨m2,m8,u7,u6⟩|⟨m2,m8,u7,u6⟩|⟨m2,m8,u7,u6⟩
    ·obtain ⟨m1,u3⟩:=compatibleZero67x3 (mix) m3 (by decide)
     exact FQ.g17 _k29 18 F4 F5 F9 F3 G4 G2 un ez ezr erz az hz.hw m3 m7 m0 m8 u3
    ·rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
     ·obtain ⟨m4,m9⟩:=compatibleZero67x3 (mix) m3 (by decide)
      exact FQ.g17 _k29 19 F4 F5 F9 F1 G4 G2 G1 re ut ez m3 m7 m0 m2 m8 m1 m9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m1
      obtain ⟨m4,m9⟩:=compatibleZero67x3 (mix) m3 (by decide)
      exact FQ.g17 _k29 20 F4 F5 F9 F6 G4 G2 Q6 m3 m7 m0 m8 m1 u3 k2 ve vr m9
    ·obtain ⟨m1,u3⟩:=compatibleZero67x3 (mix) m3 (by decide)
     exact FQ.g17 _k29 21 F4 F5 F9 F0 F6 F7 G4 G2 G1 ut ezr erz m3 m7 m2 u6 u3
    ·rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
     ·obtain ⟨m4,m9⟩:=compatibleZero67x3 (mix) m3 (by decide)
      exact FQ.g17 _k29 22 F4 F5 F9 F1 F6 G4 G2 G1 re ut erz m3 m7 m2 u6 m1 m9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m1
      obtain ⟨m4,m9⟩:=compatibleZero67x3 (mix) m3 (by decide)
      exact FQ.g17 _k29 23 F4 F5 F9 F6 G4 G2 Q6 m3 m7 u6 m1 u3 k2 ve vr vw m9
    ·obtain ⟨m1,u3⟩:=compatibleZero67x3 (mix) m3 (by decide)
     exact FQ.g17 _k29 24 F4 F5 F9 F6 G4 G2 Q6 ut uv av ez erz m3 m7 u7 u6 u3
    ·rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
     ·obtain ⟨m4,m9⟩:=compatibleZero67x3 (mix) m3 (by decide)
      exact FQ.g17 _k29 25 F4 F5 F9 F1 F6 G4 G2 G1 re ut m3 m7 m0 m2 u6 m1 m9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m1
      obtain ⟨m4,m9⟩:=compatibleZero67x3 (mix) m3 (by decide)
      exact FQ.g17 _k29 26 F4 F5 F9 F6 G4 G2 Q6 m3 m7 m0 u6 m1 u3 k2 ve vr m9
    ·rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
     ·obtain ⟨m4,m9⟩:=compatibleZero67x3 (mix) m3 (by decide)
      exact FQ.g17 _k29 27 F4 F5 F9 F1 F6 G4 G2 G1 re ut erz m3 m7 m2 u6 m1 m9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m1
      obtain ⟨m4,m9⟩:=compatibleZero67x3 (mix) m3 (by decide)
      exact FQ.g17 _k29 28 F4 F5 F9 F6 G4 G2 Q6 m3 m7 u6 m1 u3 k2 ve vr vw m9
  ·rcases compatibleZero67x4 (mix) m3 (by decide) with ⟨m0,m6,u2⟩|⟨m0,m6,u2⟩|⟨m0,m6⟩
   ·rcases h.vCases with m2|⟨m2,m8,u7,u6,p4,p5⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with m1|m1
     ·exact _P fun z=>FQ.f6 _k6 7 F2 ez kwz m3 m1
     ·rcases h.uCases with m4|⟨m4,m9,u9,k7,p9⟩
      ·rcases h.zeros60 with ⟨u0,k3⟩|⟨u0,k3⟩|⟨u0,k3,p2,p3⟩|⟨u0,k3,p2,p3⟩|⟨u0,k3,p2,p3⟩|⟨u0,k3,p2,p3⟩|⟨u0,k3,p2,p3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with u1|u1
        ·exact _P fun z=>FQ.f2 _k1 5 m4 u0 u1
        ·exact FQ.g16 _k20 18 F4 F5 F1 F6 G4 G5 G2 Q9 m7 m0 m6 u2 m2 m1 m4 u1
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u1|u1
        ·rcases step53 r (256) with u5|u5
         ·exact FQ.g16 _k20 19 F4 F5 F6 h.q.hK G4 G2 Q9 Q6 m3 m7 m6 u2 m2 m1 m4 u5
         ·exact FQ.g18 _k35 6 F4 F5 F1 F6 G4 G2 Q9 Q6 ay m7 m0 m6 u2 m2 m4 k3 u1 u5
        ·rcases step53 w (0) with u5|u5
         ·exact FQ.g16 _k20 20 F4 F5 F6 G4 G2 Q9 Q6 kwz m7 m0 m6 u2 m2 m1 m4 u5
         ·exact FQ.g16 _k20 21 F4 F5 F1 F2 G4 G5 G2 Q9 Q6 ez m3 m7 m6 u2 m4 u5
       ·exact FQ.g17 _k29 29 F4 F5 F1 F6 G4 G5 G2 Q6 Q8 m3 m7 m6 u2 m2 m4 k3 p2
       ·exact FQ.g17 _k29 30 F4 F5 F1 F6 G4 G5 G2 Q6 m3 m7 m6 u2 m2 m4 k3 p2 p3
       ·exact FQ.g17 _k29 29 F4 F5 F1 F6 G4 G5 G2 Q6 Q8 m3 m7 m6 u2 m2 m4 k3 p2
       ·exact FQ.g17 _k29 31 F4 F5 F1 F6 G4 G5 G2 Q6 m3 m7 m6 u2 m2 m4 k3 p2 p3
       ·exact FQ.g17 _k30 0 F4 F5 F1 F6 G4 G5 G2 Q6 m3 m7 m6 u2 m2 m4 k3 p2 p3
      ·rcases h.fix with u0|⟨u0,k3,p2⟩
       ·exact _P fun z=>FQ.f1 _k0 2 m9 u0
       ·rcases splitGap53 h.modT (by decide) (0) with u1|u1
        ·exact FQ.g17 _k30 1 F4 F5 F1 G4 G2 uk ez m3 m7 m6 u2 m2 m1 m4 u9 p2 u1
        ·exact FQ.g16 _k20 22 F4 F5 F1 F6 G4 G2 Q9 uk m3 m7 m6 u2 m2 m1 m4 u1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m2
     rcases h.neg hz with m1|⟨m1,u3⟩
     ·exact FQ.g16 _k20 23 F4 F5 F6 G4 G2 Q9 Q6 m3 m7 m6 u2 m2 u6 p5 ve m1
     ·rcases splitGap53 h.q.hp (by decide) (128) with m4|m4
      ·exact _P fun z=>FQ.f5 _k5 0 m3 m2 ve u3 m4
      ·exact FQ.g16 _k20 24 F4 F5 F0 F6 G4 G2 Q9 Q6 m7 m0 m6 u2 m2 p5 m1 m4
   ·exact FQ.g16 _k20 25 F4 F5 F9 F6 G4 Q9 ut uv uk ez kz kwz m3 m7 m6 u2
   ·exact FQ.g16 _k20 26 F4 F5 F9 F6 G4 G2 Q9 ut uv uk ez kz kwz m7 m0 m6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.pay.pole.1;have Q8:=h.pay.floor;have Q9:=h.pay.pos;have F1:=h.q.he.2;have F3:=h.q.hv.2;have F5:=h.q.hL;have F6:=h.q.hi;have F9:=h.q.hX;have G2:=h.cz;have G4:=h.b0;have G5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m3,m7⟩|⟨m3,m7⟩|⟨m3,m7,k6⟩|⟨m3,m7,k6⟩|⟨m3,m7⟩
  ·rcases hf with m0|m0
   ·rcases compatibleFar67x0 (costs53 mix hp) m3 (by decide) with ⟨m2,m8⟩|⟨m2,m8,u7⟩
    ·exact FQ.g17 _k30 2 F5 F9 F1 F6 G4 G5 G2 Q9 Q6 uv uk cm hg ie m7 m0 m8
    ·exact FQ.g17 _k30 3 F5 F9 F1 F6 G4 G5 G2 Q9 Q6 un uv cm hg m7 m0 m2 u7
   ·rcases compatibleFar67x0 (costs53 mix hp) m3 (by decide) with ⟨m2,m8⟩|⟨m2,m8,u7⟩
    ·exact FQ.g18 _k35 7 F5 F9 F1 F6 G4 G5 G2 Q9 Q6 un av cm hg ie m3 m7 m0 m8
    ·exact FQ.g18 _k35 8 F5 F9 F1 F6 G4 G5 G2 Q9 Q6 un av cm hg ie m3 m7 m0 u7
  ·rcases hf with m0|m0
   ·rcases h.far1 hg more m3 with m2|m2
    ·obtain ⟨m1,u3,k0⟩:=compatibleFar67x1 (costs53 mix hp) m3 (by decide)
     exact FQ.g17 _k30 4 F5 F1 F6 G4 G5 G2 Q9 ut uv cm hg ie m3 m7 m0 m2 k0
    ·rcases h.bucket hg with m1|⟨m1,u3⟩|⟨m1,u3⟩|⟨m1,u3⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m2 m1
     ·obtain ⟨m4,m9,u9⟩:=compatibleFar67x1 (costs53 mix hp) m3 (by decide)
      exact FQ.g17 _k30 5 F5 F9 F1 F6 F3 G4 G5 G2 Q9 ut uv m3 m7 m0 m2 u3 u9
     ·obtain ⟨m4,m9,u9⟩:=compatibleFar67x1 (costs53 mix hp) m3 (by decide)
      exact FQ.g17 _k30 6 F5 F9 F1 F6 F3 G4 G5 G2 Q9 ut uv m3 m7 m0 m1 u3 u9
     ·obtain ⟨m4,m9,u9⟩:=compatibleFar67x1 (costs53 mix hp) m3 (by decide)
      exact FQ.g17 _k30 7 F5 F9 F1 F6 G4 G5 G2 Q9 ut uv ie m3 m7 m0 m1 u3 u9
   ·rcases h.far1 hg more m3 with m2|m2
    ·obtain ⟨m1,u3,k0⟩:=compatibleFar67x1 (costs53 mix hp) m3 (by decide)
     exact FQ.g18 _k35 9 F5 F1 F6 F3 G4 G5 G2 Q9 Q6 un av cm hg m3 m7 m0 m2 k0
    ·rcases h.bucket hg with m1|⟨m1,u3⟩|⟨m1,u3⟩|⟨m1,u3⟩
     ·exact _P fun z=>FQ.f1 _k0 1 m2 m1
     ·obtain ⟨m4,m9,u9⟩:=compatibleFar67x1 (costs53 mix hp) m3 (by decide)
      exact FQ.g18 _k35 10 F5 F9 F1 F6 F3 G4 G5 G2 Q9 Q6 un av m3 m7 m0 m2 u3 u9
     ·obtain ⟨m4,m9,u9⟩:=compatibleFar67x1 (costs53 mix hp) m3 (by decide)
      exact FQ.g18 _k35 11 F5 F9 F1 F6 F3 G4 G5 G2 Q9 Q6 un av m3 m7 m0 m1 u3 u9
     ·obtain ⟨m4,m9,u9⟩:=compatibleFar67x1 (costs53 mix hp) m3 (by decide)
      exact FQ.g18 _k35 12 F5 F9 F1 F6 G4 G5 G2 Q9 Q6 un av ie m3 m7 m0 m1 u3 u9
  ·rcases id hp with m0|⟨m0,m6⟩|m0
   ·exact _P fun z=>FQ.f3 _k2 0 m3 m0
   ·rcases compatibleFar67x2 (costs53 mix hp) m3 (by decide) with ⟨m2,m8,u7⟩|⟨m2,m8⟩
    ·rcases hf with m1|m1
     ·exact FQ.g17 _k30 8 F9 F1 F6 G4 G5 G2 Q9 Q6 un uv cm hg m3 k6 m6 u7 m1
     ·rcases step53 r (1025) with m4|m4
      ·rcases h.vCases with u0|⟨u0,k3,p2,p3,n6,n4⟩
       ·rcases h.bucket hg with u1|⟨u1,p0⟩|⟨u1,p0⟩|⟨u1,p0⟩
        ·rcases h.uCases with u5|⟨u5,Q2,Q0,Q3,Q4⟩
         ·rcases step53 k (512) with u8|u8
          ·exact FQ.g17 _k30 9 h.q.hc F9 F6 G4 G2 Q9 Q6 ef her m3 k6 m6 u7 u0 u1 u5 u8
          ·exact FQ.g17 _k30 10 h.q.hc F9 F1 F6 G4 G2 Q9 Q6 her k6 m0 m6 u7 u0 u1 u5 u8
         ·exact _P fun z=>FQ.f4 _k4 0 hg hw m1 m4 Q0
        ·exact _P fun z=>FQ.f2 _k1 7 gr m4 u1
        ·exact _P fun z=>FQ.f2 _k1 8 gr m4 u1
        ·exact _P fun z=>FQ.f2 _k1 9 gr m4 u1
       ·exact _P fun z=>FQ.f5 _k5 1 hg m0 m1 m4 k3 p3
      ·rcases h.bucket hg with u0|⟨u0,k3⟩|⟨u0,k3⟩|⟨u0,k3⟩
       ·rcases splitGap53 h.q.hp (by decide) (512) with u1|u1
        ·exact _P fun z=>FQ.f2 _k1 10 F1 m4 u1
        ·rcases step53 k (514) with u5|u5
         ·rcases h.vCases with u8|⟨u8,n2,n7,n5,n8,Q5⟩
          ·exact FQ.g17 _k30 11 h.q.hc F9 F1 F6 G4 G2 Q9 um ut ef m3 k6 m6 u7 u0 u1 u8
          ·exact _P fun z=>FQ.f6 _k6 8 F6 ie m3 u1 u5 u8 n5
         ·exact FQ.g17 _k30 12 h.q.hc F9 F1 F6 G4 G2 Q9 Q6 un uv k6 m0 m6 u7 u0 u1 u5
       ·exact FQ.g18 _k35 13 F9 F1 F6 F3 G4 G5 G2 Q9 Q6 un av k6 m0 m6 u7 m1 u0 k3
       ·exact FQ.g18 _k35 14 F9 F1 F6 F3 G4 G5 G2 Q9 Q6 un av k6 m0 m6 u7 m1 u0 k3
       ·exact FQ.g18 _k35 15 F9 F1 F6 G4 G5 G2 Q9 Q6 un av ie k6 m0 m6 u7 m1 u0 k3
    ·exact _P fun z=>FQ.f3 _k2 1 m0 m2
   ·rcases compatibleFar67x2 (costs53 mix hp) m3 (by decide) with ⟨m2,m8,u7⟩|⟨m2,m8⟩
    ·exact _P fun z=>FQ.f3 _k2 2 m0 m2
    ·exact FQ.g18 _k35 16 F5 F9 F1 F6 G4 G2 Q6 Q8 un uv av cm gr her hw k6 m0 m8
  ·obtain ⟨m0,m6⟩:=compatibleFar67x3 (costs53 mix hp) m3 (by decide)
   exact FQ.g18 _k35 17 F5 F9 F1 F6 F3 G4 G2 Q8 ut uv av cm gr her hw m3 k6 m6
  ·obtain ⟨m0,m6⟩:=compatibleFar67x4 (costs53 mix hp) m3 (by decide)
   exact FQ.g18 _k35 18 F5 F9 F1 F6 F3 G4 G2 Q8 ut uv av cm gr her hw m3 m7 m6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.pay.pole.1;have Q9:=h.pay.pos;have F1:=h.q.he.2;have F3:=h.q.hv.2;have F4:=h.q.hc;have F6:=h.q.hi;have G2:=h.cz;have G4:=h.b0;have G5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m5|m5
  ·specialize eqn2 m5
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn m5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m0|m0
    ·rcases nu with m2|m2
     ·obtain ⟨m1,u3⟩:=eqn2
      exact FQ.g19 _k39 8 F4 F1 F6 F3 G4 G5 G2 Q9 Q6 un av hg hs hL hX wax1 m0 m1 u3
     ·obtain ⟨m1,u3⟩:=eqn2
      exact FQ.g18 _k35 19 F4 F1 F6 F3 G4 G5 G2 Q9 ut uv hg hk hL hX wax0 wax1 m2 u3
    ·rcases nearDiv53 nuq2 with m2|⟨m2,m8⟩
     ·rcases nu with m1|m1
      ·obtain ⟨m4,m9⟩:=eqn2
       exact FQ.g18 _k35 20 F4 F1 F6 F3 G4 G5 G2 Q9 ut uv hg hk hL hX wax1 m0 m4 m9
      ·obtain ⟨m4,m9⟩:=eqn2
       exact FQ.g18 _k35 20 F4 F1 F6 F3 G4 G5 G2 Q9 ut uv hg hk hL hX wax1 m0 m4 m9
     ·rcases nu with m1|m1
      ·obtain ⟨m4,m9⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m8 m4
      ·obtain ⟨m4,m9⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg m8 m4
   ·rcases nu2 with m0|m0
    ·rcases nu with m2|m2
     ·obtain ⟨m1,u3,k0,k8⟩:=eqn2
      exact FQ.g19 _k39 9 F4 F1 F6 F3 G4 G5 G2 Q9 Q6 un av hg hs wax1 wax2 wax3 m0 m1 k8
     ·obtain ⟨m1,u3,k0,k8⟩:=eqn2
      exact FQ.g18 _k36 0 F4 F1 F6 F3 G4 G5 G2 Q9 ut uv hg hk wax0 wax1 wax2 wax3 m2 k8
    ·rcases nearDiv53 nuq2 with m2|⟨m2,m8⟩
     ·rcases nu with m1|m1
      ·obtain ⟨m4,m9,u9,k7⟩:=eqn2
       exact FQ.g18 _k36 1 F4 F1 F6 F3 G4 G5 G2 Q9 ut uv hg hk wax1 wax2 wax3 m0 m4 k7
      ·obtain ⟨m4,m9,u9,k7⟩:=eqn2
       exact FQ.g18 _k36 1 F4 F1 F6 F3 G4 G5 G2 Q9 ut uv hg hk wax1 wax2 wax3 m0 m4 k7
     ·rcases nu with m1|m1
      ·obtain ⟨m4,m9,u9,k7⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m8 m4
      ·obtain ⟨m4,m9,u9,k7⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg m8 m4
   ·rcases nu2 with m0|m0
    ·rcases nu with m2|m2
     ·obtain ⟨m1,u3,k0,k8⟩:=eqn2
      exact FQ.g19 _k39 10 F4 F1 F6 F3 G4 G5 G2 Q9 Q6 un av hg hs wax1 wax2 wax3 m0 m1 k8
     ·rcases nearDiv53 nuq2 with m1|⟨m1,u3⟩
      ·obtain ⟨m4,m9,u9,k7⟩:=eqn2
       exact FQ.g19 _k39 11 F4 F1 F6 F3 G4 G5 G2 Q9 Q6 un av hs m5 wax1 wax2 wax3 m0 m1 k7
      ·obtain ⟨m4,m9,u9,k7⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 3 hg u3 m4
    ·rcases nearDiv53 nuq2 with m2|⟨m2,m8⟩
     ·rcases nu with m1|m1
      ·obtain ⟨m4,m9,u9,k7⟩:=eqn2
       exact FQ.g19 _k39 12 F4 F1 F6 F3 G4 G5 G2 Q9 Q6 un av hg hs wax0 wax1 wax2 wax3 m1 k7
      ·obtain ⟨m4,m9,u9,k7⟩:=eqn2
       exact FQ.g18 _k36 2 F4 F1 F6 F3 G4 G5 G2 Q9 ut uv hk m5 wax1 wax2 wax3 m0 m2 k7
     ·rcases nu with m1|m1
      ·obtain ⟨m4,m9,u9,k7⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 3 hg m8 m4
      ·obtain ⟨m4,m9,u9,k7⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 3 hg m8 m4
   ·rcases nu2 with m0|m0
    ·rcases nu with m2|m2
     ·obtain ⟨m1,u3,k0⟩:=eqn2
      exact FQ.g19 _k39 13 F4 F1 F6 F3 G4 G5 G2 Q9 un ut av hg hs rv lmu2 xmu2 wax2 m0 k0
     ·obtain ⟨m1,u3,k0⟩:=eqn2
      exact FQ.g19 _k39 13 F4 F1 F6 F3 G4 G5 G2 Q9 un ut av hg hs rv lmu2 xmu2 wax2 m0 k0
    ·rcases nu with m2|m2
     ·obtain ⟨m1,u3,k0⟩:=eqn2
      exact FQ.g19 _k39 13 F4 F1 F6 F3 G4 G5 G2 Q9 un ut av hg hs rv lmu xmu wax2 m2 k0
     ·obtain ⟨m1,u3,k0⟩:=eqn2
      rcases h.vCases with m4|⟨m4,m9,u9,k7,p9,p6⟩
      ·rcases nearDiv53 nuq2 with u0|⟨u0,k3⟩
       ·exact FQ.g18 _k36 3 F4 F1 F6 G4 G5 G2 Q9 um ut hk m5 wax0 wax1 wax2 m0 k0 m4 u0
       ·rcases nearDiv53 nuq with u1|⟨u1,p0⟩
        ·exact FQ.g18 _k36 3 F4 F1 F6 G4 G5 G2 Q9 um ut hk m5 wax0 wax1 wax2 m2 k0 m4 u1
        ·rcases step53 w (0) with u5|u5
         ·exact FQ.g17 _k30 13 F4 F6 G4 G2 Q9 Q6 un uk ue hk m5 wax0 wax1 wax2 k0 m4 u5
         ·rcases h.uCases with u8|⟨u8,n2,n7,n5,n8⟩
          ·rcases step53 i (0) with k1|k1
           ·exact FQ.g17 _k30 14 F4 F1 h.q.hv.1 G4 G5 G2 Q9 Q6 hk m5 wax0 wax1 wax2 k0 u5 u8 k1
           ·exact FQ.g17 _k30 15 F4 F1 G4 G5 G2 Q9 Q6 re hk m5 wax0 wax1 wax2 k0 m4 u8 k1
          ·exact FQ.g17 _k30 16 F4 F1 F6 G4 G2 Q9 uk ur hk m5 wax0 wax1 wax2 k0 m4 u8 n2
      ·have vr:=hv m4
       rcases nearDiv53 nuq2 with u0|⟨u0,k3⟩
       ·exact FQ.g18 _k36 4 F4 F1 F6 G4 G5 G2 Q9 Q6 hk m5 wax0 wax1 wax2 m0 k0 m4 p6 u0
       ·rcases nearDiv53 nuq with u1|⟨u1,p0⟩
        ·exact FQ.g18 _k36 4 F4 F1 F6 G4 G5 G2 Q9 Q6 hk m5 wax0 wax1 wax2 m2 k0 m4 p6 u1
        ·rcases splitGap53 h.q.hp (by decide) (0) with u5|u5
         ·exact _P fun z=>FQ.f2 _k1 0 F1 vr u5
         ·rcases step53 k (2) with u8|u8
          ·exact _P fun z=>FQ.f6 _k6 9 F6 ie hk m4 k7 u5 u8
          ·exact FQ.g17 _k30 17 F4 F1 F6 G4 G2 Q9 Q6 hk m5 wax0 wax1 wax2 k0 m4 p6 u5 u8
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m0|m0
   ·rcases nu with m2|m2
    ·exact FQ.g20 _k41 0 F1 F6 G4 G5 G2 Q9 Q6 un av cm ie hs hX lmu2 xmu2 m5 y2 y m0 m2
    ·exact FQ.g20 _k41 1 F1 F6 G4 G5 G2 Q9 Q6 un uv av cm hk lmu2 xmu2 lmu m5 y2 y m0 m2
   ·rcases nearDiv53 nuq2 with m2|⟨m2,m8⟩
    ·rcases nu with m1|m1
     ·exact FQ.g20 _k41 2 F1 F6 G4 G5 G2 Q9 Q6 un uv av cm hk lmu xmu m5 y2 y m0 m2 m1
     ·exact FQ.g19 _k40 0 F1 F6 F3 G4 G5 G2 Q9 Q6 uv cm hk lmu2 xmu2 m5 y2 y m0 m2 m1
    ·rcases nu with m1|m1
     ·exact FQ.g20 _k41 3 F1 F6 G4 G5 G2 Q9 Q6 un av cm ie hk rv lmu xmu m5 y2 y m8 m1
     ·rcases h.bucket hg with m4|⟨m4,m9⟩|⟨m4,m9⟩|⟨m4,m9⟩
      ·exact _P fun z=>FQ.f1 _k0 1 m5 m4
      ·exact FQ.g19 _k40 1 F1 F6 G4 G5 G2 Q9 ut uv ue hk rv xmu2 m5 y2 y m2 m8 m1 m9
      ·rcases h.vCases with u0|⟨u0,k3,p2,p3,n6,n4⟩
       ·rcases nearDiv53 nuq with u1|⟨u1,p0⟩
        ·exact FQ.g19 _k40 2 F1 F6 G4 G5 G2 Q9 um ut hk xmu2 y2 y m2 m8 m1 m4 m9 u0 u1
        ·rcases step53 w (0) with u5|u5
         ·exact FQ.g19 _k40 3 F6 G4 G2 Q9 Q6 un uk ue hk xmu y2 y m8 m4 m9 u0 u1 p0 u5
         ·rcases h.uCases with u8|⟨u8,n2,n7,n5,n8⟩
          ·rcases step53 i (0) with k1|k1
           ·exact FQ.g19 _k40 4 F1 h.q.hv.1 G4 G5 G2 Q9 Q6 hk xmu y2 y m8 m4 m9 u1 p0 u5 u8 k1
           ·exact FQ.g19 _k40 5 F1 G4 G5 G2 Q9 Q6 re hk xmu y2 y m8 m4 m9 u0 u1 p0 u8 k1
          ·exact FQ.g19 _k40 6 F1 F6 G4 G2 Q9 uk ur hk xmu y2 y m8 m4 m9 u0 u1 p0 u8 n2
       ·have vr:=hv u0
        rcases nearDiv53 nuq with u1|⟨u1,p0⟩
        ·exact FQ.g19 _k40 7 F1 F6 G4 G5 G2 Q9 Q6 hk xmu2 y2 y m2 m8 m1 m4 m9 u0 n4 u1
        ·rcases splitGap53 h.q.hp (by decide) (0) with u5|u5
         ·exact _P fun z=>FQ.f2 _k1 0 F1 vr u5
         ·rcases step53 k (2) with u8|u8
          ·exact _P fun z=>FQ.f6 _k6 9 F6 ie hk u0 p3 u5 u8
          ·exact FQ.g19 _k40 8 F1 F6 G4 G2 Q9 Q6 hk xmu y2 y m8 m4 m9 u0 n4 u1 p0 u5 u8
      ·exact FQ.g19 _k40 9 F1 F6 G4 G5 G2 Q9 ut uv ue cm hk rv xmu2 y2 y m2 m8 m1 m9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.pay.pole.1;have Q8:=h.pay.floor;have Q9:=h.pay.pos;have F1:=h.q.he.2;have F2:=h.q.hv.1;have F3:=h.q.hv.2;have F4:=h.q.hc;have F5:=h.q.hL;have F6:=h.q.hi;have F8:=h.q.ha;have F9:=h.q.hX;have G2:=h.cz;have G4:=h.b0;have G5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m5|⟨m5,k5⟩|⟨m5,k5⟩|⟨m5,k5⟩
  ·have extra:=mainY m5
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one m5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k8 2 F2 F3 F8 G4 G5 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k8 3 F2 F3 F8 G4 G5 hg hw high.eq wax0
   ·obtain ⟨m0,m6,u2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases h.vCases with m2|⟨m2,m8,u7,u6,p4,p5⟩
    ·rcases step53 r (1023) with m1|m1
     ·exact _P fun z=>FQ.f8 _k8 11 F2 F3 F8 G4 G5 hg high.eq wax0 m1
     ·rcases h.uCases with m4|⟨m4,m9,u9,k7,p9⟩
      ·rcases splitGap53 h.q.hp (by decide) (511) with u0|u0
       ·exact _P fun z=>FQ.f2 _k1 11 F1 m1 u0
       ·exact _P fun z=>FQ.f7 _k7 6 F2 F3 G4 G5 ie hw wax0 u0
      ·exact _P fun z=>FQ.f8 _k8 12 F2 F3 G4 G5 hg hw high.eq wax0 u9
    ·exact _P fun z=>FQ.f5 _k5 2 hg hw high.eq wax0 m8 u6
   ·obtain ⟨m0,m6⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact FQ.g18 _k36 5 F4 F5 F9 F1 F6 F3 G4 G2 Q9 Q6 ut av hg la high.eq wax0 wax1 m6
   ·obtain ⟨m0,m6,u2,u4⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g18 _k36 6 F4 F1 F6 F3 G4 G2 Q9 Q6 ut av hg la high.eq wax0 wax1 wax2 wax3 u4
   ·obtain ⟨m0,m6,u2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (358) with m2|m2
    ·rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
     ·exact FQ.g18 _k36 7 F4 F5 F1 F6 F8 G4 G2 Q9 ut av hg la high.eq wax0 wax1 wax2 u2 m1
     ·exact _P fun z=>FQ.f6 _k6 3 F1 hg high.eq wax0 m2 u3 k8
    ·rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
     ·exact FQ.g17 _k30 18 F4 F5 F1 F6 G4 G5 G2 Q9 um ut m5 wax0 wax1 wax2 u2 m2 m1
     ·exact FQ.g18 _k36 8 F4 F5 F6 G4 G2 Q9 Q6 ie high.eq m5 wax0 wax1 wax2 u2 m2 m1 u3 k2
   ·rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4,k9⟩|⟨m0,m6,u2,u4,k9⟩
    ·obtain ⟨m2,m8,u7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
     ·rcases splitGap53 h.modT (by decide) (76) with m4|m4
      ·rcases h.uCases with u0|⟨u0,k3,p2,p3,n6⟩
       ·rcases splitGap53 h.q.hp (by decide) (340) with u1|u1
        ·exact _P fun z=>FQ.f6 _k6 0 F1 F2 F3 F8 hg lm u1
        ·rcases step53 p (1319) with u5|u5
         ·rcases step53 a (1) with u8|u8
          ·exact _P fun z=>FQ.f11 _k10 0 F2 ie lm high.eq m5 wax0 m6 m4 u0 u1 u5 u8
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with k1|k1
           ·exact _P fun z=>FQ.f2 _k1 4 ay u8 k1
           ·rcases step53 k (852) with k4|k4
            ·exact _P fun z=>FQ.f8 _k8 8 F2 F3 ie lm high.eq m5 wax0 k4
            ·exact FQ.g18 _k36 9 F4 F9 F1 G4 G2 high.eq high.w5 m5 wax0 wax1 wax2 m6 u7 m1 m4 u0 u5 k4
         ·rcases step53 w (1366) with u8|u8
          ·rcases step53 a (0) with k1|k1
           ·rcases step53 r (682) with k4|k4
            ·exact _P fun z=>FQ.f6 _k6 10 F2 F8 hg ie lm u1 k4
            ·exact FQ.g18 _k36 10 F4 F9 F1 F6 G4 G2 high.eq m5 wax0 wax1 wax2 m6 u7 m1 m4 u0 k1 k4
           ·rcases step53 i (0) with k4|k4
            ·exact FQ.g18 _k36 11 F4 F9 F1 G4 G2 lm high.eq m5 wax0 wax1 wax2 m6 u7 m1 m4 u0 k1 k4
            ·exact FQ.g18 _k36 12 F4 F9 G4 G2 ie m5 wax0 wax1 wax2 m6 u7 m1 m4 u0 u1 u8 k1 k4
          ·exact FQ.g18 _k36 13 F4 F9 F1 F3 G4 G2 lm high.eq m5 wax0 wax1 wax2 m6 u7 m1 u0 u5 u8
       ·rcases splitGap53 h.q.hp (by decide) (341) with u1|u1
        ·exact _P fun z=>FQ.f6 _k6 4 F1 F2 F3 hg lm p2 u1
        ·exact FQ.g18 _k37 0 F4 F9 G4 G2 Q8 um ie lm high.eq high.w5 m5 wax0 wax1 wax2 m6 u7 m1 u1
      ·rcases splitGap53 h.q.hp (by decide) (340) with u0|u0
       ·exact _P fun z=>FQ.f6 _k6 0 F1 F2 F3 F8 hg lm u0
       ·rcases h.uCases with u1|⟨u1,p0,n0,n3,n9⟩
        ·rcases step53 k (853) with u5|u5
         ·rcases step53 p (1307) with u8|u8
          ·rcases step53 i (0) with k1|k1
           ·exact _P fun z=>FQ.f8 _k8 9 h.q.he.1 F8 Q8 high.eq high.w5 m5 wax0 u8 k1
           ·rcases step53 k (852) with k4|k4
            ·exact _P fun z=>FQ.f8 _k8 8 F2 F3 ie lm high.eq m5 wax0 k4
            ·exact FQ.g18 _k37 1 F4 F9 F1 G4 G2 Q8 high.eq m5 wax0 wax1 wax2 u7 m1 m4 u0 u1 k1 k4
          ·rcases step53 i (0) with k1|k1
           ·exact _P fun z=>FQ.f7 _k7 3 h.q.he.1 lm high.eq m5 wax0 u5 k1
           ·exact FQ.g18 _k37 2 F4 F9 F1 G4 G2 lm high.eq m5 wax0 wax1 wax2 u7 m1 m4 u0 u1 u8 k1
         ·exact FQ.g18 _k37 3 F4 F9 F1 F6 F8 G4 G2 Q8 m5 wax0 wax1 wax2 u7 m1 m4 u0 u1 u5
        ·rcases splitGap53 h.q.hp (by decide) (341) with u5|u5
         ·exact _P fun z=>FQ.f6 _k6 4 F1 F2 F3 hg lm n0 u5
         ·exact FQ.g18 _k37 4 F4 F9 F1 F6 G4 G2 Q8 um high.eq high.w5 m5 wax0 wax1 wax2 u7 m1 m4 u5
     ·exact _P fun z=>FQ.f1 _k0 2 m0 p1
    ·obtain ⟨m2,m8,u7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
     ·rcases splitGap53 h.q.hp (by decide) (340) with m4|m4
      ·exact _P fun z=>FQ.f6 _k6 0 F1 F2 F3 F8 hg lm m4
      ·rcases step53 k (853) with u0|u0
       ·rcases step53 a (0) with u1|u1
        ·exact FQ.g18 _k37 5 F4 F9 F2 G4 G2 ut high.eq high.w2 m5 wax0 wax1 wax2 m0 u4 u7 m4 u0 u1
        ·exact FQ.g18 _k37 6 F4 F9 F1 G4 G2 ut high.eq m5 wax0 wax1 wax2 m0 m6 u2 u4 u7 m1 u1
       ·exact FQ.g18 _k37 7 F4 F9 F1 F6 F8 G4 G2 ut high.eq m5 wax1 wax2 m0 u2 u4 u7 m1 u0
     ·rcases splitGap53 h.q.hp (by decide) (341) with m4|m4
      ·exact _P fun z=>FQ.f7 _k7 7 F1 F3 hg high.eq high.w2 m1 u3 m4
      ·exact FQ.g18 _k37 8 F4 F9 F6 G4 G2 Q6 ie high.eq m5 wax0 wax1 wax2 u4 u7 m1 u3 k2 m4
    ·rcases h.vCases with m2|⟨m2,m8,u7,u6,p4,p5⟩
     ·obtain ⟨m1,u3,k0,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases step53 k (853) with m4|m4
      ·exact _P fun z=>FQ.f8 _k8 4 F1 lm high.eq m5 wax0 m6 m2 m4
      ·exact FQ.g18 _k37 9 F4 F9 F1 F6 F8 G4 G2 ut high.eq m5 wax0 wax1 wax2 m0 u4 m2 k0 m4
     ·exact _P fun z=>FQ.f6 _k6 1 F1 F6 high.w2 u2 m2 m8
    ·obtain ⟨m2,m8,u7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g18 _k37 10 F4 F9 F3 G4 G2 ut ie lm high.eq m5 wax0 wax1 wax2 m0 m6 u2 u4 u7
    ·obtain ⟨m2,m8,u7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g18 _k37 11 F4 F9 F1 G4 G2 ut ie lm high.eq m5 wax0 wax1 wax2 m0 m6 u2 u4 u7
   ·rcases se m5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4,k9⟩|⟨m0,m6,u2,u4,k9⟩
     ·obtain ⟨m2,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k37 12 F4 F5 F9 F1 F3 G4 G2 Q8 uv av lm high.eq high.w2 m5 wax0 y7 m6 m8
     ·obtain ⟨m2,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k37 13 F4 F5 F9 F1 F6 G4 G2 ut av high.eq high.w2 m5 wax0 y7 m0 u2 u4 m8
     ·rcases h.vCases with m2|⟨m2,m8,u7,u6,p4,p5⟩
      ·obtain ⟨m1,u3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g18 _k37 14 F4 F5 F9 F1 F6 F8 G4 G2 ut lm high.eq m5 wax0 y7 m0 u4 m2 u3
      ·exact _P fun z=>FQ.f6 _k6 1 F1 F6 high.w2 u2 m2 m8
     ·obtain ⟨m2,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k37 15 F4 F5 F9 F3 G4 G2 ut ie lm high.eq m5 wax0 y7 m0 m6 u2 u4 m8
     ·obtain ⟨m2,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k37 16 F4 F5 F9 F1 G4 G2 ut ie lm high.eq m5 wax0 y7 m0 m6 u2 u4 m8
    ·rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4,k9⟩|⟨m0,m6,u2,u4,k9⟩
     ·obtain ⟨m2,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k37 17 F4 F5 F9 F1 F3 G4 G2 Q8 uv av lm high.eq high.w2 m5 wax1 ge8 m6 m8
     ·obtain ⟨m2,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k37 18 F4 F5 F9 F1 F6 G4 G2 ut av high.eq high.w2 m5 wax1 ge8 m0 u2 u4 m8
     ·rcases h.vCases with m2|⟨m2,m8,u7,u6,p4,p5⟩
      ·obtain ⟨m1,u3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g18 _k37 19 F4 F5 F9 F1 F6 F8 G4 G2 ut lm high.eq m5 wax1 ge8 m0 u4 m2 u3
      ·exact _P fun z=>FQ.f6 _k6 1 F1 F6 high.w2 u2 m2 m8
     ·obtain ⟨m2,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k37 20 F4 F5 F9 F3 G4 G2 ut ie lm high.eq m5 wax1 ge8 m0 m6 u2 u4 m8
     ·obtain ⟨m2,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k37 21 F4 F5 F9 F1 G4 G2 ut ie lm high.eq m5 wax1 ge8 m0 m6 u2 u4 m8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k37 22 F5 F9 F1 F6 F3 G4 G5 G2 Q9 ut av la high.eq high.w2 m5 k5 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k37 23 F5 F9 F1 F6 F3 G4 G5 G2 Q9 ut av la high.eq high.w2 m5 k5 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k37 24 F5 F9 F1 F6 F3 G4 G5 G2 Q9 Q6 un av high.eq high.w2 m5 k5 y y2
theorem cLocalG256At1024x65_8:MixRules62 .skip 1024 ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.pay.pole.1;have Q8:=h.pay.floor;have F0:=h.q.he.1;have F1:=h.q.he.2;have F2:=h.q.hv.1;have F3:=h.q.hv.2;have F4:=h.q.hc;have F6:=h.q.hi;have F9:=h.q.hX;have G1:=h.limit;have G2:=h.cz;have G3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m3,m7,k6,p8⟩|⟨m3,m7⟩|⟨m3,m7⟩|⟨m3,m7⟩|⟨m3,m7⟩
  ·exact FQ.g14 _k11 8 F4 F6 F2 h.q.hs G3 G2 h.pay.pos Q6 un ezr erz m3 k6 p8
  ·rcases h.noGPay with m0|⟨m0,m6⟩|m0
   ·exact _P fun z=>FQ.f8 _k8 0 F0 F2 F3 h.b0 h.so az hz.hw m3 m0
   ·exact FQ.g15 _k13 15 F4 F9 F0 F2 F3 h.q.hr G3 G2 Q8 av ezr erz m3 m7 m6
   ·rcases h.zeros60 with ⟨m2,m8⟩|⟨m2,m8⟩|⟨m2,m8,u7,u6⟩|⟨m2,m8,u7,u6⟩|⟨m2,m8,u7,u6⟩|⟨m2,m8,u7,u6⟩|⟨m2,m8,u7,u6⟩
    ·exact FQ.g15 _k13 16 F4 F9 F0 F2 F3 h.q.hr G3 G2 av ezr erz m3 m7 m0 m8
    ·exact FQ.g15 _k13 17 F4 F9 F1 F6 G3 G2 G1 Q6 un ez ezr m3 m7 m0 m8
    ·exact FQ.g15 _k13 18 F4 F9 F0 F6 F2 h.q.hr G3 G2 G1 ut erz m3 m7 m2 u6
    ·exact FQ.g16 _k20 27 F4 F9 F1 F2 G3 G2 Q6 h.oddLimit un ay ez ezr erz m3 m7 u6
    ·exact FQ.g15 _k13 19 F4 F9 F2 h.q.hr G3 G2 ut ue ezr erz m3 m7 m2 u7 u6
    ·rcases step53 p (5019) with m1|m1
     ·rcases h.vCases with m4|⟨m4,m9,u9,k7,p9,p6⟩
      ·rcases h.neg hz with u0|⟨u0,k3⟩
       ·rcases step53 a (3) with u1|u1
        ·exact FQ.g15 _k13 20 F4 F9 G3 G2 G1 ut ez m3 m7 m2 u6 m1 m4 u0 u1
        ·exact FQ.g15 _k13 21 F4 F9 F1 F6 G3 G2 G1 ut erz m3 m7 m2 u6 m4 u1
       ·exact FQ.g15 _k13 22 F4 F9 F1 G3 G2 G1 Q6 ut ue ez m3 m7 u6 m4 u0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m4
       exact FQ.g15 _k13 23 F4 F9 F6 G3 G2 Q6 m3 m7 u6 m1 m4 m9 p6 ve vr
     ·exact FQ.g15 _k13 24 F4 F9 F6 F2 G3 G2 G1 Q6 un ezr erz m3 m7 u6 m1
    ·exact FQ.g15 _k13 25 F4 F9 F1 F6 G3 G2 G1 Q6 un ez ezr erz m3 m7 u6
  ·exact FQ.g15 _k13 26 F4 F9 F2 G3 G2 Q8 um rb ez ezr erz az hz.hw m3 m7
  ·exact FQ.g15 _k13 27 F4 F9 F0 F2 F3 G3 G2 Q8 um rb ezr erz az m3 m7
  ·exact FQ.g14 _k11 9 F4 F9 F1 F6 G3 G2 h.pay.pos ut uk ez kz kwz m3 m7
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q9:=h.pay.pos;have F1:=h.q.he.2;have F3:=h.q.hv.2;have F6:=h.q.hi;have F9:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m3,m7⟩|⟨m3,m7⟩|⟨m3,m7,k6⟩|⟨m3,m7,k6⟩|⟨m3,m7⟩
  ·rcases hf with m0|m0
   ·exact FQ.g15 _k13 28 F9 F1 F6 F3 h.q.hK h.b0 h.so h.cz Q9 ut uv cm hg m7 m0
   ·exact FQ.g16 _k20 28 F9 F1 F6 h.q.hv.1 h.q.ha h.b0 h.so h.cz Q9 h.pay.pole.1 av cm hg m3 m7 m0
  ·exact FQ.g15 _k13 29 F9 F1 F6 F3 h.b0 h.so h.cz Q9 ut uv cm gr her m3 m7
  ·exact FQ.g15 _k13 30 F9 F1 F6 F3 h.b0 h.so h.cz Q9 ut uv cm gr her m3 k6
  ·exact FQ.g16 _k20 29 F9 F1 F6 F3 h.bi h.cz h.pay.floor ut uv av cm gr her hw m3 k6
  ·exact FQ.g16 _k20 30 F9 F1 F6 F3 h.bi h.cz h.pay.floor ut uv av cm gr her hw m3 m7
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.pay.pole.1;have Q9:=h.pay.pos;have F1:=h.q.he.2;have F2:=h.q.hv.1;have F4:=h.q.hc;have F6:=h.q.hi;have G2:=h.cz;have G3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m5|m5
  ·specialize eqn m5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact FQ.g17 _k30 19 F4 F1 F6 F2 h.q.ha G3 G2 Q9 Q6 av hg hk hs hX wax0 wax1 m0
    ·exact FQ.g16 _k20 31 F4 F1 F6 h.q.hv.2 G3 G2 Q9 ut uv hg hk hs hX wax0 wax1 m0
   ·rcases nu with m0|m0
    ·exact FQ.g17 _k30 20 F4 F1 F6 F2 h.q.ha G3 G2 Q9 Q6 av hg hk hs wax0 wax2 wax3 m0
    ·exact FQ.g16 _k21 0 F4 F1 F6 h.q.hv.2 G3 G2 Q9 ut uv hg hk hs wax0 wax2 wax3 m0
   ·rcases nu with m0|m0
    ·exact FQ.g17 _k30 21 F4 F1 F6 F2 h.q.ha G3 G2 Q9 Q6 av hg hk hs wax0 wax2 wax3 m0
    ·exact FQ.g16 _k21 1 F4 F1 F6 h.q.hv.2 G3 G2 Q9 ut uv hg hk hs wax0 wax2 wax3 m0
   ·rcases h.vCases with m0|⟨m0,m6,u2,u4,k9,Q1⟩
    ·rcases step53 k (0) with m2|m2
     ·rcases h.uCases with m1|⟨m1,u3,k0,k8,p1⟩
      ·rcases step53 i (0) with m4|m4
       ·exact FQ.g15 _k13 31 F4 F2 h.b0 h.so G2 Q9 Q6 un ue hk m5 wax1 wax2 m2 m4
       ·exact FQ.g15 _k14 0 F4 F1 h.b0 h.so G2 Q9 Q6 re hk m5 wax1 wax2 m0 m1 m4
      ·exact FQ.g15 _k14 1 F4 F1 G3 G2 Q9 uk hk m5 wax1 wax2 m0 m2 m1 u3 k8
     ·exact FQ.g15 _k14 2 F4 F1 F6 G3 G2 Q9 re ut ue hk m5 wax1 wax2 m0 m2
    ·have vr:=hv m0
     rcases splitGap53 h.q.hp (by decide) (0) with m2|m2
     ·exact _P fun z=>FQ.f2 _k1 0 F1 vr m2
     ·exact FQ.g15 _k14 3 F4 F1 F6 h.b0 h.so G2 Q9 Q6 hs m5 wax1 wax2 m0 Q1 m2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact FQ.g17 _k30 22 F1 F6 F2 h.q.ha G3 G2 Q9 Q6 re av cm hk hs xmu m5 y m0
   ·exact FQ.g16 _k21 2 F1 F6 G3 G2 Q9 Q6 ut ue cm hk hs rv xmu m5 y m0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.pay.pole.1;have Q8:=h.pay.floor;have Q9:=h.pay.pos;have F0:=h.q.he.1;have F1:=h.q.he.2;have F2:=h.q.hv.1;have F3:=h.q.hv.2;have F4:=h.q.hc;have F6:=h.q.hi;have F8:=h.q.ha;have F9:=h.q.hX;have G2:=h.cz;have G3:=h.bi;have G4:=h.b0;have G5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m5|⟨m5,k5⟩|⟨m5,k5⟩|⟨m5,k5⟩
  ·have extra:=mainY m5
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one m5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k8 2 F2 F3 F8 G4 G5 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k8 3 F2 F3 F8 G4 G5 hg hw high.eq wax0
   ·exact FQ.g16 _k21 3 F4 F9 F1 F2 G4 G5 G2 Q9 ut av hg la hw high.eq wax0 wax2
   ·rcases h.uCases with m0|⟨m0,m6,u2,u4,k9⟩
    ·rcases splitGap53 h.q.hp (by decide) (460) with m2|m2
     ·exact FQ.g16 _k21 4 F4 F9 F1 F2 F8 G4 G5 G2 Q9 Q6 hg high.eq wax0 wax1 m0 m2
     ·exact FQ.g15 _k14 4 F4 F9 F1 F6 G4 G5 G2 Q9 Q6 un uv m5 wax0 wax1 m2
    ·exact FQ.g16 _k21 5 F4 F9 F1 F6 F2 G4 G5 G2 Q9 um hg high.eq wax0 wax1 m6 u2
   ·rcases h.uCases with m0|⟨m0,m6,u2,u4,k9⟩
    ·rcases step53 r (819) with m2|m2
     ·exact FQ.g16 _k21 6 F4 F1 F2 F8 G4 G2 Q9 Q6 hg la high.eq wax0 wax2 wax3 m0 m2
     ·exact FQ.g16 _k21 7 F4 F1 F6 G4 G2 Q9 Q6 av hg la high.eq wax0 wax2 wax3 m0 m2
    ·exact FQ.g16 _k21 8 F4 F1 F6 F2 G4 G5 G2 Q9 um hg high.eq wax0 wax2 wax3 m6 u2
   ·exact FQ.g16 _k21 9 F4 F1 F6 F2 G4 G5 G2 Q9 ut av hg la high.eq wax0 wax1 wax2
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se m5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4,k9⟩|⟨m0,m6,u2,u4,k9⟩
     ·rcases h.vCases with m2|⟨m2,m8,u7,u6,p4,p5⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with m1|m1
       ·exact _P fun z=>FQ.f6 _k6 0 F1 F2 F3 F8 hg lm m1
       ·rcases h.uCases with m4|⟨m4,m9,u9,k7,p9⟩
        ·rcases step53 T (760) with u0|u0
         ·rcases step53 p (3351) with u1|u1
          ·rcases step53 a (1) with u5|u5
           ·exact _P fun z=>FQ.f11 _k10 1 F2 un ie lm high.eq m5 wax0 m6 m1 u0 u1 u5
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u8|u8
            ·exact _P fun z=>FQ.f2 _k1 4 ay u5 u8
            ·rcases step53 k (1108) with k1|k1
             ·exact _P fun z=>FQ.f8 _k8 13 F2 F3 ie lm high.eq m5 wax0 k1
             ·exact FQ.g16 _k21 10 F4 F9 F1 G3 G2 un high.eq high.w5 m5 eq7 y7 m6 m2 u0 u1 k1
          ·rcases step53 w (1366) with u5|u5
           ·rcases step53 k (1108) with u8|u8
            ·exact _P fun z=>FQ.f8 _k8 14 F2 ie lm high.eq m5 wax0 m1 u5 u8
            ·rcases step53 b (0) with k1|k1
             ·rcases step53 i (0) with k4|k4
              ·rcases step53 p (3406) with n1|n1
               ·rcases step53 k (1109) with p7|p7
                ·exact _P fun z=>FQ.f7 _k7 8 F0 lm high.eq m5 wax0 k4 p7
                ·exact _P fun z=>FQ.f9 _k9 1 F0 un high.eq m5 eq7 m6 u0 u5 n1 p7
               ·rcases step53 k (1109) with p7|p7
                ·exact _P fun z=>FQ.f7 _k7 8 F0 lm high.eq m5 wax0 k4 p7
                ·exact FQ.g16 _k21 11 F4 F9 F1 F6 F8 G2 m5 eq7 y7 m6 m2 m1 m4 u0 k1 p7
              ·exact FQ.g16 _k21 12 F4 F9 F1 G2 high.eq m5 y7 m6 m2 m1 m4 u0 u5 u8 k1 k4
             ·exact FQ.g16 _k21 13 F4 F9 F1 G3 G2 high.eq m5 y7 m6 m2 m1 m4 u0 u5 u8 k1
           ·rcases splitGap53 h.q.hp (by decide) (341) with u8|u8
            ·exact _P fun z=>FQ.f7 _k7 9 F1 F2 F3 lm high.eq m5 u5 u8
            ·exact FQ.g16 _k21 14 F4 F9 G3 G2 Q8 ie high.eq high.w5 m5 wax0 y7 m6 m2 m4 u1 u8
         ·rcases step53 k (1108) with u1|u1
          ·exact _P fun z=>FQ.f8 _k8 13 F2 F3 ie lm high.eq m5 wax0 u1
          ·rcases step53 p (3355) with u5|u5
           ·rcases step53 b (0) with u8|u8
            ·rcases step53 i (0) with k1|k1
             ·exact _P fun z=>FQ.f8 _k8 15 F0 Q8 high.eq high.w5 m5 wax0 u1 u5 k1
             ·rcases splitGap53 h.modT (by decide) (190) with k4|k4
              ·exact _P fun z=>FQ.f2 _k1 12 m4 u0 k4
              ·exact FQ.g16 _k21 15 F4 F9 F1 G2 Q8 high.eq m5 eq7 y7 m2 m1 m4 u1 u8 k1 k4
            ·rcases splitGap53 h.modT (by decide) (190) with k1|k1
             ·exact _P fun z=>FQ.f2 _k1 12 m4 u0 k1
             ·exact FQ.g16 _k21 16 F4 F9 F1 G3 G2 Q8 high.eq m5 eq7 y7 m2 m1 m4 u1 u8 k1
           ·rcases step53 b (0) with u8|u8
            ·rcases step53 i (0) with k1|k1
             ·rcases splitGap53 h.modT (by decide) (190) with k4|k4
              ·exact _P fun z=>FQ.f2 _k1 12 m4 u0 k4
              ·rcases step53 k (1109) with n1|n1
               ·exact _P fun z=>FQ.f7 _k7 8 F0 lm high.eq m5 wax0 k1 n1
               ·exact FQ.g16 _k21 17 F4 F9 F1 F6 F8 G2 Q8 hg high.eq eq7 y7 m2 m4 u8 k4 n1
             ·rcases splitGap53 h.modT (by decide) (190) with k4|k4
              ·exact _P fun z=>FQ.f2 _k1 12 m4 u0 k4
              ·exact FQ.g15 _k14 5 F4 F9 F1 G2 m5 eq7 y7 m2 m1 m4 u1 u5 u8 k1 k4
            ·rcases splitGap53 h.modT (by decide) (190) with k1|k1
             ·exact _P fun z=>FQ.f2 _k1 12 m4 u0 k1
             ·exact FQ.g15 _k14 6 F4 F9 F1 G3 G2 m5 eq7 y7 m2 m1 m4 u1 u5 u8 k1
        ·rcases splitGap53 h.q.hp (by decide) (341) with u0|u0
         ·exact _P fun z=>FQ.f6 _k6 4 F1 F2 F3 hg lm u9 u0
         ·rcases step53 T (760) with u1|u1
          ·rcases splitGap53 h.modT (by decide) (189) with u5|u5
           ·exact FQ.g16 _k21 18 F4 F9 G3 G2 um ie lm high.eq high.w5 m5 wax0 y7 m6 m2 u0 u5
           ·exact _P fun z=>FQ.f2 _k1 13 m4 u1 u5
          ·rcases splitGap53 h.modT (by decide) (189) with u5|u5
           ·exact _P fun z=>FQ.f2 _k1 14 um u1 u5
           ·exact FQ.g16 _k21 19 F4 F9 F1 F3 G3 G2 Q8 um high.eq high.w5 m5 wax0 y7 m2 u0 u5
      ·exact _P fun z=>FQ.f1 _k0 2 m0 p4
     ·rcases splitGap53 h.q.hp (by decide) (340) with m2|m2
      ·exact _P fun z=>FQ.f6 _k6 0 F1 F2 F3 F8 hg lm m2
      ·rcases h.vCases with m1|⟨m1,u3,k0,k8,p1,k2⟩
       ·rcases step53 k (1109) with m4|m4
        ·rcases step53 a (0) with u0|u0
         ·rcases step53 r (682) with u1|u1
          ·exact _P fun z=>FQ.f5 _k5 3 F8 hg high.eq m6 m2 u1
          ·exact _P fun z=>FQ.f5 _k5 4 high.eq m5 wax0 m4 u0 u1
         ·exact FQ.g16 _k21 20 F4 F9 F3 G3 G2 ut high.eq m5 wax0 y7 m0 m6 u2 u4 m1 u0
        ·exact FQ.g16 _k21 21 F4 F9 F1 F6 F8 G3 G2 ut high.eq m5 eq7 y7 m0 u4 m1 m4
       ·exact FQ.g16 _k21 22 F4 F9 F1 F6 G3 G2 Q6 high.eq high.w2 m5 wax0 y7 u4 m1 u3 k2
     ·rcases h.vCases with m2|⟨m2,m8,u7,u6,p4,p5⟩
      ·rcases step53 k (1109) with m1|m1
       ·exact _P fun z=>FQ.f8 _k8 16 F1 lm high.eq m5 wax0 m6 m2 m1
       ·exact FQ.g16 _k21 23 F4 F9 F1 F6 F8 G3 G2 ut high.eq m5 eq7 y7 m0 u4 m2 m1
      ·exact _P fun z=>FQ.f6 _k6 1 F1 F6 high.w2 u2 m2 m8
     ·exact FQ.g16 _k21 24 F4 F9 F3 G3 G2 ut ie lm high.eq m5 wax0 y7 m0 m6 u2 u4
     ·exact FQ.g16 _k21 24 F4 F9 F3 G3 G2 ut ie lm high.eq m5 wax0 y7 m0 m6 u2 u4
    ·rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4⟩|⟨m0,m6,u2,u4,k9⟩|⟨m0,m6,u2,u4,k9⟩
     ·exact FQ.g16 _k21 25 F4 F9 F1 F3 G3 G2 Q8 uv av lm high.eq high.w2 m5 wax1 ge8 m6
     ·exact FQ.g16 _k21 26 F4 F9 F2 F3 F8 G3 G2 ut high.eq high.w2 m5 wax1 ge8 m0 u2 u4
     ·exact FQ.g16 _k21 27 F4 F9 F1 F6 G3 G2 Q6 ut uv high.eq high.w2 high.w5 m5 wax1 ge8 u4
     ·exact FQ.g16 _k21 28 F4 F9 F3 G3 G2 ut ie lm high.eq m5 wax1 ge8 m0 m6 u2 u4
     ·exact FQ.g16 _k21 29 F4 F9 F1 G3 G2 ut ie lm high.eq m5 wax1 ge8 m0 m6 u2 u4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m5 with m0|⟨m0,m6⟩|m0
   ·exact FQ.g16 _k21 30 F9 F1 F6 F2 G4 G5 G2 Q9 ut av la high.eq m5 k5 y m0
   ·exact FQ.g16 _k21 31 F9 F1 F6 F2 G4 G5 G2 Q9 ut av la high.eq m5 k5 y m0
   ·exact FQ.g16 _k22 0 F9 F1 F3 G3 G2 Q6 Q8 ut av lm high.eq high.w2 m5 k5 y m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m5 with m0|⟨m0,m6,u2⟩|m0
   ·exact FQ.g16 _k22 1 F9 F1 F6 F2 G4 G5 G2 Q9 ut av la high.eq m5 k5 y m0
   ·rcases h.uCases with m2|⟨m2,m8,u7,u6,p4⟩
    ·rcases splitGap53 h.q.hp (by decide) (1023) with m1|m1
     ·exact _P fun z=>FQ.f6 _k6 5 F1 F2 F3 F8 lm m5 m1
     ·rcases h.vCases with m4|⟨m4,m9,u9,k7,p9,p6⟩
      ·rcases h.highCash64 high with ⟨u0,k3⟩|u0|⟨u0,k3,p2,p3⟩|⟨u0,k3,p2,p3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with u1|u1
        ·exact _P fun z=>FQ.f2 _k1 5 m2 u0 u1
        ·exact FQ.g16 _k22 2 F1 F6 G3 G2 Q9 lm high.eq m5 k5 y m0 u2 m2 m1 m4 u1
       ·rcases h.mains60 high with ⟨u1,p0⟩|⟨u1,p0,n0,n3⟩|⟨u1,p0,n0,n3⟩|⟨u1,p0,n0,n3,n9⟩|⟨u1,p0,n0,n3,n9⟩
        ·exact FQ.g16 _k22 3 F6 G3 G2 Q9 lm high.eq m5 k5 y m0 u2 m2 m1 m4 u0 u1
        ·rcases step53 r (2048) with u5|u5
         ·exact FQ.g15 _k14 7 F6 F2 G3 G2 Q9 Q6 high.w2 m5 k5 y m0 u2 m2 m1 u5
         ·exact FQ.g16 _k22 4 F1 F6 G3 G2 Q9 Q6 high.eq m5 k5 y m0 u2 m2 m4 u0 u5
        ·rcases step53 w (4096) with u5|u5
         ·exact FQ.g16 _k22 5 F6 G3 G2 Q9 Q6 high.eq m5 k5 y m0 u2 m2 m1 m4 n0 u5
         ·exact _P fun z=>FQ.f9 _k9 0 F2 G4 G5 high.eq m5 m0 m1 u0 p0 u5
        ·exact _P fun z=>FQ.f7 _k7 4 F2 ie lm high.eq u0 p0
        ·exact _P fun z=>FQ.f7 _k7 4 F2 ie lm high.eq u0 p0
       ·exact FQ.g16 _k22 6 F6 G4 G5 G2 Q9 Q6 high.eq m5 k5 y m0 u2 m2 m4 k3 p2
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u1|u1
        ·exact _P fun z=>FQ.f2 _k1 6 ay k3 u1
        ·rcases step53 k (2048) with u5|u5
         ·rcases step53 i (0) with u8|u8
          ·exact _P fun z=>FQ.f8 _k8 10 F2 G4 G5 high.eq m5 m0 k3 u5 u8
          ·exact FQ.g15 _k14 8 F1 G4 G5 G2 Q9 Q6 m5 k5 y m0 u2 m2 m1 m4 u8
         ·exact FQ.g16 _k22 7 F1 F6 G3 G2 Q9 Q6 high.eq m5 k5 y m0 u2 m2 m4 k3 u5
      ·rcases splitGap53 h.q.hp (by decide) (1024) with u0|u0
       ·exact _P fun z=>FQ.f7 _k7 5 F1 F3 high.eq high.w2 m5 m4 m9 u0
       ·exact FQ.g16 _k22 8 F6 G3 G2 Q6 Q8 ie high.eq m5 k5 y m0 u2 m2 m4 m9 u0
    ·rcases splitGap53 h.q.hp (by decide) (1024) with m1|m1
     ·exact _P fun z=>FQ.f6 _k6 6 F1 F2 F3 lm m5 u7 m1
     ·exact FQ.g15 _k14 9 F1 F6 G4 G5 G2 Q9 uv m5 k5 y m0 u2 m2 m8 m1
   ·exact FQ.g16 _k22 9 F9 F1 F3 G3 G2 Q6 Q8 ut av lm high.eq high.w2 m5 k5 y m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k22 10 F9 F1 F6 G4 G2 Q9 un ut av cm lm la high.eq high.w2 k5 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

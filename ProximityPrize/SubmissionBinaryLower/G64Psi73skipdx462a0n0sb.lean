import ProximityPrize.SubmissionBinaryLower.Narrow73
import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F434_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def lD:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)
def lE:=m 4 (a (s v3 v4) v7)
def lF:=a (a (a (a (a (a (a (m 1108312669789998179634845080704 (s v0 v1)) (m 1108312669789998179634845080704 v1)) (m (-1382480868568020701821019136000) v2)) (m 151111291792849768681108352608 v3)) (m 727760199977201447250839832992 (s v4 v5))) (m (-878871491770051215931948185600) v6)) (m (-224150823179231961361768882592) (s v7 v5))) (m 93774593136737018897008210334 v8)
def lG:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)
def lH:=s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v17) v6)) (m 15 v6)) (m 42 v0)
def lI:=m 4 (a (s v0 v1) v2)
def lJ:=m 2 (k 64)
def lK:=a (a lD (k 21)) (m 15 v16)
def lL:=a (a lD (k 31)) (m 15 v16)
def lM:=s (m 8 v3) (m 4 v7)
def lN:=s (a (a (s (m 2 v4) v7) z1) v6) v17
def lO:=m (-2) (k 64)
def lP:=m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def lQ:=m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def lR:=s (a (m 3 v6) v2) (m 2 v0)
def lS:=m 3 (k 64)
def lT:=m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 (s z1 v6))) v6) z1)
def lU:=m 5 (k 64)
def lV:=m 7 (k 64)
def lW:=m 25180468839898474294453547520 (a v9 (m 25 v10))
def lX:=m 2 v12
def lY:=m 20 (s (a (a v16 (m 3 (s z1 v6))) v6) (m 4 v7))
def lZ:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def o0:=m 4 (k 64)
def o1:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def o2:=m (-251804688398984742944535475200) v11
def o3:=m (-3) (k 64)
def o4:=s v4 v6
def fS:=L (k 2) v0
def eH:=L v0 z0
def iT:=L (m 4 (a z0 z1)) (s v0 (m 2 v1))
def b6:=L z0 v1
def jK:=L v0 (s v1 (m 2 v2))
def jS:=L (a (s v1 (m 2 v2)) z1) v0
def l0:=L (a (s v0 (m 2 v1)) z1) v2
def l9:=L v2 (s v0 (m 2 v1))
def lj:=L lI (k 64)
def lr:=L lJ lI
def cS:=E lI (m 0 (k 64))
def cn:=E lI lJ
def cT:=E lI (m 1 (k 64))
def co:=E lI lS
def cp:=E lI o0
def cq:=E lI lU
def cU:=E lI (m 6 (k 64))
def cN:=L lV lI
def cO:=L (m 8 (k 64)) lI
def iR:=L v0 z1
def fX:=E v1 (s (a (m 2 v2) v3) v4)
def iU:=E v3 z1
def iY:=L (k 4) (s (m 2 v5) v1)
def eU:=L (k 64) v2
def j6:=L (s v4 v0) (m 2 (k 22))
def jc:=E (m 4 (a (s v5 v4) v1)) lU
def r:=L z0 v0
def ji:=L (s (a (a (s (m 2 v1) v2) z1) v3) v4) (s (a (m 3 v3) v5) (m 2 v0))
def jm:=L v2 (s (a (m 2 v1) v0) (m 4 v5))
def gg:=L v3 z1
def jz:=E v5 z1
def gn:=E v4 z1
def go:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def jF:=L (a v3 v5) z1
def jG:=L z0 (s (a (s (m 2 v0) v6) v4) v2)
def jH:=L v0 (k 42)
def bj:=L z0 v5
def jI:=L (k 64) v1
def jJ:=E v6 (s (a (m 2 v1) v2) v0)
def I:=L z0 v2
def f3:=L (a v0 v1) z1
def jL:=E v2 (s (a (m 2 v3) v4) v5)
def jM:=E v1 z1
def jN:=L (k 64) v3
def jO:=L v2 (s (a (m 2 v5) v0) (m 4 v1))
def jP:=L (s v5 v6) (m 2 (k 21))
def bH:=L v6 z1
def jQ:=L v0 (a v1 v2)
def gp:=L z0 v3
def jR:=L (s (m 2 v0) (m 2 v2)) v4
def jT:=L (a (a (s (m 8 v5) (m 4 v0)) v4) v3) (s (a (k 34) (m 31 v2)) z1)
def l:=L z0 v6
def gq:=L z0 v7
def jU:=L (a v2 v7) z1
def jV:=L (a (s (m 4 v7) (m 3 v2)) v6) (s (m 2 v5) v0)
def jW:=E (m 4 (a (s v5 v1) v0)) lJ
def gr:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def jX:=L v4 (a v5 v1)
def jY:=L (s (m 2 v4) (m 2 v1)) v7
def jZ:=L (a (a (s (m 8 v3) (m 4 v4)) v7) v6) (s (a (k 34) (m 31 v1)) z1)
def gs:=L (a v1 v0) z1
def l1:=L lS (m 4 (a (s v3 v5) v4))
def l2:=L (a v0 z1) v1
def l3:=E v1 (s (a (m 2 v2) v3) v0)
def U:=L z0 v4
def l4:=L (a v5 v6) z1
def l5:=L (a (s (m 4 v6) (m 3 v5)) v4) (s (m 2 v7) v1)
def l6:=E (m 4 (a (s v7 v0) v1)) (m 0 (k 64))
def l7:=L (a v2 v0) z1
def l8:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 64))
def la:=L (a v4 z1) v5
def lb:=L (a (s (m 4 v0) (m 3 v2)) v6) (s (m 2 v3) v5)
def lc:=E v5 (s (a (m 2 v7) v1) v4)
def gu:=L (k 64) v7
def gv:=L (a (s (m 4 v1) (m 3 v0)) v2) (s (m 2 v3) v4)
def ld:=L v5 (k 44)
def lf:=E v4 (s (a (m 2 v7) v6) v5)
def lg:=E (m 4 (a (s v3 v5) v4)) lU
def lh:=E v4 (s (a (m 2 v6) v5) v7)
def li:=L (k 64) v6
def lk:=L v7 (k 44)
def gw:=E (m 4 (a (s v3 v7) v4)) lU
def ll:=E v0 (s (a (m 2 v1) v2) v3)
def lm:=L v4 z0
def ln:=G (m 2 (s (m 3 v3) (m 2 v1))) (a (m 3 (s v2 v5)) v6)
def gx:=E v1 (k 64)
def lo:=L (k 2) (s (a (m 3 v6) v4) (m 2 v5))
def lp:=L v7 (k 69)
def lq:=L lV (m 4 (a (s v7 v3) v0))
def d2:=L v5 z0
def ls:=L v4 z1
def lu:=L (k 2) (s (a (m 3 v4) v5) (m 2 v3))
def lv:=L v6 (k 69)
def lw:=E v7 (s (a (m 2 v1) v2) v0)
def lx:=L lV (m 4 (a (s v6 v0) v7))
def ly:=E v4 (s (a (m 2 v5) v6) v7)
def lz:=L v8 z1
def lA:=L (k 3) v6
def lB:=L (k 64) v5
def lC:=L (s v7 v8) (m 2 (k 22))
def ix:=L (a (s (m 4 v5) (m 3 v6)) v0) (s (m 2 v7) v1)
def iy:=L (k 3) v3
def iz:=L (a v6 v5) v8
def iA:=L v4 (k 46)
def iB:=L (m 2 (a (k 22) z1)) (s v4 v8)
def iC:=E (m 4 (a (s v7 v4) v1)) lU
def iD:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v0) (m 4 v1)) v2) v3)) (m 15 v3)) (m 42 v4)) (k 31)) (m 15 v2)) (m 20 (s (a (a (s (m 2 v5) v1) z1) v3) v2))) (m 2 v6)
def iE:=L z0 (s (a (s (m 2 v5) v1) v3) v2)
def iF:=L (a v4 v7) z1
def iG:=E v1 (s (a (m 2 v8) v2) v5)
def iH:=E v8 (k 64)
def iI:=L v6 (k 478)
def iJ:=L (s v5 v3) (m 2 (k 21))
def iK:=L lV (m 4 (a (s v0 v5) v1))
def o:=T (a (a (a (a (a (a lF lW) o2) (m 10298807947809655852720047352 v12)) (m 15135076718606197896448245104 v13)) (m 25139400013896456609882196886 v14)) (m 2446301764997134589656041957 v15)) z0
def dv:=E (a (s v3 v4) v7) z0
def A:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def b2:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def i:=L z0 v8
def N:=L z0 v9
def bs:=L (s v11 (m 2 v5)) (m 4 z0)
def dw:=L z0 v12
def bz:=L z0 v13
def bD:=L z0 v14
def fT:=L z0 v15
def c:=L z0 v10
def bA:=L v6 v4
def V:=L (s v11 (k 2)) v10
def bO:=L (m 4 (a z0 z1)) (s v11 (m 2 v5))
def be:=L (m 0 (k 64)) v15
def bd:=L (a (a v6 v0) v2) z1
def eI:=L z0 (a (a v3 v7) v0)
def de:=L v5 (a v3 v0)
def bn:=L (a v2 v5) z1
def t:=L (n (k 64)) v12
def b3:=L (n (k 64)) v13
def eJ:=L (m 3 lE) v14
def eK:=L (m 2 v2) (a v3 v0)
def B:=L lO v15
def fU:=L lE (n (k 64))
def w:=L lO v13
def iL:=L (a lO (m 0 lE)) v15
def iM:=L lE lO
def bP:=L (s (m 2 v7) (m 2 v0)) v16
def bh:=L v7 (a v4 v0)
def fV:=L (a (a lM v16) v6) (s (a (k 34) (m 31 v0)) z1)
def b4:=L (a v0 v2) z1
def eL:=L v5 z1
def z:=L (m (-4) (k 64)) v14
def y:=E lE (k 64)
def cr:=L (a (s (m 5 (a (a lM v16) v6)) (m 18 v11)) (m 10 v5)) v9
def dx:=L (a (a (s (s lM (k 34)) (m 31 v0)) v16) v6) v9
def bt:=L (s (a (s (m 5 (a (a lM v16) v6)) (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def b5:=L v16 (a (a (m 2 v4) v0) z1)
def q:=L v11 z0
def dy:=L v3 (s v16 (m 2 v7))
def dz:=L (s lG (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def cM:=L (a v4 (m 2 v7)) (m 2 v16)
def bB:=L v16 z1
def dA:=L z0 (a lK o1)
def M:=L (m 2 v5) v11
def iN:=L z0 (a lK lY)
def eM:=L z0 (a lK lZ)
def iO:=L z0 (a lK lT)
def dB:=L z0 (a (m 6 lK) lP)
def dC:=L z0 (a (m 12 lK) lQ)
def bu:=L (s lG (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def cs:=L z0 (a lL o1)
def ct:=L z0 (a lL lZ)
def cu:=L z0 (a lL lT)
def cv:=L z0 (a (m 6 lL) lP)
def cw:=L z0 (a (m 12 lL) lQ)
def cV:=L (k 2) v4
def cW:=E v16 z1
def cX:=L v16 (m 2 v4)
def dD:=L (s lG (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def cf:=L (s lG (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def iP:=L z0 (a lL lY)
def bq:=L v2 z0
def bQ:=L v7 (n z1)
def fW:=L (a v2 (m 3 v5)) v16
def bR:=L (s lG (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def iQ:=L v6 z0
def cx:=L (m (-8) (k 64)) v14
def bG:=E lE lJ
def cy:=L (m (-12) (k 64)) v14
def cg:=L lS lE
def D:=T (a (a (a (a (a (a (a (a lF (m 1382480868568020701821019136000 v6)) lW) o2) (m (-317747665602119595768476780608) v12)) (m 10298807947809655852720047352 v13)) (m 15135076718606197896448245104 v14)) (m 25139400013896456609882196886 v15)) (m 2446301764997134589656041957 v16)) z0
def ba:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def b0:=L (a v0 v2) v6
def eN:=L (s lX v0) v4
def ch:=L (m (-12) (k 64)) v15
def bc:=L lO v16
def bo:=L (k 64) v12
def dE:=L v12 v4
def bb:=L (s v12 (k 64)) v8
def b7:=L lO v14
def df:=L lJ v12
def dF:=L (s (m 3 lE) (m 15 (k 64))) v15
def iS:=L lJ lE
def eO:=L (n v0) v3
def bw:=E v3 (s v4 v7)
def bk:=E v12 (k 64)
def eP:=L lS v14
def bE:=L lJ v16
def eQ:=L o0 v13
def dG:=L (m 2 v5) (a v4 v0)
def cY:=L (m 9 (k 64)) v15
def eR:=E v2 z1
def dH:=L (m 2 v2) v4
def iV:=L v3 (k 35)
def eS:=L (a (k 57) z1) v4
def cz:=L (m (-6) (k 64)) v15
def cA:=E lE lS
def cB:=L o0 v16
def iW:=L (a (k 35) z1) v3
def iX:=L (a (k 59) z1) v4
def fY:=L (m 2 (a (k 22) z1)) o4
def cZ:=L (m 0 (k 64)) v16
def d0:=E lE lU
def iZ:=L (a (k 46) z1) v4
def j0:=L o4 (m 2 (k 23))
def j1:=L (m 2 (a (k 23) z1)) o4
def cC:=L (a (a (s (s lM (k 34)) (m 31 v0)) v17) v6) v9
def bg:=L (a v2 (m 3 v5)) v17
def fZ:=L (a (m (-12) (k 64)) (m 3 lE)) v15
def j2:=L lE z0
def dI:=L (a lX v17) (a v7 v4)
def bS:=L z0 v17
def eT:=L v7 v4
def eV:=L (a (k 64) v6) v4
def j3:=L (m (-4) (k 64)) v15
def j4:=L lU lE
def bT:=L lV lE
def d1:=L (s (m 4 v12) (m 2 (a v4 v0))) v17
def j5:=L v17 (k 64)
def cP:=L (n (k 64)) v14
def g0:=L (m (-5) (k 64)) v15
def eW:=L (s v17 (k 64)) v13
def g1:=L lJ v15
def j7:=L v17 lJ
def dJ:=L (s v17 lJ) v14
def g2:=L lJ v13
def j8:=L v17 lS
def j9:=L (a v4 z1) v7
def bf:=E v7 (s (a lX v17) v4)
def ja:=L (m (-9) (k 64)) v15
def g3:=L v4 (k 57)
def g4:=E v17 z1
def jb:=L v4 (k 59)
def jd:=L (k 3) v17
def bU:=L o3 v15
def g5:=E lE o0
def g6:=L (a (k 44) z1) v4
def g7:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v17) v0)
def g8:=L o4 (m 2 (k 22))
def g9:=L (a (s (m 5 (a (a lM v17) v6)) (m 18 v11)) (m 10 v5)) v9
def cD:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ci:=G (m 2 (s (m 3 v4) lX)) (a (m 3 (s v17 v0)) v6)
def bF:=L (m (-8) (k 64)) v15
def ga:=L o4 (m 2 (k 21))
def je:=L v3 (k 69)
def jf:=L (a (k 42) z1) v4
def gb:=L lR lN
def jg:=L (a (k 478) z1) v9
def dK:=L (s (s (s lH (k 31)) (m 15 v17)) (m 20 lN)) (m 2 v9)
def eX:=L (a (k 69) z1) v3
def eY:=E lE lV
def dL:=L (m 2 (a (k 21) z1)) o4
def jh:=L v17 z1
def gc:=L (s (s (s lH (k 21)) (m 15 v17)) (m 20 lN)) (m 2 v9)
def eZ:=L z0 (s (a (s (m 2 v4) v7) v6) v17)
def gd:=L (s (s (s lH (k 21)) (m 15 v17)) (m 20 lR)) (m 2 v9)
def gf:=L (s (s (s lH (k 31)) (m 15 v17)) (m 20 lR)) (m 2 v9)
def jj:=L (k 2) lR
def jk:=L (k 2) v17
def dM:=L (s (s (a (m 5 (a (a lM v17) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def dN:=L lN z0
def dg:=L (m 8 (k 64)) lE
def jl:=L (m 5 v7) (a (a (s (a (m 4 v12) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def f0:=E v8 v12
def jn:=L lE (m 9 (k 64))
def f1:=E v12 lJ
def jo:=E lE (m 10 (k 64))
def jp:=L (m 11 (k 64)) lE
def f2:=L lX (m 3 v8)
def jq:=L lE (m 15 (k 64))
def dO:=E v12 lS
def jr:=E lE (m 16 (k 64))
def js:=L (m 17 (k 64)) lE
def jt:=L o0 v8
def dh:=L (m 4 (s (s (a v17 lX) v7) v4)) v18
def ju:=L v18 (k 64)
def dP:=L (s v18 (k 64)) v13
def jv:=L v18 lJ
def dQ:=L (s v18 lJ) v14
def jw:=L v18 lS
def jx:=L (a o3 (m 3 v18)) v15
def gh:=L (a lO (m 0 v17)) v16
def jy:=L (s (m 4 v12) (m 2 (a v4 v0))) v18
def gi:=L (a o3 (m 3 v19)) v15
def jA:=L (a lO (m 0 v18)) v16
def jB:=L (m 4 (s (s (a v17 lX) v7) v4)) v19
def gj:=L (m 4 (s (s (a v18 lX) v7) v4)) v19
def jC:=L (a o3 (m 3 v17)) v15
def gk:=L (s v19 lJ) v14
def gl:=L (a v2 (m 3 v5)) v18
def jD:=L (a lO (m 0 v19)) v16
def gm:=L (s v19 (k 64)) v13
def jE:=L z0 v18
def b:Int:=0x32d9ff4d635f2e7974393f400
def d:Int:=0x2146f9698d22ae08cefdc4f8
def e:Int:=0x513ad305809f71cde9a84b96
def f:Int:=0x7e7888c688320e6f04409e5
def g:Int:=0x30e77128f3cf3d457a5afd70
def h:Int:=0x12f00868023c52e26d8acb19e
def j:Int:=0x7f20fe41786df42fa28f1e200
def x:Int:=0x65b3fe9ac6be5cf2e8727e800
def J:Int:=0x515ccbaf05651728b9f53200
def W:Int:=0x4c46fef4150ec5b62e55dee00
def b1:=-0x210e10f98b773437ec587c598
def b8:Int:=0x28ae65d782b28b945cfa9900
def b9:Int:=0x1942dd945121301e5ef5ef000
def bi:Int:=0x2306f6fa0fe830953104b7b80
def bl:Int:=0x32a7700422b44c5506d79e800
def bm:Int:=0xb17c9757ba21ed4e05544b800
def bp:Int:=0x196cffa6b1af973cba1c9fa00
def br:Int:=0xfe41fc82f0dbe85f451e3c400
def bv:Int:=0x980f97b1087256114b37abe00
def bx:Int:=0x2d3b22eeb42d483d7e9ce16a2
def bC:Int:=0x7ea2980a56c2bed4911b0c400
def bI:Int:=0x196261f1b831d3905904979ee
def bJ:Int:=0x2785aabe0a8fa482b1543179
def bK:Int:=0x27ba4f7475a25c4ee2ccb96a00
def bL:Int:=0x5eb02a080b2d9e6c23b5f7816
def bM:Int:=0xa662df0fc1ad662c0af4d8d8
def bN:Int:=0xf48535ccc30c325b63c6f330
def bV:=-0xa54654dfb95405179dba6dbf8
def bW:Int:=0x1173095f280e04a40edc6ca000
def bX:Int:=0x210e10f98b773437ec587c598
def bY:Int:=0x43cd54672f29934c9af6ff00
def bZ:Int:=0x4bc898bcf363905b1ce1cd000
def ca:Int:=0x4c2db74f74b954a3f7a50e800
def cb:Int:=0x5830434833090e280322707c0
def cc:Int:=0x6c82238d2774659c27926c180
def cd:Int:=0x7a14cf7c387c0cd5de6109240
def ce:Int:=0xcb67fd358d7cb9e5d0e4fd000
def cj:Int:=0x363ddd1f58ee0f707bf8cc0
def ck:Int:=0x7ef6dc2f17df8d1147686d800
def cl:Int:=0xcb67fd358d7cb9e5d0e4fd00
def cm:Int:=0xe45696a51d811bc7798d8ac00
def cE:Int:=0x10f35519cbca64d326bdbfc00
def cF:Int:=0x1d58e1a5794e17a79ac17c640
def cG:Int:=0x1da9d4ed24a2307183cc0f900
def cH:Int:=0x21e6aa339794c9a64d7b7f800
def cI:Int:=0x5005d774ec8fb13fd3f1ac68
def cJ:Int:=0x5b9ba11046da8e3f601654880
def cK:Int:=0x6c7bba3eb1dc1ee0f7f1980
def cL:Int:=0x879aa8ce5e53269935edfe00
def cQ:Int:=0x4c712106759d2cd4897c8f800
def cR:Int:=0x9409d34fbc3b43867162f8c80
def d3:=-0x4c2db74f74b954a3f7a50e800
def d4:Int:=0x11ae7526f12bbd452eb5810100
def d5:Int:=0x11b2a6af3792892f512ff2868
def d6:Int:=0x18ee996f900461e1a8a88dc00
def d7:Int:=0x26237f7a0a8762db172aef700
def d8:Int:=0x48413a92c8d7b32b54812bc80
def d9:Int:=0x651e928155c448dac341800
def da:Int:=0x654ee008456898aa0daf3d000
def db:Int:=0xce959d2a63b2accd682890f400
def dc:Int:=0xd8f7747d63b83dc1efe3300
def dd:Int:=0xf3b0791081de5569bcf8e2c2
def di:Int:=0x1333eea6bc7132b0edd03030
def dj:Int:=0x140175dd3b23ec4ff4fc6b1a0
def dk:Int:=0x14a0a953fe43f78ba620009400
def dl:Int:=0x2492b2392dab2bb6c82fec4c80
def dm:Int:=0x3285bb28a242603cbdebde000
def dn:Int:=0x6184182719f8e349b3771ac80
def dp:Int:=0x9721e891e3fb738ccbd35a5c0
def dq:Int:=0xa1a98f0466aaef69c21fc3f80
def dr:Int:=0xb1fafd8edbcd22a916c85d600
def ds:Int:=0xb8340e8ed10b8734e314ccd0
def dt:Int:=0xbdc28d0779557f02a2a92e7c0
def du:Int:=0xf9bdd1ea82f9a07959d577480
def dR:=-0x1e84454b671e73ecc8ef72e60
def dS:Int:=0x1018a51e2530d060154f06a940
def dT:Int:=0x104ee2fb4489be6f85caff7540
def dU:Int:=0x11ccaac8ba743fe0497a82f98
def dV:Int:=0x12b28db4ce3ec62600d6dbc6a2
def dW:Int:=0x15302a603ebcfe07f06d2fb00
def dX:Int:=0x15422f2ca6423476dea5c33380
def dY:Int:=0x15811da7ea1116d1d977c2dc0
def dZ:Int:=0x160921d4bc20b645b25d12e00
def e0:Int:=0x162f92eaf7443da9c0aa897000
def e1:Int:=0x16507726b71064f6d3f667e80
def e2:Int:=0x19eb65ddd35acc97cb90b1800
def e3:Int:=0x1afbe93daaafdd5ad4a7287c00
def e4:Int:=0x1b1d72d0662cb1a30f6a73f40
def e5:Int:=0x1b1eee8fac7707b83dfc6600
def e6:Int:=0x1bf7e60429dabff5ffec49300
def e7:Int:=0x1c65dac65b38a0d948885e00
def e8:Int:=0x22f5df8534516ff37fe75b7c00
def e9:Int:=0x2335bb58040ec81bb7d4926c0
def ea:Int:=0x237f5177f206c90f9aaa7580
def eb:Int:=0x26999929f99da912bf941f2c0
def ec:Int:=0x2a470d1bdd248afdaa298f000
def ed:Int:=0x2aac2bae5e7a4f4684ecd0800
def ee:Int:=0x2ea00073b9f295d2e18d59528
def ef:Int:=0x325b991641b3f91e62c52d600
def eg:Int:=0x374b83fb5c7d7032c356d00
def eh:Int:=0x3779b258649f39b4576f62a40
def ei:Int:=0x3a7b10a03d26cb74a6751bf98
def ej:Int:=0x3b07d2ec68440dac6385ae000
def ek:Int:=0x3b53a9da494460e307981f200
def el:Int:=0x3b6e3522adc5ead48b2431840
def em:Int:=0x3bf590699fec9276d9ad45780
def en:Int:=0x3cf25cd7e342fd2cfc9569380
def eo:Int:=0x46ca9abcde4a24bd44bfca1a0
def ep:Int:=0x48527c29cbe81495faa1100
def er:Int:=0x48dc88e1e46b1feb2ba031c0
def es:Int:=0x5730076bdfc15d840f9709e40
def et:Int:=0x5a03404581b86e51eb6154840
def eu:Int:=0x5cbbedd6bf2df52e439f8cc00
def ev:Int:=0x6ecf8fb7034bc0f04de684b80
def ew:Int:=0x728847aea5fc3e28feaabac80
def ey:Int:=0x7508a0b6f88a257c1a32f4280
def ez:Int:=0x7ed52753976da0f8fe7cad000
def eA:Int:=0x8305cb61a51472762f6d200
def eB:Int:=0x864feef50f6ef1897de271200
def eC:Int:=0x8f95ed24228d23a7b7d8cc000
def eD:Int:=0x97f6500c681ce4ff1486db800
def eE:Int:=0x9863dbd5c98f244e01850d200
def eF:Int:=0xa836e4291d06223244b994a80
def eG:Int:=0xdfd26c0caf9ed3e18e44c5c80
def f4:=-0x12f00868023c52e26d8acb19e
def f5:=-0x196cffa6b1af973cba1c9fa00
def f6:=-0x1e7ef400a33dcdfb9d6b5ab98
def f7:=-0x1ff99765a2a8c106ee87ca498
def f8:=-0x33b354fc5209098696f602798
def f9:=-0x34d49eecf938a9d8eee086b98
def fa:=-0x44f38c42941a7d21da4eaf598
def fb:=-0x864924f5c69444233027792b98
def fc:=-0xf9bdd1ea82f9a07959d577480
def fd:Int:=0x1008bf6dce3afa92298f564e00
def fe:Int:=0x1214581ad17c07e63a3a603f80
def ff:Int:=0x130b6dd3dd2e5528fde943a00
def fg:Int:=0x149fef9465a87be54853bb3116
def fh:Int:=0x15830cf20ca2f901b349a7fa6
def fi:Int:=0x15e45a5c49f11e5d3ea2f2d300
def fj:Int:=0x17b699a5398962b4d0cc1daf
def fk:Int:=0x17d62fac46949dc8ee7ad5a600
def fl:Int:=0x1b350787e4f89a5d2c783420c0
def fm:Int:=0x1fc83f905e1b7d0be8a3c78800
def fo:Int:=0x201c9aba6894b5aa301468325
def fp:Int:=0x2047608e9f93eb00184656a6200
def fq:Int:=0x228890c2ee3cfb3a1f90a5d80
def fr:Int:=0x2421a8c05137ceeb3b585095e
def fs:Int:=0x2779f1e2f74a3d8b560645a6
def ft:Int:=0x2cbcbcb7928212e26d28cf8a2
def fu:Int:=0x332e4372247bfcb62a86a0800
def fv:Int:=0x33b354fc5209098696f602798
def fw:Int:=0x3b2987c7e8b5f9c4ac716e800
def fx:Int:=0x3f7b6e178befc688a3b436c00
def fy:Int:=0x3f907f20bc36fa17d1478f100
def fz:Int:=0x43cd54672f29934c9af6ff000
def fA:Int:=0x4cef2226891510b7dd03d9191e
def fB:Int:=0x54c0a980faf3f81fc1b4bec00
def fC:Int:=0x56729869f5bb689b459485200
def fD:Int:=0x63d4ec3ca7680a1a6cf94ee8
def fE:Int:=0x7ee1cb25e798598219d515300
def fF:Int:=0x8730553ccd5ce303c8e6f02f8
def fG:Int:=0x88ce3180376f61b9a859b2800
def fH:Int:=0x8bd77e14d145bfcdff9d6df00
def fI:Int:=0x92b6537adb6db7d06f10f850
def fJ:Int:=0x988dfde82a1d8b6c5cabbdc00
def fK:Int:=0xa38e327e85993bc6d77fbe6a2
def fL:Int:=0xa4c61784614a21afa845fbb00
def fM:Int:=0xbba830cd9ace90331c92f1c00
def fN:Int:=0xc38199c372c96434b9a3df00
def fO:Int:=0xc6ac3bb65e79e8ea4111a5970
def fP:Int:=0xdabc9f51bf48826f02a572a80
def fQ:Int:=0xf416630d102f457a2ddf9600
def fR:Int:=0xfdd6d2372ff98735c28ca6a80
def gy:=-0x12e70daa89d93d03ce47ce7a7c
def gz:=-0x16b9abab8fe1f3e6727cd57d88
def gA:=-0x6b204bb03545610a70ad3b95e
def gB:=-0x6d550feda085f9ee1aae5b398
def gC:=-0xe48925ee5e2bfdebe6ef2b800
def gD:Int:=0x106ff9d37fdf85815101d346a2
def gE:Int:=0x1172a8a394153ad6045f875e80
def gF:Int:=0x11763253bc18b2c655b286ac00
def gG:Int:=0x1200a5e973dd55fa42ca313480
def gH:Int:=0x12149f0a72fa05257ea844000
def gI:Int:=0x1247e07d6c7eb9aae70f8cc00
def gJ:Int:=0x12dee5bdb7e0523f12213e78c00
def gK:Int:=0x12f60013f0bbdfea0218f969d0
def gL:Int:=0x135059dca99eb50b2ecde06080
def gM:Int:=0x13c68df36dc175a102880a600
def gN:Int:=0x13e9f951df823ea0b63c61e20
def gO:Int:=0x13f79dd37823d118c6ffe21800
def gP:Int:=0x1406cd797babfc1363dd2366f0
def gQ:Int:=0x142218fab51f21679fa966b800
def gR:Int:=0x145732ebc15945ca2e7d4c80
def gS:Int:=0x145732ebc15945ca2e7d4c800
def gT:Int:=0x1462ef2f0f896cd4de35206c80
def gU:Int:=0x14644bb7433846676c0eaf0f40
def gV:Int:=0x15d4a0e83a6f35ac925f5fab58
def gW:Int:=0x163f5fb1db79a45522d90bac00
def gX:Int:=0x16e0cb789107d7a60e4e776a8
def gY:Int:=0x170681d1da2170e69c62999a0
def gZ:Int:=0x17bb10bdb6e826c1363cd9400
def h0:Int:=0x18d471a8c98579b14dbff3e2400
def h1:Int:=0x19034519e287122d98945786a2
def h2:Int:=0x1beaaeaa101076b27e6f3bfe200
def h3:Int:=0x1c7a1416db7cfb4e4115d180
def h4:Int:=0x1dfac834cff6493b6cd6a2bc0
def h5:Int:=0x1e3d95a91465dc209965af5ec0
def h6:Int:=0x1e62d4996854f88920920e3e8
def h7:Int:=0x201c1120868aae64e512a9de0
def h8:Int:=0x215f0f8ac936767fb445918200
def h9:Int:=0x219f1dcc279e7a1fc41e8e3d0
def ha:Int:=0x2389bc526845c1ca1639a111a
def hb:Int:=0x2398991c925c3a21d15b45e00
def hc:Int:=0x2484c91c2d51b6119a71e45800
def hd:Int:=0x2566107820816df24d286aac0
def he:Int:=0x25e44c5e79b1c82d8e70e6800
def hf:Int:=0x29be6e3126d1ca7c0ec539080
def hg:Int:=0x2a4b43b74d32c880b34707100
def hh:Int:=0x2b453ddd922e9a75c31d02c00
def hi:Int:=0x2d4453718c451c6e53f25a1a0
def hj:Int:=0x2dc667f11aadade32d672c590
def hk:Int:=0x2eb065f251356976396c4b980
def hl:Int:=0x2f4bff690d41e664115301e00
def hm:Int:=0x32ed3b38c42802ab031bbb880
def hn:Int:=0x3517f40da6b79b8df38fd7938
def ho:Int:=0x3754bbd6db95e65091dc4543
def hp:Int:=0x37d87113c86d9e3d90a3b3f72
def hq:Int:=0x38f60c1b7ef5799b1a065e380
def hr:Int:=0x3b821f6b6abaf33be0cee000
def hs:Int:=0x3e48f0a4481a46f9a9d0fe400
def ht:Int:=0x3e9f2b4a50c9e3b06d2f7a5a
def hu:Int:=0x3f064256c7cfc07f525f36080
def hv:Int:=0x3fcfb23c4d0c94c55a0198000
def hw:Int:=0x415ad47f7e54f8d70bab2c4d00
def hx:Int:=0x45ebbf0a68a2dfe6ffceb6f800
def hy:Int:=0x4f749ee8eb44b89dc59972d400
def hz:Int:=0x50a19d7b0e677482b12f3b480
def hA:Int:=0x522e6a9280f1eb4e4958c268
def hB:Int:=0x523166cf8034249e1d8a8c6a2
def hC:Int:=0x5496876e9a659101668e0e200
def hD:Int:=0x5650869d077dbf00ba55653fc0
def hE:Int:=0x56f2de087da269ec52ec6cd7
def hF:Int:=0x5766aecd02cb97e0bfc264b600
def hG:Int:=0x597be4fe8f91c6af9cd840900
def hH:Int:=0x59edc5eaf31e63bf59c5dd5e
def hI:Int:=0x5c1a07476885c39a718a6668
def hJ:Int:=0x5cee7d1fffd8d752b1012d800
def hK:Int:=0x61c0cce1b964b21a5cd1ef80
def hL:Int:=0x6574cb7f35e8c2455fb875900
def hM:Int:=0x6a9fa9435686474718eb21000
def hN:Int:=0x6c677bd360e7675243de196a80
def hO:Int:=0x6c8ef62a12a4f31286d414480
def hP:Int:=0x6df6378bd73e1409f2673dcf80
def hQ:Int:=0x6f3cde79496035a9ae3d3a5c00
def hR:Int:=0x711320c280873af8721cd9400
def hS:Int:=0x777f176a59dfecc0b831f9ab80
def hT:Int:=0x7a0b31868817a2bd16efcb00
def hU:Int:=0x84903ad80fa64430fecb8db52
def hV:Int:=0x86062e8458fc1575cae0f800
def hW:Int:=0x87fac6e635630992e16b67680
def hX:Int:=0x8865620e79a8f7a6e0a7ea4c0
def hY:Int:=0x8c5817ac6e585a0377151000
def hZ:Int:=0x8c65d9c23892fc9ff935cfb40
def i0:Int:=0x90da9b4431e4bbd6c81604c80
def i1:Int:=0x91b911c3c8d63fd657406380
def i2:Int:=0x965da8c80daae595c757e5800
def i3:Int:=0xa7abab55102a5f60d403da980
def i4:Int:=0xac4bae6d9de50242d8410d0c00
def i5:Int:=0xaf22d2e24f88f2e9f51796980
def i6:Int:=0xb2251fa13c5b89c771ef0e000
def i7:Int:=0xb27963c5fd785804283c6f400
def i8:Int:=0xb6ef156e4bb18803597bf000
def i9:Int:=0xbb178bd54736c009f09dafa00
def ia:Int:=0xbe9ab3710fdbed6fdd04dce0
def ib:Int:=0xc14f9fab0d98eb324888d3080
def ic:Int:=0xc1ce05e22f44208d59fce4e8
def ie:Int:=0xc2c430964709205de25f6c80
def ig:Int:=0xc3451c0a73590461be4c780
def ih:Int:=0xcae996fe6bd1848abf70eb200
def ii:Int:=0xccd49c47da0cc75f3e02020
def ij:Int:=0xd0505c7818978fbab4f6ba1ca
def ik:Int:=0xd3903ff3df2d4d918d662fa4
def il:Int:=0xd501f488ebb5533e47cd15180
def im:Int:=0xd512c09530a6ca677ee6d440
def io:Int:=0xd75c1bd6cffefcfc67b82fc40
def ip:Int:=0xe480eb9747203eadf117a25f40
def iq:Int:=0xe4aadac9de9dea042fdaec000
def ir:Int:=0xe4d4fcdc3f2c51228b019ca00
def it:Int:=0xe7f1855c39cb83687127d4580
def iu:Int:=0xe8f0d1e2dbf2c23da8f062c8
def iv:Int:=0xf824b9ed1ffeccc83e0dcc8a2
def iw:Int:=0xfdc3964bcf30b30433aa2a600
@[reducible] def c0:List FQ.C:=[p [fS,eH] [1,1],p [eH,fS] [1,1]]
@[reducible] def c1:List FQ.C:=[p [iT,b6,eH] [1,2,1]]
@[reducible] def c2:List FQ.C:=[p [jK,jS] [1,1],p [l0,l9] [1,1],p [lj,lr] [1,1],p [cS,cn] [1,-1],p [cT,cn] [1,-1],p [cn,co] [1,-1],p [cn,cp] [1,-1],p [cn,cq] [1,-1],p [cn,cU] [1,-1],p [cn,cN] [1,1],p [cS,co] [1,-1],p [cT,co] [1,-1],p [co,cp] [1,-1],p [co,cq] [1,-1],p [co,cU] [1,-1],p [co,cN] [1,1],p [cS,cp] [1,-1],p [cT,cp] [1,-1],p [cp,cq] [1,-1],p [cp,cU] [1,-1],p [cp,cN] [1,1],p [cS,cq] [1,-1],p [cT,cq] [1,-1],p [cq,cU] [1,-1],p [cq,cN] [1,1],p [cS,cN] [1,1],p [cT,cN] [1,1],p [cU,cN] [1,1],p [cS,cO] [1,1],p [cT,cO] [1,1],p [cn,cO] [1,1],p [co,cO] [1,1]]
@[reducible] def c3:List FQ.C:=[p [cp,cO] [1,1],p [cq,cO] [1,1],p [cU,cO] [1,1]]
@[reducible] def c4:List FQ.C:=[p [iR,fX,iU,iY,eU,j6,jc] [10,-6,-6,2,12,10,1],p [r,ji,jm,gg,jz,gn] [1,1,1,2,-3,1]]
@[reducible] def c5:List FQ.C:=[p [go,jF,jG,jH,bj,jI,jJ,I] [1,3,1,9,3,6,-1,5],p [f3,jL,gn,jM,jN,jO,jP,bH] [1,-1,-1,-5,2,1,3,3]]
@[reducible] def c6:List FQ.C:=[p [jQ,gp,jR,jT,l,gq,jU,jV,jW] [4,1,1,1,2,51,43,2,-1],p [gr,jX,l,jY,jZ,I,r,gs,l1] [2,4,1,1,1,2,51,43,1],p [l2,l3,U,l4,l,l5,gp,l6,eU] [5,-1,2,6,14,2,1,1,2],p [r,b6,l7,l8,l,la,lb,lc,gu] [14,1,6,1,2,5,2,-1,2],p [f3,b6,gv,ld,l,lf,I,gu,lg] [6,14,2,10,6,-6,2,12,1],p [f3,b6,gv,bj,lh,li,I,lk,gw] [6,14,2,6,-6,12,2,10,1],p [ll,lm,ln,gx,bH,lo,lp,lq] [12,6,4,8,14,6,12,3],p [go,d2,gx,ls,lu,lv,lw,lx] [4,6,8,14,6,12,12,3]]
@[reducible] def c7:List FQ.C:=[p [gr,ly,lz,r,lA,I,lB,gs,lC,gw] [2,-6,10,14,6,2,12,6,10,1],p [r,fX,ix,iy,iz,iA,iB,bj,eU,iC] [2,-6,2,6,6,16,6,14,12,1],p [iD,iE,iF,iG,gq,iH,gg,iI,iJ,iK] [1,15,42,25,42,50,20,2,5,10]]
@[reducible] def c8:List FQ.C:=[p [o,dv,A,b2,i,r,N,bs,I,dw,bz,bD,fT,c] [1,dR,bZ,x,h,cR,J,b,bZ,d,g,e,f,j],p [o,dv,bA,A,b2,i,r,N,V,bj,dw,bz,bD,fT,bO] [1,dR,he,bZ,hv,h,cR,J,j,i7,d,g,e,f,W],p [o,dv,A,b2,i,r,N,bs,I,dw,bz,bD,be,c] [1,dR,bZ,x,h,cR,J,b,bZ,d,g,e,f,j],p [o,dv,bA,A,b2,i,r,N,V,bj,bO,dw,bz,bD,be] [1,dR,he,bZ,hv,h,cR,J,j,i7,W,d,g,e,f],p [o,bd,eI,i,r,de,N,bn,V,t,b3,eJ,eK,B,c,fU] [1,bm,x,h,eG,dm,J,fu,b,d,g,e,b9,f,W,fh],p [o,bd,eI,i,r,de,N,bn,V,t,w,eJ,eK,be,c,fU] [1,bm,x,h,eG,dm,J,fu,b,d,g,e,b9,f,W,fh],p [o,bd,eI,i,r,de,N,bn,V,t,w,eJ,eK,iL,c,iM] [1,bm,x,h,eG,dm,J,fu,b,d,g,e,b9,f,W,fh]]
@[reducible] def c9:List FQ.C:=[p [o,I,bd,bP,bh,i,fV,b4,N,eL,V,t,w,z,B,c,y] [1,hP,bC,b,hc,h,b,hS,J,x,b,d,g,e,f,W,gB],p [o,cr,bh,bd,bP,U,i,A,b4,V,b2,t,w,z,B,dx,y] [1,bY,dS,es,dZ,e6,h,eb,eh,j,cG,d,g,e,f,dc,f8],p [o,bt,b5,bd,b2,q,i,dy,l,t,w,z,r,B,c,y] [1,e5,bv,bm,b,b,h,bm,ek,d,g,e,cJ,f,j,fa],p [o,dz,b2,l,A,i,bh,cM,q,bj,t,w,z,bB,B,c,y] [1,b8,0x4140f24a70b4147e269563640,0x3f331b90d59aad88ba08f00,0x63c45855816ba7df0a6aa13c0,h,0x76f846fc3ddcda8ff83ad16c0,0x4ccfba9af1c4cac3b740c0c0,b,0x1ccde5fa1aa9cc0964b848480,d,g,e,bi,f,j,b1],p [o,dA,A,b4,i,bh,l,q,M,t,w,z,b5,B,c,y] [1,b8,0x9381cf22ea2ba412987da8c40,bi,h,0x50d4c782335577b4e10fe1fc0,0x6126360ca877aaf435b87b640,x,b,d,g,e,bp,f,j,b1],p [o,iN,bj,I,i,b2,b5,eM,q,A,t,w,z,l,B,c,y] [5,0x8c1bdbe83fa0c254c412dee0,fi,0x1ca555ec21dfebf3a639d3d00,bL,0x1ad64cf654064db493a35d2d80,0x12e43d123c7f6e71997a6b4b80,0x3f4c214d4ddbf7910cd21e20,br,d4,bM,bN,bI,0xce4027e219c0e9a4f295c3c80,bJ,bK,bV],p [o,iO,b4,I,b2,q,i,A,l,cM,M,t,w,z,B,c,y] [1,b8,bi,0x55629010519c29b393c9e5180,cl,0x58fd7ec76de691548b642eb00,h,bv,0x726a7e6e1f9628914580ce500,d7,d7,d,g,e,f,j,b1],p [o,dB,b4,i,l,A,I,b2,q,t,w,z,b5,B,c,y] [1,cK,bi,h,fB,bC,ev,b,b,d,g,e,cE,f,j,b1],p [o,dC,q,b5,A,I,i,l,b4,t,w,z,b2,B,c,y] [1,cj,b,cL,eC,0x90b639ea9ae08a969b6204380,h,x,bi,d,g,e,b,f,j,b1],p [o,bu,U,l,A,i,b2,cs,q,I,t,w,z,bB,B,c,y] [5,di,0x6003a941ae35fd74a510f0f00,0x3e22337d69ba939a6751d96a90,hw,bL,br,ds,br,0x3cdaa8906a2a70f593ee6101c0,bM,bN,bI,dp,bJ,bK,bV],p [o,dA,I,l,i,A,b5,q,M,t,w,z,b4,B,c,y] [1,b8,dq,dr,h,cm,bp,x,b,d,g,e,bi,f,j,b1],p [o,bu,ct,l,U,i,b2,A,q,I,t,w,z,bB,B,c,y] [5,di,ds,gK,gU,bL,br,dl,br,d4,bM,bN,bI,dp,bJ,bK,bV],p [o,b5,eM,U,b4,i,I,A,q,M,t,w,z,l,B,c,y] [1,bp,b8,b,bi,h,i1,bC,x,b,d,g,e,bp,f,j,b1],p [o,bu,cu,l,i,b2,U,A,q,M,t,w,z,b4,B,c,y] [1,gR,gR,0x1b3a77023fd4cb0d35e9c46c0,h,0x828b7453a91199faa544cb40,0x441e47aeda7dac168401922c0,bC,0x5d8b47558c2d43533e1e31cc0,0x2ab1480828ce14d9c9e4f28c0,d,g,e,0x999f7535e38995876e818180,f,j,b1],p [o,cv,U,l,A,i,b2,bu,q,I,t,w,z,bB,B,c,y] [65,gY,0xfab3c72b4186acb05b0143c600,ip,h2,fA,db,e4,db,i4,fF,fO,fg,hN,fo,fp,fb],p [o,dB,A,b4,i,I,b5,l,q,M,t,w,z,U,B,c,y] [1,cK,bC,bi,h,i1,cE,cH,x,b,d,g,e,b,f,j,b1],p [o,cw,U,bu,l,i,b2,A,q,I,t,w,z,bB,B,c,y] [35,hI,0x805a00dfae350643d2a9296a80,gN,0x8120fc42cb0de5c2063f69e4a0,0x296d126384e3f54f4f9f9c489a,hQ,0x10002df903fae31ff794f761780,hQ,0x7bc5341098322ce446f6870700,0x48cb4196e4bbdcb344cb1ede8,0x6afa478995555607fba70a650,0xb1b0ad9c095cc8f26f2025582,0x33bac49cab691bfd776ed78800,0x114a7ab3249ed7f92d94d5a4f,0x116182c2f37708628339911e600,-0x484ec521e114c23a55019003c8],p [o,dC,l,b5,A,i,I,b4,q,M,t,w,z,U,B,c,y] [1,cj,b,cL,eC,h,0x2b023b4fd4222da3b2ef85b80,bi,x,b,d,g,e,b,f,j,b1],p [o,bu,cV,bd,A,i,r,M,bn,q,t,w,z,cW,B,c,y] [1,b8,br,fH,d6,h,it,hK,hG,hq,d,g,e,W,f,j,b1],p [o,bu,A,I,U,i,cX,cs,q,M,t,w,z,l,B,c,y] [5,di,hw,0x1d1269000c0ef3e9ab4a9979c0,0x3001d4a0d71afeba528878780,bL,dp,ds,fm,br,bM,bN,bI,0x2e3e13b53aacd51472fff5a690,bJ,bK,bV],p [o,bu,ct,cX,I,U,i,l,b2,q,t,w,z,A,B,c,y] [5,di,ds,dp,d4,0x1800ea506b8d7f5d29443c3c0,bL,gK,br,br,bM,bN,bI,dl,bJ,bK,bV],p [o,bu,cu,cX,U,i,I,l,b2,q,t,w,z,A,B,c,y] [5,0x6f4df5ee24f6f64b5f5a9698,hI,0x24015f78a1543f0bbde65a5a0,0x8b217369ae34b3de37313c3e0,bL,d4,0x11297def8bb14317fde14569c8,br,br,bM,bN,bI,dl,bJ,bK,bV],p [o,cv,cX,l,b2,U,i,bu,q,I,t,w,z,A,B,c,y] [65,gY,hN,ip,db,0x21e4cf847fb7de0bd34510f100,fA,e4,db,i4,fF,fO,fg,h2,fo,fp,fb],p [o,cw,cX,r,l,cM,i,M,b2,q,t,w,z,A,B,c,y] [1,cj,0x2d096b87bee2a5bf617df9600,0xa02748daefa752a307941a80,0x2edc5d2281422ff23343d8400,gI,h,gI,0x20921ecff6e074ce8d29b2800,0x4521dfcacfdde8245b48cc000,d,g,e,0x6b062c29498fb051e9b9b2800,f,j,b1],p [o,dD,b4,I,A,i,cM,bd,q,M,t,w,z,U,B,c,y] [1,b8,e1,em,bv,h,d7,cl,x,b,d,g,e,cl,f,j,b1],p [o,cf,bh,M,l,i,cs,U,q,A,t,w,z,bB,B,c,y] [5,0x999f7535e38995876e81818,0xfa93f7bcb121bed33947f8fb0,br,0x21c4f3581de384119ee68616d8,bL,ic,fi,fm,0x3331a3a8b9fbb4dfaaaaf08110,bM,bN,bI,0xa922984e34a59312aac687890,bJ,bK,bV],p [o,dA,I,b4,i,l,b5,q,M,t,w,z,A,B,c,y] [1,b8,dq,bi,h,dr,bp,x,b,d,g,e,cm,f,j,b1],p [o,ct,U,iP,l,i,b2,A,q,I,t,w,z,bB,B,c,y] [5,ds,gU,di,0x14d612623922eddd49524e1e80,bL,br,dl,br,d4,bM,bN,bI,dp,bJ,bK,bV],p [o,eM,b5,l,i,b2,A,q,I,t,w,z,b4,B,c,y] [1,b8,bp,W,h,b,bC,b,ev,d,g,e,bi,f,j,b1],p [o,cf,cu,l,bh,i,A,U,q,M,t,w,z,b4,B,c,y] [11,hT,gS,h5,io,ij,hD,e8,hx,e8,gX,h9,hp,gL,hE,hF,gz],p [o,cv,U,l,A,i,b2,cf,q,I,t,w,z,bB,B,c,y] [125,0x307381788bd10823567f393a0,0x20168037eb8d4190f4aa4a5aa00,0x1de89c831f4c3650d60f34bcd40,0x355c305bec6f1faad608f0bf000,0x93f341ac91774788f7cc52ba26,h0,e4,h0,0x140e8ad202fbae769377b8a0800,0x103fa7c889e9eefa4d11e92d18,0x17e10240ff0c30eaecbe6dbfb0,0x27a9b909afcdda918b172ce83e,0x100b401bf5c6a0c87a55252d500,0x3dc0dac8f080710c35138d4d1,0x3e131c25f7cdb03b425fe1b5a00,-0x1023de49d919347f4e6734b7b38],p [o,dB,bh,l,b4,i,A,b5,q,M,t,w,z,U,B,c,y] [1,cK,er,cF,bi,h,cd,cE,x,b,d,g,e,b,f,j,b1]]
@[reducible] def c10:List FQ.C:=[p [o,cw,U,l,A,i,b2,cf,q,I,t,w,z,bB,B,c,y] [65,ic,0x103b41f0969dbbc734a7ada5c80,0x10e098a5850ed3777b27f225fa0,0x1db730ce751b138482a6effe280,fA,db,gN,db,0xe5dbf2fa3f389c835f378d0d00,fF,fO,fg,0x81da0f84b4edde39a53d6d2e40,fo,fp,fb],p [o,dC,bh,l,b4,i,A,b5,q,M,t,w,z,U,B,c,y] [1,cj,dY,cF,bi,h,cd,cL,x,b,d,g,e,b,f,j,b1],p [o,b5,q,r,bA,M,i,bq,cs,U,bQ,t,w,z,B,c,y] [1,bp,x,ib,ef,b,h,dk,b8,dr,cm,d,g,e,f,j,b1],p [o,bA,ct,l,b5,i,bQ,r,bq,q,M,t,w,z,B,c,y] [1,bm,b8,W,bp,h,bC,cJ,bW,x,b,d,g,e,f,j,b1],p [o,U,cu,bA,bQ,i,fW,r,bq,q,bj,t,w,z,B,c,y] [1,W,b8,ef,cm,h,W,ey,ih,b,j,d,g,e,f,j,b1],p [o,cv,bA,r,bQ,i,b5,U,bq,q,M,t,w,z,B,c,y] [1,cK,eu,cJ,bC,h,cE,fB,bW,x,b,d,g,e,f,j,b1],p [o,cw,bA,r,bQ,i,b5,U,bq,q,M,t,w,z,B,c,y] [1,cj,eu,hO,eC,h,cL,x,bW,x,b,d,g,e,f,j,b1],p [o,cf,bt,bd,l,i,r,cV,bn,q,t,w,z,cW,B,c,y] [1,e7,eA,bm,i8,h,gE,gO,x,b,d,g,e,eB,f,j,f6],p [o,bR,A,M,U,i,cs,bh,q,l,t,w,z,bB,B,c,y] [5,ii,0x3311a2704ec1a2e083c94030c0,br,0x16e4641fa3c1ae5675b0755580,bL,ia,0xf493bd28963e5efbeef6e9ec0,fm,0x2114eca1d0242116490d3c5d20,bM,bN,bI,i5,bJ,bK,bV],p [o,dA,I,bd,i,l,b5,q,M,t,w,z,A,B,c,y] [1,b8,dq,bi,h,il,bp,x,b,d,g,e,cm,f,j,b1],p [o,bR,ct,U,l,i,b2,A,q,I,t,w,z,bB,B,c,y] [5,ii,ia,fi,0x1396062e08de39e5c4816afb60,bL,br,dl,br,d4,bM,bN,bI,i5,bJ,bK,bV],p [o,bR,cu,l,bh,i,A,b4,q,M,t,w,z,U,B,c,y] [1,ig,h3,hd,h4,h,cd,bi,x,b,d,g,e,b,f,j,b1],p [o,cv,A,l,U,i,b2,bR,q,I,t,w,z,bB,B,c,y] [95,0x23bd01a532f93c84f970e96a0,0x28a36f82fe3fcb2eaa3c165e900,0x1618559e49df1d1dda905771640,0x19ff2b4d97ce540eba61805a900,0x707131e98d462c206a6815e9a2,gJ,e4,gJ,0xf69a2dc6e6cff4d607de4b8a00,0xc59568e2b5fde9544d02c1808,0x1225e2fe3279e7bcc867c40c90,0x1e24d44f0abb2b3b69b5740caa,0xcff95a6cbe72a075d30c02d480,0x2eeebac1ac8a935b3293fabfb,0x2f2d3e5a4bb0cd9dad531c2de00,-0xc44384c9ac13c60c0b4d625368],p [o,dB,b4,l,bh,i,A,b5,q,M,t,w,z,U,B,c,y] [1,cK,bi,cF,er,h,cd,cE,x,b,d,g,e,b,f,j,b1],p [o,cw,A,l,U,i,b2,bR,q,I,t,w,z,bB,B,c,y] [25,0x477a034a65f27909f2e1d2d4,0xb6dd7b1de457da91e8ef9d7e80,0x63caa1a6c6fec74e6e2fa31110,0x6d75c3cd71b597d2392ebe1f00,0x1d970d22837e4181cb28dd586e,hy,0x9f4fca8efc11f505b1e30f10,hy,0x586849c2b5dab259e98b850500,0x33fee5b4ec862fedc36c83c38,0x4c69a0cffcf3cfbc8f2e2bff0,0x7eebe9b898f921d1bd16f61a6,0x36bae1e6b8dacbe91c975f0f80,0xc59c55b634ce368d76a4f75d,0xc6a38d464c2bcd8a6dff9f1200,-0x33a5fa85e9ea4197614a424bd8],p [o,dC,b4,U,bh,i,A,b5,q,M,t,w,z,l,B,c,y] [1,cj,bi,b,dY,h,cd,cL,x,b,d,g,e,cF,f,j,b1],p [o,bR,bt,bd,l,i,r,cV,bn,q,t,w,z,cW,B,c,y] [1,ea,eg,bm,ie,h,gG,e0,x,b,d,g,e,bv,f,j,f7],p [o,cr,bh,bd,bP,U,i,A,b4,V,t,w,z,b2,B,bt,y] [1,bY,dT,et,bp,dW,h,e9,el,j,d,g,e,cG,f,ep,f9],p [o,I,bd,bP,bh,i,fV,b4,N,eL,V,t,w,z,be,c,y] [1,hP,bC,b,hc,h,b,hS,J,x,b,d,g,e,f,W,gB],p [o,bh,bd,bP,U,i,A,b4,V,b2,cr,t,w,z,be,dx,y] [1,dS,es,dZ,e6,h,eb,eh,j,cG,bY,d,g,e,f,dc,f8],p [o,b5,bd,b2,q,i,dy,l,bt,t,w,z,r,be,c,y] [1,bv,bm,b,b,h,bm,ek,e5,d,g,e,cJ,f,j,fa],p [o,A,I,b4,i,bh,b5,q,M,dz,t,w,z,be,c,y] [1,fL,fq,bi,h,fy,bp,x,b,b8,d,g,e,f,j,b1],p [o,U,r,A,i,bq,iQ,q,M,bu,t,w,z,b5,be,c,y] [1,x,0xfd308535376fde4433487880,d6,h,0xe553631360d7867d9c75ae800,fH,x,b,b8,d,g,e,W,f,j,b1],p [o,cV,bd,A,i,r,M,bn,q,bu,t,w,z,cW,be,c,y] [1,br,fH,d6,h,it,hK,hG,hq,b8,d,g,e,W,f,j,b1],p [o,cX,bd,A,i,r,q,bj,bH,bu,t,w,z,b2,be,c,y] [1,W,e2,d6,h,0x76056d253be090323d1b17e80,b,x,fN,b8,d,g,e,x,f,j,b1],p [o,b4,I,A,i,cM,bd,q,M,dD,t,w,z,U,be,c,y] [1,e1,em,bv,h,d7,cl,x,b,b8,d,g,e,cl,f,j,b1],p [o,l,A,i,b5,cs,b4,q,M,t,w,z,I,be,c,y] [1,dr,cm,h,bp,b8,bi,x,b,d,g,e,dq,f,j,b1],p [o,ct,b5,l,i,b2,A,q,I,t,w,z,b4,be,c,y] [1,b8,bp,W,h,b,bC,b,ev,d,g,e,bi,f,j,b1],p [o,cu,l,bh,i,A,U,q,M,cf,t,w,z,b4,be,c,y] [11,gS,h5,io,ij,hD,e8,hx,e8,hT,gX,h9,hp,gL,hE,hF,gz],p [o,bh,l,b4,i,A,b5,q,M,cv,t,w,z,U,be,c,y] [1,er,cF,bi,h,cd,cE,x,b,cK,d,g,e,b,f,j,b1],p [o,bh,l,b4,i,A,b5,q,M,cw,t,w,z,U,be,c,y] [1,dY,cF,bi,h,cd,cL,x,b,cj,d,g,e,b,f,j,b1],p [o,q,r,bA,M,i,bq,cs,U,bQ,b5,t,w,z,be,c,y] [1,x,ib,ef,b,h,dk,b8,dr,cm,bp,d,g,e,f,j,b1]]
@[reducible] def c11:List FQ.C:=[p [o,ct,l,b5,i,bQ,r,bq,q,M,bA,t,w,z,be,c,y] [1,b8,W,bp,h,bC,cJ,bW,x,b,bm,d,g,e,f,j,b1],p [o,cu,bA,bQ,i,fW,r,bq,q,bj,U,t,w,z,be,c,y] [1,b8,ef,cm,h,W,ey,ih,b,j,W,d,g,e,f,j,b1],p [o,bA,r,bQ,i,b5,U,bq,q,M,cv,t,w,z,be,c,y] [1,eu,cJ,bC,h,cE,fB,bW,x,b,cK,d,g,e,f,j,b1],p [o,bA,r,bQ,i,b5,U,bq,q,M,cw,t,w,z,be,c,y] [1,eu,hO,eC,h,cL,x,bW,x,b,cj,d,g,e,f,j,b1],p [o,bt,bd,l,i,r,cV,bn,q,cf,t,w,z,cW,be,c,y] [1,eA,bm,i8,h,gE,gO,x,b,e7,d,g,e,eB,f,j,f6],p [o,l,A,i,b5,cs,bd,q,M,t,w,z,I,be,c,y] [1,il,cm,h,bp,b8,bi,x,b,d,g,e,dq,f,j,b1],p [o,ct,b5,l,i,b2,A,q,I,b4,t,w,z,be,c,y] [1,b8,bp,W,h,b,bC,b,ev,bi,d,g,e,f,j,b1],p [o,cu,l,bh,i,A,b4,q,M,bR,t,w,z,U,be,c,y] [1,h3,hd,h4,h,cd,bi,x,b,ig,d,g,e,b,f,j,b1],p [o,b4,l,bh,i,A,b5,q,M,cv,t,w,z,U,be,c,y] [1,bi,cF,er,h,cd,cE,x,b,cK,d,g,e,b,f,j,b1],p [o,b4,U,bh,i,A,b5,q,M,cw,t,w,z,l,be,c,y] [1,bi,b,dY,h,cd,cL,x,b,cj,d,g,e,cF,f,j,b1],p [o,bt,bd,l,i,r,cV,bn,q,bR,t,w,z,cW,be,c,y] [1,eg,bm,ie,h,gG,e0,x,b,ea,d,g,e,bv,f,j,f7],p [o,bh,bd,bP,U,i,A,b4,V,cr,t,w,z,b2,be,bt,y] [1,dT,et,bp,dW,h,e9,el,j,bY,d,g,e,cG,f,ep,f9],p [o,cr,bh,bd,bP,U,i,A,b4,V,b2,t,w,cx,B,dx,bG] [1,bY,dS,es,dZ,e6,h,eb,eh,j,cG,d,g,e,f,dc,f8],p [o,cr,bh,bd,bP,U,i,A,b4,V,t,w,cx,b2,B,bt,bG] [1,bY,dT,et,bp,dW,h,e9,el,j,d,g,e,cG,f,ep,f9],p [o,bt,b5,bd,b2,q,i,dy,l,t,w,cx,r,B,c,bG] [1,e5,bv,bm,b,b,h,bm,ek,d,g,e,cJ,f,j,fa],p [o,dz,A,I,b4,i,bh,b5,q,M,t,w,cx,B,c,bG] [1,b8,fL,fq,bi,h,fy,bp,x,b,d,g,e,f,j,b1],p [o,bu,b2,bd,A,i,r,q,bj,bH,t,w,cx,b5,B,c,bG] [1,b8,x,e2,d6,h,hf,b,x,fN,d,g,e,W,f,j,b1],p [o,dD,b4,I,A,i,cM,bd,q,M,t,w,cx,U,B,c,bG] [1,b8,e1,em,bv,h,d7,cl,x,b,d,g,e,cl,f,j,b1],p [o,cf,bt,bd,r,i,b2,q,l,t,w,cx,b5,B,c,bG] [1,e7,eA,bm,i0,h,b,b,hs,d,g,e,eB,f,j,f6],p [o,bR,bt,bd,r,i,b2,q,l,t,w,cx,b5,B,c,bG] [1,ea,eg,bm,hW,h,b,b,hu,d,g,e,bv,f,j,f7],p [o,cr,bh,bd,bP,U,i,A,b4,V,b2,t,w,cy,B,dx,cg] [1,bY,dS,es,dZ,e6,h,eb,eh,j,cG,d,g,e,f,dc,fv],p [o,cr,bh,bd,bP,U,i,A,b4,V,t,w,cy,b2,B,bt,cg] [1,bY,dT,et,bp,dW,h,e9,el,j,d,g,e,cG,f,ep,0x34d49eecf938a9d8eee086b98],p [o,bt,b5,bd,b2,q,i,dy,l,t,w,cy,r,B,c,cg] [1,e5,bv,bm,b,b,h,bm,ek,d,g,e,cJ,f,j,0x44f38c42941a7d21da4eaf598],p [o,dz,A,I,b4,i,bh,b5,q,M,t,w,cy,B,c,cg] [1,b8,fL,fq,bi,h,fy,bp,x,b,d,g,e,f,j,bX],p [o,bu,b2,bd,A,i,r,q,bj,bH,t,w,cy,b5,B,c,cg] [1,b8,x,e2,d6,h,hf,b,x,fN,d,g,e,W,f,j,bX],p [o,dD,b4,I,A,i,cM,bd,q,M,t,w,cy,U,B,c,cg] [1,b8,e1,em,bv,h,d7,cl,x,b,d,g,e,cl,f,j,bX],p [o,cf,bt,bd,r,i,b2,q,l,t,w,cy,b5,B,c,cg] [1,e7,eA,bm,i0,h,b,b,hs,d,g,e,eB,f,j,0x1e7ef400a33dcdfb9d6b5ab98],p [o,bR,bt,bd,r,i,b2,q,l,t,w,cy,b5,B,c,cg] [1,ea,eg,bm,hW,h,b,b,hu,d,g,e,bv,f,j,0x1ff99765a2a8c106ee87ca498],p [D,ba,y,r,i,b6,b0,eN,N,bn,V,b3,bD,ch,l,bc,c,bo] [1,b9,cI,dn,h,b9,cQ,ck,J,x,b,d,g,e,b9,f,W,dt],p [D,ba,y,r,dE,b0,b6,bb,N,bn,V,b3,b7,ch,l,bc,c,df] [1,b9,cI,0xe07af45631d8705afadf88480,ck,cQ,b9,h,J,x,b,d,g,e,b9,f,W,0x51bbb94063b244d3c8cb8c15e],p [D,N,ba,eN,b0,r,i,b6,bo,bn,V,bz,b7,dF,l,bc,c,iS] [1,J,b9,ck,cQ,dn,h,b9,dt,x,b,d,g,e,b9,f,W,0xa3aaa19b954ea429e907365a],p [D,eO,bw,l,bq,bk,r,N,bs,eP,bE,eQ,dG,bb,c,cY] [1,bZ,hi,x,bW,bx,0x2e55d4b4f57ce69388f07a480,J,b,g,f,d,x,h,j,e]]
@[reducible] def c12:List FQ.C:=[p [D,ba,bw,bn,bk,b6,r,b0,N,eR,bs,eP,bE,eQ,dH,bb,c,cY] [1,b9,dj,ce,bx,b9,du,x,J,-0x17ce4948d479ea733d63948800,b,g,f,d,ck,h,j,e],p [D,eO,bw,l,bO,r,bk,b0,N,V,bj,eP,bE,eQ,dH,bb,cY] [1,bZ,hi,e2,W,eG,bx,bZ,J,j,b,g,f,d,x,h,e],p [D,N,I,ba,d2,iV,eS,bk,b6,b0,bb,bs,b3,b7,cz,cA,c,cB] [1,J,fd,cc,ce,du,0xd2362227ee32c28f1004ea980,bx,cc,x,h,b,d,g,e,-0xfcf7406e6cbd24b74e8047f8,j,f],p [D,bb,eS,r,bs,N,bk,iW,bq,cA,d2,b3,b7,cz,b0,c,cB] [1,h,x,0x145866aa7765d30d476b744480,b,J,bx,bZ,bm,0xb5114dc6311471b94fc96868,ce,d,g,e,x,j,f],p [D,l,iX,bs,bb,bn,bk,b6,cA,ba,r,I,b3,b7,cz,N,c,cB] [1,x,ck,b,h,ce,bx,b9,cI,b9,cR,b9,d,g,e,J,j,f],p [D,bb,eS,r,ba,N,bO,bk,b6,bj,bq,cA,V,b3,b7,cz,b0,cB] [1,h,ck,du,b9,J,W,bx,b9,b,cQ,cI,j,d,g,e,x,f],p [D,fY,d2,b0,bk,b6,N,l,r,ba,bs,b3,bD,be,bb,cZ,c,d0] [1,ck,ce,i6,bx,b9,J,dm,gT,b9,b,d,g,e,h,f,j,cI],p [D,N,I,ba,iZ,bk,bn,bb,r,b6,bs,b3,bD,be,j0,cZ,c,d0] [1,J,b9,b9,iq,bx,ce,h,cR,b9,b,d,g,e,x,f,j,cI],p [D,j1,I,bn,bb,bk,r,l,ba,b6,bs,b3,bD,be,N,cZ,c,d0] [1,ck,b9,ce,h,bx,cR,iq,b9,b9,b,d,g,e,J,f,j,cI],p [D,fY,bO,bk,V,b6,N,bj,r,l,b0,b3,bD,be,ba,cZ,bb,d0] [1,ck,W,bx,j,b9,J,b,gT,dm,i6,d,g,e,b9,f,h,cI]]
@[reducible] def c13:List FQ.C:=[p [D,r,eN,b0,bH,cC,i,bg,de,N,V,b3,b7,fZ,eO,bc,c,bo] [1,0xa8f87e6dac64779b65c092670,0x560c33c8328be406cd269fe98,0x11346a33ddbd3ac05e6f3d25a6,0xa9a8b1ee7008b0d7f7ae5c34c,ht,h,ht,0x59f6267cd7988241d3f9978f2,0x12bda064b49b33784cc5b7a6,b,d,g,e,0x20c9d2b7d86278dd9acbd1346,f,W,0x6bed3c39aeae2cedae25934f0],p [D,j2,dI,b0,ba,r,i,b6,l,bg,N,V,bj,b3,b7,fZ,bc,c,bo] [1,fs,ca,d9,bl,d8,h,bl,da,ca,J,b,ez,d,g,e,f,W,cb],p [D,ba,y,b0,l,r,i,b6,bg,dI,N,V,bj,b3,bD,ch,bc,c,bo] [1,bl,d5,d9,da,d8,h,bl,ca,ca,J,b,ez,d,g,e,f,W,cb],p [D,N,ba,dI,b0,bS,r,i,b6,bg,bo,bs,l,bz,b7,dF,bc,c,bG] [1,J,bl,ca,hY,hV,hz,h,bl,fz,cb,b,hJ,d,g,e,f,j,fs],p [D,bO,ba,dI,b0,l,r,i,b6,V,bo,bj,N,bz,b7,dF,bc,bg,bG] [1,W,bl,ca,d9,da,d8,h,bl,j,cb,gF,J,d,g,e,f,ca,fs],p [D,eT,cC,b0,eV,dE,bg,bb,r,bn,V,b3,b7,dF,bH,bc,c,cg] [1,fG,J,fM,fr,bx,J,h,fR,fC,b,d,g,e,ft,f,W,0x2107b259c2922536e54a1125a],p [D,eT,cC,b0,bg,eV,dE,V,bb,bn,r,b3,b7,j3,bH,bc,c,j4] [1,fG,J,fM,J,fr,bx,b,h,fC,fR,d,g,e,ft,f,W,dU],p [D,eT,cC,b0,bg,eV,dE,bn,bb,r,V,b3,b7,ch,bH,bc,c,bT] [1,fG,J,fM,J,fr,bx,fC,h,fR,b,d,g,e,ft,f,W,dU],p [D,ba,bw,r,d1,i,b6,b0,N,bn,V,j5,cP,g0,l,bo,eW,c,bE] [1,b9,dj,dn,fx,h,b9,cQ,J,x,b,0x3d66fe80f31d9ba816c45a708,g,e,b9,dt,d,W,f],p [D,ba,bw,r,d1,i,b6,b0,N,bn,V,g1,j7,bE,l,bo,dJ,c,g2] [1,b9,dj,dn,fx,h,b9,cQ,J,x,b,e,0x3c6cf704fcb2d2b44c0e86e90,f,b9,dt,g,W,d],p [D,ba,bw,r,j8,i,b6,b0,N,bn,V,bE,d1,dJ,l,bo,eW,c,cY] [1,b9,dj,dn,0x3a58876e63e0a7d3bf1eaa998,h,b9,cQ,J,x,b,f,fx,g,b9,dt,d,W,e],p [D,j9,I,V,bg,b0,ba,i,b6,bS,bo,bf,N,bz,b7,ja,bc,c,bG] [1,0x90a2c0d68be03f31d1d301fc0,0x12272a1107b4472c8e670e4600,b,cH,x,cc,h,cc,0x473466e05f8497a13a86f5cc0,0x920af6d137c9276f23dd3e140,-0x691b1113f71961478802754c0,J,d,g,e,f,W,ee],p [D,b0,bf,I,bS,ba,i,b6,g3,bo,N,bg,bs,b3,b7,cz,cA,c,cB] [1,x,fc,0x144594b4412d93c6f33ec63e00,0xb5f07d8353d00d2cbede78480,cc,h,cc,fe,fl,J,fz,b,d,g,e,ee,j,f],p [D,eR,ba,bo,d2,r,N,i,b6,g4,cA,bf,bs,b3,b7,cz,b0,c,cB] [1,-0x192128b8d0af4406160a2e800,bl,cb,ce,0xad901a9b0e404bd5623068c80,J,h,bl,d3,d5,d3,b,d,g,e,x,j,f],p [D,N,ba,jb,eL,b0,i,b6,cA,jd,bo,bf,bs,b3,b7,cz,I,c,cB] [1,J,cc,fe,ce,x,h,cc,ee,du,fl,fc,b,d,g,e,fd,j,f],p [D,bO,bf,V,bS,ba,i,b6,bj,bo,N,I,b0,b3,b7,cz,cA,g3,cB] [1,W,fc,j,du,cc,h,cc,b,fl,J,fd,x,d,g,e,ee,fe,f],p [D,b0,bf,b6,ba,bS,r,i,bg,N,bE,bs,l,bz,cP,bU,bo,c,g5] [1,hY,d3,bl,bl,hV,hz,h,fz,J,f,b,hJ,d,g,e,cb,j,d5],p [D,b6,bf,ba,l,r,i,bO,N,bE,V,bj,b0,bz,cP,bU,bo,bg,g5] [1,bl,d3,bl,da,d8,h,W,J,f,j,gF,d9,d,g,e,cb,ca,d5],p [D,g6,bf,N,d2,g7,i,b6,bq,g8,bo,bg,bs,b3,bD,be,cZ,c,d0] [1,0x8326c2a2c4a506ba7c63d1380,-0x5c15384c90538e8e0dd1c7560,J,0x5f06255960392d24d2233b540,0x37f49b032be7b4f8639131720,h,0x6fe9360657cf69f0c72262e40,0x133d8c9c6cd59cc9b5416e540,0x9da8999df2a611eb4c03aff20,0x77ff45426a3d81fc2f7be2280,0x24209d49646bd995aa4095e40,b,d,g,e,f,j,0x14593c2ebc2c3d80ff8cbbff8],p [D,g7,bf,g6,V,bg,i,b6,bO,bo,N,bj,b4,b3,bD,be,cZ,g8,d0] [5,0x12165cd5e11f1573ecc76ae640,-0x1e9466c6974e233f4d4fb0a2c0,0x26946b3f4fd8de811037039700,bK,0xc7e09f0b62f0dcb608845bc80,bL,0x242cb9abc23e2ae7d98ed5cc80,fk,0x291b5002159b4604a0d2fb5c40,bp,0x355e3d9a519ae7e815eab4f980,0x267b1938d9ab39936a82dca80,bM,bN,bI,bJ,0x31de9c663f3a927fd56b326e40,0x6a8d9010c8129ab76b1007928],p [D,g9,bg,l,cD,b0,bk,ci,bb,bf,V,r,b3,b7,bF,bc,cC,bT] [1,bY,gM,hh,gH,i9,gD,hM,h,gQ,j,hk,d,g,e,f,dc,fv],p [D,bf,ga,je,b4,jf,bk,bb,gb,bT,q,M,b3,b7,bF,bc,c,jg] [1,i3,0x1b50b5544e7131bb4907a33b00,0x1038ebded2cf12e668b25e8300,0x6f84ea9d70b5eae019c2ef680,0x2c26aff34bdfbd8084cf08cc80,0x17c927998d48206ff26a4969a2,h,i3,0x4884c0ce2503e894d50556c58,x,b,d,g,e,f,j,J],p [D,dK,ga,r,bg,bH,bo,i,eX,bf,eY,q,bj,b3,b7,bF,bc,c] [1,b8,0x1fb872c979e616608675454c00,ey,bW,0x195d32dfcd7a309157ee1d6400,0x1bb5c0140e7f7cae87b2ca83c0,h,0x1af402da38952a05238fe75e00,-0xfdc3964bcf30b30433aa2a600,0x4ac1fa6f56dd73dca1e7211e8,b,0x2dfddc33cbbe281cfe0e1df800,d,g,e,f,j],p [D,dK,l,b0,r,bk,bb,bf,dL,q,M,b3,b7,bF,jh,bc,c,bT] [1,b8,bm,bW,0x18c3936a9796a6fbd07f9be280,h1,h,bm,e0,x,b,d,g,e,bv,f,j,bX],p [D,gc,eZ,bq,r,l,bk,bb,bf,q,M,b3,b7,bF,dL,bc,c,bT] [1,b8,0x4c07cbd884392b08a59bd5f00,bW,ey,fJ,iv,h,hL,x,b,d,g,e,fE,f,j,bX],p [D,gd,bq,eZ,r,bf,bk,bb,q,M,b3,b7,bF,dL,bc,c,bT] [1,b8,dk,fE,fP,hL,iv,h,x,b,d,g,e,fE,f,j,bX],p [D,dK,r,b0,eR,bk,bb,bf,dL,bn,q,b3,b7,bF,g4,bc,c,bT] [1,b8,0x23db5ce01338c5d0b0d4e09a80,0x1c8ad2d4a3b02378ef31b15800,-0x1173095f280e04a40edc6ca000,h1,h,bm,e0,x,b,d,g,e,bv,f,j,bX],p [D,gf,eX,r,bq,i,bf,eY,q,M,b3,b7,bF,bc,c,bb] [1,b8,iw,fP,dk,hH,f5,h6,x,b,d,g,e,f,j,im],p [D,bq,bb,bf,gc,jj,bk,r,gb,q,M,b3,b7,bF,jk,bc,c,bT] [1,0x111a63af627fbc2b972f6aa800,h,fw,b8,0x70c8b49378876c01de12bd800,fK,0x69f3eabe46c1166d2492b5280,0x76530f8fd16bf38958e2dd000,x,b,d,g,e,hC,f,j,bX],p [D,gd,bf,bb,i,eX,bq,q,M,b3,b7,bF,r,bc,c,eY] [1,b8,f5,im,hH,iw,dk,x,b,d,g,e,fP,f,j,h6],p [D,dM,I,bb,bf,dN,bk,l,ci,q,M,b3,b7,bF,b0,bc,c,bT] [1,J,en,h,e3,b,dV,eF,eE,x,b,d,g,e,dX,f,j,ei],p [D,dM,l,bb,dN,bf,bk,I,ci,q,M,b3,b7,bF,b0,bc,c,bT] [1,J,eF,h,b,e3,dV,en,eE,x,b,d,g,e,dX,f,j,ei]]
@[reducible] def c14:List FQ.C:=[p [D,g9,bg,l,cD,b0,bk,bb,bf,ci,V,r,b3,b7,ch,bc,cC,dg] [1,bY,gM,hh,gH,i9,gD,h,gQ,hM,j,hk,d,g,e,f,dc,fv],p [D,dK,bf,I,eZ,l,bk,bb,r,cD,q,M,b3,b7,ch,bc,c,dg] [1,b8,fw,fw,0x21bc882137066287f254cee00,0x43f776798fb7fa6af61dafa00,fK,h,0x207219485e24947ab3a4e6080,hC,x,b,d,g,e,f,j,bX],p [D,gf,b0,bb,jl,r,bk,cD,bH,q,M,b3,b7,ch,bf,bc,c,dg] [1,b8,0xa0dd8662af7456b794e3ed000,h,hg,0x7dd68f689f8c262263df35480,fK,hg,W,x,b,d,g,e,f5,f,j,bX],p [D,dM,ci,l,bf,dN,bk,I,bb,q,M,b3,b7,ch,b0,bc,c,dg] [1,J,eE,eF,e3,b,dV,en,h,x,b,d,g,e,dX,f,j,ei],p [D,dM,I,bb,dN,l,bk,bf,ci,q,M,b3,b7,ch,b0,bc,c,dg] [1,J,en,h,b,eF,dV,e3,eE,x,b,d,g,e,dX,f,j,ei],p [D,bg,bf,l,f0,r,jn,b6,b0,ba,N,V,bj,b3,b7,bU,bc,c,f1] [1,ca,d3,da,f4,d8,d5,bl,d9,bl,J,b,ez,d,g,e,f,W,gA],p [D,ba,r,bg,f0,bf,l,b6,N,f1,b0,V,bj,bz,b7,bU,bc,c,jo] [1,bl,d8,ca,f4,d3,da,bl,J,gA,d9,b,ez,d,g,e,f,W,d5],p [D,jp,cC,r,ci,f0,bf,b0,l,f1,cD,bg,V,b3,b7,bU,bc,c] [1,dU,J,hm,hl,f4,hR,i2,hr,hB,gZ,cH,b,d,g,e,f,W],p [D,bg,f2,l,jq,r,bf,b6,b0,ba,N,V,bj,b3,b7,bU,bc,c,dO] [3,0xe48925ee5e2bfdebe6ef2b800,h,0x12feca018d039c9fe290db7000,hn,0xd8c3afb85a871981fd8383580,gC,eD,0x12f5bb784014cda9049c4800,eD,fQ,fJ,0x17c7f75fac648e2eafb7607000,fD,fI,dd,fj,ir,gy],p [D,N,f2,r,bg,bS,bf,l,b6,b0,dO,bs,ba,bz,cP,bU,bc,c,jr] [3,fQ,h,0xf1e4d8712b365d88138db1d80,ce,0x192128b8d0af4406160a2e800,gC,0x116cb775fff8a85f8130388800,eD,0x1a50847054b090e0a653f3000,gy,fJ,eD,fD,fI,dd,fj,fk,hn],p [D,bO,f2,r,bg,l,bf,cD,b6,V,ba,bj,N,bz,cP,bU,bc,I,dO] [3,ir,h,0x16529897a931a1621f6b9530c0,0x56f3f074a197b4715d6f974c0,0x1311bfbd0543b16d8b9577b800,-0x56f3f074a197b4715d6f974c0,0xb0fa82d82bb95bd92bdf79410,hj,fk,hj,0x19d69cf460ee4a8c074fa83a40,fQ,fD,fI,dd,fj,hZ,-0x13466fb5246b3d47d17dbf3fc],p [D,js,dO,r,ci,b0,bf,cC,l,bb,cD,bg,V,b3,b7,bU,bc,c] [1,dU,hB,hm,hl,i2,hR,J,hr,h,gZ,cH,b,d,g,e,f,W],p [D,bg,bf,l,cD,jt,ci,b6,r,ba,N,V,bj,b3,b7,bU,bc,c,bb] [21,0x2ed116cf2a3b8ebb98742f2c80,-0x147dfdfabf9fff5d99ba183ac0,0x8e429bc7486309c8d0a9a30340,0x3be0de064c0eb89b040b0b15f0,0x10b7d48cc0e94f127b93bc8736,hZ,gP,0x937bce897cd239e4dc5db75a00,gP,0x6ac9cb55b714ae657411d1a00,0x42be1f15926cecff688b230400,0x6f7064259d8d233f846477d80,0x2bad275a893d846b8fad12858,0x402fc485c000006b30976ca30,0x6a9d34f738d1455e42ace334e,0xa5fe338492c1b2f1b594cfc9,0x641d2ea05ba3637f1cd0b48600,0x823367bc205ddb6b4326e0ac0]]
@[reducible] def c15:List FQ.C:=[p [D,bw,l,ba,bS,dh,i,b6,b0,r,N,bg,V,ju,cP,g0,bo,dP,c,bE] [1,eo,ej,bl,ec,ff,h,bl,ed,ew,J,cH,b,0x10f6fe3d445c2a4870f967508,g,e,cb,d,W,f],p [D,bw,l,ba,bS,dh,i,b6,b0,r,N,bg,V,g1,jv,bE,bo,dQ,c,g2] [1,eo,ej,bl,ec,ff,h,bl,ed,ew,J,cH,b,e,0xffcf6c14df16154a64393c90,f,cb,g,W,d],p [D,bw,l,ba,bS,jw,i,b6,b0,r,N,bg,V,bE,dh,dQ,bo,dP,c,cY] [1,eo,ej,bl,ec,0xde8872ab51f36741953b7798,h,bl,ed,ew,J,cH,b,f,ff,g,cb,d,W,e],p [D,bw,bA,ba,de,dh,bk,b6,b0,r,N,bg,V,dG,bE,dQ,bb,dP,c,cY] [7,0x1444a208cbde22b266b53e0a00,0x2290160abcea242bda253131a0,hX,0x1091d417f9c656752289030520,0x23f44ea01869d6f24016d50d8,0x1cfb7f8629ee421c7593817ae,hX,0x4f0ed56e73dd6cd61fd74889a0,0x865b360f7aae1c24a7e0e5d960,hb,0x8fd13a8061a75bc9005b54360,gW,0x7ad829d56ec87fb98bfa4460,ho,0x15654181eaaaaace6587cee10,hU,iu,h8,ha],p [D,ba,bw,r,d1,b0,b6,bb,N,bn,V,jx,dH,dJ,eW,dG,gh,jy,c,df] [1,b9,dj,0x9f93be33b29489dd9dfeaa756,hA,x,b9,h,J,0x2d79015e6a83fe972594e254,b,e,0x24ccc878477a76758b91a0ad6,g,d,0x316e3742700b0e84bb0c982d6,f,dd,W,0x243c95fa0c86c7f082f787e06]]
@[reducible] def c16:List FQ.C:=[p [D,bw,l,ba,bS,dh,r,b6,b0,bb,N,bg,V,gi,cP,dQ,dP,jA,jB,c,df] [1,eo,ej,bl,ec,0x3d06642d5106fd26219b573e,ew,bl,ed,h,J,cH,b,e,0x152806652feaee2827bd6b2a,0x1bbf6ac3c3e44f1d529d9246,d,f,dd,W,0x6b204bb03545610a70ad3b95e],p [D,bb,bw,r,d1,l,gj,ba,b6,b0,dH,V,jC,dG,N,gk,gl,jD,gm,c,df] [1,h,0x21b3dcf5a5f6e8dd0135e0d60,0x7abfe10b4c17f414a4d83e794,dd,0x37f3afc21364f0a7d24ff5838,hA,h7,h7,0x2dc04ed8b3596c4b162288fc8,0x2a3a33f9898fd4c75881b478c,b,e,0x140897567304763c18b7f6590,J,g,0x148b9aa4a03c7ad39256309a0,f,d,W,0x38c8309eacc342c4154db87a6],p [D,bb,bw,r,d1,jE,gj,ba,b6,l,b0,dJ,V,N,gm,gi,gl,gh,gk,c,df] [7,hU,0x1e4f637f77c118a18cd5fd1210,0x32c4df8f921db2a330a89d10d0,ik,0x1181356f7280f9a518954d8a08,0x81587f981348477769ed55482,gV,gV,0x1880ebe11a9f1718e90ea56d60,0x13fdd3829c5431915ca371eaa0,ik,gW,hb,iu,ha,0xed4ea7692511838c1e607c800,ho,0x82c3d82acb7d5f54cb16be6c,h8,0x3030a1836a4d095713c7a0c432]]
end _F434_0
private theorem _k0:W.ok 1 _F434_0.c0=true:=by decide +kernel
private theorem _k1:W.ok 2 _F434_0.c1=true:=by decide +kernel
private theorem _k2:W.ok 3 _F434_0.c2=true:=by decide +kernel
private theorem _k3:W.ok 3 _F434_0.c3=true:=by decide +kernel
private theorem _k4:W.ok 6 _F434_0.c4=true:=by decide +kernel
private theorem _k5:W.ok 7 _F434_0.c5=true:=by decide +kernel
private theorem _k6:W.ok 8 _F434_0.c6=true:=by decide +kernel
private theorem _k7:W.ok 9 _F434_0.c7=true:=by decide +kernel
private theorem _k8:W.ok 16 _F434_0.c8=true:=by decide +kernel
private theorem _k9:W.ok 17 _F434_0.c9=true:=by decide +kernel
private theorem _k10:W.ok 17 _F434_0.c10=true:=by decide +kernel
private theorem _k11:W.ok 17 _F434_0.c11=true:=by decide +kernel
private theorem _k12:W.ok 17 _F434_0.c12=true:=by decide +kernel
private theorem _k13:W.ok 18 _F434_0.c13=true:=by decide +kernel
private theorem _k14:W.ok 18 _F434_0.c14=true:=by decide +kernel
private theorem _k15:W.ok 19 _F434_0.c15=true:=by decide +kernel
private theorem _k16:W.ok 20 _F434_0.c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G64Psi73skipdx462a0n0sb:JRulesB72 .d .skip 64 ⟨1108312669789998179634845080704,1108312669789998179634845080704,-1382480868568020701821019136000,151111291792849768681108352608,727760199977201447250839832992,-878871491770051215931948185600,-224150823179231961361768882592,0,93774593136737018897008210334,1382480868568020701821019136000,25180468839898474294453547520,-251804688398984742944535475200,-317747665602119595768476780608,0,10298807947809655852720047352,15135076718606197896448245104,25139400013896456609882196886⟩ 0 2446301764997134589656041957:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.pay.floor;have m6:=h.pay.pos;have m7:=h.q.he.1;have m9:=h.q.hv.1;have x0:=h.q.hv.2;have x1:=h.q.hc;have x2:=h.q.hL;have x3:=h.q.hi;have x4:=h.q.hr;have x6:=h.q.hX;have x8:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q4,t1,t9⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
  ·have jetCostZ:=pickZero73_0 (by decide) q3 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨q7,q1,q9,o9⟩|⟨q7,q1,q9,o9,w6⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·exact W.g16 _k8 0 q3 erz ezr x1 x3 m6 q2 m9 q4 t1 t9 o9 bzero
    ·exact W.g16 _k8 1 q3 re erz ezr x1 x3 m6 bone un q4 t1 t9 o9 q2
   ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·exact W.g16 _k8 2 q3 erz ezr x1 x3 m6 q2 m9 q4 t1 t9 w6 bzero
    ·exact W.g16 _k8 3 q3 re erz ezr x1 x3 m6 bone un q2 q4 t1 t9 w6
  ·have jetCostZ:=pickZero73_1 (by decide) q3 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨q7,q1⟩|⟨q7,q1,q9⟩
   ·rcases h.noGPay with q2|⟨q2,y5⟩|q2
    ·exact W.g17 _k9 0 m9 ez az hz.hw x1 q2 x0 m6 um bone x2 x6 q4 q1 bzero q3
    ·exact W.g17 _k9 1 y5 hz.hw ez az x4 x1 erz x0 bone ezr x2 x6 q4 q1 m5 q3
    ·rcases h.fix with q0|⟨q0,y9,o8⟩
     ·rcases h.zeros60 with ⟨y0,y4⟩|⟨y0,y4⟩|⟨y0,y4,y8,y2⟩|⟨y0,y4,y8,y2⟩|⟨y0,y4,y8,y2⟩|⟨y0,y4,y8,y2⟩|⟨y0,y4,y8,y2⟩
      ·exact False.elim (W.f1 _k0 0 y0 q0)
      ·exact W.g17 _k9 2 q2 x8 ez ezr q0 x1 y4 m7 x2 x6 q4 x3 q1 bzero q3
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,o6⟩|q5|q5|q5
       ·exact False.elim (W.f1 _k0 0 q5 q0)
       ·exact False.elim (W.f3 _k2 0 q5 y4)
       ·exact W.g17 _k9 3 y2 ezr m7 erz x1 hz.hw y8 q0 un x2 x6 q4 q5 q1 bzero q3
       ·exact W.g17 _k9 4 q5 erz x0 x1 hz.hw m7 q0 ut x2 x6 q4 x8 q1 bzero q3
       ·exact W.g17 _k9 5 q5 un m9 x1 ezr x8 o6 q0 erz x2 x6 q4 m7 q1 bzero q3
       ·exact W.g17 _k9 6 q5 x0 m9 ezr q0 x1 erz m7 y8 ut x2 x6 q4 q1 bzero q3
       ·exact W.g17 _k9 7 q5 x0 x1 m7 erz m9 ezr q0 x2 x6 q4 x8 q1 bzero q3
       ·exact W.g17 _k9 8 q5 q0 x8 erz m9 x1 m7 x0 x2 x6 q4 ezr q1 bzero q3
      ·rcases h.zero66 with q5|q5|q5|q5
       ·exact False.elim (W.f1 _k0 0 q5 q0)
       ·exact False.elim (W.f3 _k2 1 y4 q5)
       ·rcases h.vCases with q8|⟨q8,t0,w7,w1,w8,w9⟩
        ·rcases h.alignedZero73 y0 y4 with ⟨q6,alignedPay⟩|⟨⟨q6,t2⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
         ·rcases alignedPay with y6|y6
          ·exact W.g17 _k9 9 y2 x4 m7 erz x1 ezr q6 q0 m9 x2 x6 q4 y6 q1 bzero q3
          ·exact W.g17 _k9 10 y6 m9 m7 x1 erz x8 q0 ut x2 x6 q4 x0 q1 bzero q3
         ·rcases alignedPay with y6|⟨y6,w3⟩
          ·exact W.g17 _k9 11 y2 t2 m7 x4 x1 ezr erz q0 m9 x2 x6 q4 y6 q1 bzero q3
          ·exact W.g17 _k9 12 x8 w3 x4 x0 x1 m9 erz q0 ut x2 x6 q4 m7 q1 bzero q3
         ·exact W.g17 _k9 13 y2 q6 m7 x1 ezr x4 erz q0 ut x2 x6 q4 x0 q1 bzero q3
         ·rcases alignedPay with y6|y6
          ·exact W.g17 _k9 14 q6 x4 m7 erz x1 ezr y2 q0 m9 x2 x6 q4 y6 q1 bzero q3
          ·exact W.g17 _k9 15 y6 erz x0 x1 m9 x8 m7 q0 ut x2 x6 q4 x4 q1 bzero q3
         ·rcases alignedPay with y6|y6
          ·exact W.g17 _k9 16 q6 x4 y2 m7 x1 ezr erz q0 m9 x2 x6 q4 y6 q1 bzero q3
          ·exact W.g17 _k9 17 y6 m7 x8 erz x1 m9 x0 q0 ut x2 x6 q4 x4 q1 bzero q3
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
         exact W.g17 _k9 18 y2 vr ez erz x1 x3 ut uv q0 x2 x6 q4 t0 q1 bzero q3
       ·rcases h.zero67 with q8|q8|q8|⟨q8,t0⟩|q8|q8|q8
        ·exact False.elim (W.f1 _k0 0 q8 q0)
        ·exact False.elim (W.f3 _k2 1 y4 q8)
        ·exact W.g17 _k9 19 y2 erz m9 x4 x1 q5 q8 q0 ut x2 x6 q4 m7 q1 bzero q3
        ·exact W.g17 _k9 20 y2 t0 q5 m9 x4 x1 m7 ezr q0 x2 x6 q4 erz q1 bzero q3
        ·exact W.g17 _k9 21 y2 q8 q5 x4 x1 m9 m7 ezr q0 x2 x6 q4 erz q1 bzero q3
        ·exact W.g17 _k9 22 q8 q5 m7 ezr x4 x1 y2 q0 m9 x2 x6 q4 erz q1 bzero q3
        ·exact W.g17 _k9 23 q8 q5 x3 m7 y8 x1 ut ezr q0 x2 x6 q4 erz q1 bzero q3
      ·exact W.g17 _k9 24 y2 x0 m9 erz x1 y8 ez q0 ut x2 x6 q4 x4 q1 bzero q3
      ·rcases h.vCases with q5|⟨q5,o6,t4,t3,t7,t8⟩
       ·rcases h.neg hz with q8|⟨q8,t0⟩
        ·rcases h.alignedZero73 y0 y4 with ⟨q6,alignedPay⟩|⟨⟨q6,t2⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
         ·rcases alignedPay with y6|y6
          ·exact W.g17 _k9 25 y2 hz.hw ut m7 x1 q6 x4 q0 erz x2 x6 q4 y6 q1 bzero q3
          ·exact W.g17 _k9 26 y6 m9 x0 x1 m7 x8 q0 ut x2 x6 q4 erz q1 bzero q3
         ·rcases alignedPay with y6|⟨y6,w3⟩
          ·exact W.g17 _k9 27 t2 x4 q6 m7 x1 ezr erz q0 m9 x2 x6 q4 y6 q1 bzero q3
          ·exact W.g17 _k9 28 w3 x8 m7 x1 ezr erz q0 m9 x2 x6 q4 x0 q1 bzero q3
         ·exact W.g17 _k9 29 y2 q6 m7 hz.hw x1 erz x4 q0 ut x2 x6 q4 x0 q1 bzero q3
         ·rcases alignedPay with y6|y6
          ·exact W.g17 _k9 30 q6 x4 m7 erz x1 ezr y2 q0 m9 x2 x6 q4 y6 q1 bzero q3
          ·exact W.g17 _k9 31 y6 hz.hw m7 x0 x1 erz x8 q0 ut x2 x6 q4 x4 q1 bzero q3
         ·rcases alignedPay with y6|y6
          ·exact W.g17 _k10 0 q6 x4 m7 erz x1 ezr y2 q0 m9 x2 x6 q4 y6 q1 bzero q3
          ·exact W.g17 _k10 1 y6 hz.hw m7 x0 x1 erz x8 q0 ut x2 x6 q4 x4 q1 bzero q3
        ·rcases h.zero67 with q6|q6|q6|⟨q6,t2⟩|q6|q6|q6
         ·exact False.elim (W.f1 _k0 1 q0 q6)
         ·exact False.elim (W.f3 _k2 0 q6 y4)
         ·exact W.g17 _k10 2 x8 q0 x3 re ut x1 q5 q6 x4 q8 x2 x6 q4 q1 bzero q3
         ·exact W.g17 _k10 3 re t2 m7 x8 x1 q8 x3 q5 q0 ut x2 x6 q4 q1 bzero q3
         ·exact W.g17 _k10 4 x4 q6 re q8 x1 av x3 q5 q0 un x2 x6 q4 q1 bzero q3
         ·exact W.g17 _k10 5 q6 re x3 q8 x1 x8 x4 q5 q0 ut x2 x6 q4 q1 bzero q3
         ·exact W.g17 _k10 6 q6 re x3 q8 x1 x8 x4 q5 q0 ut x2 x6 q4 q1 bzero q3
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
        exact W.g17 _k10 7 y2 q2 ez m7 x1 x3 vr uv q0 x2 x6 q4 o6 q1 bzero q3
      ·rcases h.vCases with q5|⟨q5,o6,t4,t3,t7,t8⟩
       ·rcases h.alignedZero73 y0 y4 with ⟨q8,alignedPay⟩|⟨⟨q8,t0⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
        ·rcases alignedPay with q6|q6
         ·exact W.g17 _k10 8 y2 erz ut x4 x1 q8 hz.hw q0 m7 x2 x6 q4 q6 q1 bzero q3
         ·exact W.g17 _k10 9 q6 m9 ez x1 m7 x8 q0 ut x2 x6 q4 erz q1 bzero q3
        ·rcases alignedPay with q6|⟨q6,t2⟩
         ·exact W.g17 _k10 10 y2 t0 x4 m7 x1 ezr erz q0 m9 x2 x6 q4 q6 q1 bzero q3
         ·exact W.g17 _k9 28 t2 x8 m7 x1 ezr erz q0 m9 x2 x6 q4 x0 q1 bzero q3
        ·exact W.g17 _k10 11 y2 q8 m7 hz.hw x1 erz x0 q0 ut x2 x6 q4 x4 q1 bzero q3
        ·rcases alignedPay with q6|q6
         ·exact W.g17 _k10 12 q8 erz m7 x4 x1 ezr y2 q0 m9 x2 x6 q4 q6 q1 bzero q3
         ·exact W.g17 _k10 13 q6 x0 m7 hz.hw x1 erz x8 q0 ut x2 x6 q4 x4 q1 bzero q3
        ·rcases alignedPay with q6|q6
         ·exact W.g17 _k10 14 q8 erz m7 x4 x1 ezr y2 q0 m9 x2 x6 q4 q6 q1 bzero q3
         ·exact W.g17 _k10 15 q6 x0 x4 hz.hw x1 erz x8 q0 ut x2 x6 q4 m7 q1 bzero q3
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
        exact W.g17 _k10 16 y2 q2 ez m7 x1 x3 vr uv q0 x2 x6 q4 o6 q1 bzero q3
     ·exact W.g17 _k10 17 o8 hz.hw ez az x4 x1 erz x0 bone x2 x6 q4 ezr q1 q2 q3
   ·rcases h.noGPay with q2|⟨q2,y5⟩|q2
    ·exact W.g17 _k10 18 m9 ez az hz.hw x1 q2 x0 m6 um bone x2 x6 q4 q9 bzero q3
    ·exact W.g17 _k10 19 hz.hw ez az x4 x1 erz x0 bone ezr y5 x2 x6 q4 q9 m5 q3
    ·rcases h.fix with q0|⟨q0,y9,o8⟩
     ·rcases h.zeros60 with ⟨y0,y4⟩|⟨y0,y4⟩|⟨y0,y4,y8,y2⟩|⟨y0,y4,y8,y2⟩|⟨y0,y4,y8,y2⟩|⟨y0,y4,y8,y2⟩|⟨y0,y4,y8,y2⟩
      ·exact False.elim (W.f1 _k0 0 y0 q0)
      ·exact W.g17 _k10 20 x8 ez ezr q0 x1 y4 m7 q2 x2 x6 q4 x3 q9 bzero q3
      ·exact W.g17 _k10 21 erz m9 x0 x1 hz.hw x8 q0 ut y2 x2 x6 q4 q9 bzero q3
      ·rcases h.zero66 with q5|q5|q5|q5
       ·exact False.elim (W.f1 _k0 0 q5 q0)
       ·exact False.elim (W.f3 _k2 0 q5 y4)
       ·rcases h.vCases with q8|⟨q8,t0,w7,w1,w8,w9⟩
        ·exact W.g17 _k10 22 x4 x3 erz x1 q8 q5 q0 ut y2 x2 x6 q4 x8 q9 bzero q3
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
         exact W.g17 _k10 23 vr ez erz x1 x3 ut uv q0 y2 x2 x6 q4 t0 q9 bzero q3
       ·exact W.g17 _k10 24 q5 ez erz x1 x3 q0 un h.q.he.2 y2 x2 x6 q4 ezr q9 bzero q3
      ·exact W.g17 _k10 25 x0 m9 erz x1 y8 ez q0 ut y2 x2 x6 q4 x4 q9 bzero q3
      ·rcases h.vCases with q5|⟨q5,o6,t4,t3,t7,t8⟩
       ·rcases h.neg hz with q8|⟨q8,t0⟩
        ·rcases h.zero67 with q6|q6|q6|⟨q6,t2⟩|q6|q6|q6
         ·exact False.elim (W.f1 _k0 1 q0 q6)
         ·exact False.elim (W.f3 _k2 0 q6 y4)
         ·exact W.g17 _k10 26 m7 erz x1 x8 q6 x0 q0 ut x2 x6 q4 m9 q9 bzero q3
         ·exact W.g17 _k10 27 t2 x8 m7 x1 ezr erz q0 m9 x2 x6 q4 x0 q9 bzero q3
         ·exact W.g17 _k10 28 q6 m7 hz.hw x1 erz x4 q0 ut y2 x2 x6 q4 x0 q9 bzero q3
         ·exact W.g17 _k10 29 hz.hw m7 x0 x1 erz x8 q0 ut q6 x2 x6 q4 x4 q9 bzero q3
         ·exact W.g17 _k10 30 hz.hw m7 x0 x1 erz x8 q0 ut q6 x2 x6 q4 x4 q9 bzero q3
        ·rcases h.zero67 with q6|q6|q6|⟨q6,t2⟩|q6|q6|q6
         ·exact False.elim (W.f1 _k0 1 q0 q6)
         ·exact False.elim (W.f3 _k2 0 q6 y4)
         ·exact W.g17 _k10 31 q0 x3 re ut x1 q5 q6 x4 q8 x8 x2 x6 q4 q9 bzero q3
         ·exact W.g17 _k11 0 t2 m7 x8 x1 q8 x3 q5 q0 ut re x2 x6 q4 q9 bzero q3
         ·exact W.g17 _k11 1 q6 re q8 x1 av x3 q5 q0 un x4 x2 x6 q4 q9 bzero q3
         ·exact W.g17 _k11 2 re x3 q8 x1 x8 x4 q5 q0 ut q6 x2 x6 q4 q9 bzero q3
         ·exact W.g17 _k11 3 re x3 q8 x1 x8 x4 q5 q0 ut q6 x2 x6 q4 q9 bzero q3
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
        exact W.g17 _k11 4 q2 ez m7 x1 x3 vr uv q0 y2 x2 x6 q4 o6 q9 bzero q3
      ·rcases h.vCases with q5|⟨q5,o6,t4,t3,t7,t8⟩
       ·rcases h.zero67 with q8|q8|q8|⟨q8,t0⟩|q8|q8|q8
        ·exact False.elim (W.f1 _k0 0 q8 q0)
        ·exact False.elim (W.f3 _k2 0 q8 y4)
        ·exact W.g17 _k11 5 m7 erz x1 x8 q8 ez q0 ut x2 x6 q4 m9 q9 bzero q3
        ·exact W.g17 _k11 6 t0 x8 m7 x1 ezr erz q0 m9 x0 x2 x6 q4 q9 bzero q3
        ·exact W.g17 _k11 7 q8 m7 hz.hw x1 erz x0 q0 ut y2 x2 x6 q4 x4 q9 bzero q3
        ·exact W.g17 _k11 8 x0 m7 hz.hw x1 erz x8 q0 ut q8 x2 x6 q4 x4 q9 bzero q3
        ·exact W.g17 _k11 9 x0 x4 hz.hw x1 erz x8 q0 ut q8 x2 x6 q4 m7 q9 bzero q3
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
        exact W.g17 _k11 10 q2 ez m7 x1 x3 vr uv q0 y2 x2 x6 q4 o6 q9 bzero q3
     ·exact W.g17 _k11 11 hz.hw ez az x4 x1 erz x0 bone o8 x2 x6 q4 ezr q9 q2 q3
  ·have jetCostZ:=pickZero73_2 (by decide) q3 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨q7,q1⟩
   ·rcases h.noGPay with q2|⟨q2,y5⟩|q2
    ·exact False.elim (W.f8 _k6 0 hz.hw m7 az q2 h.b0 m9 x0 h.so q3)
    ·exact W.g17 _k11 12 y5 hz.hw ez az x4 x1 erz x0 bone ezr x2 x6 q4 q1 m5 q3
    ·rcases h.zeros60 with ⟨q0,y9⟩|⟨q0,y9⟩|⟨q0,y9,o8,o5⟩|⟨q0,y9,o8,o5⟩|⟨q0,y9,o8,o5⟩|⟨q0,y9,o8,o5⟩|⟨q0,y9,o8,o5⟩
     ·exact W.g17 _k11 13 y9 hz.hw ez az x4 x1 erz x0 bone x2 x6 q4 ezr q1 q2 q3
     ·exact W.g17 _k11 14 q2 x8 ez ezr q0 x1 y9 m7 x2 x6 q4 x3 q1 bzero q3
     ·exact W.g17 _k11 15 o5 erz m9 x0 x1 hz.hw x8 q0 ut x2 x6 q4 q1 bzero q3
     ·exact W.g17 _k11 16 o5 ezr ez erz x1 x3 q0 un h.q.he.2 x2 x6 q4 x8 q1 bzero q3
     ·exact W.g17 _k11 17 o5 x0 m9 erz x1 o8 ez q0 ut x2 x6 q4 x4 q1 bzero q3
     ·exact W.g17 _k11 18 o5 q2 ez x3 x1 ezr q0 m7 x2 x6 q4 x8 q1 bzero q3
     ·exact W.g17 _k11 19 o5 q2 ez x3 x1 ezr q0 m7 x2 x6 q4 x8 q1 bzero q3
  ·have jetCostZ:=pickZero73_3 (by decide) q3 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨q7,q1⟩
   ·rcases h.noGPay with q2|⟨q2,y5⟩|q2
    ·exact False.elim (W.f8 _k6 1 h.so hz.hw m7 az q2 h.b0 m9 x0 q3)
    ·exact W.g17 _k11 20 y5 hz.hw ez az x4 x1 erz x0 bone ezr x2 x6 q4 q1 m5 q3
    ·rcases h.zeros60 with ⟨q0,y9⟩|⟨q0,y9⟩|⟨q0,y9,o8,o5⟩|⟨q0,y9,o8,o5⟩|⟨q0,y9,o8,o5⟩|⟨q0,y9,o8,o5⟩|⟨q0,y9,o8,o5⟩
     ·exact W.g17 _k11 21 y9 hz.hw ez az x4 x1 erz x0 bone x2 x6 q4 ezr q1 q2 q3
     ·exact W.g17 _k11 22 q2 x8 ez ezr q0 x1 y9 m7 x2 x6 q4 x3 q1 bzero q3
     ·exact W.g17 _k11 23 o5 erz m9 x0 x1 hz.hw x8 q0 ut x2 x6 q4 q1 bzero q3
     ·exact W.g17 _k11 24 o5 ezr ez erz x1 x3 q0 un h.q.he.2 x2 x6 q4 x8 q1 bzero q3
     ·exact W.g17 _k11 25 o5 x0 m9 erz x1 o8 ez q0 ut x2 x6 q4 x4 q1 bzero q3
     ·exact W.g17 _k11 26 o5 q2 ez x3 x1 ezr q0 m7 x2 x6 q4 x8 q1 bzero q3
     ·exact W.g17 _k11 27 o5 q2 ez x3 x1 ezr q0 m7 x2 x6 q4 x8 q1 bzero q3
  ·have jetCostZ:=pickZero73_4 (by decide) q3 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨q7,q1,q9⟩|⟨q7,q1,q9⟩|⟨q7,q1⟩
   ·exact W.g16 _k8 4 ez kwz x1 x3 uk m6 uv bone x2 q1 q4 kz q9 bzero q3
   ·exact W.g16 _k8 5 ez kwz x1 x3 uk m6 uv bone x2 x6 q4 kz q9 bzero q3
   ·exact W.g16 _k8 6 ez kwz x1 x3 uk m6 uv bone x2 x6 q4 kz q1 bzero q7
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.pay.floor;have m6:=h.pay.pos;have m7:=h.q.he.1;have m8:=h.q.he.2;have x1:=h.q.hc;have x2:=h.q.hL;have x3:=h.q.hi;have x6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4,t1⟩|⟨q3,q4,t1⟩|⟨q3,q4⟩
  ·rcases hf with q7|q7
   ·exact W.g18 _k13 0 x3 q7 ie m8 m5 x1 av uk m6 bone x2 x6 q4 h.q.hK jetCost bzero hg
   ·exact W.g18 _k13 1 q3 q7 ie h.so x3 x1 h.b0 m7 av m6 bone un x2 x6 q4 jetCost bzero hg
  ·rcases h.far1 hg more q3 with q7|q7
   ·rcases hf with q2|q2
    ·exact W.g17 _k11 28 h.so q3 x3 x1 h.b0 ie q2 m6 uv bone x2 q7 q4 m7 jetCost bzero hg
    ·exact W.g18 _k13 2 h.so q3 ie m7 x3 x1 h.b0 av q2 m6 bone un x2 q7 q4 jetCost bzero hg
   ·exact W.g17 _k11 29 h.so q3 x3 gr ie h.b0 cm m6 uv bone x2 x6 q4 m7 jetCost bzero q7
  ·rcases id hp with q7|⟨q7,q1⟩|q7
   ·exact False.elim (W.f3 _k2 2 q7 q3)
   ·rcases hf with q2|q2
    ·exact W.g17 _k11 30 m6 h.so q2 ie x3 x1 h.b0 hg uv bone q1 x6 t1 m7 jetCost bzero q3
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·exact W.g18 _k13 3 m6 h.so q2 ie h.q.ha x3 x1 h.b0 av hg q0 m7 q1 x6 t1 jetCost bzero q7
     ·exact W.g18 _k13 4 q0 h.so q2 ie m7 x3 x1 h.b0 bone hg un m6 q1 x6 t1 jetCost av q7
   ·exact W.g18 _k13 5 hw m5 ie her gr av cm x3 uv bone x2 x6 t1 m8 jetCost bzero q7
  ·exact W.g18 _k13 6 hw m5 ie av her gr bone cm uv x3 x2 x6 t1 m8 jetCost bzero q3
  ·exact W.g18 _k13 7 hw m5 ie av her gr uv cm x3 bone x2 x6 q4 m8 jetCost bzero q3
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pos;have m7:=h.q.he.1;have x1:=h.q.hc;have x3:=h.q.hi;have x5:=h.q.ha;have u1:=h.b0;have u2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with y1|y1
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y1 cost cost jetCost (by decide) (by decide) (by decide)
   simp only[JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q7,q1⟩:=jetCell
    rcases nu with q2|q2
    ·exact W.g19 _k15 0 hk m7 u2 x5 q2 x1 u1 ie x3 m6 av bone q7 hX wax1 hg lmu bzero q1
    ·exact W.g18 _k13 8 u2 hk x3 q2 x1 u1 ie m6 uv bone q7 hX wax1 m7 hg lmu bzero q1
   ·obtain ⟨q7,q1,q9,o9⟩:=jetCell
    rcases nu with q2|q2
    ·exact W.g19 _k15 1 hk m7 u2 x5 q2 x1 u1 ie x3 m6 av bone wax3 q7 o9 hg xmu bzero wax1
    ·exact W.g18 _k13 9 u2 hk x3 q2 x1 u1 ie m6 uv bone wax3 q7 o9 m7 hg xmu bzero wax1
   ·obtain ⟨q7,q1,q9,o9⟩:=jetCell
    rcases nu with q2|q2
    ·exact W.g19 _k15 2 hk m7 u2 x5 q7 x1 u1 ie x3 m6 av bone o9 q2 xmu hg lmu bzero wax3
    ·exact W.g18 _k13 10 u2 hk x3 q7 x1 u1 ie m6 uv bone o9 q2 xmu m7 hg lmu bzero wax3
   ·obtain ⟨q7,q1,q9⟩:=jetCell
    rcases nu with q2|q2
    ·exact W.g19 _k15 3 hk re u2 uk q2 y1 u1 ie x3 m6 av bone ur q9 xmu cm lmu bzero wax2
    ·have q0:=q2
     rcases splitGap53 h.modT (by decide) (0) with y0|y0
     ·rcases h.vCases with q5|⟨q5,o6,t4,t3,t7,t8⟩
      ·exact W.g17 _k11 31 h.q.hK hk m7 q5 y1 x3 m6 y0 wax1 q9 wax0 ur cm bzero wax2
      ·have vr:=hv q5
       exact W.g17 _k12 0 u2 hk uv y1 u1 x3 ie m6 q5 y0 wax1 q9 wax0 rv cm bzero wax2
     ·exact W.g17 _k12 1 h.q.hK hk m7 y0 x3 y1 ie m6 bone un wax1 q9 wax0 rv cm wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q7|q7
   ·rcases nu with q2|q2
    ·exact W.g20 _k16 0 hk m7 u2 x5 q7 x3 u1 ie cm m6 av bone y hX xmu3 lmu3 y3 q2 bzero y1
    ·exact W.g20 _k16 1 cm hk x3 q2 m7 q7 u2 u1 ie rv bone y ur m6 xmu3 av y3 lmu3 bzero y1
   ·rcases nu with q2|q2
    ·exact W.g20 _k16 2 cm hk x3 q7 x5 q2 u2 u1 m7 ie xmu3 bone m6 lmu y av y3 xmu bzero y1
    ·exact W.g19 _k15 4 u2 hk x3 q7 ie u1 cm m6 uv bone y rv xmu3 lmu3 ur y3 q2 bzero y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.pay.floor;have m6:=h.pay.pos;have m7:=h.q.he.1;have m8:=h.q.he.2;have m9:=h.q.hv.1;have x0:=h.q.hv.2;have x1:=h.q.hc;have x2:=h.q.hL;have x3:=h.q.hi;have x5:=h.q.ha;have x6:=h.q.hX;have u1:=h.b0;have u2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y1|⟨y1,t5⟩|⟨y1,t5⟩|⟨y1,t5⟩
  ·have extraJ:=mainJ y1
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY y1
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one y1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k6 2 hw high.eq u1 x0 m9 u2 x5 wax0 hg)
   ·exact False.elim (W.f8 _k6 3 m9 x5 x0 wax0 u1 hw u2 high.eq hg)
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨q7,q1,q9⟩
    ·exact W.g18 _k13 11 hw m9 bone av ie u2 x1 u1 x5 hg high.eq m6 wax1 x6 wax2 q9 bzero wax0
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨q7,q1⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
     ·rcases step53 r (57) with q0|q0
      ·exact W.g18 _k13 12 ie high.eq m9 x5 u2 x1 u1 q0 hg m6 av q2 x2 x6 wax1 wax0 bzero q1
      ·rcases h.uCases with y0|⟨y0,y4,y8,y2,w0⟩
       ·rcases h.vCases with q5|⟨q5,o6,t4,t3,t7,t8⟩
        ·rcases step53 k (35) with q8|q8
         ·exact W.g17 _k12 2 m6 m9 u2 y0 q8 q0 y1 u1 ie cm q2 x2 x6 wax1 wax0 bzero q1
         ·exact W.g17 _k12 3 cm q0 x3 q2 m6 y1 q8 q5 wax0 y0 x2 x6 wax1 ie bzero q1
        ·exact W.g18 _k13 13 q5 u2 hg y0 x3 m6 x1 u1 o6 wax0 high.eq q2 x2 x6 wax1 ie bzero q1
       ·rcases step53 r (59) with q5|q5
        ·exact W.g18 _k13 14 m6 u2 q5 um ie x1 u1 wax0 y8 hg high.eq q2 x2 x6 wax1 m9 bzero q1
        ·exact W.g17 _k12 4 m7 q5 q2 cm uv y1 u1 wax0 u2 x3 m9 x2 x6 wax1 m6 bzero q1
     ·rcases step53 r (57) with q0|q0
      ·exact W.g18 _k13 15 q2 high.eq bone x5 u2 x1 u1 un hg m6 m9 ie x2 x6 wax1 wax0 q0 q1
      ·rcases h.vCases with y0|⟨y0,y4,y8,y2,w0,m0⟩
       ·exact W.g17 _k12 5 cm q0 x3 u2 m6 q2 y1 u1 un y0 wax0 bone x2 x6 wax1 ie q1
       ·exact False.elim (W.f2 _k1 0 q2 un w0)
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨q7,q1,q9,o9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
     ·exact W.g18 _k13 16 ie high.eq u1 u2 x5 x3 x1 av m6 o9 q2 m7 wax1 wax2 wax3 hg bzero wax0
     ·exact W.g18 _k13 17 u1 high.eq u2 m7 x3 x1 q2 m6 o9 bone un ie wax1 wax2 wax3 hg av wax0
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨q7,q1,q9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
     ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
      ·rcases step53 r (44) with y0|y0
       ·exact False.elim (W.f8 _k6 4 x0 m9 u2 y0 x5 high.eq u1 hg wax0)
       ·rcases h.uCases with q5|⟨q5,o6,t4,t3,t7⟩
        ·rcases h.vCases with q8|⟨q8,t0,w7,w1,w8,w9⟩
         ·exact W.g18 _k13 18 y0 high.eq m6 q5 la x1 u1 q8 q0 hg av q2 x2 wax1 wax2 q9 bzero wax0
         ·exact False.elim (W.f6 _k4 0 m8 high.eq t0 w1 hg q0 wax0)
        ·exact False.elim (W.f9 _k7 0 u2 high.eq m8 m9 t4 u1 hg x0 q0 wax0)
      ·rcases h.uCases with y0|⟨y0,y4,y8,y2,w0⟩
       ·exact W.g17 _k12 6 q0 y0 ie y1 u1 m6 m7 x3 u2 q2 x2 wax1 wax2 cm q9 bzero wax0
       ·rcases step53 r (46) with q5|q5
        ·exact False.elim (W.f9 _k7 1 u1 high.eq u2 y8 ie q5 q0 m9 hg wax0)
        ·rcases splitGap53 h.q.hp (by decide) (23) with q8|q8
         ·exact W.g17 _k12 7 m6 m9 u2 q5 y1 uv cm x3 u1 q2 x2 wax1 wax2 q8 q9 bzero wax0
         ·exact W.g17 _k12 8 q8 m9 uv cm y1 x3 m7 u2 u1 q2 x2 wax1 wax2 m6 q9 bzero wax0
     ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
      ·rcases step53 r (44) with y0|y0
       ·exact False.elim (W.f8 _k6 5 x0 m9 u2 x5 high.eq hg u1 y0 wax0)
       ·exact W.g18 _k13 19 la high.eq y0 bone av x1 u1 q2 hg m6 un x0 x2 wax1 wax2 q9 q0 wax0
      ·exact W.g17 _k12 9 q0 q2 y1 bone u1 m6 un x3 m7 ie x2 wax1 wax2 u2 q9 cm wax0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se y1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨q7,q1,q9,o9⟩|⟨q7,q1,q9⟩|⟨q7,q1,q9⟩|⟨q7,q1⟩|⟨q7,q1,q9,o9⟩|⟨q7,q1,q9⟩|⟨q7,q1,q9,_⟩|⟨q7,q1⟩
     ·exact False.elim (W.f3 _k2 25 q7 wax0)
     ·exact False.elim (W.f3 _k2 26 q7 wax0)
     ·exact False.elim (W.f3 _k2 9 q7 wax0)
     ·exact False.elim (W.f3 _k2 15 q7 wax0)
     ·exact False.elim (W.f3 _k2 20 q7 wax0)
     ·exact False.elim (W.f3 _k2 24 q7 wax0)
     ·exact False.elim (W.f3 _k2 27 q7 wax0)
     ·rcases h.mains60 high with ⟨q2,y5⟩|⟨q2,y5,t6,o7⟩|⟨q2,y5,t6,o7⟩|⟨q2,y5,t6,o7,w4⟩|⟨q2,y5,t6,o7,w4⟩
      ·exact W.g18 _k13 20 y5 av m7 high.w2 ie y1 lm cm high.eq bone x3 x2 x6 y7 q1 m5 wax0
      ·rcases splitGap53 h.q.hp (by decide) (21) with q0|q0
       ·rcases step53 r (42) with y0|y0
        ·exact False.elim (W.f7 _k5 0 lm x0 y5 y0 m9 hg high.eq x5)
        ·rcases h.vCases with q5|⟨q5,o6,t4,t3,t7,t8⟩
         ·rcases step53 p (478) with q8|q8
          ·exact False.elim (W.f9 _k7 2 o7 y5 x0 high.eq m9 y1 m8 q8 q0 wax0)
          ·rcases step53 k (69) with q6|q6
           ·exact W.g18 _k13 21 high.eq q0 q6 x0 y0 y1 cm t6 wax0 q2 ut x2 x6 y7 q1 bzero q8
           ·exact W.g18 _k13 22 o7 q0 x3 av m8 hg x1 q6 high.eq eq7 q2 un x2 x6 y7 q1 bzero
         ·exact False.elim (W.f7 _k5 1 x0 high.eq o6 q5 hg high.w2 q0 m8)
       ·rcases h.vCases with y0|⟨y0,y4,y8,y2,w0,m0⟩
        ·rcases h.highCash64 high with ⟨q5,o6⟩|q5|⟨q5,o6,t4,t3⟩|⟨q5,o6,t4,t3⟩
         ·exact False.elim (W.f1 _k0 0 q5 q2)
         ·exact W.g18 _k13 23 o7 m7 ie x3 y1 cm high.eq q0 q2 ut x2 x6 y7 q5 q1 bzero wax0
         ·exact W.g18 _k13 24 t3 y5 y0 x3 m7 y1 cm high.eq q2 ut x2 x6 y7 q0 q1 bzero wax0
         ·exact W.g18 _k13 25 t3 y0 y5 x3 high.eq y1 cm q2 ut x2 x6 y7 q0 q1 bzero wax0
        ·exact W.g18 _k13 26 o7 x3 ie y0 y1 cm high.eq q0 uv q2 x2 x6 y7 y4 q1 bzero wax0
      ·rcases h.vCases with q0|⟨q0,y9,o8,o5,m1,m2⟩
       ·rcases h.highCash64 high with ⟨y0,y4⟩|y0|⟨y0,y4,y8,y2⟩|⟨y0,y4,y8,y2⟩
        ·exact False.elim (W.f1 _k0 0 y0 q2)
        ·rcases step53 k (69) with q5|q5
         ·exact False.elim (W.f8 _k6 6 high.eq q0 lm y1 m8 y5 q5 wax0)
         ·exact W.g18 _k13 27 o7 q5 x3 q0 x1 high.eq eq7 q2 ut x2 x6 y7 q1 bzero cm
        ·exact W.g18 _k13 28 q0 cm high.eq y2 y5 y1 x3 y8 q2 ut x2 x6 y7 y4 q1 bzero wax0
        ·rcases step53 k (69) with q5|q5
         ·exact False.elim (W.f8 _k6 7 lm q0 y1 m8 y5 q5 high.eq wax0)
         ·exact W.g18 _k13 29 y2 high.eq cm x1 q5 q0 q2 ut x2 x6 y7 x3 q1 bzero eq7
       ·exact False.elim (W.f6 _k4 1 x3 t6 high.w2 m8 q0 y9)
      ·exact W.g18 _k13 30 o7 m9 cm high.eq y5 y1 m7 lm q2 ut x2 x6 y7 ie q1 bzero wax0
      ·exact W.g18 _k13 31 o7 m7 cm y5 high.eq y1 m9 lm q2 ut x2 x6 y7 ie q1 bzero wax0
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q7,q1⟩
     ·rcases h.mains60 high with ⟨q2,y5⟩|⟨q2,y5,t6,o7⟩|⟨q2,y5,t6,o7⟩|⟨q2,y5,t6,o7,w4⟩|⟨q2,y5,t6,o7,w4⟩
      ·exact W.g18 _k14 0 y5 av m7 high.w2 ie y1 cm high.eq lm bone x3 x2 x6 wax1 q1 m5 ge8
      ·exact W.g18 _k14 1 o7 high.eq m9 y5 m7 y1 cm x3 high.w2 q2 ut x2 x6 wax1 q1 bzero ge8
      ·exact W.g18 _k14 2 o7 ie cm high.w5 x3 y1 high.w2 m8 q2 ut x2 x6 wax1 high.eq q1 bzero ge8
      ·exact W.g18 _k14 3 o7 lm m7 high.eq y5 y1 m9 cm q2 ut x2 x6 wax1 ie q1 bzero ge8
      ·exact W.g18 _k14 4 o7 m9 cm y5 m7 y1 high.eq lm q2 ut x2 x6 wax1 ie q1 bzero ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb2 y1 with q7|⟨q7,q1⟩|q7
   ·exact W.g18 _k14 5 av high.eq m7 t5 x3 q7 u1 ie u2 m6 bone un x2 x6 y y3 bzero y1
   ·exact W.g18 _k14 6 u2 x3 av t5 high.eq m7 u1 m6 y1 ie bone un q1 x6 y y3 bzero q7
   ·exact W.g18 _k14 7 q7 m5 x3 lm t5 high.eq ie m7 y1 high.w2 av bone x2 x6 y y3 bzero
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb3 y1 with q7|⟨q7,q1,q9⟩|q7
   ·exact W.g18 _k14 8 av t5 m7 q7 x3 high.eq u1 ie u2 m6 bone un x2 x6 y y3 bzero y1
   ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·exact W.g18 _k14 9 m6 t5 x3 av x5 high.eq m7 u1 ie y1 q2 u2 q1 q9 y y3 bzero q7
    ·exact W.g18 _k14 10 q2 t5 x3 av m7 high.eq high.w2 u1 bone u2 un m6 q1 q9 y y3 m9 y1
   ·exact W.g18 _k14 11 q7 y1 x3 lm ie high.eq m5 m7 cm high.w2 av bone x2 x6 y y3 bzero
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   exact W.g18 _k14 12 av high.eq m7 high.w2 t5 lm u1 x3 u2 m6 bone un x2 x6 y y3 bzero cm

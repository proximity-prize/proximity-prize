import ProximityPrize.SubmissionBinaryLower.TEdge70
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
section _FQCerts
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
namespace _FNZfbdb0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def fy:=a (a (a (s (a (s (s (a (m 758 v0) (m 4986 v1)) (m 5744 v2)) (m 3410 v3)) (m 5183 v4)) (m 7000 v5)) (m 2274 v6)) (m 1705 v7)) (m 379 v8)
def fz:=a (a (a (s (a (s (s (a (m 10 v0) (m 66 v1)) (m 76 v2)) (m 45 v3)) (m 91 v4)) (m 100 v5)) (m 30 v6)) (m 31 v7)) (m 5 v8)
def fA:=a (a (a (s (a (s (s (a (m 6 v0) (m 35 v1)) (m 40 v2)) (m 24 v3)) (m 52 v4)) (m 80 v5)) (m 16 v6)) (m 12 v7)) (m 3 v8)
def fB:=a (a (a (a (a (a (m 758 v0) (m 4986 v1)) (m (-5744) v2)) (m (-3410) v3)) (m 5183 v4)) (m (-7000) v5)) (m 2274 v6)
def fC:=a (a (a (a (a (a (m 10 v0) (m 66 v1)) (m (-76) v2)) (m (-45) v3)) (m 91 v4)) (m (-100) v5)) (m 30 v6)
def fD:=a (a (a (a (a (a (m 0 v0) (m 62 v1)) (m (-62) v2)) (m (-37) v3)) (m 57 v4)) (m (-76) v5)) (m 25 v6)
def fE:=a (a (a (a (a (a (m 0 v0) (m 25 v1)) (m (-25) v2)) (m (-15) v3)) (m 23 v4)) (m (-30) v5)) (m 10 v6)
def fF:=a (a (a (a (a (a (m 6 v0) (m 35 v1)) (m (-40) v2)) (m (-24) v3)) (m 52 v4)) (m (-80) v5)) (m 16 v6)
def fG:=a (s (a (s (s (m 25 v1) (m 25 v2)) (m 15 v3)) (m 23 v4)) (m 30 v5)) (m 10 v6)
def fH:=a (s (a (s (s (m 25 v0) (m 25 v1)) (m 15 v2)) (m 23 v3)) (m 30 v4)) (m 10 v5)
def fJ:=a (s v0 v1) v10
def dJ:=L z0 fy
def eg:=T (a (a (a fB (m 0 z0)) (m 1705 v7)) (m 379 v8)) z0
def bm:=L z0 (s (k (-1)) fy)
def b:=L z0 v8
def O:=L z0 (a v6 v9)
def w:=L z0 (n v3)
def bS:=L z0 v10
def j:=L z0 (s (s z1 v4) v5)
def bT:=L z0 (s (s (s v1 v10) v0) v9)
def J:=L z0 (s v9 (k 256))
def e:=L z0 (s z1 v2)
def bB:=L z0 (a v0 v4)
def o:=L z0 (a (s (s (m 2 v0) v10) (m 4 v5)) (m 3 v4))
def c:=L z0 v7
def d:=L z0 v4
def dr:=L z0 (a v0 v10)
def bP:=L z0 (s (a v1 v4) v9)
def f:=L z0 v6
def d6:=L z0 (s (a (s v0 v1) v9) v10)
def bG:=L z0 (s v10 (k 256))
def b0:=L z0 v1
def e1:=L z0 (s (s (s v0 v1) v2) v3)
def e4:=L z0 (s (a (s v2 v0) v1) v3)
def dx:=L z0 (s v3 (k 256))
def fe:=T (a (a (a fB (m 0 v2)) (m 1705 v7)) (m 379 v8)) z0
def b5:=L z0 (s v3 (m 4 v9))
def dy:=L z0 (s v1 v3)
def e5:=L z0 (s (m 4 v0) v1)
def e6:=L z0 (s v1 (m 8 v0))
def ff:=L z0 (s v0 (k 256))
def b8:=L z0 (s v2 v5)
def dz:=L z0 (s v7 v3)
def d9:=L z0 (a (s v0 v1) v9)
def ba:=L z0 (a (a (s v6 v3) v1) v4)
def dA:=L z0 (s v3 (m 8 v10))
def bZ:=L z0 (a (s (s (m 2 v0) v9) (m 4 v5)) (m 3 v4))
def bQ:=L z0 (s (s v1 v10) v0)
def da:=L z0 (a (a (s (s (m 3 v9) v11) (m 2 v3)) v10) v1)
def bb:=L z0 v11
def bd:=L z0 fJ
def db:=L z0 (a (a (s (m 6 v9) (m 2 v3)) v1) v4)
def bl:=L z0 (a (s v7 v3) (m 4 v9))
def bA:=L z0 (s v3 (m 8 v9))
def bg:=L z0 (a (s (s v10 (m 2 v3)) v11) v1)
def bv:=L z0 (s (s (a (m 2 v1) v4) (m 4 v5)) v10)
def bR:=L z0 (s (a (a (s (a (m 4 v3) (m 4 v1)) (m 2 v2)) (m 5 v4)) (k 2)) (m 5 v10))
def d0:=L z1 v0
def fg:=L (s (m 6 v1) (m 10 v2)) (a (m 5 v3) (m 3 v0))
def fh:=L (s (m 2 v1) v3) (a (m 2 v4) (m 3 v0))
def fj:=L z0 (s (k (-1)) (a (a (a (s (a (s (s (a (m 758 v4) (m 4986 v3)) (m 5744 v5)) (m 3410 v1)) (m 5183 v0)) (m 7000 v6)) (m 2274 v7)) (m 1705 v8)) (m 379 v9)))
def A:=L z0 v9
def e7:=L z0 (a v7 v2)
def e8:=L z0 (s v1 (m 4 v2))
def dB:=L z0 (n v6)
def e9:=L z0 (s v2 (k 256))
def fk:=L z0 (s z1 v5)
def fl:=L v0 z0
def fm:=L (s (m 6 v1) (m 10 v2)) (a (m 5 v3) (m 3 v4))
def fp:=L (s (m 2 v1) v3) (a (m 2 v5) (m 3 v4))
def fq:=L z0 (s (k (-1)) (a (a (a (s (a (s (s (a (m 758 v5) (m 4986 v3)) (m 5744 v0)) (m 3410 v1)) (m 5183 v4)) (m 7000 v6)) (m 2274 v7)) (m 1705 v8)) (m 379 v9)))
def fr:=L (a (s (m 6 v0) (m 10 v1)) z1) (m 5 v2)
def fs:=L (a (s (m 2 v0) v2) z1) (m 2 v3)
def ft:=L z0 (s (k (-1)) (a (a (a (s (a (s (s (a (m 758 v3) (m 4986 v2)) (m 5744 v4)) (m 3410 v0)) (m 5183 v5)) (m 7000 v6)) (m 2274 v7)) (m 1705 v8)) (m 379 v9)))
def bn:=L z0 v5
def fu:=L z0 (a v7 v1)
def fv:=L z0 (s v0 (m 4 v1))
def ea:=L z0 (s v1 (k 256))
def fw:=L z0 (s z1 v4)
def dc:=L z0 (s (a (s (m 5 v9) v0) v1) v10)
def eb:=L z0 (s v11 z1)
def dC:=L z0 (s fJ (m 9 v9))
def ec:=L z0 (a (a (a (a (s (a (s (s (m 62 v1) (m 62 v2)) (m 37 v3)) (m 57 v4)) (m 76 v5)) (m 25 v6)) (m 19 v7)) (m 4 v8)) (m 2 v9))
def fx:=T (a (a (a (a fD (m 0 z0)) (m 19 v7)) (m 4 v8)) (m 2 v9)) z0
def ed:=T v0 z0
def ee:=L z0 (s (a (m 2 v0) v2) v1)
def b3:=L z0 (s (k (-1)) (a (a (a (a (s (a (s (s (m 62 v0) (m 62 v1)) (m 37 v2)) (m 57 v3)) (m 76 v4)) (m 25 v5)) (m 19 v6)) (m 4 v7)) (m 2 v8)))
def bw:=L z0 (a v5 v9)
def b1:=L z0 (n v2)
def h:=L z0 (s (s z1 v3) v4)
def dD:=L z0 (s (s (s v0 v10) v11) v9)
def b6:=L z0 (s v9 (k 128))
def g:=L z0 (s z1 v1)
def dE:=L z0 (a v11 v3)
def dF:=L z0 (a (s (s (m 2 v11) v10) (m 4 v4)) (m 3 v3))
def i:=L (s (s (s (m 8 v9) (m 4 v10)) (k 34)) (m 31 v3)) v8
def V:=L z0 v3
def bx:=L z0 (s (a v0 v3) v10)
def bU:=L z0 (s (a (s v9 v0) v10) v11)
def B:=L z0 (s v11 (k 128))
def b2:=L z0 v0
def d1:=L z0 (s v3 (k 128))
def b7:=L z0 (a v5 v11)
def dG:=L z0 (s (a (s v9 v0) v10) (m 3 v11))
def dH:=L z0 (s v7 (m 4 v11))
def bV:=L z0 (s (s v0 v1) (m 2 v9))
def bW:=L z0 (n v4)
def bX:=T v0 z1
def d2:=L z0 (s v1 (k 2))
def bp:=L z1 v9
def ef:=L z0 (a (s v0 v1) v2)
def dK:=L z0 (s (s (s v1 v2) v0) v3)
def dL:=L z0 (s (s v1 v2) v0)
def dd:=L z0 (s (a (s v0 v1) v2) v3)
def de:=L z0 (a v9 v10)
def df:=L z0 (s (s (s v0 v10) v9) v11)
def x:=L z0 (a (s (s (m 2 v9) v10) (m 4 v4)) (m 3 v3))
def eh:=T (a (a (a (a fD (m 0 v2)) (m 19 v7)) (m 4 v8)) (m 2 v9)) z0
def bh:=L z0 (s v2 (m 4 v11))
def d3:=L z0 (s v1 v4)
def dg:=L z0 (s v0 v2)
def bq:=L z0 (a (s v6 v2) (m 4 v11))
def dh:=L z0 (s v2 (m 12 v11))
def bc:=L z0 (a (a (s v5 v2) v0) v3)
def ej:=L z0 (s v0 (k 128))
def bH:=L z0 (s v6 v2)
def bJ:=L z0 (s v2 (m 8 v11))
def ek:=L z0 (s (s v0 v1) (m 2 v11))
def el:=L z0 (a (s v6 v2) (m 4 v12))
def em:=L z0 (s (m 4 v12) v2)
def en:=L z0 (s v5 (m 6 v12))
def ep:=L z0 (s v12 (k 128))
def dj:=L z0 (s v5 (m 6 v11))
def dk:=L z0 (s (s v0 v10) v9)
def dl:=L z0 (a (a (s (s (m 3 v11) v12) (m 2 v2)) v10) v0)
def b9:=L z0 v12
def dm:=L z0 (a (a (s (m 6 v11) (m 2 v2)) v0) v3)
def br:=L z0 (a (s (s v10 (m 2 v2)) v12) v0)
def bs:=L z0 (s (s (a (m 2 v0) v3) (m 4 v4)) v10)
def bt:=L z0 (s (a (a (s (a (m 4 v2) (m 4 v0)) (m 2 v1)) (m 5 v3)) (k 2)) (m 5 v10))
def bY:=L z0 (s v2 (m 4 v9))
def bK:=L z0 (s (a (s (m 5 v9) v10) v0) v11)
def bL:=L z0 (a (s (s v11 (m 2 v2)) v12) v0)
def bM:=L z0 (a (s (s (m 2 v10) v11) (m 4 v4)) (m 3 v3))
def dM:=L z0 (s v12 z1)
def dn:=L z0 (s (a (s v9 v0) v10) (m 9 v11))
def dN:=L z0 fz
def er:=T (a (a (a fC (m 0 z0)) (m 31 v7)) (m 5 v8)) z0
def r:=L z0 (s (k (-1)) fz)
def dP:=L z0 (s v10 (k 128))
def bN:=L z0 (s (a v1 v4) v10)
def b4:=L z0 (n v5)
def dp:=L z0 (s fJ (m 3 v9))
def bz:=L z0 (a v6 v10)
def y:=L z0 (s (s v1 v2) (m 2 v9))
def dQ:=L z0 (s (a v1 v4) v11)
def dR:=L z0 (n v1)
def dq:=L z0 (s (a (s v0 v1) v11) (m 3 v10))
def dS:=L z0 (s v10 (k 2))
def d4:=L z0 (n v11)
def es:=T v0 (k 385)
def et:=L z0 (s (a (s v0 v1) v2) (m 3 v3))
def eu:=L (k 385) v0
def dT:=L z0 (s (k 128) v10)
def ds:=L z0 (s v8 (m 4 v9))
def dt:=L z0 (s fJ v9)
def d5:=L z0 (s v8 (m 4 v10))
def du:=L z0 (s (a (s v0 v1) v11) v10)
def ev:=T v0 (k 129)
def ew:=L (k 129) v0
def ex:=L z0 (n v10)
def ey:=T (a (a (a fC (m 0 v2)) (m 31 v7)) (m 5 v8)) z0
def bC:=L z0 (s (m 4 v10) v3)
def bj:=L z0 (a (s v7 v3) (m 4 v10))
def bD:=L z0 (a (s v0 v1) v11)
def bE:=L z0 (s v6 (m 6 v10))
def bF:=L z0 (a (s (s (m 2 v0) v11) (m 4 v5)) (m 3 v4))
def ez:=L z0 (a (a (a (a fG (m 21 z0)) (m 8 v7)) (m 2 v8)) (m 1 v9))
def eA:=T (a (a (a (a fE (m 21 z0)) (m 8 v7)) (m 2 v8)) (m 1 v9)) z0
def bk:=L z0 (s (k (-1)) (a (a (a (a fH (m 21 z0)) (m 8 v6)) (m 2 v7)) (m 1 v8)))
def eB:=L z0 (a (a (a (a fG (m 21 v2)) (m 8 v7)) (m 2 v8)) (m 1 v9))
def eC:=T (a (a (a (a fE (m 21 v2)) (m 8 v7)) (m 2 v8)) (m 1 v9)) z0
def N:=L z0 (s (k (-1)) (a (a (a (a fH (m 21 v1)) (m 8 v6)) (m 2 v7)) (m 1 v8)))
def dU:=L z0 (a (s v6 v2) (m 4 v10))
def eD:=L z0 (s (m 4 v10) v2)
def eE:=L z0 (s v5 (m 6 v10))
def dV:=L z0 (a (s v6 v2) (m 4 v9))
def eF:=L z0 (s (m 4 v9) v2)
def eG:=L z0 (s v0 (k 2))
def eH:=L z0 (s v5 (m 6 v9))
def eJ:=T v0 (k 359)
def eK:=L (k 359) v0
def eL:=L z0 (s (k 128) v9)
def bf:=L z0 (s v11 (k 256))
def eM:=T v1 z1
def eN:=T v0 (k 358)
def eP:=L z0 (s (a (m 2 v0) v3) v2)
def eQ:=L z0 (s v4 (m 4 v5))
def eR:=L z0 (s (a (s (m 5 v5) v6) v2) v7)
def eS:=L z0 (s (s z1 v8) v1)
def eT:=L z0 (a (s (s v7 (m 2 v4)) v9) v2)
def eU:=L z0 (s v5 (k 256))
def eV:=L z0 (s z1 v3)
def eW:=L z0 (a (s (s (m 2 v6) v7) (m 4 v1)) (m 3 v8))
def eX:=L z1 v1
def eY:=L (k 358) v9
def eZ:=L z0 (a v5 v10)
def f0:=L z0 (s (a (s (m 5 v10) v11) v0) v12)
def f1:=L z0 (a (s (s v12 (m 2 v2)) v13) v0)
def f2:=L z0 (s (k 256) v10)
def f3:=L z0 (a (s (s (m 2 v11) v12) (m 4 v4)) (m 3 v3))
def f4:=L z0 v13
def dW:=L z0 fA
def f5:=T (a (a (a fF (m 0 z0)) (m 12 v7)) (m 3 v8)) z0
def l:=L z0 (s (k (-1)) fA)
def dX:=L z0 (s (s (s v1 v9) v0) v10)
def f6:=L z0 (a v0 v9)
def dY:=T v10 z1
def dZ:=T v9 z1
def d7:=L z1 v10
def e0:=L z0 (s (s v1 v2) (m 2 v10))
def f7:=T (a (a (a fF (m 0 v2)) (m 12 v7)) (m 3 v8)) z0
def d8:=L z0 (s v3 (m 12 v10))
def bu:=L z0 (s v6 v3)
def e2:=T v0 (k 3)
def e3:=L (k 3) v0
def f8:=T v2 z1
def f9:=L z0 (s v3 (m 12 v9))
def fa:=L z1 v2
def dv:=L z0 (a (s v7 v3) (m 4 v11))
def dw:=L z0 (s v3 (m 12 v11))
def fb:=L z0 (s v0 (m 8 v1))
def fc:=L z0 (s (m 4 v1) v0)
def fd:=L z0 (s v6 (m 6 v9))
def W:Int:=118
def be:Int:=1475
def fK:List Int:=[822,254,568,1644,8220,6576,7946,7984,5149,567,29044,2154,1016,7984]
def fL:List Int:=[822,254,568,1644,1370,8220,7984,5149,567,5480,2154,1016,7984,6576]
def fM:List Int:=[320,290,30,640,3200,2560,2320,9236,4126,91,1503,7440,1726,4126]
def fN:List Int:=[59,22,37,W,767,710,354,590,531,be,236,265,531,472]
def fP:List Int:=[59,46,13,W,472,1034,413,177,1062,236,1062,184]
def fQ:List Int:=[59,43,16,W,472,1082,590,177,1416,236,885,172]
def fR:List Int:=[59,43,16,W,472,177,1082,590,236,236,885,172]
def fS:List Int:=[59,53,6,W,590,885,be,922,be,885,be,212,472]
def fT:List Int:=[59,28,31,W,be,1322,590,885,590,236,112,472]
def fU:List Int:=[59,53,6,W,590,590,922,be,1770,236,212,472]
def fV:List Int:=[5,5,10,50,75,153,38,125,75,125,69,28,40]
def fW:List Int:=[1,1,10,2,10,15,12,30,8,14,25,21,8]
def fX:List Int:=[1,1,10,2,15,12,30,10,8,8,25,21,8]
def fY:List Int:=[1,1,10,10,15,12,30,2,8,6,25,21,8]
def fZ:List Int:=[1,1]
@[reducible] def c0:List FQ.C:=[p [ed,b2] fZ]
@[reducible] def c1:List FQ.C:=[p [e5,e6,ff] [1,1,4],p [e5,e6,ej] [1,1,4],p [fb,fc,ea] [1,1,4]]
@[reducible] def c2:List FQ.C:=[p [ed,ee,e,b0] [2,1,1,1],p [bX,ee,d2,e] [2,1,1,1]]
@[reducible] def c3:List FQ.C:=[p [e1,e4,dx] [1,1,2],p [e1,e4,d1] [1,1,2],p [ef,dK,d1] [1,1,1],p [dL,dd,d1] [1,1,1],p [es,d2,b1,et,d1] [1,1,1,1,3],p [ev,d2,b1,dd,d1] [1,1,1,1,1],p [ef,dK,dx] [1,1,1],p [dL,dd,dx] [1,1,1]]
@[reducible] def c4:List FQ.C:=[p [bm,d,b,O,b5,j,dy,J,e,bB,c] [1,11425,379,2274,1576,7000,4986,4030,5744,758,1705],p [d0,fg,fh,fj,A,e7,e8,dB,e9,fk,b] [6409,4607,1895,5,1895,11370,14382,35000,88,28720,8525],p [fl,fm,fp,fq,d,A,e7,e8,dB,e9,b] [28720,4607,1895,5,6409,1895,11370,14382,35000,88,8525],p [fr,fs,ft,bn,A,fu,fv,dB,ea,fw,b] [4607,1895,5,25915,1895,11370,14382,35000,88,28720,8525],p [b3,A,b,V,c,bV,b1,bW,bn,f] [1,124,2,57,4,62,37,76,25,19],p [b3,bp,b,V,c,bV,b1,h,bn,f] [1,124,2,133,4,62,37,76,25,19],p [r,A,d0,d,b,y,w,b4,f,e,c] [1,132,10,91,5,66,45,100,30,10,31],p [r,d,b,O,b5,j,dy,b6,e,bB,c] [1,181,5,30,21,100,66,54,76,10,31],p [bk,A,b,V,c,bV,b1,bW,bn,f] [1,50,1,23,2,25,15,30,10,8],p [bk,bp,b,V,c,bV,b1,h,bn,f] [1,50,1,53,2,25,15,30,10,8],p [N,b,V,c,dV,eF,h,eG,eH,g] [1,1,53,2,8,7,30,25,10,4],p [eN,b0,eP,eQ,eR,eS,eT,eU,eV,eW,A] [10,7,5,6,2,3,3,14,5,1,3],p [l,d,b,O,b5,j,dy,J,e,bB,c] [1,126,3,16,11,80,35,28,40,6,12]]
@[reducible] def c5:List FQ.C:=[p [bm,b,O,w,bS,j,bT,J,e,bB,o,c] [5,1895,11370,17050,31369,9244,24930,13560,28720,15842,6439,8525],p [bm,d,b,O,w,dr,j,bT,J,e,o,c] [3,31243,1137,6822,10230,15716,17968,14958,8136,17232,758,5115],p [bm,d,b,w,bP,j,f,d6,bG,e,b0,c] [1,11425,379,3410,758,7000,2274,758,758,5744,4986,1705],p [bm,d,b,b8,dz,d9,ba,dA,bG,e,b0,bZ] [3,6453,1137,17968,5115,758,6822,1707,13656,35200,8894,758],p [bm,b,b5,b8,j,bd,ba,db,J,e,o,c] [3,1137,14380,15527,2441,758,6822,8894,4156,32759,758,5115],p [r,b,O,w,bS,j,bT,b6,e,bB,o,c] [1,5,30,45,89,8,66,36,76,30,23,31],p [r,d,b,O,w,dr,j,bT,b6,e,o,c] [3,503,15,90,135,208,260,198,108,228,10,93],p [r,d,b,w,bP,j,f,d6,dP,e,b0,c] [1,181,5,45,10,100,30,10,10,76,66,31],p [r,d,b,O,w,bN,b4,d2,dp,e,c] [1,81,5,30,45,10,100,66,10,76,31],p [r,d,b,O,w,bN,b4,dS,dp,e,c] [1,15,5,30,45,76,100,66,10,76,31],p [r,A,eu,d,b,bz,y,w,b4,dT,e,c] [1,132,10,91,5,30,66,45,100,30,10,31],p [r,d,O,w,bN,b4,d2,ds,dt,e,c] [1,81,30,45,10,100,66,5,10,76,31],p [r,d,O,w,bN,b4,dS,ds,dt,e,c] [1,15,30,45,76,100,66,5,10,76,31],p [r,A,ew,d,bz,y,w,b4,d5,dT,e,c] [1,132,10,91,30,66,45,100,5,10,10,31],p [r,A,bX,d,b,y,w,bd,f,b0,o,c] [1,152,65,16,5,76,45,25,30,15,25,31],p [r,bp,d,b,y,w,ex,j,bd,f,c] [1,152,191,5,76,45,10,100,10,30,31],p [r,d,b,b8,bl,bd,ba,bA,b6,e,b0,o] [3,153,15,260,93,10,90,48,12,488,W,10],p [r,bX,b,bA,bl,j,bd,ba,b6,e,b0,o] [1,59,5,16,31,8,23,30,4,76,59,23],p [r,d,b,bA,bl,bd,ba,b4,b6,e,b0,o] [3,153,15,48,93,10,90,260,12,228,W,10],p [r,A,d0,d,b,y,bC,bj,b4,bE,e] [1,132,10,91,5,66,14,31,100,30,10],p [r,d,b,b5,b8,bd,ba,db,b6,e,o,c] [3,35,15,191,260,10,90,W,56,488,10,93],p [N,A,b,V,c,bV,dU,eD,bW,eE,b2] [1,8,1,23,2,4,8,7,30,10,21],p [l,b,O,w,bS,j,bT,J,e,bB,o,c] [5,15,80,120,266,36,175,95,200,23,91,60],p [l,d,b,O,w,dr,j,bT,J,e,o,c] [1,W,3,16,24,37,72,35,19,40,2,12],p [l,d,b,w,bP,j,f,d6,bG,e,b0,c] [1,126,3,24,6,80,16,6,6,40,35,12],p [l,d,b,O,w,bN,j,dp,J,e,b0,c] [1,126,3,16,24,6,80,6,2,40,35,12],p [l,d,O,w,bN,j,ds,dt,J,e,b0,c] [1,126,16,24,6,80,3,6,2,40,35,12],p [l,f,b,w,A,j,dX,bG,e,bB,bZ,c] [5,80,15,120,266,36,175,175,200,23,91,60],p [l,f,d,b,w,f6,j,dX,bG,e,bZ,c] [1,16,W,3,24,37,72,35,35,40,2,12],p [l,f,d,b,w,bP,j,d6,bG,e,b0,c] [1,16,126,3,24,6,80,6,6,40,35,12],p [l,f,A,dY,d,b,y,w,b4,bd,o,c] [2,32,160,9,101,6,80,48,156,10,1,24],p [l,f,dZ,d7,d,b,e0,w,j,d9,bZ,c] [2,32,9,160,257,6,80,48,156,10,1,24],p [l,f,A,d7,b,y,w,j,bQ,e,o,c] [7,112,46,354,21,23,168,32,222,257,132,84],p [l,A,d0,d,b,y,bj,d8,bu,b4,e] [1,70,6,52,3,35,12,4,16,80,5],p [l,bp,e3,d,b,y,bj,d8,j,bu,e] [1,70,6,132,3,35,12,4,80,16,5],p [l,d,b,dz,j,d9,ba,dA,bG,e,b0,bZ] [1,102,3,12,72,2,16,4,32,40,21,2],p [l,f8,d,b,b8,bl,f9,bd,ba,b0,o] [1,112,30,3,72,12,4,2,16,21,2],p [l,d,b,b8,bA,dz,bd,ba,J,e,b0,o] [1,30,3,72,4,12,2,16,32,112,21,2],p [l,A,d0,d,b,y,bC,bj,b4,bE,e] [1,70,6,52,3,35,12,12,80,16,5],p [l,bp,e3,d,b,y,bC,bj,j,bE,e] [1,70,6,132,3,35,12,12,80,16,5],p [l,d,b,b5,b8,bd,bu,db,J,e,o,c] [1,9,3,66,72,2,16,37,42,112,2,12],p [l,d,b,b8,bl,bd,ba,bP,bA,J,e,o] [1,9,3,72,12,2,16,21,4,5,112,2],p [l,d,b,b8,bl,bd,ba,bP,fd,J,e,o] [1,9,3,72,12,2,12,25,4,1,112,2],p [l,d,b,b5,j,bd,ba,db,J,e,o,c] [1,81,3,34,72,2,16,21,10,40,2,12]]
@[reducible] def c6:List FQ.C:=[p [bm,d,b,b5,j,bQ,ba,da,J,e,o,bb,c] [5,19949,1895,12108,18088,4666,11370,8894,21750,28720,4228,8894,8525],p [bm,d,b,O,bl,bA,bg,bv,bR,J,e,o,bb] [9,21605,3411,20466,15345,19119,18220,12339,494,71106,50708,3411,18220],p [bm,d,b,b5,f,bg,bv,bR,J,e,o,bb,c] [9,21605,3411,3774,20466,18220,12339,494,15096,50708,3411,18220,15345],p [bm,d,b,O,b5,dc,j,bg,eb,J,e,o,c] [5,15401,1895,11370,14382,9214,8992,15716,15716,88,28720,6502,8525],p [bm,d,b,O,bl,dC,bg,bv,bR,J,e,bb,c] [9,24637,3411,20466,5322,6822,15188,15750,1252,19644,49192,15188,10023],p [b3,b,c,bw,b1,bS,h,dD,b6,g,dE,dF,f] [5,10,20,125,185,381,96,310,185,310,168,71,95],p [b3,i,V,c,b1,bx,h,bn,bU,B,g,b2,f] [1,2,47,4,37,24,76,25,16,16,62,54,19],p [b3,i,V,c,b7,b1,bx,h,dG,B,g,b2,f] [1,2,47,4,25,37,24,76,16,23,62,54,19],p [b3,i,V,b7,b1,bx,h,dH,bU,B,g,b2,f] [1,2,47,25,37,24,76,4,16,7,62,54,19],p [b3,i,V,c,b7,b1,de,h,df,B,g,x,f] [1,2,15,4,25,37,62,44,62,37,62,8,19],p [b3,i,c,b7,bh,d3,h,dg,B,g,x,f] [1,2,4,25,25,15,29,62,75,77,8,19],p [b3,i,b,c,bq,dh,h,bc,B,g,b2,x] [59,108,10,236,1121,413,2756,be,472,3658,2183,432],p [b3,i,b,c,bH,h,bc,bJ,B,g,b2,x] [59,108,10,236,1121,2756,be,413,3304,3658,2183,432],p [b3,i,b,c,bH,h,bc,dj,B,g,b2,x] [59,115,3,236,1121,2644,1062,413,2478,3658,2596,460],p [b3,i,b,c,bh,h,bc,dm,B,g,x,f] [59,71,47,236,3658,3348,be,2183,1534,3658,284,1121],p [r,A,d,b,bz,y,w,dQ,b4,dR,dq,c] [1,152,81,5,30,76,45,10,100,10,10,31],p [r,A,d,b,bz,y,w,b4,d4,dq,c] [1,152,91,5,30,76,45,100,10,10,31],p [r,bp,d,b,bz,y,w,d4,j,dq,c] [1,152,191,5,30,76,45,10,100,10,31],p [r,A,d,bz,y,w,dQ,b4,dR,d5,du,c] [1,152,81,30,76,45,10,100,10,5,10,31],p [r,A,d,bz,y,w,b4,d4,d5,du,c] [1,152,91,30,76,45,100,10,5,10,31],p [r,bp,d,bz,y,w,d4,j,d5,du,c] [1,152,191,30,76,45,10,100,5,10,31],p [r,A,bX,d,b,y,bC,bj,bD,bE,b0,bF] [1,152,65,16,5,76,14,31,25,30,15,25],p [r,bp,d,b,y,dA,bj,j,bD,ba,dP,e,bF] [3,236,413,15,W,48,93,260,10,90,12,110,10],p [r,bp,d,b,y,bC,bj,j,bD,bE,e,bF] [3,416,503,15,208,42,93,260,10,90,20,10],p [r,d,b,b5,b8,bQ,ba,da,b6,e,o,bb,c] [5,137,25,161,276,62,150,W,290,656,56,W,155],p [r,d,b,O,bl,bA,bg,bv,bR,b6,e,o,bb] [9,499,45,270,279,330,230,180,1,1254,682,45,230],p [r,d,b,b5,f,bg,bv,bR,b6,e,o,bb,c] [9,499,45,51,270,230,180,1,204,682,45,230,279],p [r,d,b,O,b5,dc,bg,b4,b6,e,o,bb,c] [5,197,25,150,191,122,208,156,4,380,86,208,155],p [r,d,b,O,b5,dc,j,bg,eb,b6,e,o,c] [5,353,25,150,191,122,156,208,208,4,380,86,155],p [r,d,b,O,bl,dC,bg,bv,bR,b6,e,bb,c] [9,539,45,270,69,90,190,225,11,264,662,190,210],p [bk,b,c,bw,b1,bS,h,dD,b6,g,dE,dF,f] fV,p [bk,i,V,c,b1,bx,h,bn,bU,B,g,b2,f] fX,p [bk,i,V,c,b7,b1,bx,h,dG,B,g,b2,f] fW,p [bk,i,V,b7,b1,bx,h,dH,bU,B,g,b2,f] fY,p [bk,i,b,c,b7,b1,de,h,df,B,g,x,f] fS,p [N,i,b,c,b7,bh,h,dg,B,g,x,f] fU,p [N,i,b,c,bq,dh,h,bc,B,g,b2,x] fR,p [N,i,b,c,bH,h,bc,bJ,B,g,b2,x] fQ,p [N,i,b,c,bH,h,bc,dj,B,g,b2,x] fP,p [N,i,b,c,bh,h,bc,dm,B,g,x,f] fT,p [bk,b,c,bw,b1,bS,h,dD,J,g,dE,dF,f] fV,p [bk,i,V,c,b1,bx,h,bn,bU,bf,g,b2,f] fX,p [bk,i,V,c,b7,b1,bx,h,dG,bf,g,b2,f] fW,p [bk,i,V,b7,b1,bx,h,dH,bU,bf,g,b2,f] fY,p [bk,i,b,c,b7,b1,de,h,df,bf,g,x,f] fS,p [N,i,b,c,b7,bh,h,dg,bf,g,x,f] fU,p [N,i,b,c,bq,dh,h,bc,bf,g,b2,x] fR,p [N,i,b,c,bH,h,bc,bJ,bf,g,b2,x] fQ]
@[reducible] def c7:List FQ.C:=[p [N,i,b,c,bH,h,bc,dj,bf,g,b2,x] fP,p [N,i,b,c,bh,h,bc,dm,bf,g,x,f] fT,p [l,A,bX,b,y,b8,bj,d8,bD,bu,b0,bF] [3,304,138,9,152,32,36,12,52,48,5,52],p [l,bp,e2,d,b,y,b8,bj,d8,bD,bu,bF] [1,104,45,1,3,52,12,12,4,17,16,17],p [l,A,fa,dY,d,b,y,dv,dw,bd,bu,b4] [1,82,1,6,52,3,41,12,4,6,16,80],p [l,dZ,d7,d,b,e0,b8,dv,dw,j,d9,bu] [1,6,82,131,3,41,1,12,4,79,6,16],p [l,A,d7,b,y,dv,dw,j,bQ,bu,e,o] [7,46,354,21,23,84,28,32,222,112,257,132],p [l,A,bX,b,y,b8,bC,bj,bD,bE,b0,bF] [3,304,138,9,152,32,36,36,52,48,5,52],p [l,bp,e2,d,b,y,b8,bC,bj,bD,bE,bF] [1,104,45,1,3,52,12,12,12,17,16,17],p [l,d,b,b5,b8,bQ,bu,da,J,e,o,bb,c] [5,119,15,182,212,64,80,111,395,412,47,111,60],p [l,d,b,b5,b8,bQ,ba,da,J,e,o,bb,c] [5,87,15,86,276,32,80,63,155,476,31,63,60],p [l,d,b,O,bl,bA,j,bg,bv,J,e,o,bb] [3,173,9,48,36,46,76,41,32,176,120,9,41],p [l,d,b,b5,f,j,bg,bv,J,e,o,bb,c] [3,173,9,10,48,76,41,32,40,120,9,41,36],p [l,d,b,O,b5,dc,j,bg,J,e,o,bb,c] [5,331,15,80,102,64,212,111,8,200,47,111,60],p [l,d,b,O,bl,dC,j,bg,bv,J,e,bb,c] [3,161,9,48,14,18,52,29,47,58,120,29,22]]
@[reducible] def c8:List FQ.C:=[p [b3,i,bb,c,ek,d3,el,em,h,en,ep,g,x] [1,2,124,4,62,15,19,18,29,25,2,15,8],p [b3,i,b,c,bh,h,dk,bc,dl,B,g,x,b9,f] [295,281,309,1180,9558,9192,4366,7375,6549,18585,18290,3307,6549,5605],p [b3,i,b,c,b7,bq,bJ,br,bs,bt,B,g,x,b9] [411,317,505,1644,10275,7809,9590,9796,6541,651,35209,24180,1268,9796],p [b3,i,b,c,bh,bn,br,bs,bt,B,g,x,b9,f] [411,317,505,1644,1781,10275,9796,6541,651,7124,24180,1268,9796,7809],p [b3,b,V,c,bw,bY,bK,bL,bW,b6,g,bM,b9,f] [5,10,99,20,125,187,124,186,132,3,310,62,186,95],p [b3,b,V,c,bw,bY,d3,bK,bL,dM,b6,g,bM,f] [5,10,99,20,125,187,132,124,186,186,3,442,62,95],p [b3,i,c,b7,bq,dn,h,br,bs,bt,B,g,b9,f] [10,20,40,250,170,160,588,298,43,99,510,422,298,20],p [N,i,b,c,bh,h,dk,bc,dl,B,g,x,b9,f] fN,p [N,i,b,c,b7,bq,bJ,br,bs,bt,B,g,x,b9] fK,p [N,i,b,c,bh,bn,br,bs,bt,B,g,x,b9,f] fL,p [N,eJ,b,d,c,bw,bY,bK,bL,b6,g,bM,b9,f] [3,40,3,2,6,30,93,46,69,112,12,23,69,24],p [N,eK,b,V,c,bw,dV,bK,bL,bW,eL,g,bM,b9] [6,115,6,117,12,60,48,14,21,152,322,24,7,21],p [N,b,V,c,bw,bY,bK,h,bL,dM,g,bM,f] [1,1,18,2,10,15,10,10,15,15,4,5,8],p [N,i,b,c,b7,bq,dn,h,br,bs,bt,B,b0,b9] fM,p [N,i,b,c,bh,h,dk,bc,dl,bf,g,x,b9,f] fN,p [N,i,b,c,b7,bq,bJ,br,bs,bt,bf,g,x,b9] fK,p [N,i,b,c,bh,bn,br,bs,bt,bf,g,x,b9,f] fL,p [N,eM,b,V,c,bw,bY,d3,bK,bL,bM,b9,f] [1,14,1,8,2,10,15,10,10,15,5,15,8],p [N,i,b,c,b7,bq,dn,h,br,bs,bt,bf,b0,b9] fM]
@[reducible] def c9:List FQ.C:=[p [N,eX,eY,b,V,c,eZ,bV,dU,f0,f1,bW,f2,f3,f4] [6,91,230,6,117,12,60,115,48,14,21,152,322,7,21]]
@[reducible] def c10:List FQ.C:=[p [dJ,eg] fZ,p [dJ,fe] fZ,p [dN,er] fZ,p [dN,ey] fZ,p [dW,f5] fZ,p [dW,f7] fZ]
@[reducible] def c11:List FQ.C:=[p [ec,fx] fZ,p [ec,eh] fZ,p [ez,eA] fZ,p [eB,eC] fZ]
end _FNZfbdb0
private def _a:=FQ.e1 (by decide +kernel:FQ.allOk 1 _FNZfbdb0.c0=true)
private def _b:=FQ.e2 (by decide +kernel:FQ.allOk 2 _FNZfbdb0.c1=true)
private def _c:=FQ.e3 (by decide +kernel:FQ.allOk 3 _FNZfbdb0.c2=true)
private def _d:=FQ.e4 (by decide +kernel:FQ.allOk 4 _FNZfbdb0.c3=true)
private def _e:=FQ.e10 (by decide +kernel:FQ.allOk 10 _FNZfbdb0.c4=true)
private def _f:=FQ.e11 (by decide +kernel:FQ.allOk 11 _FNZfbdb0.c5=true)
private def _g:=FQ.e12 (by decide +kernel:FQ.allOk 12 _FNZfbdb0.c6=true)
private def _h:=FQ.e12 (by decide +kernel:FQ.allOk 12 _FNZfbdb0.c7=true)
private def _j:=FQ.e13 (by decide +kernel:FQ.allOk 13 _FNZfbdb0.c8=true)
private def _k:=FQ.e14 (by decide +kernel:FQ.allOk 14 _FNZfbdb0.c9=true)
private def _l:=FQ.u9 (by decide +kernel:FQ.allOk 9 _FNZfbdb0.c10=true)
private def _m:=FQ.u10 (by decide +kernel:FQ.allOk 10 _FNZfbdb0.c11=true)
end _FQCerts
section ProofsMoreEdge72row15_72275
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxm : EdgeRate70 :=⟨758,4986,-5744,-3410,5183,-7000,2274,0,1705,379⟩
private theorem uDOr (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256<=h) : 0<=uxm.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_neg hg]
  exact _l 0 answer
 by_contra! hn
 have bad:0<=-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 obtain t22|t22|t22:=t22
 ·omega
 ·obtain t15|t15:=t15
  ·exact _f 0 bad t10 t11 t13.2 t15 t2 t22 t23 t4 t6 t7 t9
  ·exact _f 1 bad t0 t10 t11 t13.2 t15 t2 t22 t23 t4 t7 t9
 ·obtain t20|t20|t20|t20:=t20
  ·exact _f 2 bad t0 t10 t13.2 t14 t2 t20 t22 t23 t4 t5 t9
  ·exact _d 0 t20 t22 t23
  ·omega
  ·omega
private theorem uDOs (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256<=h) : 0<=uxm.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  exact _l 1 answer
 by_contra! hn
 have bad:0<=-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 exact _e 0 bad t0 t10 t11 t13 t2 t24 t29 t4 t6 t9
private theorem uDOt (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256<=h) : 0<=uxm.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  exact _l 1 answer
 by_contra! hn
 have bad:0<=-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·obtain t17|t17|t17:=t17
  ·omega
  ·exact _b 0 t17 t30 t31
  ·exact _f 3 bad t0 t10 t14 t17 t24.1 t25 t30 t31 t4 t5 t7
 ·obtain t15|t15:=t15
  ·omega
  ·omega
 ·exact _g 0 bad t0 t10 t13 t2 t24.2 t25 t30 t31 t4 t7 t8 t9
 ·exact _f 4 bad t10 t13 t14 t2 t24.1 t25 t30 t31 t4 t7 t9
private theorem uDOu (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256<=h) : 0<=uxm.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  exact _l 1 answer
 by_contra! hn
 have bad:0<=-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·exact _g 1 bad t0 t10 t11 t16 t18 t24.1 t25 t26 t28 t4 t7 t8
 ·exact _g 2 bad t0 t10 t13 t18 t24.1 t25 t26 t28 t4 t7 t8 t9
 ·obtain t27|t27:=t27
  ·have hr:6*g-10*h<=5*r+3*i:=by clear * - t7 t18 t24 t8 t1;omega
   have hk:2*g-r<=2*k+3*i:=by clear * - t7 t24 t8 t1;omega
   rcases le_or_gt (1:ℤ) i with lo|lo
   ·exact _e 1 lo hr hk bad t10 t11 t13 t27 t28 t4 t9
   rcases le_or_gt e (0:ℤ) with low|low
   ·exact _e 2 low hr hk bad t0 t10 t11 t13 t27 t28 t9
   have rplus:6*g-10*h+1<=5*r:=by clear * - hr lo low t4 t12;omega
   have kplus:2*g-r+1<=2*k:=by clear * - hk lo low t4 t12;omega
   exact _e 3 rplus kplus bad t0 t10 t11 t13 t27 t28 t4 t9
  ·exact _g 3 bad t0 t10 t11 t13 t18 t2 t24.1 t27.1 t28 t4 t7 t9
 ·exact _g 4 bad t0 t10 t11 t16 t18 t24.1 t25 t26 t28 t4 t8 t9
theorem uBUQ (height:256<=h) : uxm.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOr base cur height
 ·exact uDOs base cur height
 ·exact uDOt base cur height
 ·exact uDOu base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row15_72275
section ProofsEdgeRefund13x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyU : EdgeRate70 :=⟨0,62,-62,-37,57,-76,25,0,19,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9p (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-128 /\ 0<=128-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_neg hg]
  exact _m 0 answer
 by_contra! hn
 have bad:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·exact _c 0 hh0 t12.2 t4 t5
 ·obtain t15|t15:=t15
  ·obtain t21|t21|t21:=t21
   ·exact _g 5 bad pos t10 t11 t13.2 t15 t2 t21 t23.1 t4 t6 t7 t9
   ·obtain t20|t20|t20|t20:=t20
    ·exact _g 6 bad floor t0 t10 t13.2 t14 t2 t20 t21 t23.1 t4 t5 t9
    ·exact _d 1 t20 t21 t23.1
    ·exact _g 7 bad floor t0 t10 t11 t13.2 t14 t2 t20 t23.1 t4 t5 t9
    ·exact _g 8 bad floor t0 t11 t13.2 t14 t2 t20 t21 t23.1 t4 t5 t9
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·exact _e 4 bad hh0 pos t0 t10 t12.1 t13.2 t16 t22 t9
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·exact _c 1 hh5 t12.2 t16.1 t4
      ·exact _e 5 bad hh5 pos t0 t10 t12.1 t13.2 t2 t22 t9
    ·exact _d 2 t21.1 t22 t23.1
    ·exact _d 3 t21.2 t22 t23.1
  ·obtain t21|t21|t21:=t21
   ·exact _g 9 bad floor t0 t10 t11 t13.2 t15 t2 t21 t23.1 t4 t7 t9
   ·obtain t20|t20|t20|t20:=t20
    ·exact _g 6 bad floor t0 t10 t13.2 t14 t2 t20 t21 t23.1 t4 t5 t9
    ·exact _d 1 t20 t21 t23.1
    ·exact _g 7 bad floor t0 t10 t11 t13.2 t14 t2 t20 t23.1 t4 t5 t9
    ·exact _g 8 bad floor t0 t11 t13.2 t14 t2 t20 t21 t23.1 t4 t5 t9
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·exact _e 4 bad hh0 pos t0 t10 t12.1 t13.2 t16 t22 t9
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·exact _c 1 hh5 t12.2 t16.1 t4
      ·exact _e 5 bad hh5 pos t0 t10 t12.1 t13.2 t2 t22 t9
    ·exact _d 2 t21.1 t22 t23.1
    ·exact _d 3 t21.2 t22 t23.1
private theorem uB9q (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-128 /\ 0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  exact _m 1 answer
 by_contra! hn
 have bad:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 exact _g 10 bad floor t10 t11 t13 t14 t2 t24 t29.1 t4 t7 t9
private theorem uB9r (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-128 /\ 0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  exact _m 1 answer
 by_contra! hn
 have bad:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·exact _c 0 hh0 t12.2 t4 t5
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·exact _g 11 bad floor pos t10 t16 t17 t2 t25 t31.1 t4 t5 t7
   ·exact _b 1 t17 t30 t31.1
   ·exact _g 12 bad floor pos t10 t17 t2 t25 t30 t31.1 t4 t5 t7
  ·obtain t17|t17|t17:=t17
   ·exact _g 11 bad floor pos t10 t16 t17 t2 t25 t31.1 t4 t5 t7
   ·exact _j 0 bad floor hh0 t10 t12.1 t14 t16 t17 t2 t30 t31.1 t4 t7
   ·exact _g 13 bad floor pos t10 t17 t2 t25 t30 t31.1 t4 t5 t7
  ·exact _j 1 bad floor pos t10 t13 t2 t24.2 t25 t30 t31.1 t4 t7 t8 t9
  ·exact _g 14 bad floor pos t10 t13 t2 t25 t30 t31.1 t4 t7 t9
private theorem uB9s (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-128 /\ 0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  exact _m 1 answer
 by_contra! hn
 have bad:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·exact _j 2 bad floor pos t10 t11 t16 t18 t24.1 t25 t26 t28.1 t4 t7 t8
 ·exact _j 3 bad floor pos t10 t13 t18 t24.1 t25 t26 t28.1 t4 t7 t8 t9
 ·obtain t27|t27:=t27
  ·exact _j 4 bad pos t0 t10 t11 t13 t18 t24.1 t27 t28.1 t4 t7 t8 t9
  ·exact _j 5 bad pos t0 t10 t11 t13 t14 t18 t24.1 t27.1 t28.1 t4 t7 t9
 ·exact _j 6 bad floor t10 t11 t16 t18 t2 t24.1 t25 t26 t28.1 t4 t8 t9
theorem uB9o (height:h=128) : uyU.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9p base cur height pos floor
 ·exact uB9q base cur height pos floor
 ·exact uB9r base cur height pos floor
 ·exact uB9s base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund13x72
section ProofsTEdgeCost13x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMg (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) : 0<=uyH.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-128 /\ 0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_neg hg]
  exact _l 2 answer
 by_contra! hn
 have bad:0<=-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·exact _c 0 hh0 t12.2 t4 t5
 ·obtain t21|t21|t21:=t21
  ·obtain t15|t15:=t15
   ·exact _f 5 bad t10 t11 t13.2 t15 t2 t21 t23.1 t4 t6 t7 t9
   ·exact _f 6 bad t0 t10 t11 t13.2 t15 t2 t21 t23.1 t4 t7 t9
  ·obtain t20|t20|t20|t20:=t20
   ·exact _f 7 bad t0 t10 t13.2 t14 t2 t20 t21 t23.1 t4 t5 t9
   ·exact _d 1 t20 t21 t23.1
   ·obtain hh3|hh3:=lt_or_ge k 385
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·exact _f 8 bad t0 t10 t11 t13.2 t14 t16 t19 t20 t4 t9
      ·exact _g 15 bad hh0 t0 t10 t11 t12.1 t13.2 t14 t16 t19 t20 t9
      ·exact _f 9 bad t0 t10 t11 t13.2 t14 t16 t19 t20 t4 t9
      ·exact _g 16 bad hh0 t0 t10 t11 t12.1 t13.2 t16 t19 t20 t9
     ·exact _d 4 hh3 t16.1 t16.2 t20 t23.1
    ·obtain t16|t16:=t16
     ·exact _f 10 bad hh0 hh3 t0 t10 t11 t12.1 t13.2 t16 t23.2 t4 t9
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·exact _c 1 hh5 t12.2 t16.1 t4
      ·exact _g 17 bad hh5 t0 t10 t11 t12.1 t13.2 t16.2 t2 t20 t9
   ·obtain hh3|hh3:=lt_or_ge k 129
    ·obtain t16|t16:=t16
     ·obtain t19|t19|t19|t19:=t19
      ·exact _f 11 bad t0 t11 t13.2 t14 t16 t19 t20 t21 t4 t9
      ·exact _g 18 bad hh0 t0 t11 t12.1 t13.2 t14 t16 t19 t20 t21 t9
      ·exact _f 12 bad t0 t11 t13.2 t14 t16 t19 t20 t21 t4 t9
      ·exact _g 19 bad hh0 t0 t11 t12.1 t13.2 t16 t19 t20 t21 t9
     ·exact _d 5 hh3 t16.1 t16.2 t21 t23.1
    ·obtain t16|t16:=t16
     ·exact _f 13 bad hh0 hh3 t0 t11 t12.1 t13.2 t16 t20 t23.2 t4 t9
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·exact _c 1 hh5 t12.2 t16.1 t4
      ·exact _g 20 bad hh5 t0 t11 t12.1 t13.2 t16.2 t2 t20 t21 t9
  ·obtain t22|t22|t22:=t22
   ·obtain hh3|hh3:=lt_or_ge k 1
    ·exact _f 14 bad hh0 hh3 t0 t10 t12.1 t13.2 t21.1 t22 t5 t7 t9
    ·obtain t16|t16:=t16
     ·exact _e 6 bad hh0 hh3 t0 t10 t12.1 t13.2 t16 t22 t4 t9
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·exact _c 1 hh5 t12.2 t16.1 t4
      ·exact _f 15 bad hh5 t0 t10 t12.1 t13.2 t16.2 t2 t21.1 t22 t9
   ·exact _d 2 t21.1 t22 t23.1
   ·exact _d 3 t21.2 t22 t23.1
private theorem uDMh (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) : 0<=uyH.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  exact _l 3 answer
 by_contra! hn
 have bad:0<=-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 exact _e 7 bad t0 t10 t11 t13 t2 t24 t29.1 t4 t6 t9
private theorem uDMi (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) : 0<=uyH.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  exact _l 3 answer
 by_contra! hn
 have bad:0<=-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 obtain t30|t30|t30|t30:=t30
 ·exact _f 16 bad t0 t10 t14 t16 t24.1 t25 t30 t31.1 t4 t5 t7
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 0
  ·exact _c 0 hh1 t12.2 t4 t5
  ·obtain hh2|hh2:=lt_or_ge k 1
   ·obtain t15|t15:=t15
    ·exact _f 17 bad hh2 t10 t15 t16 t2 t24.1 t25 t31.1 t4 t5 t7
    ·exact _g 21 bad hh1 hh2 t0 t10 t12.1 t15 t16 t24.1 t30 t5 t7
   ·obtain t27|t27:=t27
    ·obtain t15|t15:=t15
     ·exact _f 18 bad t0 t10 t15 t16 t24.1 t25 t27 t31.1 t4 t5 t7
     ·exact _f 19 bad hh1 hh2 t0 t10 t12.1 t15 t16 t27 t30 t4
    ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 1
     ·exact _c 1 hh4 t12.2 t27 t4
     ·obtain t15|t15:=t15
      ·exact _g 22 bad hh4 t0 t10 t12.1 t15 t16 t2 t24.1 t25 t31.1 t4 t7
      ·exact _g 23 bad hh4 t0 t10 t12.1 t15 t16 t2 t24.1 t30 t4 t7
 ·exact _g 24 bad t0 t10 t13 t14 t24.2 t25 t30 t31.1 t4 t7 t8 t9
 ·exact _f 20 bad t0 t10 t13 t14 t24.1 t25 t30 t31.1 t4 t7 t9
private theorem uDMj (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) : 0<=uyH.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-128 /\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  exact _l 3 answer
 by_contra! hn
 have bad:0<=-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·exact _g 25 bad t0 t10 t11 t16 t18 t24.1 t25 t26 t28.1 t4 t7 t8
 ·exact _g 26 bad t0 t10 t13 t18 t24.1 t25 t26 t28.1 t4 t7 t8 t9
 ·obtain t27|t27:=t27
  ·exact _g 27 bad t0 t10 t11 t13 t18 t24.1 t27 t28.1 t4 t7 t8 t9
  ·exact _g 28 bad t0 t10 t11 t13 t18 t2 t24.1 t27.1 t28.1 t4 t7 t9
 ·exact _g 29 bad t0 t10 t11 t16 t18 t24.1 t25 t26 t28.1 t4 t8 t9
theorem uB9O (height:h=128) : uyH.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMg base cur height
 ·exact uDMh base cur height
 ·exact uDMi base cur height
 ·exact uDMj base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost13x70
section ProofsEdgeRefund12x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyT : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9k (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-128 /\ 0<=128-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_neg hg]
  exact _m 2 answer
 by_contra! hn
 have bad:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·exact _c 0 hh0 t12.2 t4 t5
 ·obtain t15|t15:=t15
  ·obtain t21|t21|t21:=t21
   ·exact _g 30 bad pos t10 t11 t13.2 t15 t2 t21 t23.1 t4 t6 t7 t9
   ·obtain t20|t20|t20|t20:=t20
    ·exact _g 31 bad floor t0 t10 t13.2 t14 t2 t20 t21 t23.1 t4 t5 t9
    ·exact _d 1 t20 t21 t23.1
    ·exact _g 32 bad floor t0 t10 t11 t13.2 t14 t2 t20 t23.1 t4 t5 t9
    ·exact _g 33 bad floor t0 t11 t13.2 t14 t2 t20 t21 t23.1 t4 t5 t9
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·exact _e 8 bad hh0 pos t0 t10 t12.1 t13.2 t16 t22 t9
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·exact _c 1 hh5 t12.2 t16.1 t4
      ·exact _e 9 bad hh5 pos t0 t10 t12.1 t13.2 t2 t22 t9
    ·exact _d 2 t21.1 t22 t23.1
    ·exact _d 3 t21.2 t22 t23.1
  ·obtain t21|t21|t21:=t21
   ·exact _g 34 bad floor pos t10 t11 t13.2 t15 t2 t21 t23.1 t4 t7 t9
   ·obtain t20|t20|t20|t20:=t20
    ·exact _g 31 bad floor t0 t10 t13.2 t14 t2 t20 t21 t23.1 t4 t5 t9
    ·exact _d 1 t20 t21 t23.1
    ·exact _g 32 bad floor t0 t10 t11 t13.2 t14 t2 t20 t23.1 t4 t5 t9
    ·exact _g 33 bad floor t0 t11 t13.2 t14 t2 t20 t21 t23.1 t4 t5 t9
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·exact _e 8 bad hh0 pos t0 t10 t12.1 t13.2 t16 t22 t9
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·exact _c 1 hh5 t12.2 t16.1 t4
      ·exact _e 9 bad hh5 pos t0 t10 t12.1 t13.2 t2 t22 t9
    ·exact _d 2 t21.1 t22 t23.1
    ·exact _d 3 t21.2 t22 t23.1
private theorem uB9l (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-128 /\ 0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  exact _m 3 answer
 by_contra! hn
 have bad:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _g 35 bad floor pos t10 t11 t13 t2 t24 t29.1 t4 t7 t9
private theorem uB9m (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-128 /\ 0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  exact _m 3 answer
 by_contra! hn
 have bad:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·exact _c 0 hh0 t12.2 t4 t5
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·exact _g 36 bad floor pos t10 t16 t17 t2 t25 t31.1 t4 t5 t7
   ·exact _b 1 t17 t30 t31.1
   ·exact _g 37 bad floor pos t10 t17 t2 t25 t30 t31.1 t4 t5 t7
  ·obtain t17|t17|t17:=t17
   ·exact _g 36 bad floor pos t10 t16 t17 t2 t25 t31.1 t4 t5 t7
   ·obtain t27|t27:=t27
    ·exact _f 21 bad hh0 pos t0 t10 t12.1 t16 t17 t27 t30 t5
    ·exact _e 10 bad pos t0 t10 t16 t17 t2 t27 t30 t4
   ·exact _g 38 bad floor pos t10 t17 t2 t25 t30 t31.1 t4 t5 t7
  ·exact _j 7 bad floor pos t10 t13 t2 t24.2 t25 t30 t31.1 t4 t7 t8 t9
  ·exact _g 39 bad floor pos t10 t13 t2 t25 t30 t31.1 t4 t7 t9
private theorem uB9n (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-128 /\ 0<=128-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  exact _m 3 answer
 by_contra! hn
 have bad:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·exact _j 8 bad floor pos t10 t11 t16 t18 t24.1 t25 t26 t28.1 t4 t7 t8
 ·exact _j 9 bad floor pos t10 t13 t18 t24.1 t25 t26 t28.1 t4 t7 t8 t9
 ·obtain hh2|hh2:=lt_or_ge r 359
  ·exact _j 10 bad hh2 pos t1 t10 t11 t13 t18 t24.1 t28.1 t4 t7 t8 t9
  ·obtain t27|t27:=t27
   ·exact _j 11 bad hh2 pos t0 t10 t11 t16 t18 t24.1 t27 t28.2 t4 t7 t8
   ·exact _j 12 bad pos t0 t10 t11 t13 t18 t2 t24.1 t27.1 t4 t7 t9
 ·exact _j 13 bad floor pos t10 t11 t16 t18 t2 t24.1 t25 t26 t28.1 t3 t8
theorem uB9j (height:h=128) : uyT.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9k base cur height pos floor
 ·exact uB9l base cur height pos floor
 ·exact uB9m base cur height pos floor
 ·exact uB9n base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund12x72
section ProofsEdgeRefund14x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyV : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9u (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=256) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-256 /\ 0<=256-h:=by clear * - height;omega
 have hg:¬0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_neg hg]
  exact _m 2 answer
 by_contra! hn
 have bad:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·exact _c 0 hh0 t12.2 t4 t5
 ·obtain t15|t15:=t15
  ·obtain t21|t21|t21:=t21
   ·exact _g 40 bad pos t10 t11 t13.2 t15 t2 t21 t23.1 t4 t6 t7 t9
   ·obtain t20|t20|t20|t20:=t20
    ·exact _g 41 bad floor t0 t10 t13.2 t14 t2 t20 t21 t23.1 t4 t5 t9
    ·exact _d 0 t20 t21 t23.1
    ·exact _g 42 bad floor t0 t10 t11 t13.2 t14 t2 t20 t23.1 t4 t5 t9
    ·exact _g 43 bad floor t0 t11 t13.2 t14 t2 t20 t21 t23.1 t4 t5 t9
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·exact _e 8 bad hh0 pos t0 t10 t12.1 t13.2 t16 t22 t9
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·exact _c 1 hh5 t12.2 t16.1 t4
      ·exact _e 9 bad hh5 pos t0 t10 t12.1 t13.2 t2 t22 t9
    ·exact _d 6 t21.1 t22 t23.1
    ·exact _d 7 t21.2 t22 t23.1
  ·obtain t21|t21|t21:=t21
   ·exact _g 44 bad floor pos t10 t11 t13.2 t15 t2 t21 t23.1 t4 t7 t9
   ·obtain t20|t20|t20|t20:=t20
    ·exact _g 41 bad floor t0 t10 t13.2 t14 t2 t20 t21 t23.1 t4 t5 t9
    ·exact _d 0 t20 t21 t23.1
    ·exact _g 42 bad floor t0 t10 t11 t13.2 t14 t2 t20 t23.1 t4 t5 t9
    ·exact _g 43 bad floor t0 t11 t13.2 t14 t2 t20 t21 t23.1 t4 t5 t9
   ·obtain t22|t22|t22:=t22
    ·obtain t16|t16:=t16
     ·exact _e 8 bad hh0 pos t0 t10 t12.1 t13.2 t16 t22 t9
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·exact _c 1 hh5 t12.2 t16.1 t4
      ·exact _e 9 bad hh5 pos t0 t10 t12.1 t13.2 t2 t22 t9
    ·exact _d 6 t21.1 t22 t23.1
    ·exact _d 7 t21.2 t22 t23.1
private theorem uB9v (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=256) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-256 /\ 0<=256-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  exact _m 3 answer
 by_contra! hn
 have bad:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 exact _g 45 bad floor pos t10 t11 t13 t2 t24 t29.1 t4 t7 t9
private theorem uB9w (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=256) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-256 /\ 0<=256-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  exact _m 3 answer
 by_contra! hn
 have bad:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·exact _c 0 hh0 t12.2 t4 t5
 ·obtain t30|t30|t30|t30:=t30
  ·obtain t17|t17|t17:=t17
   ·exact _g 46 bad floor pos t10 t16 t17 t2 t25 t31.1 t4 t5 t7
   ·exact _b 0 t17 t30 t31.1
   ·exact _g 47 bad floor pos t10 t17 t2 t25 t30 t31.1 t4 t5 t7
  ·obtain t17|t17|t17:=t17
   ·exact _g 46 bad floor pos t10 t16 t17 t2 t25 t31.1 t4 t5 t7
   ·obtain t27|t27:=t27
    ·exact _f 21 bad hh0 pos t0 t10 t12.1 t16 t17 t27 t30 t5
    ·exact _e 10 bad pos t0 t10 t16 t17 t2 t27 t30 t4
   ·exact _h 0 bad floor pos t10 t17 t2 t25 t30 t31.1 t4 t5 t7
  ·exact _j 14 bad floor pos t10 t13 t2 t24.2 t25 t30 t31.1 t4 t7 t8 t9
  ·exact _h 1 bad floor pos t10 t13 t2 t25 t30 t31.1 t4 t7 t9
private theorem uB9x (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=256) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) : 0<=uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-256 /\ 0<=256-h:=by clear * - height;omega
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  exact _m 3 answer
 by_contra! hn
 have bad:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·exact _j 15 bad floor pos t10 t11 t16 t18 t24.1 t25 t26 t28.1 t4 t7 t8
 ·exact _j 16 bad floor pos t10 t13 t18 t24.1 t25 t26 t28.1 t4 t7 t8 t9
 ·obtain hh1|hh1:=lt_or_ge e 1
  ·exact _j 17 bad hh1 pos t0 t10 t11 t13 t14 t18 t24.1 t7 t8 t9
  ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 358
   ·exact _e 11 hh2 t1 t12.2 t13 t18 t2 t24.1 t28.1 t4 t7 t8
   ·obtain t27|t27:=t27
    ·exact _k 0 bad hh1 hh2 pos t0 t10 t11 t12.1 t16 t18 t24.1 t27 t28.2 t7 t8
    ·exact _j 12 bad pos t0 t10 t11 t13 t18 t2 t24.1 t27.1 t4 t7 t9
 ·exact _j 18 bad floor pos t10 t11 t16 t18 t2 t24.1 t25 t26 t28.1 t3 t8
theorem uB9t (height:h=256) : uyV.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9u base cur height pos floor
 ·exact uB9v base cur height pos floor
 ·exact uB9w base cur height pos floor
 ·exact uB9x base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund14x72
section ProofsMoreEdge72row15_75231
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxn : EdgeRate70 :=⟨6,35,-40,-24,52,-80,16,0,12,3⟩
private theorem uDOv (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:256<=h) : 0<=uxn.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have t23:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_neg hg]
  exact _l 4 answer
 by_contra! hn
 have bad:0<=-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge D 0
 ·obtain t22|t22|t22:=t22
  ·exact _a 0 hh0 t22
  ·obtain t15|t15:=t15
   ·exact _f 22 bad t10 t11 t13.2 t15 t2 t22 t23 t4 t6 t7 t9
   ·exact _f 23 bad t0 t10 t11 t13.2 t15 t2 t22 t23 t4 t7 t9
  ·obtain t20|t20|t20|t20:=t20
   ·exact _f 24 bad t0 t10 t13.2 t14 t2 t20 t22 t23 t4 t5 t9
   ·exact _d 0 t20 t22 t23
   ·exact _f 25 bad t0 t10 t11 t13.2 t14 t2 t20 t23 t4 t5 t9
   ·exact _f 26 bad t0 t11 t13.2 t14 t2 t20 t22 t23 t4 t5 t9
 ·obtain hh1|hh1:=lt_or_ge ((r-e)/2) 0
  ·exact _c 0 hh1 t12.2 t4 t5
  ·obtain t21|t21|t21:=t21
   ·obtain t15|t15:=t15
    ·exact _f 27 bad hh0 t10 t13.2 t15 t2 t21 t23 t4 t6 t7 t9
    ·exact _f 28 bad hh0 t0 t10 t13.2 t15 t2 t21 t23 t4 t7 t9
   ·exact _f 29 bad hh0 t0 t10 t13.2 t14 t2 t21 t23 t4 t5 t9
   ·obtain hh3|hh3:=lt_or_ge w 1
    ·obtain t16|t16:=t16
     ·exact _f 30 bad hh0 hh1 hh3 t0 t10 t12.1 t13.2 t16 t21.1 t7 t9
     ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 1
      ·exact _c 1 hh5 t12.2 t16.1 t4
      ·exact _f 31 bad hh0 hh3 hh5 t0 t10 t12.1 t13.2 t2 t21.1 t7 t9
    ·exact _f 32 bad hh0 hh1 hh3 t10 t12.1 t13.2 t2 t21.2 t4 t7 t9
private theorem uDOw (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:256<=h) : 0<=uxn.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have t29:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  exact _l 5 answer
 by_contra! hn
 have bad:0<=-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 exact _e 12 bad t0 t10 t11 t13 t2 t24 t29 t4 t6 t9
private theorem uDOx (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:256<=h) : 0<=uxn.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have t31:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  exact _l 5 answer
 by_contra! hn
 have bad:0<=-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0
 ·exact _c 0 hh0 t12.2 t4 t5
 ·obtain t26|t26:=t26
  ·obtain t30|t30|t30|t30:=t30
   ·obtain t17|t17|t17:=t17
    ·obtain hh4|hh4:=lt_or_ge k 1
     ·exact _h 2 bad hh0 hh4 t10 t12.1 t14 t16 t17 t24.1 t26 t5 t7
     ·obtain t27|t27:=t27
      ·exact _f 33 bad hh0 hh4 t0 t10 t12.1 t16 t17 t26 t27 t4
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·exact _c 1 hh6 t12.2 t27 t4
       ·obtain hh7|hh7:=lt_or_ge k 3
        ·exact _h 3 bad hh6 hh7 t0 t10 t12.1 t14 t16 t17 t24.1 t26 t7
        ·exact _f 34 bad hh6 hh7 t0 t10 t12.1 t16 t17 t2 t26 t4
    ·exact _b 0 t17 t30 t31
    ·exact _f 35 bad t0 t10 t17 t2 t24.1 t25 t30 t31 t4 t5 t7
   ·obtain t15|t15:=t15
    ·obtain t17|t17|t17:=t17
     ·obtain hh5|hh5:=lt_or_ge e 1
      ·exact _f 36 bad hh5 t0 t10 t14 t16 t17 t24.1 t25 t5 t7
      ·obtain hh6|hh6:=lt_or_ge w 1
       ·obtain t27|t27:=t27
        ·exact _h 4 bad hh0 hh5 hh6 t0 t10 t12.1 t16 t17 t24.1 t26 t27
        ·obtain hh8|hh8:=lt_or_ge ((r-e)/2) 1
         ·exact _c 1 hh8 t12.2 t27 t4
         ·exact _h 5 bad hh6 hh8 t0 t10 t12.1 t14 t16 t17 t2 t24.1 t26
       ·exact _h 6 bad hh0 hh6 t10 t12.1 t16 t17 t2 t24.2 t26 t4 t7
     ·exact _b 2 t15 t17 t31
     ·exact _f 37 bad t0 t10 t14 t15 t17 t24.1 t25 t31 t4 t5 t7
    ·obtain hh4|hh4:=lt_or_ge k 1
     ·exact _h 7 bad hh0 hh4 t10 t12.1 t14 t15 t16 t24.1 t30 t5 t7
     ·obtain t27|t27:=t27
      ·exact _f 38 bad hh0 hh4 t0 t10 t12.1 t15 t16 t27 t30 t4
      ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
       ·exact _c 1 hh6 t12.2 t27 t4
       ·obtain hh7|hh7:=lt_or_ge k 3
        ·exact _h 8 bad hh6 hh7 t0 t10 t12.1 t14 t15 t16 t24.1 t30 t7
        ·exact _f 39 bad hh6 hh7 t0 t10 t12.1 t15 t16 t2 t30 t4
   ·exact _h 9 bad t0 t10 t13 t14 t24.2 t26 t30 t31 t4 t7 t8 t9
   ·exact _f 40 bad t0 t10 t13 t14 t24.1 t26 t30 t31 t4 t7 t9
  ·obtain t30|t30|t30|t30:=t30
   ·exact _f 41 bad t0 t10 t14 t16 t24.1 t25 t26 t30 t31 t4 t7
   ·exact _f 42 bad t0 t10 t14 t16 t24.1 t25 t26 t30 t31 t4 t7
   ·exact _h 10 bad t0 t10 t13 t14 t24.2 t25 t30 t31 t4 t7 t8 t9
   ·exact _f 43 bad t0 t10 t13 t2 t24.1 t25 t30 t31 t4 t7 t9
private theorem uDOy (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:256<=h) : 0<=uxn.value i v k r e g c x D:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have t28:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  exact _l 5 answer
 by_contra! hn
 have bad:0<=-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear * - hn;omega
 obtain t18|t18|t18|t18:=t18
 ·exact _h 11 bad t0 t10 t11 t16 t18 t2 t24.1 t25 t28 t4 t7 t8
 ·exact _h 12 bad t0 t10 t13 t18 t2 t24.1 t25 t28 t4 t7 t8 t9
 ·exact _h 13 bad t0 t10 t11 t13 t18 t2 t24.1 t28 t4 t7 t8 t9
 ·exact _h 14 bad t0 t10 t11 t16 t18 t2 t24.1 t25 t28 t4 t8 t9
theorem uBUR (height:256<=h) : uxn.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOv base cur height
 ·exact uDOw base cur height
 ·exact uDOx base cur height
 ·exact uDOy base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row15_75231

import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
section _FQCerts
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
namespace _FNZ159a1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def jN:=m 4 (a (s v3 v4) v7)
def jP:=a (a (a (a (a (a (a (m 31351801 (s v0 v1)) (m 15676026 v1)) (m (-24569925) v2)) (m 5558361 v3)) (m 6727201 (s v4 v5))) (m (-4140335) v6)) (m (-2111486) (s v7 v5))) (m 2155547 v8)
def jQ:=a (a (a (a (a (a (a (m 100000360 (s v0 v1)) (m 350 v1)) (m (-93793538) v2)) (m 40168130 v3)) (m 37411939 (s v4 v5))) (m (-18425859) v6)) (m (-25410020) (s v7 v5))) (m 2699190 v8)
def jR:=m (-2) (k 32)
def jS:=m 4 (a (s v3 v4) v5)
def jT:=a (a (s (m 2 v4) v7) z1) v6
def jU:=a (s (m 4 v2) (m 3 v0)) v1
def jV:=s (a (m 3 v6) v2) (m 2 v0)
def jW:=m (-6) (k 32)
def d:=L z0 v8
def d0:=L z0 v6
def l:=L z0 v0
def bv:=L z0 v4
def b:=L v1 v0
def b6:=L z0 v10
def e:=L z0 v5
def c:=L (m 2 v5) v9
def eH:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def dr:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def e3:=L (m 2 v2) (a v3 v0)
def g:=L z0 v11
def O:=L z0 v12
def ey:=T (a (a (a (a jP (m 5000000000 v9)) (m 20 v10)) (m 311792 v11)) (m 119750 v12)) z0
def fa:=L (n v13) v11
def fe:=L (k 128) v13
def gQ:=L v13 jN
def gU:=L (m (-9) jN) v12
def h:=L v6 z1
def f:=L jU (s (m 2 v3) v7)
def fR:=L jN (n v13)
def eA:=L z0 (a (a v3 v7) v0)
def fY:=L (m 11 jN) v12
def e8:=L z0 v7
def bN:=L z0 v1
def x:=L (a v2 v5) z1
def bd:=L (a (a v6 v0) v2) z1
def hL:=L v2 (a v3 v7)
def bu:=L (n v14) v12
def dn:=L (a v2 (m 3 v5)) v15
def J:=L (k 128) v14
def be:=L v14 v10
def fu:=L (s (m 11 jN) (m 15 v14)) v13
def fv:=L (s (m 2 v10) v0) v4
def gb:=L (a v15 (m 2 v10)) (a v3 (m 2 v7))
def o:=T (a (a (a (a (a (a jP (m 50 v6)) (m 5000000000 v9)) (m (-4839612) v10)) (m 20 v11)) (m 311792 v12)) (m 119750 v13)) z0
def gc:=L jN (n v14)
def j9:=L (s (a (m 2 v10) v4) v0) (a (m 2 v3) (m 2 v7))
def dH:=L (s v10 v14) v8
def V:=L (a v0 v2) v6
def eF:=L v10 v4
def ja:=L (a v14 v6) v4
def jb:=L z0 jN
def gd:=L (m (-15) v14) v13
def dp:=L (a v2 (m 3 v5)) v14
def d5:=L (k 128) v15
def eb:=L v15 v10
def w:=E v3 (s v4 v7)
def jc:=L v16 v15
def jd:=L (m (-10) v15) v13
def eG:=L (m 4 (s (s (a v14 (m 2 v10)) v7) v4)) v16
def je:=L v15 v14
def jf:=L (m (-10) v14) v13
def bw:=L (s (m 4 v10) (m 2 (a v4 v0))) v15
def jg:=L v16 (m 2 v15)
def jh:=L (m 2 v15) v12
def gf:=L (m (-2) v15) v13
def jj:=L v15 (m 2 v14)
def dJ:=L (m 2 v14) v12
def jk:=L (m (-2) v14) v13
def gg:=L (s v16 v15) v12
def jl:=L v16 (m 3 v15)
def jm:=L (m 6 v15) v13
def i:=L (a v0 v2) z1
def d6:=L (s v15 v14) v12
def dq:=L v15 (m 3 v14)
def bq:=L (m 6 v14) v13
def jn:=L (s v4 v6) (m 2 (k 31))
def br:=E v10 v14
def gh:=L (m 2 (a (k 31) z1)) (s v4 v6)
def jp:=L v14 (m 16 (k 8))
def jq:=L (m 16 (a (k 8) z1)) v14
def jr:=L (s v4 v6) (m 2 (k 35))
def js:=L (m 2 (a (k 35) z1)) (s v4 v6)
def jt:=L v14 (m 16 (k 9))
def ju:=L (m 16 (a (k 9) z1)) v14
def jv:=L (s v4 v6) (m 2 (k 39))
def jw:=L (m 2 (a (k 39) z1)) (s v4 v6)
def jx:=L v14 (m 16 (k 10))
def jy:=L (m 16 (a (k 10) z1)) v14
def jz:=L (s v4 v6) (m 2 (k 43))
def jA:=L (m 2 (a (k 43) z1)) (s v4 v6)
def jB:=L v14 (m 16 (k 11))
def jC:=L (m 16 (a (k 11) z1)) v14
def jD:=L (s v4 v6) (m 2 (k 47))
def jE:=L (m 2 (a (k 47) z1)) (s v4 v6)
def jF:=L v14 (m 16 (k 12))
def jG:=L (m 16 (a (k 12) z1)) v14
def jH:=L (s v4 v6) (m 2 (k 51))
def jJ:=L (m 2 (a (k 51) z1)) (s v4 v6)
def gj:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def gk:=L (a v6 v5) (a v4 v0)
def gl:=L (m 4 v14) v12
def gm:=L (m 30 v14) v13
def b5:=L v2 z0
def jK:=L v1 z1
def jL:=L (k 2) v0
def jM:=L (s v0 v1) (m 2 z0)
def y:=L z0 v9
def bP:=E v2 z1
def bH:=L v5 z0
def fw:=L (m 2 (a z0 z1)) (s v4 v6)
def gn:=L (s v10 v15) v8
def fx:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def f7:=L (m 2 v2) v4
def gp:=L (m 2 v15) v10
def gq:=L (a (m (-6) v15) (m 5 v16)) v13
def fy:=L (m 2 v14) v10
def e4:=L (a (m (-6) v14) (m 5 v15)) v13
def gr:=L v15 (s (m 4 v10) v14)
def gs:=L (k 128) v1
def gu:=L (m 2 v1) v0
def gv:=E v0 v1
def d1:=L v6 v4
def eu:=L (m 4 v10) v12
def f8:=L (m 4 v10) v15
def e5:=E v8 v10
def f9:=E v10 (m 3 v14)
def fz:=L (m 4 v14) v8
def j:=L z0 v2
def ev:=L jU (s (m 2 v3) v5)
def fA:=L (k 128) v8
def fB:=L v8 v6
def ew:=L (a v4 z1) v5
def ex:=E v5 (s (a (m 2 v6) v7) v4)
def gw:=E jS (m 0 v8)
def gx:=E jS (m 1 v8)
def bJ:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v14) v0)
def fC:=L (a v4 z1) v7
def A:=E v7 (s (a (m 2 v10) v14) v4)
def gy:=E jN (m 2 v15)
def gz:=L (m 0 v15) v13
def d2:=E v7 (s (a (m 2 v10) v15) v4)
def gA:=E jN (m 3 v14)
def gB:=L (m (-13) v14) v13
def gC:=E jN (m 4 v15)
def gD:=E jN (m 5 v14)
def gE:=L (m (-3) v14) v13
def fD:=G (m 2 (s (m 3 v4) (m 2 v10))) (a (m 3 (s v15 v0)) v6)
def bj:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def fb:=L (m 5 v7) (a (a (s (a (m 4 v10) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def fc:=E jN (m 6 v14)
def fd:=L (m (-12) v14) v13
def e6:=L (k 2) v9
def bT:=L z0 v14
def bU:=G (m 2 (s (m 3 v4) (m 2 v10))) (a (m 3 (s v14 v0)) v6)
def fE:=E v10 v15
def fF:=E jN (m 6 v15)
def fG:=L (m (-12) v15) v13
def fH:=L jV (s jT v14)
def gF:=E v15 z1
def ff:=L v3 z1
def gG:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def gH:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def gJ:=E v1 z1
def gK:=E v5 z1
def gL:=L (s jT v15) z0
def gM:=L jV z1
def gN:=L (m 7 v14) jN
def gP:=L (m (-9) v14) v13
def gR:=L (m 8 v14) jN
def gS:=E v10 (m 2 v14)
def fg:=L (m (-6) v14) v13
def gT:=L (m 4 v14) v10
def bn:=E (a (s v3 v4) v7) z0
def B:=T (a (a (a (a jQ (m 150000500 v9)) (m 1234611 v10)) (m 165093 v11)) (m 2142625 v12)) z0
def fh:=L v3 (k (-1))
def dj:=L (a (k (-1)) z1) v3
def fJ:=L v4 z0
def fK:=L (a z0 z1) v4
def fL:=L v3 (s v13 (m 2 v7))
def fM:=E v13 z1
def fj:=E v6 z0
def fk:=L (k 2) v4
def fl:=L (a (s v13 (m 2 v7)) z1) v3
def fm:=L (a v4 (m 2 v7)) (m 2 v13)
def d3:=L (m 0 (k 32)) v12
def bp:=L (k (-32)) v10
def bt:=L jR v11
def fN:=E jN (k 32)
def gV:=L (m (-3) (k 32)) v12
def gW:=L (m 2 (k 32)) jN
def gX:=L jW v12
def fP:=E jN (k (-32))
def b4:=L (k (-32)) v11
def W:=L jR v12
def gY:=L (a (a v4 v0) v1) z1
def gZ:=L z0 (a (a v2 v5) v0)
def h0:=L (m 4 (a (s v2 v3) v5)) jR
def h1:=L (s v3 v4) (m 2 (k 7))
def dk:=L (a jW (m 1 jN)) v12
def h2:=L jN (m 32 (k (-3)))
def h3:=L v5 (a v3 v0)
def ez:=L (m 2 (a (k 7) z1)) (s v4 v6)
def fQ:=L (m 32 (a (k (-3)) z1)) jN
def h4:=L v7 z0
def fp:=L jN jR
def h5:=L (a z0 z1) v7
def h6:=L (n v0) v3
def bK:=L (s v10 (k 32)) v8
def bc:=L (k 32) v10
def fS:=L (a jW (m 1 jN)) v13
def r:=T (a (a (a (a (a (a jQ (m 50 v6)) (m 150000500 v9)) (m (-18088661) v10)) (m 1234611 v11)) (m 165093 v12)) (m 2142625 v13)) z0
def h7:=L jN z0
def fT:=L (a (m 2 v10) v14) (a v7 v4)
def fU:=L jN (k 32)
def d4:=L jW v13
def fV:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def fW:=L v7 v4
def fq:=E jN (m 2 (k 32))
def h8:=L (a (k 32) v6) v4
def h9:=L (m 3 (k 32)) jN
def bL:=L (k (-32)) v12
def ha:=L v15 (k 32)
def fX:=L (m (-4) (k 32)) v13
def eB:=L (m 4 (s (s (a v14 (m 2 v10)) v7) v4)) v15
def hb:=L v14 (k 32)
def eC:=L (s (m 4 v10) (m 2 (a v4 v0))) v14
def hc:=L v15 (m 2 (k 32))
def eD:=L (m 2 (k 32)) v11
def fZ:=L (m 1 (k 32)) v13
def hd:=L v14 (m 2 (k 32))
def he:=L v15 (m 3 (k 32))
def g0:=L (k 32) v12
def e7:=L (m 6 (k 32)) v13
def hf:=L v14 (m 3 (k 32))
def hg:=L (s (s (m 2 v5) v3) (m 6 v0)) (m 4 v2)
def hh:=L v4 v3
def hj:=L (a v0 v1) v4
def hk:=E v2 (s v3 v5)
def g1:=L v5 z1
def hl:=L v2 (k (-1))
def bM:=E v10 (k 32)
def fr:=L (m 4 (k 32)) v11
def fs:=L (m 3 (k 32)) v12
def hm:=L v7 z1
def hn:=L (a z1 z1) v7
def hp:=L (s v15 (k 32)) v11
def g2:=L (m 2 (k 32)) v10
def hq:=L (a jR (m 2 v15)) v13
def hr:=L (s v14 (k 32)) v11
def hs:=L (s v14 (m 2 (k 32))) v12
def ht:=L (a jR (m 2 v14)) v13
def g3:=L (k 32) v6
def hu:=E jS (m 0 (k 32))
def hv:=E jS (m 1 (k 32))
def hw:=E jN (m 3 (k 32))
def hx:=L (m (-3) (k 32)) v13
def g4:=E jN (m 4 (k 32))
def bk:=L jR v13
def hy:=L (s v4 v6) (m 2 (k 12))
def hz:=L (m 2 (a (k 12) z1)) (s v4 v6)
def g5:=L jU (s (m 2 v3) v6)
def g6:=L (k 32) v7
def g7:=E v6 (s (a (m 2 v7) v8) v4)
def g8:=E (m 4 (a (s v3 v4) v6)) (m 5 (k 32))
def hA:=L (s v4 v5) (m 2 (k 10))
def hB:=L (a v0 v2) v5
def hC:=L v4 (k 22)
def hD:=L (m 2 (a (k 10) z1)) (s v4 v5)
def hE:=L v14 (a z1 (s v14 v15))
def eE:=E jN (m 5 (k 32))
def e9:=L (m 0 (k 32)) v13
def g9:=L (a (k 22) z1) v4
def hF:=L (s v14 v15) (m 2 z0)
def ga:=E v14 z1
def hG:=L v3 (k 20)
def hH:=L (s v14 v15) v14
def hJ:=L (m 2 (a z0 z1)) (s v14 v15)
def hK:=L (a (k 20) z1) v3
def hM:=L (s v0 v1) v0
def hN:=L (m 2 (a z0 z1)) (s v0 v1)
def hP:=E v0 z1
def hQ:=E jN (m 6 (k 32))
def hR:=L (m 7 (k 32)) jN
def hS:=L (m 8 (k 32)) jN
def ft:=E v10 (m 2 (k 32))
def hT:=L jN (m 9 (k 32))
def hU:=E jN (m 10 (k 32))
def hV:=L (m 11 (k 32)) jN
def dl:=E v10 (m 3 (k 32))
def dm:=L (m 2 v10) (m 3 v8)
def hW:=L jN (m 15 (k 32))
def ea:=E jN (m 16 (k 32))
def hX:=L (a v0 v1) z1
def hY:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def hZ:=E v4 (m 3 (k 32))
def j0:=L (s v2 v3) (m 2 (k 31))
def j1:=L z0 (s (a (s (m 2 v4) v7) v6) v14)
def j2:=L (k 2) jV
def j3:=L v1 z0
def j4:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def j5:=L (a z0 z1) v1
def j6:=L (s jT v14) z0
def j7:=L (m 17 (k 32)) jN
def j8:=L (m 4 (k 32)) v8
def N:Int:=101583907
def b0:Int:=12855750
def b1:Int:=5398380
def b2:Int:=7407666
def b3:Int:=990558
def b7:Int:=131156300
def b8:Int:=2469222
def b9:Int:=330186
def ba:Int:=4285250
def bb:Int:=468843760
def bf:Int:=16195140
def bg:Int:=287999081
def bh:Int:=900003000
def bl:Int:=12001919
def bm:Int:=7669847
def bs:Int:=200000020
def bx:=-1335389
def bz:Int:=15000000000
def bA:Int:=1870752
def bB:Int:=30000000000
def bC:Int:=359250
def bD:Int:=39357478
def bE:Int:=6466641
def bF:Int:=718500
def bG:Int:=935376
def bQ:=-2670778
def bR:Int:=1727994486
def bS:Int:=21516992
def bV:Int:=1247168
def bW:Int:=12933282
def bX:Int:=479000
def bY:Int:=59972305710
def bZ:Int:=8622188
def d7:Int:=1234611
def d8:Int:=150000500
def d9:Int:=15339694
def da:Int:=165093
def db:Int:=2142625
def dc:Int:=2699190
def dd:Int:=36005757
def de:Int:=406335628
def df:Int:=72011514
def dg:Int:=78714956
def dh:Int:=863997243
def ds:Int:=10713125
def dt:Int:=107152462
def du:Int:=20000000000
def dv:Int:=21368947
def dw:Int:=300001000
def dx:Int:=33934250
def dy:Int:=40784521
def dz:Int:=43030387
def dA:Int:=575998162
def dB:Int:=600000060
def dC:Int:=6173055
def dD:Int:=62703100
def dE:Int:=750002500
def dF:Int:=825465
def dG:Int:=9096137
def dK:=-101583907
def dL:Int:=10492584
def dM:Int:=106403558
def dN:Int:=12119013
def dP:Int:=131245268
def dQ:Int:=1439995405
def dR:Int:=14518836
def dS:Int:=203167814
def dT:Int:=24003838
def dU:Int:=269837412
def dV:Int:=27502800
def dW:Int:=389979874
def dX:Int:=53733603
def dY:Int:=65578150
def dZ:Int:=72848019
def e0:Int:=74718771
def e1:Int:=86060774
def e2:Int:=86067968
def ec:Int:=10758496
def ed:Int:=110554854
def ee:Int:=118751628
def ef:Int:=13495950
def eg:Int:=143158219
def eh:Int:=21303820
def ej:Int:=255257924
def ek:Int:=30020087105
def el:Int:=30679388
def em:Int:=321457386
def en:Int:=3402392
def ep:Int:=393466800
def er:Int:=5379248
def es:Int:=5558361
def et:Int:=60252195
def eJ:=-5558361
def eK:Int:=10000000000
def eL:Int:=100000000000
def eM:Int:=1012412344
def eN:Int:=1145258752
def eP:Int:=1427367324
def eQ:Int:=153877248
def eR:Int:=1559919496
def eS:Int:=200251933592
def eT:Int:=224003858
def eU:Int:=224174472
def eV:Int:=233693864
def eW:Int:=25000000000
def eX:Int:=276859826
def eY:Int:=3000010000
def eZ:Int:=30029183242
def f0:Int:=341903152
def f1:Int:=368516180
def f2:Int:=427342286
def f3:Int:=450001500
def f4:Int:=465478314
def f5:Int:=572632876
def f6:Int:=5759981620
def jX:List Int:=[bW,dP,e1,dg,d9,120,bY,bB,dU,bQ,bA,dZ,bF,e0,dX,dM,6]
def jY:List Int:=[bE,dy,bD,bm,60,ek,bz,dx,dG,bx,dR,bG,bC,bS,dL,3]
def jZ:List Int:=[53983800,f1,eR,eN,de,eP,f5,f6,eY,450898036,f0,N,24692220,3301860,42852500,N,20]
def l0:List Int:=[b1,bs,bg,bl,18425509,18426209,32393831,b8,b9,ba,112730091,132309149,dT,2]
def l1:List Int:=[dc,350,100000010,d8,-105746280,d7,da,db,dY,93793538,dY,bl,18425859,eg,1]
def l2:List Int:=[b1,b8,b9,94304582,205881124,131155600,dT,bs,dA,dw,b7,-20084065,ba,2]
def l3:List Int:=[bf,296185986,262310500,92612660,bb,b7,74549397,dd,eh,b2,b3,b0,bh,6]
def l4:List Int:=[b1,700,bs,bg,36851718,bl,50820040,b8,b9,ba,b7,187587076,12847880,2]
def l5:List Int:=[bf,eU,151755346,bb,b7,dh,dd,110555154,427639448,b2,b3,b0,de,dS,6]
def l6:List Int:=[b1,eM,363147622,eT,bs,bg,bl,36851718,-149179980,b8,b9,ba,bb,2]
def l7:List Int:=[bf,ed,f2,f4,bb,b7,bR,bh,297803662,eh,N,b2,b3,b0,N,6]
@[reducible] def c0:List FQ.C:=[p [jK,jL,jM] [1,1,1],p [gs,gu,gv] [1,1,1],p [hM,hN,hP] [1,1,1]]
@[reducible] def c1:List FQ.C:=[p [ff,b,j4,b5,j5] [3,2,1,1,2]]
@[reducible] def c2:List FQ.C:=[p [ff,l,gG,gH,gJ,gK] [2,1,1,1,-3,1],p [bN,gY,gZ,h0,h1] [4,4,4,1,4],p [bN,hg,hh,hj,hk,g1,hl] [6,1,6,6,-7,5,11],p [ff,bN,hX,e,hY,hZ,j0] [5,3,3,3,1,-4,6]]
@[reducible] def c3:List FQ.C:=[p [j,i,e8,bN,ev,g3,ew,ex,hu] [14,6,1,2,2,2,5,-1,1],p [j,i,e8,bN,ev,g3,ew,ex,hv] [14,6,1,2,2,2,5,-1,1]]
@[reducible] def c4:List FQ.C:=[p [j,i,e8,bN,ev,fA,fB,ew,ex,gw] [14,6,1,2,2,2,2,5,-1,1],p [j,i,e8,bN,ev,fA,fB,ew,ex,gx] [14,6,1,2,2,1,2,5,-1,1],p [g1,j,i,d,bN,g5,g6,g7,g8,hA] [10,14,6,6,2,2,12,-6,1,10],p [j,d,bN,g5,g6,hB,g7,g8,hC,hD] [14,6,2,2,12,6,-6,1,16,6]]
@[reducible] def c5:List FQ.C:=[p [d,d0,l,bv,b,b6,e,c,eH,dr,e3,g,O,ey] [4311094,5172533,16012358,1199,31351550,40,20009229032,eK,9230231,4222972,11116722,623584,239500,2],p [d,j,i,bv,b,f,d1,eH,bn,b6,g,O,e6,B] l3,p [d,j,i,bv,f,y,c,bd,bn,b6,g,O,fh,B] l6,p [d,l,b,y,d1,c,bn,b6,g,O,dj,b5,fJ,B] l4,p [d,b,y,c,bd,dr,bn,b6,g,O,dj,b5,fK,B] l0,p [d,j,i,bv,b,f,d1,eH,bn,b6,g,d3,e6,B] l3,p [d,j,i,bv,f,y,c,bd,bn,b6,g,d3,fh,B] l6,p [d,l,b,y,d1,c,bn,b6,g,d3,dj,b5,fJ,B] l4,p [d,b,y,c,bd,dr,bn,b6,g,d3,dj,b5,fK,B] l0,p [d,bp,bt,d0,j,i,bv,b,e,c,dr,fN,gV,B] l2,p [d,bp,bt,d0,j,i,bv,b,e,c,dr,fN,d3,B] l2,p [d,bp,bt,d0,j,i,bv,b,e,c,dr,gW,gX,B] [b1,b8,b9,94304582,205881124,131155600,dT,bs,dA,dw,b7,20084065,ba,2],p [d,bp,j,i,b,e,c,bd,e3,eA,fP,b4,W,B] [10796760,4938444,459769924,236615440,400000040,1151996324,600002000,73703436,262312600,48007676,37411939,660372,8570500,4],p [d,bp,bt,j,i,b,e,c,bd,e3,eA,fP,d3,B] [10796760,4938444,660372,459769924,236615440,400000040,1151996324,600002000,73703436,262312600,48007676,37411939,8570500,4],p [d,bp,bt,j,i,b,f,e,c,bd,eA,dk,h2,B] [32390280,14815332,1981116,854684572,709846320,937687520,262312600,3455988972,1800006000,221110308,de,25711500,86524317,12],p [d,bp,bt,d0,j,b,f,h3,bd,dk,ez,fQ,e6,B] [32390280,14815332,1981116,709846320,304325916,985695196,214304924,144023028,572628676,25711500,358327952,3057671,1800006000,12],p [d,bp,bt,d0,j,f,y,c,bd,dk,ez,fQ,fh,B] [b1,b8,b9,587151480,eM,bs,bg,bl,399999340,ba,eT,41580245,bb,2],p [d,bp,bt,d0,l,b,y,c,dk,ez,dj,b5,h4,B] [b1,b8,b9,20831160,700,bs,bg,bl,ba,57682878,97477260,187587076,33679040,2],p [d,bp,bt,b,f,y,c,bd,fp,dk,dj,b5,h5,B] [10796760,4938444,660372,363147622,36852418,dA,dT,73703436,28841439,8570500,236615440,154061044,84860094,4],p [d,bp,bt,i,b,y,e3,fp,dk,ez,bP,bH,fj,B] [dc,d7,da,65577800,100000010,d8,dY,4209880,db,bl,-102940562,bl,6423940,1]]
@[reducible] def c6:List FQ.C:=[p [d,fa,d0,l,bv,b,b6,e,c,fe,eH,dr,gQ,gU,ey] [bZ,bV,32578510,32024716,2398,dD,80,40018458064,du,193,18460462,el,1247361,bX,4],p [d,fa,h,l,b,f,b6,e,c,fe,fR,eA,fY,e8,ey] [bZ,bV,16561340,13561856,38133175,24569925,80,39981537140,du,211033,1458201,2398,bX,dz,4],p [d,fa,bN,b,b6,e,c,x,fe,bd,e3,fR,fY,hL,ey] [bZ,bV,48586056,111289156,80,39983433864,du,1896724,211033,16561340,el,1458201,bX,18462860,4],p [d,l,b,y,bn,b6,g,O,fL,bP,fM,bH,fj,fk,B] l1,p [d,j,i,b,f,y,c,bd,bn,b6,g,O,fl,fm,B] l5,p [d,l,b,y,bn,b6,g,d3,fL,bP,fM,bH,fj,fk,B] l1,p [d,j,i,b,f,y,c,bd,bn,b6,g,d3,fl,fm,B] l5,p [d,bp,bt,j,i,b,f,y,c,bd,fp,dk,fl,fm,B] [bf,b2,b3,eU,151755346,bb,b7,dh,dd,110555154,94054112,b0,de,dS,6],p [b4,W,h,j,i,h6,b,f,e,c,bK,bc,fS,fv,r] [d7,da,18425809,51144261,77579719,15059590,83160490,16839520,bg,d8,dc,42293407,db,28841439,1],p [b4,W,h,j,i,b,f,e,c,bK,bc,fU,d4,fv,r] [b2,b3,ed,f2,f4,bb,b7,bR,bh,bf,313998802,5325955,b0,dS,6],p [W,h,i,b,e,c,bK,fV,eF,fW,fq,g,d4,b5,r] [b9,30076514,20324612,193224916,dA,dw,b1,6775104,30778942,104055884,-16696513,b8,ba,140162048,2],p [W,i,b,f,y,bK,V,eF,h8,fq,g,d4,bP,bH,r] [b3,262034366,bb,b7,bh,bf,276134,92336826,110830988,5325955,b2,b0,-224174472,df,6],p [b4,W,h,i,b,e,c,x,bK,fV,eF,fW,h9,d4,r] [b8,b9,30076514,20324612,193224916,716160210,dw,140162048,b1,6775104,30778942,104055884,16696513,ba,2],p [d,b,f,d1,e,c,w,bM,fr,fs,e7,hm,b5,dj,r] [dc,99999835,175,18425809,bg,d8,18986130,18088661,d7,da,db,6423715,93792838,59153910,1],p [d,h,i,b,f,y,fx,bM,fr,fs,e7,bP,bH,fk,r] [8097570,55277427,136481205,239747835,et,f3,5325955,54265983,3703833,495279,6427875,-117413191,dd,N,3],p [d,h,j,b,f,e,c,V,w,bM,fr,fs,e7,hn,r] [b1,192011056,277892638,122419951,77580069,dA,dw,155159438,74823878,36177322,b8,b9,ba,N,2],p [d,j,i,b,f,e,c,V,bM,g4,g,bL,bk,hz,r] [bf,eU,169697540,bb,b7,bR,bh,92612960,108531966,5325955,b2,b3,b0,dS,6],p [d,b4,h,j,i,f,e,c,bM,eE,O,e9,g9,hG,r] [b1,b8,36851618,eM,399999340,bs,dA,dw,36177322,-37294995,b9,ba,eT,bb,2]]
@[reducible] def c7:List FQ.C:=[p [d,bu,h,l,b,f,g,e,c,x,J,be,gc,fu,j9,o] [25866564,3741504,49683420,40685568,157429912,el,240,120116732968,60000000000,172121548,114655683,114060592,25891595,1437000,e2,12],p [bu,l,b,f,g,e,c,x,dH,J,V,eF,ja,jb,gd,o] [3741504,130929304,157429912,el,240,120112557200,60000000000,167945780,25866564,2696120,4175768,32208780,53859188,1335389,1437000,12],p [d,l,b,f,g,e,c,x,V,w,br,dJ,bq,gh,jp,o] jY,p [d,l,b,f,g,e,c,x,V,w,br,dJ,bq,js,jt,o] jY,p [d,l,b,f,g,e,c,x,V,w,br,dJ,bq,jw,jx,o] jY,p [d,l,b,f,g,e,c,x,V,w,br,dJ,bq,jA,jB,o] jY,p [d,l,b,f,g,e,c,x,V,w,br,dJ,bq,jE,jF,o] jY,p [d,l,bv,gj,b,g,e,c,gk,J,w,br,gl,gm,b5,o] [bW,23195364,10522427,bm,94054650,120,59997147420,bB,24841710,336,bQ,29037672,bA,bF,147419550,6],p [d,l,b,f,g,y,J,V,w,br,gl,gm,bP,bH,fw,o] [bE,dy,bD,bm,60,bz,168,dG,bx,dR,bG,bC,dx,13847145,bS,3],p [d,bu,h,l,b,g,e,c,x,J,bj,fb,br,gN,gP,o] [bZ,bV,12488964,32024716,dD,80,39997821048,du,16283908,5847559,20498948,2036088,dV,es,bX,4],p [d,bu,h,l,b,g,e,c,x,J,bj,fb,br,gd,gR,o] [bZ,bV,12488964,32024716,dD,80,39997821048,du,16283908,8531920,20498948,2036088,dV,bX,es,4],p [b4,W,h,j,i,bT,b,f,e,c,bK,bc,h7,fS,fT,r] [dC,dF,92129045,dW,286314688,N,356841831,eg,dQ,dE,ef,126220459,10655822,ds,N,5],p [b4,W,h,j,i,bT,b,f,e,c,bK,bc,fU,d4,fT,r] [dC,dF,92129045,dW,286314688,N,356841831,eg,dQ,dE,ef,126220459,dv,ds,N,5],p [d,h,j,i,b,f,e,c,bc,w,g,bL,hb,fX,eC,r] [bf,ed,f2,f4,bb,b7,bR,bh,297803662,eh,b2,b3,N,b0,N,6],p [d,h,j,i,b,f,e,c,bc,w,hd,eD,O,fZ,eC,r] l7,p [d,h,j,i,b,f,e,c,bc,w,hf,eD,g0,e7,eC,r] l7,p [j,i,b,f,d1,e,c,bK,V,w,hr,hs,g2,ht,eC,r] [146196960,153068218,234421880,dY,67474183,dh,f3,8097570,12196756,10651910,3703833,495279,22051035,6427875,17054862,3],p [d,W,j,i,f,e,c,bc,V,bJ,fC,A,fq,g,d4,r] [8097570,495279,846606942,319270650,75996172,dh,f3,169737875,56724502,112001929,ej,-112001929,63872953,3703833,6427875,3],p [d,b4,W,j,i,b,f,e,c,bc,V,bJ,A,hw,hx,r] [ef,dC,dF,dW,eX,ej,41574312,dQ,dE,112724509,9454862,N,dK,dv,ds,5],p [d,h,j,i,bT,e,c,bc,bJ,A,g4,g,bL,bk,hy,r] [dc,75267610,206206142,99999660,34421860,bg,d8,150755069,50000005,-84421865,14957970,d7,da,db,106841806,1],p [d,b4,h,i,b,f,y,bc,A,eE,O,e9,bP,ga,bH,r] [ef,dC,92129045,286314688,356841831,eg,dE,112724509,dK,dv,dF,ds,-389979874,dK,60009595,5],p [d,W,h,j,i,b,e,c,bU,A,bj,bM,hQ,g,e9,r] [bf,b3,en,ee,ep,dB,bR,bh,dt,em,df,322836890,-60252195,b2,b0,6],p [d,b4,W,h,j,i,b,e,c,bU,A,bj,bM,hR,d4,r] [bf,b2,b3,en,ee,ep,dB,bR,bh,dt,em,df,322836890,et,b0,6],p [d,b4,W,h,j,i,b,e,c,bU,A,bj,bM,d4,hS,r] [bf,b2,b3,en,ee,ep,dB,bR,bh,dt,em,df,322836890,b0,et,6],p [b4,W,j,i,b,f,e,c,V,bJ,A,ft,e5,bk,hT,r] [dC,dF,dW,eX,ej,41574312,dQ,dE,9454862,N,dK,-126220459,-13495950,ds,dv,5],p [W,j,i,b,f,e,c,V,bJ,A,ft,e5,bk,hU,g,r] [dF,dW,eX,ej,41574312,dQ,dE,9454862,N,dK,-126220459,-13495950,ds,dv,dC,5],p [b4,W,h,j,i,b,e,c,bU,A,bj,ft,e5,bk,hV,r] [b2,b3,en,ee,ep,dB,bR,bh,dt,em,df,306641750,-16195140,b0,et,6],p [b4,W,j,i,b,f,e,c,V,bJ,A,dl,dm,bk,hW,r] [dC,dF,dW,eX,ej,41574312,dQ,dE,9454862,N,dK,-121721809,4498650,ds,dv,5],p [h,j,i,b,f,dp,bJ,A,dl,dm,bk,ea,g,bL,e6,r] [31645009,1229949217,858944064,825783367,184732531,60009595,244742126,-304751721,-365165427,ef,32139375,64106841,18519165,2476395,2250007500,15],p [i,b,y,c,A,dl,dm,bk,ea,g,bL,j1,fH,gh,b5,r] [25693460,dB,dh,dd,196734450,491204106,b1,b0,-60252195,b2,b3,183886670,12847780,268745964,524219988,6],p [h,i,b,y,A,bj,dl,dm,bk,ea,g,bL,bP,ga,bH,r] [ed,286314338,dB,bh,dt,286316438,312040130,b1,b0,-60252195,b2,b3,-868818862,dt,df,6],p [l,y,c,bU,bJ,A,dl,dm,bk,ea,g,bL,j2,b5,j3,r] [92247088,dh,dd,83148624,df,177434358,120009426,b1,b0,-24246438,b2,b3,14868428,289583600,455977032,6],p [j,i,b,f,y,c,V,A,dl,dm,bk,ea,g,bL,j6,r] [887396080,192011056,20836044,179163976,bg,bl,166316196,-203167814,-373757226,1799460,ba,69497923,b8,b9,dS,2],p [b4,W,h,j,i,b,e,c,bU,A,bj,dl,dm,bk,j7,r] [b2,b3,en,ee,ep,dB,bR,bh,dt,em,df,312040130,b1,b0,et,6],p [b4,W,h,j,b,f,e,c,bK,V,bU,bJ,A,j8,bk,r] [3703833,495279,170389685,144238347,191618859,12123219,dh,f3,745925,184610181,dv,48128976,15977865,7351645,6427875,3]]
@[reducible] def c8:List FQ.C:=[p [d,bu,h,l,b,f,g,e,c,x,dn,J,be,fu,fv,gb,o] [10777735,1558960,20701425,34094709,59881667,18497208,100,50060066996,eW,31718404,17142389,14128518,24668728,598750,7291005,17142389,5],p [d,bu,h,l,b,f,g,e,c,x,dn,J,be,gc,fu,gb,o] [43110940,6235840,82805700,eQ,eV,79821636,400,eS,eL,86043988,e2,40473861,75343696,7291005,2395000,e2,20],p [d,h,l,b,f,g,e,c,x,J,be,w,O,je,jf,bw,o] [bE,12420855,10171392,bD,bm,60,eZ,bz,dz,14164152,28515148,bx,bG,ec,bC,ec,3],p [d,h,l,b,f,g,e,c,x,J,be,w,jj,dJ,jk,bw,o] [bE,12420855,10171392,bD,bm,60,eZ,bz,dz,8150408,28515148,bx,ec,bG,bC,ec,3],p [d,h,i,b,f,g,e,c,J,be,w,d6,dq,bq,bw,jn,o] [bW,dP,e1,dg,d9,120,bY,bB,dX,dU,bQ,bA,dZ,bF,e0,dM,6],p [d,h,i,b,f,g,e,c,be,w,d6,dq,bq,bw,jq,jr,o] jX,p [d,h,i,b,f,g,e,c,be,w,d6,dq,bq,bw,ju,jv,o] jX,p [d,h,i,b,f,g,e,c,be,w,d6,dq,bq,bw,jy,jz,o] jX,p [d,h,i,b,f,g,e,c,be,w,d6,dq,bq,bw,jC,jD,o] jX,p [d,h,i,b,f,g,e,c,be,w,d6,dq,bq,bw,jG,jH,o] jX,p [d,h,l,b,f,g,e,c,x,be,w,d6,dq,bq,bw,jJ,o] [bE,11889031,10703216,bD,bm,60,eZ,bz,dz,27451500,bx,bG,9557208,bC,dL,531824,3],p [h,l,b,f,g,e,c,x,dH,J,w,d6,fy,e4,bw,gr,o] [12420855,10171392,bD,bm,60,eZ,bz,dz,bE,4217971,bx,bG,2874309,bC,ec,8026870,3],p [h,l,b,f,g,d1,e,c,J,w,f7,fy,e4,eu,f8,e5,o] [24838113,63376768,dg,d9,120,3597,bY,bB,7186236,bQ,dz,5748618,bF,bA,3592500,-12933282,6],p [l,bv,gj,b,g,e,c,gk,dH,J,w,e4,bw,eu,f9,b5,o] [16010364,3337427,bm,94054650,120,59997147420,bB,24841710,bW,1572,bQ,bF,3592500,bA,-5748618,147419550,6],p [l,b,f,g,y,dH,J,V,w,e4,eu,f8,f9,bP,bH,fw,o] [dy,bD,bm,60,bz,bE,786,dG,bx,bC,bG,1796250,-2874309,dx,13847145,bS,3],p [h,l,b,f,g,d1,e,c,dH,J,w,f7,e4,eu,f8,fz,o] [24838113,63376768,dg,d9,120,3597,bY,bB,7184664,11498808,bQ,dz,bF,bA,3592500,5748618,6],p [d,j,f,g,e,c,dp,d5,eb,V,bJ,fC,A,gy,O,gz,o] [25866564,172979058,29582828,240,119953173678,60000000000,2854086,30663402,106159300,29579816,79263236,152382706,-82117322,37747949,3741504,1437000,12],p [d,bu,h,l,b,f,g,e,c,x,dn,J,be,d2,gA,gB,o] [43110940,6235840,82805700,eQ,eV,79821636,400,eS,eL,86043988,e2,1615817,75343696,-86067968,dN,2395000,20],p [d,h,l,b,f,g,e,c,x,dp,d5,eb,A,gC,O,gf,o] [43110940,82805700,eQ,eV,79821636,400,eS,eL,86043988,e2,22077644,75343696,-86067968,dN,6235840,2395000,20],p [d,bu,h,l,b,f,g,e,c,x,dn,J,be,d2,gD,gE,o] [43110940,6235840,82805700,eQ,eV,79821636,400,eS,eL,86043988,e2,1327791,75343696,-86067968,dN,2395000,20],p [d,h,l,b,g,x,J,fD,d2,bj,fb,br,fc,O,fd,e6,o] [bZ,12488964,32024716,dD,80,18462860,99366,1089476,3268428,19954210,1491350,dV,eJ,bV,bX,du,4],p [d,l,bT,b,g,y,c,d5,bU,A,fE,fF,O,fG,fH,b5,o] [25866564,65122324,30951824,188109300,240,bY,27694290,298098,36653284,85523096,82508400,-16675083,3741504,1437000,6515068,288324032,12],p [d,h,l,b,g,y,J,d2,bj,br,fc,O,fd,bP,gF,bH,o] [bZ,16561140,36096892,dD,80,du,99366,4072176,26607212,dV,eJ,bV,bX,-8149148,4072176,18462860,4],p [d,h,l,bT,b,g,y,c,d5,bU,A,fE,fF,O,fG,b5,o] [bZ,3257534,22793286,9231430,dD,80,19990768570,9231430,99366,13303606,el,dV,eJ,bV,bX,98279700,4],p [d,l,b,g,y,c,J,V,fD,d2,br,fc,O,fd,gL,gM,o] [bZ,37996488,dD,80,19990768570,9231430,99366,79818964,22535036,49142248,dV,eJ,bV,bX,18462860,18460736,4],p [bu,h,l,b,f,g,e,c,x,dn,J,d2,bj,gS,e5,fg,o] [623584,8280570,16195659,25793189,es,40,20012266412,eK,5372662,5375060,8703396,-5375060,4039671,-5381990,-4311094,239500,2],p [bu,h,l,b,f,g,e,c,x,dn,dH,J,d2,bj,f9,fg,o] [623584,8280570,16195659,25793189,es,40,20012266412,eK,5372662,5375060,4311094,9774292,-5375060,4039671,-5381990,239500,2],p [bu,h,l,b,f,g,e,c,x,dn,J,d2,bj,gT,fz,fg,o] [623584,8280570,16195659,25793189,es,40,20012266412,eK,5372662,5375060,19467376,-5375060,4039671,1070896,4311094,239500,2],p [d,h,j,i,bT,b,f,e,c,bc,w,g,bL,ha,fX,eB,r] [53983800,f1,eR,eN,de,eP,f5,f6,eY,450898036,f0,24692220,3301860,N,42852500,N,20],p [d,h,j,i,bT,b,f,e,c,bc,w,hc,eD,O,fZ,eB,r] jZ,p [d,h,j,i,bT,b,f,e,c,bc,w,he,eD,g0,e7,eB,r] jZ,p [h,j,i,bT,b,f,e,c,bK,w,g,bL,hp,g2,hq,eB,r] [f1,eR,eN,de,eP,f5,f6,eY,53983800,f0,8813313,3301860,15878907,504881836,42852500,N,20],p [d,b4,h,b,f,e,c,hE,A,bM,eE,O,e9,g9,hF,b5,r] [dc,d7,18425809,99999835,175,bg,d8,65577625,65577625,149243911,-10041945,da,db,143157344,65577625,93792838,1],p [d,b4,h,b,f,e,c,hH,A,bM,eE,O,e9,hJ,hK,b5,r] [dc,d7,18425809,99999835,175,bg,d8,6001047,-6001047,6086567,7852723,da,db,6001047,71578672,93792838,1]]
@[reducible] def c9:List FQ.C:=[p [d,h,l,b,f,g,e,c,x,dp,d5,eb,w,O,jc,jd,eG,o] [10777735,20701425,38469312,58423466,19955409,100,50062983398,eW,21510997,bS,7469176,18835924,dN,1558960,er,598750,er,5],p [d,h,l,b,f,g,e,c,x,dp,d5,eb,w,jg,jh,gf,eG,o] [10777735,20701425,38469312,58423466,19955409,100,50062983398,eW,21510997,bS,9997848,18835924,dN,er,1558960,598750,er,5],p [d,h,l,b,f,g,e,c,x,dp,d5,eb,w,gg,jl,jm,eG,o] [10777735,20701425,38469312,58423466,19955409,100,50062983398,eW,21510997,bS,9408600,18835924,dN,1558960,3820288,598750,er,5],p [h,l,b,f,g,e,c,x,dp,gn,d5,fx,f7,gg,gp,gq,eG,o] [24841710,42859149,77379567,16675083,120,60059710548,bB,21845814,21853008,bW,36088218,5948947,6612304,bA,27601626,bF,5463252,6]]
end _FNZ159a1
private def _a:=FQ.e2 (by decide +kernel:FQ.allOk 2 _FNZ159a1.c0=true)
private def _b:=FQ.e4 (by decide +kernel:FQ.allOk 4 _FNZ159a1.c1=true)
private def _c:=FQ.e6 (by decide +kernel:FQ.allOk 6 _FNZ159a1.c2=true)
private def _d:=FQ.e8 (by decide +kernel:FQ.allOk 8 _FNZ159a1.c3=true)
private def _e:=FQ.e9 (by decide +kernel:FQ.allOk 9 _FNZ159a1.c4=true)
private def _f:=FQ.u13 (by decide +kernel:FQ.allOk 13 _FNZ159a1.c5=true)
private def _g:=FQ.u14 (by decide +kernel:FQ.allOk 14 _FNZ159a1.c6=true)
private def _h:=FQ.u15 (by decide +kernel:FQ.allOk 15 _FNZ159a1.c7=true)
private def _j:=FQ.u16 (by decide +kernel:FQ.allOk 16 _FNZ159a1.c8=true)
private def _k:=FQ.u17 (by decide +kernel:FQ.allOk 17 _FNZ159a1.c9=true)
end _FQCerts
section ProofsStableP3263
section UnitStationaryF128Bound65
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDdu {P:ℤ} (hp0:128<=P):Rules53 .f P ⟨31351801,15676026,-24569925,5558361,6727201,-4140335,-2111486,0,2155547,50,0,5000000000,-4839612,20,311792,0,119750⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact _f 0 h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz kz l0 y0
  ·exact _g 0 h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut hmin ezr erz t0 y0
  ·have tf:4*(k-r+w)<= -H:=by omega
   rcases h.neg hz with q0|⟨q0,q6⟩
   ·exact _g 1 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut hmin tf kwz y0 q0
   ·exact _g 2 h.q.hc h.q.hL h.b0 h.bi h.cz un ut uv hmin ez kz tf y0 q6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,q3⟩|⟨q4,q3⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·exact _j 0 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg q3 q0 q1
    ·exact _h 0 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg q4 q3 q1
   ·rcases more (by omega) with q1|q1
    ·exact _j 1 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg q4 q3 q1
    ·exact _h 0 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg q4 q3 q1
  ·exact _h 1 h.q.hL h.q.hi h.bi h.so h.cz un ut uv cm hmin ie gr her q4 q3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m4:=h.q.he.2;have m6:=h.q.hv.2;have m7:=h.q.hc;have m9:=h.q.hi;have x6:=h.cz;have x7:=h.bi;have x9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain q2|q2:=h.step hg
  ·specialize eqn q2
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact _k 0 m7 m4 m9 x7 x9 x6 un ut uv av hmin hg hk hL wax0 wax1 q0
    ·exact _j 2 m7 m4 m9 x7 x9 x6 un ut uv hmin hg hk hL wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact _k 1 m7 m4 m9 x7 x9 x6 un ut uv av hmin hg hk wax0 wax1 wax3 q0
    ·exact _j 3 m7 m4 m9 x7 x9 x6 un ut uv hmin hg hk wax0 wax1 wax3 q0
   ·rcases nu with q0|q0
    ·exact _k 2 m7 m4 m9 x7 x9 x6 un ut uv av hmin hg hk lmu wax0 wax3 q0
    ·obtain q1|q1:=h.byR74 31
     ·exact _j 4 m7 m4 m6 x7 x9 x6 un ut hmin hg hk lmu wax0 wax3 q0 q1
     ·obtain q5|q5:=h.byH74 8
      ·exact _h 2 m7 m9 x7 x9 x6 un ut uv ie hk q2 wax1 wax3 q1 q5
      ·obtain q9|q9:=h.byR74 35
       ·exact _j 5 m7 m4 m6 x7 x9 x6 un ut hg hk lmu wax0 wax3 q0 q5 q9
       ·obtain y5|y5:=h.byH74 9
        ·exact _h 3 m7 m9 x7 x9 x6 un ut uv ie hk q2 wax1 wax3 q9 y5
        ·obtain o2|o2:=h.byR74 39
         ·exact _j 6 m7 m4 m6 x7 x9 x6 un ut hg hk lmu wax0 wax3 q0 y5 o2
         ·obtain o9|o9:=h.byH74 10
          ·exact _h 4 m7 m9 x7 x9 x6 un ut uv ie hk q2 wax1 wax3 o2 o9
          ·obtain t1|t1:=h.byR74 43
           ·exact _j 7 m7 m4 m6 x7 x9 x6 un ut hg hk lmu wax0 wax3 q0 o9 t1
           ·obtain t2|t2:=h.byH74 11
            ·exact _h 5 m7 m9 x7 x9 x6 un ut uv ie hk q2 wax1 wax3 t1 t2
            ·obtain t3|t3:=h.byR74 47
             ·exact _j 8 m7 m4 m6 x7 x9 x6 un ut hg hk lmu wax0 wax3 q0 t2 t3
             ·obtain t4|t4:=h.byH74 12
              ·exact _h 6 m7 m9 x7 x9 x6 un ut uv ie hk q2 wax1 wax3 t3 t4
              ·obtain t5|t5:=h.byR74 51
               ·exact _j 9 m7 m4 m6 x7 x9 x6 un ut hg hk lmu wax0 wax3 q0 t4 t5
               ·exact _j 10 m7 m4 m9 x7 x9 x6 un ut uv hg hk lmu wax0 wax3 q0 t5
   ·rcases h.vCases with q0|⟨q0,q6,q7,y4,t6,t7⟩
    ·exact _h 7 m7 m9 h.q.hr h.q.hs x7 x6 un ut ue hmin hk q2 wax0 wax2 q0
    ·have vr:=hv q0
     obtain q1|q1:=h.byR74 0
     ·exact _a 0 m4 vr q1
     ·exact _h 8 m7 m9 x7 x9 x6 h.pay.pole.1 hmin ie hk q2 wax0 wax2 q0 t7 q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with q0|q0
   ·exact _k 3 m4 m9 x7 x9 x6 un ut uv av cm hmin hs rv lmu q2 y q0
   ·rcases uca nuq with q1|⟨q1,y3⟩
    ·exact _j 11 m4 m9 x7 x9 x6 un ut uv cm hmin hk lmu q2 y q0 q1
    ·rcases h.bucket hg with q5|⟨q5,y1⟩|⟨q5,y1⟩|⟨q5,y1⟩
     ·exact _a 1 hmin q2 q5
     ·exact _j 12 m4 m9 x7 x9 x6 re un ut hmin hk rv q2 y q1 y3 y1
     ·rcases h.vCases with q9|⟨q9,o5,t9,w0,w1,o6⟩
      ·exact _j 13 m9 h.q.hr h.q.hs x7 x6 un ut ue cm hmin hk y q0 q1 q5 q9
      ·have vr:=hv q9
       obtain y5|y5:=h.byR74 0
       ·exact _a 0 m4 vr y5
       ·exact _j 14 m9 x7 x9 x6 h.pay.pole.1 cm hmin ie hk y q1 y3 q5 q9 o6 y5
     ·exact _j 15 m4 m9 x7 x9 x6 re un ut cm hmin hk rv y q1 y3 y1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w9:=h.pay.pole.1;have m4:=h.q.he.2;have m7:=h.q.hc;have m8:=h.q.hL;have m9:=h.q.hi;have x6:=h.cz;have x7:=h.bi;have x9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,y2⟩|⟨q2,y2⟩|⟨q2,y2⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _e 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 x9 hmin hg hw high.eq wax0
   ·exact _e 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 x9 hmin hg hw high.eq wax0
   ·exact _j 16 m7 h.q.hv.1 x9 x6 un ut av hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact _j 17 m7 m8 m4 m9 x7 x9 x6 un ut uv av hmin hg high.eq wax0 wax1
   ·exact _j 18 m7 m4 m9 x7 x9 x6 un ut uv av hmin hg high.eq wax0 wax1 wax3
   ·exact _j 19 m7 m8 m4 m9 x7 x9 x6 un ut uv av hmin hg high.eq wax0 wax2
   ·rcases h.ubv high with ⟨q0,q6⟩|⟨q0,q6,q7,y4⟩|⟨q0,q6,q7,y4⟩|⟨q0,q6,q7,y4,t6⟩|⟨q0,q6,q7,y4,t6⟩
    ·exact _j 20 m7 m4 m9 x7 x6 uv hmin lm high.eq high.w2 high.w5 q2 wax0 wax1 wax2 q0
    ·rcases h.vCases with q1|⟨q1,y3,o0,o3,o7,o8⟩
     ·exact _j 21 m7 m9 h.q.ha x7 x6 w9 ut hmin lm high.eq q2 wax0 wax1 wax2 q7 q1
     ·exact _j 22 m7 m4 m9 x7 x6 w9 hmin high.eq high.w2 q2 wax0 wax1 wax2 q1 y3 o8
    ·rcases h.vCases with q1|⟨q1,y3,o0,o3,o7,o8⟩
     ·exact _j 23 m7 m4 m9 h.q.ha x7 x6 w9 ut hmin lm high.eq q2 wax0 wax1 wax2 q1
     ·exact _c 0 m4 m9 high.w2 q7 q1 y3
    ·exact _j 24 m7 m9 x7 x6 w9 ut hmin ie lm high.eq q2 wax0 wax1 wax2 q6 q7
    ·exact _j 24 m7 m9 x7 x6 w9 ut hmin ie lm high.eq q2 wax0 wax1 wax2 q6 q7
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact _h 9 m7 m8 m4 m9 x7 x6 un ut uv hmin high.w2 high.w5 q2 wax0 y7
    ·exact _h 10 m7 m8 m4 m9 x7 x6 un ut uv hmin high.w2 high.w5 q2 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact _j 25 m8 m4 m9 x7 x9 x6 un ut uv av hmin high.eq high.w2 q2 y2 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact _j 26 m8 m4 m9 x7 x9 x6 un ut uv av cm hmin high.eq high.w2 q2 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact _j 27 m8 m4 m9 x7 x9 x6 un ut uv av hmin high.eq high.w2 q2 y2 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitStationaryF128Bound65
section UnitStableP3263
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDd6:Rules53 .p 32 ⟨100000360,350,-93793538,40168130,37411939,-18425859,-25410020,0,2699190,50,0,150000500,-18088661,0,1234611,165093,2142625⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w9:=h.pay.pole.1;have m3:=h.q.he.1;have m5:=h.q.hv.1;have m6:=h.q.hv.2;have m7:=h.q.hc;have m8:=h.q.hL;have m9:=h.q.hi;have x1:=h.q.hr;have x3:=h.q.hX;have x7:=h.bi;have x9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q4,q3,q8,y8⟩|⟨q4,q3,q8,y8,y9⟩|⟨q4,q3⟩|⟨q4,q3,q8⟩|⟨q4,q3⟩|⟨q4,q3,q8⟩|⟨q4,q3,q8⟩|⟨q4,q3⟩
  ·rcases h.ucJ with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,q7,y4⟩|⟨q0,q6,q7,y4⟩|⟨q0,q6,q7,y4⟩|⟨q0,q6,q7,y4⟩|⟨q0,q6,q7,y4⟩
   ·exact _f 1 m7 m5 m6 x1 x7 x9 re ezr q4 q3 q8 y8 q0
   ·obtain q1|q1:=step53 k (-1)
    ·exact _f 2 m7 m5 m6 x1 x9 w9 ut ez q4 q3 q8 y8 q1
    ·rcases h.vCases with q5|⟨q5,y1,y6,o1,t8,o4⟩
     ·obtain q9|q9:=step53 r 0
      ·exact _f 3 m7 m9 x7 w9 re ut q4 q3 q8 y8 q1 q5 q9
      ·exact _f 4 m7 x7 w9 ut ez erz q4 q3 q8 y8 q1 q5 q9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      exact _g 3 m7 m9 x7 w9 q4 q3 q8 y8 q6 q5 y1 o4 ve vr
   ·exact _g 4 m7 m5 m6 x7 x9 w9 ut ez q4 q3 q8 y8 q6 q7
   ·exact _g 4 m7 m5 m6 x7 x9 w9 ut ez q4 q3 q8 y8 q6 q7
   ·exact _g 4 m7 m5 m6 x7 x9 w9 ut ez q4 q3 q8 y8 q6 q7
   ·exact _g 4 m7 m5 m6 x7 x9 w9 ut ez q4 q3 q8 y8 q6 q7
   ·exact _g 4 m7 m5 m6 x7 x9 w9 ut ez q4 q3 q8 y8 q6 q7
  ·rcases h.ucJ with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,q7,y4⟩|⟨q0,q6,q7,y4⟩|⟨q0,q6,q7,y4⟩|⟨q0,q6,q7,y4⟩|⟨q0,q6,q7,y4⟩
   ·exact _f 5 m7 m5 m6 x1 x7 x9 re ezr q4 q3 q8 y9 q0
   ·obtain q1|q1:=step53 k (-1)
    ·exact _f 6 m7 m5 m6 x1 x9 w9 ut ez q4 q3 q8 y9 q1
    ·rcases h.vCases with q5|⟨q5,y1,y6,o1,t8,o4⟩
     ·obtain q9|q9:=step53 r 0
      ·exact _f 7 m7 m9 x7 w9 re ut q4 q3 q8 y9 q1 q5 q9
      ·exact _f 8 m7 x7 w9 ut ez erz q4 q3 q8 y9 q1 q5 q9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      exact _g 5 m7 m9 x7 w9 q4 q3 q8 y9 q6 q5 y1 o4 ve vr
   ·exact _g 6 m7 m5 m6 x7 x9 w9 ut ez q4 q3 q8 y9 q6 q7
   ·exact _g 6 m7 m5 m6 x7 x9 w9 ut ez q4 q3 q8 y9 q6 q7
   ·exact _g 6 m7 m5 m6 x7 x9 w9 ut ez q4 q3 q8 y9 q6 q7
   ·exact _g 6 m7 m5 m6 x7 x9 w9 ut ez q4 q3 q8 y9 q6 q7
   ·exact _g 6 m7 m5 m6 x7 x9 w9 ut ez q4 q3 q8 y9 q6 q7
  ·exact _f 9 m7 m8 x3 m3 m5 m6 x1 x7 un ut erz q4 q3
  ·exact _f 10 m7 m8 x3 m3 m5 m6 x1 x7 un ut erz q4 q8
  ·exact _f 11 m7 m8 x3 m3 m5 m6 x1 x7 un ut erz q4 q3
  ·exact _f 12 m7 m8 m5 m6 x7 un ut ez kz kwz q4 q3 q8
  ·exact _f 13 m7 m8 x3 m5 m6 x7 un ut ez kz kwz q4 q8
  ·obtain q0|q0:=h.byR74 7
   ·exact _c 1 m5 ez kwz q4 q0
   ·obtain q1|q1:=ubV hb0 (by decide) (-3)
    ·exact _f 14 m7 m8 x3 m5 m6 x7 x9 un ut ez kwz q3 q1
    ·rcases h.ucJ with ⟨q5,y1⟩|⟨q5,y1⟩|⟨q5,y1,y6,o1⟩|⟨q5,y1,y6,o1⟩|⟨q5,y1,y6,o1⟩|⟨q5,y1,y6,o1⟩|⟨q5,y1,y6,o1⟩
     ·exact _f 15 m7 m8 x3 m3 m5 x7 x9 uk ez q3 q0 q1 q5
     ·obtain q9|q9:=step53 k (-1)
      ·exact _f 16 m7 m8 x3 m3 m5 x9 w9 ut ez q3 q0 q1 q9
      ·rcases h.vCases with y5|⟨y5,w4,w6,w7,w8,w3⟩
       ·obtain o2|o2:=step53 w 0
        ·exact _f 17 m7 m8 x3 m3 m9 x7 w9 ut q3 q0 q9 y5 o2
        ·exact _f 18 m7 m8 x3 x7 x9 w9 ut ez q4 q3 q9 y5 o2
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
        exact _f 19 m7 m8 x3 m6 x7 w9 kz q4 q3 q0 y5 w3 ve
     ·exact _g 7 m7 m8 x3 m5 m6 x7 x9 w9 ut ez q4 q3 y1 y6
     ·exact _g 7 m7 m8 x3 m5 m6 x7 x9 w9 ut ez q4 q3 y1 y6
     ·exact _g 7 m7 m8 x3 m5 m6 x7 x9 w9 ut ez q4 q3 y1 y6
     ·exact _g 7 m7 m8 x3 m5 m6 x7 x9 w9 ut ez q4 q3 y1 y6
     ·exact _g 7 m7 m8 x3 m5 m6 x7 x9 w9 ut ez q4 q3 y1 y6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m4:=h.q.he.2;have m5:=h.q.hv.1;have m6:=h.q.hv.2;have m8:=h.q.hL;have x3:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨q4,q3⟩|⟨q4,q3,q8⟩|⟨q4,q3,q8⟩|⟨q4,q3⟩
  ·rcases hf with q0|q0
   ·exact _g 8 m8 x3 m4 m5 m6 h.q.hK h.bi h.so un ut cm hg q3 q0
   ·exact _h 11 m8 x3 m4 m5 m6 h.q.ha h.bi h.so un ut cm hg q4 q3 q0
  ·rcases hf with q0|q0
   ·exact _g 9 m8 x3 m4 m5 m6 h.bi h.so un ut cm hg q3 q8 q0
   ·exact _h 12 m8 x3 m4 m5 m6 h.q.ha h.bi h.so un ut cm hg q3 q8 q0
  ·rcases h.vCases with q0|⟨q0,q6,q7,y4,t6,t7⟩
   ·exact _g 10 x3 m4 m6 h.bi un ut cm ef gr hw q4 q3 q8 q0
   ·exact _g 11 x3 m6 h.bi h.so h.pay.pole.1 cm ie gr her q4 q3 q8 q0 t7
  ·exact _g 12 m8 x3 m4 m6 h.bi un ut uv cm ef gr hw q4 q3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m4:=h.q.he.2;have m5:=h.q.hv.1;have m6:=h.q.hv.2;have m7:=h.q.hc;have x7:=h.bi;have x9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain q2|q2:=h.step hg
  ·specialize eqn q2
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact _j 28 m7 m4 m5 m6 h.q.ha x7 x9 un ut hg hk hL hX wax0 wax1 q0
    ·exact _h 13 m7 m4 m5 m6 x7 x9 un ut hg hk hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact _j 29 m7 m4 m5 m6 h.q.ha x7 x9 un ut hg hk wax0 wax1 wax2 wax3 q0
    ·exact _h 14 m7 m4 m5 m6 x7 x9 un ut hg hk wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact _j 30 m7 m4 m5 m6 h.q.ha x7 x9 un ut hg hk wax0 wax1 wax2 wax3 q0
    ·exact _h 15 m7 m4 m5 m6 x7 x9 un ut hg hk wax0 wax1 wax2 wax3 q0
   ·obtain q0|q0:=step53 w 1
    ·rcases h.vCases with q1|⟨q1,y3,o0,o3,o7,o8⟩
     ·obtain q5|q5:=step53 k (-1)
      ·exact _c 2 m5 h.q.hs re ie hk q0 q5
      ·exact _g 13 m7 x7 x9 re un ut hk q2 wax0 wax1 wax2 q0 q1 q5
     ·have vr:=hv q1
      exact _g 14 m7 m4 m6 x7 x9 h.pay.pole.1 hs q2 wax0 wax1 wax2 q1 o8 vr
    ·exact _g 15 m7 m4 m5 x7 x9 un ut ie hk q2 wax0 wax1 wax2 q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with q0|q0
   ·exact _j 31 m4 m5 m6 h.q.ha x7 x9 un ut cm hk hL hX lmu q2 y q0
   ·exact _h 16 m5 m6 x7 x9 re un ut cm ie hk lmu xmu q2 y q0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w9:=h.pay.pole.1;have m4:=h.q.he.2;have m5:=h.q.hv.1;have m6:=h.q.hv.2;have m7:=h.q.hc;have m8:=h.q.hL;have x2:=h.q.ha;have x3:=h.q.hX;have x7:=h.bi;have x9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,y2⟩|⟨q2,y2⟩|⟨q2,y2⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _d 0 m5 m6 x2 h.b0 x9 hg hw high.eq wax0
   ·exact _d 1 m5 m6 x2 h.b0 x9 hg hw high.eq wax0
   ·exact _h 17 m7 x3 m5 m6 x9 un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact _h 18 m7 m8 x3 m5 m6 x7 x9 un ut hg ie la high.eq wax0 wax1
   ·obtain q0|q0:=h.byR74 12
    ·exact _h 19 m7 m4 m5 m6 x2 un ut hg la high.eq wax0 wax1 wax2 wax3 q0
    ·exact _g 16 m7 m5 m6 x7 x9 un ut ie q2 wax0 wax1 wax2 wax3 q0
   ·obtain q0|q0:=step53 r 22
    ·obtain q1|q1:=h.byR74 10
     ·exact _e 2 m4 m5 m6 x2 h.b0 x9 hg high.eq wax0 q1
     ·exact _e 3 m5 x2 h.b0 x9 hg ie high.eq wax0 q0 q1
    ·obtain q1|q1:=ubS (ubj a) (by decide) 0
     ·rcases h.vCases with q5|⟨q5,y1,y6,o1,t8,o4⟩
      ·exact _j 32 m7 m8 m4 x7 x9 un ut ay high.eq q2 wax0 wax1 wax2 q0 q1 q5
      ·exact _h 20 m7 m8 m4 m6 x7 x9 w9 hg high.eq wax0 wax1 wax2 q5 y1 o4
     ·obtain q5|q5:=step53 k 20
      ·exact _g 17 m7 m8 m4 m5 m6 x9 un ut q2 wax0 wax1 wax2 q0 q5
      ·rcases h.vCases with q9|⟨q9,o5,t9,w0,w1,o6⟩
       ·exact _j 33 m7 m8 m4 x7 x9 un ut ya high.eq q2 wax0 wax1 wax2 q1 q5 q9
       ·exact _a 2 ya q1 o5
   ·exact _h 21 m7 x3 m4 m5 m6 x7 un ut lm high.eq high.w2 q2 wax0 wax1 wax2
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _h 22 m7 m8 x3 m4 m5 m6 x7 un ut lm high.eq high.w2 q2 wax0 wax1
    ·exact _h 23 m7 m8 x3 m4 m5 m6 x7 un ut lm high.eq high.w2 q2 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 q2 with q0|⟨q0,q6⟩|q0
   ·exact _h 24 m8 x3 m5 m6 x7 x9 un ut ie la high.eq q2 y2 y q0
   ·exact _h 25 x3 m5 m6 x7 x9 un ut ie la high.eq q2 y2 y q0 q6
   ·exact _h 26 m8 x3 m4 m5 m6 x7 un ut lm high.eq high.w2 q2 y2 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 q2 with q0|⟨q0,q6,q7⟩|q0
   ·exact _h 27 m8 x3 m5 m6 x7 x9 un ut ie la high.eq q2 y2 y q0
   ·rcases h.ubv high with ⟨q1,y3⟩|⟨q1,y3,o0,o3⟩|⟨q1,y3,o0,o3⟩|⟨q1,y3,o0,o3,o7⟩|⟨q1,y3,o0,o3,o7⟩
    ·exact _h 28 m4 m5 m6 x7 x9 av la high.eq q2 y2 y q0 q6 q7 q1
    ·obtain q5|q5:=h.byR74 31
     ·exact _c 3 m4 m5 m6 x2 lm q2 q5
     ·rcases h.vCases with q9|⟨q9,o5,t9,w0,w1,o6⟩
      ·exact _h 29 m6 x7 w9 ut high.eq q2 y2 y q0 q6 q7 y3 o0 q5 q9
      ·exact _h 30 m4 m6 x7 w9 high.eq high.w2 q2 y2 y q0 q6 q7 q9 o5 o6
    ·rcases h.vCases with q5|⟨q5,y1,y6,o1,t8,o4⟩
     ·obtain q9|q9:=step53 b 0
      ·exact _h 31 h.q.hi w9 ut lm la high.eq q2 y2 y q0 q6 q7 y3 q5 q9
      ·exact _b 0 m4 x7 y3 q5 q9
     ·exact _c 0 m4 h.q.hi high.w2 o0 q5 y1
    ·exact _h 32 m5 m6 x7 x9 w9 ut ie high.eq q2 y2 y q0 q6 q7 y3
    ·exact _h 32 m5 m6 x7 x9 w9 ut ie high.eq q2 y2 y q0 q6 q7 y3
   ·exact _h 33 m8 x3 m4 m5 m6 x7 un ut lm high.eq high.w2 q2 y2 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact _h 34 m8 x3 m4 m5 x7 x9 un ut cm ie lm la high.eq y2 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitStableP3263
end ProofsStableP3263

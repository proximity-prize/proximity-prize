import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section ProofsStableE12863
namespace ProximityPrize.SubmissionBinaryLower
namespace _F901_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def gB:=a (a (a (a (a (a (a (a (m 2278871317 (s v0 v1)) (m 1039323764 v1)) (m (-1175189937) v2)) (m 543944485 v3)) (m 415837544 (s v4 v5))) (m (-959781429) v6)) (m (-547214650) (s v7 v5))) (m 92465117 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 134647870 v11)
def gC:=a (a (a (a (a (a (a (a (m 324969157 (s v0 v1)) (m 162472158 v1)) (m (-250649348) v2)) (m 71175335 v3)) (m 54149939 (s v4 v5))) (m (-125324674) v6)) (m (-71690598) (s v7 v5))) (m 10785068 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 18049058 v11)
def gD:=a (a (a (a (a (a (a (a (m 120618320 (s v0 v1)) (m 10299356 v1)) (m (-104591076) v2)) (m 50107067 v3)) (m 35313432 (s v4 v5))) (m (-11408862) v6)) (m (-48691922) (s v7 v5))) (m 8229337 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 11794156 v11)
def gE:=m 2 (a (s v3 v4) v7)
def gF:=s v4 v6
def gG:=m 20000000500 v10
def gH:=s (a (m 3 v6) v2) (m 2 v0)
def gI:=a z0 z1
def gJ:=s v0 v1
def gK:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def gL:=m 2 (a (k 42) z1)
def gM:=s v3 v4
def gN:=s v2 v3
def gO:=a (s (m 4 v2) (m 3 v0)) v1
def gP:=a (k 2) z1
def gQ:=m 128 (k 2)
def gR:=m 3 (k 128)
def gS:=s v8 v9
def gT:=s v4 v5
def gU:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def gV:=s (a (a (s (m 2 v4) v6) z1) v5) v7
def gW:=m 2 (a (k 44) z1)
def bt:=T (a gD gG) z0
def d:=L z0 v11
def l:=L z0 v2
def x:=L (a v0 v2) z1
def d9:=L z0 v4
def b:=L v1 v0
def h:=L gO (s (m 2 v3) v7)
def o:=L z0 v5
def e:=L z0 gS
def cC:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def b0:=E (a gM v7) z0
def cf:=L (k 2) v10
def g:=L z0 v10
def c:=L (m 2 v5) v10
def bn:=L (a (a v6 v0) v2) z1
def eT:=L v3 (n z1)
def f:=L z0 v0
def dK:=L v6 v4
def cy:=L (a (n z1) z1) v3
def r:=L v2 z0
def fl:=L v4 z0
def t:=L v8 (a z1 gS)
def bF:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def ck:=L v3 (s v8 (m 2 v7))
def fH:=L gI v4
def d8:=L gS (m 2 z0)
def be:=L (m 2 gI) gS
def J:=E v2 z1
def bd:=E v8 z1
def M:=L v5 z0
def ew:=E v6 z0
def ey:=L (k 2) v4
def ez:=L (a (s v8 (m 2 v7)) z1) v3
def ga:=L (a v4 (m 2 v7)) (m 2 v8)
def bV:=L z0 v6
def bW:=L (s (m 2 v7) (m 2 v0)) v8
def dP:=L (k 128) gE
def cA:=L z0 (a (a v3 v7) v0)
def dQ:=L gE (n (k 128))
def y:=T (a (a (a gD (m 50 v6)) gG) (m 113243 v12)) z0
def i:=L v6 z1
def eA:=L (n v0) v3
def q:=L (k 128) v12
def eB:=L gE (m 128 (n z1))
def A:=L z0 v1
def gb:=L (s (s (m 2 v5) v3) (m 6 v0)) (m 4 v2)
def gc:=L v4 v3
def da:=L (a v0 v1) v4
def db:=L v5 z1
def gd:=L v2 (n z1)
def gf:=L (m 128 (a (n z1) z1)) (m 2 (a gN v5))
def dR:=L (a v6 v5) (a v4 v0)
def ba:=L v7 (a v4 v0)
def b8:=L v1 z0
def B:=L (a v0 v2) v6
def gg:=L v7 z1
def dS:=L gI v1
def bp:=L gE (m 128 z0)
def dc:=L z1 v4
def bw:=L gO (s (m 2 v3) v6)
def gh:=L (m 2 (a gM v6)) (m 128 z0)
def gi:=L (a z1 z1) v6
def gj:=L gT (m 2 z0)
def bG:=L (m 2 gI) gF
def cB:=L (m 128 gI) gE
def dT:=L (a v2 (m 3 v5)) v8
def b6:=L (s v12 (k 128)) v11
def I:=G (m 2 (s (m 3 v4) (m 2 v12))) (a (m 3 (s v8 v0)) v6)
def U:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def j:=E v7 (s (a (m 2 v12) v8) v4)
def dU:=L v1 z1
def gk:=L z0 v3
def gl:=L (k 128) v4
def gm:=E v2 (s (a (m 2 v4) v3) v0)
def gn:=L v2 (k 154)
def go:=L gJ (m 2 (k 50))
def dd:=L (a v4 z1) v7
def gp:=L gE (m 128 z1)
def cm:=L (a v0 v2) v5
def gq:=L v6 (k 154)
def gr:=L (m 2 (a (k 50) z1)) gT
def gs:=L (m 128 (a z1 z1)) (m 2 (a gM v6))
def eC:=L v3 (k 76)
def b5:=L gE gQ
def gu:=L v7 (k 154)
def eD:=L (a (k 76) z1) v3
def eE:=L (a (k 154) z1) v7
def D:=E v12 (k 128)
def gv:=E v2 (s (a (m 2 v4) v3) v1)
def gw:=L (m 2 (a gJ v2)) gQ
def gx:=L (a (k 154) z1) v2
def gy:=E v4 (k 128)
def gz:=E v3 z1
def gA:=L (k 4) (s (m 2 v0) v2)
def bH:=E v12 (m 2 (k 128))
def bI:=E v11 v12
def eF:=L gO (s (m 2 v3) v5)
def eG:=L (a v4 z1) v5
def eH:=E v5 (s (a (m 2 v7) v6) v4)
def eI:=L (m 2 (a gM v5)) gQ
def eJ:=E v7 gR
def eK:=L (m 4 (k 128)) v7
def dZ:=L z0 v8
def b4:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ce:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def V:=L (m 128 gP) gE
def bu:=L v3 z1
def b7:=L (a v0 v1) z1
def e0:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def eL:=E v5 gR
def e1:=L gN (m 2 (k 127))
def b1:=E v12 gR
def b2:=L (m 2 v12) (m 3 v11)
def dv:=L (m 2 (a (k 127) z1)) gF
def dw:=L v4 (k 256)
def e2:=L gE (m 128 (k 7))
def dx:=L (a (k 256) z1) v4
def e3:=L (m 128 (a (k 7) z1)) gE
def ct:=L gS v8
def e4:=L v3 (k 255)
def dy:=L gH gK
def eM:=L (a (k 255) z1) v3
def eN:=L gJ v0
def eO:=L (m 2 gI) gJ
def eP:=E v0 z1
def bU:=L (m 4 (k 128)) v11
def cU:=L (k 128) v5
def cu:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def e5:=L gN (m 2 (k 42))
def dz:=L v5 (a z1 (s v5 v6))
def dA:=E v4 (s (a (m 2 v7) v5) v2)
def dB:=L gU (s (a (m 3 v3) v1) (m 2 v0))
def e6:=L gL gN
def e7:=E v7 (k 128)
def dC:=L (s v5 v6) (m 2 z0)
def cV:=L (k 128) v8
def cW:=E v6 (s (a (m 2 v8) v7) v4)
def eQ:=L gV (s (a (m 3 v5) v2) (m 2 v0))
def eR:=L v7 (k 2)
def cv:=L (m 2 (a gM v6)) gQ
def cg:=L (k 2) gH
def bD:=L gL gF
def e8:=L v8 (k 2)
def e9:=L gK gH
def ea:=L gP v8
def eS:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def cX:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def cw:=E v1 z1
def dD:=E v5 z1
def eb:=L (k 128) v6
def ch:=L (a v0 v1) v3
def cY:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def cx:=E v4 (s (a (m 2 v6) v5) v2)
def cZ:=L gU z0
def ec:=L v7 (a z1 (s v7 v8))
def eU:=L (k 128) v9
def dE:=E v6 (s (a (m 2 v9) v7) v4)
def d0:=L gV z0
def eV:=L (s v7 v8) (m 2 z1)
def dF:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def eW:=L gL gM
def dG:=E v6 (k 128)
def eX:=L v2 (k 85)
def dH:=L (m 128 gP) (m 2 (a gN v5))
def eY:=L v4 (a z1 gT)
def eZ:=E v3 (s (a (m 2 v6) v4) v1)
def dI:=L (s (a (a (s (m 2 v1) v3) z1) v2) v4) z0
def f0:=L gT (m 2 z1)
def dJ:=L (a (k 85) z1) v0
def d1:=L (m 2 (a gJ v3)) gQ
def ed:=L gS (m 2 z1)
def f1:=L v3 (k 85)
def d2:=E v3 (s (a (m 2 v5) v4) v1)
def f2:=L v3 (k 173)
def bE:=L (m 5 v7) (a (a (s (a (m 4 v12) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dL:=L gH z1
def ee:=L (m 2 (a z1 z1)) gS
def ef:=L (m 5 v4) (a (a (s (a (m 4 v5) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def d3:=E v5 (k 128)
def f3:=L (a (k 173) z1) v4
def f4:=L gN (m 2 (k 43))
def f5:=L v3 (k 174)
def eg:=L (m 2 (a (k 43) z1)) gF
def f6:=L v7 (k 174)
def f7:=L (a (k 174) z1) v4
def f8:=L v2 (k 89)
def f9:=L (a (k 89) z1) v0
def fa:=L gJ (m 2 (k 44))
def fb:=E v9 (k 128)
def fc:=L (a (k 174) z1) v6
def eh:=L v3 (k 86)
def fd:=L gW gT
def fe:=L (s v7 v8) (m 2 (k 4))
def ff:=L v2 (k 86)
def fg:=L gW gM
def ci:=L gK z0
def fh:=L gW gF
def fi:=G (m 2 (s (m 3 v2) (m 2 v7))) (a (m 3 (s v5 v0)) v3)
def fj:=L (s v7 v8) v7
def fk:=E v9 gR
def fm:=L (m 2 gI) (s v7 v8)
def fo:=L v7 (k 513)
def d4:=E v6 gR
def fp:=L v2 (k 257)
def fq:=L (a (k 513) z1) v4
def fr:=L (a (k 257) z1) v0
def fs:=L gJ (m 2 (k 128))
def ei:=L (m 2 (a (k 128) z1)) gF
def bv:=T (a gC gG) z0
def dM:=L v7 z0
def ej:=L gI v7
def cj:=L gF (m 2 z0)
def dN:=L v2 z1
def ft:=E (a gJ v3) z0
def fu:=L (a (s v4 (m 2 v3)) z1) v0
def fv:=L (a v1 (m 2 v3)) (m 2 v4)
def ek:=L (s v1 v2) (m 2 z0)
def fw:=L (m 2 v2) (a v3 v0)
def w:=T (a (a (a gC (m 107146881 v6)) gG) (m 5026 v12)) z0
def d5:=L (k 4) (s (m 2 v3) v7)
def fx:=L v7 (n z1)
def el:=L (a z1 z1) v3
def em:=L (k 4) (s (m 2 v0) v3)
def fy:=L (m 2 (a gJ v3)) (m 128 z0)
def fz:=L v3 (k 2)
def d6:=L v4 (a v3 v0)
def en:=L v2 (k 2)
def d7:=L (m 128 gI) (m 2 (a gN v4))
def bo:=L (a v2 v5) z1
def cz:=L gP v3
def fA:=L v2 (k 3)
def dO:=L (a (k 3) z1) v3
def eo:=L gF (m 2 z1)
def fB:=L (m 2 (a z1 z1)) gF
def fC:=L v3 (k 4)
def fD:=L (a (k 4) z1) v3
def ep:=L gF (m 2 (k 2))
def fE:=L (m 2 gP) gF
def fF:=L z0 v7
def fG:=L gT (m 2 (k 42))
def er:=L gF (m 2 (k 42))
def fI:=L gL (s v1 v2)
def fJ:=L z0 (s (a (s (m 2 v1) v3) v2) v4)
def fK:=L v0 (k 85)
def fL:=L (m 128 gP) (m 2 (a gJ v3))
def es:=L (a (k 85) z1) v3
def fM:=L v7 (k 171)
def et:=L (a (k 171) z1) v7
def fN:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def fO:=L gI v6
def fP:=L v3 (a z1 gM)
def fQ:=E v2 (s (a (m 2 v5) v3) v0)
def fR:=L gL gJ
def fS:=L (s (a (a (s (m 2 v0) v2) z1) v1) v3) z0
def fT:=L gM (m 2 z0)
def fU:=L v3 (k 106)
def fV:=L gF (m 2 (k 43))
def eu:=L (a (k 106) z1) v3
def fW:=L (m 2 (a (k 43) z1)) gM
def fX:=L v2 (k 106)
def fY:=E v4 z1
def fZ:=L (s v1 v2) (m 2 (k 51))
def g0:=L (m 2 (a (k 51) z1)) gF
def g1:=L gN (m 2 (k 128))
def cl:=T (a gB gG) z0
def z:=T (a (a (a gB (m 515896669 v6)) gG) (m 50 v12)) z0
def g2:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def g3:=L v3 z0
def g4:=L (m 128 (a (n z1) z1)) gE
def g5:=L gI v3
def g6:=L v3 (k 3)
def ev:=L v2 (k 256)
def g7:=L (m 2 (a (k 127) z1)) gN
def g8:=L v3 (k 256)
def g9:=L (a (k 256) z1) v3
def N:Int:=36098116
def W:Int:=21570136
def b3:Int:=4029477
def b9:Int:=324993998
def bb:Int:=40039111795
def bc:Int:=64710408
def bf:Int:=10785068
def bg:Int:=11794156
def bh:Int:=120089514492
def bi:Int:=134647870
def bj:Int:=18049058
def bk:Int:=20021570636
def bl:Int:=71175335
def bm:Int:=9240552
def bq:Int:=120129423816
def br:Int:=23588312
def bs:Int:=49376022
def bx:Int:=20184930734
def bz:Int:=269295740
def bA:Int:=501298696
def bB:Int:=8058954
def bC:Int:=92465117
def bJ:Int:=121109584404
def bK:Int:=131377106
def bL:Int:=150321201
def bM:Int:=162496999
def bN:Int:=3080184
def bO:Int:=35081318
def bP:Int:=40029838164
def bQ:Int:=40043141272
def bR:Int:=54149939
def bS:Int:=554790702
def bT:Int:=8229337
def bX:Int:=108294348
def bY:Int:=1382159903
def bZ:Int:=1631833455
def ca:Int:=16458674
def cb:Int:=17540659
def cc:Int:=213526005
def cd:Int:=2663308560
def cn:Int:=250649348
def co:Int:=269294542
def cp:Int:=285731866
def cq:Int:=321318768
def cr:Int:=40316308340
def cs:Int:=70764936
def cD:Int:=110318964
def cE:Int:=117941560
def cF:Int:=1540092
def cG:Int:=162472158
def cH:Int:=184930234
def cI:Int:=20014919082
def cJ:Int:=240234670770
def cK:Int:=246880110
def cL:Int:=353710923
def cM:Int:=39212450
def cN:Int:=40369861468
def cO:Int:=415837544
def cP:Int:=543944485
def cQ:Int:=71690598
def cR:Int:=72205861
def cS:Int:=807887220
def cT:Int:=98798989
def de:Int:=1091159135
def df:Int:=1108170447
def dg:Int:=120948925020
def dh:Int:=1239547553
def di:Int:=142865933
def dj:Int:=180487912
def dk:Int:=20016459174
def dl:Int:=2182318270
def dm:Int:=220637928
def dn:Int:=2479095106
def dp:Int:=277395351
def dq:Int:=443884760
def dr:Int:=550484815
def ds:Int:=600447572460
def dt:Int:=649681513
def du:Int:=761455989
def dV:=-1394055634
def dW:=-5004833810
def dX:Int:=120117335385
def dY:Int:=720537086952
@[reducible] def c0:List FQ.C:=[p [eN,eO,eP] [1,1,1],p [dU,f9,fa] [1,1,1],p [dU,fr,fs] [1,1,1]]
@[reducible] def c1:List FQ.C:=[p [f,b8,fN,r] [2,1,1,3]]
@[reducible] def c2:List FQ.C:=[p [bu,b,eS,r,dS] [3,2,1,1,2],p [dN,em,fy,cy,ek] [2,1,1,3,2],p [f,b8,ev,cu,g7] [2,1,3,1,3]]
@[reducible] def c3:List FQ.C:=[p [dU,gk,gl,gm,gn,go] [1,1,2,-1,1,1],p [gv,gw,gx,gy,gz,gA] [2,1,5,4,2,1],p [dN,ft,fu,fv,ek] [1,2,2,1,1],p [b7,d6,en,cw,d7] [2,2,2,-2,1],p [b7,d6,fA,cw,d7] [2,2,2,-2,1],p [A,b7,d6,r,d7] [2,2,2,2,1],p [A,b7,d6,en,d7] [2,2,2,2,1]]
@[reducible] def c4:List FQ.C:=[p [A,gb,gc,da,db,gd,gf] [12,2,12,12,10,22,7],p [bu,A,b7,d9,e0,eL,e1] [5,3,3,3,1,-4,6],p [bu,d9,cU,e0,cu,b8,e5] [19,6,8,2,3,3,12],p [bu,f,cX,dB,cw,dD] [2,1,1,1,-3,1],p [ch,cX,cZ,cw,dD] [1,1,1,-5,1],p [l,cU,d2,dI,dJ,f2,d1] [2,4,-2,2,2,2,1],p [bu,A,b7,ef,d3,f3,f4] [2,5,5,1,4,5,4],p [l,cU,d2,dI,dJ,f5,d1] [2,4,-2,2,2,2,1],p [A,b7,ch,ef,d3,f7,f8] [5,3,2,1,4,5,4],p [d2,fI,d3,fJ,fK,fL] [1,1,2,1,2,1],p [A,fP,fQ,fR,d3,fS,fT] [4,2,1,3,2,1,2],p [dN,cU,d2,fY,em,d1,fZ] [5,6,-3,-3,1,1,5]]
@[reducible] def c5:List FQ.C:=[p [db,l,x,A,bw,gh,gi,gj] [2,7,3,1,1,1,3,2],p [l,A,bw,cm,gq,gr,gs,eC] [14,2,2,6,4,6,3,10],p [A,b7,eb,ch,cY,cx,cZ,e5] [6,4,2,2,2,3,3,3],p [A,b7,da,dF,eW,dG,eX,dH] [10,4,6,2,2,8,10,5],p [l,eY,eb,eZ,dI,f0,dJ,d1] [4,2,4,-2,4,2,6,3],p [A,b7,da,dF,dG,ff,fg,dH] [10,4,6,2,8,10,2,5],p [A,b7,ch,cY,cx,d4,fp,fq] [3,2,1,1,3,2,3,3],p [A,b7,da,dF,dG,dH,fW,fX] [10,4,6,2,8,5,2,10],p [bu,b7,cx,cX,cw,dD,d4,g1] [3,1,-1,1,-5,-1,-2,3],p [bu,o,cY,cx,cX,d4,cu,e1] [80,24,7,-3,3,-34,12,51],p [A,b7,ch,cY,cx,d4,ev,cZ] [6,1,5,2,3,-2,3,3]]
@[reducible] def c6:List FQ.C:=[p [l,x,bV,A,eF,eG,eH,eI,eJ] [14,6,1,2,2,5,-1,2,-2],p [l,x,bV,A,eF,eG,eH,eI,eK] [14,6,1,2,2,5,-1,2,2],p [f,dz,dA,cu,dB,b8,e6,e7,dC] [8,6,3,1,3,4,9,6,6],p [A,dz,ch,fi,dA,cZ,dC] [3,1,3,1,2,2,1],p [f,dz,dA,b8,e6,e7,cu,dB,dC] [8,6,3,4,9,6,1,3,6]]
@[reducible] def c7:List FQ.C:=[p [db,f,l,A,bw,cV,cW,eQ,eR,cv] [10,1,7,3,3,8,-4,5,1,3],p [l,x,A,bw,cV,cm,cW,d0,f1,cv] [14,4,2,2,4,2,-2,2,2,1],p [l,x,A,bw,cV,cm,cW,d0,eh,cv] [14,4,2,2,4,2,-2,2,2,1],p [db,l,x,fF,A,bw,cV,cW,fG,cv] [5,7,3,3,1,1,6,-3,5,1]]
@[reducible] def c8:List FQ.C:=[p [l,x,A,bw,ec,eU,cm,dE,d0,eV,cv] [21,4,3,3,1,8,5,-4,5,1,3],p [l,A,bw,ec,cm,dE,fb,fc,eh,fd,fe] [7,1,1,3,3,3,6,4,2,3,3],p [l,x,A,bw,fj,cm,dE,d0,fk,fm,e4] [21,8,3,3,1,1,-2,1,-4,1,6]]
@[reducible] def c9:List FQ.C:=[p [bt,d,l,x,d9,b,h,o,e,cC,b0,cf] [3,35382468,316575810,166699910,24436933,232157903,cT,59212620,24688011,34226586,47276777,60049377522],p [bt,d,l,x,d9,h,g,c,e,bn,b0,eT] [1,bg,547023352,198929710,96940474,cD,cI,cF,bT,11408862,-61627042,232157903],p [bt,d,f,b,g,dK,c,e,b0,cy,r,fl] [1,bg,10299356,cD,cI,11408862,cF,bT,48691922,cT,104591076,24787352],p [bt,d,b,g,c,t,bn,bF,b0,ck,r,fH,d8] [1,bg,cD,cI,cF,87944880,554753,10854109,-138051947,87944880,82328105,162511270,79715543],p [bt,d,b,h,g,c,t,bn,b0,ck,cy,r,be] [2,br,198929710,21708218,bP,bN,2524381,22817724,70626864,2524381,129948943,99531556,13934293],p [bt,d,f,b,g,e,b0,ck,J,bd,M,ew,ey] [1,bg,10299356,cD,dk,bT,-148906056,cT,104591076,cT,bN,11408862,184219488],p [bt,d,l,x,b,h,g,c,t,bn,b0,ez,ga] [1,bg,66248872,38671550,80129080,30189884,cI,cF,bT,11408862,68583500,58310799,33270068],p [bt,d,bV,l,x,b,o,c,e,t,bF,bW,dP] [2,br,148023274,309499110,176999266,dm,80059676328,40032918348,bN,13378490,170840998,13378490,50107067],p [bt,d,l,x,b,h,o,c,e,bn,cA,dQ] [3,35382468,306786157,191136843,232157903,cT,bh,60049377522,24688011,34226586,58663519,52970148],p [bv,d,f,l,b,h,e,t,cC,bF,bW,b0,cf] [4,72196232,78426100,4800,649986796,1200,4030077,39110195,bB,493239742,39110195,-284698940,80086282544],p [bv,d,f,b,g,o,e,cC,cA,b0,dM] [1,bj,162471558,bM,bk,246619871,bf,125324674,600,-71174735,di],p [bv,d,l,h,g,c,t,bn,bF,b0,ck,ej,cj] [2,N,2033839916,b9,bb,b3,W,628416660,303372980,486067190,W,1014193244,681140292],p [bv,d,f,l,b,h,g,c,t,bn,b0,ck,bG] [2,N,303372980,5453428,236940088,88053910,bb,b3,W,154536484,12187014,W,96112864],p [bv,d,f,b,g,c,t,bW,b0,ez,r,bG,ed] [2,N,39211250,b9,bb,b3,142865333,142866533,-142349470,1200,bA,cn,121295197],p [bv,d,i,f,b,h,g,c,b0,r,bG,ee] [6,bX,571460132,403369216,689250128,cp,dX,12088431,144411722,360968624,dj,bc],p [bv,d,f,b,g,e,fw,J,M,ew,ey,dM] [1,bj,91296823,bM,bk,bf,bl,108298678,b3,125324674,bR,cQ],p [bv,d,bV,f,l,b,o,c,e,t,bF,bW,dP] [2,N,1200,cM,2400,b9,80078223590,bQ,b3,cb,250650548,cb,bl],p [bv,d,i,f,b,h,o,c,e,bn,cA,dQ] [6,bX,390979420,583849928,689250128,cp,cJ,bq,bc,360968624,dj,162449817],p [cl,d,l,b,h,e,t,bn,cC,bF,bW,b0,cf] [2,bz,1557861670,2444537792,34557314,44055221,140875013,69113428,53553128,1796896302,140875013,-1018774342,cN],p [cl,d,f,l,b,g,o,e,cC,cA,b0,dM] [1,bi,1039323164,744372921,dh,bx,1866009730,bC,959781429,600,-543943885,de],p [cl,d,l,b,h,g,c,t,bn,bF,b0,ck,ej] [2,bz,1884455474,2373706007,105389099,cr,53553128,cH,25846764,1893716094,-1062041006,cH,212495355],p [cl,d,i,l,A,b,h,g,c,t,bW,b0,bG] [3,403943610,1812456002,99345793,750722788,3563136546,906228901,60474462510,80329692,dp,dp,180624347,1066888285],p [cl,d,bV,l,x,b,o,c,e,t,bF,bW,dP] [2,bz,1200,1592418984,103670742,dn,80632616680,cN,53553128,bK,1919564058,bK,cP],p [cl,d,i,l,A,b,h,o,c,e,cA,dQ] [3,403943610,2879344287,839066729,238625205,2866108729,de,dg,60554792202,dp,697027817,623756316]]
@[reducible] def c10:List FQ.C:=[p [y,d,i,l,x,eA,b,h,o,c,e,q,eB] [1,bg,11408812,24044027,75121143,58663519,96940474,13378490,bP,dk,bT,113243,17656716],p [y,d,f,h,o,c,dR,e,q,ba,cy,r,b8] [1,bg,10942982,24787302,40041246976,dk,11408812,bT,113243,23904620,532463,5441868,85531662],p [y,d,b,dK,o,c,e,q,B,gg,cy,r,dS] [1,bg,144522940,35313432,bP,dk,bT,113243,23904620,48691922,50107067,80686456,34203976],p [y,d,i,x,b,h,g,e,q,bp,J,dc,M] [6,cs,68452872,333399820,464315806,197597978,120098755044,bs,679458,47276777,-496245276,117327038,18481104],p [y,d,l,x,b,h,o,c,e,q,B,bp,bG] [6,cs,496245276,284525654,464315806,197597978,240179028984,120098755044,bs,679458,48874166,47276777,117327038],p [y,d,i,l,x,b,h,o,c,e,q,ba,cB] [2,br,22817624,48088054,150242286,193880948,26756980,80059676328,40032918348,ca,226486,117327038,23350087],p [y,l,x,b,h,dT,t,b6,q,B,I,U,j,cf] [12,791200887,693923989,866703597,144160833,12320736,98752044,141529872,47182028,137479466,117903641,156481569,283660662,240197510088],p [y,l,x,h,g,c,e,b6,q,B,U,dd,j,gp] [6,2118854424,748841460,274151888,bh,bm,bs,cs,459206290,125428076,193880948,617423626,-193880948,317711635],p [y,i,f,b,g,c,e,b6,q,b5,gu,eD,r] [1,11408812,10299356,cD,cI,cF,bT,bg,11907399,17656716,13378490,85420499,104591076],p [y,i,x,b,h,g,e,b6,q,j,b5,J,bd,M] [10,114088120,633884392,734750664,368438976,200164591740,82293370,cE,353728066,-117327038,117903641,-1061729536,-117327038,30801840],p [y,d,i,l,x,h,g,c,t,j,b5,eE,D,eC] [2,br,22817624,1094046704,420677144,dm,bP,bN,ca,ca,43542769,226798296,32690862,253976184],p [y,d,i,b,h,g,c,t,j,b5,eE,D,eD,r] [2,br,22817624,210338572,10299356,bP,bN,ca,ca,43542769,16459724,32690862,166700960,167984728],p [y,l,x,h,g,c,e,B,U,dd,j,b5,bH,bI] [6,2118854424,748841460,274151888,bh,bm,bs,125428076,193880948,617423626,-193880948,317711635,-459206290,-70764936],p [y,d,i,x,dZ,b,g,c,e,j,b4,ce,V,D] [10,cE,498372216,126787304,10359166,1103189640,200149190820,15400920,82293370,373924930,229780864,384284096,250535335,746717430],p [y,i,l,x,b,h,g,c,e,U,j,ce,bH,bI] [6,92379562,212584614,238846266,417615632,56344250,bh,bm,bs,93976951,23926690,117903641,-23591014,-70764936],p [y,l,b,g,c,e,B,I,U,b4,b1,b2,dv,dw] [6,1072057470,361271382,bh,bm,bs,530997798,50107067,bL,141830331,-248284350,br,399022402,771444874],p [y,l,x,b,h,g,c,e,B,U,j,b1,b2,e2] [30,3185188608,1891936422,1852270878,753335814,ds,46202760,cK,9716754,351981114,-351981114,-943242638,cE,cL],p [y,i,x,b,g,c,t,j,b4,b1,b2,d8,dx,e3] [30,342264360,380361912,3309568920,ds,46202760,2274627078,2274627078,689342592,4309973746,cE,2027746968,3458556864,751606005],p [y,i,l,x,b,h,g,c,ct,j,b1,b2,be,e4] [3,34226436,1167425076,473134056,78940830,252016062,60044757246,4620276,105940296,-105940296,-235808633,bg,130628307,cL],p [y,i,b,g,c,j,ce,dy,b1,b2,dv,be,eM,r] [3,28014804,330956892,60044757246,4620276,73037883,57588849,15449034,122147725,bg,32902413,24688011,bL,298324194],p [y,l,x,b,h,g,c,e,b6,U,j,ce,dy,bU] [18,914892528,901297922,1252846896,169032750,360268543476,27721656,148128066,141521766,281930853,71780070,261331361,92379562,70773042],p [y,d,f,g,c,j,cg,r,b8,bD,D,e8,be,V] [6,cs,1414952624,bh,bm,592793934,345621352,973167808,661913784,1105316928,1184908410,592793934,bs,bL],p [y,d,i,f,l,h,g,c,t,q,j,e9,b8,b5] [2,br,422058440,60097336,365037600,193460040,bP,bN,ca,366549954,-183161734,199620408,27177888,143352973],p [y,d,f,g,c,t,I,j,cg,r,b8,D,ea,V] [6,cs,248229200,bh,bm,bs,184219488,592793934,38588872,666135328,661913784,448030458,bm,bL],p [y,f,h,g,c,e,I,U,j,cg,r,b8,bH,bI] [36,467290666,691776423,dY,55443312,296256132,cL,210150783,850981986,51048158,208618070,2859404715,-141546084,-424589616],p [y,f,h,g,c,e,I,U,j,cg,r,b8,b1,b2] [36,467290666,691776423,dY,55443312,296256132,cL,210150783,850981986,51048158,208618070,2859404715,-16212,141529872],p [y,f,h,g,c,e,b6,I,U,j,cg,r,b8,bU] [36,467290666,691776423,dY,55443312,296256132,283043532,cL,210150783,850981986,51048158,208618070,2859404715,141546084],p [y,d,b,g,c,t,B,I,j,bD,D,ed,r,V] [2,br,dm,bP,bN,60265454,116733812,45777508,197597978,93773928,211859438,43806780,92448340,50107067],p [y,d,x,b,g,c,ct,B,j,bE,dL,D,ee,V] [6,cs,350003168,661913784,bh,bm,21271026,252450744,-21271026,122812992,25092544,448030458,70647048,bL],p [y,d,b,g,c,t,B,j,bE,dL,D,eg,f6,V] [26,306648056,2868293064,520387896132,40042392,213962762,2377836852,213962762,392511572,341531124,1995027494,864849448,392253092,651391871],p [y,d,l,x,h,g,c,t,q,B,dd,j,ci,b5] [2,br,1094046704,216696472,dm,bP,bN,ca,420905730,203980672,27177888,-210339622,226798296,170530861],p [y,d,x,b,g,c,t,B,j,bE,dL,D,fh,V] [30,353824680,784506184,3309568920,ds,46202760,cK,2110018296,cK,543417912,243207800,2664034578,635823432,751606005]]
@[reducible] def c11:List FQ.C:=[p [y,l,x,b,h,g,c,t,B,I,j,ci,bH,bI] [6,642643533,425202779,511592583,bL,bh,bm,bs,243702406,143352973,310632636,168802305,-23591014,-70764936],p [y,l,b,h,g,c,ct,B,j,ci,b1,b2,be,fo] [6,212584614,511592583,bL,bh,bm,519179730,238846266,-826478868,307299138,-1700813818,br,568555752,1275608337],p [y,l,x,b,h,g,c,t,B,j,bE,b1,b2,ei] [30,1525194615,877392783,2557962915,751606005,ds,46202760,cK,779110092,cK,92454309,624297046,cE,936465834],p [y,l,x,b,h,g,c,t,b6,B,I,j,ci,bU] [6,642643533,425202779,511592583,bL,bh,bm,bs,47173922,243702406,143352973,310632636,168802305,23591014],p [w,d,i,f,b,h,o,c,dR,e,q,ba,r] [2,N,261569,74293768,253818663,bl,80114317607,bQ,36094017,W,10052,cR,216597356],p [w,d,i,f,b,g,e,q,J,dc,d5,M,bu] [1,bj,18177793,cG,bM,bk,bf,5026,cn,bR,cQ,b3,cR],p [w,d,i,f,b,g,e,q,J,dc,M,fx,el] [1,bj,18177793,cG,bM,bk,bf,5026,cn,bR,b3,cQ,bl],p [w,d,f,b,h,g,e,q,B,fz,J,M,bG] [1,bj,55063108,90806401,cQ,bk,bf,5026,35972146,cR,-72085190,b3,bR],p [w,d,i,f,b,o,c,bo,e,q,cz,cj,bp] [1,bj,35718452,cG,bM,40289761143,bk,cn,bf,5026,di,cb,35845299],p [w,d,i,f,b,o,c,bo,e,q,ba,cj,cB] [2,N,71436904,cM,b9,80579522286,bQ,bA,W,10052,cp,bO,bl],p [w,d,i,f,b,h,o,c,e,q,ba,cz,r] [1,bj,18177793,73240901,144956340,cb,bb,bk,bf,5026,bR,36094017,180486712],p [w,d,i,f,b,g,e,q,cz,J,d5,M,bp] [2,N,36355586,324944316,b9,bQ,W,10052,dj,bA,bO,bB,bR],p [w,d,i,f,b,o,c,bo,e,q,dO,eo,bp] [1,bj,35718452,cG,bM,40289761143,bk,cn,bf,5026,di,cb,35845299],p [w,d,i,f,b,o,c,bo,e,q,ba,eo,cB] [2,N,71436904,cM,b9,80579522286,bQ,bA,W,10052,cp,bO,bl],p [w,d,i,f,b,h,o,c,e,q,ba,dO,r] [1,bj,18177793,73240901,144956340,cb,bb,bk,bf,5026,bR,36094017,180486712],p [w,d,f,b,g,e,q,B,fB,fC,J,d5,M] [1,bj,198444304,bM,bk,bf,5026,35972146,bR,cR,214677202,cQ,b3],p [w,d,i,f,b,o,c,bo,e,q,fD,ep,bp] [1,bj,35718452,cG,bM,40289761143,bk,cn,bf,5026,di,cb,35845299],p [w,d,i,f,b,o,c,bo,e,q,ba,ep,cB] [2,N,71436904,cM,b9,80579522286,bQ,bA,W,10052,cp,bO,bl],p [w,d,i,f,b,h,o,c,bo,e,q,ba,fE] [2,N,261569,110387785,253818663,bl,80294820946,bQ,216597356,W,10052,cR,36094017],p [w,i,l,dZ,b,o,c,e,b6,q,I,b4,er,V] [6,1267568560,1924886304,117637350,974981994,cJ,bq,bc,bX,265174304,cM,857195598,1197714252,cc],p [w,d,bV,f,b,h,dT,t,I,j,r,bD,D,cf] [6,bX,165840244,387814809,du,cc,bB,bc,53322043,216617583,641733114,221584959,219916838,bq],p [w,d,i,f,b,h,g,c,e,q,U,j,r,b5] [10,180490580,1290018,551956752,908099664,355894502,200195558975,20147385,107850680,361026084,dj,-180487912,360963824,180505739],p [w,d,i,f,b,g,c,e,t,j,r,D,es,b5] [4,72196232,72711172,649888632,649987996,80078223590,bB,bB,bO,bO,1002597392,70142532,536382414,125840537],p [w,d,f,b,g,c,t,j,r,bD,D,ce,d8,V] [2,N,324944316,b9,bb,b3,35718452,160725159,bA,161362293,321440266,125006707,14148316,bl],p [w,d,i,f,b,g,c,t,j,r,D,es,be,b5] [4,72196232,72711172,649888632,649987996,80078223590,bB,bO,bO,1002597392,70142532,536382414,bB,125840537],p [w,d,i,f,b,g,c,ct,q,j,r,be,fM,V] [2,N,36355586,324944316,b9,bb,b3,250650548,501311148,-250650548,bA,272220684,536382414,bl],p [w,d,i,f,l,b,h,g,c,t,j,D,et,b5] [2,N,36355586,52723632,43142672,188883656,136110342,bb,b3,W,W,43130220,144169296,64935007],p [w,d,f,b,g,c,t,j,r,D,ce,dy,et,V] [6,bX,357680408,974981994,dX,12088431,bc,881372460,1195319818,1762714764,508085782,308576270,840838914,cc],p [w,d,f,b,g,c,j,r,bD,D,cg,e8,be,V] [6,bX,1974886604,974981994,dX,12088431,857195598,2003922916,1609147242,1714361040,500026828,857195598,bc,cc],p [w,d,i,f,l,b,h,g,c,t,q,j,e9,b5] [2,N,613032770,341062224,331481264,44714360,280279638,bb,b3,W,533546964,-266768456,288338592,209104303],p [w,d,f,b,g,c,t,bE,r,bD,D,ea,V,fO] [10,180490580,196062250,1624969990,200195558975,20147385,107850680,cp,2506493480,110325276,1142877204,107850680,355876675,500011078],p [w,d,i,l,h,g,c,t,q,B,dd,j,ci,b5] [2,N,28346314,1123720976,b9,bb,b3,W,622975684,325043680,44714360,-311482816,333052952,253818663]]
@[reducible] def c12:List FQ.C:=[p [w,d,b,g,c,t,B,I,j,r,bD,D,V,fU] [2,N,b9,bb,b3,W,120027210,148323842,466541662,381271486,bB,339777904,161580233,180809796],p [w,d,b,g,c,ct,I,j,r,D,ci,be,fV,eu] [2,N,b9,bb,b3,18438934,108314772,224943289,bA,16617438,81562093,40009070,153521279,142350670],p [w,d,bV,f,b,g,c,t,j,bE,r,D,eg,eu] [2,N,44790004,203133256,b9,bb,b3,W,W,24362212,bA,140579068,32421166,142350670],p [w,f,b,h,o,c,e,I,U,j,b4,r,bH,bI] [6,294685898,724978532,177048548,cJ,bq,bc,72589301,36477457,181290446,35327137,508483520,-36100816,-108294348],p [w,f,b,h,o,c,e,I,U,j,b4,r,b1,b2] [6,294685898,724978532,177048548,cJ,bq,bc,72589301,36477457,181290446,35327137,508483520,-2700,N],p [w,f,b,h,o,c,e,b6,I,U,j,b4,r,bU] [6,294685898,724978532,177048548,cJ,bq,bc,72193532,72589301,36477457,181290446,35327137,508483520,36100816],p [w,f,b,h,g,e,b6,B,j,J,bd,M,b5,g0] [6,601168958,707304212,267677782,bq,bc,bX,161691574,54162252,271493386,54162252,24176862,54151777,270758332],p [w,d,i,f,b,g,e,j,b4,J,bd,M,V,D] [2,N,36355586,146150178,b9,bQ,W,106937728,178794138,-213877856,106937728,bB,bl,213865404],p [w,i,f,b,h,g,e,j,b4,J,bd,M,bH,bI] [6,109066758,367275199,du,cc,bq,bc,36111844,180505739,-72230888,36111844,24176862,-36100816,-108294348],p [w,f,b,h,g,e,B,j,J,bd,M,b1,b2,ei] [6,980231397,du,cc,bq,bc,432450459,216617583,217341609,216617583,24176862,361008778,N,541517217],p [w,i,f,b,h,g,e,b6,j,b4,J,bd,M,bU] [6,109066758,367275199,du,cc,bq,bc,72193532,36111844,180505739,-72230888,36111844,24176862,36100816],p [z,d,i,f,eA,h,o,c,e,q,r,b8,eB] [1,bi,dq,1187712182,697027817,bK,cr,bx,bC,50,dt,df,207918772],p [z,d,l,g2,h,o,c,dR,e,q,g3,b8,g4] [6,cS,5881537490,218401918,3233169278,244561158600,bJ,cd,bS,300,4462964532,4204116040,193342607],p [z,d,i,l,b,h,dK,o,c,e,q,bp,dS] [6,cS,1269252926,1678133458,7126273092,dl,1394055634,241897850040,bJ,bS,300,dr,1871306044],p [z,d,i,f,b,o,c,e,q,r,g5,cj,bp] [1,bi,575261866,1039323764,dh,cr,bx,bC,50,1175189937,de,bK,273607325],p [z,d,i,l,x,b,h,o,c,e,q,bG,bu] [1,bi,28047216,1068774199,55105536,692332903,547214650,cr,bx,bC,50,cO,dr],p [z,d,i,f,b,h,o,c,e,q,ba,r,el] [1,bi,dq,360732008,df,bK,cr,bx,bC,50,cO,dt,281190273],p [z,d,i,f,b,h,g,e,q,J,dc,M,bp] [6,cS,cd,1871306044,5254967048,dl,bJ,bS,300,-1678133458,1394055634,cq,dr],p [z,d,i,f,b,o,c,bo,e,q,cz,cj,bp] [1,bi,575261866,1039323764,dh,41491498277,bx,1175189937,bC,50,de,bK,273607325],p [z,d,i,x,b,o,c,bo,e,q,ba,cj,cB] [2,bz,1150523732,103670742,dn,82879325812,cN,2246709132,cH,100,dl,262754212,cP],p [z,d,i,f,b,h,o,c,e,q,ba,cz,r] [1,bi,dq,360732008,df,bK,cr,bx,bC,50,cO,281190273,dt],p [z,d,i,f,b,g,e,q,bG,g6,J,d5,M] [1,bi,28047216,1039323764,dh,bx,bC,50,cO,dr,1175189937,547214650,53553128],p [z,d,i,f,b,h,o,c,bo,e,q,ba,dO] [1,bi,dq,360732008,df,bK,40965989853,bx,dt,bC,50,cO,281190273],p [z,i,l,x,b,o,c,e,b6,q,b4,er,V] [2,3332842002,6482563948,103670742,dn,80632616680,cN,cH,bz,269295840,dl,2445072482,cP],p [z,d,i,f,l,b,h,o,c,e,q,U,j,b5] [10,1346478700,3044791966,2189472984,4655629942,6899537568,2707826694,403163083400,201849307340,924651170,2788111768,1394055634,dV,bY],p [z,d,f,b,o,c,t,I,j,bE,r,bD,D,V] [2,bz,81259492,dn,80632616680,cN,cH,522211947,1751566075,86150439,2350379874,193256695,1758886018,cP],p [z,i,f,b,h,o,c,e,I,U,j,r,bH,bI] [12,3100886398,1798071639,10767332907,2420096091,483795700080,242219168808,1109581404,bY,843570819,3302908890,1047611604,-538596872,-1615774440],p [z,l,x,b,dT,e,B,I,U,j,b1,b2,dw,cf] [18,4256808,958386605,12520855224,cq,1664372106,295968841,3390394156,4895500365,4954363335,-5268625294,cS,7902925809,363328753212],p [z,l,b,g,c,e,B,I,U,b4,b1,b2,dw,dv] [6,6393024204,4173618408,dg,160659384,bS,311012226,cP,bZ,1651454445,-2714369720,bz,4870093382,798542846],p [z,i,f,l,b,h,o,c,e,U,j,b1,b2,e2] [30,9134375898,6568418952,13966889826,20698612704,8123480082,1209489250200,605547922020,2773953510,4182166902,-4182166902,-11057292704,1346478700,4146479709],p [z,i,f,b,o,c,t,j,r,b1,b2,dx,d8,e3] [6,cd,6235942584,7437285318,241897850040,bJ,6546954810,6546954810,7051139622,12555317840,bz,12305646984,5992164108,bZ],p [z,i,l,b,h,o,c,I,j,b1,b2,dx,be,g8] [3,1276548744,2379739557,2242315317,1476327342,dg,60554792202,55105536,165316608,-159084818,bi,1082196024,dp,1320821229]]
@[reducible] def c13:List FQ.C:=[p [z,i,f,b,o,c,t,j,bE,r,b1,b2,be,g9] [3,689619484,1512884302,3718642659,dg,60554792202,36556960,36556960,321017398,3525569811,1087887622,bi,240838391,bZ],p [z,i,f,b,h,o,c,e,b6,I,U,j,r,bU] [12,3100886398,1798071639,10767332907,2420096091,483795700080,242219168808,1109581404,1077177568,bY,843570819,3302908890,1047611604,538596872],p [z,i,f,b,h,g,e,b6,q,j,J,bd,M,b5] [10,4438847600,2189472984,8293593202,4101882328,201849307340,924651170,1346478700,4134590468,dV,-4655629942,dV,535531280,bY],p [z,d,i,f,b,g,e,j,b4,J,bd,M,V,D] [6,cS,cd,2134060256,7437285318,bJ,bS,2445072482,4101882328,-9356389690,2445072482,cq,bZ,4890144664],p [z,i,f,b,h,g,e,j,b4,J,bd,M,bH,bI] [6,cd,1590115771,5805451863,bZ,bJ,bS,co,bY,dW,co,cq,-269298436,-807887220],p [z,i,f,b,h,g,e,j,b4,J,bd,M,b1,b2] [6,cd,1590115771,5805451863,bZ,bJ,bS,co,bY,dW,co,cq,-2696,bz],p [z,i,f,b,h,g,e,b6,j,b4,J,bd,M,bU] [6,cd,1590115771,5805451863,bZ,bJ,bS,538588784,co,bY,dW,co,cq,269298436]]
end _F901_0
private theorem _k0:FQ.allOk 2 _F901_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 3 _F901_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 4 _F901_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F901_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F901_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F901_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F901_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F901_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 10 _F901_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 12 _F901_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 13 _F901_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 13 _F901_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 13 _F901_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 13 _F901_0.c13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableE128_0_63:EvenRules53 128 ⟨120618320,10299356,-104591076,50107067,35313432,-11408862,-48691922,8229337,11794156,50,0,20000000500,113243,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m3:=h.q.hv.1;have m4:=h.q.hv.2;have m5:=h.q.hc;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q1|q1|q1
  ·rcases h.zeros60 with ⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0,j5,j8⟩|⟨q2,j0,j5,j8⟩|⟨q2,j0,j5,j8⟩|⟨q2,j0,j5,j8⟩|⟨q2,j0,j5,j8⟩
   ·exact FQ.g12 _k9 0 m5 m3 m4 h.q.hr x4 x6 un yn ezr q1 q2
   ·rcases step53 k (-1) with q0|q0
    ·exact FQ.g12 _k9 1 m5 m3 m4 h.q.hr x6 w7 ut yn ez q1 q0
    ·rcases h.vCases with q3|⟨q3,j6,y6,o2,t2,o8⟩
     ·rcases step53 r (0) with q4|q4
      ·exact FQ.g12 _k9 2 m5 h.q.hi x4 w7 re ut yn q1 q0 q3 q4
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·exact FQ.g12 _k9 3 m5 x4 w7 ut ay ez erz q1 j0 q3 q4 q5
       ·exact FQ.g12 _k9 4 m5 x4 x6 w7 ut ay ez q1 j0 q0 q3 q5
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      exact FQ.g12 _k9 5 m5 h.q.hi x4 w7 yn q1 j0 q3 j6 o8 ve vr
   ·exact FQ.g12 _k9 6 m5 m3 m4 x4 x6 w7 ut ay ez q1 j0 j5
   ·exact FQ.g12 _k9 6 m5 m3 m4 x4 x6 w7 ut ay ez q1 j0 j5
   ·exact FQ.g12 _k9 6 m5 m3 m4 x4 x6 w7 ut ay ez q1 j0 j5
   ·exact FQ.g12 _k9 6 m5 m3 m4 x4 x6 w7 ut ay ez q1 j0 j5
   ·exact FQ.g12 _k9 6 m5 m3 m4 x4 x6 w7 ut ay ez q1 j0 j5
  ·exact FQ.g12 _k9 7 m5 h.q.he.1 m3 m4 x4 un ut yn ay erz az q1
  ·exact FQ.g12 _k9 8 m5 m3 m4 x4 x6 un ut yn ez kwz q1
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m2:=h.q.he.2;have m3:=h.q.hv.1;have m4:=h.q.hv.2;have m5:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with q1|q1
  ·rcases step53 w (1) with q2|q2
   ·rcases step53 k (-1) with q0|q0
    ·rcases splitMultiple53 hb0 (by decide) (-1) with q3|q3
     ·exact FQ.g13 _k10 0 m5 m2 m3 m4 h.q.hK h.bi h.so un ut yn hg q3
     ·exact _P fun z=>FQ.f6 _k4 0 m3 h.q.hs re ie q2 q0 q3
    ·rcases h.vCases with q3|⟨q3,j6,y6,o2,t2,o8⟩
     ·rcases step53 b (0) with q4|q4
      ·exact FQ.g13 _k10 1 m5 h.q.hi h.so un ut ue yn hg hw q0 q3 q4
      ·exact FQ.g13 _k10 2 m5 h.bi re un ut yn hg ie q2 q0 q3 q4
     ·exact FQ.g13 _k10 3 m5 m2 m4 h.bi h.so h.pay.pole.1 yn hg q1 q3 y6 o8
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact _P fun z=>FQ.f7 _k5 0 m2 m3 m4 h.b0 h.so q1 q2 q0
    ·exact FQ.g13 _k10 4 m5 m3 m4 h.bi h.so un ut yn hg ie q1 q0
  ·exact FQ.g13 _k10 5 m5 m2 m3 m4 h.bi h.so un ut yn hg hw q1
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m1:=h.q.he.1;have m2:=h.q.he.2;have m3:=h.q.hv.1;have m4:=h.q.hv.2;have m5:=h.q.hc;have m7:=h.q.hi;have m9:=h.q.ha;have x4:=h.bi;have x5:=h.b0;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨q1,q8⟩|⟨q1,q8,j7,y5⟩|⟨q1,q8,j7,y5⟩|⟨q1,q8,j7,y5,o6⟩|⟨q1,q8,j7,y5,o6⟩
  ·exact FQ.g13 _k10 6 m3 m4 x4 x6 av ay cm hg ie lm la high.eq q1
  ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
   ·rcases step53 w (154) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (50) with q3|q3
     ·exact _P fun z=>FQ.f5 _k3 0 m2 m9 hg high.eq q0 q3
     ·rcases splitMultiple53 hb0 (by decide) (1) with q4|q4
      ·exact FQ.g13 _k10 7 m3 m4 x6 w7 ut yn cm hg ie la hw high.eq q4
      ·rcases step53 k (76) with q5|q5
       ·exact _P fun z=>FQ.f7 _k5 1 m3 x5 x6 ie q0 q3 q4 q5
       ·rcases h.vCases with q6|⟨q6,t4,w0,w1,w3,t5⟩
        ·exact FQ.g13 _k10 8 m2 m7 x4 w7 ut yn cm hg q2 q0 q5 q6
        ·exact FQ.g13 _k10 9 m2 m4 x4 x6 w7 yn cm hg high.eq q2 q6 t4 t5
    ·rcases h.bucket hg with q3|⟨q3,j6⟩|⟨q3,j6⟩|⟨q3,j6⟩
     ·rcases step53 k (76) with q4|q4
      ·exact FQ.g13 _k10 10 m5 m2 m3 m4 x6 w7 ut ay high.eq q2 q0 q3 q4
      ·rcases h.vCases with q5|⟨q5,o9,t6,t0,t7,t3⟩
       ·exact FQ.g13 _k10 11 m5 m2 x4 x6 w7 ut ay high.eq q2 q0 q3 q4 q5
       ·exact _P fun z=>FQ.f5 _k3 1 high.eq q2 q0 q3 o9 t0
     ·exact FQ.g13 _k10 12 m3 m4 x6 w7 ut yn ie la hw high.eq q2 q3 j6
     ·exact _P fun z=>FQ.f8 _k6 0 m3 m4 m9 x5 x6 hw high.eq q2 q3
     ·exact _P fun z=>FQ.f8 _k6 1 m3 m4 m9 x5 x6 hw high.eq q2 q3
   ·rcases h.bucket hg with q0|⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7⟩
    ·exact FQ.g13 _k10 13 m5 m2 m4 m9 x4 w7 ut yn high.eq high.w2 q8 q2 q0
    ·exact FQ.g13 _k10 14 m2 m3 m4 x4 x6 w7 ut yn la high.eq q8 q0 q7
    ·rcases splitGap53 h.q.hp (by decide) (127) with q3|q3
     ·exact _P fun z=>FQ.f6 _k4 1 m2 m3 m4 m9 lm q0 q3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·rcases step53 r (256) with q5|q5
       ·exact FQ.g13 _k10 15 m3 x4 w7 ut yn ie lm la high.w2 q0 q7 q3 q5
       ·rcases splitMultiple53 hb0 (by decide) (7) with q6|q6
        ·exact FQ.g13 _k10 16 m3 m4 x4 x6 w7 ut yn ie la high.eq q0 q7 q6
        ·exact FQ.g13 _k10 17 m2 m4 x4 w7 ut ay high.eq high.w2 q0 q7 q4 q5 q6
      ·rcases step53 k (255) with q5|q5
       ·exact FQ.g13 _k10 18 m2 m3 m4 x4 x6 w7 ut ya high.eq q0 q7 q4 q5
       ·rcases h.vCases with q6|⟨q6,t4,w0,w1,w3,t5⟩
        ·exact FQ.g13 _k10 19 m2 x4 w7 ut high.eq q8 j7 q0 q7 q3 q4 q5 q6
        ·exact _P fun z=>FQ.f2 _k0 0 ya q4 t4
    ·exact FQ.g13 _k10 20 m3 m4 x4 x6 w7 ut yn cm la high.eq q8 j7 q7
  ·rcases h.vCases with q2|⟨q2,j0,j5,j8,o7,y8⟩
   ·rcases step53 b (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (42) with q3|q3
     ·exact _P fun z=>FQ.f6 _k4 2 m2 m9 hg lm q8 q2 q3
     ·rcases h.bucket hg with q4|⟨q4,y9⟩|⟨q4,y9⟩|⟨q4,y9⟩
      ·rcases step53 a (2) with q5|q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·exact _P fun z=>FQ.f8 _k6 2 m7 ay high.eq q8 j7 q2 q3 q4 q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with j4|j4
         ·exact _P fun z=>FQ.f9 _k7 0 m2 m7 m3 x5 x6 hg high.eq j7 q5 j4
         ·exact FQ.g13 _k10 21 m5 m7 w7 ut high.eq q8 q2 q0 q3 q4 q5 q6 j4
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact FQ.g13 _k10 22 m5 m2 m7 m3 x6 w7 ut ay hg high.eq j7 q0 q6
        ·exact FQ.g13 _k10 23 m5 m7 w7 ut ay lm high.eq q8 q2 q0 q4 q5 q6
      ·exact FQ.g13 _k10 24 m7 x6 w7 ut yn lm la high.eq q8 q2 q0 q4 y9
      ·exact FQ.g13 _k10 25 m7 x6 w7 ut yn lm la high.eq q8 q2 q0 q4 y9
      ·exact FQ.g13 _k10 26 m7 x6 w7 ut yn cm lm la high.eq q8 q2 q0 y9
    ·exact _P fun z=>FQ.f4 _k2 0 m2 x4 q8 q2 q0
   ·exact _P fun z=>FQ.f6 _k4 3 m2 m7 high.w2 j7 q2 j0
  ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
   ·exact _P fun z=>FQ.f7 _k5 2 m3 m4 hg ie lm high.eq q8 q2
   ·rcases h.bucket hg with q0|⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·rcases step53 k (85) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·exact _P fun z=>FQ.f10 _k8 0 m3 m4 x5 x6 ay hg ie high.eq q8 q3 q5
       ·exact _P fun z=>FQ.f7 _k5 3 m3 m4 ie high.w5 q2 q0 q4 q5
      ·rcases h.vCases with q5|⟨q5,o9,t6,t0,t7,t3⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact _P fun z=>FQ.f7 _k5 4 m1 ay hg high.eq q8 q3 q4 q6
        ·exact FQ.g13 _k10 27 m5 x4 w7 ut ay ie lm high.eq q2 q0 q3 q5 q6
       ·exact _P fun z=>FQ.f6 _k4 4 ie high.w2 q8 q5 o9
     ·rcases step53 k (85) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·exact _P fun z=>FQ.f9 _k7 1 m3 m4 x5 x6 hg ie high.eq q8 q4 q5
       ·exact _P fun z=>FQ.f7 _k5 3 m3 m4 ie high.w5 q2 q0 q4 q5
      ·rcases step53 w (173) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact _P fun z=>FQ.f6 _k4 5 m1 hg high.eq q8 q4 q5 q6
        ·exact FQ.g13 _k10 28 m5 m4 x4 w7 ut ya ie high.eq high.w5 j7 q0 q3 q6
       ·rcases splitGap53 h.q.hp (by decide) (43) with q6|q6
        ·exact _P fun z=>FQ.f6 _k4 6 m2 m3 m4 high.w5 q0 q5 q6
        ·rcases step53 w (174) with j4|j4
         ·rcases splitMultiple53 hb0 (by decide) (2) with y2|y2
          ·exact _P fun z=>FQ.f6 _k4 7 m1 hg high.eq q8 q4 j4 y2
          ·exact FQ.g13 _k10 29 m5 x4 w7 ut ay ie high.eq high.w5 j7 q0 q6 j4 y2
         ·rcases step53 k (86) with y2|y2
          ·rcases step53 r (89) with y4|y4
           ·exact _P fun z=>FQ.f6 _k4 8 m3 m4 ie high.w5 q0 j4 y4
           ·rcases splitGap53 h.q.hp (by decide) (44) with y3|y3
            ·exact _P fun z=>FQ.f2 _k0 1 m2 y4 y3
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with o3|o3
             ·exact _P fun z=>FQ.f10 _k8 1 m3 x5 x6 ay ie high.eq q0 j4 y2 y3 o3
             ·rcases splitMultiple53 hb0 (by decide) (2) with t1|t1
              ·exact _P fun z=>FQ.f9 _k7 2 m3 m4 x5 x6 hg ie high.eq q8 y2 t1
              ·exact _P fun z=>FQ.f7 _k5 5 m3 m4 ie high.w5 q0 y2 y3 t1
          ·rcases step53 r (89) with y4|y4
           ·exact _P fun z=>FQ.f6 _k4 8 m3 m4 ie high.w5 q0 j4 y4
           ·rcases splitGap53 h.q.hp (by decide) (44) with y3|y3
            ·exact _P fun z=>FQ.f2 _k0 1 m2 y4 y3
            ·rcases splitMultiple53 hb0 (by decide) (2) with o3|o3
             ·exact FQ.g13 _k10 30 m5 m3 m4 x6 w7 ut ay hg ie hw high.eq q8 o3
             ·exact FQ.g13 _k10 31 m5 m4 x4 w7 ut ay ie high.eq high.w5 j7 q0 y3 o3
    ·exact FQ.g13 _k11 0 m3 m4 x4 x6 w7 ut ay ie lm high.eq q8 q0 q7
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·exact _P fun z=>FQ.f8 _k6 3 m3 ay ie lm high.eq q8 q3
     ·rcases step53 k (255) with q4|q4
      ·exact _P fun z=>FQ.f10 _k8 2 m3 m4 x5 x6 ya ie high.eq q8 q0 q3 q4
      ·rcases step53 r (257) with q5|q5
       ·rcases step53 w (513) with q6|q6
        ·exact FQ.g13 _k11 1 m3 x4 x6 w7 ut ya ie high.eq q8 q0 q7 q3 q6
        ·exact _P fun z=>FQ.f7 _k5 6 m3 m4 ie lm high.eq q0 q5 q6
       ·rcases splitGap53 h.q.hp (by decide) (128) with q6|q6
        ·exact _P fun z=>FQ.f2 _k0 2 m2 q5 q6
        ·exact FQ.g13 _k11 2 m3 m4 x4 x6 w7 ut ay ie high.eq high.w5 q0 q7 q6
    ·exact FQ.g13 _k11 3 m3 m4 x4 x6 w7 ut ay cm ie lm high.eq q8 q7
  ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
   ·exact _P fun z=>FQ.f7 _k5 2 m3 m4 hg ie lm high.eq q8 q2
   ·rcases h.bucket hg with q0|⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·rcases step53 k (85) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·exact _P fun z=>FQ.f10 _k8 0 m3 m4 x5 x6 ay hg ie high.eq q8 q3 q5
       ·exact _P fun z=>FQ.f7 _k5 3 m3 m4 ie high.w5 q2 q0 q4 q5
      ·rcases h.vCases with q5|⟨q5,o9,t6,t0,t7,t3⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact _P fun z=>FQ.f7 _k5 4 m1 ay hg high.eq q8 q3 q4 q6
        ·exact FQ.g13 _k10 27 m5 x4 w7 ut ay ie lm high.eq q2 q0 q3 q5 q6
       ·exact _P fun z=>FQ.f6 _k4 4 ie high.w2 q8 q5 o9
     ·rcases step53 k (85) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·exact _P fun z=>FQ.f9 _k7 1 m3 m4 x5 x6 hg ie high.eq q8 q4 q5
       ·exact _P fun z=>FQ.f7 _k5 3 m3 m4 ie high.w5 q2 q0 q4 q5
      ·rcases step53 w (173) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact _P fun z=>FQ.f6 _k4 5 m1 hg high.eq q8 q4 q5 q6
        ·exact FQ.g13 _k10 28 m5 m4 x4 w7 ut ya ie high.eq high.w5 j7 q0 q3 q6
       ·rcases splitGap53 h.q.hp (by decide) (43) with q6|q6
        ·exact _P fun z=>FQ.f6 _k4 6 m2 m3 m4 high.w5 q0 q5 q6
        ·rcases step53 w (174) with j4|j4
         ·rcases splitMultiple53 hb0 (by decide) (2) with y2|y2
          ·exact _P fun z=>FQ.f6 _k4 7 m1 hg high.eq q8 q4 j4 y2
          ·exact FQ.g13 _k10 29 m5 x4 w7 ut ay ie high.eq high.w5 j7 q0 q6 j4 y2
         ·rcases step53 k (86) with y2|y2
          ·rcases step53 r (89) with y4|y4
           ·exact _P fun z=>FQ.f6 _k4 8 m3 m4 ie high.w5 q0 j4 y4
           ·rcases splitGap53 h.q.hp (by decide) (44) with y3|y3
            ·exact _P fun z=>FQ.f2 _k0 1 m2 y4 y3
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with o3|o3
             ·exact _P fun z=>FQ.f10 _k8 1 m3 x5 x6 ay ie high.eq q0 j4 y2 y3 o3
             ·rcases splitMultiple53 hb0 (by decide) (2) with t1|t1
              ·exact _P fun z=>FQ.f9 _k7 2 m3 m4 x5 x6 hg ie high.eq q8 y2 t1
              ·exact _P fun z=>FQ.f7 _k5 5 m3 m4 ie high.w5 q0 y2 y3 t1
          ·rcases step53 r (89) with y4|y4
           ·exact _P fun z=>FQ.f6 _k4 8 m3 m4 ie high.w5 q0 j4 y4
           ·rcases splitGap53 h.q.hp (by decide) (44) with y3|y3
            ·exact _P fun z=>FQ.f2 _k0 1 m2 y4 y3
            ·rcases splitMultiple53 hb0 (by decide) (2) with o3|o3
             ·exact FQ.g13 _k10 30 m5 m3 m4 x6 w7 ut ay hg ie hw high.eq q8 o3
             ·exact FQ.g13 _k10 31 m5 m4 x4 w7 ut ay ie high.eq high.w5 j7 q0 y3 o3
    ·exact FQ.g13 _k11 0 m3 m4 x4 x6 w7 ut ay ie lm high.eq q8 q0 q7
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·exact _P fun z=>FQ.f8 _k6 3 m3 ay ie lm high.eq q8 q3
     ·rcases step53 k (255) with q4|q4
      ·exact _P fun z=>FQ.f10 _k8 2 m3 m4 x5 x6 ya ie high.eq q8 q0 q3 q4
      ·rcases step53 r (257) with q5|q5
       ·rcases step53 w (513) with q6|q6
        ·exact FQ.g13 _k11 1 m3 x4 x6 w7 ut ya ie high.eq q8 q0 q7 q3 q6
        ·exact _P fun z=>FQ.f7 _k5 6 m3 m4 ie lm high.eq q0 q5 q6
       ·rcases splitGap53 h.q.hp (by decide) (128) with q6|q6
        ·exact _P fun z=>FQ.f2 _k0 2 m2 q5 q6
        ·exact FQ.g13 _k11 2 m3 m4 x4 x6 w7 ut ay ie high.eq high.w5 q0 q7 q6
    ·exact FQ.g13 _k11 3 m3 m4 x4 x6 w7 ut ay cm ie lm high.eq q8 q7
theorem stableE128_1_63:EvenRules53 128 ⟨324969157,162472158,-250649348,71175335,54149939,-125324674,-71690598,10785068,18049058,107146881,0,20000000500,5026,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m2:=h.q.he.2;have m3:=h.q.hv.1;have m5:=h.q.hc;have m7:=h.q.hi;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q1|q1|q1
  ·rcases h.zeros60 with ⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0,j5,j8⟩|⟨q2,j0,j5,j8⟩|⟨q2,j0,j5,j8⟩|⟨q2,j0,j5,j8⟩|⟨q2,j0,j5,j8⟩
   ·exact FQ.g12 _k9 9 m5 m7 m3 x4 x6 yn ay ezr erz az q1 q2
   ·rcases step53 w (0) with q0|q0
    ·exact FQ.g12 _k9 10 m5 m7 x4 w7 un yn ezr kwz q1 q0
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exact FQ.g12 _k9 11 m5 m3 x6 w7 ut ay ez erz q1 j0 q0 q3
     ·exact FQ.g12 _k9 12 m5 m7 m3 x4 x6 w7 ut ay ez q1 j0 q3
   ·rcases h.vCases with q0|⟨q0,q7,j9,y0,o0,o4⟩
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exact _P fun z=>FQ.f5 _k3 2 m2 q1 j0 j5 q3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·exact FQ.g12 _k9 13 m5 m7 x4 w7 ut ay az q1 j0 q0 q3 q4
      ·exact FQ.g12 _k9 14 m5 m2 m7 x4 x6 w7 ut q1 q0 q3 q4
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     exact FQ.g12 _k9 15 m5 m7 x4 w7 yn kz q0 o4 ve vr vw
   ·rcases h.vCases with q0|⟨q0,q7,j9,y0,o0,o4⟩
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exact _P fun z=>FQ.f5 _k3 2 m2 q1 j0 j5 q3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·exact FQ.g12 _k9 13 m5 m7 x4 w7 ut ay az q1 j0 q0 q3 q4
      ·exact FQ.g12 _k9 14 m5 m2 m7 x4 x6 w7 ut q1 q0 q3 q4
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     exact FQ.g12 _k9 15 m5 m7 x4 w7 yn kz q0 o4 ve vr vw
   ·rcases h.vCases with q0|⟨q0,q7,j9,y0,o0,o4⟩
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exact _P fun z=>FQ.f5 _k3 2 m2 q1 j0 j5 q3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·exact FQ.g12 _k9 13 m5 m7 x4 w7 ut ay az q1 j0 q0 q3 q4
      ·exact FQ.g12 _k9 14 m5 m2 m7 x4 x6 w7 ut q1 q0 q3 q4
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     exact FQ.g12 _k9 15 m5 m7 x4 w7 yn kz q0 o4 ve vr vw
   ·rcases h.vCases with q0|⟨q0,q7,j9,y0,o0,o4⟩
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exact _P fun z=>FQ.f5 _k3 2 m2 q1 j0 j5 q3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·exact FQ.g12 _k9 13 m5 m7 x4 w7 ut ay az q1 j0 q0 q3 q4
      ·exact FQ.g12 _k9 14 m5 m2 m7 x4 x6 w7 ut q1 q0 q3 q4
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     exact FQ.g12 _k9 15 m5 m7 x4 w7 yn kz q0 o4 ve vr vw
   ·rcases h.vCases with q0|⟨q0,q7,j9,y0,o0,o4⟩
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exact _P fun z=>FQ.f5 _k3 2 m2 q1 j0 j5 q3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·exact FQ.g12 _k9 13 m5 m7 x4 w7 ut ay az q1 j0 q0 q3 q4
      ·exact FQ.g12 _k9 14 m5 m2 m7 x4 x6 w7 ut q1 q0 q3 q4
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     exact FQ.g12 _k9 15 m5 m7 x4 w7 yn kz q0 o4 ve vr vw
  ·exact FQ.g12 _k9 16 m5 h.q.he.1 m7 m3 x4 un ut yn ay erz az q1
  ·exact FQ.g12 _k9 17 m5 m2 m7 x4 x6 un ut yn ez kwz q1
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m2:=h.q.he.2;have m5:=h.q.hc;have m7:=h.q.hi;have x4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q1|q1
  ·rcases h.vCases with q2|⟨q2,j0,j5,j8,o7,y8⟩
   ·exact FQ.g13 _k11 4 m5 m2 m7 x4 h.so un ut ue yn hg hw q2
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·rcases step53 w (-1) with q3|q3
     ·rcases step53 k (1) with q4|q4
      ·exact FQ.g13 _k11 5 m5 m2 m7 x4 w7 yn hg q2 j5 j8 y8 q4
      ·exact FQ.g13 _k11 6 m5 m2 m7 x4 w7 yn hg q2 j5 y8 q3 q4
     ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
      ·exact _P fun z=>FQ.f4 _k2 1 m2 j8 q0 q3 q4
      ·exact FQ.g13 _k11 7 m5 m7 x4 h.so w7 yn hg ie q1 q2 y8 q4
    ·exact _P fun z=>FQ.f5 _k3 3 h.q.hv.2 hw q1 q2 q0
  ·rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·exact FQ.g13 _k11 8 m5 m2 m7 x4 un ut uv yn hg q1 q2 q0
    ·exact FQ.g13 _k11 9 m5 m2 m7 x4 un ut uv yn hg hw q2 q0
   ·rcases step53 k (3) with q0|q0
    ·rcases h.vCases with q3|⟨q3,j6,y6,o2,t2,o8⟩
     ·exact FQ.g13 _k11 10 m5 m2 m7 x4 h.so un ut yn hg hw q1 q3
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·exact FQ.g13 _k11 11 m5 m2 m7 x4 w7 yn hg q1 q3 o2 o8 q4
      ·exact _P fun z=>FQ.f5 _k3 4 h.q.hv.2 hw q0 q3 q4
    ·rcases splitGap53 h.q.hp (by decide) (1) with q3|q3
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·exact FQ.g13 _k11 12 m5 m2 m7 x4 un ut uv yn hg q0 q3 q4
      ·exact FQ.g13 _k11 13 m5 m2 m7 x4 un ut uv yn hg hw q3 q4
     ·rcases step53 k (4) with q4|q4
      ·rcases h.vCases with q5|⟨q5,o9,t6,t0,t7,t3⟩
       ·exact FQ.g13 _k11 14 m5 m2 m7 x4 h.so un ut yn hg hw q0 q5
       ·exact FQ.g13 _k11 15 m5 m7 x4 w7 yn hg ie q3 q4 q5 t0 t3
      ·rcases splitGap53 h.q.hp (by decide) (2) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (0) with q6|q6
        ·exact FQ.g13 _k11 16 m5 m2 m7 x4 un ut uv yn hg q4 q5 q6
        ·exact FQ.g13 _k11 17 m5 m2 m7 x4 un ut uv yn hg hw q5 q6
       ·exact FQ.g13 _k11 18 m5 m2 m7 x4 h.so un ut uv yn hg hw q5
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m1:=h.q.he.1;have m2:=h.q.he.2;have m3:=h.q.hv.1;have m4:=h.q.hv.2;have m5:=h.q.hc;have m7:=h.q.hi;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q1|⟨q1,q8,j7,y5,o6,y1⟩
  ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
   ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
    ·exact _P fun z=>FQ.f9 _k7 3 m2 m3 m4 h.q.ha h.b0 x6 hg high.eq q2 q0
    ·exact FQ.g13 _k11 19 m2 m3 h.q.ha x4 un ut yn cm hg lm high.w2 q2 q0
   ·rcases h.bucket hg with q0|⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q3,j6⟩|⟨q3,j6,y6,o2⟩|⟨q3,j6,y6,o2⟩|⟨q3,j6,y6,o2,t2⟩|⟨q3,j6,y6,o2,t2⟩
     ·exact FQ.g13 _k11 20 m5 m1 m7 x4 x6 av ay lm high.eq q1 q2 q0 q3
     ·rcases step53 k (85) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·exact FQ.g13 _k11 21 m5 m2 m7 x4 x6 w7 ut yn hg la high.eq q1 q5
       ·exact _P fun z=>FQ.f6 _k4 9 high.eq q2 q0 j6 q4 q5
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact FQ.g13 _k11 22 m5 m2 m7 x4 w7 ut yn ay high.eq q1 q0 q4 q6
        ·exact FQ.g13 _k11 23 m5 m7 x4 w7 ut ay high.eq q1 q2 q0 j6 q5 q6
       ·rcases step53 w (171) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with j4|j4
         ·exact FQ.g13 _k11 24 m5 m2 m7 x4 w7 ut ay high.eq q1 q0 q4 q5 j4
         ·exact FQ.g13 _k11 25 m5 m2 m7 x4 w7 ut ya hg high.eq q1 q5 q6 j4
        ·rcases splitMultiple53 hb0 (by decide) (2) with j4|j4
         ·exact FQ.g13 _k11 26 m5 m2 m7 m3 x4 x6 w7 ut ay high.eq q0 q6 j4
         ·exact FQ.g13 _k11 27 m5 m7 x4 w7 ut ay high.eq q1 q0 j6 y6 q6 j4
     ·rcases step53 a (2) with q4|q4
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·exact _P fun z=>FQ.f8 _k6 4 m7 ay high.eq q1 q2 q0 j6 y6 q5
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact _P fun z=>FQ.f9 _k7 0 m2 m7 m3 h.b0 x6 hg high.eq y6 q4 q6
        ·exact FQ.g13 _k11 28 m5 m7 x4 w7 ut high.eq q1 q2 q0 j6 q4 q5 q6
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·exact FQ.g13 _k11 29 m5 m2 m7 m3 x4 x6 w7 ut ay hg high.eq y6 q5
       ·rcases step53 p (373) with q6|q6
        ·rcases step53 e (0) with j4|j4
         ·exact _P fun z=>FQ.f3 _k1 0 m7 q1 j6 j4
         ·exact FQ.g13 _k11 30 m5 m7 x4 w7 ut ay high.w5 q1 q2 q0 q4 q5 j4
        ·rcases step53 e (0) with j4|j4
         ·exact _P fun z=>FQ.f3 _k1 0 m7 q1 j6 j4
         ·exact FQ.g13 _k11 30 m5 m7 x4 w7 ut ay high.w5 q1 q2 q0 q4 q5 j4
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exact _P fun z=>FQ.f6 _k4 10 m1 ay high.eq q2 q0 j6 q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·exact FQ.g13 _k11 31 m5 m2 m3 x6 w7 ut ay hg ie hw high.eq j6 q5
       ·rcases splitGap53 h.q.hp (by decide) (43) with q6|q6
        ·rcases step53 k (106) with j4|j4
         ·exact FQ.g13 _k12 0 m5 x4 w7 ut ay ie lm high.eq q1 q2 q0 q5 j4
         ·exact FQ.g13 _k12 1 m5 x4 w7 ut ya lm high.eq q1 q0 j6 q4 q6 j4
        ·rcases step53 k (106) with j4|j4
         ·exact _P fun z=>FQ.f7 _k5 7 m3 m4 ie high.w5 q0 q5 q6 j4
         ·exact FQ.g13 _k12 2 m5 m1 m7 x4 w7 ut ay high.eq high.w5 q1 q0 q6 j4
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exact _P fun z=>FQ.f6 _k4 10 m1 ay high.eq q2 q0 j6 q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·exact FQ.g13 _k11 31 m5 m2 m3 x6 w7 ut ay hg ie hw high.eq j6 q5
       ·rcases splitGap53 h.q.hp (by decide) (43) with q6|q6
        ·rcases step53 k (106) with j4|j4
         ·exact FQ.g13 _k12 0 m5 x4 w7 ut ay ie lm high.eq q1 q2 q0 q5 j4
         ·exact FQ.g13 _k12 1 m5 x4 w7 ut ya lm high.eq q1 q0 j6 q4 q6 j4
        ·rcases step53 k (106) with j4|j4
         ·exact _P fun z=>FQ.f7 _k5 7 m3 m4 ie high.w5 q0 q5 q6 j4
         ·exact FQ.g13 _k12 2 m5 m1 m7 x4 w7 ut ay high.eq high.w5 q1 q0 q6 j4
    ·exact FQ.g13 _k12 3 m7 x4 x6 un ut yn lm la high.eq high.w2 q1 q0 q7
    ·exact FQ.g13 _k12 4 m7 x4 x6 un ut yn lm la high.eq high.w2 q1 q0 q7
    ·exact FQ.g13 _k12 5 m7 x4 x6 un ut yn cm lm la high.eq high.w2 q1 q7
  ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
   ·rcases splitGap53 h.q.hp (by decide) (51) with q0|q0
    ·exact _P fun z=>FQ.f6 _k4 11 m2 hg high.eq q8 y5 q2 q0
    ·exact FQ.g13 _k12 6 m7 x4 x6 w7 yn cm ie high.eq q1 q8 y1 q2 q0
   ·rcases h.bucket hg with q0|⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7⟩
    ·exact FQ.g13 _k12 7 m5 m2 m7 x4 w7 yn high.eq high.w2 q1 q8 y1 q2 q0
    ·exact FQ.g13 _k12 8 m2 m7 x4 x6 w7 yn high.eq high.w2 q1 q8 y1 q0 q7
    ·rcases splitGap53 h.q.hp (by decide) (128) with q3|q3
     ·exact _P fun z=>FQ.f7 _k5 8 m2 m4 high.eq high.w2 q1 q8 q0 q3
     ·exact FQ.g13 _k12 9 m7 x4 x6 w7 yn ie high.eq q1 q8 y1 q0 q7 q3
    ·exact FQ.g13 _k12 10 m2 m7 x4 x6 w7 yn cm high.eq high.w2 q1 q8 y1 q7
theorem stableE128_2_63:EvenRules53 128 ⟨2278871317,1039323764,-1175189937,543944485,415837544,-959781429,-547214650,92465117,134647870,515896669,0,20000000500,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m2:=h.q.he.2;have m3:=h.q.hv.1;have m5:=h.q.hc;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q1|q1|q1
  ·rcases h.zeros60 with ⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0,j5,j8⟩|⟨q2,j0,j5,j8⟩|⟨q2,j0,j5,j8⟩|⟨q2,j0,j5,j8⟩|⟨q2,j0,j5,j8⟩
   ·exact FQ.g12 _k9 18 m5 m3 x4 x6 yn ay ez ezr erz az q1 q2
   ·rcases step53 w (0) with q0|q0
    ·exact FQ.g12 _k9 19 m5 h.q.hi m3 x4 w7 un yn ezr kwz q1 q0
    ·exact FQ.g12 _k9 20 m5 m3 x4 x6 w7 ut ay ez erz q1 j0 q0
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact _P fun z=>FQ.f5 _k3 2 m2 q1 j0 j5 q0
    ·exact FQ.g12 _k9 21 m5 m2 m3 h.b0 x4 x6 w7 ut ay az q1 q0
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact _P fun z=>FQ.f5 _k3 2 m2 q1 j0 j5 q0
    ·exact FQ.g12 _k9 21 m5 m2 m3 h.b0 x4 x6 w7 ut ay az q1 q0
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact _P fun z=>FQ.f5 _k3 2 m2 q1 j0 j5 q0
    ·exact FQ.g12 _k9 21 m5 m2 m3 h.b0 x4 x6 w7 ut ay az q1 q0
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact _P fun z=>FQ.f5 _k3 2 m2 q1 j0 j5 q0
    ·exact FQ.g12 _k9 21 m5 m2 m3 h.b0 x4 x6 w7 ut ay az q1 q0
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact _P fun z=>FQ.f5 _k3 2 m2 q1 j0 j5 q0
    ·exact FQ.g12 _k9 21 m5 m2 m3 h.b0 x4 x6 w7 ut ay az q1 q0
  ·exact FQ.g12 _k9 22 m5 h.q.he.1 m3 h.q.hv.2 x4 un ut yn ay erz az q1
  ·exact FQ.g12 _k9 23 m5 m2 m3 h.b0 x4 x6 un ut yn kwz q1
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m2:=h.q.he.2;have m3:=h.q.hv.1;have m4:=h.q.hv.2;have m5:=h.q.hc;have m7:=h.q.hi;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q1|q1
  ·rcases h.vCases with q2|⟨q2,j0,j5,j8,o7,y8⟩
   ·rcases step53 k (0) with q0|q0
    ·rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
     ·rcases step53 b (0) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (-1) with q5|q5
       ·exact FQ.g13 _k12 11 m5 m2 m7 h.q.hK x6 un ut yn hg q2 q4 q5
       ·exact FQ.g13 _k12 12 m5 m3 h.q.hs x6 un ut ue yn hg q0 q4 q5
      ·exact FQ.g13 _k12 13 m5 m2 m3 x4 x6 re un ut yn hg q3 q4
     ·exact _P fun z=>FQ.f5 _k3 5 m3 m4 hw q0 q3
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·exact FQ.g13 _k12 14 m5 m2 m7 x4 un ut yn hg q2 q0 q3 q4
      ·exact _P fun z=>FQ.f5 _k3 6 m3 m4 hw q1 q4
     ·rcases step53 k (1) with q4|q4
      ·exact FQ.g13 _k12 15 m5 m2 m3 m4 x4 x6 un ut yn hg q3 q4
      ·exact FQ.g13 _k12 16 m5 m2 m7 x4 x6 un ut yn hg hw q2 q4
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·exact FQ.g13 _k12 17 m5 m2 m7 x4 x6 h.pay.pole.1 yn hg q2 j5 y8 q0
    ·exact _P fun z=>FQ.f5 _k3 3 m4 hw q1 q2 q0
  ·rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·exact FQ.g13 _k12 18 m5 m2 m7 x4 un ut uv yn hg q1 q2 q0
    ·exact FQ.g13 _k12 19 m5 m2 m4 x4 un ut uv yn hg hw q2 q0
   ·rcases step53 k (3) with q0|q0
    ·rcases h.vCases with q3|⟨q3,j6,y6,o2,t2,o8⟩
     ·exact FQ.g13 _k12 20 m5 m2 m7 x4 x6 un ut yn hg hw q1 q3
     ·exact FQ.g13 _k12 21 m5 m2 m7 x4 h.pay.pole.1 yn hg q2 q0 q3 o2 o8
    ·exact FQ.g13 _k12 22 m5 m2 m7 x4 x6 un ut uv yn hg hw q0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m2:=h.q.he.2;have m3:=h.q.hv.1;have m4:=h.q.hv.2;have m7:=h.q.hi;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q1|⟨q1,q8,j7,y5,o6,y1⟩
  ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
   ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
    ·exact _P fun z=>FQ.f9 _k7 3 m2 m3 m4 h.q.ha h.b0 x6 hg high.eq q2 q0
    ·exact FQ.g13 _k12 23 m2 m3 m4 x4 un ut yn cm hg high.w2 q2 q0
   ·rcases h.bucket hg with q0|⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
     ·exact FQ.g13 _k12 24 h.q.hc m2 m7 m3 x4 x6 un ut yn hg la high.eq q3
     ·exact FQ.g13 _k12 25 h.q.hc m7 x4 un ut ay lm high.eq high.w5 q1 q2 q0 q3
    ·exact FQ.g13 _k12 26 m2 m7 x4 x6 un ut yn lm la high.eq q1 q0 q7
    ·rcases step53 r (256) with q3|q3
     ·rcases h.mains60 high.toHigh53 with ⟨q4,y9⟩|⟨q4,y9,t8,t9⟩|⟨q4,y9,t8,t9⟩|⟨q4,y9,t8,t9,w4⟩|⟨q4,y9,t8,t9,w4⟩
      ·exact FQ.g13 _k12 27 m3 m4 x4 av yn ie lm la high.eq q0 q7 q3 q4
      ·rcases splitGap53 h.q.hp (by decide) (127) with q5|q5
       ·exact _P fun z=>FQ.f6 _k4 1 m2 m3 m4 h.q.ha lm q0 q5
       ·exact FQ.g13 _k12 28 m3 x4 w7 ut yn ie lm la high.w2 q0 q7 q3 q5
      ·rcases splitGap53 h.q.hp (by decide) (127) with q5|q5
       ·exact _P fun z=>FQ.f7 _k5 9 m2 h.q.ha lm high.eq high.w2 q0 y9 q5
       ·exact _P fun z=>FQ.f4 _k2 2 m7 q1 q3 y9 q5
      ·exact _P fun z=>FQ.f7 _k5 10 m3 m4 ie lm high.eq q0 q3 y9
      ·exact _P fun z=>FQ.f7 _k5 10 m3 m4 ie lm high.eq q0 q3 y9
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (7) with q5|q5
       ·exact FQ.g13 _k12 29 m2 m7 m3 x4 x6 un ut yn la high.eq q0 q7 q5
       ·exact FQ.g13 _k12 30 m2 m7 x4 un ut ay high.eq q1 q0 q7 q3 q4 q5
      ·rcases step53 k (256) with q5|q5
       ·exact FQ.g13 _k12 31 m2 m3 x4 x6 un ut lm high.eq q0 q7 q3 q4 q5
       ·exact FQ.g13 _k13 0 m2 m7 x4 un ut ay high.eq high.w5 q1 q0 q7 q4 q5
    ·exact FQ.g13 _k13 1 m2 m7 x4 x6 un ut yn cm lm la high.eq q1 q7
  ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
   ·exact FQ.g13 _k13 2 m2 m7 x4 x6 w7 yn cm hg high.eq q1 q8 y1 q2
   ·rcases h.bucket hg with q0|⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7⟩
    ·exact FQ.g13 _k13 3 h.q.hc m2 m7 x4 w7 yn high.eq high.w2 q1 q8 y1 q2 q0
    ·exact FQ.g13 _k13 4 m2 m7 x4 x6 w7 yn high.eq high.w2 q1 q8 y1 q0 q7
    ·exact FQ.g13 _k13 5 m2 m7 x4 x6 w7 yn high.eq high.w2 q1 q8 y1 q0 q7
    ·exact FQ.g13 _k13 6 m2 m7 x4 x6 w7 yn cm high.eq high.w2 q1 q8 y1 q7
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStableE12863
section ProofsStationaryG32Bound64
namespace ProximityPrize.SubmissionBinaryLower
namespace _F901_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hV:=a (a (a (a (a (a (a (m 31351801 (s v0 v1)) (m 15676026 v1)) (m (-24569925) v2)) (m 5465953 v3)) (m 6819610 (s v4 v5))) (m (-12284962) v6)) (m (-3221285) (s v7 v5))) (m 138180 v8)
def hW:=m 4 (a (s v3 v4) v7)
def hX:=a (a (a (a (a (a (a (m 35266273 (s v0 v1)) (m 2633261 v1)) (m (-30632811) v2)) (m 7130991 v3)) (m 8186014 (s v4 v5))) (m (-15316406) v6)) (m (-4349901) (s v7 v5))) (m 216028 v8)
def hY:=m 2 (k 32)
def hZ:=a (a hV (m 7981269 v6)) (m 5000000000 v9)
def i0:=s v4 v6
def i1:=m 3 (k 32)
def i2:=m 20 v10
def i3:=m 383907 v11
def i4:=m 244161 v12
def i5:=a (s (m 4 v2) (m 3 v0)) v1
def i6:=s (a (m 3 v4) v1) (m 2 v0)
def i7:=m 5000000000 v9
def i8:=m 4 (a (s v0 v1) v2)
def i9:=m 4 (k 32)
def ia:=m (-2) (k 32)
def ib:=a (a (a hZ (m (-3741856) v13)) i2) i3
def ic:=a (a (a hZ (m (-3741856) v14)) i2) i3
def ie:=a z0 z1
def ig:=s (a (a (s (m 2 v4) v7) z1) v6) v13
def ih:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def bz:=T (a (a (a (a hX i7) i2) (m 478639 v11)) (m 256891 v12)) z0
def j:=L z0 v8
def c:=L v1 v0
def i:=L i5 (s (m 2 v3) v7)
def b:=L z0 v10
def cM:=L v6 v4
def f:=L z0 v5
def cO:=L (a (a v6 v0) v2) z1
def d8:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bJ:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cd:=E (a (s v3 v4) v7) z0
def y:=L z0 v11
def ce:=L z0 v12
def ds:=L (k 2) v9
def cs:=L z0 v6
def bb:=L z0 v2
def cL:=L z0 v4
def x:=L z0 v9
def d:=L (m 2 v5) v9
def gq:=L v3 (n z1)
def h:=L z0 v0
def gB:=L v4 z0
def fl:=L (a (n z1) z1) v3
def gK:=L v13 (a z1 (s v13 v14))
def fp:=L v3 (s v13 (m 2 v7))
def eL:=L ie v4
def z:=L v2 z0
def h6:=L (s v13 v14) (m 2 z0)
def r:=L (a v0 v2) z1
def fy:=L v6 z0
def fB:=L ie v6
def bd:=E v2 z1
def br:=E v13 z1
def be:=L v5 z0
def hH:=E v6 z0
def hI:=L (k 2) v4
def hJ:=L (a (s v13 (m 2 v7)) z1) v3
def hK:=L (a v4 (m 2 v7)) (m 2 v13)
def g:=L (n (k 32)) v11
def bi:=E hW (k 32)
def cu:=L (m (-4) (k 32)) v12
def eb:=E hW hY
def dx:=L (m (-8) (k 32)) v12
def ec:=L i1 hW
def b5:=L (m (-12) (k 32)) v12
def eO:=L (m 2 v2) (a v3 v0)
def fC:=L z0 (a (a v3 v7) v0)
def fD:=L hW (n (k 32))
def fE:=L (m 3 hW) v12
def b9:=T (a (a (a (a (a (a hX (m 10562446 v6)) i7) (m (-4226529) v13)) i2) (m 478639 v11)) (m 256891 v12)) z0
def e:=L v6 z1
def cN:=L (n v0) v3
def o:=L (a v2 v5) z1
def bj:=L (s v13 (k 32)) v8
def bI:=L (k 32) v13
def cf:=L (a (m (-12) (k 32)) (m 3 hW)) v12
def cv:=L (s (m 2 v13) v0) v4
def A:=T (a (a (a (a (a (a hX (m 10562446 v6)) i7) (m (-4226529) v14)) i2) (m 478639 v11)) (m 256891 v12)) z0
def bf:=L z0 v13
def M:=L (a v2 (m 3 v5)) v13
def bT:=L (s v14 (k 32)) v8
def b6:=L (k 32) v14
def hL:=L hW z0
def bU:=L (a (m 2 v14) v13) (a v7 v4)
def cg:=L v13 v4
def ed:=L hY v13
def hM:=L hY i8
def hN:=L i8 (k 32)
def hO:=L (a (k 32) v6) v4
def eP:=L hY hW
def dy:=L (s (m 3 hW) (m 15 (k 32))) v12
def d6:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def d7:=L v7 v4
def fF:=L (m 5 (k 32)) hW
def dz:=L (m 7 (k 32)) hW
def bV:=E v3 (s v4 v7)
def fG:=L v15 (k 32)
def ee:=L (m (-5) (k 32)) v12
def cw:=L (m 4 (s (s (a v13 (m 2 v14)) v7) v4)) v15
def bA:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def fH:=L v14 (k 32)
def cx:=L (s (m 4 v13) (m 2 (a v4 v0))) v14
def fI:=L v15 hY
def cy:=L hY v11
def ef:=L hY v12
def fJ:=L v14 hY
def fK:=L v15 i1
def ch:=L (m 9 (k 32)) v12
def fL:=L v14 i1
def bW:=L z0 v1
def hP:=L (s (s (m 2 v5) v3) (m 6 v0)) (m 4 v2)
def hQ:=L v4 v3
def fM:=L (a v0 v1) v4
def hR:=E v2 (s v3 v5)
def fN:=L v5 z1
def hS:=L v2 (n z1)
def bg:=E v13 (k 32)
def dA:=L i9 v11
def hT:=L (a z1 z1) v7
def hU:=L v1 z1
def eT:=L (k 2) v0
def fO:=L (s v0 v1) (m 2 z0)
def bh:=L (a v0 v2) v6
def eU:=L (m 2 ie) i0
def eV:=L (s v15 (k 32)) v11
def eW:=L hY v14
def eX:=L (a (m (-3) (k 32)) (m 3 v15)) v12
def eY:=L (m 2 v2) v4
def eZ:=L (s v14 (k 32)) v11
def f0:=L (a (m (-3) (k 32)) (m 3 v14)) v12
def f1:=L i5 (s (m 2 v3) v5)
def f2:=L (k 32) v7
def f3:=L (a v4 z1) v5
def f4:=E v5 (s (a (m 2 v7) v6) v4)
def fP:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 32))
def fQ:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 32))
def W:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v13) v0)
def f5:=L (a v4 z1) v7
def l:=E v7 (s (a (m 2 v14) v13) v4)
def f6:=L (m (-9) (k 32)) v12
def dq:=E hW i1
def dr:=L (m (-6) (k 32)) v12
def f7:=L i0 (m 2 (k 14))
def ew:=L (m 2 (a (k 14) z1)) i0
def f8:=E hW i9
def q:=L (m (-3) (k 32)) v12
def cG:=E hW (m 5 (k 32))
def cH:=L (m 0 (k 32)) v12
def fR:=L v4 (k 22)
def cI:=E v14 (k 32)
def f9:=L (a (k 22) z1) v4
def fS:=L v13 z1
def fT:=L i0 (m 2 (k 11))
def fU:=L (k 2) v13
def fV:=L i5 (s (m 2 v3) v6)
def fW:=L (k 32) v8
def fX:=E v6 (s (a (m 2 v8) v7) v4)
def fY:=E (m 4 (a (s v3 v4) v6)) (m 5 (k 32))
def fZ:=L (s v4 v5) (m 2 (k 11))
def g0:=L (s (a (a (s (m 2 v4) v6) z1) v5) v7) (s (a (m 3 v5) v2) (m 2 v0))
def g1:=L v2 z1
def g2:=L (k 32) v5
def g3:=E v3 (s (a (m 2 v5) v4) v1)
def g4:=E (m 4 (a (s v0 v1) v3)) (m 5 (k 32))
def g5:=L (s v1 v2) (m 2 (k 11))
def g6:=E v4 z1
def g7:=L (k 4) (s (m 2 v0) v3)
def fa:=L (m 2 (a (k 11) z1)) i0
def bq:=G (m 2 (s (m 3 v4) (m 2 v14))) (a (m 3 (s v13 v0)) v6)
def b2:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def dV:=E hW (m 6 (k 32))
def dt:=L (m 5 v7) (a (a (s (a (m 4 v13) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def fb:=L (m 8 (k 32)) hW
def b3:=E v14 hY
def b4:=E v8 v14
def ey:=L hW (m 9 (k 32))
def ez:=E hW (m 10 (k 32))
def bQ:=L (m 11 (k 32)) hW
def cJ:=L v3 z1
def cK:=L (a v0 v1) z1
def fc:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def g8:=E v5 hY
def g9:=L (s v2 v3) (m 2 (k 20))
def ga:=L z0 v3
def gb:=E v2 (s (a (m 2 v4) v3) v0)
def gc:=E v4 hY
def gd:=L z0 (s (a (s (m 2 v0) v2) v1) v3)
def gf:=L (m 2 (a (k 20) z1)) (s v0 v1)
def gg:=L v0 (k 42)
def gh:=L v13 z0
def eA:=L (a (k 42) z1) v4
def eB:=L z0 (s (a (s (m 2 v4) v7) v6) v13)
def eC:=L (s (a (m 3 v6) v2) (m 2 v0)) ig
def gi:=L ie v13
def dW:=L v1 z0
def gj:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def fd:=L ie v1
def gk:=L v5 (a z1 (s v5 v6))
def eD:=L (a v0 v1) v3
def gl:=G (m 2 (s (m 3 v2) (m 2 v7))) (a (m 3 (s v5 v0)) v3)
def gm:=E v4 (s (a (m 2 v7) v5) v2)
def fe:=L ih z0
def gn:=L (s v5 v6) (m 2 z0)
def ff:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v6 v0)) v4)
def eE:=E v5 (s (a (m 2 v7) v6) v3)
def eF:=E v7 hY
def eG:=L (m 11 (k 32)) (m 4 (a (s v2 v3) v5))
def go:=L v2 (k 44)
def gp:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v13) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v15
def fg:=L (a (k 44) z1) v3
def gr:=L v15 (k 70)
def gs:=L (s v4 v5) v4
def gu:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v4 v0)) v3)
def dX:=E v6 hY
def gv:=L (m 2 ie) (s v4 v5)
def gw:=L v2 (k 43)
def gx:=L (a (k 43) z1) v4
def bR:=E v14 i1
def bS:=L (m 2 v14) (m 3 v8)
def fh:=L hW (m 15 (k 32))
def d5:=E hW (m 16 (k 32))
def gy:=E v5 i1
def gz:=L (s v2 v3) (m 2 (k 31))
def dY:=L (m 2 (a (k 31) z1)) i0
def gA:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def fi:=L ig z0
def eH:=E v13 i1
def eI:=L (m 2 v13) (m 3 v8)
def fj:=L (m 17 (k 32)) hW
def eJ:=L i9 v14
def bc:=L i9 v8
def du:=T (a (a (a (a (a hV i7) i2) i3) (m 2944 v13)) i4) z0
def dZ:=L ia v13
def eK:=L (a v6 v5) (a v4 v0)
def b1:=T (a (a ib (m 2944 v14)) i4) z0
def bn:=L ia v14
def gC:=L i0 (m 2 (k 31))
def gD:=L hW (m 32 (n (k 9)))
def gE:=L (m 32 (a (n (k 9)) z1)) hW
def fk:=E v13 hY
def fm:=E v8 v13
def gF:=L i9 v13
def t:=T (a (a ic (m 2944 v15)) i4) z0
def B:=L ia v15
def dv:=L z0 v14
def ct:=L z0 v15
def gG:=L v3 (k 14)
def gH:=L v4 (k 36)
def gI:=L (a (k 14) z1) v3
def gJ:=L (k 32) v4
def gL:=E i8 (k 32)
def gM:=L (a (m 2 v4) v3) (a v2 v1)
def gN:=L v1 (k 36)
def gO:=E v3 z1
def gP:=L (k 4) (s (m 2 v0) v2)
def fo:=L (a (k 36) z1) v4
def gQ:=L v7 (k 28)
def gR:=L (a (k 28) z1) v1
def gS:=L (k 4) (s (m 2 v0) v1)
def gT:=L v0 (k 16)
def gU:=L (a (k 28) z1) v7
def gV:=L (a (k 16) z1) v3
def e0:=T (a (a ic (m 2944 v16)) i4) z0
def fq:=L (n (k 32)) v16
def e1:=T (a (a ib (m 2944 v15)) i4) z0
def e2:=L (n (k 32)) v15
def gW:=L z0 v16
def gX:=L (k 32) v16
def fr:=L (k 32) v15
def gY:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def fs:=L i1 v14
def gZ:=L (s v14 hY) v15
def e3:=T (a (a (a (a (a hZ (m (-3741856) v15)) i2) i3) (m 2944 v16)) i4) z0
def e4:=L ia v16
def e5:=L z0 (s v13 v14)
def e6:=L (s v13 v14) v13
def e7:=E v7 (s (a (m 2 v15) v13) v4)
def ft:=G (m 2 (s (m 3 v4) (m 2 v15))) (a (m 3 (s v13 v0)) v6)
def fu:=E v15 (k 32)
def fv:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def e8:=E v4 (s (a (m 2 v6) v5) v2)
def h0:=L z0 (s (a (s (m 2 v2) v4) v3) v5)
def fw:=L v2 (k 42)
def h1:=L v3 (k 45)
def h2:=E v15 hY
def h3:=E v8 v15
def eM:=L (a (k 45) z1) v3
def fx:=L v4 z1
def h4:=L (k 2) i6
def h5:=L v2 (k 45)
def h7:=L (s (a (a (s (m 2 v3) v5) z1) v4) v6) i6
def h8:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v6) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v6)) (m 20 i6)) (m 2 v8)
def h9:=L (a (k 45) z1) v2
def ha:=L v8 (k 32)
def hb:=L v5 (k 85)
def hc:=L (a (k 85) z1) v7
def dw:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def hd:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def he:=L v7 (k 85)
def hf:=L v0 z0
def e9:=E v1 z1
def ea:=E v5 z1
def hg:=L (s v2 v3) (m 2 (k 21))
def hh:=L (m 2 (a (k 21) z1)) i0
def hi:=L ih (s (a (m 3 v3) v1) (m 2 v0))
def hj:=E v6 i1
def hk:=L (s v2 v3) hY
def hl:=L (m 2 (a (k 32) z1)) i0
def hm:=L hW (m 32 (k 21))
def eN:=L (m 32 (a (k 21) z1)) hW
def hn:=L i0 (m 2 (k 44))
def ho:=L (m 2 (a (k 44) z1)) i0
def hp:=L v7 (k 176)
def hq:=L hW (m 32 (k 22))
def hr:=L (a (k 176) z1) v7
def fz:=L (m 32 (a (k 22) z1)) hW
def hs:=L i0 (m 2 (k 46))
def ht:=L (m 2 (a (k 46) z1)) i0
def hu:=L hW (m 32 (k 23))
def fA:=L (m 32 (a (k 23) z1)) hW
def hv:=L i0 (m 2 (k 48))
def hw:=L (m 2 (a (k 48) z1)) i0
def hx:=L hW (m 32 (k 24))
def hy:=L (m 32 (a (k 24) z1)) hW
def hz:=L i0 (m 2 (k 50))
def hA:=L (m 2 (a (k 50) z1)) i0
def hB:=L hW (m 32 (k 25))
def hC:=L (m 32 (a (k 25) z1)) hW
def hD:=L i0 (m 2 (k 52))
def hE:=L (m 2 (a (k 52) z1)) i0
def hF:=L hW (m 32 (k 26))
def hG:=L (m 32 (a (k 26) z1)) hW
def w:Int:=20000000000
def D:Int:=11776
def I:Int:=1535628
def J:Int:=976644
def N:Int:=100000000000
def U:Int:=400
def V:Int:=240
def b0:Int:=552720
def b7:Int:=60000000000
def b8:Int:=77928852
def ba:Int:=864112
def bk:Int:=1027564
def bl:Int:=1914556
def bm:Int:=62703100
def bo:Int:=4883220
def bp:Int:=58880
def bs:Int:=7678140
def bt:Int:=10000000000
def bu:Int:=107191588
def bv:Int:=3082692
def bw:Int:=5000000000
def bx:Int:=5743668
def bB:Int:=145738112
def bC:Int:=2929932
def bD:Int:=34748952
def bE:Int:=35328
def bF:Int:=4606884
def bG:Int:=5465953
def bH:Int:=83891204
def bK:Int:=161717956
def bL:Int:=22171912
def bM:Int:=432056
def bN:Int:=513782
def bO:Int:=5137820
def bP:Int:=957278
def bX:Int:=14615837
def bY:Int:=2763600
def bZ:Int:=325539
def ca:Int:=391596144
def cb:Int:=86073860
def cc:Int:=9572780
def ci:Int:=14393300
def cj:Int:=1658160
def ck:Int:=200239724888
def cl:Int:=3836113
def cm:Int:=4320560
def cn:Int:=488322
def co:Int:=522937
def cp:Int:=545468652
def cq:Int:=767814
def cr:Int:=77904832
def cz:Int:=17214772
def cA:Int:=188109300
def cB:Int:=22989231
def cC:Int:=30579116
def cD:Int:=42232664
def cE:Int:=45923568
def cF:Int:=95079200
def cP:=-7483712
def cQ:=-91956924
def cR:Int:=11582984
def cS:Int:=14967424
def cT:Int:=19482213
def cU:Int:=21392973
def cV:Int:=244161
def cW:Int:=25976284
def cX:Int:=276360
def cY:Int:=383907
def cZ:Int:=51120116
def d0:Int:=6494071
def d1:Int:=7663077
def d2:Int:=81020584
def d3:Int:=8607386
def d4:Int:=9996163887
def d9:=-77928852
def da:Int:=130532048
def db:Int:=155833684
def dc:Int:=16397859
def dd:Int:=17940839
def de:Int:=199989793476
def df:Int:=21589950
def dg:Int:=216028
def dh:Int:=229624296
def di:Int:=256891
def dj:Int:=39984655548
def dk:Int:=46033356
def dl:Int:=478639
def dm:Int:=65266024
def dn:Int:=69785012
def dp:Int:=7196650
def dB:=-5465953
def dC:Int:=1105440
def dD:Int:=115224192
def dE:Int:=14414704
def dF:Int:=151695444
def dG:Int:=15307856
def dH:Int:=1953288
def dI:Int:=23016678
def dJ:Int:=2592336
def dK:Int:=3071256
def dL:Int:=3889678
def dM:Int:=39985606700
def dN:Int:=40000000000
def dO:Int:=51947764
def dP:Int:=5962352
def dQ:Int:=59976983322
def dR:Int:=7130991
def dS:Int:=8145008
def dT:Int:=85613576
def dU:Int:=91956924
def eg:=-103703828
def eh:=-22451136
def ei:=-2592336
def ej:=-4320560
def ek:Int:=103457308
def el:Int:=103646984
def em:Int:=106171572
def en:Int:=109284244
def eo:Int:=111876580
def ep:Int:=120127630816
def er:Int:=145876636
def es:Int:=19992327774
def et:Int:=200083867184
def eu:Int:=40025872700
def ev:Int:=79971213400
def eQ:=-136765076
def eR:=-275870772
def eS:Int:=119970097148
@[reducible] def c0:List FQ.C:=[p [hf,eT] [1,1]]
@[reducible] def c1:List FQ.C:=[p [hU,eT,fO] [1,1,1],p [gR,gS,gT] [1,1,2]]
@[reducible] def c2:List FQ.C:=[p [hM,hN] [1,1]]
@[reducible] def c3:List FQ.C:=[p [cJ,c,z,gj,fd] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [ga,gb,gc,gd,gf,gg] [2,-1,-2,1,1,4],p [gJ,gL,gM,gN,gO,gP] [12,1,6,10,-6,2]]
@[reducible] def c5:List FQ.C:=[p [bW,hP,hQ,fM,hR,fN,hS] [6,1,6,6,-7,5,11],p [g1,g2,g3,g4,g5,g6,g7] [10,12,-6,1,10,-6,2],p [cJ,bW,cK,cL,fc,g8,g9] [5,3,3,3,1,-4,6],p [cJ,bW,cK,cL,fc,gy,gz] [5,3,3,3,1,-4,6],p [cJ,h,dw,e9,ea,hi] [2,1,1,-3,1,1],p [eD,dw,e9,ea,fe] [1,1,-5,1,1]]
@[reducible] def c6:List FQ.C:=[p [bW,cK,gs,eD,gu,dX,gv,gw] [3,2,3,1,1,-4,3,6],p [bW,cK,f,fv,e8,dX,h0,fw] [3,3,5,1,-1,-6,1,9],p [cJ,f,fv,e8,dw,dX,hd,fw] [29,24,7,-3,3,-34,12,51],p [cJ,cK,e8,dw,dX,e9,ea,hg] [3,1,-1,1,-2,-5,-1,3],p [cJ,cK,e8,dw,hj,e9,ea,hk] [3,1,-1,1,-2,-5,-1,3]]
@[reducible] def c7:List FQ.C:=[p [bb,r,cs,bW,f1,f2,f3,f4,fP] [14,6,1,2,2,2,5,-1,1],p [bb,r,cs,bW,f1,f2,f3,f4,fQ] [14,6,1,2,2,2,5,-1,1],p [bW,gk,eD,gl,gm,fe,gn] [3,1,3,1,2,2,1],p [bW,cK,fM,ff,eE,eF,eG,go] [12,8,4,4,12,8,3,12],p [fx,ff,eE,eF,eG,dW,h4,h5] [14,4,12,8,3,6,6,12]]
@[reducible] def c8:List FQ.C:=[p [fN,bb,bW,fV,fW,fX,fY,fZ,g0] [7,5,2,2,6,-3,1,1,3],p [fx,eE,eF,eG,dW,h7,h8,h9,ha,hb] [168,-44,-88,9,84,4,4,124,8,164]]
@[reducible] def c9:List FQ.C:=[p [bz,j,c,i,b,cM,f,cO,d8,bJ,cd,y,ce,ds] [1,dg,29683602,2949410,20,2949710,3835513,5898221,3835813,2632662,-1232171,dl,di,bw],p [bz,j,cs,bb,cL,i,b,x,d,cO,cd,y,ce,gq] [2,bM,94632714,325064000,72938250,dm,40,d4,cl,125265526,-56566222,bP,bN,172836288],p [bz,j,h,c,b,x,cM,f,d8,cd,y,ce,gB,fl] [2,bM,5266522,dm,40,bt,1,53593396,30632811,8699802,bP,bN,22960586,22961784],p [bz,j,r,c,i,b,x,d,cd,y,ce,eL,z,fy] [2,bM,10041334,57612096,7653928,40,d4,cl,1045874,bP,bN,15326154,20608576,30632812],p [bz,j,bb,c,b,x,d,cO,bJ,cd,y,ce,eL,fB] [2,bM,2353208,dm,40,d4,cl,17695262,22961784,-14261982,bP,bN,7672226,10024234],p [bz,j,g,bb,r,cL,c,b,cM,f,d,bJ,bi,cu] [4,ba,bl,4706416,35390524,2396,da,80,15342056,dj,w,cE,-7130991,bk],p [bz,j,g,bb,r,cL,c,b,cM,f,d,bJ,eb,dx] [4,ba,bl,4706416,35390524,2396,da,80,15342056,dj,w,cE,-7130991,bk],p [bz,j,g,bb,r,cL,c,b,cM,f,d,bJ,ec,b5] [4,ba,bl,4706416,35390524,2396,da,80,15342056,dj,w,cE,dR,bk],p [bz,j,g,h,c,i,b,f,d,cO,eO,fC,fD,fE] [2,bM,bP,5265324,57620645,7645379,40,es,bt,30632812,25647,15317605,2551661,bN]]
@[reducible] def c10:List FQ.C:=[p [bz,j,h,c,b,x,cd,y,ce,fp,bd,br,be,hH,hI] [1,dg,2633261,32633012,20,bw,-18611883,dl,di,11480892,30632811,11480892,cl,15316406,26797897],p [bz,j,r,c,i,b,x,d,cO,bJ,cd,y,ce,hJ,hK] [6,1296168,20659870,193444864,2353208,120,29988491661,11508339,30072708,61825728,12660242,2871834,1541346,50739772,25369886],p [b9,g,e,r,cN,c,i,b,f,d,o,bj,bI,cf,cv] [1,dl,4753960,12683744,7679265,31365803,1267209,20,10009044118,bw,12880231,dg,6196143,di,5103322],p [b9,g,e,r,c,i,b,f,d,o,bj,bI,bi,b5,cv] [4,bl,19015840,50734976,dD,dG,80,39995220392,w,10564844,ba,45262612,co,bk,30652308],p [b9,g,e,r,c,i,b,f,d,o,bj,cg,bi,b5,ed] [4,bl,19015840,20082668,dD,dG,80,eu,w,41217152,ba,30652308,co,bk,14610304],p [b9,e,r,c,i,b,f,d,o,bj,cg,hO,eP,dy,y] [4,4405536,20082668,dD,dG,80,eu,w,41217152,ba,16042004,14610304,2559755,bk,bl],p [b9,g,e,h,c,b,f,d,o,bj,d6,cg,d7,dy,ec] [4,bl,18318288,8440388,129834496,80,40104396584,w,119741036,ba,697552,16042004,43133360,bk,9864907],p [b9,g,e,h,c,b,f,d,o,bj,d6,cg,d7,fF,cu] [4,bl,18318288,8440388,129834496,80,40104396584,w,119741036,ba,697552,16042004,43133360,6782215,bk],p [b9,g,e,h,c,b,f,d,o,bj,d6,cg,d7,dz,b5] [4,bl,18318288,8440388,129834496,80,40104396584,w,119741036,ba,697552,16042004,43133360,6782215,bk],p [b9,j,c,i,b,cM,f,d,bV,bA,bg,dA,ch,z,fl] [1,dg,32512732,120280,20,4753960,d4,bw,1836920,797567,4226529,dl,di,26961423,8727351],p [b9,j,e,bb,r,c,i,b,f,d,bV,bg,dA,ch,hT] [2,bM,9507920,25369886,25367488,49949019,15317005,40,es,bt,16372028,8453058,bP,bN,cB],p [b9,j,r,c,i,b,x,bh,bV,bg,dA,ch,bd,be,eU] [1,dg,2111550,28806048,3826964,20,bw,2909117,co,4226529,dl,di,10304288,cl,d1],p [b9,j,g,r,c,i,b,f,d,o,bh,bg,dq,dr,ew] [4,ba,bl,8446200,dD,dG,80,eu,w,41217152,11636468,16906116,co,bk,30652308],p [b9,j,g,r,c,i,b,f,d,o,bh,bg,cG,cH,fa] [4,ba,bl,8446200,dD,dG,80,eu,w,41217152,11636468,16906116,co,bk,30652308],p [b9,j,g,e,r,c,b,f,d,o,b2,dt,bg,dz,dx] [12,dJ,bx,26468404,em,ca,V,eS,b7,16130504,61322914,15289558,eo,cU,bv],p [b9,j,g,e,r,c,b,f,d,o,b2,dt,bg,b5,fb] [12,dJ,bx,26468404,em,ca,V,eS,b7,16130504,61322914,15289558,eo,bv,cU],p [b9,g,e,r,c,b,f,d,o,b2,dt,eH,eI,q,fj] [12,bx,26468404,em,ca,V,eS,b7,16130504,61322914,15289558,110148356,ba,bv,cU],p [du,j,h,bb,c,b,f,d,d8,bJ,eO,cd,y,bf,ce] [1,138180,6988788,1201,15675775,20,10003598325,bw,3598325,8686637,601,-5465352,cY,2944,cV],p [du,j,g,dZ,cs,h,c,b,f,d,eK,d8,bJ,bi,cu] [4,b0,I,D,2404,27952750,bm,80,40014390898,w,2402,14390898,bD,dB,J],p [du,j,g,dZ,cs,h,c,b,f,d,eK,d8,bJ,eb,dx] [4,b0,I,D,2404,27952750,bm,80,40014390898,w,2402,14390898,bD,dB,J],p [du,j,g,dZ,cs,h,bb,c,b,f,d,d8,bJ,ec,b5] [4,b0,I,D,2404,27955152,4804,bm,80,40014393300,w,ci,bD,bG,J],p [du,j,g,dZ,e,h,c,b,f,d,cO,eO,fC,fD,fE] [2,cX,cq,5888,10179026,21171824,31351550,40,19992803350,bt,14390898,17374476,dp,1944839,cn]]
@[reducible] def c11:List FQ.C:=[p [bz,j,c,b,x,d,gK,cO,bJ,cd,y,ce,fp,eL,z,h6] [2,bM,dm,40,d4,cl,5012117,12683145,17949667,-19274099,bP,bN,5012117,17696460,12683143,5012117],p [A,g,e,r,bf,c,i,b,f,d,M,bT,b6,hL,cf,bU] [20,cc,cF,bK,dn,cp,bu,U,de,N,bL,cm,103703828,2527379,bO,dU],p [A,g,e,r,bf,c,i,b,f,d,M,bT,b6,bi,b5,bU] [20,cc,cF,bK,dn,cp,bu,U,de,N,bL,cm,103703828,dd,bO,dU],p [b9,j,e,r,c,i,b,f,d,o,bI,bA,y,fH,ee,cx] [2,bM,9507920,25890425,58135033,dR,40,19997087259,bt,4759485,22199250,co,bP,d1,bN,d1],p [b9,j,e,r,c,i,b,f,d,o,bI,bA,fJ,cy,ef,cx] [2,bM,9507920,25890425,58135033,dR,40,19997087259,bt,4759485,22199250,co,d1,bP,bN,d1],p [b9,j,e,r,c,i,b,f,d,o,bI,bA,fL,cy,ch,cx] [2,bM,9507920,25890425,58135033,dR,40,19997087259,bt,4759485,22199250,co,d1,bP,bN,d1],p [b9,e,r,c,i,b,cM,f,d,bj,bV,eY,eZ,ed,f0,cx] [1,3492339,7519291,28806048,3826964,20,1261621,d4,bw,dg,co,3902832,dl,986747,di,1249312],p [A,j,bb,r,i,b,f,d,b6,bh,W,f5,l,eb,y,f6] [4,ba,358375000,123670392,33281048,80,dj,w,80344884,29609660,48625500,151170576,-48625500,33822283,bl,bk],p [A,j,g,e,r,c,i,b,f,d,b6,W,l,dq,dr,f7] [12,dJ,bx,6307748,101465156,263238272,4706416,V,119953966644,b7,72933108,61825728,-61825728,11873099,bv,11085956],p [A,j,e,r,c,i,b,f,d,o,b6,W,l,f8,y,q] [20,cm,3122276,bK,453511728,15234664,U,199945449652,N,bL,99383268,dU,cQ,dd,cc,bO],p [A,j,g,bb,r,bf,b,f,d,b6,bh,W,l,cG,cH,fR] [4,ba,bl,258531856,73748820,84608480,80,dj,w,282842892,46250184,dm,-149874504,25502021,bk,219138532],p [A,j,g,e,r,c,i,b,M,l,cI,cG,cH,z,f9,ds] [36,7777008,17231004,171142560,211432916,1021673276,153115156,720,dk,-46033356,60088332,12378659,9248076,232854300,199148512,180000000000],p [A,j,g,e,h,c,b,f,d,l,cI,cG,cH,z,f9,fS] [4,ba,bl,19015840,10533044,da,80,dj,w,cE,108753252,-7130991,bk,122531244,bu,cE],p [A,j,g,e,bb,r,i,b,x,d,b6,l,cG,cH,fT,fU] [4,ba,bl,564484492,650128000,250531052,da,80,es,7672226,674439036,-345672576,58135033,bk,cp,345672576],p [A,j,e,r,c,b,f,d,bq,l,b2,cI,dV,y,cu,z] [12,dJ,26468404,em,ca,V,119953966644,b7,cC,91737348,dk,eo,-21392973,bx,bv,77288736],p [A,j,e,r,c,b,x,l,b2,cI,dV,y,cu,bd,br,be] [12,dJ,57047520,75592456,ca,V,b7,cC,bu,eo,-21392973,bx,bv,eQ,cC,dk],p [A,g,e,r,c,i,b,f,d,W,l,b3,b4,q,z,ey] [20,cc,3122276,bK,453511728,15234664,U,199923277740,N,dU,cQ,eg,ej,bO,bL,dd],p [A,e,r,c,i,b,f,d,W,l,b3,b4,q,z,ez,y] [20,3122276,bK,453511728,15234664,U,199923277740,N,dU,cQ,eg,ej,bO,bL,dd,cc],p [A,g,e,r,c,b,M,bq,l,b2,b3,b4,q,z,bQ,ds] [12,bx,11123952,121516024,ca,V,15344452,cE,122426252,15344452,en,ei,bv,169355448,cU,b7],p [A,g,e,h,c,b,x,d,l,b3,b4,q,z,bQ,gh,eA] [4,bl,19015840,10533044,da,80,es,7672226,cE,107889140,-864112,bk,122531244,dR,cE,bu],p [A,g,e,c,b,x,d,l,b3,b4,q,z,bQ,eB,eC,gi] [12,bx,116840410,ca,V,dQ,dI,cC,en,ei,bv,351794166,cU,91392022,15799566,76612472],p [A,g,e,h,bf,b,x,d,bq,l,b3,b4,q,z,bQ,dW] [12,bx,3451726,262407894,dI,V,dQ,dI,53595794,137770704,en,ei,bv,367593732,cU,ca],p [A,g,e,r,c,b,x,d,bq,l,b3,b4,q,z,fg,gx] [2,bP,6607986,3433280,dm,40,d4,cl,2899934,8699802,13820870,-432056,bN,57832342,14261982,7672226],p [A,g,e,r,c,i,b,x,l,b3,b4,q,bd,br,be,ey] [20,cc,cF,bK,cp,bu,U,N,cQ,eg,ej,bO,bL,cQ,76722260,dd],p [A,e,r,c,i,b,x,l,b3,b4,q,bd,br,be,ez,y] [20,cF,bK,cp,bu,U,N,cQ,eg,ej,bO,bL,cQ,76722260,dd,cc],p [A,g,e,r,c,b,x,l,b2,b3,b4,q,bd,br,be,bQ] [12,bx,57047520,75592456,ca,V,b7,cC,bu,en,ei,bv,eQ,cC,dk,cU],p [A,g,e,r,c,i,b,f,d,o,W,l,bR,bS,q,fh] [60,28718340,9366828,485153868,1360535184,45703992,1200,599836348956,300000000000,66515736,275870772,eR,-306790924,cm,15413460,53822517],p [A,e,bb,r,c,i,b,M,W,l,bR,bS,q,d5,y,ds] [60,86089088,10206524,485153868,1437257444,122426252,1200,76722260,199148512,eR,-306790924,cm,15413460,53822517,28718340,300000000000],p [A,c,i,b,x,d,W,l,bR,bS,q,d5,y,z,eB,dY] [6,185505588,5507082,120,29988491661,11508339,2392701,21396651,67288364,bM,1541346,-6746595,2871834,152197734,23789352,49920411],p [A,e,c,b,x,d,bq,W,l,bR,bS,q,d5,y,z,gA] [12,155036858,299529432,V,dQ,dI,15234664,dk,-329364,-12607260,ba,bv,1623705,bx,236546094,53085786],p [A,bb,r,c,i,b,x,d,bh,l,bR,bS,q,d5,y,fi] [12,979831632,209252448,161758728,229837416,V,dQ,dI,218823252,eR,-502751420,ba,bv,93525735,bx,275870772],p [A,e,r,c,b,x,l,b2,bR,bS,q,d5,y,bd,br,be] [12,57047520,75592456,ca,V,b7,cC,bu,110148356,ba,bv,-21392973,bx,eQ,cC,dk]]
@[reducible] def c12:List FQ.C:=[p [A,g,e,r,c,i,b,f,d,bq,W,l,b2,eJ,bc,q] [6,2871834,10013468,47565162,158532750,5520624,120,dQ,30000000000,2637943,15872349,-7958520,12664953,1109638,1296168,1541346],p [b1,g,bn,e,r,cN,c,i,b,f,d,bj,bI,cf,cv,gC] [1,cY,2944,31098669,23404513,7813179,15384422,291353,20,9996401675,bw,138180,57765632,cV,30684654,26794976],p [b1,j,g,bn,e,h,cN,c,b,f,d,o,cf,dY,bg,gD] [4,b0,I,D,2821472,27955152,bD,bm,80,40083886400,w,98279700,J,ci,cS,291353],p [b1,j,g,bn,h,c,i,b,f,d,o,bh,cf,dY,bg,gE] [4,b0,I,D,48299648,cZ,cR,80,40028792952,w,43186252,8761512,J,cW,cS,2604393],p [b1,g,bn,e,h,cN,c,i,b,f,d,o,cf,cv,fk,fm] [1,cY,2944,4303693,3390463,7813179,15384422,291353,20,10019806188,bw,23404513,cV,dL,-4175680,-138180],p [b1,g,bn,e,h,cN,c,i,b,f,d,o,cf,cv,eH,eI] [1,cY,2944,4303693,3390463,7813179,15384422,291353,20,10019806188,bw,23404513,cV,dL,-4129620,46060],p [b1,g,bn,e,h,cN,c,i,b,f,d,o,cf,cv,gF,bc] [1,cY,2944,4303693,3390463,7813179,15384422,291353,20,10019806188,bw,23404513,cV,dL,4037500,138180],p [b1,g,e,h,c,i,b,f,d,o,bj,bI,bi,b5,dv,cv] [4,I,cz,13561852,cZ,cR,80,40037554464,w,dO,b0,37537864,bZ,J,D,cW],p [b1,j,g,e,h,c,b,f,d,o,bi,b5,dv,fo,bg,gQ] [4,b0,I,cz,62704104,bm,80,40083886400,w,98279700,dB,J,D,49142252,cS,bD],p [b1,j,g,e,h,c,i,b,f,d,bi,b5,dv,fo,bg,z] [4,b0,I,cz,39538136,cZ,cR,80,dM,w,bZ,J,D,cW,cS,dO],p [b1,j,g,e,h,c,b,x,bi,b5,dv,bg,gU,bd,be,gV] [2,cX,cq,d3,31352052,31351550,40,bt,3409805,cn,5888,7483712,dp,49139850,dp,24571126],p [b1,g,bn,e,h,c,i,b,f,d,o,bj,cg,bi,b5,ed] [4,I,D,cz,39538136,cZ,cR,80,40037554464,w,dO,b0,cW,bZ,J,11561580],p [b1,bn,e,h,c,i,b,f,d,o,bj,bI,eP,dy,y,cv] [4,D,cz,13561852,cZ,cR,80,40037554464,w,dO,b0,37537864,2604393,J,I,cW],p [b1,g,bn,e,h,c,b,f,d,o,bj,d6,cg,d7,dy,ec] [4,I,D,17193368,62639892,62681696,80,40083800784,w,98194084,b0,21404,dE,34663336,J,8385183],p [b1,g,bn,e,h,c,b,f,d,o,bj,d6,cg,d7,fF,cu] [4,I,D,17193368,62639892,62681696,80,40083800784,w,98194084,b0,21404,dE,34663336,5455251,J],p [b1,g,bn,e,h,c,b,f,d,o,bj,d6,cg,d7,dz,b5] [4,I,D,17193368,62639892,62681696,80,40083800784,w,98194084,b0,21404,dE,34663336,5455251,J],p [b1,j,h,cL,gY,c,b,f,d,eK,bA,bg,dA,fs,ch,z] [4,b0,10740380,3295559,bG,bm,80,40002821472,w,cz,651078,cS,I,D,J,95675388],p [b1,j,h,c,i,b,x,bh,bV,bg,dA,fs,ch,bd,be,eU] [1,138180,12074912,12780029,2895746,20,bw,2190378,bZ,3741856,cY,2944,cV,10796563,3598325,d0],p [b1,j,g,bn,cs,h,c,i,b,f,d,bg,dq,dr,ew,z] [4,b0,I,D,8761512,39538136,cZ,cR,80,dM,w,cS,bZ,J,cW,dO],p [b1,j,g,h,c,i,b,f,d,o,bh,bg,cG,dv,cH,fa] [4,b0,I,48299648,cZ,cR,80,40028792952,w,43186252,8761512,cS,bZ,D,J,cW],p [b1,j,g,bn,e,h,c,b,f,d,o,b2,dt,bg,b5,fb] [12,cj,bF,bE,31288664,83865456,cA,V,120038228296,b7,81408196,53357726,10177826,dT,bC,dc],p [b1,g,bn,e,h,c,b,x,d,fk,fm,q,bQ,z,eA,he] [4,I,D,cz,62704104,bm,80,19992803350,dp,dE,-552720,J,bG,98279700,49142252,bD],p [b1,g,bn,e,h,c,b,f,d,o,b2,dt,eH,eI,q,fj] [12,bF,bE,31288664,83865456,cA,V,120038228296,b7,81408196,53357726,10177826,84508136,b0,bC,dc]]
@[reducible] def c13:List FQ.C:=[p [A,j,e,r,bf,c,i,b,f,d,M,b6,bV,y,fG,ee,cw] [20,cm,cF,bK,dn,cp,bu,U,de,N,bL,99383268,71763356,cc,cB,bO,cB],p [A,j,e,r,bf,c,i,b,f,d,M,b6,bV,fI,cy,ef,cw] [20,cm,cF,bK,dn,cp,bu,U,de,N,bL,99383268,71763356,cB,cc,bO,cB],p [A,j,e,r,bf,c,i,b,f,d,M,b6,bV,fK,cy,ch,cw] [20,cm,cF,bK,dn,cp,bu,U,de,N,bL,99383268,71763356,cB,cc,bO,cB],p [A,e,r,bf,c,i,b,f,d,M,bT,bV,y,eV,eW,eX,cw] [20,cF,bK,dn,cp,bu,U,de,N,bL,cm,71763356,1997009,7575771,103703828,bO,cB],p [A,g,r,c,b,x,d,bh,bq,l,b3,b4,q,z,gp,fg,gr] [10,4786390,15681313,326330120,200,49980819435,19180565,139585155,33680235,120221270,145826610,-2160280,2568910,151061642,cl,224754430,cl],p [t,g,B,e,h,cN,c,i,b,f,d,o,M,bT,b6,cf,bU] [1,cY,2944,4303693,7280141,33823,11494744,4181031,20,10012026832,bw,3956123,dL,138180,4175680,cV,dL],p [t,g,e,bb,bf,i,b,f,d,bT,b6,bi,b5,ct,bU,gG,dW] [6,2303442,25822158,103394858,42146776,62703602,120,59978410050,30000000000,829080,62671496,-307279,1464966,17664,42146776,93840602,31351048],p [t,g,e,bf,c,i,b,f,d,bT,b6,bi,b5,ct,bU,z,fd] [20,bs,cb,b8,375362408,bH,U,199928033500,N,bY,83784184,bX,bo,bp,b8,db,bB],p [t,g,e,h,bf,c,b,f,d,bT,bi,b5,ct,bU,gH,z,gI] [4,I,cz,62704104,7207352,bm,80,dM,w,b0,5023123,J,D,7207352,21404,98279700,41956304],p [t,g,e,h,c,i,b,f,d,o,M,bi,b5,ct,bU,b3,b4] [20,bs,cb,bB,dh,bH,U,ck,N,cr,b8,bX,bo,bp,b8,-83784184,-2763600],p [t,g,e,h,c,i,b,f,d,o,M,bi,b5,ct,bU,bR,bS] [20,bs,cb,bB,dh,bH,U,ck,N,cr,b8,bX,bo,bp,b8,-82862984,921200],p [t,g,e,h,c,i,b,f,d,o,M,bi,b5,ct,bU,eJ,bc] [20,bs,cb,bB,dh,bH,U,ck,N,cr,b8,bX,bo,bp,b8,d2,bY],p [t,B,e,h,c,i,b,f,d,o,M,bT,b6,eP,dy,y,bU] [20,bp,cb,bB,dh,bH,U,ck,N,cr,b8,bY,83784184,33823,bo,bs,b8],p [e1,j,e,h,c,i,b,f,d,o,bI,bA,y,e2,fH,ee,cx] [2,cX,d3,6455387,25885597,bG,40,20018777232,bt,25973882,18492572,bZ,cq,5888,d0,cn,d0],p [e1,j,e,h,c,i,b,f,d,o,bI,bA,fJ,cy,ct,ef,cx] [2,cX,d3,6455387,25885597,bG,40,20018777232,bt,25973882,18492572,bZ,d0,cq,5888,cn,d0],p [e1,j,e,h,c,i,b,f,d,o,bI,bA,fL,cy,fr,ch,cx] [2,cX,d3,6455387,25885597,bG,40,20018777232,bt,25973882,18492572,bZ,d0,cq,5888,cn,d0],p [e1,e,h,c,i,b,f,d,o,bj,bA,eY,eZ,gZ,ed,f0,cx] [2,d3,14966193,25885597,bG,40,20001755620,bt,8952270,cX,bZ,8510806,cq,5888,1747320,cn,2238668],p [t,j,B,e,bb,i,b,f,d,b6,bh,W,f5,l,eb,y,f6] [4,b0,D,2820468,61041996,11305500,80,dM,w,36430176,11304496,25698800,50565148,-25698800,13036197,I,J],p [t,j,g,B,h,c,b,x,bh,l,cI,dq,dr,ew,bd,br,be] [4,b0,I,D,129380536,bm,80,w,66676432,bD,84465328,dB,J,bH,31603268,bD,ci],p [t,j,e,h,c,i,b,f,d,o,b6,W,l,f8,y,e2,q] [20,bY,dS,bB,dF,dP,U,et,N,db,d2,b8,d9,bX,bs,bp,bo],p [t,j,g,e,h,c,i,b,f,d,b6,W,l,cG,ct,cH,z] [20,bY,bs,dS,bB,dF,dP,U,199928033500,N,d2,b8,d9,bX,bp,bo,db],p [t,j,B,e,h,c,b,x,l,b2,cI,dV,y,cu,bd,br,be] [12,cj,bE,51644316,104221108,cA,V,b7,20355652,bH,dT,-16397859,bF,bC,-40725716,20355652,43179900],p [t,j,g,B,e,h,c,b,x,l,b2,cI,dz,dx,bd,br,be] [12,cj,bF,bE,51644316,104221108,cA,V,b7,20355652,bH,dT,dc,bC,-40725716,20355652,43179900],p [t,g,B,e,h,c,i,b,f,d,o,W,l,b3,b4,q,ey] [20,bs,bp,dS,bB,dF,dP,U,et,N,db,b8,d9,-83784184,-2763600,bo,bX],p [t,B,e,h,c,i,b,f,d,o,W,l,b3,b4,q,ez,y] [20,bp,dS,bB,dF,dP,U,et,N,db,b8,d9,-83784184,-2763600,bo,bX,bs],p [t,g,B,e,h,bf,c,b,M,bq,l,b3,b4,q,bQ,z,ds] [12,bF,bE,9698714,62275506,dp,cA,V,ci,41945602,104246856,83955416,-1658160,bC,dc,280445800,b7],p [t,g,B,c,b,x,d,l,b3,b4,q,bQ,z,eB,eC,h1,eA] [4,I,D,bm,80,19992803350,dp,76841384,168097472,-552720,J,35199407,66927648,45489332,31352052,118933816,91234684],p [t,g,B,h,bf,c,b,x,d,l,b3,b4,q,z,eC,eM,fB] [2,cq,5888,17964192,6945290,31351550,40,9996401675,3598325,-251360,6704632,-276360,cn,42445920,6693930,10931906,4780474],p [t,g,B,e,h,c,b,x,d,bq,l,b3,b4,q,z,eM,hc] [6,2303442,17664,12182938,53138496,94054650,120,29989205025,10794975,13639220,40917660,48900496,-829080,1464966,147419550,32795718,df],p [t,g,B,cs,c,b,x,d,bh,bq,l,b3,b4,q,bQ,z,fi] [12,bF,bE,52576792,cA,V,59978410050,df,2494344,63535552,147426756,83955416,-1658160,bC,dc,292344756,43179900],p [t,g,B,h,c,b,x,bh,l,b3,b4,q,bQ,bd,br,be,hh] [4,I,D,129380536,bm,80,w,66676432,bD,83912608,-552720,J,bG,31603268,bD,ci,bH],p [t,g,B,e,h,c,i,b,f,d,o,W,l,bR,bS,q,fh] [20,bs,bp,dS,bB,dF,dP,U,et,N,db,b8,d9,-82862984,921200,bo,bX]]
@[reducible] def c14:List FQ.C:=[p [t,h,c,b,f,d,bq,W,l,b2,bR,bS,q,y,e2,z,dY] [4,27955152,40839288,80,dM,w,3926653,10931906,848053,1105181,588438,184240,J,I,D,50131352,2356213],p [t,h,c,b,x,bh,l,bR,bS,q,d5,y,e2,bd,br,be,hl] [4,129380536,bm,80,w,66676432,bD,84096848,184240,J,dB,I,D,31603268,bD,ci,bH],p [t,g,B,e,h,c,i,b,f,d,o,M,l,eJ,bc,q,hm] [20,bs,bp,cb,bB,dh,bH,U,ck,N,cr,b8,d9,d2,bY,bo,bX],p [t,g,B,e,h,bf,c,b,f,d,bq,W,l,bc,q,eN,z] [8,dK,23552,2898577,52218701,3691603,82599412,160,ev,dN,10127573,21403394,5287722,dC,dH,230209,110945824],p [t,g,B,e,h,c,b,x,l,b2,bc,q,eN,hn,bd,br,be] [4,I,D,60021560,20471440,bm,80,w,cP,cD,b0,J,bG,42806788,-70650956,cP,ci],p [t,g,B,h,c,b,f,d,o,M,bh,l,bc,q,eN,ho,hp] [4,I,D,87147872,bm,80,40074410056,w,66352220,7483712,24443768,cP,b0,J,bG,41658540,cD],p [t,g,B,e,h,c,i,b,f,d,o,M,l,bc,q,hq,hr] [2,cq,5888,d3,10522782,20936915,10414635,40,20007768372,bt,3739454,3741856,-3741856,cX,cn,2474341,10127573],p [t,g,B,e,h,bf,c,b,f,d,bq,W,l,bc,q,fz,z] [8,dK,23552,2898577,52218701,3691603,82599412,160,ev,dN,10127573,21403394,5287722,dC,dH,230209,110945824],p [t,g,B,e,h,c,b,x,l,b2,bc,q,fz,hs,bd,br,be] [4,I,D,60021560,20471440,bm,80,w,cP,cD,b0,J,bG,42806788,-70650956,cP,ci],p [t,g,B,e,h,c,i,b,f,d,o,M,l,bc,q,ht,hu] [12,bF,bE,11134024,el,er,cD,V,ep,b7,ek,22451136,eh,cj,bC,40510292,4718473],p [t,g,B,e,h,bf,c,b,f,d,bq,W,l,bc,q,fA,z] [8,dK,23552,2898577,52218701,3691603,82599412,160,ev,dN,10127573,21403394,5287722,dC,dH,230209,110945824],p [t,g,B,e,h,c,b,x,l,b2,bc,q,fA,hv,bd,br,be] [4,I,D,60021560,20471440,bm,80,w,cP,cD,b0,J,bG,42806788,-70650956,cP,ci],p [t,g,B,e,h,c,i,b,f,d,o,M,l,bc,q,hw,hx] [12,bF,bE,11134024,el,er,cD,V,ep,b7,ek,22451136,eh,cj,bC,40510292,4718473],p [t,g,B,e,h,c,i,b,f,d,W,l,b2,bc,q,hy,hz] [16,6142512,47104,68849480,117211238,185552074,5390630,320,159942426800,80000000000,29934848,-29934848,62954222,2210880,3906576,4201073,29925240],p [t,g,B,e,h,c,i,b,f,d,o,M,l,bc,q,hA,hB] [12,bF,bE,11134024,el,er,cD,V,ep,b7,ek,22451136,eh,cj,bC,40510292,4718473],p [t,g,B,e,h,c,i,b,f,d,W,l,b2,bc,q,hC,hD] [16,6142512,47104,68849480,117211238,185552074,5390630,320,159942426800,80000000000,29934848,-29934848,62954222,2210880,3906576,4201073,29925240],p [t,g,B,e,h,c,i,b,f,d,o,M,l,bc,q,hE,hF] [12,bF,bE,11134024,el,er,cD,V,ep,b7,ek,22451136,eh,cj,bC,40510292,4718473],p [t,g,B,e,h,c,i,b,f,d,o,M,bT,l,b2,q,hG] [8,dK,23552,34429544,62484454,104417346,20988854,160,80028862608,dN,14405096,dE,dC,-14414704,20946046,dH,437479]]
@[reducible] def c15:List FQ.C:=[p [e0,j,e,h,c,i,b,f,d,o,M,b6,bA,y,fq,fG,ee,cw] [20,bY,cb,116506438,258855970,54659530,U,ck,N,cr,b8,d2,29231674,bs,bp,cT,bo,cT],p [e0,j,e,h,c,i,b,f,d,o,M,b6,bA,fI,cy,gW,ef,cw] [20,bY,cb,116506438,258855970,54659530,U,ck,N,cr,b8,d2,29231674,cT,bs,bp,bo,cT],p [e0,j,e,h,c,i,b,f,d,o,M,b6,bA,fK,cy,gX,ch,cw] [20,bY,cb,116506438,258855970,54659530,U,ck,N,cr,b8,d2,29231674,cT,bs,bp,bo,cT],p [e0,e,h,c,i,b,f,d,o,M,bT,bV,y,fq,eV,eW,eX,cw] [20,cb,bB,dh,bH,U,ck,N,cr,b8,bY,58463348,2845587,bp,4832553,83784184,bo,cT],p [e3,j,g,e4,e,h,c,b,f,d,e5,e6,fr,W,e7,dq,dr,f7] [8,dC,dK,23552,63206536,27128508,27126500,160,ev,dN,28781796,28781796,125908444,49139850,-77921646,13638019,dH,77916842],p [e3,j,e4,e,h,c,b,f,d,e5,e6,ft,e7,fu,dV,y,cu,z] [12,cj,bE,9698714,62275506,cA,V,119956820100,b7,df,df,41945602,104246856,dT,-16397859,bF,bC,294839100],p [e3,j,g,e4,e,h,c,b,f,d,e5,e6,ft,e7,fu,dz,dx,z] [12,cj,bF,bE,9698714,62275506,cA,V,119956820100,b7,df,df,41945602,104246856,dT,dc,bC,294839100],p [e3,g,e4,h,c,b,x,d,e5,e6,e7,b2,h2,h3,q,z,eM,fy] [2,cq,5888,24658122,31351550,40,9996401675,3598325,251360,251360,-251360,6693930,6704632,-276360,cn,22364130,10931906,d3]]
end _F901_1
private theorem _k14:FQ.allOk 1 _F901_1.c0=true:=by decide +kernel
private theorem _k15:FQ.allOk 2 _F901_1.c1=true:=by decide +kernel
private theorem _k16:FQ.allOk 3 _F901_1.c2=true:=by decide +kernel
private theorem _k17:FQ.allOk 4 _F901_1.c3=true:=by decide +kernel
private theorem _k18:FQ.allOk 5 _F901_1.c4=true:=by decide +kernel
private theorem _k19:FQ.allOk 6 _F901_1.c5=true:=by decide +kernel
private theorem _k20:FQ.allOk 7 _F901_1.c6=true:=by decide +kernel
private theorem _k21:FQ.allOk 8 _F901_1.c7=true:=by decide +kernel
private theorem _k22:FQ.allOk 9 _F901_1.c8=true:=by decide +kernel
private theorem _k23:FQ.allOk 13 _F901_1.c9=true:=by decide +kernel
private theorem _k24:FQ.allOk 14 _F901_1.c10=true:=by decide +kernel
private theorem _k25:FQ.allOk 15 _F901_1.c11=true:=by decide +kernel
private theorem _k26:FQ.allOk 15 _F901_1.c12=true:=by decide +kernel
private theorem _k27:FQ.allOk 16 _F901_1.c13=true:=by decide +kernel
private theorem _k28:FQ.allOk 16 _F901_1.c14=true:=by decide +kernel
private theorem _k29:FQ.allOk 17 _F901_1.c15=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stG32range0x64:Rules53 .g 32 ⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m3:=h.q.hv.1;have m4:=h.q.hv.2;have m5:=h.q.hc;have x3:=h.cz;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j1,j2,o5,o1⟩|⟨j1,j2⟩|⟨j1,j2⟩|⟨j1,j2⟩|⟨j1,j2⟩
  ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,j7,y5⟩|⟨q1,q8,j7,y5⟩|⟨q1,q8,j7,y5⟩|⟨q1,q8,j7,y5⟩|⟨q1,q8,j7,y5⟩
   ·exact FQ.g13 _k23 0 m5 x4 x6 x3 re un ez ezr erz j1 j2 o1 q1
   ·rcases step53 r (0) with q2|q2
    ·rcases step53 k (-1) with q0|q0
     ·exact FQ.g13 _k23 1 m5 h.q.he.1 m3 h.q.hr x6 x3 w7 ut ez j1 j2 o1 q0
     ·exact FQ.g13 _k23 2 m5 h.q.hi x4 x3 w7 re un ezr j1 j2 o1 q2 q0
    ·rcases h.vCases with q0|⟨q0,q7,j9,y0,o0,o4⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·exact FQ.g15 _k25 0 m5 x4 x3 w7 ut ay ez erz j1 j2 o1 q8 q2 q0 q3
      ·rcases step53 e (0) with q4|q4
       ·exact FQ.g13 _k23 3 m5 m4 x4 x6 x3 w7 ut j1 j2 o1 q2 q0 q4
       ·exact FQ.g13 _k23 4 m5 m3 x4 x3 w7 ut ez erz j1 j2 o1 q2 q4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      exact FQ.g14 _k24 0 m5 h.q.hi x4 x3 w7 j1 j2 o1 q8 q0 q7 o4 ve vr
   ·exact FQ.g14 _k24 1 m5 m4 x4 x6 x3 w7 ut ez erz j1 j2 o1 q8 j7
   ·exact FQ.g14 _k24 1 m5 m4 x4 x6 x3 w7 ut ez erz j1 j2 o1 q8 j7
   ·exact FQ.g14 _k24 1 m5 m4 x4 x6 x3 w7 ut ez erz j1 j2 o1 q8 j7
   ·exact FQ.g14 _k24 1 m5 m4 x4 x6 x3 w7 ut ez erz j1 j2 o1 q8 j7
   ·exact FQ.g14 _k24 1 m5 m4 x4 x6 x3 w7 ut ez erz j1 j2 o1 q8 j7
  ·exact FQ.g13 _k23 5 m5 h.q.hL m3 m4 h.q.hr x4 x3 re un ut erz j1 j2
  ·exact FQ.g13 _k23 6 m5 h.q.hL m3 m4 h.q.hr x4 x3 re un ut erz j1 j2
  ·exact FQ.g13 _k23 7 m5 h.q.hL m3 m4 h.q.hr x4 x3 re un ut erz j1 j2
  ·exact FQ.g13 _k23 8 m5 h.q.hL h.q.hi x4 x6 x3 un ut ez kz kwz j1 j2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m2:=h.q.he.2;have m4:=h.q.hv.2;have m6:=h.q.hL;have x3:=h.cz;have x4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j1,j2⟩|⟨j1,j2⟩|⟨j1,j2,o5⟩|⟨j1,j2,o5⟩|⟨j1,j2⟩
  ·rcases hf with q1|q1
   ·exact FQ.g14 _k24 2 m6 m2 m4 h.q.hK x4 h.so x3 un ut uv cm hg j2 q1
   ·exact FQ.g15 _k25 1 m6 m2 m4 h.q.ha x4 h.so x3 un ut av cm hg j1 j2 q1
  ·rcases h.far1 hg more j1 with q1|q1
   ·rcases hf with q2|q2
    ·exact FQ.g14 _k24 3 m6 m2 m4 x4 h.so x3 un ut uv cm hg j1 j2 q2
    ·exact FQ.g15 _k25 2 m6 m2 m4 h.q.ha x4 h.so x3 un ut av cm hg j1 j2 q2
   ·exact FQ.g14 _k24 4 m6 m2 m4 x4 h.so x3 un ut uv cm gr j1 j2 q1
  ·rcases hp with q1|⟨q1,q8⟩|q1
   ·exact _P fun z=>FQ.f3 _k16 0 j1 q1
   ·exact FQ.g14 _k24 5 m2 m4 x4 h.so x3 un ut uv cm gr her j1 o5 q8
   ·exact FQ.g14 _k24 6 m6 m2 h.q.hi x4 x3 un ut uv cm ef gr hw o5 q1
  ·exact FQ.g14 _k24 7 m6 m2 h.q.hi x4 x3 un ut uv cm ef gr hw j1 o5
  ·exact FQ.g14 _k24 8 m6 m2 h.q.hi x4 x3 un ut uv cm ef gr hw j1 j2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m2:=h.q.he.2;have m4:=h.q.hv.2;have m5:=h.q.hc;have x3:=h.cz;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q9|q9
  ·specialize eqn q9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·exact FQ.g16 _k27 0 m5 m2 m4 h.q.ha x4 x6 x3 un ut av hg hk hL wax0 wax1 q1
    ·exact FQ.g15 _k25 3 m5 m2 m4 x4 x6 x3 un ut uv hg hs hL wax0 wax1 q1
   ·rcases nu with q1|q1
    ·exact FQ.g16 _k27 1 m5 m2 m4 h.q.ha x4 x6 x3 un ut av hg hk wax0 wax1 wax3 q1
    ·exact FQ.g15 _k25 4 m5 m2 m4 x4 x6 x3 un ut uv hg hs wax0 wax1 wax3 q1
   ·rcases nu with q1|q1
    ·exact FQ.g16 _k27 2 m5 m2 m4 h.q.ha x4 x6 x3 un ut av hg hk wax0 wax1 wax3 q1
    ·exact FQ.g15 _k25 5 m5 m2 m4 x4 x6 x3 un ut uv hg hs wax0 wax1 wax3 q1
   ·rcases h.vCases with q1|⟨q1,q8,j7,y5,o6,y1⟩
    ·rcases step53 w (1) with q2|q2
     ·rcases step53 k (-1) with q0|q0
      ·exact _P fun z=>FQ.f6 _k19 0 h.q.hv.1 h.q.hs re ie hk q2 q0
      ·exact FQ.g14 _k24 9 m5 x4 x6 x3 re un ut hk hs q9 wax0 wax2 q1 q0
     ·exact FQ.g14 _k24 10 m5 m2 h.q.hv.1 m4 x4 x6 x3 un ut hk q9 wax0 wax2 q2
    ·have vr:=hv q1
     rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·exact _P fun z=>FQ.f2 _k15 0 m2 vr q2
     ·exact FQ.g14 _k24 11 m5 m4 x4 x6 x3 h.pay.pole.1 ie hk q9 wax0 wax2 q1 y1 q2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·exact FQ.g16 _k27 3 m2 m4 h.q.ha x4 x6 x3 un ut av cm hk hL lmu q9 y q1
   ·exact FQ.g15 _k25 6 m2 m4 x4 x6 x3 re un ut cm hk rv lmu q9 y q1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m2:=h.q.he.2;have m3:=h.q.hv.1;have m4:=h.q.hv.2;have m5:=h.q.hc;have m6:=h.q.hL;have m9:=h.q.ha;have x3:=h.cz;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q9|⟨q9,j3⟩|⟨q9,j3⟩|⟨q9,j3⟩
  ·specialize one q9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k21 0 m3 m4 m9 h.b0 x6 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k21 1 m3 m4 m9 h.b0 x6 hg hw high.eq wax0
   ·exact FQ.g15 _k25 7 m5 m3 m4 x6 x3 un ut hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with q1|q1
    ·exact FQ.g15 _k25 8 m5 m6 m2 m4 x4 x6 x3 un ut hg la high.eq wax0 wax1 q1
    ·exact FQ.g14 _k24 12 m5 m6 m4 x4 x6 x3 un ut uv ie q9 wax0 wax1 q1
   ·exact FQ.g15 _k25 9 m5 m2 m4 x4 x6 x3 un ut uv hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (11) with q1|q1
    ·rcases h.vCases with q2|⟨q2,j0,j5,j8,o7,y8⟩
     ·rcases step53 r (22) with q0|q0
      ·exact FQ.g15 _k25 10 m5 m6 m3 m4 m9 x3 un ut hg ie la high.eq wax0 wax2 q0
      ·rcases h.highCash64 high with ⟨q3,j6⟩|q3|⟨q3,j6,y6,o2⟩|⟨q3,j6,y6,o2⟩
       ·exact FQ.g15 _k25 11 m5 m6 m2 m4 x4 x6 x3 av high.eq q9 wax0 wax2 q2 q0 q3
       ·exact FQ.g15 _k25 12 m5 m6 m2 h.q.hi x4 x3 un ut high.eq q9 wax0 wax2 q2 q0 q3
       ·exact FQ.g15 _k25 13 m5 m6 m2 m3 m4 x6 x3 w7 ut hg high.eq wax0 wax2 q1 j6
       ·exact _P fun z=>FQ.f9 _k22 0 m2 m3 h.b0 x6 hg high.eq wax0 q1 y6
     ·exact _P fun z=>FQ.f6 _k19 1 m2 hg high.eq wax0 q1 j0 j8
    ·exact FQ.g14 _k24 13 m5 m6 m4 x4 x6 x3 un ut uv ie q9 wax0 wax2 q1
   ·rcases h.vCases with q1|⟨q1,q8,j7,y5,o6,y1⟩
    ·exact FQ.g15 _k25 14 m5 m2 m4 x4 x3 un ut lm high.eq high.w2 q9 wax0 wax1 wax2 q1
    ·exact FQ.g15 _k25 15 m5 m2 m4 x4 x3 w7 high.eq high.w2 q9 wax0 wax1 wax2 q1 q8 y1
   ·rcases se q9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact FQ.g14 _k24 14 m5 m6 m2 m4 x4 x3 un ut uv high.w2 high.w5 q9 wax0 y7
    ·exact FQ.g14 _k24 15 m5 m6 m2 m4 x4 x3 un ut uv high.w2 high.w5 q9 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q1|⟨q1,q8,j7,y5,o6,y1⟩
   ·rcases hb2 q9 with q2|⟨q2,j0⟩|q2
    ·exact FQ.g15 _k25 16 m6 m2 m4 x4 x6 x3 un ut la high.eq q9 j3 y q1 q2
    ·exact FQ.g15 _k25 17 m2 m4 x4 x6 x3 un ut la high.eq q9 j3 y q1 q2 j0
    ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j9,y0⟩|⟨q0,q7,j9,y0⟩|⟨q0,q7,j9,y0,o0⟩|⟨q0,q7,j9,y0,o0⟩
     ·exact FQ.g15 _k25 18 m6 m2 m4 x4 x3 av lm high.eq high.w2 q9 j3 y q1 q2 q0
     ·rcases splitGap53 h.q.hp (by decide) (20) with q3|q3
      ·exact _P fun z=>FQ.f6 _k19 2 m2 m3 m4 m9 lm q9 q3
      ·rcases step53 a (0) with q4|q4
       ·rcases step53 r (42) with q5|q5
        ·exact _P fun z=>FQ.f5 _k18 0 m9 high.eq q9 q7 q3 q5
        ·exact FQ.g15 _k25 19 m6 m2 h.q.hi x4 x3 w7 ut high.eq q9 j3 y q1 q2 q4 q5
       ·exact FQ.g15 _k25 20 m6 m2 x4 x3 w7 ut high.eq q9 j3 y q1 q2 q7 j9 q4
     ·rcases step53 b (0) with q3|q3
      ·exact FQ.g15 _k25 21 m6 m2 h.q.hi m9 x3 w7 ut lm high.eq q9 j3 y q1 q2 q3
      ·exact _P fun z=>FQ.f4 _k17 0 m2 x4 q1 q7 q3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·exact _P fun z=>FQ.f8 _k21 2 m3 ay ie lm high.eq q7 q3
      ·rcases step53 k (44) with q4|q4
       ·exact _P fun z=>FQ.f8 _k21 3 m3 m4 ie lm high.eq q9 q2 q4
       ·rcases step53 p (70) with q5|q5
        ·exact FQ.g16 _k27 4 m6 m4 x4 x3 w7 ut ie lm high.eq q9 j3 y q1 y0 q4 q5
        ·rcases step53 r (43) with q6|q6
         ·exact _P fun z=>FQ.f7 _k20 0 m3 m4 ya ie lm q9 q3 q6
         ·exact FQ.g15 _k25 22 m6 m2 m4 x4 x3 w7 ut lm high.eq q9 j3 y q1 q4 q6
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·exact _P fun z=>FQ.f8 _k21 2 m3 ay ie lm high.eq q7 q3
      ·rcases step53 k (44) with q4|q4
       ·exact _P fun z=>FQ.f8 _k21 3 m3 m4 ie lm high.eq q9 q2 q4
       ·rcases step53 p (70) with q5|q5
        ·exact FQ.g16 _k27 4 m6 m4 x4 x3 w7 ut ie lm high.eq q9 j3 y q1 y0 q4 q5
        ·rcases step53 r (43) with q6|q6
         ·exact _P fun z=>FQ.f7 _k20 0 m3 m4 ya ie lm q9 q3 q6
         ·exact FQ.g15 _k25 22 m6 m2 m4 x4 x3 w7 ut lm high.eq q9 j3 y q1 q4 q6
   ·rcases hb2 q9 with q2|⟨q2,j0⟩|q2
    ·exact FQ.g15 _k25 23 m6 m2 m4 x4 x6 x3 w7 high.eq q9 j3 y q1 q8 y1 q2
    ·exact FQ.g15 _k25 24 m2 m4 x4 x6 x3 w7 high.eq q9 j3 y q1 q8 y1 q2 j0
    ·exact FQ.g15 _k25 25 m6 m2 m4 x4 x3 w7 high.eq high.w2 q9 j3 y q1 q8 y1 q2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q9 with q1|⟨q1,q8,j7⟩|q1
   ·exact FQ.g15 _k25 26 m6 m2 m4 x4 x6 x3 un ut uv la high.eq q9 j3 y q1
   ·rcases h.vCases with q2|⟨q2,j0,j5,j8,o7,y8⟩
    ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j9,y0⟩|⟨q0,q7,j9,y0⟩|⟨q0,q7,j9,y0,o0⟩|⟨q0,q7,j9,y0,o0⟩
     ·exact FQ.g15 _k25 27 m2 m3 m4 x4 x6 x3 av la high.eq q9 j3 y q1 q8 q0
     ·rcases splitGap53 h.q.hp (by decide) (31) with q3|q3
      ·exact _P fun z=>FQ.f6 _k19 3 m2 m3 m4 m9 lm q9 q3
      ·exact FQ.g15 _k25 28 x4 x6 x3 w7 ut la high.eq q9 j3 y q1 q8 q2 q7 q3
     ·exact FQ.g15 _k25 29 m2 x4 x3 w7 ut lm la high.eq q9 j3 y q1 q8 q2 q7
     ·exact FQ.g15 _k25 30 m3 m4 x4 x6 x3 w7 ut ie high.eq q9 j3 y q1 q8 q7
     ·exact FQ.g15 _k25 30 m3 m4 x4 x6 x3 w7 ut ie high.eq q9 j3 y q1 q8 q7
    ·exact FQ.g15 _k25 31 m2 m4 x4 x3 w7 high.eq high.w2 q9 j3 y q1 q8 q2 j0 y8
   ·exact FQ.g14 _k24 16 m6 m2 m4 x4 x3 un ut uv high.w2 high.w5 q9 j3 y q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g15 _k26 0 m6 m2 m4 x4 x6 x3 un ut lm la high.eq high.w2 q9 j3 y
theorem stG32high0x64:Rules53 .g 32 ⟨31351801,15676026,-24569925,5465953,6819610,-12284962,-3221285,0,138180,7981269,0,5000000000,-3741856,20,383907,2944,244161⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j1,j2,o5,o1⟩|⟨j1,j2⟩|⟨j1,j2⟩|⟨j1,j2⟩|⟨j1,j2⟩
  ·exact FQ.g14 _k24 17 h.q.hc h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz kz j1 j2 o5 o1
  ·exact FQ.g14 _k24 18 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut ue ezr erz j1 j2
  ·exact FQ.g14 _k24 19 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut ue ezr erz j1 j2
  ·exact FQ.g14 _k24 20 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz j1 j2
  ·exact FQ.g14 _k24 21 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut ez kz kwz j1 j2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m2:=h.q.he.2;have m5:=h.q.hc;have m6:=h.q.hL;have m7:=h.q.hi;have x0:=h.q.hX;have x3:=h.cz;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j1,j2⟩|⟨j1,j2⟩|⟨j1,j2,o5⟩|⟨j1,j2,o5⟩|⟨j1,j2⟩
  ·rcases hf with q1|q1
   ·rcases splitGap53 h.q.hp (by decide) (31) with q2|q2
    ·exact FQ.g15 _k26 1 m6 x0 m2 h.q.hv.2 h.q.hK x4 x6 x3 un ut cm hg j2 q1 q2
    ·rcases h.bucket hg with q0|⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7⟩
     ·rcases splitMultiple53 hb0 (by decide) (-9) with q3|q3
      ·exact FQ.g15 _k26 2 m5 m6 x0 m2 m7 h.q.hK x4 x3 un ut uv j2 q2 q0 q3
      ·exact FQ.g15 _k26 3 m5 m6 x0 m7 x4 x6 x3 un ut uv ie j2 q2 q0 q3
     ·exact FQ.g15 _k26 4 m6 x0 m2 m7 h.q.hK x4 x6 x3 un ut uv j2 q1 q0 q7
     ·exact FQ.g15 _k26 5 m6 x0 m2 m7 h.q.hK x4 x6 x3 un ut uv j2 q1 q0 q7
     ·exact FQ.g15 _k26 6 m6 x0 m2 m7 h.q.hK x4 x6 x3 un ut uv j2 q1 q0 q7
   ·exact FQ.g16 _k27 5 m6 x0 m2 m7 h.q.hK x4 x6 x3 un ut uv av cm hg j2 q1
  ·rcases h.far1 hg more j1 with q1|q1
   ·rcases hf with q2|q2
    ·exact FQ.g15 _k26 7 m6 m2 m7 x4 x6 x3 un ut uv cm hg j1 j2 q1 q2
    ·rcases step53 r (36) with q0|q0
     ·rcases h.vCases with q3|⟨q3,j6,y6,o2,t2,o8⟩
      ·rcases step53 k (14) with q4|q4
       ·rcases step53 b (0) with q5|q5
        ·exact FQ.g16 _k27 6 m6 m2 h.q.hv.1 h.q.ha x6 x3 un ut cm hg j1 j2 q1 q2 q4 q5
        ·exact FQ.g16 _k27 7 m6 m2 h.q.ha x4 x6 x3 un ut cm hg j1 j2 q1 q2 q3 q5
       ·exact FQ.g16 _k27 8 m6 m2 m7 h.q.ha x4 x3 un ut cm j1 j2 q1 q2 q0 q3 q4
      ·exact _P fun z=>FQ.f5 _k18 1 hg j1 q2 q0 j6 o2
     ·rcases h.bucket hg with q3|⟨q3,j6⟩|⟨q3,j6⟩|⟨q3,j6⟩
      ·rcases step53 w (28) with q4|q4
       ·exact FQ.g15 _k26 8 m5 m6 m2 m7 x4 x3 un ut uv j1 j2 q1 q0 q3 q4
       ·rcases h.vCases with q5|⟨q5,o9,t6,t0,t7,t3⟩
        ·exact FQ.g15 _k26 9 m5 m6 m2 m7 x4 x6 x3 un ut j1 j2 q1 q0 q3 q5
        ·rcases step53 k (16) with q6|q6
         ·exact _P fun z=>FQ.f2 _k15 1 q4 t0 q6
         ·exact FQ.g15 _k26 10 m5 m6 m2 m7 x4 x3 h.pay.pole.1 j1 j2 q1 q3 q4 q5 t3 q6
      ·exact FQ.g16 _k27 9 m6 m2 m7 x4 x6 x3 un ut uv av j1 j2 q1 q2 q3 j6
      ·exact FQ.g16 _k27 10 m6 m2 m7 x4 x6 x3 un ut uv av j1 j2 q1 q2 q3 j6
      ·exact FQ.g16 _k27 11 m6 m2 m7 x4 x6 x3 un ut uv av j1 j2 q1 q2 q3 j6
   ·exact FQ.g15 _k26 11 m6 x0 m2 m7 x4 x6 x3 un ut uv cm gr j1 j2 q1
  ·rcases hp with q1|⟨q1,q8⟩|q1
   ·exact _P fun z=>FQ.f3 _k16 0 j1 q1
   ·rcases hf with q2|q2
    ·exact FQ.g15 _k26 12 x0 m2 m7 x4 x6 x3 un ut uv cm hg j1 o5 q8 q2
    ·exact FQ.g16 _k27 12 x0 m2 m7 x4 x6 x3 un ut uv av cm hg j1 o5 q8 q2
   ·exact FQ.g15 _k26 13 m6 x0 m2 m7 x4 x3 un ut uv cm ef gr hw o5 q1
  ·exact FQ.g15 _k26 14 m6 x0 m2 m7 x4 x3 un ut uv cm ef gr hw j1 o5
  ·exact FQ.g15 _k26 15 m6 x0 m2 m7 x4 x3 un ut uv cm ef gr hw j1 j2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m2:=h.q.he.2;have m5:=h.q.hc;have m7:=h.q.hi;have x3:=h.cz;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q9|q9
  ·specialize eqn q9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·exact FQ.g17 _k29 0 m5 m2 m7 x4 x6 x3 un ut uv av hg hs hL hX wax0 wax1 q1
    ·exact FQ.g16 _k27 13 m5 m2 m7 x4 x6 x3 un ut uv hg hs hL hX wax0 wax1 q1
   ·rcases nu with q1|q1
    ·exact FQ.g17 _k29 1 m5 m2 m7 x4 x6 x3 un ut uv av hg hs wax0 wax1 wax2 wax3 q1
    ·exact FQ.g16 _k27 14 m5 m2 m7 x4 x6 x3 un ut uv hg hs wax0 wax1 wax2 wax3 q1
   ·rcases nu with q1|q1
    ·exact FQ.g17 _k29 2 m5 m2 m7 x4 x6 x3 un ut uv av hg hs wax0 wax1 wax2 wax3 q1
    ·exact FQ.g16 _k27 15 m5 m2 m7 x4 x6 x3 un ut uv hg hs wax0 wax1 wax2 wax3 q1
   ·rcases h.vCases with q1|⟨q1,q8,j7,y5,o6,y1⟩
    ·exact FQ.g15 _k26 16 m5 m7 h.q.hr h.q.hs x4 x3 un ut ue hs q9 wax0 wax1 wax2 q1
    ·have vr:=hv q1
     rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·exact _P fun z=>FQ.f2 _k15 0 m2 vr q2
     ·exact FQ.g15 _k26 17 m5 m7 x4 x6 x3 h.pay.pole.1 ie hk q9 wax0 wax1 wax2 q1 y1 q2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·exact FQ.g17 _k29 3 m2 m7 x4 x6 x3 un ut uv av cm hk hL hX lmu q9 y q1
   ·exact FQ.g16 _k27 16 m2 m7 x4 x6 x3 un ut uv cm hs rv lmu xmu q9 y q1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m2:=h.q.he.2;have m3:=h.q.hv.1;have m4:=h.q.hv.2;have m5:=h.q.hc;have m6:=h.q.hL;have m7:=h.q.hi;have m9:=h.q.ha;have x0:=h.q.hX;have x3:=h.cz;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q9|⟨q9,j3⟩|⟨q9,j3⟩|⟨q9,j3⟩
  ·specialize one q9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k21 0 m3 m4 m9 h.b0 x6 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k21 1 m3 m4 m9 h.b0 x6 hg hw high.eq wax0
   ·exact FQ.g16 _k27 17 m5 x0 m2 m3 x6 x3 un ut hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with q1|q1
    ·exact FQ.g17 _k29 4 m5 m6 x0 m2 m7 x4 x3 un ut yn ya hg la high.eq wax0 wax1 q1
    ·rcases h.vCases with q2|⟨q2,j0,j5,j8,o7,y8⟩
     ·exact FQ.g15 _k26 18 m5 m6 x0 h.q.he.1 m7 x4 x6 x3 un ut q9 wax0 wax1 q1 q2
     ·exact FQ.g16 _k27 18 m5 m6 x0 m7 x4 x3 w7 ie high.eq q9 wax0 wax1 q1 q2 j0 y8
   ·exact FQ.g16 _k27 19 m5 m2 m7 x4 x6 x3 un ut uv hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (11) with q1|q1
    ·rcases h.vCases with q2|⟨q2,j0,j5,j8,o7,y8⟩
     ·exact FQ.g16 _k27 20 m5 m6 m2 m7 x4 x6 x3 un ut hg la high.eq wax0 wax1 wax2 q2
     ·exact _P fun z=>FQ.f6 _k19 1 m2 hg high.eq wax0 q1 j0 j8
    ·exact FQ.g15 _k26 19 m5 m6 m7 x4 x6 x3 un ut uv ie q9 wax0 wax1 wax2 q1
   ·rcases h.vCases with q1|⟨q1,q8,j7,y5,o6,y1⟩
    ·exact FQ.g17 _k29 5 m5 x0 m2 m7 x4 x3 un ut yn ya lm high.eq q9 wax0 wax1 wax2 q1
    ·exact FQ.g16 _k27 21 m5 x0 m2 m7 x4 x3 w7 high.eq high.w2 q9 wax0 wax1 wax2 q1 q8 y1
   ·rcases se q9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q1|⟨q1,q8,j7,y5,o6,y1⟩
     ·exact FQ.g17 _k29 6 m5 m6 x0 m2 m7 x4 x3 un ut yn ya lm high.eq q9 wax0 y7 q1
     ·exact FQ.g16 _k27 22 m5 m6 x0 m2 m7 x4 x3 w7 high.eq high.w2 q9 wax0 y7 q1 q8 y1
    ·exact FQ.g15 _k26 20 m5 m6 x0 m2 m7 x4 x3 un ut uv high.w2 high.w5 q9 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q9 with q1|⟨q1,q8⟩|q1
   ·exact FQ.g16 _k27 23 m6 x0 m2 m7 x4 x6 x3 un ut uv la high.eq q9 j3 y q1
   ·exact FQ.g16 _k27 24 x0 m2 m7 x4 x6 x3 un ut uv la high.eq q9 j3 y q1 q8
   ·rcases h.vCases with q2|⟨q2,j0,j5,j8,o7,y8⟩
    ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j9,y0⟩|⟨q0,q7,j9,y0⟩|⟨q0,q7,j9,y0,o0⟩|⟨q0,q7,j9,y0,o0⟩
     ·exact FQ.g16 _k27 25 m6 x0 m2 m7 m9 x4 x3 av lm high.eq q9 j3 y q1 q2 q0
     ·rcases step53 k (45) with q3|q3
      ·rcases step53 r (42) with q4|q4
       ·exact _P fun z=>FQ.f7 _k20 1 m3 m4 m9 lm high.eq q9 q7 q4
       ·exact FQ.g16 _k27 26 m6 x0 x4 x3 w7 ut high.eq q9 j3 y q1 q2 q7 j9 q3 q4
      ·rcases step53 e (0) with q4|q4
       ·exact FQ.g17 _k29 7 m6 x0 m7 x4 x3 w7 ut yn ya high.eq high.w2 q9 j3 y q2 q3 q4
       ·exact FQ.g16 _k27 27 m6 x0 m7 m9 x4 x3 w7 ut high.eq q9 j3 y q2 j9 q3 q4
     ·rcases step53 k (45) with q3|q3
      ·exact _P fun z=>FQ.f8 _k21 4 m2 lm high.eq q9 q1 q2 q7 q3
      ·rcases step53 p (32) with q4|q4
       ·rcases step53 w (85) with q5|q5
        ·exact _P fun z=>FQ.f9 _k22 1 m2 high.eq q9 q1 q2 j9 y0 q3 q4 q5
        ·exact FQ.g16 _k27 28 m6 x0 m2 m7 x4 x3 w7 ut lm high.eq q9 j3 y q2 q3 q5
       ·rcases step53 r (42) with q5|q5
        ·exact _P fun z=>FQ.f7 _k20 2 m2 m9 lm high.eq high.w2 q9 q7 q5
        ·rcases step53 w (85) with q6|q6
         ·exact FQ.g15 _k26 21 m6 x0 m2 m7 x4 x3 w7 ut q9 j3 y q1 q2 q5 q6
         ·exact FQ.g16 _k27 28 m6 x0 m2 m7 x4 x3 w7 ut lm high.eq q9 j3 y q2 q3 q6
     ·exact FQ.g16 _k27 29 m6 x0 h.q.he.1 x4 x3 w7 ut ie lm high.eq q9 j3 y q1 q2 q7
     ·exact FQ.g16 _k27 29 m6 x0 h.q.he.1 x4 x3 w7 ut ie lm high.eq q9 j3 y q1 q2 q7
    ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j9,y0⟩|⟨q0,q7,j9,y0⟩|⟨q0,q7,j9,y0,o0⟩|⟨q0,q7,j9,y0,o0⟩
     ·exact _P fun z=>FQ.f1 _k14 0 o7 q0
     ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
      ·exact _P fun z=>FQ.f7 _k20 3 m2 m4 high.eq high.w2 q9 q2 j0 q3
      ·exact FQ.g16 _k27 30 m6 x0 m7 x4 x3 w7 ie high.eq q9 j3 y q1 q2 j0 y8 q3
     ·exact _P fun z=>FQ.f6 _k19 4 m2 m7 high.w2 q2 j0 j9
     ·exact _P fun z=>FQ.f6 _k19 5 ie high.w2 q2 j0 q7
     ·exact _P fun z=>FQ.f6 _k19 5 ie high.w2 q2 j0 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q9 with q1|⟨q1,q8,j7⟩|q1
   ·exact FQ.g16 _k27 31 m6 x0 m2 m7 x4 x6 x3 un ut uv la high.eq q9 j3 y q1
   ·rcases h.vCases with q2|⟨q2,j0,j5,j8,o7,y8⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
     ·exact _P fun z=>FQ.f6 _k19 3 m2 m3 m4 m9 lm q9 q0
     ·exact FQ.g16 _k28 0 m7 x4 x3 un ut lm la high.eq high.w2 q9 j3 y q8 j7 q2 q0
    ·rcases splitGap53 h.q.hp (by decide) (32) with q0|q0
     ·exact _P fun z=>FQ.f7 _k20 4 m2 m4 high.eq high.w2 q9 q2 j0 q0
     ·exact FQ.g16 _k28 1 m7 x4 x3 w7 ie high.eq q9 j3 y q1 q8 j7 q2 j0 y8 q0
   ·exact FQ.g15 _k26 22 m6 x0 m2 m7 x4 x3 un ut uv high.w2 high.w5 q9 j3 y q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases splitMultiple53 hb0 (by decide) (21) with q1|q1
   ·exact FQ.g16 _k28 2 m6 x0 m2 m7 x4 x6 x3 un ut uv av high.eq q9 j3 y q1
   ·rcases splitGap53 h.q.hp (by decide) (44) with q2|q2
    ·rcases h.vCases with q0|⟨q0,q7,j9,y0,o0,o4⟩
     ·exact FQ.g16 _k28 3 m6 x0 m2 m7 m9 x4 x3 un ut lm la high.eq j3 y q1 q0
     ·exact FQ.g16 _k28 4 m6 x0 m2 m7 x4 x3 w7 high.eq high.w2 j3 y q1 q2 q0 q7 o4
    ·rcases splitMultiple53 hb0 (by decide) (22) with q0|q0
     ·rcases step53 w (176) with q3|q3
      ·exact FQ.g16 _k28 5 m6 x0 m7 x4 x3 un ut uv av ie high.eq j3 y q1 q2 q3
      ·exact FQ.g16 _k28 6 m6 x0 m2 m7 x4 x6 x3 un ut uv av high.eq j3 y q0 q3
     ·rcases splitGap53 h.q.hp (by decide) (46) with q3|q3
      ·rcases h.vCases with q4|⟨q4,y9,t8,t9,w4,w6⟩
       ·exact FQ.g16 _k28 7 m6 x0 m2 m7 m9 x4 x3 un ut lm la high.eq j3 y q0 q4
       ·exact FQ.g16 _k28 8 m6 x0 m2 m7 x4 x3 w7 high.eq high.w2 j3 y q0 q3 q4 y9 w6
      ·rcases splitMultiple53 hb0 (by decide) (23) with q4|q4
       ·exact FQ.g16 _k28 9 m6 x0 m2 m7 x4 x6 x3 un ut uv av high.eq j3 y q3 q4
       ·rcases splitGap53 h.q.hp (by decide) (48) with q5|q5
        ·rcases h.vCases with q6|⟨q6,t4,w0,w1,w3,t5⟩
         ·exact FQ.g16 _k28 10 m6 x0 m2 m7 m9 x4 x3 un ut lm la high.eq j3 y q4 q6
         ·exact FQ.g16 _k28 11 m6 x0 m2 m7 x4 x3 w7 high.eq high.w2 j3 y q4 q5 q6 t4 t5
        ·rcases splitMultiple53 hb0 (by decide) (24) with q6|q6
         ·exact FQ.g16 _k28 12 m6 x0 m2 m7 x4 x6 x3 un ut uv av high.eq j3 y q5 q6
         ·rcases splitGap53 h.q.hp (by decide) (50) with j4|j4
          ·exact FQ.g16 _k28 13 m6 x0 m2 m7 x4 x6 x3 un ut la high.eq high.w2 j3 y q6 j4
          ·rcases splitMultiple53 hb0 (by decide) (25) with y2|y2
           ·exact FQ.g16 _k28 14 m6 x0 m2 m7 x4 x6 x3 un ut uv av high.eq j3 y j4 y2
           ·rcases splitGap53 h.q.hp (by decide) (52) with y4|y4
            ·exact FQ.g16 _k28 15 m6 x0 m2 m7 x4 x6 x3 un ut la high.eq high.w2 j3 y y2 y4
            ·rcases splitMultiple53 hb0 (by decide) (26) with y3|y3
             ·exact FQ.g16 _k28 16 m6 x0 m2 m7 x4 x6 x3 un ut uv av high.eq j3 y y4 y3
             ·exact FQ.g16 _k28 17 m6 x0 m2 m7 x4 x6 x3 un ut uv av cm high.eq high.w2 y y3
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStationaryG32Bound64

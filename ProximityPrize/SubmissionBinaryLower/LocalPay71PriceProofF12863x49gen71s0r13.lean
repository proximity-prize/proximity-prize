import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section ProofsLocalPay71PriceProofF12863x49gen71s0r13
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F634_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def fH:=m 4 (a (s v3 v4) v7)
def fI:=a (a (a (a (a (a (a (m 5377524355 (s v0 v1)) (m 4688302098 v1)) (m (-4494790355) v2)) (m 1685645624 v3)) (m 2000109753 (s v4 v5))) (m (-1225241017) v6)) (m (-628599599) (s v7 v5))) (m 642997997 v8)
def fJ:=a (s (s v7 (m 2 v4)) v15) (m 3 v6)
def fK:=a (s (s v7 v4) v15) (m 2 v6)
def fL:=s (a (m 3 v6) v2) (m 2 v0)
def fM:=m 4 (a (k 21) z1)
def fN:=m 2 v10
def fO:=s v4 v6
def fP:=s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1
def fQ:=a (a v3 v14) (m 2 v6)
def fR:=m 16 (k 9)
def fS:=s (m 2 v4) v7
def fT:=m 16 (a (k 9) z1)
def fU:=a (s (s v7 (m 2 v4)) v14) (m 3 v6)
def dE:=L (k 2) v0
def dF:=L v0 z0
def en:=L (k 128) v0
def f1:=L (m 2 v0) v1
def f8:=E v1 v0
def d:=L z0 v0
def fk:=L (k 2) (s (a (m 3 v1) v2) (m 2 v0))
def D:=L v2 z0
def fx:=L v1 z0
def fB:=L (a (a v1 v2) v0) z1
def dG:=L z0 (a (a v3 v4) v2)
def dH:=L (s (a v3 v4) v1) (m 2 (n z1))
def bo:=L v0 z1
def dS:=E (m 4 (a (s v1 v2) v3)) (m 3 v4)
def dZ:=L (m 4 (a (k 7) z1)) (a (s (s v3 v2) v5) (m 2 v0))
def e4:=L fM (a (a v1 v5) (m 2 v0))
def e6:=L v4 fR
def ea:=E (m 4 (a (s v1 v2) v3)) (m 6 v4)
def ei:=L fM (a (s (s v3 v2) v5) (m 2 v0))
def el:=L (m 4 (a (k 27) z1)) (a (a v1 v5) (m 2 v0))
def eo:=L v4 (m 16 (k 8))
def f:=L z0 v1
def eD:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def eM:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def eU:=E v4 z1
def eY:=E v5 z1
def dn:=L (a v2 v1) z1
def cj:=L z0 v3
def eZ:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def f0:=E v5 v6
def f2:=L (s (s v4 v5) v0) (m 2 (n (k 25)))
def f3:=L v6 fR
def f4:=L (k 128) v2
def f5:=L v2 v3
def f6:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v1 v5)) v0)
def f7:=L (k 2) (s (a (m 3 v0) v6) (m 2 v5))
def cT:=L v6 z0
def dp:=L v4 (k 85)
def dq:=G (m 2 (s (m 3 v2) (m 2 v3))) (a (m 3 (s v1 v4)) v0)
def dr:=E v5 (s (a (m 2 v3) v1) v2)
def ds:=L v5 (s (a (m 2 v2) v4) (m 4 v6))
def dt:=L (k 2) (s (a (m 3 v0) v6) (m 2 v4))
def f9:=L (m 2 (a z1 z1)) (a (s (s v5 (m 2 v2)) v1) (m 3 v0))
def fa:=E v3 v7
def fb:=L (s (s v2 v3) v0) (m 2 (n (k 25)))
def fc:=L v7 fR
def du:=L (a v1 v0) z1
def q:=L z0 v2
def dv:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def dw:=L (k 128) v6
def dx:=L v6 v7
def dy:=L (a v8 z1) v5
def dz:=E v5 (s (a (m 2 v7) v2) v8)
def fd:=E (m 4 (a (s v4 v8) v5)) (m 0 v6)
def fe:=E (m 4 (a (s v4 v8) v5)) (m 1 v6)
def ff:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def fg:=E v5 (s (a (m 2 v2) v3) v1)
def fh:=E v2 v6
def fi:=E (m 4 (a (s v7 v1) v5)) (m 6 v6)
def fj:=L (k 2) (s (a (m 3 v0) v8) (m 2 v4))
def fl:=L v8 z0
def fm:=L fT v6
def fo:=L v7 (k 133)
def ck:=L z0 v4
def fp:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def fq:=L v7 v8
def fr:=E v6 (s (a (m 2 v8) v3) v9)
def fs:=E (m 4 (a (s v5 v9) v6)) (m 3 v7)
def ft:=L (m 4 (a (k 8) z1)) (a (s (s v6 v9) v3) (m 2 v0))
def fu:=L v7 (m 16 (k 10))
def cl:=T (a (a (a (a fI (m 200 v9)) (m 10 v10)) (m 99912358 v11)) (m 35722111 v12)) z0
def e:=L z0 v8
def fv:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def i:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def cm:=L z0 v10
def dA:=L v6 v4
def bO:=L z0 v5
def g:=L (m 2 v5) v9
def fw:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def cU:=L z0 (a (a v3 v7) v0)
def b:=L z0 v11
def j:=L z0 v12
def cV:=L (n v13) v11
def bG:=L z0 v6
def l:=L v1 v0
def bU:=L (a v6 v5) (a v4 v0)
def cW:=L (k 128) v13
def fy:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def fz:=L v13 fH
def fA:=L (m (-9) fH) v12
def fC:=L (n v0) v3
def fD:=L v5 (a v3 v0)
def dB:=L fH (n v13)
def dC:=L (m 11 fH) v12
def fE:=L (m 2 (a (n z1) z1)) (s (a v3 v7) v6)
def b2:=L z0 v9
def fF:=L (m 2 v2) (a v3 v0)
def dD:=E v2 z1
def b3:=L v5 z0
def fG:=E v6 z0
def c:=T (a (a (a (a (a (a fI (m 120 v6)) (m 200 v9)) (m (-1471312558) v10)) (m 10 v11)) (m 99912358 v12)) (m 35722111 v13)) z0
def r:=L (n v14) v12
def h:=L v6 z1
def cH:=L (a v0 v2) z1
def I:=L (a v2 v5) z1
def o:=L (k 128) v14
def t:=L v14 v10
def cI:=L fH (n v14)
def cd:=L (s (m 11 fH) (m 15 v14)) v13
def cY:=L (s (a fN v4) v0) (a (m 2 v3) (m 2 v7))
def bR:=L (s v10 v14) v8
def V:=L (a v0 v2) v6
def dI:=L v10 v4
def dJ:=L (a v14 v6) v4
def dK:=L z0 fH
def cZ:=L (m (-15) v14) v13
def x:=E v3 (s v4 v7)
def b1:=E v10 v14
def bS:=L (m 2 v14) v12
def bn:=L (m 6 v14) v13
def dL:=L (m 2 (a (k 31) z1)) fO
def cJ:=L v14 (m 16 (k 8))
def dM:=L (m 2 (a (k 35) z1)) fO
def dN:=L v14 fR
def dO:=L (m 2 (a (k 39) z1)) fO
def dP:=L v14 (m 16 (k 10))
def dQ:=L (m 2 (a (k 43) z1)) fO
def d0:=L v14 (m 16 (k 11))
def ce:=L (m 2 v2) v4
def dR:=L (m 4 v14) v12
def dT:=L (m 30 v14) v13
def bA:=L (a v2 (m 3 v5)) v15
def dU:=L (s fN v0) v4
def d1:=L (a v15 fN) (a v3 (m 2 v7))
def bp:=L z0 v15
def dV:=L v15 v14
def dW:=L (m (-10) v14) v13
def bd:=L (s (m 4 v10) (m 2 (a v4 v0))) v15
def dX:=L v15 (m 2 v14)
def dY:=L (m (-2) v14) v13
def bK:=L (s v15 v14) v12
def bT:=L v15 (m 3 v14)
def e0:=L fO (m 2 (k 31))
def bL:=L v5 z1
def cK:=L (m 16 (a (k 8) z1)) v14
def e1:=L fO (m 2 (k 35))
def d2:=L fT v14
def e2:=L fO (m 2 (k 39))
def d3:=L (m 16 (a (k 10) z1)) v14
def e3:=L fO (m 2 (k 43))
def d4:=L (m 16 (a (k 11) z1)) v14
def d5:=L (m 2 v14) v10
def cf:=L (a (m (-6) v14) (m 5 v15)) v13
def e5:=L v15 (s (m 4 v10) v14)
def cL:=L (m 4 v10) v12
def cM:=L (m 4 v10) v15
def d6:=E v8 v10
def d7:=E v10 (m 3 v14)
def d8:=L (m 4 v14) v8
def b5:=L (a v2 (m 3 v5)) v14
def bB:=L (k 128) v15
def bM:=L v15 v10
def d9:=L (a v6 v1) (a (a fP v14) v0)
def e7:=L (a v4 z1) v7
def y:=E v7 (s (a fN v14) v4)
def e8:=E fH (m 2 v15)
def e9:=L (m 0 v15) v13
def b6:=L (a v6 v1) (a (a fP v15) v0)
def w:=E v7 (s (a fN v15) v4)
def bq:=E fH (m 3 v14)
def br:=L (m (-13) v14) v13
def eb:=L fJ (m 2 (n (k 44)))
def ec:=L fK (m 4 (k 7))
def ed:=L (m 4 (a (k 7) z1)) fK
def da:=L (a (a v3 v15) (m 2 v6)) (m 4 (k 21))
def ee:=L fK (m 4 (k 8))
def ef:=L fJ (m 2 (n (k 61)))
def eg:=L (m 2 (a (n (k 61)) z1)) fJ
def eh:=L (m 2 (a (n (k 44)) z1)) fJ
def cN:=L (k 2) v9
def db:=L (k 3) v15
def ej:=E fH (m 4 v15)
def dc:=L (m (-2) v15) v13
def cg:=E fH (m 5 v14)
def ch:=L (m (-3) v14) v13
def ek:=L fM (a (a v3 v15) (m 2 v6))
def be:=G (m 2 (s (m 3 v4) fN)) (a (m 3 (s v14 v0)) v6)
def dd:=L (m 5 v7) (a (a (s (a (m 4 v10) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def B:=E v10 v15
def z:=E fH (m 6 v15)
def A:=L (m (-12) v15) v13
def em:=L (s v9 (m 2 v5)) (m 4 z0)
def bj:=L z0 v14
def bf:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bE:=L (m 4 (a z0 z1)) (s v9 (m 2 v5))
def de:=L (a (k 85) z1) v4
def df:=L v15 (m 16 (k 8))
def bF:=L fT v15
def dg:=L fU (m 2 z1)
def cO:=L (a z0 z1) v6
def ep:=L (k 3) v14
def er:=L (m 2 (a z1 z1)) fU
def cP:=L (m 16 (a (k 8) z1)) v15
def dh:=L (m 2 (a (n (k 25)) z1)) (s (s v4 v10) v6)
def cQ:=E fH (m 6 v14)
def cR:=L (m (-12) v14) v13
def b7:=L v9 z0
def es:=L z0 (s (a fS v6) v15)
def et:=L fK (m 4 (k 21))
def eu:=L fM (a (s (s v7 v4) v14) (m 2 v6))
def ev:=L fQ (m 4 (k 27))
def ew:=L fQ (m 4 (k 30))
def di:=L fL (s (a (a fS z1) v6) v14)
def ey:=L (m 4 (a (k 30) z1)) fQ
def ez:=L v15 fR
def eA:=L z0 (s (a fS v6) v14)
def eB:=E v15 z1
def dj:=L (k 2) fL
def bN:=G (m 2 (s (m 3 v4) fN)) (a (m 3 (s v15 v0)) v6)
def eC:=L (s (a (a fS z1) v6) v15) z0
def eE:=L fL z1
def eF:=L (m 7 v14) fH
def eG:=L (m (-9) v14) v13
def eH:=L (m 8 v14) fH
def eI:=E v10 (m 2 v14)
def cS:=L (m (-6) v14) v13
def eJ:=L (m 4 v14) v10
def eK:=L v16 v15
def eL:=L (m (-10) v15) v13
def ci:=L (m 4 (s (s (a v14 fN) v7) v4)) v16
def eN:=L v16 (m 2 v15)
def eO:=L (m 2 v15) v12
def dk:=L (s v16 v15) v12
def eP:=L v16 (m 3 v15)
def eQ:=L (m 6 v15) v13
def eR:=L (s v10 v15) v8
def eS:=L (m 2 v15) v10
def eT:=L (a (m (-6) v15) (m 5 v16)) v13
def dl:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v14)) (m 20 fL)) (m 2 v16)
def dm:=L v16 (k 508)
def eV:=L (a (k 133) z1) v3
def eW:=L v15 (m 16 (k 10))
def eX:=L (m 16 (a (k 10) z1)) v15
def J:Int:=2314245223
def M:Int:=35722111
def N:Int:=642997997
def U:Int:=99912358
def W:Int:=107166333
def b0:Int:=299737074
def b4:Int:=6428775685
def b8:Int:=1200
def b9:Int:=1928993991
def ba:Int:=214332666
def bb:Int:=4628490446
def bc:Int:=599474148
def bg:Int:=3857987982
def bh:Int:=493156904
def bi:Int:=689222257
def bk:Int:=2397896592
def bl:Int:=246578452
def bm:Int:=857330664
def bs:=-421411406
def bt:=-856892852
def bu:Int:=142888444
def bv:Int:=15431951928
def bw:Int:=2571991988
def bx:Int:=399649432
def bz:Int:=4114529262
def bC:Int:=1371510154
def bD:Int:=8229058524
def bH:=-428446426
def bI:Int:=1285755137
def bJ:Int:=2099802604
def bP:Int:=112860911
def bQ:Int:=225721822
def bV:=-1285755137
def bW:Int:=1100197716
def bX:Int:=178588654
def bY:Int:=314245023
def bZ:Int:=32916243696
def ca:Int:=457169918
def cb:Int:=8454780346
def cc:Int:=9302698307
def cn:=-1264234218
def co:Int:=10972078032
def cp:Int:=1200000120
def cq:Int:=1371509754
def cr:Int:=14466351648
def cs:Int:=1828679672
def ct:Int:=2043111452
def cu:Int:=2067666771
def cv:Int:=2640192083
def cw:Int:=2756889028
def cx:Int:=3049520172
def cy:Int:=305210125
def cz:Int:=3171465528
def cA:Int:=3314340876
def cB:Int:=4400790864
def cC:Int:=4413937674
def cD:Int:=4800000480
def cE:Int:=4900963588
def cF:Int:=685755077
def cG:Int:=7110095980
def cX:=-9139332246
@[reducible] def c0:List FQ.C:=[p [dE,dF] [1,1]]
@[reducible] def c1:List FQ.C:=[p [en,f1,f8] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [d,fk,D,fx] [2,1,1,3]]
@[reducible] def c3:List FQ.C:=[p [d,fB,dG,dH] [1,1,1,1]]
@[reducible] def c4:List FQ.C:=[p [bo,dS,dZ,e4,e6] [16,1,4,4,3],p [bo,ea,ei,el,eo] [16,1,4,4,6],p [bo,f,eD,eM,eU,eY] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [bo,f,dn,cj,eZ,f0,f2,f3] [5,3,3,3,1,2,6,2],p [bo,f,f4,f5,f6,f7,cT,dp] [7,6,8,8,2,3,3,12],p [bo,f,dq,dr,ds,dt,f9] [80,24,7,14,3,12,17]]
@[reducible] def c6:List FQ.C:=[p [bo,f,dq,dr,ds,fa,dt,fb,fc] [80,24,7,-3,3,17,12,51,17]]
@[reducible] def c7:List FQ.C:=[p [d,du,q,cj,dv,dw,dx,dy,dz,fd] [14,6,1,2,2,2,2,5,-1,1],p [d,du,q,cj,dv,dw,dx,dy,dz,fe] [14,6,1,2,2,1,2,5,-1,1],p [bo,ff,fg,fh,fi,fj,fl,fm,fo] [14,4,12,8,-3,6,6,10,12]]
@[reducible] def c8:List FQ.C:=[p [bo,f,dn,cj,ck,fp,fq,fr,fs,ft,fu] [10,14,6,6,2,2,2,-1,1,5,1]]
@[reducible] def c9:List FQ.C:=[p [cl,e,d,ck,fv,i,cm,dA,bO,g,fw,cU,b,j] [6,bg,17522781940,4402633964,bl,4135333542,60,2137742121,2198349438,b8,5213703981,856892852,bc,ba]]
@[reducible] def c10:List FQ.C:=[p [cl,e,cV,bG,d,q,ck,l,cm,g,bU,cW,fy,fz,fA] [1,N,U,2460513960,1002547121,133700091,400,bi,10,200,cq,49,J,99912407,M],p [cl,e,cV,d,fC,l,cm,g,fD,cW,cU,dB,dC,D,fE] [4,bw,bx,8911150952,3770941876,cw,40,800,5486039016,28687437,585076548,428336869,bu,17979161420,4900964068],p [cl,e,cV,d,l,cm,b2,cW,fF,cU,dB,dC,dD,b3,fG] [4,bw,bx,4010186884,cw,40,800,28687437,9256980892,5486040616,428336869,bu,-534800364,5486040616,4900964068]]
@[reducible] def c11:List FQ.C:=[p [c,e,r,h,d,cH,f,i,b,g,I,o,t,cI,cd,cY] [3,b9,b0,3675722691,2873922622,bP,bl,J,30,600,bz,8464828200,8443613696,1928446573,W,b4],p [c,e,r,h,d,f,i,b,bO,g,I,o,t,cI,cd,cY] [3,b9,b0,3675722691,2761061711,bl,J,30,bP,600,4227390173,8464828200,8443613696,1928446573,W,b4],p [c,e,r,d,f,i,b,g,I,bR,o,V,dI,dJ,dK,cZ] [6,310496800,bc,18605396614,bh,bb,60,b8,bD,3547491182,215211884,bQ,5280384166,7577167204,214223213,ba],p [c,e,bG,d,f,i,b,g,I,V,x,b1,bS,bn,dL,cJ] [3,b9,cv,cc,bl,J,30,600,bz,bP,bH,cC,b0,W,b4,cz],p [c,e,bG,d,f,i,b,g,I,V,x,b1,bS,bn,dM,dN] [3,b9,cv,cc,bl,J,30,600,bz,bP,bH,cC,b0,W,b4,cz],p [c,e,bG,d,f,i,b,g,I,V,x,b1,bS,bn,dO,dP] [3,b9,cv,cc,bl,J,30,600,bz,bP,bH,cC,b0,W,b4,cz],p [c,e,bG,d,f,i,b,g,I,V,x,b1,bS,bn,dQ,d0] [3,b9,cv,cc,bl,J,30,600,bz,bP,bH,cC,b0,W,b4,cz],p [c,e,bG,d,ck,f,i,b,g,bU,o,x,ce,b1,dR,dT] [6,bg,877613142,10150616268,401102673,bh,bb,60,b8,bD,1224,bt,4227390173,8827875348,bc,ba]]
@[reducible] def c12:List FQ.C:=[p [c,e,r,h,d,q,f,i,b,bO,g,bA,o,t,cd,dU,d1] [5,3214989985,499561790,6126204485,8030946237,4956468227,2125552446,5571663731,50,8573746464,1000,5143765078,4035615941,7214336056,178610555,2141684345,5143765078],p [c,e,r,h,d,q,bp,f,i,b,g,bA,o,t,cI,cd,d1] [4,bw,bx,cE,cG,cx,cA,ct,cD,40,800,cs,2286151641,cB,428336869,bu,5143020548],p [c,e,h,d,f,i,b,bO,g,I,o,t,x,j,dV,dW,bd] [6,bg,7351445382,5522123422,bh,bb,60,bQ,b8,cb,8315125047,16887227392,bt,bc,b4,ba,b4],p [c,e,h,d,cH,f,i,b,g,I,o,t,x,dX,bS,dY,bd] [6,bg,7351445382,5747845244,bQ,bh,bb,60,b8,bD,4799958986,16887227392,bt,b4,bc,ba,b4],p [c,e,h,cH,f,i,b,g,I,o,t,x,bK,bT,bn,bd,e0] [6,bg,13099290626,bQ,bh,bb,60,b8,bD,2959767251,28382917880,bt,bc,8703224159,ba,cc,5747845244],p [c,e,h,f,i,b,bL,g,t,V,x,bK,bT,bn,bd,cK,e1] [6,bg,29783129496,bh,bb,60,bD,b8,44841034928,cb,bt,bc,12817753421,ba,13417227569,7074296513,13976903768],p [c,e,h,f,i,b,bL,g,t,V,x,bK,bT,bn,bd,d2,e2] [6,bg,29783129496,bh,bb,60,bD,b8,44841034928,cb,bt,bc,12817753421,ba,13417227569,7074296513,13976903768],p [c,e,h,f,i,b,bL,g,t,V,x,bK,bT,bn,bd,d3,e3] [6,bg,29783129496,bh,bb,60,bD,b8,44841034928,cb,bt,bc,12817753421,ba,13417227569,7074296513,13976903768],p [c,e,h,d,f,i,b,g,I,t,V,x,bK,bT,bn,bd,d4] [6,bg,7577167204,5747845244,bh,bb,60,b8,bD,16887227392,bQ,bt,bc,5829301537,ba,b4,85844629],p [c,h,d,f,i,b,bO,g,I,bR,o,x,bK,d5,cf,bd,e5] [6,7351445382,5522123422,bh,bb,60,bQ,b8,cb,bg,2443505173,bt,bc,1714662546,ba,b4,4757638207],p [c,d,f,i,b,g,bU,o,V,x,ce,d5,cf,bd,cL,cM,d6] [3,5094160083,bl,J,30,600,bz,1071664548,438806571,bH,1894291801,857331273,W,209977311,b0,325854354,-1928993991],p [c,d,f,i,b,g,bU,bR,o,V,x,ce,cf,bd,cL,cM,d7] [3,5094160083,bl,J,30,600,bz,b9,1830,438806571,bH,1894291801,W,209977311,b0,325854354,-857331273],p [c,d,f,i,b,g,bU,bR,o,V,x,ce,cf,bd,cL,cM,d8] [3,5094160083,bl,J,30,600,bz,1071662718,1714664376,438806571,bH,1894291801,W,209977311,b0,325854354,857331273],p [c,e,h,q,f,i,b,g,b5,bB,bM,d9,e7,y,e8,j,e9] [7,4500985979,1827650970,12928170509,12222357902,3548843083,70,1400,3200189426,5201142856,9599261564,6749035309,4744693880,-9949224735,2199059354,699386506,250054777],p [c,e,r,d,q,bp,f,b,b2,b6,w,b1,bq,br,b3,eb,cJ] [24,bv,bk,cr,6719264352,1755231084,40755782268,240,4800,28648558218,-30656197072,-26000892752,4210405365,bm,bZ,252407770,173518567],p [c,e,r,d,f,i,b,b2,I,t,V,w,bq,br,b3,cK,ec] [6,bg,bc,23885780780,bh,bb,60,b8,2948674358,4029676022,5506105988,-6428775685,-214223213,ba,5280386566,1286546855,b4]]
@[reducible] def c13:List FQ.C:=[p [c,e,r,h,q,bp,f,b,b2,t,b6,w,bq,br,b3,ed,da] [24,bv,bk,5242859632,21185616000,8988406908,47988958092,240,4800,29869888434,32265146130,-32590694913,5442231070,bm,bZ,6356985121,2305873004],p [c,e,r,d,f,i,b,b2,bA,t,b6,w,bq,br,b3,d2,ee] [4,bw,bx,8060722232,2555382660,2824831812,40,800,1704954420,3669342134,1243719938,-4777296183,348630251,bu,371177356,366252177,1828621825],p [c,e,r,d,q,bp,f,b,b2,b6,w,b1,bq,br,b3,ef,d0] [24,bv,bk,cr,6719264352,1755231084,40755782268,240,4800,28648558218,-30656197072,-26000892752,4210405365,bm,bZ,252407770,173518567],p [c,e,r,h,d,q,bp,f,b,b2,t,b6,w,bq,br,b3,d4] [1,N,U,25240777,577523875,cy,85755017,1710777983,10,200,bW,cp,bV,bX,M,bC,131953],p [c,e,r,h,q,bp,f,b,b2,t,b6,w,bq,br,b3,d3,eg] [24,bv,bk,cr,21185616000,8988406908,47988958092,240,4800,35645127184,32265146130,-35478314288,6018699321,bm,bZ,4045833997,5775238750],p [c,e,r,h,q,bp,f,b,b2,o,t,b6,w,bq,br,b3,eh] [24,bv,bk,cr,21185616000,8988406908,47988958092,240,4800,4045833997,35645127184,32265146130,-35478314288,6018699321,bm,bZ,5775238750],p [c,e,r,h,d,q,f,i,b,bL,o,t,w,bq,br,cN,db] [1,N,U,1225240897,1777523995,cy,510777863,cp,10,bC,131953,bW,bV,bX,M,200,bI],p [c,e,h,d,q,f,i,b,g,b5,bB,bM,d9,y,ej,j,dc] [1,N,396655678,948938776,762380043,1339363082,371414901,10,200,ca,314398878,bW,828585219,bV,bX,U,M],p [c,e,r,d,q,bp,f,b,b2,o,t,b6,w,cg,ch,b3,da] [48,30863903856,4795793184,26913441136,15457790864,4520093248,82521195616,480,9600,336566341,53011416584,57801931976,-61817209684,8547014615,1714661328,65832487392,504815540],p [c,e,r,h,d,f,i,b,b2,bO,I,w,b1,cg,ch,ek,cJ] [24,bv,bk,80835987008,73518699168,1972627616,18513961784,240,4800,902877688,33819121384,-25715102740,-16118704088,5571882833,bm,25715102740,16710598661],p [c,e,r,h,d,q,bp,f,b,b2,t,b6,w,cg,ch,b3,cK] [1,N,U,25240777,577523875,cy,85755017,1710777983,10,200,bW,cp,bV,bX,M,bC,175755],p [c,e,r,h,d,q,f,i,b,bL,o,t,w,cg,ch,cN,db] [1,N,U,1225240897,1777523995,cy,510777863,cp,10,bC,175755,bW,bV,bX,M,200,bI],p [c,e,d,l,b,b5,bB,be,y,dd,B,z,j,A,cN,D,em] [1,N,1463061001,bi,10,910995874,500,324277709,61837253,450481594,bJ,bs,U,M,680738934,3583794481,680738734],p [c,e,h,q,bj,l,b,b5,bB,bM,be,bf,z,j,A,bE,dp] [3,b9,1301665816,15658081365,5750660871,cu,30,cq,11381699138,5082289826,2374056875,6942735669,cn,b0,W,600,17072546457],p [c,e,h,d,l,b,b5,be,y,B,z,j,A,D,bE,de,df] [1,N,301435850,1916886957,bi,10,ca,923805047,J,2404582816,bs,U,M,4037620437,200,457170318,304779712],p [c,e,d,bj,l,b,b5,be,y,B,z,j,A,D,bE,bF,cT] [1,N,1688301798,228585159,bi,10,ca,1000000100,J,bJ,bs,U,M,4037620437,200,500,225240797]]
@[reducible] def c14:List FQ.C:=[p [c,e,d,l,b,be,y,B,z,j,A,D,bE,bF,dg,cO,b3] [3,b9,7122170625,cu,30,J,5571225515,6299407812,cn,b0,W,13484371065,600,1500,bC,2753052994,bz],p [c,e,h,d,l,b,bL,be,y,B,z,j,A,D,bE,bF,ep] [1,N,225240797,1688301798,bi,10,cq,1000000100,J,bJ,bs,U,M,4494790355,200,500,cF],p [c,e,h,bj,l,b,b5,be,y,B,z,j,A,D,bE,bF,er] [1,N,3039077127,1916886957,bi,10,ca,1562767366,3439779755,bJ,bs,U,M,4037620437,200,500,1125534532],p [c,e,d,l,b,b5,be,y,bf,B,z,j,A,D,bE,cP,dh] [1,N,1916886957,bi,10,ca,884871430,2197444372,116800851,1986346115,bs,U,M,3570417033,200,113456989,340369467],p [c,e,bG,d,l,b,g,o,w,b1,cQ,j,cR,b7,es,D,et] [4,bw,585077028,18753208392,cw,40,2743020308,3371512354,-428775085,5027700062,-1685645624,bx,bu,2743019508,bb,17979161420,5057265531],p [c,e,h,q,bj,l,b,g,y,bf,B,z,j,A,b7,eu,ev] [1,N,2121342863,14258418037,2374056875,bi,10,cF,1658395972,4688302098,4788104502,-869461639,U,M,685754877,2240251915,1792200932],p [c,e,d,q,bj,l,b,g,y,bf,B,z,j,A,b7,cP,ew] [24,bv,54717318376,123332759384,2260046624,16541334168,240,16458121848,12442844140,57801931976,60197189672,-13789596435,bk,bm,16458117048,12252420970,14702890764],p [c,e,h,d,l,b,g,y,B,z,j,A,b7,di,D,ey,ez] [16,10287967952,23034055032,37984910000,11027556112,160,10972081232,-1715100340,20110800248,-1685316965,1598597728,571553776,co,18513961784,53402683896,20229062124,16857543770],p [c,e,d,q,l,b,g,y,bf,B,z,j,A,b7,eA,bF,cT] [1,N,3002546921,2248230353,bi,10,cF,bY,1685755177,bJ,bs,U,M,685754877,bY,500,1539485920],p [c,e,d,bj,l,b,g,y,B,z,j,A,b7,di,D,bF,cO] [1,N,688301698,1685755177,bi,10,cF,bY,bJ,bs,U,M,685754877,2000000200,2494790155,500,2774759503],p [c,e,h,d,l,b,b2,o,w,bf,b1,cQ,j,cR,dD,eB,b3] [1,N,1225240897,2688301898,bi,10,200,500,bY,2000000200,bJ,bs,U,M,-3505210445,bY,bC],p [c,e,h,d,l,b,g,be,y,B,z,j,A,b7,D,de,df] [3,b9,1361477468,7122170625,cu,30,2057265231,J,6942735669,9042428120,cn,b0,W,2057264631,13484371065,4114530462,2743018808],p [c,e,d,l,b,g,be,y,B,z,j,A,b7,D,bF,dg,cO] [3,b9,7122170625,cu,30,2057265231,J,5571225515,6299407812,cn,b0,W,2057264631,13484371065,1500,bC,2753052994],p [c,e,d,l,b,g,be,y,B,z,j,A,b7,dj,D,cP,dh] [9,5786981973,26872617863,6203000313,90,6171795693,6942735669,20828207007,14783692974,-3792702654,899211222,321498999,6171793893,2753052994,43206166189,4114534962,12343591386],p [c,e,d,l,b,g,o,V,bN,w,b1,cQ,j,cR,b7,eC,eE] [4,bw,8515009925,cw,40,2743020308,2000,15316395499,6743020708,14743021508,8399210416,-1685645624,bx,bu,2743019508,5486040616,2662765921],p [c,e,r,h,d,l,b,g,I,bA,o,bN,w,bf,b1,eF,eG] [2,1285995994,199824716,1349439745,4275561747,1378444514,20,400,1325363499,472552003,857331762,1101042049,2830574144,1797916302,4199605208,842822812,71444222]]
@[reducible] def c15:List FQ.C:=[p [c,e,r,h,d,l,b,g,I,bA,o,bN,w,bf,b1,cZ,eH] [2,1285995994,199824716,1349439745,4275561747,1378444514,20,400,1325363499,472552003,1271489242,1101042049,2830574144,1797916302,4199605208,71444222,842822812],p [c,r,h,d,f,i,b,g,bA,o,bN,b6,w,bf,eI,d6,cS] [24,bk,10660292942,35344761150,17287343313,6626817495,240,4800,co,30412818224,5144558593,13600929993,cX,3997975134,-18977349400,-15431951928,bm],p [c,r,h,d,f,i,b,g,bA,bR,o,bN,b6,w,bf,d7,cS] [24,bk,10660292942,35344761150,17287343313,6626817495,240,4800,co,bv,33958215696,5144558593,13600929993,cX,3997975134,-18977349400,bm],p [c,r,h,d,f,i,b,g,bA,o,bN,b6,w,bf,eJ,d8,cS] [24,bk,10660292942,35344761150,17287343313,6626817495,240,4800,co,68367517024,5144558593,13600929993,cX,3997975134,3545397472,bv,bm]]
@[reducible] def c16:List FQ.C:=[p [c,e,h,d,q,bj,f,i,b,g,b5,bB,bM,x,j,eK,eL,ci] [4,bw,cE,cG,cx,cA,ct,cD,40,800,cs,1686151287,cB,2857418464,bx,bI,bu,bI],p [c,e,h,d,q,bj,f,i,b,g,b5,bB,bM,x,eN,eO,dc,ci] [4,bw,cE,cG,cx,cA,ct,cD,40,800,cs,2342802566,cB,2857418464,bI,bx,bu,bI],p [c,e,h,d,q,bj,f,i,b,g,b5,bB,bM,x,dk,eP,eQ,ci] [4,bw,cE,cG,cx,cA,ct,cD,40,800,cs,2200154981,cB,2857418464,bx,886105705,bu,bI],p [c,h,d,q,bj,f,i,b,dA,g,b5,eR,bB,x,dk,eS,eT,ci] [3,2817405266,5847562440,1600486189,1970765202,1360670104,3428336875,30,858317425,600,cq,b9,5527483395,1799736878,b0,4199606229,W,835568739],p [c,e,h,d,l,b,g,y,B,z,j,A,b7,dl,D,dm,eV,eW] [40,25719919880,103870042040,184789063612,27568890280,400,27430203080,-13715101540,31422299240,16572322145,3996494320,1428884440,27430195080,bC,207221817280,2743020308,188575519700,148002845390],p [c,e,h,l,b,g,y,dd,B,z,j,A,b7,dj,dl,D,dm,eX] [130,83589739610,676614993549,89598893410,1300,89148160010,-91717959930,188575519700,762136791480,-146501442710,12988606540,4643874430,89148134010,175870958873,9171795993,943629624883,18343591986,61145371620]]
end _F634_0
private theorem _k0:FQ.allOk 1 _F634_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F634_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F634_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F634_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F634_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F634_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F634_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F634_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 10 _F634_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 13 _F634_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 14 _F634_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _F634_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _F634_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 16 _F634_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _F634_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F634_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 17 _F634_0.c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x49gen71s0r13 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact FQ.g13 _k9 0 h.q.hc h.q.hi h.q.hr h.q.hs h.so h.cz re un ut ezr kwz l0 y0
  ·exact FQ.g14 _k10 0 h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ue hmin erz t0 y0
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases h.vCases with q0|⟨q0,q7,q9,j4,y1,y6⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with q1|q1
    ·exact False.elim (FQ.f5 _k3 0 h.q.hv.1 ez kwz q1)
    ·exact FQ.g14 _k10 1 h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz ut uk hmin kwz tf y0 q0 q1
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    exact FQ.g14 _k10 2 h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 hmin kz kwz tf y0 q0 y6 ve
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w9:=h.q.he.2;have m2:=h.q.hc;have m3:=h.q.hL;have m4:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j0,j2⟩|⟨j0,j2⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·exact FQ.g16 _k12 0 m2 m3 w9 m4 h.q.hv.1 h.b0 h.so h.cz un ut av hmin hg j2 q0 q1
    ·exact FQ.g15 _k11 0 m2 m3 w9 m4 h.q.hv.2 h.b0 h.so h.cz ut uv hmin hg j0 j2 q1
   ·rcases more (by omega) with q1|q1
    ·exact FQ.g16 _k12 1 m2 m3 w9 m4 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hmin hg j0 j2 q1
    ·exact FQ.g15 _k11 1 m2 m3 w9 m4 h.b0 h.so h.cz un ut uv hmin hg j0 j2 q1
  ·exact FQ.g15 _k11 2 m2 m3 m4 h.b0 h.so h.cz ut uv cm hmin ie gr her j0 j2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w8:=h.q.he.1;have w9:=h.q.he.2;have m0:=h.q.hv.1;have m2:=h.q.hc;have m4:=h.q.hi;have x1:=h.cz;have x3:=h.b0;have x4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k16 0 m2 w9 m4 m0 h.q.ha x3 x4 x1 ut av hmin hg hk hL wax0 wax1 q0
    ·exact FQ.g16 _k12 2 m2 w9 m4 x3 x4 x1 un ut uv hmin hg hk hL wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k16 1 m2 w9 m4 m0 h.q.ha x3 x4 x1 ut av hmin hg hk wax0 wax1 wax3 q0
    ·exact FQ.g16 _k12 3 m2 w9 m4 h.q.hv.2 x3 x4 x1 ut uv hmin hg hk wax0 wax1 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k16 2 m2 w9 m4 m0 h.q.ha x3 x4 x1 ut av hmin hg hk lmu wax0 wax3 q0
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·exact FQ.g16 _k12 4 m2 w9 h.q.hv.2 x3 x4 x1 ut uv hmin hg hk lmu wax0 wax3 q0 q1
     ·rcases splitMultiple53 h.hd (by decide) (8) with q3|q3
      ·exact FQ.g15 _k11 3 m2 w8 m4 x3 x4 x1 ut uv ie hk q2 wax1 wax3 q1 q3
      ·rcases splitGap53 h.q.hp (by decide) (35) with q5|q5
       ·exact FQ.g16 _k12 5 m2 w9 x3 x4 x1 um ut hg ie hk lmu wax0 wax3 q0 q3 q5
       ·rcases splitMultiple53 h.hd (by decide) (9) with q4|q4
        ·exact FQ.g15 _k11 4 m2 w8 m4 x3 x4 x1 ut uv ie hk q2 wax1 wax3 q5 q4
        ·rcases splitGap53 h.q.hp (by decide) (39) with q6|q6
         ·exact FQ.g16 _k12 6 m2 w9 x3 x4 x1 um ut hg ie hk lmu wax0 wax3 q0 q4 q6
         ·rcases splitMultiple53 h.hd (by decide) (10) with q8|q8
          ·exact FQ.g15 _k11 5 m2 w8 m4 x3 x4 x1 ut uv ie hk q2 wax1 wax3 q6 q8
          ·rcases splitGap53 h.q.hp (by decide) (43) with j1|j1
           ·exact FQ.g16 _k12 7 m2 w9 x3 x4 x1 um ut hg ie hk lmu wax0 wax3 q0 q8 j1
           ·rcases splitMultiple53 h.hd (by decide) (11) with j3|j3
            ·exact FQ.g15 _k11 6 m2 w8 m4 x3 x4 x1 ut uv ie hk q2 wax1 wax3 j1 j3
            ·exact FQ.g16 _k12 8 m2 w9 m4 x3 x4 x1 ut uv hg ie hk lmu wax0 wax3 q0 j3
   ·exact FQ.g15 _k11 7 m2 w8 m4 h.q.hr x3 x4 x1 ut ue hmin hk rv q2 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g17 _k16 3 w9 m4 m0 h.q.ha x3 x4 x1 re ut av cm hmin hk lmu q2 y q0
   ·rcases nearDiv53 nuq with q1|⟨q1,j5⟩
    ·exact FQ.g16 _k12 9 w9 m4 x3 x4 x1 un ut uv cm hmin hk lmu q2 y q0 q1
    ·rcases h.bucket hg with q3|⟨q3,y2⟩|⟨q3,y2⟩|⟨q3,y2⟩
     ·exact False.elim (FQ.f2 _k1 0 hmin q2 q3)
     ·exact FQ.g16 _k12 10 m4 x3 x4 x1 ut ue hmin ie hk rv q2 y q0 q1 j5 y2
     ·exact FQ.g16 _k12 11 m4 x3 x4 x1 ut ue cm hmin ie hk rv y q0 q1 j5 q3
     ·exact FQ.g16 _k12 12 m4 x3 x4 x1 ut ue cm hmin ie hk rv y q0 q1 j5 y2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pole.1;have w9:=h.q.he.2;have m0:=h.q.hv.1;have m1:=h.q.hv.2;have m2:=h.q.hc;have m3:=h.q.hL;have m4:=h.q.hi;have m6:=h.q.ha;have x1:=h.cz;have x2:=h.bi;have x3:=h.b0;have x4:=h.so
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
  rcases h.bucket hg with q2|⟨q2,j7⟩|⟨q2,j7⟩|⟨q2,j7⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f9 _k7 0 m0 m1 m6 x3 x4 hmin hg hw high.eq wax0)
   ·exact False.elim (FQ.f9 _k7 1 m0 m1 m6 x3 x4 hmin hg hw high.eq wax0)
   ·exact FQ.g16 _k12 13 m2 w9 m0 x3 x4 x1 ut av hmin hg la hw high.eq wax0 wax1 wax2
   ·rcases h.uCases with q0|⟨q0,q7,q9,j4,y1⟩
    ·rcases splitMultiple53 hgre (by decide) (-44) with q1|q1
     ·rcases splitMultiple53 h.hd (by decide) (8) with q3|q3
      ·exact FQ.g16 _k12 14 m2 m3 m4 m0 m6 x3 x1 w3 la high.eq q2 wax0 wax1 q0 q1 q3
      ·rcases splitMultiple53 hgap (by decide) (7) with q5|q5
       ·exact FQ.g16 _k12 15 m2 m3 m4 x3 x4 x1 w3 uv hg ie high.eq wax0 wax1 q0 q3 q5
       ·rcases splitMultiple53 hkpe (by decide) (21) with q4|q4
        ·exact FQ.g16 _k13 0 m2 m3 w9 m0 m6 x3 x1 w3 hg la high.eq wax0 wax1 q0 q5 q4
        ·rcases splitMultiple53 h.hd (by decide) (9) with q6|q6
         ·exact False.elim (FQ.f6 _k4 0 w9 wax0 q5 q4 q6)
         ·rcases splitMultiple53 hgap (by decide) (8) with q8|q8
          ·exact FQ.g16 _k13 1 m2 m3 m4 x3 x4 x1 w3 av hg la high.eq wax0 wax1 q0 q6 q8
          ·rcases splitMultiple53 h.hd (by decide) (10) with j1|j1
           ·exact False.elim (FQ.f10 _k8 0 w9 m0 m1 m6 x3 x4 hg high.eq wax0 q8 j1)
           ·rcases splitMultiple53 hgre (by decide) (-61) with j3|j3
            ·rcases splitMultiple53 h.hd (by decide) (11) with j8|j8
             ·exact FQ.g16 _k13 2 m2 m3 m4 m0 m6 x3 x1 w3 la high.eq q2 wax0 wax1 q0 j3 j8
             ·exact FQ.g16 _k13 3 m2 m3 w9 m4 m0 m6 x3 x1 w3 hg la high.eq wax0 wax1 q0 j8
            ·exact FQ.g16 _k13 4 m2 m3 w9 m0 m6 x3 x1 w3 hg la high.eq wax0 wax1 q0 j1 j3
     ·exact FQ.g16 _k13 5 m2 m3 w9 m0 m6 x3 x1 w3 hmin hg la high.eq wax0 wax1 q0 q1
    ·exact FQ.g16 _k13 6 m2 m3 w9 m4 m0 x3 x4 x1 um hmin hg high.eq wax0 wax1 q7 q9
   ·exact FQ.g16 _k13 7 m2 w9 m4 m0 x3 x4 x1 ut av hmin hg la high.eq wax0 wax1 wax3
   ·rcases h.uCases with q0|⟨q0,q7,q9,j4,y1⟩
    ·rcases splitMultiple53 hkpe (by decide) (21) with q1|q1
     ·exact FQ.g16 _k13 8 m2 m3 m4 m0 m6 x3 x1 w3 hmin hg la high.eq wax0 wax2 q0 q1
     ·rcases splitMultiple53 h.hd (by decide) (8) with q3|q3
      ·exact FQ.g16 _k13 9 m2 m3 w9 m4 x3 x4 x1 w3 un uv high.eq q2 wax0 wax2 q1 q3
      ·exact FQ.g16 _k13 10 m2 m3 w9 m4 m0 m6 x3 x1 w3 hg la high.eq wax0 wax2 q0 q3
    ·exact FQ.g16 _k13 11 m2 m3 w9 m4 m0 x3 x4 x1 um hmin hg high.eq wax0 wax2 q7 q9
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,q9,j4⟩|⟨q0,q7,q9,j4⟩|⟨q0,q7,q9,j4,y1⟩|⟨q0,q7,q9,j4,y1⟩
    ·rcases h.vCases with q1|⟨q1,j5,j9,j6,y3,y8⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
      ·exact FQ.g16 _k13 12 m2 m4 x2 x1 av hmin lm high.eq high.w5 q2 wax0 wax1 wax2 q0 q1 q3
      ·rcases h.cash67 with q5|⟨q5,y5⟩
       ·exact False.elim (FQ.f1 _k0 0 q0 q5)
       ·rcases step53 r (85) with q4|q4
        ·exact FQ.g16 _k13 13 m2 w9 m0 m6 x2 x1 av hmin hg lm high.w2 wax0 wax1 wax2 q3 q4
        ·rcases splitMultiple53 h.hd (by decide) (8) with q6|q6
         ·exact FQ.g16 _k13 14 m2 w9 m4 x2 x1 av lm high.eq q2 wax0 wax1 wax2 q1 q3 q4 q6
         ·rcases splitMultiple53 hrp (by decide) (-25) with q8|q8
          ·rcases splitMultiple53 h.hd (by decide) (9) with j1|j1
           ·exact False.elim (FQ.f7 _k5 0 w9 m0 m1 m6 lm q2 q8 j1)
           ·rcases splitMultiple53 hgre (by decide) (1) with j3|j3
            ·rcases step53 e (0) with j8|j8
             ·exact FQ.g16 _k13 15 m2 m4 m6 x2 x1 av lm high.eq q2 wax0 wax1 wax2 q1 q3 j1 j8
             ·rcases h.uCases with o3|⟨o3,t7,o7,t8,t9⟩
              ·exact FQ.g16 _k14 0 m2 m4 x2 x1 lm high.eq q2 wax0 wax1 wax2 q1 q3 j1 j3 j8 o3
              ·exact FQ.g16 _k14 1 m2 w9 m4 x2 x1 um lm high.eq q2 wax0 wax1 wax2 q1 q3 j1 o7
            ·exact FQ.g16 _k14 2 m2 w9 m6 x2 x1 av lm high.eq q2 wax0 wax1 wax2 q1 q3 j1 j3
          ·exact FQ.g16 _k14 3 m2 m4 x2 x1 av lm high.eq high.w2 q2 wax0 wax1 wax2 q1 q3 q6 q8
     ·exact False.elim (FQ.f1 _k0 0 q0 y3)
    ·rcases h.vCases with q1|⟨q1,j5,j9,j6,y3,y8⟩
     ·rcases splitMultiple53 hgap (by decide) (21) with q3|q3
      ·exact FQ.g16 _k14 4 m2 h.q.he.1 m4 x2 x1 ut hmin high.eq q2 wax0 wax1 wax2 q0 q7 q1 q3
      ·rcases splitMultiple53 hkpe (by decide) (27) with q5|q5
       ·exact FQ.g16 _k14 5 m2 w9 m0 m6 x2 x1 ut high.eq high.w2 q2 wax0 wax1 wax2 q0 q3 q5
       ·rcases splitMultiple53 h.hd (by decide) (8) with q4|q4
        ·exact False.elim (FQ.f6 _k4 1 w9 wax0 q3 q5 q4)
        ·rcases splitMultiple53 hkpe (by decide) (30) with q6|q6
         ·exact FQ.g16 _k14 6 m2 m4 m0 m6 x2 x1 ut high.eq high.w2 q2 wax0 wax1 wax2 q0 q4 q6
         ·rcases splitMultiple53 h.hd (by decide) (9) with q8|q8
          ·exact FQ.g16 _k14 7 m2 w9 m4 x2 x1 ut high.eq q2 wax0 wax1 wax2 q0 q9 q1 q6 q8
          ·rcases step53 e (0) with j1|j1
           ·exact FQ.g16 _k14 8 m2 m4 m0 x2 x1 ut high.eq high.w2 q2 wax0 wax1 wax2 q0 q7 q8 j1
           ·exact FQ.g16 _k14 9 m2 m4 m6 x2 x1 ut high.eq q2 wax0 wax1 wax2 q0 q9 q1 q8 j1
     ·exact FQ.g16 _k14 10 m2 w9 m4 x2 x1 w3 hmin high.eq high.w2 q2 wax0 wax1 wax2 q1 j5 y8
    ·rcases h.vCases with q1|⟨q1,j5,j9,j6,y3,y8⟩
     ·rcases step53 r (85) with q3|q3
      ·exact False.elim (FQ.f7 _k5 1 w9 m6 hmin hg lm q7 q1 q3)
      ·rcases splitMultiple53 h.hd (by decide) (8) with q5|q5
       ·exact FQ.g16 _k14 11 m2 w9 m4 x2 x1 ut lm high.eq q2 wax0 wax1 wax2 q0 q1 q3 q5
       ·rcases splitMultiple53 hrp (by decide) (-25) with q4|q4
        ·rcases splitMultiple53 h.hd (by decide) (9) with q6|q6
         ·exact False.elim (FQ.f8 _k6 0 w9 m6 lm high.eq high.w2 q2 q7 q4 q6)
         ·rcases splitMultiple53 hgre (by decide) (1) with q8|q8
          ·rcases step53 p (508) with j1|j1
           ·rcases step53 k (133) with j3|j3
            ·exact False.elim (FQ.f9 _k7 2 w9 lm high.eq q2 wax0 q7 q1 q6 j3)
            ·rcases splitMultiple53 h.hd (by decide) (10) with j8|j8
             ·exact FQ.g17 _k16 4 m2 w9 m4 x2 x1 ut high.eq q2 wax0 wax1 wax2 q0 j4 q1 j1 j3 j8
             ·exact FQ.g17 _k16 5 m2 w9 x2 x1 ut high.eq high.w5 q2 wax0 wax1 wax2 q0 q7 j4 q1 j1 j8
           ·rcases step53 e (0) with j3|j3
            ·exact False.elim (FQ.f3 _k2 0 m4 q7 q1 j3)
            ·exact FQ.g16 _k14 12 m2 m4 x2 x1 ut lm high.eq q2 wax0 wax1 wax2 q0 q1 q6 q8 j3
          ·exact False.elim (FQ.f7 _k5 2 w9 m6 lm high.eq high.w2 q7 q8)
        ·exact FQ.g16 _k14 13 m2 m4 x2 x1 ut lm high.eq q2 wax0 wax1 wax2 q0 q7 q1 q5 q4
     ·exact False.elim (FQ.f6 _k4 2 w9 m4 high.w2 q9 q1 j5)
    ·exact FQ.g16 _k14 14 m2 m4 x2 x1 ut hmin ie lm high.eq q2 wax0 wax1 wax2 q0 q7 q9
    ·exact FQ.g16 _k14 14 m2 m4 x2 x1 ut hmin ie lm high.eq q2 wax0 wax1 wax2 q0 q7 q9
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact FQ.g16 _k14 15 m2 m3 w9 m4 x2 x1 ut uv av hmin lm high.eq high.w2 q2 wax0 y7
    ·exact FQ.g16 _k15 0 m2 m3 w9 m4 x2 x1 ut uv av hmin lm high.eq high.w2 q2 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k15 1 m3 w9 m4 x3 x4 x1 ut av hmin lm la high.eq high.w2 q2 j7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k15 2 m3 w9 m4 x3 x4 x1 ut av cm hmin lm la high.eq high.w2 q2 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k15 3 m3 w9 m4 x3 x4 x1 ut av hmin lm la high.eq high.w2 q2 j7 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x49gen71s0r13
section ProofsPointG64Skip63
namespace ProximityPrize.SubmissionBinaryLower
namespace _F634_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def i6:=m 4 (a (s v3 v4) v7)
def i7:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v13) v6)
def i8:=a (a (a (a (a (a (a (m 17947153 (s v0 v1)) (m 17715423 v1)) (m (-16639665) v2)) (m 3726858 v3)) (m 10021839 (s v4 v5))) (m (-13748097) v6)) (m (-4268827) (s v7 v5))) (m 1024605 v8)
def i9:=a (a (a (a (a (a (a (m 18090258 (s v0 v1)) (m 17667696 v1)) (m (-16594514) v2)) (m 3775133 v3)) (m 9936409 (s v4 v5))) (m (-13710942) v6)) (m (-4435557) (s v7 v5))) (m 1423834 v8)
def ia:=s (s (s i7 (m 42 v0)) (k 16)) (m 15 v13)
def ib:=m 3 (k 64)
def ic:=s (a (a (s (m 2 v4) v7) z1) v6) v13
def ie:=m 2 (k 64)
def ig:=s v4 v6
def ih:=m 7 (k 64)
def ii:=m 4 (a (s v3 v4) v5)
def ij:=m 5 (a (a (s (m 8 v2) (m 4 v5)) v7) v4)
def ik:=s (a (m 3 v6) v2) (m 2 v0)
def il:=a (a (a i9 (m 16717046 v6)) (m 249455 v9)) (m 1593169 v10)
def im:=s v2 v3
def io:=s (s (s (a i7 (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v13)
def ip:=a (s (m 4 v2) (m 3 v0)) v1
def iq:=s (a (m 3 v4) v1) (m 2 v0)
def ir:=a (a (a i8 (m 50 v6)) (m 250130 v9)) (m 1592923 v10)
def it:=a z0 z1
def iu:=s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)
def iv:=m 2 (a (k 21) z1)
def iw:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def ix:=m 2 (a (k 20) z1)
def bg:=T (a (a (a (a i9 (m 249455 v9)) (m 1593169 v10)) (m 196361 v11)) (m 352124 v12)) z0
def b:=L z0 v8
def d:=L z0 v0
def e:=L v1 v0
def h:=L z0 v9
def j:=L z0 v10
def b3:=L z0 v5
def bu:=L (a v6 v5) (a v4 v0)
def b8:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def N:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def eB:=L z0 (a (a v3 v7) v0)
def f5:=E (a (s v3 v4) v7) z0
def bF:=L z0 v11
def ff:=L z0 v12
def c:=L (m (-2) (k 64)) v11
def A:=L z0 v6
def l:=L z0 v2
def bm:=L v5 z1
def o:=L (m 2 v5) v10
def bi:=L (a (a v6 v0) v2) z1
def df:=L (s (m 2 v7) (m 2 v0)) v13
def V:=E i6 (k 64)
def b9:=L (m (-4) (k 64)) v12
def fz:=L (a (a (s (m 8 v3) (m 4 v7)) v13) v6) (s (a (k 34) (m 31 v0)) z1)
def bJ:=L z0 v4
def I:=L z0 v13
def M:=L (a (a iu v13) v6) v9
def be:=L (a (s i7 (m 18 v10)) (m 10 v5)) v9
def bl:=L (a v0 v2) z1
def D:=L (a v2 (m 3 v5)) v13
def di:=L (s (a (s i7 (m 40 v4)) (m 10 v13)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def ba:=L v13 (a (a (m 2 v4) v0) z1)
def b7:=L (a v2 v5) z1
def eh:=L v3 (s v13 (m 2 v7))
def J:=L v10 z0
def ei:=L (s ia (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def i:=L v6 z1
def ej:=L (s ia (m 20 (s (a v13 (k 3)) (m 4 v7)))) (m 2 v9)
def dj:=L v6 v4
def ek:=L (a v4 (m 2 v7)) (m 2 v13)
def el:=L (s ia (m 20 (a (s (m 3 v4) (m 2 v13)) (k 3)))) (m 2 v9)
def cn:=L (s ia (m 10 (a (s (s (m 7 v13) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def fT:=L v9 (k 219)
def r:=L v2 z0
def fU:=L z0 v7
def fV:=L v13 (k 3)
def fW:=L (a (k 3) z1) v13
def fX:=L v7 (n z1)
def bv:=L (a v0 v1) z1
def hZ:=E (m 4 (a im v5)) (k 64)
def i0:=L (s (a (s ij (m 40 v3)) (m 10 v7)) (k 2)) (m 3 (a (a v6 (k 34)) (m 31 v0)))
def i1:=L (s (s (s (s ij (m 42 v0)) (k 16)) (m 15 v7)) (m 10 (a (s (s (m 7 v7) (m 12 v5)) (m 4 v3)) (k 3)))) (m 2 v6)
def i2:=L v6 (k 219)
def em:=E v1 z1
def i3:=E v7 z1
def i4:=L (k 2) v3
def fY:=L (a (k 219) z1) v9
def en:=L (s ia (m 20 (a (s (s (m 3 v13) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bK:=L v0 z0
def f1:=L (k 2) v0
def eo:=L (s (m 5 iu) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bw:=E i6 ie
def q:=L (m (-8) (k 64)) v12
def fZ:=L ib i6
def bo:=L (m (-12) (k 64)) v12
def cX:=L v5 (a v3 v0)
def g0:=L (m 2 v2) (a v3 v0)
def g1:=L i6 (n (k 64))
def g2:=L (m 3 i6) v12
def bC:=T (a (a (a il (m (-3758147) v13)) (m 196361 v11)) (m 352124 v12)) z0
def t:=L ip (s (m 2 v3) v7)
def co:=L (s v13 (k 64)) v8
def bW:=L (k 64) v13
def B:=L (a v0 v2) v6
def ep:=L (a (m (-12) (k 64)) (m 3 i6)) v12
def er:=L (s (m 2 v13) v0) v4
def y:=T (a (a (a il (m (-3758147) v14)) (m 196361 v11)) (m 352124 v12)) z0
def f:=L z0 v1
def bP:=L (s v14 (k 64)) v8
def b4:=L (k 64) v14
def g3:=L i6 z0
def es:=L (a (m 2 v14) v13) (a v7 v4)
def et:=L v13 v4
def eu:=L ie v13
def i5:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dk:=L (a (k 64) v6) v4
def g4:=L ie i6
def g5:=L (s (m 3 i6) (m 15 (k 64))) v12
def ev:=L v14 v4
def ew:=L v7 v4
def g6:=L (m 5 (k 64)) i6
def bj:=L ih i6
def br:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def bk:=L (n (k 64)) v11
def g7:=L v15 (k 64)
def ey:=L (m (-5) (k 64)) v12
def cI:=L (m 4 (s (s (a v13 (m 2 v14)) v7) v4)) v15
def g8:=L v14 (k 64)
def cJ:=L (s (m 4 v13) (m 2 (a v4 v0))) v14
def g9:=L v15 ie
def e0:=L ie v12
def f2:=L v14 ie
def f3:=L v15 ib
def e1:=L (k 64) v11
def cg:=L (m 9 (k 64)) v12
def f4:=L v14 ib
def ga:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def gb:=L (m 2 v5) (a v4 v0)
def eC:=L (m 2 v2) v4
def bz:=E v13 (k 64)
def dc:=L ib v11
def f6:=L (s v15 ie) v11
def f7:=L ie v14
def f8:=L (a (m (-3) (k 64)) (m 3 v15)) v12
def f9:=L (s v14 ie) v11
def fa:=L (a (m (-3) (k 64)) (m 3 v14)) v12
def dy:=L ip (s (m 2 v3) v5)
def e2:=L (k 64) v7
def fb:=L (a v4 z1) v5
def dz:=E v5 (s (a (m 2 v7) v6) v4)
def gc:=E ii (m 0 (k 64))
def gd:=E ii (m 1 (k 64))
def fc:=L (a v4 z1) v7
def g:=E v7 (s (a (m 2 v14) v13) v4)
def fd:=L (m (-9) (k 64)) v12
def cB:=E i6 ib
def cC:=L (m (-6) (k 64)) v12
def gf:=L v4 (k 57)
def fe:=L ip (s (m 2 v3) v6)
def gg:=L (a v0 v2) v5
def gh:=E (m 4 (a (s v3 v4) v6)) ib
def eD:=L (a (k 57) z1) v4
def fg:=L v3 (k 35)
def z:=L v5 z0
def e3:=L it v6
def gi:=L (a (k 35) z1) v3
def cD:=L (k 2) v10
def dA:=L (k 3) v13
def dd:=E v2 z1
def dB:=E v13 z1
def gj:=E ii (m 4 (k 64))
def gk:=L v3 (k 37)
def ch:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v13) v0)
def cS:=E i6 (m 4 (k 64))
def b6:=L (m (-3) (k 64)) v12
def gl:=L ig (m 2 (k 25))
def gm:=L (a (k 37) z1) v3
def fh:=L (m 2 (a (k 25) z1)) ig
def gn:=L v3 (k 38)
def go:=L (a (k 38) z1) v3
def gp:=E ii (m 5 (k 64))
def gq:=L v4 (k 44)
def e4:=E i6 (m 5 (k 64))
def e5:=L (m 0 (k 64)) v12
def fi:=L ig (m 2 (k 22))
def cT:=L (a (k 44) z1) v4
def x:=E v14 (k 64)
def fj:=L (m 2 (a (k 22) z1)) ig
def dC:=L (k 64) v5
def eE:=L (a v0 v1) v3
def cU:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def fk:=L v2 (k 42)
def fl:=L (a v0 v1) v5
def fm:=G (m 2 (s (m 3 v3) (m 2 v10))) (a (m 3 (s v9 v0)) v5)
def fo:=E v6 (s (a (m 2 v10) v9) v3)
def fp:=E v10 (k 64)
def fq:=L ih (m 4 (a im v6))
def fr:=L (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v9) v5)) (m 18 v8)) (m 10 v4)) v7
def gr:=L (s v3 v5) (m 2 (k 21))
def gs:=L v8 (k 49)
def gu:=L v7 (k 149)
def cV:=L (a v0 v1) v4
def eF:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v6 v0)) v4)
def eG:=E v5 (s (a (m 2 v7) v6) v3)
def dD:=E v7 (k 64)
def cE:=L ih (m 4 (a im v5))
def eH:=L v2 (k 68)
def e6:=L z0 v3
def gv:=G (m 2 (s (m 3 v2) (m 2 v9))) (a (m 3 (s v8 v0)) v4)
def gw:=E v5 (s (a (m 2 v9) v8) v2)
def gx:=E v9 (k 64)
def gy:=L ih (m 4 (a (s v1 v2) v5))
def gz:=L (a (s (m 5 (a (a (s (m 8 v1) (m 4 v5)) v8) v4)) (m 18 v7)) (m 10 v3)) v6
def gA:=L (s v2 v4) (m 2 (k 21))
def fs:=L (a (k 42) z1) v2
def gB:=L v7 (k 49)
def gC:=L v6 (k 204)
def e7:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def de:=E v4 (s (a (m 2 v6) v5) v2)
def dE:=E v6 (k 64)
def e8:=L ih (m 4 (a (s v1 v2) v4))
def dF:=L im (m 2 (k 21))
def eI:=L v1 (k 69)
def b1:=E i6 ih
def cF:=L ig (m 2 (k 21))
def ci:=L (a (k 42) z1) v4
def eJ:=L v10 (k 49)
def bA:=L v1 z0
def bI:=L (a (k 69) z1) v3
def bt:=L (a (k 68) z1) v3
def cj:=L it v0
def cG:=L it v1
def gD:=L (a (k 49) z1) v1
def gE:=L (s v1 (m 2 v0)) (m 4 (k 12))
def ft:=L (a (a (s (s (s (m 8 v1) (m 4 v4)) (k 34)) (m 31 v0)) v6) v3) v5
def fu:=E v4 (s (a (m 2 v7) v6) v2)
def fv:=L (m 5 v4) (a (a (s (a (m 4 v7) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def gF:=E (m 4 (a (s v1 v2) v4)) ih
def fw:=L (a (k 68) z1) v1
def fx:=L v5 (k 155)
def bU:=L (m 4 (a (k 12) z1)) (s v10 (m 2 v5))
def e9:=L (a (k 155) z1) v9
def cH:=L v3 z1
def eK:=L (k 3) v4
def gG:=L v6 (a z1 (s v6 v8))
def eL:=L iv (s v3 v4)
def eM:=L v2 (k 69)
def gH:=L (s v6 v8) (m 2 z1)
def gI:=L ig v4
def gJ:=L iv im
def gK:=L (m 2 (a z1 z1)) ig
def gL:=L v2 (k 44)
def ct:=L (m 5 v7) (a (a (s (a (m 4 v14) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def eN:=L v3 (k 69)
def bV:=L iv ig
def gM:=L v9 (k 176)
def gN:=L (a (k 176) z1) v9
def eO:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def eP:=L (a (k 44) z1) v3
def fy:=L v4 z0
def fA:=L (s v10 (m 2 v5)) (m 4 (k 11))
def gO:=L z1 v0
def gP:=L v1 (k 49)
def gQ:=L (m 4 (a (k 11) z1)) (s v1 (m 2 v0))
def fB:=L (a (a (s (s (s (m 8 v2) (m 4 v5)) (k 34)) (m 31 v0)) v7) v4) v6
def eQ:=E v5 (s (a (m 2 v8) v7) v3)
def fC:=L (m 5 v5) (a (a (s (a (m 4 v8) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def eR:=E v8 (k 64)
def fD:=L v6 (k 138)
def gR:=L (m 5 v4) (a (a (s (a (m 4 v5) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def gS:=E v5 (k 64)
def gT:=L (a (k 44) z1) v2
def fE:=L it v3
def dG:=L (a (k 49) z1) v10
def fF:=L (k 64) v4
def fG:=E v2 (s (a (m 2 v4) v3) v1)
def gU:=E (m 4 (a (s v0 v1) v2)) ih
def gV:=L (k 3) v3
def gW:=L (a (k 69) z1) v0
def gX:=L v1 (k 44)
def fH:=L (k 64) v6
def gY:=L z0 (s (a (s (m 2 v2) v4) v3) v5)
def dH:=L ik ic
def ck:=L (s io (m 20 ic)) (m 2 v9)
def fI:=L v9 (k 514)
def eS:=L (a (k 514) z1) v9
def eT:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def eU:=E v5 z1
def eV:=L v13 (a z1 (s v13 v15))
def eW:=L (s v13 v15) (m 2 z0)
def ea:=L z0 (s (a (s (m 2 v4) v7) v6) v13)
def gZ:=L v9 (k 504)
def h0:=L (a (k 504) z1) v9
def fJ:=L v4 z1
def h1:=L (k 2) iq
def h2:=E (m 4 (a im v5)) ih
def h3:=L (s (a (a (s (m 2 v3) v5) z1) v4) v7) iq
def h4:=L (s (s (s (s (a ij (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v7)) (m 20 iq)) (m 2 v6)
def h5:=L (a (k 69) z1) v2
def h6:=L v6 (k 514)
def h7:=L v7 z0
def eb:=L (s io (m 20 ik)) (m 2 v9)
def eX:=L it v13
def fK:=L ic ik
def h8:=L iw (s (a (m 3 v3) v1) (m 2 v0))
def bG:=G (m 2 (s (m 3 v4) (m 2 v14))) (a (m 3 (s v13 v0)) v6)
def dg:=L ic z0
def dh:=L (s (s (a i7 (m 35 v6)) (k 25)) (m 21 v0)) v9
def bB:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cu:=L (m 8 (k 64)) i6
def dI:=E v14 ie
def dJ:=E v8 v14
def cl:=E v14 ib
def cm:=L (m 2 v14) (m 3 v8)
def fL:=L i6 (m 15 (k 64))
def cv:=E i6 (m 16 (k 64))
def fM:=L (m 17 (k 64)) i6
def fN:=L (m 4 (k 64)) v8
def bh:=T (a (a (a (a i8 (m 250130 v9)) (m 1592923 v10)) (m 193186 v11)) (m 351274 v12)) z0
def ec:=L v7 (a v4 v0)
def h9:=L (s v13 v14) (a (m 2 v4) (m 2 v0))
def ha:=L v13 (a z1 (s v13 v14))
def bn:=T (a (a (a ir (m (-3740979) v13)) (m 193186 v11)) (m 351274 v12)) z0
def w:=T (a (a (a ir (m (-3740979) v14)) (m 193186 v11)) (m 351274 v12)) z0
def ed:=E v3 (s v4 v7)
def eY:=L v3 z0
def fO:=L z1 v5
def hb:=L (k 2) (a v4 v0)
def hc:=L v1 z1
def fP:=L (s v0 v1) (m 2 z0)
def hd:=L (m 2 it) ig
def he:=L ig (m 2 (k 28))
def hf:=L (m 2 (a (k 28) z1)) ig
def hg:=L v4 (k 51)
def hh:=L (a (k 51) z1) v4
def hi:=L im (m 2 (k 20))
def hj:=L (s v8 (m 2 v4)) (m 4 (k 12))
def hk:=L ix (s v3 v5)
def hl:=L v7 (k 167)
def hm:=L v9 z1
def hn:=L v0 (a z1 (s v0 v1))
def ho:=L (a z1 z1) v0
def ee:=L (s v10 (m 2 v5)) (m 4 (k 12))
def hp:=L v9 (k 167)
def cW:=L ix ig
def hq:=E v2 (s (a (m 2 v4) v3) v0)
def hr:=L z0 (s (a (s (m 2 v0) v2) v1) v3)
def hs:=L ix (s v0 v1)
def ht:=L v0 (k 42)
def hu:=E v4 (k 64)
def hv:=L ih (m 4 (a (s v0 v1) v2))
def hw:=L v0 (k 69)
def hx:=L (a (k 42) z1) v1
def ef:=L ik z1
def hy:=L i6 (m 9 (k 64))
def hz:=E i6 (m 10 (k 64))
def hA:=L (m 11 (k 64)) i6
def fQ:=E v5 ib
def hB:=L im (m 2 (k 63))
def eg:=L (m 2 (a (k 63) z1)) ig
def eZ:=E v13 ib
def f0:=L (m 2 v13) (m 3 v8)
def hC:=L v4 (k 128)
def hD:=L (a (k 128) z1) v4
def hE:=L v7 (k 256)
def hF:=L v7 (a z1 (s v7 v9))
def hG:=E v6 (s (a (m 2 v8) v7) v4)
def hH:=E v8 ib
def hI:=E (m 4 (a (s v3 v4) v6)) (m 16 (k 64))
def hJ:=L (m 2 (a (k 63) z1)) (s v4 v5)
def hK:=L (s v7 v9) (m 2 z0)
def hL:=L (k 2) (s (a (m 3 v5) v2) (m 2 v0))
def hM:=L (a (k 256) z1) v6
def hN:=L v5 (a z1 (s v5 v7))
def hO:=L (s v5 v7) (m 2 z0)
def hP:=L iw z0
def hQ:=L (s v6 v8) v6
def hR:=E v7 ib
def hS:=E ii (m 16 (k 64))
def hT:=L (m 2 it) (s v6 v8)
def hU:=L v3 (k 128)
def hV:=L (s v13 v15) v13
def hW:=L (m 2 it) (s v13 v15)
def hX:=L (a (k 128) z1) v3
def hY:=E v6 ib
def fR:=L im ie
def fS:=L (m 2 (a (k 64) z1)) ig
def U:Int:=5695336
def W:Int:=1408496
def b0:Int:=785444
def b2:Int:=498910
def b5:Int:=1690248
def bb:Int:=386372
def bc:Int:=702548
def bd:Int:=463460
def bf:Int:=2049210
def bp:Int:=500260
def bq:Int:=997820
def bs:Int:=1000520
def bx:Int:=6372676
def bD:Int:=250130
def bE:Int:=750390
def bH:Int:=11001704
def bL:Int:=1405096
def bM:Int:=25254721
def bN:Int:=3185846
def bO:Int:=772744
def bQ:Int:=4098420
def bR:Int:=4629028
def bS:Int:=4778769
def bT:Int:=5753012
def bX:Int:=1053822
def bY:Int:=11506024
def bZ:Int:=22003408
def ca:Int:=2356332
def cb:Int:=392722
def cc:Int:=4225488
def cd:Int:=579558
def ce:Int:=66558660
def cf:Int:=704248
def cp:=-4364729
def cq:=-8764233
def cr:Int:=17086008
def cs:Int:=2501300
def cw:Int:=19118028
def cx:Int:=2847668
def cy:Int:=2993460
def cz:Int:=6371692
def cA:Int:=926920
def cK:Int:=1159116
def cL:Int:=12427237
def cM:Int:=1592923
def cN:Int:=2107644
def cO:Int:=3073815
def cP:Int:=3186338
def cQ:Int:=4989100
def cR:Int:=7995685
def cY:=-50509442
def cZ:Int:=110017040
def d0:Int:=15929230
def d1:Int:=17259036
def d2:Int:=17936255
def d3:Int:=1931860
def d4:Int:=2567166
def d5:Int:=29854404
def d6:Int:=3512740
def d7:Int:=37069869
def d8:Int:=43488764
def d9:Int:=6147630
def da:Int:=7300495
def db:Int:=9258056
def dl:Int:=1024605
def dm:Int:=10268664
def dn:Int:=15032588
def dp:Int:=1593169
def dq:Int:=15989420
def dr:Int:=23012048
def ds:Int:=24713246
def dt:Int:=57530120
def du:Int:=66378056
def dv:Int:=6866029
def dw:Int:=74906397
def dx:Int:=75764163
def dK:Int:=1202699
def dL:Int:=13887084
def dM:Int:=1390380
def dN:Int:=14967300
def dO:Int:=2047008
def dP:Int:=28476680
def dQ:Int:=32842760
def dR:Int:=40772492
def dS:Int:=47795070
def dT:Int:=5070744
def dU:Int:=5095981
def dV:Int:=5134332
def dW:Int:=5794042
def dX:Int:=6503424
def dY:Int:=9557538
def dZ:Int:=9559014
def ez:=-98852984
def eA:Int:=148107564
@[reducible] def c0:List FQ.C:=[p [bK,f1] [1,1],p [f1,bK] [1,1]]
@[reducible] def c1:List FQ.C:=[p [bK,gD,gE] [2,1,1],p [gO,gP,gQ] [2,1,1],p [hc,f1,fP] [1,1,1],p [hn,ho,fP] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [fF,fG,gU,gV,gW,gX] [8,-4,1,4,4,8],p [e6,fF,hq,hr,hs,ht] [2,2,-1,1,1,4],p [fG,hu,hv,hw,eY,hx] [4,8,1,4,4,8]]
@[reducible] def c3:List FQ.C:=[p [f,bv,bJ,dC,eE,cU,fk] [3,2,3,4,1,1,6],p [cH,f,bv,dC,cU,dF,eK] [5,3,3,4,1,6,3],p [gR,gS,e8,eI,gT,fE,bK] [4,16,5,20,4,8,20],p [cH,d,eT,h8,em,eU] [2,1,1,1,-3,1],p [cH,f,bv,bJ,dC,cU,hi] [5,3,3,3,4,1,6],p [cH,f,bv,dC,cU,eK,dF] [5,3,3,4,1,3,6],p [cH,f,bv,bJ,cU,fQ,hB] [5,3,3,3,1,-4,6],p [cH,f,bv,cU,fQ,eK,fR] [5,3,3,1,-4,3,6]]
@[reducible] def c4:List FQ.C:=[p [l,f,fe,gg,gh,eD,fg,z] [28,4,4,12,-1,4,12,12],p [e7,de,dE,e8,dF,fs,bK,eI] [4,12,8,3,4,4,12,12],p [f,gI,dC,eE,cU,gJ,gK,gL] [3,3,4,3,1,2,3,8],p [f,cV,eO,dE,cE,eM,eP,fy] [20,20,4,16,5,20,4,12],p [f,bv,cV,eO,dE,cE,eP,eH] [20,12,8,4,16,5,4,20],p [f,bv,b3,fH,e7,de,gY,fk] [3,3,5,6,1,-1,1,9],p [cH,bv,fH,de,eT,dF,em,eU] [3,1,2,-1,1,3,-5,-1],p [f,bv,cV,eO,dE,cE,eL,eH] [20,8,12,4,16,5,4,20],p [e6,e7,de,dE,e8,bK,eI] [4,4,12,8,3,12,12],p [cH,bv,de,eT,hY,em,eU,fR] [3,1,-1,1,-2,-5,-1,3]]
@[reducible] def c5:List FQ.C:=[p [bJ,bv,hZ,i0,i1,i2,em,i3,i4] [10,135,-20,1,1,5,-135,65,80],p [l,bl,A,f,dy,e2,fb,dz,gc] [14,6,1,2,2,2,5,-1,1],p [l,bl,A,f,dy,e2,fb,dz,gd] [14,6,1,2,2,2,5,-1,1],p [l,bl,A,f,dy,e2,dz,gj,gk] [56,24,4,8,8,8,-4,-1,20],p [l,bl,A,f,dy,e2,dz,gp,gq] [14,6,6,2,2,12,-6,1,10],p [f,bv,cV,eF,eG,dD,cE,eH] [12,8,4,4,12,8,3,12],p [ft,fu,fv,dD,gF,dF,fw,fx,bK] [3,3,1,10,1,5,28,3,98],p [fJ,eF,eG,dD,cE,h1,bA,eM] [14,4,12,8,3,6,6,12],p [e6,ft,fu,fv,dD,e8,fw,fx,bK] [20,4,4,8,40,7,4,4,164],p [f,hN,eE,e7,de,hO,hP] [3,1,3,1,2,1,2]]
@[reducible] def c6:List FQ.C:=[p [f,gG,cV,eF,eG,dD,cE,eL,eM,gH] [3,1,3,1,4,4,1,2,4,1],p [f,bv,fB,cV,eQ,fC,eR,cE,eP,fD] [210,183,5,27,5,11,54,10,1,5],p [fJ,eQ,eR,h2,h3,h4,bA,h5,h6,h7] [336,76,152,23,8,8,168,412,16,164],p [f,bv,fB,cV,eQ,fC,eR,cE,eL,fD] [210,182,5,28,5,11,54,10,1,5],p [l,f,dy,hQ,dz,hR,hS,hT,hU,bK] [32,8,8,4,-4,-8,-1,4,20,24]]
@[reducible] def c7:List FQ.C:=[p [e6,gv,gw,gx,gy,gz,gA,fs,gB,bK,gC] [30,55,180,140,30,3,70,40,54,165,3],p [l,f,fe,hF,hG,hH,hI,hJ,hK,hL,hM] [5,2,2,13,13,26,1,9,13,3,19]]
@[reducible] def c8:List FQ.C:=[p [f,bv,bJ,fl,fm,fo,fp,fq,fr,gr,gs,gu] [165,125,30,40,55,180,140,30,3,30,54,3],p [f,fl,fm,fo,fp,fq,fr,hj,fy,hk,hl,hm] [315,315,105,480,540,80,8,144,208,170,8,125]]
@[reducible] def c9:List FQ.C:=[p [bg,b,d,e,h,j,b3,bu,b8,N,eB,f5,bF,ff] [1,1423834,4042721,422562,249455,dp,85967,5413685,86567,8210690,600,-3774533,196361,352124],p [bg,b,c,i,d,e,h,o,cX,bi,g0,eB,g1,g2] [4,U,b0,35635120,35033264,b5,bq,bx,db,19208648,23584704,bZ,5710921,W],p [bh,b,d,e,t,h,j,b3,bu,b8,N,f5,bF,ff] [2,bf,8582347,462860,600,bp,bN,649495,10857729,648895,15989570,-7452516,bb,bc],p [bh,b,c,i,d,e,h,o,cX,bi,g0,eB,g1,g2] [4,bQ,bO,31861880,38997412,cA,bs,cz,dm,23130508,21714076,dr,5806551,bL]]
@[reducible] def c10:List FQ.C:=[p [bg,b,c,A,l,e,h,bm,o,bi,N,df,V,b9,fz] [4,U,b0,534262984,654586792,b5,bq,db,bx,435245248,142859800,bH,-25778541,W,bH],p [bg,b,c,A,l,bJ,I,e,M,bi,b8,N,V,b9,be] [36,51258024,7068996,267380960,781223906,28044098,21725732,15212232,dW,99871870,83083646,556293624,-77427661,12676464,cP],p [bg,b,c,A,l,bl,I,e,D,b8,N,V,b9,di,be] [108,153774072,21206988,459190640,2502200446,438672618,5384552,45636696,129321148,55269216,1807937880,-255459151,38029392,dW,dZ],p [bg,b,c,d,e,ba,j,b3,b7,bi,b8,V,b9,di,eh] [12,cr,ca,99251492,dT,143430180,cw,9657364,3516340,123466580,36075624,-60902969,cc,bq,158397480],p [bg,b,c,A,d,l,bJ,e,ba,o,N,V,b9,J,ei] [4,U,b0,10428142,1906504,49198464,dO,b5,cQ,bH,62777360,cq,W,bR,b2],p [bg,b,c,i,d,e,ba,j,b3,bu,b8,N,V,b9,ej] [4,U,b0,7481250,205764,b5,dN,bx,10324468,11678940,10324468,22864560,cq,W,b2],p [bg,b,c,l,I,e,dj,o,bu,N,V,b9,J,ek,el] [4,U,b0,29251664,4800,b5,2632654,10050852,1901704,47814860,cq,W,3678176,7481250,b2],p [bg,b,c,e,ba,o,bi,V,b9,J,cn,fT,r,fU,fV] [116,165164744,22777876,49017192,2103155676,319049416,1426983492,-436450417,40846384,134241812,32697156,36457532,497980132,1009389320,512616804],p [bg,b,c,i,d,e,ba,o,N,V,b9,J,cn,r,fW] [4,U,b0,49441058,883000,b5,45925404,bH,2908160,cq,W,bR,b2,60561736,6012604],p [bg,b,c,e,ba,j,dj,b3,bu,V,b9,di,cn,r,fX] [236,336024824,46341196,99724632,334399300,375987884,976131936,851686704,2149887776,-442258047,83101264,14966340,6986180,3916305304,2416532440],p [bg,b,c,d,l,e,ba,j,b3,b8,N,V,b9,cn,fY] [4,U,b0,37826040,43309160,b5,2560,bx,22002128,22002768,32840840,-3775453,W,32,997756],p [bg,b,c,i,d,e,ba,j,b3,bi,b8,N,V,b9,en] [4,U,b0,10882730,18461424,b5,34923700,bx,dO,16554920,12025208,12886360,cq,W,b2],p [bg,b,c,d,e,ba,o,b7,eo,bi,b8,bw,q,J,eh] [12,cr,ca,57343052,dT,158397480,18620088,28461840,bq,158390280,6141024,-60902969,cc,23449740,158397480],p [bg,b,c,A,d,l,bJ,e,ba,o,N,bw,q,J,ei] [4,U,b0,10428142,1906504,49198464,dO,b5,cQ,bH,62777360,cq,W,bR,b2],p [bg,b,c,i,d,l,e,ba,j,b3,b8,N,bw,q,ej] [4,U,b0,7481250,11884704,23357880,b5,dN,bx,bZ,bZ,22864560,cq,W,b2],p [bg,b,c,l,I,e,dj,o,bu,N,bw,q,J,ek,el] [4,U,b0,29251664,4800,b5,2632654,10050852,1901704,47814860,cq,W,3678176,7481250,b2],p [bg,b,c,i,d,e,ba,j,b3,bi,b8,N,bw,q,cn] [4,U,b0,904530,43406924,b5,39912800,bx,dO,36511320,12025208,2908160,cq,W,b2],p [bg,b,c,i,d,e,ba,j,b3,bi,b8,N,bw,q,en] [4,U,b0,10882730,18461424,b5,34923700,bx,dO,16554920,12025208,12886360,cq,W,b2],p [bg,b,c,A,l,bl,bJ,e,M,D,b8,N,bw,q,be] [36,51258024,7068996,134920492,737772442,99871870,60632696,15212232,dW,21725732,50495048,556293624,-77427661,12676464,cP],p [bg,b,c,A,l,e,M,bm,eo,bi,b8,N,df,fZ,bo] [24,34172016,4712664,178363067,446686238,10141488,1207413,83107512,dp,167481950,34015482,304720830,1207413,40997314,8450976],p [bC,c,d,bl,e,t,h,j,b3,cX,co,bW,B,ep,er] [1,196361,19710392,12748134,212493,210069,249455,dp,2079631,7580483,1423834,9087529,3006104,352124,5710921],p [bC,d,bl,f,t,h,o,b7,co,bW,B,V,bo,bF,er] [12,59690792,3915712,27772016,dQ,cy,cw,27774168,cr,169694212,36073248,dU,cc,ca,98852984],p [bC,c,d,bl,f,t,h,o,b7,co,B,et,V,bo,eu] [12,ca,158543776,3915712,27772016,dQ,cy,cw,27774168,cr,36073248,98852984,dU,cc,70841228],p [bC,c,d,f,h,o,b7,co,bW,B,i5,et,dk,g4,g5] [2,cb,31897756,3260221,b2,cP,bR,cx,8417356,12138620,4105345,13085982,2021067,1947638,cf],p [bC,b,A,d,ga,e,h,j,cX,gb,br,eC,bz,dc,cg] [18,25629012,54109872,145379127,4657755,7606116,4490190,28677042,49321374,24846981,23508172,102334282,67646646,3534498,6338232],p [bC,b,c,l,f,t,h,j,bz,cB,cC,eD,z,fg,e3] [4,U,b0,30103320,22430096,24120344,bq,bx,dn,-1594529,W,46123752,bZ,39518272,12024416],p [bC,b,c,A,d,e,h,j,bz,cB,cC,eD,r,z,gi] [4,U,b0,12024416,70670784,b5,bq,bx,dn,4435557,W,bZ,du,bZ,dQ],p [bC,b,l,f,t,h,j,B,bz,cS,bk,b6,fh,z,gn] [2,cx,116810954,25752090,26597214,b2,cP,43611126,7516294,-4431525,cb,cf,37598918,bH,63370262],p [bC,b,d,f,t,h,j,B,bz,cS,bk,b6,fh,z,go] [20,dP,467243816,23898992,32350232,cQ,31863380,202489352,75162940,14090227,3927220,7042480,142367272,cZ,67163104],p [bC,b,c,B,bz,b1,q,r,ci,z,bU,bt,e9,bA,cj] [4,U,b0,12024416,dn,4435557,W,54353640,bZ,db,bx,dQ,bq,b5,84385448],p [bC,b,c,e,bz,b1,q,r,cF,ci,z,bU,bt,e9,cG] [4,U,b0,72361032,dn,4435557,W,du,12024416,34027824,db,bx,dQ,bq,70670784],p [bh,b,c,A,l,e,h,bm,o,bi,df,ec,V,b9,fz] [2,bf,bb,206196858,194660710,bd,bp,dV,bN,227940040,bT,73521490,-13369453,bc,bT]]
@[reducible] def c11:List FQ.C:=[p [bh,b,c,l,bJ,e,M,bi,b8,N,df,ec,V,b9,be] [18,18442890,3477348,127944431,37993659,4171140,2909417,45725027,43812493,147054194,10874032,105608456,-38518925,6322932,cM],p [bh,b,c,l,e,b3,bi,b8,N,df,ec,V,b9,di,be] [54,55328670,10432044,302369617,12513420,88309938,207001089,175592448,321362771,67535100,436625179,-127194443,18968796,2909417,bS],p [bh,b,c,d,e,ba,j,b3,b7,bi,b8,V,b9,di,eh] [12,12295260,2318232,99519116,2780760,140971620,19115076,9685816,680872,120954020,39020544,-60180629,4215288,bs,155979420],p [bh,b,c,A,d,l,bJ,e,ba,o,N,V,b9,J,ei] [2,bf,bb,4753626,1430116,23716410,1500824,bd,cs,bT,30999170,cp,bc,d4,bD],p [bh,b,c,i,d,e,ba,j,b3,bu,b8,N,V,b9,ej] [2,bf,bb,3750750,577587,bd,7503900,bN,5650895,5855129,5650895,10988770,cp,bc,bD],p [bh,b,c,l,I,e,o,bu,b8,N,V,b9,J,ek,el] [2,bf,bb,16356326,2400,bd,3718996,1427716,1320158,23497670,cp,bc,533150,3750750,bD],p [bh,b,c,e,ba,o,bi,V,b9,J,cn,fT,r,fU,fV] [58,59427090,11204788,13440340,1054423453,166837348,715425721,-217967251,20373892,74447814,16392781,18278022,249674849,519817130,256999027],p [bh,b,c,e,ba,j,dj,b3,bu,V,b9,di,cn,r,fX] [118,120903390,22795948,27344140,167651900,187964914,489402372,398987858,1077843274,-220001911,41450332,7503420,3502540,1963480470,1183543630],p [bh,b,c,d,l,e,ba,j,b3,b8,N,V,b9,cn,fY] [2,bf,bb,19438484,21712898,bd,1280,bN,11505384,11505704,15990410,-1863589,bc,16,500228],p [bh,b,c,d,e,ba,j,o,bu,bi,b8,N,V,b9,en] [2,bf,bb,12458162,bd,17509100,2572306,613540,2727904,13755950,3775520,5986170,cp,bc,bD],p [bh,b,c,d,e,ba,o,b7,eo,bi,b8,bw,q,J,eh] [12,12295260,2318232,57497276,2780760,155979420,18669312,25693872,bs,155972220,9004944,-60180629,4215288,23566716,155979420],p [bh,b,c,A,d,l,bJ,e,ba,o,N,bw,q,J,ei] [2,bf,bb,4753626,1430116,23716410,1500824,bd,cs,bT,30999170,cp,bc,d4,bD],p [bh,b,c,i,d,l,e,ba,j,b3,b8,N,bw,q,ej] [2,bf,bb,3750750,6432716,11710258,bd,7503900,bN,bY,bY,10988770,cp,bc,bD],p [bh,b,c,l,I,e,dj,o,bu,N,bw,q,J,ek,el] [2,bf,bb,13716010,2400,bd,1320158,5039154,1427716,23497670,cp,bc,1853308,3750750,bD],p [bh,b,c,d,e,ba,j,b3,bu,bi,b8,N,bw,q,cn] [2,bf,bb,22463362,bd,20010400,bN,1274220,226604,18758550,6276820,983570,cp,bc,bD],p [bh,b,c,d,e,ba,j,o,bu,bi,b8,N,bw,q,en] [2,bf,bb,12458162,bd,17509100,2572306,613540,2727904,13755950,3775520,5986170,cp,bc,bD],p [bh,b,c,A,l,bl,bJ,I,e,M,b8,N,bw,q,be] [18,18442890,3477348,81631493,382657471,45725027,16245595,10874032,4171140,2909417,43812493,274410714,-38518925,6322932,cM],p [bh,b,c,l,e,M,bm,eo,bi,b8,N,df,ec,fZ,bo] [24,24590520,4636464,96256168,5561520,1224351,77090952,cM,161851826,40048206,126829945,1224351,172885385,40739080,8430576],p [bn,c,i,d,e,t,h,j,b3,b7,cX,co,bW,ep,er] [1,193186,13748047,3966726,178191,53539,bD,cM,18507565,16425509,7835068,dl,8896728,351274,5806551],p [bn,i,d,f,t,h,j,b3,b7,co,bW,V,bo,bF,er] [3,41244141,4599683,da,cR,bE,bS,677219,d2,cO,42360320,dK,bX,cd,bM],p [bn,c,i,d,f,t,h,o,b7,co,B,et,V,bo,eu] [3,cd,51478898,40089161,da,cR,bE,bS,7701498,cO,10234757,bM,dK,bX,17105599],p [bn,c,i,d,f,t,h,j,b3,b7,co,et,dk,g4,g5] [3,cd,24138542,d5,da,cR,bE,bS,677219,d2,cO,8149122,17105599,1958767,bX],p [bn,b,l,f,t,h,j,b3,bu,ed,bz,dc,cg,eY,bK] [1,dl,15340475,7763305,7995035,bD,cM,7995035,13748047,-3726208,3740979,193186,351274,dq,19785999],p [bn,b,i,f,t,h,j,dj,ed,bz,dc,cg,r,z,cj] [3,cO,dq,da,cR,bE,bS,bM,4810796,11222937,cd,bX,d2,d1,d5],p [bn,b,i,e,h,cX,ed,bz,dc,cg,r,eY,fO,cD,hb] [1,dl,13748047,231730,bD,11962411,4268827,3740979,193186,351274,16639665,3966726,6209399,cM,bT],p [bn,b,i,d,e,h,j,bu,ed,bz,dc,cg,r,fE] [1,dl,7995035,11962411,231730,bD,cM,bT,4268827,3740979,193186,351274,16639665,cR],p [bn,b,i,d,f,t,h,j,br,bz,dc,cg,dd,z,hd] [3,cO,dq,d5,4895097,5590287,bE,bS,2405398,11222937,cd,bX,d2,d1,bM],p [bn,b,c,i,d,f,t,h,j,b3,b7,bz,cB,cC,hf] [3,cO,cd,dq,d5,da,cR,bE,bS,677219,d2,11222937,dK,bX,bM],p [bn,b,c,i,bz,b1,q,r,bU,cW,z,bt,e9,bA,cj] [4,bQ,bO,31980140,14963916,4268827,bL,ce,cz,dr,dm,31982740,bs,cA,71788612],p [bn,b,c,i,e,bz,b1,q,r,bU,cW,z,bt,e9,cG] [4,bQ,bO,31980140,71788612,14963916,4268827,bL,ce,cz,dr,dm,31982740,bs,70861692],p [bn,d,l,e,h,j,bB,eZ,f0,b6,cv,bk,z,eg,hC] [2,19439476,30686150,bd,bp,bN,15991370,6115818,683070,bc,-1863429,bb,bY,27496094,31981440],p [bn,i,f,t,h,j,eZ,f0,b6,cv,bk,z,eg,r,cj] [3,dq,da,cR,bE,bS,9173727,dl,bX,dK,cd,d1,bM,d2,d5]]
@[reducible] def c12:List FQ.C:=[p [bn,i,d,f,t,h,b7,eZ,f0,b6,cv,bk,fO,cD,fS] [3,dq,d5,da,cR,bE,d2,9173727,dl,bX,dK,cd,677219,bS,bM]]
@[reducible] def c13:List FQ.C:=[p [y,c,A,d,l,I,f,t,h,j,D,bP,b4,g3,ep,es] [60,11781660,180366240,296215128,166613336,186541912,237713064,263066784,dN,95590140,cZ,85430040,453059124,11524077,21127440,296558952],p [y,A,d,l,I,f,t,h,j,D,bP,b4,V,bo,bF,es] [60,180366240,296215128,166613336,186541912,237713064,263066784,dN,95590140,cZ,85430040,453059124,dw,21127440,11781660,296558952],p [y,c,d,bl,e,M,o,b7,D,bP,B,ev,dk,ew,g6,b9] [4,b0,98854004,37418528,b5,bq,bx,6264596,bq,U,21697112,9337252,8674876,44816600,5770773,W],p [y,c,d,bl,e,M,o,b7,D,bP,B,ev,dk,ew,bj,bo] [4,b0,98854004,37418528,b5,bq,bx,6264596,bq,U,21697112,9337252,8674876,44816600,5770773,W],p [bC,b,d,bl,f,t,h,o,b7,bW,B,br,bk,g8,ey,cJ] [6,8543004,29845396,1957856,8790027,11325399,1496730,dZ,dL,76304102,18036624,dU,1178166,ds,2112744,ds],p [bC,b,d,bl,f,t,h,o,b7,bW,B,br,f2,bF,e0,cJ] [6,8543004,29845396,1957856,8790027,11325399,1496730,dZ,dL,76304102,18036624,dU,ds,1178166,2112744,ds],p [bC,b,d,bl,f,t,h,o,b7,bW,B,br,f4,e1,cg,cJ] [6,8543004,29845396,1957856,8790027,11325399,1496730,dZ,dL,76304102,18036624,dU,ds,1178166,2112744,ds],p [bC,A,d,f,t,h,j,o,cX,co,br,eC,f9,eu,fa,cJ] [6,18036624,44244612,63570,2598942,1496730,1782915,7776099,17452914,8543004,8004800,28576058,1178166,16059714,2112744,7516398],p [y,b,c,l,I,f,t,h,j,D,b4,B,fc,g,bw,fd] [12,cr,ca,196484280,53194428,79314704,84385448,cy,cw,bZ,105297908,36073248,79430228,-75197836,30867325,cc],p [y,b,c,l,I,f,t,h,j,D,b4,B,g,cB,cC,gf] [12,cr,ca,196484280,132624656,79314704,84385448,cy,cw,bZ,264158364,36073248,-154628064,30867325,cc,158860456],p [y,b,c,A,d,l,f,t,h,bm,b4,g,cB,cC,cD,dA] [20,dP,3927220,60122080,98738376,18865432,79237688,87688928,cQ,cZ,122543028,ez,24968799,7042480,31863380,98852984],p [y,b,c,d,f,t,h,j,b4,B,g,cB,cC,dd,dB,z] [20,dP,3927220,158860456,79237688,87688928,cQ,31863380,122543028,60122080,ez,24968799,7042480,-78987512,ez,cZ],p [y,b,l,I,f,h,j,D,b4,ch,g,cS,bk,b6,gl,gm] [12,cr,39952336,29038328,103470804,cy,cw,bZ,165527256,54270774,-105312510,26067105,ca,cc,90344022,41028468],p [y,b,A,d,l,f,t,h,bm,b4,g,cS,bk,b6,cD,dA] [20,dP,60122080,98738376,18865432,79237688,87688928,cQ,cZ,122543028,ez,24968799,3927220,7042480,31863380,98852984],p [y,b,d,l,f,h,o,D,b4,ch,g,e4,bF,e5,fi,cT] [12,cr,1510424,25696560,102715592,cy,cw,db,81204684,53893168,-63151224,15621185,ca,cc,89966416,83567360],p [y,b,A,d,f,t,h,o,D,B,g,x,e4,bF,e5,fj] [36,51258024,220005424,466373272,92574104,107786336,8980380,57354084,27774168,138482992,-27774168,79744956,19916971,7068996,12676464,250268672],p [y,b,c,d,I,x,b1,q,be,r,cF,ci,z,eJ,bA,bI] [4,U,b0,72361032,cQ,dn,9424657,W,bq,du,17013516,19060524,12025208,11588084,b5,92711960],p [y,b,c,B,g,x,b1,q,be,r,ci,z,eJ,bt,bA,cj] [2,cx,cb,8506758,2494550,12505394,4088691,cf,b2,24682270,6012604,6012604,dW,43861430,845124,44687274],p [y,b,c,e,g,x,b1,q,be,r,cF,ci,z,eJ,bt,cG] [2,cx,cb,36180516,2494550,12505394,4088691,cf,b2,33189028,8506758,14519362,6012604,dW,43861430,35335392],p [y,b,c,M,B,g,x,b1,q,r,ci,z,bU,bt,bA,cj] [2,cx,cb,b2,6511118,b2,8514114,2591961,cf,26677910,10003884,bR,cP,21909390,845124,27225424],p [y,b,c,e,M,g,x,b1,q,r,cF,ci,z,bU,bt,cG] [2,cx,cb,20714306,b2,b2,8514114,2591961,cf,33189028,6511118,16515002,bR,cP,21909390,19869182],p [y,b,c,d,I,M,x,b1,q,r,cF,ci,z,bU,bA,bI] [4,U,b0,41428612,bq,bq,dn,5433377,W,du,13022236,31034364,db,bx,b5,44816600],p [y,b,c,e,M,B,g,ct,x,bj,q,be,r,z,eN,cT] [216,307548144,42413976,91273392,34764252,3125141776,130354392,1172734460,5763406376,1128632203,76058784,cw,459273248,997003752,2656264948,2100209708],p [y,b,c,e,M,B,g,x,b1,q,be,r,bV,z,gM,bI] [2304,3280513536,452415744,973582848,1852711564,16727686900,2872339724,14403450136,4709135625,811293696,203925632,21506073356,6929283560,10634706688,1481892876,50513166724],p [y,b,c,l,e,B,g,ct,x,bj,q,be,z,gN,eN,cT] [108,153774072,21206988,100623770,45636696,1892831282,dS,760188490,3542223976,794629271,38029392,dZ,498501876,17382126,2388442160,1258690366],p [y,b,c,A,d,e,M,g,x,b1,q,be,r,bV,z,bI] [18,25629012,3534498,142262342,228210877,7606116,2897021,10862866,89372378,28107156,6338232,dp,298701252,77289604,83083646,267283946],p [y,b,c,bl,e,bm,g,ct,x,bj,q,be,r,cT,e3,fA] [4,U,b0,17052076,b5,35201376,cQ,17544572,95189076,13753333,W,bq,49325980,29569780,52102660,11588084],p [y,b,c,M,bm,g,x,b1,q,r,cT,e3,dG,bt,bA,cj] [2,cx,cb,b2,bH,b2,8514114,2591961,cf,33189028,10003884,6511118,cP,21909390,845124,20714306],p [y,b,c,e,M,bm,g,x,b1,q,r,cT,e3,dG,bt,cG] [2,cx,cb,20714306,b2,bH,b2,8514114,2591961,cf,33189028,10003884,6511118,cP,21909390,19869182],p [y,b,c,d,e,M,bm,g,x,b1,q,be,r,bI,cT,fi] [18,25629012,3534498,228210877,7606116,2897021,83083646,10862866,89372378,28107156,6338232,dp,298701252,267283946,142262342,64972738],p [y,b,c,A,d,e,M,bm,g,x,b1,q,be,r,bI,fj] [18,25629012,3534498,142262342,228210877,7606116,2897021,83083646,10862866,89372378,28107156,6338232,dp,298701252,267283946,77289604],p [y,b,c,e,o,g,x,bj,q,J,dH,ck,cF,ci,r,eN] [4,U,b0,b5,bH,29847382,74727352,9240859,W,bR,24858282,b2,61740980,98624470,41519774,1906504]]
@[reducible] def c14:List FQ.C:=[p [y,b,c,i,I,e,o,x,b1,q,J,ck,cF,r,fI,bI] [28,39867352,5498108,232943792,117784640,11831736,77011928,105228116,31048899,9859472,32403196,11778464,317114704,464646392,16572188,701037880],p [y,b,c,I,e,o,g,x,bj,q,J,dH,cF,ci,r,eS] [4,U,b0,37828024,b5,bH,-2492632,10047324,3775133,W,bR,35335392,82695200,64377952,31042664,bq],p [y,b,c,e,o,B,g,x,bj,q,J,ea,ck,bV,r,gZ] [124,176555416,24348764,52397688,341052824,7876464,1817795380,4101600988,640522163,43663376,143499868,1294302340,52349304,929421908,2049843272,73766188],p [y,b,c,A,d,e,o,g,x,bj,q,J,ea,bV,r,h0] [4,U,b0,34027824,70670784,b5,bH,16421380,47875348,3775133,W,bR,16421380,38424788,du,bq],p [y,b,c,d,e,j,B,g,x,bj,q,ck,bV,dd,dB,z] [4,U,b0,169386308,b5,bx,119669744,52799160,120630908,8764233,W,b2,107645328,-53291688,47810060,bZ],p [y,b,c,i,d,e,o,g,x,b1,q,J,eb,r,bI,eX] [2,cx,cb,3965992,34836482,845124,5500852,-3006302,1503690,4216629,cf,2314514,249455,38178128,34394982,511752],p [y,b,c,d,I,e,o,b4,g,b1,q,J,fK,r,bI,eS] [4,U,b0,82695200,7995600,b5,bH,12983028,-14007808,9440561,W,bR,6012208,72390264,52862776,bq],p [y,b,c,A,d,e,o,B,bG,g,x,bj,q,J,dg,dh] [12,cr,ca,104526380,12964032,dT,33005112,199134168,111773276,314211504,226427668,41259999,cc,dL,36075624,cy],p [y,b,c,d,e,M,b7,D,B,bG,g,bB,x,bo,cu,be] [972,1383966648,190862892,4818480282,410730264,156439134,493306968,1331069972,8259495980,4750968128,13508429176,1511498672,11665904724,342264528,2090546847,86031126],p [y,b,c,A,d,l,e,o,g,bB,x,bo,cu,J,ea,ck] [4,U,b0,96132,25763072,29435912,b5,bH,16917384,23953492,48867356,W,8764233,bR,11928284,b2],p [y,b,c,d,e,j,o,b7,B,g,bB,ct,x,bo,cu,eb] [4,U,b0,15881004,b5,561350,5811326,10380756,13974500,-4989100,13000250,10953242,48867356,W,8764233,b2],p [y,b,c,A,d,e,o,B,bG,g,x,bo,cu,J,dg,dh] [12,cr,ca,104526380,12964032,dT,33005112,199134168,111773276,314211504,226427668,cc,41259999,dL,36075624,cy],p [y,c,A,d,l,f,t,h,j,o,D,g,bB,dI,dJ,b6] [2,cb,6012208,16532184,18430188,2930009,3775133,b2,2525914,660424,3226952,-3226952,8322933,-1785278,-2847668,cf],p [y,c,A,d,l,I,f,t,h,j,D,g,cl,cm,b6,fL] [60,11781660,180366240,296215128,166613336,186541912,237713064,263066784,dN,95590140,cZ,-296558952,-424582444,dP,21127440,dw],p [y,A,d,e,h,j,o,D,bG,g,bB,cl,cm,b6,cv,bk] [84,393294928,729481776,35495208,20954220,150504,133675692,64906728,140782192,357439848,332258112,387700572,39867352,29578416,-79277793,16494324],p [y,c,A,d,e,M,o,D,B,bG,g,bB,cl,cm,b6,fM] [12,ca,48288432,2348040,dT,cy,cw,db,23847344,33069068,92942608,41507192,87316036,U,cc,17312319],p [y,c,A,d,l,f,t,h,j,o,D,bP,g,bB,fN,b6] [2,cb,6012208,16532184,18430188,2930009,3775133,b2,2525914,660424,3226952,1062390,-3226952,8322933,1785278,cf],p [bh,b,c,i,e,ba,h9,o,ha,N,V,b9,J,cn,r,fW] [2,bf,bb,25261974,bd,22582408,679704,bT,679704,983570,cp,bc,d4,bD,31312190,3251712],p [w,c,i,d,l,I,f,t,h,j,D,bP,b4,g3,ep,es] [30,5795580,412441410,147015714,80205338,93998206,123514392,130466292,7503900,47787690,dt,30738150,221565432,5667051,10538220,151528326],p [w,i,d,l,I,f,t,h,j,D,bP,b4,V,bo,bF,es] [30,412441410,147015714,80205338,93998206,123514392,130466292,7503900,47787690,dt,30738150,221565432,37281711,10538220,5795580,151528326],p [w,c,i,d,e,M,o,b7,D,bP,B,ev,dk,ew,g6,b9] [2,bb,52069116,49068304,bd,bp,bN,3633552,bp,bf,29145518,5432748,4072236,21994490,2863949,bc],p [w,c,i,d,e,M,o,b7,D,bP,B,ev,dk,ew,bj,bo] [2,bb,52069116,49068304,bd,bp,bN,3633552,bp,bf,29145518,5432748,4072236,21994490,2863949,bc],p [bn,b,i,d,f,t,h,j,b3,b7,bW,br,bk,g8,ey,cJ] [6,d9,82488282,9199366,9790194,11180574,1500780,dY,1354438,35872510,78573010,4810796,cK,bM,cN,bM],p [bn,b,i,d,f,t,h,j,b3,b7,bW,br,f2,bF,e0,cJ] [6,d9,82488282,9199366,9790194,11180574,1500780,dY,1354438,35872510,78573010,4810796,bM,cK,cN,bM],p [bn,b,i,d,f,t,h,j,b3,b7,bW,br,f4,e1,cg,cJ] [6,d9,82488282,9199366,9790194,11180574,1500780,dY,1354438,35872510,78573010,4810796,bM,cK,cN,bM],p [bn,i,d,f,t,h,j,o,bu,co,br,eC,f9,eu,fa,cJ] [12,129758382,54271242,19580388,22361148,3001560,2206095,16908981,35218182,12295260,9621592,35872510,2318232,27259896,4215288,14964096],p [w,b,c,i,l,f,t,h,o,D,b4,ch,fc,g,bw,fd] [14,14344470,2704604,132328944,33846702,120604970,3561762,3501820,22300922,11980108,91873938,60143714,7053016,-72123822,18808735,4917836],p [w,b,c,i,l,I,f,t,h,j,b4,g,cB,cC,z,he] [3,cO,cd,65746760,21869617,d5,17251963,17947153,bE,bS,48485871,-29854404,6178433,bX,d1,24502619],p [w,b,c,i,d,l,f,t,h,bm,b4,g,cB,cC,cD,dA] [10,10246050,d3,137480470,49005238,7558406,41171464,d8,cs,dt,63609094,cY,cL,d6,d0,50509442],p [w,b,i,l,I,f,h,j,b4,ch,g,cS,bk,b6,z,hg] [8,8196840,74090070,10459904,7823132,69934772,2001040,12743384,57507044,35894306,-43717438,10493437,1545488,2810192,46024096,5516474],p [w,b,i,d,f,h,j,D,b4,ch,g,cS,bk,b6,z,hh] [3,cO,28926466,4570759,23940160,bE,bS,648295,14709003,12317675,-12965970,3363694,cd,bX,15314151,3644771],p [w,b,i,d,l,f,t,h,bm,b4,g,cS,bk,b6,cD,dA] [10,10246050,137480470,49005238,7558406,41171464,d8,cs,dt,63609094,cY,cL,d3,d6,d0,50509442]]
@[reducible] def c15:List FQ.C:=[p [w,b,i,d,l,I,f,h,j,b4,ch,g,e4,bF,e5,z] [10,10246050,93991706,5516474,7558406,7020678,84660228,cs,d0,63609094,d8,cY,cL,d3,d6,dt],p [w,b,i,d,l,f,t,h,bm,b4,g,e4,bF,e5,cD,dA] [10,10246050,137480470,49005238,7558406,41171464,d8,cs,dt,63609094,cY,cL,d3,d6,d0,50509442],p [w,b,c,i,e,g,ct,x,b1,q,be,r,ee,z,hp,bt] [200,204921000,38637200,402765900,46346000,929609660,708616920,5441882800,24877445,70254800,185921932,3327933000,3028010176,5347403432,135895932,8281758660],p [w,b,c,i,bG,g,x,bj,q,be,r,ee,z,cW,bA,bK] [2,bf,bb,3989480,14501890,46006970,41488338,dv,bc,bp,33279330,5818834,18141092,dX,bd,7611364],p [w,b,c,i,g,x,b1,q,be,r,ee,z,cW,bt,bA,cj] [4,bQ,bO,36982740,5002600,24969116,8020777,bL,bs,ce,11637668,36282184,13006848,87011340,cA,71788612],p [w,b,c,i,e,g,x,b1,q,be,r,ee,z,cW,bt,cG] [4,bQ,bO,36982740,71788612,5002600,24969116,8020777,bL,bs,ce,11637668,36282184,13006848,87011340,70861692],p [w,b,c,bl,e,bm,B,g,ct,x,bj,q,be,r,bV,fA] [2,bf,bb,462792,bd,18141092,7612032,cs,8701134,47289094,dv,bc,bp,25204506,15204558,5818834],p [w,b,c,M,bm,g,ct,x,bj,q,be,r,bV,dG,bA,bK] [14,14344470,2704604,2378760,69311568,7994060,39974850,228261226,29032123,4917836,1123060,232955310,104528898,2085842,3244220,22355668],p [w,b,c,i,M,bm,g,x,b1,q,r,bV,dG,bt,bA,cj] [4,bQ,bO,32980660,bs,dr,bs,16964956,5019217,bL,ce,21011008,cz,42988460,cA,dR],p [w,b,c,i,e,M,bm,g,x,b1,q,r,bV,dG,bt,cG] [4,bQ,bO,32980660,dR,bs,dr,bs,16964956,5019217,bL,ce,21011008,cz,42988460,39845572],p [w,b,c,i,M,g,x,b1,q,r,bU,cW,z,bt,bA,cj] [4,bQ,bO,32980660,bs,bs,16964956,5019217,bL,ce,cz,21011008,dm,42988460,cA,dR],p [w,b,c,i,e,M,g,x,b1,q,r,bU,cW,z,bt,cG] [4,bQ,bO,32980660,dR,bs,bs,16964956,5019217,bL,ce,cz,21011008,dm,42988460,39845572],p [w,b,c,i,d,I,M,b4,g,b1,q,r,bU,z,bA,bI] [4,bQ,bO,53991668,dR,10505504,bs,4046052,-9504984,7645593,bL,ce,cz,dm,cA,53493964],p [w,b,c,i,bl,e,M,bm,g,ct,x,bj,q,r,bU,bV] [2,bf,bb,3593792,1571444,bd,bp,dV,bp,4298846,25677862,2863949,bc,31707886,bN,14804350],p [w,b,c,i,e,o,g,x,bj,q,J,ea,dH,ck,r,eX] [6,d9,cK,23818009,dM,d1,24495746,71437366,13094187,cN,7701498,16105885,37388079,bE,62449911,36502118],p [w,b,c,i,e,o,g,x,bj,q,J,dH,ck,r,bI,fI] [82,84017610,15841252,901975942,19001860,235873492,404896426,1116553130,41883642,28804468,105253806,112681956,29221447,1251770574,1306925668,37932234],p [w,b,c,i,d,I,e,o,b4,g,b1,q,J,r,bI,eS] [4,bQ,bO,54992188,70861692,bY,cA,bY,8048132,-11506024,7145333,bL,dV,ce,d8,bs],p [w,b,c,i,d,e,j,g,bB,x,bj,q,ck,dd,dB,z] [6,d9,cK,82488282,21282194,dM,dY,24495746,53493964,71437366,13094187,cN,bE,-114137866,16991846,34518072],p [w,b,c,i,d,e,o,g,x,b1,q,J,eb,r,bI,eX] [4,bQ,bO,75002588,69861172,cA,bY,-6503424,1957068,8395983,bL,dV,bp,76563860,68501764,1500824],p [w,b,c,i,e,o,B,bG,g,x,bj,q,J,dg,ef,dh] [2,bf,bb,13167830,bd,bT,32715264,18837506,52510394,37152722,dv,bc,d4,dX,564066,bp],p [w,b,c,bl,e,o,B,bG,g,x,bj,q,J,dg,ef,dh] [2,bf,bb,13167830,bd,bT,19547434,18837506,52510394,37152722,dv,bc,d4,dX,564066,bp],p [w,b,c,i,e,M,b7,D,B,bG,g,bB,x,bo,cu,be] [162,165986010,31296132,1897784691,37540260,26184753,338065017,150186619,463845574,695378209,2033814296,435882130,1892154354,56906388,346670325,14336307],p [w,b,c,i,l,I,e,o,g,bB,x,bo,cu,J,dH,ck] [6,d9,cK,39923894,50291284,4290348,dM,d1,24495746,32211770,71437366,cN,13094187,7701498,21282194,bE],p [w,b,c,i,d,e,j,o,b7,g,bB,ct,x,bo,cu,eb] [6,d9,cK,80504236,4290348,dM,8716807,840731,32836610,-7503900,20502295,15999823,71437366,cN,13094187,bE],p [w,b,c,bl,e,o,B,bG,g,x,bo,cu,J,dg,ef,dh] [2,bf,bb,13167830,bd,bT,19547434,18837506,52510394,37152722,bc,dv,d4,dX,564066,bp],p [w,b,c,i,e,o,B,bG,g,x,bo,cu,J,dg,ef,dh] [2,bf,bb,13167830,bd,bT,32715264,18837506,52510394,37152722,bc,dv,d4,dX,564066,bp],p [w,c,i,d,l,f,t,h,o,D,ch,g,dI,dJ,b6,hy] [10,d3,95528248,7053016,16115626,83123686,1536542,cs,d0,8557220,41952222,cY,-73855144,-10246050,d6,cL],p [w,c,i,d,l,f,t,h,o,D,ch,g,dI,dJ,b6,hz] [10,d3,95528248,7053016,16115626,83123686,1536542,cs,d0,8557220,41952222,cY,-73855144,-10246050,d6,cL],p [w,c,i,I,e,h,M,o,D,bG,g,dI,dJ,b6,r,hA] [246,47523756,2312575868,456053472,57005580,20472588,41059392,391859058,210507612,1028384302,2459651214,1473993224,-252052830,86413404,3882849978,311320551],p [w,c,i,d,f,t,h,j,g,bB,dI,dJ,b6,dd,dB,z] [3,cd,41244141,24643361,4895097,5590287,bE,bS,-5211043,cL,-2272964,-3073815,bX,-22151101,-5211043,d1],p [w,c,i,d,l,f,t,h,o,D,ch,g,cl,cm,b6,fL] [10,d3,95528248,7053016,16115626,83123686,1536542,cs,d0,8557220,41952222,cY,-70439794,3415350,d6,cL],p [w,d,e,h,j,g,cl,cm,b6,cv,bk,z,eg,r,fK,hE] [2,35433446,bd,bp,bN,-1300,6113218,683070,bc,-1863429,bb,bY,27498694,33280630,1300,15993970]]
@[reducible] def c16:List FQ.C:=[p [w,d,e,j,M,B,g,cl,cm,b6,cv,bk,z,dd,dB,fS] [2,46420916,bd,bN,bp,26498130,21994490,50104798,683070,bc,-2863949,bb,bY,6781200,21494230,53493964],p [w,c,i,l,e,M,o,D,B,bG,g,bB,cl,cm,b6,fM] [6,cK,74713108,136398,dM,1500780,dY,dV,9848664,16123058,44735622,21247848,43326466,bf,cN,8591847],p [w,c,i,d,f,h,b3,o,D,bP,bG,ch,g,bB,fN,b6] [21,4056906,227805121,111599661,73397688,5252730,3440961,33451383,19117149,5605957,21771857,39132009,7066413,43446945,15910748,7376754]]
@[reducible] def c17:List FQ.C:=[p [y,b,A,d,l,I,f,t,h,j,D,b4,br,bk,g7,ey,cI] [30,42715020,90183120,eA,83306668,93270956,43950135,56626995,7483650,dS,55008520,183814542,dw,5890830,d7,10563720,d7],p [y,b,A,d,l,I,f,t,h,j,D,b4,br,g9,bF,e0,cI] [30,42715020,90183120,eA,83306668,93270956,43950135,56626995,7483650,dS,55008520,183814542,dw,d7,5890830,10563720,d7],p [y,b,A,d,l,I,f,t,h,j,D,b4,br,f3,e1,cg,cI] [30,42715020,90183120,eA,83306668,93270956,43950135,56626995,7483650,dS,55008520,183814542,dw,d7,5890830,10563720,d7],p [y,A,d,l,I,f,t,h,j,D,bP,br,bk,f6,f7,f8,cI] [30,90183120,eA,83306668,93270956,43950135,56626995,7483650,dS,55008520,42715020,dw,512121,5378709,226529562,10563720,d7],p [y,b,c,A,d,e,o,eV,g,x,bj,q,J,ck,bV,r,eW] [4,U,b0,119669744,49716564,b5,bH,47810060,52799160,120630908,8764233,W,bR,b2,107645328,du,47810060],p [w,b,i,d,l,I,f,t,h,j,D,b4,br,bk,g7,ey,cI] [60,61476300,824882820,294031428,160410676,187996412,97901940,111805740,15007800,95575380,115060240,381654564,149126844,11591160,dx,21076440,dx],p [w,b,i,d,l,I,f,t,h,j,D,b4,br,g9,bF,e0,cI] [60,61476300,824882820,294031428,160410676,187996412,97901940,111805740,15007800,95575380,115060240,381654564,149126844,dx,11591160,21076440,dx],p [w,b,i,d,l,I,f,t,h,j,D,b4,br,f3,e1,cg,cI] [60,61476300,824882820,294031428,160410676,187996412,97901940,111805740,15007800,95575380,115060240,381654564,149126844,dx,11591160,21076440,dx],p [w,i,d,l,I,f,t,h,j,D,bu,bP,br,f6,f7,f8,cI] [9,122788740,43727241,22992094,27947813,14685291,16770861,2251170,14336307,16944475,943683,9221445,22180290,1738674,65337210,3161466,11223072],p [w,d,f,t,h,eV,g,cl,cm,b6,cv,bk,z,eg,r,eW,cD] [1,13149352,1367537,1599267,bD,3197884,3197884,9453677,341535,351274,-132081,193186,bT,13748047,10242597,3197884,cM],p [w,i,d,e,h,j,eV,g,cl,cm,b6,cv,bk,z,r,eW,hD] [2,27496094,35430846,bd,bp,bN,15991370,15991370,38098558,683070,bc,-1863429,bb,bY,33279330,15991370,d8],p [w,i,d,e,h,j,hV,g,cl,cm,b6,cv,bk,z,r,hW,hX] [4,54992188,70861692,cA,bs,cz,bY,-11506024,-10780412,1366140,bL,7145333,bO,dr,ce,bY,d8]]
end _F634_1
private theorem _k17:FQ.allOk 1 _F634_1.c0=true:=by decide +kernel
private theorem _k18:FQ.allOk 2 _F634_1.c1=true:=by decide +kernel
private theorem _k19:FQ.allOk 5 _F634_1.c2=true:=by decide +kernel
private theorem _k20:FQ.allOk 6 _F634_1.c3=true:=by decide +kernel
private theorem _k21:FQ.allOk 7 _F634_1.c4=true:=by decide +kernel
private theorem _k22:FQ.allOk 8 _F634_1.c5=true:=by decide +kernel
private theorem _k23:FQ.allOk 9 _F634_1.c6=true:=by decide +kernel
private theorem _k24:FQ.allOk 10 _F634_1.c7=true:=by decide +kernel
private theorem _k25:FQ.allOk 11 _F634_1.c8=true:=by decide +kernel
private theorem _k26:FQ.allOk 13 _F634_1.c9=true:=by decide +kernel
private theorem _k27:FQ.allOk 14 _F634_1.c10=true:=by decide +kernel
private theorem _k28:FQ.allOk 14 _F634_1.c11=true:=by decide +kernel
private theorem _k29:FQ.allOk 14 _F634_1.c12=true:=by decide +kernel
private theorem _k30:FQ.allOk 15 _F634_1.c13=true:=by decide +kernel
private theorem _k31:FQ.allOk 15 _F634_1.c14=true:=by decide +kernel
private theorem _k32:FQ.allOk 15 _F634_1.c15=true:=by decide +kernel
private theorem _k33:FQ.allOk 15 _F634_1.c16=true:=by decide +kernel
private theorem _k34:FQ.allOk 16 _F634_1.c17=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG64_skip_1_63:MixRules62 .skip 64 ⟨17947153,17715423,-16639665,3726858,10021839,-13748097,-4268827,0,1024605,50,250130,1592923,-3740979,0,0,193186,351274⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pole.1;have w6:=h.pay.floor;have w7:=h.pay.pos;have w8:=h.q.he.1;have w9:=h.q.he.2;have m0:=h.q.hv.1;have m2:=h.q.hc;have m4:=h.q.hi;have m7:=h.q.hX;have m9:=h.limit;have x2:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j0,j2,y9,o8⟩|⟨j0,j2⟩|⟨j0,j2⟩|⟨j0,j2⟩|⟨j0,j2⟩
  ·exact FQ.g13 _k26 2 m2 m4 x2 h.so w7 w3 un ue ezr erz j0 y9 o8
  ·rcases h.noGPay with q0|⟨q0,q7⟩|q0
   ·exact FQ.g14 _k27 31 m2 m7 w8 m0 x2 w7 um ut ez az hz.hw j0 j2 q0
   ·exact FQ.g14 _k28 0 m2 m7 m0 h.q.hr x2 w6 ez ezr erz az hz.hw j0 j2 q7
   ·rcases h.zeros60 with ⟨q1,j5⟩|⟨q1,j5⟩|⟨q1,j5,j9,j6⟩|⟨q1,j5,j9,j6⟩|⟨q1,j5,j9,j6⟩|⟨q1,j5,j9,j6⟩|⟨q1,j5,j9,j6⟩
    ·exact FQ.g14 _k28 1 m2 m7 m0 x2 un ez ezr erz az hz.hw j0 j2 q0 j5
    ·exact FQ.g14 _k28 2 m2 m7 m4 x2 m9 w3 un uv ez ezr j0 j2 q0 j5
    ·exact FQ.g14 _k28 3 m2 m7 w8 m4 m0 h.q.hr x2 m9 ut erz j0 j2 q1 j6
    ·exact FQ.g14 _k28 4 m2 m7 w9 m4 x2 m9 w3 un ue ezr erz j0 j2 j6
    ·exact FQ.g14 _k28 5 m2 m7 m0 h.q.ha x2 ut ue ezr erz j0 j2 q1 j9 j6
    ·rcases step53 p (219) with q3|q3
     ·rcases h.vCases with q5|⟨q5,y5,o1,o4,o5,o9⟩
      ·rcases h.neg hz with q4|⟨q4,t1⟩
       ·rcases step53 a (3) with q6|q6
        ·exact FQ.g14 _k28 6 m2 m7 x2 m9 ut ez j0 j2 q1 j6 q3 q5 q4 q6
        ·exact FQ.g15 _k31 17 m2 m7 w9 x2 m9 h.oddLimit ut ay erz j0 j2 q1 j6 q5 q6
       ·exact FQ.g14 _k28 7 m2 m7 x2 m9 w3 re un ue j0 j2 q0 j6 q5 q4
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       exact _P fun z=>FQ.f8 _k22 0 w8 h.q.hv.2 j0 q0 j6 q3 q5 y5 vr
     ·exact FQ.g14 _k28 8 m2 m7 m4 m0 x2 m9 w3 un ezr erz j0 j2 j6 q3
    ·exact FQ.g14 _k28 9 m2 m7 m4 x2 m9 w3 ut ue ez ezr erz j0 j2 j6
  ·rcases h.fix with q0|⟨q0,q7,q9⟩
   ·rcases h.zeros60 with ⟨q1,j5⟩|⟨q1,j5⟩|⟨q1,j5,j9,j6⟩|⟨q1,j5,j9,j6⟩|⟨q1,j5,j9,j6⟩|⟨q1,j5,j9,j6⟩|⟨q1,j5,j9,j6⟩
    ·exact _P fun z=>FQ.f1 _k17 0 q0 q1
    ·exact FQ.g14 _k28 10 m2 m7 m4 x2 m9 ut uv rb ez ezr j0 j2 q0 j5
    ·exact FQ.g14 _k28 11 m2 m7 w8 m4 m0 h.q.hr x2 m9 ut erz j0 j2 q0 j6
    ·exact FQ.g14 _k28 12 m2 m7 w9 m4 m0 x2 m9 w3 un ezr erz j0 j2 j6
    ·exact FQ.g14 _k28 13 m2 m7 m0 h.q.ha x2 re ut ue erz j0 j2 q0 j9 j6
    ·exact FQ.g14 _k28 14 m2 m7 m4 x2 m9 w3 un ue ez ezr erz j0 j2 j6
    ·exact FQ.g14 _k28 15 m2 m7 m4 x2 m9 w3 ut ue ez ezr erz j0 j2 j6
   ·exact FQ.g14 _k28 16 m2 m7 w8 m0 h.q.hv.2 h.q.hr h.q.ha x2 w6 ezr erz j0 j2 q9
  ·exact FQ.g14 _k28 17 m2 m7 m0 x2 w6 um rb ez ezr erz az hz.hw j0 j2
  ·exact FQ.g13 _k26 3 m2 m7 w9 m4 x2 w7 ut uk ez kz kwz j0 j2
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pole.1;have w7:=h.pay.pos;have w9:=h.q.he.2;have m4:=h.q.hi;have m7:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j0,j2⟩|⟨j0,j2⟩|⟨j0,j2,y9⟩|⟨j0,j2,y9⟩|⟨j0,j2⟩
  ·rcases hf with q0|q0
   ·exact FQ.g14 _k28 18 m7 w9 m4 h.bi h.so w7 w3 un uv uk cm hg j2 q0
   ·exact FQ.g15 _k31 18 m7 w9 m4 h.q.hv.1 h.q.ha h.b0 h.so w7 w3 av cm hg j0 j2 q0
  ·rcases h.far1 hg more j0 with q0|q0
   ·rcases hf with q1|q1
    ·exact FQ.g14 _k28 19 w9 m4 h.b0 h.so w7 w3 un uv cm hg j0 j2 q0 q1
    ·exact FQ.g15 _k31 19 w9 m4 h.q.hv.1 h.q.ha h.b0 h.so w7 w3 av cm hg j0 j2 q0 q1
   ·exact FQ.g14 _k28 20 m7 w9 m4 h.b0 h.so w7 ut uv cm ie gr j0 j2 q0
  ·exact FQ.g14 _k28 21 m7 w9 m4 h.b0 h.so w7 w3 un uv cm gr her j0 y9
  ·exact FQ.g15 _k31 20 m7 w9 m4 h.bi h.pay.floor ut uv av cm ie gr her hw j0 y9
  ·exact FQ.g15 _k31 21 m7 w9 m4 h.bi h.pay.floor ut uv av cm ie gr her hw j0 j2
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pole.1;have w7:=h.pay.pos;have w9:=h.q.he.2;have m0:=h.q.hv.1;have m2:=h.q.hc;have m4:=h.q.hi;have x3:=h.b0;have x4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g16 _k34 5 m2 w9 m4 m0 h.q.ha x3 x4 w7 w3 av hg hs hX wax0 wax1 q0
    ·exact FQ.g15 _k31 22 m2 w9 m4 x3 x4 w7 w3 un uv hg hs hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g16 _k34 6 m2 w9 m4 m0 h.q.ha x3 x4 w7 w3 av hg hs wax0 wax2 wax3 q0
    ·exact FQ.g15 _k31 23 m2 w9 m4 x3 x4 w7 w3 un uv hg hs wax0 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g16 _k34 7 m2 w9 m4 m0 h.q.ha x3 x4 w7 w3 av hg hs wax0 wax2 wax3 q0
    ·exact FQ.g15 _k31 24 m2 w9 m4 x3 x4 w7 w3 un uv hg hs wax0 wax2 wax3 q0
   ·rcases h.vCases with q0|⟨q0,q7,q9,j4,y1,y6⟩
    ·rcases step53 k (0) with q1|q1
     ·rcases h.uCases with q3|⟨q3,y2,t2,o6,t3⟩
      ·rcases step53 i (0) with q5|q5
       ·exact FQ.g14 _k28 22 m2 m0 x3 x4 w7 w3 un ue hk q2 wax1 wax2 q1 q5
       ·exact FQ.g14 _k28 23 m2 w9 x3 x4 w7 w3 re hk q2 wax1 wax2 q0 q3 q5
      ·exact FQ.g14 _k28 24 m2 w9 h.bi w7 uk hk q2 wax1 wax2 q0 q1 q3 y2 o6
     ·exact FQ.g14 _k28 25 m2 w9 m4 h.bi w7 w3 ue hk q2 wax1 wax2 q0 q1
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exact _P fun z=>FQ.f2 _k18 2 w9 vr q1
     ·exact FQ.g14 _k28 26 m2 w9 m4 x3 x4 w7 w3 hs q2 wax1 wax2 q0 y6 q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g16 _k34 8 w9 m4 m0 h.q.ha x3 x4 w7 w3 av ue cm hs xmu q2 y q0
   ·exact FQ.g15 _k31 25 w9 m4 x3 x4 w7 w3 ut ue cm hs rv xmu q2 y q0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pole.1;have w6:=h.pay.floor;have w7:=h.pay.pos;have w9:=h.q.he.2;have m0:=h.q.hv.1;have m1:=h.q.hv.2;have m2:=h.q.hc;have m4:=h.q.hi;have m6:=h.q.ha;have m7:=h.q.hX;have x2:=h.bi;have x3:=h.b0;have x4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j7⟩|⟨q2,j7⟩|⟨q2,j7⟩
  ·have extra:=mainY q2
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k22 1 m0 m1 m6 x3 x4 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k22 2 m0 m1 m6 x3 x4 hg hw high.eq wax0
   ·exact FQ.g15 _k31 26 m2 m7 w9 m0 x3 x4 w7 ut av hg la hw high.eq wax0 wax2
   ·rcases h.uCases with q0|⟨q0,q7,q9,j4,y1⟩
    ·rcases splitGap53 h.q.hp (by decide) (28) with q1|q1
     ·exact FQ.g15 _k31 27 m2 m7 w9 m0 m6 x3 x4 w7 w3 hg high.eq wax0 wax1 q0 q1
     ·exact FQ.g14 _k28 27 m2 m7 w9 m4 x3 x4 w7 w3 un uv q2 wax0 wax1 q1
    ·exact FQ.g15 _k31 28 m2 m7 w9 m4 m0 x3 x4 w7 um hg high.eq wax0 wax1 q7 q9
   ·rcases h.uCases with q0|⟨q0,q7,q9,j4,y1⟩
    ·rcases step53 r (51) with q1|q1
     ·exact FQ.g15 _k31 29 m2 w9 m0 m6 x3 w7 w3 hg la high.eq wax0 wax2 wax3 q0 q1
     ·exact FQ.g15 _k31 30 m2 w9 m4 x3 w7 w3 av hg la high.eq wax0 wax2 wax3 q0 q1
    ·exact FQ.g15 _k31 31 m2 w9 m4 m0 x3 x4 w7 um hg high.eq wax0 wax2 wax3 q7 q9
   ·rcases h.uCases with q0|⟨q0,q7,q9,j4,y1⟩
    ·exact FQ.g15 _k32 0 m2 w9 m4 m0 m6 x3 w7 w3 hg la high.eq wax0 wax1 wax2 q0
    ·exact FQ.g15 _k32 1 m2 w9 m4 m0 x3 x4 w7 um hg high.eq wax0 wax1 wax2 q7 q9
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,q9,j4⟩|⟨q0,q7,q9,j4⟩|⟨q0,q7,q9,j4,y1⟩|⟨q0,q7,q9,j4,y1⟩
     ·rcases h.vCases with q1|⟨q1,j5,j9,j6,y3,y8⟩
      ·rcases splitGap53 h.modT (by decide) (12) with q3|q3
       ·rcases h.uCases with q5|⟨q5,y5,o1,o4,o5⟩
        ·rcases splitGap53 h.q.hp (by decide) (20) with q4|q4
         ·exact _P fun z=>FQ.f6 _k20 4 w9 m0 m1 m6 hg lm q4
         ·rcases step53 p (167) with q6|q6
          ·rcases step53 a (1) with q8|q8
           ·exact _P fun z=>FQ.f11 _k25 1 m0 ie lm high.eq q2 wax0 q7 q3 q5 q4 q6 q8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j1|j1
            ·exact _P fun z=>FQ.f2 _k18 3 ay q8 j1
            ·rcases step53 k (68) with j3|j3
             ·exact _P fun z=>FQ.f8 _k22 5 m0 m1 ie lm high.eq q2 wax0 j3
             ·exact FQ.g15 _k32 2 m2 m7 w9 x2 high.eq high.w5 q2 eq7 y7 q7 q1 q3 q5 q6 j3
          ·rcases step53 k (68) with q8|q8
           ·exact _P fun z=>FQ.f8 _k22 5 m0 m1 ie lm high.eq q2 wax0 q8
           ·rcases step53 b (0) with j1|j1
            ·rcases step53 i (0) with j3|j3
             ·exact FQ.g15 _k32 3 m2 m7 w9 lm high.eq q2 wax0 y7 q7 q1 q3 q5 q4 j1 j3
             ·exact FQ.g15 _k32 4 m2 m7 w9 high.eq q2 eq7 y7 q7 q1 q3 q5 q4 q8 j1 j3
            ·exact FQ.g15 _k32 5 m2 m7 w9 x2 high.eq q2 eq7 y7 q7 q1 q3 q5 q4 q8 j1
        ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
         ·exact _P fun z=>FQ.f6 _k20 5 w9 m0 m1 hg lm o1 q4
         ·rcases step53 T (49) with q6|q6
          ·rcases splitGap53 h.modT (by decide) (11) with q8|q8
           ·exact FQ.g15 _k32 6 m2 m7 m1 x2 um ie high.eq high.w5 q2 wax0 y7 q7 q1 q4 q8
           ·exact _P fun z=>FQ.f2 _k18 1 q5 q6 q8
          ·rcases step53 p (138) with q8|q8
           ·exact _P fun z=>FQ.f9 _k23 3 m0 m1 w6 ie high.eq high.w5 q2 wax0 q4 q8
           ·rcases step53 k (68) with j1|j1
            ·exact _P fun z=>FQ.f7 _k21 7 m0 m1 ie high.w5 q2 wax0 q4 j1
            ·rcases step53 b (0) with j3|j3
             ·rcases step53 i (0) with j8|j8
              ·exact FQ.g15 _k32 7 m2 m7 w6 um high.eq high.w5 q2 wax0 y7 q7 q1 q4 q6 j3 j8
              ·exact FQ.g15 _k32 8 m2 m7 w9 w6 um high.eq q2 eq7 y7 q1 q4 q6 j1 j3 j8
             ·exact FQ.g15 _k32 9 m2 m7 w9 x2 w6 um high.eq q2 eq7 y7 q1 q4 q6 j1 j3
       ·rcases splitGap53 h.q.hp (by decide) (20) with q5|q5
        ·exact _P fun z=>FQ.f6 _k20 4 w9 m0 m1 m6 hg lm q5
        ·rcases h.uCases with q4|⟨q4,t1,t4,w0,w1⟩
         ·rcases step53 k (68) with q6|q6
          ·exact _P fun z=>FQ.f8 _k22 5 m0 m1 ie lm high.eq q2 wax0 q6
          ·rcases step53 p (155) with q8|q8
           ·rcases step53 b (0) with j1|j1
            ·rcases step53 i (0) with j3|j3
             ·exact _P fun z=>FQ.f8 _k22 8 h.q.he.1 w6 high.eq high.w5 q2 wax0 q6 q8 j3
             ·exact FQ.g15 _k32 10 m2 m7 w9 w6 high.eq q2 eq7 y7 q1 q3 q5 q4 q6 j1 j3
            ·exact FQ.g15 _k32 11 m2 m7 w9 x2 w6 high.eq q2 eq7 y7 q1 q3 q5 q4 q6 j1
           ·rcases step53 b (0) with j1|j1
            ·rcases step53 i (0) with j3|j3
             ·rcases step53 k (69) with j8|j8
              ·exact _P fun z=>FQ.f7 _k21 8 h.q.he.1 lm high.eq q2 wax0 j3 j8
              ·exact FQ.g15 _k32 12 m2 m7 w9 m4 m6 w6 hg high.eq eq7 y7 q1 q3 q4 j1 j8
             ·exact FQ.g14 _k28 28 m2 m7 w9 q2 eq7 y7 q1 q3 q5 q4 q6 q8 j1 j3
            ·exact FQ.g14 _k28 29 m2 m7 w9 x2 q2 eq7 y7 q1 q3 q5 q4 q6 q8 j1
         ·rcases splitGap53 h.q.hp (by decide) (21) with q6|q6
          ·exact _P fun z=>FQ.f6 _k20 5 w9 m0 m1 hg lm t4 q6
          ·exact FQ.g15 _k32 13 m2 m7 w9 m1 x2 w6 um high.eq high.w5 q2 wax0 y7 q1 q3 q6
      ·exact _P fun z=>FQ.f1 _k17 1 q0 y3
     ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
      ·exact _P fun z=>FQ.f6 _k20 4 w9 m0 m1 m6 hg lm q1
      ·rcases h.vCases with q3|⟨q3,y2,t2,o6,t3,t5⟩
       ·rcases step53 k (69) with q5|q5
        ·rcases step53 a (0) with q4|q4
         ·rcases step53 r (42) with q6|q6
          ·exact _P fun z=>FQ.f5 _k19 1 m6 hg high.eq q7 q1 q6
          ·exact _P fun z=>FQ.f5 _k19 2 high.eq q2 wax0 q5 q4 q6
         ·exact FQ.g15 _k32 14 m2 m7 w9 x2 ut high.eq q2 wax0 y7 q0 q7 q9 j4 q3 q4
        ·rcases step53 p (514) with q4|q4
         ·exact FQ.g15 _k32 15 m2 m7 w9 x2 ut high.eq q2 wax0 y7 q0 q9 j4 q3 q5 q4
         ·exact FQ.g15 _k32 16 m2 m7 w9 m4 m6 x2 ut hg high.eq eq7 y7 q0 q3 q5 q4
       ·exact FQ.g15 _k32 17 m2 m7 w9 m4 x2 w3 high.eq high.w2 q2 wax0 y7 j4 q3 y2 t5
     ·rcases h.vCases with q1|⟨q1,j5,j9,j6,y3,y8⟩
      ·rcases step53 k (69) with q3|q3
       ·exact _P fun z=>FQ.f8 _k22 7 w9 lm high.eq q2 wax0 q7 q1 q3
       ·rcases step53 p (514) with q5|q5
        ·rcases step53 a (0) with q4|q4
         ·exact _P fun z=>FQ.f9 _k23 2 w9 high.eq q2 eq7 q9 j4 q1 q3 q5 q4
         ·exact FQ.g15 _k32 18 m2 m7 w9 m4 x2 ut high.eq q2 eq7 y7 q0 j4 q1 q3 q4
        ·exact FQ.g15 _k32 16 m2 m7 w9 m4 m6 x2 ut hg high.eq eq7 y7 q0 q1 q3 q5
      ·exact _P fun z=>FQ.f6 _k20 3 w9 m4 high.w2 q9 q1 j5
     ·exact FQ.g15 _k32 19 m2 m7 w9 x2 ut ie lm high.eq q2 wax0 y7 q0 q7 q9 j4
     ·exact FQ.g15 _k32 20 m2 m7 m1 x2 ut ie lm high.eq q2 wax0 y7 q0 q7 q9 j4
    ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,q9,j4⟩|⟨q0,q7,q9,j4⟩|⟨q0,q7,q9,j4,y1⟩|⟨q0,q7,q9,j4,y1⟩
     ·exact FQ.g15 _k32 21 m2 m7 w9 x2 w6 uv av ie lm high.eq high.w2 q2 wax1 ge8 q7
     ·exact FQ.g15 _k32 22 m2 m7 w9 m0 m6 x2 ut high.eq high.w2 q2 wax1 ge8 q0 q9 j4
     ·exact FQ.g15 _k32 23 m2 m7 w9 m4 x2 w3 ut uv high.eq high.w2 high.w5 q2 wax1 ge8 j4
     ·exact FQ.g15 _k32 24 m2 m7 m1 x2 ut ie lm high.eq q2 wax1 ge8 q0 q7 q9 j4
     ·exact FQ.g15 _k32 25 m2 m7 w9 x2 ut ie lm high.eq q2 wax1 ge8 q0 q7 q9 j4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,q7,q9,j4,y1,y6⟩
   ·rcases hb2 q2 with q1|⟨q1,j5⟩|q1
    ·exact FQ.g15 _k32 26 m7 w9 m4 m0 x3 x4 w7 ut av la high.eq q2 j7 y q1
    ·exact FQ.g15 _k32 27 m7 w9 m4 m0 x3 x4 w7 ut av la high.eq q2 j7 y q1
    ·exact FQ.g15 _k32 28 m7 w9 m6 x2 w7 w6 ut av lm high.eq q2 j7 y q0 q1
   ·exact FQ.g15 _k32 29 m7 w9 m4 x3 x4 w7 w3 high.eq high.w2 q2 j7 y q0 q7 y6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q2 with q0|⟨q0,q7,q9⟩|q0
   ·exact FQ.g15 _k32 30 m7 w9 m4 m0 x3 x4 w7 ut av la high.eq q2 j7 y q0
   ·rcases h.uCases with q1|⟨q1,j5,j9,j6,y3⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q3|q3
     ·exact _P fun z=>FQ.f6 _k20 6 w9 m0 m1 m6 lm q2 q3
     ·rcases h.vCases with q5|⟨q5,y5,o1,o4,o5,o9⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·rcases h.mains60 high with ⟨q6,y4⟩|⟨q6,y4,o0,o2⟩|⟨q6,y4,o0,o2⟩|⟨q6,y4,o0,o2,t6⟩|⟨q6,y4,o0,o2,t6⟩
        ·exact FQ.g16 _k34 9 m4 x3 x4 w7 ay high.eq q2 j7 y q0 q9 q1 q3 q5 q4 q6
        ·rcases step53 r (128) with q8|q8
         ·exact FQ.g14 _k28 30 m4 m0 x2 w7 w3 high.w2 q2 j7 y q0 q9 q1 q3 q8
         ·exact FQ.g16 _k34 10 w9 m4 x2 w7 w3 ay high.eq q2 j7 y q0 q9 q1 q5 q4 q8
        ·rcases step53 w (256) with q8|q8
         ·exact FQ.g15 _k32 31 m4 x2 w7 w3 high.eq q2 j7 y q0 q9 q1 q3 q5 o0 q8
         ·exact _P fun z=>FQ.f10 _k24 1 m0 x3 x4 ay high.eq q2 q0 q3 q4 y4 q8
        ·exact _P fun z=>FQ.f8 _k22 9 m0 ay ie lm high.eq q4 y4
        ·exact _P fun z=>FQ.f8 _k22 9 m0 ay ie lm high.eq q4 y4
       ·rcases step53 k (128) with q6|q6
        ·rcases step53 i (0) with q8|q8
         ·exact _P fun z=>FQ.f9 _k23 4 m0 x3 x4 ya high.eq q2 q0 q4 q6 q8
         ·exact FQ.g14 _k28 31 w9 x3 x4 w7 w3 q2 j7 y q0 q9 q1 q3 q5 q8
        ·exact FQ.g16 _k34 11 w9 m4 x2 w7 w3 ya high.eq q2 j7 y q0 q9 q1 q5 q4 q6
      ·rcases splitGap53 h.q.hp (by decide) (64) with q4|q4
       ·exact _P fun z=>FQ.f7 _k21 9 w9 m1 high.eq high.w2 q2 q5 y5 q4
       ·exact FQ.g15 _k33 0 m4 x2 w3 w6 ie high.eq q2 j7 y q0 q9 q1 q5 y5 q4
    ·rcases splitGap53 h.q.hp (by decide) (64) with q3|q3
     ·exact _P fun z=>FQ.f6 _k20 7 w9 m0 m1 lm q2 j9 q3
     ·exact FQ.g14 _k29 0 w9 m4 x3 x4 w7 uv q2 j7 y q0 q9 q1 j5 q3
   ·exact FQ.g15 _k33 1 m7 w9 m0 x2 w6 ut av ie lm high.eq high.w2 q2 j7 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g15 _k33 2 m7 w9 m4 x3 w7 un ut av cm lm la high.eq high.w2 j7 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPointG64Skip63

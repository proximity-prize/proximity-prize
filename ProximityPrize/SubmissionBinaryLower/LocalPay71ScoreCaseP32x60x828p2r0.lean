import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay71ScoreCaseP32x60x828p2r0
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F647_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def eG:=m 4 (a (s v3 v4) v7)
def eH:=a (a (a (a (a (a (a (m 11603378527 (s v0 v1)) (m 801690764 v1)) (m (-10210967464) v2)) (m 2589478744 v3)) (m 2516006888 (s v4 v5))) (m (-5105485232) v6)) (m (-1718838845) (s v7 v5))) (m 318592034 v8)
def eI:=m (-2) (k 32)
def eJ:=m 2 (k 32)
def eK:=m 3 (k 32)
def eL:=s (m 2 v3) v7
def eM:=m (-6) (k 32)
def eN:=m 2 v10
def di:=L v0 (a z1 (s v0 v1))
def dj:=L (k 2) v0
def e7:=L (s v0 v1) (m 2 z0)
def ef:=L (k 32) v0
def ei:=E v1 (s (a (m 2 v0) v2) v3)
def ej:=E (m 4 (a (s v4 v3) v1)) (m 5 (k 32))
def el:=L (k 2) v2
def er:=L (a (k 20) z1) v4
def eu:=L v3 (k 23)
def V:=L z0 v0
def dk:=L (a (a v1 v2) v0) z1
def dp:=L z0 (a (a v3 v4) v2)
def dt:=L (m 4 (a (s v3 v5) v4)) eI
def dz:=L (s v5 v1) (m 2 (k 7))
def dE:=L z0 v1
def dJ:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def dR:=L (a (a v5 v2) v0) z1
def cg:=L (a z0 z1) v4
def e5:=L v3 z0
def e6:=L (a z0 z1) v5
def e8:=L v0 z1
def e9:=L (k 32) v1
def ea:=E v2 (s (a (m 2 v1) v3) v4)
def eb:=E (m 4 (a (s v5 v4) v2)) (m 5 (k 32))
def ec:=E v3 z1
def ed:=L (k 4) (s (m 2 v5) v2)
def ee:=L (s v4 v0) (m 2 (k 11))
def d4:=L (a v1 v0) z1
def q:=L z0 v2
def d5:=L z0 v3
def d6:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def d7:=L (k 32) v6
def d8:=L (a v7 z1) v5
def d9:=E v5 (s (a (m 2 v6) v2) v7)
def eg:=E (m 4 (a (s v4 v7) v5)) (m 0 (k 32))
def eh:=E (m 4 (a (s v4 v7) v5)) (m 1 (k 32))
def l:=T (a (a (a (a (a eH (m 20000000200 v9)) (m 316709592 v10)) (m 85007750 v11)) (m 19747575 v12)) (m 137761520 v13)) z0
def d:=L z0 v8
def b:=L v1 v0
def g:=L (a (s (m 4 v2) (m 3 v0)) v1) eL
def z:=L z0 v10
def ci:=L v6 v4
def f:=L z0 v5
def b6:=L (a (a v6 v0) v2) z1
def cj:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def br:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def bj:=E (a (s v3 v4) v7) z0
def e:=L z0 v11
def M:=L z0 v12
def N:=L z0 v13
def cK:=L (k 2) v9
def cL:=L z0 v6
def bR:=L z0 v4
def A:=L z0 v9
def c:=L (m 2 v5) v9
def da:=L v3 (n z1)
def ek:=L v4 z0
def db:=L (a (n z1) z1) v3
def j:=L (a v0 v2) z1
def b8:=L v2 z0
def dc:=L v6 z0
def em:=L (a z0 z1) v6
def I:=L (k 32) v10
def cM:=L (m 0 (k 32)) v13
def b0:=L (n (k 32)) v11
def b7:=L eI v12
def dd:=E eG (k 32)
def en:=L (m (-3) (k 32)) v13
def eo:=L eJ eG
def ep:=L eM v13
def bC:=L v6 z1
def ck:=L z0 (a (a v3 v7) v0)
def de:=E eG (n (k 32))
def B:=L (n (k 32)) v12
def U:=L eI v13
def bc:=L (a eM (m 1 eG)) v13
def es:=L eG (m 32 (n (k 3)))
def et:=L v5 (a v3 v0)
def cl:=L (m 2 (a (k 7) z1)) (s v4 v6)
def cm:=L (m 32 (a (n (k 3)) z1)) eG
def bK:=L eG eI
def ev:=L v4 (k 16)
def ew:=L v7 z0
def df:=L (a z0 z1) v7
def ey:=L (a z0 z1) v3
def bL:=E v2 z1
def ez:=L (k 4) eL
def bM:=L v5 z0
def cN:=E v6 z0
def eA:=L z0 v7
def eB:=L (m 2 v2) (a v3 v0)
def eC:=L v2 (a v3 v7)
def cO:=L v3 (s v14 (m 2 v7))
def eD:=E v14 z1
def eE:=L (k 2) v4
def dg:=L (a (s v14 (m 2 v7)) z1) v3
def dh:=L (a v4 (m 2 v7)) (m 2 v14)
def h:=T (a (a (a (a (a (a (a eH (m 6996732661 v6)) (m 20000000200 v9)) (m (-1225842646) v10)) (m 316709592 v11)) (m 85007750 v12)) (m 19747575 v13)) (m 137761520 v14)) z0
def eF:=L (n v0) v3
def bf:=L (a v2 v5) z1
def bd:=L (s v10 (k 32)) v8
def i:=L (a v0 v2) v6
def cR:=L (a eM (m 1 eG)) v14
def cA:=L (s eN v0) v4
def cS:=L eG (k 32)
def bg:=L eM v14
def cB:=E eG eJ
def dl:=L v6 (s (a (s (s (a eL (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dm:=L v10 v4
def dn:=L v7 v4
def dq:=L eK eG
def bh:=E v3 (s v4 v7)
def cT:=L (m 2 v2) v4
def bb:=E v10 (k 32)
def dr:=L (m 4 (k 32)) v12
def ds:=L eK v13
def cC:=L (m 6 (k 32)) v14
def cD:=E eG (m 4 (k 32))
def bB:=L (n (k 32)) v13
def bn:=L eI v14
def du:=L (a (k 25) z1) v4
def bo:=E eG (m 5 (k 32))
def bi:=L (m 0 (k 32)) v14
def cE:=L (a (k 22) z1) v4
def dv:=L v3 (k 20)
def dw:=L (a (k 20) z1) v3
def dx:=L (a (k 23) z1) v4
def bp:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cF:=L (m 5 v7) (a (a (s (a (m 4 v10) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dy:=E eG (m 6 (k 32))
def dA:=L (m 8 (k 32)) eG
def cG:=E v10 eK
def cH:=L eN (m 3 v8)
def dB:=L (m 17 (k 32)) eG
def cU:=L v14 (a z1 (s v14 v15))
def cV:=L (s v14 v15) (m 2 z0)
def dC:=L (a (k 16) z1) v4
def be:=L z0 v15
def dD:=L eG z0
def cI:=L (a eN v15) (a v7 v4)
def cW:=L (a v2 (m 3 v5)) v15
def dF:=L (a (k 32) v6) v4
def dG:=L v15 (k 32)
def cX:=L (m (-4) (k 32)) v14
def cd:=L (s (m 4 v10) (m 2 (a v4 v0))) v15
def dH:=L v15 eJ
def ce:=L eJ v12
def cY:=L (m 1 (k 32)) v14
def dI:=L v15 eK
def cZ:=L (k 32) v13
def dK:=L (s v15 (k 32)) v12
def dL:=L (s v15 eJ) v13
def d0:=L eJ v10
def dM:=L (a eI (m 2 v15)) v14
def bq:=L (a v6 v1) (a (a (s (s (a eL (m 3 v0)) (m 4 v2)) v1) v15) v0)
def dN:=L (a v4 z1) v7
def W:=E v7 (s (a eN v15) v4)
def dO:=E eG eK
def dP:=L (m (-3) (k 32)) v14
def dQ:=L v4 (k 25)
def cJ:=E v15 z1
def dS:=L v4 (k 22)
def d1:=L v15 z1
def dT:=L (s v4 v6) (m 2 (k 11))
def d2:=L (m 2 (a (k 11) z1)) (s v4 v6)
def dU:=L (s (a (a (s (m 2 v4) v7) z1) v6) v15) (s (a (m 3 v6) v2) (m 2 v0))
def cf:=G (m 2 (s (m 3 v4) eN)) (a (m 3 (s v15 v0)) v6)
def d3:=L (m 7 (k 32)) eG
def dV:=E v10 eJ
def dW:=E v8 v10
def dX:=L eG (m 15 (k 32))
def dY:=E eG (m 16 (k 32))
def dZ:=L (m 4 (k 32)) v8
def e0:=L v16 (k 32)
def ch:=L (m 4 (s (s (a v15 eN) v7) v4)) v16
def e1:=L v16 eJ
def e2:=L v16 eK
def e3:=L (s v16 (k 32)) v12
def e4:=L (a eI (m 2 v16)) v14
def o:Int:=318592034
def r:Int:=137761520
def t:Int:=19747575
def w:Int:=20000000200
def x:Int:=316709592
def y:Int:=85007750
def D:Int:=39202832357
def J:Int:=797168043
def b1:Int:=170015500
def b2:Int:=275523040
def b3:Int:=39495150
def b4:Int:=633419184
def b5:Int:=637184068
def b9:Int:=10801687763
def ba:Int:=4308317589
def bk:Int:=13399643436
def bl:Int:=21603375526
def bm:Int:=3185920340
def bs:Int:=10725830954
def bt:Int:=1377615200
def bu:Int:=1436105863
def bv:Int:=197475750
def bw:Int:=200000002000
def bx:Int:=3167095920
def bz:Int:=3349910859
def bA:Int:=9365581900
def bD:Int:=18827606442
def bE:Int:=1891247429
def bF:Int:=18912474290
def bG:Int:=2839056372
def bH:Int:=392028323570
def bI:Int:=850077500
def bJ:Int:=89189271188
def bN:=-647369686
def bO:Int:=1116636953
def bP:Int:=162749144
def bQ:Int:=2709459182
def bS:Int:=1266838368
def bT:Int:=1274368136
def bU:Int:=14540860412
def bV:Int:=18731163800
def bW:Int:=282732982
def bX:Int:=2872211726
def bY:Int:=340031000
def bZ:Int:=4466547812
def ca:Int:=4792046100
def cb:Int:=551046080
def cc:Int:=78990300
def cn:=-13399643436
def co:Int:=10210970464
def cp:Int:=11760425444
def cq:Int:=1594336086
def cr:Int:=17233270356
def cs:Int:=23197711612
def ct:Int:=2412547439
def cu:Int:=3566609010
def cv:Int:=3782494858
def cw:Int:=40000000400
def cx:Int:=444996214
def cy:Int:=647369686
def cz:Int:=801690764
def cP:Int:=107594936700
def cQ:Int:=156811329428
@[reducible] def c0:List FQ.C:=[p [di,dj,e7] [1,1,1]]
@[reducible] def c1:List FQ.C:=[p [ef,ei,ej,el,er,eu] [8,-4,1,4,4,8]]
@[reducible] def c2:List FQ.C:=[p [V,dk,dp,dt,dz] [4,4,4,1,4],p [V,dE,dJ,dR,cg,e5,e6] [7,1,1,3,1,2,3],p [e8,e9,ea,eb,ec,ed,ee] [10,12,-6,1,-6,2,10]]
@[reducible] def c3:List FQ.C:=[p [V,d4,q,d5,d6,d7,d8,d9,eg] [14,6,1,2,2,2,5,-1,1],p [V,d4,q,d5,d6,d7,d8,d9,eh] [14,6,1,2,2,2,5,-1,1]]
@[reducible] def c4:List FQ.C:=[p [l,d,b,g,z,ci,f,b6,cj,br,bj,e,M,N,cK] [3,955776102,28898436064,3506627225,950128776,3506632325,2391493929,7013253250,2391499029,2405071092,-755181782,255023250,59242725,413284560,60000000600],p [l,d,cL,q,bR,g,z,A,c,b6,bj,e,M,N,da] [2,b5,31392399060,cP,cs,bl,b4,D,J,41603369524,-18165697836,b1,b3,b2,56193491400],p [l,d,V,b,z,A,ci,f,cj,bj,e,M,N,ek,db] [1,o,cz,b9,x,w,1500,9413799421,5105483732,1718838845,y,t,r,4308317189,ba],p [l,d,j,b,g,z,A,c,bj,e,M,N,cg,b8,dc] [2,b5,4141041924,bV,bX,b4,D,J,565465964,b1,b3,b2,bZ,ca,co],p [l,d,q,b,z,A,c,b6,br,bj,e,M,N,cg,em] [2,b5,3824589078,bl,b4,D,J,7013253650,8616635178,-5178957488,b1,b3,b2,cq,5418918364],p [l,d,q,b,g,f,c,b6,cj,br,bj,e,M,I,cM] [3,955776102,7013264650,28898436064,3506627225,129404759779,60000000600,7013253250,5898131354,2405071092,-755181782,255023250,59242725,950128776,413284560],p [l,d,b0,b7,q,j,bR,b,z,f,c,b6,br,dd,en] [1,o,y,t,1912294539,bQ,J,b9,x,D,w,797167643,ba,bN,r],p [l,d,b0,b7,q,j,bR,b,f,c,b6,br,dd,I,cM] [1,o,y,t,1912294539,bQ,J,b9,D,w,797167643,ba,bN,x,r],p [l,d,b0,b7,q,j,bR,b,z,f,c,b6,br,eo,ep] [1,o,y,t,1912294539,bQ,J,b9,x,D,w,797167643,ba,cy,r],p [l,d,b0,bC,V,b,g,z,f,c,b6,ck,de,B,U] [1,o,y,638941220,bP,bA,bu,x,D,w,4466544012,2233273906,629001722,t,r],p [l,d,b0,b7,bC,V,b,g,f,c,b6,ck,de,I,cM] [1,o,y,t,638941220,bP,bA,bu,D,w,4466544012,2233273906,629001722,x,r],p [l,d,b0,b7,bC,b,g,z,f,c,b6,ck,bc,b8,es] [1,o,y,t,801690364,bA,bu,x,D,w,4303794868,2233273906,r,bP,491240202],p [l,d,b0,b7,bC,b,g,z,et,b6,bc,cl,b8,cm,cK] [4,bT,bY,cc,3206761456,38525218324,4681532728,bS,3188672172,9344974572,cb,7870204900,12772764372,2590417,80000000800],p [l,d,b0,b7,cL,q,j,g,z,A,c,bc,cl,cm,da] [2,b5,b1,b3,12986741148,cP,41603369524,bl,b4,D,J,b2,cs,4816947499,56193491400],p [l,d,b0,b7,V,b,z,A,c,bK,bc,cl,b8,ev,db] [4,bT,bY,cc,3206763056,43206751052,bS,78405664714,cq,1167792765,cb,20421940928,40843869856,17233268756,cr],p [l,d,b0,b7,V,b,z,A,c,ck,bc,cl,b8,cm,ew] [2,b5,b1,b3,1603380728,bl,b4,D,J,800,b2,co,20421934928,1570262212,8616635178]]
@[reducible] def c5:List FQ.C:=[p [l,d,b0,b7,q,j,b,g,z,A,c,bK,bc,df,dc] [2,b5,b1,b3,8607597336,8607589736,16497889894,5105485632,b4,D,J,982480404,b2,6699821718,co],p [l,d,b0,b7,bC,V,b,z,A,c,bK,bc,b8,df,ey] [2,b5,b1,b3,co,1603381528,bl,b4,D,J,982480404,b2,20421934928,cq,10210971264],p [l,d,b0,b7,V,b,z,A,bK,bc,bL,ez,bM,cN,eA] [1,o,y,t,cz,b9,x,w,491240202,r,10210967464,2552742816,J,5105485232,bz],p [l,d,b0,b7,j,b,z,A,eB,bK,bc,bL,bM,cN,eC] [1,o,y,t,3506626825,b9,x,w,ba,491240202,r,-2709462582,J,5105485232,J]]
@[reducible] def c6:List FQ.C:=[p [l,d,V,b,z,A,bj,e,M,N,cO,bL,eD,bM,cN,eE] [1,o,cz,b9,x,w,-6897796333,y,t,r,ba,10210967464,ba,J,5105485232,9413803221],p [l,d,b,g,z,A,c,b6,cj,br,bj,e,M,N,dg,dh] [2,b5,20200725996,1402649530,b4,39394512113,605488287,5610604120,191679756,4408686588,3236953292,b1,b3,b2,5610611720,2805305860],p [l,d,b0,b7,bC,b,g,z,A,c,b6,bK,bc,b8,dg,dh] [2,b5,b1,b3,6069928540,bV,bX,b4,D,J,4141041924,2099117357,b2,ca,8933095624,bZ],p [h,B,U,j,eF,b,g,e,f,c,bf,bd,I,i,cR,cA] [1,y,t,ct,804939294,9633894998,1167792765,x,40438833893,w,1236001536,o,3022671004,bE,r,1964960808],p [h,B,U,j,b,g,e,f,c,bf,bd,I,i,cS,bg,cA] [2,b1,b3,4825094878,bV,bX,b4,78731163002,cw,325498288,b5,7118594400,cv,141366491,b2,bZ],p [h,U,j,b,g,e,f,c,bf,bd,I,i,cB,M,bg,cA] [2,b3,4825094878,bV,bX,b4,78731163002,cw,325498288,b5,7118594400,cv,141366491,b1,b2,bZ],p [h,B,U,V,b,e,f,c,bf,bd,i,dl,dm,dn,dq,bg] [2,b1,b3,4945546110,21383210388,b4,93944279094,cw,15538614380,b5,4002659996,220165138,1814501224,7735974626,1184656803,b2],p [h,d,bR,b,g,e,ci,f,c,i,bh,cT,bb,dr,ds,cC] [1,o,855988848,bA,bu,x,179273533,D,w,2070520962,bW,1198011525,1225842646,y,t,r],p [h,d,j,b,g,e,f,c,i,bb,cD,M,bB,bn,du,b8] [2,b5,358547066,bV,bX,b4,78405664714,cw,cv,2451685292,141366491,b1,b3,b2,bZ,ca],p [h,d,B,q,j,g,e,A,c,i,bb,bo,N,bi,cE,dv] [2,b5,b1,cP,37820874666,bl,b4,D,J,cv,2451685292,-4541424459,b3,b2,cs,56193491400],p [h,d,B,b,g,e,A,c,i,bb,bo,N,bi,b8,dw,dx] [8,2548736272,680062000,75641749332,10771752772,2533676736,cQ,3188672172,15129979432,9806741168,744739497,157980600,1102092160,23470749192,2151282396,17149097116],p [h,d,U,j,b,e,f,c,bf,i,bp,cF,bb,dy,M,bi] [1,o,t,cx,b9,x,40377734460,w,1174902103,3061630611,1382359634,585191591,cu,bN,y,r],p [h,d,B,U,j,b,e,f,c,bf,i,bp,cF,bb,bg,dA] [1,o,y,t,cx,b9,x,40377734460,w,1174902103,3061630611,1382359634,585191591,cu,r,cy],p [h,B,U,j,b,e,f,c,bf,i,bp,cF,cG,cH,bn,dB] [3,255023250,59242725,1334988642,32405063289,950128776,121133203380,60000000600,3524706309,9184891833,4147078902,1755574773,10062642962,o,413284560,1942109058]]
@[reducible] def c7:List FQ.C:=[p [l,d,b,z,A,c,cU,b6,br,bj,e,M,N,cO,cg,b8,cV] [2,b5,bl,b4,D,J,bQ,4303794468,5907175996,-7888416670,b1,b3,b2,bQ,7013254450,4303788468,bQ],p [l,d,b0,b7,V,b,z,A,c,cU,b6,bc,b8,cm,cO,cV,dC] [4,bT,bY,cc,23628703984,43206751052,bS,78405664714,cq,cr,20421940928,cb,20421928928,7448842413,cr,cr,37655212884],p [h,B,U,q,j,be,b,g,e,f,c,bd,I,i,dD,cR,cI] [10,bI,bv,bG,bs,bk,bJ,bD,bx,bH,bw,bm,17726780752,bF,1562491161,bt,bk],p [h,B,U,q,j,be,b,g,e,f,c,bd,I,i,cS,bg,cI] [10,bI,bv,bG,bs,bk,bJ,bD,bx,bH,bw,bm,17726780752,bF,2940106361,bt,bk],p [h,U,cL,b,g,e,f,c,cW,bd,I,i,dF,cB,M,bg,cI] [6,118485450,1142561338,54596142700,10213983878,1900257552,249593132442,120000001200,ca,1911552204,4140588528,15617823172,5412899936,1222773823,510046500,826569120,ca],p [h,d,j,b,g,e,f,c,bf,I,i,bh,M,bB,dG,cX,cd] [1,o,ct,bA,bu,x,39365581501,w,bP,3240705166,bE,bW,y,t,bO,r,bO],p [h,d,j,b,g,e,f,c,bf,I,i,bh,dH,ce,N,cY,cd] [1,o,ct,bA,bu,x,39365581501,w,bP,3240705166,bE,bW,bO,y,t,r,bO],p [h,d,j,b,g,e,f,c,bf,I,i,bh,dI,ce,cZ,cC,cd] [1,o,ct,bA,bu,x,39365581501,w,bP,3240705166,bE,bW,bO,y,t,r,bO],p [h,j,b,g,e,ci,f,c,bd,i,bh,cT,dK,dL,d0,dM,cd] [1,284846247,bA,bu,x,654984016,D,w,o,2546231445,bW,817733160,y,t,613862848,r,380278365],p [h,d,U,q,j,g,e,f,c,I,i,bq,dN,W,cB,M,bg] [6,1911552204,118485450,183598540428,43869489162,18414703354,1900257552,235216994142,120000001200,39040367348,34545196186,cs,75789627752,-23197711612,16921989367,510046500,826569120],p [h,d,B,U,q,be,b,g,e,f,c,I,i,bq,W,dO,dP] [10,bm,bI,bv,bG,2673812482,78463440234,8101775488,bx,bH,bw,bU,29638305244,bs,cn,2940106361,bt],p [h,d,q,j,be,e,f,c,I,i,bq,W,cD,M,bB,bn,dQ] [4,bT,85569620244,10831622754,25973480696,bS,cQ,80000000800,90250341860,29168365242,bl,-47576856222,8212209019,bY,cc,cb,70361664746],p [h,d,j,b,g,e,A,I,i,W,cD,M,bB,bn,bL,cJ,bM] [10,bm,bs,bJ,bD,bx,bw,bU,bF,cn,2940106361,bI,bv,bt,-2839056372,cn,7971680430],p [h,d,B,q,j,be,e,f,c,I,i,bq,W,bo,N,bi,dS] [4,bT,bY,85569620244,10831622754,25973480696,bS,cQ,80000000800,90250341860,29168365242,bl,-47576856222,8212209019,cc,cb,70361664746],p [h,d,B,j,b,g,e,cW,i,W,bb,bo,N,bi,cE,b8,cK] [1,o,y,356421987,9277007673,1524680090,x,265722681,bE,-265722681,694397284,114970359,t,r,1790402771,1598855007,w],p [h,d,B,V,b,e,f,c,W,bb,bo,N,bi,cE,b8,d1,dT] [1,o,y,cz,b9,x,D,w,ba,9842477824,bN,t,r,11305050650,10210967464,ba,bE]]
@[reducible] def c8:List FQ.C:=[p [h,d,B,V,q,b,e,f,c,i,W,bb,bo,N,bi,d1,d2] [1,o,y,12106741414,1094083186,b9,x,D,w,11305050650,ba,9842477824,bN,t,r,ba,9413803221],p [h,d,B,bC,V,q,b,g,e,A,c,I,W,bo,N,bi,dU] [2,b5,b1,23016792014,4792053700,13399651036,9798068176,11805307350,b4,D,J,24347601580,cn,4607914303,b3,b2,bk],p [h,d,B,V,b,e,A,i,W,bb,bo,N,bi,bL,cJ,bM,d2] [1,o,y,12106741414,b9,x,w,11305050650,ba,9842477824,bN,t,r,-1094083186,ba,J,9413803221],p [h,d,B,U,j,b,e,f,c,i,cf,W,bp,bb,d3,bg,b8] [1,o,y,t,cx,b9,x,D,w,3061630611,1170383182,3511149546,J,cu,cy,r,3515668467],p [h,d,B,U,j,b,e,A,i,W,bp,bb,d3,bg,bL,cJ,bM] [1,o,y,t,cx,b9,x,w,bE,1170383182,3137934407,cu,cy,r,-4677013807,1170383182,J],p [h,B,U,j,b,g,e,f,c,i,cf,bq,W,bp,dV,dW,bn] [21,1785162750,414699075,1765574687,183003394800,10547005401,6650901432,823259479497,420000004200,61326583237,4967865817,16642521411,-1738923960,10645012893,-4297048336,-6690432714,2892991920],p [h,B,U,q,be,b,g,e,f,c,i,bq,W,cG,cH,bn,dX] [30,2550232500,592427250,8517169116,8021437446,235390320702,24305326464,9501287760,1176084970710,600000006000,88914915732,32177492862,-40198930308,-49994421916,bm,4132845600,8820319083],p [h,b,g,e,f,c,i,cf,bq,W,bp,cG,cH,bn,dY,M,bB] [84,710826682956,42188021604,26603605728,3293037917988,1680000016800,252368631696,16340313894,77163533766,-28142592084,31986603450,-36516811384,8920576952,11571967680,5296724061,7140651000,1658796300],p [h,B,U,j,b,g,e,f,c,bd,i,cf,bq,W,bp,dZ,bn] [21,1785162750,414699075,1765574687,183003394800,10547005401,6650901432,823259479497,420000004200,2393384378,61326583237,4967865817,16642521411,-1738923960,10645012893,4297048336,2892991920]]
@[reducible] def c9:List FQ.C:=[p [h,d,q,j,be,b,g,e,f,c,I,i,bh,M,bB,e0,cX,ch] [10,bm,bG,bs,bk,bJ,bD,bx,bH,bw,bU,bF,cp,bI,bv,bz,bt,bz],p [h,d,q,j,be,b,g,e,f,c,I,i,bh,e1,ce,N,cY,ch] [10,bm,bG,bs,bk,bJ,bD,bx,bH,bw,bU,bF,cp,bz,bI,bv,bt,bz],p [h,d,q,j,be,b,g,e,f,c,I,i,bh,e2,ce,cZ,cC,ch] [10,bm,bG,bs,bk,bJ,bD,bx,bH,bw,bU,bF,cp,bz,bI,bv,bt,bz],p [h,q,j,be,b,g,e,f,c,bd,i,bh,M,bB,e3,d0,e4,ch] [10,bG,bs,bk,bJ,bD,bx,bH,bw,bm,bF,cp,255397041,bv,594680459,17726780752,bt,bz]]
end _F647_0
private theorem _k0:FQ.allOk 2 _F647_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 5 _F647_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 6 _F647_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 8 _F647_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 14 _F647_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 14 _F647_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 15 _F647_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 16 _F647_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 16 _F647_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 17 _F647_0.c9=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71ScoreCaseP32x60x828p2r0:Rules53 .p 32 ⟨11603378527,801690764,-10210967464,2589478744,2516006888,-5105485232,-1718838845,0,318592034,6996732661,0,20000000200,-1225842646,316709592,85007750,19747575,137761520⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o9:=h.q.he.2;have t0:=h.q.hv.1;have t1:=h.q.hv.2;have t2:=h.q.hc;have t3:=h.q.hL;have t4:=h.q.hi;have t7:=h.q.hX;have w0:=h.cz;have w1:=h.bi;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,q6,q9⟩|⟨q2,q1,q6,q9,y9⟩|⟨q2,q1⟩|⟨q2,q1,q6⟩|⟨q2,q1⟩|⟨q2,q1,q6⟩|⟨q2,q1,q6⟩|⟨q2,q1⟩
  ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j1,j9⟩|⟨q0,q7,j1,j9⟩|⟨q0,q7,j1,j9⟩|⟨q0,q7,j1,j9⟩|⟨q0,q7,j1,j9⟩
   ·exact FQ.g14 _k4 0 t2 w1 w4 w0 re un ez ezr erz q2 q1 q6 q9 q0
   ·rcases step53 r (0) with q3|q3
    ·rcases step53 k (-1) with q4|q4
     ·exact FQ.g14 _k4 1 t2 h.q.he.1 t0 h.q.hr w4 w0 o4 ut ez q2 q1 q6 q9 q4
     ·exact FQ.g14 _k4 2 t2 t4 w1 w0 o4 re un ezr q2 q1 q6 q9 q3 q4
    ·rcases h.vCases with q4|⟨q4,j5,y3,y5,o2,o0⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
      ·exact FQ.g16 _k7 0 t2 w1 w0 o4 ut ay ez erz q2 q1 q6 q9 q7 q3 q4 q8
      ·rcases step53 e (0) with j3|j3
       ·exact FQ.g14 _k4 3 t2 t1 w1 w4 w0 o4 ut q2 q1 q6 q9 q3 q4 j3
       ·exact FQ.g14 _k4 4 t2 t0 w1 w0 o4 ut ez erz q2 q1 q6 q9 q3 j3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      exact FQ.g15 _k6 0 t2 t4 w1 w0 o4 q2 q1 q6 q9 q7 q4 j5 o0 ve vr
   ·exact FQ.g15 _k6 1 t2 w1 w4 w0 o4 ut ez ezr erz q2 q1 q6 q9 q7 j1
   ·exact FQ.g15 _k6 1 t2 w1 w4 w0 o4 ut ez ezr erz q2 q1 q6 q9 q7 j1
   ·exact FQ.g15 _k6 1 t2 w1 w4 w0 o4 ut ez ezr erz q2 q1 q6 q9 q7 j1
   ·exact FQ.g15 _k6 1 t2 w1 w4 w0 o4 ut ez ezr erz q2 q1 q6 q9 q7 j1
   ·exact FQ.g15 _k6 1 t2 w1 w4 w0 o4 ut ez ezr erz q2 q1 q6 q9 q7 j1
  ·exact FQ.g14 _k4 5 t2 t0 w1 w4 un ut ez ezr erz q2 q1 q6 q9 y9
  ·exact FQ.g14 _k4 6 t2 t3 t7 t0 t1 h.q.hr w1 w0 un ut ez erz q2 q1
  ·exact FQ.g14 _k4 7 t2 t3 t7 t0 t1 h.q.hr w1 un ut ez erz q2 q1 q6
  ·exact FQ.g14 _k4 8 t2 t3 t7 t0 t1 h.q.hr w1 w0 un ut ez erz q2 q1
  ·exact FQ.g14 _k4 9 t2 t3 o9 t4 w1 w4 w0 un ut ez kwz q2 q1 q6
  ·exact FQ.g14 _k4 10 t2 t3 t7 o9 t4 w1 w4 un ut ez kwz q2 q1 q6
  ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
   ·exact False.elim (FQ.f6 _k2 0 t0 ez kwz q2 q0)
   ·rcases h.vCases with q3|⟨q3,y0,y6,y1,y8,j8⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with q4|q4
     ·exact FQ.g14 _k4 11 t2 t3 t7 o9 w1 w4 w0 un ut ez kwz q1 q3 q4
     ·rcases h.zeros60 with ⟨q8,j2⟩|⟨q8,j2⟩|⟨q8,j2,j4,y2⟩|⟨q8,j2,j4,y2⟩|⟨q8,j2,j4,y2⟩|⟨q8,j2,j4,y2⟩|⟨q8,j2,j4,y2⟩
      ·exact FQ.g14 _k4 12 t2 t3 t7 o9 w1 w4 w0 uk ez q1 q0 q3 q4 q8
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j3|j3
       ·rcases step53 r (16) with j0|j0
        ·rcases step53 k (-1) with j6|j6
         ·exact FQ.g14 _k4 13 t2 t3 t7 h.q.he.1 t0 t1 w4 w0 o4 ut q1 q0 q4 j6
         ·exact FQ.g14 _k4 14 t2 t3 t7 t4 w1 w0 o4 ut q2 q1 q0 q3 j0 j6
        ·exact FQ.g16 _k7 1 t2 t3 t7 t4 w1 w0 o4 ut ay ez q1 q3 q4 j2 j3 j0
       ·rcases step53 w (0) with j0|j0
        ·exact FQ.g14 _k4 15 t2 t3 t7 t4 w1 w0 o4 ut kwz q1 q0 q3 q4 j0
        ·rcases step53 k (0) with j6|j6
         ·rcases step53 e (0) with y4|y4
          ·exact FQ.g14 _k5 0 t2 t3 t7 t0 t1 w1 w4 w0 o4 ut q2 q1 j0 y4
          ·exact False.elim (FQ.f6 _k2 1 t0 h.b0 w4 ez j0 j6 y4)
         ·exact FQ.g14 _k5 1 t2 t3 t7 o9 t4 w1 w0 o4 ut q2 q1 q3 j0 j6
      ·exact FQ.g15 _k6 2 t2 t3 t7 o9 w1 w4 w0 o4 ut ez q2 q1 q3 j2 j4
      ·exact FQ.g15 _k6 2 t2 t3 t7 o9 w1 w4 w0 o4 ut ez q2 q1 q3 j2 j4
      ·exact FQ.g15 _k6 2 t2 t3 t7 o9 w1 w4 w0 o4 ut ez q2 q1 q3 j2 j4
      ·exact FQ.g15 _k6 2 t2 t3 t7 o9 w1 w4 w0 o4 ut ez q2 q1 q3 j2 j4
      ·exact FQ.g15 _k6 2 t2 t3 t7 o9 w1 w4 w0 o4 ut ez q2 q1 q3 j2 j4
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
     rcases h.neg hz with q4|⟨q4,j5⟩
     ·exact FQ.g14 _k5 2 t2 t3 t7 t4 w1 w0 o4 q2 q1 q3 y1 j8 ve q4
     ·exact FQ.g14 _k5 3 t2 t3 t7 t1 w1 w0 o4 kz q2 q1 q3 j8 ve j5
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.q.hv.2;have t3:=h.q.hL;have t7:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,q6⟩|⟨q2,q1,q6⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·exact FQ.g15 _k6 3 t3 t7 t1 h.q.hK h.bi h.so h.cz un ut uv cm hg ie q1 q0
   ·exact FQ.g16 _k7 2 t3 t7 h.q.hv.1 t1 h.q.ha h.bi h.so h.cz un ut cm hg ie q2 q1 q0
  ·rcases hf with q0|q0
   ·exact FQ.g15 _k6 4 t3 t7 t1 h.bi h.so h.cz un ut uv cm hg ie q1 q6 q0
   ·exact FQ.g16 _k7 3 t3 t7 h.q.hv.1 t1 h.q.ha h.bi h.so h.cz un ut cm hg ie q1 q6 q0
  ·rcases hf with q0|q0
   ·exact FQ.g15 _k6 5 t7 t1 h.bi h.so h.cz un ut uv cm hg ie q2 q1 q6 q0
   ·exact FQ.g16 _k7 4 t7 h.q.he.1 h.bi h.so h.cz un ut av cm hg ie her q2 q1 q6 q0
  ·exact FQ.g15 _k6 6 t3 t7 h.q.hi h.bi h.cz un ut uv cm ie ef gr hw q2 q1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.q.hv.1;have t1:=h.q.hv.2;have t2:=h.q.hc;have w0:=h.cz;have w1:=h.bi;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k9 0 t2 t0 t1 h.q.ha w1 w4 w0 un ut hg ie hk hL hX wax0 wax1 q0
    ·exact FQ.g16 _k7 5 t2 t1 w1 w4 w0 un ut uv hg ie hk hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k9 1 t2 t0 t1 h.q.ha w1 w4 w0 un ut hg ie hk wax0 wax1 wax2 wax3 q0
    ·exact FQ.g16 _k7 6 t2 t1 w1 w4 w0 un ut uv hg ie hk wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k9 2 t2 t0 t1 h.q.ha w1 w4 w0 un ut hg ie hk wax0 wax1 wax2 wax3 q0
    ·exact FQ.g16 _k7 7 t2 t1 w1 w4 w0 un ut uv hg ie hk wax0 wax1 wax2 wax3 q0
   ·exact FQ.g15 _k6 7 t2 h.q.hr w1 w4 w0 re un ut ie hk rv q5 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g17 _k9 3 t0 t1 h.q.ha w1 w4 w0 un ut cm ie hk hL hX lmu q5 y q0
   ·exact FQ.g16 _k7 8 t1 w1 w4 w0 re un ut cm ie hk rv lmu xmu q5 y q0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have t0:=h.q.hv.1;have t1:=h.q.hv.2;have t2:=h.q.hc;have t3:=h.q.hL;have t6:=h.q.ha;have t7:=h.q.hX;have w0:=h.cz;have w1:=h.bi;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,j7⟩|⟨q5,j7⟩|⟨q5,j7⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k3 0 t0 t1 t6 h.b0 w4 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k3 1 t0 t1 t6 h.b0 w4 hg hw high.eq wax0)
   ·exact FQ.g16 _k7 9 t2 t7 t0 t1 w4 w0 un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.g16 _k7 10 t2 t3 t7 t0 t6 w1 w4 w0 un ut hg ie la high.eq wax0 wax1
   ·rcases step53 r (25) with q0|q0
    ·exact FQ.g16 _k7 11 t2 t0 t1 t6 w0 un ut hg ie la high.eq wax0 wax1 wax2 wax3 q0
    ·rcases h.vCases with q3|⟨q3,y0,y6,y1,y8,j8⟩
     ·exact FQ.g15 _k6 8 t2 t1 w1 w4 w0 un ut ie q5 wax0 wax1 wax2 wax3 q0 q3
     ·exact FQ.g16 _k7 12 t2 t1 w1 w4 w0 o4 hg ie high.eq wax0 wax1 wax2 wax3 q3 y0 j8
   ·rcases step53 r (22) with q0|q0
    ·exact FQ.g16 _k7 13 t2 t3 t0 t1 t6 w0 un ut hg ie la high.eq wax0 wax1 wax2 q0
    ·rcases h.vCases with q3|⟨q3,y0,y6,y1,y8,j8⟩
     ·rcases h.highCash64 high with ⟨q4,j5⟩|q4|⟨q4,j5,y3,y5⟩|⟨q4,j5,y3,y5⟩
      ·exact FQ.g16 _k7 14 t2 t3 t1 w1 w4 w0 av ie high.eq q5 wax0 wax1 wax2 q0 q3 q4
      ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
       ·exact FQ.g16 _k7 15 t2 t3 h.q.hi w1 w0 un ut high.eq q5 wax0 wax1 wax2 q0 q3 q4 q8
       ·exact FQ.g16 _k8 0 t2 t3 h.q.hi t0 w1 w0 un ut ie high.eq q5 wax0 wax1 wax2 q4 q8
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
       ·exact False.elim (FQ.f2 _k0 0 ay j5 q8)
       ·rcases step53 k (20) with j3|j3
        ·exact FQ.g15 _k6 9 t2 t3 t0 t1 w4 w0 o4 ut ie q5 wax0 wax1 wax2 q0 j3
        ·rcases step53 r (23) with j0|j0
         ·exact False.elim (FQ.f5 _k1 0 hg high.eq wax0 j5 j3 j0)
         ·exact FQ.g15 _k6 10 t2 t3 w1 w4 w0 o4 ut ie q5 wax0 wax1 wax2 q3 j3 j0
      ·exact FQ.g16 _k8 1 t2 t3 h.q.he.2 h.q.hi t0 w1 w4 w0 o4 ut hg high.eq wax0 wax1 wax2 y3
     ·rcases splitGap53 h.q.hp (by decide) (11) with q4|q4
      ·exact False.elim (FQ.f6 _k2 2 h.q.he.2 hg high.eq wax0 y0 y1 q4)
      ·exact FQ.g16 _k8 2 t2 t3 h.q.hi w1 w0 o4 ie high.eq q5 wax0 wax1 wax2 q3 y0 j8 q4
   ·exact FQ.g15 _k6 11 t2 t7 t1 w1 w0 un ut uv ie high.w2 high.w5 q5 wax0 wax1 wax2
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,q7,j1,j9,o3,o1⟩
     ·exact FQ.g16 _k8 3 t2 t3 t7 t1 w1 w0 un ut ie lm high.eq high.w2 q5 wax0 wax1 q0
     ·exact FQ.g16 _k8 4 t2 t3 t7 t1 w1 w0 o4 ie high.eq high.w2 q5 wax0 wax1 q0 q7 o1
    ·exact FQ.g15 _k6 12 t2 t3 t7 t1 w1 w0 un ut uv ie high.w2 high.w5 q5 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k8 5 t3 t7 t1 w1 w4 w0 un ut ie lm la high.eq high.w2 q5 j7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q5 with q0|⟨q0,q7,j1⟩|q0
   ·exact FQ.g16 _k8 6 t3 t7 t0 t6 w1 w4 w0 un ut ie la high.eq q5 j7 y q0
   ·exact FQ.g16 _k8 7 w1 w4 w0 un ut ie lm la high.eq high.w2 q5 j7 y q0 q7 j1
   ·exact FQ.g15 _k6 13 t3 t7 t1 w1 w0 un ut uv ie high.w2 high.w5 q5 j7 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k8 8 t3 t7 t1 w1 w4 w0 un ut cm ie lm la high.eq high.w2 j7 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71ScoreCaseP32x60x828p2r0
section ProofsLocalP64At128x65
namespace ProximityPrize.SubmissionBinaryLower
namespace _F647_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hq:=m 4 (a (s v3 v4) v7)
def hr:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)
def hs:=a (a (a (a (a (a (a (m 18574273 (s v0 v1)) (m 17506272 v1)) (m (-16441801) v2)) (m 4249050 v3)) (m 9336826 (s v4 v5))) (m (-13585276) v6)) (m (-3914811) (s v7 v5))) (m 1093076 v8)
def ht:=a (a (a (a (a (a (a (m 18672444 (s v0 v1)) (m 17473531 v1)) (m (-16410827) v2)) (m 4325788 v3)) (m 9234599 (s v4 v5))) (m (-13559788) v6)) (m (-3637656) (s v7 v5))) (m 814894 v8)
def hu:=s (s (s hr (m 42 v0)) (k 16)) (m 15 v15)
def hv:=m 2 (k 128)
def hw:=m 3 (k 128)
def hx:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def hy:=s (a (m 3 v6) v2) (m 2 v0)
def hz:=s (a hr (m 15 v6)) (m 42 v0)
def hA:=m 4 (a (s v3 v4) v6)
def hB:=a (s (m 4 v2) (m 3 v0)) v1
def hC:=m (-2) (k 128)
def hD:=s v4 v6
def hE:=m 4 (a (s v3 v4) v5)
def hF:=a (a (a hs (m 16760541 v6)) (m 247170 v9)) (m 1981016 v10)
def hG:=a (a (a ht (m 50 v6)) (m 246707 v9)) (m 2155140 v10)
def hH:=a z0 z1
def hI:=s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)
def hJ:=m 4 (k 128)
def hK:=a v4 v0
def hL:=m 2 v16
def hM:=s v0 v1
def hN:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def D:=T (a (a (a (a (a (a ht (m 246707 v9)) (m 2155140 v10)) (m 1057194 v11)) (m 161487 v12)) (m 243097 v13)) (m 491496 v14)) z0
def d:=L z0 v8
def c:=L z0 v0
def j:=L v1 v0
def b:=L z0 v11
def g:=L z0 v9
def e:=L z0 v10
def U:=L z0 v5
def dS:=L (m 2 v5) hK
def bX:=L (a v6 v5) hK
def b8:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def N:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def ed:=E (a (s v3 v4) v7) z0
def x:=L z0 v12
def bt:=L z0 v13
def fa:=L z0 v14
def dn:=L (k 128) v11
def bu:=L (m 0 (k 128)) v14
def q:=L z0 v2
def be:=L (a v0 v2) z1
def h:=L z0 v1
def dp:=L hB (s (m 2 v3) v6)
def gy:=L (s (m 2 v6) (m 2 v0)) v7
def gD:=L v6 hK
def gM:=E hA (k 128)
def gT:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def i:=L (n (k 128)) v12
def f:=L hC v13
def bV:=L z0 v4
def bm:=L (a (a hI v15) v6) v9
def w:=L (a v2 (m 3 v5)) v15
def b7:=L (a (a v6 v0) v2) z1
def cK:=L v7 hK
def b4:=E hq (k 128)
def b5:=L (m (-3) (k 128)) v14
def cU:=L (a (s hr (m 18 v10)) (m 10 v5)) v9
def en:=L (s (a (s hr (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bb:=L v15 (a (a (m 2 v4) v0) z1)
def bi:=L (a v2 v5) z1
def eo:=L v3 (s v15 (m 2 v7))
def M:=L z0 v6
def r:=L (m 2 v5) v10
def bc:=L v10 z0
def eV:=L (s hu (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def l:=L v6 z1
def ep:=L (s hu (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def bg:=L z0 v15
def dR:=L v6 v4
def cV:=L (a v4 (m 2 v7)) (m 2 v15)
def eW:=L (s hu (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def bP:=L (s hu (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def er:=L v9 (k 539)
def A:=L v2 z0
def es:=L z0 v7
def fM:=L v15 (k 3)
def fN:=L (a (k 3) z1) v15
def fO:=L v7 (n z1)
def bM:=E v2 z1
def ch:=E v15 z1
def z:=L v5 z0
def eX:=E v6 z0
def fP:=L (k 2) v4
def fQ:=L (a (k 539) z1) v9
def et:=L (s hu (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bW:=L v5 z1
def eu:=L (s (m 5 hI) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def cL:=L hv hq
def y:=L (m (-6) (k 128)) v14
def o:=L hB (s (m 2 v3) v7)
def ci:=L v5 (a v3 v0)
def cW:=L z0 (a (a v3 v7) v0)
def ev:=E hq (n (k 128))
def W:=L (n (k 128)) v13
def J:=L hC v14
def hi:=L (a hK v1) z1
def hj:=L z0 (a (a v2 v5) v0)
def hk:=L (m 4 (a (s v2 v3) v5)) hC
def hl:=L (s v3 v4) (m 2 (k 31))
def fR:=L (n v0) v3
def bw:=L (a (m (-6) (k 128)) (m 1 hq)) v14
def hm:=L hq (m 128 (n (k 3)))
def dT:=L (m 2 (a (k 31) z1)) hD
def eY:=L (m 128 (a (n (k 3)) z1)) hq
def cp:=L (k 2) v10
def hn:=L v15 (a z1 (s v15 v16))
def ho:=L (s v15 v16) (m 2 z0)
def fS:=L v7 z0
def cM:=L hq hC
def fT:=L hH v7
def ew:=L (a (s v15 (m 2 v7)) z1) v3
def fU:=L z1 v5
def hp:=L (m 2 v2) (a v3 v0)
def bd:=T (a (a (a (a (a hG (m (-4324166) v15)) (m 1057194 v11)) (m 161487 v12)) (m 243097 v13)) (m 491496 v14)) z0
def cN:=L (s v15 (k 128)) v8
def bQ:=L (k 128) v15
def dU:=L (s (m 2 v15) v0) v4
def B:=T (a (a (a (a (a hG (m (-4324166) v16)) (m 1057194 v11)) (m 161487 v12)) (m 243097 v13)) (m 491496 v14)) z0
def cj:=L (s v16 (k 128)) v8
def b6:=L (k 128) v16
def fV:=L hq z0
def bT:=L (a hL v15) (a v7 v4)
def eH:=L hq (k 128)
def bE:=E hq hv
def eI:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dI:=L (a (k 128) v6) v4
def bO:=E v15 (k 128)
def fW:=L v3 (k 64)
def fX:=L (a (k 64) z1) v3
def dJ:=L (k 3) v15
def cD:=E v16 hv
def cE:=E v8 v16
def bI:=E v16 hw
def bJ:=L hL (m 3 v8)
def f0:=L hJ v16
def ec:=L hJ v8
def fY:=L (k 128) v4
def fZ:=E (m 4 (a hM v2)) hv
def g0:=L (a (m 2 v4) v3) (a v2 v1)
def g1:=E v3 z1
def g2:=L (k 4) (s (m 2 v0) v2)
def g3:=L v1 (k 129)
def ee:=L v1 z1
def g4:=L (a (k 129) z1) v0
def g5:=L hM (m 2 (k 64))
def g6:=L (m 2 (a (k 64) z1)) hD
def f1:=L v16 v4
def f2:=L v7 v4
def f3:=L hw hq
def bk:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def f4:=L v17 (k 128)
def ef:=L (m (-4) (k 128)) v14
def cF:=L (m 4 (s (s (a v15 hL) v7) v4)) v17
def f5:=L v16 (k 128)
def cG:=L (s (m 4 v15) (m 2 hK)) v16
def f6:=L v17 hv
def cH:=L hv v12
def eg:=L (m 1 (k 128)) v14
def f7:=L v16 hv
def f8:=L v17 hw
def eh:=L (k 128) v13
def cf:=L (m 6 (k 128)) v14
def f9:=L v16 hw
def dK:=E v3 (s v4 v7)
def dl:=L hJ v12
def dm:=L hw v13
def g7:=L hB (s (m 2 v3) v4)
def g8:=L hH v4
def ei:=L v0 z0
def g9:=L v3 z0
def ga:=L hH v3
def fb:=L hH v0
def eJ:=L (k 2) v0
def fc:=L hM (m 2 z0)
def gb:=L (m 2 hH) hD
def gc:=L (s v17 (k 128)) v12
def fd:=L (s v17 hv) v13
def fe:=L hv v16
def ff:=L (a hC (m 2 v17)) v14
def eK:=L (m 2 v2) v4
def fg:=L (s v16 (k 128)) v12
def fh:=L (s v16 hv) v13
def fi:=L hv v15
def fj:=L (a hC hL) v14
def dL:=L hB (s (m 2 v3) v5)
def ej:=L (k 128) v7
def eL:=L (a v4 z1) v5
def dM:=E v5 (s (a (m 2 v7) v6) v4)
def gd:=E hE (m 0 (k 128))
def gf:=E hE (m 1 (k 128))
def fk:=E hE hv
def gg:=L v4 (k 127)
def gh:=L (a (k 127) z1) v0
def gi:=L hM (m 2 (k 63))
def eM:=L (a v0 v2) v5
def gj:=L (a v4 z1) v6
def gk:=E hA hv
def gl:=L (m 2 (a (k 63) z1)) (s v4 v5)
def gm:=L (k 3) v6
def bK:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def t:=E v7 (s (a hL v15) v4)
def fl:=E hq hw
def cI:=E hq hJ
def fm:=L v4 (k 102)
def fo:=L (a (k 102) z1) v4
def cJ:=E hq (m 5 (k 128))
def gn:=L hD (m 2 (k 44))
def go:=L (m 2 (a (k 44) z1)) hD
def bl:=G (m 2 (s (m 3 v4) hL)) (a (m 3 (s v15 v0)) v6)
def bv:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bh:=E v16 (k 128)
def fp:=E hq (m 6 (k 128))
def bL:=L (m 7 (k 128)) hq
def eN:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def ek:=L hy hx
def dN:=L (s (s (s hz (k 31)) (m 15 v15)) (m 20 hx)) (m 2 v9)
def gp:=L v9 (k 1013)
def gq:=L (a (k 1013) z1) v9
def dO:=L v3 z1
def fq:=L (k 128) v5
def eO:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def eP:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def eQ:=L v1 z0
def gr:=L v2 (k 85)
def gs:=L (a (k 85) z1) v0
def gu:=L hM (m 2 (k 42))
def gv:=L (m 5 v7) (a (a (s (a (m 4 v16) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def gw:=L (s (s (s hz (k 31)) (m 15 v15)) (m 20 hy)) (m 2 v9)
def dP:=L (m 2 (a (k 42) z1)) hD
def fr:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def fs:=L hN (s (a (m 3 v3) v1) (m 2 v0))
def ft:=E v1 z1
def fu:=E v5 z1
def ba:=L (a v0 v2) v6
def fv:=L hx z0
def gx:=L hy z1
def fw:=L (s (s (a hr (m 35 v6)) (k 25)) (m 21 v0)) v9
def fx:=L (m 8 (k 128)) hq
def fy:=L hq (m 9 (k 128))
def fz:=E hq (m 10 (k 128))
def fA:=L (m 11 (k 128)) hq
def fB:=L hq (m 15 (k 128))
def fC:=L (a v0 v1) z1
def gz:=E v5 hw
def gA:=L (s v2 v3) (m 2 (k 127))
def gB:=L (k 2) v1
def gC:=L (s v1 (m 2 v0)) (m 4 z0)
def el:=E v15 hw
def em:=L (m 2 v15) (m 3 v8)
def bU:=E hq (m 16 (k 128))
def dQ:=L (m 2 (a (k 127) z1)) hD
def gE:=L (m 4 hH) (s v10 (m 2 v5))
def fD:=L v15 z1
def gF:=L v4 (k 256)
def gG:=L (a (k 256) z1) v4
def eR:=E v6 (s (a (m 2 v8) v7) v4)
def gH:=E v8 hw
def gI:=E hA (m 16 (k 128))
def gJ:=L (m 2 (a (k 127) z1)) (s v4 v5)
def gK:=L v7 z1
def gL:=L (k 2) (s (a (m 3 v5) v2) (m 2 v0))
def fE:=L v3 (k 256)
def fF:=L (a (k 256) z1) v3
def gN:=L (a v0 v1) v3
def gO:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def eS:=E v4 (s (a (m 2 v6) v5) v2)
def gP:=L hN z0
def eT:=L (k 2) v15
def gQ:=L v0 (a z1 hM)
def gR:=E v7 hw
def gS:=E hE (m 16 (k 128))
def gU:=L (k 2) v6
def gV:=E v6 hw
def gW:=L (s v2 v3) hv
def gX:=L (m 2 (a (k 128) z1)) hD
def fG:=L (m 17 (k 128)) hq
def bf:=T (a (a (a (a (a (a hs (m 247170 v9)) (m 1981016 v10)) (m 610238 v11)) (m 119114 v12)) (m 291223 v13)) (m 467793 v14)) z0
def fH:=L (s (m 2 v7) (m 2 v0)) v15
def cg:=T (a (a (a (a (a hF (m (-4156834) v15)) (m 610238 v11)) (m 119114 v12)) (m 291223 v13)) (m 467793 v14)) z0
def I:=T (a (a (a (a (a hF (m (-4156834) v16)) (m 610238 v11)) (m 119114 v12)) (m 291223 v13)) (m 467793 v14)) z0
def gY:=L v15 v4
def gZ:=L (a v4 z1) v7
def fI:=L (k 128) v8
def fJ:=E hA hJ
def h0:=L (s v4 v5) (m 2 (k 50))
def h1:=L (m 2 (a (k 50) z1)) (s v4 v5)
def h2:=L hD (m 2 (k 51))
def h3:=L (m 2 (a (k 51) z1)) hD
def h4:=L v4 (k 89)
def eU:=L (a (k 89) z1) v4
def h5:=L v15 z0
def h6:=E hA (m 5 (k 128))
def fK:=L v3 (k 83)
def h7:=L hH v6
def h8:=L hH v15
def h9:=L (a (k 83) z1) v3
def ha:=L hD (m 2 (k 42))
def hb:=L v9 (k 1039)
def hc:=L (a (k 1039) z1) v9
def hd:=L (s v2 v3) (m 2 (k 42))
def he:=E v6 (k 128)
def hf:=L (m 2 (a (k 42) z1)) (s v2 v3)
def fL:=L (k 2) hy
def hg:=L (s (s (s hz (k 21)) (m 15 v15)) (m 20 hx)) (m 2 v9)
def hh:=L (s (s (s hz (k 21)) (m 15 v15)) (m 20 hy)) (m 2 v9)
def V:Int:=2186152
def b0:Int:=1220476
def b1:Int:=238228
def b2:Int:=582446
def b3:Int:=935586
def b9:Int:=246707
def bj:Int:=1629788
def bn:Int:=2114388
def bo:Int:=322974
def bp:Int:=486194
def bq:Int:=494340
def br:Int:=814894
def bs:Int:=982992
def bx:Int:=1474488
def bz:Int:=3171582
def bA:Int:=484461
def bB:Int:=729291
def bC:Int:=24754273
def bD:Int:=3962032
def bF:Int:=2136002
def bG:Int:=2397826
def bH:Int:=6465420
def bN:Int:=740121
def bR:Int:=16790829
def bS:Int:=5596943
def bY:Int:=1057194
def bZ:Int:=161487
def ca:Int:=243097
def cb:Int:=247170
def cc:Int:=491496
def cd:Int:=7401210
def ce:Int:=7963444
def ck:Int:=14744880
def cl:Int:=2444682
def cm:Int:=31715820
def cn:Int:=4844610
def co:Int:=7292910
def cq:=-24429906
def cr:Int:=1198913
def cs:Int:=1458582
def ct:Int:=1480242
def cu:Int:=17378705
def cv:Int:=2155140
def cw:Int:=2467070
def cx:Int:=2948976
def cy:Int:=4310280
def cz:Int:=55969430
def cA:Int:=6343164
def cB:Int:=8148940
def cC:Int:=968922
def cO:=-49508546
def cP:Int:=129142986
def cQ:Int:=21749737
def cR:Int:=406792140
def cS:Int:=64654200
def cT:Int:=8143302
def cX:Int:=10571940
def cY:Int:=10709361
def cZ:Int:=1235850
def d0:Int:=1456115
def d1:Int:=1459983
def d2:Int:=148525638
def d3:Int:=1614870
def d4:Int:=172744362
def d5:Int:=2338965
def d6:Int:=2430970
def d7:Int:=3051190
def d8:Int:=32127000
def d9:Int:=32128083
def da:Int:=3596739
def db:Int:=36644859
def dc:Int:=43047662
def dd:Int:=4366705
def de:Int:=4889364
def df:Int:=4914960
def dg:Int:=5563556
def dh:Int:=595570
def di:Int:=6350530
def dj:Int:=74262819
def dk:Int:=93175596
def dq:=-4596225
def dr:=-4629964
def ds:Int:=11193886
def dt:Int:=12686328
def du:Int:=1747338
def dv:Int:=1937844
def dw:Int:=2806758
def dx:Int:=2917164
def dy:Int:=3661428
def dz:Int:=493414
def dA:Int:=5422015
def dB:Int:=5465380
def dC:Int:=5897952
def dD:Int:=6408006
def dE:Int:=714684
def dF:Int:=7193478
def dG:Int:=737381
def dH:Int:=9778728
def dV:Int:=1193524
def dW:Int:=1325606
def dX:Int:=1483020
def dY:Int:=15924941
def dZ:Int:=16410827
def e0:Int:=2113048
def e1:Int:=22387772
def e2:Int:=25861680
def e3:Int:=27110075
def e4:Int:=28075642
def e5:Int:=34757410
def e6:Int:=40679214
def e7:Int:=4249050
def e8:Int:=4629964
def e9:Int:=7415100
def ea:Int:=80216564
def eb:Int:=92556208
def ey:=-183624176
def ez:Int:=111938860
def eA:Int:=128512332
def eB:Int:=129308400
def eC:Int:=129773640
def eD:Int:=135597380
def eE:Int:=165732924
def eF:Int:=345488724
def eG:Int:=813584280
def eZ:=-148525638
@[reducible] def c0:List FQ.C:=[p [ei,eJ] [1,1]]
@[reducible] def c1:List FQ.C:=[p [ee,g4,g5] [1,1,1],p [ee,eJ,fc] [1,1,1],p [ee,gh,gi] [1,1,1],p [ee,gs,gu] [1,1,1],p [ei,gB,gC] [2,1,1],p [gQ,eJ,fc] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [fY,fZ,g0,g1,g2,g3] [12,1,6,-6,2,10],p [q,h,g7,g8,ei,g9] [4,1,1,1,3,2]]
@[reducible] def c3:List FQ.C:=[p [h,hi,hj,hk,hl] [4,4,4,1,4],p [dO,bV,fq,eO,eP,eQ,gr] [7,6,8,2,3,3,12],p [dO,c,fr,fs,ft,fu] [2,1,1,1,-3,1],p [dO,h,fC,bV,eO,gz,gA] [5,3,3,3,1,-4,6],p [dO,bV,fq,eO,eP,eQ,hd] [19,6,8,2,3,3,12]]
@[reducible] def c4:List FQ.C:=[p [q,be,h,dp,eM,gj,gk,gl] [14,4,2,2,2,6,1,2],p [h,gN,gO,eS,bW,gP] [3,3,1,2,1,2],p [dO,fC,eS,fr,gV,ft,fu,gW] [3,1,-1,1,-2,-5,-1,3],p [q,h,dp,eM,h6,eU,fK,z] [28,4,4,12,-1,4,12,12],p [c,eS,he,eP,fs,eQ,hf,bW] [8,3,6,1,3,4,9,6]]
@[reducible] def c5:List FQ.C:=[p [U,q,be,h,dp,gy,gD,gM,gT] [1,51,43,2,2,1,4,-1,1],p [q,be,M,h,dL,ej,eL,dM,gd] [14,6,1,2,2,2,5,-1,1],p [q,be,M,h,dL,ej,eL,dM,gf] [14,6,1,2,2,2,5,-1,1],p [q,be,M,h,dL,ej,dM,fk,gg] [14,6,6,2,2,12,-6,1,10],p [q,be,h,dL,ej,eL,dM,fk,gm] [14,6,2,2,2,5,-1,1,1],p [q,h,dL,dM,gR,gS,gU,fE,ei] [32,8,8,-4,-8,-1,4,20,24]]
@[reducible] def c6:List FQ.C:=[p [q,h,dp,eR,gH,gI,gJ,gK,gL,fE] [40,16,16,28,56,-11,72,28,24,76],p [bW,q,be,es,h,dp,fI,eR,fJ,h0] [10,14,6,6,2,2,12,-6,1,10],p [q,es,h,dp,fI,eM,eR,fJ,fm,h1] [14,6,2,2,12,6,-6,1,16,6]]
@[reducible] def c7:List FQ.C:=[p [D,d,c,j,b,g,e,U,dS,bX,b8,N,ed,x,bt,fa] [2,bj,8310227,bG,bn,dz,cy,485137,1198,10708749,483939,15926888,-8651576,bo,bp,bs],p [D,d,c,j,g,e,U,dS,bX,b8,N,ed,x,bt,dn,bu] [2,bj,8310227,bG,dz,cy,485137,1198,10708749,483939,15926888,-8651576,bo,bp,bn,bs],p [D,d,i,f,q,j,bW,r,eu,b7,b8,N,cK,b4,dn,bu] [3,cl,bA,bB,7614503,da,14685591,544452,b9,24511744,1988409,14179211,24513541,-5711411,bz,bx],p [D,d,i,l,c,h,o,b,g,r,ci,b7,cW,ev,W,J] [12,dH,dv,72616028,124738988,12320168,26707124,dt,2960484,e2,15439956,90101428,93870440,27703797,dx,dC],p [D,d,i,f,l,c,h,o,g,r,ci,b7,cW,ev,dn,bu] [12,dH,dv,dx,72616028,124738988,12320168,26707124,2960484,e2,15439956,90101428,93870440,27703797,dt,dC],p [D,d,i,f,l,c,fR,j,b,g,e,ci,cW,bw,A,hm] [4,3259576,645948,972388,54239152,15652576,9466004,4795652,4228776,986828,8620560,e1,e1,1965984,65643308,7268615],p [D,d,i,f,l,c,h,o,b,g,bw,dT,A,eY,z,cp] [3,cl,bA,bB,15925091,d8,dd,ce,bz,bN,bx,bC,cu,737107,bR,bH],p [D,d,i,f,c,j,b,g,e,cW,bw,dT,A,eY,z,fS] [4,3259576,645948,972388,69891728,4795652,4228776,986828,8620560,2396,1965984,54239152,65643308,6291173,e1,31853776],p [D,d,i,f,l,q,h,o,b,g,e,b7,cM,bw,z,fT] [4,3259576,645948,972388,47566606,49512334,22325122,27120774,4228776,986828,8620560,6672546,7268615,1965984,e1,49508546],p [D,d,i,f,l,c,j,b,g,ci,cM,bw,dT,A,fU,cp] [1,br,bZ,ca,7962845,9510087,cr,bY,b9,ce,417918,cc,bS,dZ,2366501,cv],p [D,d,i,f,c,j,b,g,e,hp,cM,bw,dT,bM,z,eX] [1,br,bZ,ca,9510087,cr,bY,b9,cv,ce,417918,cc,bS,483939,bS,7962845],p [bf,d,c,j,o,b,g,e,U,bX,b8,N,ed,x,bt,fa] [2,V,7955471,2135402,600,b0,bq,bD,115279,10729951,114679,16325922,-8496900,b1,b2,b3],p [bf,d,c,j,o,g,e,U,bX,b8,N,ed,x,bt,dn,bu] [2,V,7955471,2135402,600,bq,bD,115279,10729951,114679,16325922,-8496900,b1,b2,b0,b3],p [bf,d,i,f,q,j,bW,r,eu,b7,b8,N,cK,b4,dn,bu] [2,V,b1,b2,4714624,bF,10892306,7312,164780,16742878,957230,9470444,16744078,-3772325,b0,b3],p [bf,d,i,f,q,j,b,bW,r,eu,b7,b8,N,cK,cL,y] [2,V,b1,b2,4714624,bF,b0,10892306,7312,164780,16742878,957230,9470444,16744078,3772325,b3],p [bf,d,i,l,c,h,o,b,g,r,ci,b7,cW,ev,W,J] [2,V,b1,12163958,20514136,2333250,4469252,b0,bq,bD,2919966,15006594,15313282,4668413,b2,b3],p [bf,d,i,f,l,c,h,o,g,r,ci,b7,cW,ev,dn,bu] [2,V,b1,b2,12163958,20514136,2333250,4469252,bq,bD,2919966,15006594,15313282,4668413,b0,b3],p [bf,d,i,f,l,c,h,o,b,g,r,ci,b7,cW,cM,bw] [2,V,b1,b2,12163958,20514136,2333250,4469252,b0,bq,bD,2919966,15006594,15313282,3732827,b3]]
@[reducible] def c8:List FQ.C:=[p [D,d,i,f,q,bV,j,b,bm,w,b7,b8,N,cK,b4,b5,cU] [1,br,bZ,ca,6849398,1583054,cr,bY,126977,725627,3133724,1111381,8589056,8081912,-2532701,cc,119730],p [D,d,i,f,q,bV,j,b,w,b7,b8,N,cK,b4,b5,en,cU] [3,cl,bA,bB,18516562,939852,da,bz,3700605,12448620,1048557,24751352,28309000,-8106011,bx,126977,359190],p [D,d,i,f,c,j,b,bb,e,U,bi,b7,b8,b4,b5,en,eo] [3,cl,bA,bB,24540905,da,bz,34992147,bH,2385442,397033,30056210,9389619,-15384599,bx,b9,38692752],p [D,d,i,f,M,c,q,bV,j,b,bb,r,N,b4,b5,bc,eV] [2,bj,bo,bp,4843267,1257270,23702822,dW,bG,bn,cw,bS,30729308,dr,bs,1286663,b9],p [D,d,i,f,l,c,q,j,b,bb,e,U,b8,N,b4,b5,ep] [2,bj,bo,bp,3699407,6191410,11551614,bG,bn,cd,cy,ds,ds,10992748,dr,bs,b9],p [D,d,i,f,q,bg,j,b,dR,r,bX,N,b4,b5,bc,cV,eW] [2,bj,bo,bp,13839334,2396,bG,bn,1300673,4969506,1254874,23330494,dr,bs,659226,3699407,b9],p [D,d,i,f,j,b,bb,r,b7,b4,b5,bc,bP,er,A,es,fM] [174,141791556,28098738,42298878,208610862,183951756,3120003709,486934041,2116871857,-673234288,85520304,111939681,48506251,54085484,738612041,1524735804,760496371],p [D,d,i,f,l,c,j,b,bb,r,N,b4,b5,bc,bP,A,fN] [2,bj,bo,bp,24761573,594467,bG,bn,22866433,bS,1124468,dr,bs,1286663,b9,30572718,3129873],p [D,d,i,f,l,j,b,bb,e,r,bX,b7,b4,b5,bP,A,fO] [2,bj,bo,bp,15966421,bG,bn,19736560,2405444,1904836,7384214,2535406,dr,bs,b9,30286248,1124468],p [D,d,i,f,c,j,b,e,b4,b5,bP,er,bM,ch,z,eX,fP] [15,12223410,2422305,3646455,178486803,17983695,15857910,32327100,-36130315,7372440,1990861,281117,246162405,159268880,83954145,193442515,362674685],p [D,d,i,f,c,q,j,b,bb,e,U,b8,N,b4,b5,bP,fQ] [75,61117050,12111525,18232275,713219387,803150185,89918475,79289550,47920,161635500,419746765,419758745,597222360,-81114515,36862200,599,18501827],p [D,d,i,f,l,c,j,b,bb,e,U,b7,b8,N,b4,b5,et] [2,bj,bo,bp,5382741,9442216,bG,bn,17269490,cy,dW,8184946,6259746,6058608,dr,bs,b9],p [D,d,i,f,q,bV,j,b,bm,w,b7,b8,N,cK,cL,y,cU] [1,br,bZ,ca,6849398,1583054,cr,bY,126977,725627,3133724,1111381,8589056,8081912,2532701,cc,119730],p [D,d,i,f,c,j,b,bb,r,bi,eu,b7,b8,cL,y,bc,eo] [6,de,cC,cs,28358422,dF,cA,77385504,9209787,13129416,dz,77381910,3976818,30769198,cx,8120883,77385504],p [D,d,i,f,M,c,q,bV,j,b,bb,r,N,cL,y,bc,eV] [2,bj,bo,bp,4843267,1257270,23702822,dW,bG,bn,cw,bS,30729308,e8,bs,1286663,b9],p [D,d,i,f,l,c,q,j,b,bb,e,U,b8,N,cL,y,ep] [2,bj,bo,bp,3699407,6191410,11551614,bG,bn,cd,cy,ds,ds,10992748,e8,bs,b9],p [D,d,i,f,q,bg,j,b,dR,r,bX,N,cL,y,bc,cV,eW] [2,bj,bo,bp,13839334,2396,bG,bn,1300673,4969506,1254874,23330494,e8,bs,659226,3699407,b9],p [D,d,i,f,l,c,j,b,bb,e,U,b7,b8,N,cL,y,bP] [2,bj,bo,bp,448601,21777566,bG,bn,19736560,cy,dW,18053226,6259746,1124468,e8,bs,b9],p [D,d,i,f,l,c,j,b,bb,e,U,b7,b8,N,cL,y,et] [2,bj,bo,bp,5382741,9442216,bG,bn,17269490,cy,dW,8184946,6259746,6058608,e8,bs,b9],p [D,d,i,f,l,c,h,o,b,e,bm,cM,bw,A,z,ew,cV] [12,dH,dv,dx,159756972,4167672,28321928,42708884,dt,e2,2960484,47793653,dC,26094388,67163316,204941980,103951232],p [D,d,i,f,l,c,h,o,b,e,cM,bw,A,z,ew,cV,ep] [12,dH,dv,dx,155316246,51535416,22400960,36787916,dt,e2,47793653,dC,49778260,67163316,252309724,103951232,ct],p [D,d,i,f,l,c,h,o,b,e,cM,bw,A,z,ew,cV,bP] [2,bj,bo,bp,25886041,6122166,4555850,6953676,bn,cy,9404733,bs,5006950,ds,46163404,13213422,b9],p [D,d,i,f,l,c,h,o,b,e,cM,bw,A,z,ew,cV,et] [12,dH,dv,dx,155316246,21930576,32269240,46656196,dt,e2,57661933,dC,10305140,67163316,272046284,84214672,ct],p [bd,i,f,l,c,fR,h,o,b,g,e,U,bi,cN,bQ,bw,dU] [1,bZ,ca,13559738,3440385,2948428,472759,1671672,bY,b9,cv,4127196,9724139,br,11027958,cc,7268615],p [bd,i,f,l,c,h,o,b,g,e,U,bi,cN,bQ,eH,y,dU] [3,bA,bB,e6,7372727,dd,ce,bz,bN,bH,587876,cu,cl,38980730,dG,bx,bC],p [bd,f,l,c,h,o,b,g,e,U,bi,cN,bQ,bE,x,y,dU] [3,bB,e6,7372727,dd,ce,bz,bN,bH,587876,cu,cl,38980730,dG,bA,bx,bC],p [bd,d,f,c,h,b,g,e,eI,dI,bE,x,y,A,bO,z,fW] [4,3259576,972388,10987416,11129938,4228776,986828,8620560,15925590,38313362,-4325139,645948,1965984,1940948,17296664,e1,31848584],p [bd,d,f,l,c,j,b,g,e,dI,bE,x,y,A,bO,z,fX] [1,br,ca,7962795,17473531,cr,bY,b9,cv,bS,909414,bZ,cc,dZ,4324166,bS,ce],p [bd,d,f,l,c,h,o,b,g,e,bE,x,y,bM,z,bO,g6] [3,cl,bB,dY,d8,dd,ce,bz,bN,bH,dG,bA,bx,cu,bR,12972498,bC],p [bd,d,c,j,b,g,dR,r,ci,bX,dK,bO,dl,dm,cf,A,fS] [1,br,16186868,cr,bY,b9,12273724,cv,649,1286014,-4325139,4324166,bZ,ca,cc,dZ,7962795],p [bd,d,l,c,j,b,g,e,dK,bO,dl,dm,cf,A,fT,z,ga] [1,br,13559738,17473531,cr,bY,b9,cv,9234599,4324166,bZ,ca,cc,dZ,bS,bS,13560387],p [bd,d,l,h,o,b,g,e,dR,bk,bO,dl,dm,cf,A,z,fb] [3,cl,dY,2891943,6488682,bz,bN,bH,bC,1474762,12972498,bA,bB,bx,cu,bR,d8]]
@[reducible] def c9:List FQ.C:=[p [bd,d,l,c,j,b,g,ci,dS,dK,bO,dl,dm,cf,A,fU,cp] [1,br,13559738,3913144,cr,bY,b9,ce,bS,3637656,4324166,bZ,ca,cc,dZ,13560387,cv],p [bd,d,l,c,h,o,b,g,e,bk,bO,dl,dm,cf,bM,z,gb] [3,cl,dY,d8,2891943,6488682,bz,bN,bH,1474762,12972498,bA,bB,bx,cu,bR,bC],p [bd,d,l,c,h,o,b,g,e,bO,cI,x,W,J,fo,z,A] [3,cl,e6,d8,dd,ce,bz,bN,bH,12972498,dG,bA,bB,bx,bC,bR,cu],p [bd,l,c,h,o,b,g,el,em,J,bU,x,W,dQ,A,z,gE] [3,dY,d8,dd,ce,bz,bN,11342710,br,bx,dG,bA,bB,bC,cu,3859989,bH],p [bd,c,q,j,b,g,e,bv,el,em,J,bU,x,W,dQ,z,gF] [3,28530261,46328847,da,bz,bN,bH,23890332,11342710,br,bx,-3244341,bA,bB,e6,bR,47778717],p [bd,l,c,j,b,g,e,el,em,J,bU,x,W,dQ,A,z,fF] [3,23888385,52420593,da,bz,bN,bH,11342710,br,bx,2728242,bA,bB,bR,49232481,bR,23890332],p [bd,l,h,o,b,g,e,el,em,J,bU,x,W,dQ,A,z,fb] [3,dY,dd,ce,bz,bN,bH,11342710,br,bx,dG,bA,bB,bC,cu,bR,d8],p [bf,d,i,f,q,bV,j,b,bm,b7,b8,N,fH,cK,b4,b5,cU] [18,19675368,2144052,5242014,111547816,33956967,19224018,10984284,2468044,56823454,38893055,136445335,12373124,134235403,-43866973,8420274,1981016],p [bf,d,i,f,q,bV,j,b,b7,b8,N,fH,cK,b4,b5,en,cU] [54,59026104,6432156,15726042,265538216,42637845,57672054,32952852,229703418,116679165,345166861,66735900,466875353,-141473095,25260822,2468044,5943048],p [bf,d,i,f,c,j,b,bb,e,U,bi,b7,b8,b4,b5,en,eo] [4,4372304,476456,1164892,32782408,4272004,2440952,47485644,7924064,3187100,1272640,40892044,11801260,-20651911,1871172,329560,52429044],p [bf,d,i,f,M,c,q,bV,j,b,bb,r,N,b4,b5,bc,eV] [2,V,b1,b2,5223220,888582,24488842,957230,bF,b0,2471700,dA,31157922,dq,b3,d1,cb],p [bf,d,i,f,l,c,q,j,b,bb,e,U,b8,N,b4,b5,ep] [2,V,b1,b2,3706350,5831982,11573102,bF,b0,e9,bD,10844030,10844030,11384322,dq,b3,cb],p [bf,d,i,f,q,bg,j,b,dR,r,bX,N,b4,b5,bc,cV,eW] [2,V,b1,b2,14606842,2400,bF,b0,1303298,4978924,886182,23745222,dq,b3,1016892,3706350,cb],p [bf,d,i,f,j,b,bb,r,b7,b4,b5,bc,bP,er,A,es,fM] [174,190195224,20725836,50672802,185832174,106181412,3125860012,471715305,2120851924,-670805875,81395982,127018521,48597220,54186860,740021450,1495321386,761917588],p [bf,d,i,f,l,c,j,b,bb,r,N,b4,b5,bc,bP,A,fN] [2,V,b1,b2,24437180,409967,bF,b0,22723915,dA,1497522,dq,b3,d1,cb,29888558,2950315],p [bf,d,i,f,l,j,b,bb,e,r,bX,b7,b4,b5,bP,A,fO] [2,V,b1,b2,15996202,bF,b0,19773600,2239093,1722939,7398152,2540348,dq,b3,cb,30343254,1497522],p [bf,d,i,f,c,j,b,e,b4,b5,bP,er,bM,ch,z,eX,fP] [20,21861520,2382280,5824460,235831386,21360020,12204760,39620320,-48458120,9355860,2721287,499174,328836020,217702960,108440300,258099085,489420480],p [bf,d,i,f,c,q,j,b,bb,e,U,b8,N,b4,b5,bP,fQ] [2,V,b1,b2,18683830,21457342,bF,b0,1280,bD,10843390,10843710,16326762,-2124685,b3,16,494308],p [bf,d,i,f,l,c,j,b,bb,e,U,b7,b8,N,b4,b5,et] [2,V,b1,b2,5392652,9089080,bF,b0,17301900,bD,957230,8200498,5900630,6440922,dq,b3,cb],p [cg,i,f,c,be,h,o,b,g,e,r,ci,cN,bQ,ba,bw,dU] [2,b1,b2,22424006,10183960,1951276,4087278,b0,bq,572961,3389071,4065888,V,23735100,di,b3,14931308],p [cg,i,f,c,h,o,b,g,r,bi,cN,bQ,ba,gY,dI,eH,y] [1,119114,291223,14507082,1653286,2721287,610238,cb,1981016,d1,1093076,4158139,4096670,7221897,921405,298381,467793],p [cg,f,c,be,h,o,b,g,r,bi,cN,bQ,ba,bE,x,y,dU] [1,291223,6363780,921405,1653286,2721287,610238,cb,1981016,d1,1093076,13222846,3175265,298381,119114,467793,cT],p [cg,d,M,c,h,o,b,g,e,U,dS,bk,eK,bO,dl,dm,cf] [2,V,di,10090873,e0,e7,b0,bq,bD,10615872,10729951,dV,5556653,8313668,b1,b2,b3],p [cg,d,M,c,h,o,b,g,e,bO,cI,x,W,J,A,z,h3] [1,1093076,11318567,10410412,1653286,2721287,610238,cb,1981016,4156834,298381,119114,291223,467793,5556653,dA,cT],p [cg,d,i,q,h,o,b,g,e,bO,cJ,bt,bu,eU,z,fK,h7] [3,3279228,357342,24971689,15370270,18574273,1830714,741510,5943048,12470502,-1707460,873669,1403379,34840318,16266045,31231236,9525795]]
@[reducible] def c10:List FQ.C:=[p [D,d,i,f,c,h,o,b,g,e,hn,bw,dT,A,eY,z,eo,ho] [20,16297880,3229740,4861940,277880364,7877912,31856172,21143880,4934140,43102800,63700364,9829920,271195760,200791852,31455865,ez,63700364,63700364],p [B,i,f,l,c,q,bg,h,o,b,g,e,w,cj,b6,fV,bw,bT] [30,cn,co,cR,d4,ea,eb,dk,cP,cm,cd,cS,cz,24446820,191773116,17383203,ck,d2],p [B,i,f,l,c,q,bg,h,o,b,g,e,w,cj,b6,eH,y,bT] [30,cn,co,cR,d4,ea,eb,dk,cP,cm,cd,cS,cz,24446820,191773116,d9,ck,d2],p [B,d,f,l,c,h,b,g,bW,b6,eI,bE,x,y,bT,A,cp,dJ] [2,bj,bp,20969810,12746224,3751840,bn,dz,ds,8695220,6149666,911939,bo,bs,8671776,8222990,cy,8671776],p [B,f,l,c,q,bg,h,o,b,g,e,w,bE,x,y,bT,cD,cE] [30,co,cR,d4,ea,eb,dk,cP,cm,cd,cS,cz,d9,cn,ck,d2,-191773116,-24446820],p [B,f,l,c,q,bg,h,o,b,g,e,w,bE,x,y,bT,bI,bJ] [30,co,cR,d4,ea,eb,dk,cP,cm,cd,cS,cz,d9,cn,ck,d2,ey,cB],p [B,f,l,c,q,bg,h,o,b,g,e,w,bE,x,y,bT,f0,ec] [30,co,cR,d4,ea,eb,dk,cP,cm,cd,cS,cz,d9,cn,ck,d2,167326296,24446820],p [B,f,l,c,h,o,b,g,e,bE,x,y,bT,bM,ch,z,cD,cE] [10,d6,eD,57581454,31058532,dc,cX,cw,21551400,cY,d3,df,49508546,-8082378,cO,cz,-63924372,-8148940],p [B,f,l,c,h,o,b,g,e,bE,x,y,bT,bM,ch,z,bI,bJ] [30,co,cR,d4,dk,cP,cm,cd,cS,d9,cn,ck,d2,-24247134,eZ,167908290,ey,cB],p [B,f,l,c,h,o,b,g,e,bE,x,y,bT,bM,ch,z,f0,ec] [10,d6,eD,57581454,31058532,dc,cX,cw,21551400,cY,d3,df,49508546,-8082378,cO,cz,55775432,cB],p [B,i,f,l,c,be,j,b,e,bm,bi,w,cj,f1,dI,f2,f3,y] [1,bZ,ca,12212188,21132912,11307298,cr,bY,cv,b9,4856822,b9,br,3509272,1100843,10923928,1574861,cc],p [bd,d,l,c,h,o,b,g,e,U,bi,bQ,bk,x,W,f5,ef,cG] [6,de,81358428,14745454,5783886,12977364,cA,ct,12930840,1175752,e5,73072096,2949524,cC,cs,bC,cx,bC],p [bd,d,l,c,h,o,b,g,e,U,bi,bQ,bk,f7,cH,bt,eg,cG] [6,de,81358428,14745454,5783886,12977364,cA,ct,12930840,1175752,e5,73072096,2949524,bC,cC,cs,cx,bC],p [bd,d,l,c,h,o,b,g,e,U,bi,bQ,bk,f9,cH,eh,cf,cG] [6,de,81358428,14745454,5783886,12977364,cA,ct,12930840,1175752,e5,73072096,2949524,bC,cC,cs,cx,bC],p [bd,l,c,h,o,b,g,e,r,bX,cN,dK,eK,fg,fh,fi,fj,cG] [12,131758998,64248318,17466820,31853776,dt,2960484,7758951,18102729,30957858,dH,11798096,e5,dv,dx,24492384,dC,16650912],p [B,d,i,f,l,c,q,h,b,g,e,r,w,b6,bK,t,fl,b5] [10,cB,d3,d6,92549718,14533792,14543262,74106194,cX,cw,3258011,18293389,6460884,55775432,dc,cO,cY,df],p [B,d,l,q,h,b,g,e,r,w,b6,bK,t,cI,x,W,J,fm] [2,bj,17783254,7268790,16274618,bn,dz,2831671,1478609,2745556,15515224,9336222,-12081778,2505217,bo,bp,bs,3633448],p [B,d,l,c,h,o,b,g,e,b6,t,cI,x,W,J,z,bM,ch] [10,cB,eD,57581454,31058532,dc,cX,cw,21551400,55775432,cO,cY,d3,d6,df,cz,-8082378,cO],p [B,d,l,c,q,h,o,b,g,bW,b6,t,cI,x,W,J,cp,dJ] [10,cB,eD,57581454,8082378,31058532,dc,cX,cw,cz,55775432,cO,cY,d3,d6,df,21551400,49508546],p [B,d,i,l,q,h,o,b,g,e,U,w,b6,t,cJ,bt,bu,gn] [1,br,bZ,23156647,19194765,5025235,6224148,bY,b9,cv,26530057,10709000,17093834,-10709000,2030627,ca,cc,9596909],p [B,d,i,l,c,h,o,b,g,e,U,w,b6,t,cJ,bt,bu,go] [14,11408516,2260818,132245408,115168590,31963760,48748542,14800716,3453898,30171960,25915028,e5,8976496,-34757410,9234013,3403358,6880944,57590924],p [B,d,f,l,be,j,b,e,bm,r,w,bl,t,bv,bh,fp,x,bu] [6,de,cs,63875906,9964538,dF,cA,3422355,ct,9508485,4854896,16002280,44632186,20911382,51200248,-9449166,cC,cx],p [B,d,i,f,l,be,j,b,bm,bi,w,bl,t,bv,bh,bL,y,cU] [9,7334046,1453383,2187873,73128374,28652542,10790217,9514746,1142793,18657780,6979669,42378625,126686849,23351863,122776692,22794309,4423464,1077570],p [B,d,i,f,q,be,j,b,r,t,bh,bL,y,bc,eN,ek,dN,gp] [6,de,cC,cs,557123298,563033350,dF,cA,bR,311250282,648445560,121432662,cx,3859989,103751392,92554910,11494398,21508554],p [B,d,i,f,j,b,e,U,w,bl,t,bv,bh,bL,y,ek,dN,gq] [1051,856453594,169722837,255494947,1260057563,1111110894,2265052140,9753094162,5211827085,44976766,2690600809,1233199539,9745993020,1800944457,516562296,7103153936,66434366,126420325],p [B,d,i,f,l,c,j,b,r,bl,gv,bh,bL,y,bc,gw,A,dP] [30,24446820,cn,co,246033128,18859050,35967390,cm,83954145,12335350,92187924,449135276,69449460,ck,19299945,3700605,566336910,112072014],p [B,d,i,f,be,j,b,r,ba,bl,t,bh,bL,y,bc,fv,gx,fw] [2,bj,bo,bp,12986278,bG,bn,bS,19227752,18528050,51791474,38119080,7097034,bs,1286663,6259746,607624,dz],p [B,d,i,f,l,be,j,b,e,bm,r,w,bl,t,bv,bh,y,fx] [6,de,cC,cs,63875906,9964538,dF,cA,3422355,ct,9508485,4854896,16002280,44632186,20911382,51200248,cx,9449166],p [B,i,f,l,c,q,h,b,g,e,r,w,bK,t,cD,cE,J,fy] [10,d3,d6,92549718,14533792,14543262,74106194,cX,cw,3258011,18293389,6460884,dc,cO,-63924372,-8148940,df,cY],p [B,f,l,c,q,h,b,g,e,r,w,bK,t,cD,cE,J,fz,x] [10,d6,92549718,14533792,14543262,74106194,cX,cw,3258011,18293389,6460884,dc,cO,-63924372,-8148940,df,cY,d3],p [B,i,f,l,be,j,b,e,bm,r,w,bl,t,bv,cD,cE,J,fA] [6,cC,cs,63875906,9964538,dF,cA,3422355,ct,9508485,4854896,16002280,44632186,20911382,46310884,-4889364,cx,9449166],p [B,i,f,l,c,q,h,b,g,e,r,w,bK,t,bI,bJ,J,fB] [30,cn,co,277649154,43601376,43629786,222318582,cm,cd,9774033,54880167,19382652,cP,eZ,ey,cB,ck,d9]]
@[reducible] def c11:List FQ.C:=[p [B,c,h,o,b,g,t,bI,bJ,J,bU,x,W,dQ,A,z,fD,cp] [30,416819646,11817168,47784558,cm,cd,95549646,304526392,cB,ck,-8551131,cn,co,cR,301186578,167908290,95549646,cS],p [B,l,c,j,b,g,e,t,bI,bJ,J,bU,x,W,A,z,fD,gG] [3,e6,52420593,da,bz,bN,bH,23890332,59123374,br,bx,-3244341,bA,bB,49232481,bR,23890332,64571493],p [B,c,j,o,b,g,e,t,bI,bJ,J,bU,x,W,A,z,eT,ek] [15,51601551,14431023,3552672,15857910,3700605,32327100,7095609,70904768,4074470,7372440,-14445369,2422305,3646455,130253682,83954145,94602426,101698035],p [B,l,c,j,b,g,e,t,bI,bJ,J,bU,x,W,A,z,eT,fF] [24,325433712,419364744,28773912,25372656,5920968,51723360,-67163316,-43584952,6519152,11795904,38616765,3875688,5834328,393859848,134326632,67163316,258285972],p [B,l,c,q,h,o,b,g,bW,t,bI,bJ,J,bU,x,W,cp,dJ] [30,cR,d4,24247134,dk,cP,cm,cd,167908290,eZ,ey,cB,ck,d9,cn,co,cS,d2],p [B,c,j,b,e,bm,ba,t,bI,bJ,J,bU,x,W,bM,ch,z,gX] [3,68911662,da,bz,bH,bN,39434820,32771784,76886278,br,bx,-4724583,bA,bB,9797661,32031663,bR,79373913],p [B,i,f,l,be,j,b,e,bm,r,w,bl,t,bv,bI,bJ,J,fG] [6,cC,cs,63875906,9964538,dF,cA,3422355,ct,9508485,4854896,16002280,44632186,20911382,47940672,bj,cx,9449166],p [B,i,f,l,c,h,b,g,e,r,w,cj,bl,bK,t,bv,ec,J] [7,1130409,1701679,73325880,38705539,21888125,7400358,1726949,4462097,10623883,5976945,938812,6452028,15140258,-1761119,12084453,4765446,3440472],p [I,i,f,M,c,q,bg,h,o,b,g,e,w,cj,b6,fV,bw,bT] [15,1786710,4368345,47628975,82866462,41479904,46179643,49229196,65249211,9153570,3707550,29715240,e3,16396140,100623066,9673773,7016895,73289718],p [I,f,M,c,bg,h,b,g,e,U,w,cj,b6,eI,bE,x,y,bT] [7,2038561,43976592,43020963,1758262,14273730,4271666,1730190,13867112,46326872,28093659,7651532,38257536,cQ,3439031,833798,3274551,29851921],p [I,i,f,c,be,j,b,bm,r,bi,w,cj,ba,f1,dI,f2,f3,y] [2,b1,b2,50640320,21368292,bF,b0,bq,bD,1436946,bq,V,9584024,6127516,2739154,22259802,3113205,b3],p [cg,d,c,h,o,b,g,e,r,bi,bQ,ba,bk,x,W,f5,ef,cG] [2,V,10884750,e0,e7,b0,bq,921405,3040627,4762776,24259540,di,dV,b1,b2,cT,b3,cT],p [cg,d,c,h,o,b,g,e,r,bi,bQ,ba,bk,f7,cH,bt,eg,cG] [2,V,10884750,e0,e7,b0,bq,921405,3040627,4762776,24259540,di,dV,cT,b1,b2,b3,cT],p [cg,d,c,h,o,b,g,e,r,bi,bQ,ba,bk,f9,cH,eh,cf,cG] [2,V,10884750,e0,e7,b0,bq,921405,3040627,4762776,24259540,di,dV,cT,b1,b2,b3,cT],p [cg,M,c,h,o,b,g,e,dS,cN,ba,bk,eK,fg,fh,fi,fj,cG] [2,6199018,10166629,e0,e7,b0,bq,bD,dA,V,151512,dV,5480897,b1,b2,4639868,b3,2691846],p [I,d,f,q,h,o,b,g,r,w,b6,ba,bK,gZ,t,bE,x,y] [2,V,b2,44137557,24062229,2801153,b0,bq,bD,973322,17030054,18049069,11698539,14499493,-12671861,5125321,b1,b3],p [I,d,i,f,M,c,q,h,b,g,e,r,w,b6,bK,t,fl,b5] [5,dB,dh,d0,37626062,5872417,7470112,38159469,d7,cZ,370296,9534784,2680169,e4,cQ,cq,dg,d5],p [I,d,c,h,b,g,e,b6,bK,t,cI,x,W,J,fo,A,z,h2] [4,4372304,8986204,28383440,2440952,988680,7924064,16028108,16327722,-16327722,3914811,476456,1164892,1871172,34389120,456316,21688060,29028782],p [I,d,M,c,q,h,o,b,g,bW,b6,t,cI,x,W,J,cp,dJ] [5,dB,15876325,27622154,4789943,16409732,cQ,d7,cZ,e3,e4,cq,dg,dh,d0,d5,9905080,24429906],p [I,d,c,h,o,b,g,e,b6,ba,t,cI,x,W,J,bM,ch,z] [5,dB,43498479,16409732,cQ,d7,cZ,9905080,e4,15876325,cq,dg,dh,d0,d5,-20666268,cq,e3],p [I,d,i,q,h,o,b,g,e,U,w,b6,ba,t,cJ,bt,bu,h4] [2,V,b1,58637050,12363690,14499692,b0,bq,bD,70670032,27171354,46029040,di,-27171354,5125321,b2,b3,28998986],p [I,d,i,M,c,j,b,g,e,t,bh,cJ,bt,bu,eU,A,z,h5] [2,V,b1,di,35012544,bF,b0,bq,bD,16327722,40969112,-2124525,b2,b3,43499474,32883602,10844030,16327722],p [I,d,i,M,c,j,b,g,e,b6,t,cJ,bt,bu,A,z,h8,h9] [8,8744608,952912,25402120,140050176,8544008,4881904,1977360,15848128,10121448,-21688060,13251637,2329784,3742344,131534408,43376120,21688060,86998948],p [I,d,i,M,c,q,h,o,b,g,bW,b6,t,cJ,bt,bu,cp,dJ] [5,dB,dh,15876325,27622154,4789943,16409732,cQ,d7,cZ,e3,e4,cq,dg,d0,d5,9905080,24429906],p [I,d,i,c,h,o,b,g,e,b6,ba,t,cJ,bt,bu,bM,ch,z] [5,dB,dh,43498479,16409732,cQ,d7,cZ,9905080,e4,15876325,cq,dg,d0,d5,-20666268,cq,e3],p [I,d,f,M,j,b,e,bm,r,w,ba,bl,t,bv,bh,fp,x,bu] [6,6558456,du,26212348,dD,dy,2081493,dX,9804603,4307628,10540002,16217740,45828612,20950794,51727268,-9339615,dE,dw],p [I,d,i,f,c,j,b,bm,bi,w,ba,bl,t,bv,bh,bL,y,cU] [486,531234936,57889404,141534378,2568928788,519048486,296575668,66637188,184758384,638488862,4407576560,2530323422,7286555752,689972870,6472039140,1184408271,227347398,53487432],p [I,d,i,f,l,q,be,bg,j,b,r,bv,bh,bL,y,bc,dN,ha] [2,V,b1,b2,18906762,73557604,1583118,2471700,bF,b0,dA,26214522,8313668,4596225,b3,d1,cb,25257292],p [I,d,i,f,j,b,r,ba,t,bh,bL,y,bc,eN,dN,dP,A,hb] [62,67770712,7385068,18055826,66216062,37834756,168082465,10960320,905668491,2069060690,326895795,29003166,45259473,644632971,26103552,458726861,1008431342,36882564],p [I,d,i,f,M,c,j,b,r,t,bh,bL,y,bc,eN,dP,A,hc] [2,V,b1,b2,17194560,35012544,bF,b0,dA,8163861,24641390,2124525,b3,d1,8163861,19007891,32883602,bq],p [I,d,i,f,c,j,b,e,ba,t,bh,bL,y,dN,dP,bM,ch,z] [2,V,b1,b2,84368208,bF,b0,bD,59736804,26214522,60742712,4596225,b3,cb,53386274,-26853202,23742822,10844030],p [I,d,i,f,c,j,b,r,t,bh,bL,y,bc,fL,A,eT,ek,hg] [18,19675368,2144052,5242014,153013268,19224018,10984284,48798135,75771876,226366764,41366025,8420274,13139847,125824138,261617734,106632246,160158822,2224530]]
@[reducible] def c12:List FQ.C:=[p [I,d,i,f,c,j,b,r,bl,t,bh,bL,y,bc,fL,A,dP,hh] [6,6558456,dE,du,19927414,dD,dy,16266045,33629622,93473766,77370048,13788675,dw,4379949,8630834,122111840,2871690,741510],p [I,d,i,f,M,c,j,b,r,ba,bl,t,bh,bL,y,bc,fv,fw] [6,6558456,dE,du,52741156,6591972,dD,dy,16266045,98650806,55317682,155666256,115002788,21203775,dw,4379949,17701890,dX],p [I,d,i,f,M,j,b,e,bm,r,w,ba,bl,t,bv,bh,y,fx] [6,6558456,dE,du,26212348,dD,dy,2081493,dX,9804603,4307628,10540002,16217740,45828612,20950794,51727268,dw,9339615],p [I,i,f,M,c,q,h,b,g,e,r,w,bK,t,cD,cE,J,fy] [5,dh,d0,37626062,5872417,7470112,38159469,d7,cZ,370296,9534784,2680169,cQ,cq,-33541022,-5465380,d5,dg],p [I,f,M,c,q,h,b,g,e,r,w,bK,t,cD,cE,J,fz,x] [5,d0,37626062,5872417,7470112,38159469,d7,cZ,370296,9534784,2680169,cQ,cq,-33541022,-5465380,d5,dg,dh],p [I,i,f,M,j,b,e,bm,r,w,ba,bl,t,bv,cD,cE,J,fA] [6,dE,du,26212348,dD,dy,2081493,dX,9804603,4307628,10540002,16217740,45828612,20950794,45168812,-6558456,dw,9339615],p [I,i,f,M,c,q,h,b,g,e,r,w,bK,t,bI,bJ,J,fB] [15,1786710,4368345,112878186,17617251,22410336,114478407,9153570,3707550,1110888,28604352,8040507,65249211,-73289718,-95157686,dB,7016895,16690668],p [I,M,c,o,b,g,e,U,w,bl,t,bv,bI,bJ,J,bU,x,W] [21,97340260,177247851,22428021,12814998,5190570,41601336,10250088,41370801,30659695,50608284,53548734,50568238,7651532,9823653,-11093502,2501394,6115683],p [I,i,f,M,j,b,e,bm,r,w,ba,bl,t,bv,bI,bJ,J,fG] [6,dE,du,26212348,dD,dy,2081493,dX,9804603,4307628,10540002,16217740,45828612,20950794,47354964,V,dw,9339615],p [I,i,f,M,c,q,h,o,b,g,r,w,cj,bK,t,bv,ec,J] [3,357342,873669,13822066,21178711,22137328,7465843,2077304,1830714,741510,5943048,d1,957994,4296271,-5756254,11127112,2321234,1403379]]
@[reducible] def c13:List FQ.C:=[p [B,d,l,c,q,bg,h,o,b,g,e,w,b6,bk,x,W,f4,ef,cF] [60,48893640,eG,eF,160433128,185112416,57838860,eC,63431640,14802420,eB,ez,334652592,eA,9689220,14585820,dj,29489760,dj],p [B,d,l,c,q,bg,h,o,b,g,e,w,b6,bk,f6,cH,bt,eg,cF] [60,48893640,eG,eF,160433128,185112416,57838860,eC,63431640,14802420,eB,ez,334652592,eA,dj,9689220,14585820,29489760,dj],p [B,d,l,c,q,bg,h,o,b,g,r,w,b6,bk,f8,cH,eh,cf,cF] [60,48893640,eG,eF,74227528,271318016,57838860,eC,63431640,14802420,eB,25733260,334652592,eA,dj,9689220,14585820,29489760,dj],p [B,l,c,q,bg,h,o,b,g,e,w,cj,bk,W,gc,fd,fe,ff,cF] [60,eG,eF,160433128,185112416,57838860,eC,63431640,14802420,eB,ez,48893640,eA,8991741,9689220,5594079,383546232,29489760,dj],p [I,d,M,c,q,bg,h,o,b,g,e,w,b6,bk,x,W,f4,ef,cF] [30,32792280,95257950,eE,82959808,92359286,31695720,63735750,18307140,e9,59430480,54220150,168453852,66762672,3573420,8736690,db,14033790,db],p [I,d,M,c,q,bg,h,o,b,g,e,w,b6,bk,f6,cH,bt,eg,cF] [30,32792280,95257950,eE,82959808,92359286,31695720,63735750,18307140,e9,59430480,54220150,168453852,66762672,db,3573420,8736690,14033790,db],p [I,d,M,c,q,bg,h,o,b,g,e,w,b6,bk,f8,cH,eh,cf,cF] [30,32792280,95257950,eE,82959808,92359286,31695720,63735750,18307140,e9,59430480,54220150,168453852,66762672,db,3573420,8736690,14033790,db],p [I,M,c,q,bg,h,o,b,g,e,w,cj,dK,x,W,fd,fe,ff,cF] [30,95257950,eE,82959808,92359286,98458392,130498422,18307140,e9,59430480,54220150,32792280,133525344,3573420,159411,8577279,201246132,14033790,db]]
end _F647_1
private theorem _k10:FQ.allOk 1 _F647_1.c0=true:=by decide +kernel
private theorem _k11:FQ.allOk 2 _F647_1.c1=true:=by decide +kernel
private theorem _k12:FQ.allOk 5 _F647_1.c2=true:=by decide +kernel
private theorem _k13:FQ.allOk 6 _F647_1.c3=true:=by decide +kernel
private theorem _k14:FQ.allOk 7 _F647_1.c4=true:=by decide +kernel
private theorem _k15:FQ.allOk 8 _F647_1.c5=true:=by decide +kernel
private theorem _k16:FQ.allOk 9 _F647_1.c6=true:=by decide +kernel
private theorem _k17:FQ.allOk 15 _F647_1.c7=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _F647_1.c8=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _F647_1.c9=true:=by decide +kernel
private theorem _k20:FQ.allOk 17 _F647_1.c10=true:=by decide +kernel
private theorem _k21:FQ.allOk 17 _F647_1.c11=true:=by decide +kernel
private theorem _k22:FQ.allOk 17 _F647_1.c12=true:=by decide +kernel
private theorem _k23:FQ.allOk 18 _F647_1.c13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalP64At128x65

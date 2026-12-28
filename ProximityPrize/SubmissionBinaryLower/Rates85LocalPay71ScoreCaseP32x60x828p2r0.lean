import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
private abbrev _c:=ProximityPrize.SubmissionBinaryLower.FQ.C.mk
private theorem LB {a b:Int} (h:a < b->False):b<=a:=Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16->q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15->w0
private def a8:Int:=20000000200
private def ak:Int:=39202832357
private def a7:Int:=318592034
private def a9:Int:=316709592
private def ab:Int:=137761520
private def al:Int:=797168043
private def ai:Int:=85007750
private def aj:Int:=19747575
private def aA:Int:=10801687763
private def am:Int:=637184068
private def ao:Int:=633419184
private def ap:Int:=170015500
private def aq:Int:=275523040
private def aB:Int:=4308317589
private def aw:Int:=39495150
private def aC:Int:=21603375526
private def aD:Int:=13399643436
private def aG:Int:=200000002000
private def aH:Int:=10725830954
private def aF:Int:=3185920340
private def aO:Int:=392028323570
private def aI:Int:=9365581900
private def aJ:Int:=1436105863
private def aK:Int:=3349910859
private def aL:Int:=3167095920
private def aM:Int:=1377615200
private def aP:Int:=89189271188
private def aQ:Int:=18827606442
private def aR:Int:=18912474290
private def aS:Int:=1891247429
private def aN:Int:=197475750
private def aT:Int:=2839056372
private def aU:Int:=850077500
private def aV:Int:=2709459182
private def aW:Int:=-647369686
private def aX:Int:=1116636953
private def aZ:Int:=18731163800
private def a_:Int:=14540860412
private def aY:Int:=162749144
private def b7:Int:=2872211726
private def b9:Int:=4466547812
private def ba:Int:=4792046100
private def be:Int:=1274368136
private def bf:Int:=1266838368
private def bj:Int:=-13399643436
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71ScoreCaseP32x60x828p2r0
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[_c [Y6x,Xss,YDC,YDD,YDE,YDF] [8,-4,1,4,4,8]]
private theorem K7:FQ.YKv 5 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[_c [X1,Xdx,Xdy,Y6y,VWQ] [4,4,4,1,4],_c [X1,X7,Xpq,YDG,Xj8,X8n,VZQ] [7,1,1,3,1,2,3],_c [Xw,VZD,Xbq,VZE,Xek,Xk9,VZF] [10,12,-6,1,-6,2,10]]
private theorem K6:FQ.YKv 6 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[_c [Xsa,X0,X6,Xe,X8,X1e,Xk,Xl,Xm,Xf,X2e,X3,X4,Xj,Xjq] [3,955776102,28898436064,3506627225,950128776,3506632325,2391493929,7013253250,2391499029,2405071092,-755181782,255023250,59242725,413284560,60000000600],_c [Xsa,X0,X9,X5,Xg,Xe,X8,Xa,X19,Xl,X2e,X3,X4,Xj,Xjp] [2,am,31392399060,107594936700,23197711612,aC,ao,ak,al,41603369524,-18165697836,ap,aw,aq,56193491400],_c [Xsa,X0,X1,X6,X8,Xa,X1e,Xk,Xm,X2e,X3,X4,Xj,Xeo,Xj9] [1,a7,801690764,aA,a9,a8,1500,9413799421,5105483732,1718838845,ai,aj,ab,4308317189,aB],_c [Xsa,X0,Xd,X6,Xe,X8,Xa,X19,X2e,X3,X4,Xj,Xj8,Xi,X2h] [2,am,4141041924,aZ,b7,ao,ak,al,565465964,ap,aw,aq,b9,ba,10210970464],_c [Xsa,X0,X5,X6,X8,Xa,X19,Xl,Xf,X2e,X3,X4,Xj,Xj8,X32] [2,am,3824589078,aC,ao,ak,al,7013253650,8616635178,-5178957488,ap,aw,aq,1594336086,5418918364],_c [Xsa,X0,X5,X6,Xe,Xk,X19,Xl,Xm,Xf,X2e,X3,X4,Xft,VUH] [3,955776102,7013264650,28898436064,3506627225,129404759779,60000000600,7013253250,5898131354,2405071092,-755181782,255023250,59242725,950128776,413284560],_c [Xsa,X0,Xl0,Xlo,X5,Xd,Xg,X6,X8,Xk,X19,Xl,Xf,X9h,Y6z] [1,a7,ai,aj,1912294539,aV,al,aA,a9,ak,a8,797167643,aB,aW,ab],_c [Xsa,X0,Xl0,Xlo,X5,Xd,Xg,X6,Xk,X19,Xl,Xf,X9h,Xft,VUH] [1,a7,ai,aj,1912294539,aV,al,aA,ak,a8,797167643,aB,aW,a9,ab],_c [Xsa,X0,Xl0,Xlo,X5,Xd,Xg,X6,X8,Xk,X19,Xl,Xf,V_7,Y6A] [1,a7,ai,aj,1912294539,aV,al,aA,a9,ak,a8,797167643,aB,647369686,ab],_c [Xsa,X0,Xl0,Xc,X1,X6,Xe,X8,Xk,X19,Xl,X2i,Xql,X33,X3s] [1,a7,ai,638941220,aY,aI,aJ,a9,ak,a8,4466544012,2233273906,629001722,aj,ab],_c [Xsa,X0,Xl0,Xlo,Xc,X1,X6,Xe,Xk,X19,Xl,X2i,Xql,Xft,VUH] [1,a7,ai,aj,638941220,aY,aI,aJ,ak,a8,4466544012,2233273906,629001722,a9,ab],_c [Xsa,X0,Xl0,Xlo,Xc,X6,Xe,X8,Xk,X19,Xl,X2i,Xvy,Xi,Y6B] [1,a7,ai,aj,801690364,aI,aJ,a9,ak,a8,4303794868,2233273906,ab,aY,491240202],_c [Xsa,X0,Xl0,Xlo,Xc,X6,Xe,X8,X1w,Xl,Xvy,Xec,Xi,VUI,Xjq] [4,be,340031000,78990300,3206761456,38525218324,4681532728,bf,3188672172,9344974572,551046080,7870204900,12772764372,2590417,80000000800],_c [Xsa,X0,Xl0,Xlo,X9,X5,Xd,Xe,X8,Xa,X19,Xvy,Xec,VUI,Xjp] [2,am,ap,aw,12986741148,107594936700,41603369524,aC,ao,ak,al,aq,23197711612,4816947499,56193491400],_c [Xsa,X0,Xl0,Xlo,X1,X6,X8,Xa,X19,VSv,Xvy,Xec,Xi,VXG,Xj9] [4,be,340031000,78990300,3206763056,43206751052,bf,78405664714,1594336086,1167792765,551046080,20421940928,40843869856,17233268756,17233270356],_c [Xsa,X0,Xl0,Xlo,X1,X6,X8,Xa,X19,X2i,Xvy,Xec,Xi,VUI,X4b] [2,am,ap,aw,1603380728,aC,ao,ak,al,800,aq,10210970464,20421934928,1570262212,8616635178]]
private theorem K1:FQ.YKv 14 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[_c [Xsa,X0,Xl0,Xlo,X5,Xd,X6,Xe,X8,Xa,X19,VSv,Xvy,X92,X2h] [2,am,ap,aw,8607597336,8607589736,16497889894,5105485632,ao,ak,al,982480404,aq,6699821718,10210970464],_c [Xsa,X0,Xl0,Xlo,Xc,X1,X6,X8,Xa,X19,VSv,Xvy,Xi,X92,Xn0] [2,am,ap,aw,10210970464,1603381528,aC,ao,ak,al,982480404,aq,20421934928,1594336086,10210971264],_c [Xsa,X0,Xl0,Xlo,X1,X6,X8,Xa,VSv,Xvy,X1j,Xel,Xo,X3z,X2o] [1,a7,ai,aj,801690764,aA,a9,a8,491240202,ab,10210967464,2552742816,al,5105485232,aK],_c [Xsa,X0,Xl0,Xlo,Xd,X6,X8,Xa,X4i,VSv,Xvy,X1j,Xo,X3z,Xhc] [1,a7,ai,aj,3506626825,aA,a9,a8,aB,491240202,ab,-2709462582,al,5105485232,al]]
private theorem K4:FQ.YKv 14 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[_c [Xsa,X0,X1,X6,X8,Xa,X2e,X3,X4,Xj,Xd0,X1j,Xgb,Xo,X3z,X5c] [1,a7,801690764,aA,a9,a8,-6897796333,ai,aj,ab,aB,10210967464,aB,al,5105485232,9413803221],_c [Xsa,X0,X6,Xe,X8,Xa,X19,Xl,Xm,Xf,X2e,X3,X4,Xj,Xqz,X7v] [2,am,20200725996,1402649530,ao,39394512113,605488287,5610604120,191679756,4408686588,3236953292,ap,aw,aq,5610611720,2805305860],_c [Xsa,X0,Xl0,Xlo,Xc,X6,Xe,X8,Xa,X19,Xl,VSv,Xvy,Xi,Xqz,X7v] [2,am,ap,aw,6069928540,aZ,b7,ao,ak,al,4141041924,2099117357,aq,ba,8933095624,b9],_c [Xm8,X33,X3s,Xd,X4a,X6,Xe,X3,Xk,X19,Xr,Xr1,Xft,Xh,VYp,Xvv] [1,ai,aj,2412547439,804939294,9633894998,1167792765,a9,40438833893,a8,1236001536,a7,3022671004,aS,ab,1964960808],_c [Xm8,X33,X3s,Xd,X6,Xe,X3,Xk,X19,Xr,Xr1,Xft,Xh,VVK,Xlh,Xvv] [2,ap,aw,4825094878,aZ,b7,ao,78731163002,40000000400,325498288,am,7118594400,3782494858,141366491,aq,b9],_c [Xm8,X3s,Xd,X6,Xe,X3,Xk,X19,Xr,Xr1,Xft,Xh,Xvf,X4,Xlh,Xvv] [2,aw,4825094878,aZ,b7,ao,78731163002,40000000400,325498288,am,7118594400,3782494858,141366491,ap,aq,b9],_c [Xm8,X33,X3s,X1,X6,X3,Xk,X19,Xr,Xr1,Xh,Xjn,Xxr,X4r,V_Q,Xlh] [2,ap,aw,4945546110,21383210388,ao,93944279094,40000000400,15538614380,am,4002659996,220165138,1814501224,7735974626,1184656803,aq],_c [Xm8,X0,Xg,X6,Xe,X3,X1e,Xk,X19,Xh,Xv,X3o,Xow,VVL,W_0,VTF] [1,a7,855988848,aI,aJ,a9,179273533,ak,a8,2070520962,282732982,1198011525,1225842646,ai,aj,ab],_c [Xm8,X0,Xd,X6,Xe,X3,Xk,X19,Xh,Xow,VTL,X4,X5w,X74,YDH,Xi] [2,am,358547066,aZ,b7,ao,78405664714,40000000400,3782494858,2451685292,141366491,ap,aw,aq,b9,ba],_c [Xm8,X0,X33,X5,Xd,Xe,X3,Xa,X19,Xh,Xow,Xgz,Xj,Xxx,Xzj,YDI] [2,am,ap,107594936700,37820874666,aC,ao,ak,al,3782494858,2451685292,-4541424459,aw,aq,23197711612,56193491400],_c [Xm8,X0,X33,X6,Xe,X3,Xa,X19,Xh,Xow,Xgz,Xj,Xxx,Xi,Yzb,YDJ] [8,2548736272,680062000,75641749332,10771752772,2533676736,156811329428,3188672172,15129979432,9806741168,744739497,157980600,1102092160,23470749192,2151282396,17149097116],_c [Xm8,X0,X3s,Xd,X6,X3,Xk,X19,Xr,Xh,Xu,X7x,Xow,Xfe,X4,Xxx] [1,a7,aj,444996214,aA,a9,40377734460,a8,1174902103,3061630611,1382359634,585191591,3566609010,aW,ai,ab],_c [Xm8,X0,X33,X3s,Xd,X6,X3,Xk,X19,Xr,Xh,Xu,X7x,Xow,Xlh,VVa] [1,a7,ai,aj,444996214,aA,a9,40377734460,a8,1174902103,3061630611,1382359634,585191591,3566609010,ab,647369686],_c [Xm8,X33,X3s,Xd,X6,X3,Xk,X19,Xr,Xh,Xu,X7x,VSG,Xs0,X74,Y6C] [3,255023250,59242725,1334988642,32405063289,950128776,121133203380,60000000600,3524706309,9184891833,4147078902,1755574773,10062642962,a7,413284560,1942109058]]
private theorem K0:FQ.YKv 15 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[_c [Xsa,X0,X6,X8,Xa,X19,V_t,Xl,Xf,X2e,X3,X4,Xj,Xd0,Xj8,Xi,V_Z] [2,am,aC,ao,ak,al,aV,4303794468,5907175996,-7888416670,ap,aw,aq,aV,7013254450,4303788468,aV],_c [Xsa,X0,Xl0,Xlo,X1,X6,X8,Xa,X19,V_t,Xl,Xvy,Xi,VUI,Xd0,V_Z,VXH] [4,be,340031000,78990300,23628703984,43206751052,bf,78405664714,1594336086,17233270356,20421940928,551046080,20421928928,7448842413,17233270356,17233270356,37655212884],_c [Xm8,X33,X3s,X5,Xd,X1i,X6,Xe,X3,Xk,X19,Xr1,Xft,Xh,Xb3,VYp,Xbd] [10,aU,aN,aT,aH,aD,aP,aQ,aL,aO,aG,aF,17726780752,aR,1562491161,aM,aD],_c [Xm8,X33,X3s,X5,Xd,X1i,X6,Xe,X3,Xk,X19,Xr1,Xft,Xh,VVK,Xlh,Xbd] [10,aU,aN,aT,aH,aD,aP,aQ,aL,aO,aG,aF,17726780752,aR,2940106361,aM,aD],_c [Xm8,X3s,X9,X6,Xe,X3,Xk,X19,X10,Xr1,Xft,Xh,VVi,Xvf,X4,Xlh,Xbd] [6,118485450,1142561338,54596142700,10213983878,1900257552,249593132442,120000001200,ba,1911552204,4140588528,15617823172,5412899936,1222773823,510046500,826569120,ba],_c [Xm8,X0,Xd,X6,Xe,X3,Xk,X19,Xr,Xft,Xh,Xv,X4,X5w,Y3D,X88,Xiu] [1,a7,2412547439,aI,aJ,a9,39365581501,a8,aY,3240705166,aS,282732982,ai,aj,aX,ab,aX],_c [Xm8,X0,Xd,X6,Xe,X3,Xk,X19,Xr,Xft,Xh,Xv,Y3E,Xw9,Xj,VYq,Xiu] [1,a7,2412547439,aI,aJ,a9,39365581501,a8,aY,3240705166,aS,282732982,aX,ai,aj,ab,aX],_c [Xm8,X0,Xd,X6,Xe,X3,Xk,X19,Xr,Xft,Xh,Xv,Y3F,Xw9,Xn4,VTF,Xiu] [1,a7,2412547439,aI,aJ,a9,39365581501,a8,aY,3240705166,aS,282732982,aX,ai,aj,ab,aX],_c [Xm8,Xd,X6,Xe,X3,X1e,Xk,X19,Xr1,Xh,Xv,X3o,Y38,Y2o,VY0,Y6D,Xiu] [1,284846247,aI,aJ,a9,654984016,ak,a8,a7,2546231445,282732982,817733160,ai,aj,613862848,ab,380278365],_c [Xm8,X0,X3s,X5,Xd,Xe,X3,Xk,X19,Xft,Xh,X5e,X7k,X36,Xvf,X4,Xlh] [6,1911552204,118485450,183598540428,43869489162,18414703354,1900257552,235216994142,120000001200,39040367348,34545196186,23197711612,75789627752,-23197711612,16921989367,510046500,826569120],_c [Xm8,X0,X33,X3s,X5,X1i,X6,Xe,X3,Xk,X19,Xft,Xh,X5e,X36,Xuo,Y1t] [10,aF,aU,aN,aT,2673812482,78463440234,8101775488,aL,aO,aG,a_,29638305244,aH,bj,2940106361,aM],_c [Xm8,X0,X5,Xd,X1i,X3,Xk,X19,Xft,Xh,X5e,X36,VTL,X4,X5w,X74,YDK] [4,be,85569620244,10831622754,25973480696,bf,156811329428,80000000800,90250341860,29168365242,aC,-47576856222,8212209019,340031000,78990300,551046080,70361664746],_c [Xm8,X0,Xd,X6,Xe,X3,Xa,Xft,Xh,X36,VTL,X4,X5w,X74,X1j,X6t,Xo] [10,aF,aH,aP,aQ,aL,aG,a_,aR,bj,2940106361,aU,aN,aM,-2839056372,bj,7971680430],_c [Xm8,X0,X33,X5,Xd,X1i,X3,Xk,X19,Xft,Xh,X5e,X36,Xgz,Xj,Xxx,VVW] [4,be,340031000,85569620244,10831622754,25973480696,bf,156811329428,80000000800,90250341860,29168365242,aC,-47576856222,8212209019,78990300,551046080,70361664746],_c [Xm8,X0,X33,Xd,X6,Xe,X3,X10,Xh,X36,Xow,Xgz,Xj,Xxx,Xzj,Xi,Xjq] [1,a7,ai,356421987,9277007673,1524680090,a9,265722681,aS,-265722681,694397284,114970359,aj,ab,1790402771,1598855007,a8],_c [Xm8,X0,X33,X1,X6,X3,Xk,X19,X36,Xow,Xgz,Xj,Xxx,Xzj,Xi,X2c,VU8] [1,a7,ai,801690764,aA,a9,ak,a8,aB,9842477824,aW,aj,ab,11305050650,10210967464,aB,aS]]
private theorem K2:FQ.YKv 16 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[_c [Xm8,X0,X33,X1,X5,X6,X3,Xk,X19,Xh,X36,Xow,Xgz,Xj,Xxx,X2c,Xyd] [1,a7,ai,12106741414,1094083186,aA,a9,ak,a8,11305050650,aB,9842477824,aW,aj,ab,aB,9413803221],_c [Xm8,X0,X33,Xc,X1,X5,X6,Xe,X3,Xa,X19,Xft,X36,Xgz,Xj,Xxx,VZ1] [2,am,ap,23016792014,4792053700,13399651036,9798068176,11805307350,ao,ak,al,24347601580,bj,4607914303,aw,aq,aD],_c [Xm8,X0,X33,X1,X6,X3,Xa,Xh,X36,Xow,Xgz,Xj,Xxx,X1j,X6t,Xo,Xyd] [1,a7,ai,12106741414,aA,a9,a8,11305050650,aB,9842477824,aW,aj,ab,-1094083186,aB,al,9413803221],_c [Xm8,X0,X33,X3s,Xd,X6,X3,Xk,X19,Xh,X4p,X36,Xu,Xow,Xzk,Xlh,Xi] [1,a7,ai,aj,444996214,aA,a9,ak,a8,3061630611,1170383182,3511149546,al,3566609010,647369686,ab,3515668467],_c [Xm8,X0,X33,X3s,Xd,X6,X3,Xa,Xh,X36,Xu,Xow,Xzk,Xlh,X1j,X6t,Xo] [1,a7,ai,aj,444996214,aA,a9,a8,aS,1170383182,3137934407,3566609010,647369686,ab,-4677013807,1170383182,al],_c [Xm8,X33,X3s,Xd,X6,Xe,X3,Xk,X19,Xh,X4p,X5e,X36,Xu,VSR,X5r,X74] [21,1785162750,414699075,1765574687,183003394800,10547005401,6650901432,823259479497,420000004200,61326583237,4967865817,16642521411,-1738923960,10645012893,-4297048336,-6690432714,2892991920],_c [Xm8,X33,X3s,X5,X1i,X6,Xe,X3,Xk,X19,Xh,X5e,X36,VSG,Xs0,X74,Y6E] [30,2550232500,592427250,8517169116,8021437446,235390320702,24305326464,9501287760,1176084970710,600000006000,88914915732,32177492862,-40198930308,-49994421916,aF,4132845600,8820319083],_c [Xm8,X6,Xe,X3,Xk,X19,Xh,X4p,X5e,X36,Xu,VSG,Xs0,X74,VTW,X4,X5w] [84,710826682956,42188021604,26603605728,3293037917988,1680000016800,252368631696,16340313894,77163533766,-28142592084,31986603450,-36516811384,8920576952,11571967680,5296724061,7140651000,1658796300],_c [Xm8,X33,X3s,Xd,X6,Xe,X3,Xk,X19,Xr1,Xh,X4p,X5e,X36,Xu,Y0g,X74] [21,1785162750,414699075,1765574687,183003394800,10547005401,6650901432,823259479497,420000004200,2393384378,61326583237,4967865817,16642521411,-1738923960,10645012893,4297048336,2892991920]]
private theorem K3:FQ.YKv 16 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[_c [Xm8,X0,X5,Xd,X1i,X6,Xe,X3,Xk,X19,Xft,Xh,Xv,X4,X5w,VTf,X88,VTl] [10,aF,aT,aH,aD,aP,aQ,aL,aO,aG,a_,aR,11760425444,aU,aN,aK,aM,aK],_c [Xm8,X0,X5,Xd,X1i,X6,Xe,X3,Xk,X19,Xft,Xh,Xv,VTg,Xw9,Xj,VYq,VTl] [10,aF,aT,aH,aD,aP,aQ,aL,aO,aG,a_,aR,11760425444,aK,aU,aN,aM,aK],_c [Xm8,X0,X5,Xd,X1i,X6,Xe,X3,Xk,X19,Xft,Xh,Xv,Xye,Xw9,Xn4,VTF,VTl] [10,aF,aT,aH,aD,aP,aQ,aL,aO,aG,a_,aR,11760425444,aK,aU,aN,aM,aK],_c [Xm8,X5,Xd,X1i,X6,Xe,X3,Xk,X19,Xr1,Xh,Xv,X4,X5w,Y5h,VY0,Y6F,VTl] [10,aT,aH,aD,aP,aQ,aL,aO,aG,aF,aR,11760425444,255397041,aN,594680459,17726780752,aM,aK]]
private theorem K5:FQ.YKv 17 C7=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem Kf3:Rules53 .p 32 ⟨11603378527,801690764,-10210967464,2589478744,2516006888,-5105485232,-1718838845,0,318592034,6996732661,0,20000000200,-1225842646,316709592,85007750,19747575,137761520⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.pay.pole.1
  have y:=h.q.hL
  have o:=h.q.hX
  have u7:=h.q.hv.1
  have u8:=h.q.he.2
  have u9:=h.q.hi
  have v2:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,j,t,d⟩|⟨l,j,t,d,v8⟩|⟨l,j⟩|⟨l,j,t⟩|⟨l,j⟩|⟨l,j,t⟩|⟨l,j,t⟩|⟨l,j⟩
  ·rcases h.ucJ with ⟨u0,u1⟩|⟨u0,u1⟩|⟨u0,u1,u4,v3⟩|⟨u0,u1,u4,v3⟩|⟨u0,u1,u4,v3⟩|⟨u0,u1,u4,v3⟩|⟨u0,u1,u4,v3⟩
   ·exact FQ.f14 K1 0 ζ m h.bi h.so h.cz re un ez ezr erz l j t d u0
   ·obtain s|s:=step53 r 0
    ·obtain x|x:=step53 k (-1);exact FQ.f14 K1 1 ζ m h.q.he.1 u7 h.q.hr h.so h.cz n ut ez l j t d x;exact FQ.f14 K1 2 ζ m u9 h.bi h.cz n re un ezr l j t d s x
    ·rcases h.vCases with x|⟨x,v5,y1,y2,y3,v9⟩
     ·obtain u3|u3:=ubS (ubj a) (by decide) 0;exact q0 K2 0 ζ m h.bi h.cz n ut ay ez erz l j t d u1 s x u3;obtain v1|v1:=step53 e 0;exact FQ.f14 K1 3 ζ m v2 h.bi h.so h.cz n ut l j t d s x v1;exact FQ.f14 K1 4 ζ m u7 h.bi h.cz n ut ez erz l j t d s v1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
      exact w0 K0 0 ζ m u9 h.bi h.cz n l j t d u1 x v5 v9 ve vr
   ·exact w0 K0 1 ζ m h.bi h.so h.cz n ut ez ezr erz l j t d u1 u4
   ·exact w0 K0 1 ζ m h.bi h.so h.cz n ut ez ezr erz l j t d u1 u4
   ·exact w0 K0 1 ζ m h.bi h.so h.cz n ut ez ezr erz l j t d u1 u4
   ·exact w0 K0 1 ζ m h.bi h.so h.cz n ut ez ezr erz l j t d u1 u4
   ·exact w0 K0 1 ζ m h.bi h.so h.cz n ut ez ezr erz l j t d u1 u4
  ·exact FQ.f14 K1 5 ζ m u7 h.bi h.so un ut ez ezr erz l j t d v8
  ·exact FQ.f14 K1 6 ζ m y o u7 v2 h.q.hr h.bi h.cz un ut ez erz l j
  ·exact FQ.f14 K1 7 ζ m y o u7 v2 h.q.hr h.bi un ut ez erz l j t
  ·exact FQ.f14 K1 8 ζ m y o u7 v2 h.q.hr h.bi h.cz un ut ez erz l j
  ·exact FQ.f14 K1 9 ζ m y u8 u9 h.bi h.so h.cz un ut ez kwz l j t
  ·exact FQ.f14 K1 10 ζ m y o u8 u9 h.bi h.so un ut ez kwz l j t
  ·obtain u0|u0:=h.byR74 7
   ·exact FQ.f6 K6 0 u7 ez kwz l u0
   ·rcases h.vCases with s|⟨s,y4,y5,y0,y6,v7⟩
    ·obtain x|x:=ubV hb0 (by decide) (-3);exact FQ.f14 K1 11 ζ m y o u8 h.bi h.so h.cz un ut ez kwz j s x;rcases h.ucJ with ⟨u3,u2⟩|⟨u3,u2⟩|⟨u3,u2,u5,v4⟩|⟨u3,u2,u5,v4⟩|⟨u3,u2,u5,v4⟩|⟨u3,u2,u5,v4⟩|⟨u3,u2,u5,v4⟩;exact FQ.f14 K1 12 ζ m y o u8 h.bi h.so h.cz uk ez j u0 s x u3;obtain v1|v1:=ubS (ubj a) (by decide) 0;obtain u6|u6:=step53 r 16;obtain v0|v0:=step53 k (-1);exact FQ.f14 K1 13 ζ m y o h.q.he.1 u7 v2 h.so h.cz n ut j u0 x v0;exact FQ.f14 K1 14 ζ m y o u9 h.bi h.cz n ut l j u0 s u6 v0;exact q0 K2 1 ζ m y o u9 h.bi h.cz n ut ay ez j s x u2 v1 u6;obtain u6|u6:=step53 w 0;exact FQ.f14 K1 15 ζ m y o u9 h.bi h.cz n ut kwz j u0 s x u6;obtain v0|v0:=step53 k 0;obtain v6|v6:=step53 e 0;exact FQ.f14 K4 0 ζ m y o u7 v2 h.bi h.so h.cz n ut l j u6 v6;exact FQ.f6 K6 1 u7 h.b0 h.so ez u6 v0 v6;exact FQ.f14 K4 1 ζ m y o u8 u9 h.bi h.cz n ut l j s u6 v0;exact w0 K0 2 ζ m y o u8 h.bi h.so h.cz n ut ez l j s u2 u5;exact w0 K0 2 ζ m y o u8 h.bi h.so h.cz n ut ez l j s u2 u5;exact w0 K0 2 ζ m y o u8 h.bi h.so h.cz n ut ez l j s u2 u5;exact w0 K0 2 ζ m y o u8 h.bi h.so h.cz n ut ez l j s u2 u5;exact w0 K0 2 ζ m y o u8 h.bi h.so h.cz n ut ez l j s u2 u5
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv s
     rcases h.neg hz with x|⟨x,v5⟩;exact FQ.f14 K4 2 ζ m y o u9 h.bi h.cz n l j s y0 v7 ve x;exact FQ.f14 K4 3 ζ m y o v2 h.bi h.cz n kz l j s v7 ve v5
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,bm,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨m,l⟩|⟨m,l,n⟩|⟨m,l,n⟩|⟨m,l⟩;rcases hf with j|j;exact w0 K0 3 ζ h.q.hL s t h.q.hK h.bi h.so h.cz un ut uv cm hg ie l j;exact q0 K2 2 ζ h.q.hL s h.q.hv.1 t h.q.ha h.bi h.so h.cz un ut cm hg ie m l j;rcases hf with j|j;exact w0 K0 4 ζ h.q.hL s t h.bi h.so h.cz un ut uv cm hg ie l n j;exact q0 K2 3 ζ h.q.hL s h.q.hv.1 t h.q.ha h.bi h.so h.cz un ut cm hg ie l n j;rcases hf with j|j;exact w0 K0 5 ζ s t h.bi h.so h.cz un ut uv cm hg ie m l n j;exact q0 K2 4 ζ s h.q.he.1 h.bi h.so h.cz un ut av cm hg ie bm m l n j;exact w0 K0 6 ζ h.q.hL s h.q.hi h.bi h.cz un ut uv cm ie ef gr hw m l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hv.2
  have m:=h.q.hc
  have n:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact FQ.f17 K5 0 ζ m n l h.q.ha h.bi h.so h.cz un ut hg ie hk hL hX wax0 wax1 j;exact q0 K2 5 ζ m l h.bi h.so h.cz un ut uv hg ie hk hL hX wax0 wax1 j;rcases nu with j|j;exact FQ.f17 K5 1 ζ m n l h.q.ha h.bi h.so h.cz un ut hg ie hk wax0 wax1 wax2 wax3 j;exact q0 K2 6 ζ m l h.bi h.so h.cz un ut uv hg ie hk wax0 wax1 wax2 wax3 j;rcases nu with j|j;exact FQ.f17 K5 2 ζ m n l h.q.ha h.bi h.so h.cz un ut hg ie hk wax0 wax1 wax2 wax3 j;exact q0 K2 7 ζ m l h.bi h.so h.cz un ut uv hg ie hk wax0 wax1 wax2 wax3 j;exact w0 K0 7 ζ m h.q.hr h.bi h.so h.cz re un ut ie hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;exact FQ.f17 K5 3 ζ n l h.q.ha h.bi h.so h.cz un ut cm ie hk hL hX lmu g0x0 y j;exact q0 K2 8 ζ l h.bi h.so h.cz re un ut cm ie hk rv lmu xmu g0x0 y j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.hc
  have n:=h.q.hv.2
  have s:=h.q.hL
  have o:=h.q.hv.1
  have d:=h.q.hX
  have u1:=high.w2
  have u2:=h.q.ha
  have u4:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,bl,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Y2 0 o n u2 h.b0 h.so hg hw l wax0
   ·exact FQ.f8 Y2 1 o n u2 h.b0 h.so hg hw l wax0
   ·exact q0 K2 9 ζ m d o n h.so h.cz un ut hg ie la hw l wax0 wax1 wax2
   ·exact q0 K2 10 ζ m s d o u2 h.bi h.so h.cz un ut hg ie la l wax0 wax1
   ·obtain j|j:=step53 r 25;exact q0 K2 11 ζ m o n u2 h.cz un ut hg ie la l wax0 wax1 wax2 wax3 j;rcases h.vCases with x|⟨x,u3,v3,v0,v4,u7⟩;exact w0 K0 8 ζ m n h.bi h.so h.cz un ut ie g0x0 wax0 wax1 wax2 wax3 j x;exact q0 K2 12 ζ m n h.bi h.so h.cz u4 hg ie l wax0 wax1 wax2 wax3 x u3 u7
   ·obtain j|j:=step53 r 22;exact q0 K2 13 ζ m s o n u2 h.cz un ut hg ie la l wax0 wax1 wax2 j;rcases h.vCases with x|⟨x,u3,v3,v0,v4,u7⟩;rcases h.ueM high with ⟨t,u5⟩|t|⟨t,u5,v1,v5⟩|⟨t,u5,v1,v5⟩;exact q0 K2 14 ζ m s n h.bi h.so h.cz av ie l g0x0 wax0 wax1 wax2 j x t;obtain u0|u0:=h.byR74 11;exact q0 K2 15 ζ m s h.q.hi h.bi h.cz un ut l g0x0 wax0 wax1 wax2 j x t u0;exact q0 K3 0 ζ m s h.q.hi o h.bi h.cz un ut ie l g0x0 wax0 wax1 wax2 t u0;obtain u0|u0:=ubS (ubj a) (by decide) 0;exact FQ.f2 Y9 0 ay u5 u0;obtain u6|u6:=step53 k 20;exact w0 K0 9 ζ m s o n h.so h.cz u4 ut ie g0x0 wax0 wax1 wax2 j u6;obtain u8|u8:=step53 r 23;exact FQ.f5 K7 0 hg l wax0 u5 u6 u8;exact w0 K0 10 ζ m s h.bi h.so h.cz u4 ut ie g0x0 wax0 wax1 wax2 x u6 u8;exact q0 K3 1 ζ m s h.q.he.2 h.q.hi o h.bi h.so h.cz u4 ut hg l wax0 wax1 wax2 v1;obtain t|t:=h.byR74 11;exact FQ.f6 K6 2 h.q.he.2 hg l wax0 u3 v0 t;exact q0 K3 2 ζ m s h.q.hi h.bi h.cz u4 ie l g0x0 wax0 wax1 wax2 x u3 u7 t
   ·exact w0 K0 11 ζ m d n h.bi h.cz un ut uv ie u1 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with j|⟨j,u9,v2,v7,v8,v6⟩;exact q0 K3 3 ζ m s d n h.bi h.cz un ut ie lm l u1 g0x0 wax0 wax1 j;exact q0 K3 4 ζ m s d n h.bi h.cz u4 ie l u1 g0x0 wax0 wax1 j u9 v6
    ·exact w0 K0 12 ζ m s d n h.bi h.cz un ut uv ie u1 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 K3 5 ζ s d n h.bi h.so h.cz un ut ie lm la l u1 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases bl g0x0 with j|⟨j,u9,v2⟩|j;exact q0 K3 6 ζ s d o u2 h.bi h.so h.cz un ut ie la l g0x0 g0x1 y j;exact q0 K3 7 ζ h.bi h.so h.cz un ut ie lm la l u1 g0x0 g0x1 y j u9 v2;exact w0 K0 13 ζ s d n h.bi h.cz un ut uv ie u1 high.w5 g0x0 g0x1 y j
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 K3 8 ζ s d n h.bi h.so h.cz un ut cm ie lm la l u1 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71ScoreCaseP32x60x828p2r0

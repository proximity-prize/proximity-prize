import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x236
set_option linter.all false
set_option Elab.async false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → w0
private def qA0:Int:=20000000200
private def qA1:Int:=39202832357
private def qA2:Int:=318592034
private def qA3:Int:=316709592
private def qA4:Int:=137761520
private def qA5:Int:=797168043
private def qA6:Int:=85007750
private def qA7:Int:=19747575
private def qA8:Int:=10801687763
private def qA9:Int:=637184068
private def qB0:Int:=633419184
private def qB1:Int:=170015500
private def qB2:Int:=275523040
private def qB3:Int:=4308317589
private def qB4:Int:=39495150
private def qB5:Int:=21603375526
private def qB6:Int:=13399643436
private def qB7:Int:=200000002000
private def qB8:Int:=10725830954
private def qB9:Int:=3185920340
private def qC0:Int:=392028323570
private def qC1:Int:=9365581900
private def qC2:Int:=1436105863
private def qC3:Int:=3349910859
private def qC4:Int:=3167095920
private def qC5:Int:=1377615200
private def qC6:Int:=89189271188
private def qC7:Int:=18827606442
private def qC8:Int:=18912474290
private def qC9:Int:=1891247429
private def qD0:Int:=197475750
private def qD1:Int:=2839056372
private def qD2:Int:=850077500
private def qD3:Int:=2709459182
private def qD4:Int:=-647369686
private def qD5:Int:=1116636953
private def qD6:Int:=18731163800
private def qD7:Int:=14540860412
private def qD8:Int:=162749144
private def qD9:Int:=2872211726
private def qE0:Int:=4466547812
private def qE1:Int:=4792046100
private def qE3:Int:=1274368136
private def qE4:Int:=1266838368
private def qE5:Int:=-13399643436
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71ScoreCaseP32x60x828p2r0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[⟨[X2pk,Xss,X3x7,X3x8,X3x9,X3xa],[8,-4,1,4,4,8]⟩]
private theorem K7:FQ.allOk 5 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[⟨[X1,Xdx,Xdy,X2pl,X16f],[4,4,4,1,4]⟩,⟨[X1,X7,Xpq,X3xb,Xj8,X8n,X1ec],[7,1,1,3,1,2,3]⟩,⟨[Xw,X1cw,Xbq,X1cx,Xek,Xk9,X1cy],[10,12,-6,1,-6,2,10]⟩]
private theorem K6:FQ.allOk 6 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[⟨[Xsa,X0,X6,Xe,X8,X1e,Xk,Xl,Xm,Xf,X2e,X3,X4,Xj,Xjq],[3,955776102,28898436064,3506627225,950128776,3506632325,2391493929,7013253250,2391499029,2405071092,-755181782,255023250,59242725,413284560,60000000600]⟩,⟨[Xsa,X0,X9,X5,Xg,Xe,X8,Xa,X19,Xl,X2e,X3,X4,Xj,Xjp],[2,qA9,31392399060,107594936700,23197711612,qB5,qB0,qA1,qA5,41603369524,-18165697836,qB1,qB4,qB2,56193491400]⟩,⟨[Xsa,X0,X1,X6,X8,Xa,X1e,Xk,Xm,X2e,X3,X4,Xj,Xeo,Xj9],[1,qA2,801690764,qA8,qA3,qA0,1500,9413799421,5105483732,1718838845,qA6,qA7,qA4,4308317189,qB3]⟩,⟨[Xsa,X0,Xd,X6,Xe,X8,Xa,X19,X2e,X3,X4,Xj,Xj8,Xi,X2h],[2,qA9,4141041924,qD6,qD9,qB0,qA1,qA5,565465964,qB1,qB4,qB2,qE0,qE1,10210970464]⟩,⟨[Xsa,X0,X5,X6,X8,Xa,X19,Xl,Xf,X2e,X3,X4,Xj,Xj8,X32],[2,qA9,3824589078,qB5,qB0,qA1,qA5,7013253650,8616635178,-5178957488,qB1,qB4,qB2,1594336086,5418918364]⟩,⟨[Xsa,X0,X5,X6,Xe,Xk,X19,Xl,Xm,Xf,X2e,X3,X4,Xft,X1p1],[3,955776102,7013264650,28898436064,3506627225,129404759779,60000000600,7013253250,5898131354,2405071092,-755181782,255023250,59242725,950128776,413284560]⟩,⟨[Xsa,X0,Xl0,Xlo,X5,Xd,Xg,X6,X8,Xk,X19,Xl,Xf,X9h,X2pn],[1,qA2,qA6,qA7,1912294539,qD3,qA5,qA8,qA3,qA1,qA0,797167643,qB3,qD4,qA4]⟩,⟨[Xsa,X0,Xl0,Xlo,X5,Xd,Xg,X6,Xk,X19,Xl,Xf,X9h,Xft,X1p1],[1,qA2,qA6,qA7,1912294539,qD3,qA5,qA8,qA1,qA0,797167643,qB3,qD4,qA3,qA4]⟩,⟨[Xsa,X0,Xl0,Xlo,X5,Xd,Xg,X6,X8,Xk,X19,Xl,Xf,X1jh,X2po],[1,qA2,qA6,qA7,1912294539,qD3,qA5,qA8,qA3,qA1,qA0,797167643,qB3,647369686,qA4]⟩,⟨[Xsa,X0,Xl0,Xc,X1,X6,Xe,X8,Xk,X19,Xl,X2i,Xql,X33,X3s],[1,qA2,qA6,638941220,qD8,qC1,qC2,qA3,qA1,qA0,4466544012,2233273906,629001722,qA7,qA4]⟩,⟨[Xsa,X0,Xl0,Xlo,Xc,X1,X6,Xe,Xk,X19,Xl,X2i,Xql,Xft,X1p1],[1,qA2,qA6,qA7,638941220,qD8,qC1,qC2,qA1,qA0,4466544012,2233273906,629001722,qA3,qA4]⟩,⟨[Xsa,X0,Xl0,Xlo,Xc,X6,Xe,X8,Xk,X19,Xl,X2i,Xvy,Xi,X2pp],[1,qA2,qA6,qA7,801690364,qC1,qC2,qA3,qA1,qA0,4303794868,2233273906,qA4,qD8,491240202]⟩,⟨[Xsa,X0,Xl0,Xlo,Xc,X6,Xe,X8,X1w,Xl,Xvy,Xec,Xi,X1p2,Xjq],[4,qE3,340031000,78990300,3206761456,38525218324,4681532728,qE4,3188672172,9344974572,551046080,7870204900,12772764372,2590417,80000000800]⟩,⟨[Xsa,X0,Xl0,Xlo,X9,X5,Xd,Xe,X8,Xa,X19,Xvy,Xec,X1p2,Xjp],[2,qA9,qB1,qB4,12986741148,107594936700,41603369524,qB5,qB0,qA1,qA5,qB2,23197711612,4816947499,56193491400]⟩,⟨[Xsa,X0,Xl0,Xlo,X1,X6,X8,Xa,X19,X11z,Xvy,Xec,Xi,X1ie,Xj9],[4,qE3,340031000,78990300,3206763056,43206751052,qE4,78405664714,1594336086,1167792765,551046080,20421940928,40843869856,17233268756,17233270356]⟩,⟨[Xsa,X0,Xl0,Xlo,X1,X6,X8,Xa,X19,X2i,Xvy,Xec,Xi,X1p2,X4b],[2,qA9,qB1,qB4,1603380728,qB5,qB0,qA1,qA5,800,qB2,10210970464,20421934928,1570262212,8616635178]⟩]
private theorem K1:FQ.allOk 14 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[⟨[Xsa,X0,Xl0,Xlo,X5,Xd,X6,Xe,X8,Xa,X19,X11z,Xvy,X92,X2h],[2,qA9,qB1,qB4,8607597336,8607589736,16497889894,5105485632,qB0,qA1,qA5,982480404,qB2,6699821718,10210970464]⟩,⟨[Xsa,X0,Xl0,Xlo,Xc,X1,X6,X8,Xa,X19,X11z,Xvy,Xi,X92,Xn0],[2,qA9,qB1,qB4,10210970464,1603381528,qB5,qB0,qA1,qA5,982480404,qB2,20421934928,1594336086,10210971264]⟩,⟨[Xsa,X0,Xl0,Xlo,X1,X6,X8,Xa,X11z,Xvy,X1j,Xel,Xo,X3z,X2o],[1,qA2,qA6,qA7,801690764,qA8,qA3,qA0,491240202,qA4,10210967464,2552742816,qA5,5105485232,qC3]⟩,⟨[Xsa,X0,Xl0,Xlo,Xd,X6,X8,Xa,X4i,X11z,Xvy,X1j,Xo,X3z,Xhc],[1,qA2,qA6,qA7,3506626825,qA8,qA3,qA0,qB3,491240202,qA4,-2709462582,qA5,5105485232,qA5]⟩]
private theorem K4:FQ.allOk 14 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[⟨[Xsa,X0,X1,X6,X8,Xa,X2e,X3,X4,Xj,Xd0,X1j,Xgb,Xo,X3z,X5c],[1,qA2,801690764,qA8,qA3,qA0,-6897796333,qA6,qA7,qA4,qB3,10210967464,qB3,qA5,5105485232,9413803221]⟩,⟨[Xsa,X0,X6,Xe,X8,Xa,X19,Xl,Xm,Xf,X2e,X3,X4,Xj,Xqz,X7v],[2,qA9,20200725996,1402649530,qB0,39394512113,605488287,5610604120,191679756,4408686588,3236953292,qB1,qB4,qB2,5610611720,2805305860]⟩,⟨[Xsa,X0,Xl0,Xlo,Xc,X6,Xe,X8,Xa,X19,Xl,X11z,Xvy,Xi,Xqz,X7v],[2,qA9,qB1,qB4,6069928540,qD6,qD9,qB0,qA1,qA5,4141041924,2099117357,qB2,qE1,8933095624,qE0]⟩,⟨[Xm8,X33,X3s,Xd,X4a,X6,Xe,X3,Xk,X19,Xr,Xr1,Xft,Xh,X20f,Xvv],[1,qA6,qA7,2412547439,804939294,9633894998,1167792765,qA3,40438833893,qA0,1236001536,qA2,3022671004,qC9,qA4,1964960808]⟩,⟨[Xm8,X33,X3s,Xd,X6,Xe,X3,Xk,X19,Xr,Xr1,Xft,Xh,X1ji,Xlh,Xvv],[2,qB1,qB4,4825094878,qD6,qD9,qB0,78731163002,40000000400,325498288,qA9,7118594400,3782494858,141366491,qB2,qE0]⟩,⟨[Xm8,X3s,Xd,X6,Xe,X3,Xk,X19,Xr,Xr1,Xft,Xh,Xvf,X4,Xlh,Xvv],[2,qB4,4825094878,qD6,qD9,qB0,78731163002,40000000400,325498288,qA9,7118594400,3782494858,141366491,qB1,qB2,qE0]⟩,⟨[Xm8,X33,X3s,X1,X6,X3,Xk,X19,Xr,Xr1,Xh,Xjn,Xxr,X4r,X1sb,Xlh],[2,qB1,qB4,4945546110,21383210388,qB0,93944279094,40000000400,15538614380,qA9,4002659996,220165138,1814501224,7735974626,1184656803,qB2]⟩,⟨[Xm8,X0,Xg,X6,Xe,X3,X1e,Xk,X19,Xh,Xv,X3o,Xow,X1jm,X1u3,X12v],[1,qA2,855988848,qC1,qC2,qA3,179273533,qA1,qA0,2070520962,282732982,1198011525,1225842646,qA6,qA7,qA4]⟩,⟨[Xm8,X0,Xd,X6,Xe,X3,Xk,X19,Xh,Xow,X13v,X4,X5w,X74,X3xc,Xi],[2,qA9,358547066,qD6,qD9,qB0,78405664714,40000000400,3782494858,2451685292,141366491,qB1,qB4,qB2,qE0,qE1]⟩,⟨[Xm8,X0,X33,X5,Xd,Xe,X3,Xa,X19,Xh,Xow,Xgz,Xj,Xxx,Xzj,X3xd],[2,qA9,qB1,107594936700,37820874666,qB5,qB0,qA1,qA5,3782494858,2451685292,-4541424459,qB4,qB2,23197711612,56193491400]⟩,⟨[Xm8,X0,X33,X6,Xe,X3,Xa,X19,Xh,Xow,Xgz,Xj,Xxx,Xi,X34f,X3xe],[8,2548736272,680062000,75641749332,10771752772,2533676736,156811329428,3188672172,15129979432,9806741168,744739497,157980600,1102092160,23470749192,2151282396,17149097116]⟩,⟨[Xm8,X0,X3s,Xd,X6,X3,Xk,X19,Xr,Xh,Xu,X7x,Xow,Xfe,X4,Xxx],[1,qA2,qA7,444996214,qA8,qA3,40377734460,qA0,1174902103,3061630611,1382359634,585191591,3566609010,qD4,qA6,qA4]⟩,⟨[Xm8,X0,X33,X3s,Xd,X6,X3,Xk,X19,Xr,Xh,Xu,X7x,Xow,Xlh,X17z],[1,qA2,qA6,qA7,444996214,qA8,qA3,40377734460,qA0,1174902103,3061630611,1382359634,585191591,3566609010,qA4,647369686]⟩,⟨[Xm8,X33,X3s,Xd,X6,X3,Xk,X19,Xr,Xh,Xu,X7x,X116,Xs0,X74,X2pq],[3,255023250,59242725,1334988642,32405063289,950128776,121133203380,60000000600,3524706309,9184891833,4147078902,1755574773,10062642962,qA2,413284560,1942109058]⟩]
private theorem K0:FQ.allOk 15 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[⟨[Xsa,X0,X6,X8,Xa,X19,X1ow,Xl,Xf,X2e,X3,X4,Xj,Xd0,Xj8,Xi,X1ty],[2,qA9,qB5,qB0,qA1,qA5,qD3,4303794468,5907175996,-7888416670,qB1,qB4,qB2,qD3,7013254450,4303788468,qD3]⟩,⟨[Xsa,X0,Xl0,Xlo,X1,X6,X8,Xa,X19,X1ow,Xl,Xvy,Xi,X1p2,Xd0,X1ty,X1if],[4,qE3,340031000,78990300,23628703984,43206751052,qE4,78405664714,1594336086,17233270356,20421940928,551046080,20421928928,7448842413,17233270356,17233270356,37655212884]⟩,⟨[Xm8,X33,X3s,X5,Xd,X1i,X6,Xe,X3,Xk,X19,Xr1,Xft,Xh,Xb3,X20f,Xbd],[10,qD2,qD0,qD1,qB8,qB6,qC6,qC7,qC4,qC0,qB7,qB9,17726780752,qC8,1562491161,qC5,qB6]⟩,⟨[Xm8,X33,X3s,X5,Xd,X1i,X6,Xe,X3,Xk,X19,Xr1,Xft,Xh,X1ji,Xlh,Xbd],[10,qD2,qD0,qD1,qB8,qB6,qC6,qC7,qC4,qC0,qB7,qB9,17726780752,qC8,2940106361,qC5,qB6]⟩,⟨[Xm8,X3s,X9,X6,Xe,X3,Xk,X19,X10,Xr1,Xft,Xh,X1a9,Xvf,X4,Xlh,Xbd],[6,118485450,1142561338,54596142700,10213983878,1900257552,249593132442,120000001200,qE1,1911552204,4140588528,15617823172,5412899936,1222773823,510046500,826569120,qE1]⟩,⟨[Xm8,X0,Xd,X6,Xe,X3,Xk,X19,Xr,Xft,Xh,Xv,X4,X5w,X205,X88,Xiu],[1,qA2,2412547439,qC1,qC2,qA3,39365581501,qA0,qD8,3240705166,qC9,282732982,qA6,qA7,qD5,qA4,qD5]⟩,⟨[Xm8,X0,Xd,X6,Xe,X3,Xk,X19,Xr,Xft,Xh,Xv,X207,Xw9,Xj,X20h,Xiu],[1,qA2,2412547439,qC1,qC2,qA3,39365581501,qA0,qD8,3240705166,qC9,282732982,qD5,qA6,qA7,qA4,qD5]⟩,⟨[Xm8,X0,Xd,X6,Xe,X3,Xk,X19,Xr,Xft,Xh,Xv,X208,Xw9,Xn4,X12v,Xiu],[1,qA2,2412547439,qC1,qC2,qA3,39365581501,qA0,qD8,3240705166,qC9,282732982,qD5,qA6,qA7,qA4,qD5]⟩,⟨[Xm8,Xd,X6,Xe,X3,X1e,Xk,X19,Xr1,Xh,Xv,X3o,X1u4,X1l1,X1p3,X2pr,Xiu],[1,284846247,qC1,qC2,qA3,654984016,qA1,qA0,qA2,2546231445,282732982,817733160,qA6,qA7,613862848,qA4,380278365]⟩,⟨[Xm8,X0,X3s,X5,Xd,Xe,X3,Xk,X19,Xft,Xh,X5e,X7k,X36,Xvf,X4,Xlh],[6,1911552204,118485450,183598540428,43869489162,18414703354,1900257552,235216994142,120000001200,39040367348,34545196186,23197711612,75789627752,-23197711612,16921989367,510046500,826569120]⟩,⟨[Xm8,X0,X33,X3s,X5,X1i,X6,Xe,X3,Xk,X19,Xft,Xh,X5e,X36,Xuo,X1ds],[10,qB9,qD2,qD0,qD1,2673812482,78463440234,8101775488,qC4,qC0,qB7,qD7,29638305244,qB8,qE5,2940106361,qC5]⟩,⟨[Xm8,X0,X5,Xd,X1i,X3,Xk,X19,Xft,Xh,X5e,X36,X13v,X4,X5w,X74,X3xf],[4,qE3,85569620244,10831622754,25973480696,qE4,156811329428,80000000800,90250341860,29168365242,qB5,-47576856222,8212209019,340031000,78990300,551046080,70361664746]⟩,⟨[Xm8,X0,Xd,X6,Xe,X3,Xa,Xft,Xh,X36,X13v,X4,X5w,X74,X1j,X6t,Xo],[10,qB9,qB8,qC6,qC7,qC4,qB7,qD7,qC8,qE5,2940106361,qD2,qD0,qC5,-2839056372,qE5,7971680430]⟩,⟨[Xm8,X0,X33,X5,Xd,X1i,X3,Xk,X19,Xft,Xh,X5e,X36,Xgz,Xj,Xxx,X1na],[4,qE3,340031000,85569620244,10831622754,25973480696,qE4,156811329428,80000000800,90250341860,29168365242,qB5,-47576856222,8212209019,78990300,551046080,70361664746]⟩,⟨[Xm8,X0,X33,Xd,X6,Xe,X3,X10,Xh,X36,Xow,Xgz,Xj,Xxx,Xzj,Xi,Xjq],[1,qA2,qA6,356421987,9277007673,1524680090,qA3,265722681,qC9,-265722681,694397284,114970359,qA7,qA4,1790402771,1598855007,qA0]⟩,⟨[Xm8,X0,X33,X1,X6,X3,Xk,X19,X36,Xow,Xgz,Xj,Xxx,Xzj,Xi,X2c,X124],[1,qA2,qA6,801690764,qA8,qA3,qA1,qA0,qB3,9842477824,qD4,qA7,qA4,11305050650,10210967464,qB3,qC9]⟩]
private theorem K2:FQ.allOk 16 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[⟨[Xm8,X0,X33,X1,X5,X6,X3,Xk,X19,Xh,X36,Xow,Xgz,Xj,Xxx,X2c,Xyd],[1,qA2,qA6,12106741414,1094083186,qA8,qA3,qA1,qA0,11305050650,qB3,9842477824,qD4,qA7,qA4,qB3,9413803221]⟩,⟨[Xm8,X0,X33,Xc,X1,X5,X6,Xe,X3,Xa,X19,Xft,X36,Xgz,Xj,Xxx,X137],[2,qA9,qB1,23016792014,4792053700,13399651036,9798068176,11805307350,qB0,qA1,qA5,24347601580,qE5,4607914303,qB4,qB2,qB6]⟩,⟨[Xm8,X0,X33,X1,X6,X3,Xa,Xh,X36,Xow,Xgz,Xj,Xxx,X1j,X6t,Xo,Xyd],[1,qA2,qA6,12106741414,qA8,qA3,qA0,11305050650,qB3,9842477824,qD4,qA7,qA4,-1094083186,qB3,qA5,9413803221]⟩,⟨[Xm8,X0,X33,X3s,Xd,X6,X3,Xk,X19,Xh,X4p,X36,Xu,Xow,Xzk,Xlh,Xi],[1,qA2,qA6,qA7,444996214,qA8,qA3,qA1,qA0,3061630611,1170383182,3511149546,qA5,3566609010,647369686,qA4,3515668467]⟩,⟨[Xm8,X0,X33,X3s,Xd,X6,X3,Xa,Xh,X36,Xu,Xow,Xzk,Xlh,X1j,X6t,Xo],[1,qA2,qA6,qA7,444996214,qA8,qA3,qA0,qC9,1170383182,3137934407,3566609010,647369686,qA4,-4677013807,1170383182,qA5]⟩,⟨[Xm8,X33,X3s,Xd,X6,Xe,X3,Xk,X19,Xh,X4p,X5e,X36,Xu,X190,X5r,X74],[21,1785162750,414699075,1765574687,183003394800,10547005401,6650901432,823259479497,420000004200,61326583237,4967865817,16642521411,-1738923960,10645012893,-4297048336,-6690432714,2892991920]⟩,⟨[Xm8,X33,X3s,X5,X1i,X6,Xe,X3,Xk,X19,Xh,X5e,X36,X116,Xs0,X74,X2ps],[30,2550232500,592427250,8517169116,8021437446,235390320702,24305326464,9501287760,1176084970710,600000006000,88914915732,32177492862,-40198930308,-49994421916,qB9,4132845600,8820319083]⟩,⟨[Xm8,X6,Xe,X3,Xk,X19,Xh,X4p,X5e,X36,Xu,X116,Xs0,X74,X1l0,X4,X5w],[84,710826682956,42188021604,26603605728,3293037917988,1680000016800,252368631696,16340313894,77163533766,-28142592084,31986603450,-36516811384,8920576952,11571967680,5296724061,7140651000,1658796300]⟩,⟨[Xm8,X33,X3s,Xd,X6,Xe,X3,Xk,X19,Xr1,Xh,X4p,X5e,X36,Xu,X123,X74],[21,1785162750,414699075,1765574687,183003394800,10547005401,6650901432,823259479497,420000004200,2393384378,61326583237,4967865817,16642521411,-1738923960,10645012893,4297048336,2892991920]⟩]
private theorem K3:FQ.allOk 16 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[⟨[Xm8,X0,X5,Xd,X1i,X6,Xe,X3,Xk,X19,Xft,Xh,Xv,X4,X5w,X120,X88,X16m],[10,qB9,qD1,qB8,qB6,qC6,qC7,qC4,qC0,qB7,qD7,qC8,11760425444,qD2,qD0,qC3,qC5,qC3]⟩,⟨[Xm8,X0,X5,Xd,X1i,X6,Xe,X3,Xk,X19,Xft,Xh,Xv,X121,Xw9,Xj,X20h,X16m],[10,qB9,qD1,qB8,qB6,qC6,qC7,qC4,qC0,qB7,qD7,qC8,11760425444,qC3,qD2,qD0,qC5,qC3]⟩,⟨[Xm8,X0,X5,Xd,X1i,X6,Xe,X3,Xk,X19,Xft,Xh,Xv,Xye,Xw9,Xn4,X12v,X16m],[10,qB9,qD1,qB8,qB6,qC6,qC7,qC4,qC0,qB7,qD7,qC8,11760425444,qC3,qD2,qD0,qC5,qC3]⟩,⟨[Xm8,X5,Xd,X1i,X6,Xe,X3,Xk,X19,Xr1,Xh,Xv,X4,X5w,X2bk,X1p3,X2pu,X16m],[10,qD1,qB8,qB6,qC6,qC7,qC4,qC0,qB7,qB9,qC8,11760425444,255397041,qD0,594680459,17726780752,qC5,qC3]⟩]
private theorem K5:FQ.allOk 17 C7=true:=by decide +kernel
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
  ·rcases h.zeros60 with ⟨u0,u1⟩|⟨u0,u1⟩|⟨u0,u1,u4,v3⟩|⟨u0,u1,u4,v3⟩|⟨u0,u1,u4,v3⟩|⟨u0,u1,u4,v3⟩|⟨u0,u1,u4,v3⟩
   ·exact FQ.f14 K1 0 ζ m h.bi h.so h.cz re un ez ezr erz l j t d u0
   ·rcases step53 r 0 with s|s
    ·rcases step53 k (-1) with x|x;exact FQ.f14 K1 1 ζ m h.q.he.1 u7 h.q.hr h.so h.cz n ut ez l j t d x;exact FQ.f14 K1 2 ζ m u9 h.bi h.cz n re un ezr l j t d s x
    ·rcases h.vCases with x|⟨x,v5,y1,y2,y3,v9⟩
     ·rcases splitGap53 (remAeps73 a) (by decide) 0 with u3|u3;exact q0 K2 0 ζ m h.bi h.cz n ut ay ez erz l j t d u1 s x u3;rcases step53 e 0 with v1|v1;exact FQ.f14 K1 3 ζ m v2 h.bi h.so h.cz n ut l j t d s x v1;exact FQ.f14 K1 4 ζ m u7 h.bi h.cz n ut ez erz l j t d s v1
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
  ·rcases splitGap53 h.q.hp (by decide) 7 with u0|u0
   ·exact FQ.f6 K6 0 u7 ez kwz l u0
   ·rcases h.vCases with s|⟨s,y4,y5,y0,y6,v7⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with x|x;exact FQ.f14 K1 11 ζ m y o u8 h.bi h.so h.cz un ut ez kwz j s x;rcases h.zeros60 with ⟨u3,u2⟩|⟨u3,u2⟩|⟨u3,u2,u5,v4⟩|⟨u3,u2,u5,v4⟩|⟨u3,u2,u5,v4⟩|⟨u3,u2,u5,v4⟩|⟨u3,u2,u5,v4⟩;exact FQ.f14 K1 12 ζ m y o u8 h.bi h.so h.cz uk ez j u0 s x u3;rcases splitGap53 (remAeps73 a) (by decide) 0 with v1|v1;rcases step53 r 16 with u6|u6;rcases step53 k (-1) with v0|v0;exact FQ.f14 K1 13 ζ m y o h.q.he.1 u7 v2 h.so h.cz n ut j u0 x v0;exact FQ.f14 K1 14 ζ m y o u9 h.bi h.cz n ut l j u0 s u6 v0;exact q0 K2 1 ζ m y o u9 h.bi h.cz n ut ay ez j s x u2 v1 u6;rcases step53 w 0 with u6|u6;exact FQ.f14 K1 15 ζ m y o u9 h.bi h.cz n ut kwz j u0 s x u6;rcases step53 k 0 with v0|v0;rcases step53 e 0 with v6|v6;exact FQ.f14 K4 0 ζ m y o u7 v2 h.bi h.so h.cz n ut l j u6 v6;exact FQ.f6 K6 1 u7 h.b0 h.so ez u6 v0 v6;exact FQ.f14 K4 1 ζ m y o u8 u9 h.bi h.cz n ut l j s u6 v0;exact w0 K0 2 ζ m y o u8 h.bi h.so h.cz n ut ez l j s u2 u5;exact w0 K0 2 ζ m y o u8 h.bi h.so h.cz n ut ez l j s u2 u5;exact w0 K0 2 ζ m y o u8 h.bi h.so h.cz n ut ez l j s u2 u5;exact w0 K0 2 ζ m y o u8 h.bi h.so h.cz n ut ez l j s u2 u5;exact w0 K0 2 ζ m y o u8 h.bi h.so h.cz n ut ez l j s u2 u5
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv s
     rcases h.neg hz with x|⟨x,v5⟩;exact FQ.f14 K4 2 ζ m y o u9 h.bi h.cz n l j s y0 v7 ve x;exact FQ.f14 K4 3 ζ m y o v2 h.bi h.cz n kz l j s v7 ve v5
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases costs53 cost hp with ⟨m,l⟩|⟨m,l,n⟩|⟨m,l,n⟩|⟨m,l⟩;rcases hf with j|j;exact w0 K0 3 ζ h.q.hL s t h.q.hK h.bi h.so h.cz un ut uv cm hg ie l j;exact q0 K2 2 ζ h.q.hL s h.q.hv.1 t h.q.ha h.bi h.so h.cz un ut cm hg ie m l j;rcases hf with j|j;exact w0 K0 4 ζ h.q.hL s t h.bi h.so h.cz un ut uv cm hg ie l n j;exact q0 K2 3 ζ h.q.hL s h.q.hv.1 t h.q.ha h.bi h.so h.cz un ut cm hg ie l n j;rcases hf with j|j;exact w0 K0 5 ζ s t h.bi h.so h.cz un ut uv cm hg ie m l n j;exact q0 K2 4 ζ s h.q.he.1 h.bi h.so h.cz un ut av cm hg ie her m l n j;exact w0 K0 6 ζ h.q.hL s h.q.hi h.bi h.cz un ut uv cm ie ef gr hw m l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hv.2
  have m:=h.q.hc
  have n:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact FQ.f17 K5 0 ζ m n l h.q.ha h.bi h.so h.cz un ut hg ie hk hL hX wax0 wax1 j;exact q0 K2 5 ζ m l h.bi h.so h.cz un ut uv hg ie hk hL hX wax0 wax1 j;rcases nu with j|j;exact FQ.f17 K5 1 ζ m n l h.q.ha h.bi h.so h.cz un ut hg ie hk wax0 wax1 wax2 wax3 j;exact q0 K2 6 ζ m l h.bi h.so h.cz un ut uv hg ie hk wax0 wax1 wax2 wax3 j;rcases nu with j|j;exact FQ.f17 K5 2 ζ m n l h.q.ha h.bi h.so h.cz un ut hg ie hk wax0 wax1 wax2 wax3 j;exact q0 K2 7 ζ m l h.bi h.so h.cz un ut uv hg ie hk wax0 wax1 wax2 wax3 j;exact w0 K0 7 ζ m h.q.hr h.bi h.so h.cz re un ut ie hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact FQ.f17 K5 3 ζ n l h.q.ha h.bi h.so h.cz un ut cm ie hk hL hX lmu g0x0 y j;exact q0 K2 8 ζ l h.bi h.so h.cz re un ut cm ie hk rv lmu xmu g0x0 y j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Y2 0 o n u2 h.b0 h.so hg hw l wax0
   ·exact FQ.f8 Y2 1 o n u2 h.b0 h.so hg hw l wax0
   ·exact q0 K2 9 ζ m d o n h.so h.cz un ut hg ie la hw l wax0 wax1 wax2
   ·exact q0 K2 10 ζ m s d o u2 h.bi h.so h.cz un ut hg ie la l wax0 wax1
   ·rcases step53 r 25 with j|j;exact q0 K2 11 ζ m o n u2 h.cz un ut hg ie la l wax0 wax1 wax2 wax3 j;rcases h.vCases with x|⟨x,u3,v3,v0,v4,u7⟩;exact w0 K0 8 ζ m n h.bi h.so h.cz un ut ie g0x0 wax0 wax1 wax2 wax3 j x;exact q0 K2 12 ζ m n h.bi h.so h.cz u4 hg ie l wax0 wax1 wax2 wax3 x u3 u7
   ·rcases step53 r 22 with j|j;exact q0 K2 13 ζ m s o n u2 h.cz un ut hg ie la l wax0 wax1 wax2 j;rcases h.vCases with x|⟨x,u3,v3,v0,v4,u7⟩;rcases h.highCash64 high with ⟨t,u5⟩|t|⟨t,u5,v1,v5⟩|⟨t,u5,v1,v5⟩;exact q0 K2 14 ζ m s n h.bi h.so h.cz av ie l g0x0 wax0 wax1 wax2 j x t;rcases splitGap53 h.q.hp (by decide) 11 with u0|u0;exact q0 K2 15 ζ m s h.q.hi h.bi h.cz un ut l g0x0 wax0 wax1 wax2 j x t u0;exact q0 K3 0 ζ m s h.q.hi o h.bi h.cz un ut ie l g0x0 wax0 wax1 wax2 t u0;rcases splitGap53 (remAeps73 a) (by decide) 0 with u0|u0;exact FQ.f2 Y9 0 ay u5 u0;rcases step53 k 20 with u6|u6;exact w0 K0 9 ζ m s o n h.so h.cz u4 ut ie g0x0 wax0 wax1 wax2 j u6;rcases step53 r 23 with u8|u8;exact FQ.f5 K7 0 hg l wax0 u5 u6 u8;exact w0 K0 10 ζ m s h.bi h.so h.cz u4 ut ie g0x0 wax0 wax1 wax2 x u6 u8;exact q0 K3 1 ζ m s h.q.he.2 h.q.hi o h.bi h.so h.cz u4 ut hg l wax0 wax1 wax2 v1;rcases splitGap53 h.q.hp (by decide) 11 with t|t;exact FQ.f6 K6 2 h.q.he.2 hg l wax0 u3 v0 t;exact q0 K3 2 ζ m s h.q.hi h.bi h.cz u4 ie l g0x0 wax0 wax1 wax2 x u3 u7 t
   ·exact w0 K0 11 ζ m d n h.bi h.cz un ut uv ie u1 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with j|⟨j,u9,v2,v7,v8,v6⟩;exact q0 K3 3 ζ m s d n h.bi h.cz un ut ie lm l u1 g0x0 wax0 wax1 j;exact q0 K3 4 ζ m s d n h.bi h.cz u4 ie l u1 g0x0 wax0 wax1 j u9 v6
    ·exact w0 K0 12 ζ m s d n h.bi h.cz un ut uv ie u1 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 K3 5 ζ s d n h.bi h.so h.cz un ut ie lm la l u1 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with j|⟨j,u9,v2⟩|j;exact q0 K3 6 ζ s d o u2 h.bi h.so h.cz un ut ie la l g0x0 g0x1 y j;exact q0 K3 7 ζ h.bi h.so h.cz un ut ie lm la l u1 g0x0 g0x1 y j u9 v2;exact w0 K0 13 ζ s d n h.bi h.cz un ut uv ie u1 high.w5 g0x0 g0x1 y j
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 K3 8 ζ s d n h.bi h.so h.cz un ut cm ie lm la l u1 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71ScoreCaseP32x60x828p2r0

section ProofsLocalP64At128x65
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalP64At128x65

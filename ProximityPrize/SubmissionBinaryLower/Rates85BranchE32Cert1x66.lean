import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → f0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → g0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → p0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18 → r0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q1
private def qA0:Int:=9771843534
private def qA1:Int:=1775103916
private def qA2:Int:=16217342699
private def qA4:Int:=571441418
private def qA5:Int:=558753570
private def qA7:Int:=2773566288
private def qB5:Int:=14229325951
private def qB9:Int:=3654620372
private def qC7:Int:=548192364
private def qE5:Int:=16174915612
private def qE6:Int:=3336604724
private def qF2:Int:=5481923640
private def qF3:Int:=2264253498
private def qF6:Int:=159999988000
private def qF7:Int:=5358084390
private def qF9:Int:=28239791280
private def qG5:Int:=898606422
private def qG6:Int:=4885921767
private def qG7:Int:=887551958
private def qG8:Int:=285720709
private def qG9:Int:=279376785
private def qH2:Int:=994008374
private def qH3:Int:=1386783144
private def qI1:Int:=8087457806
private def qI7:Int:=2679042195
private def qI8:Int:=1132126749
private def qK0:Int:=3396380247
private def qK1:Int:=1347909633
private def qK2:Int:=3248227542
private def qK8:Int:=19096666699
private def qK9:Int:=48859217670
private def qL0:Int:=21470838118
private def qL4:Int:=23079875683
private def qL7:Int:=449303211
private def qL9:Int:=1096384728
private def qM1:Int:=9796092732
private def qN1:Int:=19353591640
private def qN2:Int:=24262373418
private def qN3:Int:=16549147195
private def qN4:Int:=8875519580
private def qN5:Int:=2857207090
private def qN6:Int:=2793767850
private def qN9:Int:=2196778932
private def qO4:Int:=19543687068
private def qO5:Int:=30444914684
private def qP4:Int:=48524746836
private def qQ2:Int:=3265364244
private def qQ3:Int:=1624113771
private def qR3:Int:=3550207832
private def qR4:Int:=1142882836
private def qR5:Int:=2192769456
private def qR6:Int:=1117507140
private def qR7:Int:=6159778435
private def qR8:Int:=3654615760
private def qR9:Int:=1827307880
private def qS0:Int:=1644577092
private def qT8:Int:=2929038576
private def qT9:Int:=92319502732
private def qU0:Int:=6792760494
private def qU1:Int:=4393557864
private def qU2:Int:=2695819266
private def qU3:Int:=7322596440
private def qV4:Int:=5547132576
private def qV5:Int:=1988016748
private def qW3:Int:=2440865480
private def qW8:Int:=64869370796
private def qW9:Int:=13867831440
private def qX0:Int:=18273101860
private def qX1:Int:=30289371642
private def qY3:Int:=732259644
private def qY4:Int:=32349831224
private def qY5:Int:=10716168780
private def qY6:Int:=33098294390
private def qY7:Int:=78916422869
private def qY8:Int:=19592185464
private def qZ2:Int:=121779658736
private def qZ3:Int:=45682697
private def qZ4:Int:=171870000291
private def kA7:Int:=236749268607
private def kB0:Int:=2145318916
private def kB1:Int:=2985081712
private def kB2:Int:=5758648000
private def kB3:Int:=1439662000
private def kC4:Int:=4528506996
private def kC5:Int:=1797212844
private def kC6:Int:=3661298220
private def kD1:Int:=10506990838
private def kD2:Int:=91365394
private def kD3:Int:=29315530602
private def kD4:Int:=17485892389
private def kE7:Int:=15757279243
private def kE8:Int:=72076291282
private def kG2:Int:=162585615440
private def kG3:Int:=157832845738
private def kG6:Int:=3976033496
private def kG7:Int:=1827310186
private def kG8:Int:=1714324254
private def kG9:Int:=5325311748
private def kH0:Int:=1676260710
private def kH1:Int:=2662655874
private def kH2:Int:=2982025122
private def kH8:Int:=3279338470
private def kH9:Int:=1464519288
private def kI0:Int:=61021637
private def kI1:Int:=5284286352
private def kI2:Int:=99421257196
private def kI3:Int:=50167485840
private def kI4:Int:=31002850016
private def kK1:Int:=69239627049
private def kK2:Int:=16999392260
private def kK3:Int:=10568572704
private def kK9:Int:=274096182
private def kL0:Int:=-114580000194
private def kL1:Int:=857162127
private def kL2:Int:=838130355
private def kL6:Int:=366129822
private def kL7:Int:=-157832845738
private def kM2:Int:=7565865726
private def kM9:Int:=4961152419
private def kN0:Int:=9676795820
private def kN7:Int:=908681149260
private def kN8:Int:=479724351996
private def kN9:Int:=105329734492
private def kO0:Int:=363133147184
private def kO1:Int:=318712451748
private def kO2:Int:=401919440388
private def kO3:Int:=324346853980
private def kO4:Int:=293155306020
private def kP0:Int:=131026684412
private def kP1:Int:=105685727040
private def kP2:Int:=795426446532
private def kP3:Int:=485399560768
private def kP4:Int:=348459076176
private def kP5:Int:=509201607876
private def kP6:Int:=461597513660
private def kP7:Int:=485247468360
private def kP8:Int:=195921854640
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay72PriceProofF6463x81tr1
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[⟨[X3d,X2m,Xof],[1,2,1]⟩,⟨[Xw,X126,X127],[2,1,1]⟩,⟨[Xym,X18f,X18g],[2,1,1]⟩,⟨[Xw,X18h,X18i],[2,1,1]⟩,⟨[Xhw,X3d,Xl6],[1,1,1]⟩]
private theorem K1c:FQ.allOk 2 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[⟨[X1,Xdx,Xdy,X1gc,X16f],[4,4,4,1,4]⟩,⟨[X1,X1y,X5,Xne,Xtt,Xwa,X1nc],[3,2,3,4,1,1,6]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩]
private theorem K17:FQ.allOk 6 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[⟨[Xbn,X0,X1,X6k,X6,X3,Xa,X8,Xk,X1r,Xm,Xf,X2e,X4,Xj,X18],[1,qG6,8433765785,80,qH3,10,qC7,qH2,6584485902,9632856957,6584485822,8637971520,-6402957404,qG7,qG8,qG9]⟩,⟨[Xbn,X0,X1h,X1q,Xc,X1,X6,X3,Xa,X2,Xl,X4i,X2i,X2s,Xb,Xyz],[4,qO4,qR3,qR4,46745374460,60073002908,qV4,40,qR5,32434685398,52675882736,34551888000,qW8,qR6,28458651902,qR7]⟩,⟨[Xbn,X0,X1h,X1q,X9,X1,X6,X3,Xa,X2,X2s,Xb,Xec,Xqd,Xi,X4b],[2,qA0,qA1,qA4,800,53409189484,qA7,20,qL9,qA2,qA5,qB5,49710629398,9347768132,60889829368,17275944000]⟩,⟨[Xbn,X0,X1h,X1q,Xc,X5,X7,Xe,X3,Xa,X2,Xl,Xbk,X2s,Xb,X92],[4,qO4,qR3,qR4,62654880546,113829235506,44163496822,49710629398,40,qR5,32434685398,36766376650,qR7,qR6,28458651902,114580000194]⟩,⟨[Xbn,X0,X1h,X1q,X1,X6,X3,Xa,X8,Xbk,X2s,X2o,X1j,Xel,Xo,X3z],[4,qO4,qR3,qR4,106818378968,qV4,40,qR5,kG6,qR7,qR6,114580000194,qZ2,49710629398,qW8,kI2]⟩,⟨[Xbn,X0,X1h,X1q,X1,X6,X3,Xa,X2,X2i,X2s,Xb,Xec,Xqd,X65,Xi],[2,qA0,qA1,qA4,53409188684,qA7,20,qL9,qA2,800,qA5,qB5,49710628598,9347767932,17275944000,60889829368]⟩,⟨[Xbn,X0,X1h,X1q,X1,X6,X3,Xa,X8,X4i,Xbk,X2s,Xhc,X1j,Xo,X3z],[4,qO4,qR3,qR4,72266490968,qV4,40,qR5,kG6,34551888000,qR7,qR6,qW8,-12193488060,qW8,kI2]⟩,⟨[Xbn,X0,X1h,X1q,Xc,X1,X4a,X6,X3,Xa,X2i,X2s,Xi,Xo,X52,Xyz],[4,qO4,qR3,qR4,kI2,7397120172,34551888000,qV4,40,qR5,qW8,qR6,qZ2,56917303804,kG6,qR7]⟩,⟨[Xbn,X0,X1h,X1q,Xc,X1,X7,Xe,X3,Xa,X2s,Xi,Xo,Xec,X52,Xqd],[1,qG6,qG7,qG8,5758647600,19453405886,1492540856,2879324000,10,qC7,qG9,18927618684,qB5,qK8,qH2,3234222066]⟩,⟨[Xbn,X0,X1h,X1q,Xc,X1,X6,X3,Xa,X1w,Xbk,X2s,Xi,X41,X2o,X111],[4,qO4,qR3,qR4,kI2,7397120172,qV4,40,qR5,99421258796,qR7,qR6,qZ2,42503954992,qW8,kG6]⟩,⟨[Xbn,X0,X1h,X1q,Xc,X1,X6,X3,Xa,X17,X1w,X2i,X2s,Xi,Xyo,Xyz],[4,qO4,qR3,qR4,kI2,7397120172,qV4,40,qR5,22365415804,34551888000,qW8,qR6,qZ2,kG6,qR7]⟩,⟨[Xbn,X0,X1h,X1q,Xc,X1,X6,X3,Xa,X17,X1w,X2s,Xi,Xec,Xyo,Xqd],[1,qG6,qG7,qG8,8637971600,18066622742,qH3,10,qC7,5591353951,8637972000,qG9,qO5,qA2,qH2,2514391066]⟩]
private theorem Ky:FQ.allOk 15 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[⟨[Xbn,X0,X1h,X1q,X9,X5,Xd,X6,X3,Xa,X2,Xf,X5a,X3h,Xx,Xb,Xt2],[2,qA0,qA1,qA4,145956085091,959221403185,661212490573,qA7,20,qL9,qA2,179449370990,qA2,30607382130,qA5,qB5,qA2]⟩,⟨[Xbn,X0,X1h,X1q,Xc,X1,X6,X3,Xs,X8,Xk,Xl,Xm,X3h,Xx,X2q,X5o],[1,qG6,qG7,qG8,4232164734,1823850564,qH3,10,16860857460,qH2,5253495419,8974076566,10735419059,5814111066,qG9,182730788,19601819280]⟩,⟨[Xbn,X0,X1h,X1q,X1,X5,X6,X3,X8,Xk,Xm,Xf,X16,X3h,Xx,X72,X2c],[1,qG6,qG7,qG8,1072659458,11042828454,qH3,10,qH2,5253495419,10735419059,12749414330,12334328590,kG7,qG9,kK9,2740961820]⟩,⟨[Xbn,X0,X1h,X1q,X9,X5,Xd,Xg,X6,X3,Xs,X2,Xf,X3h,Xx,Xb,X4d],[2,qA0,qA1,qA4,27866475442,31817899756,qE6,kD1,qA7,20,qF2,qA2,kI3,qB9,qA5,qB5,qC7]⟩,⟨[Xbn,X0,X1h,X1q,X5,Xg,X6,X3,Xs,X2,Xm,Xf,X3h,Xx,Xb,X89,X4o],[10,qK9,qN4,qN5,28199429940,65545834980,qW9,100,44092641820,22595334265,58491379230,107832909160,qX0,qN6,12655250525,834151181,1906810639]⟩,⟨[Xbn,X0,X1h,X1q,X9,X5,Xd,Xg,X6,X3,X2,Xf,X3h,Xx,Xb,X2z,X45],[2,qA0,qA1,qA4,11420704522,9890205196,qE6,13247952658,qA7,20,qA2,33721714920,qB9,qA5,qB5,8222885460,qC7]⟩,⟨[Xbn,X0,X1h,X1q,X5,Xd,Xg,X6,X3,Xs,X2,Xm,Xf,X3h,Xx,Xb,X5x],[2,qA0,qA1,qA4,5321874952,qE6,18273079600,qA7,20,qR8,13019584181,3197758518,qF9,qB9,qA5,11031567433,kD2]⟩,⟨[Xbn,X0,X1h,X1q,X9,X5,Xd,Xg,X6,X3,Xs,X2,Xf,X3h,Xx,Xb,X6x],[2,qA0,qA1,qA4,456857242,6235589436,qE6,qL0,qA7,20,qR9,qA2,31894407040,qB9,qA5,qB5,qZ3]⟩,⟨[Xbn,X0,X1h,X1q,X9,X1,Xg,X6,X3,X2,Xf,X16,X3h,Xx,Xb,X54,X2c],[2,qA0,qA1,qA4,13625827926,kB0,qL0,qA7,20,qA2,35926838324,14240647516,qB9,qA5,qB5,qC7,qF2]⟩,⟨[Xbn,X0,X1h,X1q,X9,Xd,Xg,X6,X3,Xs,X2,Xf,X16,X3h,Xx,Xb,X4d],[2,qA0,qA1,qA4,11957525564,qE6,kD1,qA7,20,qF2,qA2,34258535962,15908949878,qB9,qA5,qB5,qC7]⟩,⟨[Xbn,X0,X1h,X1q,Xg,X6,X3,Xs,X2,Xm,Xf,X3h,Xx,Xb,X2h,X89,X4o],[10,qK9,qN4,qN5,79645549950,qW9,100,44092641820,36695049235,44391664260,107832909160,qX0,qN6,26754965495,14099714970,834151181,1906810639]⟩,⟨[Xbn,X0,X1h,X1q,X9,Xg,X6,X3,X2,Xm,Xf,X3h,Xx,Xb,X2z,X2v,X45],[10,qK9,qN4,qN5,3182718285,107648299900,qW9,100,80787691055,299022440,151925550980,qX0,qN6,70847607315,16089891870,834151181,1906810639]⟩,⟨[Xbn,X0,X1h,X1q,Xd,Xg,X6,X3,Xs,X2,Xm,Xf,X3h,Xx,Xb,X2h,X5x],[2,qA0,qA1,qA4,qE6,20934017076,qA7,20,qR8,15680521657,536821042,qF9,qB9,qA5,13692504909,2660937476,kD2]⟩,⟨[Xbn,X0,X1h,X1q,X1,Xg,X6,X3,X2,Xm,Xf,X3h,Xx,Xb,X2h,X57,X2c],[2,qA0,qA1,qA4,kB0,30229561994,qA7,20,14012219295,2205123404,qF9,qB9,qA5,12024202547,2819942994,qC7,qF2]⟩,⟨[Xbn,X0,X1h,X1q,Xd,Xg,X6,X3,Xs,X2,Xm,Xf,X3h,Xx,Xb,X2h,X4o],[2,qA0,qA1,qA4,qE6,20934017076,qA7,20,qF2,15680521657,536821042,qF9,qB9,qA5,13692504909,4488245356,qC7]⟩,⟨[Xbn,X0,X1h,X1q,Xd,Xg,X6,X3,Xs,X2,Xf,X16,X3h,Xx,Xb,X2h,X6x],[2,qA0,qA1,qA4,qE6,qL0,qA7,20,qR9,qA2,28776612322,3117794718,qB9,qA5,qB5,2660937476,qZ3]⟩]
private theorem K0:FQ.allOk 16 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[⟨[Xbn,X0,X1h,X1q,X1,Xg,X6,X3,X2,X10,Xf,X3h,Xx,Xb,X2v,X2h,X4m],[10,qK9,qN4,qN5,2707964020,120731205310,qW9,100,72065754115,6013972920,149217586960,qX0,qN6,62125670375,1270248028,19448626290,1470713792]⟩,⟨[Xbn,X0,X1h,X1q,X1,Xg,X6,X3,X2,Xm,Xf,X3h,Xx,Xb,X2h,X4u,X2c],[2,qA0,qA1,qA4,318011036,26574946234,qA7,20,14012219295,2205123404,qF9,qB9,qA5,12024202547,992635114,kD2,qR8]⟩,⟨[Xbn,X0,X1h,X1q,X9,X5,Xd,Xg,X6,X3,Xs,X2,Xf,X3h,Xx,Xb,X59],[2,qA0,qA1,qA4,456857242,6235589436,qE6,qL0,qA7,20,qR9,qA2,31894407040,qB9,qA5,qB5,qZ3]⟩,⟨[Xbn,X0,X1h,X1q,X9,X1,X5,Xg,X6,X3,X2,Xf,X3h,Xx,Xb,X83,X54],[2,qA0,qA1,qA4,27866475442,kB0,28481295032,kD1,qA7,20,qA2,kI3,qB9,qA5,qB5,qF2,qC7]⟩,⟨[Xbn,X0,X1h,X1q,X1,X5,Xg,X6,X3,X2,Xm,Xf,X3h,Xx,Xb,X83,X57],[2,qA0,qA1,qA4,kB0,5639885988,16445771720,qA7,20,11192276301,5025066398,qF9,qB9,qA5,9204259553,qF2,qC7]⟩,⟨[Xbn,X0,X1h,X1q,Xg,X1i,X6,X3,X2,Xm,Xf,X3h,Xx,Xb,X2z,X2v,X4m],[10,qK9,qN4,qN5,109062841360,1414541460,qW9,100,80787691055,299022440,151925550980,qX0,qN6,70847607315,13260808950,904878254,1836083566]⟩,⟨[Xbn,X0,X1h,X1q,Xg,X6,X3,X1e,X2,X1r,Xm,Xf,X3h,Xx,Xb,X83,X4u],[2,qA0,qA1,qA4,18273079600,qA7,20,674624078,13853213777,318011036,2205123404,qF9,qB9,qA5,11865197029,qR8,kD2]⟩,⟨[Xbn,X0,X1h,X1q,Xg,X6,X3,X1e,X2,Xm,Xf,X3h,Xx,Xb,X2z,X83,X59],[2,qA0,qA1,qA4,19663750094,qA7,20,992635114,16157538211,59804488,30385110196,qB9,qA5,14169521463,754648422,qE6,qZ3]⟩,⟨[Xbn,X0,X1h,X1q,X5,Xg,X6,X3,X1e,X2,Xl,Xf,X3h,Xx,Xb,X2z,X73],[2,qA0,qA1,qA4,9890205196,3336605524,qA7,20,9911347134,qA2,qE6,33721714920,qB9,qA5,qB5,8222885460,qC7]⟩,⟨[Xbn,X0,X1h,X1q,X9,X1,X5,Xg,X6,X3,X2,Xf,X3h,Xx,Xb,X54,X2c],[2,qA0,qA1,qA4,27866475442,kB0,28481295032,qL0,qA7,20,qA2,kI3,qB9,qA5,qB5,qC7,qF2]⟩,⟨[Xbn,X0,X1h,X1q,Xd,Xg,X6,X3,Xs,X1e,X2,Xf,X3h,Xx,Xb,Xi,X4o],[2,qA0,qA1,qA4,qE6,16445771720,qA7,20,qF2,5025066398,qA2,qF9,qB9,qA5,qB5,1073642084,qC7]⟩,⟨[Xbn,X0,X1h,X1q,X9,X5,Xd,Xg,X6,X3,X2,Xf,X3h,Xx,Xb,X2t,X45],[22,107490278874,19526143076,6285855598,35176009682,59454944396,20256881044,236179219298,30509229168,220,178390769689,354493093200,40200824092,6146289270,156522585461,qS0,4385538912]⟩,⟨[Xbn,X0,X1h,X1q,X9,Xd,X6,X3,Xs,X1e,X2,Xf,X3h,Xx,Xb,Xi,X5x],[2,qA0,qA1,qA4,18273079600,qE6,qA7,20,qR8,qL0,qA2,qF9,qB9,qA5,qB5,1073642084,kD2]⟩,⟨[Xbn,X0,X1h,X1q,X6,X3,Xs,X1e,X2,Xl,Xf,X16,X3h,Xx,Xb,Xi,X6x],[2,qA0,qA1,qA4,qA7,20,qR9,qL0,qA2,qE6,6630106956,25264300084,qB9,qA5,qB5,44293010732,qZ3]⟩,⟨[Xbn,X0,X1h,X1q,Xg,X6,X3,X1e,X2,X1r,Xf,X3h,Xx,Xb,Xi,X57,X2c],[2,qA0,qA1,qA4,27409619000,qA7,20,2879747482,15144683241,kB0,qF9,qB9,qA5,13156666493,4410246808,qC7,qF2]⟩,⟨[Xbn,X0,X1h,X1q,Xg,X6,X3,Xs,X1e,X2,Xl,Xf,X3h,Xx,Xb,Xi,X4o],[2,qA0,qA1,qA4,19782376444,qA7,20,qF2,1688461674,qA2,qE6,qF9,qB9,qA5,qB5,1073642084,qC7]⟩]
private theorem K6:FQ.allOk 16 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[⟨[Xbn,X0,X1h,X1q,Xd,Xg,X6,X3,Xs,X2,Xl,Xf,X3h,Xx,Xb,Xi,X5x],[2,qA0,qA1,qA4,138846206,qL0,qA7,20,qR8,qA2,3197758518,qF9,qB9,qA5,qB5,1073642084,kD2]⟩,⟨[Xbn,X0,X1h,X1q,X9,X5,Xd,Xg,X6,X3,X2,Xf,X3h,Xx,Xb,X2t,X4m],[22,107490278874,19526143076,6285855598,35176009682,59454944396,20256881044,236179219298,30509229168,220,178390769689,354493093200,40200824092,6146289270,156522585461,qS0,4385538912]⟩,⟨[Xbn,X0,X1h,X1q,Xg,X6,X3,X1e,X2,Xf,X3h,Xx,Xb,X2o,Xi,X4u,X2c],[2,qA0,qA1,qA4,25582311120,qA7,20,2879747482,qA2,28557802316,qB9,qA5,qB5,318011036,3774224736,kD2,qR8]⟩,⟨[Xbn,X0,X1h,X1q,X9,X5,Xd,X6,X3,Xs,X1e,X2,Xf,X3h,Xx,Xb,X4d],[2,qA0,qA1,qA4,38373466280,31817899756,qE6,qA7,20,qF2,kD1,qA2,kI3,qB9,qA5,qB5,qC7]⟩,⟨[Xbn,X0,X1h,X1q,Xg,X6,X3,Xs,X2,Xl,Xf,X16,X3h,Xx,Xb,Xi,X59],[2,qA0,qA1,qA4,qL0,qA7,20,qR9,qA2,qE6,28100945074,3793461966,qB9,qA5,qB5,1351334496,qZ3]⟩,⟨[Xbn,X0,X1h,X1q,X1,X6,X3,X8,X3h,Xx,X2t,X2o,X1j,X6t,Xo,X3z,X5c],[1,qG6,qG7,qG8,15192555098,qH3,10,qH2,kG7,qG9,kK9,7807798920,qO5,21927694560,qA2,23484833389,46783009259]⟩,⟨[Xbn,X0,X1h,X1q,X9,X1,Xg,X6,X3,Xs,X8,Xk,Xm,X3h,Xx,X65,X54],[1,qG6,qG7,qG8,6812913963,23415440558,12373819177,qH3,10,2740961820,qH2,19709495625,17963419162,kG7,qG9,25083742920,kK9]⟩,⟨[Xbn,X0,X1h,X1q,X1,Xg,X6,X3,Xs,X8,Xk,X1r,Xm,X3h,Xx,X65,X57],[1,qG6,qG7,qG8,11041621781,8222885860,qH3,10,2740961820,qH2,15637543482,1409971497,15222457342,kG7,qG9,14119895640,kK9]⟩,⟨[Xbn,X0,X1h,X1q,X9,X1,Xg,X1i,X6,X3,X8,Xk,Xm,X3h,Xx,X65,X4m],[1,qG6,qG7,qG8,4071952143,15192555098,4150933717,8222885460,qH3,10,qH2,14227571985,15222457342,kG7,qG9,25083742920,kK9]⟩,⟨[Xbn,X0,X1h,X1q,X9,X1,X6,X3,Xs,X8,Xk,X1r,Xm,X3h,Xx,X65,X4u],[1,qG6,qG7,qG8,9136539800,2818735921,qH3,10,qR9,qH2,23860429342,9632857357,15222457342,kG7,qG9,14119895640,qZ3]⟩,⟨[Xbn,X0,X1h,X1q,X1,Xg,X6,X3,Xs,X8,Xk,X1r,Xm,X3h,Xx,X65,X59],[2,qA0,qA1,qA4,27565167202,21927695360,qA7,20,qR9,qV5,29447779084,992635114,qO5,qB9,qA5,31894407040,qZ3]⟩,⟨[Xbn,X0,X1h,X1q,X9,X5,Xg,X6,X3,Xs,X2,Xl,Xf,X3h,Xx,Xb,X4d],[2,qA0,qA1,qA4,31203080166,31817899756,kD1,qA7,20,qF2,qA2,qE6,kI3,qB9,qA5,qB5,qC7]⟩,⟨[Xbn,X0,X1h,X1q,X9,X6,X3,X8,Xk,Xl,Xm,Xf,X16,X3h,Xx,X2y,X45],[5,24429608835,4437759790,1428603545,6029024335,6933915720,50,4970041870,26267477095,8341511810,53677095295,18264435510,66039851790,9136550930,1396883925,411144273,959336637]⟩,⟨[Xbn,X0,X1h,X1q,X9,Xg,X6,X3,Xs,X2,Xl,Xm,Xf,X3h,Xx,Xb,X5x],[2,qA0,qA1,qA4,675667248,20934017076,qA7,20,qR8,15680521657,qE6,536821042,qF9,qB9,qA5,13692504909,kD2]⟩,⟨[Xbn,X0,X1h,X1q,X9,X6,X3,Xs,X8,Xk,Xl,Xm,Xf,X16,X3h,Xx,X6x],[2,qA0,qA1,qA4,675667248,qA7,20,qR9,qV5,kD1,qE6,qL0,7305774204,24588632836,qB9,qA5,qZ3]⟩,⟨[Xbn,X0,X1h,X1q,X1,X5,Xg,X6,X3,X2,Xm,Xf,X3h,Xx,Xb,X57,X2c],[2,qA0,qA1,qA4,kB0,5639885988,27409619000,qA7,20,11192276301,5025066398,qF9,qB9,qA5,9204259553,qC7,qF2]⟩]
private theorem K9:FQ.allOk 16 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[⟨[Xbn,X0,X1h,X1q,X5,Xg,X6,X3,Xs,X2,Xl,Xm,Xf,X3h,Xx,Xb,X4o],[2,qA0,qA1,qA4,2303281264,19782376444,qA7,20,qF2,14528881025,qE6,1688461674,qF9,qB9,qA5,12540864277,qC7]⟩,⟨[Xbn,X0,X1h,X1q,X9,X5,Xd,Xg,X6,X3,X2,Xf,X3h,Xx,Xb,X2y,X45],[10,qK9,qN4,qN5,20100538040,49451025980,16683023620,107354190590,qW9,100,81086713495,168608574600,qX0,qN6,71146629755,822288546,1918673274]⟩,⟨[Xbn,X0,X1h,X1q,X9,X5,Xg,X6,X3,Xs,X2,Xl,Xf,X3h,Xx,Xb,X6x],[2,qA0,qA1,qA4,3793461966,6235589436,qL0,qA7,20,qR9,qA2,qE6,31894407040,qB9,qA5,qB5,qZ3]⟩,⟨[Xbn,X0,X1h,X1q,X9,X5,Xd,Xg,X6,X3,X2,Xf,X3h,Xx,Xb,X2y,X4m],[10,qK9,qN4,qN5,20100538040,49451025980,16683023620,107354190590,qW9,100,81086713495,168608574600,qX0,qN6,71146629755,822288546,1918673274]⟩,⟨[Xbn,X0,X1h,X1q,X1,X5,Xg,X6,X3,X2,Xm,Xf,X3h,Xx,Xb,X4u,X2c],[2,qA0,qA1,qA4,318011036,1985270228,25582311120,qA7,20,13019584181,3197758518,qF9,qB9,qA5,11031567433,kD2,qR8]⟩,⟨[Xbn,X0,X1h,X1q,Xg,X6,X3,Xs,X1e,X2,Xl,Xm,Xf,X3h,Xx,Xb,X4o],[2,qA0,qA1,qA4,19782376444,qA7,20,qF2,1151640632,15680521657,qE6,536821042,qF9,qB9,qA5,13692504909,qC7]⟩,⟨[Xbn,X0,X1h,X1q,X9,X5,Xg,X6,X3,X27,X30,Xm,Xf,X5a,X3h,Xx,X26],[2,qA0,qA1,qA4,10830221425,54023067726,12533560682,qA7,20,599380541,4395831977,9336489787,48119958760,3084401476,4341499684,qA5,497004187]⟩,⟨[Xbn,X0,X1h,X1q,Xc,X1,X7,Xe,X3,Xa,X2,Xbk,X2s,Xb,Xi,X8p,X2z],[2,qA0,qA1,qA4,49710628598,38906811772,kB1,kB2,20,qL9,qA2,12628222567,qA5,qB5,37855237368,76386666796,38193333398]⟩,⟨[Xbn,X0,X1h,X1q,Xc,X1,X7,Xe,X3,X2,Xbk,X2s,Xb,Xi,X8p,X2z,X2v],[2,qA0,qA1,qA4,46969666778,10400808844,4812389592,7585955880,20,qA2,13085049537,qA5,qB5,30546005848,96487053476,40020641278,qC7]⟩,⟨[Xbn,X0,X1h,X1q,Xc,X1,X7,Xe,X3,X2,Xbk,X2s,Xb,Xi,X8p,X2z,X2t],[2,qA0,qA1,qA4,46969666778,4918885204,6639697472,9413263760,20,qA2,16282838327,qA5,qB5,23236774328,105623592876,30884101878,qC7]⟩,⟨[Xbn,X0,X1h,X1q,Xc,X7,Xe,X3,X2,Xl,Xbk,X2s,Xb,Xi,X8p,X2z,X2y],[2,qA0,qA1,qA4,46406628342,8467005352,11240571640,20,qA2,563038436,16739665297,qA5,qB5,15364504372,103796284996,32711409758,qC7]⟩,⟨[Xbn,X0,X1h,X1q,Xc,X1,X6,X3,X1w,Xbk,X2s,Xi,X26,X41,X6i,X2o,Xsj],[4,qO4,qR3,qR4,88457409916,24939275820,qV4,40,187132037036,qR7,qR6,qZ2,qR5,144190360800,10963847280,21013981676,4795044328]⟩,⟨[Xbn,X0,X1h,X1q,Xc,X1,X6,X3,X17,X2i,X2s,Xi,X26,X6i,X65,Xvn,Xyz],[4,qO4,qR3,qR4,88457409916,24939275820,qV4,40,52531764892,187132037036,qR6,qZ2,qR5,10963847280,166118055360,4795044328,qR7]⟩,⟨[Xbn,X0,X1h,X1q,X1,X6,X3,X17,X2i,X2s,Xi,X26,X6i,Xec,X65,Xvn,Xqd],[1,qG6,qG7,qG8,28349171434,qH3,10,13132941223,24668656780,qG9,qO5,qC7,2740961820,22114352479,41529513840,1198761082,3988643511]⟩,⟨[Xii,X3l,X3b,X1,X7,Xe,X4,Xa,X2,Xr,X7j,X3r,Xh,Xbk,Xq5,Xb,Xl7],[2,qA1,qA4,kI4,kB1,kB2,20,qL9,12434409836,kM2,qA0,60581163738,qX1,12628222567,qA5,10446393088,38193333398]⟩,⟨[Xii,X3l,X3b,X9,X1,X7,Xe,X4,Xa,X17,X7j,X3r,Xbk,Xq5,X2d,Xi,Xl7],[2,qA1,qA4,qX1,713478374,kB1,kB2,20,qL9,32434685398,qA0,60581163738,12628222567,qA5,qV5,37855237368,38193333398]⟩]
private theorem K7:FQ.allOk 16 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[⟨[Xii,X3l,X3b,X1,X7,Xe,X4,Xa,X17,X2,Xr,X7j,X3r,Xh,X46,Xmo,X17s],[1,qG7,qG8,34598091707,1492540856,2879324000,10,qC7,10446393088,qH2,3782932863,qG6,11193915170,15144685821,qK8,161077431,qG9]⟩,⟨[Xii,X0,X9,X1,Xg,X6k,X6,X4,Xa,X8,X1r,Xh,Xv,X3f,Xv3,Xx8,X1a7],[1,qG6,917113836,32294194727,kB3,kB3,qH3,10,qC7,qH2,qA2,qO5,-644309724,12788673296,qG7,qG8,qG9]⟩,⟨[Xii,X0,X3l,X3b,X5,X7,Xe,X4,Xa,X8,Xh,X3f,Xjw,Xtq,X14o,Xo,X1ol],[12,58631061204,10650623496,3428648508,508174272956,156302857100,172944254828,120,6578308368,11928100488,181736229852,153464079552,-36531020879,3352521420,367552367216,194608112388,415177100484]⟩,⟨[Xii,X0,X3l,X3b,X9,X1,X6,X4,Xa,X8,X3f,Xjw,Xtq,X14o,Xo,Xi,X1tg],[1,qG6,qG7,qG8,15144685821,26704594742,qH3,10,qC7,qH2,12788673296,558753569,qG9,qA2,qA2,qO5,8637972000]⟩,⟨[Xii,X0,X3l,X9,X1,X7,Xe,X4,Xa,X8,Xh,X3f,Xo4,X18,X11w,X105,Xo],[1,qG6,qG7,15313733836,38381024570,1492540856,2879324000,10,qC7,qH2,18927618684,12788673296,-161077431,qG8,qG9,qK8,qA2]⟩,⟨[Xii,X0,X3l,X9,X1,X7,Xe,X4,Xa,Xr,X3f,Xo4,X18,X11w,X41,X2d,X1vy],[1,qG6,qG7,15144685821,19453405886,1492540856,2879324000,10,qC7,18927618684,12788673296,-161077431,qG8,qG9,2710275985,qH2,qK8]⟩]
private theorem K18:FQ.allOk 16 C7=true:=by decide +kernel
@[reducible] private noncomputable def C8:List FQ.C:=[⟨[Xbn,X0,X1h,X1q,X1,X7,Xe,X3,Xa,X2,Xnd,X2s,Xb,Xec,Xqd,Xi,X5o,Xpp],[2,qA0,qA1,qA4,45817188892,681622672,3455188960,20,qL9,qA2,6910377120,qA5,qB5,49710628598,9347767932,47069073528,6910377120,6910377120]⟩,⟨[Xii,X3l,X3b,X9,X1,X12,X7,Xe,X4,Xa,X2,X7j,X3r,Xh,Xq5,Xb,X2g,Xfq],[10,qN4,qN5,65665777482,141096025654,77621329584,40799185088,54667016528,100,qF2,81086713495,qK9,199410712578,85781080728,qN6,71146629755,61597784350,77621329584]⟩,⟨[Xii,X3l,X3b,X9,X1,X12,X7,Xe,X4,Xa,X2,X7j,X3r,Xh,Xbk,Xq5,Xb,Xfq],[20,17751039160,5714414180,229888009924,232913823828,229160000388,106237483916,133973146796,200,10963847280,162173426990,97718435340,300264970196,73005706496,30798892175,5587535700,142293259510,229160000388]⟩,⟨[Xii,X3l,X3b,X9,X1,X12,X7,Xe,X4,Xa,Xq,X7j,X3r,Xq5,X2d,Xi,X2g,Xfq],[15,13313279370,4285810635,227170287315,82972417389,35345280881,61198777632,82000524792,150,8222885460,81086713495,73288826505,299116068867,4190651775,14910125610,47584907597,92396676525,116431994376]⟩,⟨[Xii,X3l,X3b,X9,X1,X5,X12,X7,Xe,X4,Xa,Xq,X7j,X3r,Xbk,Xq5,X2d,Xfq],[60,53253117480,17143242540,kN7,kN8,kN9,kO0,kO1,kO2,600,32891541840,kO3,kO4,900794910588,92396676525,16762607100,59640502440,687480001164]⟩,⟨[Xii,X0,X1,X7,Xe,X4,Xa,X17,X2,Xr,X3r,Xh,Xv,Xj,Xlq,X16j,X17t,X3m],[2,qA0,kI4,kB1,kB2,20,qL9,20892786176,qV5,kM2,50809320204,qX1,-1288619448,qA1,qA4,qK8,qA5,qK8]⟩,⟨[Xii,X0,X1,X7,Xe,X4,Xa,X17,X2,Xr,X3r,Xh,Xv,X16k,Xen,X18,Xif,X3m],[2,qA0,kI4,kB1,kB2,20,qL9,20892786176,qV5,kM2,50809320204,qX1,-1288619448,qK8,qA1,qA4,qA5,qK8]⟩,⟨[Xii,X0,X1,X7,Xe,X4,Xa,X17,X2,Xr,X3r,Xh,Xv,X14s,Xen,Xi1,Xxe,X3m],[2,qA0,kI4,kB1,kB2,20,qL9,20892786176,qV5,kM2,50809320204,qX1,-1288619448,qK8,qA1,qA4,qA5,qK8]⟩,⟨[Xii,X1,X7,Xe,X4,Xa,X17,X2,Xr,X7j,Xh,Xv,X16l,Xks,Xnp,Xq6,X3m,X1ip],[2,kI4,kB1,kB2,20,qL9,20892786176,qV5,kM2,qA0,qX1,-1288619448,qA1,qA4,4755749678,qA5,qK8,13956353515]⟩,⟨[Xii,X9,X1,Xg,X6k,X6,X4,Xa,X8,X1r,Xh,Xv,Xks,Xnp,Xq6,X4j,X76,X1s],[1,917113836,32294194727,kB3,kB3,qH3,10,qC7,qH2,qA2,qO5,-644309724,qG8,2377874839,qG9,qG7,1682604634,-4885921767]⟩,⟨[Xii,X9,X1,Xg,X6k,X6,X4,Xa,X8,X1r,Xh,Xv,Xks,Xq6,X4j,X76,Xm0,X2n],[1,917113836,32294194727,kB3,kB3,qH3,10,qC7,qH2,qA2,qO5,-644309724,qG8,qG9,qG7,1682604634,-749234250,1628640589]⟩,⟨[Xii,X9,X1,X6k,X6,X4,Xa,X8,X1r,X7j,Xh,Xv,Xks,Xq6,X3m,X4j,X76,Xqo],[1,917113836,30854532727,kB3,qH3,10,qC7,qH2,qA2,2508046928,qO5,-644309724,qG8,qG9,719831000,qG7,962773634,2377874839]⟩,⟨[Xii,X0,X3b,X5,X7,Xe,X4,Xa,X2,Xq,X3r,Xh,X39,X7k,Xn,Xo3,Xj,Xsd],[6,kD3,kG8,345975228282,141580868452,23042687512,60,3289154184,5964050244,28458651902,107044143832,154297554828,63429439902,115700458438,-91888091804,33631627121,kG9,kH0]⟩,⟨[Xii,X0,X3l,X3b,X5,X7,X4,Xa,X8,Xk,Xq,X3r,Xh,X39,Xn,Xjw,Xtq,X1kq],[6,kD3,kG9,kG8,461675686720,164623555964,60,3289154184,5964050244,266045212290,121116422828,338445060708,177340242340,86472127414,-207588550242,33631627121,kH0,231400916876]⟩,⟨[Xii,X0,X3l,X3b,X1,X7,Xe,X4,Xa,X8,X3r,Xh,Xn,Xjw,Xtq,Xo,X1j,X75],[10,qK9,qN4,qN5,231400916876,53118741958,66986573398,100,qF2,9940083740,101273267428,151446858210,kL0,kD4,qN6,162173426990,-114944004962,kL0]⟩,⟨[Xii,X0,X3l,X3b,X9,X1,X7,Xe,X4,Xa,X17,Xr,X3r,Xn,Xjw,Xtq,X2d,X7m],[10,qK9,qN4,qN5,151446858210,79954058666,53118741958,66986573398,100,qF2,125670573742,36502853248,101273267428,kL0,kD4,qN6,9940083740,114580000194]⟩]
private theorem Kl:FQ.allOk 17 C8=true:=by decide +kernel
@[reducible] private noncomputable def C9:List FQ.C:=[⟨[Xii,X0,X9,X1,X5,X7,X4,Xa,X8,X2,Xq,X3r,X39,Xn,Xsq,Xj,Xlq,Xif],[10,qK9,218433431608,12967485268,11090573548,120105315356,100,qF2,243510439,9696573301,47593426796,101273267428,66986573398,kL0,kD4,qN4,qN5,qN6]⟩,⟨[Xii,X0,X3l,X5,X12,X7,X4,Xa,X2,Xq,X3r,X39,Xn,Xo4,X18,X11w,Xxu,Xpu],[12,58631061204,10650623496,28674862228,7975299512,151906869588,120,6578308368,11928100488,56917303804,144869394396,84274133658,-149166736974,22928193657,3428648508,3352521420,266010363510,246559135608]⟩,⟨[Xii,X0,X3b,X6,X4,X1g,Xq,X15,Xn,Xu,X3f,X8c,Xj,Xfo,X28,Xgh,X2kq,Xhm],[1284,6273523548828,366865390356,1780629556896,12840,354658648308,5857337942316,10582791694153,27991797523791,8308483127985,30073084783034,-6256870196700,1139616714072,358719791940,349220347068,32129328671965,120574636056,28727716917568]⟩,⟨[Xii,X0,X3b,Xd,X6,X4,X1g,Xq,X15,Xn,Xu,X3f,X8c,Xj,Xfo,X28,Xgh,Xhm],[24,117262122408,6857297016,20095772676,33282795456,240,7192566492,109858574112,191376665179,501284239137,150180901407,543989976662,-112443381768,21301246992,6705042840,5964050244,591861942595,537154482316]⟩,⟨[Xii,X0,X3b,X9,X1,X6,X4,X1g,Xh,X15,Xn,X3f,X8c,Xj,Xfo,X28,Xcu,Xo],[6,kD3,kG8,47453838824,205110188463,8320698864,60,1798141623,182669488104,51204360236,162866285136,197647169104,-28110845442,kG9,kH0,1491012561,78797647338,82393930584]⟩,⟨[Xii,X0,X3b,X5,X6,X4,X1g,X17,Xh,Xn,X2u,X3f,X8c,Xj,Xfo,X28,Xcu,X1cn],[16,78174748272,4571531344,1409889600604,22188530304,160,4795044328,219717148224,1897008235548,24675211808,473296997012,2147157184400,-564174780305,14200831328,4470028560,kG6,683424056580,1956850103172]⟩,⟨[Xii,X0,X3b,X9,X1,X6,X4,X1g,Xr,Xn,X3f,X8c,Xj,Xfo,X28,X41,X7m,Xlr],[8,39087374136,2285765672,133495092472,234738374756,11094265152,80,2397522164,243559317472,-40194158988,21921068392,26856174203,7100415664,2235014280,qV5,133700743360,52531764892,257349205836]⟩,⟨[Xii,X0,X3b,X6,X4,X2,Xn,X3f,X8c,Xj,Xfo,Xb,X5p,Xgh,Xhm,Xi,X14r,X1cn],[2,qA0,qA4,qA7,20,qA2,26704594742,78986536076,-12234790233,qA1,qA5,qB5,26704594742,83698561126,142837841266,34185234626,qL9,36133245484]⟩,⟨[Xii,X0,X3b,X1,X12,X6,X4,X2,X3f,X8c,Xj,Xfo,Xb,X3u,Xgh,Xhm,Xi,Xlr],[2,qA0,qA4,30385110196,qF2,qA7,20,qA2,25577346592,1117507138,qA1,qA5,qB5,qC7,qX1,40796362480,60889829368,39203638560]⟩,⟨[Xii,X0,X3b,X9,X1,X6,X4,X2,Xn,X3f,X8c,Xj,Xfo,Xb,X3u,Xcu,Xi,X5b],[2,qA0,qA4,119203639600,30385110196,qA7,20,qA2,39203638560,103984623712,-8683402502,qA1,qA5,qB5,qC7,88914267958,60889829368,33721714920]⟩,⟨[Xii,X0,X3b,X6,X4,X2,Xh,Xn,X3f,X8c,Xj,Xfo,Xb,X6c,Xcu,Xi,Xxf,X2gd],[62,302927149554,17714683958,85980554928,620,502737623669,783113303000,1719442713550,4231783171452,-679912077342,55028221396,17321360670,441109104481,1138776480930,982919263028,1104471407408,58066623262,82145319956]⟩,⟨[Xii,X0,X3b,X9,X1,X6,X4,X2,Xn,X3f,X8c,Xj,Xfo,Xb,X6c,Xi,Xmz,X2ge],[6,kD3,kG8,23881541528,160227568452,8320698864,60,48652028097,-15158741398,46414556980,-9604436586,kG9,kH0,42687977853,66986573398,182669488104,82145314796,3289154184]⟩,⟨[Xii,X0,X3b,X1,X6,X4,X2,Xn,X3f,X8c,Xj,Xfo,Xb,X6c,Xcu,Xi,Xu2,X8a],[6,kD3,kG8,194675750108,8320698864,60,48652028097,67028343300,210788726376,-26050207506,kG9,kH0,42687977853,102342782140,114995086734,234429697864,18868667920,qS0]⟩,⟨[Xii,X0,X3b,X1,X6,X4,X8,Xh,Xn,X3f,X8c,Xj,Xfo,X3u,Xcu,X1j,X75,Xo],[1,qG6,qG8,74794374898,qH3,10,qH2,59601819800,19601819280,51992311856,-4341701251,qG7,qG9,kK9,44457133979,-29156905116,16860857460,qA2]⟩,⟨[Xii,X0,X3b,X1,X12,X6,X4,X2,X3r,Xn,X8c,Xj,Xfo,Xb,Xu2,X6b,Xi,Xlr],[16,78174748272,4571531344,485395854704,25304609188,22188530304,160,129738741592,594640536,-102606706636,64881105405,14200831328,4470028560,113834607608,33446708328,4385538912,608276121512,537393301684]⟩,⟨[Xii,X0,X3b,X9,X5,X6,X4,X2,Xh,X15,Xn,X3f,X8c,Xj,Xfo,Xb,X55,X56],[6,kD3,kG8,136964566676,87731522136,8320698864,60,48652028097,270401010240,120518780276,313589597394,221836113460,-42495978426,kG9,kH0,42687977853,64412514354,3289154184]⟩]
private theorem Kf:FQ.allOk 17 C9=true:=by decide +kernel
@[reducible] private noncomputable def Ca:List FQ.C:=[⟨[Xii,X0,X3l,X3b,X9,X5,X6,X4,X8,X1g,Xq,Xh,X15,Xn,Xu,X3f,Xf3,X15s],[3,14657765301,kH1,kL1,31753394950,7685065044,4160349432,30,kH2,qS0,qA2,31089712337,15764472732,32720652589,12928188515,40749434138,8091372477,kL2]⟩,⟨[Xii,X0,X3l,X3b,X9,X5,X6,X4,X8,X1g,Xq,Xh,X15,Xn,Xu,X3f,X17s,Xqy],[3,14657765301,kH1,kL1,31753394950,7685065044,4160349432,30,kH2,qS0,qA2,31089712337,15764472732,32720652589,12928188515,40749434138,kL2,8091372477]⟩,⟨[Xii,X3l,X3b,X9,X1,X5,X7,Xe,X4,Xa,X2,Xq,X39,Xn,Xu,Xvj,X1s,X7l],[3,kH1,kL1,51590017659,31818971315,31255897799,11600047350,3448476390,30,qS0,kH2,qB5,6155960196,-20385286147,kD4,-17062317707,-14657765301,kL2]⟩,⟨[Xii,X3l,X3b,X9,X1,X5,X7,Xe,X4,Xa,X2,Xq,X39,Xn,Xu,Xm0,X2n,X7l],[3,kH1,kL1,51590017659,31818971315,31255897799,11600047350,3448476390,30,qS0,kH2,qB5,6155960196,-20385286147,kD4,-12176395940,qG6,kL2]⟩,⟨[Xii,X3l,X3b,X9,X1,X5,X7,Xe,X4,Xa,X2,Xq,X39,Xn,Xu,Xz0,Xqo,X7l],[3,kH1,kL1,51590017659,31818971315,31255897799,11600047350,3448476390,30,qS0,kH2,qB5,6155960196,-20385286147,kD4,2404552406,14657765301,kL2]⟩]
private theorem K1d:FQ.allOk 17 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[⟨[Xii,X0,X9,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X3r,Xv,Xj,Xlq,X1ck,X17t,X3n],[60,kO4,kN7,kN8,kN9,kO0,kO1,kO2,600,32891541840,59640502440,kO3,607639604568,419661417336,53253117480,17143242540,qZ4,16762607100,qZ4]⟩,⟨[Xii,X0,X9,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X3r,Xv,X1cl,Xen,X18,Xif,X3n],[60,kO4,kN7,kN8,kN9,kO0,kO1,kO2,600,32891541840,59640502440,kO3,607639604568,419661417336,qZ4,53253117480,17143242540,16762607100,qZ4]⟩,⟨[Xii,X0,X9,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X3r,Xv,X1cm,Xen,Xi1,Xxe,X3n],[60,kO4,kN7,kN8,kN9,kO0,kO1,kO2,600,32891541840,59640502440,kO3,607639604568,419661417336,qZ4,53253117480,17143242540,16762607100,qZ4]⟩,⟨[Xii,X9,X1,X12,X7,Xe,X4,Xa,X8,Xq,X30,X7j,Xh,X1d,X1es,X1et,Xnp,X1s4,X3n],[3,42066470744,24999057016,18549115243,5444087154,9604436586,30,qS0,kH2,12292763861,5886868257,14657765301,3367586719,9314161782,kH1,kL1,37975503621,kL2,7710469776]⟩]
private theorem K1l:FQ.allOk 18 Cb=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCg4:Rules53 .f 64 ⟨28091377886,26704594742,-30444914684,6402957724,18452356975,-24855314299,-2235014276,0,4885921767,40000000120,548192364,994008374,-12788673296,10,887551958,285720709,279376785⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have s:=h.q.hX
  have y:=h.q.hr
  have d:=h.limit
  have u0:=h.q.he.1
  have u1:=h.q.hv.1
  have u2:=h.q.hi
  have u3:=h.q.hv.2
  have v1:=h.pay.pos
  have v2:=h.q.he.2
  have v3:=h.pay.pole.1
  have v5:=hz.hw
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact f0 Ky 0 ζ m u2 h.q.hs h.bi h.cz v1 v3 un ue ezr erz t0 l0 x0 y0
  ·rcases h.fix with l|⟨l,v6,y7⟩
   ·rcases h.noGPay with u8|⟨u8,v9⟩|u8
    ·exact q0 K0 0 ζ m n s u0 u1 u3 h.bi h.cz v1 ut erz az t0 y0 l u8
    ·exact g0 Yy 0 l u8
    ·rcases h.ucJ with ⟨u5,u4⟩|⟨u5,u4⟩|⟨u5,u4,u9,u6⟩|⟨u5,u4,u9,u6⟩|⟨u5,u4,u9,u6⟩|⟨u5,u4,u9,u6⟩|⟨u5,u4,u9,u6⟩
     ·exact g0 Yy 0 l u5
     ·exact q0 K0 1 ζ m n s v2 u2 h.bi h.cz d v3 un ez ezr t0 y0 u8 u4
     ·rcases h.ucM with x|x|x|x|⟨x,y1⟩|x|x|x;exact g0 Yy 0 l x;exact p0 Y1 0 u4 x;exact q0 K0 2 ζ m n s u2 u1 h.bi h.cz v3 un ezr erz v5 t0 y0 u6 x;exact q0 K0 3 ζ m n s u0 u1 u3 y h.bi h.cz d ut erz t0 y0 l x;exact q0 K0 4 ζ m n s u1 y h.bi h.cz d ut ezr erz t0 y0 l x y1;exact q0 K0 5 ζ m n s u0 u1 u3 y h.bi h.cz ut erz t0 y0 l u9 x;exact q0 K0 6 ζ m n s u1 u3 y h.bi h.cz d ut ezr erz t0 y0 l x;exact q0 K0 7 ζ m n s u0 u1 u3 y h.bi h.cz d ut erz t0 y0 l x
     ·rcases h.zero66 with x|x|x|x;exact g0 Yy 0 l x;exact p0 Y1 0 u4 x;rcases h.zero67 with j|j|j|⟨j,v0⟩|j|j|j;exact g0 Yy 0 l j;exact p0 Y1 0 u4 j;rcases h.ucM with t|t|t|t|⟨t,u7⟩|t|t|t;exact g0 Yy 0 l t;exact p0 Y1 0 u4 t;exact q0 K0 8 ζ m n s u0 u2 y h.bi h.cz ut erz v5 t0 y0 l j t;exact q0 K0 9 ζ m n s u0 u3 y h.bi h.cz d ut erz v5 t0 y0 l t;exact q0 K0 10 ζ m n s y h.bi h.cz d ut ezr erz t0 y0 l x t u7;exact q0 K0 11 ζ m n s u0 y h.bi h.cz ut ezr erz t0 y0 l u9 u6 t;exact q0 K0 12 ζ m n s u3 y h.bi h.cz d ut ezr erz t0 y0 l x t;exact q0 K0 7 ζ m n s u0 u1 u3 y h.bi h.cz d ut erz t0 y0 l t;rcases h.ucM with t|t|t|t|⟨t,u7⟩|t|t|t;exact g0 Yy 0 l t;exact p0 Y1 0 u4 t;exact q0 K0 13 ζ m n s u2 y h.bi h.cz ut ezr erz t0 y0 l x v0 t;exact q0 K0 9 ζ m n s u0 u3 y h.bi h.cz d ut erz v5 t0 y0 l t;exact q0 K0 14 ζ m n s u3 y h.bi h.cz d ut ezr erz t0 y0 l x u7;exact q0 K0 11 ζ m n s u0 y h.bi h.cz ut ezr erz t0 y0 l u9 u6 t;exact q0 K0 12 ζ m n s u3 y h.bi h.cz d ut ezr erz t0 y0 l x t;exact q0 K0 15 ζ m n s u3 y h.bi h.cz d ut erz v5 t0 y0 l x t;exact q0 K6 0 ζ m n s u2 y h.bi h.cz ut av erz t0 y0 l u6 x j;rcases h.ucM with t|t|t|t|⟨t,u7⟩|t|t|t;exact g0 Yy 0 l t;exact p0 Y1 0 u4 t;exact q0 K6 1 ζ m n s u2 y h.bi h.cz ut ezr erz t0 y0 l x j t;exact q0 K0 9 ζ m n s u0 u3 y h.bi h.cz d ut erz v5 t0 y0 l t;exact q0 K0 14 ζ m n s u3 y h.bi h.cz d ut ezr erz t0 y0 l x u7;exact q0 K0 11 ζ m n s u0 y h.bi h.cz ut ezr erz t0 y0 l u9 u6 t;exact q0 K0 12 ζ m n s u3 y h.bi h.cz d ut ezr erz t0 y0 l x t;exact q0 K0 15 ζ m n s u3 y h.bi h.cz d ut erz v5 t0 y0 l x t;exact q0 K6 2 ζ m n s u0 u1 u3 y h.bi h.cz d ut erz t0 y0 l j;rcases h.zero67 with j|j|j|⟨j,v0⟩|j|j|j;exact g0 Yy 0 l j;exact p0 Y1 0 u4 j;exact q0 K6 3 ζ m n s u0 u2 u1 y h.bi h.cz ut erz t0 y0 l x j;exact q0 K6 4 ζ m n s u2 u1 y h.bi h.cz ut ezr erz t0 y0 l x v0;exact q0 K6 5 ζ m n s y h.q.ha h.bi h.cz ut ezr erz t0 y0 l u9 u6 j;exact q0 K6 6 ζ m n s y h.bi h.cz re ut ue ezr erz t0 y0 l x j;exact q0 K6 7 ζ m n s y h.bi h.cz re ut ezr erz t0 y0 l u9 x j
     ·exact q0 K6 8 ζ m n s u1 y h.bi h.cz re ut ez erz t0 y0 l u9 u6
     ·rcases h.neg hz with x|⟨x,y1⟩
      ·rcases h.vCases with j|⟨j,v0,y5,y4,y6,y2⟩
       ·rcases h.zero67 with t|t|t|⟨t,u7⟩|t|t|t;exact g0 Yy 0 l t;exact p0 Y1 0 u4 t;rcases h.ucM with o|o|o|o|⟨o,y3⟩|o|o|o;exact g0 Yy 0 l o;exact p0 Y1 0 u4 o;exact q0 K6 9 ζ m n s u0 u2 u1 y h.bi h.cz ut erz t0 y0 l t o;exact q0 K0 3 ζ m n s u0 u1 u3 y h.bi h.cz d ut erz t0 y0 l o;exact q0 K6 10 ζ m n s u3 y h.bi h.cz d re ut erz t0 y0 l j y3;exact q0 K6 11 ζ m n s u0 u1 u3 y h.bi h.cz ut erz t0 y0 l u6 o;exact q0 K6 12 ζ m n s u0 u3 h.bi h.cz d re ut erz t0 y0 l j o;exact q0 K6 13 ζ m n s h.bi h.cz d re ut ez erz v5 t0 y0 l j o;rcases h.ucM with o|o|o|o|⟨o,y3⟩|o|o|o;exact g0 Yy 0 l o;exact p0 Y1 0 u4 o;exact q0 K6 14 ζ m n s y h.bi h.cz re ut ue erz t0 y0 l j u7 o;exact q0 K0 3 ζ m n s u0 u1 u3 y h.bi h.cz d ut erz t0 y0 l o;exact q0 K6 15 ζ m n s y h.bi h.cz d re ut ez erz t0 y0 l j y3;exact q0 K6 11 ζ m n s u0 u1 u3 y h.bi h.cz ut erz t0 y0 l u6 o;exact q0 K9 0 ζ m n s u3 y h.bi h.cz d ut ez erz t0 y0 l j o;exact q0 K0 7 ζ m n s u0 u1 u3 y h.bi h.cz d ut erz t0 y0 l o;exact q0 K9 1 ζ m n s u0 u1 u3 y h.bi h.cz ut erz t0 y0 l u6 t;rcases h.ucM with o|o|o|o|⟨o,y3⟩|o|o|o;exact g0 Yy 0 l o;exact p0 Y1 0 u4 o;exact q0 K9 2 ζ m n s y h.bi h.cz re ut erz t0 y0 l x j t o;exact q0 K9 3 ζ m n s u0 u1 u3 h.bi h.cz d re ut erz t0 y0 l o;exact q0 K6 15 ζ m n s y h.bi h.cz d re ut ez erz t0 y0 l j y3;exact q0 K6 11 ζ m n s u0 u1 u3 y h.bi h.cz ut erz t0 y0 l u6 o;exact q0 K9 0 ζ m n s u3 y h.bi h.cz d ut ez erz t0 y0 l j o;exact q0 K0 7 ζ m n s u0 u1 u3 y h.bi h.cz d ut erz t0 y0 l o;exact q0 K9 4 ζ m n s y h.bi h.cz d ut ez erz v5 t0 y0 l j t
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
        exact q0 K9 5 ζ m n s u2 h.bi h.cz v3 t0 y0 u6 x j v0 y2 ve vr
      ·rcases h.zero67 with j|j|j|⟨j,v0⟩|j|j|j;exact g0 Yy 0 l j;exact p0 Y1 0 u4 j;exact q0 K9 6 ζ m n s u0 u2 y h.bi h.cz d v3 un ezr t0 y0 x j;exact q0 K9 7 ζ m n s u2 y h.bi h.cz d v3 un ue ezr t0 y0 x v0;exact q0 K9 8 ζ m n s u0 u2 y h.q.ha h.bi h.cz v3 un ezr t0 y0 x j;exact q0 K9 9 ζ m n s u0 u2 h.bi h.cz d v3 un ue ezr t0 y0 x j;exact q0 K9 10 ζ m n s u2 y h.bi h.cz d v3 un ue ezr t0 y0 x j
     ·rcases h.zero67 with x|x|x|⟨x,y1⟩|x|x|x;exact g0 Yy 0 l x;exact p0 Y1 0 u4 x;rcases h.ucM with j|j|j|j|⟨j,v0⟩|j|j|j;exact g0 Yy 0 l j;exact p0 Y1 0 u4 j;exact q0 K6 9 ζ m n s u0 u2 u1 y h.bi h.cz ut erz t0 y0 l x j;exact q0 K9 11 ζ m n s u0 u1 y h.bi h.cz d ut ez erz t0 y0 l j;exact q0 K0 4 ζ m n s u1 y h.bi h.cz d ut ezr erz t0 y0 l j v0;exact q0 K9 12 ζ m n s u0 h.bi h.cz v3 un ez ezr erz v5 t0 y0 u6 j;exact q0 K9 13 ζ m n s u0 y h.bi h.cz d ut ez ezr erz t0 y0 l j;exact q0 K9 14 ζ m n s u0 h.bi h.cz d v3 un ez ezr erz v5 t0 y0 j;rcases h.ucM with j|j|j|j|⟨j,v0⟩|j|j|j;exact g0 Yy 0 l j;exact p0 Y1 0 u4 j;exact q0 K9 15 ζ m n s u2 u1 y h.bi h.cz ut ezr erz t0 y0 l y1 j;exact q0 K0 9 ζ m n s u0 u3 y h.bi h.cz d ut erz v5 t0 y0 l j;exact q0 K7 0 ζ m n s u1 y h.bi h.cz d ut ez ezr erz t0 y0 l v0;exact q0 K7 1 ζ m n s u0 u1 u3 y h.bi h.cz ut erz t0 y0 l u6 j;exact q0 K9 13 ζ m n s u0 y h.bi h.cz d ut ez ezr erz t0 y0 l j;exact q0 K7 2 ζ m n s u0 u1 y h.bi h.cz d ut ez erz t0 y0 l j;exact q0 K7 3 ζ m n s u0 u1 u3 y h.bi h.cz ut erz t0 y0 l u6 x;rcases h.ucM with j|j|j|j|⟨j,v0⟩|j|j|j;exact g0 Yy 0 l j;exact p0 Y1 0 u4 j;exact q0 K7 4 ζ m n s u2 u1 y h.bi h.cz ut ezr erz t0 y0 l x j;exact q0 K9 11 ζ m n s u0 u1 y h.bi h.cz d ut ez erz t0 y0 l j;exact q0 K7 5 ζ m n s y h.bi h.cz d re ut ez ezr erz t0 y0 l v0;exact q0 K7 1 ζ m n s u0 u1 u3 y h.bi h.cz ut erz t0 y0 l u6 j;exact q0 K0 6 ζ m n s u1 u3 y h.bi h.cz d ut ezr erz t0 y0 l j;exact q0 K0 7 ζ m n s u0 u1 u3 y h.bi h.cz d ut erz t0 y0 l j;exact q0 K6 2 ζ m n s u0 u1 u3 y h.bi h.cz d ut erz t0 y0 l x
   ·rcases h.cash67 with u8|⟨u8,v9⟩;exact g0 Yy 1 l u8;exact q0 K7 6 ζ m n s u0 u1 y h.bi h.cz h.pay.floor ur ezr erz az t0 y0 v9
  ·have tf:4*(k-r+w)≤ -64:=by clear ζ;omega
   rcases h.fix with l|⟨l,v6,y7⟩
   ·obtain u8|u8:=h.byR74 7
    ·exact q1 K17 0 u1 ez kwz tf u8
    ·obtain u5|u5:=ubV hb0 (by decide) (-2)
     ·exact f0 Ky 1 ζ m n s v2 u2 h.bi h.cz v1 ut ez kz kwz y0 l u5
     ·rcases h.neg hz with x|⟨x,y1⟩
      ·rcases h.vCases with j|⟨j,v0,y5,y4,y6,y2⟩
       ·rcases h.ucJ with ⟨t,u7⟩|⟨t,u7⟩|⟨t,u7,v7,v8⟩|⟨t,u7,v7,v8⟩|⟨t,u7,v7,v8⟩|⟨t,u7,v7,v8⟩|⟨t,u7,v7,v8⟩;exact g0 Yy 0 l t;obtain o|o:=ubS (ubj a) (by decide) 0;exact j0 Kl 0 ζ m n s u2 h.b0 h.so h.cz v1 ut ay y0 l u8 u5 j u7 o;obtain v4|v4:=step53 w 0;exact f0 Ky 2 ζ m n s u0 u2 h.bi h.cz v1 ut y0 l u8 u5 j v4;exact f0 Ky 3 ζ m n s v2 u1 h.b0 h.so h.cz v1 ut ez tf y0 l v4;exact q0 K7 7 ζ m n s v2 u2 h.b0 h.so h.cz v1 ut tf y0 l j u7 v7;exact q0 K7 8 ζ m n s v2 u2 h.b0 h.so h.cz ut tf y0 l j u7 v7 v8;exact q0 K7 7 ζ m n s v2 u2 h.b0 h.so h.cz v1 ut tf y0 l j u7 v7;exact q0 K7 9 ζ m n s v2 u2 h.b0 h.so h.cz ut tf y0 l j u7 v7 v8;exact q0 K7 10 ζ m n s v2 h.b0 h.so h.cz ut ez tf y0 l j u7 v7 v8
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
        exact f0 Ky 4 ζ m n s u2 h.bi h.cz v1 v3 tf y0 x j y4 y2 ve
      ·rcases h.vCases with j|⟨j,v0,y5,y4,y6,y2⟩
       ·exact f0 Ky 5 ζ m n s u2 h.bi h.cz v1 ut kwz y0 l u8 u5 x j
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
        exact f0 Ky 6 ζ m n s u2 h.bi h.cz v1 v3 kz tf y0 y1 j y2 ve
   ·rcases h.cash67 with u8|⟨u8,v9⟩;exact g0 Yy 1 l u8;rcases h.uCases with u5|⟨u5,u4,u9,u6,y8⟩;obtain x|x:=h.byR74 7;exact q1 K17 0 u1 ez kwz tf x;obtain j|j:=h.byT74 0;exact FQ.f2 K1c 0 l u5 j;obtain t|t:=ubV hb0 (by decide) (-2);exact f0 Ky 7 ζ m n s v2 u2 h.q.hK h.bi h.cz v1 kwz y0 v6 u5 j t;exact f0 Ky 8 ζ m n s v2 u2 h.b0 h.so h.cz v1 y0 v6 u5 x j t;obtain x|x:=h.byR74 7;exact q1 K17 0 u1 ez kwz tf x;obtain j|j:=step53 T 15;rcases h.neg hz with t|⟨t,u7⟩;obtain o|o:=step53 T 10;exact q0 K7 11 ζ m n s v2 u2 h.bi h.cz uk tf y0 v6 v9 u5 u9 t o;obtain v4|v4:=h.byT74 2;exact FQ.f2 K1c 1 um o v4;exact f0 Ky 9 ζ m n s v2 u2 h.bi h.cz v1 uk tf y0 v6 u5 t v4;obtain o|o:=h.byT74 3;obtain v4|v4:=ubV hb0 (by decide) (-2);exact q0 K7 12 ζ m n s v2 u2 h.bi h.cz um kwz y0 v6 v9 u9 t o v4;exact q0 K7 13 ζ m n s u2 h.bi h.cz um kwz y0 v6 v9 u9 x t o v4;exact FQ.f2 K1c 2 u5 j o;obtain t|t:=h.byT74 3;exact FQ.f2 K1c 3 um j t;obtain o|o:=ubV hb0 (by decide) (-2);exact f0 Ky 10 ζ m n s v2 u2 h.bi h.cz v1 um uk kwz y0 v6 t o;exact f0 Ky 11 ζ m n s v2 u2 h.bi h.cz v1 um uk y0 v6 x t o
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hL
  have t:=h.q.hX
  have x:=h.q.hi
  have y:=h.pay.pos
  have u0:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨n,j⟩|⟨n,j⟩;rcases h.fix with l|⟨l,u1,u2⟩;rcases hf with d|d;rcases more (by clear ζ;omega) with m|m;exact j0 Kl 1 ζ s t u0 x h.q.ha h.b0 h.so h.cz y ut cm hg ie j l d m;exact q0 K7 14 ζ s t x h.b0 h.so h.cz y ut uv cm hg ie n j l m;rcases more (by clear ζ;omega) with m|m;exact j0 Kl 2 ζ s t u0 x h.q.ha h.b0 h.so h.cz y ut cm hg ie n j l m;exact q0 K7 14 ζ s t x h.b0 h.so h.cz y ut uv cm hg ie n j l m;rcases h.cash67 with d|⟨d,u3⟩;exact g0 Yy 1 l d;rcases hf with m|m;rcases more (by clear ζ;omega) with o|o;exact j0 Kl 3 ζ s t u0 x h.q.ha h.b0 h.so h.cz y av cm hg j l u1 m o;exact q0 K7 15 ζ s t u0 x h.b0 h.so h.cz y um cm hg n j l u1 o;rcases more (by clear ζ;omega) with o|o;exact j0 Kl 4 ζ s t u0 x h.q.hv.1 h.q.ha h.b0 h.so h.cz y av cm hg n j l o;exact q0 K7 15 ζ s t u0 x h.b0 h.so h.cz y um cm hg n j l u1 o;exact q0 K18 0 ζ s t x h.b0 h.so h.cz y um ut uv cm hg ie gr n j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.q.he.1
  have s:=h.pay.pole.1
  have x:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact r0 K1l 0 ζ x n l h.q.hv.1 h.q.ha h.b0 h.so h.cz m s av hg hk hL hX wax0 wax1 j;exact j0 Kl 5 ζ x l h.b0 h.so h.cz m um ut uv hg ie hk hL hX wax0 wax1 j;rcases nu with j|j;exact r0 K1l 1 ζ x n l h.q.hv.1 h.q.ha h.b0 h.so h.cz m s av hg hk wax0 wax1 wax2 wax3 j;exact j0 Kl 6 ζ x l h.b0 h.so h.cz m um ut uv hg ie hk wax0 wax1 wax2 wax3 j;rcases nu with j|j;exact r0 K1l 2 ζ x n l h.q.hv.1 h.q.ha h.b0 h.so h.cz m s av hg hk wax0 wax1 wax2 wax3 j;exact j0 Kl 7 ζ x l h.b0 h.so h.cz m um ut uv hg ie hk wax0 wax1 wax2 wax3 j;exact q0 K18 1 ζ x n l h.q.hr h.q.hs h.bi h.cz m s ue ie hk g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;exact r0 K1l 3 ζ n l h.q.ha h.b0 h.so h.cz m s av ur cm ie hs lmu xmu g0x0 y j;rcases uca nuq with o|⟨o,u1⟩;exact j0 Kl 8 ζ l h.b0 h.so h.cz m um ut uv cm ie hk lmu xmu g0x0 y j o;rcases h.bucket hg with d|⟨d,u0⟩|⟨d,u0⟩|⟨d,u0⟩;exact g0 Yy 2 g0x0 d;exact j0 Kl 9 ζ n l h.q.hr h.q.hs h.bi h.cz m s ue ie hk xmu g0x0 y o u1 u0;exact j0 Kl 10 ζ n l h.q.hr h.q.hs h.bi h.cz m s ue ie hk xmu y o u1 d u0;exact j0 Kl 11 ζ n l h.q.hs h.bi h.cz m s ue cm ie hk xmu y j o u1 u0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have n:=h.q.hc
  have t:=h.q.hX
  have o:=h.q.hv.1
  have u0:=h.q.hi
  have u1:=h.q.he.1
  have u3:=h.pay.pos
  have u4:=h.q.hL
  have u7:=h.q.hv.2
  have u8:=h.q.ha
  have u9:=h.pay.pole.1
  have v0:=high.w2
  have v4:=h.pay.floor
  have y2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Y29 0 o u7 u8 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Y29 1 o u7 u8 h.b0 h.so hg hw j wax0
   ·exact j0 Kl 12 ζ n t o h.b0 h.so h.cz u3 ut av hg ie la hw j wax0 wax1 wax2
   ·obtain s|s:=step53 r 57;exact j0 Kl 13 ζ n u4 t o h.b0 h.cz u3 u9 un av hg ie la j wax0 wax1 s;rcases h.uCases with l|⟨l,u5,v7,v9,y0⟩;rcases h.vCases with m|⟨m,v8,y3,y4,y5,y1⟩;obtain x|x:=step53 k 35;exact q0 K18 2 ζ n u4 t o h.b0 h.so h.cz u3 u9 ie g0x0 wax0 wax1 s l x;exact q0 K18 3 ζ n u4 t u1 u0 h.bi h.cz u3 u9 g0x0 wax0 wax1 s l m x;exact j0 Kl 14 ζ n u4 t u0 h.b0 h.so h.cz u3 u9 hg ie j wax0 wax1 l m v8;exact j0 Kl 15 ζ n u4 t u1 u0 h.b0 h.so h.cz u3 um uv hg j wax0 wax1 u5 v7
   ·exact j0 Kf 0 ζ n u1 u0 o h.b0 h.cz u3 u9 ut av hg la j wax0 wax1 wax2 wax3
   ·obtain s|s:=h.byR74 22;obtain l|l:=step53 r 44;exact FQ.f8 Y29 2 o u7 u8 h.b0 h.so hg j wax0 l;exact j0 Kf 1 ζ n u4 o u8 h.b0 h.cz u3 ut av hg la j wax0 wax1 wax2 s l;rcases h.uCases with l|⟨l,u5,v7,v9,y0⟩;exact q0 K18 4 ζ n u4 u1 u0 h.b0 h.so h.cz u3 u9 ie g0x0 wax0 wax1 wax2 s l;obtain m|m:=step53 r 46;exact FQ.f9 Y2a 0 o h.b0 h.so hg ie j wax0 s v7 m;exact q0 K18 5 ζ n u4 u1 u0 h.b0 h.so h.cz u3 uv g0x0 wax0 wax1 wax2 l u5 m
   ·rcases h.ubv high with ⟨s,u2⟩|⟨s,u2,v3,u6⟩|⟨s,u2,v3,u6⟩|⟨s,u2,v3,u6,y6⟩|⟨s,u2,v3,u6,y6⟩;rcases h.cash67 with l|⟨l,u5⟩;exact g0 Yy 1 s l;obtain m|m:=h.byR74 21;obtain x|x:=h.byT74 23;obtain d|d:=step53 r 42;exact q1 K17 1 o u7 u8 hg ie lm d;exact j0 Kf 2 ζ n t h.bi h.cz v4 av lm j v0 g0x0 wax0 wax1 wax2 u5 m x d;obtain d|d:=step53 r 42;exact q1 K17 1 o u7 u8 hg ie lm d;exact j0 Kf 3 ζ n t u7 h.bi h.cz v4 av lm j v0 g0x0 wax0 wax1 wax2 u5 m d;rcases h.uCases with x|⟨x,v1,v5,v6,y8⟩;exact j0 Kf 4 ζ n t u1 u0 h.bi h.cz v4 ie lm j g0x0 wax0 wax1 wax2 u5 m x;obtain d|d:=step53 k 53;exact j0 Kf 5 ζ n t o h.bi h.cz v4 um ie j high.w5 g0x0 wax0 wax1 wax2 u5 m d;exact j0 Kf 6 ζ n t u1 u0 h.bi h.cz v4 uv j g0x0 wax0 wax1 wax2 u5 x v5 d;obtain l|l:=h.byR74 21;obtain m|m:=step53 r 42;exact FQ.f7 Y28 0 o u7 u8 hg lm j u2 m;rcases h.vCases with x|⟨x,v1,v5,v6,y8,y9⟩;obtain d|d:=step53 p 158;exact FQ.f9 Y2a 1 y2 o u7 j g0x0 wax0 u2 u6 l d;obtain v2|v2:=step53 k 53;exact j0 Kf 7 ζ n t h.bi h.cz ut j g0x0 wax0 wax1 wax2 s v3 l m x d v2;exact j0 Kf 8 ζ n t u0 u8 h.bi h.cz ut g0x0 wax0 wax1 wax2 s u6 l m x v2;exact FQ.f7 Y28 1 y2 u7 hg j v0 l x v1;rcases h.vCases with m|⟨m,v8,y3,y4,y5,y1⟩;rcases h.ueM high with ⟨x,v1⟩|x|⟨x,v1,v5,v6⟩|⟨x,v1,v5,v6⟩;exact g0 Yy 0 s x;exact j0 Kf 9 ζ n t u1 u0 h.bi h.cz ut j g0x0 wax0 wax1 wax2 s u6 l m x;obtain d|d:=ubS (ubj a) (by decide) 0;exact FQ.f2 K1c 4 ay v1 d;obtain v2|v2:=step53 p 189;exact j0 Kf 10 ζ n t h.bi h.cz ut ie j g0x0 wax0 wax1 wax2 s u2 l m v6 v2;exact j0 Kf 11 ζ n t u1 u0 h.bi h.cz ut j g0x0 wax0 wax1 wax2 s u2 m v1 v2;exact j0 Kf 12 ζ n t u0 h.bi h.cz ut j g0x0 wax0 wax1 wax2 s u2 l m v5 v6;exact j0 Kf 13 ζ n t u0 h.bi h.cz u9 ie j g0x0 wax0 wax1 wax2 u6 l m v8 y1;rcases h.vCases with l|⟨l,u5,v7,v9,y0,w0⟩;obtain m|m:=step53 k 53;exact FQ.f8 Y29 3 y2 lm j g0x0 wax0 u2 l m;exact j0 Kf 14 ζ n t u0 u8 h.bi h.cz ut hg j wax0 wax1 wax2 s v3 u6 l m;exact q1 K17 2 y2 u0 v0 v3 l u5;exact j0 Kf 15 ζ n t u1 o h.bi h.cz ut ie lm j g0x0 wax0 wax1 wax2 s u2 u6;exact j0 Kf 15 ζ n t u1 o h.bi h.cz ut ie lm j g0x0 wax0 wax1 wax2 s u2 u6
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact j0 K1d 0 ζ n u4 t u1 o h.bi h.cz u9 v4 av ie lm j v0 g0x0 wax0 y7
    ·exact j0 K1d 1 ζ n u4 t u1 o h.bi h.cz u9 v4 av ie lm j v0 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact j0 K1d 2 ζ u4 t u1 u0 o h.b0 h.so h.cz u3 ut av la j v0 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact j0 K1d 3 ζ u4 t u1 u0 o h.b0 h.so h.cz u3 ut av la j v0 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact j0 K1d 4 ζ u4 t u1 u0 o h.b0 h.so h.cz u3 ut av la j v0 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofF6463x81tr1




section ProofsLocalPay72PriceProofF6463x73tr10
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C1f:List FQ.C:=[⟨[X3d,X25],[1,1]⟩,⟨[X25,X3d],[1,1]⟩,⟨[X1b8,X1b9],[1,1]⟩]
private theorem Kx:FQ.allOk 1 C1f=true:=by decide +kernel
@[reducible] private noncomputable def C1g:List FQ.C:=[⟨[X3d,X2m,Xof],[1,2,1]⟩]
private theorem K26:FQ.allOk 2 C1g=true:=by decide +kernel
@[reducible] private noncomputable def C1h:List FQ.C:=[⟨[X1,X1y,X5,Xnk,X13z,X4s0,X4s1,X4s2,X4s3],[16,8,2,2,4,-2,1,1,6]⟩,⟨[X1,X1y,X5,X1f,X3k,Xkd,X4l,X40,X16g],[14,6,1,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,Xkd,X4l,X40,X16h],[14,6,1,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,Xkd,X40,X1iq,X1d1],[14,6,6,2,2,12,-6,1,10]⟩,⟨[Xva,Xvb,Xup,X1vt,X11f,X4b,X8n,X1er],[12,36,24,-9,4,4,28,36]⟩]
private theorem K1i:FQ.allOk 8 C1h=true:=by decide +kernel
@[reducible] private noncomputable def C1i:List FQ.C:=[⟨[Xw,X7,X22,Xe6,Xyy,X1vw,Xj7,Xka,Xwc,X1vx],[20,42,42,25,50,-10,15,1,5,2]⟩,⟨[Xw,X8g,Xxi,X3fg,X2ks,X4b,X2h,X4s4,X3fl,X8n],[80,20,40,5,2,40,4,100,4,40]⟩]
private theorem K20:FQ.allOk 9 C1i=true:=by decide +kernel
@[reducible] private noncomputable def C1j:List FQ.C:=[⟨[Xme,X0,X1,X6k,X6,X3,Xa,Xk,X2,X1r,Xm,Xf,X2e,X4,Xj],[1,qI1,13604677218,80,qI7,10,qY3,16853931728,qQ2,12756672603,10323203160,9676795340,-8026177480,qI8,qL7]⟩,⟨[Xme,X0,X1h,Xc,X1,X4a,X6,X3,Xa,X2,X2i,Xkl,Xi,Xb,Xyz],[4,qY4,kC4,kP0,13125896552,38707183280,qY5,40,qT8,46159751366,qT9,kC5,qF6,qY6,kM9]⟩,⟨[Xme,X0,X1h,Xc,X1,X7,Xe,X3,Xa,X2,Xkl,Xi,Xb,Xec,Xqd],[6,qP4,qU0,38707180880,174242352096,kH8,qN1,60,qU1,kK1,qU2,kG2,49647441585,kG3,32016482806]⟩,⟨[Xme,X0,X1h,Xc,X1,X4a,X6,X3,Xa,X2i,Xkl,Xi,Xo,X52,Xyz],[4,qY4,kC4,kP0,13125896552,38707183280,qY5,40,qT8,qT9,kC5,qF6,66196588780,13061456976,kM9]⟩,⟨[Xme,X0,X1h,Xc,X1,X7,Xe,X3,Xa,Xkl,Xi,Xo,Xec,X52,Xqd],[3,qN2,qK0,19353590440,87121176048,1639669235,kN0,30,qN9,qK1,81292807720,49647441585,qY7,qM1,16008241403]⟩,⟨[Xme,X0,X1h,X1,X6,X3,Xa,X8,Xbk,Xkl,X1j,Xel,Xo,X3z,X2o],[4,qY4,kC4,144152582564,qY5,40,qT8,13061456976,kM9,kC5,qF6,65513343006,qT9,kP0,kG3]⟩,⟨[Xme,X0,X1h,X1,X6,X3,Xa,X8,X4i,Xbk,Xkl,X1j,Xo,X3z,Xhc],[4,qY4,kC4,105445399284,qY5,40,qT8,13061456976,38707183280,kM9,kC5,-9733881292,qT9,kP0,qT9]⟩]
private theorem K15:FQ.allOk 14 C1j=true:=by decide +kernel
@[reducible] private noncomputable def C1k:List FQ.C:=[⟨[Xme,X0,X1h,X5,Xd,X6,X3,Xa,X17,X2,Xl,Xe1,X16,X3h,X58,X1dq],[2,qE5,qF3,859711960727,897278488204,qF7,20,kH9,qY6,6530728488,42433466523,qL4,250152348470,42085382468,qG5,qL4]⟩,⟨[Xme,X0,X1h,X9,X1,X5,Xg,X6,X3,X97,X30,Xf,X3h,X58,X16e,X8b],[2,qE5,qF3,49034003154,28068850451,141772100280,12095981023,qF7,20,qU3,4773384583,107224748920,10570823982,qG5,48046524,1416472764]⟩,⟨[Xme,X0,X1h,Xc,X1,X6,X3,X24,X8,Xk,Xl,Xm,X3h,X58,X4n,Xd0],[1,qI1,qI8,7293520606,1162844711,qI7,10,20660690480,qQ2,8434682803,8485438514,kE7,6484178206,qL7,244086548,24321988700]⟩,⟨[Xme,X0,X1h,X1,X5,X6,X3,X24,X8,X2,Xm,Xf,X16,X3h,X58,Xgi],[2,qE5,qF3,5274,29058901092,qF7,20,qU3,320218411,6210510077,16869365606,44982678380,18306491900,qK2,qG5,qY3]⟩,⟨[Xme,X0,X1h,X9,X1,Xg,X6,X3,X24,X2,Xf,X16,X3h,X58,Xb,Xgj],[2,qE5,qF3,18422233434,5274,16869365606,qF7,20,qU3,qL4,47322593440,15966576840,qK2,qG5,qN3,qY3]⟩,⟨[Xme,X0,X1h,X1,Xg,X6,X3,X24,X2,Xm,Xf,X3h,X58,Xb,X2h,Xgk],[2,qE5,qF3,5274,25513346006,qF7,20,qU3,17078663203,6001212480,33998784520,qK2,qG5,10547934715,3545555886,qY3]⟩,⟨[Xme,X0,X1h,X1,Xg,X6,X3,X2,X97,Xf,X3h,X58,Xb,X6u,X2h,Xep],[22,177924071732,24906788478,32538919014,343191729466,58938928290,220,199867720193,36007274880,421996329560,35730502962,9884670642,128029706825,3427306794,50136436236,4627549290]⟩,⟨[Xme,X0,X1h,X1,Xg,X6,X3,X24,X2,Xm,Xf,X3h,X58,Xb,X2h,Xg3],[2,qE5,qF3,5274,25513346006,qF7,20,4881730960,17078663203,6001212480,33998784520,qK2,qG5,10547934715,1104690406,122043274]⟩,⟨[Xme,X0,X1h,X1,Xg,X6,X3,X24,X2,Xm,Xf,X3h,X58,Xb,X2h,Xfs],[2,qE5,qF3,5274,30395076966,qF7,20,qW3,21960394163,1119481520,38880515480,qK2,qG5,15429665675,1104690406,kI0]⟩,⟨[Xme,X0,X1h,X1,X5,X6,X3,X8,Xk,Xm,Xf,X3h,X58,X6u,Xm7,Xgj],[17,137486782702,19246154733,267274818089,250661966302,45543717315,170,55511192148,304486735731,348422311171,127892540340,27609934107,7638154587,5125817588,164758421500,1098389386]⟩,⟨[Xme,X0,X1h,X9,X1,X5,X6,X3,X8,Xk,Xm,Xf,X3h,X58,Xm7,Xgk],[1,qI1,qI8,10983895060,3661300857,25513346006,qI7,10,qQ2,8434682803,kE7,kK2,qQ3,qL7,kC6,kL6]⟩,⟨[Xme,X0,X1h,X1,X5,X6,X3,X8,Xk,Xm,Xf,X16,X3h,X58,X6u,Xep],[1,qI1,qI8,3661300857,5376204996,qI7,10,qQ2,kE7,19418577463,3269523535,13729868725,qQ3,qL7,183064911,183064911]⟩,⟨[Xme,X0,X1h,X1,X5,X6,X3,X8,Xk,Xm,Xf,X16,X3h,X58,Xm7,Xg3],[1,qI1,qI8,2440868117,1104690406,qI7,10,qQ2,8434682803,kE7,4795064460,12204327800,qQ3,qL7,qW3,kI0]⟩,⟨[Xme,X0,X1h,X1,X5,X6,X3,X8,Xk,Xm,Xf,X16,X3h,X58,Xm7,Xfs],[2,qE5,qF3,2440870754,2209380812,qF7,20,6530728488,16869365606,31514558486,9590128920,29290386560,qK2,qG5,qW3,kI0]⟩,⟨[Xme,X0,X1h,X1,X5,X18,X6,X3,X1e,X2,Xf,X3h,X58,Xb,X7v,Xgt],[2,qE5,qF3,3674,2642771120,1600,qF7,20,20530661426,qL4,41321382560,qK2,qG5,qN3,10983893860,qY3]⟩,⟨[Xme,X0,X1h,X9,X1,X5,Xg,X6,X3,X24,X2,Xf,X3h,X58,Xb,Xgj],[2,qE5,qF3,34388810274,5274,31933153680,16869365606,qF7,20,qU3,qL4,63289170280,qK2,qG5,qN3,qY3]⟩]
private theorem Ke:FQ.allOk 15 C1k=true:=by decide +kernel
@[reducible] private noncomputable def C1l:List FQ.C:=[⟨[Xme,X0,X1h,Xg,X6,X3,X24,X1e,X2,X1r,Xf,X3h,X58,Xb,Xi,Xgk],[1,qI1,qI8,10983895060,qI7,10,kC6,4773381546,11539936523,2637,kK2,qQ3,qL7,8274572279,6001212480,kL6]⟩,⟨[Xme,X0,X1h,Xg,X6,X3,X2,X1r,Xf,X16,X3h,X58,Xb,X5n,Xi,Xep],[11,88962035866,12453394239,162346148006,29469464145,110,121447354423,10983923667,197395582336,18888118284,17865251481,4942335321,85528347739,1098389466,45208802328,qT8]⟩,⟨[Xme,X0,X1h,Xg,X6,X3,X24,X1e,X2,X1r,Xf,X3h,X58,Xb,Xi,Xg3],[1,qI1,qI8,12204327800,qI7,10,qW3,3552948806,11539936523,2637,kK2,qQ3,qL7,8274572279,6001212480,kI0]⟩,⟨[Xme,X0,X1h,Xg,X6,X3,X24,X1e,X2,X1r,Xf,X3h,X58,Xb,Xi,Xfs],[2,qE5,qF3,29290386560,qF7,20,qW3,2224166652,23079873046,5274,38880515480,qK2,qG5,16549144558,2238963040,kI0]⟩,⟨[Xme,X0,X1h,X1,X6,X3,X8,X3h,X58,X5n,X2o,X1j,Xgb,Xo,X3z,X5c],[1,qI1,qI8,20660693117,qI7,10,qQ2,qQ3,qL7,kL6,12290993500,39999997000,29290385760,qL4,30926021993,62047057263]⟩,⟨[Xme,X0,X1h,X9,X1,Xg,X6,X3,X24,X8,Xk,Xm,X3h,X58,X65,Xgj],[1,qI1,qI8,9211116717,31644587777,16417971223,qI7,10,kC6,qQ2,24242717757,23661296720,qQ3,qL7,31644585140,kL6]⟩,⟨[Xme,X0,X1h,X1,X5,Xg,X6,X3,X24,X8,Xk,Xm,X3h,X58,X65,Xgk],[1,qI1,qI8,16999394897,3545555886,10983895060,qI7,10,kC6,qQ2,20465677203,21772776443,qQ3,qL7,kK2,kL6]⟩,⟨[Xme,X0,X1h,X9,X1,Xg,X6,X3,X8,Xk,X97,Xm,X3h,X58,X65,Xep],[1,qI1,qI8,57871167,20660693117,10926023893,qI7,10,qQ2,38887910637,10983894660,14508051170,qQ3,qL7,31644585140,kL6]⟩,⟨[Xme,X0,X1h,X1,Xg,X6,X3,X24,X8,Xk,X1r,Xm,X3h,X58,X65,Xg3],[1,qI1,qI8,16447049694,12204327800,qI7,10,qW3,qQ2,17472466520,552345203,19999998500,qQ3,qL7,kK2,kI0]⟩,⟨[Xme,X0,X1h,X1,Xg,X6,X3,X24,X8,Xk,X1r,Xm,X3h,X58,X65,Xfs],[2,qE5,qF3,37775830348,29290386560,qF7,20,qW3,6530728488,34944933040,1104690406,39999997000,qK2,qG5,38880515480,kI0]⟩,⟨[Xme,X0,X1h,X1,X5,Xg,X6,X3,X24,X2,Xm,Xf,X3h,X58,Xb,Xgk],[2,qE5,qF3,5274,7091111772,21967790120,qF7,20,qU3,13533107317,9546768366,33998784520,qK2,qG5,7002378829,qY3]⟩,⟨[Xme,X0,X1h,X9,Xg,X6,X3,X2,X1r,Xf,X16,X3h,X58,Xb,X6d,Xep],[5,40437289030,5660633745,3035342685,78786383030,13395210975,50,57699682615,13185,99999992500,3303459900,8120568855,2246516055,41372861395,549194733,1281454377]⟩,⟨[Xme,X0,X1h,X1,X5,Xg,X6,X3,X24,X2,Xm,Xf,X3h,X58,Xb,Xg3],[2,qE5,qF3,5274,2209380812,24408655600,qF7,20,4881730960,15973972797,7105902886,33998784520,qK2,qG5,9443244309,122043274]⟩,⟨[Xme,X0,X1h,X1,X5,Xg,X6,X3,X24,X2,Xm,Xf,X3h,X58,Xb,Xfs],[2,qE5,qF3,5274,2209380812,29290386560,qF7,20,qW3,20855703757,2224171926,38880515480,qK2,qG5,14324975269,kI0]⟩,⟨[Xme,X0,X1h,Xc,X1,X6,X3,X1w,X2i,Xbk,Xkl,Xi,X2d,X41,X1od,X8b],[4,qY4,kC4,116381491532,36558205160,qY5,40,214449497840,33738731212,kM9,kC5,qF6,1345302672,151420380868,14645192880,qT8]⟩,⟨[Xi6,X3l,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xr,X7j,X3r,Xbk,X1dv,Xl7],[6,qU0,kK3,16409506358,kH8,qN1,60,qU1,qY8,24106361342,kG2,qP4,256144819478,46899940063,qU2,kG3]⟩]
private theorem Ki:FQ.allOk 15 C1l=true:=by decide +kernel
@[reducible] private noncomputable def C1m:List FQ.C:=[⟨[Xi6,X3l,Xc,X1,X7,Xe,X4,Xa,X17,X7j,X3r,Xbk,X1dv,X2d,Xi,Xl7],[6,qU0,kK3,16409506358,kH8,qN1,60,qU1,138479254098,qP4,256144819478,46899940063,qU2,qY8,kG2,kG3]⟩,⟨[Xi6,X3l,X1,X7,Xe,X4,Xa,X2,Xr,X7j,X3r,Xh,X46,Xxs,Xmo,X20c],[3,qK0,118766542183,1639669235,kN0,30,qN9,qM1,49647441585,qN2,12226334383,31645366135,41986770382,36929652487,1181235440,qK1]⟩,⟨[Xi6,X0,X5,X7,Xe,X4,Xa,X17,X2,Xh,Xv,X3f,Xen,X16i,Xds,X2pe],[2,qE5,262815073473,54677550345,60035634735,20,kH9,qY6,6530728488,102672528533,-56734398695,36015206278,qF3,qG5,106195386101,160753312565]⟩,⟨[Xi6,X0,X9,X1,X6,X4,Xa,X2,Xv,X3f,Xen,X16i,Xds,X1tu,Xi,Xb],[2,qE5,42636893798,kE8,qF7,20,kH9,qL4,3301236040,36015206278,qF3,qG5,46159751366,qN1,79999994000,qN3]⟩,⟨[Xi6,X0,X1,X7,Xe,X4,Xa,X8,Xh,Xv,X3f,Xen,X16i,Xds,X1j,Xo],[3,qN2,160753312565,1639669235,kN0,30,qN9,qM1,73632136517,-4724941760,54022809417,qK0,qK1,qY7,7660671203,kK1]⟩,⟨[Xi6,X0,X1,X6,Xe,X4,Xa,X2,X1w,X30,X1r,Xv,X3o,X3f,Xv3,X2pf],[3,qN2,64896366328,5563100792,2474025793,30,qN9,qM1,21608310081,11377422576,kI1,2477828267,55051943914,54022809417,qK0,qK1]⟩]
private theorem K16:FQ.allOk 15 C1m=true:=by decide +kernel
@[reducible] private noncomputable def C1n:List FQ.C:=[⟨[Xi6,X3l,Xc,X1,X1i,X7,Xe,X4,Xa,X8,Xk,X10,X7j,X3r,X1dv,X2g,X106],[5,5660633745,8807143920,56363232373,13922240228,24077103929,37472314904,50,kC6,16326821220,34932797737,50110725384,40437289030,128076728749,2246516055,24805762095,64032965612]⟩,⟨[Xi6,X3l,Xc,X1,X1i,X7,Xe,X4,Xa,X8,X2,X10,X7j,X3r,Xbk,X1dv,X106],[20,22642534980,35228575680,265142148844,194601228644,116153025392,169733869292,200,14645192880,16105222298,49202062582,121064462832,161749156120,432928476292,24805762095,8986064220,315665691476]⟩,⟨[Xi6,X3l,Xc,X1,X1i,X7,Xe,X4,Xa,X10,X7j,X3r,X1dv,X2d,Xi,X2g,X106],[15,16981901235,26421431760,169089697119,76699518421,72231311787,112416944712,150,10983894660,115399378415,121311867090,384230186247,6739548165,48980463660,34932797737,74417286285,192098896836]⟩,⟨[Xi6,X3l,Xc,X1,X5,X1i,X7,Xe,X4,Xa,X10,X7j,X3r,Xbk,X1dv,X2d,X106],[60,67927604940,kP1,kP2,98404125164,kP3,kP4,kP5,600,43935578640,kP6,kP7,1298785428876,74417286285,26958192660,kP8,946997074428]⟩,⟨[Xi6,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xr,X3r,Xv,Xj,X1zk,X20d,Xae],[6,qP4,kK3,16409506358,kH8,qN1,60,qU1,qY8,24106361342,kG2,207620072642,-9449883520,qU0,qY7,qU2,qY7]⟩,⟨[Xi6,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xr,X3r,Xv,X1zm,Xen,X3b,Xae],[6,qP4,kK3,16409506358,kH8,qN1,60,qU1,qY8,24106361342,kG2,207620072642,-9449883520,qY7,qU0,qU2,qY7]⟩,⟨[Xi6,X0,Xc,Xd,X6,X4,Xa,X2,X3r,Xv,X1zo,Xen,X16i,Xae,X20e,X3fm,Xb],[2,qE5,109439391484,79999994000,qF7,20,kH9,qL4,268137364286,3301236040,76038142641,qF3,qG5,76038142641,105916533916,qN1,qN3]⟩,⟨[Xi6,X0,X9,X1,X6,X4,X17,X10,Xv,X3f,Xen,X16i,Xds,X1tu,Xi,Xf0,X26],[1,qI1,10334552239,70033491977,qI7,10,4773384583,kC6,16295810900,18007603139,qI8,qL7,8434682803,53612374460,36338698780,24023262,708236382]⟩,⟨[Xi6,Xc,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X7j,Xv,X2pg,Xnp,X1ge,Xae,X2ph],[6,kK3,79700238628,63290732270,kH8,qN1,60,qU1,qY8,99294883170,qP4,-9449883520,qU0,21566555298,qU2,qY7,58644566045]⟩,⟨[Xi6,X1,X6,Xe,X4,Xa,X2,X1w,X30,X1r,Xv,X3o,Xnp,X1ge,X4j,X14p,X1s],[3,64896366328,5563100792,2474025793,30,qN9,qM1,21608310081,11377422576,kI1,2477828267,55051943914,10783277649,qK1,qK0,6739548165,-24262373418]⟩,⟨[Xi6,X1,X6,Xe,X4,Xa,X2,X1w,X30,X1r,Xv,X3o,X1ge,X4j,X14p,Xm0,X2n],[3,64896366328,5563100792,2474025793,30,qN9,qM1,21608310081,11377422576,kI1,2477828267,55051943914,qK1,qK0,6739548165,-2695819843,qI1]⟩,⟨[Xi6,X1,X6,Xe,X4,Xa,X2,X1w,X30,X1r,X7j,Xv,X3o,X1ge,X4j,X14p,Xqo],[3,64896366328,5563100792,2474025793,30,qN9,qM1,21608310081,11377422576,kI1,13479095769,2477828267,55051943914,qK1,qK0,6739548165,10783277649]⟩,⟨[Xi6,X0,X5,X7,Xe,X4,Xa,X2,X10,X3r,Xh,X5e,X7k,X1c,Xo3,Xj,X1gf],[6,qP4,151272903813,130934356645,814426393,60,qU1,qY8,qY6,104345153368,62528519007,73097091711,57478393291,-106195386101,24916492352,qU0,qU2]⟩,⟨[Xi6,X0,X3l,X5,X7,X4,Xa,X8,Xk,X10,X3r,Xh,X5e,X1c,Xjw,X1gd,X1kq],[3,qN2,qK0,104375648552,65874391519,30,qN9,qM1,65403764883,44881130644,109650969975,31671472700,36955759052,-81836889696,12458246176,qK1,57478393291]⟩,⟨[Xi6,X0,X3l,X1,X7,Xe,X4,Xa,X8,X5e,X1c,X3f,Xjw,X1gd,X14o,Xi,Xo],[3,qN2,qK0,76552603344,8685384371,6153938252,30,qN9,qM1,kI1,-5284286352,43454236713,-300521048,qK1,70109278949,74247092584,kK1]⟩,⟨[Xi6,X0,X3l,Xc,X1,X7,Xe,X4,Xa,X17,X3r,X1c,Xjw,X1gd,Xi,X2d,X6i],[10,80874578060,11321267490,17614287840,132571074422,58076512696,84866934646,100,qU3,230798756830,135589660086,kL7,22368022823,4493032110,60532231416,32653642440,kG3]⟩]
private theorem Kq:FQ.allOk 16 C1n=true:=by decide +kernel
@[reducible] private noncomputable def C1o:List FQ.C:=[⟨[Xi6,X0,X3l,Xc,X1,X7,Xe,X4,Xa,X8,X3r,X1c,Xjw,X1gd,X1j,X6t,Xo],[10,80874578060,11321267490,17614287840,132571074422,58076512696,84866934646,100,qU3,32653642440,135589660086,kL7,22368022823,4493032110,60532231416,kL7,230798756830]⟩,⟨[Xi6,X0,X9,X1,X5,X7,X4,Xa,X8,X2,X10,X3r,X5e,X1c,Xsq,Xj,X3b],[10,80874578060,67252646806,47704139776,12433679676,142943447342,100,qU3,26703130663,5950511777,72965911092,135589660086,84866934646,kL7,22368022823,11321267490,4493032110]⟩,⟨[Xi6,X0,X3l,X5,X1i,X7,X4,Xa,X2,X10,X3r,X5e,X1c,Xo4,X94,Xxu,Xpu],[6,qP4,qU0,25401439406,24992494198,100077310338,60,qU1,qY8,qY6,124287521850,58075781754,-116166570342,16998624177,qU2,47507209050,11729104218]⟩,⟨[Xi6,X0,X3l,X9,X1,X7,Xe,X4,Xa,X2,X10,Xh,X1c,X3f,Xo4,X94,X105],[18,145574240508,20378281482,20232561562,679500958708,42936309800,91159069310,180,13180673592,58776556392,99294883170,256068785590,-99294883170,125547090162,9461734555,8087457798,308007065264]⟩,⟨[Xi6,X0,X9,X1,X6,X4,X10,Xh,X3g,X1c,Xu,X3f,X8c,Xj,Xv4,Xf0,X26],[3,qN2,14437089763,85703562753,8037126585,30,kE7,41213594785,49951076240,145079844137,kE7,144378192731,-27987422670,qK0,qK1,72069786,2124709146]⟩,⟨[Xi6,X0,X6,X4,X2,X1c,X3f,X8c,Xj,Xv4,Xb,Xbv,Xhm,Xi,Xgh,X1cn,X14r],[4,qY4,qY5,40,46159751366,kE8,216182995120,-34387527621,kC4,kC5,qY6,kE8,301502661442,87923696718,137106867428,105445399284,qT8]⟩,⟨[Xi6,X0,Xc,X1i,X6,X4,X2,X3f,X8c,Xj,Xv4,Xb,X7w,Xi,X4s5,Xgh,Xlr],[42,339673227852,546151055882,360381456410,112519772190,420,484677389343,756319331838,17331489210,47549323458,18870734862,347532091095,36038145641,1679999874000,41321386234,472171046954,1847951250080]⟩,⟨[Xi6,X0,X9,X1,X6,X4,X2,X1c,X3f,X8c,Xj,Xv4,Xb,Xa1,X7w,Xi,Xcu],[2,qE5,27991700918,41321386234,qF7,20,qL4,27983286920,91981780118,-11335685340,qF3,qG5,qN3,20660690480,qY3,79999994000,52175248966]⟩,⟨[Xi6,X0,X6,X4,X2,X1c,X3f,X8c,Xj,Xv4,Xb,Xbv,Xhm,Xi,X3fn,Xgh,X1cn],[4,qY4,qY5,40,46159751366,kE8,216182995120,-34387527621,kC4,kC5,qY6,kE8,301502661442,87923696718,qT8,137106867428,105445399284]⟩,⟨[Xi6,X0,Xc,X1i,X6,X4,X2,X3f,X8c,Xj,Xv4,Xb,X7w,Xi,Xgh,X2kt,Xlr],[42,339673227852,546151055882,360381456410,112519772190,420,484677389343,756319331838,17331489210,47549323458,18870734862,347532091095,36038145641,1679999874000,472171046954,41321386234,1847951250080]⟩,⟨[Xi6,X0,X1,X1i,X6,X4,X2,X3f,X8c,Xj,Xv4,Xb,Xbv,Xhm,Xi,Xgh,X1xe],[2,qE5,33369108002,qN1,qF7,20,qL4,36015206278,-4013088900,qF3,qG5,qN3,qN1,61990485438,60646402360,35184325712,kH9]⟩,⟨[Xi6,X0,X9,X1,X6,X4,X2,X1c,X3f,X8c,Xj,Xv4,Xb,Xa1,Xi,X3fn,Xcu],[2,qE5,42636893798,kE8,qF7,20,qL4,kN0,55368797918,-4013088900,qF3,qG5,qN3,kN0,79999994000,kH9,55836547186]⟩,⟨[Xi6,X0,Xc,X1,X6,X4,X8,X1c,Xu,X3f,X8c,Xj,Xv4,X7w,X1j,X6t,Xo],[3,qN2,kI1,4903419148,8037126585,30,qM1,15887305897,57078660203,85797421211,-17003528010,qK0,qK1,1098389466,-108314649812,4903411237,kK1]⟩,⟨[Xi6,X0,Xc,X1,X4,X2,X1c,X3f,X8c,Xj,Xv4,Xb,Xeq,Xi,X2m,Xlr,Xtl],[8,64699662448,131252973312,303879425536,80,qT9,-63029116972,18002591168,33703708163,9057013992,3594425688,66196588780,qT8,378580747520,21432337560,316185798092,33738731212]⟩,⟨[Xi6,X0,Xc,X1,X1i,X4,X2,X3r,X1c,X8c,Xj,Xv4,Xb,Xi,X2m,Xlr,X1xe],[8,64699662448,14091430272,309737502688,qT9,80,qT9,40578180352,-92319502732,26381111723,9057013992,3594425688,66196588780,319999976000,21432337560,169733869292,5858077152]⟩,⟨[Xi6,X0,X9,X5,X6,X4,X2,Xh,X3g,X1c,X3f,X8c,Xj,Xv4,Xb,Xam,Xcl],[6,qP4,57819037112,124829667654,16074253170,60,kK1,364829649654,162931269452,416217922218,288756385462,-55974845340,qU0,qU2,49647441585,94543675458,qU1]⟩]
private theorem Kj:FQ.allOk 16 C1o=true:=by decide +kernel
@[reducible] private noncomputable def C1p:List FQ.C:=[⟨[Xi6,X0,X3l,X5,Xd,X6,X4,X27,X2,X10,Xh,X3g,X1c,Xu,X3f,Xf3,X2pi],[3,qN2,qK0,53270068251,20151877592,8037126585,30,qN9,qM1,qN3,9577935284,12665442704,23643959849,31747774795,50648958299,10413191214,qK1]⟩,⟨[Xi6,X0,X3l,X5,Xd,X6,X4,X27,X2,X10,Xh,X3g,X1c,Xu,X3f,X20c,Xqy],[3,qN2,qK0,53270068251,20151877592,8037126585,30,qN9,qM1,qN3,9577935284,12665442704,23643959849,31747774795,50648958299,qK1,10413191214]⟩,⟨[Xi6,X3l,X9,X1,X7,Xe,X4,Xa,X8,X10,X3g,X5e,X1c,Xu,Xvj,X1s,Xkn],[24,27171041976,90148272974,328903360890,123730641935,4600612585,240,17574231456,78368741856,184639005464,40709042775,91713521015,-154225398154,97526097034,-233203479416,-194098987344,10783277064]⟩,⟨[Xi6,X3l,X9,X1,X7,Xe,X4,Xa,X8,X10,X3g,X5e,X1c,Xu,Xm0,X2n,Xkn],[24,27171041976,90148272974,328903360890,123730641935,4600612585,240,17574231456,78368741856,184639005464,40709042775,91713521015,-154225398154,97526097034,-168503816968,64699662448,10783277064]⟩,⟨[Xi6,X3l,X9,X1,X7,Xe,X4,Xa,X8,X10,X3g,X5e,X1c,Xu,Xz0,Xqo,Xkn],[24,27171041976,90148272974,328903360890,123730641935,4600612585,240,17574231456,78368741856,184639005464,40709042775,91713521015,-154225398154,97526097034,39104492072,194098987344,10783277064]⟩]
private theorem K1j:FQ.allOk 16 C1p=true:=by decide +kernel
@[reducible] private noncomputable def C1q:List FQ.C:=[⟨[Xi6,X0,Xc,X1,X5,X1i,X7,Xe,X4,Xa,X8,X10,X3r,Xv,Xj,X16j,X20d,Xa2],[60,kP7,kP1,kP2,98404125164,kP3,kP4,kP5,600,43935578640,kP8,kP6,813537960516,536832547752,67927604940,kA7,26958192660,kA7]⟩,⟨[Xi6,X0,Xc,X1,X5,X1i,X7,Xe,X4,Xa,X8,X10,X3r,Xv,X16k,Xen,X3b,Xa2],[60,kP7,kP1,kP2,98404125164,kP3,kP4,kP5,600,43935578640,kP8,kP6,813537960516,536832547752,kA7,67927604940,26958192660,kA7]⟩,⟨[Xi6,X0,Xc,X1,X5,X1i,X7,Xe,X4,Xa,X8,X10,X3r,Xv,X14s,Xen,X16i,Xa2],[60,kP7,kP1,kP2,98404125164,kP3,kP4,kP5,600,43935578640,kP8,kP6,813537960516,536832547752,kA7,67927604940,26958192660,kA7]⟩,⟨[Xi6,X0,Xc,Xd,X6,X4,Xr,X10,X3r,Xv,X14s,Xen,X16i,X3m,X20e,X3fm,X2d,X26],[1,qI1,92417370511,31565314197,qI7,10,4773384583,kC6,187496242361,16295810900,51375961375,qI8,qL7,51375961375,94317239947,53612374460,336325668,qY3]⟩,⟨[Xi6,X1,X1i,X7,Xe,X4,Xa,X8,X10,X30,X1r,X7j,X1d,X3o,X16l,Xnp,X2pj,Xa2],[24,311737953633,166207103826,32017120920,96314133600,240,17574231456,78368741856,158142605358,18607454751,42274290816,194098987344,89216802688,29866788745,27171041976,410615930376,10783277064,81087427296]⟩]
private theorem K1k:FQ.allOk 17 C1q=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCg3:Rules53 .f 64 ⟨38717187836,36038145641,-39999997000,8026177800,24730493703,-32756671103,-1650618020,0,8087457806,30995242319,732259644,3265364244,-18007603139,10,1132126749,0,449303211⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have t:=h.q.hi
  have x:=h.q.hr
  have d:=h.q.hv.1
  have u0:=h.limit
  have u2:=h.pay.pole.1
  have u5:=h.q.he.1
  have u6:=h.pay.pos
  have u7:=hz.hw
  have v0:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact FQ.f14 K15 0 ζ n t h.q.hs h.bi h.cz u6 un ut ue ezr erz t0 l0 y0
  ·rcases h.noGPay with u1|⟨u1,v2⟩|u1
   ·exact f0 Ke 0 ζ n s d h.q.hv.2 h.bi h.cz u6 um ut ez az u7 t0 y0 u1
   ·rcases h.cash67 with m|⟨m,y⟩;exact g0 Kx 0 u1 m;exact f0 Ke 1 ζ n s u5 t d x h.bi h.cz av ur erz t0 y0 v2 y
   ·rcases h.ucJ with ⟨m,y⟩|⟨m,y⟩|⟨m,y,u8,u3⟩|⟨m,y,u8,u3⟩|⟨m,y,u8,u3⟩|⟨m,y,u8,u3⟩|⟨m,y,u8,u3⟩
    ·rcases h.cash67 with l|⟨l,u9⟩;exact g0 Kx 0 m l;exact f0 Ke 1 ζ n s u5 t d x h.bi h.cz av ur erz t0 y0 y u9
    ·exact f0 Ke 2 ζ n s v0 t h.bi h.cz u0 u2 un ez ezr t0 y0 u1 y
    ·exact f0 Ke 3 ζ n s t d h.bi h.cz u0 u2 ut ezr erz u7 t0 y0 u3
    ·rcases h.zero66 with l|l|l|l;exact g0 Kx 1 m l;exact p0 Y4 0 y l;rcases h.zero67 with j|j|j|⟨j,u4⟩|j|j|j;exact g0 Kx 1 m j;exact p0 Y4 0 y j;exact f0 Ke 4 ζ n s u5 t x h.bi h.cz u0 ut erz u7 t0 y0 m j;exact f0 Ke 5 ζ n s t x h.bi h.cz u0 ut ezr erz t0 y0 m l u4;exact f0 Ke 6 ζ n s t x h.bi h.cz ut av erz t0 y0 m u3 l j;exact f0 Ke 7 ζ n s t x h.bi h.cz u0 ut ezr erz t0 y0 m l j;exact f0 Ke 8 ζ n s t x h.bi h.cz u0 ut ezr erz t0 y0 m l j;rcases h.zero67 with j|j|j|⟨j,u4⟩|j|j|j;exact g0 Kx 1 m j;exact p0 Y4 0 y j;exact f0 Ke 9 ζ n s t d h.bi h.cz u2 un ezr erz t0 y0 u3 l j;exact f0 Ke 10 ζ n s u5 t d h.bi h.cz u2 un ezr erz t0 y0 l u4;exact f0 Ke 11 ζ n s t d h.bi h.cz u2 un ezr erz u7 t0 y0 u3 j;exact f0 Ke 12 ζ n s t d h.bi h.cz u2 un ezr erz u7 t0 y0 l j;exact f0 Ke 13 ζ n s t d h.bi h.cz u2 un ezr erz u7 t0 y0 l j
    ·exact f0 Ke 14 ζ n s t d h.q.ha h.bi h.cz re ut erz t0 y0 m u8 u3
    ·rcases h.neg hz with l|⟨l,u9⟩
     ·rcases h.vCases with j|⟨j,u4,v8,v9,y1,v4⟩
      ·rcases h.zero67 with o|o|o|⟨o,v5⟩|o|o|o;exact g0 Kx 1 m o;exact p0 Y4 0 y o;exact f0 Ke 15 ζ n s u5 t d x h.bi h.cz u0 ut erz t0 y0 m o;exact f0 Ki 0 ζ n s x h.bi h.cz u0 re ut ue erz t0 y0 m j v5;exact f0 Ki 1 ζ n s x h.bi h.cz ut ue erz u7 t0 y0 m u3 j o;exact f0 Ki 2 ζ n s x h.bi h.cz u0 re ut ue erz t0 y0 m j o;exact f0 Ki 3 ζ n s x h.bi h.cz u0 re ut ue erz t0 y0 m j o
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
       exact f0 Ki 4 ζ n s t h.bi h.cz u2 t0 y0 u3 l j u4 v4 ve vr
     ·rcases h.zero67 with j|j|j|⟨j,u4⟩|j|j|j;exact g0 Kx 1 m j;exact p0 Y4 0 y j;exact f0 Ki 5 ζ n s u5 t x h.bi h.cz u0 u2 un ezr t0 y0 l j;exact f0 Ki 6 ζ n s t d x h.bi h.cz u0 u2 un ezr t0 y0 l u4;exact f0 Ki 7 ζ n s u5 t x h.bi h.cz u2 un av ezr t0 y0 l j;exact f0 Ki 8 ζ n s t x h.bi h.cz u0 u2 un ue ezr t0 y0 l j;exact f0 Ki 9 ζ n s t x h.bi h.cz u0 u2 un ue ezr t0 y0 l j
    ·rcases h.zero67 with l|l|l|⟨l,u9⟩|l|l|l;exact g0 Kx 1 m l;exact p0 Y4 0 y l;exact f0 Ke 15 ζ n s u5 t d x h.bi h.cz u0 ut erz t0 y0 m l;exact f0 Ki 10 ζ n s t d x h.bi h.cz u0 ut ezr erz t0 y0 m u9;exact f0 Ki 11 ζ n s u5 x h.bi h.cz ut ue erz u7 t0 y0 m u3 l;exact f0 Ki 12 ζ n s t d x h.bi h.cz u0 ut ezr erz t0 y0 m l;exact f0 Ki 13 ζ n s t d x h.bi h.cz u0 ut ezr erz t0 y0 m l
  ·have tf:4*(k-r+w)≤ -64:=by clear ζ;omega
   rcases h.vCases with u1|⟨u1,v2,y2,v6,y3,v3⟩
   ·rcases h.fix with m|⟨m,y,u8⟩;obtain l|l:=h.byR74 7;exact q1 Y10 0 d ez kwz tf l;obtain j|j:=ubV hb0 (by decide) (-2);exact FQ.f14 K15 1 ζ n s v0 t h.q.hK h.bi h.cz u6 ut kwz y0 u1 m j;exact FQ.f14 K15 2 ζ n s v0 t h.b0 h.so h.cz u6 ut y0 u1 m l j;rcases h.uCases with l|⟨l,u9,v7,y4,y5⟩;obtain j|j:=h.byR74 7;exact q1 Y10 0 d ez kwz tf j;obtain o|o:=h.byT74 0;exact FQ.f2 K26 0 m l o;obtain v1|v1:=ubV hb0 (by decide) (-2);exact FQ.f14 K15 3 ζ n s v0 t h.q.hK h.bi h.cz u6 kwz y0 u1 l o v1;exact FQ.f14 K15 4 ζ n s v0 t h.b0 h.so h.cz u6 y0 u1 l j o v1;rcases h.cash67 with j|⟨j,u4⟩;exact g0 Kx 0 m j;exact f0 Ki 14 ζ n s v0 t h.bi h.cz uk kwz tf y0 u1 m l v7 u4
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u1
    rcases h.neg hz with m|⟨m,y⟩;exact FQ.f14 K15 5 ζ n s t h.bi h.cz u6 u2 tf y0 u1 v6 v3 ve m;exact FQ.f14 K15 6 ζ n s t h.bi h.cz u6 u2 kz tf y0 u1 v3 ve y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hL
  have s:=h.q.hi
  have t:=h.pay.pos
  have o:=h.q.he.2
  have u1:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,j⟩|⟨m,j⟩;rcases h.fix with y|⟨y,u0,u2⟩;rcases hf with d|d;rcases more (by clear ζ;omega) with l|l;exact q0 Kq 0 ζ n o s h.q.ha h.b0 h.so h.cz t u1 un av cm hg j d l;exact f0 Ki 15 ζ n o s h.b0 h.so h.cz t u1 un uv cm hg m j l;rcases more (by clear ζ;omega) with l|l;exact q0 Kq 1 ζ n o s h.q.ha h.b0 h.so h.cz t u1 ut av cm hg m j l;exact f0 Ki 15 ζ n o s h.b0 h.so h.cz t u1 un uv cm hg m j l;rcases h.cash67 with d|⟨d,u3⟩;exact g0 Kx 0 y d;rcases hf with l|l;rcases more (by clear ζ;omega) with x|x;exact q0 Kq 2 ζ n o s h.q.ha h.b0 h.so h.cz t av cm hg j y u0 l x;exact f0 K16 0 ζ n o s h.b0 h.so h.cz t um cm hg m j y u0 x;rcases more (by clear ζ;omega) with x|x;exact q0 Kq 3 ζ n o s h.q.hv.1 h.q.ha h.b0 h.so h.cz t av cm hg m j y x;exact f0 K16 0 ζ n o s h.b0 h.so h.cz t um cm hg m j y u0 x;exact f0 K16 1 ζ n s h.b0 h.so h.cz t ut uv cm hg ie gr her m j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.pay.pos
  have s:=h.q.hi
  have x:=h.q.hc
  have d:=h.q.he.2
  have u0:=h.pay.pole.1
  have u2:=h.q.hv.1
  have u5:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact j0 K1k 0 ζ x d s u2 h.q.ha h.b0 h.so h.cz m u0 av hg hk hL wax0 wax1 j;exact q0 Kq 4 ζ x d s h.b0 h.so h.cz m u0 un uv hg hk hL wax0 wax1 j
   ·rcases nu with j|j;exact j0 K1k 1 ζ x d s u2 h.q.ha h.b0 h.so h.cz m u0 av hg hk wax0 wax1 wax3 j;exact q0 Kq 5 ζ x d s h.b0 h.so h.cz m u0 un uv hg hk wax0 wax1 wax3 j
   ·rcases nu with j|j
    ·exact j0 K1k 2 ζ x d s u2 h.q.ha h.b0 h.so h.cz m u0 av hg hk wax0 wax1 wax3 j
    ·obtain n|n:=h.byR74 15
     ·obtain l|l:=step53 k 9;exact FQ.f8 K1i 0 u2 u5 h.b0 h.so hg hk wax0 j l;rcases h.cash67 with o|⟨o,u6⟩;exact q0 Kq 6 ζ x d u5 h.bi h.cz m ut hg hk wax0 wax1 wax3 j n l o;exact j0 K1k 3 ζ x d u5 h.bi h.cz uv av hg hk wax0 wax1 wax3 j n l o u6
     ·obtain l|l:=step53 k 10
      ·exact f0 K16 2 ζ x u2 h.b0 h.so h.cz m um ut ie hk g0x0 wax1 wax3 n l
      ·rcases h.vCases with o|⟨o,u6,v1,v2,v3,u8⟩
       ·rcases h.fix with u3|⟨u3,v4,u9⟩;exact f0 K16 3 ζ x h.q.he.1 s h.bi h.cz m ut hk g0x0 wax1 wax3 n l o u3;rcases h.cash67 with u7|⟨u7,v0⟩;exact g0 Kx 0 u3 u7;exact q0 Kq 7 ζ x h.q.he.1 s h.bi h.cz um av hk g0x0 wax1 wax3 n l o u9 v0
       ·have vr:=hv o
        exact f0 K16 4 ζ x s h.b0 h.so h.cz m u0 ie hk g0x0 wax1 wax3 n o u8
   ·exact f0 K16 5 ζ x s h.bi h.so h.cz m ut uk ur ue hk rv g0x0 wax0 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;exact j0 K1k 4 ζ s h.q.ha h.b0 h.so h.cz m u0 av ur ue cm hs rv lmu g0x0 y j;rcases uca nuq with n|⟨n,u4⟩;exact q0 Kq 8 ζ d s u5 h.b0 h.so h.cz m ut uv cm hk lmu g0x0 y j n;rcases h.bucket hg with l|⟨l,u1⟩|⟨l,u1⟩|⟨l,u1⟩;exact g0 Kx 2 g0x0 l;exact q0 Kq 9 ζ s h.bi h.so h.cz m ut uk ur ue hk rv g0x0 y n u4 u1;exact q0 Kq 10 ζ s h.bi h.so h.cz m ut uk ur ue hk rv y n u4 l u1;exact q0 Kq 11 ζ s h.bi h.so h.cz m ut uk ur ue cm hk rv y n u4 u1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have n:=h.q.hc
  have t:=h.q.hi
  have u1:=h.q.hv.1
  have u2:=h.q.he.2
  have u5:=h.pay.pos
  have u6:=h.q.hL
  have u7:=h.q.ha
  have u8:=h.q.he.1
  have v1:=h.pay.pole.1
  have v2:=high.w2
  have v3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 K1i 1 u1 v3 u7 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 K1i 2 u1 v3 u7 h.b0 h.so hg hw j wax0
   ·exact q0 Kq 12 ζ n u1 h.b0 h.so h.cz u5 ut av hg ie la hw j wax0 wax1 wax2
   ·obtain l|l:=step53 r 57;exact q0 Kq 13 ζ n u6 u1 h.b0 h.cz u5 v1 un av hg ie la j wax0 wax1 l;rcases h.vCases with m|⟨m,v4,v6,v7,v8,v5⟩;rcases h.uCases with d|⟨d,v9,y0,y4,y5⟩;exact q0 Kq 14 ζ n u6 t h.b0 h.so h.cz u5 v1 la j g0x0 wax0 wax1 l m d;exact q0 Kq 15 ζ n u6 u2 t h.b0 h.so h.cz u5 um hg j wax0 wax1 m v9 y0;exact q0 Kj 0 ζ n u6 u2 t h.b0 h.so h.cz u5 v1 hg j wax0 wax1 m v4 v5
   ·exact q0 Kj 1 ζ n u8 t u1 h.b0 h.cz u5 v1 ut av hg la j wax0 wax1 wax3
   ·obtain l|l:=h.byR74 22;obtain m|m:=step53 r 44;exact FQ.f8 K1i 3 u1 v3 u7 h.b0 h.so hg j wax0 m;exact q0 Kj 2 ζ n u6 u1 u7 h.b0 h.cz u5 ut av hg la j wax0 wax2 l m;exact q0 Kj 3 ζ n u6 u8 t h.b0 h.so h.cz u5 ut av ie j g0x0 wax0 wax2 l
   ·rcases h.ubv high with ⟨l,x⟩|⟨l,x,u9,u0⟩|⟨l,x,u9,u0⟩|⟨l,x,u9,u0,y1⟩|⟨l,x,u9,u0,y1⟩;rcases h.cash67 with m|⟨m,v4⟩;exact g0 Kx 0 l m;exact q0 Kj 4 ζ n u8 t h.bi h.cz av ie lm j v2 g0x0 wax0 wax1 wax2 x v4;obtain m|m:=h.byR74 20;exact q1 Y10 1 u2 u1 v3 u7 hg lm m;obtain d|d:=step53 r 42;exact FQ.f5 Yz 0 u7 hg j x m d;rcases h.vCases with o|⟨o,y2,y6,y8,y9,y3⟩;obtain u4|u4:=step53 p 185;obtain s|s:=h.byR74 21;obtain u3|u3:=step53 k 53;obtain v0|v0:=step53 p 158;exact FQ.f9 K20 0 u2 u1 v3 j g0x0 wax0 x u0 s v0;exact q0 Kj 5 ζ n h.bi h.cz ut j g0x0 wax0 wax1 wax2 l u9 d o s u3 v0;exact q0 Kj 6 ζ n u2 u7 h.bi h.cz ut g0x0 wax0 wax1 wax2 l u0 o u4 s u3;exact q0 Kj 7 ζ n u8 t h.bi h.cz ut j g0x0 wax0 wax1 wax2 l x u0 o s;obtain s|s:=h.byR74 21;obtain u3|u3:=step53 p 194;obtain v0|v0:=step53 k 53;exact q0 Kj 8 ζ n h.bi h.cz ut j g0x0 wax0 wax1 wax2 l u9 d o u4 s v0;exact q0 Kj 9 ζ n u2 u7 h.bi h.cz ut g0x0 wax0 wax1 wax2 l u0 o s u3 v0;exact q0 Kj 10 ζ n t u7 h.bi h.cz ut g0x0 wax0 wax1 wax2 l u9 d o s u3;exact q0 Kj 11 ζ n u8 t h.bi h.cz ut j g0x0 wax0 wax1 wax2 l x o u4 s;exact q0 Kj 12 ζ n u2 t h.bi h.cz v1 j v2 g0x0 wax0 wax1 wax2 u0 o y2 y3;rcases h.vCases with m|⟨m,v4,v6,v7,v8,v5⟩;obtain d|d:=step53 b 0;obtain o|o:=step53 i 0;obtain u4|u4:=step53 k 53;exact FQ.f8 K1i 4 lm j g0x0 wax0 x m o u4;obtain s|s:=step53 p 194;obtain u3|u3:=step53 a 0;exact FQ.f9 K20 1 u2 j g0x0 wax0 u0 m o u4 s u3;exact q0 Kj 13 ζ n u2 t h.cz ut j g0x0 wax0 wax1 wax2 l u0 m d u4 u3;exact q0 Kj 14 ζ n u2 t u7 h.cz ut hg j wax0 wax1 wax2 l m d u4 s;exact p0 Y4 1 u2 x m o;exact FQ.f4 Y1i 0 u2 h.bi x m d;exact q1 Y10 2 u2 t v2 u9 m v4;exact q0 Kj 15 ζ n u8 u1 h.bi h.cz ut ie lm j g0x0 wax0 wax1 wax2 l x u0;exact q0 Kj 15 ζ n u8 u1 h.bi h.cz ut ie lm j g0x0 wax0 wax1 wax2 l x u0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact q0 K1j 0 ζ n u6 u1 v3 h.bi h.cz h.pay.floor ut av ie lm j v2 g0x0 wax0 y7
    ·exact q0 K1j 1 ζ n u6 u1 v3 h.bi h.cz h.pay.floor ut av ie lm j v2 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 K1j 2 ζ u6 u8 t h.b0 h.so h.cz u5 v1 av lm la j v2 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 K1j 3 ζ u6 u8 t h.b0 h.so h.cz u5 v1 av lm la j v2 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 K1j 4 ζ u6 u8 t h.b0 h.so h.cz u5 v1 av lm la j v2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofF6463x73tr10

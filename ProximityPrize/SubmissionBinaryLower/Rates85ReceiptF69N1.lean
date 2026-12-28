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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18 → f0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → g0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → p0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → r0
private def qB2:Int:=194616773040
private def qB5:Int:=13090599780
private def qB6:Int:=20347037328
private def qC3:Int:=1342534164
private def qC4:Int:=64872257680
private def qC5:Int:=5817648032
private def qC9:Int:=4363533260
private def qD0:Int:=6782345776
private def qD3:Int:=131735003172
private def qD4:Int:=108091296972
private def qD6:Int:=17452944096
private def qD7:Int:=447511388
private def qE8:Int:=32933754793
private def qF4:Int:=3970861371
private def qG0:Int:=15883445484
private def qG1:Int:=48654193260
private def qG4:Int:=3272649945
private def qG5:Int:=5086759332
private def qG6:Int:=5910926550
private def qH0:Int:=43911667724
private def qH1:Int:=36030432324
private def qH2:Int:=335633541
private def qH3:Int:=21817666300
private def qH4:Int:=33911728880
private def qI7:Int:=21549790437
private def qI8:Int:=26472409140
private def qI9:Int:=29088240160
private def qJ1:Int:=2237556940
private def qK0:Int:=4363236024
private def qK1:Int:=2685048633
private def qK8:Int:=-263470038344
private def qK9:Int:=1057642376544
private def qL9:Int:=34878517168
private def qM0:Int:=87823399448
private def qM1:Int:=39406177000
private def qM9:Int:=891029828832
private def qN0:Int:=413572705436
private def qN1:Int:=360953566876
private def qN2:Int:=104635551504
private def qN5:Int:=7941722742
private def qP4:Int:=65867462586
private def qP5:Int:=48386780779
private def qQ0:Int:=351293017792
private def qQ1:Int:=500008087296
private def qQ2:Int:=173051516016
private def qQ3:Int:=-17452944096
private def qR5:Int:=1323620457
private def qT2:Int:=17928232805
private def qT3:Int:=54045648486
private def qT4:Int:=17648272760
private def qT5:Int:=75654826192
private def qT6:Int:=80037870808
private def qU0:Int:=441206819
private def qV7:Int:=1454412008
private def qV8:Int:=1970308850
private def qV9:Int:=5294481828
private def qW0:Int:=6764927037
private def qW1:Int:=2595122880
private def qX8:Int:=135473623488
private def qX9:Int:=129744515360
private def qY0:Int:=270807636768
private def qY1:Int:=401591403296
private def qY2:Int:=825149949536
private def qY3:Int:=406420870464
private def qY4:Int:=156149406207
private def qY5:Int:=219558208620
private def qY6:Int:=162180644200
private def qY7:Int:=153501174692
private def qY8:Int:=124353171104
open ProximityPrize.SubmissionBinaryLower.LPR

section ProofsLocalPay71PriceProofF12863x223
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Ca:List FQ.C:=[⟨[X1,X3jy,X3jz],[1,1,1]⟩,⟨[X3d,X2m,Xof],[1,2,1]⟩,⟨[Xw,X126,X127],[2,1,1]⟩,⟨[Xw,Xho,Xq9],[1,1,1]⟩]
private theorem Kt:FQ.allOk 2 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[⟨[Xw,X7,X22,X1f,Xg,Xd6,Xzp,Xhl,X145,X146],[10,14,6,6,2,2,12,-6,1,10]⟩]
private theorem K1a:FQ.allOk 9 Cb=true:=by decide +kernel
@[reducible] private noncomputable def Cc:List FQ.C:=[⟨[Xni,X0,X1,X5,Xg,X7,X3,Xa,X8,Xk,Xm,Xf,X2e,X4,Xj,X18],[1,qV7,13781930580,13911654724,16000,16218064420,100,qR5,qV8,21955801862,21955817862,8000,895016211,1090883315,1695586444,111877847]⟩,⟨[Xni,X0,X11,X1m,Xc,X7,Xe,X3,Xa,X2,Xl,X2i,X2s,Xb,Xi,X1d7],[12,qD6,qB5,qB6,165383038960,194616805040,32000,1200,qG0,qD3,98086871384,263470038344,qC3,qD4,261912964616,53784698415]⟩,⟨[Xni,X0,X11,X1m,X1,X7,Xe,X3,Xa,X2,X2i,X2s,Xb,Xis,Xi,X110],[12,qD6,qB5,qB6,165383038960,194616805040,32000,1200,qG0,qD3,128000,qC3,qD4,263469910344,359999836000,12082779171]⟩,⟨[Xni,X0,X11,X1m,X1,X7,X3,Xa,X8,Xg2,X2s,X2o,X1j,Xel,Xo,X3z],[4,qC5,qC9,qD0,55127754320,qC4,400,qV9,7881235400,qT2,qD7,131735019172,119999988000,43911683724,87823335448,87823303448]⟩,⟨[Xni,X0,X11,X1m,Xc,X7,X3,Xa,X2,Xl,X2i,X2s,Xb,X65,Xi,X1d7],[4,qC5,qC9,qD0,55127690320,qC4,400,qV9,qH0,32695613128,87823367448,qD7,qH1,32000,87304374872,qT2]⟩,⟨[Xni,X0,X11,X1m,X1,X7,X3,Xa,X2,X2i,X2s,Xb,X65,Xis,Xi,X110],[4,qC5,qC9,qD0,55127690320,qC4,400,qV9,qH0,64000,qD7,qH1,32000,87823303448,119999988000,4027593057]⟩,⟨[Xni,X0,X11,X1m,X1,X7,X3,Xa,X8,X4i,X2s,Xhc,X1j,Xo,X3z,X1st],[1,qV7,1090883315,1695586444,13781930580,16218064420,100,qR5,qV8,8000,111877847,4027601057,25972379943,21955833862,4027593057,qT2]⟩,⟨[Xni,X0,X11,X1m,Xc,X1,X7,Xe,X3,Xa,X2i,X2s,Xi,Xo,Xis,X52],[3,qK0,qG4,qG5,12082779171,29262980569,48654201260,8000,300,qF4,12082811171,qH2,89999959000,qT3,53784698415,qG6]⟩,⟨[Xni,X0,X11,X1m,Xc,X1,X7,X3,Xa,X17,X1w,X2s,Xi,Xis,X2o,X111],[1,qV7,1090883315,1695586444,4027593057,9754329523,16218064420,100,qR5,13987607105,4027609057,111877847,29999997000,qT2,4027601057,qV8]⟩]
private theorem Kn:FQ.allOk 15 Cc=true:=by decide +kernel
@[reducible] private noncomputable def Cd:List FQ.C:=[⟨[Xni,X0,X11,X1m,X9,X5,Xd,Xg,X7,X3,X27,X10,Xm,Xf,X6e,Xx,X26],[4,qC5,qC9,qD0,97757600148,349441523898,111455421934,20823918904,qC4,400,3324172978,13175717228,14296547632,158108638736,21428815753,qD7,qV8]⟩,⟨[Xni,X0,X11,X1m,X9,X5,Xd,X7,X3,X10,Xm,Xf,X5a,X6e,Xx,X2q,X26],[12,qD6,qB5,qB6,282612751640,1058871144126,414146417274,qB2,1200,4910362164,94814827176,405092337168,74506865256,77583139171,qC3,3324172978,qG6]⟩,⟨[Xni,X0,X11,X1m,X5,Xd,Xg,X7,X3,Xs,X2,Xl,X6e,Xx,X2q,Xb,X5o],[4,qC5,qC9,qD0,68418453768,109419274700,qL9,qC4,400,79417259420,qH0,78999167068,39198071197,qD7,1764827276,qH1,105889668560]⟩,⟨[Xni,X0,X11,X1m,X5,Xd,X7,X3,X2,Xl,Xm,X16,X6e,Xx,Xb,X72,X2c],[4,qC5,qC9,qD0,5813442404,69292632638,qC4,400,9033150556,39708581710,qL9,158834486840,qI7,qD7,1151915156,2647240914,qI8]⟩,⟨[Xni,X0,X11,X1m,X9,X5,X7,X3,Xs,X2,Xl,Xf,X6e,Xx,Xb,X4d,Xs2],[4,qC5,qC9,qD0,320780551468,280197790888,qC4,400,qI8,qH0,qX8,158834486840,qI7,qD7,qH1,2647240914,18066301112]⟩,⟨[Xni,X0,X11,X1m,X9,X5,X7,X3,X27,X2,Xl,X16,X6e,Xx,Xb,X4d,X1jw],[4,qC5,qC9,qD0,100595138320,33121908248,qC4,400,4412068190,qH0,161946032628,79417259420,8313585867,qD7,qH1,qU0,61350926308]⟩,⟨[Xni,X0,X11,X1m,X5,Xd,Xg,X7,X3,Xs,X2,Xm,X6e,Xx,Xb,X89,X4o],[4,qC5,qC9,qD0,5813362404,109001198348,52944866280,qC4,400,52944834280,35505591696,8406076028,qI7,qD7,27624356296,1323621257,1323619657]⟩,⟨[Xni,X0,X11,X1m,X9,X5,Xd,X7,X3,X2,X5a,X16,X6e,Xx,Xb,X2z,X45],[4,qC5,qC9,qD0,44538742252,25133828572,145133816572,qC4,400,qH0,9660193084,69757066336,qI7,qD7,qH1,qL9,2647240914]⟩,⟨[Xni,X0,X11,X1m,X9,X5,Xd,X7,X3,Xs,X2,Xm,X16,X6e,Xx,Xb,X5x],[4,qC5,qC9,qD0,35296577520,85230669824,qX8,qC4,400,qT4,9033150556,qL9,52944850280,qI7,qD7,1151915156,qU0]⟩,⟨[Xni,X0,X11,X1m,X9,X5,Xd,X7,X3,Xs,X2,Xm,X16,X6e,Xx,Xb,X6x],[8,11635296064,8727066520,13564691552,70593155040,170461339648,270947246976,qX9,800,qT4,18066301112,69757034336,141186246080,43099580874,895022776,2303830312,qU0]⟩,⟨[Xni,X0,X11,X1m,X9,Xg,X7,X3,Xs,X2,Xl,Xm,X6e,Xx,Xb,X2v,X54],[8,11635296064,8727066520,13564691552,139389873157,85230701824,qX9,800,132362061700,50352152656,191530003556,37471182792,43099580874,895022776,34589681856,3970862171,1323619657]⟩,⟨[Xni,X0,X11,X1m,X5,Xd,Xg,X7,X3,Xs,X2,Xf,X6e,Xx,Xb,X2v,X57],[260,378147122080,283629661900,440852475440,3434739417920,7915010041680,3157879100960,4216696749200,26000,2611482079140,2854258402060,1659864298120,1400736378405,29088240220,2341978101060,44538774252,127531885158]⟩,⟨[Xni,X0,X11,X1m,X9,X5,Xd,Xg,X7,X3,X2,Xf,X6e,Xx,Xb,X2v,X4m],[4,qC5,qC9,qD0,37920671967,94890926908,109001214348,61350926308,qC4,400,qH0,52944850280,qI7,qD7,qH1,qR5,qR5]⟩,⟨[Xni,X0,X11,X1m,X9,X5,Xd,Xg,X7,X3,Xs,X2,Xf,X6e,Xx,Xb,X4u],[4,qC5,qC9,qD0,53362910632,121363336048,qX8,qL9,qC4,400,qT4,qH0,52944850280,qI7,qD7,qH1,qU0]⟩,⟨[Xni,X0,X11,X1m,X9,X5,Xd,Xg,X7,X3,Xs,X2,Xf,X6e,Xx,Xb,X59],[8,11635296064,8727066520,13564691552,142022366784,313319763136,270947246976,69757034336,qX9,800,qT4,87823335448,141186246080,43099580874,895022776,72060864648,qU0]⟩,⟨[Xni,X0,X11,X1m,X5,Xd,X7,X3,X2,Xl,Xf,X5a,X6e,Xx,Xb,X2z,X73],[4,qC5,qC9,qD0,164647961244,140303784030,qC4,400,qH0,4830032542,69757066336,9660193084,qI7,qD7,qH1,qL9,2647240914]⟩]
private theorem K3:FQ.allOk 16 Cd=true:=by decide +kernel
@[reducible] private noncomputable def Ce:List FQ.C:=[⟨[Xni,X0,X11,X1m,X9,X5,X7,X3,Xs,X2,Xl,Xf,X6e,Xx,Xb,X2t,X54],[20,qI9,qH3,qH4,903833589250,362176640500,324361288400,2000,448522315160,219558338620,632202364660,252183400840,107748952185,qJ1,180152161620,4516575278,8719629292]⟩,⟨[Xni,X0,X11,X1m,X5,Xd,Xg,X7,X3,Xs,X2,Xf,X6e,Xx,Xb,Xp2,X57],[40,58176480320,43635332600,67823457760,100164004180,1132042363620,571479042940,648722576800,4000,487417962660,439116677240,84060760280,215497904370,4475113880,360304323240,11134693563,15337715577]⟩,⟨[Xni,X0,X11,X1m,X9,X5,Xd,Xg,X7,X3,X2,Xf,X6e,Xx,Xb,X2t,X4m],[44,63994128352,47998865860,74605803536,926721267582,1679138015348,1410792630948,383663688848,713594834480,4400,483028344964,794172626200,237047694807,4922625268,396334755564,qN5,21177927312]⟩,⟨[Xni,X0,X11,X1m,X9,X5,Xd,Xg,X7,X3,Xs,X2,X16,X6e,Xx,Xb,X4u],[4,qC5,qC9,qD0,418060352,15473635488,qX8,qL9,qC4,400,qT4,qH0,52944850280,qI7,qD7,qH1,qU0]⟩,⟨[Xni,X0,X11,X1m,X9,X5,X7,X3,Xs,X2,Xl,Xf,X6e,Xx,Xb,X2y,X54],[20,qI9,qH3,qH4,1039330847590,588005404400,324361288400,2000,403356562380,219558338620,677368117440,342514906400,107748952185,qJ1,180152161620,4516575278,8719629292]⟩,⟨[Xni,X0,X11,X1m,X9,X5,Xd,Xg,X7,X3,X2,Xf,X6e,Xx,Xb,X2y,X4m],[20,qI9,qH3,qH4,441091246665,871540771640,677368117440,174392585840,324361288400,2000,219558338620,397086297100,107748952185,qJ1,180152161620,qF4,9265343199]⟩,⟨[Xni,X0,X11,X1m,X1,X7,X3,X1w,Xg2,X2s,Xi,X26,X41,X6i,Xis,Xsj,X4b],[1,qV7,1090883315,1695586444,17752783951,16218064420,100,59562936565,647627307,111877847,29999997000,qR5,50843307273,6618102285,15337723577,3324172978,19854298855]⟩,⟨[Xni,X0,X11,X1m,Xc,X7,X3,Xa,X1w,Xl,Xg2,X2s,Xi,X26,X41,X6i,X92],[4,qC5,qC9,qD0,61038616870,qC4,400,3324172978,166635721448,16933142328,qT2,qD7,103066845672,qV8,98515474500,9851544250,48417158448]⟩,⟨[Xni,X0,X11,X1m,Xc,X1,X7,X3,Xa,X17,X2i,X2s,Xi,X26,X6i,Xis,X65],[2,2908824016,2181766630,3391172888,3129413989,27389894446,32436128840,200,1662086489,34060123474,47461395114,223755694,59999994000,985154425,4925772125,35856465610,59109281500]⟩,⟨[Xh1,X0,X1,Xg,X6k,X7,X4,Xa,X1e,X2,Xv,X2p,Xjs,Xog,X1an,Xi,Xb],[3,qK0,41345791740,43000,4000,qG1,300,qF4,qP4,32933750793,2685064633,38419865988,qG4,qG5,qH2,89999991000,27022824243]⟩,⟨[Xh1,X0,Xg,X6k,X7,X4,Xa,X1e,X1r,Xv,X2p,Xjs,Xog,X1an,Xi,X2d,Xo],[3,qK0,43000,4000,qG1,300,qF4,24521670846,41345791740,2685064633,38419865988,qG4,qG5,qH2,89999991000,qG6,24521709846]⟩,⟨[Xh1,X0,X1,X7,X4,Xa,X8,Xh,Xv,X1d,X2p,Xjs,Xog,X1an,X1j,Xo,X9y],[3,qK0,41345838740,qG1,300,qF4,qG6,47000,qK1,8000,38419865988,qG4,qG5,qH2,89999912000,65867501586,65867509586]⟩]
private theorem Kj:FQ.allOk 16 Ce=true:=by decide +kernel
@[reducible] private noncomputable def Cf:List FQ.C:=[⟨[Xh1,X21,X2j,Xc,X5,Xd,X7,X4,Xa,X1g,X17,X2,Xq,X1w,X63,X2w,X147,X2g],[4,qC9,qD0,83795682391,73799667408,189772054351,qC4,400,1266880771,4027601057,11646816793,7881235400,4027601057,48331244684,qC5,98017022488,qD7,71712931220]⟩,⟨[Xh1,X21,X2j,Xc,X1,X12,X7,Xe,X4,Xa,X8,Xk,Xq,X63,X2w,Xg2,X147,X6j],[20,qH3,qH4,439116417240,12168573256,14763696136,412184687848,qM0,2000,qI8,qM1,307002349384,248706342208,qI9,299895876928,23773654439,qJ1,263470038344]⟩,⟨[Xh1,X21,X2j,Xc,X1,X7,X4,Xa,X1g,X2,Xr,Xq,X63,Xh,X46,Xn1,X4r,X1fi],[8,8727066520,13564691552,191170903663,180178285225,qX9,800,9693947445,895016211,15762470800,141436680663,895016211,11635296064,97668279126,90817679904,81248926148,10740258532,895022776]⟩,⟨[Xh1,X0,Xc,X1,Xd,X7,X4,Xa,X2,Xr,X2w,Xv,X1d,Xj,Xkv,X18a,X1fj,X3m],[3,qK0,qP4,11432592668,35954310514,qG1,300,qF4,qG6,qT3,93315153184,qK1,8000,qG4,qG5,qE8,qH2,qE8]⟩,⟨[Xh1,X0,Xc,X1,Xd,X7,X4,Xa,X2,Xr,X2w,Xv,X1d,X18b,Xgq,X18,Xa9,X3m],[3,qK0,qP4,11432592668,35954310514,qG1,300,qF4,qG6,qT3,93315153184,qK1,8000,qE8,qG4,qG5,qH2,qE8]⟩,⟨[Xh1,X0,Xc,X1,Xd,X7,X4,Xa,X2,Xr,X2w,Xv,X1d,X1jx,Xgq,Xus,Xs3,X3m],[3,qK0,qP4,11432592668,35954310514,qG1,300,qF4,qG6,qT3,93315153184,qK1,8000,qE8,qG4,qG5,qH2,qE8]⟩,⟨[Xh1,X0,Xc,Xd,X7,X4,Xa,X1w,X30,Xv,X2p,Xjs,Xog,X1an,Xi,X28,X41,X7m],[2,2908824016,38985869599,8466571164,32436128840,200,1662086489,59109281500,24208579224,21493136922,25613243992,2181766630,3391172888,223755694,51533422836,985154425,73466316474,4925772125]⟩,⟨[Xh1,Xc,X1,Xd,X7,X4,Xa,X2,Xr,X63,Xv,X1d,X148,Xoh,Xe9,Xtz,X3m,X149],[3,qP4,11432592668,35954310514,qG1,300,qF4,qG6,qT3,qK0,qK1,8000,qG4,qG5,6093677964,qH2,qE8,22896177811]⟩,⟨[Xh1,X1,Xg,X6k,X7,X4,Xa,X1e,X2,Xv,Xoh,Xe9,Xtz,X4j,X76,X1s,Xi,Xb],[3,41345791740,43000,4000,qG1,300,qF4,qP4,32933750793,2685064633,qG5,6093677964,qH2,qG4,qW0,-4363236024,89999991000,27022824243]⟩,⟨[Xh1,Xg,X6k,X7,X4,Xa,X1e,X1r,Xv,Xoh,Xe9,Xtz,X4j,X76,X1s,Xi,X2d,Xo],[3,43000,4000,qG1,300,qF4,24521670846,41345791740,2685064633,qG5,6093677964,qH2,qG4,qW0,-4363236024,89999991000,qG6,24521709846]⟩,⟨[Xh1,X1,X7,X4,Xa,X8,Xh,Xv,X1d,Xoh,Xe9,Xtz,X4j,X76,X1s,X1j,Xo,X9y],[3,41345838740,qG1,300,qF4,qG6,47000,qK1,8000,qG5,6093677964,qH2,qG4,qW0,-4363236024,89999912000,65867501586,65867509586]⟩,⟨[Xh1,Xc,X1,X7,X4,Xa,X2,Xr,X1r,Xv,X1d,X3o,Xoh,Xtz,X4j,X76,X9i,X2n],[3,33940559700,9418888854,qG1,300,qF4,qG6,22118745600,31926902886,qK1,8000,33940606700,qG5,qH2,qG4,qW0,-4639265956,qV7]⟩,⟨[Xh1,Xc,X1,X7,X4,Xa,X2,Xr,X1r,Xv,X1d,X3o,Xoh,Xtz,X4j,X76,Xj0,Xkg],[3,33940559700,9418888854,qG1,300,qF4,qG6,22118745600,31926902886,qK1,8000,33940606700,qG5,qH2,qG4,qW0,1730441940,qK0]⟩,⟨[Xh1,X0,X2j,Xc,Xd,X12,X7,X4,Xa,X8,Xk,Xq,X2w,X39,Xn,X90,Xj,Xia],[20,qI9,qH4,qQ0,qT5,qW1,qQ1,2000,qI8,qM1,qT6,qQ2,qY0,qM0,qK8,qP5,qH3,qJ1]⟩,⟨[Xh1,X0,X21,X2j,Xc,Xd,X12,X7,X4,Xa,X8,Xk,Xq,X2w,X39,Xn,Xsk,X1yg],[20,qI9,qH3,qH4,qQ0,qT5,qW1,qQ1,2000,qI8,qM1,qT6,qQ2,qY0,qM0,qK8,qP5,qJ1]⟩,⟨[Xh1,X0,Xc,Xd,X12,X7,X4,Xa,X8,Xk,Xq,X2w,X39,Xn,X14a,Xj,Xkv,Xa9],[20,qI9,qQ0,qT5,qW1,qQ1,2000,qI8,qM1,qT6,qQ2,qY0,qM0,qK8,qP5,qH3,qH4,qJ1]⟩]
private theorem Kd:FQ.allOk 17 Cf=true:=by decide +kernel
@[reducible] private noncomputable def Cg:List FQ.C:=[⟨[Xh1,X0,X21,X1,X12,X7,X4,Xa,X8,X39,Xn,X2p,Xib,X18,Xfp,X2mm,Xi,Xo],[4,qC5,qC9,55127638320,26000,64872315680,400,qV9,7881235400,29000,-55000,51226377984,895030711,qD0,qD7,87823254448,119999872000,87823335448]⟩,⟨[Xh1,X0,X21,Xc,X1,X7,Xe,X4,Xa,X17,X2w,Xn,Xib,X18,Xfp,Xi,X2d,X7m],[20,qI9,qH3,439116417240,12168573256,412184687848,qM0,2000,qI8,439116677240,qY0,qK8,qP5,qH4,qJ1,248706342208,qM1,263470038344]⟩,⟨[Xh1,X0,X21,X1,X7,X4,X8,X1g,Xh,Xn,X2p,Xib,X18,Xfp,X1j,X75,Xo,Xyl],[4,qC5,qC9,2183052040,qC4,400,7881235400,qV9,111184234388,63533813936,178294115856,-9693947445,qD0,qD7,8815753612,58239332108,87823335448,193713036008]⟩,⟨[Xh1,X0,X2j,Xd,X7,X4,X1g,Xq,Xh,X15,Xn,X2p,X81,Xj,Xg6,X28,X1jy,Xi],[12,qD6,qB6,28240275536,qB2,1200,2746237572,63302726040,76981716952,272019290164,821187421584,707977146464,-134179505631,qB5,qC3,13137207912,28905125448,191475245472]⟩,⟨[Xh1,X0,X2j,Xc,X5,Xd,X7,X4,X1g,Xq,X15,Xn,Xu,X2p,X81,Xj,Xg6,X1jz],[12,qD6,qB6,194520579896,636168852984,573782408016,qB2,1200,qG0,72060864648,53065824964,103020055728,87581386080,147456275552,-29081842335,qB5,qC3,23643706200]⟩,⟨[Xh1,X0,X2j,X5,Xd,X7,X4,X2,Xn,X2p,X81,Xj,Xg6,Xb,X6c,X5p,X3u,X18c],[60,87264720480,101735186640,13708226454528,13751759505568,973083865200,6000,658675015860,6586751598600,13941900516960,-2621275300275,65452998900,6712670820,540456484860,2195584286200,1756466768960,263470054344,447522881268]⟩,⟨[Xh1,X0,X2j,Xc,X12,X7,X4,X2,X2w,X15,Xn,X81,Xj,Xg6,Xb,X5p,X167,Xi],[12,qD6,qB6,118613659256,165383166960,qB2,1200,qD3,21967142944,10263535936,-67296231576,qK1,qB5,qC3,qD4,67296327576,qG0,292703636424]⟩,⟨[Xh1,X0,X2j,Xc,Xd,X7,X4,X8,Xn,Xu,X2p,X81,Xj,Xg6,X3u,X1j,X75,Xo],[12,qD6,qB6,263469850344,361882128212,qB2,1200,23643706200,123955969672,193713036008,qY1,-76732178787,qB5,qC3,qN5,-776734308244,44538742252,263470006344]⟩,⟨[Xh1,X0,X2j,Xc,X7,X4,X2,X15,Xn,X2u,X2p,X81,Xj,Xg6,Xb,X34,X6b,Xi],[12,qD6,qB6,987396868628,qB2,1200,qD3,94975390420,205508943840,54198903336,qY1,-76732178787,qB5,qC3,qD4,203210435232,qN5,722044854072]⟩,⟨[Xh1,X0,X2j,X5,Xd,X7,X4,X2,Xh,X15,Xn,X2p,X81,Xj,Xg6,Xb,X55,X56],[12,qD6,qB6,qM9,qN0,qB2,1200,qD3,837457087396,qN1,qK9,qY2,-156149406207,qB5,qC3,qD4,qN2,qG0]⟩,⟨[Xh1,X0,X2j,Xc,X5,X7,X4,X2,Xh,X15,Xn,X2p,X81,Xj,Xg6,Xb,X55,X56],[12,qD6,qB6,qN0,qM9,qB2,1200,qD3,1251029792832,qN1,qK9,qY2,-156149406207,qB5,qC3,qD4,qN2,qG0]⟩,⟨[Xh1,X0,X21,X2j,Xc,X5,Xd,X12,X7,X4,X1g,Xq,X15,Xn,X2p,Xg7,X168,Xb4],[108,157076496864,117815398020,183123335952,1151656861304,3175558753436,5664554587404,244372764760,1751550957360,10800,131129156256,751003842032,1029333370036,2282861925072,1831505545568,356311405815,12082807476,11821853100]⟩,⟨[Xh1,X0,X21,X2j,Xc,X5,Xd,X7,X4,X2,Xn,Xu,X2p,Xg7,X168,Xb,X5p,X3u],[12,qD6,qB5,qB6,174392365840,687656823740,qY3,qB2,1200,qD3,123955969672,149174293756,qY1,76732178787,qC3,qD4,44538742252,qN5]⟩,⟨[Xh1,X0,X21,X2j,Xc,X7,X4,X2,Xh,X15,Xn,Xu,X2u,X2p,Xg7,X168,Xb,X6b],[12,qD6,qB5,qB6,784186433396,qB2,1200,qD3,qY3,38768616232,36888621276,28103387094,82302290430,qY1,76732178787,qC3,qD4,qN5]⟩,⟨[Xh1,X0,X21,X2j,X5,Xd,X7,X4,X2,Xh,X15,Xn,X2p,Xg7,X168,Xb,X55,X56],[12,qD6,qB5,qB6,qM9,qN0,qB2,1200,qD3,837457087396,qN1,qK9,qY2,qY4,qC3,qD4,qN2,qG0]⟩,⟨[Xh1,X0,X21,X2j,Xc,X5,X7,X4,X2,Xh,X15,Xn,X2p,Xg7,X168,Xb,X55,X56],[12,qD6,qB5,qB6,qN0,qM9,qB2,1200,qD3,1251029792832,qN1,qK9,qY2,qY4,qC3,qD4,qN2,qG0]⟩]
private theorem Ke:FQ.allOk 17 Cg=true:=by decide +kernel
@[reducible] private noncomputable def Ch:List FQ.C:=[⟨[Xh1,X0,X21,X2j,Xc,X5,Xd,X7,X4,X1g,X2,Xq,X15,Xn,Xu,X2p,X1fi,Xlm],[12,qD6,qB5,qB6,194520579896,636168852984,573782408016,qB2,1200,qG0,23643706200,72060864648,53065824964,103020055728,87581386080,147456275552,qC3,29081842335]⟩,⟨[Xh1,X21,X2j,Xc,Xd,X12,X7,X4,Xa,X8,Xk,Xq,X39,Xn,X95,X1s,X4z,X1nr],[20,qH3,qH4,qQ0,qT5,qW1,qQ1,2000,qI8,qM1,qT6,qQ2,qM0,qK8,-299895876928,-29088240160,qJ1,qP5]⟩,⟨[Xh1,X2j,Xc,Xd,X12,X7,X4,Xa,X8,Xk,Xq,X39,Xn,X95,X1s,X4z,X1ns,Xj],[20,qH4,qQ0,qT5,qW1,qQ1,2000,qI8,qM1,qT6,qQ2,qM0,qK8,-299895876928,-29088240160,qJ1,qP5,qH3]⟩,⟨[Xh1,X21,X2j,Xc,X5,Xd,X7,X4,X1g,Xq,X15,Xn,Xu,X95,X1s,X4z,Xhf,X28],[12,qB5,qB6,72361431196,263780480334,362959361066,qB2,1200,9972518934,68120246948,151581267464,426150707128,48175209080,382202864256,qQ3,qC3,76369254735,qG6]⟩,⟨[Xh1,X21,X2j,Xc,X5,Xd,X7,X4,X2,Xn,Xu,X95,X1s,X4z,Xhf,Xb,X5p,X3u],[12,qB5,qB6,174392365840,687656823740,qY3,qB2,1200,qD3,123955969672,149174293756,384138459200,qQ3,qC3,76732178787,qD4,44538742252,qN5]⟩,⟨[Xh1,X21,X2j,Xc,X7,X4,X2,Xh,X15,Xn,Xu,X2u,X95,X1s,X4z,Xhf,Xb,X6b],[12,qB5,qB6,784186433396,qB2,1200,qD3,qY3,38768616232,36888621276,28103387094,82302290430,384138459200,qQ3,qC3,76732178787,qD4,qN5]⟩,⟨[Xh1,X21,X2j,X5,Xd,X7,X4,X2,Xh,X15,Xn,X95,X1s,X4z,Xhf,Xb,X55,X56],[12,qB5,qB6,qM9,qN0,qB2,1200,qD3,837457087396,qN1,qK9,807697005440,qQ3,qC3,qY4,qD4,qN2,qG0]⟩,⟨[Xh1,X21,X2j,Xc,X5,X7,X4,X2,Xh,X15,Xn,X95,X1s,X4z,Xhf,Xb,X55,X56],[12,qB5,qB6,qN0,qM9,qB2,1200,qD3,1251029792832,qN1,qK9,807697005440,qQ3,qC3,qY4,qD4,qN2,qG0]⟩,⟨[Xh1,X21,X2j,Xc,Xd,X12,X7,X4,Xa,X8,Xk,Xq,X39,Xn,X9i,X2n,X4z,X1su],[60,65452998900,101735186640,1053879053376,226964478576,7785368640,1500024261888,6000,79417227420,118218531000,240113612424,519154548048,263470198344,-790410115032,-870599390624,qI9,6712670820,145160342337]⟩,⟨[Xh1,Xc,X7,X4,Xa,X8,Xk,Xq,X15,X39,Xn,Xu,X9i,X2n,X4z,X1sv,Xj,Xkv],[84,1610571312720,1826119518624,8400,111184118388,165505943400,237350139720,693880061376,1816586016,231901053672,-920331357000,224628867984,-853619882848,40723536224,9397739148,134745867267,91634198460,142429261296]⟩,⟨[Xh1,X21,X2j,Xc,X5,Xd,X7,X4,X1g,X2,Xq,X15,Xn,Xu,X9i,X2n,X4z,X1sw],[12,qB5,qB6,194520579896,636168852984,573782408016,qB2,1200,qG0,23643706200,72060864648,53065824964,103020055728,87581386080,135820979488,qC5,qC3,29081842335]⟩,⟨[Xh1,X21,X2j,Xc,X1,X7,X4,Xa,X8,X1g,Xk,Xq,X15,Xn,Xu,Xj0,Xkg,X4z],[168,183268396920,284858522592,3451582603768,159680305650,2724634822560,16800,203572896345,331011886800,18795340431,410259112248,1366279733688,218199960617,-692884511406,918429940578,107056369952,244341217344,18795478296]⟩]
private theorem Kk:FQ.allOk 17 Ch=true:=by decide +kernel
@[reducible] private noncomputable def Ci:List FQ.C:=[⟨[Xh1,X0,Xc,X1,X12,X7,X4,Xa,X8,Xk,Xq,X2w,Xv,X1d,Xj,Xkv,X18d,X1fj,X3n],[10,14544120080,qY5,6084286628,7381848068,qY6,1000,13236204570,19703088500,qY7,qY8,135403818384,8950162110,43911699724,10908833150,16955864440,qE8,1118778470,qE8]⟩,⟨[Xh1,X0,Xc,X1,X12,X7,X4,Xa,X8,Xk,Xq,X2w,Xv,X1d,X18e,Xgq,X18,Xa9,X3n],[10,14544120080,qY5,6084286628,7381848068,qY6,1000,13236204570,19703088500,qY7,qY8,135403818384,8950162110,43911699724,qE8,10908833150,16955864440,1118778470,qE8]⟩,⟨[Xh1,X0,Xc,X1,X12,X7,X4,Xa,X8,Xk,Xq,X2w,Xv,X1d,X1d8,Xgq,Xus,Xs3,X3n],[10,14544120080,qY5,6084286628,7381848068,qY6,1000,13236204570,19703088500,qY7,qY8,135403818384,8950162110,43911699724,qE8,10908833150,16955864440,1118778470,qE8]⟩,⟨[Xh1,Xc,X1,X12,X7,X4,Xa,X8,Xk,Xq,X63,Xv,X1d,Xkv,Xxn,Xt9,Xe9,X1yh,X3n],[10,qY5,6084286628,7381848068,qY6,1000,13236204570,19703088500,qY7,qY8,14544120080,8950162110,43911699724,524835147,10908833150,16431029293,149947938464,1118778470,qE8]⟩,⟨[Xh1,Xc,Xd,X7,X4,Xa,X1w,X30,Xv,Xoh,Xe9,Xtz,X4j,X76,X1s,Xi,Xbi,X41,Xra],[2,38985869599,8466571164,32436128840,200,1662086489,59109281500,24208579224,21493136922,3391172888,4062451976,223755694,2181766630,4509951358,-2908824016,51533422836,985154425,73466316474,4925772125]⟩]
private theorem Ku:FQ.allOk 18 Ci=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCge:Rules53 .f 512 ⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have s:=h.q.hX
  have t:=h.q.hv.1
  have d:=h.q.hv.2
  have u0:=h.q.he.1
  have u1:=h.q.hr
  have u2:=h.limit
  have u6:=h.pay.pos
  have u7:=h.q.hi
  have v0:=hz.hw
  have v2:=h.q.he.2
  have v3:=h.q.hp
  have v8:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact p0 Kn 0 ζ m u7 t u1 h.b0 h.cz u6 v8 un ezr erz t0 l0 x0 y0
  ·rcases h.noGPay with u3|⟨u3,u9⟩|u3;exact FQ.f8 Yi 0 u0 t d h.b0 h.so az v0 t0 u3;rcases h.cash67 with l|⟨l,o⟩;exact g0 Yf 0 u3 l;exact q0 K3 0 ζ m n s u0 t d u1 h.b0 h.cz h.pay.floor av ezr erz t0 y0 o;rcases h.ucJ with ⟨l,o⟩|⟨l,o⟩|⟨l,o,v1,u4⟩|⟨l,o,v1,u4⟩|⟨l,o,v1,u4⟩|⟨l,o,v1,u4⟩|⟨l,o,v1,u4⟩;rcases h.cash67 with j|⟨j,u5⟩;exact g0 Yf 0 l j;exact q0 K3 1 ζ m n s u0 t d h.b0 h.cz av ezr erz az t0 y0 u3 u5;exact q0 K3 2 ζ m n s t d u1 h.b0 h.cz u2 ut ez t0 y0 u3 l o;rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yf 1 l j;exact r0 Y1 0 o j;exact q0 K3 3 ζ m n s t d h.b0 h.cz ut ez ezr v0 t0 y0 l u4 j;obtain x|x:=step53 r 85;obtain y|y:=ubS v3 (by decide) 42;exact q0 K3 4 ζ m n s u0 t h.b0 h.cz u2 ut ez erz t0 y0 l j y;exact FQ.f2 Kt 0 u0 x y;exact q0 K3 5 ζ m n s u0 t h.b0 h.cz h.pay.floor ut ez v0 t0 y0 l j x;exact q0 K3 6 ζ m n s t d u1 h.b0 h.cz u2 ut ezr t0 y0 l j u5;exact q0 K3 7 ζ m n s u0 t d h.b0 h.cz ut az v0 t0 y0 l v1 j;exact q0 K3 8 ζ m n s u0 t d h.b0 h.cz u2 ut ezr v0 t0 y0 l j;exact q0 K3 9 ζ m n s u0 t d h.b0 h.cz u2 ut ezr v0 t0 y0 l j;rcases h.zero67 with j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yf 1 l j;exact r0 Y1 0 o j;exact q0 K3 10 ζ m n s u0 u1 h.b0 h.cz u2 ut ez ezr t0 y0 l u4 j;exact q0 K3 11 ζ m n s t d u1 h.b0 h.cz u2 ut erz t0 y0 l u4 u5;exact q0 K3 12 ζ m n s u0 t d u1 h.b0 h.cz ut erz t0 y0 l u4 j;exact q0 K3 13 ζ m n s u0 t d u1 h.b0 h.cz u2 ut erz t0 y0 l j;exact q0 K3 14 ζ m n s u0 t d u1 h.b0 h.cz u2 ut erz t0 y0 l j;exact q0 K3 15 ζ m n s t d h.b0 h.cz ut ez erz az t0 y0 l v1 u4;rcases h.zero67 with j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yf 1 l j;exact r0 Y1 0 o j;exact q0 Kj 0 ζ m n s u0 t h.b0 h.cz u2 ut ez erz t0 y0 l u4 j;exact q0 Kj 1 ζ m n s t d u1 h.b0 h.cz u2 ut erz t0 y0 l j u5;exact q0 Kj 2 ζ m n s u0 t d u1 h.b0 h.cz ut erz t0 y0 l u4 j;exact q0 Kj 3 ζ m n s u0 t d u1 h.b0 h.cz u2 ut v0 t0 y0 l j;exact q0 K3 14 ζ m n s u0 t d u1 h.b0 h.cz u2 ut erz t0 y0 l j;rcases h.zero67 with j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yf 1 l j;exact r0 Y1 0 o j;exact q0 Kj 4 ζ m n s u0 t h.b0 h.cz u2 ut ez erz t0 y0 l u4 j;exact q0 Kj 1 ζ m n s t d u1 h.b0 h.cz u2 ut erz t0 y0 l j u5;exact q0 Kj 5 ζ m n s u0 t d u1 h.b0 h.cz ut erz t0 y0 l u4 j;exact q0 Kj 3 ζ m n s u0 t d u1 h.b0 h.cz u2 ut v0 t0 y0 l j;exact q0 K3 14 ζ m n s u0 t d u1 h.b0 h.cz u2 ut erz t0 y0 l j
  ·have tf:4*(k-r+w)≤ -512:=by clear ζ;omega
   rcases h.fix with u3|⟨u3,u9,y3⟩
   ·rcases h.neg hz with l|⟨l,o⟩
    ·obtain j|j:=ubS v3 (by decide) 63
     ·exact FQ.f6 Yh 0 t ez kwz tf j
     ·rcases h.vCases with x|⟨x,v9,y1,v7,y2,v4⟩
      ·obtain y|y:=ubV hb0 (by decide) (-2);exact p0 Kn 1 ζ m n s v2 h.b0 h.so h.cz u6 ut ez kwz y0 u3 x y;exact p0 Kn 2 ζ m n s u7 h.b0 h.so h.cz u6 ut kwz y0 u3 j x y
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
       exact p0 Kn 3 ζ m n s u7 h.b0 h.cz u6 v8 tf y0 l x v7 v4 ve
    ·obtain j|j:=ubS v3 (by decide) 63
     ·exact FQ.f5 Yg 0 v2 t tf o j
     ·rcases h.vCases with x|⟨x,v9,y1,v7,y2,v4⟩
      ·obtain y|y:=ubV hb0 (by decide) (-2);exact p0 Kn 4 ζ m n s v2 h.b0 h.cz u6 ut ez kwz y0 u3 l x y;exact p0 Kn 5 ζ m n s u7 h.b0 h.cz u6 ut kwz y0 u3 l j x y
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
       obtain y|y:=ubS v3 (by decide) 64;exact FQ.f5 Yg 1 tf o x ve y;exact p0 Kn 6 ζ m n s u7 h.b0 h.cz u6 v8 kz y0 o x v4 ve y
   ·rcases h.cash67 with l|⟨l,o⟩;exact g0 Yf 0 u3 l;rcases h.uCases with j|⟨j,u5,v5,y4,y5⟩;obtain x|x:=ubS v3 (by decide) 63;exact FQ.f6 Yh 0 t ez kwz tf x;obtain y|y:=h.byT74 0;exact FQ.f2 Kt 1 u3 j y;exact p0 Kn 7 ζ m n s v2 u7 h.b0 h.so h.cz u6 kwz y0 u9 j x y;obtain x|x:=ubS v3 (by decide) 63;exact FQ.f6 Yh 0 t ez kwz tf x;obtain y|y:=step53 T 10;obtain u8|u8:=step53 w 0;exact q0 Kj 6 ζ m n s u7 h.b0 h.cz uk tf y0 u9 o j v5 x y u8;exact q0 Kj 7 ζ m n s v2 h.b0 h.cz u6 uk ez tf y0 u9 o j v5 u8;rcases h.neg hz with u8|⟨u8,y6⟩;obtain v6|v6:=h.byT74 2;exact FQ.f2 Kt 2 um y v6;exact p0 Kn 8 ζ m n s v2 u7 h.b0 h.cz u6 um uk y0 u9 x u8 v6;exact q0 Kj 8 ζ m n s v2 u7 h.b0 h.cz u6 um kwz y0 u9 o v5 x u8
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,j⟩|⟨m,j⟩;rcases hf with l|l;exact j0 Kd 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.floor um ut av uk cm hg j l;exact j0 Kd 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg m j l;exact j0 Kd 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.floor ut uv av cm ie gr her hw j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pos
  have n:=h.q.he.2
  have s:=h.q.hi
  have d:=h.q.hc
  have u3:=h.pay.pole.1
  have u4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact f0 Ku 0 ζ d n s h.q.ha h.b0 h.cz l u3 un av hg hk hs hL hX wax0 wax1 j;exact j0 Kd 3 ζ d n s u4 h.b0 h.cz l ut uv hg hk hs hL hX wax0 wax1 j
   ·rcases nu with j|j;exact f0 Ku 1 ζ d n s h.q.ha h.b0 h.cz l u3 un av hg hk hs wax0 wax1 wax2 wax3 j;exact j0 Kd 4 ζ d n s u4 h.b0 h.cz l ut uv hg hk hs wax0 wax1 wax2 wax3 j
   ·rcases nu with j|j;exact f0 Ku 2 ζ d n s h.q.ha h.b0 h.cz l u3 un av hg hk hs wax0 wax1 wax2 wax3 j;exact j0 Kd 5 ζ d n s u4 h.b0 h.cz l ut uv hg hk hs wax0 wax1 wax2 wax3 j
   ·rcases h.vCases with j|⟨j,v1,v2,v3,v4,u6⟩
    ·rcases h.cash67 with m|⟨m,u0⟩;exact q0 Kj 9 ζ d s h.q.hr h.q.hs h.b0 h.cz l re ut hk g0x0 wax0 wax1 wax2 j m;rcases h.uCases with x|⟨x,o,u7,v5,v6⟩;exact q0 Kj 10 ζ d h.q.hr h.q.hs h.b0 h.cz l re ue hk g0x0 wax0 wax1 wax2 j m x;exact j0 Kd 6 ζ d n u4 h.b0 h.cz l uk ur hk g0x0 wax0 wax1 wax2 j u0 x u7
    ·have vr:=hv j
     obtain m|m:=h.byR74 0;exact FQ.f2 Kt 3 n vr m;exact q0 Kj 11 ζ d s h.b0 h.cz l u3 ie hk hs g0x0 wax0 wax1 wax2 j u6 m
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j
   ·exact f0 Ku 3 ζ n s h.q.ha h.b0 h.cz l u3 un av cm hk hs hX lmu xmu g0x0 y j
   ·rcases uca nuq with m|⟨m,u0⟩
    ·exact j0 Kd 7 ζ n s u4 h.b0 h.cz l ut uv cm hk hs lmu xmu g0x0 y j m
    ·rcases h.bucket hg with x|⟨x,o⟩|⟨x,o⟩|⟨x,o⟩
     ·exact g0 Yf 2 g0x0 x
     ·rcases h.vCases with u2|⟨u2,v7,v8,v9,y0,u8⟩
      ·rcases h.cash67 with u1|⟨u1,u9⟩;exact j0 Kd 8 ζ s h.q.hr h.q.hs h.b0 h.cz l re ut hk xmu g0x0 y m u0 o u2 u1;rcases h.uCases with u5|⟨u5,y1,v0,y2,y3⟩;exact j0 Kd 9 ζ h.q.hr h.q.hs h.b0 h.cz l re ue hk xmu g0x0 y m u0 o u2 u1 u5;exact f0 Ku 4 ζ n u4 h.b0 h.cz l uk ur hk xmu g0x0 y m u0 o u2 u9 u5 v0
      ·have vr:=hv u2
       obtain u1|u1:=h.byR74 0;exact FQ.f2 Kt 3 n vr u1;exact j0 Kd 10 ζ s h.b0 h.cz l u3 ie hk hs xmu g0x0 y m u0 o u2 u8 u1
     ·exact j0 Kd 11 ζ n s h.b0 h.cz l ut uv ue hk hs rv xmu y m u0 x o
     ·exact j0 Kd 12 ζ n s h.b0 h.cz l ut uv ue hk hs rv xmu y m u0 x o
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.he.2
  have s:=h.q.hX
  have t:=h.q.hv.2
  have o:=h.q.hc
  have d:=h.q.hL
  have u2:=h.q.hv.1
  have u5:=h.q.ha
  have u7:=high.w2
  have u8:=h.pay.pole.1
  have u9:=h.pay.pos
  have v1:=h.pay.floor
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
   ·exact FQ.f8 Yi 1 u2 t u5 h.b0 h.so hg hw l wax0
   ·exact FQ.f8 Yi 2 u2 t u5 h.b0 h.so hg hw l wax0
   ·exact j0 Kd 13 ζ o s m t u5 h.b0 h.cz u9 u8 un av hg la l wax0 wax1 wax2
   ·exact j0 Kd 14 ζ o d s m t u5 h.b0 h.cz u9 u8 un av hg la l wax0 wax1
   ·exact j0 Kd 15 ζ o m t u5 h.b0 h.cz u9 u8 un av hg la l wax0 wax1 wax2 wax3
   ·obtain j|j:=h.byR74 178;exact FQ.f9 K1a 0 m u2 t u5 h.b0 h.so hg l wax0 j;rcases h.vCases with n|⟨n,u3,v0,u6,v3,v5⟩;rcases h.uCases with u0|⟨u0,v2,v6,v8,v9⟩;exact j0 Ke 0 ζ o d h.q.hi u5 h.b0 h.cz u9 u8 la l g0x0 wax0 wax1 wax2 j n u0;exact j0 Ke 1 ζ o d m h.q.hi h.b0 h.so h.cz u9 um hg l wax0 wax1 wax2 n v2 v6;obtain u0|u0:=h.byR74 179;exact FQ.f6 Yh 1 m hg l wax0 u3 u6 u0;exact j0 Ke 2 ζ o d h.q.hi h.b0 h.cz u8 v1 ie l g0x0 wax0 wax1 wax2 n u3 v5 u0
   ·rcases h.ubv high with ⟨j,x⟩|⟨j,x,u4,u1⟩|⟨j,x,u4,u1⟩|⟨j,x,u4,u1,v4⟩|⟨j,x,u4,u1,v4⟩;rcases h.cash67 with n|⟨n,u3⟩;exact g0 Yf 0 j n;obtain u0|u0:=h.byT74 174;rcases h.vCases with v7|⟨v7,y2,y3,y4,y0,y5⟩;exact j0 Ke 3 ζ o s t h.b0 h.cz v1 av ie lm l g0x0 wax0 wax1 wax2 u3 u0 v7;exact g0 Yf 0 j y0;exact j0 Ke 4 ζ o s m u2 t h.b0 h.cz v1 av lm l u7 g0x0 wax0 wax1 wax2 u0;obtain n|n:=step53 p 1653;exact j0 Ke 5 ζ o s u2 t h.b0 h.cz ut l g0x0 wax0 wax1 wax2 j x u4 u1 n;rcases h.vCases with u0|⟨u0,v2,v6,v8,v9,y1⟩;exact j0 Ke 6 ζ o s m u5 h.b0 h.cz ut hg lm l wax0 wax1 wax2 j u4 n u0;exact j0 Ke 7 ζ o s m t h.b0 h.cz u8 l u7 g0x0 wax0 wax1 wax2 u1 u0 v2 y1;rcases h.vCases with n|⟨n,u3,v0,u6,v3,v5⟩;exact j0 Ke 8 ζ o s m h.b0 h.cz ut lm l high.w5 g0x0 wax0 wax1 wax2 j x u1 n;exact FQ.f6 Yh 2 m h.q.hi u7 u4 n u3;exact j0 Ke 9 ζ o s u2 t h.b0 h.cz ut ie lm l g0x0 wax0 wax1 wax2 j x u1;exact j0 Ke 10 ζ o s m u2 h.b0 h.cz ut ie lm l g0x0 wax0 wax1 wax2 j x u1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨j,x⟩|⟨j,x,u4,u1⟩|⟨j,x,u4,u1⟩|⟨j,x,u4,u1,v4⟩|⟨j,x,u4,u1,v4⟩;exact j0 Ke 11 ζ o d s m u2 t u5 h.b0 h.cz v1 av lm l g0x0 wax0 y7 x;exact j0 Ke 12 ζ o d s m u2 t h.b0 h.cz ut l u7 g0x0 wax0 y7 j u4 u1;exact j0 Ke 13 ζ o d s m h.b0 h.cz ut ie lm l u7 high.w5 g0x0 wax0 y7 j u1;exact j0 Ke 14 ζ o d s u2 t h.b0 h.cz ut ie lm l g0x0 wax0 y7 j x u1;exact j0 Ke 15 ζ o d s m u2 h.b0 h.cz ut ie lm l g0x0 wax0 y7 j x u1
    ·exact j0 Kk 0 ζ o d s m u2 t h.b0 h.cz v1 ut av lm l u7 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with j|⟨j,x⟩|j;exact j0 Kk 1 ζ d s m t u5 h.b0 h.cz u9 u8 un av la l g0x0 g0x1 y j;exact j0 Kk 2 ζ s m t u5 h.b0 h.cz u9 u8 un av la l g0x0 g0x1 y j x;rcases h.ubv high with ⟨n,u3⟩|⟨n,u3,v0,u6⟩|⟨n,u3,v0,u6⟩|⟨n,u3,v0,u6,v3⟩|⟨n,u3,v0,u6,v3⟩;rcases h.cash67 with u0|⟨u0,v2⟩;exact g0 Yf 0 n u0;exact j0 Kk 3 ζ d s m u2 t h.b0 h.cz v1 av lm l u7 g0x0 g0x1 y j v2;exact j0 Kk 4 ζ d s m u2 t h.b0 h.cz ut l u7 g0x0 g0x1 y j n v0 u6;exact j0 Kk 5 ζ d s m h.b0 h.cz ut ie lm l u7 high.w5 g0x0 g0x1 y j n u6;exact j0 Kk 6 ζ d s u2 t h.b0 h.cz ut ie lm l g0x0 g0x1 y j n u3 u6;exact j0 Kk 7 ζ d s m u2 h.b0 h.cz ut ie lm l g0x0 g0x1 y j n u3 u6
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with j|⟨j,x,u4⟩|j;exact j0 Kk 8 ζ d s m t u5 h.b0 h.cz u9 u8 un av la l g0x0 g0x1 y j;exact j0 Kk 9 ζ m h.b0 h.cz u9 u8 un av lm la l u7 g0x0 g0x1 y j x u4;exact j0 Kk 10 ζ d s m u2 t h.b0 h.cz v1 ut av lm l u7 g0x0 g0x1 y j
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact j0 Kk 11 ζ d s m h.q.hi h.b0 h.cz u9 u8 v1 un av lm l u7 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofF12863x223

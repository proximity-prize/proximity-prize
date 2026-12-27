import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x236
set_option linter.all false
set_option Elab.async false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
private theorem XF {p : Prop} (h : False) : p := False.elim h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → w0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → l0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → f0
private def qA0:Int:=32097716720
private def qA1:Int:=15646903252
private def qA2:Int:=77598421556
private def qA3:Int:=4561361000
private def qA4:Int:=2607817140
private def qA5:Int:=999995104
private def qA6:Int:=-24577520951
private def qA7:Int:=33524704244
private def qA8:Int:=22369504920
private def qA9:Int:=11155199324
private def qB0:Int:=15803739786
private def qB1:Int:=13684083000
private def qB2:Int:=46940709756
private def qB3:Int:=23143463832
private def qB4:Int:=49101226217
private def qB5:Int:=96293150160
private def qB6:Int:=2999985312
private def qB7:Int:=7823451420
private def qB8:Int:=16367072739
private def qB9:Int:=7714487944
private def qC0:Int:=1343494658
private def qC1:Int:=1285747958
private def qC2:Int:=4030483974
private def qC3:Int:=1608658074
private def qC4:Int:=3857243874
private def qC5:Int:=167623521220
private def qC6:Int:=3418540896
private def qC7:Int:=3450661461
private def qC8:Int:=3691463631
private def qC9:Int:=107526269892
private def qD0:Int:=160488583600
private def qD1:Int:=-122887604755
private def qD2:Int:=536219358
private def qD3:Int:=47411219358
private def qD4:Int:=387992107780
private def qD5:Int:=22806805000
private def qD6:Int:=78234516260
private def qD7:Int:=13039085700
private def qD8:Int:=1709270448
private def qD9:Int:=6901322922
private def qE0:Int:=33465597972
private def qE1:Int:=32863999528
private def qE3:Int:=61045797040
private def qE4:Int:=111847524600
private def qE5:Int:=11074390893
private def qE6:Int:=32734177478
private def qE7:Int:=-1155612481
private def qE8:Int:=4999975520
private def qE9:Int:=4826947988
private def qF0:Int:=26860388080
private def qF1:Int:=10255622688
private def qF2:Int:=11571731916
private def qF3:Int:=38026827324
private def qF4:Int:=5127811344
private def qF5:Int:=1150220487
private def qF6:Int:=2316935432
private def qF7:Int:=1158467520
private def qF8:Int:=2241263863
private def qF9:Int:=67049408488
private def qG0:Int:=11502204870
private def qG1:Int:=49101218217
private def qG2:Int:=2015241987
private def qG3:Int:=19013413662
private def qG4:Int:=1928621937
private def qG5:Int:=10562936119
private def qG6:Int:=65468354956
private def qG7:Int:=8965055452
private def qG8:Int:=1004246136
private def qG9:Int:=6950806296
private def qH0:Int:=1932061788
private def qH1:Int:=1737701574
private def qH2:Int:=-13929934288
private def qH3:Int:=334748712
private def qH4:Int:=386155840
private def qH5:Int:=2300440974
private def qH6:Int:=3098614180
private def qH7:Int:=1288065192
private def qH8:Int:=3864195576
private def qH9:Int:=-9024255373
private def qI0:Int:=68883029907
private def qI1:Int:=28501076693
private def qI2:Int:=31607479572
private def qI3:Int:=15428975888
private def qI4:Int:=804329037
private def qI5:Int:=23705609679
private def qI6:Int:=644020596
private def qI7:Int:=34754031480
private def qI8:Int:=72404219820
private def qI9:Int:=14480843964
private def qJ0:Int:=966048894
private def qJ1:Int:=251061534
private def qJ2:Int:=289616880
private def qJ3:Int:=232795264668
private def qJ4:Int:=481465750800
private def qJ5:Int:=234703548780
private def qJ6:Int:=-12663035394
private def qJ7:Int:=8366399493
private def qJ8:Int:=854635224
private def qJ9:Int:=2563905672
private def qK0:Int:=6715097020
private def qK1:Int:=2686989316
private def qK2:Int:=1072438716
private def qK3:Int:=2571495916
private def qK4:Int:=4813700483
private def qK5:Int:=5021230680
private def qK6:Int:=9660308940
private def qK7:Int:=7809442971
private def qK8:Int:=5792337600
private def qK9:Int:=3396876344
private def qL0:Int:=93909732568
private def qL1:Int:=15992632671
private def qL2:Int:=68420415000
private def qL3:Int:=14999926560
private def qL4:Int:=39117257100
private def qL5:Int:=85503230079
private def qL6:Int:=98202452434
private def qL7:Int:=65468290956
private def qL8:Int:=10128843824
private def qL9:Int:=19320977880
private def qM0:Int:=205934876588
private def qM1:Int:=228008613544
private def qM2:Int:=534327825880
private def qM3:Int:=335247042440
private def qM4:Int:=483015447
private def qM5:Int:=7901869893
private def qM6:Int:=7382927262
private def qM7:Int:=4758312198
private def qM8:Int:=82696772
private def qM9:Int:=5095314516
private def qN0:Int:=16000
private def qN1:Int:=17092704480
private def qN2:Int:=25639056720
private def qN3:Int:=72440933360
private def qN4:Int:=51278113440
private def qN5:Int:=23470354878
private def qN6:Int:=16732798986
private def qN7:Int:=14765854524
private def qN8:Int:=15336273160
private def qN9:Int:=38572439720
private def qO0:Int:=63378045540
private def qO1:Int:=79018698930
private def qO2:Int:=5697568160
private def qO3:Int:=6842041500
private def qO4:Int:=1499992656
private def qO5:Int:=3911725710
private def qO6:Int:=3857243972
private def qO7:Int:=6717473290
private def qO8:Int:=2681096790
private def qO9:Int:=6428739790
private def qP0:Int:=2390947954
private def qP1:Int:=1879380069
private def qP2:Int:=3620210991
private def qP3:Int:=100574112732
private def qP4:Int:=252558411680
private def qP5:Int:=109617875972
private def qP6:Int:=132408148612
private def qP7:Int:=537631349460
private def qP8:Int:=138076540512
private def qP9:Int:=348778798192
private def qQ0:Int:=801665769396
private def qQ1:Int:=362310553944
private def qQ2:Int:=167327989860
private def qQ3:Int:=-25326070788
private def qQ4:Int:=158037397860
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71PriceProofA3263x288
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[⟨[X1,Xdx,Xdy,X28t,X1cv],[4,4,4,1,4]⟩,⟨[Xw,X1cw,Xbq,X1cx,Xek,Xk9,X1cy],[10,12,-6,1,-6,2,10]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩]
private theorem Kh:FQ.allOk 6 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[⟨[Xw,X7,X22,X1f,Xg,Xd6,X1n3,Xhl,X1s8,X1n4],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[X1,X7,X5,Xiy,Xnv,Xob,Xoc,X1f8,X1n5,X1s9],[14,6,2,2,12,6,-6,1,16,6]⟩]
private theorem Kl:FQ.allOk 9 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[⟨[Xde,X0,X33,X1,X6,Xe,X3,Xa,X2,Xql,X5w,X88,Xi,Xb,Xrv,X1xl],[12,qB5,qB1,73483995172,qM0,qF0,qB2,qF1,qP3,qH9,qB6,qB7,qP4,67108514760,281729197704,53720584160]⟩,⟨[Xde,X0,X33,X1,X4a,X6,X3,Xa,X2,Xql,X5w,X88,Xi,Xb,Xrv,X4b],[4,qA0,qA3,42401526444,64000,qA2,qA1,qC6,qA7,-7484800471,qA5,qA4,119999988000,qA8,qL0,26860324080]⟩,⟨[Xde,X0,X33,Xc,X5,X6,Xe,X3,Xa,X2,Xl,Xql,X5w,X88,Xb,X92],[4,qA0,qA3,42401526444,119327811260,30643523272,46954898284,qA1,qC6,qA7,51508206124,qL1,qA5,qA4,qA8,114004306772]⟩,⟨[Xde,X0,X33,Xc,X1,X6,Xe,X3,Xa,Xql,X5w,X88,Xi,X2d,Xo,Xrv],[12,qB5,qB1,53720584160,73483995172,qM0,qF0,qB2,qF1,qH9,qB6,qB7,qP4,qE0,201148225464,qM1]⟩,⟨[Xde,X0,X33,X1,X6,X3,Xa,X8,Xql,X5w,X88,X1j,Xel,Xo,X3z,X2o],[4,qA0,qA3,42401590444,qA2,qA1,qC6,qA9,qL1,qA5,qA4,119999988000,46954898284,qF9,qL0,114004306772]⟩,⟨[Xde,X0,X33,X1,X6,X3,Xa,X8,X4i,Xql,X5w,X88,X1j,Xo,X3z,Xhc],[4,qA0,qA3,15541202364,qA2,qA1,qC6,qA9,qF0,qL1,qA5,qA4,-770196648,qF9,qL0,qF9]⟩,⟨[Xde,X0,X33,X3s,X1,X6,Xa,X2,Xr,X1w,Xl,X4i,X2i,Xql,X8k,Xlh],[4,qA0,qA3,qA5,42401526444,qA2,qC6,qA9,20615832984,24123176856,qL0,2737211224,qF9,qL1,qA1,qA4]⟩,⟨[Xde,X0,X33,X3s,X1,X6,X3,Xa,X2,Xr,X1w,Xl,X4i,X2i,X11z,X28u],[4,qA0,qA3,qA5,42401526444,qA2,qA1,qC6,qA9,20615832984,24123176856,qL0,2737211224,qF9,qL1,qA4]⟩]
private theorem Ke:FQ.allOk 15 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[⟨[Xde,X0,X33,X3s,X9,X5,Xd,X1i,X6,X3,Xa,X10,Xm,Xf,X9h,X88,X26],[12,qB5,qB1,qB6,376488169185,943158548114,53773186824,25217411023,qJ3,qB2,1889223195,16614586442,33820235604,582565133820,-106118444343,qB7,qJ7]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xe,X3,Xs,Xa,X2,Xl,X9h,X88,Xt2,Xb,X5o],[2,16048858360,2280680500,499997552,1461439494729,1567429252614,38799210778,7823451626,294814094327,qD8,16762352122,1472232403502,-139410730828,1303908570,36161957511,11184752460,330976051838]⟩,⟨[Xde,X0,X33,X3s,X5,Xg,X6,X3,X8,Xk,Xm,X16,X9h,X88,X2z,X72,X2c],[4,qA0,qA3,qA5,16541363696,83150967318,qA2,qA1,qA9,103677352168,85363380328,38983049548,qA6,qA4,45216782706,qD8,qC9]⟩,⟨[Xde,X0,X33,X3s,X9,X5,X6,X3,Xs,X2,Xl,Xf,X9h,X88,Xb,X4d,X2li],[4,qA0,qA3,qA5,227835969968,211513398136,qA2,qA1,16431999764,qA7,106865565176,129416614960,qA6,qA4,qA8,qD8,660704716]⟩,⟨[Xde,X0,X33,X3s,X9,X6,X3,Xs,Xa,X2,Xl,Xf,X9h,X88,Xb,X4d,X28v],[76,609856617680,86665859000,18999906976,45737117138,1474370009564,297291161788,576599743186,52878349534,636969380636,655608650460,872565198220,-202581150399,49548525660,425020593480,6036963745,516230105736]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xg,X6,X3,Xs,X2,Xl,Xf,X9h,X88,Xb,X4o],[4,qA0,qA3,qA5,125940447804,qP5,qE1,qA2,qA1,qN1,qA7,qC9,qE3,qA6,qA4,qA8,qD8]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xg,X6,X3,X2,Xl,Xf,X9h,X88,Xb,X2z,X45],[4,qA0,qA3,qA5,177218561244,143803284932,7224942808,qA2,qA1,qA7,qC9,78138501520,qA6,qA4,qA8,qN2,qD8]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xg,X6,X3,Xs,X2,Xl,Xf,X9h,X88,Xb,X5x],[4,qA0,qA3,qA5,131638015964,qP5,qE1,qA2,qA1,11395136320,qA7,qC9,qE3,qA6,qA4,qA8,284878408]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xg,X6,X3,Xs,X2,Xl,Xf,X9h,X88,Xb,X6x],[4,qA0,qA3,qA5,143033152284,qP6,qE1,qA2,qA1,qO2,qA7,qC9,qN3,qA6,qA4,qA8,142439204]⟩,⟨[Xde,X0,X33,X3s,X5,Xg,X6,X3,X8,Xk,Xl,Xm,X9h,X88,X2v,X54,X2c],[4,qA0,qA3,qA5,14929611014,106762816337,qA2,qA1,qA9,43986187814,25725257932,55517798151,qA6,qA4,1617707687,91562761,49446858220]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xd,X6,X3,Xs,X2,Xf,X9h,X88,Xb,X2v,X4d],[20,qD0,qD5,qE8,584205001585,1034442325620,qM2,qD4,qD6,88767045980,qC5,633868980480,qD1,qD7,qE4,165176179,8381176061]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xg,X6,X3,X2,Xl,Xf,X9h,X88,Xb,X2v,X45],[4,qA0,qA3,qA5,104574567204,92525171492,49956704008,qA2,qA1,qA7,90433565412,qE3,qA6,qA4,qA8,qJ8,qJ8]⟩,⟨[Xde,X0,X33,X3s,Xg,X6,X3,X8,X1e,Xk,Xl,Xm,X9h,X88,X2v,X57,X2c],[4,qA0,qA3,qA5,107220630142,qA2,qA1,qA9,6091364092,23562811140,29387768372,45306109814,qA6,qA4,1526144926,183125522,47615603000]⟩,⟨[Xde,X0,X33,X3s,X9,X5,X6,X3,Xs,X2,Xl,Xf,X9h,X88,Xb,X2v,X4d],[20,qD0,qD5,qE8,1118532827465,1034442325620,qD4,qD6,88767045980,qC5,qM2,633868980480,qD1,qD7,qE4,165176179,8381176061]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xd,Xg,X6,X3,Xs,X2,Xf,X9h,X88,Xb,X4o],[4,qA0,qA3,qA5,18414177912,qP5,qC9,qE1,qA2,qA1,qN1,qA7,qE3,qA6,qA4,qA8,qD8]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xd,Xg,X6,X3,X2,Xf,X9h,X88,Xb,X2v,X45],[4,qA0,qA3,qA5,14141001792,92525171492,90433565412,49956704008,qA2,qA1,qA7,qE3,qA6,qA4,qA8,qJ8,qJ8]⟩]
private theorem K0:FQ.allOk 16 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[⟨[Xde,X0,X33,X3s,X9,X5,Xd,Xg,X6,X3,Xs,X2,Xf,X9h,X88,Xb,X5x],[4,qA0,qA3,qA5,24111746072,qP5,qC9,qE1,qA2,qA1,11395136320,qA7,qE3,qA6,qA4,qA8,284878408]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xd,Xg,X6,X3,Xs,X2,Xf,X9h,X88,Xb,X6x],[4,qA0,qA3,qA5,35506882392,qP6,qC9,qE1,qA2,qA1,qO2,qA7,qN3,qA6,qA4,qA8,142439204]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xg,X6,X3,X2,Xl,Xf,X9h,X88,Xb,X2v,X4m],[4,qA0,qA3,qA5,104574567204,92525171492,49956704008,qA2,qA1,qA7,90433565412,qE3,qA6,qA4,qA8,qJ8,qJ8]⟩,⟨[Xde,X0,X33,X3s,Xg,X6,X3,X8,X1e,Xk,Xl,Xm,X9h,X88,X2v,X4u,X2c],[12,qB5,qB1,qB6,321661890426,qJ3,qB2,qE0,15527209446,68857178200,89994560336,135002701832,-73732562853,qB7,4578434778,91562761,141015553780]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xg,X6,X3,Xs,X2,Xl,Xf,X9h,X88,Xb,X59],[4,qA0,qA3,qA5,143033152284,qP6,qE1,qA2,qA1,qO2,qA7,qC9,qN3,qA6,qA4,qA8,142439204]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xg,X6,X3,X2,Xl,Xf,X9h,X88,Xb,X2z,X73],[4,qA0,qA3,qA5,100301391084,143803284932,7224942808,qA2,qA1,qA7,qC9,78138501520,qA6,qA4,qA8,qN2,qD8]⟩,⟨[Xde,X0,X33,X3s,X9,Xg,X6,X3,X8,Xk,Xl,Xm,X9h,X88,X2t,X54,X2c],[12,qB5,qB1,qB6,34225352524,423568249882,qJ3,qB2,qE0,184232191620,12467466316,192690208542,-73732562853,qB7,3235415374,1892395970,277757189620]⟩,⟨[Xde,X0,X33,X3s,X9,X5,X6,X3,Xs,X2,Xl,Xf,X9h,X88,Xb,X2t,X4d],[20,qD0,qD5,qE8,1084671710770,984889471920,qD4,qD6,108588187460,qC5,qM2,607440791840,qD1,qD7,qE4,330352358,8215999882]⟩,⟨[Xde,X0,X33,X3s,X9,Xg,X6,X3,Xs,X2,Xl,Xf,X9h,X88,Xb,X89,X4o],[100,802442918000,114034025000,24999877600,1504243055520,1369689368060,1939960538900,391172581300,975406991860,838117606100,2140067367440,429966166280,-614438023775,65195428500,559237623000,27404468993,15327292207]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xg,X6,X3,X2,Xl,Xf,X9h,X88,Xb,X2t,X45],[44,353074883920,50174971000,10999946144,1616096436324,1428001793932,361503994808,853582637116,172115935772,368771746684,1131510855372,808245403280,-270352730461,28685988540,246064554120,qF4,13674163584]⟩,⟨[Xde,X0,X33,X3s,Xd,Xg,X6,X3,X8,X1e,Xk,Xm,X9h,X88,X2t,X57,X2c],[4,qA0,qA3,qA5,29387768372,112171122605,qA2,qA1,qA9,16402320889,23562811140,45306109814,qA6,qA4,763072463,946197985,70507776890]⟩,⟨[Xde,X0,X33,X3s,X9,X5,X6,X3,Xs,X2,Xl,Xf,X9h,X88,Xb,Xp2,X4d],[20,qD0,qD5,qE8,1122662231940,1034442325620,qD4,qD6,88767045980,qC5,qM2,633868980480,qD1,qD7,qE4,165176179,8381176061]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xd,Xg,X6,X3,X2,Xf,X9h,X88,Xb,X2t,X45],[44,353074883920,50174971000,10999946144,484585580952,1428001793932,1131510855372,361503994808,853582637116,172115935772,368771746684,808245403280,-270352730461,28685988540,246064554120,qF4,13674163584]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xd,Xg,X6,X3,X2,Xf,X9h,X88,Xb,X2t,X4m],[44,353074883920,50174971000,10999946144,484585580952,1428001793932,1131510855372,361503994808,853582637116,172115935772,368771746684,808245403280,-270352730461,28685988540,246064554120,qF4,13674163584]⟩,⟨[Xde,X0,X33,X3s,Xd,Xg,X6,X3,X8,X1e,Xk,Xm,X9h,X88,X2t,X4u,X2c],[24,192586300320,27368166000,5999970624,195250569932,654102775930,465590529336,93881419512,66931195944,88951945484,122452907140,262374679034,-147465125706,15646902840,4578434778,946197985,404122701640]⟩,⟨[Xde,X0,X33,X3s,X9,X5,X6,X3,Xs,X2,Xl,Xf,X9h,X88,Xb,X4u,X4d],[60,qJ4,qL2,qL3,3371290219400,3123148118340,1163976323340,qJ5,253087043620,502870563660,1612894048380,1901606941440,-368662814265,qL4,335542573800,165176179,24647999646]⟩]
private theorem K1:FQ.allOk 16 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[⟨[Xde,X0,X33,X3s,X9,X5,Xd,Xg,X6,X3,Xs,X2,Xf,X9h,X88,Xb,X59],[4,qA0,qA3,qA5,35506882392,qP6,qC9,qE1,qA2,qA1,qO2,qA7,qN3,qA6,qA4,qA8,142439204]⟩,⟨[Xde,X0,X33,X3s,X9,Xg,X6,X3,X8,Xk,Xl,Xm,X9h,X88,X2y,X54,X2c],[20,qD0,qD5,qE8,19295741510,781440108530,qD4,qD6,55775996620,242345345220,63917982180,288796193830,qD1,qD7,6470830748,2075521492,473713367280]⟩,⟨[Xde,X0,X33,X3s,X9,X5,X6,X3,Xs,X2,Xl,Xf,X9h,X88,Xb,X2y,X4d],[20,qD0,qD5,qE8,1094582281510,1001407089820,qD4,qD6,105284663880,qC5,qP7,614047839000,qD1,qD7,qE4,330352358,8215999882]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xg,X6,X3,X2,Xl,Xf,X9h,X88,Xb,X2y,X45],[20,qD0,qD5,qE8,770717050980,719016424660,164319997640,qD4,qD6,qC5,qP7,390692507600,qD1,qD7,qE4,qJ9,5982446568]⟩,⟨[Xde,X0,X33,X3s,Xd,Xg,X6,X3,X8,X1e,Xk,Xm,X9h,X88,X2y,X57,X2c],[12,qB5,qB1,qB6,88163305116,363220904020,qJ3,qB2,qE0,68283774242,70688433420,135918329442,-73732562853,qB7,3052289852,2075521492,234415504560]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xd,Xg,X6,X3,X2,Xf,X9h,X88,Xb,X2y,X45],[20,qD0,qD5,qE8,233085701520,719016424660,qP7,164319997640,qD4,qD6,qC5,390692507600,qD1,qD7,qE4,qJ9,5982446568]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xg,X6,X3,X2,Xl,Xf,X9h,X88,Xb,X2y,X4m],[20,qD0,qD5,qE8,770717050980,719016424660,164319997640,qD4,qD6,qC5,qP7,390692507600,qD1,qD7,qE4,qJ9,5982446568]⟩,⟨[Xde,X0,X33,X3s,X9,Xg,X6,X3,X8,Xk,Xl,Xm,X9h,X88,X2y,X4u,X2c],[36,288879450480,41052249000,8999955936,90771415002,1263381212406,698385794004,140822129268,100396793916,191310085340,285245130268,397377380866,-221197688559,23470354260,9156869556,1037760746,682491298760]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xd,X1i,X6,X3,X10,Xf,X5a,X9h,X88,X2q,X26],[12,qB5,qB1,qB6,379636874510,1062055754795,150123569769,10134589114,qJ3,qB2,39161410178,616385369424,1982114148,-112415854993,qB7,629741065,qJ7]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xg,X6,X3,Xs,X2,Xl,X9h,X88,X2q,Xb,X5o],[4,qA0,qA3,qA5,53499514444,21711690852,qE1,qA2,qA1,78138501520,qA7,141711678852,-42687754291,qA4,1139513632,qA8,95231206000]⟩,⟨[Xde,X0,X33,X3s,X9,Xg,X6,X3,Xs,X2,Xl,Xm,X9h,X88,Xb,X89,X4o],[4,qA0,qA3,qA5,55870060558,41888589734,qA2,qA1,47615603000,12026395930,77003371372,21498308314,qA6,qA4,871196606,1526144926,183125522]⟩,⟨[Xde,X0,X33,X3s,X9,X6,X3,Xs,X2,Xl,Xf,X16,X9h,X88,Xb,X2v,X4d],[20,qD0,qD5,qE8,601311664655,qD4,qD6,88767045980,qC5,qM2,116647817670,517221162810,qD1,qD7,qE4,165176179,8381176061]⟩,⟨[Xde,X0,X33,X3s,X9,X5,Xd,X6,X3,X8,Xk,Xm,X9h,X88,X2v,X57,X2c],[4,qA0,qA3,qA5,77832861770,226623988468,29387768372,qA2,qA1,qA9,250186799608,158618104048,qA6,qA4,1526144926,183125522,47615603000]⟩,⟨[Xde,X0,X33,X3s,X9,X1,Xg,X6,X3,Xs,X8,Xk,Xm,X9h,X88,X65,X54],[4,qA0,qA3,qA5,68646488312,21890345068,51002507048,qA2,qA1,qN1,qA9,87135988472,77092698480,qA6,qA4,129416614960,qD8]⟩,⟨[Xde,X0,X33,X3s,X5,Xd,Xg,X6,X3,Xs,X8,Xk,Xm,X9h,X88,X65,X57],[4,qA0,qA3,qA5,11743723108,46480472852,51278177440,qA2,qA1,qN1,qA9,18213829768,42631619128,qA6,qA4,qE3,qD8]⟩,⟨[Xde,X0,X33,X3s,X9,Xg,X1i,X6,X3,X8,Xk,Xl,Xm,X9h,X88,X65,X4m],[4,qA0,qA3,qA5,66247668018,14418277794,qN4,qA2,qA1,qA9,23562811140,29387768372,45306109814,qA6,qA4,129416614960,qD8]⟩]
private theorem K3:FQ.allOk 16 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[⟨[Xde,X0,X33,X3s,X9,Xg,X6,X3,Xs,X8,Xk,Xl,Xm,X9h,X88,X65,X4u],[4,qA0,qA3,qA5,46306179458,57150038994,qA2,qA1,11395136320,qA9,6470106660,46480472852,36759757574,qA6,qA4,qE3,284878408]⟩,⟨[Xde,X0,X33,X3s,X9,Xg,X6,X3,Xs,X8,Xk,Xl,Xm,X9h,X88,X65,X59],[4,qA0,qA3,qA5,40608611298,62847607154,qA2,qA1,qO2,qA9,17865242980,35085336532,42457325734,qA6,qA4,qN3,142439204]⟩,⟨[Xde,X0,X33,X3s,X5,Xg,X6,Xa,X8,X27,X1e,X10,Xm,Xf,X9h,X8k,Xlh],[172,1380201818960,196138523000,42999789472,375024907872,139873573276,3336732126908,131456056164,479673570932,15541202364,1262835703306,15541202364,1418250478946,1341491115808,-352929512981,672816839836,112136137020]⟩,⟨[Xde,X0,X33,X3s,X9,X5,X6,X3,X27,X2,X8l,Xl,Xm,Xf,X5a,X1jh,Xlh],[84,674052051120,95788581000,20999897184,3964864373984,5692925435228,1629566852676,328584968292,43407242484,7202255148,9460705444,3574197847628,753580766640,1565782901160,43407242484,338602685299,54764159940]⟩,⟨[Xde,X0,X33,Xc,X1,X6,Xe,X3,Xa,X2,Xql,X5w,X88,Xi,Xb,X8p,X2z],[12,qB5,qB1,281729197704,73483995172,qM0,qF0,qB2,qF1,qP3,104980051399,qB6,qB7,qP4,67108514760,456017227088,qM1]⟩,⟨[Xde,X0,X33,Xc,X5,X6,Xe,X3,X2,Xl,Xql,X5w,X88,Xb,X8p,X2z,X2t],[12,qB5,qB1,45835241788,94438123356,171749467628,qE3,qB2,qP3,210254899196,139165460359,qB6,qB7,67108514760,729500498768,159637795624,qF4]⟩,⟨[Xde,X0,X33,Xc,X5,X6,Xe,X3,X2,Xl,Xql,X5w,X88,Xb,X8p,X2z,X2y],[12,qB5,qB1,11649832828,196994350236,154656763148,78138501520,qB2,qP3,244440308156,143438636479,qB6,qB7,67108514760,712407794288,176730500104,qF4]⟩,⟨[Xde,X0,X33,Xc,X6,X3,Xa,X1w,Xl,X2i,Xql,X5w,X88,Xi,X41,X6i,X26],[4,qA0,qA3,50767925937,qA2,qA1,629741065,194188377940,29197807476,11273411868,qL1,qA5,qA4,90802180524,155026967762,13943999155,2788799831]⟩,⟨[Xmn,X5w,X74,Xd,X6,Xe,X4,Xa,X17,X2,Xr,Xij,X8k,Xh,Xmo,Xfd,X2g],[12,qB1,qB6,109189860024,qM0,qF0,qB2,qF1,36183236212,qE0,98033793308,qB5,371222389928,45334758348,9024255373,qB7,qM1]⟩,⟨[Xmn,X74,X1,X6,X4,Xa,X2,Xr,Xij,X8k,Xh,Xjn,X46,X1a9,Xvf,Xj,Xfd],[4,qA5,70656889464,70883324536,qA1,qC6,qA9,44739009840,qA0,18925652844,48400590080,qK0,47190598564,26573906944,-4127267961,qA3,qA4]⟩,⟨[Xmn,X0,X1,X6,Xe,X4,Xa,X8,X1w,X30,Xh,Xv,X3o,Xc1,X1n6,X1sa,X1xm],[6,48146575080,13092766085,110908329676,5489302658,qN5,qF4,qN6,23822674146,38375719293,22667379174,-10107619364,67687696097,90543993660,qO3,qO4,qO5]⟩,⟨[Xmn,X0,X5w,X9,X1,X6,Xe,X4,Xa,X8,Xc1,Xgz,X18,Xp3,Xi,Xo,Xyd],[12,qB5,qB1,273343371892,73483995172,qM0,qF0,qB2,qF1,qE0,181087987320,qH9,qB6,qB7,qP4,201148225464,qM1]⟩]
private theorem Ka:FQ.allOk 16 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[⟨[Xde,X0,X6,X3,Xa,X8,X17y,X1e,Xk,X1r,X1aa,Xm,Xf,X2e,X4,Xj,X18],[1,8024429180,19399605389,3911725813,qJ8,2788799831,8000,4592150051,3692735429,3885284591,8000,8284901480,qK0,-7484816471,1140340250,249998776,651954285]⟩,⟨[Xde,X0,X6,Xa,X8,X17y,X1e,Xk,X1r,X1aa,Xm,Xf,X2e,X4,Xj,X8k,Xlh],[1,8024429180,19399605389,qJ8,2788799831,8000,4592150051,3692735429,3885284591,8000,8284901480,qK0,-7484816471,1140340250,249998776,3911725813,651954285]⟩,⟨[Xde,X0,X33,Xc,X1,X6,X3,Xa,X2,Xnd,Xql,X5w,X88,Xi,Xb,X5o,Xpp,X1xn],[4,qA0,qA3,qL0,42401590444,qA2,qA1,qC6,qA7,qF0,-14199913491,qA5,qA4,119999988000,qA8,qF0,qF0,120770184648]⟩,⟨[Xmn,X5w,X74,X1,Xd,X6,X4,Xa,X1g,X2,Xr,Xq,X1w,Xij,X8k,Xh,X1n7,X2g],[4,qA3,qA5,31370173841,97016132987,qA2,qA1,2648821445,769719451,qA9,6332829995,769719451,36097021492,qA0,99676115648,15881305567,qA4,63970530684]⟩,⟨[Xmn,X5w,X74,X9,X5,X12,X6,Xe,X4,Xa,X8,Xq,Xij,X8k,Xh,Xb3,X1n7,X6j],[60,qL2,qL3,qP8,73086689444,qP9,qQ0,qQ1,qJ5,qN4,qQ2,qM3,qJ4,944077495464,88597251228,qI0,qL4,684025840632]⟩,⟨[Xmn,X5w,X74,X9,X5,X12,X6,Xe,X4,Xa,X8,Xq,Xij,X8k,Xh,X1ji,Xfd,X6j],[60,qL2,qL3,qP8,73086689444,qP9,qQ0,qQ1,qJ5,qN4,qQ2,qM3,qJ4,944077495464,88597251228,qI0,qL4,684025840632]⟩,⟨[Xmn,X5w,X74,Xd,X6,X4,X8,X1g,X2,Xr,Xq,Xij,Xh,X46,X1a9,X4r,X1sb,Xfd],[4,qA3,qA5,19932751136,qA2,qA1,9262441310,qC6,1892758014,53008269772,qC6,qA0,43640426196,28264945720,25110299184,67882878832,14321898263,qA4]⟩,⟨[Xmn,X0,Xd,X6,Xe,X4,Xa,X17,X2,Xr,X8k,Xh,Xv,Xj,Xe5,X120,Xp3,X3m],[3,24073287540,27297465006,51483719147,qK0,11735177439,qJ9,9045809053,qJ7,24508448327,68732309942,11333689587,qH9,3421020750,749996328,qI1,1955862855,qI1]⟩,⟨[Xmn,X0,Xd,X6,Xe,X4,Xa,X17,X2,Xr,X8k,Xh,Xv,X121,Xoq,X18,X13t,X3m],[3,24073287540,27297465006,51483719147,qK0,11735177439,qJ9,9045809053,qJ7,24508448327,68732309942,11333689587,qH9,qI1,3421020750,749996328,1955862855,qI1]⟩,⟨[Xmn,X0,Xd,X6,Xe,X4,Xa,X17,X2,Xr,X8k,Xh,Xv,Xye,Xoq,Xyf,X1n8,X3m],[3,24073287540,27297465006,51483719147,qK0,11735177439,qJ9,9045809053,qJ7,24508448327,68732309942,11333689587,qH9,qI1,3421020750,749996328,1955862855,qI1]⟩,⟨[Xmn,X6,Xe,X4,Xa,X2,Xr,X30,X1r,Xh,Xv,X3o,X13u,Xyg,X1ab,X122,X3m,X1s],[6,102967438294,13430194040,qN5,qF4,qN6,3686835093,27078405608,9264868451,31932247625,-18048510746,45330061561,qO3,qO4,22264523724,qO5,16165485576,-48146575080]⟩,⟨[Xmn,Xd,X6,Xe,X4,Xa,X17,X2,Xr,Xh,Xv,X13u,Xyg,X122,X3m,Xzi,X2n,X1xo],[3,27297465006,51483719147,qK0,11735177439,qJ9,9045809053,qJ7,24508448327,11333689587,qH9,3421020750,749996328,1955862855,qI1,-3107832682,8024429180,20418333905]⟩,⟨[Xmn,X1,X6,Xe,X4,Xa,X8,X1w,X30,Xh,Xv,X3o,Xyg,X122,Xzi,X2n,X4j,X76],[6,13092766085,110908329676,5489302658,qN5,qF4,qN6,23822674146,38375719293,22667379174,-10107619364,67687696097,qO4,qO5,-6215665364,16048858360,qO3,9323444076]⟩,⟨[Xmn,X6,Xe,X4,Xa,X2,Xr,X30,X1r,Xij,Xh,Xv,X3o,X13u,Xyg,X122,X3m,X123],[6,102967438294,13430194040,qN5,qF4,qN6,3686835093,27078405608,9264868451,25882051356,31932247625,-18048510746,45330061561,qO3,qO4,qO5,16165485576,22264523724]⟩,⟨[Xmn,X0,X74,X5,X12,Xe,X4,Xa,X8,Xq,X8k,Xh,X39,X7k,Xn,Xvf,Xj,Xfd],[12,qB5,qB6,390514261852,3396836750,37427931564,qB2,qF1,qE0,qF9,155171836260,143018424900,97683666552,156623718318,-168129911790,45101349645,qB1,qB7]⟩,⟨[Xmn,X0,X5w,X74,X9,X5,X12,X6,Xe,X4,Xa,X8,Xq,X8k,Xh,Xn,Xuo,X13t],[60,qJ4,qL2,qL3,qP8,73086689444,qP9,qQ0,qQ1,qJ5,qN4,qQ2,qM3,462611744664,88597251228,-684025840632,qI0,qL4]⟩]
private theorem K6:FQ.allOk 17 C7=true:=by decide +kernel
@[reducible] private noncomputable def C8:List FQ.C:=[⟨[Xmn,X0,X9,X5,X12,X6,Xe,X4,Xa,X8,Xq,X8k,Xh,Xn,X13v,Xj,Xe5,X28w],[60,qJ4,qP8,73086689444,qP9,qQ0,qQ1,qJ5,qN4,qQ2,qM3,462611744664,88597251228,-684025840632,qI0,qL2,qL3,qL4]⟩,⟨[Xmn,X0,X5w,X1,X6,X4,Xa,X8,X39,Xn,Xc1,Xgz,X18,Xp3,Xzj,Xi,Xo,X124],[4,qA0,qA3,15541202364,50738033476,qA1,qC6,qA9,13430194040,-13430194040,33502274360,-769719451,qA5,qA4,82160994604,66279211840,qF9,28541780156]⟩,⟨[Xmn,X0,X5w,X9,X6,Xe,X4,Xa,X17,X8k,Xh,Xn,Xgz,X18,Xp3,Xi,X2d,X7m],[20,qD0,qD5,46025513504,267221923132,120770184648,qD6,qN1,qM3,154203914888,29532417076,-228008613544,22961009969,qE8,qD7,87386784332,55775996620,qM1]⟩,⟨[Xmn,X0,X5w,X1,X6,X4,X8,X1g,Xh,Xn,Xc1,Xgz,X18,Xp3,X1j,X75,Xo,Xyd],[4,qA0,qA3,144097952248,qA2,qA1,qA9,qC6,207671129580,67882878832,196128420104,-14321898263,qA5,qA4,-87671141580,64464337936,qF9,189141002568]⟩,⟨[Xmn,X0,X74,X9,X1,X6,X4,X1g,Xq,Xh,X15,Xn,Xu,Xc1,Xfe,Xj,Xfd,X28],[12,qB5,qB6,98180292968,48856724943,qJ3,qB2,1889223195,39161410178,179306698670,188431012630,569852848372,35382963788,567069633544,-109896890733,qB1,qB7,qJ7]⟩,⟨[Xmn,X0,X74,X5,Xd,X6,X4,X2,Xn,Xc1,Xfe,Xj,Xfd,Xb,X6c,X5p,X3u,X1xp],[60,qJ4,qL3,11300767474488,11901980216948,1163976323340,qJ5,502870563660,6237423100200,13380286137000,-2526660322905,qL2,qL4,335542573800,2624247946820,1198787077540,241438807584,431599501728]⟩,⟨[Xmn,X0,X74,X5,X12,X6,X4,X2,Xh,X15,Xn,Xc1,Xfe,Xj,Xfd,Xb,X3u,X2h],[4,qA0,qA5,3958281656,16431999764,qA2,qA1,qA7,123958269656,31523500428,95231206000,124731072728,qA6,qA3,qA4,qA8,qD8,77323183112]⟩,⟨[Xmn,X0,X74,Xd,X12,X6,X4,X2,X15,Xn,Xu,Xc1,Xfe,Xj,Xfd,Xb,X1jj,X32],[28,224684017040,6999965728,23868027040,132656443588,543188950892,109528322764,234672929708,38882062636,-16010255680,204032972240,234989875176,-52393715297,31929527000,18254719980,156586534440,23929786272,144663165448]⟩,⟨[Xmn,X0,X74,Xc,X6,X4,X2,X15,Xn,X2u,Xc1,Xfe,Xj,Xfd,Xb,X34,X6b,Xi],[4,qA0,qA5,165271727018,qA2,qA1,qA7,46634090760,122809567800,1321409432,124731072728,qA6,qA3,qA4,qA8,53763134946,qD8,207948531906]⟩,⟨[Xmn,X0,X74,Xc,X5,X6,X4,X2,Xh,X15,Xn,Xc1,Xfe,Xj,Xfd,Xb,X55,X56],[4,qA0,qA5,31742637832,189995916788,qA2,qA1,qA7,309995904788,93536045472,264836841368,215892163288,-41670225431,qA3,qA4,qA8,qE1,qC6]⟩,⟨[Xmn,X0,X5w,X74,X5,Xd,X6,X4,X1g,X2,Xq,Xh,X15,Xn,Xu,Xc1,Xzk,Xfd],[4,qA0,qA3,qA5,159408814372,108090051176,qA2,qA1,qC6,qA9,14913003280,34860467372,16330340360,37496558696,30386320136,70034418392,14321898263,qA4]⟩,⟨[Xmn,X0,X5w,X74,X5,Xd,X6,X4,X1g,X2,Xq,Xh,X15,Xn,Xu,Xc1,Xfd,X17z],[4,qA0,qA3,qA5,159408814372,108090051176,qA2,qA1,qC6,qA9,14913003280,34860467372,16330340360,37496558696,30386320136,70034418392,qA4,14321898263]⟩,⟨[Xmn,X5w,X74,X9,X6,Xe,X4,Xa,X8,Xk,Xq,Xh,X15,Xn,Xu,X1sc,X1s,X1cz],[12,qB1,qB6,36799712090,187886365842,44908898826,qB2,qF1,qE0,155017585809,118721937091,27189431173,18654384915,-62758782346,8613250108,-115340267192,-96293150160,qB7]⟩,⟨[Xmn,X5w,X74,X9,X6,Xe,X4,Xa,X8,Xk,Xq,Xh,X15,Xn,Xu,Xzi,X2n,X1cz],[12,qB1,qB6,36799712090,187886365842,44908898826,qB2,qF1,qE0,155017585809,118721937091,27189431173,18654384915,-62758782346,8613250108,-83242550472,qA0,qB7]⟩,⟨[Xmn,X5w,X74,X9,X6,Xe,X4,Xa,X8,Xk,Xq,Xh,X15,Xn,Xu,X13w,X123,X1cz],[12,qB1,qB6,36799712090,187886365842,44908898826,qB2,qF1,qE0,155017585809,118721937091,27189431173,18654384915,-62758782346,8613250108,19047117032,qB5,qB7]⟩]
private theorem K7:FQ.allOk 17 C8=true:=by decide +kernel
@[reducible] private noncomputable def C9:List FQ.C:=[⟨[Xmn,X0,X9,X5,X12,X6,Xe,X4,Xa,X8,Xq,X8k,Xh,X1d,Xj,Xe5,X1xq,Xp3,X3n],[30,240732875400,155240349,105426374629,174389399096,469715914605,112272247065,117351774390,qN2,83663994930,qC5,231305872332,113181655521,qI0,34210207500,7499963280,qL5,19558628550,qL5]⟩,⟨[Xmn,X0,X9,X5,X12,X6,Xe,X4,Xa,X8,Xq,X8k,Xh,X1d,X1xr,Xoq,X18,X13t,X3n],[30,240732875400,155240349,105426374629,174389399096,469715914605,112272247065,117351774390,qN2,83663994930,qC5,231305872332,113181655521,qI0,qL5,34210207500,7499963280,19558628550,qL5]⟩,⟨[Xmn,X0,X9,X5,X12,X6,Xe,X4,Xa,X8,Xq,X8k,Xh,X1d,X1sd,Xoq,Xyf,X1n8,X3n],[30,240732875400,155240349,105426374629,174389399096,469715914605,112272247065,117351774390,qN2,83663994930,qC5,231305872332,113181655521,qI0,qL5,34210207500,7499963280,19558628550,qL5]⟩,⟨[Xmn,X9,X5,Xg,X12,X6,Xe,X4,Xa,X8,Xq,Xij,Xh,X1d,X1xs,X1xt,X1ab,X2lj,X3n],[6,3771689829,12357110821,6234402932,31137238060,93943182921,22454449413,qN5,qF4,qN6,qA7,48146575080,18895689345,12529725395,qO3,qO4,86926466028,qO5,16165485576]⟩]
private theorem Ki:FQ.allOk 18 C9=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofA3263x288:Rules53 .a 32 ⟨30000003000,10600397611,-29999997000,7484816471,15992632671,-23477433142,769719451,0,8024429180,27255329671,854635224,2788799831,-15090665610,3911725813,1140340250,249998776,651954285⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hX
  have y:=h.q.he.1
  have d:=h.q.hv.1
  have u0:=h.q.hr
  have u1:=h.limit
  have u3:=h.q.hv.2
  have u7:=h.pay.pole.1
  have u9:=h.pay.pos
  have v3:=h.q.hi
  have v6:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,n,u8,v9⟩|⟨m,n,u8,v9,y1⟩|⟨m,n⟩|⟨m,n,u8⟩|⟨m,n⟩|⟨m,n,u8⟩|⟨m,n,u8⟩|⟨m,n⟩
  ·exact w0 K6 0 ζ s h.bi h.cz u9 u7 h.oddLimit re un ue yn ezr erz m n u8 v9
  ·exact w0 K6 1 ζ s h.bi u9 u7 h.oddLimit re un ue yn ezr erz m n u8 v9 y1
  ·rcases h.noGPay with v0|⟨v0,y2⟩|v0
   ·rcases h.zeros60 with ⟨l,u5⟩|⟨l,u5⟩|⟨l,u5,v2,u2⟩|⟨l,u5,v2,u2⟩|⟨l,u5,v2,u2⟩|⟨l,u5,v2,u2⟩|⟨l,u5,v2,u2⟩
    ·rcases h.cash67 with o|⟨o,v1⟩;exact j0 Y0 0 l o;exact q0 K0 0 ζ s t x y d u3 h.q.ha h.bi h.cz u9 av ezr erz m n v1
    ·exact q0 K0 1 ζ s t x y d h.so h.cz u1 u9 ut ez m n v0 l u5
    ·rcases h.zero67plus with o|o|o|o|⟨o,v1⟩|o|o|o;exact j0 Y0 1 l o;exact f0 Y1 0 u5 o;exact q0 K0 2 ζ s t x d u0 h.bi h.cz u7 un ezr hz.hw m n v2 u2 o;rcases step53 a 10 with j|j;exact q0 K0 3 ζ s t x y d h.bi h.cz u1 ut ez erz m n l o j;exact q0 K0 4 ζ s t x y h.bi h.cz u1 u9 ut ez erz m n l o j;exact q0 K0 5 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l v1;exact q0 K0 6 ζ s t x y d u0 h.bi h.cz ut ez erz m n l v2 o;exact q0 K0 7 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l o;exact q0 K0 8 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l o
    ·rcases h.zero67 with o|o|o|⟨o,v1⟩|o|o|o;exact j0 Y0 1 l o;exact f0 Y1 0 u5 o;rcases h.zero67plus with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;exact q0 K0 9 ζ s t x d u0 h.bi h.cz u7 un ez ezr m n u2 o j;exact q0 K0 10 ζ s t x y d u3 h.bi h.cz u1 ut erz m n l u2 j;exact q0 K0 5 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l u4;exact q0 K0 11 ζ s t x y d u0 h.bi h.cz ut ez erz m n l u2 j;exact q0 K0 7 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;exact q0 K0 8 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;rcases h.zero67plus with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;exact q0 K0 12 ζ s t x u0 h.bi h.cz u7 re un ez ezr m n u2 v1 j;exact q0 K0 13 ζ s t x y d h.bi h.cz u1 ut ez erz m n l u2 j;exact q0 K0 14 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l u4;exact q0 K0 15 ζ s t x y d u3 u0 h.bi h.cz ut erz m n l u2 j;exact q0 K1 0 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l j;exact q0 K1 1 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l j;exact q0 K1 2 ζ s t x y d u0 h.bi h.cz ut ez erz m n l u2 o;rcases h.zero67plus with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;exact q0 K1 3 ζ s t x u0 h.bi h.cz u7 re un ez ezr m n u2 o j;exact q0 K0 13 ζ s t x y d h.bi h.cz u1 ut ez erz m n l u2 j;exact q0 K0 14 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l u4;exact q0 K0 11 ζ s t x y d u0 h.bi h.cz ut ez erz m n l u2 j;exact q0 K0 7 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;exact q0 K0 8 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;exact q0 K1 4 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l o
    ·exact q0 K1 5 ζ s t x y d u0 h.bi h.cz ut ez erz m n l v2 u2
    ·rcases h.zero67 with o|o|o|⟨o,v1⟩|o|o|o;exact j0 Y0 1 l o;exact f0 Y1 0 u5 o;rcases h.zero67plus with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;exact q0 K1 6 ζ s t x y u0 h.bi h.cz u7 un ez ezr m n u2 o j;exact q0 K1 7 ζ s t x y d h.bi h.cz u1 ut ez erz m n l u2 j;exact q0 K1 8 ζ s t x y u0 h.bi h.cz u1 ut ez erz m n l j u4;exact q0 K1 9 ζ s t x y d u0 h.bi h.cz ut ez erz m n l u2 j;exact q0 K0 7 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;exact q0 K0 8 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;rcases h.zero67plus with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;exact q0 K1 10 ζ s t x u3 u0 h.bi h.cz u7 re un ezr m n u2 v1 j;exact q0 K1 11 ζ s t x y d h.bi h.cz u1 ut ez erz m n l o j;exact q0 K0 14 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l u4;exact q0 K1 12 ζ s t x y d u3 u0 h.bi h.cz ut erz m n l u2 j;exact q0 K1 0 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l j;exact q0 K1 1 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l j;exact q0 K1 13 ζ s t x y d u3 u0 h.bi h.cz ut erz m n l u2 o;rcases h.zero67plus with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;exact q0 K1 14 ζ s t x u3 u0 h.bi h.cz u7 re un ezr m n u2 o j;exact q0 K1 15 ζ s t x y d h.bi h.cz u1 ut ez erz m n l o j;exact q0 K0 14 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l u4;exact q0 K1 12 ζ s t x y d u3 u0 h.bi h.cz ut erz m n l u2 j;exact q0 K1 0 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l j;exact q0 K1 1 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l j;exact q0 K3 0 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l o
    ·rcases h.zero67 with o|o|o|⟨o,v1⟩|o|o|o;exact j0 Y0 1 l o;exact f0 Y1 0 u5 o;rcases h.zero67plus with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;exact q0 K3 1 ζ s t x y u0 h.bi h.cz u7 un ez ezr m n u2 o j;exact q0 K3 2 ζ s t x y d h.bi h.cz u1 ut ez erz m n l u2 j;exact q0 K1 8 ζ s t x y u0 h.bi h.cz u1 ut ez erz m n l j u4;exact q0 K3 3 ζ s t x y d u0 h.bi h.cz ut ez erz m n l u2 j;exact q0 K0 7 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;exact q0 K0 8 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;rcases h.zero67plus with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;exact q0 K3 4 ζ s t x u3 u0 h.bi h.cz u7 re un ezr m n u2 v1 j;exact q0 K1 11 ζ s t x y d h.bi h.cz u1 ut ez erz m n l o j;exact q0 K0 14 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l u4;exact q0 K3 5 ζ s t x y d u3 u0 h.bi h.cz ut erz m n l u2 j;exact q0 K1 0 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l j;exact q0 K1 1 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l j;exact q0 K3 6 ζ s t x y d u0 h.bi h.cz ut ez erz m n l u2 o;rcases h.zero67plus with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;exact q0 K3 7 ζ s t x y u0 h.bi h.cz u7 un ez ezr m n u2 o j;exact q0 K1 15 ζ s t x y d h.bi h.cz u1 ut ez erz m n l o j;exact q0 K0 14 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l u4;exact q0 K3 3 ζ s t x y d u0 h.bi h.cz ut ez erz m n l u2 j;exact q0 K0 7 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;exact q0 K0 8 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;exact q0 K1 4 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l o
   ·rcases h.cash67 with l|⟨l,u5⟩;exact j0 Y0 0 v0 l;exact q0 K0 0 ζ s t x y d u3 h.q.ha h.bi h.cz u9 av ezr erz m n u5
   ·rcases h.zeros60 with ⟨l,u5⟩|⟨l,u5⟩|⟨l,u5,v2,u2⟩|⟨l,u5,v2,u2⟩|⟨l,u5,v2,u2⟩|⟨l,u5,v2,u2⟩|⟨l,u5,v2,u2⟩
    ·rcases h.cash67 with o|⟨o,v1⟩;exact j0 Y0 0 l o;exact q0 K3 8 ζ s t x y d u3 h.q.ha h.bi h.cz av erz az m n v0 v1
    ·exact q0 K3 9 ζ s t x y d u0 h.bi h.cz u1 ut ez m n v0 l u5
    ·rcases h.zero67plus with o|o|o|o|⟨o,v1⟩|o|o|o;exact j0 Y0 1 l o;exact f0 Y1 0 u5 o;exact q0 K0 2 ζ s t x d u0 h.bi h.cz u7 un ezr hz.hw m n v2 u2 o;rcases step53 a 10 with j|j;exact q0 K0 3 ζ s t x y d h.bi h.cz u1 ut ez erz m n l o j;exact q0 K0 4 ζ s t x y h.bi h.cz u1 u9 ut ez erz m n l o j;exact q0 K3 10 ζ s t x y u0 h.bi h.cz u1 ut ez ezr m n l o v1;exact q0 K0 6 ζ s t x y d u0 h.bi h.cz ut ez erz m n l v2 o;exact q0 K0 7 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l o;exact q0 K0 8 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l o
    ·rcases h.neg hz with o|⟨o,v1⟩;rcases h.zero67 with j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;rcases h.zero67plus with u6|u6|u6|u6|⟨u6,v8⟩|u6|u6|u6;exact j0 Y0 1 l u6;exact f0 Y1 0 u5 u6;exact q0 K0 9 ζ s t x d u0 h.bi h.cz u7 un ez ezr m n u2 j u6;exact q0 K3 11 ζ s t x y h.bi h.cz u1 ut ez erz hz.hw m n l u2 u6;exact q0 K0 5 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l v8;exact q0 K0 11 ζ s t x y d u0 h.bi h.cz ut ez erz m n l u2 u6;exact q0 K0 7 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l u6;exact q0 K0 8 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l u6;rcases h.zero67plus with u6|u6|u6|u6|⟨u6,v8⟩|u6|u6|u6;exact j0 Y0 1 l u6;exact f0 Y1 0 u5 u6;exact q0 K3 12 ζ s t x y d u3 h.bi h.cz u7 un ezr m n u2 u4 u6;exact q0 K0 13 ζ s t x y d h.bi h.cz u1 ut ez erz m n l u2 u6;exact q0 K0 14 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l v8;exact q0 K0 15 ζ s t x y d u3 u0 h.bi h.cz ut erz m n l u2 u6;exact q0 K1 0 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l u6;exact q0 K1 1 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l u6;exact q0 K1 2 ζ s t x y d u0 h.bi h.cz ut ez erz m n l u2 j;rcases h.zero67plus with u6|u6|u6|u6|⟨u6,v8⟩|u6|u6|u6;exact j0 Y0 1 l u6;exact f0 Y1 0 u5 u6;exact q0 K1 3 ζ s t x u0 h.bi h.cz u7 re un ez ezr m n u2 j u6;exact q0 K0 13 ζ s t x y d h.bi h.cz u1 ut ez erz m n l u2 u6;exact q0 K0 14 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l v8;exact q0 K0 11 ζ s t x y d u0 h.bi h.cz ut ez erz m n l u2 u6;exact q0 K0 7 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l u6;exact q0 K0 8 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l u6;exact q0 K1 4 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;rcases h.zero67 with j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;exact q0 K3 13 ζ s t x y v3 u0 h.bi h.cz u1 u7 un ezr m n o j;exact q0 K3 14 ζ s t x d u3 u0 h.bi h.cz u1 u7 un ezr m n o u4;exact q0 K3 15 ζ s t x y u0 h.q.ha h.bi h.cz u7 un ez ezr m n o j;exact q0 Ka 0 ζ s t x y u0 h.bi h.cz u1 u7 un ez ezr m n o j;exact q0 Ka 1 ζ s t x y u0 h.bi h.cz u1 u7 un ez ezr m n o j
    ·exact q0 K1 5 ζ s t x y d u0 h.bi h.cz ut ez erz m n l v2 u2
    ·rcases h.zero67 with o|o|o|⟨o,v1⟩|o|o|o;exact j0 Y0 1 l o;exact f0 Y1 0 u5 o;rcases h.zero67plus with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;exact q0 K1 6 ζ s t x y u0 h.bi h.cz u7 un ez ezr m n u2 o j;exact q0 K1 7 ζ s t x y d h.bi h.cz u1 ut ez erz m n l u2 j;exact q0 K0 5 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l u4;exact q0 K1 9 ζ s t x y d u0 h.bi h.cz ut ez erz m n l u2 j;exact q0 K0 7 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;exact q0 K0 8 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;rcases h.zero67plus with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;exact q0 K1 10 ζ s t x u3 u0 h.bi h.cz u7 re un ezr m n u2 v1 j;exact q0 K1 11 ζ s t x y d h.bi h.cz u1 ut ez erz m n l o j;exact q0 K0 14 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l u4;exact q0 K1 12 ζ s t x y d u3 u0 h.bi h.cz ut erz m n l u2 j;exact q0 K1 0 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l j;exact q0 K1 1 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l j;exact q0 K1 13 ζ s t x y d u3 u0 h.bi h.cz ut erz m n l u2 o;rcases h.zero67plus with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;exact q0 K1 14 ζ s t x u3 u0 h.bi h.cz u7 re un ezr m n u2 o j;exact q0 K1 15 ζ s t x y d h.bi h.cz u1 ut ez erz m n l o j;exact q0 K0 14 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l u4;exact q0 K1 12 ζ s t x y d u3 u0 h.bi h.cz ut erz m n l u2 j;exact q0 K1 0 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l j;exact q0 K1 1 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l j;exact q0 K3 0 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l o
    ·rcases h.zero67 with o|o|o|⟨o,v1⟩|o|o|o;exact j0 Y0 1 l o;exact f0 Y1 0 u5 o;rcases h.zero67plus with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;exact q0 K3 1 ζ s t x y u0 h.bi h.cz u7 un ez ezr m n u2 o j;exact q0 K3 2 ζ s t x y d h.bi h.cz u1 ut ez erz m n l u2 j;exact q0 K0 5 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l u4;exact q0 K3 3 ζ s t x y d u0 h.bi h.cz ut ez erz m n l u2 j;exact q0 K0 7 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;exact q0 K0 8 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;rcases h.zero67plus with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;exact q0 K3 4 ζ s t x u3 u0 h.bi h.cz u7 re un ezr m n u2 v1 j;exact q0 K1 11 ζ s t x y d h.bi h.cz u1 ut ez erz m n l o j;exact q0 K0 14 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l u4;exact q0 K3 5 ζ s t x y d u3 u0 h.bi h.cz ut erz m n l u2 j;exact q0 K1 0 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l j;exact q0 K1 1 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l j;exact q0 K3 6 ζ s t x y d u0 h.bi h.cz ut ez erz m n l u2 o;rcases h.zero67plus with j|j|j|j|⟨j,u4⟩|j|j|j;exact j0 Y0 1 l j;exact f0 Y1 0 u5 j;exact q0 K3 7 ζ s t x y u0 h.bi h.cz u7 un ez ezr m n u2 o j;exact q0 K1 15 ζ s t x y d h.bi h.cz u1 ut ez erz m n l o j;exact q0 K0 14 ζ s t x y d u3 u0 h.bi h.cz u1 ut erz m n l u4;exact q0 K3 3 ζ s t x y d u0 h.bi h.cz ut ez erz m n l u2 j;exact q0 K0 7 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;exact q0 K0 8 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l j;exact q0 K1 4 ζ s t x y d u0 h.bi h.cz u1 ut ez erz m n l o
  ·exact q0 Ka 2 ζ s t x d u0 h.bi u9 u7 h.pay.floor re av ezr erz m n u8
  ·exact q0 Ka 3 ζ s t x y d h.bi h.cz h.pay.floor ut rb ez ezr erz az m n
  ·rcases h.vCases with v0|⟨v0,y2,y5,y3,y6,y0⟩
   ·rcases h.fix with l|⟨l,u5,v2⟩;rcases splitGap53 h.q.hp (by decide) 3 with o|o;exact FQ.f6 Kh 0 d ez kwz m o;rcases h.zeros60 with ⟨j,u4⟩|⟨j,u4⟩|⟨j,u4,v4,v7⟩|⟨j,u4,v4,v7⟩|⟨j,u4,v4,v7⟩|⟨j,u4,v4,v7⟩|⟨j,u4,v4,v7⟩;exact j0 Y0 1 l j;rcases splitGap53 (remAeps73 a) (by decide) 0 with u6|u6;rcases step53 r 8 with v5|v5;exact l0 Ke 0 ζ s t v3 h.bi h.so h.cz u9 ut m n u8 v0 l o v5;exact w0 K6 2 ζ s t v6 v3 h.bi h.cz u9 ut ay m n u8 v0 l u4 u6 v5;rcases step53 w 0 with v5|v5;exact l0 Ke 1 ζ s t v3 h.q.hK h.bi h.cz u9 ut m n u8 v0 l o v5;exact l0 Ke 2 ζ s t v6 d h.bi h.so h.cz u9 ut ez m n u8 l v5;exact q0 Ka 4 ζ s t v6 v3 h.bi h.so h.cz u9 ut m n u8 v0 l u4 v4;exact q0 Ka 4 ζ s t v6 v3 h.bi h.so h.cz u9 ut m n u8 v0 l u4 v4;exact q0 Ka 4 ζ s t v6 v3 h.bi h.so h.cz u9 ut m n u8 v0 l u4 v4;exact q0 Ka 5 ζ s t v6 d h.bi h.so h.cz ut ez m n u8 l u4 v4 v7;exact q0 Ka 6 ζ s t v6 d h.bi h.so h.cz ut ez m n u8 l u4 v4 v7;rcases h.uCases with o|⟨o,v1,y4,y7,y8⟩;rcases splitGap53 h.q.hp (by decide) 3 with j|j;exact FQ.f6 Kh 0 d ez kwz m j;exact l0 Ke 3 ζ s t v6 v3 h.bi h.so h.cz u9 m n u8 v0 l o j;rcases h.cash67 with j|⟨j,u4⟩;exact j0 Y0 0 l j;exact q0 Ka 7 ζ s t v6 h.bi h.cz u9 uk ez kwz m n u8 v0 o y4 u4
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv v0
    rcases h.neg hz with l|⟨l,u5⟩;exact l0 Ke 4 ζ s t v3 h.bi h.cz u9 u7 m n u8 v0 y3 y0 ve l;exact l0 Ke 5 ζ s t v3 h.bi h.cz u9 u7 kz m n u8 v0 y0 ve u5
  ·exact l0 Ke 6 ζ s t x v3 h.bi u9 ut uv uk ez kz kwz m n u8
  ·exact l0 Ke 7 ζ s t x v3 h.bi h.cz u9 ut uv uk ez kz kwz m n
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.pay.pos
  have x:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases costs53 cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;exact w0 K6 3 ζ h.q.hL s h.q.hi h.q.hv.2 h.bi h.cz t h.pay.floor ut uv av uk cm hg ie j m;exact w0 K6 4 ζ h.q.hL s h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz t x av cm hg ie l j m;rcases hf with m|m;exact q0 Ka 8 ζ h.q.hL s h.q.hv.2 h.bi h.so h.cz t um ut uv cm hg ie l n m;exact w0 K6 5 ζ h.q.hL s h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz t x av cm hg ie j n m;exact q0 Ka 9 ζ s h.q.hi h.bi h.cz t ut uv cm hg ie ef gr her l j n;exact w0 K6 6 ζ h.q.hL s h.q.hv.2 h.bi h.cz x h.pay.floor ut uv av cm ie gr her hw l j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pos
  have s:=h.q.hc
  have x:=h.pay.pole.1
  have d:=h.q.he.1
  have u0:=h.q.hv.1
  have u1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact FQ.f18 Ki 0 ζ s d u0 h.q.ha h.bi h.so h.cz l x av hg ie hs hL hX wax0 wax1 j;exact w0 K6 7 ζ s u1 h.bi h.so h.cz l um ut uv hg ie hk hL hX wax0 wax1 j;rcases nu with j|j;exact FQ.f18 Ki 1 ζ s d u0 h.q.ha h.bi h.so h.cz l x av hg ie hs wax0 wax1 wax2 wax3 j;exact w0 K6 8 ζ s u1 h.bi h.so h.cz l um ut uv hg ie hk wax0 wax1 wax2 wax3 j;rcases nu with j|j;exact FQ.f18 Ki 2 ζ s d u0 h.q.ha h.bi h.so h.cz l x av hg ie hs wax0 wax1 wax2 wax3 j;exact w0 K6 9 ζ s u1 h.bi h.so h.cz l um ut uv hg ie hk wax0 wax1 wax2 wax3 j;exact q0 Ka 10 ζ s h.q.hi h.bi h.so h.cz l x uk ur ie hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact FQ.f18 Ki 3 ζ d u0 h.q.hr h.q.ha h.bi h.so h.cz l x av cm ie hs lmu xmu g0x0 y j;rcases h.bucket hg with m|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩;exact j0 Y0 2 g0x0 m;exact w0 K6 10 ζ h.bi h.so h.cz l ut uv ur ue ie hk rv lmu xmu g0x0 y j n;rcases nearDiv53 nuq with o|⟨o,u2⟩;exact w0 K6 11 ζ u1 h.bi h.so h.cz l um ut uv ie hk lmu xmu y j m n o;exact w0 K6 12 ζ h.q.hi h.bi h.so h.cz l x uk ur ie hk rv xmu y m n o u2;exact w0 K6 13 ζ h.bi h.so h.cz l ut uv ur ue cm ie hk rv lmu xmu y j n
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have n:=h.q.hc
  have s:=h.q.hX
  have t:=h.q.hv.1
  have o:=h.q.hL
  have u1:=h.q.ha
  have u2:=h.pay.pos
  have u3:=h.pay.pole.1
  have u4:=h.q.he.1
  have u6:=high.w2
  have u7:=h.q.hv.2
  have u9:=h.q.he.2
  have v3:=h.pay.floor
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
   ·exact FQ.f8 Y2 0 t u7 u1 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Y2 1 t u7 u1 h.b0 h.so hg hw j wax0
   ·exact w0 K6 14 ζ n s t u1 h.so h.cz u2 u3 av hg ie la hw j wax0 wax1 wax2
   ·exact w0 K6 15 ζ n o s u4 t u1 h.bi h.so h.cz u2 u3 av hg ie j wax0 wax1
   ·exact w0 K7 0 ζ n u4 t u1 h.bi h.so h.cz u2 u3 av hg ie j wax0 wax1 wax2 wax3
   ·rcases step53 r 22 with m|m;rcases splitGap53 h.q.hp (by decide) 10 with l|l;exact FQ.f9 Kl 0 u9 t u7 u1 h.b0 h.so hg j wax0 l;exact FQ.f9 Kl 1 t u1 h.b0 h.so hg ie j wax0 m l;rcases h.vCases with l|⟨l,u5,v4,v1,v5,v2⟩;rcases h.uCases with x|⟨x,v6,v7,v9,y0⟩;rcases splitGap53 h.q.hp (by decide) 11 with v0|v0;exact w0 K7 1 ζ n o h.q.hi h.bi h.cz u2 u3 la j g0x0 wax0 wax1 wax2 m l x v0;exact q0 Ka 11 ζ n o u4 h.q.hi h.bi h.so h.cz u2 u3 g0x0 wax0 wax1 wax2 l x v0;exact w0 K7 2 ζ n o u4 h.bi h.so h.cz u2 um hg ie j wax0 wax1 wax2 l v6 v7;rcases splitGap53 h.q.hp (by decide) 11 with x|x;exact FQ.f6 Kh 1 u9 hg j wax0 u5 v1 x;exact w0 K7 3 ζ n o h.q.hi h.bi h.cz u3 v3 ie j g0x0 wax0 wax1 wax2 l u5 v2 x
   ·rcases h.mains60 high with ⟨m,d⟩|⟨m,d,u8,u0⟩|⟨m,d,u8,u0⟩|⟨m,d,u8,u0,v8⟩|⟨m,d,u8,u0,v8⟩;rcases h.cash67 with l|⟨l,u5⟩;exact j0 Y0 0 m l;exact w0 K7 4 ζ n s u4 h.q.hi h.bi h.cz v3 av ie lm j u6 g0x0 wax0 wax1 wax2 u5;rcases step53 p 53 with l|l;exact w0 K7 5 ζ n s t u7 h.bi h.cz ut j g0x0 wax0 wax1 wax2 m d u8 u0 l;rcases step53 e 0 with x|x;exact w0 K7 6 ζ n s t u1 h.bi h.cz ut ie lm j g0x0 wax0 wax1 wax2 m u0 x;exact w0 K7 7 ζ n s u7 u1 h.bi h.cz ut lm j u6 g0x0 wax0 wax1 wax2 m l x;rcases h.vCases with l|⟨l,u5,v4,v1,v5,v2⟩;exact w0 K7 8 ζ n s u9 h.bi h.cz ut lm j high.w5 g0x0 wax0 wax1 wax2 m d u0 l;exact FQ.f6 Kh 2 u9 h.q.hi u6 u8 l u5;exact w0 K7 9 ζ n s u9 t h.bi h.cz ut ie lm j g0x0 wax0 wax1 wax2 m d u0;exact w0 K7 9 ζ n s u9 t h.bi h.cz ut ie lm j g0x0 wax0 wax1 wax2 m d u0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact w0 K7 10 ζ n o s t u7 h.bi h.cz v3 ut av ie lm j u6 g0x0 wax0 wax1
    ·exact w0 K7 11 ζ n o s t u7 h.bi h.cz v3 ut av ie lm j u6 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w0 K7 12 ζ o s u4 h.bi h.so h.cz u2 u3 un av ie lm j u6 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w0 K7 13 ζ o s u4 h.bi h.so h.cz u2 u3 un av ie lm j u6 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w0 K7 14 ζ o s u4 h.bi h.so h.cz u2 u3 un av ie lm j u6 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofA3263x288

section ProofsLocalPay71PriceProofA3263x286
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Ca:List FQ.C:=[⟨[Xw,X7,X3hw,X15t,X3hx],[4,4,1,4,4]⟩,⟨[X3hy,X10t,Xek,X10u,X2lk],[1,4,-4,4,4]⟩]
private theorem Km:FQ.allOk 5 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[⟨[Xjo,X0,X1,X3,Xa,X8,Xk,X1r,Xm,X4i,X2i,X2e,X4,Xj,X18],[2,qB0,51043954111,qB9,qH5,12675609108,23778093589,8956019889,23778109589,qN0,qN0,-4643290096,qC0,qD2,qC1]⟩,⟨[Xjo,X0,X1,Xa,X8,Xk,X1r,Xm,X4i,X2i,X2e,X4,Xj,X8k,Xlh],[2,qB0,51043954111,qH5,12675609108,23778093589,8956019889,23778109589,qN0,qN0,-4643290096,qC0,qD2,qB9,qC1]⟩,⟨[Xjo,X0,X33,X1,X4a,X3,Xa,X2,Xql,X5w,X88,X2o,Xrv,Xi,Xb],[2,qB0,qC0,59999974000,32000,qB9,qH5,qB8,-1160822524,qD2,qC1,qN0,32734129478,47556251178,qC8]⟩,⟨[Xjo,X0,X33,X1,X3,Xa,X8,Xql,X5w,X88,X2o,X1j,Xel,Xo,X3z],[4,qI2,qK1,120000012000,qI3,4600881948,25351218216,14045419691,qK2,qK3,qL6,95112502356,32734161478,qL7,65468258956]⟩,⟨[Xjo,X0,X33,X1,X3,Xa,X2,X2i,Xql,X5w,X88,X65,Xb,Xrv,Xi],[2,qB0,qC0,59999974000,qB9,qH5,qB8,32000,-1160822524,qD2,qC1,qN0,qC8,32734129478,47556251178]⟩,⟨[Xjo,X0,X33,X9,X1,X3,Xa,X8,Xql,X5w,X88,X65,X1j,Xo,X290],[1,qM5,671747329,qN0,30000003000,qO6,qF5,6337804554,-580415262,268109679,642873979,8000,23778125589,qB8,16367080739]⟩,⟨[Xjo,X0,X33,X3s,X9,X1,Xa,X2,Xr,Xl,X4i,X2i,Xql,X8k,Xlh],[4,qI2,qK1,qK2,14878324876,134878272876,4600881948,25351218216,qN7,80346583832,32000,qL7,14045419691,qI3,qK3]⟩,⟨[Xjo,X0,X33,X3s,X9,X1,X3,Xa,X2,Xr,Xl,X4i,X2i,X11z,X28u],[4,qI2,qK1,qK2,14878324876,134878272876,qI3,4600881948,25351218216,qN7,80346583832,32000,qL7,14045419691,qK3]⟩]
private theorem Kf:FQ.allOk 15 Cb=true:=by decide +kernel
@[reducible] private noncomputable def Cc:List FQ.C:=[⟨[Xjo,X0,X33,X3s,X9,X5,Xg,X3,Xa,X10,Xm,Xf,X9h,X88,Xt2,Xf0],[43,339780405399,28885135147,11528716197,545025713189,1390584059390,216154782746,165861490796,34319170062,84575534215,149327208171,1014906754580,-194108924696,27643581097,8873979820,15140310879]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,X3,Xs,Xa,X2,Xl,X9h,X88,Xt2,Xb,X5o],[2,qB0,qC0,qD2,611050008299,579860813860,qB9,180037816129,qH5,qB8,627417065038,-82996198219,qC1,qB8,qC8,196404888868]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,Xg,X3,X2,Xf,X9h,X88,Xb,X2z,X72,X2c],[2,qB0,qC0,qD2,30716537983,44838469134,26700256029,qB9,qB8,57699565026,qJ6,qC1,qC8,5656840097,qF5,22815885064]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,Xd,X3,Xs,X2,Xf,X9h,X88,Xb,X4d,X3hz],[2,qB0,qC0,qD2,93790140092,90281714586,22815885064,qB9,qG0,qB8,69013245220,qJ6,qC1,qC8,qF5,13274674002]⟩,⟨[Xjo,X0,X33,X3s,X9,Xd,Xg,X3,Xs,X2,Xf,X9h,X88,Xb,X89,X4o],[100,790186989300,67174732900,26810967900,813475836280,928109399540,699171640560,385724397200,787795097160,818353636950,724851579680,-633151769700,64287397900,184573181550,10634242683,46876781667]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,Xd,X3,X2,Xf,X5a,X9h,X88,Xb,X2z,X45],[2,qB0,qC0,qD2,44236382348,29225751972,37863028198,qB9,qB8,19459487476,15047143134,qJ6,qC1,qC8,9729735738,qF5]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,Xd,Xg,X3,Xs,X2,Xf,X9h,X88,Xb,X5x],[4,qI2,qK1,qK2,57221958324,42536970732,45631770128,19459471476,qI3,qN8,32734145478,46008851480,qQ3,qK3,qM6,383406829]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,Xd,Xg,X3,Xs,X2,Xf,X9h,X88,Xb,X6x],[8,63214959144,5373978632,2144877432,145116462968,146419034104,91263540256,38918942952,30857951776,qN8,qL7,122690249280,-50652141576,5142991832,qN7,383406829]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,Xg,X3,Xs,X2,Xl,X9h,X88,Xt2,Xb,X2v],[6,qD3,qC2,qC3,165782577548,98311806708,86700239564,qB3,97768745395,qG1,240980560242,-49491303052,qC4,5751098435,qE5,qC7]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,X3,X2,Xl,Xf,X5a,X9h,X88,Xb,X2z,X73],[2,qB0,qC0,qD2,30339488631,29225751972,qB9,qB8,37863028198,19459487476,15047143134,qJ6,qC1,qC8,9729735738,qF5]⟩,⟨[Xjo,X0,X33,X3s,Xd,X3,Xs,Xa,X2,Xl,X9h,X88,Xt2,Xb,X2t,X54],[19350,152901182429550,12998310816150,5187922288650,483147866739435,74637670858200,536292249048705,1143240870140,158351428749825,62113854107855,-137211274352660,12439611493650,10206305633205,35714910629925,6299013241648,4257749535007]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,Xd,Xg,X3,Xs,X2,Xf,X9h,X88,Xb,X57],[2,qB0,qC0,qD2,24776910872,21268485366,22815885064,9729735738,qB9,qG0,qB8,23004425740,qJ6,qC1,qC8,qF5]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,Xd,Xg,X3,X2,Xf,X9h,X88,Xb,X2t,X4m],[22,173841137646,14778441238,5898412938,462332399947,383482002336,216468121094,107027093118,84859367384,180037800129,345066322100,-139293389334,14143227538,40606099941,qC7,9201763896]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,Xd,Xg,X3,Xs,X2,Xf,X9h,X88,Xb,X4u],[4,qI2,qK1,qK2,57221958324,42536970732,45631770128,19459471476,qI3,qN8,32734145478,46008851480,qQ3,qK3,qM6,383406829]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,Xd,Xg,X3,Xs,X2,Xf,X9h,X88,Xb,X59],[8,63214959144,5373978632,2144877432,145116462968,146419034104,91263540256,38918942952,30857951776,qN8,qL7,122690249280,-50652141576,5142991832,qN7,383406829]⟩,⟨[Xjo,X0,X33,X3s,X9,X3,Xs,X2,Xl,Xf,X9h,X88,Xt2,Xb,X2y,X54],[8,63214959144,5373978632,2144877432,179975990649,30857951776,217467553934,qL7,193429770268,15424559412,-55517200148,5142991832,2432529286,qN7,2898187729,1702694219]⟩]
private theorem K2:FQ.allOk 16 Cc=true:=by decide +kernel
@[reducible] private noncomputable def Cd:List FQ.C:=[⟨[Xjo,X0,X33,X3s,X9,X5,Xd,Xg,X3,X2,Xf,X9h,X88,Xb,X2y,X4m],[20,qQ4,13434946580,5362193580,437555489075,442728951060,228158850640,97297357380,77144879440,163670727390,345066306100,-126630353940,12857479580,36914636310,qC7,8051543409]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,Xg,X1i,X3,Xa,X27,Xm,Xf,X9h,X88,Xf0],[86,679560810798,57770270294,23057432394,1343778029023,3119470255640,178582962847,169151068430,331722981592,50890380484,17747959640,552381018987,2029813509160,-388217849392,55287162194,30280621758]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,X3,X17,Xl,Xm,Xf,X5a,X9h,X88,X2q,Xf0],[1,qM5,671747329,268109679,49004879889,68954208243,qO6,3116334471,31830152114,4864867869,25586222990,5751102435,-6761818572,642873979,266040078,352100253]⟩,⟨[Xjo,X0,X33,X3s,X9,Xg,X3,Xs,X2,Xl,Xm,X9h,X88,X2q,Xb,X5o],[2,qB0,qC0,qD2,17788211803,8861757551,qB9,34506630610,15499094552,45820294804,867978187,-20331175974,qC1,766813658,2823485444,46008835480]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,Xd,X3,Xs,X2,Xf,X9h,X88,Xb,X4d,X291],[2,qB0,qC0,qD2,80515466090,90281714586,22815885064,qB9,qG0,qB8,69013245220,qJ6,qC1,qC8,qF5,13274674002]⟩,⟨[Xjo,X0,X33,X3s,X9,X3,Xa,X27,X2,Xl,Xf,X9h,X88,Xb,X4d,X292],[832,6574355750976,558893777728,223067252928,11178903755808,3209226984704,311646190116,537781045890,6808702259424,1498831617788,9680065482020,-2096248635654,534871150528,1535648870496,53778104589,10390718243508]⟩,⟨[Xjo,X0,X33,X3s,X9,Xg,X3,Xs,X2,Xl,Xf,X9h,X88,Xb,X89,X4o],[100,790186989300,67174732900,26810967900,1741585235820,699171640560,385724397200,787795097160,818353636950,928109399540,724851579680,-633151769700,64287397900,184573181550,10634242683,46876781667]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,Xg,X3,Xs,X2,Xl,Xf,X9h,X88,Xb,X5x],[4,qI2,qK1,qK2,102853728452,42536970732,19459471476,qI3,qN8,32734145478,45631770128,46008851480,qQ3,qK3,qM6,383406829]⟩,⟨[Xjo,X0,X33,X3s,X9,Xg,X3,Xs,X8,X2,Xl,Xm,X9h,X88,X2q,X2v],[18,142233658074,12091451922,4825974222,33569608657,79755817959,69430391496,172533169050,112615137444,1465344528,136329640356,145838310123,-102465121676,11571731622,2300439374,6901325322]⟩,⟨[Xjo,X0,X33,X3s,X9,Xd,X3,Xs,X2,Xf,X9h,X88,X2q,Xb,X2t,X54],[460,3634860150780,309003771340,123330452340,2516780218670,5592377147600,1774332227120,7717686412380,3764426729970,3791699921540,-2704574685830,295722030340,41584690958,849036635130,90281714586,111891960987]⟩,⟨[Xjo,X0,X33,X3s,X9,X3,Xs,X2,Xl,Xf,X9h,X88,X2q,Xb,X2y,X54],[180,1422336580740,120914519220,48259742220,3268009756475,694303914960,3451746361560,1473036546510,2345333170080,1405202826180,-1091022599740,115717316220,9730117144,332231726790,45140857293,43783810821]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,Xg,X1i,Xa,X8,X27,Xm,Xf,X9h,X8k,Xlh],[86,679560810798,57770270294,23057432394,76217118223,802650590900,463784167777,59999990000,38918971882,545051191644,59999990000,703784127777,720000568000,-169915692532,331722981592,55287162194]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,X3,Xa,X17,X2,Xl,Xf,X5a,X1jh,Xlh,Xt2],[2,qB0,qC0,qD2,791087824428,923569373379,qB9,qH5,qM6,12675609108,643784137777,163670743390,qB8,33894976002,qC1,qB8]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,X1i,X3,X27,X10,Xl,Xm,Xf,X1jh,Xlh,Xf0],[1,qM5,671747329,268109679,48472799733,75532802356,2364989258,qO6,798120234,193632241,25445190242,6132586743,30703465988,5697658260,642873979,352100253]⟩,⟨[Xjo,X0,X33,X3s,X9,X5,X1i,X3,X2,X10,Xl,Xf,X5a,X1jh,Xlh,X2q],[2,qB0,qC0,qD2,61156599964,77695547206,2403892115,qB9,12675609108,2460975754,57322499674,32734161478,6637337001,8828967104,qC1,766813658]⟩,⟨[Xjo,X0,X33,Xc,X1,X3,Xa,X10,X1w,Xql,X5w,X88,Xrv,Xi,X2d,Xf0],[85,671658940905,57098522965,245505291085,1567975690660,327865737620,81401676656,81835323695,982024564340,32500196425,22789322715,54644288215,1063859888035,1939305351370,244106221788,16367064739]⟩]
private theorem K5:FQ.allOk 16 Cd=true:=by decide +kernel
@[reducible] private noncomputable def Ce:List FQ.C:=[⟨[Xjo,X0,X33,Xc,X1,X3,Xk,X10,X2i,Xql,X5w,X88,X65,Xi,Xf0,X26],[28,221252357004,18808925212,297246944512,472626642220,108002831216,346876304208,161030868180,1746525206132,98317937837,7507071012,18000471412,1932370642160,504756648312,3473845212,28732328424]⟩,⟨[Xkb,X5w,X74,X1,Xd,X7,Xe,X4,Xa,X2,Xr,Xij,X8k,Xh,Xmo,Xfd,X2g],[3,qG2,qI4,101158712657,19361133091,8000,8000,qF2,qC7,qG3,qE5,qI5,82504796014,40898820783,1741241786,qG4,qB4]⟩,⟨[Xkb,X74,X1,Xd,X7,Xe,X4,Xa,X2,Xr,Xij,X8k,Xh,Xvf,Xj,Xfd,X2g],[3,qI4,101158712657,19361133091,8000,8000,qF2,qC7,qG3,qE5,qI5,82504796014,40898820783,-1741241786,qG2,qG4,qB4]⟩,⟨[Xkb,X0,X1,Xg,X6k,X4,Xa,X8,X30,X1r,Xh,Xv,Xc1,X1n6,X1sa,X1xm],[6,qD3,243131949333,18665670233,8000,qB3,qD9,qF3,18665662233,60871111968,142668753534,qH2,78806532198,qC2,qC3,qC4]⟩,⟨[Xkb,X0,X5w,X1,X7,Xe,X4,Xa,X8,Xc1,Xgz,X18,Xp3,Xzj,Xi,Xo,X124],[3,qI5,qG2,89999985000,8000,8000,qF2,qC7,qG3,39403266099,-1741241786,qI4,qG4,90000047000,71334344767,qG1,40898820783]⟩,⟨[Xkb,X0,X5w,X9,X1,X7,Xe,X4,Xa,X8,Xc1,Xgz,X18,Xp3,Xi,Xo,Xyd],[3,qI5,qG2,90000047000,89999985000,8000,8000,qF2,qC7,qG3,39403266099,-1741241786,qI4,qG4,71334344767,qG1,qB4]⟩]
private theorem Kg:FQ.allOk 16 Ce=true:=by decide +kernel
@[reducible] private noncomputable def Cf:List FQ.C:=[⟨[Xjo,X0,X33,X3s,X9,X5,X3,Xa,X2,Xnd,Xf,X9h,X88,Xb,X4d,X3i0,X3i1],[62,489915933366,41648334398,16622800098,2285241932182,1525756705482,239149126264,11313680194,507379254909,299999950000,1800000196000,-335985696244,39858186698,114435372561,29999995000,299999950000,414758609818]⟩,⟨[Xjo,X0,X33,X3s,X9,X3,Xs,Xa,X17y,X2,Xf,X9h,X88,Xt2,Xb,X4d,X3i2],[808,6384710873544,542771841832,216632620632,5891386348097,3116653129376,1409237443427,617411028848,3342027960263,6612297386556,11166198361196,-2330007514562,519442175032,150598179813,1491351306924,155983562324,3342027960263]⟩,⟨[Xkb,X5w,X74,X1,Xd,X4,Xa,X8,X1g,X2,Xq,X1w,Xij,X8k,Xh,X1n7,X2g],[2,qC0,qD2,28389034740,17968717608,qB9,1139614450,5014743299,1160826524,7660865809,1160826524,13929934288,qB0,45716574484,28426707046,qC1,28090839382]⟩,⟨[Xkb,X5w,X74,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,Xij,X8k,Xh,Xb3,X1n7,X6j],[10,qO7,qO8,127687309066,210439591110,qE6,qE6,qN9,qG0,qO0,130936629912,qL6,qO1,144079383468,8642093544,qG5,qO9,qL6]⟩,⟨[Xkb,X5w,X74,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,Xij,X8k,Xh,X1ji,Xfd,X6j],[10,qO7,qO8,127687309066,210439591110,qE6,qE6,qN9,qG0,qO0,130936629912,qL6,qO1,144079383468,8642093544,qG5,qO9,qL6]⟩,⟨[Xkb,X74,X9,X1,X7,X4,Xa,X8,Xk,Xq,Xij,X8k,Xh,Xjn,Xvf,Xj,Xfd,X6j],[14,3753535506,152574890710,360083782510,qE6,54001415608,16103086818,88729263756,163670775390,130936597912,110626178502,188617465864,71020450422,qE6,8241275071,9404462606,9000235706,130936597912]⟩,⟨[Xkb,X5w,X74,Xc,X1,X4,X1g,X2,Xr,Xq,Xij,Xh,X46,X1a9,X4r,X1sb,Xfd],[1,671747329,268109679,1070303533,16730270835,qO6,qF5,6337804554,240802170,qF5,qM5,22387102932,5232552140,6533638651,13802653844,2880856236,642873979]⟩,⟨[Xkb,X0,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X8k,Xh,Xv,Xj,Xe5,X120,Xp3,X3m],[6,qD3,202317425314,38722266182,qN0,qN0,qB3,qD9,qF3,22148781786,117598372670,81797641566,qH2,qC2,qC3,qB4,qC4,qB4]⟩,⟨[Xkb,X0,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X8k,Xh,Xv,X121,Xoq,X18,X13t,X3m],[6,qD3,202317425314,38722266182,qN0,qN0,qB3,qD9,qF3,22148781786,117598372670,81797641566,qH2,qB4,qC2,qC3,qC4,qB4]⟩,⟨[Xkb,X0,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X8k,Xh,Xv,Xye,Xoq,Xyf,X1n8,X3m],[6,qD3,202317425314,38722266182,qN0,qN0,qB3,qD9,qF3,22148781786,117598372670,81797641566,qH2,qB4,qC2,qC3,qC4,qB4]⟩,⟨[Xkb,X9,X1,X7,Xe,X4,Xa,X2,X30,Xh,Xv,X3o,X13u,Xyg,X1ab,X122,X3m,X1s],[6,59970555930,164045405151,qN0,qN0,qB3,qD9,qF3,qE5,21827085636,qH2,60420801949,qC2,qC3,22019206344,qC4,13353629796,-47411219358]⟩,⟨[Xkb,X1,X4,Xa,X8,X2,Xr,Xh,Xv,X1d,X13u,Xyg,X122,X3m,Xzi,X2n,X1xo],[6,163595159132,qB3,qD9,19361133091,18665694233,60871047968,81797641566,-13929966288,qN0,qC2,qC3,qC4,qB4,-6215466558,qB0,35747596421]⟩,⟨[Xkb,X1,Xg,X6k,X4,Xa,X8,X30,X1r,Xh,Xv,Xyg,X122,Xzi,X2n,X4j,X76],[6,243131949333,18665670233,8000,qB3,qD9,qF3,18665662233,60871111968,142668753534,qH2,qC3,qC4,-6215466558,qB0,qC2,9323145822]⟩,⟨[Xkb,X9,X1,X7,Xe,X4,Xa,X2,X30,Xij,Xh,Xv,X3o,X13u,Xyg,X122,X3m,X123],[6,59970555930,164045405151,qN0,qN0,qB3,qD9,qF3,qE5,25392013014,21827085636,qH2,60420801949,qC2,qC3,qC4,13353629796,22019206344]⟩,⟨[Xkb,X0,X74,X5,X7,Xe,X4,Xa,X2,Xq,X8k,Xh,X39,X7k,Xn,Xvf,Xj,Xfd],[6,qD3,qC3,380926595598,172617120738,1914652306,qB3,qD9,qF3,qM6,106661790758,167148875782,85351234216,169063450088,-92734161478,40150451689,qC2,qC4]⟩,⟨[Xkb,X0,X5w,X74,X9,X1,X12,X7,X4,Xa,X2,Xq,X8k,Xh,X39,Xn,Xuo,X13t],[10,qO1,qO7,qO8,74523912880,263602987296,53163396186,qG6,qN9,qG0,qO0,12304878770,65060684538,94539667208,qE6,-98202452434,qG5,qO9]⟩]
private theorem K8:FQ.allOk 17 Cf=true:=by decide +kernel
@[reducible] private noncomputable def Cg:List FQ.C:=[⟨[Xkb,X0,X9,X1,X12,X7,X4,Xa,X2,Xq,X8k,Xh,X39,Xn,X13v,Xj,Xe5,X28w],[10,qO1,74523912880,263602987296,53163396186,qG6,qN9,qG0,qO0,12304878770,65060684538,94539667208,qE6,-98202452434,qG5,qO7,qO8,qO9]⟩,⟨[Xkb,X0,X5w,X9,X1,X7,Xe,X4,Xa,X17,X8k,Xn,Xgz,X18,Xp3,Xi,X2d,X7m],[10,qO1,qO7,136329402610,201797497566,qE6,qE6,qN9,qG0,163670727390,65060684538,-98202452434,qG5,qO8,qO9,106844545978,qO0,qL6]⟩,⟨[Xkb,X0,X5w,X1,X4,X8,X1g,Xh,Xn,Xc1,Xgz,X18,Xp3,X1j,X75,Xo,Xyd],[1,qM5,671747329,48497827130,qO6,6337804554,qF5,54154659227,13802653844,40739729721,-2880856236,268109679,642873979,-30376533638,12652433357,qB8,39371498479]⟩,⟨[Xkb,X0,X74,X9,X1,X4,Xq,Xh,X15,Xn,Xu,Xc1,Xfe,Xj,Xfd,Xb4,X28],[21,165939267753,5630303259,520829578157,630875242650,81002123412,34054075083,329070261954,442834943495,1415223906537,34054075083,1334930901787,-253735022772,14106693909,13500353559,2605383909,21549246318]⟩,⟨[Xkb,X0,X74,X5,X12,X4,X2,X8k,Xn,Xu,Xfe,Xj,Xfd,Xb,X5p,X180,X1jj],[2,qB0,qD2,24443828822,59999990000,qB9,qB8,45731151934,-35999998000,12000022000,-1160830524,qC0,qC1,qC8,23999992000,75265864522,qH5]⟩,⟨[Xkb,X0,X74,X1,X4,X2,Xh,Xn,Xc1,Xfe,Xj,Xfd,Xb,X6c,X5p,X3u,Xzl],[4,qI2,qK2,102653041071,qI3,32734145478,89832184897,57511040350,167559768832,qQ3,qK1,qK3,qM6,29226313151,5280317459,qH5,53966102086]⟩,⟨[Xkb,X0,X74,Xc,X4,X2,X15,Xn,Xc1,Xfe,Xj,Xfd,Xb,X34,X6b,Xi,X5b],[12,94822438716,3217316148,110308340137,46286927664,98202436434,147756226178,414079471320,394747102324,-75978212364,8060967948,7714487748,22148781786,48535644189,qD9,471899609697,39824022006]⟩,⟨[Xkb,X0,X74,X1,X4,X2,Xn,Xc1,Xfe,Xj,Xfd,Xb,X34,Xi,Xmz,X5p,Xxf],[18,142233658074,4825974222,111325999130,69430391496,147303654651,177850528446,592120653486,-113967318546,12091451922,11571731622,33223172679,239283635482,431060905210,161898306258,236228990874,10351984383]⟩,⟨[Xkb,X0,X74,Xc,X4,X2,X15,Xn,Xc1,Xfe,Xj,Xfd,Xb,X34,Xi,X8a,X1d1],[6,qD3,qC3,31923490565,qB3,qG1,67240776088,167215713654,144274855154,-37989106182,qC2,qC4,qE5,14311816593,225993799347,qC7,39824022006]⟩,⟨[Xkb,X0,X74,X4,X2,Xn,X2u,Xc1,Xfe,Xj,Xfd,Xb,X34,Xi,X8a,X3i3,X25],[6,qD3,qC3,qB3,qG1,-34506614610,50430582066,211515631242,-37989106182,qC2,qC4,qE5,14877449086,226559431840,qC7,10606560060,49299317080]⟩,⟨[Xkb,X0,X74,X9,X5,X4,X2,Xh,X15,Xn,Xc1,Xfe,Xj,Xfd,Xb,X55,X56],[6,qD3,qC3,130144520206,260210232966,qB3,qG1,402878986500,145983741046,443268630534,381408829082,-72495720792,qC2,qC4,qE5,29189207214,qD9]⟩,⟨[Xkb,X0,X5w,X74,Xc,X5,X4,X1g,Xq,Xh,X15,Xn,Xu,Xc1,Xzk,Xfd,Xb4],[3,qI5,qG2,qI4,3190006201,55246865100,qF2,2394360702,12846070209,81505776438,29741084957,84053049159,8057348805,88545024589,17092974780,qG4,1056300759]⟩,⟨[Xkb,X0,X5w,X74,X9,X5,X4,X2,Xh,Xn,Xu,Xc1,Xzk,Xfd,Xb,X6c,X3u],[6,qD3,qC2,qC3,38126881246,92089520258,qB3,qG1,18893865448,59283509482,53966102086,197373551162,37989106182,qC4,qE5,24776894872,qC7]⟩,⟨[Xkb,X0,X5w,X74,Xc,X4,X8,Xk,Xr,Xh,Xn,Xu,X2u,Xc1,Xzk,Xfd,X6b],[6,qD3,qC2,qC3,30886347974,qB3,qF3,16747730968,114950167402,68447655192,-34506614610,7071040040,46895062046,197373551162,37989106182,qC4,qC7]⟩,⟨[Xkb,X0,X5w,X74,X9,X5,X4,X2,Xh,X15,Xn,Xc1,Xzk,Xfd,Xb,X55,X56],[6,qD3,qC2,qC3,130144520206,260210232966,qB3,qG1,402878986500,145983741046,443268630534,381408829082,72495720792,qC4,qE5,29189207214,qD9]⟩,⟨[Xkb,X0,X5w,X74,Xc,X5,X4,X1g,X2,Xq,Xh,X15,Xn,Xu,Xc1,Xfd,X17z],[3,qI5,qG2,qI4,11992512526,130244218989,qF2,qC7,qG3,qC8,58619259993,2277265223,6590993499,34816968033,43476192205,qG4,8642568708]⟩]
private theorem K4:FQ.allOk 17 Cg=true:=by decide +kernel
@[reducible] private noncomputable def Ch:List FQ.C:=[⟨[Xkb,X5w,X74,X9,X1,X12,X7,X4,Xa,X2,Xq,Xh,X39,Xn,Xu,X1sc,X1s,X1cz],[3,qG2,qI4,32920109983,76968308965,13836431632,6964983144,qF2,qC7,qG3,qC8,11461202372,3482491572,-21010386835,qG5,-26323117250,-23705609679,qG4]⟩,⟨[Xkb,X5w,X74,X9,X1,X12,X7,X4,Xa,X2,Xq,Xh,X39,Xn,Xu,Xzi,X2n,X1cz],[3,qG2,qI4,32920109983,76968308965,13836431632,6964983144,qF2,qC7,qG3,qC8,11461202372,3482491572,-21010386835,qG5,-18421247357,qM5,qG4]⟩,⟨[Xkb,X5w,X74,X9,X1,X12,X7,Xe,X4,Xa,X2,Xq,Xh,Xn,Xu,X13w,X123,X1cz],[3,qG2,qI4,29437618411,80450800537,17318923204,3482491572,3482491572,qF2,qC7,qG3,qC8,11461202372,-21010386835,qG5,2617507571,qI5,qG4]⟩]
private theorem Kk:FQ.allOk 17 Ch=true:=by decide +kernel
@[reducible] private noncomputable def Ci:List FQ.C:=[⟨[Xkb,X0,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X8k,Xh,Xv,Xj,Xe5,X1xq,Xp3,X3n],[20,qQ4,255374618132,420879182220,qG6,qG6,77144879440,23004409740,126756091080,261873259824,196404904868,130121369076,17284187088,84503488952,13434946580,5362193580,qB4,12857479580,qB4]⟩,⟨[Xkb,X0,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X8k,Xh,Xv,X1xr,Xoq,X18,X13t,X3n],[20,qQ4,255374618132,420879182220,qG6,qG6,77144879440,23004409740,126756091080,261873259824,196404904868,130121369076,17284187088,84503488952,qB4,13434946580,5362193580,12857479580,qB4]⟩,⟨[Xkb,X0,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X8k,Xh,Xv,X1sd,Xoq,Xyf,X1n8,X3n],[20,qQ4,255374618132,420879182220,qG6,qG6,77144879440,23004409740,126756091080,261873259824,196404904868,130121369076,17284187088,84503488952,qB4,13434946580,5362193580,12857479580,qB4]⟩,⟨[Xkb,X9,X1,X12,X7,Xe,X4,Xa,X2,Xq,X30,Xij,Xh,X1d,X1xs,X1xt,X1ab,X2lj,X3n],[9,17418603515,281388654367,78225641677,10447474716,10447474716,34715195748,10351984383,57040240986,1896137099,13767380691,71116829037,105277858834,16259808876,6045725961,2412987111,113150588292,5785865811,20030444694]⟩]
private theorem Kj:FQ.allOk 18 Ci=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofA3263x286:Rules53 .a 32 ⟨30000003000,30000003000,-23778125589,2321661048,14045419691,-16367064739,2321653048,0,7901869893,30000005000,1150220487,6337804554,-13134422033,3857243972,671747329,268109679,642873979⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hX
  have y:=h.q.he.1
  have o:=h.q.hv.1
  have d:=h.q.hr
  have u0:=h.limit
  have u3:=h.q.hv.2
  have u7:=h.pay.pos
  have v0:=h.q.hi
  have v3:=h.pay.pole.1
  have v5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,n,u8,v4⟩|⟨l,n,u8,v4,v7⟩|⟨l,n⟩|⟨l,n,u8⟩|⟨l,n⟩|⟨l,n,u8⟩|⟨l,n,u8⟩|⟨l,n⟩
  ·exact l0 Kf 0 ζ s v0 h.cz u7 v3 un ue ezr kz kwz l n u8 v4
  ·exact l0 Kf 1 ζ s v0 u7 v3 un ue ezr kz kwz l n u8 v4 v7
  ·rcases h.noGPay with u1|⟨u1,v2⟩|u1;rcases h.zeros60 with ⟨m,u2⟩|⟨m,u2⟩|⟨m,u2,u5,u4⟩|⟨m,u2,u5,u4⟩|⟨m,u2,u5,u4⟩|⟨m,u2,u5,u4⟩|⟨m,u2,u5,u4⟩;exact q0 K2 0 ζ s t x y o d h.cz u7 av ezr erz l n u1 u2;exact q0 K2 1 ζ s t x y o h.cz u0 u7 ut ez l n u1 m u2;rcases h.zero67plus with j|j|j|j|⟨j,u9⟩|j|j|j;exact j0 Y3 0 m j;exact f0 Y4 0 u2 j;exact q0 K2 2 ζ s t x y o d h.cz ut erz l n m u5 u4 j;rcases splitGap53 (remAeps73 a) (by decide) 5 with u6|u6;rcases step53 r 4 with v1|v1;exact q0 K2 3 ζ s t x y o u3 h.cz u0 ut erz l n m j v1;exact w0 K8 0 ζ s t x y o h.cz u7 ut ay erz l n m j u6 v1;exact w0 K8 1 ζ s t x y h.cz u0 u7 h.oddLimit ut erz l n u1 m j u6;exact q0 K2 4 ζ s t x y u3 d h.cz u0 ut erz l n m j u9;exact q0 K2 5 ζ s t x y o u3 h.cz ut erz az l n m u5 j;exact q0 K2 6 ζ s t x y o u3 d h.cz u0 ut erz l n m j;exact q0 K2 7 ζ s t x y o u3 d h.cz u0 ut erz l n m j;exact q0 K2 8 ζ s t x y o d h.cz u0 ut ez l n u1 m u4;exact q0 K2 9 ζ s t x y o h.cz ut ez erz az l n m u5 u4;rcases h.zero67 with j|j|j|⟨j,u9⟩|j|j|j;exact j0 Y3 0 m j;exact f0 Y4 0 u2 j;exact q0 K2 10 ζ s t x u3 h.cz u0 u7 ut ez l n u1 m u4 j;exact q0 K2 11 ζ s t x y o u3 d h.cz u0 ut erz l n m u9;exact q0 K2 12 ζ s t x y o u3 d h.cz ut erz l n m u4 j;exact q0 K2 13 ζ s t x y o u3 d h.cz u0 ut erz l n m j;exact q0 K2 14 ζ s t x y o u3 d h.cz u0 ut erz l n m j;rcases h.zero67 with j|j|j|⟨j,u9⟩|j|j|j;exact j0 Y3 0 m j;exact f0 Y4 0 u2 j;exact q0 K2 15 ζ s t x y h.cz u0 ut ez erz l n u1 m u4 j;exact q0 K2 11 ζ s t x y o u3 d h.cz u0 ut erz l n m u9;exact q0 K5 0 ζ s t x y o u3 d h.cz ut erz l n m u4 j;exact q0 K2 13 ζ s t x y o u3 d h.cz u0 ut erz l n m j;exact q0 K2 14 ζ s t x y o u3 d h.cz u0 ut erz l n m j;exact q0 K5 1 ζ s t x y o d h.q.ha h.cz u7 v5 ezr erz l n v2;rcases h.zeros60 with ⟨m,u2⟩|⟨m,u2⟩|⟨m,u2,u5,u4⟩|⟨m,u2,u5,u4⟩|⟨m,u2,u5,u4⟩|⟨m,u2,u5,u4⟩|⟨m,u2,u5,u4⟩;exact q0 K5 2 ζ s t x y o h.cz um ez ezr erz az l n u1 u2;exact q0 K5 3 ζ s t x y d h.cz u0 ut ez ezr l n u1 m u2;rcases h.zero67plus with j|j|j|j|⟨j,u9⟩|j|j|j;exact j0 Y3 0 m j;exact f0 Y4 0 u2 j;exact q0 K2 2 ζ s t x y o d h.cz ut erz l n m u5 u4 j;rcases splitGap53 h.q.hp (by decide) 2 with u6|u6;exact q0 K5 4 ζ s t x y o u3 h.cz u0 ut erz l n m j u6;exact q0 K5 5 ζ s t x y h.cz u7 v5 ut ez erz l n m j u6;exact q0 K5 6 ζ s t x y d h.cz u0 ut ez erz l n m j u9;exact q0 K2 5 ζ s t x y o u3 h.cz ut erz az l n m u5 j;exact q0 K5 7 ζ s t x y o d h.cz u0 ut ez erz l n m j;exact q0 K2 7 ζ s t x y o u3 d h.cz u0 ut erz l n m j;exact q0 K5 8 ζ s t x y d h.cz u0 v3 ut ez ezr l n u1 u4;exact q0 K2 9 ζ s t x y o h.cz ut ez erz az l n m u5 u4;rcases h.zero67 with j|j|j|⟨j,u9⟩|j|j|j;exact j0 Y3 0 m j;exact f0 Y4 0 u2 j;exact q0 K5 9 ζ s t x y u3 h.cz u0 ut erz l n u1 m u4 j;exact q0 K2 11 ζ s t x y o u3 d h.cz u0 ut erz l n m u9;exact q0 K2 12 ζ s t x y o u3 d h.cz ut erz l n m u4 j;exact q0 K2 13 ζ s t x y o u3 d h.cz u0 ut erz l n m j;exact q0 K2 14 ζ s t x y o u3 d h.cz u0 ut erz l n m j;rcases h.zero67 with j|j|j|⟨j,u9⟩|j|j|j;exact j0 Y3 0 m j;exact f0 Y4 0 u2 j;exact q0 K5 10 ζ s t x y h.cz u0 ut ez erz l n u1 m u4 j;exact q0 K2 11 ζ s t x y o u3 d h.cz u0 ut erz l n m u9;exact q0 K5 0 ζ s t x y o u3 d h.cz ut erz l n m u4 j;exact q0 K2 13 ζ s t x y o u3 d h.cz u0 ut erz l n m j;exact q0 K2 14 ζ s t x y o u3 d h.cz u0 ut erz l n m j
  ·exact q0 K5 11 ζ s t x y o d h.q.ha u7 v3 v5 ezr erz l n u8
  ·rcases h.noGPay with u1|⟨u1,v2⟩|u1;exact q0 K5 12 ζ s t x y o h.cz u7 um ut ez erz az l n u1;exact q0 K5 13 ζ s t x y o h.q.ha h.cz v5 av ez ezr erz l n v2;exact q0 K5 14 ζ s t x y o h.q.ha h.cz ut av ez erz az l n u1
  ·rcases h.neg hz with u1|⟨u1,v2⟩
   ·rcases splitGap53 h.q.hp (by decide) 3 with m|m
    ·exact FQ.f6 Kh 0 o ez kwz l m
    ·rcases h.vCases with j|⟨j,u9,y2,v8,y3,v9⟩
     ·rcases h.fix with u6|⟨u6,y0,v6⟩;exact l0 Kf 2 ζ s t v0 h.q.hK h.cz u7 ut l n u8 u1 m j u6;exact q0 K5 15 ζ s t h.q.he.2 v0 h.cz u7 av uk l n u8 m j u6 v6
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
      exact l0 Kf 3 ζ s t v0 h.cz u7 v3 l n u8 u1 j v8 v9 ve
   ·rcases h.fix with m|⟨m,u2,u5⟩
    ·rcases splitGap53 h.q.hp (by decide) 3 with j|j
     ·exact FQ.f5 Km 0 h.q.he.2 o l v2 j
     ·rcases h.vCases with u6|⟨u6,y0,v6,y4,y5,y1⟩
      ·exact l0 Kf 4 ζ s t v0 h.cz u7 ut kwz l n u8 u1 m j u6
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u6
       rcases splitGap53 h.q.hp (by decide) 4 with v1|v1;exact FQ.f5 Km 1 l v2 u6 ve v1;exact l0 Kf 5 ζ s t y v0 h.cz u7 v3 l n u8 u1 u6 y1 v1
    ·rcases h.cash67 with j|⟨j,u9⟩;exact j0 Y3 1 m j;exact q0 Kg 0 ζ s t h.q.he.2 v0 h.cz un av kwz l n u8 u1 u2 u5 u9
  ·exact l0 Kf 6 ζ s t x y v0 u7 ut uv ez kz kwz l n u8
  ·exact l0 Kf 7 ζ s t x y v0 h.cz u7 ut uv ez kz kwz l n
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.q.hi
  have x:=h.pay.pos
  have y:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases costs53 cost hp with ⟨m,l⟩|⟨m,l,n⟩|⟨m,l,n⟩|⟨m,l⟩;rcases hf with j|j;exact w0 K8 2 ζ h.q.hL s t h.q.hv.2 h.cz x y h.pay.floor ut av uk cm hg ie l j;exact w0 K8 3 ζ h.q.hL s h.q.he.1 t h.b0 h.so h.cz x y un av cm hg ie m l j;rcases hf with j|j;exact q0 Kg 1 ζ h.q.hL s t h.q.hv.2 h.b0 h.so h.cz x ut uv cm hg ie m n j;exact w0 K8 4 ζ h.q.hL s h.q.he.1 t h.b0 h.so h.cz x y un av cm hg ie l n j;rcases hf with j|j;exact q0 Kg 2 ζ s t h.q.hv.2 h.b0 h.so h.cz x ut uv cm hg ie m l n j;exact w0 K8 5 ζ s h.q.he.1 t h.b0 h.cz x y un av cm hg ie ef m l n j;exact w0 K8 6 ζ h.q.hL s h.q.he.2 t h.cz h.pay.floor ut uv av cm ie gr her hw m l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have x:=h.q.hc
  have o:=h.q.he.1
  have d:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact FQ.f18 Kj 0 ζ x o l h.b0 h.so h.cz m d un av hg ie hk hL hX wax0 wax1 j;exact w0 K8 7 ζ x l h.q.hv.2 h.b0 h.so h.cz m ut uv hg ie hk hL hX wax0 wax1 j;rcases nu with j|j;exact FQ.f18 Kj 1 ζ x o l h.b0 h.so h.cz m d un av hg ie hk wax0 wax1 wax2 wax3 j;exact w0 K8 8 ζ x l h.q.hv.2 h.b0 h.so h.cz m ut uv hg ie hk wax0 wax1 wax2 wax3 j;rcases nu with j|j;exact FQ.f18 Kj 2 ζ x o l h.b0 h.so h.cz m d un av hg ie hk wax0 wax1 wax2 wax3 j;exact w0 K8 9 ζ x l h.q.hv.2 h.b0 h.so h.cz m ut uv hg ie hk wax0 wax1 wax2 wax3 j;exact q0 Kg 3 ζ x l h.q.hr h.q.hs h.cz m d ur ue ie hk g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact FQ.f18 Kj 3 ζ o l h.q.ha h.b0 h.so h.cz m ut av ur cm ie hs lmu xmu g0x0 y j;rcases h.bucket hg with n|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩;exact j0 Y3 2 g0x0 n;exact w0 K8 10 ζ o l h.b0 h.so h.cz m ut ur ie hk rv lmu xmu g0x0 y j s;rcases nearDiv53 nuq with u0|⟨u0,u1⟩;exact w0 K8 11 ζ l h.cz m d ut uv ie hk hs lmu xmu y j n s u0;exact w0 K8 12 ζ l h.q.hr h.q.hs h.cz m d ur ue ie hk xmu y n s u0 u1;exact w0 K8 13 ζ o l h.b0 h.so h.cz m ut ur cm ie hk rv lmu xmu y j s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have s:=h.q.hc
  have t:=h.q.hX
  have d:=h.q.hv.1
  have u0:=h.q.hL
  have u1:=h.q.he.1
  have u2:=h.q.hi
  have u4:=h.q.ha
  have u5:=h.q.he.2
  have u6:=high.w2
  have u7:=h.pay.pos
  have v5:=h.q.hv.2
  have v8:=h.pay.pole.1
  have y1:=h.pay.floor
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
   ·exact FQ.f8 Y2 0 d v5 u4 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Y2 1 d v5 u4 h.b0 h.so hg hw j wax0
   ·exact w0 K8 14 ζ s t d h.b0 h.so h.cz u7 ut av hg ie la hw j wax0 wax1 wax2
   ·exact w0 K8 15 ζ s u0 t u1 u2 u4 h.b0 h.cz u7 ut av hg ie la j wax0 wax1
   ·exact w0 K4 0 ζ s u1 u2 u4 h.b0 h.cz u7 ut av hg ie la j wax0 wax1 wax2 wax3
   ·rcases step53 r 22 with l|l;rcases splitGap53 h.q.hp (by decide) 10 with m|m;exact FQ.f9 Y5 0 u5 d v5 u4 h.b0 h.so hg j wax0 m;exact FQ.f9 Y5 1 d u4 h.b0 h.so hg ie j wax0 l m;rcases h.vCases with m|⟨m,u9,v9,v6,y0,v7⟩;rcases h.uCases with x|⟨x,v0,v2,v1,y2⟩;rcases splitGap53 h.q.hp (by decide) 11 with u8|u8;exact q0 Kg 4 ζ s u0 u2 h.b0 h.so h.cz u7 v8 g0x0 wax0 wax1 wax2 l m x u8;exact q0 Kg 5 ζ s u0 u1 u2 h.b0 h.so h.cz u7 v8 g0x0 wax0 wax1 wax2 m x u8;exact w0 K4 1 ζ s u0 u1 u2 h.b0 h.so h.cz u7 um hg j wax0 wax1 wax2 m v0 v2;rcases splitGap53 h.q.hp (by decide) 11 with x|x;exact FQ.f6 Kh 1 u5 hg j wax0 u9 v6 x;exact w0 K4 2 ζ s u0 u2 h.cz v8 y1 ie j g0x0 wax0 wax1 wax2 m u9 v7 x
   ·rcases h.mains60 high with ⟨l,n⟩|⟨l,n,u3,o⟩|⟨l,n,u3,o⟩|⟨l,n,u3,o,v3⟩|⟨l,n,u3,o,v3⟩;rcases h.cash67 with m|⟨m,u9⟩;exact j0 Y3 1 l m;exact w0 K4 3 ζ s t u1 u2 h.cz av ie lm j u6 g0x0 wax0 wax1 wax2 n u9;rcases splitGap53 h.q.hp (by decide) 10 with m|m;rcases step53 p 53 with x|x;exact FQ.f9 Y5 2 u5 d v5 j g0x0 wax0 n o m x;exact w0 K4 4 ζ s t d u4 h.cz ut hg j u6 wax0 wax1 wax2 l u3 m x;exact w0 K4 5 ζ s t u2 h.cz ut ie j g0x0 wax0 wax1 wax2 l n u3 o m;rcases h.vCases with m|⟨m,u9,v9,v6,y0,v7⟩;rcases h.highCash64 high with ⟨x,v0⟩|x|⟨x,v0,v2,v1⟩|⟨x,v0,v2,v1⟩;exact j0 Y3 0 l x;exact w0 K4 6 ζ s t u5 h.cz ut lm j g0x0 wax0 wax1 wax2 l n o m x;exact w0 K4 7 ζ s t u2 h.cz ut j g0x0 wax0 wax1 wax2 l n m v0 v2 v1;rcases step53 w 44 with u8|u8;exact w0 K4 8 ζ s t u5 h.cz ut lm j g0x0 wax0 wax1 wax2 l n m v1 u8;rcases step53 i 0 with v4|v4;exact w0 K4 9 ζ s t h.cz ut j high.w5 g0x0 wax0 wax1 wax2 l n m v1 u8 v4;exact f0 Y4 1 u5 n m v4;exact FQ.f6 Kh 2 u5 u2 u6 u3 m u9;exact w0 K4 10 ζ s t u1 d h.cz ut ie lm j g0x0 wax0 wax1 wax2 l n o;exact w0 K4 10 ζ s t u1 d h.cz ut ie lm j g0x0 wax0 wax1 wax2 l n o
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨l,n⟩|⟨l,n,u3,o⟩|⟨l,n,u3,o⟩|⟨l,n,u3,o,v3⟩|⟨l,n,u3,o,v3⟩;exact w0 K4 11 ζ s u0 t u5 d h.cz y1 av ie lm j u6 g0x0 wax0 wax1 n;exact w0 K4 12 ζ s u0 t u1 d h.cz ut ie j u6 g0x0 wax0 wax1 l n o;exact w0 K4 13 ζ s u0 t u5 h.cz v8 un uv ie j u6 high.w5 g0x0 wax0 wax1 o;exact w0 K4 14 ζ s u0 t u1 d h.cz ut ie lm j g0x0 wax0 wax1 l n o;exact w0 K4 14 ζ s u0 t u1 d h.cz ut ie lm j g0x0 wax0 wax1 l n o
    ·exact w0 K4 15 ζ s u0 t u5 d h.cz y1 ut av ie lm j u6 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w0 Kk 0 ζ u0 t u1 u2 u4 h.b0 h.cz u7 ut av ie la j u6 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w0 Kk 1 ζ u0 t u1 u2 u4 h.b0 h.cz u7 ut av ie la j u6 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w0 Kk 2 ζ u0 t u1 u2 u4 h.b0 h.so h.cz u7 ut av ie j u6 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofA3263x286

section ProofsLocalPay71PriceProofA3263x273
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cj:List FQ.C:=[⟨[X1,Xdx,Xdy,X28t,X1cv],[4,4,4,1,4]⟩,⟨[Xw,X7,X1n9,Xxg,Xo,Xrw,X1jk],[7,6,8,2,3,3,12]⟩]
private theorem Kn:FQ.allOk 6 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[⟨[X1ac,X3,X1,Xg,X6,Xe,X4,Xk,X2,X1r,X1z,Xm,X2i,Xj,X18],[6,7240421982,12661614587,1759626018,165393544,4482527726,3475403148,7157511017,1932097788,4702953913,966030894,qK4,2311224962,502123068,579233760]⟩,⟨[X1ac,X3,X1,Xg,X6,Xe,Xk,X2,X1r,X1z,Xm,X2i,Xj,Xg0,Xlh],[6,7240421982,12661614587,1759626018,165393544,4482527726,7157511017,1932097788,4702953913,966030894,qK4,2311224962,502123068,3475403148,579233760]⟩,⟨[X1ac,X3,X5w,X9,X1,X5,Xg,X6,X4,X2,X1z,Xm,Xf,X9h,X88],[4,qE9,qH3,5011567142,qL8,4340332232,3679037146,qH6,qF6,qH7,qI6,qP0,qG7,-1879380069,qH4]⟩,⟨[X1ac,X3,X5w,X9,X1,X5,Xg,X6,X2,X1z,Xm,Xf,X9h,Xg0,Xlh],[4,qE9,qH3,5011567142,qL8,4340332232,3679037146,qH6,qH7,qI6,qP0,qG7,-1879380069,qF6,qH4]⟩,⟨[X1ac,X3,X5w,X9,X1,X5,Xg,X6,X4,X2,X1z,Xm,Xf,X1jh,Xlh],[4,qE9,qH3,5011567142,qL8,4340332232,3679037146,qH6,qF6,qH7,qI6,qP0,qG7,qP1,qH4]⟩,⟨[X1ac,X3,X5w,X1,X6,Xe,X4,Xk,X2,X1w,X1z,Xql,X88,Xi,Xrv],[4,qE9,qH3,10403294988,2824163016,274451164,qF6,3359806052,qH7,8141701960,qI6,293271003,qH4,17273869924,6344436264]⟩,⟨[X1ac,X3,X5w,X1,X6,X4,X8,X1z,Xql,X88,X1j,Xel,Xo,X3z,X2o],[4,qE9,qH3,19093899276,qH6,qF6,qH7,qI6,qP1,qH4,18371674580,7517520276,7358026292,6344436264,13587505376]⟩,⟨[X1ac,X3,X5w,X1,X6,X4,X8,X1z,X4i,Xql,X88,X1j,Xo,X3z,Xhc],[4,qE9,qH3,qL8,qH6,qF6,qH7,qI6,qG7,qP1,qH4,-5628421424,7358026292,6344436264,6069985100]⟩,⟨[X1ac,X3,X5w,X1,X6,X2,X6z,X1w,X1z,X20,Xl,X4i,X2i,Xql,Xg0,Xlh],[28,33788635916,2343240984,72823064916,21690299260,9016456344,3660919228,22490513672,847224944,3660919228,44411053848,40264874492,42489895700,13155660483,16218548024,2703090880]⟩,⟨[X1ac,X3,X5w,X1,X6,X4,X2,X6z,X1w,X1z,X20,Xl,X4i,X2i,X11z,X28u],[28,33788635916,2343240984,72823064916,21690299260,16218548024,9016456344,3660919228,22490513672,847224944,3660919228,44411053848,40264874492,42489895700,13155660483,2703090880]⟩]
private theorem Kd:FQ.allOk 15 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[⟨[Xl5,Xe5,Xc,X1,Xd,X6,Xe,Xj,X2,Xr,X1w,X1z,Xts,Xg0,X1n7,X1se],[1,83687178,1586104066,4120236654,3105521973,412769751,361883794,579233858,322016298,39861496,1155612481,161005149,1206736997,3182670026,96538960,qP1]⟩,⟨[Xl5,Xe5,Xc,X1,X5,X0,X7,Xe,Xj,X2,X6z,X1z,Xts,Xg0,Xb3,X1n7,X293],[60,qK5,95166243960,116886837804,36335512888,57615552716,25521075312,72000288012,qI7,qL9,23909479540,qK6,qI8,128484657792,qK7,qK8,81525032256]⟩,⟨[Xl5,Xe5,Xc,X1,Xd,X6,Xe,Xj,X2,Xr,X1z,Xts,Xg0,Xmo,Xfd,X1se],[12,qG8,19033248792,17085690380,4909114208,330787088,qG7,qG9,qH8,14345687724,qH0,qI9,47436940160,1155612481,qF7,27175010752]⟩,⟨[Xl5,Xe5,Xc,X1,X5,X0,X7,Xe,Xj,X2,X6z,X1z,Xts,Xg0,X1ji,Xfd,X293],[60,qK5,95166243960,116886837804,36335512888,57615552716,25521075312,72000288012,qI7,qL9,23909479540,qK6,qI8,128484657792,qK7,qK8,81525032256]⟩,⟨[Xl5,X1,X6,Xe,Xj,Xk,X2,Xr,X1z,Xts,Xh,X1jl,X1a9,Xvf,X18,Xfd],[12,40580267540,330787088,qG7,qG9,3680433592,qH8,18026121316,qH0,qI9,1228680616,6913081344,20261929408,qE7,qG8,qF7]⟩,⟨[Xl5,Xe5,Xc,X1,X6,Xj,Xk,X2,Xr,X1z,Xts,X1jl,X1a9,X4r,X1sb,Xfd],[4,qH3,2578791612,19093899276,qH6,qF6,13589778672,qH7,18371674580,qI6,qE9,2304360448,3765624652,qG7,qP1,qH4]⟩,⟨[Xl5,X3,X1,Xg,X6k,X6,Xj,Xk,X2,X1r,X1z,Xv,Xly,X1xu,X1xm,Xi],[6,7240421982,5676641340,1829617117,qF8,4647921270,3475403148,2343780534,1932097788,9516624396,966030894,-2311224962,10696962654,502123068,579233760,27557511870]⟩,⟨[Xl5,X3,Xc,X1,X6,Xe,Xj,X8,X1z,Xv,Xly,X1xu,X1xm,X1j,Xo,X5c],[3,qP2,qM7,9837896731,qM8,qF8,qH1,qJ0,qM4,qE7,5348481327,qJ1,qJ2,qK4,5518519719,6793752688]⟩,⟨[Xl5,X3,Xc,X5,X7,Xe,Xj,X2,X6z,X1z,Xg0,X9a,X7k,Xfl,Xvf,X18,Xfd],[84,101365907748,40716710724,145703774184,151954050292,31992886432,48655644072,27049369032,33473271356,13524432516,102221127196,92516030820,59271285088,-125989302176,22787477177,7029722952,8109272640]⟩,⟨[Xl5,X3,Xe5,Xc,X1,X5,X7,Xe,Xj,X2,X6z,X20,Xg0,X9a,Xfl,Xuo,X13t],[60,qI8,qK5,27890382304,49610976148,36335512888,92796936968,4724426356,qI7,qL9,23909479540,qK6,56080437972,67275861656,-81525032256,qK7,qK8]⟩,⟨[Xl5,X3,Xc,X1,X5,X7,Xe,Xj,X2,X6z,X20,Xg0,X9a,Xfl,X13v,X18,X28w],[60,qI8,27890382304,49610976148,36335512888,92796936968,4724426356,qI7,qL9,23909479540,qK6,56080437972,67275861656,-81525032256,qK7,qK5,qK8]⟩,⟨[Xl5,X3,Xe5,Xc,X5,X0,X7,Xj,X8,X1z,Xg0,X9a,Xfl,Xgz,Xp3,Xo,X1na],[4,qE9,qH3,796287900,3820838876,2131201276,7997642548,qF6,qH7,qI6,8227350844,5548128364,-7679329640,894684113,qH4,7358026292,3740545816]⟩,⟨[Xl5,X3,Xe5,Xc,X1,X6,Xe,Xj,X8,X1z,Xly,Xgz,Xp3,Xo,Xzj,Xi],[12,qI9,qG8,19033248792,39351586924,330787088,qG7,qG9,qH8,qH0,21393925308,qE7,qF7,22074078876,27175010752,19254801932]⟩,⟨[Xl5,X3,Xe5,Xc,X1,X7,Xe,Xj,X8,X1z,Xg0,Xfl,Xgz,Xp3,Xo,X1j,Xr4],[20,24134739940,1673743560,31722081320,38962279268,8507025104,24000096004,11584677160,6440325960,3220102980,18693479324,-27175010752,2603147657,1930779200,36790131460,-4142011116,-27175010752]⟩,⟨[Xl5,X3,Xe5,Xc,X1,X5,X7,Xe,Xj,X17,X20,Xg0,Xfl,Xgz,Xp3,X2d,Xli],[20,24134739940,1673743560,31722081320,38962279268,4142011116,8507025104,24000096004,11584677160,36790131460,3220102980,18693479324,-27175010752,2603147657,1930779200,6440325960,30395113732]⟩,⟨[Xl5,X3,Xc,X1,X6,Xj,X6z,X20,Xqm,X294,Xly,Xfe,X18,Xfd,Xi,X2d,Xdn],[60,qI8,21718420772,92960185932,46479212700,qI7,68632780368,qK6,19657490476,26895166356,135920330060,-28190701035,qK5,qK8,206942338332,67084951242,47763973362]⟩]
private theorem K9:FQ.allOk 16 Cl=true:=by decide +kernel
@[reducible] private noncomputable def Cm:List FQ.C:=[⟨[Xl5,X3,Xc,X5,X0,X6,Xj,X6z,X1z,Xg0,Xqm,Xu,Xfe,X18,Xfd,X52,X2ln],[12,qI9,8904404968,57247537592,25604635564,9295842540,qG9,4781895908,qH0,19121449988,qL8,26895166356,-5638140207,qG8,qF7,qH8,69458274000]⟩,⟨[Xl5,X3,Xc,X1,X6,Xj,X6z,X1z,Xqm,Xfl,Xly,Xfe,X18,Xfd,Xi,X52,X1f9],[36,43442531892,25422684112,76813906692,27887527620,20852418888,14345687724,5796185364,31677062264,80685499068,98844525004,-16914420621,3012738408,3475402560,150999383496,11592586728,25938490452]⟩,⟨[Xl5,X3,Xc,X0,X6,Xj,X2,X1z,Xg0,Xqm,Xfl,Xfe,X18,Xfd,Xi,Xb,X180],[4,qE9,14167485720,qL8,qH6,qF6,3679013146,qI6,397113028,6364633092,qG7,-1879380069,qH3,qH4,18371674580,qP0,14187702548]⟩,⟨[Xl5,X3,X1,X6,Xj,X2,X1z,X20,Xfl,Xly,Xfe,X18,Xfd,Xi,Xb,Xkc,Xzl],[4,qE9,19093899276,qH6,qF6,3679013146,506805014,137215582,4551135517,16233579470,-1879380069,qH3,qH4,18371674580,qP0,4413919935,10758336199]⟩,⟨[Xl5,X3,X1,X6,Xj,X2,X20,Xqm,Xfl,Xly,Xfe,X18,Xfd,Xi,Xb,X34,Xzl],[36,43442531892,119679509660,27887527620,20852418888,33111118314,5796185364,24963104568,80685499068,125700355788,-16914420621,3012738408,3475402560,176706936160,21518531586,11361864940,66222236628]⟩,⟨[Xl5,X3,X9,X6,Xj,X2,X20,Xh,Xqm,Xfl,Xly,Xfe,X18,Xfd,Xi,Xb,X13x],[12,qI9,14248353032,9295842540,qG9,11037039438,qH0,11829564492,23037087440,48969245232,27184066012,-5638140207,qG8,qF7,43285459248,7172843862,22074078876]⟩,⟨[Xl5,X3,Xc,X1,X6,Xj,X8,X1z,Xfl,Xu,Xly,Xfe,X18,Xfd,X1j,Xr4,Xo],[12,qI9,19033248792,33281601824,9295842540,qG9,qH8,qH0,2895070352,24000096004,27184066012,-5638140207,qG8,qF7,-40885360276,2895070352,22074078876]⟩,⟨[Xl5,X3,Xe5,Xc,X1,X6,Xj,X2,Xr,X6z,X20,Xqm,Xfl,Xu,Xly,Xzk,Xfd],[60,qI8,qK5,66587711396,137829476556,46479212700,qI7,qL9,437969388,23763489744,qK6,28578532564,71632416888,62843414892,135920330060,28190701035,qK8]⟩,⟨[Xl5,X3,Xe5,Xc,X1,X6,Xj,X2,Xr,X6z,X20,Xqm,Xfl,Xu,Xly,Xfd,X17z],[60,qI8,qK5,66587711396,137829476556,46479212700,qI7,qL9,437969388,23763489744,qK6,28578532564,71632416888,62843414892,135920330060,qK8,28190701035]⟩,⟨[Xl5,Xe5,Xc,X1,X7,Xe,Xj,X2,X6z,X1z,Xqm,X9a,Xfl,Xu,X295,X1nb,X1cz],[12,qG8,7775880730,16285035750,11288159051,1968559237,qG9,qH8,4781895908,qH0,1949646885,9307721177,-8240676430,1307001544,-17366859056,-14480843964,qF7]⟩,⟨[Xl5,Xe5,Xc,X1,X7,Xe,Xj,X2,X6z,X1z,Xqm,X9a,Xfl,Xu,X1ad,X1ae,X1cz],[12,qG8,7775880730,16285035750,11288159051,1968559237,qG9,qH8,4781895908,qH0,1949646885,9307721177,-8240676430,1307001544,-12539911068,qE9,qF7]⟩,⟨[Xl5,Xe5,Xc,X1,X7,Xe,Xj,X2,X6z,X1z,Xqm,X9a,Xfl,Xu,X1jm,X13w,X1cz],[12,qG8,7775880730,16285035750,11288159051,1968559237,qG9,qH8,4781895908,qH0,1949646885,9307721177,-8240676430,1307001544,2886015092,qI9,qF7]⟩]
private theorem Kb:FQ.allOk 16 Cm=true:=by decide +kernel
@[reducible] private noncomputable def Cn:List FQ.C:=[⟨[Xl5,X3,Xc,X1,X5,X0,X7,Xe,Xj,X2,X6z,X1z,Xg0,Xv,X18,X120,Xp3,X15u],[15,18101054955,23791560990,29221709451,9083878222,14403888179,6380268828,18000072003,8688507870,4830244470,5977369885,2415077235,14020109493,qK7,1255307670,qM9,1448084400,qM9]⟩,⟨[Xl5,X3,Xc,X1,X6,Xe,Xj,Xk,X2,Xr,X1z,Xg0,Xv,X18,X120,Xp3,Xxh],[3,qP2,qM7,3044144043,qM8,qF8,qH1,1227278552,qJ0,qK4,qM4,8239024049,qE7,qJ1,qK9,qJ2,qK9]⟩,⟨[Xl5,X3,Xc,X1,X5,X0,X7,Xe,Xj,X2,X6z,X1z,Xg0,Xv,X121,X13y,X13t,X15u],[15,18101054955,23791560990,29221709451,9083878222,14403888179,6380268828,18000072003,8688507870,4830244470,5977369885,2415077235,14020109493,qK7,qM9,1255307670,1448084400,qM9]⟩,⟨[Xl5,X3,Xc,X1,X6,Xe,Xj,Xk,X2,Xr,X1z,Xg0,Xv,X121,X13y,X13t,Xxh],[3,qP2,qM7,3044144043,qM8,qF8,qH1,1227278552,qJ0,qK4,qM4,8239024049,qE7,qK9,qJ1,qJ2,qK9]⟩,⟨[Xl5,X3,Xc,X1,X5,X0,X7,Xe,Xj,X2,X6z,X1z,Xg0,Xv,Xye,X13y,X1n8,X15u],[15,18101054955,23791560990,29221709451,9083878222,14403888179,6380268828,18000072003,8688507870,4830244470,5977369885,2415077235,14020109493,qK7,qM9,1255307670,1448084400,qM9]⟩,⟨[Xl5,X3,Xc,X1,X6,Xe,Xj,Xk,X2,Xr,X1z,Xg0,Xv,Xye,X13y,X1n8,Xxh],[3,qP2,qM7,3044144043,qM8,qF8,qH1,1227278552,qJ0,qK4,qM4,8239024049,qE7,qK9,qJ1,qJ2,qK9]⟩,⟨[Xl5,Xc,X1,X5,X0,X7,Xe,Xj,X1e,X2,X6z,X1z,Xts,Xv,X15v,Xw9,X122,X15u],[3,3499861470,6599412327,810015062,2125707199,1024363620,3348324255,qH1,1258450728,qJ0,1195473977,qM4,qP2,1058508303,qJ1,4914092016,qJ2,830295294]⟩,⟨[Xl5,Xc,X1,X6,Xe,Xj,X2,X6z,X1r,X1z,X20,Xv,X3o,X15v,Xw9,X122,Xxh,X1nb],[3,1909127472,5328121417,qM8,qF8,qH1,qJ0,245745735,2849184726,237269712,245745735,qE7,2283977374,qJ1,1592910840,qJ2,830295294,-3620210991]⟩,⟨[Xl5,Xc,X1,Xd,X6,Xe,Xj,X2,Xr,X1z,Xv,X15v,X122,Xxh,X1ad,X1ae,X296],[3,qM7,4271422595,1227278552,qM8,qF8,qH1,qJ0,3586421931,qM4,qE7,qJ1,qJ2,qK9,-386173843,1206736997,2566581050]⟩,⟨[Xl5,X1,Xg,X6k,X6,Xj,Xk,X2,X1r,X1z,Xv,X122,X1ad,X1ae,X1af,X1xv,Xi],[6,5676641340,1829617117,qF8,4647921270,3475403148,2343780534,1932097788,9516624396,966030894,-2311224962,579233760,-772347686,2413473994,502123068,qF7,27557511870]⟩,⟨[Xl5,Xc,X1,X6,Xe,Xj,X8,X1z,Xv,X122,X1ad,X1ae,X1af,X1xv,X1j,Xo,X5c],[3,qM7,9837896731,qM8,qF8,qH1,qJ0,qM4,qE7,qJ2,-386173843,1206736997,qJ1,579233760,qK4,5518519719,6793752688]⟩,⟨[Xl5,Xc,X1,X6,Xe,Xj,X2,X6z,X1r,X1z,X20,Xts,Xv,X3o,X15v,X122,Xxh,X13w],[3,1909127472,5328121417,qM8,qF8,qH1,qJ0,245745735,2849184726,237269712,245745735,2027300151,qE7,2283977374,qJ1,qJ2,830295294,1592910840]⟩]
private theorem Kc:FQ.allOk 17 Cn=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofA3263x273:Rules53 .a 32 ⟨5548128364,4773474819,-4592918645,1879380069,1879380069,-1586109066,-361883794,161005149,1206736997,5000,0,6000,-1782827109,579233858,83687178,0,96538960⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hi
  have t:=h.q.hL
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,l,m,o⟩|⟨j,l,m,o,u1⟩|⟨j,l⟩|⟨j,l,m⟩|⟨j,l⟩|⟨j,l,m⟩|⟨j,l,m⟩|⟨j,l⟩
  ·exact l0 Kd 0 ζ n s h.q.hr h.bi h.so h.cz un ut ue yn ezr kwz l o
  ·exact l0 Kd 1 ζ n s h.q.hr h.bi h.so un ut ue yn ezr kwz l o u1
  ·exact l0 Kd 2 ζ n t h.q.he.1 s d h.q.hr h.bi h.cz ut yn ezr erz j l
  ·exact l0 Kd 3 ζ n t h.q.he.1 s d h.q.hr h.bi ut yn ezr erz j l m
  ·exact l0 Kd 4 ζ n t h.q.he.1 s d h.q.hr h.bi h.cz ut yn ezr erz j l
  ·rcases h.vCases with y|⟨y,u4,u5,u2,u6,u0⟩
   ·rcases splitGap53 h.q.hp (by decide) 3 with x|x;exact FQ.f6 Kn 0 d ez kwz j x;exact l0 Kd 5 ζ n t s h.bi h.so h.cz un ut uk yn j m y x
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
    rcases h.neg hz with x|⟨x,u3⟩;exact l0 Kd 6 ζ n t s h.bi h.cz h.pay.pole.1 yn j m y u2 u0 ve x;exact l0 Kd 7 ζ n t s h.bi h.cz h.pay.pole.1 yn kz j m y u0 ve u3
  ·exact l0 Kd 8 ζ n t s h.bi ut av uk yn ay ez kz kwz j l m
  ·exact l0 Kd 9 ζ n t s h.bi h.cz ut av uk yn ay ez kz kwz j l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have t:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases costs53 cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;exact q0 K9 0 ζ h.q.hL t s h.q.hv.2 h.bi h.so h.cz ut uv uk yn cm hg j m;exact q0 K9 1 ζ h.q.hL t s h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn cm hg l j m;rcases hf with m|m;exact q0 K9 2 ζ h.q.hL t s h.q.hv.2 h.bi h.so h.cz ut uv yn cm hg l n m;exact q0 K9 3 ζ h.q.hL t s h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn cm hg j n m;exact q0 K9 4 ζ s h.bi h.so h.cz un ut uv yn cm ie gr her l j n;exact q0 K9 5 ζ h.q.hL t s h.bi h.cz un ut uv yn cm gr her hw l j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.q.he.2
  have x:=h.q.hc
  have u0:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact w0 Kc 0 ζ x m l u0 h.q.ha h.b0 h.so h.cz ut av yn hg hk hL wax0 wax1 j;exact w0 Kc 1 ζ x m l h.bi h.so h.cz un ut uv yn hg hk hL wax0 wax1 j
   ·rcases nu with j|j;exact w0 Kc 2 ζ x m l u0 h.q.ha h.b0 h.so h.cz ut av yn hg hk wax0 wax1 wax3 j;exact w0 Kc 3 ζ x m l h.bi h.so h.cz un ut uv yn hg hk wax0 wax1 wax3 j
   ·rcases nu with j|j;exact w0 Kc 4 ζ x m l u0 h.q.ha h.b0 h.so h.cz ut av yn hg hk wax0 wax1 wax3 j;exact w0 Kc 5 ζ x m l h.bi h.so h.cz un ut uv yn hg hk wax0 wax1 wax3 j
   ·rcases h.vCases with j|⟨j,u4,u5,u6,u7,u2⟩
    ·exact q0 K9 6 ζ x l h.q.hr h.q.hs h.bi h.cz un ut ue yn hk g0x0 wax0 wax2 j
    ·have vr:=hv j
     exact q0 K9 7 ζ x m l h.bi h.so h.cz h.pay.pole.1 yn hk g0x0 wax0 wax2 j u2 vr
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j
   ·exact w0 Kc 6 ζ m l u0 h.q.ha h.b0 h.so h.cz re ut av yn cm hk lmu g0x0 y j
   ·rcases h.bucket hg with n|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩
    ·exact j0 Y6 0 g0x0 n
    ·exact w0 Kc 7 ζ m l h.bi h.so h.cz ut av ue yn ay hk rv lmu g0x0 y j s
    ·rcases nearDiv53 nuq with o|⟨o,u1⟩
     ·exact w0 Kc 8 ζ m l h.q.hv.2 h.bi h.so h.cz ut uv yn hk lmu y j n s o
     ·rcases h.vCases with d|⟨d,u8,u9,v0,v1,u3⟩
      ·exact w0 Kc 9 ζ l h.q.hr h.q.hs h.bi h.cz un ut ue yn hk y n s o u1 d
      ·have vr:=hv d
       exact w0 Kc 10 ζ m l h.bi h.so h.cz h.pay.pole.1 yn hk y n s o u1 d u3 vr
    ·exact w0 Kc 11 ζ m l h.bi h.so h.cz ut av ue yn ay cm hk rv lmu y j s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.he.2
  have m:=h.q.hc
  have x:=h.q.hi
  have d:=h.q.hL
  have u0:=h.q.hv.1
  have u2:=high.w2
  have u3:=h.q.ha
  have u9:=h.pay.pole.1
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
   ·exact FQ.f8 Y2 0 u0 h.q.hv.2 u3 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Y2 1 u0 h.q.hv.2 u3 h.b0 h.so hg hw j wax0
   ·exact q0 K9 8 ζ m l u0 h.b0 h.so h.cz ut av yn hg la hw j wax0 wax1 wax2
   ·exact q0 K9 9 ζ m d l x u0 h.b0 h.so h.cz ut av ay hg la j wax0 wax1
   ·exact q0 K9 10 ζ m l x u0 h.b0 h.so h.cz ut av ay hg la j wax0 wax1 wax3
   ·rcases h.uCases with s|⟨s,u4,u8,v0,v1⟩;rcases step53 r 22 with t|t;exact q0 K9 11 ζ m d l u0 u3 h.b0 h.cz u9 yn hg la j wax0 wax2 s t;rcases h.vCases with n|⟨n,v2,v5,v6,v7,v8⟩;exact q0 K9 12 ζ m d l x h.bi h.so h.cz u9 yn g0x0 wax0 wax2 s t n;exact q0 K9 13 ζ m d l x h.b0 h.so h.cz u9 yn hg j wax0 wax2 s n v2;exact q0 K9 14 ζ m d l x u0 h.b0 h.so h.cz um ay hg j wax0 wax2 u4 u8
   ·rcases h.vCases with s|⟨s,u4,u8,v0,v1,v3⟩;rcases h.mains60 high with ⟨t,o⟩|⟨t,o,u5,u6⟩|⟨t,o,u5,u6⟩|⟨t,o,u5,u6,v4⟩|⟨t,o,u5,u6,v4⟩;rcases splitGap53 h.modT (by decide) 0 with n|n;exact q0 K9 15 ζ m l x h.bi h.cz av ay lm high.w5 g0x0 wax0 wax1 wax2 s t n;rcases h.cash67 with u1|⟨u1,v9⟩;exact j0 Y6 1 t u1;rcases step53 r 21 with u7|u7;exact q0 Kb 0 ζ m l u0 u3 h.bi h.cz av yn hg lm u2 wax0 wax1 wax2 n u7;exact q0 Kb 1 ζ m l x h.bi h.cz av yn lm j g0x0 wax0 wax1 wax2 s n u7;rcases splitGap53 h.q.hp (by decide) 10 with n|n;exact q0 Kb 2 ζ m l u3 h.bi h.cz ut yn hg lm j wax0 wax1 wax2 s t n;exact q0 Kb 3 ζ m x h.bi h.cz ut yn ay j g0x0 wax0 wax1 wax2 s t o n;rcases step53 r 21 with n|n;exact FQ.f6 Kn 1 l u3 hg lm s o n;rcases splitGap53 h.q.hp (by decide) 10 with u1|u1;exact FQ.f2 Y7 0 l n u1;exact q0 Kb 4 ζ m x h.bi h.cz ut ay lm j g0x0 wax0 wax1 wax2 s t o u1;exact q0 Kb 5 ζ m h.q.he.1 h.bi h.cz ut ay ie lm j g0x0 wax0 wax1 wax2 s t o;exact q0 Kb 5 ζ m h.q.he.1 h.bi h.cz ut ay ie lm j g0x0 wax0 wax1 wax2 s t o;exact q0 Kb 6 ζ m l x h.bi h.cz u9 yn j u2 g0x0 wax0 wax1 wax2 s u4 v3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact q0 Kb 7 ζ m d l x h.bi h.cz ut uv av ay lm j u2 g0x0 wax0 wax1
    ·exact q0 Kb 8 ζ m d l x h.bi h.cz ut uv av ay lm j u2 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 Kb 9 ζ d l x h.b0 h.so h.cz ut av yn lm la j u2 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 Kb 10 ζ d l x h.b0 h.so h.cz ut av yn lm la j u2 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 Kb 11 ζ d l x h.b0 h.so h.cz ut av yn lm la j u2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofA3263x273

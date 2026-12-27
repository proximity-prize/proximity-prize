import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x236
set_option linter.all false
set_option Elab.async false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
private theorem XF {p : Prop} (h : False) : p := False.elim h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → w0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14 → j0
private def qA0:Int:=17335421147
private def qA1:Int:=19519663708
private def qA2:Int:=2964106506
private def qA3:Int:=31154791156
private def qA4:Int:=535476374
private def qA5:Int:=101636010
private def qA6:Int:=681854540
private def qA7:Int:=73944709760
private def qA8:Int:=16077537012
private def qA9:Int:=74203964099
private def qB0:Int:=1328465767
private def qB1:Int:=8892319518
private def qB2:Int:=1606429122
private def qB3:Int:=2045563620
private def qB4:Int:=643144284
private def qB5:Int:=24734652033
private def qB6:Int:=4711203252
private def qB7:Int:=2679589500
private def qB8:Int:=1570401084
private def qB9:Int:=5050392862
private def qC0:Int:=48232611036
private def qC1:Int:=304908030
private def qC2:Int:=1929432852
private def qC3:Int:=893196500
private def qC4:Int:=-17335421147
private def qC5:Int:=7970794602
private def qC6:Int:=34670842294
private def qC7:Int:=9014467707
private def qC8:Int:=47160552978
private def qC9:Int:=98938672132
private def qD0:Int:=1482053253
private def qD1:Int:=22044860139
private def qD2:Int:=1338690935
private def qD3:Int:=7410266265
private def qD4:Int:=1704636350
private def qD5:Int:=160775370120
private def qD6:Int:=3985397301
private def qD7:Int:=5050368862
private def qD8:Int:=3408135612
private def qD9:Int:=15704010840
private def qE0:Int:=31592165802
private def qE1:Int:=321572142
private def qE3:Int:=267738187
private def qE4:Int:=340927270
private def qE5:Int:=254090025
private def qE6:Int:=15625520000
private def qE7:Int:=55842117751
private def qE8:Int:=18467939901
private def qE9:Int:=12625982155
private def qF0:Int:=123673260165
private def qF1:Int:=-19933881074
private def qF2:Int:=8931965000
private def qF3:Int:=3045717783
private def qF4:Int:=24116305518
private def qF5:Int:=23580276489
private def qF6:Int:=-5711666548
private def qF7:Int:=24734668033
private def qF8:Int:=50818005
private def qF9:Int:=-3045717783
private def qG0:Int:=16202727393
private def qG1:Int:=-1607860710
private def qG2:Int:=12000
private def qG3:Int:=2355601626
private def qG4:Int:=1339794750
private def qG5:Int:=2656931534
private def qG6:Int:=9995472459
private def qG7:Int:=2525196431
private def qG8:Int:=9759831854
private def qG9:Int:=32155074024
private def qH0:Int:=74203956099
private def qH1:Int:=53138630680
private def qH2:Int:=54086806242
private def qH3:Int:=51154785158
private def qH4:Int:=15577395578
private def qH5:Int:=13944589754
private def qH6:Int:=3140802168
private def qH7:Int:=1786393000
private def qH8:Int:=9422406504
private def qH9:Int:=5359179000
private def qI0:Int:=6642328835
private def qI1:Int:=5574935954
private def qI2:Int:=2490714020
private def qI3:Int:=2525184431
private def qI4:Int:=4823090282
private def qI5:Int:=105307219340
private def qI6:Int:=303184043604
private def qI7:Int:=220488381948
private def qI8:Int:=131918176176
private def qI9:Int:=157201843260
private def qJ0:Int:=164897680220
private def qJ1:Int:=-74203964099
private def qJ2:Int:=-13760632549
private def qJ3:Int:=126633906642
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71PriceProofF6463x64
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[⟨[Xr0,X0,X1,X7,Xe,X3,Xa,X8,Xk,X1r,Xm,X2i,X2e,X4,Xj],[3,qF4,41308303911,8000,8000,300,qD6,qF5,25512259010,48691649089,25512283010,32000,-2855801274,qG3,qG4]⟩,⟨[Xr0,X0,X1h,Xc,X1,X3,Xa,X2,Xl,X4i,X2i,Xkl,Xb,Xyz],[4,qG9,qH6,30905842772,89094105228,400,5313863068,49469304066,68032733360,32000,98938608132,qH7,18028935414,4132387275]⟩,⟨[Xr0,X0,X1h,X1,X3,Xa,X2,Xl,X4i,Xkl,Xb,Xec,Xqd,X2o],[6,qC0,qB6,179999922000,600,qC5,qH0,34016334680,34016430680,qB7,27043403121,114391529518,22399301467,34016382680]⟩,⟨[Xr0,X0,X1h,X1,X3,Xa,X2,Xl,Xkl,Xb,Xec,Xqd,X65,Xhc],[2,qA8,qB8,77008189340,200,qG5,qB5,17008183340,qC3,qC7,32461104726,6049082544,16000,17008215340]⟩,⟨[Xr0,X0,X1h,Xc,X1,X7,Xe,X3,Xa,X2i,Xbk,Xkl,X2d,Xi,Xo],[12,96465222072,qH8,296815728396,63184083604,32000,32000,1200,15941589204,296815856396,12397161825,qH9,94321105956,204098264080,296815824396]⟩]
private theorem K9:FQ.allOk 14 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[⟨[Xr0,X0,X1h,X9,X5,Xd,X3,Xa,X17,X2,Xf,Xe1,X3h,X58,X1dq],[2,qA8,qB8,222611900297,1464266721399,1003590047419,200,qG5,18028935414,15720184326,247346536330,qB5,41906510445,qC3,qB5]⟩,⟨[Xr0,X0,X1h,X9,X5,Xd,Xg,X3,Xed,X97,Xm,Xf,X3h,X58,X16e],[6,qC0,qB6,124881537385,633363409783,207284720143,41176815989,600,5350763881,18450917486,33427426265,221411057832,14213454109,qB7,2620030721]⟩,⟨[Xr0,X0,X1h,X9,X5,Xd,X3,X97,Xm,Xf,Xe1,X3h,X58,X4n,X16e],[18,144697833108,14133609756,380458254740,2008957021785,750272493573,1800,45576982104,114945934326,644681632788,73984936926,64043417851,8038768500,5350763881,7860092163]⟩,⟨[Xr0,X0,X1h,X5,Xd,X3,X24,X8,X2,Xl,Xm,X3h,X58,X4n,Xd0],[6,qC0,qB6,222007318008,120233341342,600,119561967030,41656563057,5503989921,66423240350,68699966178,43734919487,qB7,qG5,159415940040]⟩,⟨[Xr0,X0,X1h,X5,Xd,X3,X24,X2,Xf,X16,X3h,X58,X4n,Xb,Xgi],[60,482326110360,47112032520,2060038719890,1179566155140,6000,288459931680,742039560990,1293982093465,987176968715,153309288400,26795895000,3669326614,270434031210,34349983089]⟩,⟨[Xr0,X0,X1h,X5,Xd,X3,X24,X8,Xk,Xl,Xm,X3h,X58,X4n,X6u],[18,144697833108,14133609756,666021954024,214568745656,1800,199269961050,141481658934,285807940554,26569119340,365515838574,38212126771,8038768500,2656929934,7970797002]⟩,⟨[Xr0,X0,X1h,X5,Xd,X3,X1e,X2,Xf,X16,X3h,X58,Xb,X7v,Xgt],[2,qA8,qB8,81341060564,35649545224,200,2973002221,qB5,39853957010,32000,5721864049,qC3,qC7,19926986505,qB0]⟩,⟨[Xr0,X0,X1h,X9,X5,X3,X24,X2,Xl,Xf,X3h,X58,Xb,X5n,Xgj],[20,qD5,qD9,1002048996555,922824991830,2000,261273008190,247346520330,338148819170,576920023360,57218640490,qF2,90144677070,1834663307,11449994363]⟩,⟨[Xr0,X0,X1h,Xd,Xg,X3,X24,X1e,X2,Xm,X3h,X58,Xb,X1ba,Xgk],[4,qG9,qH6,44729759108,53138678680,400,53138646680,7579110986,37817784940,11651519126,11443728098,qH7,6377416288,1328466567,1328464967]⟩,⟨[Xr0,X0,X1h,X9,Xd,Xg,X3,X2,Xm,X16,X3h,X58,Xb,X5n,Xep],[22,176852907132,17274411924,18095805092,352291024454,240955195473,2200,261136491850,10944680513,398539906100,62940504539,9825161500,88214464264,qD6,10627726136]⟩,⟨[Xr0,X0,X1h,X5,Xd,Xg,X3,X24,X1e,X2,X16,X3h,X58,Xb,Xg3],[12,96465222072,qH8,9798879264,213897271344,106277357360,1200,qH1,31122574996,148407912198,159415988040,34331184294,qH9,qH2,qB0]⟩,⟨[Xr0,X0,X1h,X5,Xd,Xg,X3,X24,X2,Xm,X16,X3h,X58,Xb,Xfs],[24,192930444144,18844813008,144088058512,427794542688,212554714720,2400,qH1,234570674404,62245149992,425109237440,68662368588,10718358000,45928462492,qB0]⟩,⟨[Xr0,X0,X1h,X9,X1,Xg,X3,X24,X8,Xk,Xm,X3h,X58,X65,Xgj],[2,qA8,qB8,47246857294,44058416796,45745778396,200,13284657670,15720184326,11116409954,30292857010,5721864049,qC3,79707962020,qB0]⟩,⟨[Xr0,X0,X1h,X9,Xd,Xg,X3,X24,X8,X2,Xm,X3h,X58,X65,Xgk],[2,qA8,qB8,2852777342,9080213884,37001227668,200,13284657670,3453624691,12266559635,12468092398,5721864049,qC3,26569331340,qB0]⟩,⟨[Xr0,X0,X1h,X9,X1,Xg,X18,X3,X8,X2,Xm,X3h,X58,X65,Xep],[2,qA8,qB8,33962199624,4204443786,5891805386,39853973010,200,7993731633,7726452693,17008199340,5721864049,qC3,79707962020,qB0]⟩,⟨[Xr0,X0,X1h,X9,Xd,Xg,X3,X24,X8,X2,Xm,X3h,X58,X65,Xg3],[12,96465222072,qH8,43685979392,54481283304,222007366008,1200,qH1,20721748146,73599357810,74808554388,34331184294,qH9,159415988040,qB0]⟩]
private theorem K1:FQ.allOk 15 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[⟨[Xr0,X0,X1h,X9,Xd,Xg,X3,X24,X8,X2,Xm,X3h,X58,X65,Xfs],[24,192930444144,18844813008,140510589464,2685305248,497153362696,2400,qH1,94582126972,94060084940,202755739456,68662368588,10718358000,425109237440,qB0]⟩,⟨[Xr0,X0,X1h,X9,X5,Xd,X3,X24,X2,Xf,X3h,X58,Xb,X6d,Xgj],[20,qD5,qD9,700593443525,1014558157180,356495452240,2000,242926375120,247346520330,613613289500,57218640490,qF2,90144677070,1834663307,11449994363]⟩,⟨[Xr0,X0,X1h,X5,Xd,Xg,X3,X24,X8,X2,Xm,X3h,X58,X1ba,Xgk],[4,qG9,qH6,15158221972,44729759108,53138678680,400,53138646680,1201694698,30238673954,19230630112,11443728098,qH7,1328466567,1328464967]⟩,⟨[Xr0,X0,X1h,X5,Xd,Xg,X3,X2,Xm,X16,X3h,X58,Xb,X6d,Xep],[20,qD5,qD9,35937216850,356495452240,219197011555,2000,237543644625,9802875705,398539890100,57218640490,qF2,80341801365,qD6,9299260369]⟩,⟨[Xr0,X0,X1h,X5,Xd,Xg,X3,X24,X1e,X2,X16,X3h,X58,Xb,Xfs],[24,192930444144,18844813008,19597758528,427794542688,212554714720,2400,qH1,62245149992,296815824396,425109237440,68662368588,10718358000,108173612484,qB0]⟩,⟨[Xr0,X0,X1h,Xc,X3,Xa,X1w,Xl,X2i,Xbk,Xkl,Xi,X16e,X41,X1od],[12,96465222072,qH8,124197079110,1200,10701527762,314403782520,146418342076,192014595556,12397161825,qH9,57680050004,5240061442,69988572544,26200307210]⟩,⟨[Xkz,X3l,X1,X7,Xe,X4,Xa,Xk,X2,Xr,X7j,X3r,Xh,Xbk,X1dv,Xl7],[3,qG3,31592103802,8000,8000,300,qD6,8185079998,qF5,35228483119,qF4,122908002685,15796082901,21650281481,qG4,qA9]⟩,⟨[Xkz,X3l,X1,X7,Xe,X4,Xa,X2,Xr,X7j,X3r,Xh,X46,Xxs,Xmo,X20c],[6,qB6,227962295798,16000,16000,600,qC5,qC8,qH2,qC0,81037917176,47962325798,132037768202,16370159996,1427916637,qB7]⟩,⟨[Xkz,X0,X5,X7,Xe,X4,Xa,X17,X2,Xh,Xv,X3f,Xen,X16i,Xds,X2pe],[1,8038768506,162991853660,30000008000,30000008000,100,qB0,qC7,7860092163,60000021000,-30951949758,16538743677,785200542,446598250,54734660033,90000016000]⟩,⟨[Xkz,X0,X9,X1,X4,Xa,X2,Xh,Xv,X3f,Xen,X16i,Xds,X1tu,Xb],[2,qA8,25983627320,94016404680,200,qG5,qB5,34016398680,-1903883516,33077487354,qB8,qC3,49469304066,16000,qC7]⟩,⟨[Xkz,X0,X9,X1,Xg,X6k,X4,Xa,X8,X30,Xv,X3o,X3f,Xv3,X2pf],[6,qC0,qE0,105796013901,23179366079,8000,600,qC5,qC8,qH0,qF6,51024598020,99232462062,qB6,qB7]⟩,⟨[Xkz,X0,X3l,X9,X1,X7,Xe,X4,Xa,X8,X3f,Xjw,X1gd,X14o,Xi,Xo],[6,qC0,qB6,qE0,179999970000,16000,16000,600,qC5,qC8,99232462062,-1427916637,qB7,148407928198,102049132040,148407912198]⟩]
private theorem K7:FQ.allOk 15 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[⟨[Xkz,X3l,X9,X1,X5,X1i,X7,Xe,X4,Xa,X2,X10,X7j,X3r,X1dv,X2g,X106],[5,3926002710,26326804835,67531236351,12392239177,46782689429,20602280758,20602280758,500,qI0,39300460815,15024112845,40193842530,122437601443,2232991250,20661936375,61806802274]⟩,⟨[Xkz,X3l,X9,X1,X5,X1i,X7,Xe,X4,Xa,X8,X10,X7j,X3r,Xbk,X1dv,X106],[20,qD9,qI5,qI6,qI7,qI8,qC9,qC9,2000,26569315340,qI9,qJ0,qD5,423632209372,20661936375,qF2,296815856396]⟩,⟨[Xkz,X0,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X3r,Xh,Xv,Xj,X1zk,X20d,Xae],[6,qC0,79554367600,16370159996,16000,16000,600,qC5,qC8,qH2,197583394334,qE0,qF6,qB6,qA9,qB7,qA9]⟩,⟨[Xkz,X0,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X3r,Xh,Xv,X1zm,Xen,X3b,Xae],[6,qC0,79554367600,16370159996,16000,16000,600,qC5,qC8,qH2,197583394334,qE0,qF6,qA9,qB6,qB7,qA9]⟩,⟨[Xkz,X0,Xc,Xd,X7,Xe,X4,Xa,X17,X2,X3r,Xv,X1zo,Xen,X16i,Xae,X20e],[3,qF4,51024504020,51024566020,8000,8000,300,qD6,27043403121,qF5,232432871009,-2855833274,70512275510,qG3,qG4,70512275510,66820586921]⟩,⟨[Xkz,X0,X9,X1,X4,Xa,X10,Xv,X3f,Xen,X16i,Xds,X1tu,X2d,Xi,X26],[25,200969212650,378980544505,1937263372584,2500,8476992142,qF0,470894496710,413468591925,19630013550,11164956250,qF0,1484079321980,97563695943,301531723335,qB5]⟩,⟨[Xkz,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X7j,Xh,Xv,X2pg,Xnp,X1ge,Xae,X2ph],[6,79554367600,16370159996,16000,16000,600,qC5,qC8,qH2,qC0,qE0,qF6,qB6,21436751982,qB7,qA9,56094813347]⟩,⟨[Xkz,X9,X1,Xg,X6k,X4,Xa,X8,X30,Xv,X3o,Xnp,X1ge,X4j,X14p,X1s],[6,qE0,105796013901,23179366079,8000,600,qC5,qC8,qH0,qF6,51024598020,21436751982,qB7,qB6,13397947500,-48232611036]⟩,⟨[Xkz,X9,X1,Xg,X6k,X4,Xa,X8,X30,Xv,X3o,X1ge,X4j,X14p,Xm0,X2n],[6,qE0,105796013901,23179366079,8000,600,qC5,qC8,qH0,qF6,51024598020,qB7,qB6,13397947500,-5359214970,qA8]⟩,⟨[Xkz,X9,X1,X7,Xe,X4,Xa,X8,X30,X7j,Xv,X3o,X1ge,Xae,X4j,X14p,Xqo],[12,63184331604,165233215644,32000,32000,1200,15941589204,94321105956,148407912198,53591718108,-11423333096,102049132040,qH9,23179406079,qH8,3616488921,42873503964]⟩,⟨[Xkz,X0,X5,X1i,X7,Xe,X4,Xa,X8,X10,X3r,Xh,X7k,X1c,Xo3,Xj,X1gf],[3,qF4,130567592782,30000008000,35265363967,35265363967,300,qD6,qF5,qB5,59853089035,15796082901,51061407868,-54734660033,16918719665,qG3,qG4]⟩,⟨[Xkz,X0,X3l,X5,X1i,X7,Xe,X4,Xa,X8,X10,X3r,Xh,X1c,Xjw,X1gd,X1kq],[3,qF4,qG3,130567592782,81061415868,35265363967,35265363967,300,qD6,qF5,qB5,161975904771,15796082901,-105796067901,16918719665,qG4,102122815736]⟩,⟨[Xkz,X0,X3l,X9,X1,X5,X7,Xe,X4,Xa,X17,X3r,X1c,Xjw,X1gd,X2d,X6i],[5,40193842530,3926002710,26326804835,75796010901,13897675432,qF7,qF7,500,qI0,qF0,65714209813,qJ1,11177396819,2232991250,39300460815,qA9]⟩,⟨[Xkz,X0,X3l,X1,X7,Xe,X4,Xa,X8,X3r,Xh,X1c,Xjw,X1gd,X1j,X6t,Xo],[5,40193842530,3926002710,102122815736,qF7,qF7,500,qI0,39300460815,65714209813,26326804835,qJ1,11177396819,2232991250,-40224480267,qJ1,qF0]⟩,⟨[Xkz,X0,X9,X1,X5,X1i,X7,Xe,X4,Xa,X8,X10,X3r,X1c,Xsq,Xj,X3b],[5,40193842530,26326804835,75796010901,55122095487,32979544044,qF7,qF7,500,qI0,39300460815,41224420055,65714209813,qJ1,11177396819,3926002710,2232991250]⟩,⟨[Xkz,X0,X3l,X5,X7,Xe,X4,Xa,X8,Xk,X10,X3r,X5e,X1c,Xo4,X94,Xxu],[2,qA8,qB8,55983659320,29999990000,26000,200,qG5,15720184326,40530773934,30000026000,56922528646,14999982000,-45000008000,7024029121,qC3,25530703934]⟩]
private theorem K2:FQ.allOk 16 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[⟨[Xkz,X0,X3l,X9,X1,X7,Xe,X4,Xa,X2,X10,Xh,X1c,X3f,Xo4,X94,X105],[3,qF4,qG3,44985126118,110976325330,3004830569,3004830569,300,qD6,qF5,qC7,29990808037,-9014467707,31587295617,788452966,qG4,59179851254]⟩,⟨[Xkz,X0,X9,X1,X5,X4,X10,X3g,X1c,Xu,X3f,X8c,Xj,Xv4,X2d,X26],[6,qC0,217577389182,101304419060,12450747590,600,22899988726,146131250370,455347735394,22899988726,425402931370,-81135870657,qB6,qB7,15277374570,qC5]⟩,⟨[Xkz,X0,X5,Xd,X4,X2,Xh,X1c,X3f,X8c,Xj,Xv4,Xb,Xbv,X7w,X1ky],[10,80387685060,3833748246342,1725057467102,1000,qF0,1536733051650,1236732841650,2638853120070,-497072995055,7852005420,4465982500,45072338535,742039720990,49469312066,85653966462]⟩,⟨[Xkz,X0,X4,X2,X3g,X1c,X3f,X8c,Xj,Xv4,Xb,Xa1,X7w,Xhm,Xi,X25],[10,80387685060,1000,qF0,18792545142,194247078588,478711413378,-68803162745,7852005420,4465982500,45072338535,71446154812,qI0,185946098442,170081993400,35355416496]⟩,⟨[Xkz,X0,X4,X2,Xh,X1c,X3f,X8c,Xj,Xv4,Xb,Xa1,Xhm,Xi,X14r,X5l],[2,qA8,200,qB5,10530713934,8000,33077503354,-475974879,qB8,qC3,qC7,8000,49469312066,23485684746,qG5,70530719934]⟩,⟨[Xkz,X0,Xd,X4,X8,Xh,X1c,Xu,X3f,X8c,Xj,Xv4,X7w,X1j,X6t,Xo],[2,qA8,19467489862,200,15720184326,10530721934,18935991098,34202655582,70949469550,qJ2,qB8,qC3,qB0,-132792435444,5651333428,49469304066]⟩,⟨[Xkz,X0,Xc,X4,X2,X3g,X1c,X3f,X8c,Xj,Xv4,Xb,Xeq,Xi,X2c,X25],[2,qA8,12221923285,200,qB5,30385985461,79707962020,70949469550,qJ2,qB8,qC3,qC7,qB0,60585714020,1834663307,33814881917]⟩,⟨[Xkz,X0,Xc,X4,X2,X1c,X3f,X8c,Xj,Xv4,Xb,X34,Xi,Xxy,Xbv,X1oy],[2,qA8,17365267969,200,qB5,18935991098,70949469550,qJ2,qB8,qC3,qC7,32100433689,31914176787,28551322154,34202655582,qB0]⟩,⟨[Xkz,X0,Xc,X4,X2,X3g,X1c,X2u,X3f,X8c,Xj,Xv4,Xb,Xi,X1oz,X25],[2,qA8,10387259978,200,qB5,24881995540,61361328950,3669326614,70949469550,qJ2,qB8,qC3,qC7,60585714020,qB0,35649545224]⟩,⟨[Xkz,X0,X9,X5,X4,X2,Xh,X3g,X1c,X3f,X8c,Xj,Xv4,Xb,Xam,Xcl],[6,qC0,47874791774,461131156068,600,qH0,563180352108,191931227822,546947690298,425402931370,-81135870657,qB6,qB7,27043403121,68699966178,qC5]⟩,⟨[Xkz,X0,X3l,X5,Xd,X4,X8,X27,X2,X10,Xh,X3g,Xu,X3f,Xf3,X2pi],[4,qG9,qH6,314759519940,86759747336,400,379434471,5313863068,31060934181,12272246590,28694768110,2319461174,63766388816,56877130012,11579675894,qH7]⟩,⟨[Xkz,X0,X3l,X5,Xd,X4,X8,X27,X2,X10,Xh,X3g,Xu,X3f,X20c,Xqy],[4,qG9,qH6,314759519940,86759747336,400,379434471,5313863068,31060934181,12272246590,28694768110,2319461174,63766388816,56877130012,qH7,11579675894]⟩,⟨[Xkz,X3l,X9,X1,X7,Xe,X4,Xa,X8,Xk,X10,X3g,X1c,Xu,Xvj,X1s,Xkn],[21,16489211382,181317398936,372785271528,qG6,qG6,2100,27897781107,165061935423,252216177723,257214623472,70744818629,-44980167585,14993918208,-194440131095,-168814138626,9378563250]⟩,⟨[Xkz,X3l,X9,X1,X7,Xe,X4,Xa,X8,Xk,X10,X3g,X1c,Xu,Xm0,X2n,Xkn],[21,16489211382,181317398936,372785271528,qG6,qG6,2100,27897781107,165061935423,252216177723,257214623472,70744818629,-44980167585,14993918208,-138168751553,56271379542,9378563250]⟩,⟨[Xkz,X3l,X9,X1,X7,Xe,X4,Xa,X8,Xk,X10,X3g,X1c,Xu,Xz0,Xqo,Xkn],[21,16489211382,181317398936,372785271528,qG6,qG6,2100,27897781107,165061935423,252216177723,257214623472,70744818629,-44980167585,14993918208,25625992469,168814138626,9378563250]⟩]
private theorem K3:FQ.allOk 16 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[⟨[Xkz,X0,X9,X1,X5,X1i,X7,Xe,X4,Xa,X8,X10,X3r,Xv,Xj,X16j,X20d,Xa2],[20,qD5,qI5,qI6,qI7,qI8,qC9,qC9,2000,26569315340,qI9,qJ0,262856839252,178838349104,qD9,qA9,qF2,qA9]⟩,⟨[Xkz,X0,X9,X1,X5,X1i,X7,Xe,X4,Xa,X8,X10,X3r,Xv,X16k,Xen,X3b,Xa2],[20,qD5,qI5,qI6,qI7,qI8,qC9,qC9,2000,26569315340,qI9,qJ0,262856839252,178838349104,qA9,qD9,qF2,qA9]⟩,⟨[Xkz,X0,X9,X1,X5,X1i,X7,Xe,X4,Xa,X8,X10,X3r,Xv,X14s,Xen,X16i,Xa2],[20,qD5,qI5,qI6,qI7,qI8,qC9,qC9,2000,26569315340,qI9,qJ0,262856839252,178838349104,qA9,qD9,qF2,qA9]⟩,⟨[Xkz,X9,X1,X5,X1i,X6k,X4,Xa,X8,X10,X30,X7j,X1d,X16l,Xnp,X2pj,Xa2],[18,94776497406,243933105333,45232073060,121406560588,4283773911,1800,23912383806,141481658934,95903248436,78756995643,144697833108,63869103186,14133609756,281620064970,8038768500,54327452256]⟩]
private theorem Ka:FQ.allOk 17 C5=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF6463x64:Rules53 .f 64 ⟨30000003000,30000003000,-17008199340,951949758,23782710275,-24734644033,951941758,0,8038768506,30000005000,1328465767,7860092163,-16538743677,100,785200542,0,446598250⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have t:=h.q.hv.2
  have x:=h.q.hv.1
  have o:=h.limit
  have d:=h.q.hr
  have u2:=h.q.he.1
  have u3:=h.pay.pole.1
  have u5:=hz.hw
  have u6:=h.q.hi
  have u7:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact j0 K9 0 ζ m u6 h.b0 h.so h.cz u7 u3 un ue ezr kwz t0 l0 y0
  ·rcases h.noGPay with y|⟨y,u9⟩|y;exact w0 K1 0 ζ m n u2 x t h.cz u7 um ut erz az t0 y0 y;exact w0 K1 1 ζ m n u2 x t d h.cz h.pay.floor av ezr erz t0 y0 u9;rcases h.zeros60 with ⟨l,u0⟩|⟨l,u0⟩|⟨l,u0,u4,u1⟩|⟨l,u0,u4,u1⟩|⟨l,u0,u4,u1⟩|⟨l,u0,u4,u1⟩|⟨l,u0,u4,u1⟩;exact w0 K1 2 ζ m n u2 x t h.cz av ezr erz az t0 y0 y u0;exact w0 K1 3 ζ m n x t h.cz o u3 ut ez ezr t0 y0 y u0;exact w0 K1 4 ζ m n x t h.cz o ut erz u5 t0 y0 y l u1;exact w0 K1 5 ζ m n x t h.cz o u3 un ez ezr t0 y0 y u1;exact w0 K1 6 ζ m n x t h.cz re ut erz u5 t0 y0 l u4 u1;rcases h.neg hz with s|⟨s,v0⟩;rcases h.zero67 with j|j|j|⟨j,u8⟩|j|j|j;exact FQ.f1 Yy 0 l j;exact FQ.f3 Y4 0 u0 j;exact w0 K1 7 ζ m n u2 x h.cz o ut ez erz t0 y0 l u1 j;exact w0 K1 8 ζ m n t d h.cz o re ut ezr t0 y0 l j u8;exact w0 K1 9 ζ m n u2 t d h.cz ut ezr u5 t0 y0 l u1 j;exact w0 K1 10 ζ m n x t d h.cz o re ut u5 t0 y0 l j;exact w0 K1 11 ζ m n x t d h.cz o ut ezr u5 t0 y0 l j;rcases h.zero67 with j|j|j|⟨j,u8⟩|j|j|j;exact FQ.f1 Yy 0 l j;exact FQ.f3 Y4 0 u0 j;exact w0 K1 12 ζ m n u2 u6 d h.cz o u3 un ezr t0 y0 s j;exact w0 K1 13 ζ m n u2 t d h.cz o u3 ut ezr t0 y0 s u8;exact w0 K1 14 ζ m n u2 u6 d h.q.ha h.cz u3 ut ezr t0 y0 s j;exact w0 K1 15 ζ m n u2 t d h.cz o u3 ut ezr t0 y0 s j;exact w0 K7 0 ζ m n u2 t d h.cz o u3 ut ezr t0 y0 s j;rcases h.zero67 with s|s|s|⟨s,v0⟩|s|s|s;exact FQ.f1 Yy 0 l s;exact FQ.f3 Y4 0 u0 s;exact w0 K7 1 ζ m n u2 x t h.cz o ut erz t0 y0 l u1 s;exact w0 K7 2 ζ m n x t d h.cz o u3 ut ezr t0 y0 s v0;exact w0 K7 3 ζ m n x t d h.cz ut ezr u5 t0 y0 l u1 s;exact w0 K1 10 ζ m n x t d h.cz o re ut u5 t0 y0 l s;exact w0 K7 4 ζ m n x t d h.cz o re ut u5 t0 y0 l s
  ·have tf:4*(k-r+w)≤ -64:=by clear ζ;omega
   rcases h.fix with y|⟨y,u9,v1⟩;rcases splitGap53 h.q.hp (by decide) 7 with l|l;exact FQ.f6 Y10 0 x ez kwz tf l;rcases splitMultiple53 hb0 (by decide) (-2) with s|s;exact j0 K9 1 ζ m n h.q.he.2 u6 h.cz u7 ut ez kz kwz y0 y s;rcases h.neg hz with j|⟨j,u8⟩;exact j0 K9 2 ζ m n u6 h.cz u7 ut ez kz y0 y l s j;exact j0 K9 3 ζ m n u6 h.cz u7 ut ez y0 y l s j u8;rcases h.uCases with l|⟨l,u0,u4,u1,v2⟩;exact j0 K9 4 ζ m n h.q.he.2 u6 h.b0 h.so h.cz u7 kwz tf y0 y u9 l;exact w0 K7 5 ζ m n h.q.he.2 h.cz u7 uk ez kwz tf y0 u9 v1 l u4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,l⟩|⟨m,l⟩;rcases hf with s|s;rcases more (by clear ζ;omega) with j|j;exact q0 K2 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz n ut av cm hg l s j;exact w0 K7 6 ζ h.q.hL h.q.hi h.b0 h.so h.cz n un ut uv cm hg ie m l j;rcases more (by clear ζ;omega) with j|j;exact q0 K2 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz n h.pay.pole.1 av cm hg m l j;exact w0 K7 6 ζ h.q.hL h.q.hi h.b0 h.so h.cz n un ut uv cm hg ie m l j;exact w0 K7 7 ζ h.q.hL h.q.hi h.b0 h.so h.cz n ut uv cm hg ie gr her m l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pos
  have m:=h.q.hi
  have x:=h.q.hc
  have o:=h.q.he.1
  have d:=h.pay.pole.1
  have u2:=h.q.hv.1
  have u4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact FQ.f17 Ka 0 ζ x o m u2 h.q.ha h.b0 h.so h.cz l d av hg hk hL wax0 wax1 j;exact q0 K2 2 ζ x m u4 h.b0 h.so h.cz l ut uv hg ie hk hL wax0 wax1 j;rcases nu with j|j;exact FQ.f17 Ka 1 ζ x o m u2 h.q.ha h.b0 h.so h.cz l d av hg hk wax0 wax1 wax3 j;exact q0 K2 3 ζ x m u4 h.b0 h.so h.cz l ut uv hg ie hk wax0 wax1 wax3 j;rcases nu with j|j;exact FQ.f17 Ka 2 ζ x o m u2 h.q.ha h.b0 h.so h.cz l d av hg hk wax0 wax1 wax3 j;rcases splitGap53 h.q.hp (by decide) 15 with n|n;exact q0 K2 4 ζ x h.q.he.2 u4 h.b0 h.so h.cz l um ut hg hk wax0 wax1 wax3 j n;rcases step53 k 10 with s|s;exact w0 K7 8 ζ x u2 h.b0 h.so h.cz l um ut ie hk g0x0 wax1 wax3 n s;rcases h.fix with u1|⟨u1,u6,u8⟩;exact w0 K7 9 ζ x o m h.cz l ut ie hk g0x0 wax1 wax3 n s u1;rcases h.cash67 with u5|⟨u5,u7⟩;exact FQ.f1 Yy 1 u1 u5;exact q0 K2 5 ζ x o m h.cz l av hk g0x0 wax1 wax3 n s u1 u6 u7;exact w0 K7 10 ζ x o m h.q.hr h.q.hs h.cz l d ur hk rv g0x0 wax0 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact FQ.f17 Ka 3 ζ o m u2 h.q.ha h.q.hs h.cz l d av ur cm hs lmu g0x0 y j;rcases nearDiv53 nuq with n|⟨n,u3⟩;exact q0 K2 6 ζ m u4 h.b0 h.so h.cz l ut uv cm ie hk lmu g0x0 y j n;rcases h.bucket hg with s|⟨s,u0⟩|⟨s,u0⟩|⟨s,u0⟩;exact FQ.f1 Yy 2 g0x0 s;exact q0 K2 7 ζ o m h.q.hr h.q.hs h.cz l d ur hk rv g0x0 y n u3 u0;exact q0 K2 8 ζ o m h.q.hr h.q.hs h.cz l d ur hk rv y n u3 s u0;exact q0 K2 9 ζ o m h.b0 h.so h.cz l d ur cm hk rv y j n u3 u0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.hc
  have t:=h.q.hv.1
  have d:=h.pay.pole.1
  have u0:=h.pay.pos
  have u1:=h.q.hL
  have u3:=h.q.he.1
  have u4:=h.q.hi
  have u5:=high.w2
  have u6:=h.q.hv.2
  have u7:=h.q.ha
  have v1:=h.q.he.2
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
   ·exact FQ.f8 Y11 0 t u6 u7 h.b0 h.so hg hw l wax0
   ·exact FQ.f8 Y11 1 t u6 u7 h.b0 h.so hg hw l wax0
   ·exact q0 K2 10 ζ m t u7 h.b0 h.so h.cz u0 d av hg ie hw l wax0 wax1 wax2
   ·rcases step53 r 57 with j|j;exact q0 K2 11 ζ m u1 t u7 h.b0 h.so h.cz u0 d av hg ie l wax0 wax1 j;rcases h.vCases with n|⟨n,u8,v7,v8,v9,v6⟩;rcases h.uCases with s|⟨s,u9,v2,v3,y3⟩;exact w0 K7 11 ζ m u1 u3 u4 h.b0 h.so h.cz u0 d g0x0 wax0 wax1 j n s;exact q0 K2 12 ζ m u1 u3 u4 t h.b0 h.so h.cz u0 um hg l wax0 wax1 u9 v2;exact q0 K2 13 ζ m u1 u4 h.b0 h.so h.cz u0 d hg ie l wax0 wax1 n u8 v6
   ·exact q0 K2 14 ζ m u3 u4 t u7 h.b0 h.so h.cz u0 d av hg l wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) 22 with j|j;exact q0 K2 15 ζ m u1 t h.b0 h.so h.cz u0 d un av hg la l wax0 wax2 j;exact q0 K3 0 ζ m u1 u3 u4 h.b0 h.so h.cz u0 ut av ie l g0x0 wax0 wax2 j
   ·rcases h.mains60 high with ⟨j,x⟩|⟨j,x,v0,u2⟩|⟨j,x,v0,u2⟩|⟨j,x,v0,u2,y0⟩|⟨j,x,v0,u2,y0⟩;rcases h.cash67 with n|⟨n,u8⟩;exact FQ.f1 Yy 1 j n;exact q0 K3 1 ζ m u3 u4 t h.cz av lm l u5 g0x0 wax0 wax1 wax2 j u8;rcases splitGap53 h.q.hp (by decide) 20 with n|n;exact FQ.f6 Y10 1 v1 t u6 u7 hg lm n;rcases step53 r 42 with s|s;exact FQ.f5 Yz 0 u7 hg l x n s;rcases h.vCases with o|⟨o,y1,y4,y5,y6,y2⟩;rcases step53 p 158 with v4|v4;exact q0 K3 2 ζ m t u6 h.cz ut ie l g0x0 wax0 wax1 wax2 j v0 u2 v4;rcases step53 i 0 with v5|v5;exact q0 K3 3 ζ m h.cz ut lm l g0x0 wax0 wax1 wax2 j x u2 s o v5;exact q0 K3 4 ζ m h.cz ut ie l g0x0 wax0 wax1 wax2 j x s o v4 v5;exact q0 K3 5 ζ m u6 h.cz d ie l u5 g0x0 wax0 wax1 wax2 u2 o y1 y2;rcases h.vCases with n|⟨n,u8,v7,v8,v9,v6⟩;rcases h.highCash64 high with ⟨s,u9⟩|s|⟨s,u9,v2,v3⟩|⟨s,u9,v2,v3⟩;exact FQ.f1 Yy 0 j s;rcases step53 i 0 with o|o;exact q0 K3 6 ζ m v1 h.cz ut lm l g0x0 wax0 wax1 wax2 j u2 n s o;exact FQ.f3 Y4 1 v1 x n o;exact q0 K3 7 ζ m v1 h.cz ut l g0x0 wax0 wax1 wax2 j x n u9 v2 v3;rcases step53 i 0 with o|o;exact q0 K3 8 ζ m v1 h.cz ut lm l high.w5 g0x0 wax0 wax1 wax2 j n v3 o;exact FQ.f3 Y4 1 v1 x n o;exact FQ.f6 Y10 2 v1 u4 u5 v0 n u8;exact q0 K3 9 ζ m u3 t h.cz ut ie lm l g0x0 wax0 wax1 wax2 j x u2;exact q0 K3 9 ζ m u3 t h.cz ut ie lm l g0x0 wax0 wax1 wax2 j x u2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact q0 K3 10 ζ m u1 t u6 h.cz d h.pay.floor ut av ie lm u5 g0x0 wax0 y7
    ·exact q0 K3 11 ζ m u1 t u6 h.cz d h.pay.floor ut av ie lm u5 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 K3 12 ζ u1 u3 u4 h.b0 h.so h.cz u0 d un av lm l u5 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 K3 13 ζ u1 u3 u4 h.b0 h.so h.cz u0 d un av lm l u5 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 K3 14 ζ u1 u3 u4 h.b0 h.so h.cz u0 d un av lm l u5 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF6463x64

section ProofsLocalPay71ScoreCaseP32x60x824
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C6:List FQ.C:=[⟨[X25,Xho,Xtf],[2,1,1]⟩,⟨[Xw,Xho,Xq9],[1,1,1]⟩]
private theorem Kb:FQ.allOk 2 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[⟨[X3ob,Xek,X10u,X10t,X2bd],[1,-4,4,4,4]⟩,⟨[X2pk,X3oc,X1u1,X3od,X7f,X1u2],[12,1,6,10,-6,2]⟩]
private theorem Ke:FQ.allOk 5 C7=true:=by decide +kernel
@[reducible] private noncomputable def C8:List FQ.C:=[⟨[X1,Xdx,Xdy,X2pl,X16f],[4,4,4,1,4]⟩,⟨[Xw,X1cw,Xbq,X1cx,X1cy,Xek,Xk9],[10,12,-6,1,10,-6,2]⟩,⟨[Xw,X7,X22,X1f,Xgp,X3oe,X2pm],[5,3,3,3,1,-4,6]⟩]
private theorem Kc:FQ.allOk 6 C8=true:=by decide +kernel
@[reducible] private noncomputable def C9:List FQ.C:=[⟨[Xw,Xqn,Xe6,X1p0,X3of,X1j,X60,X3og],[3,1,-1,1,-2,-5,-1,3]⟩]
private theorem Kg:FQ.allOk 7 C9=true:=by decide +kernel
@[reducible] private noncomputable def Ca:List FQ.C:=[⟨[Xw,X7,X5,X1dw,Xnv,Xmf,X1f8,X2be,X1kz],[7,5,2,2,6,-3,1,1,3]⟩,⟨[Xw,X7,X22,X1f,X4f,Xnv,Xmf,X1f8,X2be,Xkw],[10,14,6,2,2,12,-6,1,10,6]⟩]
private theorem Kf:FQ.allOk 9 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[⟨[Xua,X0,X9,X5,Xd,X6,Xe,X8,Xm,X2e,X3,X4,Xj,Xjq,Xzn],[6,qC2,15920188294,5575145954,qI1,qA7,qA1,qB1,qC6,qI2,qB2,qC1,qB3,27095289001,27095253001]⟩,⟨[Xua,X0,X5,Xd,Xg,Xe,X8,X1e,Xm,X2e,X3,X4,Xj,X5h,Xjp],[2,qB4,131684275504,qH3,29954966018,qA3,qA2,3725033569,qI3,-23817998580,qA4,qA5,qA6,qG2,qA7]⟩,⟨[Xua,X0,X9,Xg,X6,X8,X1w,Xm,Xf,X3,X4,Xj,X5h,Xj9,Xi],[1,qE1,851378359,2217105360,qH4,qD0,1909002289,308091071,3668396288,qE3,qF8,qE4,6000,4182433277,16617046852]⟩,⟨[Xua,X0,X5,Xd,Xg,Xe,X8,Xa,Xk,Xm,X2e,X3,X4,Xj,Xjp],[1,qE1,69567171321,25577392579,14977483009,qH4,qD0,6000,3725021569,3125109000,-11908999290,qE3,qF8,qE4,36972354880]⟩,⟨[Xua,X0,X9,X1,Xg,X6,X8,X19,Xf,X3,X4,Xj,X3t,Xj9,Xi],[2,qB4,1086574576,3818004578,qB9,qA3,qA2,qG7,7336792576,qA4,qA5,qA6,qI3,12182871132,34466457988]⟩,⟨[Xua,X0,X9,Xg,X6,Xe,Xk,X19,Xl,Xm,X2e,X3,X4,Xft,X1p1],[6,qC2,18707551271,2787572977,qA7,qA1,48615432048,36000,qI1,31883269317,qI2,qB2,qC1,qB1,qB3]⟩,⟨[Xua,X0,Xl0,Xlo,X9,X6,X8,Xk,X19,Xl,Xm,Xf,X16,X9h,X2pn],[2,qB4,qA4,qA5,22502236847,qA3,qA2,5050416862,qG2,8364866554,qB9,15337195431,4182468277,qF9,qA6]⟩,⟨[Xua,X0,Xl0,Xlo,X9,X6,Xk,X19,Xl,Xm,Xf,X16,X9h,Xft,X1p1],[2,qB4,qA4,qA5,22502236847,qA3,5050416862,qG2,8364866554,qB9,15337195431,4182468277,qF9,qA2,qA6]⟩,⟨[Xua,X0,Xl0,Xlo,X9,X5,Xg,X6,X8,X19,Xl,Xm,Xf,X1jh,X2po],[2,qB4,qA4,qA5,24159496693,3314519692,2525208431,qA3,qA2,qG2,8364866554,qI3,qA1,qF3,qA6]⟩,⟨[Xua,X0,Xl0,X9,X6,X8,X19,Xr,X1w,Xl,X4i,X2i,Xql,X33,X3s],[12,3858865704,3212858244,42990248496,186928746936,17784639036,72000,13572388064,16729825108,80491556496,100388157140,30302357172,18580778157,609816060,4091127240]⟩,⟨[Xua,X0,Xl0,Xlo,X9,X6,X19,Xr,X1w,Xl,X4i,X2i,Xql,Xft,X1p1],[12,3858865704,3212858244,609816060,42990248496,186928746936,72000,13572388064,16729825108,80491556496,100388157140,30302357172,18580778157,17784639036,4091127240]⟩,⟨[Xua,X0,Xl0,Xlo,Xd,X6,Xe,X8,X19,X1w,Xl,X2i,Xvy,Xi,X2pp],[4,1286288568,1070952748,203272020,14330082832,52663385748,9646196564,5928213012,24000,10100737724,12500436000,19746982288,1363709080,32864781192,4829883639]⟩,⟨[Xua,X0,Xl0,Xlo,X9,X5,Xd,Xe,X8,Xvy,Xec,X1p2,Xo,X5h,Xjp],[2,qB4,qA4,qA5,29954966018,qJ3,qH3,qA3,qA2,qA6,36205184018,6636354185,qD7,qG2,qA7]⟩,⟨[Xua,X0,Xl0,Xlo,X1,X6,Xe,X8,X11z,Xvy,Xi,Xec,Xo,X5h,Xj9],[4,1286288568,1070952748,203272020,17510293756,59909932036,2399650276,5928213012,1704774639,1363709080,88681485176,12500436000,10100737724,24000,31840376588]⟩,⟨[Xua,X0,Xl0,Xlo,X9,X5,Xd,Xe,X8,Xa,Xvy,Xec,X1p2,Xo,Xjp],[2,qB4,qA4,qA5,29954966018,qJ3,qH3,qA3,qA2,qG2,qA6,36205184018,6636354185,qB9,qA7]⟩,⟨[Xua,X0,Xl0,Xlo,X1,X6,Xe,X8,Xa,X11z,Xvy,Xi,Xec,Xo,Xj9],[4,1286288568,1070952748,203272020,17510293756,59909932036,2399650276,5928213012,24000,1704774639,1363709080,88681485176,12500436000,10100785724,31840376588]⟩]
private theorem K4:FQ.allOk 14 Cb=true:=by decide +kernel
@[reducible] private noncomputable def Cc:List FQ.C:=[⟨[Xua,X0,Xl0,Xlo,Xd,X6,X8,X1w,Xl,X11z,Xvy,Xi,Xec,X41,Xjq],[1,qE1,qE3,qF8,3582520708,qH4,qD0,qG8,599912569,576171802,qE4,20387588293,qG7,7234635423,6000]⟩,⟨[Xua,X0,Xl0,Xlo,X1,X6,X8,Xa,X11z,Xvy,X1j,Xel,Xo,X3z,X2o],[4,1286288568,1070952748,203272020,22309594308,62309582312,5928213012,24000,4829883639,1363709080,98280086280,24570056570,10100785724,12500436000,qC6]⟩,⟨[Xua,X0,Xl0,Xlo,X9,Xd,X6,X8,Xa,X4i,Xvy,X1j,Xo,X65,X2bf],[1,qE1,qE3,qF8,1704774639,1877746069,qH4,qD0,6000,7455144646,qE4,7781986209,qG7,2304687208,4829883639]⟩]
private theorem Kd:FQ.allOk 14 Cc=true:=by decide +kernel
@[reducible] private noncomputable def Cd:List FQ.C:=[⟨[Xua,X0,X1,X6,X8,Xa,X2e,X3,X4,Xj,Xd0,X1j,Xgb,Xo,X3z,X5c],[1,qE1,5577398577,qH4,qD0,6000,-15851267420,qE3,qF8,qE4,qG8,24570021570,qG8,qG7,3125109000,qD1]⟩,⟨[Xua,X0,X9,Xd,X6,Xe,X8,Xa,Xk,Xm,X2e,X3,X4,Xj,Xqz,X7v],[6,qC2,13132615317,qI1,qA7,qA1,qB1,36000,48615360048,31883269317,8065859974,qB2,qC1,qB3,5575145954,2787572977]⟩,⟨[Xua,X0,Xl0,Xlo,Xc,X6,Xe,X8,Xa,Xl,X11z,Xvy,Xi,Xo,Xqz,X7v],[3,964716426,803214561,152454015,6587859023,36972354880,qG8,4446159759,18000,2787467977,7956268016,1022781810,31883269317,7575589293,qC6,qA0]⟩,⟨[Xi2,X33,X3s,Xc,X1,Xd,X6,Xe,X3,Xk,X19,X1w,Xr1,Xft,X20f,Xvv],[1,qE3,qF8,3125104000,8643643030,15351272738,13272708370,2304687208,qD0,320585799,6000,2845770230,qE1,6712375034,qE4,4829883639]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X7,X6,Xe,X3,X19,Xr,Xr1,Xft,X1ji,Xlh,Xvv],[6,qB2,qC1,18750624000,54190368002,qH5,87889299514,qA1,qB1,36000,15151106586,qC2,51657331124,622678505,qB3,qC6]⟩,⟨[Xi2,X3s,Xc,Xd,X7,X6,Xe,X3,X19,Xr,Xr1,Xft,Xvf,X4,Xlh,Xvv],[6,qC1,18750624000,54190368002,qH5,87889299514,qA1,qB1,36000,15151106586,qC2,51657331124,622678505,qB2,qB3,qC6]⟩,⟨[Xi2,X33,X3s,Xc,X1,Xd,X6,X3,X19,Xr,Xr1,Xjn,Xxr,X4r,X1sb,Xlh],[1,qE3,qF8,2702908187,24666865025,20356053887,15155199765,qD0,6000,qI3,qE1,422195813,2947392244,8071048602,1311760985,qE4]⟩,⟨[Xi2,X0,X6,Xe,X3,X1e,X19,X1w,Xh,Xv,X1d,Xow,X1jm,X1u3,X12v,Xi],[1,qE1,13206603873,2370791705,qD0,4936745572,6000,qI3,1811641572,1175332275,40757436,3268964386,qE3,qF8,qE4,13112183434]⟩,⟨[Xi2,X0,X1,X6,Xe,X3,Xa,Xh,Xv,Xow,X1jm,X1u3,X12v,X1j,Xo,X9y],[3,964716426,5172641170,36972354880,qG8,4446159759,18000,7960109147,1245357010,9806893158,803214561,152454015,1022781810,26710628147,7575589293,qA0]⟩,⟨[Xi2,X0,X33,X1,X6,Xe,X3,Xk,X19,Xr,Xh,Xow,Xgz,Xj,Xxx,Xyd],[6,qC2,qB2,10345282340,qA7,qA1,qB1,38270149708,36000,53421256294,15920218294,19613786316,622678505,qC1,qB3,qC6]⟩,⟨[Xi2,X0,X3s,Xc,Xd,X7,X6,X3,X19,Xr,Xu,X7x,Xow,Xfe,X4,Xxx],[2,qB4,qA5,1427117718,14241922266,5877055712,37031846868,qA2,qG2,qD7,7461938003,2411545141,16184109336,qF9,qA4,qA6]⟩,⟨[Xi2,X0,X33,X3s,Xc,Xd,X7,X6,X3,X19,Xr,Xu,X7x,Xow,Xlh,X17z],[2,qB4,qA4,qA5,1427117718,14241922266,5877055712,37031846868,qA2,qG2,qD7,7461938003,2411545141,16184109336,qA6,qF3]⟩,⟨[Xi2,X9,X6,Xe,X3,Xh,X116,Xs0,X74,X1l0,X4,X5w,Xi,Xo,X5h,Xg8],[6,10345282340,qA7,qA1,qB1,qI1,18327497748,qB4,qB3,622678505,qB2,qC1,63766538634,15151106586,36000,qC6]⟩,⟨[Xi2,X9,X6,Xe,X3,Xa,Xh,X116,Xs0,X74,X1l0,X4,X5w,Xi,Xo,Xg8],[6,10345282340,qA7,qA1,qB1,36000,qI1,18327497748,qB4,qB3,622678505,qB2,qC1,63766538634,15151178586,qC6]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X7,X6,X3,X19,Xr,Xu,X7x,X116,Xs0,X74,X2pq],[2,qA4,qA5,1427117718,14241922266,5877055712,37031846868,qA2,qG2,qD7,7461938003,2411545141,15755346480,214381428,qA6,qF3]⟩]
private theorem K0:FQ.allOk 15 Cd=true:=by decide +kernel
@[reducible] private noncomputable def Ce:List FQ.C:=[⟨[Xi2,X33,X3s,Xc,X1,Xd,X6,Xe,X3,Xk,X19,X10,Xr1,Xft,Xb3,X20f,Xbd],[5,qD2,qE5,qE6,1132518754,17335246147,qE7,qD1,qD3,39380341286,30000,qA0,1607860710,19933881074,1703499262,qD4,qA0]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X6,Xe,X3,Xk,X19,Xr,X10,Xr1,Xft,X1ji,Xlh,Xbd],[5,qD2,qE5,qE6,qG0,qE7,qD1,qD3,40512860040,30000,1132518754,qA0,1607860710,19933881074,qD8,qD4,qA0]⟩,⟨[Xi2,X3s,X1i,X6,X3,X19,X10,Xr1,Xh,Xjn,X1a9,X4r,Xvf,X4,Xlh,Xbd,Xi],[6,qC1,3791807870,81283780884,qB1,36000,qD7,qC2,3077386290,12180592584,9647417706,18678797520,-3046857057,qB2,qB3,8842176732,90570003932]⟩,⟨[Xi2,X3s,Xc,X1,Xd,X6,Xe,X3,Xk,X19,X10,Xr1,Xvf,X4,Xlh,Xbd,X20g],[6,qC1,18750624000,37240008438,48709728880,70997317516,22467055952,qB1,11375423610,36000,8842176732,qC2,2096374627,qB2,qB3,8842176732,19933881074]⟩,⟨[Xi2,X0,Xc,X6,Xe,X3,Xk,X19,Xr,Xft,Xh,Xv,X4,X5w,X205,X88,Xiu],[6,qC2,58996402248,qA7,qA1,qB1,qH5,36000,29095696340,49727898272,40245778248,qI2,qB2,qC1,qA0,qB3,qA0]⟩,⟨[Xi2,X0,Xc,X6,Xe,X3,Xk,X19,Xr,Xft,Xh,Xv,X207,Xw9,Xj,X20h,Xiu],[6,qC2,58996402248,qA7,qA1,qB1,qH5,36000,29095696340,49727898272,40245778248,qI2,qA0,qB2,qC1,qB3,qA0]⟩,⟨[Xi2,X0,Xc,X6,Xe,X3,Xk,X19,Xr,Xft,Xh,Xv,X208,Xw9,Xn4,X12v,Xiu],[6,qC2,58996402248,qA7,qA1,qB1,qH5,36000,29095696340,49727898272,40245778248,qI2,qA0,qB2,qC1,qB3,qA0]⟩,⟨[Xi2,Xc,Xd,X6,Xe,X3,X19,Xr,X1r,Xr1,Xv,X3o,X1u4,X1l1,X1p3,X2pr,Xiu],[3,7194981061,10970263308,36972354880,qG8,4446159759,18000,5395222354,2180330939,964716426,1245357010,9152625816,803214561,152454015,3162752052,1022781810,3001232196]⟩,⟨[Xi2,X0,X3s,X5,Xd,Xe,X3,X19,X10,Xft,Xh,X5e,X7k,X36,Xvf,X4,Xlh],[9,2894149278,457362045,281883690192,110550247716,41681745872,13338479277,54000,7575553293,84245241442,21131471165,49257407165,128146011967,-56832960458,31763846495,2409643683,3068345430]⟩,⟨[Xi2,X0,X33,X3s,Xc,Xd,X7,X6,Xe,X3,X19,X10,Xft,X5e,X36,Xuo,X1ds],[15,4823582130,4016072805,762270075,7496218714,91386079727,42777897548,170923909515,26754239131,22230798795,90000,12625922155,54978061092,39380341286,-52006263441,10224406836,5113909050]⟩,⟨[Xi2,X0,Xc,Xd,X7,X6,Xe,X3,X19,X10,Xft,X5e,X36,X13v,X4,X5w,X74],[15,4823582130,7496218714,91386079727,42777897548,170923909515,26754239131,22230798795,90000,12625922155,54978061092,39380341286,-52006263441,10224406836,4016072805,762270075,5113909050]⟩,⟨[Xi2,X0,X33,X5,Xd,X1i,X3,Xa,Xft,Xh,X5e,X36,Xgz,Xj,Xxx,Xo,X1na],[1,qE1,qE3,16584766587,5336403212,5817563724,qD0,6000,23943558640,4663593789,7788697789,-13606261513,2371490003,qF8,qE4,qG7,16898628806]⟩,⟨[Xi2,X0,X33,Xc,X1,X6,X3,Xa,X36,Xow,Xgz,Xj,Xxx,Xi,Xo,Xzj,X2c],[2,qB4,qA4,6250208000,11154797154,qA3,qA2,qG2,qA1,45577256188,qF9,qA5,qA6,49140043140,qB9,44089720278,qA1]⟩,⟨[Xi2,X0,X33,Xc,X5,Xd,Xe,X3,Xa,Xft,X36,Xgz,Xj,Xxx,X124,Xo,Xxy],[2,qB4,qA4,117934443502,qJ3,qH3,qA3,qA2,qG2,141351490748,-73944709760,12531677795,qA5,qA6,111684235502,qB9,qA7]⟩,⟨[Xi2,X0,X33,X3s,Xd,X6,X3,X19,X10,Xh,X4p,X36,Xu,Xow,Xzk,Xlh,Xi],[6,qC2,qB2,qC1,29375952816,93464373468,qB1,36000,qD7,769015708,19519639708,53508550262,5050440862,48552328008,9137153349,qB3,92023028586]⟩,⟨[Xi2,X0,X33,X3s,Xc,Xd,X6,X3,Xa,X36,Xu,Xow,Xzk,Xlh,X1j,X6t,Xo],[2,qB4,qA4,qA5,6250208000,3541776272,qA3,qA2,qG2,qI4,14696573426,16184109336,qF3,qA6,-13188026836,qI4,qB9]⟩]
private theorem K5:FQ.allOk 16 Ce=true:=by decide +kernel
@[reducible] private noncomputable def Cf:List FQ.C:=[⟨[Xi2,X33,X3s,Xd,X6,Xe,X3,Xa,Xh,X5e,X36,X190,X5r,X74,Xi,Xo,X2bg],[5,qD2,qE5,14492826246,38506696604,4709438992,qD3,30000,1709901147,qA0,qC4,qF1,qG1,qD4,qE8,qE9,qD8]⟩,⟨[Xi2,X3s,Xd,X6,Xe,X3,Xa,Xh,X5e,X36,X190,X5r,X74,Xi,Xo,X2bh,X4],[5,qE5,14492826246,38506696604,4709438992,qD3,30000,1709901147,qA0,qC4,qF1,qG1,qD4,qE8,qE9,qD8,qD2]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X6,X3,Xa,X4p,X36,Xu,X190,X5r,X74,Xi,Xo,X2bi],[2,qA4,qA5,1427117718,8364866554,qA3,qA2,qG2,qI4,14469270846,qB9,15540965052,-643144284,qA6,20573605138,qB9,qF3]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X6,Xe,X3,X17,X36,X190,X5r,X74,Xi,Xjq,X6i,X2bg],[5,qD2,qE5,qE6,qG0,qE7,qD1,qD3,qE9,qC4,qF1,qG1,qD4,qE8,30000,qA0,qD8]⟩,⟨[Xi2,X3s,Xc,Xd,X6,Xe,X3,X17,X36,X190,X5r,X74,Xi,Xjq,X6i,X2bh,X4],[5,qE5,qE6,qG0,qE7,qD1,qD3,qE9,qC4,qF1,qG1,qD4,qE8,30000,qA0,qD8,qD2]⟩,⟨[Xi2,X33,X3s,Xd,X6,X3,X17,Xh,X4p,X36,X190,X5r,X74,Xi,Xjq,X6i,X2bi],[2,qA4,qA5,9791984272,qA3,qA2,qB9,1098078713,7348286713,qA1,15540965052,-643144284,qA6,38249980155,qG2,qG7,qF3]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X6,Xe,X3,Xa,X36,X190,X5r,X74,X1j,X6t,Xo,X2bg],[5,qD2,qE5,qE6,qG0,qE7,qD1,qD3,30000,qC4,qF1,qG1,qD4,qE8,qC4,qE9,qD8]⟩,⟨[Xi2,X3s,Xc,Xd,X6,Xe,X3,Xa,X36,X190,X5r,X74,X1j,X6t,Xo,X2bh,X4],[5,qE5,qE6,qG0,qE7,qD1,qD3,30000,qC4,qF1,qG1,qD4,qE8,qC4,qE9,qD8,qD2]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X6,X3,Xa,X36,Xu,X190,X5r,X74,X1j,X6t,Xo,X2bi],[2,qA4,qA5,6250208000,3541776272,qA3,qA2,qG2,qI4,14696573426,15540965052,-643144284,qA6,-13188026836,qI4,qB9,qF3]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X7,X6,Xe,X3,X19,X10,X5e,X36,X116,Xs0,X74,X2ps],[15,4016072805,762270075,7496218714,91386079727,42777897548,170923909515,26754239131,22230798795,90000,12625922155,39380341286,-52006263441,-58193782512,1607860710,5113909050,10224406836]⟩,⟨[Xi2,X1,X3,Xa,X4p,X5e,X36,X116,Xs0,X74,X1l0,X4,X5w,Xi,Xo,X34,X2m],[9,62920557521,13338479277,54000,14128316976,22726767879,19658183049,10294344816,964716426,3068345430,-2342346084,2409643683,457362045,133132838899,22726767879,2909716285,94743024444]⟩,⟨[Xi2,X5,Xd,X6,Xe,X3,Xa,Xh,X36,X116,Xs0,X74,X1l0,X4,X5w,Xo,Xam],[2,117427856298,19665467416,1534341724,29620449432,qA2,qG2,28420634294,-34670842294,-63232518672,214381428,qA6,11764506933,qA4,qA5,qB9,qC6]⟩,⟨[Xi2,Xc,Xd,X6,Xe,X3,X17,X36,X116,Xs0,X74,X1l0,X4,X5w,Xi,Xjq,X6i],[5,qE6,qG0,qE7,qD1,qD3,qE9,qC4,-19397927504,535953570,qD4,qD8,qD2,qE5,qE8,30000,qA0]⟩,⟨[Xi2,X1,X6,X3,Xa,Xh,X36,X116,Xs0,X74,X1l0,X4,X5w,X1j,X6t,Xo,X2bj],[2,48994309432,qA3,qA2,qG2,37839512278,qA1,45148493332,214381428,qA6,qF9,qA4,qA5,11300530862,qA1,qB9,44089720278]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X6,Xe,X3,X19,X10,X4p,X5e,X36,Xu,X2pt,X123,X74],[21,5622501927,1067178105,46691424646,59495875541,245216674545,46011514293,31123118313,126000,17676291017,987200204,17948559150,-32663249555,45739498160,627047820,6753014982,7159472670]⟩]
private theorem K6:FQ.allOk 16 Cf=true:=by decide +kernel
@[reducible] private noncomputable def Cg:List FQ.C:=[⟨[Xi2,X0,Xc,X6,Xe,X3,Xk,X19,Xr,X10,Xft,Xh,Xv,X4,X5w,X120,X88,X16m],[20,6431442840,127312989572,223368471004,88179440556,29641065060,162051440160,120000,4530075016,69341684588,73304081456,64810909572,54530169792,5354763740,1016360100,qA0,6818545400,qA0]⟩,⟨[Xi2,X0,Xc,X6,Xe,X3,Xk,X19,Xr,X10,Xft,Xh,Xv,X121,Xw9,Xj,X20h,X16m],[20,6431442840,127312989572,223368471004,88179440556,29641065060,162051440160,120000,4530075016,69341684588,73304081456,64810909572,54530169792,qA0,5354763740,1016360100,6818545400,qA0]⟩,⟨[Xi2,X0,Xc,X6,Xe,X3,Xk,X19,Xr,X10,Xft,Xh,Xv,Xye,Xw9,Xn4,X12v,X16m],[20,6431442840,127312989572,223368471004,88179440556,29641065060,162051440160,120000,4530075016,69341684588,73304081456,64810909572,54530169792,qA0,5354763740,1016360100,6818545400,qA0]⟩,⟨[Xi2,Xc,Xd,X7,X6,Xe,X3,Xk,X19,X10,Xr1,Xv,X4,X5w,X2bk,X1p3,X2pu,X16m],[20,62502080000,69340984588,4530075016,227898546020,88179440556,29641065060,157521365144,120000,69341684588,6431442840,54530169792,1656433393,1016360100,3698330347,79735524296,6818545400,qA0]⟩,⟨[Xi2,X0,X33,Xc,X1,X6,X3,Xnd,X36,Xow,Xgz,Xj,Xxx,Xi,Xo,Xzj,X5h,Xpp],[2,qB4,qA4,6250208000,11154797154,qA3,qA2,qA1,qA1,45577256188,qF9,qA5,qA6,49140043140,qD7,44089720278,qG2,qA1]⟩,⟨[Xi2,X0,X33,Xc,X5,Xd,Xe,X3,X1p4,Xft,X36,Xgz,Xj,Xxx,X124,Xo,X5h,X20i],[2,qB4,qA4,117934443502,qJ3,qH3,qA3,qA2,qA7,141351490748,-73944709760,12531677795,qA5,qA6,111684235502,qD7,qG2,qA7]⟩]
private theorem K8:FQ.allOk 17 Cg=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71ScoreCaseP32x60x824:Rules53 .p 32 ⟨21154794155,5577398577,-24570021570,6091435566,6193592719,-3125109000,-3668396288,0,321572142,5000,0,6000,-3268964386,1482053253,267738187,50818005,340927270⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have o:=h.q.hL
  have d:=h.q.he.1
  have u0:=h.q.hX
  have u1:=h.pay.pole.1
  have u4:=h.q.hv.2
  have v1:=h.q.hv.1
  have v2:=h.q.hr
  have v5:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,j,t,u2⟩|⟨l,j,t,u2,v9⟩|⟨l,j⟩|⟨l,j,t⟩|⟨l,j⟩|⟨l,j,t⟩|⟨l,j,t⟩|⟨l,j⟩
  ·rcases h.zeros60 with ⟨n,u3⟩|⟨n,u3⟩|⟨n,u3,u6,v0⟩|⟨n,u3,u6,v0⟩|⟨n,u3,u6,v0⟩|⟨n,u3,u6,v0⟩|⟨n,u3,u6,v0⟩
   ·rcases splitGap53 h.modT (by decide) 0 with s|s
    ·exact j0 K4 0 ζ m d v1 u4 h.bi h.so h.cz ezr l j t u2 n s
    ·rcases step53 k (-1) with x|x
     ·exact j0 K4 1 ζ m v1 u4 v2 h.so h.cz re ezr l j t u2 s x
     ·rcases h.vCases with y|⟨y,v6,y0,y1,v7,y5⟩
      ·exact j0 K4 2 ζ m d v2 h.bi h.cz uk ezr erz j t u2 s x y
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
       exact FQ.f1 Yv 0 n v7
   ·rcases step53 k (-1) with s|s
    ·exact j0 K4 3 ζ m v1 u4 v2 h.so h.cz u1 un ezr l j t u2 s
    ·rcases h.vCases with x|⟨x,y2,y6,y7,y8,y3⟩
     ·exact j0 K4 4 ζ m d h.q.hi v2 h.bi h.cz ut erz j t u2 n s x
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
      exact w0 K0 0 ζ m h.q.hi h.bi h.cz u1 l j t u2 u3 x y2 y3 ve vr
   ·exact w0 K0 1 ζ m d u4 h.bi h.so h.cz u1 un ezr l j t u2 u3 u6
   ·exact w0 K0 1 ζ m d u4 h.bi h.so h.cz u1 un ezr l j t u2 u3 u6
   ·exact w0 K0 1 ζ m d u4 h.bi h.so h.cz u1 un ezr l j t u2 u3 u6
   ·exact w0 K0 1 ζ m d u4 h.bi h.so h.cz u1 un ezr l j t u2 u3 u6
   ·exact w0 K0 1 ζ m d u4 h.bi h.so h.cz u1 un ezr l j t u2 u3 u6
  ·exact j0 K4 5 ζ m d v2 h.bi h.so un ut ez ezr l j t u2 v9
  ·exact j0 K4 6 ζ m o u0 d h.bi h.cz un ut ez ezr erz hz.hw l j
  ·exact j0 K4 7 ζ m o u0 d h.bi un ut ez ezr erz hz.hw l j t
  ·exact j0 K4 8 ζ m o u0 d v1 v2 h.bi h.cz ut ez ezr erz l j
  ·exact j0 K4 9 ζ m o d h.bi h.cz ut uv uk ez kz kwz l j t
  ·exact j0 K4 10 ζ m o u0 d h.bi ut uv uk ez kz kwz l j t
  ·rcases h.vCases with n|⟨n,u3,u6,v0,y9,v8⟩
   ·rcases splitGap53 h.q.hp (by decide) 7 with s|s;exact FQ.f6 Kc 0 v1 ez kwz l s;rcases splitMultiple53 hb0 (by decide) (-3) with x|x;exact j0 K4 11 ζ m o u0 u4 h.bi h.so h.cz ut uk ez kwz j n x;rcases h.uCases with y|⟨y,v6,y0,y1,v7⟩;rcases h.zeros60 with ⟨u9,u5⟩|⟨u9,u5⟩|⟨u9,u5,u7,v3⟩|⟨u9,u5,u7,v3⟩|⟨u9,u5,u7,v3⟩|⟨u9,u5,u7,v3⟩|⟨u9,u5,u7,v3⟩;rcases splitGap53 h.modT (by decide) 0 with u8|u8;exact FQ.f2 Kb 0 y u9 u8;rcases step53 k (-1) with v4|v4;exact j0 K4 12 ζ m o u0 d v1 u4 h.so h.cz j s x y u8 v4;exact j0 K4 13 ζ m o u0 h.q.hi h.bi h.so h.cz l j n s y u8 v4;rcases step53 k (-1) with u8|u8;exact j0 K4 14 ζ m o u0 d v1 u4 h.so h.cz u1 j s x y u8;exact j0 K4 15 ζ m o u0 h.q.hi h.bi h.so h.cz u1 l j n s y u8;exact w0 K0 2 ζ m o u0 v5 h.bi h.so h.cz u1 ez l j n y u5 u7;exact w0 K0 2 ζ m o u0 v5 h.bi h.so h.cz u1 ez l j n y u5 u7;exact w0 K0 2 ζ m o u0 v5 h.bi h.so h.cz u1 ez l j n y u5 u7;exact w0 K0 2 ζ m o u0 v5 h.bi h.so h.cz u1 ez l j n y u5 u7;exact w0 K0 2 ζ m o u0 v5 h.bi h.so h.cz u1 ez l j n y u5 u7;exact j0 Kd 0 ζ m o u0 u4 h.bi h.cz uk ez l j n s y v6
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv n
    rcases h.neg hz with s|⟨s,y4⟩;exact j0 Kd 1 ζ m o u0 h.q.hi h.bi h.cz u1 l j n v0 v8 ve s;rcases splitGap53 h.q.hp (by decide) 8 with x|x;exact FQ.f5 Ke 0 l n ve y4 x;exact j0 Kd 2 ζ m o u0 d u4 h.bi h.cz u1 kz j n v8 s x
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.q.he.2
  have x:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases costs53 cost hp with ⟨m,l⟩|⟨m,l,n⟩|⟨m,l,n⟩|⟨m,l⟩;rcases hf with j|j;exact w0 K0 3 ζ h.q.hL s t h.q.hi x h.bi h.so h.cz un ut uk cm hg l j;exact q0 K5 0 ζ h.q.hL s t h.q.hi x h.bi h.so h.cz un ut av cm hg m l j;rcases hf with j|j;exact w0 K0 4 ζ h.q.hL s t x h.b0 h.bi h.so h.cz ut uv cm hg l n j;exact q0 K5 1 ζ h.q.hL s t x h.bi h.so h.cz un ut uv av cm hg l n j;rcases hf with j|j;exact w0 K0 5 ζ s t x h.b0 h.bi h.so h.cz ut uv cm hg m l n j;rcases step53 r 33 with y|y;rcases h.vCases with o|⟨o,d,u1,u0,u2,u3⟩;exact q0 K5 2 ζ s h.q.ha h.bi h.cz ut av cm ie ef her hw m l n j o;exact FQ.f5 Ke 1 hg m j y d u0;exact q0 K5 3 ζ s t h.q.hi x h.bi h.so h.cz un ut av cm m l n j y;exact w0 K0 6 ζ h.q.hL s t h.q.hi x h.bi h.cz ut uv cm ef gr hw m l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have m:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact FQ.f17 K8 0 ζ m l h.bi h.so h.cz un ut uv av hg ie hk hL hX wax0 wax1 j;exact q0 K5 4 ζ m l h.bi h.so h.cz un ut uv hg ie hk hL hX wax0 wax1 j
   ·rcases nu with j|j;exact FQ.f17 K8 1 ζ m l h.bi h.so h.cz un ut uv av hg ie hk wax0 wax1 wax2 wax3 j;exact q0 K5 5 ζ m l h.bi h.so h.cz un ut uv hg ie hk wax0 wax1 wax2 wax3 j
   ·rcases nu with j|j;exact FQ.f17 K8 2 ζ m l h.bi h.so h.cz un ut uv av hg ie hk wax0 wax1 wax2 wax3 j;exact q0 K5 6 ζ m l h.bi h.so h.cz un ut uv hg ie hk wax0 wax1 wax2 wax3 j
   ·rcases h.vCases with j|⟨j,x,o,d,u0,s⟩
    ·exact w0 K0 7 ζ m h.bi h.so h.cz re ut uk ie hk hs g0x0 wax0 wax1 wax2 j
    ·have vr:=hv j
     rcases splitGap53 h.q.hp (by decide) 0 with n|n;exact FQ.f2 Kb 1 l vr n;exact w0 K0 8 ζ m h.q.hi h.bi h.so h.cz h.pay.pole.1 ie hk g0x0 wax0 wax1 wax2 j s n
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact FQ.f17 K8 3 ζ l h.q.hv.2 h.b0 h.bi h.so h.cz un ut av cm hk hL hX lmu g0x0 y j;exact q0 K5 7 ζ l h.q.hv.2 h.bi h.so h.cz ut uv ue cm hk rv lmu xmu g0x0 y j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hv.2
  have s:=h.q.he.2
  have x:=h.q.hL
  have d:=h.q.hX
  have u0:=h.pay.pole.1
  have u2:=h.q.hc
  have u3:=h.q.hv.1
  have u9:=high.w2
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
   ·exact FQ.f8 Y2 0 u3 n h.q.ha h.b0 h.so hg hw m wax0
   ·exact FQ.f8 Y2 1 u3 n h.q.ha h.b0 h.so hg hw m wax0
   ·exact q0 K5 8 ζ u2 d u3 n h.so h.cz ut av hg ie la hw m wax0 wax1 wax2
   ·exact q0 K5 9 ζ u2 x d s n h.b0 h.bi h.so h.cz ut av hg la m wax0 wax1
   ·exact q0 K5 10 ζ u2 s n h.b0 h.bi h.so h.cz ut av hg la m wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) 11 with j|j;rcases h.vCases with t|⟨t,u4,v1,v3,v9,y0⟩;rcases h.uCases with l|⟨l,v0,v4,y2,y3⟩;rcases step53 r 22 with u5|u5;exact q0 K5 11 ζ u2 x u3 n h.q.ha h.cz u0 hg ie la m wax0 wax1 wax2 l u5;rcases h.highCash64 high with ⟨o,v5⟩|o|⟨o,v5,y1,y4⟩|⟨o,v5,y1,y4⟩;rcases splitGap53 h.modT (by decide) 0 with u7|u7;exact FQ.f2 Kb 0 l o u7;rcases splitGap53 (remAeps73 a) (by decide) 0 with v6|v6;exact FQ.f17 K8 4 ζ u2 x s h.q.hi h.bi h.cz ay m g0x0 wax0 wax1 wax2 t l u5 u7 v6;exact FQ.f17 K8 5 ζ u2 x s u3 n h.so h.cz ya hg m wax0 wax1 wax2 j l u7 v6;exact q0 K5 12 ζ u2 x s h.q.hi h.bi h.cz u0 m g0x0 wax0 wax1 wax2 t l u5 o;exact q0 K5 13 ζ u2 x s u3 n h.so h.cz u0 hg m wax0 wax1 wax2 j l v5;exact FQ.f9 Kf 0 s u3 h.b0 h.so hg m wax0 j y1;exact FQ.f9 Kf 1 s u3 n h.b0 h.so hg m wax0 j v4;exact FQ.f6 Kc 1 s hg m wax0 j u4 v3;exact w0 K0 9 ζ u2 x h.q.hi h.bi h.so h.cz un ut uv ie g0x0 wax0 wax1 wax2 j
   ·exact w0 K0 10 ζ u2 d s n h.b0 h.bi h.cz ut uv u9 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with j|⟨j,u1,u6,y5,y6,v2⟩;exact q0 K5 14 ζ u2 x d n h.bi h.cz ut av ie lm m u9 g0x0 wax0 wax1 j;exact q0 K5 15 ζ u2 x d s n h.bi h.cz u0 m u9 g0x0 wax0 wax1 j u1 v2
    ·exact w0 K0 11 ζ u2 x d s n h.b0 h.bi h.cz ut uv u9 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with j|⟨j,u1,u6,y5,y6,v2⟩;rcases h.uCases with t|⟨t,u4,v1,v3,v9⟩;rcases hb2 g0x0 with l|⟨l,v0⟩|l;exact q0 K6 0 ζ x d n h.bi h.so h.cz u0 ie la m g0x0 g0x1 y j t l;exact q0 K6 1 ζ d n h.bi h.so h.cz u0 ie la m g0x0 g0x1 y j t l v0;exact q0 K6 2 ζ x d s n h.bi h.cz u0 lm m u9 g0x0 g0x1 y j t l;rcases hb2 g0x0 with l|⟨l,v0⟩|l;exact q0 K6 3 ζ x d s n h.bi h.so h.cz um m g0x0 g0x1 y j u4 v1 l;exact q0 K6 4 ζ d s n h.bi h.so h.cz um m g0x0 g0x1 y j u4 v1 l v0;exact q0 K6 5 ζ x d n h.bi h.cz um ie lm m g0x0 g0x1 y j u4 v1 l;rcases hb2 g0x0 with t|⟨t,u4⟩|t;exact q0 K6 6 ζ x d s n h.bi h.so h.cz u0 m g0x0 g0x1 y j u1 v2 t;exact q0 K6 7 ζ d s n h.bi h.so h.cz u0 m g0x0 g0x1 y j u1 v2 t u4;exact q0 K6 8 ζ x d s n h.bi h.cz u0 m u9 g0x0 g0x1 y j u1 v2 t
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with j|⟨j,u1,u6⟩|j;exact q0 K6 9 ζ x d s n h.b0 h.bi h.so h.cz ut av la m g0x0 g0x1 y j;rcases h.vCases with t|⟨t,u4,v1,v3,v9,y0⟩;rcases h.uCases with l|⟨l,v0,v4,y2,y3⟩;rcases h.mains60 high with ⟨u5,u8⟩|⟨u5,u8,v7,v8⟩|⟨u5,u8,v7,v8⟩|⟨u5,u8,v7,v8,y8⟩|⟨u5,u8,v7,v8,y8⟩;rcases splitGap53 h.modT (by decide) 0 with o|o;exact FQ.f2 Kb 0 l u5 o;rcases splitGap53 h.q.hp (by decide) 31 with u7|u7;exact FQ.f6 Kc 2 s u3 n h.q.ha lm g0x0 u7;exact w0 K0 12 ζ h.q.he.1 h.bi h.so h.cz ie g0x0 g0x1 y j u1 u6 t l o u7;rcases splitGap53 h.q.hp (by decide) 31 with o|o;exact FQ.f6 Kc 2 s u3 n h.q.ha lm g0x0 o;exact w0 K0 13 ζ h.q.he.1 h.bi h.so h.cz u0 ie g0x0 g0x1 y j u1 u6 t l o;rcases step53 b 0 with o|o;exact q0 K6 10 ζ h.q.hi h.cz u0 lm la m g0x0 g0x1 y j u1 u6 t l u8 o;exact FQ.f4 Yc 0 s h.bi t u8 o;exact q0 K6 11 ζ u3 n h.bi h.so h.cz u0 ie m g0x0 g0x1 y j u1 u6 l u8;exact q0 K6 11 ζ u3 n h.bi h.so h.cz u0 ie m g0x0 g0x1 y j u1 u6 l u8;exact q0 K6 12 ζ s n h.bi h.so h.cz um m g0x0 g0x1 y j u1 u6 t v0 v4;rcases splitGap53 h.q.hp (by decide) 32 with l|l;exact FQ.f7 Kg 0 s n m u9 g0x0 t u4 l;exact q0 K6 13 ζ h.q.hi h.bi h.cz u0 ie m g0x0 g0x1 y j u1 u6 t u4 y0 l;exact w0 K0 14 ζ x d s n h.b0 h.bi h.cz ut uv u9 high.w5 g0x0 g0x1 y j
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 K6 14 ζ x d s n h.bi h.so h.cz ut av lm la m u9 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71ScoreCaseP32x60x824

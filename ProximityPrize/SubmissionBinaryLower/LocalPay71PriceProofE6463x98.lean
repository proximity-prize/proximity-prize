import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x236
set_option linter.all false
set_option Elab.async false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
private theorem XF {p : Prop} (h : False) : p := False.elim h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f13 → j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f11 → l0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → f0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → g0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f12 → p0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → r0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → t0
private def qA0:Int:=15559198470
private def qA1:Int:=6023571076
private def qA2:Int:=623132920
private def qA3:Int:=20399505046
private def qA4:Int:=13980826816
private def qA5:Int:=1397028562
private def qA6:Int:=13793103448
private def qA7:Int:=2794057323
private def qA8:Int:=21017009159
private def qA9:Int:=3416980537
private def qB0:Int:=2207306919
private def qB1:Int:=7287424693
private def qB2:Int:=4747365606
private def qB3:Int:=2165485316
private def qB4:Int:=1875515905
private def qB5:Int:=9982526200
private def qB6:Int:=7762871672
private def qB7:Int:=1607116076
private def qB8:Int:=209426907
private def qB9:Int:=55144036734
private def qC0:Int:=21862274079
private def qC1:Int:=1294206991
private def qC2:Int:=2499249947
private def qC3:Int:=1114778378
private def qC4:Int:=623734042
private def qC5:Int:=335497361
private def qC6:Int:=2160712625
private def qC7:Int:=1082742658
private def qC8:Int:=1246265840
private def qC9:Int:=1247468084
private def qD0:Int:=5346388494
private def qD1:Int:=2019024548
private def qD2:Int:=2229556956
private def qD3:Int:=8593535599
private def qD4:Int:=623746042
private def qD5:Int:=44764011939
private def qD6:Int:=418853814
private def qD7:Int:=1557936553
private def qD8:Int:=3115664600
private def qD9:Int:=6621920757
private def qE0:Int:=2686476449
private def qE1:Int:=2698639612
private def qE3:Int:=105253497
private def qE4:Int:=14242096818
private def qE5:Int:=98493540919
private def qE6:Int:=6057073644
private def qE7:Int:=3881435836
private def qE8:Int:=106376316
private def qE9:Int:=46677595410
private def qF0:Int:=6482137875
private def qF1:Int:=79999994000
private def qF2:Int:=10692776988
private def qF3:Int:=41942480448
private def qF4:Int:=35132163131
private def qF5:Int:=25780606797
private def qF6:Int:=139567346
private def qF7:Int:=3882620973
private def qF8:Int:=5556563966
private def qF9:Int:=1009512274
private def qG0:Int:=5372952898
private def qG1:Int:=26731942470
private def qG2:Int:=22068966718
private def qG3:Int:=557389189
private def qG4:Int:=14997266430
private def qG5:Int:=134572822752
private def qG6:Int:=295480622757
private def qG7:Int:=6496455948
private def qG8:Int:=3115873106
private def qG9:Int:=9383633670
private def qH0:Int:=4673809659
private def qH1:Int:=3124832317
private def qH2:Int:=1871202126
private def qH3:Int:=3749800605
private def qH4:Int:=8965517041
private def qH5:Int:=670994722
private def qH6:Int:=6688670868
private def qH7:Int:=3011785538
private def qH8:Int:=77795992350
private def qH9:Int:=14997351051
private def qI0:Int:=27770407641
private def qI1:Int:=27062319708
private def qI2:Int:=84245152278
private def qI3:Int:=65061410482
private def qI4:Int:=41379310344
private def qI5:Int:=26896551123
private def qI6:Int:=1613793091380
private def qI7:Int:=72832010858
private def qI8:Int:=1261020549540
private def qI9:Int:=23288615016
private def qJ0:Int:=101997525230
private def qJ1:Int:=106927769880
private def qJ2:Int:=275862068960
private def qJ3:Int:=668965519230
private def qJ4:Int:=112832004858
private def qJ5:Int:=205018832220
private def qJ6:Int:=315760491
private def qJ7:Int:=7779599235
private def qJ8:Int:=2499867070
private def qJ9:Int:=1869398760
private def qK0:Int:=3127877890
private def qK1:Int:=6255718779
private def qK2:Int:=1114778478
private def qK3:Int:=1298112916
private def qK4:Int:=1397028762
private def qK5:Int:=61198515138
private def qK6:Int:=31379906603
private def qK7:Int:=12000
private def qK8:Int:=11113127932
private def qK9:Int:=12462658400
private def qL0:Int:=31158731060
private def qL1:Int:=16118858694
private def qL2:Int:=29947578600
private def qL3:Int:=44991799290
private def qL4:Int:=18070713228
private def qL5:Int:=12260996170
private def qL6:Int:=623116919
private def qL7:Int:=698514281
private def qL8:Int:=1727459808
private def qL9:Int:=4315873790
private def qM0:Int:=1301755412
private def qM1:Int:=8666713955
private def qM2:Int:=1252361985
private def qM3:Int:=2115383502
private def qM4:Int:=1871238126
private def qM5:Int:=5626547715
private def qM6:Int:=4875787512
private def qM7:Int:=3760819612
private def qM8:Int:=7991660618
private def qM9:Int:=6246622102
private def qN0:Int:=6990413408
private def qN1:Int:=2373682803
private def qN2:Int:=1006492083
private def qN3:Int:=4821348228
private def qN4:Int:=8382171969
private def qN5:Int:=120605290944
private def qN6:Int:=165432110202
private def qN7:Int:=115611037442
private def qN8:Int:=155748683402
private def qN9:Int:=199650524000
private def qO0:Int:=598951572000
private def qO1:Int:=222988506410
private def qO2:Int:=537931030460
private def qO3:Int:=375512597975
private def qO4:Int:=111696181122
private def qO5:Int:=128903033985
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay72PriceProofE6463x289tr2
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[⟨[X3d,X2m,Xof],[1,2,1]⟩,⟨[Xhw,X3d,Xl6],[1,1,1]⟩,⟨[X1,X47i,X47j],[2,1,1]⟩,⟨[X1,X47k,X47l],[1,1,1]⟩]
private theorem K12:FQ.allOk 2 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[⟨[X6p,X38o,Xup,X38p,X38q,X38r],[2,1,4,2,2,4]⟩]
private theorem K1q:FQ.allOk 5 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[⟨[X1,X1y,Xba,Xki,Xkj,Xyy,X47m,X47n],[3,2,1,1,6,8,3,6]⟩,⟨[X1,X1y,Xba,Xoe,X38s,Xyy,X47o,X1er],[10,4,6,2,5,8,2,10]⟩,⟨[X1,X1y,X5,Xne,Xwm,Xwn,Xwo,X1eu],[3,3,5,6,1,-1,1,9]⟩,⟨[Xw,X8g,Xfj,Xxi,X14e,X2h,X38t,X38u],[11,8,2,24,5,5,8,18]⟩,⟨[X6p,Xsg,X2hq,Xup,X38v,Xj8,Xo,X47p],[-2,4,9,12,2,8,20,18]⟩]
private theorem Kv:FQ.allOk 7 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[⟨[X1,X1y,X5,X1f,X3k,X1rj,X1rk,X2hr,X2p0],[14,6,1,2,2,5,-1,2,-2]⟩,⟨[X1,X1y,X5,X1f,X3k,X1rj,X1rk,X2hr,X47q],[14,6,1,2,2,5,-1,2,2]⟩,⟨[X6p,Xsg,X2hq,Xup,X26p,X4b,X1wi,Xo,X38w],[-6,12,27,36,8,8,54,44,6]⟩,⟨[Xw,Xgc,Xne,Xuh,Xw8,Xx9,X4b,X38x,X38y],[11,10,12,-10,2,5,5,10,18]⟩,⟨[Xw,X8g,Xfj,X38z,Xxi,X1rm,X4b,X390,X1wi],[22,-2,4,9,12,10,10,2,18]⟩,⟨[Xnf,Xod,Xpr,X1sk,Xzm,X1sl,X1y0,Xj8,Xi],[9,8,20,36,96,1,9,49,379]⟩,⟨[Xnf,Xod,Xpr,X1sk,Xzm,X1sl,Xj8,Xi,X391],[9,8,20,36,96,1,49,379,9]⟩]
private theorem Kw:FQ.allOk 8 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[⟨[X1,X7,Xpq,X13z,Xwf,Xtu,X1xz,X298,X10v,X299],[7,1,1,6,3,-3,1,3,3,8]⟩,⟨[Xw,X8g,Xfj,Xxi,X2h,X10n,X392,X47r,Xo,X47s],[62,-10,6,4,20,1,34,40,32,2]⟩]
private theorem K1m:FQ.allOk 9 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[⟨[X1iw,X0,X9,X5,Xd,Xg,X6,Xe,Xa,Xm,X2e,X2d],[6,qE9,246482137875,10505302164,2417661646,65262974567,2417678446,58780836692,qG7,qF0,59211352726,10364758848]⟩,⟨[X1iw,X0,X9,X5,Xd,Xg,Xe,Xa,X8,X2,Xf,Xjp],[2,qA0,98931224760,60809373310,21348897606,24720930296,qA3,qB3,qC1,qC6,18931224760,21348903206]⟩,⟨[X1iw,X0,X9,Xg,X6,Xa,X8,X2,Xm,Xf,X2e,Xj9],[2,qA0,119999997000,2702765496,qA3,qB3,2912866745,542052871,1618659754,38381337246,949392560,20399499446]⟩,⟨[X1iw,X0,X9,Xd,X4a,X6,Xe,Xa,X8,X1w,X2i,X1sm],[1,qJ7,40000000000,12360462348,6500054732,3289868860,6909883663,qC7,qL8,qC6,9070596288,10913038764]⟩,⟨[X1,X7,X5,X393,X394,X395,Xzm,X396,X397,X2hs,X47t,X47u],[25,114,6,15,10,60,80,3,15,120,12,3]⟩,⟨[X1,X7,X5,X393,X394,X395,Xzm,X396,X397,X2hs,X47v,X47w],[25,114,30,15,10,60,80,3,15,120,12,3]⟩,⟨[X1,X1o2,X2o,X1o3,X1t6,X47x,X47y,X1to,X1yv,X47z,X480,X398],[9947,177,3300,9947,1624,4060,7308,19488,330,507,203,1320]⟩,⟨[X1,X1pq,X9,X481,X1t6,X482,X1to,X483,X484,X485,X486,X487],[3451,332,598,1421,3248,812,9744,299,14616,1196,631,1421]⟩,⟨[X1,X7,X5,X17b,X12o,X488,X489,X1kt,X48a,X2hs,X48b,X48c],[46,4,20,4,10,20,35,100,2,10,2,8]⟩]
private theorem Kq:FQ.allOk 11 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[⟨[X1iw,X0,X9,Xd,X6,Xe,Xa,X8,X2,X4i,X2e,X1ez,X1me],[6,qE9,240000000000,3237319508,3237336308,57961178830,qG7,qF7,qF0,2458973586,201881919748,141850909160,70925454580]⟩,⟨[X1iw,X0,X9,Xd,X6,Xe,Xa,X8,X2,X2e,X1ez,X1me,X399],[246,1913781411810,9846147433965,167155730032,90928237666,2418210882992,263895720282,159187459893,265767652875,8343550996490,5948671849204,2925156452882,1229486793]⟩,⟨[X1iw,X0,X9,Xd,X6,Xe,Xa,X8,X2,X2e,X1ez,X1me,X2ht],[102,793519121970,4082049144655,66509641704,37002244272,1003372513074,109620093254,66004556541,110196343875,3458221687300,2459825269578,1215568622204,409828931]⟩,⟨[X1iw,X0,X9,X5,Xd,X6,Xe,X8,X1y1,X2,X1y2,X16,X1sn],[2,qA0,82165485316,33544010180,113505822652,20389959664,9545382,qC1,qB3,qC6,qB3,80407053706,18377449325]⟩,⟨[Xhb,X0,X9,X1,Xg,X6,Xe,Xa,X8,X30,X3r,Xh,X16],[2,qA0,118900220012,28264621600,11885766068,10674451603,9725053443,qB3,3454919616,qC6,400,41099780228,29605676363]⟩,⟨[Xhb,X9,X5,X7,Xe,Xa,Xk,X7j,X3r,Xh,Xt3,X52,X1aj],[1,72220404085,68267136175,9465612380,19665364903,qC7,qC1,qJ7,7779599435,29605673563,21826077528,qL8,29605676363]⟩,⟨[Xhb,X9,X1,X6,Xa,Xk,X7j,X3r,Xh,Xng,Xt3,X52,X1d3],[2,84321431490,118381331246,qA3,qB3,2588413982,qA0,15559198870,qF1,19665364903,4321425250,3454919616,58780836692]⟩,⟨[Xhb,X0,X9,X5,X7,Xe,Xa,Xk,X2,X3r,Xh,Xt3,X1aj],[1,qJ7,72220404085,68267136175,9465612380,19665364903,qC7,qC1,qL8,200,29605673563,21826077528,29605676363]⟩,⟨[Xhb,X0,X9,X1,X6,Xa,X8,X2,X3r,Xh,Xng,Xt3,X1d3],[2,qA0,84321431490,118381331246,qA3,qB3,qC1,qC6,400,qF1,19665364903,4321425250,58780836692]⟩,⟨[Xhb,X9,X1,X6,Xe,Xa,X8,X2,X7j,X3r,Xh,Xng,X29c],[6,475123365488,2458973586,2417678446,58780836692,qG7,qF7,qF0,qE9,46677596610,4876635232,29605676363,71745112442]⟩]
private theorem Kp:FQ.allOk 12 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[⟨[Xhb,X9,X5,X7,Xe,Xa,X17,X7j,X3r,Xh,X5f,Xng,X2d,X2hu],[10,728254916758,159277508978,19885573404,121883098634,10827426580,21607126250,qH8,221286219234,71745084442,-71745112442,73257831419,17274598080,71745112442]⟩,⟨[Xhb,X5,X4,X7,Xe,Xa,X8,X15z,Xh,X7k,X5f,Xng,Xvj,X1s],[6,1119444814098,111551133891,157582327394,218780842532,qG7,10364758848,4321425250,480000000720,364127458379,-115872559141,189605682203,-278422714892,-46677595410]⟩,⟨[Xhb,Xc,X5,X7,Xe,X8,Xh0,X2,X7j,X3r,Xh,X5f,Xng,X1y3],[2,93929970160,258706182266,62182579358,82582084404,qC1,qB3,qC6,qA0,176373306282,90950377672,-80407053706,64195089697,82572539022]⟩,⟨[Xhb,X0,X9,X1,X6,Xk,Xh,Xlz,X5f,X3f,Xhn,Xlr,X39a,X39b],[3,23338797705,163480940048,251767567167,30599257569,10379076921,119999991000,27239790818,97960512324,86961860776,3248227974,159104279289,7810532472,26000141865]⟩,⟨[Xhb,X0,X5,X6,Xh0,Xk,Xh,Xlz,X5f,X3f,Xlr,X39c,X1xp,X1zp],[96,746841526560,4985774529262,979176242208,258241276423,124243871136,8825774241262,887532953319,2920840136380,2291548440284,2999535341912,165836141568,154297981255,309054140846]⟩,⟨[Xhb,X0,X5,X4,X6,Xk,X3r,Xh,X5f,Xu,Xhn,Xlr,X1jj,Xgh],[2,qA0,270680265037,33817447969,qA3,qL9,58997597298,6263753697,-29498798449,86104126335,863729904,53999303046,qM0,158054896063]⟩,⟨[Xhb,X0,X5,X6,Xk,X3r,Xh,Xlz,X5f,Xhn,Xlr,X1jj,X48d,X1zp],[2,qA0,206398166959,qA3,qL9,375107389424,286398160959,122079511199,56605327886,863729904,53999303046,qM0,313951855231,632219584252]⟩,⟨[Xhb,X0,X5,X6,Xh0,Xk,Xh,X5f,Xac,X3f,Xhn,X105,X2hv,X48e],[10,qH8,6213232394006,qJ0,226207555716,21579368950,6613232364006,3267513823252,1039828480479,6535027644504,4318649520,5565431559490,219698778656,3019713019936]⟩,⟨[Xhb,X0,X5,X6,Xh0,Xk,Xh,X5f,X2u,X3f,Xhn,X2hv,X2hw,Xlr],[203,1579258644705,11660745871670,2070549762169,628476225182,71620712385,19780745262670,883598912812,1328573162749,7081490436020,51024537526,459704003134,146576190920,9042977151425]⟩,⟨[Xhb,X0,X5,X6,Xh0,Xh,X5f,X2u,Xac,X3f,Xhn,X2hv,X41,Xlr],[36,280065572460,2251135762690,367191090828,115605700514,3691135654690,193341391874,308897129248,128254167055,1622271293540,15547138272,92174103098,77685728220,1640324724830]⟩,⟨[Xhb,X0,X9,X1,X6,Xr,X5f,X2u,X3f,Xhn,X39d,Xlr,X26q,X41],[5,38897996175,487210474450,141265750732,50998762615,199999985000,21763520020,32723476915,174420946700,4352704004,1061009286,222733427375,8773516976,215176427963]⟩,⟨[Xhb,X0,X9,X1,X6,Xk,Xh,X5f,X2u,X3f,Xhn,Xlr,X26q,X48f],[5,38897996175,291454526594,376279042170,50998762615,17298461535,199999985000,27068566450,35906504773,197763150992,5413713290,265173798815,13017554120,7427065002]⟩,⟨[Xhb,X0,X9,X1,X6,Xk,Xh,X5f,X2u,Xac,X3f,Xhn,Xlr,X398],[1,qJ7,62747144320,67828743432,10199752523,qM1,39999997000,5413713290,qM1,3713532501,45494282200,qC7,45607694761,2603510824]⟩,⟨[Xhb,X0,X9,X1,X6,Xh0,Xk,Xh,X5f,X3f,X105,Xlr,X39e,X48g],[1,qJ7,63991565964,25625643225,10199752523,qC7,qC1,39999997000,qC7,2165485116,22908820186,18386994707,qL8,22913592877]⟩,⟨[Xhb,X0,X9,X5,X6,Xh0,Xk,Xh,X5f,X2u,X3f,Xlr,X39e,X48h],[2,qA0,99053547727,6020764015,qA3,qB3,2588413982,86020758015,qB3,11454410093,50148610604,36773989414,3454919616,11444864711]⟩,⟨[Xhb,X0,Xd,X6,X8,X2,X5f,Xac,X3f,X1ak,X184,X1d4,Xgh,Xhm],[6,qE9,167093842390,qK5,qF7,qF0,169376954388,94139719809,338753907576,63988535038,72906139610,3248227974,561823744902,646718135820]⟩]
private theorem K9:FQ.allOk 13 C7=true:=by decide +kernel
@[reducible] private noncomputable def C8:List FQ.C:=[⟨[Xhb,X0,X9,X1,X6,X8,X2,Xh,X5f,Xac,X3f,X1d4,Xcu,X1al],[2,qA0,245192811194,72906139610,qA3,qC1,qC6,qF1,102090543012,qK6,204181085624,qC7,165192804954,91263116432]⟩,⟨[Xhb,X0,X5,X6,X8,X2,Xh,X5f,Xac,X3f,X1ak,Xcu,X1sp,X2gd],[62,482335152570,586936748830,632384656426,40120416721,66982091375,3066936562830,3444887502926,2328504284093,6889774993452,2431373689246,538310244636,101351381368,135572717940]⟩,⟨[Xhb,X0,X1,X6,X8,X2,Xh,X5f,Xac,X3f,X1ak,X184,Xcu,Xp6],[4,31118396940,239812146715,40799010092,2588413982,4321425250,191333277165,112917969592,62759813206,225835938384,122596405597,11976417155,56596260612,qB3]⟩,⟨[Xhb,X0,X1,X6,X8,X2,Xlz,X5f,Xac,X3f,X34,X2lt,Xi,X1al],[6,qE9,73511218457,qK5,qF7,qF0,115078682217,371236188516,94139719809,282157646964,155049854659,3248227974,460014396139,58482421605]⟩,⟨[Xhb,X0,X1,X6,X8,X2,X5f,Xac,X3f,X34,Xi,X1rn,X184,X1sp],[6,qE9,188589900674,qK5,qF7,qF0,141078824082,94139719809,282157646964,270128536876,344935713922,56596260612,165192804954,3248227974]⟩,⟨[Xhb,X0,X1,X8,X2,X5f,X2u,Xac,X3f,X34,Xi,Xp6,X2m,X48i],[10,qH8,178610747856,6471034955,10803563125,-54137132900,qG5,156899533015,430017023208,284199038368,792473274168,5413713290,qJ0,60368582598]⟩,⟨[Xhb,X0,X1,X6,X8,X2,X5f,X2u,X3f,X34,Xi,Xp6,X29d,X1mf],[10,qH8,224646940512,qJ0,6471034955,10803563125,-54137132900,71813009546,178977770384,201316364296,709590600096,5413713290,123128395804,313799066030]⟩,⟨[Xhb,X0,X1,X6,X8,X2,X5f,Xac,X3f,Xi,Xp6,X15y,X2lu,X29e],[2,qA0,36215851930,qA3,qC1,qC6,123745396172,qK6,247490791944,101654847160,qC7,116690293920,qG5,346847658354]⟩,⟨[Xhb,X0,X8,X2,X3r,X5f,X2u,Xac,Xi,X15y,X2lv,X2m,X25,X48j],[14,108914389290,9059448937,15124988375,868366882356,-997949637526,281883098874,68075374101,559999958000,1683766199428,997949637526,142796535322,997949598326,15158397212]⟩,⟨[Xhb,X0,X8,Xh0,X2,X5f,X2u,X3f,Xi,X2lw,X32,X2m,X25,X2hx],[18,140032786230,11647862919,19489367844,19446413625,-26290091000,91644826126,313999118904,719999946000,45779458844,1642779022256,183595545414,533366953166,330965904726]⟩,⟨[Xhb,X0,X9,X5,X6,X8,X2,Xh,Xlz,X5f,X2u,Xac,X3f,X1y4],[6,qE9,380145045236,314929168386,qK5,qF7,qF0,554929150386,91215389522,306128448306,52000283730,159104279289,455396472244,qG7]⟩,⟨[Xhb,X9,X1,X6,Xe,Xa,X8,X15z,Xh,Xlz,X17m,X5f,Xvj,X1s],[12,828798587570,131769718771,30550124039,24853735079,12992911896,20729517696,8642850500,237955830868,73257831419,33496585579,177634058178,-31118402540,-93355190820]⟩,⟨[Xhb,X9,X1,X6,Xe,Xa,X8,X15z,Xh,Xlz,X17m,X5f,Xm0,X2n],[12,828798587570,131769718771,30550124039,24853735079,12992911896,20729517696,8642850500,237955830868,73257831419,33496585579,177634058178,-5600,31118396940]⟩,⟨[Xhb,X9,X5,X6,Xe,Xa,X8,X2,X7j,Xh,Xlz,X5f,Xu,Xqo],[6,463535860381,77281741641,32023354809,29175160329,qG7,qF7,qF0,31118394140,32023338009,15559197670,46677593010,42139436079,15559201270]⟩]
private theorem Kj:FQ.allOk 13 C8=true:=by decide +kernel
@[reducible] private noncomputable def C9:List FQ.C:=[⟨[Xhb,X5,X7,Xa,X8,X15z,X48k,Xyi,X7j,X3r,Xh,X17m,X5f,Xng,X15y],[24,2439882959488,777197762946,25985823792,41459035392,17285701000,299336082194,299336082194,186710381640,1841945776326,1338613539492,510995911749,-827617694943,394295270433,1092382375137]⟩,⟨[Xhb,X0,X5,X6,Xh0,Xk,Xor,Xh,Xlz,X5f,Xac,X3f,Xhn,X10o,X1cn],[2,qA0,188173591191,qA3,qM0,qL9,3459692307,268173585191,102553180019,316739637296,127463643881,223266554116,863729904,3459692307,190513941420]⟩,⟨[Xhb,X0,X9,X1,X6,Xk,Xor,Xh,Xlz,X5f,X3f,Xhn,X10o,Xlr,X26q],[2,qA0,111876198017,159178330823,qA3,6919384614,qM1,qF1,21048765197,82640436126,81085811064,qB3,qM1,106069519526,5207021648]⟩,⟨[Xhb,X0,X5,X6,Xk,Xor,Xh,Xlz,X5f,X3f,Xhn,X10o,Xlr,X39a,X48l],[2,qA0,247403462437,qA3,6919384614,415248507215,327403456437,156576029617,895804022646,1165303926424,qB3,415248507215,106069519526,5207021648,813163586520]⟩,⟨[Xhb,X0,X5,X6,Xh0,Xk,Xor,Xh,X5f,Xac,X3f,Xhn,X10o,X1xp,Xpu],[30,233387977050,1386859347599,305992575690,122079511199,64738106850,2937164344369,2586859257599,3124023598368,893312817641,6248047190736,12955948560,2937164344369,102553180019,5565431559490]⟩,⟨[Xhb,X0,X9,X1,X6,Xh0,Xk,Xor,Xh,X5f,Xac,X3f,Xhn,X39f,Xcu],[2,qA0,319911608446,119485948866,qA3,qM0,qL9,qN5,qF1,126225695876,32206673171,252451391352,863729904,qN5,234291197274]⟩,⟨[Xhb,X0,X9,X1,X6,Xh0,Xk,Xyi,X3r,Xh,X5f,Xlr,X39c,X1wj,X39b],[1,qJ7,41082745778,25625643225,10199752523,qC7,qC1,22908820186,43652155256,39999997000,-21826077528,18386994707,qL8,22908820186,45822413063]⟩,⟨[Xhb,X0,X9,X1,X6,Xh0,Xk,Xor,Xh,X5f,Xac,X3f,Xhn,X10o,Xpu],[2,qA0,85620411172,119485948866,qA3,qM0,qL9,qN5,qF1,126225695876,32206673171,252451391352,863729904,qN5,234291197274]⟩,⟨[Xhb,X0,X5,X6,Xh0,Xk,Xyi,Xh,Xlz,X2u,Xac,X3f,Xhn,X1wk,Xxu],[10,qH8,289553523568,qJ0,6508777060,21579368950,283956813178,689553493568,85284929506,126225695876,161033365855,163763063480,4318649520,283956813178,476284853550]⟩,⟨[Xhb,X0,X9,X1,X6,Xyi,Xh,X5f,X2u,X3f,X39d,Xlr,X39g,X2hw,Xo],[9,70016393115,442982912942,325258778452,91797772707,30468928028,359999973000,-30468928028,41491442431,105027911868,9744683922,87525480987,30468928028,15547138272,19446413625]⟩,⟨[Xhb,X0,X9,X1,X6,Xk,Xor,Xh,X5f,Xac,X3f,Xhn,X26q,X39h,X48m],[2,qA0,90827432820,222324626414,qA3,6919384614,177882529072,qF1,188709955652,53034759763,377419910904,qB3,5207021648,338431630234,177882529072]⟩,⟨[Xhb,X0,X9,X1,X6,Xyi,Xh,X2u,X3f,Xhn,Xlr,X48n,X39h,X39g,X2hw],[10,qH8,506750754937,455752960700,qJ0,10803563125,399999970000,47973580306,191894319224,qC6,183679039430,qM1,26366454056,10803563125,8631747580]⟩,⟨[Xhb,X0,X9,X1,X6,X8,X2,Xyi,Xh,X5f,Xac,X3f,X1ak,X1wj,X2ge],[6,qE9,118116920086,355143993738,qK5,qF7,qF0,67423687192,239999982000,54459411442,29175160329,108918821684,121883098634,67423687192,qG7]⟩,⟨[Xhb,X0,X1,X6,X8,X2,Xor,X5f,Xac,X3f,X34,Xi,Xp6,X2ly,X29f],[2,qA0,267447624166,qA3,qC1,qC6,qG5,123745396172,qK6,247490791944,115615886118,217270733278,qC7,qG5,230157364434]⟩,⟨[Xhb,X0,X1,X6,X8,X2,Xor,X5f,Xac,X3f,X34,Xi,Xp6,X2lz,Xt3],[2,qA0,267447624166,qA3,qC1,qC6,qG5,123745396172,qK6,247490791944,115615886118,217270733278,qC7,qG5,230157364434]⟩,⟨[Xhb,X0,X1,X6,X8,X2,Xyi,X3r,X5f,Xac,X34,Xi,Xp6,X2m0,X1y5],[2,qA0,114009381210,qA3,qC1,qC6,95584541682,212823936924,-106411968262,qK6,38896764640,140551611800,qC7,95584541682,230157364434]⟩]
private theorem Ka:FQ.allOk 14 C9=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE6463x289tr2:EvenRules53 64 ⟨29390421146,19190668623,-39999997000,9725053443,21826077528,40000000000,-19665364903,0,7779599235,40000000120,1082742658,1727459808,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.he.1
  have x:=h.q.hv.2
  have y:=h.pay.pos
  have o:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with j|j|j;rcases h.zeros60 with ⟨t,l⟩|⟨t,l⟩|⟨t,l,m,d⟩|⟨t,l,m,d⟩|⟨t,l,m,d⟩|⟨t,l,m,d⟩|⟨t,l,m,d⟩;exact l0 Kq 0 ζ n s h.q.hv.1 x h.q.hr h.bi h.so y ezr j t;rcases step53 k (-1) with u0|u0;exact l0 Kq 1 ζ n s h.q.hv.1 x h.q.hr h.so y o ut erz u0;exact l0 Kq 2 ζ n s h.q.hr h.bi y o ut ezr erz j u0;exact p0 Kp 0 ζ n s x h.bi h.so y o ut kz j l m;exact p0 Kp 0 ζ n s x h.bi h.so y o ut kz j l m;exact p0 Kp 0 ζ n s x h.bi h.so y o ut kz j l m;exact p0 Kp 1 ζ n s x h.bi h.so y o ut j l m d;exact p0 Kp 2 ζ n s x h.bi h.so y o ut j l m d;exact p0 Kp 3 ζ n s h.q.hv.1 x h.bi h.so o h.pay.floor ut az hz.hw j;exact l0 Kq 3 ζ n s x h.q.hK h.bi h.so y o uk kwz j
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact LB fun ζ=>p0 Kp 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.pay.pos h.pay.pole.1 ur hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have y:=h.q.hc
  have u2:=h.q.hi
  have u4:=h.q.hv.1
  have u5:=h.q.he.1
  have u6:=high.w5
  have u9:=h.pay.pole.1
  have v0:=h.pay.floor
  have v4:=h.q.he.2
  have v6:=h.pay.pos
  have v9:=h.q.hv.2
  have y0:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases splitMultiple53 hb0 (by decide) 2 with n|n
  ·rcases splitGap53 y0 (by decide) 25 with j|j;exact q0 Ka 0 ζ u4 h.b0 v6 u9 av yn ya cm hg ie la l n j;rcases h.highCash64 high.toHigh53 with ⟨v2,d⟩|v2|⟨v2,d,v7,v5⟩|⟨v2,d,v7,v5⟩;rcases h.uCases with m|⟨m,u3,y6,y7,y8⟩;rcases splitGap53 h.modT (by decide) 0 with o|o;exact FQ.f2 K12 0 v2 m o;rcases step53 k 38 with u1|u1;exact p0 Kp 5 ζ u5 u4 h.b0 h.so v6 un cm hg ie j o u1;exact p0 Kp 6 ζ u5 u2 h.bi v6 un cm hg ie n j o u1;exact j0 K9 0 ζ u5 u4 h.b0 h.so v6 um cm hg ie l n v2 y6;rcases h.bucket hg with m|⟨m,u3⟩|⟨m,u3⟩|⟨m,u3⟩;rcases step53 k 38 with o|o;exact p0 Kp 7 ζ y u5 u4 h.b0 h.so v6 un ut hg ie j o;exact p0 Kp 8 ζ y u5 u2 h.bi v6 u9 ut hg ie n j o;exact j0 K9 1 ζ u4 h.q.ha h.b0 h.so v6 u9 av ie hw l n m u3;exact r0 Kw 0 u4 v9 h.q.ha h.b0 h.so hw l n m;exact r0 Kw 1 u4 v9 h.q.ha h.b0 h.so hw l n m;rcases splitGap53 (remAeps73 a) (by decide) 0 with m|m;exact FQ.f2 K12 1 ay d m;rcases step53 r 52 with o|o;exact t0 K1m 0 u4 h.b0 h.so hg ie l n j d o;exact p0 Kp 9 ζ u5 u2 h.bi h.so v6 u9 ut cm hg ie n o;exact j0 K9 2 ζ v4 u4 h.b0 h.so u9 v0 ut cm hg ie l n v7
  ·rcases h.bucket hg with j|⟨j,y1⟩|⟨j,y1⟩|⟨j,y1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨v2,d⟩|⟨v2,d,v7,v5⟩|⟨v2,d,v7,v5⟩|⟨v2,d,v7,v5,y9⟩|⟨v2,d,v7,v5,y9⟩
    ·rcases h.cash67 with m|⟨m,u3⟩;exact FQ.f1 Y8 0 v2 m;rcases splitGap53 (remAeps73 a) (by decide) 1 with o|o;rcases step53 k 53 with u1|u1;exact q0 Ka 1 ζ y u4 h.bi v0 un ay ie lm l n j u3 o u1;rcases splitGap53 h.modT (by decide) 22 with u7|u7;rcases step53 p 58 with s|s;exact l0 Kq 4 u5 u2 un ay lm l j u3 o u1 u7 s;rcases step53 T 87 with u0|u0;rcases step53 p 62 with t|t;exact l0 Kq 5 u5 u2 un ay lm l j u3 o u1 u0 t;rcases splitGap53 h.modT (by decide) 21 with x|x;exact q0 Ka 2 ζ y u5 u2 h.bi un ay ie lm l j u3 o u1 x;exact FQ.f2 K12 2 un u0 x;rcases step53 w 86 with t|t;exact j0 K9 3 ζ y u5 u2 h.bi un ie lm l j u3 u1 u7 t;exact q0 Ka 3 ζ y u4 h.bi un ay ie lm l j u3 o u1 u7 t;rcases step53 p 53 with s|s;rcases step53 r 44 with u0|u0;exact j0 K9 4 ζ y u4 h.bi v0 un ie lm l j u1 u7 s u0;exact q0 Ka 4 ζ y u4 h.bi v0 un ay ie l n j u3 o s u0;rcases step53 a 2 with u0|u0;rcases splitGap53 (remAeps73 a) (by decide) 0 with t|t;rcases splitGap53 y0 (by decide) 21 with x|x;exact j0 K9 5 ζ y u4 h.q.ha h.bi un hg ie l high.w2 u3 u1 s x;exact q0 Ka 5 ζ y u5 u2 h.bi v0 un ay ie l n j u3 t x;rcases step53 w 86 with x|x;exact q0 Ka 6 ζ y u5 u2 h.bi v0 un ya hg ie l u1 u7 t x;exact f0 Kv 0 u4 v9 ie lm l j u0 x;rcases step53 r 44 with t|t;exact j0 K9 6 ζ y u4 h.bi un hg ie lm l u3 u1 s u0 t;exact q0 Ka 7 ζ y u5 u2 h.bi v0 un ay ie l n j u3 o t;rcases splitGap53 y0 (by decide) 22 with u1|u1;exact q0 Ka 8 ζ y u4 h.bi v0 un ya ie lm u6 n j u3 o u1;rcases step53 p 47 with u7|u7;rcases step53 a 6 with s|s;exact j0 K9 7 ζ y u4 h.bi v0 un ie l n j u3 u1 u7 s;rcases step53 T 83 with u0|u0;exact l0 Kq 6 u4 v0 un ie l u6 n j u3 u7 s u0;rcases h.uCases with t|⟨t,w0,w1,w3,w4⟩;rcases step53 k 53 with x|x;exact f0 Kv 1 u4 v9 ie u6 n j u1 x;exact j0 K9 8 ζ y u4 h.bi v0 un ie l u6 j u3 u7 u0 x;rcases step53 k 53 with x|x;exact f0 Kv 1 u4 v9 ie u6 n j u1 x;exact j0 K9 9 ζ y u4 h.bi v0 ie l u6 n j u3 u7 t x;rcases step53 k 53 with s|s;exact f0 Kv 1 u4 v9 ie u6 n j u1 s;rcases splitGap53 h.modT (by decide) 21 with u0|u0;rcases step53 p 48 with t|t;rcases splitGap53 (remAeps73 a) (by decide) 4 with x|x;exact l0 Kq 7 u5 v0 un ay l u6 j u3 s u0 t x;rcases step53 T 83 with u8|u8;exact l0 Kq 8 u5 u4 un ie l u6 n j u3 s t u8;rcases h.uCases with v1|⟨v1,w6,w7,w8,w9⟩;exact q0 Ka 9 ζ y u5 u2 h.bi ya ie l u6 j u7 s x u8 v1;exact j0 K9 10 ζ y u5 u2 h.bi uv l u6 j u3 u7 s u0 v1;rcases step53 r 47 with x|x;rcases splitGap53 y0 (by decide) 23 with u8|u8;exact j0 K9 11 ζ y u5 u2 h.bi un ie l u6 j u3 s u0 u8;exact FQ.f2 K12 3 u5 x u8;rcases splitGap53 (remAeps73 a) (by decide) 4 with u8|u8;exact q0 Ka 10 ζ y u5 u2 h.bi un ay ie l n j u3 u0 x u8;rcases step53 T 83 with v1|v1;exact j0 K9 12 ζ y u5 u2 h.bi un ie l u6 n j u3 s v1;exact q0 Ka 11 ζ y u5 u2 h.bi ya ie u6 j u3 s t x u8 v1;rcases step53 w 88 with t|t;exact j0 K9 13 ζ y u5 u2 h.bi v0 un ie l j u1 s u0 t;exact j0 K9 14 ζ y u5 u4 h.bi v0 un ie l u6 j s u0 t
    ·rcases splitGap53 y0 (by decide) 21 with m|m;rcases step53 r 42 with o|o;exact f0 Kv 2 u4 v9 h.q.ha hg lm l d o;exact j0 K9 15 ζ y v9 h.bi u9 ut l n j d v7 v5 m o;rcases h.highCash64 high.toHigh53 with ⟨o,v8⟩|o|⟨o,v8,y2,v3⟩|⟨o,v8,y2,v3⟩;exact FQ.f1 Y8 1 v2 o;exact j0 Kj 0 ζ y u5 u2 h.bi u9 ut ie l n j v5 m o;rcases splitGap53 (remAeps73 a) (by decide) 0 with u1|u1;exact FQ.f2 K12 1 ay v8 u1;rcases step53 p 189 with u7|u7;exact j0 Kj 1 ζ y u4 h.bi u9 ut ie l n j d m v3 u7;exact q0 Ka 12 ζ y u5 u2 h.bi u9 ut ya ie l n j d u1 u7;exact j0 Kj 2 ζ y u2 h.bi u9 ut ie l n j d v7 m v3
    ·rcases h.vCases with m|⟨m,u3,y6,y7,y8,k0⟩;rcases h.highCash64 high.toHigh53 with ⟨o,v8⟩|o|⟨o,v8,y2,v3⟩|⟨o,v8,y2,v3⟩;exact FQ.f1 Y8 1 v2 o;exact j0 Kj 3 ζ y u2 h.bi u9 ut lm l n j d v5 m o;exact j0 Kj 4 ζ y u2 h.bi u9 ut l n j d m v8 y2 v3;rcases step53 a 18 with u1|u1;rcases splitGap53 (remAeps73 a) (by decide) 8 with u7|u7;rcases splitGap53 y0 (by decide) 25 with s|s;rcases step53 a 14 with u0|u0;rcases splitGap53 (remAeps73 a) (by decide) 6 with t|t;rcases splitGap53 y0 (by decide) 24 with x|x;rcases step53 k 54 with u8|u8;rcases step53 b 0 with v1|v1;rcases step53 i 0 with y3|y3;rcases step53 a 7 with y4|y4;rcases step53 r 46 with y5|y5;exact j0 Kj 5 ζ y u2 u9 ut l u6 n j d m v3 v1 y5;exact FQ.f5 K1q 0 l n j u8 y4 y5;exact r0 Kw 2 l u6 n j d m u8 y3 y4;exact FQ.f3 Y2d 0 v4 d m y3;exact FQ.f4 Y1i 0 v4 h.bi d m v1;exact j0 Kj 6 ζ y u2 h.bi u9 ut l u6 j d m v3 x u8;exact q0 Ka 13 ζ y u2 h.bi u9 ut ay l n j d m v3 t x;rcases step53 r 50 with x|x;exact r0 Kw 3 v4 ya hg l u6 d m t x;exact j0 Kj 7 ζ y u2 h.bi u9 ut l n j m v3 s u0 x;rcases step53 k 54 with t|t;exact r0 Kw 4 v4 l u6 n j d m u0 t;rcases step53 b 0 with x|x;rcases step53 i 0 with u8|u8;rcases step53 p 74 with v1|v1;exact t0 K1m 1 v4 l u6 j m v3 s t u8 v1;exact j0 Kj 8 ζ y u9 ut hg l u6 n m s u0 x u8 v1;exact FQ.f3 Y2d 0 v4 d m u8;exact FQ.f4 Y1i 0 v4 h.bi d m x;exact q0 Ka 14 ζ y u2 h.bi u9 ut ay l n j d m v3 u7 s;rcases step53 w 93 with s|s;exact q0 Ka 15 ζ y u2 h.bi u9 ut ya hg l n d m v3 u7 s;exact f0 Kv 3 v4 l u6 j d m u1 s;rcases step53 p 52 with u7|u7;rcases step53 e 0 with s|s;exact FQ.f3 Y2d 1 u2 d m s;rcases step53 b 0 with u0|u0;rcases step53 i 0 with t|t;exact r0 Kw 5 v0 l u6 n j u1 u7 s t;exact FQ.f3 Y2d 0 v4 d m t;exact FQ.f4 Y1i 0 v4 h.bi d m u0;rcases step53 e 0 with s|s;exact FQ.f3 Y2d 1 u2 d m s;rcases step53 b 0 with u0|u0;rcases step53 i 0 with t|t;rcases step53 p 54 with x|x;exact r0 Kw 6 v0 l u6 n j u1 s t x;rcases step53 k 55 with u8|u8;exact f0 Kv 4 l u6 n j u1 s t u8;exact j0 Kj 9 ζ y u9 v0 ut l u6 j m u1 s u0 t u8;exact FQ.f3 Y2d 0 v4 d m t;exact FQ.f4 Y1i 0 v4 h.bi d m u0;exact g0 Yo 0 v4 u2 high.w2 v7 m u3
    ·exact j0 Kj 10 ζ y u5 u4 h.bi u9 ut ie lm l u6 n j v5
    ·exact j0 Kj 10 ζ y u5 u4 h.bi u9 ut ie lm l u6 n j v5
   ·exact j0 Kj 11 ζ u5 u2 h.bi h.so v6 u9 av ie lm la l j y1
   ·exact j0 Kj 12 ζ u5 u2 h.bi h.so v6 u9 av ie lm la l j y1
   ·exact j0 Kj 13 ζ u5 u4 h.bi h.so v6 u9 ut cm ie lm l high.w2 y1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE6463x289tr2

section ProofsLocalPay71PriceProofE6463x98
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Ca:List FQ.C:=[⟨[Xw,X39i,X48o],[1,1,1]⟩]
private theorem K1r:FQ.allOk 2 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[⟨[X1,X1y,X1ro,Xeo,X26r],[2,2,2,2,1]⟩,⟨[X1,X1y,X1ro,X1d2,X26r],[2,2,2,2,1]⟩,⟨[Xp4,X1jn,X1d2,Xsf,X26r],[2,2,2,-2,1]⟩,⟨[Xp4,X1jn,X1wl,Xsf,X26r],[2,2,2,-2,1]⟩,⟨[X1,X7,Xpq,X48p,X39j,Xi],[4,1,1,1,2,3]⟩]
private theorem K13:FQ.allOk 5 Cb=true:=by decide +kernel
@[reducible] private noncomputable def Cc:List FQ.C:=[⟨[Xw,X1nz,X2hy,Xo,Xrw,X1g5,X48q],[19,8,2,3,3,6,12]⟩,⟨[Xw,X15q,Xo,X19b,Xrw,X48r,X48s],[19,2,5,8,5,8,10]⟩,⟨[Xw,X7,X22,X1f,Xgp,X48t,X26s],[5,3,3,3,1,-4,6]⟩]
private theorem K1e:FQ.allOk 6 Cc=true:=by decide +kernel
@[reducible] private noncomputable def Cd:List FQ.C:=[⟨[Xw,X7,X22,X1f,X4f,X48u,X48v,X48w],[2,7,3,1,1,1,2,3]⟩,⟨[X1,X1y,Xba,Xoe,X39k,X12n,X48x,X48y],[10,4,6,2,5,8,2,10]⟩,⟨[X1,X1y,Xba,Xoe,X39k,X12n,X16t,X48z],[10,4,6,2,5,8,10,2]⟩,⟨[Xw,X1nz,Xbq,X17n,X2h,X14e,X1kw,X490],[11,12,-10,2,5,5,10,18]⟩,⟨[Xw,X15q,Xo,X491,X19b,Xrw,X492,X16t],[9,2,5,5,8,5,2,10]⟩,⟨[Xw,X1nz,Xbq,X17n,X2h,X14e,X493,X1kw],[29,12,-10,2,5,5,18,10]⟩,⟨[X1,X1y,X2n0,Xrx,X15w,X1ag,X1ah,X2d4],[6,4,2,2,2,3,3,3]⟩,⟨[Xw,X7,X22,X39l,X1uq,X494,X39m,X1ee],[5,3,3,3,4,1,3,6]⟩,⟨[X1,Xgc,Xtc,Xz3,X11c,X11d,X21s,X21t],[3,3,4,3,1,3,2,8]⟩,⟨[X1,X1y,Xba,Xki,Xkj,X495,X496,X497],[3,2,1,1,3,2,3,3]⟩]
private theorem K6:FQ.allOk 7 Cd=true:=by decide +kernel
@[reducible] private noncomputable def Ce:List FQ.C:=[⟨[Xw,X7,X22,X39n,X1uq,X498,X10v,X39o,X1ee],[10,12,6,6,8,2,9,9,12]⟩,⟨[Xw,Xiz,Xkf,X2h,X499,X19b,Xyu,X2a8],[7,2,6,3,3,4,3,6]⟩,⟨[X1,X1y,X1y9,Xtt,X39p,X29p,X49a,X39q,X49b],[3,2,3,1,1,6,8,6,3]⟩]
private theorem K1f:FQ.allOk 8 Ce=true:=by decide +kernel
@[reducible] private noncomputable def Cf:List FQ.C:=[⟨[Xw,X7,X5,X1f,X1fv,Xwd,Xwe,X49c,X49d,X4b],[4,4,2,2,6,1,-3,1,5,4]⟩,⟨[X6p,Xsg,X2h,X49e,X217,X1ne,X49f,X49g,X49h,X49i],[1170,114,894,580,2796,314,29,1874,58,1460]⟩,⟨[Xw,X8g,Xo,X19b,X49j,X49k,X49l,X39r,X49m,X1kv],[23,20,21,40,1,1,20,40,2,30]⟩]
private theorem K1g:FQ.allOk 9 Cf=true:=by decide +kernel
@[reducible] private noncomputable def Cg:List FQ.C:=[⟨[Xhw,Xx5,Xzb,X4b,X49n,X2d3,X181,X49o,X49p,X49q,X1yt],[1460,1170,114,894,580,2796,314,29,1874,58,1460]⟩]
private theorem K1s:FQ.allOk 10 Cg=true:=by decide +kernel
@[reducible] private noncomputable def Ch:List FQ.C:=[⟨[Xcq,X0,Xc,X1,X4a,X6,Xe,Xk,X19,Xrs,Xi,X49r],[2,qC8,6255755780,2362361982,6255829782,1868405022,qC9,1247492084,qK7,qK7,5702904652,qB4]⟩,⟨[Xcq,X0,X5,X7,Xe,Xk,X19,X1r,Xrs,X8n,X25,X49s],[2,qC8,19320118468,4387350758,7503223864,7503247864,qK7,6255755780,qK7,12511437558,14536426334,qM2]⟩,⟨[Xcq,X0,Xc,X5,X7,Xe,X1e,Xk,X19,Xrs,X5l,X1rp],[1,qA2,2085239593,1319100862,108435786,1666372339,1042638297,qD4,6000,6000,qM3,416438804]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,X19,Xrs,Xi,Xn0,Xvi,X1rp],[2,qC8,7503223864,qK8,qG8,1247492084,qK7,qK7,qF2,9998234034,qC9,qC2]⟩,⟨[Xcq,X0,Xc,X5,X7,Xe,Xk,X19,Xrs,X9y,Xlj,X25],[1,qA2,qM2,4650611294,941313394,qC2,qD4,6000,6000,qB4,2498632824,383249322]⟩,⟨[Xcq,X0,Xc,X6,Xk,X19,Xrs,Xi,Xn0,X9y,X2hz,X5l],[1,qA2,qM2,qD7,qD4,6000,6000,qD0,qJ8,qB4,qC2,qF8]⟩,⟨[Xcq,X0,Xc,X5,X7,Xe,Xk,X19,Xrs,X16,Xlj,X2i0],[3,qJ9,qG9,4916772974,565174955,5238984614,qM4,18000,18000,qM5,2978368018,3367782488]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,X19,Xrs,X16,Xi,X1rq,X1ai],[1,qA2,3751611932,3057314019,qD7,qD4,6000,6000,qC2,qD0,qJ8,qC4]⟩,⟨[Xcq,X0,Xc,X5,X7,Xe,Xk,X19,Xrs,X16,X186,X1fc],[1,qA2,1443986646,3884112650,749688733,2307625286,qD4,6000,6000,191624661,qM3,1683891244]⟩,⟨[Xcq,X0,Xc,X1,X6,Xa,Xk,Xrs,X1j,X15x,Xel,Xlj],[1,qA2,qK0,qF8,qD7,6000,qC4,6000,qD0,qB4,qC2,2498632824]⟩,⟨[Xcq,X0,Xc,X1,X6,Xa,Xk,Xrs,X1j,X15x,X65,X1rq],[1,qA2,qK0,qF8,qD7,6000,qC4,6000,qD0,qB4,qC2,qJ8]⟩,⟨[Xcq,X0,Xc,X1,X7,Xe,Xa,Xk,Xrs,X1j,X1rp,X49t],[2,qC8,6255755780,1102852113,1259509869,4375382975,qK7,qC9,qK7,-6808754912,qB4,3127914891]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,X19,Xr,Xrs,Xyh,Xvi,X1rp],[2,qC8,7503223864,qK8,qG8,11940269072,qK7,qF2,qK7,9998234034,qC9,qC2]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,X19,Xr,Xrs,X16,Xvi,X39s],[1,qA2,3751611932,557446949,qD7,5970134536,6000,qD0,6000,4999117017,qC4,1249933535]⟩,⟨[Xcq,X0,Xc,X1,X6,Xe,Xk,X19,Xrs,X16,Xyh,Xi],[1,qA2,qK0,2433579977,934202511,qC4,qD4,6000,6000,qB4,1252398986,2851452326]⟩,⟨[Xcq,X0,Xc,X1,X6,Xa,Xk,Xrs,Xyh,X1j,Xel,X1rp],[2,qC8,6255755780,qK8,qG8,qK7,qC9,qK7,6255829782,qF2,qC9,qB4]⟩]
private theorem Kb:FQ.allOk 11 Ch=true:=by decide +kernel
@[reducible] private noncomputable def Ci:List FQ.C:=[⟨[Xcq,X0,Xc,X1,X6,Xk,X19,Xr,Xrs,X1jp,X1ai,X1rp],[2,qC8,7503223864,qK8,qG8,11940269072,qK7,qF2,qK7,9998234034,qC9,qC2]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,X19,Xr,Xrs,X16,X1ai,X39s],[1,qA2,3751611932,557446949,qD7,5970134536,6000,qD0,6000,4999117017,qC4,1249933535]⟩,⟨[Xcq,X0,Xc,X1,X6,Xe,Xk,X19,Xrs,X16,X1jp,Xi],[1,qA2,qK0,2433579977,934202511,qC4,qD4,6000,6000,qB4,1252398986,2851452326]⟩,⟨[Xcq,X0,Xc,X1,X6,Xa,Xk,Xrs,X1fc,X1kv,X1j,Xel],[1,qA2,qM2,qF8,qD7,6000,qC4,6000,qB4,2498632824,qD0,qC2]⟩,⟨[Xcq,X0,Xc,X1,X6,Xe,Xk,X19,Xr,Xrs,X16,X1kw],[1,qA2,qK0,2433579977,934202511,qC4,3475198368,6000,2851452326,6000,qB4,1252398986]⟩,⟨[Xcq,Xc,X1,X5,X7,Xe,Xk,X19,X1wm,Xrs,X39t,X49u],[1,2085239593,qM3,1319100862,108435786,1666372339,qD4,6000,qA2,623138920,416438804,1042638297]⟩,⟨[Xcq,X0,Xc,X6,X7x,Xi,Xt0,Xop,Xjq,Xzn,Xhq,Xqw],[10,6231329200,4176735524,15579365530,qK8,53463884940,15286570095,44452451728,3118730210,3118670210,qM6,5574469490]⟩,⟨[Xcq,X0,Xc,X1,X6,X7x,Xi,Xt0,Xop,Xjq,Xzn,Xi0],[2,qC8,qM7,qM6,qG8,qC9,qF2,619420263,4989860336,qD4,qC4,3760893614]⟩,⟨[Xcq,X0,Xc,X6,Xk,X7x,Xi,Xop,X5h,Xak,Xvu,X1q1],[5,qD8,11260309819,23076252860,3118730210,qC2,qG1,9996969788,30000,15286570095,12499335350,619420263]⟩,⟨[Xcq,X0,Xc,X6,Xk,X7x,Xi,Xop,X5h,Xi0,X1q1,X49v],[5,qD8,17374937857,7789682765,3118730210,qF8,qG1,22226225864,30000,12499335350,12848676339,15286570095]⟩,⟨[Xcq,X0,Xc,X6,Xk,X7x,Xi,Xt0,Xop,X5h,Xi0,Xak],[2,qC8,qM7,qM8,1247492084,qC9,qF2,619420263,4989860336,qK7,3760893614,qM6]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,X7x,Xi,Xt0,Xop,X5h,X39u],[2,qC8,qM7,qM6,qG8,1247492084,qC9,qF2,619420263,4989860336,qK7,3760893614]⟩,⟨[Xcq,X0,Xc,X1,X6,Xa,Xk,X7x,Xi,Xt0,Xop,X39u],[2,qC8,qM7,qM6,qG8,qK7,qC9,qC9,qF2,619420263,4989860336,3760893614]⟩,⟨[Xcq,X0,Xc,X1,X6,Xa,Xk,Xrs,Xi,Xhq,Xi0,X39v],[1,qA2,qM2,qF8,qD7,6000,qC4,6000,qD0,qB4,qJ8,qC2]⟩,⟨[Xcq,X0,X6,Xa,Xk,X7x,Xi,Xop,Xso,X1aw,Xvu,X1q1],[10,6231329200,15579365530,60000,6237340420,4998499894,38177314845,19993939576,15286570095,23339090647,24998670700,24577931173]⟩,⟨[Xcq,X0,Xc,X6,Xa,Xk,X7x,Xi,Xt0,Xop,Xak,X1q2],[5,qD8,3760708609,10576917510,30000,3118670210,4999117017,qG1,6249667675,19996438068,2787234745,1880446807]⟩]
private theorem K0:FQ.allOk 11 Ci=true:=by decide +kernel
@[reducible] private noncomputable def Cj:List FQ.C:=[⟨[Xcq,X0,Xa,Xk,X7x,Xi,Xt0,Xop,Xso,X1aw,X2m,Xqw],[11,6854462120,66000,6861074462,15087745777,57399885022,23973489734,60350917108,1410388412,8226671315,17137302083,20448441698]⟩,⟨[Xcq,X0,X1,Xa,Xk,X7x,Xi,Xt0,Xop,Xso,X2m,Xi0],[6,3738797520,16453342630,36000,3742404252,3742404252,28317511352,1858260789,14969581008,qM7,9347619318,11282680842]⟩,⟨[Xcq,X1,X6,Xe,Xk,X19,Xi,X1f0,Xs0,X49w,X1wn,X49x],[6,25854353286,5605104063,3742515255,3742476252,36000,17108269944,-2492567680,qC8,18767156337,18767267340,3757085955]⟩,⟨[Xcq,Xc,X5,Xe,Xk,X19,X7x,X1f0,Xs0,X39j,X5l,X39w],[15,41270287986,13280365770,23369048295,9356190630,90000,2823940182,5064341528,qD8,9240090540,22490661990,16836977847]⟩,⟨[Xcq,X1,X6,Xk,X19,X7x,Xi,X1f0,Xs0,X2i1,X49y,X49z],[15,45859710285,23369048295,9356190630,90000,7497749841,80195827410,23759580164,qD8,37498006050,33780929457,31922668668]⟩,⟨[Xcq,Xc,X1,X6,Xk,X19,Xi,X1f0,Xs0,X2i1,X4a0,X4a1],[3,qG9,16669691898,qH0,qM4,18000,16039165482,-1246283840,qA2,7499601210,qM5,7497749841]⟩,⟨[Xcq,Xc,X1,X6,Xe,Xk,X19,X7x,Xi,X1f0,Xs0,X4a2],[12,26281439250,8547624177,3696036216,14999202420,7484952504,72000,qM5,4159852248,17521055500,2492531680,13140941631]⟩]
private theorem Kr:FQ.allOk 11 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[⟨[Xcq,Xc,X3,X7,Xk,X19,X1wm,Xrs,X1ff,Xhx,Xi,X5l,X4a3],[1,1877944355,625582370,941930517,qD4,6000,qA2,4374170730,1249933535,-1875515905,346654354,2114766379,qH1]⟩,⟨[Xcq,X0,Xc,Xk,Xr6,Xhx,Xi,Xt0,Xop,X5h,Xnn,Xqw,X2m],[1,qA2,1380111759,qD4,2371500173,7114500519,qD0,2307625286,4742994346,6000,qC4,qM3,qD7]⟩,⟨[Xcq,X0,Xc,X6,Xk,Xr6,Xhx,Xi,Xt0,Xop,X5h,Xnn,Xak],[1,qA2,2085239593,qM3,qD4,1666372339,4999117017,qD0,1249933535,3332738678,6000,qC4,557446949]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,Xr6,Xhx,Xi,Xop,X5h,Xnn,Xi0],[3,qJ9,8755585849,9171942057,qH0,qM4,qC2,7497749841,16039165482,4998481894,18000,qH2,7499601210]⟩,⟨[Xcq,X0,X1,X3,X6,Xa,Xk,Xr6,Xhx,Xi,Xt0,Xop,X1yc],[9,5608196280,3127442056,1889580485,14021428977,54000,5613606378,9365366314,35599285805,38724729098,11249401815,33737052354,9392767348]⟩,⟨[Xcq,X0,Xc,X1,X6,Xa,Xk,Xr6,Xhx,Xi,Xop,X29q,Xi0],[1,qA2,2398750248,3369181040,qD7,6000,qC4,729127642,qC2,qD0,2081983326,311867021,qJ8]⟩,⟨[Xcq,X0,X1,X6,Xa,Xk,Xhx,Xi,Xt0,Xop,X34,X2me,X1yc],[9,5608196280,12492808370,14021428977,54000,5613606378,16868553177,29359362784,11249401815,33737052354,9365366314,11254946799,28123499976]⟩,⟨[Xcq,Xc,X1,X7,Xe,Xk,X19,Xr6,X1ff,Xhx,Xi,X39x,X5r],[6,13763836544,8935104054,30580371,5621002731,3742476252,36000,qH1,1878598479,7495898472,2079926124,-1246365844,-3738797520]⟩,⟨[Xcq,Xc,X1,X5,X7,Xe,Xk,X19,X1ff,Xhx,X1f0,Xs0,X4a4],[15,37534423677,12963263184,32298172494,14138196354,18739755303,9356190630,90000,9383744673,-9383744673,-24998908546,qD8,9374496951]⟩,⟨[Xcq,Xc,X6,Xk,X19,Xr6,Xhx,Xi,X1f0,Xs0,X39q,X2i1,X4a5],[3,14870213887,qH0,qM4,18000,qF8,16669691898,16039165482,9866844092,qA2,9171942057,7499601210,11043144183]⟩,⟨[Xcq,Xc,X1,X7,Xe,Xk,X19,X1wm,Xr6,X1ff,Xhx,Xi,Xoj],[6,13763836544,8935104054,30580371,5621002731,3742476252,36000,2492431676,qH1,1878598479,7495898472,2079926124,1246365844]⟩,⟨[Xcq,Xc,X1,X7,Xe,Xa,Xk,X1wm,Xrs,Xhx,X1j,X1no,X39t],[5,15639389450,7449002619,1584817227,9374499992,30000,3118670210,qD8,9371524382,-3127914891,-10766057498,-3127914891,qH1]⟩,⟨[Xcq,X0,Xc,X1,X6,Xa,Xk,Xhx,Xu,X1j,X1no,Xt0,Xop],[3,qJ9,qG9,7295191906,qH0,18000,qH2,5622851059,9374499992,-21458834486,5622851059,qH3,11245684118]⟩,⟨[Xcq,Xc,X1,X6,Xe,Xa,Xk,Xhx,Xu,X1j,X1no,X39x,X5r],[3,qG9,6045258371,924009054,qH3,18000,qH2,qL6,qH1,-11459366206,qL6,-623182922,-1869398760]⟩,⟨[Xcq,Xc,X1,X6,Xe,Xa,Xk,Xhx,Xu,X1j,X1no,X1f0,Xs0],[3,qG9,6045258371,924009054,qH3,18000,qH2,qL6,qH1,-11459366206,qL6,-50002,qA2]⟩,⟨[Xcq,Xc,X1,X6,Xe,Xa,Xk,X1wm,Xhx,Xu,X1j,X1no,Xoj],[3,qG9,6045258371,924009054,qH3,18000,qH2,1246215838,qL6,qH1,-11459366206,qL6,623182922]⟩]
private theorem K3:FQ.allOk 12 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[⟨[Xcq,X0,X1,X6,X10x,Xr6,Xhx,Xi,Xt0,Xop,Xjq,Xzn,Xhq,X160],[5,qD8,9042953524,7789682765,qK1,qM9,24995585085,qG1,6249667675,25004651762,1559365105,1559335105,9392767348,qK1]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,Xr6,Xhx,Xi,Xop,X39y,Xnn,X4a6,Xi0],[3,qJ9,8755585849,9172090557,qH0,1871247126,2499272447,7497839841,16039165482,4998571894,4500,1871247126,4500,7499781210]⟩,⟨[Xcq,X0,X1,X6,Xk,X10x,Xr6,Xhx,Xi,Xt0,Xop,X5h,Xhq,X160],[5,qD8,9042953524,7789682765,3118730210,qK1,qM9,24995585085,qG1,6249667675,25004651762,30000,9392767348,qK1]⟩,⟨[Xcq,X0,Xk,X1d6,Xhx,X7x,Xi,Xt0,Xop,X5h,Xhq,X1yd,Xqw,X2m],[20,qK9,12474920840,5170883794,-5170883794,28458002076,qJ1,43567063823,103490120716,120000,5641553648,5170883794,37136786246,qL0]⟩,⟨[Xcq,X0,Xc,X6,Xk,Xhx,X7x,Xi,Xop,X39y,X4a7,Xak,Xvu,X1q1],[5,qD8,11260279819,23076500360,3118745210,37500,2499272447,qG1,9997134788,7500,7500,15286817595,12499635350,619472763]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,X1d6,Xrs,Xhx,Xi,X5h,X1yd,Xi0,X39v],[1,qA2,qK0,qF8,qD7,qD4,qB4,3751037810,-1875515905,qD0,6000,qB4,qJ8,4374765852]⟩,⟨[Xcq,X0,X1,X6,Xk,X10x,Xhx,X7x,Xi,Xop,X5h,Xi0,X1q2,X39z],[7,4361930440,32661507952,10905555871,4366222294,11260309819,11260309819,1246887962,37424719458,27508129486,42000,17499069490,19401369306,11260309819]⟩,⟨[Xcq,X0,Xc,Xk,X1d6,Xhx,X7x,Xi,Xt0,Xop,X5h,X26t,X26u,X2m],[20,qK9,5641553648,12474920840,qM8,-7991660618,28458002076,qJ1,42156675411,97848567068,120000,qM8,34316009422,qL0]⟩,⟨[Xcq,X0,X1,X6,Xa,Xk,X10x,Xhx,Xi,Xt0,Xop,X34,X1q2,X39z],[3,qJ9,29162936102,qH0,18000,qH2,qH9,qH9,22285787584,qH3,29994684102,qM9,28123499976,qH9]⟩,⟨[Xcq,X0,Xa,Xk,X1d6,Xhx,X7x,Xi,Xt0,Xop,X1q2,X26t,X26u,X2m],[20,qK9,120000,12474680840,5170883794,-5170883794,28458002076,qJ1,43567063823,103490120716,5641553648,5170883794,37136786246,qL0]⟩,⟨[Xcq,X0,X1,X6,Xa,Xk,X10x,Xhx,Xi,Xt0,Xop,X34,Xhq,X160],[3,qJ9,29162936102,qH0,18000,qH2,qH9,qH9,22285787584,qH3,29994684102,qM9,28123499976,qH9]⟩,⟨[Xcq,X0,Xc,Xa,Xk,X1d6,Xhx,X7x,Xi,Xt0,Xop,X26t,X26u,X2m],[20,qK9,5641553648,120000,12474680840,qM8,-7991660618,28458002076,qJ1,42156675411,97848567068,qM8,34316009422,qL0]⟩,⟨[Xcq,X0,X1,X6,Xa,Xk,X10x,Xr6,Xhx,Xi,Xt0,Xop,X160,Xhq],[5,qD8,9042953524,7789682765,30000,3118670210,qK1,qM9,24995585085,qG1,6249667675,25004651762,qK1,9392767348]⟩,⟨[Xcq,X0,Xa,Xk,Xh,Xhx,X7x,Xi,Xt0,Xop,X4a8,X1aw,X4a9,X2m],[35,21809652200,210000,21830691470,113520537002,12339405235,62140510636,73603060288,93105294665,273240643014,2467881047,15631008696,2467881047,54527779355]⟩,⟨[Xcq,Xc,X6,Xe,Xk,X19,X1d6,Xhx,Xi,X1f0,Xs0,X4aa,X5l,X4ab],[3,qG9,924009054,qH3,qM4,18000,qM5,-5626547715,1039963062,-12499379270,qA2,qM5,9170090688,9374496951]⟩]
private theorem K2:FQ.allOk 13 Cl=true:=by decide +kernel
@[reducible] private noncomputable def Cm:List FQ.C:=[⟨[Xcq,X0,Xc,Xk,X1d6,Xhx,X7x,Xi,Xt0,Xop,X29r,X26t,X26u,X4ac,X2m],[20,qK9,5640827648,12474980840,7991654618,-7991504618,28458290076,qJ1,42157173411,97850031068,30000,7991654618,34315805422,30000,qL0]⟩]
private theorem K1t:FQ.allOk 14 Cm=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x98:EvenRules53 1024 ⟨7114500519,5556563966,-5346388494,2499867070,1875515905,-3127882890,-2499249947,0,623132920,5000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with j|j|j;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,j];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,j];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,kwz,j]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have s:=h.q.he.2
  have x:=h.q.hi
  have d:=h.q.hv.1
  have u1:=h.pay.pole.1
  have u3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine LB fun ζ=>?_
  rcases step53 k 2 with o|o;rcases h.vCases with t|⟨t,u7,u2,u4,u8,u9⟩;rcases step53 k 0 with n|n;rcases step53 i 0 with l|l;rcases splitMultiple53 hb0 (by decide) (-1) with j|j;exact l0 Kb 0 ζ m s x h.q.hK h.bi h.so un ut hg t j;exact l0 Kb 1 ζ m d h.b0 h.so un ut ue hg n l j;rcases splitMultiple53 hb0 (by decide) 0 with j|j;exact l0 Kb 2 ζ m s d h.b0 h.so re un ut hg l j;exact FQ.f5 K13 0 d u3 hw n j;rcases splitGap53 h.q.hp (by decide) 0 with l|l;rcases splitMultiple53 hb0 (by decide) 0 with j|j;exact l0 Kb 3 ζ m s x h.bi un ut hg t n l j;exact FQ.f5 K13 1 d u3 hw o j;rcases step53 k 1 with j|j;rcases step53 w 3 with y|y;rcases step53 i 0 with u0|u0;exact l0 Kb 4 ζ m s d h.b0 h.so un ut hg l j u0;exact l0 Kb 5 ζ m s h.bi un ut hg t n l y u0;exact l0 Kb 6 ζ m s d h.b0 h.so un ut hg hw j y;rcases splitGap53 h.q.hp (by decide) 1 with y|y;exact l0 Kb 7 ζ m s x h.bi un ut hg hw t j y;exact l0 Kb 8 ζ m s d h.b0 h.so un ut hg hw o y;rcases splitMultiple53 hb0 (by decide) 0 with n|n;rcases step53 w (-1) with l|l;rcases step53 k 1 with j|j;exact l0 Kb 9 ζ m s x h.bi u1 un hg t u2 u4 j;exact l0 Kb 10 ζ m s x h.bi u1 un hg t u2 l j;exact l0 Kb 11 ζ m s x h.b0 h.so u1 un hg t n l;exact FQ.f5 K13 2 u3 hw o t n;rcases splitGap53 h.q.hp (by decide) 0 with t|t;rcases splitMultiple53 hb0 (by decide) 0 with n|n;exact l0 Kb 12 ζ m s x h.bi un ut uv hg o t n;exact l0 Kb 13 ζ m s x h.bi un ut uv hg hw t n;rcases step53 k 3 with n|n;rcases h.vCases with l|⟨l,v0,v1,u5,v2,v3⟩;exact l0 Kb 14 ζ m s x h.bi h.so un ut hg hw o l;rcases splitMultiple53 hb0 (by decide) 0 with j|j;exact l0 Kb 15 ζ m s x h.bi u1 un hg o l u5 j;exact FQ.f5 K13 3 u3 hw n l j;rcases splitGap53 h.q.hp (by decide) 1 with l|l;rcases splitMultiple53 hb0 (by decide) 0 with j|j;exact l0 K0 0 ζ m s x h.bi un ut uv hg n l j;exact l0 K0 1 ζ m s x h.bi un ut uv hg hw l j;rcases step53 k 4 with j|j;rcases h.vCases with y|⟨y,v4,v5,u6,v6,v7⟩;exact l0 K0 2 ζ m s x h.bi h.so un ut hg hw n y;exact l0 K0 3 ζ m s x h.bi u1 un hg l j y u6;exact l0 K0 4 ζ m s x h.bi h.so un ut uv hg hw j
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have y:=h.q.hc
  have o:=high.eq
  have u0:=high.w5
  have u3:=h.q.hi
  have u5:=h.pay.pole.1
  have u9:=h.q.hv.1
  have v2:=h.q.hp
  have v3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases h.vCases with l|⟨l,v6,y3,y4,y5,y6⟩
  ·rcases splitMultiple53 hb0 (by decide) 2 with n|n
   ·rcases splitGap53 v2 (by decide) 409 with j|j;rcases step53 i 0 with u8|u8;exact t0 K1g 0 m u9 h.q.ha h.b0 hg la o n j u8;rcases step53 w 1229 with s|s;exact p0 K3 0 ζ m h.q.ha h.b0 un ut cm hg la o l u8 s;exact f0 K6 0 m u9 v3 h.b0 h.so n j s;exact l0 K0 5 ζ m u3 u9 h.b0 h.so un ut cm hg n j
   ·rcases h.bucket hg with j|⟨j,v0⟩|⟨j,v0⟩|⟨j,v0⟩
    ·rcases h.mains60 high.toHigh53 with ⟨u8,u7⟩|⟨u8,u7,v4,v7⟩|⟨u8,u7,v4,v7⟩|⟨u8,u7,v4,v7,y2⟩|⟨u8,u7,v4,v7,y2⟩
     ·rcases splitGap53 h.modT (by decide) 0 with s|s;rcases splitGap53 v2 (by decide) 341 with x|x;exact r0 K1f 0 m u9 v3 av hg lm u8 s x;rcases splitGap53 (remAeps73 a) (by decide) 1 with d|d;exact j0 K2 0 ζ y u3 h.bi ay lm o l n j u8 s x d;rcases step53 k 853 with u4|u4;exact l0 K0 6 ζ y m h.bi u0 l n j u8 s x u4;exact l0 K0 7 ζ y m u3 h.bi u0 l n j u8 s u4;rcases h.cash67 with x|⟨x,y0⟩;exact FQ.f1 Y8 0 u8 x;rcases splitGap53 v2 (by decide) 341 with d|d;rcases step53 p 6802 with u4|u4;rcases step53 k 853 with u2|u2;rcases step53 b 0 with u1|u1;exact p0 K3 1 ζ y m un lm o l n j s d u2 u1;exact p0 K3 2 ζ y m h.bi un lm o l n j s d u1;exact j0 K2 1 ζ y m u3 h.bi un lm o l j y0 d u4 u2;rcases step53 k 853 with u2|u2;rcases step53 b 0 with u1|u1;exact p0 K3 1 ζ y m un lm o l n j s d u2 u1;exact p0 K3 2 ζ y m h.bi un lm o l n j s d u1;exact p0 K3 3 ζ y m u3 h.bi un lm o l j s d u2;rcases splitGap53 (remAeps73 a) (by decide) 1 with u4|u4;exact j0 K2 2 ζ y u3 h.bi un ay lm o l n j s d u4;rcases step53 k 853 with u2|u2;rcases step53 p 6784 with u1|u1;rcases step53 b 0 with t|t;exact j0 K2 3 ζ y un ya o u0 l n j s d u4 u2 t;rcases step53 k 852 with u6|u6;exact f0 K6 1 u9 v3 ie u0 n j d u6;rcases splitGap53 v2 (by decide) 342 with v1|v1;exact j0 K2 4 ζ y m h.bi un o u0 l j y0 u1 t u6 v1;exact f0 K6 2 u9 v3 ie u0 n j u2 v1;rcases step53 b 0 with t|t;exact j0 K2 3 ζ y un ya o u0 l n j s d u4 u2 t;rcases step53 k 852 with u6|u6;exact f0 K6 1 u9 v3 ie u0 n j d u6;rcases splitGap53 v2 (by decide) 342 with v1|v1;exact l0 K0 8 ζ y m h.bi un u0 l j s t u6 v1;exact f0 K6 2 u9 v3 ie u0 n j u2 v1;rcases splitGap53 v2 (by decide) 342 with u1|u1;rcases step53 w 1367 with t|t;exact j0 K2 5 ζ y m u3 h.bi un ya hg o l s u4 u2 t;exact l0 K0 9 ζ y m h.bi un u0 l j s u2 u1 t;rcases splitGap53 (remAeps73 a) (by decide) 3 with t|t;exact j0 K2 6 ζ y u3 h.bi un ay o u0 l j s u2 u1 t;rcases step53 k 854 with u6|u6;rcases step53 p 6790 with v1|v1;rcases step53 b 0 with v5|v5;exact q0 K1t 0 ζ y m un ya o u0 l n j y0 t u6 v1 v5;exact l0 K0 10 ζ y m h.bi un u0 l n j s u2 v5;rcases step53 b 0 with v5|v5;exact j0 K2 7 ζ y m un ya o u0 l n j s t u6 v5;exact l0 K0 10 ζ y m h.bi un u0 l n j s u2 v5;exact l0 K0 11 ζ y m u3 h.bi un u0 l n j s u6
     ·exact p0 K3 4 ζ y u3 h.q.ha h.bi u5 un lm o l n j v4
     ·rcases h.highCash64 high.toHigh53 with ⟨s,v8⟩|s|⟨s,v8,y1,v9⟩|⟨s,v8,y1,v9⟩;exact FQ.f1 Y8 1 u8 s;rcases step53 k 853 with x|x;exact r0 K1f 1 m lm o l n j u7 x;exact p0 K3 5 ζ y m u3 h.bi u5 un lm o l j s x;exact p0 K3 6 ζ y u3 h.bi u5 un o l n j u7 v8 y1;rcases splitGap53 v2 (by decide) 341 with x|x;exact g0 K1e 0 m hg lm l u7 v8 x;rcases step53 p 3352 with d|d;rcases splitGap53 (remAeps73 a) (by decide) 1 with u4|u4;exact FQ.f10 K1s 0 ay o u0 l n j u7 v9 x d u4;rcases step53 a 4 with u2|u2;exact t0 K1g 1 o u0 l n j u7 v9 x d u2;rcases step53 r 685 with u1|u1;exact f0 K6 3 m hg o u0 l u7 u2 u1;rcases splitGap53 v2 (by decide) 342 with t|t;exact FQ.f2 K1r 0 m u1 t;rcases splitGap53 (remAeps73 a) (by decide) 3 with u6|u6;exact j0 K2 8 ζ y u3 h.bi u5 un ay o l n j u7 t u6;rcases step53 k 854 with v1|v1;rcases step53 b 0 with v5|v5;exact j0 K2 9 ζ y u5 un ya o u0 l n j t u6 v1 v5;exact FQ.f4 Yc 0 m h.bi l u7 v5;exact l0 K0 12 ζ y m u3 h.bi u5 un u0 l n j v1;rcases splitGap53 (remAeps73 a) (by decide) 1 with u4|u4;exact j0 K2 10 ζ y u3 h.bi u5 un ay o l n j u7 x u4;rcases step53 k 853 with u2|u2;exact f0 K6 4 m u0 l n j u7 x u2;rcases splitGap53 v2 (by decide) 342 with u1|u1;rcases step53 p 3356 with t|t;rcases step53 a 4 with u6|u6;exact t0 K1g 2 m o l j u7 v9 x u2 t u6;exact f0 K6 5 m hg o u0 l u7 u1 u6;rcases step53 w 1367 with u6|u6;exact l0 K0 13 ζ y m u3 h.bi u5 un hg l x u2 u6;exact g0 K1e 1 m u0 l j u7 u1 u6;rcases splitGap53 (remAeps73 a) (by decide) 3 with t|t;exact j0 K2 8 ζ y u3 h.bi u5 un ay o l n j u7 u1 t;rcases step53 k 854 with u6|u6;rcases step53 b 0 with v1|v1;exact j0 K2 11 ζ y m u5 un ya o u0 l n j t u6 v1;exact FQ.f4 Yc 0 m h.bi l u7 v1;exact l0 K0 12 ζ y m u3 h.bi u5 un u0 l n j u6
     ·rcases splitGap53 (remAeps73 a) (by decide) 1 with s|s;rcases splitGap53 v2 (by decide) 341 with x|x;exact f0 K6 6 u9 v3 hg ie lm o u7 x;exact j0 K2 12 ζ y u3 h.bi u5 un ay lm o l n j s x;rcases splitGap53 v2 (by decide) 341 with x|x;exact f0 K6 7 m u9 v3 ya hg lm s x;rcases step53 r 684 with d|d;exact f0 K6 8 u9 ya hg ie lm s x d;rcases step53 k 852 with u4|u4;exact f0 K6 1 u9 v3 ie u0 n j x u4;rcases step53 p 6777 with u2|u2;rcases step53 b 0 with u1|u1;exact j0 K2 13 ζ y u5 un ie o u0 l n j v7 d u2 u1;rcases splitGap53 v2 (by decide) 342 with t|t;exact l0 K0 14 ζ y h.bi u5 un u0 l j v4 d u4 t;exact l0 K0 15 ζ y m h.bi u5 un u0 l n j u1 t;rcases step53 b 0 with u1|u1;rcases step53 k 853 with t|t;exact l0 Kr 0 ζ y u5 un u0 l n j v4 d u1 t;exact l0 Kr 1 ζ y u3 u5 un u0 l n j v4 u1 t;rcases splitGap53 v2 (by decide) 342 with t|t;exact l0 K0 14 ζ y h.bi u5 un u0 l j v4 d u4 t;exact l0 K0 15 ζ y m h.bi u5 un u0 l n j u1 t
     ·rcases splitGap53 (remAeps73 a) (by decide) 1 with s|s;rcases splitGap53 v2 (by decide) 341 with x|x;exact f0 K6 6 u9 v3 hg ie lm o u7 x;exact j0 K2 12 ζ y u3 h.bi u5 un ay lm o l n j s x;rcases splitGap53 v2 (by decide) 341 with x|x;exact f0 K6 7 m u9 v3 ya hg lm s x;rcases step53 r 684 with d|d;exact f0 K6 8 u9 ya hg ie lm s x d;rcases step53 k 852 with u4|u4;exact f0 K6 1 u9 v3 ie u0 n j x u4;rcases step53 p 6777 with u2|u2;rcases step53 b 0 with u1|u1;exact j0 K2 13 ζ y u5 un ie o u0 l n j v7 d u2 u1;rcases splitGap53 v2 (by decide) 342 with t|t;exact l0 K0 14 ζ y h.bi u5 un u0 l j v4 d u4 t;exact l0 K0 15 ζ y m h.bi u5 un u0 l n j u1 t;rcases step53 b 0 with u1|u1;rcases step53 k 853 with t|t;exact l0 Kr 0 ζ y u5 un u0 l n j v4 d u1 t;exact l0 Kr 1 ζ y u3 u5 un u0 l n j v4 u1 t;rcases splitGap53 v2 (by decide) 342 with t|t;exact l0 K0 14 ζ y h.bi u5 un u0 l j v4 d u4 t;exact l0 K0 15 ζ y m h.bi u5 un u0 l n j u1 t
    ·exact p0 K3 7 ζ m u3 h.b0 h.so un ut lm la o l j v0
    ·rcases step53 w 4096 with u8|u8;rcases splitGap53 v2 (by decide) 1023 with s|s;exact g0 K1e 2 m u9 v3 h.q.ha lm j s;rcases splitMultiple53 hb0 (by decide) 7 with x|x;exact p0 K3 8 ζ m u3 u9 h.b0 h.so un ut la o j v0 x;exact l0 Kr 2 ζ u3 h.bi h.so un ut l j v0 u8 s x;rcases step53 k 2048 with s|s;rcases splitGap53 (remAeps73 a) (by decide) 0 with x|x;exact r0 K1f 2 u9 v3 ay ie lm o j u8 x;rcases step53 i 0 with d|d;exact FQ.f5 K13 4 u9 h.b0 h.so u8 s d;rcases step53 w 4097 with u4|u4;exact j0 K2 14 ζ m h.bi h.so un ut ya o l j v0 x d u4;rcases step53 r 2049 with u2|u2;exact f0 K6 9 u9 v3 ie lm o j u4 u2;exact l0 Kr 3 ζ m u9 h.so un ut u0 j v0 s d u2;rcases step53 r 2050 with x|x;rcases splitGap53 v2 (by decide) 1024 with d|d;exact p0 K3 9 ζ m h.bi un ut lm o l j v0 u8 s d;exact l0 Kr 4 ζ u3 h.bi un ut u0 l j v0 s x d;rcases step53 w 4098 with d|d;exact l0 Kr 5 ζ m u3 h.bi un ut l j v0 s x d;exact l0 Kr 6 ζ m u3 h.bi h.so un ut u0 l j v0 d
    ·exact p0 K3 10 ζ m u3 h.b0 h.so un ut cm lm la o l v0
  ·rcases splitMultiple53 hb0 (by decide) 2 with n|n;exact p0 K3 11 ζ m u3 h.b0 h.so u5 un cm hg o l v6 n;rcases h.bucket hg with j|⟨j,v0⟩|⟨j,v0⟩|⟨j,v0⟩;exact p0 K3 12 ζ y m u3 h.bi u5 un o high.w2 l v6 n j;exact p0 K3 13 ζ m u3 h.bi h.so u5 un o high.w2 l v6 j v0;exact p0 K3 14 ζ m u3 h.bi h.so u5 un o high.w2 l v6 j v0;exact p0 K3 15 ζ m u3 h.bi h.so u5 un cm o high.w2 l v6 v0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x98

section ProofsLocalPay72PriceProofE6463x494tr1
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cn:List FQ.C:=[⟨[X5l,X2m,Xl6],[1,1,1]⟩,⟨[X3d,X2m,Xof],[1,2,1]⟩,⟨[Xhw,X3d,Xl6],[1,1,1]⟩]
private theorem K1h:FQ.allOk 2 Cn=true:=by decide +kernel
@[reducible] private noncomputable def Co:List FQ.C:=[⟨[X1,Xnj,X107,X115,X132,X11a],[2,2,-1,1,1,4]⟩,⟨[X6p,X11i,X2i2,X3a0,X3a1,X3a2],[2,4,1,2,2,4]⟩]
private theorem K1n:FQ.allOk 5 Co=true:=by decide +kernel
@[reducible] private noncomputable def Cp:List FQ.C:=[⟨[Xw,X7,X22,Xhp,Xrg,Xl9,Xz2],[5,3,3,4,1,3,6]⟩,⟨[Xw,X7,X22,X1f,Xs4,Xqu,X11b],[5,3,3,3,4,1,6]⟩,⟨[X6p,X3a3,X132,X11i,X151,X4ad],[1,1,1,2,2,1]⟩,⟨[Xw,X7,X1jt,X26k,X4ae,Xz2,X4af],[4,2,4,-2,2,4,1]⟩,⟨[Xw,X7,X22,X1f,Xgp,X3a4,X2i3],[5,3,3,3,1,-4,6]⟩,⟨[Xw,Xnj,X2hy,Xrw,Xo,X1g5,X4ag],[19,8,2,3,3,6,12]⟩,⟨[Xw,X15q,Xrw,Xo,Xvm,X4ah,X4ai],[19,2,5,5,8,8,10]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩]
private theorem Ks:FQ.allOk 6 Cp=true:=by decide +kernel
@[reducible] private noncomputable def Cq:List FQ.C:=[⟨[Xw,Xiz,Xkf,Xyu,X2h,X26v,Xvm,Xlj],[7,2,12,3,3,12,16,6]⟩,⟨[X1,X1y,X4aj,X4ak,X1mg,X4al,X4am,X4an],[4,6,2,2,8,2,10,5]⟩]
private theorem K1o:FQ.allOk 7 Cq=true:=by decide +kernel
@[reducible] private noncomputable def Cr:List FQ.C:=[⟨[X6p,Xsg,X1ne,X2h,X11i,X4ao,X26w,Xo,X3a5],[-6,12,8,8,36,27,54,44,6]⟩,⟨[X1,Xi3,Xqv,Xwz,Xx0,X26x,X1mh],[3,1,3,1,2,2,1]⟩]
private theorem K1i:FQ.allOk 8 Cr=true:=by decide +kernel
@[reducible] private noncomputable def Cs:List FQ.C:=[⟨[Xw,X7,X22,Xe6,Xj7,Xka,Xkt,Xu0,X4ap,X16o],[20,42,42,25,15,1,50,5,20,2]⟩,⟨[Xw,X7,X5,X1f,X2i4,X9g,Xmf,X2i5,X4aq,X2i6],[4,1,2,1,1,4,-2,2,1,1]⟩,⟨[Xw,X7,X22,X1f,X4f,X9g,Xmf,X3a6,X4ar,X2i6],[4,8,2,2,2,4,-2,2,2,1]⟩,⟨[Xw,X7,X5,X4as,X4at,X4au,X26v,X4av,X4aw,X2i6],[8,5,1,1,4,4,5,6,4,4]⟩,⟨[X1,Xi3,Xn6,X1eh,X4b,Xkt,X4ax,X4ay,X3a7,X4az],[8,6,6,4,4,12,3,6,6,12]⟩]
private theorem K14:FQ.allOk 9 Cs=true:=by decide +kernel
@[reducible] private noncomputable def Ct:List FQ.C:=[⟨[X13q,X3,X5,X6,Xe,X4,X6z,X20,Xl,Xm,Xi8,X2e,X2d,Xdn],[1,qN0,40979183389,18381346378,9190671989,qF9,2373681503,qN1,18381343578,11730733676,1300,9360570742,16394909390,11647543584]⟩,⟨[X13q,X3,X5,X6,Xe,X4,Xk,X1z,Xl,Xm,Xf,X2e,X52],[1,qN0,38605501886,18381346378,9190671989,qF9,25668769071,qN1,18381343578,11730731076,2600,9360570742,4747365806]⟩,⟨[X13q,X3,X9,X5,Xg,Xe,X4,X8,X2,X20,Xl,X2e,Xp7,Xjp],[2,qA4,50063912960,250864220404,69718886120,qB9,qD1,qB0,qB1,qB2,110288067468,-27536277284,qB2,115035438674]⟩,⟨[X13q,X3,X1,X6,X4,X8,X1e,Xk,X1z,Xm,X2e,Xeo,Xj9],[1,qN0,3000,27572018367,qF9,4747365806,10112078754,32712572307,qN1,19999998500,18551245331,27572018167,27572018567]⟩,⟨[X13q,X3,X5,X6,X4,X8,X2,X20,Xl,Xf,X2e,Xp7,Xj8,X1en],[2,qA4,10336240762,qB9,qD1,qB0,qB1,25031956880,30112074254,30112080254,-43073503352,25031956880,55144031934,20284591274]⟩,⟨[X13q,X3,X5,Xd,X6,Xe,X4,X8,X2,X20,X2e,Xp7,X2h,X9y],[6,qF3,62380029168,100793325056,115035438674,50396671528,qE6,qD9,qC0,qE4,32426606822,qE4,86551243838,94121219686]⟩,⟨[X13q,X3,X5,X6,X4,X8,X2,Xl,Xf,X2e,Xj8,Xgu,X32],[2,qA4,85432111402,qB9,qD1,qB0,qB1,55144031134,55144037134,-18041546472,5080118174,qB2,50063913760]⟩,⟨[X13q,X3,X5,X6,Xe,X4,X8,X2,X20,Xl,X2e,Xe8,Xmv,X8n],[2,qA4,100672481524,25031956480,30112080254,qD1,qB0,qB1,qB2,60224154508,86869538476,84626493674,44686929640,39939569234]⟩,⟨[X13q,X3,Xc,X6,X4,X8,X2,X20,Xl,Xf,X2e,Xe8,Xmv,Xn0],[6,qF3,20672481524,qN6,qE6,qD9,qC0,qE4,79999982000,80000000000,90272374666,73206999498,43724548158,71190014584]⟩,⟨[X13q,X3,X5,X6,X4,X8,X2,X20,Xl,Xf,X2e,Xe8,Xmv,Xn0],[2,qA4,10336240762,qB9,qD1,qB0,qB1,qB2,30112074254,30112080254,26645377968,24402333166,14574849386,20284591274]⟩,⟨[X13q,X3,X6,Xe,X8,X2,X20,Xl,Xf,X2e,Xe8,Xmv,Xwh,Xn0],[6,qF3,146997251155,18434859047,qD9,qC0,qE4,164799013016,730766398,248547203755,231218190472,1588670765,3028536822,155725407485]⟩,⟨[X13q,X3,X5,X6,Xe,X4,X8,X2,X20,Xl,X2e,Xe8,Xmv,Xvk],[402,2810146190016,12327134077992,6908583006478,4175368377056,246065657212,443668690719,1464772363293,954220486806,11705659363768,17181200249038,15651979874518,5507330334282,79879138468]⟩,⟨[X13q,X3,X5,Xd,X6,X8j,X17,X2,X20,X1cp,Xl,Xi8,X16,X2i7],[54,377482324032,2126058915316,2698715043961,1488888991818,38708462361,196909435074,129916150044,128178871362,5268400145,1587343709355,166887333723,1935719892204,503762729716]⟩,⟨[X13q,X3,Xc,X5,X6,Xe,X4,X8,X2,X1z,Xl,X2i,X2i8],[6,qF3,15600,161248614460,110288073068,55144037134,qE6,qD9,qC0,qE4,180672447924,70384391656,63273913254]⟩]
private theorem K4:FQ.allOk 13 Ct=true:=by decide +kernel
@[reducible] private noncomputable def Cu:List FQ.C:=[⟨[Xk2,X3,X5,X6,Xe,X4,X8,X1e,X2,X1w,X1z,Xe2,Xh,X1mi],[2,qA4,20576137976,40000003120,15144033614,qD1,7063275065,20224151788,2431456547,9711936292,qB2,400,39999997520,10979228524]⟩,⟨[Xk2,X3,X5,Xd,X6,X4,X8,X8j,X2,X6z,X1z,Xe2,Xh,X16,X2i9],[8,55923307264,124101348192,354837704916,220576146936,2995980018,16449404937,5080118174,21529521511,5080118174,18989462424,1600,84183501102,281537566624,56403565640]⟩,⟨[Xk2,X5,Xd,X6,Xe,X4,Xk,X1z,Xuj,Xe2,Xh,X9a,X1p,X52,Xt5],[5,146104577326,30736367284,44983799786,22491900393,5047561370,11036534595,11868414015,34952067040,105336459696,84631810158,35192195828,-35192195828,23736829030,qF4]⟩,⟨[Xk2,X3,X9,X1,X6,Xk,X20,Xh,X64,X1p,X6f,X52,Xem,Xg4,X80],[1,qN0,2778556863,7735078318,27572018367,4226331467,qN1,39999997000,22227673533,74104264772,2807698047,709316710,24700632098,70528627400,qF9]⟩,⟨[Xk2,X5,Xd,X6,X4,Xk,X1z,X20,Xh,X64,X9a,X1p,X52,X1f1,Xke],[6,qI0,37999090774,111307470786,qE6,13243841514,8331114225,5910982593,121522020035,qF4,qI1,qI2,28484194836,-13980829616,-41942480448]⟩,⟨[Xk2,X5,Xd,X6,X4,Xk,X1z,X20,Xh,X64,X9a,X1p,X52,Xoz,Xfk],[6,qI0,37999090774,111307470786,qE6,13243841514,8331114225,5910982593,121522020035,qF4,qI1,qI2,28484194836,-2800,qA4]⟩,⟨[Xk2,X5,Xd,X6,Xe,X4,Xk,X1z,Xuj,Xh,X64,X9a,X1p,X52,Xfm],[6,qI0,43910073367,117218453379,5910982593,qE6,13243841514,qE4,27961650832,qN7,qF4,21151337115,qI2,28484194836,13980829616]⟩,⟨[Xk2,X3,X5,Xd,Xe,X4,X20,Xe2,Xh,X1p,X2d,X41,Xli,X80,Xt5],[50,349520670400,4347381615364,138141659629,1378600918350,10387615893,118684140150,703843926560,694836132335,-351921958280,77016299072,36508743420,671046087465,40087997807,351321631310]⟩,⟨[Xk2,X3,X9,X6,Xr,X20,Xh,X64,X1p,X6f,X2d,X41,X80,Xg4,Xem],[1,qN0,10513635181,27572018367,7735078318,qN1,32264918682,22227673533,74104264772,2807698047,709316710,10542776365,qF9,70528627400,24700632098]⟩,⟨[Xk2,X5,X6,Xe,X4,X20,Xh,X64,X1p,X2d,X41,Xli,X80,X1f1,Xke],[78,5045436854037,497579066782,1653038365844,13680546890,185147258634,1553283156661,456718120703,1095186979614,110048890940,82194978766,785421693539,qI3,-181750785008,-545252245824]⟩,⟨[Xk2,X5,X6,Xe,X4,X20,Xh,X64,X1p,X2d,X41,Xli,X80,Xoz,Xfk],[78,5045436854037,497579066782,1653038365844,13680546890,185147258634,1553283156661,456718120703,1095186979614,110048890940,82194978766,785421693539,qI3,-36400,181750748608]⟩,⟨[Xk2,X5,X6,Xe,X4,X20,Xuj,Xh,X64,X1p,X2d,X41,Xli,X80,Xfm],[78,5045436854037,497579066782,1653038365844,13680546890,185147258634,363501460816,1553283156661,456718120703,1095186979614,110048890940,82194978766,785421693539,qI3,181750785008]⟩,⟨[Xk2,X3,X5,Xd,X6,Xe,X4,X8,X2,X1z,Xe2,Xh,X9a,X1p,Xt5],[10,69904134080,292209154652,61472734568,89967599572,44983800786,10095122740,11036534595,36437123465,23736828030,140768785312,169263620316,70384391656,-70384391656,70264326262]⟩,⟨[Xk2,X3,Xc,X6,X8,X2,X1z,X1p,Xkc,Xll,Xg4,Xi,X6q,Xem,X4b0],[2,qA4,7796163835,qB9,qB0,qB1,qB2,27572018567,27572015567,3000,qB9,79999991000,32652136741,9020773236,qD1]⟩,⟨[Xk2,X3,Xd,X0,X6,X8,X8j,X2,X1z,Xh,X1p,Xg4,Xi,X26y,Xt5],[4,27961653632,81589769416,1042069078,110288073468,4414613838,4038049096,14574849386,9494731212,43589740560,2995980018,5991959236,34820478024,qN8,43680598845]⟩,⟨[Xk2,X3,X1,X5,X6,X8,X2,X20,Xh,X1p,Xp8,Xg4,X9k,X1en,Xem],[2,qA4,133125019626,95524535134,qB9,qB0,qB1,85429405354,175524529134,95524528094,qF9,191049055788,qN8,80682039748,29211018716]⟩]
private theorem Kc:FQ.allOk 14 Cu=true:=by decide +kernel
@[reducible] private noncomputable def Cv:List FQ.C:=[⟨[Xk2,X3,Xd,X6,X8,X8j,X2,Xeh,Xh,X1p,Xg4,Xi,X26y,Xgu,Xt5],[4,27961653632,81589769416,110288073468,4414613838,4038049096,14574849386,1042069078,43589740560,2995980018,5991959236,34820478024,qN8,10536800290,43680598845]⟩,⟨[Xk2,X3,Xd,X6,X8,X2,X20,Xh,X1p,Xkc,Xp8,Xg4,Xi,X9k,Xem],[2,qA4,28239059870,qB9,qB0,qB1,qB2,14160449638,55183508220,40341019874,qF9,110367016040,37600484492,34725623780,29211018716]⟩,⟨[Xk2,X3,Xd,X6,Xe,X4,X8,X1z,Xe2,Xh,X1p,X1j,Xr4,Xo,Xt5],[5,34952067040,65928563112,80175995614,57684096221,5047561370,23736829030,11868414015,70384392656,49439614330,-35192195828,-146104577326,-35192195828,36437123465,qF4]⟩,⟨[Xk2,X3,Xd,X6,X8,X1z,Xh,X1p,Xu,Xp8,Xg4,X1j,Xr4,Xo,Xem],[3,20971240224,111809837365,82716055101,14242097418,7121048409,29663768598,65412450440,77874341701,1514268411,130824900280,-332970981767,50269766330,qC0,43816528074]⟩,⟨[Xk2,Xd,X0,X6,X4,X8,X2,X1z,Xh,X9a,X1p,Xu,Xkc,X1f1,Xke],[30,189995453870,68479820938,556537353930,30285368220,33109603785,109311370395,71210484090,158253734962,135311598540,69904130080,77626081752,273695549558,-69904148080,-209712402240]⟩,⟨[Xk2,X0,X6,Xe,X4,X8,X2,X1z,Xh,X1p,Xu,Xkc,Xoz,Xfk,X177],[60,82275786546,1383697904940,270623197080,60570736440,66219207570,218622740790,142420968180,696498377664,302461786365,155252163504,384737572911,325307024410,139808268160,487960578615]⟩,⟨[Xk2,X5,X6,X4,X8,X2,X1z,Xuj,Xh,X9a,X1p,Xu,Xkc,Xll,Xfm],[6,182477093260,111307470786,qE6,qD9,qC0,qE4,27961650832,159343983502,qI1,13980826016,29221180538,3044054950,37999090774,13980829616]⟩,⟨[Xk2,Xc,X1,X0,X8,X2,X1z,Xuj,Xe2,X1p,X10w,Xi,X2m,Xw1,Xem],[2,20604645228,53125018186,90509523528,qB0,qB1,qB2,qA4,215190119752,-100604646268,qF9,100190239480,qB9,216319419842,29211018716]⟩,⟨[Xk2,X3,Xc,X5,X7,Xe,X8,X8j,X2,X20,Xe2,X1p,X34,X15i,Xt5],[2,qA4,306715304287,150476002213,38535505402,93679542136,qB0,qD1,qB1,qB2,194899904944,-97449952272,40025829905,104216342426,76582670708]⟩,⟨[Xk2,X3,Xc,X8,X2,X20,X1p,X34,Xi,X2m,Xg4,Xry,Xll,Xvl,Xem],[6,qF3,39070773689,qD9,qC0,qE4,130824900880,136631892563,220883191161,qN6,261649800560,69451247560,qN8,3028536822,87633056148]⟩,⟨[Xk2,X3,X1,X8,X2,X20,X1p,X34,Xi,X2m,Xg4,Xax,X9k,Xlu,Xem],[6,qF3,550804603786,qD9,qC0,377429688942,347144320722,195714774614,496285493054,qN6,694288640244,3028536822,648958259526,363187592124,87633056148]⟩,⟨[Xk2,X3,X8,X2,X20,X1p,X6f,X34,Xi,X2m,Xg4,Xax,Xem,X25,X3a8],[54,377482324032,59597286813,196760466711,152075902848,-120492411132,648958259526,247197032632,2952333498592,1488888991818,2354848205040,27256831398,788697505332,1316021741344,23897031486]⟩,⟨[Xk2,X3,X8,X2,Xeh,X1p,X6f,Xi,X2m,Xg4,Xax,Xem,X25,X3a9,X2ia],[14,97865787712,15451148433,51011972851,97904598872,-168570458052,195714774614,701331676360,386008257138,445718179552,7066585918,204477131012,606698745768,247197032632,131136158114]⟩,⟨[Xk2,X3,X8,X2,X1p,X6f,X34,Xi,X2m,Xg4,Xax,Xem,X25,X4b1,X4b2],[30,209712402240,33109603785,109311370395,-151426841100,377429688942,148596566488,1651450158688,827160551010,1206865067568,15142684110,438165280740,793080038944,152075902848,71210484090]⟩,⟨[Xk2,X3,Xc,X8,X2,X20,Xe2,X1p,Xi,X2m,Xax,Xem,X11h,X3aa,X2ib],[2,qA4,1083105008948,qB0,qB1,qB2,541945696528,-270972848064,631440421340,qB9,27572021367,114395119614,892132161924,1088306005294,53125018186]⟩,⟨[Xk2,X3,Xc,X8,X2,X20,X1p,X6f,X34,Xi,X2m,Xg4,Xax,X11h,X2ic],[6,qF3,5122819640,qD9,qC0,qE4,6085966796,33158448326,3208593536,303779311976,qN6,144805725696,3028536822,175266112296,22129238198]⟩]
private theorem K7:FQ.allOk 14 Cv=true:=by decide +kernel
@[reducible] private noncomputable def Cw:List FQ.C:=[⟨[Xk2,X3,X1,X8,X2,X20,Xe2,X1p,Xi,X2m,X1h3,X11h,X3aa,X2id,X2ie],[2,qA4,55144042734,qB0,qB1,qB2,123916909536,-61958454568,qF1,qB9,19775845732,18041546472,99060945230,qD1,66705820174]⟩,⟨[Xk2,X3,X8,X8j,X2,X20,X1p,X6f,X34,Xi,X2m,Xg4,Xem,X1um,X25],[30,209712402240,33109603785,30285368220,109311370395,71210484090,101495852310,217817824668,379476177518,1579476087518,827160551010,1074262997292,256453071420,375869829018,441822542114]⟩,⟨[Xk2,X1,Xe,X4,X8,X2,X1z,X64,X9a,X1p,X34,Xi,X2m,X1f1,Xke],[18,104314102594,17732947779,18171220932,19865762271,65586822237,42726290454,105396489393,63454011345,252735456834,qN7,510863146946,351655360137,-41942488848,-125827441344]⟩,⟨[Xk2,X1,Xe,X4,X8,X2,X1z,X64,X9a,X1p,X34,Xi,X2m,Xoz,Xfk],[18,104314102594,17732947779,18171220932,19865762271,65586822237,42726290454,105396489393,63454011345,252735456834,qN7,510863146946,351655360137,-8400,qF3]⟩,⟨[Xk2,X1,Xe,X4,X8,X2,X1z,Xuj,X64,X9a,X1p,X34,Xi,X2m,Xfm],[18,104314102594,17732947779,18171220932,19865762271,65586822237,42726290454,83884952496,105396489393,63454011345,252735456834,qN7,510863146946,351655360137,41942488848]⟩,⟨[Xk2,X5,Xd,X7,Xe,X8,X2,X20,Xuj,Xe2,Xh,X1p,X13x,Xqp,Xt5],[2,958741085134,192758500176,95068192746,150212229480,qB0,qB1,qB2,qA4,273489517296,245133661038,-129754345040,144596833386,qD1,100810965284]⟩,⟨[Xk2,X3,X5,Xd,X6,X8,X2,X20,Xh,X64,X1p,X6f,Xqp,Xem,Xg4],[2,qA4,123842537176,47619564270,qB9,qB0,qB1,qB2,156222966906,44455347066,148208529544,5615396094,qD1,49401264196,141057254800]⟩,⟨[Xk2,X5,Xd,X6,Xe,X4,X8,X2,Xeh,Xh,X64,X1p,Xgu,X1f1,Xke],[6,qI0,qI3,138369790494,qI1,qE6,qD9,qC0,21151337115,94459700327,qF4,qI2,35393433933,-13980829616,-41942480448]⟩,⟨[Xk2,X5,Xd,X6,Xe,X4,X8,X2,Xeh,Xh,X64,X1p,Xgu,Xoz,Xfk],[6,qI0,qI3,138369790494,qI1,qE6,qD9,qC0,21151337115,94459700327,qF4,qI2,35393433933,-2800,qA4]⟩,⟨[Xk2,X5,Xd,X6,Xe,X4,X8,X2,Xeh,Xuj,Xh,X64,X1p,Xgu,Xfm],[6,qI0,qI3,138369790494,qI1,qE6,qD9,qC0,21151337115,27961650832,94459700327,qF4,qI2,35393433933,13980829616]⟩,⟨[Xk2,Xc,X5,X7,Xe,X8,X2,X20,Xuj,Xe2,Xh,X1p,X13x,Xqp,Xt5],[2,192758500176,958741085134,95068192746,150212229480,qB0,qB1,qB2,qA4,273489517296,437892161214,-129754345040,144596833386,qD1,100810965284]⟩]
private theorem Kk:FQ.allOk 14 Cw=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE6463x494tr1:EvenRules53 256 ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.pay.pos
  have x:=h.pay.pole.1
  have y:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with l|l|l;rcases h.zeros60 with ⟨o,m⟩|⟨o,m⟩|⟨o,m,t,u0⟩|⟨o,m,t,u0⟩|⟨o,m,t,u0⟩|⟨o,m,t,u0⟩|⟨o,m,t,u0⟩;rcases splitGap53 h.modT (by decide) 0 with j|j;exact j0 K4 0 ζ n y h.bi h.so s av ay ez ezr az l o j;exact j0 K4 1 ζ n y h.bi h.so s un yn ez ezr erz l j;rcases step53 r 0 with j|j;rcases step53 k (-1) with d|d;exact j0 K4 2 ζ n h.q.he.1 y h.q.hr h.so s x ut ay ez l m d;exact j0 K4 3 ζ n h.q.hi h.bi s x re un yn ezr l j d;rcases splitGap53 (remAeps73 a) (by decide) 0 with d|d;exact j0 K4 4 ζ n y h.bi s x ut ay ez erz l m j d;rcases step53 e 0 with u1|u1;rcases splitGap53 h.q.hp (by decide) 0 with u2|u2;exact FQ.f2 K1h 0 j u1 u2;exact j0 K4 5 ζ n y h.q.hv.2 h.bi h.so s x ut ay l m u1 u2;exact j0 K4 6 ζ n y h.bi s x ut ez erz l j d u1;rcases step53 k 0 with j|j;exact j0 K4 7 ζ n y h.bi h.so s x ut ay ez l m t j;exact j0 K4 8 ζ n h.q.he.2 h.bi s x ut ay ez erz l m t j;rcases step53 k 0 with j|j;exact j0 K4 7 ζ n y h.bi h.so s x ut ay ez l m t j;exact j0 K4 9 ζ n y h.bi s x ut ay ez erz l m t j;rcases step53 k 0 with j|j;exact j0 K4 7 ζ n y h.bi h.so s x ut ay ez l m t j;exact j0 K4 8 ζ n h.q.he.2 h.bi s x ut ay ez erz l m t j;rcases step53 k 0 with j|j;exact j0 K4 7 ζ n y h.bi h.so s x ut ay ez l m t j;exact j0 K4 10 ζ n h.bi h.so x ut ay ez erz l m t u0 j;exact j0 K4 11 ζ n y h.bi h.so s x ut ay ez l m t u0;exact j0 K4 12 ζ n y h.q.hv.2 h.bi h.pay.floor um ut ay rb ez az hz.hw l;exact j0 K4 13 ζ n h.q.he.2 y h.bi h.so s x ut yn ez kwz l
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) 0 with j|j;exact LB fun ζ=>q0 Kc 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 re ut uk yn hg ie j;exact LB fun ζ=>q0 Kc 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.pos h.pay.pole.1 h.pay.floor ut av yn hg ie hw j
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have x:=h.pay.pole.1
  have y:=h.q.hv.1
  have o:=h.q.hv.2
  have d:=h.q.hc
  have u0:=h.q.he.2
  have u1:=h.pay.pos
  have v5:=h.q.hi
  have v6:=high.w5
  have y3:=h.q.ha
  have y4:=h.q.hp
  have y6:=h.pay.floor
  have y7:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases h.mains60 high.toHigh53 with ⟨u7,t⟩|⟨u7,t,v1,u9⟩|⟨u7,t,v1,u9⟩|⟨u7,t,v1,u9,w6⟩|⟨u7,t,v1,u9,w6⟩
  ·rcases h.uCases with m|⟨m,w1,y2,w7,w8⟩;rcases splitGap53 h.modT (by decide) 0 with l|l;exact FQ.f2 K1h 1 u7 m l;rcases splitMultiple53 hb0 (by decide) 2 with s|s;exact q0 Kc 2 ζ y o h.bi h.so u1 un yn cm hg ie la j l s;rcases h.bucket hg with n|⟨n,u3⟩|⟨n,u3⟩|⟨n,u3⟩;rcases h.cash67 with u2|⟨u2,v8⟩;exact FQ.f1 Y8 0 u7 u2;exact q0 Kc 3 ζ d h.q.he.1 v5 h.bi un ay ie lm j v6 l s n v8;exact q0 Kc 4 ζ y o h.bi u1 un yn ay ie lm la j l n u3;exact q0 Kc 5 ζ y o h.bi u1 un yn ay ie lm la j l n u3;exact q0 Kc 6 ζ y o h.bi h.so u1 un yn cm ie lm la j l u3;rcases h.cash67 with l|⟨l,v2⟩;exact FQ.f1 Y8 0 u7 l;rcases splitGap53 y4 (by decide) 85 with s|s;exact g0 Ks 0 u0 y o hg lm y2 s;rcases h.bucket hg with n|⟨n,u3⟩|⟨n,u3⟩|⟨n,u3⟩;rcases splitMultiple53 hb0 (by decide) 2 with u2|u2;exact q0 Kc 7 ζ d y o h.so u1 ay hg ie j u7 m y2 v2 u2;exact q0 Kc 8 ζ d h.q.he.1 h.bi uv ay ie lm j v6 u7 m v2 n u2;exact q0 Kc 9 ζ y h.bi h.so u1 ay ie lm j u7 m y2 v2 n u3;exact q0 Kc 10 ζ y h.bi h.so u1 ay ie lm j u7 m y2 v2 n u3;exact q0 Kc 11 ζ y h.bi h.so u1 ay cm ie lm j u7 m y2 v2 u3
  ·rcases splitGap53 y4 (by decide) 84 with m|m;exact g0 Ks 1 u0 y o y3 hg lm m;rcases h.bucket hg with l|⟨l,v2⟩|⟨l,v2⟩|⟨l,v2⟩;rcases h.vCases with s|⟨s,u5,w9,k0,k1,w3⟩;rcases step53 k 170 with n|n;rcases splitMultiple53 hb0 (by decide) 2 with u2|u2;exact q0 Kc 12 ζ d y o h.bi h.so u1 x ut yn hg ie la j u2;exact g0 Ks 2 j t m l n u2;rcases step53 r 170 with u2|u2;exact FQ.f5 K1n 0 y3 hg j t m u2;rcases splitGap53 y4 (by decide) 85 with v0|v0;rcases splitMultiple53 hb0 (by decide) 2 with u8|u8;exact g0 Ks 3 u0 y3 hg j n v0 u8;rcases step53 p 798 with u4|u4;exact t0 K14 0 u0 y o j t u9 l v0 u8 u4;exact q0 Kc 13 ζ d u0 h.bi x ut yn j t v1 l s u2 u8 u4;rcases splitGap53 (remAeps73 a) (by decide) 0 with u8|u8;rcases splitMultiple53 hb0 (by decide) 2 with u4|u4;exact q0 Kc 14 ζ d o y3 h.bi x y6 ut yn ie j l s n u4;exact q0 Kc 15 ζ d v5 y h.bi x ut ay ie j u9 l v0 u8 u4;rcases splitMultiple53 hb0 (by decide) 2 with u4|u4;exact q0 K7 0 ζ d o h.bi x y6 ut ya ie j l s n u8 u4;exact q0 K7 1 ζ d o h.bi x ut ay ie j t u9 l s v0 u4;rcases splitMultiple53 hb0 (by decide) 2 with n|n;exact q0 K7 2 ζ d o h.bi h.so u1 x yn hg ie j s u5 w3 n;exact q0 K7 3 ζ d o h.bi x yn ie j y7 u9 l s u5 w3 n;exact q0 K7 4 ζ o y3 h.bi u1 x ut yn ie la j y7 t l v2;rcases splitGap53 y4 (by decide) 255 with s|s;exact g0 Ks 4 u0 y o y3 lm l s;exact q0 K7 5 ζ y3 h.bi h.so u1 x ut yn ie j y7 t l v2 s;exact q0 K7 6 ζ y h.bi u1 x ut yn cm ie la j y7 t v1 v2
  ·rcases h.vCases with m|⟨m,w1,y2,w7,w8,k2⟩;rcases step53 b 0 with l|l;rcases step53 w 341 with s|s;rcases splitMultiple53 hb0 (by decide) 2 with n|n;exact t0 K14 1 u0 v5 y h.b0 h.so hg j v1 s n;exact q0 K7 7 ζ u0 v5 y3 x ut yn cm hg j u9 m l s n;rcases h.bucket hg with n|⟨n,u3⟩|⟨n,u3⟩|⟨n,u3⟩;rcases h.highCash64 high.toHigh53 with ⟨u2,v8⟩|u2|⟨u2,v8,w4,v7⟩|⟨u2,v8,w4,v7⟩;exact FQ.f1 Y8 1 u7 u2;exact f0 K1o 0 u0 lm j t m s n u2;rcases splitMultiple53 hb0 (by decide) 2 with v0|v0;exact q0 K7 8 ζ d u0 y h.b0 h.so x y6 ut ay hg j t v1 v0;exact q0 K7 9 ζ d u0 x ut ay j t m l n v8 w4 v7 v0;rcases splitGap53 (remAeps73 a) (by decide) 0 with v0|v0;exact FQ.f2 K1h 2 ay v8 v0;rcases splitGap53 y4 (by decide) 85 with u8|u8;exact g0 Ks 5 u0 hg lm t m v8 u8;rcases step53 k 171 with u4|u4;rcases splitMultiple53 hb0 (by decide) 2 with v9|v9;exact t0 K14 2 u0 y o h.b0 h.so hg j v1 u4 v9;exact f0 K1o 1 y o v6 t n u8 u4 v9;rcases splitGap53 (remAeps73 a) (by decide) 1 with v9|v9;rcases splitMultiple53 hb0 (by decide) 2 with u6|u6;exact t0 K14 3 u0 v5 h.b0 h.so ay v1 s u4 v9 u6;exact q0 K7 10 ζ d v5 x ut ay j t m l n v7 u8 v9 u6;rcases splitMultiple53 hb0 (by decide) 2 with u6|u6;exact q0 K7 8 ζ d u0 y h.b0 h.so x y6 ut ay hg j t v1 u6;rcases splitGap53 y4 (by decide) 104 with y5|y5;rcases step53 k 220 with v3|v3;rcases step53 i 0 with v4|v4;rcases step53 a 61 with y0|y0;rcases step53 r 204 with y1|y1;rcases splitGap53 (remAeps73 a) (by decide) 29 with y8|y8;rcases splitGap53 y4 (by decide) 101 with y9|y9;rcases splitGap53 (remAeps73 a) (by decide) 28 with w0|w0;exact q0 K7 11 ζ d x ut ay j v6 t m l n v7 u6 v4 w0;exact q0 K7 12 ζ d x ut ya j v6 m l n v7 u6 v4 y9 w0;exact t0 K14 4 v5 ay j t m n u6 v3 y8 y9;exact q0 K7 13 ζ d x ut j v6 t m l n v7 u6 v4 y1 y8;exact FQ.f5 K1n 1 j n u6 v3 y0 y1;exact r0 K1i 0 j v6 t m n u6 v3 v4 y0;exact FQ.f3 Yt 0 u0 t m v4;rcases step53 w 372 with v4|v4;rcases step53 p 324 with y0|y0;exact q0 K7 14 ζ d u0 x ut ay hg j m l v7 u6 v3 v4 y0;rcases step53 a 68 with y1|y1;exact q0 K7 15 ζ d u0 x ut ay j v6 t m l n v7 v3 y1;exact q0 Kk 0 ζ d v5 x ut ay hg j m l y5 v3 v4 y0 y1;exact g0 Ks 6 u0 v6 t m n y5 v4;rcases step53 i 0 with v3|v3;exact q0 Kk 1 ζ d x y6 ut ay j v6 t m l n u6 y5 v3;exact FQ.f3 Yt 0 u0 t m v3;exact q0 Kk 2 ζ v5 h.so u1 x ut yn lm la j t m l n u3;exact q0 Kk 3 ζ v5 h.so u1 x ut yn lm la j t m l n u3;exact q0 Kk 4 ζ v5 h.so u1 x ut yn cm lm la j t m l u3;exact FQ.f4 Y1i 0 u0 h.bi t m l;exact g0 Ks 7 u0 v5 y7 v1 m w1
  ·rcases splitGap53 (remAeps73 a) (by decide) 0 with m|m;exact r0 K1i 1 y ay ie lm j t m;rcases splitMultiple53 hb0 (by decide) 2 with l|l;exact q0 Kk 5 ζ y o h.b0 h.so x ut ay cm hg ie j t u9 l;rcases h.bucket hg with s|⟨s,u5⟩|⟨s,u5⟩|⟨s,u5⟩;exact q0 Kk 6 ζ d y o h.bi x ut ay ie lm j v6 u9 l s;exact q0 Kk 7 ζ y o h.bi h.so u1 x ut ya ie lm j m s u5;exact q0 Kk 8 ζ y o h.bi h.so u1 x ut ya ie lm j m s u5;exact q0 Kk 9 ζ y o h.bi h.so u1 x ut ya cm ie lm j m u5
  ·rcases splitGap53 (remAeps73 a) (by decide) 0 with m|m;exact r0 K1i 1 y ay ie lm j t m;rcases splitMultiple53 hb0 (by decide) 2 with l|l;exact q0 Kk 10 ζ u0 y h.b0 h.so x ut ay cm hg ie j t u9 l;rcases h.bucket hg with s|⟨s,u5⟩|⟨s,u5⟩|⟨s,u5⟩;exact q0 Kk 6 ζ d y o h.bi x ut ay ie lm j v6 u9 l s;exact q0 Kk 7 ζ y o h.bi h.so u1 x ut ya ie lm j m s u5;exact q0 Kk 8 ζ y o h.bi h.so u1 x ut ya ie lm j m s u5;exact q0 Kk 9 ζ y o h.bi h.so u1 x ut ya cm ie lm j m u5
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE6463x494tr1

section ProofsLocalPay71PriceProofE6463x253p0r0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cx:List FQ.C:=[⟨[X3d,X25],[1,1]⟩,⟨[X25,X3d],[1,1]⟩,⟨[X202,X187],[1,1]⟩,⟨[X3d,X187],[1,1]⟩]
private theorem Ky:FQ.allOk 1 Cx=true:=by decide +kernel
@[reducible] private noncomputable def Cy:List FQ.C:=[⟨[X1jo,Xss,X4b3,X1tm,X3ab,X26z],[2,-1,1,1,2,4]⟩]
private theorem K1u:FQ.allOk 5 Cy=true:=by decide +kernel
@[reducible] private noncomputable def Cz:List FQ.C:=[⟨[Xw,X7,X1sf,X26k,Xwb,X3ac,X4b4],[4,2,4,-2,4,2,1]⟩,⟨[Xw,X7,X22,X1f,Xgp,Xwb,X1xw],[5,3,3,3,1,6,-4]⟩,⟨[Xw,X7,X22,X1f,Xgp,Xwb,X1nd],[5,3,3,3,1,6,-4]⟩,⟨[Xw,X7,X22,X1f,Xgp,Xwb,X1xx],[5,3,3,3,1,6,4]⟩,⟨[X6p,X3a3,X1tm,Xup,X4b5,X4b6],[1,1,1,2,2,1]⟩,⟨[Xw,X14q,Xbq,X1g5,X270,X1m4,X3ad],[4,4,-2,2,2,4,1]⟩,⟨[Xw,X14q,Xbq,X270,X1m4,Xyh,X3ad],[4,4,-2,2,4,2,1]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩,⟨[X1jo,Xss,X4b7,X3ac,X4b8,X4b9],[2,-1,1,2,1,1]⟩]
private theorem Kn:FQ.allOk 6 Cz=true:=by decide +kernel
@[reducible] private noncomputable def C10:List FQ.C:=[⟨[Xw,X7,X22,X1f,X4f,Xwc,X2if,X2hr],[2,7,3,1,1,2,3,1]⟩,⟨[X1,X1y,X5,Xne,Xwm,Xwn,Xwo,X1eu],[3,3,5,6,1,-1,1,9]⟩,⟨[Xw,Xqn,Xne,Xvg,Xvh,Xwc,X1j,X60],[3,1,2,-1,1,3,-5,-1]⟩,⟨[X6p,Xsg,X1ne,X2h,Xup,Xo,X2lo,X2lp],[12,3,2,2,36,11,12,27]⟩,⟨[X1,Xi3,Xne,Xuh,X4ba,X4bb,Xw0,X4bc],[4,2,4,-2,4,6,2,3]⟩,⟨[X1,X1y,X4bd,X183,Xy5,X4be,X4bf,X2ig],[3,2,3,4,1,1,3,6]⟩]
private theorem Kt:FQ.allOk 7 C10=true:=by decide +kernel
@[reducible] private noncomputable def C11:List FQ.C:=[⟨[X1,X1y,X5,Xrx,X15g,X4bg,X1mj,X4bh,X4bi],[8,5,3,3,1,1,5,10,5]⟩,⟨[X1,X1y,X5,X4bj,X4bk,X4bl,X4bm,X4bn,X4bo],[20,20,6,2,4,8,20,30,15]⟩,⟨[X6p,Xsg,X1ne,X2h,X4bp,Xup,Xo,X38v,X4bq],[-6,12,8,8,27,36,44,6,54]⟩,⟨[X1,Xi3,Xqv,Xwz,Xx0,X26x,X1mh],[3,1,3,1,2,2,1]⟩]
private theorem K15:FQ.allOk 8 C11=true:=by decide +kernel
@[reducible] private noncomputable def C12:List FQ.C:=[⟨[Xw,X7,X22,X1f,Xg,Xd6,X182,Xhl,X1sj,X1ng],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[Xnf,Xod,Xpr,X1fb,X82,X1sk,Xzm,Xi,X1sl,X1y0],[27,24,60,49,49,108,288,1039,3,27]⟩,⟨[X1,X1y,X5,Xnk,X13z,X1mk,Xtu,X1wo,X3ae,X1xz],[14,4,2,2,4,2,-2,2,2,1]⟩]
private theorem K16:FQ.allOk 9 C12=true:=by decide +kernel
@[reducible] private noncomputable def C13:List FQ.C:=[⟨[X1,X1y,X5,Xnk,X1rr,X3af,X4br,X4bs,X1rs,X3ae,X4bt],[43,20,5,5,3,3,1,1,3,20,5]⟩]
private theorem K1p:FQ.allOk 10 C13=true:=by decide +kernel
@[reducible] private noncomputable def C14:List FQ.C:=[⟨[X2ih,X3,X9,X1,Xg,X6k,X4,X8,X2,X1z,Xm,X2e],[6,qI4,179999991000,16800,6206906954,200,qL1,70250932611,3051036477,qL2,59999991000,53793103046]⟩,⟨[X2ih,X3,X9,X5,Xd,X8j,X17,X2,X20,X1cp,Xi8,X16,X1sn],[54,372413793096,1178137559463,6503387163824,7583387001824,98137559463,754126426662,284260371528,269528207400,15644056261,367665766863,1380962566290,463362402965]⟩,⟨[X2ih,X3,X9,Xd,X4,X8,X2,Xr,X1z,X4i,X2i,X1sm],[1,6896551724,20000000000,11034480159,qE0,6191248489,6025746359,8965516441,4991263100,200,11034482959,10000000100]⟩]
private theorem K1j:FQ.allOk 13 C14=true:=by decide +kernel
@[reducible] private noncomputable def C15:List FQ.C:=[⟨[Xih,X3,X9,X1,Xg,X6k,X4,X8,X2,X1z,Xkk,Xh,X29b],[6,qI4,120000018720,119999998800,66206897954,200,qL1,10250941611,63051027477,qL2,1200,119999982000,26896551523]⟩,⟨[Xih,X3,Xc,X5,X8,X8j,X2,X6z,X1z,X1cp,Xkk,Xh,X16,X2ls],[96,662068965504,7043239497062,9475580348834,530955850185,256170276126,628023951399,256170276126,479161257600,577154326,19200,11139409784708,3108672592272,605879373056]⟩,⟨[Xih,X1,X0,Xk,X6z,X1z,X17o,Xkk,X1p,X52,X80,Xgh,X2ii,Xac],[2,257901745104,330716617458,137579848870,39999994000,qB5,qA6,701496797784,-343851846968,2942178104,qG0,106864764730,666229021248,qE5]⟩,⟨[Xih,X3,X5,Xk,X1z,Xh,X64,X1p,X52,X80,Xgh,X2ij,Xdk,Xac],[10,68965517240,396346374166,87899334350,49912631000,596346344166,628618356562,2020178892136,14710890520,26864764490,566595836046,408293020736,1525884356024,492467704595]⟩,⟨[Xih,X3,X9,X7,Xe,X4,Xk,X6z,X1z,Xeh,Xkk,Xh,X1p,X52,Xng],[10,68965517240,333793131046,qG2,qG2,26864764490,170721504292,45517232974,70602296180,20689665180,132413798308,66206870154,-66206898154,122169948480,66896551923]⟩,⟨[Xih,X3,X9,X1,Xk,X20,Xh,X64,X1p,X6f,X52,X80,Xdk,Xac],[6,qI4,497819706442,37115566542,52739600610,qL2,119999982000,227052330280,791698862910,35086531986,8826534312,qL1,815534531444,qG6]⟩,⟨[Xih,X9,X5,X4,Xk,X1z,Xh,X64,X1p,Xu,X52,X80,X1ml,Xke],[40,1629195515153,669655219087,qE5,154610255562,qN9,62758507287,47126432435,186206882510,351724147950,452817725756,qH4,-91954041680,-275862068960]⟩,⟨[Xih,X9,X5,X4,Xk,X1z,Xh,X64,X1p,Xu,X52,X80,X18x,Xfk],[120,4887586545459,2008965657261,qG6,463830766686,qO0,188275521861,141379297305,558620647530,1055172443850,1358453177268,qI5,-56080,qJ2]⟩,⟨[Xih,X9,X5,X4,Xk,X1z,X17o,Xh,X64,X1p,Xu,X52,X80,Xz0],[40,1629195515153,669655219087,qE5,154610255562,qN9,183908027280,62758507287,47126432435,186206882510,351724147950,452817725756,qH4,91954041680]⟩,⟨[Xih,X9,X7,Xe,X4,X17,Xr,X20,X17o,Xkk,Xh,X1p,X2d,Xli,Xng],[10,333793131046,qG2,qG2,26864764490,164652858616,45517232974,49912631000,68965517240,201379315548,66206870154,-66206898154,122169948480,116119529154,66896551923]⟩,⟨[Xih,X3,X9,Xr,X20,Xh,X64,X1p,X6f,X2d,X41,Xac,Xdk,X80],[6,qI4,534935272984,37115566542,qL2,82884415458,227052330280,791698862910,35086531986,8826534312,72202098528,qG6,815534531444,qL1]⟩,⟨[Xih,X9,X4,X17,Xr,X20,Xh,X64,X1p,X2d,Xsz,Xli,X1ml,Xke],[40,1198850697185,qE5,619990715180,131034480770,qN9,668965399230,qO1,qO2,327300487182,qH4,qO3,-91954041680,-275862068960]⟩,⟨[Xih,X9,X4,X17,Xr,X20,Xh,X64,X1p,X2d,Xsz,Xli,X18x,Xfk],[120,3596552091555,qG6,1859972145540,393103442310,qO0,2006896197690,qJ3,qI6,981901461546,qI5,1126537793925,-56080,qJ2]⟩,⟨[Xih,X9,X4,X17,Xr,X20,X17o,Xh,X64,X1p,X2d,Xsz,Xli,Xz0],[40,1198850697185,qE5,619990715180,131034480770,qN9,183908027280,668965399230,qO1,qO2,327300487182,qH4,qO3,91954041680]⟩,⟨[Xih,X3,X5,Xd,X8,X2,X1z,X1p,Xkc,Xp8,Xgh,Xhm,Xdk,Xac],[2,qA6,qI7,qJ4,qA9,qA8,qB5,67161911425,40297146935,qE0,39702853305,48339437178,134323822450,qD5]⟩,⟨[Xih,X3,X5,X0,X7,Xe,X4,X8,X2,X1z,Xkk,Xh,X1p,Xng,X15y],[8,55172413792,197241405353,153103457837,51034486479,51034486479,21491811592,13667922148,84068036636,39930104800,306206917274,153103435437,-153103457837,86896554643,166896565523]⟩]
private theorem Kd:FQ.allOk 14 C15=true:=by decide +kernel
@[reducible] private noncomputable def C16:List FQ.C:=[⟨[Xih,X3,X9,X1,X4,X8,X2,X1z,Xh,X1p,Xdk,Xt4,Xng,Xt3],[2,qA6,62068972958,40000000000,qG0,qA9,qA8,qB5,39999994000,400,400,400,qH4,qG2]⟩,⟨[Xih,X3,X9,X5,X8,X2,X1z,Xh,X1p,Xp8,Xcu,Xdk,Xt4,Xac],[2,qA6,96696020060,qI7,qA9,qA8,qB5,qJ4,107459058360,qE0,129528024678,214918116320,80594293870,qD5]⟩,⟨[Xih,X3,X9,X1,X7,Xe,X4,X8,X2,Xkk,Xh,X1p,Xry,Xgu,Xng],[10,68965517240,288275898072,45517232974,qG2,qG2,26864764490,17084902685,105085045795,132413798308,111724103128,-66206898154,66206898154,49912631000,66896551923]⟩,⟨[Xih,X3,X9,X5,X8,X2,Xh,X1p,Xcu,Xdk,Xvl,Xgu,X1wp,Xac],[2,qA6,96696020060,qI7,qA9,qA8,qJ4,107459058360,129528024678,214918116320,qE0,qB5,80594293870,qD5]⟩,⟨[Xih,X3,X5,Xd,X8,X2,X20,X1p,Xdk,Xvl,Xxu,Xpu,Xlu,Xac],[2,qA6,qI7,qJ4,qA9,qA8,80594293870,107459058360,214918116320,qE0,80000000240,209528024918,70611767670,qD5]⟩,⟨[Xih,X3,X5,Xd,X8,X2,X1p,Xkc,Xdk,Xvl,Xxu,Xpu,Xgw,Xac],[2,qA6,qI7,qJ4,qA9,qA8,67161911425,40297146935,134323822450,qE0,39702853305,48339437178,qB5,qD5]⟩,⟨[Xih,X3,X5,X4,X8,X8j,X2,Xkk,Xh,X1p,Xry,Xgu,X1zv,Xng],[12,82758620688,256000038688,16237716140,20501883222,16000001248,126102054954,68413792916,496000002688,-34206895258,50206896506,59895157200,226206912634,102896553571]⟩,⟨[Xih,X3,X5,Xd,X8,X2,X20,Xh,X1p,Xkc,Xdk,Xvl,X105,Xac],[2,qA6,qI7,44527515280,qA9,qA8,qB5,68304489578,72153174525,35305883835,144306348650,qE0,23610373173,qD5]⟩,⟨[Xih,X3,Xc,X5,Xd,X7,Xe,X8,X8j,X2,X20,Xkk,X1p,X15i,Xng],[2,qA6,200595634150,479481926760,215681489916,qO4,qO4,qA9,qG0,qA8,qB5,255257629492,-127628814546,142984293644,99169886571]⟩,⟨[Xih,X3,Xc,Xd,X8,X2,X20,X1p,Xkc,Xcu,Xdk,Xax,Xi,Xac],[2,qA6,92884097362,5372946898,qA9,qA8,qB5,72153174525,89035412815,23610373173,144306348650,qE0,88356576082,qD5]⟩,⟨[Xih,X9,X4,X8,X2,X6z,X1z,Xh,X1p,Xu,Xkc,Xp8,X1ml,Xke],[80,1913563474156,179056047756,810472351159,166887236681,449195419786,399301048000,832643421198,183908035280,79540229754,453793114246,17931034082,-183908083360,-551724137920]⟩,⟨[Xih,X9,X4,X8,X2,X6z,X1z,Xh,X1p,Xu,Xkc,X18x,Xfk,X4bu],[12,435862104004,32237717388,96019129107,50584809069,50344830590,59895157200,37930997882,-44137931036,37931033882,6206899554,-143448278264,27586206896,53793102246]⟩,⟨[Xih,X9,X5,X4,X8,X2,X1z,X20,Xh,X1p,Xp8,X18x,Xfk,X2dh],[120,1150345176834,1249655197566,148584069234,qJ5,qI8,392055026310,206896545690,3649654837566,1075862068920,86896552323,1599999975920,qJ2,2400000048000]⟩,⟨[Xih,X9,X4,X8,X2,X6z,X1z,X17o,Xh,X1p,Xu,Xkc,Xp8,Xz0],[80,1913563474156,179056047756,810472351159,166887236681,449195419786,399301048000,367816054560,832643421198,183908035280,79540229754,453793114246,17931034082,183908083360]⟩,⟨[Xih,Xc,X5,X7,Xe,X8,X8j,X2,X20,X17o,Xkk,X1p,X34,X15i,Xng],[2,524117869024,155959691886,qO4,qO4,qA9,qG0,qA8,qB5,qA6,269050732940,-127628814546,107840744958,142984293644,99169886571]⟩,⟨[Xih,X3,Xc,X8,X2,X1z,X64,X1p,X34,X10w,Xi,Xac,Xdk,Xt4],[4,27586206896,410206336355,6833961074,42034018318,19965052400,96905537206,322377174680,150731252707,qG0,338190298667,89528023878,257132199736,85390092042]⟩]
private theorem Ke:FQ.allOk 14 C16=true:=by decide +kernel
@[reducible] private noncomputable def C17:List FQ.C:=[⟨[Xih,X3,Xc,X8,X2,X20,X1p,X34,Xi,Xac,Xdk,Xry,Xll,Xvl],[2,qA6,132424015273,qA9,qA8,qB5,64283050134,99592010655,96415996429,qD5,128566099868,15740248782,43176008226,qE0]⟩,⟨[Xih,X3,X8,X2,X20,X1p,X6f,X34,Xi,Xac,Xdk,Xax,X25,X15y],[6,qI4,10250941611,63051027477,qL2,-50646714870,106842495378,13958398016,295146966956,134292035817,326076550572,8059429347,522414521552,89432623548]⟩,⟨[Xih,X3,X1,X8,X2,X20,X1p,X34,Xi,Xac,Xdk,Xax,X3ag,Xt3],[2,qA6,170132089034,qA9,qA8,188053351830,161188587340,87752517966,181482040946,qD5,322377174280,qE0,178070825630,290716611618]⟩,⟨[Xih,X3,Xc,X8,X2,Xeh,Xkk,X1p,Xi,Xac,Xax,X25,X3ah,X1y5],[2,qA6,27459057720,qA9,qA8,102663259788,259056048956,-129528024278,93729522980,qD5,qE0,5372946898,112645785988,290716611618]⟩,⟨[Xih,X3,X8,X8j,X2,X20,X1p,X6f,Xi,Xdk,Xax,X25,X2hx,X4bv],[118,813793103432,201601851683,7936797252,1240003540381,588969045800,546823302776,726705831594,5450673883300,4000469908328,154533711865,4188636942512,5186911841778,1495254578374]⟩,⟨[Xih,X3,X8,X8j,X2,X20,X1p,X6f,X34,Xi,Xdk,X25,X2hx,X4bw],[18,124137931032,30752824833,48356576082,189153082431,89842735800,-42308617704,79422846474,309067423730,669067369730,233074146888,1278033189452,225473301918,180507929586]⟩,⟨[Xih,X1,X0,X4,X8,X2,X1z,X64,X1p,X34,X10w,Xi,X1ml,Xke],[120,868046359204,124137955080,268584071634,qJ5,qI8,qO0,qJ3,qI6,1464367829570,qI5,4402298492030,-275862125040,-827586206880]⟩,⟨[Xih,X1,X0,X4,X8,X2,X1z,X64,X1p,X34,X10w,Xi,X18x,Xfk],[120,868046359204,124137955080,268584071634,qJ5,qI8,qO0,qJ3,qI6,1464367829570,qI5,4402298492030,-56080,qJ2]⟩,⟨[Xih,X1,X4,X8,X2,X1z,Xeh,X17o,X64,X1p,X34,X10w,Xi,Xz0],[120,868046359204,268584071634,qJ5,qI8,723089527080,124137955080,551724081840,qJ3,qI6,1464367829570,qI5,4402298492030,275862125040]⟩,⟨[Xih,X3,X5,Xd,X8,X2,X20,Xh,X64,X1p,Xqp,Xdk,Xlu,Xac],[6,qI4,1057542417351,13105922612,10250941611,63051027477,47490844593,1164436476739,279682128259,967131522840,qL1,815534531444,17543265993,qG6]⟩,⟨[Xih,X3,X5,Xd,X8,X2,X20,X1p,X6f,Xqp,Xdk,Xxu,Xpu,Xac],[2,qA6,358361894448,398361888448,qA9,qA8,qB5,36847290690,57105976718,qG0,302118487852,409130069596,454540535652,qE5]⟩,⟨[Xih,X3,Xc,X5,X7,Xe,X8,X2,X20,Xkk,Xh,X1p,X13x,Xqp,Xng],[2,qA6,353887123892,1907804046720,262138862266,262138862266,qA9,qA8,qB5,427192122228,899248591656,-213596060914,250443351604,qG0,163645321347]⟩,⟨[Xih,X3,X9,X5,X8,X2,X20,Xh,X1p,X6f,Xqp,Xdk,X105,Xac],[2,qA6,56178647204,358361894448,qA9,qA8,qB5,398361888448,36847290690,57105976718,qG0,302118487852,45410466056,qE5]⟩,⟨[Xih,X9,X5,X4,X8,X2,Xeh,Xh,X64,X1p,Xqp,Xgu,X1ml,Xke],[40,1324367935759,57241377091,qE5,68339610740,420340183180,175862073975,857241257091,qO1,qO2,qH4,qO3,-91954041680,-275862068960]⟩,⟨[Xih,X9,X5,X4,X8,X2,Xeh,Xh,X64,X1p,Xqp,Xgu,X18x,Xfk],[120,3973103807277,171724131273,qG6,qJ5,qI8,527586221925,2571723771273,qJ3,qI6,qI5,1126537793925,-56080,qJ2]⟩,⟨[Xih,X9,X5,X4,X8,X2,Xeh,X17o,Xh,X64,X1p,Xqp,Xgu,Xz0],[40,1324367935759,57241377091,qE5,68339610740,420340183180,175862073975,183908027280,857241257091,qO1,qO2,qH4,qO3,91954041680]⟩]
private theorem K1:FQ.allOk 14 C17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x253p0r0:EvenRules53 64 ⟨3000,3000,-19999997000,-8965517041,20000000200,20000000000,-8965517241,4991263100,6896551724,20000000120,2686476449,2234468648,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with j|j|j;exact j0 K1j 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.q.hs h.pay.pos h.pay.pole.1 ut yn ezr j;exact j0 K1j 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.pay.floor um ut ay rb az hz.hw j;exact j0 K1j 2 ζ h.q.hc h.q.he.1 h.q.hv.2 h.pay.pos h.pay.pole.1 ut uv yn kz kwz j
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) 0 with j|j;exact LB fun ζ=>q0 Kd 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.q.hs h.pay.pos h.pay.pole.1 ut yn hg ie j;exact LB fun ζ=>q0 Kd 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.pay.pole.1 h.pay.floor ut av yn rb hg ie hw j
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have y:=h.q.hv.1
  have u0:=h.pay.pole.1
  have u2:=h.q.hc
  have u3:=h.q.hv.2
  have u5:=h.q.he.1
  have u6:=h.pay.pos
  have u7:=h.q.he.2
  have v0:=h.q.ha
  have v1:=high.w5
  have v5:=h.q.hi
  have v7:=high.w2
  have y2:=h.q.hp
  have y5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases h.mains60 high.toHigh53 with ⟨u9,o⟩|⟨u9,o,y0,u4⟩|⟨u9,o,y0,u4⟩|⟨u9,o,y0,u4,w0⟩|⟨u9,o,y0,u4,w0⟩
  ·rcases h.uCases with x|⟨x,y7,y1,w1,w3⟩;rcases splitGap53 h.modT (by decide) 0 with n|n;exact FQ.f2 Y27 0 u9 x n;rcases h.cash67 with l|⟨l,d⟩;exact FQ.f1 Ky 0 u9 l;rcases splitGap53 y2 (by decide) 21 with s|s;rcases step53 w 85 with m|m;rcases step53 k 43 with t|t;rcases splitMultiple53 hb0 (by decide) 2 with u1|u1;exact t0 K16 0 u7 y u3 v0 h.b0 h.so hg j s u1;exact r0 K15 0 y u3 v0 ie lm v1 m t u1;rcases splitMultiple53 hb0 (by decide) 2 with u1|u1;exact g0 Kn 0 u7 v0 hg j s t u1;exact q0 Kd 2 ζ v5 v0 un av yn cm hg j n d s m u1;rcases h.bucket hg with t|⟨t,y8⟩|⟨t,y8⟩|⟨t,y8⟩;rcases splitMultiple53 hb0 (by decide) 2 with u1|u1;exact f0 Kt 0 u7 y u3 h.b0 h.so s m u1;exact q0 Kd 3 ζ u2 y un yn ie lm j n d s m t u1;exact g0 Kn 1 u7 y u3 v0 lm s t;exact g0 Kn 2 u7 y u3 v0 lm s t;exact g0 Kn 3 u7 y u3 v0 lm s t;rcases h.bucket hg with m|⟨m,y3⟩|⟨m,y3⟩|⟨m,y3⟩;rcases splitMultiple53 hb0 (by decide) 2 with t|t;exact q0 Kd 4 ζ u2 u5 h.b0 h.so u6 un av yn ya hg ie j n t;exact q0 Kd 5 ζ u2 u5 v5 un ay ie lm j v1 n d m t;exact q0 Kd 6 ζ u5 y u6 un yn ie lm j v7 n d m y3;exact q0 Kd 7 ζ u5 y u6 un yn ie lm j v7 n d m y3;exact q0 Kd 8 ζ u5 y u6 un yn cm ie lm j v7 n d y3;rcases splitMultiple53 hb0 (by decide) 2 with n|n;exact q0 Kd 9 ζ u5 h.b0 h.so u6 um uv ay cm hg ie j u9 y1 n;rcases h.bucket hg with l|⟨l,d⟩|⟨l,d⟩|⟨l,d⟩;rcases h.cash67 with s|⟨s,v2⟩;exact FQ.f1 Ky 0 u9 s;exact q0 Kd 10 ζ u2 u5 uv ay ie lm j v1 u9 x n l v2;exact q0 Kd 11 ζ u5 u6 um uv ay ie lm j u9 o y1 l d;exact q0 Kd 12 ζ u5 u6 um uv ay ie lm j u9 o y1 l d;exact q0 Kd 13 ζ u5 u6 um uv ay cm ie lm j u9 o y1 d
  ·rcases splitGap53 y2 (by decide) 21 with x|x;rcases step53 r 42 with n|n;exact f0 Kt 1 y u3 v0 hg lm j o n;rcases h.bucket hg with l|⟨l,d⟩|⟨l,d⟩|⟨l,d⟩;rcases h.vCases with s|⟨s,v2,y4,v3,w4,w6⟩;rcases splitMultiple53 hb0 (by decide) 2 with m|m;exact t0 K16 0 u7 y u3 v0 h.b0 h.so hg j x m;exact q0 Kd 14 ζ u2 y u3 u0 ut yn j o u4 x n l m;exact f0 Kt 2 u7 u3 hg j v7 x s v2;exact g0 Kn 1 u7 y u3 v0 lm x l;exact g0 Kn 2 u7 y u3 v0 lm x l;exact g0 Kn 3 u7 y u3 v0 lm x l;rcases h.bucket hg with n|⟨n,v8⟩|⟨n,v8⟩|⟨n,v8⟩;rcases h.highCash64 high.toHigh53 with ⟨l,d⟩|l|⟨l,d,y9,v9⟩|⟨l,d,y9,v9⟩;exact FQ.f1 Ky 1 u9 l;rcases splitMultiple53 hb0 (by decide) 2 with s|s;rcases splitGap53 y2 (by decide) 25 with m|m;exact q0 Kd 15 ζ u2 y v0 h.b0 h.so u6 u0 ut yn hg ie j s m;exact q0 Ke 0 ζ u2 u5 v5 u6 u0 ut yn ie j n l s m;exact q0 Ke 1 ζ u2 u5 y u0 ut yn ie j u4 x n l s;rcases splitGap53 (remAeps73 a) (by decide) 0 with s|s;exact FQ.f2 Y27 1 ay d s;rcases step53 k 44 with m|m;rcases splitMultiple53 hb0 (by decide) 2 with t|t;exact q0 Ke 2 ζ u2 u5 v5 h.b0 h.so u6 u0 ut hg ie j d s t;exact g0 Kn 4 j o x n m t;rcases splitGap53 y2 (by decide) 22 with t|t;rcases step53 a 2 with u1|u1;rcases splitMultiple53 hb0 (by decide) 2 with u8|u8;exact g0 Kn 5 u7 hg j d m t u8;exact q0 Ke 3 ζ u2 u5 y u0 ut ie j x n v9 s u1 u8;rcases h.vCases with u8|⟨u8,w7,w8,w9,k0,k1⟩;rcases step53 r 44 with v4|v4;exact FQ.f5 K1u 0 hg j o x u1 v4;rcases splitGap53 (remAeps73 a) (by decide) 1 with y6|y6;rcases splitMultiple53 hb0 (by decide) 2 with v6|v6;exact g0 Kn 6 u7 hg j m t u1 v6;exact q0 Ke 4 ζ u2 y u3 u0 ut ay j n v9 t v4 y6 v6;rcases splitMultiple53 hb0 (by decide) 2 with v6|v6;exact g0 Kn 6 u7 hg j m t u1 v6;exact q0 Ke 5 ζ u2 y u3 u0 ut j o n v9 t v4 y6 v6;exact FQ.f1 Ky 2 u1 w7;rcases splitMultiple53 hb0 (by decide) 2 with u1|u1;exact q0 Ke 6 ζ u2 y u6 u0 y5 ut hg ie j d s m u1;exact q0 Ke 7 ζ u2 y u3 u0 ut ay ie j o n v9 t u1;rcases h.vCases with s|⟨s,v2,y4,v3,w4,w6⟩;rcases splitMultiple53 hb0 (by decide) 2 with m|m;exact q0 Ke 8 ζ u2 u7 y u3 h.b0 h.so u0 y5 ut ay hg j y9 m;exact q0 Ke 9 ζ u2 u7 u3 u0 ut ay j o x n v9 s m;exact FQ.f1 Ky 3 d v2;exact q0 Ke 10 ζ u5 u6 u0 ut av yn ie j v7 o u4 n v8;rcases step53 k 129 with l|l;rcases splitMultiple53 hb0 (by decide) 8 with s|s;exact q0 Ke 11 ζ u5 u6 u0 ut av yn ie j v7 o n v8 s;exact r0 K15 1 y u3 v0 j v1 o n l s;exact q0 Ke 12 ζ u5 y u6 u0 ut yn ay ie j u4 n v8 l;exact q0 Ke 13 ζ u5 u6 u0 ut av yn cm ie j v7 o u4 v8
  ·rcases h.vCases with x|⟨x,y7,y1,w1,w3,k2⟩;rcases splitMultiple53 hb0 (by decide) 2 with n|n;exact q0 Ke 14 ζ u7 y h.b0 h.so u0 y5 ut ay cm hg j o y0 n;rcases h.bucket hg with l|⟨l,d⟩|⟨l,d⟩|⟨l,d⟩;rcases h.highCash64 high.toHigh53 with ⟨s,v2⟩|s|⟨s,v2,y4,v3⟩|⟨s,v2,y4,v3⟩;exact FQ.f1 Ky 1 u9 s;exact q0 Ke 15 ζ u2 u7 u0 ut yn lm j o u4 x n l s;exact q0 K1 0 ζ u2 u7 u0 ut ay j o x n l v2 y4 v3;rcases step53 i 0 with m|m;rcases step53 a 18 with t|t;rcases splitGap53 (remAeps73 a) (by decide) 8 with u1|u1;rcases splitGap53 y2 (by decide) 25 with u8|u8;exact q0 K1 1 ζ u2 u0 ut ay j v1 o x n l v3 m u8;exact q0 K1 2 ζ u2 v5 u0 ut ay j o x n l v3 u1 u8;rcases step53 w 93 with u8|u8;exact q0 K1 3 ζ u2 u7 u0 ut ya hg j x n v3 m u1 u8;exact f0 Kt 3 j v1 o x l m t u8;rcases step53 p 52 with u1|u1;exact t0 K16 1 y5 j v1 o x n l m t u1;rcases step53 k 55 with u8|u8;exact r0 K15 2 j v1 o x n l m t u8;rcases step53 a 19 with v4|v4;exact q0 K1 4 ζ u2 u0 y5 ut ay j v1 x l v3 m u8 v4;exact q0 K1 5 ζ u2 u0 y5 ut ay j v1 o x l m u8 v4;exact FQ.f3 Yt 0 u7 o x m;exact q0 K1 6 ζ v5 v0 u6 u0 ut yn lm j o u4 x l d;exact q0 K1 7 ζ v5 v0 u6 u0 ut yn lm j o u4 x l d;exact q0 K1 8 ζ v5 u6 u0 ut yn ya cm lm j o u4 x d;exact g0 Kn 7 u7 v5 v7 y0 x y7
  ·rcases splitGap53 (remAeps73 a) (by decide) 0 with x|x;exact r0 K15 3 y ay ie lm j o x;rcases step53 k 43 with n|n;rcases splitMultiple53 hb0 (by decide) 2 with l|l;exact t0 K16 2 y u3 h.b0 h.so hg ie j o n l;exact FQ.f10 K1p 0 y u3 h.b0 h.so ya ie lm v1 x n l;rcases h.bucket hg with l|⟨l,d⟩|⟨l,d⟩|⟨l,d⟩;rcases splitGap53 (remAeps73 a) (by decide) 1 with s|s;rcases splitMultiple53 hb0 (by decide) 2 with m|m;exact f0 Kt 4 u5 ay hg j o n s m;exact q0 K1 9 ζ u2 y u3 u0 ut ay ie lm j u4 l s m;rcases splitGap53 y2 (by decide) 22 with m|m;rcases step53 r 44 with t|t;exact f0 Kt 5 y u3 ya hg ie lm s t;rcases splitMultiple53 hb0 (by decide) 2 with u1|u1;exact g0 Kn 8 hg j o n m u1;exact q0 K1 10 ζ u2 y u3 u0 ut ay j v1 u4 l m t u1;rcases splitMultiple53 hb0 (by decide) 2 with t|t;exact q0 K1 11 ζ u2 u7 y h.b0 h.so u0 ut ay hg ie j o u4 t;exact q0 K1 12 ζ u2 u5 y u0 ut ay ie j v1 u4 l m t;exact q0 K1 13 ζ u5 y u6 u0 ut ya ie lm j u4 x l d;exact q0 K1 14 ζ u5 y u6 u0 ut ya ie lm j u4 x l d;exact q0 K1 15 ζ u5 y u6 u0 ut ya cm ie lm j u4 x d
  ·rcases splitGap53 (remAeps73 a) (by decide) 0 with x|x;exact r0 K15 3 y ay ie lm j o x;rcases step53 k 43 with n|n;rcases splitMultiple53 hb0 (by decide) 2 with l|l;exact t0 K16 2 y u3 h.b0 h.so hg ie j o n l;exact FQ.f10 K1p 0 y u3 h.b0 h.so ya ie lm v1 x n l;rcases h.bucket hg with l|⟨l,d⟩|⟨l,d⟩|⟨l,d⟩;rcases splitGap53 (remAeps73 a) (by decide) 1 with s|s;rcases splitMultiple53 hb0 (by decide) 2 with m|m;exact f0 Kt 4 u5 ay hg j o n s m;exact q0 K1 9 ζ u2 y u3 u0 ut ay ie lm j u4 l s m;rcases splitGap53 y2 (by decide) 22 with m|m;rcases step53 r 44 with t|t;exact f0 Kt 5 y u3 ya hg ie lm s t;rcases splitMultiple53 hb0 (by decide) 2 with u1|u1;exact g0 Kn 8 hg j o n m u1;exact q0 K1 10 ζ u2 y u3 u0 ut ay j v1 u4 l m t u1;rcases splitMultiple53 hb0 (by decide) 2 with t|t;exact q0 K1 11 ζ u2 u7 y h.b0 h.so u0 ut ay hg ie j o u4 t;exact q0 K1 12 ζ u2 u5 y u0 ut ay ie j v1 u4 l m t;exact q0 K1 13 ζ u5 y u6 u0 ut ya ie lm j u4 x l d;exact q0 K1 14 ζ u5 y u6 u0 ut ya ie lm j u4 x l d;exact q0 K1 15 ζ u5 y u6 u0 ut ya cm ie lm j u4 x d
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x253p0r0

section ProofsLocalPay71PriceProofE6463x267y2r7
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C18:List FQ.C:=[⟨[X3d,X2m,Xof],[1,2,1]⟩,⟨[Xhw,X3d,Xl6],[1,1,1]⟩,⟨[Xhw,X4bx,X3ai],[1,1,1]⟩]
private theorem K1k:FQ.allOk 2 C18=true:=by decide +kernel
@[reducible] private noncomputable def C19:List FQ.C:=[⟨[X1,X2m,X1fa,X2ik,X3aj],[2,1,1,3,3]⟩,⟨[Xw,Xe7,X8n,Xps,Xak],[3,2,1,1,2]⟩]
private theorem K17:FQ.allOk 4 C19=true:=by decide +kernel
@[reducible] private noncomputable def C1a:List FQ.C:=[⟨[Xw,X1ni,X1nj,X1nk,X1wh],[1,2,2,1,1]⟩,⟨[X6p,Xup,X38o,X38p,X38q,X38r],[2,4,1,2,2,4]⟩]
private theorem K18:FQ.allOk 5 C1a=true:=by decide +kernel
@[reducible] private noncomputable def C1b:List FQ.C:=[⟨[X1,X1y,X1sf,Xrx,X15w,X1ag,X1sg,X1ah],[6,4,2,2,2,3,3,3]⟩,⟨[Xw,Xqn,Xne,Xvg,Xvh,Xwc,X1j,X60],[3,1,2,-1,1,3,-5,-1]⟩,⟨[X1,X8g,X297,Xxi,X2h,X1sh,X1xy,Xlj],[8,3,9,6,4,1,3,6]⟩,⟨[Xw,X15q,X4by,Xxi,X4bz,X2h,Xyu,X3ak],[9,2,2,8,5,5,5,10]⟩,⟨[X6p,Xsg,Xup,X2hq,X1wi,X38w,Xj8,Xo],[-2,4,12,9,18,2,8,20]⟩,⟨[Xw,X14q,Xbq,X17n,X2h,X14e,X392,X4c0],[29,12,-10,2,5,5,18,10]⟩,⟨[Xw,X8g,Xfj,Xxi,X2h,X14e,X38t,X38u],[11,8,2,24,5,5,8,18]⟩]
private theorem Ku:FQ.allOk 7 C1b=true:=by decide +kernel
@[reducible] private noncomputable def C1c:List FQ.C:=[⟨[Xw,Xgc,Xne,Xuh,Xw8,X4b,Xx9,X3al,X4c1],[29,10,12,-10,2,5,5,10,18]⟩,⟨[Xw,Xgc,Xne,Xuh,Xw8,X4b,Xx9,X38x,X38y],[11,10,12,-10,2,5,5,10,18]⟩,⟨[Xw,X8g,Xfj,Xxi,X38z,X4b,X1rm,X390,X1wi],[22,-2,4,12,9,10,10,2,18]⟩,⟨[Xnf,Xod,Xpr,Xzm,X1sk,X1sl,X1y0,Xj8,Xi],[9,8,20,96,36,1,9,49,379]⟩]
private theorem K19:FQ.allOk 8 C1c=true:=by decide +kernel
@[reducible] private noncomputable def C1d:List FQ.C:=[⟨[Xw,X7,X22,X1f,Xg,Xd6,X182,Xhl,X1sj,X1ng],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[X1,X7,Xpq,X13z,Xwf,Xtu,X1xz,X298,X10v,X299],[7,1,1,6,3,-3,1,3,3,8]⟩,⟨[X1,Xi3,Xn6,X4c2,Xyy,X4c3,X82,X4c4,X3am,Xw0],[8,6,6,12,12,3,4,4,6,6]⟩,⟨[X1,Xi3,Xn6,Xyy,X38s,X4b,X4c5,X1wi,X4c6,X4c7],[8,6,6,12,3,4,4,6,6,12]⟩]
private theorem K1d:FQ.allOk 9 C1d=true:=by decide +kernel
@[reducible] private noncomputable def C1e:List FQ.C:=[⟨[X13r,X3,X1,X5,X6,Xe,X4,X1z,X20,Xm,Xf,Xi8,X2e,X2d],[1,qE7,932612377,15307628330,7498633015,200,qC5,150,557389039,100,19814009281,557389039,-9081064951,1114778578]⟩,⟨[X13r,X3,X1,X5,X6,Xe,X4,X8,X2,X1z,Xf,X2e,X4b],[1,qE7,2047390355,15307628330,7498633015,200,qC5,qK2,100,qG3,19814009381,-9081064951,1114777978]⟩,⟨[X13r,X3,X5,Xe,X4,X8,X2,X20,Xl,Xf,X2e,Xp7,X92,Xvi],[1,qE7,62722039563,7498633215,qC5,qK2,100,qG3,14439876841,21304010547,5358811890,qG3,23428511422,15929878007]⟩,⟨[X13r,X3,X1,X5,X6,Xe,X4,X8,X2,X20,Xf,X2e,Xp7,X9y],[2,qB6,3537392321,31730033438,14439876841,557389589,qH5,qD2,200,qC3,39070628773,-18162129902,qC3,557389989]⟩,⟨[X13r,X3,X1,X6,Xe,X4,X8,X2,X20,Xl,Xi8,X2e,X9y,Xlu],[6,qI9,78556845558,20671407658,24320391632,2012984166,qH6,600,26305776429,48640780864,26305776429,-5845608842,70243275422,22961441295]⟩,⟨[X13r,X3,Xc,X1,X5,X6,Xe,X4,X8,X2,X2e,X9y,Xgw],[1,qE7,13952524906,7908874830,3584659380,522370562,6976262653,qC5,qK2,100,4871459955,5861484475,qG3]⟩,⟨[X13r,X3,X1,X6,Xe,X4,X8,X2,X20,Xf,Xi8,X2e,X9y,Xlu],[2,qB6,1865224754,14997266030,400,qH5,qD2,200,8768592143,24320390432,8768592143,-18162129902,15307628330,7653813765]⟩,⟨[X13r,X3,Xc,X1,X5,X6,Xe,X4,X8,X2,Xf,X2e,Xgw],[1,qE7,2229555956,2047390355,15307628330,6383855037,1114778178,qC5,qK2,100,17584453425,-6851508995,qG3]⟩,⟨[X13r,X3,X6,Xe,X4,X8,X2,X20,Xi8,X2e,Xe8,Xwh,X1d2,X9y],[41,159138869276,58159951687,249284010128,8316397973,45705917598,4100,22852956749,141765257466,353936518142,336472053837,2719496914,603882820003,798776900051]⟩,⟨[X13r,X3,X1,X6,Xe,X8,X2,X20,Xl,Xi8,X2e,Xwh,Xlu,X3an],[16,62102973376,388218171486,98597630426,21380501014,17836455648,1600,269558496551,303604255656,54840185511,-209895199108,2683978888,260640269527,488981465508]⟩,⟨[X13r,X3,Xc,X1,X5,X6,Xe,X4,X8,X2,Xeh,Xf,Xe8,Xgw],[1,qE7,9081064951,3417692154,12567024732,3643251439,3855381776,qC5,qK2,100,1370301799,10732944430,1370301799,1927690988]⟩,⟨[X13r,X3,X5,X6,Xe,X8,X2,X20,Xl,Xf,X2e,Xe8,Xmv,Xvk],[8,31051486688,194502865125,25956072047,34032993673,8918227824,800,4459113512,50670235367,101131892461,45604447132,103866560354,7193206393,1341989444]⟩,⟨[X13r,X3,X5,X6,Xe,X8,X8j,X2,X20,Xl,Xf,Xi8,X16,X1sn],[2,qB6,8995662144,13655277386,1341989044,qD2,qH5,200,qC3,25645559648,13311464392,1785773100,29000534858,10423055195]⟩,⟨[X13r,X3,Xc,X1,X5,X6,Xe,X4,X8,X1w,X1z,X2i,X1sm],[3,11644307508,59442028143,6142171065,10753977340,1567111886,20928787759,qN2,3344335734,600,1672167567,17584453225,16099416645]⟩]
private theorem Kf:FQ.allOk 13 C1e=true:=by decide +kernel
@[reducible] private noncomputable def C1f:List FQ.C:=[⟨[Xpj,X3,X9,X1,Xg,X6,Xe,X4,X8,X30,X1z,Xkk,Xh,X16],[2,qB6,8055460418,23262810565,6851508795,5916201079,9081065351,qH5,2229557156,200,qC3,400,12316521060,14614379865]⟩,⟨[Xpj,Xc,X5,Xd,X6,X8j,Xk,X1z,X17o,X64,X1p,Xu,Xgh,Xac,X80],[2,54598236700,241451122799,6807928855,qG4,113605433,5573892490,qC3,qB6,980884158,5843204352,70820994102,78851654214,20683272863,557389289]⟩,⟨[Xpj,X3,X6,X8,X2,X1z,X1p,Xgh,Xhm,Xi,Xac,Xkc,Xll,Xp8,Xdk],[2,qB6,qG4,qD2,200,qC3,29316221984,38858599769,55880344567,33824826909,15791012571,11145292819,14815955555,qC5,58632443568]⟩,⟨[Xpj,X3,Xc,X6,X8,X2,X1z,X64,X1p,Xgh,Xi,Xac,X34,X10w,Xdk],[6,qI9,61057335457,qL3,qH6,600,3344335134,65342391188,185962252734,46948352388,199488067509,47373037713,33435878457,qN2,110554939516]⟩,⟨[Xpj,X3,X5,Xd,X7,Xe,X4,Xk,X2,X1z,Xkk,Xh,X9a,X1p,X2ap],[1,qE7,115117189113,28195977024,25814978253,11847722608,qC5,qD2,1114778578,qG3,21465889060,20918935169,10732944430,-10732944430,36080268725]⟩,⟨[Xpj,X3,X5,X0,X7,X4,X8,X6z,X1z,Xkk,X9a,X1p,Xng,X15y,X1so],[12,46577230032,60475706228,54427274566,86176601526,4025968332,13377342936,800,6688670268,285014753238,88080100053,-142507375419,98299973331,210311988921,129412530768]⟩,⟨[Xpj,X3,X9,X5,X7,Xe,X4,Xk,X1z,Xkk,Xh,Xt3,X52,X1aj],[1,qE7,14735800696,29253633673,4349089393,11847722608,qC5,qD2,qG3,200,6183134473,10732944430,1114778578,14614379865]⟩,⟨[Xpj,X3,X1,X6,Xe,X4,Xk,X20,Xh,X1p,Xdk,Xng,Xt3,X52,X1d3],[5,19407179180,146102555082,23358765782,14134400293,1677486805,11147784780,2786945945,65064354988,2786945945,5573890890,21158633401,14134401293,5573892890,59453792971]⟩,⟨[Xpj,X3,X9,X1,X5,X7,Xe,X4,X17,X20,Xkk,X1p,Xng,X2d,Xli],[2,qB6,20371981478,9828709414,16547693920,1299852666,16297119096,qH5,400,qC3,14067563140,-7033781370,7216053745,2229557156,8148559748]⟩,⟨[Xpj,X3,X9,X5,X7,Xe,X4,Xk,X2,X1z,Xkk,Xh,Xt3,X1aj],[1,qE7,14735800696,29253633673,4349089393,11847722608,qC5,qD2,1114778578,qG3,200,6183134473,10732944430,14614379865]⟩,⟨[Xpj,X3,X1,X6,X4,X8,X2,X1z,Xh,X1p,Xdk,Xng,Xt3,Xt4,X1d3],[4,15525743344,184727165472,29994532860,1341989444,4459113912,400,2229556756,97281564928,30498357342,60996713884,8446266545,56537601972,30498357342,53216794494]⟩,⟨[Xpj,X3,X9,X1,X5,X6,Xe,X4,X8,X2,Xkk,Xng,Xgu,X29c],[2,qB6,20371981478,15817749660,7169318760,1044741124,13952525306,qH5,qD2,200,400,4871459955,qC3,11722968950]⟩,⟨[Xpj,X3,Xc,X5,X7,Xe,X8,X8j,X2,X20,Xkk,Xh,X1p,Xng,X15i],[2,qB6,77357077662,99224999924,30442494964,45439761394,qD2,qH5,200,qC3,84623998900,10204509162,-42311999250,33674717155,44097772350]⟩,⟨[Xpj,X3,X9,X6,X8j,Xk,X20,Xh,X64,X1p,X6f,Xdk,Xac,Xi,X80],[2,qB6,43729373397,qG4,113605433,5573892490,qC3,5693150477,14547783806,47658681674,5801103356,60330641148,20683272863,42947631987,557389289]⟩,⟨[Xpj,X3,X9,X1,X6,X8,X2,X20,X1p,Xcu,Xdk,Xac,Xi,Xkc,Xp8],[2,qB6,13662034658,29631911110,qG4,qD2,200,qC3,29873611173,18693912365,59747221946,15791012571,48640782464,25403859185,qC5]⟩,⟨[Xpj,X3,X1,X6,X8,X2,X20,X1p,Xcu,Xdk,Xac,Xi,X34,Xll,Xvl],[6,qI9,116219802646,qL3,qH6,600,3344335134,89620833519,56081737095,179241665838,47373037713,159584382050,89873612213,76211577555,qN2]⟩]
private theorem Kg:FQ.allOk 14 C1f=true:=by decide +kernel
@[reducible] private noncomputable def C1g:List FQ.C:=[⟨[Xpj,X3,X1,X8,X2,Xeh,X1p,X6f,Xdk,Xi,Xax,X2m,Xxu,Xgw,Xlr],[14,54340101704,112226662190,15606898692,1400,57794279348,-81279094618,58823368334,72735281300,387455107788,2348481527,104980865010,166311345934,65597727994,221074175994]⟩,⟨[Xpj,X3,X1,X6,X8,X2,X20,X1p,X6f,Xdk,Xi,X34,Xax,X29d,X1mf],[30,116443075080,287288724218,224958996450,33443354340,3000,16721675670,-33602928480,97936763004,324541189056,895858673254,65597727994,5032460415,103361647596,473730377130]⟩,⟨[Xpj,X3,X1,X6,X8,X2,X20,X1p,Xdk,Xac,Xi,X34,Xax,X38h,X29f],[6,qI9,373130253886,qL3,qH6,600,196027173564,185962252734,371924504268,47373037713,288039607670,121987418618,qN2,192682838430,345105994740]⟩,⟨[Xpj,X3,X1,X6,X8,X2,X1p,Xdk,Xac,Xi,Xax,X15y,X4c8,X38i,X29e],[2,qB6,43051805550,qG4,qD2,200,61987417578,123974834756,15791012571,55350729684,qC5,6952087038,65342391188,qC3,121987418618]⟩,⟨[Xpj,X3,Xc,X6,X8,X2,X20,X1p,X6f,Xdk,Xi,Xax,X1mf,X4c9,X4ca],[59,229004714324,593622530283,442419359685,65771930202,5900,32885962151,331534952222,241194668398,1627848566236,2273395743028,41924633017,2212768176389,64054921735,717895320241]⟩,⟨[Xpj,X3,X1,X8,X2,X20,Xkk,X1p,X6f,Xi,X15y,X4cb,X1mf,X4cc,X2m],[1,qE7,5955277796,qK2,100,qG3,4390261650,-11557032947,4680951111,24320391232,19547892961,12114422136,9081065351,qC5,7498633215]⟩,⟨[Xpj,X3,X1,X6,X8,X2,X20,X1p,Xdk,Xac,Xi,X34,Xax,X3ag,Xt3],[6,qI9,373130253886,qL3,qH6,600,196027173564,185962252734,371924504268,47373037713,288039607670,121987418618,qN2,192682838430,345105994740]⟩,⟨[Xpj,X3,X1,X6,X8,X2,Xeh,Xkk,X1p,Xac,Xi,X34,Xax,X3ah,X1y5],[2,qB6,47686530242,qG4,qD2,200,49692940392,106095828404,-53047914002,15791012571,57668092030,2317362346,qC5,50807718770,115035331580]⟩,⟨[Xpj,X3,X8,X8j,X2,X20,X1p,X6f,Xdk,Xac,Xi,X4cd,X2m,X4ce,X32],[758,2942128363688,845002086324,121052622918,75800,422501005262,-1185621221662,3700454793920,12430576580756,3925934259701,18434856553856,1729174849842,5683963976970,133254376720,15242943190920]⟩,⟨[Xpj,X3,X9,X6,X8,X2,X20,Xh,X64,X1p,X6f,Xdk,Xac,Xi,Xqp],[6,qI9,81945976724,qL3,qH6,600,3344335134,144046788420,44097773150,145702575414,20129840460,195533418868,67502879373,1875558972,2012984166]⟩,⟨[Xpj,X3,X1,X6,X8,X8j,X1z,Xh,X1p,Xcu,Xdk,Xac,X1j,Xr4,Xo],[2,qB6,138870430010,qG4,2229557156,qH5,qC3,115948466120,49909512582,94905489920,99819024764,11765044239,-67307683656,49238517860,400]⟩,⟨[Xpj,X9,X1,X0,X6,Xe,X4,X8,X6z,X1z,Xh,X64,X1p,X1ml,Xke],[12,84413032033,119022336805,20554526185,35497206474,54486392106,4025968332,13377342936,800,6688670268,73899125560,36080268725,87686279190,-15525748952,-46577230032]⟩,⟨[Xpj,X9,X1,X0,X6,Xe,X4,X8,X6z,X1z,Xh,X64,X1p,X18x,Xfk],[12,84413032033,119022336805,20554526185,35497206474,54486392106,4025968332,13377342936,800,6688670268,73899125560,36080268725,87686279190,-5608,15525743344]⟩,⟨[Xpj,X9,X1,X5,X6,Xe,X4,X8,X2,X1z,X17o,X64,X1p,Xu,Xz0],[6,68878815304,32838869115,45268544760,17748603237,27243196053,2012984166,qH6,600,3344335134,15525740540,7762870870,23288612610,20554526985,7762874476]⟩]
private theorem Kl:FQ.allOk 14 C1g=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x267y2r7:EvenRules53 64 ⟨29360033351,21861400136,-24320391232,9081065351,10732944430,-19814009381,-11847722608,557389189,3881435836,30000000120,335497361,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.pay.pole.1
  have x:=h.pay.pos
  have y:=h.q.hi
  have d:=h.q.hv.1
  have u2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with j|j|j;rcases h.zeros60 with ⟨u0,n⟩|⟨u0,n⟩|⟨u0,n,o,u1⟩|⟨u0,n,o,u1⟩|⟨u0,n,o,u1⟩|⟨u0,n,o,u1⟩|⟨u0,n,o,u1⟩;exact j0 Kf 0 ζ s y d h.bi h.so x yn ay ezr erz az j u0;rcases step53 w 0 with l|l;exact j0 Kf 1 ζ s y d h.bi h.so x t ut yn erz j l;rcases splitGap53 h.q.hp (by decide) 0 with m|m;exact j0 Kf 2 ζ s d h.so x t ut ay ez erz j n l m;exact j0 Kf 3 ζ s y d h.bi h.so x t ut ay erz j n m;rcases splitGap53 h.q.hp (by decide) 0 with l|l;exact FQ.f5 K18 0 u2 j n o l;rcases splitGap53 (remAeps73 a) (by decide) 1 with m|m;exact j0 Kf 4 ζ s y h.bi h.so x t ut ay ez az j l m;exact j0 Kf 5 ζ s u2 y d h.bi h.so x t ut j l m;rcases splitGap53 h.q.hp (by decide) 0 with l|l;exact FQ.f5 K18 0 u2 j n o l;rcases splitGap53 (remAeps73 a) (by decide) 1 with m|m;exact j0 Kf 6 ζ s y h.bi h.so x t ut ay erz az j l m;exact j0 Kf 7 ζ s u2 y d h.bi h.so x t ut erz j m;rcases splitGap53 h.q.hp (by decide) 0 with l|l;exact FQ.f5 K18 0 u2 j n o l;rcases splitGap53 (remAeps73 a) (by decide) 1 with m|m;exact j0 Kf 6 ζ s y h.bi h.so x t ut ay erz az j l m;exact j0 Kf 7 ζ s u2 y d h.bi h.so x t ut erz j m;rcases splitGap53 (remAeps73 a) (by decide) 1 with l|l;rcases step53 r 2 with m|m;rcases splitGap53 h.q.hp (by decide) 0 with u3|u3;exact FQ.f5 K18 0 u2 j n o u3;exact j0 Kf 8 ζ s h.bi h.so x t ut ay az j n u1 m u3;exact j0 Kf 9 ζ s y h.bi h.so t ut ay ez az j u1 l m;exact j0 Kf 10 ζ s u2 y d h.bi h.so x t ut ya erz n l;exact j0 Kf 11 ζ s d h.bi h.so t ut ay ez erz j n o u1;exact j0 Kf 12 ζ s d h.bi h.so t h.pay.floor ut ay ez erz az hz.hw j;exact j0 Kf 13 ζ s u2 y d h.bi h.so x t uk yn kwz j
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact LB fun ζ=>q0 Kg 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.pay.pos h.pay.pole.1 ur yn hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have x:=h.q.hc
  have o:=h.q.hi
  have d:=h.q.he.2
  have u0:=h.pay.pole.1
  have u2:=h.q.hv.1
  have u3:=high.w5
  have v2:=h.q.hv.2
  have v7:=h.q.ha
  have v8:=h.pay.pos
  have v9:=h.q.he.1
  have y3:=h.q.hp
  have y5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases splitGap53 y3 (by decide) 21 with u1|u1
  ·rcases step53 r 42 with s|s;exact g0 Yb 0 u2 v2 v7 hg ie lm s;rcases h.vCases with t|⟨t,w1,w6,w7,w8,w9⟩;rcases splitMultiple53 hb0 (by decide) 2 with j|j;exact t0 K1d 0 d u2 v2 v7 h.b0 h.so hg m u1 j;rcases h.mains60 high.toHigh53 with ⟨y,l⟩|⟨y,l,v0,u4⟩|⟨y,l,v0,u4⟩|⟨y,l,v0,u4,y8⟩|⟨y,l,v0,u4,y8⟩;rcases h.cash67 with n|⟨n,u6⟩;exact FQ.f1 Y8 0 y n;exact q0 Kg 1 ζ d u2 v2 h.bi y5 un yn cm lm m high.w2 u1 j u6;rcases h.bucket hg with n|⟨n,u6⟩|⟨n,u6⟩|⟨n,u6⟩;exact q0 Kg 2 ζ x h.bi u0 ut yn m u1 s t j l v0 u4 n;exact g0 Yb 1 d u2 v2 v7 lm u1 n;exact g0 Yb 2 d u2 v2 v7 lm u1 n;exact g0 Yb 3 d u2 v2 v7 lm u1 n;rcases h.bucket hg with n|⟨n,u6⟩|⟨n,u6⟩|⟨n,u6⟩;exact q0 Kg 3 ζ x d h.bi u0 ut yn lm m u1 t j l u4 n;exact g0 Yb 1 d u2 v2 v7 lm u1 n;exact g0 Yb 2 d u2 v2 v7 lm u1 n;exact g0 Yb 3 d u2 v2 v7 lm u1 n;exact f0 Ku 0 u2 v2 hg ie lm m u1 l;exact f0 Ku 0 u2 v2 hg ie lm m u1 l;exact f0 Ku 1 d v2 hg m high.w2 u1 t w1
  ·rcases h.bucket hg with s|⟨s,y4⟩|⟨s,y4⟩|⟨s,y4⟩
   ·rcases splitMultiple53 hb0 (by decide) 2 with t|t
    ·rcases splitGap53 y3 (by decide) 25 with j|j;rcases step53 k 37 with y|y;exact q0 Kg 4 ζ x u2 v2 h.b0 h.so v8 un ut yn hg ie la m y;exact q0 Kg 5 ζ x u2 v7 h.b0 v8 u0 av yn hg la m t j y;rcases h.highCash64 high.toHigh53 with ⟨y,l⟩|y|⟨y,l,v0,u4⟩|⟨y,l,v0,u4⟩;rcases h.uCases with n|⟨n,u6,y6,v6,k0⟩;rcases splitGap53 h.modT (by decide) 0 with u7|u7;exact FQ.f2 K1k 0 y n u7;rcases step53 k 38 with v3|v3;exact q0 Kg 6 ζ x v9 u2 h.b0 h.so v8 un yn hg ie j u7 v3;exact q0 Kg 7 ζ x o h.bi h.so v8 un ay ie m s t j u7 v3;exact q0 Kg 8 ζ x v9 o u2 h.b0 h.so v8 um ay hg m t y y6;rcases step53 k 38 with n|n;exact q0 Kg 9 ζ x v9 u2 h.b0 h.so v8 un ut yn hg ie j n;exact q0 Kg 10 ζ x o h.bi v8 u0 ut yn ie m s t j y n;rcases splitGap53 (remAeps73 a) (by decide) 0 with n|n;exact FQ.f2 K1k 1 ay l n;rcases step53 r 52 with u7|u7;exact t0 K1d 1 u2 h.b0 h.so hg ie m t j l u7;exact q0 Kg 11 ζ x v9 o u2 h.bi h.so v8 u0 ut hg t n u7;exact q0 Kg 12 ζ x d u2 h.b0 h.so u0 y5 ut ay hg ie m t v0
    ·rcases h.vCases with j|⟨j,w3,k1,k2,k3,w4⟩
     ·rcases h.mains60 high.toHigh53 with ⟨y,l⟩|⟨y,l,v0,u4⟩|⟨y,l,v0,u4⟩|⟨y,l,v0,u4,y8⟩|⟨y,l,v0,u4,y8⟩
      ·rcases h.cash67 with n|⟨n,u6⟩;exact FQ.f1 Y8 0 y n;exact q0 Kg 13 ζ x v9 h.bi y5 un ay ie lm m u3 s t j u6
      ·exact q0 Kg 14 ζ x v9 o h.bi u0 ut ay m u1 s t j l u4
      ·rcases h.highCash64 high.toHigh53 with ⟨n,u6⟩|n|⟨n,u6,y6,v6⟩|⟨n,u6,y6,v6⟩;exact FQ.f1 Y8 1 y n;exact f0 Ku 2 o m u1 s j l v0 n;exact q0 Kg 15 ζ x o h.bi u0 ut ay m u1 s t j l y6 v6;rcases step53 a 18 with u7|u7;rcases splitGap53 (remAeps73 a) (by decide) 8 with v3|v3;rcases splitGap53 y3 (by decide) 25 with u8|u8;rcases step53 a 14 with v1|v1;rcases splitGap53 (remAeps73 a) (by decide) 6 with u9|u9;rcases splitGap53 y3 (by decide) 24 with v4|v4;rcases step53 k 54 with u5|u5;rcases step53 b 0 with y9|y9;rcases step53 a 7 with y7|y7;rcases step53 r 46 with y2|y2;rcases splitGap53 (remAeps73 a) (by decide) 2 with y1|y1;rcases splitGap53 y3 (by decide) 22 with y0|y0;rcases splitGap53 (remAeps73 a) (by decide) 1 with v5|v5;exact t0 K1d 2 o ay m u1 s t j l u5 v5;rcases step53 k 53 with w0|w0;exact f0 Ku 3 d u3 u1 s t j l w0;exact q0 Kl 0 ζ x o u0 ut ya m u3 s j v6 y9 y0 v5 w0;exact t0 K1d 3 o ay m s t j l u5 y1 y0;rcases step53 p 141 with y0|y0;rcases splitGap53 y3 (by decide) 22 with v5|v5;exact r0 K19 0 d ya hg m u3 j l y1 v5;exact FQ.f4 K17 0 o j l y2 v5;rcases splitGap53 y3 (by decide) 22 with v5|v5;exact r0 K19 0 d ya hg m u3 j l y1 v5;exact FQ.f4 K17 0 o j l y2 v5;exact FQ.f5 K18 1 m s t u5 y7 y2;rcases splitGap53 (remAeps73 a) (by decide) 3 with y2|y2;exact FQ.f2 K1k 2 ay y7 y2;rcases step53 e 0 with y1|y1;exact FQ.f3 Ya 0 o j l y1;rcases step53 i 0 with y0|y0;exact f0 Ku 4 m u3 s t u5 y7 y1 y0;exact FQ.f3 Ya 1 d j l y0;exact FQ.f4 K17 1 d h.bi j l y9;exact q0 Kl 1 ζ x o h.bi u0 ut ay m u3 s j l v6 v4 u5;exact q0 Kl 2 ζ x o h.bi u0 ut ay m s t j l v6 u9 v4;rcases step53 r 50 with v4|v4;exact r0 K19 1 d ya hg m u3 j l u9 v4;exact q0 Kl 3 ζ x o h.bi u0 ut m s t j v6 u8 v1 u9 v4;rcases step53 k 54 with u9|u9;exact r0 K19 2 d m u3 s t j l v1 u9;rcases step53 p 74 with v4|v4;rcases step53 a 15 with u5|u5;exact q0 Kl 4 ζ x d h.bi u0 ut ay m u3 s j v6 u9 v4 u5;exact f0 Ku 5 d hg m u3 j l u8 u5;rcases step53 b 0 with u5|u5;exact q0 Kl 5 ζ x o u0 ut ay hg m u3 j u8 v1 u9 v4 u5;exact FQ.f4 K17 1 d h.bi j l u5;exact q0 Kl 6 ζ x o h.bi u0 ut ay m s t j l v6 v3 u8;rcases step53 w 93 with u8|u8;exact q0 Kl 7 ζ x o h.bi u0 ut ya hg m t j l v6 v3 u8;exact f0 Ku 6 d m u3 s j l u7 u8;rcases step53 b 0 with v3|v3;rcases step53 p 52 with u8|u8;rcases step53 e 0 with v1|v1;exact FQ.f3 Ya 0 o j l v1;rcases step53 i 0 with u9|u9;exact r0 K19 3 y5 m u3 s t u7 u8 v1 u9;exact FQ.f3 Ya 1 d j l u9;rcases step53 e 0 with v1|v1;exact FQ.f3 Ya 0 o j l v1;exact q0 Kl 8 ζ x u0 y5 ut ay m u3 s t j u7 v3 u8 v1;exact FQ.f4 K17 1 d h.bi j l v3
      ·exact q0 Kl 9 ζ x v9 h.bi u0 ut ay ie lm m u3 s t j u4
      ·exact q0 Kl 9 ζ x v9 h.bi u0 ut ay ie lm m u3 s t j u4
     ·exact q0 Kl 10 ζ x o h.bi u0 y5 yn ie m u1 s t j w3 w4
   ·exact q0 Kl 11 ζ v9 o v7 h.bi h.so v8 u0 av yn ie lm m s y4
   ·exact q0 Kl 12 ζ v9 o v7 h.bi h.so v8 u0 av yn ie lm m s y4
   ·exact q0 Kl 13 ζ v9 o u2 h.bi h.so v8 u0 ut yn cm lm m high.w2 y4
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x267y2r7

section ProofsLocalPay71PriceProofE6463x177y0r3
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C1h:List FQ.C:=[⟨[Xhw,X4cf,X4cg],[1,1,1]⟩]
private theorem K1v:FQ.allOk 2 C1h=true:=by decide +kernel
@[reducible] private noncomputable def C1i:List FQ.C:=[⟨[Xw,Xe7,Xps,X8n,Xak],[3,2,1,1,2]⟩,⟨[X1,Xuz,Xi,X4ch,X4ci],[2,1,1,3,3]⟩]
private theorem Kz:FQ.allOk 4 C1i=true:=by decide +kernel
@[reducible] private noncomputable def C1j:List FQ.C:=[⟨[Xw,X1ni,X1nj,X1nk,X1wh],[1,2,2,1,1]⟩,⟨[X6p,X2i2,X11i,X4cj,X4ck,X4cl],[2,1,4,2,2,4]⟩,⟨[X6p,X2i2,X11i,X3a0,X3a1,X3a2],[2,1,4,2,2,4]⟩]
private theorem K1a:FQ.allOk 5 C1j=true:=by decide +kernel
@[reducible] private noncomputable def C1k:List FQ.C:=[⟨[X6p,Xsg,X3ao,X11i,X2il,X3a5,Xj8,Xo],[-2,4,9,12,18,2,8,20]⟩]
private theorem K1w:FQ.allOk 7 C1k=true:=by decide +kernel
@[reducible] private noncomputable def C1l:List FQ.C:=[⟨[X1,X1y,X5,X1f,X3k,X9g,X40,X4cm,X345],[7,3,3,1,1,6,-3,1,5]⟩,⟨[Xw,Xgc,Xhp,Xuh,Xw8,Xx9,X4b,X4cn,X4co],[11,10,12,-10,2,5,5,10,18]⟩,⟨[Xw,X8g,Xfj,X3ap,Xvm,X1rm,X4b,X4cp,X4cq],[22,-2,4,9,12,10,10,2,18]⟩,⟨[Xw,Xgc,Xhp,Xuh,Xw8,Xx9,X4b,X4cr,X4cs],[29,10,12,-10,2,5,5,10,18]⟩,⟨[Xw,Xgc,Xhp,Xuh,Xw8,Xx9,X4b,X4ct,X4cu],[11,10,12,-10,2,5,5,10,18]⟩,⟨[Xw,X8g,Xfj,X3ap,Xvm,X1rm,X4b,Xsr,X2il],[22,-2,4,9,12,10,10,2,18]⟩]
private theorem Kx:FQ.allOk 8 C1l=true:=by decide +kernel
@[reducible] private noncomputable def C1m:List FQ.C:=[⟨[X1,Xi3,Xn6,X29l,Xkt,X13k,X82,X2an,X3aq,X4cv],[8,6,6,3,12,4,4,6,6,12]⟩,⟨[X6p,Xsg,X3ao,X11i,X26p,X4b,X2im,X2an,X4cw,Xo],[-30,120,255,420,40,100,3,390,6,526]⟩,⟨[Xw,Xgc,Xn6,Xvc,X271,Xkt,X1rl,X82,X4cx,X4cy],[22,2,-2,4,9,12,10,10,2,18]⟩,⟨[X1,Xi3,Xn6,X29l,Xkt,X13k,X82,X2il,X3a7,X4cz],[8,6,6,3,12,4,4,6,6,12]⟩,⟨[Xw,Xnj,Xbq,X4d0,X4d1,X2h,X4d2,X4d3,X4d4,X4d5],[13,20,-10,20,1,21,1,30,2,70]⟩]
private theorem K1b:FQ.allOk 9 C1m=true:=by decide +kernel
@[reducible] private noncomputable def C1n:List FQ.C:=[⟨[X15r,X3,X1,X5,X6,Xe,X4,Xk,X1z,X20,Xf,Xi8,X2e,X2d],[4,6428464304,8506748622,26450914120,4771436082,421015582,558269384,421013988,797,425504467,33317114160,425504467,-14295334660,34374142396]⟩,⟨[X15r,X3,X1,X5,X6,X4,X8,Xk,X1z,Xf,X4i,X2e,X4b],[1,qB7,2339439389,6612728530,qK3,qF6,qD3,qE3,qE8,8329278540,210507791,-3573833665,318006129]⟩,⟨[X15r,X3,X5,Xe,X4,X8,Xk,X20,Xl,Xf,X4i,Xp7,X92,Xvi],[1,qB7,22013108303,qK3,qF6,qD3,qE3,qE8,3573833665,10562341613,1294491940,qE8,6999756157,5806896738]⟩,⟨[X15r,X3,X1,X5,X6,Xe,X4,X8,Xk,X20,Xf,X2e,Xp7,X9y],[2,3214232152,4572503259,13438208098,2279341725,316884107,279134692,17187071198,210506994,212752632,16552179967,-7147667330,212752632,106377113]⟩,⟨[X15r,X3,X1,X7,Xe,X4,X8,Xk,X20,Xi8,X2e,Xe8,X1d2,X9y],[1,qB7,2524639447,1318598117,2616711033,qF6,qD3,qE3,qE8,901283045,2243987339,794906729,5817821004,8329278540]⟩,⟨[X15r,X3,X1,X6,Xe,X4,X8,Xk,X20,Xl,Xi8,X2e,Xlu,X3an],[1,qB7,10885103198,763721518,534391398,qF6,qD3,qE3,3627309133,8329278540,3627309133,-2715558660,3520932817,7471003535]⟩,⟨[X15r,X3,Xc,X1,X5,X7,Xe,X4,X8,Xk,Xeh,X2e,Xe8,Xgw],[5,8035580380,41646392700,8693956807,17256094504,10907014211,17397578791,697836730,42967677995,526267485,7903774073,23777224375,7903774073,8435655653]⟩,⟨[X15r,X3,Xc,X1,X5,X6,Xe,X4,X8,Xk,Xf,X2e,Xgw],[1,qB7,425504467,2339439389,6612728530,980106787,318006129,qF6,qD3,qE3,7903774073,-3148329198,qE8]⟩,⟨[X15r,X3,X5,X6,X4,X8,Xk,X20,Xf,Xi8,X2e,Xe8,Xwh,Xlu],[134,215353554184,793471025652,173947130744,11458322488,1151533770266,14103968598,57524920023,1098014069670,103842218707,-315910418900,336065373724,3621850938,43270493679]⟩,⟨[X15r,X3,Xc,X1,X5,X7,Xe,X4,X8,Xk,Xeh,Xf,Xe8,Xgw],[5,8035580380,17869168325,13449401682,26766984254,1396124461,7886689041,697836730,42967677995,526267485,3148329198,23777224375,3148329198,3680210778]⟩,⟨[X15r,X3,Xc,X5,X7,Xe,X8,Xk,X20,Xl,Xf,X2e,Xe8,Xvk],[1,qB7,39712748,9819656586,202814041,1500926957,qD3,qE3,qE8,1598501964,6342145463,1204646332,4778480794,69783673]⟩,⟨[X15r,X3,X9,X5,Xd,X6,Xe,X8,X8j,Xk,X20,Xf,Xi8,X2i7],[1,qB7,697837527,12441380495,3595574429,913724727,384388189,qD3,qF6,qE3,qE8,8887548721,245943662,2066051923]⟩,⟨[X15r,X3,Xc,X1,X5,X7,Xe,X4,X8,Xk,X1z,X2i,X2i8],[6,9642696456,49975671240,4109728910,8061274888,9926907424,17715584920,837404076,51561213594,631520982,638257896,15807548146,14266334625]⟩]
private theorem K5:FQ.allOk 13 C1n=true:=by decide +kernel
@[reducible] private noncomputable def C1o:List FQ.C:=[⟨[Xpk,X3,X9,X1,Xg,X7,Xe,X4,X8,Xk,X1z,Xe2,Xh,X16],[1,qB7,1605282190,6217707396,1574164599,594057812,1892170728,qF6,qD3,qE3,qE8,200,2898161220,3181280276]⟩,⟨[Xpk,X5,X7,Xe,X4,Xk,X2,X1z,Xuj,Xe2,X9a,X1p,Xt5,X1yb,X347],[3,10669729796,11602546064,5538246284,418702038,51876974085,qF5,319128948,qN3,14779987356,4979319264,-4979319264,4841053364,18489649494,18094558127]⟩,⟨[Xpk,X9,X1,X5,X7,Xe,X4,X8,Xk,X20,Xuj,X1p,Xt5,X1sr,X1en],[1,8477298331,4123104314,272134964,1386631858,2684744774,qF6,qD3,qE3,803558138,qB7,803558138,792574046,3973854921,697181822]⟩,⟨[Xpk,X9,X1,X5,X7,Xe,X4,X8,Xk,Xuj,Xe2,Xt5,X1sr,Xgu],[3,21414104303,9958638528,4030637444,4963453712,8857792460,418702038,qF5,qJ6,qN3,4821348828,3181280276,7903774073,319128948]⟩,⟨[Xpk,X3,X9,X1,X6,Xk,X20,Xh,X64,X1p,X6f,Xem,Xg4,X2d,Xsz],[1,qB7,710618385,4918449678,qK3,1500926957,qE8,10466844132,2974328463,9727198435,1500926957,4683517648,13560790646,6081323371,qF6]⟩,⟨[Xpk,X3,X1,X6,X8,Xk,X1z,X20,Xh,X1p,Xu,Xem,Xg4,Xkc,Xp8],[15,24106741140,85831694405,19471693740,qO5,1578802455,1136234223,459410517,4686150472,73792462145,38079127877,49317662820,147584921290,62865500678,1046755095]⟩,⟨[Xpk,X3,X1,X6,X8,Xk,X1z,X64,X1p,Xem,Xg4,X34,X10w,Xi,Xt4],[18,28928089368,43227385975,23366032488,154683640782,1894562946,1914773688,73127838273,234806631120,59181195384,177101905548,34648525031,1256106114,248173841687,27984177441]⟩,⟨[Xpk,X3,X1,X6,X8,Xk,X20,X1p,Xem,Xg4,X34,Xi,Xry,Xll,Xvl],[9,14464044684,58177612124,11683016244,77341820391,947281473,957386844,44275477287,29590597692,88550952774,53888181652,87523001707,23529217260,60566777133,628053057]⟩,⟨[Xpk,X3,X1,X6,X8,Xk,X20,X1p,X6f,Xem,Xg4,X34,Xi,Xax,X4d6],[27,43392134052,52653105917,35049048732,232025461173,2841844419,2872160532,-13429244685,73127838273,88771793076,265652858322,64160760592,384448735576,1884159171,2540186493]⟩,⟨[Xpk,X3,X6,X8,Xk,X20,X1p,X6f,Xem,Xg4,X34,Xi,Xax,X3ar,X4d7],[44,70713107344,57116968304,378115566356,4631153868,4680557904,-33585385246,142572672408,197318250189,503119910340,120159196792,642109970840,3070481612,105306211834,7561127030]⟩,⟨[Xpk,X3,X1,X6,X8,Xk,X20,X1p,X6f,Xg4,X34,Xi,Xax,X3as,X2in],[15,24106741140,85704572438,19471693740,qO5,1578802455,1595644740,-8871906210,21181754634,66983203116,15259234999,193196998879,1046755095,22267251621,98635325640]⟩,⟨[Xpk,X3,X1,X6,X8,Xk,X20,X1p,X6f,Xg4,Xi,Xax,X4d8,X3at,X2in],[7,11249812532,10494279473,9086790412,60154749193,736774479,744634212,-19399457897,12936665829,12947746122,83037623144,488485711,37858007088,15259234999,46029818632]⟩,⟨[Xpk,X3,X8,Xk,X20,X1p,X6f,Xem,Xg4,X34,Xi,X4d9,X4da,X4db,X2m],[9,14464044684,77341820391,947281473,957386844,957386844,45328395734,90969153239,183228354824,58522965473,152724562661,147879233374,44381114261,1256106114,11683016244]⟩,⟨[Xpk,X3,X1,X6,X8,Xk,X20,X1p,X6f,Xg4,X34,Xi,Xax,X3a8,X3au],[3,qN3,21924250021,3894338748,qF5,qJ6,2793268017,699757827,3741523113,16365607506,4206445232,39793998008,209351019,2474139069,19727065128]⟩,⟨[Xpk,X3,X1,X6,X8,Xk,Xeh,X1p,X6f,Xg4,Xi,Xax,X3a9,X2ia,X3au],[7,11249812532,10494279473,9086790412,60154749193,736774479,14514600787,-19399457897,12936665829,12947746122,83037623144,488485711,37858007088,15259234999,46029818632]⟩,⟨[Xpk,X3,X1,X6,X8,Xk,X20,X1p,X6f,Xg4,X34,Xi,Xax,X4dc,X11h],[15,24106741140,85704572438,19471693740,qO5,1578802455,1595644740,-8871906210,21181754634,66983203116,15259234999,193196998879,1046755095,22267251621,98635325640]⟩]
private theorem Kh:FQ.allOk 14 C1o=true:=by decide +kernel
@[reducible] private noncomputable def C1p:List FQ.C:=[⟨[Xpk,X3,X1,X6,X8,Xk,X20,X1p,Xem,Xg4,X34,Xi,Xax,X4dd,X4de],[3,qN3,84395060284,3894338748,qF5,qJ6,41227948710,39134438520,9863532564,78268876440,26088042581,61675595357,209351019,40908819762,73127838273]⟩,⟨[Xpk,X3,X1,X6,X8,Xk,X1p,Xem,Xg4,Xi,Xax,X1h3,X2ic,X4df,X4dg],[1,qB7,10739658374,qK3,qD3,qE3,13044812840,3287844188,26089625480,11862517592,69783673,1712096490,13742649570,qE8,26088042581]⟩,⟨[Xpk,X3,Xc,X6,X8,Xk,X20,X1p,X6f,Xg4,Xi,Xax,X1h3,X11h,X2ib],[20,32142321520,81527157974,25962258320,171870711980,2105069940,2127526320,-34823417630,42038865122,98508621228,283238770540,3695094395,107869980618,223490604920,4598841870]⟩,⟨[Xpk,X3,X1,X6,X8,Xk,X20,Xe2,X1p,X6f,Xi,X1h3,X2ie,X11h,X2id],[7,11249812532,4492883595,9086790412,60154749193,736774479,744634212,14965723078,-36147539417,14332339289,73267908924,60188782448,36892173629,26490390192,976971422]⟩,⟨[Xpk,X3,X1,X6,X8,Xk,X20,X1p,Xem,Xg4,X34,Xi,Xax,X1um,X4dh],[3,qN3,84395060284,3894338748,qF5,qJ6,41227948710,39134438520,9863532564,78268876440,26088042581,61675595357,209351019,73127838273,40908819762]⟩,⟨[Xpk,X3,X8,X8j,Xk,X1p,X6f,Xem,Xg4,X34,Xi,X2io,X3av,X3aw,X2m],[19,30535205444,163277176381,2651779574,1999816443,2651779574,52430059132,46558362128,215023791876,56493014185,255363052693,2021150004,64682663606,23598280073,24664145404]⟩,⟨[Xpk,X3,X6,X8,X8j,Xk,X20,X1p,X6f,Xem,Xg4,X34,Xi,X4di,X3ax],[287,461242313812,372558406892,2466344716913,64203769817,30207753639,30530002692,94733772509,643579580263,799868078204,2763785808670,1042938492001,4046922757885,24147941515,484964286990]⟩,⟨[Xpk,X3,X1,X6,X8,Xk,Xeh,Xe2,X1p,Xem,X34,Xi,Xax,X2io,X4dj],[1,qB7,11881056034,qK3,qD3,qE3,10633296521,22662266702,-11331133251,3287844188,570698830,12433216422,69783673,10739672837,24375946091]⟩,⟨[Xpk,X3,X6,X8,Xk,X6f,Xem,Xg4,X34,Xi,X2io,X3ay,X3av,X3aw],[19,30535205444,24664145404,163277176381,1999816443,58724136642,35951243832,234896542768,43457697265,242327735773,2021150004,2651779574,125322626470,72640606279]⟩,⟨[Xpk,X3,X1,X6,X8,Xk,X20,X1p,X6f,Xem,Xg4,X34,Xi,X3ay,X3ax],[15,24106741140,128407539634,19471693740,qO5,1578802455,1595644740,1595644740,26254248432,28382560920,108208280208,48245197997,205247859977,2093510190,24675445977]⟩,⟨[Xpk,X3,X9,X1,X6,X8,Xk,X20,Xh,X64,X1p,X6f,Xem,Xg4,Xqp],[1,qB7,5595475495,1987535412,qK3,qD3,qE3,qE8,10466844132,2974328463,9727198435,1500926957,4683517648,13560790646,qF6]⟩,⟨[Xpk,X9,X1,X7,Xe,X4,X8,Xk,X1z,X64,X9a,X1p,Xu,X1f1,Xke],[3,17666318789,7409765646,3056609877,4402075743,418702038,qF5,qJ6,319128948,2881552118,1274436441,7370219913,2173620915,-1607117474,-4821348228]⟩,⟨[Xpk,X9,X1,X7,Xe,X4,X8,Xk,X1z,X64,X9a,X1p,Xu,Xoz,Xfk],[3,17666318789,7409765646,3056609877,4402075743,418702038,qF5,qJ6,319128948,2881552118,1274436441,7370219913,2173620915,-1398,qB7]⟩,⟨[Xpk,X9,X1,X5,X7,Xe,X4,X8,Xk,X1z,Xuj,X64,X1p,Xu,Xfm],[3,15117445907,9958638528,10195491528,1782173436,5676512184,418702038,qF5,qJ6,319128948,3214230754,1607115677,4821347031,4722493797,1607117474]⟩]
private theorem Km:FQ.allOk 14 C1p=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x177y0r3:EvenRules53 256 ⟨12177338636,10879225720,-10466844132,3784341456,4755444875,-8329278540,-5073451004,106376316,1607116076,12832721950,139567346,8380782967,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.pay.pole.1
  have x:=h.pay.pos
  have y:=h.q.hi
  have d:=h.q.hv.1
  have u2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with j|j|j;rcases h.zeros60 with ⟨u0,m⟩|⟨u0,m⟩|⟨u0,m,u1,u3⟩|⟨u0,m,u1,u3⟩|⟨u0,m,u1,u3⟩|⟨u0,m,u1,u3⟩|⟨u0,m,u1,u3⟩;exact j0 K5 0 ζ n y d h.bi h.so x un yn ay erz az j u0;rcases step53 w 0 with l|l;exact j0 K5 1 ζ n y d h.bi x s un yn erz kz j l;rcases splitGap53 h.q.hp (by decide) 0 with t|t;exact j0 K5 2 ζ n d h.so x s un ay ez erz kz m l t;exact j0 K5 3 ζ n y d h.bi h.so x s un ay erz j m t;rcases splitGap53 (remAeps73 a) (by decide) 1 with l|l;rcases step53 r 2 with t|t;rcases splitGap53 h.q.hp (by decide) 0 with o|o;exact FQ.f5 K1a 0 u2 j m u1 o;exact j0 K5 4 ζ n y h.b0 h.so x s un ay az j m t o;exact j0 K5 5 ζ n y h.bi h.so x s un ay ez az j l t;exact j0 K5 6 ζ n u2 y d h.b0 h.so x s un ya j m l;rcases splitGap53 (remAeps73 a) (by decide) 1 with l|l;rcases step53 r 2 with t|t;rcases splitGap53 h.q.hp (by decide) 0 with o|o;exact FQ.f5 K1a 0 u2 j m u1 o;exact j0 K5 4 ζ n y h.b0 h.so x s un ay az j m t o;exact j0 K5 5 ζ n y h.bi h.so x s un ay ez az j l t;exact j0 K5 7 ζ n u2 y d h.bi h.so x s un erz j l;rcases splitGap53 (remAeps73 a) (by decide) 1 with l|l;rcases step53 r 2 with t|t;rcases splitGap53 h.q.hp (by decide) 0 with o|o;exact FQ.f5 K1a 0 u2 j m u1 o;exact j0 K5 4 ζ n y h.b0 h.so x s un ay az j m t o;exact j0 K5 5 ζ n y h.bi h.so x s un ay ez az j l t;exact j0 K5 7 ζ n u2 y d h.bi h.so x s un erz j l;rcases splitGap53 (remAeps73 a) (by decide) 1 with l|l;exact j0 K5 8 ζ n d h.bi x s un ay erz az j m u3 l;exact j0 K5 9 ζ n u2 y d h.b0 h.so x s un ya erz m l;exact j0 K5 10 ζ n u2 d h.b0 h.so s un ay ez erz j m u3;exact j0 K5 11 ζ n h.q.he.1 d h.q.hv.2 h.bi h.so s h.pay.floor un ay erz az j;exact j0 K5 12 ζ n u2 y d h.b0 h.so x s un yn kwz j
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact LB fun ζ=>q0 Kh 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have t:=h.q.hi
  have x:=h.pay.pole.1
  have y:=high.w5
  have o:=h.q.hc
  have u5:=h.q.he.2
  have v0:=h.q.hp
  have v7:=h.q.he.1
  have y1:=h.pay.pos
  have y3:=h.q.hv.1
  have y4:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases splitMultiple53 hb0 (by decide) 2 with s|s
  ·rcases splitGap53 v0 (by decide) 102 with l|l;rcases step53 r 204 with u3|u3;exact r0 Kx 0 y3 h.q.hv.2 h.q.ha h.b0 h.so hg m s u3;exact q0 Kh 1 ζ y3 h.b0 h.so y1 un ut yn cm hg la m s l u3;rcases splitGap53 (remAeps73 a) (by decide) 0 with u3|u3;exact q0 Kh 2 ζ v7 t y3 h.b0 h.so y1 x un ay cm m s l u3;exact q0 Kh 3 ζ v7 t y3 h.b0 h.so y1 x un cm hg s l u3
  ·rcases h.bucket hg with l|⟨l,v9⟩|⟨l,v9⟩|⟨l,v9⟩
   ·rcases h.mains60 high.toHigh53 with ⟨u3,n⟩|⟨u3,n,y2,v5⟩|⟨u3,n,y2,v5⟩|⟨u3,n,y2,v5,w0⟩|⟨u3,n,y2,v5,w0⟩
    ·exact q0 Kh 4 ζ o v7 t h.bi un ay ie lm m y s l u3 n
    ·exact q0 Kh 5 ζ o t h.bi x un yn ay ie m y4 s l n v5
    ·rcases h.vCases with j|⟨j,w1,w3,w4,w6,w7⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨y0,y5⟩|y0|⟨y0,y5,y9,u0⟩|⟨y0,y5,y9,u0⟩
      ·exact FQ.f1 Ym 0 u3 y0
      ·exact q0 Kh 6 ζ o t h.bi x un yn lm m s l n v5 j y0
      ·exact q0 Kh 7 ζ o t h.bi x un ay m s l n j y5 y9 u0
      ·rcases splitGap53 v0 (by decide) 104 with v8|v8
       ·rcases step53 a 68 with u8|u8;rcases splitGap53 (remAeps73 a) (by decide) 33 with u2|u2;rcases splitGap53 v0 (by decide) 103 with d|d;rcases step53 k 220 with u6|u6;rcases step53 a 61 with v1|v1;rcases step53 r 204 with v6|v6;rcases splitGap53 (remAeps73 a) (by decide) 29 with v2|v2;rcases splitGap53 v0 (by decide) 101 with v3|v3;rcases splitGap53 (remAeps73 a) (by decide) 28 with u1|u1;rcases step53 k 219 with u9|u9;rcases splitGap53 v0 (by decide) 99 with y6|y6;rcases step53 a 50 with v4|v4;rcases splitGap53 (remAeps73 a) (by decide) 24 with u4|u4;rcases splitGap53 v0 (by decide) 98 with u7|u7;rcases step53 k 218 with y7|y7;rcases step53 a 43 with y8|y8;exact q0 Kh 8 ζ o t h.bi x un ay m y s l n j u0 y8;exact q0 Kh 9 ζ o h.bi x un ay m y s l n j u0 y7 y8;exact q0 Kh 10 ζ o t h.bi x un ay m y l n j u0 u7 y7;exact t0 K1b 0 t ay m s l n j u9 u4 u7;rcases step53 r 198 with u7|u7;exact r0 Kx 1 u5 ya hg m y n j u4 u7;exact FQ.f5 K1a 1 m s l u9 v4 u7;rcases step53 k 218 with u4|u4;exact r0 Kx 2 u5 m y s l n j v4 u4;exact q0 Kh 11 ζ o t h.bi x un ay m y l j u0 y6 v4 u4;rcases step53 p 418 with v4|v4;rcases step53 b 0 with u4|u4;rcases step53 i 0 with u7|u7;exact t0 K1b 1 m y s l n j u0 u9 v4 u7;exact FQ.f3 Y2d 0 u5 n j u7;exact FQ.f4 Kz 0 u5 h.bi n j u4;rcases step53 b 0 with u4|u4;exact q0 Kh 12 ζ o x un ay m y s l n j u9 y6 v4 u4;exact FQ.f4 Kz 0 u5 h.bi n j u4;exact q0 Kh 13 ζ o t h.bi x un ay m y l n j u0 u1 u9;rcases step53 k 219 with u9|u9;exact t0 K1b 2 u5 ya m y s l n j u1 u9;exact q0 Kh 14 ζ o t h.bi x un ya m y l j u0 v3 u1 u9;exact t0 K1b 3 t ay m s l n j u6 v2 v3;rcases step53 p 391 with v3|v3;rcases splitGap53 v0 (by decide) 101 with u1|u1;exact r0 Kx 3 u5 ya hg m y n j v2 u1;exact FQ.f4 Kz 1 t n j v6 u1;rcases splitGap53 v0 (by decide) 101 with u1|u1;exact r0 Kx 3 u5 ya hg m y n j v2 u1;exact FQ.f4 Kz 1 t n j v6 u1;exact FQ.f5 K1a 2 m s l u6 v1 v6;rcases splitGap53 (remAeps73 a) (by decide) 30 with v6|v6;exact FQ.f2 K1v 0 ay v1 v6;rcases step53 e 0 with v2|v2;exact FQ.f3 Y2d 1 t n j v2;rcases step53 b 0 with v3|v3;rcases step53 i 0 with u1|u1;exact f0 K1w 0 m y s l u6 v1 v2 u1;exact FQ.f3 Y2d 0 u5 n j u1;exact FQ.f4 Kz 0 u5 h.bi n j v3;exact q0 Kh 15 ζ o t h.bi x un ay m y l n j u0 d u6;exact q0 Km 0 ζ o t h.bi x un ay m s l n j u0 u2 d;rcases step53 r 208 with d|d;exact r0 Kx 4 u5 ya hg m y n j u2 d;exact q0 Km 1 ζ o t h.bi x un m s l j u0 v8 u8 u2 d;rcases step53 k 220 with u2|u2;exact r0 Kx 5 u5 m y s l n j u8 u2;rcases step53 p 324 with d|d;exact q0 Km 2 ζ o u5 h.bi x un ay m y l j u0 v8 u2 d;exact q0 Km 3 ζ o t h.bi x un ay hg m y j v8 u8 u2 d
       ·rcases splitGap53 (remAeps73 a) (by decide) 35 with u8|u8;exact q0 Km 4 ζ o t h.bi x un ay m s l n j u0 v8 u8;rcases step53 p 314 with u2|u2;rcases step53 w 373 with d|d;exact t0 K1b 4 u5 hg m s n j u0 v8 u2 d;rcases splitGap53 v0 (by decide) 105 with u6|u6;rcases step53 b 0 with v1|v1;exact q0 Km 5 ζ o x h.pay.floor un m y s l n j u8 d u6 v1;exact FQ.f4 Kz 0 u5 h.bi n j v1;exact q0 Km 6 ζ o h.bi x h.pay.floor un ay m y s l n j u2 u6;rcases step53 w 373 with d|d;exact q0 Km 7 ζ o t h.bi x un ya hg m s n j u0 u8 d;rcases splitGap53 v0 (by decide) 105 with u6|u6;exact q0 Km 8 ζ o h.bi x un y s l n j u8 u2 d u6;exact q0 Km 9 ζ o t h.bi x un ay m y s l n j u2 u6
     ·exact g0 Yo 0 u5 t y4 y2 j w1
    ·exact q0 Km 10 ζ o v7 t h.bi x un ay ie lm m y s l v5
    ·exact q0 Km 10 ζ o v7 t h.bi x un ay ie lm m y s l v5
   ·exact q0 Km 11 ζ v7 t h.b0 h.so y1 x un yn lm la m y4 l v9
   ·exact q0 Km 12 ζ v7 t h.b0 h.so y1 x un yn lm la m y4 l v9
   ·exact q0 Km 13 ζ v7 t y3 h.b0 h.so y1 x un yn cm lm m y4 v9
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x177y0r3

section ProofsLocalPay71PriceProofE6463x268p0r0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C1q:List FQ.C:=[⟨[Xw,Xe7,X8n,Xps,Xak],[3,2,1,1,2]⟩,⟨[X1,X2m,X1fa,X3aj,X2ik],[2,1,1,3,3]⟩]
private theorem K1l:FQ.allOk 4 C1q=true:=by decide +kernel
@[reducible] private noncomputable def C1r:List FQ.C:=[⟨[Xw,X1ni,X1nj,X1nk,X1wh],[1,2,2,1,1]⟩,⟨[X1,X1y,X5,Xnk,X3az,X2ap],[7,3,1,1,1,2]⟩,⟨[Xw,X15q,Xxi,Xeo,X4dk,X3b0],[2,1,4,5,4,5]⟩]
private theorem K1c:FQ.allOk 5 C1r=true:=by decide +kernel
@[reducible] private noncomputable def C1s:List FQ.C:=[⟨[X1,X1y,X1sf,Xrx,X15w,X1ag,X1sg,X1ah],[6,4,2,2,2,3,3,3]⟩,⟨[Xw,Xqn,Xne,Xvg,Xvh,Xwc,X1j,X60],[3,1,2,-1,1,3,-5,-1]⟩,⟨[X1,X8g,X297,Xxi,X2h,X1sh,X1xy,Xlj],[8,3,9,6,4,1,3,6]⟩,⟨[Xw,Xgc,Xne,Xuh,Xw8,X2h,X4dl,X4dm],[7,5,6,-5,1,5,5,9]⟩,⟨[X19j,Xup,X4dn,X2h,X272,Xeo,X4do,X391],[2,8,5,2,2,6,2,10]⟩]
private theorem K10:FQ.allOk 7 C1s=true:=by decide +kernel
@[reducible] private noncomputable def C1t:List FQ.C:=[⟨[X1,X1y,X5,Xnk,X12o,X1kt,X4dp,X3az,Xc],[7,3,1,1,2,4,1,5,2]⟩]
private theorem K1x:FQ.allOk 8 C1t=true:=by decide +kernel
@[reducible] private noncomputable def C1u:List FQ.C:=[⟨[Xw,X7,X22,X1f,Xg,Xd6,X182,Xhl,X1sj,X1ng],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[Xw,X7,X5,X1f,X183,Xwd,Xwe,X1ng,X1nh,X4b],[4,4,2,2,6,1,-3,1,5,4]⟩,⟨[Xw,X7,X22,X1f,Xg,Xd6,X182,Xhl,X1nh,X2lr],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[Xw,X7,X22,X1f,X4f,Xkd,Xmf,X4dq,X10v,X1nh],[5,7,3,1,1,6,-3,1,3,5]⟩,⟨[Xp5,X4dr,X4ds,X1wq,X4dt,X82,X4du,Xeo,X29k,X4dv],[9,3,18,60,45,13,13,73,9,90]⟩,⟨[Xw,X8g,Xfj,Xxi,X2h,X10n,Xo,X1m4,X4dw,X4dx],[62,-10,6,4,20,1,32,34,40,2]⟩]
private theorem K11:FQ.allOk 9 C1u=true:=by decide +kernel
@[reducible] private noncomputable def C1v:List FQ.C:=[⟨[X11v,X3,X1,X5,X6,Xe,X4,X1z,X20,Xm,Xf,Xi8,X2e,X2d],[2,qA1,1782021117,25450583900,2698639211,401,qD6,301,1397028261,201,32725287947,1397028261,-16144915258,2794057524]⟩,⟨[X11v,X3,X1,X5,X6,Xe,X4,X8,Xk,X1z,Xm,X2e,X4b],[2,qA1,37301365586,25450583900,2698639211,401,qD6,2794057524,65450575894,qA5,32725288148,-16144915258,35519344469]⟩,⟨[X11v,X3,X5,Xe,X4,X8,X2,X20,Xl,Xf,X4i,Xp7,X92,Xvi],[2,qA1,83037484550,qE1,qD6,qA7,201,qA5,16144915258,35904337024,12144665398,qA5,22022604148,19323964134]⟩,⟨[X11v,X3,Xc,X1,X5,Xe,X4,X8,X2,X20,Xf,X2e,Xp7,X9y],[2,qA1,4000249860,5877688890,22847360996,qE1,qD6,qA7,201,qA5,26026398274,-12144665398,qA5,2698640014]⟩,⟨[X11v,X3,X1,X7,Xe,X4,X8,X2,X20,Xl,Xi8,X2e,X9y,Xlu],[12,36141426456,106883946760,23808157130,39999994802,2513122884,16764343938,1206,46558044813,79999984792,46558044813,-16869506756,116351744096,38175873441]⟩,⟨[X11v,X3,Xc,X1,X5,X7,Xe,X4,X8,X2,X2e,X9y,Xgw],[6,qL4,71038688938,13441980984,22077400688,27423426836,35519345672,1256561442,qN4,603,22603943164,27137175506,4191085686]⟩,⟨[X11v,X3,X1,X6,Xe,X4,X8,X2,X20,Xf,Xi8,X2e,X9y,Xlu],[4,12047142152,3564042234,5397278422,802,837707628,5588114646,402,15519348271,39999992396,15519348271,-32289830516,25450583900,12725291147]⟩,⟨[X11v,X3,Xc,X1,X5,X7,Xe,X4,X8,X2,Xf,X2e,Xgw],[2,qA1,5588112642,4480660328,25450583900,95417110,2794056722,qD6,qA7,201,27137175506,-10556802616,qA5]⟩,⟨[X11v,X3,Xc,X5,X6,X8,X2,X20,Xl,Xf,Xe8,Xmv,Xwh,X1bl],[2,qA1,1103823225,20114219729,qE1,qA7,201,qA5,1034447047,29539883341,24521992340,4582434171,qB8,8770971909]⟩,⟨[X11v,X3,X5,X7,Xe,X4,X8,X2,X20,Xl,X2e,Xmv,Xlu,X1vk],[2,qA1,89692353012,21543125104,24241764716,qD6,qA7,201,31516480964,32725288148,32338613372,15758240482,30119452402,68722429440]⟩,⟨[X11v,X3,Xc,X1,X5,X7,Xe,X4,X8,X2,Xeh,Xf,Xe8,Xgw],[10,30117855380,80724576290,11846499024,106139314268,21590690782,35083888842,2094269070,13970286615,1005,10556802616,82901864450,10556802616,17541945426]⟩,⟨[X11v,X3,X5,X7,Xe,X4,X8,X2,X20,Xl,X2e,Xe8,Xmv,X8n],[2,qA1,89692353012,21543125104,24241764716,qD6,qA7,201,qA5,32725288148,40822138008,47086501674,24241765118,38602977038]⟩,⟨[X11v,X3,Xc,X5,X7,Xe,X8,X2,X20,Xl,Xf,Xe8,Xvk,Xn0],[2,qA1,401717965,32988041770,1489898126,4188537738,qA7,201,qA5,6318986478,24957449170,13262854928,qB8,2882061936]⟩,⟨[X11v,X3,X9,X5,X6,Xe,X8,X8j,X2,X20,Xl,Xf,Xi8,X1sn],[2,qA1,17485256736,47543230984,1860932386,837707226,qA7,qD6,201,qA5,15390986060,34400705010,1815882376,8910166060]⟩,⟨[X11v,X3,Xc,X5,X7,Xe,X4,X8,X1w,X1z,Xl,X2i,X1sm],[6,qL4,84480670324,35772593200,27423426434,35519345270,1256561442,8382172572,1206,4191085686,13695194120,27137175104,24870559335]⟩]
private theorem K8:FQ.allOk 13 C1v=true:=by decide +kernel
@[reducible] private noncomputable def C1w:List FQ.C:=[⟨[Xqj,X3,X9,X1,Xg,X7,Xe,X4,X8,X30,X1z,Xkk,X16,Xi],[2,qA1,240,4480660127,5278401107,5373818418,8072458030,qD6,2794057524,201,qA5,400,11301971582,7710161880]⟩,⟨[Xqj,X3,X1,X6,X4,X8,X1z,Xkk,Xh,X186,X1j,X15x,Xel,Xo],[1,qH7,18650683314,1349319806,qB8,qK4,qL7,200,120,11301971582,19999996880,8290186445,9687214806,201]⟩,⟨[Xqj,X3,X1,Xd,X7,Xe,X4,X8,X6z,X1z,X20,Xkk,Xh,X16,Xyh],[1,qH7,21930614961,14411883369,47708555,1397028361,qB8,qK4,67,698514214,67,200,120,8290186445,5278401308]⟩,⟨[Xqj,Xc,X5,Xd,X6,Xk,X1z,X17o,X64,X1p,Xu,Xgh,Xac,X2d,X80],[1,29887282161,92182491867,574977991,1349319806,2094268869,qL7,qH7,458758334,2423409537,27901877719,31393175150,8224767155,559321134,qB8]⟩,⟨[Xqj,X3,X6,X8,X2,X1z,X1p,Xgh,Xhm,Xi,Xac,Xkc,Xll,Xp8,Xdk],[2,qA1,qE1,qA7,201,qA5,22995345511,21857078240,35775559819,25747275853,qL5,6648358294,14252718147,qB8,45990690622]⟩,⟨[Xqj,X3,Xc,X8,X2,X1z,X64,X1p,Xgh,Xi,Xac,X10w,Xdk,X2m,X25],[6,qL4,8465397964,qN4,603,4191085686,50179229162,144254880276,33513399006,132565596420,36782988510,628280721,87792842704,8095918836,31794230928]⟩,⟨[Xqj,X3,Xd,X0,X6,X4,X8,X6z,X1z,Xkk,Xh,X1p,X3b1,X5l,X2lx],[1,qH7,19999996813,16362644408,1349319806,qB8,qK4,67,qL7,32725289150,120,-16362644475,34122317311,38650680127,4036229015]⟩,⟨[Xqj,X3,X5,X7,Xe,X4,Xk,X2,X1z,X20,Xh,X1p,Xdk,Xt3,X1aj],[4,12047142152,105841830597,32580125147,37977404371,837707628,11176229292,5588115048,2022602271,771454853,33932201113,771454853,1542908906,33932200633,43664976622]⟩,⟨[Xqj,X3,X9,X1,X6,X4,X8,X2,X1z,Xkk,Xng,X3b1,X1d3,Xi],[2,qA1,240,37301366388,qE1,qD6,qA7,201,qA5,400,8290186445,2794056722,32725288950,39999994000]⟩,⟨[Xqj,X3,X1,X7,Xe,X4,X8,X1z,Xh,X1p,Xdk,Xt3,X1j,Xr4,Xo],[1,qH7,21832488311,2686909209,4036229015,qB8,qK4,qL7,13941172356,5650985791,11301971382,13941172236,-10086091416,5650985791,201]⟩,⟨[Xqj,X3,X5,X7,Xe,X4,Xk,X20,Xh,X1p,Xdk,Xng,X3b2,X52,X1so],[3,9035356614,20000021840,15952043702,20000003120,628280721,qN4,2095542843,360,2095542843,4191085086,13483051089,20000003723,4191086286,11183470028]⟩,⟨[Xqj,X3,X5,Xd,X7,Xe,X4,X17,X20,Xkk,Xh,X1p,Xng,X2d,Xli],[5,15058927690,38856221177,2366936333,27375718281,34122317311,1047134535,1005,3492571405,27137176506,600,-13568587753,13941172236,6985143810,17061159158]⟩,⟨[Xqj,X3,X5,X7,Xe,X4,X8,X2,X20,Xh,X1p,Xdk,Xgu,Xt3,X1aj],[4,12047142152,105841830597,32580125147,37977404371,837707628,5588114646,402,771454853,33932201113,771454853,1542908906,2022602271,33932200633,43664976622]⟩,⟨[Xqj,X3,X9,X1,X7,Xe,X4,X8,X2,Xkk,Xng,X3b2,Xgu,X1d3],[2,qA1,240,10000010500,7301358888,9999998500,qD6,qA7,201,400,8290186445,7205941778,qA5,12725291950]⟩,⟨[Xqj,X3,Xc,X5,Xd,X7,Xe,X8,X8j,X2,X20,Xkk,X1p,Xng,X15i],[2,qA1,72014320718,83714768360,11714171298,34355655000,37054294612,qA7,qD6,201,qA5,68801410420,-34400705010,27306421326,36216587386]⟩,⟨[Xqj,X3,X9,X6,Xk,X20,X64,X1p,X6f,Xdk,Xac,Xi,X2d,Xsz,X80],[24,72282852912,270522490192,32383675344,50262452856,16764342744,144866352760,476494629864,50262452856,574573655312,197394411720,479999928000,12558953186,61768145,4964477623]⟩]
private theorem Ki:FQ.allOk 14 C1w=true:=by decide +kernel
@[reducible] private noncomputable def C1x:List FQ.C:=[⟨[Xqj,X3,X1,X6,X8,X2,X20,X1p,Xcu,Xdk,Xac,Xi,Xkc,Xll,Xp8],[2,qA1,25713077962,qE1,qA7,201,qA5,23693859792,16014024422,47387719184,qL5,38603814834,18806382994,1396179166,qB8]⟩,⟨[Xqj,X3,X1,X6,X8,X2,X20,X1p,Xcu,Xdk,Xac,Xi,X34,Xll,Xvl],[2,qA1,25713077962,qE1,qA7,201,qA5,23693859792,16014024422,47387719184,qL5,38603814834,18806382994,20202562160,qB8]⟩,⟨[Xqj,X3,X1,X8,X2,X20,X1p,Xcu,Xdk,Xac,Xi,X34,Xax,X2m,Xlu],[6,qL4,280363955122,qN4,603,150537687486,144254880276,267561975966,288509759352,36782988510,213375845702,80810249282,628280721,8095918836,146346601800]⟩,⟨[Xqj,X3,X1,X8,X2,Xeh,Xkk,X1p,Xcu,Xi,Xax,X2m,Xgw,Xlr,X4dy],[2,qA1,39581152186,qA7,201,6109027780,16406594100,-8203296850,8377076040,44188532140,qB8,qE1,7506056342,24521992340,31766264602]⟩,⟨[Xqj,X3,Xc,X1,X8,X2,X20,X1p,Xdk,Xac,Xi,Xax,X2m,X1vy,X2hg],[2,qA1,8377076040,39581152186,qA7,201,50179229162,48084960092,96169919784,qL5,44188532140,qB8,qE1,89187325322,48782200600]⟩,⟨[Xqj,X3,Xc,X1,X8,X2,X20,X1p,X6f,Xdk,Xi,Xax,X2m,X1mf,X15y],[2,qA1,2198026962,15320943926,qA7,201,qA5,-697240508,4852041652,18013685192,44188532140,qB8,qE1,24521992340,3525034226]⟩,⟨[Xqj,X3,X8,X2,X20,X1p,X6f,Xdk,Xac,Xi,X34,Xax,X2m,X25,Xt3],[2,qA1,qA7,201,qA5,-697240508,9756440120,37631279064,qL5,48360254954,4171722814,qB8,qE1,857602786,1379364242]⟩,⟨[Xqj,X3,X9,X6,X8,X2,X20,Xh,X64,X1p,X6f,Xdk,Xac,Xi,Xqp],[6,qL4,25648751260,8095918836,qN4,603,4191085686,85961521758,36216588190,119123657466,12565613214,143643413828,49348602930,34038460242,1256561442]⟩,⟨[Xqj,X3,X1,X6,X8,X8j,X1z,Xh,X1p,Xcu,Xdk,Xac,X1j,Xr4,Xo],[1,qH7,50678731555,1349319806,qK4,qB8,qL7,38520282478,20272795720,38310855451,40545591240,4873936643,-18520285478,20063368813,201]⟩,⟨[Xqj,X9,X1,X5,X7,Xe,X4,X8,X6z,X1z,X64,X1p,Xu,X1ml,Xke],[1,1003928566,2240330097,6701721207,2686909209,4036229015,qB8,qK4,67,qL7,1003928446,3011785271,2639200520,-1003928980,-3011785538]⟩,⟨[Xqj,X9,X1,X5,X7,Xe,X4,X8,X6z,X1z,X64,X1p,Xu,X18x,Xfk],[3,3011785698,6720990291,20105163621,8060727627,12108687045,628280721,4191086286,201,2095542843,3011785338,9035355813,7917601560,-1402,qH7]⟩,⟨[Xqj,X9,X1,X5,X7,Xe,X4,X8,X2,X1z,X17o,X64,X1p,Xu,Xz0],[2,2007856998,4480660328,13403443352,5373818418,8072458030,qD6,qA7,201,qA5,4015713116,2007856758,6023570274,5278401308,2007857960]⟩]
private theorem Ko:FQ.allOk 14 C1x=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x268p0r0:EvenRules53 64 ⟨20000003000,18650683194,-19999997000,8072458030,8290186445,-16362644074,-9687214806,698514281,3011785538,16362644194,209426907,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.pay.pole.1
  have x:=h.q.hv.1
  have y:=h.pay.pos
  have d:=h.q.he.2
  have u0:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with m|m|m;rcases h.zeros60 with ⟨u1,n⟩|⟨u1,n⟩|⟨u1,n,o,u2⟩|⟨u1,n,o,u2⟩|⟨u1,n,o,u2⟩|⟨u1,n,o,u2⟩|⟨u1,n,o,u2⟩;exact j0 K8 0 ζ s u0 x h.bi h.so y yn ay ezr erz az m u1;rcases step53 w 0 with j|j;exact j0 K8 1 ζ s u0 x h.bi h.so y t un yn ezr m j;rcases splitGap53 h.q.hp (by decide) 0 with l|l;exact j0 K8 2 ζ s x h.so y t ut ay ez erz kz n j l;exact j0 K8 3 ζ s d u0 x h.so y t ut ay erz m n l;rcases splitGap53 h.q.hp (by decide) 0 with j|j;exact FQ.f5 K1c 0 d m n o j;rcases splitGap53 (remAeps73 a) (by decide) 1 with l|l;exact j0 K8 4 ζ s u0 h.b0 h.so y t ut ay ez az m j l;exact j0 K8 5 ζ s d u0 x h.b0 h.so y t ut m j l;rcases splitGap53 h.q.hp (by decide) 0 with j|j;exact FQ.f5 K1c 0 d m n o j;rcases splitGap53 (remAeps73 a) (by decide) 1 with l|l;exact j0 K8 6 ζ s u0 h.bi h.so y t ut ay erz az m j l;exact j0 K8 7 ζ s d u0 x h.b0 h.so y t ut erz m l;rcases splitGap53 h.q.hp (by decide) 0 with j|j;exact FQ.f5 K1c 0 d m n o j;rcases splitGap53 (remAeps73 a) (by decide) 1 with l|l;exact j0 K8 4 ζ s u0 h.b0 h.so y t ut ay ez az m j l;exact j0 K8 5 ζ s d u0 x h.b0 h.so y t ut m j l;rcases splitGap53 (remAeps73 a) (by decide) 1 with j|j;rcases step53 w 1 with l|l;exact j0 K8 8 ζ s d x h.bi t ut ay ez erz n o u2 l;exact j0 K8 9 ζ s x h.b0 h.so y t ut ay ez m o j l;exact j0 K8 10 ζ s d u0 x h.b0 h.so y t ut ya erz n j;rcases step53 k 0 with j|j;exact j0 K8 11 ζ s x h.b0 h.so y t ut ay ez m n o j;exact j0 K8 12 ζ s d x h.b0 h.so t ut ay ez erz n u2 j;exact j0 K8 13 ζ s h.q.he.1 x h.bi h.so t h.pay.floor ut ay ez erz az m;exact j0 K8 14 ζ s d x h.b0 h.so y t uk yn ez kwz m
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine LB fun ζ=>?_
  rcases step53 k 2 with j|j;rcases h.vCases with l|⟨l,x,m,n,y,s⟩;exact q0 Ki 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.pay.pos t ur yn hg hw l;exact q0 Ki 1 ζ h.q.hc h.q.hi h.bi h.pay.pos t yn hg ie j l m n s;exact q0 Ki 2 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos t av yn ay hg ie hw j
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have o:=h.q.hv.1
  have d:=h.q.he.2
  have u1:=h.q.hc
  have u3:=h.pay.pole.1
  have u4:=h.q.hv.2
  have u8:=h.q.hi
  have u9:=h.q.ha
  have v0:=h.pay.pos
  have v2:=high.w5
  have v5:=h.q.he.1
  have v8:=h.q.hp
  have y3:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases splitGap53 v8 (by decide) 21 with u0|u0
  ·rcases step53 r 42 with s|s;exact g0 Yb 0 o u4 u9 hg ie lm s;rcases h.vCases with t|⟨t,y6,w1,w3,w4,w6⟩;rcases splitMultiple53 hb0 (by decide) 2 with l|l;exact t0 K11 0 d o u4 u9 h.b0 h.so hg m u0 l;rcases h.mains60 high.toHigh53 with ⟨x,n⟩|⟨x,n,u6,u5⟩|⟨x,n,u6,u5⟩|⟨x,n,u6,u5,y2⟩|⟨x,n,u6,u5,y2⟩;rcases h.cash67 with j|⟨j,u7⟩;exact FQ.f1 Y8 0 x j;exact q0 Ki 3 ζ d o u4 h.bi un yn cm lm m y3 u0 l x u7;rcases h.bucket hg with j|⟨j,u7⟩|⟨j,u7⟩|⟨j,u7⟩;exact q0 Ki 4 ζ u1 h.bi u3 ut yn m u0 s t l n u6 u5 j;exact g0 Yb 1 d o u4 u9 lm u0 j;exact g0 Yb 2 d o u4 u9 lm u0 j;exact g0 Yb 3 d o u4 u9 lm u0 j;rcases h.bucket hg with j|⟨j,u7⟩|⟨j,u7⟩|⟨j,u7⟩;rcases step53 b 0 with y|y;rcases step53 i 0 with u2|u2;exact q0 Ki 5 ζ u1 d u3 ut yn lm m u0 t l u5 j y u2;exact FQ.f3 Y2e 0 d t n u2;exact FQ.f4 K1l 0 d h.bi t n y;exact g0 Yb 1 d o u4 u9 lm u0 j;exact g0 Yb 2 d o u4 u9 lm u0 j;exact g0 Yb 3 d o u4 u9 lm u0 j;exact f0 K10 0 o u4 hg ie lm m u0 n;exact f0 K10 0 o u4 hg ie lm m u0 n;exact f0 K10 1 d u4 hg m y3 u0 t y6
  ·rcases h.bucket hg with s|⟨s,v7⟩|⟨s,v7⟩|⟨s,v7⟩
   ·rcases splitMultiple53 hb0 (by decide) 2 with t|t;rcases step53 w 77 with l|l;rcases splitGap53 v8 (by decide) 25 with x|x;rcases step53 i 0 with j|j;exact t0 K11 1 d o u9 h.b0 hg la m t x j;rcases splitMultiple53 hb0 (by decide) 1 with y|y;exact t0 K11 2 d o u4 u9 h.b0 h.so hg m x y;exact q0 Ki 6 ζ u1 u4 u9 h.bi v0 u3 av yn hg ie m l j y;rcases step53 k 38 with j|j;exact q0 Ki 7 ζ u1 o h.b0 h.so v0 un ut yn ay ie m s x j;rcases h.vCases with y|⟨y,y7,w7,w8,w9,y8⟩;exact q0 Ki 8 ζ u1 v5 u8 h.bi v0 u3 ut yn hg t l j y;exact q0 Ki 9 ζ u1 u8 h.b0 h.so v0 u3 yn ie m s x y y7 y8;rcases h.highCash64 high.toHigh53 with ⟨x,n⟩|x|⟨x,n,u6,u5⟩|⟨x,n,u6,u5⟩;rcases h.uCases with j|⟨j,u7,v9,v1,k0⟩;rcases splitGap53 h.modT (by decide) 0 with y|y;exact FQ.f2 Y27 0 x j y;rcases step53 k 37 with u2|u2;exact FQ.f5 K1c 1 o u4 h.b0 h.so l u2;exact q0 Ki 10 ζ u1 o h.b0 h.so v0 un ay ie m s t l y u2;exact q0 Ki 11 ζ u1 o u4 h.b0 h.so v0 um ay hg ie m t x v9;exact r0 K1x 0 o u4 h.b0 h.so m s t l x;rcases splitGap53 (remAeps73 a) (by decide) 0 with j|j;exact FQ.f2 Y27 1 ay n j;rcases splitGap53 v8 (by decide) 25 with y|y;exact t0 K11 3 d o u4 h.b0 h.so hg m t n y;rcases step53 k 38 with u2|u2;exact q0 Ki 12 ζ u1 o h.b0 h.so v0 u3 ut ay ie m s j y u2;exact q0 Ki 13 ζ u1 v5 u8 h.b0 h.so v0 u3 ut hg t l j u2;exact q0 Ki 14 ζ u1 d o u4 h.b0 h.so u3 h.pay.floor ut ay hg m t u6;rcases h.vCases with l|⟨l,y9,k1,k2,k3,w0⟩;rcases h.mains60 high.toHigh53 with ⟨x,n⟩|⟨x,n,u6,u5⟩|⟨x,n,u6,u5⟩|⟨x,n,u6,u5,y2⟩|⟨x,n,u6,u5,y2⟩;rcases h.cash67 with j|⟨j,u7⟩;exact FQ.f1 Y8 0 x j;exact q0 Ki 15 ζ u1 v5 h.bi un ay lm m v2 s t l x n u7;exact q0 Ko 0 ζ u1 u8 h.bi u3 ut ay m u0 s t l n u6 u5;rcases h.highCash64 high.toHigh53 with ⟨j,u7⟩|j|⟨j,u7,v9,v1⟩|⟨j,u7,v9,v1⟩;exact FQ.f1 Y8 1 x j;exact f0 K10 2 u8 m u0 s l n u6 j;exact q0 Ko 1 ζ u1 u8 h.bi u3 ut ay m u0 s t l n v9 v1;rcases step53 b 0 with y|y;rcases step53 i 0 with u2|u2;rcases splitGap53 (remAeps73 a) (by decide) 1 with y0|y0;exact q0 Ko 2 ζ u1 u8 u3 ut ay m u0 s t l n v1 y y0;rcases splitGap53 v8 (by decide) 22 with y1|y1;rcases step53 k 53 with v3|v3;exact t0 K11 4 ya lm v2 s t l n u2 y0 v3;rcases step53 p 156 with v6|v6;exact t0 K11 5 d m v2 s l v1 u2 y1 v3 v6;rcases step53 w 87 with v4|v4;exact q0 Ko 3 ζ u1 u8 u3 ut ya hg m u0 l v1 y y0 v3 v4;exact FQ.f5 K1c 2 d v2 s u2 y1 v4;rcases step53 r 46 with v3|v3;exact FQ.f4 K1l 1 u8 l n y1 v3;rcases splitGap53 (remAeps73 a) (by decide) 3 with v6|v6;exact q0 Ko 4 ζ u1 d u8 u3 ut ay m s t l v1 y v3 v6;rcases splitGap53 v8 (by decide) 23 with v4|v4;exact f0 K10 3 d ya hg m v2 u2 v6 v4;rcases step53 k 54 with y4|y4;exact f0 K10 4 v2 s t l n u2 v4 y4;rcases splitGap53 v8 (by decide) 25 with y5|y5;exact q0 Ko 5 ζ u1 d u8 u3 ut ay m v2 s l v1 y y4 y5;exact q0 Ko 6 ζ u1 u3 ut ay m v2 s t l n v1 y u2 y5;exact FQ.f3 Y2e 0 d l n u2;exact FQ.f4 K1l 0 d h.bi l n y;exact q0 Ko 7 ζ u1 v5 h.bi u3 ut ay ie lm m v2 s t l u5;exact q0 Ko 7 ζ u1 v5 h.bi u3 ut ay ie lm m v2 s t l u5;exact q0 Ko 8 ζ u1 u8 h.bi u3 h.pay.floor yn ie m u0 s t l y9 w0
   ·exact q0 Ko 9 ζ v5 u8 o h.b0 h.so v0 u3 av yn lm m y3 s v7
   ·exact q0 Ko 10 ζ v5 u8 o h.b0 h.so v0 u3 av yn lm m y3 s v7
   ·exact q0 Ko 11 ζ v5 u8 o h.b0 h.so v0 u3 ut yn cm lm m y3 v7
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x268p0r0

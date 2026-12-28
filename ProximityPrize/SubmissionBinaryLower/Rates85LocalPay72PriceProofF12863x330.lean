import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → f0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → g0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → p0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → r0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18 → j1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → g1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → p1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f10 → r1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → t1
private def qA2:Int:=22769282452
private def qA5:Int:=3810004352
private def qA6:Int:=1276310280
private def qB0:Int:=10726060684
private def qB1:Int:=408605148
private def qC2:Int:=160000000040
private def qC4:Int:=782614826
private def qC5:Int:=144000000000
private def qC6:Int:=480000000120
private def qC8:Int:=7826148260
private def qC9:Int:=48000000000
private def qD0:Int:=391307413
private def qD1:Int:=5153034265
private def qD2:Int:=240000000000
private def qD5:Int:=17543927412
private def qD6:Int:=15652296520
private def qD7:Int:=5847975804
private def qD8:Int:=2087228836
private def qE0:Int:=22634705960
private def qE3:Int:=7069624412
private def qE5:Int:=6261686508
private def qE9:Int:=21208873236
private def qG0:Int:=1565229652
private def qG2:Int:=32228014518
private def qG3:Int:=68307847356
private def qG4:Int:=11430013056
private def qG5:Int:=22860026112
private def qG8:Int:=136615694712
private def qH0:Int:=6132557696
private def qH3:Int:=20334826596
private def qH4:Int:=32178182052
private def qH8:Int:=1225815444
private def qH9:Int:=3828930840
private def qI0:Int:=2451630888
private def qI1:Int:=7657861680
private def qI9:Int:=5943024199
private def qJ7:Int:=26095456822
private def qJ8:Int:=64356364104
private def qK4:Int:=2263470596
private def qL5:Int:=800000000200
private def qL6:Int:=11384641226
private def qL7:Int:=398009552456
private def qL8:Int:=30918205590
private def qL9:Int:=113846412260
private def qM0:Int:=155386422468
private def qM6:Int:=1905002176
private def qM7:Int:=1275033460
private def qN9:Int:=29239879020
private def qO0:Int:=10436144180
private def qO1:Int:=17829072597
private def qO2:Int:=46984927093
private def qO3:Int:=15251119947
private def qO4:Int:=15459102795
private def qO5:Int:=61117493236
private def qO6:Int:=19050021760
private def qP2:Int:=3395205894
private def qP3:Int:=120000000030
private def qP4:Int:=183352479708
private def qQ1:Int:=95048395
private def qQ2:Int:=1440000000360
private def qQ3:Int:=204302574
private def qQ4:Int:=638155140
private def qR8:Int:=1131735298
private def qR9:Int:=33891377660
private def qS0:Int:=5083706649
private def qS1:Int:=64456029036
private def qS2:Int:=5363030342
private def qS3:Int:=13047728411
private def qS4:Int:=7650200760
private def qS5:Int:=2043025740
private def qS6:Int:=6381551400
private def qS7:Int:=33624818609
private def qT8:Int:=432000000000
private def qU0:Int:=-238833283824
private def qU5:Int:=4385981853
private def qU6:Int:=1565421627
private def qU7:Int:=4627214833
private def qU8:Int:=3825100380
private def qV9:Int:=12595209836
private def qW0:Int:=30118488372
private def qW1:Int:=285145185
private def qW2:Int:=79999994000
private def qW3:Int:=36000000000
private def qW4:Int:=63626619708
private def qW5:Int:=52631782236
private def qW6:Int:=18785059524
private def qW7:Int:=33151435996
private def qW8:Int:=30662788480
private def qX3:Int:=119999990200
private def qX4:Int:=159999988000
private def qY1:Int:=126063440793
private def qY2:Int:=325042349454
private def qY3:Int:=481419604110
private def qY4:Int:=988894101753
private def qY5:Int:=101756119048
private def qZ4:Int:=1533139424
private def qZ5:Int:=6551114800
private def qZ6:Int:=9951386826
private def kB1:Int:=10039496124
private def kB2:Int:=35348122060
private def kB3:Int:=13580823576
private def kB4:Int:=25491350781
private def kB5:Int:=1016267670060
private def kB6:Int:=-206948064058
private def kB7:Int:=28461603065
private def kB8:Int:=45465196716
private def kB9:Int:=52190913644
private def kC0:Int:=14927080239
private def kD3:Int:=135808238160
private def kD4:Int:=181077650080
private def kD5:Int:=516591823250
private def kD6:Int:=250393881660
private def kD7:Int:=178454250128
private def kD8:Int:=238833283824
private def kD9:Int:=203890865588
private def kE7:Int:=1694568883
private def kE8:Int:=6790411788
private def kE9:Int:=1956537065
private def kF0:Int:=7665697120
private def kF1:Int:=4762505440
private def kF2:Int:=1595387850
private def kF3:Int:=5692320613
private def kF4:Int:=3066278848
private def kG8:Int:=80023726728
private def kG9:Int:=34754314808
private def kH0:Int:=29715120995
private def kH1:Int:=45269411920
private def kH2:Int:=93969853026
private def kH3:Int:=20727935905
private def kH4:Int:=-6280133289
private def kH5:Int:=52179681309
private def kH6:Int:=61544947364
private def kH7:Int:=50269214562
private def kH8:Int:=16114007259
private def kH9:Int:=22732598358
private def kI0:Int:=15155065572
private def kI1:Int:=79611094608
private def kI2:Int:=96684043554
private def kI3:Int:=78286370466
private def kI4:Int:=36795346176
private def kI5:Int:=-1236145739
private def kI9:Int:=1083933589446
private def kJ0:Int:=510756435
private def kJ1:Int:=952501088
private def kJ2:Int:=102151287
private def kJ3:Int:=319077570
private def kK4:Int:=4526941192
private def kK5:Int:=6778275532
private def kK6:Int:=4429004888
private def kK7:Int:=2347844478
private def kO0:Int:=224940737814
private def kO1:Int:=192351211413
private def kO2:Int:=195477768624
private def kO3:Int:=187827567864
private def kO4:Int:=104994827232
private def kO5:Int:=128912058072
open ProximityPrize.SubmissionBinaryLower.LPR



section ProofsLocalPay72PriceProofF12863x411tr11
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C1b:List FQ.C:=[⟨[Xw,Xho,Xq9],[1,1,1]⟩,⟨[X1lu,X1k2,X1k3],[1,1,1]⟩,⟨[X1,X4qg,X2m],[2,1,1]⟩,⟨[X1,X4qh,X2m],[2,1,1]⟩]
private theorem K11:FQ.allOk 2 C1b=true:=by decide +kernel
@[reducible] private noncomputable def C1c:List FQ.C:=[⟨[X1hz,X1qp,X236,X237,X1qq],[4,1,4,4,10]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩]
private theorem K1t:FQ.allOk 6 C1c=true:=by decide +kernel
@[reducible] private noncomputable def C1d:List FQ.C:=[⟨[X6p,Xc5,Xhj,X239,X23a,X19i],[2,4,1,2,4,10]⟩,⟨[Xw,Xe7,Xta,Xy9,X23b,X23c,X23d],[12,6,-3,1,1,3,6]⟩,⟨[X6p,Xc5,Xhj,X23e,X23f,X23g],[2,4,1,2,4,10]⟩]
private theorem K1q:FQ.allOk 7 C1d=true:=by decide +kernel
@[reducible] private noncomputable def C1e:List FQ.C:=[⟨[X1,X7,X22,X1f,X4f,Xrq,X12g,X12h,X29x,X12i],[1,51,43,2,2,1,1,4,1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,Xrq,Xnl,Xqa,Xou,X12j],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,Xrq,Xnl,Xqa,Xou,X12k],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[Xw,X7,X22,X1f,Xgp,X17a,Xms,Xmt,X23m,X23n],[25,15,15,15,5,13,6,-1,13,4]⟩,⟨[X1,X7,Xhz,X1l5,X1pc,Xms,Xmt,X23o,X23p,X23q],[15,15,15,5,16,12,-2,6,2,10]⟩,⟨[X1,X1y,X5,Xrx,X15g,Xw4,Xms,Xmt,X23r,X23s],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[Xw,X7,X22,X1f,Xgp,X17a,Xms,Xmt,X23t,X23u],[25,15,15,15,5,13,6,-1,13,4]⟩,⟨[X1,X7,X5,X17b,X1i2,Xw4,Xms,Xmt,X1jq,X23v],[16,12,12,12,4,12,8,-3,10,12]⟩,⟨[X1,X1y,X5,Xrx,X15g,Xw4,Xms,Xmt,X23w,X23x],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[Xw,X7,X22,X1f,Xgp,X1oa,X1vg,X23y,X23z],[25,15,15,15,5,6,-1,26,4]⟩,⟨[X1,X7,X5,X17b,X1i2,Xw4,Xms,Xmt,X240,X241],[12,9,9,9,3,9,6,-1,5,9]⟩,⟨[X1,X1y,X5,Xrx,X15g,Xw4,Xms,Xmt,X242,X243],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[Xw,X7,X22,X1f,Xgp,X17a,Xms,Xmt,X244,X245],[25,15,15,15,5,13,6,-1,13,4]⟩]
private theorem Kw:FQ.allOk 9 C1e=true:=by decide +kernel
@[reducible] private noncomputable def C1f:List FQ.C:=[⟨[Xnc,X0,X23,Xc,X1,X7,X3,Xa,X2,Xr,X1w,X79,Xl,X2i,Xu5,Xkl],[4,qC9,qD7,77029736632,75900649356,qE3,qC2,kK4,kK5,111736586784,800,422414099,48263401216,125293138648,6270389903,qD8]⟩]
private theorem K1y:FQ.allOk 15 C1f=true:=by decide +kernel
@[reducible] private noncomputable def C1g:List FQ.C:=[⟨[Xnc,X0,X1,X4a,X7,X3,Xa,X8,X2kg,Xk,X1r,X22z,Xm,X2e,X4,Xj],[1,12000000000,26909310535,200,1767406103,40000000010,qR8,kE7,100,19999998300,11323285962,100,19999998500,-2093377563,1461993951,521807209]⟩,⟨[Xnc,X0,X23,X7,X3,X27,X1e,Xk,X30,X79,Xm,Xf,X5a,X16,Xgm,X58,X26],[4,qC9,qD7,qE3,qC2,2832372309,33987927124,29042106334,10803550905,70775883,57891227171,22108766829,11305216724,90943401211,5918751687,qD8,kE7]⟩,⟨[Xnc,X0,X23,X5,X7,X3,Xk,X79,Xl,Xm,Xf,X5a,X16,Xgm,X58,X2q,X26],[4,qC9,qD7,52343930269,qE3,qC2,51700003638,3847272295,11855427567,kG8,20220518623,qE0,92831649417,9695248099,qD8,944124103,kE7]⟩,⟨[Xnc,X0,X23,X5,Xg,X7,X3,Xs,X8,X2,X79,Xl,Xm,Xgm,X58,X2q,X5o],[12,qC5,qD5,60562727036,52753196732,qE9,qC6,203712356040,19713102076,621724520,45554557705,165926724132,187317983452,63098485117,qE5,kK4,271616473920]⟩,⟨[Xnc,X0,X23,X9,X1,X5,X7,X3,X1e,X2,X79,Xf,Xgm,X58,Xb,X72,X2c],[4,qC9,qD7,101856178420,qV9,66347073200,qE3,qC2,kG8,62646569324,qQ1,135808236560,qI9,qD8,55868293792,qK4,qE0]⟩,⟨[Xnc,X0,X23,X9,X5,Xd,Xg,X7,X3,Xs,X2,X79,Xf,Xgm,X58,Xb,X4d],[4,qC9,qD7,123688628512,76386569324,kB1,kG9,qE3,qC2,qE0,62646569324,qQ1,135808236560,qI9,qD8,55868293792,qK4]⟩,⟨[Xnc,X0,X23,X9,Xg,X7,X3,Xs,X8,Xk,X79,Xm,X16,Xgm,X58,X89,X4o],[20,qD2,qN9,113054870160,50316144260,kB2,qL5,163371010420,qR9,173534246760,475241975,399999970000,125952102360,kH0,qO0,2509874031,8807478949]⟩,⟨[Xnc,X0,X23,X9,Xd,Xg,X7,X3,X2,X79,Xm,Xf,Xgm,X58,Xb,X2z,X45],[4,qC9,qD7,62860637890,kB1,38995540530,qE3,qC2,55570442066,qQ1,7076127258,67904118680,qI9,qD8,48792166534,33952058940,qK4]⟩,⟨[Xnc,X0,X23,X9,Xd,Xg,X7,X3,Xs,X2,X79,Xm,Xf,Xgm,X58,Xb,X5x],[12,qC5,qD5,75408383870,qW0,150938680530,qE9,qC6,kH1,98807208318,qW1,89132499654,kD3,qO1,qE5,78472381722,qR8]⟩,⟨[Xnc,X0,X23,X9,Xg,X7,X3,Xs,X8,Xk,X79,Xl,Xm,X16,Xgm,X58,X6x],[12,qC5,qD5,105526872242,15130442370,qE9,qC6,qE0,qH3,74002059684,qW1,qW0,kO0,kD4,qO1,qE5,565867649]⟩,⟨[Xnc,X0,X23,X9,X1,X7,X3,X1e,X2,X79,Xf,X16,Xgm,X58,Xb,X54,X2c],[4,qC9,qD7,170538818640,qV9,qE3,qC2,kG8,62646569324,qQ1,102634699960,33173536600,qI9,qD8,55868293792,qK4,qE0]⟩,⟨[Xnc,X0,X23,X9,Xd,X7,X3,Xs,X2,X79,Xm,Xf,X16,Xgm,X58,Xb,X4d],[4,qC9,qD7,85495343850,kB1,qE3,qC2,qE0,27892254516,qQ1,kG9,62860637090,72947599470,qI9,qD8,21113978984,qK4]⟩,⟨[Xnc,X0,X23,X9,X7,X3,X8,Xk,X79,Xm,Xf,X16,Xgm,X58,X2z,X2v,X45],[20,qD2,qN9,226457598365,kB2,qL5,qR9,85238387740,475241975,355852040490,44147929510,245175183270,kH0,qO0,94464073770,2509874031,8807478949]⟩,⟨[Xnc,X0,X23,X9,Xd,Xg,X7,X3,Xs,X8,Xk,X79,Xm,X16,Xgm,X58,X5x],[12,qC5,qD5,75408383870,qW0,15130442370,qE9,qC6,kH1,qH3,74002059684,qW1,kO0,kD3,qO1,qE5,qR8]⟩,⟨[Xnc,X0,X23,X9,X7,X3,X8,X1e,Xk,X1r,X79,Xm,X16,Xgm,X58,X57,X2c],[4,qC9,qD7,67904118680,qE3,qC2,kK5,32697934812,47302059188,qV9,qQ1,qW2,45269412720,qI9,qD8,qK4,qE0]⟩,⟨[Xnc,X0,X23,X9,Xd,Xg,X7,X3,Xs,X8,Xk,X79,Xm,X16,Xgm,X58,X6x],[12,qC5,qD5,75408383870,qW0,15130442370,qE9,qC6,qE0,qH3,74002059684,qW1,kO0,kD4,qO1,qE5,565867649]⟩]
private theorem K0:FQ.allOk 16 C1g=true:=by decide +kernel
@[reducible] private noncomputable def C1h:List FQ.C:=[⟨[Xnc,X0,X23,X9,X1,Xg,X7,X3,X8,Xk,X79,Xm,X16,Xgm,X58,X2v,X4m],[4,qC9,qD7,16952297542,qV9,22658438688,qE3,qC2,kK5,34706849352,qQ1,qW2,45269412720,qI9,qD8,qR8,qR8]⟩,⟨[Xnc,X0,X23,X9,X7,X3,X1e,X2,X1r,X79,Xm,Xf,Xgm,X58,Xb,X4u,X2c],[12,qC5,qD5,316885888240,qE9,qC6,211267336636,76172502358,15150923548,qW1,104191743840,kD3,qO1,qE5,55837675762,qR8,kH1]⟩,⟨[Xnc,X0,X23,X9,Xd,Xg,X7,X3,Xs,X8,Xk,X79,Xm,X16,Xgm,X58,X59],[12,qC5,qD5,75408383870,qW0,15130442370,qE9,qC6,qE0,qH3,74002059684,qW1,kO0,kD4,qO1,qE5,565867649]⟩,⟨[Xnc,X0,X23,X5,Xg,X7,X3,X2,X79,Xl,Xm,Xf,Xgm,X58,Xb,X2z,X73],[4,qC9,qD7,57912085612,10039497724,qE3,qC2,26614399260,qQ1,kB1,36032170064,67904118680,qI9,qD8,19836123728,33952058940,qK4]⟩,⟨[Xnc,X0,X23,X9,X7,X3,X1e,X2,X1r,X79,Xf,X16,Xgm,X58,Xb,X54,X2c],[4,qC9,qD7,170538818640,qE3,qC2,67428516892,56348964406,qV9,qQ1,102634699960,33173536600,qI9,qD8,49570688874,qK4,qE0]⟩,⟨[Xnc,X0,X23,X9,X5,X7,X3,Xs,X2,X79,Xl,Xm,Xf,Xgm,X58,Xb,X4d],[4,qC9,qD7,168482439444,145895198940,qE3,qC2,qE0,27892254516,qQ1,kB1,kG9,135808236560,qI9,qD8,21113978984,qK4]⟩,⟨[Xnc,X0,X23,X9,X5,X7,X3,Xs,X8,Xk,X79,Xm,Xf,Xgm,X58,X89,X4o],[20,qD2,qN9,289323116780,352536493240,kB2,qL5,163371010420,qR9,274166535280,475241975,450316114260,125952102360,kH0,qO0,2509874031,8807478949]⟩,⟨[Xnc,X0,X23,X9,X5,X7,X3,X8,Xk,X79,Xl,Xm,X16,Xgm,X58,X2t,X45],[44,528000000000,64327733844,483907114504,43052459500,77765868532,1760000000440,74561030852,382297462888,1045532345,42530339484,880260994008,679041187600,65373266189,22959517196,kE8,18107764768]⟩,⟨[Xnc,X0,X23,X9,X5,X7,X3,Xs,X8,Xk,X79,Xl,Xm,Xf,Xgm,X58,X5x],[12,qC5,qD5,256465552772,301877361060,qE9,qC6,kH1,qH3,104262944424,qW1,qW0,240071180184,kD3,qO1,qE5,qR8]⟩,⟨[Xnc,X0,X23,X9,X5,X7,X3,Xs,X8,Xk,X79,Xl,Xm,X16,Xgm,X58,X6x],[12,qC5,qD5,120657314612,30260884740,qE9,qC6,qE0,qH3,104262944424,qW1,qW0,240071180184,kD4,qO1,qE5,565867649]⟩,⟨[Xnc,X0,X23,X9,X7,X3,X1e,X2,X1r,X79,Xm,Xf,Xgm,X58,Xb,X57,X2c],[4,qC9,qD7,113173531400,qE3,qC2,77967347532,21618383126,qV9,qQ1,34730581280,45269412720,qI9,qD8,14840107594,qK4,qE0]⟩,⟨[Xnc,X0,X23,X9,Xd,Xg,X7,X3,X8,Xk,X79,Xm,X16,Xgm,X58,X2t,X45],[44,528000000000,64327733844,419850545270,42530339484,21526229750,77765868532,1760000000440,74561030852,339245003388,1045532345,858734764258,679041187600,65373266189,22959517196,kE8,18107764768]⟩,⟨[Xnc,X0,X23,X9,Xd,Xg,X7,X3,X8,Xk,X79,Xm,X16,Xgm,X58,X2t,X4m],[44,528000000000,64327733844,419850545270,42530339484,21526229750,77765868532,1760000000440,74561030852,339245003388,1045532345,858734764258,679041187600,65373266189,22959517196,kE8,18107764768]⟩,⟨[Xnc,X0,X23,X9,X7,X3,X8,X1e,Xk,X1r,X79,Xm,X16,Xgm,X58,X4u,X2c],[12,qC5,qD5,kD4,qE9,qC6,qH3,75459098476,119271471604,15150923548,qW1,239999982000,kD3,qO1,qE5,qR8,kH1]⟩,⟨[Xnc,X0,X23,X9,X1,X7,X3,X8,Xk,X79,Xm,Xf,X16,Xgm,X58,X54,X2c],[4,qC9,qD7,90515091912,qV9,qE3,qC2,kK5,kG9,qQ1,kG8,22610973232,113197263328,qI9,qD8,qK4,qE0]⟩,⟨[Xnc,X0,X23,X9,Xd,Xg,X7,X3,X8,Xk,X79,Xm,X16,Xgm,X58,X2y,X45],[20,qD2,qN9,161518924220,50197480620,25217403950,kB2,qL5,qR9,123336766140,475241975,374901229690,339520593400,kH0,qO0,qP2,7922147086]⟩]
private theorem K3:FQ.allOk 16 C1h=true:=by decide +kernel
@[reducible] private noncomputable def C1i:List FQ.C:=[⟨[Xnc,X0,X23,X9,X7,X3,Xs,X2,X79,Xl,Xm,Xf,X16,Xgm,X58,Xb,X4d],[4,qC9,qD7,95534839974,qE3,qC2,qE0,27892254516,qQ1,kB1,kG9,62860637090,72947599470,qI9,qD8,21113978984,qK4]⟩,⟨[Xnc,X0,X23,X9,Xd,Xg,X7,X3,X8,Xk,X79,Xm,X16,Xgm,X58,X2y,X4m],[20,qD2,qN9,161518924220,50197480620,25217403950,kB2,qL5,qR9,123336766140,475241975,374901229690,339520593400,kH0,qO0,qP2,7922147086]⟩,⟨[Xgn,X0,Xf5,Xc,X1,Xd,X7,Xe,X4,Xa,X8,Xr,X4e,Xkq,Xyq,X3fe,Xl7],[12,qC5,qD5,375879412104,187032288476,104120544856,21208874036,800,qC6,kB3,qH3,375879415944,495044329815,493732530952,112781023895,qE5,375879416744]⟩,⟨[Xgn,Xf5,Xc,X1,X7,Xe,X4,Xa,X8,Xr,Xzc,X4e,Xh,X46,X17c,Xmo,X3ff],[12,qD5,218146842752,562911705220,21208874036,800,qC6,kB3,qH3,375879415944,qC5,6383889176,104120544856,114026302536,261853114208,6280132889,qE5]⟩,⟨[Xgn,X0,X1,X7,Xe,X4,Xa,X8,X4e,Xh,Xv,X4y,X1ca,X4qi,X1j,Xo,X9y],[3,qW3,114697791251,5302218509,200,qP3,qP2,qS0,588,1160,-6280132889,64506575634,qU5,qU6,119999989040,93969853986,93969854186]⟩,⟨[Xgn,X0,Xf5,X1,X7,Xe,X4,Xa,X8,Xk,Xr,Xh,X4y,X1lx,X1xd,X4qj,X4qk],[3,qW3,qU5,114697791251,5302218509,200,qP3,qP2,qS0,26030135054,119999989040,1160,64506575634,-29747679546,qU6,93969854186,112710585295]⟩]
private theorem K1d:FQ.allOk 16 C1i=true:=by decide +kernel
@[reducible] private noncomputable def C1j:List FQ.C:=[⟨[Xgn,X0,Xf5,Xc,X1,X12,X7,Xe,X4,Xa,X8,Xk,Xq,X4e,Xkq,Xyq,X3fe,Xfq],[20,qD2,qN9,626465686840,388772517196,77052037736,160641262308,125293140248,qL5,qE0,qR9,270016443784,298827379008,167284903723,321714995928,31351949515,qO0,375879416744]⟩,⟨[Xgn,X0,Xc,X1,X7,X4,Xa,X8,Xk,Xr,X4e,Xkq,Xv,X1d,X1lw,X1km,X4ql,X3m],[3,qW3,kH2,kH3,5302218309,qP3,qP2,qS0,26030136214,qX3,60793989375,123433132738,kH4,200,qU5,42598945240,qU6,qO2]⟩,⟨[Xgn,X0,Xc,X1,X7,X4,Xa,X8,Xk,Xr,X4e,Xkq,Xv,X1d,X1kn,X1v5,X4h,X3m],[3,qW3,kH2,kH3,5302218309,qP3,qP2,qS0,26030136214,qX3,35104399004,123433132738,kH4,200,qO2,qU5,qU6,qO2]⟩,⟨[Xgn,X0,Xc,X1,X7,X4,Xa,X8,Xk,Xr,X4e,Xkq,Xv,X1d,X1lw,X1ko,X4qm,X3m],[3,qW3,kH2,kH3,5302218309,qP3,qP2,qS0,26030136214,qX3,642844927,123433132738,kH4,200,qU5,42598945240,qU6,qO2]⟩,⟨[Xgn,Xc,X1,X7,X4,Xa,X8,Xk,Xr,Xzc,X4e,Xv,X1d,X1lw,X1vl,X2ko,X3m,X4qn],[3,kH2,kH3,5302218309,qP3,qP2,qS0,26030136214,qX3,qW3,25684894126,kH4,200,qU5,20345784318,qU6,qO2,34771837105]⟩,⟨[Xgn,X1,X4a,X7,X4,Xa,X8,X30,X1r,X4e,Xv,X1vl,X2ko,X3m,X4j,X76,X1s,Xi],[1,6909312035,200,1767406103,40000000010,qR8,kE7,160,31323284342,10433012958,-2093377563,6781928106,521807209,80,1461993951,2609035965,-12000000000,39999997000]⟩,⟨[Xgn,X1,X7,Xe,X4,Xa,X8,X4e,Xh,Xv,X1vl,X2ko,X4j,X76,X1s,X1j,Xo,X9y],[3,114697791251,5302218509,200,qP3,qP2,qS0,31299038874,1160,-6280132889,20345784318,qU6,qU5,7827108135,-36000000000,119999989040,93969853986,93969854186]⟩,⟨[Xgn,X0,Xc,X5,X7,X4,Xa,X8,Xk,X10,X6a,Xbb,X5e,X7k,X1c,X1k6,Xj,X262],[8,96000000000,174121080942,72921340927,167069636412,320000000080,9053882384,13556551064,10595347957,87060541751,86942253324,155033936066,76465193794,65869844237,-163525735545,34045841371,11695951608,4174457672]⟩,⟨[Xgn,X0,Xf5,X1,X7,Xe,X4,Xa,X8,Xk,Xr,Xkq,Xh,Xn,X1lx,X1xd,X4qo,X4qp],[24,288000000000,35087854824,917582330008,42417748072,1600,960000000240,27161647152,40669653192,208241080432,959999912320,160210906698,9280,-338131755885,-12560265778,12523373016,338131755885,262636434167]⟩,⟨[Xgn,X0,Xf5,X1,Xd,X7,Xe,X4,Xa,X8,Xr,Xkq,Xh,Xn,X1lx,X1xd,X4qq,X4qr],[9,108000000000,13157945559,422183778915,78090405162,15906655527,600,360000000090,10185617682,qO3,281909561958,88389835656,3480,-140954781279,4726815548,4696264881,37747660859,140954781279]⟩,⟨[Xgn,X0,Xf5,Xc,X1,X7,X4,Xa,X8,Xk,Xr,Xq,Xkq,X39,Xn,X1lx,X1xd,X4qs],[4,qC9,qD7,100660427144,52269957564,57399839424,qC2,kK4,kK5,34706847752,9009343764,50330214212,64449478642,25165107506,-75229123077,10489175990,qD8,266198641]⟩,⟨[Xgn,X0,Xf5,Xc,X1,X7,X4,Xa,X8,Xk,Xq,X4e,Xkq,X39,Xn,X1lx,X1xd,X4qt],[12,qC5,qD5,319999968960,138791185164,181208862036,qC6,kB3,qH3,104120543256,159999986400,5787847811,205893291560,79999994400,-231959797048,33719863911,qE5,8040183752]⟩,⟨[Xgn,X0,Xc,X1,X7,X4,Xa,X8,Xk,Xr,X10,X6a,Xbb,X5e,X1c,X2f0,Xj,X5m],[20,qD2,501172546592,263479376948,285934402556,qL5,qE0,qR9,173534238760,48241102512,250586276496,92123982332,321714995928,125293140248,-375879416744,kH5,qN9,qO0]⟩,⟨[Xgn,X0,Xf5,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X4e,Xkq,X39,Xn,X11p,Xt1],[20,qD2,qN9,549413649104,311720479460,237693300044,48241102512,qL5,qE0,qR9,270016443784,298827379008,268277823,321714995928,77052037736,-375879416744,kH5,qO0]⟩,⟨[Xgn,X0,Xc,X1i,X7,X4,X27,X10,X6a,X3g,X1c,X8h,Xf2,Xj,Xve,X26,Xi,X25],[4,qC9,55421674856,15225535994,qE3,qC2,2832372309,36115816606,107133898,58566245788,135662601488,123068987336,-24703811211,qD7,qD8,kE7,123884171394,29232584971]⟩,⟨[Xgn,X0,Xc,X1i,X7,X4,X10,X6a,X3g,X1c,X8h,Xf2,Xj,Xve,X26,X24n,Xi,X5l],[4,qC9,6327221500,5784294964,qE3,qC2,34227568400,15213119546,96331209908,271616472320,243916872520,-47362789683,qD7,qD8,kK4,11329489236,125772419600,81229935080]⟩]
private theorem K9:FQ.allOk 17 C1j=true:=by decide +kernel
@[reducible] private noncomputable def C1k:List FQ.C:=[⟨[Xgn,X0,Xc,X5,Xd,X7,X4,X27,X10,X3g,X1c,Xu,X8h,Xf2,Xj,Xve,X1i4,X1i5],[9,108000000000,237753677472,267041261619,167505013059,15906654927,360000000090,10185617682,83802440688,33970263924,28293968766,93933445218,114226608738,-28430297885,13157945559,4696264881,qO3,13395850217]⟩,⟨[Xgn,X0,Xc,Xd,X7,X4,X27,X10,X3g,X1c,Xu,X8h,Xf2,Xj,Xve,X1i4,X17d,X4qu],[72,864000000000,1189919388792,1340040104472,127253239416,2880000000720,81484941456,670419525504,449789619138,493393011747,217385038506,735785362158,-197771131789,105263564472,37570119048,122008959576,11518203428,267041261619]⟩,⟨[Xgn,X0,Xc,Xd,X7,X4,X27,X10,X3g,X1c,X8h,Xf2,Xj,Xve,X26,X4qv,X4qw,Xi],[36,qT8,kD5,qY1,qW4,qQ2,kB4,qY2,qY3,kI9,kB5,kB6,qW5,qW6,qO3,kH6,75484876582,qY4]⟩,⟨[Xgn,X0,Xc,Xd,X7,X4,X27,X10,X3g,X1c,X8h,Xf2,Xj,Xve,X26,X4qx,X4qy,Xi],[36,qT8,kD5,qY1,qW4,qQ2,kB4,qY2,qY3,kI9,kB5,kB6,qW5,qW6,qO3,kH6,75484876582,qY4]⟩,⟨[Xgn,X0,Xc,Xd,X7,X4,X27,X10,X3g,X1c,X8h,Xf2,Xj,Xve,X26,X33v,X4qz,Xi],[12,qC5,90137344598,42021146931,qE9,qC6,8497116927,108347449818,160473201370,361311196482,338755890020,-74111433633,qD5,qE5,qS0,30772473682,45676607982,329631367251]⟩,⟨[Xgn,X0,Xc,X1i,X7,X4,X27,X10,X3g,X1c,X8h,Xf2,Xj,Xve,X26,X33z,X2f7,Xi],[468,5616000000000,4964241539660,1489061861588,827146056204,18720000004680,243689805240,4167085372960,8021554156036,20082016609920,18140842394600,-3591927950991,684213169068,244205773812,285962314224,480256025602,350791019652,14552913223040]⟩,⟨[Xgn,X0,Xc,X5,X7,X4,X27,X10,Xh,X3g,X1c,Xu,X8h,Xf2,Xj,Xve,X1i7,X24o],[9,108000000000,405258690531,267041261619,15906654927,360000000090,10185617682,83802440688,167505013059,33970263924,28293968766,93933445218,114226608738,-28430297885,13157945559,4696264881,qO3,13395850217]⟩,⟨[Xgn,X0,Xc,Xd,X7,X4,X27,X10,X3g,X1c,X8h,Xf2,Xj,Xve,X26,X1vm,X24p,Xi],[36,qT8,270412033794,qY1,qW4,qQ2,kB4,qY2,qY3,1220963413392,1290327317952,-252624672040,qW5,qW6,qO3,395221132456,121161484564,qY4]⟩,⟨[Xgn,X0,X5,X7,X4,X27,Xk,X10,Xh,X1c,Xu,X8h,Xf2,Xj,Xve,X1i7,X251,X4r0],[24,288000000000,3254008277982,42417746472,960000000240,27161647152,727424900715,465948142073,689155001729,164448302802,764726265545,844949210676,-165871614478,35087854824,12523373016,40669653192,207282583339,603234797723]⟩,⟨[Xgn,X0,Xc,Xd,X7,X4,X27,X10,X3g,X1c,X8h,Xf2,Xj,Xve,X26,X4r1,X4r2,Xi],[36,qT8,kD5,qY1,qW4,qQ2,kB4,qY2,qY3,kI9,kB5,kB6,qW5,qW6,qO3,kH6,75484876582,qY4]⟩,⟨[Xgn,X0,Xc,Xd,X7,X4,X27,X10,X3g,X1c,X8h,Xf2,Xj,Xve,X26,X4r3,X4r4,Xi],[36,qT8,kD5,qY1,qW4,qQ2,kB4,qY2,qY3,kI9,kB5,kB6,qW5,qW6,qO3,kH6,75484876582,qY4]⟩,⟨[Xgn,X0,Xc,Xd,X7,X4,X27,X10,X3g,X1c,Xu,X8h,Xf2,Xj,Xve,X26,X33w,X4r5],[32,384000000000,533371912040,112056391816,56556995296,1280000000320,22658978472,288926532848,354677122042,853619401535,219754244834,976600454998,-197630489688,46783806432,16697830688,13556551064,8808514874,11927165535]⟩,⟨[Xgn,X0,Xc,X5,X7,X4,X27,X10,Xh,X3g,X1c,Xu,X8h,Xf2,Xj,Xve,X26,X4r6],[4,qC9,85082795419,13212772311,qE3,qC2,2832372309,36115816606,14007048977,43233575896,105050828653,30772473682,123176121234,-24703811211,qD7,qD8,kE7,160700847]⟩,⟨[Xgn,X0,Xc,Xd,X7,X4,X27,X10,X3g,X1c,X8h,Xf2,Xj,Xve,X26,X4r7,X24q,Xi],[36,qT8,kD5,qY1,qW4,qQ2,kB4,qY2,qY3,1159418466028,kB5,kB6,qW5,qW6,qO3,kH6,150969753164,qY4]⟩,⟨[Xgn,X0,X5,Xd,X7,X4,X2,X4e,Xh,Xn,X4y,X35,Xj,X1ly,Xb,X5p,X3u,X24r],[20,qD2,9335851225236,5124125588916,kB2,qL5,313232846620,760455151650,3132328488600,3132328478200,6694700793960,-1263398279295,qN9,qO0,279341468960,1879397087720,125293139048,227951572136]⟩,⟨[Xgn,X0,X1i,X7,X4,X2,X6a,X3g,X1c,X8h,Xf2,Xj,Xve,Xb,Xbv,X7w,Xi,X25],[36,qT8,628070200336,qW4,qQ2,563819123916,1109840154,55784516072,278922561640,1108785966600,-222552753507,qW5,qW6,502814644128,535926860120,20371235364,904073031880,718425665452]⟩]
private theorem Ks:FQ.allOk 17 C1k=true:=by decide +kernel
@[reducible] private noncomputable def C1l:List FQ.C:=[⟨[Xgn,X0,Xc,X1i,X7,X4,X2,X3g,X1c,X8h,Xf2,Xj,Xve,Xb,X24s,X33x,Xi,X5l],[12,qC5,313232841980,187939707972,qE9,qC6,187939707972,62646570124,2400,7440026840,kH4,qD5,qE5,167604881376,kB3,44899465202,479999964000,270851452392]⟩,⟨[Xgn,X0,Xc,Xd,X7,X4,X8,X4e,Xn,Xu,X4y,X35,Xj,X1ly,X3u,X1j,X75,Xo],[12,qC5,375879412104,42238096420,qE9,qC6,qH3,369946718,55784509832,215831964088,369595322200,-74184251169,qD5,qE5,kE8,-425565988772,-12119608048,375879415944]⟩,⟨[Xgn,X0,X5,X1i,X7,X4,X2,X1c,Xu,X8h,Xf2,Xj,Xve,Xb,Xa1,X7w,X2ff,X4r8],[16,192000000000,285834008896,629966950656,28278497648,640000000160,250586277296,213751849284,231458490224,771538768616,-203441712023,23391903216,8348915344,223473175168,335062467576,9053882384,348924519394,418117508524]⟩,⟨[Xgn,X0,X5,Xd,X1i,X7,X4,X2,X1c,Xu,X8h,Xf2,Xj,Xve,Xb,Xbv,X7w,X4r9],[5,60000000000,19716215697,95969075483,83419705328,8837030515,200000000050,78308211655,23181887977,11313485250,153874735344,-30863861314,7309969755,2609036045,69835367240,78493184214,2829338245,184973359]⟩,⟨[Xgn,X0,Xc,X1i,X7,X4,X2,X6a,X3g,X1c,X8h,Xf2,Xj,Xve,Xb,X34,Xeq,Xi],[12,qC5,595050724576,52131472212,qE9,qC6,187939707972,369946718,175820099924,407424709680,369595322200,-74184251169,qD5,qE5,167604881376,41124980292,kE8,656933180052]⟩,⟨[Xgn,X0,X5,Xd,X7,X4,X2,X4e,Xh,X15,Xn,X4y,X35,Xj,X1ly,Xb,X55,X56],[4,qC9,191164609260,79013286948,qE3,qC2,62646569324,15213119546,272151310312,136343073272,351640199048,243916872520,-47362789683,qD7,qD8,55868293792,kG8,kK4]⟩,⟨[Xgn,X0,Xf5,Xc,X5,X7,X4,X1g,X2,Xq,X4e,Xh,X15,Xn,Xu,X4y,X19m,X4ra],[12,qC5,qD5,540344920708,356055015492,qE9,qC6,kB3,qH3,111736587584,7891212119,223340017412,45293685232,37725291688,125244593624,152302144984,33441780441,qE5]⟩,⟨[Xgn,X0,Xf5,Xc,X5,X7,X4,X1g,X2,Xq,X4e,Xh,X15,Xn,Xu,X4y,X3ff,X2fc],[12,qC5,qD5,540344920708,356055015492,qE9,qC6,kB3,qH3,111736587584,3762873512,223340017412,45293685232,37725291688,125244593624,152302144984,qE5,33441780441]⟩,⟨[Xgn,Xf5,Xc,X1,X7,X4,Xa,X8,Xk,Xq,X4e,X15,X39,Xn,Xu,X1i9,X1s,Xk1],[14,20467915314,404345928754,335362781780,54050974124,560000000140,15844294172,23723964362,73232864620,170586283296,332492986322,19526407693,14653644341,-126660704558,82699774335,-198396353596,-168000000000,7305300926]⟩,⟨[Xgn,Xf5,Xc,X1,X7,X4,Xa,X8,Xk,Xq,Xzc,X4e,X15,X39,Xn,Xu,X250,Xk1],[14,20467915314,404345928754,335362781780,54050974124,560000000140,15844294172,23723964362,73232864620,170586283296,168000000000,362889339918,19526407693,14653644341,-126660704558,82699774335,-198396353596,7305300926]⟩,⟨[Xgn,Xf5,Xc,X1,X7,X4,Xa,X8,Xk,Xq,X4e,X15,X39,Xn,Xu,X4rb,X2fd,Xk1],[14,20467915314,404345928754,335362781780,54050974124,560000000140,15844294172,23723964362,73232864620,170586283296,729285693514,19526407693,14653644341,-126660704558,82699774335,30396353596,168000000000,7305300926]⟩]
private theorem Ky:FQ.allOk 17 C1l=true:=by decide +kernel
@[reducible] private noncomputable def C1m:List FQ.C:=[⟨[Xgn,X0,Xc,X1,X1i,X7,Xe,X4,Xa,X8,Xk,X10,X6a,Xbb,X1d,Xwq,X1da,X4rc,X19n],[10,120000000000,313232843420,194386258598,38526018868,28140949845,10466888815,400000000100,11317352980,16945688830,135008221892,149413689504,61691849971,160857497964,kH5,14619939510,32364987583,5218072090,qO2]⟩,⟨[Xgn,X0,Xc,X1,X1i,X7,Xe,X4,Xa,X8,Xk,X10,X6a,Xbb,X1d,X1db,X1fp,X5m,X19n],[10,120000000000,313232843420,194386258598,38526018868,28140949845,10466888815,400000000100,11317352980,16945688830,135008221892,149413689504,85691378618,160857497964,kH5,qO2,14619939510,5218072090,qO2]⟩,⟨[Xgn,X0,Xc,X1,X1i,X7,Xe,X4,Xa,X8,Xk,X10,X6a,Xbb,X1d,Xwq,X1fq,X4rd,X19n],[10,120000000000,313232843420,194386258598,38526018868,28140949845,10466888815,400000000100,11317352980,16945688830,135008221892,149413689504,80451028245,160857497964,kH5,14619939510,32364987583,5218072090,qO2]⟩,⟨[Xgn,X0,X1,X7,Xe,X4,Xa,X8,X17y,X30,X1r,X1aa,Xsx,Xv,X4re,X37i,X4rf,Xi],[3,qW3,kH3,5302218509,200,qP3,qP2,qS0,340,480,kH2,340,588,-6280132889,64506575634,qU5,qU6,qX3]⟩,⟨[Xgn,Xc,X1,X7,Xe,X4,Xa,Xk,X2,X10,X1r,Xqr,X6a,X1d,X3o,Xwq,X1k5,X2kp,X19n],[6,168852347832,112603502058,16884569907,6280133289,240000000060,kE8,144596636556,10167413298,97704719904,19087358220,72000000000,177235553850,26288107079,6011150312,8771963706,138396288540,3130843254,24426179976]⟩,⟨[Xgn,Xc,X7,Xe,X4,Xa,X27,X2,Xr,X10,X1r,X6a,Xv,X3o,X2kp,X4j,Xik,X18m,X2n],[429,5114655879051,1527622092439,769404874252,17160000004290,293163231429,kO1,726970050807,3276013491891,kO1,8130681892254,2237209716456,-898059003127,5307007256344,223855292661,627195404979,1119276463305,-1193447157474,1716000000000]⟩,⟨[Xgn,Xc,X7,Xe,X4,Xa,X27,X2,Xr,X10,X1r,Xqr,X6a,Xv,X3o,X2kp,X4j,Xik,X1ny],[429,5114655879051,1527622092439,769404874252,17160000004290,293163231429,kO1,726970050807,3276013491891,kO1,8130681892254,2238552842526,8056104031404,-898059003127,5307007256344,223855292661,627195404979,1119276463305,2909447157474]⟩]
private theorem K1e:FQ.allOk 18 C1m=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCg1 {P:ℤ} (hp0:2048≤P):Rules53 .f P ⟨38232596897,40000003000,-39999997000,2093377763,29229907099,-31323284462,2093377563,0,12000000000,120,1131735298,1694568883,-21502191878,40000000010,1461993951,0,521807209⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hc
  have m:=h.q.hL
  have n:=h.q.he.1
  have t:=hz.hw
  have x:=h.pay.pole.1
  have o:=h.limit
  have d:=h.q.hr
  have u0:=h.q.hv.2
  have u4:=h.q.hv.1
  have u8:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using ubV hb0 (by omega) (-1)
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact j0 K0 0 ζ l u8 h.q.hK h.b0 h.cz h.pay.pos x h.oddLimit un ue yn ezr t0 l0 y0
  ·rcases h.noGPay with u7|⟨u7,v0⟩|u7
   ·exact g1 Kw 0 n u4 u0 h.b0 h.so hmin az t t0 u7
   ·rcases h.cash67 with y|⟨y,u1⟩;exact g0 Y8 0 u7 y;exact j0 K0 1 ζ l m h.b0 h.cz h.pay.floor re un ur hmin ezr erz az t t0 y0 u1
   ·rcases h.ucJ with ⟨y,u1⟩|⟨y,u1⟩|⟨y,u1,u5,u2⟩|⟨y,u1,u5,u2⟩|⟨y,u1,u5,u2⟩|⟨y,u1,u5,u2⟩|⟨y,u1,u5,u2⟩
    ·rcases h.cash67 with s|⟨s,u6⟩;exact g0 Y8 0 y s;exact j0 K0 2 ζ l m u4 h.b0 h.cz un hmin ez ezr erz az t t0 y0 u7 u6
    ·exact j0 K0 3 ζ l m u4 d h.b0 h.cz o x ut hmin ez ezr t0 y0 u7 u1
    ·rcases h.ucM with s|s|s|s|⟨s,u6⟩|s|s|s;exact g0 Y8 1 y s;exact p0 Y1 0 u1 s;exact j0 K0 4 ζ l m n u8 u4 h.b0 h.cz re ut hmin erz t0 y0 y u2 s;exact j0 K0 5 ζ l m n u4 u0 d h.b0 h.cz o ut hmin erz t0 y0 y s;exact j0 K0 6 ζ l m n d h.b0 h.cz o x un hmin ezr t t0 y0 s u6;exact j0 K0 7 ζ l m n u0 d h.b0 h.cz ut hmin ezr erz t0 y0 y u5 s;exact j0 K0 8 ζ l m n u0 d h.b0 h.cz o ut hmin ezr erz t0 y0 y s;exact j0 K0 9 ζ l m n d h.b0 h.cz o x un hmin ez ezr t t0 y0 s
    ·rcases h.zero67 with s|s|s|⟨s,u6⟩|s|s|s;exact g0 Y8 1 y s;exact p0 Y1 0 u1 s;rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;exact j0 K0 10 ζ l m n u8 h.b0 h.cz re ut hmin erz t t0 y0 y s j;exact j0 K0 11 ζ l m n u0 h.b0 h.cz o ut hmin ezr erz t t0 y0 y j;exact j0 K0 6 ζ l m n d h.b0 h.cz o x un hmin ezr t t0 y0 j u3;exact j0 K0 12 ζ l m n h.b0 h.cz x un hmin ezr erz t t0 y0 u5 u2 j;exact j0 K0 13 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 j;exact j0 K0 9 ζ l m n d h.b0 h.cz o x un hmin ez ezr t t0 y0 j;rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;exact j0 K0 14 ζ l m n h.b0 h.cz x re un ue hmin ezr t t0 y0 u6 j;exact j0 K0 11 ζ l m n u0 h.b0 h.cz o ut hmin ezr erz t t0 y0 y j;exact j0 K0 6 ζ l m n d h.b0 h.cz o x un hmin ezr t t0 y0 j u3;exact j0 K0 12 ζ l m n h.b0 h.cz x un hmin ezr erz t t0 y0 u5 u2 j;exact j0 K0 13 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 j;exact j0 K0 15 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 j;exact j0 K3 0 ζ l m n u8 d h.b0 h.cz x un hmin ezr t t0 y0 u2 s;rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;exact j0 K3 1 ζ l m n h.b0 h.cz re ut ue hmin ezr erz t0 y0 y s j;exact j0 K0 11 ζ l m n u0 h.b0 h.cz o ut hmin ezr erz t t0 y0 y j;exact j0 K0 6 ζ l m n d h.b0 h.cz o x un hmin ezr t t0 y0 j u3;exact j0 K0 12 ζ l m n h.b0 h.cz x un hmin ezr erz t t0 y0 u5 u2 j;exact j0 K0 13 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 j;exact j0 K0 15 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 j;exact j0 K3 2 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 s
    ·exact j0 K3 3 ζ l m u4 d h.b0 h.cz ut hmin ez ezr erz t0 y0 y u5 u2
    ·rcases h.zero67 with s|s|s|⟨s,u6⟩|s|s|s;exact g0 Y8 1 y s;exact p0 Y1 0 u1 s;rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;exact j0 K3 4 ζ l m n h.b0 h.cz re ut ue hmin erz t t0 y0 y s j;exact j0 K3 5 ζ l m n u4 h.b0 h.cz o ut hmin ez ezr erz t0 y0 y j;exact j0 K3 6 ζ l m n u4 h.b0 h.cz o x un hmin ezr erz t0 y0 j u3;exact j0 K3 7 ζ l m n u4 h.b0 h.cz x un hmin ez ezr t t0 y0 u2 j;exact j0 K3 8 ζ l m n u4 h.b0 h.cz o x un hmin ez ezr erz t0 y0 j;exact j0 K3 9 ζ l m n u4 h.b0 h.cz o x un hmin ez ezr t t0 y0 j;rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;exact j0 K3 10 ζ l m n h.b0 h.cz re ut ue hmin ezr erz t0 y0 y u6 j;exact j0 K3 5 ζ l m n u4 h.b0 h.cz o ut hmin ez ezr erz t0 y0 y j;exact j0 K0 6 ζ l m n d h.b0 h.cz o x un hmin ezr t t0 y0 j u3;exact j0 K3 11 ζ l m n u0 d h.b0 h.cz x un hmin ezr t t0 y0 u2 j;exact j0 K0 13 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 j;exact j0 K0 15 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 j;exact j0 K3 12 ζ l m n u0 d h.b0 h.cz x un hmin ezr t t0 y0 u2 s;rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;exact j0 K3 13 ζ l m n h.b0 h.cz x re un ue hmin ezr t t0 y0 s j;exact j0 K3 5 ζ l m n u4 h.b0 h.cz o ut hmin ez ezr erz t0 y0 y j;exact j0 K0 6 ζ l m n d h.b0 h.cz o x un hmin ezr t t0 y0 j u3;exact j0 K3 11 ζ l m n u0 d h.b0 h.cz x un hmin ezr t t0 y0 u2 j;exact j0 K0 13 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 j;exact j0 K0 15 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 j;exact j0 K3 2 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 s
    ·rcases h.zero67 with s|s|s|⟨s,u6⟩|s|s|s;exact g0 Y8 1 y s;exact p0 Y1 0 u1 s;rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;exact j0 K3 14 ζ l m n u8 h.b0 h.cz x un hmin ezr erz t t0 y0 s j;exact j0 K0 11 ζ l m n u0 h.b0 h.cz o ut hmin ezr erz t t0 y0 y j;exact j0 K0 6 ζ l m n d h.b0 h.cz o x un hmin ezr t t0 y0 j u3;exact j0 K3 15 ζ l m n u0 d h.b0 h.cz x un hmin ezr t t0 y0 u2 j;exact j0 K0 13 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 j;exact j0 K0 15 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 j;rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;exact j0 K0 14 ζ l m n h.b0 h.cz x re un ue hmin ezr t t0 y0 u6 j;exact j0 K1d 0 ζ l m n h.b0 h.cz o ut hmin ez ezr erz t t0 y0 y j;exact j0 K0 6 ζ l m n d h.b0 h.cz o x un hmin ezr t t0 y0 j u3;exact j0 K3 15 ζ l m n u0 d h.b0 h.cz x un hmin ezr t t0 y0 u2 j;exact j0 K0 13 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 j;exact j0 K0 15 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 j;exact j0 K1d 1 ζ l m n u0 d h.b0 h.cz x un hmin ezr t t0 y0 u2 s;rcases h.ucM with j|j|j|j|⟨j,u3⟩|j|j|j;exact g0 Y8 1 y j;exact p0 Y1 0 u1 j;exact j0 K3 1 ζ l m n h.b0 h.cz re ut ue hmin ezr erz t0 y0 y s j;exact j0 K0 11 ζ l m n u0 h.b0 h.cz o ut hmin ezr erz t t0 y0 y j;exact j0 K0 6 ζ l m n d h.b0 h.cz o x un hmin ezr t t0 y0 j u3;exact j0 K3 15 ζ l m n u0 d h.b0 h.cz x un hmin ezr t t0 y0 u2 j;exact j0 K0 13 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 j;exact j0 K0 15 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 j;exact j0 K3 2 ζ l m n u0 d h.b0 h.cz o x un hmin ezr t t0 y0 s
  ·have tf:4*(k-r+w)≤ -H:=by clear ζ;omega
   exact r0 K1y 0 ζ l m h.q.he.2 u8 h.b0 h.cz h.pay.pos ut uv uk hmin ez kwz tf y0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have s:=h.pay.pos
  have t:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have y:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,m⟩|⟨l,m⟩;rcases hf with x|x;rcases more (by clear ζ;omega) with j|j;exact f0 K9 0 ζ h.q.hc h.q.hL n h.q.hi h.q.ha h.b0 h.so h.cz s t un av hmin hg l m j;exact j0 K1d 2 ζ h.q.hc h.q.hL n h.q.hi h.q.hv.2 h.b0 h.so h.cz s t uv hmin hg l m j;rcases more (by clear ζ;omega) with j|j;exact f0 K9 0 ζ h.q.hc h.q.hL n h.q.hi h.q.ha h.b0 h.so h.cz s t un av hmin hg l m j;exact j0 K1d 2 ζ h.q.hc h.q.hL n h.q.hi h.q.hv.2 h.b0 h.so h.cz s t uv hmin hg l m j;exact j0 K1d 3 ζ h.q.hL n h.q.hi h.b0 h.so h.cz s t uv cm hmin ie gr her l m
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pos
  have m:=h.q.he.2
  have n:=h.q.hi
  have x:=h.pay.pole.1
  have o:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact j1 K1e 0 ζ o m n h.q.ha h.b0 h.so h.cz l x un av hmin hg hs lmu wax0 wax1 j;exact f0 K9 1 ζ o m n h.b0 h.cz l x un uv hmin hg hk hs lmu wax0 wax1 j
   ·rcases nu with j|j;exact j1 K1e 1 ζ o m n h.q.ha h.b0 h.so h.cz l x un av hmin hg hs wax0 wax1 wax3 j;exact f0 K9 2 ζ o m n h.b0 h.cz l x un uv hmin hg hk hs wax0 wax1 wax3 j
   ·rcases nu with j|j;exact j1 K1e 2 ζ o m n h.q.ha h.b0 h.so h.cz l x un av hmin hg hs lmu wax0 wax3 j;exact f0 K9 3 ζ o m n h.b0 h.cz l x un uv hmin hg hk hs lmu wax0 wax3 j
   ·rcases h.vCases with j|⟨j,u6,u7,u8,u9,u4⟩
    ·exact j1 K1e 3 ζ o n h.b0 h.so h.cz l x h.oddLimit ur ue yn hmin hk g0x0 wax0 wax2 j
    ·have vr:=hv j
     obtain s|s:=h.byR74 0;exact FQ.f2 K11 0 m vr s;exact j0 K1d 4 ζ o n h.b0 h.so h.cz l x hmin ie hk g0x0 wax0 wax2 j u4 s
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j
   ·exact j1 K1e 4 ζ m n h.b0 h.so h.cz l un ut av ue cm hmin hs rv lmu g0x0 y j
   ·rcases uca nuq with s|⟨s,u1⟩
    ·exact f0 K9 4 ζ m n h.b0 h.cz l x un uv cm hmin hk hs lmu g0x0 y j s
    ·rcases h.bucket hg with u0|⟨u0,d⟩|⟨u0,d⟩|⟨u0,d⟩
     ·exact FQ.f2 K11 1 hmin g0x0 u0
     ·rcases h.vCases with u2|⟨u2,v0,v1,v2,v3,u5⟩
      ·exact f0 K9 5 ζ n h.q.hK h.b0 h.cz l x ur ue hmin hk g0x0 y j s u1 d u2
      ·have vr:=hv u2
       obtain u3|u3:=h.byR74 0;exact FQ.f2 K11 0 m vr u3;exact f0 K9 6 ζ n h.b0 h.so h.cz l x hmin ie hk g0x0 y s u1 d u2 u5 u3
     ·exact j1 K1e 5 ζ m h.b0 h.so h.cz l h.pay.floor ut uv av ue hmin hk rv y s u1 u0 d
     ·exact j1 K1e 6 ζ m h.b0 h.so h.cz l h.pay.floor ut uv av ue cm hmin hk rv y s u1 d
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.hc
  have m:=h.q.he.2
  have n:=h.q.hv.2
  have s:=h.q.hv.1
  have x:=h.q.ha
  have u0:=h.pay.floor
  have u3:=high.w2
  have u6:=h.pay.pole.1
  have u7:=h.pay.pos
  have u8:=h.q.hL
  have u9:=h.q.hi
  have y1:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=y1;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=y1;have:=j;omega
  have htri:2∣3*r-2*G-e:=by have:=y1;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=y1;omega
  have hrp:2∣r-G-e:=by have:=y1;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact g1 Kw 1 s n x h.b0 h.so hmin hg hw j wax0
   ·exact g1 Kw 2 s n x h.b0 h.so hmin hg hw j wax0
   ·exact f0 K9 7 ζ l m s h.b0 h.cz u7 u6 un av hmin hg la hw j wax0 wax1 wax2
   ·obtain o|o:=ubV hgre (by decide) (-718);obtain u1|u1:=ubS y1 (by decide) 922;exact f0 K9 8 ζ l u8 u9 h.b0 h.so h.cz u7 u6 un uv hg ie j wax0 wax1 o u1;obtain d|d:=ubV h4 (by decide) 384;exact j0 K1d 5 ζ l u8 u9 h.b0 h.so h.cz u7 u6 un uv ie g0x0 wax0 wax1 u1 d;obtain t|t:=ubV hgap (by decide) 102;exact f0 K9 9 ζ l u8 u9 n h.b0 h.so h.cz u7 u6 uv hg ie j wax0 wax1 d t;exact f0 K9 10 ζ l u8 m u9 h.b0 h.cz u7 u6 un uv av hg la j wax0 wax1 t;exact f0 K9 11 ζ l u8 m u9 h.b0 h.cz u7 u6 un av hmin hg la j wax0 wax1 o
   ·exact f0 K9 12 ζ l m u9 h.b0 h.cz u7 u6 un uv av hmin hg la j wax0 wax1 wax3
   ·exact f0 K9 13 ζ l u8 m u9 h.b0 h.so h.cz u7 u6 un av hmin hg la j wax0 wax2
   ·rcases h.ubv high with ⟨o,v0⟩|⟨o,v0,v1,u5⟩|⟨o,v0,v1,u5⟩|⟨o,v0,v1,u5,k4⟩|⟨o,v0,v1,u5,k4⟩
    ·rcases h.cash67 with u1|⟨u1,u2⟩
     ·exact g0 Y8 0 o u1
     ·obtain d|d:=h.byT74 686
      ·rcases h.vCases with t|⟨t,k0,k5,k6,k1,k2⟩;obtain u4|u4:=step53 i 0;exact f0 K9 14 ζ l m x h.b0 h.cz u0 av hmin lm j g0x0 wax0 wax1 wax2 u2 t u4;exact f0 K9 15 ζ l m x h.b0 h.cz av hmin lm j g0x0 wax0 wax1 wax2 u2 d t u4;exact g0 Y8 0 o k1
      ·obtain t|t:=ubV h4 (by decide) 768
       ·exact f0 Ks 0 ζ l m s n h.b0 h.cz u0 av lm j u3 g0x0 wax0 wax1 wax2 d t
       ·obtain u4|u4:=ubV hgap (by decide) 342;exact f0 Ks 1 ζ l m n h.b0 h.cz u0 av lm j u3 g0x0 wax0 wax1 wax2 d t u4;obtain y8|y8:=ubV hwke (by decide) 2224;exact g1 Kw 3 m s n x lm j g0x0 wax0 u4 y8;obtain y9|y9:=ubV hkpe (by decide) 428;exact g1 Kw 4 s x ie lm j g0x0 wax0 u4 y8 y9;obtain w0|w0:=ubV hgap (by decide) 343;rcases h.vCases with v4|⟨v4,l6,l7,l8,k7,l9⟩;exact f0 Ks 2 ζ l m n h.b0 h.cz u0 av lm j g0x0 wax0 wax1 wax2 u2 y9 w0 v4;exact FQ.f2 K11 2 un d k7;obtain v4|v4:=ubV hkpe (by decide) 429;exact g1 Kw 5 s n x ie lm j g0x0 wax0 w0 v4;obtain y2|y2:=ubV hgap (by decide) 344;rcases h.vCases with v5|⟨v5,m0,m1,m2,k8,m3⟩;exact f0 Ks 3 ζ l m n h.b0 h.cz u0 av lm j g0x0 wax0 wax1 wax2 u2 v4 y2 v5;exact FQ.f2 K11 2 un d k8;obtain v5|v5:=ubV hwke (by decide) 2237;exact g1 Kw 6 m s n x lm j g0x0 wax0 y2 v5;obtain y3|y3:=h.byH74 129;exact p1 K1q 0 j g0x0 wax0 y2 v5 y3;obtain k3|k3:=ubV hkpe (by decide) 433;exact g1 Kw 7 h.q.he.1 s x ie lm j g0x0 wax0 y3 k3;obtain w1|w1:=ubV hgap (by decide) 347;rcases h.vCases with v6|⟨v6,m4,m5,m6,k9,m7⟩;exact f0 Ks 4 ζ l m n h.b0 h.cz u0 av lm j g0x0 wax0 wax1 wax2 u2 y3 w1 v6;exact FQ.f2 K11 2 un d k9;obtain v6|v6:=ubV hkpe (by decide) 434;exact g1 Kw 8 s n x ie lm j g0x0 wax0 w1 v6;obtain y4|y4:=ubV hrp (by decide) (-349);obtain v7|v7:=ubV hwke (by decide) 2263;exact g1 Kw 9 m s n x lm g0x0 wax0 y4 v7;obtain w3|w3:=h.byH74 130;exact t1 K1t 0 g0x0 wax0 y4 v7 w3;obtain v2|v2:=h.byT74 702;rcases h.vCases with v3|⟨v3,m8,m9,n0,l0,n1⟩;exact f0 Ks 5 ζ l m x h.b0 h.cz u0 av lm j g0x0 wax0 wax1 wax2 u2 w3 v2 v3;exact FQ.f2 K11 2 un d l0;obtain v3|v3:=ubV h4 (by decide) 786;exact f0 Ks 6 ζ l m s h.b0 h.cz u0 av ie lm j u3 g0x0 wax0 wax1 wax2 v2 v3;obtain w4|w4:=ubV hkpe (by decide) 437;exact g1 Kw 10 h.q.he.1 s x ie lm j g0x0 wax0 v3 w4;obtain w5|w5:=ubS y1 (by decide) 699;exact p1 K1q 1 m hg j wax0 v3 w4 w5;obtain w6|w6:=ubV hwke (by decide) 2276;rcases h.vCases with v8|⟨v8,n2,n3,n4,l1,n5⟩;exact f0 Ks 7 ζ l m n h.b0 h.cz u0 av lm j g0x0 wax0 wax1 wax2 u2 w5 w6 v8;exact FQ.f2 K11 3 un v2 l1;obtain v8|v8:=ubV hkpe (by decide) 438;exact f0 Ks 8 ζ l s h.b0 h.cz u0 un av ie j u3 g0x0 wax0 wax1 wax2 v2 w6 v8;obtain w7|w7:=ubV hgap (by decide) 351;rcases h.vCases with v9|⟨v9,n6,n7,n8,l2,n9⟩;exact f0 Ks 9 ζ l m n h.b0 h.cz u0 av lm j g0x0 wax0 wax1 wax2 u2 v8 w7 v9;exact FQ.f2 K11 3 un v2 l2;obtain v9|v9:=ubV hkpe (by decide) 439;exact g1 Kw 11 s n x ie lm j g0x0 wax0 w7 v9;obtain y5|y5:=ubV hgap (by decide) 352;rcases h.vCases with y0|⟨y0,q0,q1,q2,l3,q3⟩;exact f0 Ks 10 ζ l m n h.b0 h.cz u0 av lm j g0x0 wax0 wax1 wax2 u2 v9 y5 y0;exact FQ.f2 K11 3 un v2 l3;obtain y0|y0:=ubV hwke (by decide) 2289;exact g1 Kw 12 m s n x lm j g0x0 wax0 y5 y0;obtain w8|w8:=h.byH74 132;exact p1 K1q 2 j g0x0 wax0 y5 y0 w8;obtain w9|w9:=ubV hgap (by decide) 355;exact f0 Ks 11 ζ l m n h.b0 h.cz u0 av lm j u3 g0x0 wax0 wax1 wax2 u2 w8 w9;exact f0 Ks 12 ζ l m s h.b0 h.cz u0 av ie lm j u3 g0x0 wax0 wax1 wax2 u2 w9;rcases h.vCases with v7|⟨v7,q4,q5,q6,l4,q7⟩;exact f0 Ks 13 ζ l m n h.b0 h.cz u0 av lm j g0x0 wax0 wax1 wax2 u2 v6 y4 v7;exact FQ.f2 K11 2 un d l4
    ·obtain u1|u1:=step53 p 6773;exact f0 Ks 14 ζ l s n h.b0 h.cz ut hmin ie j g0x0 wax0 wax1 wax2 o v1 u5 u1;obtain d|d:=h.byH74 128;rcases h.vCases with t|⟨t,k0,k5,k6,k1,k2⟩;obtain u4|u4:=step53 i 0;exact f0 Ks 15 ζ l x h.b0 h.cz ut hmin lm j g0x0 wax0 wax1 wax2 o v1 u5 t u4;exact f0 Ky 0 ζ l m x h.b0 h.cz ut lm j g0x0 wax0 wax1 wax2 o u1 d t u4;exact f0 Ky 1 ζ l m n h.b0 h.cz u6 hmin j u3 g0x0 wax0 wax1 wax2 u5 t k0 k2;obtain t|t:=ubV hkpe (by decide) 430;exact f0 Ky 2 ζ l s x h.b0 h.cz ut j u3 g0x0 wax0 wax1 wax2 o v0 u5 d t;exact f0 Ky 3 ζ l s n x h.b0 h.cz ut j u3 g0x0 wax0 wax1 wax2 o v1 u5 t
    ·rcases h.vCases with u1|⟨u1,u2,q8,q9,s0,s1⟩;exact f0 Ky 4 ζ l m x h.b0 h.cz ut hmin lm j g0x0 wax0 wax1 wax2 o v0 u5 u1;exact t1 K1t 1 m u9 u3 v1 u1 u2
    ·exact f0 Ky 5 ζ l s n h.b0 h.cz ut hmin ie lm j g0x0 wax0 wax1 wax2 o v0 u5
    ·exact f0 Ky 5 ζ l s n h.b0 h.cz ut hmin ie lm j g0x0 wax0 wax1 wax2 o v0 u5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact f0 Ky 6 ζ l u8 m s h.b0 h.cz u0 ut av hmin ie lm j u3 g0x0 wax0 y7
    ·exact f0 Ky 7 ζ l u8 m s h.b0 h.cz u0 ut av hmin ie lm j u3 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact f0 Ky 8 ζ u8 m u9 h.b0 h.cz u7 u6 un av hmin lm la j u3 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact f0 Ky 9 ζ u8 m u9 h.b0 h.cz u7 u6 un av cm hmin lm la j u3 g0x0 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact f0 Ky 10 ζ u8 m u9 h.b0 h.cz u7 u6 un av hmin lm la j u3 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofF12863x411tr11

section ProofsLocalPay72PriceProofF12863x215tr0
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C1n:List FQ.C:=[⟨[X3d,X2m,Xof],[1,2,1]⟩,⟨[Xym,X18f,X18g],[2,1,1]⟩,⟨[Xw,X18h,X18i],[2,1,1]⟩,⟨[X25,Xho,Xtf],[2,1,1]⟩]
private theorem K1n:FQ.allOk 2 C1n=true:=by decide +kernel
@[reducible] private noncomputable def C1o:List FQ.C:=[⟨[X27q,Xek,X10u,X10t,X27r],[1,-4,4,4,4]⟩]
private theorem K1z:FQ.allOk 5 C1o=true:=by decide +kernel
@[reducible] private noncomputable def C1p:List FQ.C:=[⟨[X1,Xdx,Xdy,X188,X140],[4,4,4,1,4]⟩,⟨[Xw,X7,Xxq,Xxg,Xrw,Xo,X1mp],[19,6,8,2,3,3,12]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩]
private theorem K1l:FQ.allOk 6 C1p=true:=by decide +kernel
@[reducible] private noncomputable def C1q:List FQ.C:=[⟨[X1,X7,X22,X1f,X4f,X5s,X5t,X1ju,X5u],[1,51,43,2,2,1,4,1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X8y,X4l,X40,Xr7],[14,6,1,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X8y,X4l,X40,Xr8],[14,6,1,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X8y,X40,Xrt,X1j6],[56,24,4,8,8,8,-4,-1,20]⟩]
private theorem K1o:FQ.allOk 8 C1q=true:=by decide +kernel
@[reducible] private noncomputable def C1r:List FQ.C:=[⟨[Xcx,X0,X1,X6k,X6,X3,Xa,X8,Xk,X1r,Xm,Xf,X2e,X4,Xj,X18],[5,kB7,31440004830,401,13407575855,50,kE9,kF0,43168499412,37401537685,43168499011,56831493489,-44068391021,kF1,kJ0,kF2]⟩,⟨[Xcx,X0,Xp,Xz,Xc,X4a,X6,X3,Xa,X2,Xl,X2i,X2s,Xi,Xb,X10y],[4,qA2,qA5,qB1,100538429124,kB8,qB0,40,qG0,qG2,9382795024,qS1,qA6,150617192976,qJ7,qU7]⟩,⟨[Xcx,X0,Xp,Xz,X1,X4a,X6,X3,Xa,X2,X2s,Xi,Xb,Xds,Xwj,X4b],[2,qL6,qM6,qQ3,kH7,802,qS2,20,qC4,kH8,qQ4,qW2,qS3,54960612074,11426545602,22732597556]⟩,⟨[Xcx,X0,Xp,Xz,X1,X6,X3,Xa,X2,X2i,X2s,Xi,Xb,Xds,Xwj,X4b],[2,qL6,qM6,qQ3,kH7,qS2,20,qC4,kH8,802,qQ4,qW2,qS3,54960612074,11426545602,kH9]⟩,⟨[Xcx,X0,Xp,Xz,Xc,X5,X7,Xe,X3,Xa,X2,Xl,X87,X2s,Xb,X92],[4,qA2,qA5,qB1,56303876932,113459810720,44234552192,54960612876,40,qG0,qG2,53617347216,qU7,qA6,qJ7,119416641912]⟩,⟨[Xcx,X0,Xp,Xz,Xc,X7,Xe,X3,Xa,Xl,X2i,X2s,Xi,Xo,X52,X10y],[4,qA2,qA5,qB1,96109424236,kK6,kI0,40,qG0,13811799912,kI1,qA6,85567925800,kB9,qH0,qU7]⟩,⟨[Xcx,X0,Xp,Xz,X1,X4a,X6,X3,Xa,X2s,Xi,Xo,Xds,X52,Xwj,X4b],[1,kF3,kJ1,kJ2,25134607281,401,2681515171,10,qD0,kJ3,39999997000,qS3,27480306037,qZ4,5713272801,11366298778]⟩,⟨[Xcx,X0,Xp,Xz,Xc,X5,X7,Xe,X3,Xa,Xl,X87,X2s,Xo,X52,X92],[4,qA2,qA5,qB1,56303876932,113459810720,44234552192,54960612876,40,qG0,53617347216,qU7,qA6,kB9,qH0,119416641912]⟩,⟨[Xcx,X0,Xp,Xz,Xc,X1,X6,X3,Xa,X17,X1w,X2s,Xi,Xds,Xwj,X18l],[2,qL6,qM6,qQ3,22732597556,27536617006,qS2,20,qC4,9495416160,kH9,qQ4,qW2,qG2,5743396213,kF4]⟩,⟨[Xcx,X0,Xp,Xz,Xc,X6,X3,Xa,X17,X1w,Xl,X2i,X2s,Xi,Xyo,X10y],[4,qA2,qA5,qB1,100538429124,qB0,40,qG0,6725716928,kB8,9382795024,qS1,qA6,150617192976,qH0,qU7]⟩,⟨[Xcx,X0,Xp,Xz,Xc,X1,X6,X3,Xa,X17,X1w,X2s,Xi,Xds,Xyo,Xwj],[2,qL6,qM6,qQ3,22732597556,27536617006,qS2,20,qC4,3362858464,kH9,qQ4,qW2,qG2,kF4,5743396213]⟩,⟨[Xcx,X0,Xp,Xz,X1,X6,X3,Xa,X8,X87,X2s,X1j,Xel,Xo,X3z,X2o],[4,qA2,qA5,qB1,100538430728,qB0,40,qG0,qH0,qU7,qA6,qX4,54960612876,qS1,109921224148,119416641912]⟩,⟨[Xcx,X0,Xp,Xz,X1,X6,X3,Xa,X8,X4i,X2s,X1j,Xo,X3z,Xhc,X27s],[1,kF3,kJ1,kJ2,13768308503,2681515171,10,qD0,qZ4,11366299179,kJ3,5780606216,kH8,22853091204,11486792426,qU7]⟩]
private theorem Kx:FQ.allOk 15 C1r=true:=by decide +kernel
@[reducible] private noncomputable def C1s:List FQ.C:=[⟨[Xcx,X0,Xp,Xz,X1,X6,X3,Xs,Xk,Xr,X8l,Xl,Xm,X48,Xx,Xb,X5o],[3,17076961839,2857503264,306453861,14751172828,8044545513,30,57577342317,9384939153,12695495892,qD0,57577341114,24863576997,16302574213,957232710,4791959640,57577342317]⟩,⟨[Xcx,X0,Xp,Xz,X1,X5,X6,X3,X8,Xk,Xm,Xf,X16,X48,Xx,X72,X2c],[4,qA2,qA5,qB1,qZ5,36364015516,qB0,40,qH0,qW7,48803732516,57204417502,35217668774,qD1,qA6,qC4,qC8]⟩,⟨[Xcx,X0,Xp,Xz,X9,X5,Xg,X6,X3,Xs,X2,Xl,Xf,X48,Xx,Xb,X4d],[4,qA2,qA5,qB1,22906636888,10466921492,qW7,qB0,40,qC8,qG2,qM7,92422086276,qD1,qA6,qJ7,qC4]⟩,⟨[Xcx,X0,Xp,Xz,X5,Xg,X6,X3,Xs,X8,X2,Xm,Xf,X48,Xx,X89,X4o],[4,qA2,qA5,qB1,12885570736,22203412924,qB0,40,9101181720,1779896230,4352661466,27875353052,58567426316,qD1,qA6,63751673,718863153]⟩,⟨[Xcx,X0,Xp,Xz,X9,Xg,X6,X3,X2,Xl,Xm,Xf,X48,Xx,Xb,X2z,X45],[4,qA2,qA5,qB1,9847027882,26645674352,qB0,40,21809178744,qM7,10418835774,68943641496,qD1,qA6,15676621048,11739222390,qC4]⟩,⟨[Xcx,X0,Xp,Xz,X5,X6,X3,Xs,X8,Xk,Xl,Xm,Xf,X16,X48,Xx,X5x],[12,qG3,qG4,qH8,19179315308,qH4,120,qD6,18397673088,99454307988,qU8,146411197548,101265891916,82086587792,qO4,qH9,qD0]⟩,⟨[Xcx,X0,Xp,Xz,X5,Xg,X6,X3,Xs,X2,Xl,Xm,Xf,X48,Xx,Xb,X6x],[24,qG8,qG5,qI0,38358630616,kO2,qJ8,240,qD6,96023460636,qS4,97344626472,qL7,qL8,qI1,59228114460,qD0]⟩,⟨[Xcx,X0,Xp,Xz,X9,X1,Xg,X6,X3,X2,Xf,X16,X48,Xx,Xb,X54,X2c],[4,qA2,qA5,qB1,17035659412,qZ5,48803732516,qB0,40,qG2,87826142260,4595944016,qD1,qA6,qJ7,qC4,qC8]⟩,⟨[Xcx,X0,Xp,Xz,X9,Xd,Xg,X6,X3,Xs,X2,Xf,X16,X48,Xx,Xb,X4d],[4,qA2,qA5,qB1,16398142682,qM7,qW7,qB0,40,qC8,qG2,87188625530,5233460746,qD1,qA6,qJ7,qC4]⟩,⟨[Xcx,X0,Xp,Xz,Xg,X6,X3,Xs,X2,Xm,Xf,X48,Xx,Xb,X2h,X89,X4o],[4,qA2,qA5,qB1,28646198292,qB0,40,9101181720,10795446834,21432567684,58567426316,qD1,qA6,4662889138,6442785368,63751673,718863153]⟩,⟨[Xcx,X0,Xp,Xz,X9,Xg,X6,X3,X2,Xm,Xf,X48,Xx,Xb,X2z,X2v,X45],[4,qA2,qA5,qB1,6340685867,27920707812,qB0,40,19896628554,12331385964,67668608036,qD1,qA6,13764070858,9826672200,63751673,718863153]⟩,⟨[Xcx,X0,Xp,Xz,Xd,Xg,X6,X3,Xs,X2,Xm,Xf,X48,Xx,Xb,X2h,X5x],[12,qG3,qG4,qH8,qU8,91676245446,qH4,120,qD6,41949091452,54734952102,qP4,qO4,qH9,23551418364,13414758034,qD0]⟩,⟨[Xcx,X0,Xp,Xz,Xd,Xg,X6,X3,Xs,X2,Xm,Xf,X48,Xx,Xb,X2h,X6x],[24,qG8,qG5,qI0,qS4,214657083932,qJ8,240,qD6,115202775944,78165311164,qL7,qL8,qI1,78407429768,26829516068,qD0]⟩,⟨[Xcx,X0,Xp,Xz,X1,Xg,X6,X3,X2,Xm,Xf,X48,Xx,Xb,X2h,X57,X2c],[4,qA2,qA5,qB1,qZ5,45573528272,qB0,40,13345513754,18882500764,qO5,qD1,qA6,7212956058,6442785368,qC4,qC8]⟩,⟨[Xcx,X0,Xp,Xz,Xd,Xg,X6,X3,Xs,X2,Xm,Xf,X48,Xx,Xb,X2h,X4o],[4,qA2,qA5,qB1,qM7,30558748482,qB0,40,qC8,13983030484,18244984034,qO5,qD1,qA6,7850472788,7080302098,qC4]⟩,⟨[Xcx,X0,Xp,Xz,Xg,X6,X3,X2,X10,Xm,Xf,X48,Xx,Xb,X2v,X2h,X4m],[4,qA2,qA5,qB1,35290711962,qB0,40,14983292454,4913336100,9874717914,67668608036,qD1,qA6,8850734758,309418478,7170988408,473196348]⟩]
private theorem K6:FQ.allOk 16 C1s=true:=by decide +kernel
@[reducible] private noncomputable def C1t:List FQ.C:=[⟨[Xcx,X0,Xp,Xz,Xd,Xg,X6,X3,Xs,X2,Xm,Xf,X48,Xx,Xb,X2h,X4u],[12,qG3,qG4,qH8,qU8,91676245446,qH4,120,qD6,41949091452,54734952102,qP4,qO4,qH9,23551418364,13414758034,qD0]⟩,⟨[Xcx,X0,Xp,Xz,Xd,Xg,X6,X3,Xs,X2,Xm,Xf,X48,Xx,Xb,X2h,X59],[24,qG8,qG5,qI0,qS4,214657083932,qJ8,240,qD6,115202775944,78165311164,qL7,qL8,qI1,78407429768,26829516068,qD0]⟩,⟨[Xcx,X0,Xp,Xz,X1,X5,X6,X3,X8,Xk,Xm,Xf,X48,Xx,X2v,X83,X54],[340,1935389008420,323850369920,34731437580,2748166334960,3130072236600,911715158140,3400,521267404160,4539624805180,5009193636620,3473234179540,438007912525,108486373800,54783039424,1760883390580,11739220786]⟩,⟨[Xcx,X0,Xp,Xz,X1,X5,Xg,X6,X3,X2,Xm,Xf,X48,Xx,Xb,X83,X57],[4,qA2,qA5,qB1,qZ5,12885570736,23478446384,qB0,40,6902728386,25325286132,qO5,qD1,qA6,770170690,qC8,qC4]⟩,⟨[Xcx,X0,Xp,Xz,Xg,X1i,X6,X3,X1e,X2,Xm,Xf,X48,Xx,Xb,X2v,X4m],[4,qA2,qA5,qB1,28119723554,4913336100,qB0,40,4714320358,19896628554,12331385964,67668608036,qD1,qA6,13764070858,309418478,473196348]⟩,⟨[Xcx,X0,Xp,Xz,X1,X5,Xg,X6,X3,X2,Xm,Xf,X48,Xx,Xb,X83,X4u],[12,qG3,qG4,qH8,11827196140,23004415688,78261487412,qH4,120,28534333418,68149710136,qP4,qO4,qH9,10136660330,qD6,qD0]⟩,⟨[Xcx,X0,Xp,Xz,X1,X5,Xg,X6,X3,X2,Xm,Xf,X48,Xx,Xb,X83,X59],[24,qG8,qG5,qI0,8002095760,46008831376,kO3,qJ8,240,88373259876,kO4,qL7,qL8,qI1,51577913700,qD6,qD0]⟩,⟨[Xcx,X0,Xp,Xz,X5,Xg,X6,X3,X8,Xk,Xl,Xm,Xf,X48,Xx,X2z,X73],[4,qA2,qA5,qB1,50741278576,1275035064,qB0,40,qH0,7122921088,qM7,35789475062,68943641496,qD1,qA6,11739222390,qC4]⟩,⟨[Xcx,X0,Xp,Xz,X9,X1,X5,Xg,X6,X3,X2,Xf,X48,Xx,Xb,X54,X2c],[4,qA2,qA5,qB1,21631603428,qZ5,9191888032,48803732516,qB0,40,qG2,92422086276,qD1,qA6,qJ7,qC4,qC8]⟩,⟨[Xcx,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,Xs,X2,Xf,X48,Xx,Xb,X4d],[4,qA2,qA5,qB1,21631603428,10466921492,qM7,qW7,qB0,40,qC8,qG2,92422086276,qD1,qA6,qJ7,qC4]⟩,⟨[Xcx,X0,Xp,Xz,X9,Xd,X6,X3,Xs,X1e,X2,Xf,X48,Xx,Xb,Xi,X4o],[4,qA2,qA5,qB1,23478446384,qM7,qB0,40,qC8,48803732516,qG2,qO5,qD1,qA6,qJ7,36489968068,qC4]⟩,⟨[Xcx,X0,Xp,Xz,Xg,X6,X3,X1e,X2,X1r,Xf,X48,Xx,Xb,X2t,Xi,X45],[44,250462106972,41910047872,4494656628,387394356514,117986667524,440,139993624442,349781621338,9453076720,734901611676,56683376915,14039413080,282323486682,kK7,290196644648,6260918608]⟩,⟨[Xcx,X0,Xp,Xz,X9,Xd,X6,X3,Xs,X1e,X2,Xf,X48,Xx,Xb,Xi,X5x],[12,qG3,qG4,qH8,78261487412,qU8,qH4,120,qD6,146411197548,kI2,qP4,qO4,qH9,kI3,109469904204,qD0]⟩,⟨[Xcx,X0,Xp,Xz,Xd,Xg,X6,X3,Xs,X1e,X2,Xf,X48,Xx,Xb,Xi,X6x],[24,qG8,qG5,qI0,qS4,kO3,qJ8,240,qD6,kO4,193368087108,qL7,qL8,qI1,156572740932,156330622328,qD0]⟩,⟨[Xcx,X0,Xp,Xz,Xg,X6,X3,X1e,X2,X1r,Xf,X48,Xx,Xb,Xi,X57,X2c],[4,qA2,qA5,qB1,39130742904,qB0,40,18774171332,28952457118,qZ5,qO5,qD1,qA6,22819899422,37765001528,qC4,qC8]⟩,⟨[Xcx,X0,Xp,Xz,X9,X5,Xd,X6,X3,Xs,X1e,X2,Xf,X48,Xx,Xb,X4d],[4,qA2,qA5,qB1,54783039424,10466921492,qM7,qB0,40,qC8,qW7,qG2,92422086276,qD1,qA6,qJ7,qC4]⟩]
private theorem K8:FQ.allOk 16 C1t=true:=by decide +kernel
@[reducible] private noncomputable def C1u:List FQ.C:=[⟨[Xcx,X0,Xp,Xz,Xg,X6,X3,Xs,X1e,X2,Xl,Xf,X48,Xx,Xb,Xi,X4o],[4,qA2,qA5,qB1,24753479844,qB0,40,qC8,24050252672,qG2,qM7,qO5,qD1,qA6,qJ7,36489968068,qC4]⟩,⟨[Xcx,X0,Xp,Xz,Xg,X6,X3,Xs,X1e,X2,Xl,Xf,X48,Xx,Xb,Xi,X5x],[12,qG3,qG4,qH8,82086587792,qH4,120,qD6,64324609756,kI2,qU8,qP4,qO4,qH9,kI3,109469904204,qD0]⟩,⟨[Xcx,X0,Xp,Xz,Xg,X6,X3,Xs,X1e,X2,Xl,Xf,X48,Xx,Xb,Xi,X6x],[24,qG8,qG5,qI0,kO2,qJ8,240,qD6,97344626472,193368087108,qS4,qL7,qL8,qI1,156572740932,156330622328,qD0]⟩,⟨[Xcx,X0,Xp,Xz,Xg,X6,X3,X1e,X2,X1r,Xf,X48,Xx,Xb,X2t,Xi,X4m],[44,250462106972,41910047872,4494656628,387394356514,117986667524,440,139993624442,349781621338,9453076720,734901611676,56683376915,14039413080,282323486682,kK7,290196644648,6260918608]⟩,⟨[Xcx,X0,Xp,Xz,Xg,X6,X3,Xs,X1e,X2,Xl,Xf,X48,Xx,Xb,Xi,X4u],[12,qG3,qG4,qH8,82086587792,qH4,120,qD6,64324609756,kI2,qU8,qP4,qO4,qH9,kI3,109469904204,qD0]⟩,⟨[Xcx,X0,Xp,Xz,Xg,X6,X3,Xs,X1e,X2,Xl,Xf,X48,Xx,Xb,Xi,X59],[24,qG8,qG5,qI0,kO2,qJ8,240,qD6,97344626472,193368087108,qS4,qL7,qL8,qI1,156572740932,156330622328,qD0]⟩,⟨[Xcx,X0,Xp,Xz,X1,X6,X3,X8,X8l,X48,Xx,X2t,X1j,X6t,Xo,X3z,X5c],[100,569232061300,95250108800,10215128700,1668842577292,268151517100,1000,147347171024,248615474,127582779255,31907757000,19192447439,3999999700000,1535395795120,1614384111588,2652068366505,4283426438920]⟩,⟨[Xcx,X0,Xp,Xz,X9,X6,X3,Xs,X8,Xk,Xl,Xm,Xf,X16,X48,Xx,X4d],[4,qA2,qA5,qB1,17673176142,qB0,40,qC8,qH0,1846842956,qM7,qW7,54037189534,38384896742,qD1,qA6,qC4]⟩,⟨[Xcx,X0,Xp,Xz,Xg,X6,X3,X1e,X2,Xl,Xm,Xf,X48,Xx,Xb,X2y,X45],[20,qL9,qO6,qS5,188333122365,53630303420,200,3591361345,109045893720,6375167300,52094178870,344718207480,25765171325,qS6,78383105240,1173922239,2739151891]⟩,⟨[Xcx,X0,Xp,Xz,X5,X6,X3,Xs,X8,Xk,Xl,Xm,Xf,X16,X48,Xx,X6x],[24,qG8,qG5,qI0,38358630616,qJ8,240,qD6,kI4,198908615976,qS4,292822395096,202531783832,kO2,qL8,qI1,qD0]⟩,⟨[Xcx,X0,Xp,Xz,X1,X5,Xg,X6,X3,X2,Xm,Xf,X48,Xx,Xb,X57,X2c],[4,qA2,qA5,qB1,qZ5,12885570736,39130742904,qB0,40,6902728386,25325286132,qO5,qD1,qA6,770170690,qC4,qC8]⟩,⟨[Xcx,X0,Xp,Xz,X5,Xd,Xg,X6,X3,Xs,X2,Xm,Xf,X48,Xx,Xb,X4o],[4,qA2,qA5,qB1,14160604196,qM7,23478446384,qB0,40,qC8,6902728386,25325286132,qO5,qD1,qA6,770170690,qC4]⟩,⟨[Xcx,X0,Xp,Xz,X5,Xd,Xg,X6,X3,Xs,X2,Xm,Xf,X48,Xx,Xb,X5x],[12,qG3,qG4,qH8,26829516068,qU8,78261487412,qH4,120,qD6,28534333418,68149710136,qP4,qO4,qH9,10136660330,qD0]⟩,⟨[Xcx,X0,Xp,Xz,X5,Xd,Xg,X6,X3,Xs,X2,Xm,Xf,X48,Xx,Xb,X6x],[24,qG8,qG5,qI0,53659032136,qS4,kO3,qJ8,240,qD6,88373259876,kO4,qL7,qL8,qI1,51577913700,qD0]⟩,⟨[Xcx,X0,Xp,Xz,Xg,X6,X3,X1e,X2,Xl,Xm,Xf,X48,Xx,Xb,X2y,X4m],[20,qL9,qO6,qS5,188333122365,53630303420,200,3591361345,109045893720,6375167300,52094178870,344718207480,25765171325,qS6,78383105240,1173922239,2739151891]⟩,⟨[Xcx,X0,Xp,Xz,X5,Xd,Xg,X6,X3,Xs,X2,Xm,Xf,X48,Xx,Xb,X4u],[12,qG3,qG4,qH8,26829516068,qU8,78261487412,qH4,120,qD6,28534333418,68149710136,qP4,qO4,qH9,10136660330,qD0]⟩]
private theorem Ka:FQ.allOk 16 C1u=true:=by decide +kernel
@[reducible] private noncomputable def C1v:List FQ.C:=[⟨[Xcx,X0,Xp,Xz,X5,Xd,Xg,X6,X3,Xs,X2,Xm,Xf,X48,Xx,Xb,X59],[24,qG8,qG5,qI0,53659032136,qS4,kO3,qJ8,240,qD6,88373259876,kO4,qL7,qL8,qI1,51577913700,qD0]⟩,⟨[Xcx,X0,Xp,Xz,X9,X1,X5,Xg,X1i,X6,X3,X27,X30,Xf,X48,Xx,X26],[4,qA2,qA5,qB1,35615208092,10733363722,115677301784,9102562246,7697787348,qB0,40,32090228,24562317398,137838644892,12722460701,qA6,qZ4]⟩,⟨[Xcx,X0,Xp,Xz,Xc,X1,X7,Xe,X3,X27,X2,X87,X2s,Xi,Xb,X8p,X2z],[6,34153923678,5715006528,612907722,162533991744,89473968,15252270418,31341361444,60,kK7,48342021777,37773251260,1914465420,114634536224,39143185233,244311587606,123329716042]⟩,⟨[Xcx,X0,Xp,Xz,Xc,X1,X7,Xe,X3,X2,X87,X2s,Xi,Xb,X8p,X2z,X2v],[6,34153923678,5715006528,612907722,159012225027,37654985616,10556581462,26645672488,60,48342021777,37773251260,1914465420,133417292048,39143185233,281877099254,123329716042,1173922239]⟩,⟨[Xcx,X0,Xp,Xz,Xc,X1,X7,Xe,X3,X2,X87,X2s,Xi,Xb,X8p,X2z,X2t],[12,qG3,qG4,qH8,318024450054,51831526452,28939311184,qO5,120,kI2,89242261975,qH9,235529991056,kI3,602884939808,207528690784,kK7]⟩,⟨[Xcx,X0,Xp,Xz,Xc,X1,X7,Xe,X3,X2,X87,X2s,Xi,Xb,X8p,X2z,X2y],[2,qL6,qM6,qQ3,53004075009,4725513612,6127576574,11490606916,20,kH8,15199799840,qQ4,34037566336,qS3,99176465258,35892473174,qD0]⟩,⟨[Xcx,X0,Xp,Xz,Xc,X1,X6,X3,X1w,X2i,X2s,Xi,X41,X6i,X26,Xvn,X10y],[4,qA2,qA5,qB1,102095075888,3139042192,qB0,40,139378975836,qW7,qA6,qX4,90318521496,qC8,qG0,128360912,qU7]⟩,⟨[Xcx,X0,Xp,Xz,Xc,X1,X6,X3,X1w,X2s,Xi,X41,X6i,X26,Xds,Xwj,Xsj],[2,qL6,qM6,qQ3,34471819946,18145239094,qS2,20,69689487918,qQ4,qW2,45287621660,3913074130,qC4,16575717998,1830322083,64180456]⟩,⟨[Xjk,Xy,X1k,X1,X7,Xe,X4,Xa,X2,Xr,X37,X1o,Xh,X87,Xt7,Xb,Xl7],[4,qA5,qB1,36266976420,kK6,kI0,40,qG0,7577539828,49300949380,qA2,127236331256,50078776332,24529988485,qA6,1444982132,kI1]⟩,⟨[Xjk,Xy,X1k,X9,X7,Xe,X4,Xa,X17,X37,X1o,Xh,X87,Xt7,X2d,Xi,Xl7],[4,qA5,qB1,36266976420,kK6,kI0,40,qG0,qS1,qA2,127236331256,13811799912,24529988485,qA6,qH0,85567925800,kI1]⟩,⟨[Xjk,Xy,X1k,X9,X1,X7,Xe,X4,Xa,X2,Xr,X37,X1o,Xh,X46,Xmo,X161],[4,qA5,qB1,2889964264,112988106764,kK6,kI0,40,qG0,qH0,kB9,qA2,47625236648,47188812068,kI1,1236145739,qA6]⟩,⟨[Xjk,X0,X9,X1,Xe,X4,Xa,X2,X1w,X30,Xh,Xv,X3o,X1v,Xmp,Xt6,X1fg],[2,qL6,22221655764,25991405005,qS2,20,qC4,kF4,6643507332,9725974745,2817732402,-257789034,27865070115,27377570206,qM6,qQ3,qQ4]⟩,⟨[Xjk,X0,Xy,X1k,X9,X1,X7,Xe,X4,Xa,Xh,X1v,Xa5,X163,Xqt,Xo,X52],[4,qA2,qA5,qB1,30310145228,165179020408,kK6,kI0,40,qG0,99379725712,54755140412,kI5,qA6,kI1,kB9,qH0]⟩,⟨[Xjk,X0,Xy,X5,X7,Xe,X4,Xa,X8,Xh,X1v,X7b,X18,X5i,Xn3,Xo,Xyj],[2,qL6,qM6,52601572662,21527514282,26890544624,20,qC4,kF4,25039388166,27377570206,-5446325829,qQ3,qQ4,59118559142,qG2,57939035514]⟩]
private theorem Kb:FQ.allOk 16 C1v=true:=by decide +kernel
@[reducible] private noncomputable def C1w:List FQ.C:=[⟨[Xcx,X0,Xp,Xz,X4a,Xe,X3,Xa,X2,Xnd,Xl,X2s,Xi,Xb,Xds,X5o,Xpp,X92],[2,qL6,qM6,qQ3,85249337088,qS2,20,qC4,kH8,kH7,45706182408,qQ4,12841690224,qS3,9254429666,kH7,kH7,128875044318]⟩,⟨[Xjk,Xy,X1k,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X37,X1o,Xh,Xt7,X2g,Xfq],[5,kF1,kJ0,45302725008,30582113155,20811814929,34219390784,50,kE9,kF0,56909993076,45826676457,kB7,97943178794,17295745407,kF2,23136074165,45826676457]⟩,⟨[Xjk,Xy,X1k,X9,X1,X12,X7,Xe,X4,Xa,X8,Xk,Xq,X37,X1o,X87,Xt7,Xfq],[20,qO6,qS5,kD6,90163189656,60379033696,qY5,qM0,200,qC8,qW8,213082605204,kD7,qL9,317737277848,23136074165,qS6,kD8]⟩,⟨[Xjk,Xy,X1k,X9,X1,X12,X7,Xe,X4,Xa,Xq,X37,X1o,Xt7,X2d,Xi,X2g,Xfq],[5,kF1,kJ0,62598470415,13286367748,18969997692,20811814929,34219390784,50,kE9,26856678765,kB7,97943178794,kF2,kF0,36265743099,23136074165,45826676457]⟩,⟨[Xjk,Xy,X1k,X9,X1,X12,X7,Xe,X4,Xa,Xq,X37,X1o,X87,Xt7,X2d,Xi,Xfq],[20,qO6,qS5,kD6,90163189656,131406568764,qY5,qM0,200,qC8,107426715060,qL9,317737277848,23136074165,qS6,qW8,71027535068,kD8]⟩,⟨[Xjk,X0,X9,X1,X7,Xe,X4,Xa,X2,Xr,X1o,Xh,Xv,Xj,Xdo,Xtx,X162,X3m],[1,kF3,722491066,8344253039,1107251222,3788766393,10,qD0,qZ4,qS3,26116762201,11797203017,kI5,kJ1,kJ2,qZ6,kJ3,qZ6]⟩,⟨[Xjk,X0,X9,X1,X7,Xe,X4,Xa,X2,Xr,X1o,Xh,Xv,Xty,X7n,X18,Xg1,X3m],[1,kF3,722491066,8344253039,1107251222,3788766393,10,qD0,qZ4,qS3,26116762201,11797203017,kI5,qZ6,kJ1,kJ2,kJ3,qZ6]⟩,⟨[Xjk,X0,X9,X1,X7,Xe,X4,Xa,X2,Xr,X1o,Xh,Xv,Xxm,X7n,X9b,Xuq,X3m],[1,kF3,722491066,8344253039,1107251222,3788766393,10,qD0,qZ4,qS3,26116762201,11797203017,kI5,qZ6,kJ1,kJ2,kJ3,qZ6]⟩,⟨[Xjk,X1,X7,Xe,X4,Xa,X17,X2,Xr,X37,Xh,Xv,Xt8,Xpa,X6v,Xr9,X3m,X125],[1,9066744105,1107251222,3788766393,10,qD0,722491066,qZ4,12325237345,kF3,12519694083,kI5,kJ1,kJ2,2603696410,kJ3,qZ6,7301346601]⟩,⟨[Xjk,X9,X1,Xe,X4,Xa,X2,X1w,X30,Xh,Xv,X3o,Xpa,X6v,Xr9,X4j,X76,X1s],[2,22221655764,25991405005,qS2,20,qC4,kF4,6643507332,9725974745,2817732402,-257789034,27865070115,qQ3,5207392820,qQ4,qM6,3395078274,-11384641226]⟩,⟨[Xjk,X9,X1,Xe,X4,Xa,X2,X1w,X30,Xh,Xv,X3o,Xpa,Xr9,X4j,X76,X8o,X2n],[6,66664967292,77974215015,16089091026,60,kK7,9198836544,19930521996,29177924235,8453197206,-773367102,83595210345,612907722,1914465420,5715006528,10185234822,-4237537234,qL6]⟩,⟨[Xjk,X9,X1,Xe,X4,Xa,X2,X1w,X30,X37,Xh,Xv,X3o,Xpa,Xr9,X3m,X4j,Xc2],[2,8641342668,32781561553,qS2,20,qC4,kF4,6643507332,9725974745,6177248406,16398045498,-257789034,21074913567,qQ3,qQ4,3395078274,qM6,5207392820]⟩,⟨[Xjk,X0,X1k,X5,X7,Xe,X4,Xa,X8,Xk,Xq,X1o,Xh,X7k,Xn,X4t,Xj,X9q],[4,qA2,qB1,164321704466,43055028564,53781089248,40,qG0,qH0,112899648390,59118559142,63481977872,50078776332,56759511886,-59118559142,18076866099,qA5,qA6]⟩,⟨[Xjk,X0,Xy,X1k,Xd,X12,X6,X4,Xa,X2,Xq,X1o,Xh,Xn,Xa5,X163,Xm4,X5l],[24,qG8,qG5,qI0,555145442720,88986259820,qJ8,240,9391377912,kI4,104381827288,58205331744,300472657992,-193368087108,63657745701,qI1,466159267404,1458848685080]⟩,⟨[Xjk,X0,Xy,X1k,X9,X1,X6,X4,Xa,X8,Xh,Xn,X1v,Xa5,X163,Xqt,Xo,X5b],[4,qA2,qA5,qB1,45465210800,260538418728,qB0,40,qG0,qH0,qX4,kB8,145685533844,-8813678525,qA6,qM0,qS1,kB8]⟩,⟨[Xjk,X0,Xy,X1k,X9,X1,X7,Xe,X4,Xa,X8,X1o,Xh,Xn,Xa5,X163,Xo,Xmz],[20,qL9,qO6,qS5,71939631532,268617439784,qY5,qM0,200,qC8,qW8,kD9,kD7,qU0,qS7,qS6,322280145180,kD8]⟩]
private theorem Kt:FQ.allOk 17 C1w=true:=by decide +kernel
@[reducible] private noncomputable def C1x:List FQ.C:=[⟨[Xjk,X0,Xy,X1k,X9,X1,X7,Xe,X4,Xa,X17,Xr,X1o,Xn,Xa5,X163,X2d,X7m],[20,qL9,qO6,qS5,kD6,90163189656,qY5,qM0,200,qC8,143825895052,kD7,kD9,qU0,qS7,qS6,qW8,kD8]⟩,⟨[Xjk,X0,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X1o,X39,Xn,Xnh,Xj,Xdo,Xg1],[20,qL9,310772915356,29784155960,162135152744,95007388772,200,qC8,qW8,213082605204,kD7,kD9,60379033696,qU0,qS7,qO6,qS5,qS6]⟩,⟨[Xjk,X0,Xy,X5,X12,X7,Xe,X4,Xa,X8,Xq,X1o,Xh,Xn,X7b,X18,X5i,Xwr],[4,qA2,qA5,126688488336,94392728016,43055028564,53781089248,40,qG0,qH0,21485343012,177001001644,50078776332,-115878071028,18076866099,qB1,qA6,113519023772]⟩,⟨[Xjk,X0,Xy,X9,X1,X6,X4,Xa,X8,Xn,X1v,X7b,X18,X5i,Xn3,Xi,Xo,Xs1],[4,qA2,qA5,50078776332,100538430728,qB0,40,qG0,qH0,kB8,145685533844,-8813678525,qB1,qA6,qM0,qX4,qS1,kB8]⟩,⟨[Xjk,X0,Xy,X9,X1,X6,X4,Xa,X8,X1o,Xn,X7b,X18,X5i,Xi,Xo,Xi9,Xzo],[8,45538564904,7620008704,100157552664,201076861456,21452121368,80,3130459304,12265115392,19401777248,-64456029036,21219248567,817210296,2552620560,319999976000,kO5,qS1,qM0]⟩,⟨[Xjk,X0,Xy,X9,X1,X7,Xe,X4,Xa,X17,X1o,Xn,X7b,X18,X5i,Xi,X2d,X7m],[20,qL9,qO6,kD6,90163189656,qY5,qM0,200,qC8,322280145180,kD9,qU0,qS7,qS5,qS6,kD7,qW8,kD8]⟩,⟨[Xjk,X0,Xy,X1,X7,Xe,X4,Xa,X8,X1o,Xh,Xn,X7b,X18,X5i,X1j,X75,Xo],[20,qL9,qO6,340557071316,qY5,qM0,200,qC8,qW8,kD9,kD6,qU0,qS7,qS5,qS6,-71939631532,qU0,322280145180]⟩,⟨[Xjk,X0,X1k,X9,X1,X6,X4,X1g,Xq,Xh,X15,Xn,Xu,X1v,X4g,Xj,X5g,X28],[12,qG3,qH8,68387773548,315002726100,qH4,120,96270684,49124634796,235146955492,130205038000,364583841248,48932093428,372612951732,-72627759663,qG4,qH9,4599418272]⟩,⟨[Xjk,X0,X1k,X5,X12,X6,X4,X2,X1o,X15,Xu,X4g,Xj,X5g,Xb,X5p,Xs2,Xpb],[44,250462106972,4494656628,35996755192,605805574132,117986667524,440,354508159698,114557762172,179216076676,431959819772,-96950463775,41910047872,14039413080,287050025042,68157344104,866397304536,17217526172]⟩,⟨[Xjk,X0,X1k,X6,X4,X2,Xh,Xn,X1v,X4g,Xj,X5g,Xb,X6c,X3u,Xbc,Xi,X1dc],[124,705847756012,12666759588,332507881204,1240,999068450058,1399846605448,3393126000298,8483661353368,-1348590214755,118110134912,39565618680,808959161482,2317759819818,107536618048,2165164358974,3560153022552,166551116884]⟩,⟨[Xjk,X0,X1k,X9,X1,X6,X4,X2,Xn,X1v,X4g,Xj,X5g,Xb,X6c,Xbc,Xi,X1dd],[4,qA2,qB1,114534805368,100538430728,qB0,40,qG2,kH9,100220337128,-8813678525,qA5,qA6,qJ7,kH9,87188627394,qX4,qG0]⟩,⟨[Xjk,X0,X1k,X1,X6,X4,X8,Xh,Xn,X1v,X4g,Xj,X5g,X3u,Xbc,X1j,X75,Xo],[4,qA2,qB1,304438399876,qB0,40,qH0,236769791840,76769789756,208294719924,-16639826785,qA5,qA6,qC4,186691015508,-76769803840,68943641496,qS1]⟩,⟨[Xjk,X0,X1k,X1,X6,X4,X2,X15,Xn,X1v,X4g,Xj,X5g,Xb,X34,X6b,Xi,Xbc],[36,204923542068,3677446332,500574883660,96534546156,360,290052130662,300744703608,831798776484,953415002244,-149758441065,34290039168,11486792520,234859111398,256025092400,7043533434,1836895653080,298362923964]⟩,⟨[Xjk,X0,X1k,X9,X5,X6,X4,X2,Xh,X15,Xn,X1v,X4g,Xj,X5g,Xb,X55,X56],[12,qG3,qH8,229160323676,4475089716,qH4,120,kI2,484475053716,229160292608,564548125056,376720500916,-73397925135,qG4,qH9,kI3,146411197548,4695688956]⟩,⟨[Xjk,X0,Xy,X1k,X9,X1,X6,X4,X1g,X2,Xq,Xh,X15,Xn,Xu,X1v,X70,Xqq],[12,qG3,qG4,qH8,99050562028,25239374964,qH4,120,4695688956,18397673088,kB9,109429522724,53548066800,113148975712,79594881908,176371105460,35832413487,qH9]⟩,⟨[Xjk,X0,Xy,X1k,X9,X1,X6,X4,X1g,X2,Xq,Xh,X15,Xn,Xu,X1v,X161,Xa6],[12,qG3,qG4,qH8,99050562028,25239374964,qH4,120,4695688956,18397673088,kB9,109429522724,53548066800,113148975712,79594881908,176371105460,qH9,35832413487]⟩]
private theorem Kc:FQ.allOk 17 C1x=true:=by decide +kernel
@[reducible] private noncomputable def C1y:List FQ.C:=[⟨[Xjk,Xy,X1k,X9,X1,X7,Xe,X4,Xa,X8,Xq,X15,X39,Xn,Xu,X7r,X1s,X3p],[24,qG5,qI0,383052570214,133215334914,107741965791,39429954705,240,9391377912,kI4,kO5,16245724627,66334187595,-146509071786,102007825182,-166085894320,-136615694712,qI1]⟩,⟨[Xjk,Xy,X1k,X9,X1,X7,Xe,X4,Xa,X8,Xq,X15,X39,Xn,Xu,X8o,X2n,X3p],[24,qG5,qI0,383052570214,133215334914,107741965791,39429954705,240,9391377912,kI4,kO5,16245724627,66334187595,-146509071786,102007825182,-120547329416,45538564904,qI1]⟩,⟨[Xjk,Xy,X1k,X9,X1,X7,Xe,X4,Xa,X8,Xq,X15,X39,Xn,Xu,Xdp,Xc2,X3p],[24,qG5,qI0,383052570214,133215334914,107741965791,39429954705,240,9391377912,kI4,kO5,16245724627,66334187595,-146509071786,102007825182,29470199608,qG8,qI1]⟩]
private theorem K1r:FQ.allOk 17 C1y=true:=by decide +kernel
@[reducible] private noncomputable def C1z:List FQ.C:=[⟨[Xjk,X0,X9,X1,X12,X7,Xe,X4,Xa,X8,Xk,Xq,X1o,Xv,Xj,Xdo,Xsh,X162,X3n],[5,kB7,62598470415,22540797414,15094758424,25439029762,38846605617,50,kE9,kF0,53270651301,44613562532,50972716397,qS7,kF1,kJ0,kC0,kF2,kC0]⟩,⟨[Xjk,X0,X9,X1,X12,X7,Xe,X4,Xa,X8,Xk,Xq,X1o,Xv,Xsi,X7n,X18,Xg1,X3n],[5,kB7,62598470415,22540797414,15094758424,25439029762,38846605617,50,kE9,kF0,53270651301,44613562532,50972716397,qS7,kC0,kF1,kJ0,kF2,kC0]⟩,⟨[Xjk,X0,X9,X1,X12,X7,Xe,X4,Xa,X8,Xk,Xq,X1o,Xv,Xyk,X7n,X9b,Xuq,X3n],[5,kB7,62598470415,22540797414,15094758424,25439029762,38846605617,50,kE9,kF0,53270651301,44613562532,50972716397,qS7,kC0,kF1,kJ0,kF2,kC0]⟩,⟨[Xjk,X9,X1,X12,X7,Xe,X4,Xa,X8,Xq,X30,X37,Xh,X1d,Xmq,Xot,X6v,X1np,X3n],[18,102403567120,187999757570,120948918470,31055833647,79323106725,180,7043533434,27596509632,69853977730,40245098736,102461771034,122950926374,52475653749,17145019584,1838723166,237669431580,5743396260,47700724050]⟩]
private theorem K1p:FQ.allOk 18 C1z=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCg0:Rules53 .f 128 ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩:=by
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
  have u1:=h.q.hv.1
  have u2:=h.q.hi
  have u5:=h.q.hv.2
  have u8:=h.q.he.1
  have u9:=h.pay.pos
  have v0:=h.q.he.2
  have v1:=h.pay.pole.1
  have v5:=hz.hw
  have y9:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact r0 Kx 0 ζ m u2 h.q.hs h.bi h.cz u9 v1 un ue ezr erz t0 l0 x0 y0
  ·rcases h.fix with j|⟨j,y4,y5⟩
   ·rcases h.ucJ with ⟨u0,u3⟩|⟨u0,u3⟩|⟨u0,u3,v3,u6⟩|⟨u0,u3,v3,u6⟩|⟨u0,u3,v3,u6⟩|⟨u0,u3,v3,u6⟩|⟨u0,u3,v3,u6⟩
    ·exact g0 Yd 0 j u0
    ·exact j0 K6 0 ζ m n s u2 h.bi h.cz d un uv rb ez ezr t0 y0 j u3
    ·rcases h.ucM with l|l|l|l|⟨l,v8⟩|l|l|l;exact g0 Yd 0 j l;exact p0 Y1 0 u3 l;exact j0 K6 1 ζ m n s u2 u1 h.bi h.cz v1 un ezr erz v5 t0 y0 u6 l;exact j0 K6 2 ζ m n s u8 u1 y h.bi h.cz d ut ez erz t0 y0 j l;exact j0 K6 3 ζ m n s u1 y h.bi h.cz d v1 ut ezr erz t0 y0 l v8;exact j0 K6 4 ζ m n s u8 y h.bi h.cz ut ez ezr erz t0 y0 j v3 l;exact j0 K6 5 ζ m n s u1 h.bi h.cz d v1 un ez ezr erz v5 t0 y0 l;exact j0 K6 6 ζ m n s u1 y h.bi h.cz d ut ez ezr erz t0 y0 j l
    ·rcases h.zero66 with l|l|l|l;exact g0 Yd 0 j l;exact p0 Y1 0 u3 l;rcases h.zero67 with t|t|t|⟨t,v2⟩|t|t|t;exact g0 Yd 0 j t;exact p0 Y1 0 u3 t;rcases h.ucM with x|x|x|x|⟨x,u7⟩|x|x|x;exact g0 Yd 0 j x;exact p0 Y1 0 u3 x;exact j0 K6 7 ζ m n s u8 u2 y h.bi h.cz ut erz v5 t0 y0 j t x;exact j0 K6 8 ζ m n s u8 u5 y h.bi h.cz d ut erz v5 t0 y0 j x;exact j0 K6 9 ζ m n s y h.bi h.cz d ut ezr erz t0 y0 j l x u7;exact j0 K6 10 ζ m n s u8 y h.bi h.cz ut ezr erz t0 y0 j v3 u6 x;exact j0 K6 11 ζ m n s u5 y h.bi h.cz d ut ezr erz t0 y0 j l x;exact j0 K6 12 ζ m n s u5 y h.bi h.cz d ut ezr erz t0 y0 j l x;rcases h.ucM with x|x|x|x|⟨x,u7⟩|x|x|x;exact g0 Yd 0 j x;exact p0 Y1 0 u3 x;exact j0 K6 13 ζ m n s u2 y h.bi h.cz ut ezr erz t0 y0 j l v2 x;exact j0 K6 8 ζ m n s u8 u5 y h.bi h.cz d ut erz v5 t0 y0 j x;exact j0 K6 14 ζ m n s u5 y h.bi h.cz d ut ezr erz t0 y0 j l u7;exact j0 K6 10 ζ m n s u8 y h.bi h.cz ut ezr erz t0 y0 j v3 u6 x;exact j0 K6 11 ζ m n s u5 y h.bi h.cz d ut ezr erz t0 y0 j l x;exact j0 K6 12 ζ m n s u5 y h.bi h.cz d ut ezr erz t0 y0 j l x;exact j0 K6 15 ζ m n s y h.bi h.cz ut av ezr erz t0 y0 j u6 l t;exact j0 K8 0 ζ m n s u5 y h.bi h.cz d ut ezr erz t0 y0 j l t;exact j0 K8 1 ζ m n s u5 y h.bi h.cz d ut ezr erz t0 y0 j l t;rcases h.zero67 with t|t|t|⟨t,v2⟩|t|t|t;exact g0 Yd 0 j t;exact p0 Y1 0 u3 t;exact j0 K8 2 ζ m n s u2 u1 h.bi h.cz v1 un ezr erz t0 y0 u6 l t;exact j0 K8 3 ζ m n s u2 u1 y h.bi h.cz ut ezr erz t0 y0 j l v2;exact j0 K8 4 ζ m n s y h.q.ha h.bi h.cz re ut ezr erz t0 y0 j u6 t;exact j0 K8 5 ζ m n s u2 u1 y h.bi h.cz ut ezr erz t0 y0 j l t;exact j0 K8 6 ζ m n s u2 u1 y h.bi h.cz ut ezr erz t0 y0 j l t
    ·exact j0 K8 7 ζ m n s u1 y h.bi h.cz v1 un ez ezr erz t0 y0 v3 u6
    ·rcases h.vCases with l|⟨l,v8,v9,y6,y7,y8⟩
     ·rcases h.noGPay with t|⟨t,v2⟩|t;exact FQ.f8 K1o 0 u8 u1 u5 h.b0 h.so az v5 t0 t;exact g0 Yd 0 j t;rcases h.zero67 with x|x|x|⟨x,u7⟩|x|x|x;exact g0 Yd 0 j x;exact p0 Y1 0 u3 x;rcases h.ucM with o|o|o|o|⟨o,y1⟩|o|o|o;exact g0 Yd 0 j o;exact p0 Y1 0 u3 o;exact j0 K8 8 ζ m n s u8 u2 u1 y h.bi h.cz ut erz t0 y0 j x o;exact j0 K8 9 ζ m n s u8 u1 u5 y h.bi h.cz d ut erz t0 y0 j o;exact j0 K8 10 ζ m n s u8 u5 h.bi h.cz d re ut erz t0 y0 j l y1;exact j0 K8 11 ζ m n s y h.bi h.cz re ut ue erz t0 y0 j u6 l o;exact j0 K8 12 ζ m n s u8 u5 h.bi h.cz d re ut erz t0 y0 j l o;exact j0 K8 13 ζ m n s u5 y h.bi h.cz d re ut erz t0 y0 j l o;rcases h.ucM with o|o|o|o|⟨o,y1⟩|o|o|o;exact g0 Yd 0 j o;exact p0 Y1 0 u3 o;exact j0 K8 14 ζ m n s y h.bi h.cz re ut ue erz t0 y0 j l u7 o;exact j0 K8 15 ζ m n s u8 u1 u5 h.bi h.cz d re ut erz t0 y0 j o;exact j0 Ka 0 ζ m n s y h.bi h.cz d re ut ez erz t0 y0 j l y1;exact j0 K8 11 ζ m n s y h.bi h.cz re ut ue erz t0 y0 j u6 l o;exact j0 Ka 1 ζ m n s y h.bi h.cz d re ut ez erz t0 y0 j l o;exact j0 Ka 2 ζ m n s y h.bi h.cz d re ut ez erz t0 y0 j l o;exact j0 Ka 3 ζ m n s y h.bi h.cz re ut ue erz t0 y0 j u6 l x;exact j0 Ka 4 ζ m n s y h.bi h.cz d re ut ez erz t0 y0 j l x;exact j0 Ka 5 ζ m n s y h.bi h.cz d re ut ez erz t0 y0 j l x
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      exact j0 Ka 6 ζ m n s u2 h.bi h.cz v1 rb t0 y0 u6 l v8 y8 ve vr
    ·rcases h.zero67 with l|l|l|⟨l,v8⟩|l|l|l;exact g0 Yd 0 j l;exact p0 Y1 0 u3 l;rcases h.ucM with t|t|t|t|⟨t,v2⟩|t|t|t;exact g0 Yd 0 j t;exact p0 Y1 0 u3 t;exact j0 K8 8 ζ m n s u8 u2 u1 y h.bi h.cz ut erz t0 y0 j l t;exact j0 Ka 7 ζ m n s u8 h.bi h.cz d v1 un ez ezr erz v5 t0 y0 t;exact j0 K6 3 ζ m n s u1 y h.bi h.cz d v1 ut ezr erz t0 y0 t v2;exact j0 Ka 8 ζ m n s y h.bi h.cz re ut ez ezr erz t0 y0 j u6 t;exact j0 K6 5 ζ m n s u1 h.bi h.cz d v1 un ez ezr erz v5 t0 y0 t;exact j0 Ka 9 ζ m n s u1 h.bi h.cz d v1 un ez ezr erz v5 t0 y0 t;rcases h.ucM with t|t|t|t|⟨t,v2⟩|t|t|t;exact g0 Yd 0 j t;exact p0 Y1 0 u3 t;exact j0 Ka 10 ζ m n s u2 u1 y h.bi h.cz ut ezr erz t0 y0 j v8 t;exact j0 K6 8 ζ m n s u8 u5 y h.bi h.cz d ut erz v5 t0 y0 j t;exact j0 Ka 11 ζ m n s u1 u5 y h.bi h.cz d ut ezr erz t0 y0 j v2;exact j0 Ka 8 ζ m n s y h.bi h.cz re ut ez ezr erz t0 y0 j u6 t;exact j0 Ka 12 ζ m n s u1 u5 y h.bi h.cz d ut ezr erz t0 y0 j t;exact j0 Ka 13 ζ m n s u1 u5 y h.bi h.cz d ut ezr erz t0 y0 j t;exact j0 Ka 14 ζ m n s y h.bi h.cz re ut ez ezr erz t0 y0 j u6 l;exact j0 Ka 15 ζ m n s u1 u5 y h.bi h.cz d ut ezr erz t0 y0 j l;exact j0 Kb 0 ζ m n s u1 u5 y h.bi h.cz d ut ezr erz t0 y0 j l
   ·rcases h.cash67 with u0|⟨u0,u3⟩;exact g0 Yd 1 j u0;exact j0 Kb 1 ζ m n s u8 u2 u1 y h.q.ha h.bi h.cz y9 ur erz t0 y0 u3
  ·have tf:4*(k-r+w)≤ -128:=by clear ζ;omega
   rcases h.vCases with j|⟨j,y4,y5,w0,w1,y3⟩
   ·rcases h.fix with u0|⟨u0,u3,v3⟩;obtain l|l:=h.byR74 15;exact t1 K1l 0 u1 ez kwz tf l;obtain t|t:=ubV hb0 (by decide) (-2);exact r0 Kx 1 ζ m n s v0 h.q.hK h.bi h.cz u9 ut ez kwz y0 j u0 t;rcases h.ucJ with ⟨x,u7⟩|⟨x,u7⟩|⟨x,u7,v4,v7⟩|⟨x,u7,v4,v7⟩|⟨x,u7,v4,v7⟩|⟨x,u7,v4,v7⟩|⟨x,u7,v4,v7⟩;exact g0 Yd 0 u0 x;obtain o|o:=ubS (ubj a) (by decide) 0;obtain u4|u4:=step53 w 0;exact r0 Kx 2 ζ m n s u2 h.q.hK h.bi h.cz u9 ut y0 j u0 l t u4;exact f0 Kt 0 ζ m n s h.q.hK h.so h.cz u9 ut ay ez y0 j u0 l u7 o u4;obtain u4|u4:=step53 w 0;exact r0 Kx 3 ζ m n s u2 h.bi h.cz u9 ut kwz y0 j u0 l t u4;exact r0 Kx 4 ζ m n s v0 u1 h.b0 h.so h.cz u9 ut ez tf y0 u0 u4;exact j0 Kb 2 ζ m n s v0 u2 h.b0 h.so h.cz y9 ut tf y0 j u0 u7 v4;exact j0 Kb 3 ζ m n s v0 u2 h.b0 h.so h.cz ut tf y0 j u0 u7 v4 v7;exact j0 Kb 2 ζ m n s v0 u2 h.b0 h.so h.cz y9 ut tf y0 j u0 u7 v4;exact j0 Kb 4 ζ m n s v0 u2 h.b0 h.so h.cz ut tf y0 j u0 u7 v4 v7;exact j0 Kb 5 ζ m n s v0 u2 h.b0 h.so h.cz ut tf y0 j u0 u7 v4 v7;rcases h.uCases with l|⟨l,v8,v9,y6,y7⟩;obtain t|t:=h.byR74 15;exact t1 K1l 0 u1 ez kwz tf t;obtain x|x:=h.byT74 0;exact FQ.f2 K1n 0 u0 l x;obtain o|o:=ubV hb0 (by decide) (-2);exact r0 Kx 5 ζ m n s v0 h.b0 h.so h.cz u9 ez kwz y0 j l x o;obtain u4|u4:=step53 w 0;exact r0 Kx 6 ζ m n s u2 h.q.hK h.bi h.cz u9 y0 j l t x o u4;exact r0 Kx 7 ζ m n s v0 u1 h.b0 h.so h.cz u9 ez tf y0 l x u4;rcases h.cash67 with t|⟨t,v2⟩;exact g0 Yd 1 u0 t;obtain x|x:=h.byR74 15;exact t1 K1l 0 u1 ez kwz tf x;obtain o|o:=step53 T 15;obtain u4|u4:=h.byT74 3;obtain v6|v6:=ubV hb0 (by decide) (-2);exact j0 Kb 6 ζ m n s v0 u2 h.bi h.cz uk kwz y0 j l v9 v2 u4 v6;obtain y2|y2:=step53 T 10;exact j0 Kb 7 ζ m n s v0 u2 h.bi h.cz uk y0 j l v9 v2 x v6 y2;exact r0 Kx 8 ζ m n s v0 u2 h.bi h.cz u9 um uk y0 j x v6 y2;exact FQ.f2 K1n 1 l o u4;obtain u4|u4:=h.byT74 3;exact FQ.f2 K1n 2 um o u4;obtain v6|v6:=ubV hb0 (by decide) (-2);exact r0 Kx 9 ζ m n s v0 h.bi h.cz u9 um uk ez kwz y0 j u4 v6;exact r0 Kx 10 ζ m n s v0 u2 h.bi h.cz u9 um uk y0 j x u4 v6
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
    rcases h.neg hz with u0|⟨u0,u3⟩;exact r0 Kx 11 ζ m n s u2 h.bi h.cz u9 v1 tf y0 j w0 y3 ve u0;obtain l|l:=h.byR74 16;exact FQ.f5 K1z 0 tf j ve u3 l;exact r0 Kx 12 ζ m n s u2 h.bi h.cz u9 v1 kz y0 j y3 ve u3 l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hL
  have t:=h.q.hX
  have x:=h.pay.pos
  have d:=h.q.he.1
  have u0:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,j⟩|⟨m,j⟩;rcases h.fix with n|⟨n,u1,u2⟩;rcases hf with o|o;rcases more (by clear ζ;omega) with l|l;exact f0 Kt 1 ζ s t d u0 h.b0 h.so h.cz x h.pay.pole.1 un av cm hg ie j o l;exact j0 Kb 8 ζ s t u0 h.b0 h.so h.cz x ut uv cm hg ie m j n l;rcases more (by clear ζ;omega) with l|l;exact f0 Kt 2 ζ s t d u0 h.q.ha h.b0 h.so h.cz x h.pay.pole.1 un av cm hg m j l;exact j0 Kb 8 ζ s t u0 h.b0 h.so h.cz x ut uv cm hg ie m j n l;rcases h.cash67 with o|⟨o,u3⟩;exact g0 Yd 1 n o;rcases hf with l|l;rcases more (by clear ζ;omega) with y|y;exact f0 Kt 3 ζ s t d u0 h.q.ha h.b0 h.so h.cz x av cm hg j n u1 l y;exact j0 Kb 9 ζ s t d h.b0 h.so h.cz x um cm hg ie m j n u1 y;rcases more (by clear ζ;omega) with y|y;exact f0 Kt 4 ζ s t d u0 h.q.ha h.b0 h.so h.cz x av cm hg m j n u1 y;exact j0 Kb 9 ζ s t d h.b0 h.so h.cz x um cm hg ie m j n u1 y;exact j0 Kb 10 ζ s t d u0 h.b0 h.so h.cz x ut uv cm hg ie gr m j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.q.he.1
  have s:=h.q.hc
  have u0:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact j1 K1p 0 ζ s n l h.q.ha h.b0 h.so h.cz m u0 un av hg hk hL hX wax0 wax1 j;exact f0 Kt 5 ζ s n l h.b0 h.so h.cz m ut uv hg ie hk hL hX wax0 wax1 j;rcases nu with j|j;exact j1 K1p 1 ζ s n l h.q.ha h.b0 h.so h.cz m u0 un av hg hk wax0 wax1 wax2 wax3 j;exact f0 Kt 6 ζ s n l h.b0 h.so h.cz m ut uv hg ie hk wax0 wax1 wax2 wax3 j;rcases nu with j|j;exact j1 K1p 2 ζ s n l h.q.ha h.b0 h.so h.cz m u0 un av hg hk wax0 wax1 wax2 wax3 j;exact f0 Kt 7 ζ s n l h.b0 h.so h.cz m ut uv hg ie hk wax0 wax1 wax2 wax3 j;exact j0 Kb 11 ζ s n l h.so h.cz m ut uk ur ie hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;exact j1 K1p 3 ζ n l h.q.ha h.b0 h.so h.cz m u0 av ur cm ie hs lmu xmu g0x0 y j;rcases uca nuq with x|⟨x,u1⟩;exact f0 Kt 8 ζ l h.b0 h.so h.cz m um ut uv cm ie hk lmu xmu g0x0 y j x;rcases h.bucket hg with o|⟨o,d⟩|⟨o,d⟩|⟨o,d⟩;exact g0 Yd 2 g0x0 o;exact f0 Kt 9 ζ n l h.so h.cz m ut uk ur ie hk rv xmu g0x0 y x u1 d;exact f0 Kt 10 ζ n l h.so h.cz m ut uk ur ie hk rv xmu y x u1 o d;exact f0 Kt 11 ζ n l h.so h.cz m ut uk ur cm ie hk rv xmu y j x d
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have n:=h.q.hc
  have t:=h.q.hX
  have x:=h.q.hi
  have o:=h.q.he.1
  have d:=h.pay.pos
  have u0:=h.q.hL
  have u1:=h.pay.pole.1
  have u4:=h.q.hv.1
  have u8:=h.q.ha
  have u9:=high.w2
  have v2:=h.q.hv.2
  have v3:=h.q.he.2
  have y2:=h.pay.floor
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
   ·exact FQ.f8 K1o 1 u4 v2 u8 h.b0 h.so hg hw l wax0
   ·exact FQ.f8 K1o 2 u4 v2 u8 h.b0 h.so hg hw l wax0
   ·exact f0 Kt 12 ζ n t u4 h.b0 h.so h.cz d u1 un av hg ie hw l wax0 wax1 wax2
   ·obtain s|s:=h.byR74 57;obtain j|j:=step53 k 69;exact FQ.f8 K1o 3 u4 v2 u8 h.b0 h.so hg l wax0 j;obtain m|m:=step53 i 0;exact g1 Y2j 0 v3 u4 u8 h.b0 hg la l wax0 s m;exact f0 Kt 13 ζ n u0 t v2 u8 h.bi h.cz d ut av hg ie l wax0 wax1 j m;rcases h.uCases with j|⟨j,u6,v4,v7,v8⟩;rcases h.ueM high with ⟨m,u7⟩|m|⟨m,u7,v0,v5⟩|⟨m,u7,v0,v5⟩;obtain u2|u2:=h.byT74 0;exact FQ.f2 K1n 3 j m u2;exact j0 Kb 12 ζ n u0 t o x h.b0 h.so h.cz d ie g0x0 wax0 wax1 s j u2;exact f0 Kt 14 ζ n u0 t o x h.bi h.cz d u1 ie l g0x0 wax0 wax1 s j m;exact f0 Kt 15 ζ n u0 t o x h.b0 h.so h.cz d u1 hg ie l wax0 wax1 j u7;exact g1 Y2j 1 v3 u4 v2 h.b0 h.so hg hw l wax0 v0;exact f0 Kc 0 ζ n u0 t o x h.b0 h.so h.cz d um uv hg l wax0 wax1 u6 v4
   ·exact f0 Kc 1 ζ n o x h.b0 h.so h.cz d u1 un av hg la l wax0 wax1 wax2 wax3
   ·obtain s|s:=step53 r 89;exact f0 Kc 2 ζ n u0 u4 u8 h.b0 h.so h.cz d u1 av hg ie l wax0 wax1 wax2 s;rcases h.vCases with j|⟨j,u6,v4,v7,v8,v9⟩;rcases h.uCases with m|⟨m,u7,v0,v5,y0⟩;obtain u2|u2:=step53 a 0;exact f0 Kc 3 ζ n u0 o x h.bi h.cz d u1 l g0x0 wax0 wax1 wax2 s j m u2;obtain v6|v6:=step53 k 83;exact j0 Kb 13 ζ n u0 u4 h.b0 h.so h.cz d u1 ie g0x0 wax0 wax1 wax2 s m v6;exact f0 Kc 4 ζ n u0 o x h.bi h.cz d u1 hg l wax0 wax1 wax2 j m u2 v6;exact f0 Kc 5 ζ n u0 o x h.b0 h.so h.cz d um hg l wax0 wax1 wax2 j u7 v0;exact f0 Kc 6 ζ n u0 x h.b0 h.so h.cz d u1 hg ie l wax0 wax1 wax2 j u6 v9
   ·rcases h.ubv high with ⟨s,u3⟩|⟨s,u3,v1,u5⟩|⟨s,u3,v1,u5⟩|⟨s,u3,v1,u5,y1⟩|⟨s,u3,v1,u5,y1⟩;rcases h.cash67 with j|⟨j,u6⟩;exact g0 Yd 1 s j;exact f0 Kc 7 ζ n t o x h.bi h.cz y2 av ie lm l u9 g0x0 wax0 wax1 wax2 u6;obtain j|j:=h.byR74 42;obtain m|m:=step53 p 373;exact g1 Y2j 2 v3 u4 v2 l g0x0 wax0 u3 u5 j m;exact f0 Kc 8 ζ n t u4 u8 h.bi h.cz ut hg lm u9 wax0 wax1 wax2 s v1 j m;rcases h.vCases with m|⟨m,u7,v0,v5,y0,y3⟩;obtain u2|u2:=step53 p 399;exact f0 Kc 9 ζ n t h.bi h.cz ut ie l g0x0 wax0 wax1 wax2 s u3 u5 j m u2;exact f0 Kc 10 ζ n t o x h.bi h.cz ut l g0x0 wax0 wax1 wax2 s u3 j m u2;exact f0 Kc 11 ζ n t x h.bi h.cz u1 ie l g0x0 wax0 wax1 wax2 u5 j m u7 y3;rcases h.vCases with j|⟨j,u6,v4,v7,v8,v9⟩;obtain m|m:=h.byR74 42;exact t1 K1l 1 v3 u8 hg lm u3 j m;exact f0 Kc 12 ζ n t x h.bi h.cz ut lm l g0x0 wax0 wax1 wax2 s u3 u5 j m;exact t1 K1l 2 v3 x u9 v1 j u6;exact f0 Kc 13 ζ n t o u4 h.bi h.cz ut ie lm l g0x0 wax0 wax1 wax2 s u3 u5;exact f0 Kc 13 ζ n t o u4 h.bi h.cz ut ie lm l g0x0 wax0 wax1 wax2 s u3 u5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact f0 Kc 14 ζ n u0 t o x h.bi h.cz y2 ut av ie lm l u9 g0x0 wax0 y7
    ·exact f0 Kc 15 ζ n u0 t o x h.bi h.cz y2 ut av ie lm l u9 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact f0 K1r 0 ζ u0 t o x h.b0 h.so h.cz d u1 av lm la l u9 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact f0 K1r 1 ζ u0 t o x h.b0 h.so h.cz d u1 av lm la l u9 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact f0 K1r 2 ζ u0 t o x h.b0 h.so h.cz d u1 av lm la l u9 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofF12863x215tr0

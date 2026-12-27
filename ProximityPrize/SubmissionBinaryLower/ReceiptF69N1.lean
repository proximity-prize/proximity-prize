import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x236
set_option linter.all false
set_option Elab.async false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
private theorem XF {p : Prop} (h : False) : p := False.elim h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18 → f0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → g0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → p0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → r0
private def qA0:Int:=2828282494
private def qA1:Int:=4605157772
private def qA2:Int:=3452612068
private def qA3:Int:=3231172852
private def qA4:Int:=564821566
private def qA5:Int:=190498006
private def qA6:Int:=162418416
private def qA7:Int:=83611322912
private def qA8:Int:=83740404
private def qA9:Int:=27914468
private def qB0:Int:=26050658682
private def qB1:Int:=345596900
private def qB2:Int:=194616773040
private def qB3:Int:=16850062254
private def qB4:Int:=10357836204
private def qB5:Int:=13090599780
private def qB6:Int:=20347037328
private def qB7:Int:=116002784
private def qB8:Int:=571192364
private def qB9:Int:=13815473316
private def qC0:Int:=279144680
private def qC1:Int:=9693518556
private def qC2:Int:=1036790700
private def qC3:Int:=1342534164
private def qC4:Int:=64872257680
private def qC5:Int:=5817648032
private def qC6:Int:=279134692
private def qC7:Int:=37473832
private def qC8:Int:=32773848
private def qC9:Int:=4363533260
private def qD0:Int:=6782345776
private def qD1:Int:=1695507540
private def qD2:Int:=250833968736
private def qD3:Int:=131735003172
private def qD4:Int:=108091296972
private def qD5:Int:=55828936
private def qD6:Int:=17452944096
private def qD7:Int:=447511388
private def qD8:Int:=251221212
private def qD9:Int:=418702024
private def qE0:Int:=139567346
private def qE1:Int:=565169180
private def qE3:Int:=115732216
private def qE4:Int:=1694464698
private def qE5:Int:=78151976046
private def qE6:Int:=50550186762
private def qE7:Int:=20525329541
private def qE8:Int:=32933754793
private def qE9:Int:=347196648
private def qF0:Int:=120272676
private def qF1:Int:=8484847482
private def qF2:Int:=11198433673
private def qF3:Int:=1302532924
private def qF4:Int:=3970861371
private def qF5:Int:=4815166856
private def qF6:Int:=571494018
private def qF7:Int:=487255248
private def qF8:Int:=40090892
private def qF9:Int:=32511924
private def qG0:Int:=15883445484
private def qG1:Int:=48654193260
private def qG2:Int:=15352407736
private def qG3:Int:=97535772
private def qG4:Int:=3272649945
private def qG5:Int:=5086759332
private def qG6:Int:=5910926550
private def qG7:Int:=1953799386
private def qG8:Int:=1713577092
private def qG9:Int:=83743404
private def qH0:Int:=43911667724
private def qH1:Int:=36030432324
private def qH2:Int:=335633541
private def qH3:Int:=21817666300
private def qH4:Int:=33911728880
private def qH5:Int:=971846180
private def qH6:Int:=788621532
private def qH7:Int:=183224648
private def qH8:Int:=977058622
private def qH9:Int:=2605065848
private def qI0:Int:=13957234
private def qI1:Int:=1744694999
private def qI2:Int:=285596182
private def qI3:Int:=348008352
private def qI4:Int:=112421496
private def qI5:Int:=167486808
private def qI6:Int:=13025329240
private def qI7:Int:=21549790437
private def qI8:Int:=26472409140
private def qI9:Int:=29088240160
private def qJ0:Int:=7815197544
private def qJ1:Int:=2237556940
private def qJ2:Int:=1414141247
private def qJ3:Int:=651266462
private def qJ4:Int:=2589459051
private def qJ5:Int:=2423379639
private def qJ6:Int:=6900447321
private def qJ7:Int:=23025788860
private def qJ8:Int:=17263060340
private def qJ9:Int:=16155864260
private def qK0:Int:=4363236024
private def qK1:Int:=2685048633
private def qK2:Int:=1943692360
private def qK3:Int:=1116428264
private def qK4:Int:=3070489506
private def qK5:Int:=98321544
private def qK6:Int:=837404076
private def qK7:Int:=282410783
private def qK8:Int:=-263470038344
private def qK9:Int:=1057642376544
private def qL0:Int:=58001392
private def qL1:Int:=18736916
private def qL2:Int:=16386924
private def qL3:Int:=1727984500
private def qL4:Int:=3759234336
private def qL5:Int:=1562292440
private def qL6:Int:=1256106072
private def qL7:Int:=259197675
private def qL8:Int:=78151976652
private def qL9:Int:=34878517168
private def qM0:Int:=87823399448
private def qM1:Int:=39406177000
private def qM2:Int:=837434040
private def qM3:Int:=20167574592
private def qM4:Int:=46057223208
private def qM5:Int:=14445500568
private def qM6:Int:=10083787296
private def qM7:Int:=18257366707
private def qM8:Int:=195877097028
private def qM9:Int:=891029828832
private def qN0:Int:=413572705436
private def qN1:Int:=360953566876
private def qN2:Int:=104635551504
private def qN3:Int:=95249003
private def qN4:Int:=81209208
private def qN5:Int:=7941722742
private def qN6:Int:=200345637
private def qN7:Int:=5218447671
private def qN8:Int:=1395673460
private def qN9:Int:=1039589539
private def qO0:Int:=4214896592
private def qO1:Int:=1910207885
private def qO2:Int:=1936639314
private def qO3:Int:=6141897924
private def qO4:Int:=200620583
private def qO5:Int:=9211468518
private def qO6:Int:=2931175866
private def qO7:Int:=4605734259
private def qO8:Int:=1465587933
private def qO9:Int:=-168071050
private def qP0:Int:=52101317364
private def qP1:Int:=65292365676
private def qP2:Int:=33595301019
private def qP3:Int:=33949342716
private def qP4:Int:=65867462586
private def qP5:Int:=48386780779
private def qP6:Int:=91612324
private def qP7:Int:=127898686628
private def qP8:Int:=418056614560
private def qP9:Int:=130253293410
private def qQ0:Int:=351293017792
private def qQ1:Int:=500008087296
private def qQ2:Int:=173051516016
private def qQ3:Int:=-17452944096
private def qQ4:Int:=142798091
private def qQ5:Int:=579827519
private def qQ6:Int:=945817685
private def qQ7:Int:=418702038
private def qQ8:Int:=558214132
private def qQ9:Int:=790001636
private def qR0:Int:=540084762
private def qR1:Int:=173598324
private def qR2:Int:=1974671059
private def qR3:Int:=3453868329
private def qR4:Int:=4537993561
private def qR5:Int:=1323620457
private def qR6:Int:=20935101
private def qR7:Int:=1126853148
private def qR8:Int:=9718461800
private def qR9:Int:=5722074624
private def qS0:Int:=3810380440
private def qS1:Int:=2791346920
private def qS2:Int:=-304005438
private def qS3:Int:=5583396425
private def qS4:Int:=7676203648
private def qS5:Int:=60733821125
private def qS6:Int:=25275093381
private def qS7:Int:=84250311270
private def qS8:Int:=27601789284
private def qS9:Int:=67898685836
private def qT0:Int:=27531960253
private def qT1:Int:=23073036884
private def qT2:Int:=17928232805
private def qT3:Int:=54045648486
private def qT4:Int:=17648272760
private def qT5:Int:=75654826192
private def qT6:Int:=80037870808
private def qT7:Int:=11431141320
private def qT8:Int:=11166792850
private def qT9:Int:=15352407296
private def qU0:Int:=441206819
private def qU1:Int:=29000696
private def qU2:Int:=41870202
private def qU3:Int:=558289360
private def qU4:Int:=601036911
private def qU5:Int:=291877312
private def qU6:Int:=93771961
private def qU7:Int:=69783673
private def qU8:Int:=744328092
private def qU9:Int:=953679104
private def qV0:Int:=601861749
private def qV1:Int:=60136338
private def qV2:Int:=48767886
private def qV3:Int:=7898684236
private def qV4:Int:=9914957967
private def qV5:Int:=1974680659
private def qV6:Int:=9200596428
private def qV7:Int:=1454412008
private def qV8:Int:=1970308850
private def qV9:Int:=5294481828
private def qW0:Int:=6764927037
private def qW1:Int:=2595122880
private def qW2:Int:=3070481508
private def qW3:Int:=1879617168
private def qW4:Int:=1256106060
private def qW5:Int:=2884422980
private def qW6:Int:=836113229120
private def qW7:Int:=111984336730
private def qW8:Int:=101848028148
private def qW9:Int:=172181082720
private def qX0:Int:=234873359780
private def qX1:Int:=227054398288
private def qX2:Int:=641092937784
private def qX3:Int:=203278623644
private def qX4:Int:=570759882000
private def qX5:Int:=430020888472
private def qX6:Int:=130253290210
private def qX7:Int:=198152001246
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
private def qY9:Int:=98912519
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71PriceProofF12863x169y0r1
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[⟨[Xp5,X2mg,X187],[1,1,1]⟩,⟨[X3d,X2m,Xof],[1,2,1]⟩]
private theorem K15:FQ.allOk 2 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[⟨[X1,Xdx,Xdy,X188,X140],[4,4,4,1,4]⟩]
private theorem K16:FQ.allOk 6 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[⟨[Xhe,X0,X1,X5,X6k,X6,X3,Xa,X8,X1e,Xm,Xf,X2e,X4,Xj,X18],[2,2302578886,14245002426,30000005280,160,41805661456,20,qF3,4600298214,13025329501,13025329341,3949341158,-2566952426,1726306034,1615586426,172798450]⟩,⟨[Xhe,X0,Xp,Xz,Xc,X5,X4a,X6,X3,Xa,X2,Xl,X2i,X2s,Xb,X10y],[4,qA1,qA2,qA3,36388687488,15712641076,qV3,qA7,40,qH9,qB0,23611312512,qP0,qB1,qB3,qV4]⟩,⟨[Xhe,X0,Xp,Xz,X1,X4a,X6,X3,Xa,X2,X2s,Xb,Xds,Xwj,Xi,X4b],[4,qA1,qA2,qA3,36388687488,1600,qA7,40,qH9,qB0,qB1,qB3,60000000000,5085042033,7898671436,7898682636]⟩,⟨[Xhe,X0,Xp,Xz,X1,X6,X3,Xa,X8,X4i,X2i,X2s,Xds,X1j,Xo,X3z],[1,1151289443,863153017,807793213,4012129839,20902830728,10,qJ3,2300149107,qR2,3110371374,86399225,qV4,-1974674259,13025329341,5085042033]⟩,⟨[Xhe,X0,Xp,Xz,X1,X4a,X6,X3,Xa,X2,X2s,Xb,Xds,Xwj,X4b,Xi],[4,qA1,qA2,qA3,36388687488,1600,qA7,40,qH9,qB0,qB1,qB3,60000000000,5085042033,7898682636,7898671436]⟩,⟨[Xhe,X0,Xp,Xz,Xc,X5,X6,Xe,X3,Xa,X2,Xl,X87,X2s,Xb,X92],[4,qA1,qA2,qA3,36388687488,135712644276,53611322112,30000000800,40,qH9,qB0,23611312512,qV4,qB1,qB3,82101318164]⟩,⟨[Xhe,X0,Xp,Xz,Xc,X1,X5,X6,Xe,X3,Xa,X2i,X2s,Xo,Xds,X52],[3,qR3,qJ4,qJ5,15255126099,12036389517,qV5,qS5,qR2,30,qG7,11305785181,qL7,qS6,29744873901,qJ6]⟩]
private theorem Kq:FQ.allOk 15 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[⟨[Xhe,X0,Xp,Xz,X5,Xd,X6,X3,Xs,X1e,X2,X8l,Xl,X48,Xx,Xb,X5o],[6,6907736658,5178918102,4846759278,225461564228,147309571988,125416984368,60,90000001794,606,46891185567,qF3,89999999394,32784986338,518395350,64351081101,90000001794]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xg,X6,X3,X2,Xl,Xf,X48,Xx,Xb,X2z,X72,X2c],[4,qA1,qA2,qA3,63173484774,89673429433,qA7,40,qB0,9851856070,43635479310,qF2,qB1,qB3,21207590183,qF3,55440509606]⟩,⟨[Xhe,X0,Xp,Xz,X9,X5,Xg,X6,X3,Xs,X2,Xl,X16,X48,Xx,Xb,X4d],[4,qA1,qA2,qA3,70419011876,31343035760,404,qA7,40,qI6,qB0,qP1,86050659676,qF2,qB1,qB3,qF3]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,Xs,X8,X2,Xm,X48,Xx,X89,X4o],[40,46051577720,34526120680,32311728520,822670474420,483176943180,221013179620,qW6,400,300000005980,40739500260,51266464020,209240122800,qW7,3455969000,8487335679,qR4]⟩,⟨[Xhe,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2,X16,X48,Xx,Xb,X2z,X45],[4,qA1,qA2,qA3,5126646200,57393694240,qP1,6512665024,qA7,40,qB0,46974671956,qF2,qB1,qB3,19537993860,qF3]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,Xs,X2,Xm,X16,X48,Xx,Xb,X5x],[12,qB9,qB4,qC1,271674497920,qM8,28405269052,qD2,120,26050658480,28405268446,49746707600,qW8,qP2,qC2,803479162,qJ3]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,Xs,X1e,X2,X16,X48,Xx,Xb,X6x],[12,qB9,qB4,qC1,qW9,qM8,28405269052,qD2,120,qI6,49746707600,qE5,qP7,qP2,qC2,qE6,325633231]⟩,⟨[Xhe,X0,Xp,Xz,Xg,X6,X3,X1e,X2,Xl,Xm,X48,Xx,Xb,X2v,X54,X2c],[80,92103155440,69052241360,64623457040,1561323505805,1672226458240,800,648753281405,489063589650,184834131960,31949583990,223968673460,6911938000,305051661090,21512664919,qR4,690759883180]⟩,⟨[Xhe,X0,Xp,Xz,X9,X5,Xg,X6,X3,Xs,X2,Xl,X16,X48,Xx,Xb,X4o],[4,qA1,qA2,qA3,44368353396,57393694240,26050658884,qA7,40,qI6,qB0,qP1,qP3,qF2,qB1,qB3,qF3]⟩,⟨[Xhe,X0,Xp,Xz,X9,X5,Xg,X6,X3,X2,Xl,X16,X48,Xx,Xb,X2v,X45],[4,qA1,qA2,qA3,28086691846,44368365000,39075988124,qA7,40,qB0,52267036436,qP3,qF2,qB1,qB3,qJ3,qJ3]⟩,⟨[Xhe,X0,Xp,Xz,X9,X5,Xg,X6,X3,Xs,X2,Xl,X16,X48,Xx,Xb,X5x],[12,qB9,qB4,qC1,146130389428,qW9,qL8,qD2,120,26050658480,qE5,qM8,qW8,qP2,qC2,qE6,qJ3]⟩,⟨[Xhe,X0,Xp,Xz,X9,X5,Xg,X6,X3,Xs,X2,Xl,X16,X48,Xx,Xb,X6x],[12,qB9,qB4,qC1,146130389428,qW9,qL8,qD2,120,qI6,qE5,qM8,qP7,qP2,qC2,qE6,325633231]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X1e,X2,X48,Xx,Xb,X2v,X57,X2c],[40,46051577720,34526120680,32311728520,104190222840,183176937200,608829799605,qW6,400,421423514775,260506586820,qW7,3455969000,168500622540,8487335679,qR4,300000005980]⟩,⟨[Xhe,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,Xs,X2,Xf,X48,Xx,Xb,X4o],[4,qA1,qA2,qA3,13025330436,125292379672,qP1,26050658884,qA7,40,qI6,qB0,qP3,qF2,qB1,qB3,qF3]⟩,⟨[Xhe,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2,Xf,X48,Xx,Xb,X2v,X45],[4,qA1,qA2,qA3,9768998126,112267050432,52267036436,39075988124,qA7,40,qB0,qP3,qF2,qB1,qB3,qJ3,qJ3]⟩,⟨[Xhe,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,Xs,X2,Xf,X48,Xx,Xb,X5x],[12,qB9,qB4,qC1,52101320548,375877139016,qM8,qL8,qD2,120,26050658480,qE5,qW8,qP2,qC2,qE6,qJ3]⟩]
private theorem K0:FQ.allOk 16 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[⟨[Xhe,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2,Xf,X48,Xx,Xb,X2v,X4m],[4,qA1,qA2,qA3,9768998126,112267050432,52267036436,39075988124,qA7,40,qB0,qP3,qF2,qB1,qB3,qJ3,qJ3]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X1e,X2,X48,Xx,Xb,X2v,X4u,X2c],[240,276309466320,207156724080,193870371120,715901208260,1189821494420,3562218926410,5016679374720,2400,2437781217430,1563039520920,671906020380,20735814000,1011003735240,50924014074,qR4,1709240164660]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xg,X6,X3,X1e,X2,Xl,X48,Xx,Xb,X2v,X59,X2c],[560,644722088080,483365689520,452364199280,1458663119760,10861194637220,11705585207680,5600,3380832021660,3647092215480,2564477120800,1567780714220,48383566000,2359008715560,qP7,qR4,4018480341280]⟩,⟨[Xhe,X0,Xp,Xz,X9,X5,Xg,X6,X3,Xs,X2,Xl,X48,Xx,Xb,X89,X4o],[40,46051577720,34526120680,32311728520,273936820380,404190228820,430253302420,qW6,400,300000005980,260506586820,483176943180,qW7,3455969000,168500622540,8487335679,qR4]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X1e,X2,Xf,X48,Xx,Xb,X2z,X73],[4,qA1,qA2,qA3,151343038152,qP1,1600,qA7,40,6512663424,qB0,46974671956,qF2,qB1,qB3,19537993860,qF3]⟩,⟨[Xhe,X0,Xp,Xz,Xg,X6,X3,X1e,X2,Xm,Xf,X48,Xx,Xb,X2t,X54,X2c],[80,92103155440,69052241360,64623457040,2279225499655,1672226458240,800,276645527835,465189566010,55823607630,153002100440,223968673460,6911938000,281177637450,13066759109,12983899371,1175179722430]⟩,⟨[Xhe,X0,Xp,Xz,X9,X5,Xg,X6,X3,X2,Xl,X16,X48,Xx,Xb,X2t,X45],[4,qA1,qA2,qA3,50881018016,53841331720,26050658884,qA7,40,qB0,61740003156,43422309436,qF2,qB1,qB3,355236252,947296672]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X1e,X2,X48,Xx,Xb,X2t,X57,X2c],[80,92103155440,69052241360,64623457040,208380445680,366353874400,1599589704765,1672226458240,800,630663637575,521013173640,223968673460,6911938000,337001245080,8487335679,17563322801,854620082330]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,Xs,X1e,X2,X16,X48,Xx,Xb,X4o],[4,qA1,qA2,qA3,57393694240,qP1,5126646604,qA7,40,qI6,20924012280,qB0,qP3,qF2,qB1,qB3,qF3]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X1e,X2,X16,X48,Xx,Xb,X2t,X45],[4,qA1,qA2,qA3,53841331720,61740003156,15191673744,qA7,40,10858985140,qB0,43422309436,qF2,qB1,qB3,355236252,947296672]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,Xs,X1e,X2,X16,X48,Xx,Xb,X5x],[12,qB9,qB4,qC1,qW9,qM8,28405269052,qD2,120,26050658480,49746707600,qE5,qW8,qP2,qC2,qE6,qJ3]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X1e,X2,X16,X48,Xx,Xb,X2t,X4m],[4,qA1,qA2,qA3,53841331720,61740003156,15191673744,qA7,40,10858985140,qB0,43422309436,qF2,qB1,qB3,355236252,947296672]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X1e,X2,X48,Xx,Xb,X2t,X4u,X2c],[480,552618932640,414313448160,387740742240,1601549130100,2549389702420,9246271772570,10033358749440,4800,3432715369430,3126079041840,1343812040760,41471628000,2022007470480,50924014074,17563322801,4776454037960]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X1e,X2,X48,Xx,Xb,X2t,X59,X2c],[1040,1197341020720,897679137680,840104941520,2708945793840,4762600367200,20706849547940,21738943957120,10400,7935177446460,6773171257320,2911592754980,89855194000,4381016186040,qP7,17563322801,10934427842280]⟩,⟨[Xhe,X0,Xp,Xz,Xg,X6,X3,X1e,X2,Xl,Xm,X48,Xx,Xb,X2y,X54,X2c],[100,115128944300,86315301700,80779321300,2839051810165,2090283072800,1000,622705783715,449984500170,15916015760,201281966880,279960841825,8639922500,219969589470,21512664919,11050658181,1616393126140]⟩,⟨[Xhe,X0,Xp,Xz,X9,X5,Xg,X6,X3,X2,Xl,X16,X48,Xx,Xb,X2y,X45],[20,qJ7,qJ8,qJ9,264174087010,286968471200,130253294420,qP8,200,qP9,326461828380,qX0,55992168365,qL3,qS7,qG7,4558865234]⟩]
private theorem K1:FQ.allOk 16 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X1e,X2,X48,Xx,Xb,X2y,X57,X2c],[20,qJ7,qJ8,qJ9,52095111420,91588468600,424652155255,qP8,200,175347858725,qP9,55992168365,qL3,qS7,2829111893,3683552727,qX0]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X1e,X2,X16,X48,Xx,Xb,X2y,X45],[20,qJ7,qJ8,qJ9,286968471200,326461828380,67965553050,qP8,200,62287741370,qP9,qX0,55992168365,qL3,qS7,qG7,4558865234]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X1e,X2,X16,X48,Xx,Xb,X2y,X4m],[20,qJ7,qJ8,qJ9,286968471200,326461828380,67965553050,qP8,200,62287741370,qP9,qX0,55992168365,qL3,qS7,qG7,4558865234]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X1e,X2,X48,Xx,Xb,X2y,X4u,X2c],[40,46051577720,34526120680,32311728520,128747241020,207733955380,824747292330,qW6,400,326138699270,260506586820,qW7,3455969000,168500622540,5658223786,1227850909,445189701380]⟩,⟨[Xhe,X0,Xp,Xz,X5,Xg,X6,X3,X1e,X2,Xl,X48,Xx,Xb,X2y,X59,X2c],[800,921031554400,690522413600,646234570400,2083804456800,20723296008740,16722264582400,8000,3276704550460,5210131736400,3663538744000,2239686734600,69119380000,3370012450800,qP7,11050658181,9394934391200]⟩,⟨[Xhe,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X27,Xm,Xf,X5a,X48,Xx,X26],[4,qA1,qA2,qA3,92310882419,285334973145,12223204295,13940079665,qA7,40,304916741,14549913147,125955306996,11805662276,21784428985,qB1,2300149107]⟩,⟨[Xhe,X0,Xp,Xz,X5,X6,Xe,X3,Xa,X27,X2,Xl,X87,X2s,Xb,X8p,X2z],[118,135852154274,101852056006,95319599134,2781680493460,2138275657024,328258368880,1180,8507267818,68342174698,768494431119,1701657825302,724631980457,10195108550,497076836493,3388783588746,1728562881722]⟩,⟨[Xhe,X0,Xp,Xz,Xc,X5,X6,Xe,X3,X2,Xl,X87,X2s,Xb,X8p,X2z,X2v],[12,qB9,qB4,qC1,63660898028,156801147708,229909955260,20924013476,120,qE5,96801108112,74051865293,qC2,qE6,471683894296,177227965568,3907598772]⟩,⟨[Xhe,X0,Xp,Xz,Xc,X5,X6,Xe,X3,X2,Xl,X87,X2s,Xb,X8p,X2z,X2t],[4,qA1,qA2,qA3,12536746516,78317707716,72294875340,11316447572,40,qB0,40950588864,32282063821,qB1,qB3,178936846832,37367106456,qF3]⟩,⟨[Xhe,X0,Xp,Xz,Xc,X5,X6,Xe,X3,X2,Xl,X87,X2s,Xb,X8p,X2z,X2y],[12,qB9,qB4,qC1,11559581068,313105098588,203859296780,46974671956,120,qE5,148902425072,100102523773,qC2,qE6,523785211256,125126648608,3907598772]⟩,⟨[Xhe,X0,Xp,Xz,Xc,X6,X3,Xa,X1w,Xl,X2i,X87,X2s,Xi,X26,X41,X6i],[4,qA1,qA2,qA3,43289134809,qA7,40,304916741,145907630656,5210119656,6098335224,qV4,qB1,2688551780,2300149107,116807804362,11500745535]⟩,⟨[Xku,Xy,X1k,Xc,X1,X5,X6,Xe,X4,Xa,X17,X2,X37,Xjn,X46,Xbr,X161],[2,1726306034,1615586426,13250967930,15528478959,1184570414,40522184923,1184564014,20,qF3,qB3,4600298214,2302578886,qY9,14633357622,12700777593,172798450]⟩,⟨[Xku,X0,X5,X6,Xe,X4,Xa,X1e,X2,X30,X1r,Xv,X1d,X1v,Xmp,Xt6,X1fg],[3,qR3,qV5,60775574461,1932917723,30,qG7,17750237720,qJ6,1974672019,21325749343,15405847,41753336,25403904762,qJ4,qJ5,qL7]⟩,⟨[Xku,X0,Xy,X5,X6,Xe,X4,Xa,X8,Xh,X1v,X7b,X18,X5i,X10z,Xo,Xyj],[2,2302578886,1726306034,87022390842,23611316272,18194345184,20,qF3,4600298214,18194345824,16935936508,-4202989033,1615586426,172798450,44245003866,qB0,50633693434]⟩,⟨[Xku,X0,Xy,Xc,X1,X5,X6,Xe,X4,Xa,X17,X1v,X7b,X18,X5i,X2d,X3jx],[12,qB9,qB4,156303948252,93368698792,7898722636,242935284500,qV3,120,qJ0,156303952092,101615619048,qY9,qC1,qC2,qS8,164202636328]⟩]
private theorem K6:FQ.allOk 16 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[⟨[Xhe,X0,Xp,Xz,X5,Xd,Xe,X3,Xa,X2,Xnd,Xl,X87,X2s,Xb,X5o,Xpp,X92],[4,qA1,qA2,qA3,457380576948,70833956736,qA7,40,qH9,qB0,107222644224,60000000000,qV4,qB1,qB3,107222644224,107222644224,350157928724]⟩,⟨[Xku,Xy,X1k,Xc,X5,X6,X4,X8,X1g,X2,Xq,X1w,X37,X1o,Xh,X8z,Xt7,X2g],[8,6905224136,6462345704,370127788206,257516243402,167222645824,80,1905173113,3694215118,4368687119,3694215118,90446281448,9210315544,59681454904,269619371156,505305526,691193800,59107442696]⟩,⟨[Xku,Xy,X1k,Xc,X1,X5,X12,X6,Xe,X4,Xa,X8,Xq,X37,X1o,X87,Xt7,X6j],[20,qJ8,qJ9,260506580420,46146073768,318936915104,77367107388,350157928724,qS9,200,qI6,46002982140,86835528940,qJ7,182071696436,8524130753,qL3,164202636328]⟩,⟨[Xku,X0,Xc,X5,X6,Xe,X4,Xa,X17,X2,X1o,Xh,Xv,Xj,Xdo,Xtx,X162,X3m],[3,qR3,56784471447,19683165043,qS5,qR2,30,qG7,qS6,qJ6,56697413402,17708484384,qY9,qJ4,qJ5,qE7,qL7,qE7]⟩,⟨[Xku,X0,Xc,X5,X6,Xe,X4,Xa,X17,X2,X1o,Xh,Xv,Xty,X7n,X18,Xg1,X3m],[3,qR3,56784471447,19683165043,qS5,qR2,30,qG7,qS6,qJ6,56697413402,17708484384,qY9,qE7,qJ4,qJ5,qL7,qE7]⟩,⟨[Xku,X0,Xc,X5,X6,Xe,X4,Xa,X17,X2,X1o,Xh,Xv,Xxm,X7n,X9b,Xuq,X3m],[3,qR3,56784471447,19683165043,qS5,qR2,30,qG7,qS6,qJ6,56697413402,17708484384,qY9,qE7,qJ4,qJ5,qL7,qE7]⟩,⟨[Xku,Xc,X5,X6,Xe,X4,Xa,X17,X2,X37,Xh,Xv,Xt8,Xpa,X6v,Xr9,X3m,X125],[3,56784471447,19683165043,qS5,qR2,30,qG7,qS6,qJ6,qR3,17708484384,qY9,qJ4,qJ5,3285271827,qL7,qE7,14216502476]⟩,⟨[Xku,X5,X6,Xe,X4,Xa,X1e,X2,X30,X1r,Xv,X1d,Xpa,X6v,Xr9,X4j,X76,X1s],[3,qV5,60775574461,1932917723,30,qG7,17750237720,qJ6,1974672019,21325749343,15405847,41753336,qJ5,3285271827,qL7,qJ4,3719368014,-3453868329]⟩,⟨[Xku,X5,X6,Xe,X4,Xa,X1e,X2,X30,X1r,Xv,X1d,Xpa,Xr9,X4j,X76,X8o,X2n],[3,qV5,60775574461,1932917723,30,qG7,17750237720,qJ6,1974672019,21325749343,15405847,41753336,qJ5,qL7,qJ4,3719368014,-2133982384,1151289443]⟩,⟨[Xku,X5,X6,Xe,X4,Xa,X1e,X2,X30,X1r,X37,Xv,X1d,Xpa,Xr9,X4j,X76,Xc2],[3,qV5,60775574461,1932917723,30,qG7,17750237720,qJ6,1974672019,21325749343,168596502,15405847,41753336,qJ5,qL7,qJ4,3719368014,3285271827]⟩,⟨[Xku,X0,X1k,Xc,X5,Xe,X4,Xa,X2,Xq,X1o,Xh,X39,X7k,Xn,X4t,Xj,X9q],[12,qB9,qC1,209068146648,726366511728,24342187528,120,qJ0,qS8,33700124508,192276411176,166010089000,113245890604,242122166576,-146946015112,64943609467,qB4,qC2]⟩,⟨[Xku,X0,Xy,X1k,Xc,X1,X5,X12,X6,X4,Xa,X8,Xq,X1o,X39,Xn,Xa5,X163],[20,qJ7,qJ8,qJ9,192607894584,46146073768,318936915104,9468421552,282259242888,200,qI6,46002982140,86835528940,159045907576,qS9,-164202636328,qT0,qL3]⟩,⟨[Xku,X0,Xc,X1,X5,X12,X6,X4,Xa,X8,Xq,X1o,X39,Xn,Xnh,Xj,Xdo,Xg1],[20,qJ7,192607894584,46146073768,318936915104,9468421552,282259242888,200,qI6,46002982140,86835528940,159045907576,qS9,-164202636328,qT0,qJ8,qJ9,qL3]⟩,⟨[Xku,X0,Xy,Xc,X5,Xd,X12,X4,Xa,X8,Xq,X1o,X39,Xn,X7b,X18,X5i,X189],[4,qA1,qA2,151425276072,223913714000,47222633824,58345532888,40,qH9,qV6,17367105788,201164727248,41805661456,-117518300132,19619354195,qA3,qB1,141129621444]⟩,⟨[Xku,X0,Xy,X9,X1,X6,X4,Xa,X8,Xq,Xn,X1v,X7b,X18,X5i,X10z,Xo,Xs1],[4,qA1,qA2,15797369752,36388689088,qA7,40,qH9,qV6,7898671436,qV3,49669241488,-1283476533,qA3,qB1,qS9,28405303056,15797355672]⟩,⟨[Xku,X0,Xy,X1,X6,X4,Xa,X8,Xn,X1v,X7b,X18,X5i,X10z,Xo,Xi9,Xzo,Xi],[2,2302578886,1726306034,18194344544,41805661456,20,qF3,4600298214,-320,16935935868,345597343,1615586426,172798450,26050658042,qB0,320,3949342438,3949335718]⟩]
private theorem Kb:FQ.allOk 17 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[⟨[Xku,X0,Xy,X1,X6,X4,Xa,X8,Xh,Xn,X1v,X7b,X18,X5i,X10z,Xo,X1j,X75],[4,qA1,qA2,52186058840,qA7,40,qH9,qV6,15797369752,qV3,49669241488,-1283476533,qA3,qB1,qS9,qP0,-7898698316,qV3]⟩,⟨[Xku,X0,Xy,Xc,X5,X6,Xe,X4,X17,X1o,Xn,X7b,X18,X5i,X7m,X2mh,X28,X1fh],[4,qA1,qA2,39075986844,314965028148,2895398016,80715924896,40,26050658884,122018406128,-77945139572,13023827435,qA3,qB1,90970468812,75174353844,qH9,1219666964]⟩,⟨[Xku,X0,Xy,Xc,X5,X6,Xe,X4,Xa,X17,X1o,Xn,X7b,X18,X5i,X7m,X2mh,X1ye],[4,qA1,qA2,52101316084,64878706740,65416978368,18194344544,40,qH9,qP0,59496825776,-46684349396,7813695739,qA3,qB1,46684349396,qT1,qV6]⟩,⟨[Xku,X0,X1k,Xc,X5,X6,X4,X1g,Xq,Xh,X15,Xn,Xu,X1v,X4g,Xj,X5g,X28],[4,qA1,qA3,4289537007,48279189243,qA7,40,304916741,9699942098,10117484117,46123600918,140476522932,9090108616,130330515208,-24894801085,qA2,qB1,2300149107]⟩,⟨[Xku,X0,X1k,Xc,X5,X6,X4,X2,Xh,Xn,X1v,X4g,Xj,X5g,Xb,X5p,X3u,X164],[20,qJ7,qJ9,2432690833224,4714210704084,qP8,200,qP9,3893197458444,1421013197640,3011385760360,-566923977485,qJ8,qL3,qS7,860506602820,56050659482,99075989724]⟩,⟨[Xku,X0,X1k,Xc,X5,X12,X6,X4,X2,X15,Xu,X1v,X4g,Xj,X5g,Xb,X5p,Xpb],[12,qB9,qC1,95870501960,13590001932,85470014556,qD2,120,qE5,22101316564,4529987844,13210352792,-3850429599,qB4,qC2,qE6,19166064864,qJ0]⟩,⟨[Xku,X0,X1k,Xc,Xd,X6,X4,X2,X15,Xn,Xu,X1v,X4g,Xj,X5g,Xb,X34,X6b],[12,qB9,qC1,307561022748,133191022276,qD2,120,qE5,99075988512,258151977816,1212,221615620632,-42926417319,qB4,qC2,qE6,31343037376,3907598772]⟩,⟨[Xku,X0,X1k,Xc,X5,X6,X4,X2,Xh,X15,Xn,X1v,X4g,Xj,X5g,Xb,X55,X56],[12,qB9,qC1,qX1,qX2,qD2,120,qE5,664788952092,qX3,qX4,qX5,-82002405039,qB4,qC2,qE6,qL8,qJ0]⟩,⟨[Xku,X0,X1k,X5,Xd,X6,X4,X2,Xh,X15,Xn,X1v,X4g,Xj,X5g,Xb,X55,X56],[12,qB9,qC1,qX2,qX1,qD2,120,qE5,437734553804,qX3,qX4,qX5,-82002405039,qB4,qC2,qE6,qL8,qJ0]⟩,⟨[Xku,X0,Xy,X1k,Xc,X5,X6,X4,X1g,Xq,Xh,X15,Xn,Xu,X1v,X70,Xqq,Xb4],[12,qB9,qB4,qC1,388815203954,470692024554,qD2,120,6281764806,46989874904,309692782790,63232598592,156656849368,34426345292,161998923416,31748286591,qC2,1533432738]⟩,⟨[Xku,X0,Xy,X1k,X5,Xd,X12,X6,X4,X2,Xn,Xu,X1v,X70,Xqq,Xb,X5p,X3u],[4,qA1,qA2,qA3,158317710860,84368352694,19075987018,qA7,40,qB0,20000000264,13949342890,73871873544,14308805773,qB1,qB3,26050658042,qF3]⟩,⟨[Xku,X0,Xy,X1k,Xc,X6,X4,X2,Xh,X15,Xn,Xu,X1v,X70,Xqq,Xb,X34,X6b],[12,qB9,qB4,qC1,440752045024,qD2,120,qE5,133191022276,99075988512,258151977816,1212,221615620632,42926417319,qC2,qE6,31343037376,3907598772]⟩,⟨[Xku,X0,Xy,X1k,X5,Xd,X6,X4,X2,Xh,X15,Xn,X1v,X70,Xqq,Xb,X55,X56],[12,qB9,qB4,qC1,qX2,qX1,qD2,120,qE5,437734553804,qX3,qX4,qX5,82002405039,qC2,qE6,qL8,qJ0]⟩,⟨[Xku,X0,Xy,X1k,Xc,X5,X6,X4,X2,Xh,X15,Xn,X1v,X70,Xqq,Xb,X55,X56],[12,qB9,qB4,qC1,qX1,qX2,qD2,120,qE5,664788952092,qX3,qX4,qX5,82002405039,qC2,qE6,qL8,qJ0]⟩,⟨[Xku,X0,Xy,X1k,Xc,X5,X6,X4,X8,X1g,Xq,Xh,X15,Xn,Xu,X1v,X161,Xa6],[4,qA1,qA2,qA3,133864603368,156386197272,qA7,40,qV6,qH9,17367105788,98289866552,13921513420,27002500320,12156974092,32190819976,qB1,6493608229]⟩,⟨[Xku,Xy,X1k,Xc,X1,X5,X12,X6,X4,Xa,X8,Xq,X15,X39,Xn,X7r,X1s,X3p],[12,qB4,qC1,121071128801,11168468109,59208739848,22200229083,235432250340,120,qJ0,qS8,qP0,qT0,7700859198,593475114,-21140745052,-13815473316,qC2]⟩]
private theorem Kc:FQ.allOk 17 C7=true:=by decide +kernel
@[reducible] private noncomputable def C8:List FQ.C:=[⟨[Xku,Xy,X1k,Xc,X1,X5,X12,X6,X4,Xa,X8,Xq,X15,X39,Xn,X8o,X2n,X3p],[12,qB4,qC1,121071128801,11168468109,59208739848,22200229083,235432250340,120,qJ0,qS8,qP0,qT0,7700859198,593475114,-16535587280,qA1,qC2]⟩,⟨[Xku,Xy,X1k,Xc,X1,X5,X12,X6,X4,Xa,X8,Xq,X15,X39,Xn,Xdp,Xc2,X3p],[12,qB4,qC1,121071128801,11168468109,59208739848,22200229083,235432250340,120,qJ0,qS8,qP0,qT0,7700859198,593475114,7325271736,qB9,qC2]⟩]
private theorem K17:FQ.allOk 17 C8=true:=by decide +kernel
@[reducible] private noncomputable def C9:List FQ.C:=[⟨[Xku,X0,Xc,X5,X12,X6,Xe,X4,Xa,X2,Xq,X1o,Xv,X1d,Xj,Xdo,Xsh,X162,X3n],[10,11512894430,qX6,144134130172,54017881074,qX7,10876306034,100,6512664620,23001491070,28083437090,79522953788,8917846738,qT1,8631530170,8077932130,qE7,863992250,qE7]⟩,⟨[Xku,X0,Xc,X5,X12,X6,Xe,X4,Xa,X2,Xq,X1o,Xv,X1d,Xsi,X7n,X18,Xg1,X3n],[10,11512894430,qX6,144134130172,54017881074,qX7,10876306034,100,6512664620,23001491070,28083437090,79522953788,8917846738,qT1,qE7,8631530170,8077932130,863992250,qE7]⟩,⟨[Xku,X0,Xc,X5,X12,X6,Xe,X4,Xa,X2,Xq,X1o,Xv,X1d,Xyk,X7n,X9b,Xuq,X3n],[10,11512894430,qX6,144134130172,54017881074,qX7,10876306034,100,6512664620,23001491070,28083437090,79522953788,8917846738,qT1,qE7,8631530170,8077932130,863992250,qE7]⟩,⟨[Xku,Xc,X5,X12,X6,Xe,X4,Xa,X8,Xq,X37,Xv,X1d,Xdo,Xmq,Xot,X6v,X1np,X3n],[10,qX6,159468457552,38683553694,qX7,10876306034,100,6512664620,23001491070,43417764470,11512894430,8917846738,qT1,504094009,8631530170,7573838121,91035848218,863992250,qE7]⟩]
private theorem Kx:FQ.allOk 18 C9=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x169y0r1:Rules53 .f 128 ⟨30000003000,9097172272,-1974667859,1283476533,13716523867,-15000000000,-691194526,0,1151289443,1974670979,651266462,2300149107,-8467968254,10,863153017,807793213,86399225⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have s:=h.q.hX
  have t:=h.q.hv.1
  have x:=h.q.hr
  have y:=hz.hw
  have o:=h.limit
  have u0:=h.q.he.1
  have u1:=h.q.hv.2
  have u8:=h.pay.pos
  have v5:=h.q.he.2
  have v7:=h.pay.pole.1
  have v9:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact p0 Kq 0 ζ m h.q.hi t h.q.hs h.bi h.cz u8 v7 re ezr erz t0 l0 x0 y0
  ·rcases h.fix with l|⟨l,v6,v8⟩
   ·rcases h.zeros60 with ⟨u6,u4⟩|⟨u6,u4⟩|⟨u6,u4,v1,u3⟩|⟨u6,u4,v1,u3⟩|⟨u6,u4,v1,u3⟩|⟨u6,u4,v1,u3⟩|⟨u6,u4,v1,u3⟩
    ·exact g0 Yd 0 l u6
    ·exact q0 K0 0 ζ m n s t u1 h.bi h.cz o re ut rb ez t0 y0 l u4
    ·rcases h.zero67plus with u2|u2|u2|u2|⟨u2,v4⟩|u2|u2|u2;exact g0 Yd 0 l u2;exact r0 Y1 0 u4 u2;exact q0 K0 1 ζ m n s t x h.bi h.cz ut ez erz t0 y0 l v1 u3 u2;exact q0 K0 2 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l u2;exact q0 K0 3 ζ m n s t u1 x h.bi h.cz o v7 ut ezr t0 y0 u2 v4;exact q0 K0 4 ζ m n s u0 t u1 x h.bi h.cz ut y t0 y0 l v1 u2;exact q0 K0 5 ζ m n s t u1 x h.bi h.cz o ut ezr y t0 y0 l u2;exact q0 K0 6 ζ m n s t u1 x h.bi h.cz o re ut y t0 y0 l u2
    ·rcases h.noGPay with u2|⟨u2,v4⟩|u2;exact FQ.f8 Ye 0 u0 t u1 h.b0 h.so az y t0 u2;exact g0 Yd 0 l u2;rcases h.zero67 with d|d|d|⟨d,u7⟩|d|d|d;exact g0 Yd 0 l d;exact r0 Y1 0 u4 d;rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yd 0 l j;exact r0 Y1 0 u4 j;exact q0 K0 7 ζ m n s x h.bi h.cz re ut ez ezr t0 y0 l u3 d j;exact q0 K0 2 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K0 8 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l u5;exact q0 K0 9 ζ m n s u0 t x h.bi h.cz ut ez y t0 y0 l u3 j;exact q0 K0 10 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K0 11 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yd 0 l j;exact r0 Y1 0 u4 j;exact q0 K0 12 ζ m n s t u1 x h.bi h.cz re ut t0 y0 l u3 u7 j;exact q0 K0 2 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K0 13 ζ m n s u0 t u1 x h.bi h.cz o ut erz t0 y0 l u5;exact q0 K0 14 ζ m n s u0 t u1 x h.bi h.cz ut erz t0 y0 l u3 j;exact q0 K0 15 ζ m n s u0 t u1 x h.bi h.cz o ut erz t0 y0 l j;exact q0 K0 11 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K1 0 ζ m n s u0 t u1 x h.bi h.cz ut erz t0 y0 l u3 d;rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yd 0 l j;exact r0 Y1 0 u4 j;exact q0 K1 1 ζ m n s t u1 x h.bi h.cz re ut t0 y0 l u3 d j;exact q0 K0 2 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K0 13 ζ m n s u0 t u1 x h.bi h.cz o ut erz t0 y0 l u5;exact q0 K0 14 ζ m n s u0 t u1 x h.bi h.cz ut erz t0 y0 l u3 j;exact q0 K0 15 ζ m n s u0 t u1 x h.bi h.cz o ut erz t0 y0 l j;exact q0 K0 11 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yd 0 l j;exact r0 Y1 0 u4 j;exact q0 K1 2 ζ m n s t x h.bi h.cz re ut ez t0 y0 l u3 d j;exact q0 K0 2 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K1 3 ζ m n s u0 t x h.bi h.cz o ut ez t0 y0 l j u5;exact q0 K0 9 ζ m n s u0 t x h.bi h.cz ut ez y t0 y0 l u3 j;exact q0 K0 10 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K0 11 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j
    ·exact q0 K1 4 ζ m n s t u1 x h.bi h.cz re ut erz t0 y0 l v1 u3
    ·rcases h.noGPay with u2|⟨u2,v4⟩|u2;exact FQ.f8 Ye 0 u0 t u1 h.b0 h.so az y t0 u2;exact g0 Yd 0 l u2;rcases h.zero67 with d|d|d|⟨d,u7⟩|d|d|d;exact g0 Yd 0 l d;exact r0 Y1 0 u4 d;rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yd 0 l j;exact r0 Y1 0 u4 j;exact q0 K1 5 ζ m n s x h.bi h.cz re ut ezr erz t0 y0 l u3 d j;exact q0 K0 2 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K1 3 ζ m n s u0 t x h.bi h.cz o ut ez t0 y0 l j u5;exact q0 K1 6 ζ m n s u0 t x h.bi h.cz ut ez y t0 y0 l u3 j;exact q0 K0 10 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K0 11 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yd 0 l j;exact r0 Y1 0 u4 j;exact q0 K1 7 ζ m n s t u1 x h.bi h.cz re ut t0 y0 l u3 u7 j;exact q0 K0 2 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K1 8 ζ m n s t u1 x h.bi h.cz o re ut y t0 y0 l u5;exact q0 K1 9 ζ m n s t u1 x h.bi h.cz re ut y t0 y0 l u3 j;exact q0 K1 10 ζ m n s t u1 x h.bi h.cz o re ut y t0 y0 l j;exact q0 K0 6 ζ m n s t u1 x h.bi h.cz o re ut y t0 y0 l j;exact q0 K1 11 ζ m n s t u1 x h.bi h.cz re ut y t0 y0 l u3 d;rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yd 0 l j;exact r0 Y1 0 u4 j;exact q0 K1 12 ζ m n s t u1 x h.bi h.cz re ut t0 y0 l u3 d j;exact q0 K0 2 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K1 8 ζ m n s t u1 x h.bi h.cz o re ut y t0 y0 l u5;exact q0 K1 9 ζ m n s t u1 x h.bi h.cz re ut y t0 y0 l u3 j;exact q0 K1 10 ζ m n s t u1 x h.bi h.cz o re ut y t0 y0 l j;exact q0 K0 6 ζ m n s t u1 x h.bi h.cz o re ut y t0 y0 l j;rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yd 0 l j;exact r0 Y1 0 u4 j;exact q0 K1 13 ζ m n s t u1 x h.bi h.cz re ut t0 y0 l u3 d j;exact q0 K0 2 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K1 8 ζ m n s t u1 x h.bi h.cz o re ut y t0 y0 l u5;exact q0 K1 9 ζ m n s t u1 x h.bi h.cz re ut y t0 y0 l u3 j;exact q0 K1 10 ζ m n s t u1 x h.bi h.cz o re ut y t0 y0 l j;exact q0 K0 6 ζ m n s t u1 x h.bi h.cz o re ut y t0 y0 l j
    ·rcases h.noGPay with u2|⟨u2,v4⟩|u2;exact FQ.f8 Ye 0 u0 t u1 h.b0 h.so az y t0 u2;exact g0 Yd 0 l u2;rcases h.zero67 with d|d|d|⟨d,u7⟩|d|d|d;exact g0 Yd 0 l d;exact r0 Y1 0 u4 d;rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yd 0 l j;exact r0 Y1 0 u4 j;exact q0 K1 14 ζ m n s x h.bi h.cz re ut ez ezr t0 y0 l u3 d j;exact q0 K0 2 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K0 8 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l u5;exact q0 K1 15 ζ m n s u0 t x h.bi h.cz ut ez y t0 y0 l u3 j;exact q0 K0 10 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K0 11 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yd 0 l j;exact r0 Y1 0 u4 j;exact q0 K6 0 ζ m n s t u1 x h.bi h.cz re ut t0 y0 l u3 u7 j;exact q0 K0 2 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K1 8 ζ m n s t u1 x h.bi h.cz o re ut y t0 y0 l u5;exact q0 K6 1 ζ m n s t u1 x h.bi h.cz re ut y t0 y0 l u3 j;exact q0 K1 10 ζ m n s t u1 x h.bi h.cz o re ut y t0 y0 l j;exact q0 K0 11 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K6 2 ζ m n s t u1 x h.bi h.cz re ut y t0 y0 l u3 d;rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yd 0 l j;exact r0 Y1 0 u4 j;exact q0 K6 3 ζ m n s t u1 x h.bi h.cz re ut t0 y0 l u3 d j;exact q0 K0 2 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K1 8 ζ m n s t u1 x h.bi h.cz o re ut y t0 y0 l u5;exact q0 K6 1 ζ m n s t u1 x h.bi h.cz re ut y t0 y0 l u3 j;exact q0 K1 10 ζ m n s t u1 x h.bi h.cz o re ut y t0 y0 l j;exact q0 K0 11 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yd 0 l j;exact r0 Y1 0 u4 j;exact q0 K6 4 ζ m n s t x h.bi h.cz re ut ez t0 y0 l u3 d j;exact q0 K0 2 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K0 8 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l u5;exact q0 K1 15 ζ m n s u0 t x h.bi h.cz ut ez y t0 y0 l u3 j;exact q0 K0 10 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j;exact q0 K0 11 ζ m n s u0 t x h.bi h.cz o ut ez y t0 y0 l j
   ·rcases h.cash67 with u6|⟨u6,u4⟩;exact g0 Yd 1 l u6;exact q0 K6 5 ζ m n s u0 t u1 x h.bi h.cz v9 ezr erz az t0 y0 u4
  ·have tf:4*(k-r+w)≤ -128:=by clear ζ;omega
   rcases h.fix with l|⟨l,v6,v8⟩
   ·rcases splitGap53 h.q.hp (by decide) 15 with u6|u6
    ·exact FQ.f6 K16 0 t ez kwz tf u6
    ·rcases splitMultiple53 hb0 (by decide) (-2) with u2|u2
     ·exact p0 Kq 1 ζ m n s v5 t h.q.hK h.bi h.cz u8 ut ez kwz y0 l u2
     ·rcases h.zeros60 with ⟨d,u7⟩|⟨d,u7⟩|⟨d,u7,u9,v2⟩|⟨d,u7,u9,v2⟩|⟨d,u7,u9,v2⟩|⟨d,u7,u9,v2⟩|⟨d,u7,u9,v2⟩
      ·exact g0 Yd 0 l d
      ·rcases splitGap53 (remAeps73 a) (by decide) 0 with j|j
       ·rcases h.vCases with v0|⟨v0,y4,y5,y6,y7,y1⟩
        ·rcases step53 w 0 with v3|v3;exact p0 Kq 2 ζ m n s h.q.hi h.q.hK h.bi h.cz u8 ut y0 l u6 u2 v0 v3;exact j0 Kb 0 ζ m n s t u1 h.so h.cz u8 ut ay ez tf y0 l u7 j v3
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv v0
         exact p0 Kq 3 ζ m n s h.q.hi h.bi h.cz u8 v7 kz kwz y0 u6 v0 y1 ve
       ·rcases step53 w 0 with v0|v0
        ·rcases h.vCases with v3|⟨v3,y2,y8,y9,w0,w1⟩
         ·exact p0 Kq 4 ζ m n s h.q.hi h.q.hK h.bi h.cz u8 ut y0 l u6 u2 v0 v3
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv v3
          exact FQ.f2 K15 0 ya j y2
        ·exact p0 Kq 5 ζ m n s v5 t h.bi h.so h.cz u8 ut ez tf y0 l v0
      ·exact q0 K6 6 ζ m n s t h.bi h.so h.cz u8 v9 ut ez tf y0 l u7 u9
      ·exact q0 K6 7 ζ m n s v5 t h.bi h.so h.cz ut ez tf y0 l u7 u9 v2
      ·exact q0 K6 6 ζ m n s t h.bi h.so h.cz u8 v9 ut ez tf y0 l u7 u9
      ·exact q0 K6 8 ζ m n s v5 t h.bi h.so h.cz ut ez tf y0 l u7 u9 v2
      ·exact q0 K6 9 ζ m n s v5 t h.bi h.so h.cz ut ez tf y0 l u7 u9 v2
   ·rcases h.cash67 with u6|⟨u6,u4⟩;exact g0 Yd 1 l u6;rcases h.uCases with u2|⟨u2,v4,y3,w2,w3⟩;rcases splitGap53 h.q.hp (by decide) 15 with d|d;exact FQ.f6 K16 0 t ez kwz tf d;rcases splitGap53 h.modT (by decide) 0 with j|j;exact FQ.f2 K15 1 l u2 j;exact p0 Kq 6 ζ m n s v5 h.q.hi t h.bi h.so h.cz u8 kwz y0 u2 d j;exact q0 K6 10 ζ m n s v5 h.bi h.cz u8 uk ez kwz tf y0 v6 u4 u2 y3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,j⟩|⟨m,j⟩;rcases hf with l|l;exact j0 Kb 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av uk cm hg ie lf j l;exact j0 Kb 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg m j l;exact q0 K6 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pos um ut cm ef gr her j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hv.1
  have m:=h.pay.pos
  have n:=h.q.he.2
  have s:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact f0 Kx 0 ζ s n l h.q.ha h.bi h.so h.cz m ut av hg hk hs hL hX wax0 wax1 j;exact j0 Kb 3 ζ s n l h.bi h.so h.cz m um ut hg ie hk hL hX wax0 wax1 j;rcases nu with j|j;exact f0 Kx 1 ζ s n l h.q.ha h.bi h.so h.cz m ut av hg hk hs wax0 wax1 wax2 wax3 j;exact j0 Kb 4 ζ s n l h.bi h.so h.cz m um ut hg ie hk wax0 wax1 wax2 wax3 j;rcases nu with j|j;exact f0 Kx 2 ζ s n l h.q.ha h.bi h.so h.cz m ut av hg hk hs wax0 wax1 wax2 wax3 j;exact j0 Kb 5 ζ s n l h.bi h.so h.cz m um ut hg ie hk wax0 wax1 wax2 wax3 j;exact q0 K6 12 ζ s l h.bi h.so h.cz m re ut ur ue hk hs g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact f0 Kx 3 ζ n l h.q.ha h.bi h.so h.cz m h.pay.pole.1 av cm hk hs hX lmu xmu g0x0 y j;rcases nearDiv53 nuq with x|⟨x,u0⟩;exact j0 Kb 6 ζ n l h.bi h.so h.cz m um ut cm ie hk lmu xmu g0x0 y j x;rcases h.bucket hg with o|⟨o,d⟩|⟨o,d⟩|⟨o,d⟩;exact g0 Yd 2 g0x0 o;exact j0 Kb 7 ζ l h.bi h.so h.cz m re ut ur ue hk hs xmu g0x0 y x u0 d;exact j0 Kb 8 ζ l h.bi h.so h.cz m re ut ur ue hk hs xmu y x u0 o d;exact j0 Kb 9 ζ l h.bi h.so h.cz m re ut ur ue cm hk hs xmu y x u0 d
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.hv.1
  have n:=h.q.hc
  have s:=h.q.he.2
  have t:=h.q.hL
  have o:=h.q.hX
  have u1:=h.pay.pos
  have u3:=h.pay.pole.1
  have u4:=h.q.ha
  have u6:=h.q.hi
  have u9:=h.q.hv.2
  have v0:=high.w2
  have v6:=h.pay.floor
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
   ·exact FQ.f8 Ye 1 m u9 u4 h.b0 h.so hg hw l wax0
   ·exact FQ.f8 Ye 2 m u9 u4 h.b0 h.so hg hw l wax0
   ·exact j0 Kb 10 ζ n o s m h.so h.cz u1 ut av hg ie la hw l wax0 wax1 wax2
   ·exact j0 Kb 11 ζ n t o s u6 m u4 h.bi h.cz u1 u3 av hg la l wax0 wax1
   ·exact j0 Kb 12 ζ n s u6 m u4 h.bi h.cz u1 u3 av hg la l wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) 44 with j|j;exact j0 Kb 13 ζ n t s m u9 u4 h.cz u1 u3 av hg la l wax0 wax1 wax2 j;rcases h.uCases with u0|⟨u0,v1,v3,v7,v8⟩;rcases step53 a 0 with u5|u5;exact j0 Kb 14 ζ n t h.q.he.1 u6 h.bi h.cz u1 u3 av l g0x0 wax0 wax1 wax2 j u0 u5;rcases step53 k 83 with u8|u8;exact q0 K6 13 ζ n t m h.bi h.so h.cz u1 u3 ie g0x0 wax0 wax1 wax2 j u0 u8;rcases h.vCases with u7|⟨u7,v4,v9,y0,y1,y2⟩;exact j0 Kb 15 ζ n t u6 h.bi h.cz u1 u3 l g0x0 wax0 wax1 wax2 j u0 u5 u8 u7;exact j0 Kc 0 ζ n t u6 h.bi h.cz u1 u3 ie l g0x0 wax0 wax1 wax2 j u0 u7 v4;rcases step53 r 91 with u5|u5;rcases h.cash67 with u8|⟨u8,v5⟩;exact g0 Yd 1 v1 u8;rcases step53 T 2 with u7|u7;exact j0 Kc 1 ζ n t s m h.bi h.so h.cz um hg l wax0 wax1 wax2 v3 u5 v5 u7;exact j0 Kc 2 ζ n t s m h.bi h.so h.cz u1 um hg l wax0 wax1 wax2 v3 u5 u7;exact q0 K6 14 ζ n t s u6 m h.bi h.so h.cz u1 um g0x0 wax0 wax1 wax2 v1 u5
   ·rcases h.mains60 high with ⟨j,x⟩|⟨j,x,u2,d⟩|⟨j,x,u2,d⟩|⟨j,x,u2,d,v2⟩|⟨j,x,u2,d,v2⟩;rcases h.cash67 with u0|⟨u0,v1⟩;exact g0 Yd 1 j u0;exact j0 Kc 3 ζ n o s m h.bi h.cz v6 av ie lm l v0 g0x0 wax0 wax1 wax2 v1;rcases step53 p 373 with u0|u0;exact j0 Kc 4 ζ n o s m h.bi h.cz ut ie l g0x0 wax0 wax1 wax2 j u2 d u0;exact j0 Kc 5 ζ n o s m u4 h.bi h.cz ut lm v0 g0x0 wax0 wax1 wax2 j u2 u0;exact j0 Kc 6 ζ n o s u9 h.bi h.cz ut lm l v0 g0x0 wax0 wax1 wax2 j x d;exact j0 Kc 7 ζ n o s m h.bi h.cz ut ie lm l g0x0 wax0 wax1 wax2 j x d;exact j0 Kc 8 ζ n o m u9 h.bi h.cz ut ie lm l g0x0 wax0 wax1 wax2 j x d
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,x⟩|⟨j,x,u2,d⟩|⟨j,x,u2,d⟩|⟨j,x,u2,d,v2⟩|⟨j,x,u2,d,v2⟩;exact j0 Kc 9 ζ n t o s m h.bi h.cz v6 av ie lm l v0 g0x0 wax0 y7 x;exact j0 Kc 10 ζ n t o m u9 u4 h.bi h.cz ut l v0 g0x0 wax0 y7 j u2 d;exact j0 Kc 11 ζ n t o s h.bi h.cz ut ie lm l v0 g0x0 wax0 y7 j x d;exact j0 Kc 12 ζ n t o m u9 h.bi h.cz ut ie lm l g0x0 wax0 y7 j x d;exact j0 Kc 13 ζ n t o s m h.bi h.cz ut ie lm l g0x0 wax0 y7 j x d
    ·exact j0 Kc 14 ζ n t o s m h.bi h.cz u3 v6 av ie lm l v0 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact j0 Kc 15 ζ t o s u6 m u4 h.bi h.cz u1 u3 av lm la l g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact j0 K17 0 ζ t o s u6 m u4 h.bi h.cz u1 u3 av lm la l g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact j0 K17 1 ζ t o s u6 m u4 h.bi h.cz u1 u3 av lm la l g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x169y0r1

section ProofsLocalPay71PriceProofF12863x223
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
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
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x223:Rules53 .f 512 ⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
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
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact p0 Kn 0 ζ m u7 t u1 h.b0 h.cz u6 v8 un ezr erz t0 l0 x0 y0
  ·rcases h.noGPay with u3|⟨u3,u9⟩|u3;exact FQ.f8 Yi 0 u0 t d h.b0 h.so az v0 t0 u3;rcases h.cash67 with l|⟨l,o⟩;exact g0 Yf 0 u3 l;exact q0 K3 0 ζ m n s u0 t d u1 h.b0 h.cz h.pay.floor av ezr erz t0 y0 o;rcases h.zeros60 with ⟨l,o⟩|⟨l,o⟩|⟨l,o,v1,u4⟩|⟨l,o,v1,u4⟩|⟨l,o,v1,u4⟩|⟨l,o,v1,u4⟩|⟨l,o,v1,u4⟩;rcases h.cash67 with j|⟨j,u5⟩;exact g0 Yf 0 l j;exact q0 K3 1 ζ m n s u0 t d h.b0 h.cz av ezr erz az t0 y0 u3 u5;exact q0 K3 2 ζ m n s t d u1 h.b0 h.cz u2 ut ez t0 y0 u3 l o;rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yf 1 l j;exact r0 Y1 0 o j;exact q0 K3 3 ζ m n s t d h.b0 h.cz ut ez ezr v0 t0 y0 l u4 j;rcases step53 r 85 with x|x;rcases splitGap53 v3 (by decide) 42 with y|y;exact q0 K3 4 ζ m n s u0 t h.b0 h.cz u2 ut ez erz t0 y0 l j y;exact FQ.f2 Kt 0 u0 x y;exact q0 K3 5 ζ m n s u0 t h.b0 h.cz h.pay.floor ut ez v0 t0 y0 l j x;exact q0 K3 6 ζ m n s t d u1 h.b0 h.cz u2 ut ezr t0 y0 l j u5;exact q0 K3 7 ζ m n s u0 t d h.b0 h.cz ut az v0 t0 y0 l v1 j;exact q0 K3 8 ζ m n s u0 t d h.b0 h.cz u2 ut ezr v0 t0 y0 l j;exact q0 K3 9 ζ m n s u0 t d h.b0 h.cz u2 ut ezr v0 t0 y0 l j;rcases h.zero67 with j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yf 1 l j;exact r0 Y1 0 o j;exact q0 K3 10 ζ m n s u0 u1 h.b0 h.cz u2 ut ez ezr t0 y0 l u4 j;exact q0 K3 11 ζ m n s t d u1 h.b0 h.cz u2 ut erz t0 y0 l u4 u5;exact q0 K3 12 ζ m n s u0 t d u1 h.b0 h.cz ut erz t0 y0 l u4 j;exact q0 K3 13 ζ m n s u0 t d u1 h.b0 h.cz u2 ut erz t0 y0 l j;exact q0 K3 14 ζ m n s u0 t d u1 h.b0 h.cz u2 ut erz t0 y0 l j;exact q0 K3 15 ζ m n s t d h.b0 h.cz ut ez erz az t0 y0 l v1 u4;rcases h.zero67 with j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yf 1 l j;exact r0 Y1 0 o j;exact q0 Kj 0 ζ m n s u0 t h.b0 h.cz u2 ut ez erz t0 y0 l u4 j;exact q0 Kj 1 ζ m n s t d u1 h.b0 h.cz u2 ut erz t0 y0 l j u5;exact q0 Kj 2 ζ m n s u0 t d u1 h.b0 h.cz ut erz t0 y0 l u4 j;exact q0 Kj 3 ζ m n s u0 t d u1 h.b0 h.cz u2 ut v0 t0 y0 l j;exact q0 K3 14 ζ m n s u0 t d u1 h.b0 h.cz u2 ut erz t0 y0 l j;rcases h.zero67 with j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yf 1 l j;exact r0 Y1 0 o j;exact q0 Kj 4 ζ m n s u0 t h.b0 h.cz u2 ut ez erz t0 y0 l u4 j;exact q0 Kj 1 ζ m n s t d u1 h.b0 h.cz u2 ut erz t0 y0 l j u5;exact q0 Kj 5 ζ m n s u0 t d u1 h.b0 h.cz ut erz t0 y0 l u4 j;exact q0 Kj 3 ζ m n s u0 t d u1 h.b0 h.cz u2 ut v0 t0 y0 l j;exact q0 K3 14 ζ m n s u0 t d u1 h.b0 h.cz u2 ut erz t0 y0 l j
  ·have tf:4*(k-r+w)≤ -512:=by clear ζ;omega
   rcases h.fix with u3|⟨u3,u9,y3⟩
   ·rcases h.neg hz with l|⟨l,o⟩
    ·rcases splitGap53 v3 (by decide) 63 with j|j
     ·exact FQ.f6 Yh 0 t ez kwz tf j
     ·rcases h.vCases with x|⟨x,v9,y1,v7,y2,v4⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with y|y;exact p0 Kn 1 ζ m n s v2 h.b0 h.so h.cz u6 ut ez kwz y0 u3 x y;exact p0 Kn 2 ζ m n s u7 h.b0 h.so h.cz u6 ut kwz y0 u3 j x y
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
       exact p0 Kn 3 ζ m n s u7 h.b0 h.cz u6 v8 tf y0 l x v7 v4 ve
    ·rcases splitGap53 v3 (by decide) 63 with j|j
     ·exact FQ.f5 Yg 0 v2 t tf o j
     ·rcases h.vCases with x|⟨x,v9,y1,v7,y2,v4⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with y|y;exact p0 Kn 4 ζ m n s v2 h.b0 h.cz u6 ut ez kwz y0 u3 l x y;exact p0 Kn 5 ζ m n s u7 h.b0 h.cz u6 ut kwz y0 u3 l j x y
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
       rcases splitGap53 v3 (by decide) 64 with y|y;exact FQ.f5 Yg 1 tf o x ve y;exact p0 Kn 6 ζ m n s u7 h.b0 h.cz u6 v8 kz y0 o x v4 ve y
   ·rcases h.cash67 with l|⟨l,o⟩;exact g0 Yf 0 u3 l;rcases h.uCases with j|⟨j,u5,v5,y4,y5⟩;rcases splitGap53 v3 (by decide) 63 with x|x;exact FQ.f6 Yh 0 t ez kwz tf x;rcases splitGap53 h.modT (by decide) 0 with y|y;exact FQ.f2 Kt 1 u3 j y;exact p0 Kn 7 ζ m n s v2 u7 h.b0 h.so h.cz u6 kwz y0 u9 j x y;rcases splitGap53 v3 (by decide) 63 with x|x;exact FQ.f6 Yh 0 t ez kwz tf x;rcases step53 T 10 with y|y;rcases step53 w 0 with u8|u8;exact q0 Kj 6 ζ m n s u7 h.b0 h.cz uk tf y0 u9 o j v5 x y u8;exact q0 Kj 7 ζ m n s v2 h.b0 h.cz u6 uk ez tf y0 u9 o j v5 u8;rcases h.neg hz with u8|⟨u8,y6⟩;rcases splitGap53 h.modT (by decide) 2 with v6|v6;exact FQ.f2 Kt 2 um y v6;exact p0 Kn 8 ζ m n s v2 u7 h.b0 h.cz u6 um uk y0 u9 x u8 v6;exact q0 Kj 8 ζ m n s v2 u7 h.b0 h.cz u6 um kwz y0 u9 o v5 x u8
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,j⟩|⟨m,j⟩;rcases hf with l|l;exact j0 Kd 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.floor um ut av uk cm hg j l;exact j0 Kd 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg m j l;exact j0 Kd 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.floor ut uv av cm ie gr her hw j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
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
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact f0 Ku 0 ζ d n s h.q.ha h.b0 h.cz l u3 un av hg hk hs hL hX wax0 wax1 j;exact j0 Kd 3 ζ d n s u4 h.b0 h.cz l ut uv hg hk hs hL hX wax0 wax1 j
   ·rcases nu with j|j;exact f0 Ku 1 ζ d n s h.q.ha h.b0 h.cz l u3 un av hg hk hs wax0 wax1 wax2 wax3 j;exact j0 Kd 4 ζ d n s u4 h.b0 h.cz l ut uv hg hk hs wax0 wax1 wax2 wax3 j
   ·rcases nu with j|j;exact f0 Ku 2 ζ d n s h.q.ha h.b0 h.cz l u3 un av hg hk hs wax0 wax1 wax2 wax3 j;exact j0 Kd 5 ζ d n s u4 h.b0 h.cz l ut uv hg hk hs wax0 wax1 wax2 wax3 j
   ·rcases h.vCases with j|⟨j,v1,v2,v3,v4,u6⟩
    ·rcases h.cash67 with m|⟨m,u0⟩;exact q0 Kj 9 ζ d s h.q.hr h.q.hs h.b0 h.cz l re ut hk g0x0 wax0 wax1 wax2 j m;rcases h.uCases with x|⟨x,o,u7,v5,v6⟩;exact q0 Kj 10 ζ d h.q.hr h.q.hs h.b0 h.cz l re ue hk g0x0 wax0 wax1 wax2 j m x;exact j0 Kd 6 ζ d n u4 h.b0 h.cz l uk ur hk g0x0 wax0 wax1 wax2 j u0 x u7
    ·have vr:=hv j
     rcases splitGap53 h.q.hp (by decide) 0 with m|m;exact FQ.f2 Kt 3 n vr m;exact q0 Kj 11 ζ d s h.b0 h.cz l u3 ie hk hs g0x0 wax0 wax1 wax2 j u6 m
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j
   ·exact f0 Ku 3 ζ n s h.q.ha h.b0 h.cz l u3 un av cm hk hs hX lmu xmu g0x0 y j
   ·rcases nearDiv53 nuq with m|⟨m,u0⟩
    ·exact j0 Kd 7 ζ n s u4 h.b0 h.cz l ut uv cm hk hs lmu xmu g0x0 y j m
    ·rcases h.bucket hg with x|⟨x,o⟩|⟨x,o⟩|⟨x,o⟩
     ·exact g0 Yf 2 g0x0 x
     ·rcases h.vCases with u2|⟨u2,v7,v8,v9,y0,u8⟩
      ·rcases h.cash67 with u1|⟨u1,u9⟩;exact j0 Kd 8 ζ s h.q.hr h.q.hs h.b0 h.cz l re ut hk xmu g0x0 y m u0 o u2 u1;rcases h.uCases with u5|⟨u5,y1,v0,y2,y3⟩;exact j0 Kd 9 ζ h.q.hr h.q.hs h.b0 h.cz l re ue hk xmu g0x0 y m u0 o u2 u1 u5;exact f0 Ku 4 ζ n u4 h.b0 h.cz l uk ur hk xmu g0x0 y m u0 o u2 u9 u5 v0
      ·have vr:=hv u2
       rcases splitGap53 h.q.hp (by decide) 0 with u1|u1;exact FQ.f2 Kt 3 n vr u1;exact j0 Kd 10 ζ s h.b0 h.cz l u3 ie hk hs xmu g0x0 y m u0 o u2 u8 u1
     ·exact j0 Kd 11 ζ n s h.b0 h.cz l ut uv ue hk hs rv xmu y m u0 x o
     ·exact j0 Kd 12 ζ n s h.b0 h.cz l ut uv ue hk hs rv xmu y m u0 x o
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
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
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Yi 1 u2 t u5 h.b0 h.so hg hw l wax0
   ·exact FQ.f8 Yi 2 u2 t u5 h.b0 h.so hg hw l wax0
   ·exact j0 Kd 13 ζ o s m t u5 h.b0 h.cz u9 u8 un av hg la l wax0 wax1 wax2
   ·exact j0 Kd 14 ζ o d s m t u5 h.b0 h.cz u9 u8 un av hg la l wax0 wax1
   ·exact j0 Kd 15 ζ o m t u5 h.b0 h.cz u9 u8 un av hg la l wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) 178 with j|j;exact FQ.f9 K1a 0 m u2 t u5 h.b0 h.so hg l wax0 j;rcases h.vCases with n|⟨n,u3,v0,u6,v3,v5⟩;rcases h.uCases with u0|⟨u0,v2,v6,v8,v9⟩;exact j0 Ke 0 ζ o d h.q.hi u5 h.b0 h.cz u9 u8 la l g0x0 wax0 wax1 wax2 j n u0;exact j0 Ke 1 ζ o d m h.q.hi h.b0 h.so h.cz u9 um hg l wax0 wax1 wax2 n v2 v6;rcases splitGap53 h.q.hp (by decide) 179 with u0|u0;exact FQ.f6 Yh 1 m hg l wax0 u3 u6 u0;exact j0 Ke 2 ζ o d h.q.hi h.b0 h.cz u8 v1 ie l g0x0 wax0 wax1 wax2 n u3 v5 u0
   ·rcases h.mains60 high with ⟨j,x⟩|⟨j,x,u4,u1⟩|⟨j,x,u4,u1⟩|⟨j,x,u4,u1,v4⟩|⟨j,x,u4,u1,v4⟩;rcases h.cash67 with n|⟨n,u3⟩;exact g0 Yf 0 j n;rcases splitGap53 h.modT (by decide) 174 with u0|u0;rcases h.vCases with v7|⟨v7,y2,y3,y4,y0,y5⟩;exact j0 Ke 3 ζ o s t h.b0 h.cz v1 av ie lm l g0x0 wax0 wax1 wax2 u3 u0 v7;exact g0 Yf 0 j y0;exact j0 Ke 4 ζ o s m u2 t h.b0 h.cz v1 av lm l u7 g0x0 wax0 wax1 wax2 u0;rcases step53 p 1653 with n|n;exact j0 Ke 5 ζ o s u2 t h.b0 h.cz ut l g0x0 wax0 wax1 wax2 j x u4 u1 n;rcases h.vCases with u0|⟨u0,v2,v6,v8,v9,y1⟩;exact j0 Ke 6 ζ o s m u5 h.b0 h.cz ut hg lm l wax0 wax1 wax2 j u4 n u0;exact j0 Ke 7 ζ o s m t h.b0 h.cz u8 l u7 g0x0 wax0 wax1 wax2 u1 u0 v2 y1;rcases h.vCases with n|⟨n,u3,v0,u6,v3,v5⟩;exact j0 Ke 8 ζ o s m h.b0 h.cz ut lm l high.w5 g0x0 wax0 wax1 wax2 j x u1 n;exact FQ.f6 Yh 2 m h.q.hi u7 u4 n u3;exact j0 Ke 9 ζ o s u2 t h.b0 h.cz ut ie lm l g0x0 wax0 wax1 wax2 j x u1;exact j0 Ke 10 ζ o s m u2 h.b0 h.cz ut ie lm l g0x0 wax0 wax1 wax2 j x u1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,x⟩|⟨j,x,u4,u1⟩|⟨j,x,u4,u1⟩|⟨j,x,u4,u1,v4⟩|⟨j,x,u4,u1,v4⟩;exact j0 Ke 11 ζ o d s m u2 t u5 h.b0 h.cz v1 av lm l g0x0 wax0 y7 x;exact j0 Ke 12 ζ o d s m u2 t h.b0 h.cz ut l u7 g0x0 wax0 y7 j u4 u1;exact j0 Ke 13 ζ o d s m h.b0 h.cz ut ie lm l u7 high.w5 g0x0 wax0 y7 j u1;exact j0 Ke 14 ζ o d s u2 t h.b0 h.cz ut ie lm l g0x0 wax0 y7 j x u1;exact j0 Ke 15 ζ o d s m u2 h.b0 h.cz ut ie lm l g0x0 wax0 y7 j x u1
    ·exact j0 Kk 0 ζ o d s m u2 t h.b0 h.cz v1 ut av lm l u7 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with j|⟨j,x⟩|j;exact j0 Kk 1 ζ d s m t u5 h.b0 h.cz u9 u8 un av la l g0x0 g0x1 y j;exact j0 Kk 2 ζ s m t u5 h.b0 h.cz u9 u8 un av la l g0x0 g0x1 y j x;rcases h.mains60 high with ⟨n,u3⟩|⟨n,u3,v0,u6⟩|⟨n,u3,v0,u6⟩|⟨n,u3,v0,u6,v3⟩|⟨n,u3,v0,u6,v3⟩;rcases h.cash67 with u0|⟨u0,v2⟩;exact g0 Yf 0 n u0;exact j0 Kk 3 ζ d s m u2 t h.b0 h.cz v1 av lm l u7 g0x0 g0x1 y j v2;exact j0 Kk 4 ζ d s m u2 t h.b0 h.cz ut l u7 g0x0 g0x1 y j n v0 u6;exact j0 Kk 5 ζ d s m h.b0 h.cz ut ie lm l u7 high.w5 g0x0 g0x1 y j n u6;exact j0 Kk 6 ζ d s u2 t h.b0 h.cz ut ie lm l g0x0 g0x1 y j n u3 u6;exact j0 Kk 7 ζ d s m u2 h.b0 h.cz ut ie lm l g0x0 g0x1 y j n u3 u6
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with j|⟨j,x,u4⟩|j;exact j0 Kk 8 ζ d s m t u5 h.b0 h.cz u9 u8 un av la l g0x0 g0x1 y j;exact j0 Kk 9 ζ m h.b0 h.cz u9 u8 un av lm la l u7 g0x0 g0x1 y j x u4;exact j0 Kk 10 ζ d s m u2 t h.b0 h.cz v1 ut av lm l u7 g0x0 g0x1 y j
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact j0 Kk 11 ζ d s m h.q.hi h.b0 h.cz u9 u8 v1 un av lm l u7 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x223

section ProofsLocalPay72PriceProofF12863x117
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cj:List FQ.C:=[⟨[X1,Xdx,Xdy,X1k0,X18j],[4,4,4,1,4]⟩,⟨[Xw,Xnj,Xbq,X128,Xek,Xk9,X129],[10,12,-6,1,-6,2,10]⟩,⟨[X1,X1y,X5,Xnk,X29s,X29t,X1nt],[28,12,4,4,-1,4,12]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩]
private theorem Kr:FQ.allOk 6 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[⟨[X1,X7,X22,X1f,X4f,X5s,X5t,X1sx,X5u],[1,51,43,2,2,1,4,1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X9g,X4l,X40,Xut],[14,6,1,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X9g,X4l,X40,Xuu],[14,6,1,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X9g,X40,Xzq,X29u],[14,6,6,2,2,12,-6,1,10]⟩,⟨[Xw,Xiz,Xkf,Xvm,X1fk,Xxl,X4b,Xxk],[14,4,12,8,-3,6,6,12]⟩]
private theorem Kv:FQ.allOk 8 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[⟨[Xw,X7,X22,X1f,Xg,Xd6,Xrz,Xhl,X12a,X12b],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[X1,X7,X5,Xiy,X9g,Xob,Xoc,Xyn,X12c,X12d],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[Xw,X7,X5,X1f,Xs4,Xwd,Xwe,X1fl,X1d9,X4b],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[Xw,X7,X22,X1f,X4f,X9g,Xmf,X3k0,X1d9,Xkw],[10,14,6,2,2,12,-6,1,10,6]⟩]
private theorem Ky:FQ.allOk 9 Cl=true:=by decide +kernel
@[reducible] private noncomputable def Cm:List FQ.C:=[⟨[Xw,X7,X22,X1f,X4f,X3k1,X29v,X3k2,X3k3,X3k4,X3k5],[10,14,6,2,2,6,12,-6,1,10,6]⟩]
private theorem K1b:FQ.allOk 10 Cm=true:=by decide +kernel
@[reducible] private noncomputable def Cn:List FQ.C:=[⟨[Xln,X0,X1,X6,X3,Xa,X8,Xk,X1r,Xm,Xf,X4i,X2e,X4,Xj,X18],[1,qQ4,399622527,qR6,100,qI0,45806162,188191005,297732085,188191005,281697287,16000,-216149589,qU1,9368458,8193462]⟩,⟨[Xln,X0,Xt,X1b,Xc,X1,X4a,X6,X3,Xa,X2,X2i,X2s,Xi,Xb,X18k],[1,qQ4,qU1,9368458,767620377,211431522,281713287,qR6,100,qI0,242961545,485923090,8193462,939808584,197155383,47739615]⟩,⟨[Xln,X0,Xt,X1b,X1,X6,X3,Xa,X2,X2i,X2s,Xi,Xb,Xg8,X14b,X4b],[4,qB8,qB7,qC7,3916207596,qA8,400,qD5,qH5,64000,qC8,qL4,qH6,qW2,576661917,qR7]⟩,⟨[Xln,X0,Xt,X1b,Xc,X5,X7,Xe,X3,Xa,X2,Xl,Xaa,X2s,Xb,X92],[2,qI2,qL0,qL1,1232337623,1493831471,725766175,767636377,200,qA9,485923090,302903131,95479230,qL2,394310766,1739482557]⟩,⟨[Xln,X0,Xt,X1b,Xc,X1,X4a,X6,X3,Xa,X2i,X2s,Xi,Xo,X52,X18k],[1,qQ4,qU1,9368458,767620377,211431522,281713287,qR6,100,qI0,485923090,8193462,939808584,394310766,45806162,47739615]⟩,⟨[Xln,X0,Xt,X1b,X1,X6,X3,Xa,X2i,X2s,Xi,Xo,Xg8,X52,X14b,X4b],[4,qB8,qB7,qC7,3916207596,qA8,400,qD5,64000,qC8,qL4,1577243064,qW2,qH7,576661917,qR7]⟩,⟨[Xln,X0,Xt,X1b,Xc,X5,X7,Xe,X3,Xa,Xl,Xaa,X2s,Xo,X52,X92],[2,qI2,qL0,qL1,1232337623,1493831471,725766175,767636377,200,qA9,302903131,95479230,qL2,qH6,qP6,1739482557]⟩,⟨[Xln,X0,Xt,X1b,Xc,X1,X6,X3,Xa,X17,X1w,X2s,Xi,Xg8,X14b,X18l],[2,qI2,qL0,qL1,563394574,1394709224,qU2,200,qA9,408419606,563426574,qL2,qW3,qH5,147482315,qP6]⟩,⟨[Xln,X0,Xt,X1b,Xc,X1,X6,X3,Xa,X17,X1w,X2i,X2s,Xi,Xg8,Xyo],[1,qQ4,qU1,9368458,576661917,402389982,qR6,100,qI0,112597479,281713287,294964630,8193462,939808584,190958460,45806162]⟩,⟨[Xln,X0,Xt,X1b,X1,X6,X3,Xa,X8,Xaa,X2s,X1j,Xel,Xo,X3z,X2o],[2,qI2,qL0,qL1,1958135798,qU2,200,qA9,qP6,95479230,qL2,qW3,767636377,qH5,1535240754,1739482557]⟩,⟨[Xln,X0,Xt,X1b,X1,X6,X3,Xa,X8,X4i,Xaa,X2s,X1j,Xo,X3z,Xhc],[1,qQ4,qU1,9368458,697354612,qR6,100,qI0,45806162,281713287,47739615,8193462,-109541080,485923090,767620377,485923090]⟩]
private theorem Kl:FQ.allOk 15 Cn=true:=by decide +kernel
@[reducible] private noncomputable def Co:List FQ.C:=[⟨[Xln,X0,Xt,X1b,X9,X1,X5,Xg,X1i,X6,X3,X27,X30,Xf,X4x,Xx,X26],[4,qB8,qB7,qC7,1164068232,1065949852,4231757976,244662654,239053584,qA8,400,10022774,742815370,3995496156,399308125,qC8,45806162]⟩,⟨[Xln,X0,Xt,X1b,X9,X1,X5,Xg,X1i,X6,X3,X30,Xf,X4x,Xx,X2q,X26],[12,qG8,qI3,qI4,3752796820,2957302980,13176367080,252894810,qM2,qD8,1200,2228446110,12227035044,1238015471,qK5,10022774,137418486]⟩,⟨[Xln,X0,Xt,X1b,Xc,X1,X6,X3,Xs,X8,Xk,Xl,Xm,X4x,Xx,X2q,X5o],[3,428394273,87002088,28105374,452701459,907286796,62805303,300,1473215391,137418486,620335230,741321252,1039052250,501116533,24580386,qI0,1682573901]⟩,⟨[Xln,X0,Xt,X1b,X9,X1,X5,X6,X3,Xs,X8,X2,Xm,Xf,X4x,Xx,X72],[4,qB8,qB7,qC7,697925700,779576752,2940146040,qA8,400,qC0,38492108,144732540,827113640,2801721228,qN6,qC8,qA9]⟩,⟨[Xln,X0,Xt,X1b,X9,X1,Xg,X6,X3,Xs,X2,Xf,X16,X4x,Xx,Xb,X54],[4,qB8,qB7,qC7,484003740,779576752,827113640,qA8,400,qC0,qH5,2158761848,642959380,qN6,qC8,qH6,qA9]⟩,⟨[Xln,X0,Xt,X1b,X1,Xg,X6,X3,Xs,X2,Xm,Xf,X4x,Xx,Xb,X2h,X57],[4,qB8,qB7,qC7,779576752,1190928340,qA8,400,qC0,777371520,194474660,1685142508,qN6,qC8,594146872,353430300,qA9]⟩,⟨[Xln,X0,Xt,X1b,X1,Xg,X6,X3,X2,X10,Xf,X4x,Xx,Xb,X2v,X2h,X4m],[44,6283116004,1276030624,412212152,10090138472,15587379240,921144444,4400,8940036040,1166847960,20092364868,2203802007,360512328,6924564912,134082108,4363669180,172977040]⟩,⟨[Xln,X0,Xt,X1b,X1,Xg,X6,X3,Xs,X2,Xm,Xf,X4x,Xx,Xb,X2h,X4u],[12,qG8,qI3,qI4,2338730256,3572785020,qD8,1200,qU3,2332114560,583423980,5055427524,qU4,qK5,1782440616,781146220,qI0]⟩,⟨[Xln,X0,Xt,X1b,X1,Xg,X6,X3,Xs,X2,Xm,Xf,X4x,Xx,Xb,X2h,X59],[12,qG8,qI3,qI4,2338730256,4131074380,qD8,1200,qC0,2890403920,25134620,5613716884,qU4,qK5,2340729976,781146220,6978617]⟩,⟨[Xln,X0,Xt,X1b,X9,X1,X5,Xg,X6,X3,X2,Xf,X4x,Xx,Xb,X83,X54],[4,qB8,qB7,qC7,1126963120,1058721432,1285918760,827113640,qA8,400,qH5,2801721228,qN6,qC8,qH6,qC0,qA9]⟩,⟨[Xln,X0,Xt,X1b,X1,X5,Xg,X6,X3,X2,Xm,Xf,X4x,Xx,Xb,X83,X57],[4,qB8,qB7,qC7,1058721432,706860600,837498040,qA8,400,423941220,547904960,1685142508,qN6,qC8,240716572,qC0,qA9]⟩,⟨[Xln,X0,Xt,X1b,X1,X5,Xg,X1i,X6,X3,X2,Xf,X4x,Xx,Xb,X2v,X4m],[100,14279809100,2900069600,936845800,16584977720,10042383160,24318340360,7412293560,2093510100,10000,24296154500,52011620780,5008640925,819346200,19715538300,225392624,472469076]⟩,⟨[Xln,X0,Xt,X1b,X1,X5,Xg,X6,X3,X2,Xm,Xf,X4x,Xx,Xb,X83,X4u],[12,qG8,qI3,qI4,2897019616,qL5,2791638800,qD8,1200,1550968340,1364570200,5055427524,qU4,qK5,1001294396,qU3,qI0]⟩,⟨[Xln,X0,Xt,X1b,X1,X5,Xg,X6,X3,X2,Xm,Xf,X4x,Xx,Xb,X83,X59],[12,qG8,qI3,qI4,2617874936,qL5,3349928160,qD8,1200,2109257700,806280840,5613716884,qU4,qK5,1559583756,qC0,6978617]⟩,⟨[Xln,X0,Xt,X1b,X5,X1i,X6,X3,X1e,X2,X1r,Xf,X4x,Xx,Xb,X2z,X73],[4,qB8,qB7,qC7,169596040,128000,qA8,400,187045228,582121804,779448752,1964415188,qN6,qC8,398897156,418653020,qA9]⟩,⟨[Xln,X0,Xt,X1b,X9,X1,X5,Xg,X6,X3,Xs,X2,Xf,X4x,Xx,Xb,X54],[4,qB8,qB7,qC7,1126963120,779576752,1285918760,827113640,qA8,400,qC0,qH5,2801721228,qN6,qC8,qH6,qA9]⟩]
private theorem K7:FQ.allOk 16 Co=true:=by decide +kernel
@[reducible] private noncomputable def Cp:List FQ.C:=[⟨[Xln,X0,Xt,X1b,X1,X5,Xg,X6,X3,Xs,X2,Xm,Xf,X4x,Xx,Xb,X57],[4,qB8,qB7,qC7,779576752,706860600,837498040,qA8,400,qC0,423941220,547904960,1685142508,qN6,qC8,240716572,qA9]⟩,⟨[Xln,X0,Xt,X1b,X1,X5,Xg,X6,X3,X2,X1r,Xf,X4x,Xx,Xb,X2t,X4m],[44,6283116004,1276030624,412212152,7991710972,187872360,13818365660,921144444,4400,9979774310,1421067340,20769725028,2203802007,360512328,7964303182,qG9,223315744]⟩,⟨[Xln,X0,Xt,X1b,X1,X5,Xg,X6,X3,Xs,X2,Xm,Xf,X4x,Xx,Xb,X4u],[12,qG8,qI3,qI4,2338730256,qL5,2791638800,qD8,1200,qU3,1550968340,1364570200,5055427524,qU4,qK5,1001294396,qI0]⟩,⟨[Xln,X0,Xt,X1b,X1,X5,Xg,X6,X3,Xs,X2,Xm,Xf,X4x,Xx,Xb,X59],[12,qG8,qI3,qI4,2338730256,qL5,3349928160,qD8,1200,qC0,2109257700,806280840,5613716884,qU4,qK5,1559583756,6978617]⟩,⟨[Xln,X0,Xt,X1b,X1,X5,Xg,X6,X3,X2,X1r,Xf,X4x,Xx,Xb,X2y,X4m],[20,2855961820,580013920,187369160,3461302570,846700200,6490433810,418702020,2000,4640940305,436581190,9821435940,1001728185,163869240,3724817065,41871702,97700638]⟩,⟨[Xln,X0,Xt,X1b,Xc,X1,X7,Xe,X3,X27,X2,Xaa,X2s,Xi,Xb,X8p,X2z],[12,qG8,qI3,qI4,9043957716,1585030620,1489750232,1740971444,1200,qI5,2915538540,2382144107,qK5,4313817232,2365864596,14306663008,7237074908]⟩,⟨[Xln,X0,Xt,X1b,Xc,X1,X7,Xe,X3,X2,Xaa,X2s,Xi,Xb,X8p,X2z,X2v],[12,qG8,qI3,qI4,8792727504,4264819548,1154776616,1405997828,1200,2915538540,2382144107,qK5,5653711696,2365864596,16986451936,7237074908,qG9]⟩,⟨[Xln,X0,Xt,X1b,Xc,X1,X7,Xe,X3,X2,Xaa,X2s,Xi,Xb,X8p,X2z,X2t],[12,qG8,qI3,qI4,8792727504,3427385508,1433921296,1685142508,1200,2915538540,2870647297,qK5,4537132976,2365864596,18382175336,5841351508,qG9]⟩,⟨[Xln,X0,Xt,X1b,Xc,X1,X7,Xe,X3,X2,Xaa,X2s,Xi,Xb,X8p,X2z,X2y],[4,qB8,qB7,qC7,2930909168,863317156,571021992,654762396,400,qH5,980144489,qC8,1140184752,qH6,6034343552,2040165396,qA9]⟩,⟨[Xln,X0,Xt,X1b,Xc,X1,X6,X3,X1w,X2i,X2s,Xi,X41,X6i,X26,Xvn,X18k],[1,qQ4,qU1,9368458,697834207,323089394,qR6,100,1119147327,206778410,8193462,939808584,752751029,69786170,qI0,10022774,47739615]⟩,⟨[Xln,X0,Xt,X1b,Xc,X1,X6,X3,X1w,X2s,Xi,X41,X6i,X26,Xg8,X14b,Xsj],[2,qI2,qL0,qL1,982111594,1059735608,qU2,200,2238294654,qL2,qW3,1545593154,139572340,qA9,413556820,7909975,20045548]⟩,⟨[Xjt,X1a,X1x,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xr,X42,X1t,Xaa,Xvo,Xl7],[4,qB7,qC7,302074204,553848776,qU5,375617716,400,qD5,qH7,313071112,2256763472,qB8,3650188412,770785979,qC8,2319310076]⟩,⟨[Xjt,X1a,X1x,Xc,X1,X7,Xe,X4,Xa,X17,X42,X1t,Xaa,Xvo,X2d,Xi,Xl7],[4,qB7,qC7,302074204,553848776,qU5,375617716,400,qD5,qK2,qB8,3650188412,770785979,qC8,qH7,2256763472,2319310076]⟩,⟨[Xjt,X1a,X1x,X1,X7,Xe,X4,Xa,X2,Xr,X42,X1t,Xh,X46,Xe0,Xmo,X1fm],[4,qB7,qC7,3552679260,qU5,375617716,400,qD5,qH7,1577243064,qB8,349283724,679520408,1337715464,981594612,28356731,qC8]⟩,⟨[Xjt,X0,X1,X6k,X7,Xe,X4,Xa,X8,X30,X1r,Xv,X3o,X1l,Xrb,X14c,X1yi],[10,1427980910,4375688925,34022529,661648222,870999232,1000,139572340,458061620,2052022695,755185510,-283567310,2957044456,3899060260,290006960,93684580,81934620]⟩,⟨[Xjt,X0,X1a,X1x,Xc,X1,X7,Xe,X4,Xa,X8,X1l,Xbs,X1nu,Xxo,Xi,Xo],[4,qB8,qB7,qC7,302074204,2873158852,qU5,375617716,400,qD5,qH7,1559624104,-28356731,qC8,2319310076,2256763472,qK2]⟩]
private theorem K2:FQ.allOk 16 Cp=true:=by decide +kernel
@[reducible] private noncomputable def Cq:List FQ.C:=[⟨[Xjt,X0,X1a,Xc,Xd,X6,X4,Xa,X8,X1l,X7o,X18,X7a,X5l,X1sy,Xo,Xyp],[2,qI2,qL0,151037102,qW3,qU2,200,qA9,qP6,779812052,32773849,qL1,qL2,3837752966,qH5,qH5,563426574]⟩,⟨[Xjt,X0,X1a,X9,X1,X7,Xe,X4,Xa,X1l,X7o,X18,X7a,Xkh,Xo,Xi,X2d],[4,qB8,qB7,2017235872,2873158852,qU5,375617716,400,qD5,1559624104,-28356731,qC7,qC8,2319310076,qK2,2256763472,qH7]⟩]
private theorem K18:FQ.allOk 16 Cq=true:=by decide +kernel
@[reducible] private noncomputable def Cr:List FQ.C:=[⟨[Xln,X0,Xt,X1b,X4a,Xe,X3,Xa,X2,Xnd,Xl,X2s,Xi,Xb,Xg8,X5o,Xpp,X92],[1,qQ4,qU1,9368458,1513859614,qR6,100,qI0,242961545,979051899,576661917,8193462,279406263,197155383,190958460,979051899,979051899,2274003529]⟩,⟨[Xjt,X1a,X1x,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xr,Xq,X42,X1t,Xvo,X2g,Xfq],[5,145003480,46842290,377592755,1470049088,753715699,858391204,500,69786170,229030810,1169077008,98870927,1166607177,713990455,3007259279,40967310,954792300,1166607177]⟩,⟨[Xjt,X1a,X1x,Xc,X1,X12,X7,Xe,X4,Xa,X2,Xq,X42,X1t,Xaa,Xvo,Xb,Xfq],[5,145003480,46842290,377592755,1851966008,1237838293,944674159,1049349664,500,69786170,462341329,501644264,713990455,2243425439,238698075,40967310,233310519,1739482557]⟩,⟨[Xjt,X1a,X1x,Xc,X1,X12,X7,Xe,X4,Xa,Xq,X42,X1t,Xvo,X2d,Xi,X2g,Xfq],[15,435010440,140526870,1132778265,4410147264,1070206081,2261147097,2575173612,1500,209358510,2429615450,2141971365,9021777837,122901930,687092430,1366818862,2864376900,3499821531]⟩,⟨[Xjt,X1a,X1x,Xc,X1,X5,X12,X7,Xe,X4,Xa,Xq,X42,X1t,Xaa,Xvo,X2d,Xfq],[15,435010440,140526870,1132778265,5555898024,924682658,2788832221,2834022477,3148048992,1500,209358510,2429615450,2141971365,6730276317,716094225,122901930,687092430,qN7]⟩,⟨[Xjt,X0,Xc,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X1t,Xv,Xj,Xea,Xvp,X1fn,X3m],[2,qI2,151037102,616684592,339760204,145938656,187808858,200,qA9,qP6,qH6,1539498024,-56713462,qL0,qL1,qQ5,qL2,qQ5]⟩,⟨[Xjt,X0,Xc,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X1t,Xv,Xvq,Xa0,X18,X67,X3m],[2,qI2,151037102,616684592,339760204,145938656,187808858,200,qA9,qP6,qH6,1539498024,-56713462,qQ5,qL0,qL1,qL2,qQ5]⟩,⟨[Xjt,X0,Xc,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X1t,Xv,X12e,Xa0,X5v,Xu1,X3m],[2,qI2,151037102,616684592,339760204,145938656,187808858,200,qA9,qP6,qH6,1539498024,-56713462,qQ5,qL0,qL1,qL2,qQ5]⟩,⟨[Xjt,Xc,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X42,Xv,Xuv,Xrc,X8q,Xzr,X3m,Xxp],[2,151037102,616684592,339760204,145938656,187808858,200,qA9,qP6,qH6,qI2,-56713462,qL0,qL1,140475842,qL2,qQ5,421154591]⟩,⟨[Xjt,X1,X6k,X7,Xe,X4,Xa,X8,X30,X1r,Xv,X3o,Xrc,X8q,Xzr,X4j,X76,X1s],[10,4375688925,34022529,661648222,870999232,1000,139572340,458061620,2052022695,755185510,-283567310,2957044456,93684580,702379210,81934620,290006960,503357680,-1427980910]⟩,⟨[Xjt,X1,X6k,X7,Xe,X4,Xa,X8,X30,X1r,Xv,X3o,Xrc,Xzr,X4j,X76,Xad,X2n],[30,13127066775,102067587,1984944666,2612997696,3000,418717020,1374184860,6156068085,2265556530,-850701930,8871133368,281053740,245803860,870020880,1510073040,-679156720,1427980910]⟩,⟨[Xjt,X1,Xe,X4,Xa,X2,X30,X1r,X42,Xv,X1d,X3o,Xrc,Xzr,X3m,X4j,X76,Xdz],[4,1682230512,qA8,400,qD5,qH7,637584430,302074204,290240680,-697181548,qU5,1128381736,qC7,qC8,125634853,qB7,75708219,280951684]⟩,⟨[Xjt,X0,X1x,X5,X12,X7,Xe,X4,Xa,X8,Xq,X1t,X39,X7k,Xn,X5k,Xj,Xbj],[12,qG8,qI4,5457740536,1914592466,4352939196,2791715184,1200,qI5,549673944,qK2,4850142564,906222612,2948746506,-4764507438,1200472131,qI3,qK5]⟩,⟨[Xjt,X0,X1a,X1x,Xc,X1,X7,Xe,X4,Xa,X17,X1t,Xn,Xbs,X1nu,Xi,X2d,X7m],[20,2855961820,580013920,187369160,1510371020,7407864032,3778696636,4197398656,2000,qC0,qR8,6117739936,-6957930228,1017871383,163869240,2006577056,916123240,6957930228]⟩,⟨[Xjt,X0,X1a,X1x,X1,X6,X4,X8,X1g,Xh,Xn,X1l,Xbs,X1nu,X1j,X75,Xo,Xpc],[4,qB8,qB7,qC7,7253306688,qA8,400,qH7,qD5,5067732108,1796800380,5153224864,-327823461,qC8,-1308497772,1740971444,qK2,5313977376]⟩,⟨[Xjt,X0,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X1t,X39,Xn,Xs5,Xj,Xea,X67],[60,8567885460,17692479036,3698730632,6624215824,15867202968,8061082908,6000,qM2,2748369720,qR8,18353219808,4531113060,-20873790684,3053614149,1740041760,562107480,491607720]⟩]
private theorem Kf:FQ.allOk 17 Cr=true:=by decide +kernel
@[reducible] private noncomputable def Cs:List FQ.C:=[⟨[Xjt,X0,X1a,X9,X1,X6,X4,Xa,X8,Xn,X1l,X7o,X18,X7a,Xkh,Xo,Xi,X5b],[4,qB8,qB7,3895324452,3916271596,qA8,400,qD5,qH7,qR7,3813330400,-216165589,qC7,qC8,4197398656,qK2,qL4,qR7]⟩,⟨[Xjt,X0,X1a,X1,X7,Xe,X4,Xa,X8,X1t,Xn,X7o,X18,X7a,Xkh,Xo,Xi,Xmz],[20,2855961820,580013920,8314086644,3476622432,3895324452,2000,qC0,916123240,4305294712,-6051707616,866834281,187369160,163869240,1510371020,qR8,3214873872,6051707616]⟩,⟨[Xjt,X0,X1a,Xc,X1,X5,X7,Xe,X4,X8,X1g,X1t,Xn,X7o,X18,X7a,Xo,Xu2],[4,qB8,qB7,14720395084,528343540,10623852436,5321300016,5405040420,400,qH7,qD5,12802867840,-7181245972,2374696749,qC7,qC8,qK2,7237074908]⟩,⟨[Xjt,X0,X1a,X1,X6,X4,Xa,X8,Xh,Xn,X1l,X7o,X18,X7a,Xkh,Xo,X1j,X75],[4,qB8,qB7,7811596048,qA8,400,qD5,qH7,3895324452,qR7,3813330400,-216165589,qC7,qC8,4197398656,qK2,-136090116,qR7]⟩,⟨[Xjt,X0,X1a,Xc,X1,X7,Xe,X4,Xa,X17,Xr,X1t,Xn,X7o,X18,X7a,X2d,X7m],[20,2855961820,580013920,1510371020,7407864032,3778696636,4197398656,2000,qC0,7711884744,2006577056,6117739936,-6957930228,1017871383,187369160,163869240,916123240,6957930228]⟩,⟨[Xjt,X0,X1x,X1,X6,X4,X1g,Xr,Xq,Xh,X15,Xn,Xu,X1l,X2x,Xj,Xay,X28],[108,15422193828,1011793464,74207267442,2260990908,10800,270614898,1508008872,12868007036,31784166716,33485723456,94043610100,13834786112,96254177184,-18745364439,3132075168,884893896,1236766374]⟩,⟨[Xjt,X0,X1x,X6,X4,X2,Xn,X1l,X2x,Xj,Xay,Xb,X5p,X3u,X9j,Xi,X6q,X1nv],[36,5140731276,337264488,753663636,3600,8746615620,13787771816,41612160568,-5432263361,1044025056,294964632,7097593788,10300998756,348677306,17883329676,23532110268,38704013552,194894188]⟩,⟨[Xjt,X0,X1x,X1,X12,X6,X4,X2,Xn,X2x,Xj,Xay,Xb,X5p,X9j,Xi,X6q,X1nw],[4,qB8,qC7,102941196,2686477252,qA8,400,qH5,-779812052,-216165589,qB7,qC8,qH6,1906665200,3511256196,1852569136,1988659252,qD5]⟩,⟨[Xjt,X0,X1x,X1,X6,X4,X2,Xh,Xn,X1l,X2x,Xj,Xay,Xb,X6c,X5p,X3u,X9k],[4,qB8,qC7,4496169121,qA8,400,qH5,3090257951,1261288274,4082200652,-495310269,qB7,qC8,qH6,313167209,668976385,qA9,2367546594]⟩,⟨[Xjt,X0,X1x,Xc,X1,X6,X4,X2,Xn,X1l,X2x,Xj,Xay,Xb,X6b,Xi,X9z,X1nv],[8,1142384728,74947664,4491533128,7638173956,167480808,800,qK2,-971846180,1175555848,859980031,232005568,65547696,1577243064,97184618,9462161032,9056629556,82711364]⟩,⟨[Xjt,X0,X1x,Xc,X1,X12,X6,X4,X2,X1t,Xn,X2x,Xj,Xay,Xb,Xi,X9z,X1nw],[4,qB8,qC7,302074204,3916271596,qH5,qA8,400,qH5,384068256,-971846180,308509243,qB7,qC8,qH6,qL4,2098699328,qD5]⟩,⟨[Xjt,X0,X1x,X9,X5,X6,X4,X2,Xh,X15,Xn,X1l,X2x,Xj,Xay,Xb,X55,X56],[12,qG8,qI4,4244549272,1395457056,qD8,1200,2915538540,12673160064,6968250628,17585976924,11977823648,-2323364847,qI3,qK5,2365864596,4156209000,qI5]⟩,⟨[Xjt,X0,X1a,X1x,X9,X1,X6,X4,X1g,X2,Xq,Xh,X15,Xn,Xu,X1l,X7h,X1ao],[4,qB8,qB7,qC7,137817872,30185648,qA8,400,qD5,qH7,525747688,111330200,495393340,1016261268,780539112,1610573280,327823461,qC8]⟩,⟨[Xjt,X0,X1a,X1x,X9,X1,X6,X4,X1g,X2,Xq,Xh,X15,Xn,Xu,X1l,X1fm,Xc3],[4,qB8,qB7,qC7,137817872,30185648,qA8,400,qD5,qH7,525747688,111330200,495393340,1016261268,780539112,1610573280,qC8,327823461]⟩,⟨[Xjt,X1a,X1x,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X15,X39,Xn,Xu,X93,X1s,X3e],[6,174004176,56210748,2583545010,668232175,503150753,600,qG9,274836972,1390965180,1435501240,307765292,145346014,-657551378,402340799,-1063516314,-856788546,49160772]⟩,⟨[Xjt,X1a,X1x,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X15,X39,Xn,Xu,Xad,X2n,X3e],[6,174004176,56210748,2583545010,668232175,503150753,600,qG9,274836972,1390965180,1435501240,307765292,145346014,-657551378,402340799,-777920132,qI2,49160772]⟩]
private theorem K8:FQ.allOk 17 Cs=true:=by decide +kernel
@[reducible] private noncomputable def Ct:List FQ.C:=[⟨[Xjt,X1a,X1x,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X15,X39,Xn,Xu,Xfm,Xdz,X3e],[6,174004176,56210748,2583545010,668232175,503150753,600,qG9,274836972,1390965180,1435501240,307765292,145346014,-657551378,402340799,206727768,856788546,49160772]⟩]
private theorem K1c:FQ.allOk 17 Ct=true:=by decide +kernel
@[reducible] private noncomputable def Cu:List FQ.C:=[⟨[Xjt,X0,Xc,X1,X5,X12,X6,X4,Xa,X8,Xq,X1t,Xv,X1d,Xj,Xea,Xzs,X1fn,X3n],[60,8567885460,4531113060,20967486036,3698730632,11155328884,qW4,6000,qM2,2748369720,qR8,18353219808,-12969935340,12592195968,1740041760,562107480,qN7,491607720,qN7]⟩,⟨[Xjt,X0,Xc,X1,X5,X12,X6,X4,Xa,X8,Xq,X1t,Xv,X1d,Xzt,Xa0,X18,X67,X3n],[60,8567885460,4531113060,20967486036,3698730632,11155328884,qW4,6000,qM2,2748369720,qR8,18353219808,-12969935340,12592195968,qN7,1740041760,562107480,491607720,qN7]⟩,⟨[Xjt,X0,Xc,X1,X5,X12,X6,X4,Xa,X8,Xq,X1t,Xv,X1d,X12f,Xa0,X5v,Xu1,X3n],[60,8567885460,4531113060,20967486036,3698730632,11155328884,qW4,6000,qM2,2748369720,qR8,18353219808,-12969935340,12592195968,qN7,1740041760,562107480,491607720,qN7]⟩,⟨[Xjt,Xc,X1,X5,X7,Xe,X4,Xa,X8,X1e,Xk,Xq,X42,X1d,Xnw,Xwp,X8q,X1yj,X3n],[2,49201584,801887714,352565592,174295387,216165589,200,qA9,qP6,101835518,932228956,634691712,qI2,183207173,qL0,qL1,775167554,qL2,158672928]⟩]
private theorem Kz:FQ.allOk 18 Cu=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x117:Rules53 .f 256 ⟨1000003000,979067899,-939808584,216165589,551470788,-767620377,-65547698,0,142798091,692101826,13957234,45806162,-389906026,100,29000696,9368458,8193462⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have s:=h.q.hX
  have t:=h.q.hi
  have o:=h.q.hv.1
  have d:=h.q.hr
  have u3:=h.q.he.2
  have u4:=h.limit
  have u6:=h.pay.pos
  have v1:=h.q.he.1
  have v6:=h.pay.pole.1
  have y2:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact p0 Kl 0 ζ m t h.bi h.cz u6 v6 un ue ezr erz kz t0 l0 x0 y0
  ·rcases h.noGPay with y|⟨y,y1⟩|y;exact FQ.f8 Kv 0 v1 o h.q.hv.2 h.b0 h.so az hz.hw t0 y;rcases h.cash67 with l|⟨l,u2⟩;exact g0 Yj 0 y l;exact q0 K7 0 ζ m n s v1 t o d h.q.ha h.bi h.cz y2 ur erz t0 y0 u2;rcases h.zeros60 with ⟨l,u2⟩|⟨l,u2⟩|⟨l,u2,v2,u7⟩|⟨l,u2,v2,u7⟩|⟨l,u2,v2,u7⟩|⟨l,u2,v2,u7⟩|⟨l,u2,v2,u7⟩;rcases h.cash67 with j|⟨j,v3⟩;exact g0 Yj 0 l j;exact q0 K7 1 ζ m n s v1 t o d h.q.ha h.bi h.cz ur erz t0 y0 y v3;exact q0 K7 2 ζ m n s u3 t h.bi h.cz u4 v6 un ez ezr t0 y0 y u2;exact q0 K7 3 ζ m n s v1 t o h.bi h.cz u4 v6 ut ezr erz t0 y0 u7;rcases h.zero66 with j|j|j|j;exact g0 Yj 1 l j;exact r0 Y1 0 u2 j;rcases h.zero67 with x|x|x|⟨x,v4⟩|x|x|x;exact g0 Yj 1 l x;exact r0 Y1 0 u2 x;exact q0 K7 4 ζ m n s v1 t d h.bi h.cz u4 ut erz hz.hw t0 y0 l x;exact q0 K7 5 ζ m n s t d h.bi h.cz u4 ut ezr erz t0 y0 l j v4;exact q0 K7 6 ζ m n s t d h.bi h.cz ut av erz t0 y0 l u7 j x;exact q0 K7 7 ζ m n s t d h.bi h.cz u4 ut ezr erz t0 y0 l j x;exact q0 K7 8 ζ m n s t d h.bi h.cz u4 ut ezr erz t0 y0 l j x;rcases h.zero67 with x|x|x|⟨x,v4⟩|x|x|x;exact g0 Yj 1 l x;exact r0 Y1 0 u2 x;exact q0 K7 9 ζ m n s v1 t o d h.bi h.cz ut erz t0 y0 l j x;exact q0 K7 10 ζ m n s t o d h.bi h.cz ut ezr erz t0 y0 l j v4;exact q0 K7 11 ζ m n s t o d h.q.ha h.bi h.cz ut erz t0 y0 l u7 x;exact q0 K7 12 ζ m n s t o d h.bi h.cz ut ezr erz t0 y0 l j x;exact q0 K7 13 ζ m n s t o d h.bi h.cz ut ezr erz t0 y0 l j x;exact q0 K7 14 ζ m n s o h.q.ha h.bi h.cz re ut ue erz t0 y0 l v2 u7;rcases h.zero67 with j|j|j|⟨j,v3⟩|j|j|j;exact g0 Yj 1 l j;exact r0 Y1 0 u2 j;exact q0 K7 15 ζ m n s v1 t o d h.bi h.cz u4 ut erz t0 y0 l j;exact q0 K2 0 ζ m n s t o d h.bi h.cz u4 ut ezr erz t0 y0 l v3;exact q0 K2 1 ζ m n s t o d h.bi h.cz ut ue erz t0 y0 l u7 j;exact q0 K2 2 ζ m n s t o d h.bi h.cz u4 ut ezr erz t0 y0 l j;exact q0 K2 3 ζ m n s t o d h.bi h.cz u4 ut ezr erz t0 y0 l j;rcases h.zero67 with j|j|j|⟨j,v3⟩|j|j|j;exact g0 Yj 1 l j;exact r0 Y1 0 u2 j;exact q0 K7 15 ζ m n s v1 t o d h.bi h.cz u4 ut erz t0 y0 l j;exact q0 K2 0 ζ m n s t o d h.bi h.cz u4 ut ezr erz t0 y0 l v3;exact q0 K2 4 ζ m n s t o d h.bi h.cz ut ue erz t0 y0 l u7 j;exact q0 K2 2 ζ m n s t o d h.bi h.cz u4 ut ezr erz t0 y0 l j;exact q0 K2 3 ζ m n s t o d h.bi h.cz u4 ut ezr erz t0 y0 l j
  ·have tf:4*(k-r+w)≤ -256:=by clear ζ;omega
   rcases h.vCases with y|⟨y,y1,y4,y3,y5,v8⟩
   ·rcases h.fix with l|⟨l,u2,v2⟩;rcases splitGap53 h.q.hp (by decide) 31 with j|j;exact FQ.f6 Kr 0 o ez kwz tf j;rcases splitMultiple53 hb0 (by decide) (-2) with x|x;exact p0 Kl 1 ζ m n s u3 t h.q.hK h.bi h.cz u6 ut kwz y0 y l x;rcases h.zeros60 with ⟨u0,u5⟩|⟨u0,u5⟩|⟨u0,u5,u9,v0⟩|⟨u0,u5,u9,v0⟩|⟨u0,u5,u9,v0⟩|⟨u0,u5,u9,v0⟩|⟨u0,u5,u9,v0⟩;exact g0 Yj 1 l u0;rcases splitGap53 (remAeps73 a) (by decide) 0 with u8|u8;rcases step53 w 0 with u1|u1;exact p0 Kl 2 ζ m n s t h.bi h.cz u6 ut kwz y0 y l j x u1;exact j0 Kf 0 ζ m n s h.q.hK h.so h.cz u6 ut ay ez y0 y l j u5 u8 u1;rcases step53 w 0 with u1|u1;exact p0 Kl 2 ζ m n s t h.bi h.cz u6 ut kwz y0 y l j x u1;exact p0 Kl 3 ζ m n s u3 o h.b0 h.so h.cz u6 ut ez tf y0 l u1;exact q0 K2 5 ζ m n s u3 t h.b0 h.so h.cz y2 ut tf y0 y l u5 u9;exact q0 K2 6 ζ m n s u3 t h.b0 h.so h.cz ut tf y0 y l u5 u9 v0;exact q0 K2 5 ζ m n s u3 t h.b0 h.so h.cz y2 ut tf y0 y l u5 u9;exact q0 K2 7 ζ m n s u3 t h.b0 h.so h.cz ut tf y0 y l u5 u9 v0;exact q0 K2 8 ζ m n s u3 t h.b0 h.so h.cz ut tf y0 y l u5 u9 v0;rcases h.uCases with j|⟨j,v3,v9,y6,y7⟩;rcases splitGap53 h.q.hp (by decide) 31 with x|x;exact FQ.f6 Kr 0 o ez kwz tf x;rcases splitGap53 h.modT (by decide) 0 with u0|u0;exact FQ.f2 Yk 0 l j u0;rcases splitMultiple53 hb0 (by decide) (-2) with u8|u8;exact p0 Kl 4 ζ m n s u3 t h.q.hK h.bi h.cz u6 kwz y0 y j u0 u8;rcases step53 w 0 with u1|u1;exact p0 Kl 5 ζ m n s t h.bi h.cz u6 kwz y0 y j x u0 u8 u1;exact p0 Kl 6 ζ m n s u3 o h.b0 h.so h.cz u6 ez tf y0 j u0 u1;rcases h.cash67 with x|⟨x,v4⟩;exact g0 Yj 0 l x;rcases splitGap53 h.q.hp (by decide) 31 with u0|u0;exact FQ.f6 Kr 0 o ez kwz tf u0;rcases step53 T 15 with u8|u8;rcases splitGap53 h.modT (by decide) 3 with u1|u1;rcases splitMultiple53 hb0 (by decide) (-2) with v5|v5;exact q0 K2 9 ζ m n s u3 t h.bi h.cz uk kwz y0 y j v9 v4 u1 v5;rcases step53 T 10 with v7|v7;exact q0 K2 10 ζ m n s u3 t h.bi h.cz uk y0 y j v9 v4 u0 v5 v7;exact p0 Kl 7 ζ m n s u3 t h.bi h.cz u6 um uk y0 y u0 v5 v7;exact FQ.f2 Yk 1 j u8 u1;rcases splitGap53 h.modT (by decide) 3 with u1|u1;exact FQ.f2 Yk 2 um u8 u1;exact p0 Kl 8 ζ m n s u3 t h.bi h.cz u6 um uk kwz y0 y u0 u1
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
    rcases h.neg hz with l|⟨l,u2⟩;exact p0 Kl 9 ζ m n s t h.bi h.cz u6 v6 tf y0 y y3 v8 ve l;exact p0 Kl 10 ζ m n s t h.bi h.cz u6 v6 kz tf y0 y v8 ve u2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hL
  have t:=h.q.hX
  have x:=h.q.hi
  have y:=h.pay.pos
  have d:=h.q.he.2
  have u2:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,j⟩|⟨m,j⟩;rcases h.fix with n|⟨n,u1,u3⟩;rcases hf with u0|u0;rcases more (by clear ζ;omega) with l|l;exact j0 Kf 1 ζ s t d x h.b0 h.so h.cz y u2 un uv av cm hg j u0 l;exact q0 K2 11 ζ s t d x h.b0 h.so h.cz y u2 un uv cm hg m j l;rcases more (by clear ζ;omega) with l|l;exact j0 Kf 2 ζ s t d x h.q.ha h.b0 h.so h.cz y ut av cm hg m j n l;exact q0 K2 11 ζ s t d x h.b0 h.so h.cz y u2 un uv cm hg m j l;rcases h.cash67 with u0|⟨u0,u4⟩;exact g0 Yj 0 n u0;rcases hf with l|l;rcases more (by clear ζ;omega) with o|o;exact j0 Kf 3 ζ s t d x h.q.ha h.b0 h.so h.cz y av cm hg j n u1 l o;exact q0 K2 12 ζ s t d x h.b0 h.so h.cz y um cm hg m j n u1 o;rcases more (by clear ζ;omega) with o|o;exact j0 Kf 4 ζ s t d x h.q.hv.1 h.q.ha h.b0 h.so h.cz y av cm hg m j n o;exact q0 K2 12 ζ s t d x h.b0 h.so h.cz y um cm hg m j n u1 o;exact q0 K2 13 ζ s t x h.b0 h.so h.cz y ut uv cm hg ie gr her m j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.q.he.2
  have s:=h.q.hc
  have x:=h.pay.pole.1
  have u2:=h.q.hv.1
  have u3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact f0 Kz 0 ζ s n l u2 h.q.ha h.bi h.cz m x av hg hk hs hL hX wax0 wax1 j;exact j0 Kf 5 ζ s n l u3 h.b0 h.so h.cz m ut uv hg hk hL hX wax0 wax1 j;rcases nu with j|j;exact f0 Kz 1 ζ s n l u2 h.q.ha h.bi h.cz m x av hg hk hs wax0 wax1 wax2 wax3 j;exact j0 Kf 6 ζ s n l u3 h.b0 h.so h.cz m ut uv hg hk wax0 wax1 wax2 wax3 j;rcases nu with j|j;exact f0 Kz 2 ζ s n l u2 h.q.ha h.bi h.cz m x av hg hk hs wax0 wax1 wax2 wax3 j;exact j0 Kf 7 ζ s n l u3 h.b0 h.so h.cz m ut uv hg hk wax0 wax1 wax2 wax3 j;exact q0 K2 14 ζ s l h.q.hs h.b0 h.so h.cz m x ur ue hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact f0 Kz 3 ζ n l u2 h.b0 h.so h.cz m x re un av cm hs lmu xmu g0x0 y j;rcases nearDiv53 nuq with o|⟨o,u1⟩;exact j0 Kf 8 ζ n l u3 h.b0 h.so h.cz m ut uv cm hk lmu xmu g0x0 y j o;rcases h.bucket hg with d|⟨d,u0⟩|⟨d,u0⟩|⟨d,u0⟩;exact g0 Yj 2 g0x0 d;exact j0 Kf 9 ζ l h.q.hs h.b0 h.so h.cz m x ur ue hk rv xmu g0x0 y o u1 u0;exact j0 Kf 10 ζ l h.q.hs h.b0 h.so h.cz m x ur ue hk rv xmu y o u1 d u0;exact j0 Kf 11 ζ l h.so h.cz m ut ur ue cm hk hs rv xmu y j o u1 u0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have s:=h.q.hc
  have t:=h.q.hi
  have o:=h.q.hX
  have d:=h.q.hv.1
  have u0:=h.q.he.2
  have u1:=h.q.hL
  have u2:=h.pay.pos
  have u3:=h.pay.pole.1
  have u4:=h.q.ha
  have u6:=h.q.hv.2
  have v1:=high.w2
  have v5:=h.q.he.1
  have v9:=h.pay.floor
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
   ·exact FQ.f8 Kv 1 d u6 u4 h.b0 h.so hg hw l wax0
   ·exact FQ.f8 Kv 2 d u6 u4 h.b0 h.so hg hw l wax0
   ·exact j0 Kf 12 ζ s o d u4 h.b0 h.so h.cz u2 u3 av hg la hw l wax0 wax1 wax2
   ·rcases step53 r 230 with n|n;rcases splitGap53 h.q.hp (by decide) 114 with j|j;exact FQ.f9 Ky 0 u0 d u6 u4 h.b0 h.so hg l wax0 j;exact FQ.f9 Ky 1 d u4 h.b0 h.so hg ie l wax0 n j;rcases h.vCases with j|⟨j,u7,v6,v7,y1,y2⟩;rcases h.uCases with m|⟨m,v2,v8,y3,y4⟩;exact q0 K2 15 ζ s u1 o u0 t h.b0 h.so h.cz u2 u3 g0x0 wax0 wax1 n j m;exact j0 Kf 13 ζ s u1 o u0 t h.b0 h.so h.cz u2 um hg l wax0 wax1 j v2 v8;rcases splitGap53 h.q.hp (by decide) 115 with m|m;exact FQ.f6 Kr 1 u0 hg l wax0 u7 v7 m;exact j0 Kf 14 ζ s u1 o t h.bi h.cz u3 v9 ie l g0x0 wax0 wax1 j u7 y2 m
   ·exact j0 Kf 15 ζ s t d u4 h.b0 h.so h.cz u2 u3 av hg la l wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) 89 with n|n;rcases step53 i 0 with j|j;exact FQ.f9 Ky 2 u0 d u4 h.b0 hg la l wax0 n j;rcases step53 r 178 with m|m;exact FQ.f8 Kv 3 d u6 u4 h.b0 h.so hg l wax0 m;rcases h.uCases with x|⟨x,v3,v4,y5,y9⟩;rcases splitGap53 (remAeps73 a) (by decide) 0 with v0|v0;rcases step53 k 165 with y0|y0;exact FQ.f6 Kr 2 d u6 h.b0 h.so wax0 m y0;exact q0 K18 0 ζ s u1 u0 u6 h.bi h.cz u2 u3 g0x0 wax0 wax1 wax2 j m x y0;exact FQ.f10 K1b 0 u0 d u6 h.b0 h.so ya hg l wax0 n v0;exact FQ.f9 Ky 3 u0 d u6 h.b0 h.so hg l wax0 n v4;rcases h.uCases with j|⟨j,u7,v6,v7,y1⟩;rcases h.vCases with m|⟨m,v2,v8,y3,y4,y6⟩;rcases h.highCash64 high with ⟨x,v3⟩|x|⟨x,v3,v4,y5⟩|⟨x,v3,v4,y5⟩;exact q0 K18 1 ζ s u1 v5 t h.b0 h.so h.cz u2 g0x0 wax0 wax1 wax2 n j m x;exact j0 K8 0 ζ s u1 v5 t h.bi h.cz u2 u3 l g0x0 wax0 wax1 wax2 n j m x;exact j0 K8 1 ζ s u1 t h.b0 h.so h.cz u2 u3 hg l wax0 wax1 wax2 n j m v3;exact j0 K8 2 ζ s u1 u0 t d h.b0 h.so h.cz u3 v9 hg l wax0 wax1 wax2 j v4;exact j0 K8 3 ζ s u1 t h.bi h.cz u2 u3 ie l g0x0 wax0 wax1 wax2 n j m v2;exact j0 K8 4 ζ s u1 u0 t h.b0 h.so h.cz u2 um uv hg l wax0 wax1 wax2 u7 v6
   ·rcases h.mains60 high with ⟨n,u5⟩|⟨n,u5,u9,u8⟩|⟨n,u5,u9,u8⟩|⟨n,u5,u9,u8,y8⟩|⟨n,u5,u9,u8,y8⟩;rcases h.cash67 with j|⟨j,u7⟩;exact g0 Yj 0 n j;exact j0 K8 5 ζ s o t h.bi h.cz v9 uv av ie lm l v1 g0x0 wax0 wax1 wax2 u7;rcases splitGap53 h.q.hp (by decide) 85 with j|j;rcases h.vCases with m|⟨m,v2,v8,y3,y4,y6⟩;rcases step53 r 170 with x|x;exact FQ.f7 Yl 0 d u6 u4 hg lm l u5 x;rcases step53 p 834 with v0|v0;exact j0 K8 6 ζ s o h.bi h.cz ut l g0x0 wax0 wax1 wax2 n u9 u8 j m x v0;exact j0 K8 7 ζ s o t u4 h.bi h.cz ut l wax0 wax1 wax2 n u9 j m x v0;exact FQ.f7 Yl 1 u0 u6 hg l v1 j m v2;exact j0 K8 8 ζ s o t h.bi h.cz ut ie l g0x0 wax0 wax1 wax2 n u5 u9 u8 j;rcases h.vCases with j|⟨j,u7,v6,v7,y1,y2⟩;rcases step53 k 213 with m|m;exact FQ.f8 Kv 4 u0 lm l g0x0 wax0 u5 j m;rcases step53 p 834 with x|x;exact j0 K8 9 ζ s o u0 t h.bi h.cz ut l g0x0 wax0 wax1 wax2 n u8 j m x;exact j0 K8 10 ζ s o u0 t u4 h.bi h.cz ut hg l wax0 wax1 wax2 n j m x;exact FQ.f6 Kr 3 u0 t v1 u9 j u7;exact j0 K8 11 ζ s o v5 d h.bi h.cz ut ie lm l g0x0 wax0 wax1 wax2 n u5 u8;exact j0 K8 11 ζ s o v5 d h.bi h.cz ut ie lm l g0x0 wax0 wax1 wax2 n u5 u8
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact j0 K8 12 ζ s u1 o v5 t h.bi h.cz v9 ut av ie lm l v1 g0x0 wax0 y7
    ·exact j0 K8 13 ζ s u1 o v5 t h.bi h.cz v9 ut av ie lm l v1 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact j0 K8 14 ζ u1 o t h.b0 h.so h.cz u2 u3 un av lm la l v1 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact j0 K8 15 ζ u1 o t h.b0 h.so h.cz u2 u3 un av lm la l v1 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact j0 K1c 0 ζ u1 o t h.b0 h.so h.cz u2 u3 un av lm la l v1 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x117

section ProofsLocalPay72PriceProofF12863x136gen71br11
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cv:List FQ.C:=[⟨[Xw,Xho,Xq9],[1,1,1]⟩,⟨[Xhg,X1k2,X1k3],[1,1,1]⟩]
private theorem K12:FQ.allOk 2 Cv=true:=by decide +kernel
@[reducible] private noncomputable def Cw:List FQ.C:=[⟨[Xw,X14d,Xe7,Xta,X3k6,X7f,X2mn,X3k7],[30,7,16,-8,3,-18,6,10]⟩,⟨[Xw,X7,Xxq,X1yk,X29w,X14e,X2h,X1yl],[7,6,8,8,2,3,3,12]⟩]
private theorem K19:FQ.allOk 7 Cw=true:=by decide +kernel
@[reducible] private noncomputable def Cx:List FQ.C:=[⟨[X1,X7,X22,X1f,X4f,X8y,X12g,X12h,X29x,X12i],[1,51,43,2,2,1,1,4,1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X8y,Xnl,Xqa,Xou,X12j],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X8y,Xnl,Xqa,Xou,X12k],[14,6,1,2,2,1,2,5,-1,1]⟩]
private theorem K13:FQ.allOk 9 Cx=true:=by decide +kernel
@[reducible] private noncomputable def Cy:List FQ.C:=[⟨[Xnx,X0,X1,X6k,X6,X3,Xa,X8,Xk,X1r,Xm,Xf,X2e,X4,Xj,X18],[2,qA0,7904934657,160,qD9,20,qC6,qM3,3676039337,5954294695,3676039177,5722073664,-4422726652,qA4,qA5,qA6]⟩]
private theorem K1d:FQ.allOk 15 Cy=true:=by decide +kernel
@[reducible] private noncomputable def Cz:List FQ.C:=[⟨[Xnx,X0,X5j,X51,X5,X7,Xe,X3,Xa,X8,X2,Xf1,Xyq,X2s,Xuw,X2o,X2h],[6,qF1,qE4,qF6,23611346954,18743899928,20000006000,60,qK6,qM4,qM5,321,2837453055,qF7,6057213008,42833794128,40000009600]⟩,⟨[Xnx,X0,X5j,X51,X9,X1,X6,X3,Xa,X8,X2,Xf1,Xyq,X2s,Xuw,Xi,X4b],[2,qA0,qA4,qA5,800,19581303976,qD9,20,qC6,qG2,qF5,107,qQ6,qA6,15352408336,18796225682,qR9]⟩,⟨[Xnx,X0,X5j,X51,Xc,X5,X7,Xe,X3,Xa,X8,X2,Xf1,Xl,Xyq,X2s,X92],[2,qA0,qA4,qA5,12323801032,14937197494,7257502144,7676204168,20,qC6,qG2,qF5,107,3028606504,qQ6,qA6,17306537880]⟩,⟨[Xnx,X0,X5j,X51,X1,X6,X3,Xa,X8,Xf1,Xyq,X2s,X2o,X1j,Xel,Xo,X3z],[2,qA0,qA4,qA5,19581303976,qD9,20,qC6,qM3,107,qQ6,qA6,17306537880,18796225682,7676204168,9630333712,15352407536]⟩,⟨[Xnx,X0,X5j,X51,X1,X6,X3,Xa,Xk,X2,Xf1,X2i,Xyq,X2s,Xuw,X65,Xi],[2,qA0,qA4,qA5,19581303176,qD9,20,qC6,30704815472,qM3,107,800,qQ6,qA6,15352407536,qR9,18796225682]⟩,⟨[Xnx,X0,X5j,X51,X1,X6,X3,Xa,X8,Xf1,Xyq,X2s,X65,Xhc,X1j,Xo,X3z],[2,qA0,qA4,qA5,19581303976,qD9,20,qC6,qM3,107,qQ6,qA6,qR9,15352408336,3443817346,9630333712,15352407536]⟩]
private theorem Ks:FQ.allOk 16 Cz=true:=by decide +kernel
@[reducible] private noncomputable def C10:List FQ.C:=[⟨[Xnx,X0,X5j,X51,X9,X5,Xg,X6,X3,Xq,Xf1,Xl,Xm,Xf,Xvr,Xx,X2d,Xb4],[2,qA0,qA4,qA5,12728257442,33080578646,2721656666,qD9,20,qN8,1489445421,2888852168,1325983206,22470156144,2435262999,qA6,15143150136,qC6]⟩,⟨[Xnx,X0,X5j,X51,Xc,X1,X6,X3,X2k,X8,X2,X8l,Xf1,Xl,Xm,Xvr,Xx,Xh2],[6,qF1,qE4,qF6,1811465178,13666567090,qL6,60,33914305392,49826102064,3977389104,qC6,7364218771,32102837814,12142919616,10201671505,qF7,33914305392]⟩,⟨[Xnx,X0,X5j,X51,X1,X5,Xg,X6,X3,X2k,X8,X2,Xf1,Xm,Xf,Xvr,Xx,Xj1],[2,qA0,qA4,qA5,qS0,7721569010,3489184450,qD9,20,qN8,15910863158,4256711434,qU6,558455422,14096115384,qN9,qA6,qE0]⟩,⟨[Xnx,X0,X5j,X51,X9,X1,X6,X3,X2k,X8,X2,Xf1,Xm,Xf,X16,Xvr,Xx,Xju],[2,qA0,qA4,qA5,2419746065,qS0,qD9,20,qN8,19400047608,767526984,qU6,4047639872,6746146429,7349968955,qN9,qA6,qE0]⟩,⟨[Xnx,X0,X5j,X51,X9,X1,X5,X6,X3,X2k,X8,Xk,Xf1,Xm,Xf,Xvr,Xx,Xkx],[2,qA0,qA4,qA5,4187021180,qS0,11908590990,qD9,20,qN8,qM3,4047639872,qU6,6838986792,8513421544,qN9,qA6,qE0]⟩,⟨[Xnx,X0,X5j,X51,X9,X1,X5,X12,X6,X3,X8,X2,Xf1,Xf,Xvr,Xx,X7g,Xit],[10,14141412470,2824107830,952490030,21757456240,2502668780,38208288470,17645700540,2093510120,100,76762038680,24075834280,468859805,66094708440,5197947695,812092080,54823356,643013374]⟩,⟨[Xnx,X0,X5j,X51,X9,X1,X5,X6,X3,X2k,X8,Xk,Xf1,Xm,Xf,Xvr,Xx,Xic],[6,qF1,qE4,qF6,13956737000,qT7,35725772970,qL6,60,qS1,60502723776,12142919616,281315883,20516960376,25540264632,3118768617,qF7,qU7]⟩,⟨[Xnx,X0,X5j,X51,X1,X5,X6,X3,X8,Xk,Xf1,Xm,Xf,Xvr,Xx,X7g,X12l,Xju],[34,48080802398,9601966622,3238466102,166660636460,132662364230,7117934408,340,342848768064,130219522864,1594123337,146967597984,83318521208,17673022163,2761113072,1953943004,62805308900,418701878]⟩,⟨[Xnx,X0,X5j,X51,X1,X5,Xg,X6,X3,X8,X2,Xf1,Xm,Xf,Xvr,Xx,X12l,Xkx],[2,qA0,qA4,qA5,5206053900,3534548630,4187021180,qD9,20,18004373348,2163201244,qU6,2651965612,8513421544,qN9,qA6,qN8,qE0]⟩,⟨[Xnx,X0,X5j,X51,X1,X5,Xg,X12,X6,X3,X8,X2,Xf1,Xf,Xvr,Xx,X7g,Xit],[250,353535311750,70602695750,23812250750,410686019340,258968612070,609208774720,180053038620,52337753000,2500,1919050967000,601895857000,11721495125,1304248411160,129948692375,20302302000,5722075148,11723843102]⟩,⟨[Xnx,X0,X5j,X51,X1,X5,Xg,X6,X3,X8,X2,Xf1,Xm,Xf,Xvr,Xx,X12l,Xic],[6,qF1,qE4,qF6,14222488240,7812298970,13956737000,qL6,60,52617446584,7885277192,281315883,6560223376,25540264632,3118768617,qF7,qS1,qU7]⟩,⟨[Xnx,X0,X5j,X51,X1,X5,Xg,X6,X3,X8,X2,X1r,Xf1,Xf,Xvr,Xx,X12l,Xhy],[12,16969694964,3388929396,1142988036,18115876648,549092116,33496167840,2512212144,120,95883322872,25122124680,7537752912,562631766,56663223104,6237537234,974510496,qS1,qU7]⟩,⟨[Xnx,X0,X5j,X51,X5,X6,X3,X8,X1e,X2,Xq,X1r,Xf1,Xf,Xvr,Xx,X96,Xj2],[2,qA0,qA4,qA5,1021969126,qD9,20,17257599556,935095362,2909975036,1600,3810378840,qU6,9909096604,qN9,qA6,2093509390,qE0]⟩,⟨[Xnx,X0,X5j,X51,X9,X1,X5,Xg,X6,X3,X2k,X8,X2,Xf1,Xf,Xvr,Xx,Xju],[2,qA0,qA4,qA5,5722075148,qS0,6604658166,4047639872,qD9,20,qN8,qG2,qF5,qU6,14096115384,qN9,qA6,qE0]⟩,⟨[Xnx,X0,X5j,X51,X1,X5,Xg,X6,X3,X2k,X8,X2,Xf1,Xm,Xf,Xvr,Xx,Xkx],[2,qA0,qA4,qA5,qS0,3534548630,4187021180,qD9,20,qN8,18004373348,2163201244,qU6,2651965612,8513421544,qN9,qA6,qE0]⟩,⟨[Xnx,X0,X5j,X51,X1,X5,Xg,X6,X3,X8,X2,X1r,Xf1,Xf,Xvr,Xx,X6h,Xit],[22,31111107434,6213037226,2095478066,39958195578,2867566826,69085845070,4605722264,220,171947989917,49895330595,6143009642,1031491571,104813024664,11435484929,1786602576,qQ7,1116538768]⟩]
private theorem K4:FQ.allOk 17 C10=true:=by decide +kernel
@[reducible] private noncomputable def C11:List FQ.C:=[⟨[Xnx,X0,X5j,X51,X1,X5,Xg,X6,X3,X2k,X8,X2,Xf1,Xm,Xf,Xvr,Xx,Xic],[6,qF1,qE4,qF6,qT7,7812298970,13956737000,qL6,60,qS1,52617446584,7885277192,281315883,6560223376,25540264632,3118768617,qF7,qU7]⟩,⟨[Xnx,X0,X5j,X51,X1,X5,Xg,X6,X3,X2k,X8,X2,X1r,Xf1,Xf,Xvr,Xx,Xhy],[12,16969694964,3388929396,1142988036,15324529728,549092116,33496167840,2512212144,120,qS1,95883322872,25122124680,7537752912,562631766,56663223104,6237537234,974510496,qU7]⟩,⟨[Xnx,X0,X5j,X51,X1,X5,Xg,X6,X3,X8,X2,X1r,Xf1,Xf,Xvr,Xx,X6w,Xit],[20,28282824940,5648215660,1904980060,34612760370,10219643260,64898823890,4187020240,200,155269599375,46406146545,3491044030,937719610,99090950040,10395895390,1624184160,qQ7,976971422]⟩,⟨[Xnx,X0,X5j,X51,Xc,X1,X6,X3,Xa,Xq,X1w,Xf1,Xyq,X2s,Xuw,Xi,X2d,Xb4],[170,240404011990,48009833110,16192330510,545000161360,943538949640,35589672040,1700,19818189732,19541295440,720871888320,9095,80394503225,13805565360,740413183760,1578137887530,1643895176736,3908259088]⟩,⟨[Xnx,X0,X5j,X51,Xc,X1,X7,Xe,X3,X8,X1g,X2,Xf1,Xyq,X2s,Xi,Xrd,X96],[3,4242423741,847232349,285747009,22609909266,3831411468,3768225082,4396278118,30,23028611604,qQ7,7222750284,4501093813,5919820180,243627624,10609226051,35590047182,18004374610]⟩,⟨[Xnx,X0,X5j,X51,Xc,X1,X7,Xe,X3,X8,X2,Xf1,Xyq,X2s,Xi,Xrd,X96,X7g],[3,4242423741,847232349,285747009,21981856209,10530644076,2930821006,3558874042,30,23028611604,7222750284,4501093813,5919820180,243627624,13958842355,42289279790,18004374610,209351019]⟩,⟨[Xnx,X0,X5j,X51,Xc,X1,X7,Xe,X3,X8,X2,Xf1,Xyq,X2s,Xi,Xrd,X96,X6h],[6,qF1,qE4,qF6,43963712418,16874267772,7257315472,8513421544,60,qM4,qM5,11444616181,14282068915,qF7,22334990870,91556926880,29030381920,qQ7]⟩,⟨[Xnx,X0,X5j,X51,Xc,X1,X7,Xe,X3,X8,X2,Xf1,Xyq,X2s,Xi,Xrd,X96,X6w],[1,qJ2,qK7,qN3,7327285403,2114541232,1442164822,1651515834,10,7676203868,2407583428,1965589091,2438497880,qN4,2792049505,15026875570,5071009230,qU7]⟩,⟨[Xjv,X0,X6s,X5m,Xc,X1,X7,Xe,X4,Xa,X8,X2,Xgr,Xbb,Xh,X2mo,X29y,Xl7],[2,qA0,qA4,qA5,26519200146,13907032306,1488656184,1907358208,20,qC6,qG2,qF5,15820198307,15372051460,qT8,3830240665,qA6,11537691920]⟩,⟨[Xjv,X6s,X5m,Xc,X1,X7,Xe,X4,Xa,X8,X2,Xqr,Xgr,Xh,X46,X1ap,Xmo,X2mp],[2,qA4,qA5,19856558112,25444724226,1488656184,1907358208,20,qC6,qG2,qF5,qA0,452265722,qT8,4875049886,6662642034,152002719,qA6]⟩,⟨[Xjv,X0,Xc,X5,X7,Xe,X4,Xa,X8,X1e,X2,Xgr,X1d,X8h,X14f,X12m,X2mq,X92],[3,4242423741,20000004440,11805673477,2688992433,3317045469,30,qQ7,23028611604,3028606504,7222750284,573,6682957531,11554998570,847232349,285747009,243627624,21416897064]⟩,⟨[Xjv,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xgr,Xv,X8h,X14f,X12m,X2mq,X1j,Xo,X9y],[1,qJ2,1907357688,7138965688,qU8,qU9,10,qE0,qM6,191,qS2,3851666190,qK7,qN3,qN4,qS3,qF5,5768845960]⟩]
private theorem Kg:FQ.allOk 17 C11=true:=by decide +kernel
@[reducible] private noncomputable def C12:List FQ.C:=[⟨[Xnx,X0,X5j,X51,X9,X5,X6,X3,X2k,X8,X169,X2,Xux,Xf1,Xm,Xf,Xvr,Xx,Xhy],[12,16969694964,3388929396,1142988036,10633885200,36892368340,2512212144,120,qS1,110286084528,qT7,10719363024,qT7,562631766,18171638112,56663223104,6237537234,974510496,qU7]⟩,⟨[Xnx,X0,X5j,X51,X1,X6,X3,Xa,X8,X2,Xre,Xf1,Xyq,X2s,Xuw,Xi,Xh2,X1fo,X32],[2,qA0,qA4,qA5,19581303976,qD9,20,qC6,qG2,qF5,qR9,107,qQ6,qA6,21074482960,18796225682,qR9,qR9,5722075424]⟩,⟨[Xjv,X0,X6s,X5m,Xc,X1,Xd,X7,Xe,X4,Xa,X8,Xk,X2f,Xgr,Xbb,X29y,X2g,X2mr],[1,qJ2,qK7,qN3,qS4,3076305563,155301599,1519770210,1729121222,10,qE0,qM6,2163812206,2326326354,2893210349,4584257258,qN4,1891635370,2326326354]⟩,⟨[Xjv,X0,X6s,X5m,Xc,X1,X3i,X7,Xe,X4,Xa,X8,X2,X2f,Xgr,Xbb,X2mo,X29y,X2mr],[2,qA0,qA4,qA5,qT9,7355316224,4985975838,3796194568,qO0,20,qC6,qM7,qO1,qO2,3705621791,qO3,qQ6,qA6,6922615152]⟩,⟨[Xjv,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xr,Xgr,Xbb,Xv,Xwq,Xu3,X1da,X3k8,X8v],[1,qJ2,qS4,1370119728,qU8,qU9,10,qE0,qM6,768229569,qS3,3894261667,7686025730,qS2,qK7,qN3,2506763194,qN4,qW5]⟩,⟨[Xjv,X0,Xc,X1,Xd,X7,Xe,X4,Xa,X8,X2,Xgr,Xbb,Xv,X1db,X1fp,X18,X1k4,X8v],[1,qJ2,qS4,6953516153,qS3,qU8,qU9,10,qE0,7676203868,2407583428,2319582920,7686025730,qS2,qW5,qK7,qN3,qN4,qW5]⟩,⟨[Xjv,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xr,Xgr,Xbb,Xv,Xwq,Xu3,X1fq,X29z,X8v],[1,qJ2,qS4,1370119728,qU8,qU9,10,qE0,qM6,768229569,qS3,180082607,7686025730,qS2,qK7,qN3,2506763194,qN4,qW5]⟩,⟨[Xjv,Xc,X1,X7,Xe,X4,Xa,X8,X2,Xqr,Xgr,Xh,Xv,Xwq,Xu3,X1k5,X1sz,X8v,X3k9],[1,13259600073,6953516153,qU8,qU9,10,qE0,7676203868,2407583428,qJ2,1121008592,qS3,qS2,qK7,qN3,697298361,qN4,qW5,2100717154]⟩,⟨[Xjv,Xc,X1,X7,Xe,X4,Xa,X8,X2,X1r,Xgr,Xv,X3o,Xu3,X1k5,X1sz,X4j,Xik,X1s],[4,18796223602,16647271762,2977312368,3814716416,40,558269384,36659110967,3676038217,11908590990,2867373872,-1216021752,qT8,380996012,2789193444,324836832,1129643132,2005180172,-5656564988]⟩,⟨[Xjv,Xc,X5,X7,Xe,X4,Xa,X8,X1e,X2,Xqr,Xgr,X1d,Xu3,X1sz,X4j,Xik,X18m,X92],[3,20000004440,11805673477,2688992433,3317045469,30,qQ7,23028611604,3028606504,7222750284,4242423741,1746,6682957531,285747009,243627624,847232349,1503885129,-2091895083,21416897064]⟩,⟨[Xjv,Xc,X1,X7,Xe,X4,Xa,X8,Xqr,Xgr,Xv,Xu3,X1sz,X4j,Xik,X18m,X1j,Xo,X9y],[1,1907357688,7138965688,qU8,qU9,10,qE0,qM6,qJ2,582,qS2,qN3,qN4,qK7,501295043,-697298361,qS3,qF5,5768845960]⟩,⟨[Xjv,Xc,X1,X7,Xe,X4,Xa,X8,X2,X1r,Xqr,Xgr,Xv,X3o,Xu3,X1sz,X4j,Xik,X1ny],[4,18796223602,16647271762,2977312368,3814716416,40,558269384,36659110967,3676038217,11908590990,2867371544,5578389216,-1216021752,qT8,380996012,324836832,1129643132,2005180172,2789193444]⟩,⟨[Xjv,X0,X5m,Xc,X5,X3i,X7,X4,Xa,X8,X2,Xgr,Xbb,X8r,X7k,X29,X1k6,Xj,Xrf],[2,qA0,qA5,10352405796,1203780318,2315166106,9581300976,20,qC6,qG2,qF5,3757368966,6927002832,5000001500,1962762270,-7315167606,1394318927,qA4,qA6]⟩,⟨[Xjv,X0,X6s,X5m,Xc,X1,X7,X4,Xa,X8,X2,X8r,X29,X8h,X1fr,X1ym,X3ka,X1t0,Xi],[6,qF1,qE4,qF6,17166220752,25667570256,15910117800,60,qK6,qM4,qM5,8583111936,-15352408336,-7594819532,974510499,qF7,6769296400,4500482923,22056229302]⟩,⟨[Xjv,X0,X6s,X5m,X1,X6,X4,Xa,X8,Xr,Xh,X29,X8h,X1fr,X1ym,X1t0,X1j,Xpd,X3kb],[6,qF1,qE4,qF6,75910138920,qL6,60,qK6,60502723776,28891001136,17166226992,-3908259088,15293478964,-3317045469,qF7,14514113515,10331448918,17166223872,21074482960]⟩,⟨[Xjv,X0,X6s,X5m,Xc,X1,X3i,X7,X4,Xa,X8,X2,X2f,Xbb,X8r,X29,X1fr,X1ym,X1yn],[2,qA0,qA4,qA5,11137510704,3140419632,771079246,8011091160,20,qC6,qM7,qO1,qO2,qO3,qO0,-6922615152,1001766473,qA6,79341519]⟩]
private theorem Kh:FQ.allOk 18 C12=true:=by decide +kernel
@[reducible] private noncomputable def C13:List FQ.C:=[⟨[Xjv,X0,X6s,X5m,Xc,X5,X3i,X7,X4,Xa,X8,X2,Xgr,Xbb,X8r,X29,X1fr,X1ym,X3kc],[2,qA0,qA4,qA5,14277930336,1203780318,4277928376,9581300976,20,qC6,qG2,qF5,995297245,8235511012,5000001500,-7969421696,1394318927,qA6,1308508180]⟩,⟨[Xjv,X0,Xc,X1,X12,X7,X4,Xa,X8,X2,Xq,X1t1,Xzu,X39,Xn,X1t2,Xj,X14g,X1yo],[2,qA0,11137510704,3140419632,771079246,8011091160,20,qC6,qM7,qO1,qO2,1619497194,qO3,qO0,-6922615152,1001766473,qA4,qA5,qA6]⟩,⟨[Xjv,X0,X6s,Xc,X5,X3i,X7,Xe,X4,Xa,X8,X2,Xgr,Xbb,X29,Xsl,X18,Xky,X3kd],[6,qF1,qE4,9280640768,23611346954,42833794128,18743899928,20000006000,60,qK6,qM4,qM5,12195355099,25781009996,-24445503568,2085884891,qF6,qF7,18388290560]⟩,⟨[Xjv,X0,X6s,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xr,X29,X8h,Xsl,X18,Xky,X3ke,X1t0],[2,qA0,qA4,26890099216,14277931376,1488656184,1907358208,20,qC6,qM3,1536459138,qT8,-5768845960,-3834359540,1290208771,qA5,qA6,5768845960,3668761129]⟩,⟨[Xjv,X0,X6s,Xc,X1,X3i,X7,X4,Xa,X8,X2,X2f,Xbb,X8r,X29,Xsl,X18,Xky,X1yn],[2,qA0,qA4,11137510704,3140419632,771079246,8011091160,20,qC6,qM7,qO1,qO2,qO3,qO0,-6922615152,1001766473,qA5,qA6,80988745]⟩,⟨[Xjv,X0,X5m,Xc,Xd,X6,X4,Xr,X2f,Xgr,X49,X29,Xu,X8h,Xf2,Xj,Xtb,X2d,Xzv],[18,25454542446,1714482054,66012229862,30330495358,3768318216,180,10875220170,16891886986,9604310034,59598374662,174464298140,27767107156,179865089052,-35073258687,5083394094,1461765744,136288351224,2512212228]⟩,⟨[Xjv,X0,X5m,Xc,X5,X6,X4,X8,X2,Xgr,Xh,X29,X8h,Xf2,Xj,Xtb,Xl8,Xal,X164],[10,14141412470,952490030,705168851528,332749934718,2093510120,100,76762038680,24075834280,79307044890,426731063128,326589462160,691695586220,-130442119355,2824107830,812092080,201675751920,12491371024,23587068588]⟩,⟨[Xjv,X0,X5m,X3i,X6,X4,X8,X2,Xgr,X49,X29,X8h,Xf2,Xj,Xtb,Xhh,Xal,Xi,X2a0],[14,19797977458,1333486042,26672663080,2930914168,140,107466854152,33706167992,956876102,8890063564,34713427176,87789926756,-17509486981,3953750962,1136928912,34683068708,976971422,96890511066,9736883364]⟩,⟨[Xjv,X0,X5m,Xc,X3i,X6,X4,X8,X2,X29,X8h,Xf2,Xj,Xtb,Xhh,Xpb,X1t0,Xi,X3kf],[6,qF1,qF6,12205728972,41577688056,qL6,60,qM4,qM5,-3908259088,15293478964,-3317045469,qE4,qF7,29371955964,qK6,2381257162,27016721082,8297473004]⟩,⟨[Xjv,X0,X5m,Xc,X1,X6,X4,X8,Xgr,X29,Xu,X8h,Xf2,Xj,Xtb,Xal,X1j,Xpd,Xo],[2,qA0,qA5,qT9,4833749844,qD9,20,qM3,136696586,2419042864,8885725600,12541418108,-2501355283,qA4,qA6,qE0,-16746676718,1023369404,9630333712]⟩,⟨[Xjv,X0,X5m,Xc,X5,X3i,X6,X4,X8,X2,X29,Xu,X8h,Xf2,Xj,Xtb,Xhh,Xal,X1yn],[2,qA0,qA5,5684907608,2245427186,qS0,qD9,20,qG2,qF5,2419042864,4051975756,12541418108,-2501355283,qA4,qA6,4833749844,qE0,136696586]⟩,⟨[Xjv,X0,X5m,Xc,X1,X6,X4,X8,X2,X49,X29,X8h,Xf2,Xj,Xtb,Xil,Xi,X1jw,X1t0],[6,qF1,qF6,47313514564,qT7,qL6,60,qM4,qM5,15491788844,42288346152,45719534068,-7504065849,qE4,qF7,qQ7,64762717806,12142919616,7685189986]⟩,⟨[Xjv,X0,X5m,Xc,X1,X3i,X6,X4,X8,X2,X49,X29,X8h,Xf2,Xj,Xtb,Xil,Xi,X1yn],[2,qA0,qA5,15096564876,1786560504,2023819936,qD9,20,qG2,qF5,5838536260,14096115384,12541418108,-2501355283,qA4,qA6,qE0,21587572602,136696586]⟩,⟨[Xjv,X0,X5m,X5,Xd,X6,X4,X8,X2,Xgr,Xh,X49,X29,X8h,Xf2,Xj,Xtb,Xff,Xfg],[6,qF1,qF6,6710265426,20390584676,qL6,60,qM4,qM5,3201436678,42708357796,34752456268,87927428808,59955029684,-11691086229,qE4,qF7,20516960376,qK6]⟩,⟨[Xjv,X0,X6s,X5m,Xc,X5,X3i,X6,X4,X8,X5y,X2,Xgr,X49,X29,Xu,X8h,Xzw,X2a1],[2,qA0,qA4,qA5,13030869680,407453326,2135572288,qD9,20,qG2,qC6,qF5,1164812091,2042402924,4270771176,4800919752,8075263036,1663951207,qA6]⟩,⟨[Xjv,X0,X6s,X5m,Xc,X5,X3i,X6,X4,X8,X5y,X2,Xgr,X49,X29,Xu,X8h,X2mp,X14h],[2,qA0,qA4,qA5,13030869680,407453326,2135572288,qD9,20,qG2,qC6,qF5,1854252802,2042402924,4270771176,4800919752,8075263036,qA6,1663951207]⟩]
private theorem K9:FQ.allOk 18 C13=true:=by decide +kernel
@[reducible] private noncomputable def C14:List FQ.C:=[⟨[Xjv,X6s,X5m,Xc,X1,X7,X4,Xa,X8,X2,X2f,Xgr,X49,X8r,X29,Xu,Xn2,X1s,Xoi],[6,qE4,qF6,37089135470,21111994038,12012075804,60,qK6,58737650529,1765073247,8453618214,16003571150,2333995480,6634090938,-8085722712,5349673770,-10882277686,-8484847482,qF7]⟩,⟨[Xjv,X6s,X5m,Xc,X1,X7,X4,Xa,X8,X2,X2f,Xqr,Xgr,X49,X8r,X29,Xu,X18m,Xoi],[6,qE4,qF6,37089135470,21111994038,12012075804,60,qK6,58737650529,1765073247,8453618214,qF1,18401001354,2333995480,6634090938,-8085722712,5349673770,-10882277686,qF7]⟩,⟨[Xjv,X6s,X5m,Xc,X1,X7,X4,Xa,X8,X2,X2f,Xgr,X49,X8r,X29,Xu,X2a2,X1ny,Xoi],[6,qE4,qF6,37089135470,21111994038,12012075804,60,qK6,58737650529,1765073247,8453618214,37768126522,2333995480,6634090938,-8085722712,5349673770,2397430204,qF1,qF7]⟩]
private theorem K14:FQ.allOk 18 C14=true:=by decide +kernel
@[reducible] private noncomputable def C15:List FQ.C:=[⟨[Xjv,X0,Xc,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X1t1,Xzu,Xv,X1aq,X1fs,X1k7,X3kg,Xqs],[2,qA0,qT9,7355316224,4985975838,3796194568,qO0,20,qC6,qM7,qO1,qO2,2596561970,qO3,4007065892,qA4,qA5,975334216,qA6,1730653788]⟩,⟨[Xjv,X0,Xc,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X1t1,Xzu,Xv,X1k8,X1ft,X18,X1yo,Xqs],[2,qA0,qT9,7355316224,4985975838,3796194568,qO0,20,qC6,qM7,qO1,qO2,3485396648,qO3,4007065892,1730653788,qA4,qA5,qA6,1730653788]⟩,⟨[Xjv,X0,Xc,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X1t1,Xzu,Xv,X1aq,X1fs,X1k9,X2ms,Xqs],[2,qA0,qT9,7355316224,4985975838,3796194568,qO0,20,qC6,qM7,qO1,qO2,3244588194,qO3,4007065892,qA4,qA5,975334216,qA6,1730653788]⟩,⟨[Xjv,X0,X1,X6,X4,Xa,X8,X169,Xk,X1r,Xux,X2mt,Xv,X3kh,X3ki,X3kj,X3kk,Xi,X4b],[1,qJ2,2114447820,209351012,10,qE0,qM6,260,2861036792,qS4,260,191,-2211363646,3851666190,qK7,qN3,qN4,9398112841,2861037312]⟩,⟨[Xjv,Xc,X1,X12,X7,Xe,X4,Xa,X8,X1e,X2,Xq,X1ka,X1t1,X1d,X1aq,X1fs,X1yp,X3kl,Xqs],[6,42792379168,24024854304,10387147706,5377984866,6634090938,60,qK6,58689911385,3264842720,1812812391,8421792118,qF1,31739628276,5357630294,qE4,qF6,22992729990,qF7,4702234956]⟩]
private theorem Kw:FQ.allOk 19 C15=true:=by decide +kernel
@[reducible] private noncomputable def C16:List FQ.C:=[⟨[Xjv,X1,X6,X4,Xa,X8,X169,Xk,X1r,Xux,X3km,X2mt,Xv,X3kn,X3ko,X4j,X14i,X3kp,Xi,X4b],[1,2114447820,209351012,10,qE0,qM6,260,2861036792,qS4,260,qJ2,582,-2211363646,qN3,qN4,qK7,501295043,-697298361,9398112841,2861037312]⟩]
private theorem K1e:FQ.allOk 20 C16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x136gen71br11 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨10000003000,9790651988,-9398112841,2211363646,5464840522,-7676203768,-649673666,0,1414141247,120,139567346,10083787296,-3851666190,10,282410783,95249003,81209208⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hc
  have m:=h.q.hL
  have n:=h.q.hX
  have s:=h.pay.pole.1
  have x:=h.q.hi
  have y:=h.q.hv.1
  have d:=h.q.hr
  have u2:=h.limit
  have u5:=h.q.he.1
  have u6:=h.pay.pos
  have v1:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact p0 K1d 0 ζ l x h.q.hs h.bi h.cz u6 s un ue ezr erz t0 l0 x0 y0
  ·rcases h.zeros60 with ⟨o,u0⟩|⟨o,u0⟩|⟨o,u0,v2,u3⟩|⟨o,u0,v2,u3⟩|⟨o,u0,v2,u3⟩|⟨o,u0,v2,u3⟩|⟨o,u0,v2,u3⟩;exact j0 K4 0 ζ l m n u5 y d h.bi h.cz av hmin ez ezr erz t0 y0 o u0;exact j0 K4 1 ζ l m n v1 x h.bi h.cz u2 s ut rb hmin ez ezr t0 y0 u0;exact j0 K4 2 ζ l m n x y d h.bi h.cz u2 s ut hmin ezr erz t0 y0 u3;rcases h.zero66 with t|t|t|t;exact g0 Ym 0 o t;exact r0 Y1 0 u0 t;rcases h.zero67 with j|j|j|⟨j,u7⟩|j|j|j;exact g0 Ym 0 o j;exact r0 Y1 0 u0 j;exact j0 K4 3 ζ l m n u5 x h.bi h.cz u2 s ut hmin ezr erz hz.hw t0 y0 j;exact j0 K4 4 ζ l m n u5 x y h.bi h.cz u2 s un hmin ezr erz t0 y0 u7;exact j0 K4 5 ζ l m n u5 x y h.q.ha h.bi h.cz s ut hmin erz t0 y0 u3 j;exact j0 K4 6 ζ l m n u5 x y h.bi h.cz u2 s un hmin ezr erz t0 y0 j;exact f0 Kh 0 ζ l m n u5 y h.bi h.cz u2 s h.oddLimit ut yn hmin ezr erz t0 y0 j;rcases h.zero67 with j|j|j|⟨j,u7⟩|j|j|j;exact g0 Ym 0 o j;exact r0 Y1 0 u0 j;exact j0 K4 7 ζ l m n x y h.bi h.cz s un hmin ezr erz t0 y0 u3 t j;exact j0 K4 8 ζ l m n x y d h.bi h.cz s ut hmin ezr erz t0 y0 t u7;exact j0 K4 9 ζ l m n x y d h.q.ha h.bi h.cz s ut hmin erz t0 y0 u3 j;exact j0 K4 10 ζ l m n x y d h.bi h.cz s ut hmin ezr erz t0 y0 t j;exact j0 K4 11 ζ l m n x y d h.bi h.cz s ut ue hmin erz t0 y0 t j;exact j0 K4 12 ζ l m n y h.bi h.cz s re ut av ue hmin erz t0 y0 v2 u3;rcases h.noGPay with t|⟨t,v3⟩|t;exact FQ.f9 K13 0 u5 y h.q.hv.2 h.b0 h.so hmin az hz.hw t0 t;exact g0 Ym 0 o t;rcases h.zero67 with j|j|j|⟨j,u7⟩|j|j|j;exact g0 Ym 0 o j;exact r0 Y1 0 u0 j;exact j0 K4 13 ζ l m n u5 x y d h.bi h.cz u2 s ut hmin erz t0 y0 j;exact j0 K4 14 ζ l m n x y d h.bi h.cz u2 s ut hmin ezr erz t0 y0 u7;exact j0 K4 15 ζ l m n x y d h.bi h.cz s ut ue hmin erz t0 y0 u3 j;exact j0 Kg 0 ζ l m n x y d h.bi h.cz u2 s ut hmin ezr erz t0 y0 j;exact j0 Kg 1 ζ l m n x y d h.bi h.cz u2 s ut ue hmin erz t0 y0 j;rcases h.zero67 with t|t|t|⟨t,v3⟩|t|t|t;exact g0 Ym 0 o t;exact r0 Y1 0 u0 t;exact j0 K4 13 ζ l m n u5 x y d h.bi h.cz u2 s ut hmin erz t0 y0 t;exact j0 K4 14 ζ l m n x y d h.bi h.cz u2 s ut hmin ezr erz t0 y0 v3;exact j0 Kg 2 ζ l m n x y d h.bi h.cz s ut ue hmin erz t0 y0 u3 t;exact j0 Kg 0 ζ l m n x y d h.bi h.cz u2 s ut hmin ezr erz t0 y0 t;exact j0 Kg 1 ζ l m n x y d h.bi h.cz u2 s ut ue hmin erz t0 y0 t
  ·have tf:4*(k-r+w)≤ -H:=by clear ζ;omega
   rcases splitMultiple53 hwke (by decide) (-1) with o|o
   ·exact FQ.f5 Yn 0 y ez kwz o
   ·rcases h.neg hz with t|⟨t,v3⟩
    ·rcases h.vCases with j|⟨j,u7,v7,v5,v8,v4⟩
     ·rcases h.zeros60 with ⟨u8,u1⟩|⟨u8,u1⟩|⟨u8,u1,u4,u9⟩|⟨u8,u1,u4,u9⟩|⟨u8,u1,u4,u9⟩|⟨u8,u1,u4,u9⟩|⟨u8,u1,u4,u9⟩;exact j0 Kg 3 ζ l m n v1 x h.bi h.cz u6 av uk hmin tf y0 o j u8 u1;rcases splitGap53 (remAeps73 a) (by decide) 0 with v6|v6;rcases step53 e 0 with v0|v0;exact q0 Ks 0 ζ l m n y h.b0 h.so h.cz u6 s ut hmin tf y0 o t v0;exact f0 Kh 1 ζ l m n x h.bi h.cz u6 s ut ay hmin tf y0 o j u1 v6 v0;rcases step53 w 0 with v0|v0;exact q0 Ks 1 ζ l m n u5 x h.bi h.cz u6 s ut hmin tf y0 o j v0;exact q0 Ks 2 ζ l m n v1 y h.b0 h.so h.cz u6 s ut hmin ez tf y0 v0;exact j0 Kg 4 ζ l m n v1 x h.b0 h.so h.cz s h.pay.floor ut hmin tf y0 j u1 u4;exact j0 Kg 5 ζ l m n v1 x h.b0 h.so h.cz s ut hmin tf y0 j u1 u4 u9;exact j0 Kg 4 ζ l m n v1 x h.b0 h.so h.cz s h.pay.floor ut hmin tf y0 j u1 u4;exact j0 Kg 6 ζ l m n v1 x h.b0 h.so h.cz s ut hmin tf y0 j u1 u4 u9;exact j0 Kg 7 ζ l m n v1 x h.b0 h.so h.cz s ut hmin tf y0 j u1 u4 u9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
      exact q0 Ks 3 ζ l m n x h.bi h.cz u6 s hmin tf y0 t j v5 v4 ve
    ·rcases h.vCases with j|⟨j,u7,v7,v5,v8,v4⟩
     ·exact q0 Ks 4 ζ l m n x h.bi h.cz u6 un ut hmin kwz tf y0 o t j
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
      exact q0 Ks 5 ζ l m n x h.bi h.cz u6 s hmin tf y0 t v3 j v4 ve
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
  rcases cost with ⟨m,l⟩|⟨m,l⟩;rcases hf with x|x;rcases more (by clear ζ;omega) with j|j;exact f0 Kh 2 ζ h.q.hc h.q.hL h.q.hX n h.q.hi h.q.hv.2 h.b0 h.so h.cz s t un av hmin hg l x j;exact j0 Kg 8 ζ h.q.hc h.q.hL h.q.hX n h.q.hi h.b0 h.so h.cz s t ut hmin hg ie m l j;rcases more (by clear ζ;omega) with j|j;exact f0 Kh 3 ζ h.q.hc h.q.hL h.q.hX n h.q.hi h.q.ha h.b0 h.so h.cz s t ut av hmin hg m l j;exact j0 Kg 8 ζ h.q.hc h.q.hL h.q.hX n h.q.hi h.b0 h.so h.cz s t ut hmin hg ie m l j;exact j0 Kg 9 ζ h.q.hL h.q.hX n h.q.hi h.b0 h.so h.cz s t ut cm hmin ie gr her m l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.pay.pos
  have s:=h.pay.pole.1
  have x:=h.q.hi
  have o:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact FQ.f19 Kw 0 ζ o m x h.q.ha h.b0 h.so h.cz n s ut av hmin hg hk lmu xmu wax0 wax1 j;exact f0 Kh 4 ζ o m x h.b0 h.so h.cz n s un uv hmin hg hk lmu xmu wax0 wax1 j
   ·rcases nu with j|j;exact FQ.f19 Kw 1 ζ o m x h.q.ha h.b0 h.so h.cz n s ut av hmin hg hk wax0 wax1 wax2 wax3 j;exact f0 Kh 5 ζ o m x h.q.hv.2 h.b0 h.so h.cz n s ut hmin hg hk wax0 wax1 wax2 wax3 j
   ·rcases nu with j|j;exact FQ.f19 Kw 2 ζ o m x h.q.ha h.b0 h.so h.cz n s ut av hmin hg hk lmu xmu wax0 wax3 j;exact f0 Kh 6 ζ o m x h.b0 h.so h.cz n s un uv hmin hg hk lmu xmu wax0 wax3 j
   ·rcases h.vCases with j|⟨j,u6,u7,u8,u9,u4⟩
    ·rcases step53 w 0 with l|l;exact FQ.f19 Kw 3 ζ o x h.bi h.cz n s h.oddLimit un ue yn hmin hk g0x0 wax0 wax1 wax2 j l;exact j0 Kg 10 ζ o m h.q.hv.1 h.b0 h.so h.cz n s re ut hmin hs g0x0 wax0 wax1 wax2 l
    ·have vr:=hv j
     rcases splitGap53 h.q.hp (by decide) 0 with l|l;exact FQ.f2 K12 0 m vr l;exact j0 Kg 11 ζ o m x h.b0 h.so h.cz n s hmin hk g0x0 wax0 wax1 wax2 j u4 l
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j
   ·exact FQ.f19 Kw 4 ζ m x h.q.ha h.b0 h.so h.cz n s re ut av cm hmin hs lmu xmu g0x0 y j
   ·rcases nearDiv53 nuq with l|⟨l,u1⟩
    ·exact f0 Kh 7 ζ m x h.b0 h.so h.cz n s ut cm hmin ie hk lmu xmu g0x0 y j l
    ·rcases h.bucket hg with d|⟨d,u2⟩|⟨d,u2⟩|⟨d,u2⟩
     ·exact FQ.f2 K12 1 hmin g0x0 d
     ·exact f0 Kh 8 ζ m x h.b0 h.so h.cz n s ut ue hmin hk rv xmu g0x0 y l u1 u2
     ·rcases h.vCases with u3|⟨u3,v0,v1,v2,v3,u5⟩
      ·rcases step53 w 0 with u0|u0;exact FQ.f20 K1e 0 ζ x h.bi h.cz n s h.oddLimit un ue yn cm hmin hk xmu y l u1 d u3 u0;exact f0 Kh 9 ζ m h.q.hv.1 h.b0 h.so h.cz n s re ut cm hmin hs xmu y l u1 d u0
      ·have vr:=hv u3
       rcases splitGap53 h.q.hp (by decide) 0 with u0|u0;exact FQ.f2 K12 0 m vr u0;exact f0 Kh 10 ζ m x h.b0 h.so h.cz n s cm hmin hk xmu y l u1 d u3 u5 u0
     ·exact f0 Kh 11 ζ m x h.b0 h.so h.cz n s ut ue cm hmin hk rv xmu y l u1 u2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.he.2
  have m:=h.pay.pole.1
  have n:=h.q.hc
  have s:=h.q.hX
  have x:=h.q.ha
  have u1:=h.q.hi
  have u3:=h.pay.pos
  have u4:=h.q.hL
  have u5:=h.q.hv.1
  have u8:=high.w2
  have u9:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=j;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f9 K13 1 u5 u9 x h.b0 h.so hmin hg hw j wax0
   ·exact FQ.f9 K13 2 u5 u9 x h.b0 h.so hmin hg hw j wax0
   ·exact f0 Kh 12 ζ n s l u5 x h.b0 h.cz u3 m ut hmin hg la hw j wax0 wax1 wax2
   ·rcases splitMultiple53 hgre (by decide) (-44) with o|o;rcases splitMultiple53 h.hd (by decide) 8 with t|t;rcases h.vCases with u0|⟨u0,v1,v9,v2,y0,y1⟩;exact f0 Kh 13 ζ n u4 s l u1 h.b0 h.cz u3 m ut la j g0x0 wax0 wax1 o t u0;rcases splitMultiple53 hgre (by decide) (-46) with d|d;exact f0 Kh 14 ζ n u4 s u1 h.bi h.cz u3 m uv ie j g0x0 wax0 wax1 t u0 v1 d;exact FQ.f7 K19 0 l hmin hg j wax0 v1 v2 d;exact f0 Kh 15 ζ n u4 s l u1 x h.b0 h.cz u3 m ut av hg la j wax0 wax1 t;exact f0 K9 0 ζ n u4 s l u5 x h.b0 h.cz u3 m ut hmin hg la j wax0 wax1 o
   ·exact f0 K9 1 ζ n l u1 x h.b0 h.cz u3 m ut av hmin hg la j wax0 wax1 wax2 wax3
   ·rcases splitMultiple53 hkpe (by decide) 21 with o|o;exact f0 K9 2 ζ n u4 l u5 x h.b0 h.so h.cz u3 m ut hmin hg j wax0 wax1 wax2 o;rcases splitMultiple53 h.hd (by decide) 8 with t|t;exact f0 K9 3 ζ n u4 l u1 h.b0 h.so h.cz u3 m un uv j g0x0 wax0 wax1 wax2 o t;exact f0 K9 4 ζ n u4 l u1 x h.b0 h.cz u3 m ut av hg la j wax0 wax1 wax2 t
   ·rcases h.mains60 high with ⟨o,u6⟩|⟨o,u6,u7,u2⟩|⟨o,u6,u7,u2⟩|⟨o,u6,u7,u2,v3⟩|⟨o,u6,u7,u2,v3⟩;exact f0 K9 5 ζ n s l u9 h.bi h.cz uv av hmin lm j u8 g0x0 wax0 wax1 wax2 o u6;rcases step53 p 373 with t|t;exact f0 K9 6 ζ n s l u5 h.bi h.cz m ut hmin ie j g0x0 wax0 wax1 wax2 u6 u2 t;rcases splitMultiple53 h.hd (by decide) 8 with u0|u0;rcases h.vCases with d|⟨d,v4,y2,y3,y4,v5⟩;rcases splitMultiple53 hgre (by decide) 1 with v0|v0;exact f0 K9 7 ζ n s x h.bi h.cz m ut hmin lm j g0x0 wax0 wax1 wax2 u7 u2 d v0;exact f0 K9 8 ζ n s l x h.bi h.cz m ut j g0x0 wax0 wax1 wax2 u7 t u0 d v0;exact f0 K9 9 ζ n s l u1 h.bi h.cz m hmin j u8 g0x0 wax0 wax1 wax2 u2 d v4 v5;exact f0 K9 10 ζ n s l u5 x h.bi h.cz m ut j u8 g0x0 wax0 wax1 wax2 u7 u2 u0;rcases h.vCases with t|⟨t,v6,y5,y6,y8,y9⟩;rcases step53 r 85 with u0|u0;exact FQ.f7 K19 1 l x hmin hg lm u6 t u0;rcases splitMultiple53 h.hd (by decide) 8 with d|d;exact f0 K9 11 ζ n s l u1 h.bi h.cz m ut lm j g0x0 wax0 wax1 wax2 u2 t u0 d;exact f0 K9 12 ζ n s l u1 x h.bi h.cz m ut lm j g0x0 wax0 wax1 wax2 u2 t d;exact FQ.f6 Yo 0 l u1 u8 u7 t v6;exact f0 K9 13 ζ n s u5 u9 h.bi h.cz m ut hmin ie lm j g0x0 wax0 wax1 wax2 u6 u2;exact f0 K9 13 ζ n s u5 u9 h.bi h.cz m ut hmin ie lm j g0x0 wax0 wax1 wax2 u6 u2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact f0 K9 14 ζ n u4 s l u5 x h.bi h.cz m h.pay.floor ut hmin lm j u8 g0x0 wax0 y7
    ·exact f0 K9 15 ζ n u4 s l u5 x h.bi h.cz m h.pay.floor ut hmin lm j u8 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact f0 K14 0 ζ u4 s l u1 h.b0 h.cz u3 m ut av hmin lm la j u8 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact f0 K14 1 ζ u4 s l u1 h.b0 h.cz u3 m ut av cm hmin lm la j u8 g0x0 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact f0 K14 2 ζ u4 s l u1 h.b0 h.cz u3 m ut av hmin lm la j u8 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x136gen71br11

section ProofsLocalPay71PriceProofF12863x158p0r5
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x158p0r5

section ProofsLocalPay71PriceProofF12863x100
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C1f:List FQ.C:=[⟨[X25,X3d],[1,1]⟩,⟨[X141,X142],[1,1]⟩]
private theorem Ko:FQ.allOk 1 C1f=true:=by decide +kernel
@[reducible] private noncomputable def C1g:List FQ.C:=[⟨[X1,Xdx,Xdy,X1nq,X1jv],[4,4,4,1,4]⟩,⟨[Xw,Xur,Xbq,X165,Xek,Xk9,X166],[10,12,-6,1,-6,2,10]⟩,⟨[Xw,X7,X18n,Xxg,Xrw,Xo,X1yq],[19,6,8,2,3,3,12]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩]
private theorem K10:FQ.allOk 6 C1g=true:=by decide +kernel
@[reducible] private noncomputable def C1h:List FQ.C:=[⟨[Xnm,X0,X1,X6,X3,Xa,X8,Xk,X1r,Xm,Xf,X4i,X2e,X4,Xj,X18],[1,141292295,402228748,qR6,100,qI0,1011887032,190797226,297732085,190797226,279091066,16000,-214067219,28933054,10022723,8127981]⟩,⟨[Xnm,X0,X11,X1m,Xc,X1,X6,X3,Xa,X8,X2,Xl,X4i,X2i,X2s,X1d7],[2,282584590,57866108,20045446,772051850,1186051948,qU2,200,qA9,1535244753,488529311,763188904,qQ8,qH8,16255962,97960997]⟩,⟨[Xnm,X0,X11,X1m,X1,X4a,X6,X3,Xa,X8,X2,X2s,Xis,X110,Xi,X1yr],[4,qE1,qE3,qF8,2799843332,qK3,qA8,400,qD5,qK4,qH8,qF9,qW2,292607317,qL4,1116364264]⟩,⟨[Xnm,X0,X11,X1m,X9,X1,X6,X3,Xa,X8,X2,X2s,Xis,X110,Xi,X4b],[4,qE1,qE3,qF8,64000,3916271596,qA8,400,qD5,qK4,qH8,qF9,3070545508,571714383,qL4,qK3]⟩,⟨[Xnm,X0,X11,X1m,Xc,X5,X7,Xe,X3,Xa,X8,X2,Xl,Xg2,X2s,X92],[2,282584590,57866108,20045446,1232337623,1493831471,725766175,767636377,200,qA9,1535244753,488529311,302903131,97960997,16255962,qI1]⟩,⟨[Xnm,X0,X11,X1m,X1,X6,X3,Xa,X8,Xg2,X2s,X2o,X1j,Xel,Xo,X3z],[2,282584590,57866108,20045446,1958135798,qU2,200,qA9,2023774064,97960997,16255962,qI1,qW3,767636377,qH8,1535240754]⟩,⟨[Xnm,X0,X11,X1m,X1,X6,X3,Xa,X8,X2,X2i,X2s,Xis,X110,X65,Xi],[4,qE1,qE3,qF8,3916207596,qA8,400,qD5,qK4,qH8,64000,qF9,qW2,571698383,qK3,qL4]⟩,⟨[Xnm,X0,X11,X1m,X1,X6,X3,Xa,X8,X4i,Xg2,X2s,Xhc,X1j,Xo,X3z],[2,282584590,57866108,20045446,1399921666,qU2,200,qA9,2023774064,qQ8,97960997,16255962,qH8,-213869718,qH8,1535240754]⟩]
private theorem Kp:FQ.allOk 15 C1h=true:=by decide +kernel
@[reducible] private noncomputable def C1i:List FQ.C:=[⟨[Xnm,X0,X11,X1m,X9,X5,Xg,X1i,X6,X3,Xl,Xm,Xf,X6e,Xx,X2d,Xf0],[4,qE1,qE3,qF8,2922634366,7118815224,139624582,qC0,qA8,400,549892828,697913942,4466164424,479765263,qF9,3042627280,qD5]⟩,⟨[Xnm,X0,X11,X1m,Xc,X1,X6,X3,Xs,X8,X2,X8l,Xl,Xm,X6e,Xx,X5o],[12,qD1,qE9,qF0,446357088,2648780620,qD8,1200,6699020952,10049216010,753533910,qD5,6252471864,2512615572,1997472307,qG3,6699020952]⟩,⟨[Xnm,X0,X11,X1m,X9,X1,X5,X6,X3,Xs,X8,X2,Xm,Xf,X6e,Xx,X72],[4,qE1,qE3,qF8,697925700,qQ9,2940146040,qA8,400,qC0,3908028030,139520098,837538524,2791296344,qO4,qF9,qA9]⟩,⟨[Xnm,X0,X11,X1m,X9,X1,Xg,X6,X3,Xs,X8,X2,Xf,X16,X6e,Xx,X54],[4,qE1,qE3,qF8,484003740,qQ9,837538524,qA8,400,qC0,qK4,qH8,2158761848,632534496,qO4,qF9,qA9]⟩,⟨[Xnm,X0,X11,X1m,X1,Xg,X6,X3,Xs,X8,X2,Xm,Xf,X6e,Xx,X2h,X57],[4,qE1,qE3,qF8,qQ9,1190928340,qA8,400,qC0,3275389050,772159078,204899544,1674717624,qO4,qF9,353430300,qA9]⟩,⟨[Xnm,X0,X11,X1m,X1,Xg,X6,X3,X8,X2,X10,Xf,X6e,Xx,X2v,X2h,X4m],[220,31084304900,6365271880,2204999060,50607065620,77780522940,4605722220,22000,178097402310,44517744730,6146986320,100305451080,11034132065,1788155820,665198098,21740159270,870097642]⟩,⟨[Xnm,X0,X11,X1m,X1,Xg,X6,X3,Xs,X8,X2,Xm,Xf,X6e,Xx,X2h,X4u],[12,qD1,qE9,qF0,2370004908,3572785020,qD8,1200,qU3,9826167150,2316477234,614698632,5024152872,qV0,qG3,781146220,qI0]⟩,⟨[Xnm,X0,X11,X1m,X1,Xg,X6,X3,Xs,X8,X2,Xm,Xf,X6e,Xx,X2h,X59],[12,qD1,qE9,qF0,2370004908,4131074380,qD8,1200,qC0,9267877790,2874766594,56409272,5582442232,qV0,qG3,781146220,6978617]⟩,⟨[Xnm,X0,X11,X1m,X9,X1,X5,X6,X3,X8,X2,Xm,Xf,X6e,Xx,X83,X54],[4,qE1,qE3,qF8,1954076760,1069146316,2940146040,qA8,400,3908028030,139520098,837538524,2791296344,qO4,qF9,qC0,qA9]⟩,⟨[Xnm,X0,X11,X1m,X1,X5,Xg,X6,X3,X8,X2,Xm,Xf,X6e,Xx,X83,X57],[4,qE1,qE3,qF8,1069146316,706860600,837498040,qA8,400,3628819350,418728778,558329844,1674717624,qO4,qF9,qC0,qA9]⟩,⟨[Xnm,X0,X11,X1m,X1,X5,Xg,X1i,X6,X3,X8,X2,Xf,X6e,Xx,X2v,X4m],[500,70646147500,14466527000,5011361500,83394008380,49273676240,121435328540,37686960840,10467550500,50000,383811188250,122132327750,259588984120,25077572875,4063990500,1116538236,2372770264]⟩,⟨[Xnm,X0,X11,X1m,X1,X5,Xg,X6,X3,X8,X2,Xm,Xf,X6e,Xx,X83,X4u],[12,qD1,qE9,qF0,2928294268,qL5,2791638800,qD8,1200,10607313370,1535331014,1395844852,5024152872,qV0,qG3,qU3,qI0]⟩,⟨[Xnm,X0,X11,X1m,X1,X5,Xg,X6,X3,X8,X2,Xm,Xf,X6e,Xx,X83,X59],[12,qD1,qE9,qF0,2649149588,qL5,3349928160,qD8,1200,10049024010,2093620374,837555492,5582442232,qV0,qG3,qC0,6978617]⟩,⟨[Xnm,X0,X11,X1m,X5,Xg,X6,X3,X8,X1e,X2,X1r,Xf,X6e,Xx,X2z,X73],[4,qE1,qE3,qF8,148490272,64000,qA8,400,3465490324,187045228,582057804,qQ9,1953862304,qO4,qF9,418717020,qA9]⟩,⟨[Xnm,X0,X11,X1m,X9,X1,X5,Xg,X6,X3,Xs,X8,X2,Xf,X6e,Xx,X54],[4,qE1,qE3,qF8,1116538236,qQ9,1265068992,837538524,qA8,400,qC0,qK4,qH8,2791296344,qO4,qF9,qA9]⟩,⟨[Xnm,X0,X11,X1m,X1,X5,Xg,X6,X3,Xs,X8,X2,Xm,Xf,X6e,Xx,X57],[4,qE1,qE3,qF8,qQ9,706860600,837498040,qA8,400,qC0,3628819350,418728778,558329844,1674717624,qO4,qF9,qA9]⟩]
private theorem K5:FQ.allOk 16 C1i=true:=by decide +kernel
@[reducible] private noncomputable def C1j:List FQ.C:=[⟨[Xnm,X0,X11,X1m,X1,Xg,X6,X3,X8,X2,X1r,Xm,Xf,X6e,Xx,X2t,X4m],[44,6216860980,1273054376,440999812,8012448516,13818365660,921144444,4400,34553623870,9969405538,1515003520,20737544,20655051304,2206826413,357631164,qG9,223315744]⟩,⟨[Xnm,X0,X11,X1m,X1,X5,Xg,X6,X3,Xs,X8,X2,Xm,Xf,X6e,Xx,X4u],[12,qD1,qE9,qF0,2370004908,qL5,2791638800,qD8,1200,qU3,10607313370,1535331014,1395844852,5024152872,qV0,qG3,qI0]⟩,⟨[Xnm,X0,X11,X1m,X1,X5,Xg,X6,X3,Xs,X8,X2,Xm,Xf,X6e,Xx,X59],[12,qD1,qE9,qF0,2370004908,qL5,3349928160,qD8,1200,qC0,10049024010,2093620374,837555492,5582442232,qV0,qG3,6978617]⟩,⟨[Xnm,X0,X11,X1m,X1,X5,Xg,X6,X3,X8,X2,X1r,Xf,X6e,Xx,X2y,X4m],[20,2825845900,578661080,200454460,3461302570,742451360,6490433810,418702020,2000,15596800335,4640940305,488705610,9769311520,1003102915,162559620,41871702,97700638]⟩,⟨[Xnm,X0,X11,X1m,Xc,X1,X6,X3,Xa,X10,X1w,X2s,Xis,X110,Xi,X2d,Xf0],[68,9607876060,1967447672,681545164,21491259428,37545068884,1423586868,6800,781554116,837688980,29031548248,552702708,29869237228,4136635409,63069294732,65792637848,167537796]⟩,⟨[Xnm,X0,X11,X1m,Xc,X1,X7,Xe,X3,X8,X27,X2,Xg2,X2s,Xi,X8p,X2z],[12,qD1,qE9,qF0,9043957716,1616305272,1479325348,1730546560,1200,qO5,qI5,qO6,2402247151,qG3,4355516768,14348362544,7257924676]⟩,⟨[Xnm,X0,X11,X1m,Xc,X1,X7,Xe,X3,X8,X2,Xg2,X2s,Xi,X8p,X2z,X2v],[12,qD1,qE9,qF0,8792727504,4296094200,1144351732,1395572944,1200,qO5,qO6,2402247151,qG3,5695411232,17028151472,7257924676,qG9]⟩,⟨[Xnm,X0,X11,X1m,Xc,X1,X7,Xe,X3,X8,X2,Xg2,X2s,Xi,X8p,X2z,X2t],[4,qE1,qE3,qF8,2930909168,1152886720,474498804,558239208,400,qK4,qH8,963583447,qF9,1526277504,6141291624,1954067092,qA9]⟩,⟨[Xnm,X0,X11,X1m,Xc,X1,X7,Xe,X3,X8,X2,Xg2,X2s,Xi,X8p,X2z,X2y],[12,qD1,qE9,qF0,8792727504,2621226120,1702641092,1953862304,1200,qO5,qO6,2960536511,qG3,3462253792,18144730192,6141345956,qG9]⟩,⟨[Xnz,X21,X2j,X1,Xd,X7,Xe,X4,Xa,X8,X2,X63,X2w,Xh,Xg2,X147,Xl7],[12,qE9,qF0,8483961164,5731820428,865207052,qK3,1200,qI5,qO5,qO6,qD1,10977461788,1080169524,2332460981,qG3,6978779996]⟩,⟨[Xnz,X21,X2j,X1,Xd,X7,Xe,X4,Xa,X8,X2,X63,Xh,X46,Xn1,Xmo,X1fi],[12,qE9,qF0,15462741160,1733138636,865207052,qK3,1200,qI5,qO5,qO6,qD1,5078851316,2980098204,3998681792,84035525,qG3]⟩,⟨[Xnz,X0,X9,X1,Xg,X6k,X6,X4,Xa,X8,X2,Xv,X3o,X2p,Xjs,Xog,X1an],[6,847753770,qR0,4199764998,390857180,279107066,125610606,600,qG9,qO7,qO8,qO9,2819425752,2337802872,qR1,qV1,qV2]⟩,⟨[Xnz,X0,X21,X9,X1,X7,Xe,X4,Xa,X8,X2,X2p,Xib,X18,Xfp,Xi,Xyl],[12,qD1,qE9,8058949520,8650751208,865207052,qK3,1200,qI5,qO5,qO6,4675605744,-84035525,qF0,qG3,6811989952,6978779996]⟩]
private theorem Ka:FQ.allOk 16 C1j=true:=by decide +kernel
@[reducible] private noncomputable def C1k:List FQ.C:=[⟨[Xnm,X0,X11,X1m,X1,X6,X3,Xa,X8,X2,Xnd,Xl,X2s,X110,Xi,X5o,Xpp,X1ys],[4,qE1,qE3,qF8,6986753104,qA8,400,qD5,qK4,qH8,qK3,qW2,qF9,850821449,688752828,qK3,qK3,4186973772]⟩,⟨[Xnz,X21,X2j,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X63,X2w,Xh,X147,X2g,Xfq],[5,144665270,50113615,311242528,1606768790,746145944,850821449,500,69786170,5059435160,1028140496,1156929017,706461475,3031370389,138828107,40639905,979609970,1156929017]⟩,⟨[Xnz,X21,X2j,X9,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X63,X2w,Xg2,X147,Xfq],[10,289330540,100227230,900141270,3719569342,2465251702,1884135876,2093486886,1000,139572340,9212431209,906439111,1024138296,1412922950,4495364826,489804985,81279810,3489389998]⟩,⟨[Xnz,X0,X1,Xd,X7,Xe,X4,Xa,X8,X2,X2w,Xh,Xv,Xj,Xkv,X18a,X1fj,X3m],[6,847753770,4241980582,2865910214,432603526,qQ8,600,qG9,qO7,qO8,4640977124,qR0,qO9,qR1,qV1,qI1,qV2,qI1]⟩,⟨[Xnz,X0,X1,Xd,X7,Xe,X4,Xa,X8,X2,X2w,Xh,Xv,X18b,Xgq,X18,Xa9,X3m],[6,847753770,4241980582,2865910214,432603526,qQ8,600,qG9,qO7,qO8,4640977124,qR0,qO9,qI1,qR1,qV1,qV2,qI1]⟩,⟨[Xnz,X0,X1,Xd,X7,Xe,X4,Xa,X8,X2,X2w,Xh,Xv,X1jx,Xgq,Xus,Xs3,X3m],[6,847753770,4241980582,2865910214,432603526,qQ8,600,qG9,qO7,qO8,4640977124,qR0,qO9,qI1,qR1,qV1,qV2,qI1]⟩,⟨[Xnz,X1,Xd,X7,Xe,X4,Xa,X8,X2,X63,Xh,Xv,X148,Xoh,Xe9,Xtz,X3m,X149],[6,4241980582,2865910214,432603526,qQ8,600,qG9,qO7,qO8,847753770,qR0,qO9,qR1,qV1,420247266,qV2,qI1,1267120907]⟩,⟨[Xnz,X9,X1,Xg,X6k,X6,X4,Xa,X8,X2,Xv,X3o,Xoh,Xe9,Xtz,X4j,X76,X1s],[6,qR0,4199764998,390857180,279107066,125610606,600,qG9,qO7,qO8,qO9,2819425752,qV1,420247266,qV2,qR1,303975768,-847753770]⟩,⟨[Xnz,X9,X1,Xg,X6k,X6,X4,Xa,X8,X2,Xv,X3o,Xoh,Xtz,X4j,X76,X9i,X2n],[6,qR0,4199764998,390857180,279107066,125610606,600,qG9,qO7,qO8,qO9,2819425752,qV1,qV2,qR1,303975768,-137662676,282584590]⟩,⟨[Xnz,X9,X1,X6k,X6,Xe,X4,Xa,X8,X2,X63,Xv,X3o,Xoh,Xtz,X3m,X4j,Xkg],[30,2700423810,18393256022,1178440974,193864318,434188712,3000,418717020,23028671295,7327939665,2137532520,-840355250,13228751336,300681690,243839430,1519878840,867991620,2101236330]⟩,⟨[Xnz,X0,X2j,X5,X12,X7,Xe,X4,Xa,X8,Xq,X2w,Xh,X7k,Xn,X90,Xj,Xia],[12,qD1,qF0,9196857792,3157092876,4108847296,4360068508,1200,qI5,12142644384,1954117244,5546814496,1080169524,4619710612,-5111210120,1537784597,qE9,qG3]⟩,⟨[Xnz,X0,X21,X2j,X9,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X2w,Xn,Xsk,X1yg],[60,8477537700,1735983240,601363380,5400847620,22317416052,3625756444,11165753768,11304815256,12560921316,6000,qM2,60713221920,9770586220,18494651256,-20936339988,3069212373,487678860]⟩,⟨[Xnz,X0,X9,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X2w,Xn,X14a,Xj,Xkv,Xa9],[60,8477537700,5400847620,22317416052,3625756444,11165753768,11304815256,12560921316,6000,qM2,60713221920,9770586220,18494651256,-20936339988,3069212373,1735983240,601363380,487678860]⟩,⟨[Xnz,X0,X21,X1,X7,X4,Xa,Xk,X2,X39,Xn,X2p,Xib,X18,Xfp,X16a,Xi,X1kc],[4,qE1,qE3,1767155472,1032687860,400,qD5,6140979012,4047548128,qQ8,-558214132,442106984,65023847,qF8,qF9,2314173752,1526377808,918270640]⟩,⟨[Xnz,X0,X21,X1,X6,X4,X8,X1g,Xh,Xn,X2p,Xib,X18,Xfp,X1j,X75,Xo,Xyl],[4,qE1,qE3,7905012516,qA8,400,4047548128,qD5,5719437936,1786375496,5131286240,-325741091,qF8,qF9,-1960203600,1730546560,1954117244,5303552492]⟩,⟨[Xnz,X0,X2j,X9,X1,X6,X4,Xq,Xh,X15,Xn,Xu,X2p,X81,Xj,Xg6,X2d,Xb4],[12,qD1,qF0,1806059720,2090491260,qD8,1200,1395827884,4298563588,4187019744,12002665388,1395827884,11932857544,-2317117737,qE9,qG3,9127881840,qI5]⟩]
private theorem Ki:FQ.allOk 17 C1k=true:=by decide +kernel
@[reducible] private noncomputable def C1l:List FQ.C:=[⟨[Xnz,X0,X2j,Xc,X5,X12,X6,X4,X8,X2,X15,Xu,X2p,X81,Xj,Xg6,X3u,X14j],[4,qE1,qF8,1886840212,5172793600,qQ9,qA8,400,qK4,qH8,170285652,2233006984,877392640,-493227899,qE3,qF9,qA9,2417182372]⟩,⟨[Xnz,X0,X2j,X9,X1,X6,X4,X8,X2,Xn,X2p,X81,Xj,Xg6,X6c,X3u,Xov,Xi],[4,qE1,qF8,1755884392,2743863940,qA8,400,qK4,qH8,1256075832,4070686912,-493227899,qE3,qF9,976931152,qA9,2372759036,qL4]⟩,⟨[Xnz,X0,X2j,X1,X6,X4,X8,Xh,Xn,X2p,X81,Xj,Xg6,X3u,Xov,X1j,X75,Xo],[4,qE1,qF8,8407472940,qA8,400,4047548128,5663609000,2233006984,6024549216,-493227899,qE3,qF9,qA9,5303552492,-1904374664,1953862304,1954117244]⟩,⟨[Xnz,X0,X2j,X1,X6,X4,X8,X2,X15,Xn,X2p,X81,Xj,Xg6,X34,X6b,Xi,Xov],[36,5086522620,360818028,13736994644,753663636,3600,27634405554,8793527598,9211323072,25121667096,27424859136,-4439051091,1041589944,292607316,3313489960,251230212,42171203224,7537846716]⟩,⟨[Xnz,X0,X2j,X9,X5,X6,X4,X8,X2,Xh,X15,Xn,X2p,X81,Xj,Xg6,X55,X56],[12,qD1,qF0,6241366292,1426731708,qD8,1200,qO5,qO6,12704434716,6978675512,17585976924,11932857544,-2317117737,qE9,qG3,4187483652,qI5]⟩,⟨[Xnz,X0,X21,X2j,X9,X1,X5,X6,X4,X8,X1g,X2,Xq,Xn,Xu,X2p,Xg7,X168],[12,qD1,qE9,qF0,1247656332,1253171248,10048419772,qD8,1200,9379337736,qI5,2763306648,111912812,55573996,5303552492,4786753736,977223273,qG3]⟩,⟨[Xnz,X0,X21,X2j,X9,X1,X5,X6,X4,X8,X1g,X2,Xq,Xn,Xu,X2p,X1fi,Xlm],[12,qD1,qE9,qF0,1247656332,1253171248,10048419772,qD8,1200,9379337736,qI5,2763306648,111912812,55573996,5303552492,4786753736,qG3,977223273]⟩,⟨[Xnz,X21,X2j,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X15,Xn,Xu,X95,X1s,X4z],[14,405062756,140318122,2026066996,6351260004,1205491119,1498582533,1400,195401276,14166418448,4384438862,3741283072,765869218,-1443675418,855426743,-2474046470,-1978092130,113791734]⟩,⟨[Xnz,X21,X2j,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X15,Xn,Xu,X9i,X2n,X4z],[42,1215188268,420954366,6078200988,19053780012,3616473357,4495747599,4200,586203828,42499255344,13153316586,11223849216,2297607654,-4331026254,2566280229,-5444047280,1978092130,341375202]⟩,⟨[Xnz,X21,X2j,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X15,Xn,Xu,Xj0,Xkg,X4z],[14,405062756,140318122,2026066996,6351260004,1205491119,1498582533,1400,195401276,14166418448,4384438862,3741283072,765869218,-1443675418,855426743,495954340,1978092130,113791734]⟩]
private theorem Km:FQ.allOk 17 C1l=true:=by decide +kernel
@[reducible] private noncomputable def C1m:List FQ.C:=[⟨[Xnz,X0,X9,X1,X12,X6,X4,Xa,X8,X2,Xq,X2w,Xv,X1d,Xj,Xkv,X18d,X1fj,X3n],[20,2825845900,1800282540,7020436664,4930503404,418702020,2000,qC0,18424862418,1812878222,2048276592,6164883752,-4281664380,4186973772,578661080,200454460,qI1,162559620,qI1]⟩,⟨[Xnz,X0,X9,X1,X5,X12,X6,X4,Xa,X8,Xq,X2w,Xv,X1d,X18e,Xgq,X18,Xa9,X3n],[60,8477537700,5400847620,21061309992,3625756444,11165753768,qW4,6000,qM2,60713221920,9770586220,18494651256,-12844993140,12560921316,5234084997,1735983240,601363380,487678860,5234084997]⟩,⟨[Xnz,X0,X9,X1,X5,X12,X6,X4,Xa,X8,Xq,X2w,Xv,X1d,X1d8,Xgq,Xus,Xs3,X3n],[60,8477537700,5400847620,21061309992,3625756444,11165753768,qW4,6000,qM2,60713221920,9770586220,18494651256,-12844993140,12560921316,5234084997,1735983240,601363380,487678860,5234084997]⟩,⟨[Xnz,X9,X1,X6k,X7,Xe,X4,Xa,X8,Xk,Xq,X63,X1d,X3o,Xxn,Xt9,Xe9,X1yh,X3n],[30,2700423810,12075396180,831244326,920706603,1548759633,3000,418717020,30356610960,13998566190,9551481840,4238768850,2763649655,696569264,867991620,300681690,11652718170,243839430,2387870460]⟩]
private theorem K11:FQ.allOk 18 C1m=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x100:Rules53 .f 512 ⟨1000003000,979067899,-939808584,214083219,553553158,-767620377,-65023847,0,141292295,857634504,13957234,1011887032,-389633812,100,28933054,10022723,8127981⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hc
  have m:=h.q.hL
  have n:=h.q.hX
  have s:=h.pay.pole.1
  have t:=h.q.hi
  have o:=h.q.hv.1
  have d:=h.q.hr
  have u3:=h.limit
  have u7:=h.pay.pos
  have u8:=h.q.he.1
  have u9:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact p0 Kp 0 ζ l t h.bi h.cz u7 s un ue ezr erz kz t0 l0 x0 y0
  ·rcases h.zeros60 with ⟨y,u1⟩|⟨y,u1⟩|⟨y,u1,v3,u4⟩|⟨y,u1,v3,u4⟩|⟨y,u1,v3,u4⟩|⟨y,u1,v3,u4⟩|⟨y,u1,v3,u4⟩;exact q0 K5 0 ζ l m n u8 o d h.q.ha h.bi h.cz ez ezr erz t0 y0 y u1;exact q0 K5 1 ζ l m n u9 t h.bi h.cz u3 s ut rb ez ezr t0 y0 u1;exact q0 K5 2 ζ l m n u8 t o h.bi h.cz u3 s ut ezr erz t0 y0 u4;rcases h.zero66 with x|x|x|x;exact g0 Ko 0 y x;exact r0 Y1 0 u1 x;rcases h.zero67 with j|j|j|⟨j,u5⟩|j|j|j;exact g0 Ko 0 y j;exact r0 Y1 0 u1 j;exact q0 K5 3 ζ l m n u8 t d h.bi h.cz u3 s ut erz hz.hw t0 y0 j;exact q0 K5 4 ζ l m n t d h.bi h.cz u3 s ut ezr erz t0 y0 x u5;exact q0 K5 5 ζ l m n t d h.bi h.cz s ut av erz t0 y0 u4 x j;exact q0 K5 6 ζ l m n t d h.bi h.cz u3 s ut ezr erz t0 y0 x j;exact q0 K5 7 ζ l m n t d h.bi h.cz u3 s ut ezr erz t0 y0 x j;rcases h.zero67 with j|j|j|⟨j,u5⟩|j|j|j;exact g0 Ko 0 y j;exact r0 Y1 0 u1 j;exact q0 K5 8 ζ l m n u8 t o h.bi h.cz s ut ezr erz t0 y0 x j;exact q0 K5 9 ζ l m n t o d h.bi h.cz s ut ezr erz t0 y0 x u5;exact q0 K5 10 ζ l m n t o d h.q.ha h.bi h.cz s ut erz t0 y0 u4 j;exact q0 K5 11 ζ l m n t o d h.bi h.cz s ut ezr erz t0 y0 x j;exact q0 K5 12 ζ l m n t o d h.bi h.cz s ut ezr erz t0 y0 x j;exact q0 K5 13 ζ l m n o d h.bi h.cz s re ut ue erz t0 y0 v3 u4;rcases h.noGPay with x|⟨x,v7⟩|x;exact FQ.f8 Yi 0 u8 o h.q.hv.2 h.b0 h.so az hz.hw t0 x;exact g0 Ko 0 y x;rcases h.zero67 with j|j|j|⟨j,u5⟩|j|j|j;exact g0 Ko 0 y j;exact r0 Y1 0 u1 j;exact q0 K5 14 ζ l m n u8 t o d h.bi h.cz u3 s ut erz t0 y0 j;exact q0 K5 15 ζ l m n t o d h.bi h.cz u3 s ut ezr erz t0 y0 u5;exact q0 Ka 0 ζ l m n t d h.bi h.cz s ut ue ezr erz t0 y0 u4 j;exact q0 Ka 1 ζ l m n t o d h.bi h.cz u3 s ut ezr erz t0 y0 j;exact q0 Ka 2 ζ l m n t o d h.bi h.cz u3 s ut ezr erz t0 y0 j;rcases h.noGPay with x|⟨x,v7⟩|x;exact FQ.f8 Yi 0 u8 o h.q.hv.2 h.b0 h.so az hz.hw t0 x;exact g0 Ko 0 y x;rcases h.zero67 with j|j|j|⟨j,u5⟩|j|j|j;exact g0 Ko 0 y j;exact r0 Y1 0 u1 j;exact q0 K5 14 ζ l m n u8 t o d h.bi h.cz u3 s ut erz t0 y0 j;exact q0 K5 15 ζ l m n t o d h.bi h.cz u3 s ut ezr erz t0 y0 u5;exact q0 Ka 3 ζ l m n t o d h.bi h.cz s ut ue erz t0 y0 u4 j;exact q0 Ka 1 ζ l m n t o d h.bi h.cz u3 s ut ezr erz t0 y0 j;exact q0 Ka 2 ζ l m n t o d h.bi h.cz u3 s ut ezr erz t0 y0 j
  ·have tf:4*(k-r+w)≤ -512:=by clear ζ;omega
   rcases splitGap53 h.q.hp (by decide) 63 with y|y
   ·exact FQ.f6 K10 0 o ez kwz tf y
   ·rcases splitMultiple53 hb0 (by decide) (-2) with x|x
    ·exact p0 Kp 1 ζ l m n u9 t h.bi h.cz u7 s ut ez kz kwz y0 x
    ·rcases h.neg hz with j|⟨j,u5⟩
     ·rcases h.vCases with u0|⟨u0,v8,v9,v5,y1,v4⟩
      ·rcases h.zeros60 with ⟨v0,u2⟩|⟨v0,u2⟩|⟨v0,u2,u6,v1⟩|⟨v0,u2,u6,v1⟩|⟨v0,u2,u6,v1⟩|⟨v0,u2,u6,v1⟩|⟨v0,u2,u6,v1⟩;exact q0 Ka 4 ζ l m n u9 t h.bi h.cz u7 av uk y0 y x u0 v0 u2;rcases splitGap53 (remAeps73 a) (by decide) 0 with v6|v6;rcases step53 r 128 with v2|v2;exact p0 Kp 2 ζ l m n t h.q.hK h.bi h.cz u7 s ut y0 y x u0 v2;exact j0 Ki 0 ζ l m n t h.bi h.cz u7 s ut ay ez y0 x u0 u2 v6 v2;rcases step53 w 0 with v2|v2;exact p0 Kp 3 ζ l m n u8 t h.bi h.cz u7 s ut y0 y x u0 v2;exact p0 Kp 4 ζ l m n u9 o h.b0 h.so h.cz u7 s ut ez tf y0 v2;exact q0 Ka 5 ζ l m n u9 t h.b0 h.so h.cz s h.pay.floor ut tf y0 u0 u2 u6;exact q0 Ka 6 ζ l m n u9 t h.b0 h.so h.cz s ut tf y0 u0 u2 u6 v1;exact q0 Ka 5 ζ l m n u9 t h.b0 h.so h.cz s h.pay.floor ut tf y0 u0 u2 u6;exact q0 Ka 7 ζ l m n u9 t h.b0 h.so h.cz s ut tf y0 u0 u2 u6 v1;exact q0 Ka 8 ζ l m n u9 t h.b0 h.so h.cz s ut tf y0 u0 u2 u6 v1
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u0
       exact p0 Kp 5 ζ l m n t h.bi h.cz u7 s tf y0 j u0 v5 v4 ve
     ·rcases h.vCases with u0|⟨u0,v8,v9,v5,y1,v4⟩
      ·exact p0 Kp 6 ζ l m n t h.bi h.cz u7 s ut kwz y0 y x j u0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u0
       exact p0 Kp 7 ζ l m n t h.bi h.cz u7 s kz tf y0 u5 u0 v4 ve
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.pay.pos
  have s:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,l⟩|⟨m,l⟩;rcases hf with t|t;rcases more (by clear ζ;omega) with j|j;exact j0 Ki 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz n s un av cm hg ie l t j;exact q0 Ka 9 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz n s ut cm hg ie m l j;rcases more (by clear ζ;omega) with j|j;exact j0 Ki 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz n s ut av cm hg m l j;exact q0 Ka 9 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz n s ut cm hg ie m l j;exact q0 Ka 10 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz n s ut cm ie gr her m l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.pay.pole.1
  have s:=h.q.he.1
  have x:=h.q.hc
  have u1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact f0 K11 0 ζ x s l h.q.ha h.bi h.cz m n ut av hg hk hs hL hX wax0 wax1 j;exact j0 Ki 3 ζ x l u1 h.b0 h.so h.cz m n ut hg ie hk hL hX wax0 wax1 j;rcases nu with j|j;exact f0 K11 1 ζ x s l h.q.hv.1 h.q.ha h.bi h.cz m n av hg hk hs wax0 wax1 wax2 wax3 j;exact j0 Ki 4 ζ x l u1 h.b0 h.so h.cz m n ut hg ie hk wax0 wax1 wax2 wax3 j;rcases nu with j|j;exact f0 K11 2 ζ x s l h.q.hv.1 h.q.ha h.bi h.cz m n av hg hk hs wax0 wax1 wax2 wax3 j;exact j0 Ki 5 ζ x l u1 h.b0 h.so h.cz m n ut hg ie hk wax0 wax1 wax2 wax3 j;exact q0 Ka 11 ζ x s l h.q.hr h.q.hs h.bi h.cz m n ut hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact f0 K11 3 ζ s l h.q.hs h.b0 h.so h.cz m n un av cm hs rv lmu xmu g0x0 y j;rcases nearDiv53 nuq with o|⟨o,u2⟩;exact j0 Ki 6 ζ l u1 h.b0 h.so h.cz m n ut cm ie hk lmu xmu g0x0 y j o;rcases h.bucket hg with d|⟨d,u0⟩|⟨d,u0⟩|⟨d,u0⟩;exact g0 Ko 1 g0x0 d;exact j0 Ki 7 ζ s l h.q.hr h.q.hs h.bi h.cz m n ut hk rv xmu g0x0 y o u2 u0;exact j0 Ki 8 ζ s l h.q.hr h.q.hs h.bi h.cz m n ut hk rv xmu y o u2 d u0;exact j0 Ki 9 ζ s l h.q.hs h.bi h.so h.cz m n ut cm hk rv xmu y j o u0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have n:=h.pay.pole.1
  have s:=h.q.hc
  have t:=h.q.hi
  have x:=h.q.hX
  have o:=h.q.hv.1
  have d:=h.q.he.1
  have u3:=h.q.ha
  have u4:=h.q.hL
  have u5:=h.pay.pos
  have u6:=high.w2
  have u9:=h.q.he.2
  have v4:=h.pay.floor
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
   ·exact FQ.f8 Yi 1 o h.q.hv.2 u3 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Yi 2 o h.q.hv.2 u3 h.b0 h.so hg hw j wax0
   ·exact j0 Ki 10 ζ s x o u3 h.b0 h.so h.cz u5 n av hg ie hw j wax0 wax1 wax2
   ·exact j0 Ki 11 ζ s u4 x d t o u3 h.b0 h.so h.cz u5 n av hg j wax0 wax1
   ·exact j0 Ki 12 ζ s d t o u3 h.b0 h.so h.cz u5 n av hg j wax0 wax1 wax2 wax3
   ·rcases step53 r 358 with u1|u1;rcases splitGap53 h.q.hp (by decide) 178 with l|l;exact FQ.f9 Ys 0 u9 o h.q.hv.2 u3 h.b0 h.so hg j wax0 l;exact FQ.f9 Ys 1 o u3 h.b0 h.so hg ie j wax0 u1 l;rcases h.vCases with l|⟨l,u7,v2,v0,v3,v1⟩;rcases splitGap53 h.q.hp (by decide) 179 with m|m;exact j0 Ki 13 ζ s u4 t h.b0 h.cz u5 un ut la j g0x0 wax0 wax1 wax2 u1 l m;exact q0 Ka 12 ζ s u4 d t h.b0 h.so h.cz u5 n ut g0x0 wax0 wax1 wax2 l m;rcases splitGap53 h.q.hp (by decide) 179 with m|m;exact FQ.f6 K10 1 u9 hg j wax0 u7 v0 m;exact j0 Ki 14 ζ s u4 t h.bi h.cz n v4 ie j g0x0 wax0 wax1 wax2 l u7 v1 m
   ·rcases h.mains60 high with ⟨u1,u0⟩|⟨u1,u0,u8,u2⟩|⟨u1,u0,u8,u2⟩|⟨u1,u0,u8,u2,v5⟩|⟨u1,u0,u8,u2,v5⟩;exact j0 Ki 15 ζ s x d t h.bi h.cz av ie lm j u6 g0x0 wax0 wax1 wax2 u1 u0;rcases splitGap53 h.q.hp (by decide) 170 with l|l;exact j0 Km 0 ζ s x u9 o u3 h.bi h.cz n ut lm u6 g0x0 wax0 wax1 wax2 u2 l;rcases h.vCases with m|⟨m,v6,v8,v9,y0,v7⟩;exact j0 Km 1 ζ s x d t h.bi h.cz n ut j g0x0 wax0 wax1 wax2 u0 u2 l m;exact j0 Km 2 ζ s x t h.bi h.cz n ie j g0x0 wax0 wax1 wax2 u2 l m v6 v7;rcases h.vCases with l|⟨l,u7,v2,v0,v3,v1⟩;rcases splitGap53 h.q.hp (by decide) 170 with m|m;exact FQ.f6 K10 2 u9 u3 hg lm u0 l m;exact j0 Km 3 ζ s x t h.bi h.cz n ut lm j g0x0 wax0 wax1 wax2 u0 u2 l m;exact FQ.f6 K10 3 u9 t u6 u8 l u7;exact j0 Km 4 ζ s x d o h.bi h.cz n ut ie lm j g0x0 wax0 wax1 wax2 u0 u2;exact j0 Km 4 ζ s x d o h.bi h.cz n ut ie lm j g0x0 wax0 wax1 wax2 u0 u2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact j0 Km 5 ζ s u4 x d t o h.bi h.cz n v4 ut av j u6 g0x0 wax0 y7
    ·exact j0 Km 6 ζ s u4 x d t o h.bi h.cz n v4 ut av j u6 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact j0 Km 7 ζ u4 x d t h.b0 h.so h.cz u5 n un av lm j u6 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact j0 Km 8 ζ u4 x d t h.b0 h.so h.cz u5 n un av lm j u6 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact j0 Km 9 ζ u4 x d t h.b0 h.so h.cz u5 n un av lm j u6 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x100

section ProofsLocalPay71PriceProofF12863x239
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x239

import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x236
set_option linter.all false
set_option Elab.async false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
private theorem XF {p : Prop} (h : False) : p := False.elim h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18 → w0
private def qA0:Int:=1054983481
private def qA1:Int:=30000000100
private def qA2:Int:=90000000300
private def qA3:Int:=30000000000
private def qA4:Int:=1608989591
private def qA5:Int:=1443237485
private def qA6:Int:=1838072189
private def qA7:Int:=3164950443
private def qA8:Int:=4609478866
private def qA9:Int:=2212549876
private def qB0:Int:=5514216567
private def qB1:Int:=368758310
private def qB2:Int:=4329712455
private def qB3:Int:=14339272906
private def qB4:Int:=990002256
private def qB5:Int:=4079558877
private def qB6:Int:=18670232468
private def qB7:Int:=178776621
private def qB8:Int:=4826968773
private def qB9:Int:=357350754
private def qC0:Int:=536329863
private def qC1:Int:=104678360
private def qC2:Int:=1359852959
private def qC3:Int:=1106274930
private def qC4:Int:=6637649628
private def qC5:Int:=1072052262
private def qC6:Int:=13828436598
private def qC7:Int:=4154545576
private def qC8:Int:=13353164954
private def qC9:Int:=4296910179
private def qD0:Int:=2970006768
private def qD1:Int:=36152936348
private def qD2:Int:=25795797500
private def qD3:Int:=6864882370
private def qD4:Int:=16187594172
private def qD5:Int:=32375179344
private def qD6:Int:=3432441185
private def qD7:Int:=1485003384
private def qD8:Int:=1980004912
private def qD9:Int:=314035080
private def qE0:Int:=85845454424
private def qE1:Int:=6914218299
private def qE3:Int:=3318824814
private def qE4:Int:=2970007368
private def qE5:Int:=5940014736
private def qE6:Int:=157017540
private def qE7:Int:=52339180
private def qE8:Int:=2304739433
private def qE9:Int:=1106274938
private def qF0:Int:=12890730537
private def qF1:Int:=-4154545576
private def qF2:Int:=7975263275
private def qF3:Int:=2860080965
private def qF4:Int:=16814347348
private def qF5:Int:=30291862101
private def qF6:Int:=536026131
private def qF7:Int:=553137465
private def qF8:Int:=462435617
private def qF9:Int:=119262817644
private def qG0:Int:=-11588471204
private def qG1:Int:=18076468174
private def qG2:Int:=495001128
private def qG3:Int:=178675377
private def qG4:Int:=184379155
private def qG5:Int:=23047394330
private def qG6:Int:=11062749380
private def qG7:Int:=43017818718
private def qG8:Int:=47474272645
private def qG9:Int:=16814344348
private def qH0:Int:=61704191082
private def qH1:Int:=69098056505
private def qH2:Int:=49518832259
private def qH3:Int:=-3148603356
private def qH4:Int:=10849450476
private def qH5:Int:=1786753770
private def qH6:Int:=4950011280
private def qH7:Int:=1843791550
private def qH8:Int:=1832384091
private def qH9:Int:=8593820358
private def qI0:Int:=2400235728
private def qI1:Int:=5753982857
private def qI2:Int:=3319926202
private def qI3:Int:=2874681677
private def qI4:Int:=3019832060
private def qI5:Int:=6475035269
private def qI6:Int:=2685884991
private def qI7:Int:=4977887904
private def qI8:Int:=-4717720816
private def qI9:Int:=90000000000
private def qJ0:Int:=17428913320
private def qJ1:Int:=73812405828
private def qJ2:Int:=990002456
private def qJ3:Int:=-36099145788
private def qJ4:Int:=6676582477
private def qJ5:Int:=26957388832
private def qJ6:Int:=-2060682263
private def qJ7:Int:=18788797458
private def qJ8:Int:=40436076648
private def qJ9:Int:=12514124751
private def qK0:Int:=15950526550
private def qK1:Int:=46948596264
private def qK2:Int:=42944096086
private def qK3:Int:=523391800
private def qK4:Int:=4717720816
private def qK5:Int:=6262932726
private def qK6:Int:=2316905267
private def qK7:Int:=6950715801
private def qK8:Int:=4633810534
private def qK9:Int:=2212549860
private def qL0:Int:=2507571151
private def qL1:Int:=4907483564
private def qL2:Int:=5338143696
private def qL3:Int:=9024786447
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay72PriceProofA6463x266gen71br14
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[⟨[X25,Xho,Xtf],[2,1,1]⟩,⟨[Xw,Xho,Xq9],[1,1,1]⟩,⟨[X1jo,X1k2,X1k3],[1,1,1]⟩]
private theorem Kc:FQ.allOk 2 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[⟨[Xw,X1yx,X438,X439,X43a],[16,1,4,4,6]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩]
private theorem Kh:FQ.allOk 6 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[⟨[Xw,X7,X1ek,X43b,X43c,X1el,X43d,X43e],[8,12,3,6,-1,6,5,4]⟩]
private theorem Ki:FQ.allOk 7 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[⟨[X1,X1y,X5,X1f,X3k,Xkd,Xnl,Xqa,Xou,X12j],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,Xkd,Xnl,Xqa,Xou,X12k],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[X1,X14q,Xe7,X43f,X43g,X43h,X43i,Xek,X35k,X43j],[40,13,8,40,-4,-1,20,-40,-24,8]⟩]
private theorem Kf:FQ.allOk 9 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[⟨[X1,X7,X5,X1dw,Xkd,Xnl,X17b,X43k,X2xh,X43l,Xli],[16,56,8,8,13,8,24,-4,-1,20,24]⟩]
private theorem Kj:FQ.allOk 10 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[⟨[Xi5,X3,X9,Xd,X6,Xe,Xj,X4,Xr,X6z,X1w,X20,Xm,X18,X1i,X2d,Xdn],[2,qA8,1066603638,6149155852,13623552388,715720518,qA9,qC1,2296275924,qB4,qK4,qB4,7329536364,qB9,qB1,10004632851,8024627939]⟩,⟨[Xi5,X3,X9,X5,Xd,X6,Xe,Xj,X4,Xk,X1z,Xm,X2e,X18,X1i,X52],[3,qE1,3958765865,6864884770,6864873370,qG1,qD6,qE3,qE6,19755614107,qD7,qC8,-2358860408,qF6,qF7,qE4]⟩,⟨[Xi5,X3,X5,Xd,Xg,Xe,Xj,X4,X2,X1z,Xl,X2e,X18,X1i,Xb,Xjp],[2,qA8,59078242604,22415607086,20953088752,qB3,qA9,qC1,qC9,qB4,qK5,-13623552388,qB9,qB1,qK6,qD1]⟩,⟨[Xi5,X3,Xg,X6,Xj,X4,X1e,X2,X1r,X1z,X2e,X18,X1i,Xb,Xj9,Xi],[2,qA8,350883120,qB3,qA9,qC1,6262926726,4296907179,6000,qB4,715720518,qB9,qB1,2316902267,qD3,qJ5]⟩,⟨[Xi5,X3,X1,X6,Xj,X4,X8,X1z,X2e,X18,X1i,Xp7,X1j,Xr4,Xo,X3z,X5c],[1,qE8,3000,7169636453,qE9,qE7,qJ2,qG2,-6507022111,qG3,qG4,qD6,13478694416,qD6,qC9,3131466363,10171790293]⟩,⟨[Xi5,X3,Xd,X6,Xe,Xj,X4,X8,Xk,X6z,X1z,Xm,X2e,X18,X1i,Xe8,Xmv],[9,20742654897,21296384750,53878522202,10648205875,9956474442,471052620,8910022104,20852143803,1052646960,4455010152,28183197267,14921602366,1608078393,1659412395,21296418950,10121885995]⟩,⟨[Xi5,X3,X9,Xd,X6,Xj,X4,X8,X2,X6z,X1z,Xf,X2e,X18,X1i,Xe8,Xmv],[8,18437915464,8770546298,33822253202,57357091624,8850199504,418713440,276500515,7643519133,6362747722,3960009024,33822277202,9225636194,1429403016,1475033240,33822283602,13729767940]⟩,⟨[Xi5,X3,X9,Xd,X6,Xe,Xj,X4,X8,Xk,X1z,Xm,X2e,X18,X1i,Xe8,Xmv],[3,qE1,526323480,6864873370,qG1,qD6,qE3,qE6,qE4,6950714601,qD7,9920722569,4506024362,qF6,qF7,6864884770,3432442385]⟩,⟨[Xi5,X3,X9,Xd,X6,Xj,X2,X6z,X1z,Xf,X2e,X18,X1i,Xb,Xe8,Xmv,Xwh],[8,18437915464,8665867938,41463773482,57357091624,8850199504,15651413673,1024151362,3960009024,32670815242,25241425274,1429403016,1475033240,7731394025,58212341482,20219826260,209356720]⟩,⟨[Xi5,X3,X9,Xd,X6,Xe,Xj,X2,X1z,Xf,X2e,X18,X1i,Xb,Xe8,Xmv,Xvk],[6,qC6,5663390718,31353867952,42471794680,546024038,qC4,qF0,qD0,23667101196,21849330272,qC5,qC3,qK7,45485469352,17247120776,qE6]⟩]
private theorem K8:FQ.allOk 16 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[⟨[Xi5,X3,X9,Xd,X6,Xe,X4,Xr,X6z,X1w,X20,Xlt,Xm,X18,X15p,Xoi,X2d,Xdn],[2,qA8,1066603638,6149155852,13623552388,715720518,qC1,2296275924,qB4,qK4,qB4,16,7329536364,qB9,qA9,qB1,10004632851,8024627939]⟩,⟨[Xi5,X3,X9,X5,Xd,X6,Xe,X4,Xk,X1z,Xlt,Xm,X2e,X18,X15p,Xoi,X52],[3,qE1,3958765865,6864884770,6864873370,qG1,qD6,qE6,19755614107,qD7,24,qC8,-2358860408,qF6,qE3,qF7,qE4]⟩,⟨[Xi5,X3,X5,Xd,Xg,Xe,X4,X2,X1z,Xlt,Xl,X2e,X18,X15p,Xoi,Xb,Xjp],[2,qA8,59078242604,22415607086,20953088752,qB3,qC1,qC9,qB4,16,qK5,-13623552388,qB9,qA9,qB1,qK6,qD1]⟩,⟨[Xi5,X3,Xg,X6,X4,X1e,X2,X1r,X1z,Xlt,X2e,X18,X15p,Xoi,Xb,Xj9,Xi],[2,qA8,350883120,qB3,qC1,6262926726,4296907179,6000,qB4,16,715720518,qB9,qA9,qB1,2316902267,qD3,qJ5]⟩,⟨[Xi5,X3,X1,X6,X4,X8,X1z,Xlt,X2e,X18,X15p,Xoi,Xp7,X1j,Xr4,Xo,X3z,X5c],[1,qE8,3000,7169636453,qE7,qJ2,qG2,8,-6507022111,qG3,qE9,qG4,qD6,13478694416,qD6,qC9,3131466363,10171790293]⟩,⟨[Xi5,X3,Xd,X6,Xe,X4,X8,Xk,X6z,X1z,Xlt,Xm,X2e,X18,X15p,Xoi,Xe8,Xmv],[9,20742654897,21296384750,53878522202,10648205875,471052620,8910022104,20852143803,1052646960,4455010152,72,28183197267,14921602366,1608078393,9956474442,1659412395,21296418950,10121885995]⟩,⟨[Xi5,X3,X9,Xd,X6,X4,X8,X2,X6z,X1z,Xlt,Xf,X2e,X18,X15p,Xoi,Xe8,Xmv],[8,18437915464,8770546298,33822253202,57357091624,418713440,276500515,7643519133,6362747722,3960009024,64,33822277202,9225636194,1429403016,8850199504,1475033240,33822283602,13729767940]⟩,⟨[Xi5,X3,X9,Xd,X6,Xe,X4,X8,Xk,X1z,Xlt,Xm,X2e,X18,X15p,Xoi,Xe8,Xmv],[3,qE1,526323480,6864873370,qG1,qD6,qE6,qE4,6950714601,qD7,24,9920722569,4506024362,qF6,qE3,qF7,6864884770,3432442385]⟩,⟨[Xi5,X3,X9,Xd,X6,X2,X6z,X1z,Xlt,Xf,X2e,X18,X15p,Xoi,Xb,Xe8,Xmv,Xwh],[8,18437915464,8665867938,41463773482,57357091624,15651413673,1024151362,3960009024,64,32670815242,25241425274,1429403016,8850199504,1475033240,7731394025,58212341482,20219826260,209356720]⟩,⟨[Xi5,X3,X9,Xd,X6,Xe,X2,X1z,Xlt,Xf,X2e,X18,X15p,Xoi,Xb,Xe8,Xmv,Xvk],[6,qC6,5663390718,31353867952,42471794680,546024038,qF0,qD0,48,23667101196,21849330272,qC5,qC4,qC3,qK7,45485469352,17247120776,qE6]⟩,⟨[Xi5,X3,Xn7,X5,Xd,X6,Xj,X4,X17,X2,X20,Xlt,Xf,Xi8,X16,Xw5,Xha,X43m],[2,qA8,qB9,168606670329,191632014067,qB3,qA9,qC1,qK8,qD8,qB4,8298726827,1966022547,5286912435,45887957101,-10131110821,qB1,qC9]⟩,⟨[Xi5,X3,Xn7,X9,Xd,X6,Xj,Xk,X6z,X1z,Xlt,Xm,Xf,X16,Xw5,Xha,X2d,Xsz],[2,qA8,qB9,904668605,13145577970,qB3,qA9,3063635934,qK3,qB4,751690069,4520248646,2123960885,11021623085,-2584074063,qB1,95794432,qC1]⟩,⟨[Xi5,X3,Xn7,X9,Xd,X6,Xj,X377,X8,Xk,Xr,X20,Xlt,Xm,Xw5,Xha,X43n,Xp7],[12,27656873196,2144104524,8751407792,64140472044,86035637436,13275299256,44670333084,11880029472,46040938800,7039419852,5940013536,13760680369,45282220548,-24754984333,qK9,209356720,53750697420]⟩,⟨[Xi5,X3,Xn7,X9,X5,Xd,Xg,X6,Xj,X2,X1z,X20,Xlt,Xf,Xw5,Xha,Xb,X43o],[2,qA8,qB9,4003996344,2116199438,10109905530,5567032246,qB3,qA9,qC9,466610456,qK3,228298269,10005233170,qJ6,qB1,qK6,qE7]⟩,⟨[Xi5,X3,Xn7,X9,Xd,Xg,X6,Xj,X377,X8,X2,X20,Xlt,Xm,Xf,Xw5,Xha,X378],[2,qA8,qB9,3179201853,8596511474,5231480449,qB3,qA9,580173144,1045434642,934570270,qB4,228298269,3362339909,5818098770,qJ6,qB1,qE7]⟩,⟨[Xi5,X3,Xn7,X9,Xd,Xg,X6,Xj,X2,X1z,Xlt,Xf,X16,Xw5,Xha,Xb,Xmv,X43p],[2,qA8,qB9,2160808925,10633297330,4781944546,qB3,qA9,qC9,qB4,228298269,8162045751,273012019,qJ6,qB1,qK6,785087700,qE7]⟩]
private theorem K2:FQ.allOk 17 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[⟨[Xi5,X3,Xn7,X9,X5,Xd,Xg,X6,Xj,X2,X20,Xlt,Xf,Xw5,Xha,Xb,Xwh,X379],[70,161331760310,12507276390,184078717920,4075411930,335182275310,232174965090,501874551710,77439245660,150391856265,34650078960,7990439415,322186533590,-72123879205,12906540850,81091684345,233305228,1598566072]⟩,⟨[Xi5,X3,Xn7,X9,Xd,Xg,X6,Xj,X2,X20,Xlt,Xm,Xf,Xw5,Xha,Xb,X43q,X43r],[10,qG5,qH5,20987973905,45883423090,30508700825,71696364530,qG6,11925015650,qH6,1141491345,9559535245,34892225290,-10303411315,qH7,2024991090,116652614,145043286]⟩,⟨[Xi5,X3,Xn7,X9,Xd,Xg,X6,Xj,X2,X20,Xlt,Xm,Xf,Xw5,Xha,Xb,Xwh,X37a],[110,253521337630,19654291470,224405470295,517580340790,329226164195,788660009830,121690243180,150469202350,54450124080,12556404795,85860857495,396677164990,-113337524465,20281707050,41568932190,1280088828,1598566072]⟩,⟨[Xi5,X3,Xn7,X9,Xd,Xg,X6,Xj,X2,X20,Xlt,Xm,Xf,Xw5,Xha,Xb,Xwh,X37b],[110,253521337630,19654291470,216412639935,525573171150,333222579375,788660009830,121690243180,154465617530,54450124080,12556404795,81864442315,396677164990,-113337524465,20281707050,45565347370,480805792,399641518]⟩,⟨[Xi5,X3,Xn7,X9,Xd,Xg,X6,Xj,X2,X20,Xlt,Xm,Xf,Xw5,Xha,Xb,Xwh,X37c],[230,530090069590,41095336710,447412809635,1096745858670,710180607935,1649016384190,254443235740,336416051350,113850259440,26254300935,157728619235,843948309270,-236978460245,42407205650,108715486470,1223307484,399641518]⟩,⟨[Xi5,X3,Xn7,X9,X5,Xd,Xg,X6,Xj,X2,X20,Xlt,Xf,Xw5,Xha,Xb,Xvk,X379],[30,69142182990,5360261310,78474262630,3746364210,144649426110,99836849650,215089093590,33188248140,64453652685,14850033840,3424474035,138413236150,-30910233945,5531374650,34753579005,116652614,668435086]⟩,⟨[Xi5,X3,Xn7,X9,Xd,Xg,X6,Xj,X2,X20,Xlt,Xm,Xf,Xw5,Xha,Xb,Xvk,X37a],[50,115236971650,8933768850,96474830195,241082376850,158376134825,358481822650,55313746900,77122970350,24750056400,5707456725,30299784125,186126387850,-51517056575,9218957750,27622847550,640044414,668435086]⟩,⟨[Xi5,X3,Xn7,X9,Xd,Xg,X6,Xj,X2,X20,Xlt,Xm,Xf,Xw5,Xha,Xb,Xvk,X37b],[10,qG5,qH5,19259785245,48216475370,30971611085,71696364530,qG6,14720978190,qH6,1141491345,6763572705,36521661690,-10303411315,qH7,4820953630,50611136,35180794]⟩,⟨[Xi5,X3,Xn7,X9,Xd,X6,Xj,X8,Xk,X20,Xlt,Xm,Xf,X16,Xw5,Xha,Xvk,X37c],[200,460947886600,35735075400,379214969920,964329507400,1433927290600,221254987600,198000491200,650025315800,99000225600,22829826900,754703675800,111001012100,633504539300,-206068226300,36875831000,1223307484,334217543]⟩,⟨[Xi5,X3,Xn7,X9,X5,Xd,Xg,X6,X2,X1z,X1cp,Xlt,Xm,Xf,Xw5,X15p,Xoi],[6,qC6,qC5,18177617133,36161140636,43100476510,3469679337,qG7,3427734096,qD0,qC1,4586602775,10091066601,26875348710,-5658654989,qC4,qC3]⟩,⟨[Xi5,X3,Xn7,X9,Xd,X6,Xj,X8,Xk,X1z,X1cp,Xlt,Xm,Xf,X16,X2fe,Xoi],[6,qC6,qC5,97046815,43100476510,qG7,qC4,3427734096,83890482,qD0,qC1,3607608136,13560745938,5325099055,21550249655,5658654989,qC3]⟩,⟨[Xi5,X3,Xn7,X9,Xd,X6,Xe,Xj,X4,X1z,Xlt,X19y,Xha,Xi,Xuw,Xo,X52],[6,qC6,qC5,7917531730,13729746740,qD1,qD3,qC4,qD9,qD0,291,5497152273,qC3,39682890276,26706329908,13901431602,qE5]⟩,⟨[Xi5,X3,Xn7,X9,X5,Xd,Xe,Xj,X4,X8,X1z,Xlt,X19y,Xha,Xuw,Xo,Xjp],[2,qA8,qB9,14690156026,59078242604,28678539812,qB3,qA9,qC1,qD8,qB4,97,qH8,qB1,20953088752,qH9,qD1]⟩,⟨[Xi5,X3,Xn7,X9,X6,Xj,X4,X8,X1z,Xlt,X2i,X19y,Xha,Xi,Xuw,Xo,Xj9],[2,qA8,qB9,350877120,qB3,qA9,qC1,qD8,qB4,97,6000,qH8,qB1,qJ5,6613809846,qH9,qD3]⟩,⟨[Xi5,X3,Xn7,Xc,X6,Xe,Xj,X4,X8,X20,Xlt,Xl,X19y,Xha,Xi,Xo,Xe8,Xmv],[3,qE1,qF6,3519527975,18571469302,2937440057,qE3,qE6,qE4,qD7,3957042794,5874871114,6705618785,qF7,22811451906,qF0,30171337804,15828170594]⟩,⟨[Xi5,X3,Xn7,X6,Xe,Xj,X4,X8,X20,Xlt,Xl,X19y,Xha,Xi,Xo,Xe8,Xmv,X378],[322,742126097426,57533471394,1969874185248,338748752618,356220530036,2775104060,318780790832,159390363216,430588473181,973136889136,725602296215,59370087910,2012007702344,1383605077638,3496488975796,1722353830256,7039055950]⟩]
private theorem K1:FQ.allOk 17 C7=true:=by decide +kernel
@[reducible] private noncomputable def C8:List FQ.C:=[⟨[Xi5,X3,Xn7,Xd,X6,Xe,Xj,X8,X20,Xlt,Xl,X19y,Xha,Xi,Xo,Xe8,Xmv,Xwh],[1,qE8,qG3,405722605,6016025834,1153610619,qE9,qJ2,qG2,1493478198,3000618413,2409670195,qG4,5457910922,qC9,11452824068,4927128998,26169590]⟩,⟨[Xi5,X3,Xn7,Xd,X6,Xe,Xj,X8,X20,Xlt,Xl,X19y,Xha,Xi,Xo,Xe8,Xmv,Xvk],[3,qE1,qF6,1740559615,17786381602,3722527757,qE3,qE4,qD7,4545858569,9001855239,7294434560,qF7,14803557366,qF0,34096776304,15043082894,78508770]⟩,⟨[Xi5,X3,Xn7,Xd,X6,Xj,X1w,X20,Xlt,Xl,X19y,Xha,Xi,Xuw,X41,X2d,Xli,X80],[2,qA8,qB9,6901724410,qB3,qA9,13145583970,qB4,97,1219292280,qH8,qB1,18836372142,4520248646,5598547212,1561291472,1513394056,qC1]⟩,⟨[Xi5,X3,Xn7,X1,X6,Xj,X4,X8,X1z,Xlt,X19y,Xha,X1j,Xel,Xo,X3z,X2o],[2,qA8,qB9,6000,qB3,qA9,qC1,qD8,qB4,97,qH8,qB1,qJ5,6739349108,qH9,qK5,qC8]⟩,⟨[Xi5,X3,Xn7,X9,X1,X6,Xj,X4,X8,X1z,Xlt,X19y,Xha,X1j,Xo,X65,X1sq],[2,qA8,qB9,7215765490,6000,qB3,qA9,qC1,qD8,qB4,97,qH8,qB1,qJ5,qH9,qD3,13478698216]⟩,⟨[Xi5,X3,Xn7,Xd,X6,X4,X2,Xr,X6z,X1w,X20,Xlt,Xl,X4i,X2i,X19y,X15p,Xoi],[2,qA8,qB9,7215759490,qB3,qC1,qD8,695512384,qB4,968291382,qB4,1475033353,qK5,5896590988,6613815846,qH8,qA9,qB1]⟩,⟨[Xi5,X3,Xn7,Xd,X6,Xj,X4,X2,Xr,X6z,X1w,X20,Xlt,Xl,X4i,X2i,X43s,X43t],[2,qA8,qB9,7215759490,qB3,qA9,qC1,qD8,695512384,qB4,968291382,qB4,1094867568,qK5,5896590988,6613815846,qH8,qB1]⟩]
private theorem Kb:FQ.allOk 17 C8=true:=by decide +kernel
@[reducible] private noncomputable def C9:List FQ.C:=[⟨[Xio,X3,X10m,Xc,X1,Xd,X6,Xe,X18,X4,X8,X2,X1w,X1z,Xlg,Xzf,X37d,X1oi],[2,qA8,qB9,6262932486,10615814544,24094506760,13623552388,715720518,qA9,qC1,41955141,1938049771,qK4,qB4,5128394860,7698295474,qB1,7329536364]⟩,⟨[Xio,X3,X10m,Xc,X5,Xd,X0,X6,Xe,X18,X4,X8,X6z,X1z,Xlg,Xzf,Xb3,X37d,X37e],[5,11523697165,893376885,15657331215,798771643,20343565586,6191647989,25676391972,10171790293,5531374690,261695900,4950012280,7161516965,2475005640,2879635238,9304386773,1242668989,921895775,qC8]⟩,⟨[Xio,X3,X10m,Xc,Xd,X6,Xe,X18,X4,X2,Xr,X6z,X1z,X20,Xlg,Xzf,Xmo,X11s,X1oi],[6,qC6,qC5,qJ7,qJ8,qD1,qD3,qC4,qD9,qE5,qJ9,qF8,qL0,qF8,24820626212,32530328054,1179430204,qC3,26706329908]⟩,⟨[Xio,X3,X10m,Xc,X5,Xd,X6,Xe,X18,X4,X8,Xk,X6z,X1z,Xlg,Xzf,X43u,X11s,X37e],[5,11523697165,893376885,15657331215,6990419632,20343565586,25676391972,10171790293,5531374690,261695900,4950012280,18574943967,qC8,2475005640,1636966249,9304386773,1242668989,921895775,qC8]⟩,⟨[Xio,X1,Xd,X6,Xe,X18,X4,X2,Xr,X6z,X20,X19z,Xlg,Xh,X1oj,X37f,X37g,X1i,X11s],[3,15860736105,22293790832,qG1,qD6,qE3,qE6,qE4,2495705649,qD7,qD7,qE1,772604487,431818643,3526947582,9826217372,-589715102,qF6,qF7]⟩,⟨[Xio,X10m,Xc,X1,Xd,X6,X18,X8j,X2,Xr,X6z,X20,X19z,Xlg,X1oj,X37f,X4r,X43v,X11s],[2,qB9,2314450108,21267916370,24512939530,qB3,qA9,qC1,qD8,1349768686,1094680616,qB4,qA8,1904366087,2351298388,3843804018,8121022690,1746647183,qB1]⟩,⟨[Xio,X3,Xg,X6k,X6,X18,X4,X8,X1w,X1z,Xlg,Xh,Xzg,X1wc,X1wd,Xi,Xo,X2h],[2,qA8,6971676105,357860259,qB3,qA9,qC1,qD8,qK4,qB4,412,6864876370,6960777254,qB9,qB1,20092512462,3876099542,13127808856]⟩,⟨[Xio,X3,X6,Xe,X18,X4,X8,X1e,X1z,Xlg,Xv,Xzg,X1wc,X1wd,Xi,Xo,X1bl,X32],[1,qE8,7169634953,1500,qE9,qE7,qJ2,6739346108,qG2,206,-3074577926,3480388627,qG3,qG4,13478688416,qC9,3432436685,3607879865]⟩,⟨[Xio,X3,Xc,X5,Xd,X6,Xe,X18,X4,X8,X1z,Xlg,Xv,Xzg,X1wc,X1wd,Xo,X1vk],[1,qE8,3131466243,6739349908,6739346108,3799961899,3369674554,qE9,qE7,qJ2,qG2,206,3664768182,3480388627,qG3,qG4,qC9,qJ4]⟩,⟨[Xio,X3,Xc,Xd,X6,X18,X1w,X30,X20,Xlg,Xv,Xzg,X1wc,X1wd,Xi,X41,X2d,Xli,X80],[1,qE8,2869770343,6320632668,7169636453,qE9,6572791985,2260124323,qG2,206,1404643859,3480388627,qG3,qG4,7158061748,7319522252,780645736,756697028,qE7]⟩,⟨[Xio,X3,Xd,X6,Xe,X18,X4,X8,X1z,Xlg,Xh,Xv,Xzg,X1wc,X1wd,X1j,Xo,X9y],[3,qE1,2906107145,qG1,qD6,qE3,qE6,qE4,qD7,618,3958766225,-2358860408,10441165881,qF6,qF7,19841445138,qF0,qC8]⟩,⟨[Xio,X3,Xc,X5,Xd,Xe,X18,X4,X2,X6z,X1z,Xlg,Xzf,X9a,X7k,X1p,X37g,X1i,X11s],[9,20742654897,1387373593,112027871955,75461783966,10935082889,9956474442,471052620,8910022104,qK7,4455010152,2317813461,36169579147,26795822594,48554207389,-33746538395,11947645658,1608078393,1659412395]⟩,⟨[Xio,X3,X10m,Xc,Xd,X6,Xe,X18,X4,X8,X2,X6z,X1z,Xlg,Xzf,X9a,X1p,X43w,X2h6],[10,qG5,qH5,17333823166,40687131172,37371944680,6362741322,qG6,qK3,7503709631,2396314929,12725490644,qH6,9366005842,18608773546,13980839264,-26706329908,2485337978,qH7]⟩,⟨[Xio,X3,Xc,X1,Xd,X6,Xe,X18,X4,X2,X6z,X1z,Xlg,Xzf,X9a,X1p,X1t2,X1i,X43x],[15,34571091495,18497025118,7503709631,68534406389,48554207389,2040402352,16594124070,785087700,14850036840,11584526335,7425016920,21298194426,27913160319,28474968527,-40059494862,3728006967,2680130655,2765687325]⟩,⟨[Xio,X3,X10m,Xc,X5,Xd,X0,X18,X4,X8,X1z,Xlg,Xzf,X9a,X1p,X1we,X1mb,Xo,X43y],[12,27656873196,2144104524,25568979556,96362543316,86035601436,44846343216,13275299256,628070160,11880029472,5940013536,3950216479,71945253628,qG7,-87864161934,12285166581,qK9,51562922148,31009203358]⟩,⟨[Xio,X3,X10m,Xc,Xd,X6,Xe,X18,X4,X8,X1z,X9a,Xzg,X1we,X1mb,X43z,Xi,Xo,X440],[23,53009006959,4109533671,29208460767,54492947538,134861752598,24453130717,25444323574,1203801140,22770056488,11385025944,2793377552,11178678089,-4753930578,4240720565,2793377552,146530990954,98828934117,34435130166]⟩]
private theorem K4:FQ.allOk 18 C9=true:=by decide +kernel
@[reducible] private noncomputable def Ca:List FQ.C:=[⟨[Xio,X3,X10m,Xc,X1,Xd,X6,Xe,X18,X4,X2,Xr,X20,X1p,Xzg,X1we,X1mb,X441,X442],[12,27656873196,2144104524,100890277292,63442944420,86942428876,74285877208,11749760228,13275299256,628070160,11880029472,27802863204,5940013536,-25716327652,-9667991780,4565222633,qK9,31656341188,19727325629]⟩,⟨[Xio,X3,X10m,Xc,Xd,X6,X18,X4,X8,X2,X6z,X1z,Xzf,X9a,X1p,X1we,X1mb,X37h,X443],[16,36875830928,2858806032,18402096460,67644506404,47069628844,17700399008,837426880,553001030,15287038266,12725495444,7920018048,33167499712,33822277202,-46547772646,4612814897,2950066480,1344486235,2120913774]⟩,⟨[Xio,X3,X10m,Xc,X1,Xd,X6,Xe,X18,X4,X8,X2,X6z,X1z,Xzf,X1p,X1we,X1mb,X444],[2,qA8,qB9,4847438914,4847497436,11286331384,11119852932,3219419974,qA9,qC1,1873161061,106843851,2793377552,qB4,1456964994,-2793377552,72419524,qB1,1415493572]⟩,⟨[Xio,X3,Xc,Xd,X6,X18,Xr,X6z,X20,Xlg,X64,X1p,Xu,Xzg,X1is,X1i,X11s,X2d,Xsz],[18,41485309794,16990427834,127099634098,129053456154,19912948884,693394206,22409978872,8910020304,5228043432,34665438340,95206882652,23103373078,114399007230,-23256666567,3216156786,3318824790,862149888,942105240]⟩,⟨[Xio,X3,X6,X18,X2,X1z,Xlg,Xh,X1p,Xzg,X1is,X1i,X11s,Xb,Xkc,Xll,Xp8,X445,Xi],[4,9218957732,28678545812,4425099752,qH9,1980004512,6986972450,15973038320,-302719761,13316114986,-4121364526,714701508,737516620,qK8,2646778170,5788279600,qC1,9784561131,32153459744]⟩,⟨[Xio,X3,Xc,Xd,X6,X18,X8,X1z,X20,Xlg,X1p,Xu,Xzg,X1is,X1i,X11s,Xp8,X1j,Xo],[2,qA8,6262932486,9677288822,qB3,qA9,qD8,33993748,956008508,231965848,1479400308,7479049262,9919577870,qJ6,qB9,qB1,qE7,-12636097038,qH9]⟩,⟨[Xio,X3,X5,Xd,X6,X18,X2,X1z,Xh,X1p,Xzg,X1is,X1i,X11s,Xb,Xll,Xp8,X37h,X446],[10,qG5,790724005312,453257427732,71696364530,qG6,21484550895,qH6,304397460350,268318631700,571441149670,-108149022625,qH5,qH7,11584526335,167856061390,10046257031,66390236780,19569122262]⟩,⟨[Xio,X3,Xc,X5,Xd,X6,X18,X2,X1z,X1p,Xu,Xzg,X1is,X1i,X11s,Xb,Xll,X447,X448],[6,qC6,18286664410,20343585386,20594629110,qG7,qC4,qF0,qD0,251066524,20092514062,21384464810,-4611871389,qC5,qC3,qK7,251066524,qD9,350886056]⟩,⟨[Xio,X3,Xc,X5,Xd,X6,X18,X2,X1z,X1p,Xu,Xzg,X1is,X1i,X11s,Xb,Xll,Xp8,X449],[2,qA8,4350915470,10724080022,10633297330,qB3,qA9,qC9,qB4,1479400308,6523040754,9919577870,qJ6,qB9,qB1,qK6,956008508,qE7,231965848]⟩,⟨[Xio,X3,Xc,X0,X6,X18,X2,X1z,Xlg,X64,X1p,Xzg,X1is,X1i,X11s,Xb,X34,X10w,Xi],[4,9218957732,46867431469,4520248646,28678545812,4425099752,qH9,1980004512,463931696,8525832862,20010466340,19839155740,-4121364526,714701508,737516620,qK8,12893421653,qC1,68901766517]⟩,⟨[Xio,X3,X5,Xd,X6,X18,X2,X20,Xlg,Xh,X64,X1p,Xzg,X1is,X1i,X11s,Xb,X13x,Xqp],[6,qC6,5901342474,43633529524,qG7,qC4,qF0,qD0,1742681144,43139979446,26726263430,62077862184,38133002410,-7752222189,qC5,qC3,qK7,22641110274,qD9]⟩,⟨[Xio,X3,X10m,Xc,X5,Xd,X6,X18,X8j,X2,X6z,X1z,Xlg,X64,X1p,Xu,Xzg,X44a,X11s],[6,qC6,qC5,12229066640,1962582282,38417913004,qG7,qC4,qD9,qE5,qK8,qD0,4235716671,6245695738,14417311760,9945756310,24734172330,5239941549,qC3]⟩,⟨[Xio,X3,X10m,Xc,X5,Xd,X6,X18,X8j,X2,X6z,X1z,Xlg,X64,X1p,Xu,Xzg,X11s,X44b],[6,qC6,qC5,12229066640,1962582282,38417913004,qG7,qC4,qD9,qE5,qK8,qD0,9475658220,6245695738,14417311760,9945756310,24734172330,qC3,5239941549]⟩,⟨[Xio,X10m,Xc,Xd,X6,Xe,X18,X4,X2,X6z,X1z,Xlg,X64,X9a,X1p,Xu,X44c,Xke,X2h7],[21,3752182917,35856265356,83942233535,90353471286,4357305219,23231773698,1099122780,20790051576,16218336869,10395023688,100044302435,1978731243,27925794504,-38207937644,13439903360,-59642167186,-48399528093,3871962255]⟩,⟨[Xio,X10m,Xc,Xd,X6,Xe,X18,X4,X2,X6z,X1z,X19z,Xlg,X64,X9a,X1p,Xu,X1rg,X2h7],[21,3752182917,35856265356,83942233535,90353471286,4357305219,23231773698,1099122780,20790051576,16218336869,10395023688,48399528093,111286941528,1978731243,27925794504,-38207937644,13439903360,-59642167186,3871962255]⟩,⟨[Xio,X10m,Xc,Xd,X6,Xe,X18,X4,X2,X6z,X1z,Xlg,X64,X9a,X1p,Xu,X37i,X37j,X2h7],[21,3752182917,35856265356,83942233535,90353471286,4357305219,23231773698,1099122780,20790051576,16218336869,10395023688,219328636807,1978731243,27925794504,-38207937644,13439903360,11242639093,48399528093,3871962255]⟩]
private theorem K3:FQ.allOk 18 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[⟨[Xio,X3,Xc,X5,Xd,X0,X6,Xe,X18,X4,X8,X6z,X1z,Xlg,Xzf,Xv,X1rh,X1k7,X1mb,X26e],[10,qG5,31314662430,1597543286,40687131172,12383295978,51352783944,20343580586,qG6,qK3,9900024560,14323033930,qH6,8244607969,18608773546,9941351912,qH5,4889828707,qH7,qJ4]⟩,⟨[Xio,X3,Xc,Xd,X6,Xe,X18,X4,X2,Xr,X6z,X1z,X20,Xlg,Xzf,Xv,X1rh,X1k7,X1mb,X26f],[6,qC6,qJ7,qJ8,qD1,qD3,qC4,qD9,qE5,qJ9,qF8,qL0,qF8,16964613240,32530328054,qI8,qC5,12281112692,qC3,qC8]⟩,⟨[Xio,X3,Xc,X5,Xd,X0,X6,Xe,X18,X4,X8,X6z,X1z,Xlg,Xzf,Xv,X1k8,X255,X2h6,X26e],[10,qG5,31314662430,1597543286,40687131172,12383295978,51352783944,20343580586,qG6,qK3,9900024560,14323033930,qH6,8829116132,18608773546,9941351912,qJ4,qH5,qH7,qJ4]⟩,⟨[Xio,X3,Xc,Xd,X6,Xe,X18,X4,X2,Xr,X6z,X1z,X20,Xlg,Xzf,Xv,X1k8,X255,X2h6,X26f],[6,qC6,qJ7,qJ8,qD1,qD3,qC4,qD9,qE5,qJ9,qF8,qL0,qF8,7968102670,32530328054,qI8,qC8,qC5,qC3,qC8]⟩,⟨[Xio,X3,Xc,X5,Xd,X0,X6,Xe,X18,X4,X8,X6z,X1z,Xlg,Xzf,Xv,X1rh,X1k9,X37k,X26e],[10,qG5,31314662430,1597543286,40687131172,12383295978,51352783944,20343580586,qG6,qK3,9900024560,14323033930,qH6,15059074505,18608773546,9941351912,qH5,4889828707,qH7,qJ4]⟩,⟨[Xio,X3,Xc,Xd,X6,Xe,X18,X4,X2,Xr,X6z,X1z,X20,Xlg,Xzf,Xv,X1rh,X1k9,X37k,X26f],[6,qC6,qJ7,qJ8,qD1,qD3,qC4,qD9,qE5,qJ9,qF8,qL0,qF8,2358862226,32530328054,qI8,qC5,12281112692,qC3,qC8]⟩,⟨[Xio,Xc,Xd,X6,Xe,X18,X4,X8,X1e,Xk,X6z,X1z,X19z,Xlg,Xv,X3o,X1rh,X1ft,X1ey,X26e],[3,7056823718,11244342866,15886733426,5622175933,qE3,qE6,qE4,2337575011,6816882195,6569204244,qD7,qE1,9560127522,2020609088,66916203,qF6,9611460906,qF7,1642301061]⟩,⟨[Xio,Xc,Xd,X6,Xe,X18,X4,X2,Xr,X6z,X1z,X20,X19z,Xlg,Xv,X1rh,X1ft,X1ey,X26f,X44d],[6,qJ7,qJ8,qD1,qD3,qC4,qD9,qE5,qJ9,qF8,qL0,qF8,qC6,2912000900,qI8,qC5,6084513324,qC3,qC8,10068562832]⟩,⟨[Xio,Xc,Xd,X6,Xe,X18,X4,X1e,X2,X6z,X1r,X20,Xlg,Xv,X3o,X1ft,X1ey,X1mc,X1md,Xke],[6,7943203655,18721158038,qD1,qD3,qC4,qD9,5854182505,qE5,qD0,4991411298,qD0,7743926928,qI8,15860736105,6084513324,qC3,qC5,qK9,-13828436598]⟩,⟨[Xio,Xg,X6k,X6,X18,X4,X8,X1w,X1z,X19z,Xlg,Xh,X1ey,X1mc,X1md,X1rg,Xi,Xo,X2h],[2,6971676105,357860259,qB3,qA9,qC1,qD8,qK4,qB4,qA8,1218,6864876370,qB1,qB9,737516620,-2028171108,20092512462,3876099542,13127808856]⟩,⟨[Xio,X6,Xe,X18,X4,X8,X1e,X1z,X19z,Xlg,Xv,X1ey,X1mc,X1md,X1rg,Xi,Xo,X1bl,X32],[1,7169634953,1500,qE9,qE7,qJ2,6739346108,qG2,qE8,609,-3074577926,qG4,qG3,qB1,-1014085554,13478688416,qC9,3432436685,3607879865]⟩,⟨[Xio,Xc,X5,Xd,X6,Xe,X18,X4,X8,X1z,X19z,Xlg,Xv,X1ey,X1mc,X1md,X1rg,Xo,X1vk],[1,3131466243,6739349908,6739346108,3799961899,3369674554,qE9,qE7,qJ2,qG2,qE8,609,3664768182,qG4,qG3,qB1,-1014085554,qC9,qJ4]⟩,⟨[Xio,Xc,Xd,X6,X18,X1w,X30,X20,X19z,Xlg,Xv,X1ey,X1mc,X1md,X1rg,Xi,X41,X2d,Xli,X80],[1,2869770343,6320632668,7169636453,qE9,6572791985,2260124323,qG2,qE8,609,1404643859,qG4,qG3,qB1,-1014085554,7158061748,7319522252,780645736,756697028,qE7]⟩,⟨[Xio,Xd,X6,Xe,X18,X4,X8,X1z,X19z,Xlg,Xh,Xv,X1ey,X1mc,X1md,X1rg,X1j,Xo,X9y],[3,2906107145,qG1,qD6,qE3,qE6,qE4,qD7,qE1,1827,3958766225,-2358860408,qF7,qF6,qC3,-3042256662,19841445138,qF0,qC8]⟩,⟨[Xio,Xc,Xd,X6,Xe,X18,X4,X1e,X2,X6z,X1r,X20,X19z,Xlg,Xv,X3o,X1ey,X1mc,X1md,X37j],[6,7943203655,18721158038,qD1,qD3,qC4,qD9,5854182505,qE5,qD0,4991411298,qD0,7743923274,12169030302,qI8,15860736105,qC3,qC5,qK9,6084513324]⟩]
private theorem K7:FQ.allOk 19 Cb=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofA6463x266gen71br14 {P:ℤ} (hp0:64≤P):Rules53 .a P ⟨7169639453,3000,-13478694416,3074580926,3664768182,-3131466363,-357860259,495001128,2304739433,120,52339180,200,-3480388627,1106274938,178675377,0,184379155⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have x:=h.q.hv.2
  have y:=h.q.he.1
  have o:=h.q.hL
  have u0:=h.pay.pos
  have u3:=h.pay.pole.1
  have u6:=h.q.hr
  have v3:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,n,u4,u1⟩|⟨j,n,u4,u1,v0⟩|⟨j,n⟩|⟨j,n,u4⟩|⟨j,n⟩|⟨j,n,u4⟩|⟨j,n,u4⟩|⟨j,n⟩
  ·rcases h.zeros60 with ⟨t,d⟩|⟨t,d⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩
   ·rcases splitGap53 h.modT (by decide) 0 with s|s;exact FQ.f16 K8 0 ζ m y x h.bi h.so h.cz u0 uv av uk ay ezr n u1 t s;exact FQ.f16 K8 1 ζ m y v3 x h.bi h.so h.cz u0 un yn ezr j n u1 s
   ·rcases step53 k (-1) with s|s
    ·exact FQ.f16 K8 2 ζ m v3 x u6 h.so h.cz u0 ut yn ez j n u1 t s
    ·rcases h.vCases with l|⟨l,v1,v8,y0,y1,v9⟩
     ·exact FQ.f16 K8 3 ζ m u6 h.bi h.cz u0 re ut ue yn j n u1 t s l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      exact FQ.f16 K8 4 ζ m h.q.hi h.bi h.cz u0 u3 yn j n u1 d l v1 v9 ve vr
   ·exact FQ.f16 K8 5 ζ m x h.bi h.so h.cz u0 u3 un av yn ezr j n u1 d u2
   ·exact FQ.f16 K8 6 ζ m y x h.bi h.cz u0 u3 ut av yn erz j n u1 d u2
   ·exact FQ.f16 K8 7 ζ m y x h.bi h.so h.cz u0 u3 un yn ezr j n u1 d u2
   ·exact FQ.f16 K8 8 ζ m y x h.bi h.cz ut av yn erz j n u1 t d u2 u5
   ·exact FQ.f16 K8 9 ζ m y x h.bi h.so h.cz ut yn erz j n u1 t d u2 u5
  ·rcases h.zeros60 with ⟨t,d⟩|⟨t,d⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩
   ·rcases splitGap53 h.modT (by decide) 0 with s|s;exact q0 K2 0 ζ m y x h.bi h.so u0 uv av uk ay hmin ezr n u1 v0 t s;exact q0 K2 1 ζ m y v3 x h.bi h.so u0 un yn hmin ezr j n u1 v0 s
   ·rcases step53 k (-1) with s|s
    ·exact q0 K2 2 ζ m v3 x u6 h.so u0 ut yn hmin ez j n u1 v0 t s
    ·rcases h.vCases with l|⟨l,v1,v8,y0,y1,v9⟩
     ·exact q0 K2 3 ζ m u6 h.bi u0 re ut ue yn hmin j n u1 v0 t s l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      exact q0 K2 4 ζ m h.q.hi h.bi u0 u3 yn hmin j n u1 v0 d l v1 v9 ve vr
   ·exact q0 K2 5 ζ m x h.bi h.so u0 u3 un av yn hmin ezr j n u1 v0 d u2
   ·exact q0 K2 6 ζ m y x h.bi u0 u3 ut av yn hmin erz j n u1 v0 d u2
   ·exact q0 K2 7 ζ m y x h.bi h.so u0 u3 un yn hmin ezr j n u1 v0 d u2
   ·exact q0 K2 8 ζ m y x h.bi ut av yn hmin erz j n u1 v0 t d u2 u5
   ·exact q0 K2 9 ζ m y x h.bi h.so ut yn hmin erz j n u1 v0 t d u2 u5
  ·rcases h.noGPay with t|⟨t,d⟩|t;exact q0 K2 10 ζ m o v3 x h.bi h.cz u0 um ut ay hmin erz az hz.hw j n t;exact q0 K2 11 ζ m o y x h.bi h.cz un av yn hmin ezr erz hz.hw j n t d;rcases h.zeros60 with ⟨s,u9⟩|⟨s,u9⟩|⟨s,u9,v7,u7⟩|⟨s,u9,v7,u7⟩|⟨s,u9,v7,u7⟩|⟨s,u9,v7,u7⟩|⟨s,u9,v7,u7⟩;exact q0 K2 11 ζ m o y x h.bi h.cz un av yn hmin ezr erz hz.hw j n s u9;exact q0 K2 12 ζ m o y x h.bi h.cz h.limit u3 un uv ay hmin ezr j n t u9;exact q0 K2 13 ζ m o y v3 x u6 h.bi h.cz ut yn ay hmin erz j n s u7;exact q0 K2 14 ζ m o y x u6 h.bi h.cz h.limit u3 ut ay hmin ezr erz j n u7;exact q0 K2 15 ζ m o y x u6 h.bi h.cz ut yn hmin erz hz.hw j n s v7 u7;rcases h.zero67 with l|l|l|⟨l,v1⟩|l|l|l;exact FQ.f1 Yx 0 s l;exact FQ.f3 Y1 0 u9 l;exact q0 K1 0 ζ m o y v3 x u6 h.bi h.cz ut ay hmin erz j n s u7 l;exact q0 K1 1 ζ m o y x u6 h.bi h.cz ut ay hmin ezr erz j n s l v1;exact q0 K1 2 ζ m o y x u6 h.bi h.cz ut ay hmin ezr erz j n s u7 l;exact q0 K1 3 ζ m o y x u6 h.bi h.cz ut ay hmin ezr erz j n s u7 l;exact q0 K1 4 ζ m o y x u6 h.bi h.cz ut ay hmin ezr erz j n s u7 l;rcases h.zero67 with l|l|l|⟨l,v1⟩|l|l|l;exact FQ.f1 Yx 0 s l;exact FQ.f3 Y1 0 u9 l;exact q0 K1 5 ζ m o y v3 x u6 h.bi h.cz ut ay hmin erz j n s u7 l;exact q0 K1 1 ζ m o y x u6 h.bi h.cz ut ay hmin ezr erz j n s l v1;exact q0 K1 6 ζ m o y x u6 h.bi h.cz ut ay hmin ezr erz j n s u7 l;exact q0 K1 7 ζ m o y x u6 h.bi h.cz ut ay hmin ezr erz j n s u7 l;exact q0 K1 8 ζ m o y x h.bi h.cz u3 un ay hmin ezr erz hz.hw j n u7 l
  ·exact q0 K1 9 ζ m o y v3 x u6 h.bi ut yn rb hmin ezr erz j n u4
  ·exact q0 K1 10 ζ m o y x h.bi h.cz u3 un yn rb hmin ezr erz hz.hw j n
  ·rcases h.vCases with t|⟨t,d,u2,u5,y4,y2⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with s|s;exact FQ.f5 Yn 0 v3 ez kwz s;rcases h.uCases with l|⟨l,v1,v8,y0,y1⟩;rcases h.zeros60 with ⟨v2,u8⟩|⟨v2,u8⟩|⟨v2,u8,v4,v5⟩|⟨v2,u8,v4,v5⟩|⟨v2,u8,v4,v5⟩|⟨v2,u8,v4,v5⟩|⟨v2,u8,v4,v5⟩;rcases splitGap53 h.modT (by decide) 0 with v6|v6;exact FQ.f2 Kc 0 l v2 v6;exact q0 K1 11 ζ m o y x h.bi h.so h.cz u0 yn hmin j u4 t s l v6;rcases step53 k (-1) with v6|v6;exact q0 K1 12 ζ m o y v3 x h.so h.cz u0 u3 yn hmin j u4 s l v6;exact q0 K1 13 ζ m o y h.bi h.cz u0 u3 yn hmin kwz j u4 t s l v6;exact q0 K1 14 ζ m o h.q.he.2 h.bi h.so h.cz u0 u3 ay hmin ez j u4 t l u8 v4;exact q0 K1 15 ζ m o h.bi h.so h.cz u0 u3 ay hmin ez j u4 t l u8 v4 v5;exact q0 K1 14 ζ m o h.q.he.2 h.bi h.so h.cz u0 u3 ay hmin ez j u4 t l u8 v4;exact q0 Kb 0 ζ m o x h.bi h.so h.cz u3 ay hmin ez j u4 t l u8 v4 v5;exact q0 Kb 1 ζ m o x h.bi h.so h.cz u3 ay hmin ez j u4 t l u8 v4 v5;rcases h.cash67 with v2|⟨v2,u8⟩;exact FQ.f1 Yx 1 v1 v2;exact q0 Kb 2 ζ m o x h.bi h.cz uk ay hmin ez j u4 t s l v1 v8 u8
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv t
    rcases h.neg hz with s|⟨s,u9⟩;exact q0 Kb 3 ζ m o h.q.hi h.bi h.cz u0 u3 yn hmin j u4 t u5 y2 ve s;rcases splitMultiple53 hwke (by decide) 0 with l|l;exact FQ.f4 Y2b 0 t ve u9 l;exact q0 Kb 4 ζ m o y h.q.hi h.bi h.cz u0 u3 yn hmin j u4 t y2 s l
  ·exact q0 Kb 5 ζ m o x h.bi u0 ut uv av uk ay hmin ez kz kwz j n u4
  ·exact q0 Kb 6 ζ m o x h.bi h.cz u0 ut uv av uk ay hmin ez kz kwz j n
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hv.2
  have t:=h.q.he.2
  have x:=h.pay.pos
  have y:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have o:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases costs53 cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;exact w0 K4 0 ζ h.q.hc h.q.hL t h.q.hi s h.bi h.so h.cz x y ut uk yn hmin hg j m;exact w0 K4 1 ζ h.q.hc h.q.hL t h.q.hv.1 s h.q.ha h.bi h.so h.cz x y av yn hmin hg l j m;rcases hf with m|m;exact w0 K4 2 ζ h.q.hc h.q.hL t s h.bi h.so h.cz x ut uv av yn ay hmin hg l n m;exact w0 K4 3 ζ h.q.hc h.q.hL t h.q.hv.1 s h.bi h.so h.cz x y un av yn hmin hg j n m;exact w0 K4 4 ζ h.q.hi s h.bi h.so h.cz x ut uv av ay cm hmin ie gr her l j n;exact w0 K4 5 ζ h.q.hL t h.q.hi s h.bi h.cz h.pay.floor ut uv av ay cm hmin gr her hw l j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.pay.pos
  have s:=h.q.he.2
  have x:=h.q.hv.2
  have o:=h.pay.pole.1
  have u1:=h.q.hc
  have u5:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact FQ.f19 K7 0 ζ u1 s u5 x h.q.ha h.bi h.so h.cz m o av yn hmin hg hk lmu wax0 wax1 j;exact FQ.f19 K7 1 ζ u1 s x h.bi h.so h.cz m ut uv av yn ay hmin hg hk lmu wax0 wax1 j
   ·rcases nu with j|j;exact FQ.f19 K7 2 ζ u1 s u5 x h.q.ha h.bi h.so h.cz m o av yn hmin hg hk wax0 wax1 wax3 j;exact FQ.f19 K7 3 ζ u1 s x h.bi h.so h.cz m ut uv av yn ay hmin hg hk wax0 wax1 wax3 j
   ·rcases nu with j|j;exact FQ.f19 K7 4 ζ u1 s u5 x h.q.ha h.bi h.so h.cz m o av yn hmin hg hk lmu wax0 wax3 j;exact FQ.f19 K7 5 ζ u1 s x h.bi h.so h.cz m ut uv av yn ay hmin hg hk lmu wax0 wax3 j
   ·rcases h.vCases with j|⟨j,v3,v4,v5,v6,u8⟩
    ·rcases h.uCases with l|⟨l,d,u9,v7,v8⟩;rcases step53 w 1 with n|n;rcases step53 e 0 with u0|u0;exact w0 K4 6 ζ u1 h.q.hr h.q.hs h.bi h.cz m o uk yn hmin ie g0x0 wax0 wax2 j l u0;exact w0 K4 7 ζ u1 h.bi h.so h.cz m o re yn hmin hk g0x0 wax0 wax2 j l n u0;exact w0 K4 8 ζ u1 s u5 x h.bi h.so h.cz m o yn hmin hk g0x0 wax0 wax2 l n;rcases h.cash67 with n|⟨n,u3⟩;exact FQ.f1 Yx 1 d n;exact w0 K4 9 ζ u1 s x h.bi h.cz uk ur ay hmin hk g0x0 wax0 wax2 j l d u9 u3
    ·have vr:=hv j
     rcases splitGap53 h.q.hp (by decide) 0 with l|l;exact FQ.f2 Kc 1 s vr l;exact w0 K4 10 ζ u1 x h.bi h.so h.cz m o yn hmin ie hk g0x0 wax0 wax2 j u8 l
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j
   ·exact FQ.f19 K7 6 ζ s x h.bi h.so h.cz m o re un av yn cm hmin hk rv lmu g0x0 y j
   ·rcases nearDiv53 nuq with l|⟨l,d⟩
    ·exact FQ.f19 K7 7 ζ s x h.bi h.so h.cz m ut uv av yn ay cm hmin hk lmu g0x0 y j l
    ·rcases h.bucket hg with n|⟨n,u3⟩|⟨n,u3⟩|⟨n,u3⟩
     ·exact FQ.f2 Kc 2 hmin g0x0 n
     ·exact FQ.f19 K7 8 ζ s x h.bi h.so h.cz m re ut av ue ay hmin hk rv g0x0 y l d u3
     ·rcases h.vCases with u0|⟨u0,v9,y0,y1,y2,v0⟩
      ·rcases h.uCases with u2|⟨u2,u7,v1,y3,y4⟩;rcases step53 w 1 with u4|u4;rcases step53 e 0 with u6|u6;exact FQ.f19 K7 9 ζ h.q.hr h.q.hs h.bi h.cz m o uk yn cm hmin ie y l d n u0 u2 u6;exact FQ.f19 K7 10 ζ h.bi h.so h.cz m o re yn cm hmin hk y l d n u0 u2 u4 u6;exact FQ.f19 K7 11 ζ s u5 x h.bi h.so h.cz m o yn cm hmin hk y l d n u2 u4;rcases h.cash67 with u4|⟨u4,v2⟩;exact FQ.f1 Yx 1 u7 u4;exact FQ.f19 K7 12 ζ s x h.bi h.cz uk ur ay cm hmin hk y l d n u0 u2 u7 v1 v2
      ·have vr:=hv u0
       rcases splitGap53 h.q.hp (by decide) 0 with u2|u2;exact FQ.f2 Kc 1 s vr u2;exact FQ.f19 K7 13 ζ x h.bi h.so h.cz m o yn cm hmin ie hk y l d n u0 v0 u2
     ·exact FQ.f19 K7 14 ζ s x h.bi h.so h.cz m re ut av ue ay cm hmin hk rv y l d u3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.hv.2
  have m:=h.q.he.2
  have s:=h.q.hc
  have o:=h.q.hv.1
  have u1:=h.pay.pos
  have u2:=h.q.hL
  have u4:=high.w2
  have u6:=h.pay.pole.1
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
   ·exact FQ.f9 Kf 0 o l h.q.ha h.b0 h.so hmin hg hw j wax0
   ·exact FQ.f9 Kf 1 o l h.q.ha h.b0 h.so hmin hg hw j wax0
   ·exact w0 K4 11 ζ s m o l h.so h.cz u1 ut av yn hmin hg la hw j wax0 wax1 wax2
   ·exact w0 K4 12 ζ s u2 m l h.bi h.so h.cz u1 u6 ut av yn hmin hg la j wax0 wax1
   ·exact w0 K4 13 ζ s m h.q.hi l h.bi h.so h.cz u1 ut av yn hmin hg la j wax0 wax1 wax3
   ·rcases splitMultiple53 hkpe (by decide) 11 with n|n;rcases h.vCases with t|⟨t,u7,v2,v0,v3,v4⟩;rcases h.uCases with x|⟨x,v5,v1,v6,v7⟩;rcases splitMultiple53 htri (by decide) 2 with u5|u5;exact w0 K4 14 ζ s u2 m o l h.q.ha h.cz u1 u6 yn hmin hg la j wax0 wax2 x u5;exact w0 K4 15 ζ s u2 m l h.bi h.so h.cz u1 u6 yn la g0x0 wax0 wax2 n t x u5;exact FQ.f10 Kj 0 h.q.he.1 o h.b0 h.so hmin hg ie j wax0 n v1;exact FQ.f9 Kf 2 h.q.hi hmin hg ie j wax0 n t u7 v0;rcases splitMultiple53 h.hd (by decide) 4 with t|t;exact w0 K3 0 ζ s u2 m h.q.hi l h.bi h.so h.cz u1 ut uv ay j g0x0 wax0 wax2 n t;rcases splitMultiple53 htri (by decide) 5 with x|x;exact w0 K3 1 ζ s u2 m l h.bi h.cz u1 u6 ut av yn hg la j wax0 wax2 t x;exact w0 K3 2 ζ s u2 m h.q.hi l h.bi h.so h.cz u1 u6 ut av yn hg j wax0 wax2 x
   ·rcases h.mains60 high with ⟨n,d⟩|⟨n,d,u3,u0⟩|⟨n,d,u3,u0⟩|⟨n,d,u3,u0,v8⟩|⟨n,d,u3,u0,v8⟩;exact w0 K3 3 ζ s m l h.bi h.cz uv av ay hmin lm j u4 g0x0 wax0 wax1 wax2 n d;rcases splitMultiple53 hgap (by decide) 11 with t|t;rcases h.vCases with x|⟨x,v5,v1,v6,v7,v9⟩;exact w0 K3 4 ζ s h.bi h.cz ut yn hmin ie j g0x0 wax0 wax1 wax2 n d u3 u0 t x;exact w0 K3 5 ζ s m l h.bi h.cz u6 yn ay hmin j u4 g0x0 wax0 wax1 wax2 u0 x v9;rcases splitMultiple53 hkpe (by decide) 14 with x|x;exact FQ.f7 Ki 0 m h.q.ha j g0x0 wax0 d t x;rcases splitMultiple53 h.hd (by decide) 4 with u5|u5;exact FQ.f6 Kh 0 m wax0 t x u5;rcases step53 p 213 with u8|u8;exact w0 K3 6 ζ s o l h.bi h.cz ut yn ie j g0x0 wax0 wax1 wax2 n u3 u0 u5 u8;rcases splitMultiple53 h.hd (by decide) 5 with u9|u9;exact w0 K3 7 ζ s m o l h.bi h.cz ut yn j u4 g0x0 wax0 wax1 wax2 n u3 u8 u9;exact w0 K3 8 ζ s m o l h.bi h.cz ut yn j u4 g0x0 wax0 wax1 wax2 n u3 u0 u9;rcases h.vCases with t|⟨t,u7,v2,v0,v3,v4⟩;exact w0 K3 9 ζ s m h.q.ha h.bi h.cz ut yn hmin lm j g0x0 wax0 wax1 wax2 n d u0 t;exact FQ.f6 Kh 1 m h.q.hi u4 u3 t u7;exact w0 K3 10 ζ s o l h.bi h.cz ut ay hmin ie lm j g0x0 wax0 wax1 wax2 n d u0;exact w0 K3 10 ζ s o l h.bi h.cz ut ay hmin ie lm j g0x0 wax0 wax1 wax2 n d u0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact w0 K3 11 ζ s u2 m o l h.bi h.cz h.pay.floor ut av yn hmin lm j u4 g0x0 wax0 wax1
    ·exact w0 K3 12 ζ s u2 m o l h.bi h.cz h.pay.floor ut av yn hmin lm j u4 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w0 K3 13 ζ u2 m l h.bi h.so h.cz u1 ut av yn hmin lm la j u4 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w0 K3 14 ζ u2 m l h.bi h.so h.cz u1 ut av yn cm hmin lm la j u4 g0x0 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w0 K3 15 ζ u2 m l h.bi h.so h.cz u1 ut av yn hmin lm la j u4 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofA6463x266gen71br14

section ProofsLocalPay72PriceProofA6463x265
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cc:List FQ.C:=[⟨[X1lu,X1k2,X1k3],[1,1,1]⟩]
private theorem Kk:FQ.allOk 2 Cc=true:=by decide +kernel
@[reducible] private noncomputable def Cd:List FQ.C:=[⟨[X1,X7,X22,X1f,X4f,Xrq,X12g,X12h,X1bp,X12i],[1,51,43,2,2,1,1,4,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,Xrq,Xnl,Xqa,Xou,X12j],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,Xrq,Xnl,Xqa,Xou,X12k],[14,6,1,2,2,1,2,5,-1,1]⟩]
private theorem Kg:FQ.allOk 9 Cd=true:=by decide +kernel
@[reducible] private noncomputable def Ce:List FQ.C:=[⟨[Xl1,X2o,Xg,X6,X8,X0,Xa,Xk,Xm,X4i,X3,X4,Xj,Xj9,X2h],[1,qA4,3670236968,qA3,qA1,qA0,qC2,11329758532,14999995500,3000,qA5,qA6,qB7,4154542576,7824766544]⟩]
private theorem Kl:FQ.allOk 14 Ce=true:=by decide +kernel
@[reducible] private noncomputable def Cf:List FQ.C:=[⟨[Xl1,X2o,X5,Xd,X6,Xud,X8,X0,Xl,Xm,X17j,X3,X4,Xj,Xjq,Xzn],[3,qB8,55257759416,39000,qE0,qC7,qA2,qA7,8309043152,60165242980,qF1,qB2,qB0,qC0,36239453155,32159894278]⟩,⟨[Xl1,X2o,X5,Xd,X6,Xud,X8,X0,Xk,Xl,Xm,X17j,X3,X4,Xj,X5h],[3,qB8,55257759416,39000,qE0,qC7,qA2,qA7,72478906310,8309043152,60165242980,qF1,qB2,qB0,qC0,qB5]⟩,⟨[Xl1,X2o,X5,Xd,Xg,Xud,X8,X0,X19,Xl,X17j,X3,X4,Xj,X3t,Xjp],[1,qA4,150000000000,37175234956,48670232468,qA3,qA1,qA0,9335116234,22824762044,-30000000000,qA5,qA6,qB7,qF2,qE0]⟩,⟨[Xl1,X2o,X1,X6,X8,X0,X1e,X19,Xl,Xq1,X17j,X3,X4,Xj,X3t,X32],[1,qA4,17536363272,qA3,qA1,qA0,qB6,9335116234,21690905848,qC7,qF1,qA5,qA6,qB7,qF2,21690921848]⟩]
private theorem Kd:FQ.allOk 15 Cf=true:=by decide +kernel
@[reducible] private noncomputable def Cg:List FQ.C:=[⟨[Xl1,X2o,X1,X6,X8,X0,X19,Xl,Xm,Xq1,X17j,X3,X4,Xj,X3t,X19p,X13p],[1,qA4,11494984512,qA3,qA1,qA0,6314426854,15649527088,3020689380,qC7,27144540600,qA5,qA6,qB7,4954573895,31299086176,15649543088]⟩,⟨[Xl1,X2o,X6,Xud,X8,X0,X19,Xl,Xq1,X17j,X3,X4,Xj,X3t,X19p,X13p,X15m],[7,11262927137,207854053920,2145946080,210000000700,4851700423,65345813638,105464554216,47975820232,240885219840,10102662395,12866505323,1251436347,55826842925,316338825592,107505733916,1266591972]⟩,⟨[Xl1,X2o,X5,X6,Xud,X8,X0,X19,Xl,X17j,X3,X4,Xj,X3t,X19p,X13p,X1ci],[201,323406907791,1776978127512,5149993406608,880006593392,6030000020100,91721271721,1876358363034,4286951150944,9588744125128,290090734485,369452509989,35934100821,1603027918275,11070402758320,3429419239860,60165203980]⟩,⟨[Xl1,X2o,Xd,X6,Xud,X0,Xa,X1e,Xk,X4e,Xl,Xm,X17j,X3,X4,Xfr,X35n],[3,qB8,39000,qE0,qC7,qA7,qB5,27628879708,9062029140,86782021122,8309043152,32536363272,qF1,qB2,qB0,qA2,qC0]⟩,⟨[Xl1,X2o,Xda,Xd,X6,X8,X0,X17,X19,Xr,X1w,X79,Xl,X1r6,X15n,X23,Xbx],[1,qA4,qA5,13000,qA3,qA1,qA0,4620759018,qC2,7175221956,qC7,671141959,22824762044,qB6,4667558117,qA6,qB7]⟩,⟨[Xl1,X2o,Xda,Xge,Xd,X6,X0,X17,X19,Xr,X1w,X79,Xl,X1r6,X15n,X7p,X102],[1,qA4,qA5,qA6,13000,qA3,qA0,4620759018,qC2,7175221956,qC7,28475516628,22824762044,qB6,4667558117,qA1,qB7]⟩,⟨[Xl1,X2o,Xda,Xge,Xd,X6,X8,X0,X17,X19,Xr,X1w,X79,Xl,X1r6,X35p,X35q],[1,qA4,qA5,qA6,13000,qA3,qA1,qA0,4620759018,qC2,7175221956,qC7,3143074645,22824762044,qB6,4667558117,qB7]⟩]
private theorem Ka:FQ.allOk 16 Cg=true:=by decide +kernel
@[reducible] private noncomputable def Ch:List FQ.C:=[⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,X6,X8,X10,X79,Xm,Xk0,X1it,Xmb,Xbx,X1iu,X44e],[1,qA4,qA5,qA6,qG8,qF9,qG9,qA3,qA1,qI0,qI1,qI2,qH0,qI3,qG0,qB7,qA0,qF3]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,Xg,X1i,X6,X8,X19r,Xm,Xk0,Xmb,Xbx,X44f,X2ex],[1,qA4,qA5,qA6,qI4,qH1,qH2,qI5,qA0,qA3,qA1,qA0,qF2,qF4,qH3,qB7,qC2,qI6]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,X6,X8,X10,Xm,Xk0,X1it,Xmb,Xbx,X1iu,X1lv,X44g],[1,qA4,qA5,qA6,qG8,qF9,qG9,qA3,qA1,qI0,qI2,qH0,qI3,qG0,qB7,qA0,qI1,qF3]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,Xg,X1i,X6,X8,X19r,Xm,Xk0,Xmb,Xbx,X44h,X44i],[1,qA4,qA5,qA6,qI4,qH1,qH2,qI5,qA0,qA3,qA1,qA0,qF2,qF4,qH3,qB7,qC2,qI6]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,X6,X8,X10,Xm,Xk0,X1it,Xmb,Xbx,X1iu,X2m4,X44j],[1,qA4,qA5,qA6,qG8,qF9,qG9,qA3,qA1,qI0,qI2,qH0,qI3,qG0,qB7,qA0,qI1,qF3]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,Xg,X1i,X6,X8,X19r,Xm,Xk0,Xmb,Xbx,X44k,X44l],[1,qA4,qA5,qA6,qI4,qH1,qH2,qI5,qA0,qA3,qA1,qA0,qF2,qF4,qH3,qB7,qC2,qI6]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,X6,X8,X10,Xm,Xk0,X1it,Xmb,Xbx,X1iu,X2m5,X44m],[1,qA4,qA5,qA6,qG8,qF9,qG9,qA3,qA1,qI0,qI2,qH0,qI3,qG0,qB7,qA0,qI1,qF3]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,Xg,X1i,X6,X8,X19r,Xm,Xk0,Xmb,Xbx,X44n,X44o],[1,qA4,qA5,qA6,qI4,qH1,qH2,qI5,qA0,qA3,qA1,qA0,qF2,qF4,qH3,qB7,qC2,qI6]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,X6,X8,X10,Xm,Xk0,X1it,Xmb,Xbx,X1iu,X44p,X44q],[1,qA4,qA5,qA6,qG8,qF9,qG9,qA3,qA1,qI0,qI2,qH0,qI3,qG0,qB7,qA0,qI1,qF3]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,Xg,X1i,X6,X8,X19r,Xm,Xk0,Xmb,Xbx,X44r,X44s],[1,qA4,qA5,qA6,qI4,qH1,qH2,qI5,qA0,qA3,qA1,qA0,qF2,qF4,qH3,qB7,qC2,qI6]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,X6,X8,X10,Xm,Xk0,X1it,Xmb,Xbx,X1iu,X44t,X44u],[1,qA4,qA5,qA6,qG8,qF9,qG9,qA3,qA1,qI0,qI2,qH0,qI3,qG0,qB7,qA0,qI1,qF3]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,Xg,X1i,X6,X8,X19r,Xm,Xk0,Xmb,Xbx,X44v,X44w],[1,qA4,qA5,qA6,qI4,qH1,qH2,qI5,qA0,qA3,qA1,qA0,qF2,qF4,qH3,qB7,qC2,qI6]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,X6,X8,X10,Xm,Xk0,X1it,Xmb,Xbx,X1iu,X44x,X44y],[1,qA4,qA5,qA6,qG8,qF9,qG9,qA3,qA1,qI0,qI2,qH0,qI3,qG0,qB7,qA0,qI1,qF3]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,Xg,X1i,X6,X8,X19r,Xm,Xk0,Xmb,Xbx,X44z,X450],[1,qA4,qA5,qA6,qI4,qH1,qH2,qI5,qA0,qA3,qA1,qA0,qF2,qF4,qH3,qB7,qC2,qI6]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,Xg,X6,X8,X25p,Xq,Xm,Xm9,X19u,Xbx,X35c,X451],[4,6435958364,5772949940,7352288756,66942810509,342744270917,155919887307,19991365331,120000000000,120000000400,qF3,9659345760,16052181501,132530331424,-23473237096,715106484,qC2,135283708]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,X6,X8,X10,X79,Xm,Xk0,X1it,Xmb,Xbx,X26g,X1iu],[12,19307875092,17318849820,22056866268,197880746290,1062203367243,536401605081,360000000000,360000001200,11642342946,11846174984,74160086004,362919605604,51656665914,-81860035148,2145319452,qF3,qB5]⟩]
private theorem K5:FQ.allOk 17 Ch=true:=by decide +kernel
@[reducible] private noncomputable def Ci:List FQ.C:=[⟨[Xl1,X2o,Xda,Xge,X5,Xd,X6,X8,Xs,Xa,X19,X79,Xl,Xm,Xmb,Xbx,X26g,X35s],[3,qB8,qB2,qB0,116773743054,119213172353,qI9,qA2,59937893373,435403149,3644155728,15102940348,38838175753,24361192974,-32606405389,qC0,qA0,75762645588]⟩,⟨[Xl1,X2o,Xda,Xge,X5,Xd,X6,X8,Xs,X19,X79,Xl,X1ev,Xmb,Xbx,X26g,X3t,X35t],[10,16089895910,14432374850,18380721890,64429903860,241736286065,300000000000,300000001000,28454802530,93351162340,741592600,203897564375,333746128540,-59086476070,1787766210,809812384,79752632750,4060198829]⟩,⟨[Xl1,X2o,Xda,Xge,X5,Xd,Xg,X6,X8,Xs,X19,X79,Xl,Xmb,Xbx,X26g,X3t,X2gj],[15,24134843865,21648562275,27571082835,87714633570,232240334600,248077040850,450000000000,450000001500,173418390885,140026743510,1856574085,305474253970,-89373899290,2681649315,1065881539,119628949125,6313553799]⟩,⟨[Xl1,X2o,Xda,Xge,X5,Xd,Xg,X6,X8,X19,X79,Xl,Xm9,X19u,Xbx,X3t,X1vz,X452],[2,3217979182,2886474970,3676144378,104185092948,83851884683,416043101,60000000000,60000000200,qB6,958130904,416011101,39958595582,-12627107598,357553242,qK0,15824752215,qA0]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,X6,X8,Xs,X19,X79,Xk0,Xmb,Xbx,X3t,X453,X25y],[10,16089895910,14432374850,18380721890,193110184830,452536888460,409192293160,300000000000,300000001000,137779474370,93351162340,4790654520,212274270940,-63135537990,1787766210,79752632750,1214718576,4060198829]⟩,⟨[Xl1,X2o,Xda,Xge,X5,Xd,Xg,X6,X8,Xs,X19,X79,Xl,Xmb,Xbx,X3t,X454,X2gi],[20,32179791820,28864749700,36761443780,95635213980,555634957400,309451757020,600000000000,600000002000,252542151960,186702324680,9581309040,140000196580,-126271075980,3575532420,159505265500,7352190193,3197644617]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,Xg,X6,X8,X19,X79,Xm9,X19u,Xbx,X3t,X2gm,X25z],[22,35397771002,31751224670,40437588158,343568426619,1051087509138,895297349194,178648748476,660000000000,660000002200,205372557148,10539439944,407895046972,-138898183578,3933085662,175455792050,qA7,8439867848]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,Xg,X6,X8,Xs,X19,X79,Xk0,Xmb,Xbx,X3t,X2gk],[12,19307875092,17318849820,22056866268,113552116304,498512539968,505607374704,97444771896,360000000000,360000001200,42199339240,112021394808,5748785424,176452564632,-75762645588,2145319452,95703159300,qA0]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,Xg,X6,X8,Xs,X19,X79,Xk0,Xmb,Xbx,X3t,X2gl],[24,38615750184,34637699640,44113732536,311502911088,1165822436896,1011214749408,194889543792,720000000000,720000002400,42199339240,224042789616,11497570848,437303807744,-151525291176,4290638904,191406318600,qA0]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,X6,X8,Xs,X19,X79,Xk0,Xmb,Xbx,X3t,X455,X25y],[10,16089895910,14432374850,18380721890,217404556350,513272817260,421339478920,300000000000,300000001000,125632288610,93351162340,4790654520,236568642460,-63135537990,1787766210,79752632750,1214718576,4060198829]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,Xg,X6,X8,X19,X79,Xm9,X19u,Xbx,X3t,X2gn,X25z],[20,32179791820,28864749700,36761443780,328159685505,1041850929480,842678957840,162407953160,600000000000,600000002000,186702324680,9581309040,399585955820,-126271075980,3575532420,159505265500,qA7,7384884367]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xg,X1i,X6,X19r,X2gh,X79,Xl,Xm,Xk0,Xmb,X7p,X102],[24,38615750184,34637699640,44113732536,1447227799039,1922164830166,49332315654,21240044667,720000000000,21240044667,qC2,652396896644,1305399328690,232201907370,436180807368,-81005892380,720000002400,4290638904]⟩,⟨[Xl1,X2o,Xda,Xge,X9,X5,Xd,Xg,X1i,X6,X8,X19r,X2gh,X79,Xm,Xk0,X456,X102],[24,38615750184,34637699640,44113732536,141828470349,1922164830166,1305399328690,49332315654,21240044667,720000000000,720000002400,21240044667,qC2,13402786624,232201907370,436180807368,81005892380,4290638904]⟩,⟨[Xo9,X2o,X5j,X51,Xd,X6,X3,X0,X17,X19,Xr,X1w,X4e,Xfr,Xh,X35w,Xvv],[1,qA4,qA5,qA6,15649532088,qA3,qA1,qA0,4620759018,qC2,7175221956,qC7,17179613522,23371655111,7175242956,qB7,qB6]⟩,⟨[Xo9,X2o,X5j,X51,Xd,X6,Xsc,X3,X0,X17,X19,Xr,X4e,Xfr,Xh,X35x,Xk1,Xvv],[3,qB8,qB2,qB0,qK1,qE0,qC7,qA2,qA7,qK2,qB5,qL1,59847931718,78424056485,21525728868,1038636394,qC0,60165242980]⟩,⟨[Xo9,X2o,X51,X1,X6,X3,X0,X17,X19,Xr,X4e,Xh,X457,Xxr,X17c,X2go,X4,Xk1],[1,qA4,qA6,10838032205,28961363606,qA1,qA0,4059013513,qC2,11891513037,2029891327,13953938387,1038636394,13968809825,5740059037,-519318197,qA5,qB7]⟩]
private theorem K0:FQ.allOk 17 Ci=true:=by decide +kernel
@[reducible] private noncomputable def Cj:List FQ.C:=[⟨[Xo9,X2o,X6,X3,X0,Xa,X1e,X19,X30,X4e,Xh,X19s,X2h8,X3o,X5d,X458,X459,X45a],[3,qB8,qI9,qA2,qA7,1919712599,16783401284,2159846278,25845502424,17991,38309130152,-12463636728,qC7,17536339272,41906429475,qB2,qB0,qC0]⟩]
private theorem Km:FQ.allOk 17 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[⟨[Xo9,X2o,X5j,X51,Xc,X5,X12,X6,Xrr,X3,X0,Xa,Xq,X4e,Xfr,Xh,X364,X365,X261],[3,qB8,qB2,qB0,qH4,qD2,qJ0,qJ1,qD4,qA2,qA7,qB5,qB6,11715737334,qF5,qD5,qI7,qC0,36099145788]⟩,⟨[Xo9,X2o,X5j,X51,Xc,X5,X12,X6,Xrr,X3,X0,Xa,Xq,X4e,Xfr,Xh,X366,Xk1,X261],[3,qB8,qB2,qB0,qH4,qD2,qJ0,qJ1,qD4,qA2,qA7,qB5,qB6,6737849430,qF5,qD5,qI7,qC0,36099145788]⟩,⟨[Xo9,X5j,X51,Xc,X5,X6,X3,X1m6,X17,X19,X2f,X1r7,X4e,Xh,Xxr,X17c,X1hv,X367,Xk1],[1,qA5,qA6,22383780164,3759471392,qA3,qA1,qA0,12785576107,qC2,qA0,qA4,3735257198,32704484911,12359820234,2090478310,qF4,3148603356,qB7]⟩,⟨[Xo9,X2o,Xc,X6,Xmw,X3,X0,X17,X19,Xr,X6a,X176,Xh,Xvd,X1w0,X17k,X1da,X5m,X19v],[3,qB8,qK1,qE0,qC7,qA2,qA7,qK2,qB5,qL1,41754558702,78424056485,68474325132,qF1,qB2,qB0,20238692468,qC0,30082621490]⟩,⟨[Xo9,X2o,Xd,X6,Xmw,X3,X0,X17,X19,Xr,X6a,X176,Xh,Xvd,X17k,X1db,X2gp,X262,X19v],[3,qB8,qK1,qE0,qC7,qA2,qA7,qK2,qB5,qL1,26918238415,78424056485,21525728868,qF1,qB0,24568404923,qB2,qC0,30082621490]⟩,⟨[Xo9,X2o,Xc,X6,Xmw,X3,X0,X17,X19,Xr,X6a,X176,Xh,Xvd,X1w0,X17k,X1fq,X2gq,X19v],[3,qB8,qK1,qE0,qC7,qA2,qA7,qK2,qB5,qL1,6104142533,78424056485,68474325132,qF1,qB2,qB0,20238692468,qC0,30082621490]⟩,⟨[Xo9,Xd,X6,Xmw,X3,X0,X17,X19,Xr,X1r9,X6a,Xh,Xvd,X1w0,X17k,X263,X1m7,X19v,X368],[3,qK1,qE0,qC7,qA2,qA7,qK2,qB5,qL1,qB8,10009387508,21525728868,qF1,qB2,qB0,6586894290,qC0,30082621490,19166032742]⟩,⟨[Xo9,X6,X3,X0,X1e,X19,X30,X4e,Xh,X19s,X2h8,X3o,X37l,X1te,X37m,X19v,Xwt,X1m8,X1in],[6,180000000000,180000000600,6329900886,33566802568,8159117754,47851579650,71988,76618260304,-24927273456,8309091152,35072678544,11028433134,13173788580,1072659726,1919712599,8659424910,11254039987,-9653937546]⟩,⟨[Xo9,X6,X3,X0,X1e,X19,X30,X1r7,X4e,Xh,X19s,X2h8,X3o,X37l,X37m,X19v,Xwt,X1m8,X2gu],[6,180000000000,180000000600,6329900886,33566802568,8159117754,47851579650,9653937546,3519923022,76618260304,-24927273456,8309091152,35072678544,11028433134,1072659726,1919712599,8659424910,11254039987,-13173788580]⟩,⟨[Xo9,X6,Xmw,X3,X0,X1e,X19,X30,X6a,Xh,Xvd,X3o,X17k,X1m7,X19v,Xwt,X1m8,X45b,X36a],[18,515072726544,24927273456,540000001800,18989702658,84082225400,24477353262,143554738950,79042947444,213236598608,-24927273456,113527126784,33085299402,3217979178,9913683373,25978274730,29607574385,10559553102,28961812638]⟩,⟨[Xo9,X2o,X51,Xc,X5,Xsc,X3,X0,X19,X2f,X4e,Xfr,Xh,X36d,X359,X15o,X2go,X4,Xk1],[9,14480906319,16542649701,133093853484,713193713826,41780711392,270000000900,9494851329,12238676631,47851579650,18269021943,198203159483,311780684392,114109644304,268318932950,-161961223954,68597450302,12989137365,1608989589]⟩,⟨[Xo9,X2o,X5j,X51,X9,X5,X12,X6,X3,X0,Xa,Xq,X4e,Xfr,Xh,X17l,Xpi,X36c,X1w1],[3,qB8,qB2,qB0,qL2,qD2,1241319148,57624811656,qA2,qA7,qB5,qB6,52800,qF5,qD5,qD4,qJ3,qI7,qC0]⟩,⟨[Xo9,X2o,X5,X1i,X6,Xsc,X3,X0,Xa,X10,Xsx,X26h,Xh,X35a,X19q,X45c,X4,X37n,X45d],[3,qB8,qD2,6579462844,62962955352,qL2,qA2,qA7,qB5,qB6,6475083507,qF5,qD5,qH4,qJ3,qI7,qB2,qB0,qC0]⟩,⟨[Xo9,X2o,X5j,X9,X5,X12,X6,X3,X0,Xa,Xq,X4e,Xfr,Xh,X17l,Xpi,X264,Xj,X4h],[3,qB8,qB2,qL2,qD2,1241319148,57624811656,qA2,qA7,qB5,qB6,50400,qF5,qD5,qD4,qJ3,qI7,qB0,qC0]⟩,⟨[Xo9,X2o,X51,X5,Xd,X6,X3,X1m6,X2f,X4e,Xh,X26i,X15o,X1eq,X5d,X2gr,X4,Xk1,X45e],[12,19307875092,22056866268,376634119173,256191924577,360000000000,360000001200,8580242895,61082400282,4933331396,243672100346,128591147594,353669079780,43921914492,360599287084,-70419711288,17318849820,2145319452,qB5]⟩,⟨[Xo9,X2o,X51,Xc,Xd,X12,X6,X3,X19,X4e,Xpi,X5d,X11q,X4,Xk1,X3t,X45f,X1w2,X265],[2,3217979182,3676144378,2011482450,54769762734,24146728738,60000000000,60000000200,qB6,1415881266,18455768232,64849156114,-12627107598,2886474970,357553242,qK0,26822430894,5230231266,qA0]⟩]
private theorem K6:FQ.allOk 18 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[⟨[Xo9,X2o,X51,Xc,X6,X3,X19,X4e,Xh,Xx7,Xpi,X36i,X5d,X11q,X4,Xk1,X3t,X34,X1ra],[2,3217979182,3676144378,84167223458,60000000000,60000000200,qB6,1415881266,82155741008,19287854434,47313728492,4858874304,64849156114,-12627107598,2886474970,357553242,qK0,1056077388,qA0]⟩,⟨[Xo9,X2o,X51,X5,Xd,X6,X3,X19,X4e,Xh,Xx7,Xpi,X5d,X11q,X4,Xk1,X3t,X2gs,X2gt],[3,qB8,qB0,211722256344,50817875435,qI9,qA2,28005348702,12673656709,250904371909,78419432347,226721856282,181672412651,-34765413612,qB2,qC0,23925789825,24361192974,qA7]⟩,⟨[Xo9,X2o,X5j,X51,X5,Xd,X6,X3,X1m6,X19,X2f,X4e,Xh,X26i,X15o,X1eq,X5d,X45g,Xk1],[3,qB8,qB2,qB0,158411582106,121501768662,qI9,qA2,qA7,qB5,qK0,910018626,39840304222,15149624911,32663298626,17779743418,46634527083,9445810068,qC0]⟩,⟨[Xo9,X2o,X5j,X51,X5,Xd,X6,X3,Xa,X1m6,X2f,X4e,Xh,X26i,X15o,X1eq,X5d,Xk1,X45h],[3,qB8,qB2,qB0,142093346598,121501768662,qI9,qA2,qB5,qA7,qB6,10355828694,42560010140,17869330829,38102710462,12340331582,46634527083,qC0,9445810068]⟩,⟨[Xo9,X5j,X51,X9,X5,X12,X6,X3,X0,Xa,Xq,X4e,Xh,X17l,Xpi,X1qc,X1in,Xjf,X45i],[3,qB2,qB0,qL2,qD2,1241319148,57624811656,qA2,qA7,qB5,qB6,7933205571,qD5,qD4,qJ3,-35118830874,-4826968773,qC0,qI7]⟩,⟨[Xo9,X51,X9,X5,X12,X6,X3,X0,Xa,Xq,X4e,Xh,X17l,Xpi,X1qc,X1in,Xjf,X45j,X4],[3,qB0,qL2,qD2,1241319148,57624811656,qA2,qA7,qB5,qB6,7285030122,qD5,qD4,qJ3,-35118830874,-4826968773,qC0,qI7,qB2]⟩,⟨[Xo9,X5j,X51,X5,Xd,X6,X3,X1m6,X19,X2f,X4e,Xh,X26i,X15o,X1eq,X1qc,X1in,Xjf,X45k],[3,qB2,qB0,158411582106,121501768662,qI9,qA2,qA7,qB5,qK0,2785329087,39840304222,15149624911,32663298626,17779743418,41807558310,-4826968773,qC0,9445810068]⟩,⟨[Xo9,X5j,X51,X5,Xd,X6,X3,X0,Xa,X19,Xq,X1r7,X4e,Xh,X17l,Xpi,Xze,X2gu,Xjf],[1,qA5,qA6,15649556088,433013392,25845454424,qA1,qA0,321216565,1038636394,5530986560,qA4,1126617448,9252515744,2077272788,-7608259348,5530986560,-2856698462,qB7]⟩,⟨[Xo9,X5j,X51,Xd,X6,X3,X0,Xa,Xk,Xq,X4e,Xh,Xx7,X17l,Xpi,Xze,X36k,X36l,Xjf],[1,qA5,qA6,433013392,25845454424,qA1,qA0,qC2,5747505256,8139245908,5592305501,11860775092,2608259348,2077272788,-2391740652,314467864,1247708871,qA4,qB7]⟩]
private theorem K9:FQ.allOk 18 Cl=true:=by decide +kernel
@[reducible] private noncomputable def Cm:List FQ.C:=[⟨[Xo9,X2o,Xc,X5,X1i,X6,Xsc,X3,X0,Xa,X10,Xsx,X26h,Xh,X19s,X37n,X37o,X1k7,X45l,X26j],[3,qB8,qH4,qD2,qJ0,qJ1,qD4,qA2,qA7,qB5,qB6,14680199361,qF5,qD5,19911551616,qB0,qB2,4695073992,qC0,qL3]⟩,⟨[Xo9,X2o,X5,Xd,X1i,X6,Xsc,X3,X0,Xa,X10,Xsx,X26h,Xh,X19s,X37p,X1k8,X37q,X45m,X26j],[3,qB8,qD2,qH4,qJ0,qJ1,qD4,qA2,qA7,qB5,qB6,20901714117,qF5,21525728868,19911551616,qB0,3510569880,qB2,qC0,qL3]⟩,⟨[Xo9,X2o,Xc,X5,X1i,X6,Xsc,X3,X0,Xa,X10,Xsx,X26h,Xh,X19s,X1k9,X37q,Xzf,X45n,X26j],[3,qB8,qH4,qD2,qJ0,qJ1,qD4,qA2,qA7,qB5,qB6,21145453278,qF5,qD5,19911551616,qL3,qB2,qB0,qC0,qL3]⟩,⟨[Xo9,Xc,X5,X1i,X6,Xsc,X3,X0,Xa,X10,X36q,Xsx,Xh,X19s,X4,X37o,X37p,X45o,X45p,X26j],[3,qH4,qD2,qJ0,qJ1,qD4,qA2,qA7,qB5,qB6,qB8,49799030235,qD5,19911551616,1891802301,2437910154,qB0,35118830874,qC0,qL3]⟩]
private theorem Ke:FQ.allOk 19 Cm=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofA6463x265 {P:ℤ} (hp0:2048≤P):Rules53 .a P ⟨30000003000,3000,-29999997000,4154545576,18670232468,-22824762044,0,0,1608989591,30000005000,1054983481,1359852959,-13968809825,30000000100,1443237485,1838072189,178776621⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have s:=h.q.hv.2
  have t:=h.q.hv.1
  have y:=h.q.hL
  have o:=h.q.hX
  have d:=h.q.he.1
  have u1:=h.q.hr
  have u6:=h.pay.pos
  have u9:=h.limit
  have v0:=h.pay.floor
  have v1:=h.q.ha
  have y9:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,l,u2,u4⟩|⟨j,l,u2,u4,y8⟩|⟨j,l⟩|⟨j,l,u2⟩|⟨j,l⟩|⟨j,l,u2⟩|⟨j,l,u2⟩|⟨j,l⟩
  ·rcases h.zeros60 with ⟨u0,u5⟩|⟨u0,u5⟩|⟨u0,u5,u8,v2⟩|⟨u0,u5,u8,v2⟩|⟨u0,u5,u8,v2⟩|⟨u0,u5,u8,v2⟩|⟨u0,u5,u8,v2⟩;rcases splitGap53 h.modT (by decide) 0 with x|x;exact FQ.f15 Kd 0 ζ m t s h.bi h.so h.cz u6 ez ezr j l u2 u4 u0 x;exact FQ.f15 Kd 1 ζ m t s h.bi h.so h.cz u6 un ez ezr j l u2 u4 x;rcases step53 k (-1) with x|x;exact FQ.f15 Kd 2 ζ m t s u1 h.so h.cz u6 ut ez j l u2 u4 u0 x;rcases step53 e 0 with n|n;exact FQ.f14 Kl 0 ζ m u1 h.bi h.cz u6 y9 un ezr kz l u2 u4 x n;exact FQ.f15 Kd 3 ζ m h.q.hi h.bi h.cz u6 re ut ez erz j l u2 u4 u0 n;exact FQ.f16 Ka 0 ζ m h.q.hi h.bi h.cz u6 ut ez ezr erz j l u2 u4 u0 u5 u8;exact FQ.f16 Ka 0 ζ m h.q.hi h.bi h.cz u6 ut ez ezr erz j l u2 u4 u0 u5 u8;exact FQ.f16 Ka 0 ζ m h.q.hi h.bi h.cz u6 ut ez ezr erz j l u2 u4 u0 u5 u8;exact FQ.f16 Ka 1 ζ m h.bi h.so h.cz u6 ut ez erz j l u2 u4 u0 u5 u8 v2;exact FQ.f16 Ka 2 ζ m t h.bi h.so h.cz u6 ut ez j l u2 u4 u0 u5 u8 v2
  ·exact FQ.f16 Ka 3 ζ m s h.bi h.so u6 y9 re un hmin ez ezr j l u2 u4 y8
  ·rcases h.noGPay with u0|⟨u0,u5⟩|u0;exact FQ.f9 Kg 0 d t s h.b0 h.so hmin az hz.hw j u0;rcases h.cash67 with x|⟨x,u3⟩;exact FQ.f1 Y8 0 u0 x;rcases splitGap53 h.modT (by decide) 1026 with n|n;exact q0 K5 0 ζ m y o d t s h.bi h.cz av hmin ezr erz az j l u3 n;rcases splitMultiple53 h.hd (by decide) 128 with v5|v5;exact q0 K5 1 ζ m y o d t s u1 v1 h.bi h.cz v0 ezr erz j l n v5;rcases splitGap53 h.modT (by decide) 1034 with v6|v6;exact q0 K5 2 ζ m y o d t s h.bi h.cz av ezr erz az j l u3 v5 v6;rcases splitMultiple53 h.hd (by decide) 129 with v7|v7;exact q0 K5 3 ζ m y o d t s u1 v1 h.bi h.cz v0 ezr erz j l v6 v7;rcases splitGap53 h.modT (by decide) 1042 with v8|v8;exact q0 K5 4 ζ m y o d t s h.bi h.cz av ezr erz az j l u3 v7 v8;rcases splitMultiple53 h.hd (by decide) 130 with v9|v9;exact q0 K5 5 ζ m y o d t s u1 v1 h.bi h.cz v0 ezr erz j l v8 v9;rcases splitGap53 h.modT (by decide) 1050 with y0|y0;exact q0 K5 6 ζ m y o d t s h.bi h.cz av ezr erz az j l u3 v9 y0;rcases splitMultiple53 h.hd (by decide) 131 with y1|y1;exact q0 K5 7 ζ m y o d t s u1 v1 h.bi h.cz v0 ezr erz j l y0 y1;rcases splitGap53 h.modT (by decide) 1058 with y2|y2;exact q0 K5 8 ζ m y o d t s h.bi h.cz av ezr erz az j l u3 y1 y2;rcases splitMultiple53 h.hd (by decide) 132 with y3|y3;exact q0 K5 9 ζ m y o d t s u1 v1 h.bi h.cz v0 ezr erz j l y2 y3;rcases splitGap53 h.modT (by decide) 1066 with y4|y4;exact q0 K5 10 ζ m y o d t s h.bi h.cz av ezr erz az j l u3 y3 y4;rcases splitMultiple53 h.hd (by decide) 133 with y5|y5;exact q0 K5 11 ζ m y o d t s u1 v1 h.bi h.cz v0 ezr erz j l y4 y5;rcases splitGap53 h.modT (by decide) 1074 with y6|y6;exact q0 K5 12 ζ m y o d t s h.bi h.cz av ezr erz az j l u3 y5 y6;rcases splitMultiple53 h.hd (by decide) 134 with y7|y7;exact q0 K5 13 ζ m y o d t s u1 v1 h.bi h.cz v0 ezr erz j l y6 y7;exact q0 K5 14 ζ m y o d t s u1 h.bi h.cz v0 av ezr erz j l u3 y7;rcases h.zeros60 with ⟨x,u3⟩|⟨x,u3⟩|⟨x,u3,v3,u7⟩|⟨x,u3,v3,u7⟩|⟨x,u3,v3,u7⟩|⟨x,u3,v3,u7⟩|⟨x,u3,v3,u7⟩;rcases h.cash67 with n|⟨n,v4⟩;exact FQ.f1 Y8 0 x n;exact q0 K5 15 ζ m y o d t s h.bi h.cz av hmin ezr erz az j l u0 v4;exact q0 K0 0 ζ m y o t s h.bi h.cz u9 y9 ut hmin ez ezr j l u0 u3;exact q0 K0 1 ζ m y o t s h.bi h.cz u9 ut hmin ez hz.hw j l u0 x u7;exact q0 K0 2 ζ m y o t s u1 h.bi h.cz u9 ut hmin ez j l u0 x u7;exact q0 K0 3 ζ m y o t s u1 h.bi h.cz ut hmin ez erz j l x v3 u7;rcases h.zero67 with n|n|n|⟨n,v4⟩|n|n|n;exact FQ.f1 Y8 1 x n;exact FQ.f3 Y1 0 u3 n;exact q0 K0 4 ζ m y o d t s h.bi h.cz u9 ut hmin erz j l x u7 n;exact q0 K0 5 ζ m y o t s u1 h.bi h.cz u9 ut hmin ez j l x n v4;exact q0 K0 6 ζ m y o d t s u1 h.bi h.cz ut hmin erz j l x u7 n;exact q0 K0 7 ζ m y o d t s u1 h.bi h.cz u9 ut hmin erz j l x n;exact q0 K0 8 ζ m y o d t s u1 h.bi h.cz u9 ut hmin erz j l x n;rcases h.zero67 with n|n|n|⟨n,v4⟩|n|n|n;exact FQ.f1 Y8 1 x n;exact FQ.f3 Y1 0 u3 n;exact q0 K0 9 ζ m y o d t s h.bi h.cz u9 ut hmin erz j l x u7 n;exact q0 K0 5 ζ m y o t s u1 h.bi h.cz u9 ut hmin ez j l x n v4;exact q0 K0 10 ζ m y o d t s u1 h.bi h.cz ut hmin erz j l x u7 n;exact q0 K0 7 ζ m y o d t s u1 h.bi h.cz u9 ut hmin erz j l x n;exact q0 K0 8 ζ m y o d t s u1 h.bi h.cz u9 ut hmin erz j l x n
  ·exact q0 K0 11 ζ m y o d t u1 v1 h.bi v0 rb hmin ez ezr erz j l u2
  ·exact q0 K0 12 ζ m y o d t s u1 v1 h.bi h.cz v0 rb hmin ezr erz j l
  ·exact FQ.f16 Ka 4 ζ m y s h.bi h.cz u6 um ut uv uk hmin ez kwz j l u2
  ·exact FQ.f16 Ka 5 ζ m y o s h.bi u6 um ut uv uk hmin ez kwz j l u2
  ·exact FQ.f16 Ka 6 ζ m y o s h.bi h.cz u6 um ut uv uk hmin ez kwz j l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases costs53 cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;exact q0 K0 13 ζ h.q.hc h.q.hL s h.q.hv.2 h.bi h.cz t um ut uv uk hmin hg ie j m;exact w0 K6 0 ζ h.q.hc h.q.hL s h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz t h.pay.pole.1 av hmin hg ie l j m;rcases hf with m|m;exact q0 K0 14 ζ h.q.hc h.q.hL s h.q.hv.2 h.bi h.so h.cz t um ut uv hmin hg ie l n m;exact w0 K6 1 ζ h.q.hc h.q.hL s h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz t h.pay.pole.1 av hmin hg ie j n m;exact q0 K0 15 ζ h.q.hc s h.q.hi h.bi h.cz t um ut uv hmin ie ef gr her l j n;exact w0 K6 2 ζ h.q.hL s h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor um ut av cm hmin ie gr her hw l j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pos
  have n:=h.q.hc
  have o:=h.q.he.2
  have d:=h.pay.pole.1
  have u1:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact FQ.f19 Ke 0 ζ n o u1 h.q.ha h.bi h.so h.cz l d av hmin hg ie hk hX lmu wax0 wax1 j;exact w0 K6 3 ζ n o h.bi h.so h.cz l um ut uv hmin hg ie hk lmu xmu wax0 wax1 j;rcases nu with j|j;exact FQ.f19 Ke 1 ζ n u1 h.q.hv.2 h.q.ha h.bi h.so h.cz l d av hmin hg ie hk xmu wax0 wax1 wax3 j;exact w0 K6 4 ζ n h.q.hv.2 h.bi h.so h.cz l um ut uv hmin hg ie hk xmu wax0 wax1 wax3 j;rcases nu with j|j;exact FQ.f19 Ke 2 ζ n o u1 h.q.ha h.bi h.so h.cz l d av hmin hg ie hk wax0 wax1 wax2 wax3 j;exact w0 K6 5 ζ n o h.bi h.so h.cz l um ut uv hmin hg ie hk lmu xmu wax0 wax3 j;exact q0 Km 0 ζ n h.bi h.cz l d re ut ur hmin ie hk hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact FQ.f19 Ke 3 ζ o u1 h.q.ha h.bi h.so h.cz l d av cm hmin ie hk hL lmu xmu g0x0 y j;rcases nearDiv53 nuq with s|⟨s,u0⟩;exact w0 K6 6 ζ h.q.hv.2 h.bi h.so h.cz l um ut uv cm hmin ie hk lmu xmu g0x0 y j s;rcases h.bucket hg with m|⟨m,x⟩|⟨m,x⟩|⟨m,x⟩;exact FQ.f2 Kk 0 hmin g0x0 m;exact w0 K6 7 ζ h.bi h.cz l re ut ur hmin ie hk hs rv xmu g0x0 y j s u0 x;exact w0 K6 8 ζ h.bi h.cz l re ut ur cm hmin ie hk hs rv xmu y j s u0 m;exact w0 K6 9 ζ h.bi h.so h.cz l re ut ur hmin ie hk rv xmu y j s u0 m x
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have m:=h.q.hv.1
  have n:=h.q.hX
  have t:=h.q.hv.2
  have x:=h.q.hc
  have d:=h.q.ha
  have u0:=h.pay.pos
  have u1:=h.q.hL
  have u2:=h.pay.pole.1
  have u4:=high.w2
  have u5:=h.q.he.1
  have u7:=h.pay.floor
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
   ·exact FQ.f9 Kg 1 m t d h.b0 h.so hmin hg hw j wax0
   ·exact FQ.f9 Kg 2 m t d h.b0 h.so hmin hg hw j wax0
   ·exact w0 K6 10 ζ x n h.q.he.2 m h.so h.cz u0 ut av hmin hg ie la hw j wax0 wax1 wax2
   ·exact w0 K6 11 ζ x u1 n u5 m d h.bi h.cz u0 u2 av hmin hg ie la j wax0 wax1
   ·exact w0 K6 12 ζ x m d h.bi h.so h.cz u0 u2 av hmin hg ie la j wax0 wax1 wax2 wax3
   ·exact w0 K6 13 ζ x u1 u5 m d h.bi h.cz u0 u2 av hmin hg ie la j wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨l,s⟩|⟨l,s,u3,o⟩|⟨l,s,u3,o⟩|⟨l,s,u3,o,u8⟩|⟨l,s,u3,o,u8⟩;rcases h.cash67 with u6|⟨u6,u9⟩;exact FQ.f1 Y8 0 l u6;exact w0 K6 14 ζ x n m t h.bi h.cz u7 av hmin ie lm j u4 g0x0 wax0 wax1 wax2 u9;exact w0 K6 15 ζ x n h.q.he.2 t d h.bi h.cz ut hmin j g0x0 wax0 wax1 wax2 l s u3 o;exact w0 K9 0 ζ x n h.q.he.2 h.bi h.cz ut hmin ie lm j high.w5 g0x0 wax0 wax1 wax2 l s o;exact w0 K9 1 ζ x n m t h.bi h.cz ut hmin ie lm j g0x0 wax0 wax1 wax2 l s o;exact w0 K9 1 ζ x n m t h.bi h.cz ut hmin ie lm j g0x0 wax0 wax1 wax2 l s o
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact w0 K9 2 ζ x u1 n m t h.bi h.cz u7 ut av hmin ie lm j u4 g0x0 wax0 wax1
    ·exact w0 K9 3 ζ x u1 n m t h.bi h.cz u2 u7 av hmin ie lm j u4 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with l|⟨l,s⟩|l;exact w0 K9 4 ζ u1 n u5 m d h.bi h.cz u0 u2 av hmin ie la j g0x0 g0x1 y l;exact w0 K9 5 ζ n u5 m d h.bi h.cz u0 u2 av hmin ie la j g0x0 g0x1 y l s;exact w0 K9 6 ζ u1 n m t h.bi h.cz u7 ut av hmin ie lm j u4 g0x0 g0x1 y l
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w0 K9 7 ζ u1 n m t h.bi h.cz u0 u2 ut av cm hmin ie la j u4 g0x0 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w0 K9 8 ζ u1 n t h.bi h.cz u0 u2 un av hmin ie lm la j u4 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofA6463x265

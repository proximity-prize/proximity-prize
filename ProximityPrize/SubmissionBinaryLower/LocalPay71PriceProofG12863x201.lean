import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.FlexCuts60
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x236
set_option linter.all false
set_option Elab.async false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
private theorem XF {p : Prop} (h : False) : p := False.elim h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18 → j0
private def qA0:Int:=172500280
private def qA1:Int:=100969396
private def qA2:Int:=427948428
private def qA3:Int:=47116232
private def qA4:Int:=41884848
private def qA5:Int:=16828164
private def qA6:Int:=5636456
private def qA7:Int:=141348696
private def qA8:Int:=125654544
private def qA9:Int:=302908188
private def qB0:Int:=517500840
private def qB1:Int:=-230501205
private def qB2:Int:=16909368
private def qB3:Int:=50484492
private def qB4:Int:=299811773
private def qB5:Int:=11675226
private def qB6:Int:=1283845284
private def qB7:Int:=57879808
private def qB8:Int:=625286976
private def qB9:Int:=116752260
private def qC0:Int:=312643488
private def qC1:Int:=254763680
private def qC2:Int:=2398494184
private def qC3:Int:=158277936
private def qC4:Int:=173639424
private def qC5:Int:=23350452
private def qC6:Int:=70051356
private def qC7:Int:=862501400
private def qC8:Int:=235581160
private def qC9:Int:=209424240
private def qD0:Int:=504846980
private def qD1:Int:=35025678
private def qD2:Int:=43409856
private def qD3:Int:=937930464
private def qD4:Int:=-79930207
private def qD5:Int:=1670553488
private def qD6:Int:=522633256
private def qD7:Int:=359415892
private def qD8:Int:=28182280
private def qD9:Int:=84140820
private def qE0:Int:=17512839
private def qE1:Int:=1254266480
private def qE3:Int:=391782456
private def qE4:Int:=350256780
private def qE5:Int:=151454094
private def qE6:Int:=469188652
private def qE7:Int:=289399040
private def qE8:Int:=266532019
private def qE9:Int:=764291040
private def qF0:Int:=14469952
private def qF1:Int:=25242246
private def qF2:Int:=756137776
private def qF3:Int:=752559888
private def qF4:Int:=129375210
private def qF5:Int:=190303007
private def qF6:Int:=130658314
private def qF7:Int:=835276744
private def qF8:Int:=70674348
private def qF9:Int:=86819712
private def qG0:Int:=62827272
private def qG1:Int:=35337174
private def qG2:Int:=75727047
private def qG3:Int:=31413636
private def qG4:Int:=12621123
private def qG5:Int:=1356349224
private def qG6:Int:=1042144960
private def qG7:Int:=-2398494184
private def qG8:Int:=872890036
private def qG9:Int:=258750420
private def qH0:Int:=175642420
private def qH1:Int:=761212028
private def qH2:Int:=431250700
private def qH3:Int:=627133240
private def qH4:Int:=839030602
private def qH5:Int:=365485646
private def qH6:Int:=678174612
private def qH7:Int:=234594326
private def qH8:Int:=252423490
private def qH9:Int:=144699520
private def qI0:Int:=521072480
private def qI1:Int:=533064038
private def qI2:Int:=104712120
private def qI3:Int:=1398677524
private def qI4:Int:=8454684
private def qI5:Int:=4227342
private def qI6:Int:=1710758028
private def qI7:Int:=3514466924
private def qI8:Int:=43910605
private def qI9:Int:=58376130
private def qJ0:Int:=14091140
private def qJ1:Int:=42070410
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71PriceProofG12863x116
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
end ProofsLocalPay71PriceProofG12863x116

section ProofsPay69PriceProofG12863N2
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Ca:List FQ.C:=[⟨[X25,Xho,Xtf],[2,1,1]⟩,⟨[Xhg,X71,X12w],[4,1,1]⟩,⟨[Xhg,X71,X12x],[4,1,1]⟩,⟨[Xhg,X71,X12y],[4,1,1]⟩]
private theorem K5:FQ.allOk 2 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[⟨[Xef,X0,X1,X6,Xe,X3,Xa,X8,Xk,X1r,Xm,Xf,X2e,X4,Xj,X18,X1i],[2,86250140,16325456,213958213,16001,50484698,qB5,28939904,88384755,224290735,88368754,261268625,-227465888,23558116,20942424,2818228,8414082]⟩,⟨[Xef,X0,X1,X6,Xe,Xa,X8,Xk,X1r,Xm,Xf,X2e,X4,Xj,X18,X1o,X3p],[2,86250140,16325456,213958213,16001,qB5,28939904,88384755,224290735,88368754,261268625,-227465888,23558116,20942424,2818228,50484698,8414082]⟩,⟨[Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X2,X8l,Xl,Xf,X14,X2a,Xb,X1o,X3p],[4,qA0,qA3,qA4,1772855748,1034034748,qC3,qA2,359344392,7783484,158213932,989642296,-191583785,qA6,488268200,qA1,qA5]⟩,⟨[Xef,X0,Xp,X1,X4a,X6,X3,Xa,X7c,Xz1,Xy,X2l,Xi,Xds,Xo,X52,X4b],[1,43125070,11779058,250942408,16001,106987107,25242349,5837613,1409114,-32660578,10471212,4207041,349669381,286964057,127381840,qF0,130642313]⟩,⟨[Xef,X0,Xp,Xc,X5,X7,Xe,X3,Xa,Xl,X87,X7c,Xy,X2l,Xo,X52,X92],[4,qA0,qA3,857757944,1187261224,146011688,573960116,qA1,qC5,290098284,156321745,qA6,qA4,qA5,509527360,qB7,1199247092]⟩,⟨[Xef,X0,Xp,X1,X4a,X6,X3,Xa,X8,X7c,Xz1,Xy,X2l,Xi,Xds,Xo,X4b],[1,43125070,11779058,250942408,16001,106987107,25242349,5837613,qF0,1409114,-32660578,10471212,4207041,349669381,286964057,156321744,130642313]⟩,⟨[Xef,X0,Xp,Xc,X5,X7,Xe,X3,Xa,X8,Xl,X87,X7c,Xy,X2l,Xo,X92],[4,qA0,qA3,857757944,1187261224,146011688,573960116,qA1,qC5,qB7,290098284,156321745,qA6,qA4,qA5,qB8,1199247092]⟩,⟨[Xef,X0,Xp,Xc,X1,X6,X3,Xa,X17,X1w,X87,X7c,Xy,X2l,Xi,Xds,X18l],[4,qA0,qA3,522569252,481200380,qA2,qA1,qC5,102653720,qD6,1,qA6,qA4,qA5,qI3,qB8,qB7]⟩,⟨[Xef,X0,Xp,X1,X6,X3,Xa,X8,X87,X7c,Xy,X2l,X1j,Xel,Xo,X3z,X2o],[4,qA0,qA3,1003833636,qA2,qA1,qC5,qB7,156321745,qA6,qA4,qA5,qI3,573960116,qB8,1147856228,1199247092]⟩,⟨[Xef,X0,Xp,X1,X6,X3,Xa,X8,X4i,X87,X7c,Xy,X2l,X1j,Xo,X3z,Xhc],[4,qA0,qA3,481200380,qA2,qA1,qC5,qB7,qD6,156321745,qA6,qA4,qA5,-271875964,qB8,1147856228,qB8]⟩,⟨[Xef,X0,Xp,Xz,X1,X6,Xa,X2,Xr,X1w,Xl,X4i,X2i,X87,X7c,X1o,X3p],[12,qB0,qA7,qA8,3011308896,qB6,qC6,qC4,224609504,1303972576,3443568684,263927192,1875860928,468965235,qB2,qA9,qB3]⟩,⟨[Xef,X0,Xp,Xz,X1,X6,X3,Xa,X2,Xr,X1w,Xl,X4i,X2i,X7c,Xs7,X1p5],[12,qB0,qA7,qA8,3011308896,qB6,qA9,qC6,qC4,224609504,1303972576,3443568684,263927192,1875860928,qB2,468965235,qB3]⟩]
private theorem K3:FQ.allOk 16 Cb=true:=by decide +kernel
@[reducible] private noncomputable def Cc:List FQ.C:=[⟨[Xef,X0,Xp,Xz,X5,Xd,X6,X3,X2k,X2,X8l,Xl,Xm,X14,X2a,Xb,X2l,Xh2],[4,qA0,qA3,qA4,110127028,202670388,qA2,qA1,989642296,201066456,7783484,989578292,qC3,-438994359,qA6,329990264,qA5,989642296]⟩,⟨[Xef,X0,Xp,Xz,X5,X6,X3,X8,Xk,Xm,Xf,X16,X14,X2a,X2l,X96,Xj1,X5b],[4,qA0,qA3,qA4,546778152,qA2,qA1,qB7,886268832,755777904,333702194,646780990,qB1,qA6,qA5,121331816,qB5,qD7]⟩,⟨[Xef,X0,Xp,Xz,X9,X5,Xg,X6,X3,X2k,X2,Xl,Xf,X14,X2a,Xb,X2l,Xbw],[4,qA0,qA3,qA4,1018467780,1173527480,qC3,qA2,qA1,qB9,qC0,qD7,1223146816,qB1,qA6,qC1,qA5,qB5]⟩,⟨[Xef,X0,Xp,Xz,X5,Xd,X6,X3,X2k,X8,Xk,Xm,Xf,X16,X14,X2a,X2l,Xjy],[4,qA0,qA3,qA4,555937264,qD7,qA2,qA1,qB9,qB7,qC3,qE3,405816992,350320784,qB1,qA6,qA5,qB5]⟩,⟨[Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2,Xf,X14,X2a,Xb,X2l,X96,Xdl],[4,qA0,qA3,qA4,308795108,706518440,qD7,216654066,qA2,qA1,qC0,qG8,qB1,qA6,qC1,qA5,175128390,qB5]⟩,⟨[Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2k,X2,Xm,Xf,X14,X2a,Xb,X2l,Xpw],[4,qA0,qA3,qA4,478102424,qD7,389238204,qA2,qA1,77834840,310099236,2544252,qF2,qB1,qA6,252219428,qA5,1945871]⟩,⟨[Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2k,X2,Xf,X14,X2a,Xb,X2l,Xti],[8,345000560,94232464,83769696,150581176,1257367200,718831784,783564912,855896856,201938792,77834840,qB8,1667945232,-461002410,11272912,509527360,33656328,1945871]⟩,⟨[Xef,X0,Xp,Xz,X1,Xg,X6,X3,X8,Xk,Xm,Xf,X14,X2a,X2l,X7g,X2h,X5b],[4,qA0,qA3,qA4,224345408,915590510,qA2,qA1,qB7,195133076,410210026,289128736,qB1,qA6,qA5,qB5,390141336,qE4]⟩,⟨[Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2k,X2,Xf,X14,X2a,Xb,X2l,Xbw],[4,qA0,qA3,qA4,659051888,1173527480,qD7,qC3,qA2,qA1,qB9,qC0,1223146816,qB1,qA6,qC1,qA5,qB5]⟩,⟨[Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2k,X2,Xf,X14,X2a,Xb,X2l,X2h,Xjy],[4,qA0,qA3,qA4,473013920,qD7,qE3,qA2,qA1,qB9,qC0,qF2,qB1,qA6,qC1,qA5,41461672,qB5]⟩,⟨[Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2,Xf,X14,X2a,Xb,X2l,X7g,X2h,Xdl],[4,qA0,qA3,qA4,356261660,242663632,508534716,qA2,qA1,qC0,qF2,qB1,qA6,qC1,qA5,5837613,70649737,5837613]⟩,⟨[Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2k,X2,Xf,X14,X2a,Xb,X2l,X2h,Xpw],[4,qA0,qA3,qA4,473013920,qD7,qE3,qA2,qA1,77834840,qC0,qF2,qB1,qA6,qC1,qA5,2544252,1945871]⟩,⟨[Xef,X0,Xp,Xz,Xc,X1,X5,X6,X3,X8,Xk,Xm,Xf,X14,X2a,X2l,X7g,X12l],[4,qA0,qA3,qA4,175064386,224345408,430153900,qA2,qA1,qB7,qB8,qB8,289128736,qB1,qA6,qA5,qB5,qE4]⟩,⟨[Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2,Xl,Xf,X14,X2a,Xb,X2l,X96,Xj2],[4,qA0,qA3,qA4,706518440,142825830,216654066,qA2,qA1,qC0,216590062,qG8,qB1,qA6,qC1,qA5,175128390,qB5]⟩,⟨[Xef,X0,Xp,Xz,X9,X5,Xg,X6,X3,X2,Xf,X14,X2a,Xb,X2l,X6h,Xju,X5b],[20,qC7,qC8,qC9,792790735,733933000,4385548600,2139742140,qD0,1563217440,4295756840,-1152506025,qD8,1273818400,qD9,15166477,43209653,1645414690]⟩,⟨[Xef,X0,Xp,Xz,Xg,X6,X3,X1e,X2,Xm,Xf,X14,X2a,Xb,X2l,X6h,Xkx,X5b],[20,qC7,qC8,qC9,3449953215,2139742140,qD0,870465355,633894350,929323090,2567370720,-1152506025,qD8,344495310,qD9,15166477,43209653,1645414690]⟩,⟨[Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2k,X2,Xl,Xf,X14,X2a,Xb,X2l,Xjy],[4,qA0,qA3,qA4,473013920,317954220,qE3,qA2,qA1,qB9,qC0,41461672,qF2,qB1,qA6,qC1,qA5,qB5]⟩,⟨[Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2,Xf,X14,X2a,Xb,X2l,X6h,Xit],[44,1897503080,518278552,460733328,1470333898,6720932500,3603318032,4309607016,4707432708,1110663356,3439078368,9251533616,-2535513255,62001016,2802400480,185109804,qD1,93401808]⟩,⟨[Xef,X0,Xp,Xz,Xg,X6,X3,X1e,X2,Xm,Xf,X14,X2a,Xb,X2l,X6h,Xic,X5b],[500,21562535000,5889529000,5235606000,84304395990,53493553500,12621174500,19385102960,12390586510,26689849490,60727495760,-28812650625,704557000,5155610510,2103520500,422371578,172838612,40703270720]⟩,⟨[Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2k,X2,Xl,Xf,X14,X2a,Xb,X2l,Xpw],[4,qA0,qA3,qA4,473013920,356871640,qE3,qA2,qA1,77834840,qC0,2544252,qF2,qB1,qA6,qC1,qA5,1945871]⟩,⟨[Xef,X0,Xp,Xz,X5,Xg,X6,X3,X8,Xk,Xm,Xf,X14,X2a,X2l,X6h,Xhy,X5b],[260,11212518200,3062555080,2722515120,21335809640,44633343530,27816647820,6563010740,3762187520,4854556540,22749104990,33375819360,-14982578325,366369640,1093830660,240373854,43209653,20958294440]⟩,⟨[Xef,X0,Xp,Xz,X9,X5,Xg,X6,X3,X2,Xf,X14,X2a,Xb,X2l,X6w,Xju,X5b],[60,2587504200,706743480,628272720,1089221660,1291810380,14369963960,6419226420,1514540940,4689652320,12280611440,-3457518075,84546840,3821455200,252422460,60665908,114462482,5391238380]⟩,⟨[Xef,X0,Xp,Xz,Xg,X6,X3,X1e,X2,Xm,Xf,X14,X2a,Xb,X2l,X6w,Xkx,X5b],[60,2587504200,706743480,628272720,10880686340,6419226420,1514540940,2990557990,1901683050,2787969270,7702112160,-3457518075,84546840,1033485930,252422460,60665908,114462482,5391238380]⟩,⟨[Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2,Xf,X14,X2a,Xb,X2l,X6w,Xit],[20,qC7,qC8,qC9,755897785,3532592200,1797079460,1958912280,2139742140,qD0,1563217440,4364450180,-1152506025,qD8,1273818400,qD9,qE0,40863291]⟩,⟨[Xef,X0,Xp,Xz,Xg,X6,X3,X1e,X2,Xm,Xf,X14,X2a,Xb,X2l,X6w,Xic,X5b],[380,16387526600,4476042040,3979060560,67957159470,40655100660,9592092620,17604804980,9754743010,19946388350,46490794040,-21897614475,535463320,4256161250,1598675580,422371578,114462482,34144509740]⟩,⟨[Xef,X0,Xp,Xz,Xg,X6,X3,X1e,X2,Xm,Xf,X14,X2a,Xb,X2l,X6w,Xhy,X5b],[400,17250028000,4711623200,4188484800,72919450540,42794842800,10096939600,19555511660,12677887000,18586461800,51347414400,-23050120500,563645600,6889906200,1682816400,480747708,57231241,35941589200]⟩,⟨[Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X1g,Xq,Xm,Xf,X14,X2a,X28,X2l],[4,qA0,qA3,qA4,549218746,1988542708,74300544,181917598,qA2,qA1,8880500,81230260,118448338,1497396376,-276209465,qA6,qF0,qA5]⟩,⟨[Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X1g,Xq,Xm,Xf,X14,X2a,X28,X1o,X3p],[4,qA0,qA3,qA4,549218746,1988542708,74300544,181917598,qA2,8880500,81230260,118448338,1497396376,-276209465,qA6,qF0,qA1,qA5]⟩,⟨[Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X1g,Xm,Xf,Xee,X16,X4t,X9c,X28,X3p],[4,qA0,qA3,qA4,808874956,74300544,222532728,qA2,qA1,8880500,240293728,826332240,81230260,508603616,-276209465,qA6,qF0,qA5]⟩,⟨[Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,Xm,Xf,Xee,X16,X4t,X9c,X4v,X28,X3p],[12,qB0,qA7,qA8,2604234868,436033632,454466184,qB6,qA9,720881184,2461235720,qE4,1543571848,-864150395,qB2,8880500,qD2,qB3]⟩,⟨[Xef,X0,Xp,Xz,Xc,X1,X6,X3,X2k,X8,Xk,Xl,Xm,X4t,X9c,X4v,Xh2,X3p],[4,qA0,qA3,qA4,102043740,22192200,qA2,qA1,qG8,qB7,qC3,615112612,qE3,-438994359,qA6,7783484,989642296,qA5]⟩,⟨[Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2k,X2,Xf,X4t,X9c,Xb,Xj1,X3p],[4,qA0,qA3,qA4,133666718,1173527480,qD7,qC3,qA2,qA1,qB9,qC0,1223146816,qB1,qA6,qC1,qB5,qA5]⟩]
private theorem K0:FQ.allOk 17 Cc=true:=by decide +kernel
@[reducible] private noncomputable def Cd:List FQ.C:=[⟨[Xef,X0,Xp,Xz,Xc,X5,X6,X3,X2k,X8,Xk,Xl,Xm,Xf,X4t,X9c,X7g,X3p],[4,qA0,qA3,qA4,49153014,556065272,qA2,qA1,qE4,qB7,qB8,125911372,qB8,289128736,qB1,qA6,qB5,qA5]⟩,⟨[Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2,Xl,Xf,X4t,X9c,Xb,X96,Xj2,X3p],[4,qA0,qA3,qA4,706518440,142825830,216654066,qA2,qA1,qC0,216590062,qG8,qB1,qA6,qC1,175128390,qB5,qA5]⟩,⟨[Xef,X0,Xp,Xz,Xc,X1,X6,X3,X2k,X8,Xk,Xl,Xm,X4t,X9c,X4v,X6h,X3p],[300,12937521000,3533717400,3141363600,6416227630,23931366660,32096132100,7572704700,58044435480,4340985600,11870845200,46133445900,29383684200,-16842889615,422734200,88940152,742231722,1262112300]⟩,⟨[Xef,X0,Xp,Xz,Xc,X1,X6,X3,X2k,X8,Xk,Xl,Xm,Xf,X4t,X9c,X6w,X3p],[4,qA0,qA3,qA4,138209246,144448288,qA2,qA1,817265820,qB7,qC3,503864180,qE3,55624216,qB1,qA6,qB5,qA5]⟩,⟨[Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X1g,Xm,Xf,Xee,X16,X69,X77,X28,X3p],[4,qA0,qA3,qA4,808874956,74300544,222532728,qA2,qA1,8880500,240293728,826332240,81230260,508603616,276209465,qA6,qF0,qA5]⟩,⟨[Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,Xm,Xf,Xee,X16,X69,X77,X4v,X28,X3p],[12,qB0,qA7,qA8,2604234868,436033632,454466184,qB6,qA9,720881184,2461235720,qE4,1543571848,864150395,qB2,8880500,qD2,qB3]⟩,⟨[Xef,X0,Xp,Xz,Xc,X1,X6,X3,X2k,X8,Xk,Xl,Xm,X69,X77,X4v,Xh2,X3p],[4,qA0,qA3,qA4,102043740,22192200,qA2,qA1,qG8,qB7,qC3,615112612,qE3,438994359,qA6,7783484,989642296,qA5]⟩,⟨[Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2k,X2,Xf,X69,X77,Xb,Xj1,X3p],[4,qA0,qA3,qA4,133666718,1173527480,qD7,qC3,qA2,qA1,qB9,qC0,1223146816,230501205,qA6,qC1,qB5,qA5]⟩,⟨[Xef,X0,Xp,Xz,Xc,X5,X6,X3,X2k,X8,Xk,Xl,Xm,Xf,X69,X77,X7g,X3p],[4,qA0,qA3,qA4,49153014,556065272,qA2,qA1,qE4,qB7,qB8,125911372,qB8,289128736,230501205,qA6,qB5,qA5]⟩,⟨[Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2,Xl,Xf,X69,X77,Xb,X96,Xj2,X3p],[4,qA0,qA3,qA4,706518440,142825830,216654066,qA2,qA1,qC0,216590062,qG8,230501205,qA6,qC1,175128390,qB5,qA5]⟩,⟨[Xef,X0,Xp,Xz,Xc,X1,X6,X3,X2k,X8,Xk,Xl,Xm,X69,X77,X4v,X6h,X3p],[300,12937521000,3533717400,3141363600,6416227630,23931366660,32096132100,7572704700,58044435480,4340985600,11870845200,46133445900,29383684200,16842889615,422734200,88940152,742231722,1262112300]⟩,⟨[Xef,X0,Xp,Xz,Xc,X1,X6,X3,X2k,X8,Xk,Xl,Xm,Xf,X69,X77,X6w,X3p],[4,qA0,qA3,qA4,138209246,144448288,qA2,qA1,817265820,qB7,qC3,503864180,qE3,55624216,230501205,qA6,qB5,qA5]⟩,⟨[Xef,X0,Xp,Xc,X6,Xe,X3,X8,X1g,Xl,X87,X7c,Xy,X2l,Xi,Xo,Xrd,X96],[6,qG9,qF8,1327224872,252178528,389744114,qE5,qF9,qD1,359533792,548888423,qI4,qG0,qF1,179506038,qD3,2480220766,1257623222]⟩,⟨[Xef,X0,Xp,Xc,X1,X6,Xe,X3,X8,X87,X7c,Xy,X2l,Xi,Xo,Xrd,X96,X7g],[6,qG9,qF8,1634220147,130825700,322229884,319692758,qE5,qF9,548888423,qI4,qG0,qF1,819245254,qD3,3040631614,1257623222,qE0]⟩,⟨[Xef,X0,Xp,Xc,X1,X6,Xe,X3,X8,X87,X7c,Xy,X2l,Xi,Xo,Xrd,X96,X6h],[12,qB0,qA7,3268440294,28146880,527707508,qF2,qA9,qC4,1302093301,qB2,qA8,qB3,1171481468,1875860928,6665024528,1931485144,qD1]⟩,⟨[Xef,X0,Xp,Xc,X6,Xe,X3,X8,Xl,X87,X7c,Xy,X2l,Xi,Xo,Xrd,X96,X6w],[6,qG9,qF8,1531541327,205477624,436445018,qE5,qF9,102678820,665640683,qI4,qG0,qF1,249557394,qD3,3274136134,1024118702,qE0]⟩,⟨[Xef,X0,Xp,Xc,X1,X6,X3,X1w,X87,X7c,Xy,X2l,Xi,Xds,X41,X7m,X28,Xsj],[4,qA0,qA3,872826032,200994956,qA2,qA1,1923660376,116752261,qA6,qA4,qA5,qI3,qC3,1531877920,qB9,qC5,35522000]⟩,⟨[Xeg,Xy,X1k,X1,Xd,X6,Xe,X4,Xa,X8,Xr,X1w,X37,X1o,Xh,Xh7,X2g,Xol],[1,11779058,10471212,287984295,261292620,106987106,1,25242349,5837613,qF0,25663433,130658311,43125070,201457043,62713324,1409114,156321745,4207041]⟩,⟨[Xeg,Xy,X1k,X9,X1,X6,Xe,X4,Xa,X2,Xr,X37,X1o,Xh,Xh7,X2g,Xmo,X53],[12,qA7,qA8,qH0,144657680,qH1,qD6,qA9,qC6,qC4,1528582080,qB0,3462751004,576917468,qB2,qC2,130658311,qB3]⟩,⟨[Xeg,Xy,X1,X6,Xe,X4,Xa,X17,X2,Xr,X37,X1o,Xh,X14,X5g,X2g,X18,X53],[12,qA7,320300100,qH1,qD6,qA9,qC6,qH0,qC4,1352939660,qB0,3462751004,qF3,qD4,qB2,qC2,qA8,qB3]⟩,⟨[Xeg,Xy,X1k,X1,X6,Xe,X4,Xa,X17,X2,Xr,Xh,X14,X5g,X2g,X6v,X1s,X53],[12,qA7,qA8,320300100,qH1,qD6,qA9,qC6,qH0,qC4,1352939660,qF3,qD4,qB2,qC2,3462751004,-517500840,qB3]⟩,⟨[Xeg,Xy,X1k,X1,X6,Xe,X4,Xa,X17,X2,Xr,Xh,X14,X5g,X2g,X8o,X2n,X53],[12,qA7,qA8,320300100,qH1,qD6,qA9,qC6,qH0,qC4,1352939660,qF3,qD4,qB2,qC2,-3290250724,qA0,qB3]⟩,⟨[Xeg,Xy,X1k,X1,X6,Xe,X4,Xa,X17,X2,Xr,Xh,X14,X5g,X2g,Xdp,Xc2,X53],[12,qA7,qA8,320300100,qH1,qD6,qA9,qC6,qH0,qC4,1352939660,qF3,qD4,qB2,qC2,2945250164,qB0,qB3]⟩,⟨[Xeg,X1k,X9,X1,X6,Xe,X4,Xa,X2,Xr,X37,X1o,Xh,Xqf,Xtg,Xj,X53,X2g],[12,qA8,qH0,144657680,qH1,qD6,qA9,qC6,qC4,1528582080,qB0,3462751004,576917468,130658311,qB2,qA7,qB3,qC2]⟩,⟨[Xeg,X0,X9,X1,Xg,X6,Xe,X4,Xa,X8,X30,Xv,X3o,X1v,Xmp,Xt6,Xht,X119],[6,qG9,376279944,514151966,203906973,380606014,261316628,qE5,qD1,qF9,468965232,-159860414,526374887,925869102,qF8,qG0,qI4,qF1]⟩,⟨[Xeg,X0,Xy,X5,X7,Xe,X4,Xa,X8,Xh,X1v,X7b,X18,X9q,Xm5,Xn3,Xo,Xyj],[12,qB0,qA7,3287068756,398790076,1682635360,qA9,qC6,qC4,qF3,1851738204,-369930733,qA8,qB2,qB3,3558496288,1875860928,3480006312]⟩]
private theorem K2:FQ.allOk 17 Cd=true:=by decide +kernel
@[reducible] private noncomputable def Ce:List FQ.C:=[⟨[Xef,X0,Xp,X5,X7,Xe,X3,Xa,X8,Xre,Xl,X7c,Xy,X2l,Xds,Xo,Xh2,X1fo,X92],[3,qF4,qG1,1297270105,167626507,488587828,qG2,qE0,qD2,585200717,391926936,qI5,qG3,qG4,468965235,468965232,585200717,585200717,1658989259]⟩,⟨[Xeg,Xy,X1k,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X37,X1o,Xh,Xb3,Xh7,X9v,Xol],[20,qC8,qC9,2932327684,1985237772,qG5,qE6,qD5,qD0,qB9,qE7,qG6,qC7,2573259428,qE1,181985179,qD8,qC2,qD9]⟩,⟨[Xeg,Xy,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X37,X1o,Xh,X14,X5g,X9v,X18,X53],[20,qC8,2932327684,1985237772,qG5,qE6,qD5,qD0,qB9,qE7,qG6,qC7,2573259428,qE1,qE8,qD8,qC2,qC9,qD9]⟩,⟨[Xeg,Xy,X1k,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X14,X5g,X9v,X6v,X1s,X53],[20,qC8,qC9,qE1,1678061204,730971292,qG5,qE6,qD5,qD0,qB9,qE7,qG6,qE8,qD8,qC2,2573259428,-862501400,qD9]⟩,⟨[Xeg,Xy,X1k,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X14,X5g,X9v,X8o,X2n,X53],[60,706743480,628272720,3762799440,5034183612,2192913876,4069047672,1407565956,5011660464,1514540940,qE4,868197120,3126434880,799596057,84546840,7195482552,-6857276884,qC7,252422460]⟩,⟨[Xeg,Xy,X1k,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,Xh,X14,X5g,X9v,Xdp,Xc2,X53],[20,qC8,qC9,2932327684,1985237772,qG5,qE6,qD5,qD0,qB9,qE7,qG6,qE1,qE8,qD8,qC2,qI6,qC7,qD9]⟩,⟨[Xeg,X1k,X1,X6,X4,Xa,X2,X2f,X37,X1o,Xh,Xjn,X46,Xbr,Xqf,Xtg,Xj,X53,X9v],[6,qG0,1531254323,382244251,qE5,qD1,qF9,qC1,qG9,361909466,804539042,259678391,519500788,168580707,66148274,qI4,qF8,qF1,qC1]⟩,⟨[Xeg,Xy,X1k,X1,Xd,X6,X4,X5y,X2,Xr,X2f,X37,Xh,X46,Xbr,X4r,Xtg,X69,X53],[4,qA3,qA4,1215820692,574507940,qA2,qA1,qC5,qB7,439476004,qC5,qA0,361343128,444745788,87139380,802838680,qA6,177359217,qA5]⟩,⟨[Xeg,Xy,X1k,X1,Xd,X6,X4,X5y,X2,Xr,X2f,X37,Xh,X46,Xbr,X4r,Xxz,X2l,X53],[4,qA3,qA4,1215820692,574507940,qA2,qA1,qC5,qB7,439476004,qC5,qA0,361343128,444745788,87139380,802838680,160449849,qA6,qA5]⟩,⟨[Xeg,Xy,X1k,X1,Xd,X6,X4,X5y,X2,Xr,X2f,X37,Xh,X46,Xbr,X4r,X70,X5g,X53],[4,qA3,qA4,1215820692,574507940,qA2,qA1,qC5,qB7,439476004,qC5,qA0,361343128,444745788,87139380,802838680,160449849,qA6,qA5]⟩,⟨[Xeg,X0,X1,X6,Xe,X4,Xa,X17,X2,Xr,X1o,Xh,Xv,Xj,Xdo,Xsh,Xv5,X8v,Xm5],[3,qF4,80075025,qF5,qF6,qG2,qE0,qI8,qD2,338234915,736312541,188139972,qD4,qG1,qG3,qB4,qI5,qB4,qG4]⟩,⟨[Xeg,X0,X1,X6,Xe,X4,Xa,X17,X2,Xr,X1o,Xh,Xv,Xj,Xdo,Xv5,X8v,Xsh,Xm5],[3,qF4,80075025,qF5,qF6,qG2,qE0,qI8,qD2,338234915,736312541,188139972,qD4,qG1,qG3,qI5,qB4,qB4,qG4]⟩,⟨[Xeg,X0,X9,X1,X6,Xe,X4,Xa,X2,Xr,X1o,Xh,Xv,Xsi,X7n,X18,Xth,X8v,Xv6],[3,qF4,qI8,36164420,qF5,qF6,qG2,qE0,qD2,382145520,736312541,144229367,qD4,qB4,qG1,qG3,qI5,qB4,qG4]⟩,⟨[Xeg,X0,X9,X1,X6,Xe,X4,Xa,X2,Xr,X1o,Xh,Xv,X7n,X18,Xth,X8v,Xsi,Xv6],[3,qF4,qI8,36164420,qF5,qF6,qG2,qE0,qD2,382145520,736312541,144229367,qD4,qG1,qG3,qI5,qB4,qB4,qG4]⟩,⟨[Xeg,X0,X9,X1,X6,Xe,X4,Xa,X2,Xr,Xh,Xv,X1v,X7n,X9b,Xht,X8v,X14t,Xqg],[3,qF4,qI8,36164420,qF5,qF6,qG2,qE0,qD2,382145520,144229367,qD4,462934551,qG1,qG3,qI5,qB4,qB4,qG4]⟩,⟨[Xeg,X0,X1k,X5,X3i,X7,Xe,X4,Xa,X8,X2f,X1o,Xh,X7k,X29,X4t,Xj,Xqq,X53],[12,qB0,qA8,3912355732,1153961168,398790076,1682635360,qA9,qC6,qC4,qB8,1706758084,qF3,1700758168,-1779248144,500070845,qA7,qB2,qB3]⟩,⟨[Xeg,X0,Xy,X1k,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X1o,X29,Xa5,X3p,Xv6],[20,qC7,qC8,qC9,qE1,1678061204,730971292,qG5,qE6,qD5,qD0,qB9,qE7,qG6,qI6,qG7,qE8,qD8,qD9]⟩,⟨[Xeg,X0,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X1o,X29,Xnh,Xj,Xdo,X5i,Xqg],[20,qC7,qE1,1678061204,730971292,qG5,qE6,qD5,qD0,qB9,qE7,qG6,qI6,qG7,qE8,qC8,qC9,qD8,qD9]⟩,⟨[Xeg,X0,Xy,X5,X3i,X7,Xe,X4,Xa,X8,X2f,X1o,Xh,X29,X7b,X18,X9q,Xm5,Xwr],[12,qB0,qA7,3912355732,2854719336,398790076,1682635360,qA9,qC6,qC4,qB8,5108274420,qF3,-3480006312,500070845,qA8,qB2,qB3,3401516336]⟩,⟨[Xeg,X0,Xy,X9,X1,X6,X4,Xa,X8,X29,X1v,X7b,X18,X9q,Xm5,Xn3,Xi,Xo,X1p8],[4,qA0,qA3,250853296,1003833636,qA2,qA1,qC5,qB7,qD6,1662512580,-113748945,qA4,qA6,qA5,qD5,qI3,qB8,qD6]⟩,⟨[Xeg,X0,Xy,X9,X1,X6,X4,Xa,X8,X1o,X29,X7b,X18,X9q,Xm5,Xi,Xo,X1l4,Xzo],[4,qA0,qA3,250853296,1003833636,qA2,qA1,qC5,qB7,8040908,-312643488,95070241,qA4,qA6,qA5,qI3,qB8,qC0,qF7]⟩,⟨[Xeg,X0,Xy,X9,X1,X6,Xe,X4,Xa,X17,X1o,X29,X7b,X18,X9q,Xm5,Xi,X2d,Xra],[20,qC7,qC8,qE1,1678061204,qE6,qD5,qD0,qB9,3126434880,qI6,qG7,qE8,qC9,qD8,qD9,311173668,qE7,qC2]⟩,⟨[Xeg,X0,Xy,X1,X6,Xe,X4,Xa,X8,X1o,Xh,X29,X7b,X18,X9q,Xm5,X1j,Xpd,Xo],[20,qC7,qC8,2932327684,qE6,qD5,qD0,qB9,qE7,qI6,qE1,qG7,qE8,qC9,qD8,qD9,-943092812,qG7,3126434880]⟩,⟨[Xeg,X0,X1k,X9,X1,X6,X4,X5y,X2f,Xh,X49,X29,Xu,X1v,X4g,Xj,X2l,Xbi,X53],[12,qB0,qA8,423950492,1546428984,qB6,qA9,26641500,480587456,2006227292,1433927116,4064884672,427304456,4245799084,-828628395,qA7,qB2,qD2,qB3]⟩,⟨[Xeg,X0,X1k,X5,X3i,X6,X4,X2,X49,Xu,X1v,X4g,Xj,X2l,Xb,Xhh,X53,Xs2,Xpb],[44,1897503080,460733328,3573967944,5293204180,4707432708,1110663356,3439078368,1315907776,4403484964,1526075644,-1251238395,518278552,62001016,2802400480,1345480852,185109804,6766255736,256854972]⟩,⟨[Xeg,X0,X1k,X1,X6,X4,X2,Xh,X29,X1v,X4g,Xj,X2l,Xb,Xl8,Xhh,Xal,X53,Xbc],[4,qA0,qA4,1345120339,qA2,qA1,qC0,1209667081,553197278,1723640624,qB1,qA3,qA6,qC1,247434575,189010443,qB5,qA5,828227474]⟩,⟨[Xeg,X0,X1k,Xc,X3i,X6,X4,X2,X49,X29,X1v,X4g,Xj,X2l,Xb,X34,Xil,X53,Xi],[12,qB0,qA8,1202926058,237416904,qB6,qA9,qD3,1419038044,3669440448,qI7,-691503615,qA7,qB2,qE9,657832290,qD1,qB3,5554378422]⟩,⟨[Xeg,X0,X1k,X9,X5,X6,X4,X2,Xh,X49,X29,X1v,X4g,Xj,X2l,Xb,Xff,Xfg,X53],[12,qB0,qA8,1089437872,2034964080,qB6,qA9,qD3,6230996652,2590473028,6946328496,5382503084,-1041760395,qA7,qB2,qE9,1175347368,qC6,qB3]⟩,⟨[Xeg,X0,Xy,X1k,X9,X1,X6,X4,X5y,X2f,Xh,X49,X29,Xu,X1v,X70,Xjx,Xbi,X53],[12,qB0,qA7,qA8,423950492,1546428984,qB6,qA9,26641500,480587456,2006227292,1433927116,4064884672,427304456,4245799084,828628395,qB2,qD2,qB3]⟩,⟨[Xeg,X0,Xy,X1k,X9,X5,X6,X4,X2,Xh,X29,Xu,X1v,X70,Xjx,Xb,Xl8,Xal,X53],[12,qB0,qA7,qA8,155419792,2545819736,qB6,qA9,qD3,116032516,831364360,1656454948,qI7,691503615,qB2,qE9,481107580,qD1,qB3]⟩,⟨[Xeg,X0,Xy,X1k,Xc,X6,X4,X2,Xh,X49,X29,Xu,X2u,X1v,X70,Xjx,Xb,Xil,X53],[12,qB0,qA7,qA8,545093768,qB6,qA9,qD3,1078247676,222139528,316161804,954574614,479740806,qI7,691503615,qB2,qE9,qD1,qB3]⟩,⟨[Xeg,X0,Xy,X1k,X9,X5,X6,X4,X2,Xh,X49,X29,X1v,X70,Xjx,Xb,Xff,Xfg,X53],[12,qB0,qA7,qA8,1089437872,2034964080,qB6,qA9,qD3,6230996652,2590473028,6946328496,5382503084,1041760395,qB2,qE9,1175347368,qC6,qB3]⟩]
private theorem K1:FQ.allOk 18 Ce=true:=by decide +kernel
@[reducible] private noncomputable def Cf:List FQ.C:=[⟨[Xeg,X0,Xy,X1k,X9,X1,X6,X4,X5y,X2f,Xh,X49,X29,Xu,X1v,X5g,Xa6,Xbi,X53],[12,qB0,qA7,qA8,423950492,1546428984,qB6,qA9,26641500,480587456,2006227292,1433927116,4064884672,427304456,4245799084,qB2,828628395,qD2,qB3]⟩,⟨[Xeg,X0,Xy,X1k,X9,X5,X6,X4,X2,Xh,X29,Xu,X1v,X5g,Xa6,Xb,Xl8,Xal,X53],[12,qB0,qA7,qA8,155419792,2545819736,qB6,qA9,qD3,116032516,831364360,1656454948,qI7,qB2,691503615,qE9,481107580,qD1,qB3]⟩,⟨[Xeg,X0,Xy,X1k,Xc,X6,X4,X2,Xh,X49,X29,Xu,X2u,X1v,X5g,Xa6,Xb,Xil,X53],[12,qB0,qA7,qA8,545093768,qB6,qA9,qD3,1078247676,222139528,316161804,954574614,479740806,qI7,qB2,691503615,qE9,qD1,qB3]⟩,⟨[Xeg,X0,Xy,X1k,X9,X5,X6,X4,X2,Xh,X49,X29,X1v,X5g,Xa6,Xb,Xff,Xfg,X53],[12,qB0,qA7,qA8,1089437872,2034964080,qB6,qA9,qD3,6230996652,2590473028,6946328496,5382503084,qB2,1041760395,qE9,1175347368,qC6,qB3]⟩,⟨[Xeg,Xy,X1k,X9,X1,X6,Xe,X4,Xa,X8,Xk,X2f,X49,X29,Xu,X7r,X1s,X5i,Xy0],[42,494720436,439790904,3473381378,3057651585,2104730649,2388727845,1060178658,245179746,607737984,6585527502,4383680250,839421770,-1865414940,186880593,-2418686186,-1811252940,59182788,176695722]⟩,⟨[Xeg,Xy,X1k,X9,X1,X6,Xe,X4,Xa,X8,Xk,X2f,X49,X29,Xu,X8o,X2n,X5i,Xy0],[42,494720436,439790904,3473381378,3057651585,2104730649,2388727845,1060178658,245179746,607737984,6585527502,4383680250,839421770,-1865414940,186880593,-1814935206,603750980,59182788,176695722]⟩,⟨[Xeg,Xy,X1k,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X29,Xu,Xdp,Xc2,X5i,Xy0],[6,qF8,qG0,376279944,556724765,645742618,193679152,300675807,341246835,qE5,qD1,qF9,qC0,-506322640,qE8,86776178,qG9,qI4,qF1]⟩]
private theorem K6:FQ.allOk 18 Cf=true:=by decide +kernel
@[reducible] private noncomputable def Cg:List FQ.C:=[⟨[Xeg,Xy,X1k,X1,X5,X6,Xe,X4,Xa,X2,X2f,X20k,X2py,X37,X1o,Xh,Xb3,Xh7,X9v,X53],[60,706743480,628272720,8796983052,5376915236,1407565956,5011660464,1514540940,qE4,868197120,2547636800,4647845752,4647845752,2587504200,7719778284,3762799440,545955537,84546840,7195482552,252422460]⟩,⟨[Xeg,X0,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X1o,Xv,Xj,Xdo,Xv5,X9m,X1p6,Xm5],[10,qH2,qH3,qH4,qH5,qH6,qH7,qF7,qH8,qI9,qH9,qI0,855379014,qI1,117790580,qI2,qJ0,qB4,qB4,qJ1]⟩,⟨[Xeg,X0,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X1o,Xv,X7n,X18,Xth,X9m,X1p7,Xv6],[10,qH2,qH3,qH4,qH5,qH6,qH7,qF7,qH8,qI9,qH9,qI0,855379014,qI1,117790580,qI2,qJ0,qB4,qB4,qJ1]⟩,⟨[Xeg,X0,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X1o,Xv,X7n,X9b,Xht,X9m,X1l2,Xqg],[10,qH2,qH3,qH4,qH5,qH6,qH7,qF7,qH8,qI9,qH9,qI0,855379014,qI1,117790580,qI2,qJ0,qB4,qB4,qJ1]⟩,⟨[Xeg,X0,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,Xv,X1v,X7n,X9b,Xht,X9m,X1gg,Xqg],[10,qH2,qH3,qH4,qH5,qH6,qH7,qF7,qH8,qI9,qH9,qI0,qI1,343868078,117790580,qI2,qJ0,qB4,qB4,qJ1]⟩,⟨[Xeg,X0,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X1o,Xv,X1l2,X7n,X9b,Xht,X9m,Xqg],[10,qH2,qH3,qH4,qH5,qH6,qH7,qF7,qH8,qI9,qH9,qI0,855379014,qI1,qB4,117790580,qI2,qJ0,qB4,qJ1]⟩,⟨[Xeg,X0,X9,X1,X3i,X6,Xe,X4,Xa,X8,X2f,X30,X1o,Xh,Xv,Xpe,Xpf,Xht,X9m,X119],[1,43125070,23670795,92021960,71253420,33767309,73219798,25242349,5837613,qF0,17747660,51539382,23690643,39042529,32690651,11779058,10471212,1409114,22250270,4207041]⟩,⟨[Xeg,X9,X1,X6,Xe,X4,Xa,X2,Xr,X37,Xh,Xv,Xmq,Xot,X6v,Xvz,Xpg,X8v,X14t,Xc4],[3,qI8,36164420,qF5,qF6,qG2,qE0,qD2,382145520,qF4,144229367,qD4,qG1,qG3,85140987,qG4,qI5,287129747,195136691,12682026]⟩,⟨[Xeg,X9,X1,Xg,X6,Xe,X4,Xa,X8,X30,Xv,X3o,Xot,X6v,Xvz,Xpg,X4j,Xik,Xc4,X1s],[6,376279944,463423862,153178869,380606014,261316628,qE5,qD1,qF9,468965232,-159860414,526374887,qG0,170281974,qF1,qI4,qF8,113311764,25364052,-258750420]⟩,⟨[Xeg,X9,X1,Xg,X6,Xe,X4,Xa,X8,X30,Xv,X3o,Xot,Xvz,Xpg,X4j,Xik,Xc4,X8o,X2n],[6,376279944,463423862,153178869,380606014,261316628,qE5,qD1,qF9,468965232,-159860414,526374887,qG0,qF1,qI4,qF8,113311764,25364052,-84031834,86250140]⟩,⟨[Xeg,X9,X1,X6,Xe,X4,Xa,X8,X30,X37,Xh,Xv,X3o,Xot,Xy1,X1gh,Xc4,X4j,X8v,Xc2],[3,114695313,191844826,qF5,qF6,qG2,qE0,qD2,234482616,44234223,73444659,qD4,226465114,qG3,qG4,qI5,qF1,qG1,44095662,85140987]⟩]
private theorem K4:FQ.allOk 19 Cg=true:=by decide +kernel
@[reducible] private noncomputable def Ch:List FQ.C:=[⟨[Xeg,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X37,Xv,Xj,Xpe,Xpf,X6v,Xy1,X12z,X9m,X130],[10,qH3,qH4,qH5,qH6,qH7,qF7,qH8,qI9,qH9,qI0,qH2,qI1,49105167,68685413,qI2,1286629714,qJ1,qJ0,257538353,42273420]⟩,⟨[Xeg,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X37,Xv,Xpe,Xpf,X1l3,X6v,Xy1,X12z,X9m,Xv7],[7,438993268,528395221,177271685,415796028,183858095,565051654,176696443,40863291,101289664,364750736,301875490,333860693,82453406,53784711,19513773,979209067,29449287,9863798,195136691,49105167]⟩,⟨[Xeg,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X37,Xv,Xpe,Xpf,X6v,X1bb,Xpg,Xv7,X20j,X9m],[1,62713324,69888799,17862883,53803200,28130853,78856254,25242349,5837613,qF0,52107248,43125070,43963563,11779058,10471212,134290777,4207041,1409114,11678551,3264469,26477612]⟩,⟨[Xeg,X9,X1,X3i,X6,Xe,X4,Xa,X8,X2f,X1w,X30,X37,Xv,Xpe,Xpf,X6v,X1bb,Xpg,Xv7,X9m],[13,815273212,908554387,769535987,406231862,984600529,328150537,75888969,188109376,607299837,121592319,44345421,560625910,612057092,153127754,136125756,1745780101,54691533,18318482,109383066,344208956]⟩]
private theorem K7:FQ.allOk 20 Ch=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashG128x68p4d70966041:MixRules62 .aux 128 ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have y:=h.q.hX
  have u1:=h.q.hv.1
  have u3:=h.q.hr
  have u4:=h.q.hv.2
  have u5:=h.limit
  have u8:=h.pay.pole.1
  have v1:=h.q.hi
  have v4:=h.q.he.1
  have v5:=h.q.he.2
  have v8:=h.pay.pos
  have y2:=hz.hw
  have y4:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,l,y7,y8⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩
  ·rcases compatibleZero67x0 (mix) j (by decide) with ⟨s,u7,v0,y5⟩|⟨s,u7,v0,y5,w0⟩;exact FQ.f16 K3 0 ζ m v1 h.bi h.so h.cz v8 u8 un ue ezr erz j l y7 y8 y5;exact FQ.f16 K3 1 ζ m v1 h.bi h.so v8 u8 un ue ezr erz j l y7 y8 y5 w0
  ·rcases h.fix with s|⟨s,u7,v0⟩;rcases compatibleZero67x1 (mix) j (by decide) with ⟨u0,t⟩|⟨u0,t,v7⟩;rcases h.zeros60 with ⟨u2,o⟩|⟨u2,o⟩|⟨u2,o,y1,v2⟩|⟨u2,o,y1,v2⟩|⟨u2,o,y1,v2⟩|⟨u2,o,y1,v2⟩|⟨u2,o,y1,v2⟩;exact FQ.f1 Yd 0 s u2;exact q0 K0 0 ζ m n y u1 u4 h.bi h.cz u5 ut rb ez ezr j l s t o;rcases h.zero67plus with x|x|x|x|⟨x,v9⟩|x|x|x;exact FQ.f1 Yd 0 s x;exact FQ.f3 Y14 0 o x;exact q0 K0 1 ζ m n y u1 h.bi h.cz u8 un ezr erz y2 j l t y1 v2 x;exact q0 K0 2 ζ m n y v4 u1 u3 h.bi h.cz u5 ut ez erz j l s t x;exact q0 K0 3 ζ m n y u1 u4 h.bi h.cz u5 u8 un ezr erz y2 j l t v9;exact q0 K0 4 ζ m n y v4 u1 u4 u3 h.bi h.cz ut erz j l s t y1 x;exact q0 K0 5 ζ m n y u1 u4 u3 h.bi h.cz u5 ut ezr erz j l s t x;exact q0 K0 6 ζ m n y v4 u1 u4 u3 h.bi h.cz u5 ut erz j l s t x;rcases h.zero66 with x|x|x|x;exact FQ.f1 Yd 0 s x;exact FQ.f3 Y14 0 o x;rcases h.zero67plus with d|d|d|d|⟨d,v3⟩|d|d|d;exact FQ.f1 Yd 0 s d;exact FQ.f3 Y14 0 o d;exact q0 K0 7 ζ m n y v1 u3 h.bi h.cz u8 un ezr erz j l t v2 x d;exact q0 K0 8 ζ m n y v4 u1 u4 u3 h.bi h.cz u5 ut erz j l s t d;exact q0 K0 9 ζ m n y u1 u4 u3 h.bi h.cz u5 ut erz j l s t x v3;exact q0 K0 10 ζ m n y u1 u4 u3 h.bi h.cz ut erz j l s t v2 x d;exact q0 K0 11 ζ m n y u1 u4 u3 h.bi h.cz u5 ut erz j l s t x d;exact q0 K0 6 ζ m n y v4 u1 u4 u3 h.bi h.cz u5 ut erz j l s t d;exact q0 K0 12 ζ m n y v5 v1 u1 h.bi h.cz u8 un ezr erz j l t v2 x;exact q0 K0 13 ζ m n y u1 u4 u3 h.bi h.cz ut ez erz j l s t y1 v2;rcases h.noGPay with x|⟨x,v9⟩|x;exact FQ.f8 Y17 0 v4 u1 u4 h.b0 h.so az y2 j x;exact FQ.f1 Yd 0 s x;rcases h.alignedZero73 u2 o with ⟨d,alignedPay⟩|⟨⟨d,v3⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with u6|u6;exact q0 K0 14 ζ m n y v4 u1 u3 h.bi h.cz ut erz j l s t v2 d u6;exact q0 K0 2 ζ m n y v4 u1 u3 h.bi h.cz u5 ut ez erz j l s t u6;rcases alignedPay with u6|⟨u6,y6⟩;exact q0 K0 15 ζ m n y u3 h.bi h.cz re ut ezr erz j l s t v2 v3 u6;exact q0 K0 16 ζ m n y u1 u4 u3 h.bi h.cz u5 ut ez erz j l s t y6;exact q0 K0 17 ζ m n y v4 u1 u4 u3 h.bi h.cz ut erz j l s t v2 d;rcases alignedPay with u6|u6;exact q0 K0 18 ζ m n y u3 h.bi h.cz re ut ezr erz j l s t v2 d u6;exact q0 K0 19 ζ m n y u1 u4 u3 h.bi h.cz u5 ut ez erz j l s t u6;rcases alignedPay with u6|u6;exact q0 K0 20 ζ m n y u1 u3 h.bi h.cz u8 un ezr erz j l t v2 d u6;exact q0 K0 6 ζ m n y v4 u1 u4 u3 h.bi h.cz u5 ut erz j l s t u6;rcases h.alignedZero73 u2 o with ⟨x,alignedPay⟩|⟨⟨x,v9⟩,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩;rcases alignedPay with d|d;exact q0 K0 21 ζ m n y v4 u1 u3 h.bi h.cz ut erz j l s t v2 x d;exact q0 K0 8 ζ m n y v4 u1 u4 u3 h.bi h.cz u5 ut erz j l s t d;rcases alignedPay with d|⟨d,v3⟩;exact q0 K0 22 ζ m n y u3 h.bi h.cz re ut ezr erz j l s t v2 v9 d;exact q0 K0 16 ζ m n y u1 u4 u3 h.bi h.cz u5 ut ez erz j l s t v3;exact q0 K0 23 ζ m n y v4 u1 u4 u3 h.bi h.cz ut erz j l s t v2 x;rcases alignedPay with d|d;exact q0 K0 24 ζ m n y u3 h.bi h.cz re ut ezr erz j l s t v2 x d;exact q0 K0 19 ζ m n y u1 u4 u3 h.bi h.cz u5 ut ez erz j l s t d;rcases alignedPay with d|d;exact q0 K0 25 ζ m n y u3 h.bi h.cz re ut ezr erz j l s t v2 x d;exact q0 K0 6 ζ m n y v4 u1 u4 u3 h.bi h.cz u5 ut erz j l s t d;exact FQ.f16 K3 2 ζ m n y u1 u4 u3 h.bi ut rb ez erz j l s t v7;rcases h.cash67 with u0|⟨u0,t⟩;exact FQ.f1 Yd 1 s u0;rcases compatibleZero67x1 (mix) j (by decide) with ⟨u2,o⟩|⟨u2,o,y1⟩;exact q0 K0 26 ζ m n y v4 u1 u4 u3 h.bi h.cz y4 av ezr erz j l t o;exact q0 K0 27 ζ m n y v4 u1 u4 u3 h.bi y4 av ezr erz j l t o y1
  ·rcases h.noGPay with s|⟨s,u7⟩|s
   ·exact FQ.f8 Y17 1 v4 u1 u4 h.b0 h.so az y2 j s
   ·rcases h.cash67 with u0|⟨u0,t⟩
    ·exact FQ.f1 Yd 1 s u0
    ·obtain ⟨u2,o⟩:=compatibleZero67x2 (mix) j (by decide)
     exact q0 K0 28 ζ m n y u1 u4 u3 h.bi h.cz y4 ezr erz az y2 j l t o
   ·rcases h.zeros60 with ⟨u0,t⟩|⟨u0,t⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩
    ·rcases h.cash67 with u2|⟨u2,o⟩
     ·exact FQ.f1 Yd 1 u0 u2
     ·obtain ⟨x,v9⟩:=compatibleZero67x2 (mix) j (by decide)
      exact q0 K0 29 ζ m n y u1 u4 u3 h.bi h.cz ezr erz az y2 j l s o v9
    ·obtain ⟨u2,o⟩:=compatibleZero67x2 (mix) j (by decide)
     exact q0 K0 30 ζ m n y v5 v1 h.bi h.cz u5 u8 un ez ezr j l s t o
    ·obtain ⟨u2,o⟩:=compatibleZero67x2 (mix) j (by decide)
     exact q0 K0 31 ζ m n y v4 u1 u4 u3 h.bi h.cz u5 ut erz j l u0 u9 o
    ·obtain ⟨u2,o⟩:=compatibleZero67x2 (mix) j (by decide)
     exact q0 K2 0 ζ m n y v5 u1 h.bi h.cz u5 u8 un ez ezr erz j l u9 o
    ·obtain ⟨u2,o⟩:=compatibleZero67x2 (mix) j (by decide)
     exact q0 K2 1 ζ m n y u1 u4 u3 h.bi h.cz ut ez erz j l u0 v7 u9 o
    ·obtain ⟨u2,o⟩:=compatibleZero67x2 (mix) j (by decide)
     exact q0 K2 2 ζ m n y v5 v1 h.bi h.cz u5 u8 un ez ezr j l s u9 o
    ·obtain ⟨u2,o⟩:=compatibleZero67x2 (mix) j (by decide)
     exact q0 K2 3 ζ m n y v5 v1 h.bi h.cz u5 u8 un ez ezr erz j l u9 o
  ·rcases h.noGPay with s|⟨s,u7⟩|s
   ·exact FQ.f8 Y17 2 v4 u1 u4 h.b0 h.so az y2 j s
   ·rcases h.cash67 with u0|⟨u0,t⟩
    ·exact FQ.f1 Yd 1 s u0
    ·obtain ⟨u2,o⟩:=compatibleZero67x3 (mix) j (by decide)
     exact q0 K2 4 ζ m n y u1 u4 u3 h.bi h.cz y4 ezr erz az y2 j l t o
   ·rcases h.zeros60 with ⟨u0,t⟩|⟨u0,t⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩
    ·rcases h.cash67 with u2|⟨u2,o⟩
     ·exact FQ.f1 Yd 1 u0 u2
     ·obtain ⟨x,v9⟩:=compatibleZero67x3 (mix) j (by decide)
      exact q0 K2 5 ζ m n y u1 u4 u3 h.bi h.cz ezr erz az y2 j l s o v9
    ·obtain ⟨u2,o⟩:=compatibleZero67x3 (mix) j (by decide)
     exact q0 K2 6 ζ m n y v5 v1 h.bi h.cz u5 u8 un ez ezr j l s t o
    ·obtain ⟨u2,o⟩:=compatibleZero67x3 (mix) j (by decide)
     exact q0 K2 7 ζ m n y v4 u1 u4 u3 h.bi h.cz u5 ut erz j l u0 u9 o
    ·obtain ⟨u2,o⟩:=compatibleZero67x3 (mix) j (by decide)
     exact q0 K2 8 ζ m n y v5 u1 h.bi h.cz u5 u8 un ez ezr erz j l u9 o
    ·obtain ⟨u2,o⟩:=compatibleZero67x3 (mix) j (by decide)
     exact q0 K2 9 ζ m n y u1 u4 u3 h.bi h.cz ut ez erz j l u0 v7 u9 o
    ·obtain ⟨u2,o⟩:=compatibleZero67x3 (mix) j (by decide)
     exact q0 K2 10 ζ m n y v5 v1 h.bi h.cz u5 u8 un ez ezr j l s u9 o
    ·obtain ⟨u2,o⟩:=compatibleZero67x3 (mix) j (by decide)
     exact q0 K2 11 ζ m n y v5 v1 h.bi h.cz u5 u8 un ez ezr erz j l u9 o
  ·rcases compatibleZero67x4 (mix) j (by decide) with ⟨s,u7,v0⟩|⟨s,u7,v0⟩|⟨s,u7⟩
   ·rcases h.vCases with u0|⟨u0,t,v7,u9,w2,y9⟩
    ·rcases splitGap53 h.q.hp (by decide) 15 with u2|u2;exact FQ.f6 Yq 0 u1 ez kwz j u2;rcases h.uCases with x|⟨x,v9,w1,w3,w4⟩;rcases h.zeros60 with ⟨d,v3⟩|⟨d,v3⟩|⟨d,v3,y0,y3⟩|⟨d,v3,y0,y3⟩|⟨d,v3,y0,y3⟩|⟨d,v3,y0,y3⟩|⟨d,v3,y0,y3⟩;rcases splitGap53 h.modT (by decide) 0 with u6|u6;exact FQ.f2 K5 0 x d u6;rcases step53 w 0 with v6|v6;exact FQ.f16 K3 3 ζ m n v1 h.q.hK h.bi h.cz v8 l s u7 v0 u0 u2 x u6 v6;exact FQ.f16 K3 4 ζ m n v5 u1 h.b0 h.so h.cz v8 ez j l u7 v0 x u6 v6;rcases splitGap53 (remAeps73 a) (by decide) 0 with u6|u6;rcases step53 w 0 with v6|v6;exact FQ.f16 K3 5 ζ m n v1 h.q.hK h.bi h.cz v8 u8 l s u7 v0 u0 u2 x v6;exact j0 K1 0 ζ m n u1 h.b0 h.so h.cz v8 u8 ay ez l u7 v0 u2 x v3 u6 v6;rcases step53 w 0 with v6|v6;exact FQ.f16 K3 5 ζ m n v1 h.q.hK h.bi h.cz v8 u8 l s u7 v0 u0 u2 x v6;exact FQ.f16 K3 6 ζ m n v5 u1 h.b0 h.so h.cz v8 u8 ez j l u7 v0 x v6;exact q0 K2 12 ζ m n v5 h.bi h.so h.cz u8 y4 ez j l u7 v0 u0 x v3 y0;exact q0 K2 13 ζ m n v5 v1 h.bi h.so h.cz u8 j l u7 v0 u0 x v3 y0 y3;exact q0 K2 12 ζ m n v5 h.bi h.so h.cz u8 y4 ez j l u7 v0 u0 x v3 y0;exact q0 K2 14 ζ m n v5 v1 h.bi h.so h.cz u8 j l u7 v0 u0 x v3 y0 y3;exact q0 K2 15 ζ m n v5 h.bi h.so h.cz u8 ez j l u7 v0 u0 x v3 y0 y3;rcases h.fix with d|⟨d,v3,y0⟩;exact FQ.f1 Yd 1 v9 d;rcases h.cash67 with u6|⟨u6,y6⟩;exact FQ.f1 Yd 1 v9 u6;rcases step53 T 10 with v6|v6;exact q0 K2 16 ζ m n v5 v1 h.bi h.cz uk j l u7 v0 u0 u2 x w1 y6 v6;exact FQ.f16 K3 7 ζ m n v5 v1 h.bi h.cz v8 um uk j l u7 v0 u0 u2 v6
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u0
     rcases h.neg hz with u2|⟨u2,o⟩;exact FQ.f16 K3 8 ζ m n v1 h.bi h.cz v8 u8 j l u7 v0 u0 u9 y9 ve u2;exact FQ.f16 K3 9 ζ m n v1 h.bi h.cz v8 u8 kz j l u7 v0 u0 y9 ve o
   ·exact FQ.f16 K3 10 ζ m n y v1 h.bi v8 ut uv uk ez kz kwz j l u7 v0
   ·exact FQ.f16 K3 11 ζ m n y v1 h.bi h.cz v8 ut uv uk ez kz kwz l s u7

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hi
  have x:=h.q.hL
  have y:=h.q.hX
  have d:=h.pay.pos
  have u7:=h.pay.pole.1
  have u8:=h.q.hv.1
  have v0:=h.q.hv.2
  have v1:=h.q.he.1
  have v2:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,s⟩|⟨j,s⟩|⟨j,s,u4⟩|⟨j,s,u4⟩|⟨j,s⟩
  ·rcases hf with l|l;rcases compatibleFar67x0 (costs53 mix hp) j (by decide) with ⟨m,u1⟩|⟨m,u1,u2⟩;exact q0 K2 17 ζ x y t v0 h.bi h.so h.cz d u7 uv uk cm hg ie s l u1;exact q0 K2 18 ζ x y v1 t h.bi h.so h.cz d ut uv cm hg ie s l m u2;rcases compatibleFar67x0 (costs53 mix hp) j (by decide) with ⟨m,u1⟩|⟨m,u1,u2⟩;exact j0 K1 1 ζ x y t u8 h.q.ha h.bi h.so h.cz d u7 av cm hg ie j s l u1;exact FQ.f19 K4 0 ζ x y t u8 h.bi h.so h.cz d ut av yn ya cm hg ie j s l u2
  ·rcases hf with l|l
   ·rcases h.far1 hg more j with m|m
    ·obtain ⟨n,o,u9⟩:=compatibleFar67x1 (costs53 mix hp) j (by decide)
     exact q0 K2 19 ζ x t h.bi h.so h.cz d um ut uv cm hg ie j s l m u9
    ·rcases h.bucket hg with n|⟨n,o⟩|⟨n,o⟩|⟨n,o⟩
     ·exact FQ.f1 Yd 2 m n
     ·obtain ⟨u5,u6,u0⟩:=compatibleFar67x1 (costs53 mix hp) j (by decide)
      exact q0 K2 20 ζ x y t h.bi h.so h.cz d um ut uv ie j s l m o u0
     ·obtain ⟨u5,u6,u0⟩:=compatibleFar67x1 (costs53 mix hp) j (by decide)
      exact q0 K2 21 ζ x y t h.bi h.so h.cz d um ut uv ie j s l n o u0
     ·obtain ⟨u5,u6,u0⟩:=compatibleFar67x1 (costs53 mix hp) j (by decide)
      exact q0 K2 22 ζ x y t h.bi h.so h.cz d um ut uv ie j s l n o u0
   ·rcases h.far1 hg more j with m|m
    ·obtain ⟨n,o,u9⟩:=compatibleFar67x1 (costs53 mix hp) j (by decide)
     exact j0 K1 2 ζ x t u8 h.q.ha h.bi h.so h.cz d u7 av cm hg ie j s l m u9
    ·rcases h.bucket hg with n|⟨n,o⟩|⟨n,o⟩|⟨n,o⟩
     ·exact FQ.f1 Yd 2 m n
     ·obtain ⟨u5,u6,u0⟩:=compatibleFar67x1 (costs53 mix hp) j (by decide)
      exact j0 K1 3 ζ x y v1 t u8 h.q.ha h.bi h.so h.cz d u7 av j s l m o u0
     ·obtain ⟨u5,u6,u0⟩:=compatibleFar67x1 (costs53 mix hp) j (by decide)
      exact j0 K1 4 ζ x y v1 t u8 h.q.ha h.bi h.so h.cz d u7 av j s l n o u0
     ·obtain ⟨u5,u6,u0⟩:=compatibleFar67x1 (costs53 mix hp) j (by decide)
      exact j0 K1 5 ζ x y t u8 h.q.ha h.bi h.so h.cz d u7 av ie j s l n o u0
  ·rcases id hp with l|⟨l,u3⟩|l;exact FQ.f3 Y14 1 j l;rcases compatibleFar67x2 (costs53 mix hp) j (by decide) with ⟨m,u1,u2⟩|⟨m,u1⟩;rcases hf with n|n;exact q0 K2 23 ζ y v1 t h.bi h.so h.cz d ut uv cm hg ie j u4 u3 u2 n;exact j0 K1 6 ζ y t h.bi h.cz d ut av cm hg ie ef gr her j u4 u3 u2 n;exact FQ.f3 Y14 2 l m;rcases compatibleFar67x2 (costs53 mix hp) j (by decide) with ⟨m,u1,u2⟩|⟨m,u1⟩;exact FQ.f3 Y14 3 l m;exact j0 K1 7 ζ x y t v0 h.bi h.cz v2 ut uv av cm ie gr her hw u4 l u1
  ·obtain ⟨l,u3⟩:=compatibleFar67x3 (costs53 mix hp) j (by decide)
   exact j0 K1 8 ζ x y t v0 h.bi h.cz v2 ut uv av cm ie gr her hw j u4 u3
  ·obtain ⟨l,u3⟩:=compatibleFar67x4 (costs53 mix hp) j (by decide)
   exact j0 K1 9 ζ x y t v0 h.bi h.cz v2 ut uv av cm ie gr her hw j s u3

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have x:=h.pay.pos
  have d:=h.q.he.1
  have u0:=h.q.hc
  have u1:=h.pay.pole.1
  have u5:=h.q.ha
  have u8:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with n|n
    ·rcases nu with l|l
     ·obtain ⟨j,u3⟩:=eqn2
      exact FQ.f19 K4 1 ζ u0 d s u8 u5 h.bi h.so h.cz x u1 av hg hk hL hX wax1 n j u3
     ·obtain ⟨j,u3⟩:=eqn2
      exact j0 K1 10 ζ u0 s h.bi h.so h.cz x um ut uv hg ie hk hL hX wax0 wax1 l u3
    ·rcases nearDiv53 nuq2 with l|⟨l,u4⟩
     ·rcases nu with j|j
      ·obtain ⟨m,o⟩:=eqn2
       exact j0 K1 11 ζ u0 s h.bi h.so h.cz x um ut uv hg ie hk hL hX wax1 n m o
      ·obtain ⟨m,o⟩:=eqn2
       exact j0 K1 11 ζ u0 s h.bi h.so h.cz x um ut uv hg ie hk hL hX wax1 n m o
     ·rcases nu with j|j
      ·obtain ⟨m,o⟩:=eqn2
       exact FQ.f2 K5 1 hg u4 m
      ·obtain ⟨m,o⟩:=eqn2
       exact FQ.f2 K5 1 hg u4 m
   ·rcases nu2 with n|n
    ·rcases nu with l|l
     ·obtain ⟨j,u3,u6,u9⟩:=eqn2
      exact FQ.f19 K4 2 ζ u0 d s u8 u5 h.bi h.so h.cz x u1 av hg hk wax1 wax2 wax3 n j u9
     ·obtain ⟨j,u3,u6,u9⟩:=eqn2
      exact j0 K1 12 ζ u0 d s h.bi h.so h.cz x ut uv hg ie hk wax0 wax1 wax2 wax3 l u9
    ·rcases nearDiv53 nuq2 with l|⟨l,u4⟩
     ·rcases nu with j|j
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       exact j0 K1 13 ζ u0 d s h.bi h.so h.cz x ut uv hg ie hk wax1 wax2 wax3 n m u2
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       exact j0 K1 13 ζ u0 d s h.bi h.so h.cz x ut uv hg ie hk wax1 wax2 wax3 n m u2
     ·rcases nu with j|j
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       exact FQ.f2 K5 2 hg u4 m
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       exact FQ.f2 K5 2 hg u4 m
   ·rcases nu2 with n|n
    ·rcases nu with l|l
     ·obtain ⟨j,u3,u6,u9⟩:=eqn2
      exact FQ.f19 K4 3 ζ u0 d s u8 u5 h.bi h.so h.cz x u1 av hg hk wax1 wax2 wax3 n j u9
     ·rcases nearDiv53 nuq2 with j|⟨j,u3⟩
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       exact FQ.f19 K4 4 ζ u0 d s u8 u5 h.bi h.so h.cz x u1 av hk g0x0 wax1 wax2 wax3 n j u2
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       exact FQ.f2 K5 3 hg u3 m
    ·rcases nearDiv53 nuq2 with l|⟨l,u4⟩
     ·rcases nu with j|j
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       exact FQ.f19 K4 5 ζ u0 d s u8 u5 h.bi h.so h.cz x u1 av hg hk wax0 wax1 wax2 wax3 j u2
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       exact j0 K1 14 ζ u0 d s h.bi h.so h.cz x ut uv ie hk g0x0 wax1 wax2 wax3 n l u2
     ·rcases nu with j|j
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       exact FQ.f2 K5 3 hg u4 m
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       exact FQ.f2 K5 3 hg u4 m
   ·rcases nu2 with n|n
    ·rcases nu with l|l
     ·obtain ⟨j,u3,u6⟩:=eqn2
      exact FQ.f19 K4 6 ζ u0 d s u5 h.bi h.so h.cz x u1 av ur hg ie hk lmu2 xmu2 wax2 n u6
     ·obtain ⟨j,u3,u6⟩:=eqn2
      exact FQ.f19 K4 6 ζ u0 d s u5 h.bi h.so h.cz x u1 av ur hg ie hk lmu2 xmu2 wax2 n u6
    ·rcases nu with l|l
     ·obtain ⟨j,u3,u6⟩:=eqn2
      exact FQ.f19 K4 6 ζ u0 d s u5 h.bi h.so h.cz x u1 av ur hg ie hk lmu xmu wax2 l u6
     ·obtain ⟨j,u3,u6⟩:=eqn2
      exact q0 K2 24 ζ u0 d s h.q.hr h.bi h.so h.cz x u1 ur hk rv g0x0 wax0 wax1 wax2 u6
  ·have y2:=rest2 (by clear ζ;omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with n|n;rcases nu with l|l;exact FQ.f20 K7 0 ζ d s u8 u5 h.bi h.so h.cz x u1 av cm hk hL lmu2 xmu2 g0x0 y2 y n l;exact FQ.f20 K7 1 ζ d s u8 u5 h.bi h.so h.cz x u1 av cm hk lmu2 xmu2 xmu g0x0 y2 y n l;rcases nearDiv53 nuq2 with l|⟨l,u4⟩;rcases nu with j|j;exact FQ.f20 K7 2 ζ d s u8 u5 h.bi h.so h.cz x u1 av cm hk lmu xmu g0x0 y2 y n l j;exact FQ.f19 K4 7 ζ d s h.bi h.so h.cz x ut uv cm ie hk lmu2 xmu2 g0x0 y2 y n l j;rcases nu with j|j;exact FQ.f20 K7 3 ζ d s u5 h.bi h.so h.cz x u1 av uk ur cm hk lmu xmu g0x0 y2 y n j;rcases h.bucket hg with m|⟨m,o⟩|⟨m,o⟩|⟨m,o⟩;exact FQ.f1 Yd 2 g0x0 m;exact FQ.f19 K4 8 ζ d s h.q.hr h.bi h.so h.cz x u1 ur hk rv xmu2 g0x0 y2 y l u4 j o;exact FQ.f19 K4 9 ζ d s h.q.hr h.bi h.so h.cz x u1 ur hk rv xmu2 y2 y l u4 j m o;exact FQ.f19 K4 10 ζ d s h.bi h.so h.cz x u1 ur cm ie hk rv xmu y2 y n l j o

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have o:=h.q.hc
  have d:=h.q.hX
  have u0:=h.q.hL
  have u1:=h.q.he.1
  have u3:=h.q.hv.1
  have u4:=h.q.hi
  have u5:=h.pay.pos
  have u6:=high.w2
  have u7:=h.pay.pole.1
  have v1:=h.q.ha
  have v6:=h.q.he.2
  have y3:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Y17 3 u3 h.q.hv.2 v1 h.b0 h.so hg hw m wax0
   ·exact FQ.f8 Y17 4 u3 h.q.hv.2 v1 h.b0 h.so hg hw m wax0
   ·obtain ⟨j,l,x⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact j0 K1 15 ζ o d u3 v1 h.b0 h.so h.cz u5 u7 av hg ie hw m wax0 wax1 wax2 x
   ·obtain ⟨j,l⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact j0 K1 16 ζ o u0 d u1 u4 u3 v1 h.bi h.so h.cz u5 u7 av hg m wax0 wax1 l
   ·obtain ⟨j,l,x,n⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact j0 K1 17 ζ o u1 u4 u3 v1 h.bi h.so h.cz u5 u7 av hg m wax0 wax1 wax2 wax3 n
   ·obtain ⟨j,l,x⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r 89 with s|s;exact j0 K1 18 ζ o u0 u3 v1 h.b0 h.so h.cz u5 u7 av hg ie m wax0 wax1 wax2 x s;rcases h.vCases with u2|⟨u2,u8,v3,v8,v9,v7⟩;rcases h.uCases with u9|⟨u9,y0,y1,y4,y5⟩;rcases step53 a 0 with v4|v4;exact j0 K1 19 ζ o u0 u1 u4 h.bi h.cz u5 u7 m g0x0 wax0 wax1 wax2 x s u2 u9 v4;rcases step53 k 83 with v5|v5;exact q0 K2 25 ζ o u0 u3 h.b0 h.so h.cz u5 u7 ie g0x0 wax0 wax1 wax2 x s u9 v5;exact j0 K1 20 ζ o u0 u1 u4 h.bi h.cz u5 u7 hg m wax0 wax1 wax2 x u2 u9 v4 v5;exact j0 K1 21 ζ o u0 u1 u4 h.bi h.so h.cz u5 um hg m wax0 wax1 wax2 x u2 y0 y1;exact j0 K1 22 ζ o u0 u4 h.bi h.so h.cz u5 u7 hg ie m wax0 wax1 wax2 x u2 u8 v7
   ·rcases h.mains60 high with ⟨j,l⟩|⟨j,l,x,n⟩|⟨j,l,x,n⟩|⟨j,l,x,n,v2⟩|⟨j,l,x,n,v2⟩
    ·rcases h.cash67 with s|⟨s,t⟩
     ·exact FQ.f1 Yd 1 j s
     ·obtain ⟨u2,u8,v3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      exact j0 K1 23 ζ o d u1 u4 h.bi h.cz y3 av ie lm m u6 g0x0 wax0 wax1 wax2 t v3
    ·obtain ⟨s,t,v0,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) 42 with u2|u2;rcases step53 p 373 with u9|u9;exact FQ.f9 Yr 0 v6 u3 h.q.hv.2 m g0x0 wax0 l n u2 u9;exact j0 K1 24 ζ o d u3 v1 h.bi h.cz ut lm u6 g0x0 wax0 wax1 wax2 j x v0 u2 u9;exact j0 K1 25 ζ o d u4 h.bi h.cz ut ie m g0x0 wax0 wax1 wax2 j l x n v0 u2
    ·obtain ⟨s,t,v0,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with u2|⟨u2,u8,v3,v8,v9,v7⟩;exact j0 K1 26 ζ o d v6 v1 h.bi h.cz ut lm m g0x0 wax0 wax1 wax2 j l n v0 u2;exact FQ.f6 Yq 1 v6 u4 u6 x u2 u8
    ·obtain ⟨s,t,v0,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact j0 K1 27 ζ o d u1 u3 h.bi h.cz ut ie lm m g0x0 wax0 wax1 wax2 j l n v0
    ·obtain ⟨s,t,v0,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact j0 K1 27 ζ o d u1 u3 h.bi h.cz ut ie lm m g0x0 wax0 wax1 wax2 j l n v0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,l⟩|⟨j,l,x,n⟩|⟨j,l,x,n⟩|⟨j,l,x,n,v2⟩|⟨j,l,x,n,v2⟩
     ·rcases h.cash67 with s|⟨s,t⟩
      ·exact FQ.f1 Yd 1 j s
      ·obtain ⟨u2,u8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact j0 K1 28 ζ o u0 d u1 u4 h.bi h.cz y3 av ie lm m u6 g0x0 wax0 y7 t u8
     ·obtain ⟨s,t⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact j0 K1 29 ζ o u0 d u1 u3 h.bi h.cz ut ie m u6 g0x0 wax0 y7 j l n t
     ·obtain ⟨s,t⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact j0 K1 30 ζ o u0 d v6 h.bi h.cz ut ie lm m u6 high.w5 g0x0 wax0 y7 j n t
     ·obtain ⟨s,t⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact j0 K1 31 ζ o u0 d u1 u3 h.bi h.cz ut ie lm m g0x0 wax0 y7 j l n t
     ·obtain ⟨s,t⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact j0 K1 31 ζ o u0 d u1 u3 h.bi h.cz ut ie lm m g0x0 wax0 y7 j l n t
    ·rcases h.mains60 high with ⟨j,l⟩|⟨j,l,x,n⟩|⟨j,l,x,n⟩|⟨j,l,x,n,v2⟩|⟨j,l,x,n,v2⟩
     ·rcases h.cash67 with s|⟨s,t⟩
      ·exact FQ.f1 Yd 1 j s
      ·obtain ⟨u2,u8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact j0 K6 0 ζ o u0 d u1 u4 h.bi h.cz y3 av ie lm m u6 g0x0 wax1 ge8 t u8
     ·obtain ⟨s,t⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact j0 K6 1 ζ o u0 d u1 u3 h.bi h.cz ut ie m u6 g0x0 wax1 ge8 j l n t
     ·obtain ⟨s,t⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact j0 K6 2 ζ o u0 d v6 h.bi h.cz ut ie lm m u6 high.w5 g0x0 wax1 ge8 j n t
     ·obtain ⟨s,t⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact j0 K6 3 ζ o u0 d u1 u3 h.bi h.cz ut ie lm m g0x0 wax1 ge8 j l n t
     ·obtain ⟨s,t⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact j0 K6 3 ζ o u0 d u1 u3 h.bi h.cz ut ie lm m g0x0 wax1 ge8 j l n t
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear ζ;omega)
   simp only[TSpec62,auxSpec] at y2
   exact j0 K6 4 ζ u0 d u1 u4 h.bi h.so h.cz u5 u7 un av lm m u6 g0x0 g0x1 y y2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear ζ;omega)
   simp only[TSpec62,auxSpec] at y2
   exact j0 K6 5 ζ u0 d u1 u4 h.bi h.so h.cz u5 u7 un av lm m u6 g0x0 g0x1 y y2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear ζ;omega)
   simp only[TSpec62,auxSpec] at y2
   exact j0 K6 6 ζ u0 d u1 u4 u3 v1 h.bi h.so h.cz u5 u7 av m u6 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPay69PriceProofG12863N2

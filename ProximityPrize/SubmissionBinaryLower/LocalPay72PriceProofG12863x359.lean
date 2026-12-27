import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x236
set_option linter.all false
set_option Elab.async false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
private theorem XF {p : Prop} (h : False) : p := False.elim h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → j0
private def qA0:Int:=139567346
private def qA1:Int:=2527148601
private def qA2:Int:=279134692
private def qA3:Int:=135851106
private def qA4:Int:=365187588
private def qA5:Int:=594039270
private def qA6:Int:=442131818
private def qA7:Int:=293990046
private def qA8:Int:=207005932
private def qA9:Int:=222417408
private def qB0:Int:=69783673
private def qB1:Int:=209351012
private def qB2:Int:=415212840
private def qB3:Int:=75891285484
private def qB4:Int:=9972283
private def qB5:Int:=418702038
private def qB6:Int:=1782117810
private def qB7:Int:=1095562764
private def qB8:Int:=7676203869
private def qB9:Int:=2111154283
private def qC0:Int:=1245638520
private def qC1:Int:=4108714916
private def qC2:Int:=407553318
private def qC3:Int:=1326395454
private def qC4:Int:=4222308566
private def qC5:Int:=7581445803
private def qC6:Int:=-2420263787
private def qC7:Int:=621017796
private def qC8:Int:=-1188844317
private def qC9:Int:=881970138
private def qD0:Int:=1395673460
private def qD1:Int:=227673856452
private def qD2:Int:=29916849
private def qD3:Int:=5054297202
private def qD4:Int:=12326144748
private def qD5:Int:=667252224
private def qD6:Int:=837404076
private def qD7:Int:=587980092
private def qD8:Int:=414011864
private def qD9:Int:=2791346920
private def qE0:Int:=2826635106
private def qE1:Int:=444834816
private def qE3:Int:=5426082912
private def qE4:Int:=2740209491
private def qE5:Int:=19944566
private def qE6:Int:=697836730
private def qE7:Int:=29362074456
private def qE8:Int:=628053036
private def qE9:Int:=3443824386
private def qF0:Int:=2899240601
private def qF1:Int:=1188844317
private def qF2:Int:=1257617304
private def qF3:Int:=806316210
private def qF4:Int:=77100759799
private def qF5:Int:=1982263720
private def qF6:Int:=4497477368
private def qF7:Int:=2054357458
private def qF8:Int:=1430961646
private def qF9:Int:=838411536
private def qG0:Int:=80000000400
private def qG1:Int:=38153017032
private def qG2:Int:=-6357453600
private def qG3:Int:=60707842922
private def qG4:Int:=11447811741
private def qG5:Int:=15162891606
private def qG6:Int:=37471455132
private def qG7:Int:=16834506813
private def qG8:Int:=23028611607
private def qG9:Int:=30000740092
private def qH0:Int:=297019635
private def qH1:Int:=182593794
private def qH2:Int:=419205768
private def qH3:Int:=8217429832
private def qH4:Int:=2634735992
private def qH5:Int:=4912690208
private def qH6:Int:=5673659032
private def qH7:Int:=5551137390
private def qH8:Int:=1224148357
private def qH9:Int:=2648939000
private def qI0:Int:=1334504448
private def qI1:Int:=1763940276
private def qI2:Int:=1256106072
private def qI3:Int:=1242035592
private def qI4:Int:=4488045663
private def qI5:Int:=7640915982
private def qI6:Int:=9787358152
private def qI7:Int:=6643886276
private def qI8:Int:=5460262470
private def qI9:Int:=2686803550
private def qJ0:Int:=6333462849
private def qJ1:Int:=5660043141
private def qJ2:Int:=16278248736
private def qJ3:Int:=37945642742
private def qJ4:Int:=221065909
private def qJ5:Int:=67925553
private def qJ6:Int:=891058905
private def qJ7:Int:=203776659
private def qJ8:Int:=547781382
private def qJ9:Int:=418702024
private def qK0:Int:=988066050
private def qK1:Int:=4883121693
private def qK2:Int:=1056425166
private def qK3:Int:=9926325424
private def qK4:Int:=1721912193
private def qK5:Int:=6644508914
private def qK6:Int:=1589363400
private def qK7:Int:=1312331930
private def qK8:Int:=1046754695
private def qK9:Int:=4373712937
private def qL0:Int:=113836928226
private def qL1:Int:=224926727832
private def qL2:Int:=59833698
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay72PriceProofG12863x71tr0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[⟨[X8s,X8t],[1,1]⟩,⟨[X1,Xuz,Xi,X2m],[2,1,1,3]⟩]
private theorem Ka:FQ.allOk 3 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[⟨[Xw,X7,Xxq,Xxg,Xrw,Xo,X1mp],[19,6,8,2,3,3,12]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩]
private theorem Kj:FQ.allOk 6 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[⟨[X1,X1y,X5,X3g0,X3g1,X1my,X3g2,X11a],[3,3,5,1,-1,-6,1,9]⟩,⟨[Xw,Xqn,Xe6,X1p0,X1my,Xu0,X1j,X60],[3,1,-1,1,-2,3,-5,-1]⟩,⟨[Xw,X7,X14l,X1ax,X1dn,X3g3,Xyu,X2dm],[29,24,7,-3,3,-34,12,51]⟩]
private theorem Kk:FQ.allOk 7 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[⟨[X1,X7,X22,X1f,X4f,X5s,X5t,Xwy,X5u],[1,51,43,2,2,1,4,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X8y,X4l,X40,Xr7],[14,6,1,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X8y,X4l,X40,Xr8],[14,6,1,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X8y,X40,Xrt,X1j6],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[Xw,Xiz,Xkf,X1a8,X3g4,Xxl,X4b,X2l2],[14,4,12,8,3,6,6,12]⟩]
private theorem Kd:FQ.allOk 8 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[⟨[Xw,X7,X5,X1f,X1ii,Xwd,Xwe,X1mv,X1mw,X4b],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[Xw,X7,X22,X1f,X4f,X8y,X4l,X17q,Xrt,X17r],[4,8,2,2,2,4,2,-2,1,2]⟩,⟨[Xw,X7,X22,Xe6,Xmg,Xuy,Xj7,Xka,Xzx,Xyr],[20,42,42,25,50,-10,15,1,5,2]⟩,⟨[Xw,X8g,X1a8,X288,X2l5,X2l6,X2h,X289,X2l3,X28a],[168,-44,-88,9,4,4,84,124,8,164]⟩]
private theorem Kg:FQ.allOk 9 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[⟨[Xpm,X0,X1,X7,X3,Xa,X8,Xk,X1r,Xm,Xf,X2i,X2e,X4,Xj,X18],[2,qA6,6076817137,qB2,20,qA2,qG0,2263133537,5954294695,2263134337,7134978504,800,-4098360508,qA5,qA3,qA4]⟩,⟨[Xpm,X0,Xp,Xz,X5,Xd,Xg,X7,X3,X8,X2,X8l,Xl,Xf,X69,X77],[6,qC3,qB6,qC2,43837977902,16016415308,7904207976,qC0,60,219299815692,14000952900,qA2,7904205576,qG1,5865117901,qB7]⟩,⟨[Xpm,X0,Xp,Xz,Xc,X1,X7,X3,Xa,X8,X2,Xl,X4i,X2i,X87,X7c],[2,qA6,qA5,qA3,10826138862,8339951474,qB2,20,qA2,qB3,qC1,4526268674,7134978504,qH3,1717948993,qA4]⟩]
private theorem Kl:FQ.allOk 15 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[⟨[Xpm,X0,Xp,Xz,X9,X5,Xd,Xg,X7,X3,X10,Xm,Xf,X14,X2a,X2d,Xf0],[2,qA6,qA5,qA3,10545857214,36321599246,4716968888,2015204726,qB2,20,qD0,619531266,23883060024,-3815937247,qA4,74975575944,qA2]⟩,⟨[Xpm,X0,Xp,Xz,X1,X7,X3,Xs,X8,X2,Xr,X8l,Xl,Xm,X14,X2a,X5o],[6,qC3,qB6,qC2,14232393748,qC0,60,qG1,228417646899,qK1,2427246462,qA2,38153014632,7904207976,-15403372159,qB7,qG1]⟩,⟨[Xpm,X0,Xp,Xz,X9,X1,X5,Xg,X7,X3,Xs,X8,X2,Xf,X14,X2a,X72],[2,qA6,qA5,qA3,854448458,qF5,9430465926,qH4,qB2,20,qD0,qB3,qC1,15509019264,qC6,qA4,qA0]⟩,⟨[Xpm,X0,Xp,Xz,X9,X1,Xg,X7,X3,Xs,X8,X2,Xf,X16,X14,X2a,X54],[2,qA6,qA5,qA3,2419746065,qF5,qH4,qB2,20,qD0,qB3,qC1,10793786301,4715232963,qC6,qA4,qA0]⟩,⟨[Xpm,X0,Xp,Xz,X1,X5,Xg,X7,X3,Xs,X8,X2,Xf,X14,X2a,X2h,X57],[2,qA6,qA5,qA3,qF5,qK2,qE3,qB2,20,qD0,qB3,qC1,qK3,qC6,qA4,1239061732,qA0]⟩,⟨[Xpm,X0,Xp,Xz,X1,X5,Xg,X7,X3,X8,X2,Xf,X14,X2a,X2v,X2h,X4m],[2,qA6,qA5,qA3,3377937180,qK2,6821756372,qB2,20,qB3,qC1,qK3,qC6,qA4,qB0,1587980097,qB0]⟩,⟨[Xpm,X0,Xp,Xz,X1,X5,Xg,X7,X3,Xs,X8,X2,Xf,X14,X2a,X2h,X4u],[6,qC3,qB6,qC2,5946791160,3169275498,qJ2,qC0,60,qD9,qD1,qD4,29778976272,-7260791361,qB7,2321511736,qB0]⟩,⟨[Xpm,X0,Xp,Xz,X9,X1,X5,Xg,X7,X3,Xs,X8,X2,Xf,X14,X2a,X59],[12,2652790908,3564235620,815106636,939670368,11893582320,17503938676,32556497472,2491277040,120,qD9,455347712904,24652289496,65140646384,-14521582722,2191125528,qB0]⟩,⟨[Xpm,X0,Xp,Xz,X9,X1,X5,Xg,X7,X3,X8,X2,Xf,X14,X2a,X83,X54],[2,qA6,qA5,qA3,7134979028,3377937180,9430465926,qH4,qB2,20,qB3,qC1,15509019264,qC6,qA4,qD0,qA0]⟩,⟨[Xpm,X0,Xp,Xz,X1,X5,Xg,X7,X3,X8,X2,X1r,Xf,X14,X2a,X83,X57],[2,qA6,qA5,qA3,2138875448,qK2,4187021180,qB2,20,76510816350,3489184050,1239061732,qK3,qC6,qA4,qD0,qA0]⟩,⟨[Xpm,X0,Xp,Xz,X1,X5,Xg,X1i,X7,X3,X8,X2,Xf,X14,X2a,X2v,X4m],[250,55266477250,74254908750,16981388250,295203739740,386129961270,630402332920,95278805820,51901605000,2500,9486410685500,513589364500,1367829085760,-302532973375,45648448500,7134979028,10310939222]⟩,⟨[Xpm,X0,Xp,Xz,X1,X5,Xg,X7,X3,X8,X2,X1r,Xf,X14,X2a,X83,X4u],[6,qC3,qB6,qC2,6416626344,3169275498,13956737000,qC0,60,228834612320,11165388880,2321511736,29778976272,-7260791361,qB7,qD9,qB0]⟩,⟨[Xpm,X0,Xp,Xz,X9,X1,X5,Xg,X7,X3,X8,X2,Xf,X14,X2a,X83,X59],[12,2652790908,3564235620,815106636,939670368,14684929240,17503938676,32556497472,2491277040,120,455347712904,24652289496,65140646384,-14521582722,2191125528,qD9,qB0]⟩,⟨[Xpm,X0,Xp,Xz,X5,X1i,X7,X3,X8,X1e,X2,X1r,Xf,X14,X2a,X2z,X73],[2,qA6,qA5,qA3,3847775286,1600,qB2,20,76882416544,1350308202,3117583856,1982262120,11322000484,qC6,qA4,2093509390,qA0]⟩,⟨[Xpm,X0,Xp,Xz,X9,X1,X7,X3,Xs,X8,X2,Xm,Xf,X16,X14,X2a,X54],[2,qA6,qA5,qA3,2419746065,qF5,qB2,20,qD0,78526021476,1473978924,qH4,8159050309,7349968955,qC6,qA4,qA0]⟩,⟨[Xpm,X0,Xp,Xz,X1,X5,Xg,X7,X3,Xs,X8,X1e,X2,Xf,X14,X2a,X57],[2,qA6,qA5,qA3,qF5,qK2,4187021180,qB2,20,qD0,qB3,1239061732,qC1,qK3,qC6,qA4,qA0]⟩]
private theorem K0:FQ.allOk 16 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[⟨[Xpm,X0,Xp,Xz,X9,X1,X5,Xg,X7,X3,X8,X2,Xf,X14,X2a,X2t,X4m],[22,4863449998,6534431970,1494362166,9398933038,25991921300,33951452186,59686912032,4567341240,220,834804140324,45195864076,120354967344,-26622901657,4017063468,qB5,1116538768]⟩,⟨[Xpm,X0,Xp,Xz,X1,X5,Xg,X7,X3,Xs,X8,X2,X1r,Xf,X14,X2a,X4u],[6,qC3,qB6,qC2,3625279424,3169275498,13956737000,qC0,60,qD9,228834612320,11165388880,2321511736,29778976272,-7260791361,qB7,qB0]⟩,⟨[Xpm,X0,Xp,Xz,X1,X5,Xg,X7,X3,Xs,X8,X2,X1r,Xf,X14,X2a,X57],[2,qA6,qA5,qA3,743201988,qK2,4187021180,qB2,20,qD0,76510816350,3489184050,1239061732,qK3,qC6,qA4,qA0]⟩,⟨[Xpm,X0,Xp,Xz,X9,X1,X5,Xg,X7,X3,X8,X2,Xf,X14,X2a,X2y,X4m],[10,2210659090,2970196350,679255530,5318997385,9911318600,19238860430,27130414560,2076064200,100,379456427420,20543574580,56609994420,-12101318935,1825937940,209351019,488485711]⟩,⟨[Xpm,X0,Xp,Xz,X9,X5,Xd,Xg,X7,X3,X10,Xm,Xf,X4t,X9c,X2d,Xf0],[2,qA6,qA5,qA3,10545857214,36321599246,4716968888,2015204726,qB2,20,qD0,619531266,23883060024,-3815937247,qA4,74975575944,qA2]⟩,⟨[Xpm,X0,Xp,Xz,X1,X7,X3,Xs,X8,X2,Xr,X8l,Xl,Xm,X4t,X9c,X5o],[6,qC3,qB6,qC2,14232393748,qC0,60,qG1,228417646899,qK1,2427246462,qA2,38153014632,7904207976,-15403372159,qB7,qG1]⟩,⟨[Xpm,X0,Xp,Xz,X9,X1,X5,Xg,X7,X3,Xs,X8,X2,Xf,X4t,X9c,X72],[2,qA6,qA5,qA3,854448458,qF5,9430465926,qH4,qB2,20,qD0,qB3,qC1,15509019264,qC6,qA4,qA0]⟩,⟨[Xpm,X0,Xp,Xz,Xc,X1,X5,X7,X3,Xs,X8,Xk,Xm,Xf,X4t,X9c,X2v],[2,qA6,qA5,qA3,2093509390,4773610640,6325897150,qB2,20,4187020380,qG0,qH3,qH3,4343631584,qC6,qA4,qA0]⟩,⟨[Xpm,X0,Xp,Xz,X5,X1i,X7,X3,X8,X1e,X2,X1r,Xf,X4t,X9c,X2z,X73],[2,qA6,qA5,qA3,3847775286,1600,qB2,20,76882416544,1350308202,3117583856,1982262120,11322000484,qC6,qA4,2093509390,qA0]⟩,⟨[Xpm,X0,Xp,Xz,Xc,X1,X7,X3,Xs,X8,Xk,X8l,Xl,Xm,X4t,X9c,X2t],[50,11053295450,14850981750,3396277650,27464217440,270246282638,10380321000,500,254353446880,1995043760976,50999652728,206510376,210992119010,129456761520,-59474042795,9129689700,3179418086]⟩,⟨[Xpm,X0,Xp,Xz,Xc,X1,X7,X3,Xs,X8,Xk,Xl,Xm,Xf,X4t,X9c,X2y],[2,qA6,qA5,qA3,2836712700,6821754250,qB2,20,9769714220,qG0,qH4,4839490530,qE3,1552284664,qC6,qA4,qA0]⟩,⟨[Xfa,X0,Xy,X1k,Xd,X4a,X7,X4,X8,Xk,Xr,Xh,X8z,Xh7,Xm1,X1v,X10q],[6,qC3,qB6,qC2,5684939750,qG1,qC0,60,233300768592,4466150362,32468056162,18235681134,qA2,qB7,7904207976,18211194858,386448065]⟩,⟨[Xfa,Xy,X1k,Xc,X1,X7,Xe,X4,Xa,X8,X2,X37,X1o,Xh,X14,X5g,X2g],[2,qA5,qA3,5839096624,10718277642,2793539008,2378326168,20,qA2,qB3,qC1,qA6,15563245532,9282921010,164572757,qA4,10595756000]⟩,⟨[Xfa,Xy,X1k,X1,Xd,X7,Xe,X4,Xa,X8,X2,X37,Xh,X46,Xbr,Xqf,Xtg],[2,qA5,qA3,21314033642,871607092,2793539008,2378326168,20,qA2,qB3,qC1,qA6,8411313918,5628266468,4967489532,930990007,qA4]⟩,⟨[Xfa,X0,X1,X7,Xe,X4,Xa,X8,Xk,X30,X1r,Xh,X1d,X1v,Xmp,Xt6,Xht],[1,qJ4,5359138821,1232196747,1024590327,10,qA0,40000000200,3567492772,2378329688,2919548312,4641460505,164572757,3035199143,qH0,qJ5,qH1]⟩]
private theorem K6:FQ.allOk 16 C7=true:=by decide +kernel
@[reducible] private noncomputable def C8:List FQ.C:=[⟨[Xfa,Xy,X1k,Xc,X12,X4a,X7,X4,X8,X1g,X2,X37,X1o,Xh,X8z,Xh7,X2g,X1lg],[4,1188078540,271702212,51589262141,386448065,22343760168,830425680,40,150064357778,386448065,8561072470,884263636,54190564340,37592451364,57273773,730375176,32723548638,21270907614]⟩,⟨[Xfa,X0,Xy,X1k,X1,X4a,X7,X4,X8,X1g,Xk,Xr,Xq,Xh,Xh7,Xm1,X1v,X11x],[2,qA6,qA5,qA3,10852171018,10484594808,qB2,20,qG0,qA2,313215092,7693240848,qA2,10823850142,qA4,7100891064,6070398286,57273773]⟩,⟨[Xfa,Xy,X1k,Xc,X1,X4a,X7,X4,X8,X1g,X2,Xq,Xh,X8z,Xh7,X2g,X7r,X1s],[8,2376157080,543404424,59863812924,41768919098,44687520336,1660851360,80,301288059751,772896130,15962800745,772896130,74412006598,114547546,1460750352,22905282048,-23297498224,-1768527272]⟩,⟨[Xfa,Xy,X1k,Xd,X4a,X7,X4,X8,X1g,Xk,Xr,Xq,Xh,X8z,Xh7,X2g,X8o,X2n],[12,3564235620,815106636,27142340739,67031280504,2491277040,120,475876290744,1159344195,14764976412,62653378647,1159344195,21822290511,171821319,2191125528,34357923072,-34061983700,884263636]⟩,⟨[Xfa,Xy,X1k,Xc,X1,X4a,X7,X4,X8,X1g,X2,Xq,Xh,X8z,Xh7,X2g,Xdp,Xc2],[8,2376157080,543404424,59863812924,41768919098,44687520336,1660851360,80,301288059751,772896130,15962800745,772896130,74412006598,114547546,1460750352,22905282048,21528970952,1768527272]⟩,⟨[Xfa,Xy,X1k,X9,X1,X12,X7,Xe,X4,Xa,X8,X2,X37,X1o,Xh,Xb3,Xh7,X6j],[2,qA5,qA3,2637508176,6479975242,6357453600,qH5,qF6,20,qA2,qB3,qC1,qA6,7086640732,qF3,128585593,qA4,6357453600]⟩,⟨[Xfa,Xy,X1k,X9,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X37,X1o,X14,X5g,X6j],[2,qA5,qA3,qE9,qH6,qH7,qH5,qF6,20,qA2,qF4,qF0,qF3,qA6,7086640732,qH8,qA4,6357453600]⟩,⟨[Xfa,Xy,X1k,X1,Xd,X7,X4,X8,X1g,X2,Xq,X37,Xh,X46,Xbr,X4r,Xxz,X2l],[2,qA5,qA3,29030006674,13321507316,qB2,20,76309987522,qA2,3690012878,qA2,qA6,5195583674,5628266468,1472624596,10484594808,1582859711,qA4]⟩,⟨[Xfa,Xy,X1k,X1,Xd,X7,X4,X8,X1g,X2,Xq,X37,Xh,X46,Xbr,X4r,X70,X5g],[2,qA5,qA3,29030006674,13321507316,qB2,20,76309987522,qA2,3690012878,qA2,qA6,5195583674,5628266468,1472624596,10484594808,1582859711,qA4]⟩,⟨[Xfa,X0,X1,Xd,X7,Xe,X4,Xa,X8,X2,X1o,Xh,X1d,Xj,Xdo,Xtx,Xv5,X3m],[1,qJ4,5359138821,2919548312,1232196747,1024590327,10,qA0,qJ3,qF7,7560556857,qK4,164572757,qH0,qJ5,qH9,qH1,qH9]⟩,⟨[Xfa,X0,X1,Xd,X7,Xe,X4,Xa,X8,X2,X1o,Xh,X1d,Xty,X7n,X18,Xth,X3m],[1,qJ4,5359138821,2919548312,1232196747,1024590327,10,qA0,qJ3,qF7,7560556857,qK4,164572757,qH9,qH0,qJ5,qH1,qH9]⟩,⟨[Xfa,X0,X1,Xd,X7,Xe,X4,Xa,X8,X2,X1o,Xh,X1d,Xxm,X7n,X9b,Xht,X3m],[1,qJ4,5359138821,2919548312,1232196747,1024590327,10,qA0,qJ3,qF7,7560556857,qK4,164572757,qH9,qH0,qJ5,qH1,qH9]⟩,⟨[Xfa,X9,X1,X6k,X7,Xe,X4,Xa,X8,X2,X37,Xv,X3o,Xt8,Xpa,X6v,X28d,X3m],[2,qE9,8380206352,460677843,1872183322,1456970482,20,qA2,qB3,qC1,qA6,658291028,6484171877,qA5,qA3,1673546092,qA4,1825453140]⟩,⟨[Xfa,X0,X1k,X5,X12,X7,Xe,X4,Xa,X8,X2,X1o,Xh,X7k,Xn,X4t,Xj,Xqq],[6,qC3,qC2,44382458200,23631102509,23855554042,22609915522,60,qD6,qD1,qD4,29051010160,10331473158,22793708545,-23631102509,8231186780,qB6,qB7]⟩,⟨[Xfa,X0,Xy,X1k,Xd,X12,X7,X4,Xa,Xk,X2,X1o,Xh,Xn,Xa5,X3p,Xm4,X5l],[1,qJ4,qH0,qJ5,7676200648,qF7,207606420,10,qA0,qB3,40000000200,1073515773,qK4,-2054357458,893166514,qH1,5621846710,18981158409]⟩,⟨[Xfa,X0,Xy,X1k,X9,X1,X7,Xe,X4,Xa,Xq,Xh,Xn,X1v,Xa5,X3p,Xqt,X2d],[18,3979186362,5346353430,1222659954,59244794048,109652004458,33359280904,29622365344,180,2512212228,24652289496,26024280266,-24652289496,5329005582,5589869729,3286688292,54274654840,720000003600]⟩]
private theorem K7:FQ.allOk 17 C8=true:=by decide +kernel
@[reducible] private noncomputable def C9:List FQ.C:=[⟨[Xfa,X0,Xy,X1k,X9,X1,X7,X4,Xa,X8,X2,Xh,Xn,X1v,Xa5,X3p,Xqt,X5b],[2,qA6,qA5,qA3,7134985544,37962316818,qB2,20,qA2,qB3,qC1,18796225682,7134978504,20340355294,-1024590327,qA4,22487386840,7134978504]⟩,⟨[Xfa,X0,Xy,X1k,X9,X1,X7,Xe,X4,Xa,X8,X2,X1o,Xh,Xn,Xa5,X3p,Xmz],[2,qA6,qA5,qA3,2637508176,6479975242,qH5,qF6,20,qA2,qB3,qC1,qK5,qF3,qG2,qH8,qA4,6357453600]⟩,⟨[Xfa,X0,X9,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X1o,Xn,Xnh,Xj,Xdo,X5i],[2,qA6,qE9,qH6,qH7,qH5,qF6,20,qA2,qF4,qF0,qF3,qK5,qG2,qH8,qA5,qA3,qA4]⟩,⟨[Xfa,X0,Xy,X5,X12,X7,X4,Xa,X8,X2,X1o,Xh,X39,Xn,X7b,X18,X9q,Xwr],[3,663197727,qJ6,33496186861,11907447766,23232734782,30,qB5,qL0,6163072374,37319213625,16470694340,11304957761,-23212405527,4115593390,qJ7,qJ8,22793708545]⟩,⟨[Xfa,X0,Xy,X9,X1,X7,X4,Xa,X8,Xq,Xn,X1v,X7b,X18,X9q,Xn3,Xi,Xs1],[6,qC3,qB6,10331473158,57498273408,qC0,60,qD6,240000001200,qH3,21404935512,61021065882,-3073770981,qC2,qB7,67462160520,48171247214,29622365344]⟩,⟨[Xfa,X0,Xy,X5,X7,Xe,X4,Xa,Xk,X2,X1o,Xh,Xn,X18,X9q,Xn3,Xi9,Xyj],[3,663197727,qJ6,22191229100,11927777021,11304957761,30,qB5,qD1,120000000600,4394466505,5165736579,-6750031967,qJ7,qJ8,10131038575,6750031967,16462373560]⟩,⟨[Xfa,X0,Xy,X9,X1,X7,X4,Xa,X8,X2,X1o,Xn,X7b,X18,X9q,Xi,Xi9,Xzo],[1,qJ4,qH0,qK4,9583045568,207606420,10,qA0,qJ3,qF7,1073515773,-2054357458,893166514,qJ5,qH1,9398112841,qF7,5621846710]⟩,⟨[Xfa,X0,Xy,X1,X7,Xe,X4,Xa,X8,X1o,Xh,Xn,X7b,X18,X9q,X1j,X75,Xo],[2,qA6,qA5,9117483418,qH5,qF6,20,qA2,qG0,qK5,qE9,qG2,qH8,qA3,qA4,-2637508176,qG2,qH3]⟩,⟨[Xfa,X0,X1k,X9,X1,X7,X4,Xq,Xh,X15,Xn,Xu,X1v,X4g,Xj,X2l,X2d,Xb4],[6,qC3,qC2,7747617616,13868293290,qC0,60,qE3,29258262486,22487386564,66223097160,qE3,qG3,-11447811741,qB6,qB7,qL1,qD6]⟩,⟨[Xfa,X0,X1k,Xc,X5,X12,X7,X4,X8,X2,X1o,X15,Xu,X4g,Xj,X2l,Xs2,Xpb],[6,qC3,qC2,46576736018,29231065002,36093337896,qC0,60,qD1,qD4,29913255670,12031112632,21404935512,-3073770981,qB6,qB7,68939321808,qD6]⟩,⟨[Xfa,X0,X1k,X7,X4,X8,X2,Xh,Xn,X1v,X4g,Xj,X2l,X6c,X3u,Xbc,Xi,X1dc],[62,13706086358,4211384286,12871598040,620,2352629850004,127370162396,53225427218,495933983737,1180050314340,-185899026907,18415217370,11320815228,341797256967,15413672677,288264128219,529457568924,22174169902]⟩,⟨[Xfa,X0,X1k,X9,X1,X7,X4,X8,X2,Xn,X1v,X4g,Xj,X2l,X6c,Xbc,Xi,X1dd],[2,qA6,qA3,11661254218,19166091136,qB2,20,qB3,qC1,3567489252,13205376790,-1024590327,qA5,qA4,3567489252,11784919084,18796225682,qA2]⟩,⟨[Xfa,X0,X1k,X1,X7,X4,X8,Xh,Xn,X1v,X4g,Xj,X2l,X3u,Xbc,X1j,X75,Xo],[2,qA6,qA3,44818167670,qB2,20,qG0,31513905066,12717672344,31505742974,qC6,qA5,qA4,qA0,28070080680,-12717679384,11321998884,qH3]⟩,⟨[Xfa,X0,X1k,X1,X7,X4,X8,X2,X15,Xn,X1v,X4g,Xj,X2l,X34,X6b,Xi,Xbc],[18,3979186362,1222659954,54624958156,3736915560,180,683021569356,36978434244,50714078172,139581173376,130939618638,-21782374083,5346353430,3286688292,18392292338,1256106114,212680445756,23712623928]⟩,⟨[Xfa,X0,X1k,X9,X5,X7,X4,X8,X2,Xh,X15,Xn,X1v,X4g,Xj,X2l,X55,X56],[6,qC3,qC2,33339567970,3717192306,qC0,60,qD1,qD4,60105869352,33339552388,87927428808,qG3,-11447811741,qB6,qB7,qJ2,qD6]⟩,⟨[Xfa,X0,Xy,X1k,X9,X1,X7,X4,Xq,Xh,X15,Xn,Xu,X1v,X70,Xjx,X2d,Xb4],[6,qC3,qB6,qC2,7747617616,13868293290,qC0,60,qE3,29258262486,22487386564,66223097160,qE3,qG3,qG4,qB7,qL1,qD6]⟩]
private theorem K5:FQ.allOk 17 C9=true:=by decide +kernel
@[reducible] private noncomputable def Ca:List FQ.C:=[⟨[Xfa,X0,Xy,X1k,X9,X1,X5,X7,X4,X8,X2,Xn,Xu,X1v,X70,Xjx,X6c,X3u],[2,qA6,qA5,qA3,1478519062,5912874368,10769327262,qB2,20,qB3,qC1,3360978784,7391388236,12792355854,2420263787,qA4,1965305324,qA0]⟩,⟨[Xfa,X0,Xy,X1k,X1,X7,X4,X8,X2,Xh,X15,Xu,X2u,X1v,X70,Xjx,X34,X6b],[6,qC3,qB6,qC2,13686132277,qC0,60,qD1,qD4,7511326611,qD0,14341349612,6437141636,38377067562,7260791361,qB7,114007253,qB5]⟩,⟨[Xfa,X0,Xy,X1k,X9,X5,X7,X4,X8,X2,Xh,X15,Xn,X1v,X70,Xjx,X55,X56],[6,qC3,qB6,qC2,33339567970,3717192306,qC0,60,qD1,qD4,60105869352,33339552388,87927428808,qG3,qG4,qB7,qJ2,qD6]⟩,⟨[Xfa,X0,Xy,X1k,X9,X1,X7,X4,Xq,Xh,X15,Xn,Xu,X1v,X5g,Xa6,X2d,Xb4],[6,qC3,qB6,qC2,7747617616,13868293290,qC0,60,qE3,29258262486,22487386564,66223097160,qE3,qG3,qB7,qG4,qL1,qD6]⟩,⟨[Xfa,X0,Xy,X1k,X9,X1,X5,X7,X4,X8,X2,Xn,Xu,X1v,X5g,Xa6,X6c,X3u],[2,qA6,qA5,qA3,1478519062,5912874368,10769327262,qB2,20,qB3,qC1,3360978784,7391388236,12792355854,qA4,2420263787,1965305324,qA0]⟩,⟨[Xfa,X0,Xy,X1k,X1,X7,X4,X8,X2,Xh,X15,Xu,X2u,X1v,X5g,Xa6,X34,X6b],[6,qC3,qB6,qC2,13686132277,qC0,60,qD1,qD4,7511326611,qD0,14341349612,6437141636,38377067562,qB7,7260791361,114007253,qB5]⟩,⟨[Xfa,X0,Xy,X1k,X9,X5,X7,X4,X8,X2,Xh,X15,Xn,X1v,X5g,Xa6,X55,X56],[6,qC3,qB6,qC2,33339567970,3717192306,qC0,60,qD1,qD4,60105869352,33339552388,87927428808,qG3,qB7,qG4,qJ2,qD6]⟩,⟨[Xfa,Xy,X1k,X9,X1,X12,X7,X4,Xa,X8,X2,Xq,X39,Xn,X7r,X1s,X5i,X13n],[2,qA5,qA3,7941301754,1176181664,1053660022,9410167576,20,qA2,qF4,qF0,qF3,qF6,qG2,-7086640732,-442131818,qA4,qH8]⟩,⟨[Xfa,X1k,X9,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,Xn,X7r,X1s,X5i,X13o,Xj],[2,qA3,qE9,qH6,qH7,qH5,qF6,20,qA2,qF4,qF0,qF3,qG2,-7086640732,-442131818,qA4,qH8,qA5]⟩,⟨[Xfa,Xy,X1k,X9,X1,X7,X4,Xq,Xh,X15,Xn,Xu,X7r,X1s,X5i,Xet,X2d,Xb4],[6,qB6,qC2,7747617616,13868293290,qC0,60,qE3,29258262486,22487386564,66223097160,qE3,59381447468,-1326395454,qB7,qG4,qL1,qD6]⟩,⟨[Xfa,Xy,X1k,X12,X7,X4,X8,X2,Xn,X7r,X1s,X5i,Xet,X5p,X3u,X9j,X6q,Xi],[2,qA5,qA3,qF5,qB2,20,qB3,qC1,6065541042,17759348552,-442131818,qA4,2420263787,6652131302,qA0,16748086990,24861773764,12144094380]⟩,⟨[Xfa,Xy,X1k,X1,X7,X4,X8,X2,Xh,Xn,X7r,X1s,X5i,Xet,X6c,X5p,X3u,X9k],[2,qA5,qA3,24655749498,qB2,20,qB3,qC1,16314646086,7056672902,19741612272,-442131818,qA4,2420263787,3179419846,2481579596,qA0,11087082354]⟩,⟨[Xfa,Xy,X1k,X1,X7,X4,X8,X2,X15,Xn,X7r,X1s,X5i,X6b,Xi,X1cr,X32,Xy4],[3,qJ6,qJ7,13542874314,622819260,30,qL0,6163072374,4929186784,12694050162,14113752890,-663197727,qJ8,209351019,32381358903,14521582722,1720882603,3952103988]⟩,⟨[Xfa,Xy,X1k,Xc,X1,X7,X4,X8,X2,Xn,X7r,X1s,X5i,X6b,Xi,X1cr,X6q,Xw1],[1,qH0,qJ5,1069434727,9443478222,207606420,10,qJ3,qF7,-697836730,1418459774,-221065909,qH1,qB0,10793786301,4840527574,4929186784,3611818788]⟩,⟨[Xfa,Xy,X1k,X1,X7,X4,X8,X2,X15,Xn,X7r,X1s,X5i,Xi,X1cr,X32,X2l4,Xy4],[3,qJ6,qJ7,11868066162,622819260,30,qL0,6163072374,5627023514,16881070542,19696446730,-663197727,qJ8,28194338523,6147541962,10792760093,qB5,qD4]⟩,⟨[Xfa,Xy,X1k,X9,X5,X7,X4,X8,X2,Xh,X15,Xn,X7r,X1s,X5i,Xet,X55,X56],[6,qB6,qC2,33339567970,3717192306,qC0,60,qD1,qD4,60105869352,33339552388,87927428808,59381447468,-1326395454,qB7,qG4,qJ2,qD6]⟩]
private theorem K1:FQ.allOk 17 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[⟨[Xfa,Xy,X1k,X9,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,Xn,X8o,X2n,X5i,X15k],[6,qB6,qC2,10331473158,17020977096,16653412170,14738070624,13492432104,60,qD6,231302279397,8697721803,2418948630,-19072360800,-20817790378,qA6,qB7,3672445071]⟩,⟨[Xfa,X9,X1,X12,X7,Xe,X4,Xa,X8,X2,X15,Xu,X8o,X2n,X5i,Xuc,Xj,Xdo],[48,106468967244,217295157228,71451545940,39196173162,29231065002,480,6699232608,1821390851616,98609157984,23817181980,83546289090,43346721856,3537054544,8764502112,-9974635347,14256942480,3260426544]⟩,⟨[Xfa,Xy,X1k,X9,X1,X5,X7,X4,X8,X1g,X2,X15,Xn,Xu,X8o,X2n,X5i,X15l],[6,qB6,qC2,13715176902,922366704,35521248330,qC0,60,qD1,qD6,qD4,2546299668,8476303080,22977481344,24094338710,qA6,qB7,4748579133]⟩,⟨[Xfa,Xy,X1k,X9,X1,X5,X12,X7,X4,Xa,X8,X2,X39,Xn,Xu,Xdp,Xc2,X5i],[3,qJ6,qJ7,8239507560,10333310995,8583712541,1565815991,6770361222,30,qB5,qL0,6163072374,3073770981,-4639586972,6120741785,173576515,663197727,qJ8]⟩]
private theorem Kh:FQ.allOk 17 Cb=true:=by decide +kernel
@[reducible] private noncomputable def Cc:List FQ.C:=[⟨[Xfa,X0,X9,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X1o,X1d,Xj,Xdo,Xsh,Xv5,X3n],[2,qA6,qE9,qH6,qH7,2464393494,2049180654,20,qA2,qF4,qF0,qF3,qK5,2448296714,qA5,qA3,qK6,qA4,qK6]⟩,⟨[Xfa,X0,X9,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X1o,X1d,Xsi,X7n,X18,Xth,X3n],[3,663197727,5165736579,8510488548,qF0,5427465484,3696590241,3073770981,30,qB5,120000000600,qC1,9966763371,3672445071,2384045100,qJ6,qJ7,qJ8,2384045100]⟩,⟨[Xfa,X0,X9,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X1o,X1d,Xyk,X7n,X9b,Xht,X3n],[2,qA6,qE9,qH6,qH7,2464393494,2049180654,20,qA2,qF4,qF0,qF3,qK5,2448296714,qK6,qA5,qA3,qA4,qK6]⟩,⟨[Xfa,X9,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X37,X1d,Xj,Xdo,Xmq,X6v,X1gh,X3n],[2,qE9,qH6,qH7,2464393494,2049180654,20,qA2,qF4,qF0,qF3,qA6,2448296714,100238634,qA3,493800636,7086640732,qA4,qK6]⟩]
private theorem Ki:FQ.allOk 18 Cc=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG12863x71tr0:Rules53 .g 128 ⟨9583045568,9790651988,-9398112841,2049180654,5627023514,-7676203768,-1518308598,0,221065909,9398115961,139567346,40000000200,-3035199143,10,297019635,67925553,182593794⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have t:=h.q.hX
  have x:=h.pay.pole.1
  have o:=h.q.hi
  have d:=h.q.hv.1
  have u2:=h.q.hr
  have u4:=h.limit
  have u5:=h.q.he.1
  have u8:=h.q.hv.2
  have v0:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,l,v1,v2⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩;exact FQ.f15 Kl 0 ζ n o h.b0 h.cz h.pay.pos x un ue ezr erz kwz j l v1 v2;rcases h.zeros60 with ⟨u1,u0⟩|⟨u1,u0⟩|⟨u1,u0,u6,u3⟩|⟨u1,u0,u6,u3⟩|⟨u1,u0,u6,u3⟩|⟨u1,u0,u6,u3⟩|⟨u1,u0,u6,u3⟩;exact j0 K0 0 ζ n s t u5 d u8 u2 h.b0 h.cz av ezr erz j l u1 u0;exact j0 K0 1 ζ n s t o h.b0 h.cz u4 x ut uv rb ez ezr j l u0;exact j0 K0 2 ζ n s t u5 o d u2 h.b0 h.cz u4 x ut erz j l u3;rcases h.zero66 with y|y|y|y;exact FQ.f1 Ym 0 u1 y;exact FQ.f3 Ka 0 u0 y;rcases h.zero67 with m|m|m|⟨m,u7⟩|m|m|m;exact FQ.f1 Ym 0 u1 m;exact FQ.f3 Ka 0 u0 m;exact j0 K0 3 ζ n s t u5 o u2 h.b0 h.cz u4 x ut erz hz.hw j l m;exact j0 K0 4 ζ n s t o d u2 h.b0 h.cz u4 x ut erz j l y u7;exact j0 K0 5 ζ n s t o d u2 h.b0 h.cz x ut erz j l u3 y m;exact j0 K0 6 ζ n s t o d u2 h.b0 h.cz u4 x ut erz j l y m;exact j0 K0 7 ζ n s t u5 o d u2 h.b0 h.cz u4 x ut erz j l m;rcases h.zero67 with m|m|m|⟨m,u7⟩|m|m|m;exact FQ.f1 Ym 0 u1 m;exact FQ.f3 Ka 0 u0 m;exact j0 K0 8 ζ n s t u5 o d u2 h.b0 h.cz x ut erz j l y m;exact j0 K0 9 ζ n s t o d u2 h.b0 h.cz x ut ue erz j l y u7;exact j0 K0 10 ζ n s t o d u2 h.q.ha h.b0 h.cz x ut erz j l u3 m;exact j0 K0 11 ζ n s t o d u2 h.b0 h.cz x ut ue erz j l y m;exact j0 K0 12 ζ n s t u5 o d u2 h.b0 h.cz x ut erz j l y m;exact j0 K0 13 ζ n s t d h.q.ha h.b0 h.cz x re ut ue erz j l u6 u3;rcases h.noGPay with y|⟨y,u9⟩|y;exact FQ.f8 Kd 0 u5 d u8 h.b0 h.so az hz.hw j y;exact FQ.f1 Ym 0 u1 y;rcases h.zero67 with m|m|m|⟨m,u7⟩|m|m|m;exact FQ.f1 Ym 0 u1 m;exact FQ.f3 Ka 0 u0 m;exact j0 K0 14 ζ n s t u5 o h.b0 h.cz u4 x ut ezr erz hz.hw j l m;exact j0 K0 15 ζ n s t o d u2 h.b0 h.cz u4 x re ut erz j l u7;exact j0 K6 0 ζ n s t u5 o d u2 h.b0 h.cz x ut erz j l u3 m;exact j0 K6 1 ζ n s t o d u2 h.b0 h.cz u4 x ut ue erz j l m;exact j0 K0 7 ζ n s t u5 o d u2 h.b0 h.cz u4 x ut erz j l m;rcases h.zero67 with y|y|y|⟨y,u9⟩|y|y|y;exact FQ.f1 Ym 0 u1 y;exact FQ.f3 Ka 0 u0 y;exact j0 K0 14 ζ n s t u5 o h.b0 h.cz u4 x ut ezr erz hz.hw j l y;exact j0 K6 2 ζ n s t o d u2 h.b0 h.cz u4 x ut ue erz j l u9;exact j0 K6 3 ζ n s t u5 o d u2 h.b0 h.cz x ut erz j l u3 y;exact j0 K6 1 ζ n s t o d u2 h.b0 h.cz u4 x ut ue erz j l y;exact j0 K0 7 ζ n s t u5 o d u2 h.b0 h.cz u4 x ut erz j l y;rcases h.zeros60 with ⟨u1,u0⟩|⟨u1,u0⟩|⟨u1,u0,u6,u3⟩|⟨u1,u0,u6,u3⟩|⟨u1,u0,u6,u3⟩|⟨u1,u0,u6,u3⟩|⟨u1,u0,u6,u3⟩;exact j0 K6 4 ζ n s t u5 d u8 u2 h.b0 h.cz av ezr erz j l u1 u0;exact j0 K6 5 ζ n s t o h.b0 h.cz u4 x ut uv rb ez ezr j l u0;exact j0 K6 6 ζ n s t u5 o d u2 h.b0 h.cz u4 x ut erz j l u3;exact j0 K6 7 ζ n s t v0 o d h.b0 h.cz u4 x un ezr erz j l u3;exact j0 K6 8 ζ n s t d h.q.ha h.b0 h.cz x re ut ue erz j l u6 u3;exact j0 K6 9 ζ n s t v0 o h.b0 h.cz u4 x un rb ez ezr j l u3;exact j0 K6 10 ζ n s t v0 o h.b0 h.cz u4 x un ez ezr erz j l u3;exact FQ.f15 Kl 1 ζ n s t d u8 u2 h.b0 h.cz x ut rb ez erz j l;exact FQ.f15 Kl 2 ζ n s t v0 o h.b0 h.cz h.pay.pos x ut ez kz kwz j l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hL
  have s:=h.q.hX
  have t:=h.pay.pole.1
  have y:=h.q.hi
  have o:=h.pay.floor
  have u1:=h.q.hK
  have u4:=h.q.hv.2
  have u5:=h.q.he.2
  have u6:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,j⟩|⟨l,j⟩|⟨l,j,u2⟩|⟨l,j,u2⟩|⟨l,j⟩;rcases hf with m|m;rcases splitGap53 h.q.hp (by decide) 127 with u0|u0;exact q0 K7 0 ζ n s u5 h.q.ha u1 h.b0 h.cz t o ut cm hg ie lf j m u0;rcases h.bucket hg with x|⟨x,d⟩|⟨x,d⟩|⟨x,d⟩;rcases splitMultiple53 hb0 (by decide) (-49) with u3|u3;exact j0 K6 11 ζ h.q.hc n s u4 u1 h.b0 h.cz t un uv ie lf j u0 x u3;exact q0 K7 1 ζ h.q.hc n s y u1 h.b0 h.cz t o un uv av ie j u0 x u3;exact q0 K7 2 ζ n s u5 y u1 h.b0 h.cz t o ut av ie lf j m x d;exact q0 K7 3 ζ n s u4 u1 h.b0 h.cz t o un uv av ie lf j m x d;exact q0 K7 4 ζ n s u5 y u1 h.b0 h.cz t o ut av ie lf j m x d;exact q0 K7 5 ζ n s h.q.he.1 y h.q.ha h.b0 h.so h.cz u6 t ut cm hg ie l j m;rcases hf with m|m;exact j0 K6 12 ζ n s u5 y h.b0 h.so h.cz u6 t ut cm hg ie l j m;exact q0 K7 6 ζ n s h.q.he.1 y h.q.ha h.b0 h.so h.cz u6 t ut av cm hg l j m;exact j0 K6 13 ζ n s y u4 h.b0 h.so h.cz u6 t ut cm ie gr her l u2;exact q0 K7 7 ζ n s y u4 h.b0 h.cz t o ut av cm ie gr her hw l u2;exact q0 K7 8 ζ n s y u4 h.b0 h.cz t o ut av cm ie gr her hw l j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.pay.pole.1
  have s:=h.q.hc
  have x:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact FQ.f18 Ki 0 ζ s x l h.q.ha h.b0 h.so h.cz m n ut av hg hs hL hX wax0 wax1 j;exact q0 K7 9 ζ s l h.q.hv.2 h.b0 h.so h.cz m n ut hg ie hs hL hX wax0 wax1 j;rcases nu with j|j;exact FQ.f18 Ki 1 ζ s x l h.q.hv.1 h.q.ha h.b0 h.so h.cz m n av hg hs wax0 wax1 wax2 wax3 j;exact q0 K7 10 ζ s l h.q.hv.2 h.b0 h.so h.cz m n ut hg ie hs wax0 wax1 wax2 wax3 j;rcases nu with j|j;exact FQ.f18 Ki 2 ζ s x l h.q.ha h.b0 h.so h.cz m n ut av hg hs wax0 wax1 wax2 wax3 j;exact q0 K7 11 ζ s l h.q.hv.2 h.b0 h.so h.cz m n ut hg ie hs wax0 wax1 wax2 wax3 j;exact j0 K6 14 ζ s l h.b0 h.so h.cz m n un ur ue ie hs g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact FQ.f18 Ki 3 ζ x l h.q.ha h.b0 h.so h.cz m n ut av cm hs hL hX lmu g0x0 y j;exact q0 K7 12 ζ x l h.q.hs h.b0 h.so h.cz m n ut cm hk rv lmu xmu g0x0 y j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have s:=h.q.hX
  have t:=h.pay.pole.1
  have o:=h.q.hL
  have d:=h.q.hi
  have u0:=h.q.hc
  have u1:=h.q.he.1
  have u3:=h.q.hv.1
  have u6:=h.q.ha
  have u7:=h.pay.pos
  have v0:=high.w2
  have v2:=h.q.he.2
  have v5:=h.q.hv.2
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
   ·exact FQ.f8 Kd 1 u3 v5 u6 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Kd 2 u3 v5 u6 h.b0 h.so hg hw j wax0
   ·exact q0 K7 13 ζ u0 s u3 u6 h.b0 h.so h.cz u7 t ut hg ie hw j wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) 57 with l|l;rcases step53 k 69 with x|x;exact FQ.f8 Kd 3 u3 v5 u6 h.b0 h.so hg j wax0 x;rcases step53 i 0 with n|n;exact FQ.f9 Kg 0 v2 u3 u6 h.b0 hg la j wax0 l n;exact q0 K7 14 ζ u0 o s v5 u6 h.b0 h.cz u7 un ut hg ie j wax0 wax1 x n;rcases h.highCash64 high with ⟨x,u4⟩|x|⟨x,u4,v1,u8⟩|⟨x,u4,v1,u8⟩;exact q0 K7 15 ζ u0 o s u1 d h.b0 h.so h.cz u7 av ie j g0x0 wax0 wax1 l x;exact q0 K5 0 ζ u0 o s u1 d h.b0 h.cz u7 t ut ie j g0x0 wax0 wax1 l x;exact q0 K5 1 ζ u0 o s u1 d h.b0 h.so h.cz u7 t ut hg ie j wax0 wax1 u4;exact FQ.f9 Kg 1 v2 u3 v5 h.b0 h.so hg hw j wax0 v1
   ·exact q0 K5 2 ζ u0 u1 d u6 h.b0 h.so h.cz u7 t ut av hg j wax0 wax1 wax2 wax3
   ·rcases step53 r 89 with l|l;exact q0 K5 3 ζ u0 o u3 u6 h.b0 h.cz u7 t ut hg ie la j wax0 wax1 wax2 l;rcases h.vCases with x|⟨x,u4,v1,u8,v7,y1⟩;rcases step53 a 0 with n|n;exact q0 K5 4 ζ u0 o u1 d h.b0 h.cz u7 t av j g0x0 wax0 wax1 wax2 l x n;rcases step53 k 83 with u5|u5;exact q0 K5 5 ζ u0 o u3 h.b0 h.so h.cz u7 un ut hg ie j wax1 wax2 l n u5;exact q0 K5 6 ζ u0 o u1 d h.b0 h.cz u7 t ut hg j wax0 wax1 wax2 x n u5;exact q0 K5 7 ζ u0 o d h.b0 h.so h.cz u7 t hg ie j wax0 wax1 wax2 x u4 y1
   ·rcases h.mains60 high with ⟨l,m⟩|⟨l,m,u9,u2⟩|⟨l,m,u9,u2⟩|⟨l,m,u9,u2,v6⟩|⟨l,m,u9,u2,v6⟩;exact q0 K5 8 ζ u0 s u1 d h.b0 h.cz av ie lm j v0 g0x0 wax0 wax1 wax2 l m;rcases splitGap53 h.q.hp (by decide) 42 with x|x;rcases step53 p 373 with n|n;exact FQ.f9 Kg 2 v2 u3 v5 j g0x0 wax0 m u2 x n;exact q0 K5 9 ζ u0 s v2 u3 u6 h.b0 h.cz t ut hg lm v0 wax0 wax1 wax2 x n;rcases h.vCases with n|⟨n,v8,y3,y4,y5,y2⟩;rcases step53 p 399 with u5|u5;exact q0 K5 10 ζ u0 s h.b0 h.cz t ut ie j g0x0 wax0 wax1 wax2 m u2 x n u5;exact q0 K5 11 ζ u0 s u1 d h.b0 h.cz t ut j g0x0 wax0 wax1 wax2 m x n u5;exact q0 K5 12 ζ u0 s d h.b0 h.cz t ie j g0x0 wax0 wax1 wax2 u2 x n v8 y2;rcases h.vCases with x|⟨x,u4,v1,u8,v7,y1⟩;rcases splitGap53 h.q.hp (by decide) 42 with n|n;exact FQ.f6 Kj 0 v2 u6 hg lm m x n;exact q0 K5 13 ζ u0 s d h.b0 h.cz t ut lm j g0x0 wax0 wax1 wax2 m u2 x n;exact FQ.f6 Kj 1 v2 d v0 u9 x u4;exact q0 K5 14 ζ u0 s u1 u3 h.b0 h.cz t ut ie lm j g0x0 wax0 wax1 wax2 m u2;exact q0 K5 14 ζ u0 s u1 u3 h.b0 h.cz t ut ie lm j g0x0 wax0 wax1 wax2 m u2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨l,m⟩|⟨l,m,u9,u2⟩|⟨l,m,u9,u2⟩|⟨l,m,u9,u2,v6⟩|⟨l,m,u9,u2,v6⟩;exact q0 K5 15 ζ u0 o s u1 d h.b0 h.cz av ie lm j v0 g0x0 wax0 y7 l m;exact q0 K1 0 ζ u0 o s u1 d u3 h.b0 h.cz t ut j v0 g0x0 wax0 y7 m u2;exact q0 K1 1 ζ u0 o s d h.b0 h.cz t ut ie lm v0 high.w5 g0x0 wax0 y7 m u2;exact q0 K1 2 ζ u0 o s u1 u3 h.b0 h.cz t ut ie lm j g0x0 wax0 y7 m u2;exact q0 K1 2 ζ u0 o s u1 u3 h.b0 h.cz t ut ie lm j g0x0 wax0 y7 m u2
    ·rcases h.mains60 high with ⟨l,m⟩|⟨l,m,u9,u2⟩|⟨l,m,u9,u2⟩|⟨l,m,u9,u2,v6⟩|⟨l,m,u9,u2,v6⟩;exact q0 K1 3 ζ u0 o s u1 d h.b0 h.cz av ie lm j v0 g0x0 wax1 ge8 l m;exact q0 K1 4 ζ u0 o s u1 d u3 h.b0 h.cz t ut j v0 g0x0 wax1 ge8 m u2;exact q0 K1 5 ζ u0 o s d h.b0 h.cz t ut ie lm v0 high.w5 g0x0 wax1 ge8 m u2;exact q0 K1 6 ζ u0 o s u1 u3 h.b0 h.cz t ut ie lm j g0x0 wax1 ge8 m u2;exact q0 K1 6 ζ u0 o s u1 u3 h.b0 h.cz t ut ie lm j g0x0 wax1 ge8 m u2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with l|⟨l,m⟩|l;exact q0 K1 7 ζ o s u1 d u6 h.b0 h.cz u7 t ut av la j g0x0 g0x1 y l;exact q0 K1 8 ζ s u1 d u6 h.b0 h.so h.cz u7 t ut av j g0x0 g0x1 y l m;rcases h.mains60 high with ⟨x,u4⟩|⟨x,u4,v1,u8⟩|⟨x,u4,v1,u8⟩|⟨x,u4,v1,u8,v7⟩|⟨x,u4,v1,u8,v7⟩;exact q0 K1 9 ζ o s u1 d h.b0 h.cz av ie lm j v0 g0x0 g0x1 y l x u4;rcases splitGap53 h.q.hp (by decide) 85 with n|n;rcases step53 r 170 with u5|u5;exact FQ.f7 Kk 0 u3 v5 u6 lm j g0x0 u4 u5;rcases h.vCases with v3|⟨v3,y6,y8,y9,w0,w1⟩;exact q0 K1 10 ζ o s u6 h.b0 h.cz t ut j g0x0 g0x1 y l v1 u8 n u5 v3;exact FQ.f7 Kk 1 v2 v5 j v0 g0x0 n v3 y6;exact q0 K1 11 ζ o s d h.b0 h.cz t ut ie j g0x0 g0x1 y l u4 v1 u8 n;rcases h.vCases with n|⟨n,v8,y3,y4,y5,y2⟩;rcases step53 k 181 with u5|u5;exact FQ.f8 Kd 4 v2 lm j g0x0 l u4 n u5;rcases step53 e 0 with v3|v3;exact FQ.f3 Ka 1 d u4 n v3;rcases step53 p 192 with v9|v9;rcases step53 w 341 with v4|v4;exact FQ.f9 Kg 3 v2 j g0x0 l v1 u8 n u5 v9 v4;exact q0 K1 12 ζ o s d h.b0 h.cz t ut lm j g0x0 g0x1 y u8 n u5 v3 v4;rcases step53 r 170 with v4|v4;exact FQ.f7 Kk 2 v2 u6 lm j v0 g0x0 u4 v4;rcases step53 w 341 with y0|y0;exact q0 K1 13 ζ o s v2 d h.b0 h.cz t ut j g0x0 g0x1 y u8 n u5 v4 y0;exact q0 K1 14 ζ o s d h.b0 h.cz t ut lm j g0x0 g0x1 y n u5 v3 v9 y0;exact FQ.f6 Kj 1 v2 d v0 v1 n v8;exact q0 K1 15 ζ o s u1 u3 h.b0 h.cz t ut ie lm j g0x0 g0x1 y l u4 u8;exact q0 K1 15 ζ o s u1 u3 h.b0 h.cz t ut ie lm j g0x0 g0x1 y l u4 u8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with l|⟨l,m,u9⟩|l;exact q0 Kh 0 ζ o s u1 d u6 h.b0 h.so h.cz u7 t ut av j g0x0 g0x1 y l;exact q0 Kh 1 ζ u1 d u6 h.b0 h.so h.cz u7 t ut lm v0 g0x0 g0x1 y l m u9;exact q0 Kh 2 ζ o s u1 d u3 h.b0 h.cz t h.pay.floor ut lm j v0 g0x0 g0x1 y l
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 Kh 3 ζ o s u1 d u3 u6 h.b0 h.cz u7 t ut la j v0 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG12863x71tr0

section ProofsLocalPay72PriceProofG12863x74tnegr0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cd:List FQ.C:=[⟨[X8s,X8t],[1,1]⟩,⟨[X117,X118],[1,1]⟩]
private theorem Kb:FQ.allOk 3 Cd=true:=by decide +kernel
@[reducible] private noncomputable def Ce:List FQ.C:=[⟨[X1,X7,X22,X1f,X4f,X5s,X5t,Xwy,X5u],[1,51,43,2,2,1,4,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X8y,Xwy,X4t8,X4t9],[14,6,6,2,2,12,1,6,10]⟩,⟨[X1,X1y,X5,X1f,X3k,X8y,X4l,X40,Xr7],[14,6,1,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X8y,X4l,X40,Xr8],[14,6,1,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X8y,X40,Xrt,X1j6],[56,24,4,8,8,8,-4,-1,20]⟩]
private theorem Ke:FQ.allOk 8 Ce=true:=by decide +kernel
@[reducible] private noncomputable def Cf:List FQ.C:=[⟨[Xmy,X0,X1,X6k,X6,X3,Xa,X8,Xk,X1r,Xm,Xf,X2e,X4,Xj,X18],[2,qE1,6719218077,160,qJ9,qD3,qA2,19574716304,2490322757,5954294695,2490322597,6907790244,-3928060056,qD7,qE5,qD8]⟩,⟨[Xmy,X0,Xp,Xz,Xc,X1,X6,X3,Xa,X8,X2,Xl,X4i,X2i,X87,X7c],[1,qA9,qA7,qB4,5185882131,4604769457,qB1,qA1,qA0,qB8,qB9,2490321637,3453895602,qC4,807025659,qA8]⟩]
private theorem Km:FQ.allOk 15 Cf=true:=by decide +kernel
@[reducible] private noncomputable def Cg:List FQ.C:=[⟨[Xmy,X0,Xp,Xz,X9,X5,Xd,Xg,X1i,X6,X3,Xm,Xf,X14,X2a,X2d,Xf0],[1,qA9,qA7,qB4,6262886877,19121679363,2037284374,17644093,qE6,qB1,qA1,1413317553,11827936362,-1886681047,qA8,7275145924,qA0]⟩,⟨[Xmy,X0,Xp,Xz,X1,X6,X3,Xs,X8,X2,Xr,X8l,Xl,Xm,X14,X2a,X5o],[6,qI0,qI1,qL2,15478032268,qI2,qG5,qG6,47141794611,qK1,1745684562,qA2,37471452732,8585769876,-15105256225,qI3,qG6]⟩,⟨[Xmy,X0,Xp,Xz,X9,X1,X5,Xg,X6,X3,Xs,X8,X2,Xf,X14,X2a,X72],[1,qA9,qA7,qB4,313630579,qK7,qI4,qF8,qB1,qA1,qE6,qB8,qB9,qI5,qC8,qA8,qB0]⟩,⟨[Xmy,X0,Xp,Xz,X9,X1,Xg,X6,X3,Xs,X8,X2,Xf,X16,X14,X2a,X54],[2,qE1,qD7,qE5,2419746065,2624663860,2861923292,qJ9,qD3,qD0,15352407738,qC4,10793786301,qI4,-2377688634,qD8,qA0]⟩,⟨[Xmy,X0,Xp,Xz,X1,X5,Xg,X6,X3,Xs,X8,X2,Xf,X14,X2a,X2h,X57],[1,qA9,qA7,qB4,qK7,301025283,qE0,qB1,qA1,qE6,qB8,qB9,4849569062,qC8,qA8,733124516,qB0]⟩,⟨[Xmy,X0,Xp,Xz,X1,X5,Xg,X6,X3,X8,X2,Xf,X14,X2a,X2v,X2h,X4m],[2,qE1,qD7,qE5,4020337320,602050566,7048943672,qJ9,qD3,15352407738,qC4,9699138124,-2377688634,qD8,qB0,1815167397,qB0]⟩,⟨[Xmy,X0,Xp,Xz,X1,X5,Xg,X6,X3,Xs,X8,X2,Xf,X14,X2a,X2h,X4u],[6,qI0,qI1,qL2,7873991580,1806151698,16959810636,qI2,qG5,qD9,46057223214,12666925698,29097414372,-7133065902,qI3,3003073636,qB0]⟩,⟨[Xmy,X0,Xp,Xz,X1,X5,Xg,X6,X3,Xs,X8,X2,Xf,X14,X2a,X2h,X59],[12,2669008896,3527880552,119667396,15747983160,14777691076,33919621272,2512212144,30325783212,qD9,92114446428,25333851396,63777522584,-14266131804,2484071184,423453432,qB0]⟩,⟨[Xmy,X0,Xp,Xz,X9,X1,X5,Xg,X6,X3,X8,X2,Xf,X14,X2a,X83,X54],[1,qA9,qA7,qB4,3453895864,2010168660,qI4,qF8,qB1,qA1,qB8,qB9,qI5,qC8,qA8,qE6,qB0]⟩,⟨[Xmy,X0,Xp,Xz,X1,X5,Xg,X6,X3,X8,X2,X1r,Xf,X14,X2a,X83,X57],[1,qA9,qA7,qB4,1277044144,301025283,2093510590,qB1,qA1,8042766127,1744592025,733124516,4849569062,qC8,qA8,qE6,qB0]⟩,⟨[Xmy,X0,Xp,Xz,X1,X5,Xg,X1i,X6,X3,X8,X2,Xf,X14,X2a,X2v,X4m],[125,27802176000,36748755750,1246535375,178664386620,182841552135,313497261710,54455021910,26168876500,315893575125,959525483625,263894285375,678802828630,-148605539625,25875741500,3453895864,5269063261]⟩,⟨[Xmy,X0,Xp,Xz,X1,X5,Xg,X6,X3,X8,X2,X1r,Xf,X14,X2a,X83,X4u],[6,qI0,qI1,qL2,7662264864,1806151698,13956737000,qI2,qG5,47558760032,11165388880,3003073636,29097414372,-7133065902,qI3,qD9,qB0]⟩,⟨[Xmy,X0,Xp,Xz,X1,X5,Xg,X6,X3,X8,X2,X1r,Xf,X14,X2a,X83,X59],[12,2669008896,3527880552,119667396,18115876648,14777691076,33496167840,2512212144,30325783212,92326173144,25122124680,423453432,63777522584,-14266131804,2484071184,qD9,qB0]⟩,⟨[Xmy,X0,Xp,Xz,X5,X1i,X6,X3,X8,X1e,X2,X1r,Xf,X14,X2a,X2z,X73],[1,qA9,qA7,qB4,1696700343,800,qB1,qA1,8332369434,467547681,1454988718,1312331130,5547406592,qC8,qA8,qK8,qB0]⟩,⟨[Xmy,X0,Xp,Xz,X9,X1,X5,Xg,X6,X3,Xs,X8,X2,Xf,X14,X2a,X54],[1,qA9,qA7,qB4,3453895864,qK7,qI4,qF8,qB1,qA1,qE6,qB8,qB9,qI5,qC8,qA8,qB0]⟩,⟨[Xmy,X0,Xp,Xz,X1,X5,Xg,X6,X3,Xs,X8,X2,X1r,Xf,X14,X2a,X57],[1,qA9,qA7,qB4,579207414,301025283,2093510590,qB1,qA1,qE6,8042766127,1744592025,733124516,4849569062,qC8,qA8,qB0]⟩]
private theorem K2:FQ.allOk 16 Cg=true:=by decide +kernel
@[reducible] private noncomputable def Ch:List FQ.C:=[⟨[Xmy,X0,Xp,Xz,X9,X1,X5,Xg,X6,X3,X8,X2,Xf,X14,X2a,X2t,X4m],[11,2446591488,3233890506,109695113,3449936369,16529161420,14476665793,31092986166,2302861132,27798634611,84438242559,23222697113,58927953522,-13077287487,2277065252,209351019,558269384]⟩,⟨[Xmy,X0,Xp,Xz,X1,X5,Xg,X6,X3,Xs,X8,X2,X1r,Xf,X14,X2a,X4u],[6,qI0,qI1,qL2,4870917944,1806151698,13956737000,qI2,qG5,qD9,47558760032,11165388880,3003073636,29097414372,-7133065902,qI3,qB0]⟩,⟨[Xmy,X0,Xp,Xz,X1,X5,Xg,X6,X3,Xs,X8,X2,X1r,Xf,X14,X2a,X59],[12,2669008896,3527880552,119667396,15324529728,14777691076,33496167840,2512212144,30325783212,qD9,92326173144,25122124680,423453432,63777522584,-14266131804,2484071184,qB0]⟩,⟨[Xmy,X0,Xp,Xz,X9,X1,X5,Xg,X6,X3,X8,X2,Xf,X14,X2a,X2y,X4m],[10,2224174080,2939900460,99722830,4183060885,13123319300,16966987430,28266351060,2093510120,25271486010,76762038690,21111542830,55474057920,-11888443170,2070059320,209351019,488485711]⟩,⟨[Xmy,X0,Xp,Xz,X9,X5,Xd,Xg,X1i,X6,X3,Xm,Xf,X4t,X9c,X2d,Xf0],[1,qA9,qA7,qB4,6262886877,19121679363,2037284374,17644093,qE6,qB1,qA1,1413317553,11827936362,-1886681047,qA8,7275145924,qA0]⟩,⟨[Xmy,X0,Xp,Xz,X1,X6,X3,Xs,X8,X2,Xr,X8l,Xl,Xm,X4t,X9c,X5o],[6,qI0,qI1,qL2,15478032268,qI2,qG5,qG6,47141794611,qK1,1745684562,qA2,37471452732,8585769876,-15105256225,qI3,qG6]⟩,⟨[Xmy,X0,Xp,Xz,X9,X1,X5,Xg,X6,X3,Xs,X8,X2,Xf,X4t,X9c,X72],[1,qA9,qA7,qB4,313630579,qK7,qI4,qF8,qB1,qA1,qE6,qB8,qB9,qI5,qC8,qA8,qB0]⟩,⟨[Xmy,X0,Xp,Xz,Xc,X1,X5,X6,X3,Xs,X8,Xk,Xm,Xf,X4t,X9c,X2v],[1,qA9,qA7,qB4,qK8,2708005390,3162948575,qB1,qA1,2093510190,qI6,qC4,qC4,2058222142,qC8,qA8,qB0]⟩,⟨[Xmy,X0,Xp,Xz,X5,X1i,X6,X3,X8,X1e,X2,X1r,Xf,X4t,X9c,X2z,X73],[1,qA9,qA7,qB4,1696700343,800,qB1,qA1,8332369434,467547681,1454988718,1312331130,5547406592,qC8,qA8,qK8,qB0]⟩,⟨[Xmy,X0,Xp,Xz,Xc,X1,X6,X3,Xs,X8,Xk,X8l,Xl,Xm,X4t,X9c,X2t],[50,11120870400,14699502300,498614150,32291947565,272599319038,10467550600,126357430050,249809700880,483502909376,53953087628,244374926,201904627010,134000507520,-58220341220,10350296600,3122621261]⟩,⟨[Xmy,X0,Xp,Xz,Xc,X1,X6,X3,Xs,X8,Xk,Xl,Xm,Xf,X4t,X9c,X2y],[1,qA9,qA7,qB4,1418356350,3732077195,qB1,qA1,4884857110,qI6,qF8,2419745265,qE0,662548682,qC8,qA8,qB0]⟩,⟨[Xmy,X0,Xp,Xz,X9,X5,Xd,Xg,X1i,X6,X3,Xm,Xf,X69,X77,X2d,Xf0],[1,qA9,qA7,qB4,6262886877,19121679363,2037284374,17644093,qE6,qB1,qA1,1413317553,11827936362,1886681047,qA8,7275145924,qA0]⟩,⟨[Xmy,X0,Xp,Xz,X1,X6,X3,Xs,X8,X2,Xr,X8l,Xl,Xm,X69,X77,X5o],[6,qI0,qI1,qL2,15478032268,qI2,qG5,qG6,47141794611,qK1,1745684562,qA2,37471452732,8585769876,15105256225,qI3,qG6]⟩,⟨[Xmy,X0,Xp,Xz,X9,X1,X5,Xg,X6,X3,Xs,X8,X2,Xf,X69,X77,X72],[1,qA9,qA7,qB4,313630579,qK7,qI4,qF8,qB1,qA1,qE6,qB8,qB9,qI5,qF1,qA8,qB0]⟩,⟨[Xmy,X0,Xp,Xz,Xc,X1,X5,X6,X3,Xs,X8,Xk,Xm,Xf,X69,X77,X2v],[1,qA9,qA7,qB4,qK8,2708005390,3162948575,qB1,qA1,2093510190,qI6,qC4,qC4,2058222142,qF1,qA8,qB0]⟩,⟨[Xmy,X0,Xp,Xz,X5,X1i,X6,X3,X8,X1e,X2,X1r,Xf,X69,X77,X2z,X73],[1,qA9,qA7,qB4,1696700343,800,qB1,qA1,8332369434,467547681,1454988718,1312331130,5547406592,qF1,qA8,qK8,qB0]⟩]
private theorem K3:FQ.allOk 16 Ch=true:=by decide +kernel
@[reducible] private noncomputable def Ci:List FQ.C:=[⟨[Xmy,X0,Xp,Xz,Xc,X1,X6,X3,Xs,X8,Xk,X8l,Xl,Xm,X69,X77,X2t],[50,11120870400,14699502300,498614150,32291947565,272599319038,10467550600,126357430050,249809700880,483502909376,53953087628,244374926,201904627010,134000507520,58220341220,10350296600,3122621261]⟩,⟨[Xmy,X0,Xp,Xz,Xc,X1,X6,X3,Xs,X8,Xk,Xl,Xm,Xf,X69,X77,X2y],[1,qA9,qA7,qB4,1418356350,3732077195,qB1,qA1,4884857110,qI6,qF8,2419745265,qE0,662548682,qF1,qA8,qB0]⟩,⟨[Xgo,Xy,X1k,X1,Xd,X7,Xe,X4,Xa,X8,X2,X37,X1o,Xh,X4ta,Xh7,X2g],[1,qA7,qB4,8110923467,qK9,941947522,1151298534,qA1,qA0,qB8,qB9,qA9,3609692460,qH2,2145504464,qA8,3228102636]⟩,⟨[Xgo,Xy,X1k,X1,Xd,X7,Xe,X4,Xa,X8,X2,X37,X1o,Xh,X14,X5g,X2g],[1,qA7,qB4,5965419003,qK9,941947522,1151298534,qA1,qA0,qB8,qB9,qA9,7900701388,qH2,84641680,qA8,5373607100]⟩,⟨[Xgo,X1k,X1,Xd,X7,Xe,X4,Xa,X8,X2,X37,Xh,X46,Xbr,Xqf,Xtg,Xj],[1,qB4,11339026103,1846618649,941947522,1151298534,qA1,qA0,qB8,qB9,qA9,2946300056,2846512812,2527094288,536376116,qA8,qA7]⟩,⟨[Xgo,X0,X9,X1,Xg,X6k,X6,X4,Xa,X8,X2,X1d,X3o,X1v,Xmp,Xt6,Xht],[2,qE1,qF9,12673512772,1044219625,982015174,qJ9,qD3,qA2,15352407738,qC4,338566720,8720979401,6137860440,qD7,qE5,qD8]⟩]
private theorem Kc:FQ.allOk 16 Ci=true:=by decide +kernel
@[reducible] private noncomputable def Cj:List FQ.C:=[⟨[Xgo,Xy,X1k,X9,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X37,X1o,Xb3,Xh7,X6j],[2,qD7,qE5,qF9,qI7,qI8,4033337884,4452039908,qD3,qA2,qG7,qE4,qK0,qE1,7203631416,1969188,qD8,6448328520]⟩,⟨[Xgo,Xy,Xc,X1,X6,X4,Xa,X8,Xk,Xq,X37,X1o,X14,X5g,X6j,X18,X3g5,X4tb],[4,1175960184,56618845392,39162607952,837404048,10108594404,558269384,39149432608,95888119828,37592451364,889669632,63798851480,10887978095,828023728,37592451364,39889132,58295668464,51408033772]⟩,⟨[Xgo,Xy,X9,X1,X12,X7,Xe,X4,Xa,X8,Xq,X37,Xh,X14,X5g,X6j,X18,X4tc],[3,qC9,5798734649,19831974901,47460652,4249098972,4877152008,qC5,qB5,qE7,qC4,qD5,4463421925,965553243,qC7,4269769218,qD2,9004539270]⟩,⟨[Xgo,Xy,X1k,X9,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X37,X14,X5g,X6j,X6v],[2,qD7,qE5,qF9,qI7,qI8,4033337884,4452039908,qD3,qA2,qG7,qE4,qK0,qE1,1244004780,qD8,6448328520,7203631416]⟩,⟨[Xgo,Xy,X1k,X1,Xd,X6,X4,X8,X1g,X2,Xq,X37,Xh,X46,Xbr,X4r,Xtg,X69],[1,qA7,qB4,14722609757,7882246011,qB1,qA1,7885554888,qA0,1901803264,qA0,qA9,1376299484,2846512812,817526370,5128703754,qA8,1391160075]⟩,⟨[Xgo,Xy,X1k,X1,Xd,X6,X4,X8,X1g,X2,Xq,X37,Xh,X46,Xbr,X4r,Xxz,X2l],[1,qA7,qB4,14722609757,7882246011,qB1,qA1,7885554888,qA0,1901803264,qA0,qA9,1376299484,2846512812,817526370,5128703754,770142279,qA8]⟩,⟨[Xgo,Xy,X1k,X1,Xd,X6,X4,X8,X1g,X2,Xq,X37,Xh,X46,Xbr,X4r,X70,X5g],[1,qA7,qB4,14722609757,7882246011,qB1,qA1,7885554888,qA0,1901803264,qA0,qA9,1376299484,2846512812,817526370,5128703754,770142279,qA8]⟩,⟨[Xgo,X0,X1,Xd,X7,Xe,X4,Xa,X8,X2,X1o,Xh,X1d,Xj,Xdo,Xtx,Xv5,X3m],[1,qA9,5965419003,qK9,772664162,982015174,qA1,qA0,qB8,qB9,7678283980,qH2,169283360,qA7,qB4,qI9,qA8,qI9]⟩,⟨[Xgo,X0,X1,Xd,X7,Xe,X4,Xa,X8,X2,X1o,Xh,X1d,Xty,X7n,X18,Xth,X3m],[1,qA9,5965419003,qK9,772664162,982015174,qA1,qA0,qB8,qB9,7678283980,qH2,169283360,qI9,qA7,qB4,qA8,qI9]⟩,⟨[Xgo,X0,X1,Xd,X7,Xe,X4,Xa,X8,X2,X1o,Xh,X1d,Xxm,X7n,X9b,Xht,X3m],[1,qA9,5965419003,qK9,772664162,982015174,qA1,qA0,qB8,qB9,7678283980,qH2,169283360,qI9,qA7,qB4,qA8,qI9]⟩,⟨[Xgo,X9,X1,Xg,X7,Xe,X4,Xa,X8,X2,X37,Xv,X3o,Xt8,Xpa,X6v,X28d,X3m],[2,qF9,9392294296,2254374995,1883895044,2302597068,qD3,qA2,15352407738,qC4,qE1,677133440,4792918705,qD7,qE5,1706815376,qD8,1849960250]⟩,⟨[Xgo,X0,X1k,X5,X12,X7,Xe,X4,Xa,X8,Xq,X1o,Xh,X7k,Xn,X4t,Xj,Xqq],[3,qD5,qD2,18962422419,7320758667,9791155732,10419208768,qC5,qB5,qE7,qC4,13879343806,qF2,9352872265,-11543067233,3736581623,qC9,qC7]⟩,⟨[Xgo,X0,Xy,X1k,Xd,X12,X6,X4,Xa,Xk,X2,X1o,Xh,Xn,Xa5,X3p,Xm4,X5l],[4,889669632,1175960184,39889132,35915628292,8444617132,837404048,10108594404,558269384,61409630952,39149432608,4613513384,1676823072,-8444617132,3601019537,828023728,22260199540,76755059316]⟩,⟨[Xgo,X0,Xy,X1k,X9,X1,X7,Xe,X4,Xa,Xq,Xh,Xn,X1v,Xa5,X3p,Xqt,X2d],[9,2001756672,2645910414,89750547,17443664599,59828149267,12699836264,14583995372,22744337409,1256106114,12666925698,13580108383,-12666925698,2286520584,2872929403,1863053388,27250921070,88086223368]⟩,⟨[Xgo,X0,Xy,X1k,X9,X1,X6,X4,Xa,X8,X2,Xh,Xn,X1v,Xa5,X3p,Xqt,X5b],[1,qA9,qA7,qB4,2151192697,19188764829,qB1,qA1,qA0,qB8,qB9,9398112841,3453895602,9976721424,-491007587,qA8,11130099770,3453895602]⟩,⟨[Xgo,X0,Xy,X1k,Xc,X1,X7,Xe,X4,Xa,X8,X2,X1o,Xh,Xn,Xa5,X3p,Xmz],[1,qA9,qA7,qB4,74827257,3815976163,2016668942,2226019954,qA1,qA0,qB8,qB9,3379398300,494033025,-3224164260,622002390,qA8,3224164260]⟩]
private theorem K8:FQ.allOk 17 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[⟨[Xgo,X0,X9,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X1o,Xn,Xnh,Xj,Xdo,X5i],[2,qE1,qF9,qI7,qI8,4033337884,4452039908,qD3,qA2,qG7,qE4,qK0,6758796600,-6448328520,1244004780,qD7,qE5,qD8]⟩,⟨[Xgo,X0,Xy,X5,X12,X7,Xe,X4,Xa,X8,X2,X1o,Xh,Xn,X7b,X18,X9q,Xwr],[3,qD5,qC9,14740113853,20895939498,9791155732,10419208768,qC5,qB5,qG8,qJ0,32585088336,qF2,-20895939498,3736581623,qD2,qC7,18705744530]⟩,⟨[Xgo,X0,Xy,X9,X1,X6,X4,Xa,X8,Xq,Xn,X1v,X7b,X18,X9q,Xn3,Xi,Xs1],[3,qD5,qC9,qF2,29371955964,qE8,qC5,qB5,qE7,qC4,10361686806,29930164272,-1473022761,qD2,qC7,33390299310,23972029957,14583995372]⟩,⟨[Xgo,X0,Xy,X9,X1,X7,Xe,X4,Xa,X8,X2,X1o,Xn,X7b,X18,X9q,Xi,Xi9],[1,qA9,qA7,qH2,3321943138,2016668942,2226019954,qA1,qA0,qB8,qB9,3379398300,-3224164260,622002390,qB4,qA8,494033025,3224164260]⟩,⟨[Xgo,X0,Xy,X1,X7,Xe,X4,Xa,X8,X1o,Xh,Xn,X7b,X18,X9q,X1j,X75,Xo],[1,qA9,qA7,3741148906,2016668942,2226019954,qA1,qA0,qI6,3379398300,qH2,-3224164260,622002390,qB4,qA8,74827257,-3224164260,qC4]⟩,⟨[Xgo,X0,X1k,X9,X1,X6,X4,Xq,Xh,X15,Xn,Xu,X1v,X4g,Xj,X2l,X2d,Xb4],[3,qD5,qD2,420064133,7216184955,qE8,qC5,qE0,14061162993,11130099632,32657173980,qE0,qG9,-5660043141,qC9,qC7,21825437772,qB5]⟩,⟨[Xgo,X0,X1k,Xc,X5,X12,X6,X4,X8,X2,X1o,X15,Xu,X4g,Xj,X2l,Xs2,Xpb],[3,qD5,qD2,28120925734,13252408701,19010269158,qE8,qC5,qG8,qJ0,16140234884,6336756386,10361686806,-1473022761,qC9,qC7,35715299424,qB5]⟩,⟨[Xgo,X0,X1k,X9,X1,X6,X4,X8,X2,Xn,X1v,X4g,Xj,X2l,X6c,X3u,Xbc,Xi],[1,qA9,qB4,3245840874,6859737722,qB1,qA1,qB8,qB9,3471539626,10012009472,qC8,qA7,qA8,2773702896,qB0,5600338002,9398112841]⟩,⟨[Xgo,X0,X1k,X1,X6,X4,X8,Xh,Xn,X1v,X4g,Xj,X2l,X3u,Xbc,X1j,X75,Xo],[1,qA9,qB4,21200390180,qB1,qA1,qI6,14340652458,6245242522,15559415264,qC8,qA7,qA8,qB0,13921446690,-4942539617,5547405792,qC4]⟩,⟨[Xgo,X0,X1k,X1,X6,X4,X8,X2,X15,Xn,X1v,X4g,Xj,X2l,X34,X6b,Xi,Xbc],[9,2001756672,89750547,22841415758,1884159108,22744337409,69085834821,19000388547,25016258136,68768243838,65091827112,-10699598853,2645910414,1863053388,5515214194,628053057,102659290903,12878654814]⟩,⟨[Xgo,X0,X1k,X9,X5,X6,X4,X8,X2,Xh,X15,Xn,X1v,X4g,Xj,X2l,X55,X56],[3,qD5,qD2,13498077620,1576557843,qE8,qC5,qG8,qJ0,29770896366,16783369844,43963714404,qG9,-5660043141,qC9,qC7,8479905318,qB5]⟩,⟨[Xgo,X0,Xy,X1k,X9,X1,X6,X4,Xq,Xh,X15,Xn,Xu,X1v,X70,Xjx,X2d,Xb4],[3,qD5,qC9,qD2,420064133,7216184955,qE8,qC5,qE0,14061162993,11130099632,32657173980,qE0,qG9,qJ1,qC7,21825437772,qB5]⟩,⟨[Xgo,X0,Xy,X1k,X1,X5,X6,X4,X8,X2,X15,Xn,Xu,X1v,X70,Xjx,X6c,X3u],[1,qA9,qA7,qB4,2638461260,4560686243,qB1,qA1,qB8,qB9,243858897,2092478086,3489699771,6278450804,qF1,qA8,663064665,qB0]⟩,⟨[Xgo,X0,Xy,X1k,Xc,X1,X6,X4,X8,X2,Xr,Xn,Xu,X2u,X1v,X70,Xjx,X6b],[2,qE1,qD7,qE5,139088260,2624663860,qJ9,qD3,15817153411,3757562893,929491346,-1395673460,5164520314,2302597022,12556901608,2377688634,qD8,qA0]⟩,⟨[Xgo,X0,Xy,X1k,X9,X5,X6,X4,X8,X2,Xh,X15,Xn,X1v,X70,Xjx,X55,X56],[3,qD5,qC9,qD2,13498077620,1576557843,qE8,qC5,qG8,qJ0,29770896366,16783369844,43963714404,qG9,qJ1,qC7,8479905318,qB5]⟩,⟨[Xgo,X0,Xy,X1k,X9,X1,X6,X4,Xq,Xh,X15,Xn,Xu,X1v,X5g,Xa6,X2d,Xb4],[3,qD5,qC9,qD2,420064133,7216184955,qE8,qC5,qE0,14061162993,11130099632,32657173980,qE0,qG9,qC7,qJ1,21825437772,qB5]⟩]
private theorem K4:FQ.allOk 17 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[⟨[Xgo,X0,Xy,X1k,X1,X5,X6,X4,X8,X2,X15,Xn,Xu,X1v,X5g,Xa6,X6c,X3u],[1,qA9,qA7,qB4,2638461260,4560686243,qB1,qA1,qB8,qB9,243858897,2092478086,3489699771,6278450804,qA8,qF1,663064665,qB0]⟩,⟨[Xgo,X0,Xy,X1k,Xc,X1,X6,X4,X8,X2,Xr,Xn,Xu,X2u,X1v,X5g,Xa6,X6b],[2,qE1,qD7,qE5,139088260,2624663860,qJ9,qD3,15817153411,3757562893,929491346,-1395673460,5164520314,2302597022,12556901608,qD8,2377688634,qA0]⟩,⟨[Xgo,X0,Xy,X1k,X9,X5,X6,X4,X8,X2,Xh,X15,Xn,X1v,X5g,Xa6,X55,X56],[3,qD5,qC9,qD2,13498077620,1576557843,qE8,qC5,qG8,qJ0,29770896366,16783369844,43963714404,qG9,qC7,qJ1,8479905318,qB5]⟩,⟨[Xgo,Xy,X1k,X9,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,Xn,X7r,X1s,X5i,X13n],[3,qC9,qD2,qF2,9965829414,qE4,5450184214,6050006826,6678059862,qC5,qB5,qE7,qC4,-9672492780,-10805447124,-667252224,qC7,1866007170]⟩,⟨[Xgo,X1k,X9,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,Xn,X7r,X1s,X5i,X13o,Xj],[3,qD2,qF2,9965829414,qE4,5450184214,6050006826,6678059862,qC5,qB5,qE7,qC4,-9672492780,-10805447124,-667252224,qC7,1866007170,qC9]⟩,⟨[Xgo,Xy,X1k,X9,X1,X6,X4,Xq,Xh,X15,Xn,Xu,X7r,X1s,X5i,Xet,X2d,Xb4],[3,qC9,qD2,420064133,7216184955,qE8,qC5,qE0,14061162993,11130099632,32657173980,qE0,29333487868,-667252224,qC7,qJ1,21825437772,qB5]⟩,⟨[Xgo,Xy,X1k,X1,X5,X6,X4,X8,X2,X15,Xn,Xu,X7r,X1s,X5i,Xet,X6c,X3u],[1,qA7,qB4,2638461260,4560686243,qB1,qA1,qB8,qB9,243858897,2092478086,3489699771,6056033396,-222417408,qA8,qF1,663064665,qB0]⟩,⟨[Xgo,Xy,X1k,X1,X12,X6,X4,X8,X2,X15,Xn,X7r,X1s,X5i,Xet,X34,X6b,Xi],[1,qA7,qB4,1027475569,715480823,qB1,qA1,qB8,qB9,3018077845,qI5,6056033396,-222417408,qA8,qF1,215312231,qB0,11009098532]⟩,⟨[Xgo,Xy,X1k,X9,X5,X6,X4,X8,X2,Xh,X15,Xn,X7r,X1s,X5i,Xet,X55,X56],[3,qC9,qD2,13498077620,1576557843,qE8,qC5,qG8,qJ0,29770896366,16783369844,43963714404,29333487868,-667252224,qC7,qJ1,8479905318,qB5]⟩,⟨[Xgo,Xy,X1k,X9,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,Xn,X8o,X2n,X5i,X15k],[2,qD7,qE5,qF9,qI7,qI8,4033337884,4452039908,qD3,qA2,qG7,qE4,qK0,-6448328520,-7055353144,148278272,qD8,1244004780]⟩,⟨[Xgo,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X15,Xu,X8o,X2n,X5i,Xuc,Xj,Xdo],[12,12969529876,54736106796,7091139954,9603352098,30325783212,1674808152,117448297824,20783843148,23817181980,7939060660,12636690930,3291580736,889669632,2484071184,-1090414995,3527880552,119667396]⟩,⟨[Xgo,Xy,X1k,X9,X1,X5,X6,X4,X8,X1g,X2,X15,Xn,Xu,X8o,X2n,X5i,X15l],[1,qA7,qB4,907427292,474927854,6374582655,qB1,qA1,qB8,qA0,qB9,348654178,1185529880,3943173874,3897094996,74139136,qA8,770142279]⟩,⟨[Xgo,Xy,X1k,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X15,Xn,Xu,Xdp,Xc2,X5i],[7,2057930322,69805981,7323244651,30475508971,5408649134,6874106218,17690040207,976971422,68511507064,16485568483,15347242815,4388804275,-2180829990,5735780550,434365540,1556921856,1449041524]⟩]
private theorem K9:FQ.allOk 17 Cl=true:=by decide +kernel
@[reducible] private noncomputable def Cm:List FQ.C:=[⟨[Xgo,Xy,X5,X7,Xe,X4,Xa,Xk,X2,Xux,Xya,X37,X14,X5g,X6j,X18,X3g5,X4td,X4te],[3,qC9,11805673477,9371949964,10000003000,qC5,qB5,46057223214,qE7,4269769218,4269769218,qD5,-315159505,qC7,4269769218,qD2,qF2,15368552976,15385007566]⟩,⟨[Xgo,X0,X9,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X1o,X1d,Xj,Xdo,Xsh,Xv5,X3n],[2,qE1,qF9,qI7,qI8,1545328324,1964030348,qD3,qA2,qG7,qE4,qK0,6758796600,2488009560,qD7,qE5,1612082130,qD8,1612082130]⟩,⟨[Xgo,X0,X9,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X1o,X1d,Xsi,X7n,X18,Xth,X3n],[3,qD5,qF2,9965829414,qE4,5450184214,2317992486,2946045522,qC5,qB5,qE7,qC4,10138194900,3732014340,2418123195,qC9,qD2,qC7,2418123195]⟩,⟨[Xgo,X0,X9,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X1o,X1d,Xyk,X7n,X9b,Xht,X3n],[2,qE1,qF9,qI7,qI8,1545328324,1964030348,qD3,qA2,qG7,qE4,qK0,6758796600,2488009560,1612082130,qD7,qE5,qD8,1612082130]⟩,⟨[Xgo,X9,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X37,X1d,Xj,Xdo,Xmq,X6v,X1gh,X3n],[3,qF2,9965829414,qE4,5450184214,2317992486,2946045522,qC5,qB5,qE7,qC4,qD5,3732014340,326900331,qD2,555069807,10805447124,qC7,2418123195]⟩]
private theorem Kf:FQ.allOk 18 Cm=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG12863x74tnegr0:Rules53 .g 128 ⟨10000003000,9790651988,-9398112841,1964030348,5712173820,-7676203768,-1489865254,0,222417408,8095409536,139567346,9787358152,-3068930220,2527148601,293990046,9972283,207005932⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have s:=h.q.hL
  have t:=h.q.hX
  have x:=h.pay.pole.1
  have y:=h.q.hi
  have u2:=h.q.hv.1
  have u3:=h.q.hr
  have u4:=h.limit
  have u6:=h.q.he.1
  have u7:=h.q.ha
  have u9:=h.q.he.2
  have v0:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,l,v2,v3⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩;exact FQ.f15 Km 0 ζ m y h.q.hs h.bi h.cz h.pay.pos x un ue ezr erz j l v2 v3;rcases h.zeros60 with ⟨u1,o⟩|⟨u1,o⟩|⟨u1,o,u5,u0⟩|⟨u1,o,u5,u0⟩|⟨u1,o,u5,u0⟩|⟨u1,o,u5,u0⟩|⟨u1,o,u5,u0⟩;exact j0 K2 0 ζ m s t u6 u2 v0 u3 u7 h.bi h.cz ezr erz j l u1 o;exact j0 K2 1 ζ m s t y h.bi h.cz u4 x ut uv rb ez ezr j l o;exact j0 K2 2 ζ m s t u6 y u2 u3 h.bi h.cz u4 x ut erz j l u0;rcases h.zero66 with d|d|d|d;exact FQ.f1 Ym 0 u1 d;exact FQ.f3 Kb 0 o d;rcases h.zero67 with n|n|n|⟨n,u8⟩|n|n|n;exact FQ.f1 Ym 0 u1 n;exact FQ.f3 Kb 0 o n;exact j0 K2 3 ζ m s t u6 y u3 h.bi h.cz u4 x ut erz hz.hw j l n;exact j0 K2 4 ζ m s t y u2 u3 h.bi h.cz u4 x ut erz j l d u8;exact j0 K2 5 ζ m s t y u2 u3 h.bi h.cz x ut erz j l u0 d n;exact j0 K2 6 ζ m s t y u2 u3 h.bi h.cz u4 x ut erz j l d n;exact j0 K2 7 ζ m s t y u2 u3 h.bi h.cz u4 x ut erz j l d n;rcases h.zero67 with n|n|n|⟨n,u8⟩|n|n|n;exact FQ.f1 Ym 0 u1 n;exact FQ.f3 Kb 0 o n;exact j0 K2 8 ζ m s t u6 y u2 u3 h.bi h.cz x ut erz j l d n;exact j0 K2 9 ζ m s t y u2 u3 h.bi h.cz x ut ue erz j l d u8;exact j0 K2 10 ζ m s t y u2 u3 u7 h.bi h.cz x ut erz j l u0 n;exact j0 K2 11 ζ m s t y u2 u3 h.bi h.cz x ut ue erz j l d n;exact j0 K2 12 ζ m s t y u2 u3 h.bi h.cz x ut ue erz j l d n;exact j0 K2 13 ζ m s t u2 u7 h.bi h.cz x re ut ue erz j l u5 u0;rcases h.noGPay with d|⟨d,v1⟩|d;exact FQ.f8 Ke 0 u6 u2 v0 h.b0 h.so az hz.hw j d;exact FQ.f1 Ym 0 u1 d;rcases h.zero67 with n|n|n|⟨n,u8⟩|n|n|n;exact FQ.f1 Ym 0 u1 n;exact FQ.f3 Kb 0 o n;exact j0 K2 14 ζ m s t u6 y u2 u3 h.bi h.cz u4 x ut erz j l n;exact j0 K2 15 ζ m s t y u2 u3 h.bi h.cz u4 x ut ue erz j l u8;exact j0 K3 0 ζ m s t u6 y u2 u3 h.bi h.cz x ut erz j l u0 n;exact j0 K3 1 ζ m s t y u2 u3 h.bi h.cz u4 x ut ue erz j l n;exact j0 K3 2 ζ m s t y u2 u3 h.bi h.cz u4 x ut ue erz j l n;rcases h.zero67 with d|d|d|⟨d,v1⟩|d|d|d;exact FQ.f1 Ym 0 u1 d;exact FQ.f3 Kb 0 o d;exact j0 K2 14 ζ m s t u6 y u2 u3 h.bi h.cz u4 x ut erz j l d;exact j0 K2 15 ζ m s t y u2 u3 h.bi h.cz u4 x ut ue erz j l v1;exact j0 K3 3 ζ m s t u6 y u2 u3 h.bi h.cz x ut erz j l u0 d;exact j0 K3 1 ζ m s t y u2 u3 h.bi h.cz u4 x ut ue erz j l d;exact j0 K3 2 ζ m s t y u2 u3 h.bi h.cz u4 x ut ue erz j l d;rcases h.zeros60 with ⟨u1,o⟩|⟨u1,o⟩|⟨u1,o,u5,u0⟩|⟨u1,o,u5,u0⟩|⟨u1,o,u5,u0⟩|⟨u1,o,u5,u0⟩|⟨u1,o,u5,u0⟩;exact j0 K3 4 ζ m s t u6 u2 v0 u3 u7 h.bi h.cz ezr erz j l u1 o;exact j0 K3 5 ζ m s t y h.bi h.cz u4 x ut uv rb ez ezr j l o;exact j0 K3 6 ζ m s t u6 y u2 u3 h.bi h.cz u4 x ut erz j l u0;exact j0 K3 7 ζ m s t u9 y u2 h.bi h.cz u4 x un ezr erz j l u0;exact j0 K3 8 ζ m s t u2 u7 h.bi h.cz x re ut ue erz j l u5 u0;exact j0 K3 9 ζ m s t u9 y h.bi h.cz u4 x un rb ez ezr j l u0;exact j0 K3 10 ζ m s t u9 y h.bi h.cz u4 x un ez ezr erz j l u0;rcases h.zeros60 with ⟨u1,o⟩|⟨u1,o⟩|⟨u1,o,u5,u0⟩|⟨u1,o,u5,u0⟩|⟨u1,o,u5,u0⟩|⟨u1,o,u5,u0⟩|⟨u1,o,u5,u0⟩;exact j0 K3 11 ζ m s t u6 u2 v0 u3 u7 h.bi h.cz ezr erz j l u1 o;exact j0 K3 12 ζ m s t y h.bi h.cz u4 x ut uv rb ez ezr j l o;exact j0 K3 13 ζ m s t u6 y u2 u3 h.bi h.cz u4 x ut erz j l u0;exact j0 K3 14 ζ m s t u9 y u2 h.bi h.cz u4 x un ezr erz j l u0;exact j0 K3 15 ζ m s t u2 u7 h.bi h.cz x re ut ue erz j l u5 u0;exact j0 Kc 0 ζ m s t u9 y h.bi h.cz u4 x un rb ez ezr j l u0;exact j0 Kc 1 ζ m s t u9 y h.bi h.cz u4 x un ez ezr erz j l u0;exact FQ.f15 Km 1 ζ m s t u9 y h.bi h.cz h.pay.pos x ut ez kz kwz j l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hi
  have s:=h.q.hL
  have t:=h.pay.pole.1
  have x:=h.q.hX
  have y:=h.pay.pos
  have o:=h.q.hv.2
  have u5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have kw72:0≤k+w:=by
   by_cases neg:k-r+w<0
   ·have f72:=cost.2.2 neg
    have aa:=h.q.ha;have ii:=n;have lo:=h.q.hv;have kk:=h.q.hK
    clear * - f72 aa ii lo kk hg gr;omega
   ·clear * - neg gr hg;omega
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,m⟩|⟨j,m⟩|⟨j,m,u0⟩|⟨j,m,u0⟩|⟨j,m⟩;rcases hf with l|l;exact j0 Kc 2 ζ s x n o h.b0 h.so h.cz y t ut cm hg ie kw72 m l;exact q0 K8 0 ζ s x h.q.he.1 n h.q.ha h.b0 h.so h.cz y t ut av cm hg j m l;rcases hf with l|l;exact j0 Kc 3 ζ s x n o h.b0 h.so h.cz y t ut cm hg ie j m l;rcases h.far1 hg more j with d|d;rcases splitGap53 h.q.hp (by decide) 70 with u1|u1;rcases step53 k 57 with u2|u2;rcases step53 r 140 with u3|u3;exact FQ.f8 Ke 1 h.q.hv.1 o h.q.ha h.b0 h.so hg j l u3;exact FQ.f18 Kf 0 ζ s h.q.hv.1 h.b0 h.so h.cz y un ut yn ya cm j m l d u1 u2 u3;exact q0 K8 1 ζ s h.q.he.2 n h.bi h.cz y t un av cm hg j m l d u1 u2;exact q0 K8 2 ζ s h.q.he.1 n h.q.ha h.b0 h.so h.cz y t av cm ie j m l d u1;exact q0 K8 3 ζ s x h.q.he.1 n h.q.ha h.b0 h.so h.cz y t ut av cm j m l d;rcases id hp with l|⟨l,u4⟩|l;exact FQ.f3 Kb 1 j l;exact j0 Kc 4 ζ x n o h.b0 h.so h.cz y t ut cm ie gr her j u0 u4;exact q0 K8 4 ζ s x n o h.bi h.cz t u5 ut av cm ie gr her hw u0 l;exact q0 K8 5 ζ s x n o h.bi h.cz t u5 ut av cm ie gr her hw j u0;exact q0 K8 6 ζ s x n o h.bi h.cz t u5 ut av cm ie gr her hw j m
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.pay.pole.1
  have s:=h.q.hc
  have x:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact FQ.f18 Kf 1 ζ s x l h.q.ha h.b0 h.so h.cz m n ut av hg hs hL hX wax0 wax1 j;exact q0 K8 7 ζ s l h.q.hv.2 h.b0 h.so h.cz m n ut hg ie hs hL hX wax0 wax1 j;rcases nu with j|j;exact FQ.f18 Kf 2 ζ s x l h.q.hv.1 h.q.ha h.b0 h.so h.cz m n av hg hs wax0 wax1 wax2 wax3 j;exact q0 K8 8 ζ s l h.q.hv.2 h.b0 h.so h.cz m n ut hg ie hs wax0 wax1 wax2 wax3 j;rcases nu with j|j;exact FQ.f18 Kf 3 ζ s x l h.q.ha h.b0 h.so h.cz m n ut av hg hs wax0 wax1 wax2 wax3 j;exact q0 K8 9 ζ s l h.q.hv.2 h.b0 h.so h.cz m n ut hg ie hs wax0 wax1 wax2 wax3 j;exact j0 Kc 5 ζ s x l h.q.hr h.q.hs h.bi h.cz m n ut hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact FQ.f18 Kf 4 ζ x l h.q.hv.1 h.q.ha h.b0 h.so h.cz m n av cm hs hL hX lmu g0x0 y j;exact q0 K8 10 ζ x l h.q.hr h.b0 h.so h.cz m n ut cm hk rv lmu xmu g0x0 y j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have s:=h.q.hX
  have t:=h.pay.pole.1
  have x:=h.q.hi
  have o:=h.q.hc
  have d:=h.q.hL
  have u2:=h.q.he.1
  have u3:=h.q.hv.1
  have u6:=h.pay.pos
  have u7:=high.w2
  have u8:=h.q.ha
  have v1:=h.q.he.2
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
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Ke 2 u3 v3 u8 h.b0 h.so hg hw l wax0
   ·exact FQ.f8 Ke 3 u3 v3 u8 h.b0 h.so hg hw l wax0
   ·exact q0 K8 11 ζ o s u3 u8 h.b0 h.so h.cz u6 t av hg ie hw l wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) 57 with j|j;rcases step53 k 69 with n|n;exact FQ.f8 Ke 4 u3 v3 u8 h.b0 h.so hg l wax0 n;rcases step53 i 0 with u1|u1;exact FQ.f9 Y2j 0 v1 u3 u8 h.b0 hg la l wax0 j u1;exact q0 K8 12 ζ o d s v3 u8 h.bi h.cz u6 un ut hg ie l wax0 wax1 n u1;rcases h.highCash64 high with ⟨n,u4⟩|n|⟨n,u4,v0,u9⟩|⟨n,u4,v0,u9⟩;exact q0 K8 13 ζ o d s u2 x h.b0 h.so h.cz u6 av ie l g0x0 wax0 wax1 j n;exact q0 K8 14 ζ o d s u2 x h.bi h.cz u6 t ut ie l g0x0 wax0 wax1 j n;exact q0 K8 15 ζ o d s v1 x h.b0 h.so h.cz u6 t ut hg ie l wax0 wax1 u4;exact FQ.f9 Y2j 1 v1 u3 v3 h.b0 h.so hg hw l wax0 v0
   ·exact q0 K4 0 ζ o u2 x u8 h.b0 h.so h.cz u6 t ut av hg l wax0 wax1 wax2 wax3
   ·rcases step53 r 89 with j|j;exact q0 K4 1 ζ o d u3 u8 h.b0 h.so h.cz u6 t ut hg ie l wax0 wax1 wax2 j;rcases h.vCases with n|⟨n,u4,v0,u9,v4,v6⟩;rcases step53 a 0 with u1|u1;exact q0 K4 2 ζ o d u2 x h.bi h.cz u6 t av l g0x0 wax0 wax1 wax2 j n u1;exact q0 K4 3 ζ o d u2 x h.b0 h.so h.cz u6 t ut hg l wax0 wax1 wax2 n u1;exact q0 K4 4 ζ o d x h.b0 h.so h.cz u6 t hg ie l wax0 wax1 wax2 n u4 v6
   ·rcases h.mains60 high with ⟨j,m⟩|⟨j,m,u5,u0⟩|⟨j,m,u5,u0⟩|⟨j,m,u5,u0,v2⟩|⟨j,m,u5,u0,v2⟩;exact q0 K4 5 ζ o s u2 x h.bi h.cz av ie lm l u7 g0x0 wax0 wax1 wax2 j m;rcases splitGap53 h.q.hp (by decide) 42 with n|n;rcases step53 p 373 with u1|u1;exact FQ.f9 Y2j 2 v1 u3 v3 l g0x0 wax0 m u0 n u1;exact q0 K4 6 ζ o s v1 u3 u8 h.bi h.cz t ut hg lm u7 wax0 wax1 wax2 n u1;rcases h.vCases with u1|⟨u1,v5,v8,v9,y0,v7⟩;exact q0 K4 7 ζ o s u2 x h.bi h.cz t ut l g0x0 wax0 wax1 wax2 m u0 n u1;exact q0 K4 8 ζ o s x h.bi h.cz t ie l g0x0 wax0 wax1 wax2 u0 n u1 v5 v7;rcases h.vCases with n|⟨n,u4,v0,u9,v4,v6⟩;rcases splitGap53 h.q.hp (by decide) 42 with u1|u1;exact FQ.f6 Kj 0 v1 u8 hg lm m n u1;exact q0 K4 9 ζ o s x h.bi h.cz t ut lm l g0x0 wax0 wax1 wax2 m u0 n u1;exact FQ.f6 Kj 1 v1 x u7 u5 n u4;exact q0 K4 10 ζ o s u2 u3 h.bi h.cz t ut ie lm l g0x0 wax0 wax1 wax2 m u0;exact q0 K4 10 ζ o s u2 u3 h.bi h.cz t ut ie lm l g0x0 wax0 wax1 wax2 m u0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,m⟩|⟨j,m,u5,u0⟩|⟨j,m,u5,u0⟩|⟨j,m,u5,u0,v2⟩|⟨j,m,u5,u0,v2⟩;exact q0 K4 11 ζ o d s u2 x h.bi h.cz av ie lm l u7 g0x0 wax0 y7 j m;exact q0 K4 12 ζ o d s x u3 h.bi h.cz t ut lm l u7 g0x0 wax0 y7 m u0;exact q0 K4 13 ζ o d s v1 x h.bi h.cz t ut uv l u7 high.w5 g0x0 wax0 y7 u0;exact q0 K4 14 ζ o d s u2 u3 h.bi h.cz t ut ie lm l g0x0 wax0 y7 m u0;exact q0 K4 14 ζ o d s u2 u3 h.bi h.cz t ut ie lm l g0x0 wax0 y7 m u0
    ·rcases h.mains60 high with ⟨j,m⟩|⟨j,m,u5,u0⟩|⟨j,m,u5,u0⟩|⟨j,m,u5,u0,v2⟩|⟨j,m,u5,u0,v2⟩;exact q0 K4 15 ζ o d s u2 x h.bi h.cz av ie lm l u7 g0x0 wax1 ge8 j m;exact q0 K9 0 ζ o d s x u3 h.bi h.cz t ut lm l u7 g0x0 wax1 ge8 m u0;exact q0 K9 1 ζ o d s v1 x h.bi h.cz t ut uv l u7 high.w5 g0x0 wax1 ge8 u0;exact q0 K9 2 ζ o d s u2 u3 h.bi h.cz t ut ie lm l g0x0 wax1 ge8 m u0;exact q0 K9 2 ζ o d s u2 u3 h.bi h.cz t ut ie lm l g0x0 wax1 ge8 m u0
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with j|⟨j,m⟩|j;exact q0 K9 3 ζ d s u2 x u3 u8 h.b0 h.so h.cz u6 t av l g0x0 g0x1 y j;exact q0 K9 4 ζ s u2 x u3 u8 h.b0 h.so h.cz u6 t av l g0x0 g0x1 y j m;rcases h.mains60 high with ⟨n,u4⟩|⟨n,u4,v0,u9⟩|⟨n,u4,v0,u9⟩|⟨n,u4,v0,u9,v4⟩|⟨n,u4,v0,u9,v4⟩;exact q0 K9 5 ζ d s u2 x h.bi h.cz av ie lm l u7 g0x0 g0x1 y j n u4;exact q0 K9 6 ζ d s x u3 h.bi h.cz t ut lm l u7 g0x0 g0x1 y j u4 u9;rcases h.vCases with u1|⟨u1,v5,v8,v9,y0,v7⟩;exact q0 K9 7 ζ d s x u8 h.bi h.cz t ut lm l g0x0 g0x1 y j u4 u9 u1;exact FQ.f6 Kj 1 v1 x u7 v0 u1 v5;exact q0 K9 8 ζ d s u2 u3 h.bi h.cz t ut ie lm l g0x0 g0x1 y j u4 u9;exact q0 K9 8 ζ d s u2 u3 h.bi h.cz t ut ie lm l g0x0 g0x1 y j u4 u9
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with j|⟨j,m,u5⟩|j;exact q0 K9 9 ζ d s u2 x u8 h.b0 h.so h.cz u6 t ut av l g0x0 g0x1 y j;exact q0 K9 10 ζ u2 x h.b0 h.so h.cz u6 t un av lm u7 g0x0 g0x1 y j m u5;exact q0 K9 11 ζ d s u2 x u3 h.bi h.cz t h.pay.floor ut lm l u7 g0x0 g0x1 y j
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 K9 12 ζ d s u2 x h.b0 h.so h.cz u6 t un av lm l u7 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG12863x74tnegr0

section ProofsLocalPay71PriceProofG12863x66y0r11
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
end ProofsLocalPay71PriceProofG12863x66y0r11

section ProofsLocalPay71PriceProofG12863x125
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
end ProofsLocalPay71PriceProofG12863x125

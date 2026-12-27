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
private def qA0:Int:=4233358294
private def qA1:Int:=3362555961
private def qA2:Int:=1254328923
private def qA3:Int:=3527798412
private def qA4:Int:=2281003449
private def qA5:Int:=1162001808
private def qA6:Int:=548768643
private def qA7:Int:=17611908091
private def qA8:Int:=195988800
private def qA9:Int:=20769434163
private def qB0:Int:=31955690292
private def qB1:Int:=293196741
private def qB2:Int:=-783955402
private def qB3:Int:=5017312698
private def qB4:Int:=13846289442
private def qB5:Int:=-2863343852
private def qB6:Int:=1520668966
private def qB7:Int:=1120851987
private def qB8:Int:=5879664419
private def qB9:Int:=1097537286
private def qC0:Int:=195464494
private def qC1:Int:=774667872
private def qC2:Int:=6923144721
private def qC3:Int:=2508656848
private def qC4:Int:=8466716588
private def qC5:Int:=2508657846
private def qC6:Int:=391977600
private def qC7:Int:=4006328466
private def qC8:Int:=9055700940
private def qC9:Int:=1175932804
private def qD0:Int:=7055596824
private def qD1:Int:=21303793528
private def qD2:Int:=85993630534
private def qD3:Int:=23518646276
private def qD4:Int:=11759328838
private def qD5:Int:=35223816182
private def qD6:Int:=11759325838
private def qD7:Int:=4459516599
private def qD8:Int:=418109641
private def qD9:Int:=182922881
private def qE0:Int:=13484026484
private def qE1:Int:=38962571365
private def qE3:Int:=11210558695
private def qE4:Int:=11759327338
private def qE5:Int:=11759328040
private def qE6:Int:=66545912862
private def qE7:Int:=21950746872
private def qE8:Int:=20121522062
private def qE9:Int:=760334483
private def qF0:Int:=387333936
private def qF1:Int:=108075898484
private def qF2:Int:=195988853
private def qF3:Int:=2241703974
private def qF4:Int:=1335442822
private def qF5:Int:=6791771705
private def qF6:Int:=65329600
private def qF7:Int:=8074737987
private def qF8:Int:=5801267901
private def qF9:Int:=4703728654
private def qG0:Int:=5958059437
private def qG1:Int:=1829228810
private def qG2:Int:=4181096410
private def qG3:Int:=10651896764
private def qG4:Int:=67917670050
private def qG5:Int:=67917717050
private def qG6:Int:=45278446700
private def qG7:Int:=33958858525
private def qG8:Int:=23518657676
private def qG9:Int:=14111194368
private def qH0:Int:=18814934422
private def qH1:Int:=18814926022
private def qH2:Int:=97732247
private def qH3:Int:=13065972
private def qH4:Int:=653296000
private def qH5:Int:=4703720254
private def qH6:Int:=2351865608
private def qH7:Int:=8919033198
private def qH8:Int:=1672437566
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay72PriceProofF12863x182
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[⟨[Xhg,Xss,X27o,X27p,X1j,X1m9],[12,-6,1,10,-6,2]⟩]
private theorem Kd:FQ.allOk 5 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[⟨[X10p,X0,X1,X7,Xe,X3,Xa,X8,Xk,X1r,Xm,X2i,X2e,X4,Xj,X18],[3,qA9,67082247450,8000,8000,300,qA1,qB0,44999955500,22917705550,44999979500,32000,-2863311852,qA4,qB1,qA5]⟩,⟨[X10p,X0,Xp,Xz,Xc,X1,X4a,X3,Xa,X2,X1w,X4i,X87,X2s,X2o],[2,qB4,qB6,qC0,45278456700,14721517300,12607606056,200,qF3,qD1,2670885644,29999997000,2321048941,qC1,45278472700]⟩,⟨[X10p,X0,Xp,Xz,Xc,X1,X3,Xa,X2,Xr,Xl,X87,X2s,X65,Xhc],[2,qB4,qB6,qC0,33227837044,72050625656,200,qF3,qD1,2670885644,12050619656,2321048941,qC1,16000,45278488700]⟩]
private theorem K9:FQ.allOk 15 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[⟨[X10p,X0,Xp,Xz,X9,X5,Xd,Xg,X3,X27,X10,Xm,Xf,X48,Xx,Xf0],[18,124616604978,13686020694,1759180446,464991289483,1650833703670,508621772926,100055303915,1800,9523439002,62782922822,56319259097,753395217864,67112787790,6972010848,qG3]⟩,⟨[X10p,X0,Xp,Xz,X9,X5,Xd,Xg,X1i,X3,X10,Xf,X48,Xx,X2q,Xf0],[27,186924907467,20529031041,2638770669,736812752605,2706455841383,877213927413,5999308470,821374915,2700,150493643330,1244374094820,119716059689,10458016272,4761719501,15977845146]⟩,⟨[X10p,X0,Xp,Xz,X5,Xd,X3,Xs,X8,Xk,Xl,Xm,X48,Xx,X2q,X5o],[1,qC2,qE9,qH2,14420632362,12218771177,100,16812787805,qG3,222196610,9340425225,11430716480,6093043122,qF0,373617329,22417047740]⟩,⟨[X10p,X0,Xp,Xz,X5,Xd,X3,Xs,X2,Xm,Xf,X16,X48,Xx,Xb,X72],[2,qB4,qB6,qC0,17632712854,20701353064,200,11208519870,22194843130,444393220,39229803545,28021331675,4713735664,qC1,891049602,qB7]⟩,⟨[X10p,X0,Xp,Xz,X5,Xd,X3,Xs,X8,Xk,Xl,Xm,X48,Xx,X2q,X2v],[9,62308302489,6843010347,879590223,129785691258,48322059308,900,84063947025,95867070876,136502055930,11208421870,170127591540,15607554553,3486005424,1120851187,3362557161]⟩,⟨[X10p,X0,Xp,Xz,X5,Xd,Xg,X3,X2,Xl,Xf,X48,Xx,Xb,X2z,X73],[2,qB4,qB6,qC0,27952510284,14652731909,6048653155,200,22639236350,6048621155,33625575610,4713735664,qC1,qF4,16812779805,qB7]⟩,⟨[X10p,X0,Xp,Xz,X9,X5,Xd,Xg,X3,Xs,X2,Xf,X48,Xx,Xb,X54],[2,qB4,qB6,qC0,78015277870,72786589764,20701353064,444393220,200,11208519870,22639236350,67251135220,4713735664,qC1,qF4,qB7]⟩,⟨[X10p,X0,Xp,Xz,X9,Xd,Xg,X3,Xs,X8,Xk,Xm,X48,Xx,Xp2,X57],[4,27692578884,3041337932,390928988,27201374626,18985650388,17632752854,400,44834095480,42607587056,10457392212,50507168806,9427471328,1549335744,1120852787,1120851187]⟩,⟨[X10p,X0,Xp,Xz,X9,Xd,Xg,X3,X8,X2,Xm,X16,X48,Xx,X2t,X4m],[22,152309183862,16727358626,2150109434,200045855858,194089324094,18520457607,2200,218265433911,16076294897,232955304953,336255772100,51851092304,8521346592,qA1,8966815896]⟩,⟨[X10p,X0,Xp,Xz,X9,Xd,Xg,X3,Xs,X8,X2,Xm,X16,X48,Xx,X4u],[4,27692578884,3041337932,390928988,23465193336,41402706128,6424224984,400,14944693160,36627755292,5979831764,39298640936,44834111480,9427471328,1549335744,373617329]⟩,⟨[X10p,X0,Xp,Xz,X9,X5,Xd,Xg,X3,Xs,X2,Xf,X48,Xx,Xb,X59],[8,55385157768,6082675864,781857976,87890714080,81920654816,82805412256,91445731840,800,14944693160,90556945400,119557609280,18854942656,3098671488,5341771288,373617329]⟩,⟨[X10p,X0,Xp,Xz,X9,Xd,Xg,X3,X8,X2,Xm,X16,X48,Xx,X2y,X4m],[20,138462894420,15206689660,1954644940,152819612935,207013530640,32121124920,2000,183138776460,29899158820,196493204680,336255756100,47137356640,7746678720,qA1,7845963909]⟩,⟨[X10p,X0,Xp,Xz,X9,Xd,Xg,X3,Xs,X2,Xf,X16,X48,Xx,Xb,X59],[8,55385157768,6082675864,781857976,46930386672,82805412256,91445731840,800,14944693160,90556945400,78597281872,40960327408,18854942656,3098671488,5341771288,373617329]⟩,⟨[Xml,Xy,X1k,Xc,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X37,X1o,X87,Xt7,Xl7],[3,qA4,qB1,qG4,qF1,qD2,8000,8000,300,qA1,qB0,qC7,qA9,111741228019,20461002674,qA5,qG5]⟩,⟨[Xml,Xy,X1k,Xc,X1,X7,Xe,X4,Xa,X2,Xr,X37,Xh,X46,Xbr,Xmo,X161],[3,qA4,qB1,110087789615,175993615534,8000,8000,300,qA1,qB0,qC7,qA9,qD2,24094206081,43823510969,715835963,qA5]⟩,⟨[Xml,X0,X1,Xd,X7,Xe,X4,Xa,X2,Xr,Xh,Xv,X1v,X7n,X9b,Xuq,Xg8],[3,qA9,175993615534,85993583534,8000,8000,300,qA1,qB0,qC7,47000,qB5,44863640244,qA4,qB1,qA5,qG5]⟩]
private theorem K0:FQ.allOk 16 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[⟨[Xml,X0,X1,Xg,X6k,X4,Xa,X8,X2,X1r,Xv,X1v,Xmp,Xt6,X1fg,Xi],[3,qA9,22082314950,43000,4000,300,qA1,31955670792,19500,qG4,qB5,44863640244,qA4,qB1,qA5,89999991000]⟩,⟨[Xml,X0,X1,X7,Xe,X4,Xa,X8,Xh,Xv,X1v,Xmp,Xt6,X1fg,X1j,Xo,X9y],[3,qA9,90000032000,8000,8000,300,qA1,qB0,47000,qB5,44863640244,qA4,qB1,qA5,89999912000,67917709050,qG5]⟩,⟨[Xml,X0,Xy,X1k,Xc,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X1v,Xa5,X163,X1x5],[3,qA9,qA4,qB1,qG4,175993615534,qD2,8000,8000,300,qA1,qB0,qC7,44863640244,-715835963,qA5,qG5]⟩]
private theorem Ka:FQ.allOk 16 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[⟨[Xml,Xy,X1k,Xc,X1,Xd,X7,Xe,X4,Xa,X8,Xk,Xq,X37,X1o,Xt7,X2g,Xfq],[5,3801672415,488661235,113196116750,96818005910,24019943724,17997154468,17997154468,500,5604259935,53259483820,48778088462,53991423404,34615723605,114246815493,1936669680,23210489410,53991423404]⟩,⟨[Xml,Xy,X1k,Xc,X1,X12,X7,Xe,X4,Xa,X8,Xk,Xq,X37,X1o,X87,Xt7,Xfq],[2,qB6,qC0,qG6,32832903180,3389896580,qC8,qC8,200,qF3,qD1,26053098020,23777190240,qB4,38271369586,2321048941,qC1,27167086820]⟩,⟨[Xml,X0,Xc,X1,X7,Xe,X4,Xa,X2,Xr,X1o,Xh,Xv,Xj,Xdo,Xtx,X162,X3m],[3,qA9,153911300584,qF1,8000,8000,300,qA1,qB0,qC7,90971793856,qD2,qB5,qA4,qB1,qG7,qA5,qG7]⟩,⟨[Xml,X0,Xc,X1,X7,Xe,X4,Xa,X2,Xr,X1o,Xh,Xv,Xty,X7n,X18,Xg1,X3m],[3,qA9,153911300584,qF1,8000,8000,300,qA1,qB0,qC7,90971793856,qD2,qB5,qG7,qA4,qB1,qA5,qG7]⟩,⟨[Xml,X0,Xc,X7,Xe,X4,Xa,X2,Xr,X1o,Xh,Xv,Xxm,X7n,X9b,Xuq,X3m,X1td],[3,qA9,261987199068,8000,8000,300,qA1,qB0,qC7,307123590824,qD2,qB5,87996807767,qA4,qB1,qA5,87996807767,qF1]⟩,⟨[Xml,Xc,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X37,Xv,Xt8,Xpa,X6v,Xr9,X3m,X125],[3,qG4,qF1,qD2,8000,8000,300,qA1,qB0,qC7,qA9,qB5,qA4,qB1,9442630839,qA5,qG7,25574649295]⟩,⟨[Xml,Xc,X1,X7,Xe,X4,Xa,X8,X2,X1r,Xv,X3o,Xpa,X6v,Xr9,X4j,X76,X1s],[3,44999932500,67082247450,8000,8000,300,qA1,9455704542,22499985750,22917737550,qB5,44999979500,qB1,9442630839,qA5,qA4,6103205781,-20769434163]⟩,⟨[Xml,X1,Xg,X6k,X4,Xa,X8,X2,X1r,Xv,Xpa,Xr9,X4j,X76,X8o,X2n,Xi],[3,22082314950,43000,4000,300,qA1,31955670792,19500,qG4,qB5,qB1,qA5,qA4,6103205781,-2519486118,qC2,89999991000]⟩,⟨[Xml,X1,X7,Xe,X4,Xa,X8,Xh,Xv,Xpa,Xr9,X4j,X76,X8o,X2n,X1j,Xo,X9y],[3,90000032000,8000,8000,300,qA1,qB0,47000,qB5,qB1,qA5,qA4,6103205781,-2519486118,qC2,89999912000,67917709050,qG5]⟩,⟨[Xml,Xc,X1,X7,Xe,X4,Xa,X8,X2,X1r,X37,Xv,X3o,Xpa,Xr9,X4j,X76,Xc2],[3,44999932500,67082247450,8000,8000,300,qA1,9455704542,22499985750,22917737550,11326803324,qB5,44999979500,qB1,qA5,qA4,6103205781,9442630839]⟩,⟨[Xml,X0,X1k,Xc,X5,X12,X7,X4,Xa,X8,Xq,X1o,X39,X7k,Xn,X4t,Xj,X9q],[3,qA9,qB1,45417667800,22639254350,69617050,45000004500,300,qA1,qB0,22639236350,45554071056,22500002250,22291127100,-45208855650,10534161162,qA4,qA5]⟩,⟨[Xml,X0,Xy,X1k,Xc,X1,X12,X7,X4,Xa,X2,Xq,X1o,X39,Xn,Xa5,X163,Xi],[3,qA9,qA4,qB1,54334118640,35665803360,25831635998,27167102820,300,qA1,qB0,qF4,36637620216,13583551410,-40750630230,6075935742,qA5,34330342538]⟩,⟨[Xml,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X1o,X39,Xn,Xnh,Xj,Xdo,Xg1],[1,qC2,20944275060,14721503300,6222798760,2832902180,100,qB7,qG3,13026549010,11888595120,12212540072,1694948290,-13583543410,2025311914,qE9,qH2,qF0]⟩,⟨[Xml,X0,Xy,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X1o,X39,Xn,X7b,X18,X5i],[1,qC2,qE9,20944275060,14721503300,6222798760,2832902180,100,qB7,qG3,13026549010,11888595120,12212540072,1694948290,-13583543410,2025311914,qH2,qF0]⟩,⟨[Xml,X0,X1k,Xc,X5,Xd,X4,X1g,Xq,X15,Xn,Xu,X1v,X4g,Xj,X5g,Xb4],[27,186924907467,2638770669,162255059694,647438948112,819251918486,2700,14285158503,150493643330,354829586523,1008169500472,121923326324,1000793417048,-194791328133,20529031041,10458016272,15977845146]⟩,⟨[Xml,X0,X1k,X5,Xd,X4,X2,Xh,Xn,X1v,X4g,Xj,X5g,Xb,X5p,X3u,X164],[1,qC2,qH2,333922794090,182808839290,100,11319618175,113196226750,113196205750,241346958248,-45517094021,qE9,qF0,667721411,67917725050,4527848070,7934844153]⟩]
private theorem K1:FQ.allOk 17 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[⟨[Xml,X0,X1k,X5,X12,X4,X2,X15,Xu,X1v,X4g,Xj,X5g,Xb,X5p,Xpb,Xzy],[14,96924026094,1368251458,16077535000,198063013700,1400,158474654450,15835380100,71380154900,146022134072,-58824815569,10644682762,5422675104,9348099754,150556873400,15691927818,221936916300]⟩,⟨[Xml,X0,X1k,Xc,X12,X4,X2,Xn,X1v,X4g,Xj,X5g,Xb,X5p,X3u,Xi,Xny],[16,110770315536,1563715952,258833793232,117294176932,1600,181113890800,24070872212,287414492392,-22759721735,12165351728,6197342976,10683542576,51696890184,8966815896,428303061816,282905001444]⟩,⟨[Xml,X0,X1k,Xc,Xd,X4,X8,Xn,Xu,X1v,X4g,Xj,X5g,X3u,X1j,X75,Xo],[2,qB4,qC0,qG6,17113305514,200,qD1,14796567420,30037528060,59502228336,-11685746512,qB6,qC1,qB7,-77263423754,3588047550,45278472700]⟩,⟨[Xml,X0,X1k,Xc,X12,X4,X2,X15,Xn,X1v,X4g,Xj,X5g,Xb,X34,X6b,Xi],[2,qB4,qC0,95270566791,222196610,200,22639236350,26227283900,67251135220,59502228336,-11685746512,qB6,qC1,qF4,10461774837,qB7,92878808577]⟩,⟨[Xml,X0,X1k,X5,Xd,X4,X2,Xh,X15,Xn,X1v,X4g,Xj,X5g,Xb,X55,X56],[1,qC2,qH2,48046191972,16251182947,100,11319618175,61795006025,28169433415,78681843700,59640500488,-11447133191,qE9,qF0,667721411,11430716480,qB7]⟩,⟨[Xml,X0,X1k,Xc,X5,X4,X2,Xh,X15,Xn,X1v,X4g,Xj,X5g,Xb,X55,X56],[1,qC2,qH2,16251182947,48046191972,100,11319618175,78046188972,28169433415,78681843700,59640500488,-11447133191,qE9,qF0,667721411,11430716480,qB7]⟩,⟨[Xml,X0,Xy,X1k,Xc,X5,X12,X4,X1g,X2,Xq,Xh,X15,Xu,X1v,X70,Xqq],[3,qA9,qA4,qB1,123850631970,134386550110,9085507976,300,qA1,qB0,qF4,61648316160,2352798279,40350695532,35452447128,7440951885,qA5]⟩,⟨[Xml,X0,Xy,X1k,Xc,X5,X12,X4,X1g,X2,Xq,Xh,X15,Xu,X1v,X161,Xa6],[3,qA9,qA4,qB1,123850631970,134386550110,9085507976,300,qA1,qB0,qF4,61648316160,2352798279,40350695532,35452447128,qA5,7440951885]⟩,⟨[Xml,Xy,X1k,Xc,X1,X7,X4,Xa,X8,Xk,Xq,X15,X39,Xn,Xu,X7r,X1s,X3p],[21,15967024143,2052377187,445546270612,428285530836,20043518964,2100,23537891727,223689832044,69588572250,181670845200,19855660256,10021759482,-132125623914,102060513468,-175014446285,-145386039141,8134012656]⟩,⟨[Xml,Xy,X1k,Xc,X1,X7,X4,Xa,X8,Xk,Xq,X15,X39,Xn,Xu,X8o,X2n,X3p],[21,15967024143,2052377187,445546270612,428285530836,20043518964,2100,23537891727,223689832044,69588572250,181670845200,19855660256,10021759482,-132125623914,102060513468,-126552433238,48462013047,8134012656]⟩,⟨[Xml,Xy,X1k,Xc,X1,X7,X4,Xa,X8,Xk,Xq,X15,X39,Xn,Xu,Xdp,Xc2,X3p],[21,15967024143,2052377187,445546270612,428285530836,20043518964,2100,23537891727,223689832044,69588572250,181670845200,19855660256,10021759482,-132125623914,102060513468,29628407144,145386039141,8134012656]⟩]
private theorem K5:FQ.allOk 17 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[⟨[Xml,X0,Xc,X1,X12,X7,Xe,X4,Xa,X8,Xk,Xq,X1o,Xv,Xj,Xdo,Xsh,X162,X3n],[2,qB4,qG6,32832903180,3389896580,qC8,qC8,200,qF3,qD1,26053098020,23777190240,24425080144,16202495312,qB6,qC0,qF5,qC1,qF5]⟩,⟨[Xml,X0,Xc,X1,X12,X7,Xe,X4,Xa,X8,Xk,Xq,X1o,Xv,Xsi,X7n,X18,Xg1,X3n],[2,qB4,qG6,32832903180,3389896580,qC8,qC8,200,qF3,qD1,26053098020,23777190240,24425080144,16202495312,qF5,qB6,qC0,qC1,qF5]⟩,⟨[Xml,X0,Xc,X1,X12,X7,Xe,X4,Xa,X8,Xk,Xq,X1o,Xv,Xyk,X7n,X9b,Xuq,X3n],[2,qB4,qG6,32832903180,3389896580,qC8,qC8,200,qF3,qD1,26053098020,23777190240,24425080144,16202495312,qF5,qB6,qC0,qC1,qF5]⟩,⟨[Xml,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X1r,X37,X1d,X3o,Xmq,Xot,X6v,X1np,X3n],[1,20589450320,16771276330,477226642,477226642,100,qB7,qG3,12947373600,11178945640,2049773030,qC2,3249091238,1957889920,qE9,qH2,14326489253,qF0,2794736410]⟩]
private theorem K7:FQ.allOk 18 C6=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x182:Rules53 .f 128 ⟨30000003000,30000003000,-29999997000,954453284,21684791066,-22639228350,954445284,0,6923144721,5000,1120851987,10651896764,-14954546748,100,760334483,97732247,387333936⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hc
  have m:=h.q.hL
  have n:=h.q.hX
  have s:=h.q.hv.2
  have x:=h.q.he.1
  have y:=h.q.hr
  have u1:=h.limit
  have u2:=h.q.hv.1
  have u3:=h.pay.pole.1
  have u4:=hz.hw
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact FQ.f15 K9 0 ζ l h.q.hi h.b0 h.so h.cz h.pay.pos u3 un ue ezr kwz t0 l0 x0 y0
  ·rcases h.noGPay with o|⟨o,u6⟩|o;exact FQ.f8 Ye 0 x u2 s h.b0 h.so az u4 t0 o;exact q0 K0 0 ζ l m n x u2 s y h.cz h.pay.floor av ezr erz t0 y0 u6;rcases h.zeros60 with ⟨t,d⟩|⟨t,d⟩|⟨t,d,u5,u0⟩|⟨t,d,u5,u0⟩|⟨t,d,u5,u0⟩|⟨t,d,u5,u0⟩|⟨t,d,u5,u0⟩;exact q0 K0 1 ζ l m n x u2 s y h.q.ha h.cz av erz t0 y0 o d;exact q0 K0 2 ζ l m n u2 s h.cz u1 u3 un ez ezr t0 y0 o d;exact q0 K0 3 ζ l m n u2 s h.cz u1 ut ezr erz u4 t0 y0 t u0;exact q0 K0 4 ζ l m n u2 s h.cz u1 u3 un ez ezr t0 y0 o u0;exact q0 K0 5 ζ l m n u2 s y h.cz ut ez erz t0 y0 t u5 u0;rcases h.zero67 with j|j|j|⟨j,u7⟩|j|j|j;exact FQ.f1 Y12 0 t j;exact FQ.f3 Y1 0 d j;exact q0 K0 6 ζ l m n x u2 s y h.cz u1 ut erz t0 y0 t j;exact q0 K0 7 ζ l m n x s y h.cz u1 u3 un ezr t0 y0 j u7;exact q0 K0 8 ζ l m n x s y h.cz u3 ut ezr u4 t0 y0 u0 j;exact q0 K0 9 ζ l m n x s y h.cz u1 u3 ut ezr u4 t0 y0 j;exact q0 K0 10 ζ l m n x u2 s y h.cz u1 ut erz t0 y0 t j;rcases h.zero67 with j|j|j|⟨j,u7⟩|j|j|j;exact FQ.f1 Y12 0 t j;exact FQ.f3 Y1 0 d j;exact q0 K0 6 ζ l m n x u2 s y h.cz u1 ut erz t0 y0 t j;exact q0 K0 7 ζ l m n x s y h.cz u1 u3 un ezr t0 y0 j u7;exact q0 K0 11 ζ l m n x s y h.cz u3 ut ezr u4 t0 y0 u0 j;exact q0 K0 9 ζ l m n x s y h.cz u1 u3 ut ezr u4 t0 y0 j;exact q0 K0 12 ζ l m n x s y h.cz u1 ut erz u4 t0 y0 t j
  ·have tf:4*(k-r+w)≤ -128:=by clear ζ;omega
   rcases h.neg hz with o|⟨o,u6⟩;exact FQ.f15 K9 1 ζ l m n h.q.he.2 h.q.hi h.q.hK h.cz h.pay.pos ut uk kz tf y0 o;exact FQ.f15 K9 2 ζ l m n h.q.he.2 h.q.hi h.cz h.pay.pos ut uv ez tf y0 o u6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have s:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,l⟩|⟨m,l⟩;rcases hf with t|t;rcases more (by clear ζ;omega) with j|j;exact w0 K1 0 ζ h.q.hL h.q.hX n h.q.hi h.q.hv.2 h.b0 h.so h.cz s h.pay.pole.1 un av cm hg l t j;exact q0 K0 13 ζ h.q.hL h.q.hX n h.q.hi h.q.hv.2 h.b0 h.so h.cz s ut uv cm hg m l j;rcases more (by clear ζ;omega) with j|j;exact w0 K1 1 ζ h.q.hL h.q.hX n h.q.hi h.q.ha h.b0 h.so h.cz s h.pay.pole.1 un av cm hg m l j;exact q0 K0 13 ζ h.q.hL h.q.hX n h.q.hi h.q.hv.2 h.b0 h.so h.cz s ut uv cm hg m l j;exact q0 K0 14 ζ h.q.hL h.q.hX n h.q.hi h.b0 h.so h.cz s ut uv cm ie gr her m l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.pay.pos
  have n:=h.q.hi
  have s:=h.q.he.2
  have x:=h.pay.pole.1
  have o:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact FQ.f18 K7 0 ζ o s n h.q.ha h.b0 h.so h.cz m x un av hg hk hL hX wax0 wax1 j;exact w0 K1 2 ζ o s n h.b0 h.so h.cz m ut uv hg ie hk hL hX wax0 wax1 j
   ·rcases nu with j|j;exact FQ.f18 K7 1 ζ o s n h.q.ha h.b0 h.so h.cz m x un av hg hk wax0 wax1 wax2 wax3 j;exact w0 K1 3 ζ o s n h.b0 h.so h.cz m ut uv hg ie hk wax0 wax1 wax2 wax3 j
   ·rcases nu with j|j;exact FQ.f18 K7 2 ζ o s n h.q.ha h.b0 h.so h.cz m x un av hg hk wax0 wax1 wax2 wax3 j;rcases splitGap53 h.q.hp (by decide) 31 with l|l;exact w0 K1 4 ζ o s h.b0 h.so h.cz m ut uv hg ie hk wax0 wax1 wax2 wax3 j l;exact q0 K0 15 ζ o n h.q.hv.2 h.b0 h.so h.cz m ut uv ie hk g0x0 wax1 wax2 wax3 l
   ·rcases h.vCases with j|⟨j,u6,u7,u8,u9,u4⟩
    ·exact q0 Ka 0 ζ o n h.q.hr h.q.hs h.cz m x ut ue hk g0x0 wax0 wax1 wax2 j
    ·have vr:=hv j
     rcases splitGap53 h.q.hp (by decide) 0 with l|l;exact FQ.f2 Y23 0 s vr l;exact q0 Ka 1 ζ o n h.b0 h.so h.cz m x ie hk g0x0 wax0 wax1 wax2 j u4 l
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j
   ·exact FQ.f18 K7 3 ζ s n h.b0 h.so h.cz m x un av ue cm hs rv lmu xmu g0x0 y j
   ·rcases nearDiv53 nuq with l|⟨l,u1⟩
    ·exact w0 K1 5 ζ s n h.q.hv.2 h.b0 h.so h.cz m ut uv cm hk lmu xmu g0x0 y j l
    ·rcases h.bucket hg with d|⟨d,u0⟩|⟨d,u0⟩|⟨d,u0⟩
     ·exact FQ.f1 Y12 1 g0x0 d
     ·exact w0 K1 6 ζ s n h.b0 h.so h.cz m x ut ue hk rv xmu g0x0 y l u1 u0
     ·rcases h.vCases with u2|⟨u2,v0,v1,v2,v3,u5⟩
      ·exact w0 K1 7 ζ n h.q.hr h.q.hs h.cz m x ut ue hk xmu y l u1 d u0 u2
      ·have vr:=hv u2
       rcases splitGap53 h.q.hp (by decide) 0 with u3|u3;exact FQ.f2 Y23 0 s vr u3;exact w0 K1 8 ζ n h.b0 h.so h.cz m x ie hk xmu y l u1 d u0 u2 u5 u3
     ·exact w0 K1 9 ζ s n h.b0 h.so h.cz m x ut ue cm hk rv xmu y l u1 u0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.hX
  have m:=h.q.he.2
  have s:=h.q.hc
  have o:=h.q.hv.1
  have u0:=h.q.ha
  have u2:=high.w2
  have u3:=h.pay.pos
  have u4:=h.q.hL
  have u5:=h.q.hi
  have u6:=h.q.hv.2
  have u7:=h.pay.pole.1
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
   ·exact FQ.f8 Ye 1 o u6 u0 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Ye 2 o u6 u0 h.b0 h.so hg hw j wax0
   ·exact w0 K1 10 ζ s l m o u0 h.b0 h.cz u3 u7 av hg la hw j wax0 wax1 wax2
   ·rcases step53 r 116 with n|n;rcases h.vCases with t|⟨t,u8,v2,v1,v3,v4⟩;exact w0 K1 11 ζ s u4 l m u5 u0 h.b0 h.cz u3 ut av hg la j wax0 wax1 t;exact FQ.f5 Kd 0 hg j wax0 n u8 v1;exact q0 Ka 2 ζ s u4 l m u5 u6 h.b0 h.so h.cz u3 ut uv g0x0 wax0 wax1 n
   ·exact w0 K1 12 ζ s m u5 h.b0 h.so h.cz u3 u7 un av hg la j wax0 wax1 wax2 wax3
   ·exact w0 K1 13 ζ s u4 m u5 h.b0 h.so h.cz u3 u7 un av hg la j wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨n,d⟩|⟨n,d,u1,x⟩|⟨n,d,u1,x⟩|⟨n,d,u1,x,v5⟩|⟨n,d,u1,x,v5⟩;exact w0 K1 14 ζ s l m o u6 h.cz v6 av lm j u2 g0x0 wax0 wax1 wax2 d;rcases step53 p 373 with t|t;exact w0 K1 15 ζ s l o u6 h.cz ut ie j g0x0 wax0 wax1 wax2 n u1 x t;rcases h.vCases with u9|⟨u9,v7,v9,y0,y1,v8⟩;rcases step53 k 106 with v0|v0;exact w0 K5 0 ζ s l o u0 h.cz ut lm u2 g0x0 wax0 wax1 wax2 n u1 t v0;exact w0 K5 1 ζ s l m u0 h.cz ut j g0x0 wax0 wax1 wax2 n u1 x u9 v0;exact w0 K5 2 ζ s l m u6 h.cz u7 j u2 g0x0 wax0 wax1 wax2 x u9 v7 v8;rcases h.vCases with t|⟨t,u8,v2,v1,v3,v4⟩;exact w0 K5 3 ζ s l m u0 h.cz ut lm j g0x0 wax0 wax1 wax2 n d x t;exact FQ.f6 Yo 0 m u5 u2 u1 t u8;exact w0 K5 4 ζ s l o u6 h.cz ut ie lm j g0x0 wax0 wax1 wax2 n d x;exact w0 K5 5 ζ s l m o h.cz ut ie lm j g0x0 wax0 wax1 wax2 n d x
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact w0 K5 6 ζ s u4 l m o u0 h.cz v6 ut av ie lm u2 g0x0 wax0 y7
    ·exact w0 K5 7 ζ s u4 l m o u0 h.cz v6 ut av ie lm u2 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w0 K5 8 ζ u4 l m u5 h.b0 h.cz u3 u7 un av lm la j u2 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w0 K5 9 ζ u4 l m u5 h.b0 h.cz u3 u7 un av lm la j u2 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w0 K5 10 ζ u4 l m u5 h.b0 h.cz u3 u7 un av lm la j u2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x182

section ProofsLocalPay71PriceProofF12863x170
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
end ProofsLocalPay71PriceProofF12863x170

section ProofsLocalPay71ScoreCaseF128x60x445gen71s0r1
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cg:List FQ.C:=[⟨[X25,Xho,Xtf],[2,1,1]⟩,⟨[Xhg,X1k2,X1k3],[1,1,1]⟩]
private theorem Kb:FQ.allOk 2 Cg=true:=by decide +kernel
@[reducible] private noncomputable def Ch:List FQ.C:=[⟨[X1,X1y,X5,X1f,X3k,X8y,Xnl,Xqa,Xou,X12j],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X8y,Xnl,Xqa,Xou,X12k],[14,6,1,2,2,1,2,5,-1,1]⟩]
private theorem Kc:FQ.allOk 9 Ch=true:=by decide +kernel
@[reducible] private noncomputable def Ci:List FQ.C:=[⟨[X1a6,X0,X1,X6k,X7,X8,Xk,X19,X1r,Xm,Xf,X2e,X3,X4],[1,qC9,1300,80,qD7,10,3344874790,qD8,1500,2508655428,4233357814,-3083557010,qD9,qF6]⟩]
private theorem Ke:FQ.allOk 13 Ci=true:=by decide +kernel
@[reducible] private noncomputable def Cj:List FQ.C:=[⟨[X1a6,X0,Xv0,Xc,X1,X7,Xe,X8,Xga,X14m,X18s,Xi,Xuw,Xo,X5h],[3,qA3,qA6,8466715388,8400,qA7,qA0,30,39197916,587966559,qA8,qD3,qD4,qB3,qA2]⟩,⟨[X1a6,X0,Xv0,X4a,X7,X8,Xa,Xga,X2i,X14m,X18s,Xi,Xuw,Xo,X2h],[1,qC9,qD9,qA0,qD7,10,qD8,qH3,2800,qF2,qF6,qE0,2508654048,qC3,4233360694]⟩,⟨[X1a6,X0,Xv0,X1,X7,X8,Xa,Xga,X2i,X14m,X18s,Xi,Xuw,Xo,X4b],[1,qC9,qD9,4233360694,qD7,10,qD8,qH3,400,qF2,qF6,qE0,6742014742,qC3,qA0]⟩,⟨[X1a6,X0,Xv0,Xc,X5,X7,Xe,X8,Xa,Xga,Xl,X14m,X18s,Xo,X92],[1,qC9,qD9,862353123,5879665419,7830524170,3371007571,10,qD8,qH3,5879661619,qF2,qF6,qC3,qB8]⟩,⟨[X1a6,X0,Xv0,Xc,X1,X7,X8,X1w,Xga,X14m,X18s,Xi,Xuw,X41,Xjq],[1,qC9,qD9,4233357894,2800,qD7,10,qA0,qH3,qF2,qF6,qE0,qC3,1724701446,qD8]⟩,⟨[X1a6,X0,Xv0,X1,X7,X8,Xa,Xga,X14m,X18s,X1j,Xel,Xo,X3z,X2o],[1,qC9,qD9,4233361094,qD7,10,qD8,qH3,qF2,qF6,qE0,3371007571,qC3,6742014742,qB8]⟩,⟨[X1a6,X0,Xv0,X9,X1,X7,X8,Xa,Xga,X14m,X18s,X1j,Xo,X65,X1sq],[1,qC9,qD9,400,4233361094,qD7,10,qD8,qH3,qF2,qF6,qE0,qC3,qA0,6742015142]⟩]
private theorem K6:FQ.allOk 14 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[⟨[X1a6,X0,Xv0,Xc,X1,X7,Xe,X8,Xa,Xga,X14m,X18s,Xi,Xo,Xqz,X7v],[6,qD0,qB9,40452088452,16800,qD5,qC4,60,qC5,5958060251,7055597537,qC6,47037292552,15051941088,47037315352,qG8]⟩,⟨[Xl3,X0,X23,X1,Xd,X7,Xe,X3,X19,Xr,X9b,X7p,Xh,Xu5,X1g0,X1tb],[6,qD0,qB9,13484026280,22891472788,qD5,qC4,60,qC5,10034625396,30966235629,30887839378,qG9,7055597537,qC6,qG8]⟩,⟨[Xl3,X0,X23,Xc,X1,X7,Xe,X3,X19,Xr,X9b,X7p,Xh,Xu5,X1g0,X1tb],[6,qD0,qB9,22891472788,13484026280,qD5,qC4,60,qC5,10034625396,30966235629,30887839378,37002667156,7055597537,qC6,qG8]⟩,⟨[Xl3,X23,Xc,X1,X7,Xe,X3,X19,Xr,Xbt,X9b,Xh,Xxr,X1ay,Xmo,X1yz],[6,qB9,8466694262,37002683956,qD5,qC4,60,qC5,10034625396,qD0,391980416,37002667156,9093879150,14424778526,391977701,qC6]⟩,⟨[Xl3,X0,X1,X7,Xe,X3,X17,X19,Xr,Xh,Xv,X7e,X14n,Xv1,Xg8,X1z0],[3,qA3,qH0,qA7,qA0,30,313592444,qA2,qH5,qH1,qB2,qF7,qA6,qA8,qD4,qF8]⟩,⟨[Xl3,X0,X1,X7,Xe,X3,X17,X19,Xr,Xh,Xv,X7e,X14n,Xv1,X2nb,X2nc],[3,qA3,qH0,qA7,qA0,30,313592444,qA2,qH5,qH1,qB2,qF7,qA6,qA8,qD4,qF8]⟩,⟨[Xl3,X0,X1,X7,Xe,X3,X17,X19,Xr,Xh,Xv,X7e,X14n,Xv1,X2nd,X2ne],[3,qA3,qH0,qA7,qA0,30,313592444,qA2,qH5,qH1,qB2,qF7,qA6,qA8,qD4,qF8]⟩,⟨[Xl3,X0,X1,X7,Xe,X3,X17,X19,Xr,Xh,Xv,X7e,X14n,Xv1,Xzz,X2ah],[3,qA3,qH0,qA7,qA0,30,313592444,qA2,qH5,qH1,qB2,qF7,qA6,qA8,qD4,qF8]⟩,⟨[Xl3,X0,X1,X7,Xe,X3,X17,X19,Xr,Xh,Xv,X7e,X14n,Xv1,X4o3,X4o4],[3,qA3,qH0,qA7,qA0,30,313592444,qA2,qH5,qH1,qB2,qF7,qA6,qA8,qD4,qF8]⟩,⟨[Xl3,X0,X1,X7,Xe,X3,X19,X1w,X30,X9b,Xh,Xv,X3o,X7e,X1z1,X2nf],[3,qA3,5566097178,16932476129,3553926332,30,qA2,2038295886,1489508406,585,7055597184,-104523440,9590388470,qF7,qA6,qA8]⟩]
private theorem K4:FQ.allOk 15 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[⟨[X1a6,X0,Xv0,X1,X7,X8,X2kg,X1e,Xk,X19,X22z,Xga,Xm,Xf,X2n9,X2na],[2,qH6,365845762,4800,qH7,20,400,3000,6689744660,836219282,400,103,5017309896,qC4,365845865,130659200]⟩,⟨[X1a6,X0,Xv0,X1,X7,X8,Xa,X1ow,Xga,X14m,X18s,Xi,Xuw,Xo,Xd0,X1ty,X32],[1,qC9,qD9,4233361094,qD7,10,qD8,qA0,qH3,qF2,qF6,qE0,10975373436,qC3,qA0,qA0,4233358694]⟩,⟨[Xl3,X0,X23,Xc,X1,X7,Xe,X3,Xk,X19,X10,X9b,X7p,Xh,X1g0,Xvv,X1ob],[5,5879664020,914614405,5487669082,3919772060,32489001019,10191418024,50,19860199976,2090548205,9407462602,7382248274,13196582679,17246997722,326648000,3919777060,9407462602]⟩,⟨[Xl3,X0,X23,X1,X1i,X7,Xe,X3,Xk,X19,X10,X9b,X7p,Xh,Xu5,X1g0,X1ob],[5,5879664020,914614405,13802,18802,33272956431,10975373436,50,26915742278,2090548205,11759310036,5226370891,10060761031,11759328640,979944265,326648000,qD4]⟩,⟨[Xl3,X0,Xd,X7,Xe,X3,Xk,X19,Xr,X9b,X7p,Xh,Xv,Xws,X1tc,X2ng,Xiu],[3,qA3,4703723254,qA7,qA0,30,6742013140,qA2,qD6,7604367270,15443919689,7055597184,qB2,qA6,5330895776,qA8,qB8]⟩,⟨[Xl3,X0,X1,Xd,X7,Xe,X3,X19,Xr,X9b,X7p,Xh,Xv,X1z2,X14n,Xfh,Xiu],[3,qA3,6742013140,11445736394,qA7,qA0,30,qA2,qB3,4390150537,15443919689,7055597184,qB2,qB8,qA6,qA8,qB8]⟩,⟨[Xl3,X0,Xc,Xd,X7,Xe,X3,X17,X19,X9b,X7p,Xv,Xws,X12q,Xv1,Xiu,X1td],[3,qA3,qF9,qD3,qA7,qA0,30,qB3,qA2,qG0,qE1,qB2,qA6,qE3,qA8,qE4,qD6]⟩,⟨[Xl3,X0,Xc,Xd,X7,Xe,X3,X17,X19,X7p,Xv,Xws,X12q,Xv1,Xiu,X1z3,X2nh],[3,qA3,qF9,qD3,qA7,qA0,30,qB3,qA2,qE1,qB2,qA6,qE3,qA8,qE4,qG0,qD6]⟩,⟨[Xl3,X0,Xc,Xd,X7,Xe,X3,X17,X19,X7p,Xv,Xws,X12q,Xv1,Xiu,X2ai,X2ni],[3,qA3,qF9,qD3,qA7,qA0,30,qB3,qA2,qE1,qB2,qA6,qE3,qA8,qE4,qG0,qD6]⟩,⟨[Xl3,X0,Xc,Xd,X7,Xe,X3,X17,X19,X7p,Xv,Xws,X12q,Xv1,Xiu,X2aj,Xvt],[3,qA3,qF9,qD3,qA7,qA0,30,qB3,qA2,qE1,qB2,qA6,qE3,qA8,qE4,qG0,qD6]⟩,⟨[Xl3,X0,Xc,Xd,X7,Xe,X3,X17,X19,X7p,Xv,Xws,X12q,Xv1,Xiu,X2ak,X2k6],[3,qA3,qF9,qD3,qA7,qA0,30,qB3,qA2,qE1,qB2,qA6,qE3,qA8,qE4,qG0,qD6]⟩,⟨[Xl3,X0,Xc,Xd,X7,Xe,X3,X17,X19,X7p,Xv,Xws,X12q,Xv1,Xiu,X4o5,X1m1],[3,qA3,qF9,qD3,qA7,qA0,30,qB3,qA2,qE1,qB2,qA6,qE3,qA8,qE4,qG0,qD6]⟩,⟨[Xl3,X0,X1,Xd,X7,Xe,X3,X19,Xr,X7p,Xh,Xv,Xws,X12q,Xv1,Xiu,X1ik],[3,qA3,6898806176,11288943358,qA7,qA0,30,qA2,qB3,15130333617,7212390220,qB2,qA6,5252499258,qA8,qF8,156793036]⟩,⟨[Xl3,X1,Xd,X7,Xe,X3,X19,Xr,Xbt,X9b,Xh,Xv,Xws,X1g1,X1g2,Xiu,X2nj],[3,6742013140,11445736394,qA7,qA0,30,qA2,qB3,qA3,2234273915,7055597184,qB2,qA6,1567910997,qA8,qB8,4350951776]⟩,⟨[Xl3,X1,X7,Xe,X3,X19,X30,X9b,Xh,Xv,X3o,X1g1,X1g2,Xiu,Xwt,X1g3,X5r],[6,7055602584,qD5,qC4,60,qC5,qB3,3919778388,qG9,-1567910804,16463049092,3135821994,qC6,1019147943,qB9,940740057,-7055596824]⟩,⟨[Xl3,X1,X7,Xe,X3,X19,X30,Xbt,X9b,Xh,Xv,X3o,X1g2,Xiu,Xwt,X1g3,X12r],[6,7055602584,qD5,qC4,60,qC5,qB3,qD0,3558,qG9,-1567910804,16463049092,qC6,1019147943,qB9,940740057,-3135821994]⟩]
private theorem K2:FQ.allOk 16 Cl=true:=by decide +kernel
@[reducible] private noncomputable def Cm:List FQ.C:=[⟨[Xl3,X1,X7,Xe,X3,X19,X30,Xbt,X9b,Xh,Xv,X3o,X1g2,Xiu,Xwt,X1g3,X1oc],[6,7055602584,qD5,qC4,60,qC5,qB3,3919774830,6271647546,qG9,-1567910804,16463049092,qC6,1019147943,qB9,940740057,3135821994]⟩,⟨[Xl3,X0,X5,X7,Xe,X3,Xk,X19,X97,Xf1,Xfr,Xh,X7k,X68,Xu6,X4,X2nk],[6,qD0,47406,39927553238,13170453644,60,32298966702,qC5,14111197366,8153137104,12072918758,qG9,13802,-14111197366,1959890827,qB9,qC6]⟩,⟨[Xl3,X0,X23,X9,X5,X7,Xe,X3,Xk,X19,X10,X9b,X7p,Xh,X36,X12s,X1az],[10,qE5,qG1,27604,10000,qE6,qE7,100,53831597368,qG2,qG8,4919,qE8,23518629676,-23518657676,3266480111,qH4]⟩,⟨[Xl3,X0,X9,X5,X7,Xe,X3,Xk,X19,X97,Xf1,Xfr,Xh,X68,X1z4,X4,X51],[10,qE5,27604,10000,qE6,qE7,100,53831597368,qG2,qG8,5749009618,qE8,23518629676,-23518657676,3266480111,qG1,qH4]⟩,⟨[Xl3,X0,X23,X1,X1i,X7,Xe,X3,Xk,X19,X10,X9b,X7p,Xh,X36,X113,X61],[10,qE5,qG1,27604,37604,qE6,qE7,100,53831484556,qG2,23518620072,4697,qE8,23518657280,-23518657676,3266480111,qH4]⟩,⟨[Xl3,X0,X9,X7,X3,X97,Xf1,Xh,X91,X68,Xu,X5d,X35,X4,Xvw,Xjq,Xi],[6,qD0,17560614060,26757099594,60,5017313696,3012,5017296896,qC4,20382836068,5017313696,23048281758,-4625335995,qB9,qC6,qC5,50800293528]⟩,⟨[Xl3,X0,X9,X1,X7,X3,X19,X9b,Xh,X36,Xu,X7e,Xyw,X4,Xb5,X3t,Xa1],[2,qH6,1254336164,4599201856,qH7,20,qC3,1004,2299594328,1149800964,6167114660,7682760586,-1541778665,365845762,130659200,qH8,1149800964]⟩,⟨[Xl3,X0,X1,X18,X7,X3,X19,Xf1,X91,X68,X5d,X35,X4,Xvw,X3t,X34,Xi],[6,qD0,9198424792,7525970544,26757099594,60,7525970544,3012,10975373436,25400149764,23048281758,-4625335995,qB9,qC6,qB3,8362189268,89266348172]⟩,⟨[Xl3,X0,X1,X7,X3,X19,X9b,Xh,X4p,X36,X7e,Xyw,X4,Xb5,X3t,Xam,Xso],[2,qH6,8623511309,qH7,20,qC3,1004,24198079679,6167114660,13484030284,7682760586,-1541778665,365845762,130659200,qH8,5017313696,2769973289]⟩,⟨[Xl3,X0,X23,X1,X7,X3,X19,Xr,X10,X9b,Xh,X4p,X36,Xu,X7e,Xbu,X2no],[2,qH6,365845762,5853538020,qH7,20,836219282,2578338676,255512152,1567911507,6109044572,1405313116,3960427196,4506289392,7682760586,1541778665,130659200]⟩,⟨[Xl3,X0,X23,X1,X7,X3,X19,Xr,X10,X9b,Xh,X4p,X36,Xu,X7e,X1yz,X1z6],[2,qH6,365845762,5853538020,qH7,20,836219282,2578338676,255512152,2325734972,6109044572,1405313116,3960427196,4506289392,7682760586,130659200,1541778665]⟩,⟨[Xl3,X23,X9,X7,Xe,X3,X19,X10,X9b,Xh,X4p,X5e,X36,Xu,X6m,X5r,X102],[3,qA6,2613192370,20773861940,1855359847,30,qA2,qH8,6951072263,7212381462,500,2769976148,-4442412214,3266479111,-4337886853,-3527798412,qA8]⟩,⟨[Xl3,X23,X9,X7,Xe,X3,X19,X10,Xbt,X9b,Xh,X4p,X5e,X36,Xu,X12r,X102],[3,qA6,2613192370,20773861940,1855359847,30,qA2,qH8,qA3,7761160704,7212381462,500,2769976148,-4442412214,3266479111,-4337886853,qA8]⟩,⟨[Xl3,X23,X9,X7,Xe,X3,X19,X10,X9b,Xh,X4p,X5e,X36,Xu,X1z7,X1oc,X102],[3,qA6,2613192370,20773861940,1855359847,30,qA2,qH8,15626845969,7212381462,500,2769976148,-4442412214,3266479111,810088441,qA3,qA8]⟩]
private theorem K3:FQ.allOk 16 Cm=true:=by decide +kernel
@[reducible] private noncomputable def Cn:List FQ.C:=[⟨[Xl3,X0,X1,X18,X7,Xe,X3,Xk,X19,X97,Xf1,Xfr,Xh,Xv,X1b0,X1km,X2np,X103],[10,qE5,27604,37604,qE6,qE7,100,53831484556,qG2,23518620072,7708897643,qE8,23518657280,13065920444,qG1,4050435609,qH4,qB8]⟩,⟨[Xl3,X0,X1,X18,X7,Xe,X3,Xk,X19,X97,Xf1,Xfr,Xh,Xv,X1kn,X1z8,X51,X103],[10,qE5,27604,37604,qE6,qE7,100,53831484556,qG2,23518620072,10714058844,qE8,23518657280,13065920444,qB8,qG1,qH4,qB8]⟩,⟨[Xl3,X0,X1,X18,X7,Xe,X3,Xk,X19,X97,Xf1,Xfr,Xh,Xv,X1b0,X1ko,X2nq,X103],[10,qE5,27604,37604,qE6,qE7,100,53831484556,qG2,23518620072,10060762425,qE8,23518657280,13065920444,qG1,4050435609,qH4,qB8]⟩,⟨[Xl3,X9,X6k,X7,Xe,X3,Xk,X19,X97,X1z9,Xf1,Xh,Xv,X3o,X1b0,X1te,X2nr,X103],[3,940755012,300,19650191015,6271641218,30,13327239018,qA2,6114850572,qA3,10113023283,6114842172,3292611646,1567910918,qA6,7682761569,qA8,1528712643]⟩]
private theorem K8:FQ.allOk 17 Cn=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71ScoreCaseF128x60x445gen71s0r1 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have t:=h.q.hi
  have o:=h.pay.pole.1
  have u2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact FQ.f13 Ke 0 ζ m t h.q.hs h.b0 h.cz un ut ue ezr erz t0 l0 y0
  ·exact q0 K2 0 ζ m n t h.b0 h.cz h.oddLimit re un ut yn hmin ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -H:=by clear ζ;omega
   rcases h.vCases with l|⟨l,u9,v0,u5,v1,u4⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with x|x;exact FQ.f5 Yn 0 h.q.hv.1 ez kwz x;rcases h.uCases with j|⟨j,u6,v2,v3,v4⟩;rcases h.zeros60 with ⟨d,s⟩|⟨d,s⟩|⟨d,s,y,u3⟩|⟨d,s,y,u3⟩|⟨d,s,y,u3⟩|⟨d,s,y,u3⟩|⟨d,s,y,u3⟩;rcases splitGap53 h.modT (by decide) 0 with u1|u1;exact FQ.f2 Kb 0 j d u1;exact FQ.f14 K6 0 ζ m n u2 t h.b0 h.so h.cz hmin tf y0 l x j u1;rcases splitGap53 (remAeps73 a) (by decide) 0 with u1|u1;rcases step53 e 0 with u0|u0;exact FQ.f14 K6 1 ζ m n h.q.hK h.b0 h.cz o hmin kwz tf y0 l x j u0;exact q0 K2 1 ζ m n t h.b0 h.cz o ay hmin tf y0 l x j s u1 u0;rcases step53 w 0 with u0|u0;exact FQ.f14 K6 2 ζ m n t h.b0 h.cz o hmin kwz tf y0 l x j u0;exact FQ.f14 K6 3 ζ m n u2 h.q.hv.1 h.b0 h.so h.cz o hmin ez tf y0 j u0;exact FQ.f15 K4 0 ζ m n u2 t h.b0 h.so h.cz o hmin tf y0 l j s y;exact FQ.f15 K4 0 ζ m n u2 t h.b0 h.so h.cz o hmin tf y0 l j s y;exact FQ.f15 K4 0 ζ m n u2 t h.b0 h.so h.cz o hmin tf y0 l j s y;exact FQ.f15 K4 0 ζ m n u2 t h.b0 h.so h.cz o hmin tf y0 l j s y;exact FQ.f15 K4 0 ζ m n u2 t h.b0 h.so h.cz o hmin tf y0 l j s y;exact FQ.f14 K6 4 ζ m n u2 t h.b0 h.cz uk hmin tf y0 l x j u6
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
    rcases h.neg hz with x|⟨x,u7⟩;exact FQ.f14 K6 5 ζ m n t h.b0 h.cz o hmin tf y0 l u5 u4 ve x;rcases splitMultiple53 hwke (by decide) 0 with j|j;exact FQ.f4 Y2b 0 l ve u7 j;exact FQ.f14 K6 6 ζ m n h.q.he.1 t h.b0 h.cz o hmin tf y0 l u4 x j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have s:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,l⟩|⟨m,l⟩;rcases hf with n|n;rcases more (by clear ζ;omega) with j|j;exact q0 K2 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut av hmin hg ie l n j;exact FQ.f15 K4 1 ζ h.q.hc h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv hmin hg ie m l j;rcases more (by clear ζ;omega) with j|j;exact q0 K2 3 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.so h.cz un ut av hmin hg ie m l j;exact FQ.f15 K4 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut uv hmin hg ie m l j;exact FQ.f15 K4 3 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut uv cm hmin ie gr her m l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hc
  have m:=h.q.hi
  have x:=h.q.hv.2
  have o:=h.q.hp
  have d:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact w0 K8 0 ζ l m h.q.ha h.b0 h.so h.cz un ut av hmin hg ie hk lmu wax0 wax1 j;exact q0 K2 4 ζ l x h.b0 h.so h.cz un ut uv hmin hg ie hk lmu wax0 wax1 j;rcases nu with j|j;exact w0 K8 1 ζ l m h.q.ha h.b0 h.so h.cz un ut av hmin hg ie hk wax0 wax1 wax3 j;exact q0 K2 5 ζ l m x h.b0 h.so h.cz ut uv hmin hg ie hk wax0 wax1 wax3 j;rcases nu with j|j;exact w0 K8 2 ζ l m h.q.ha h.b0 h.so h.cz un ut av hmin hg ie hk lmu wax0 wax3 j;rcases splitGap53 o (by decide) 31 with n|n;exact q0 K2 6 ζ l d x h.b0 h.so h.cz um ut hmin hg hk lmu wax0 wax3 j n;rcases splitMultiple53 h.hd (by decide) 8 with s|s;exact FQ.f15 K4 4 ζ l m h.b0 h.so h.cz um ut uv ie hk g0x0 wax1 wax3 n s;rcases splitGap53 o (by decide) 35 with u1|u1;exact q0 K2 7 ζ l d x h.b0 h.so h.cz um ut hg hk lmu wax0 wax3 j s u1;rcases splitMultiple53 h.hd (by decide) 9 with u2|u2;exact FQ.f15 K4 5 ζ l m h.b0 h.so h.cz um ut uv ie hk g0x0 wax1 wax3 u1 u2;rcases splitGap53 o (by decide) 39 with u3|u3;exact q0 K2 8 ζ l d x h.b0 h.so h.cz um ut hg hk lmu wax0 wax3 j u2 u3;rcases splitMultiple53 h.hd (by decide) 10 with u4|u4;exact FQ.f15 K4 6 ζ l m h.b0 h.so h.cz um ut uv ie hk g0x0 wax1 wax3 u3 u4;rcases splitGap53 o (by decide) 43 with u5|u5;exact q0 K2 9 ζ l d x h.b0 h.so h.cz um ut hg hk lmu wax0 wax3 j u4 u5;rcases splitMultiple53 h.hd (by decide) 11 with u6|u6;exact FQ.f15 K4 7 ζ l m h.b0 h.so h.cz um ut uv ie hk g0x0 wax1 wax3 u5 u6;rcases splitGap53 o (by decide) 47 with u7|u7;exact q0 K2 10 ζ l d x h.b0 h.so h.cz um ut hg hk lmu wax0 wax3 j u6 u7;rcases splitMultiple53 h.hd (by decide) 12 with u8|u8;exact FQ.f15 K4 8 ζ l m h.b0 h.so h.cz um ut uv ie hk g0x0 wax1 wax3 u7 u8;rcases splitGap53 o (by decide) 51 with u9|u9;exact q0 K2 11 ζ l d x h.b0 h.so h.cz um ut hg hk lmu wax0 wax3 j u8 u9;exact q0 K2 12 ζ l m x h.b0 h.so h.cz ut uv hg ie hk lmu wax0 wax3 j u9;exact FQ.f15 K4 9 ζ l m h.b0 h.so h.cz ut uk ur hmin ie hk rv g0x0 wax0 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact w0 K8 3 ζ h.q.he.1 h.q.hs h.b0 h.so h.cz un ut av cm hmin ie hk rv lmu g0x0 y j;rcases nearDiv53 nuq with n|⟨n,v0⟩;exact q0 K2 13 ζ m x h.b0 h.so h.cz ut uv cm hmin ie hk lmu g0x0 y j n;rcases h.bucket hg with s|⟨s,u0⟩|⟨s,u0⟩|⟨s,u0⟩;exact FQ.f2 Kb 1 hmin g0x0 s;exact q0 K2 14 ζ m h.b0 h.so h.cz ut ur hmin ie hk rv g0x0 y j n v0 u0;exact q0 K2 15 ζ m h.b0 h.so h.cz ut ur cm hmin ie hk rv y j n v0 s;exact q0 K3 0 ζ m h.b0 h.so h.cz ut ur cm hmin ie hk rv y j n v0 u0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have m:=h.q.hc
  have s:=h.q.hi
  have o:=high.w2
  have d:=h.q.hL
  have u0:=h.q.he.1
  have u1:=h.q.hv.1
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
   ·exact FQ.f9 Kc 0 u1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw j wax0
   ·exact FQ.f9 Kc 1 u1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw j wax0
   ·exact q0 K3 1 ζ m u1 h.b0 h.so h.cz un ut av hmin hg ie hw j wax0 wax1 wax2
   ·exact q0 K3 2 ζ m d u0 u1 h.b0 h.so h.cz un ut av hmin hg ie j wax0 wax1
   ·exact q0 K3 3 ζ m u0 u1 h.b0 h.so h.cz un ut av hmin hg ie j wax0 wax1 wax3
   ·exact q0 K3 4 ζ m d s h.q.ha h.b0 h.so h.cz un ut av hmin hg ie j wax0 wax2
   ·rcases h.mains60 high with ⟨l,n⟩|⟨l,n,t,u2⟩|⟨l,n,t,u2⟩|⟨l,n,t,u2,u5⟩|⟨l,n,t,u2,u5⟩;rcases h.vCases with x|⟨x,u3,u6,u7,u4,u8⟩;exact q0 K3 5 ζ m u0 h.b0 h.cz av hmin ie lm j o g0x0 wax0 wax1 wax2 l x;exact FQ.f1 Yv 0 l u4;exact q0 K3 6 ζ m u0 s h.b0 h.cz ut hmin ie j o g0x0 wax0 wax1 wax2 l n;rcases h.vCases with x|⟨x,u3,u6,u7,u4,u8⟩;exact q0 K3 7 ζ m s h.q.ha h.b0 h.cz ut hmin lm j g0x0 wax0 wax1 wax2 l n x;exact FQ.f6 Yo 0 h.q.he.2 s o t x u3;exact q0 K3 8 ζ m s h.b0 h.cz ut hmin ie lm j g0x0 wax0 wax1 wax2 l n t;exact q0 K3 8 ζ m s h.b0 h.cz ut hmin ie lm j g0x0 wax0 wax1 wax2 l n t
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact q0 K3 9 ζ m d s h.b0 h.cz ut uv av hmin ie lm j o g0x0 wax0 y7
    ·exact q0 K3 10 ζ m d s h.b0 h.cz ut uv av hmin ie lm j o g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 K3 11 ζ d u0 h.b0 h.so h.cz ut av hmin ie lm la j o g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 K3 12 ζ d u0 h.b0 h.so h.cz ut av cm hmin ie lm la j o g0x0 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 K3 13 ζ d u0 h.b0 h.so h.cz ut av hmin ie lm la j o g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71ScoreCaseF128x60x445gen71s0r1

section ProofsLocalPay71PriceProofF12863x66y0r11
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
end ProofsLocalPay71PriceProofF12863x66y0r11

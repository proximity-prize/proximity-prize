import ProximityPrize.SubmissionBinaryLower.Band85
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85OuterBand72
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → l0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → f0
private def qA2:Int:=19362627636
private def qA3:Int:=19922026272
private def qA4:Int:=31822905096
private def qA7:Int:=299210751576
private def qA8:Int:=6508996308
private def qA9:Int:=3320337516
private def qB0:Int:=10607635032
private def qB2:Int:=99736917192
private def qB3:Int:=2169665436
private def qB4:Int:=6454209212
private def qB5:Int:=6640675424
private def qB6:Int:=1106779172
private def qB7:Int:=210394752212
private def qC7:Int:=5579612740
private def qC8:Int:=43006338012
private def qC9:Int:=16738838220
private def qD0:Int:=35065786702
private def qD2:Int:=80739994362
private def qD5:Int:=26913331454
private def qD6:Int:=27898063700
private def qD7:Int:=52598688053
private def qD8:Int:=105197360106
private def qE1:Int:=14335446004
private def qE3:Int:=10848327180
private def qE4:Int:=33203377120
private def qE6:Int:=8369419110
private def qE7:Int:=32271046060
private def qE8:Int:=70131637404
private def qE9:Int:=40762276240
private def qF0:Int:=5533895860
private def qF2:Int:=280526389616
private def qF3:Int:=53038175160
private def qG1:Int:=2789806370
private def qG3:Int:=62191022094
private def qH2:Int:=3541498928
private def qH3:Int:=149605375788
private def qH4:Int:=428552948556
private def qH8:Int:=37733656350
private def qH9:Int:=12228682872
private def qI0:Int:=35350818037
private def qI2:Int:=-27841063833
private def qI3:Int:=140263754808
private def qI4:Int:=109078638172
private def qI5:Int:=197574739744
private def qI6:Int:=886403814400
private def qI7:Int:=1047336727212
private def qJ2:Int:=2038113812
private def qJ3:Int:=9961013136
private def qJ4:Int:=3254498154
private def qJ5:Int:=9681313818
private def qJ6:Int:=1660168758
private def qK7:Int:=70130837404
private def qK8:Int:=299210719576
private def qK9:Int:=149605435788
private def qL0:Int:=199473834384
private def qL1:Int:=440034795200
private def qL2:Int:=937375228320
private def qL3:Int:=335549624708
private def qL7:Int:=6114341436
private def qL8:Int:=341999202
private def qM0:Int:=24457365744
private def qM1:Int:=21215270064
private def qM2:Int:=12908418424
private def qM3:Int:=13281350848
private def qM4:Int:=99660265012
private def qM8:Int:=172968154940
private def qM9:Int:=-83523191499
private def qN0:Int:=210394304212
private def qN1:Int:=498684585960
private def qN2:Int:=112365115108
private def qN3:Int:=153052968196
private def qN7:Int:=8152455248
private def qN8:Int:=4339330872
private def qN9:Int:=2213558344
private def qO3:Int:=28670924008
private def qO4:Int:=55023299092
private def qO5:Int:=24457157744
private def qO6:Int:=53826662908
private def qO7:Int:=15911452548
private def qO8:Int:=74802717894
private def qO9:Int:=1104369228096
private def qP0:Int:=1402242652888
private def qP1:Int:=171015601
private def qQ2:Int:=292853051260
private def qQ3:Int:=554432244792
private def qQ4:Int:=411962135640
private def qQ5:Int:=435210081720
private def qQ6:Int:=569707147196
private def qQ7:Int:=251082669300
private def qQ8:Int:=139490222500
private def qQ9:Int:=334776860400
private def qR0:Int:=161479988724
private def qR1:Int:=378038496288
private def qR2:Int:=897632254728
private def qR3:Int:=418471147500
private def qR4:Int:=463795874436
private def qR5:Int:=315592080318
private def qR6:Int:=242219983086
private def qR7:Int:=208114709378
private def qR8:Int:=334777023600
private def qR9:Int:=474853703416
private def qS0:Int:=217604983260
private def qS1:Int:=133910608160
private def qS2:Int:=117171955540
private def qS3:Int:=164329150007
private def qS4:Int:=250612914904
private def qS5:Int:=167217382599
private def qS6:Int:=140262954808
private def qS7:Int:=109079438172
open ProximityPrize.SubmissionBinaryLower.LPR

section ProofsLocalPay71PriceProofG25663x289
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cf:List FQ.C:=[⟨[Xhu,X71,X14w],[4,1,1]⟩,⟨[Xhu,X71,X14x],[4,1,1]⟩,⟨[Xhu,X71,X14y],[4,1,1]⟩,⟨[X25,X2bn,X2q0],[2,1,1]⟩,⟨[Xhw,X1fu,Xl6],[1,1,1]⟩,⟨[X1,X1bc,X2m],[2,1,1]⟩,⟨[X25,X3pm,X3pn],[2,1,1]⟩,⟨[X1,X195,X2m],[2,1,1]⟩,⟨[Xhw,X2a4,X1yt],[1,1,1]⟩]
private theorem Kg:FQ.allOk 2 Cf=true:=by decide +kernel
@[reducible] private noncomputable def Cg:List FQ.C:=[⟨[Xw,X7,X22,X1f,Xs4,Xqu,X11b],[5,3,3,3,4,1,6]⟩,⟨[Xw,X7,X22,Xhp,Xrg,Xl9,Xz2],[5,3,3,4,1,3,6]⟩,⟨[X1,Xnj,Xhz,X1ke,X2re,X2a5,X2cf],[3,4,3,1,2,3,8]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩]
private theorem Kl:FQ.allOk 6 Cg=true:=by decide +kernel
@[reducible] private noncomputable def Ch:List FQ.C:=[⟨[X1,X7,Xhz,X1l5,X1pc,X20n,X8n,X192],[3,1,3,1,2,2,6,4]⟩,⟨[X1,Xba,Xki,Xkj,Xkt,X2rf,Xo,X20n],[3,3,1,8,12,2,5,8]⟩]
private theorem Kq:FQ.allOk 7 Ch=true:=by decide +kernel
@[reducible] private noncomputable def Ci:List FQ.C:=[⟨[X1,X7,X22,X1f,X4f,X5s,X5t,X108,X5u],[1,51,43,2,2,1,4,-1,1]⟩,⟨[X1,X7,X22,X1uj,X1uk,X2cg,X1ul,X21a,Xwb],[10,52,72,10,60,-10,1,2,40]⟩,⟨[X1,X7,X22,X1f,X4f,X5s,X5t,X133,X5u],[1,51,43,2,2,1,4,-1,1]⟩,⟨[X1,X7,X22,X1f,X4f,X5s,X5t,X134,X5u],[1,51,43,2,2,1,4,1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X9g,X4l,X40,Xut],[14,6,1,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X9g,X4l,X40,Xuu],[14,6,1,2,2,2,5,-1,1]⟩,⟨[X1,X1y,Xba,Xki,Xkj,Xkt,X11e,X152],[12,8,4,4,12,8,-3,12]⟩,⟨[X1,Xba,Xki,Xkj,Xkt,X11e,X2rg,X2a7,X21b],[3,3,1,4,4,-1,2,1,4]⟩]
private theorem Kf:FQ.allOk 8 Ci=true:=by decide +kernel
@[reducible] private noncomputable def Cj:List FQ.C:=[⟨[X1,X1o2,X2o,X1o3,X1t6,X2rn,X3po,X1yv,X3pp,X3pq,X3pr,X1di],[406,106,600,406,812,1624,203,60,4060,166,240,406]⟩,⟨[X1,Xba,Xki,Xkj,X2a9,Xkt,X11e,X2aa,X2ab,X3ps,X3pt,X21b],[292,292,92,316,80,584,-139,8,16,32,8,236]⟩]
private theorem Kr:FQ.allOk 11 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[⟨[Xjd,X0,Xt,Xc,X1,X6,X3,Xa,X2,Xr,X1w,Xl,X2i,Xaa,X1a,X38],[2,5303817516,1084832718,1979092156,8152423248,49868458596,3320337712,qG1,4076227624,26913315454,16000,33086678546,qD0,8794950609,3227104606,553389586]⟩,⟨[Xjd,X0,Xt,X1b,Xc,X1,X6,Xa,X2,Xr,X1w,Xl,X2i,Xaa,X1t,X3q],[2,5303817516,1084832718,3227104606,1979092156,8152423248,49868458596,qG1,4076227624,26913315454,16000,33086678546,qD0,8794950609,3320337712,553389586]⟩,⟨[Xjd,X0,Xt,X1b,Xc,X1,X6,X3,Xa,X2,Xr,X1w,Xl,X2i,X135,X2ro],[2,5303817516,1084832718,3227104606,1979092156,8152423248,49868458596,3320337712,qG1,4076227624,26913315454,16000,33086678546,qD0,8794950609,553389586]⟩]
private theorem Ko:FQ.allOk 15 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[⟨[Xjd,X0,Xt,X1b,X9,X5,Xd,Xg,X6,X3,X27,X10,Xm,Xf,X13,X26,X38],[4,qB0,qB3,qB4,112662490100,388334763860,156478756840,10926185792,qB2,qB5,qH2,13732067988,4277115660,164784847856,-27407136109,qJ2,qB6]⟩,⟨[Xjd,X0,Xt,X1b,X9,X5,Xd,Xg,X6,X27,X10,Xm,Xf,X13,X26,X1t,X3q],[4,qB0,qB3,qB4,112662490100,388334763860,156478756840,10926185792,qB2,qH2,13732067988,4277115660,164784847856,-27407136109,qJ2,qB5,qB6]⟩,⟨[Xjd,X0,Xt,X1b,X9,X5,Xd,X6,X3,X17,Xm,Xf,X5a,X13,X2q,X26,X38],[12,qA4,qA8,qA2,qQ2,qO9,qQ3,qA7,qA3,63238629828,qC8,qQ4,83694191100,-96387404039,qH2,qL7,qA9]⟩,⟨[Xjd,X0,Xt,X1b,X9,X5,Xd,X6,X17,Xm,Xf,X5a,X13,X2q,X26,X1t,X3q],[12,qA4,qA8,qA2,qQ2,qO9,qQ3,qA7,63238629828,qC8,qQ4,83694191100,-96387404039,qH2,qL7,qA3,qA9]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,X3,Xs,X2,Xl,Xm,X13,X2q,Xb,X5o,X38],[12,qA4,qA8,qA2,qQ5,qQ6,qA7,qA3,qQ7,qG3,qQ8,qC8,-139319342899,qC7,qH8,qQ9,qA9]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,Xs,X2,Xl,Xm,X13,X2q,Xb,X5o,X1t,X3q],[12,qA4,qA8,qA2,qQ5,qQ6,qA7,qQ7,qG3,qQ8,qC8,-139319342899,qC7,qH8,qQ9,qA3,qA9]⟩,⟨[Xjd,X0,Xt,X1b,X9,X5,Xd,Xg,X6,X3,X2,Xf,X13,Xb,X72,X38,X2c],[4,qB0,qB3,qB4,111205904646,311685645132,152704932132,qE1,qB2,qB5,qD0,167388414200,qI2,qD5,qG1,qB6,qD6]⟩,⟨[Xjd,X0,Xt,X1b,X9,X5,X6,X3,X27,X2,Xl,Xf,X5a,X13,Xb,X38,Xcu],[4,qB0,qB3,qB4,269876863672,211252615812,qB2,qB5,qC7,qD0,219660285012,55796159400,qC7,-11102225613,qD5,qB6,58972347924]⟩,⟨[Xjd,X0,Xt,X1b,X9,X5,X6,X3,Xs,X2,Xl,Xf,X13,Xb,X38,X4d,Xgh],[4,qB0,qB3,qB4,375889505732,339583708832,qB2,qB5,qD6,qD0,180602995832,167388414200,qI2,qD5,qB6,qG1,41460681396]⟩,⟨[Xjd,X0,Xt,X1b,X9,Xd,X6,X3,X27,X2,Xf,X5a,X13,Xb,X38,X2ch,Xcu],[4,qB0,qB3,qB4,20037633544,75471991680,qB2,qB5,2226396616,qD0,22263998160,2226396616,-4395793365,qD5,qB6,3353216124,65678780172]⟩,⟨[Xjd,X0,Xt,X1b,X9,X5,Xd,Xg,X6,X3,Xs,X2,X13,Xb,X38,X89,X4o],[4,qB0,qB3,qB4,13562649696,32704928132,152704916132,42233525704,qB2,qB5,55796143400,qD0,qI2,qD5,qB6,1394903985,1394902385]⟩,⟨[Xjd,X0,Xt,X1b,X9,X5,Xd,X6,X3,X2,Xf,X5a,X13,Xb,X2z,X38,X45],[4,qB0,qB3,qB4,98029701104,qM8,235626294924,qB2,qB5,qD0,qO3,qO4,qI2,qD5,qE1,qB6,qG1]⟩,⟨[Xjd,X0,Xt,X1b,X9,X5,Xd,Xg,X6,X3,Xs,X2,Xf,X13,Xb,X38,X5x],[12,qA4,qA8,qA2,235974490988,516585979896,541808987496,qC8,qA7,qA3,55796127400,qD8,167388478200,qM9,qD2,qA9,1394903185]⟩,⟨[Xjd,X0,Xt,X1b,X9,X5,Xd,Xg,X6,X3,Xs,X2,Xf,X13,Xb,X38,X6x],[24,63645810192,13017992616,38725255272,583541236776,1256356469392,1083617974992,86012676024,598421503152,39844052544,55796127400,210394720212,446369211200,-167046382998,qR0,6640675032,1394903185]⟩,⟨[Xjd,X0,Xt,X1b,X9,X5,Xd,X6,X27,X2,Xf,X13,X2q,Xb,X72,X1t,X3q],[60,159114525480,32544981540,96813138180,994352497005,4754690190080,3127515892980,1496053757880,16953272120,525986800530,1888915992060,-313964254005,10558377426,403699971810,17532893351,99610131360,16601687580]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,X3,Xs,X1e,X2,Xl,X13,X2q,Xb,X2v,X38],[36,95468715288,19526988924,58087882908,qR1,qP0,qR2,59766078816,qR3,qR4,qR5,55795735400,-222671526797,5579609540,qR6,16738843020,9961012548]⟩]
private theorem K6:FQ.allOk 16 Cl=true:=by decide +kernel
@[reducible] private noncomputable def Cm:List FQ.C:=[⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,Xs,X1e,X2,Xl,X13,X2q,Xb,X2v,X1t,X3q],[36,95468715288,19526988924,58087882908,qR1,qP0,qR2,qR3,qR4,qR5,55795735400,-222671526797,5579609540,qR6,16738843020,59766078816,9961012548]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,X3,X2,Xl,Xf,X5a,X13,Xb,X2z,X73,X38],[4,qB0,qB3,qB4,qM8,qR7,qB2,qB5,qD0,27511585546,qO3,qO4,qI2,qD5,qE1,qG1,qB6]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,X2,Xl,Xf,X5a,X13,Xb,X2z,X73,X1t,X3q],[4,qB0,qB3,qB4,qM8,qR7,qB2,qD0,27511585546,qO3,qO4,qI2,qD5,qE1,qG1,qB5,qB6]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,X3,Xs,X2,Xl,Xm,X13,X2q,Xb,X2t,X38],[12,qA4,qA8,qA2,qR8,qR9,qA7,qA3,qS0,qG3,qS1,qC8,-66784356479,3347767004,qH8,3347768604,qA9]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,Xs,X2,Xl,Xm,X13,X2q,Xb,X2t,X1t,X3q],[12,qA4,qA8,qA2,qR8,qR9,qA7,qS0,qG3,qS1,qC8,-66784356479,3347767004,qH8,3347768604,qA3,qA9]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,X3,Xs,X2,Xl,Xm,X13,X2q,Xb,X2y,X38],[4,qB0,qB3,qB4,qS2,qS3,qB2,qB5,83694223100,20730340698,44171901525,qE1,-23191387883,929935190,12577885450,1394903585,qB6]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,Xs,X2,Xl,Xm,X13,X2q,Xb,X2y,X1t,X3q],[4,qB0,qB3,qB4,qS2,qS3,qB2,83694223100,20730340698,44171901525,qE1,-23191387883,929935190,12577885450,1394903585,qB5,qB6]⟩,⟨[Xjd,X0,Xt,X1b,X9,X5,Xd,Xg,X6,X3,X27,X10,Xm,Xf,X5k,X26,X3q],[4,qB0,qB3,qB4,112662490100,388334763860,156478756840,10926185792,qB2,qB5,qH2,13732067988,4277115660,164784847856,-27407136109,qJ2,qB6]⟩,⟨[Xjd,X0,Xt,X1b,X9,X5,Xd,X6,X3,X17,Xm,Xf,X5a,X5k,X2q,X26,X3q],[12,qA4,qA8,qA2,qQ2,qO9,qQ3,qA7,qA3,63238629828,qC8,qQ4,83694191100,-96387404039,qH2,qL7,qA9]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,X3,Xs,X2,Xl,Xm,X5k,X2q,Xb,X5o,X3q],[12,qA4,qA8,qA2,qQ5,qQ6,qA7,qA3,qQ7,qG3,qQ8,qC8,-139319342899,qC7,qH8,qQ9,qA9]⟩,⟨[Xjd,X0,Xt,X1b,X9,X5,Xd,X6,X3,X27,X2,Xf,X5k,X2q,Xb,X72,X3q],[60,159114525480,32544981540,96813138180,994352497005,4754690190080,3127515892980,1496053757880,99610131360,16953272120,525986800530,1888915992060,-313964254005,10558377426,403699971810,17532893351,16601687580]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,X3,Xs,X1e,X2,Xl,X5k,X2q,Xb,X2v,X3q],[36,95468715288,19526988924,58087882908,qR1,qP0,qR2,59766078816,qR3,qR4,qR5,55795735400,-222671526797,5579609540,qR6,16738843020,9961012548]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,X3,X2,Xl,Xf,X5a,X5k,Xb,X2z,X73,X3q],[4,qB0,qB3,qB4,qM8,qR7,qB2,qB5,qD0,27511585546,qO3,qO4,qI2,qD5,qE1,qG1,qB6]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,X3,Xs,X2,Xl,Xm,X5k,X2q,Xb,X2t,X3q],[12,qA4,qA8,qA2,qR8,qR9,qA7,qA3,qS0,qG3,qS1,qC8,-66784356479,3347767004,qH8,3347768604,qA9]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,X3,Xs,X2,Xl,Xm,X5k,X2q,Xb,X2y,X3q],[4,qB0,qB3,qB4,qS2,qS3,qB2,qB5,83694223100,20730340698,44171901525,qE1,-23191387883,929935190,12577885450,1394903585,qB6]⟩,⟨[Xjd,X0,Xt,X1b,X9,X5,Xd,X1i,X6,X3,X27,X10,Xm,Xf,X6g,X26,X3q],[12,qA4,qA8,qA2,370766027676,1208709034748,469436270520,21852371584,qA7,qA3,10624496784,19343832380,45609904356,494354543568,82221408327,qL7,qA9]⟩]
private theorem K7:FQ.allOk 16 Cm=true:=by decide +kernel
@[reducible] private noncomputable def Cn:List FQ.C:=[⟨[Xjd,X0,Xt,X1b,X9,X5,Xd,X6,X3,X17,Xm,Xf,X5a,X6g,X2q,X26,X3q],[12,qA4,qA8,qA2,qQ2,qO9,qQ3,qA7,qA3,63238629828,qC8,qQ4,83694191100,96387404039,qH2,qL7,qA9]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,X3,Xs,X2,Xl,Xm,X6g,X2q,Xb,X5o,X3q],[12,qA4,qA8,qA2,qQ5,qQ6,qA7,qA3,qQ7,qG3,qQ8,qC8,139319342899,qC7,qH8,qQ9,qA9]⟩,⟨[Xjd,X0,Xt,X1b,X9,X5,Xd,X6,X3,X27,X2,Xf,X6g,X2q,Xb,X72,X3q],[60,159114525480,32544981540,96813138180,994352497005,4754690190080,3127515892980,1496053757880,99610131360,16953272120,525986800530,1888915992060,313964254005,10558377426,403699971810,17532893351,16601687580]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,X3,Xs,X1e,X2,Xl,X6g,X2q,Xb,X2v,X3q],[36,95468715288,19526988924,58087882908,qR1,qP0,qR2,59766078816,qR3,qR4,qR5,55795735400,222671526797,5579609540,qR6,16738843020,9961012548]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,X3,X2,Xl,Xf,X5a,X6g,Xb,X2z,X73,X3q],[4,qB0,qB3,qB4,qM8,qR7,qB2,qB5,qD0,27511585546,qO3,qO4,27841063833,qD5,qE1,qG1,qB6]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,X3,Xs,X2,Xl,Xm,X6g,X2q,Xb,X2t,X3q],[12,qA4,qA8,qA2,qR8,qR9,qA7,qA3,qS0,qG3,qS1,qC8,66784356479,3347767004,qH8,3347768604,qA9]⟩,⟨[Xjd,X0,Xt,X1b,X5,Xd,X6,X3,Xs,X2,Xl,Xm,X6g,X2q,Xb,X2y,X3q],[4,qB0,qB3,qB4,qS2,qS3,qB2,qB5,83694223100,20730340698,44171901525,qE1,23191387883,929935190,12577885450,1394903585,qB6]⟩,⟨[Xap,X1a,X1x,Xd,X6,Xe,X4,Xa,X8,X2,Xr,X42,X1t,Xh,Xb3,X2g,X1pd],[12,qA8,qA2,96000,qK8,32000,qA3,qC9,qO5,208000,qN0,qA4,318683550712,qK9,qP1,qB7,qA9]⟩,⟨[Xap,X1a,Xd,X6,Xe,X4,Xa,X8,X2,Xr,X42,X1t,Xh,X13,X2g,X18,X3e],[12,qA8,96000,qK8,32000,qA3,qC9,qO5,208000,qN0,qA4,318683550712,qK9,qP1,qB7,qA2,qA9]⟩,⟨[Xap,X1a,X1x,Xd,X6,Xe,X4,Xa,X8,X2,Xr,Xh,X13,X2g,X8q,X1s,X3e],[12,qA8,qA2,96000,qK8,32000,qA3,qC9,qO5,208000,qN0,qK9,qP1,qB7,318683550712,-31822905096,qA9]⟩,⟨[Xap,X1a,X1x,Xd,X6,Xe,X4,Xa,X8,X2,Xr,Xh,X13,X2g,Xad,X2n,X3e],[12,qA8,qA2,96000,qK8,32000,qA3,qC9,qO5,208000,qN0,qK9,qP1,qB7,-308075915680,qB0,qA9]⟩,⟨[Xap,X1a,X1x,Xd,X6,Xe,X4,Xa,X8,X2,Xr,Xh,X13,X2g,Xfm,Xdz,X3e],[12,qA8,qA2,96000,qK8,32000,qA3,qC9,qO5,208000,qN0,qK9,qP1,qB7,286860645616,qA4,qA9]⟩,⟨[Xap,X1x,X1,X6,X4,Xa,X2,Xr,X42,X1t,Xh,Xjn,X46,Xe0,X5k,Xj,X3e],[4,qB4,86436363900,99736909192,qB5,qC7,qN7,qO6,qB0,19791457004,66173293092,8000,53826774908,16304806496,57003867,qB3,qB6]⟩,⟨[Xap,X0,X9,X1,X6,X4,Xa,X2,X30,Xh,Xv,X1d,X3o,X1l,Xrb,X14c,X21d],[6,qO7,24457557744,40369757181,qH3,qJ3,qE6,qH9,40369997181,50345160150,qL8,16000,64827378925,66964429404,qJ4,qJ5,qJ6]⟩,⟨[Xap,X0,X1a,X9,X1,X6,Xe,X4,Xa,X8,Xh,X1l,X7o,X18,X67,Xkh,Xo],[12,qA4,qA8,352000,420789056424,qK8,32000,qA3,qC9,qM0,359999836000,133928858808,qP1,qA2,qA9,qB7,210394720212]⟩]
private theorem Kc:FQ.allOk 16 Cn=true:=by decide +kernel
@[reducible] private noncomputable def Co:List FQ.C:=[⟨[Xjd,X0,X1,X6,X3,Xa,X8,X17y,Xk,X1r,X1aa,Xm,Xf,X2e,X4,Xj,X18],[1,2651908758,2532862851,24934229298,1660168856,1394903185,qJ2,8000,14999974500,2532886851,8000,14999990500,8000,56999867,542416359,1613552303,276694793]⟩,⟨[Xjd,X0,X1,X6,Xa,X8,X17y,Xk,X1r,X1aa,Xm,Xf,X2e,X4,Xj,X1t,X3q],[1,2651908758,2532862851,24934229298,1394903185,qJ2,8000,14999974500,2532886851,8000,14999990500,8000,56999867,542416359,1613552303,1660168856,276694793]⟩,⟨[Xap,X1a,X1x,X9,X1,X6,Xe,X4,Xa,X8,Xk,Xq,X42,X1t,Xh,Xb3,X6j,X1pd],[20,qE3,qE7,qI3,qK7,qH4,qE8,qE4,qD6,qE9,qF2,qB7,qF3,qS4,qI4,qI0,qB7,qF0]⟩,⟨[Xap,X1a,X9,X1,X6,Xe,X4,Xa,X8,Xk,Xq,X42,X1t,Xh,X13,X6j,X18,X3e],[20,qE3,qI3,qK7,qH4,qE8,qE4,qD6,qE9,qF2,qB7,qF3,qS4,qI4,qI0,qB7,qE7,qF0]⟩,⟨[Xap,X1a,X1x,X9,X1,X6,Xe,X4,Xa,X8,Xk,Xq,Xh,X13,X6j,X8q,X1s,X3e],[20,qE3,qE7,qI3,qK7,qH4,qE8,qE4,qD6,qE9,qF2,qB7,qI4,qI0,qB7,qS4,-53038175160,qF0]⟩,⟨[Xap,X1a,X1x,X9,X1,X6,Xe,X4,Xa,X8,Xk,Xq,Xh,X13,X6j,Xad,X2n,X3e],[20,qE3,qE7,qI3,qK7,qH4,qE8,qE4,qD6,qE9,qF2,qB7,qI4,qI0,qB7,-232933523184,17679391720,qF0]⟩,⟨[Xap,X1a,X1x,X9,X1,X6,Xe,X4,Xa,X8,Xk,Xq,Xh,X13,X6j,Xfm,Xdz,X3e],[20,qE3,qE7,qI3,qK7,qH4,qE8,qE4,qD6,qE9,qF2,qB7,qI4,qI0,qB7,qI5,qF3,qF0]⟩,⟨[Xap,X1a,X1x,X5,Xd,X6,X4,X1g,X17,X2,Xq,X42,Xh,X46,Xe0,X4r,X6g,X3e],[4,qB3,qB4,38284524872,83479004256,qB2,qB5,qC7,37087824688,qN7,qC7,qB0,69225895876,34035317904,13777804540,66955384880,11102225613,qB6]⟩,⟨[Xap,X1a,X1x,X5,Xd,X6,X4,X1g,X17,X2,Xq,X42,Xh,X46,Xe0,X4r,Xz6,X3e],[4,qB3,qB4,38284524872,83479004256,qB2,qB5,qC7,37087824688,qN7,qC7,qB0,69225895876,34035317904,13777804540,66955384880,11102225613,qB6]⟩,⟨[Xap,X1a,X1x,X5,Xd,X6,X4,X1g,X17,X2,Xq,X42,Xh,X46,Xe0,X4r,X7h,X3e],[4,qB3,qB4,38284524872,83479004256,qB2,qB5,qC7,37087824688,qN7,qC7,qB0,69225895876,34035317904,13777804540,66955384880,11102225613,qB6]⟩,⟨[Xap,X0,X1,Xd,X6,X4,Xa,X2,Xr,X1t,Xh,Xv,X1d,Xj,Xea,X3m,Xvp,X67],[6,qO7,24457141744,24457205744,qH3,qJ3,qE6,qH9,qD2,143430322808,qO8,qL8,16000,qJ4,qJ5,qD7,qD7,qJ6]⟩,⟨[Xap,X0,X1,Xd,X6,X4,Xa,X2,Xr,X1t,Xh,Xv,X1d,Xa0,X18,X3m,Xvq,Xbj],[6,qO7,24457141744,24457205744,qH3,qJ3,qE6,qH9,qD2,143430322808,qO8,qL8,16000,qJ4,qJ5,qD7,qD7,qJ6]⟩,⟨[Xap,X0,X1,Xd,X6,X4,Xa,X2,Xr,Xh,Xv,X1d,X1l,Xa0,X5v,X3m,Xxp,X11g],[6,qO7,24457141744,24457205744,qH3,qJ3,qE6,qH9,qD2,qO8,qL8,16000,66964429404,qJ4,qJ5,qD7,qD7,qJ6]⟩,⟨[Xap,X1,Xd,X6,X4,Xa,X2,Xr,X42,Xh,Xv,X1d,Xuv,Xrc,X8q,X1h2,X3m,Xxp],[6,24457141744,24457205744,qH3,qJ3,qE6,qH9,qD2,qO7,qO8,qL8,16000,qJ4,qJ5,13971621096,qJ6,qD7,36342538565]⟩,⟨[Xap,X9,X1,X6,X4,Xa,X2,X30,Xh,Xv,X1d,X3o,Xrc,X8q,X1h2,X4j,X76,X1s],[6,24457557744,40369757181,qH3,qJ3,qE6,qH9,40369997181,50345160150,qL8,16000,64827378925,qJ5,13971621096,qJ6,qJ4,13001651334,-15911452548]⟩,⟨[Xap,X9,X1,X6,X4,Xa,X2,X30,Xh,Xv,X1d,X3o,Xrc,X1h2,X4j,X76,Xad,X2n],[6,24457557744,40369757181,qH3,qJ3,qE6,qH9,40369997181,50345160150,qL8,16000,64827378925,qJ5,qJ6,qJ4,13001651334,-8667803580,5303817516]⟩]
private theorem K8:FQ.allOk 17 Co=true:=by decide +kernel
@[reducible] private noncomputable def Cp:List FQ.C:=[⟨[Xap,X1,X6,X4,Xa,X8,Xk,X30,X42,Xh,Xv,X1d,X3o,Xrc,X1h2,X4j,X76,Xdz],[6,52598536053,qH3,qJ3,qE6,qH9,192000,52598776053,1939831452,qO8,qL8,16000,52598600053,qJ5,qJ6,qJ4,13001651334,13971621096]⟩,⟨[Xap,X0,X1x,X5,Xe,X4,Xa,X8,X2,Xq,X1t,Xh,X39,X7k,Xn,X5k,Xj,X3e],[12,qA4,qA2,659211039576,40526229616,qA3,qC9,10444022274,14013343470,60789344424,246334352000,278947696768,129342260980,319473770384,-190131605404,85105244899,qA8,qA9]⟩,⟨[Xap,X0,X1a,X1x,X9,X1,X6,Xe,X4,Xa,X8,Xk,Xq,X1t,Xh,Xn,Xbs,Xbj],[20,qF3,qE3,qE7,qI3,qK7,qH4,qE8,qE4,qD6,qE9,qF2,qB7,qI5,qI4,-210394752212,qI0,qF0]⟩,⟨[Xap,X0,X9,X1,X6,Xe,X4,Xa,X8,Xk,Xq,X1t,Xh,Xn,Xs5,Xj,Xea,X11g],[20,qF3,qI3,qK7,qH4,qE8,qE4,qD6,qE9,qF2,qB7,qI5,qI4,-210394752212,qI0,qE3,qE7,qF0]⟩,⟨[Xap,X0,X1a,X5,X6,X4,Xa,X8,Xk,Xq,X1t,Xh,X39,Xn,X7o,X18,X67,X193],[12,qA4,qA8,140263498808,158947540768,qA3,qC9,qM0,210394624212,140263114808,286860581616,79473926384,70131605404,-210394720212,35236802303,qA2,qA9,140263114808]⟩,⟨[Xap,X0,X1a,X9,X6,Xe,X4,Xa,X17,Xr,X1t,Xh,Xn,X7o,X18,X67,X2d,X7m],[20,qF3,qE3,210394592212,qH4,qE8,qE4,qD6,70132277404,280525589616,qI5,38947800768,-210394752212,qI0,qE7,qF0,qE9,qB7]⟩,⟨[Xap,X0,X1x,X1,X12,X6,X4,Xk,Xq,X1t,Xh,Xn,X2x,Xj,X28,X3e,Xs8,Xw1],[4,qB0,qB4,365851048624,278980733000,qB2,qB5,84032899684,42233445704,541989277072,77766542296,-293316115004,-55739127533,qB3,qC7,qB6,14165995712,628092911404]⟩,⟨[Xap,X0,X1x,X9,X5,X6,X4,X1g,Xh,X15,Xn,X1l,X2x,Xj,X28,X3e,Xo,X9k],[12,qA4,qA2,41616665348,68240102556,qA7,qA3,10624496784,428240066556,151052779868,494354543568,518426826472,-82221408327,qA8,qL7,qA9,149251305852,128002312284]⟩,⟨[Xap,X0,X1x,X5,X6,X4,X1g,Xh,X15,Xn,X1l,X2x,Xj,X3e,Xo,Xy4,X2h,X2q4],[12,qA4,qA2,459159096588,qA7,qA3,qC9,819159060588,120348120064,377783198412,408102775376,-33306676839,qA8,qA9,qR0,176917043772,532466666516,qM0]⟩,⟨[Xap,X0,X1x,Xd,X6,X4,X15,Xn,Xu,X2u,X1l,X2x,Xj,X28,X3e,Xo,Xs8,X32],[12,qA4,qA2,56382679116,qA7,qA3,226747320278,763936151934,75904321221,32897983209,qI6,-167217382599,qA8,qC9,qA9,128002312284,42497987136,525842913584]⟩,⟨[Xap,X0,X1x,X12,X6,X4,X1g,Xk,Xq,X1t,Xh,Xn,X2x,Xj,X28,X3e,Xom,Xw1],[332,880433707656,535699364596,8521358894040,8278164126936,551176060192,365851048624,10633241160012,4968780187928,21570642885040,4991218816072,-12638003989364,-1699539196247,180082231188,97256808796,91862671276,287626550400,22863627756612]⟩,⟨[Xap,X0,X1x,X5,X6,X4,X1g,Xh,X15,Xn,X1l,X2x,Xj,X3e,Xo,Xom,Xi9,X2h],[12,qA4,qA2,370700574702,qA7,qA3,qC9,730700538702,90861946102,200866154640,172213383680,-33306676839,qA8,qA9,qR0,qM0,88458521886,473494318592]⟩,⟨[Xap,X0,X1x,X6,X4,X1g,Xn,X1l,X2x,Xj,X28,X3e,Xo,Xom,X32,Xi,X2ae,Xrn],[632,1676006335056,1019765055496,15758432916336,1049226716992,576169012656,-1333958270964,4385670021960,2445714824703,342807138888,305409800264,174871109176,7893793138936,66448728128,9982437632144,18959998104000,3437176284940,26572579494676]⟩,⟨[Xap,X0,X1x,X6,X4,X15,Xn,X1l,X2x,Xj,X28,X3e,Xo,Xi9,X1l8,X32,Xi,Xrn],[8,qM1,qM2,qL0,qM3,192056337552,617629694052,556319943768,-98497280379,qN8,11159225480,qN9,85334874856,qE1,28331991424,347589422144,239999976000,51923898748]⟩,⟨[Xap,X0,X1x,X6,X4,X1g,Xh,Xn,X1l,X2x,Xj,X28,X3e,Xo,X1pf,Xrn,Xi,X2ae],[664,1760867415312,1071398729192,16556328253872,1102352120384,731702097248,9982437632144,-2412380222116,2585969743144,2316828546659,360164462376,194513617592,183725342552,8546198807544,575253100800,22863627756612,9937560375856,4116650407324]⟩,⟨[Xap,X0,X1x,X5,Xd,X6,X4,X1g,Xh,X1l,X2x,Xj,X3e,Xsu,Xo,Xi9,Xrn,X3pu],[4,qB0,qB4,32704912132,49443686352,qB2,qB5,qC7,103261213780,44642952936,5636620607,qB3,qB6,47813122444,qO6,qC7,66955384880,qN7]⟩]
private theorem K9:FQ.allOk 17 Cp=true:=by decide +kernel
@[reducible] private noncomputable def Cq:List FQ.C:=[⟨[Xap,X0,X1x,X5,X6,X4,X1g,Xh,X15,Xn,X1l,X2x,Xj,X3e,Xo,Xi9,X1pf,X2h],[12,qA4,qA2,370700574702,qA7,qA3,qC9,730700538702,90861946102,200866154640,172213383680,-33306676839,qA8,qA9,qR0,88458521886,qM0,473494318592]⟩,⟨[Xap,X0,X1x,X4,X1g,X1l,X2x,Xj,X28,X3e,Xsu,Xo,Xi9,X1pf,Xrn,Xi,X32,X2m],[316,838003167528,509882527748,524613358496,387821423520,3526793281944,657164959713,171403569444,52967982940,87435554588,2929748946036,4146370403852,652661338220,432172032832,7831938586640,9479999052000,7522020093340,7879216458168]⟩,⟨[Xap,X0,X1x,X6,X4,X1l,X2x,Xj,X28,X3e,Xsu,Xo,Xi9,Xrn,Xi,X3pv,X32,Xak],[4,qB0,qB4,217829474976,qB5,44642952936,10247576927,qB3,qJ2,qB6,29369297164,49750435284,10190569060,122286860720,119999988000,qH2,89428344820,118092557784]⟩,⟨[Xap,X0,X1x,X9,X1,X6,X4,Xr,Xn,X1l,X2x,Xj,X28,X3e,X41,X2ci,X3pw,X9z],[40,106076350320,64542092120,849342652980,3568946471472,997369171920,66406754240,1199999880000,350657867020,1147745263400,263563478935,21696654360,70131573404,11067791720,801996397728,199001741136,qE1,3857236857220]⟩,⟨[Xap,X0,X1x,X5,X6,X4,X17,Xh,Xn,X2u,X1l,X2x,Xj,X28,X3e,X9k,X2ci,Xjr],[8,qM1,qM2,1084763484484,qL0,qM3,85334874856,1324763460484,55796127400,380186494628,1721624139184,-433272007001,qN8,11159225480,qN9,408857386636,28331991424,1287175007740]⟩,⟨[Xap,X0,X1x,X9,X1,X6,X4,Xr,Xn,X1l,X2x,Xj,X28,X3e,X41,X7m,X2ci,X9z],[8,qM1,qM2,155533084592,576169012656,qL0,qM3,239999976000,41460681396,172207268664,45544972785,qN8,11159225480,qN9,154665101144,qE1,28331991424,628092911404]⟩,⟨[Xap,X0,X1x,X9,X1,X6,X4,X1g,Xr,Xn,X1l,X2x,Xj,X28,X3e,X41,X7m,X9z],[8,qM1,qM2,127201093168,16612182032,qL0,qM3,7082997856,239999976000,-15203301452,58879302968,31378977073,qN8,4076227624,qN9,140499105432,42667437428,344772997164]⟩,⟨[Xap,X0,X1x,X5,X6,X4,X1g,X17,Xh,Xn,X2u,X1l,X2x,Xj,X28,X3e,X109,X1l8],[1132,3001960714056,1826541206996,3160436034976,28225547565336,1879311144992,908619045020,13892122882164,37120432638976,4260675847020,9373488674644,58649262073504,-8505220731679,614015318388,670411360400,313218505676,20699372253936,374500606416]⟩,⟨[Xap,X0,X1x,X5,Xd,X6,X4,X1g,X17,Xh,Xn,X2u,X1l,X2x,Xj,X3e,X109,X1pf],[4,qB0,qB4,94080684272,134082272080,qB2,qB5,qC7,qO6,79998400192,qC7,12275154428,104902796128,-11102225613,qB3,qB6,71247502352,qN7]⟩,⟨[Xap,X0,X1x,X5,Xd,X6,X4,X2,Xh,Xn,X1l,X2x,Xj,Xb,X5p,X3u,X3e,X1be],[20,qF3,qE7,5400133104108,2594868887948,qN1,qE4,175328933510,2353290235100,1753289815100,3729794394880,-701030894705,qE3,134566657270,1051973921060,70131589404,qF0,qN2]⟩,⟨[Xap,X0,X1x,X5,X6,X4,X2,Xh,X15,Xn,X1l,X2x,Xj,Xb,X3u,X3e,Xsu,Xs1],[8,qM1,qM2,54830268015,qL0,qM3,70131573404,294830244015,33670899517,223184573600,400971455004,-55682127666,qN8,qO6,qC7,qN9,161422387306,66375747649]⟩,⟨[Xap,X0,X1x,X6,X4,X2,Xh,Xn,X1l,X2x,Xj,Xb,X6c,X3u,X3e,Xi,Xi9,X2h],[12,qA4,qA2,qA7,qA3,qD8,290726318196,qN3,qL1,qM9,qA8,qD2,181723892204,qE6,qA9,69273645804,qN2,322844774612]⟩,⟨[Xap,X0,X1x,X6,X4,X2,Xn,X1l,X2x,Xj,Xb,X5p,X3e,Xsu,Xv8,Xi,Xi9,X32],[4,qB0,qB4,qB2,qB5,qD0,-10131515404,24379922128,56999867,qB3,qD5,10131547404,qB6,39736995192,qC7,109868440596,20263062808,109868568596]⟩,⟨[Xap,X0,X1x,Xd,X6,X4,X8,Xh,Xn,Xu,X1l,X2x,Xj,X3u,X3e,X1j,X75,Xo],[12,qA4,qA2,322844774612,qA7,qA3,qM0,qK9,qN3,181723892204,qL1,qM9,qA8,qE6,qA9,-839345815216,69358777096,210394720212]⟩,⟨[Xap,X0,X1x,Xc,X6,X4,X2,X15,Xn,X1l,X2x,Xj,Xb,X34,X6b,X3e,Xi,X5b],[12,qA4,qA2,730042139513,qA7,qA3,qD8,174556137202,502165242600,qL1,qM9,qA8,qD2,239808982701,qE6,qA9,767197328901,qG3]⟩,⟨[Xap,X0,X1x,Xc,X6,X4,X2,Xn,X1l,X2x,Xj,Xb,X34,X3e,Xi,Xmz,X5p,Xxf],[12,qA4,qA2,468207933710,qA7,qA3,qD8,qN3,qL1,qM9,qA8,qD2,327087051302,qA9,505363123098,qN2,181723892204,qE6]⟩]
private theorem Ka:FQ.allOk 17 Cq=true:=by decide +kernel
@[reducible] private noncomputable def Cr:List FQ.C:=[⟨[Xap,X0,X1x,X4,X2,Xn,X2u,X1l,X2x,Xj,Xb,X34,X3e,Xi,X8a,X2cj,X2m,X25],[4,qB0,qB4,qB5,qD0,-27898063700,41460681396,154689551120,-30845296103,qB3,qD5,7065862196,qB6,182861977596,qG1,12016929080,qB2,78751283328]⟩,⟨[Xap,X0,X1x,Xc,X6,X4,X2,X1t,Xn,X2x,Xj,Xb,X3e,Xi,X8a,X1h3,X11h,X3px],[4,qB0,qB4,690523740320,qB2,qB5,qD0,157987995144,-101315474040,76043613397,qB3,qD5,qB6,322630936080,10131547404,335130322756,709208350280,14683482068]⟩,⟨[Xap,X0,X1x,Xc,X1,X6,X4,X2,Xn,X1l,X2x,Xj,Xb,X3e,Xi,X8a,X11h,X3py],[8,qM1,qM2,123447552408,29366964136,qL0,qM3,70131573404,-14335446004,60615013864,31595940935,qN8,qO6,qN9,351592230800,qC7,349112274404,41460681396]⟩,⟨[Xap,X0,X1x,X6,X4,X2,X1t,Xn,X2u,X2x,Xj,Xb,X3e,Xi,X1h3,X11h,X3pz,X3q0],[10,26519087580,16135523030,249342292980,16601688560,87664466755,178261200256,-165197386106,10131547404,28777431939,5424163590,67283328635,2766947930,299999970000,144934291298,114539729086,13949031850,165197386106]⟩,⟨[Xap,X0,X1x,Xc,X4,X1g,X2,Xn,X2u,X1l,X2x,Xj,Xb,X34,X3e,Xi,X1um,X2m],[4,qB0,qB4,20269730076,qB5,qC7,qD0,qC7,12275154428,104902796128,-11102225613,qB3,qD5,57171877540,qB6,177171865540,71247502352,qB2]⟩,⟨[Xap,X0,X1x,X5,Xd,X6,X4,X2,Xh,X15,Xn,X1l,X2x,Xj,Xb,X55,X56,X3e],[12,qA4,qA2,qL2,qM4,qA7,qA3,qD8,1197714927308,qL3,qI7,qI6,-167217382599,qA8,qD2,qC8,qC9,qA9]⟩,⟨[Xap,X0,X1x,Xc,X5,X6,X4,X2,Xh,X15,Xn,X1l,X2x,Xj,Xb,X55,X56,X3e],[12,qA4,qA2,qM4,qL2,qA7,qA3,qD8,1297375192320,qL3,qI7,qI6,-167217382599,qA8,qD2,qC8,qC9,qA9]⟩,⟨[Xap,X0,X1a,X1x,X5,Xd,X6,X4,X1g,Xq,Xh,X15,Xn,Xu,X1l,X7h,X28,X3e],[4,qB0,qB3,qB4,93915579996,43017694788,qB2,qB5,qH2,16583478428,116312472492,52711925908,155284367284,9500480572,144363983872,27407136109,qJ2,qB6]⟩,⟨[Xap,X0,X1a,X1x,X5,Xd,X6,X4,X2,Xh,Xn,Xu,X1l,X7h,Xb,X5p,X3u,X3e],[12,qA4,qA8,qA2,700628261024,253485997516,qA7,qA3,qD8,288322989980,qN3,qN2,qL1,83523191499,qD2,69358777096,qE6,qA9]⟩,⟨[Xap,X0,X1a,X1x,Xc,X6,X4,X1g,X2,Xh,Xn,X2u,X1l,X7h,Xb,X34,X6b,X3e],[396,1050155868168,214796878164,638966711988,16414431268072,9873954802008,657426866976,18025393620,3471512883498,17478323975296,-2653755944580,3780150373044,14232741943680,2702189138607,2664419813946,254762486896,267178133820,109571138028]⟩,⟨[Xap,X0,X1a,X1x,X5,Xd,X6,X4,X2,Xh,X15,Xn,X1l,X7h,Xb,X55,X56,X3e],[12,qA4,qA8,qA2,qL2,qM4,qA7,qA3,qD8,1197714927308,qL3,qI7,qI6,qS5,qD2,qC8,qC9,qA9]⟩,⟨[Xap,X0,X1a,X1x,Xc,X5,X6,X4,X2,Xh,X15,Xn,X1l,X7h,Xb,X55,X56,X3e],[12,qA4,qA8,qA2,qM4,qL2,qA7,qA3,qD8,1297375192320,qL3,qI7,qI6,qS5,qD2,qC8,qC9,qA9]⟩,⟨[Xap,X0,X1a,X1x,X5,Xd,X6,X4,X1g,Xq,Xh,X15,Xn,Xu,X1l,Xc3,X28,X3e],[4,qB0,qB3,qB4,93915579996,43017694788,qB2,qB5,qH2,16583478428,116312472492,52711925908,155284367284,9500480572,144363983872,27407136109,qJ2,qB6]⟩,⟨[Xap,X0,X1a,X1x,X5,Xd,X6,X4,X2,Xh,Xn,Xu,X1l,Xc3,Xb,X5p,X3u,X3e],[12,qA4,qA8,qA2,700628261024,253485997516,qA7,qA3,qD8,288322989980,qN3,qN2,qL1,83523191499,qD2,69358777096,qE6,qA9]⟩,⟨[Xap,X0,X1a,X1x,Xc,X6,X4,X1g,X2,Xh,Xn,X2u,X1l,Xc3,Xb,X34,X6b,X3e],[396,1050155868168,214796878164,638966711988,16414431268072,9873954802008,657426866976,18025393620,3471512883498,17478323975296,-2653755944580,3780150373044,14232741943680,2702189138607,2664419813946,254762486896,267178133820,109571138028]⟩,⟨[Xap,X0,X1a,X1x,X5,Xd,X6,X4,X2,Xh,X15,Xn,X1l,Xc3,Xb,X55,X56,X3e],[12,qA4,qA8,qA2,qL2,qM4,qA7,qA3,qD8,1197714927308,qL3,qI7,qI6,qS5,qD2,qC8,qC9,qA9]⟩]
private theorem Kb:FQ.allOk 17 Cr=true:=by decide +kernel
@[reducible] private noncomputable def Cs:List FQ.C:=[⟨[Xap,X0,X1a,X1x,Xc,X5,X6,X4,X2,Xh,X15,Xn,X1l,Xc3,Xb,X55,X56,X3e],[12,qA4,qA8,qA2,qM4,qL2,qA7,qA3,qD8,1297375192320,qL3,qI7,qI6,qS5,qD2,qC8,qC9,qA9]⟩,⟨[Xap,X1a,X1x,X1,X6,X4,Xa,X8,X1g,Xk,Xq,Xh,X15,Xn,Xu,X93,X1s,X4q],[72,39053977848,116175765816,822768540738,1795264509456,119532157632,99920030517,146744194464,512998803,420106114020,560824811764,1040404171684,142258558153,-133536138502,139692700138,-223470787344,-190937430576,19922025096]⟩,⟨[Xap,X1a,X1x,X1,X6,X4,Xa,X8,X1g,Xk,Xq,Xh,X15,Xn,Xu,Xad,X2n,X4q],[72,39053977848,116175765816,822768540738,1795264509456,119532157632,99920030517,146744194464,512998803,420106114020,560824811764,1040404171684,142258558153,-133536138502,139692700138,-159824977152,63645810192,19922025096]⟩,⟨[Xap,X1a,X1x,X1,X6,X4,Xa,X8,X1g,Xk,Xq,Xh,X15,Xn,Xu,Xfm,Xdz,X4q],[72,39053977848,116175765816,822768540738,1795264509456,119532157632,99920030517,146744194464,512998803,420106114020,560824811764,1040404171684,142258558153,-133536138502,139692700138,32533356768,190937430576,19922025096]⟩]
private theorem Kn:FQ.allOk 17 Cs=true:=by decide +kernel
@[reducible] private noncomputable def Ct:List FQ.C:=[⟨[Xap,X0,X9,X5,X6,X4,Xa,X8,Xk,Xq,X1t,Xh,Xv,X1d,Xj,Xea,X3n,Xzs,X67],[20,qF3,qS6,800000,qN1,qE4,qD6,qE9,qF2,qB7,qI5,qS7,1139997340,qE8,qE3,qE7,qD7,qD7,qF0]⟩,⟨[Xap,X0,X9,X5,X6,X4,Xa,X8,Xk,Xq,X1t,Xh,Xv,X1d,Xa0,X18,X3n,Xzt,Xbj],[20,qF3,qS6,800000,qN1,qE4,qD6,qE9,qF2,qB7,qI5,qS7,1139997340,qE8,qE3,qE7,qD7,qD7,qF0]⟩,⟨[Xap,X0,X9,X5,X6,X4,Xa,X8,Xk,Xq,X1t,Xh,Xv,X1d,Xa0,X5v,X3n,X12f,X11g],[20,qF3,qS6,800000,qN1,qE4,qD6,qE9,qF2,qB7,qI5,qS7,1139997340,qE8,qE3,qE7,qD7,qD7,qF0]⟩,⟨[Xap,X0,X9,Xg,X6,X4,Xa,X8,Xk,Xq,X1t,Xh,Xv,X1d,X3o,Xnw,Xwp,X3n,X21d],[3,7955726274,26727032109,60000,74802687894,4980506568,4184709555,qL7,25016191779,25871623944,18261033186,10674326838,170999601,8623882648,9479254813,1627249077,4840656909,6467905986,830084379]⟩,⟨[Xap,X9,X12,X6,X4,Xa,X8,Xk,Xq,X42,Xh,Xv,X1d,Xea,Xnw,Xwp,X8q,X2rp,X3n],[20,qS6,800000,qN1,qE4,qD6,qE9,280523989616,210393952212,qF3,qS7,1139997340,qE8,1588476907,qE3,30682569153,qS4,qF0,qD7]⟩]
private theorem Km:FQ.allOk 18 Ct=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgi:MixRules62 .aux 256 ⟨30000003000,5065773702,-29999997000,-56999867,17589901218,-17532885351,-57007867,0,2651908758,30000005000,1394903185,2038113812,-11160738234,1660168856,542416359,1613552303,0⟩ 276694793:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hv.1
  have x:=h.q.hL
  have y:=h.q.hv.2
  have o:=h.q.hX
  have u2:=h.q.he.1
  have u5:=h.limit
  have u9:=h.pay.floor
  have v3:=h.q.hr
  have v5:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,v1,v7,y0⟩|⟨m,v1⟩|⟨m,v1⟩|⟨m,v1⟩|⟨m,v1⟩
  ·have fee73:=uo5 (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases fee73 with ⟨n,u7,v2,v4⟩|⟨n,u7,v2,v4,v8⟩;exact l0 K8 0 ζ s h.q.hi h.bi h.cz v5 h.pay.pole.1 h.oddLimit un ue yn ezr erz m v1 v7 v4;exact l0 K8 1 ζ s h.q.hi h.bi v5 h.pay.pole.1 h.oddLimit un ue yn ezr erz m v1 v7 v4 v8
  ·have fee73:=ukU (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with n|⟨n,u7⟩|n;exact FQ.f8 Kf 0 u2 t y h.b0 h.so az hz.hw m n;rcases h.cash67 with l|⟨l,u1⟩;exact f0 Yj 0 n l;rcases fee73 with ⟨d,j⟩|⟨d,j,u6⟩;exact j0 K6 0 ζ s x o u2 t y v3 h.bi h.cz u9 av ezr erz m u1 j;exact j0 K6 1 ζ s x o u2 t y v3 h.bi u9 av ezr erz m u1 j u6;rcases h.ucJ with ⟨l,u1⟩|⟨l,u1⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩;rcases h.cash67 with d|⟨d,j⟩;exact f0 Yj 0 l d;rcases fee73 with ⟨u3,u8⟩|⟨u3,u8,v9⟩;exact j0 K6 2 ζ s x o u2 t y h.bi h.cz um ezr erz az m n j u8;exact j0 K6 3 ζ s x o u2 t y h.bi um ezr erz az m n j u8 v9;rcases fee73 with ⟨d,j⟩|⟨d,j,u6⟩;exact j0 K6 4 ζ s x o t y h.bi h.cz u5 ut ez ezr m n l u1 j;exact j0 K6 5 ζ s x o t y h.bi u5 ut ez ezr m n l u1 j u6;rcases fee73 with ⟨d,j⟩|⟨d,j,u6⟩;rcases h.ucM with u3|u3|u3|u3|⟨u3,u8⟩|u3|u3|u3;exact f0 Yj 1 l u3;exact FQ.f3 Y1c 0 u1 u3;exact j0 K6 6 ζ s x o u2 t y v3 h.bi h.cz ut erz m l u0 j u3;obtain v6|v6:=step53 p 351;obtain v0|v0:=h.byR74 21;exact FQ.f8 Kf 1 u2 t y u5 hz.hw m u3 v6 v0;exact j0 K6 7 ζ s x o u2 t h.bi h.cz u9 ut ez erz az m l j v0;obtain v0|v0:=h.byR74 21;exact j0 K6 8 ζ s x o u2 t h.bi h.cz u5 ut ez erz m l j u3 v0;exact j0 K6 9 ζ s x o u2 y h.bi h.cz u9 ut erz az m l j v6 v0;exact j0 K6 10 ζ s x o u2 t y v3 h.bi h.cz u5 ut m l j u3 u8;exact j0 K6 11 ζ s x o u2 t y h.bi h.cz ut erz az m l u4 j u3;exact j0 K6 12 ζ s x o u2 t y v3 h.bi h.cz u5 ut erz m l j u3;exact j0 K6 13 ζ s x o u2 t y v3 h.bi h.cz u5 ut erz m l j u3;exact j0 K6 14 ζ s x o u2 t y h.bi u9 ut erz m n l u0 j u6;rcases fee73 with ⟨d,j⟩|⟨d,j,u6⟩;exact j0 K6 15 ζ s x o t y h.bi h.cz u5 re ut ez m n l u0 j;exact j0 K7 0 ζ s x o t y h.bi u5 re ut ez m n l u0 j u6;rcases fee73 with ⟨d,j⟩|⟨d,j,u6⟩;exact j0 K7 1 ζ s x o t y h.bi h.cz ut ez erz az m l u4 u0 j;exact j0 K7 2 ζ s x o t y h.bi ut ez erz az m l u4 u0 j u6;rcases fee73 with ⟨d,j⟩|⟨d,j,u6⟩;exact j0 K7 3 ζ s x o t y h.bi h.cz u5 ut ez ezr m n l u0 j;exact j0 K7 4 ζ s x o t y h.bi u5 ut ez ezr m n l u0 j u6;rcases fee73 with ⟨d,j⟩|⟨d,j,u6⟩;exact j0 K7 5 ζ s x o t y h.bi h.cz u5 ut ez ezr m n l u0 j;exact j0 K7 6 ζ s x o t y h.bi u5 ut ez ezr m n l u0 j u6
  ·have fee73:=uih (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with n|⟨n,u7⟩|n
   ·exact FQ.f8 Kf 2 u2 t y h.b0 h.so az hz.hw m n
   ·rcases h.cash67 with l|⟨l,u1⟩
    ·exact f0 Yj 0 n l
    ·rcases fee73 with ⟨d,j⟩
     ·exact j0 K7 7 ζ s x o u2 t y v3 h.bi h.cz u9 av ezr erz m u1 j
   ·rcases h.ucJ with ⟨l,u1⟩|⟨l,u1⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩
    ·rcases h.cash67 with d|⟨d,j⟩
     ·exact f0 Yj 0 l d
     ·rcases fee73 with ⟨u3,u8⟩
      ·exact j0 K7 8 ζ s x o u2 t y h.bi h.cz um ezr erz az m n j u8
    ·rcases fee73 with ⟨d,j⟩
     ·exact j0 K7 9 ζ s x o t y h.bi h.cz u5 ut ez ezr m n l u1 j
    ·rcases fee73 with ⟨d,j⟩
     ·exact j0 K7 10 ζ s x o u2 t y h.bi h.cz u9 ut erz m n l u0 j
    ·rcases fee73 with ⟨d,j⟩
     ·exact j0 K7 11 ζ s x o t y h.bi h.cz u5 re ut ez m n l u0 j
    ·rcases fee73 with ⟨d,j⟩
     ·exact j0 K7 12 ζ s x o t y h.bi h.cz ut ez erz az m l u4 u0 j
    ·rcases fee73 with ⟨d,j⟩
     ·exact j0 K7 13 ζ s x o t y h.bi h.cz u5 ut ez ezr m n l u0 j
    ·rcases fee73 with ⟨d,j⟩
     ·exact j0 K7 14 ζ s x o t y h.bi h.cz u5 ut ez ezr m n l u0 j
  ·have fee73:=uiS (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with n|⟨n,u7⟩|n
   ·exact FQ.f8 Kf 3 u2 t y h.b0 h.so az hz.hw m n
   ·rcases h.cash67 with l|⟨l,u1⟩
    ·exact f0 Yj 0 n l
    ·rcases fee73 with ⟨d,j⟩
     ·exact j0 K7 15 ζ s x o u2 t y h.q.ha h.bi h.cz u9 av ezr erz m u1 j
   ·rcases h.ucJ with ⟨l,u1⟩|⟨l,u1⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩
    ·rcases h.cash67 with d|⟨d,j⟩
     ·exact f0 Yj 0 l d
     ·rcases fee73 with ⟨u3,u8⟩
      ·exact j0 Kc 0 ζ s x o u2 t y h.bi h.cz um ezr erz az m n j u8
    ·rcases fee73 with ⟨d,j⟩
     ·exact j0 Kc 1 ζ s x o t y h.bi h.cz u5 ut ez ezr m n l u1 j
    ·rcases fee73 with ⟨d,j⟩
     ·exact j0 Kc 2 ζ s x o u2 t y h.bi h.cz u9 ut erz m n l u0 j
    ·rcases fee73 with ⟨d,j⟩
     ·exact j0 Kc 3 ζ s x o t y h.bi h.cz u5 re ut ez m n l u0 j
    ·rcases fee73 with ⟨d,j⟩
     ·exact j0 Kc 4 ζ s x o t y h.bi h.cz ut ez erz az m l u4 u0 j
    ·rcases fee73 with ⟨d,j⟩
     ·exact j0 Kc 5 ζ s x o t y h.bi h.cz u5 ut ez ezr m n l u0 j
    ·rcases fee73 with ⟨d,j⟩
     ·exact j0 Kc 6 ζ s x o t y h.bi h.cz u5 ut ez ezr m n l u0 j
  ·have fee73:=ums (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases fee73 with ⟨n,u7,v2⟩|⟨n,u7,v2⟩|⟨n,u7⟩;exact q0 Ko 0 ζ s x h.q.he.2 h.q.hi h.bi h.cz v5 ut uv uk ez kwz m u7 v2;exact q0 Ko 1 ζ s x o h.q.he.2 h.q.hi h.bi v5 ut uv uk ez kwz m u7 v2;exact q0 Ko 2 ζ s x o h.q.he.2 h.q.hi h.bi h.cz v5 ut uv uk ez kwz n u7
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hL
  have y:=h.q.hX
  have o:=h.pay.pos
  have u0:=h.pay.pole.1
  have u1:=h.q.hv.2
  have u6:=h.q.hi
  have u7:=h.q.he.1
  have v1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,u5⟩|⟨j,u5⟩|⟨j,u5,v0⟩|⟨j,u5,v0⟩|⟨j,u5⟩
  ·have fee73:=uib.low mix j
   rcases hf with l|l
   ·rcases fee73 with ⟨m,d⟩
    ·exact j0 Kc 7 ζ t y u1 h.bi h.so h.cz o u0 ut uv cm hg ie j l d
   ·rcases fee73 with ⟨m,d⟩
    ·exact l0 K8 2 ζ t y u7 u6 h.bi h.so h.cz o u0 un av cm hg ie j l d
  ·have fee73:=uib.one mix j (by decide)
   rcases hf with l|l
   ·rcases h.far1 hg more j with m|m
    ·rcases fee73 with ⟨n,s,u8⟩
     ·exact j0 Kc 8 ζ t u1 h.bi h.so h.cz o u0 ut uv cm hg ie j l m u8
    ·rcases h.bucket hg with n|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩
     ·exact f0 Yj 2 m n
     ·rcases fee73 with ⟨u2,u3,x⟩
      ·exact j0 Kc 9 ζ t y u1 h.bi h.so h.cz o u0 ut uv ie j l m s x
     ·rcases fee73 with ⟨u2,u3,x⟩
      ·exact j0 Kc 10 ζ t y u1 h.bi h.so h.cz o u0 ut uv ie j l n s x
     ·rcases fee73 with ⟨u2,u3,x⟩
      ·exact j0 Kc 11 ζ t y u1 h.bi h.so h.cz o u0 ut uv ie j l n s x
   ·rcases h.far1 hg more j with m|m
    ·rcases fee73 with ⟨n,s,u8⟩
     ·exact l0 K8 3 ζ t u7 u6 h.bi h.so h.cz o u0 un av cm hg ie j l m u8
    ·rcases h.bucket hg with n|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩
     ·exact f0 Yj 2 m n
     ·rcases fee73 with ⟨u2,u3,x⟩
      ·exact l0 K8 4 ζ t y u7 u6 h.bi h.so h.cz o u0 un av ie j l m s x
     ·rcases fee73 with ⟨u2,u3,x⟩
      ·exact l0 K8 5 ζ t y u7 u6 h.bi h.so h.cz o u0 un av ie j l n s x
     ·rcases fee73 with ⟨u2,u3,x⟩
      ·exact l0 K8 6 ζ t y u7 u6 h.bi h.so h.cz o u0 un av ie j l n s x
  ·have fee73:=uib.middle mix j (by decide) hp
   rcases id hp with l|⟨l,u4⟩|l;exact FQ.f3 Y1c 1 j l;rcases fee73 with ⟨m,d,u9⟩|⟨m,d⟩;exact j0 Kc 12 ζ y u6 h.bi h.cz o ut uv cm hg ie ef gr her l u4 u9;exact FQ.f3 Y1c 2 l m;rcases fee73 with ⟨m,d,u9⟩|⟨m,d⟩;exact FQ.f3 Y1c 3 l m;exact l0 K8 7 ζ t y h.q.hv.1 u1 h.bi h.cz v1 um ut av cm ie gr her hw l d
  ·have fee73:=uib.high mix j (by decide) (by decide)
   rcases fee73 with ⟨l,u4⟩
   ·exact l0 K8 8 ζ t y h.q.hv.1 u1 h.bi h.cz v1 um ut av cm ie gr her hw j u4
  ·have fee73:=uib.high mix j (by decide) (by decide)
   rcases fee73 with ⟨l,u4⟩
   ·exact l0 K8 9 ζ t y h.q.hv.1 u1 h.bi h.cz v1 um ut av cm ie gr her hw j u4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.pay.pos
  have d:=h.q.hc
  have u0:=h.q.he.1
  have u2:=h.q.hi
  have u5:=h.pay.pole.1
  have u8:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,auxSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,n⟩:=mixCell
     exact FQ.f18 Km 0 ζ d u0 h.q.hv.1 h.bi h.cz s u5 un av hg ie hk hs hL hX j l n
    ·rcases uca nuq with m|⟨m,o⟩
     ·have l:=j
      obtain ⟨x,u1⟩:=mixCell
      exact l0 K8 10 ζ d u2 u8 h.bi h.cz s ut uv hg ie hk hs hL hX j x u1
     ·have l:=j
      obtain ⟨x,u1⟩:=mixCell
      exact FQ.f2 Kg 0 hg o x
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,n,u3,u6⟩:=mixCell
     exact FQ.f18 Km 1 ζ d u0 h.q.hv.1 h.bi h.cz s u5 un av hg ie hk hs wax1 wax2 j l u6
    ·rcases uca nuq with m|⟨m,o⟩
     ·have l:=j
      obtain ⟨x,u1,u7,u4⟩:=mixCell
      exact l0 K8 11 ζ d u2 u8 h.bi h.cz s ut uv hg ie hk hs wax1 wax2 j x u4
     ·have l:=j
      obtain ⟨x,u1,u7,u4⟩:=mixCell
      exact FQ.f2 Kg 1 hg o x
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,n,u3,u6⟩:=mixCell
     exact FQ.f18 Km 2 ζ d u0 h.q.hv.1 h.bi h.cz s u5 un av hg ie hk hs wax1 wax2 j l u6
    ·rcases uca nuq with m|⟨m,o⟩
     ·have l:=j
      obtain ⟨x,u1,u7,u4⟩:=mixCell
      exact l0 K8 12 ζ d u2 u8 h.bi h.cz s ut uv ie hk hs g0x0 wax1 wax2 j m u4
     ·have l:=j
      obtain ⟨x,u1,u7,u4⟩:=mixCell
      exact FQ.f2 Kg 2 hg o x
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,n,u3⟩:=mixCell
     exact FQ.f18 Km 3 ζ d u0 h.q.hr h.bi h.cz s u5 un av hg ie hk hs rv lmu xmu j u3
    ·have m:=j
     obtain ⟨l,n,u3⟩:=mixCell
     exact j0 Kc 13 ζ d u0 u2 h.bi h.cz s ut ur ie hk hs rv g0x0 wax0 wax1 u3
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain j|j:=nu2;exact FQ.f18 Km 4 ζ u0 h.q.ha h.bi h.cz s u5 un av cm ie hk hs hX lmu2 xmu2 g0x0 y2 j;rcases uca nuq2 with m|⟨m,o⟩;exact l0 K8 13 ζ u2 u8 h.bi h.cz s ut uv cm ie hk hs lmu2 xmu2 g0x0 y2 j m;rcases h.bucket hg with l|⟨l,n⟩|⟨l,n⟩|⟨l,n⟩;exact f0 Yj 2 g0x0 l;exact l0 K8 14 ζ u0 u2 h.bi h.cz s ut ur ie hk hs rv xmu2 g0x0 y2 m o n;exact l0 K8 15 ζ u0 u2 h.bi h.cz s ut ur ie hk hs rv xmu2 y2 m o l n;exact l0 K9 0 ζ u2 h.bi h.cz s u5 un ur cm ie hk hs rv xmu2 y2 m o n
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.hc
  have m:=h.q.hX
  have x:=h.q.hv.1
  have u9:=h.pay.floor
  have v0:=h.q.hv.2
  have v4:=h.q.hL
  have v5:=h.q.he.2
  have v7:=h.q.hi
  have y0:=high.w2
  have y1:=high.w5
  have y3:=h.pay.pos
  have y4:=h.pay.pole.1
  have y5:=h.q.he.1
  have y6:=h.q.ha
  have w0:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have both73:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[ubq,auxSpec,Mode53.spec,ubL,ubM] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact FQ.f8 Kf 4 x v0 y6 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Kf 5 x v0 y6 h.b0 h.so hg hw j wax0
   ·rcases fee73 with ⟨n,t,u5⟩
    ·exact l0 K9 1 ζ l m x h.so h.cz y3 y4 ut av hg ie la hw j wax0 wax1 u5
   ·rcases fee73 with ⟨n,t⟩
    ·exact l0 K9 2 ζ l v4 m y5 v7 h.bi h.so h.cz y3 y4 un av hg ie j wax0 t
   ·rcases fee73 with ⟨n,t,u5,u1⟩
    ·exact l0 K9 3 ζ l y5 v7 h.bi h.so h.cz y3 y4 un av hg ie j wax0 wax1 wax2 u1
   ·rcases fee73 with ⟨n,t,u5⟩
    ·obtain u4|u4:=ubS w0 (by decide) 89;exact l0 K9 4 ζ l v4 x h.bi h.cz y3 y4 un av hg ie la j wax0 wax1 u5 u4;rcases h.uCases with u6|⟨u6,v9,u7,w9,k0⟩;exact j0 Kc 14 ζ l v4 y5 v7 h.bi h.so h.cz y3 y4 ie g0x0 wax0 wax1 u5 u4 u6;exact l0 K9 5 ζ l v4 y5 h.bi h.so h.cz y3 um uv hg ie j wax0 wax1 u5 v9 u7
   ·rcases h.ubv high with ⟨n,t⟩|⟨n,t,u5,u1⟩|⟨n,t,u5,u1⟩|⟨n,t,u5,u1,y8⟩|⟨n,t,u5,u1,y8⟩
    ·rcases h.cash67 with u4|⟨u4,s⟩
     ·exact f0 Yj 0 n u4
     ·rcases fee73 with ⟨u6,v9,u7,_⟩
      ·obtain v1|v1:=ubS w0 (by decide) 84
       ·exact FQ.f6 Kl 0 v5 x v0 y6 hg lm v1
       ·rcases h.uCases with u2|⟨u2,w7,w1,k1,k2⟩
        ·obtain u3|u3:=h.byT74 87;obtain d|d:=step53 w 341;exact l0 K9 6 ζ l m v7 y6 h.bi h.cz un av hg ie j wax0 wax1 s u7 u3 d;obtain o|o:=step53 e 0;obtain u0|u0:=step53 T 341;obtain u8|u8:=ubS w0 (by decide) 85;exact FQ.f7 Kq 0 x y6 ie lm j d o u8;exact l0 K9 7 ζ l m y5 x h.bi h.cz u9 ie lm j g0x0 wax0 wax1 s u7 u2 u8;obtain u8|u8:=h.byT74 85;exact FQ.f2 Kg 3 u2 u0 u8;exact l0 K9 8 ζ l m x h.bi h.cz u9 ie lm j g0x0 wax0 wax1 u7 u2 d o u8;exact l0 K9 9 ζ l m v0 h.bi h.cz lm j y0 y1 g0x0 wax0 wax1 s u7 u2 u3 o;obtain d|d:=step53 a 0;obtain o|o:=step53 w 341;exact l0 K9 10 ζ l m y6 h.bi h.cz u9 un av hg ie j wax0 wax1 s u7 u3 o;exact FQ.f7 Kq 1 x ie lm j g0x0 v1 d o;obtain o|o:=h.byT74 88;obtain u0|u0:=step53 e 0;exact l0 K9 11 ζ l m x h.bi h.cz u9 ie lm j g0x0 wax0 wax1 u7 u2 u3 d u0;rcases h.vCases with u8|⟨u8,k3,k4,k5,w3,k6⟩;obtain v8|v8:=step53 p 283;obtain v2|v2:=step53 a 1;exact FQ.f10 Y1m 0 un lm j g0x0 wax0 s v1 o u0 v8 v2;obtain v6|v6:=ubS (ubj a) (by decide) 0;exact FQ.f2 Kg 4 ay v2 v6;obtain w4|w4:=step53 k 212;exact FQ.f8 Kf 6 x v0 ie lm j g0x0 wax0 w4;exact l0 K9 12 ζ l m h.bi h.cz u9 j g0x0 wax0 wax1 s u7 u2 u3 u0 u8 v2 w4;obtain v2|v2:=step53 k 212;exact FQ.f8 Kf 6 x v0 ie lm j g0x0 wax0 v2;exact l0 K9 13 ζ l m h.bi h.cz lm j g0x0 wax0 wax1 s u7 u2 d o u0 u8 v2;exact FQ.f2 Kg 5 un u3 w3;obtain u0|u0:=step53 k 212;exact FQ.f8 Kf 6 x v0 ie lm j g0x0 wax0 u0;rcases h.vCases with u8|⟨u8,k3,k4,k5,w3,k6⟩;obtain v8|v8:=step53 p 277;obtain v2|v2:=step53 T 356;obtain v6|v6:=step53 a 1;exact FQ.f11 Kr 0 x u9 un ie j g0x0 wax0 s u0 v8 v2 v6;exact l0 K9 14 ζ l m h.bi h.cz u9 ie j g0x0 wax0 wax1 s u7 u2 o u0 u8 v6;obtain v6|v6:=h.byT74 89;exact FQ.f2 Kg 6 u2 v2 v6;exact l0 K9 15 ζ l m x v0 h.bi h.cz u9 ie g0x0 wax0 wax1 u7 v1 u2 d u0 v6;obtain v2|v2:=step53 e 0;exact l0 Ka 0 ζ l m x h.bi h.cz u9 ie lm j g0x0 wax0 wax1 u7 u2 d o v2;obtain v6|v6:=step53 b 0;exact l0 Ka 1 ζ l m h.cz u9 g0x0 wax0 wax1 s u7 v1 u2 d o u0 u8 v2 v6;exact l0 Ka 2 ζ l m h.bi h.cz g0x0 wax0 wax1 s u7 v1 u2 d u0 u8 v8 v2 v6;exact FQ.f2 Kg 7 un o w3
        ·obtain u3|u3:=ubS w0 (by decide) 85;exact FQ.f6 Kl 1 v5 x v0 hg lm w1 u3;obtain d|d:=h.byT74 85;obtain o|o:=step53 p 305;obtain u0|u0:=step53 k 213;exact FQ.f11 Kr 1 x ie lm j y1 g0x0 wax0 s u2 d o u0;exact l0 Ka 3 ζ l m y5 v7 h.bi h.cz uv j g0x0 wax0 wax1 s u7 u2 d o u0;obtain u0|u0:=step53 k 213;exact l0 Ka 4 ζ l m x h.bi h.cz um ie j y1 g0x0 wax0 wax1 s u7 u3 d u0;exact l0 Ka 5 ζ l m y5 v7 h.bi h.cz uv j g0x0 wax0 wax1 s u7 u2 w1 d u0;obtain o|o:=step53 a 3;obtain u0|u0:=step53 k 213;exact FQ.f8 Kf 7 x ie lm j g0x0 wax0 u3 o u0;exact l0 Ka 6 ζ l m y5 v7 h.bi h.cz u9 uv j g0x0 wax0 wax1 s u7 u2 w1 u0;obtain u0|u0:=ubS (ubj a) (by decide) 1;exact FQ.f2 Kg 8 ay o u0;obtain u8|u8:=step53 r 172;exact FQ.f6 Kl 2 x hg ie lm u3 o u8;obtain v8|v8:=h.byT74 88;exact l0 Ka 7 ζ l m x h.bi h.cz u9 um ie j y1 g0x0 wax0 wax1 s u7 u8 v8;exact l0 Ka 8 ζ l m x v0 h.bi h.cz u9 um ie j y1 g0x0 wax0 wax1 u7 u8 v8
    ·rcases fee73 with ⟨u4,s,v3,_⟩
     ·obtain u6|u6:=ubS w0 (by decide) 84;exact FQ.f6 Kl 0 v5 x v0 y6 hg lm u6;obtain v1|v1:=step53 p 798;exact l0 Ka 9 ζ l m x v0 h.bi h.cz ut ie j g0x0 wax0 wax1 n u5 u1 v3 v1;rcases h.vCases with u2|⟨u2,w7,w1,k1,k2,k7⟩;obtain u3|u3:=step53 a 0;exact l0 Ka 10 ζ l m x h.bi h.cz ut ie lm j g0x0 wax0 wax1 n u1 v3 u6 u3;obtain d|d:=step53 e 0;exact l0 Ka 11 ζ l m h.bi h.cz ut ie j g0x0 wax0 wax1 n t u1 v3 u2 u3 d;exact l0 Ka 12 ζ l m h.bi h.cz ut j g0x0 wax0 wax1 n u5 v3 u6 v1 u2 u3 d;exact l0 Ka 13 ζ l m v0 h.bi h.cz y4 ie j y0 g0x0 wax0 wax1 u1 v3 u2 w7 k7
    ·rcases fee73 with ⟨u4,s,v3,_⟩
     ·rcases h.vCases with u6|⟨u6,v9,u7,w9,k0,k8⟩;rcases h.ueM high with ⟨v1,w6⟩|v1|⟨v1,w6,w8,y9⟩|⟨v1,w6,w8,y9⟩;exact f0 Yj 1 n v1;exact l0 Ka 14 ζ l m v5 h.bi h.cz ut lm j g0x0 wax0 wax1 n t u1 v3 u6 v1;exact l0 Ka 15 ζ l m v5 h.bi h.cz ut j g0x0 wax0 wax1 n t v3 u6 w6 w8 y9;obtain u2|u2:=ubS w0 (by decide) 104;obtain u3|u3:=step53 k 220;obtain d|d:=step53 b 0;obtain o|o:=step53 i 0;exact l0 Kb 0 ζ l m h.cz ut j y1 g0x0 wax0 wax1 n t v3 u6 y9 u3 d o;exact FQ.f3 Y1c 4 v5 t u6 o;exact FQ.f4 Y1i 0 v5 h.bi t u6 d;obtain d|d:=step53 p 324;exact l0 Kb 1 ζ l m v5 h.bi h.cz ut hg j wax0 wax1 n v3 u6 y9 u2 u3 d;obtain o|o:=step53 a 68;exact l0 Kb 2 ζ l m v5 v7 h.bi h.cz ut j g0x0 wax0 wax1 n v3 u6 y9 u3 o;exact l0 Kb 3 ζ l m h.bi h.cz ut hg j y1 wax0 wax1 n v3 u6 u2 u3 d o;obtain u3|u3:=step53 b 0;exact l0 Kb 4 ζ l m v5 h.cz u9 ut j y1 g0x0 wax0 wax1 n t v3 u6 u2 u3;exact FQ.f4 Y1i 0 v5 h.bi t u6 u3;exact FQ.f6 Kl 3 v5 v7 y0 u5 u6 v9
    ·rcases fee73 with ⟨u4,s,v3,_⟩
     ·exact l0 Kb 5 ζ l m x v0 h.bi h.cz ut ie lm j g0x0 wax0 wax1 n t u1 v3
    ·rcases fee73 with ⟨u4,s,v3,_⟩
     ·exact l0 Kb 6 ζ l m v5 x h.bi h.cz ut ie lm j g0x0 wax0 wax1 n t u1 v3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨n,t⟩|⟨n,t,u5,u1⟩|⟨n,t,u5,u1⟩|⟨n,t,u5,u1,y8⟩|⟨n,t,u5,u1,y8⟩
     ·rcases h.cash67 with u4|⟨u4,s⟩
      ·exact f0 Yj 0 n u4
      ·rcases fee73 with ⟨u6,v9⟩
       ·exact l0 Kb 7 ζ l v4 m x v0 h.bi h.cz u9 av ie lm j y0 g0x0 wax0 s v9
     ·rcases fee73 with ⟨u4,s⟩
      ·exact l0 Kb 8 ζ l v4 m x v0 h.bi h.cz ut ie j y0 g0x0 wax0 n u5 u1 s
     ·rcases fee73 with ⟨u4,s⟩
      ·exact l0 Kb 9 ζ l v4 m v5 h.bi h.cz u9 ut ie j y1 g0x0 wax0 n t u1 s
     ·rcases fee73 with ⟨u4,s⟩
      ·exact l0 Kb 10 ζ l v4 m x v0 h.bi h.cz ut ie lm j g0x0 wax0 n t u1 s
     ·rcases fee73 with ⟨u4,s⟩
      ·exact l0 Kb 11 ζ l v4 m v5 x h.bi h.cz ut ie lm j g0x0 wax0 n t u1 s
    ·rcases h.ubv high with ⟨n,t⟩|⟨n,t,u5,u1⟩|⟨n,t,u5,u1⟩|⟨n,t,u5,u1,y8⟩|⟨n,t,u5,u1,y8⟩
     ·rcases h.cash67 with u4|⟨u4,s⟩
      ·exact f0 Yj 0 n u4
      ·rcases fee73 with ⟨u6,v9⟩
       ·exact l0 Kb 12 ζ l v4 m x v0 h.bi h.cz u9 av ie lm j y0 g0x0 ge8 s v9
     ·rcases fee73 with ⟨u4,s⟩
      ·exact l0 Kb 13 ζ l v4 m x v0 h.bi h.cz ut ie j y0 g0x0 ge8 n u5 u1 s
     ·rcases fee73 with ⟨u4,s⟩
      ·exact l0 Kb 14 ζ l v4 m v5 h.bi h.cz u9 ut ie j y1 g0x0 ge8 n t u1 s
     ·rcases fee73 with ⟨u4,s⟩
      ·exact l0 Kb 15 ζ l v4 m x v0 h.bi h.cz ut ie lm j g0x0 ge8 n t u1 s
     ·rcases fee73 with ⟨u4,s⟩
      ·exact l0 Kn 0 ζ l v4 m v5 x h.bi h.cz ut ie lm j g0x0 ge8 n t u1 s
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   exact l0 Kn 1 ζ v4 m v7 h.bi h.cz y3 y4 u9 un av ie lm j y0 g0x0 g0x1 y2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   exact l0 Kn 2 ζ v4 m v7 h.bi h.cz y3 y4 u9 un av ie lm j y0 g0x0 g0x1 y2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   exact l0 Kn 3 ζ v4 m v7 h.bi h.cz y3 y4 u9 un av ie lm j y0 g0x0 g0x1 y2
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofG25663x289

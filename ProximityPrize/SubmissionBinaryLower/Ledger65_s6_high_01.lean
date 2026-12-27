import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG256Psi73psidx1098a0n0P
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
def w0:Int:=2481229291594
def w1:Int:=1658929512561
def w2:Int:=4041199346005
def w3:Int:=245398450376
def w4:Int:=4003837185050
def w5:Int:=47214045804800
def w6:Int:=1888561832192
def w7:Int:=12123598038015
def w8:Int:=736195351128
def w9:Int:=4976788537683
def wa:Int:=12011511555150
def wb:Int:=9442809160960
def wc:Int:=7443687874782
def wd:Int:=944280916096
def we:Int:=16864996597504
def wf:Int:=5700258203520
def wg:Int:=141642137414400
def wh:Int:=52810585887488
def wi:Int:=154000565472512
def wj:Int:=26405292943744
def wk:Int:=32105551147264
def wl:Int:=-17351524072910
def wm:Int:=41513787601280
def wn:Int:=5665685496576
def wo:Int:=50594989792512
def wp:Int:=17100774610560
def wq:Int:=25517890846720
def wr:Int:=96316653441792
def ws:Int:=79215878831232
def wt:Int:=209026747454976
def wu:Int:=8294647562805
def wv:Int:=1226992251880
def ww:Int:=20019185925250
def wx:Int:=12406146457970
def wy:Int:=28501291017600
def wz:Int:=20205996730025
def wA:Int:=57560527515648
def wB:Int:=33729993195008
def wC:Int:=207568938006400
def wD:Int:=179518456319232
def wE:Int:=72563272251136
def wF:Int:=203477654590720
def wG:Int:=55026181982464
def wH:Int:=124541362803840
def wI:Int:=17849885879808
def wJ:Int:=101774902696704
def wK:Int:=363027312927488
def wL:Int:=28328427482880
def wM:Int:=17351524072910
def wN:Int:=96954758422280
def wO:Int:=2095133547208
def wP:Int:=206071462171432
def wQ:Int:=158431757662464
def wR:Int:=69675582484992
def wS:Int:=34837791242496
def wT:Int:=15039349243648
def wU:Int:=67988225958912
def wV:Int:=885983623568
def wW:Int:=69945933204992
def wX:Int:=12241079202304
def wY:Int:=2798270041344
def wZ:Int:=21555769542560
def w00:Int:=93962766519040
def w01:Int:=1002578208624
def w02:Int:=236770251826176
def w03:Int:=265098679309056
def w04:Int:=78923417275392
def w05:Int:=18885618321920
def w06:Int:=-52054572218730
def w07:Int:=31709371470592
def w08:Int:=108378143701248
def w09:Int:=88716451836416
def w0a:Int:=593501001868800
def w0b:Int:=222315825694208
def w0c:Int:=417484232729098
def w0d:Int:=538555368957696
def w0e:Int:=310216727040000
def w0f:Int:=14164213741440
def w0g:Int:=41473237814025
def w0h:Int:=1010310862208
def w0i:Int:=62030732289850
def w0j:Int:=22091556609088
def w0k:Int:=101029983650125
def w0l:Int:=6134961259400
def w0m:Int:=100095929626250
def w0n:Int:=1752169865793920
def w0o:Int:=1180351145120000
def w0p:Int:=12823753148672
def w0q:Int:=66099664126720
def w0r:Int:=355749647254272
def w0s:Int:=73897284544256
def w0t:Int:=77887684833280
def w0u:Int:=80544072829184
def w0v:Int:=-26794333233870
def w0w:Int:=-108886432885034
def w0x:Int:=64211102294528
def w0y:Int:=37456708176506
def w0z:Int:=76553672540160
def w0A:Int:=80382999701610
def w0B:Int:=69704568581044
def w0C:Int:=206265864883580
def w0D:Int:=51619450970766
def w0E:Int:=103405575680000
def w0F:Int:=56656854965760
def w0G:Int:=69480608114432
def w0H:Int:=53489049048448
def w0I:Int:=2832842748288
def w0J:Int:=-428736547511710
def w0K:Int:=236070229024000
def w0L:Int:=39915177256110
def w0M:Int:=-209026747454976
def w0N:Int:=149826832706024
def w0O:Int:=13646347520384
def w0P:Int:=142342160216576
def w0Q:Int:=481898513991936
def w0R:Int:=560237008155648
def w0S:Int:=300773917879040
def w0T:Int:=575315406349056
def w0U:Int:=79349693416192
def w0V:Int:=99202037320576
def w0W:Int:=517866221056
def w0X:Int:=8049807437696
def w0Y:Int:=51060314883072
def w0Z:Int:=16099614875392
def w10:Int:=107251844758272
def w11:Int:=472140458048
def w12:Int:=208441824343296
def w13:Int:=236070229024
def w14:Int:=37265637017600
def w15:Int:=116099713378048
def w16:Int:=109467440853248
def w17:Int:=66974799628928
def w18:Int:=114188845433728
def w19:Int:=1842836069184
def w1a:Int:=49124913749120
def w1b:Int:=7543094272704
def w1c:Int:=6644539119616
def w1d:Int:=19760753824128
def w1e:Int:=12344797323136
def w1f:Int:=7519674621824
def w1g:Int:=2469630054643520
def w1h:Int:=5110472866812160
def w1i:Int:=4352463920727040
def w1j:Int:=698066706150080
def w1k:Int:=1320264647187200
def w1l:Int:=142506455088000
def w1m:Int:=85860417950848
def w1n:Int:=167160028261120
def w1o:Int:=166124295819008
def w1p:Int:=15199946183552
def w1q:Int:=212411964326
def w1r:Int:=11685838576334
def w1s:Int:=50991169469184
def w1t:Int:=3901045103371264
def w1u:Int:=2224549374731264
def w1v:Int:=1274779236729600
def w1w:Int:=3757358094561882
def w1x:Int:=1280610474523904
def w1y:Int:=203031214789248
def w1z:Int:=524489789177600
def w1A:Int:=195742167546368
def w1B:Int:=44791096839147
def w1C:Int:=109112382342135
def w1D:Int:=6625758160152
def w1E:Int:=108103603996350
def w1F:Int:=328747621631232
def w1G:Int:=1059974987270400
def w1H:Int:=17368605041158
def w1I:Int:=39901807424640
def w1J:Int:=11612506587927
def w1K:Int:=1717789152632
def w1L:Int:=28026860295350
def w1M:Int:=3680976755640
def w1N:Int:=47452289471700
def w1O:Int:=52256686863744
def w1P:Int:=24023023110300
def w1Q:Int:=-31634859647800
def w1R:Int:=39164238367104
def w1S:Int:=30216989315072
def w1T:Int:=118583215751424
def w1U:Int:=18380018695680
def w1V:Int:=227327442665216
def w1W:Int:=41950241813632
def w1X:Int:=59824660883072
def w1Y:Int:=54366411628160
def w1Z:Int:=12253345797120
def w20:Int:=190606240224640
def w21:Int:=4487961407980800
def w22:Int:=848124189139200
def w23:Int:=1621505865504320
def w24:Int:=802638778681600
def w25:Int:=660132323593600
def w26:Int:=153870950021888
def w27:Int:=33924967565568
def w28:Int:=51935450385280
def w29:Int:=218469556615936
def w2a:Int:=26307805758464
def w2b:Int:=8432498298752
def w2c:Int:=127589454233600
def w2d:Int:=33775731420866
def w2e:Int:=19957588628055
def w2f:Int:=21846150460247
def w2g:Int:=157672305858985
def w2h:Int:=217710104812457
def w2i:Int:=93215320406871
def w2j:Int:=5341161302610
def w2k:Int:=124924691877463
def w2l:Int:=12727865493253
def w2m:Int:=113119555806300
def w2n:Int:=66993190873038
def w2o:Int:=124214328541056
def w2p:Int:=723446997314490
def w2q:Int:=88799762051246
def w2r:Int:=2208586053384
def w2s:Int:=5153367457896
def w2t:Int:=8537338257604
def w2u:Int:=13554451434324
def w2v:Int:=57328736365596
def w2w:Int:=44504558218688
def w2x:Int:=91004033404062
def w2y:Int:=191087712232560
def w2z:Int:=23337316944842
def w2A:Int:=11692167329892
def w2B:Int:=10104445935089
def w2C:Int:=166933068597148
def w2D:Int:=331543350316692
def w2E:Int:=424223897097052
def w2F:Int:=13219932825344
def w2G:Int:=18183949486946
def w2H:Int:=264632666103156
def w2I:Int:=290596513208960
def w2J:Int:=343208359192910
abbrev C0:List FQ.C:=[⟨[r24,r1o],[1,1]⟩]
theorem Q7:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:List FQ.C:=[⟨[r24,r5y,r8n],[1,2,1]⟩]
theorem Qe:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:List FQ.C:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[rg4,rtQ],[-1,1]⟩,⟨[rg4,rho],[-1,1]⟩,⟨[rat,rtR],[1,1]⟩,⟨[r0s,r7h],[1,-1]⟩,⟨[r0s,r9R],[1,1]⟩,⟨[r99,r0s],[-1,1]⟩,⟨[r99,r7h],[1,-1]⟩,⟨[r99,r9R],[1,1]⟩,⟨[r8B,rbL],[1,1]⟩,⟨[r0s,rbL],[1,1]⟩,⟨[r7h,r9R],[1,1]⟩,⟨[r8B,r9R],[1,1]⟩,⟨[r0s,r9a],[1,1]⟩,⟨[r8B,r9a],[1,1]⟩,⟨[r7h,r9a],[1,1]⟩,⟨[r0s,r9b],[1,1]⟩,⟨[r8B,r9b],[1,1]⟩,⟨[r7h,r9b],[1,1]⟩,⟨[rpU,riQ],[1,-1]⟩,⟨[riQ,rpV],[1,1]⟩]
theorem Q0:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:List FQ.C:=[⟨[r92,r93,rh7,rtS,rtT],[-4,4,4,4,1]⟩]
theorem Qg:WidePrice73.allOkay73 5 C3=true:=by decide +kernel
abbrev C4:List FQ.C:=[⟨[r6j,rpW,rg,rb5,rpX],[4,4,4,4,1]⟩,⟨[r6j,r1r,rpY,rc9,rpZ],[4,4,4,4,1]⟩,⟨[r6j,rvd,rAr,r8,rtU],[4,4,4,4,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩,⟨[rba,rbb,r7,r54,r5q,r3B],[1,1,1,2,-3,1]⟩]
theorem Qa:WidePrice73.allOkay73 6 C4=true:=by decide +kernel
abbrev C5:List FQ.C:=[⟨[r2,r27,rfA,rl7,rfB,rg5,rfC,rg],[3,3,1,9,1,6,-1,5]⟩,⟨[r44,r47,r0w,rhX,rcq,rc5,rne,rj],[-1,-5,-1,1,2,1,3,3]⟩]
theorem Qf:WidePrice73.allOkay73 7 C5=true:=by decide +kernel
abbrev C6:List FQ.C:=[⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rhp],[2,4,1,1,1,2,51,43,-1]⟩,⟨[r2m,r5e,rnf,rng,r7,r2,r27,r2O,rtV],[2,4,1,1,2,51,43,1,-1]⟩,⟨[r2m,r5e,rnf,rng,r7,r2,r27,r2O,rtW],[2,4,1,1,2,51,43,1,1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rhq,r9B],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rhr,r3,r6o,r6w,r6x,rbM],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r44,r8,rc5,r7,rbp,r3,rcq,riR,riS],[-4,56,24,4,8,8,8,20,-1]⟩,⟨[rb2,rU,rl8,r54,rc1,riT,rcE,rnh],[4,6,8,14,6,12,12,-3]⟩]
theorem Q8:WidePrice73.allOkay73 8 C6=true:=by decide +kernel
abbrev C7:List FQ.C:=[⟨[rve,ra,r9v,r75,rvf,r3,rbM,rvg,rg,rvh],[2,4,8,8,-6,4,12,10,8,1]⟩,⟨[r9N,rey,rez,r1,riU,ra3,r43,rnj,rnk,rnl],[1,25,42,42,50,15,20,2,5,-10]⟩,⟨[rk5,rvi,rqp,rr,rvj,riU,rU,r43,rvk,rvl],[8,412,76,164,8,152,168,336,23,16]⟩]
theorem Qd:WidePrice73.allOkay73 9 C7=true:=by decide +kernel
abbrev C8:List FQ.C:=[⟨[r31,r0F,rx,r6,rc,r1,r2,r5,ry,rg,ro,rh,rF,r1b,r0],[1,w1Q,w0O,wo,w1R,w0,wU,w6,wf,14117374439680,w1,w2,w3,w4,w5]⟩,⟨[r31,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w1Q,w0O,wo,w1R,w0,wU,w6,w5,108545466049280,w1,w2,w3,w4,wm]⟩,⟨[r31,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rh,rF,r1F,r0,r0i],[1,w1Q,w0O,wo,w1R,w0,wU,w6,wf,wq,w2,w3,w4,wm,w1]⟩,⟨[r31,r0i,rk,r0n,r1,r2,r0J,r5,r0b,rb,rI,r1T,r0e,ri,r0,r7i],[3,w9,w0e,wQ,wc,w0r,w0s,wn,w0t,wp,w7,w8,wa,w0u,wH,w0D]⟩,⟨[r31,r0i,rk,r0n,r1,r2,r0J,r5,r0b,rb,rI,r1T,r1F,ri,r0,r7i],[3,w9,w0e,wQ,wc,w0r,w0s,wn,w0t,wp,w7,w8,wa,w0u,wH,w0D]⟩,⟨[r31,rj,r0i,r9,r1,r2,r2z,r5,r4,rr,r0n,rI,r1T,r51,r0,rnm],[1,w0E,w1,wj,w0,15177640071424,wo,w6,wk,wD,wh,w2,w3,w4,w5,13202646471872]⟩,⟨[r31,r4,rny,r0i,rr,r1,r2z,r2,r5,r9,raI,rI,r1T,r51,r0],[1,wk,wo,w1,wD,w0,wo,wU,w6,wj,w0E,w2,w3,w4,w5]⟩,⟨[r31,rr,r0i,rny,r1,r4,r2,r5,r0b,r9,raI,rI,r1T,r51,r0],[1,wD,w1,wo,w0,6808056251008,wU,w6,wo,1107798047488,w0E,w2,w3,w4,w5]⟩,⟨[r31,r6a,rd,rk,r0i,r7,r1,ra,r5,r4,r9,rnz,rI,r1T,r51,r0,rhs],[3,514181404916736,221988791431424,w0e,w9,659616523808000,wc,221988791431424,wn,wr,ws,380420549093888,w7,w8,wa,wg,55497197857856]⟩,⟨[r31,rr,rk,r0i,r2,r1,r7X,r5,r4,r9,raI,rI,r1T,r51,r0],[1,128923466526720,wo,w1,169178205543936,w0,wo,w6,wk,wj,wh,w2,w3,w4,w5]⟩,⟨[r31,rN,rg,r2z,r0i,rr,r1,r2,r5,rb,raI,rI,r1T,r51,rj],[1,wm,w1S,wo,w1,wD,w0,wU,w6,w5,wh,w2,w3,w4,wo]⟩,⟨[r31,r2O,rk,r0i,r2,r1,ra,rd,r5,ri,r4,rI,r1T,r51,r0w,r0,r8s],[1,104513373727488,w0E,w1,66880427911424,w0,51702787840000,51702787840000,w6,wh,wf,w2,w3,w4,-183508856608256,w5,13202646471872]⟩,⟨[r31,rk,r4,r0i,r2,r1,r9,r5,ri,rn7,rI,r1T,r51,r0,r0J],[1,wo,18238807676416,w1,w1T,w0,12538549472896,w6,27733486941696,wh,w2,w3,w4,w5,wo]⟩,⟨[r31,rk,r0n,r1,r2,r0J,r5,r0b,rb,ro,rI,r1T,r51,ri,r0,rnn],[3,w0e,wQ,wc,w0r,w0s,wn,w0t,wp,w9,w7,w8,wa,w0u,wH,39607939415616]⟩,⟨[r31,rk,r0n,r1,r2,r0J,r5,r0b,rb,ro,rI,r1T,r3D,ri,ru1,r0],[3,w0e,wQ,wc,w0r,w0s,wn,w0t,wp,w9,w7,w8,wa,w0u,w0D,wH]⟩,⟨[r31,rk,r0n,r1,r2,r0J,r5,r0b,rb,ro,rI,r1T,r0e,ri,r7i,r0],[3,w0e,wQ,wc,w0r,w0s,wn,w0t,wp,w9,w7,w8,wa,w0u,w0D,wH]⟩,⟨[r31,r0i,rk,r0n,r1,r2,r0J,r5,r0b,rb,rI,r1T,r1F,ri,r7i,r0],[3,w9,w0e,wQ,wc,w0r,w0s,wn,w0t,wp,w7,w8,wa,w0u,w0D,wH]⟩]
theorem Q6:WidePrice73.allOkay73 16 C8=true:=by decide +kernel
abbrev C9:List FQ.C:=[⟨[r31,r14,ru,r8,r1n,r0I,r1,rb,r6,r3n,r7,r01,ro,rI,r1W,r0E,rV],[1,wV,wW,wX,wY,wZ,w0,w5,w00,w01,wI,wb,w1,w2,w3,w4,w0v]⟩,⟨[r31,r0i,ru,r8,r1n,r0I,r1,rb,r6,r3n,r7,r01,r14,rI,r1W,r1F,rV],[1,w1,wW,wX,wY,wZ,w0,w5,w00,w01,wI,wb,wV,w2,w3,w4,w0v]⟩,⟨[r31,r14,ru,rb,r1n,r01,r1,r3n,r6,r0I,r8,ro,rI,r1W,r0E,r7,rV],[1,wV,wW,w5,wY,wb,w0,w01,w00,wZ,wX,w1,w2,w3,w4,wI,w0v]⟩,⟨[r31,r0i,ru,rb,r1n,r01,r1,r3n,r6,r0I,r8,r14,rI,r1W,r1F,r7,rV],[1,w1,wW,w5,wY,wb,w0,w01,w00,wZ,wX,wV,w2,w3,w4,wI,w0v]⟩,⟨[r31,r0t,rn,rk,rx,rj,r1,r1H,r4,r9,ro,rI,r1W,r0E,rr,r0,rV],[3,w6,w02,w0F,wJ,w0P,wc,w03,wr,ws,w9,w7,w8,wa,w0Q,wg,w0w]⟩,⟨[r31,r0i,rn,rk,rx,rj,r1,r1H,r4,r9,r0t,rI,r1W,r1F,rr,r0,rV],[3,w9,w02,w0F,wJ,w0P,wc,w03,wr,ws,w6,w7,w8,wa,w0Q,wg,w0w]⟩,⟨[r31,r0t,r2,rk,r0j,re,r1,r1H,ri,r4,ro,rI,r1W,r0E,r0r,r0,rV],[3,w6,w0R,w0S,w0T,w0U,wc,w03,wQ,wp,w9,w7,w8,wa,w02,wg,w0w]⟩,⟨[r31,r0i,r2,rk,r0j,re,r1,r1H,ri,r4,r0t,rI,r1W,r1F,r0r,r0,rV],[3,w9,w0R,w0S,w0T,w0U,wc,w03,wQ,wp,w6,w7,w8,wa,w02,wg,w0w]⟩,⟨[r31,r2x,r6,r3,r8,r1,ru,rn,r4,r9,ro,rI,r1W,r0E,r0,rV],[1,wd,w0V,w0W,wT,w0,w0X,wb,wk,wj,w1,w2,w3,w4,w5,wl]⟩,⟨[r31,r0i,r6,r3,r8,r1,ru,rn,r4,r9,r2x,rI,r1W,r1F,r0,rV],[1,w1,w0V,w0W,wT,w0,w0X,wb,wk,wj,wd,w2,w3,w4,w5,wl]⟩,⟨[r31,r8,rn,r3,r1,r7,r1v,r6,r4,r9,ro,rI,r1W,r0E,r0,rV],[1,wT,wb,w0Y,w0,w0Z,wd,w10,wk,wj,w1,w2,w3,w4,w5,wl]⟩,⟨[r31,rn,r1K,r8,r6,r1,rc,r3,r4,r9,ro,rI,r1W,r0E,r0,rV],[1,wb,wd,w0O,w0G,w0,20278620045184,14682079962496,11826931102080,6126672898560,w1,w2,w3,w4,w5,wl]⟩,⟨[r31,r00,r1p,r3,r8,r1,rc,r01,r6,r4,r9,ro,rI,r1W,r0E,r0,rV],[1,354105343536,590175572560,14091904389936,19548103245984,w0,7294757448864,7082106870720,w04,14187633392320,8487375188800,w1,w2,w3,w4,w5,wl]⟩,⟨[r31,r1w,r6,r1,rc,rn,r3,r4,r9,ro,rI,r1W,r0E,r8,r0,rV],[3,w11,w12,wc,60835860135552,w05,w0H,35480793306240,w1U,w9,w7,w8,wa,40939042561152,wg,w06]⟩,⟨[r31,r1t,r6,rn,r3,r1,rc,r8,r4,r9,ro,rI,r1W,r0E,r0,rV],[3,w13,w1V,wb,w0H,wc,w1W,w1X,w1Y,w14,w9,w7,w8,wa,wg,w06]⟩,⟨[r31,r2,r7,r8,r3,r1,r2N,r1v,r4,r9,ro,rI,r1W,r0E,r6,r0,rV],[1,wb,w0Z,wT,w0Y,w0,wb,wd,wk,wj,w1,w2,w3,w4,w10,w5,wl]⟩,⟨[r31,rx,r3,r2,r2N,r6,r1,rr,r7B,r4,r9,ro,rI,r1W,r0E,r0,rV],[1,wh,wb,w5,wL,w07,w0,w15,wd,wk,wj,w1,w2,w3,w4,w5,wl]⟩,⟨[r31,r00,r1p,r2N,r3,r1,r01,r6,rc,r4,rg,ro,rI,r1W,r0E,r0,rV],[1,354105343536,590175572560,13032068830656,7575869974608,w0,20114175701376,w04,778723033536,wf,9089387283712,w1,w2,w3,w4,w5,wl]⟩,⟨[r31,r1w,r2N,r6,r3,r1,r01,r2,rc,r4,r8,ro,rI,r1W,r0E,r0,rV],[3,w11,w14,w12,44299039700608,wc,w1U,w05,51645850787712,wp,13369014517632,w9,w7,w8,wa,wg,w06]⟩,⟨[r31,r1t,r2N,r2,r6,r8,r1,rr,r0S,r4,r9,ro,rI,r1W,r0E,r0,rV],[3,w13,20981616395776,20981616395776,215788635430400,96005499079296,wc,106978098096896,5769403617408,wr,ws,w9,w7,w8,wa,wg,w06]⟩,⟨[r31,r0i,rx,r2,r6,r1,rr,rj,r4,r9,r00,rI,r1W,r1F,rn,r0,rV],[1,w1,wh,w05,w07,w0,w15,w0f,wk,wj,wd,w2,w3,w4,wL,w5,wl]⟩,⟨[r31,r00,r0j,rk,r6,r1,r2,r9,ri,r4,ro,rI,r1W,r0E,r0r,r0,rV],[1,wd,w16,w17,w07,w0,w18,w19,w1a,w1b,w1,w2,w3,w4,wL,w5,wl]⟩,⟨[r31,r0i,r0j,rk,r6,r1,r2,r9,ri,r4,r00,rI,r1W,r1F,r0r,r0,rV],[1,w1,w16,w17,w07,w0,w18,w19,w1a,w1b,wd,w2,w3,w4,wL,w5,wl]⟩,⟨[r31,r2y,r9,rc,r6,r1,r0S,r7,r4,ro,rI,r1W,r0E,r0,rV],[1,wd,w1c,w1d,w04,w0,w0f,wI,w1e,w1,w2,w3,w4,w5,wl]⟩,⟨[r31,r0i,r9,rc,r6,r1,r0S,r7,r4,r2y,rI,r1W,r1F,r0,rV],[1,w1,w1c,w1d,w04,w0,w0f,wI,w1e,wd,w2,w3,w4,w5,wl]⟩,⟨[r31,rn,r7,r8,r1,r1v,r3,r4,r9,ro,rI,r1W,r0E,r6,r0,rV],[1,wb,w0Z,wT,w0,wd,w0Y,wk,wj,w1,w2,w3,w4,w10,w5,wl]⟩,⟨[r31,r1K,r6,r8,r3,r1,rn,rc,r4,r7,ro,rI,r1W,r0E,r0,rV],[1,wd,w0G,w1f,20808752861056,w0,wb,wj,wf,w1Z,w1,w2,w3,w4,w5,wl]⟩,⟨[r31,r02,r1p,r3,r8,r1,r6,r2,rc,r4,r9,ro,rI,r1W,r0E,r0,rV],[11,w0I,7554247328768,241766757455616,225652296011904,27293522207534,839829162546432,wL,147522347209344,205638715410560,142935875171840,18248224638171,44453192806055,2699382954136,44042209035550,519354503852800,-190866764802010]⟩,⟨[r31,r1w,r3,r8,r1,r6,rn,rc,r4,r9,ro,rI,r1W,r0E,r0,rV],[3,w11,w0H,40939042561152,wc,w12,w05,60835860135552,35480793306240,w1U,w9,w7,w8,wa,wg,w06]⟩,⟨[r31,r1t,r3,r6,r1,rn,r8,rc,r4,r9,ro,rI,r1W,r0E,r0,rV],[3,w13,w0H,w1V,wc,wb,w1X,w1W,w1Y,w14,w9,w7,w8,wa,wg,w06]⟩,⟨[r31,r0i,r0t,r2,rr,r1,rx,rj,r4,r9,r02,rI,r1W,r1F,rn,r0,rV],[25,w0g,w0h,w20,w21,w0i,w22,w23,w24,w25,w0j,w0k,w0l,w0m,w0n,w0o,w0J]⟩,⟨[r31,r02,r0t,rk,r2,r1,r0j,re,ri,r4,ro,rI,r1W,r0E,r0r,r0,rV],[25,w0j,w0h,w1g,w1h,w0i,w1i,w1j,w1k,w1l,w0g,w0k,w0l,w0m,w0n,w0o,w0J]⟩]
theorem Q1:WidePrice73.allOkay73 17 C9=true:=by decide +kernel
abbrev C10:List FQ.C:=[⟨[r31,r0i,r0t,rk,r2,r1,r0j,re,ri,r4,r02,rI,r1W,r1F,r0r,r0,rV],[25,w0g,w0h,w1g,w1h,w0i,w1i,w1j,w1k,w1l,w0j,w0k,w0l,w0m,w0n,w0o,w0J]⟩,⟨[r31,r7,r8,r1,rn,r1v,r3,r4,r9,ro,rI,r1W,r0E,r6,r0,rV],[1,w0Z,wT,w0,wb,wd,w0Y,wk,wj,w1,w2,w3,w4,w10,w5,wl]⟩,⟨[r31,r1K,r3,r8,rn,r1,rc,r6,r4,r7,ro,rI,r1W,r0E,r0,rV],[1,wd,20808752861056,w1f,wb,w0,wj,w0G,wf,w1Z,w1,w2,w3,w4,w5,wl]⟩,⟨[r31,r09,r1p,rc,r1,r6,r8,r4,r9,ro,rI,r1W,r0E,r3,r0,rV],[5,1416421374144,3304983206336,54179054421120,wx,394617086376960,115445783406720,106348701315200,77847410297600,wu,wz,wv,ww,104099529585600,w0K,-86757620364550]⟩,⟨[r31,r1w,r8,rr,rn,r1,r6,r4,r9,ro,rI,r1W,r0E,rx,r0,rV],[3,w11,94428091609600,121671720271104,w05,wc,w12,wr,ws,w9,w7,w8,wa,7346811087104,wg,w06]⟩,⟨[r31,r1t,r6,r3,rn,r1,r8,r4,r9,ro,rI,r1W,r0E,rc,r0,rV],[3,w13,w1V,w0H,wb,wc,w1X,w1Y,w14,w9,w7,w8,wa,w1W,wg,w06]⟩,⟨[r31,r0i,r6,rr,r1,rx,rj,r4,r9,r09,rI,r1W,r1F,rn,r0,rV],[1,w1,w0p,w26,w0,w27,w28,wk,wj,wd,w2,w3,w4,w0q,w5,wl]⟩,⟨[r31,r09,r6,rk,r2,r1,r0j,re,ri,r4,ro,rI,r1W,r0E,r0r,r0,rV],[1,wd,w0p,w1m,w1n,w0,w1o,w1p,wh,wf,w1,w2,w3,w4,w0q,w5,wl]⟩,⟨[r31,r0i,r6,rk,r2,r1,r0j,re,ri,r4,r09,rI,r1W,r1F,r0r,r0,rV],[1,w1,w0p,w1m,w1n,w0,w1o,w1p,wh,wf,wd,w2,w3,w4,w0q,w5,wl]⟩,⟨[r31,r14,ru,r8,r1n,r01,r1,rb,r3n,r7,r0I,ro,rI,r6O,r1P,r6,r3j],[1,wV,wW,wX,wY,wb,w0,w5,w01,wI,wZ,w1,w2,w3,w4,w00,w0v]⟩,⟨[r31,r14,ru,r0I,r1n,r7,r1,r3n,r6,r8,r01,ro,rI,r6O,r1P,rb,r3j],[1,wV,wW,wZ,wY,wI,w0,w01,w00,wX,wb,w1,w2,w3,w4,w5,w0v]⟩,⟨[r31,r0t,rn,rk,rx,rj,r1,r1H,r4,r9,ro,rI,r6O,r1P,rr,r0,r3j],[3,w6,w02,w0F,wJ,w0P,wc,w03,wr,ws,w9,w7,w8,wa,w0Q,wg,w0w]⟩,⟨[r31,r0t,r2,rk,r0j,re,r1,r1H,ri,r4,ro,rI,r6O,r1P,r0r,r0,r3j],[3,w6,w0R,w0S,w0T,w0U,wc,w03,wQ,wp,w9,w7,w8,wa,w02,wg,w0w]⟩,⟨[r31,r2x,r6,r3,r8,r1,ru,rn,r4,r9,ro,rI,r6O,r1P,r0,r3j],[1,wd,w0V,w0W,wT,w0,w0X,wb,wk,wj,w1,w2,w3,w4,w5,wl]⟩,⟨[r31,r00,rx,r2,r6,r1,rr,rj,r4,r9,ro,rI,r6O,r1P,rn,r0,r3j],[1,wd,wh,w05,w07,w0,w15,w0f,wk,wj,w1,w2,w3,w4,wL,w5,wl]⟩,⟨[r31,r00,r0j,rk,r6,r1,r2,r9,ri,r4,ro,rI,r6O,r1P,r0r,r0,r3j],[1,wd,w16,w17,w07,w0,w18,w19,w1a,w1b,w1,w2,w3,w4,wL,w5,wl]⟩,⟨[r31,r2y,r9,rc,r6,r1,r0S,r7,r4,ro,rI,r6O,r1P,r0,r3j],[1,wd,w1c,w1d,w04,w0,w0f,wI,w1e,w1,w2,w3,w4,w5,wl]⟩,⟨[r31,r02,r0t,r2,rr,r1,rx,rj,r4,r9,ro,rI,r6O,r1P,rn,r0,r3j],[25,w0j,w0h,w20,w21,w0i,w22,w23,w24,w25,w0g,w0k,w0l,w0m,w0n,w0o,w0J]⟩,⟨[r31,r02,r0t,rk,r2,r1,r0j,re,ri,r4,ro,rI,r6O,r1P,r0r,r0,r3j],[25,w0j,w0h,w1g,w1h,w0i,w1i,w1j,w1k,w1l,w0g,w0k,w0l,w0m,w0n,w0o,w0J]⟩,⟨[r31,r09,r6,rr,r1,rx,rj,r4,r9,ro,rI,r6O,r1P,rn,r0,r3j],[1,wd,w0p,w26,w0,w27,w28,wk,wj,w1,w2,w3,w4,w0q,w5,wl]⟩,⟨[r31,r09,r6,rk,r2,r1,r0j,re,ri,r4,ro,rI,r6O,r1P,r0r,r0,r3j],[1,wd,w0p,w1m,w1n,w0,w1o,w1p,wh,wf,w1,w2,w3,w4,w0q,w5,wl]⟩,⟨[r31,r14,ru,r8,r1n,r01,r1,rb,r3n,r7,r0I,ro,rI,r6s,r1P,r6,r6p],[1,wV,wW,wX,wY,wb,w0,w5,w01,wI,wZ,w1,w2,w3,w4,w00,26794333233870]⟩,⟨[r31,r14,ru,r0I,r1n,r7,r1,r3n,r6,r8,r01,ro,rI,r6s,r1P,rb,r6p],[1,wV,wW,wZ,wY,wI,w0,w01,w00,wX,wb,w1,w2,w3,w4,w5,26794333233870]⟩,⟨[r31,r0t,rn,rk,rx,rj,r1,r1H,r4,r9,ro,rI,r6s,r1P,rr,r0,r6p],[3,w6,w02,w0F,wJ,w0P,wc,w03,wr,ws,w9,w7,w8,wa,w0Q,wg,108886432885034]⟩,⟨[r31,r0t,r2,rk,r0j,re,r1,r1H,ri,r4,ro,rI,r6s,r1P,r0r,r0,r6p],[3,w6,w0R,w0S,w0T,w0U,wc,w03,wQ,wp,w9,w7,w8,wa,w02,wg,108886432885034]⟩,⟨[r31,r2x,r6,r3,r8,r1,ru,rn,r4,r9,ro,rI,r6s,r1P,r0,r6p],[1,wd,w0V,w0W,wT,w0,w0X,wb,wk,wj,w1,w2,w3,w4,w5,wM]⟩,⟨[r31,r00,rx,r2,r6,r1,rr,rj,r4,r9,ro,rI,r6s,r1P,rn,r0,r6p],[1,wd,wh,w05,w07,w0,w15,w0f,wk,wj,w1,w2,w3,w4,wL,w5,wM]⟩,⟨[r31,r00,r0j,rk,r6,r1,r2,r9,ri,r4,ro,rI,r6s,r1P,r0r,r0,r6p],[1,wd,w16,w17,w07,w0,w18,w19,w1a,w1b,w1,w2,w3,w4,wL,w5,wM]⟩,⟨[r31,r2y,r9,rc,r6,r1,r0S,r7,r4,ro,rI,r6s,r1P,r0,r6p],[1,wd,w1c,w1d,w04,w0,w0f,wI,w1e,w1,w2,w3,w4,w5,wM]⟩,⟨[r31,r02,r0t,r2,rr,r1,rx,rj,r4,r9,ro,rI,r6s,r1P,rn,r0,r6p],[25,w0j,w0h,w20,w21,w0i,w22,w23,w24,w25,w0g,w0k,w0l,w0m,w0n,w0o,428736547511710]⟩,⟨[r31,r02,r0t,rk,r2,r1,r0j,re,ri,r4,ro,rI,r6s,r1P,r0r,r0,r6p],[25,w0j,w0h,w1g,w1h,w0i,w1i,w1j,w1k,w1l,w0g,w0k,w0l,w0m,w0n,w0o,428736547511710]⟩,⟨[r31,r09,r6,rr,r1,rx,rj,r4,r9,ro,rI,r6s,r1P,rn,r0,r6p],[1,wd,w0p,w26,w0,w27,w28,wk,wj,w1,w2,w3,w4,w0q,w5,wM]⟩]
theorem Q2:WidePrice73.allOkay73 17 C10=true:=by decide +kernel
abbrev C11:List FQ.C:=[⟨[r31,r09,r6,rk,r2,r1,r0j,re,ri,r4,ro,rI,r6s,r1P,r0r,r0,r6p],[1,wd,w0p,w1m,w1n,w0,w1o,w1p,wh,wf,w1,w2,w3,w4,w0q,w5,wM]⟩,⟨[r31,rk,r2,rd,r0i,r1,ra,r0S,r20,r4,r9,r9j,rI,r1T,r51,rj,r0,r8s],[3,253078689171200,219084576191744,71369169946624,w9,wc,71369169946624,w29,wn,wr,ws,431273427735296,w7,w8,wa,51472352372224,wg,94225328569600]⟩,⟨[r31,r00,r2,rd,r0i,r1,ra,r0S,rr,r4,r9,r9j,rI,r1T,r51,rj,r0,r8s],[3,w0I,w0F,60037798953472,w9,wc,60037798953472,w29,298404173143808,wr,ws,521924395680512,w7,w8,wa,296052513298560,wg,94225328569600]⟩,⟨[r31,rj,rr,rd,r0i,r1,ra,r02,r0S,r4,r9,r9j,rI,r1T,r51,r2,r0,r8s],[3,296052513298560,260632936499968,w0G,w9,wc,w0G,w0I,171255510811136,wr,ws,569138441485312,w7,w8,wa,wL,wg,110750244601280]⟩,⟨[r31,rj,r2,rd,r0i,r1,ra,r09,r0S,r4,r9,r9j,rI,r1T,r51,rk,r0,r8s],[1,24396937814144,74287233285376,w2a,w1,w0,w2a,wd,60232773324032,wk,wj,186565210774784,w2,w3,w4,74287233285376,w5,37703648963840]⟩,⟨[r31,r9c,raI,r0i,rb,r1,r8k,r14,r9,rr,rk,rI,r1T,r51,r0d,rj,r8s],[1,wb,wT,w1,w5,w0,163908699724032,w6,w1f,134192972346624,45325483972608,w2,w3,w4,w05,33597933302784,wb]⟩,⟨[r2X,rd,r6Y,rf,r2,re,r1,ra,r1c,r5,ri,rb,rh,r1G,rdJ,rcZ,r0,r0i],[1,we,4216249149376,wq,wA,wB,w0,we,wR,w6,wh,wf,w1,w2,w3,w4,wm,wN]⟩,⟨[r2X,rd,r6Y,rf,r2,re,r1,ra,r1c,r5,ri,rb,rh,r1G,rdJ,r2r,r0,r0i],[1,we,w1q,wq,wA,wB,w0,we,wR,w6,wh,wf,w1,w2,w3,w4,wm,wN]⟩,⟨[r2X,rd,r6Y,rf,r1c,r2,re,r1,ra,r5,ri,rb,rh,r1G,rdJ,r2r,r0,r0i],[1,we,w1q,wq,wR,wA,wB,w0,we,w6,wh,wf,w1,w2,w3,w4,wm,wN]⟩,⟨[r2X,rd,rf9,re,r2,r1,ra,rf,r1c,r5,ri,rb,rh,r1G,rdJ,rcZ,r0,r0i],[1,we,w2b,wB,wA,w0,we,wq,61243084186240,w6,wh,wf,w1,w2,w3,w4,wm,wN]⟩,⟨[r2X,rd,r2i,rf,r2,re,r1,ra,rf9,r5,ri,rb,rh,r1G,rdJ,r2r,r0,r0i],[1,we,34625379278170,wq,wA,wB,w0,we,wR,w6,wh,wf,w1,w2,w3,w4,wm,wN]⟩,⟨[r2X,rd,rV,re,r2,r1,ra,rf,r1c,r5,ri,rb,rh,r1G,raO,r2r,r0,r0i],[1,we,523783386802,wB,wA,w0,we,wq,wR,w6,wh,wf,w1,w2,w3,w4,wm,wN]⟩,⟨[r2X,r5,rd,r1c,rf,r2,r1,ra,r0i,re,ri,rb,rh,rF,rhE,r2r,r0,rnA],[1,w6,we,wR,wq,wA,w0,we,wN,wB,wh,wf,w1,w2,w3,w4,wm,w1q]⟩,⟨[r2X,r5,rd,r1c,rf,r2,r1,ra,r0i,re,ri,rb,rh,r1G,rhE,r2r,r0,r6p],[1,w6,we,wR,wq,wA,w0,we,wN,wB,wh,wf,w1,w2,w3,w4,wm,w1q]⟩,⟨[r2X,rq,r5F,r3,rr,r0M,r8,r2,r5,ry,rh,r9C,rcr,r1n,r04,r0,rbf],[1,wO,w2b,wq,wD,w0L,29137533038976,35882674811648,w6,wf,w1,w4,w2,wk,w0,w5,w3]⟩,⟨[r2X,rq,r5F,r3,rN,rr,r0M,r2,r5,rb,rg,rh,r9C,rcr,r8,r04,rbf],[1,wO,w2b,wq,wm,wD,w0L,wU,w6,w5,w1S,w1,w4,w2,61243084186240,w0,w3]⟩,⟨[r2X,rd,rq,r0M,ra,r2,rf,r5,ri,r4,rh,r9C,rcr,r0Z,r0w,r04,r0,rbf],[1,we,wO,w0L,we,93506116805632,wq,w6,wh,wf,w1,w4,w2,wR,-105621171774976,w0,w5,w3]⟩,⟨[r2X,r5,rl9,rd,rr,r0M,r3,r0d,ra,r2,ry,rh,r1G,r1F,r35,r04,r0,r4W],[1,w6,wR,we,112058469929216,w0L,95193473331712,w0x,we,wU,wf,w1,w2,w3,w4,w0,w5,523783386802]⟩,⟨[r2X,rf,rae,r5,rj,r04,r0M,ra,rg,rN,rb,rh,r1G,r1F,r35,rd,r2,r4W],[1,112058469929216,wR,w6,we,w0,w0L,we,w1S,wm,w5,w1,w2,w3,w4,we,180046695888128,523783386802]⟩]
theorem Q5:WidePrice73.allOkay73 17 C11=true:=by decide +kernel
abbrev C12:List FQ.C:=[⟨[r31,rr,rj,r0i,rkF,r1,r1H,r2,r5,r4,r9,rnz,rI,r1T,r51,rkG,r0,rhs],[1,wD,w0E,w1,wo,w0,wo,w1T,w6,wk,wj,wi,w2,w3,w4,wo,w5,25297494896256]⟩,⟨[r2X,ru2,rd,r1c,r2,rp,r1,ra,rf,re,r5,ri,rb,rh,r1G,rdJ,rcZ,r0,r0i],[5,wo,101189979585024,264052929437440,355262623968256,wo,wx,101189979585024,w2c,202379959170048,wb,112267960059904,wy,wu,wz,wv,ww,wC,417313805721384]⟩,⟨[r2X,r2i,r1O,rf,rd,r2,r1,ra,r3,rp,r5,rb,rg,rh,r1G,rdJ,rcZ,r0,r0i],[5,13756545495616,wt,wE,wi,wF,wx,wi,wG,wt,wb,wy,wK,wu,wz,wv,ww,wC,wP]⟩,⟨[r2X,rd,r2i,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rh,r1G,rdJ,r2r,r0,r0i],[5,wi,w2d,wE,wG,wF,wx,wi,wt,wt,wb,wy,wK,wu,wz,wv,ww,wC,wP]⟩,⟨[r2X,rd,rV,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rh,r1G,raO,r2r,r0,r0i],[5,wi,w0y,wE,wG,wF,wx,wi,wt,wt,wb,wy,wK,wu,wz,wv,ww,wC,wP]⟩,⟨[r2X,r5,rd,r1O,rp,rf,r2,r1,ra,r3,r0i,ry,rg,rh,rF,rhE,r2r,r0,r3j],[5,wb,wi,wt,wt,wE,wF,wx,wi,wG,wP,wy,306024730892288,wu,wz,wv,ww,w0K,w2d]⟩,⟨[r2X,rN,rd,r1O,rb,rf,r2,r1,ra,r3,r0i,rg,r5,rh,rF,rhE,r2r,rp,r3j],[5,wC,wi,wt,w0K,wE,wF,wx,wi,wG,wP,778165188940288,wb,wu,wz,wv,ww,wt,w2d]⟩,⟨[r2X,r0q,r1O,rp,rf,r2,r1q,r7u,r04,rj,rb,rg,rh,r1G,rhE,r2r,r0,r6p],[1,w6,w2e,w2f,w2g,w2h,w2i,w2j,w0,w2k,wf,w2l,w1,w2,w3,w4,wm,12422033927462]⟩,⟨[r2X,r1q,r0q,rf,rp,r2,r1,r1c,r0i,re,ri,rb,rh,r1G,r3D,r2r,r0,rfc],[1,73257731778816,w6,27406452678912,w6,145266454490880,w0,45256338558720,48116270569736,103078541417216,47144900390912,wf,w1,w2,w3,w4,wm,w1r]⟩,⟨[r2X,r0q,r1O,rp,rf,r7u,rj,r1q,r04,r2,rb,rg,rh,r1G,r3D,r2r,r0,rfc],[1,w6,w2e,w2f,w2g,w2j,w2k,w2i,w0,w2h,wf,w2l,w1,w2,w3,w4,wm,w1r]⟩,⟨[r2X,r1q,r0q,rf,rp,r2,r1,r1c,r0i,re,ri,rb,rh,r1G,raO,r2r,r0,r5i],[1,73257731778816,w6,27406452678912,w6,145266454490880,w0,45256338558720,48116270569736,103078541417216,47144900390912,wf,w1,w2,w3,w4,wm,w1r]⟩,⟨[r2X,r5i,r0q,rf,rb,r1O,r7u,rj,rp,r04,r1q,r2,rg,rh,r1G,raO,r2r,r0],[1,w1r,w6,w2g,wf,w2e,w2j,w2k,w2f,w0,w2i,w2h,w2l,w1,w2,w3,w4,wm]⟩,⟨[r2X,rd,rq,re,r2,rT,r1,ra,rf,r5,ri,rb,rh,rht,rlr,r2F,rbN,r0,r0i],[1,we,wO,wB,wA,wS,w0,we,wq,w6,wh,wf,w1,30796591896491,w3,w4,w2,wm,wN]⟩,⟨[r2X,rd,r97,re,r2,rq,r1,ra,r5,ri,rb,rh,rf,rlr,r2F,rht,rT,r0,r0i],[1,we,w2,wB,wA,wO,w0,we,w6,wh,wf,w1,wq,w3,w4,wS,wS,wm,w2m]⟩,⟨[r2X,rd,rq,re,r2,r1,ra,rf,r5,ri,rb,rh,rls,rhu,r0i,r35,rT,r0,rd0],[1,we,wO,wB,wA,w0,we,wq,w6,wh,wf,w1,w3,wS,wN,w4,wS,wm,w2]⟩,⟨[r2X,rd,re,r2,rq,r1,ra,rf,r5,ri,rb,rh,rls,rhu,r0i,r35,r97,rT,r0],[1,we,wB,wA,wO,w0,we,wq,w6,wh,wf,w1,w3,wS,w2m,w4,w2,wS,wm]⟩,⟨[r2X,rd,rq,re,r2,rcs,r1,ra,rf,r5,ri,rb,rh,r0i,rT,r35,rbN,r0,rbf],[1,we,wO,wB,wA,30796591896491,w0,we,wq,w6,wh,wf,w1,wN,wS,w4,w2,wm,w3]⟩,⟨[r2X,rd,re,r2,rcs,r1,ra,rf,r5,ri,rb,rh,r0i,rq,r35,r97,rT,r0,rbf],[1,we,wB,wA,wS,w0,we,wq,w6,wh,wf,w1,w2m,wO,w4,w2,wS,wm,w3]⟩,⟨[r2X,r5W,rp,r7,rb,rf,rd,r1,ra,rX,r0i,rm,r5,rh,rF,rvm,r2r,r0,r3j],[3,129251918286592,wh,167213315862528,wp,w0z,144101106598144,wc,144101106598144,98455846242816,175343644617496,-151266432130304,wn,w9,w7,w8,wa,wH,48324408563222]⟩,⟨[r2X,rf,rm,rp,rd,r3,r2,r1,ra,r5,r0i,rb,rg,rh,r1G,r1P,r6m,r0,r7j],[5,wE,w0M,wt,wi,wG,wF,wx,wi,wb,wP,wy,wK,wu,wz,wv,ww,wC,w0y]⟩,⟨[r2X,ra,rm,rd,r3,r2,r1,rf,r5,rp,rb,rg,rh,rF,r0E,r0R,r0i,r0,raJ],[5,wi,w0M,wi,wG,wF,wx,wE,wb,wt,wy,wK,wu,wz,wv,ww,wP,wC,w0y]⟩,⟨[r2X,r5,r6h,rf,rm,r1,rg6,rX,r0i,re,rp,ry,rh,r1G,r1F,r35,r0,r4W],[3,wn,830093913917440,w0z,-79215878831232,wc,231000848208768,15004776536704,31242538019352,397790594123008,w0x,wp,w9,w7,w8,wa,wg,34024067316342]⟩,⟨[r2X,rm,rae,r5,r3,r2,r0M,rU,r04,rr,ry,rh,r1G,r1F,r35,r3G,r0,r4W],[1,wo,wi,w6,wD,w1T,141105156841134,w0x,w0,wD,wf,w1,w2,w3,w4,wo,w5,-7908714911950]⟩,⟨[r2X,ry,rm,r3,rd,r2,r1,ra,r0i,r5,rU,r9s,rh,r1G,r1F,r35,rr,r0,r4W],[5,wy,w0M,w2c,wi,130914382339584,wx,wi,wP,wb,321055511472640,wt,wu,wz,wv,ww,281590019706112,w0K,w0y]⟩,⟨[r2X,r0q,rj,rm,rd,re,r1,ra,r8S,r0i,rU,ry,rh,r1G,r1F,r35,r7,r0,r4W],[1,w6,409532660552960,-216580994783744,169436094392832,11331370993152,w0,169436094392832,w29,390765583019784,w0x,wf,w1,w2,w3,w4,291087735629312,w5,73032208620082]⟩,⟨[r2X,ra,rm,r5,r3w,r2,r1,rd,rla,r0i,r0d,ry,rh,r1G,r1F,r35,rr,r0,r4W],[5,wD,-285580419995136,wb,285580419995136,54360709799424,wx,wD,w2c,359178807251752,321055511472640,wy,wu,wz,wv,ww,wD,w0K,50215653599866]⟩,⟨[r2X,r04,rm,rae,r5,rf,r0M,r28,r2,ri,ry,rh,r1G,r1F,r35,r0w,r0,r4W],[1,w0,wo,wi,w6,wD,141105156841134,wo,298101672070656,w0x,wf,w1,w2,w3,w4,-64211102294528,w5,-7908714911950]⟩,⟨[r2X,r1E,ra,rb,rd,rm,r1,rX,r5,r0i,rN,rg,rhw,rh,r1G,r1F,r35,rp,r4W],[1,6795088724928,44057797733760,w5,30467620283904,-61193137233984,w0,23930428225152,w6,79989867920264,wm,121619850166784,32312979571648,w1,w2,w3,w4,30467620283904,10722639592466]⟩,⟨[r2X,r1C,r04,rm,rf,rb,r0M,rE,r0I,rH,rp,rh,rF,r3D,r6m,ri,r2,r4r],[27,w1s,w2n,w1t,w1u,w1v,w1w,w1x,w1y,w1z,w1A,w1B,w1C,w1D,w1E,w1F,w1G,-723446997314490]⟩,⟨[r2X,rm,rct,riW,re,rg7,r0M,r04,rhx,r4O,r4,r9,rh,rF,r3D,r6m,r0,r4r],[1,99367224023552,224252338893824,148139458254592,80151232295680,376430148804864,238649625303214,w0,w6,99367224023552,wk,wj,w1,w2,w3,w4,w5,-44943579475598]⟩,⟨[r2X,r13,rct,rvn,rp,rj,r0i,r1,rbO,rm,r4,rg,rh,rF,r3D,r6m,r0,r4r],[7,19763869291904,2538861673094912,w2a,1256629194234624,2360236437167872,1821206156797240,w1H,2203710201539328,-1058990501315584,w1I,3400213481491456,w1J,28288395422035,w1K,w1L,330498320633600,297927853082142]⟩,⟨[r2X,rm,rct,rp,rX,r4O,r0M,r04,rnY,rg7,r4,rr,rh,rF,r3D,r6m,r0,r4r],[3,-26089854249600,432303319794432,wh,151154091989248,177874823627136,67565823269130,wc,wn,360680545330560,wp,307869959443072,w9,w7,w8,wa,wg,-23726144735850]⟩]
theorem Q3:WidePrice73.allOkay73 18 C12=true:=by decide +kernel
abbrev C13:List FQ.C:=[⟨[r2X,r13,rm,rr,r3,r2,r0M,r1Q,r04,r4,r9,rh,rF,r3D,r6m,raK,r0,r4r],[1,wd,48904517798656,wD,59442858412288,w04,137724212853422,39461708637696,w0,wk,wj,w1,w2,w3,w4,73386676203264,w5,wl]⟩,⟨[r2X,r13,rf,r0w,rm,r0M,r2,r04,raK,ri,r4,rh,rF,r3D,r6m,r28,r0,r4r],[1,wd,217289692963072,-90581822531328,88366226436352,216647630128814,296213110238464,w0,191771802116352,wh,wf,w1,w2,w3,w4,w04,w5,wl]⟩,⟨[r2X,r29,rm,rj,rdT,r04,r0M,rbO,rr,r4,r9,rh,rF,r3D,r6m,r2,r0,r4r],[1,wd,-16962483782784,w1Z,w1f,w0,5990209690542,w2o,198404074641152,wk,wj,w1,w2,w3,w4,116694653919232,w5,13702058062354]⟩,⟨[r2X,rbO,r0i,rnY,r2,r8S,r1,rp,rX,rm,r4,rr,rh,rF,r3D,r6m,r0,r4r],[3,288416102613888,69519374289432,wn,432303319794432,38276836270080,wc,wh,7266874808704,-98354296966272,wp,524021619340288,w9,w7,w8,wa,wg,48377880917622]⟩,⟨[r2X,r0K,r2,r3,rm,rE,r0M,r0L,r04,r4,r9,rh,rF,r3D,r6m,rf,r0,r4r],[3,wn,w08,w09,w0a,w0b,w0c,wJ,wc,wr,ws,w9,w7,w8,wa,w0d,wg,-80382999701610]⟩,⟨[r2X,r0K,r3,r04,r0L,rm,r0M,r2,rE,r4,r9,rh,rF,r3D,r6m,rf,r0,r4r],[3,wn,w09,wc,wJ,w0a,w0c,w08,w0b,wr,ws,w9,w7,w8,wa,w0d,wg,-80382999701610]⟩,⟨[r2X,r1C,r04,rf,rm,r0M,rb,r0I,rH,rE,rp,rh,r1G,raP,r2r,ri,r2,r5i],[27,w1s,w2n,w1u,w1t,w1w,w1v,w1y,w1z,w1x,w1A,w1B,w1C,w1D,w1E,w1F,w1G,w2p]⟩,⟨[r2X,r13,rm,rH,rE,r7,r0M,r04,r4,r9,rh,r1G,raP,r2r,rct,r0,r5i],[1,wd,24053228308288,64312998128064,4870139715776,77733536193024,68541075009582,w0,wk,wj,w1,w2,w3,w4,30388030562496,w5,wM]⟩,⟨[r2X,r13,r1Q,r2,r04,r4O,r0M,rf,rm,r4,r9,rh,r1G,raP,r2r,raK,r0,r5i],[1,wd,wb,168385175164416,w0,30018899476736,137724212853422,149499556842496,48904517798656,wk,wj,w1,w2,w3,w4,73386676203264,w5,wM]⟩,⟨[r2X,r29,r04,rX,rE,r0M,r2,r40,rr,r4,r9,rh,r1G,raP,r2r,rm,r0,r5i],[3,w0I,wc,22559023865472,w2o,266399286153738,35743836900992,29151430383232,624363654306688,wr,ws,w9,w7,w8,wa,321755534274816,wg,52054572218730]⟩,⟨[r2X,r0K,r2,r3,rm,rE,r0M,r0L,r04,r4,r9,rh,r1G,raP,r2r,rf,r0,r5i],[3,wn,w08,w09,w0a,w0b,w0c,wJ,wc,wr,ws,w9,w7,w8,wa,w0d,wg,w0A]⟩,⟨[r2X,r0K,r2,r04,r0L,r3,r0M,rm,rE,r4,r9,rh,r1G,raP,r2r,rf,r0,r5i],[3,wn,w08,wc,wJ,w09,w0c,w0a,w0b,wr,ws,w9,w7,w8,wa,w0d,wg,w0A]⟩,⟨[r2X,r1C,r04,rf,rm,r0M,rb,r0I,rH,rp,rE,rh,r1G,raO,r2r,ri,r2,r7a],[27,w1s,w2n,w1u,w1t,w1w,w1v,w1y,w1z,w1A,w1x,w1B,w1C,w1D,w1E,w1F,w1G,w2p]⟩,⟨[r2X,r13,rm,r1Q,rE,r3,r0M,r04,r2,rH,r4,r9,rh,r1G,raO,r2r,r0,r7a],[1,wd,32531965842304,10954646514240,4044836722368,18608081054848,w2q,w0,21909293028480,44879614079808,wk,wj,w1,w2,w3,w4,w5,wM]⟩,⟨[r2X,r29,r2,r04,rX,r0M,rE,r40,rr,r4,r9,rh,r1G,raO,r2r,rm,r0,r7a],[3,w0I,35743836900992,wc,22559023865472,266399286153738,w2o,29151430383232,624363654306688,wr,ws,w9,w7,w8,wa,321755534274816,wg,52054572218730]⟩,⟨[r2X,r0K,rE,r3,rm,r0L,r0M,r2,r04,r4,r9,rh,r1G,raO,r2r,rf,r0,r7a],[3,wn,w0b,w09,w0a,wJ,w0c,w08,wc,wr,ws,w9,w7,w8,wa,w0d,wg,w0A]⟩,⟨[r2X,r0K,r2,r04,r0L,r3,r0M,rm,rE,r4,r9,rh,r1G,raO,r2r,rf,r0,r7a],[3,wn,w08,wc,wJ,w09,w0c,w0a,w0b,wr,ws,w9,w7,w8,wa,w0d,wg,w0A]⟩,⟨[r2X,rp,rm,r3,r0f,r2,riX,ra,rf,rd,r5,rb,rg,rh,r1G,r0E,r0R,r0,r5b],[5,wt,w0M,wG,-12406146457970,wF,w0y,wi,wE,wi,wb,wy,wK,wu,wz,wv,ww,wC,-218477608629402]⟩,⟨[r2X,rd,r2,rp,r0f,rm,r3,ra,r5,r5b,rf,rb,rg,rh,rF,r0E,r0R,r0,riY],[5,wi,wF,wt,-12406146457970,w0M,wG,wi,wb,-218477608629402,wE,wy,wK,wu,wz,wv,ww,wC,w0y]⟩,⟨[r2X,r1C,r0f,rH,rE,rp,rf,r5b,rm,rb,r2,rh,r1G,r0E,r0R,ri,r0I,r6H],[27,w1s,-66993190873038,w1z,w1x,w1A,w1u,w1w,w1t,w1v,w1G,w1B,w1C,w1D,w1E,w1F,w1y,w2p]⟩,⟨[r2X,r13,r3,r2,r0f,rE,rm,r1Q,r5b,r4,r9,rh,r1G,r0E,r0R,rH,r0,r6H],[1,wd,18608081054848,21909293028480,-2481229291594,4044836722368,32531965842304,10954646514240,w2q,wk,wj,w1,w2,w3,w4,44879614079808,w5,wM]⟩,⟨[r2X,r29,r0f,r5b,r5u,rH,r2,rf,r9,ri,r4,rh,r1G,r0E,r0R,rm,r0,r6H],[1,wd,-2481229291594,w2q,16942550779264,31981900022912,21631755761408,21631755761408,1982933549696,48844718788096,7683191753216,w1,w2,w3,w4,-9442809160960,w5,wM]⟩,⟨[r2X,r0K,r2,r5b,rm,rE,r0L,r3,r0f,r4,r9,rh,r1G,r0E,r0R,rf,r0,r6H],[3,wn,w08,w0c,w0a,w0b,wJ,w09,-7443687874782,wr,ws,w9,w7,w8,wa,w0d,wg,w0A]⟩,⟨[r2X,r0K,r0f,r2,r0L,rm,r3,r5b,rE,r4,r9,rh,r1G,r0E,r0R,rf,r0,r6H],[3,wn,-7443687874782,w08,wJ,w0a,w09,w0c,w0b,wr,ws,w9,w7,w8,wa,w0d,wg,w0A]⟩,⟨[r2X,rp,r1Y,r3,riZ,r2,rm,ra,rf,rd,r5,rb,rg,rh,r1G,r0E,r0R,r0,r82],[15,627080242364928,wx,165078545947392,112370124529518,610432963772160,-627080242364928,462001696417536,217689816753408,462001696417536,wL,85503873052800,1089081938782464,24883942688415,60617990190075,w1M,60057557775750,622706814019200,-643026679430236]⟩,⟨[r2X,r5,r1Y,r2,rp,r3,rm,rH,ra,r7,r82,ry,rd,rh,rF,r0E,r0R,r0,rX],[3,wn,w0,138479362486160,w0x,w0z,-65485315390576,74913416353012,w1N,15118556635680,-8743869721228,wp,w1N,w9,w7,w8,wa,wg,1274213096048]⟩,⟨[r2X,rN,r1Y,r2,rp,r3,rm,rH,ra,rb,rd,rg,r5,rh,rF,r0E,r0R,r7,r82],[3,wH,w0,138479362486160,65485315390576,w0z,-65485315390576,74913416353012,w1N,wg,w1N,287106914116944,wn,w9,w7,w8,wa,16392769731728,-8743869721228]⟩,⟨[r2X,rj0,r82,r2,rE,rm,rf,r0q,r04,rH,rp,rb,rh,r1G,r0E,r0R,ri,r0],[9,105172547187006,527244954625566,211682858342400,171284790217984,426573760096256,417942864328192,16997056489728,22331063624346,232745825913088,104277667047424,51302323831680,14930365613049,36370794114045,w2r,36034534665450,162462271845120,373624088411520]⟩,⟨[r2X,rp,rm,r3,rH,rd1,rE,ra,r2,rd,r5,rb,rg,rh,r1G,r0E,r0R,r0,rd2],[21,474789977465760,-425611668270576,552268477512848,491608375007628,52105815123474,16392769731728,332166026301900,952962767671392,332166026301900,39659798476032,119705422273920,315347628760032,34837519763781,84865186266105,w2s,84080580886050,871789539626880,26469877966280]⟩]
theorem Q4:WidePrice73.allOkay73 18 C13=true:=by decide +kernel
abbrev C14:List FQ.C:=[⟨[r2X,rq,r3,rd,r2,r10,r1,ra,rf,rp,r5,rb,rg,rh,rhy,rlr,r2F,rej,r0,r0i],[5,w0N,wG,wi,wF,w1O,wx,wi,wE,wt,wb,wy,wK,wu,32050690133719,wv,ww,wz,wC,wP]⟩,⟨[r2X,rq,r3,rd,r2,r1,ra,rf,rp,r5,rb,rg,rh,rls,rhz,r0i,r35,r10,r0,rd0],[5,w0N,wG,wi,wF,wx,wi,wE,wt,wb,wy,wK,wu,wv,w1O,wP,ww,w1O,wC,wz]⟩,⟨[r2X,rq,r3,rd,r2,rcs,r1,ra,rf,r0g,r5,rb,rg,rh,r0i,raG,r35,rbN,r0,rbf],[5,w0N,wG,wi,wF,32050690133719,wx,wi,wE,wt,wb,wy,wK,wu,wP,w1O,ww,wz,wC,wv]⟩,⟨[r2X,rq,rx,rd,r2,r10,r0M,ra,rf,rp,r5,rb,r0b,rh,r0Z,r04,r9C,rej,r0,rbf],[3,42931189145092,84040203097836,62443593441104,316064161362672,w7,22756747464210,62443593441104,160593875637996,48494392152060,wn,wp,12948581206284,w9,39846363701612,wc,wa,w7,wH,w8]⟩,⟨[r2X,rd,r97,r2,rf,ra,r04,r5,ri,rb,rh,rq,rfd,r0Z,rvo,r1I,r1n,rT,r0,r4d],[1,we,w2,58356954140660,wq,we,w0,w6,17487739442456,wf,w1,wO,w4,34526419820020,w3,w8,17661423222516,8007674370100,wm,11225099012822]⟩]
theorem Qb:WidePrice73.allOkay73 19 C14=true:=by decide +kernel
abbrev C15:List FQ.C:=[⟨[r2X,rd,rq,re,r2,rT,rf,ra,r04,r5,ri,rb,rh,rlb,rd3,rjj,rbN,r5Y,r1I,r0,r4d],[1,we,wO,wB,wA,26093921521268,wq,we,w0,w6,wh,wf,w1,w4,22052722175263,w3,w2,w8,8007674370100,wm,11225099012822]⟩,⟨[r2X,r97,r3,rbN,r2,raG,r0g,ra,rf,r04,r5,rb,rg,rh,rd,rjj,rfd,r1D,rq,r0,r4d],[5,11668658472421,wG,w2t,wF,48575710108104,wt,wi,wE,wx,wb,wy,wK,wu,wi,wv,ww,w1M,w0N,wC,265152242519086]⟩,⟨[r2X,r04,r97,rT,r3,r1D,rd,ra,rb,rbP,r2,rg,rh,rf,r5,rqq,rg8,r0g,rq,r0,r4d],[5,wx,9091974743473,w1M,44719447066672,51152393837052,152528174770256,152528174770256,wy,11114021986552,210839608102000,349775796607184,wu,82870007166928,wb,wv,ww,204609575348208,146882051301512,wC,260735070412318]⟩,⟨[r2X,r04,r0Z,rT,r3,r1D,rd,ra,rb,rbP,r2,rg,rh,rf,r5,rjj,rfd,r0g,rq,r0,r4d],[3,wc,65432807291716,w1P,5010928855668,14332184091399,w0B,w0B,wp,w7,170132638975032,w2u,w9,71542743684492,wn,w8,wa,w2v,w2w,wH,w2x]⟩]
theorem Qc:WidePrice73.allOkay73 20 C15=true:=by decide +kernel
abbrev C16:List FQ.C:=[⟨[r2X,rq,r3,rd,r2,r10,rp,ra,rf,r04,r5,rb,rg,rh,rg8,rlt,rF,rej,rb7,r6b,r0,r4d],[5,w0N,wG,wi,wF,w2t,wt,wi,wE,wx,wb,wy,wK,wu,ww,wv,11668658472421,w2t,w1M,40038371850500,wC,218477608629402]⟩,⟨[r2X,r04,rq,rT,r3,r1D,rd,ra,rb,rf,r2,rg,rh,rqq,r5,rbP,rbN,rnC,r0g,r5r,r0,r4d],[7,w1H,w2y,w2z,w2A,w2B,w0C,w0C,w1I,w2C,w2D,w2E,w1J,w1K,w2F,w2B,w2G,w1L,w2H,56053720590700,w2I,w2J]⟩,⟨[r2X,r04,rq,rT,r3,r1D,rd,ra,rb,rf,r2,rg,rh,rfd,r5,rbP,r0Z,rlt,r0g,r5r,r0,r4d],[3,wc,w2w,w1P,5010928855668,w7,w0B,w0B,wp,71542743684492,170132638975032,w2u,w9,wa,wn,w7,65432807291716,w8,w2v,w2r,wH,w2x]⟩,⟨[r2X,r04,rq,r1n,rT,r1D,rd,ra,rb,rf,r2,ri,rh,rfd,r5,r0Z,rlt,r7e,r0g,rbP,r0,r4d],[3,wc,38614995409664,4489877515488,w1P,w7,66759787176532,66759787176532,wp,w0z,175070862421980,3968826175308,w9,wa,wn,71249664692020,w8,w2r,48494392152060,w7,wH,82169689190526]⟩,⟨[r2X,r04,rq,rT,r3,r1D,rd,ra,r2,rf,rb,rg,rh,r5,rbP,rlt,rg8,r5r,r0g,rbN,r0,r4d],[7,w1H,w2y,w2z,w2A,61004799067893,w0C,w0C,w2D,w2C,w1I,w2E,w1J,w2F,4951078477193,w1K,w1L,w2s,w2H,w2z,w2I,w2J]⟩,⟨[r2X,r04,rq,rT,r3,r1D,rd,ra,rb,rf,r2,rg,rh,rlt,r5,rbP,rbN,rg8,r0g,r7e,r0,r4d],[7,w1H,w2y,w2G,w2A,66158166525789,w0C,w0C,w1I,w2C,w2D,w2E,w1J,w1K,w2F,w2B,w2G,w1L,w2H,w2s,w2I,w2J]⟩,⟨[r2X,r04,rq,re,rT,r1D,rd,ra,rb,rf,r2,rg,rh,rnC,r5,rbP,rd3,rjj,r0g,r7e,r0,r4d],[3,wc,w2w,125854685727764,32716403645858,14332184091399,w0B,w0B,wp,w0z,235565446266748,w2u,w9,wa,wn,w7,32716403645858,w8,w2v,w1P,wH,w2x]⟩]
theorem Q9:WidePrice73.allOkay73 21 C16=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG256Psi73psidx1098a0n0P
end
open ProximityPrize.SubmissionBinaryLower.GPayG256Psi73psidx1098a0n0P
open ProximityPrize.SubmissionBinaryLower.WidePrice73
open ProximityPrize.SubmissionBinaryLower.GPrice73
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
private theorem geFarG256Psi73psidx1098a0n0P {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G256Psi73psidx1098a0n0P:JRulesB72 .d .psi 256 ⟨118583215751424,118583215751424,-179518456319232,31634859647800,71770716032200,-103405575680000,-18960130144712,0,2481229291594,128923466526720,1888561832192,-5700258203520,-42396406547704,1658929512561,4041199346005,0,245398450376⟩ 4003837185050 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have x:=h.q.hL
  have u3:=h.q.hi
  have u7:=h.q.hr
  have u8:=h.limit
  have u9:=h.q.he.1
  have v0:=h.q.hv.1
  have v1:=h.q.he.2
  have v5:=h.pay.pos
  have v7:=hz.hw
  have v8:=h.q.hv.2
  have y2:=hz.hv
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have y : 0 ≤ max (T-2) 0 := le_max_right _ _
  have v3 : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 256≤z ∨ 4*(k-r+w)≤ -3*256 ∨ (4*(k-r+w)= -2*256 ∧ 4*256≤yJ ∧ -4*256≤yW) ∨ (4*(k-r+w)= -256 ∧ 2*256≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,c6,d6⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d,b4,b6,b7⟩|⟨d,b4,b6,b7,c9⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Q6 0 l re erz ezr s u3 v5 j un h.cz m d6 b7 y;exact p16 Q6 1 l re erz ezr s u3 v5 v3 un h.cz m d6 b7 j;exact p16 Q6 2 l re erz ezr s u3 v5 v3 un m d6 c9 y b7
  ·rcases h.noGPay with d|⟨d,b4⟩|d
   ·exact vd8 Q8 0 h.so v7 u9 az d h.b0 v0 v8 l
   ·rcases h.cash67 with j|⟨j,o⟩
    ·exact vd1 Q7 0 d j
    ·have mixZ:=pickZero73_1 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨t,a7⟩|⟨t,a7,b5⟩;exact p17 Q1 0 b4 v7 u7 ur d s v3 erz o v0 av h.cz x m a7 l;exact p17 Q1 1 a7 v7 u7 ur d s v3 erz o v0 av b4 x m b5 l
   ·rcases h.zeros60 with ⟨j,o⟩|⟨j,o⟩|⟨j,o,b1,b3⟩|⟨j,o,b1,b3⟩|⟨j,o,b1,b3⟩|⟨j,o,b1,b3⟩|⟨j,o,b1,b3⟩
    ·rcases h.cash67 with t|⟨t,a7⟩
     ·exact vd1 Q7 0 j t
     ·have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩|⟨a5,n,b8⟩;exact p17 Q1 2 o v7 v3 ur av s a7 erz j u7 h.cz x m n v0 l;exact p17 Q1 3 n v7 v3 ur av s a7 erz j u7 o x m b8 v0 l
    ·rcases h.vCases with t|⟨t,a7,b5,c2,c1,c3⟩
     ·have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩|⟨a5,n,b8⟩;exact p17 Q1 4 d u8 ez re v1 s o j ut h.cz x m n t y l;exact p17 Q1 5 n u8 ez re v1 s o j ut d x m b8 t y l
     ·obtain ⟨ve,vr,vw,_⟩:=y2 t
      have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩|⟨a5,n,b8⟩;exact p17 Q1 6 d u3 ez vr v8 s o uv j h.cz x m n a7 y l;exact p17 Q1 7 n u3 ez vr v8 s o uv j d x m b8 a7 y l
    ·have mixZ:=pickZero73_1 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨t,a7⟩|⟨t,a7,b5⟩;exact p17 Q1 8 b3 erz u9 u7 s v7 u8 j ut h.cz x m a7 y l;exact p17 Q1 9 a7 erz u9 u7 s v7 u8 j ut b3 x m b5 y l
    ·rcases h.vCases with t|⟨t,a7,b5,c2,c1,c3⟩
     ·have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩|⟨a5,n,b8⟩;rcases h.zero66 with a9|a9|a9|a9;exact vd1 Q7 0 a9 j;exact vd3 Q0 0 o a9;rcases h.zero67 with b2|b2|b2|⟨b2,d0⟩|b2|b2|b2;exact vd1 Q7 0 b2 j;exact vd3 Q0 0 o b2;exact p17 Q1 10 u7 u8 u9 s v0 b2 erz j ut h.cz x m n y l;exact p17 Q1 11 u8 d0 u7 erz s ezr u9 j ut h.cz x m n y l;exact p17 Q1 12 b3 b2 u9 u7 s ezr av erz j ut h.cz x m n y l;exact p17 Q1 13 b2 erz s ezr u8 u9 j ut h.cz x m n u7 y l;exact p17 Q1 14 b2 erz u8 u9 s ezr u7 j ut h.cz x m n y l;rcases h.zero67 with b2|b2|b2|⟨b2,d0⟩|b2|b2|b2;exact vd1 Q7 0 b2 j;exact vd3 Q0 0 o b2;exact p17 Q1 15 u3 v0 u7 u9 s a9 b2 j ut h.cz x m n erz y l;exact p17 Q1 16 re u9 u3 a9 erz s t b2 j ut h.cz x m n y l;exact p17 Q1 17 b3 b2 a9 u9 s av erz ezr j un h.cz x m n y l;exact p17 Q1 18 b2 a9 erz u9 s av u3 ezr j u7 h.cz x m n y l;exact p17 Q1 19 b2 a9 u3 erz u7 s t b1 j ut h.cz x m n y l;exact p17 Q1 20 n re u3 erz s t v1 j ut b3 x m b8 u8 y l
     ·obtain ⟨ve,vr,vw,_⟩:=y2 t
      have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩|⟨a5,n,b8⟩;exact p17 Q1 21 b3 vr ez erz s u3 ut uv j h.cz x m n a7 y l;exact p17 Q1 22 n vr ez erz s u3 ut uv j b3 x m b8 a7 y l
    ·have mixZ:=pickZero73_1 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨t,a7⟩|⟨t,a7,b5⟩;exact p17 Q1 23 b3 ut ezr erz s b1 v0 j h.cz x m a7 y l;exact p17 Q1 24 a7 ut ezr erz s b1 v0 j b3 x m b5 y l
    ·rcases h.vCases with t|⟨t,a7,b5,c2,c1,c3⟩
     ·have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩|⟨a5,n,b8⟩;rcases h.zero67 with a9|a9|a9|⟨a9,c0⟩|a9|a9|a9;exact vd1 Q7 0 a9 j;exact vd3 Q0 1 a9 o;exact p17 Q1 25 u8 v0 u7 s a9 u9 j ut h.cz x m n erz y l;exact p17 Q1 26 c0 erz u7 u9 s u8 ezr j v0 h.cz x m n y l;exact p17 Q1 27 b3 a9 u9 u7 s erz u3 ezr j ut h.cz x m n y l;exact p17 Q1 28 a9 u9 u7 s erz u8 ezr j ut h.cz x m n y l;exact p17 Q1 29 a9 u9 erz s u8 u7 ezr j ut h.cz x m n y l;exact p17 Q1 30 n d u3 t s re v1 j ut b3 x m b8 u8 y l
     ·obtain ⟨ve,vr,vw,_⟩:=y2 t
      have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩|⟨a5,n,b8⟩;exact p17 Q1 31 b3 d ez u3 s vr v8 uv j h.cz x m n a7 y l;exact p17 Q2 0 n d ez u3 s vr v8 uv j b3 x m b8 a7 y l
    ·rcases h.vCases with t|⟨t,a7,b5,c2,c1,c3⟩
     ·have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩|⟨a5,n,b8⟩;rcases h.zero67 with a9|a9|a9|⟨a9,c0⟩|a9|a9|a9;exact vd1 Q7 0 a9 j;exact vd3 Q0 1 a9 o;exact p17 Q2 1 v0 u7 s u8 a9 u9 j ut h.cz x m n erz y l;exact p17 Q2 2 c0 u9 u7 u8 s ezr erz j v0 h.cz x m n y l;exact p17 Q2 3 b3 a9 ezr s erz u7 j ut h.cz x m n u9 y l;exact p17 Q2 4 a9 u7 t u8 s erz j ut h.cz x m n re y l;exact p17 Q2 5 a9 erz u9 u8 s u7 j ut h.cz x m n ezr y l;exact p17 Q2 6 n erz t s re v1 j ut b3 x m b8 u8 y l
     ·obtain ⟨ve,vr,vw,_⟩:=y2 t
      have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩|⟨a5,n,b8⟩;exact p17 Q2 7 b3 erz ez u3 s vr v8 uv j h.cz x m n a7 y l;exact p17 Q2 8 n erz ez u3 s vr v8 uv j b3 x m b8 a7 y l
  ·rcases h.noGPay with d|⟨d,b4⟩|d
   ·exact vd8 Q8 1 h.so v7 az d h.b0 v0 v8 u9 l
   ·rcases h.cash67 with j|⟨j,o⟩
    ·exact vd1 Q7 0 d j
    ·have mixZ:=pickZero73_2 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨t,a7⟩
     ·exact p17 Q2 9 b4 v7 u7 ur av s v3 o v0 d h.cz x m a7 erz l
   ·rcases h.zeros60 with ⟨j,o⟩|⟨j,o⟩|⟨j,o,b1,b3⟩|⟨j,o,b1,b3⟩|⟨j,o,b1,b3⟩|⟨j,o,b1,b3⟩|⟨j,o,b1,b3⟩
    ·rcases h.cash67 with t|⟨t,a7⟩
     ·exact vd1 Q7 0 j t
     ·have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 10 o v7 j ur v0 s a7 erz u7 av h.cz x m n v3 l
    ·rcases h.vCases with t|⟨t,a7,b5,c2,c1,c3⟩
     ·have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 11 d u8 ez re v1 s o j ut h.cz x m n t y l
     ·obtain ⟨ve,vr,vw,_⟩:=y2 t
      have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 12 d u3 ez vr v8 s o uv j h.cz x m n a7 y l
    ·have mixZ:=pickZero73_2 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨t,a7⟩
     ·exact p17 Q2 13 b3 erz u9 u7 s v7 u8 j ut h.cz x m a7 y l
    ·rcases h.vCases with t|⟨t,a7,b5,c2,c1,c3⟩
     ·have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 14 b3 re u3 erz s t v1 j ut h.cz x m n u8 y l
     ·obtain ⟨ve,vr,vw,_⟩:=y2 t
      have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 15 b3 vr ez erz s u3 ut uv j h.cz x m n a7 y l
    ·have mixZ:=pickZero73_2 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨t,a7⟩
     ·exact p17 Q2 16 b3 ut ezr erz s b1 v0 j h.cz x m a7 y l
    ·rcases h.vCases with t|⟨t,a7,b5,c2,c1,c3⟩
     ·have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 17 b3 d u3 t s re v1 j ut h.cz x m n u8 y l
     ·obtain ⟨ve,vr,vw,_⟩:=y2 t
      have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 18 b3 d ez u3 s vr v8 uv j h.cz x m n a7 y l
    ·rcases h.vCases with t|⟨t,a7,b5,c2,c1,c3⟩
     ·have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 19 b3 erz t s re v1 j ut h.cz x m n u8 y l
     ·obtain ⟨ve,vr,vw,_⟩:=y2 t
      have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 20 b3 erz ez u3 s vr v8 uv j h.cz x m n a7 y l
  ·rcases h.noGPay with d|⟨d,b4⟩|d
   ·exact vd8 Q8 2 h.so v7 az d h.b0 v0 v8 u9 l
   ·rcases h.cash67 with j|⟨j,o⟩
    ·exact vd1 Q7 0 d j
    ·have mixZ:=pickZero73_3 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨t,a7⟩
     ·exact p17 Q2 21 b4 v7 u7 ur av s v3 o v0 d h.cz x m a7 erz l
   ·rcases h.zeros60 with ⟨j,o⟩|⟨j,o⟩|⟨j,o,b1,b3⟩|⟨j,o,b1,b3⟩|⟨j,o,b1,b3⟩|⟨j,o,b1,b3⟩|⟨j,o,b1,b3⟩
    ·rcases h.cash67 with t|⟨t,a7⟩
     ·exact vd1 Q7 0 j t
     ·have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 22 o v7 j ur v0 s a7 erz u7 av h.cz x m n v3 l
    ·rcases h.vCases with t|⟨t,a7,b5,c2,c1,c3⟩
     ·have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 23 d u8 ez re v1 s o j ut h.cz x m n t y l
     ·obtain ⟨ve,vr,vw,_⟩:=y2 t
      have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 24 d u3 ez vr v8 s o uv j h.cz x m n a7 y l
    ·have mixZ:=pickZero73_3 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨t,a7⟩
     ·exact p17 Q2 25 b3 erz u9 u7 s v7 u8 j ut h.cz x m a7 y l
    ·rcases h.vCases with t|⟨t,a7,b5,c2,c1,c3⟩
     ·have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 26 b3 re u3 erz s t v1 j ut h.cz x m n u8 y l
     ·obtain ⟨ve,vr,vw,_⟩:=y2 t
      have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 27 b3 vr ez erz s u3 ut uv j h.cz x m n a7 y l
    ·have mixZ:=pickZero73_3 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨t,a7⟩
     ·exact p17 Q2 28 b3 ut ezr erz s b1 v0 j h.cz x m a7 y l
    ·rcases h.vCases with t|⟨t,a7,b5,c2,c1,c3⟩
     ·have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 29 b3 d u3 t s re v1 j ut h.cz x m n u8 y l
     ·obtain ⟨ve,vr,vw,_⟩:=y2 t
      have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 30 b3 d ez u3 s vr v8 uv j h.cz x m n a7 y l
    ·rcases h.vCases with t|⟨t,a7,b5,c2,c1,c3⟩
     ·have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q2 31 b3 erz t s re v1 j ut h.cz x m n u8 y l
     ·obtain ⟨ve,vr,vw,_⟩:=y2 t
      have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,n⟩
      ·exact p17 Q5 0 b3 erz ez u3 s vr v8 uv j h.cz x m n a7 y l
  ·rcases cashZ with d|d|⟨d,b4,b6⟩|⟨d,b4⟩|d
   ·have mixZ:=pickZero73_4 (by decide) l mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨j,o,b1⟩|⟨j,o,b1⟩|⟨j,o⟩
    ·exact p16 Q6 3 d ez kwz s u3 kz v5 uk v3 x m b1 uv y l
    ·exact p16 Q6 4 d ez kwz s u3 kz v5 uk v3 x m b1 uv y l
    ·rcases h.vCases with t|⟨t,a7,b5,c2,c1,c3⟩
     ·rcases h.fix with a5|⟨a5,n,b8⟩;rcases splitGap53 h.q.hp (by decide) (63) with a9|a9;exact vd6 Qa 0 kwz a9 v0 ez j;rcases splitMultiple53 hb0 (by decide) (-3) with b2|b2;exact p16 Q6 5 v1 d ut s u3 h.q.hK v5 a5 t kwz x m o y b2;rcases h.zeros60 with ⟨b9,c4⟩|⟨b9,c4⟩|⟨b9,c4,c7,d1⟩|⟨b9,c4,c7,d1⟩|⟨b9,c4,c7,d1⟩|⟨b9,c4,c7,d1⟩|⟨b9,c4,c7,d1⟩;exact vd1 Q7 0 b9 a5;rcases splitGap53 (remAeps73 a) (by decide) (0) with d3|d3;rcases step53 r (128) with d2|d2;exact p16 Q6 6 a5 d2 d t s h.q.hK u3 v5 ut a9 x m o y;exact p18 Q3 0 t v1 d ay s c4 u3 v5 a5 ut d2 x m o d3 y b2;rcases step53 k (0) with d2|d2;rcases step53 r (128) with d7|d7;exact p16 Q6 7 t d d7 s a5 u3 v5 uk ut a9 x m o y;exact p16 Q6 8 d2 h.so ez d v0 s h.b0 v5 a5 ut d7 x m o y b2;exact p16 Q6 9 t ez d u3 s d2 v5 a5 ut a9 x m o y;exact p17 Q5 1 ez u3 h.so d s h.b0 c7 h.pay.floor a5 ut c4 x m o v1 y j;exact p17 Q5 2 d1 u3 h.so d s h.b0 c7 t a5 ut c4 x m o v1 y j;exact p17 Q5 1 ez u3 h.so d s h.b0 c7 h.pay.floor a5 ut c4 x m o v1 y j;exact p17 Q5 3 v1 t h.so d s h.b0 d1 c7 a5 ut c4 x m o u3 y j;exact p17 Q5 4 v1 u3 h.so d s h.b0 d1 c7 a5 ut c4 x m o ez y j;rcases h.uCases with a9|⟨a9,c0,c8,c5,d8⟩;rcases splitGap53 h.q.hp (by decide) (63) with b2|b2;exact vd6 Qa 1 kwz v0 b2 ez j;rcases splitGap53 h.modT (by decide) (0) with b9|b9;exact vd2 Qe 0 a5 a9 b9;exact p16 Q6 10 b9 un h.q.hK d t s u3 v5 v3 b2 x m o v1;rcases splitGap53 h.q.hp (by decide) (63) with b2|b2;exact vd6 Qa 2 kwz ez b2 v0 j;exact p17 Q5 5 c8 b2 d v3 s d8 b8 ut t ez x m o um v1 j
     ·obtain ⟨ve,vr,vw,_⟩:=y2 t
      rcases h.neg hz with a5|⟨a5,n⟩;exact p16 Q6 11 a5 ez d u3 s h.b0 h.so v5 uv c1 x m o t y j;rcases splitGap53 h.q.hp (by decide) (64) with a9|a9;exact vd5 Qg 0 t n ve a9 j;exact p16 Q6 12 ez c1 d u3 s ut v5 uv a9 x m o y kz
   ·have mixZ:=pickZero73_4 (by decide) l mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨j,o,b1⟩|⟨j,o,b1⟩|⟨j,o⟩;exact vd3 Q0 2 j d;exact vd3 Q0 2 j d;exact p16 Q6 13 ez kwz s u3 kz v5 uk v3 h.cz x m o uv y d
   ·exact p16 Q6 14 ez kwz s u3 kz v5 uk v3 h.cz x m b6 uv d y
   ·have mixZ:=pickZero73_4 (by decide) l mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨j,o,b1⟩|⟨j,o,b1⟩|⟨j,o⟩;exact p16 Q6 15 ez kwz s u3 kz v5 uk v3 h.cz x m b1 uv l y;exact p16 Q6 16 o ez kwz s u3 kz v5 uk v3 x m b1 uv l y;exact vd3 Q0 3 d j
   ·exact vd3 Q0 4 d l
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d:=h.q.hi
  have u2:=h.q.hc
  have u3:=h.q.hL
  have u4:=h.pay.pos
  have u5:=h.q.hv.2
  have u7:=h.q.he.1
  have u9:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have y : 0 ≤ max (T-2) 0 := le_max_right _ _
  have o : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨l,a6⟩|⟨l,a6⟩|⟨l,a6,c6⟩|⟨l,a6,c6⟩|⟨l,a6⟩
  ·rcases hf with t|t;rcases geFarG256Psi73psidx1098a0n0P more with j|j|j;rcases costs53 mix hp with ⟨m,s⟩|⟨m,s,x⟩|⟨m,s,x⟩|⟨m,s⟩;exact p17 Q5 6 h.so j ie d u5 u2 h.b0 t u4 uv o h.cz u3 a6 s y hg;exact p17 Q5 7 h.so j ie d u5 u2 h.b0 t u4 uv o h.cz u3 a6 x y hg;exact vd3 Q0 5 l m;exact vd3 Q0 6 l m;rcases costs53 mix hp with ⟨m,s⟩|⟨m,s,x⟩|⟨m,s,x⟩|⟨m,s⟩;exact p18 Q3 1 j h.so t d av u2 h.b0 ie u5 u4 uv o h.cz u3 a6 s y hg;exact p17 Q5 8 h.so m ie t d u5 u2 h.b0 u4 uv o h.cz u3 a6 x y hg;exact vd3 Q0 5 l m;exact vd3 Q0 6 l m;rcases costs53 mix hp with ⟨m,s⟩|⟨m,s,x⟩|⟨m,s,x⟩|⟨m,s⟩;exact p17 Q5 9 h.so j u5 d u2 h.b0 ie t u4 uv o h.cz u3 a6 s y hg;exact p17 Q5 10 h.so l ie d u5 u2 h.b0 j u4 uv o h.cz u3 a6 x y hg;exact vd3 Q0 5 l m;exact vd3 Q0 6 l m;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,b1⟩|⟨j,n,b1⟩|⟨j,n⟩;exact p18 Q3 2 l t ie h.so d u2 h.b0 u7 av u4 o un h.cz u3 a6 n y hg;exact p18 Q3 3 h.so l ie u7 d u2 h.b0 av t u4 o un h.cz u3 a6 b1 y hg;exact vd3 Q0 5 l j;exact vd3 Q0 6 l j
  ·rcases hf with t|t;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,b1⟩|⟨j,n,b1⟩|⟨j,n⟩;exact vd3 Q0 7 l j;exact p17 Q5 11 h.so l u5 d u2 h.b0 ie t u4 uv o h.cz u3 a6 b1 y hg;exact vd3 Q0 8 l j;exact vd3 Q0 9 l j;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,b1⟩|⟨j,n,b1⟩|⟨j,n⟩;exact vd3 Q0 7 l j;exact p18 Q3 4 h.so l ie u7 d u2 h.b0 av t u4 o un h.cz u3 a6 b1 y hg;exact vd3 Q0 8 l j;exact vd3 Q0 9 l j
  ·rcases hf with t|t;rcases id hp with j|⟨j,n⟩|j;exact vd3 Q0 10 j l;rcases costs53 mix hp with ⟨m,s⟩|⟨m,s,x⟩|⟨m,s,x⟩|⟨m,s⟩;exact vd3 Q0 11 m l;exact vd3 Q0 10 s l;exact p17 Q5 12 u4 h.so t ie d u2 h.b0 hg u5 uv o h.cz n c6 x y l;exact vd3 Q0 12 j m;rcases costs53 mix hp with ⟨m,s⟩|⟨m,s,x⟩|⟨m,s,x⟩|⟨m,s⟩;exact vd3 Q0 6 m j;exact vd3 Q0 13 s j;exact vd3 Q0 12 m j;exact p17 Q5 13 u4 h.so t ie d u2 h.b0 hg u5 uv o h.cz u3 c6 s y j;rcases id hp with j|⟨j,n⟩|j;exact vd3 Q0 10 j l;rcases costs53 mix hp with ⟨m,s⟩|⟨m,s,x⟩|⟨m,s,x⟩|⟨m,s⟩;exact vd3 Q0 11 m l;exact vd3 Q0 10 s l;rcases splitGap53 h.modT (by decide) (0) with a5|a5;exact p18 Q3 5 u4 h.so t av ie d u2 h.b0 u7 hg a5 un h.cz n c6 x y j;exact p18 Q3 6 a5 h.so t o ie d u2 h.b0 u7 hg un u4 h.cz n c6 x av j;exact vd3 Q0 12 j m;rcases costs53 mix hp with ⟨m,s⟩|⟨m,s,x⟩|⟨m,s,x⟩|⟨m,s⟩;exact vd3 Q0 6 m j;exact vd3 Q0 13 s j;exact vd3 Q0 12 m j;exact p18 Q3 7 u9 t av ie d hw her cm h.q.he.2 o un h.cz u3 c6 s y j
  ·rcases hf with t|t;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,b1⟩|⟨j,n,b1⟩|⟨j,n⟩;exact vd3 Q0 14 j l;exact vd3 Q0 15 n l;exact vd3 Q0 16 j l;exact p18 Q3 8 hw u9 ie av d u2 t hg u5 uv o h.cz u3 c6 n y l;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,b1⟩|⟨j,n,b1⟩|⟨j,n⟩;exact vd3 Q0 14 j l;exact vd3 Q0 15 n l;exact vd3 Q0 16 j l;exact p18 Q3 9 u9 t av ie her h.q.he.2 hw cm d o un h.cz u3 c6 n y l
  ·rcases hf with t|t;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,b1⟩|⟨j,n,b1⟩|⟨j,n⟩;exact vd3 Q0 17 j l;exact vd3 Q0 18 n l;exact vd3 Q0 19 j l;exact p18 Q3 10 hw u9 ie av d u2 t hg u5 uv o h.cz u3 a6 n y l;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,b1⟩|⟨j,n,b1⟩|⟨j,n⟩;exact vd3 Q0 17 j l;exact vd3 Q0 18 n l;exact vd3 Q0 19 j l;exact p18 Q3 11 l u9 ie o t her h.q.he.2 av cm hw d un h.cz u3 a6 n y
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o:=h.q.hi
  have d:=h.pay.pos
  have u0:=h.q.he.1
  have u2:=h.q.hc
  have u6:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have s : 0 ≤ max (T-2) 0 := le_max_right _ _
  have x : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a8⟩:=mixCell
     exact p19 Qb 0 hk u0 h.so o j u2 h.b0 ie av d x un h.cz wax0 wax1 a8 lmu s hg
    ·rcases nearDiv53 nuq with n|⟨n,a4⟩
     ·have l:=j
      have m:=j
      obtain ⟨a9,c0⟩:=mixCell
      exact p18 Q3 12 h.so hk u6 o j u2 h.b0 ie d uv x h.cz wax0 wax1 c0 lmu s hg
     ·have l:=j
      have m:=j
      obtain ⟨a9,c0⟩:=mixCell
      exact p18 Q3 13 h.so n u6 o hk u2 h.b0 d uv x h.cz ie wax1 c0 wax0 m s hg
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a8,b8,d4⟩:=mixCell
     exact p19 Qb 1 hk u0 h.so o u2 h.b0 ie av d x un h.cz wax3 wax0 hg d4 l s wax1
    ·rcases nearDiv53 nuq with n|⟨n,a4⟩
     ·have l:=j
      have m:=j
      obtain ⟨a9,c0,c8,c5⟩:=mixCell
      exact p18 Q3 14 h.so hk u6 o u2 h.b0 ie d uv x h.cz wax3 wax0 hg c5 m s wax1
     ·have l:=j
      have m:=j
      obtain ⟨a9,c0,c8,c5⟩:=mixCell
      exact p18 Q3 15 h.so u6 o hk u2 h.b0 ie d uv x h.cz wax3 wax0 hg c5 n m s
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a8,b8,d4⟩:=mixCell
     exact p19 Qb 2 hk u0 h.so o wax0 u2 h.b0 ie av d x un h.cz hg j d4 lmu s wax3
    ·rcases nearDiv53 nuq with n|⟨n,a4⟩
     ·have l:=j
      have m:=j
      obtain ⟨a9,c0,c8,c5⟩:=mixCell
      exact p18 Q3 16 h.so hk u6 o wax0 u2 h.b0 ie d uv x h.cz hg j c5 lmu s wax3
     ·have l:=j
      have m:=j
      obtain ⟨a9,c0,c8,c5⟩:=mixCell
      exact p18 Q3 17 h.so u6 o wax0 u2 h.b0 ie d uv x h.cz hg hk c5 n m s wax3
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a8,b8⟩:=mixCell
     exact p19 Qb 3 hk re h.so o j g0x0 h.b0 ie av d x uk h.cz rv cm b8 lmu s wax2
    ·have n:=j
     have l:=j
     obtain ⟨m,a8,b8⟩:=mixCell
     obtain ⟨a9,c0,c8⟩:=jetCell
     rcases h.vCases with b2|⟨b2,d0,d9,e0,e2,e5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with b9|b9;exact p17 Q5 14 hk h.q.hs u0 b2 g0x0 h.q.hr o d b9 h.cz b8 wax0 ur cm s wax2;exact p17 Q5 15 hk h.q.hs u0 b9 b2 g0x0 o d x un h.cz b8 wax0 h.q.hr cm wax2
     ·have vr:=hv b2
      exact p17 Q5 16 h.so hk g0x0 h.b0 o ie d uv e2 h.cz b8 wax0 rv b2 cm s wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with j|j;rcases nu2 with n|n;rcases nu with l|l;exact p21 Q9 0 hk u0 h.so o j av h.b0 ie cm d x un h.cz y2 y hL lmu3 l n s g0x0;exact p21 Q9 1 cm hk l u0 j h.so h.b0 x ie o un h.cz y d lmu3 lmu y2 av n s g0x0;rcases nu with l|l;exact p21 Q9 2 cm hk n u0 j h.so h.b0 x ie o un h.cz y2 d lmu3 rv y av l s g0x0;exact p21 Q9 3 cm hk ur n j h.so h.b0 x ie o uv h.cz y2 d rv y l av lmu3 s g0x0;rcases nearDiv53 nuq3 with n|⟨n,a4⟩;rcases nu2 with l|l;rcases nu with m|m;exact p21 Q9 4 cm hk j u0 l h.so h.b0 o ie x un h.cz d lmu2 y y2 m av lmu3 s g0x0;exact p21 Q9 5 cm hk j u0 l h.so h.b0 x ie o un h.cz y d lmu2 lmu3 y2 av m s g0x0;rcases nu with m|m;exact p21 Q9 6 cm hk u6 j m h.so h.b0 x ie o un h.cz y2 d lmu n y av l s g0x0;exact p20 Qc 0 h.so hk u6 o j ie h.b0 cm d uv x h.cz y2 n y lmu3 m l s g0x0;rcases nu2 with l|l;rcases nu with m|m;exact p20 Qc 1 n u0 lmu2 o l av h.b0 ie cm d x un h.cz h.so y y2 m hk s g0x0;exact p20 Qc 2 cm n m u0 l h.so h.b0 x lmu2 o un h.cz ie d y y2 av hk s g0x0;rcases nu with m|m;exact p20 Qc 3 cm rv l u0 m h.so h.b0 x lmu o un h.cz ie d y y2 av hk s g0x0;exact p19 Qb 4 h.so n o ie h.b0 cm d uv x h.cz hk y2 rv y m ur l s g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have t:=h.q.hi
  have u0:=h.q.hL
  have u3:=h.q.he.1
  have u8:=h.pay.pos
  have u9:=high.w2
  have v1:=h.q.ha
  have v2:=h.q.he.2
  have v3:=h.q.hv.1
  have v5:=h.q.hc
  have v6:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have s : 0 ≤ max (T-2) 0 := le_max_right _ _
  have u7 : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have fresh73:4*(k-r+w)≤2*256 ∨ 4*(k-r+w)=3*256 ∧ -3*256≤yW ∨ 4*256≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Q8 3 hw m h.b0 v6 v3 h.so v1 wax0 hg
   ·exact vd8 Q8 4 v3 v1 v6 wax0 h.b0 hw h.so m hg
   ·obtain ⟨j,n,o⟩:=mixCell
    exact p18 Q3 18 hw av v3 u7 ie h.so v5 h.b0 v1 hg m u8 h.cz wax1 wax2 o s wax0
   ·rcases fresh73 with j|⟨j,n⟩|j;exact vd3 Q0 20 j wax0;exact p18 Q3 19 ie m av h.so u3 t v5 h.b0 u8 hg u7 un h.cz u0 wax1 n s wax0;exact vd3 Q0 21 wax0 j
   ·obtain ⟨j,n,o,d⟩:=jetCell
    obtain ⟨l,x,b1,b3⟩:=mixCell
    exact p18 Q3 20 h.b0 m h.so u3 t v5 ie u8 av u7 un h.cz wax1 wax3 b3 hg s wax0
   ·obtain ⟨j,n,o⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with l|l;rcases splitGap53 h.q.hp (by decide) (89) with a2|a2;rcases step53 k (165) with a5|a5;exact vd8 Q8 5 m v3 v6 v1 h.so h.b0 hg a5 wax0;rcases step53 i (0) with a9|a9;exact vd9 Qd 0 la h.b0 a9 v2 m v1 hg a2 v3 wax0;exact p18 Q3 21 u8 a9 ie m v5 a5 v1 hg v6 av l h.cz u0 wax2 o s wax0;rcases h.vCases with a5|⟨a5,a8,b8,d4,e3,e4⟩;rcases h.uCases with a9|⟨a9,c0,c8,c5,d8⟩;rcases h.highCash64 high with ⟨b2,d0⟩|b2|⟨b2,d0,d9,e0⟩|⟨b2,d0,d9,e0⟩;exact vd2 Qe 0 b2 a9 l;exact p18 Q3 22 m a2 u8 u3 t g0x0 a9 cm a5 l h.cz u0 wax2 o b2 s wax0;exact p18 Q3 23 l m u3 h.so t v5 h.b0 hg u8 a9 d0 h.cz u0 wax2 o a5 s wax0;exact p18 Q3 24 h.pay.floor v2 m h.so v6 v5 h.b0 d9 hg a9 l h.cz u0 wax2 o v3 s wax0;rcases splitGap53 h.q.hp (by decide) (90) with b2|b2;exact p18 Q3 25 h.b0 m u8 c8 t v5 h.so b2 hg um l h.cz u0 wax2 o a5 s wax0;exact p17 Q5 17 u8 b2 h.so a5 g0x0 u3 um h.b0 t l h.cz u0 wax2 o cm s wax0;exact p18 Q3 26 cm m a2 u8 ie g0x0 a8 t uv l h.cz u0 wax2 o a5 s wax0;rcases splitGap53 h.q.hp (by decide) (89) with a2|a2;exact p18 Q3 27 la h.b0 u7 h.so m v5 v1 u8 hg l un a2 h.cz u0 wax2 o av wax0;exact p17 Q5 18 ie a2 u8 v2 cm g0x0 h.b0 un l u7 h.cz u0 wax2 o h.so t wax0
   ·rcases h.mains60 high with ⟨j,n⟩|⟨j,n,o,d⟩|⟨j,n,o,d⟩|⟨j,n,o,d,c9⟩|⟨j,n,o,d,c9⟩
    ·rcases h.cash67 with l|⟨l,x⟩
     ·exact vd1 Q7 0 j l
     ·obtain ⟨a2,a7,b5,_⟩:=mixCell
      exact p18 Q3 28 n cm m ie u7 g0x0 lm j u9 av h.cz wax1 wax2 b5 uv t wax0
    ·obtain ⟨l,x,b1,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (85) with a2|a2;rcases step53 r (170) with a5|a5;exact vd7 Qf 0 v3 v6 n a5 lm hg m v1;rcases h.vCases with a9|⟨a9,c0,c8,c5,d8,e6⟩;rcases step53 p (798) with b2|b2;exact vd9 Qd 1 d m v6 v3 g0x0 n v2 b2 a2 wax0;rcases step53 k (213) with b9|b9;exact p18 Q3 29 m a2 b9 v6 a5 g0x0 cm b2 o j ut h.cz wax1 wax2 b1 s wax0;rcases step53 p (834) with d3|d3;exact p18 Q3 30 d a2 d3 av v2 hg v5 b9 m j un h.cz wax1 wax2 b1 s wax0;exact p18 Q3 31 m a2 av v1 o g0x0 cm d3 a5 j a9 h.cz wax1 wax2 b1 s wax0;exact vd7 Qf 1 m a9 c0 u9 hg v6 a2 v2;rcases h.vCases with a5|⟨a5,a8,b8,d4,e3,e4⟩;exact p18 Q4 0 d m a5 u3 t g0x0 n cm j ut h.cz wax1 wax2 b1 a2 s wax0;exact p18 Q4 1 d ie a5 m g0x0 t cm a2 uv j h.cz wax1 wax2 b1 a8 s wax0
    ·rcases h.vCases with l|⟨l,x,b1,b3,d5,e1⟩
     ·obtain ⟨a2,a7,b5,_⟩:=mixCell
      rcases step53 k (213) with a5|a5;exact vd8 Q8 6 lm l g0x0 v2 n a5 m wax0;rcases step53 p (834) with a9|a9;rcases step53 a (0) with b2|b2;exact vd9 Qd 2 d a5 m b2 o g0x0 l v2 wax0 a9;exact p18 Q4 2 d m v2 b2 cm g0x0 a5 l j ut h.cz wax1 wax2 b5 t s wax0;exact p18 Q4 3 a5 hg a9 t o v5 av v1 m j l h.cz wax1 wax2 b5 s wax0
     ·exact vd6 Qa 3 t o u9 v2 l x
    ·obtain ⟨l,x,b1,_⟩:=mixCell
     exact p18 Q4 4 d t u3 m lm g0x0 n cm j ut h.cz wax1 wax2 b1 ie s wax0
    ·obtain ⟨l,x,b1,_⟩:=mixCell
     exact p18 Q4 5 d u3 cm n m g0x0 t lm j ut h.cz wax1 wax2 b1 ie s wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,n⟩|⟨j,n,o,d⟩|⟨j,n,o,d⟩|⟨j,n,o,d,c9⟩|⟨j,n,o,d,c9⟩
     ·rcases h.cash67 with l|⟨l,x⟩
      ·exact vd1 Q7 0 j l
      ·obtain ⟨a2,a7⟩:=mixCell
       exact p18 Q4 6 n cm ie m g0x0 u7 j u9 lm av h.cz u0 y7 a7 uv t wax0
     ·obtain ⟨l,x⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (85) with a2|a2;exact p18 Q4 7 d m u9 lm v3 g0x0 cm j ut h.cz u0 y7 x a2 s wax0;exact p18 Q4 8 d n t cm o g0x0 ie m j ut h.cz u0 y7 x a2 s wax0
     ·rcases h.vCases with l|⟨l,x,b1,b3,d5,e1⟩
      ·obtain ⟨a2,a7⟩:=mixCell
       exact p18 Q4 9 d cm v1 lm g0x0 t n l j ut h.cz u0 y7 a7 m s wax0
      ·exact vd6 Qa 3 t o u9 v2 l x
     ·obtain ⟨l,x⟩:=mixCell
      exact p18 Q4 10 d t u3 m lm g0x0 n cm j ut h.cz u0 y7 x ie s wax0
     ·obtain ⟨l,x⟩:=mixCell
      exact p18 Q4 11 d t cm n u3 g0x0 m lm j ut h.cz u0 y7 x ie s wax0
    ·rcases h.mains60 high with ⟨j,n⟩|⟨j,n,o,d⟩|⟨j,n,o,d⟩|⟨j,n,o,d,c9⟩|⟨j,n,o,d,c9⟩
     ·rcases h.cash67 with l|⟨l,x⟩
      ·exact vd1 Q7 0 j l
      ·obtain ⟨a2,a7⟩:=mixCell
       exact p18 Q4 12 n cm ie m g0x0 u7 j u9 av lm h.cz u0 wax1 a7 uv t ge8
     ·obtain ⟨l,x⟩:=mixCell
      exact p18 Q4 13 d m n lm u3 g0x0 cm t u9 j ut h.cz u0 wax1 x s ge8
     ·rcases h.vCases with l|⟨l,x,b1,b3,d5,e1⟩
      ·obtain ⟨a2,a7⟩:=mixCell
       exact p18 Q4 14 d t cm v1 g0x0 lm n l j ut h.cz u0 wax1 a7 m s ge8
      ·exact vd6 Qa 4 u9 o t v2 l x
     ·obtain ⟨l,x⟩:=mixCell
      exact p18 Q4 15 d lm u3 m n g0x0 t cm j ut h.cz u0 wax1 x ie s ge8
     ·obtain ⟨l,x⟩:=mixCell
      exact p18 Q4 16 d t cm n u3 g0x0 m lm j ut h.cz u0 wax1 x ie s ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with j|⟨j,n⟩|j;exact p18 Q4 17 av m u3 g0x1 t j h.b0 ie h.so u8 u7 un h.cz u0 y y2 s g0x0;exact p18 Q4 18 h.so t av g0x1 m u3 h.b0 u8 g0x0 ie u7 un h.cz n y y2 s j;rcases h.mains60 high with ⟨l,x⟩|⟨l,x,b1,b3⟩|⟨l,x,b1,b3⟩|⟨l,x,b1,b3,d5⟩|⟨l,x,b1,b3,d5⟩;exact p18 Q4 19 x g0x1 u9 lm av ie g0x0 m u7 t h.cz u0 y y2 uv l j;exact p18 Q4 20 b3 u3 t g0x1 lm m x g0x0 l ut h.cz u0 y y2 u9 s j;exact p18 Q4 21 b3 g0x1 g0x0 high.w5 u9 t ie ut uv l h.cz u0 y y2 m s j;exact p18 Q4 22 b3 t g0x0 m lm x u3 g0x1 l ut h.cz u0 y y2 ie s j;exact p18 Q4 23 b3 g0x1 t x m u3 g0x0 lm l ut h.cz u0 y y2 ie s j
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with j|⟨j,n,o⟩|j;exact p18 Q4 24 av g0x1 u3 j t m h.b0 ie h.so u8 u7 un h.cz u0 y y2 s g0x0;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p18 Q4 25 u8 g0x1 t av u3 m u9 h.b0 v3 g0x0 l h.so h.cz n y y2 s v1;exact p18 Q4 26 l g0x1 t av u3 m u9 h.b0 u7 h.so un u8 h.cz n y y2 v3 g0x0;exact p18 Q4 27 j g0x0 t lm m ie h.pay.floor cm u9 av u7 h.cz u0 y y2 uv s
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q4 28 av m u3 u9 g0x1 lm h.b0 t h.so u8 u7 un h.cz u0 y y2 s g0x0

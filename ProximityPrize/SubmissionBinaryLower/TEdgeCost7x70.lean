import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG128Psi73psidx301a0n0Y1
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
def w0:Int:=4401211026614382
def w1:Int:=20476067960189301
def w2:Int:=30555957195129501
def w3:Int:=30229851430097685
def w4:Int:=18708165001237326
def w5:Int:=202062324412772544
def w6:Int:=108882103406274944
def w7:Int:=10076617143365895
def w8:Int:=6236055000412442
def w9:Int:=6825355986729767
def wa:Int:=10185319065043167
def wb:Int:=1467070342204794
def wc:Int:=16992162235789824
def wd:Int:=424804055894745600
def we:Int:=67354108137590848
def wf:Int:=404124648825545088
def wg:Int:=134708216275181696
def wh:Int:=5664054078596608
def wi:Int:=141601351964915200
def wj:Int:=336770540687954240
def wk:Int:=222741731481973056
def wl:Int:=28320270392983040
def wm:Int:=513006752231820032
def wn:Int:=31180275002062210
def wo:Int:=34126779933648835
def wp:Int:=50926595325215835
def wq:Int:=7335351711023970
def wr:Int:=50383085716829475
def ws:Int:=352472423087731584
def wt:Int:=234203026467646848
def wu:Int:=74247243827324352
def wv:Int:=78067675489215616
def ww:Int:=576540428707519616
def wx:Int:=2832027039298304
def wy:Int:=-45464179101185881
def wz:Int:=708006759824576000
def wA:Int:=1057417269263194752
def wB:Int:=84960811178949120
def wC:Int:=865479175319551616
def wD:Int:=1010311622063862720
def wE:Int:=1152694832277353710
def wF:Int:=12037302314115796
def wG:Int:=667683572359404800
def wH:Int:=90516668002851587
def wI:Int:=55469038982665344
def wJ:Int:=-227320895505929405
def wK:Int:=-136392537303557643
def wL:Int:=102380339800946505
def wM:Int:=22006055133071910
def wN:Int:=151149257150488425
def wO:Int:=221353348482506763
def wP:Int:=229177787002242688
def wQ:Int:=37261273816058368
def wR:Int:=166407116947996032
def wS:Int:=400610143415642880
def wT:Int:=133536714471880960
def wU:Int:=130285241908322816
def wV:Int:=371236219136621760
def wW:Int:=498002553728727964
def wX:Int:=183118556854869888
def wY:Int:=1580379070833861120
def wZ:Int:=1314499659314882688
def w00:Int:=1274412167684236800
def w01:Int:=61428203880567903
def w02:Int:=91667871585388503
def w03:Int:=13203633079843146
def w04:Int:=90689554290293055
def w05:Int:=93540825006186630
def w06:Int:=152779785975647505
def w07:Int:=673541081375908480
def w08:Int:=730770959044369920
def w09:Int:=771957033759262464
def w0a:Int:=218935708615850624
def w0b:Int:=185188940209694464
def w0c:Int:=107710601602974208
def w0d:Int:=377127034153337600
def w0e:Int:=6893135689733504
def w0f:Int:=-221353348482506763
def w0g:Int:=1416013519649152
def w0h:Int:=291728040009367936
def w0i:Int:=224032011317985536
def w0j:Int:=709206934022692804
def w0k:Int:=99366135146569978
def w0l:Int:=54441051703137472
def w0m:Int:=-513006752231820032
def w0n:Int:=1113708657409865280
def w0o:Int:=131261013636483957
def w0p:Int:=256503376115910016
def w0q:Int:=56124495003711978
def w0r:Int:=21427134703249536
def w0s:Int:=35587269899741056
def w0t:Int:=28472016865396057
def w0u:Int:=1086200016034219044
def w0v:Int:=1249355363206837888
def w0w:Int:=753695353871376512
def w0x:Int:=1441228714878104576
def w0y:Int:=243590319681456640
def w0z:Int:=33677054068795424
def w0A:Int:=695852688834913024
def w0B:Int:=13786271379467008
def w0C:Int:=5029266181478328
def w0D:Int:=686579625121326464
def w0E:Int:=84363355998117168
def w0F:Int:=645810147865420800
def w0G:Int:=11962896054311496
def w0H:Int:=238306868760044416
def w0I:Int:=64281404109748608
def w0J:Int:=193842914585224064
def w0K:Int:=56640540785966080
def w0L:Int:=708006759824576
def w0M:Int:=691869378012793600
def w0N:Int:=171644666634807680
def w0O:Int:=165522644192241024
def w0P:Int:=8496081117894912
def w0Q:Int:=482486992756008384
def w0R:Int:=34918737641468864
def w0S:Int:=3009325578528949
def w0T:Int:=262781971000075072
def w0U:Int:=298098405439709934
def w0V:Int:=277550647951834624
def w0W:Int:=281973622318693504
def w0X:Int:=269416432550363392
def w0Y:Int:=390855725724968448
def w0Z:Int:=349978265563655296
def w10:Int:=25488243353684736
def w11:Int:=96422106164622912
def w12:Int:=953512690526342976
def w13:Int:=2098711517968875210
def w14:Int:=161565467408643776
def w15:Int:=378604462208627392
def w16:Int:=4282512636662360512
def w17:Int:=1212373946476635264
def w18:Int:=606186973238317632
def w19:Int:=2509233531877558656
def w1a:Int:=102863452249217046
def w1b:Int:=384755064173865024
def w1c:Int:=155491661035266788
def w1d:Int:=-68575634832811364
def w1e:Int:=148436907846812544
def w1f:Int:=445310723540437632
def w1g:Int:=217764206812549888
def w1h:Int:=37123621913662176
def w1i:Int:=42480405589474560
def w1j:Int:=496567932576723072
def w1k:Int:=3393596073710288
def w1l:Int:=10766539122781232
def w1m:Int:=209473273439120960
def w1n:Int:=52241562620308864
def w1o:Int:=2124020279473728000
def w1p:Int:=-1539020256695460096
def w1q:Int:=257319011253087488
def w1r:Int:=49683067573284989
def w1s:Int:=55347121651881597
def w1t:Int:=321779912501456003
def w1u:Int:=403513247318048643
def w1v:Int:=226533819922719229
def w1w:Int:=12685864814225286
def w1x:Int:=169893279136753149
def w1y:Int:=31333148680463095
def w1z:Int:=11055220181343840
def w1A:Int:=1268108368876998656
def w1B:Int:=741042725013934720
def w1C:Int:=420405077729088384
def w1D:Int:=5936942054445984
def w1E:Int:=164933307309745664
def w1F:Int:=458690068710123648
def w1G:Int:=200736050274957568
def w1H:Int:=699570505989625070
def w1I:Int:=115775239096008448
def w1J:Int:=409177611910672929
def w1K:Int:=1494007661186183892
def w1L:Int:=60459702860195370
abbrev C0:List FQ.C:=[⟨[r24,r1o],[1,1]⟩]
theorem Q6:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:List FQ.C:=[⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[r5X,rAk,r8e],[1,1,4]⟩,⟨[r5X,re9,r8e],[1,1,4]⟩,⟨[rfu,rps,rpt],[1,1,1]⟩,⟨[r5X,rea,r8e],[1,1,4]⟩,⟨[r76,ra,r1o],[1,2,1]⟩]
theorem Q9:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:List FQ.C:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[rb9,rpH],[-1,1]⟩,⟨[rb9,rdB],[-1,1]⟩,⟨[rat,rtw],[1,1]⟩,⟨[r0s,r4V],[1,-1]⟩,⟨[r0s,r5Z],[1,1]⟩,⟨[r6S,r0s],[-1,1]⟩,⟨[r6S,r4V],[1,-1]⟩,⟨[r6S,r5Z],[1,1]⟩,⟨[r5S,r8J],[1,1]⟩,⟨[r0s,r8J],[1,1]⟩,⟨[r4V,r5Z],[1,1]⟩,⟨[r5S,r5Z],[1,1]⟩,⟨[r0s,r6T],[1,1]⟩,⟨[r5S,r6T],[1,1]⟩,⟨[r4V,r6T],[1,1]⟩,⟨[r0s,r6U],[1,1]⟩,⟨[r5S,r6U],[1,1]⟩,⟨[r4V,r6U],[1,1]⟩,⟨[rAl,rva],[1,-1]⟩,⟨[rva,rAm],[1,1]⟩]
theorem Q0:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:List FQ.C:=[⟨[r6j,rpI,rg,rb5,rpJ],[4,4,4,4,1]⟩,⟨[r6j,r1r,rtz,rc9,rtA],[4,4,4,4,1]⟩,⟨[r6j,r1r,rfM,rtB,rtC],[4,4,4,4,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩,⟨[rba,rbb,r7,r54,r5q,r3B],[1,1,1,2,-3,1]⟩,⟨[r92,rtD,rg,r43,rl4,r47],[-3,1,1,2,1,1]⟩]
theorem Q8:WidePrice73.allOkay73 6 C3=true:=by decide +kernel
abbrev C4:List FQ.C:=[⟨[r2,r27,rl7,rAn,rAo,rAp,rAq,r8],[3,3,9,1,1,-6,-1,5]⟩]
theorem Qe:WidePrice73.allOkay73 7 C4=true:=by decide +kernel
abbrev C5:List FQ.C:=[⟨[r93,r1r,rby,rbz,r3,r2O,rbA,rbB,reT],[4,1,1,1,2,51,43,2,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdC],[2,4,1,1,1,2,51,43,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdD],[2,4,1,1,1,2,51,43,1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rdE,r7f],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rdF,r3,r6o,r6w,r6x,rbE],[14,1,6,1,2,5,2,-1,2]⟩]
theorem Qa:WidePrice73.allOkay73 8 C5=true:=by decide +kernel
abbrev C6:List FQ.C:=[⟨[r9N,r2O,rf7,ra3,riI,rf8,rl0,r43,riJ,rl1],[1,42,42,15,2,25,50,20,5,-10]⟩]
theorem Qd:WidePrice73.allOkay73 9 C6=true:=by decide +kernel
abbrev C7:List FQ.C:=[⟨[r4a,r0F,r2,r6,r7,r1,rc,r5,ry,ro,rh,rF,r1b,r0],[1,w1d,w1e,w6,110053605209575680,w8,wg,wh,we,w9,wa,wb,w7,wi]⟩,⟨[r4a,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w1d,55026802604787840,w6,79681413670393856,w8,w1e,wh,wi,173149098720254720,w9,wa,wb,w7,wu]⟩,⟨[r4a,r0F,rg,r2,r6,r1,rx,rc,r5,rb,rh,rF,r0B,r0,r0v],[1,w1d,24654611065606016,w1e,w6,w8,55026802604787840,79681413670393856,wh,we,wa,wb,w7,wu,w9]⟩,⟨[r4a,r0v,rk,r0n,r1,r2,r0b,r5,ri,rb,rG,r2B,rA,r0J,r0,r5I],[3,w1,w08,wf,w4,w09,w0a,wc,w0b,w5,w2,w0,w3,w0c,wk,w0o]⟩,⟨[r4a,r0v,rk,r0n,r1,r2,r0b,r5,ri,rb,rG,r0p,r0B,r0J,r0,r5I],[3,w1,w08,wf,w4,w09,w0a,wc,w0b,w5,w2,w0,w3,w0c,wk,w0o]⟩,⟨[r4a,rj,r0v,r9,r1,r2,r2z,r5,r4,rr,r0n,rG,r0p,r6l,r0,rn6],[1,w0y,w9,we,w8,13728691571630848,w6,wh,wg,w0d,wg,wa,wb,w7,wi,w0z]⟩,⟨[r4a,r4,r0v,rr,r1,ra,rd,r2,r5,r9,rac,rG,r0p,r6l,rj,r0,rhn],[3,wf,w1,w0A,w4,w6,w6,w1f,wc,w5,wm,w2,w0,w3,w1g,wd,27220525851568736]⟩,⟨[r4a,rr,rj,r0v,r1,r2,rN,r5,rb,r0n,rG,r0p,r6l,r2z,rg,rn6],[1,w0d,w0y,w9,w8,13728691571630848,wu,wh,wi,wg,wa,wb,w7,w6,w0B,w0z]⟩,⟨[r4a,rN,rg,r0v,rr,r1,ra,rd,r2,r5,rb,rac,rG,r0p,r6l,rj,rhn],[3,wk,41358814138401024,w1,w0A,w4,w6,w6,w1f,wc,wd,wm,w2,w0,w3,w1g,27220525851568736]⟩,⟨[r4a,r2O,rk,r0v,r2,r1,ra,rd,r5,ri,r4,rG,r0p,r6l,r0w,r0,r8g],[1,w0p,w0y,w9,135523851412359168,w8,121795159840728320,121795159840728320,wh,wg,we,wa,wb,w7,-488352141166214016,wi,w0z]⟩,⟨[r4a,ri,rk,r0v,r2,r1,r0J,ri7,r5,r0w,r4,rG,r0p,r6l,r0,r8g],[1,wg,w0y,w9,392027227528269184,w8,w6,wg,wh,-353643924891032320,we,wa,wb,w7,wi,w0z]⟩,⟨[r4a,rk,r0n,r1,r2,r0b,r5,ri,rb,ro,rG,r0p,r6l,r0J,r0,rpO],[3,w08,wf,w4,w09,w0a,wc,w0b,w5,w1,w2,w0,w3,w0c,wk,101031162206386272]⟩,⟨[r4a,rk,r0n,r1,r2,r0b,r5,ri,rb,ro,rG,r0p,r0y,r0J,rpP,r0],[3,w08,wf,w4,w09,w0a,wc,w0b,w5,w1,w2,w0,w3,w0c,w0o,wk]⟩,⟨[r4a,rk,r0n,r1,r2,r0b,r5,ri,rb,ro,rG,r2B,rA,r0J,r5I,r0],[3,w08,wf,w4,w09,w0a,wc,w0b,w5,w1,w2,w0,w3,w0c,w0o,wk]⟩,⟨[r4a,r0v,rk,r0n,r1,r2,r0b,r5,ri,rb,rG,r0p,r0B,r0J,r5I,r0],[3,w1,w08,wf,w4,w09,w0a,wc,w0b,w5,w2,w0,w3,w0c,w0o,wk]⟩]
theorem Q5:WidePrice73.allOkay73 16 C7=true:=by decide +kernel
abbrev C8:List FQ.C:=[⟨[r4a,r14,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,ro,rG,r0p,r1d,rz],[3,w0C,w0D,wv,w0e,w0E,w4,wd,w0F,w0G,w0H,wv,w1,w2,w0,w3,w0f]⟩,⟨[r4a,r0v,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,r14,rG,r0p,r0B,rz],[3,w1,w0D,wv,w0e,w0E,w4,wd,w0F,w0G,w0H,wv,w0C,w2,w0,w3,w0f]⟩,⟨[r4a,r14,ru,rk,r12,r8,r1,r6,re,rb,ro,rG,r0p,r1d,rc,r0t,rz],[9,w1h,2497136508595388688,1085525630224012400,254882433536847360,282040215732933792,w0q,477512165681267568,512455618453477360,w00,w01,w02,w03,w04,420568863670006752,4617621597902432,-571707613489471649]⟩,⟨[r4a,r0t,rn,rk,rc,r4,r1,r1H,rg,r3,ro,rG,r0p,r1d,r2,r0,rz],[3,wh,581528743755672192,662975049524719104,wt,w5,w4,666489554934621312,w0I,194727387340979072,w1,w2,w0,w3,326646310218824832,wd,-274694655644229931]⟩,⟨[r4a,r2x,rc,r7,r6,r1,ru,r0S,r4,rg,ro,rG,r0p,r1d,rK,r0,rz],[1,wx,118790828373739072,25092794030626560,110639356111226048,w8,141015601063264832,13574384294841152,we,102873440472296448,w9,wa,wb,w7,wI,wi,wy]⟩,⟨[r4a,r1x,r6,re,r1,ru,r8,r3,r4,r9,ro,rG,r0p,r1d,rn,r0,rz],[1,wx,189149267978319168,wI,w8,89654457785854016,w0r,87160300261777728,wg,we,w9,wa,wb,w7,wl,wi,wy]⟩,⟨[r4a,r7K,rg,re,r1,rc,rn,r1a,r4,r6,ro,rG,r0p,r1d,r3,r0,rz],[5,13793553682686752,658877820823717760,1474121259591680,wn,666209451099813120,417472425618650240,366581513804768,wj,275871073653735040,wo,wp,wq,wr,148932982241010560,wz,wJ]⟩,⟨[r4a,r3u,re,r7,rc,r4,r1,r6,r3,r0S,r9,ro,rG,r0p,r1d,r0,rz],[1,wx,wI,137202373799257984,w0s,99120946375440640,w8,w0J,127441216768423680,w1i,31766838237849792,w9,wa,wb,w7,wi,wy]⟩,⟨[r4a,r1k,re,rg,r1,r3,r6,r7,rc,r4,ro,rG,r0p,r1d,rn,r0,rz],[3,w0g,wR,w0I,w4,283202703929830400,w1j,w1j,wt,w5,w1,w2,w0,w3,w0K,wd,wK]⟩,⟨[r4a,r1y,r4,rn,r6,r7,r1,r3,rg,re,ro,rG,r0p,r1d,rc,r0,rz],[3,w0L,w5,wl,553208473362689152,609849014148655232,w4,339843244715796480,w0I,wR,w1,w2,w0,w3,wt,wd,wK]⟩,⟨[r4a,r00,r8,r3,r6,r1,rc,r1v,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[5,w1k,325055522654946880,796644821712326960,1122530942924042880,wn,wj,w1l,wj,817637014001681600,wo,wp,wq,wr,w1m,wz,wJ]⟩,⟨[r4a,r1x,r7,r3,r8,r6,r1,rn,r4,r9,ro,rG,r0p,r1d,re,r0,rz],[1,wx,179308915571708032,176814758047631744,w0r,278803725764173184,w8,wl,wg,we,w9,wa,wb,w7,wI,wi,wy]⟩,⟨[r4a,r00,r1K,r3,r8,r1,rc,r6,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[5,w1k,w1l,150652474345453040,540386305110571520,wn,wj,w0M,wj,w0N,wo,wp,wq,wr,w1m,wz,wJ]⟩,⟨[r4a,rn,r1a,r8,re,r1,r7,r6,r4,r9,ro,rG,r0p,r1d,r3,r0,rz],[1,wl,wx,wv,wI,w8,9387293213809792,w0O,wg,we,w9,wa,wb,w7,w0e,wi,wy]⟩,⟨[r4a,r00,r1p,r3,r1,rc,r8,r6,r4,r9,ro,rG,r0p,r1d,re,r0,rz],[1,w0g,w0g,9279556681074368,w8,9466488589586624,96921457292612032,w0O,125241727685595072,57887619548004224,w9,wa,wb,w7,27148768589682304,wi,wy]⟩,⟨[r4a,r1w,r8,r3,r6,r1,rc,r00,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[65,21533078245562464,6809691183981805120,1689318688421358720,8563640349255067520,405343575026808730,4378017028943405120,54883288081014976,4378017028943405120,1370057536430001280,443648139137434855,662045739227805855,95359572243311610,654980114318783175,2507821772252947840,9204087877719488000,-2955171641577082265]⟩,⟨[r4a,r1k,r6,re,r1,r7,rn,r3,r4,r9,ro,rG,r0p,r1d,r8,r0,rz],[3,w0g,w1j,wR,w4,28161879641429376,w0K,48999677462183552,wf,w5,w1,w2,w0,w3,wt,wd,wK]⟩,⟨[r4a,r1t,r8,r00,r3,r1,rc,r6,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[5,769038508770088,509624764759768000,4931673091250464,142962089257752160,wn,wj,w0M,wj,w0N,wo,wp,wq,wr,178711733088317440,wz,wJ]⟩,⟨[r4a,r1y,r3,rn,r6,r1,r7,re,r4,r9,ro,rG,r0p,r1d,r8,r0,rz],[3,w0L,105640218248149632,wl,553208473362689152,w4,141442961213361536,wR,wf,w5,w1,w2,w0,w3,wt,wd,wK]⟩,⟨[r4a,r00,r0j,rk,r6,r1,r2,r9,ri,r4,ro,rG,r0p,r1d,r0r,r0,rz],[1,wx,304629838633079936,177188621864656256,w1n,w8,263320934846906112,19626464613559040,95455287048063616,86980572751149888,w9,wa,wb,w7,wB,wi,wy]⟩,⟨[r4a,r00,r2N,rk,r6,r1,r2,r4,rg,rj,ro,rG,r0p,r1d,rc,r0,rz],[1,wx,wB,3227476362356480,w1n,w8,89359789344606336,we,wg,39252929227118080,w9,wa,wb,w7,wg,wi,wy]⟩,⟨[r4a,r2y,re,r4,r6,r1,r0S,rk,r7,r9,ro,rG,r0p,r1d,r8,r0,rz],[1,wx,19881769082924288,wg,w0J,w8,w1i,w0s,66027833999775872,we,w9,wa,wb,w7,w0s,wi,wy]⟩,⟨[r4a,r02,r4,rc,r3,r1,ru,r1v,r8,r6,ro,rG,r0p,r1d,rK,r0,rz],[5,1696798036855144,wj,wj,481150206738519080,wn,459722448106495120,12463337159636376,325055522654946880,730680416291753520,wo,wp,wq,wr,260377214544775280,wz,wJ]⟩,⟨[r4a,rn,r1x,rk,r7,r3,r1,r8,r4,r9,ro,rG,r0p,r1d,r6,r0,rz],[1,wl,wx,wI,179308915571708032,232283797030297088,w8,w0r,wg,we,w9,wa,wb,w7,278803725764173184,wi,wy]⟩,⟨[r4a,r1K,r6,r7B,r3,r1,r8,rc,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[5,w1l,w0M,w1k,235492376188210240,wn,540386305110571520,wj,wj,w0N,wo,wp,wq,wr,w1m,wz,wJ]⟩,⟨[r4a,r1a,r6,r8,r3,r1,rn,rc,r4,r7,ro,rG,r0p,r1d,re,r0,rz],[1,wx,w0O,10713567351624768,wu,w8,wl,we,we,144095509488991488,w9,wa,wb,w7,wI,wi,wy]⟩,⟨[r4a,r02,r1p,r3,r7,r1,r6,r8,r4,r9,ro,rG,r0p,r1d,re,r0,rz],[11,w0P,22656216314386432,543108954071288704,471423740460687232,68596605004536862,2047311249258515584,858744430381371776,1481790379026998656,740895189513499328,75078915854027437,112038509715474837,16137773764252734,110842788577024845,525198617630369664,1557614871614067200,-500105970113044691]⟩,⟨[r4a,r1w,r8,r3,r6,r1,rc,r02,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[125,49853348638545504,14108789902999132480,4515227202679881600,16299667477548929920,779506875051555250,8419263517198856000,54883288081014976,8419263517198856000,2296982720328371840,853169498341220875,1273164883130395875,183383792775599250,1259577142920736875,6384796992023018240,17700168995614400000,-5683022387648235125]⟩,⟨[r4a,r1k,r8,ru,re,r1,r6,rn,r4,r9,ro,rG,r0p,r1d,r3,r0,rz],[3,w0g,wt,14080939820714688,wR,w4,w0Q,w0K,wf,w5,w1,w2,w0,w3,w0R,wd,wK]⟩,⟨[r4a,r1t,r8,r3,r6,r1,rc,r02,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[5,958718243048952,555147900986695360,207453198912565920,w0M,wn,wj,2655516279904096,wj,w0N,wo,wp,wq,wr,250790032114285760,wz,wJ]⟩,⟨[r4a,r1y,r8,ru,r6,r1,rn,re,r4,r9,ro,rG,r0p,r1d,r3,r0,rz],[3,w0L,wt,70721480606680768,w0Q,w4,wl,wR,wf,w5,w1,w2,w0,w3,w0R,wd,wK]⟩,⟨[r4a,r02,r0t,rk,r2,r1,r0j,r3,ri,r4,ro,rG,r0p,r1d,r0r,r0,rz],[75,166622388733655328,30519759475811648,18181411340861692800,27643859226779247360,467704125030933150,31599065074801674240,897848105799779680,10103116220638627200,5051558110319313600,511901699004732525,763898929878237525,110030275665359550,755746285752442125,12871994706555251520,10620101397368640000,-3257214635209882835]⟩]
theorem Q1:WidePrice73.allOkay73 17 C8=true:=by decide +kernel
abbrev C9:List FQ.C:=[⟨[r4a,r09,r4,rc,ru,r1,rK,r1v,r8,r3,ro,rG,r0p,r1d,r6,r0,rz],[15,6787192147420576,wD,wD,1328263403213831040,w05,832035584739980160,35693213442053984,1110910410913252160,1350126728188524320,wL,w06,wM,wN,2175073268506709120,w1o,-681962686517788215]⟩,⟨[r4a,r09,r1K,r8,r3,r1,rc,r6,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[15,6787192147420576,35693213442053984,1824774679754331840,536797324879116320,w05,wD,2075608134038380800,wD,514933999904423040,wL,w06,wM,wN,832035584739980160,w1o,-681962686517788215]⟩,⟨[r4a,r1a,r3,r8,rn,r1,rc,r6,r4,r7,ro,rG,r0p,r1d,re,r0,rz],[1,wx,wu,10713567351624768,wl,w8,we,w0O,we,144095509488991488,w9,wa,wb,w7,wI,wi,wy]⟩,⟨[r4a,r09,r1p,r3,ru,r1,r6,re,r4,r9,ro,rG,r0p,r1d,r8,r0,rz],[5,4248040558947456,9912094637544064,103038324191337920,165069584999439680,wn,804144987926680640,277345194913326720,w07,wj,wo,wp,wq,wr,390338377446078080,wz,wJ]⟩,⟨[r4a,r1w,r6,r3,r8,r1,rc,r09,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[5,1878590181160736,654297574389578880,163277523450032640,608258226584777280,wn,wj,2888594109527104,wj,96501059388378240,wo,wp,wq,wr,277345194913326720,wz,wJ]⟩,⟨[r4a,r1k,re,r3,ru,r1,r6,rn,r4,r9,ro,rG,r0p,r1d,r8,r0,rz],[3,w0g,wR,w0R,14080939820714688,w4,w0Q,w0K,wf,w5,w1,w2,w0,w3,wt,wd,wK]⟩,⟨[r4a,r1t,r6,r3,r8,r1,rc,r09,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[25,4461651680256748,3459346890063968000,924406552666905520,3041291132923886400,155901375010311050,1683852703439771200,17260855819376624,1683852703439771200,858223333174038400,170633899668244175,254632976626079175,36676758555119850,251915428584147375,1386725974566633600,3540033799122880000,-1136604477529647025]⟩,⟨[r4a,r1y,re,r8,ru,r1,r6,rn,r4,r9,ro,rG,r0p,r1d,r3,r0,rz],[3,w0L,wR,wt,70721480606680768,w4,w0Q,wl,wf,w5,w1,w2,w0,w3,w0R,wd,wK]⟩,⟨[r4a,r09,r0t,rk,r2,r1,r0j,r3,ri,r4,ro,rG,r0p,r1d,r0r,r0,rz],[5,13885199061137944,183290756902384,1212094089390779520,1898464744696501600,wn,2328767523298318720,64484940073697960,w07,wj,wo,wp,wq,wr,969214572926120320,wz,-226404441721417485]⟩,⟨[r4a,r0v,r8,rk,r12,ru,r1,r6,re,rb,r0t,rG,r0p,r0B,rc,r0,rz],[3,w1,32140702054874304,347404912663802176,wB,343584481001910912,w4,152983451574812160,73884637821041216,w5,wh,w2,w0,w3,w5,wk,-108072266910574603]⟩,⟨[r4a,r14,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,ro,rG,r0p,r17,r1L],[3,w0C,w0D,wv,w0e,w0E,w4,wd,w0F,w0G,w0H,wv,w1,w2,w0,w3,w0f]⟩,⟨[r4a,r14,ru,rk,r12,r8,r1,r6,re,rb,ro,rG,r0p,r17,rc,r0t,r1L],[9,w1h,2497136508595388688,1085525630224012400,254882433536847360,282040215732933792,w0q,477512165681267568,512455618453477360,w00,w01,w02,w03,w04,420568863670006752,4617621597902432,-571707613489471649]⟩,⟨[r4a,r0t,rn,rk,rc,r4,r1,r1H,rg,r3,ro,rG,r0p,r17,r2,r0,r1L],[3,wh,581528743755672192,662975049524719104,wt,w5,w4,666489554934621312,w0I,194727387340979072,w1,w2,w0,w3,326646310218824832,wd,-274694655644229931]⟩,⟨[r4a,r2x,r6,r7,re,r1,ru,rn,r4,r9,ro,rG,r0p,r17,r8,r0,r1L],[1,wx,229430184484965120,80561833013291904,wI,w8,49373541279208064,wl,wg,we,w9,wa,wb,w7,w0r,wi,wy]⟩,⟨[r4a,r00,rc,rk,r6,r1,r2,r4,rg,rj,ro,rG,r0p,r17,rn,r0,r1L],[1,wx,wg,3227476362356480,w1n,w8,4398978165657216,we,wg,39252929227118080,w9,wa,wb,w7,wB,wi,wy]⟩,⟨[r4a,r2y,re,r4,r6,r1,r0S,rk,r7,r9,ro,rG,r0p,r17,r8,r0,r1L],[1,wx,19881769082924288,wg,w0J,w8,w1i,w0s,66027833999775872,we,w9,wa,wb,w7,w0s,wi,wy]⟩,⟨[r4a,r02,r0t,rk,r2,r1,rc,r4,rg,r3,ro,rG,r0p,r17,rn,r0,r1L],[75,166622388733655328,30519759475811648,16574376238117977600,13164829417480280640,467704125030933150,5855075661691171200,5051558110319313600,1607035102743715200,5145888664747235680,511901699004732525,763898929878237525,110030275665359550,755746285752442125,12871994706555251520,10620101397368640000,-3257214635209882835]⟩,⟨[r4a,r09,r0t,rk,r2,r1,rc,r4,rg,r3,ro,rG,r0p,r17,rn,r0,r1L],[5,13885199061137944,183290756902384,1104958415874531840,822114498254133600,wn,390338377446078080,wj,107135673516247680,347687644003528360,wo,wp,wq,wr,969214572926120320,wz,-226404441721417485]⟩,⟨[r4a,r14,ru,r8,r12,r0I,r1,rb,r3n,r7,r01,ro,rG,r0p,r17,r6,r1Z],[3,w0C,w0D,wv,w0e,w0E,w4,wd,w0G,w0H,wv,w1,w2,w0,w3,w0F,wO]⟩,⟨[r4a,r0t,r8,rk,r12,ru,r1,r6,re,rb,ro,rG,r0p,r17,rc,r0,r1Z],[3,wh,32140702054874304,347404912663802176,wB,343584481001910912,w4,152983451574812160,73884637821041216,w5,w1,w2,w0,w3,w5,wk,108072266910574603]⟩,⟨[r4a,rj,r3n,rac,r0v,r2,r1,r8k,rb,r01,rr,rG,r0p,r6l,r63,r0,r8g],[1,w0J,wh,w0r,w9,80468258903653248,w8,448725348122071424,90010324451977280,wl,348806763760354560,wa,wb,w7,w0e,51591027512937920,wl]⟩,⟨[r3q,r2,r1c,rf,rj,r1,r0b,r5,rb,rh,r2B,rA,riL,ri,r0,r0v],[1,365029612856061696,wg,351300921284430848,w1g,w8,w6,wh,we,w9,wa,wb,w7,25826112868906752,wu,163814242403380972]⟩,⟨[r3q,rd,r2i,rf,r2,r1,ra,r1c,r5,ri,rb,rh,r2B,rA,r4H,r3,r0,r0v],[3,w6,w0S,w0h,w0i,w4,w6,wm,wc,wf,w5,w1,w2,w0,w3,w6,wk,w0j]⟩,⟨[r3q,rd,rz,r2,r1,ra,rf,r1c,r5,ri,rb,rh,r2B,rA,r4H,r3,r0,r0v],[3,w6,w0S,w0i,w4,w6,w0h,wm,wc,wf,w5,w1,w2,w0,w3,w6,wk,w0j]⟩,⟨[r3q,r5,rd,r1c,rf,r2,r1,ra,r0v,ri,rb,rh,rF,rA,r4H,r3,r0,r1L],[3,wc,w6,wm,w0h,w0i,w4,w6,w0j,wf,w5,w1,w2,w0,w3,w6,wk,w0S]⟩,⟨[r3q,r5,rd,r1c,rf,r2,r1,ra,r0v,ri,rb,rh,r2B,rA,r4H,r3,r0,rbD],[1,wh,28269166259347784,168996033691587378,105267548212533176,84708422367758342,w8,34287817416405682,232389877236192336,wg,we,w9,wa,wb,w7,34287817416405682,wu,6018651157057898]⟩,⟨[r3q,rf,rq,r0z,rdb,rvb,ra,r5,rb,rac,rh,ri,r9m,r2R,rd,r7,rY,r0],[1,531026901747137728,-222475502426611492,w0k,679463809593950272,wb,w0T,wh,we,397490187275256768,w9,wg,wa,w7,w0T,1339735967869282112,w8,wu]⟩,⟨[r3q,rq,r5F,r3,rr,r0z,r8,r2,r5,ry,rh,rdH,rcp,rcY,r1n,rY,r0],[3,wF,w0l,wS,1131381102460012800,w0U,w0l,41186074714892544,wc,w5,w1,w0,w3,w2,wf,w4,wd]⟩,⟨[r3q,rd,rq,ri,r0z,ra,r2,rf,r5,r0w,ry,rh,rdH,rcp,rcY,r0Z,rY,r0],[3,w6,wF,808249297651090176,w0U,w6,845920866956080512,wS,wc,w1p,w5,w1,w0,w3,w2,wm,w4,wd]⟩,⟨[r3q,rq,r5F,r3,rN,r2,r0z,rg,rf,r5,rb,rh,rdH,rcp,rcY,r0Z,rY],[3,wF,w0l,186360442012995200,wk,659560424943085312,w0U,41358814138401024,214249701402647680,wc,wd,w1,w0,w3,w2,458565700528682560,w4]⟩,⟨[r3q,rf,r5,r7,rcl,r0z,ra,rY,r7S,rd,rU,ry,rh,r2B,r1b,r2R,r0,r42],[1,wT,wh,w0V,w0W,w0k,wU,w8,264993458183504512,wU,w0X,we,w9,wa,wb,w7,wi,-22494693333714809]⟩,⟨[r3q,r3,r2,r7S,rU,r0z,rr,rY,r5,rcm,ry,rh,r2B,r1b,r2R,r0,r42],[1,wT,w1q,wg,w0X,w0k,w0d,w8,wh,w6,we,w9,wa,wb,w7,wi,w7]⟩]
theorem Q2:WidePrice73.allOkay73 17 C9=true:=by decide +kernel
abbrev C10:List FQ.C:=[⟨[r3q,rkV,r7,rd,ri,r0z,rY,r2,r3,ra,ry,rh,r2B,r1b,r2R,r5,r0,r42],[3,wm,112396608816177152,w6,808249297651090176,w0U,w4,w1f,wS,w6,w5,w1,w2,w0,w3,wc,wd,w0S]⟩,⟨[r3q,rf,rN,rb,rcl,r0z,ra,rY,r7S,rd,rg,r5,rh,r2B,r1b,r2R,r7,r42],[1,wT,wu,wi,w0W,w0k,wU,w8,264993458183504512,wU,w0B,wh,w9,wa,wb,w7,w0V,-22494693333714809]⟩,⟨[r3q,rb,r2,r7S,rcm,r0z,rr,rY,rN,rg,r5,rh,r2B,r1b,r2R,r3,r42],[1,wi,w1q,wg,w6,w0k,w0d,w8,wu,w0B,wh,w9,wa,wb,w7,wT,w7]⟩]
theorem Qc:WidePrice73.allOkay73 17 C10=true:=by decide +kernel
abbrev C11:List FQ.C:=[⟨[r3q,r2i,r1O,r2,rd,r7,r1,ra,r3,rp,r5,rb,rg,rh,r2B,rA,riL,r0,r0v],[5,40133582286022112,wm,wP,ws,wQ,wn,ws,wG,wm,wl,wj,wC,wo,wp,wq,wr,wV,wW]⟩,⟨[r3q,rd,r2i,r7,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rh,r2B,rA,r4H,r0,r0v],[5,ws,wH,wQ,wG,wP,wn,ws,wm,wm,wl,wj,wC,wo,wp,wq,wr,wV,wW]⟩,⟨[r3q,rd,rz,r7,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rh,r2B,rA,r4H,r0,r0v],[5,ws,wH,wQ,wG,wP,wn,ws,wm,wm,wl,wj,wC,wo,wp,wq,wr,wV,wW]⟩,⟨[r3q,r5,rd,r1O,rp,r7,r2,r1,ra,r3,r0v,ry,rg,rh,rF,rA,r4H,r0,r1L],[5,wl,ws,wm,wm,wQ,wP,wn,ws,wG,wW,wj,191938093943643136,wo,wp,wq,wr,wz,wH]⟩,⟨[r3q,rN,rd,r1O,rb,r7,r2,r1,ra,r3,r0v,rg,r5,rh,rF,rA,r4H,rp,r1L],[5,wV,ws,wm,wz,wQ,wP,wn,ws,wG,wW,1607951613592795136,wl,wo,wp,wq,wr,wm,wH]⟩,⟨[r3q,r0q,r1O,rp,rf,r2,r1q,r67,rY,rj,rg,rb,rh,r2B,rA,r4H,r0,r1Z],[1,wh,w1r,w1s,w1t,w1u,w1v,w1w,w8,w1x,w1y,we,w9,wa,wb,w7,wu,w0t]⟩,⟨[r3q,r1q,r0q,rf,rp,r2,r1,r1c,r0v,re,ri,rb,rh,r2B,rA,r4H,r0,rbc],[1,176850752349434240,wh,139200768550477568,wh,223428260891146496,w8,112051999960795264,118501809774608108,114546157484871552,117716054039391872,we,w9,wa,wb,w7,wu,w0t]⟩,⟨[r3q,r0q,r1O,rp,rf,r67,rj,r1q,rY,r2,rb,rg,rh,r2B,rA,r4H,r0,rbc],[1,wh,w1r,w1s,w1t,w1w,w1x,w1v,w8,w1u,we,w1y,w9,wa,wb,w7,wu,w0t]⟩,⟨[r3q,r1q,r0q,rf,rp,r2,r1,r1c,r0v,re,ri,rb,rh,r2B,rA,r4H,r0,r3W],[1,176850752349434240,wh,139200768550477568,wh,223428260891146496,w8,112051999960795264,118501809774608108,114546157484871552,117716054039391872,we,w9,wa,wb,w7,wu,w0t]⟩,⟨[r3q,r3W,r0q,rf,rg,r1q,r67,rj,rp,rY,r1O,r2,rb,rh,r2B,rA,r4H,r0],[1,w0t,wh,w1t,w1y,w1v,w1w,w1x,w1s,w8,w1r,w1u,we,w9,wa,wb,w7,wu]⟩,⟨[r3q,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,rh,rf2,rdI,r0G,rfj,r3,r0,r0v],[3,w6,wF,w0i,w0p,w4,w6,w0h,wc,wf,w5,w1,225947418920780515,w0,w3,w2,w6,wk,w0j]⟩,⟨[r3q,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,rh,rf3,r0v,r2R,rem,r3,r0,r9m],[3,w6,wF,w0i,w0p,w4,w6,w0h,wc,wf,w5,w1,252102165089295634,w0j,w3,w0,w6,wk,w2]⟩,⟨[r3q,rq,rf,rd,r0z,rfj,ra,r81,rdb,r5,r4,r9,rh,rT,rem,r2R,r7,rY,r0],[1,-23730408788983108,wT,64036877362446688,52756577517578134,wa,64036877362446688,87720157411566231,83228528681065120,wh,wg,we,w9,99372546818814192,wb,w7,12557189768330112,w8,wi]⟩,⟨[r3q,r0d,rq,rj,r81,r0z,rfj,ra,re,rd,r5,rh,rT,rem,r2R,rb,rqo,rY,r0],[3,wf,wF,227546516727887744,535624537965931445,158269732552734402,w2,w6,w0A,w6,wc,w1,570581706187675328,w0,w3,w5,628156660143530624,w4,wk]⟩,⟨[r3q,rq,rj,rqo,r0z,rfj,ra,re,r5,r81,r0d,rh,rT,rem,r2R,rd,rb,rY,r0],[3,wF,227546516727887744,628156660143530624,158269732552734402,w2,w6,w0A,wc,535624537965931445,wf,w1,570581706187675328,w0,w3,w6,w5,w4,wk]⟩,⟨[r3q,rdc,rq,r3,rr,red,r1,r2,r5,rb,rh,rT,rem,r2R,rfj,r0d,r0v,r0],[1,w6,40306468573463580,wT,w0d,55701718730342887,w8,122610794977905792,wh,we,w9,we,wb,w7,wa,wg,163814242403380972,wu]⟩,⟨[r3q,rd,rq,r9,red,r1,ra,r2,rf,r5,ri,r4,rh,rT,rem,r2R,rfj,r0v,r0],[3,w6,wF,w0l,221546207894166133,w4,w6,332914114724260480,wS,wc,295242545419270144,w0p,w1,w0p,w0,w3,w2,w0j,wd]⟩,⟨[r3q,r5W,r7,rb,rp,rf,rd,r1,ra,rX,r0v,rm,r5,rh,rF,rA,r4H,r0,r1L],[3,448430679680823744,967360160130685568,w5,wg,wS,w0Y,w4,w0Y,w0T,478173804109566276,-397490187275256768,wc,w1,w2,w0,w3,wk,143996136737875701]⟩,⟨[r3q,r7,rm,rd,r3,r2,r1,ra,rp,r0v,r5,rb,rg,rh,r2B,rA,rad,r0,r4l],[5,wQ,w0m,ws,wG,wP,wn,ws,wm,wW,wl,wj,wC,wo,wp,wq,wr,wV,wH]⟩,⟨[r3q,ra,rm,rd,r3,r2,r1,r7,r5,rp,rb,rg,rh,rF,rdI,r07,r0v,r0,r5s],[5,ws,w0m,ws,wG,wP,wn,wQ,wl,wm,wj,wC,wo,wp,wq,wr,wW,wV,wH]⟩,⟨[r3q,r7,rd,rcn,rX,rm,r1,ra,r5,r0v,rf,rp,ry,rh,r2B,r1b,r2R,r0,r42],[3,1102068376405867264,w0Y,896861359361647488,576504434405717120,-845920866956080512,w4,w0Y,wc,1375035163471213764,wS,w0X,w5,w1,w2,w0,w3,wd,143996136737875701]⟩,⟨[r3q,rf,rm,r2,rd,r28,r5,r1,r0w,ra,r0v,rU,ry,rh,r2B,r1b,r2R,r0,r42],[5,wG,w0m,896861359361647488,ws,w0m,wl,wn,-191938093943643136,ws,wW,1347082162751816960,wj,wo,wp,wq,wr,wz,wH]⟩,⟨[r3q,rm,rd,r3w,r7,r1,rkW,rf,r0v,ra,r0d,ry,rh,r2B,r1b,r2R,r5,r0,r42],[1,-281973622318693504,wU,w0W,w0V,w8,298953786453882496,wT,458345054490404588,wU,w0X,we,w9,wa,wb,w7,wh,wi,47998712245958567]⟩,⟨[r3q,r7,rd,rb,rX,rm,r1,ra,r5,r0v,rN,rg,rf,rh,r2B,r1b,r2R,rcn,r42],[1,w0V,wU,wi,w0W,-281973622318693504,w8,wU,wh,458345054490404588,wu,w0B,wT,w9,wa,wb,w7,298953786453882496,47998712245958567]⟩,⟨[r3q,r1C,rY,rm,rf,rb,r0z,rE,r6c,rH,r3,rp,rh,rF,rA,rad,r2,r2a],[3,w1z,w4,w1A,w1B,wd,wE,w1C,w1D,wv,w1E,wv,w1,w2,w0,w3,w1F,w0f]⟩,⟨[r3q,rp,r4O,rcX,rX,rm,r1,r0v,ree,re,r4,r7,rh,rF,rA,rad,r0,r2a],[3,wg,1458027412678837632,3316664968773318144,2454700298863668736,-1131381102460012800,w4,1945955634479078340,wc,2144097791598412800,w5,2605452318092419328,w1,w2,w0,w3,wd,-51431726124608523]⟩,⟨[r3q,r13,rm,rr,rhl,rf,r0z,r1Q,rY,r4,r9,rh,rF,rA,rad,r6M,r0,r2a],[31,w0T,8257221877799138432,8630984625596024704,w0Z,3059953433157440896,19594793945141946182,5629402167798387712,193317705012785702,4175954704530632576,2087977352265316288,211586035588622777,315744891016338177,45479180608348614,312375131444342745,4549717452327518848,4389641910912371200,-3159280879955038791]⟩,⟨[r3q,rm,r3,rr,r6M,r0z,rY,rhm,r2,r4,r9,rh,rF,rA,rad,r1Q,r0,r2a],[1,w0l,268244930747062656,w0d,189149267978319168,208248238552844922,w8,wh,w1q,wg,we,w9,wa,wb,w7,w0l,wi,-17143908708202841]⟩,⟨[r3q,r13,rm,rH,r0w,r2,r0z,rf,rY,ri,r4,rh,rF,rA,rad,r28,r0,r2a],[3,w0P,w1G,465753504659663744,-1536367708419830144,w0Z,w1H,wS,w4,wf,w5,w1,w2,w0,w3,w1I,wd,wK]⟩,⟨[r3q,r29,rY,rX,rE,r0z,r2,r40,rr,r4,r9,rh,rF,rA,rad,rm,r0,r2a],[9,w10,w0q,w11,w12,w13,w14,w15,w16,w17,w18,w01,w02,w03,w04,w19,w00,-409177611910672929]⟩,⟨[r3q,r0K,r7,rY,rm,rE,r0L,r0z,r3,r4,r9,rh,rF,rA,rad,rf,r0,r2a],[3,wc,wX,w4,wY,ww,wt,wE,ww,wf,w5,w1,w2,w0,w3,wZ,wd,w0f]⟩,⟨[r3q,r0K,r3,r7,r0L,rm,r0z,rY,rE,r4,r9,rh,rF,rA,rad,rf,r0,r2a],[3,wc,ww,wX,wt,wY,wE,w4,ww,wf,w5,w1,w2,w0,w3,wZ,wd,w0f]⟩]
theorem Q3:WidePrice73.allOkay73 18 C11=true:=by decide +kernel
abbrev C12:List FQ.C:=[⟨[r3q,r1C,rY,rm,rf,rb,r0z,rE,r6c,rH,r3,rp,rh,r2B,rA,r4H,r2,r3W],[3,w1z,w4,w1A,w1B,wd,wE,w1C,w1D,wv,w1E,wv,w1,w2,w0,w3,w1F,wO]⟩,⟨[r3q,r13,rm,r2,r1Q,r3,r0z,rY,r7,r4,r9,rh,r2B,rA,r4H,rH,r0,r3W],[3,w0P,w1G,65143361244020864,w1I,284834904319634432,w1H,w4,268531959794608384,wf,w5,w1,w2,w0,w3,w0Z,wd,136392537303557643]⟩,⟨[r3q,r29,rY,rX,rE,r0z,r2,r40,rr,r4,r9,rh,r2B,rA,r4H,rm,r0,r3W],[9,w10,w0q,w11,w12,w13,w14,w15,w16,w17,w18,w01,w02,w03,w04,w19,w00,w1J]⟩,⟨[r3q,r0K,r7,r3,rm,rE,r0z,r0L,rY,r4,r9,rh,r2B,rA,r4H,rf,r0,r3W],[3,wc,wX,ww,wY,ww,wE,wt,w4,wf,w5,w1,w2,w0,w3,wZ,wd,wO]⟩,⟨[r3q,r0K,r7,rY,r0L,r3,r0z,rm,rE,r4,r9,rh,r2B,rA,r4H,rf,r0,r3W],[3,wc,wX,w4,wt,ww,wE,wY,ww,wf,w5,w1,w2,w0,w3,wZ,wd,wO]⟩,⟨[r3q,r1C,rY,r3,rf,rm,r0z,rb,r6c,rH,rE,rp,rh,r2B,rA,r4H,r2,r4T],[3,w1z,w4,w1E,w1B,w1A,wE,wd,w1D,wv,w1C,wv,w1,w2,w0,w3,w1F,wO]⟩,⟨[r3q,r13,rm,r7,r1Q,r3,r0z,rY,r2,rH,r4,r9,rh,r2B,rA,r4H,r0,r4T],[3,w0P,w1G,268531959794608384,w1I,284834904319634432,w1H,w4,65143361244020864,w0Z,wf,w5,w1,w2,w0,w3,wd,136392537303557643]⟩,⟨[r3q,r29,r2,rY,rX,r0z,rE,r40,rr,r4,r9,rh,r2B,rA,r4H,rm,r0,r4T],[9,w10,w14,w0q,w11,w13,w12,w15,w16,w17,w18,w01,w02,w03,w04,w19,w00,w1J]⟩,⟨[r3q,r0K,rE,r3,rm,r0L,r0z,r7,rY,r4,r9,rh,r2B,rA,r4H,rf,r0,r4T],[3,wc,ww,ww,wY,wt,wE,wX,w4,wf,w5,w1,w2,w0,w3,wZ,wd,wO]⟩,⟨[r3q,r0K,r7,rY,r0L,r3,r0z,rm,rE,r4,r9,rh,r2B,rA,r4H,rf,r0,r4T],[3,wc,wX,w4,wt,ww,wE,wY,ww,wf,w5,w1,w2,w0,w3,wZ,wd,wO]⟩,⟨[r3q,rp,rm,r3,r0f,r7,rfT,ra,r2,rd,r5,rb,rg,rh,r2B,rA,r07,r0,r5a],[5,wm,w0m,wG,-31180275002062210,wQ,wH,ws,wP,ws,wl,wj,wC,wo,wp,wq,wr,wV,-529182828730790174]⟩,⟨[r3q,rd,r2,rp,r0f,rm,r3,ra,r5,r5a,r7,rb,rg,rh,rF,rA,r07,r0,rfU],[5,ws,wP,wm,-31180275002062210,w0m,wG,ws,wl,-529182828730790174,wQ,wj,wC,wo,wp,wq,wr,wV,wH]⟩,⟨[r3q,r1C,r0f,r2,r0q,r3,rE,rH,rf,r5a,rb,rp,rh,r2B,rA,r07,rm,r5J],[9,w1h,-56124495003711978,535003415083856544,13852864793707296,365506517187968896,1067275126075363008,252673512859256576,2103070013496340928,2867028932300549834,w00,280379242446671168,w01,w02,w03,w04,3120917110141436032,553237127097861921]⟩,⟨[r3q,r13,rm,rg7,r0f,rf,r5a,r4O,rH,r4,r9,rh,r2B,rA,r07,rct,r0,r5J],[7,19824189275088128,651955555921105280,2004615370603570176,-43652385002887094,388283272878657408,1999474057868200406,453713663170224000,449473075756120448,942957513926271872,471478756963135936,47777491907108369,71297233455302169,10269492395433558,70536320003561265,1453901054764957312,991209463754406400,318249253708301167]⟩,⟨[r3q,r13,r1Q,r2,r0f,raK,r4O,r5a,rm,r4,r9,rh,r2B,rA,r07,rf,r0,r5J],[1,wx,55540796244551776,391358926611715552,-6236055000412442,174989132781827648,41380661048060256,349849590517760122,125241727685595072,wg,we,w9,wa,wb,w7,335746373105277344,wi,45464179101185881]⟩,⟨[r3q,r29,r0f,r5a,rX,rE,r2,r40,rr,r4,r9,rh,r2B,rA,r07,rm,r0,r5J],[9,w10,-56124495003711978,w13,w11,w12,w14,w15,w16,w17,w18,w01,w02,w03,w04,w19,w00,w1J]⟩,⟨[r3q,r0K,rE,r7,rm,r0L,r5a,r0f,rf,r3,r4,r9,rh,r2B,rA,r07,r0,r5J],[3,wc,ww,wX,wY,wt,wE,-18708165001237326,wZ,ww,wf,w5,w1,w2,w0,w3,wd,wO]⟩,⟨[r3q,r0K,r0f,r3,r0L,rf,rm,r5a,r7,rE,r4,r9,rh,r2B,rA,r07,r0,r5J],[3,wc,-18708165001237326,ww,wt,wZ,wY,wE,wX,ww,wf,w5,w1,w2,w0,w3,wd,wO]⟩,⟨[r3q,rp,r1Y,r3,rfV,r7,rm,ra,r2,rd,r5,rb,rg,rh,r2B,rA,r07,r0,r7Q],[15,1539020256695460096,wn,2003050717078214400,271550004008554761,111783821448175104,w1p,wA,687533361006728064,wA,wB,wD,2596437525958654848,wL,w06,wM,wN,w0n,-1556368211190308312]⟩,⟨[r3q,r5,r1Y,r2,rp,rX,rm,r3,ra,rf,r7Q,ry,rd,rh,rF,rdI,r07,r0,rpA],[15,wB,wn,767687633502196096,1347082162751816960,191938093943643136,w1p,1922896444582746368,wA,80154272495468032,-1556368211190308312,wD,wA,wL,w06,wM,wN,w1o,271550004008554761]⟩,⟨[r3q,rN,r1Y,r2,rp,r3,rm,rH,ra,rb,rd,rg,r5,rh,rF,rdI,r07,r7,r7Q],[3,wk,w8,282333341005908152,162977382534529480,wS,-162977382534529480,181033336005703174,w1a,wd,w1a,530290961741989464,wc,w1,w2,w0,w3,167183433094197560,-21620304628936584]⟩,⟨[r3q,rfW,r7Q,r2,rE,rf,rm,r0q,r3,rY,rH,rp,rb,rh,r2B,rA,r07,r0],[3,85416050596188171,427695910216987886,190709012332506240,182514806428030848,593777318970422912,429828365244700672,wc,6339793109040640,w4,100723891803602048,wg,w5,w1,w2,w0,w3,wk]⟩,⟨[r3q,rp,rm,r3,r2,raa,rE,ra,rf,rd,r5,rb,rg,rh,r2B,rA,r07,r0,rbG],[3,253494050537381067,18055953471173694,24693568492730918,658249915928820114,w4,wH,w1a,466433242925763549,w1a,wc,w5,356357502786598113,w1,w2,w0,w3,wk,9148194628111700]⟩]
theorem Q4:WidePrice73.allOkay73 18 C12=true:=by decide +kernel
abbrev C13:List FQ.C:=[⟨[r3q,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rh,rf4,rdI,r0G,rfa,r0,r0v],[15,w0u,w0v,wA,wC,w1b,w05,wA,w0w,w0x,wB,w07,wD,wL,231975278198217519,wM,wN,w06,w0n,w1K]⟩,⟨[r3q,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rh,rf5,r0v,r2R,rfb,r0,r9m],[15,w0u,w0v,wA,wC,w1b,w05,wA,w0w,w0x,wB,w07,wD,wL,362749009040793114,w1K,wN,wM,w0n,w06]⟩,⟨[r3q,rq,r3,rd,rX,rf6,r1,ra,rf,r2,r5,rp,rb,rh,r0v,r10,rfb,r2R,rfa,r0],[15,w0u,w0v,wA,wC,209969223065145609,w05,wA,w0w,w0x,wB,w07,wD,wL,w1K,w1b,wM,wN,w06,w0n]⟩,⟨[r3q,rt2,rq,r0z,rdb,r7,rvb,ra,rac,r6c,r0d,rb,rh,rf,r9m,r2R,rt3,rd,rY,r0],[1,wl,-202651313151523364,w0k,619991241768685888,1587351401899371456,wb,356238863296919104,377665998000168640,wh,wv,90010324451977280,w9,539522982865032640,wa,w7,wl,356238863296919104,w8,51591027512937920]⟩,⟨[r3q,rq,r3,rd,rX,r10,r0z,ra,rf,r2,r5,rp,rb,rh,r8,rY,rcp,rfb,rfa,r0],[3,105256417572099484,25903901371878928,w1c,5120456611793836,34957168221743883,18441059665758870,w1c,374706242043763952,680188292697226052,wc,wg,w5,w1,279958964086860812,w4,w3,w0,w2,wk]⟩,⟨[r3q,rd,rq,r2,rT,rf,ra,rY,r5,ri,rb,rh,rnb,r81,rem,rfj,r3,r1I,r0,r2I],[3,w6,wF,w0i,196043673255714646,w0h,w6,w4,wc,wf,w5,w1,w3,161086505033970763,w0,w2,w6,w1L,wk,83569078888047078]⟩,⟨[r3q,r97,r3,rfj,r2g,raG,r2,ra,rf,rY,r5,r0g,rb,rh,rd,rem,rvc,rq,r0,r2I],[15,92329291235831241,w0v,60450494739816264,wC,w1b,w0x,wA,w0w,w05,wB,w07,wD,wL,wA,wM,wN,w0u,w0n,1956865651135695486]⟩,⟨[r3q,rd,r97,r2,rem,rf,ra,r3,rY,r5,rb,rh,r7R,rq,r0Z,rnb,r1n,r1I,r0,r2I],[3,w6,w2,438131638044873876,w0,315802644637599528,w6,84807498778043352,w4,wc,w5,w1,w0,wF,190025022098656748,w3,w5,w1L,wk,83569078888047078]⟩]
theorem Q7:WidePrice73.allOkay73 19 C13=true:=by decide +kernel
abbrev C14:List FQ.C:=[⟨[r3q,rq,r3,rd,rX,r10,r2,ra,rf,rY,r5,rp,rb,rh,rna,rdI,rF,rfa,r6b,r0,r2I],[15,w0u,w0v,wA,wC,82456549872888174,w0x,wA,w0w,w05,wB,w07,wD,wL,wN,wM,70323236102759331,82456549872888174,302298514300976850,w0n,1587548486192370522]⟩,⟨[r3q,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,rh,rvc,r5,r8,rn9,r0g,riO,r0,r2I],[3,w4,105256417572099484,w1L,5120456611793836,34957168221743883,w1c,w1c,25903901371878928,374706242043763952,559268886976835312,w5,w1,w3,wc,159039558366470072,w0,wg,w2,wk,223397751775022610]⟩,⟨[r3q,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,rh,rem,r5,riO,rna,r0g,rfj,r0,r2I],[21,130957155008661282,1372953156470576676,184658582471662482,990080546481377284,483259515101912289,1406520743979807660,1406520743979807660,1453643776534913072,1350627227374587088,2165447066806676392,1414436270889407808,143332475721325107,30808477186300674,118945135650528768,60041595080544699,211608960010683795,942957513926271872,153850105285361808,1559192120373811392,2518021612623978702]⟩]
theorem Qb:WidePrice73.allOkay73 20 C14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG128Psi73psidx301a0n0Y1
end
open ProximityPrize.SubmissionBinaryLower.GPayG128Psi73psidx301a0n0Y1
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
theorem G128Psi73psidx301a0n0Y1:JRulesB72 .d .psi 128 ⟨257319011253087488,257319011253087488,-377127034153337600,68575634832811364,175014684848645276,-243590319681456640,-40306468573463580,0,6236055000412442,377127034153337600,5664054078596608,-67354108137590848,-105602190146982420,6825355986729767,10185319065043167,1467070342204794,0⟩ 10076617143365895 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have t:=h.q.hX
  have d:=h.q.he.1
  have u0:=h.q.hr
  have u2:=h.q.hv.1
  have u7:=h.q.hv.2
  have u8:=h.q.hi
  have v0:=h.limit
  have v2:=hz.hw
  have v4:=h.pay.pos
  have y1:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have x : 0 ≤ max (T-2) 0 := le_max_right _ _
  have v1 : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 128≤z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ ∧ -4*128≤yW) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,c2,c9,e6⟩|⟨l,c2⟩|⟨l,c2⟩|⟨l,c2⟩|⟨l,c2⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨y,a8,b3,b6⟩|⟨y,a8,b3,b6,c6⟩;rcases splitGap53 h.modT (by decide) (0) with a0|a0;exact p16 Q5 0 l u8 erz u2 n ezr v4 a0 h.cz c2 c9 b6 x;exact p16 Q5 1 l re erz ezr n u8 v4 v1 un h.cz c2 c9 b6 a0;exact p16 Q5 2 l un u8 erz n re ezr v4 v1 c2 c9 c6 x b6
  ·rcases h.noGPay with y|⟨y,a8⟩|y
   ·exact vd8 Qa 0 v2 d az y h.b0 u2 u7 h.so l
   ·rcases h.cash67 with a0|⟨a0,j⟩
    ·exact vd1 Q6 0 y a0
    ·have mixZ:=pickZero73_1 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,a6⟩|⟨m,a6,b5⟩;exact p17 Q1 0 a8 v2 u0 az y n v1 erz j u2 av h.cz s t a6 l;exact p17 Q1 1 a6 v2 u0 az y n v1 erz j u2 av a8 s t b5 l
   ·have mixZ:=pickZero73_1 (by decide) l mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a0,j⟩|⟨a0,j,b1⟩
    ·rcases h.zeros60 with ⟨m,a6⟩|⟨m,a6⟩|⟨m,a6,b5,b2⟩|⟨m,a6,b5,b2⟩|⟨m,a6,b5,b2⟩|⟨m,a6,b5,b2⟩|⟨m,a6,b5,b2⟩
     ·exact p17 Q1 2 a6 v2 ez az u0 n erz u7 v1 h.cz s t j ezr y l
     ·exact p17 Q1 3 y v0 ez ezr m n a6 un d h.cz s t j u8 x l
     ·rcases h.zero67plus with a5|a5|a5|a5|⟨a5,b7⟩|a5|a5|a5;exact vd1 Q6 0 a5 m;exact vd3 Q0 0 a5 a6;exact p17 Q1 4 b2 ezr u2 erz n v2 b5 m un h.cz s t j a5 x l;exact p17 Q1 5 a5 erz u7 n v2 u0 d m ut h.cz s t j v0 x l;exact p17 Q1 6 a5 un u7 n ezr v0 b7 m erz h.cz s t j d x l;exact p17 Q1 7 a5 u7 u2 ezr m n erz d b5 ut h.cz s t j x l;exact p17 Q1 8 a5 u7 un n d erz u2 ezr m h.cz s t j v0 x l;exact p17 Q1 9 a5 m v0 erz u2 n d un u7 h.cz s t j ezr x l
     ·rcases h.zero66 with a5|a5|a5|a5
      ·exact vd1 Q6 0 a5 m
      ·exact vd3 Q0 1 a6 a5
      ·rcases h.vCases with a9|⟨a9,b8,c7,b9,d2,e0⟩
       ·rcases h.alignedZero73 m a6 with ⟨o,alignedPay⟩|⟨⟨o,c4⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with b4|b4;exact p17 Q1 10 b2 u0 d erz n ezr o m u2 h.cz s t j b4 x l;exact p17 Q1 11 b4 u2 d u0 erz n v0 m ut h.cz s t j u7 x l;rcases alignedPay with b4|⟨b4,d6⟩;exact p17 Q1 12 b2 c4 d u0 n ezr erz m u2 h.cz s t j b4 x l;exact p17 Q1 13 v0 d6 u0 u7 n u2 erz m ut h.cz s t j d x l;exact p17 Q1 14 b2 o d n ezr u0 erz m ut h.cz s t j u7 x l;rcases alignedPay with b4|b4;exact p17 Q1 15 o u0 d erz n ezr b2 m u2 h.cz s t j b4 x l;exact p17 Q1 16 b4 erz u7 n u2 v0 d m ut h.cz s t j u0 x l;rcases alignedPay with b4|b4;exact p17 Q1 17 o u0 b2 d n ezr erz m u2 h.cz s t j b4 x l;exact p17 Q1 18 b4 d v0 erz n u2 u7 m ut h.cz s t j u0 x l
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a9
        exact p17 Q1 19 b2 vr ez erz n u8 ut uv m h.cz s t j b8 x l
      ·exact p17 Q1 20 b2 a5 ez erz n u8 m un y1 h.cz s t j ezr x l
     ·exact p17 Q1 21 b2 u7 m erz n b5 ez u2 ut h.cz s t j u0 x l
     ·rcases h.vCases with a5|⟨a5,b7,c0,c5,d0,d3⟩
      ·rcases h.alignedZero73 m a6 with ⟨a9,alignedPay⟩|⟨⟨a9,b8⟩,alignedPay⟩|⟨a9,alignedPay⟩|⟨a9,alignedPay⟩|⟨a9,alignedPay⟩;rcases alignedPay with o|o;exact p17 Q1 22 b2 m ezr d n v2 a9 u0 erz h.cz s t j o x l;exact p17 Q1 23 v0 o ez u2 d n u0 m ut h.cz s t j erz x l;rcases alignedPay with o|⟨o,c4⟩;exact p17 Q1 24 b8 erz a9 d n u0 ezr m u2 h.cz s t j o x l;exact p17 Q1 25 c4 erz u0 d n v0 ezr m u2 h.cz s t j u7 x l;exact p17 Q1 26 b2 a9 d u2 n erz u0 m ut h.cz s t j u7 x l;rcases alignedPay with o|o;exact p17 Q1 27 a9 u0 d erz n ezr b2 m u2 h.cz s t j o x l;exact p17 Q1 28 o u0 v2 u7 n erz v0 m ut h.cz s t j d x l;rcases alignedPay with o|o;exact p17 Q1 29 a9 u0 d erz n ezr b2 m u2 h.cz s t j o x l;exact p17 Q1 30 o u0 v2 erz n v0 u7 m ut h.cz s t j d x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a5
       exact p17 Q1 31 b2 y ez u8 n vr d uv m h.cz s t j b7 x l
     ·rcases h.vCases with a5|⟨a5,b7,c0,c5,d0,d3⟩
      ·rcases h.alignedZero73 m a6 with ⟨a9,alignedPay⟩|⟨⟨a9,b8⟩,alignedPay⟩|⟨a9,alignedPay⟩|⟨a9,alignedPay⟩|⟨a9,alignedPay⟩;rcases alignedPay with o|o;exact p17 Q2 0 b2 m ezr v2 n o a9 u0 d h.cz s t j erz x l;exact p17 Q1 23 v0 o ez u2 d n u0 m ut h.cz s t j erz x l;rcases alignedPay with o|⟨o,c4⟩;exact p17 Q2 1 b2 b8 u0 d n ezr erz m u2 h.cz s t j o x l;exact p17 Q2 2 c4 d u0 v0 n ezr erz m u2 h.cz s t j u7 x l;exact p17 Q2 3 b2 a9 d v2 n erz u7 m ut h.cz s t j u0 x l;rcases alignedPay with o|o;exact p17 Q2 4 a9 erz d u0 n ezr b2 m u2 h.cz s t j o x l;exact p17 Q2 5 o u7 d v2 n erz v0 m ut h.cz s t j u0 x l;rcases alignedPay with o|o;exact p17 Q2 6 a9 erz d u0 n ezr b2 m u2 h.cz s t j o x l;exact p17 Q2 7 o u7 u0 v2 n erz v0 m ut h.cz s t j d x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a5
       exact p17 Q2 8 b2 y ez u8 n vr d uv m h.cz s t j b7 x l
    ·exact p17 Q2 9 j u0 ez az v2 n erz u7 v1 y s t b1 ezr x l
  ·rcases h.noGPay with y|⟨y,a8⟩|y
   ·exact vd8 Qa 1 h.so v2 d az y h.b0 u2 u7 l
   ·rcases h.cash67 with a0|⟨a0,j⟩
    ·exact vd1 Q6 0 y a0
    ·have mixZ:=pickZero73_2 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,a6⟩
     ·exact p17 Q2 10 a8 v2 u0 az y n v1 erz j u2 av h.cz s t a6 l
   ·have mixZ:=pickZero73_2 (by decide) l mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a0,j⟩
    ·rcases h.zeros60 with ⟨m,a6⟩|⟨m,a6⟩|⟨m,a6,b5,b2⟩|⟨m,a6,b5,b2⟩|⟨m,a6,b5,b2⟩|⟨m,a6,b5,b2⟩|⟨m,a6,b5,b2⟩;exact p17 Q2 11 a6 v2 ez az u0 n erz u7 v1 h.cz s t j ezr y l;exact p17 Q2 12 y v0 ez ezr m n a6 un d h.cz s t j u8 x l;exact p17 Q2 13 b2 erz u2 u7 n v2 v0 m ut h.cz s t j u0 x l;exact p17 Q2 14 b2 ezr ez erz n u8 m un y1 h.cz s t j v0 x l;exact p17 Q2 15 b2 u7 m erz n b5 ez u2 ut h.cz s t j u0 x l;exact p17 Q2 16 b2 y ez u8 n ezr m un d h.cz s t j v0 x l;exact p17 Q2 17 b2 y ez u8 n ezr m un d h.cz s t j v0 x l
  ·rcases h.noGPay with y|⟨y,a8⟩|y
   ·exact vd8 Qa 2 h.so v2 d az y h.b0 u2 u7 l
   ·rcases h.cash67 with a0|⟨a0,j⟩
    ·exact vd1 Q6 0 y a0
    ·have mixZ:=pickZero73_3 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,a6⟩
     ·exact p17 Q2 18 a8 v2 u0 az y n v1 j u2 av h.cz s t a6 erz l
   ·have mixZ:=pickZero73_3 (by decide) l mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a0,j⟩
    ·exact p17 Q2 19 y u0 ez az v2 n erz u7 v1 h.cz s t j ezr x l
  ·rcases cashZ with y|y|⟨y,a8,b3⟩|⟨y,a8⟩|y
   ·have mixZ:=pickZero73_4 (by decide) l mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a0,j,b1⟩|⟨a0,j,b1⟩|⟨a0,j⟩
    ·exact p16 Q5 3 y ez kwz n u8 uk v4 uv v1 s j b1 kz x l
    ·exact p16 Q5 4 y ez kwz n u8 uk v4 uv v1 s t b1 kz x l
    ·rcases h.vCases with m|⟨m,a6,b5,b2,d4,e1⟩
     ·rcases h.fix with a5|⟨a5,b7,c0⟩;rcases splitGap53 h.q.hp (by decide) (31) with a9|a9;exact vd6 Q8 0 kwz a9 u2 ez a0;rcases splitMultiple53 hb0 (by decide) (-3) with o|o;exact p16 Q5 5 y1 y ut n u8 h.q.hK v4 a5 m kwz s t j x o;exact p16 Q5 6 a5 y m n h.b0 h.so u8 v4 ut a9 s t j y1 x o;rcases h.uCases with a9|⟨a9,b8,c7,b9,d2⟩;rcases splitGap53 h.q.hp (by decide) (31) with o|o;exact vd6 Q8 1 kwz u2 o ez a0;rcases splitGap53 h.modT (by decide) (0) with b4|b4;exact vd2 Q9 0 a5 a9 b4;rcases splitMultiple53 hb0 (by decide) (-3) with c3|c3;exact p16 Q5 7 m y1 y n u8 b4 v4 v1 kwz s t j h.q.hK un c3;exact p16 Q5 8 b4 un y m n h.b0 h.so u8 v4 v1 o s t j y1 c3;rcases h.cash67 with o|⟨o,c4⟩;exact vd1 Q6 0 a5 o;rcases splitGap53 h.q.hp (by decide) (31) with b4|b4;exact vd6 Q8 2 kwz u2 ez b4 a0;exact p17 Q2 20 y1 c4 b4 y u8 n d2 v1 av m s t j a9 x a0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m
      rcases h.neg hz with a5|⟨a5,b7⟩;exact p16 Q5 9 a5 ez y u8 n h.b0 h.so v4 uv d4 s t j m x a0;exact p16 Q5 10 uv ez y u8 n kz b7 v4 m d4 s t j x a0
   ·have mixZ:=pickZero73_4 (by decide) l mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a0,j,b1⟩|⟨a0,j,b1⟩|⟨a0,j⟩;exact vd3 Q0 2 a0 y;exact vd3 Q0 2 a0 y;exact p16 Q5 11 ez kwz n u8 uk v4 uv v1 h.cz s t j kz x y
   ·exact p16 Q5 12 ez kwz n u8 uk v4 uv v1 h.cz s t b3 kz y x
   ·have mixZ:=pickZero73_4 (by decide) l mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a0,j,b1⟩|⟨a0,j,b1⟩|⟨a0,j⟩;exact p16 Q5 13 ez kwz n u8 uk v4 uv v1 h.cz s j b1 kz l x;exact p16 Q5 14 j ez kwz n u8 uk v4 uv v1 s t b1 kz l x;exact vd3 Q0 3 y a0
   ·exact vd3 Q0 4 y l
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d:=h.q.hi
  have u0:=h.q.hX
  have u1:=h.q.hc
  have u2:=h.q.hL
  have u4:=h.pay.pos
  have u5:=h.q.he.1
  have u7:=h.q.hv.1
  have u9:=h.pay.floor
  have v0:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have y : 0 ≤ max (T-2) 0 := le_max_right _ _
  have o : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,c2⟩|⟨m,c2⟩|⟨m,c2,c9⟩|⟨m,c2,c9⟩|⟨m,c2⟩
  ·rcases hf with n|n;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact p17 Q2 21 d n ie v0 u1 uk u4 o h.cz u2 u0 l uv y hg;exact p17 Q2 22 h.so m ie d u1 h.b0 n u4 uv o h.cz u2 u0 x u5 y hg;exact vd3 Q0 5 m j;exact vd3 Q0 6 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact p18 Q3 0 m n d h.so u7 u1 h.b0 u5 av u4 o un h.cz u2 u0 l y hg;exact p18 Q3 1 h.so m u7 u5 d u1 h.b0 av n u4 o un h.cz u2 u0 x y hg;exact vd3 Q0 5 m j;exact vd3 Q0 6 m j
  ·rcases hf with n|n;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 7 m j;exact p17 Q2 23 h.so m d u1 h.b0 ie n u4 uv o h.cz u2 u0 x u5 y hg;exact vd3 Q0 8 m j;exact vd3 Q0 9 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 7 m j;exact p18 Q3 2 h.so m u7 u5 d u1 h.b0 av n u4 o un h.cz u2 u0 x y hg;exact vd3 Q0 8 m j;exact vd3 Q0 9 m j
  ·rcases hf with n|n;rcases id hp with j|⟨j,l⟩|j;exact vd3 Q0 10 j m;rcases costs53 mix hp with ⟨s,t⟩|⟨s,t,b5⟩|⟨s,t,b5⟩|⟨s,t⟩;exact vd3 Q0 11 s m;exact vd3 Q0 10 t m;exact p17 Q2 24 u4 h.so n ie d u1 h.b0 hg uv o h.cz l u0 b5 u5 y j;exact vd3 Q0 12 j s;rcases costs53 mix hp with ⟨s,t⟩|⟨s,t,b5⟩|⟨s,t,b5⟩|⟨s,t⟩;exact vd3 Q0 6 s j;exact vd3 Q0 13 t j;exact vd3 Q0 12 s j;exact p17 Q2 25 u4 h.so n ie d u1 h.b0 hg uv o h.cz u2 u0 t u5 y ef;rcases id hp with j|⟨j,l⟩|j;exact vd3 Q0 10 j m;rcases costs53 mix hp with ⟨s,t⟩|⟨s,t,b5⟩|⟨s,t,b5⟩|⟨s,t⟩;exact vd3 Q0 11 s m;exact vd3 Q0 10 t m;rcases splitGap53 h.modT (by decide) (0) with a5|a5;exact p18 Q3 3 u4 h.so n av u7 d u1 h.b0 u5 hg a5 un h.cz l u0 b5 y j;exact p18 Q3 4 a5 h.so n o u7 d u1 h.b0 u5 hg un u4 h.cz l u0 b5 av j;exact vd3 Q0 12 j s;rcases costs53 mix hp with ⟨s,t⟩|⟨s,t,b5⟩|⟨s,t,b5⟩|⟨s,t⟩;exact vd3 Q0 6 s j;exact vd3 Q0 13 t j;exact vd3 Q0 12 s j;exact p18 Q3 5 u9 n av ie d hw her cm v0 un o h.cz u2 u0 t y j
  ·rcases hf with n|n;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 14 j m;exact vd3 Q0 15 l m;exact vd3 Q0 16 j m;exact p18 Q3 6 hw u9 ie av d u1 n hg h.q.hv.2 uv o h.cz u2 u0 l y m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 14 j m;exact vd3 Q0 15 l m;exact vd3 Q0 16 j m;exact p18 Q3 7 u9 n av ie her v0 hw cm d o un h.cz u2 u0 l y m
  ·rcases hf with n|n;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 17 j m;exact vd3 Q0 18 l m;exact vd3 Q0 19 j m;exact p18 Q3 8 hw u9 ie av d u1 n hg h.q.hv.2 uv o h.cz u2 u0 l y m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 17 j m;exact vd3 Q0 18 l m;exact vd3 Q0 19 j m;exact p18 Q3 9 m u9 ie un hw her v0 av cm n d o h.cz u2 u0 l y
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.pay.pos
  have o:=h.q.hi
  have d:=h.q.he.1
  have u8:=h.q.ha
  have v1:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have m : 0 ≤ max (T-2) 0 := le_max_right _ _
  have s : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with j|j
    ·have l:=j
     have x:=j
     obtain ⟨a5,b7⟩:=mixCell
     exact p19 Q7 0 hk d h.so u8 j v1 h.b0 ie o n av s h.cz wax0 hX b7 lmu m hg
    ·rcases nearDiv53 nuq with l|⟨l,a2⟩
     ·have x:=j
      have a5:=j
      obtain ⟨a9,b8⟩:=mixCell
      exact p18 Q3 10 h.so hk o j v1 h.b0 ie n uv s h.cz wax0 hX b8 lmu d m hg
     ·have x:=j
      have a5:=j
      obtain ⟨a9,b8⟩:=mixCell
      exact vd2 Q9 1 a2 wax0 hg
   ·rcases nu with j|j
    ·have l:=j
     have x:=j
     obtain ⟨a5,b7,c0,c5⟩:=mixCell
     exact p19 Q7 1 hk d h.so u8 j v1 h.b0 ie o n av s h.cz wax0 hg c5 xmu m wax1
    ·rcases nearDiv53 nuq with l|⟨l,a2⟩
     ·have x:=j
      have a5:=j
      obtain ⟨a9,b8,c7,b9⟩:=mixCell
      exact p18 Q3 11 h.so hk o j v1 h.b0 ie n uv s h.cz wax0 hg b9 xmu d m wax1
     ·have x:=j
      have a5:=j
      obtain ⟨a9,b8,c7,b9⟩:=mixCell
      exact vd2 Q9 2 a2 wax0 hg
   ·rcases nu with j|j
    ·have l:=j
     have x:=j
     obtain ⟨a5,b7,c0,c5⟩:=mixCell
     exact p19 Q7 2 hk d h.so u8 wax0 v1 h.b0 ie o n av s h.cz hg j xmu c5 lmu m
    ·rcases nearDiv53 nuq with l|⟨l,a2⟩
     ·have x:=j
      have a5:=j
      obtain ⟨a9,b8,c7,b9⟩:=mixCell
      obtain ⟨a7,c4,e7,e8⟩:=jetCell
      rcases step53 k (21) with b4|b4
      ·rcases h.fix with c3|⟨c3,e2,e3⟩;exact p18 Q3 12 hk ie h.so g0x0 lmu h.b0 l b4 n c3 ut h.cz j xmu b9 h.q.hv.1 cm m;rcases h.cash67 with d7|⟨d7,e4⟩;exact vd1 Q6 0 c3 d7;rcases step53 a (5) with d8|d8;rcases splitGap53 h.q.hp (by decide) (31) with c8|c8;exact p18 Q3 13 um hk h.q.he.2 l g0x0 lmu h.b0 h.q.hv.2 h.so n h.cz j xmu b9 s c8 cm m;exact p17 Q2 26 ie hk g0x0 b4 wax2 h.b0 n s c8 h.cz uv wax1 b9 h.so h.q.hv.1 cm m;rcases splitGap53 (remAeps73 a) (by decide) (2) with c8|c8;exact vd2 Q9 3 ay d8 c8;rcases splitGap53 h.q.hp (by decide) (31) with d5|d5;exact p18 Q3 14 hk h.q.he.2 d5 g0x0 lmu h.b0 h.q.hv.2 n l um h.cz j xmu b9 h.so s cm m;exact p19 Q7 3 c8 hk g0x0 b4 h.q.hv.1 wax2 h.b0 d5 e4 um s h.cz ie wax1 b9 ya h.so cm m
      ·rcases h.vCases with c3|⟨c3,e2,e3,e9,e5,g0⟩
       ·exact p18 Q3 15 b4 hk d c3 wax0 v1 o n s h.cz j xmu b9 lmu um hg m
       ·have vr:=hv c3
        exact p18 Q3 16 h.so hk ut wax0 v1 h.b0 o ie n uv e5 h.cz j xmu b9 lmu hg m
     ·have x:=j
      have a5:=j
      obtain ⟨a9,b8,c7,b9⟩:=mixCell
      exact vd2 Q9 4 a2 wax0 hg
   ·rcases nu with j|j
    ·have l:=j
     have x:=j
     obtain ⟨a5,b7,c0⟩:=mixCell
     exact p19 Q7 4 hk d h.so u8 j g0x0 h.b0 ie o n av s h.cz h.q.hr cm c0 xmu lmu m
    ·have l:=j
     have x:=j
     obtain ⟨a5,b7,c0⟩:=mixCell
     obtain ⟨a9,b8,c7⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with a7|a7
     ·rcases h.vCases with b4|⟨b4,d6,g1,g2,g3,g4⟩
      ·exact p17 Q2 27 hk h.q.hs d b4 g0x0 h.q.hr o n a7 h.cz wax1 c0 wax0 ur cm m
      ·have vr:=hv b4
       exact p17 Q2 28 h.so hk uv g0x0 h.b0 o ie n b4 a7 h.cz wax1 c0 wax0 rv cm m
     ·exact p17 Q2 29 hk h.q.hs d a7 o g0x0 un ie n s h.cz wax1 c0 wax0 rv cm
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with j|j;rcases nu2 with l|l;exact p20 Qb 0 hk d h.so u8 j o h.b0 ie cm n av s h.cz y2 hX hL lmu3 l m g0x0;exact p20 Qb 1 cm hk l u8 j h.so h.b0 d ie o s h.cz y2 n h.q.hr xmu3 av lmu3 m g0x0;rcases nearDiv53 nuq3 with l|⟨l,a2⟩;rcases nu2 with x|x;exact p20 Qb 2 cm hk j u8 x h.so h.b0 d ie o s h.cz xmu3 n lmu2 y2 av lmu3 m g0x0;exact p19 Q7 5 h.so hk o j ie h.b0 cm n uv s h.cz y2 l xmu3 lmu3 d x m g0x0;rcases nu2 with x|x;exact p19 Q7 6 l d lmu2 u8 x o h.b0 ie cm n av s h.cz h.so xmu2 y2 hk m g0x0;exact p19 Q7 7 h.so l o xmu3 ie h.b0 d cm n s h.cz a2 hk rv y2 ur x m g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=high.eq
  have o:=h.q.hX
  have u0:=h.q.hi
  have u1:=h.q.hL
  have u2:=h.q.hv.1
  have u4:=h.q.he.1
  have u8:=h.pay.pos
  have v1:=high.w2
  have v3:=h.q.ha
  have v4:=h.q.hc
  have v8:=h.q.hv.2
  have y5:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have t : 0 ≤ max (T-2) 0 := le_max_right _ _
  have u7 : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have fresh73:4*(k-r+w)≤2*128 ∨ 4*(k-r+w)=3*128 ∧ -3*128≤yW ∨ 4*128≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Qa 3 hw n h.b0 v8 u2 h.so v3 wax0 hg
   ·exact vd8 Qa 4 u2 v3 v8 wax0 h.b0 hw h.so n hg
   ·obtain ⟨j,m,x⟩:=mixCell
    exact p18 Q3 17 hw u2 u7 av ie h.so v4 h.b0 v3 hg n u8 h.cz wax1 o x t wax0
   ·rcases fresh73 with j|⟨j,m⟩|j;exact vd3 Q0 20 j wax0;exact p18 Q3 18 u2 n h.so u4 u0 v4 h.b0 av hg u8 u7 un h.cz u1 o m t wax0;exact vd3 Q0 21 wax0 j
   ·obtain ⟨j,m,x,b6⟩:=jetCell
    obtain ⟨l,s,b1,c1⟩:=mixCell
    exact p18 Q3 19 h.b0 n h.so u4 u0 v4 u2 u8 av u7 un h.cz wax1 wax2 c1 hg t wax0
   ·obtain ⟨j,m,x⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with l|l;rcases step53 r (89) with d|d;exact p18 Q3 20 u2 h.so d v3 n v4 h.b0 u8 hg ie av l h.cz u1 wax1 x t wax0;rcases h.uCases with a5|⟨a5,b7,c0,c5,d0⟩;rcases h.vCases with a9|⟨a9,b8,c7,b9,d2,e0⟩;rcases step53 k (83) with a7|a7;exact p17 Q2 30 ie u8 u2 a7 g0x0 h.b0 cm d h.so a5 l h.cz u1 wax1 x t wax0;exact p17 Q2 31 u4 u0 d a5 g0x0 a9 cm u8 a7 l h.cz u1 wax1 x t wax0;exact p18 Q3 21 ie n u0 h.so b8 u8 v4 a9 h.b0 hg a5 l h.cz u1 wax1 x t wax0;rcases step53 r (91) with a9|a9;exact p18 Q3 22 n h.so c0 u2 v4 a9 ie hg h.b0 um l h.cz u1 wax1 x u8 t wax0;exact p17 Qc 0 a9 u2 h.so uv g0x0 cm u0 u4 h.b0 l h.cz u1 wax1 x u8 t wax0;rcases step53 r (89) with d|d;exact p18 Q3 23 u2 h.so u7 v3 n v4 h.b0 u8 hg l un ie h.cz u1 wax1 x d wax0;rcases h.vCases with a5|⟨a5,b7,c0,c5,d0,d3⟩;rcases step53 k (83) with a9|a9;exact p17 Qc 1 ie l u7 a9 g0x0 h.b0 cm d h.so un u8 h.cz u1 wax1 x u2 wax0;exact p17 Qc 2 u7 u0 d a9 g0x0 a5 cm l un u8 h.cz u1 wax1 x u4 wax0;exact vd2 Q9 5 l un d0
   ·rcases h.mains60 high with ⟨j,m⟩|⟨j,m,x,b6⟩|⟨j,m,x,b6⟩|⟨j,m,x,b6,c6⟩|⟨j,m,x,b6,c6⟩
    ·rcases h.cash67 with l|⟨l,s⟩
     ·exact vd1 Q6 0 j l
     ·obtain ⟨d,a6,b5,_⟩:=mixCell
      exact p18 Q3 24 m cm n ie u7 g0x0 lm s v1 u4 av h.cz wax1 o b5 u0 wax0
    ·obtain ⟨l,s,b1,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (42) with d|d;rcases step53 p (373) with a5|a5;exact vd9 Qd 0 b6 u2 v8 m a5 n g0x0 y5 d wax0;exact p18 Q3 25 av x d v3 n v4 hg a5 v8 j u2 h.cz wax1 o b1 t wax0;rcases h.vCases with a5|⟨a5,b7,c0,c5,d0,d3⟩;rcases step53 p (399) with a9|a9;exact p18 Q3 26 b6 n a5 a9 ie g0x0 m cm j ut h.cz wax1 o b1 d t wax0;exact p18 Q3 27 n u4 a5 d g0x0 cm a9 u0 j ut h.cz wax1 o b1 m t wax0;exact p18 Q3 28 b6 n v1 a5 u0 g0x0 ie cm uv j h.cz wax1 o b1 b7 t wax0
    ·rcases h.vCases with l|⟨l,s,b1,c1,d1,d9⟩
     ·obtain ⟨d,a6,b5,_⟩:=mixCell
      exact p18 Q3 29 b6 cm v3 lm g0x0 u0 m l j ut h.cz wax1 o b5 n t wax0
     ·exact vd6 Q8 3 u0 x v1 y5 l s
    ·obtain ⟨l,s,b1,_⟩:=mixCell
     exact p18 Q3 30 b6 u2 cm n lm m g0x0 u4 j ut h.cz wax1 o b1 ie t wax0
    ·obtain ⟨l,s,b1,_⟩:=mixCell
     exact p18 Q3 31 b6 u4 u2 m n g0x0 cm lm j ut h.cz wax1 o b1 ie t wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,m⟩|⟨j,m,x,b6⟩|⟨j,m,x,b6⟩|⟨j,m,x,b6,c6⟩|⟨j,m,x,b6,c6⟩
     ·rcases h.cash67 with l|⟨l,s⟩
      ·exact vd1 Q6 0 j l
      ·obtain ⟨d,a6⟩:=mixCell
       exact p18 Q4 0 m cm n ie u7 g0x0 lm s v1 u4 av h.cz u1 o a6 u0 wax0
     ·obtain ⟨l,s⟩:=mixCell
      exact p18 Q4 1 b6 n u0 m u4 g0x0 cm u2 j ut h.cz u1 o s v1 t wax0
     ·rcases h.vCases with l|⟨l,s,b1,c1,d1,d9⟩
      ·obtain ⟨d,a6⟩:=mixCell
       exact p18 Q4 2 b6 cm v3 lm g0x0 u0 m l j ut h.cz u1 o a6 n t wax0
      ·exact vd6 Q8 3 u0 x v1 y5 l s
     ·obtain ⟨l,s⟩:=mixCell
      exact p18 Q4 3 b6 u2 u4 n lm g0x0 m cm j ut h.cz u1 o s ie t wax0
     ·obtain ⟨l,s⟩:=mixCell
      exact p18 Q4 4 b6 u2 cm m u4 g0x0 n lm j ut h.cz u1 o s ie t wax0
    ·rcases h.mains60 high with ⟨j,m⟩|⟨j,m,x,b6⟩|⟨j,m,x,b6⟩|⟨j,m,x,b6,c6⟩|⟨j,m,x,b6,c6⟩
     ·rcases h.cash67 with l|⟨l,s⟩
      ·exact vd1 Q6 0 j l
      ·obtain ⟨d,a6⟩:=mixCell
       exact p18 Q4 5 m cm u4 ie n g0x0 u7 s v1 lm av h.cz u1 o a6 u0 ge8
     ·obtain ⟨l,s⟩:=mixCell
      exact p18 Q4 6 b6 n u2 m u4 g0x0 cm u0 v1 j ut h.cz u1 o s t ge8
     ·rcases h.vCases with l|⟨l,s,b1,c1,d1,d9⟩
      ·obtain ⟨d,a6⟩:=mixCell
       exact p18 Q4 7 b6 u0 cm v3 g0x0 lm m l j ut h.cz u1 o a6 n t ge8
      ·exact vd6 Q8 4 v1 x u0 y5 l s
     ·obtain ⟨l,s⟩:=mixCell
      exact p18 Q4 8 b6 lm u4 n m g0x0 u2 cm j ut h.cz u1 o s ie t ge8
     ·obtain ⟨l,s⟩:=mixCell
      exact p18 Q4 9 b6 u2 cm m u4 g0x0 n lm j ut h.cz u1 o s ie t ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with j|⟨j,m⟩|j;exact p18 Q4 10 av n u4 g0x1 u2 j h.b0 u0 h.so u8 u7 un h.cz u1 o y2 t g0x0;exact p18 Q4 11 h.so u0 av g0x1 n u4 h.b0 u8 g0x0 u2 u7 un h.cz m o y2 t j;rcases h.mains60 high with ⟨l,s⟩|⟨l,s,b1,c1⟩|⟨l,s,b1,c1⟩|⟨l,s,b1,c1,d1⟩|⟨l,s,b1,c1,d1⟩;exact p18 Q4 12 s g0x1 u0 h.pay.floor u4 lm v1 ie g0x0 u7 av h.cz u1 o y2 n j;rcases splitGap53 h.q.hp (by decide) (85) with d|d;rcases step53 r (170) with a5|a5;exact vd7 Qe 0 u2 v8 a5 lm s g0x0 n v3;exact p18 Q4 13 c1 n a5 g0x1 ie g0x0 b1 v1 l ut h.cz u1 o y2 d t j;exact p18 Q4 14 c1 s u0 g0x1 d b1 g0x0 n l ut h.cz u1 o y2 ie t j;rcases h.vCases with d|⟨d,a6,b5,b2,d4,e1⟩;exact p18 Q4 15 c1 g0x1 g0x0 v3 lm u0 s d l ut h.cz u1 o y2 n t j;exact vd6 Q8 5 d b1 u0 y5 v1 a6;exact p18 Q4 16 c1 lm u2 n s g0x0 g0x1 ie u4 l ut h.cz u1 o y2 t j;exact p18 Q4 17 c1 g0x1 u4 s ie n g0x0 u2 lm l ut h.cz u1 o y2 t j
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with j|⟨j,m,x⟩|j;exact p18 Q4 18 av g0x1 u4 j u2 n h.b0 u0 h.so u8 u7 un h.cz u1 o y2 t g0x0;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p18 Q4 19 u8 g0x1 u0 av v3 n u4 h.b0 ie g0x0 l h.so h.cz m x y2 t j;exact p18 Q4 20 l g0x1 u0 av u4 n v1 h.b0 u7 h.so un u8 h.cz m x y2 u2 g0x0;exact p18 Q4 21 j g0x0 u0 lm ie n h.pay.floor u4 cm v1 av u7 h.cz u1 o y2 t
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q4 22 av n u4 u0 g0x1 lm h.b0 ie h.so u8 u7 un h.cz u1 o y2 t g0x0

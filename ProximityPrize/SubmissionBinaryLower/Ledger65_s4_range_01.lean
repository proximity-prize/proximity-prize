import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG128Jet73psiex165a0n0C1
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
def w0:Int:=7700053156653
def w1:Int:=65793279985422
def w2:Int:=1686254028921
def w3:Int:=4648670631473
def w4:Int:=1110467012072
def w5:Int:=5794120758855
def w6:Int:=10313938528256
def w7:Int:=5058762086763
def w8:Int:=23100159469959
def w9:Int:=197379839956266
def wa:Int:=13946011894419
def wb:Int:=3331401036216
def wc:Int:=3609249695744
def wd:Int:=17382362276565
def we:Int:=5352353241984
def wf:Int:=30941815584768
def wg:Int:=51838359379840
def wh:Int:=10827749087232
def wi:Int:=1804624847872
def wj:Int:=46486006137856
def wk:Int:=16057059725952
def wl:Int:=92972012275712
def wm:Int:=-31824497510564
def wn:Int:=103676718759680
def wo:Int:=18046248478720
def wp:Int:=139458018413568
def wq:Int:=155515078139520
def wr:Int:=21817354704640
def ws:Int:=137300601292800
def wt:Int:=427619903870720
def wu:Int:=202752665406720
def wv:Int:=31491724844800
def ww:Int:=-95473492531692
def wx:Int:=67584221802240
def wy:Int:=45766867097600
def wz:Int:=3163915519520
def wA:Int:=498383162745600
def wB:Int:=65452064113920
def wC:Int:=31824497510564
def wD:Int:=93942727000320
def wE:Int:=2271161385248
def wF:Int:=80994576655872
def wG:Int:=245693070751744
def wH:Int:=902312423936
def wI:Int:=243386312857600
def wJ:Int:=31314242333440
def wK:Int:=21000303805184
def wL:Int:=43004291616000
def wM:Int:=1134245791641600
def wN:Int:=775560777695836
def wO:Int:=773163230188800
def wP:Int:=130035223957760
def wQ:Int:=54138745436160
def wR:Int:=25157331248128
def wS:Int:=1338088310496
def wT:Int:=174937303656192
def wU:Int:=139307011207936
def wV:Int:=143995488071424
def wW:Int:=58312434552064
def wX:Int:=47998496023808
def wY:Int:=162273600678772
def wZ:Int:=15176286260289
def w00:Int:=247735509285888
def w01:Int:=177170576313984
def w02:Int:=197619445760000
def w03:Int:=13623896352000
def w04:Int:=390105671873280
def w05:Int:=22290180619520
def w06:Int:=36092496957440
def w07:Int:=50052405173760
def w08:Int:=180462484787200
def w09:Int:=451156211968
def w0a:Int:=27069372718080
def w0b:Int:=52230652434688
def w0c:Int:=20609535849472
def w0d:Int:=72516269965172
def w0e:Int:=12824119430784
def w0f:Int:=29796962548960
def w0g:Int:=31705513420768
def w0h:Int:=188657842822272
def w0i:Int:=142890975724672
def w0j:Int:=8961602937728
def w0k:Int:=243209116871424
def w0l:Int:=81069705623808
def w0m:Int:=83678762587717
def w0n:Int:=15377968244188
def w0o:Int:=149612237967852
def w0p:Int:=78363533059584
def w0q:Int:=14608479216128
def w0r:Int:=15579193940736
def w0s:Int:=-202023034739372
def w0t:Int:=13802316337920
def w0u:Int:=109656147333632
def w0v:Int:=94632766412800
def w0w:Int:=412395852492800
def w0x:Int:=191671531462213
def w0y:Int:=-31701454907300
def w0z:Int:=4014264931488
def w0A:Int:=251036287763151
def w0B:Int:=7515488539504
def w0C:Int:=-80994576655872
def w0D:Int:=85753512884224
def w0E:Int:=184535618930256
def w0F:Int:=150011717691904
def w0G:Int:=62562288327680
def w0H:Int:=9297341262946
def w0I:Int:=-55112996127376
def w0J:Int:=151750343751424
def w0K:Int:=48175859902720
def w0L:Int:=320737653330688
def w0M:Int:=94475174534400
def w0N:Int:=30567850321393
def w0O:Int:=188596321520640
def w0P:Int:=97713833226240
def w0Q:Int:=202220217872640
def w0R:Int:=94832014506240
def w0S:Int:=124961625930240
def w0T:Int:=40514849084160
def w0U:Int:=148081472436480
def w0V:Int:=52776632015360
def w0W:Int:=33040529771776
def w0X:Int:=21098215664384
def w0Y:Int:=28970603794275
def w0Z:Int:=328966399927110
def w10:Int:=38500265783265
def w11:Int:=8431270144605
def w12:Int:=23243353157365
def w13:Int:=5552335060360
def w14:Int:=2678262402816
def w15:Int:=70858002006528
def w16:Int:=67495480546560
def w17:Int:=9084645540992
def w18:Int:=90295835654720
def w19:Int:=26832416878080
def w1a:Int:=-17382362276565
def w1b:Int:=60745932491904
def w1c:Int:=39863603183360
def w1d:Int:=57850230042880
def w1e:Int:=51569692641280
def w1f:Int:=232430030689280
def w1g:Int:=270832060792832
def w1h:Int:=301773876377600
def w1i:Int:=73266994811648
def w1j:Int:=137253723349248
def w1k:Int:=157632799973376
def w1l:Int:=91533233168500
def w1m:Int:=16723450011532
def w1n:Int:=291439130157056
def w1o:Int:=82144263188480
def w1p:Int:=35630292448256
def w1q:Int:=-242983729967616
def w1r:Int:=46133904732564
def w1s:Int:=92400637879836
def w1t:Int:=6813484155744
def w1u:Int:=527777019415936
def w1v:Int:=333187633545152
def w1w:Int:=383876640083040
def w1x:Int:=484852120384092
def w1y:Int:=197062682085824
def w1z:Int:=76668867343232
def w1A:Int:=28060458646656
def w1B:Int:=95104364721900
def w1C:Int:=98543499112960
def w1D:Int:=26950574351360
def w1E:Int:=72599283975680
def w1F:Int:=58324141722880
def w1G:Int:=29251280854400
def w1H:Int:=60743005699200
def w1I:Int:=36506787018240
def w1J:Int:=4422352126720
def w1K:Int:=-4779192098560
def w1L:Int:=-5794120758855
def w1M:Int:=17677622442777
def w1N:Int:=27892023788838
def w1O:Int:=158525620975304
def w1P:Int:=161932304678716
def w1Q:Int:=130990489093948
def w1R:Int:=21246998901744
def w1S:Int:=100292014275508
def w1T:Int:=251093801216016
def w1U:Int:=41538995855280
def w1V:Int:=48325995991328
def w1W:Int:=38012057463072
def w1X:Int:=46570267917184
def w1Y:Int:=50082328892288
def w1Z:Int:=66743617033940
abbrev C0:List FQ.C:=[⟨[r24,r1o],[1,1]⟩,⟨[r1o,r24],[1,1]⟩]
theorem Q5:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:List FQ.C:=[⟨[reR,reS,rb8],[1,1,4]⟩,⟨[r5X,re9,r8e],[1,1,4]⟩,⟨[r5X,r8e,rea],[1,4,1]⟩,⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[rq1,rq2,ra],[1,1,2]⟩,⟨[r1o,rq3,rq4],[2,1,1]⟩,⟨[ruN,ruO,rnu],[1,2,1]⟩]
theorem Q9:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:List FQ.C:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[rb9,rdB],[-1,1]⟩,⟨[r0s,r4V],[1,-1]⟩,⟨[r0s,r5Z],[1,1]⟩,⟨[r6S,r0s],[-1,1]⟩,⟨[r6S,r4V],[1,-1]⟩,⟨[r6S,r5Z],[1,1]⟩,⟨[r5S,r8J],[1,1]⟩,⟨[r0s,r8J],[1,1]⟩,⟨[r4V,r5Z],[1,1]⟩,⟨[r5S,r5Z],[1,1]⟩,⟨[r0s,r6T],[1,1]⟩,⟨[r5S,r6T],[1,1]⟩,⟨[r4V,r6T],[1,1]⟩,⟨[r0s,r6U],[1,1]⟩,⟨[r5S,r6U],[1,1]⟩,⟨[r4V,r6U],[1,1]⟩]
theorem Q1:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:List FQ.C:=[⟨[r2,rj2,rpK,rap,rkS,ruP,ruQ],[3,3,1,3,4,2,8]⟩,⟨[r8e,rq5,rU,r54,rc1,r7,rq6],[8,2,3,19,3,6,12]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem Qc:WidePrice73.allOkay73 6 C3=true:=by decide +kernel
abbrev C4:List FQ.C:=[⟨[r2m,r5e,r3,r5w,r27,r7,r5x,r2,rv0],[2,4,1,1,43,2,1,51,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdC],[2,4,1,1,1,2,51,43,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdD],[2,4,1,1,1,2,51,43,1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rdE,r7f],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rdF,r3,r6o,r6w,r6x,rbE],[14,1,6,1,2,5,2,-1,2]⟩,⟨[rkX,r4D,r48,r3,r1r,rkY,r2O,r7f,rkZ],[20,-4,24,56,4,8,8,8,-1]⟩]
theorem Q8:WidePrice73.allOkay73 8 C4=true:=by decide +kernel
abbrev C5:List FQ.C:=[⟨[r1o,r4D,rnD,r1,r1r,r3,r0d,r7f,rnE,rnF],[8,-6,2,8,4,4,8,12,10,1]⟩,⟨[r5m,rck,reg,r7q,rfX,r3,rfY,r9z,ra,rfZ],[2,-2,2,4,2,2,2,4,8,1]⟩,⟨[r9N,r2O,rf7,ra3,riI,rf8,rl0,r43,riJ,rl1],[1,42,42,15,2,25,50,20,5,-10]⟩]
theorem Qb:WidePrice73.allOkay73 9 C5=true:=by decide +kernel
abbrev C6:List FQ.C:=[⟨[r49,r0F,rx,r6,rc,r1,rl,r2,r5,r0,r7,rP,ro,rh,rF,r1b],[1,w0I,wg,wD,wg,w5,w6,w0J,wc,we,w0K,w1,w0,w2,w3,w4]⟩,⟨[r49,r0F,rx,r6,rc,r1,rl,r2,r5,r0,r7,ro,rh,rF,r0B,r1A],[1,w0I,wg,wD,wg,w5,w6,w0J,wc,we,w0K,w0,w2,w3,w4,w1]⟩,⟨[r49,r0F,rx,r6,rc,r1,rl,r2,r5,r0,r7,ro,rh,r19,r1b,r1A],[1,w0I,wg,wD,wg,w5,w6,w0J,wc,we,w0K,w0,w2,w3,w4,w1]⟩,⟨[r49,r0F,rx,r6,rc,r1,rl,r2,r5,r0,r7,ro,rh,r19,r0B,r1A],[1,w0I,wg,wD,wg,w5,w6,w0J,wc,we,w0K,w0,w2,w3,w4,w1]⟩,⟨[r49,r1A,ru,rk,r1,rl,r6,r7,r8,r0T,rM,rda,rv,rL,r19,rA,rz],[3,w9,226262478796288,w0L,wd,wf,272120683949312,134820082656512,w0M,w00,w01,wc,w8,w7,wa,wb,-77427244052972]⟩,⟨[r49,r1A,ru,rk,r1,rl,r6,r7,r8,r0T,rM,rda,rv,rL,r19,r0B,rz],[3,w9,226262478796288,w0L,wd,wf,272120683949312,134820082656512,w0M,w00,w01,wc,w8,w7,wa,wb,-77427244052972]⟩,⟨[r49,rk,r0n,r1,rl,r2,r0b,r5,ri,rM,rP,rv,r1V,r0p,r0J,r0y,r5I],[1,w02,wn,w5,w6,wG,w0p,wc,w0q,we,w1,w0,w2,w3,w0r,w4,w0N]⟩,⟨[r49,r1A,rk,r0n,r1,rl,r2,r0b,r5,ri,rM,rv,r1V,r0p,r0J,r0B,r5I],[1,w1,w02,wn,w5,w6,wG,w0p,wc,w0q,we,w0,w2,w3,w0r,w4,w0N]⟩,⟨[r49,r1A,rk,r0n,r1,rl,r2,r0b,r5,ri,rM,rv,r1V,r19,r0J,r0y,r5I],[1,w1,w02,wn,w5,w6,wG,w0p,wc,w0q,we,w0,w2,w3,w0r,w4,w0N]⟩,⟨[r49,r1A,rk,r0n,r1,rl,r2,r0b,r5,ri,rM,rv,r1V,r19,r0J,r0B,r5I],[1,w1,w02,wn,w5,w6,wG,w0p,wc,w0q,we,w0,w2,w3,w0r,w4,w0N]⟩,⟨[r49,rk,r0n,r1,rl,r2,r0b,r5,ri,rM,rP,rv,r1V,rci,r0J,rhe,r8g],[1,w02,wn,w5,w6,wG,w0p,wc,w0q,we,w1,w0,w2,w3,w0r,w4,25919179689920]⟩]
theorem Q6:WidePrice73.allOkay73 16 C6=true:=by decide +kernel
abbrev C7:List FQ.C:=[⟨[r49,rda,rn,rk,rx,rj,r1,rl,r1H,r0T,rM,rP,rv,rL,rD,rr,rA,rz],[3,wc,wA,w0L,w0M,177645509414912,wd,wf,wA,w00,w01,w9,w8,w7,wa,409421285242112,wb,w0s]⟩,⟨[r49,r1A,rn,rk,rx,rj,r1,rl,r1H,r0T,rM,rda,rv,rL,rD,rr,r0B,rz],[3,w9,wA,w0L,w0M,177645509414912,wd,wf,wA,w00,w01,wc,w8,w7,wa,409421285242112,wb,w0s]⟩,⟨[r49,rda,r2,rk,r0j,re,r1,rl,r1H,rM,r0T,rP,rv,rL,rD,r0r,rA,rz],[3,wc,907804447987712,592858337280000,1091241500025600,ws,wd,wf,wA,w01,w00,w9,w8,w7,wa,wA,wb,w0s]⟩,⟨[r49,r1A,r2,rk,r0j,re,r1,rl,r1H,rM,r0T,rda,rv,rL,rD,r0r,r0B,rz],[3,w9,907804447987712,592858337280000,1091241500025600,ws,wd,wf,wA,w01,w00,wc,w8,w7,wa,wA,wb,w0s]⟩,⟨[r49,r2x,r6,r7,r2,r1,rl,ru,r8,r0T,rM,rP,rv,rL,rD,rn,rA,rz],[1,wi,w0O,w0P,wr,w5,w6,w03,wv,wj,wg,w1,w0,w2,w3,wo,w4,wm]⟩,⟨[r49,r1A,r6,r7,r2,r1,rl,ru,r8,r0T,rM,r2x,rv,rL,rD,rn,r0B,rz],[1,w1,w0O,w0P,wr,w5,w6,w03,wv,wj,wg,wi,w0,w2,w3,wo,w4,wm]⟩,⟨[r49,r8,r6,r3,r2,r1,rl,r0T,r1v,r7,rM,rP,rv,rL,rD,rn,rA,rz],[1,wv,w0Q,w0R,wr,w5,w6,wj,wi,w0S,wg,w1,w0,w2,w3,wo,w4,wm]⟩,⟨[r49,rn,r1K,rx,r6,r2,r1,rl,r0T,r7,rM,rP,rv,rL,rD,r8,rA,rz],[1,wo,wi,13445476366080,wP,wr,w5,w6,wj,16684135057920,wg,w1,w0,w2,w3,wQ,w4,wm]⟩,⟨[r49,r00,r1p,r2P,r2,r1,rl,r0T,r6,r7,rM,rP,rv,rL,rD,r8,rA,rz],[25,18966402901248,26149218295552,215484461829120,709277463811840,144853018971375,257848463206400,1162150153446400,3538193214716160,991728607992320,1295958984496000,1644831999635550,192501328916325,42156350723025,116216765786825,1637964679422720,27761675301800,-795612437764100]⟩,⟨[r49,r1w,r6,rx,r2,r1,rl,r0T,rn,r7,rM,rP,rv,rL,rD,r8,rA,rz],[3,wH,w04,w05,wB,wd,wf,wp,w06,w07,wq,w9,w8,w7,wa,w08,wb,ww]⟩,⟨[r49,r1t,r6,r2,rn,r3,r1,rl,r0T,r7,rM,rP,rv,rL,rD,r8,rA,rz],[3,w09,426198168830720,wB,wo,w0t,wd,wf,wp,122237399088640,wq,w9,w8,w7,wa,wu,wb,ww]⟩,⟨[r49,r8,r0T,r3,r7,r1,rl,r2N,r1v,r2,rM,rP,rv,rL,rD,r6,rA,rz],[1,wv,wj,w0R,w0S,w5,w6,wo,wi,w1c,wg,w1,w0,w2,w3,w0Q,w4,wm]⟩,⟨[r49,r2N,r1K,rx,r2,r7,r1,rl,r0T,r8,rM,rP,rv,rL,rD,r6,rA,rz],[1,wo,wi,13445476366080,w1c,16684135057920,w5,w6,wj,wQ,wg,w1,w0,w2,w3,wP,w4,wm]⟩,⟨[r49,r00,r1p,r8,r2,r1,rl,r3,r7,rc,rM,rP,rv,rL,rD,r6,rA,rz],[1,wH,wH,39144464143104,w1c,w5,w6,28528967652096,w0u,wj,we,w1,w0,w2,w3,wP,w4,wm]⟩,⟨[r49,r1w,r2,rx,r7,r1,rl,r0T,r2N,r8,rM,rP,rv,rL,rD,r6,rA,rz],[3,wH,101544561071360,w05,w07,wd,wf,wp,w06,w08,wq,w9,w8,w7,wa,w04,wb,ww]⟩,⟨[r49,r1t,r2N,r2,r7,r8,r1,rl,r0T,r0S,rM,rP,rv,rL,rD,r6,rA,rz],[3,w09,31848564816640,97300628930560,w0v,195851507237760,wd,wf,wp,6901158168960,wq,w9,w8,w7,wa,w0w,wb,ww]⟩,⟨[r49,r1A,rc,rk,r6,r1,rl,r2,r0,rj,rx,r00,rv,rL,rD,rn,r0B,rz],[1,w1,wg,24009134012160,w1d,w5,w6,81918985674240,we,3060238705920,wg,wi,w0,w2,w3,wQ,w4,wm]⟩,⟨[r49,r2y,r0T,r2,rx,r6,r1,rl,r0S,r7,rM,rP,rv,rL,rD,rA,rz],[1,wi,wj,wr,w0T,w0U,w5,w6,w0a,w0V,wg,w1,w0,w2,w3,w4,wm]⟩,⟨[r49,r1A,r0T,r2,rx,r6,r1,rl,r0S,r7,rM,r2y,rv,rL,rD,r0B,rz],[1,w1,wj,wr,w0T,w0U,w5,w6,w0a,w0V,wg,wi,w0,w2,w3,w4,wm]⟩,⟨[r49,rn,r2,r8,r7,r1,rl,r1v,r6,r0T,rM,rP,rv,rL,rD,r3,rA,rz],[1,wo,wr,wv,w0S,w5,w6,wi,w0Q,wj,wg,w1,w0,w2,w3,w0R,w4,wm]⟩,⟨[r49,r1A,r2,r8,r7,r1,rl,r1v,r6,r0T,rM,rn,rv,rL,rD,r3,r0B,rz],[1,w1,wr,wv,w0S,w5,w6,wi,w0Q,wj,wg,wo,w0,w2,w3,w0R,w4,wm]⟩,⟨[r49,rn,r1K,r6,r3,r1,rl,rM,rc,r2,r7,rP,rv,rL,rD,r8,rA,rz],[1,wo,wi,wP,w0W,w5,w6,we,wj,wr,w0u,w1,w0,w2,w3,w0X,w4,wm]⟩,⟨[r49,r1A,r1K,r6,r3,r1,rl,rM,rc,r2,r7,rn,rv,rL,rD,r8,r0B,rz],[1,w1,wi,wP,w0W,w5,w6,we,wj,wr,w0u,wo,w0,w2,w3,w0X,w4,wm]⟩,⟨[r49,r02,r1p,r7,ru,r8,r1,rl,r6,r2,r0T,rM,rP,rv,rL,rD,rA,rz],[1,492170413056,1312454434816,15685431050240,w03,wx,w5,w6,129535871953920,26739058835200,wj,wg,w1,w0,w2,w3,w4,wm]⟩,⟨[r49,r1A,r1p,r7,ru,r8,r1,rl,r6,r2,r0T,rM,r02,rv,rL,rD,r0B,rz],[1,w1,1312454434816,15685431050240,w03,wx,w5,w6,129535871953920,26739058835200,wj,wg,492170413056,w0,w2,w3,w4,wm]⟩,⟨[r49,r1w,rx,r2,r8,r1,rl,r6,rn,r0T,rM,rP,rv,rL,rD,r7,rA,rz],[3,wH,w05,wB,w08,wd,wf,w04,w06,wp,wq,w9,w8,w7,wa,w07,wb,ww]⟩,⟨[r49,r1A,rx,r2,r8,r1,rl,r6,rn,r0T,rM,r1w,rv,rL,rD,r7,r0B,rz],[3,w9,w05,wB,w08,wd,wf,w04,w06,wp,wq,wH,w8,w7,wa,w07,wb,ww]⟩,⟨[r49,r1t,ru,r2,r8,r1,rl,r6,rn,r0T,rM,rP,rv,rL,rD,r7,rA,rz],[3,w09,w0t,wB,wu,wd,wf,w0w,wo,wp,wq,w9,w8,w7,wa,w0v,wb,ww]⟩,⟨[r49,r1A,ru,r2,r8,r1,rl,r6,rn,r0T,rM,r1t,rv,rL,rD,r7,r0B,rz],[3,w9,w0t,wB,wu,wd,wf,w0w,wo,wp,wq,w09,w8,w7,wa,w0v,wb,ww]⟩,⟨[r49,rn,r1K,rM,r3,r1,rl,rc,r6,r2,r8,r7,rP,rv,rL,rD,rA,rz],[1,wo,wi,we,w0W,w5,w6,wj,wP,wr,w0X,w0u,w1,w0,w2,w3,w4,wm]⟩,⟨[r49,r1A,r1K,rM,r3,r1,rl,rc,r6,r2,r8,r7,rn,rv,rL,rD,r0B,rz],[1,w1,wi,we,w0W,w5,w6,wj,wP,wr,w0X,w0u,wo,w0,w2,w3,w4,wm]⟩,⟨[r49,r09,r1p,r7,ru,r8,r1,rl,r6,r2,r0T,rM,rP,rv,rL,rD,rA,rz],[5,2706937271808,6316186967552,100574823838720,81654168119040,337921109011200,w0Y,w1e,658753194063360,109086773523200,w1f,259191796899200,w0Z,w10,w11,w12,w13,-159122487552820]⟩]
theorem Q0:WidePrice73.allOkay73 17 C7=true:=by decide +kernel
abbrev C8:List FQ.C:=[⟨[r49,r1A,r1p,r7,ru,r8,r1,rl,r6,r2,r0T,rM,r09,rv,rL,rD,r0B,rz],[5,w0Z,6316186967552,100574823838720,81654168119040,337921109011200,w0Y,w1e,658753194063360,109086773523200,w1f,259191796899200,2706937271808,w10,w11,w12,w13,-159122487552820]⟩,⟨[r49,r1w,r2,r7,rx,r8,r1,rl,r6,rn,r0T,rM,rP,rv,rL,rD,rA,rz],[3,wH,wB,w07,w05,w08,wd,wf,w04,w06,wp,wq,w9,w8,w7,wa,wb,ww]⟩,⟨[r49,r1A,r2,r7,rx,r8,r1,rl,r6,rn,r0T,rM,r1w,rv,rL,rD,r0B,rz],[3,w9,wB,w07,w05,w08,wd,wf,w04,w06,wp,wq,wH,w8,w7,wa,wb,ww]⟩,⟨[r49,r1t,r2,ru,r8,r1,rl,r6,rn,r0T,rM,rP,rv,rL,rD,r7,rA,rz],[3,w09,wB,w0t,wu,wd,wf,w0w,wo,wp,wq,w9,w8,w7,wa,w0v,wb,ww]⟩,⟨[r49,r1A,r2,ru,r8,r1,rl,r6,rn,r0T,rM,r1t,rv,rL,rD,r7,r0B,rz],[3,w9,wB,w0t,wu,wd,wf,w0w,wo,wp,wq,w09,w8,w7,wa,w0v,wb,ww]⟩,⟨[r49,r0t,rn,rk,rc,r0,r1,rl,r1H,rg,rx,rP,rv,r38,r0l,r2,r0y,r1L],[3,wc,444244417309440,372059423394560,179049757589120,wk,wd,wf,wA,47069358899200,23702907817600,w9,w8,w7,wa,329233996636160,wb,w0s]⟩,⟨[r49,r2x,r6,r7,r8,r1,rl,ru,r2,r0T,rM,rP,rv,r38,r0l,rn,r0y,r1L],[1,wi,w0O,w0P,wv,w5,w6,w03,wr,wj,wg,w1,w0,w2,w3,wo,w4,wm]⟩,⟨[r49,r00,rc,r7,r6,r1,rl,r2,rj,r0,rg,rP,rv,r38,r0l,rn,r0y,r1L],[1,wi,wn,79667584747520,w1d,w5,w6,57909851662080,w0a,we,wn,w1,w0,w2,w3,wQ,w4,wm]⟩,⟨[r49,r2y,r0T,r2,rx,r6,r1,rl,r0S,r7,rM,rP,rv,r38,r0l,r0y,r1L],[1,wi,wj,wr,w0T,w0U,w5,w6,w0a,w0V,wg,w1,w0,w2,w3,w4,wm]⟩,⟨[r49,r02,r0t,rk,r2,r1,rl,rc,rj,r0,rg,rP,rv,r38,r0l,rn,r0y,r1L],[1,1661277209152,95565092480,108217869253120,143781043274880,w5,w6,wx,13033143196480,we,wv,w1,w0,w2,w3,131468700344960,w4,-31346672048164]⟩,⟨[r49,r09,r6,rk,r2,r1,rl,rc,rj,r0,rg,rP,rv,r38,r0l,rn,r0y,r1L],[1,wi,21757733085440,64702403082240,86519757786880,w5,w6,wx,34551963550720,we,wv,w1,w0,w2,w3,126323739351040,w4,wm]⟩,⟨[r49,r0t,rn,rk,rc,r0,r1,rl,r1H,rg,rx,rP,rv,r2V,r0l,r2,r0y,r1Z],[3,wc,444244417309440,372059423394560,179049757589120,wk,wd,wf,wA,47069358899200,23702907817600,w9,w8,w7,wa,329233996636160,wb,202023034739372]⟩,⟨[r49,r2x,r6,r7,r8,r1,rl,ru,r2,r0T,rM,rP,rv,r2V,r0l,rn,r0y,r1Z],[1,wi,w0O,w0P,wv,w5,w6,w03,wr,wj,wg,w1,w0,w2,w3,wo,w4,wC]⟩,⟨[r49,r00,rc,r7,r6,r1,rl,r2,rj,r0,rg,rP,rv,r2V,r0l,rn,r0y,r1Z],[1,wi,wn,79667584747520,w1d,w5,w6,57909851662080,w0a,we,wn,w1,w0,w2,w3,wQ,w4,wC]⟩,⟨[r49,r2y,r0T,r2,rx,r6,r1,rl,r0S,r7,rM,rP,rv,r2V,r0l,r0y,r1Z],[1,wi,wj,wr,w0T,w0U,w5,w6,w0a,w0V,wg,w1,w0,w2,w3,w4,wC]⟩,⟨[r49,r02,r0t,rk,r2,r1,rl,rc,rj,r0,rg,rP,rv,r2V,r0l,rn,r0y,r1Z],[1,1661277209152,95565092480,108217869253120,143781043274880,w5,w6,wx,13033143196480,we,wv,w1,w0,w2,w3,131468700344960,w4,31346672048164]⟩,⟨[r49,r09,r6,rk,r2,r1,rl,rc,rj,r0,rg,rP,rv,r2V,r0l,rn,r0y,r1Z],[1,wi,21757733085440,64702403082240,86519757786880,w5,w6,wx,34551963550720,we,wv,w1,w0,w2,w3,126323739351040,w4,wC]⟩,⟨[r3p,r2,r8C,rf,r0b,r1,rl,r5,r2z,rM,ro,rG,r7D,r6l,rj,r0G,r1A],[1,291459937849344,wn,wI,wl,w5,w6,wc,970714724608,we,w1,w0,w2,w3,w02,w4,129043046795333]⟩,⟨[r3p,rd,r6Y,rf,r2,r1,ra,r8C,r5,ri,rM,ro,rG,r7D,r17,r3,r0G,r1A],[1,wJ,3179889951887,wR,w0b,w5,wK,134990961093120,wc,wl,we,w1,w0,w2,w3,w0c,w4,w0x]⟩,⟨[r3p,rd,rz,r2,r1,ra,rf,r8C,r5,ri,rM,ro,rG,r4P,r17,r3,r0G,r1A],[1,wJ,1878872134876,w0b,w5,wK,wR,134990961093120,wc,wl,we,w1,w0,w2,w3,w0c,w4,w0x]⟩,⟨[r3p,r5,rd,rf,r67,rnM,ra,r3,r2,ri,rM,ro,rh,r9k,r17,r1,r0G,reb],[1,wc,wJ,wR,56680570369093,78310390724027,wK,77290106218565,187221613527808,wl,we,w1,w0,w2,w3,w5,w4,3179889951887]⟩,⟨[r3p,rd,rq,r2,r2G,ra,r3,r5F,r5,r1n,rM,ro,r7t,r0X,r7P,r9l,r0Z,r62],[5,97690645280512,37577442697520,577891380709120,362581349825860,46120952639232,228834335488000,29440283193344,wo,w1f,26761766209920,w0Z,w13,w0Y,w12,w10,413084491582976,w11]⟩,⟨[r3p,rU,rhB,riG,r8A,r2G,r0X,rd,r7,r5,ra,ro,rG,r0l,r0y,rf,r07,r4l],[1,wl,we,514233165705600,306402016328320,w0d,w5,202725297568640,919683760842880,wc,192411359040384,w1,w0,w2,w3,352168883425920,w4,-40973891673924]⟩,⟨[r3p,r8A,rr,rl,r2,r2G,r3,r0X,riH,r5,rU,ro,rG,r0l,r0y,rhB,r07,r4l],[1,wn,wI,w6,wG,w0d,149443585857280,w5,wD,wc,wl,w1,w0,w2,w3,we,w4,9707432718236]⟩,⟨[r3p,rf,r5,r7,rcl,r2G,ra,r0X,r7S,rd,rU,rM,ro,rG,r19,r0B,r2R,r42],[3,ws,wh,614237168230400,623493448131840,217548809895516,w1g,wd,612804032656640,w1h,278916036827136,wk,w9,w8,w7,wa,wb,-46321170939692]⟩,⟨[r3p,r3,r2,r7S,rU,r2G,rl,rr,r0X,r5,rcm,rM,ro,rG,r19,r0B,r2R,r42],[1,wy,wG,wn,wl,w0d,w6,wI,w5,wc,wD,we,w1,w0,w2,w3,w4,9707432718236]⟩]
theorem Q4:WidePrice73.allOkay73 17 C8=true:=by decide +kernel
abbrev C9:List FQ.C:=[⟨[r49,r20,ru,r8,r1n,rgd,r1,rl,r6,r7T,r7,r01,rP,rv,rL,rD,rge,rA,rz],[1,wE,w0e,w0f,w0g,wz,w5,w6,w0h,wS,w0i,w0j,w1,w0,w2,w3,wz,w4,w0y]⟩,⟨[r49,r1A,ru,r8,r1n,rgd,r1,rl,r6,r7T,r7,r01,r20,rv,rL,rD,rge,r0B,rz],[1,w1,w0e,w0f,w0g,wz,w5,w6,w0h,wS,w0i,w0j,wE,w0,w2,w3,wz,w4,w0y]⟩,⟨[r49,r1A,ru,r8,r1n,rgd,r1,rl,r6,r7T,r7,r01,r20,rv,rL,r19,rge,rA,rz],[1,w1,w0e,w0f,w0g,wz,w5,w6,w0h,wS,w0i,w0j,wE,w0,w2,w3,wz,w4,w0y]⟩,⟨[r49,r1A,ru,r8,r1n,rgd,r1,rl,r6,r7T,r7,r01,r20,rv,rL,r19,rge,r0B,rz],[1,w1,w0e,w0f,w0g,wz,w5,w6,w0h,wS,w0i,w0j,wE,w0,w2,w3,wz,w4,w0y]⟩,⟨[r49,r20,ru,r8,r1n,rgd,r1,rl,r6,r7T,r7,r01,rP,rv,r38,r0l,rge,r0y,r1L],[1,wE,w0e,w0f,w0g,wz,w5,w6,w0h,wS,w0i,w0j,w1,w0,w2,w3,wz,w4,w0y]⟩,⟨[r49,r0t,ru,rge,r1n,r01,r1,rl,r7T,r6,rgd,r8,rP,rv,r38,r0l,r7,r0y,r1L],[3,wE,97522554308800,w14,54235635327840,wQ,wd,wf,w0z,561431205696320,w14,34883014400928,w9,w8,w7,wa,446842218256000,wb,-104189010262892]⟩,⟨[r49,r20,ru,r8,r1n,rgd,r1,rl,r6,r7T,r7,r01,rP,rv,r2V,r0l,rge,r0y,r1Z],[1,wE,w0e,w0f,w0g,wz,w5,w6,w0h,wS,w0i,w0j,w1,w0,w2,w3,wz,w4,31701454907300]⟩,⟨[r49,r0t,ru,rgd,r1n,r7,r1,rl,r7T,r6,r8,r01,rP,rv,r2V,r0l,rge,r0y,r1Z],[3,wE,97522554308800,w14,54235635327840,446842218256000,wd,wf,w0z,561431205696320,34883014400928,wQ,w9,w8,w7,wa,w14,wb,104189010262892]⟩,⟨[r3p,r2i,rjb,r3,rd,rX,r1,ra,r2,rp,r5,r0,r7,ro,rG,r7D,r6l,r0G,r1A],[3,17011606577856,242983729967616,ws,wT,wU,wd,wV,w0k,wn,wh,wk,w1i,w9,w8,w7,wa,wb,w0A]⟩,⟨[r3p,rd,r2i,r7,r3,r2,r1,ra,rp,rjb,r5,r0,rg,ro,rG,r7D,r17,r0G,r1A],[1,wW,10319206157425,w15,wy,w0l,w5,wX,wF,wF,wc,we,wU,w1,w0,w2,w3,w4,w0m]⟩,⟨[r3p,rd,rz,r7,r3,r2,r1,ra,rp,rjb,r5,r0,rg,ro,rG,r4P,r17,r0G,r1A],[1,wW,w0n,w15,wy,w0l,w5,wX,wF,wF,wc,we,wU,w1,w0,w2,w3,w4,w0m]⟩,⟨[r3p,r1q,r0q,rf,rj,r67,rnM,rl,rp,r0X,r2,ri,rM,ro,rG,r9k,r17,r0G,r1Z],[1,w1j,wc,w1k,w1l,w1m,w0d,w6,wc,w5,w1n,w1o,we,w1,w0,w2,w3,w4,26055510510095]⟩,⟨[r3p,r1q,r0q,rf,rp,rj,r67,rnM,rl,rM,r0X,ri,r2,ro,rG,r2Q,r17,r0G,rbc],[1,w1j,wc,w1k,wc,w1l,w1m,w0d,w6,we,w5,w1o,w1n,w1,w0,w2,w3,w4,20996748423332]⟩,⟨[r3p,r1q,r0q,rf,rp,rj,r67,rnM,rl,ri,r0X,r2,rM,ro,rG,r4P,r17,r0G,r3W],[1,w1j,wc,w1k,wc,w1l,w1m,w0d,w6,w1o,w5,w1n,we,w1,w0,w2,w3,w4,20996748423332]⟩,⟨[r3p,rd,rq,r2,r7v,r1,ra,rf,r5,ri,rM,ro,rf2,rbF,r0y,r79,r3,r0G,r1A],[1,wJ,w0B,w0b,w16,w5,wK,wR,wc,wl,we,w1,59795427389907,w2,w3,w0,w0c,w4,w0x]⟩,⟨[r3p,rd,rq,r2,r1,ra,rf,r5,ri,rM,ro,r9m,rf3,r1A,r0B,r7v,r3,r07,r9A],[1,wJ,w0B,w0b,w5,wK,wR,wc,wl,we,w1,w2,w16,w0x,w3,w16,w0c,w4,w0]⟩,⟨[r3p,rd,rq,r2,red,r1,ra,rf,r5,ri,rM,ro,r1A,r7v,r0B,r79,r3,r07,r62],[1,wJ,w0B,w0b,59795427389907,w5,wK,wR,wc,wl,we,w1,w0x,w16,w3,w0,w0c,w4,w2]⟩,⟨[r3p,r5W,r7,rM,rp,rf,rd,r1,ra,rX,r1A,r3h,r5,ro,rh,rhf,r17,r07,r1L],[3,317091431803520,707209180506112,wk,wl,ws,w1h,wd,w1g,213430004052608,377872860484559,-306402016328320,wh,w9,w8,w7,wa,wb,109552191093268]⟩,⟨[r3p,rf,r3h,r1E,rX,r6h,r1,rcj,re,r1A,r5,rp,rM,ro,rG,r0l,r0y,r07,r4l],[3,152771509085184,-163250532035712,15470907792384,54807611967616,1281440691798016,wd,398665989659520,422531786042368,91569891899343,wh,wl,wk,w9,w8,w7,wa,wb,66067204215540]⟩,⟨[r3p,r8A,r3h,r2,r3G,r2G,rl,r4l,r5,rf,r3,rM,ro,rG,r0l,r0y,rU,r07,r0X],[1,291562172760320,wD,489079383609344,wD,260401723965812,w6,-13778249031844,wc,wI,wD,we,w1,w0,w2,w3,wl,w4,w5]⟩,⟨[r3p,r4l,r9s,rd,rf,r1,ra,r3h,r1A,r5,r2,rM,ro,rG,r0l,r0y,r3,r07,rU],[1,w0n,wF,wW,10136574649344,w5,wX,w0C,w0m,wc,91206280273152,we,w1,w0,w2,w3,w1p,w4,wl]⟩,⟨[r3p,r1A,rd,r3h,r3w,ri,r1,ra,r4l,r3,r2,rel,r7,ro,rG,r0l,r0y,r5,r07],[1,w0m,wW,w0C,wF,wn,w5,wX,w0n,wy,w0l,we,93540144110336,w1,w0,w2,w3,wc,w4]⟩,⟨[r3p,ra,r3h,rd,r3,r2,r1,r7,r5,r1A,rp,r0,rg,ro,rh,rD,rA,r0G,r5s],[1,wX,w0C,wW,wy,w0l,w5,w15,wc,w0m,wF,we,wU,w1,w0,w2,w3,w4,w0n]⟩,⟨[r3p,r7,rd,rcn,rX,r3h,r1,ra,r5,r1A,rf,rp,rM,ro,rG,r19,r0B,r2R,r42],[3,707209180506112,w1h,634182863607040,530521435856128,-623493448131840,wd,w1g,wh,1012055724091599,ws,wl,wk,w9,w8,w7,wa,wb,109552191093268]⟩,⟨[r3p,r2,r3h,rd,r3w,ra,r1,rr,r1A,r5,rel,r0d,ro,rG,r19,r0B,r3,r2R,r42],[1,w0l,w0C,wW,wF,wX,w5,10136574649344,w0m,wc,we,wn,w1,w0,w2,w3,wy,w4,w0n]⟩,⟨[r3p,rf,r3h,r2,rd,r28,r5,r1,rp,ra,r1A,r0w,rM,ro,rG,r19,r0B,r2R,r42],[3,ws,w1q,380509718164224,wT,-150011717691904,wh,wd,wl,wV,w0A,-199862889620480,wk,w9,w8,w7,wa,wb,w1r]⟩,⟨[r3p,r7,rX,rj,rH,r5K,r1,rl,r0q,r9o,re,rcX,rp,ro,rh,r2Q,r1d,r07,r2a],[12,7360075159472915,451149409150099,2121734083367925,2417783547036672,234931172172081,69529449106260,123767262339072,27253936622976,wk,248393382998547,3013406895963942,361183342618880,789519359825064,w1s,20235048347052,55784047577676,13325604144864,-380417458887600]⟩,⟨[r3p,r7,r0X,r3h,rhg,rf,r6M,r2G,rl,r5K,r9o,rj6,rU,ro,rh,r2Q,r1d,r07,r2a],[1,163178221283968,w5,843547838767744,533050130022784,406564534141568,wx,658943160448628,w6,275167196763008,wc,w17,w0D,w1,w0,w2,w3,w4,-183133278494980]⟩,⟨[r3p,rj6,r2,r3,r2a,r0X,r3h,r2G,rl,rr,r9o,ref,rU,ro,rh,r2Q,r1d,r6M,r07],[1,w17,418937056147456,131397337378560,23242119077276,w5,wo,108608766922612,w6,wI,wc,292451460266240,w0D,w1,w0,w2,w3,wx,w4]⟩,⟨[r3p,r7,r6M,rhg,r0X,r5K,r2G,rl,rf,r9o,rU,r0q,ro,rh,r2Q,r1d,r3h,r07,r2a],[1,87094314878160,w0D,377475575133296,w5,189998644816208,470436765473044,w6,330480627735760,wS,w18,wE,w1,w0,w2,w3,578957537386352,w4,-126070348690624]⟩,⟨[r3p,ref,rq9,r0X,r3,r6M,rr,r2G,rl,r3h,r9o,rU,ro,rh,r2Q,r1d,r2,r07,r2a],[1,292451460266240,w17,w5,131397337378560,wx,wI,108608766922612,w6,wo,wc,w0D,w1,w0,w2,w3,418937056147456,w4,23242119077276]⟩,⟨[r3p,ref,rU,r0X,r6M,r3,r2,r2G,rl,rr,r0q,rqa,ro,rh,r2Q,r1d,r3h,r07,r2a],[1,133644473653504,wl,w5,96458219368192,145834336161536,133806330183680,79734769356660,w6,wI,wc,we,w1,w0,w2,w3,wc,w4,12414369990044]⟩]
theorem Q2:WidePrice73.allOkay73 18 C9=true:=by decide +kernel
abbrev C10:List FQ.C:=[⟨[r3p,r3h,r0X,r3w,rf,rli,r2G,rl,ruV,r9o,r5K,r0d,ro,rh,r2Q,r1d,rr,r07,r2a],[1,310497708744960,w5,133262532505696,6776936624480,198940843209152,125893030425844,w6,w17,wc,141904664257312,w0D,w1,w0,w2,w3,236609376233120,w4,-49870745989284]⟩,⟨[r3p,ruW,r3h,r0X,rli,ruX,r5K,r2G,rl,r2,rr,r0q,ro,rh,r2Q,r1d,ri,r07,r2a],[3,571147482138112,411761170047744,wd,281772824033536,wk,133644473653504,506493255376988,wf,485569590528,419128782293760,wh,w9,w8,w7,wa,311030156279040,wb,-62990245269996]⟩,⟨[r3p,r0q,r0X,r3h,rfg,r2,r2G,rl,rf,r9o,r3,r0d,ro,rh,r2Q,r1d,rqb,r07,r2a],[5,11355806926240,w0Y,44808014688640,192520359315328,1451906301275680,1222278816464452,w1e,1216931564288000,6690441552480,63039428255744,451479178273600,w0Z,w10,w11,w12,621287923736448,w13,-158507274536500]⟩,⟨[r3p,rp,r4O,rcX,rX,r3h,r1,rl,r1A,ree,re,r0,r7,ro,rh,r2Q,r1d,r07,r2a],[3,wn,1011987119573760,2161274840440320,1638469339386880,-730158938572800,wd,wf,1225386704973519,wh,1286895026892288,wk,1672399926652928,w9,w8,w7,wa,wb,-41334747095532]⟩,⟨[r3p,r13,r3h,rr,rhl,rf,r2G,rl,r1Q,r0X,r0T,rM,ro,rh,r2Q,r1d,r6M,r07,r2a],[31,197568328304512,6395320476117760,6863591103100160,283249916040960,681384595485440,15038645321155852,319732094375936,4419637193072640,179617743524505,1441066190273536,1606989140775040,2039591679548082,238701647856243,52273874896551,144108789575663,3682248908532480,34424477374232,-2402809003032284]⟩,⟨[r3p,r3h,r3,rr,r6M,r2G,rl,r0X,rhm,r2,r0T,rM,ro,rh,r2Q,r1d,r1Q,r07,r2a],[1,46971363500160,149443585857280,wI,150648082259840,166458996965492,w6,w5,wc,wG,wj,wg,w1,w0,w2,w3,46971363500160,w4,-13778249031844]⟩,⟨[r3p,r13,r3h,rH,r0w,r2,r2G,rl,rf,r0X,ri,rM,ro,rh,r2Q,r1d,r28,r07,r2a],[1,wi,44878665356800,121249055558400,-380348788749312,94416638680320,wY,w6,wy,w5,wl,we,w1,w0,w2,w3,w19,w4,wm]⟩,⟨[r3p,r29,r3h,r6M,r2,r2G,rl,r0X,r40,rr,r0T,rM,ro,rh,r2Q,r1d,r5K,r07,r2a],[9,16241623630848,1819981960853760,283425523603200,667330713209600,1649412755177748,92825446754304,52147086829695,235487260433920,2750796548769280,418374055240704,466545234418560,592139519868798,69300478409877,wZ,41838035683257,660799399054080,9994203108648,-286420477595076]⟩,⟨[r3p,r0K,r7,r0X,r3h,r5K,r0L,r2G,rl,r3,r0T,rM,ro,rh,r2Q,r1d,rf,r07,r2a],[3,wh,wL,wd,wM,wt,wu,wN,wf,wt,wp,wq,w9,w8,w7,wa,wO,wb,-149612237967852]⟩,⟨[r3p,r0K,r3,r7,r0L,r3h,r2G,rl,r0X,r5K,r0T,rM,ro,rh,r2Q,r1d,rf,r07,r2a],[3,wh,wt,wL,wu,wM,wN,wf,wd,wt,wp,wq,w9,w8,w7,wa,wO,wb,-149612237967852]⟩,⟨[r3p,r0q,r0X,r3h,rf,r2,r2G,rl,r5K,r9o,rH,r3,rp,ro,rG,r6F,r17,r0G,r3W],[3,w1t,wd,w1u,w1v,w1w,w1x,wf,w1y,w0z,w1z,w1A,w18,w9,w8,w7,wa,wb,w1B]⟩,⟨[r3p,r13,r3h,r2,r7,r5K,r3,r2G,rl,r0X,r0T,rM,ro,rG,r6F,r17,rH,r0G,r3W],[1,wi,w1C,wr,w1D,w19,w1E,wY,w6,w5,wj,wg,w1,w0,w2,w3,wx,w4,wC]⟩,⟨[r3p,r29,r2,r0X,rfg,rH,r2G,rl,rf,r0T,r5K,rM,ro,rG,r6F,r17,r3h,r0G,r3W],[1,wi,w1F,w5,w1G,w1H,wY,w6,w1I,wj,w1J,wg,w1,w0,w2,w3,w1K,w4,wC]⟩,⟨[r3p,r0K,r7,r3,r3h,r5K,r2G,rl,r0L,r0X,r0T,rM,ro,rG,r6F,r17,rf,r0G,r3W],[3,wh,wL,wt,wM,wt,wN,wf,wu,wd,wp,wq,w9,w8,w7,wa,wO,wb,w0o]⟩,⟨[r3p,r0K,r7,r0X,r0L,r3,r2G,rl,r3h,r5K,r0T,rM,ro,rG,r6F,r17,rf,r0G,r3W],[3,wh,wL,wd,wu,wt,wN,wf,wM,wt,wp,wq,w9,w8,w7,wa,wO,wb,w0o]⟩,⟨[r3p,r0q,r0X,r3,rf,r3h,r2G,rl,r2,r9o,rH,r5K,rp,ro,rG,r4P,r17,r0G,r4T],[3,w1t,wd,w1A,w1v,w1u,w1x,wf,w1w,w0z,w1z,w1y,w18,w9,w8,w7,wa,wb,w1B]⟩,⟨[r3p,r13,r3h,rH,r7,r5K,r3,r2G,rl,r0X,r2,r0T,rM,ro,rG,r4P,r17,r0G,r4T],[1,wi,w1C,wx,w1D,w19,w1E,wY,w6,w5,wr,wj,wg,w1,w0,w2,w3,w4,wC]⟩,⟨[r3p,r29,rf,r0X,rfg,r2,r2G,rl,rH,r0T,r5K,rM,ro,rG,r4P,r17,r3h,r0G,r4T],[1,wi,w1I,w5,w1G,w1F,wY,w6,w1H,wj,w1J,wg,w1,w0,w2,w3,w1K,w4,wC]⟩,⟨[r3p,r0K,r5K,r3,r3h,r0L,r2G,rl,r7,r0X,r0T,rM,ro,rG,r4P,r17,rf,r0G,r4T],[3,wh,wt,wt,wM,wu,wN,wf,wL,wd,wp,wq,w9,w8,w7,wa,wO,wb,w0o]⟩,⟨[r3p,r0K,r7,r0X,r0L,r3,r2G,rl,r3h,r5K,r0T,rM,ro,rG,r4P,r17,rf,r0G,r4T],[3,wh,wL,wd,wu,wt,wN,wf,wM,wt,wp,wq,w9,w8,w7,wa,wO,wb,w0o]⟩,⟨[r3p,rp,r3h,r1E,raM,r2,rfT,ra,r3,rd,r5,r0,r7,ro,rG,rD,rA,r07,raN],[3,wn,w1q,wU,w1a,103902105663488,w1r,283302499279360,276607612500736,w1p,wh,wk,w1i,w9,w8,w7,wa,wb,-268418650039716]⟩,⟨[r3p,rd,r2,rp,raM,r3h,r3,ra,r5,raN,r7,r0,rg,ro,rh,rD,rA,r07,rfU],[1,wW,w0l,wF,w1L,w0C,wy,wX,wc,-89472883346572,w15,we,wU,w1,w0,w2,w3,w4,w0n]⟩,⟨[r3p,r0q,raM,rH,rf,r3h,raN,rl,r5K,r9o,r2,r3,rp,ro,rG,rD,rA,r07,r5J],[3,w1t,w1a,w1z,w1v,w1u,w1x,wf,w1y,w0z,w1w,w1A,w18,w9,w8,w7,wa,wb,w1B]⟩,⟨[r3p,r13,r3,r2,raM,r5K,r3h,r7,rl,raN,r0T,rM,ro,rG,rD,rA,rH,r07,r5J],[1,wi,w1E,wr,w1L,w19,w1C,w1D,w6,wY,wj,wg,w1,w0,w2,w3,wx,w4,wC]⟩,⟨[r3p,r29,raM,raN,rfg,rH,r2,rl,rf,r0T,r5K,rM,ro,rG,rD,rA,r3h,r07,r5J],[1,wi,w1L,wY,w1G,w1H,w1F,w6,w1I,wj,w1J,wg,w1,w0,w2,w3,w1K,w4,wC]⟩,⟨[r3p,r0K,r5K,r7,r3h,r0L,raN,rl,raM,rf,r3,r0T,rM,ro,rG,rD,rA,r07,r5J],[3,wh,wt,wL,wM,wu,wN,wf,w1a,wO,wt,wp,wq,w9,w8,w7,wa,wb,w0o]⟩,⟨[r3p,r0K,raM,r3,r0L,rf,r3h,raN,rl,r7,r5K,r0T,rM,ro,rG,rD,rA,r07,r5J],[3,wh,w1a,wt,wu,wO,wM,wN,wf,wL,wt,wp,wq,w9,w8,w7,wa,wb,w0o]⟩,⟨[r3p,rp,rj8,r1E,rfV,r2,r3h,ra,r3,rd,r5,r0,r7,ro,rG,rD,rA,r07,rga],[3,wn,w5,wU,w1r,103902105663488,w1q,283302499279360,276607612500736,w1p,wh,wk,w1i,w9,w8,w7,wa,wb,-262624529280861]⟩,⟨[r3p,r5,rj8,r2,rp,r3,r3h,rH,ra,r7,rX,r0,rd,ro,rh,rD,rA,r07,rga],[3,wh,w5,366232862824928,wn,ws,-119959984014112,153779682441880,51727678606296,319314486718656,16283265254432,wk,82669494191064,w9,w8,w7,wa,wb,-16577037373853]⟩,⟨[r3p,rfW,rga,r2,r5K,r3h,rf,r0q,rl,r3,r0X,rH,rp,rM,ro,rG,rD,rA,r07],[3,62990245269996,313576816640604,130977949399296,130158266561024,308330536494592,223464392084480,wh,wf,54822224856576,wd,103430633553152,wl,wk,w9,w8,w7,wa,wb]⟩,⟨[r3p,rp,r3h,r3,r2,raa,r5K,ra,rf,rd,r5,r0,rg,ro,rG,rD,rA,r07,rnI],[3,196849825235052,33819698427768,11559305940248,491974158177480,wd,76889841220940,51727678606296,202631136573492,82669494191064,wh,wk,279519319426116,w9,w8,w7,wa,wb,4988795856143]⟩]
theorem Q3:WidePrice73.allOkay73 18 C10=true:=by decide +kernel
abbrev C11:List FQ.C:=[⟨[r3p,rq,r3,rd,rX,r9D,r1,ra,r7,r2,r5,rp,rM,ro,rf4,rbF,r0y,r7E,r0G,r1A],[3,w0E,ws,wT,w0F,w1b,wd,wV,w0G,w0k,wh,wl,wk,w9,37645773021945,w7,wa,w8,wb,w0A]⟩,⟨[r3p,rq,r3,rd,rX,r1,ra,r7,r2,r5,rp,rM,ro,r9m,rf5,r1A,r0B,r9D,r07,r9A],[3,w0E,ws,wT,w0F,wd,wV,w0G,w0k,wh,wl,wk,w9,w7,w1b,w0A,wa,w1b,wb,w8]⟩,⟨[r3p,rq,r3,rd,rX,rf6,r1,ra,r7,r2,r5,rp,rM,ro,r1A,r9D,r0B,r7E,r07,r62],[3,w0E,ws,wT,w0F,37645773021945,wd,wV,w0G,w0k,wh,wl,wk,w9,w0A,w1b,wa,w8,wb,w7]⟩,⟨[r3p,rq,rx,rd,rf,r9D,r2G,ra,r0b,r2,r5,rp,rM,ro,r7t,r0X,r7P,r7E,r8,r62],[3,84718265267612,3771438475940,124171565231056,141072039768740,w8,32747534135844,93229749646288,1714123187628,534864248727944,wh,w1s,wk,w9,wb,wd,wa,w8,246629007274484,w7]⟩]
theorem Qa:WidePrice73.allOkay73 19 C11=true:=by decide +kernel
abbrev C12:List FQ.C:=[⟨[r3p,rd,rq,r2,r7v,rf,ra,r0X,r5,ri,rM,ro,rhh,rhD,r7F,r79,rln,r3,r7G,rgb,r5n],[1,wJ,w0B,w0b,53139377196851,wR,wK,w5,wc,wl,we,w1,w3,45439324040198,w2,w0,w7,w0c,w4,w0H,15708356060276]⟩,⟨[r3p,rd,rqe,r2,r7,ra,r3,r0X,r5,rM,ro,rq,r4L,r0Z,r7g,rgb,r1n,r56,r7v,r5n],[1,wJ,w0,86866069442406,1456152987852,wK,wy,w5,wc,we,w1,w0B,w3,59792748255846,w2,w7,wj,w4,w0H,15708356060276]⟩]
theorem Qd:WidePrice73.allOkay73 20 C12=true:=by decide +kernel
abbrev C13:List FQ.C:=[⟨[r3p,rq,r3,rd,rX,r9D,r2,ra,r7,r0X,r5,rp,rM,ro,r7H,r6G,rh,r7E,rv1,rhi,rlm,r5n],[3,w0E,ws,wT,w0F,w1M,w0k,wV,w0G,wd,wh,wl,wk,w9,wa,w7,5422537027182,w1M,wZ,wb,w1N,268418650039716]⟩,⟨[r3p,r0X,rq,r7v,r3,r9U,rd,ra,r0,r7,r2,r2g,ro,rbH,r5,r8,r4Q,rbI,r0g,r56,rjc,r5n],[3,wd,w1O,wZ,ws,w8,w1P,w1Q,wk,w1R,251871541283274,w1S,w9,w7,wh,34672422366802,w8,wa,wn,wb,w1N,w1T]⟩,⟨[r3p,r0X,rq,r7v,r3,r9U,rd,ra,r0,rg,r2,r2g,ro,r4L,r5,r4Q,r8,r6G,r0g,r56,rjc,r5n],[1,w5,w1U,w0H,wy,w0,w1V,w1W,we,w1X,92434338780124,952932081376,w1,w3,wc,w0,31337510277788,w2,w1Y,w4,w7,w1Z]⟩,⟨[r3p,r0X,rq,r7v,rx,r9U,rd,ra,r0b,rM,r2,rf,ro,r4L,r5,r8,r6G,rjd,r0g,r56,r4Q,r5n],[3,wd,84718265267612,w1N,3771438475940,w8,124171565231056,93229749646288,1714123187628,wk,448727628629690,141072039768740,w9,wa,wh,160492387176230,w7,wZ,w1s,wb,w8,139525706060664]⟩,⟨[r3p,r0X,rq,r7v,r3,r9U,rd,ra,r2,r7,r0,r2g,ro,r5,r4Q,r6G,r7H,rjc,r0g,r7G,r79,r5n],[21,121676535935955,1248369036294336,54225370271820,961104209049600,302719912539759,1202870977484616,986278268391240,1659083521882512,426108371246624,112399418081664,910078634129368,1381658879693862,75794243610624,107475746017893,35411334607341,97622083260933,106234003822023,725737031317760,23319807253512,54225370271820,1965691142712924]⟩,⟨[r3p,r0X,rq,r7v,r3,r9U,rd,ra,r0,r7,r2,r2g,ro,r6G,r5,rhD,r4Q,r7H,r0g,r7G,rjd,r5n],[3,wd,w1O,17336211183401,ws,50992183258797,w1P,w1Q,wk,w1R,217199118916472,w1S,w9,w7,wh,17336211183401,w8,wa,wn,wb,wZ,w1T]⟩,⟨[r3p,r0X,rq,r7v,r3,r9U,rd,ra,r0,rg,r2,r2g,ro,rbI,r5,r4Q,rhD,r7F,r0g,r7G,rjd,r5n],[1,w5,w1U,15668755138894,wy,12758815243416,w1V,w1W,we,w1X,61096828502336,952932081376,w1,w3,wc,w0,15668755138894,w2,w1Y,w4,w0H,w1Z]⟩,⟨[r3p,rqe,r3,r79,r2g,rv2,r2,ra,r7,r0X,r5,r0g,rM,ro,rd,r7F,r4L,r9U,r98,rq,r5n],[3,5422537027182,ws,w1M,w0F,45569646231615,w0k,wV,w0G,wd,wh,wl,wk,w9,wT,w7,wa,wZ,wb,w0E,290108798148444]⟩,⟨[r3p,r0X,r8,r7v,r3,r9U,rd,ra,r0,r4Q,r2,r2g,ro,r7,r5,rbH,r7H,r0g,r98,rq,r5n],[3,wd,34672422366802,wZ,ws,50992183258797,w1P,w1Q,wk,w8,251871541283274,w1S,w9,w1R,wh,w7,wa,wn,wb,w1O,w1T]⟩,⟨[r3p,r0X,r8,r7v,r3,r9U,rd,ra,r0,r4Q,r2,r2g,ro,rg,r5,r7F,r4L,r0g,r98,rq,r5n],[1,w5,31337510277788,w0H,wy,12758815243416,w1V,w1W,we,w0,92434338780124,952932081376,w1,w1X,wc,w2,w3,w1Y,w4,w1U,w1Z]⟩]
theorem Q7:WidePrice73.allOkay73 21 C13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG128Jet73psiex165a0n0C1
end
open ProximityPrize.SubmissionBinaryLower.GPayG128Jet73psiex165a0n0C1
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
theorem G128Jet73psiex165a0n0C1:JRules72 .e .psi 128 ⟨256007009280000,245693070751744,-243386312857600,55112996127376,142506449632624,-197619445760000,-38829730872944,0,5794120758855,243386312857600,3609249695744,5352353241984,-78310390724027,65793279985422,7700053156653,0,1686254028921⟩ 4648670631473 1110467012072:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.hi
  have o:=h.q.hv.1
  have u4:=h.q.hr
  have u6:=h.limit
  have v0:=hz.hw
  have v4:=h.q.he.1
  have v6:=h.pay.pole.1
  have y0:=h.pay.pos
  have y1:=h.q.he.2
  have y4:=h.q.hv.2
  have y5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j,m,d3,d5⟩|⟨j,m⟩|⟨j,m⟩|⟨j,m⟩|⟨j,m⟩
  ·have mixZ:=pickZero73_0 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨n,b3,b6,b8⟩|⟨n,b3,b6,b8,c9⟩
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a3,l,b2,b7⟩|⟨a3,l,b2,b7,d4⟩;exact p16 Q6 0 j re erz ezr s h.bi y y0 v6 o h.cz m d5 b8 b7;exact p16 Q6 1 j re erz ezr s h.bi y y0 v6 o m d5 b8 d4 b7
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a3,l,b2,b7⟩|⟨a3,l,b2,b7,d4⟩;exact p16 Q6 2 j re erz ezr s h.bi y y0 v6 o m d5 c9 b7 b8;exact p16 Q6 3 j re erz ezr s h.bi y y0 v6 o m d5 c9 d4 b8
  ·rcases h.fix with n|⟨n,b3,b6⟩
   ·have mixZ:=pickZero73_1 (by decide) j mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a3,l⟩|⟨a3,l,b2⟩
    ·rcases h.zeros60 with ⟨a4,d⟩|⟨a4,d⟩|⟨a4,d,c0,c3⟩|⟨a4,d,c0,c3⟩|⟨a4,d,c0,c3⟩|⟨a4,d,c0,c3⟩|⟨a4,d,c0,c3⟩
     ·exact vd1 Q5 0 a4 n
     ·rcases h.vCases with a5|⟨a5,t,b9,d0,d7,d8⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,b5⟩|⟨a7,b5,c2⟩;exact p17 Q0 0 rb u6 ez re y1 s h.bi d n ut h.cz x m l a5 b5 j;exact p17 Q0 1 b5 u6 ez re y1 s h.bi d n ut rb x m l a5 c2 j
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a5
       have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,b5⟩|⟨a7,b5,c2⟩;exact p17 Q0 2 rb y ez vr y4 s h.bi d ut n h.cz x m l t b5 j;exact p17 Q0 3 b5 y ez vr y4 s h.bi d ut n rb x m l t c2 j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩|⟨a5,t,b9⟩;exact p17 Q0 4 c3 erz o y s h.bi v0 u4 n ut h.cz x m l u6 t j;exact p17 Q0 5 t erz o y s h.bi v0 u4 n ut c3 x m l u6 b9 j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩|⟨a5,t,b9⟩;rcases h.zero66 with a7|a7|a7|a7;exact vd1 Q5 0 a7 n;exact vd3 Q1 0 d a7;rcases h.zero67 with b1|b1|b1|⟨b1,b4⟩|b1|b1|b1;exact vd1 Q5 0 b1 n;exact vd3 Q1 0 d b1;exact p17 Q0 6 u4 erz v4 y s h.bi n b1 o ut h.cz x m l u6 t j;exact p17 Q0 7 u6 b4 re erz y s h.bi n o ut h.cz x m l u4 t j;exact p17 Q0 8 c3 b1 h.q.ha y s h.bi n erz o ut h.cz x m l u4 t j;exact p17 Q0 9 b1 erz re y s h.bi n u6 o ut h.cz x m l u4 t j;exact p17 Q0 10 b1 erz y u6 v4 s h.bi n o ut h.cz x m l u4 t j;rcases h.zero67 with b1|b1|b1|⟨b1,b4⟩|b1|b1|b1;exact vd1 Q5 1 n b1;exact vd3 Q1 0 d b1;exact p17 Q0 11 u4 n v4 o s h.bi a7 b1 y ut h.cz x m l erz t j;exact p17 Q0 12 a7 b4 re y o s h.bi n u4 ut h.cz x m l erz t j;exact p17 Q0 13 c3 b1 u4 y s h.bi v4 o ezr ut h.cz x m l erz t j;exact p17 Q0 14 b1 y re o s h.bi n a7 u4 ut h.cz x m l erz t j;exact p17 Q0 15 b1 a7 y o u4 s h.bi n c0 ut h.cz x m l erz t j;exact p17 Q0 16 t ezr ez erz s h.bi y v6 y1 re c3 x m l u6 b9 j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩|⟨a5,t,b9⟩;exact p17 Q0 17 c3 n y re erz s h.bi c0 o ut h.cz x m l t j;exact p17 Q0 18 t n y re erz s h.bi c0 o ut c3 x m l b9 j
     ·rcases h.noGPay with a5|⟨a5,t⟩|a5
      ·exact vd8 Q8 0 h.so v0 v4 a5 y4 h.b0 az o j
      ·exact vd1 Q5 0 a5 n
      ·rcases h.zero67 with a7|a7|a7|⟨a7,b5⟩|a7|a7|a7
       ·exact vd1 Q5 0 a7 n
       ·exact vd3 Q1 1 a7 d
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨b1,b4⟩|⟨b1,b4,c1⟩;exact p17 Q0 19 u6 y u4 o s h.bi a7 erz n ut h.cz x m l v4 b4 j;exact p17 Q0 20 b4 y u4 o s h.bi a7 erz n ut u6 x m l v4 c1 j
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨b1,b4⟩|⟨b1,b4,c1⟩;exact p17 Q0 21 u6 b5 erz v4 s h.bi ut ezr y o h.cz x m l u4 b4 j;exact p17 Q0 22 b4 b5 erz v4 s h.bi ut ezr y o u6 x m l u4 c1 j
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨b1,b4⟩|⟨b1,b4,c1⟩;exact p17 Q0 23 c3 a7 o v0 u4 s h.bi erz y n ut h.cz x m l b4 j;exact p17 Q0 24 b4 a7 o v0 u4 s h.bi erz y n ut c3 x m l c1 j
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨b1,b4⟩|⟨b1,b4,c1⟩;exact p17 Q0 25 a7 re y u4 s h.bi erz u6 n ut h.cz x m l o b4 j;exact p17 Q0 26 b4 re y u4 s h.bi erz u6 n ut a7 x m l o c1 j
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨b1,b4⟩|⟨b1,b4,c1⟩;exact p17 Q0 27 a7 v0 y u4 s h.bi erz u6 n ut h.cz x m l o b4 j;exact p17 Q0 28 b4 v0 y u4 s h.bi erz u6 n ut a7 x m l o c1 j
     ·rcases h.noGPay with a5|⟨a5,t⟩|a5
      ·exact vd8 Q8 0 h.so v0 v4 a5 y4 h.b0 az o j
      ·exact vd1 Q5 0 a5 n
      ·rcases h.zero67 with a7|a7|a7|⟨a7,b5⟩|a7|a7|a7
       ·exact vd1 Q5 0 a7 n
       ·exact vd3 Q1 1 a7 d
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨b1,b4⟩|⟨b1,b4,c1⟩;exact p17 Q0 19 u6 y u4 o s h.bi a7 erz n ut h.cz x m l v4 b4 j;exact p17 Q0 20 b4 y u4 o s h.bi a7 erz n ut u6 x m l v4 c1 j
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨b1,b4⟩|⟨b1,b4,c1⟩;exact p17 Q0 29 u6 b5 ut v4 s h.bi ezr erz y u4 o h.cz x m l b4 j;exact p17 Q0 30 b4 b5 ut v4 s h.bi ezr erz y u4 o u6 x m l c1 j
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨b1,b4⟩|⟨b1,b4,c1⟩;exact p17 Q0 31 c3 a7 o v0 u4 s h.bi erz y n ut h.cz x m l b4 j;exact p17 Q4 0 b4 a7 o v0 u4 s h.bi erz y n ut c3 x m l c1 j
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨b1,b4⟩|⟨b1,b4,c1⟩;exact p17 Q4 1 a7 y o re u4 s h.bi erz u6 n ut h.cz x m l b4 j;exact p17 Q4 2 b4 y o re u4 s h.bi erz u6 n ut a7 x m l c1 j
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨b1,b4⟩|⟨b1,b4,c1⟩;exact p17 Q4 3 a7 y v0 u4 s h.bi erz u6 n ut h.cz x m l o b4 j;exact p17 Q4 4 b4 y v0 u4 s h.bi erz u6 n ut a7 x m l o c1 j
    ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨a4,d⟩|⟨a4,d,c0⟩;exact p16 Q6 4 l v0 ez s h.bi erz o u4 n ut rb x m b2 d j;exact p16 Q6 5 l v0 ez s h.bi erz o u4 n ut rb x m b2 c0 j
   ·rcases h.cash67 with a3|⟨a3,l⟩
    ·exact vd1 Q5 0 n a3
    ·have mixZ:=pickZero73_1 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a4,d⟩|⟨a4,d,c0⟩
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩|⟨a5,t,b9⟩;exact p18 Q2 0 y5 v0 u4 ur h.oddLimit s h.bi erz l o av h.cz x m d yn t j;exact p18 Q2 1 t v0 u4 ur h.oddLimit s h.bi erz l o av y5 x m d yn b9 j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩|⟨a5,t,b9⟩;exact p18 Q2 2 d v0 u4 ur h.oddLimit s h.bi erz l o av y5 x m c0 yn t j;exact p18 Q2 3 d v0 u4 ur h.oddLimit s h.bi erz l o av y5 x m c0 yn b9 j
  ·rcases h.noGPay with n|⟨n,b3⟩|n
   ·exact vd8 Q8 1 h.so v0 v4 az n h.b0 o y4 j
   ·rcases h.cash67 with a3|⟨a3,l⟩
    ·exact vd1 Q5 0 n a3
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a4,d⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩
      ·exact p18 Q2 4 y5 v0 u4 ur h.oddLimit s h.bi erz l o av h.cz x m d yn t j
   ·rcases h.zeros60 with ⟨a3,l⟩|⟨a3,l⟩|⟨a3,l,b2,b7⟩|⟨a3,l,b2,b7⟩|⟨a3,l,b2,b7⟩|⟨a3,l,b2,b7⟩|⟨a3,l,b2,b7⟩
    ·rcases h.cash67 with a4|⟨a4,d⟩
     ·exact vd1 Q5 0 a3 a4
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,t⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,b5⟩
       ·exact p18 Q2 5 n v0 yn ur av s h.bi d erz h.oddLimit u4 h.cz x m t o b5 j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a4,d⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩
      ·exact p17 Q4 5 n u6 ez ezr v6 s h.bi l un re h.cz x m d y t j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a4,d⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩
      ·exact p17 Q4 6 b7 erz o u4 s h.bi v0 y a3 ut h.cz x m d u6 t j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a4,d⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩
      ·exact p17 Q4 7 b7 ezr o erz s h.bi y y1 v6 un h.cz x m d u6 t j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a4,d⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩
      ·exact p17 Q4 8 b7 a3 y re erz s h.bi b2 o ut h.cz x m d t j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a4,d⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩
      ·exact p17 Q4 9 b7 n ez y s h.bi ezr y1 v6 un h.cz x m d u6 t j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a4,d⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩
      ·exact p17 Q4 10 b7 erz ez y s h.bi ezr y1 v6 un h.cz x m d u6 t j
  ·rcases h.noGPay with n|⟨n,b3⟩|n
   ·exact vd8 Q8 2 h.so v0 v4 az n h.b0 o y4 j
   ·rcases h.cash67 with a3|⟨a3,l⟩
    ·exact vd1 Q5 0 n a3
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a4,d⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩
      ·exact p18 Q2 6 y5 v0 u4 ur h.oddLimit s h.bi erz l o av h.cz x m d yn t j
   ·rcases h.zeros60 with ⟨a3,l⟩|⟨a3,l⟩|⟨a3,l,b2,b7⟩|⟨a3,l,b2,b7⟩|⟨a3,l,b2,b7⟩|⟨a3,l,b2,b7⟩|⟨a3,l,b2,b7⟩
    ·rcases h.cash67 with a4|⟨a4,d⟩
     ·exact vd1 Q5 0 a3 a4
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,t⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,b5⟩
       ·exact p18 Q2 7 n v0 h.oddLimit ur o s h.bi d erz u4 av h.cz x m t yn b5 j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a4,d⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩
      ·exact p17 Q4 11 n u6 ez ezr v6 s h.bi l un re h.cz x m d y t j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a4,d⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩
      ·exact p17 Q4 12 b7 erz o u4 s h.bi v0 y a3 ut h.cz x m d u6 t j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a4,d⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩
      ·exact p17 Q4 13 b7 ezr o erz s h.bi y y1 v6 un h.cz x m d u6 t j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a4,d⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩
      ·exact p17 Q4 14 b7 a3 y re erz s h.bi b2 o ut h.cz x m d t j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a4,d⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩
      ·exact p17 Q4 15 b7 n ez y s h.bi ezr y1 v6 un h.cz x m d u6 t j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a4,d⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,t⟩
      ·exact p17 Q4 16 b7 erz ez y s h.bi ezr y1 v6 un h.cz x m d u6 t j
  ·have mixZ:=pickZero73_4 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨n,b3,b6⟩|⟨n,b3,b6⟩|⟨n,b3⟩
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a3,l,b2⟩|⟨a3,l,b2⟩|⟨a3,l⟩;exact p16 Q6 6 ez kwz s h.bi y uk y0 uv ut h.cz x m b6 kz b2 j;exact p16 Q6 7 l ez kwz s h.bi y uk y0 uv ut x m b6 kz b2 j;exact vd3 Q1 2 n a3
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a3,l,b2⟩|⟨a3,l,b2⟩|⟨a3,l⟩;exact p16 Q6 8 b3 ez kwz s h.bi y uk y0 uv ut x m b6 kz b2 j;exact p16 Q6 9 b3 ez kwz s h.bi y uk y0 uv ut x m b6 kz b2 j;exact vd3 Q1 2 n a3
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a3,l,b2⟩|⟨a3,l,b2⟩|⟨a3,l⟩;exact vd3 Q1 2 a3 n;exact vd3 Q1 2 a3 n;exact p16 Q6 10 ez kwz s h.bi y uk y0 uv ut h.cz x m b3 kz l n
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y:=h.q.hi
  have o:=h.q.hL
  have d:=h.q.hc
  have u0:=h.pay.pos
  have u2:=h.q.he.1
  have u4:=h.q.he.2
  have u5:=h.pay.pole.1
  have u6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨l,x⟩|⟨l,x⟩|⟨l,x,d3⟩|⟨l,x,d3⟩|⟨l,x⟩;rcases hf with m|m;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact p17 Q4 17 y m ie uk d h.bi u0 h.q.hK ut h.cz o x n u4 jetCost hg;exact p17 Q4 18 h.so j ie y d h.b0 m u0 uv ut h.cz o x s u2 jetCost hg;exact vd3 Q1 3 l j;exact vd3 Q1 4 l j;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact p18 Q2 8 l m u2 h.so h.q.ha d h.b0 y av u0 u5 h.q.hv.1 h.cz o x n jetCost hg;exact p18 Q2 9 h.so l h.q.hv.1 u2 y d h.b0 av m u0 u5 un h.cz o x s jetCost hg;exact vd3 Q1 3 l j;exact vd3 Q1 4 l j;rcases hf with m|m;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact vd3 Q1 5 l j;exact p17 Q4 19 h.so l y d h.b0 ie m u0 uv ut h.cz o x s u2 jetCost hg;exact vd3 Q1 6 l j;exact vd3 Q1 7 l j;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact vd3 Q1 5 l j;exact p18 Q2 10 h.so l h.q.hv.1 u2 y d h.b0 av m u0 u5 un h.cz o x s jetCost hg;exact vd3 Q1 6 l j;exact vd3 Q1 7 l j;rcases id hp with m|⟨m,t⟩|m;exact vd3 Q1 8 m l;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact vd3 Q1 9 j l;exact vd3 Q1 8 n l;exact p17 Q4 20 u0 h.so ie her gr h.b0 u2 y uv ut h.cz t d3 s d jetCost l;exact vd3 Q1 10 m j;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact vd3 Q1 4 j m;exact vd3 Q1 11 n m;exact vd3 Q1 10 j m;exact p18 Q2 11 hw u6 ie u4 her gr h.bi av cm y uv ut h.cz o d3 n jetCost m;rcases costs53 mix hp with ⟨m,t⟩|⟨m,t,b6⟩|⟨m,t,b6⟩|⟨m,t⟩;exact vd3 Q1 12 m l;exact vd3 Q1 13 t l;exact vd3 Q1 14 m l;exact p18 Q2 12 hw u6 ie av u4 her gr h.bi ut cm uv y h.cz o d3 t jetCost l;rcases costs53 mix hp with ⟨m,t⟩|⟨m,t,b6⟩|⟨m,t,b6⟩|⟨m,t⟩;exact vd3 Q1 15 m l;exact vd3 Q1 16 t l;exact vd3 Q1 17 m l;exact p18 Q2 13 hw u6 ie av u4 her gr h.bi uv cm y ut h.cz o x t jetCost l
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have x:=h.pay.pos
  have o:=h.q.he.1
  have u1:=h.q.ha
  have u4:=h.q.hv.1
  have u8:=h.q.hr
  have v2:=h.pay.pole.1
  have v3:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=u8;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a9⟩:=mixCell
     obtain ⟨a7,d⟩:=jetCell
     exact p19 Qa 0 hk o h.so u1 j v3 h.b0 u4 s x av ut h.cz wax0 wax1 a9 lmu d hg
    ·rcases nearDiv53 nuq with n|⟨n,a2⟩
     ·have l:=j
      have m:=j
      obtain ⟨a7,d⟩:=mixCell
      obtain ⟨b1,b4⟩:=jetCell
      exact p18 Q2 14 h.so hk s j v3 h.b0 ie x uv ut h.cz wax0 wax1 d lmu o b4 hg
     ·have l:=j
      have m:=j
      obtain ⟨a7,d⟩:=mixCell
      obtain ⟨b1,b4⟩:=jetCell
      exact vd2 Q9 0 b1 a2 hg
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a9,b9,d0⟩:=mixCell
     obtain ⟨a7,d,c2,c6⟩:=jetCell
     exact p19 Qa 1 hk o h.so u1 v3 h.b0 u4 s x av ut h.cz wax3 wax0 hg d0 l c6 wax1
    ·rcases nearDiv53 nuq with n|⟨n,a2⟩
     ·have l:=j
      have m:=j
      obtain ⟨a7,d,c2,c6⟩:=mixCell
      obtain ⟨b1,b4,c1,d2⟩:=jetCell
      exact p18 Q2 15 h.so hk s v3 h.b0 ie x uv ut h.cz wax3 wax0 hg c6 m o d2 wax1
     ·have l:=j
      have m:=j
      obtain ⟨a7,d,c2,c6⟩:=mixCell
      obtain ⟨b1,b4,c1,d2⟩:=jetCell
      exact vd2 Q9 1 a2 b1 hg
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a9,b9,d0⟩:=mixCell
     obtain ⟨a7,d,c2,c6⟩:=jetCell
     exact p19 Qa 2 hk o h.so u1 wax0 v3 h.b0 u4 s x av ut h.cz hg j d0 lmu c6 wax3
    ·rcases nearDiv53 nuq with n|⟨n,a2⟩
     ·have l:=j
      have m:=j
      obtain ⟨a7,d,c2,c6⟩:=mixCell
      obtain ⟨b1,b4,c1,d2⟩:=jetCell
      exact p18 Q2 16 h.so hk s wax0 v3 h.b0 ie x uv ut h.cz hg j c6 lmu o d2 wax3
     ·have l:=j
      have m:=j
      obtain ⟨a7,d,c2,c6⟩:=mixCell
      obtain ⟨b1,b4,c1,d2⟩:=jetCell
      exact vd2 Q9 2 a2 hg b1
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a9,b9⟩:=mixCell
     obtain ⟨a7,d,c2⟩:=jetCell
     exact p19 Qa 3 hk re h.so ie j g0x0 h.b0 uk s x av ut h.cz c2 cm b9 lmu u8 wax2
    ·have n:=j
     have l:=j
     obtain ⟨m,a9,b9⟩:=mixCell
     obtain ⟨a7,d,c2⟩:=jetCell
     exact p17 Q4 21 h.so hk s g0x0 h.b0 o h.q.hs x ur ut h.cz c2 cm b9 wax0 rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with j|j;rcases nu2 with n|n;rcases nu with l|l;exact p21 Q7 0 hk o h.so u1 j s h.b0 u4 cm x av ut h.cz y2 y hL lmu3 l y3 n g0x0;exact p21 Q7 1 cm hk l o j h.so h.b0 v2 u4 s u1 h.cz y x u8 lmu3 y2 av y3 n g0x0;rcases nu with l|l;exact p21 Q7 2 cm hk n o j h.so h.b0 v2 un s u1 h.cz y2 x lmu3 u8 y av y3 l g0x0;exact p21 Q7 3 cm hk n re j h.so h.b0 uk ut s ie h.cz y2 x u8 y l av y3 lmu3 g0x0;rcases nearDiv53 nuq3 with n|⟨n,a2⟩;rcases nu2 with l|l;rcases nu with m|m;exact p21 Q7 4 cm hk j o l h.so h.b0 s u4 v2 u1 h.cz x lmu2 y y2 m av y3 lmu3 g0x0;exact p21 Q7 5 cm hk j o l h.so h.b0 v2 u4 s u1 h.cz y x n lmu2 y2 av y3 m g0x0;rcases nu with m|m;exact p21 Q7 6 cm hk j o m h.so h.b0 v2 un s u1 h.cz y2 x lmu n y av y3 l g0x0;exact p20 Qd 0 h.so hk s j ie h.b0 cm x uv ut h.cz y2 n y lmu3 m o y3 l g0x0;rcases nu2 with l|l;rcases nu with m|m;exact p21 Q7 7 n o lmu2 u1 l s h.b0 u4 cm x av ut h.cz h.so y y2 m y3 hk g0x0;exact p21 Q7 8 cm u8 m o l h.so h.b0 v2 lmu2 s u1 h.cz u4 x y y2 av y3 hk g0x0;rcases nu with m|m;exact p21 Q7 9 cm u8 l o m h.so h.b0 v2 lmu s u1 h.cz un x y y2 av y3 hk g0x0;exact p20 Qd 1 h.so n s u4 h.b0 o cm x ut h.cz hk y2 rv y m ur y3 l g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have o:=h.q.hv.1
  have d:=h.q.hi
  have u0:=h.q.he.1
  have u1:=h.q.hL
  have u8:=h.pay.pos
  have v3:=high.w2
  have v8:=h.q.ha
  have y0:=h.q.hc
  have y4:=h.pay.floor
  have y6:=h.q.hv.2
  have y8:=h.pay.pole.1
  have w0:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Q8 3 hw l h.b0 y6 o h.so v8 wax0 hg
   ·exact vd8 Q8 4 o v8 y6 wax0 h.b0 hw h.so l hg
   ·obtain ⟨j,s,b6⟩:=mixCell
    obtain ⟨t,n,b2⟩:=jetCell
    exact p18 Q2 17 hw o ut av ie h.so y0 h.b0 v8 hg l u8 h.cz wax1 wax2 b6 b2 wax0
   ·obtain ⟨j,s⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (57) with t|t
    ·rcases step53 k (69) with m|m
     ·exact vd8 Q8 5 m l y6 o v8 h.so h.b0 hg wax0
     ·rcases step53 i (0) with x|x
      ·exact vd9 Qb 0 x l la o v8 h.b0 w0 hg t wax0
      ·obtain ⟨a7,b5⟩:=jetCell
       exact p18 Q2 18 ie l la v8 x y0 m y6 hg u8 av ut h.cz u1 wax1 s b5 wax0
    ·rcases h.uCases with m|⟨m,a8,c0,c3,e1⟩
     ·rcases h.highCash64 high with ⟨x,a9⟩|x|⟨x,a9,b9,d0⟩|⟨x,a9,b9,d0⟩
      ·rcases h.vCases with a7|⟨a7,b5,c2,c6,d9,e3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with b1|b1
        ·exact vd2 Q9 3 x m b1
        ·rcases step53 k (70) with c4|c4
         ·obtain ⟨c8,d6⟩:=jetCell
          exact p17 Q4 22 m b1 c4 t g0x0 cm h.so o u8 h.b0 h.cz u1 wax1 s ie d6 wax0
         ·obtain ⟨c8,d6⟩:=jetCell
          exact p17 Q4 23 t a7 h.bi d g0x0 u0 cm c4 u8 m h.cz u1 wax1 s b1 d6 wax0
       ·exact vd1 Q5 1 d9 x
      ·obtain ⟨a7,b5⟩:=jetCell
       exact p18 Q2 19 t l d x g0x0 h.bi wax0 u8 ie u0 ut h.cz u1 wax1 s m b5 cm
      ·obtain ⟨a7,b5⟩:=jetCell
       exact p18 Q2 20 wax0 a9 h.so ie y0 h.b0 l hg u8 d ut h.cz u1 wax1 s u0 b5 m
      ·exact vd9 Qb 1 y6 l h.so w0 hw h.b0 b9 hg o wax0
     ·obtain ⟨x,a9⟩:=jetCell
      exact p18 Q2 21 hg h.so l c0 uv y0 h.b0 wax0 u0 d a8 o h.cz u1 wax1 s u8 a9
   ·obtain ⟨j,s,b6,b8⟩:=mixCell
    obtain ⟨t,n,b2,b7⟩:=jetCell
    exact p18 Q2 22 h.b0 l h.so u0 d y0 o u8 hg av y8 un h.cz wax1 wax3 b8 b7 wax0
   ·obtain ⟨j,s,b6⟩:=mixCell
    obtain ⟨t,n,b2⟩:=jetCell
    rcases step53 r (89) with m|m;exact p18 Q2 23 o h.so m v8 l y0 h.b0 u8 hg ie av ut h.cz u1 wax2 b6 b2 wax0;rcases h.vCases with x|⟨x,a9,b9,d0,d7,d8⟩;rcases h.uCases with a7|⟨a7,b5,c2,c6,d9⟩;rcases step53 k (83) with b1|b1;exact p17 Q4 24 ie u8 o b1 g0x0 h.b0 cm m h.so a7 ut h.cz u1 wax2 b6 b2 wax0;exact p17 Q4 25 u0 d m a7 g0x0 h.bi x cm u8 b1 ut h.cz u1 wax2 b6 b2 wax0;exact p18 Q2 24 d l h.so c2 h.b0 y0 x hg u8 b5 um h.cz u1 wax2 b6 u0 b2 wax0;exact p18 Q2 25 ie l d h.so a9 u8 y0 av h.b0 hg x ut h.cz u1 wax2 b6 b2 wax0
   ·rcases h.mains60 high with ⟨j,s⟩|⟨j,s,b6,b8⟩|⟨j,s,b6,b8⟩|⟨j,s,b6,b8,c9⟩|⟨j,s,b6,b8,c9⟩
    ·rcases h.cash67 with t|⟨t,n⟩
     ·exact vd1 Q5 0 j t
     ·obtain ⟨m,a8,c0,_⟩:=mixCell
      obtain ⟨x,a9,b9,_⟩:=jetCell
      rcases splitGap53 h.q.hp (by decide) (42) with a7|a7;exact p18 Q2 26 o v8 w0 v3 lm y0 h.bi y4 n y6 a7 av h.cz wax1 wax2 c0 b9 wax0;rcases h.vCases with b1|⟨b1,b4,c1,d2,e2,e4⟩;rcases h.uCases with c4|⟨c4,e5,e0,e6,e7⟩;rcases splitGap53 h.modT (by decide) (42) with c8|c8;rcases step53 k (106) with c5|c5;exact p18 Q2 27 o cm l c5 ie a7 g0x0 h.bi lm n c8 c4 h.cz wax1 wax2 c0 b9 wax0;exact p18 Q2 28 c8 d u0 wax0 cm l g0x0 h.bi b1 n c5 c4 h.cz wax1 wax2 c0 a7 b9;rcases step53 k (106) with c5|c5;exact p18 Q2 29 o a7 c5 cm lm g0x0 h.bi ie n c4 y4 h.cz wax1 wax2 c0 l b9 wax0;rcases step53 T (174) with c7|c7;rcases splitGap53 h.modT (by decide) (43) with d1|d1;exact p18 Q2 30 c5 d1 cm u0 a7 b1 g0x0 h.bi l n c4 h.cz wax1 wax2 c0 d b9 wax0;exact vd2 Q9 4 c7 d1 un;rcases splitGap53 h.modT (by decide) (43) with d1|d1;exact vd2 Q9 5 c4 d1 c7;exact p18 Q2 31 c5 c4 cm a7 u0 d g0x0 h.bi b1 y4 d1 h.cz wax1 wax2 c0 l b9 wax0;rcases splitGap53 h.q.hp (by decide) (43) with c8|c8;rcases step53 T (180) with c5|c5;rcases splitGap53 h.modT (by decide) (44) with c7|c7;exact p18 Q3 0 l cm e0 ie c8 g0x0 h.bi c7 n lm um h.cz wax1 wax2 c0 b1 b9 wax0;exact vd2 Q9 6 c7 c4 c5;rcases step53 r (86) with c7|c7;exact vd6 Qc 0 o ie lm e0 hg a7 c7;exact p18 Q3 1 c7 l cm c8 c5 lm g0x0 h.bi d b1 y4 h.cz wax1 wax2 c0 uv b9 wax0;exact p18 Q3 2 y4 cm l high.w5 d g0x0 h.bi ie n u0 um h.cz wax1 wax2 c0 c8 b9 wax0;exact vd1 Q5 1 e2 j
    ·obtain ⟨t,n,b2,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (42) with m|m
     ·rcases step53 p (373) with x|x
      ·exact vd9 Qb 2 b8 o y6 s x l g0x0 w0 m wax0
      ·obtain ⟨a7,b5,c2,_⟩:=jetCell
       exact p18 Q3 3 av b6 m v8 l y0 h.bi hg x y6 y8 o h.cz wax1 wax2 b2 c2 wax0
     ·rcases h.vCases with x|⟨x,a9,b9,d0,d7,d8⟩
      ·rcases step53 p (399) with a7|a7
       ·obtain ⟨b1,b4,c1,_⟩:=jetCell
        exact p18 Q3 4 b8 l x a7 ie g0x0 h.bi s cm j ut h.cz wax1 wax2 b2 m c1 wax0
       ·obtain ⟨b1,b4,c1,_⟩:=jetCell
        exact p18 Q3 5 l u0 x m g0x0 h.bi cm a7 d j ut h.cz wax1 wax2 b2 s c1 wax0
      ·obtain ⟨a7,b5,c2,_⟩:=jetCell
       exact p18 Q3 6 b8 l v3 x d g0x0 h.bi ie cm uv ut h.cz wax1 wax2 b2 a9 c2 wax0
    ·obtain ⟨t,n,b2,_⟩:=mixCell
     rcases h.vCases with m|⟨m,a8,c0,c3,e1,e8⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with x|x
      ·exact vd6 Qc 1 hg lm m w0 s v8 x
      ·obtain ⟨a7,b5,c2,_⟩:=jetCell
       exact p18 Q3 7 b8 l x d g0x0 h.bi cm s m j ut h.cz wax1 wax2 b2 lm c2 wax0
     ·exact vd6 Qc 2 d b6 v3 w0 m a8
    ·obtain ⟨t,n,b2,_⟩:=mixCell
     obtain ⟨m,a8,c0,_⟩:=jetCell
     exact p18 Q3 8 b8 o cm l lm s g0x0 h.bi u0 j ut h.cz wax1 wax2 b2 ie c0 wax0
    ·obtain ⟨t,n,b2,_⟩:=mixCell
     obtain ⟨m,a8,c0,_⟩:=jetCell
     exact p18 Q3 9 b8 u0 o s l g0x0 h.bi cm lm j ut h.cz wax1 wax2 b2 ie c0 wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,s⟩|⟨j,s,b6,b8⟩|⟨j,s,b6,b8⟩|⟨j,s,b6,b8,c9⟩|⟨j,s,b6,b8,c9⟩
     ·rcases h.cash67 with t|⟨t,n⟩
      ·exact vd1 Q5 0 j t
      ·obtain ⟨m,a8⟩:=mixCell
       obtain ⟨x,a9⟩:=jetCell
       exact p18 Q3 10 y4 cm l ie d g0x0 h.bi lm n v3 u0 av h.cz u1 y7 a8 a9 wax0
     ·obtain ⟨t,n⟩:=mixCell
      obtain ⟨m,a8⟩:=jetCell
      exact p18 Q3 11 b8 l d o lm u0 g0x0 h.bi cm j ut h.cz u1 y7 n v3 a8 wax0
     ·obtain ⟨t,n⟩:=mixCell
      obtain ⟨m,a8⟩:=jetCell
      exact p18 Q3 12 b8 d cm high.w5 v3 g0x0 h.bi ie j lm ut h.cz u1 y7 n l a8 wax0
     ·obtain ⟨t,n⟩:=mixCell
      obtain ⟨m,a8⟩:=jetCell
      exact p18 Q3 13 b8 o u0 l lm g0x0 h.bi s cm j ut h.cz u1 y7 n ie a8 wax0
     ·obtain ⟨t,n⟩:=mixCell
      obtain ⟨m,a8⟩:=jetCell
      exact p18 Q3 14 b8 o cm s u0 g0x0 h.bi l lm j ut h.cz u1 y7 n ie a8 wax0
    ·rcases h.mains60 high with ⟨j,s⟩|⟨j,s,b6,b8⟩|⟨j,s,b6,b8⟩|⟨j,s,b6,b8,c9⟩|⟨j,s,b6,b8,c9⟩
     ·rcases h.cash67 with t|⟨t,n⟩
      ·exact vd1 Q5 0 j t
      ·obtain ⟨m,a8⟩:=mixCell
       obtain ⟨x,a9⟩:=jetCell
       exact p18 Q3 15 y4 cm u0 ie l g0x0 h.bi d n v3 lm av h.cz u1 wax1 a8 a9 ge8
     ·obtain ⟨t,n⟩:=mixCell
      obtain ⟨m,a8⟩:=jetCell
      exact p18 Q3 16 b8 l v3 o lm u0 g0x0 h.bi cm d j ut h.cz u1 wax1 n a8 ge8
     ·obtain ⟨t,n⟩:=mixCell
      obtain ⟨m,a8⟩:=jetCell
      exact p18 Q3 17 b8 ie cm high.w5 d g0x0 h.bi v3 j lm ut h.cz u1 wax1 n l a8 ge8
     ·obtain ⟨t,n⟩:=mixCell
      obtain ⟨m,a8⟩:=jetCell
      exact p18 Q3 18 b8 lm u0 l s g0x0 h.bi o cm j ut h.cz u1 wax1 n ie a8 ge8
     ·obtain ⟨t,n⟩:=mixCell
      obtain ⟨m,a8⟩:=jetCell
      exact p18 Q3 19 b8 o cm s u0 g0x0 h.bi l lm j ut h.cz u1 wax1 n ie a8 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with j|⟨j,s⟩|j;exact p18 Q3 20 av l la g0x1 d j h.b0 u0 h.so u8 y8 o h.cz u1 y y2 y3 g0x0;exact p18 Q3 21 h.so d av g0x1 l u0 h.b0 u8 g0x0 o y8 un h.cz s y y2 y3 j;rcases h.mains60 high with ⟨t,n⟩|⟨t,n,b2,b7⟩|⟨t,n,b2,b7⟩|⟨t,n,b2,b7,d4⟩|⟨t,n,b2,b7,d4⟩;rcases h.cash67 with m|⟨m,a8⟩;exact vd1 Q5 0 t m;exact p18 Q3 22 y4 g0x1 v3 ie l g0x0 h.bi lm a8 d u0 av h.cz u1 y y2 y3 j;exact p18 Q3 23 b7 u0 d g0x1 lm l o h.bi g0x0 t ut h.cz u1 y y2 v3 y3 j;exact p18 Q3 24 b7 g0x1 g0x0 high.w5 v3 d h.bi ie t lm ut h.cz u1 y y2 l y3 j;exact p18 Q3 25 b7 lm o l n g0x0 h.bi g0x1 ie u0 t ut h.cz u1 y y2 y3 j;exact p18 Q3 26 b7 g0x1 u0 n ie l g0x0 h.bi o lm t ut h.cz u1 y y2 y3 j
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with j|⟨j,s,b6⟩|j;exact p18 Q3 27 av g0x1 la j d l h.b0 u0 h.so u8 y8 o h.cz u1 y y2 y3 g0x0;exact p18 Q3 28 u8 g0x1 d av u0 l v3 h.b0 o v8 y8 h.so h.cz s y y2 y3 g0x0;exact p18 Q3 29 j g0x0 d lm l ie y4 h.bi u0 cm v3 av ut h.cz u1 y y2 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q3 30 av l u0 d g0x1 lm h.b0 ie h.so u8 y8 un h.cz u1 y y2 y3 g0x0

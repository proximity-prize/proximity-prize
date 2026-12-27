import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG1024Psi73psiex1207a0n0R
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
def w0:Int:=254223379962
def w1:Int:=61391894508
def w2:Int:=118147406092
def w3:Int:=86035009661
def w4:Int:=2961979596800
def w5:Int:=118479183872
def w6:Int:=6485400059548
def w7:Int:=731227157504
def w8:Int:=762670139886
def w9:Int:=184175683524
def wa:Int:=354442218276
def wb:Int:=258105028983
def wc:Int:=2059886301184
def wd:Int:=8885938790400
def we:Int:=19456200178644
def wf:Int:=1761170308096
def wg:Int:=59239591936
def wh:Int:=988274087936
def wi:Int:=-1031278395696
def wj:Int:=592395919360
def wk:Int:=3522340616192
def wl:Int:=1029943150592
def wm:Int:=2964822263808
def wn:Int:=355437551616
def wo:Int:=3089829451776
def wp:Int:=6487162880000
def wq:Int:=719544311808
def wr:Int:=5283510924288
def ws:Int:=3862955013932
def wt:Int:=2622445045616
def wu:Int:=2193681472512
def wv:Int:=9451985143808
def ww:Int:=16003217823744
def wx:Int:=1152756938752
def wy:Int:=7012646332416
def wz:Int:=1976548175872
def wA:Int:=29619795968
def wB:Int:=-3093835187088
def wC:Int:=28355955431424
def wD:Int:=2255307352064
def wE:Int:=4984794931200
def wF:Int:=1777187758080
def wG:Int:=4510614704128
def wH:Int:=221018270528
def wI:Int:=22983829256192
def wJ:Int:=10518639738880
def wK:Int:=3458270816256
def wL:Int:=1168774388736
def wM:Int:=4149614102528
def wN:Int:=2158632935424
def wO:Int:=888593879040
def wP:Int:=2450728402944
def wQ:Int:=552527050572
def wR:Int:=2115569307648
def wS:Int:=10159227105280
def wT:Int:=37233366220800
def wU:Int:=14156274931712
def wV:Int:=6252767672956
def wW:Int:=26084161794048
def wX:Int:=-1755529905344
def wY:Int:=1462454315008
def wZ:Int:=307503976448
def w00:Int:=6179658903552
def w01:Int:=7642113218560
def w02:Int:=904935962624
def w03:Int:=2123956101120
def w04:Int:=6519197779968
def w05:Int:=32427000297740
def w06:Int:=1271116899810
def w07:Int:=306959472540
def w08:Int:=590737030460
def w09:Int:=430175048305
def w0a:Int:=14809897984000
def w0b:Int:=6398784362640
def w0c:Int:=17611703080960
def w0d:Int:=10968407362560
def w0e:Int:=3813350699430
def w0f:Int:=920878417620
def w0g:Int:=1772211091380
def w0h:Int:=1290525144915
def w0i:Int:=44429693952000
def w0j:Int:=11392130543616
def w0k:Int:=13531844112384
def w0l:Int:=1940145399808
def w0m:Int:=998732560140
def w0n:Int:=2994014496768
def w0o:Int:=3864072892416
def w0p:Int:=1311940231168
def w0q:Int:=12448842307584
def w0r:Int:=1184791838720
def w0s:Int:=14809897984
def w0t:Int:=576378469376
def w0u:Int:=4036434477056
def w0v:Int:=7989530828800
def w0w:Int:=97307443200000
def w0x:Int:=97281000893220
def w0y:Int:=34176391630848
def w0z:Int:=11192562374656
def w0A:Int:=41854388990064
def w0B:Int:=13951462996688
def w0C:Int:=4871022945168
def w0D:Int:=10148883084288
def w0E:Int:=4435745054720
def w0F:Int:=5484578084864
def w0G:Int:=5072230422528
def w0H:Int:=8236119849984
def w0I:Int:=6286744986624
def w0J:Int:=2602036470784
def w0K:Int:=1676046991360
def w0L:Int:=1560581444608
def w0M:Int:=-1623674315056
def w0N:Int:=1048833030144
def w0O:Int:=3185934151680
def w0P:Int:=2536115211264
def w0Q:Int:=6533411115008
def w0R:Int:=-6502243723664
def w0S:Int:=6190964920320
def w0T:Int:=3207607173120
def w0U:Int:=2369583677440
def w0V:Int:=1088687138816
def w0W:Int:=5923959193600
def w0X:Int:=3106466406400
def w0Y:Int:=13537529446400
def w0Z:Int:=1448954898432
def w10:Int:=4742010021888
def w11:Int:=1494489214976
def w12:Int:=5929644527616
def w13:Int:=32435814400000
def w14:Int:=3656135787520
def w15:Int:=2531580190224
def w16:Int:=4386572470272
def w17:Int:=6166602895360
def w18:Int:=9486862710784
def w19:Int:=3048423880704
def w1a:Int:=10443365390336
def w1b:Int:=1704448749568
def w1c:Int:=1066312654848
def w1d:Int:=5229773240320
def w1e:Int:=19013814876160
def w1f:Int:=10578392516608
def w1g:Int:=26660659038208
def w1h:Int:=18758303018868
def w1i:Int:=26392243607552
def w1j:Int:=58368600535932
def w1k:Int:=80083767148544
def w1l:Int:=26657816371200
def w1m:Int:=2288010419658
def w1n:Int:=1063326654828
def w1o:Int:=5348619276288
def w1p:Int:=14045233001472
def w1q:Int:=1075189012268
def w1r:Int:=5410211047280
def w1s:Int:=30378962282688
def w1t:Int:=1471554576438
abbrev C0:List FQ.C:=[⟨[r24,r1o],[1,1]⟩,⟨[r1o,r24],[1,1]⟩]
theorem Q7:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:List FQ.C:=[⟨[r24,r4w,rbm],[1,1,1]⟩,⟨[rxK,rxL,r4w],[1,1,1]⟩,⟨[r75,rxM,rxN],[1,1,1]⟩,⟨[rbm,r24,rfu],[1,1,1]⟩]
theorem Q9:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:List FQ.C:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[rm3,rhQ],[-1,1]⟩,⟨[r0s,r9e],[1,-1]⟩,⟨[r0s,rdO],[1,1]⟩,⟨[raY,r0s],[-1,1]⟩,⟨[raY,r9e],[1,-1]⟩,⟨[raY,rdO],[1,1]⟩,⟨[r0s,rdP],[1,1]⟩,⟨[raZ,rdP],[1,1]⟩,⟨[r0s,rb0],[1,1]⟩,⟨[raZ,rb0],[1,1]⟩,⟨[r9e,rb0],[1,1]⟩,⟨[r0s,rb1],[1,1]⟩,⟨[raZ,rb1],[1,1]⟩,⟨[r9e,rb1],[1,1]⟩]
theorem Q2:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:List FQ.C:=[⟨[rc0,r0w,rxO,rjY,rxP,rxQ],[2,-6,10,12,-6,1]⟩]
theorem Qd:WidePrice73.allOkay73 5 C3=true:=by decide +kernel
abbrev C4:List FQ.C:=[⟨[r2m,r7,rxR,rxS,r27,r2,rxT],[4,4,12,4,12,28,-1]⟩,⟨[r2,r27,r7,rjZ,rjY,r0d,roz],[3,3,3,1,4,5,6]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem Qa:WidePrice73.allOkay73 6 C4=true:=by decide +kernel
abbrev C5:List FQ.C:=[⟨[r2m,r5e,r3,r5w,r27,r7,r5x,r2,rk0],[2,4,1,1,43,2,1,51,-1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rk1,rdq],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rk2,r3,r6o,r6w,r6x,rhR],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r2,r4D,rg,r9f,r1r,rfv,rdq,rxU,roA],[2,-6,8,6,6,2,12,10,1]⟩,⟨[r44,r8,rg,r7,rhS,rxV,rhT,rk3,rxW],[-6,14,2,6,6,10,12,2,1]⟩,⟨[r2m,r27,rap,r2,r7,rk4,r8Q,rxX,rxY],[2,6,6,14,2,12,-6,10,1]⟩,⟨[rb2,rU,roB,r54,rc1,roC,rcE,roD],[4,6,8,14,6,12,12,-3]⟩]
theorem Q6:WidePrice73.allOkay73 8 C5=true:=by decide +kernel
abbrev C6:List FQ.C:=[⟨[rk5,rrM,rU,rrN,rr,rrO,rrP,rxZ,r43,rrQ],[8,412,168,23,164,16,152,8,336,76]⟩]
theorem Qe:WidePrice73.allOkay73 9 C6=true:=by decide +kernel
abbrev C7:List FQ.C:=[⟨[r58,r0F,rx,r6,rc,r1,r2,r5,rP,r7,ro,rh,rF,r1b,r0],[1,wX,wf,wm,wf,w6,wE,w5,w7,wY,w0,w1,w2,w3,w4]⟩,⟨[r58,r0F,rx,r6,rc,r1,r2,r5,rP,r7,ro,rh,rF,r4E,r0],[1,wX,wf,wm,wf,w6,wE,w5,w7,wY,w0,w1,w2,w3,w4]⟩,⟨[r58,r0F,rx,r6,rc,r1,r2,r5,rP,r7,ro,rh,r8F,r1b,r0],[1,wX,wf,wm,wf,w6,wE,w5,w7,wY,w0,w1,w2,w3,w4]⟩,⟨[r58,r0F,rx,r6,rc,r1,r2,r5,rP,r7,ro,rh,r8F,r4E,r0],[1,wX,wf,wm,wf,w6,wE,w5,w7,wY,w0,w1,w2,w3,w4]⟩,⟨[r58,ru,rc,r1,r7,r6,r0d,rb,r1e,r1m,r36,r8F,rk,r1u,r0,r0P],[3,wJ,wK,we,w0E,w0F,w0G,649818940416,w5,w8,w9,wa,wJ,wb,w0H,-2501439267728]⟩,⟨[r58,ru,rc,r1,r7,r6,r0d,rb,r1e,r1m,r36,r8F,rk,r4E,r0,r0P],[3,wJ,wK,we,w0E,w0F,w0G,649818940416,w5,w8,w9,wa,wJ,wb,w0H,-2501439267728]⟩,⟨[r58,r1e,ru,rc,r1,r7,r6,r0d,rb,r1m,rrR,r7A,rk,r4K,r0,rdQ],[3,w5,wJ,wK,we,w0E,w0F,w0G,649818940416,w8,w9,wa,wJ,wb,w0H,2501439267728]⟩,⟨[r58,rj,rk,r0n,r1,r2,r0b,r5,r9,r1m,r1V,r2c,r0J,r4K,r0,raq],[1,wZ,w00,wk,w6,w01,wc,w5,w7,w0,w1,w2,w02,w3,w4,w0m]⟩,⟨[r58,rk,r0n,r1,r2,r0b,r5,r9,rj,r1m,r1V,r2c,r0J,r4E,r0,raq],[1,w00,wk,w6,w01,wc,w5,w7,wZ,w0,w1,w2,w02,w3,w4,w0m]⟩,⟨[r58,rk,r0n,r1,r2,r0b,r5,r9,rj,r1m,r1V,r8F,r0J,r4K,r0,raq],[1,w00,wk,w6,w01,wc,w5,w7,wZ,w0,w1,w2,w02,w3,w4,w0m]⟩,⟨[r58,rk,r0n,r1,r2,r0b,r5,r9,rj,r1m,r1V,r8F,r0J,r4E,r0,raq],[1,w00,wk,w6,w01,wc,w5,w7,wZ,w0,w1,w2,w02,w3,w4,w0m]⟩,⟨[r58,rj,rk,r0n,r1,r2,r0b,r5,r9,r1m,r1V,rrS,r0J,rrT,r0,r9J],[1,wZ,w00,wk,w6,w01,wc,w5,w7,w0,w1,w2,w02,w3,w4,880585154048]⟩]
theorem Q4:WidePrice73.allOkay73 16 C7=true:=by decide +kernel
abbrev C8:List FQ.C:=[⟨[r58,r14,ru,rk,r12,r8,r1,r6,r7,rb,rc,r1m,r36,r2f,r1u,r0I,r0P],[1,w5,w0I,w03,wj,wL,w6,w0J,w0K,w4,wL,w0,w1,w2,w3,w0L,w0M]⟩,⟨[r58,r1e,rn,rk,rc,re,r1,r1H,r4,r9,r1m,r36,r2f,r2,r1u,r0,r0P],[3,w5,ww,ww,wK,w0N,we,ww,w0O,w0P,w8,w9,wa,w0Q,wb,wd,w0R]⟩,⟨[r58,r2x,r6,r7,r2,r1,ru,r8,r4,r9,r1m,r36,r2f,rn,r1u,r0,r0P],[1,wg,w0S,w0T,wq,w6,328232859648,wx,wl,wf,w0,w1,w2,wj,w3,w4,wi]⟩,⟨[r58,r8,r6,r3,r4,r1,r2,r1v,r7,r9,r1m,r36,r2f,rn,r1u,r0,r0P],[1,wx,w04,w0n,wl,w6,wq,wg,w0o,wf,w0,w1,w2,wj,w3,w4,wi]⟩,⟨[r58,rn,r1K,rx,r6,r2,r1,r4,r7,r9,r1m,r36,r2f,r8,r1u,r0,r0P],[1,wj,wg,560361019392,wM,wq,w6,wl,309697376256,wf,w0,w1,w2,wF,w3,w4,wi]⟩,⟨[r58,r00,r1p,r6,r2,r1,r7,r3,rc,r9,r1m,r36,r2f,r8,r1u,r0,r0P],[1,wA,wA,wM,w0p,w6,w0U,321483151360,wl,w7,w0,w1,w2,1900001546240,w3,w4,wi]⟩,⟨[r58,r1w,r6,rx,r2,r1,r4,rn,r7,r9,r1m,r36,r2f,r8,r1u,r0,r0P],[3,wA,w0q,w0V,wN,we,wo,w0r,929092128768,wr,w8,w9,wa,w0W,wb,wd,wB]⟩,⟨[r58,r1t,r6,r2,rn,r3,r1,r4,r7,r9,r1m,r36,r2f,r8,r1u,r0,r0P],[3,w0s,13633634146304,wN,wj,96104699904,we,wo,3298675806208,wr,w8,w9,wa,wy,wb,wd,wB]⟩,⟨[r58,r8,r2,r3,r7,r4,r1,r2N,r1v,r9,r1m,r36,r2f,r6,r1u,r0,r0P],[1,wx,w0p,w0n,w0o,wl,w6,wj,wg,wf,w0,w1,w2,w04,w3,w4,wi]⟩,⟨[r58,r2N,r1K,r7,r2,r8,r1,r3,rc,r9,r1m,r36,r2f,r6,r1u,r0,r0P],[1,wj,wg,w0U,w0p,1307605626880,w6,469582131200,wl,w7,w0,w1,w2,wM,w3,w4,wi]⟩,⟨[r58,r00,r1p,r2,r7,r8,r1,rc,r3,r9,r1m,r36,r2f,r6,r1u,r0,r0P],[1,wA,wA,w0p,w0U,1900001546240,w6,wl,321483151360,w7,w0,w1,w2,wM,w3,w4,wi]⟩,⟨[r58,r1w,r2,r7,r8,r1,r3,r2N,rc,r9,r1m,r36,r2f,r6,r1u,r0,r0P],[3,wA,3343424774144,7108751032320,3922816880640,we,2001142312960,w0r,wo,wu,w8,w9,wa,w0q,wb,wd,wB]⟩,⟨[r58,r1t,r2N,r2,r7,r0S,r1,r4,r8,r9,r1m,r36,r2f,r6,r1u,r0,r0P],[3,w0s,688500619264,2847133554688,w0X,48052349952,we,wo,6964593982464,wr,w8,w9,wa,w0Y,wb,wd,wB]⟩,⟨[r58,r2y,r4,r2,rx,r6,r1,r0S,r7,r9,r1m,r36,r2f,r1u,r0,r0P],[1,wg,wl,wq,w0Z,w10,w6,wO,w11,wf,w0,w1,w2,w3,w4,wi]⟩,⟨[r58,rn,r2,r7,r8,r1,r1v,r6,r4,r9,r1m,r36,r2f,r3,r1u,r0,r0P],[1,wj,wq,w0o,wx,w6,wg,w04,wl,wf,w0,w1,w2,w0n,w3,w4,wi]⟩,⟨[r58,rn,r1K,r6,r2,r3,r1,r8,rc,rP,r7,r1m,r36,r2f,r1u,r0,r0P],[1,wj,wg,wM,wq,1200809288704,w6,w0t,wf,w7,3832037992448,w0,w1,w2,w3,w4,wi]⟩,⟨[r58,r02,r1p,r7,r8,r1,r6,r2,ru,r4,r9,r1m,r36,r2f,r1u,r0,r0P],[11,177718775808,473916735488,5663882936320,25713036552192,71339400655028,46774361026560,9692175187968,3610561456128,11329374656512,19372873389056,2796457179582,675310839588,1299621467012,946385106271,32581775564800,-11344062352656]⟩,⟨[r58,r1w,r7,r2,r8,r1,r6,rn,rx,r4,r9,r1m,r36,r2f,r1u,r0,r0P],[3,wA,929092128768,wN,w0W,we,w0q,w0r,w0V,wo,wr,w8,w9,wa,wb,wd,wB]⟩,⟨[r58,r1t,rn,r8,r7,r1,r6,r2,ru,r4,r9,r1m,r36,r2f,r1u,r0,r0P],[3,w0s,wj,wy,w0X,we,w0Y,wN,96104699904,wo,wr,w8,w9,wa,wb,wd,wB]⟩,⟨[r58,rn,r1v,r3,r8,r1,r4,r2,r7,r9,r1m,r36,r2f,r6,r1u,r0,r0P],[1,wj,wg,w0n,wx,w6,wl,wq,w0o,wf,w0,w1,w2,w04,w3,w4,wi]⟩,⟨[r58,rn,r1K,r3,r8,r1,rc,r6,r2,rP,r7,r1m,r36,r2f,r1u,r0,r0P],[1,wj,wg,1200809288704,w0t,w6,wf,wM,wq,w7,3832037992448,w0,w1,w2,w3,w4,wi]⟩,⟨[r58,r09,r1p,ru,r8,r1,r6,r2,r4,r9,r1m,r36,r2f,r7,r1u,r0,r0P],[5,88859387904,207338571776,2085461237760,11687743887360,w05,21624588871680,3597721559040,5149715752960,8805851540480,w06,w07,w08,3301523599360,w09,w0a,-5156391978480]⟩,⟨[r58,r1w,r2,rx,r8,r1,r6,rn,r4,r9,r1m,r36,r2f,r7,r1u,r0,r0P],[3,wA,wN,w0V,w0W,we,w0q,w0r,wo,wr,w8,w9,wa,929092128768,wb,wd,wB]⟩,⟨[r58,r1t,ru,rn,r8,r1,r6,r2,r4,r9,r1m,r36,r2f,r7,r1u,r0,r0P],[3,w0s,96104699904,wj,wy,we,w0Y,wN,wo,wr,w8,w9,wa,w0X,wb,wd,wB]⟩,⟨[r58,ru,rk,r12,r8,r1,r6,r7,rb,rc,r14,r1m,r36,r2f,r4E,r0I,r0P],[1,w0I,w03,wj,wL,w6,w0J,w0K,w4,wL,w5,w0,w1,w2,w3,w0L,w0M]⟩,⟨[r58,rn,rk,rc,re,r1,r1H,r4,r9,r1e,r1m,r36,r2f,r2,r4E,r0,r0P],[3,ww,ww,wK,w0N,we,ww,w0O,w0P,w5,w8,w9,wa,w0Q,wb,wd,w0R]⟩,⟨[r58,r6,r7,r2,r1,ru,r8,r4,r9,r2x,r1m,r36,r2f,rn,r4E,r0,r0P],[1,w0S,w0T,wq,w6,328232859648,wx,wl,wf,wg,w0,w1,w2,wj,w3,w4,wi]⟩,⟨[r58,rc,r7,r6,r1,r2,rj,rP,rg,r00,r1m,r36,r2f,rn,r4E,r0,r0P],[1,wk,2615211253760,1780030425088,w6,1904336150528,wO,w7,wk,wg,w0,w1,w2,wF,w3,w4,wi]⟩,⟨[r58,r4,r2,rx,r6,r1,r0S,r7,r9,r2y,r1m,r36,r2f,r4E,r0,r0P],[1,wl,wq,w0Z,w10,w6,wO,w11,wf,wg,w0,w1,w2,w3,w4,wi]⟩,⟨[r58,r1e,rk,rc,rg,r1,rn,rP,rx,r02,r1m,r36,r2f,r2,r4E,r0,r0P],[25,98258875392,100020111398400,49859079660800,10480537412096,162135001488700,106688118824960,15922465928192,5631873514240,1333601485312,6355584499050,1534797362700,2953685152300,120831034379776,2150875241525,74049489920000,-25290665515440]⟩,⟨[r58,r6,rk,rc,rj,r1,rn,rP,rg,r09,r1m,r36,r2f,r2,r4E,r0,r0P],[1,595238586368,w03,2337548777472,1134221455360,w6,4146771435520,w7,wx,wg,w0,w1,w2,2843500412928,w3,w4,wi]⟩,⟨[r58,r14,ru,rk,r12,r8,r1,r6,r7,rb,rc,r1m,rbn,r7A,r4K,r0I,r5f],[1,w5,w0I,w03,wj,wL,w6,w0J,w0K,w4,wL,w0,w1,w2,w3,w0L,w0M]⟩]
theorem Q0:WidePrice73.allOkay73 17 C8=true:=by decide +kernel
abbrev C9:List FQ.C:=[⟨[r58,r1e,rn,rk,rc,re,r1,r1H,r4,r9,r1m,rbn,r7A,r2,r4K,r0,r5f],[3,w5,ww,ww,wK,w0N,we,ww,w0O,w0P,w8,w9,wa,w0Q,wb,wd,w0R]⟩,⟨[r58,r2x,r6,r7,r2,r1,ru,r8,r4,r9,r1m,rbn,r7A,rn,r4K,r0,r5f],[1,wg,w0S,w0T,wq,w6,328232859648,wx,wl,wf,w0,w1,w2,wj,w3,w4,wi]⟩,⟨[r58,r00,rc,r7,r6,r1,r2,rj,rP,rg,r1m,rbn,r7A,rn,r4K,r0,r5f],[1,wg,wk,2615211253760,1780030425088,w6,1904336150528,wO,w7,wk,w0,w1,w2,wF,w3,w4,wi]⟩,⟨[r58,r2y,r4,r2,rx,r6,r1,r0S,r7,r9,r1m,rbn,r7A,r4K,r0,r5f],[1,wg,wl,wq,w0Z,w10,w6,wO,w11,wf,w0,w1,w2,w3,w4,wi]⟩,⟨[r58,r02,r1e,rk,rc,rg,r1,rn,rP,rx,r1m,rbn,r7A,r2,r4K,r0,r5f],[25,1333601485312,98258875392,100020111398400,49859079660800,10480537412096,162135001488700,106688118824960,15922465928192,5631873514240,6355584499050,1534797362700,2953685152300,120831034379776,2150875241525,74049489920000,-25290665515440]⟩,⟨[r58,r09,r6,rk,rc,rj,r1,rn,rP,rg,r1m,rbn,r7A,r2,r4K,r0,r5f],[1,wg,595238586368,w03,2337548777472,1134221455360,w6,4146771435520,w7,wx,w0,w1,w2,2843500412928,w3,w4,wi]⟩,⟨[r4s,r2,r1c,rj,r2z,r1,re,r5,ri,r9,r0x,rfw,r6J,r3Y,r0,r1h],[1,7392098842624,wk,wp,wm,w6,w12,w5,wc,w7,w0,w1,w2,w3,w4,4422236186768]⟩,⟨[r4s,rd,r6Y,rj,r2,re,r1,ra,r1c,r5,ri,r9,r0x,rfw,r4k,r3Y,r0,r1h],[1,wh,128921115892,wp,wP,wz,w6,wh,wG,w5,wc,w7,w0,w1,w2,w3,w4,w0b]⟩,⟨[r4s,rd,r0P,re,r2,r1,ra,rj,r1c,r5,ri,r9,r0x,r9K,r4k,r3Y,r0,r1h],[1,wh,55254567632,wz,wP,w6,wh,wp,wG,w5,wc,w7,w0,w1,w2,w3,w4,w0b]⟩,⟨[r4s,r5,rd,rf,rj,r8w,r1,ra,r0U,r2,ri,r9,rh,rm4,r4k,r3Y,r0,rm5],[1,w5,wh,wz,3953096351744,wG,ws,wh,wt,6961343107072,wc,w7,w0,w1,w2,w3,w4,128921115892]⟩,⟨[r4s,rx,r7,rq,r1,ra,rd,rU,r5,r9,rc2,r0U,rcF,rdr,r6a,r1o,r0,rar],[1,wp,3869758226432,wX,ws,wm,wm,wc,w5,w7,w3,wt,w2,w0,w12,944849596416,w4,w1]⟩,⟨[r4s,rd,rx,rU,rf,r1,ra,rq,r5,r9,rc2,r0U,rcF,rdr,r6h,rj,r0,rar],[1,wh,wG,wc,w0u,ws,wh,wH,w5,w7,w3,wt,w2,w0,9021229408256,6012982652928,w4,w1]⟩,⟨[r4s,r0d,r8k,r0I,r1,rj,rf,r5,rfx,r6a,rc2,r0U,rcF,rdr,rq,r0,rar],[1,wk,12416807407616,w7,ws,14476693708800,w0v,w5,wk,wv,w3,wt,w2,w0,1209292358464,w4,w1]⟩,⟨[r4s,rq,rx,rr,r1,r2,r5,r3M,r9,rc2,r0U,rcF,rdr,r7X,rj,r0,rar],[1,1209292358464,wY,w0v,ws,5889730893824,w5,wc,w7,w3,wt,w2,w0,wm,wm,w4,w1]⟩,⟨[r4s,rb3,rf,r2,r1,ra,rd,r5,ri,r9,rc2,r0U,rcF,rdr,rq,rj,r0,rar],[1,wG,wz,6961343107072,ws,wh,wh,w5,wc,w7,w3,wt,w2,w0,wH,3953096351744,w4,w1]⟩,⟨[r4s,rd,ra,r0U,r1,rk6,rj,r2,r5,rU,rb,rh,r2f,r1u,r0I,r3Y,rr,r8R],[1,wh,wh,wt,ws,wG,wz,wE,w5,wk,w4,w0,w1,w2,3693206754304,w3,w0u,55254567632]⟩,⟨[r4s,r9,r2,rj,roE,r8R,r1,ra,r0U,r5,rd,rh,r2f,r1u,rU,r3Y,r0,rr],[1,w7,wE,wp,wG,55254567632,ws,wh,wt,w5,wh,w0,w1,w2,wc,w3,w4,w0u]⟩]
theorem Q3:WidePrice73.allOkay73 17 C9=true:=by decide +kernel
abbrev C10:List FQ.C:=[⟨[r4s,r2i,r1O,rj,rd,rX,r1,ra,r2,rp,r5,rP,r7,r0x,rfw,r6J,r3Y,r0,r1h],[15,3059894226432,40595532337152,w0w,wC,wI,w0x,wC,w0y,w0c,wF,w0d,w0z,w0e,w0f,w0g,w0h,w0i,w0A]⟩,⟨[r4s,rd,r2i,rj,r7,r2,r1,ra,rp,r1O,r5,rP,rg,r0x,rfw,r4k,r3Y,r0,r1h],[5,wv,1610701772604,w13,w0j,w0j,w05,wv,w0k,w0k,wj,w14,wI,w06,w07,w08,w09,w0a,w0B]⟩,⟨[r4s,rd,r0P,rj,r7,r2,r1,ra,rp,r1O,r5,rP,rg,r0x,r9K,r4k,r3Y,r0,r1h],[5,wv,w15,w13,w0j,w0j,w05,wv,w0k,w0k,wj,w14,wI,w06,w07,w08,w09,w0a,w0B]⟩,⟨[r4s,r1q,r0q,rf,rj,r8w,r1,rp,r0U,r2,ri,r9,r0x,rm4,r4k,r3Y,r0,rdQ],[1,w16,w5,w17,w18,w19,ws,w5,wt,w1a,w1b,w7,w0,w1,w2,w3,w4,860016527604]⟩,⟨[r4s,r1q,r0q,rf,rp,rj,r8w,r1,r9,r0U,ri,r2,r0x,r3m,r4k,r3Y,r0,rk7],[1,w16,w5,w17,w5,w18,w19,ws,w7,wt,w1b,w1a,w0,w1,w2,w3,w4,675840844080]⟩,⟨[r4s,r1q,r0q,rf,rp,rj,r8w,r1,ri,r0U,r2,r9,r0x,r9K,r4k,r3Y,r0,r7b],[1,w16,w5,w17,w5,w18,w19,ws,w1b,wt,w1a,w7,w0,w1,w2,w3,w4,675840844080]⟩,⟨[r4s,rd,rq,re,r2,rT,r1,ra,rj,r5,ri,r9,rk8,rm6,r4K,r3Y,rdR,r0,r1h],[1,wh,wH,wz,wP,wD,w6,wh,wp,w5,wc,w7,2001083972102,w1,w2,w3,w0,w4,w0b]⟩,⟨[r4s,rd,rq,re,r2,rT,r1,ra,rj,r5,ri,r9,rgO,rm7,r1h,r4E,r1X,r0,rdS],[1,wh,wH,wz,wP,wD,w6,wh,wp,w5,wc,w7,w1,wD,w0b,w2,w3,w4,w0]⟩,⟨[r4s,rd,rq,re,r2,rhU,r1,ra,rj,r5,ri,r9,r1h,rT,r4E,r1X,rdR,r0,rar],[1,wh,wH,wz,wP,2001083972102,w6,wh,wp,w5,wc,w7,w0b,wD,w2,w3,w0,w4,w1]⟩,⟨[r4s,rd,rq,r2,rr,rT,r1,ra,rj,r5,r9,rc2,r0U,rcF,rdr,rfy,r0d,r0,rar],[1,wh,wH,474180227072,w0u,wD,ws,wh,wp,w5,w7,w3,wt,w2,w0,wD,wc,w4,w1]⟩,⟨[r4s,rd,rq,re,rT,r1,ra,r2,rj,r5,ri,r9,rc2,r0U,rcF,rdr,rfy,r0,rar],[1,wh,wH,wz,wD,ws,wh,wP,wp,w5,wc,w7,w3,wt,w2,w0,wD,w4,w1]⟩,⟨[r4s,r5W,r7,r9,rp,r1E,rj,r1,ra,rX,r1h,rm,r5,rh,rrU,r4k,r1X,r0,r5f],[3,727554524928,w0l,wu,wc,5962212896256,13499275743744,we,11924425792512,242518174976,8661899607984,-8264617372416,wn,w8,w9,wa,wb,wd,1664459019120]⟩,⟨[r4s,rrV,rm,rj,r7,rX,r1,ra,r5,r1h,r1E,rp,r9,r0x,r7A,r4K,r1X,r0,r8l],[3,1455109049856,-8992171897344,14954384793600,w0l,970072699904,we,11924425792512,wn,10117008657840,5962212896256,wc,wu,w8,w9,wa,wb,wd,1664459019120]⟩,⟨[r4s,r5,rrW,rm,r2,rj,r1E,r1,ra,r8l,rp,r1h,r9,r0x,r7A,r4K,r1X,r0],[3,wn,970072699904,-7537062847488,w0l,13014239393792,5477176546304,we,10954353092608,1421940844144,wc,7206790558128,wu,w8,w9,wa,wb,wd]⟩,⟨[r4s,rj,re,rp,roF,r6h,r1,ry0,r0U,r5,rm,r9,rh,r2f,r1u,r3Y,r0,r8R],[3,19461488640000,21908706185216,wc,10954353092608,45757557770240,15708637644164,6447249246208,3747562534480,wn,-2059886301184,wu,w8,w9,wa,wb,wd,1421940844144]⟩,⟨[r4s,rk6,r2,rU,r3,r0U,r3Z,rr,r5,rm,r9,rh,r2f,r1u,r3G,r3Y,r0,r8R],[1,wv,7949617195008,wc,wm,w6,2066689513684,w0v,w5,wm,w7,w0,w1,w2,wm,w3,w4,-438882476336]⟩,⟨[r4s,ry1,r9,rd,rj,r8R,r1,ra,rm,r1h,r5,rU,r9s,rh,r2f,r1u,r7,r3Y,r0],[1,3797376847872,w7,2649872398336,wp,886053722832,w6,2649872398336,-4984794931200,7347144816784,w5,wc,wE,w0,w1,w2,2609958764544,w3,w4]⟩,⟨[r4s,rd,r0q,rj,r8S,r2,r1,r7,r1h,r8R,rU,r9,rh,r2f,r1u,ra,r3Y,r0,rm],[1,10838857783296,w5,34617163759616,14124240031744,8669208576,w6,21241660272640,25389076650128,4743588047568,wc,w7,w0,w1,w2,10838857783296,w3,w4,-14005760847872]⟩,⟨[r4s,r1h,rd,r0I,r3w,r1,ra,rr,r2,r5,rm,r0d,rh,r2f,r1u,rj,r3Y,r0,r8R],[5,w0B,wv,w14,w0k,w05,wv,2139713568768,w0j,wj,-13531844112384,w0c,w06,w07,w08,w13,w09,w0a,w15]⟩,⟨[r4s,rj,roE,r2,ri,r3Z,r0w,r0U,r5,rm,r9,rh,r2f,r1u,r28,r3Y,r0,r8R],[1,wp,wv,7949617195008,wc,2066689513684,w12,w6,w5,wm,w7,w0,w1,w2,wm,w3,w4,-438882476336]⟩,⟨[r4s,r7,r2,rp,r1E,rm,r1,ra,r5,r1h,rj,rP,r9,r0x,r8F,r4E,r5l,r0,r9t],[5,w0l,w0l,4079858968576,wv,-13531844112384,w05,18903970287616,wj,w0B,wI,970072699904,2686063087616,w06,w07,w08,w09,w0a,w15]⟩,⟨[r4s,r1C,rp,re,rH,rE,r3Z,rj,r0U,rm,rb,rh,r3m,r1M,ri,r1X,r0I,r59],[9,w1c,w1d,w1e,w1f,w1g,w1h,w1i,w1j,w1k,w1l,w1m,wQ,w1n,w1o,774315086949,w1p,-14613068835504]⟩,⟨[r4s,r13,rE,rp,roG,rm,r3Z,roH,r0U,roI,rP,rg,rh,r3m,r1M,r1X,r0,r59],[1,wg,1820518111232,w0v,9154078824448,7218498248704,3291969038548,1884092307456,w6,4666644768768,w7,20446251870208,w0,w1,w2,w3,w4,-1502301472560]⟩,⟨[r4s,r13,rdT,rr,r4O,roI,rm,r3Z,r1Q,r0U,r4,r9,rh,r3m,r1M,r1X,r0,r59],[1,wg,2021358699008,5258753661952,2730777166848,1676515739904,1952721580800,42488147668,650907193600,w6,wl,wf,w0,w1,w2,w3,w4,wi]⟩,⟨[r4s,r13,rm,rr,r4O,rrX,r0U,r3Z,rj,rdU,r4,r9,rh,r3m,r1M,r1X,r0,r59],[41,7497149213696,80498511147008,322043744970752,5527019010048,10136651888640,265901402441468,2615866722804,254919640059904,335418151206912,42227669174272,72207982631936,10423158578442,2517067674828,4844043649772,3527435396101,121441163468800,-9111135865008]⟩,⟨[r4s,r4O,rm,rp,rX,r2,r1,r0U,rm8,rj,rP,rr,rh,r3m,r1M,r1X,r0,r59],[3,wv,-557518352384,wk,wp,4944881297408,12703901746564,6752298432080,wn,557518352384,wu,10994266726400,w8,w9,wa,wb,wd,-1316647429008]⟩,⟨[r4s,r13,rj,rH,r0w,rm,r1,r2,r0U,ri,r9,rh,r3m,r1M,r28,r1X,r0,r59],[1,wg,wp,3940522940416,-9832447234048,1393883000832,w1q,1521031393280,w1r,wc,w7,w0,w1,w2,801487081472,w3,w4,wi]⟩,⟨[r4s,r29,rm,rdT,r0U,r1,rdU,r2,rr,r4,r9,rh,r3m,r1M,rj,r1X,r0,r59],[1,wg,-1168774388736,w0t,284896268144,6200503791404,7687972168704,7831138011136,9174322667520,wl,wf,w0,w1,w2,8856746557440,w3,w4,890714646480]⟩,⟨[r4s,rj,r1h,rm8,r2,rdU,r1,rp,rX,rm,rP,rr,rh,r3m,r1M,r1X,r0,r59],[3,19461488640000,2699686711728,wn,23848851585024,14177977715712,we,wk,wf,-5283510924288,wu,20446251870208,w8,w9,wa,wb,wd,2227846999920]⟩,⟨[r4s,r0K,r7,rj,rm,rE,r3Z,r0L,r0U,r4,r9,rh,r3m,r1M,rf,r1X,r0,r59],[3,wn,wR,wS,wT,wU,wV,wy,we,wo,wr,w8,w9,wa,wW,wb,wd,-4871022945168]⟩,⟨[r4s,r0K,rj,r0U,r0L,rm,r3Z,r7,rE,r4,r9,rh,r3m,r1M,rf,r1X,r0,r59],[3,wn,wS,we,wy,wT,wV,wR,wU,wo,wr,w8,w9,wa,wW,wb,wd,-4871022945168]⟩,⟨[r4s,r1C,rp,re,rH,rj,r3Z,rE,r0U,rm,rb,r0x,r8m,r4k,ri,r3Y,r0I,r7b],[9,w1c,w1d,w1e,w1f,w1i,w1h,w1g,w1j,w1k,w1l,w1m,wQ,w1n,w1o,774315086949,w1p,14613068835504]⟩]
theorem Q1:WidePrice73.allOkay73 18 C10=true:=by decide +kernel
abbrev C11:List FQ.C:=[⟨[r4s,r13,rm,r7,rj,rp,r4O,r1,r0U,rP,re,r0x,r8m,r4k,rH,r3Y,r0,r7b],[3,177718775808,4181649002496,10423325513728,7607884918784,wk,5926801860608,3225567036804,16230633141840,wu,1363707680768,w8,w9,wa,5894766960640,wb,wd,3093835187088]⟩,⟨[r4s,r29,r0U,rX,rE,r1,rj,r2,rr,r4,r9,r0x,r8m,r4k,rm,r3Y,r0,r7b],[1,wg,w1r,w0t,2562657389568,w1q,6294089167872,143165842432,9174322667520,wl,wf,w0,w1,w2,w04,w3,w4,1031278395696]⟩,⟨[r4s,r0K,r7,rj,rm,rE,r3Z,r0L,r0U,r4,r9,r0x,r8m,r4k,rf,r3Y,r0,r7b],[3,wn,wR,wS,wT,wU,wV,wy,we,wo,wr,w8,w9,wa,wW,wb,wd,w0C]⟩,⟨[r4s,r0K,r7,r0U,r0L,rj,r3Z,rm,rE,r4,r9,r0x,r8m,r4k,rf,r3Y,r0,r7b],[3,wn,wR,we,wy,wS,wV,wT,wU,wo,wr,w8,w9,wa,wW,wb,wd,w0C]⟩,⟨[r4s,r1C,rp,re,rH,rj,r3Z,r0U,rm,rE,rb,r0x,r9K,r4k,ri,r3Y,r0I,rc3],[9,w1c,w1d,w1e,w1f,w1i,w1h,w1j,w1k,w1g,w1l,w1m,wQ,w1n,w1o,774315086949,w1p,14613068835504]⟩,⟨[r4s,r13,rm,rH,rX,rE,r4O,r1,r0U,rj,rp,r9,r0x,r9K,r4k,r3Y,r0,rc3],[15,wO,44284818132992,24604086646784,493733171200,11688286560256,11127184338944,16127835184020,81153165709200,63364787961856,10299431505920,w0d,w0e,w0f,w0g,w0h,w0i,15469175935440]⟩,⟨[r4s,r29,rj,r0U,r5u,r4,r1,rH,r2,ri,r9,r0x,r9K,r4k,rm,r3Y,r0,rc3],[1,wg,6870467637248,w1r,993139460096,734574614528,w1q,2145896398848,wq,590737072128,1465801772032,w0,w1,w2,-592395919360,w3,w4,1031278395696]⟩,⟨[r4s,r0K,rE,rj,rm,r0L,r3Z,r7,r0U,r4,r9,r0x,r9K,r4k,rf,r3Y,r0,rc3],[3,wn,wU,wS,wT,wy,wV,wR,we,wo,wr,w8,w9,wa,wW,wb,wd,w0C]⟩,⟨[r4s,r0K,r7,r0U,r0L,rj,r3Z,rm,rE,r4,r9,r0x,r9K,r4k,rf,r3Y,r0,rc3],[3,wn,wR,we,wy,wS,wV,wT,wU,wo,wr,w8,w9,wa,wW,wb,wd,w0C]⟩,⟨[r4s,rp,rm,r1E,r0f,rH,rE,ra,rj,rP,r5,r2,r9,r0x,r2f,r1u,r1X,r0,rk9],[1,871404519424,-570239218880,877764952672,-6485400059548,901766624672,392976751072,1755529905344,5216421176256,277163628544,w5,2357860506432,454063528960,w0,w1,w2,w3,w4,-6575340455980]⟩,⟨[r4s,rp,r1Y,r1E,rH,rE,rm,ra,rj,rP,r5,r2,r9,r0x,r2f,r1u,r1X,r0,rka],[3,2614213558272,w6,2633294858016,2705299874016,1178930253216,-1710717656640,5266589716032,15649263528768,831490885632,wn,7073581519296,1362190586880,w8,w9,wa,wb,wd,-13240621308392]⟩,⟨[r4s,rp,rm,r1E,rH,rkb,rE,ra,rj,rP,r5,r2,r9,r0x,r2f,r1u,r1X,r0,rkc],[1,871404519424,-570239218880,877764952672,901766624672,w6,392976751072,1755529905344,5216421176256,277163628544,w5,2357860506432,454063528960,w0,w1,w2,w3,w4,89940396432]⟩]
theorem Q5:WidePrice73.allOkay73 18 C11=true:=by decide +kernel
abbrev C12:List FQ.C:=[⟨[r4s,rq,r2,rd,rX,r10,r1,ra,rj,rp,r5,rP,r7,rkd,rm6,r4K,r3Y,rcG,r0,r1h],[15,w1s,w0y,wC,wI,w0D,w0x,wC,w0w,w0c,wF,w0d,w0z,6335532384858,w0f,w0g,w0h,w0e,w0i,w0A]⟩,⟨[r4s,rq,r2,rd,rX,r10,r1,ra,rj,rp,r5,rP,r7,rgO,rke,r1h,r4E,r1X,r0,rdS],[15,w1s,w0y,wC,wI,w0D,w0x,wC,w0w,w0c,wF,w0d,w0z,w0f,w0D,w0A,w0g,w0h,w0i,w0e]⟩,⟨[r4s,rq,r2,rd,rX,rm9,r1,ra,rj,rp,r5,rP,r7,r1h,r10,r4E,r1X,rcG,r0,rar],[15,w1s,w0y,wC,wI,6335532384858,w0x,wC,w0w,w0c,wF,w0d,w0z,w0A,w0D,w0g,w0h,w0e,w0i,w0f]⟩,⟨[r4s,rq,r2,rd,r0Z,r10,r1,ra,rj,rp,r5,rP,r9,rc2,r0U,rcF,rx,rcG,r0,rar],[1,898947283760,3967901411352,1327238594552,831841465372,w0,5896742053628,1327238594552,4503212174324,1016893519848,w5,495397129180,235830028324,w3,588658005920,w2,1983950705676,w0,w4,w1]⟩]
theorem Q8:WidePrice73.allOkay73 19 C12=true:=by decide +kernel
abbrev C13:List FQ.C:=[⟨[r4s,rd,rq,r2,rT,rj,ra,r0U,r5,ri,r9,rma,r0Z,rrY,rdR,r1I,r3M,rrZ,r0,r9L],[3,wm,663054811584,6560315809876,w1t,15115582910296,wm,we,wn,1833753173848,wu,wa,5137775128660,w9,w8,wQ,4345905729704,wb,wd,19685191549836]⟩]
theorem Qc:WidePrice73.allOkay73 20 C13=true:=by decide +kernel
abbrev C14:List FQ.C:=[⟨[r4s,rq,r2,rd,rX,r10,rp,ra,rj,r0U,r5,rP,r7,rs0,rx,rmb,rcG,r6b,rhV,r0,r9L],[3,6060605816944,6858058285560,5663597766488,4573985891848,w1t,wk,5663597766488,19423522041016,we,wn,wu,2208139195744,wa,37966598984,w9,w8,wQ,wb,wd,27781518057876]⟩,⟨[r4s,r0U,rq,rT,r7,r1D,rd,ra,rP,rj,r2,rg,rs1,r5,rx,rhW,rs2,r0g,rhV,r0,r9L],[3,we,4587200348752,wQ,1625205948920,w1t,4926895032392,4926895032392,wu,16845062471680,7963112386704,7091633068680,w9,wn,2616426168320,w8,wa,5886218305752,wb,wd,25571409855588]⟩,⟨[r4s,r0U,rq,rT,r7,r1D,rd,ra,rP,rj,r2,rg,rma,r5,rhW,rx,rmb,r0g,rhV,r0,r9L],[1,w6,1390082439824,236294812184,55290115480,438399063486,1572806172584,1572806172584,w7,5371798223480,2758609052888,1738448145640,w2,w5,w0,1115364656520,w1,1753596253944,w3,w4,8315326770556]⟩]
theorem Qb:WidePrice73.allOkay73 21 C14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG1024Psi73psiex1207a0n0R
end
open ProximityPrize.SubmissionBinaryLower.GPayG1024Psi73psiex1207a0n0R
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
theorem G1024Psi73psiex1207a0n0R:JRulesB72 .e .psi 1024 ⟨7949617195008,7949617195008,-7989530828800,1755529905344,4731632974656,-6487162880000,-1209292358464,0,6485400059548,0,118479183872,731227157504,-2622445045616,0,254223379962,0,61391894508⟩ 118147406092 86035009661:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have y:=h.q.hL
  have o:=h.q.hi
  have u0:=h.q.hv.1
  have u4:=h.q.hr
  have u7:=h.limit
  have v0:=hz.hw
  have v2:=h.pay.pole.1
  have v3:=h.q.he.1
  have v4:=h.pay.pos
  have v5:=h.q.he.2
  have y3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have x : 0 ≤ max (T-2) 0 := le_max_right _ _
  have v6 : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j,l,c3,c8⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩
  ·have mixZ:=pickZero73_0 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a6,s,b2,b8⟩|⟨a6,s,b2,b8,d4⟩
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m,b3,b6⟩|⟨a7,m,b3,b6,c9⟩;exact p16 Q4 0 j re erz ezr t o v4 v2 u0 l c8 b8 b6 x;exact p16 Q4 1 j re erz ezr t o v4 v2 u0 l c8 b8 c9 x
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m,b3,b6⟩|⟨a7,m,b3,b6,c9⟩;exact p16 Q4 2 j re erz ezr t o v4 v2 u0 l c8 d4 b6 x;exact p16 Q4 3 j re erz ezr t o v4 v2 u0 l c8 d4 c9 x
  ·have mixZ:=pickZero73_1 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a6,s⟩|⟨a6,s,b2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m⟩|⟨a7,m,b3⟩;rcases h.zeros60 with ⟨n,a9⟩|⟨n,a9⟩|⟨n,a9,b4,a8⟩|⟨n,a9,b4,a8⟩|⟨n,a9,b4,a8⟩|⟨n,a9,b4,a8⟩|⟨n,a9,b4,a8⟩;exact p17 Q0 0 a9 v0 ez az u4 t erz u0 v6 ezr y l s m n j;exact p17 Q0 1 rb u7 ez ezr y3 t a9 n ut y l s o m x j;exact p17 Q0 2 a8 erz u0 o t v0 u4 n ut y l s u7 m x j;rcases h.zero66 with b1|b1|b1|b1;exact vd1 Q7 0 b1 n;exact vd3 Q2 0 a9 b1;rcases h.zero67 with d|d|d|⟨d,b9⟩|d|d|d;exact vd1 Q7 0 d n;exact vd3 Q2 0 a9 d;exact p17 Q0 3 u4 erz v3 n t o d u0 ut y l s u7 m x j;exact p17 Q0 4 u7 b9 re erz o t n u0 ut y l s u4 m x j;exact p17 Q0 5 a8 d erz o t u0 v3 ezr ut y l s u4 m x j;exact p17 Q0 6 d erz re o t n u7 u0 ut y l s u4 m x j;exact p17 Q0 7 d erz o u7 v3 t n u0 ut y l s u4 m x j;rcases h.zero67 with d|d|d|⟨d,b9⟩|d|d|d;exact vd1 Q7 0 d n;exact vd3 Q2 0 a9 d;exact p17 Q0 8 u4 o v3 u0 n t b1 d ut y l s erz m x j;exact p17 Q0 9 b1 b9 u0 o u4 t v3 ezr ut y l s erz m x j;exact p17 Q0 10 a8 d o u0 u4 t ezr v3 ut y l s erz m x j;exact p17 Q0 11 d o u0 u4 t v3 b1 ezr ut y l s erz m x j;exact p17 Q0 12 d b1 o u0 b4 t n u4 ut y l s erz m x j;exact p17 Q0 13 a8 n o re erz t b4 u0 ut y l s m x j;rcases h.noGPay with b1|⟨b1,c0⟩|b1;exact vd8 Q6 0 h.so v0 v3 b1 y3 h.b0 az u0 j;exact vd1 Q7 0 b1 n;rcases h.zero67 with d|d|d|⟨d,b9⟩|d|d|d;exact vd1 Q7 0 d n;exact vd3 Q2 1 d a9;exact p17 Q0 14 u7 o u0 u4 t d erz n ut y l s v3 m x j;exact p17 Q0 15 u7 b9 erz o v3 t u4 ezr v2 u0 y l s m x j;exact p17 Q0 16 a8 d u0 u4 t erz o v0 n ut y l s m x j;exact p17 Q0 17 d u0 o u4 t erz u7 re n ut y l s m x j;exact p17 Q0 18 d u7 u4 u0 t erz o v0 n ut y l s m x j;rcases h.zero67 with b1|b1|b1|⟨b1,c0⟩|b1|b1|b1;exact vd1 Q7 1 n b1;exact vd3 Q2 1 b1 a9;exact p17 Q0 19 u7 b1 v3 u4 t n o u0 ut y l s erz m x j;exact p17 Q0 20 u7 c0 v3 u4 t ezr erz o v2 u0 y l s m x j;exact p17 Q0 21 a8 b1 v0 u4 t erz o n ut y l s u0 m x j;exact p17 Q0 22 b1 o re u4 t erz u7 n ut y l s u0 m x j;exact p17 Q0 23 b1 v0 u7 u4 t erz o n ut y l s u0 m x j;rcases h.zeros60 with ⟨n,a9⟩|⟨n,a9⟩|⟨n,a9,b4,a8⟩|⟨n,a9,b4,a8⟩|⟨n,a9,b4,a8⟩|⟨n,a9,b4,a8⟩|⟨n,a9,b4,a8⟩;exact p17 Q0 24 v0 ez az u4 t erz u0 v6 ezr a9 y l s b3 n j;exact p17 Q0 25 u7 ez ezr y3 t a9 n ut rb y l s o b3 x j;exact p17 Q0 26 erz u0 o t v0 u4 n ut a8 y l s u7 b3 x j;exact p17 Q0 27 ezr u0 erz t o v5 v2 un a8 y l s u7 b3 x j;exact p17 Q0 28 n o re erz t b4 u0 ut a8 y l s b3 x j;exact p17 Q0 29 rb ez ezr un t u7 v2 re a8 y l s o b3 x j;exact p17 Q0 30 erz ez ezr v5 t u7 v2 un a8 y l s o b3 x j
   ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m⟩|⟨a7,m,b3⟩;exact p16 Q4 4 v0 ezr t u0 erz um v6 rb y l b2 ez m x j;exact p16 Q4 5 v0 ezr t u0 erz um v6 rb y l b2 ez b3 x j
  ·have mixZ:=pickZero73_2 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a6,s⟩
   ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m⟩
    ·rcases h.zeros60 with ⟨n,a9⟩|⟨n,a9⟩|⟨n,a9,b4,a8⟩|⟨n,a9,b4,a8⟩|⟨n,a9,b4,a8⟩|⟨n,a9,b4,a8⟩|⟨n,a9,b4,a8⟩;exact p17 Q0 31 a9 v0 ez az u4 t erz u0 v6 ezr y l s m n j;exact p17 Q3 0 rb u7 ez ezr y3 t a9 n ut y l s o m x j;exact p17 Q3 1 a8 erz u0 o t v0 u4 n ut y l s u7 m x j;exact p17 Q3 2 a8 ezr u0 erz t o v5 v2 un y l s u7 m x j;exact p17 Q3 3 a8 n o re erz t b4 u0 ut y l s m x j;exact p17 Q3 4 a8 rb ez ezr un t u7 v2 re y l s o m x j;exact p17 Q3 5 a8 erz ez ezr v5 t u7 v2 un y l s o m x j
  ·have mixZ:=pickZero73_3 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a6,s⟩
   ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m⟩
    ·exact p16 Q4 6 rb v0 ezr t u0 erz um v6 y l s ez m x j
  ·have mixZ:=pickZero73_4 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a6,s,b2⟩|⟨a6,s,b2⟩|⟨a6,s⟩
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m,b3⟩|⟨a7,m,b3⟩|⟨a7,m⟩;exact p16 Q4 7 v5 ez kwz t o uk v4 ut y l b2 kz b3 x j;exact p16 Q4 8 ez kwz t o uk v4 ut v5 y l b2 kz b3 x j;exact vd3 Q2 2 a6 a7
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m,b3⟩|⟨a7,m,b3⟩|⟨a7,m⟩;exact p16 Q4 9 ez kwz t o uk v4 ut v5 y l b2 kz b3 x j;exact p16 Q4 10 ez kwz t o uk v4 ut v5 y l b2 kz b3 x j;exact vd3 Q2 2 a6 a7
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a7,m,b3⟩|⟨a7,m,b3⟩|⟨a7,m⟩;exact vd3 Q2 2 a7 a6;exact vd3 Q2 2 a7 a6;exact p16 Q4 11 v5 ez kwz t o uk v4 ut y l s kz m x a6
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y:=h.q.hi
  have o:=h.q.he.2
  have d:=h.q.hc
  have u0:=h.q.hL
  have u1:=h.pay.pos
  have u3:=h.pay.pole.1
  have u4:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have x : 0 ≤ max (T-2) 0 := le_max_right _ _
  have u5 : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,s⟩|⟨m,s⟩|⟨m,s,c3⟩|⟨m,s,c3⟩|⟨m,s⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with t|t;exact p17 Q3 6 y t o h.q.hK d h.q.hv.2 u1 uv ut u0 s l jetCost x hg;exact p18 Q1 0 m t o h.so h.q.ha d h.b0 y av u1 u3 h.q.hv.1 u0 s l jetCost x hg;rcases hf with t|t;exact p17 Q3 7 h.so j o y h.q.hv.2 d h.b0 t u1 uv ut u0 s n jetCost x hg;exact p18 Q1 1 h.so m o h.q.hv.1 y d h.b0 av t u1 u3 un u0 s n jetCost x hg;exact vd3 Q2 3 m j;exact vd3 Q2 4 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q2 5 m j;rcases hf with t|t;exact p17 Q3 8 h.so m h.q.hv.2 y d h.b0 o t u1 uv ut u0 s n jetCost x hg;exact p18 Q1 2 h.so m o h.q.hv.1 y d h.b0 av t u1 u3 un u0 s n jetCost x hg;exact vd3 Q2 6 m j;exact vd3 Q2 7 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q2 8 j m;exact vd3 Q2 9 l m;exact p17 Q3 9 u1 h.so ie o her d h.b0 cm y uv ut l c3 n jetCost x m;exact p18 Q1 3 hw u4 ie o her d av cm y uv ut u0 c3 l jetCost x j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q2 10 j m;exact vd3 Q2 11 l m;exact vd3 Q2 12 j m;exact p18 Q1 4 hw u4 ie av o her d ut cm uv y u0 c3 l jetCost x m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q2 13 j m;exact vd3 Q2 14 l m;exact vd3 Q2 15 j m;exact p18 Q1 5 hw u4 ie av o her d uv cm y ut u0 s l jetCost x m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have s:=h.pay.pos
  have x:=h.q.hi
  have o:=h.q.hc
  have u6:=h.pay.pole.1
  have u7:=h.q.hv.1
  have v4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have j : 0 ≤ max (T-2) 0 := le_max_right _ _
  have y4 : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨a6,a1⟩:=mixCell
    obtain ⟨m,a3⟩:=jetCell
    rcases nu with l|l;exact p19 Q8 0 hk x h.so h.q.ha l o h.b0 n av s u6 u7 m wax1 a1 a3 lmu j hg;exact p18 Q1 6 h.so hk v4 x l o h.b0 n s uv ut m wax1 a1 a3 lmu j hg
   ·obtain ⟨a6,a1,d,b8⟩:=mixCell
    obtain ⟨m,a3,b3,b6⟩:=jetCell
    rcases nu with l|l;exact p19 Q8 1 hk x h.so h.q.ha l o h.b0 n av s u6 u7 wax3 m hg b8 b6 j wax1;exact p18 Q1 7 h.so hk v4 x l o h.b0 n s uv ut wax3 m hg b8 b6 j wax1
   ·obtain ⟨a6,a1,d,b8⟩:=mixCell
    obtain ⟨m,a3,b3,b6⟩:=jetCell
    rcases nu with l|l;exact p19 Q8 2 hk x h.so h.q.ha m o h.b0 n av s u6 u7 hg l b8 b6 lmu j wax3;exact p18 Q1 8 h.so hk v4 x m o h.b0 n s uv ut hg l b8 b6 lmu j wax3
   ·obtain ⟨a6,a1,d⟩:=mixCell
    obtain ⟨m,a3,b3⟩:=jetCell
    rcases nu with l|l
    ·exact p19 Q8 3 hk x h.so rv l o h.b0 n av s u6 ut b3 cm d re lmu j wax2
    ·have b1:=l
     have a4:=l
     rcases h.vCases with b7|⟨b7,c2,c4,d0,d9,e8⟩
     ·rcases nearDiv53 nuq with b5|⟨b5,c5⟩
      ·exact p18 Q1 9 h.so hk x b7 l o h.b0 n s ut b3 cm d wax0 b5 um j wax2
      ·have c6:=b5
       have e0:=c5
       have e1:=b5
       have e2:=c5
       rcases step53 k (0) with c1|c1;rcases h.uCases with d1|⟨d1,e3,e9,e4,e5⟩;rcases step53 i (0) with d2|d2;exact p17 Q3 10 re u7 hk o h.b0 h.so d1 s ut b3 cm d wax0 c1 d2 j wax2;exact p17 Q3 11 h.so re d1 ie o h.b0 hk s ut b3 cm d wax0 d2 n j wax2;exact p17 Q3 12 um e5 e3 o n ie s e4 c1 b3 cm d wax0 hk j wax2;exact p17 Q3 13 hk re b7 o x s ue ut b3 cm d wax0 c1 n j wax2
     ·have vr:=hv b7
      rcases nearDiv53 nuq with b5|⟨b5,c5⟩
      ·exact p18 Q1 10 h.so hk v4 l o h.b0 x n s uv ut b3 cm d wax0 b5 j wax2
      ·have c6:=b5
       have e0:=c5
       have e1:=b5
       have e2:=c5
       rcases splitGap53 h.q.hp (by decide) (0) with c1|c1;exact vd2 Q9 0 vr n c1;exact p17 Q3 14 c1 ie x o h.b0 h.so s uv ut b3 cm d wax0 hk n j wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with a6|a6;rcases nu with m|m;exact p21 Qb 0 hk x h.so h.q.ha a6 av h.b0 n cm s u6 u7 y2 re y lmu2 m y3 j g0x0;exact p21 Qb 1 cm hk m u7 a6 h.so h.b0 u6 n x un y s re lmu2 y2 av y3 j g0x0;rcases nu with m|m;exact p21 Qb 2 cm hk a6 u7 m h.so h.b0 u6 n x un y2 s lmu re y av y3 j g0x0;exact p20 Qc 0 h.so hk x a6 n h.b0 cm s uv ut y2 rv y lmu2 m ue y3 j g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have m:=h.q.he.2
  have u3:=h.q.hv.1
  have u4:=h.q.hi
  have u5:=h.q.hc
  have u9:=h.q.hL
  have v0:=h.pay.pos
  have v1:=high.w2
  have v2:=h.q.hv.2
  have v3:=h.q.ha
  have v9:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have n : 0 ≤ max (T-2) 0 := le_max_right _ _
  have y4 : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Q6 1 hw j h.b0 v2 u3 h.so v3 wax0 hg
   ·exact vd8 Q6 2 u3 v3 v2 wax0 h.b0 hw h.so j hg
   ·obtain ⟨a6,a1,b2⟩:=mixCell
    obtain ⟨a7,a3,b3⟩:=jetCell
    exact p18 Q1 11 hw u3 ut av la m u5 h.b0 v3 hg j v0 wax1 wax2 b2 b3 n wax0
   ·obtain ⟨a6,a1⟩:=mixCell
    obtain ⟨a7,a3⟩:=jetCell
    rcases splitGap53 h.q.hp (by decide) (460) with l|l;exact p18 Q1 12 l j m u3 v3 u5 h.b0 v0 hg la av ut u9 wax1 a1 a3 n wax0;exact p18 Q1 13 v0 l j u4 m la u5 h.b0 wax0 av hg ut u9 wax1 a1 a3 n
   ·obtain ⟨a6,a1,b2,b8⟩:=mixCell
    obtain ⟨a7,a3,b3,b6⟩:=jetCell
    rcases step53 r (819) with l|l;rcases step53 i (0) with x|x;exact vd8 Q6 3 h.b0 j u3 x v3 h.so hg l wax0;rcases step53 r (818) with s|s;exact vd8 Q6 4 j u3 h.b0 v3 v2 s hg h.so wax0;rcases h.uCases with b7|⟨b7,c2,c4,d0,d9⟩;rcases step53 k (613) with o|o;exact vd6 Qa 0 h.so h.b0 o s v2 u3 wax0;exact p18 Q1 14 m v2 av o x u5 s cm v0 j ut wax1 wax3 b8 b6 n wax0;exact vd8 Q6 5 h.so v2 c4 u3 h.b0 hg j l wax0;rcases h.vCases with x|⟨x,c0,d5,d3,d6,d7⟩;rcases h.uCases with s|⟨s,b9,d8,e6,e7⟩;rcases h.highCash64 high with ⟨b7,c2⟩|b7|⟨b7,c2,c4,d0⟩|⟨b7,c2,c4,d0⟩;rcases splitGap53 h.q.hp (by decide) (409) with o|o;exact vd2 Q9 1 o l m;exact p17 Q3 15 h.so h.b0 cm u5 o m u4 v0 s y4 wax1 wax3 b8 b7 b6 x wax0;rcases splitGap53 h.q.hp (by decide) (409) with o|o;exact vd2 Q9 2 m l o;exact p18 Q1 15 o u4 s h.q.he.1 cm g0x0 x v0 j ut wax1 wax3 b8 b7 b6 n wax0;rcases splitGap53 (remAeps73 a) (by decide) (0) with o|o;exact vd2 Q9 3 o c2 ay;rcases step53 r (820) with c6|c6;exact p18 Q1 16 c6 ut h.so m wax0 u5 h.b0 j hg v0 s c2 wax1 wax3 b8 u3 b6 n;exact p17 Q3 16 ut u4 m c6 wax0 u5 h.b0 cm v0 h.so wax1 wax3 b8 s b6 n x;exact p18 Q1 17 h.so h.pay.floor m c4 u4 u5 u3 hg wax0 s ut wax1 wax3 b8 h.b0 b6 n j;exact p18 Q1 18 hg h.so b9 d8 u5 h.b0 x u4 v0 j um wax1 wax3 b8 m b6 n wax0;rcases step53 r (820) with s|s;exact vd5 Qd 0 d3 c0 s hg j wax0;exact p18 Q1 19 m s u4 uv g0x0 x cm v0 j ut wax1 wax3 b8 c0 b6 n wax0
   ·obtain ⟨a6,a1,b2⟩:=mixCell
    obtain ⟨a7,a3,b3⟩:=jetCell
    exact p18 Q1 20 u3 u4 av la j u5 h.b0 v0 hg m v9 ut u9 wax2 b2 b3 n wax0
   ·obtain ⟨a6,a1,b2,_⟩:=mixCell
    obtain ⟨a7,a3,b3,_⟩:=jetCell
    rcases h.mains60 high with ⟨l,d⟩|⟨l,d,b4,t⟩|⟨l,d,b4,t⟩|⟨l,d,b4,t,c7⟩|⟨l,d,b4,t,c7⟩;exact p18 Q1 21 d av v2 v1 lm g0x0 m cm j y4 wax1 wax2 b2 uv b3 l wax0;rcases splitGap53 h.q.hp (by decide) (340) with x|x;exact vd6 Qa 1 u3 v2 v3 lm hg m x;rcases h.vCases with s|⟨s,b9,d8,e6,e7,g0⟩;rcases step53 k (853) with b7|b7;rcases step53 a (0) with o|o;exact p18 Q1 22 t lm av o j g0x0 b7 cm x v9 un wax1 wax2 b2 b3 n wax0;exact p18 Q1 23 t o s b4 x j g0x0 d cm l ut wax1 wax2 b2 b3 n wax0;rcases step53 p (3394) with o|o;exact p18 Q1 24 t j s b4 o cm g0x0 m b7 l ut wax1 wax2 b2 b3 n wax0;exact p18 Q1 25 b4 j av v3 u4 u5 cm o m v9 s wax1 wax2 b2 b3 n wax0;exact p18 Q1 26 t m v1 s j u5 u4 cm uv ut wax1 wax2 b2 b9 b3 n wax0;rcases h.vCases with x|⟨x,c0,d5,d3,d6,d7⟩;rcases step53 k (853) with s|s;exact vd8 Q6 6 lm x g0x0 m d s j wax0;rcases step53 p (3394) with b7|b7;rcases step53 a (0) with o|o;exact vd9 Qe 0 t s x wax0 o b7 g0x0 b4 m j;exact p18 Q1 27 t j o cm u5 s u4 x l ut wax1 wax2 b2 m b3 n wax0;exact p18 Q1 28 m hg b7 u4 s u5 av v3 j v9 x wax1 wax2 b2 b3 n wax0;exact vd6 Qa 2 u4 b4 v1 m x c0;exact p18 Q1 29 t u3 m j lm g0x0 d cm l ut wax1 wax2 b2 ie b3 n wax0;exact p18 Q1 30 t m cm d j g0x0 u3 lm l ut wax1 wax2 b2 ie b3 n wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a6,a1⟩:=mixCell
     obtain ⟨a7,a3⟩:=jetCell
     rcases h.mains60 high with ⟨l,d⟩|⟨l,d,b4,t⟩|⟨l,d,b4,t⟩|⟨l,d,b4,t,c7⟩|⟨l,d,b4,t,c7⟩;exact p18 Q1 31 d av v2 v1 m g0x0 lm cm j y4 u9 y7 a1 uv a3 l wax0;exact p18 Q5 0 t j u3 m av b4 u5 cm v9 v2 u9 y7 a1 v1 a3 n wax0;rcases h.vCases with x|⟨x,c0,d5,d3,d6,d7⟩;exact p18 Q5 1 t cm v3 lm u5 m u4 x l ut u9 y7 a1 j a3 n wax0;exact vd6 Qa 2 u4 b4 v1 m x c0;exact p18 Q5 2 t u3 m j lm g0x0 d cm l ut u9 y7 a1 ie a3 n wax0;exact p18 Q5 3 t u3 cm d m g0x0 j lm l ut u9 y7 a1 ie a3 n wax0
    ·obtain ⟨a6,a1⟩:=mixCell
     obtain ⟨a7,a3⟩:=jetCell
     rcases h.mains60 high with ⟨l,d⟩|⟨l,d,b4,t⟩|⟨l,d,b4,t⟩|⟨l,d,b4,t,c7⟩|⟨l,d,b4,t,c7⟩;exact p18 Q5 4 d av v2 v1 m g0x0 cm j lm y4 u9 wax1 a1 uv a3 l ge8;exact p18 Q5 5 t j v1 v3 lm b4 u5 cm m av ut u9 wax1 a1 a3 n ge8;exact p18 Q5 6 t m cm high.w5 l u5 v1 u4 uv ut u9 wax1 a1 j a3 n ge8;exact p18 Q5 7 t lm m j d g0x0 u3 cm l ut u9 wax1 a1 ie a3 n ge8;exact p18 Q5 8 t u3 cm d m g0x0 j lm l ut u9 wax1 a1 ie a3 n ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q5 9 av j la g0x1 v1 lm h.b0 m v9 v0 u4 ut u9 y y2 y3 n g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q5 10 av g0x1 la v1 lm j h.b0 m v9 v0 u4 ut u9 y y2 y3 n g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q5 11 av j la v1 g0x1 lm h.b0 m v9 v0 u4 ut u9 y y2 y3 n g0x0

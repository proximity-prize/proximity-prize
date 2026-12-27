import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG256Psi73psiex1098a0n0R
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
def w0:Int:=4052732598491
def w1:Int:=1061072330544
def w2:Int:=1784313757219
def w3:Int:=1321672277925
def w4:Int:=3232439136590
def w5:Int:=47468266272000
def w6:Int:=1898730650880
def w7:Int:=5353716519424
def w8:Int:=33162668806144
def w9:Int:=42114549752576
def wa:Int:=-16612235162189
def wb:Int:=10707433038848
def wc:Int:=949365325440
def wd:Int:=3183216991632
def we:Int:=27808952286720
def wf:Int:=16114816875520
def wg:Int:=30461361165312
def wh:Int:=12158197795473
def wi:Int:=5352941271657
def wj:Int:=3965016833775
def wk:Int:=9493653254400
def wl:Int:=163014238865408
def wm:Int:=55617904573440
def wn:Int:=5696191952640
def wo:Int:=9697317409770
def wp:Int:=16061149558272
def wq:Int:=43039632869376
def wr:Int:=48344450626560
def ws:Int:=17643291555840
def wt:Int:=126343649257728
def wu:Int:=25314670562304
def wv:Int:=22455235767296
def ww:Int:=68354303431680
def wx:Int:=1870838665216
def wy:Int:=3755306119884
def wz:Int:=44326112714878
def wA:Int:=67331757135360
def wB:Int:=36630598064640
def wC:Int:=66325337612288
def wD:Int:=38520713887284
def wE:Int:=9549650974896
def wF:Int:=-3232439136590
def wG:Int:=-28474327631156
def wH:Int:=73500994034688
def wI:Int:=8112098674867
def wJ:Int:=13803816700928
def wK:Int:=35618295791360
def wL:Int:=198898887744000
def wM:Int:=75345277518080
def wN:Int:=134937379302964
def wO:Int:=18315299032320
def wP:Int:=86319063644160
def wQ:Int:=18987306508800
def wR:Int:=28480959763200
def wS:Int:=32229633751040
def wT:Int:=-43039632869376
def wU:Int:=3568627514438
def wV:Int:=56315932374656
def wW:Int:=27926244065280
def wX:Int:=20543561726464
def wY:Int:=632910216960
def wZ:Int:=28611194931712
def w00:Int:=9190275080704
def w01:Int:=27267179978752
def w02:Int:=76825410389760
def w03:Int:=39558648772608
def w04:Int:=26105888416589
def w05:Int:=311887065600000
def w06:Int:=166853713720320
def w07:Int:=350096262174720
def w08:Int:=93254922161152
def w09:Int:=73598791559168
def w0a:Int:=51778429718528
def w0b:Int:=-26105888416589
def w0c:Int:=14175362297344
def w0d:Int:=13633589989376
def w0e:Int:=6329102169600
def w0f:Int:=8821645777920
def w0g:Int:=14240479881600
def w0h:Int:=71732721448960
def w0i:Int:=101712289874046
def w0j:Int:=17088575857920
def w0k:Int:=36474593386419
def w0l:Int:=16058823814971
def w0m:Int:=11895050501325
def w0n:Int:=84304561946164
def w0o:Int:=16612235162189
def w0p:Int:=94936532544000
def w0q:Int:=47066369701737
def w0r:Int:=105306370152960
def w0s:Int:=48812281224960
def w0t:Int:=474682662720
def w0u:Int:=158227554240
def w0v:Int:=28784337936896
def w0w:Int:=142404798816000
def w0x:Int:=23127243243776
def w0y:Int:=4681709042944
def w0z:Int:=16162195682950
def w0A:Int:=20263662992455
def w0B:Int:=5305361652720
def w0C:Int:=8921568786095
def w0D:Int:=6608361389625
def w0E:Int:=237341331360000
def w0F:Int:=69013367518208
def w0G:Int:=938826529971
def w0H:Int:=8057408437760
def w0I:Int:=71129218437120
def w0J:Int:=35866360724480
def w0K:Int:=127406187097088
def w0L:Int:=79054517204480
def w0M:Int:=205558950419712
def w0N:Int:=171566348172800
def w0O:Int:=427486632285440
def w0P:Int:=1214436413726676
def w0Q:Int:=609296408924672
def w0R:Int:=29091952229310
def w0S:Int:=1288848258941440
def w0T:Int:=427214396448000
def w0U:Int:=92511830968320
def w0V:Int:=71436582330624
def w0W:Int:=5118397305088
def w0X:Int:=32448394699468
def w0Y:Int:=10759908217344
def w0Z:Int:=4697594530960
def w10:Int:=10705882543314
def w11:Int:=37198788465588
def w12:Int:=78829891078276
def w13:Int:=69321087582132
def w14:Int:=77288248987052
def w15:Int:=30003131269504
def w16:Int:=11405460840064
def w17:Int:=26924704545536
def w18:Int:=67127580257280
def w19:Int:=71492700646912
def w1a:Int:=76153402913280
def w1b:Int:=45569535621120
def w1c:Int:=7937398036736
def w1d:Int:=99801411688448
def w1e:Int:=13482348044288
def w1f:Int:=32080018473728
def w1g:Int:=-35027449988429
def w1h:Int:=99215528572800
def w1i:Int:=16429511771392
def w1j:Int:=6090841580160
def w1k:Int:=73660859304960
def w1l:Int:=3164551084800
def w1m:Int:=25316408678400
def w1n:Int:=7846260127744
def w1o:Int:=19962692158976
def w1p:Int:=19659313985280
def w1q:Int:=17708409140096
def w1r:Int:=4315953182208
def w1s:Int:=33662557716992
def w1t:Int:=345276254576640
def w1u:Int:=-81624930994305
def w1v:Int:=10369837608960
def w1w:Int:=66455572780800
def w1x:Int:=82440154487808
def w1y:Int:=98554971363328
def w1z:Int:=111193795593728
def w1A:Int:=89085363821364
def w1B:Int:=9502268082636
def w1C:Int:=169031899474688
def w1D:Int:=49921712620800
def w1E:Int:=32122299116544
def w1F:Int:=41168794204160
def w1G:Int:=157730093539840
def w1H:Int:=-7118581907789
def w1I:Int:=279712992923648
def w1J:Int:=234952995749301
def w1K:Int:=41442542276096
def w1L:Int:=8245923303424
def w1M:Int:=4122961651712
def w1N:Int:=9275309123328
def w1O:Int:=15859780510464
def w1P:Int:=40753559716352
abbrev C0:List FQ.C:=[⟨[r24,r1o],[1,1]⟩,⟨[r1o,r24],[1,1]⟩,⟨[rqr,rqs],[1,1]⟩]
theorem Q6:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:List FQ.C:=[⟨[r24,r5y,r8n],[1,2,1]⟩]
theorem Qe:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:List FQ.C:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[rg4,rho],[-1,1]⟩,⟨[r0s,r7h],[1,-1]⟩,⟨[r0s,r9R],[1,1]⟩,⟨[r99,r0s],[-1,1]⟩,⟨[r99,r7h],[1,-1]⟩,⟨[r99,r9R],[1,1]⟩,⟨[r0s,rbL],[1,1]⟩,⟨[r8B,rbL],[1,1]⟩,⟨[r0s,r9a],[1,1]⟩,⟨[r8B,r9a],[1,1]⟩,⟨[r7h,r9a],[1,1]⟩,⟨[r0s,r9b],[1,1]⟩,⟨[r8B,r9b],[1,1]⟩,⟨[r7h,r9b],[1,1]⟩]
theorem Q2:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:List FQ.C:=[⟨[rhA,rqt,r4w,rqu,r47,rfe,rqv],[10,1,10,2,-6,12,-6]⟩,⟨[r75,r95,rvp,rch,rfe,rfS,rvq],[10,-6,10,2,12,-6,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem Qc:WidePrice73.allOkay73 6 C3=true:=by decide +kernel
abbrev C4:List FQ.C:=[⟨[r2,r27,rfA,rl7,rfB,rg5,rfC,rg],[3,3,1,9,1,6,-1,5]⟩,⟨[r44,r47,r0w,rhX,rcq,rc5,rne,rj],[-1,-5,-1,1,2,1,3,3]⟩]
theorem Qd:WidePrice73.allOkay73 7 C4=true:=by decide +kernel
abbrev C5:List FQ.C:=[⟨[r2m,r5e,r3,r5w,r27,r7,r5x,r2,rhp],[2,4,1,1,43,2,1,51,-1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rhq,r9B],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rhr,r3,r6o,r6w,r6x,rbM],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r2,r4D,rg,r1r,rqw,rfv,r9B,ra7,rnZ],[2,-6,14,6,10,2,12,6,1]⟩,⟨[r44,r8,rc5,r7,rbp,r3,rcq,riR,riS],[-4,56,24,4,8,8,8,20,-1]⟩,⟨[rb2,rU,rl8,r54,rc1,riT,rcE,rnh],[4,6,8,14,6,12,12,-3]⟩]
theorem Q8:WidePrice73.allOkay73 8 C5=true:=by decide +kernel
abbrev C6:List FQ.C:=[⟨[rlc,r8f,r4w,rg,r8,rd4,r2O,r9S,ra7,rek],[10,-6,10,14,6,2,2,12,6,1]⟩,⟨[rlu,r8f,rd4,r8,rlv,r2O,rek,r9S,rg,rlw],[6,-6,2,6,16,2,1,12,14,6]⟩,⟨[r2m,rap,rvr,r7,r2,r27,rnx,rvs,rvt,rvu],[2,6,10,2,14,6,12,-6,10,1]⟩,⟨[rve,ra,r9v,r75,rvf,r3,rbM,rvg,rg,rvh],[2,4,8,8,-6,4,12,10,8,1]⟩,⟨[r9N,rey,rez,r1,riU,ra3,r43,rnj,rnk,rnl],[1,25,42,42,50,15,20,2,5,-10]⟩,⟨[rk5,rvi,rqp,rr,rvj,riU,rU,r43,rvk,rvl],[8,412,76,164,8,152,168,336,23,16]⟩]
theorem Qa:WidePrice73.allOkay73 9 C6=true:=by decide +kernel
abbrev C7:List FQ.C:=[⟨[r4R,r0F,rx,r6,rc,r1,r2,r5,ry,ro,rh,rF,r1b,r0],[1,wG,wv,wr,w8,w4,ww,w6,w7,w0,w1,w2,w3,w5]⟩,⟨[r4R,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,wG,wv,wr,w8,w4,ww,w6,w5,w0p,w0,w1,w2,w3,w9]⟩,⟨[r4R,r0F,rx,r6,rc,r1,r2,r5,ry,ro,rh,rF,r1F,r0],[1,wG,wv,wr,w8,w4,ww,w6,w7,w0,w1,w2,w3,w5]⟩,⟨[r4R,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r1F],[1,wG,wv,wr,w8,w4,ww,w6,w5,w0p,w9,w0,w1,w2,w3]⟩,⟨[r4R,r0F,rx,r6,rc,r1,r2,r5,ry,ro,rh,r5B,r1b,r0],[1,wG,wv,wr,w8,w4,ww,w6,w7,w0,w1,w2,w3,w5]⟩,⟨[r4R,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r5B,r1b],[1,wG,wv,wr,w8,w4,ww,w6,w5,w0p,w9,w0,w1,w2,w3]⟩,⟨[r4R,r0F,rx,r6,rc,r1,r2,r5,ry,ro,rh,r5B,r1F,r0],[1,wG,wv,wr,w8,w4,ww,w6,w7,w0,w1,w2,w3,w5]⟩,⟨[r4R,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r5B,r1F],[1,wG,wv,wr,w8,w4,ww,w6,w5,w0p,w9,w0,w1,w2,w3]⟩,⟨[r4R,ru,rk,rc,r1,r6,re,r0d,rb,r1e,r0o,r1B,r5B,r0e,r0,rV],[1,wV,wV,ws,w4,w15,w16,wW,wX,wY,w0,w1,w2,w3,w17,-13447684077389]⟩,⟨[r4R,ru,rk,rc,r1,r6,re,r0d,rb,r1e,r0o,r1B,r5B,r1F,r0,rV],[1,wV,wV,ws,w4,w15,w16,wW,wX,wY,w0,w1,w2,w3,w17,-13447684077389]⟩,⟨[r4R,r1e,ru,rc,r1,r6,re,r0d,rb,r0o,rqx,r60,rk,r3D,r0,r6p],[1,wY,wV,ws,w4,w15,w16,wW,wX,w0,w1,w2,wV,w3,w17,13447684077389]⟩,⟨[r4R,rk,r0n,r1,r2,r0b,r5,ri,rb,r0o,r1V,r0u,r0J,r3D,r0,r7i],[3,w05,w06,wo,w07,w08,wn,w09,wp,wh,wd,wi,w0a,wj,wt,w0q]⟩,⟨[r4R,rk,r0n,r1,r2,r0b,r5,ri,rb,r0o,r1V,r0u,r0J,r1F,r0,r7i],[3,w05,w06,wo,w07,w08,wn,w09,wp,wh,wd,wi,w0a,wj,wt,w0q]⟩,⟨[r4R,rk,r0n,r1,r2,r0b,r5,ri,rb,r0o,r1V,r5B,r0J,r3D,r0,r7i],[3,w05,w06,wo,w07,w08,wn,w09,wp,wh,wd,wi,w0a,wj,wt,w0q]⟩,⟨[r4R,rk,r0n,r1,r2,r0b,r5,ri,rb,r0o,r1V,r5B,r0J,r1F,r0,r7i],[3,w05,w06,wo,w07,w08,wn,w09,wp,wh,wd,wi,w0a,wj,wt,w0q]⟩,⟨[r4R,rk,r0n,r1,r2,r0b,r5,ri,rb,r0o,r1V,rqy,r0J,rqz,r0,r8s],[3,w05,w06,wo,w07,w08,wn,w09,wp,wh,wd,wi,w0a,wj,wt,41713428430080]⟩]
theorem Q5:WidePrice73.allOkay73 16 C7=true:=by decide +kernel
abbrev C8:List FQ.C:=[⟨[r4R,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,r0o,r1B,r0Y,r0e,r0I,rV],[1,w6,w18,w19,wk,wO,w4,w1a,w1b,w5,wO,w0,w1,w2,w3,w1c,w0b]⟩,⟨[r4R,r1e,rn,rk,rc,r4,r1,r1H,ri,r3,r0o,r1B,r0Y,r2,r0e,r0,rV],[1,wY,wP,w1d,ws,wX,w4,wP,wW,w1e,w0,w1,w2,w1f,w3,w5,w1g]⟩,⟨[r4R,r2x,r6,r7,r1,ru,r8,r4,r9,r0o,r1B,r0Y,rn,r0e,r0,rV],[1,wc,w1h,w1i,w4,w1j,ws,w8,we,w0,w1,w2,wk,w3,w5,wa]⟩,⟨[r4R,r8,r6,r3,r1,r4,r1v,r7,r9,r0o,r1B,r0Y,rn,r0e,r0,rV],[1,ws,w0r,w0s,w4,w8,wc,wZ,we,w0,w1,w2,wk,w3,w5,wa]⟩,⟨[r4R,rn,r1K,r3,r6,r1,r4,rc,r9,r0o,r1B,r0Y,r8,r0e,r0,rV],[1,wk,wc,6025723995904,wA,w4,wQ,w0c,w0d,w0,w1,w2,wv,w3,w5,wa]⟩,⟨[r4R,r00,r1p,r3,r2,r1,r4,r6,rc,r9,r0o,r1B,r0Y,r8,r0e,r0,rV],[1,w0t,w0t,3652310682304,wk,w4,wQ,wA,w0c,w0d,w0,w1,w2,31948889021696,w3,w5,wa]⟩,⟨[r4R,r1w,r6,r3,r1,r4,rn,rc,r9,r0o,r1B,r0Y,r8,r0e,r0,rV],[1,w0u,wA,w00,w4,wQ,w0e,w0c,w0d,w0,w1,w2,wv,w3,w5,wa]⟩,⟨[r4R,r1t,r6,rn,r3,r1,r4,rc,r9,r0o,r1B,r0Y,r8,r0e,r0,rV],[1,79113777120,w1k,w1l,w00,w4,w1m,w1n,w1o,w0,w1,w2,w0v,w3,w5,wa]⟩,⟨[r4R,r2,r4,r3,r7,r1,r2N,r1v,r8,r9,r0o,r1B,r0Y,r6,r0e,r0,rV],[1,wk,w8,w0s,wZ,w4,wk,wc,ws,we,w0,w1,w2,w0r,w3,w5,wa]⟩,⟨[r4R,r2,r1K,r3,r2N,r8,r1,r4,rc,r7,r0o,r1B,r0Y,r6,r0e,r0,rV],[1,wk,wc,w1p,wk,w0f,w4,w7,we,w01,w0,w1,w2,wA,w3,w5,wa]⟩,⟨[r4R,r00,r1p,r2,r8,r1,r4,r3,rc,r7,r0o,r1B,r0Y,r6,r0e,r0,rV],[1,w0t,w0t,wk,wO,w4,w7,17285900671680,we,w01,w0,w1,w2,wA,w3,w5,wa]⟩,⟨[r4R,r1w,r2N,r3,r8,r1,r4,r2,rc,r7,r0o,r1B,r0Y,r6,r0e,r0,rV],[1,w0u,w0e,22823865070080,w0f,w4,w7,w0e,we,w01,w0,w1,w2,wA,w3,w5,wa]⟩,⟨[r4R,r1t,r2N,r2,r3,r0S,r1,r4,rc,r9,r0o,r1B,r0Y,r6,r0e,r0,rV],[3,237341331360,67062329128192,67062329128192,27570825242112,w0v,wo,18380550161408,81107456257024,2319400603136,wh,wd,wi,163413902041088,wj,w0w,-49836705486567]⟩,⟨[r4R,r2y,r9,rx,r6,r1,r0S,rc,r4,r0o,r1B,r0Y,r0e,r0,rV],[1,wc,w0x,w1q,w02,w4,w0g,w0y,wR,w0,w1,w2,w3,w5,wa]⟩,⟨[r4R,rn,r7,r8,r1,r1v,r3,r4,r9,r0o,r1B,r0Y,r6,r0e,r0,rV],[1,wk,wZ,ws,w4,wc,w0s,w8,we,w0,w1,w2,w0r,w3,w5,wa]⟩,⟨[r4R,r1K,r6,r8,r3,r1,rn,rc,r4,r7,r0o,r1B,r0Y,r0e,r0,rV],[1,wc,wA,w0f,w1p,w4,wk,we,w7,w01,w0,w1,w2,w3,w5,wa]⟩,⟨[r4R,r02,r1p,r3,r8,r1,r6,r2,rc,r4,r9,r0o,r1B,r0Y,r0e,r0,rV],[11,2848095976320,7594922603520,146979016617344,322956819475456,35556830502490,816598554524160,wR,79979759235584,284809597632000,225918715918336,44580058583401,11671795635984,19627451329409,14538395057175,522150928992000,-182734586784079]⟩,⟨[r4R,r1w,r3,r8,r1,r6,rn,rc,r4,r9,r0o,r1B,r0Y,r0e,r0,rV],[1,w0u,w00,wv,w4,wA,w0e,w0c,wQ,w0d,w0,w1,w2,w3,w5,wa]⟩,⟨[r4R,r1t,r3,r6,r1,rn,r8,rc,r4,r9,r0o,r1B,r0Y,r0e,r0,rV],[1,79113777120,w00,w1k,w4,w1l,w0v,w1n,w1m,w1o,w0,w1,w2,w3,w5,wa]⟩,⟨[r4R,r02,r1e,r3,r2,r1,r0w,rg,r4,rc,r0o,r1B,r0Y,r0r,r0e,r0,rV],[5,w1r,287248963328,366856020487680,357700147322624,w0z,-915104866826240,1448639550726144,w1s,865088030576640,w0A,w0B,w0C,w1t,w0D,w0E,w1u]⟩,⟨[r4R,r1v,r3,r1,r8,rn,r7,r4,r9,r0o,r1B,r0Y,r6,r0e,r0,rV],[1,wc,w0s,w4,ws,wk,wZ,w8,we,w0,w1,w2,w0r,w3,w5,wa]⟩,⟨[r4R,r1K,r3,r8,rn,r1,rc,r6,r4,r7,r0o,r1B,r0Y,r0e,r0,rV],[1,wc,w1p,w0f,wk,w4,we,wA,w7,w01,w0,w1,w2,w3,w5,wa]⟩,⟨[r4R,r09,r1p,rc,r1,r6,r8,r4,r9,r0o,r1B,r0Y,r3,r0e,r0,rV],[1,284809597632,664555727808,w0y,w4,w02,31948889021696,wR,w0x,w0,w1,w2,12196598611264,w3,w5,wa]⟩,⟨[r4R,r1w,r8,rc,rn,r1,r6,r4,r9,r0o,r1B,r0Y,r3,r0e,r0,rV],[1,w0u,wv,w0c,w0e,w4,wA,wQ,w0d,w0,w1,w2,w00,w3,w5,wa]⟩,⟨[r4R,r1t,r6,r3,rn,r1,r8,r4,r9,r0o,r1B,r0Y,rc,r0e,r0,rV],[1,79113777120,w1k,w00,w1l,w4,w0v,w1m,w1o,w0,w1,w2,w1n,w3,w5,wa]⟩,⟨[r4R,r09,r6,rk,r0j,re,r1,r2,r9,r4,r0o,r1B,r0Y,r0r,r0e,r0,rV],[1,wc,w1v,88845690963840,169541743626240,53428872683648,w4,208730136428288,we,w8,w0,w1,w2,w1w,w3,w5,wa]⟩,⟨[r4R,ru,r7,r12,r8,r1,r6,re,rb,rc,r14,r0o,r1B,r0Y,r1F,r0I,rV],[1,w18,w19,wk,wO,w4,w1a,w1b,w5,wO,w6,w0,w1,w2,w3,w1c,w0b]⟩,⟨[r4R,rn,rk,rc,r4,r1,r1H,ri,r3,r1e,r0o,r1B,r0Y,r2,r1F,r0,rV],[1,wP,w1d,ws,wX,w4,wP,wW,w1e,wY,w0,w1,w2,w1f,w3,w5,w1g]⟩,⟨[r4R,r6,r7,r1,ru,r8,r4,r9,r2x,r0o,r1B,r0Y,rn,r1F,r0,rV],[1,w1h,w1i,w4,w1j,ws,w8,we,wc,w0,w1,w2,wk,w3,w5,wa]⟩,⟨[r4R,rc,r7,r6,r1,r2,rj,r4,rg,r00,r0o,r1B,r0Y,rn,r1F,r0,rV],[1,wm,6935858516992,29357144117760,w4,wQ,w0g,w7,wm,wc,w0,w1,w2,wR,w3,w5,wa]⟩,⟨[r4R,r9,rx,r6,r1,r0S,rc,r4,r2y,r0o,r1B,r0Y,r1F,r0,rV],[1,w0x,w1q,w02,w4,w0g,w0y,wR,wc,w0,w1,w2,w3,w5,wa]⟩,⟨[r4R,r1e,rk,rc,r4,r1,rn,rg,r3,r02,r0o,r1B,r0Y,r2,r1F,r0,rV],[5,287248963328,466000151480320,174535521423360,w1s,w0z,w1t,67534532419584,142303662814720,w1r,w0A,w0B,w0C,478424044226304,w0D,w0E,w1u]⟩]
theorem Q0:WidePrice73.allOkay73 17 C8=true:=by decide +kernel
abbrev C9:List FQ.C:=[⟨[r4R,r6,rk,rc,r4,r1,rn,rg,r3,r09,r0o,r1B,r0Y,r2,r1F,r0,rV],[1,w1v,w0F,wB,w7,w4,w1w,ws,16798274619008,wc,w0,w1,w2,w0F,w3,w5,wa]⟩,⟨[r4R,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,r0o,r9d,r60,r3D,r0I,r3j],[1,w6,w18,w19,wk,wO,w4,w1a,w1b,w5,wO,w0,w1,w2,w3,w1c,w0b]⟩,⟨[r4R,r1e,rn,rk,rc,r4,r1,r1H,ri,r3,r0o,r9d,r60,r2,r3D,r0,r3j],[1,wY,wP,w1d,ws,wX,w4,wP,wW,w1e,w0,w1,w2,w1f,w3,w5,w1g]⟩,⟨[r4R,r2x,r6,r7,r1,ru,r8,r4,r9,r0o,r9d,r60,rn,r3D,r0,r3j],[1,wc,w1h,w1i,w4,w1j,ws,w8,we,w0,w1,w2,wk,w3,w5,wa]⟩,⟨[r4R,r00,rc,r7,r6,r1,r2,rj,r4,rg,r0o,r9d,r60,rn,r3D,r0,r3j],[1,wc,wm,6935858516992,29357144117760,w4,wQ,w0g,w7,wm,w0,w1,w2,wR,w3,w5,wa]⟩,⟨[r4R,r2y,r9,rx,r6,r1,r0S,rc,r4,r0o,r9d,r60,r3D,r0,r3j],[1,wc,w0x,w1q,w02,w4,w0g,w0y,wR,w0,w1,w2,w3,w5,wa]⟩,⟨[r4R,r02,r1e,rk,rc,r4,r1,rn,rg,r3,r0o,r9d,r60,r2,r3D,r0,r3j],[5,w1r,287248963328,466000151480320,174535521423360,w1s,w0z,w1t,67534532419584,142303662814720,w0A,w0B,w0C,478424044226304,w0D,w0E,w1u]⟩,⟨[r4R,r09,r6,rk,rc,r4,r1,rn,rg,r3,r0o,r9d,r60,r2,r3D,r0,r3j],[1,wc,w1v,w0F,wB,w7,w4,w1w,ws,16798274619008,w0,w1,w2,w0F,w3,w5,wa]⟩,⟨[r3l,r2,r1c,rf,r2z,r1,re,r5,rb,rI,rdd,r51,ri,r2F,r0,r0i],[1,120132733150208,wm,wb,wr,w4,96688901253120,w6,w7,w0,w1,w2,wm,w3,w9,69482656123006]⟩,⟨[r3l,rd,r6Y,rf,r2,re,r1,ra,r1c,r5,ri,rb,rI,rdd,r1P,r2F,r0,r0i],[1,wf,2244390461661,wb,w03,wS,w4,wf,w0h,w6,wm,w7,w0,w1,w2,w3,w9,w0i]⟩,⟨[r3l,rd,rV,re,r2,r1,ra,rf,r1c,r5,ri,rb,rI,r6s,r1P,r2F,r0,r0i],[1,wf,w0G,wS,w03,w4,wf,wb,w0h,w6,wm,w7,w0,w1,w2,w3,w9,w0i]⟩,⟨[r3l,r5,rd,rf,r7u,r33,ra,r04,r2,ri,rb,rh,rjk,r1P,r1,r2F,r0,rnA],[1,w6,wf,42937066789888,wS,39503087697920,wf,2250065325954,111291370221568,wm,w7,w0,w1,w2,982373810636,w3,w9,2244390461661]⟩,⟨[r3l,rq,r5F,r3,rr,r0M,r8,r2,r5,ry,raf,r04,raQ,rcv,r1n,r0,r84],[1,wy,w0H,wb,wl,wD,30512644205056,35191634625536,w6,w7,w3,w4,w2,w0,w8,w5,w1]⟩,⟨[r3l,rq,r5F,r3,rN,rr,r0M,r2,r5,rb,rg,raf,r04,raQ,rcv,r8,r84],[1,wy,w0H,wb,w9,wl,wD,ww,w6,w5,wZ,w3,w4,w2,w0,63675313011200,w1]⟩,⟨[r3l,rd,rq,r0M,ra,r2,rf,r5,ri,r4,raf,r04,raQ,rcv,r0Z,r0w,r0,r84],[1,wf,wy,wD,wf,79061736470528,wb,w6,wm,w7,w3,w4,w2,w0,w0h,-111235809146880,w5,w1]⟩,⟨[r3l,rlx,r5,rU,rly,r7j,r0M,ra,rr,rd,r04,ry,rI,r60,r3D,r0R,r0,r2],[1,wb,w6,wC,w1x,w0G,wD,wf,w1y,wf,w4,w7,w0,w1,w2,w3,w5,ww]⟩,⟨[r3l,rbQ,r3,r7j,r5,r2,r0M,ra,rr,rU,r04,ry,rI,r60,r3D,rd,r0R,r0],[1,w0h,w1x,w0G,w6,ww,wD,wf,w1y,wC,w4,w7,w0,w1,w2,wf,w3,w5]⟩,⟨[r3l,r5,r3,rd,rr,r0M,rl9,r0d,ra,r2,ry,rI,r5B,r1F,r04,r35,r0,r4W],[1,w6,w1x,wf,w1y,wD,w0h,wC,wf,ww,w7,w0,w1,w2,w4,w3,w5,w0G]⟩]
theorem Q4:WidePrice73.allOkay73 17 C9=true:=by decide +kernel
abbrev C10:List FQ.C:=[⟨[r3l,r2i,r1O,r3,rd,r7,r1,ra,r2,rp,r5,rb,rg,rI,rdd,r51,r2F,r0,r0i],[1,3144567926016,wq,wb,wg,wx,w4,wg,wu,wq,w6,w7,wH,w0,w1,w2,w3,w9,wz]⟩,⟨[r3l,rd,r2i,r7,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rI,rdd,r1P,r2F,r0,r0i],[1,wg,4928881683235,wx,wb,wu,w4,wg,wq,wq,w6,w7,wH,w0,w1,w2,w3,w9,wz]⟩,⟨[r3l,rd,rV,r7,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rI,r6s,r1P,r2F,r0,r0i],[1,wg,wI,wx,wb,wu,w4,wg,wq,wq,w6,w7,wH,w0,w1,w2,w3,w9,wz]⟩,⟨[r3l,r1q,r0q,rf,rj,r7u,r33,rp,r04,r2,ri,rb,rI,rjk,r1P,r2F,r0,r6p],[1,w0I,w6,w1z,w1A,w1B,wD,w6,w4,w1C,w1D,w7,w0,w1,w2,w3,w9,14099260201181]⟩,⟨[r3l,r1q,r0q,rf,rp,rj,r7u,r33,rb,r04,ri,r2,rI,r1W,r1P,r2F,r0,rfc],[1,w0I,w6,w1z,w6,w1A,w1B,wD,w7,w4,w1D,w1C,w0,w1,w2,w3,w9,10916043209549]⟩,⟨[r3l,r1q,r0q,rf,rp,rj,r7u,r33,ri,r04,r2,rb,rI,r6s,r1P,r2F,r0,r5i],[1,w0I,w6,w1z,w6,w1A,w1B,wD,w1D,w4,w1C,w7,w0,w1,w2,w3,w9,10916043209549]⟩,⟨[r3l,rd,rq,re,r2,rT,r1,ra,rf,r5,ri,rb,rht,rjl,r3D,r2F,r9F,r0,r0i],[1,wf,wy,wS,w03,w0J,w4,wf,wb,w6,wm,w7,31813628125989,w1,w2,w3,w0,w9,w0i]⟩,⟨[r3l,rd,rq,re,r2,rT,r1,ra,rf,r5,ri,rb,rd0,rhu,r0i,r1F,r0R,r0,rcw],[1,wf,wy,wS,w03,w0J,w4,wf,wb,w6,wm,w7,w1,w0J,w0i,w2,w3,w9,w0]⟩,⟨[r3l,rd,rq,re,r2,rcs,r1,ra,rf,r5,ri,rb,r0i,rT,r1F,r0R,r9F,r0,r84],[1,wf,wy,wS,w03,31813628125989,w4,wf,wb,w6,wm,w7,w0i,w0J,w2,w3,w0,w9,w1]⟩,⟨[r3l,r5W,rp,r7,rb,rf,rd,r1,ra,rX,r0i,rm,r5,rh,rqA,r1P,r0R,r0,r3j],[3,90055259002880,wm,108322235482112,wp,w1E,w0K,wo,w0K,91512045835264,169000441745786,-147129950408704,wn,wh,wd,wi,wj,wt,42347347825177]⟩,⟨[r3l,r2,rd,r0d,rr,r7j,r1,ra,r5,r3w,r0i,rm,ry,rI,r60,r3D,r3,r0R,r0],[1,wu,wg,wC,w1F,wI,w4,wg,w6,wq,wz,wT,w7,w0,w1,w2,wb,w3,w5]⟩,⟨[r3l,rbQ,r0q,r7j,ri,r0w,r2,r0M,r04,rm,ry,rI,r60,r3D,r28,r0R,r0,rf],[1,190281418844160,w6,-10916043209549,wC,-106198681280768,260725686414848,180779150761524,w4,w0I,w7,w0,w1,w2,69230487786240,w3,w5,202887582533888]⟩,⟨[r3l,rN,rm,rb,rd,r3,r2,r1,ra,r5,r0i,rg,r7,rI,r60,r3D,r0R,rp,r7j],[1,w9,wT,w5,wg,wb,wu,w4,wg,w6,wz,w1G,wx,w0,w1,w2,w3,wq,wI]⟩,⟨[r3l,rqB,r5,rp,rU,r1E,r1,ra,rr,rqC,r0i,rm,ry,rh,r0Y,r0e,r2F,r0,raJ],[1,46315484807168,w6,10004926402560,36310558404608,29174688514560,w4,58349377029120,36310558404608,39882121553408,36606076810366,-39179614917120,w7,w0,w1,w2,w3,w5,7468762349491]⟩,⟨[r3l,ro0,rm,r5,r1,ra,rp,r0i,ri,r2,rf,ry,rh,r0Y,r0e,rd,r2F,r0,raJ],[1,35868063779840,-21518794601472,w6,w4,23287748409344,21518794601472,1284436179070,1768953807872,93411005648896,46575496818688,w7,w0,w1,w2,23287748409344,w3,w5,4525292296883]⟩,⟨[r3l,ra,rm,rd,r3,r2,r1,rN,r5,r0i,rb,rg,r7,rh,r0Y,r0e,r2F,rp,raJ],[1,wg,wT,wg,wb,wu,w4,w9,w6,wz,w5,w1G,wx,w0,w1,w2,w3,wq,wI]⟩,⟨[r3l,r5,r6h,rf,rm,r1,rg6,rX,r0i,re,rp,ry,rI,r5B,r1F,r35,r0,r4W],[3,wn,772813641158656,w1E,-83426856860160,wo,228460208739840,17101519247872,41594254648698,390595079867392,wC,wp,wh,wd,wi,wj,w0w,35759306461593]⟩,⟨[r3l,rm,r3,r5,rae,r2,r0M,rU,r04,rr,ry,rI,r5B,r1F,r3G,r35,r0,r4W],[1,wr,wl,w6,152306805826560,116698754058240,135209615140404,wC,w4,wl,w7,w0,w1,w2,wr,w3,w5,w1H]⟩,⟨[r3l,ry,rm,r3,rd,r2,r1,ra,r0i,r5,rU,r9s,rI,r5B,r1F,rr,r35,r0,r4W],[1,w7,wT,wb,wg,wu,w4,wg,wz,w6,wC,wq,w0,w1,w2,w1F,w3,w5,wI]⟩,⟨[r3l,r0q,rj,rm,rd,re,r1,ra,r8S,r0i,rU,ry,rI,r5B,r1F,r7,r35,r0,r4W],[1,w6,436777471512832,-222793086950400,172871374329600,11392383905280,w4,172871374329600,224691817601280,403833020876926,wC,w7,w0,w1,w2,315171824756992,w3,w5,75519643955251]⟩,⟨[r3l,ra,rm,r5,r3w,r2,r1,rd,rla,r0i,r0d,ry,rI,r5B,r1F,rr,r35,r0,r4W],[5,wl,-247320463463424,wk,247320463463424,94451053694976,w0z,wl,53537165194240,285875161807478,331626688061440,26768582597120,w0A,w0B,w0C,wl,w0D,w0E,45914209893759]⟩,⟨[r3l,r04,rm,rae,r5,rf,r0M,r28,r2,ri,ry,rI,r5B,r1F,r0w,r35,r0,r4W],[1,w4,wr,152306805826560,w6,wl,135209615140404,wr,w1I,wC,w7,w0,w1,w2,-66325337612288,w3,w5,w1H]⟩,⟨[r3l,rd,r2,rb,r3,rm,r1,ra,r5,r0i,rN,rg,r7,rI,r5B,r1F,r35,rp,r4W],[1,wg,wu,w5,wb,wT,w4,wg,w6,wz,w9,w1G,wx,w0,w1,w2,w3,wq,wI]⟩,⟨[r3l,r1C,rp,r2,rH,rE,r0M,rf,r04,rm,rb,rh,r1W,r0E,ri,r0R,r0I,r4r],[9,w0j,w0L,w0M,w0N,w0O,w0P,w0Q,w0R,w0S,w0T,w0k,wE,w0l,w0U,w0m,w0V,-234952995749301]⟩,⟨[r3l,rm,rct,riW,re,rg7,r0M,r04,rhx,r4O,r4,r9,rh,r1W,r0E,r0R,r0,r4r],[3,w1I,591548284963840,414392633967616,209329723672576,1038114991607808,674988127509148,wo,wn,w1I,99488006418432,83426856860160,wh,wd,wi,wj,w0w,-124953904215271]⟩,⟨[r3l,r13,rct,rvn,rp,rj,r0i,r1,rbO,rm,r4,rg,rh,r1W,r0E,r0R,r0,r4r],[7,19449792343040,2281869858962432,25608470129920,1141099672057856,2206917827690496,1600931426087794,22627073956130,2063004596734976,-946601748627456,37476015635968,3033973684159488,28369128189437,7427506313808,12490196300533,9251705945475,332277863904000,271423152398821]⟩,⟨[r3l,rm,rct,rp,rX,r4O,r0M,r04,rnY,rg7,r4,rr,rh,r1W,r0E,r0R,r0,r4r],[1,-10004926402560,w0K,18539301524480,49815001907200,58349377029120,18510861082164,w4,w6,104664861836288,w7,86125560311808,w0,w1,w2,w3,w5,w1H]⟩,⟨[r3l,r13,rm,rr,r3,r2,r0M,r1Q,r04,r4,r9,rh,r1W,r0E,raK,r0R,r0,r4r],[1,wc,47906358449280,wl,47338031103488,w02,134333430785844,38412705194880,w4,w8,we,w0,w1,w2,75043303259520,w3,w5,wa]⟩,⟨[r3l,r13,rf,r0w,rm,r0M,r2,r04,raK,ri,r4,rh,r1W,r0E,r28,r0R,r0,r4r],[1,wc,200988851883008,-93592517591040,wP,211158841175604,277814262272768,w4,190281418844160,wm,w7,w0,w1,w2,w02,w3,w5,wa]⟩,⟨[r3l,r29,rm,rdT,r04,r0M,rbO,rj,rr,r4,r9,rh,r1W,r0E,r2,r0R,r0,r4r],[1,wc,-18315299032320,w0f,w4,1890115822644,123621669185280,w01,182001545374208,w8,we,w0,w1,w2,114800023407360,w3,w5,14293182134131]⟩,⟨[r3l,rbO,r0i,rnY,r2,r8S,r1,rp,rX,rm,r4,rr,rh,r1W,r0E,r0R,r0,r4r],[1,84183977692416,19218468068990,w6,w0K,w7,w4,18539301524480,6592792502528,-30485810546432,w7,149828653860352,w0,w1,w2,w3,w5,13927412515315]⟩,⟨[r3l,r0K,r2,r3,rm,rE,r0M,r0L,r04,r4,r9,rh,r1W,r0E,rf,r0R,r0,r4r],[1,w6,wJ,wK,wL,wM,wN,wB,w4,w8,we,w0,w1,w2,wl,w3,w5,w0b]⟩]
theorem Q1:WidePrice73.allOkay73 18 C10=true:=by decide +kernel
abbrev C11:List FQ.C:=[⟨[r3l,r0K,r3,r04,r0L,rm,r0M,r2,rE,r4,r9,rh,r1W,r0E,rf,r0R,r0,r4r],[1,w6,wK,w4,wB,wL,wN,wJ,wM,w8,we,w0,w1,w2,wl,w3,w5,w0b]⟩,⟨[r3l,r1C,rp,r2,rH,rf,r0M,rE,r04,rm,rb,rI,r6O,r1P,ri,r2F,r0I,r5i],[9,w0j,w0L,w0M,w0N,w0Q,w0P,w0O,w0R,w0S,w0T,w0k,wE,w0l,w0U,w0m,w0V,w1J]⟩,⟨[r3l,r13,rm,r2,r1Q,rE,r3,r0M,r04,r4,r9,rI,r6O,r1P,rH,r2F,r0,r5i],[1,wc,w1K,w1L,w1M,w1N,w1O,w0n,w4,w8,we,w0,w1,w2,w1P,w3,w5,w0o]⟩,⟨[r3l,r29,r04,rX,rE,r0M,r2,r40,rr,r4,r9,rI,r6O,r1P,rm,r2F,r0,r5i],[3,2848095976320,wo,26464937333760,123621669185280,252913685838492,1415148832256,13940043083008,559944679205632,99488006418432,83426856860160,wh,wd,wi,315919110458880,wj,w0w,49836705486567]⟩,⟨[r3l,r0K,r2,r3,rm,rE,r0M,r0L,r04,r4,r9,rI,r6O,r1P,rf,r2F,r0,r5i],[1,w6,wJ,wK,wL,wM,wN,wB,w4,w8,we,w0,w1,w2,wl,w3,w5,w04]⟩,⟨[r3l,r0K,r2,r04,r0L,r3,r0M,rm,rE,r4,r9,rI,r6O,r1P,rf,r2F,r0,r5i],[1,w6,wJ,w4,wB,wK,wN,wL,wM,w8,we,w0,w1,w2,wl,w3,w5,w04]⟩,⟨[r3l,r1C,rp,r2,rH,rf,r0M,r04,rm,rE,rb,rI,r6s,r1P,ri,r2F,r0I,r7a],[9,w0j,w0L,w0M,w0N,w0Q,w0P,w0R,w0S,w0O,w0T,w0k,wE,w0l,w0U,w0m,w0V,w1J]⟩,⟨[r3l,r13,rm,r1Q,rE,r3,r0M,r04,r2,rH,r4,r9,rI,r6s,r1P,r2F,r0,r7a],[1,wc,w1K,w1M,w1N,w1O,w0n,w4,w1L,w1P,w8,we,w0,w1,w2,w3,w5,w0o]⟩,⟨[r3l,r29,rf,r04,r5u,r2,r0M,rH,r9,ri,r4,rI,r6s,r1P,rm,r2F,r0,r7a],[1,wc,w0W,w4,16192788641920,w0W,w0n,33836080197760,7039538647680,41538827278080,12393255167104,w0,w1,w2,-9493653254400,w3,w5,w0o]⟩,⟨[r3l,r0K,rE,r3,rm,r0L,r0M,r2,r04,r4,r9,rI,r6s,r1P,rf,r2F,r0,r7a],[1,w6,wM,wK,wL,wB,wN,wJ,w4,w8,we,w0,w1,w2,wl,w3,w5,w04]⟩,⟨[r3l,r0K,r2,r04,r0L,r3,r0M,rm,rE,r4,r9,rI,r6s,r1P,rf,r2F,r0,r7a],[1,w6,wJ,w4,wB,wK,wN,wL,wM,w8,we,w0,w1,w2,wl,w3,w5,w04]⟩,⟨[r3l,rp,rm,r1E,r0f,r2,riX,ra,r3,rd,r5,rb,rg,rI,r0Y,r0e,r0R,r0,r5b],[1,w1F,wT,wx,wF,23443831897088,wI,32332199830528,12578271704064,28590522500096,w6,w7,67888478039040,w0,w1,w2,w3,w9,-47558551851468]⟩,⟨[r3l,rd,r2,rp,r0f,rm,r3,ra,r5,r5b,r7,rb,rg,rh,r0Y,r0e,r0R,r0,riY],[1,wg,wu,wq,wF,wT,wb,wg,w6,-47558551851468,wx,w7,wH,w0,w1,w2,w3,w9,wI]⟩,⟨[r3l,r1C,r0f,r2,rH,rE,rp,rf,r5b,rm,rb,rI,r0Y,r0e,ri,r0R,r0I,r6H],[9,w0j,-29091952229310,w0M,w0N,w0O,w0L,w0Q,w0P,w0S,w0T,w0k,wE,w0l,w0U,w0m,w0V,w1J]⟩,⟨[r3l,r13,r3,r2,r0f,rE,rm,r1Q,r5b,r4,r9,rI,r0Y,r0e,rH,r0R,r0,r6H],[1,wc,w1O,w1L,wF,w1N,w1K,w1M,w0n,w8,we,w0,w1,w2,w1P,w3,w5,w0o]⟩,⟨[r3l,r29,r0f,r5b,r5u,rH,r2,rf,r9,ri,r4,rI,r0Y,r0e,rm,r0R,r0,r6H],[1,wc,wF,w0n,16192788641920,33836080197760,w0W,w0W,7039538647680,41538827278080,12393255167104,w0,w1,w2,-9493653254400,w3,w5,w0o]⟩,⟨[r3l,r0K,r2,r5b,rm,rE,r0L,r3,r0f,r4,r9,rI,r0Y,r0e,rf,r0R,r0,r6H],[1,w6,wJ,wN,wL,wM,wB,wK,wF,w8,we,w0,w1,w2,wl,w3,w5,w04]⟩,⟨[r3l,r0K,r0f,r2,r0L,rm,r3,r5b,rE,r4,r9,rI,r0Y,r0e,rf,r0R,r0,r6H],[1,w6,wF,wJ,wB,wL,wK,wN,wM,w8,we,w0,w1,w2,wl,w3,w5,w04]⟩,⟨[r3l,rp,r1Y,r1E,riZ,r2,rm,ra,r3,rd,r5,rb,rg,rI,r0Y,r0e,r0R,r0,r82],[3,123506382612480,w4,5612515995648,24336296024601,70331495691264,-129118898608128,96996599491584,37734815112192,85771567500288,wn,wp,203665434117120,wh,wd,wi,wj,wt,-139443216417814]⟩,⟨[r3l,r5,r1Y,r2,rp,r1E,rm,rH,ra,r3,r82,rd,rb,rh,r0Y,r0e,r0R,r0,rnB],[3,wn,w4,70331495691264,wm,39556755015168,-95174659588608,42430298774400,105482659246464,71679054131712,-71554738378774,26369149216128,wp,wh,wd,wi,wj,wt,11607206392281]⟩,⟨[r3l,rj0,r82,r2,rE,rm,rf,r0q,r04,rH,rp,rb,rI,r0Y,r0e,ri,r0R,r0],[9,98244388885941,485323843788756,63154151603712,170525084199680,410368877800960,283980557407232,w0j,w0R,229794088133120,118294950656000,48183448674816,w0k,wE,w0l,145676289192960,w0m,379030947773184]⟩,⟨[r3l,rp,rm,r3,rH,rd1,rE,ra,r2,rd,r5,rb,rg,rI,r0Y,r0e,r0R,r0,rd2],[3,74294867122704,-44076593382168,42195057030056,60975470921646,wo,10072757913512,42711491446734,130768043172336,42711491446734,wn,wp,56030887647792,wh,wd,wi,wj,wt,3184759346762]⟩]
theorem Q3:WidePrice73.allOkay73 18 C11=true:=by decide +kernel
abbrev C12:List FQ.C:=[⟨[r3l,rq,r3,rd,r7,r10,r1,ra,r2,rp,r5,rb,rg,rhy,rjl,r3D,r2F,r8N,r0,r0i],[1,w0X,wb,wg,wx,w0Y,w4,wg,wu,wq,w6,w7,wH,6707175618853,w1,w2,w3,w0,w9,wz]⟩,⟨[r3l,rq,r3,rd,r7,r10,r1,ra,r2,rp,r5,rb,rg,rd0,rhz,r0i,r1F,r0R,r0,rcw],[1,w0X,wb,wg,wx,w0Y,w4,wg,wu,wq,w6,w7,wH,w1,w0Y,wz,w2,w3,w9,w0]⟩,⟨[r3l,rq,r3,rd,r7,rcs,r1,ra,r2,r0g,r5,rb,rg,r0i,raG,r1F,r0R,r9F,r0,r84],[1,w0X,wb,wg,wx,6707175618853,w4,wg,wu,wq,w6,w7,wH,wz,w0Y,w2,w3,w0,w9,w1]⟩,⟨[r3l,rq,rx,rd,rf,r10,r0M,ra,r2,rp,r5,r3M,rb,raf,r04,raQ,r0Z,r8N,r0,r84],[3,43687779147580,97265582363784,64555381020524,150343221654972,wh,18296559298068,64555381020524,285818000593476,48632791181892,wn,20955340174644,wp,wj,wo,wi,15922589838632,wh,wt,wd]⟩]
theorem Qb:WidePrice73.allOkay73 19 C12=true:=by decide +kernel
abbrev C13:List FQ.C:=[⟨[r3l,rd,rq,re,r2,rT,rf,ra,r04,r5,ri,rb,rjm,rd3,rjn,r9F,r5Y,rjo,r1I,r0,r4d],[1,wf,wy,wS,w03,29114516218410,wb,wf,w4,w6,wm,w7,w2,25061783619919,w1,w0,wd,w3,wU,w9,w0Z]⟩,⟨[r3l,rq,r2v,r3,rr,r5F,r8,r2,r5,ry,r0f,r7w,r1n,r85,r1I,r73,rT,r0,r4d],[1,wy,w0,wb,wl,w0H,17008955192916,21687945613396,w6,w7,wF,w2,w8,w1,wd,w3,wU,w5,w0Z]⟩,⟨[r3l,rq,r2v,r3,rN,rr,r5F,r2,r5,rb,rg,r0f,r7w,r8,r85,r1I,r73,rT,r4d],[1,wy,w0,wb,w9,wl,w0H,54850614419540,w6,w5,wZ,wF,w2,50171623999060,w1,wd,w3,wU,w0Z]⟩,⟨[r3l,rd,r2v,rq,ra,r2,rf,r5,ri,r4,r0f,r7w,r0Z,r85,r1I,r0w,r73,rT,r0,r4d],[1,wf,w0,wy,wf,65558047458388,wb,w6,wm,w7,wF,w2,58229032436820,w1,wd,-84228431122600,w3,wU,w5,w0Z]⟩,⟨[r3l,rd,r2v,r2,r1Y,ra,rf,r5,ri,rb,rq,r7w,r0Z,r85,r1I,r1n,r73,rT,r0,r82],[3,wr,wh,133502819033214,w4,wr,w1E,wn,40511067036420,wp,11265918359652,wi,111515773968510,wd,wE,63171323341950,wj,w10,wt,-10860344456290]⟩,⟨[r3l,rd,r2v,r2,rd1,ra,rf,r5,ri,rb,rq,r7w,r0Z,r85,r1I,r1n,r73,rT,r0,rd2],[1,wf,w0,44500939677738,w4,wf,wb,w6,13503689012140,w7,wy,w2,37171924656170,w1,wd,21057107780650,w3,wU,w9,1465155394370]⟩]
theorem Q9:WidePrice73.allOkay73 20 C13=true:=by decide +kernel
abbrev C14:List FQ.C:=[⟨[r3l,rq,r3,rd,r7,r10,rp,ra,r2,r04,r5,rb,rg,rfk,rh,rde,r8N,rb7,rqD,r6b,r0,r4d],[1,w0X,wb,wg,wx,4008063711274,wq,wg,wu,w4,w6,w7,wH,w2,44668887217,w1,4008063711274,wd,w3,wU,w9,47558551851468]⟩,⟨[r3l,r04,rq,rT,rx,r1D,rd,ra,rb,rf,r2,rg,rqE,r5,r0Z,rbT,rqF,r0g,r73,r5r,r0,r4d],[3,wo,72236799263084,wE,w11,wh,w12,w12,wp,w13,163828374572232,107515250345124,wd,wn,6472871672920,wh,wi,91456321355148,wj,w10,wt,105549104948028]⟩,⟨[r3l,r04,rq,rT,rx,r1D,rd,ra,rb,rf,r2,rg,r7w,r5,rbT,r0Z,rde,r0g,r73,r5r,r0,r4d],[3,wo,69153515080636,w10,w11,wh,w14,w14,wp,w13,166140837709068,93640471524108,wi,wn,wh,11868618992204,wd,86831395081476,wj,wE,wt,100924178674356]⟩,⟨[r3l,r04,rq,rT,r1n,r1D,rd,ra,r0b,rf,r2,rb,r7w,r5,r0Z,rde,r7e,r0g,r73,rbT,r0,r4d],[1,w4,16367420637076,wU,785315313950,w0,19713632752292,19713632752292,5414482763648,wb,48561801750474,w7,w2,w6,28620672211714,w1,wd,16210930393964,w3,w0,w9,20908524924924]⟩,⟨[r3l,r04,rq,rT,r3,r1D,rd,ra,r2,r7,rb,rg,r5,rbT,rde,rfk,r5r,r0g,rjo,r9F,r0,r4d],[7,22627073956130,226781411798540,446688872170,74952031271936,52902831918333,213050852608316,213050852608316,176845342838392,11845141814436,37476015635968,512898878303004,13291114556160,27922439317267,7427506313808,12490196300533,22282518941424,300741403439028,9251705945475,446688872170,294801848268032,333624565155748]⟩,⟨[r3l,r04,rq,rx,r10,rd,ra,rb,rf,r2,rg,rjn,r5,r0Z,r8N,rjm,rp,rjp,r5Y,r0,r4d],[3,wo,72236799263084,w11,22864080338787,w12,w12,wp,w13,163828374572232,107515250345124,wd,wn,6472871672920,wh,wi,91456321355148,wj,wE,wt,105549104948028]⟩,⟨[r3l,r04,rq,rx,r10,rd,ra,rb,rf,r2,rg,rfk,r5,r8N,r0Z,r85,rp,rjp,r5Y,r0,r4d],[3,wo,69153515080636,w11,21707848770369,w14,w14,wp,w13,166140837709068,93640471524108,wi,wn,wh,11868618992204,wd,86831395081476,wj,w10,wt,100924178674356]⟩]
theorem Q7:WidePrice73.allOkay73 21 C14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG256Psi73psiex1098a0n0R
end
open ProximityPrize.SubmissionBinaryLower.GPayG256Psi73psiex1098a0n0R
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
theorem G256Psi73psiex1098a0n0R:JRulesB72 .e .psi 256 ⟨116698754058240,116698754058240,-163014238865408,28474327631156,75488027568844,-103962355200000,-19870122995404,0,3232439136590,114669788238848,1898730650880,-5353716519424,-41753153023874,0,4052732598491,0,1061072330544⟩ 1784313757219 1321672277925:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have y:=h.q.hL
  have u1:=h.q.hi
  have u2:=h.q.he.1
  have u4:=h.q.hr
  have u6:=h.limit
  have u8:=h.q.hv.1
  have v3:=h.pay.pos
  have v6:=hz.hw
  have v8:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have x : 0 ≤ max (T-2) 0 := le_max_right _ _
  have v0 : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,c7,c1⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,t,b3,b9⟩|⟨a5,t,b3,b9,c9⟩
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a6,n,b2,b7⟩|⟨a6,n,b2,b7,c3⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Q5 0 l re erz ezr s u1 v3 j m c1 b9 b7 x;exact p16 Q5 1 l re erz ezr s u1 v3 v0 un m c1 b9 b7 j;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Q5 2 l re erz ezr s u1 v3 j m c1 b9 c3 x;exact p16 Q5 3 l re erz ezr s u1 v3 v0 un j m c1 b9 c3
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a6,n,b2,b7⟩|⟨a6,n,b2,b7,c3⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Q5 4 l re erz ezr s u1 v3 j m c1 c9 b7 x;exact p16 Q5 5 l re erz ezr s u1 v3 v0 un j m c1 c9 b7;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Q5 6 l re erz ezr s u1 v3 j m c1 c9 c3 x;exact p16 Q5 7 l re erz ezr s u1 v3 v0 un j m c1 c9 c3
  ·have mixZ:=pickZero73_1 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,t⟩|⟨a5,t,b3⟩
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a6,n⟩|⟨a6,n,b2⟩
    ·rcases h.zeros60 with ⟨j,a8⟩|⟨j,a8⟩|⟨j,a8,b5,d⟩|⟨j,a8,b5,d⟩|⟨j,a8,b5,d⟩|⟨j,a8,b5,d⟩|⟨j,a8,b5,d⟩
     ·exact p17 Q0 0 a8 v6 u8 az u4 s erz v8 v0 ezr y m t n j l
     ·exact p17 Q0 1 rb u6 ez ezr j s a8 uv u2 y m t u1 n x l
     ·exact p17 Q0 2 d erz u8 s v6 u4 j ut y m t u6 n x l
     ·rcases h.zero66 with b1|b1|b1|b1;exact vd1 Q6 0 b1 j;exact vd3 Q2 0 a8 b1;rcases h.zero67 with o|o|o|⟨o,b8⟩|o|o|o;exact vd1 Q6 0 o j;exact vd3 Q2 0 a8 o;exact p17 Q0 3 u4 erz u2 s j o u8 ut y m t u6 n x l;exact p17 Q0 4 u6 b8 u2 erz s j ezr ut y m t u4 n x l;exact p17 Q0 5 d o u2 u1 s j erz ezr ut y m t u4 n x l;exact p17 Q0 6 o erz u2 s j u6 ezr ut y m t u4 n x l;exact p17 Q0 7 o erz u6 u2 s j ezr ut y m t u4 n x l;rcases h.zero67 with o|o|o|⟨o,b8⟩|o|o|o;exact vd1 Q6 0 o j;exact vd3 Q2 0 a8 o;exact p17 Q0 8 u1 j u2 u8 s b1 o u4 ut y m t erz n x l;exact p17 Q0 9 u1 b8 u2 b1 u4 s j ezr u8 y m t erz n x l;exact p17 Q0 10 d o u1 u4 s j u2 ezr u8 y m t erz n x l;exact p17 Q0 11 o b1 u2 u4 s j u1 ezr u8 y m t erz n x l;exact p17 Q0 12 o b1 u1 u2 b5 s j ezr ut y m t erz n x l
     ·exact p17 Q0 13 d ut re erz s b5 ezr j y m t n x l
     ·rcases h.vCases with b1|⟨b1,c2,d2,d3,d4,d5⟩
      ·rcases h.noGPay with o|⟨o,b8⟩|o;exact vd8 Q8 0 h.so v6 u2 o v8 h.b0 az u8 l;exact vd1 Q6 0 o j;rcases h.zero67 with b4|b4|b4|⟨b4,c0⟩|b4|b4|b4;exact vd1 Q6 0 b4 j;exact vd3 Q2 1 b4 a8;exact p17 Q0 14 u6 u8 u4 s b4 u2 j ut y m t erz n x l;exact p17 Q0 15 c0 erz u4 u2 s u6 ezr j u8 y m t n x l;exact p17 Q0 16 d b4 u2 u4 s erz u1 ezr j ut y m t n x l;exact p17 Q0 17 b4 u2 u4 s erz u6 ezr j ut y m t n x l;exact p17 Q0 18 b4 u2 erz s u6 u4 ezr j ut y m t n x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv b1
       exact p17 Q0 19 d rb u2 u1 s b1 un j ezr y m t c2 n x l
     ·rcases h.vCases with b1|⟨b1,c2,d2,d3,d4,d5⟩
      ·rcases h.zero67 with o|o|o|⟨o,b8⟩|o|o|o;exact vd1 Q6 1 j o;exact vd3 Q2 1 o a8;exact p17 Q0 20 o u2 s u4 u6 u8 j ut y m t erz n x l;exact p17 Q0 21 b8 u2 u4 u6 s ezr erz j u8 y m t n x l;exact p17 Q0 22 d o ezr s erz u4 j ut y m t u2 n x l;exact p17 Q0 23 o u4 ezr u6 s erz j ut y m t u2 n x l;exact p17 Q0 24 o erz u2 u6 s u4 j ut y m t ezr n x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv b1
       exact p17 Q0 25 d erz ez vr v8 s u1 ut j y m t c2 n x l
    ·rcases h.zeros60 with ⟨j,a8⟩|⟨j,a8⟩|⟨j,a8,b5,d⟩|⟨j,a8,b5,d⟩|⟨j,a8,b5,d⟩|⟨j,a8,b5,d⟩|⟨j,a8,b5,d⟩;exact p17 Q0 26 v6 u8 az u4 s erz v8 v0 ezr a8 y m t b2 j l;exact p17 Q0 27 u6 ez ezr j s a8 uv u2 rb y m t u1 b2 x l;exact p17 Q0 28 erz u8 s v6 u4 j ut d y m t u6 b2 x l;exact p17 Q0 29 ezr u8 erz s u1 h.q.he.2 j un d y m t u6 b2 x l;exact p17 Q0 30 ut re erz s b5 ezr j d y m t b2 x l;exact p17 Q0 31 rb ez ezr j s u6 un u2 d y m t u1 b2 x l;exact p17 Q4 0 erz ez ezr j s u6 un u2 d y m t u1 b2 x l
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a6,n⟩|⟨a6,n,b2⟩;exact p16 Q5 8 v6 ez ezr s erz v8 um v0 rb y m b3 n x l;exact p16 Q5 9 v6 ez ezr s erz v8 um v0 rb y m b3 b2 x l
  ·have mixZ:=pickZero73_2 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,t⟩
   ·have jetCostZ:=pickZero73_2 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a6,n⟩
    ·rcases h.zeros60 with ⟨j,a8⟩|⟨j,a8⟩|⟨j,a8,b5,d⟩|⟨j,a8,b5,d⟩|⟨j,a8,b5,d⟩|⟨j,a8,b5,d⟩|⟨j,a8,b5,d⟩;exact p17 Q4 1 a8 v6 u8 az u4 s erz v8 v0 ezr y m t n j l;exact p17 Q4 2 rb u6 ez ezr j s a8 uv u2 y m t u1 n x l;exact p17 Q4 3 d erz u8 s v6 u4 j ut y m t u6 n x l;exact p17 Q4 4 d ezr u8 erz s u1 h.q.he.2 j un y m t u6 n x l;exact p17 Q4 5 d ut re erz s b5 ezr j y m t n x l;exact p17 Q4 6 d rb ez ezr j s u6 un u2 y m t u1 n x l;exact p17 Q4 7 d erz ez ezr j s u6 un u2 y m t u1 n x l
  ·have mixZ:=pickZero73_3 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,t⟩
   ·have jetCostZ:=pickZero73_3 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a6,n⟩
    ·exact p16 Q5 10 rb v6 ezr s erz v8 um v0 y m t ez n x l
  ·have mixZ:=pickZero73_4 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,t,b3⟩|⟨a5,t,b3⟩|⟨a5,t⟩
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a6,n,b2⟩|⟨a6,n,b2⟩|⟨a6,n⟩;exact p16 Q5 11 ez kwz s u1 uk v3 uv v0 y m b3 kz b2 x l;exact p16 Q5 12 ez kwz s u1 uk v3 uv v0 y m b3 kz b2 x l;exact vd3 Q2 2 a5 a6
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a6,n,b2⟩|⟨a6,n,b2⟩|⟨a6,n⟩;exact p16 Q5 13 ez kwz s u1 uk v3 uv v0 y m b3 kz b2 x l;exact p16 Q5 14 ez kwz s u1 uk v3 uv v0 y m b3 kz b2 x l;exact vd3 Q2 2 a5 a6
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a6,n,b2⟩|⟨a6,n,b2⟩|⟨a6,n⟩;exact vd3 Q2 2 a6 a5;exact vd3 Q2 2 a6 a5;exact p16 Q5 15 ez kwz s u1 uk v3 uv v0 y m t kz n x a5
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o:=h.q.hi
  have d:=h.q.hL
  have u0:=h.q.hc
  have u1:=h.pay.pos
  have u3:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have x : 0 ≤ max (T-2) 0 := le_max_right _ _
  have y : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,s⟩|⟨m,s⟩|⟨m,s,c7⟩|⟨m,s,c7⟩|⟨m,s⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with t|t;exact p17 Q4 8 o t ie h.q.hK u0 h.q.hv.2 u1 y d s l uv jetCost x hg;exact p18 Q1 0 m t h.q.he.1 h.so h.q.hv.1 u0 h.b0 o av u1 y un d s l jetCost x hg;rcases hf with t|t;exact p17 Q4 9 h.so j ie o h.q.hv.2 u0 h.b0 t u1 uv y d s n jetCost x hg;exact p18 Q1 1 h.so m h.q.hv.1 h.q.he.1 o u0 h.b0 av t u1 y un d s n jetCost x hg;exact vd3 Q2 3 m j;exact vd3 Q2 4 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q2 5 m j;rcases hf with t|t;exact p17 Q4 10 h.so m h.q.hv.2 o u0 h.b0 ie t u1 uv y d s n jetCost x hg;exact p18 Q1 2 h.so m h.q.hv.1 h.q.he.1 o u0 h.b0 av t u1 y un d s n jetCost x hg;exact vd3 Q2 6 m j;exact vd3 Q2 7 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q2 8 j m;exact vd3 Q2 9 l m;exact p17 Q4 11 u1 h.so ie her gr h.b0 cm o uv y l c7 n u0 jetCost x m;exact p18 Q1 3 hw u3 ie h.q.he.2 her gr av cm o uv y d c7 l jetCost x j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q2 10 j m;exact vd3 Q2 11 l m;exact vd3 Q2 12 j m;exact p18 Q1 4 hw u3 ie av h.q.he.2 her gr y cm uv o d c7 l jetCost x m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q2 13 j m;exact vd3 Q2 14 l m;exact vd3 Q2 15 j m;exact p18 Q1 5 hw u3 ie av h.q.he.2 her gr uv cm o y d s l jetCost x m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hi
  have s:=h.pay.pos
  have u1:=h.q.he.1
  have v1:=h.q.hc
  have v2:=h.q.hv.1
  have v4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have m : 0 ≤ max (T-2) 0 := le_max_right _ _
  have x : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨o,a1⟩:=mixCell
    obtain ⟨l,a3⟩:=jetCell
    rcases nu with j|j;exact p19 Qb 0 hk u1 h.so v2 j v1 h.b0 n av s x un l wax1 a1 a3 lmu m hg;exact p18 Q1 6 h.so hk v4 n j v1 h.b0 ie s uv x l wax1 a1 a3 lmu m hg
   ·obtain ⟨o,a1,b3,b9⟩:=mixCell
    obtain ⟨l,a3,b2,b7⟩:=jetCell
    rcases nu with j|j;exact p19 Qb 1 hk u1 h.so v2 j v1 h.b0 n av s x un wax3 l hg b9 b7 m wax1;exact p18 Q1 7 h.so hk v4 n j v1 h.b0 ie s uv x wax3 l hg b9 b7 m wax1
   ·obtain ⟨o,a1,b3,b9⟩:=mixCell
    obtain ⟨l,a3,b2,b7⟩:=jetCell
    rcases nu with j|j;exact p19 Qb 2 hk u1 h.so v2 l v1 h.b0 n av s x un hg j b9 b7 lmu m wax3;exact p18 Q1 8 h.so hk v4 n l v1 h.b0 ie s uv x hg j b9 b7 lmu m wax3
   ·obtain ⟨o,a1,b3⟩:=mixCell
    obtain ⟨l,a3,b2⟩:=jetCell
    rcases nu with j|j
    ·exact p19 Qb 3 hk re h.so ie j g0x0 h.b0 n av s ue x b2 cm b3 rv lmu m wax2
    ·have b1:=j
     have a4:=j
     rcases h.vCases with d|⟨d,c0,c4,c6,c5,d6⟩
     ·rcases splitGap53 h.modT (by decide) (0) with b6|b6;exact p17 Q4 12 hk h.q.hs u1 d g0x0 h.q.hr n s b6 b2 cm b3 wax0 ur m wax2;exact p17 Q4 13 hk h.q.hs u1 b6 d g0x0 n s x un b2 cm b3 wax0 h.q.hr wax2
     ·have vr:=hv d
      exact p17 Q4 14 h.so hk g0x0 h.b0 n ie s uv c5 b2 cm b3 wax0 rv d m wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with o|o
   ·rcases nu2 with l|l;rcases nu with j|j;exact p21 Q7 0 hk u1 h.so v2 o av h.b0 n cm s x un y2 hL y lmu3 j y3 l m g0x0;exact p21 Q7 1 cm hk j re o h.so h.b0 x ie n un y s rv lmu3 y2 av y3 l m g0x0;rcases nu with j|j;exact p21 Q7 2 cm hk l re o h.so h.b0 x ie n un y2 s lmu3 rv y av y3 j m g0x0;exact p21 Q7 3 cm hk l ur o h.so h.b0 uk ie n x y2 s rv y j av y3 lmu3 m g0x0
   ·rcases nu2 with l|l
    ·rcases nu with j|j;exact p21 Q7 4 cm hk o u1 l h.so h.b0 n v2 x un s lmu2 y y2 j av y3 lmu3 m g0x0;exact p21 Q7 5 cm hk re l h.so h.b0 x ie n un y s rv lmu2 y2 av y3 j m g0x0
    ·rcases nu with j|j
     ·exact p21 Q7 6 cm hk re j h.so h.b0 x ie n un y2 s lmu rv y av y3 l m g0x0
     ·rcases nearDiv53 nuq3 with b1|⟨b1,c2⟩
      ·exact p20 Q9 0 h.so hk v4 n o ie h.b0 cm s uv x y2 b1 y lmu3 j y3 l m g0x0
      ·rcases h.bucket hg with a4|⟨a4,b8⟩|⟨a4,b8⟩|⟨a4,b8⟩
       ·exact vd1 Q6 2 a4 g0x0
       ·rcases h.vCases with d|⟨d,c0,c4,c6,c5,d6⟩
        ·rcases splitGap53 h.modT (by decide) (0) with b6|b6;exact p20 Q9 1 hk b1 u1 d h.q.hs h.q.hr n s b6 b8 y2 ur y j y3 l m g0x0;exact p20 Q9 2 hk b1 u1 b6 d h.q.hs n s x un b8 y2 h.q.hr y j y3 l g0x0
        ·have vr:=hv d
         exact p20 Q9 3 h.so b1 hk h.b0 n ie s uv c5 b8 y2 rv y j d y3 l m g0x0
       ·exact p20 Q9 4 h.so b1 n b8 h.b0 ie s uv x hk y2 rv y j ur y3 l m a4
       ·exact p20 Q9 5 h.so b1 n b8 h.b0 ie s uv x hk y2 rv y j ur y3 l m a4
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have n:=h.q.hi
  have o:=h.q.hL
  have u6:=h.q.he.1
  have u8:=h.pay.pos
  have v2:=h.q.hv.1
  have v3:=high.w2
  have v4:=h.q.he.2
  have v5:=h.q.ha
  have v6:=h.q.hc
  have v8:=h.q.hv.2
  have y0:=h.q.hp
  have k2:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have m : 0 ≤ max (T-2) 0 := le_max_right _ _
  have v1 : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Q8 1 hw j h.b0 v8 v2 h.so v5 wax0 hg
   ·exact vd8 Q8 2 v2 v5 v8 wax0 h.b0 hw h.so j hg
   ·obtain ⟨a5,a1,b3⟩:=mixCell
    obtain ⟨a6,x,b2⟩:=jetCell
    exact p18 Q1 9 hw av v2 v1 ie h.so v6 h.b0 v5 hg j u8 wax1 wax2 b3 b2 m wax0
   ·obtain ⟨a5,a1⟩:=mixCell
    obtain ⟨a6,x⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with l|l;rcases step53 r (230) with t|t;rcases splitGap53 y0 (by decide) (114) with s|s;exact vd9 Qa 0 s j v4 v2 v5 h.so h.b0 hg v8 wax0;exact vd9 Qa 1 s j h.so v5 t h.b0 wax0 hg v2 ie;rcases h.vCases with s|⟨s,b8,e0,d7,e1,e2⟩;rcases h.uCases with b4|⟨b4,c0,c4,c6,c5⟩;rcases splitGap53 y0 (by decide) (115) with b6|b6;exact p17 Q4 15 b6 u8 b4 t wax0 g0x0 h.b0 s h.so cm l o wax1 a1 x m n;exact p17 Q4 16 b6 u6 wax0 u8 n g0x0 h.b0 s b4 cm l o wax1 a1 h.so x m;exact p18 Q1 10 n h.so um s wax0 v6 h.b0 u8 c4 hg j l o wax1 a1 u6 x m;rcases splitGap53 y0 (by decide) (115) with b4|b4;exact vd6 Qc 0 b4 wax0 v4 d7 b8 hg j;exact p18 Q1 11 b4 k2 wax0 uv s n g0x0 cm j l o wax1 a1 b8 x m ie;exact p18 Q1 12 l j v1 h.so u6 n v6 h.b0 u8 hg un v2 o wax1 a1 x av wax0
   ·obtain ⟨a5,a1,b3,b9⟩:=mixCell
    obtain ⟨a6,x,b2,b7⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with l|l;rcases splitGap53 y0 (by decide) (102) with t|t;rcases step53 r (204) with s|s;exact vd8 Q8 3 h.b0 j v2 v5 s h.so hg v8 wax0;rcases h.vCases with b4|⟨b4,c0,c4,c6,c5,d6⟩;rcases h.uCases with b6|⟨b6,d0,d1,e3,e4⟩;exact p18 Q1 13 s u8 av b6 la v6 h.b0 b4 t hg j l wax1 wax3 b9 b7 m wax0;exact vd9 Qa 2 h.so d1 t h.b0 v2 v8 hg j v4 wax0;exact vd6 Qc 1 v4 c0 t c6 hg j wax0;exact p18 Q1 14 t j u8 v6 h.b0 av hg uv n ie l wax1 wax3 b9 h.so b7 m wax0;exact p18 Q1 15 h.b0 j h.so u6 n v6 l u8 hg v1 un v2 wax1 wax3 b9 b7 av wax0
   ·obtain ⟨a5,a1,b3⟩:=mixCell
    obtain ⟨a6,x,b2⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with l|l;rcases splitGap53 y0 (by decide) (89) with t|t;rcases step53 k (165) with s|s;exact vd8 Q8 4 j v2 v8 v5 h.so h.b0 hg s wax0;rcases step53 i (0) with b4|b4;exact vd9 Qa 3 la h.b0 b4 v4 j v5 hg t v2 wax0;exact p18 Q1 16 u8 b4 ie j v6 s v5 hg v8 av l o wax2 b3 b2 m wax0;rcases h.vCases with s|⟨s,b8,e0,d7,e1,e2⟩;rcases h.uCases with b4|⟨b4,c0,c4,c6,c5⟩;rcases h.highCash64 high with ⟨b6,d0⟩|b6|⟨b6,d0,d1,e3⟩|⟨b6,d0,d1,e3⟩;exact vd2 Qe 0 b6 b4 l;exact p18 Q1 17 j u6 u8 t n g0x0 b4 cm s l o wax2 b3 b6 b2 m wax0;exact p18 Q1 18 l j u6 h.so n v6 h.b0 hg u8 b4 d0 o wax2 b3 s b2 m wax0;exact p18 Q1 19 k2 v4 j h.so v8 v6 h.b0 d1 hg b4 l o wax2 b3 v2 b2 m wax0;rcases splitGap53 y0 (by decide) (90) with b6|b6;exact p18 Q1 20 h.b0 j u8 c4 n v6 h.so b6 hg um l o wax2 b3 s b2 m wax0;exact p17 Q4 17 u8 u6 h.so s g0x0 b6 um h.b0 n l o wax2 b3 cm b2 m wax0;exact p18 Q1 21 cm j t u8 ie g0x0 b8 n uv l o wax2 b3 s b2 m wax0;exact p18 Q1 22 h.so n v1 u6 j v6 h.b0 u8 hg l un v2 o wax2 b3 b2 av wax0
   ·obtain ⟨a5,a1,b3,_⟩:=mixCell
    obtain ⟨a6,x,b2,_⟩:=jetCell
    rcases h.mains60 high with ⟨l,d⟩|⟨l,d,b5,a9⟩|⟨l,d,b5,a9⟩|⟨l,d,b5,a9,c8⟩|⟨l,d,b5,a9,c8⟩;exact p18 Q1 23 d av n v3 lm g0x0 ie cm j v1 wax1 wax2 b3 uv b2 l wax0;rcases splitGap53 y0 (by decide) (85) with t|t;rcases step53 r (170) with s|s;exact vd7 Qd 0 v2 v8 d s lm hg j v5;rcases h.vCases with b4|⟨b4,c0,c4,c6,c5,d6⟩;rcases step53 p (798) with b6|b6;exact vd9 Qa 4 a9 j v8 v2 g0x0 d v4 b6 t wax0;rcases step53 k (213) with d8|d8;exact p18 Q1 24 j t d8 v8 s g0x0 cm b6 b5 l ut wax1 wax2 b3 b2 m wax0;rcases step53 p (834) with d9|d9;exact p18 Q1 25 a9 t d9 av v4 hg v6 d8 j l un wax1 wax2 b3 b2 m wax0;exact p18 Q1 26 j t av v5 b5 g0x0 cm d9 s l b4 wax1 wax2 b3 b2 m wax0;exact vd7 Qd 1 j b4 c0 v3 hg v8 t v4;rcases h.vCases with s|⟨s,b8,e0,d7,e1,e2⟩;exact p18 Q1 27 a9 j s u6 n g0x0 d cm l ut wax1 wax2 b3 t b2 m wax0;exact p18 Q1 28 a9 ie s j g0x0 n cm t uv l wax1 wax2 b3 b8 b2 m wax0;rcases h.vCases with t|⟨t,c2,d2,d3,d4,d5⟩;rcases step53 k (213) with s|s;exact vd8 Q8 5 lm t g0x0 v4 d s j wax0;rcases step53 p (834) with b4|b4;rcases step53 a (0) with b6|b6;exact vd9 Qa 5 a9 s j b6 b5 g0x0 t v4 wax0 b4;exact p18 Q1 29 a9 j b6 cm g0x0 s v4 t l ut wax1 wax2 b3 n b2 m wax0;exact p18 Q1 30 s hg b4 n b5 v6 av v5 j l t wax1 wax2 b3 b2 m wax0;exact vd6 Qc 2 n b5 v3 v4 t c2;exact p18 Q1 31 a9 n u6 j lm g0x0 d cm l ut wax1 wax2 b3 ie b2 m wax0;exact p18 Q3 0 a9 u6 cm d j g0x0 n lm l ut wax1 wax2 b3 ie b2 m wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a5,a1⟩:=mixCell
     obtain ⟨a6,x⟩:=jetCell
     rcases h.mains60 high with ⟨l,d⟩|⟨l,d,b5,a9⟩|⟨l,d,b5,a9⟩|⟨l,d,b5,a9,c8⟩|⟨l,d,b5,a9,c8⟩;exact p18 Q3 1 d av n v3 ie g0x0 lm cm j v1 o y7 a1 uv x l wax0;exact p18 Q3 2 a9 j n d lm u6 g0x0 cm l ut o y7 a1 v3 x m wax0;rcases h.vCases with t|⟨t,c2,d2,d3,d4,d5⟩;exact p18 Q3 3 a9 cm v5 lm g0x0 n d t l ut o y7 a1 j x m wax0;exact vd6 Qc 2 n b5 v3 v4 t c2;exact p18 Q3 4 a9 n u6 j lm g0x0 d cm l ut o y7 a1 ie x m wax0;exact p18 Q3 5 a9 n cm d u6 g0x0 j lm l ut o y7 a1 ie x m wax0
    ·obtain ⟨a5,a1⟩:=mixCell
     obtain ⟨a6,x⟩:=jetCell
     rcases h.mains60 high with ⟨l,d⟩|⟨l,d,b5,a9⟩|⟨l,d,b5,a9⟩|⟨l,d,b5,a9,c8⟩|⟨l,d,b5,a9,c8⟩;exact p18 Q3 6 d av n v3 ie g0x0 cm j lm v1 o wax1 a1 uv x l ge8;exact p18 Q3 7 a9 j d lm u6 g0x0 cm n v3 l ut o wax1 a1 x m ge8;exact p18 Q3 8 a9 ie cm high.w5 n g0x0 v3 ut uv l o wax1 a1 j x m ge8;exact p18 Q3 9 a9 lm u6 j d g0x0 n cm l ut o wax1 a1 ie x m ge8;exact p18 Q3 10 a9 n cm d u6 g0x0 j lm l ut o wax1 a1 ie x m ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with a5|⟨a5,a1⟩|a5;exact p18 Q3 11 av j la g0x1 n a5 h.b0 u6 h.so u8 v1 un o y y2 y3 m g0x0;exact p18 Q3 12 h.so n av g0x1 j u6 h.b0 u8 g0x0 v2 v1 un a1 y y2 y3 m a5;rcases h.mains60 high with ⟨a6,x⟩|⟨a6,x,b2,b7⟩|⟨a6,x,b2,b7⟩|⟨a6,x,b2,b7,c3⟩|⟨a6,x,b2,b7,c3⟩;exact p18 Q3 13 x g0x1 n v3 lm av ie g0x0 j v1 o y y2 uv y3 a6 a5;exact p18 Q3 14 b7 u6 n g0x1 lm j x g0x0 a6 ut o y y2 v3 y3 m a5;exact p18 Q3 15 b7 g0x1 g0x0 high.w5 v3 n ie ut uv a6 o y y2 j y3 m a5;exact p18 Q3 16 b7 n g0x0 j lm x u6 g0x1 a6 ut o y y2 ie y3 m a5;exact p18 Q3 17 b7 g0x1 n x j u6 g0x0 lm a6 ut o y y2 ie y3 m a5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with a5|⟨a5,a1,b3⟩|a5;exact p18 Q3 18 av g0x1 la a5 n j h.b0 u6 h.so u8 v1 un o y y2 y3 m g0x0;exact p18 Q3 19 u8 g0x1 n av la j v3 h.b0 u6 g0x0 h.so v1 a1 y y2 y3 m a5;exact p18 Q3 20 a5 g0x0 n lm j ie k2 cm v3 av v1 o y y2 uv y3 m
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q3 21 av j u6 v3 g0x1 lm h.b0 n h.so u8 v1 un o y y2 y3 m g0x0

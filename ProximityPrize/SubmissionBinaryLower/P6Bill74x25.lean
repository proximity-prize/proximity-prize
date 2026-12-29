import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l {α:Type} := @RArray.leaf α
private abbrev b {α:Type} := @RArray.branch α
private abbrev q := Formula.le (.num 0)
private abbrev o := Formula.alt
private abbrev k := Expr.num
private abbrev a := Expr.add
private abbrev m := Expr.mulL
private abbrev v := Expr.var
private abbrev s := Gap74.Tree.s
private abbrev d := Gap74.Tree.d
private abbrev JA:=(uAN 0xa285ab3)
private abbrev JB:=(uA 0x876052)
private abbrev JC:=(uAk 0x8e40412610174061294311164260)
private abbrev JD:=(jU 5343764 0x1fef386c7e2909a4e2e22b080be3a0060be2ae)
private abbrev JE:=(d 3 (d 51 (s 4 6 13 0x224526d64908679194a0) JB) (jU 3185167 0xea36112d2049525794f148))
private abbrev JF:=(uCM 0x4844811a04cc91b1)
private abbrev JG:=(uDc 0x88424043404612144a3342111c)
private abbrev JH:=(uIX 0x1f1d69633c3601111690db3c110100464b0)
private abbrev JI:=(uAw 0x88424043404612144920234211112118)
private abbrev JJ:=(uAx 0x8186828047231046401221244342104c20)
private abbrev JK:=(uDb 0x116122468901455038f980ae170)
private abbrev JL:=(d 12 (uCP 0x7aebc7c79fac44d4933e5ca5a6342e612a35ea4) (d 10 (uAm 0x7aefb58fd6126209e9e6d9cef301086df6c) (uJ8 0x4562424322201c12144260a98b1410602011111662a8)))
private abbrev JM:=(jU 4262416 0x1ebd3c5c1fc6803d0f3450d315e)
private abbrev JN:=(uAk 0x8842404340444240101f3343401c)
private abbrev JO:=(uBk 0x12204484da9410639144a5140)
private abbrev JP:=(jU 4264462 0x7b7aca7590eb56109a7f660)
private abbrev JQ:=(jU 4262294 0x313e3cf953a65c01e8f0552af01874a95a)
private abbrev JR:=(uID 0x1836130986c2608c584ca18054c663648844030)
private abbrev JS:=(uNk 0x613f39fa4f46b001f43dea4abe021ea53c)
private abbrev JT:=(uAA 0x8e2f6164425160)
private abbrev JU:=(uDc 0xe5121070b27170251887b38d83)
private abbrev JV:=(uAk 0x4562632121156840b1b8402c42b0)
private abbrev JW:=(uP 0x5b4c81035)
private abbrev JX:=(uBv 0x43814041451422238280b1b72041212982b0)
private abbrev JY:=(uA6 0x870502154489c28129091245a140)
private abbrev JZ:=(uIA 0x47050214a309138502cbb2641091245a158)
private abbrev Ja:=(uSl 0x37dcb06e2ba6e5b81f020f27efeab7e4113dfb)
private abbrev Jb:=(uIf 0x1cbaf97b4b2cc27551ebe4e556ac69c629a9d3d54)
private abbrev Jc:=(jU 6361493 0x4fbeb09c7f275382e620fd2f15c0f5ebd0886d7c8)
private abbrev Jd:=(s 3 9 21 0x45613046221108b0643361282b2fb1a2804031190d94558)
private abbrev Je:=(d 10 (s 3 9 20 0x42b09864120890643361202cc2b401006259141790560) Jd)
private abbrev Jf:=(uIV 0xf4cf1da38783c624c5e458c6f469df44)
private abbrev Jg:=(s 3 8 20 0xc442412260622311282c11a0a623a1112a2ea2a0)
private abbrev Jh:=(uCb 0x444484920442c49028260495652089245a148)
private abbrev Ji:=(uAk 0x8442412142403417125154251e50)
private abbrev Jj:=(uBk 0x21c1409491392c28122cb5950)
private abbrev Jk:=(uAc 0x244c546a050840)
private abbrev Jl:=(s 3 6 22 0xa2685836780821040929b7582a028a855)
private abbrev Jm:=(uBO 0x808f404225101640202943121642a0)
private abbrev Jn:=(uAX 0x3a33f4bce3d964973f30c07c1f39e49c8b2a32f1a3f32c3c7e279ec)
private abbrev Jo:=(uML 0x2f1383fbae1b45d8264c26b2ee28f1c13578)
private abbrev Jp:=(uSY 0x1f3a3a1313170a66125e8e3ae794423c22933aa3ae6d188)
private abbrev Jq:=(uDR 0x3f3a9a66d84bea64205e1799c9498e788ac134cd4a9929609e29b2c)
private abbrev Jr:=(uY3 0x1f3c68ac5ae0648990883dcd494460cf459669e1e)
private abbrev Js:=(uZE 0x67aedf8000feb87c69fae0206fa7c)
private abbrev Jt:=(d 64 (d 63 (d 62 Jk Jl) Jm) (d 6 Jn (d 65 Jp Jq)))
private abbrev Ju:=(uZa 0x5d3ef1d76db3864d92e3f1a679fc72ce5c84cbcfc)
private abbrev Jv:=(uGW 0x418305025244cb916140916426d950)
private abbrev Jw:=(uA 0x8a6457)
private abbrev Jx:=(uDb 0x1050aa2451423214589688b8950)
private abbrev Jy:=(uAA 0x95336165435560)
private abbrev Jz:=(uDg 0x84818290222683808c812222298280)
private abbrev J0:=(uGk 0x8c3e6eb1f5203bc3d014a7c2143524)
private abbrev J1:=(uA 0xbe4048)
private abbrev J2:=(uBc 0x8f20c8aa05590184884228958c0)
private abbrev J3:=(uBc 0x4c51204a118a804062741454460)
private abbrev J4:=(jU 4264714 0x1f67006718e309e708)
private abbrev J5:=(s 3 10 28 0x85b745dac1b1ec12c4580a6c22c8b6b04b1c63ea424b4b05002c4b2981b22c107c6ae0)
private abbrev J6:=(uL8 0x3ef3c74ef9e8f7c4367661e144cf911547d34)
private abbrev J7:=(uDK 0x1fd9d3be7a5ce10d9d187805869e99113d3c)
private abbrev J8:=(uJg 0x9163e4b79b8a7d4292272a4db73e19b4437c3655811e27e1d54)
private abbrev J9:=(uKF 0xdfe7a68f753974128799e4bc20eb03c97c4ab244a4e027cff04a654e8250df0946da6c7c051020c)
private abbrev JAA:=(uAw 0x8c21414253222940515a4140212c4251)
private abbrev JAB:=(jU 3150480 0xcd91cc218a46dd8f2362b31cd1)
private abbrev JAC:=(uDl 0x1f9a73a49ea53e1284d2f9c254a7d25)
private abbrev JAD:=(uA 0xbf4049)
private abbrev JAE:=(uHd 0x7b742204640f1f384d1cb83f329)
private abbrev JAF:=(uAm 0x7b9d632693105f29c2d5c9407c233d2d)
private abbrev JAG:=(uNn 0x1e7dee319ce50b72f7a144d9c10075354d)
private abbrev JAH:=(uAF 0x485048023904805b)
private abbrev JAI:=(uDb 0x1090a624513a321458968ab4951)
private abbrev JAJ:=(uBc 0x8ba088c6035301828942188d8c1)
private abbrev JAK:=(uJg 0x5efd9b27651c8cf8505ec7a3299294792b366c41866cd714d)
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) -> False) (r:known c (follow g i true) -> False) (h:known c g):False :=
 (choose h i).elim l r
private def bKA:=tree85 d (fun i=>[JA,JB,JC,JD,JE,JF,JG,JH,JI,JJ,JK,JL,JM,JN,JO,JP,JQ,JR,JS].getD i JA) (fun i=>[(uCM),(uDb),(uDa),(uUi),(uAw),(uAk),(uAC),(uDl),(uID),(uEs),(uKk),(s 3 8 19),(uCb),(uSb),(uY3),(uAx),((fun t=>jU (t%268435456) (t >>> 28))),(uST),(uJW),(uSi),(uBg),(uSB),(uB0),(uSc),(uAe),(uPj),(uSj),(uKi),(uCX),(uBX),(uU3),(uBO),(uOq),(uGV),(uFx),(s 3 6 19),(uBm),(uBP),(uNk),(uAI),(uM3),(uZD),(uZa),(uLc),(uLd),(uAf),(uBi),(uU0),(uV0),(uJ8),(s 3 8 23)].getD i (uCM)) (uCM) 7 5 6
theorem uClV {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36:ℤ}
 (r0:bZAz x22 x10)
 (r1:0<=x23)
 (r2:bZIh x23 x22 x32)
 (r3:bZAg x23 x22 x32)
 (r4:0<=x24)
 (r5:bZGJ x24 x32 x10 x8)
 (r6:bZx x24 x32 x10 x8)
 (r7:bZBg x24 x15)
 (r8:bZGw x25 x22)
 (r9:bZGG x25 x22 x8 x19)
 (r10:bZEd x25 x22 x8 x19)
 (r11:bZBf x26 x25)
 (r12:bZCX x26 x8 x25)
 (r13:bZAV x27 x36 x2 x18 x3)
 (r14:bZBz x28 x30 x36 x0 x3)
 (r15:bZFC x2 x3 x16)
 (r16:bZFJ x5 x4 x11)
 (r17:bZDj x5 x12)
 (r18:bZAf x5 x12)
 (r19:bZC3 x17 x35 x13)
 (r20:0<=x18+(-8)*x14)
 (r21:0<=x8)
 (r22:0<=x19)
 (r23:bZCB x8 x19 x29 x34)
 (r24:bZAy x32 x29 x17)
 (r25:bZBM x32 x29 x17)
 (r26:0<=x22)
 (r27:bZAz x22 x32)
 (r28:bZE8 x10 x20)
 (r29:bZAt x21 x23)
 (r30:bZDk x34)
 (r31:0<=x0)
 (r32:0<=x36)
 (r33:bZCa x29 x9 x0)
 (r34:bZBM x1 x9 x18)
 (r35:bZBO x32 x22 x10 x8 x2)
 (r36:bZCr x29 x17 x8 x2 x15 x1)
 (r37:bZAt x30 x26)
 (r38:bZHR x30 x3)
 (r39:bZBI x31 x27)
 (r40:bZEY x31 x28)
 (r41:0<=x17)
 (r42:0<=x18)
 (r43:0<=x35)
 (r44:bZES x5 x20 x8 x2)
 (r45:bZDu x5 x20 x8 x2)
 (r46:bZCR x6 x29 x17 x21 x8 x2)
 (r47:bZBb x6 x29 x17 x21 x8 x2)
 (r48:bZBn x4 x29 x17 x3 x8 x2)
 (r49:bZB3 x4 x29 x17 x3 x8 x2)
 (r50:bZB9 x7 x29 x17 x35 x8 x2)
 (r51:bZBs x5 x6)
 (r52:bZHW x2 x3 x16)
 (r53:bZM7 x5 x4 x11 x33)
 (r54:bZDi x5 x12 x6 x33 x7 x17 x35 x13)
 (r55:0<=(-1)*x18+8*x14)
 (r56:0<=-1+(-2)*x20+x21+x31+x2+(-1)*x33)
 (r57:bZV x3)
 (r58:bZV x11)
 (r59:bZFM x12)
 (r60:(0<=-1+(-1)*x10+(-1)*x24+x32+(-2)*x29+(-1)*x17\/0<=x10+x24+(-1)*x32+2*x29+x17))
 (r61:bZCu x35 x13)
 (r62:bZHy x18 x2 x12)
 (r63:(0<=-1+x5+(-1)*x11+(-1)*x20+x21+x8+2*x2+x6\/0<=(-1)*x5+x11+x20+(-1)*x21+(-1)*x8+(-2)*x2+(-1)*x6))
 (r64:(0<=-1+4*x2+x16+3*x5+x4+(-2)*x11+x21+(-1)*x20+2*x8\/0<=(-4)*x2+(-1)*x16+(-3)*x5+(-1)*x4+2*x11+(-1)*x21+x20+(-2)*x8))
 (r65:(0<=(-1)*x5+x12+x6+x2+(-1)*x4+(-4)*x16+x11+x20\/0<=-1+x5+(-1)*x12+(-1)*x6+(-1)*x2+x4+4*x16+(-1)*x11+(-1)*x20))
 (r66:bZCu x3 x22)
 (r67:(0<=-1+(-1)*x22+x10+x15+(-1)*x18+3*x14+x8+(-1)*x32+x17+x21+x9+2*x2+x6+(-1)*x16\/0<=x22+(-1)*x10+(-1)*x15+x18+(-3)*x14+(-1)*x8+x32+(-1)*x17+(-1)*x21+(-1)*x9+(-2)*x2+(-1)*x6+x16))
 : False := by
 exact Gap74.uci (jYh x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36)
  (b 34 (b 17 (b 8 jVyB (b 12 (b 10 (b 9 (l jViz) (l (q jVjx))) (b 11 (l (o jVi3 (q jVjt))) jVR2)) (b 14 (b 13 (l jVR1) (l (o jVyC jVmI))) (b 15 (l (o jVyD jVyE)) (b 16 jVLW jVSr))))) (b 25 (b 21 (b 19 (b 18 (l (q jVfB)) jVSs) (b 20 (l (q (a jVeT jVAT))) jVfJ)) (b 23 (b 22 jVBJ jVBe) (b 24 (l (q jVk8)) (l (q (a jVOY jVAo)))))) (b 29 (b 27 (b 26 (l jVk9) jVCH) (b 28 (l (q jVeU)) jVKQ)) (b 31 (b 30 (l jVPW) jVWw) (b 32 jVA9 (b 33 jVFA jVZu)))))) (b 51 (b 42 (b 38 (b 36 (b 35 jVIN (l (o (q (a (a jV3 jVb) jVD)) (q (a (a (a jV3 jVb) jVA) jV8))))) (b 37 (l jVyF) (l (q (a jVy jVV))))) (b 40 (b 39 jVdN (l (o jVDA (q jVXE)))) (b 41 (l jVyG) jVB2))) (b 46 (b 44 (b 43 jVBo jVD7) (b 45 jVI7 jVNb)) (b 48 (b 47 (l (q jVlA)) (l (q jVlB))) (b 49 (l (q jVlC)) (b 50 (l (q jVlD)) (l (q jVlE))))))) (b 59 (b 55 (b 53 (b 52 jVEr jVN1) (b 54 (l (q (a jVPz jV0))) (l jVyH))) (b 57 (b 56 jVfK (l (q (a jVyI jV4)))) (b 58 jVNA jVCb))) (b 63 (b 61 (b 60 (l (o (q jVI) (q jVFU))) (l (o (q (a (a (a (a jVEX jVp) jV3) jVCI) jVg)) (q (a (a (a (a jVB jVf) jV5) jVBu) jVT))))) (b 62 (l (o (q (a jVKt jVk)) (q (a jVAO jVL)))) (l (o (q (a (a jVn (v 2)) jVI)) (q (a (a jVOH jVH) jVN)))))) (b 65 (b 64 (l (o (q (a (a (a (a (a (a jVEJ jVJ) jVl) jVW) (v 8)) jV7) (v 6))) (q (a (a (a (a (a (a jVE jVG) jVS) jVx) jVA) jV8) jVQ)))) (l (o (q (a (a (a (a (a (a (a (a jV2 jVBB) jVc) jVFw) (v 4)) jVAD) jVW) jVl) jVAE)) (q (a (a (a (a (a (a (a jVBi jVr) jVEm) jVY) jVAH) jVx) jVS) jVAJ))))) (b 66 (l (o (q (a (a (a (a (a (a (a jVE jVI) (v 6)) (v 2)) jVY) jVCs) jVG) jVS)) (q (a (a (a (a (a (a (a jVEJ jVN) jVQ) jVH) (v 4)) jVCM) jVJ) jVl)))) (b 67 (l jVu2) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a jVDx jVB) jVM) jVn) jVG3) (v 8)) jV5) jVT) jVW) (v 9)) jV7) (v 6)) jVr)) (q (a (a (a (a (a (a (a (a (a (a (a (a jVO jVD) jVo) jVZ) jVIh) jVA) jV3) jVg) jVx) jVC) jV8) jVQ) jVc)))))))))))
  (d 39 (bKA 0x33d361c9cc3e83f23007640008e4e0301f7642414622144920915122226e22900705e850240ca222b12e1e060822488d8e5e01009c0bd3b33056ce4e6a2261791842ab0011e940603e85061452b26071e88b742e00b85e084584891a240554c0e3e602b85c01b07a422408d027628d8820070213) (d 61 JA (d 60 (uAC 0x9d63204160602f404320) (d 13 (d 63 (bKA 0xc30283f4b52e731a7c6580496609a36540569a960635358c159dddb97460c4af0001392e2b155d75c00865d56025378d181466501c46448492042704902a260699656089225a168094ce8c890924084e091051140d32cac11244b42d01299e188884490104b084405d8265ec558c44598a60262fbefe58239e400c02c62900ae608cb5803e5712cca039edeb2ac66261425c2f32e677a151bec81013fdbd6558cc4c2049e9e65ccef42a37d902027883108822240204a8411009d81319cb0c50c29804e477dfac271fa006c0b33a005f1e235d80787e17) (bKA 0x3603280e7af4dee358d251e0cde00844d5a8421360d3aa604edf18141f33a779eb644cec43d988286c44dd3c0815ff0e4eceac221cc20f70842c109a4f0081032812a1de99d39e7a6c84cec43d3b110362474f020539c9cc3e83727007640008e4e0301f808266760aa038e080e6e48486e4e28630250314603b001009d6a9501c60f991e9a7707dc63593a780fb67c0231359b211e8f01f9f5340cdae3029df79ad5cb1654166124d6947996b143be620204dbec8081233819a1fdefccf4f8f0f358d30644cf70b93afd8cfce300c046d7a70144467037439cfba6b572c595054c244d694799731429f3101046fb2020490d868878f74e6a20804c06c41496600f101275a40859ea03894605109d3255f83dbce3f1a43b71f9bc81d8950001d3733a777202963863b11820662a0390307048487050a30228103128080348500111fd6a9501c4a3028841ba3ae970cd83601c422eb83e1ab361c4070021b93e02a5f9d3255d88a8030e5f3cbceda179ebe52913e8a6e8a5052449176e8a9cca4c52060b7181479ec2ee24ea9be69d0b0c535b336db740815fe7d86ee24e0f69bf3a7a1b10f36d83c9b6ede80a1232c16a1de7b0b5c44ea4df34e850e949ad9a36dd021538e7ef1f27707de7e368b7e36f1941b4caa17bc6da12a320589f18143e7dc2f74a9eb4df9b3b69538535dce73d096ee40a12ff3ee17ba54f5a6fcd9dacaa2e6bb9ce7a12ddc813a3fe7dc2f74a9eb4df9b3b7954a6bb9d7425bb9014446542c438321409032888a45387828208bb4a020b9680447f82809018a2112429c1e0187444ec940205c5a00988e53)) (d 3 (bKA 0xd830fc28ccf4f9e758d356b001b4616e9101fc046f4b0219bb33d3e79d634d5ac006d185aa4217f011bd2c0866e28cc8c890924084d224040bc0d32cac24044b42d01299c75e735131355006c1cb5e0af5026deb00c246642743898266760a72fd75c92d30975c104fae52d33ae33c146bd4813cbfd3ceb19356b000da30b572101fc08f4b02193b5747c661872722841142a9514082f072dab1408ad1700ec7e4e2a4be007e1e71a811ba70178bb939c734ae273085f6674ee618dd803012110810e302851a06050140908803a314006037a0726d63328b0a00311b50b901a43e0d060a050488805600607e83c65d058a00647a8bc02a83a679ebf3e9e8f0e0d173e0a0afce70f0f92af3e0b1cf70030090a86a878266828a214240328c40515424404b4250079ff359e282112b2896413b0cb266998884ed3008024281521c60507c71731f32717007511f1f00d0c4410428442443b3178f76c587962d1dbb61833ef36dccf58fb619336fb6058f7178f69c98b0f2c5a3b76c3067de6db99e30f6c3266df6c05012170d50ed59860535eae575979ae166f4b853ab88040da80b269d4a8353d72d79710181b9432820c46644443b5eae575979ae166f4ba5c40207cb2995fbcb4b96bcb880c0da1cdd04188cb07c8723d72ea1e470cfa706eb8a146d81981008d60c3dca3ce29198f0cddee4648ebcf0c53cf3b9801a09e73a33cef6008024281421c605161ecb9bacb8a5345fae15db8b0b36a0fafb150437dc955c58d9bab2c81ca466440438e13cf3ea1e32661fdebc70e7d4de76f75e4d78e3cdc787703908cb06e87711e79f50f19330fef0eef82d0b5be0a6bf0e1fe4d782d8d4cf0cdce3f) (bKA 0x18eccc15b06053010d8588818884498980607d02cd0460bd80646d090ac02ecbc9c04361625062092a6260181f58981a2a2f601d425a980b31e3028428309989150a0102ee3c1a12409648044b3af013d1fae7a27a40f5c105f8210249a5e7c125b8a1014646542b439cd735c4e6003ecc10262a9b046ec0180909848877e7bcb2cf2c41cb570444d3d9c00411a0f0810e3104c452fdafdfd7c2fbedcb76abfc48483cbc1c9cec218d2749f35f36be2453da0383ada4b044c3b649847c33d71415084d3e088085c52d3e288076ff0de09dafa8c2823c02aa8d78fa003b5c7a4a4228e7814b00c434281a21c7839ca950a6a7cb1d38b56a859ee92152a655d62e54902d7bcd901c10950153fff79c366909fc5c95e392c864e2b20518a0f0910eeccc15b06052f9c7af57c4c5f6312f97945374212a9915282f1af29a3fa434d034bbc12f9c7af57cac5f02565f2f28a6e85a490cd05151af297e96d040cedee4418106145250a4c0e0c0be48c810c2c01059c605142c050a88264a10a8042a02c1781058b196010637a280b25e2d58036affd60fa7f7d327e3e411fe238d75d7ccf90c3f8e7a7e0575731de63654e50cac9cd98cd8619f11352c5d07178ac0aa9e28fd1461b3af399f30a95401b0534200af5026d6d00c2466427438e7b5c91536214bae104faa52440b5d3b845909ab52028c8cc064871afd1461b20c11f7d6509fa80b5800fb4e9217cacce0236dba02088cc05887467c32fad184f000a5f110469d6021bd440787f08238a853112a898086064c90602459f4a60d126013d1e6c80e084a80a9fbf5dbf262c79e9c568afe102071e1c19322150bf67f84288c78b229c03108ce87e8727f53938c99cf9610d6273b5178cd4e7e200cb4e5760618a140c90e47))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r34,r35⟩,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩,⟨⟨⟨r42,r43⟩,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩⟩⟩,⟨⟨⟨⟨r51,r52⟩,⟨r53,r54⟩⟩,⟨⟨r55,r56⟩,⟨r57,r58⟩⟩⟩,⟨⟨⟨r59,r60⟩,⟨r61,r62⟩⟩,⟨⟨r63,r64⟩,⟨r65,⟨r66,r67⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKB:=tree85 d (fun i=>[JT,JU,JV,JW,JX,JY,JZ,Ja,Jb,Jc,Je,Jf,Jg,Jh,Ji,Jd,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jq,Jr,Js,Jt,Ju,Jv].getD i JT) (fun i=>[(s 4 6 12),(uAk),(uPl),(uUj),(uBk),(uBO),(uNf),((fun t=>jU (t%268435456) (t >>> 28))),(uDc),(uBg),(s 3 7 19),(uSB),(uJ7),(uFx),(uF7),(uDb),(s 3 8 24),(uPi),(uSO),(uBm),(s 3 8 20),(uEf),(s 3 8 17),(uCD),(uZb),(uPz),(uJ9),(uBP),(s 3 8 23),(uEs),(uNk),(uFa),(uZP),(uQE),(uBV),(uGW),(uB6),(uNl),(s 3 6 19),(uTK),(uDQ),(s 3 8 25),(uCA),(uac),(uCi),(uDK),(uIA),(uYU),(s 3 9 22),(uE),(uKe),(uU1),(uMA)].getD i (s 4 6 12)) (s 4 6 12) 7 5 6
theorem uClW {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36:ℤ}
 (r0:bZAz x22 x10)
 (r1:0<=x23)
 (r2:bZIh x23 x22 x32)
 (r3:bZAg x23 x22 x32)
 (r4:0<=x24)
 (r5:bZGJ x24 x32 x10 x8)
 (r6:bZx x24 x32 x10 x8)
 (r7:bZBg x24 x15)
 (r8:bZJ0 x25 x22)
 (r9:bZGG x25 x22 x8 x19)
 (r10:bZBt x25 x22 x8 x19)
 (r11:bZBf x26 x8)
 (r12:bZBf x26 x25)
 (r13:bZCX x26 x8 x25)
 (r14:bZAV x27 x36 x2 x18 x3)
 (r15:bZBz x28 x30 x36 x0 x3)
 (r16:bZFC x2 x3 x16)
 (r17:bZFJ x5 x4 x11)
 (r18:bZAf x5 x12)
 (r19:bZC3 x17 x35 x13)
 (r20:0<=x18+(-8)*x14)
 (r21:0<=x8)
 (r22:0<=x19)
 (r23:bZCB x8 x19 x29 x34)
 (r24:bZAy x32 x29 x17)
 (r25:bZBM x32 x29 x17)
 (r26:0<=x22)
 (r27:bZAz x22 x32)
 (r28:bZE8 x10 x20)
 (r29:bZAt x21 x23)
 (r30:bZDk x34)
 (r31:0<=x0)
 (r32:0<=x36)
 (r33:bZCa x29 x9 x0)
 (r34:bZBM x1 x9 x18)
 (r35:bZCr x29 x17 x8 x2 x15 x1)
 (r36:bZAt x30 x26)
 (r37:bZHR x30 x3)
 (r38:bZBI x31 x27)
 (r39:bZEY x31 x28)
 (r40:0<=x17)
 (r41:0<=x18)
 (r42:0<=x35)
 (r43:bZES x5 x20 x8 x2)
 (r44:bZDu x5 x20 x8 x2)
 (r45:bZCR x6 x29 x17 x21 x8 x2)
 (r46:bZBb x6 x29 x17 x21 x8 x2)
 (r47:bZBn x4 x29 x17 x3 x8 x2)
 (r48:bZB3 x4 x29 x17 x3 x8 x2)
 (r49:bZB9 x7 x29 x17 x35 x8 x2)
 (r50:bZBs x5 x6)
 (r51:bZHW x2 x3 x16)
 (r52:bZM7 x5 x4 x11 x33)
 (r53:bZDi x5 x12 x6 x33 x7 x17 x35 x13)
 (r54:0<=(-1)*x18+8*x14)
 (r55:0<=-1+(-2)*x20+x21+x31+x2+(-1)*x33)
 (r56:bZV x13)
 (r57:bZV x3)
 (r58:bZV x29)
 (r59:bZIb x5 x12 x20 x2)
 (r60:bZMJ x11 x21 x6)
 (r61:(0<=-1+(-1)*x11+(-2)*x8+(-1)*x6+x29+2*x17+(-2)*x2+(-4)*x16\/0<=x11+2*x8+x6+(-1)*x29+(-2)*x17+2*x2+4*x16))
 (r62:(0<=-1+x22+(-1)*x10+(-1)*x24+(-1)*x32+(-1)*x8+x15\/0<=(-1)*x22+x10+x24+x32+x8+(-1)*x15))
 (r63:(0<=-1+(-2)*x24+(-1)*x32+2*x15+x20+2*x2+x6\/0<=2*x24+x32+(-2)*x15+(-1)*x20+(-2)*x2+(-1)*x6))
 (r64:(0<=-1+(-2)*x10+(-1)*x11+(-1)*x32+x21+x20+2*x2+2*x6+(-2)*x24+2*x15\/0<=2*x10+x11+x32+(-1)*x21+(-1)*x20+(-2)*x2+(-2)*x6+2*x24+(-2)*x15))
 (r65:(0<=-1+(-3)*x22+(-1)*x10+x8+(-1)*x29+(-1)*x17+x20+x21+x9+(-2)*x3+3*x2+x6+(-1)*x16+(-1)*x33+x18+(-5)*x14+(-1)*x24+x15\/0<=3*x22+x10+(-1)*x8+x29+x17+(-1)*x20+(-1)*x21+(-1)*x9+2*x3+(-3)*x2+(-1)*x6+x16+x33+(-1)*x18+5*x14+x24+(-1)*x15))
 : False := by
 exact Gap74.uci (jYh x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36)
  (b 33 (b 16 (b 8 jVyB (b 12 (b 10 (b 9 jVc6 (l (q jVjx))) (b 11 (l jVc7) (l jVju))) (b 14 (b 13 jVR2 (l jVR1)) (b 15 (l (o jVyC jVmI)) (l (o jVyD jVyE)))))) (b 24 (b 20 (b 18 (b 17 jVLW jVSr) (b 19 jVSs (l (q (a jVeT jVAT))))) (b 22 (b 21 jVfJ jVBJ) (b 23 jVBe (l (q jVk8))))) (b 28 (b 26 (b 25 (l (q (a jVOY jVAo))) (l jVk9)) (b 27 jVCH (l (q jVeU)))) (b 30 (b 29 jVKQ (l jVPW)) (b 31 jVWw (b 32 jVA9 jVFA)))))) (b 49 (b 41 (b 37 (b 35 (b 34 jVZu jVIN) (b 36 (l jVyF) (l (q (a jVy jVV))))) (b 39 (b 38 jVdN (l (o jVDA (q jVXE)))) (b 40 (l jVyG) jVB2))) (b 45 (b 43 (b 42 jVBo jVD7) (b 44 jVI7 jVNb)) (b 47 (b 46 (l (q jVlA)) (l (q jVlB))) (b 48 (l (q jVlC)) (l (q jVlD)))))) (b 57 (b 53 (b 51 (b 50 (l (q jVlE)) jVEr) (b 52 jVN1 (l (q (a jVPz jV0))))) (b 55 (b 54 (l jVyH) jVfK) (b 56 (l (q (a jVyI jV4))) jVCf))) (b 61 (b 59 (b 58 jVNA (l (o (q jVNN) (q jVd)))) (b 60 (l (o (q (a (a (a jVEJ jVN) jVl) (v 2))) (q (a (a (a jVE jVI) jVS) jVH)))) (l (o (q (a (a jVDn jVW) (v 6))) (q (a (a jVG jVx) jVQ)))))) (b 63 (b 62 (l (o (q (a (a (a (a (a (a jVDn jVAJ) jVQ) jVd) jVAz) jV8) jVCs)) (q (a (a (a (a (a (a jVG jVAE) (v 6)) jVw) jVAo) jV7) jVCM)))) (l (o (q (a (a (a (a (a jVGV jVD) jVp) jV5) jVA) jVM)) (q (a (a (a (a (a jVb jVB) jVf) jV3) (v 8)) jVo))))) (b 64 (l (o (q (a (a (a (a (a (a jV2 jVBN) jV5) jVAX) jVS) jV7) (v 6))) (q (a (a (a (a (a jVBS jV3) jVAe) jVl) jV8) jVQ)))) (b 65 (l (o (q (a (a (a (a (a (a (a (a (a jV2 jVAA) jVJ) jV5) jVW) jVS) jV7) jVAx) jVBN) jVAX)) (q (a (a (a (a (a (a (a (a jVAG jVG) jV3) jVx) jVl) jV8) jVAy) jVBS) jVAe)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jV2 jVHg) jVD) (v 8)) jVw) jVg) jVS) jVW) (v 9)) jVAV) jVC6) (v 6)) jVr) jV4) jVZ) (m (-5) jVK)) jVp) jVM)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVHh jVB) jVA) jVd) jVT) jVl) jVx) jVC) jVAr) jVDp) jVQ) jVc) jV0) jVn) (m 5 jVK)) jVf) jVo)))))))))))
  (d 38 (bKB 0x19d1d9a9c22e23390ddc8e073129c4e0161b90c020a1a112a0a41040082b47914003c2f21c1409491490c28122cb59500644e046b83b3d09640ad43935113171f1f085560023d280c87cedcf5ab6174c89ae3782476ef801b0b816a80414342274820801090258f22800701ec8f4242bb470a08b74410d0ec5002407021d) (d 59 JT (d 3 (d 39 (bKB 0x7a4562632121146940b1b8402c42b00701ec9ca2420e164e2e048330f671b060d11da9c393511317a4610aac0047a50170f9d0e2c92269c5074b7fc55018450783a3f3b73d6ad85d321eb9de091dbbe006c2e09) (d 58 JW (d 56 (bKB 0xc83cf0e46851ab15a34f4a4512e29110305130b012050591401351c08485074110050a77a427479a86852ccf0e63aae1dc716ef8304807a9129ee18a69eb014226602f1f96bcce9e63d18fb81004c2b346f3c220daec0489f793c0e474f81d960f738080800274023d849e9b09d2e2834e43aebb13563e2e3af27233136f380da3f8605010690c14d808561708062c2d061cd010485697acac03043b9083060a042a8b918106421370a00367f11cf160c5fc360fb6e089505610c0aee0c6c18912b3d5b0b8ee34e7bb135620262e3d722436f380c9be1c140862102680890284045062886a1224840da4c02a33b50d0a7874ef3d5ce10f3a10f57053de246e9e0405f460214688aa0142d110829a1891438940084ae3c3a73cf4b9c20f3a10f5f013cf127a781093c6850c95222f) (bKB 0x350f0d0a32393c3e9f5cb3d714993e526bc0cb930c113a6028c9088503f824940422d4025144311101642200701e43142a984a0a13072da909292d1700ecdc9799d634d2f820130030b7405b0886f4b02297a8e9de7a79e102630fd89de3216e9e02048ca04a3f6472787221294088ea022616a2200a49d061414a508a04846071f1048a985c01e8fa5e6758c9a5f040130030b570036113e9604517641a7a52285f959caf23995eab05ba107e998ae08ae57a110db3901643ff959c9f17993e9b33a107e919b6bdc9f4221b47602983bd213fcace4fc5f327e9d81ee840fd21bebae4fd089d0cf0adfe342825e6758d34be107e4185ba02d84437a5810bdd9799d632697c207eb0b5561106f4b01e7792f33ac64d2f840fc830b570036113e960429f1e786472342900c7028082828480584220284280f2b6262442242c84f01739cf1e7bdc673ac24d2009a70b5569106f4b0224f8f8b9efbc73cf5c426c9049b3c3abaf94c94fd3a050df141a646a388411008584e0490494011241302028b8250507310404224a275c9201cb5d916c4a12012a1080a8832880a218cb18380f1a646312848050202cc64e86242d00440d11d9168fcf1d1e0b521d42a04c50a7b900a9a8040cf147a1a647a65910911a644bf63bd7abde17dcf20faa9ebe7e1941f4fa39a6aadbf8c81731d90e8fb1cf5eaf785f73c81f551ebe7e194cbf4734d4efe3205abf1a648281452422238280e65b812139183e82e00896e5591e909d10e0a0431081340489c111418a21a8489210369300a55e53)))) (d 56 (bKB 0xd49ce8343c283c3a779eae704098043c02c14f7891ba78081232e148fc97874ef3d5ce0813187806def12374f0202f8a7874ef3d5ce10f3a10f00b053de246e9e0437f23010a3445500a1688840103a189143894008eee3c7874e79e97382026010f013013cf127a78115bc7874e79e973841e7421e0260279e24f4f022b38d20214688b2921008302b3c9400644e9c3ce5c4685368e69cb85e86851cecf4fa430b6f19a221f3533d3f1d4889450333e60a60c4ccd4db3ad1103baf8e41067cf27a33cee8464f9921423a3bdf1f4ec22a08b939a28b93bffeaca2a0735f7f775a6e6578ce63f18a404bce40578af58658c975d612f44f32bcec012f4160b612ea4bad56092099f14c7e3e3a3d6df263e37cf186871a249025d0950f8f8f918f869756d2a2f8973e1025d50b50af8e972dec106143e2b8fc7aefcf9f9ca4e1987bf2e76173ae6218946d7bb028abf9f352257243961221f34438d81940811e1129124eeb6028090b8683f7c1c722d7b162c529e505198d18dc6814893242d1add6805012150bc7e28348742c2c246402426325086c4a1a02462c6c0423284c248a5a01953ce3e3b66c98f302847918163ed48660872a5ec192369e533030a38d3f0640415db356028cd9373e8e91d23ab3d60a8ab6104a218de474c3a136ff83264716504c718197f9084d8214fd7473d1514b3cb42474d15d1942305888d8d0b91ad4a301804850341fc5823f) (bKB 0x1d1a9386878525e1d3bcf4f7c204c021ecc05b12374f0102465c271f8e5e0e4ecea6f41010307ba3844693c03fa7144bc3a779e9ef8879d087b3016c48dd3c082ff8bc639e49bd041e483da8e084324f00f67c7a5e1d39e7a3df08098043d3b003624f4f021b7a5e1d39e7a3df1079d087a76006c49e9e0436797261f40f7a4e0ec94c9c0572e9c3c34e5c45368e063e3f415d80b3564c580a2fd35f24d149a020428158fcae5c708d0a63709c0ea3a0d8e876e2545e0743921900e2391d10418aabc063871cd2b60f736123d724b9455074208da6b80f17c438281292250091382418536040621226050d65402957c11a35)))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r33,r34⟩,⟨r35,r36⟩⟩,⟨⟨r37,r38⟩,⟨r39,r40⟩⟩⟩,⟨⟨⟨r41,r42⟩,⟨r43,r44⟩⟩,⟨⟨r45,r46⟩,⟨r47,r48⟩⟩⟩⟩,⟨⟨⟨⟨r49,r50⟩,⟨r51,r52⟩⟩,⟨⟨r53,r54⟩,⟨r55,r56⟩⟩⟩,⟨⟨⟨r57,r58⟩,⟨r59,r60⟩⟩,⟨⟨r61,r62⟩,⟨r63,⟨r64,r65⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uClX {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:bZAz x20 x10)
 (r1:bZAg x21 x20 x29)
 (r2:bZx x22 x29 x10 x8)
 (r3:bZBg x22 x14)
 (r4:bZGG x23 x20 x8 x17)
 (r5:bZBt x23 x20 x8 x17)
 (r6:bZCX x24 x8 x23)
 (r7:bZAV x25 x33 x2 x16 x3)
 (r8:bZFJ x5 x4 x11)
 (r9:bZAf x5 x12)
 (r10:bZC3 x15 x32 x13)
 (r11:0<=x8)
 (r12:0<=x17)
 (r13:bZCB x8 x17 x26 x31)
 (r14:bZAy x29 x26 x15)
 (r15:0<=x20)
 (r16:bZAz x20 x29)
 (r17:bZE8 x10 x18)
 (r18:bZAt x19 x21)
 (r19:bZDk x31)
 (r20:0<=x0)
 (r21:0<=x33)
 (r22:bZCa x26 x9 x0)
 (r23:bZBM x1 x9 x16)
 (r24:bZCr x26 x15 x8 x2 x14 x1)
 (r25:bZAt x27 x24)
 (r26:bZHR x27 x3)
 (r27:bZBI x28 x25)
 (r28:0<=x16)
 (r29:0<=x32)
 (r30:bZBb x6 x26 x15 x19 x8 x2)
 (r31:bZBn x4 x26 x15 x3 x8 x2)
 (r32:bZB9 x7 x26 x15 x32 x8 x2)
 (r33:bZAE x6 x4 x7)
 (r34:bZM7 x5 x4 x11 x30)
 (r35:bZDi x5 x12 x6 x30 x7 x15 x32 x13)
 (r36:0<=-2+(-2)*x18+x19+x28+x2+(-1)*x30)
 : False := by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33)
  (efl jVI1 jVuM (l jVjm) jVXF (l (q (a (a (a jVU jVA7) jVA) jVT))) (l (o (q (a jVH1 jVE2)) (q (a (a (a jVR jVBO) (v 8)) jVg)))) (l (o (q (a jVp (v 8))) (q jVfF))) (l (o (q jVmJ) (q (a (a jV9 jVr) jVP)))) jVSr jVSs (l (q (a (a jVEG jV3) jVAT))) jVBJ jVB2 (l (q (a (a jVco jVBl) jVt))) (l jVmK) jVB1 (l jVjn) (l jVl5) jVNV jVKv jVA9 jVCZ jVMB (l (q (a jVGT jVAj))) (l (q (a (a (a (a (a jVs jVo) (v 8)) (v 2)) jVK) (v 1)))) (l (q jVNP)) jVfL (l jVmL) jVCP jVDO (l (q (a (a (a (a jVab jVAX) jVi) jVAJ) jVBi))) (l (q (a (a (a (a (a (v 4) jVs) jVAe) jVP) (v 8)) jV7))) (l (q (a (a (a (a jVQ4 jVo) jV5) (v 8)) (v 2)))) jVCu (l (q (a jVPz jVa))) (l (o (q (a jVfC jVa)) (q (a (a (a (a (a jVF (v 6)) jVM) jV5) jVAf) jVa)))) (l (q (a (a (a (a (a jVAc jVAq) jVh) jVu) (v 2)) jVy))))
  (d 27 (d 35 (d 1 (d 33 (d 6 (jU 5310866 0x1eccc7994f00dc7cdf78798c4e3e) (d 5 (jU 5310867 0x1eccc7994f00dc7cd77c798c03e3e) (jU 5310868 0x1eccc7994f00dc7cdb508798c03e3e))) (jU 4264337 0x19c6328cef810f5e8002db43c)) (jU 4262415 0xc44705d187820150d1361e)) (d 1 (jU 4264464 0x31aca339f021ebd0001a343c) (jU 4262417 0x33170d30f3c11e048c003451e))) (d 1 (d 7 (s 3 5 11 0x25cd5223643510) (d 6 (d 35 (d 33 (jU 5310868 0xf6663cc678f44dc7cdf707987a4e3e) (jU 4262293 0x63ccc6999802c11e6f300f98251e)) (jU 4262292 0x332e34ccc01608f379803cb8251e)) (d 33 (d 35 (d 5 (jU 5310869 0x1eccc798cf1e89b8f9e7c7987a23e3e) (jU 5310870 0xf6663cc678f44dc7cd35807987a23e3e)) (d 5 (jU 4262294 0x19971a66600b0479e3000cb801d1e) (jU 4262293 0x332e34ccc01608f359823cb801d1e))) (d 5 (jU 4262295 0xc7998d333005823cd1834b9808151e) (jU 4262294 0x63ccc6999802c11e6b304f9801d1e))))) (d 7 (s 3 6 12 0x45655242020e415420) (d 35 (d 6 (jU 4262292 0x311383cc01b0f040506898261e) (d 5 (d 2 (jU 5277977 0x1e2d7169e9070e9cc93e99665a1e939093e) (jU 5277977 0x1e2d7169e9070e9cc93e194765a1e9390942)) (jU 4229526 0x3a4e19c7034a7800c0721c0729e))) (d 6 (jU 4262293 0x665c6999802c11e049803cb8251e) (d 5 (jU 4262295 0x332e34ccc01608f003000cb801d1e) (jU 4262294 0x19971a66600b047821823cb801d1e)))))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKC:=tree85 d (fun i=>[Jw,Jx,Jy,Jz,J0,J1,J2,J3,J4,J5,J6,J7,J8,J9].getD i Jw) (fun i=>[(uCs),(uAU),(uGj),(uJU),(uGk),(uAA),(uGW),(uKk),(uOA),(s 4 10 19),((fun t=>jU (t%268435456) (t >>> 28))),(s 4 13 21),(s 4 6 13),(uJg),(uBv),(uIW),(uYT),(uMA),(uHT),(uIC),(uBg),(s 3 8 20),(uKs),(s 3 10 22),(uQz),(uJp),(uBX),(uA6),(uEB),(uAG),(uAx),(uEx),(s 4 14 21),(uDQ),(uFA),(uDx),(s 4 12 20),(uWB),(uEh),(uLd),(uVj),(uBK),(uNj),(uAe),(uBo),(uDq),(uCG),(uRG),(uSn),(uAX),(uS1),(uCd),(uIY),(uHt),(uLe),(uCD),(uI4),(uEH),(uVE),(uIi),(uGx),(uAt),(uE3),(uWX),(uQs),(uJr),(uLC),(uGy),(uUy),(uEK),(uCQ),(s 4 6 15),(uBm),(uBV),(uF2),(uEL),(uP3),(uC6),(uJz),(uDs),(uER),(uBI),(uCy),(uDo),(uCP),(uBz),(uG8),(uAj),(uID),(uUj),(s 3 8 24),(uC9),(s 3 10 29),(uAw),(uIe),(s 3 9 28),(uCm),(uJ6),(uYn),(uKF),(uCB),(uBi),(uH2),(uCW),(uOs),(uM0),(uM4),(uC0),(s 4 10 22),(uFv),(s 3 11 28),(uCA),(uMi),(uFg),(uDC),(uDK),(uXX),(uFe),(uA9),(uFw)].getD i (uCs)) (uCs) 7 4 7
theorem uClY {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37:ℤ}
 (r0:bZAz x22 x10)
 (r1:0<=x23)
 (r2:bZIh x23 x22 x33)
 (r3:bZAg x23 x22 x33)
 (r4:bZAt x24 x10)
 (r5:bZCW x24 x10 x33 x22)
 (r6:0<=x25)
 (r7:bZGJ x25 x33 x10 x8)
 (r8:bZx x25 x33 x10 x8)
 (r9:bZBg x25 x15)
 (r10:bZAz x25 x15)
 (r11:bZH7 x26 x22)
 (r12:bZGF x26 x22 x8 x19)
 (r13:bZBa x26 x22 x8 x19)
 (r14:bZJk x27 x8)
 (r15:bZBf x27 x26)
 (r16:bZDH x27 x8 x26)
 (r17:0<=x28+x18+x3)
 (r18:bZAV x28 x37 x2 x18 x3)
 (r19:bZBz x29 x31 x37 x0 x3)
 (r20:bZFC x2 x3 x16)
 (r21:bZFJ x5 x4 x11)
 (r22:bZDj x5 x12)
 (r23:bZAf x5 x12)
 (r24:bZC3 x17 x36 x13)
 (r25:0<=x18+(-8)*x14)
 (r26:0<=x8)
 (r27:0<=1+x19)
 (r28:bZE2 x8 x19 x30 x35)
 (r29:bZCB x8 x19 x30 x35)
 (r30:bZAy x33 x30 x17)
 (r31:bZBM x33 x30 x17)
 (r32:0<=x22)
 (r33:bZAz x22 x33)
 (r34:bZIQ x10 x20)
 (r35:bZIx x21 x23)
 (r36:0<=x35)
 (r37:bZDk x35)
 (r38:0<=x0)
 (r39:0<=x37)
 (r40:bZCa x30 x9 x0)
 (r41:bZEv x30 x9 x0)
 (r42:bZBM x1 x9 x18)
 (r43:bZCJ x33 x22 x10 x8 x2)
 (r44:bZC3 x24 x8 x2)
 (r45:bZCr x30 x17 x8 x2 x15 x1)
 (r46:bZAt x31 x27)
 (r47:bZHR x31 x3)
 (r48:bZBI x32 x28)
 (r49:bZEY x32 x29)
 (r50:0<=x17)
 (r51:0<=x18)
 (r52:0<=x36)
 (r53:bZES x5 x20 x8 x2)
 (r54:bZDu x5 x20 x8 x2)
 (r55:bZCR x6 x30 x17 x21 x8 x2)
 (r56:bZBb x6 x30 x17 x21 x8 x2)
 (r57:bZBn x4 x30 x17 x3 x8 x2)
 (r58:bZB3 x4 x30 x17 x3 x8 x2)
 (r59:bZB9 x7 x30 x17 x36 x8 x2)
 (r60:bZBs x5 x6)
 (r61:bZBs x6 x5)
 (r62:bZA2 x5 x6)
 (r63:bZAE x4 x7 x6)
 (r64:bZAE x6 x4 x7)
 (r65:bZHW x2 x3 x16)
 (r66:bZM7 x5 x4 x11 x34)
 (r67:bZDi x5 x12 x6 x34 x7 x17 x36 x13)
 (r68:0<=(-1)*x18+8*x14)
 (r69:0<=-7+(-2)*x20+x21+x32+x2+(-1)*x34)
 (r70:bZBP x30 x9)
 (r71:bZV x12)
 (r72:bZB4 x15)
 (r73:bZD9 x5 x11 x8)
 (r74:(0<=1+2*x12+x20+x8+3*x2+(-1)*x16+3*x32\/0<=-2+(-2)*x12+(-1)*x20+(-1)*x8+(-3)*x2+x16+(-3)*x32))
 (r75:(0<=-5+2*x10+x5+(-1)*x11+(-1)*x20+x21+x2+x6+(-4)*x16+x32+x37\/0<=4+(-2)*x10+(-1)*x5+x11+x20+(-1)*x21+(-1)*x2+(-1)*x6+4*x16+(-1)*x32+(-1)*x37))
 (r76:(0<=-2+x12+(-1)*x20+x2\/0<=1+(-1)*x12+x20+(-1)*x2))
 (r77:(0<=-5+(-1)*x20+(-1)*x8+(-3)*x3\/0<=4+x20+x8+3*x3))
 (r78:(0<=2+(-1)*x25+x33+x8+x15+(-1)*x11+(-1)*x30+(-2)*x17+x20+x21+2*x2+x6+x3+(-1)*x32+x12\/0<=-3+x25+(-1)*x33+(-1)*x8+(-1)*x15+x11+x30+2*x17+(-1)*x20+(-1)*x21+(-2)*x2+(-1)*x6+(-1)*x3+x32+(-1)*x12))
 (r79:(0<=2+4*x22+(-1)*x26+(-2)*x8+(-1)*x19+2*x5+(-1)*x11+3*x30+x35+(-1)*x20+(-1)*x21+(-1)*x18+(-2)*x2+3*x17+(-1)*x15+(-2)*x6\/0<=-3+(-4)*x22+x26+2*x8+x19+(-2)*x5+x11+(-3)*x30+(-1)*x35+x20+x21+x18+2*x2+(-3)*x17+x15+2*x6))
 (r80:(0<=x12+(-1)*x13+(-1)*x18+x2+(-1)*x3\/0<=-1+(-1)*x12+x13+x18+(-1)*x2+x3))
 (r81:(0<=-3+(-1)*x11+x12+(-2)*x8+(-3)*x2+(-1)*x6+x30+2*x17+(-1)*x3\/0<=2+x11+(-1)*x12+2*x8+3*x2+x6+(-1)*x30+(-2)*x17+x3))
 (r82:bZHP x8 x30 x14)
 (r83:bZN1 x33 x17 x22 x2)
 (r84:bZV x13)
 (r85:bZa x16)
 (r86:bZa x14)
 (r87:bZL5 x8 x17 x9 x18)
 (r88:(0<=-4+(-1)*x22+(-1)*x10+(-1)*x11+(-2)*x33+x30+2*x17+(-2)*x3+(-1)*x8+(-2)*x2\/0<=3+x22+x10+x11+2*x33+(-1)*x30+(-2)*x17+2*x3+x8+2*x2))
 (r89:(0<=-1+(-1)*x10+(-1)*x8+x17+x9+(-1)*x2\/0<=x10+x8+(-1)*x17+(-1)*x9+x2))
 (r90:(0<=x15+3*x14+x8+(-1)*x33+x10+(-1)*x16\/0<=-1+(-1)*x15+(-3)*x14+(-1)*x8+x33+(-1)*x10+x16))
 : False := by
 exact Gap74.uci (jYj x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37)
  (b 45 (b 22 (b 11 (b 5 (b 2 jVc5 (b 3 (l (q (a jVdA jV0))) (b 4 jVl0 (l (q jVdM))))) (b 8 (b 6 (l (o (q jVc4) jVyJ)) (b 7 jVBv (l jVmM))) (b 9 (l jVmN) (b 10 jVPR jVVe)))) (b 16 (b 13 (b 12 (l (q (a jVMK jVEb))) (l (q jVyK))) (b 14 (l jVyL) (b 15 (l (q (a jVLu jVA))) jVNg))) (b 19 (b 17 (l jVyM) (b 18 (l jVwW) (l (o jVyN jVk7)))) (b 20 (l jVyO) (b 21 jVLW jVSr))))) (b 33 (b 27 (b 24 (b 23 (l (q jVfB)) jVSs) (b 25 (l jVyP) (b 26 jVfJ jVBJ))) (b 30 (b 28 jVK6 (b 29 (l jVyQ) (l jVyR))) (b 31 (l jVl1) (b 32 (l jVl2) jVCH)))) (b 39 (b 36 (b 34 (l jVl3) (b 35 jVPY jVVg)) (b 37 jVD7 (b 38 jVXD jVA9))) (b 42 (b 40 jVEK (b 41 jVfM jVfN)) (b 43 jVIN (b 44 (l (o (q (a (a jV0 jVb) jVD)) (q (a (a (a jVLp jVb) jVA) jV8)))) (l jVyS))))))) (b 68 (b 56 (b 50 (b 47 jVyT (b 48 (l jVmO) (b 49 (l jVlv) jVlw))) (b 53 (b 51 jVB2 (b 52 jVBo jVFA)) (b 54 jVI7 (b 55 jVNb (l (q (a jVyU jVBB))))))) (b 62 (b 59 (b 57 (l jVyV) (b 58 (l jVyW) (l (q (a jVyX jV8))))) (b 60 (l (q (a jVyY (v 2)))) (b 61 jVEr jVDI))) (b 65 (b 63 jVDl (b 64 jVDe jVCu)) (b 66 jVN1 (b 67 (l (q (a jVPz jVAC))) (l jVyZ)))))) (b 79 (b 73 (b 70 (b 69 jVfK (l jVya)) (b 71 (l (o (q (a jVJN (v 9))) jVjC)) (b 72 jVDM jVIg))) (b 76 (b 74 (l (o (q (a (a jVEJ jVJ) jVA)) (q (a (a jVE jVG) (v 8))))) (b 75 (l (o (q (a (a (a (a (a (a (k 1) jVAL) jVS) (v 8)) jVC6) jVr) jVVW)) (q (a (a (a (a (a (a jVAc jVAP) jVl) jVA) jVDp) jVc) jVLG)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVBU jVAG) (v 5)) jVJ) jVl) jVW) (v 2)) (v 6)) jVCs) jV3) jVAB)) (q (a (a (a (a (a (a (a (a (a (a (k 4) jVAA) jVE) jVG) jVS) jVx) jVH) jVQ) jVCM) jV5) jVAS)))))) (b 77 (l (o (q (a (a jVLc jVl) (v 2))) (q (a (a jVGz jVS) jVH)))) (b 78 (l (o (q (a (a (a jVBU jVl) jVA) jVCo)) (q (a (a (a (k 4) jVS) (v 8)) jVCi)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a jVVZ jV0) (v 8)) jVM) jVJ) jVy) jVAo) jVS) jVW) jV7) (v 6)) (v 3)) jV5) jVI)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a jVdB jV4) jVA) jVo) jVG) jVa) jVAz) jVl) jVx) jV8) jVQ) jVP) jV3) jVN)))))))) (b 85 (b 82 (b 80 (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 2) jVEn) jVs) jVAJ) jVi) jVA8) jVJ) jVOj) jVAO) jVl) jVx) jVn) jV8) jVFb) jVo) jVAy)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVAa jVEb) jVV) jVAE) jVh) jVAv) jVG) jVGk) jVAW) jVS) jVW) jVZ) jV7) jVGh) jVM) jVAx)))) (b 81 (l (o (q (a (a (a (a jVI jVk) jVn) (v 2)) jVP)) (q (a (a (a (a jVFU jVL) jVZ) jVH) (v 3))))) (l (o (q (a (a (a (a (a (a (a jVSb jVI) jVAJ) jVDp) jVQ) jVa) jVAz) jVP)) (q (a (a (a (a (a (a (a jVSc jVN) jVAE) jVC6) (v 6)) jVy) jVAo) (v 3))))))) (b 83 (l (o (q (a (a jVIn jVCE) jVq)) (q (a (a jVEe jVBf) jVK)))) (b 84 (l (o (q (a (a (a jV4 jVg) jVO) (v 2))) (q (a (a (a jVLp jVT) jVb) jVH)))) jVCf))) (b 88 (b 86 jVEI (b 87 jVEh (l (o (q (a (a (a jVA jVT) (v 9)) jVn)) (q (a (a (a jVCy jVg) jVC) jVZ)))))) (b 89 (l (o (q (a (a (a (a (a (a (a (a jVcy jVD) jVJ) jVDR) jVa) jVAz) jVAV) jVA) jV8)) (q (a (a (a (a (a (a (a (a jVcz jVB) jVG) jVC0) jVy) jVAo) jVAr) (v 8)) jV7)))) (b 90 (l (o (q (a (a (a (a jVEX jVA) jVT) (v 9)) jVH)) (q (a (a (a (a jVB (v 8)) jVg) jVC) (v 2))))) (l (o (q (a (a (a (a (a jVM jVG3) (v 8)) jV4) jVB) jVr)) (q (a (a (a (a (a jVFp jVIh) jVA) jV0) jVD) jVc)))))))))))
  (d 48 (bKC 0x10c0d9c7f487e1f95850f0098200ea6a780e84ece3fa43f0fcac287af8200ea6a780e03e0d9424e0fe670780881ea4a8f2780d02ef1050a8a4b1901c3ca892305c00c01f02808a8a4b1901c3ca8482a305c00e00e09) (d 70 (uAA 0x9d41402721203a) (d 67 (d 5 (bKC 0xc51c41300c4835939d3d3ebce8f8f1096e3c1ec74a33d527db74e8141de89c160b28c262613006031a4181c66323b046437a098b00179cf050aa22551c446418b136b2092a00e1bf2c88d134d513f4cc9af85e2fcbeff9f344ecfd93507e50b127a97507eda52a1539fd420766b8cb6fb51c7823a478eca5944241fb9009856e358915a6084440c44feb587467a1c5e9b8361b96ebe0a1a28108186a0c1b840e8c1ca061b89a4814819fb940c07e63b8a310c0739c0708e845112920c6a042c52a82451145083a90a847006e5f93403a9ba2a5756aa9ab147ab1494148714bc0739d6951c861cf86c17606c5b9270b0b13330309a0c9818d28dbb930d191bd260050579a493033d3a7ae64c4056b942d4b1e36456b6a204053cc4a41d1fe81d5fe5fe5c48f68d7f2776b556bf8078f958f6aff56a04849488742bcd517fb6fa7fac798e066ff3f9bc9e0af051877aef9df119c1fc69de04189098762bf0e404460b0990e1700907432d6483423fd18484fa00844bb01824940abd9444500324b920c3c9c9ebc6820ae1dc1652666115d665101091f012c7765d3978e0d8176772298f2123141839fe01210ff3e7f1949a92b8f0b457952ad6e800e8ff0282848c808248222042c888c3382454c920120ee41280c347f1ee97e97f58bf0bab80562f90eaaca2fc01065eec7884e2fd0e812224281e8aefa3dd2fd2febbd5c5c0002bbc43aaaade3e14bdc18f01009ef50e812624261e8aef008d3f4f72bf2bfcbfa6015d7e37a773004157b4076227afd6f40404d0986e2b8fd3dcafcaff2fe8c00aebf1bd3b5a4357b598427afd6f40408d0906c2b83120d0bd27eb26b268547910f359d599505457905ce7e4550244e9a759b51544f915ce049c90b0902b8f48bd496a4b4051c923d2aae5562a05457242799f243e653434d55aa89513c929e6052090a8962b8af00920d3a538708137a9c04749a490215ab3e07c004e4e4b0a13bd2106237a7504e439084273ca7ac287373372350d55b427eb270d5d26dcad5354f3c9ad049c90a88c2b90a2b36c26843448f25002833bc024c0d28fd3dcafcaff2fe8c00aebf1bd05f09da4157b598cebf5bd010234241b8ae2404701b60db04490b613a24cc65412a79992d82886b66421ccca6800a3053ad8a880228bf25283f01eb9d5fab731763bac496c7372ee4b8ceb5da1b1edc810225241b0ae40440c832088922c0908c0103c25201024410709419211001809e37ae5cb9b74def2626041f14e74686e9e5acb74543371e1708e0d8e3b2630436703c0108612d8433c4f00f87e83063452848b4381c7a92c648e42e00f06e0d9424e0de6f0780881ea4a8f2780d02ef1050a8a491b01c3ca892305c00c01f02808a8a491b01c3ca8482a305c00e00e59) (bKC 0x1311c0c482154fd596100f2ff83fef73f2b13233a633873f292339ff1fd36c435c12c2c061f1eb073f67d262d822b8f5d2038aeea46972925c9c49747554d9521d0f974a47d959d816b7e5cc4c28044c8c42cc4444ce18666848244d08088e5c01636f20acc20fbe9a9293f1305924b25e12cb39675204aecc8e3949fa1a437261bb5e3811e55f02fe645ed320cf994225f49833823a11e800ccf0927d8156ca53a7c45c22cf81e1442434280af65683e07e7d4c058536af15d0ca68bd179c725514ecb595a5348a9a3e1a2aaab00e23530220aef83a3f6fd33463f66039e1f05b2746f8fa65012b4f5886828e86a888800833ee97cf7f21448fb27680dca74e4c9aa09cf61eaa50994660c9d2560688fbfeec31cf1e3e78f83eb208f9fd31cb268b03a78988a0955cf46415cb43e078cb8ffb8bbcd047468a2fd3026b249500c95046574641426c436062c7c84e3f1cdb3cb0d4e9df2e02efdc13cb2d2e5a24fb749bf3f44af5a0627f91ad67b3d8d2859ee244a10049832020f29bce26c018090e0602bab401f5d38dc617aac263a71de24b8c73fa61fac9f28310cb8f3cb93baf3e3f526207ec3d253550d13faac9cf2f3d4f29c27469c3b6694b8a38c4f4948a28cbcf09cd982607970dd6350c08abf9057581e2ddda4791d73e64cba38000592f2cd9f90f17ce6f23a08139fcee06ebbb25ecbaed92c63aba7f800036506cbe5f481ed3da62108f87da6192dfc97a5f0171f332f3353629909c46990e63e020be0be4234bf831394b62e021f360392a022be3e5918d1f8347201a92434308ae67f99f813cf4a23f3d296bc5640fc0678661935c7e081e809307a3d703125785049f3c812bfa50078d70b12016934342f8af3c348ed831e7c139e3d5c9d62d2b11145793ea27b4226232a6172ce415d60f16eed23a5e5973fe4cba380005ab364e43d67cbd348e8204e4f3b81b9aecc7ed3d9d5a7f000274789d6eb7903cf26797b279104cf87cf47866afae0ebbf3ea616f8ecb232eae02035b262111a2eb9e872e832e98a1a7b354030090d8862b901edf5e72f0bc001cac1cc670395a79a1e11a2758050abde7be747cf4ebbc2e7f4001cbe72cb5c2e2ebf3eab32ba609be9f5d2e028c90e8802bbf9fcb8bac71c74cdf0275b24326fad1c13cbeafa04cb77d55c066a789d467b139aed7739318a4d727091f1781284424c42f0e9c9c4eb0c201f2c686080a3aa4182814912b0e24361c191845320b2e01027e48fc32484c2633218c646231b20c030091acd8c1501046015a6e2a7d56acf59eb16952ab172cfd3624a2c24b048a35e7a5411580a024321d0af028294424a87088640c0602256990244c0111ee0c4928403483a3fcf7abfabfd65fc7eaf1565f9baaf6a5fd1fbdc079f54e5fdba812124281f8ae43a3f9eeafd5fd65f8feb80565f36ebbd2fb7bfb1e21397edb819a5e83a3fcf7abfabfd65fc7eaf1565f9baafaa5fb7bdc079f665fdba812124241e8af44f083822090c294078004c782c220256c56d84a1be32a24ad0896dc4a5be01e24e40343a7f3e7d3983467d7860caec47053a60893a6bcb264f6a381823e3a747a8f51f38c7d44a3e479414564f2860511cf27ccf4691ed151393ea181ea2ede9b93f3e7d3b753aa7d786231ae38ecd4e8dbde5f8c3d8fc79d81aa1e2923f4a21d7d3dd5fabf1e189866d5fa3e236ec85c46f7f067788c462b0a04189498782ba8110826509942050b608d810e600393744dd627a09e9a7a64411788dd64f413d04f409e9092838c9bef3c7f1fc72d41c75d592c42c3c1247c69f67c70d3205e7fc0a0a5111224219050b8934226101011480447b925f)) (d 49 (d 3 (uJU 0x338fe90fd65e143d7c10075353c) (uGk 0x671fd21facbc287804c10075353c)) (d 76 Jy (d 3 (d 60 (bKC 0x4b4723454d204d503e64faf0ba79979c3cd2135fa3ea065b1b63339c7e3e7edcd81953e7cc9f7ae9e65df0f31e79eb92b86571f67339d3e63e7ebcf818d1e3441503cd7e739b7cc7961a9f083798a606198e3d1e2109d38016d2e3f0d799f3e6fc79361e9c3466fca9f0c552195329f823cd1a34fe9881c3cf50f35f9ce6df31e586a7c20de6298124cc61e8f10cd3801651e7e1af33e7cdf8f26c3d3868cdf953e18ae432a553f0479a367e9881b50e409ebc274ba5dbde173d58b52f4a365d1ec3048d1ee8b84cf948699523e19e1e4fe21eb4c21d9cce6ede4e3d1e2559d1289373968b7c109a392d139c423c944a683449448f6f9e25cee204c39f471ed82f7c397bf3c3a3f17df4a7d47916f8cc5748903d7c38f54e8e23a6df118224de40343f676df33cb0f7421bc853907a141ee98841e787cd3b016ccefd9db7ccf2c3dd086f214de7a1022e98841e787cd3b00a22332198affb3b6f99e587ba10de429d83d080f74c436787cd3b00a22332190aea924009a8bbc8a2c8d33e397c89151b7c22448d70f92c76321644c8f60106d2fbf54133fbb1cf1fd3e71d71cbf13e47a2f9cf48a08d97efdc0572b900d0fef39bc64d2f841bca70b749806c4213e96049278fef39bc64d2f841bca70b549426c4213e96049279fde7378c9a5f083794e16ae4a036219e960472397229a682c9388433caf25002f1f97ef9d4e5f3e6e6727bb9ad583e7634200e5f76850531ba6a0a3a111a1a421904018381322a711400447bbf130e9d5871e73a9c707d4e38f227e4c0ef408003c9897fdd85d17900d693d3766c7a99a96353124da2446ec919279122aad31244893cf0906cf38c9e6f38f5d331a799d083790dcf48401d244213ec5057139e9ed6366bd2f161e4cc38d911135890cba424564e2444cf2d8650fef2f70f5f6e6e1f4f539ae43d165cebb3b9d18baeb4740c6e461e1687175c07b0b9348100d541fdf9d5e1f1fb7c3e8d17f471381d0e6b1f829c58a0b199ca82c0a27fc94c07b078ff771e7cdf8f26e3d7864c19331e67c2f049932867e99ac30313fa5e072f3d43ffe5778cfc1fd3fecee1fe09917fcf2f0f4de7dc9ec40bc22e6e7d4f7a7a7a0a09e7b8fe09303d7dfb6b582bcabf2bc2be487582a2a82a8aaabc37440283d5f069aa5189a11a7abd37408cffd47efdaf03e4fe3e0fcc2fd3160d19d13e14952a8d326c9b39f4a4068fbbfb8e1e9ed9e1e98e7ae4c49c7c9e2e0324cd3e9d599f2e028490c86c2b883f0bd639e3fa7e71d1f0fbd13e4782bea0ba08065e4ca72e174d7d406af78bd63aeba7e71d1f0fbd13e4782bea0ba080653e4a72e174d7d4068f7aaf840347eb9933e97c67c29726a141b3205d8fc13640ca35e614284f2c741abbefaecb3d2ef0cf5cb51436c8338fc9a0810b5cc5144fd89c17baefd73267d2f8cf852e4d42836640bb1f8a14590208d79850cdd9e1a3ce4034deb9932dea6bb0cb738b935cb8d990364df7103e8d377972e4fdce41bbbe3ebb2cf4bb38cf5cb51436c8338fc9a0810b5cc5144fd89c183aefce7cbba3c2dbd6ad31f000539eeb6699e1139e53) (bKC 0x12d0e5de72f2d40edc7c0ca318a1d480e59f1c4d45084460b098e412089074324048654811fa0a401358e403534239ead71e60bb81ede51a7c4ea3ea137af2ac66cfdb9e16d7fc7af992711108ec444dc48c11044520af8be9a0bf85fb6bf4554a12fcbf3f95f820d6e3a6ca688891a888b68a1824088c42585a642ef17ce8caa445c5cef5780c02432200ae9f09d80730a8229ca530904f83f0ab6bc4e856447f3ad60c1342e1a8ae4034b1996574b84fd0444cb65db62928cd5b3965a7b6a1015d5e6acc796af2e27d0909eb36b9ed94b0d6dbad9b742051538213)) (d 19 (bKC 0x48474b20e3e69e39fa81d9c7c0049ce450e92020494904c2b8d58120bdfe213e621deacc74dacc5cd85f2b3134efb1589324a54cf869c092494b36702a77f695ade0999b900b31e16a3c8e27d0909e0bdcda39e964484abe5d2dc17bad3a5d0206d9fe24176739763b38ec265e72f89c866751138626d8e9258e75c43c5824f6a74b76258ac53b1ecf82566ebb39cbf6bb099f7c264326c1384e6fb1e9f26e723125a35bac29d9a7e7f8106242c218ae41514e39210c0b013311b111341a870209b6110911114a970058dbe3453c34f0090541fbfcd9f4fb641fb201fcd3367de488c40b0e4b9ec7b4d34e466206b97db503efe6cf4f6d07d0f7e526cf7248b8a8671e8f52ccd50b81764e31cc163b08cac0190d9823130601063119610643c80a8300181ce4954fd504149bdf5edb75bbeded4a37cc98db774e8967e8d303ec7b2648111ea9606e8fce428d1a04c896208040bc55c8a00386feff3d347ba9cba0943ccf25e107581e4bc9d4eae527013e7f82532a741286fb39f6d363e028810609f8ffd7cdeb28425d09268253b381a0120c9a5f27a791a0554799ce7f4a063f4790a2203413c24f26011aa20492792541077e5caebf3d34ef5dff77d7904f7cbcae172bb6bf506de31608bb14941beb3d70b95d7552a7deaea04188cf8ae2b8fbf9b3d3df3ed01f949b3dce1949719c7a3d4b3d320571b8f58e9f8e7fa44f5ab851003c251bc29a81026ac40538bbbedc219acfecd622019bd9c514ede4c9e4c1981b661b5a7634f947a466f2030c8cf0882b8d10534f39d3cf2a3aa3bea3acc1d44c28e9b0a0a613cda8ec328595b9ed443293ca3a2c332a14f53d3a1756e0a787ab6e7a0fc7fdec5893d40896f6060c86d64472d30b0c9ec9805f83d4508884650a9d42201904284290c10846a1289c2265028a94422a211442e729007f7fdb612b66e2f7ccccfcca9d3ba6134428b12adcc90a7c2e8799a084e651629d224f8444469f8f20916fd8491054529bf59fa67c9f7e7d0bd96c7d930fc0d23f3f2965969e4d3d018def2ab0f2830769194bc111a1138951919989884177903db54d57b3bd66dfb2cc228db44895b7d92307cd48908ada66922449dcedf0783108cf08c2bf3188615c18118263982b1182610620c0953198218986f086218292612c21909ac1306618917390331db8bdf3333f32af4eea04d10a544fb732429f0c22168821399458af4893f10111a7e428245be20350904130b3b119b10d0f308c98620c8c2cb20d0d0da0222088700616bbfacdbf694fb4489bb24542f99121e6d3244df8f4fcc87e03108cb86c2baa53) (bKC 0x1211cad613fbd78fb617831e31f53f93cda7f27927ea729fec65c79c63ce93be58f0719e4e93a93fa78d1ad4b479dfa6082cf7efced4100d0e3e7f72713d4f7d3d304f089fa4f0e2723f893946283b4bce276b9995cb9393d56087dbb2e3e7f72713d4f7d3d304f089fa4f0e2723f89394628774bce3c5cccae664f5582075e7f7ad63f1a3158b0f109fd647fa780e8fe34412840edf4e1cf6217d0be1bd30040464bd133c2179c5c3fa4cf0422f0bc161ea80a013c2fb9881472530288af510befad91f43609dc42f50bd032e85f10b9f0bf4e99c1384e747de12171d9d61242e5e12b37e754e29c4e42f3b382df4efef83d3df3ecbae250a4a3d387d354274fa6a529f5081651f50bbf27071eac9b5c53ef4c49c7ca4d8094a4cbcd59a6d808124361a0ae7f674ef9e9738203e030f013093d3233a7811f3f609fbe31f089c18e31ea7e4e6d3f2724faa14fec4ba0711e713bcab69c9c4e49fa0ac51a0901e77d2e828f2e40cd41f1f3fbcc27a9efa7af134713f24f4749a47b8cc5797166a38e3ef295d4e0e47359e089c7bfd9e9ef9f65f09427d01c3e41112137d3528023d3e05793d14d5417edbc0cbdc2fabefafd74017f2cfac7c4dc4cbc3711311e11eb7f7532075c38bdbcfaeaefaf16bbe4ae192c9c426a33abd39f974e057bfd5573f12507a13fe7c7a8ff0a51185e7fab534258211ac14aa70e4fddd2960668fd4102bc608c118e25c2b8d81ae060404ae10801cc20cb8af0b401e9381712ee200738720e6bcab409bbbc9bc9f9a4d6cb3432a30409854c3e3255b804ee9a7c05757b3f9e0c9af37a4e7005611f9c632110b19c7e947a49939015f0ca600c932b3832b39d2ef222be09bb7eafd51fdf65c79f1fe3fc7977f19f31ea7c3f097852a7cd1aa51fe9c819a1e4170e83382e1b86e0388209023c082593816018422f00418fee15801becfa893f639e6a23e4320c049f0621946417e0057001720bf7782e2b984bb01fef1bc02fc0598d0b8982bd83d1df9723a9d3e3269d3e328ec0fd15c0c9174fa1968f88cf88eaa3cfa6c9e079afbf5428f7fc293147de5f1f9fc7f2513f8e490880ff8f3e78f5cec20a7a145cae7cf46ba5c7ec9ce0973b961fc11821833e0be1ab0a90be02a09211518fd0f92c0794fc10108ffac16e007fab887c60c50e3b1dcf71f439fbb8ffc1cd01bbc74f9d1f7cff1409ea197cdf5dc5d30c9d4605011e9fa7c4fe0ad87bf3a3336abcf83aad2b5af9faf93fd54ed1afc2958a1aca063167bc66b3ac7eb29ba29fa26870df82669e2035090101303058ec231b0862301a0cc3260c20643099620c86433402110220e0077a38feac5cddfba59f74525054ca788ac2fcc444386e99515bf8fa7f330fe03948cc8822baa47))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,r12⟩,⟨r13,⟨r14,r15⟩⟩⟩,⟨⟨r16,⟨r17,r18⟩⟩,⟨r19,⟨r20,r21⟩⟩⟩⟩⟩,⟨⟨⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩,⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩,⟨⟨⟨r33,⟨r34,r35⟩⟩,⟨r36,⟨r37,r38⟩⟩⟩,⟨⟨r39,⟨r40,r41⟩⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r45,r46⟩,⟨r47,⟨r48,r49⟩⟩⟩,⟨⟨r50,⟨r51,r52⟩⟩,⟨r53,⟨r54,r55⟩⟩⟩⟩,⟨⟨⟨r56,⟨r57,r58⟩⟩,⟨r59,⟨r60,r61⟩⟩⟩,⟨⟨r62,⟨r63,r64⟩⟩,⟨r65,⟨r66,r67⟩⟩⟩⟩⟩,⟨⟨⟨⟨r68,r69⟩,⟨r70,⟨r71,r72⟩⟩⟩,⟨⟨r73,⟨r74,r75⟩⟩,⟨r76,⟨r77,r78⟩⟩⟩⟩,⟨⟨⟨r79,⟨r80,r81⟩⟩,⟨r82,⟨r83,r84⟩⟩⟩,⟨⟨r85,⟨r86,r87⟩⟩,⟨r88,⟨r89,r90⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKD:=tree85 d (fun i=>[JAA,JAB,JAC,JAD,JAE,JAF,JAG,JAH,JAI,JAJ,JAK].getD i JAA) (fun i=>[(uCs),(uAU),(uJU),(uGj),(uGk),((fun t=>jU (t%268435456) (t >>> 28))),(uDc),(s 4 6 13),(s 4 6 15),(s 4 8 10),(uIC),(uMH),(uAx),(uF2),(uDr),(uEJ),(uFy),(uGt),(uSt),(uGy),(s 3 12 26),(uEB),(s 4 10 17),(uA),(uAf),(uL8),(uAt),(uDo),(uAP),(uCQ),(uAN),(uBm),(uGx),(uAG),(uAX),(uCz),(uBi),(uEL),(uMG),(uKC),(uCA),(uMf),(uER),(uNE),(uEW),(uDW),(uOT),(uA6),(uEs),(uLd),(uAm),(uC8),(uMq),(uGW),(uUj),(uQl),(uBW),(uOW),(uFU),(uIE),(uJf),(uAu),(uEf),(uKf),(uB0),(uMc),(uNe),(uBw),(uJ5),(uDY),(s 3 12 27),(uVj),(uMb),(uP3),(s 3 8 23),(uBg),(uCi)].getD i (uCs)) (uCs) 7 4 7
theorem uClZ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37:ℤ}
 (r0:bZBg x22 x10)
 (r1:bZAz x22 x10)
 (r2:0<=x23)
 (r3:bZIh x23 x22 x33)
 (r4:bZAg x23 x22 x33)
 (r5:bZAt x24 x10)
 (r6:bZF8 x24 x33 x22)
 (r7:bZCW x24 x10 x33 x22)
 (r8:bZGJ x25 x33 x10 x8)
 (r9:bZx x25 x33 x10 x8)
 (r10:bZBg x25 x15)
 (r11:bZAz x25 x15)
 (r12:bZH7 x26 x22)
 (r13:bZGF x26 x22 x8 x19)
 (r14:bZBa x26 x22 x8 x19)
 (r15:bZJk x27 x8)
 (r16:bZBf x27 x26)
 (r17:bZDH x27 x8 x26)
 (r18:bZAV x28 x37 x2 x18 x3)
 (r19:bZBz x29 x31 x37 x0 x3)
 (r20:bZFC x2 x3 x16)
 (r21:0<=x5+x4+(-2)*x11)
 (r22:bZFJ x5 x4 x11)
 (r23:bZDj x5 x12)
 (r24:bZAf x5 x12)
 (r25:bZC3 x17 x36 x13)
 (r26:0<=x18+(-8)*x14)
 (r27:0<=x8)
 (r28:0<=1+x19)
 (r29:bZE2 x8 x19 x30 x35)
 (r30:bZCB x8 x19 x30 x35)
 (r31:bZAy x33 x30 x17)
 (r32:bZBM x33 x30 x17)
 (r33:0<=x22)
 (r34:bZAz x22 x33)
 (r35:bZIQ x10 x20)
 (r36:bZIx x21 x23)
 (r37:0<=x35)
 (r38:bZDk x35)
 (r39:0<=x0)
 (r40:0<=x37)
 (r41:bZCa x30 x9 x0)
 (r42:bZEv x30 x9 x0)
 (r43:bZBM x1 x9 x18)
 (r44:bZC3 x24 x8 x2)
 (r45:bZCr x30 x17 x8 x2 x15 x1)
 (r46:bZAt x31 x27)
 (r47:bZHR x31 x3)
 (r48:bZBI x32 x28)
 (r49:bZEY x32 x29)
 (r50:0<=x17)
 (r51:0<=x18)
 (r52:0<=x36)
 (r53:bZES x5 x20 x8 x2)
 (r54:bZDu x5 x20 x8 x2)
 (r55:bZCR x6 x30 x17 x21 x8 x2)
 (r56:bZBb x6 x30 x17 x21 x8 x2)
 (r57:bZBn x4 x30 x17 x3 x8 x2)
 (r58:bZB3 x4 x30 x17 x3 x8 x2)
 (r59:bZB9 x7 x30 x17 x36 x8 x2)
 (r60:bZBs x5 x6)
 (r61:bZHW x2 x3 x16)
 (r62:bZM7 x5 x4 x11 x34)
 (r63:bZDi x5 x12 x6 x34 x7 x17 x36 x13)
 (r64:0<=(-1)*x18+8*x14)
 (r65:0<=-7+(-2)*x20+x21+x32+x2+(-1)*x34)
 (r66:bZI7 x8 x10 x2)
 (r67:bZCu x36 x13)
 (r68:bZV x12)
 (r69:(0<=-3+x10+(-1)*x18+(-1)*x3+x2+x16+x5+x4+(-1)*x11+(-1)*x20+(-1)*x6\/0<=2+(-1)*x10+x18+x3+(-1)*x2+(-1)*x16+(-1)*x5+(-1)*x4+x11+x20+x6))
 (r70:(0<=-5+2*x10+(-1)*x20+(-3)*x3+(-1)*x8\/0<=4+(-2)*x10+x20+3*x3+x8))
 (r71:(0<=-3+x10+(-1)*x2+x16+x5+(-1)*x11+(-1)*x20+(-1)*x8+(-1)*x6+x30+2*x17\/0<=2+(-1)*x10+x2+(-1)*x16+(-1)*x5+x11+x20+x8+x6+(-1)*x30+(-2)*x17))
 (r72:(0<=-5+x10+2*x5+(-2)*x11+(-2)*x20+(-2)*x8+(-2)*x2+(-2)*x6+2*x30+4*x17+(-7)*x16\/0<=4+(-1)*x10+(-2)*x5+2*x11+2*x20+2*x8+2*x2+2*x6+(-2)*x30+(-4)*x17+7*x16))
 (r73:(0<=-4+4*x16+(-1)*x5+x4+(-1)*x11+x21+x6+(-1)*x30+(-2)*x17+x32+x37\/0<=3+(-4)*x16+x5+(-1)*x4+x11+(-1)*x21+(-1)*x6+x30+2*x17+(-1)*x32+(-1)*x37))
 (r74:bZB4 x15)
 (r75:(0<=-4+(-1)*x8+(-4)*x3+(-1)*x16\/0<=3+x8+4*x3+x16))
 (r76:bZCu x0 x9)
 (r77:(0<=-1+x8+(-2)*x30+(-1)*x35+(-1)*x16\/0<=(-1)*x8+2*x30+x35+x16))
 (r78:bZa x16)
 (r79:(0<=-4+(-1)*x22+(-2)*x10+(-1)*x33+x17+x21+(-1)*x3+x2+(-1)*x34\/0<=3+x22+2*x10+x33+(-1)*x17+(-1)*x21+x3+(-1)*x2+x34))
 (r80:(0<=-5+(-1)*x22+(-1)*x33+x8+(-1)*x12+(-2)*x30+x21+(-1)*x3+x2+x6+(-1)*x17\/0<=4+x22+x33+(-1)*x8+x12+2*x30+(-1)*x21+x3+(-1)*x2+(-1)*x6+x17))
 (r81:(0<=-4+x5+(-1)*x11+(-1)*x33+(-1)*x20+(-1)*x3\/0<=3+(-1)*x5+x11+x33+x20+x3))
 (r82:(0<=2+(-1)*x5+x11+(-1)*x33+x30+x17+x20+(-1)*x0+(-1)*x9+(-1)*x8+(-2)*x2+(-1)*x3+(-1)*x6+(-1)*x21+(-2)*x16+(-2)*x14\/0<=-3+x5+(-1)*x11+x33+(-1)*x30+(-1)*x17+(-1)*x20+x0+x9+x8+2*x2+x3+x6+x21+2*x16+2*x14))
 (r83:(0<=3*x14+(-1)*x16\/0<=-1+(-3)*x14+x16))
 : False := by
 exact Gap74.uci (jYj x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37)
  (b 42 (efq (l jVk6) jVPV jVBy (l (q (a jVdA jV0))) jVl0 (l (q jVdM)) (l (q (a (a jVp jV0) jVb))) (l (o (q jVc4) jVyJ)) (l jVmM) (l jVmN) jVPR jVVe (l (q (a jVMK jVEb))) (l (q jVyK)) (l jVyL) (l (q (a jVLu jVA))) jVNg (l jVyM) (l (o jVyN jVk7)) (l jVyO) jVLW (l (q jVPz)) jVSr (l (q jVfB)) jVSs (l jVyP) jVfJ jVBJ jVK6 (l jVyQ) (l jVyR) (l jVl1) (l jVl2) jVCH (l jVl3) jVPY jVVg jVD7 jVXD jVA9 jVEK jVfM) (b 63 (b 52 (b 47 (b 44 (b 43 jVfN jVIN) (b 45 (l jVyS) jVyT)) (b 49 (b 48 (l jVmO) (l jVlv)) (b 50 jVlw (b 51 jVB2 jVBo)))) (b 57 (b 54 (b 53 jVFA jVI7) (b 55 jVNb (b 56 (l (q (a jVyU jVBB))) (l jVyV)))) (b 60 (b 58 (l jVyW) (b 59 (l (q (a jVyX jV8))) (l (q (a jVyY (v 2)))))) (b 61 jVEr (b 62 jVN1 (l (q (a jVPz jVAC)))))))) (b 73 (b 68 (b 65 (b 64 (l jVyZ) jVfK) (b 66 (l jVya) (b 67 (l (o (q (a (a jVCp jVB) jVH)) (q (a (a (v 8) jVD) (v 2))))) (l (o (q (a jVLE jVk)) (q (a jVAK jVL))))))) (b 70 (b 69 jVDM (l (o (q (a (a (a (a (a (a (a (a (a jVNC jVn) jVP) (v 2)) jVc) (v 5)) (v 4)) jVJ) jVl) jVQ)) (q (a (a (a (a (a (a (a (a (a jVOv jVZ) (v 3)) jVH) jVr) jVE) jVY) jVG) jVS) (v 6)))))) (b 71 (l (o (q (a (a (a (a jVBU jVAG) jVl) jVCo) jVA)) (q (a (a (a (a (k 4) jVAA) jVS) jVCi) (v 8))))) (b 72 (l (o (q (a (a (a (a (a (a (a (a (a jVNC jVH) jVc) (v 5)) jVJ) jVl) jVA) jVQ) jVa) jVAz)) (q (a (a (a (a (a (a (a (a (a jVOv (v 2)) jVr) jVE) jVG) jVS) (v 8)) (v 6)) jVy) jVAo)))) (l (o (q (a (a (a (a (a (a (a (a (a jVcn jVA8) jVAD) jVA7) jVAJ) jV8) jVAy) jVBf) jVCm) (m (-7) jVc))) (q (a (a (a (a (a (a (a (a (a jVcm jVAv) jVAH) jVBO) jVAE) jV7) jVAx) jVCE) jVCa) (m 7 jVc))))))))) (b 78 (b 75 (b 74 (l (o (q (a (a (a (a (a (a (a (a (a (a jVBE jVCM) jVE) (v 4)) jVJ) jVW) (v 6)) jVy) jVAo) jV3) jVAB)) (q (a (a (a (a (a (a (a (a (a (a (k 3) jVCs) (v 5)) jVY) jVG) jVx) jVQ) jVa) jVAz) jV5) jVAS)))) jVIg) (b 76 (l (o (q (a (a (a jVBE jVA) jVBC) jVr)) (q (a (a (a (k 3) (v 8)) jVBA) jVc)))) (b 77 (l (o (q (a jVPo jVC)) (q (a (v 0) (v 9))))) (l (o (q (a (a (a jVCy jVCE) jVAW) jVr)) (q (a (a (a jVA jVBf) jVAO) jVc))))))) (b 81 (b 79 jVEI (b 80 (l (o (q (a (a (a (a (a (a (a jVcy jVAA) jV4) jVT) jVW) jVP) (v 2)) jVAR)) (q (a (a (a (a (a (a (a jVcz jVAG) jV0) jVg) jVx) (v 3)) jVH) jVAC)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVBU jVb) jV4) (v 8)) jVN) jVCE) jVW) jVP) (v 2)) (v 6)) jVg)) (q (a (a (a (a (a (a (a (a (a (a (k 4) jVO) jV0) jVA) jVI) jVBf) jVx) (v 3)) jVH) jVQ) jVT)))))) (b 82 (l (o (q (a (a (a (a (a jVBE (v 5)) jVJ) jV4) jVl) jVP)) (q (a (a (a (a (a (k 3) jVE) jVG) jV0) jVS) (v 3))))) (b 83 (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVR3 jVG) jV4) jVa) jVT) jVS) jVj) jVC) jVA) jV8) jVP) jVQ) jVx) jVAn) jVAi)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVdD jVJ) jV0) jVy) jVg) jVl) (v 0)) (v 9)) (v 8)) jV7) (v 3)) (v 6)) jVW) jVAj) jVAg)))) (l (o (q (a jVG3 jVr)) (q (a (a jV2 jVIh) jVc)))))))))))
  (d 48 (bKD 0x10fd9c3f487e1f93850f0098200ea6a7a0e84f9422e0fe5f0780881ea4a8f27a0d03efcce1fa43f0fc9c287af8200ea6a7a0e02ef105028a4b1701c3ca892305c20c01f0280828a4b1701c3ca8482a305c20e00e09) (d 4 (d 49 (d 60 (d 63 (uCs 0x81404145248c80e1e542415182e1) (jU 3150483 0x1ae6326573561650182840174dd5)) (uAU 0x828145248c80e1e5449182e1)) (d 63 (bKD 0x490910244439143cd333203f1a09332214e892b2a6934227b2294e8d6a161df5e5bd4b90a0795e2b88798340f1e9cd212dbf26b70d2d181ebd39a61fa1d1ce47aae6d6cfc56d6c18193ec25de8e6c7ec389c393ed3ba0e524261a85f1df1f33320b3932664423394a91236d147844f644da1268d6a181be3fdeeb3c7f3f0bada4253fc40a93bd9f274967f4a20e524221885f284438faebe7e9713af4d2efce383e9f79e999cc02a847f2e9cf7e75d3b3b9a1c9ae973b07625c45ce004c89146a7ae3ce113967a1299efaebe7e9713af4d2efce383e9f79e999cc03a853a73df9d9b3b9a1a98e6bc43b1ac00c5f8e4b433c4f8be4fa904f93f6f86c3b290571822febe5b08545b914328922910825444924828152908330dca90513044e928085e57a328452c40158a744f82f84f8a5faf847c27c23e23e4f819105623ef326082f806c26c06c46e46e6f855a22714f7e21fddcd5b9b722e237cefc7f2f6e39c7385b2b64b496a5de382ed7fc57b71ceb9d70ae13f478e7de14823362c85f2c3e3d2fb9043dd7bde8f78a05def7a7d2f1792e4e6bcf8e5e7865efbae6e7a106242c2205e889114fae26163659e270bd595810127bf69e2f5eb6044469c278fd588684fb7ae4e2e51e68793938080a7ab4c1a9e56ae02da1a8ad3085e4b9a44381c7e75d5f5c104977f83e52f8194f8fe0ac6132f7261491e37196af960002bbfc0fc83733c024445d681190e242e75dbf0410cb2495c3ea049a69f1fc14479049f4aa158de2e75dbf0410cb2495c3e008127c9f1fc14479049f49a160fe24b9d76fc10432c92570faa849f27c7f04d9049f4aa148ee2e75dbf0410cb2495c3e00a849d27c7f04d9049f49a158de1d1104828c424a87068640c0602258950444c2110cf04828c44488e864142e24d0a9442404522110cf08f04439242931ef9f1ec8e8f127c1e44dd2e52c29cbae8e41e553af5285a2f9280391c48a253b9cce0cc399c08240249ca02120ae4d191df0f270f43830f2f2f3704f04ce57bdf5b3d076cf77a0e524221905e2f091f097ae5d5c863ae068cad7457ebc320c0251c1505f068a4a2cc0d4e23ede220a09f2428310448a4aaa9c69a08dcd449420b88e448a4dae9a10d12ba9420a07f00243a268626204e88263484280d06e4f) (bKD 0x10c4d24cc44c42110e45483e7f28750efe3f239c05e0f6812389f2ff1e8f0473b080bc9e9e8eafc872bb9209f21e6d21f21e0ce79ae6d189a1e343539ae37abca9b49b41ae7a1e353539af43a886b7bfc3f9e175b33ca6ff0829dfe5e59aa649d0ff797f8514effa7a868b3c4dabf2bba8ec8ca2114882bf14d106a8857e907f1f932099950a0b7fa44abb0c1b5820febf4e6561fe8a6afb4fd75d8ddd1ab531a3a98b0626c4d49667d2acd4c78b8e4ea6ee86aabc54612783f0fe87a1c31fe3cdc03f8e13395ef7cfe19e807fbb3dde862a7bec9f2f2e7e758f81f1c9f2f779f0fb881fbbf6e850a3c0a0a58b3035388c92b78882c9fbf9eeb3bff5f0bb3f9e9094ff102a4ef67c9d259fd28839490906617910e0f39e1f1f9cc49c781e3e9e7801299f4d539f2e84e9b870d19f1f83d1e78fb369424fca8e0f9f88c12be9526cfc7c2e786497e9df9cf1fd31fd124127e28160fa608085e5c9289b3f35c85e93871a33e3f07a3cf1f66d2849f951c1f05d891f7d22cd40267ec98648f8d3bf9cf1fd31fd124127f140b03e9411ebcb928040b9fcc98628bbaf10ec6b00317f304438d1bef3d71c9b2649049948f0bbd23003e49453f4ba150de68df4f4f8f0f4f269424d513c5dd4611f4a94e7cba151dfa37d3d3e3c3d3c9a5093544f1757a300fa5667cba14a1ee8e4932f044482447b9d632693105f29c2dd2601f0884fa5a109feac93244f0fdfb369c58f2ae4e5aa545ec9156574c890a36bcf8a34a93ababa1aa0e7b9d632693105f29c2d52509f0884fa5a109fef00ab390b872039ee3f))) (d 76 JAH (d 49 (d 63 (uGj 0xca11706f3383c0440f5254793d) (uGk 0x670fd21facac287804c10075353d)) (d 67 (uAN 0x9c85c39) (d 18 (bKD 0x1cfc3dce3f49fc7a3f2943c0450953ead4a7a10b2f104282812912b0e1c361c1918472a132e21031f0bf1ee71fa4fe3d1f94a1ea54254fab52a2840c3c4424298895470d19062c4e2a844a8838bfc20b) (bKD 0xfc444c39a37d3d3cf3ecda50935470fb9c44903e9529f4fa141dfa37d3d3cf3ecda50935470f9f88c23e9529f4fa13a1e38f4e9cf3d3642e7661ecc4941f1227a7a104cfe9d39e7a6c85cecc3cf8989f1227a7a0fcbe4cd1be9e9e79f66d2849aa387d3dc4601f4acf4fa13a1ef4e9cf3d3642e7661e9d8981f133a7a0fcbf084c441c39114281030c8258424042e84481b07484466842444ce485f2174aedf3e3d3f7a4f4a14d3c188c9640012f34a96cb4b34ea1649f4549783fdaf8d6b5aec26a498b9451498ba69a719e5a7d14b5acd02e5155365e9789b7da2248e5f09f6748217118742f398ea71b34107038f5f2f3d61f2cf0b238dd041d0ecdda20c7f2c77eba7938d1f4fdd3f213e4e0e583eb27ce7976a2fe8fa5c8e86263cf4d0e3e29a2a50a528d005886a0948f40f70951f85d9928be22508d08b0094a849903e095e0d00d09f95708a31bd152478fbb47c50d50d74c1d2924e30885c2e4e326749619fe0f4422543532888c22174ba7525bc6a689d1791f89dfa9e470bc7711d28f77344c72a4ac0b07a3f2e67d91ebb9ebd2f4aca92b12c36ec3b27dc89d1391741118c06a60e0112843119b0184c08410fdb376e4b2632e991025ebb22867e531c322694fa51ea408387230f36c6db19eece54957b70dc883c4ae859c90d0b4178e1321465040b9142428c0228e312328b0840c78f9bcedd180f8c82ae0813b644f5683b0bc40e7cbbc1f6826ba287f0cb0c9b266472204dc8c9ccb666682862e3d1521f03f9cfd23947c66b9f06040a743313ec8d8c862ced87061821c3f6325e27c87f0797c3ffb70b9c270bcfe4e9f4bb8b0c7af9e9fc7c73dae8bb8b66cb1c8706b8eccbc5d2ebb1501e8d14da5441286a9368d691acea8285b03c97d073084e2056f76092e4d4f8ac836ff8e1108e8522164ccd1d46c3812248d0a14064d211ecb8852fbd244763e1394f189b54f1654ecd8b609136c93962c30e2c9e6d6b2193df48e07110fc74eadd381026cfb8f125f031371ee0561a2769c9856f38fc74eadd381026cfb8f125e041371ee054182769c9856f3c551e2036084488620024ef894f4e11514a520be1bdb77c6d754e0bcfca0e49b5c840be97d2fa6b334678ad30baa744e85d6b92911e239eb3afe840890e8ac17970edae388516142cf8a9d3882042d585a27acf7b6b9344142cd6828090d07817d37e3d31413d07e9840838f162ca04ec1d24d914c2246c1a42ac864eb8fc7a343230920fa002705ce07a50c86c7a0140ec64c15b1828c50c06e17cb3fbe1f0c5b1464c2854f21cc9865331396180183f2815b9e427dec7504568f4cb249501f0124c9383f9f209388ba1638e45403f8c3a6afc59e18f44e43f781141143162d1de4caa4ee1691e58ef81151159028ef589223b7ef7e82e01f560147aaa146c84f420db6e990e7102e460b022808908910e42420f35e452949445e1bb5e8ed72a70b98628340a35c040105e378de8b31a36aa162a7298962d701104918466b357f227b4f28efd1a810054226a004c129ea14dd128466a818490d056179a2f9f5f6ff07070f2f27275f0fe4c9c9d89fc7fc20007809c1c9fd27a1c33e5b)))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,⟨r16,r17⟩⟩,⟨r18,⟨r19,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,r27⟩,⟨r28,⟨r29,r30⟩⟩⟩⟩,⟨⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩,⟨⟨r36,⟨r37,r38⟩⟩,⟨r39,⟨r40,r41⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r42,r43⟩,⟨r44,⟨r45,r46⟩⟩⟩,⟨⟨r47,r48⟩,⟨r49,⟨r50,r51⟩⟩⟩⟩,⟨⟨⟨r52,r53⟩,⟨r54,⟨r55,r56⟩⟩⟩,⟨⟨r57,⟨r58,r59⟩⟩,⟨r60,⟨r61,r62⟩⟩⟩⟩⟩,⟨⟨⟨⟨r63,r64⟩,⟨r65,⟨r66,r67⟩⟩⟩,⟨⟨r68,r69⟩,⟨r70,⟨r71,r72⟩⟩⟩⟩,⟨⟨⟨r73,r74⟩,⟨r75,⟨r76,r77⟩⟩⟩,⟨⟨r78,⟨r79,r80⟩⟩,⟨r81,⟨r82,r83⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcV {zF zH zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zpi zs zth zw zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r9:(zm>=0))
 (r10:bZP0 zm zth)
 (r11:bZGL zm zi zk)
 (r12:bZGV zl zm zth zi)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (r15:(zF>=0))
 (r17:(zzd>=0))
 (r18:bZPj zo zd zF)
 (r19:bZLj zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r21:bZF4 zm zth zi za zR)
 (r22:bZDU zo zg za zR zth zm zQ)
 (r23:bZCT zpi za zi zm ze zh)
 (r24:bZD0 zpi zT)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r29:(zg1>=0))
 (r42:(zyy>=0))
 (r44:bZGH zX zk zH za zR)
 (r45:bZGE zY zo zg zl za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r47:bZNm zZz zo zg zyy za zR)
 (r48:bZBu zX zY)
 (r49:bZBh zU zZz zY)
 (r62:(((zR-zT)%8)=0))
 (r67:((-((zX+zU)%2))<=zw))
 (r69:((((-(zX%2))-zY)<=zw)\/(((zZz-zY)-((zg-zyy)%2))<=zw)))
 (r85:((zg1%8)=0))
 :0<=(((((((0+(2*zk))+((-1)*zl))+((-1)*zs))+(6*zi))+((-1)*zR))+(1*zH))+(1*zw)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 .let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (0) (zth-zdq0-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx6:ℤ:=(max (za+3*0) (zmx5))
  let zmx7:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx8:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zX+zU)/2)
  let zdq11:ℤ:=((zX)/2)
  let zdq12:ℤ:=((zg-zyy)/2)
  let zdq13:ℤ:=((zg1)/8)
  exact uClV (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq10) (x12:=zdq11) (x13:=zdq12) (x14:=zdq13) (x15:=zdq4) (x16:=zdq9) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zk) (x21:=zl) (x22:=zm) (x23:=zmx1) (x24:=zmx3) (x25:=zmx5) (x26:=zmx6) (x27:=zmx7) (x28:=zmx8) (x29:=zo) (x30:=zpi) (x31:=zs) (x32:=zth) (x33:=zw) (x34:=zy) (x35:=zyy) (x36:=zzd)
   om5
   om41
   om43
   om22
   om33
   om28
   om15
   om16
   om137
   om160
   om138
   om170
   om139
   om35
   om73
   om39
   om79
   om2
   om0
   om24
   om290
   r5
   (om27 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   (om3 r14)
   r15
   r17
   (om9 r18)
   (om1 r19)
   (om58 r20)
   (om17 r22)
   (om141 r23)
   (om12 r24)
   (om36 r25)
   (om83 r25)
   r28
   r29
   r42
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om53 r48)
   (om48 r62)
   (om87 r67)
   (om114 r69)
   (om291 r85)
   (by clear * - no;omega)
   om8
   om560
   om580
   (by clear * -;omega)
   om265
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om154
   (by clear * -;omega)
 .let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (0) (zth-zdq0-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx6:ℤ:=(max (za+3*0) (zmx5))
  let zmx7:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx8:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zX+zU)/2)
  let zdq11:ℤ:=((zX)/2)
  let zdq12:ℤ:=((zg-zyy)/2)
  let zdq13:ℤ:=((zg1)/8)
  exact uClW (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq10) (x12:=zdq11) (x13:=zdq12) (x14:=zdq13) (x15:=zdq4) (x16:=zdq9) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zk) (x21:=zl) (x22:=zm) (x23:=zmx1) (x24:=zmx3) (x25:=zmx5) (x26:=zmx6) (x27:=zmx7) (x28:=zmx8) (x29:=zo) (x30:=zpi) (x31:=zs) (x32:=zth) (x33:=zw) (x34:=zy) (x35:=zyy) (x36:=zzd)
   om5
   om41
   om43
   om22
   om33
   om28
   om15
   om16
   om85
   om88
   om75
   om103
   om100
   om76
   om35
   om73
   om39
   om79
   om0
   om24
   om290
   r5
   (om27 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   (om3 r14)
   r15
   r17
   (om9 r18)
   (om1 r19)
   (om17 r22)
   (om78 r23)
   (om12 r24)
   (om36 r25)
   (om83 r25)
   r28
   r29
   r42
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om53 r48)
   (om48 r62)
   (om87 r67)
   (om114 r69)
   (om291 r85)
   (by clear * - no;omega)
   om193
   om8
   om8
   om689
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 .let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (0) (zth-zdq0-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx6:ℤ:=(max (za+3*0) (zmx5))
  let zmx7:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zdq10:ℤ:=((zX+zU)/2)
  let zdq11:ℤ:=((zX)/2)
  let zdq12:ℤ:=((zg-zyy)/2)
  exact uClX (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq10) (x12:=zdq11) (x13:=zdq12) (x14:=zdq4) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zl) (x20:=zm) (x21:=zmx1) (x22:=zmx3) (x23:=zmx5) (x24:=zmx6) (x25:=zmx7) (x26:=zo) (x27:=zpi) (x28:=zs) (x29:=zth) (x30:=zw) (x31:=zy) (x32:=zyy) (x33:=zzd)
   om5
   om22
   om15
   om16
   om88
   om75
   om76
   om35
   om79
   om0
   om24
   r5
   (om27 r6)
   (om7 r7)
   (om4 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   (om3 r14)
   r15
   r17
   (om9 r18)
   (om1 r19)
   (om17 r22)
   (om78 r23)
   (om12 r24)
   (om36 r25)
   r29
   r42
   (om26 r45)
   (om21 r46)
   (om19 r47)
   (om29 r49)
   (om87 r67)
   (om114 r69)
   (by clear * - no;omega)
 .let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(min (zdq0) (zth-zm))
  let zmx3:ℤ:=(max (0) (zth-zdq0-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx6:ℤ:=(max (za+3*1) (zmx5))
  let zmx7:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx8:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zX+zU)/2)
  let zdq11:ℤ:=((zX)/2)
  let zdq12:ℤ:=((zg-zyy)/2)
  let zdq13:ℤ:=((zg1)/8)
  exact uClY (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq10) (x12:=zdq11) (x13:=zdq12) (x14:=zdq13) (x15:=zdq4) (x16:=zdq9) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zk) (x21:=zl) (x22:=zm) (x23:=zmx1) (x24:=zmx2) (x25:=zmx3) (x26:=zmx5) (x27:=zmx6) (x28:=zmx7) (x29:=zmx8) (x30:=zo) (x31:=zpi) (x32:=zs) (x33:=zth) (x34:=zw) (x35:=zy) (x36:=zyy) (x37:=zzd)
   om5
   om41
   om43
   om22
   om54
   om44
   om33
   om28
   om15
   om16
   om81
   om70
   om80
   om62
   om97
   om89
   om63
   om67
   om35
   om73
   om39
   om79
   om2
   om0
   om24
   om290
   r5
   (om50 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om59 r11)
   (om90 r12)
   r13
   (om3 r14)
   r15
   r17
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om101 r20)
   (om121 r21)
   (om17 r22)
   (om65 r23)
   (om12 r24)
   (om36 r25)
   (om83 r25)
   r28
   r29
   r42
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om53 r48)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om48 r62)
   (om87 r67)
   (om114 r69)
   (om291 r85)
   (by clear * - no;omega)
   om404
   om6
   om93
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om193
   om109
   om610
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 .let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(min (zdq0) (zth-zm))
  let zmx3:ℤ:=(max (0) (zth-zdq0-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx6:ℤ:=(max (za+3*1) (zmx5))
  let zmx7:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx8:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zX+zU)/2)
  let zdq11:ℤ:=((zX)/2)
  let zdq12:ℤ:=((zg-zyy)/2)
  let zdq13:ℤ:=((zg1)/8)
  exact uClZ (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq10) (x12:=zdq11) (x13:=zdq12) (x14:=zdq13) (x15:=zdq4) (x16:=zdq9) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zk) (x21:=zl) (x22:=zm) (x23:=zmx1) (x24:=zmx2) (x25:=zmx3) (x26:=zmx5) (x27:=zmx6) (x28:=zmx7) (x29:=zmx8) (x30:=zo) (x31:=zpi) (x32:=zs) (x33:=zth) (x34:=zw) (x35:=zy) (x36:=zyy) (x37:=zzd)
   om30
   om5
   om41
   om43
   om22
   om54
   om51
   om44
   om28
   om15
   om16
   om81
   om70
   om80
   om62
   om97
   om89
   om63
   om35
   om73
   om39
   om285
   om79
   om2
   om0
   om24
   om290
   r5
   (om50 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om59 r11)
   (om90 r12)
   r13
   (om3 r14)
   r15
   r17
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om121 r21)
   (om17 r22)
   (om65 r23)
   (om12 r24)
   (om36 r25)
   (om83 r25)
   r28
   r29
   r42
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om53 r48)
   (om48 r62)
   (om87 r67)
   (om114 r69)
   (om291 r85)
   (by clear * - no;omega)
   (by clear * -;omega)
   om265
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om93
   (by clear * -;omega)
   om154
   (by clear * -;omega)
   om109
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
end ProximityPrize.SubmissionBinaryLower.uhf

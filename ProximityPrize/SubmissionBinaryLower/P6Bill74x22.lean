import ProximityPrize.SubmissionBinaryLower.TableDigits75
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (n75)
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l {α:Type}:= @RArray.leaf α
private abbrev b {α:Type}:= @RArray.branch α
private abbrev q:=Formula.le (.num 0)
private abbrev o:=Formula.alt
private abbrev k:=Expr.num
private abbrev a:=Expr.add
private abbrev m:=Expr.mulL
private abbrev v:=Expr.var
private abbrev s:=Gap74.Tree.s
private abbrev d:=Gap74.Tree.d
private abbrev JA:=uA 0xa1405a
private abbrev JB:=uGY 0x22810455
private abbrev JC:=jU 7379603 0x3f0fea318401d839a56209c0012be51
private abbrev JD:=uZX 0x307e1fbd32bab96226aaf4849
private abbrev JE:=uAA 0x9a42402520203b
private abbrev JF:=uMI 0x29f228406686f37b9
private abbrev JG:=uAQ 0x984a25554221
private abbrev JH:=uPy 0x4cbe3e4c4022686f37b9
private abbrev JI:=uCU 0x34fdd2509ce9000bf4b10579
private abbrev JJ:=jU 5345806 0x5ef7e412b64f86df889805f9e58
private abbrev JK:=uW 0x918647244020414d212544
private abbrev JL:=uE 0x8641404571
private abbrev JM:=jU 6361739 0x65fb9cbc011eb4b10579
private abbrev JN:=uaK 0x50df2be71f0d8f0f9bc1e8d0831405030ca57ca9
private abbrev JO:=d 12 JM (uY0 0x97caaf023a9712b22b9)
private abbrev JP:=uAr 0x94217a34
private abbrev JQ:=uBS 0x8162710455
private abbrev JR:=uA 0xba4245
private abbrev JS:=uAA 0x9c607e62624147
private abbrev JT:=s 5 11 8 0x1c101c72033290594a2a95
private abbrev JU:=s 6 11 7 0x100911a0240881c20855
private abbrev JV:=uW 0x60c02678616069696b2345
private abbrev JW:=uU 0x819018e8161915e2c7
private abbrev JX:=uOy 0x8111f42506408210c104
private abbrev JY:=jU 5280270 0xa7c14a101916379bb3f9
private abbrev JZ:=uLF 0x171ebf1fe4d96180b9cf209da408e7a20a22612f9
private abbrev Ja:=uCU 0x34fdd2509ce5200bf4b10579
private abbrev Jb:=uDh 0x4551c201f0885481
private abbrev Jc:=uBx 0xc945457b408081
private abbrev Jd:=uAz 0x939319e54
private abbrev Je:=uG 0x12a20178844c
private abbrev Jf:=jU 5317258 0x8c95fdb02d720a5d25701
private abbrev Jg:=jU 7475856 0x234d7dc53935001429b060928db8dda1c9fc9
private abbrev Jh:=uPI (n75 ["LL}&'*p6$6$#N=","UnC?uO<~bOJPp4","3Ckp5Qhv^BQ%8o"])
private abbrev Ji:=uYW 0x275cebcf00ac27013320fcc1d
private abbrev Jj:=uIE 0x4aa170a331788c4030
private abbrev Jk:=jU 4264586 0x5ddc27bc01e2ce33a
private abbrev Jl:=uA 0xa2405e
private abbrev Jm:=uO 0x874
private abbrev Jn:=uAQ 0x964a265c4020
private abbrev Jo:=uGY 0x22c10459
private abbrev Jp:=jU 5282575 0x3e20f898800ac423ce343e50
private abbrev Jq:=uAQ 0x874e2033316c
private abbrev Jr:=uP0 0x9be26201a223ce35bcdf0
private abbrev Js:=uAA 0x9742402621203f
private abbrev Jt:=uDh 0x4150c30770adc02f
private abbrev Ju:=uBK 0x3f3dfe3f07c5f5a6182f7d88213799e1ae3a174c5d6ad1e8a1f37b8
private abbrev Jv:=uDL 0xfa3c1e5f9961a6780012eb43d2f71c8f99e210ae78
private abbrev Jw:=jU 5282575 0x3e20f898800ac027ce343e50
private abbrev Jx:=uG0 0x3f8e0fe39b260c3af004185df168f08080ff970
private abbrev Jy:=d 14 (uS 0x1fce1fc63da618e5f80813245c201e7a043304c2beb8) (d 11 Jx (uAD 0x7f387f18f6986397e0204c91708079a812cc13081feb8))
private abbrev Jz:=uE1 0x1f841f826d2410ce126140e0cf39027c878a0
private abbrev J0:=uP0 0x9be26201a027ce35bcdf0
private abbrev J1:=uDL 0x797d1e1f2fccb0d33c000975a1e97b8e7f9e210ae78
private abbrev J2:=uas 0x7efbfe7f8b562c06efd860c4d5911cb4178e6cb9b3b4c98f9a0bc
private abbrev J3:=d 75 (d 6 (uB 0x50d0086) (uAv 0xfc3f9fd35f3869860bdf62084de277827b8f173c9e6ad1e8a0f1f07e3787c)) (uA3 0x7e29fa67ec7a78e1043150763a7898e9e2777f4a3ec4f)
private abbrev J4:=uJ 0x1fd7f3865869863971f020593173f8f6fc13081f6b8
private abbrev J5:=uF 0x83efc60249046e940004c11102a6ab48d2ade8
private abbrev J6:=uIv 0x1fe587f8e0d3a70e3c5fc0a1228c8bc35e4431c44c4af5084
private abbrev J7:=uaK 0x2fc61feb4d30c05cbf004da6784b909c707fd04c
private abbrev J8:=uC5 0xefc70848902403450102a004520aa9928244892bd0
private abbrev J9:=uAX 0x1fc61fc61a6986397e0204a245c240e70f0dc13081fa844
private abbrev JAA:=d 53 J0 (d 19 (jU 7445009 0x337f1cd9306dc00802c2ef8f62ae12b7f0) (uBL 0x58f7f963dd38737e049022627c81f3e808115624f9bf8))
private abbrev JAB:=uAB 0x825442402621223d
private abbrev JAC:=d 6 (uAu 0x2fb7e5f86e0db2edbc78102845343163c4a6667bea143408a2b) (uBX 0xbf3dfd7f27c4f3cbcf6f8e448b116d81423e929a64f9dfd2a47a8551710)
private abbrev JAD:=uM 0x408d256
private abbrev JAE:=uMI 0x10f7c87901550ce6b7378
private abbrev JAF:=d 3 (jU 5280527 0x1f21f20f2009aa0ce687a8) (jU 5280527 0x1f21f20f2009aa0ce08ba0)
private abbrev JAG:=jU 5280527 0x1f21f20f2009a90de687a8
private abbrev JAH:=jU 5280527 0x1f21f20f2009a90de08ba0
private abbrev JAI:=uBL 0x2fc70ff4cd183165d3902628d1012e61091660fe540
private abbrev JAJ:=uFA 0x6fc27a6f77e3c6d6c6c6c9bd7d83031393d8f37d66faf69c4e1c7cbf1dc
private abbrev JAK:=d 19 (uBh 0x3f323d7eeb18c8f4c204de3c7b934a47c613527f43c) (uAe 0x7e647afdd63191e8828558f726948f7c013527f43c)
private abbrev JAL:=d 6 (jU 6361502 0xfe1ebf11ac6323d0fc21080a44c7811788ff8b4a4f00843c) (jU 7442846 0x3fc3ebf9c75c71c8fa4fe18618259298f8095d91ff95d34cf20a2884)
private abbrev JAM:=uL 0x31d7
private abbrev JAN:=uP 0x5444adb35
private abbrev JAO:=uP 0x5656d10b6
private abbrev JAP:=jU 4264716 0x1e6fac617d62120f528578
private abbrev JAQ:=jU 5278345 0x122fa4c42cfc89d8
private abbrev JAR:=jU 6365838 0x687e79806043a5181c80842afa0
private abbrev JAS:=uMS 0x11f7ca884904aaa51002ba6d10fd24ae8
private abbrev JAT:=uMS 0xfdb2e9f4dc6986b90390df9b2f58209978bd6bc
private abbrev JAU:=uZR 0x3237e691fd67f8d844b08468
private abbrev JAV:=jU 5282321 0x7d7c1f263c80e8012df90b27f3d087e5b
private abbrev JAW:=uVB 0x19be6f1a07a01ae67d1f9bf3
private abbrev JAX:=uM 0x404d659
private abbrev JAY:=uAF 0x45d0480231048062
private abbrev JAZ:=uA 0xa74061
private abbrev ao:=uAQ 0x89522034312f
private abbrev ab:=uGY 0x2341045c
private abbrev aq:=uZW 0x18bf0fdff3ba99e2272e74849
private abbrev ba:=d 83 ab (d 4 aq (uJV 0x8be1f4fad056182710904f25c51))
private abbrev aI:=jU 4231943 0x2f8f03c49b1
private abbrev aj:=uP 0x5f4ce102a
private abbrev aL:=jU 8528526 0x785fe0ff793fb9c9e3f4123e814021dc4271
private abbrev aD:=jU 6357642 0xc27e7d20007c3da020ac1
private abbrev ap:=uO 0x837
private abbrev aM:=jU 6324750 0x10bf4bc90c810294e0c0081
private abbrev aN:=jU 8458770 0xfb7f4f7f9700719cedc1f05d7c03df107f59
private abbrev aJ:=jU 9540236 0x4ebfe7da5801747e81f76101fe99
private abbrev aF:=uL 0x335a
private abbrev aG:=uP 0x4746b5b38
private abbrev be:=uDa 0x4e5a8cb11528a4912281320
private abbrev bf:=uW 0x8e4d47204d504042404220
private abbrev aO:=s 4 9 12 0x8723510843c224201308a010c40
private abbrev ak:=uO 0x877
private abbrev al:=uP 0x4a5ad10b9
private abbrev bj:=uCU 0x7e7f394a1589e9000bf6b10579
private abbrev bl:=uCC 0x3f1fa7ca508ce3e89a479126d1fd4d425
private abbrev bm:=uEM 0x7e1fa7e28a08647554cf11392be8f4849
private abbrev bo:=uCU 0x1f9fce52849d2007f0fd3f1b10579
private abbrev bq:=uEz 0xfccda07c9429d200fe3f22db0deac6e2d
private abbrev aP:=uP 0x4b5ad1137
private abbrev aQ:=uMC 0x1e7efd8e1a860803bc21420b3cf1
private abbrev bt:=uXK (n75 ["E\\/cvD\\[&|RIU`B","?l^P6#QUpUV59wu","qk.%nQ`Fwt4@RX"])
private abbrev aR:=s 4 9 12 0x22a00843b83140a4400aa050240
private abbrev aS:=d 24 (d 23 ap (uP 0x4746b5bb7)) aG
private abbrev av:=uE 0xae46404161
private abbrev aw:=uB 0x53d0485
private abbrev bu:=uVM 0x7efcccc55c01108b083822e571f443e41d
private abbrev aT:=uJU 0xfa79c6578843ef1ef32f3f99ea515bd
private abbrev aU:=jU 6331023 0x3f49e1d3a1f1bab80716699b88b94b8867
private abbrev bx:=uCz 0x1fd67c7e6718c8fb27800b1f8c78f3f2791efe079fa107f43d
private abbrev bA:=uAU 0x9527278a414723202422412a
private abbrev JBA:=jU 5280524 0x97c9e440a1390ee69b9
private abbrev JBB:=uN2 0x775fd7ec5b4504b14b144882355d94f55d6b5b1f1
private abbrev JBC:=jU 4266639 0x35bb7c7ed04b9df1fe4f8b1070d71
private abbrev JBD:=uIF 0x82d09448401984212901
private abbrev JBE:=d 83 ab (uHX (n75 ["9K`R*~G%t,LK<@g","RV#ZW/qb`L9BFfo","m:b`#I6i)\\/}gG"]))
private abbrev JBF:=uDi 0x8f4521044012901
private abbrev JBG:=uG0 0xb983a558b065c517104766478f22859184ff1
private abbrev JBH:=uAB 0x8b2b424721202b36
private abbrev JBI:=jU 6324871 0x5c17fe220ac84
private abbrev JBJ:=uAC 0x85974420304e4622412a
private abbrev JBK:=uJV 0x48be1f3f0fea1b12710807723c51
private abbrev JBL:=uE5 0x5cfbf976586b9448e411b17e7a260e23691013f9
private abbrev JBM:=d 82 (d 83 ab (uaL 0x18dafc7faf658602ef28b1c817a98bf21598791f4980875055)) (uS3 0x5cc1d2ac5832e2848710476bc79142c88804ff1)
private abbrev JBN:=d 82 (d 83 ab (d 4 aq JBK)) aI
private abbrev JBO:=uUz 0xfa79c69e3e0f338845ef01113183f2383f51bbd
private abbrev JBP:=uMF 0x3d68fc70c9e904f0821c50c5478456514f6453ca293579
private abbrev JBQ:=uPt 0x1f4f38d3c7c1e67108bde02098ac7e4707ea515bd
private abbrev JBR:=uAC 0x85884e6420306e66226c
private abbrev JBS:=uD 0x17d035
private abbrev JBT:=uGY 0x22410451
private abbrev JBU:=s 4 7 8 0x90650a62040b1f
private abbrev JBV:=uM 0x408c250
private abbrev JBW:=d 4 (jU 10654102 0x7fe7d4ccc4df9860611a980ee4c84f126698d2cf99626263414d) (jU 9572758 0x1ff3d59b16fd860c4d5811cb2178e6d33467d964c99a0bd)
private abbrev JBX:=uZs 0x3f81e0fb9c6fe212780f321e075f5f329342445
private abbrev JBY:=uIq 0xfe3f9e17db362c3b7618313560bcb25e39b4cc5af65932668bd
private abbrev JBZ:=uAB 0x874a422520202550
private abbrev bB:=jU 9605524 0x1ff1ff0a7e1e5e1e3edbcfb9e2fdf7d8bfc3ca8a8293ba15d
private abbrev bC:=jU 8491413 0x1fe13c32c33cfe58412ed724f45267b2927f9
private abbrev aH:=uD 0x179037
private abbrev aV:=uAB 0x9441436059404020
private abbrev aK:=s 5 9 3 0x421f835
private abbrev bD:=d 59 aK (uCU 0x3f5f994a118fa26ad6449753c5c24)
private abbrev bE:=d 59 aK (uQR 0x9f67ce61820133f04e1004c044cc409c4f19a8)
private abbrev bF:=uCU 0x3f5f994a118da2ead6449753c5c24
private abbrev bG:=uQR 0x9f67ce61820133705e1004c044cc409c4f19a8
private abbrev bH:=uM 0x418c452
private abbrev bI:=uA3 0x7ee1284e6d0009a500ce80177e66c578
private abbrev bJ:=jU 6359445 0xfcf11a23da80251a0690012fdb428fc
private abbrev bK:=uAj 0xfdc2509d2348004d40ce80177e26c578
private abbrev bL:=jU 6359446 0x7e788d11e54ca802528690012fcb428fc
private abbrev bM:=jU 6359445 0x7e788d11ed40128d031a5056fdb428fc
private abbrev bN:=uVQ 0x1fb84a13a46900135032a02bbf16c43f8
private abbrev bO:=uR 0x87484a426560612452
private abbrev bP:=uWH 0x1d7bfba2cd8b22f9c11eb1021373c5ea9f040fbf8e7da850f8bc
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false)->False) (r:known c (follow g i true)->False) (h:known c g):False:=
 (choose h i).elim l r
private def a7:=tree85 d (fun i=>[JA,JB,JC,JD,JE,JF,JG,JH,JI,JJ,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT,JU,JV,JW,JX,JY,JZ,Ja,Jb,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jj,Jk].getD i JA) (fun i=>[(uAQ),((fun t=>jU (t%268435456) (t >>> 28))),(uSK),(uCF),(uZT),(uNp),(uS),(uE),(uSm),(uA3),(uJ),(uOI),(uJc),(uaL),(uAG),(uKm),(uAd),(uAa),(uBh),(uLc),(uFi),(uCc),(uFY),(uY0),(uAS),(uHv),(uaq),(uEz),(uRK),(uBL),(uGI),(uar),(uFh),(uEW),(uW),(uPq),(uMC),(uAB),(uHT),(uBH),(uBb),(uB7),(uF3),(uU),(uEv),(uLR),(uAZ),(uBO),(uDT),(uYc),(uZV),(uAv),(uJq),(uGA),(uDS),(uSv),(uDW),(uOL),(uPy),(uAD),(uCV),(uAj),(uMI),(uON),(uHp),(uE7),(uI7),(uCq),(uaU),(uUz),(uDh),(uY1),(uF6),(uSz),(uNH),(uEY),(uHX),(uNP),(uZ3),(uOc),(uAJ),(uQ9),(uIv),(uBc),(uBB),(uRD),(uHh),(uAX),(uI),(uFb),(uNr),(uBK),(uGC),(s 4 10 19),(uOy),(uAf),(uLm),(uBQ),(uLF),(uKw),(uDX),(uJl),(uH4),(uaT),(uJk),(uGy),(uD3),(uEh),(uK8),(s 5 12 11),(uG8),(uD1),(uAV),(uAu),(uaz),(uAL),(uMQ),(uHw),(uVZ),(uWf),(uBC),(uQF),(uFW),(uFj),(uD0),(uG1),(uMy),(uOX)].getD i (uAQ)) (uAQ) 7 6 7
theorem qRe {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:xce x18 x8)
 (r1:x92 x18 x8)
 (r2:x85 x19 x8)
 (r3:J5r x19 x28 x18)
 (r4:J4V x19 x8 x28 x18)
 (r5:0<=x20)
 (r6:xK9 x20 x28 x8 x6)
 (r7:bZx x20 x28 x8 x6)
 (r8:xce x20 x13)
 (r9:x92 x20 x13)
 (r10:x_w x21 x18)
 (r11:J5N x21 x18 x6 x16)
 (r12:J8u x21 x18 x6 x16)
 (r13:x9g x22 x6)
 (r14:x9g x22 x21)
 (b9:J54 x22 x6 x21)
 (r16:0<=x23+x15+x5)
 (ch:J4x x23 x31 x4 x15 x5)
 (r18:J76 x24 x26 x31)
 (bV:0<=x24+x0+4*x5)
 (r20:J5y x24 x26 x31 x0 x5)
 (r21:J4B x4 x5 x9)
 (bX:JbH x4 x5 x10)
 (r23:J9W x4 x5 x10)
 (r24:x_w x15 x11)
 (r25:xcH x6 x12)
 (r26:xb9 x6 x12)
 (r27:0<=x6)
 (r28:0<=x16)
 (r29:xAz x6 x16 x25 x29)
 (cH:xcJ x28 x25 x14)
 (r31:x9j x28 x25 x14)
 (cs:0<=x18)
 (r33:x92 x18 x28)
 (cJ:x_s x8 x17)
 (r35:xAC x29)
 (cI:0<=1+(-1)*x0)
 (cv:0<=x31)
 (cx:xvq x25 x7 x0)
 (bU:xK7 x25 x7 x0)
 (r40:xcJ x3 x7 x15)
 (r41:x9j x3 x7 x15)
 (cB:J5G x28 x18 x8 x6 x4)
 (r43:x9j x19 x6 x4)
 (r44:xvw x25 x14 x6 x4 x13 x3)
 (ci:x9g x26 x22)
 (b_:x85 x26 x22)
 (r47:xKG x26 x5)
 (r48:J4p x27 x23)
 (c9:J5T x27 x24)
 (r50:0<=x14)
 (r51:0<=x15)
 (r52:J6A x14 x18 x6 x3)
 (cg:0<=x30)
 (r54:J5a x4 x5 x9)
 (r55:J9Q x10 x2)
 (bQ:J7b x1 x7 x14 x31 x15 x30)
 (r57:J4E x15 x11)
 (bW:Ja6 x17 x27 x7 x12 x1 x5 x2)
 (r59:J5W x14 x7)
 (cq:(0<=16*x10+2*x14+2*x7+x17+x12+x31\/0<= -1+(-16)*x10+(-2)*x14+(-2)*x7+(-1)*x17+(-1)*x12+(-1)*x31))
 (r61:bZV x12)
 (cL:J6a x5)
 (r63:J6a x10)
 (bZ:J7w x9 x10)
 (r65:(0<=8*x10+x17+x7+x12+x5+x14+x31\/0<= -1+(-8)*x10+(-1)*x17+(-1)*x7+(-1)*x12+(-1)*x5+(-1)*x14+(-1)*x31))
 (r66:bZV x7)
 (cw:J4Q x20 x13)
 (r68:J5W x12 x4)
 (r69:J7i x9 x10)
 (r70:(0<= -1+(-1)*x26+(-3)*x5+x27+x31\/0<=x26+3*x5+(-1)*x27+(-1)*x31))
 (r71:(0<= -1+(-2)*x13+(-1)*x28+x25+x18+(-1)*x7+(-1)*x3+x15+x4\/0<=2*x13+x28+(-1)*x25+(-1)*x18+x7+x3+(-1)*x15+(-1)*x4))
 (bS:(0<= -1+(-1)*x8+x28+(-1)*x6+3*x9+(-1)*x14+(-1)*x7+(-1)*x10\/0<=x8+(-1)*x28+x6+(-3)*x9+x14+x7+x10))
 (cK:(0<=(-1)*x23+(-1)*x15+(-1)*x4+2*x9+(-1)*x6+x8+4*x10\/0<= -1+x23+x15+x4+(-2)*x9+x6+(-1)*x8+(-4)*x10))
 (r74:(0<= -1+(-1)*x18+x8+(-1)*x5+x4+3*x9+(-1)*x25+(-2)*x14+x31+(-1)*x10\/0<=x18+(-1)*x8+x5+(-1)*x4+(-3)*x9+x25+2*x14+(-1)*x31+x10))
 (r75:(0<=5*x9+(-1)*x28\/0<= -1+(-5)*x9+x28))
 (r76:(0<= -1+x20+(-1)*x13+(-3)*x5+(-3)*x18\/0<=(-1)*x20+x13+3*x5+3*x18))
 (r77:(0<=5*x9+(-1)*x14+(-1)*x7+(-1)*x15+(-1)*x13\/0<= -1+(-5)*x9+x14+x7+x15+x13))
 (r78:(0<= -1+(-1)*x14+(-1)*x7+3*x9+(-1)*x10\/0<=x14+x7+(-3)*x9+x10))
 (bT:(0<=(-1)*x8+5*x9\/0<= -1+x8+(-5)*x9))
 (r80:(0<= -1+(-1)*x12+(-1)*x28+(-1)*x4+3*x9+(-1)*x10\/0<=x12+x28+x4+(-3)*x9+x10))
 (cm:(0<=1+(-1)*x23+(-1)*x5+(-1)*x12+(-2)*x9+4*x10+(-3)*x11\/0<= -2+x23+x5+x12+2*x9+(-4)*x10+3*x11))
 (r82:(0<=1+(-3)*x11+4*x9+(-1)*x14+(-1)*x7\/0<= -2+3*x11+(-4)*x9+x14+x7))
 (r83:(0<=2+(-1)*x4+x5+6*x9+(-2)*x15+2*x11+(-1)*x6+x12+x25+x14+(-1)*x7+(-1)*x13+3*x10\/0<= -3+x4+(-1)*x5+(-6)*x9+2*x15+(-2)*x11+x6+(-1)*x12+(-1)*x25+(-1)*x14+x7+x13+(-3)*x10))
 (cy:bZa x8)
 (cj:(0<=x18+(-2)*x8+x19+(-2)*x9\/0<= -1+(-1)*x18+2*x8+(-1)*x19+2*x9))
 (r86:(0<=2+2*x28+(-1)*x8+(-1)*x6+(-1)*x4+(-1)*x9+(-2)*x25+3*x7+x0+2*x10+(-1)*x18\/0<= -3+(-2)*x28+x8+x6+x4+x9+2*x25+(-3)*x7+(-1)*x0+(-2)*x10+x18))
 (r87:(0<= -1+(-1)*x8+(-1)*x13+(-1)*x23+(-1)*x5+x9+x11+(-1)*x12+x14+(-2)*x10\/0<=x8+x13+x23+x5+(-1)*x9+(-1)*x11+x12+(-1)*x14+2*x10))
 (cF:(0<=(-1)*x5+(-2)*x9+(-1)*x15+x11+x6+(-3)*x12+(-1)*x8+(-1)*x7+x10+(-1)*x23+x18\/0<= -1+x5+2*x9+x15+(-1)*x11+(-1)*x6+3*x12+x8+x7+(-1)*x10+x23+(-1)*x18))
 (r89:(0<= -1+x0+x27+x5\/0<=(-1)*x0+(-1)*x27+(-1)*x5))
 (r90:J5W x5 x18)
 (bY:(0<= -1+(-1)*x11+x9+(-2)*x10\/0<=x11+(-1)*x9+2*x10))
 : False:=by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (efAe V0J yEU yNQ (l Vza) (l (o (q V0K) Vzb)) Jhn (l (q Vzc)) (l (o Jk4 (q Vzd))) yyO (l (q (a jVl Jg6))) (l yZR) (l Vze) (l (o yZS Vzf)) (l (q (a jVO jVQ))) JS3 (l Vzg) yNR (l Vzh) (l Vzi) (l yNS) (l Vzj) (l yNT) (l yNU) (l (q yNV)) (l yNW) (l (q (a (v 6) JfX))) yEV Jle Jim (l Vzk) (l Vzl) (l (q (a V0L Jg9))) Jh3 (l (q (a jVn Jhg))) (l (q (a xKD jVT))) JYT Jh6 Jip (l (q Vzm)) (l (q (a (a jV9 Jgm) (v 0)))) (l V0M) yEW (l (o Vzn Vzo)) (l (q (a yNX JgP))) (l (q (a (a Vzp jVL) (v 3)))) (l (q (a jVV jVb))) (l (q (a jVs jVO))) (l Vzq) (l (o Jk1 (q Vzr))) (l Vzs) Jl6 Jn1 (l yEX) JkT (l yNY) (l yNZ) (l Vzt) (l yO0) (l (q (a (a (a (a (a (a yO1 jVX) jVF) JfX) jVe) JgC) jVH))) (l (o (q (a Jnl jVF)) (q (a jVK (v 7))))) (l (o (q (a (a (a (a (a (m 16 jVB) Jg9) Jgm) jVT) jVI) jVt)) (q (a (a (a (a (a (a jV2 (m (-16) jVB)) Jge) Jgb) jVg) jVN) jV1)))) JiD (l (o (q (v 5)) (q Jk6))) (l yMf) (l V0N) (l (o (q (a (a (a (a (a (a JZz jVT) (v 7)) jVI) (v 5)) jVK) jVt)) (q (a (a (a (a (a (a (a jV2 JZA) jVg) jVF) jVN) jVE) jVq) jV1)))) JZB (l (o (q (a Jn5 jVL)) (q (a jVS jVk)))) (l (o (q (a Jl0 jVY)) (q (a jVI (v 4))))) (l (o y_6 (q (a Jox jVD)))) (l (o (q (a (a (a Jki Jla) jVX) jVt)) (q (a (a (a jVV Jni) jVm) jV1)))) (l (o (q (a (a (a (a (a (a (a yE9 jVz) jVv) jVZ) jVF) jVP) jVM) (v 4))) (q (a (a (a (a (a (a (a Jg6 jVu) jV9) jVn) (v 7)) (v 3)) jVo) jVY)))) (l (o (q (a (a (a (a (a (a Jhr jVu) jVQ) JnB) jVq) jVF) jVD)) (q (a (a (a (a (a yDq (v 6)) Jkc) jVK) (v 7)) jVB)))) (l (o (q (a (a (a (a (a yDM jVY) jV6) jVQ) (v 8)) Jj5)) (q (a (a (a (a (a (a Jlo jVM) (v 4)) xKA) (v 6)) jVA) Jkj)))) (l (o (q (a (a (a (a (a (a (a (a Jp3 (v 8)) jVE) (v 4)) JnB) jV9) Jge) jVt) jVD)) (q (a (a (a (a (a (a (a (a jVZ jVA) (v 5)) jVY) Jkc) jVv) Jg9) jV1) jVB)))) (l (o (q (a (m 5 (v 9)) jVz)) (q (a (a jV2 (m (-5) (v 9))) jVu)))) (l (o (q (a (a (a Jo4 jVk) Jla) JRm)) (q (a (a (a jVl jVL) Jni) JrZ)))) (l (o (q (a (a (a (a (m 5 (v 9)) jVq) jVF) jVo) jVk)) (q (a (a (a (a (a jV2 (m (-5) (v 9))) jVK) (v 7)) jVM) jVL)))) (l (o (q (a (a (a Jnl jVF) JnB) jVD)) (q (a (a (a jVK (v 7)) Jkc) jVB)))) (l (o (q (a jVA (m 5 (v 9)))) (q (a JhB (m (-5) (v 9)))))) (l (o (q (a (a (a (a Jl0 jVz) jVY) JnB) jVD)) (q (a (a (a (a jVI jVu) (v 4)) Jkc) jVB)))) (l (o (q (a (a (a (a (a JnP jVE) jVN) xKA) Jj5) Jso)) (q (a (a (a (a (a JRf (v 5)) jVI) jV6) Jkj) Jsc)))) (l (o (q (a (a (a (a (k 1) Jso) Jhw) jVq) jVF)) (q (a (a (a (a JfZ Jsc) JhI) jVK) (v 7))))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (k 2) jVY) (v 5)) Jig) Jg5) xnV) jVQ) jVI) jVv) jVK) jVF) jVk) Jrq)) (q (a (a (a (a (a (a (a (a (a (a (a (a Jg7 (v 4)) jVE) (m (-6) (v 9))) Jg2) xhL) (v 6)) jVN) jV9) jVq) (v 7)) jVL) JSc)))) JS6 (l (o (q (a (a (a jVZ xKD) jVh) xKA)) (q (a (a (a Jp3 xcf) jVi) jV6)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (k 2) Jhg) jVA) jVQ) jVY) jVC) Jiq) JS9) (v 0)) JfS) jVn)) (q (a (a (a (a (a (a (a (a (a (a Jg7 Jhv) (v 8)) (v 6)) (v 4)) (v 9)) Jie) JhG) jVj) Jar) jVZ)))) (l (o (q (a (a (a (a (a (a (a (a Jhr jVk) jVR) jVE) (v 9)) jVG) jVN) jVK) Jar)) (q (a (a (a (a (a (a (a (a (v 8) jVL) jVU) (v 5)) jVC) jVJ) jVI) jVq) JfS)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVE xKA) jVo) jVG) (v 6)) yEg) jVA) jVF) jVB) jVR) jVZ)) (q (a (a (a (a (a (a (a (a (a (a JiU jV6) jVM) jVJ) jVQ) yEf) (v 8)) (v 7)) jVD) jVU) jVn)))) (l (o (q (a (a JsJ jVX) (v 5))) (q (a (a jVj jVm) jVE)))) (l (o (q (a Jk6 jVn)) (q (a (v 5) jVZ)))) (l (o (q (a (a JkW (v 9)) Jar)) (q (a (a jVG jVC) JfS)))))
  (d 48 (d 56 (a7 (n75 ["&H}@<j:f2.K3Z0DtLEpZ","Kz<I5.P9gXT2u]|PY4{d","D`hMB{,T/vq:Qco0$jg6","|11<d?hVK#~lp.Oqm+j?","|l>bMEf9B}\\A64B1t`i$","_v`jF~Gev'rUM4?=]bbA","LPQ^x&=d7zPd&s~[rzkD","nI7O9kRQQ~1PQPkE$/3i","NJ:Jgf}A6jSz%HYJROYe","HYXE?{9P,#~:Ng%M]ea^","7/{3l};nN5zK{G^8`qj4","L~)M/:Bx$x$<x<nx4{C;","uyMrUv5K6/K}+S$S7ub)","r7x>o(uh~#Ol="])) (a7 (n75 ["$UtK{BjzO)0N.*R+BE5e",",7qDEPt8UKg=%K,Td^=w","4yb<KU09n0_5wO|E6+Oh","DiW#gd=v5VK?}IM1@N|9","sp^VFmiyN.f(X\\*g@`4D","*N},&uNE6NL{cnpt[tDn",":<;T,$+(J']\\#kD&f|=5","q>)S=mzt'O#BW`}UM#O3","CB8t19sO&<yR{2K:5;yP","'f7PgXy,cwU0@\\X_pH'R","y=a^CkSN7'y/J0VJ`xGJ",",k0mS.O~X|'e"]))) (d 59 (uAQ 0x93424220205f) (d 66 JE (d 56 (d 62 (a7 (n75 ["Y1c^s#c\\6hfMU6APt0Jz","a2km^2v0,**{99SE:q*p","mb|xvn=Zb;UL>zy@t`lc","6J1F_H3H`zU%zWOvcNp9","VFWLp\\$vbj?a+X.+7?cQ","y^|?gTA>*,7f?$h[?E?N","1|R{Cwv?aM=jJ,01i<k/","8PF3SnAYuXKD>Gtj'aMD","MD6z~;*E1xU~l:c)@<<U","~Ck&jZw:2h1rbNxDyV%3","#[E%<^hvy<gl]gih@A,4","KXc0>E;TU5Ucer&LgO]F","_#:_2ngELy~c#zO_tu;z","8.i8#%Py(P(&\\j7axaI<","n0$E0d?bm1dDMc#j)f1=","C4T:(=ENi>k=OIBpJcvP","UChh`y*//zGO9paI`8Yv",".0cFxYB^"])) (d 61 JA (d 15 (a7 (n75 ["'lmF*E09/{._G=?BGmr","o\\YTcr^wako{F{4}Zma","shiLZg_[koo*vSct^BS","#)z}e787DYbk~~L>'MK","i#_mc#hJu_P~ilf?pqd","G3PPYe1BByDvyyXFv49","OR;q{9:T0'eF('G:Er.","`0uv=~Zr7Q$j]FO|~W7",")Aq3Y09kNY'B$Ht0ku]","Ip|@iK(.lF+B$SFs25`","*~M>*{iJEKS5b%i<1cO","yTyNW,aTp_XR\\n[MyW/","\\FP)g]qD$MVq4_~@djz","+os6)XaMOxi)[)%39v9","3<o6hnTW%=$['ilCdr?","fHRm'sx>hFVM8LHrGv"])) (d 49 (a7 (n75 ["$#Fc;:4p9uYx'AT&a","R\\jg:2L#}~zAL\\gO,","u4:/vpKsrU{:YgAu*","X*{4X4=11;e`3f]'B"])) (d 12 (d 4 (a7 (n75 ["*=A;cW<<P4nblDLr(dVR","VBNu9bJj9}^ch4v5KU3n","~&ix})Gi.<Ztz=Zv9pFW","HY]RI6[`o;:Y4ubiig9`","LYz&OYbkTH&)%6oplgrk","_x6wf:{S:y_Du1mawdK_","e7F.sc*;v&AJBaV*?(\\A","uxbMV\\jg?@qTrR\\{8L^n","&9=P(C*}o'iuL5F}'YSG","^*O]tJGq.K'es(qb0eF/","q\\T'd+AsY&HNZ)|&1>|'","d`;}v|M=th+Fcw2n,oP#","|3pOOBj\\[+SNZ:jaTzcR","@cw,.n&BTY4X/OCaf~:.","|MMen&|"])) (d 42 (a7 (n75 [")6he;IVUdH<8B:no6ba]","C4Y**Gu1zgUj*|pNhi*A","ns(wOZA|DW/9KzN|NwVk","FTwaH./Sn9U^pZR~zWBi","0/TquqB+{rNB<^s:fh&@","W)X=a[XgC)2=)q$R3&b+","BQo0W$/@.VAtVilfP_F.","J_>={FC~cpyI$HcRn1K+","w';u`YjB~39O`M_G}"])) (d 20 (a7 (n75 [".Q(vfM:8p#J,]d.$2(6@","xGt|Oug<=5ekFC$tUrp~","54rv)vd^?K~}LRx;,VgC","\\~;lun+L'ZHDQ:1AMC:Q","@<*^PqW93weoSU^[&FEj","'xKu@p5&a`A=ryehSU(L","E`(W[*$GYs?1)|1RoIlq","3o~Tkq|WCY34t\\eUqYI_","a8H`rJUt5Ldq8AJGx4Tt","j)i``C0k7*:5w5&lm7ub","ohyF@[$OgaH;+xscB_<B","evx]`7=v@i>V}Y<|M9'K","5|}mlGvGgAw%>eHcyjm/","WkVh_rX80]D,TD/Uo:Im","r+%No6|lO$iTFm:K~t~e","RZ}{Ue8Al9]cUfsATT.I","VTc`.%JKIFLY~6x}_,[.","s.xc2r(rhuQk5N`g?A8k","UfVixF[7F|K8a|ydj*jv","opp\\ga7]=en=QO#\\Ss0^","Dh@_I^c|qNw{48pS(:]J","xr+}L{pPET*Rs8H#Nn&v","UuV4|NN`VHR}OJUjyG\\]","65Sv^*mk%H?g6m?UCz'.","+XL4T(db|ExPmi:IdTN]","c&.P$3D>ShNU{Qe2cpMa",":]X*3I7;HH|I0j~UlJO6","Rd`<%u]HA[d40],3@GAK","^yiugo=&,{GAECY6qXyj","JBcXQPOJpL%Pm"])) (a7 (n75 ["=K,AaoP8RHss}M#Z$p3Q","Hq12WNEap6,hs$E<_t[7","ZfD.hpb1#b;%bb:Es>ge","R#bnoja%Ys|~v(4swV7A","H>}miCU~bpQ_PgO:%2Kj","TM]B%`_@)G2Q=Pk)w.)#","ab'UzB.6|)p?BZpG#3=v","*=Lt2$D7Uv.srmStm^C/","7e]&tY&njCdq?OjV6Nz0","ZC#7a'{3lxtv[699V1pQ",")1;2W~rnxN1{)S;k;a+N","DzOvN\\M+3i}wT9f>aIxc","8M=*oi4~kVS_oug9ZWWL","6d1[juE*5BwSSXcXjJc1","1T.5AAbY:]w92yd:F%%L","]zGM1FAH^v,fmml{fTYM","9XZ<Zw%sd+HHKJ=1:SP#","^sO*BQ?(({RltZ1eZ6JM","HsDeEim7)J%rd+@08pVg","8\\XkNQ=f~pTO:uyz4g~_","12>*cHxDIjnnm2vND(bT","7YkxxC#Xt,1d_M;&$2*V","9bgodzQJL*h=Kku;oA;g","i:^s]\\$BlGyN|;wZuclh","%+h[^%tf7gi;\\OZqoC~G","FIyCcRsOJN\\{?wYpugPx","{$o6+/(&w'8Ayl'(&M)f","\\gZJIrnvGudrUL:/,nm6","/=_`8?#43{f6Vq5%@>\\%","bqsS%,]3gORk_c)R;<z9","ltAC8q?f0XBz6HKTGFjB","IvXLh.(MXNi8WE~~wJ$;","%DBM&R}:\\gg'EIW3@K^v","fB||Ety[?lmk3taN[IAD","u9pgl6+Pb#7pEOu2pADZ","{>toXS1q*Xf=}6]^K&bE","2;3?l/aHae,aZL'4M7Ch","UrrMW525s@`o3}=OLDC+","5mumAbG9d`CatGTcqa\\C","GO;wP{la@,~o7)^RIK./","7bQfr\\ZaS*RN\\}7q?*?p",":6:U%5sQ''8p)W.E*Bm:",">J:rKN%KuS|taJBoi^vG","%j?rG3=Upe8~IY8X_&J=","n_]Hpd"]))))) (a7 (n75 ["(]UETZ_$Oe`|4/hTri","pAbPDX&v|M]Ku;b5\\h","4[DN=>CO~n9D@mC{'O","n:dqZq[OJ#dh4M()QE","[/yuZW+iho@c~CYzI7",")<YvZke*/A%AK5`(wc","C^n\\9Ex3Lqgd^?v%r\\","H.`EFh`uNB$SEKpy"]))))))) (d 4 (d 61 JA (d 68 JG (d 62 (a7 (n75 ["1asUa:Rs0R*hj6^te_Q*",":k#P[t2oF,b,{nGwXix2","PW9'dswhZdsnXA,Tm_ws","y3`%x$.7h9KA~eNjheKt","&zTWF}j(XTH6DXmw/'g0","DUb;IpC}Zml'WP_\\Ou@V","Rhv6B4S7?M&Y@Bv$ICbU","\\.H~=6PQ(5V`{=;/;}@"])) (d 15 (a7 (n75 ["D4N(_E)W_b4F;)0J>C","jy`F|3yt$\\?in_sls^","^^dQKWbtap~_3ZN6Jg","%Gc8*}n(cE3z;e5rM\\","E]8M4`jwrB:A*>ixRq",">G_Z,BDNuk~8_QD*PR","3A|K~kMA$:W40>gOY0","Kd{3Ww'uGKy.jm1b{="])) (d 49 (a7 (n75 ["%LRY,u`MYZU,$M","zs?k@}I9zk:{^B","<vlBYEn*=s#7kk"])) (d 70 (a7 (n75 ["(w2j(k>Bch}CHG6,s'>f","n=lp+[ED\\%(GuffyDu8A","H`k]y[AQd'Hnk+KVG|2p","Z+V4ku}\\|kc9kI%ImSM%","e6?l>O.{k%Y4o3^&x>Gl","{zI)m:]bEPr7@@*a7Gk|","a.&ObO}ll<10yc.cqr43","*6[U3(@5zRmu:u%N>G<u","m.Fqmv$u?zX~41%K6~qx","d]{IY\\[Q_VLxTIi#yTCb","$}.F.c^7v07Z5cpowXx'","q0qHenCa0k_~2?lN\\[d\\","K*e?3Ni;Q#w]5F`?1{u~","=L\\'s0DB7fRO9T3LcuPa","'/IvNg)uw*N':k2rz9]{","[c$+'}$F58S'yenaI]7B","p)Pc:=M)gdRJ`4tt,t}w","(neZU1Ob1H5=DCy&]yYz","}<bV.TkQr#LjFerxC`eb","dcT'$fLZ<mMc=ck\\e(+#","8R>xs;iNs_d_['f}o3rv","T7k/&[KrTLI(UT^POp2/","p287Kk6+O8d`2c:etC3d","/.<;Wp|aem>P{R%6m~;r","eG0y<I`z<w~CrFbm2]/*","lp{^?,Go1Wgzz05j[xxo","~z\\A'1`aVE[dlsABs76t","1J|k.B:fcUg%Bk}6G)d5","sCshfLUlicISXz8Ho(Vn","={*FOjZb_EcuNzATGGQz","dK+Ro(N?n{SAr.F)ueuT","O|0$D^pk(t7\\x^s&eF/<","LBNe}@bV/I<cr)p,xyL3","f;QX,S7/h8,~Ah/NBe.w","RIs*%,b4U>]M?xMGJT(>","hVJr}'QdvBE)_q&K/sL%","+7z(y*55Ul]=N,MjOCK2","/FG[rZ&%4~adqRv94'6^","$>H`C8jc^U($>1OKNfr%","}u/;Hujv7sj<1A`Tbk=+","K44F@/Kl6HbHNQ^dmNhe",";^&_.m3y]R8JH<xBe+z^",")yut0HxYS/J4:qL;LWz.",":FPM6I+J|WiYuB7d';}V","<?j1A76bfhOh*VHk.[=J","MB}G03]K[)kx#:qr@3h.","O$'Xv~mT'(d]zU=Z?Pdj","M}dC'4jvv{q['NIq$Aue","MpS\\jGer.%\\PKjziBx(v","*w1n{W1x#II)5@B@&Z(m","7Ik8nc0QhYp@Q&LfM@,V",";%i[f_o+EoX\\:6\\];BHi","4[_nwr5&3Vh#Hyw]+\\]a","o'Eijsl2U=@U[GGjNx9N","r~|DA8:&+W%(RY+ZSe"])) (a7 (n75 ["&'^mj&Y)?uNSXr`orlXR","G<PnQ<,#C#`F#V,CSBX_","^CoLR0yt&|5?o&H]tUHb","*OCh3,Iu}t,26{p'YN/H","3T7~u}PnNrzK\\;r;`eQ'","\\=K\\r1ab8>k)[eR4V])^","^LdvetTOA?'?RTCYbQgq","fPc7#Rey`=39.2IE4M=o","A5/Je56GUsH.\\5s9E8j0","4Nl_{eswTmS~JL[T#49|","jSv/adIAf,(ZN|Whmazg","jf?2#%?6G*S,TSb[*WK`","]XzE_V\\H/hYC?B~GufeA","[=hFwJc5Jlu>}3?Ca31b","p5qkK=Gjq~PHOU@0J?Jj","N]|[MgHJ.L5)/ySXZKQA","wRT<1XpV0fRIZ9b4`]Nh","ATq)$5UvWg>ahg{\\%%&@","|\\DMCSxZ~sN~]62(KT&6","eW$6EhL^~[C?2cX%0JM@","9UXwKO*m]O8\\5Q/'(5f=","'uR(}d[+F/X\\o1vPo;]G","bd_gN;=.TvV5:i\\)Vz~6","FPrt:?H[2TVh>{F%Uo0m","@B4z>>~i}@'U5~F|ZPY>","j9P3u2]aSE$O'JbiaP}]","uM?PqO=ANTq$|5f[67B@","nZvOM47Bn2e#\\%qaW7Br","212TBh`_19/mJ+X_g(+M","T9E%|o>^%INMIt%JsD/q","3`FVO{}g&pA<oM_G1^@I","UmR3[\\\\t3hQNB\\<iJe[F","Q0wmsDZcdtL1K_9)F90l","[yFmamaNr.i5`M}87rML","8_IJO{Za{5Tg9dSntau&",";9Fb9q%JQ:Ff1.R6y1^L","x(+K+X<&EK(SlG~Hmp}K","*zZ]Mi>[8AfeE6CM0dd*","G)+I><q=)/dC_"])))))))) (d 61 JA (d 62 (a7 (n75 ["*cY*&NVt5\\p?(r2(J:\\x","a>5e_E~V|0c;u#]VEQP^","MBzgA/ND}oRAl]lc^s:i","Ut8gpAZjuw;V/V2{}VHy","eT<h_xgJrAm$*RyYADGE","p{Al]@szB<3WlGh^QWRL","uz]&b=Y6*`\\~cQ[I5R&'","}2l5yKAj1Ak],'\\`Vc@U","{?xz]jhTppqA:W}(By:+","ss2^_wLNl9Kz)AH5ajpH","|Y(i8caCxGWMef4Z37Y+","sLLjxhv+D_b|{B<x}\\c)","=PL][(?:#rsqJBpX2$1h","_vG]xk((q^a`+h+$3S?r","JNbZwiNl6)_h_5mJ((U4","{<BH@wLK2_zprYH68>qZ",":#wz5.;DEAs]jHwF>VYz","2r<b8ocfL@YQztfJl<%R","#QQNYczKqOeCz_w4je#A","(VHOzLFl_Snm2$h}[.]^","4~BxNU(n"])) (d 49 (a7 (n75 [")?B@W`LsG%Nf%B+#y9zb","M(xw{$k)vK}tYB:`3|_'","r#ztU^&2kZEzBGdh5oU8","M~]No(MK#JhUoO:M90'}","YVLbZS,[[IM5(Ota~Q"])) (d 65 (d 12 (d 85 (a7 (n75 ["$1MijIw`Mw7%<0tL)Dp8","Gu^,O{[1R%]YZ[L2/R?#","0xJJAq2`$&nKfp$B?m#?","+KNeC<6A[_Ehne</s8iA","wQsfn=K(Fqq\\WIa(C]#q","Q3i]))MnvUr*G@MUNP>7","h[cK0zWxH\\`r(wPwgx[_","3gKu=utMS6UzY[?_zec4","mTc:RfFJVkw%mw~0W8V/","Wy4kO`|LYK+9e=1$\\fQx","PWt_A/[\\?GgnVjH%&kZG","ZQa*731BkR`4PF5JQ?Xv","BpN2Z8'CQQ~f`F;xd)uj",")${<=7):iM`HA>C[L>B}","D#Xc(xV2W]~|ZT}6^1%X","cPRfY&2Dc(]).Y[DX$zJ","Wh{A#]w>S~Be@#pe$G6n","`NldSrNl+WA%G]bN%|=2","AkBV@{Hzcp.AZr:?Ix&m","6pI#Hsc=U^p%L2};h~(D","5i~.ZZ(u`l[Q?>%'OekB","Nv]MWrk(1KI@ov/@x>e<","1VsR;+;|=%wTs)"])) (d 67 JR (d 7 (a7 (n75 ["%pcjE`.'4v;9$I581<N5","dG_4p\\gK1M|'(BnHLITw","]TVK[Z;fmLIQC+60<eT>","Ww\\l:_p8{8#H'sHexWP>","g7;w}:b'%Wc+V*j5dDjb","k$8HjeDs'VIO^lA`hMqL","=#TqPPPJguvK93_R67}D","%e&.~G\\\\G*(^+;CX4BwO","VITdB#Bh;Y:.idY$<Hl'","?lDPU6Rg*?SJ]~[OV,w6",";E<DvU/hZL:{JaJgWW3(","J1tF#+3|Feu='Vf5'>El","@o6G+oSVD:%ec=dE|h`c","@oymNG=7]sfzPa=ssC[%","UA;~E*]gXC+|K:Z+3eeq","<'pOyPwp2ZLK^C&=^#Ls","vIB#rqGdUM^)dqJuQ.jf","TXxv(0#3j$:f0SZ$R?'L","vsfUG4{H7ic|s@Ww*1(D","n2q``}p=BRAqrN6EcHp?","_Nlvxw,M\\>AEJ,jF&wS|","z$']\\/ukuxYK7p4#FFir","%vtu_#G2j13dSWmA^gAu",">3hV%AuviOs\\47Mv:VUm","Ydk3)Uj?hw7FD}|$n_#t","#I6JaaM:m_7/Qqm4yb=p","my5\\XnkIv0A'O.ZULl"])) (a7 (n75 ["0cd00NM:Ny9q2fa{geIM","k^lq{b7\\1C/P}/'yxjjb","1]j]ED^Sx2538jBUj%9b","s>wJx)N%`;&xtjrvEWcU","~}?YMUY%5dG`,Kx`?T;V","+l'QW++k4W||Ze75^?DM","V{prw\\;72oD&4jG?3g2/","3n8#mfal'I[v?R0lcKI.","Nb@:50N@]<P;1)a5g{kV","`X]tA}1N8%8OEh51STWf","85V[w(`8n{>R*k{\\Lo<m","9hzNEB%s=z=t)uBq(Dd_",".p;3D9f|z3dVFUpL[&xi","3MTXucq_sYhe@Ftgh%]L","eb0G5UZ?Ef<JvH&d\\0>9","l3i3v|x/fs*$SX~WDs=z","}H*YiS{mr85fjv6hW0=~","p5q}0:>NKc:\\@Mt7ykok","Y<VB.5q_C4d1|7&idAlQ","'M1;br(A%w^Cnz|vOzl+","\\$@D9jZO(O^/YIB;b*?H","m2cbV*g@[~=*3h]\\s@?N","t5se2_q3yQ[0^K+\\wYq,","KcO\\c}f4tP9{Qrn`K`Ne","S/Hc>)fRihqt#O2b$B5{","(G~(%9kxl{F::tMpe:M*","kV;|tJ\\wKFp2]slD$|_&","<5M3Yp4`ww?aCVNNm\\]/","*TB]|G@Kh1#sgte0)pxO","WP`FL*aBUmb1wDLDcA;*","}w,mJ<Cm#qTU)#smx+l/","gHG2nADY@/_UNwR$eI%_","{.w{6><"]))))) (a7 (n75 ["7o<,s_a*n?wjF:E,?CHi","Tsz^Ww4`NUN=ndy)d'TO","a)vGGS1OUSX`I_&L>C`E",";sqm0u5[tTU#uBvJSV}_","X'>IN/bl;s;b7n',`bmL","]KpaSvZKgaha3*`v.bS(","4mI'kmt,6r56x>q}Y%xk","27C{AJ+sa5%I:ym\\LNpB","gOSlw[?'@c%gAnb[sPBm","<^Ji*[YHG>X'poH_5tYp","APu^6=KLI.Bsw^0^H={p","zHe\\RZ1,tkFZ%MLi[WE*","uG~hH16+6hx54a:i=Oez","~_k7:9o5>8I8)yw_RC+>",">]lplsBM`Fzh7.>~2\\6:","/YCOpCiKDX#uX)8Mw*Ad","=VT4&Q<cq:C2>_o[};qm","a,*OK6n}u]N]md8]K$lY",",Ncz2`fUwaH1mkad4bO[","eq\\_^eAs=p*^tA$+=6qG","_<kX3~}*=Z9lvspi|Pn,","mO"]))) (a7 0x3d00fc6a720a4a07))))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,⟨r12,r13⟩⟩,⟨r14,⟨b9,r16⟩⟩⟩,⟨⟨ch,⟨r18,bV⟩⟩,⟨r20,⟨r21,bX⟩⟩⟩⟩⟩,⟨⟨⟨⟨r23,r24⟩,⟨r25,⟨r26,r27⟩⟩⟩,⟨⟨r28,⟨r29,cH⟩⟩,⟨r31,⟨cs,r33⟩⟩⟩⟩,⟨⟨⟨cJ,⟨r35,cI⟩⟩,⟨cv,⟨cx,bU⟩⟩⟩,⟨⟨r40,⟨r41,cB⟩⟩,⟨r43,⟨r44,ci⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨b_,r47⟩,⟨r48,⟨c9,r50⟩⟩⟩,⟨⟨r51,⟨r52,cg⟩⟩,⟨r54,⟨r55,bQ⟩⟩⟩⟩,⟨⟨⟨r57,⟨bW,r59⟩⟩,⟨cq,⟨r61,cL⟩⟩⟩,⟨⟨r63,⟨bZ,r65⟩⟩,⟨r66,⟨cw,r68⟩⟩⟩⟩⟩,⟨⟨⟨⟨r69,r70⟩,⟨r71,⟨bS,cK⟩⟩⟩,⟨⟨r74,⟨r75,r76⟩⟩,⟨r77,⟨r78,bT⟩⟩⟩⟩,⟨⟨⟨r80,⟨cm,r82⟩⟩,⟨r83,⟨cy,cj⟩⟩⟩,⟨⟨r86,⟨r87,cF⟩⟩,⟨r89,⟨r90,bY⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def a8:=tree85 d (fun i=>[Jl,Jm,Jn,Jo,Jp,Jq,Jr,Js,Jt,Ju,Jv,Jw,Jy,Jz,J0,J1,J2,J3,Jx,J4,J5,J6,J7,J8,J9,JAA,JAB,JAC,JAD,JAE,JAF,JAG,JAH,JAI,JAJ,JAK,JAL,JAM,JAN,JAO,JAP,JAQ,JAR,JAS,JAT,JAU,JAV,JAW].getD i Jl) (fun i=>[(uCd),(uF3),(uBJ),(uAj),(uE1),(uAQ),(uCU),(uHh),(uVP),((fun t=>jU (t%268435456) (t >>> 28))),(uC4),(uFY),(uO),(uM),(uFI),(uS),(uBQ),(uCq),(uBA),(uB),(uDL),(uCW),(uSz),(uAL),(uHv),(uBK),(uK4),(uAv),(uFi),(uJa),(uBL),(uAA),(uUr),(uSM),(uIv),(uBh),(uAS),(uEX),(uAk),(uCD),(uHy),(uAf),(uA4),(uB4),(uJB),(uAD),(uTH),(uAo),(uFa),(uCY),(uI7),(uHx),(uLG),(uTF),(uaT),(uQW),(uFA),(uAP),(uJ),(uR),(uGp),(uOX),(uLR),(uC5),(uAX),(uDW),(uFW),(uBr),(uA3),(uZU),(uCz),(uML),(uBz),(uAu),(s 3 10 21),(uGD),(uLF),(uCn),(uTS),(uMS),(uPl),(uBi),(uEL),(uCI),(uMI),(uQU),(uCB),(uNq),(uWI),(uIY),(uHd),(uN0),(uD5),(uGt),(uL7),(uOK),(uSm),(uSL),(uHF),(uTR),(uAw),(uHp),(s 5 10 13),(uBc),(uYl),(uOh),(uTK),(uS0),(uZw),(uAe),(uKE),(uHG),(uE5),(uES),(uWE),(uH4),(uQF),(uDC),(uVI),(uKp),(uJF)].getD i (uCd)) (uCd) 7 6 7
theorem qRf {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:x92 x19 x8)
 (r1:x85 x20 x8)
 (r2:J5r x20 x30 x19)
 (r3:J4V x20 x8 x30 x19)
 (r4:0<=x21)
 (r5:xK9 x21 x30 x8 x6)
 (r6:bZx x21 x30 x8 x6)
 (r7:xce x21 x14)
 (r8:x92 x21 x14)
 (r9:J6M x22 x19)
 (r10:J5N x22 x19 x6 x17)
 (r11:J6d x22 x19 x6 x17)
 (r12:x9g x23 x6)
 (r13:x9g x23 x22)
 (r14:J54 x23 x6 x22)
 (b9:0<=x24+x33+x4)
 (r16:0<=x24+x16+x5)
 (cg:J4x x24 x33 x4 x16 x5)
 (r18:0<=x25+x0+4*x5)
 (bV:J5y x25 x28 x33 x0 x5)
 (r20:J5d x16 x26)
 (r21:Jdj x16 x26)
 (bX:J5n x16 x26)
 (r23:xcH x27 x9)
 (r24:xb9 x27 x9)
 (r25:J4B x4 x5 x10)
 (r26:JbH x4 x5 x11)
 (r27:J9W x4 x5 x11)
 (r28:x_w x16 x12)
 (r29:xcH x6 x13)
 (cx:xb9 x6 x13)
 (r31:0<=x6)
 (cm:0<=x17)
 (r33:J4n x6 x17 x27 x31)
 (cB:xAz x6 x17 x27 x31)
 (r35:xcJ x30 x27 x15)
 (cy:x9j x30 x27 x15)
 (cq:0<=x19)
 (cv:x92 x19 x30)
 (bU:x_s x8 x18)
 (r40:0<=x31)
 (r41:xAC x31)
 (cw:0<=1+(-1)*x0)
 (r43:0<=x33)
 (r44:xvq x27 x7 x0)
 (ch:xK7 x27 x7 x0)
 (bZ:x9j x3 x7 x16)
 (r47:J5G x30 x19 x8 x6 x4)
 (r48:x9j x20 x6 x4)
 (b_:xvw x27 x15 x6 x4 x14 x3)
 (r50:x85 x28 x23)
 (r51:xKG x28 x5)
 (r52:J4p x29 x24)
 (c9:J5T x29 x25)
 (r54:0<=x15)
 (r55:0<=x16)
 (bQ:x9g x0 x26)
 (r57:x85 x0 x26)
 (bW:0<=x32)
 (r59:Jcn x27 x9 x19 x6 x17)
 (cj:J5a x4 x5 x10)
 (r61:J9Q x11 x2)
 (cH:J7b x1 x7 x15 x33 x16 x32)
 (r63:J8t x15 x33 x1 x7 x16 x32)
 (bY:J4E x16 x12)
 (r65:Ja6 x18 x29 x7 x13 x1 x5 x2)
 (r66:bZV x13)
 (cs:bZa x12)
 (r68:J94 x6 x13 x27)
 (r69:bZV x7)
 (r70:J6a x11)
 (r71:JbC x8 x20 x13 x4)
 (bS:J7w x10 x11)
 (cF:(0<=(-1)*x24+(-1)*x33+(-1)*x16+(-1)*x5+(-1)*x10\/0<= -1+x24+x33+x16+x5+x10))
 (r74:JbC x23 x6 x13 x5)
 (r75:J53 x14)
 (r76:(0<=x19+x4+4*x10+(-1)*x16+x12+x6+(-1)*x27+(-1)*x15+x7+2*x11+(-1)*x24\/0<= -1+(-1)*x19+(-1)*x4+(-4)*x10+x16+(-1)*x12+(-1)*x6+x27+x15+(-1)*x7+(-2)*x11+x24))
 (r77:(0<=(-1)*x5+x29+(-2)*x19+x33\/0<= -1+x5+(-1)*x29+2*x19+(-1)*x33))
 (r78:(0<=(-1)*x4+x5+7*x10+2*x11\/0<= -1+x4+(-1)*x5+(-7)*x10+(-2)*x11))
 (bT:(0<=(-1)*x19+(-1)*x8+x16+8*x11+x18+x7+x13+x32\/0<= -1+x19+x8+(-1)*x16+(-8)*x11+(-1)*x18+(-1)*x7+(-1)*x13+(-1)*x32))
 (r80:JaY x27 x7 x9)
 (ci:(0<=(-1)*x8+2*x11+(-1)*x13\/0<= -1+x8+(-2)*x11+x13))
 : False:=by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33)
  (b 41 (b 20 (b 10 (efK yEY yEZ (l (q yO2)) (l yO3) Jia (l (q (a (a (a jVW jVy) (v 8)) (v 6)))) (l (o Jis (q (a (a (a jVx jVa) jVA) jVQ)))) (l (q (a Jlw Jge))) (l (q (a jVx Jg9))) V0O) (b 15 (b 12 (b 11 V0P (l V0Q)) Vzu) (b 17 (b 16 (l (q (a (a jVf jV0) (v 4)))) V0T) (b 18 (l (o (q (a (a jVp jV4) jVY)) (q V0U))) (b 19 V0V (l (o (q (a (a jV9 jVu) JQ4)) (q V0W)))))))) (b 30 (b 25 (b 22 (b 21 (l (o JiF yCJ)) (l (o JPS (q jVV)))) (b 23 (l (o JPS Jjf)) (b 24 (l (q (a jVX xKA))) (l (q (a Jri jV6)))))) (b 27 (b 26 yF1 (l (q (a Jj3 yMW)))) (b 28 yF2 (b 29 (l (q (a jVc Jlj))) yF3)))) (b 35 (b 32 (b 31 yyP Jle) (b 33 Jhc (b 34 (l (q (a (a yO4 JhE) jV1))) (l (q yO5))))) (b 38 (b 36 (l (q (a (a jVa jVm) Jg5))) (b 37 (l yO6) Jh9)) (b 39 (l yO7) (b 40 yO8 Jip)))))) (b 61 (b 51 (b 46 (b 43 (b 42 JRp Jh6) (b 44 Ji5 (b 45 (l (q yO9)) (l (q yOa))))) (b 48 (b 47 yyQ (l (o yOb V0X))) (b 49 yOc (b 50 (l yOd) (l yX8))))) (b 56 (b 53 (b 52 (l yOe) (l Vzv)) (b 54 (l Vzw) (b 55 Jn1 Jim))) (b 58 (b 57 yYU VxV) (b 59 Jj8 (b 60 (l (o (q (a Joz jV6)) (o (q (a JrX xKA)) yOf))) yF5))))) (b 71 (b 66 (b 63 (b 62 JZC (l (o (q (a JZy JjL)) (q (a yF6 Jk0))))) (b 64 (l (o (q (a (a (a Jg2 JiH) jVe) (v 7))) (q (a (a (a jVM jV0) jVr) jV5)))) (b 65 (l (q (a jVr JiZ))) (l (q V0Y))))) (b 68 (b 67 JjK Ji1) (b 69 (l V0Z) (b 70 JZB (l JZD))))) (b 76 (b 73 (b 72 (l (o (q (a (a (a Jhr jVS) jVk) jVY)) (q (a (a (a (v 8) jVl) jVL) (v 4))))) (l JZE)) (b 74 (l (o (q (a (a (a (a jVp jV4) jVr) jVE) jVD)) (q (a (a (a (a JnA jV0) jVc) (v 5)) jVB)))) (b 75 (l (o (q (a (a (a Jnd (v 6)) jVk) jVE)) (q (a (a (a jVU jVQ) jVL) (v 5))))) (l yBK)))) (b 79 (b 77 (l (o (q (a (a (a (a (a (a (a (a (a (a jVh (v 4)) Jj5) jVr) jVI) (v 6)) jVm) jVo) (v 7)) xnV) jVp)) (q (a (a (a (a (a (a (a (a (a (a Jov jVY) Jkj) jVc) jVN) jVQ) jVX) jVM) jVF) xhL) jVf)))) (b 78 (l (o (q (a (a (a jVE jVd) JgB) jV0)) (q (a (a (a JiU jVw) Jgu) jV4)))) (l (o (q (a (a Jl9 (m 7 jVB)) xnV)) (q (a (a yxc Jsj) xhL)))))) (b 80 (l (o (q (a (a (a (a (a (a (a jVi jVA) jVc) Jof) jVZ) (v 7)) jVL) jV3)) (q (a (a (a (a (a (a (a JjY (v 8)) jVr) Jrw) jVn) jVF) jVk) jV5)))) (b 81 (l (o (q (a (a jVm (v 7)) (v 9))) (q (a (a JrX jVF) jVC)))) (l (o (q (a (a jVA xnV) jVk)) (q (a (a JhB xhL) jVL)))))))))))
  (d 62 (d 52 (a8 (n75 ["$)Ss)t:oeuA#qf*pGvp1","(r0}cf:KYXRw3W$;J@r`","Ii@L&g({R*$6&,\\}/);7","AGq`}|;7g@G:H,)s9g>|","2%%=~3W9*?)gS;*e}f+r","'(:T%seyrle_0R^]iu\\^","$<(},ip;G$ck}G6[a{W$","/18YUH_I[`WGi,]_I8*G","nnU@gV/=;;0>K?&,zYHw","{h7[}243P9Loi%p\\>WW1","PPZRsB;tB.}r>Y`d&+'x","$funs*Yrt#hziDxQAvaI","#CXb7R)Hu{xvymdC%\\m;","&NDZw=h9{x,<I;,&GF\\/","\\(jXOJYfnbNr|hGnNUng","[[frbxb>|HbZ6<Z4XcbA","+zWromDKbwx;N5:wxdSE","%[Fb,Sjz/Pt'C9IL.g\\|","Y>y.E3)16q0v{z()V&^"])) (d 72 Jo (d 21 (d 69 Js (d 20 (uO 0x834) (d 67 (uM 0x408d455) (d 68 (a8 (n75 ["&0VoB)[(,x&[6QQ8u[/f","eD**Yh#6FIgSar6~u@4X","a7~[bq1i90yTuooT2wL*","{,]t>GaV#C3$PwcWY56g","\\+sypXA8pnf&Xm8I}KOE","t(R){%=_6&g}r38N?/B}","RxOv4Q=jFW]+%4F3}]<T","H(NP8fl*a+UGr'AHSHW~","x[#j;#I@4dj_+zfc7lJh","b*MUz7:+Em}?,W{6O^\\2","5Sd+VOG87vKrR6ZSb_#_","s;]>_d5)hW+tL$>bagfq","1{kyj.;\\tAUpI?o7.NLN","4ZD3xd{/TDs;z]ftvkWZ","MXc:urb?F\\g.RXa;RI;{","gUm;.,01<o<@h\\)Ia?~A","8x>:oA1K.goM>/@*czJ{","^jkvAk,Atzg2^nGor>gQ","#7Sn[U+vs?M7O]J~B6D1","A%'09|xl%V7z$|@V}^%[","d`3fCClm5x\\_ybk6zy4W","Nrd$+)1bgXSw6,Ei8<7<","nDk[E}dH8x6d9]sS~Q.L","Z^^|0Hq:TDOUu`D8?/(F",">A_&G=^9<tFj7Z>`aNze","OwYffI$d`krY/)eo|mBb","=%]*BJf],iYjw6Fg:tol","]6EivDp3vbLUaEHL*76Q","GP<9+]H<@'wld5qQgGZ:","mYA]*NrF'p9IL2ge<Pe.","TLp(E%>%)bjYUJQ7XuX(","Qa.8)yW,=5CubIFzyUbo","jT5P)g6Li)Ocnnwdta*#","HH~+1y9zqwL>[]ypZ'YO","Vv6p<o;i34d#DkOYa`wQ","w6.B6_AL&>E;xyde=]d,","r0hq+q)B5E6kDnmKL4;y","`XV*[Lv*kTv;IKllCzW<","P?a<mmb\\<aGrGbQ=}$r2","t(#C7x5@>yYv_MwY>6X,","FQoK]S\\g+~sQ`Uc76vZ`","5Bc:_aJQFAiHS"])) (a8 (n75 [";EVsyt||AN$Tqe{]npy<","w9$0@j2|Bu}Z9c}4c9{t","^WyTd_|6R~&G3J?kr~6V","8WRuP/>xGdjoWv`[<'U&","|{\\_T^4^j*()ibcd#VM@","Ysgv]~eB`(Nox38cjnQb","vfgCyGpP+o3n(*oygUlD","V[#hpruw8jtq|e}/SO%*",",SB~3]6PY;~|AzE#0NqK","C*W_je),U+wa7e\\8}S,=","#5)N}F+22Cux<.7=gHr,","[i/}9%z$~*>G57_39z`Q","y:Cypao}pBafHFEy8$9[","mw|R.Lx@|GHK494KmD{F","7he@Ooh?H#'G_rDfk~Nv","mHJM>Jp*M~x&cz;[l,Bo","D#r'fSV[4?ikT@N>Dz<F","ZmAM=0$*ILl)Khw;D}9k","N;oL*8TA5gihc:F%QTq+","|DgJ{d/EoS5,>=R+j5C0","9S'wzE9I<kKSc_Oi;L.w","|lNKZl.|&0*rat(`/1|`","{mL~?{B*c&N'jn{];4Ri","3Zxjud$X5Oz*L9Na|r35","?K,Z%kW^b<L(:iKMDx^L","Sn<NTR#hfUUWM=~akf;c","mC3tAw6]/G@+q7&kh=w~","G1$44U8&yZ\\5XNj;jvFo","Vq\\;<7Pg13Qr}NwF|E]W","xTV>hn\\Nn3)f$yHf5J$c","8P:Ics#\\e;K=U_W&>DbL","@Uwl4NK[g0x@ts#XK8Ef","KFfL4]A0uE6)cUyZ~#I`","=$bO_[G'<)>VTz)lA6@2","llky`jf0dd8_G<w2/,M,","T(51eSZ|V[v~/zc=+js,","1l)cy~(fb_iHmOg19$qW","Uxv<\\u`v2>d)NY4b\\5X&","k7E?O=|R3[^Luxpn9}8#","8@9v;uWisM&oV82"])))))) (d 74 (uAQ 0x96203220516c) (d 66 Jl (d 76 (a8 (n75 ["8TJHg&)Ysp8`eCBxV.J<","c5USDO4pZV^O2)D{e`Qy","aY:[[*4Sn/[)75v7hGTY","7L*VpZB+$3J@=?r#r6WO","mee%[vx2%Uvh#0^|Zp.R","&>E`gFB,>[~wZlagzH/B","zEm|w1|Yk5LU@j,;lK\\;","wJ|Lua|>@?,=?/n~Di==","h\\/o<7.I*%?d`(I~@KxT","]K86bO?DYmdrTG:whb`C","DXNTB@)quY'QnD$({@_f","wR)~Unoch)M=(XL#L\\30","KGTd6Etz%`pP%aV{QhM@","J%><v}@QL)M|4ZZ%U@BS","@jLyi>[h^j,P3;v[/.+l","'v2NOm<]QgvV3%AxyZO6","74hH]:VoZ$OXN+?79$ai","]TN:Ap3$SYNHczK5sH9j",":`;aCz;WKuHbGq]X)?oP","wrO.sj}{#'$\\np`b74Nr","U`P4SLErqy)$^#Gr{A[W",")GAKPZ*`Zb|>#Gs7b@fP","RJ:B#rX2xqV41Eh:KNJ.","aJC]O^__;kYc,9B_HApY","88R=#A\\nOcw140%Jn_0U","uyJ%*p^X]~g`&6oirr4i","XP*`_Q:LeT)7#61cGnAV","75Sqe6ZY`f>[`dh%cp4H",">4P1'eSUn]cUxrE/*<%3","ur$L.'|}Sdh@@AC=o3dp","fv^zMmfh]Ea_b~MZ#Us*","}EM{[v#Y}o;(UaQrV]yz","u;7%zV?4Px*Sy8&D%b/$",">EZTr0c@h+4vkRQg?H12","?LR}Z}97[mKy(P&SRyT,","9FeD[C+Y[,kW\\XnEJ~;.","T|46tor2neE)h`/@g<Fm","/$JM?#\\U/5r3$i`T{X87",":mjzHjook#)i26W+aIx[","vzUWs8jp|b47{7791Yec","~Jbv\\0^ZHLaFrtTn~b~M","{}%TkOk*9:S&@h|dKq00","&WjD,fbSq#jxD6I'9jMA","?sryT[MzkaO+,u;/AF\\j","Hy;Va1lfahY1XQD[RZMv","LJiu@Nx<*@()+l.H?[Gx","'qx1fT<xh+QzUP#X1flZ","4aTvbAc't2.8E2d)d`/n","8=O`#%x\\;AqMJK{]y%8%","k{h_{{P\\e(mk&l_=Hh5`","vb|;:pcV(Wu=/td^P6GP","=Y5F6dWqs(i*[i'L{Hr)","Q(R)z/+xrI2$rvf4k%+Q"])) (d 69 JAB (d 68 (a8 (n75 ["&v'+,zj+Xt_ZT*Vf$]]2","ck$ooJ^E>&RuJSSv#0g(","?~(q>A`N_I8K'X3z^vyY","N7Pg]HjBs\\K{i:{'_3a6","dF}A^3Os~GuJ},RcIL*D","RBz4&)'Vne8dS7Aj&f`$","C`6K%9pDf?8CfV*vp>;U","NZ4M>ljt?}z=;$'.m#fY","}br5B>i6X4,]xE~h}~/g",">C2n+*<a1xNMzB'(|IgY","l.,l.x3bfk9%P%QITu~K","Sp}S{jl,PooG]D5[$Ywf","nj%9N_A[D,;Y&tqD@%W$","KrYp1Ygp8{fu?ZgT5`N<","G3G@KGaHY<x@_yuMw@lP","7,?pZ+G]'[8E4aa}w}Jt","Mv*^KDw^xW{A(Kl+mC1G","tmfCpIDYSuC~#jGdV.8X","Vjl1KT}$ad2h(#/MRP$U","xD'WeCb?0.:R#+iBZ(qY","y\\@[n6Fm?<i@pg^DG+Or",")XQj>pA$Y['RD$0p4|nx","OPwTDdK?=PJ+%k}%Z&.K","gKdXKD_z|;sq]7PK=$2_","w$N9/gU;YZHib?Tyjvo0","DE]XoTmy^U_uV*@(iif#","NJd;+(2F]SHn6@C~(Jou","VKFAfLr*>K@&sK6eS:k[","~H[CGkfT<{]]w%Z\\?w`r","mV/7O{vpLE[~\\3ZRfxeh","]16Bu:P`G[v/MG'bsetx","?YbZcW?Gwj|zejdI+i\\)","Bt3*de:#4}o@408{_,P$","KdxoS{;"])) (a8 (n75 ["9lYy;bV2X,]a%7q\\5wt4","WYYQy2$09C7y(p5J<^0{","mOsCFR1Fnv&FBv&?(r2P","1vW{>Y;B|`)GcpVCz[99","NqKIrdfc83ds}??H])k*","d\\w{$E$ahSVALq(p6HYr","exnkM.?o]IB]i0vW#;+y","'C9^GQL~SPN^A=tTeB5$","VU`E%rD0T0/Xv4Nvu<]2","K]kQx*j4N[K(3QC3[\\8c","{3#Vd|J$CQkSHwikw(nY","1OJ6/){3KI{.U,lV<:co","&:Y,tF~,}mjzY71FN<Im","pP`re^,WIK(Yg%%w2d(P","DK.K6;%n1KaM`e0r%W<@","+jh|s{'S2?@rhQZi:f_f","orcR]u`mKkSCVN}z;z%+","4eNTS4GF:w\\S5RrCSznm","JpB88kP(.0_@Td/}M87S","z4^d;^Y#`DzB.<pRkt^+","?02@X:4to#DzHBzuJZc7","L)U:XEQnPqA?%[Welku$","i<.:.oW_g2``d,qysRQE","z.d9GK*h6),y}i}z.0`o","%i>9YmY%/w4I^.^$&BWG","s<|K{dI&0i$pTtVVw=Az","_}}:}KSyxY?jUjJOF/4W",")48>0$,=z\\RdZ4ih2.oJ","S7>,9h3sn*5]OZfhY*zl","0T_vIcyD/(FUD~nj|C5:","\\BS(|NB<m:$NQP;d:yQg","Ui;;Me2mZmpsw<3o$n:~","q\\vh3:UV4D}yRU:pcBeJ","0Ejg~{"])))))))))) (d 52 (a8 (n75 ["%s(<Ma7Q?%<gn<HOc>","|N*Udy.B7ew/l._f$z","FhyS>\\50TL9tY_${7&","S.e:'}2w\\`2ri~o"])) (d 69 Js (d 66 Jl (d 14 (a8 (n75 ["$IYG|RK{XUcJ\\w0X1.RV","ZWnOp3<C*\\}J'H@c1#Au","[1]Uw(joj9pveN&$xq'2","hES'sFrv0Ez@8gGvBy#j","'3C$MHpx+X;`y;YNtY:B","I$o)qVAdH,)MdB^7GyTz","Pjvn^c32#>Vxz/8t}a&|","jJ;~7p24Hlt>dTUa5BvU",">kUwS=n6Nncg]]J`4e?p","]W5|U;UA?,@)CWON<Uym","D(ul'P*6E_VNBcchY>Jg","Jnh@G$oK}',de@]A|{s>","n|W(x)X'2%O_QAcf^+QK","?on0'%^N`x|TJdnpncVP","21xiAlK%Y*\\L@5jrp;b$",",]bM=H?uGv2+sw+Qk.sv","RfojP:PK.7]O]c]2a>n_","3S]EVJAue]K%ECaC}?.0","3,pynO^c}&>6]r.*?~53","NKrjXA_<;xJ_U`~(sx;F","soXp&K"])) (d 71 Jn (d 21 (a8 (n75 ["15\\%?u|Pkut%/Ue^<8tE","28>AX%Eu.*>mCwAl=\\14","+H+Gjk&=b(>ZQTB14vgg","(QZ(1{RRU~&$>scnZmMj","\\X7nlO)BJ?1iv2,1XsGF","w|q4V:\\;uM)WH(@Dq*F9","mtnr5~6rvs@rJ@Y2bZmz","l9_7~(Ve<t\\]5Kz_}5iD","JJTtR<<GFY<BmO?UoN:N","Zm,}c&1z':RHy\\GDU+l#","V=(VaO\\.kvJz3`o7*8&/","o$CeHs_80i&F|L53`AY%","c[z9d9;2U_F4`@m@,sVt","D#+#2Tds[@~Z8j5;XpR\\",":O7g.]kglF*>Kj'K]Hpy",",3bDgQcQ0].9V')V)SWn","8wyK32n2EO+B>YSH0"])) (d 74 Jq (d 76 (d 3 (a8 (n75 [",gHjTo,=K%(x]:M2K+{L","/K+an__jJ:#*6;f\\#wMK","|Qye6dA`2mVr+DUa0aSw","/'V::9>TsffjGgXj_&v'","ycArv#z1O33i#gjW{\\%$","fIX<}%a.@@.&]bd@k(;t","7|A4M}T~`?P}=X'yZ3ck","XR9bpc<_E6x1T#w_v4fd","G=KcT1a7M.1D5Q[0Zo$[","?ph*FK*Ij&*046c7mR%$","SIPj6$rN*c:PQ/{%j0rR","0+[}N3.L<eDPJLWvC{g&","R,oavEqmkh)>bU*>e{&t","ywPh71hKB;mg,0(<.6YH","g*S)o&t<jzEu&HII/zDf","Cu?\\e=4AfI0BUw%v|:8#","L=KGemV`78C*5kOXA?JA","K;%RlX>wB]6J&]|M4USr","Ck1/.~E<`*}b9mTz>?#K",":wcs3.n%MbbP'{vBy8c)","Nw46{'1|u>.91KR:{cBL","0#8BQ?5[cUr=_D9YQkl\\","7>*d8g$?:5LdVifJlv|k","x'&D~BZe[HIqzDVgQPHg","#jA40]c4A_^#Bts3W6;_","C*/?N)\\RN~*n|DA"])) (a8 (n75 [",^8]Tv2|MH+qdw7eo\\?#","Z@[j]~n,bT;q>B4i>VPM","\\dM:?}R~7IFo)A'D_et%","rWO:%=2%mE/AI(=Fmj(7","z/D2RYK>;S9vwKu]o]$8","b9s%lqy70:ZEMN*pdWBO","vj:Zv25wFW<uHI9Aqa_B","(J=;X?DRcPQ*pkfN;=@`","?_>U\\5V:5:klb]p_t>.1","xEbWQhYew21Lahsp<m@T","(J8M'RE|y=]WN[<hIF#$","HNo9l?d.Yn*_Ni>Du>m+","U9G6%b,`QGAR47_41'Up","C$?J{U1k^qx6jIr&V%U`","heCD(b:6C'#]wi3{hUPF","ytj%xefSUf^PN*M._nvy","bXM7{FZ3}HpAH4Q'k?tF","jFPd:13GuO\\g;Uh}g,C+","q1G8u#DKv`ZIt,QBLvLP","ZOnZOx|m`22sw>/wIebt","N(F*Fcn5WjkL)us"]))) (a8 (n75 ["E.1Oqs^}W;LoJ<XuBJI)","wmPmjW/pPkVPitG9u5ml","Quhw/yM57M$=|h]o4g9u","H~T.7#>;;p=#h`_lO)PJ","d(l'(\\tK|Ko)23=VBZ'8","%Xv$\\]F;lL2cV=kW+<m>","cA2Ui@$m]%1/*Ehw&HVx","A'C~I>0fj(rY[of[(JpX","FOgx1<OOVZChA)rZv&]<","TG:lyGWHMYNZquH#1'd{","cnWXa8#f+i6%0}z_C]Dk","CIdh7}Q3M4YhDmQ63h.c","H*0GdEOIX]6%1EX0J,Q=","C?nG9adx}BGFb])gFigQ","2:)DI:}j3%M~Bg=LB(Rm","%Bo#GWxq==kfP+W\\~$'0","4f2[Y&uG>>?&o1wp=}*b","}{M<GR$6M28Skg8UCjN0","L=V7O=MnQe{x3NS8NbNp","w(@wRhWgmh.29ou@kx_E","WI/E~Q5#t;`0PUbj`m7:","u1,w[6~I_8]k~J}P\\vf9",",zUsQqY0Zl{%EE}@fZ[$","fw88P6gCS_,SqFFQ/hD{","AemY,t2icP}_.uwtkRKi","]IP17/Gs*7Ah>9U*zpcd","Pfss$3Is:|qMVT7Ci[eO","K8Kfe:{+gkFQP%MN7Sle","/`dqfe>$%ilR3d>*&l_7","@N><idM<Y.NA|Jp4q)np","gSgR$[Wc$]ac2Xm3i'Vk","}9*vA\\y$^rI*(As~8`WW","cI{3B`L5j)4UPKO\\F,8%","'za@D&PyhdLQ5G$C87_$","25%}~x&qdh0P/2'bo#,,","}<*z#t}X_aYxhrVO[7g$","BMJT<v0Ao:PYV|56[eQA","2T(KSFqDhBF>pa8wQ0FD","[`xJ?G.2SG|LFgE@(Fsp","LvXgF$i{AsV$D'YR\\RjU","Y4cs&:J8BAG9EObBBidf","Ft3|>qfPjIj$$k{{k_?0","$l;blwBA_aZc9fht*_,v","T{dWu)d6O}x{Bxwwo]Cr","(M>w.bRKla.45Mx`/NoC","e=M4$e5#?~^%5%~_"])))))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨b9,r16⟩,⟨cg,⟨r18,bV⟩⟩⟩⟩⟩,⟨⟨⟨⟨r20,r21⟩,⟨bX,⟨r23,r24⟩⟩⟩,⟨⟨r25,r26⟩,⟨r27,⟨r28,r29⟩⟩⟩⟩,⟨⟨⟨cx,r31⟩,⟨cm,⟨r33,cB⟩⟩⟩,⟨⟨r35,⟨cy,cq⟩⟩,⟨cv,⟨bU,r40⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r41,cw⟩,⟨r43,⟨r44,ch⟩⟩⟩,⟨⟨bZ,r47⟩,⟨r48,⟨b_,r50⟩⟩⟩⟩,⟨⟨⟨r51,r52⟩,⟨c9,⟨r54,r55⟩⟩⟩,⟨⟨bQ,r57⟩,⟨bW,⟨r59,cj⟩⟩⟩⟩⟩,⟨⟨⟨⟨r61,cH⟩,⟨r63,⟨bY,r65⟩⟩⟩,⟨⟨r66,cs⟩,⟨r68,⟨r69,r70⟩⟩⟩⟩,⟨⟨⟨r71,bS⟩,⟨cF,⟨r74,r75⟩⟩⟩,⟨⟨r76,⟨r77,r78⟩⟩,⟨bT,⟨r80,ci⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def u75:RArray Formula:=(b 48 (b 24 (b 12 (b 6 (b 3 Vzx (b 4 (l (q (a (a jVl jVt) jVi))) (b 5 (l (o yF0 (q (a (a jVS jV1) jVh)))) Jia))) (b 9 (b 7 (l (q (a (a (a jVW jV1) (v 8)) (v 6)))) (b 8 (l (o Jis (q (a (a (a jVx jVt) jVA) jVQ)))) (l (q (a Jlw Jge))))) (b 10 (l (q (a jVx Jg9))) (b 11 V0O V0P)))) (b 18 (b 15 (b 13 (l V0Q) (b 14 V0R yxD)) (b 16 (l V0S) (b 17 (l (q (a (a jVf x8P) (v 4)))) V0T))) (b 21 (b 19 (l (o (q (a (a jVp JfY) jVY)) (q V0U))) (b 20 (l (q (a yBk JZs))) V0V)) (b 22 (l (o (q (a yBl JQj)) (q V0W))) (b 23 (l (o JsL Jjf)) (l (o JiF JYt))))))) (b 36 (b 30 (b 27 (b 25 (l (o JPS (q jVX))) (b 26 (l (o JPS Jk1)) (l (q yUD)))) (b 28 (l (q (a Jnh jV6))) (b 29 yF1 (l (q (a Jj3 yMW)))))) (b 33 (b 31 yF2 (b 32 (l (q (a jVc Jlj))) yF3)) (b 34 yyP (b 35 Jle Jhc)))) (b 42 (b 39 (b 37 (l (q (a (a yO4 Jhv) jV5))) (b 38 (l (q (a (a yF4 Jhg) jV3))) (l (q (a (a jVt jVz) Jg5))))) (b 40 (l (q (a yyt Jg2))) (b 41 Jh9 (l (q (a jVi JhV)))))) (b 45 (b 43 yO8 (b 44 Jj8 JRU)) (b 46 Jh6 (b 47 JoF (l (q (a (a jVu Jgb) jVj))))))))) (b 72 (b 60 (b 54 (b 51 (b 49 (l (q (a (a jVz Jgm) (v 0)))) (b 50 yyQ (l (o (q (a (a jVt jVi) jVA)) (q (a (a (a jVt jVi) jVQ) JgZ)))))) (b 52 yOc (b 53 (l (q (a (a (a (a (a jVz jVo) (v 6)) (v 4)) jVK) (v 3)))) (l (q JPP))))) (b 57 (b 55 (l (q yUU)) (b 56 (l (q (a Jp7 Jin))) (l (o Jo0 (q yOg))))) (b 58 (l (o Jo0 (q (a yUa jVv)))) (b 59 Jn1 Jim)))) (b 66 (b 63 (b 61 (l (q (a jV5 jVV))) (b 62 (l (q (a (v 0) jVm))) (l (q (a jVj jVX))))) (b 64 Vzy (b 65 Ji5 (l (o (q (a JsI jV6)) (o (q (a JoL xKA)) yOf)))))) (b 69 (b 67 yF5 (b 68 JZC (l (o (q (a JZy Jij)) (q (a yF6 JjL)))))) (b 70 (l (q (a jVr JiZ))) (b 71 (l (q (a (a (a (a (a (a yF7 jVa) jVF) Jga) jVe) JgC) jVH))) Ji1))))) (b 84 (b 78 (b 75 (b 73 JZB (b 74 (l (o (q (a yLZ (v 7))) (q (a (a JoL jVC) jVF)))) JjK)) (b 76 (l (o (q (a (a (a JiO Js9) jVg) jVu)) (q (a (a (a jVO Jrf) jVT) jVz)))) (b 77 (l (o (q (a jVg jVG)) (q (a Jo3 jVJ)))) (l (o (q (a (a (a jVA jVq) jVM) (v 7))) (q (a (a (a JhB jVK) jVo) jVF))))))) (b 81 (b 79 (l (o (q (a (a (a (a Js9 jVR) jVg) jVu) jVG)) (q (a (a (a (a (a jV2 Jrf) jVU) jVT) jVz) jVJ)))) (b 80 (l (o (q (a (a (a JkX jVz) jV5) Jgm)) (q (a (a (a jVD jVu) jV3) Jgb)))) (l (o (q (a (a (a (v 8) jVq) jVz) (v 7))) (q (a (a (a Jhr jVK) jVu) jVF)))))) (b 82 (l (o (q (a (a (a Jnh (v 7)) (v 8)) jVo)) (q (a (a (a JUV jVF) jVA) jVM)))) (b 83 JhY (l JZE))))) (b 90 (b 87 (b 85 (l (o (q (a Jls jVE)) (q (a jVL (v 5))))) (b 86 (l (o (q (a (a (a (a Jof jVZ) jVL) (v 5)) x8P)) (q (a (a (a (a (a jV2 Jrw) jVn) jVk) jVE) JfY)))) (l (o (q (a (a (a (a (a (a (a jV2 xcf) Jg9) jVz) Jg5) jVY) (m (-5) jVB)) yyR)) (q (a (a (a (a (a (a xKD Jge) jVu) Jg2) (v 4)) (m 5 jVB)) yyS)))))) (b 88 (l (o (q (a (a (a (a (a (a (a (v 8) Jhv) (v 9)) (v 6)) yOh) (m 7 jVG)) jVK) jVo)) (q (a (a (a (a (a (a (a Jhr Jhg) jVC) jVQ) JQy) yFa) jVq) jVM)))) (b 89 (l (o (q (a JnO jVK)) (q (a jVW jVq)))) (l (o (q (a (a (a (a (a (a yFb jVI) jVk) jVY) JgC) Jkj) Jke)) (q (a (a (a (a (a (a Jgu jVN) jVL) (v 4)) JgG) Jj5) JnN))))))) (b 93 (b 91 (l (o (q (a (a Jls jVg) jVu)) (q (a (a jVL jVT) jVz)))) (b 92 (l (o (q (a (a (a (a yWN jVL) jVo) Jof) (v 7))) (q (a (a (a (a (a JoL JfX) jVk) jVM) Jrw) jVF)))) (l (o (q (a (a (a (a (a jVx jVQ) Jck) Jof) jVL) (v 4))) (q (a (a (a (a (a Jp6 (v 6)) JfX) Jrw) jVk) jVY)))))) (b 95 (b 94 (l (o (q (a (a (a (a (a (a (a (a (a jVx jV1) jVu) jVM) jVF) jVE) (v 4)) Jsj) jVI) yyR)) (q (a (a (a (a (a (a (a (a (a Jp6 jVt) jVz) jVo) (v 7)) (v 5)) jVY) (m 7 jVB)) jVN) yyS)))) (l (o (q (a (a (a (a (a (a jVE jVI) jVo) jVF) (v 4)) Jsj) yyR)) (q (a (a (a (a (a (a JiU jVN) jVM) (v 7)) jVY) (m 7 jVB)) yyS))))) (b 96 (l (o (q (a (a (a (a (a (a jVS jVA) jVr) Jck) jVk) Jar) Jlf)) (q (a (a (a (a (a (a Jn5 (v 8)) jVc) JfX) jVL) JfS) JQz)))) JS6)))))))
private def aA:=tree85 d (fun i=>[JAX,JAY,JAZ,ao,ba,aI,aj,ab,aL,aD,ap,aM,aN,aJ,aq,aF,aG,be,bf,aO,ak,al,bj,bl].getD i JAX) (fun i=>[(uM),(uBx),(uOO),(uHt),((fun t=>jU (t%268435456) (t >>> 28))),(uEz),(uFc),(uN3),(uDN),(uBO),(uW),(uAk),(uFV),(uHM),(uIo),(uMH),(uGI),(uAe),(uSL),(uHp),(uGu),(uA3),(uAj),(uFY),(uN0),(uAd),(uAx),(uSl),(uIm),(uF3),(uEg),(uHF),(uCX),(uBp),(uZx),(uMQ),(uKw),(uSj),(uCz),(uES),(uEL),(uCD),(uR),(uSC),(uB0),(uFW),(uDs),(uJ6),(uJb),(uBh),(uQS),(uUr),(uAZ),(uAw),(uSP),(uBX),(uHr),(s 4 9 14),(uHR),(uCF)].getD i (uM)) (uM) 7 5 6
private theorem aW {c:Context} (h:known c (follow u75.get 56 false)):False:=
 Gap74.udp (d 68 (d 25 (aA (n75 ["$*YSg'r1%9d5l?520LvP","){:sk~MY?@#J?.P?>192","Jg`0h{)67I=*1Am5zH[c","zUn0}^eEW?=D6CLs(1\\P","]12tt6oBz3^6c,tz)#R}","#gtY9\\FaR.|^Jl0bs&~T","\\sr]4J\\loA5;SO[i_Xu]","(SOv+\\C`4&oyyk_Vt?0n","?'A'Ag6_a`qI(YxmC*sE","R<^*Z>yG)7~>m;r1:9rk","d%NZ^@[\\s9)<P_MpX2/z","(/o$ZB_J^0egMlcIU6t[","}}kjXfdbtwOb>|i#g}C_","]Kdk3:'KpGCP?plQCLbZ","[}u4/op5fEgq(9I1H6jM","PDP|DEY'AV_ayV{ox)sC","Tfu;w7@_G?]cCGI~\\loK","#{XVF*:|t[%XsbS6m>hn","vF<jAjT9/Y8U/Rae:`MQ","P}_X/M187OD"])) (d 73 (d 85 (uW 0x8e41404445474620204d59) (d 23 (d 74 JAZ (d 77 (aA (n75 ["2%}jD{O'KTZ2=\\=5R;74","uO6$M2j~.WNt[UaB$Dr%","s)Ho3aC5.')lzoKOeflm","8Bx6l{A_,H5/dU[7W;8V","1$k'IOlrSbv2hn(kA>=x","7l&(cP'BGdE_aEx9G5_i","}02.Wyb'WQRDxFj8u?*r","uzfF,jpdPZXwn7V80_Mk","T$<H91'3:*>6xGg(z|i~","rdHOE^}?l_%XCjp^<3CX","dph=.rN,{Q|j:uThFw)^","3legl,B~ym.TZa;`w5dW",".edd4B[2[.9~X?q]eU?L","Cj;i_cGFP}@j'W[dt|nm","T0A^8kxoMXV`o[^2IvRR","}w?*mO4P/dmZ=;/^=R2w","j0@G;OtlOXO_vvVoTmID","Lv<*r/?'TXOtY}G97,V$","RkcL=v?A:2QT%lX&y33Y","Stk84w96>]?V#e}UjH&w","p]II<ZKt0}uweQE&(4^P","kge@a8A>Wma}L_Tck1>i","[G0q#fYF4RLK'f}|TiqM","Rc\\F&*O?_E(UqV8#+a)Z","+f`6kS)+@c1/dYu@N|qQ","B78dO;h>H.[/Tm~W8)r1","]4<1R=kj'H}n./6i"])) (aA (n75 ["0~,co)>i~XP&b[Y5j<1E","K&2H,r<XroG,2cAzkRT#",":ia_k}~fO.M)mHKTgATC",">LN8ETJm0yjbMhR%g=7O","?dsFs+FFYsqZjG3$PR|v","%cI=qa~CaRy3ck>>x?#0","Mtpi\\`.h=XZ#qREhqYrT","cz\\&ef:0'oU%cdHeeMlB","W=yS*>iuZ)6n?+]C,llV","yrwQLDnb4R'*abjV#+qd","8~}'{f;+~<Q|W)\\6M+VR","7r(L]\\CmmXb+mb(O&dQ@","{U11/K<xv$RV6/Wl8fSz","ZU#*)QE~eDRf,@iRg8]E","Q4H*>A)defAkk&9alN_9","A,b+`QI@Ib+hSf2X$,yZ","&o#IZu,,|Ch2vdAmd@%2","(&./ZrQ053$%D[eDsr_5","YXid#.uUZ`(ejrxdF|aQ","5_y.MsAp5`FB:$Wdp_BM","%"])))) ak)) al)) (d 72 JAY (d 74 JAZ (d 4 (aA (n75 ["4,P)WYPH{*f?o&J^qaY>","W&g65o~4$)@a2G~p^p_,","~8rUl2u6@F&^9IqD?,@I",")pk]WGr/zyxSnQf:Vohb","A7e=BT^u;#ng#Y+o/toF","wxUit7jvT4?>G'NK>k?g",">NRQyJut(r1vp{S~=WN(","JFR&(yvj`&_<5;mu]hwB","eFT3<d;;)eM|hp{7Qy2C",",i)q7IVaBQmLpw:;r3:A","_I_]uc_#M_J&yU5zl;~7","L{(vIr[2{gJA;ISpEntf","7a`*6TOoW>Lyu:q261@h","wiM?cIejg`&L|kU|nQxV","ANWDyy<aBXr){6{qR[lb","+_$Je]RG=dU@i4ZZ^Vr8","&]<jab}=29qtI(3?ZKtI","e\\B5Uz:nc[_5,pI2gpxT","%tS|#F?h6O*'@81t~7Tr","r5XU@,00g1_A[T~y;'*G","v^Flu3X+S|3EuE3j@Su5","QW8^yHrGTR&kVAScm4o$","eLdU\\txy=3;cBER>)>bL","Tg55y%X}YDxn.BMNyVrM",";\\TWM,D#>rx;E2^JH5|w","=JSZA@:0%EnHX.|uuUQA","I]B'b).D^Lumky~bvBp'","%sA/gm*UYf+5]yL|c=\\a","mlDYz{X_&/a^\\9i3<O|#",";a&3o_FEW%12mFC$&/1?","I;w9E6M^2x5X3~H/VA:5","w^7:HNfPL`LQeJU_HP.B","ZSw[jpAu8x<UBgKaEGZH","[wi{gn{XvrPj,zcT,$j_","m%oEFl7[Xd+jX|.'CkE%","eNq&/<51E9l#gb~1CsP\\","|Vge2'(TXGA_zKHDvd&:",">#sXemmo>iDgo*<'y~kK","J,9#zI,VZe:QG?nE0^~I","R;f'Eu;w<L`b5nC2sapZ","xe3z_3O@)hj\\5o.2o,XU","E^y+~,3rqYbb~a^93anB","\\)k#?lMZw;BLONVk<64r","e\\'(2a{|"])) (aA (n75 ["$W7_LRzg%z\\oY$Na+;^8","TP%|I3r@Gq5cxGo2p0W6","SZx;&`Jy&_M?M^dG?g/c","l@<Rxsf/JOC<,.RLe^?L","#C]EamI1lHHzb>&d5;?:","&]x6O?lgx37lRB`+]g2*","0{f)c|dE5<7^4oq>2@.g","zb2VAOol?Ry\\1Q;pEAN+","Py<:qMBVi)W9GE~i4bEG","gV#1)(JavcKA/>Q%SBw?","l+VS%rcvOW6En$Ufooza","IG7.,4@Y7gmb]XO5_#3x","[B}g>[+Uu]&|g4GG~L:b","N'\\PQiUo`%'_+e:[lfO/","$jVU)XGiY0ThdEvuv,m@","0NTW#Psva.f5zRPLf?vs","~5S{Iwz'79F@mJv5{'ms","ZI,q*pa6Q+Op0TVjxpz{","k#sX4<oci[2TD}L.K1mU","7wZO1v_KHlj0tT&>NrV@",")&?^TU}`W@sWjcihFe$:","}B}6)d\\X*rg=JG#YjO,Y","OwujEDZ|FooV#FB8L*Vf","pr8('X=0}n23nV*spY5|","W0;<La:n)+1*aZF]HWi#","~:#?~t/E+68j.Y`LXC_M","FB_F[h^NK}d%4A#D9X#\\","G\\l4Q0=$7xPt?F{m0ZT+","{9]k}zFL5U2U%`bhoOiN",")NHr,G,])c.Uw.T?nOdH","&jOd&+YH8hmB.EBY(_2\\","Wzy'?Xo6sGb[5T'XgQs(","J|^Xz]Ow8jh}<l~*G%*_","cQ{eLn+EEtGNZ+OA6Ik{","_w9i<eCM\\t;Mh~Z&=&\\3","y[fY8YAl&tay:`[yK\\Ok","[&PyYC8|qB8quH\\P|QM\\","&8xv4A<GoDLT3u~*w,2O","($TR[zf)z/PpmsnY;z9|","QFRX[FY$bWpR/'2|J0_:","j|\\D#)Z/2a0MHDx/rXL<","[nw6t$k{DQ[\\*mY>9.Z'",":@s|r(0>N;:q`Q>W`CdY","nyLS:It_RQ}?Al8GxTqV","vzJcKh|g7ozAJMcIA=E,","],)R@tI)f1peFaR'lF{p","r%@P$b{|)R`;;f=Q{fNr","/OLs6WE{cY:k+M{uFa`I","AFx0gz]Jr=#P>%fkAR~"])))))) h (by decide +kernel)
private theorem aX {c:Context} (h:known c (follow (follow (follow u75.get 56 true) 22 false) 74 false)):False:=
 Gap74.udp JAZ h (by decide +kernel)
private theorem aY {c:Context} (h:known c (follow (follow (follow (follow u75.get 56 true) 22 false) 74 true) 72 false)):False:=
 Gap74.udp JAY h (by decide +kernel)
private def am:=tree85 d (fun i=>[ab,bm,bo,ap,bq,aP,aj,aQ,aD,bt,ao,aR,aF,aG,aS,JAX,av,aw,aJ,bu,aT,aU,al].getD i ab) (fun i=>[(uEz),(uFV),(uAa),(uJc),(uBJ),(uA3),(uAe),(uAc),(uS),(uBi),(uDN),(uKp),(uFc),((fun t=>jU (t%268435456) (t >>> 28))),(uNE),(uAv),(uHw),(uAX),(uWE),(uEb),(uFb),(uCV),(uAP),(uF),(uH0),(uCY),(uDA),(uLJ),(uMl),(uCm),(uAL),(uAD),(uD0),(uG0),(uJ),(uIo),(uGJ),(uBX),(uT3),(uYd),(uUn),(uK3),(uOK),(uAU),(uCH),(uEO),(uHT),(uDT),(uAS),(uGG),(uCD),(uBA),(uSh),(uKq),(uKD),(uUs),(uCW),(uVM),(uA8),(uA4),(uSO),(uBo),(uar),(uCR),(uLR),(uQF),(uCz),(uBL),(uJi),(uDR),(uAJ),(uH4),(uFa),(uKE),(uCF)].getD i (uEz)) (uEz) 7 5 7
private theorem aZ {c:Context} (h:known c (follow (follow (follow (follow (follow u75.get 56 true) 22 false) 74 true) 72 true) 68 false)):False:=
 Gap74.udp (d 73 (d 57 (am (n75 ["5d&C+9.@,#nvMJ_FTV\\1","~2ck+/>R0nEi6U+`17RS","+@Tfx)zpBIJIqT1eh*n%","u'*;,^KfE'/?q+C}z|P#","~OXd[(y^VCvDse)fh4oH","BAH_){pJ}EkmkjLTo~K0","T6vFuw706kLBv\\Js'\\Jj","m\\]rq{opz5CX1&23`)F5","%QMl:KM\\4z]T$n)Zw(HJ","+da{EYA.01%AkFFKqX#i","%>F*?m,dqB=Z+focM^y'","d=#VGr$F6B^nEzWhQ5%r","BwX&.u<a=6d&/Q}$4X5e","(>BR*`ylvJf,6J6X;_Fp","{@WNUwkfk3tU=<hMQcRD","+(Dd4Q|mZ=agBuFM{g[K","2@4m7OT.AFX6Pas4cPW~","]#Vaf$24RXx{Zm>JbDI^","+V7,A\\DMhb1whOVxqp22","No8wE0ek`xO{vu*y*pBB","5U_e)Qb(o$y26ym}+>pU","##kTQOk,6pYH*aS"])) (d 77 (d 12 (am (n75 [",}AXe&7|&:s^0\\E(bT;<","O0j9ZMmwX1150=bW_)$4","0em<],*H0HrMlc^.U&8O","*py>Y+hEjN%E=tzT:Go.","F(?mM1L&3B(RyxT\\^g`O","\\1soneO&K))E4+|]X$CH","0<:E|`9g59`UJL|?yr6F","uRa,Wmb*AA+8:W}Z||=M","T`\\_qsGb}<}ocbg))~;8","4KzQ0jn?>V:f*r;:XZpi","K`@to,h|'HoYcR&B*r0R","1Ju=/n<JvPW\\:QP$g6.}","NBv$836dbq^+iD|Bp|5M","y'S,<.'^D3C%xV%`A[1>","x&s~1*rk0vA?ow1;fBpn","xI/l#9iu1LQG9}7wyVHl","f*W&`hW~{`V'D*q>Ys,`","i#7q~%IR|)gri_N~/[cH","s[/nJ:]H^S.f&vQ(t|$R","TZ%T\\~Vl,~'fic?:DMy~","iBEY6_g$Qelei5ubA4)*","w@?8pZ:w,|+iODgfvJ'U","&UU()^H3p0/HDlflID&f","UM@S^;{*&fsbruxKRB6v","GPI7[M:pmCm#EssAUOok","~5x|LAgL},UUPk(7eLte","?<U{R7n.bolz9od>Ej'J","\\2UtO^3M1Oue<U6^S]2i","HBn6>I<HfKcEgRrdIW2A","lP8PY3K&i}U0z7jD571T","xc.dv0/CQLf;D^u(Uo^d","W&ZRG(*.{V$\\SD|x|;Up","(=D"])) (am (n75 ["%G8VbJNh~O(^q{v=NEA}","_8MG?<anG8Z,Zm?JCS@<",">nR%3W.ige}5uFEJ~=8Y","Cyn1eP*5X{^D`NFCb=c3","&YF7}Fc+a/[p:9MfOX.*","lH,]2Zp_IcQ`&LDN1g+[","pW,n4`RjqZs:,Cm(AZi%","xYN%JGZmNsIt4;%Q65`j","a6#&z=;?;h*g4X?M,ZEC","ryHbLC<BfxYYNL7.AYLs","JxgOP|cQR[`KlH}j_0k:",",~NE0x4P}?.f6JpfQzs&","+5T2o$N&|6t2l:a{pG>$","TNT+o0=1tFx.Af9($x2.","%QP;Q=VA(7r+t+*=AX=V",")5HzIGI.x42nnjo^hwH1","8&jZNf~F`R8vqqSNdxx2","(F6\\(`8m9MPJxi\\dP=~G","9hy1)s\\V_T>j{IvQa[Z<","4+irlEu12ZgTXwY(Wp.m","+h6@dOxb(P~Y9<MIC;br","ZNW^Pf{6a:'g<Tk^~#`i","T<&V3IK|iIX$AL|QkOk{","LZhO'M_,2Q;$w:<$CIKS","UZ[JqWX>1r8d$SG%=$.~","W7`_B17|h.y&fIV#HjGG","1[<zq^<wq4g:<P1i?78%","q%iUP*KulL}2*3C/4yt}","\\7$c=G@BZ?n50GP&_Oq\\","=<ry$;c}k:llpvD:z|mf","\\Xv>cdyv%X_LS02&uHv4","7ik@;g|{UT^&Gyzc*~03",",fu$%]$_WH&JbT?CIf2n","GL7d4BKc|p^#eheb3Rw;","j.7#qX=@qm+:nY]OT=lE","|_6i#\\}{S)HL9s[u}LIw","pYApe.'*%HJf6eUH\\&pW","}MTD?l2vP||>'f5y3pzG","z3[ZU(6s.#we?:0r4'_h","tML/ayq/X8f9Ac+/HfeK","f=ZJgia84eG+p,W:On$w","Kz_V#;Ot4=nYko|yML1,","PkSJAY?CgE\\ojJa\\;2NP","K@pujNCn0Y~_1#V&<Jo5","|=@2n5vb#W0>6S0/v4a&","b6d7RmaWJeZx({7{Lyr2","cd1?^ZhQmMf.51fAY?*X","r2u<4M\\YHOMN^`FmD':t","vAsV1LyksXy%fUSs`v0t","B^Czn\\c>Ze8sYfk.\\c&{","Rdg(a^N^a'(xTvOVJt[v","'kug7&fb+`,i(J8(e{C>","ELVqyN:T'w)g=aKDDan~","vnDFxoL(NHTUN9#4kal2","$AG=z;..`kn=b){vWUGY","w#.N|7qwJ;&3fjYYeY#b","At3l|i>5hXQi{P,}#W3V","E|B{ppGdX?e|5U9lEv<+","kpai=SxunG\\)#s^oIhPE","Ch0y|wXkVS:agJ7)Ua4G","nQ|r82G$0B,#A+e$r?8`","B,jm9db:q]fvSs)4gd$j","44bw$~XFsPf3E|k"]))) (am (n75 ["$**J6ceIj4aYj=w6Ee/n","1aczHK=C?chyL?DnOK,I","kU&[Trv&ar'*L}e~w*fI","uGUj8bJ744lj=J\\w}T#2","TbYeFB(6wJtM5V^}f493","wEqYX]o&,hpQ0LO)`o1G","h+Yf]MI4:R0.05h4j2b~","/35:\\e]R&Xr*Ty5jDv/*","ADG&&U^?Fk9Azt?:nNek",">vp|01}9a]9yf|c74@(r","k+b`qS{V+=aK#Bd$y})M","<j?Xdmo((cP_yWWtDA9p","uol[Z;#&Gqj&^KXPk:f}","G53{:3a(mK9d;wrGZ6_R","rSE22%uwP_WTbOZ#cMoT","+7;8+8*&ik)3UljLU`I?","(Td4zZ26P3C\\,Z3JACiK","i2wo)Up]xR1+[trpi9oV","F.l\\G{d6c{1zDBPJ}B:J","U?)#PY(QD@(Kb$I&np{B","asMyY^s,](g:@}ee5~ff","A=F`4_PQ_}8XrpKs{yos","47b]de9WTtpcYE1ez;;l","ho:f8gOO#m6`%GeporEu","HUE~)a<<{__[Be_tYl~_","+KNd=>:?yNVke|64A@Xa","&y_g}8M%]S\\TSw,6K{AE","J+TF[&/6sprMRv1wPU$'","Mh'Ez^@,pds1cB'[rQ}u","9t@y(b=T}WybbGX>M*&T","uFFM>:+O{+ZE>SS+5"])))) (d 25 (d 75 aj (d 71 JAX (d 76 (am (n75 [",~0[^D*yMSRH@B`,&G+l","Knx\\S^0^[@1Y|@FIU4eG","}5P7X.?4w2[%B7wFVF:4",">#6=\\+_eWq+X~<jwy9~v","xE>r4iUn.U=/D4WQBW,h","}W'(1wmU<x)XqNGzHihf","%u})DJo<s#wOsDVlkz.g","YOhiB~_i#_Exc~XC#MR_","rNq&=r$B~NVVQ]d]o,pt","a)PvNxz0P:)coKK0smXK","j'1[KV4Y<{0NTt~Ltfw2","ZP}8'm&0`+;lmBuu1JnA",":>'E_VUiKJ.$50qYt7[6",">Nq^pSsF:k(MlQZJf/|H","w2zt/iTGj+Z_uYm;NoNW","H5umrNe|]T6V11(#VyYl","O>IoSNa9BQ_+fs@I0{SP",":qJQ4{@a3Z\\S~H/BC_]A","L:`in{:wZhB0C~b|bTBr","Q0BL;[A'm=RbD"])) (d 57 (am (n75 ["%?%FD3oSKoAO}@&VvP)3","wa+o_OSh6:,`^k8b'vvk","`}9p,J>M.W]]Js^1~0{%","D(yaG$\\Q5.|N(D(1kN/&","k#~m|32>i&j=fY.'kK=0","J=lf3gzI}]QDmU&UD=vB",".f<`IKw;Wy32#K@&{$Eq","T9{M_oZSV[lt]Wbg'Dkr",":;##b^R&3J,\\M]V8RTNK","bTA5{2dKb5*T|2pKI<L)","&#n0c]fGO/M=(D<zPS.;","azON\\+&K'0CBS&HKnxXe","7g2JdjvDef[yHFu2)l=r","sJ>:0Sm~=:X70gI/\\GU$","T0*l@B<;n:Zy,Iem73^V","_6CY'<q`S5{>MBV.CH*#","x9^ohe`&39X)q6y>AIS@","i]z@@C&J_KQBdtokT1f%","f*#"])) (am (n75 ["*Zla7Pe3=pnxz7QEViA7","J+)ZN\\2.{{1K:b#{X{Vw","wN:6()cO@=9FvWr}n+wh","FFMrFEo:GD(?grDgVh\\C","tnT.@>Gp?zb'vC'/+jX`","QQ,c<kc\\cs^[4&CEihb8","ChqgD[1j&f.O1$Tcjxr[","YT<f\\Mw'\\JYM`QQS'XRh","B6e6~>P\\8kHIx`A4&`0c","(*GJ_sd}{quE:[^fB,j~",",{LE:QU,9R<'\\0dEeZ'9","%Qmb,`TC>,X5'u'~0:2p","^Ily2i\\0:hF`[$F_e?0N","y}tOX]KU%K}31AM[9D__","e;{t@H#`s>BDjmNVRv]3","MOg*82gFXX'(ZkKZ]vr,",":55vpGGe]y#LX`t&%~j&","tchgOq||>p>>~e3OpJ>q","Mfs4dA8T#tn=aC2dFmA4","o(lG1Y||Ql8fV3?lfUc&","Fm2'(UZ}9Gkg,dY<dDX'","0XREi9|`P|:T{_[*T1c>","69qjTmi),Bwcs$jU_*v0","CXlm{DF1iX?iJ>8'CrwL","]>'\\1?1$w*wVV55uzU'v","zpy`_&hrmT)(qGG61==u","vc(_`U><\\NLV1h:e`\\XL",";))4jX*A2@F{u)gS*~V,","{$B8t|t+_Yy$sDXF<bSg","a32&rj$f_7yE;`y,{480","ovml.7e^qctVm]>H;OHW","6=q:+Ig~?*ui[:QbUq.*","m^UO6Jzxm\\GzDJ^VhY8|","c.]5YWt5=G2o.;4/*O*O","J\\CY)L1.6{/%wK'_9L~=","V4?\\~CxV%V/QD{B1^Vj_","%67Y+'m%DY07w8TmV{$+","*Dr<E0HEa_Pc:$75[w4#","ixRgQw1r\\ryU>W<kSS{^","e<ll~`jY<<44w:;S~CA}","$TXOa7/=1sb_cgExl|kE","S(3alk557<XlstvPj)x.","B+j;x.3|'`j8#QH>nkHq","FWg4;:^(MoF~O,W}z[c2","abQ%Ccd'e.%W|K4A\\;S>","y+GM#4J\\<ot@'IqTz8A>","pE=v4q[9lK;,cb')\\u+4","m}mb|^7=Gv^k?Lkv~8,N","pj\\jr3W%%>?KD585a1e0",",llzo+A3I+/#dA=%.MNO",">vHC]`92`oU[]*[yL$0G","gE_$J#Iw{&U7?2ZCAVK&","q%*pmrajKqo:r(C9&sfU","'zG:Qqs+6W7hUROL[,f@","#VLV}KcfSZ"])))))) al)) h (by decide +kernel)
private def a9:=tree85 d (fun i=>[ak,JAX,ab,ao,bx,aw,av,ap,aF,aG,bA,JBA,aR,JBB,aJ,JBC,aj,aD,JBD,JBE,JBF,aO,aq,JBG,al].getD i ak) (fun i=>[(uKw),(uSR),(uEz),(uFV),(uAd),(uQP),(uAJ),(uZQ),(uFi),(uGH),(uS),(uAP),(uVR),(uAS),(uKv),(uCW),(uUZ),((fun t=>jU (t%268435456) (t >>> 28))),(uRK),(s 6 7 4),(uMq),(uDq),(uH2),(uJv),(s 4 8 23),(uL),(uOD),(uDQ),(s 3 12 29),(uTV),(s 4 13 24),(s 3 9 32),(uAD),(uC5),(uau),(uMl),(uTy),(uVv),(s 4 12 20),(s 3 13 29),(uIq),(uH1),(uCC),(uT3),(uSM),(uDt),(uWJ),(uR),(uBq),(uC9),(uBr),(uAB),(uAt),(uES),(uHg),(uCX),(uC8),(uN6),(uZx),(uBA),(uGp),(uBQ),(uOX),(uIC),(uDr),(uEx),(uCy),(uBp),(uBj),(uIv),(uE),(uAv),(uJc),(uE5),(uLR),(uBL),(uCd),(uA9),(uHU),(uMa),(uJ),(uF7),(uHw),(uH6),(uCk),(uEY),(uHu),(uLP),(uJn),(uZw),(uU5),(uBo),(s 5 6 8),(uAC),(uFZ),(uCm),(uID),(uZz),(uD0),(uAL),(uG0),(uCz),(uS1),(uN0),(uFI)].getD i (uKw)) (uKw) 7 5 7
private theorem a_ {c:Context} (h:known c (follow (follow (follow (follow (follow u75.get 56 true) 22 false) 74 true) 72 true) 68 true)):False:=
 Gap74.udp (d 25 (a9 (n75 ["$is0;oJ9UU=l]mvXj[Oc","6TVaNTa+xdAR;m;/W9,2","d8a,EP{z3k5jz\\z^8Ps@","ZROPUQS\\RHQ2mrhz`F3z","Z@(1j%xf6E5|idK5/d;$","GJ0uB2sF+Is3nB0zqd0{","mZo?V/h6y3^K*lJ6SPY?","g0zh{fTLDn*}$|>m,y/Z","GKf>P^'9$CHBQ\\y#S+wm","[CLaSg7l|qm%1U^E[$[F","K}SAKRDhh]`FH$RN(Yjb","l#MjM{#5dgIPd~;D_vFK","b]S'\\vA9*%Z9_ZH/kE24","(\\'$XC0QTeB?SVVLt12*","dnp52%*E>3jtmXGpDLd'","9u4)]$FEfDFB6>^]Qyv)",".JVSsRUcD}{H{8;L~#=J","SbN(7pOBhw{WQ:$(x%WZ","?6A/zV>b_}PdBam|,%FF","?|A]hN$9oCAVb'H3w,D?","%ckao=$o__tvXq:1Kwdg",")pf@`]W;k^{29(U3S$E}","G\\t7t7CwM$8qe($}J(tB","kG\\{JD'\\#nJ<(~^)jw)k",".s]6EW~=<[}KLtu|wnJv","Bm0`7JH4ZB&WtJk?q\\/Z","Tc%ks([JX^6F^ZfEK}B+","v),]1>R4[H))Bw?n*5`O","Hp,Gz$+g`:/L.v|+Sbp6","/*SEfDkPz(M7>&Ng;ZU2","~7S`_r/HiEyht>4E@pbw","r.@#\\~W)eKM5m'L\\?$ou","CF@@Op05d@Yd3*XA;A56","F*.u*EF|Lk*aR&,9\\1#Z","=3fF:/vK[*Vmd?A6*=7y","PR9'9s`*Nt?uDMSV'Rkx","nr`'),y7\\mgX:uP'3PX#","@:\\2^HTrz>_z)G9J_irb","'ZzrhabaUZ'qcwnk(j|W","7*v}#JW?OZPCU0z'YjCE","iN2_S_,)}P8gAREx*~PS",">h+8O}q]d0pDQf:~Q@Y|","19*@<WQTMMpb5^c^Ju~]","eGK"])) (d 24 (d 23 ap ak) (d 23 (d 73 (d 90 av (d 80 (d 84 (d 94 (a9 (n75 [")LacJM`5r0FwSZR3YwU0","8x{~7nLLKU;{\\\\]cig4I","G.QMD<?>qKLlc*w6E&Xz","\\ubj'w{B^o*ODC9L{sXk","F0$DG2JYPDjaA?nfXmQw","a6?r]Lqu[cUC#;+y8;x]","y$Mc6@%|EJ$$Jb]8~KYw","Q[TE8EC32@/i#;.D+.xZ","8.czQE{oZ?a|CH'4J{iE","qCFjtWK485dNtZRLT}CM","b|iSpy@Fg%1?2g8jd+w0","q\\lCrC%k\\eVEAC`U`LZp","L@^DDF#WM1E#J7Liq6_:","F)KlH.*QT2IBcFZUzAY|","ffVj^;c1X3c_=)qv(x*l","D_*F:RkEn:UW=F3<)nx]","56@?JYA^5)5m]b}`G*0>","t|+MR\\dT9qLp?hfOV.B?","|YT>&Ka)U?V(\\RQlh\\nV","mg+dYj?MYO4l<FnlSib]","sg85~Y>oZnYB,cv2f"])) (d 15 ao (d 95 (a9 (n75 ["2$/?NBH=oNO69Q#53`B",">=iU]5QVH'YMy0M6g#G","hLAS&7tu|oTjSud`27^","XX|o%'hS)ivJ5gmM+~7","Vm;N9cU|x4^wF3']9zc","aB#ekp8C71s[XH>0l"])) (d 87 (a9 (n75 ["wPfjOv[BdZt7t%v8sK1{","bXqvjem[O)`@J94?v3s7","7ZW];1XQSD/0#\\,6%hov","(.eu%Zo]v0DXj)0Y|7So","KtBCbh`D+6Y)~La*&xB'","BZo,Or'ShlU_r4[^LJ>E","@UZ6]I7\\8,6NsB+Im{B:","n,fie<z7T|DLyE[EYl:b","=]y<:=1N/shI}qLq8EFk","F44v^?iFS[=Go?i}{r8%","yk#|GG{S89nHs',\\JIyN","XT)]o{$bXrqB,vTUIAEO","z8Gotv{m7m5Tfj_D:[0M","X)o#x5/*8rHUoC{zN9xp","c/qV%2x{*90o@Qne;Df0",",eIp0nd9tQ@rMx9y:qh@","hQ:n>RY?;?H^`><k>9<Y","xkNqsKII*3$>'+7Lkk1v","lGA7#J`w7uf;b4;DOf|D","(fcm=Q;5]Gd'^2\\Rm%l^","RDCDO]SI&\\+F+VyB70(e","\\|Ws\\UW(p9W^C6.<',zY","<8dixySQk45L}SjTTemz","e5JqLycURhWMs`w~:XZ4","^e}{U).v5]wBc9){tAYZ",".{EzK$d*31G*Q>o_ySfg","i?JCGwWHe>@jNl%d8rUk","X]\\7F]DJ/&7sz0vYy6xP","=bK~>MG%z1($o+&0s8zW","VuCP.zu@+xA:O1u4Di8m","u^IjkLvDi[\\;W#)H^mk{","%OvM{Rs]79R9*@CA;R_@","Uwm$xNbU={{GF.hM92V9","e1Z/E[}pJ8[~*N%:fZ<u","Xw'cPv{=j)qVYZ..y9p4",",^$N#0'/Nj:'hHzab#W,","bnUD]HZ~_2LGfSUh\\jiK","h$n\\q[&Q=o;/<J;dgMxs","82avirf~S:Aof=ku$&;|","Ro4|w^h>FKvpV8(UlQr3","VxGiM9BIbUI5\\OQWU?L)","+\\Gn6Z;=0Dn=}46tSt&^","7V;'YoC4(PM]ABd|A3^c","=,lARLvt2+`DL{hZ4YYy","yuVpfDa/KI//i&Ce6e^n","V>zg[h~PHaf{0N\\n}0y$","|X#aunr=p=iHoAjtPbDo","ciH)qUd>8/;5>qrWzsJu","h/:6^8s(K$N`RKkWXB}]","q}4voXqnc&#|0MBY>%g<",";pdUf8`nk<6)q(VJw1|1","y&Oeoi{@2oeyS<.@l\\G*","6&I$ZZii'*#`^ixvlJ7Z","6JIG5prua{T/~jFh#<H,","&2Uz$9[8^bEg=pDLbc1N","e7NRgJ+[f_c7cQ,@{GQI","JlSD,J%Tv4Mb|fGvc=Ez","B2Dvgs:Xax/q;L/i.o1X","5>TdA'''|{H&d<.nk@c]","f;wJPLkYT[zr_U$,J'rU","9O>WCP,<'i&lbZWSG'7y","@=+;5mul?:Udh1mNA2[U",",w46R?pyFPNQ=)UjYNB5","Yd4S?T1Gy>J]?/M1i{Lu","~:2nZ9hF0&36uLuauCFK","*bt&&VXv[>\\VGl_"])) (a9 (n75 [")rL^nRfayqy>D6?+I1[s","aP@.Gj~LNV`Z_9'GXWK3","X)'/Z.A;1Z7hRjf*[p(n","KswA$HB{aE0BlJdFLoqA","xPe<hH'*'o7acR9`51*i","5GXKYiB`a)%|NoT6%|R1","`lXH<wZG,q60a@LCeVz4","b/VKsUg2p$W,IxBTdY7r","8p+p9Fa'H}i4ATne#0Zx","NT}n[Y<~nLi].&7ikN/[","m(f:#np,Uv}I@3Wb[mZJ","NCA=QY5x|s;r\\T}o)<jd","\\{>(kThTD08V+>T&=rPS","7L.#x}%K2)$tn}<7Mfnz","7T7|?f_UN?Ihv01o|pzy","ij,z]j(*|f'hsPSh,Y%;","B3ED4~i>2Dg,mwZQ;/y?",")BJ+VX%8izv9@j1'J<O:","9ge[#WUEX%;*TQxbhfn/","11w9=>wdKx=8z|`\\IXc'","8<^^LL~lntyR@h,;ZRN|","5P):w$dych_Iwm(dD_J&","&'FJdsJ*3g$y,([NV:=h","wB<W0IKdi\\B)wt$`%2X&","s[D<>L`',YafP8&atGP4","4mL23:d.{rZK7PESeWqc","e:N\\9yc`\\GH#pPyb(k~\\","?NcDk3~(9=(;0GX[|y2L","i,TG,[$N^>QZGNr"])))))) (a9 (n75 ["@I?pnqqaC_5P\\z?kgbqh","51hZetlWcpxeqTH&1L%U","cF%%0/iXA;gLFA>/B1q(","ri6NxZEfk(id|Iz;36'2","$iLkVkQ+oXo_qg5$Zd[y","Qrbk;UP6Lm*+4U(R((`q","Q8bONQIf/{wv|r,I"]))) (d 57 (a9 (n75 ["%x^o(j'SCdSZ2{AO0i(9","2s@q1,\\Ub4E_$DNgM0PL","s^?TyP}kyN$}cFX7NkJ]",";NcIa,hw{LaeHO8{A=Wt","sO>j;cWSEzZobA%YDTtG","xTy$(q*CU~@O,Fd?OZ4,","}?.h/)<BKlA,g:F&zGt8","Vn&}5H2G%PCPPA><AQo$",".rp_nWg6n8prR,/OP,Xq","+)IkF+(F4u`eb2t('\\{b","Oc(FB<Vnxi*L.{2P2u+V","P/T@Ur7Yh:#NT`+^i5/E","#YzzmD#$'t.9=,fLP5Nt","czsk<TQwe\\O%X{g],UR`","Jz)m38*U'W$Q=Ue^6_X#","#,1`p9.W|P*D'f&9q~s\\","aGXK.1X*+/E7D4JxpwX5","r=GD?/z#ygm^3G='h#r{",">p*6<qPu,MR?U</~,swu","?yVk#T\\_g50^BW@rX6Sd","eRn+JO9RByoBk\\E*8uS)","|neX_L;ztssp'y2lWY;B","5~s+FmSY&Tn$_Nt{FAz;","6)e<%$k59px$Ou4@i*tl","bo#e~vncpS,#V<2Xlsbn","3G'jkD:*P#oDr>yBNUIw",";u4&hBiM;Zz,q*iWU(Od",")tOo+IV<Fn}@bM+}=yE:","1nf@k+GEw#>(31eoJH8\\","oASU6?</^ACT_LDs8~O'","z=pU;)0e)L19bTywBPU|","+G6DsSxc"])) (d 12 (d 75 aj (d 77 (d 81 (a9 (n75 ["M?lEsoaR0t4mDP0RpuY9",";AU_5~\\4DQ(P[~qGBHRt","da%#PVQ<e?i%M*\\XT\\24","6Ij,PT%'XJuWcrD_ai61","%L.?$k,ACJ_*;#`ZBD;}","T,ZUw8BF%:j25{w|;egm","*~7HY`*_><Y4|Cwzzv@E","mYeU(Fw~iX7\\'cW5hjLY","z1C3|CBx56N?WB>:/;U(","%kLWV]J36VHu<n5ou7T&","DYDg|JnF2V(Z\\dbjFDR{",":d5Y[>>TeAg)Gqs|ylnR","eY5PEf*vd<kl8Pf[=LBj","zJsiXT(bou,pW/J@kmw6","YG]>Io1+O+tS&$U*&ICw","$PVb/oz`pP|Da%)[Rv0M","lj;@e@V/^Jp0<^OtWT#x","_6`,(`3'aL42Qku1Ki'9","l{pF/7#wQx?6:932`wD)","98Vg{Z]|<5^@eRbFnjlr","C&uYz~9\\QtKRT5BPnDU&",",efh%Q5Us,*6=i\\/o1|D",")`A&vpV3GATpHNV/"])) (a9 (n75 ["(EVPb[7Fp)<}L'&r)(dO","[CQXUZ[MtBG/+:+?^~e]","+2V,EKQC1OBGn?h95V\\{","jx@r6rJNQk8LQXP*2ofn",";N45ZUa'<5fm<_[yJJ'=","L5a1|MSa/BoS7pKbs(>0","{<P<84r/u%k*ngg;u_+z","Hbb:UxsFuBYw}F;){3[]",">5X64~d[Q0O5Orfu[E0e","qx@56KGYe|+&EK5?^Wp$","J1.MFF>0^C]pN2]a|_z#","Szie3%8Q]IR~Q[$+144t","OnIoRj>&~?E,2&N%Gl|n","vQYlGTl#Tn^MAkk?MN~K","<\\XMtDJ6lf]MI3:Iab9G","')0c/LU(>U<,,Pczq?)c","l_%VBA*+wZjXHFn$mmrX",",`a2WN/n#waThHM=~Ib6","HAbX|#,ALsJ@=Uml7E/:","`6G(m/xY6j0%n52%@T+[","OU{nm4ySN1/bKHU\\IT3+","sz8U_KX3<CongkaYElG*","}:ZDzUx0F7Bsh>I@s{Rn","Gy0Cv<Insp#FtDE6^3+3","2fe+y`z7fOJ*,$S{[v%B","A+uA~cVV=\\XS_9q$+T`O","0\\07$pU,y))M\\LD{wB50","~|L<.pka4|},EG@09Dfc","{DAu:34Zw,6e3jShzT,1","?:tKWYsjd~GPPg(]HO~h","Qm;)KdT6.B7eXPh('niM","R[G``~SzI<t}y:F4clIB","B)/WCqOjO9GINbp,I0tH","^Zp21[Bsw|w`nHY33<D2","n4@<;g_Tk5:uSb#<a6LU",";l>yk]hQ:6K3VwI?MOPW","/83fJ^Va#x)'Mi44:)%O","Yo$?~Q%sWo68FxUa5@I`","zKU~@{&v$]e1lAKOUib>","k(D&LALGIy]7+X2>Jl1|","^\\*>5Vz]PaBm'ToWZ8lH","YL^fE+mBN&n>2g=96`6k","c'q{\\~2%}7dO<2Hsg}*Z","di{oN5lKK4,cA3rTK@?D","Coc8t\\96DQz'gUPv;<%H","Dw@^Q|CA>C=U<c)Z?'r.","K;P{\\F2tzqm6wyk{Z;Cv","Es|C1J4JQkUTy$vg2gya","{qKPv"]))) (a9 (n75 ["$MWjqFtv31|i6y4R}''t","k=#S>?2'`Fea,$2~aJl3","&46W,jlRANbh|:Nl+JV)","|e6)4Qgg}RZ/XQ6S,]mX","nOh`3<4Jg6fXX`NE6i3E","ng)W[cY$Hxo'+yU5Jb6B","yg682,gr%GZK$ZdhF+9^","bY67W.<'{;=O)}@p5%cy","ILD.i=MYwOVL7%%*\\+6]","<|2S+/h,Hy>.aBzd.9_<","Fqe~xPCcuCQNo4HS+JPk","$VDX2y$8_1^ED."])))) (a9 (n75 ["9.eO'gI3yFX`9P4u_7jh","IkKC\\b0Q,(iT<^*`m1;y","\\Vl+hS>v`=4Zj+wl&=_g","fj.y.lQy'~dOS'0}|+xL","2Qq6R43hb'F95ma3)igp","+MXn#.S+,(o7X#&*WKt,","%xE2@C@I'e5gh7p,h.7f","9%yf4/rz1hg*xnIqpj$Y","VaAE]ezzD]n5/3tsg9T*","5:2oQ0qB{Alm)X(*N{Lv","uCKNBa77UdIty`iicP2>","kHQe.&#vel@F7~`wG2m&","5e$n5szI+,jK\\ot/)=3a","OpO):U@&r>P\\S|wCET8O","Sq@Oe~pLT9Yl\\hE`^m7O","FdEMM2j&'T4NxLNah5?=","_hibm[Y4@9bv8Z^$=fH|","R7PungIaBjXQ5PYE5:7X","&Tj38*;LFF\\f{Jj+h/.H","g8=^JvGwZSC>W&D|Iai4","{9496w8zP&4J+ZpacnzZ","EdpoB`iRnH8dA,JbM,Yc","%Zlgg7|jCSKVM1ybS>/G",".k0bb{n,$tzJk.V4Ay`E","zNCiaAD63G~}Cf$s>/)M","qOce,@qKUE581zvw;lju","4Sfw%}X|JR}MJ:}s`=`t",":?L=N:M%3~<0L$4fM<YF","FsaiOt0(y$gvn9JVaz"])))))) al) ak))) h (by decide +kernel)
private def ai:=tree85 d (fun i=>[aw,JBH,JAZ,ao,av,JBD,JBI,aP,ab,aD,aT,ak,JAX,aU,ap,aQ,aN,aM,JBJ,aj,aq,JBK,aI,JBL,JBM,JBN,JBO,JBP,JBQ,aF,aS,JBF,JBR,al,aL].getD i aw) (fun i=>[(uVL),(uZF),(uGr),(uM),(uIm),(uTC),(uJn),((fun t=>jU (t%268435456) (t >>> 28))),(uBr),(uBQ),(uKg),(uBw),(uCn),(uBh),(uK4),(uEW),(uFX),(uHW),(uYs),(uZV),(uBb),(uLg),(uDt),(uAw),(uBx),(uCx),(uL7),(uAG),(uYa),(uKv),(uEh),(uGj),(uY7),(uEJ),(uP5),(uBc),(uJo),(uFv),(uDC),(uEb),(uSj),(uDs),(uFw),(uMQ),(uGu),(uD3),(uRo),(uPo),(uN5),(uRO),(uPj),(s 4 7 21),(uLP),(uQy),(uIt),(uDg),(uA4),(uFe),(uB4),(uCq),(uH4),(uTf),(uMF),(uPV),(uDd),(uPt),(uXe),(uJw),(uBW),(uHg),(uTQ),(uMH),(uC5),(uS),(uEX),(uFb),(uE1),(uJG),(uE9),(uOC),(uFl),(uAD),(uAL),(uDz),(uCI),(uIe),(uSl)].getD i (uVL)) (uVL) 7 6 7
private theorem b7 {c:Context} (h:known c (follow (follow u75.get 56 true) 22 true)):False:=
 Gap74.udp (d 88 aw (d 68 (d 72 JBH (d 74 JAZ (d 84 (d 15 ao (d 90 av (d 12 (d 96 JBD (d 91 (ai (n75 ["cD/]|Z'LNk~/cq{hk<^\\","G3|CO6%GXVJHe/Rr?n?/","RbRi~;dhs:yR.f^.pT{J","#q47`,$ue}X/%*1)oWvj","u}`\\UHqq<NEduRDW1=Rq","78'Qj0s|X<Y?rvREFKR3","w'pF^>bv[{8'7jW%R|T^","jlv8Kead<A,llB4qX,'g","U#~PS?G'zD(J,4YjBH0v","5NQLw|3Wbm\\:_'wkK/zP","D6Ms*X;~'ov(2Q9T@b<<","4=1d60N5{\\B'G#z8*y\\X","?Bnm,U<<F_;}wzhu?W)S","{>9x_%,)C<c6.\\D'$n6n","HESEg{gIh80GdqiJyKt$","Il0*K]biK5(Zv449$J_C","O6@rSkAqn/'7kLfch^ta",")}kNi$RpC~t$qN|D+^oI","oz1V_N}WA+W{7V7y[(~j","W<8ti^a*~aE"])) (ai (n75 ["(rK#h{~3p?Jo1sY7%5Jp","QJ>^'%*#{y}{^b<*:7[I","NVEr_<.ts,nCQ.6hzf^d","j,4MXBu|8Ul=CZ|x*ygQ","q7Ki;nA+C74N]Ia9=/2F","9.s@,kl6M&;90i|_i(gC","'C^hGr:B6_kXM7Q6|3:P","|xHsN(aecGQZ>9{ynnkc","kM+Fvhs*Gx]M:4TKEp^D","]|;L%nBw=ALDS<l?b&Q3","TPtg&~270Q=RhN_b`{c^","Ik:]z'^Lf+;sD$.]j~0)","+G?L[kx`Y6_BP_+sUF3x","m$99dL3hgkZH:NQo3|@i","A@Z&j*8XQUs>#$4=um&3","sQ&dBjKnbicuD5a@SI<9","`L*YPJFQ|6R*&JGYv[Jr","QSm.&BL91vZ}g^YL0)m5","m0UbCpIO)nbSKcP;X\\%J","l`I[H)}K<U.[vpIb?>tY","YO65CI8i?'?=S4WX6*VY","w[{DTZA+<91impGvgo0o","KrHe>~z)ma|Ni+Qp'i*J","b8;cm1M]UT(`^o}g3O#]","=UmrNKo<#q#bKe}o'coc","N4\\^KE\\'6:7~YU+e%Z|a","P#+][6D3ojk1+>lZ8IOM","=h\\`2t$rypKnHH:g\\r*'","~Py`'Wpk`fX:pg6O`rs0","0U[b_U9>Bs%f`Sgh:Z|N","pXlV&=4[=hIz6gj'5R`e","G%xG=u]JzZy>I}SN'sb^","ikP+xQY(w&{mE}/"])))) JBJ))) (ai (n75 ["&u6|FwmT8ot<<>|wVEAQ","euKUv$8DBnX4&*cI;&qF","HhOEF/@mqM`$RLj(u_R<","El&6&Ig^<?3B^?v}l%^T","1gbba2i2KKhYv9F53u>?","3`>i*X6oeo>`yKqhe,lb","6%HHTI$1D)a,ZZ2DZ?R0","&)C5ZF6{U2~KD']Avr^'","TcR.PdIZ@/g{ciyV>_l'",")euCZ:dPw?/^4}I]vBA=",".**);o,&AGw_VOKQF(Hr","#*[(~,oU0&7er'7Uq`J7","x,o|NJ=2tY1ce]04L,E#","3dZ8`ja&^1*v#rvsnila","jk)&|QIa52XH5B#'%e_2","/86pa0^qf>HU[Ba5RrN~","%CP@aP_CE\\/Doc&~|1Gm","J5GBKrNGTT]0v;9W%f0l","}f~w_nDT?lUfgt)&4X,A"]))))) (d 74 JAZ (d 72 JBH (d 89 (d 84 (ai (n75 [";fN+#pH+xN5o)4gYl^=>","l'0WIYe,|@N;Z'es?[^0","KDb6:6?ShUmrFHOq7I,>","6L=yXc^sMpSmzxeX\\](>","ilDS$hs/s`tJ(_;E1+i;","rFcJkyEpZf,`+6(Hklfl","KP8?4j$NJq|gx}y63%h]","#lK6dP)I%?_Vm'vRAnvb","k`eVecikFdrk**F}#D%1","P+63@H6d|8..|lU,eFqd","CYmLbi(c3o~7/,xk2^/E","%,Wsq=LF7T&L|ho_OQi`","#)f9f@apo(URQt[Ey7A2","8Pa]Im67%`|t@ZM_%({)","p'=t3=VC[O#WV>7>p%e4","n}03EMLxW|>d"])) (ai (n75 ["$SZZUP%~IkYsXE?5gX\\j","Ib[YQoL`&Ns3{dg,s9MK","|M],:{,.`n4(]]JXEOA&","=dBmn4=m%La=&<jK:xI{","dR;q]Ni.YV'F.45aAIP&","~*wO\\,k;ntQ2)U$mao7o","3ni]N2dNez#?LJ3|v\\#@","CVU?flT/>Ff7GEfs^/eO","[jYu{:'8W1<}3OW35ZW5","C71_y4M95I\\__hQ]?AUV","tvS_C@C/[md)<o|Z8M^x","8*a80>4WlH^dL;&K0)&N","l=2[Gr:jm>z.\\Nmt_<&D","ae94\\E\\8WM{2M_VN8SLv","F:ZHGk9lKJ3S\\@e>0D7x","[LJdcTa(Mh:(CI*T9oyb","y5B=R9853V8Y%YKb)P^h","n4y'hO`}o{+Bx+XNYqhz","V~`fT9{%}5{.R{vz:R'S","H}+4*tzp~Ak8NN/X@U)E",";;P(ZVqVV0x=Sp8$WLHV","k_mGb;9'i|2jJ0+fdMS)","pm%aV#9&6[VztUY.n:V8","UThHRuXrj'+Dc{sN)_jv","OS7kR}&}3cxM6X`DaGmI","D5?v3>pdLT7F.GhxzJ02","_<A:gYaI[(H5vPv?qOYr","zNHkVSqdtu(Te/`Z9$XS","n;u.YK9&Br.;Nh'CU/f%","_u>Rcw.G1Eu`KumPAhbG","=>M4f{dpnQZUukxK0OG{","VJ]:uCI;Z&a,v]7j6mqp","B:Fcjf=\\3|%;UXA5V)4.","OG^:'7sO&~u6*((lrSU?","KEx{s{V,,8$B>A%r^|fA","Q0y<N])K50)%OA@5YaFj","?V2xhv\\ju0~sZk,<zf7%","w~nd>7_~@K97?<2B%uYQ","8&<bN:jkOvW}V(FCd2&O","d5i]]\\Y~YUlFaeObc=5q","Y(^T`NYuV/+IVIPXW2gT","2ak>k|).yWyaslJr5uf&","j.&:kRcVcE+[[0@Q>~q%","kwDuY+|0lM(#w^MuE>)>","CKAhTU#&^zaonCczcN=K","WfQ?~><vW`{OgcBO*^5:","Rey/bQ{\\K/jjj5lq>d,B","V7hb}^Vx3I.wkT{04W+5","lNE;}3HC_,#aTVBo}n^m","5H^,c(*Mo\\nA{2Mq$BFG","RxJCze,%}ruY*Fa4h>E4","WdU15gv|Y&ZFxf;HU::1",">,e1d7cUe=Jz:|g'1ji4","xZ`O+0506vD@U0SkoGBa","d}$NY|DiFl=hYVk:|HBM","V8$g{9^H`qX|iT8MleP_","H#HPF|ky}5e2gq/kULcf","g;Q*~{#TU|8$O[Pk4.>1","N,32SIWVPVo6aA^CtO?r","YS._J&)&Gr#G|$ts@8|G","&\\0{wETL@xt2oZSRn+Av","o,Q5Zf'QSx7z*}0g.v>A","~:.B43bq'`TJxgn{XeJC","jH%u|*C[\\C`$+l]xTbv*","Q1(19H.r7Z_DheiGU~RU","qVtJ.=])p7LyO'y^r)G/","4eF8Z\\cgo8}q$==|`'s,","p_mq"]))) (d 85 (d 75 aj (d 25 (ai (n75 ["A)qq_`cWwdH0kp3ZY|T0","),,pqS8z5a$|XkLP9Yk|","=:5*cmhtSJw]'\\v*~f=o","N@o^<TSQ+Toyx?vF_g@q","Uc7_M8a+mF%87eJN|Bms","xzMDiYz~Wl|f%rZ~orcE","moHUSw1Z0N?=6hl?6[OY","8|d^m<uQ@w:,oS1n'S8)","Xi+[yoZ2p&f=y1btcbmD","zO1K6K_vddM;&)]c%Zu@","n%&BicJ@oJ2(s&7z)mGO","g/2&L'DhBbXn`lX9*hhG","@.+CzD=n]#[q(1AN\\teM","HDxR>px'K=|0i'GDw[xH","%8|=?T#&3@e&oL<)L67C","^8}XtQS0:GiLHQt[~\\jM","BB=|y&0&a*NL#qlH;h<"])) (d 91 (ai (n75 ["'*WBR]/C9r]=R2vUf2{q","vt':2:eGrrM4<wOTQ>_v","i&'b1\\#6s88vl;Fit<Rt","V>*0wMePPv%b%MZj5:Gq","Iz(Mmp~dd6\\#I7A[rc{X","L8~K;5bL.t<Vu@^/G{b<","n8D@W\\99:Y=/HV]T9C%)","EHuI=Z/cYMN+toG>Sec\\","mc=~%&0$n0^zGS$|QATq","GY]VL@8l%;cDd;n24*Fi","N:[qm~zd,#7H:m6~s4bm","9amq;z/K<HWa\\ke^qjZ&","w=6U,ywPiP]>zS`z+s)+","a=7|w}}dip}DrBKp,9wm","[U.}&Fy`vIRdFq};_u1+","odSLBg.4n{1~](A#+vFk","J7dqJ*_^:aVhMB}8p?tW","zlvQ`G*s0W#q*m],fNc1","Iv>59NPTY6UAzU3nbLJb","e)PsY}hI/*mujcYPvhQm","b~Iif]%B^rwvVBOx$99v","X)C{IXzr]Aq/X%twBrz"])) (ai (n75 ["+@BKAE<W=hrhUv'>~Q[L","Sr8sRY[r[NmH|Gg=Jkey","V95TOfCKo\\7EH*jDa&B2","a5h1lXd4dk3oI|22uP6`","9hHVw1rgQr:NpoKG+wSN","q\\Jj'E\\aatM8R'2&5]Jq","st**TPt}2_`S@Bw<J?pE",";9ieCW)7wuO&#+*wO64S","3\\foJ~NAtcAK7pc$LeNf","nhiZSJ?Y:U5LKd<Q>K=/","fIiG?`~4[:I^H@5`GN_M","^y&0xd?Jjs7aw2UnT~aY","Ut&Jj17%ZBTjPM+1r}B$","DT,zc|PK~(fPB0K^a0{}","P:O9yNDI@Lx7{v$=(9:V","ShKC?=pg5T0>`_z_0~xV","YcRm_Dk[~:V\\>DvNp4An","W2LirN,))&opm>t7snwT","y]%[0}Q(3^uBxdHW6V[s","sM?Hp77{z1}6i5[m#*#[","wF/6S2QI%;OHk+Nv_Id%","NobWkEr<P|V/[{*)1|62","#Zl^EKif$VMNet}/EWn3","hQ<u,_^/+ysE$(Zho(I{","{Nh0ZAKR$ldAr|:`sc@J","H[Ea5o{7)nz#[7ZLl<7F","hPXMS*+1C^[c.tClwAaT","t2H*^`VG9zk3gc`GoC~N","I%+x_ep/qlMqd|M7OZ^n",")WR;yss~lX;<aXmM=:jH","A=nmDX|ZI/RX:p+LVZf#","bL$W8{G+4}2>csY_hs=N","P@)w$#Hj0<JQinpB*80'","JT3Kf@&jH/nU;X2MSGOQ","54u(&{JsAO&6r;F1YRW3","fodpE(i0`TI/`}3w:TWN","CzUVp.CdgN't{=IWV?>A",")z006viKTwfAf08}PD2$","?Z#cV1(vgwbO[Q&_|1F^","r`I9V_BYw1_@ag7c9tdT",":WOB;X+%&l7u[^Za1dh@","]1BXp'IpyC)Y.?OoFbAg","7<Q(K)U9OR3B&{L:g@UD","?|JrHkojJ9t/Oftwd:bu","pU5fsC~EHskZv'*0bk2A","iW?4Uor{eMN:[_LW;"]))))) (ai (n75 ["$9/FuHcj2VQA)~Y>z",";`W*p{uVT@3_\\~%\\=","*oWdrKy*'J}1C7`^*","d|K_bY^9'2]MnO0$x","lrx1U$z)e;Oo|o'"])))))))) h (by decide +kernel)
theorem qRg {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34:ℤ}
 (r0:xce x19 x8)
 (r1:x92 x19 x8)
 (r2:x85 x20 x8)
 (r3:J5r x20 x31 x19)
 (r4:J4V x20 x8 x31 x19)
 (r5:0<=x21)
 (r6:xK9 x21 x31 x8 x6)
 (r7:bZx x21 x31 x8 x6)
 (r8:xce x21 x14)
 (r9:x92 x21 x14)
 (r10:J6M x22 x19)
 (r11:J5N x22 x19 x6 x17)
 (r12:J6d x22 x19 x6 x17)
 (r13:x9g x23 x6)
 (r14:x9g x23 x22)
 (b9:J54 x23 x6 x22)
 (r16:0<=x24+x34+x4)
 (ci:0<=x24+x16+x5)
 (r18:J4x x24 x34 x4 x16 x5)
 (bW:J76 x25 x29 x34)
 (r20:0<=x25+x0+4*x5)
 (r21:J5y x25 x29 x34 x0 x5)
 (bY:J5n x15 x26)
 (r23:J5d x16 x27)
 (r24:Jdj x16 x27)
 (r25:J5n x16 x27)
 (r26:xcH x28 x9)
 (r27:xb9 x28 x9)
 (r28:J4B x4 x5 x10)
 (r29:JbH x4 x5 x11)
 (cI:J9W x4 x5 x11)
 (r31:x_w x16 x12)
 (cv:xcH x6 x13)
 (r33:xb9 x6 x13)
 (cK:0<=x6)
 (r35:0<=x17)
 (cJ:J4n x6 x17 x28 x32)
 (cw:xAz x6 x17 x28 x32)
 (cy:xcJ x31 x28 x15)
 (bV:x9j x31 x28 x15)
 (r40:0<=x19)
 (r41:x92 x19 x31)
 (cF:x_s x8 x18)
 (r43:0<=x32)
 (r44:xAC x32)
 (cj:0<=1+(-1)*x0)
 (c9:0<=x34)
 (r47:xvq x28 x7 x0)
 (r48:xK7 x28 x7 x0)
 (cg:x9j x3 x7 x16)
 (r50:J5G x31 x19 x8 x6 x4)
 (r51:x9j x20 x6 x4)
 (r52:xvw x28 x15 x6 x4 x14 x3)
 (ch:x9g x29 x23)
 (r54:x85 x29 x23)
 (r55:xKG x29 x5)
 (bQ:J4p x30 x24)
 (r57:J5T x30 x25)
 (bX:0<=x15)
 (r59:0<=x16)
 (cs:x85 x32 x26)
 (r61:x9g x0 x27)
 (cM:x85 x0 x27)
 (r63:J8Q x15 x19 x6 x3)
 (b_:0<=x33)
 (r65:Jcn x28 x9 x19 x6 x17)
 (r66:J5a x4 x5 x10)
 (cx:J9Q x11 x2)
 (r68:J7b x1 x7 x15 x34 x16 x33)
 (r69:J4E x16 x12)
 (r70:Ja6 x18 x30 x7 x13 x1 x5 x2)
 (r71:bZa x12)
 (bS:bZV x7)
 (cL:JaY x28 x9 x7)
 (r74:bZV x13)
 (r75:(0<= -1+(-1)*x22+3*x19+(-1)*x17+x28\/0<=x22+(-3)*x19+x17+(-1)*x28))
 (r76:J7i x17 x11)
 (r77:JeW x8 x14 x15 x7)
 (r78:(0<=3*x19+(-1)*x23+(-1)*x17+x28+x11\/0<= -1+(-3)*x19+x23+x17+(-1)*x28+(-1)*x11))
 (bT:(0<= -1+x10+(-1)*x28+(-1)*x32+2*x7\/0<=(-1)*x10+x28+x32+(-2)*x7))
 (r80:Jfl x8 x14 x28 x7)
 (cq:(0<=1+(-1)*x28+x7+x8+(-1)*x15\/0<= -2+x28+(-1)*x7+(-1)*x8+x15))
 (r82:bZV x11)
 (r83:J7w x10 x11)
 (cB:J5W x13 x5)
 (cm:(0<=8*x11+x18+x13+x5+x34\/0<= -1+(-8)*x11+(-1)*x18+(-1)*x13+(-1)*x5+(-1)*x34))
 (r86:(0<= -1+2*x8+2*x14+(-1)*x28+(-2)*x15+(-1)*x4+(-5)*x10+5*x11\/0<=(-2)*x8+(-2)*x14+x28+2*x15+x4+5*x10+(-5)*x11))
 (r87:(0<=x8+(-2)*x28+x9+x6+(-6)*x10+7*x11+x14+(-1)*x15\/0<= -1+(-1)*x8+2*x28+(-1)*x9+(-1)*x6+6*x10+(-7)*x11+(-1)*x14+x15))
 (cH:J4Q x21 x14)
 (r89:(0<= -1+(-2)*x19+x12+(-1)*x13+(-1)*x4+(-2)*x5+(-4)*x10+4*x11\/0<=2*x19+(-1)*x12+x13+x4+2*x5+4*x10+(-4)*x11))
 (r90:J9t x13 x17 x28)
 (bZ:(0<=(-1)*x28+2*x12+x13+(-1)*x15+8*x11+x7\/0<= -1+x28+(-2)*x12+(-1)*x13+x15+(-8)*x11+(-1)*x7))
 (r92:(0<=(-1)*x21+(-1)*x6+2*x12+8*x11+x13+x4\/0<= -1+x21+x6+(-2)*x12+(-8)*x11+(-1)*x13+(-1)*x4))
 (r93:(0<=(-1)*x21+(-1)*x31+x28+x15+(-1)*x7+(-1)*x5+x4+(-7)*x10+x12+5*x11\/0<= -1+x21+x31+(-1)*x28+(-1)*x15+x7+x5+(-1)*x4+7*x10+(-1)*x12+(-5)*x11))
 (r94:(0<=(-1)*x5+x12+(-1)*x15+(-1)*x7+x4+(-7)*x10+5*x11\/0<= -1+x5+(-1)*x12+x15+x7+(-1)*x4+7*x10+(-5)*x11))
 (r95:(0<=x20+(-1)*x8+(-1)*x16+2*x12+(-1)*x13+(-2)*x10+6*x11\/0<= -1+(-1)*x20+x8+x16+(-2)*x12+x13+2*x10+(-6)*x11))
 (bU:bZa x8)
 : False:=by
 have r:present (jYa x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34) u75:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨r9,⟨r10,r11⟩⟩⟩⟩,⟨⟨⟨r12,⟨r13,r14⟩⟩,⟨b9,⟨r16,ci⟩⟩⟩,⟨⟨r18,⟨bW,r20⟩⟩,⟨r21,⟨bY,r23⟩⟩⟩⟩⟩,⟨⟨⟨⟨r24,⟨r25,r26⟩⟩,⟨r27,⟨r28,r29⟩⟩⟩,⟨⟨cI,⟨r31,cv⟩⟩,⟨r33,⟨cK,r35⟩⟩⟩⟩,⟨⟨⟨cJ,⟨cw,cy⟩⟩,⟨bV,⟨r40,r41⟩⟩⟩,⟨⟨cF,⟨r43,r44⟩⟩,⟨cj,⟨c9,r47⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r48,⟨cg,r50⟩⟩,⟨r51,⟨r52,ch⟩⟩⟩,⟨⟨r54,⟨r55,bQ⟩⟩,⟨r57,⟨bX,r59⟩⟩⟩⟩,⟨⟨⟨cs,⟨r61,cM⟩⟩,⟨r63,⟨b_,r65⟩⟩⟩,⟨⟨r66,⟨cx,r68⟩⟩,⟨r69,⟨r70,r71⟩⟩⟩⟩⟩,⟨⟨⟨⟨bS,⟨cL,r74⟩⟩,⟨r75,⟨r76,r77⟩⟩⟩,⟨⟨r78,⟨bT,r80⟩⟩,⟨cq,⟨r82,r83⟩⟩⟩⟩,⟨⟨⟨cB,⟨cm,r86⟩⟩,⟨r87,⟨cH,r89⟩⟩⟩,⟨⟨r90,⟨bZ,r92⟩⟩,⟨⟨r93,r94⟩,⟨r95,bU⟩⟩⟩⟩⟩⟩⟩
 exact (bk 56 aW (bk 22 (bk 74 aX (bk 72 aY (bk 68 aZ a_))) b7)) (load r)
private def aB:=tree85 d (fun i=>[JBS,JBT,JBU,JBV,JBW,JBX,JBY,JBZ,bB,bC].getD i JBS) (fun i=>[(uBJ),(uSi),(uHg),((fun t=>jU (t%268435456) (t >>> 28))),(uAj),(uMG),(uFV),(uCU),(uAa),(uEM),(uDN),(uA3),(uJc),(uMQ),(uGG),(uS),(uK5),(uJt),(s 3 8 12),(uB6),(uK6),(uIn),(uSz),(uO),(uWD),(uJ),(uas),(uOY),(uWC),(uMe),(uHG),(uAL),(uCV),(uDR),(uEX),(uFi),(uN0),(uJZ),(uAD),(uAv),(uQE),(uKu),(uJi),(uCn),(uK7),(uAP),(uAJ)].getD i (uBJ)) (uBJ) 6 4 6
theorem qRh {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ}
 (r0:xce x18 x8)
 (r1:x92 x18 x8)
 (r2:x85 x19 x8)
 (r3:J5r x19 x29 x18)
 (r4:J4V x19 x8 x29 x18)
 (r5:bZx x20 x29 x8 x6)
 (r6:xce x20 x13)
 (r7:J5U x21 x18)
 (r8:J6i x21 x18 x6 x16)
 (r9:J5H x21 x18 x6 x16)
 (r10:J6L x22 x6)
 (r11:x9g x22 x21)
 (r12:J5I x22 x6 x21)
 (r13:0<=x23+x32+x4)
 (r14:J4x x23 x32 x4 x15 x5)
 (bS:J5n x14 x24)
 (r16:J5n x15 x25)
 (bX:J4B x4 x5 x9)
 (r18:JbH x4 x5 x10)
 (b_:J9W x4 x5 x10)
 (r20:x_w x15 x11)
 (r21:xb9 x6 x12)
 (cj:0<=x6)
 (r23:0<=1+x16)
 (r24:xAz x6 x16 x26 x30)
 (r25:xcJ x29 x26 x14)
 (r26:x9j x29 x26 x14)
 (r27:0<=x18)
 (r28:x92 x18 x29)
 (r29:J5F x8 x17)
 (bV:xAC x30)
 (r31:0<=1+(-1)*x0)
 (ch:0<=x32)
 (r33:xK7 x26 x7 x0)
 (cg:x9j x3 x7 x15)
 (r35:J6y x29 x18 x8 x6 x4)
 (bY:x_A x19 x6 x4)
 (ci:xvw x26 x14 x6 x4 x13 x3)
 (cm:x85 x27 x22)
 (bZ:xKG x27 x5)
 (r40:J4p x28 x23)
 (r41:0<=x14)
 (bT:0<=x15)
 (r43:x85 x30 x24)
 (r44:x85 x0 x25)
 (c9:J6A x14 x18 x6 x3)
 (b9:0<=x31)
 (r47:J5a x4 x5 x9)
 (r48:J9Q x10 x2)
 (bQ:J7b x1 x7 x14 x32 x15 x31)
 (r50:J4E x15 x11)
 (r51:0<= -10+(-2)*x17+x28+(-1)*x7+(-2)*x12+(-1)*x1+(-2)*x5+(-1)*x2)
 (r52:bZV x7)
 (bU:bZa x11)
 (r54:bZV x12)
 (r55:J6a x10)
 (bW:J7w x9 x10)
 : False:=by
 exact Gap74.uci (jYi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32)
  (b 28 (b 14 (b 7 (b 3 Vzz (b 5 (b 4 yyT (l yOi)) (b 6 (l yOj) yyO))) (b 10 (b 8 (l V10) (b 9 yOk (l yOl))) (b 12 (b 11 yOm JS3) (b 13 (l yOn) (l V11))))) (b 21 (b 17 (b 15 (l yOo) (b 16 (l (o ywb Ji0)) (l yyU))) (b 19 (b 18 (l yNT) (l yNU)) (b 20 (l (q yNV)) (l yNW)))) (b 24 (b 22 yEV (b 23 Jle yOp)) (b 26 (b 25 (l (q yOq)) JZF) (b 27 JZG Jh3))))) (b 42 (b 35 (b 31 (b 29 yyV (b 30 yOr JRZ)) (b 33 (b 32 Jh6 Jj8) (b 34 yFc yEW))) (b 38 (b 36 (l (o (q (a (a jVd jVn) jVA)) (q (a (a (a yVu jVn) jVQ) JgZ)))) (b 37 yOs (l yOt))) (b 40 (b 39 yyW yOu) (b 41 (l yyX) Jl6)))) (b 49 (b 45 (b 43 Jn1 (b 44 (l (q yOg)) JQi)) (b 47 (b 46 (l yEX) Jip) (b 48 (l yNY) (l yNZ)))) (b 53 (b 51 (b 50 (l yOv) (l yO0)) (b 52 (l (q (a (a (a (a (a (a (a Jit Jgl) jVu) jVF) JfX) jVe) JgC) jVH))) JZB)) (b 55 (b 54 JkZ JiD) (b 56 (l yMf) (l V0N)))))))
  (d 40 (aB (n75 ["O\\U\\g^flwa[Za&85)0Jc","vJ790>_YHu%7z5j3u'UA","yEi@+rz|WprGN&zE2%^V","}Xc75'M*e6B|hJX\\=j.h","N8,;s.{zb|(}CLB<j&c7","'S:LyjfG(kbpZA2_FCe@","c3R@jCfbh(QLB6LNc)Bx","V9]aJ,B6.'|tP%y&GglR","7ad~z:wn#X{&dC}IrQj5","Y(4A)4gE$%mpI{7pM).E","5vjO{nnMG}eK+nWmj}}v","dpA^r|p[lC?Q]&E_s`n=","S8v1QH%oMYY6,cO0o@2;","hLC/soN:q?7Qh2%#ZrY&","j]8fP+.%Yy@8j?3\\Q)um",",R?bQ`E~CrX%tc>5'_3T","(:SU{:M|mjW>vqeOlusL","'/e;Qc*{1<}x_~qd)2MD","eXP9osigW]P/yYnSki;i","*D%mv&\\R)6Fq&ugIC3dQ","DxHmg@.gt"])) (d 54 JBS (d 49 (d 12 (aB (n75 ["&NkisXt(;o|kQon[d74f","W@.ex{ija=S1I5`^%7'i","z)A>4BV)_I%Ctk%NfY0~","gFTTt%|Z=I)+|:4P%u=o","|\\qfV9Eg)1}$9Y~6=VK(","gqlq'.h2(Sh_LHHzG(CL","m@':JBrJp)@IECog$RsM","Uq`{m[gni[an5B|@m~(`","MeAL@bi4G^9c4@}{85/d","<botOVH;M@C+#SN/FoQ;","eZb&o;D$G.ue0zoqY{@U","iNUH~'Xt4#;;'#+L[Ij&",".QYO=LwlyJxnIdm7MV'k","z{`@z&$^n7F&o8;~LBs8","CKBnl)VLoqN8M{CoJUj~","3Pez|C_#(y"])) (d 15 (aB (n75 ["'7O+JR8Uqu{,q.Ig4hwj","njtj_WwO/.fjn?69JhvK","@KiXpX[<(P8h3nMsPAkI",",mikCN(EWe8d*v*'&3/W","KExTWbFbAGuKPWu]5jCI","&7[9vi}d6D_NPy\\.W=_c","yq4#EU3'5Hfrt_1M,d#&","/MX?:.u)0l@6p&o@e@lu","SL[/\\v:Y5Pn>k$bTL[(j","M2uCV)*'I@?}cmLxW>t?","+V(7gVDtHFUv[Lebv,B>","/=}w?gzt{|movRU1>j@:","P#n%X<0.jLd>*p|_:[?T","O\\2*C2SEoNn(f9.4&TOV",",X{,]AuJUXNq]&c+3%1;","Fk7~JMh`sFi.W(t&G*<o","ormR4X:DCTIUfOT=RG=X","8G7yGA+CoGUn=9%t$6d6","cqdfp})s@D|$~l_fDa~+","@.m$Xi`I}70D]&(ZRpfu","Yip[Zia6t,iP0st58)VD","{5Geib,d9yDLuT:lBAAJ","L{<cV%UpmImNeq;Tb@b`",")42MX7MQpkWX%<xle2jF","L=bvyHDFvd6{f/]^><s\\","D(_uG(\\0@QraB_qhI]Gw","X~Gs}'bEy3\\^&qoBPes7","5OB:$qkpxn5@ch|I@r]D",")7n;m(WDc)YsL3%PWY\\I",":#,cXa7~<~t&0GmNZ&mM","7T77W.`RKXi;1N4.s&B[",">XM0xmc9ar+Y;JVUsw~Q","|%NtS(d:$ExK30oh5vCe","dc3dvLB1x74BjEJ}+I9H","4;0y$*s]o;j\\t)X2vfR?","y+ZjxG$&ns`/qR@[T9{@","u4Fesv8_Ld0I5k{)'Z#u","qH}d(?k(=>gPjJcs;A5B","gZU*=8&_%=(1Gl<%U@ko",":jJV82}G7P{&O0FGZfI+","CIq7kNZW|<I@b9zf`NUo","1|aHxn'DepzPZ}^=F;SD","TDy9r]Ic*83X|bDCsn::","nO.v$h/%IfDh5DZ3g]=)","rRQZ1MJHtzl$597|Z38x","c,X$B9jfFDdK(jesdGru","\\.bV)hee1."])) (aB (n75 ["%zp;cwFHw`,=g6?jppG.","O.X;T'eSn>'_xg:v_(V^","$'cC8w@'YBn,~OIC?IOl","C##pKI3{BuEB(fdzi4Ah","3GKI>cc%/f`>UKqC<wKl","(k.c=ZJ[/sjaYhe{4As]","f%I&{_`6C~{Mk)j>${v)","L^#]p&'j>U>z[vjDz|(u","_Gy4'XXeAT\\iqalX)j3G",".5j:Ryy%UYR&:n'#Dml.","_Uiw,)Eh:H%yvJ0&2=q:","dn/Fzf29SF(^q8dx5+gX","Yo<?\\$j]/&'}JnMT1yPw","FYli@EjLy38728IZ9,hu","S:8na@["])))) (aB (n75 ["P8t\\d>\\NTAT28FCXY91=","gQI~gN](<b^N,*eB~j/6","yL0bd'JznV1vW4zx@\\gB","+:a?*ld=j[>0s2dV<$4%","RU+u;<,U4qHHx6,n84ck","Y)e?T)/\\ryF'o.MuRAei",")tK`B:C*0%L@t[z+~~DX","\\~,dV+RtTpAZB7.x]/Gp","&4p{9uxMTn(w~q=Wrf1R","@zi7H]>&2D4alTqWH0H~","*3**49eL4;wB~hF?%qic","_A~+$qsp@oC$v{'\\%We(","jcHf`1jS_vlxQ'b%Wlfy","o7P5;Ln$Q74qZr3e5P]I","q\\en@$pHaiw*wa}U*'rj","8Yf4+7}/yk&)Nsb*Sb']","~Nq])R,ebyjLa&cA/jQL","b(ORg:ReAQ4;<BQ_2bSG","&;{cQ3j\\AsKhKb?,5>Ts","~{]q+I2D0}+AD*N%=H(9","u'$/a1YcpkhVqb1l/}{[","Q2?pFAS<6oq}DS?Nv,[g","7g68/Yw@%LCR,Tv;U0MK","vr}j\\'M)S1<d]I#~+$b]","]ISXa)ZZq2eNm~ir@^a(","r[ADr&ZFpOJ|8sv$4AON","@WagpB^''nF;qU#;IHuC","h*'NSw>{~B`3Kx$|4bb[","y2/iJa'k53vUpt/Fi<`<","k|@+)@+d5D9%rwmwQF#$","ETnY,m4>`}Xm.jK.&>so","xul6$UvJm>)XarVt,+/n","8?{HBD^^dT)<TztExS4>","duhkT8.H_f{O;l,o_DIr","FpC8{1E'<Ux*|w{<V<S'","DT0b3<9K),v[rMZhN#D`","?/~,byJRp~:#C{|gAI]J","wIt.{BaLG$:B;46KV\\vz","DI*SHcDv2Wqq2s^j)n~W","RD>DaP&#=R)goMX2yL,$","#\\DB#DNe1ty$OQ(~I)K0","c=sStyS_Pry&Ec>&{2b?","SH^#`?LWM|)8>z9Lk}j,","B#wwn,udFZH9O$Kc$U>n","e4W%REp_{8if@:_Cd4M1","3:9fAwW`5)$mwXXh3._>","tBoslO\\Z1a#<tIYn]^AF","qMSQ?K{IxUh\\w|Cm)QRs","|J%V]|q0,x0k1*,E8&I+","][i.~tY7tn=D1nGT;YRg","En>_@7P%zVK*B.ifkxQ,","i$B^iiSHs=u|@a>9m0ky","gL8#6W|w7@PU5jsn{gOj","`E@c\\#Q[K6MraJd`}qL?","61ADG2EMR)[rn1L##=7\\","M\\TH{OH.n\\|xm(QB,^Sl","}3()x3dS/&'9V&V41<:v","D80Y?zLsDT12evOnGZT&","3w?Fj+69Tfkc,D;g|Bo_","%OTw+vgOCWAa\\%PyK'Gt","v"])))))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨bS,r16⟩⟩,⟨⟨bX,r18⟩,⟨b_,r20⟩⟩⟩,⟨⟨r21,⟨cj,r23⟩⟩,⟨⟨r24,r25⟩,⟨r26,r27⟩⟩⟩⟩⟩,⟨⟨⟨⟨r28,⟨r29,bV⟩⟩,⟨⟨r31,ch⟩,⟨r33,cg⟩⟩⟩,⟨⟨r35,⟨bY,ci⟩⟩,⟨⟨cm,bZ⟩,⟨r40,r41⟩⟩⟩⟩,⟨⟨⟨bT,⟨r43,r44⟩⟩,⟨⟨c9,b9⟩,⟨r47,r48⟩⟩⟩,⟨⟨⟨bQ,r50⟩,⟨r51,r52⟩⟩,⟨⟨bU,r54⟩,⟨r55,bW⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def aC:=tree85 d (fun i=>[aH,aV,bD,bE,aK,bF,bG,bH,bI,bJ,bK,bL,bM,bN,bO,bP].getD i aH) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uVP),(uBJ),(uCn),(uK3),(uWD),(uWe),(uE4),(uBL),(uHv),(uCV),(uAP),(uZ0),(uZs),(uAL),(uJ),(uBQ),(uZ7),(uas),(uCW),(uA),(uIq),(uTQ),(uCJ),(uN1),(uVS),(uAA),(uS),(uK7),(uaz),(uWg),(uEX),(uAj),(uAD),(uWf),(uWJ),(uSu),(uQs),(uK6),(uHG),(uQu),(uDW),(uKE),(uUx)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 4 6
theorem qRi {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ}
 (r0:x92 x18 x8)
 (r1:x85 x19 x8)
 (r2:J5r x19 x29 x18)
 (r3:J4V x19 x8 x29 x18)
 (r4:0<=x20)
 (r5:bZx x20 x29 x8 x6)
 (r6:xce x20 x13)
 (r7:J6i x21 x18 x6 x16)
 (r8:J5H x21 x18 x6 x16)
 (r9:J6L x22 x6)
 (r10:x9g x22 x21)
 (r11:J5I x22 x6 x21)
 (r12:0<=x23+x32+x4)
 (r13:0<=x23+x15+x5)
 (r14:J4x x23 x32 x4 x15 x5)
 (b9:J76 x24 x27 x32)
 (r16:0<=x24+x0+4*x5)
 (b_:J5y x24 x27 x32 x0 x5)
 (r18:J5n x15 x25)
 (bT:J4B x4 x5 x9)
 (r20:JbH x4 x5 x10)
 (r21:J9W x4 x5 x10)
 (bV:x_w x15 x11)
 (r23:xb9 x6 x12)
 (r24:0<=x6)
 (r25:0<=1+x16)
 (r26:xAz x6 x16 x26 x30)
 (r27:xcJ x29 x26 x14)
 (r28:x9j x29 x26 x14)
 (r29:0<=x18)
 (cq:x92 x18 x29)
 (r31:J5F x8 x17)
 (ch:xAC x30)
 (r33:0<=1+(-1)*x0)
 (cv:0<=x32)
 (r35:xK7 x26 x7 x0)
 (cs:x9j x3 x7 x15)
 (ci:x_A x19 x6 x4)
 (cj:xvw x26 x14 x6 x4 x13 x3)
 (bS:x9g x27 x22)
 (r40:x85 x27 x22)
 (r41:xKG x27 x5)
 (cm:J4p x28 x23)
 (r43:J5T x28 x24)
 (r44:0<=x14)
 (c9:0<=x15)
 (bX:x85 x0 x25)
 (r47:JbG x18 x17)
 (r48:J6A x14 x18 x6 x3)
 (bY:0<=x31)
 (r50:J5a x4 x5 x9)
 (r51:J9Q x10 x2)
 (r52:J7b x1 x7 x14 x32 x15 x31)
 (bZ:J4E x15 x11)
 (r54:JcF x17 x28 x7 x12 x1 x5 x2)
 (r55:bZV x12)
 (bQ:JbC x8 x19 x14 x7)
 (r57:(0<= -1+x4+(-1)*x5+(-1)*x10+(-8)*x9\/0<=(-1)*x4+x5+x10+8*x9))
 (bU:J53 x13)
 (r59:(0<= -2+x4+(-1)*x5+(-2)*x10+(-7)*x9\/0<=1+(-1)*x4+x5+2*x10+7*x9))
 (cg:bZa x11)
 (r61:(0<=1+(-1)*x4+(-1)*x5+x9+(-1)*x12+(-1)*x29+x26+x14+(-2)*x18+x32+(-1)*x7+(-2)*x15+11*x10+x17\/0<= -2+x4+x5+(-1)*x9+x12+x29+(-1)*x26+(-1)*x14+2*x18+(-1)*x32+x7+2*x15+(-11)*x10+(-1)*x17))
 (cw:bZa x9)
 (r63:(0<= -2+x6+(-1)*x12+(-1)*x26+(-1)*x7\/0<=1+(-1)*x6+x12+x26+x7))
 (bW:(0<= -1+4*x9+(-1)*x29\/0<=(-4)*x9+x29))
 (r65:(0<=2+(-1)*x18+(-1)*x29+x15+7*x10+x17+x7+x12+x31\/0<= -3+x18+x29+(-1)*x15+(-7)*x10+(-1)*x17+(-1)*x7+(-1)*x12+(-1)*x31))
 : False:=by
 exact Gap74.uci (jYi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32)
  (efAE yEU yNQ yyT (l yOi) Jhn (l yOj) yyO yOk (l yOl) yOm JS3 (l yOn) (l V11) yNR (l yOo) (l V12) (l yNS) (l V13) (l yyU) (l yNT) (l yNU) (l (q yNV)) (l yNW) yEV Jle yOp (l (q yOq)) JZF JZG Jh3 yyV yOr JRZ Jh6 Jj8 yFc yEW yOs (l yOt) (l V14) yyW yOu (l yyX) (l yFd) Jl6 Jn1 JQi (l (o JhZ (q (a JoK jVT)))) (l yEX) Jip (l yNY) (l yNZ) (l yOv) (l yO0) (l (q (a V15 jVH))) JiD (l (o (q (a (a (a Jhr jVh) jVq) jVF)) (q (a (a (a (v 8) jVi) jVK) (v 7))))) (l (o (q (a (a yxc jVD) JQr)) (q (a (a Jl9 jVB) JS5)))) JSd (l (o (q (a (a yEl Jar) (m (-7) (v 9)))) (q (a (a yEm JfS) (m 7 (v 9)))))) JkZ (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a Jrh jVE) (v 9)) jVN) jVw) jVV) jVK) Jgo) jV3) jVF) Jg5) JQb) jVT)) (q (a (a (a (a (a (a (a (a (a (a (a (a yCa (v 5)) jVC) jVI) jVd) jVs) jVq) Jgq) jV5) (v 7)) Jg2) (m (-11) jVB)) jVg)))) JsP (l (o (q (a (a (a yC0 jVN) jVs) jVF)) (q (a (a (a Jl7 jVI) jVV) (v 7))))) (l (o (q (a (a jV2 Jhw) jVw)) (q (a JhI jVd)))) (l (o (q (a (a (a (a (a (a (a ywA jVw) jVM) (m 7 jVB)) jVT) (v 7)) jVI) jVt)) (q (a (a (a (a (a (a (a (a Jg7 jVZ) jVd) jVo) Jsj) jVg) jVF) jVN) jV1)))))
  (d 52 (d 42 (aC (n75 ["AbbQ~)qED0)$`hzM<YK?","GZ@Pf~q09}ku:b~rM[Gb",".VOi|,FN.e5Z2}TcW5tA","ASC&=Djc6t}of~Ss@Q#F","d0jfX?o^<yZ7vn3zXSIm","JLcsd]g[Ssk{:IHu(Lab","3TzN,^A9]LO+|rk9mYE9","ER<<p[4Lv[S`%4drGTf'","M]X5\\87Mm5,78oQ_R*SZ"])) (d 55 aH (d 56 aV (d 11 (aC (n75 ["U[$a,1e%j:%kFu5W2c\\u","|<7X861L9?@maCd}dwiF","4%hHk5pbv9U6eF8sLxKZ","m'WqL\\R&wyY]1}C0.dW.",")E27O:3x1emHRRc+{rdB","eqA['6WS%,0Wi]HFT}/'","TV'QCG|x\\G*z~G\\z0_Sf","Eb6\\7Y]\\WDzQ_fveORR:","LH+ER)>=^kJcOU8LAfS3","uKSAzoIWuQJ)Bp/#*>Lw","eU@XFez[qKWhdnh[vf}V","1]\\JoHCe\\t.@T/tV.\\Ks",":sxTN$kdb$W|3shMu.9S","t.a(8pB>(fA)j[T&]o(g","~Oq^kC4)vVn1|qn|vj;w","\\,>W{h%Ikjo,#aZ9Ga\\.","w:o^ied$g/[raP<A`WKc","OdZA_~fY"])) (aC (n75 ["%UwjFHJjxx_K%*pLFqvp","Fvhd}B)BK$~vCO>0EC.)","}wiqnuF#4P|.l9F9+#60","?TA&3o(=^^.NzB;CZd,/","~1t13:r'AXmX=q~7LPeg","<cm^4EJMzD/cNk,(A(P+","N;_h7)zpBK?z@fR_t;(v",".LDbuqSArcNJ2vc]sguK","gq+dGw$W'1k>?\\Kqt78<","wF60[T|/QDO:#Fh](SL]","5T`]COm^wi7lUS{=MoH]","X+3,`8~31\\@M`R$Cv6$8","ML{0*x1X\\oGbSU$GuT=G","#We:}zf^'q^Sx0y{mQ(\\","E6gPg,xkqw(BiGutJ93?","oJ7CCi3,Ph0,d_@6cwaF","svd~Al%%0<>d;1.s(DZR","xFMe}rM_=(:;b7F~L\\N@","LS$$(+,I/{@.s3Z(G+6o","76RuOk^0Cn*o*D+K5Z>{","v'YXws;oL.?i7|YD7Q_U","B3nempp5CLG`3Rb)cyz,","Z,@l;vywh%D;;8YFwj|w","gRFhrhm(5coppm1K[+?0",">MOzya.,<>IxV7/lPH/H","l\\VSh7+';'Y(iWzo{*J0","oJWQ9gZ+o)eCUdA:Gup&","~.m~*~FbcGDhZ%sv9E4Y","Q0E9uY,Dx_e4;/fnui8H","9Pg[Ni?H`dM`nBv]akmE","w8Z22)nLdgMCBWRv@h2+","L`n)%ZFFtb{/qP%j'F0(","iXs0?B$L]/\\%vfqr^_(?","e{r<JznKHaJgqKsCi=UE","7p$>C^9zZ%]o';cOiv@F","1s7|k6x1|$?P%cao:6{d","&6Ok',PTd,(9~?3(PpQd","I:27:H[2MH<2'\\#,W}y+",")Lr3I_Z;e/K}|z(+1/U6","M2Qpero5\\w15h:<_Ie+c","t<LaZ#WvG>b)F,qP(eK=","UH>A7Pfw~TS}kMHd_ogU","L*e*A#PHEyh~Be{Sn;7d","g`e,SZO,;YE#4u:(S(@`","a>qBmw6^T7N?D$_C^fh3","|XGO?u0Geg9=jrA6*XU@","^p$uk?(UWDD+tjhdDAgr","=J|0heZL7NH;d,L/Q=za","HSc(PGg<r|9=^FUa#lCl","1l$OA&z^Jx&U(lh/[hq=","&#c4x?`jhfxL8K<YkJ/'","MiT$rdn2mzip.ExTq'V[","5@mw?EpckU_tqTqbPhSN","?x63rH&'*\\;k/7<QyV+[","$Todr\\("])))))) (d 42 (aC (n75 ["QTyGK=NE*4`1acK%O^}","DQZKqJd}U1}]\\kA:ce~","w\\G3JY(ct{sLc>2/oC'","aW9ep2|>;zNRvi0g5<#","uR.ZV,8jCv[V:\\`z./4","EU{6_|s:{Tx8a6Jb(7q","e*ZP#6@z,tiURS$79k}",",j5H\\L:l'eM\\})K;&.L","3lJclS,`lT?j9"])) (d 55 aH (d 56 (uAA 0x94414220205a81) (aC (n75 ["86GOd&B:S8kY$*q^?0e{","u%fYR',1xdp`___o?RO.",":[QAli|g[qBT:LW.fBY9","Yr@uS>8<~bCC}n[wVhA@","M)S*P<&~;J\\YF,c$Pa[?","IVF_aHnLNb(]uy)5@k0U",");Sw\\o6odh5k~3'~5@2{","doMBq_5TqF'TGp8w(H[/","4A_PK:GMON:*))efQ=CG","B(T1;?kArx_,92w/l({A",")0M<ZA/KEWl9cL,_Qr?c","Rv;+W1206#L(nsz#e>y2","9+od5#n0XF2@&=_X3c_,","guI}1/|}f(B?NyDjGh9W","4k$_XlgJDT1{V.;}Y:P;","]f:v2hc?etv6yRtvFDe|","P<(z]Yoiu'%v5?x|.<CP","r[2(Ax#T4q#`mZcjkOu1",",S.U}zD|ME?)9Ze.`YmW","ebv|#X02bd+*%Tx7azBx","l}ryzVB>a<mU.53zKFqo","E/2B++G]PdT:=~`htIX7","aT~_O>~J1{1s/:yX$2(^","UxNbU%wCHU0as]r6TfHa","~#J&~icg.~&FM=:[JTu;","De7GHWcUcm&Fii@L't#A","\\6_dgt?d}~9j8D&1urYJ","g_?zN3V^oC>0vw:o=wN`","|M[{kSXTiVsoZ?Y9i1K_","f^7gsoHK7Gt4j7jhiN&L","|Ri@USE+jV*kbJh1NHq=","fRr$+<Rt:N.._5Y+V),+","pC[PhoOvTH@Uj~_Rjm8W","+OH:1RM6n_:;uY1`s6Md","mUa3YEaD;%aJA6,R3ZCn","qw?\\IhD~]qe*dMvlu<h/","k)0$yf.m)@fD@:WpbY9p","*PjOK2=rFgy.=h9L[3vK","FNJu4+?vVp.c6)#p~xo?","4f,cv?ls~x>#lk#0jFJD","rk%](mRg|3|;L337cnhO","\\~NHBA?x.4kq'4z3zO[q",";>2=jAMI@PLG(f&|2zG[","S8d.]es4/*1lnKR4O$`t","F[Zx];B0:)3^X+nU2p&.","A^{HC,;y+~Vqc*K6L<db","%7q=P[=*UAF#G7f1UixM","}rMb7_(ER\\v.P:/._hHv","p|_n[N^>mv{'<>,8p0;5","LGDZl?a]D00`^c$*aWI%","uxA}]aHdg2r/:{vm#%'A",">z[Y>A\\MjQoDxj+[~~Wf","awCnFZuBRBdQN62TZ'Da","Kjpr>{k6t~:Qs+PCk'u6","y`L|U*POA<Tl#=@Wz5y$","{@eh,v>ztj[uAJS}0L,9","z7bjnW|ZQb.8Qk+r5Qi*","YqewwIw&eR*lcJd<Du6T","UV5.]6)'wzM/]&l}>&n8","9*l,e/z;ffG]Gx2vH{=k","bj>gkiK+Kw6K~z8qWz^x","|zkSI4N8ii|o94ROFdje","'L492jn`(;~fOW&$onp%","j}Xb+IJFi%3,[(yHOqkg","g+gcs\\Cdvo5(W^L3xs}/",",g]h:WUqMMGdPSB4F*${","e51gg7wFS/z|l/OF|`#(","du/xhUju^3V%3H,K7N[s","+z1Q_F`D&CH66kwJ$>j.","qR65f:JtkYPKQ$i9s/e~","puRHnF8S#GtF"]))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,b9⟩⟩⟩⟩,⟨⟨⟨⟨r16,b_⟩,⟨r18,bT⟩⟩,⟨⟨r20,r21⟩,⟨bV,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨cq,⟨r31,ch⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r33,cv⟩,⟨r35,cs⟩⟩,⟨⟨ci,cj⟩,⟨bS,r40⟩⟩⟩,⟨⟨⟨r41,cm⟩,⟨r43,r44⟩⟩,⟨⟨c9,bX⟩,⟨r47,r48⟩⟩⟩⟩,⟨⟨⟨⟨bY,r50⟩,⟨r51,r52⟩⟩,⟨⟨bZ,r54⟩,⟨r55,bQ⟩⟩⟩,⟨⟨⟨r57,bU⟩,⟨r59,cg⟩⟩,⟨⟨r61,cw⟩,⟨r63,⟨bW,r65⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Keq {zF zH zP zPay zQ zR zT za zb zd ze zg zg1 zh zi zk zm zo zpi zs zth zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:J77 za zh zo zy)
 (r8:J5k zth zo zg)
 (r9:(zm>=0))
 (r10:J7a zm zth)
 (r11:J7l zm zi zk)
 (r13:(zy>=0))
 (r14:(zy<=1))
 (r16:(zF<=1))
 (cq:(zzd>=0))
 (r18:J79 zo zd zF)
 (cj:J5k zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r21:J8N zm zth zi za zR)
 (cm:J6Z zo zg za zR zth zm zQ)
 (r23:J7s zpi za zi zm ze zh)
 (r24:J5L zpi zT)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg>=0))
 (r29:(zg1>=0))
 (ch:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r33:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+(2*zi)))))
 (r41:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (cw:(zyy>=0))
 (r51:(((ze=1)/\(zi=0)/\((zo%2)=0))->((zm<=za)\/((2*zm)<=zh))))
 (cx:(((zR-zT)%8)=0))
 (r63:(((zR-zT)-((zR-zT)%16))<=zPay))
 (r83:JaT zP zd zg zzd zg1 zyy)
 (cs:((zg1%4)=0))
 :0<=((((((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(9*zi))+((-2)*zb))+(1*zP))+(2*zT))+(1*zPay)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let b9:ℤ:=((1+zm)/2)
  let bX:ℤ:=(min (b9) (zth-zm))
  let bQ:ℤ:=(max (0) (zth-b9-za))
  let bZ:ℤ:=((1+bQ)/2)
  let bS:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let b_:ℤ:=(max (za+3*0) (bS))
  let bY:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let cg:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let bW:ℤ:=((zR-zT)/8)
  let bU:ℤ:=((zR-zT)/16)
  let bV:ℤ:=((zg1)/4)
  let bT:ℤ:=((za)/2)
  refine qRe (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=b9) (x9:=bW) (x10:=bU) (x11:=bV) (x12:=bT) (x13:=bZ) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=bX) (x20:=bQ) (x21:=bS) (x22:=b_) (x23:=bY) (x24:=cg) (x25:=zo) (x26:=zpi) (x27:=zs) (x28:=zth) (x29:=zy) (x30:=zyy) (x31:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r14;omega) (by clear*-r16;omega) (by clear*-cq;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-cj;omega) (by clear*-cj;omega) (by clear*-r20;omega) (by clear*-r21;omega) (by clear*-cm;omega) (by clear*-r23;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-r28;omega) (by clear*-r29;omega) (by clear*-r41;omega) (by clear*-cw;omega) (by clear*-cx;omega) (by clear*-r63;omega) (by clear*-r83;omega) (by clear*-cs;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let b9:ℤ:=((1+zm)/2)
  let bX:ℤ:=(min (b9) (zth-zm))
  let bQ:ℤ:=(max (0) (zth-b9-za))
  let bZ:ℤ:=((1+bQ)/2)
  let bS:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let b_:ℤ:=(max (za+3*0) (bS))
  let bY:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let cg:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let c9:ℤ:=(if 0<zg1 then 1 else 0)
  let ci:ℤ:=((zo)/2)
  let bW:ℤ:=((zR-zT)/8)
  let bU:ℤ:=((zR-zT)/16)
  let bV:ℤ:=((zg1)/4)
  let bT:ℤ:=((za)/2)
  refine qRf (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=b9) (x9:=ci) (x10:=bW) (x11:=bU) (x12:=bV) (x13:=bT) (x14:=bZ) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zm) (x20:=bX) (x21:=bQ) (x22:=bS) (x23:=b_) (x24:=bY) (x25:=cg) (x26:=c9) (x27:=zo) (x28:=zpi) (x29:=zs) (x30:=zth) (x31:=zy) (x32:=zyy) (x33:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r13;omega) (by clear*-r14;omega) (by clear*-r16;omega) (by clear*-cq;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-cj;omega) (by clear*-r20;omega) (by clear*-r21;omega) (by clear*-cm;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-r28;omega) (by clear*-r29;omega) (by clear*-ch;omega) (by clear*-ch;omega) (by clear*-cw;omega) (by clear*-r51;omega) (by clear*-cx;omega) (by clear*-r63;omega) (by clear*-r83;omega) (by clear*-r83;omega) (by clear*-cs;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let b9:ℤ:=((1+zm)/2)
  let bX:ℤ:=(min (b9) (zth-zm))
  let bQ:ℤ:=(max (0) (zth-b9-za))
  let bZ:ℤ:=((1+bQ)/2)
  let bS:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let b_:ℤ:=(max (za+3*0) (bS))
  let bY:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let cg:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let cv:ℤ:=(if 0<zg then 1 else 0)
  let c9:ℤ:=(if 0<zg1 then 1 else 0)
  let ci:ℤ:=((zo)/2)
  let bW:ℤ:=((zR-zT)/8)
  let bU:ℤ:=((zR-zT)/16)
  let bV:ℤ:=((zg1)/4)
  let bT:ℤ:=((za)/2)
  refine qRg (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=b9) (x9:=ci) (x10:=bW) (x11:=bU) (x12:=bV) (x13:=bT) (x14:=bZ) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zm) (x20:=bX) (x21:=bQ) (x22:=bS) (x23:=b_) (x24:=bY) (x25:=cg) (x26:=cv) (x27:=c9) (x28:=zo) (x29:=zpi) (x30:=zs) (x31:=zth) (x32:=zy) (x33:=zyy) (x34:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r13;omega) (by clear*-r14;omega) (by clear*-r16;omega) (by clear*-cq;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-cj;omega) (by clear*-r20;omega) (by clear*-r21;omega) (by clear*-cm;omega) (by clear*-r23;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-r28;omega) (by clear*-r29;omega) (by clear*-ch;omega) (by clear*-ch;omega) (by clear*-ch;omega) (by clear*-r41;omega) (by clear*-cw;omega) (by clear*-r51;omega) (by clear*-cx;omega) (by clear*-r63;omega) (by clear*-r83;omega) (by clear*-cs;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let b9:ℤ:=((1+zm)/2)
  let bX:ℤ:=(min (b9) (zth-zm))
  let bQ:ℤ:=(max (0) (zth-b9-za))
  let bZ:ℤ:=((1+bQ)/2)
  let bS:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let b_:ℤ:=(max (za+3*1) (bS))
  let bY:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let cv:ℤ:=(if 0<zg then 1 else 0)
  let c9:ℤ:=(if 0<zg1 then 1 else 0)
  let bW:ℤ:=((zR-zT)/8)
  let bU:ℤ:=((zR-zT)/16)
  let bV:ℤ:=((zg1)/4)
  let bT:ℤ:=((za)/2)
  refine qRh (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=b9) (x9:=bW) (x10:=bU) (x11:=bV) (x12:=bT) (x13:=bZ) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=bX) (x20:=bQ) (x21:=bS) (x22:=b_) (x23:=bY) (x24:=cv) (x25:=c9) (x26:=zo) (x27:=zpi) (x28:=zs) (x29:=zth) (x30:=zy) (x31:=zyy) (x32:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r14;omega) (by clear*-r16;omega) (by clear*-cq;omega) (by clear*-r18;omega) (by clear*-cj;omega) (by clear*-r20;omega) (by clear*-r21;omega) (by clear*-cm;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r28;omega) (by clear*-r29;omega) (by clear*-ch;omega) (by clear*-ch;omega) (by clear*-r41;omega) (by clear*-cw;omega) (by clear*-cx;omega) (by clear*-r63;omega) (by clear*-r83;omega) (by clear*-cs;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let b9:ℤ:=((1+zm)/2)
  let bX:ℤ:=(min (b9) (zth-zm))
  let bQ:ℤ:=(max (0) (zth-b9-za))
  let bZ:ℤ:=((1+bQ)/2)
  let bS:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let b_:ℤ:=(max (za+3*1) (bS))
  let bY:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let cg:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let c9:ℤ:=(if 0<zg1 then 1 else 0)
  let bW:ℤ:=((zR-zT)/8)
  let bU:ℤ:=((zR-zT)/16)
  let bV:ℤ:=((zg1)/4)
  let bT:ℤ:=((za)/2)
  refine qRi (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=b9) (x9:=bW) (x10:=bU) (x11:=bV) (x12:=bT) (x13:=bZ) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=bX) (x20:=bQ) (x21:=bS) (x22:=b_) (x23:=bY) (x24:=cg) (x25:=c9) (x26:=zo) (x27:=zpi) (x28:=zs) (x29:=zth) (x30:=zy) (x31:=zyy) (x32:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r14;omega) (by clear*-r16;omega) (by clear*-cq;omega) (by clear*-r18;omega) (by clear*-cj;omega) (by clear*-r21;omega) (by clear*-cm;omega) (by clear*-r23;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-r28;omega) (by clear*-r29;omega) (by clear*-ch;omega) (by clear*-r33;omega) (by clear*-r41;omega) (by clear*-cw;omega) (by clear*-cx;omega) (by clear*-r63;omega) (by clear*-r83;omega) (by clear*-cs;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
end ProximityPrize.SubmissionBinaryLower.uhf

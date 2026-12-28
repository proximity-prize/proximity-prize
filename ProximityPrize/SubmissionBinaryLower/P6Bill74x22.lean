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
private abbrev JA:=(uA 0xa1405a)
private abbrev JB:=(uGY 0x22810455)
private abbrev JC:=(jU 7379603 0x3f0fea318401d839a56209c0012be51)
private abbrev JD:=(uZX 0x307e1fbd32bab96226aaf4849)
private abbrev JE:=(uAA 0x9a42402520203b)
private abbrev JF:=(uMI 0x29f228406686f37b9)
private abbrev JG:=(uAQ 0x984a25554221)
private abbrev JH:=(uPy 0x4cbe3e4c4022686f37b9)
private abbrev JI:=(uCU 0x34fdd2509ce9000bf4b10579)
private abbrev JJ:=(jU 5345806 0x5ef7e412b64f86df889805f9e58)
private abbrev JK:=(uW 0x918647244020414d212544)
private abbrev JL:=(uE 0x8641404571)
private abbrev JM:=(jU 6361739 0x65fb9cbc011eb4b10579)
private abbrev JN:=(uaK 0x50df2be71f0d8f0f9bc1e8d0831405030ca57ca9)
private abbrev JO:=(d 12 JM (uY0 0x97caaf023a9712b22b9))
private abbrev JP:=(uAr 0x94217a34)
private abbrev JQ:=(uBS 0x8162710455)
private abbrev JR:=(uA 0xba4245)
private abbrev JS:=(uAA 0x9c607e62624147)
private abbrev JT:=(s 5 11 8 0x1c101c72033290594a2a95)
private abbrev JU:=(s 6 11 7 0x100911a0240881c20855)
private abbrev JV:=(uW 0x60c02678616069696b2345)
private abbrev JW:=(uU 0x819018e8161915e2c7)
private abbrev JX:=(uOy 0x8111f42506408210c104)
private abbrev JY:=(jU 5280270 0xa7c14a101916379bb3f9)
private abbrev JZ:=(uLF 0x171ebf1fe4d96180b9cf209da408e7a20a22612f9)
private abbrev Ja:=(uCU 0x34fdd2509ce5200bf4b10579)
private abbrev Jb:=(uDh 0x4551c201f0885481)
private abbrev Jc:=(uBx 0xc945457b408081)
private abbrev Jd:=(uAz 0x939319e54)
private abbrev Je:=(uG 0x12a20178844c)
private abbrev Jf:=(jU 5317258 0x8c95fdb02d720a5d25701)
private abbrev Jg:=(jU 7475856 0x234d7dc53935001429b060928db8dda1c9fc9)
private abbrev Jh:=(uPI 0x11d8fd1e3a98510a0140880b40a90cd492902802d0a00f1e22443ab41308011a19511)
private abbrev Ji:=(uYW 0x275cebcf00ac27013320fcc1d)
private abbrev Jj:=(uIE 0x4aa170a331788c4030)
private abbrev Jk:=(jU 4264586 0x5ddc27bc01e2ce33a)
private abbrev Jl:=(uA 0xa2405e)
private abbrev Jm:=(uO 0x874)
private abbrev Jn:=(uAQ 0x964a265c4020)
private abbrev Jo:=(uGY 0x22c10459)
private abbrev Jp:=(jU 5282575 0x3e20f898800ac423ce343e50)
private abbrev Jq:=(uAQ 0x874e2033316c)
private abbrev Jr:=(uP0 0x9be26201a223ce35bcdf0)
private abbrev Js:=(uAA 0x9742402621203f)
private abbrev Jt:=(uDh 0x4150c30770adc02f)
private abbrev Ju:=(uBK 0x3f3dfe3f07c5f5a6182f7d88213799e1ae3a174c5d6ad1e8a1f37b8)
private abbrev Jv:=(uDL 0xfa3c1e5f9961a6780012eb43d2f71c8f99e210ae78)
private abbrev Jw:=(jU 5282575 0x3e20f898800ac027ce343e50)
private abbrev Jx:=(uG0 0x3f8e0fe39b260c3af004185df168f08080ff970)
private abbrev Jy:=(d 14 (uS 0x1fce1fc63da618e5f80813245c201e7a043304c2beb8) (d 11 Jx (uAD 0x7f387f18f6986397e0204c91708079a812cc13081feb8)))
private abbrev Jz:=(uE1 0x1f841f826d2410ce126140e0cf39027c878a0)
private abbrev J0:=(uP0 0x9be26201a027ce35bcdf0)
private abbrev J1:=(uDL 0x797d1e1f2fccb0d33c000975a1e97b8e7f9e210ae78)
private abbrev J2:=(uas 0x7efbfe7f8b562c06efd860c4d5911cb4178e6cb9b3b4c98f9a0bc)
private abbrev J3:=(d 75 (d 6 (uB 0x50d0086) (uAv 0xfc3f9fd35f3869860bdf62084de277827b8f173c9e6ad1e8a0f1f07e3787c)) (uA3 0x7e29fa67ec7a78e1043150763a7898e9e2777f4a3ec4f))
private abbrev J4:=(uJ 0x1fd7f3865869863971f020593173f8f6fc13081f6b8)
private abbrev J5:=(uF 0x83efc60249046e940004c11102a6ab48d2ade8)
private abbrev J6:=(uIv 0x1fe587f8e0d3a70e3c5fc0a1228c8bc35e4431c44c4af5084)
private abbrev J7:=(uaK 0x2fc61feb4d30c05cbf004da6784b909c707fd04c)
private abbrev J8:=(uC5 0xefc70848902403450102a004520aa9928244892bd0)
private abbrev J9:=(uAX 0x1fc61fc61a6986397e0204a245c240e70f0dc13081fa844)
private abbrev JAA:=(d 53 J0 (d 19 (jU 7445009 0x337f1cd9306dc00802c2ef8f62ae12b7f0) (uBL 0x58f7f963dd38737e049022627c81f3e808115624f9bf8)))
private abbrev JAB:=(uAB 0x825442402621223d)
private abbrev JAC:=(d 6 (uAu 0x2fb7e5f86e0db2edbc78102845343163c4a6667bea143408a2b) (uBX 0xbf3dfd7f27c4f3cbcf6f8e448b116d81423e929a64f9dfd2a47a8551710))
private abbrev JAD:=(uM 0x408d256)
private abbrev JAE:=(uMI 0x10f7c87901550ce6b7378)
private abbrev JAF:=(d 3 (jU 5280527 0x1f21f20f2009aa0ce687a8) (jU 5280527 0x1f21f20f2009aa0ce08ba0))
private abbrev JAG:=(jU 5280527 0x1f21f20f2009a90de687a8)
private abbrev JAH:=(jU 5280527 0x1f21f20f2009a90de08ba0)
private abbrev JAI:=(uBL 0x2fc70ff4cd183165d3902628d1012e61091660fe540)
private abbrev JAJ:=(uFA 0x6fc27a6f77e3c6d6c6c6c9bd7d83031393d8f37d66faf69c4e1c7cbf1dc)
private abbrev JAK:=(d 19 (uBh 0x3f323d7eeb18c8f4c204de3c7b934a47c613527f43c) (uAe 0x7e647afdd63191e8828558f726948f7c013527f43c))
private abbrev JAL:=(d 6 (jU 6361502 0xfe1ebf11ac6323d0fc21080a44c7811788ff8b4a4f00843c) (jU 7442846 0x3fc3ebf9c75c71c8fa4fe18618259298f8095d91ff95d34cf20a2884))
private abbrev JAM:=(uL 0x31d7)
private abbrev JAN:=(uP 0x5444adb35)
private abbrev JAO:=(uP 0x5656d10b6)
private abbrev JAP:=(jU 4264716 0x1e6fac617d62120f528578)
private abbrev JAQ:=(jU 5278345 0x122fa4c42cfc89d8)
private abbrev JAR:=(jU 6365838 0x687e79806043a5181c80842afa0)
private abbrev JAS:=(uMS 0x11f7ca884904aaa51002ba6d10fd24ae8)
private abbrev JAT:=(uMS 0xfdb2e9f4dc6986b90390df9b2f58209978bd6bc)
private abbrev JAU:=(uZR 0x3237e691fd67f8d844b08468)
private abbrev JAV:=(jU 5282321 0x7d7c1f263c80e8012df90b27f3d087e5b)
private abbrev JAW:=(uVB 0x19be6f1a07a01ae67d1f9bf3)
private abbrev JAX:=(uM 0x404d659)
private abbrev JAY:=(uAF 0x45d0480231048062)
private abbrev JAZ:=(uA 0xa74061)
private abbrev JAa:=(uAQ 0x89522034312f)
private abbrev JAb:=(uGY 0x2341045c)
private abbrev JAc:=(uZW 0x18bf0fdff3ba99e2272e74849)
private abbrev JAd:=(d 83 JAb (d 4 JAc (uJV 0x8be1f4fad056182710904f25c51)))
private abbrev JAe:=(jU 4231943 0x2f8f03c49b1)
private abbrev JAf:=(uP 0x5f4ce102a)
private abbrev JAg:=(jU 8528526 0x785fe0ff793fb9c9e3f4123e814021dc4271)
private abbrev JAh:=(jU 6357642 0xc27e7d20007c3da020ac1)
private abbrev JAi:=(uO 0x837)
private abbrev JAj:=(jU 6324750 0x10bf4bc90c810294e0c0081)
private abbrev JAk:=(jU 8458770 0xfb7f4f7f9700719cedc1f05d7c03df107f59)
private abbrev JAl:=(jU 9540236 0x4ebfe7da5801747e81f76101fe99)
private abbrev JAm:=(uL 0x335a)
private abbrev JAn:=(uP 0x4746b5b38)
private abbrev JAo:=(uDa 0x4e5a8cb11528a4912281320)
private abbrev JAp:=(uW 0x8e4d47204d504042404220)
private abbrev JAq:=(s 4 9 12 0x8723510843c224201308a010c40)
private abbrev JAr:=(uO 0x877)
private abbrev JAs:=(uP 0x4a5ad10b9)
private abbrev JAt:=(uCU 0x7e7f394a1589e9000bf6b10579)
private abbrev JAu:=(uCC 0x3f1fa7ca508ce3e89a479126d1fd4d425)
private abbrev JAv:=(uEM 0x7e1fa7e28a08647554cf11392be8f4849)
private abbrev JAw:=(uCU 0x1f9fce52849d2007f0fd3f1b10579)
private abbrev JAx:=(uEz 0xfccda07c9429d200fe3f22db0deac6e2d)
private abbrev JAy:=(uP 0x4b5ad1137)
private abbrev JAz:=(uMC 0x1e7efd8e1a860803bc21420b3cf1)
private abbrev JA0:=(uXK 0x1dfcbff7db2595cae1701df18a3cb3da447b06f06a7c303c9561be224b265930306fb579)
private abbrev JA1:=(s 4 9 12 0x22a00843b83140a4400aa050240)
private abbrev JA2:=(d 24 (d 23 JAi (uP 0x4746b5bb7)) JAn)
private abbrev JA3:=(uE 0xae46404161)
private abbrev JA4:=(uB 0x53d0485)
private abbrev JA5:=(uVM 0x7efcccc55c01108b083822e571f443e41d)
private abbrev JA6:=(uJU 0xfa79c6578843ef1ef32f3f99ea515bd)
private abbrev JA7:=(jU 6331023 0x3f49e1d3a1f1bab80716699b88b94b8867)
private abbrev JA8:=(uCz 0x1fd67c7e6718c8fb27800b1f8c78f3f2791efe079fa107f43d)
private abbrev JA9:=(uAU 0x9527278a414723202422412a)
private abbrev JBA:=(jU 5280524 0x97c9e440a1390ee69b9)
private abbrev JBB:=(uN2 0x775fd7ec5b4504b14b144882355d94f55d6b5b1f1)
private abbrev JBC:=(jU 4266639 0x35bb7c7ed04b9df1fe4f8b1070d71)
private abbrev JBD:=(uIF 0x82d09448401984212901)
private abbrev JBE:=(d 83 JAb (uHX 0x131f1bca8e9c63d34994c263733aa078840001dd6e63273a34d1d0047a217409e105621d))
private abbrev JBF:=(uDi 0x8f4521044012901)
private abbrev JBG:=(uG0 0xb983a558b065c517104766478f22859184ff1)
private abbrev JBH:=(uAB 0x8b2b424721202b36)
private abbrev JBI:=(jU 6324871 0x5c17fe220ac84)
private abbrev JBJ:=(uAC 0x85974420304e4622412a)
private abbrev JBK:=(uJV 0x48be1f3f0fea1b12710807723c51)
private abbrev JBL:=(uE5 0x5cfbf976586b9448e411b17e7a260e23691013f9)
private abbrev JBM:=(d 82 (d 83 JAb (uaL 0x18dafc7faf658602ef28b1c817a98bf21598791f4980875055)) (uS3 0x5cc1d2ac5832e2848710476bc79142c88804ff1))
private abbrev JBN:=(d 82 (d 83 JAb (d 4 JAc JBK)) JAe)
private abbrev JBO:=(uUz 0xfa79c69e3e0f338845ef01113183f2383f51bbd)
private abbrev JBP:=(uMF 0x3d68fc70c9e904f0821c50c5478456514f6453ca293579)
private abbrev JBQ:=(uPt 0x1f4f38d3c7c1e67108bde02098ac7e4707ea515bd)
private abbrev JBR:=(uAC 0x85884e6420306e66226c)
private abbrev JBS:=(uD 0x17d035)
private abbrev JBT:=(uGY 0x22410451)
private abbrev JBU:=(s 4 7 8 0x90650a62040b1f)
private abbrev JBV:=(uM 0x408c250)
private abbrev JBW:=(d 4 (jU 10654102 0x7fe7d4ccc4df9860611a980ee4c84f126698d2cf99626263414d) (jU 9572758 0x1ff3d59b16fd860c4d5811cb2178e6d33467d964c99a0bd))
private abbrev JBX:=(uZs 0x3f81e0fb9c6fe212780f321e075f5f329342445)
private abbrev JBY:=(uIq 0xfe3f9e17db362c3b7618313560bcb25e39b4cc5af65932668bd)
private abbrev JBZ:=(uAB 0x874a422520202550)
private abbrev JBa:=(jU 9605524 0x1ff1ff0a7e1e5e1e3edbcfb9e2fdf7d8bfc3ca8a8293ba15d)
private abbrev JBb:=(jU 8491413 0x1fe13c32c33cfe58412ed724f45267b2927f9)
private abbrev JBc:=(uD 0x179037)
private abbrev JBd:=(uAB 0x9441436059404020)
private abbrev JBe:=(s 5 9 3 0x421f835)
private abbrev JBf:=(d 59 JBe (uCU 0x3f5f994a118fa26ad6449753c5c24))
private abbrev JBg:=(d 59 JBe (uQR 0x9f67ce61820133f04e1004c044cc409c4f19a8))
private abbrev JBh:=(uCU 0x3f5f994a118da2ead6449753c5c24)
private abbrev JBi:=(uQR 0x9f67ce61820133705e1004c044cc409c4f19a8)
private abbrev JBj:=(uM 0x418c452)
private abbrev JBk:=(uA3 0x7ee1284e6d0009a500ce80177e66c578)
private abbrev JBl:=(jU 6359445 0xfcf11a23da80251a0690012fdb428fc)
private abbrev JBm:=(uAj 0xfdc2509d2348004d40ce80177e26c578)
private abbrev JBn:=(jU 6359446 0x7e788d11e54ca802528690012fcb428fc)
private abbrev JBo:=(jU 6359445 0x7e788d11ed40128d031a5056fdb428fc)
private abbrev JBp:=(uVQ 0x1fb84a13a46900135032a02bbf16c43f8)
private abbrev JBq:=(uR 0x87484a426560612452)
private abbrev JBr:=(uWH 0x1d7bfba2cd8b22f9c11eb1021373c5ea9f040fbf8e7da850f8bc)
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) → False) (r:known c (follow g i true) → False) (h:known c g):False :=
 (choose h i).elim l r
private def bKA:=tree85 d (fun i=>[JA,JB,JC,JD,JE,JF,JG,JH,JI,JJ,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT,JU,JV,JW,JX,JY,JZ,Ja,Jb,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jj,Jk].getD i JA) (fun i=>[(uAQ),((fun t=>jU (t%268435456) (t >>> 28))),(uSK),(uCF),(uZT),(uNp),(uS),(uE),(uSm),(uA3),(uJ),(uOI),(uJc),(uaL),(uAG),(uKm),(uAd),(uAa),(uBh),(uLc),(uFi),(uCc),(uFY),(uY0),(uAS),(uHv),(uaq),(uEz),(uRK),(uBL),(uGI),(uar),(uFh),(uEW),(uW),(uPq),(uMC),(uAB),(uHT),(uBH),(uBb),(uB7),(uF3),(uU),(uEv),(uLR),(uAZ),(uBO),(uDT),(uYc),(uZV),(uAv),(uJq),(uGA),(uDS),(uSv),(uDW),(uOL),(uPy),(uAD),(uCV),(uAj),(uMI),(uON),(uHp),(uE7),(uI7),(uCq),(uaU),(uUz),(uDh),(uY1),(uF6),(uSz),(uNH),(uEY),(uHX),(uNP),(uZ3),(uOc),(uAJ),(uQ9),(uIv),(uBc),(uBB),(uRD),(uHh),(uAX),(uI),(uFb),(uNr),(uBK),(uGC),(s 4 10 19),(uOy),(uAf),(uLm),(uBQ),(uLF),(uKw),(uDX),(uJl),(uH4),(uaT),(uJk),(uGy),(uD3),(uEh),(uK8),(s 5 12 11),(uG8),(uD1),(uAV),(uAu),(uaz),(uAL),(uMQ),(uHw),(uVZ),(uWf),(uBC),(uQF),(uFW),(uFj),(uD0),(uG1),(uMy),(uOX)].getD i (uAQ)) (uAQ) 7 6 7
theorem uClu {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:bZBg x18 x8)
 (r1:bZAz x18 x8)
 (r2:bZAt x19 x8)
 (r3:bZF8 x19 x28 x18)
 (r4:bZCW x19 x8 x28 x18)
 (r5:0≤x20)
 (r6:bZGJ x20 x28 x8 x6)
 (r7:bZx x20 x28 x8 x6)
 (r8:bZBg x20 x13)
 (r9:bZAz x20 x13)
 (r10:bZGw x21 x18)
 (r11:bZGG x21 x18 x6 x16)
 (r12:bZEd x21 x18 x6 x16)
 (r13:bZBf x22 x6)
 (r14:bZBf x22 x21)
 (r15:bZCX x22 x6 x21)
 (r16:0≤x23+x15+x5)
 (r17:bZAV x23 x31 x4 x15 x5)
 (r18:bZMF x24 x26 x31)
 (r19:0≤x24+x0+4*x5)
 (r20:bZBz x24 x26 x31 x0 x5)
 (r21:bZFC x4 x5 x9)
 (r22:bZKP x4 x5 x10)
 (r23:bZLR x4 x5 x10)
 (r24:bZGw x15 x11)
 (r25:bZDj x6 x12)
 (r26:bZAf x6 x12)
 (r27:0≤x6)
 (r28:0≤x16)
 (r29:bZCB x6 x16 x25 x29)
 (r30:bZAy x28 x25 x14)
 (r31:bZBM x28 x25 x14)
 (r32:0≤x18)
 (r33:bZAz x18 x28)
 (r34:bZE8 x8 x17)
 (r35:bZDk x29)
 (r36:0≤1+(-1)*x0)
 (r37:0≤x31)
 (r38:bZCa x25 x7 x0)
 (r39:bZEv x25 x7 x0)
 (r40:bZAy x3 x7 x15)
 (r41:bZBM x3 x7 x15)
 (r42:bZBO x28 x18 x8 x6 x4)
 (r43:bZBM x19 x6 x4)
 (r44:bZCr x25 x14 x6 x4 x13 x3)
 (r45:bZBf x26 x22)
 (r46:bZAt x26 x22)
 (r47:bZHR x26 x5)
 (r48:bZBI x27 x23)
 (r49:bZEY x27 x24)
 (r50:0≤x14)
 (r51:0≤x15)
 (r52:bZEn x14 x18 x6 x3)
 (r53:0≤x30)
 (r54:bZHW x4 x5 x9)
 (r55:bZIY x10 x2)
 (r56:bZCV x1 x7 x14 x31 x15 x30)
 (r57:bZGf x15 x11)
 (r58:bZI9 x17 x27 x7 x12 x1 x5 x2)
 (r59:bZCu x14 x7)
 (r60:(0≤16*x10+2*x14+2*x7+x17+x12+x31∨0≤-1+(-16)*x10+(-2)*x14+(-2)*x7+(-1)*x17+(-1)*x12+(-1)*x31))
 (r61:bZV x12)
 (r62:bZFM x5)
 (r63:bZFM x10)
 (r64:bZEW x9 x10)
 (r65:(0≤8*x10+x17+x7+x12+x5+x14+x31∨0≤-1+(-8)*x10+(-1)*x17+(-1)*x7+(-1)*x12+(-1)*x5+(-1)*x14+(-1)*x31))
 (r66:bZV x7)
 (r67:bZBP x20 x13)
 (r68:bZCu x12 x4)
 (r69:bZDZ x9 x10)
 (r70:(0≤-1+(-1)*x26+(-3)*x5+x27+x31∨0≤x26+3*x5+(-1)*x27+(-1)*x31))
 (r71:(0≤-1+(-2)*x13+(-1)*x28+x25+x18+(-1)*x7+(-1)*x3+x15+x4∨0≤2*x13+x28+(-1)*x25+(-1)*x18+x7+x3+(-1)*x15+(-1)*x4))
 (r72:(0≤-1+(-1)*x8+x28+(-1)*x6+3*x9+(-1)*x14+(-1)*x7+(-1)*x10∨0≤x8+(-1)*x28+x6+(-3)*x9+x14+x7+x10))
 (r73:(0≤(-1)*x23+(-1)*x15+(-1)*x4+2*x9+(-1)*x6+x8+4*x10∨0≤-1+x23+x15+x4+(-2)*x9+x6+(-1)*x8+(-4)*x10))
 (r74:(0≤-1+(-1)*x18+x8+(-1)*x5+x4+3*x9+(-1)*x25+(-2)*x14+x31+(-1)*x10∨0≤x18+(-1)*x8+x5+(-1)*x4+(-3)*x9+x25+2*x14+(-1)*x31+x10))
 (r75:(0≤5*x9+(-1)*x28∨0≤-1+(-5)*x9+x28))
 (r76:(0≤-1+x20+(-1)*x13+(-3)*x5+(-3)*x18∨0≤(-1)*x20+x13+3*x5+3*x18))
 (r77:(0≤5*x9+(-1)*x14+(-1)*x7+(-1)*x15+(-1)*x13∨0≤-1+(-5)*x9+x14+x7+x15+x13))
 (r78:(0≤-1+(-1)*x14+(-1)*x7+3*x9+(-1)*x10∨0≤x14+x7+(-3)*x9+x10))
 (r79:(0≤(-1)*x8+5*x9∨0≤-1+x8+(-5)*x9))
 (r80:(0≤-1+(-1)*x12+(-1)*x28+(-1)*x4+3*x9+(-1)*x10∨0≤x12+x28+x4+(-3)*x9+x10))
 (r81:(0≤1+(-1)*x23+(-1)*x5+(-1)*x12+(-2)*x9+4*x10+(-3)*x11∨0≤-2+x23+x5+x12+2*x9+(-4)*x10+3*x11))
 (r82:(0≤1+(-3)*x11+4*x9+(-1)*x14+(-1)*x7∨0≤-2+3*x11+(-4)*x9+x14+x7))
 (r83:(0≤2+(-1)*x4+x5+6*x9+(-2)*x15+2*x11+(-1)*x6+x12+x25+x14+(-1)*x7+(-1)*x13+3*x10∨0≤-3+x4+(-1)*x5+(-6)*x9+2*x15+(-2)*x11+x6+(-1)*x12+(-1)*x25+(-1)*x14+x7+x13+(-3)*x10))
 (r84:bZa x8)
 (r85:(0≤x18+(-2)*x8+x19+(-2)*x9∨0≤-1+(-1)*x18+2*x8+(-1)*x19+2*x9))
 (r86:(0≤2+2*x28+(-1)*x8+(-1)*x6+(-1)*x4+(-1)*x9+(-2)*x25+3*x7+x0+2*x10+(-1)*x18∨0≤-3+(-2)*x28+x8+x6+x4+x9+2*x25+(-3)*x7+(-1)*x0+(-2)*x10+x18))
 (r87:(0≤-1+(-1)*x8+(-1)*x13+(-1)*x23+(-1)*x5+x9+x11+(-1)*x12+x14+(-2)*x10∨0≤x8+x13+x23+x5+(-1)*x9+(-1)*x11+x12+(-1)*x14+2*x10))
 (r88:(0≤(-1)*x5+(-2)*x9+(-1)*x15+x11+x6+(-3)*x12+(-1)*x8+(-1)*x7+x10+(-1)*x23+x18∨0≤-1+x5+2*x9+x15+(-1)*x11+(-1)*x6+3*x12+x8+x7+(-1)*x10+x23+(-1)*x18))
 (r89:(0≤-1+x0+x27+x5∨0≤(-1)*x0+(-1)*x27+(-1)*x5))
 (r90:bZCu x5 x18)
 (r91:(0≤-1+(-1)*x11+x9+(-2)*x10∨0≤x11+(-1)*x9+2*x10))
 : False := by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (efAe jVlH jVWz jVeX (l jVwe) (l (o (q jVeY) jVwf)) jVB1 (l (q jVwg)) (l (o jVDa (q jVwh))) jVSd (l (q (a jVl jVAT))) (l jVjz) (l jVwi) (l (o jVj0 jVwj)) (l (q (a jVO jVQ))) jVMV (l jVwk) jVW0 (l jVwl) (l jVwm) (l jVlJ) (l jVwo) (l jVlK) (l jVlL) (l (q jVlM)) (l jVlN) (l (q (a (v 6) jVAP))) jVeZ jVE3 jVCP (l jVwp) (l jVwq) (l (q (a jVea jVAg))) jVBo (l (q (a jVn jVBd))) (l (q (a jVAJ jVT))) jVK5 jVBh jVCl (l (q jVlO)) (l (q (a (a jV9 jVAk) (v 0)))) (l jVlP) jVSe (l (o jVlQ jVwr)) (l (q (a jVeb jVAu))) (l (q (a (a jVws jVL) (v 3)))) (l (q (a jVV jVb))) (l (q (a jVs jVO))) (l jVlR) (l (o jVDN (q jVec))) (l jVwt) jVCJ jVCY (l jVSf) jVC2 (l jVlS) (l jVlT) (l jVwu) (l jVlV) (l (q (a (a (a (a (a (a jVed jVX) jVF) jVAP) jVe) jVAv) jVH))) (l (o (q (a jVHq jVF)) (q (a jVK (v 7))))) (l (o (q (a (a (a (a (a (m 16 jVB) jVAg) jVAk) jVT) jVI) jVt)) (q (a (a (a (a (a (a jV2 (m (-16) jVB)) jVAi) jVAh) jVg) jVN) jV1)))) jVDM (l (o (q (v 5)) (q jVFc))) (l jVcS) (l jVwv) (l (o (q (a (a (a (a (a (a jVSg jVT) (v 7)) jVI) (v 5)) jVK) jVt)) (q (a (a (a (a (a (a (a jV2 jVSh) jVg) jVF) jVN) jVE) jVq) jV1)))) jVJs (l (o (q (a jVGU jVL)) (q (a jVS jVk)))) (l (o (q (a jVFU jVY)) (q (a jVI (v 4))))) (l (o jVj8 (q (a jVER jVD)))) (l (o (q (a (a (a jVEg jVEm) jVX) jVt)) (q (a (a (a jVV jVFw) jVm) jV1)))) (l (o (q (a (a (a (a (a (a (a jVdE jVz) jVv) jVZ) jVF) jVP) jVM) (v 4))) (q (a (a (a (a (a (a (a jVAT jVu) jV9) jVn) (v 7)) (v 3)) jVo) jVY)))) (l (o (q (a (a (a (a (a (a jVCp jVu) jVQ) jVHF) jVq) jVF) jVD)) (q (a (a (a (a (a jVb5 (v 6)) jVFP) jVK) (v 7)) jVB)))) (l (o (q (a (a (a (a (a jVcs jVY) jV6) jVQ) (v 8)) jVDo)) (q (a (a (a (a (a (a jVGA jVM) (v 4)) jVAF) (v 6)) jVA) jVD6)))) (l (o (q (a (a (a (a (a (a (a (a jVHo (v 8)) jVE) (v 4)) jVHF) jV9) jVAi) jVt) jVD)) (q (a (a (a (a (a (a (a (a jVZ jVA) (v 5)) jVY) jVFP) jVv) jVAg) jV1) jVB)))) (l (o (q (a (m 5 (v 9)) jVz)) (q (a (a jV2 (m (-5) (v 9))) jVu)))) (l (o (q (a (a (a jVH8 jVk) jVEm) jVJU)) (q (a (a (a jVl jVL) jVFw) jVHT)))) (l (o (q (a (a (a (a (m 5 (v 9)) jVq) jVF) jVo) jVk)) (q (a (a (a (a (a jV2 (m (-5) (v 9))) jVK) (v 7)) jVM) jVL)))) (l (o (q (a (a (a jVHq jVF) jVHF) jVD)) (q (a (a (a jVK (v 7)) jVFP) jVB)))) (l (o (q (a jVA (m 5 (v 9)))) (q (a jVCy (m (-5) (v 9)))))) (l (o (q (a (a (a (a jVFU jVz) jVY) jVHF) jVD)) (q (a (a (a (a jVI jVu) (v 4)) jVFP) jVB)))) (l (o (q (a (a (a (a (a jVGW jVE) jVN) jVAF) jVDo) jVKT)) (q (a (a (a (a (a jVLf (v 5)) jVI) jV6) jVD6) jVG8)))) (l (o (q (a (a (a (a (k 1) jVKT) jVB0) jVq) jVF)) (q (a (a (a (a jVAc jVG8) jVB9) jVK) (v 7))))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (k 2) jVY) (v 5)) jVDt) jVAe) jVAH) jVQ) jVI) jVv) jVK) jVF) jVk) jVHd)) (q (a (a (a (a (a (a (a (a (a (a (a (a jVAa (v 4)) jVE) (m (-6) (v 9))) jVAX) jVAD) (v 6)) jVN) jV9) jVq) (v 7)) jVL) jVNm)))) jVHj (l (o (q (a (a (a jVZ jVAJ) jVh) jVAF)) (q (a (a (a jVHo jVAE) jVi) jV6)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (k 2) jVBd) jVA) jVQ) jVY) jVC) jVB8) jVPd) (v 0)) jVAG) jVn)) (q (a (a (a (a (a (a (a (a (a (a jVAa jVBn) (v 8)) (v 6)) (v 4)) (v 9)) jVCG) jVCF) jVj) jVAA) jVZ)))) (l (o (q (a (a (a (a (a (a (a (a jVCp jVk) jVR) jVE) (v 9)) jVG) jVN) jVK) jVAA)) (q (a (a (a (a (a (a (a (a (v 8) jVL) jVU) (v 5)) jVC) jVJ) jVI) jVq) jVAG)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVE jVAF) jVo) jVG) (v 6)) jVWR) jVA) jVF) jVB) jVR) jVZ)) (q (a (a (a (a (a (a (a (a (a (a jVEJ jV6) jVM) jVJ) jVQ) jVWQ) (v 8)) (v 7)) jVD) jVU) jVn)))) (l (o (q (a (a jVJw jVX) (v 5))) (q (a (a jVj jVm) jVE)))) (l (o (q (a jVFc jVn)) (q (a (v 5) jVZ)))) (l (o (q (a (a jVDn (v 9)) jVAA)) (q (a (a jVG jVC) jVAG)))))
  (d 48 (d 56 (bKA 0xecf0f4fd00110583f0fde995d5cb002555e9620c08f0c82808ce00507f041b0c82808ce00507e0a3e8055c84f620a125100981e02f4f83c3100fc10123f97f12cb0c71ecb26c793410052604295b2c33ed721586ef9502036004752e25645720b05e0afc11fd4630a039a56209c001103cbca20e135241181effa9a68add0004d7aabe977c900bed7210323241381e3f7384a11b40023d69620af20c04efd0010123f97f12cb0c70f6589b0f268200a7a0014aed721383e0af95020360047532e566f20a82e401100d8ac84f6204025160b01e032684844040be0600e29) (bKA 0xf41108311100fc3af83d4f91e20334005f2e25645720b8fe29f133c200a507a084ad08fc285648a4de74120ee2a0a52f83cfd0037caf9c3d14100d94d013509e0f4906280a06194af952168de0a424b00fc65f8fdd2508c671944d1f061e810c00dab2118ce2a0a22f910fd0163d7c7f10f4a101667491a900ce80217f2110be0a3c303f82e7b2c33cf4c410db4c11c991cb5715211f2138af084222fc1e7a509ce9108da900ce80155cdf20f89e32fd0109103a32220b082a220237)) (d 59 (uAQ 0x93424220205f) (d 66 JE (d 56 (d 62 (bKA 0xf504fd001030c1f87e56cc7e57103145000115e9621016e1a0abc0158cc84f6208125140a01ec50045091a1408d13e620715efc5010717f4ff3c7ce05ee1789c8c17767a709794836b63270018682ebc612313341e81ffe5fc63d96180f9fc01e4f1ed0047217882597449328fa0ba1894e103c3031f9fbe63cccf8142ab1e619d011ab12147a5c60c213301701ee0ff0ff7e1636161e84444ea375e06cea48444ee5e210403281901f208040c40a15028046a0150a82ac11408ca02a0a8b0a02a17144841b13f103c30d61f8fd3ce318fc083691e20195013e1310af21312e67187e3f4f38c63f02118fb6e1310af21011e6b0fc7e9e718c7e041b48f100ce801f098df21290e3222f81840615c77211e0a135140c81e0a5a0223) (d 61 JA (d 15 (bKA 0xc450fd00107fcdfcb3cc98301fbc4f00f13e79a0121cff12149ae44508346dfa721c1ae5f8ff4d96180b9fc02f47b3c20472158825970fea0aa1619e0a3f82e7b2c327c034536cf0811cf4412cb8275bf2140aefd00113f3feb398cc302770dc0502c9cc7618c39e461466b04880506c95c612413341f01f3f2fe18f72e1c09cff028548f722f1c18f2298c1972e24c55ca14a1b18e0a3f82e7b2c327c030536c8b8c11cf4412cb8275bf2148af04fd00118bf4fdcf0b9c3eda390d84631e8c4195400506d1586103142a1901e70bf1fe31f0b8fe3743d9e182390ac412d5ea0aa10325241781e0b12f95f4047532e566f20997e5a19) (d 49 (bKA 0x10510fd002ec2f8fe23e163f2b4e100ce80217f20e225221301e0a721100fc6a307d97ea75e0165f5849844d620feb20e9be620a325a11) (d 12 (d 4 (bKA 0x1110500fc362ec87ed7e09ef10e7d9b31da1ec68636499b28651818d98a12c614514281e81fe5fe58f6ec18db9f0e7d3bf64c7dc3913a10424201481e0a5114fc831964dcbfdf566c5a3636e5c11f4ead0a264c7dc3913a151efe4dcbfdf566c597622d18dba03e9d5b1364c7dc3913a161ee7f9e5c4e7b970e3c989a0c6dd09f4ead49a64c7dc3913a171defd007ff63f823ddb1b63607fbee0c518bf9db18539b0d3749a56d6324e18e381adfca15e616613322601e0b19e4d737fb7a8cc6232e2250dae4a71737a5d5884d44a1f5c2e7b212624281d81e7b0291c10044882141104e811020c9ce17) (d 42 (bKA 0x100fc502fe9fd673198605efe02ec7298dc20c7398653583cc36d96c612413301c81e4fc7fcb3cc983013bec020521d19b060839e2091ae0982304dcab21b1ae451831b7f8c07ee78e3c2070feb9169c87eedc1cb2b13a1521e51f6dfe301fb9e397a45a61fd74487eeae93cb2b13a14a0e7aff81b9ebcf8f37e38727017de45f3c87f793747e7971f742ba191fe0a0d) (d 20 (bKA 0x101151c1c45111fc0aef87f4d7cfc7dbf8c0c179f879b90fe5c87f827beeb8cff9c2c1e7075c43a14523342481f3539454d310c3a37c8b80b030cb0cc22a67500a00400d55020b5825048eb3862033d490b2ac2147342c2381e8a4e7fa3e0786edbaf9eefbab2ac2b11d7562108487af5d5749db96d957612849b743d73214723322701e89995fb435d42030d622b218067402d2d973ca213b1e37a4b8ef72ca4d68298d0d02bba2854880be8dda1a2a02129842445150a23d21fb0f9089049a202644c4c442ca468a24380f2ff8a8308a04042828113130a44580d2ee3fe9b7f05f59b166ec306463ec88e590bc5369cc7d964c4cc983419a1c2df0d21292d3135393d4045454900008234642cea28212a82e59f8334ce16211acf032031d82c2233c58e092bfc25157a94280558917167935b850606114261201e2080b23772163b0c104b22a450b7ea3cce9092132ae222a68a53354806a9e4888cc1211d4e8cd30190c20ba8e4254e11247e05a7e90110c2c1211ccc26064b25aa0ca6e930088be864490a6420825ed97a5347e6f78269334f430cf2cbf500fa4eba3c7c380725a5c5b5d3d111e1f220ea3e8b3482c280c4c4424662c6ca0b22e8ffb3d09f233188c08f9908c51a6181ef08f0f419f1ae600cf3118fc6847a146232c2201e0a31) (bKA 0x10c1d0140fdbf84e7d702f9ace3021d307a41f9fa080fb57147a3d40fd07e03f817a14224302001f2538451915118f47f8c5834746c98f043c99b602091257e21236f4d453520e3f9be87a4e4bf8a3e362d83613ab60601847aee5b90ed5b16e4c2312723c887212603322401f307d131751232675a82a52be206e2c8ac82c841aac91608119625995529607499609601e5a2c32c17d3022215216803382f81e2392ff3f31cf1efcff267cdd9761d8cebbb1685a43d7eebba8edeb6cfbb695a4e3a1e8a3a14723322801e5e6f4af34ecdef0da0d14bab712e9dee6cb5d87de5a4d2acbe52e3cf210625282001f311d2328ceca1d8eb500d440405ac22aa348e3daa3a8a82929218b5e5fae5e369e5de63e584716161e2eb10104717baba3a390504727475b21cb4edfe19f8f07c287c197e3f87edf820080adf138adf63fd0ff627e9bf4a1dfe281205394e3390d7214634342a81ee4ed78c6f6c27c03fbcf8f0332f9a06f3ec981fd68c285b362c9a32610e84380df047a16424322681f2617447c1bd32c300981c0a88b243209f5158422a487808b89a19b3e2722b7f755fa2dfd8338318311326270e30a40a44e71e2723ebc307c2756274e32a44a426e72e70e7437ba1a924322e81e62fefc37f003c8f47c3da29ea10ce0a2341e1201effdd3f7b57dc8e0b74b70b7d96f0a2d1f1b4902a7e7456f8dd7c4378c0a452f3a29e2ab57ca6212623382a01e3fffff20c3ffb94051574ffd7cf2e5114275cd715d2b2127241e1a01e0b312d153934fc833d45484541004e1c1ce91e89bc77cc1c0c023b84428643a46689104a5909014a2325423321eb0e0aba2c8129121e590c104b24a450b7f23ccf10b21232eb2795892ede505884276414b21d1134215919528208103321701e4888c61219d0e8cd30190c20ba8eaaa23cc053fb7ff97982fdefe37f0bf8128ec4c705f35f88946e3e668017fd1344d057f58f8afcd7e46802b2894685ff21a903343201e9a928a3b)))) (bKA 0x11100fc505cebf3fd2c36302e7e04d87c413924a292412c3635786103142c1a01e26e7c5f826c5830137c0106622e1810e84290408c50357e21839e517f9b42397371726305381836522fa002f81232019372e527858562fa1c38e3f9a0f338cb861a31783d7ce5c27ad587a1137e0a1052320d)))))) (d 4 (d 61 JA (d 68 JG (d 62 (bKA 0x100fc442cf5f1fd34a1016642e51a900ce8020faff2123cec450ca303dcb2fe3fa6cb0c71cf210364b0401cd4013e098415f215bbe72cbf8fe9b2c31c73c840d92c10073d000f8261bf21506ebacbf8fe9b2c31c73d3464b0401cd40793ec98013f21586e997c7c988044c8ee6f720a3ae44c234f904203345653767f20a05e0a11) (d 15 (bKA 0xc518fd0050ca267cf97e11ecb0c099cf21036cb0c11cf4414098261bf2173be0b36fc167a509ce3c11b4a100ce80155cdf2113de50fd00ca0a3f82e7b2c33cf20d14db4811cf4412cb8275bf2138ae7afd0163d7c7f10f4a101667293a900ce80217f2110be0b4f91e20332205f32e566f20b05e15) (d 49 (bKA 0x11430fc834f91e20332205f2e25645720b8fefc82d27c98f88044c8ee6f72093ee09) (d 70 (bKA 0x3100fc50cb2231f1f2fe4d4a850232cd912752a1410b36881221314bb21852e505c9ff13378bc1e3f1f88c6010619843e81098bd4690288811fe21a51e74fe31ecb0cf3c828346d72ecb2e09b4d5f21250e0b2d513968516500fc6a711b8f8df8a6c5830118e3cbecc8742709e0402024fe2103352a1b01ed11559a0e511f8a5159a4979371707088e9e97904788743d004045caef0f3c21ccff1d604502a2d2ebf69e1000408b4257c4c8ecf1e00772212cef454c45307134d113c4035650672fa7c4f11c471038e2f1fc4ddf2e800e3cbca0080880a14d8c5c7c47ab0ac8f9a29cde1d6c52b069b609187793b8f3f79bc5e2702fd3bc9a43e65304c0bf802984c79db6c91c6000124869a26ccefaf12e9ac378c257bdb920812120c02792ccac0274c2c0c2398e29e531a3a1a22f220cbf5479afabe8659fc48a4123344a0cce2228380c2683019b8b4622822f8caa212534302201f6debc4126a2e6bf7d1f473fb8ee1b89bb252005d19256eb266ecfd63c1158711f002bd6b59468b9a274aefa4f15fbbf944d2d65e23b9c60f90fc921d347df134fb91484618c9f31a367f8d9f5597c64d96182388195d24e4387b0822d0cfc7c9e21ac8e5045ddfc64f450403c638fc34c0d001547880e235241581e5026537da101889784e8d60320cc7e0aeac9a5046781298cd40846ef2a2da50fdd73e0dc0018d3030a04180e304140e01f15454c45695c1d5500bb39d2ee5dd220846329937d66eb478d69211c5e0ae31ef0f74fb793b0e2c58702f47e913ba40205f591025c5c9791d8d02746915a1f44f01383edd1fd24dcb495703909a7434141d029a746710299e511112b232b644e630323aa21c3e2b69c7ce4b78b5ee9a9cb5d370b81c138e49b8cd01ca14a0102b1e8d94398a05250a2242e0af22e5ce5cf7d750bd3595859b9358404230a75d3c50533c298508483e7073b2145242e2201ed15045555d65685e293325d3efd34e5c39f0a2908dd9513f0f11724e1ea3e284ca721b41ef2ea53f07e4bfbc3f47f17e9b2c33c02e7b0822617afc71f3f9c7213aebd2fa74b89253fd3fb612324382801ee2de9d75af99e3abaf31918193a6302026f64619b273f69ec043899bc6182ac1212dad95859e145233a2881edb51a9bfbd32c33c71c82821b691e995813490fb0cf21440eda972ee2fbf1793c7ac38962c97a43588105e5f1dfc8503ee1c9ba1a3feeb3f85cfe3204bf8c890ff871620e335181101e7a5f) (bKA 0x31695100fc5023ff1d7e7fa586c605dc3e182c8ec54139242787c9210314281901ecfe1e7cf97e23f38c0981e87a2103f38c203d3447c2620f8921959e6dd36fc47a509ce4d36942019306556a888d21290e0a8b2af8820458efd0050ca99f3e5f847b2c302673c840db2c304735109026098415f217d7e0b3e393f0200c68238a2308ae215e20e56f516100fc508ff73fbb3b636c6c11f6e3dc632c23ddb2a81a6e934adac649e33c7435a11ea16e616613302501fffcc7f023ded96c3603fcdcee46432fcf6cb61b068dd33536b8c99c470e035bfd057a16623342601e44d1b47b4bb87af230182308c48f0a9902d2566d111e8e28fe41689a2bf221cd5e36e8dbfbd32c33c7023028db2833d36e0a48fb0cf21506ee657de4d8f9602161622f305024566e2390e0602f8606c26331004447f64621f4be0b20fd0ad0451565696cbb82b8321ea55ba7f9118844120478a42198d00476a040206225dca33bc14241220d4f00fa0af3204941514439321252c1132bc820dd3e23d7f69a1a207b0c2ca920e8a819201692b2120e214281681f1ffa3f88a08e8a0688b0801a002b8b1af8811aaf8c7960ef8395793d93fd3a71331311307b044f0a2e1396319579b609578609227cc1276b21846af4af3fc91c9359218924363201efd0ad114456c8feb9ff0c64fab676362606f041fb0f0f49251b1bcfb091e6f65e9e3e943ca125252e2281f00fa0a5041f4ea47aba4ca61333a641290ebf6a77c74e03f01382914f8eab2146232c1f81e70f0bdde9e08e5ec3dcb870369e42b9c8ed5851e26a14891212d372124252c1f01f63f15e398cddf747bd79bc5e45f835c1a3166337c98c7245fdc930c848e3519fc462469a244ceda3f))))))) (d 61 JA (d 62 (bKA 0xc450fd6501b1afc7f93658602e73c7e87b0f2384222096af57214e2e0aea2d3fc179e9cb873e7c89388780f3e800001b14bf210425261801f1104fd0103c78f0990c84f6208125140b81e0a5e0095c84f6208125120981f0044fcb3d7c7f3f094202cc85cb3064280083eb34a221361ec32d6c91ffdfb123304d014f0903202407002472421359024c091b4e04c099923d219f38d30ce22460efc430213c9e9b2c31073c42c992e09107b04156d9b2432165fe8dc0a2285a17846100600a5ee41343282a028340a84a214e5096008a805014ca1d00a5948185de0b00fc30523c73cbf8ff3658638e79082ebb5c36fae13083fd72145ce4ef2fe3fa6cb0c71cf0c0410daec81c5440008dae098563772195bf2f81345a0a1160a0781e0afd0110997c7c988044c8ee0e73020b5aeb65f1f26201132171d1c46c7ae3d20ec7e0a53e45080cc8ee6f7208bee2d) (d 49 (bKA 0x3c315114fc83f1f4fc9a509ce5200bf174a56248560f63e3fdbfd9fce301e07a1ee5f1ea4003c47813b7085f2615e1f12fd0037caf9c3d14100d94d01310be0f4906280a06194af952168de0ad24a0f) (d 65 (d 12 (d 85 (bKA 0x12c3d50511100fc7dd3f3fee7636302771f18164eca8473911da43d09a4bc612313321b01ed1156c3fd6ffc85d71135c7870e03ec8b064cc9801f8000a11f65193572721be8e45616902f2fb1b81fbbef9e4ee5c381e9e7c88b987ba5063c4cc18bb114b321867ef077e326ffbb4f2f0f031f1f1f232a0a36f4b3f4f56326a4a46f22ba1c66e0a3fc3fbde6c58301f1c780f80b1ed920a1cf850a3069903ff28f21a65f14fc82d1696c7e64d7fa1f6759c6303cf1092fa1efa479e1310ac9a1592e450160eebd7fe29f27703171722f8f420b2213f87ad0bedc4b644845627a125252a1e81efa0b1af237fcbc7bd32c33c71c848db22e53d356811e9246c8ba1606ff1bbbdfe9c78e3db2d86c7e373b9190c9f1e396c0e031b930c065b2e313190cafb221e4e43e3ec99e639992721120221e4010c531f80ce2105451c1701ef5bf1f30f8f102423f0268c837f18a018ba35fc0c425201701e21f25fccf8f327088043c0072d82bc16e2102451c1481e2b) (d 67 JR (d 7 (bKA 0x124a83d312d413d3900fc50dfcafe4c7acac2c06f2e6e027822fb1eb480f1703530f0f2b2e27fb57214524302081e9fcdfc79eb2b0b0279737070242533d656160e2e0e860e0e56b8931213f35721ff2e45451535496d4e397150a3924768d0a05c179529fa02ee82042857e2f9e917219f1e2fac43a347e8ccb34d42850a1459351f64c59721694902288d53d97721cf0eb2abc88598f493bfb8e2e0e041e8e782818a61e482606262ade9f8be21aefede4445aed2f30f5969c429911110e23a711f307332e408f249010a4cf747347472216efc3c9d1c2f1e547cf1f0f0c00fe79f979f89807e9c4c0c6cd13d3fd42f212434322081e0aa2cb1443800ce3b0568a9a5405420c4542106deba9a92f5bbf5f6ea020c59934187e6be0c4cde7e00c4351e1501f143c4530fc83610032fa47473c5393a00a2917496a2ec7c5e189a7618989a16ece0a6585b0210717102210088902a7713cc46eb8381d10215ebe923fe7c7e8aefc7c3c47f3c28289c1df3c5d3c1c1d87ecbe07e28a87f0f68701eeae4a3bfdfe67e26db10ec10806a9e00309b600e3341e1401e3fb6069e4e2e0e3e8e760a36a41e0a2a2404086ba2f8f64a818e9e31) (bKA 0xd03d516900fc50e0ca7f91fe0379a9cb87013e78f126e011d7223c87a3240881716609e81f808f023a16424362581e60cafe4fe785464c180bc73c1013124cf3201d0900041704c102765c4ad2124233c2181e45256c9384987a2e60667f8f0e02b0764f83cc09317003b848003c4926c729cd0a26a1ffbf6102fa7f14e4c5831e08da51adc12e568bdfa80a334221381e263e9fba4a1389a270b8bb4316647184a2117ae0af2db22503d6cffb97719c6303c1f050a43d411f22e81e3c1352279c289a17f9efc63ebf811c02f32c33c7409b00ad64a07aa5c90bf0660dd05e02b815a14324301f81ea85fbf09bfe7a4b0582c16370b9085209188a822224b9514421128091249338257822178f506a6fef4cb0cf1c720a083da691e9958134915f21383edb22a83d14452cfc835c53bca6fd3cbc3cfc7cf786061b968b91a19fad9e15c67bcb130f585ae25a1f77e3ffd3db658678e7b08534992a419fca3ccdd38822cd553aba21976f2f40d0f04a5429b163d47802203d10203f244a7f894664812221998e27ff3eb97f2e1cb870293c7a1425c1971eebc4974684498a12764c0be121df5efd6fa777e03831d4e7afe0318c5b8ee1f9c60106351a1601e3d14fc8351a9bfbd32c33c71c82420f699619e9958134915f21440e272cbafdd0f4783d3e1f0faa83d4a8e92b801f28ac9a1674e7ffbfb62e73c32c33c71c83051e7e9b5db827553e7e7f01773f2237)))) (bKA 0x110a83d3c516c4fee7fa95e3e09c62709c7713ce85b8f62b1213cee4922884f3a3ee2b86104142e2101f14fc823f3d3f63f18b063c7881409992021d08716a111514ae167ffbfd72fe9c5c61d3037c989817e9c1897823c20b6c3a614e1b270f18d8d8f10fc60c7230616615322781efd00ceff5fdcec6c607dc7c0b814169d8d8c873d214656120a1f4bc610313381d81e0afd5ce4f53fa6994c26271399c888436594c1605139314167c4262214808c721f7efff0f59dde078e737cec9faf14e242ce338562106351a1601e4a3d5100fc50cfe53f958f4ca613019e4e67015e085f303a4d1c1f138fac3e1f299711fe6ab216624302381e53f1ffcacf4ca613014e4e67010e08845481d2653098684e7c21a0f94d71131108fd2ab216623382781e507e9dfe3160c78f102813324043a10e2d4222a28ae14fde3f4eff18b063c788120998b06043a10e2d4222a28ae15fce0b124a5221)) (bKA 0x3d00fc6a720a4a07))))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,⟨r12,r13⟩⟩,⟨r14,⟨r15,r16⟩⟩⟩,⟨⟨r17,⟨r18,r19⟩⟩,⟨r20,⟨r21,r22⟩⟩⟩⟩⟩,⟨⟨⟨⟨r23,r24⟩,⟨r25,⟨r26,r27⟩⟩⟩,⟨⟨r28,⟨r29,r30⟩⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩,⟨⟨⟨r34,⟨r35,r36⟩⟩,⟨r37,⟨r38,r39⟩⟩⟩,⟨⟨r40,⟨r41,r42⟩⟩,⟨r43,⟨r44,r45⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩,⟨⟨r51,⟨r52,r53⟩⟩,⟨r54,⟨r55,r56⟩⟩⟩⟩,⟨⟨⟨r57,⟨r58,r59⟩⟩,⟨r60,⟨r61,r62⟩⟩⟩,⟨⟨r63,⟨r64,r65⟩⟩,⟨r66,⟨r67,r68⟩⟩⟩⟩⟩,⟨⟨⟨⟨r69,r70⟩,⟨r71,⟨r72,r73⟩⟩⟩,⟨⟨r74,⟨r75,r76⟩⟩,⟨r77,⟨r78,r79⟩⟩⟩⟩,⟨⟨⟨r80,⟨r81,r82⟩⟩,⟨r83,⟨r84,r85⟩⟩⟩,⟨⟨r86,⟨r87,r88⟩⟩,⟨r89,⟨r90,r91⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKB:=tree85 d (fun i=>[Jl,Jm,Jn,Jo,Jp,Jq,Jr,Js,Jt,Ju,Jv,Jw,Jy,Jz,J0,J1,J2,J3,Jx,J4,J5,J6,J7,J8,J9,JAA,JAB,JAC,JAD,JAE,JAF,JAG,JAH,JAI,JAJ,JAK,JAL,JAM,JAN,JAO,JAP,JAQ,JAR,JAS,JAT,JAU,JAV,JAW].getD i Jl) (fun i=>[(uCd),(uF3),(uBJ),(uAj),(uE1),(uAQ),(uCU),(uHh),(uVP),((fun t=>jU (t%268435456) (t >>> 28))),(uC4),(uFY),(uO),(uM),(uFI),(uS),(uBQ),(uCq),(uBA),(uB),(uDL),(uCW),(uSz),(uAL),(uHv),(uBK),(uK4),(uAv),(uFi),(uJa),(uBL),(uAA),(uUr),(uSM),(uIv),(uBh),(uAS),(uEX),(uAk),(uCD),(uHy),(uAf),(uA4),(uB4),(uJB),(uAD),(uTH),(uAo),(uFa),(uCY),(uI7),(uHx),(uLG),(uTF),(uaT),(uQW),(uFA),(uAP),(uJ),(uR),(uGp),(uOX),(uLR),(uC5),(uAX),(uDW),(uFW),(uBr),(uA3),(uZU),(uCz),(uML),(uBz),(uAu),(s 3 10 21),(uGD),(uLF),(uCn),(uTS),(uMS),(uPl),(uBi),(uEL),(uCI),(uMI),(uQU),(uCB),(uNq),(uWI),(uIY),(uHd),(uN0),(uD5),(uGt),(uL7),(uOK),(uSm),(uSL),(uHF),(uTR),(uAw),(uHp),(s 5 10 13),(uBc),(uYl),(uOh),(uTK),(uS0),(uZw),(uAe),(uKE),(uHG),(uE5),(uES),(uWE),(uH4),(uQF),(uDC),(uVI),(uKp),(uJF)].getD i (uCd)) (uCd) 7 6 7
theorem uClv {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:bZAz x19 x8)
 (r1:bZAt x20 x8)
 (r2:bZF8 x20 x30 x19)
 (r3:bZCW x20 x8 x30 x19)
 (r4:0≤x21)
 (r5:bZGJ x21 x30 x8 x6)
 (r6:bZx x21 x30 x8 x6)
 (r7:bZBg x21 x14)
 (r8:bZAz x21 x14)
 (r9:bZJ0 x22 x19)
 (r10:bZGG x22 x19 x6 x17)
 (r11:bZBt x22 x19 x6 x17)
 (r12:bZBf x23 x6)
 (r13:bZBf x23 x22)
 (r14:bZCX x23 x6 x22)
 (r15:0≤x24+x33+x4)
 (r16:0≤x24+x16+x5)
 (r17:bZAV x24 x33 x4 x16 x5)
 (r18:0≤x25+x0+4*x5)
 (r19:bZBz x25 x28 x33 x0 x5)
 (r20:bZDS x16 x26)
 (r21:bZQV x16 x26)
 (r22:bZDW x16 x26)
 (r23:bZDj x27 x9)
 (r24:bZAf x27 x9)
 (r25:bZFC x4 x5 x10)
 (r26:bZKP x4 x5 x11)
 (r27:bZLR x4 x5 x11)
 (r28:bZGw x16 x12)
 (r29:bZDj x6 x13)
 (r30:bZAf x6 x13)
 (r31:0≤x6)
 (r32:0≤x17)
 (r33:bZE2 x6 x17 x27 x31)
 (r34:bZCB x6 x17 x27 x31)
 (r35:bZAy x30 x27 x15)
 (r36:bZBM x30 x27 x15)
 (r37:0≤x19)
 (r38:bZAz x19 x30)
 (r39:bZE8 x8 x18)
 (r40:0≤x31)
 (r41:bZDk x31)
 (r42:0≤1+(-1)*x0)
 (r43:0≤x33)
 (r44:bZCa x27 x7 x0)
 (r45:bZEv x27 x7 x0)
 (r46:bZBM x3 x7 x16)
 (r47:bZBO x30 x19 x8 x6 x4)
 (r48:bZBM x20 x6 x4)
 (r49:bZCr x27 x15 x6 x4 x14 x3)
 (r50:bZAt x28 x23)
 (r51:bZHR x28 x5)
 (r52:bZBI x29 x24)
 (r53:bZEY x29 x25)
 (r54:0≤x15)
 (r55:0≤x16)
 (r56:bZBf x0 x26)
 (r57:bZAt x0 x26)
 (r58:0≤x32)
 (r59:bZG3 x27 x9 x19 x6 x17)
 (r60:bZHW x4 x5 x10)
 (r61:bZIY x11 x2)
 (r62:bZCV x1 x7 x15 x33 x16 x32)
 (r63:bZD5 x15 x33 x1 x7 x16 x32)
 (r64:bZGf x16 x12)
 (r65:bZI9 x18 x29 x7 x13 x1 x5 x2)
 (r66:bZV x13)
 (r67:bZa x12)
 (r68:bZD9 x6 x13 x27)
 (r69:bZV x7)
 (r70:bZFM x11)
 (r71:bZJV x8 x20 x13 x4)
 (r72:bZEW x10 x11)
 (r73:(0≤(-1)*x24+(-1)*x33+(-1)*x16+(-1)*x5+(-1)*x10∨0≤-1+x24+x33+x16+x5+x10))
 (r74:bZJV x23 x6 x13 x5)
 (r75:bZB4 x14)
 (r76:(0≤x19+x4+4*x10+(-1)*x16+x12+x6+(-1)*x27+(-1)*x15+x7+2*x11+(-1)*x24∨0≤-1+(-1)*x19+(-1)*x4+(-4)*x10+x16+(-1)*x12+(-1)*x6+x27+x15+(-1)*x7+(-2)*x11+x24))
 (r77:(0≤(-1)*x5+x29+(-2)*x19+x33∨0≤-1+x5+(-1)*x29+2*x19+(-1)*x33))
 (r78:(0≤(-1)*x4+x5+7*x10+2*x11∨0≤-1+x4+(-1)*x5+(-7)*x10+(-2)*x11))
 (r79:(0≤(-1)*x19+(-1)*x8+x16+8*x11+x18+x7+x13+x32∨0≤-1+x19+x8+(-1)*x16+(-8)*x11+(-1)*x18+(-1)*x7+(-1)*x13+(-1)*x32))
 (r80:bZHy x27 x7 x9)
 (r81:(0≤(-1)*x8+2*x11+(-1)*x13∨0≤-1+x8+(-2)*x11+x13))
 : False := by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33)
  (b 41 (b 20 (b 10 (efK jVee jVW1 (l (q jVlW)) (l jVlX) jVCU (l (q (a (a (a jVW jVy) (v 8)) (v 6)))) (l (o jVDB (q (a (a (a jVx jVa) jVA) jVQ)))) (l (q (a jVGd jVAi))) (l (q (a jVx jVAg))) jVef) (b 15 (b 12 (b 11 jVeg (l jVeh)) jVww) (b 17 (b 16 (l (q (a (a jVf jV0) (v 4)))) jVW3) (b 18 (l (o (q (a (a jVp jV4) jVY)) (q jVW4))) (b 19 jVei (l (o (q (a (a jV9 jVu) jVGn)) (q jVej)))))))) (b 30 (b 25 (b 22 (b 21 (l (o jVDb jVO3)) (l (o jVH2 (q jVV)))) (b 23 (l (o jVH2 jVCv)) (b 24 (l (q (a jVX jVAF))) (l (q (a jVIs jV6)))))) (b 27 (b 26 jVek (l (q (a jVDL jVKV)))) (b 28 jVel (b 29 (l (q (a jVc jVEq))) jVem)))) (b 35 (b 32 (b 31 jVW5 jVE3) (b 33 jVB2 (b 34 (l (q (a (a jVen jVB3) jV1))) (l (q jVla))))) (b 38 (b 36 (l (q (a (a jVa jVm) jVAe))) (b 37 (l jVlb) jVBe)) (b 39 (l jVlc) (b 40 jVSi jVCl)))))) (b 61 (b 51 (b 46 (b 43 (b 42 jVKv jVBh) (b 44 jVCZ (b 45 (l (q jVld)) (l (q jVle))))) (b 48 (b 47 jVNx (l (o jVlf jVwx))) (b 49 jVW7 (b 50 (l jVlg) (l jVRM))))) (b 56 (b 53 (b 52 (l jVlh) (l jVeo)) (b 54 (l jVwy) (b 55 jVCY jVCP))) (b 58 (b 57 jVVl jVcB) (b 59 jVDO (b 60 (l (o (q (a jVGC jV6)) (o (q (a jVKs jVAF)) jVli))) jVep))))) (b 71 (b 66 (b 63 (b 62 jVSj (l (o (q (a jVNw jVDR)) (q (a jVW8 jVFC))))) (b 64 (l (o (q (a (a (a jVAX jVC0) jVe) (v 7))) (q (a (a (a jVM jV0) jVr) jV5)))) (b 65 (l (q (a jVr jVDu))) (l (q jVwz))))) (b 68 (b 67 jVCf jVCd) (b 69 (l jVw0) (b 70 jVJs (l jVSk))))) (b 76 (b 73 (b 72 (l (o (q (a (a (a jVCp jVS) jVk) jVY)) (q (a (a (a (v 8) jVl) jVL) (v 4))))) (l jVSl)) (b 74 (l (o (q (a (a (a (a jVp jV4) jVr) jVE) jVD)) (q (a (a (a (a jVIG jV0) jVc) (v 5)) jVB)))) (b 75 (l (o (q (a (a (a jVH1 (v 6)) jVk) jVE)) (q (a (a (a jVU jVQ) jVL) (v 5))))) (l jVQh)))) (b 79 (b 77 (l (o (q (a (a (a (a (a (a (a (a (a (a jVh (v 4)) jVDo) jVr) jVI) (v 6)) jVm) jVo) (v 7)) jVAH) jVp)) (q (a (a (a (a (a (a (a (a (a (a jVF5 jVY) jVD6) jVc) jVN) jVQ) jVX) jVM) jVF) jVAD) jVf)))) (b 78 (l (o (q (a (a (a jVE jVd) jVAs) jV0)) (q (a (a (a jVEJ jVw) jVAt) jV4)))) (l (o (q (a (a jVDQ (m 7 jVB)) jVAH)) (q (a (a jVLD jVMR) jVAD)))))) (b 80 (l (o (q (a (a (a (a (a (a (a jVi jVA) jVc) jVI9) jVZ) (v 7)) jVL) jV3)) (q (a (a (a (a (a (a (a jVEu (v 8)) jVr) jVKS) jVn) jVF) jVk) jV5)))) (b 81 (l (o (q (a (a jVm (v 7)) (v 9))) (q (a (a jVKs jVF) jVC)))) (l (o (q (a (a jVA jVAH) jVk)) (q (a (a jVCy jVAD) jVL)))))))))))
  (d 62 (d 52 (bKB 0x1085919200d1c3f183f8920864a2c8e7840026f52f920100be131c3f183f8920864a2c8e78002426f52f960108be121a39282c66fec83260cda3000118f3e0459c107ecfe1457e0148ae33bfd8ae2e570b9dd2e0a0525c45f62f858dd068f73f71395c5f012534281e09e2b298efd28a88e929a878f8024b69fb780e88e2a51111519200c7cbe20100800a8e4649c427f8a00d87f1c22121b282c391f7c266a5089a45b0005d02e80b5e669794ac581383e3238fcd614846f28003787ec620af00d06e322b00ac8494427a0605f15191d200c3f083f04da48219c24ca61c19e7204f90f1401284e221a12382df83c5290934e5000ba31f949864e9710af01183e7e1734a424f394002f8c7e8f4f9710af01082e3f03c24920a238a000a8678ed27aa37e01081f0082a884808c82c00800e0a023b) (d 72 Jo (d 21 (d 69 Js (d 20 (uO 0x834) (d 67 (uM 0x408d455) (d 68 (bKB 0x1191c0cd44d7e10ff0367b4c30173d915809c1e8724f1f8124a4ec07f960189ce382c3f843f8367b4c31c7a246040a1e80ba0f1f0024a4e8026103f1601a9be3f97f03ef2c300f788f8081cf01761ef4d3f01020ff20f0179aefe30fe0f9ed30c71ec93810247b02e83c7d008253b0098575501999e6ad44c5f8171feb4d30c05d7e01f678419e7a65b30fc2f701518e625a122c38d44cfe0b8534c3268f00a08b91c7f249a313a009a495f01517efe0b8534c3264f00908b902e7f249a3139009a495f01597ff83c5290934e1200ba31f949864e9710af01183ed44cfe171158ac64a0f803422c9c7e1f3626804a6f81396efe171158ac6490f803222c82e7e1f3626404a6f81416e3f03c24920a2382200a8678ed27aa37e01081e38d44c45240cbd304a52fe0f81e0fbac64f1f8849580f3c3c0e5c3dcfeb52958881715ffc3e0f0f9e5cd39f225e07b8781eb0f3df972c59e88c440e213321a89e420cbf83f3d5ab164d10070c1898f303f3c5e39b2e279d00174c98f9a1781c12f3f83f9f53531326e42070c0c231eb02f9e2789332e23cee02274c4c3e342981f11ebc45252d300c4b6bcdf94bfdcdf0fbe7dc3bbd45a458458699f459881c3978828b8f6f93c3993a38808808bfa9b1105104df4df38756b0189243a3389ff4b85c9f32c348f10975a1e97b8e47c8000c215cf01514e189eadc9ba711f11e3ccd4c4c1cf2abe6580e8e4df327d75cde8df2a8c0c0df98987dc5d7338105233c2889ea1a010c0393e420cbf83f3d5ab164cd0070a1898f30473c5e39b2e279cc0174c98f9a1781c12f3f83f9f53531326b4207090c231eb03b9e2789332e23ceb02274c4c3e342981f11ffc1f03ed6327a0a24ac0b9e1e072e1f3e0272958881510e3f84e0bcd30c9d4c904bd1c83c12c81e273d2e52013f0168ff035ab44991b94a40890540a8ee41) (bKB 0xd51c2d28391844267ecfc988877a94909132f32906064e813211e8215d57d33084857301caae0cbf8e2fe13cf56ac58179ee50ed8fd1ee08f00179e2b419bab2e040b8ae1381e92e4cb2c245f7ce202ea482260d28104b815214ba268f8492495d015a9ebb180c4d1f925fe14cd1562ac58239d61916112c1d05c7b8f67560890001c05d859012514302189f7f1e17f05f0e56561602f7627f0444267604762f627ef604860060a275e01e28e4cb2aa4507df1800ba9208dd280009834054d4695a55bd013a7ea3089848404a46244624924ec022320e26f0929180c4c5f88ff05d0303158c0b9d062b0260e4e3f1f3a80fe170103142c1a09e389afe63f86c8303158ce3a0c9c050191d02e7e3d750090ad1680e314301b89e4c5f9c3fc63da6180bafc026513c000f390760f800d84e08817a5e3892ff3c3fcb1ee9c38f2fe05093122f0401f3a81d89314000dfaf019a4f24384cbc0d3845308a7a827f3a459ac66f01425591e4878955b75c26a4fa87814a3e5fc742f2d58b1b704604170e5c8bc442f9d0c84e140fba1b818a2f7f1d0bcb562c6dc118109cb9178885f3a1909c282b1b810425281a09f3538bd300c448a82fc2637bf8f9c2693098dc8c60313c26533d84d4e93130d0c6430f9eaf0126252c2089e7a2c6efe3a1796ac58dba2049cb9238e85f3ab9222b1b810425261989e0df246229511b8b949650e08adbae4380f21e3c14320080695cae6f6d78a00c20f2e4240bc488496071fe4cf1eff2c7ba70e6fc091024c4f903e7503b1262380027f0171eef1eff2c7ba70e6fc0a126245e0803e7503b1262380027f0179ee422a02131d180c6a5b08382cfcc250a423784801bd0328789620af00f9defcd614846f09003787ec620af00d06f28722a02125d))))) (d 74 (uAQ 0x96203220516c) (d 66 Jl (d 76 (bKB 0x1151d182c7d7df7863dd3871e4e009d74764cf810a0c9932e4999bbf01939e391124442c28fdf9b154d4d0d2ed132d080837b4c1b01234c0176d4e4e57b01a38ebc5052182d7acf7d874e1d313dc2040e743914fd11dc49273c452b4890f306b9181d37edd0fa8f9cb874e7c1020625e18f41f45f78e21f7c31b1448c8151f00e303361f09e5fc742f2d58b17b0e6c4084e5c8bc742f9d2ed4282b1b81736e2c37e5610a7ac07e09670511d9cace46726c65bb9c84c82646c7edd0f019ce0ea4eb50f01d478de9093f64aa51528ac67381ca24343409e7f4beb6fea9912b9d6bac759ba73d61c03813ab24872ad0ebc6b3ae5cac8fa4b3f969c1382b1d7818824322b09e2d47e67862c9874e1c59340375d1cfcff268c97c9fff016b5e440c2c58bde2fe58556ac59ea6d588109ca917bc5e49b3e0b3ea9da850ffaf01ab4f51f1fa7151111f131033107074f31223a0223cf203e263f12715d5d562b81e11ea7bf037065a5a1ac273a1010c3763702267c387fa9a5c5cae3701a33f2538bc507a18b939d5be0e033584d2613079f4c20100f94c3e6e751bfad7690480f3c1e5ef01fb2e6f8e55f86460605f666608081e361e268e56a68e60375648486e0eae01cb1e3f81e671ac65f588491e1e78781cbecf529588813b0e43d3a27df1f0f271353132f1530a0a564f166e5ee429fef99e5252b2781d2fe7fafe0bcb262d58b0e4ed5860c4c9abcf178e6cbfb733ac98f9a1781ba4e2cd44c58567c7f9c6a3119ed21c104f07a71911e82447cf904fa4d7da4427daedf7c3e457814623322489e49c7e047032894422db1882814c23b11d0ce82e78a44a8547180c44b0125032e2009e677f03f06565616c2f04200ea606762fd636aec067656ae2f0192ee91f1f0461a85020dc882204d88cf11c63ecabfb567cc19138189eefe714d0d30cbb4c208df20f4c81ed9b49300db0c89815ade2d2437e5610a7ac07e09673f3959c8ce4d8cb773909904c8d8fdb4692339c1d49d646937f1a208de9093f64aa51528ac67381ca24343389e0c583f44cbf9d5450d54cd0414e963411731641443f53a0fd28be27600e323381e09e43060f412b805e072ce587b0fa4400452362aa32634e2607a43f500a124321409e43060f412b805e072cef2f9f82799291b5b1b47b0c0c364fa223791223a21e23a3473f70b2c4f024e37820abeca123a3f) (d 69 JAB (d 68 (bKB 0x11d180c444f887f98f5210134c1603d47a6c38120211982dd7ea0102242e1989ed44d1f8d17f911eb4b0b023ae298226a4237253707480525245627f85001bc1e2c383f8c3f9c7b4c31cb8b8102498ba0f051009255826103f5501840eff3c3fcf1ee9c38f2e2f0509b17a27c2a30241989320080dfa701a24ffcbf8e1c993061d58b3a82e50f062451f676a81352e0163fe7d1f41c0a042e04e0f08b0500a1161e0f89ed44c5f8e1fe99a3062cbb802628cb82025cc2122cc1fca80161ee625a2c44396447e5e05e5910a08a850a4e1289126ec7d9bb323c238c23ad5abb01bbee624e1e3832200481028888204ccd8f64751e946f60153de3850d44c677f03f065656168c22f042e0ea602f62fd6369ec049656ae2f01a33e677f03f065656168622f04280ea604762fd6369e6049656ae2f01a33e277c13094504888b10802a02d8bd0c9eac52b8b0143ce5911f5bc05e5910a08a850a7d4489360ecfb3766478475e1023ad5abb014424302089ecad4384c0c44db7f05651416ac59f00e183134047e78bc7365f958174c98f9a1781a24efe059109358cf861130879e1e072f2b09ca3e848881510e0c44db7f07e7ab562cf807021898f30673c5e39b2e27ad01874c98f9a1781b24e7f05c0f71ac67c517413a10fb20f0bae08f960378c8981695f02b08c865e40424094093be383f9c53434c33ec904df20f04b207b7e52013f0133ae3f9c0da2634c33ec904df30f04b307d7e54113f0143ae1233) (bKB 0x1180cd44c5fd7fcb164c3a70e02f5c47049da13e3fc00432fc5fdaf017cee382cfebf9c52434c31cb8f8102c98bc0724b21b826103ed7016ade9a3fd7f9e24a874e1c797238284b93179fe50cbf1262ae488e018cde7cbe20100800a8e0849c427f8a00d87f1c444f843fd28a2080993a1921e51453313e965ed4013cced44cb22c38c2aa3f8e0fe19b260c3af1664888b820078e20876a00309a11017cbe5a131c58500a440c382c30211e0a31984608c6140529118c19184240520b188c109427a461acae187ebfacf95520418132c2b02a6d1e8b23e891320489a0016c9e3ebf53ca5000409284c14623c291e820c008961348e3ebf53cb14c004b5b010e623e87a15cb610c7e382c64d13cf4202842b324212ace3f225353e4c5ca4fe8481646e72f3e7f0c12c30d73530c33573c7f28b947c98bcd33f50a81840e73c7cfa6c12c30d73530413573c7f24bdf262f09d750a8170fe0dacfa1a4a3e48e8002a3a68c5b7e60e45e87ea94847ab28f52499f913da742cd9e84811c4f0c5044382cf2fbf4227e542d2c2c1cfac40409cd4c805c041c0d003c791eb33b7105057701fc3e0c8af2f5fc5f827935313073f310102b5b2279b427852b263535623d0503eb42d81f11e797df8733f2a1696160e5ce5620204de9eae49ed8091eb33b7106f701c38e382cba0d3883fc63cce358cd9f7000e4cb9e3cfd3b77f420fe8781483e43f3485211bca000d8b1faba840fab00fc2ea29311ca8038dee21243))))))))) (d 52 (bKB 0x1091d15282d2118f23823ef951092095552000574da21fa495d010cfeea1b2118f2383f3585215ad20015ec620af00c06eea1a2ad2120217) (d 69 Js (d 66 Jl (d 14 (bKB 0x11d29384519200c2fd7f9c7b4c30177a0b9cb1f4d93c008b0492d9b6f57016a5e5faff4cd183165d5a31ea8d1812e6909126ccdbaaa0159ee1ad44d66ff166e4e0e5e5e22240482603e2234062ae29e00409fe01833e337f1cd93065cb88100599f1ec55c256fe011d5e21ef90f202a91bcd6e6f00ad4f2118d40c3fcf0ff3c7ba70e3cfaf1e5c79937267c2a70641dba20488d89e701b53e4d0afe70fe31ed30c73d7210264b0403cf4086609857d7015ade0d02fb7da6ff19a4820533aa000c0b78ec3382c6337e010234281709e1a0c45f9fac8f3f58d0f8b99c004611e0228086dbbfa135e85816d2efcf699e3da61aeb8e58f24d927800160926dbbed3575501751ed44c3f3da658f6986bae410013280079e8106dbae09c56d7016a9e3f3da658f6986bae4204c9608079e8106dbae09c56d7016a9e3cf218f202a9379af6d656500c50e2a1227) (d 71 Jn (d 21 (bKB 0x510d20fc2d280c443f126dbeeb18c8f622dc2121f263df24c4bfe5a52fc868175be3f126dbee718c64bb116e0018f9047bc4814c4bfe5a10f898680c2233c1d09ed51abc197a4003266f361f6e43e500cdae2a440d22f923b79151123af00563d65d7443f4381059e0c5f8648ec7db362c58b24754fb0408c9ea98bc34a9c923fd55a244fea1581dd8f12442c0cf923b7b51123af0056382e225d7443f4281157ef923b7b51123af00563b26225d7443f4381157e0d223fe1fb7f0467af1e3c8fd7f0e1cba31fc6c4bf5fa82020fba2381a4de0cf89cdea518424f5d1e9b0e04808425d7859ea01356e2cd51a3f29e5fad30c33c9904000d91fcd26083d594103f5701629f121a811a8aa038df068018ce27) (d 74 Jq (d 76 (d 3 (bKB 0x1391920c3e7c633c61ed30c73d0a8cb2b2796892490c6d7014e5e1a2c4544583d5efd3b562d0bcb247ac4082763d48bd353e4cfd93b50a4823f01ab9ed5c798fd6341ebe211352021e98729f174f52958581510f0c6844e02420244464384c7c246474c01064f7efbfe74434c3053bcbb082360b9fc9268a660b9ca495f017e3e450cfe13def9713531344f5e614144e8c9f19c9dc7a79a5251f3a2b81a62f10593d413aececed5248df4436103270bd0cae00ae1f332b42e2eced3cec323bf1823b01966f0740c77a00ce0f4b4340593ae3332aafdf7ff274b84d261304cece5d3050288e4fb1f3a31d9f62725228f8eab0166242c2189e2cd44c3fbdae45dfd71d0fc3e92824c9e08fa503c94dbee53cb3fd0f819dfe4bd7309891de2784e09e27c4b1c2265c40dd224f99112b645446ec04b9f5efb2278104233a2509e3cf218f202a9379b1b6d643e500d5eed44cfdb67a61a61ae40e4120abeddb9e0826513ed7013a7e3f6d9e986986bae41009b63fb76eb826513ed7013dde23f572493d57e265309913711ecc4402231493716451e091541f1ae4e4a014d960b253823dce37) (bKB 0x2d211987cf8c678c3da618e7a15196564f043c92490c6d501565ed53d6a4d4595719cbc7be9f0fafd7e030395c2e4c71e21fc782042e14958e4d74b9f048231020eef62a3be133f58d0b8598145d05cf167aa32b823e51f4a05816edf5a1b3d4459413b2118ce7ce7bc32c300f21e111559a49a21e1145344555d05920f018eceececed529e470eae0e19e4ec3c9e2649287daba00e3251e1389f332a1a510d20bc195cf7f88d7f28eb8e192369fc20832c335323aaf491feae923c82b9181c6be3e7bfe27b1f66a62689eccf9830303998399a64fa6bcc95ff33d64c8c78c0d7278216ae9ef1ebfc33aff8139ebc78f233ae3fc1834a9c98ce0172fe4877dcb9a3562c81fe9e1ae20a7ef27ea79feb9ff1f4868a08ad380c325181189ed44cf6fac62620c273082728af00be8f0d412010e21201992e24311a9000de7e60844304c030ec094059082272449530010e6e2f)) (bKB 0xcd44521197a2d733c192d0cf83e9ffddcbdf3b8769d876279ee5dd8401003e1393e6fbabe6aeda4090134e5384e88b82478fe347c637a3deb9000618e57d1e7a081fe61177f78acfaf9f4a59edc62020291228a4a36a2ea5f7c2421e686d14301af6f0d7e7bff4e59f2709a4c2609f672e9848240f04fa789d4ea709a9cdb6ace792490f1c0e89fa7025f5e50f2efc49f122c7e51b00319c2948128e3e101e856801674f421b384d19211f8d17f911eb4b0b023b757110226a421e53707480525245627f85001c73e1a2c5fdf26a1ff80dcf50654282bed9750c18b9305718b049c98224cc15cc98fea8014424382389e5fb6717f971eb4b0b053b72eb02022726239f7073e766239722423ef5301dc1f21182c3f8c3f9c7b4c31cf5c3010249b20f051009255826103f550181be5fc38bf971eb4b0b17375722422726b1f7073e7562262423ef5301aefe2c20fdfc99628fe049cf5c1e570b83bbb7975c2424298f4404fe605e3df2c02ca2ad1088057d2290fbea90186243c2d89e3f6c87f8133da6181bbc792c8287801f3f828134ac0002e72103f1601c72e1b7ef93928e7c83322513ce11d91e66999a849c4466214284e5df33dd1ee01df1e4519217a1a2d723f3585215aca4015ec620af00c06f1921021a47d0e0a016244e1e14c998500a1151e0f89f2118d44d0a2c3f9c3f8c7b4c31cf5c840992c100f350259826103fd7016c0e3f9c3f9c3da618e7ae42036c3f968e04c203fd701470efa2cd53d6a4c445945723474fa7353134238c223a42e0e2711e8223a6837253ec4426e4e57901d41f627df05c094242d7821562db8a7c8a7294ac581202e2260ff2c7ba70ebd41124089896207c981822ac4b062e9cfb2f01a53f8fbf9f1eb4b0b57572220072e31b41172e10929566031eb4b57701ab8f5a453d40593b0cff4fe13def971353130f24f5e614144e8c9f19c9deb9a5251f3a2b81befee2ececed8343f3cc0316d039010756f400c2451a1009f4b332b43091f98f5215a128c49fa717892220f89b01102e1a5d))))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,r16⟩,⟨r17,⟨r18,r19⟩⟩⟩⟩⟩,⟨⟨⟨⟨r20,r21⟩,⟨r22,⟨r23,r24⟩⟩⟩,⟨⟨r25,r26⟩,⟨r27,⟨r28,r29⟩⟩⟩⟩,⟨⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩,⟨⟨r35,⟨r36,r37⟩⟩,⟨r38,⟨r39,r40⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r41,r42⟩,⟨r43,⟨r44,r45⟩⟩⟩,⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩⟩,⟨⟨⟨r51,r52⟩,⟨r53,⟨r54,r55⟩⟩⟩,⟨⟨r56,r57⟩,⟨r58,⟨r59,r60⟩⟩⟩⟩⟩,⟨⟨⟨⟨r61,r62⟩,⟨r63,⟨r64,r65⟩⟩⟩,⟨⟨r66,r67⟩,⟨r68,⟨r69,r70⟩⟩⟩⟩,⟨⟨⟨r71,r72⟩,⟨r73,⟨r74,r75⟩⟩⟩,⟨⟨r76,⟨r77,r78⟩⟩,⟨r79,⟨r80,r81⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def u75 : RArray Formula := (b 48 (b 24 (b 12 (b 6 (b 3 jVlj (b 4 (l (q (a (a jVl jVt) jVi))) (b 5 (l (o jVW2 (q (a (a jVS jV1) jVh)))) jVCU))) (b 9 (b 7 (l (q (a (a (a jVW jV1) (v 8)) (v 6)))) (b 8 (l (o jVDB (q (a (a (a jVx jVt) jVA) jVQ)))) (l (q (a jVGd jVAi))))) (b 10 (l (q (a jVx jVAg))) (b 11 jVef jVeg)))) (b 18 (b 15 (b 13 (l jVeh) (b 14 jVlY jVMO)) (b 16 (l jVlZ) (b 17 (l (q (a (a jVf jVAC) (v 4)))) jVW3))) (b 21 (b 19 (l (o (q (a (a jVp jVAR) jVY)) (q jVW4))) (b 20 (l (q (a jVZK jVNk))) jVei)) (b 22 (l (o (q (a jVZL jVI6)) (q jVej))) (b 23 (l (o jVKl jVCv)) (l (o jVDb jVLq))))))) (b 36 (b 30 (b 27 (b 25 (l (o jVH2 (q jVX))) (b 26 (l (o jVH2 jVDN)) (l (q jVY6)))) (b 28 (l (q (a jVFd jV6))) (b 29 jVek (l (q (a jVDL jVKV)))))) (b 33 (b 31 jVel (b 32 (l (q (a jVc jVEq))) jVem)) (b 34 jVW5 (b 35 jVE3 jVB2)))) (b 42 (b 39 (b 37 (l (q (a (a jVen jVBn) jV5))) (b 38 (l (q (a (a jVW6 jVBd) jV3))) (l (q (a (a jVt jVz) jVAe))))) (b 40 (l (q (a jVWM jVAX))) (b 41 jVBe (l (q (a jVi jVCL)))))) (b 45 (b 43 jVSi (b 44 jVDO jVKO)) (b 46 jVBh (b 47 jVEx (l (q (a (a jVu jVAh) jVj))))))))) (b 72 (b 60 (b 54 (b 51 (b 49 (l (q (a (a jVz jVAk) (v 0)))) (b 50 jVNx (l (o (q (a (a jVt jVi) jVA)) (q (a (a (a jVt jVi) jVQ) jVAl)))))) (b 52 jVW7 (b 53 (l (q (a (a (a (a (a jVz jVo) (v 6)) (v 4)) jVK) (v 3)))) (l (q jVLx))))) (b 57 (b 55 (l (q jVZS)) (b 56 (l (q (a jVHt jVCg))) (l (o jVEz (q jVet))))) (b 58 (l (o jVEz (q (a jVLZ jVv)))) (b 59 jVCY jVCP)))) (b 66 (b 63 (b 61 (l (q (a jV5 jVV))) (b 62 (l (q (a (v 0) jVm))) (l (q (a jVj jVX))))) (b 64 jVlk (b 65 jVCZ (l (o (q (a jVHL jV6)) (o (q (a jVGm jVAF)) jVli)))))) (b 69 (b 67 jVep (b 68 jVSj (l (o (q (a jVNw jVDY)) (q (a jVW8 jVDR)))))) (b 70 (l (q (a jVr jVDu))) (b 71 (l (q (a (a (a (a (a (a jVeq jVa) jVF) jVAf) jVe) jVAv) jVH))) jVCd))))) (b 84 (b 78 (b 75 (b 73 jVJs (b 74 (l (o (q (a jVVR (v 7))) (q (a (a jVGm jVC) jVF)))) jVCf)) (b 76 (l (o (q (a (a (a jVDx jVJ8) jVg) jVu)) (q (a (a (a jVO jVK0) jVT) jVz)))) (b 77 (l (o (q (a jVg jVG)) (q (a jVG7 jVJ)))) (l (o (q (a (a (a jVA jVq) jVM) (v 7))) (q (a (a (a jVCy jVK) jVo) jVF))))))) (b 81 (b 79 (l (o (q (a (a (a (a jVJ8 jVR) jVg) jVu) jVG)) (q (a (a (a (a (a jV2 jVK0) jVU) jVT) jVz) jVJ)))) (b 80 (l (o (q (a (a (a jVDV jVz) jV5) jVAk)) (q (a (a (a jVD jVu) jV3) jVAh)))) (l (o (q (a (a (a (v 8) jVq) jVz) (v 7))) (q (a (a (a jVCp jVK) jVu) jVF)))))) (b 82 (l (o (q (a (a (a jVFd (v 7)) (v 8)) jVo)) (q (a (a (a jVNy jVF) jVA) jVM)))) (b 83 jVCb (l jVSl))))) (b 90 (b 87 (b 85 (l (o (q (a jVFo jVE)) (q (a jVL (v 5))))) (b 86 (l (o (q (a (a (a (a jVI9 jVZ) jVL) (v 5)) jVAC)) (q (a (a (a (a (a jV2 jVKS) jVn) jVk) jVE) jVAR)))) (l (o (q (a (a (a (a (a (a (a jV2 jVAE) jVAg) jVz) jVAe) jVY) (m (-5) jVB)) jVPx)) (q (a (a (a (a (a (a jVAJ jVAi) jVu) jVAX) (v 4)) (m 5 jVB)) jVPy)))))) (b 88 (l (o (q (a (a (a (a (a (a (a (v 8) jVBn) (v 9)) (v 6)) jVeu) (m 7 jVG)) jVK) jVo)) (q (a (a (a (a (a (a (a jVCp jVBd) jVC) jVQ) jVMf) jVev) jVq) jVM)))) (b 89 (l (o (q (a jVHM jVK)) (q (a jVW jVq)))) (l (o (q (a (a (a (a (a (a jVew jVI) jVk) jVY) jVAv) jVD6) jVDT)) (q (a (a (a (a (a (a jVAt jVN) jVL) (v 4)) jVA8) jVDo) jVDm))))))) (b 93 (b 91 (l (o (q (a (a jVFo jVg) jVu)) (q (a (a jVL jVT) jVz)))) (b 92 (l (o (q (a (a (a (a jVaq jVL) jVo) jVI9) (v 7))) (q (a (a (a (a (a jVGm jVAP) jVk) jVM) jVKS) jVF)))) (l (o (q (a (a (a (a (a jVx jVQ) jVAL) jVI9) jVL) (v 4))) (q (a (a (a (a (a jVF6 (v 6)) jVAP) jVKS) jVk) jVY)))))) (b 95 (b 94 (l (o (q (a (a (a (a (a (a (a (a (a jVx jV1) jVu) jVM) jVF) jVE) (v 4)) jVMR) jVI) jVPx)) (q (a (a (a (a (a (a (a (a (a jVF6 jVt) jVz) jVo) (v 7)) (v 5)) jVY) (m 7 jVB)) jVN) jVPy)))) (l (o (q (a (a (a (a (a (a jVE jVI) jVo) jVF) (v 4)) jVMR) jVPx)) (q (a (a (a (a (a (a jVEJ jVN) jVM) (v 7)) jVY) (m 7 jVB)) jVPy))))) (b 96 (l (o (q (a (a (a (a (a (a jVS jVA) jVr) jVAL) jVk) jVAA) jVGP)) (q (a (a (a (a (a (a jVGU (v 8)) jVc) jVAP) jVL) jVAG) jVNz)))) jVHj)))))))
private def bKC:=tree85 d (fun i=>[JAX,JAY,JAZ,JAa,JAd,JAe,JAf,JAb,JAg,JAh,JAi,JAj,JAk,JAl,JAc,JAm,JAn,JAo,JAp,JAq,JAr,JAs,JAt,JAu].getD i JAX) (fun i=>[(uM),(uBx),(uOO),(uHt),((fun t=>jU (t%268435456) (t >>> 28))),(uEz),(uFc),(uN3),(uDN),(uBO),(uW),(uAk),(uFV),(uHM),(uIo),(uMH),(uGI),(uAe),(uSL),(uHp),(uGu),(uA3),(uAj),(uFY),(uN0),(uAd),(uAx),(uSl),(uIm),(uF3),(uEg),(uHF),(uCX),(uBp),(uZx),(uMQ),(uKw),(uSj),(uCz),(uES),(uEL),(uCD),(uR),(uSC),(uB0),(uFW),(uDs),(uJ6),(uJb),(uBh),(uQS),(uUr),(uAZ),(uAw),(uSP),(uBX),(uHr),(s 4 9 14),(uHR),(uCF)].getD i (uM)) (uM) 7 5 6
private theorem uCqa {c:Context} (h:known c (follow u75.get 56 false)) : False :=
 Gap74.udp (d 68 (d 25 (bKC 0x4748170f554a4b4d070c60a9750e8989b10e0b888831b0331803c4fa6a44a1068ef8df965a3aba805acc601a7a60ee07e020006a0a4c5421807f4ef9be4d568fe9db223a096a25f3260c3c81265e41c84a4c30139d18a4193f99239bf2001fe7b0223c20d055107c8f4c108be1f941ed043e18273213cee010820a134261289d8bf0fe1384ee3f2794cf23ac71204a50201f9da44b4c11c5fc3fbf23d7a32eccd873e6d127b3f02001fb2e2148dd09d18a41a7f3ead2e00da340ca3c4a74f8857907c5e469a906eb7f07fffd5819bc06ec6efd353fcfe04420bcbd08e420868483413841a3be37e1a6aea416b31c069e9c2327c1f8888090908b1708601f1a3be37e4abea227b1a069e9a2327a1fa0a0212120b11390bc2e74c898c8141404881780381f295551485488d8c8141404881780381e25272395c070385023b) (d 73 (d 85 (uW 0x8e41404445474620204d59) (d 23 (d 74 JAZ (d 77 (bKC 0x2ca898a42b4c10c5f87b4147fa83b299e28a0185711e96210afdc9d3f7bbc6123e1e10409b080544e303d2d109c4840604282944c44d80b15cc8d301ea44a10b5a8d5231483dfbf8f4a126974002e9c872a0a9d59b10af211addfbf8f4a126974002e9c873a089d59b1be422579853040be5f26c6d1410a2604d07b00b20524d388049288c0e3a385c864a71fc7f26c6d9618e4ec3d825ae49e45624964fc74728550b53e754984850545212fa79101589e1f347a9c82a97a67e3f4f369423269347eb28c873a07a8d03cd3804e2d0ad1e747a918bf9cb21778e1a6b8412e21ec3e1f2da28ae2e41c46a502e138412fd2338cc2651f23908304945834276236a29046c7d73f260c085709c46a9119e6153af19cea149a327642f43d33e3e9147880498987d4848c99980e0b3813c8487f3a3d313948c724a831177468542b41025222e588bb60d7c90de4489934172199dc21696dea207f471334361e0b05af00e0d90fd0838490a85427193bf8eae5d72b358ac16a34581aa0d5c30b92fe2e6f15fd33f1c6237bfa05d021e4f6118defdce52855a001fc7e6dfe79b10af20e99c6c26496919aa01894960808a122108385f5249) (bKC 0x70c4726a421881c260888a02310030f71ea44b4c62fc3f9967fb7e59679682b8f7e0801e1ae2123bcecd2c981e96a618c4fec183f07213fccf49f98bb9607a73d0fd87e7a43c1fcf3968a1171c80edce114894c5f87eff3fd41d94cf3407713c0192c4206fd08e288894ac20890c290c89a829202118044d73a64229a5911fb6e07c0e89fcd6c9e9bbc25b33980f50ec75b47b8740ed5b0b686ae01c268644213993b247860671e0fc55e600170e3c0871c110fa4103c19c184084c2c13b43f1d2f001f1e67f3f042b0830914583e2733e3c7eebf21d002f9c7e0004860cfa0d86f19f09d9e31160a0a08fbc2ede3e5e6189e2bfbc3d965814428382213d30f0feedf664c18312bd7300009a31e5cc974e4c937fcb89fb0407f8f6d403108ce080273fbcfde718c1795df000eb0ad1e9947ccca65df568f33ec6d58af65c0e18e74c20a97a33))) JAr)) JAs)) (d 72 JAY (d 74 JAZ (d 4 (bKC 0x4d074b0c40a14f902d21a0231002557ac32a6a41eb2fd33f32c92414cf4d10002fcbb5c9e47d3837c73e14d3c6b399d33f63d2846724ed27c99e1d6442e32798058cba42ea39d8ea61e1fafa1e8f1f99c6323dfc004a5287b84f8ffc40f42943d0ba6ffd7b5e7c3f8e5c3873e7dc08146952af3c14ffbf136a151ae2194fce811f5e9a9a4a48489a9934e249b28d3501f262e77c7e664106012930d44e769f9d0559e6236006125160b89cca4c7530f0c0fd74e9b71f99c6323d73ee0024f807ca1647fe2079309d847865373f5d5d9563f338c647ae6dc004ad687d9748ffc40f2a158598f0ce5e3f5d1c9663f338c647ae8dc004a31f1c47fe1b221192616b3ce81a62c9232ab1c3c30fe7c171f99c6323dfc0049f00f469e2c8f3d5e20fa88a16a3ffe3c9f87f8f2f0f0f3f3ef03034747f4623f7e824083e74474327fd27efa707c4a159f4005f9cd877e37c83a2f3f1fa7c1f1284671f44d23c89369dad42508a4e06907863f7f1a4a158f0690017e54151a3c36215e4225bd97efe34942b1e0d2002fce82234786c6f90855ff8fcfa34942338783489a479130420da1e23a84a1447ea262925f27910284e8379a6e41424c301a1387491955bb595d9d78a73fc32c70c03c879fe7823b07915cb9d215214c5dc194712ed2e4c5830e3d39342d4789154db757922242b87968c0c7025d993061cbc74727097301c8f3b8752a08200d4b86227327c75717100992a1320f19900f1f2bb012905092190a44f750fdf7108054906f8d1f87c41426c341e13cb0f194e0c10b81fe1fec8ff95c81040a6c3fe1fca025098f6053027ec88848cd4807227a4b3387f8ff9f63e0fab002e8fd1c203fd32123251a1389dabfa7702ed8b065c597260812b5ecd3dabbcb08fc42a1bc70c371fe3237c3f8e5c3873e7dc408468fcdc1c3efe141f344686107987fc6477e1fe3cbc3c3cfcfbc20211d1fd19cfdfa120f9d11d0cdfe046993a5b) (bKC 0x268387a5863e693fce0f90109702031f0ecc01466a342113d352597f1fc989dc91acb0c73c4f813589b23e3e19e08a10210b3be74c994d2ea019d5422850a11c27180cc6230192c5621008bae40a090a46a1d085a438c0663240a11801073e8cb4e0c160f534c191fe1c87308a79b160c38f1412823841968c906f360837d0520e3d240f59c8394cca4089c7a464ae864d952a1558f12e541025f63cc08f03f684d9223e64c490cf7ef82d92497108011992532423cc904b1fc89c4a25f92474176dc4da67e528563c8983ea002fc78f08b9d55916cac55f1e8f830c79da064222b21c92226602e262025303261620835f24c4c243011642e852884c405ac00d69e987e3e9f0fd1420131e848468991cc1410a461e85b3f5879b0182486837139d1e328b1c3e4398b0782057c991d8e87d9e07d3e8c5f8fb3f1f7a110c3ce80c123361d89c0978fbf940c3bdf42400ac2f2c0339fa6a41eb3f931f24ba942b13c0f5000bf2311c1bc63e11dbcfc7e4c59326a508ce27816a2691e01f58e1250427c39d7f197b29175961ae27c32c104ac0e2e00212decb9045e90bb2e6698c07a5a7062b290b14cf26be528563c8983ea002fc78f08a4d55916cac55f1e8f831c794cf26be528564f48009c8b8f1e1149aab3ed958abe3d1f05ecf1ace673f9ca508ce27a4df02dcf0fc0b458250970e2ff1f2fbfb6fcbf0fc7b3fd27eff0fbafc000012767a7f5e3fc7a765e37cbf469fc6010047c79f09dc9fa2adfe92cdf2fa62e16a63080b45c11744e1e208b3e0331184080c3e1222867773f9d99ca50ac4f4800560c5c577b04f9082de64b25aa261faf0f81f85398f4a119d21a1cec8ea3d014a1a9e3e310e7cd0d4e76ca70a74d0d8390d31f75f582444878551394fdf1aa51412a3f8a17a9bd1e5ce738d7f36c34e5d2f05b671a647aede85ce19cbdb8a0173a76019af97470f0c7f77f31e3f338c647c7e780093cfcc7bcfc1c8ff9ff8847e01d0ea644283088ce88227feede6e1f864c1832eb533000109fa9b9fa99977f5f040b508b166479062119c1004ffd9f383f0c583063c93c60001134f39a78c7ba7e153a0094252842520c303361f89d01361600703a93a5d))))) h (by decide +kernel)
private theorem uCqb {c:Context} (h:known c (follow (follow (follow u75.get 56 true) 22 false) 74 false)) : False :=
 Gap74.udp JAZ h (by decide +kernel)
private theorem uCqc {c:Context} (h:known c (follow (follow (follow (follow u75.get 56 true) 22 false) 74 true) 72 false)) : False :=
 Gap74.udp JAY h (by decide +kernel)
private def bKD:=tree85 d (fun i=>[JAb,JAv,JAw,JAi,JAx,JAy,JAf,JAz,JAh,JA0,JAa,JA1,JAm,JAn,JA2,JAX,JA3,JA4,JAl,JA5,JA6,JA7,JAs].getD i JAb) (fun i=>[(uEz),(uFV),(uAa),(uJc),(uBJ),(uA3),(uAe),(uAc),(uS),(uBi),(uDN),(uKp),(uFc),((fun t=>jU (t%268435456) (t >>> 28))),(uNE),(uAv),(uHw),(uAX),(uWE),(uEb),(uFb),(uCV),(uAP),(uF),(uH0),(uCY),(uDA),(uLJ),(uMl),(uCm),(uAL),(uAD),(uD0),(uG0),(uJ),(uIo),(uGJ),(uBX),(uT3),(uYd),(uUn),(uK3),(uOK),(uAU),(uCH),(uEO),(uHT),(uDT),(uAS),(uGG),(uCD),(uBA),(uSh),(uKq),(uKD),(uUs),(uCW),(uVM),(uA8),(uA4),(uSO),(uBo),(uar),(uCR),(uLR),(uQF),(uCz),(uBL),(uJi),(uDR),(uAJ),(uH4),(uFa),(uKE),(uCF)].getD i (uEz)) (uEz) 7 5 7
private theorem uCqd {c:Context} (h:known c (follow (follow (follow (follow (follow u75.get 56 true) 22 false) 74 true) 72 true) 68 false)) : False :=
 Gap74.udp (d 73 (d 57 (bKD 0x1715a21898a6a41e41326140f92853a401fc7e7361bd588562d08c272210f87c63f2d0200091c511346110695e162108bff87e31f8f48a08647554cf11b96d5e90d2110ae0479937ea07c9429d200fe3f3938286f562158b42409cc9bf503e4a14e9007f1f9169bf437ab1b8b42405e683a98787ef1f1ee2fccb0c346c800b4d71fd274cfbebee7c203d389d7643413ff78f67b87f9961868d900169ae3fa374cb5f3fb9f06cdc377c3211c088341cb922402381c1fd20f7e66f03e4a14e9007f1f95beac42b1683e039130a67e3f4f369423268f49eb28c873a07a8d03cd3804e2d0ac3702366290786218934e529429d200fe43910ec5b6215c4210bc4a08930e529429d200fe43990ec5b637884013d3043f1e970a7294232345d13c8729401e158f8eac84c0f85023c303f5394a14e9007f1f949c14579b10af21002efdce52853a401fc7e6dfe79b10af20e81ffa9ca50a74803f8fce4dfa2bcd8df20f00e33) (d 77 (d 12 (bKD 0x280aa9079fd69ae2a65869c14117078fefd0f6017492b174272fffdff0e0cb970e9c4a852e27c91f3289598ff025d51024fe4302de98212cfc3ff1d2c70c0278e1a209a8d103c82293d8303c42aa082c09a0648488d0c87c3781a41e3fbad0782f671a7146d04e787fe167e209394ac5d0a4af1fdfe05e65869c246c82749e5a281fa3f8409348829f90b447a62e2a3c107f1fdd683c0fb38c07c62164c5d4879f855e3c5c0b8a09bd0ba1994fbf9bfa67437827db3b1b037c6646271727453ad237a6d5734f037862ea23180d377447a2393e103fc7fa5141f38e79e380fc6515c98bd843e7f115b1e3b0972a086fa11a1d12e3f8fefd1d32c31d18413262e93cd447836c7f00b844136d09a1911e04c0b8ad34e0f155552217f97f5d39b3260c793d1e03c07af360ca9726a3cd1e81f9e04813028153b90f4873b483fc0f41e32c70d3c29902761ffd48148a2cf31720e23428178de3f8fef2ec7b2c31c9b1e103d72c0bb4f274d251b03e0f80b8415b21b0fe551fdc5d5fe0ff971e592c162327074f089c6a3305c5cd17571ef9ca2f9c1d0479d1c08baff90b885d7cf3e75e6782d8eeffa634ff05bbc7b970e3c9abe78a13ebcabe05eb72f8f53c6e7357c0fca0c12e81c5c85caa7ca7aec58124243c2d0df2c54fe9dc70a4c5834f0281281e7d9a3a3e019e5847e2148cefe9dc70174c5834f0498813becd1e9f04055e5847e2158ce64097151a35) (bKD 0x41553520f7f8d5193069c09022e05cc971fe2497a66c87a7805c969a2fe7d068978fefd1532c34e0a08b83c89bc78f82691a0da1e9e02e973cb8fa3f06c47a7e3fef90532c3013c6079209c87c3c154430a360784e224b94609dc848c90d07e37811e98a8a64f0a7fcafe87bd7b1f61ec053e39e23c54d0b9c95f91ef690e0afdd36f675fe0f29e22bf2503521c9efa1513702ff3f3fa3dcb8f5263d0f722a019fd663d780f40f60f51f48fea810235281d8deff5a3260d382236209d92e3fc49af4cda8f4f0809325a68bf9f41a25eb6807a62a25a9a7290a8e64cf27aa9961a704005c1e51e4d2b43f805f1632be42c11ce64cf27ae9961a7081f1751e4d2b63f805f1632be42a45caafe3c378ac9c5c1c05f1c56c847c4c7d0cdd94fc05686828fec85643649cfe1ced260c58b061d1c102682e40f406d89f00b05843f642643247ca85cf261c218836a65869c23078fe9c9743e806dfc60ab1342f3dce3d18910821de9961a7081f173fbf63e006dfc61ab1542d45c09984e7cffa6964042033a3a0fbcec80c7fd1fa5dd190a2128d0c06f2a1fda2a65869c141170792792898941b43f805d24af90ac471fda05e65869c246c82749e4a262506e8fe1024d24af90b44798a82aa417307495262c193c11c0f123c79142a8f804ff109d0fa6bf1f7495262c180ba385a407891e22a89b647c021e90a90b9070349cc0ae130cb2c34e103e2e83cf41591fc02e1bf21397f4cfe3dae491d32c31d18413262e93c89c47a36c7f00b856d09a189fe054953fb454cb0d382822e0f24f3d130683687f00ba6fc8527bbfb40bccb0d3848d904e93cf44c1a0dd1fc2049a6fc8567b984c150f52694b989488c4958d85a790c042908bcc88bd984993218fc12c141191a08c87867d34fc7dc83deb8e1809e461a213d883c84567a3c20f10aa9e7804d0448408d0d07c3781a8a45cc59e7558b06a0c2bf1a3c48b0a84fc08f80bec9a110b0efa627e3f641ed5c70c04f230d109ec41e432b3d1e1078854491cf009a0890811a1b1006f02a69a907b4a5cc4a44606eac6c2d3c8a1940ee6445ecc24c9b4c7e201520a08c8d04643d33f567e75189ac560b4f108410c30339a8dcde15312b9bc1806885793d83839c7afe29a47ec6254ec6c2c05f0cc888accc08e45645efc056e11cc4de094888bcbc6c9444537cbf8a5927bc894d62b0585d0e622112cce047391b9cc326847389fc0944b3298ad04235c08f1539dfd91cd8d85ae190c043480bc808bd9800e4cda3e08fc12c141191a08c87867b9dfd91cd8d85a999143481dc808bd9800e4cda3988fc402a4141191a08c87867957cefec8e562b05ae0c428043542e2c1b9bc183992b47c09bc0950af27b07463be77f6472b1582d6a6212821aa0472c1b9bc183992b47a89bc0950af27b0766397151a5d)) (bKD 0x1e0e82183de1b9c3c8147e9bc1070d900411a8d07c6f82822e2b4d48543fbf171498b0624fc0a04a07891e850aa3e0151257e2161de3fbe2e74cb0c93e0908f8ba4f264992ec7f00ba495f21622e54bf1fe995e2783b1c993062d1813b5600b8f74376fcbf2178e0198dc1bbe1db0efe1fe17a2f1e0e2626060e8e0402e4e566e5eceae5e0e00a0407e1ea621d2fe0583c3be598ca1088046c063180195ddcb12e2a11050505639d1b53172561e6d949459c081151a0f8df4d314848308f83e3913862c5831aac98204fc60f486d84d97b64891f0ee0e303321c0de879c190fa62c18f564c1027e2c7a336dcc7db2448d835620e303321b0de4984c4236889022d1ca242660b3410cb62609dd068f0212300192de54bf1d709c4919a313030b073f055201719173509336c34f00cf2124a6201d2ce307f0d709c491ba3130307077020234b18173308336d34700a0407212466200e40338218dffc37c1f1c8bd3160c38770409a0b9e3cd8736c2ecfc05040f872680e303361e8de3107384c429087124242808c800c2be5470ff0dccb0cf7c1412e0f2cf4d9875b78f1f02e923d86bb2182ae78ff13d9c643fe29b413b90f9e61ddb1378f9053947e35f21829e04c1a8d6366e141f6476a829411400a28e1c3e6fc3fc98fd4000603c1ccc00a34616100de5b38b7eb095e73d0948a122a700d27e37))) (d 25 (d 75 JAf (d 71 JAX (d 76 (bKD 0x530f0c123fd81707cce3578847c3e007a8f041b9c7a4c3cfd4a561e85ee3ffd80bb9c6af108f85e003d478206e3f293079fa94ac1e840890b86a37b9041259325a5b10282df5d41622020009e27ced16311c878846dfe0c7a120a02522b1c1c010d3302120142840848dbc15fe1f86f0be59b16aec4081ee3c5f5817ceac59db363fc9b8fb50a158dd0ed9ffcb6586393b0888cbccf0d71cb175d666d23227d7b90adaf1fd02d98ab80213170070481eb2e271f443e41d09da72a5fe2586f6cd8b4e460417222fac0be7562ced9712a6e08bc283ee1c8dd0e99fbfc3f0ded9b169c8a883e47ac0be7562ced97f26e08bc283ee1c8dd0dd877f0f0ba9429d200fe919743b52f93cd885790902f247f193c3f1961869d8411f63f9e6d1e8f8fe584df90a5977fcc05d6586ad8411f0bc073c780fd58f6493e3da4df90b58f021b) (d 57 (bKD 0x207a72683860b6287c1a2f02689e07c2410a01044c34201bec29a904892f8bf11506064a14082a3a5494e99572867ba28242085af7818b614c30471f8788c1ecb210028e511a60683ccc07b2bd78f47c8d0cd00a134341c8df482451f0fc9c0b210028e524e64290bef21042179c0c5b4a6a41857d31f9ead499129e4a043e276889cf1b943e4ba932bb68917af366c0ad0ed9f29e991c3a7a49484a7492021f993998fb838f497393f9b22228a892928c90f1df6be2dd23068a1408291d2a4a2869c04773f1f048410a9d703057d3e3b4e629e405e439301cf2ed55b77ee9e8572e97602d73f0dbe2e013d47e412005c71401046a381f1be90786082b85394a14e9007f1f94d8af36215e42005c4bf743850a05284007c78730acc370830810804837d305022b) (bKD 0x3c54314845da34d8b069e0602564008f42615f82126c40357e2159df4c113f3f6ba5f38c09e307a4276819079004b8c7eac3e4526a4d84e07a10224341e8de2fcfb2e45d9618174605ea678409e45621ecaf808750aa174ae069a909192daf023f5df2fc65d7e671abc405a4b8f3f279d0f05ae946841fd0f43185febf9fbe2fe3be5e6f17abbc74232efa210bf9f3f9a6cdac561990c46a33ef87c8df44493ead13fbe1f0f99c6af1087a721e683c0e7f67a94ac450a247089b3fbf701027b333134e00f0a0a47402379e27c672e02627804f4a4a3e742ba1ec7e10949fc7fefa932e5c3809f188f3209e51e47c990f457e1498f4301c11b04f03342884864451bc08c5210ebb24f2cb0d382423e2e7f4695f00bb20357c84f1bd3045fc5cea909c15cd8d8580be391115a11c908bdf811daca1bc129111ff8980ac87e67ff1ed747e738c07c6216922e2021e87c0fd587817107f4268611781a8a4397f9f965869c207c5cfe7c2fe0172402af909227a6087f1ed74e43dce301f18859317521e7e11eab1f02e20fe83d0c1c73fc7fbea7cb970e3d18a14e4c5e7fa3457e04ba12087dd09d0c61f0348c8496d71741c11794dfaef97e316bf338d5e458f0173c79f93ce87917007420fe87a1942e05cc26338eee2e2508a69d3227334f8e6d473e93c22a94271e272b43583cd3c7ef88f15e79f1eafc60c2fe4373d07f79f09f309d318b099ab1644f43b81e9820fcf7cbf1f2fc6586ad800264f8fe8baecb5c346d04099f9ae43213d739329c726c98ab802130e78784af341c23a2131a090741824868351bc08bf1837c3bba2f94eaf0478cba9761ea5ede29ade8388d4806037af0fd3e38657c208d72b93c2e8f79ceb33e514af83e856ffd1089b3fbf7227b333134e00f090a47263b9e27c675627804f4a4a3e742ba125242a1f0de5fcf8bd7366c593915101ee5c91c742f9d0dc10bc282b1ba10425281b8de114c3c2fe4ff79930602f8c102b466c1a70e4cbdaf02e080fda7218bee064d4515352151cc0ae07b2cb0d382002e4f0003cf41df00b86fc8508bf302b81ecb2c34e102e48b8403cf41df00b86fc84e5f921c3f8fab81ec2f8cb0c74ec000b94403cf40b8bc7c78bbc06fc86647843f8fe08c642b2c31d3b27498ba4f1e3211ed5989ed10513632e02286c7f8fe3dae4bb2c31d3b275322e304f22b11ed5f1edbd42a85a8b815cf9c7ee1a26992b9b21409960508a8c0806f525b))))) JAs)) h (by decide +kernel)
private def bKE:=tree85 d (fun i=>[JAr,JAX,JAb,JAa,JA8,JA4,JA3,JAi,JAm,JAn,JA9,JBA,JA1,JBB,JAl,JBC,JAf,JAh,JBD,JBE,JBF,JAq,JAc,JBG,JAs].getD i JAr) (fun i=>[(uKw),(uSR),(uEz),(uFV),(uAd),(uQP),(uAJ),(uZQ),(uFi),(uGH),(uS),(uAP),(uVR),(uAS),(uKv),(uCW),(uUZ),((fun t=>jU (t%268435456) (t >>> 28))),(uRK),(s 6 7 4),(uMq),(uDq),(uH2),(uJv),(s 4 8 23),(uL),(uOD),(uDQ),(s 3 12 29),(uTV),(s 4 13 24),(s 3 9 32),(uAD),(uC5),(uau),(uMl),(uTy),(uVv),(s 4 12 20),(s 3 13 29),(uIq),(uH1),(uCC),(uT3),(uSM),(uDt),(uWJ),(uR),(uBq),(uC9),(uBr),(uAB),(uAt),(uES),(uHg),(uCX),(uC8),(uN6),(uZx),(uBA),(uGp),(uBQ),(uOX),(uIC),(uDr),(uEx),(uCy),(uBp),(uBj),(uIv),(uE),(uAv),(uJc),(uE5),(uLR),(uBL),(uCd),(uA9),(uHU),(uMa),(uJ),(uF7),(uHw),(uH6),(uCk),(uEY),(uHu),(uLP),(uJn),(uZw),(uU5),(uBo),(s 5 6 8),(uAC),(uFZ),(uCm),(uID),(uZz),(uD0),(uAL),(uG0),(uCz),(uS1),(uN0),(uFI)].getD i (uKw)) (uKw) 7 5 7
private theorem uCqe {c:Context} (h:known c (follow (follow (follow (follow (follow u75.get 56 true) 22 false) 74 true) 72 true) 68 true)) : False :=
 Gap74.udp (d 25 (bKE 0x5d1d4ce43c31685548cfbfce2e1f99c683e878611b5043d503d21efc42f29587a178fe1071b5fc7fd3d81fc72e1c05ef8d88bda10f73e083150e1e67c8ec0a1daf212425322111f8dafc7fab1f8cb0c05de3605ea6906790acc3c9e4e10ea0aa103252c1c11f3010c5fed7e7abfcbff97f37f17f18b25ffa7e797c9702f1314f9f8bf90112ffbe8a0047dfc97fff3f05170bebaf12f1fa293f82bfa189233c3711f0bfb71f8ff0c3e7e3e65f30f9885cfce6c7c23983c12168112f980440107e726040f7ccfce9c7c2f1b151446c7d0b446da3110eb77f3c5c3f338d07c8f0a2368c787a9381621efa42f29587a188fe64aac020903a4dfc62d1e3f338c647c13c21280a4263e0b847be13d2926a1114341dc49bf8d23c7e6718c8f827842501484c7810bc47be13d2926a10f4350fc8bfe311a3f1fe79f1e3c8fe31e65c3a7463f8d88fdf3265e08083ee88e872379508240e3f8c5a3c7e6718c8f7f29405201e087c1708f9d09d291e04804450d4673f8d23c7e6718c8f7f004a029063c7810bc47ce00e948f00843d0d06723ff188d1f8ff3cf8f1e47ed9930e9c9f8f1fc6c47f399782020fba23a1c0bf50554872ff3b07e32c35cd82002e5000f22702fd382e40413f2168ae105f8ffac7e32c301779b05ea690278402311ecf4e0b9051375721989e2fc7fd63f196180bbcd82f534813c87623d9e9c1720a26ea0aa1988e103fadf8fcce3191f173c20523cb9988f3d190fc8f7cb91c0b8f05d08ba34fc1e87f4832ff3f07e32c35cd82013ec7f3cd93d382e5bf21386efe3fcf83f338c07a1ed885a4e1010f45e07e43e70ba041bd09a1985e369078607f38f0f8942b48f480368f0651e24e7d3e215e42709dfbf9c1f128566d2017eaf7e215e41c07ff7d383e250acda402fce6c3bf1be41d05c23e1f4f1c1e0200464328c9109031f828f1442303cfc7e9f07c4a119c6d1748f224da76b50942201c485023d) (d 24 (d 23 JAi JAr) (d 23 (d 73 (d 90 JA3 (d 80 (d 84 (d 94 (bKE 0x3d05044831741d3cf70ef99bc3fa64f67ecccc4c1fd27a7457a61c1c5ce3cbe93e5bcf26f2e73734e4f201b3f2fb22697e3ca53b15b17c29f0e6d018341a5b25cc8b69a04f827f2e73647153cf524222b5ceb489f49f927c5c8ec125033c2d11f03adf8e0393f3c3c5edff46994c263f33973d5a4c1c0e2ee73dc6ce3d7e6251ea64f2ee7a7e7a68e4a9187de4cf22716e3bbdc7e668a0964d92d20884737347ca88a6dd4914f9363e21895f042ff3d2f6dfdf9dd31a614c14f0c9853cc3265d530c8191619b2654f7bc1939641781748659fba6590b216f2dec127343c3091f4d741c5fc7e8e870ff8f677b8ee1b83fc2dc37cbbd43d6e1d074aef6d8b7d3fcb62d9beaefdb9745d27eb1f22914f03adf8e0393f087677f99b4d86c7e2a1baee871b0a0517767ac5b9eec58ac4da3d7777b3cdc5228b9d4d420e0243a2891e2615815d33b8812956080ce03c41925d2a11a1b) (d 15 JAa (d 95 (bKE 0x4831fd6be7b6af6cd8b0e57a79eb18311a35ede142fb3b58b13b719a1a1befc7f4eba9db362c395e087d7ac306464c6d7a353e67699313b719a1a1ae68ac0219ec093868a9892c681622a402222e242204680e9616e444c1718e07) (d 87 (bKE 0x3160101dbedb8c5fcdfef7559320ba01028830a2485793e0de65b1de480b77d04cd5575ad438f93cc02529ee45531fe7e7fa71e81ea5854033fac7fb0f51f48fea8102351e1691ffee64c1a7249c81204b99f25cff126bd37c91f80b92d34bf9f419a8ea49e36a7e29fc3838138838838f1941f60ebce60e4140149e2a0e1ec72a0f8fa086395c3d6f8dd3c41d5239b0523512fa53fa8292e42d24a7c7023dca61957ed9aaf3d2152a4152a99248451abe811644a3952951253de04c24668583d23caab962757582060cb892820502546c7a31b92180122015127a5441c606703a23d4883b419a0a4532a80200aa05504c0aa88262a212a881200944c30993ea5548fa981c8ab8d02131683012812204d2e20bc9f95b0080e728282827064006022ce3822c063d1666353606321b1225302380ccd1005028634000f1372afcdbf8ff0fc78f1e13c490fdb5e4c88144f787aaa7f19aaaaaa33f2d583171422736e8678b512d2f4bf6e7dc8ff93ede2625e226226163c5bf113d6a932222213d89293d86a9899593513e4fb564d5934666d1fc6a8f22172222213c0760e1c2edc90b492221ec8f4a84be6d9f8cff3c3331d9105e24448847ea47a7cf9991200001478f9f51e523d5e63cc7a3cf33e4fcd8020026cfeef5e645f49e09ca0a08df8be0beaabf12d95412ed09ea34125eac425e416e280d870fb97d2c4d44fa03f47caa7262907c3e9e3f7bd78cc6230b89c11eb488f482a05116a33ef247bcb179f1b678696e085d44a26fa2d6e424c467c5723e99387fc6d7654c4c0c03f0e0e244e20be46722e7e127a3f220fc021fc9c43a45c4e30f58b063c38a2e20502566c7a31872cfd185c595f8858878f8fc6fbfcf1c2ebed4fa4a0955c7aabe7d0ab7bcdf156e136cc8273f55c828c90f88647ce4c521b87d3c7ef7af198c46170d823d8d2e484a15d2e17253b7923e779f1b6788d6e1405a6a2513dd7dc84988cf8ae47d30cff0bf937ddd73260c05e2872298202624981265cb9f21cfb7c505e02e08133529c84908d00964789661d7658678e6ae4245d91759e4d98759fa3d024f2caf90b90780408cb0740a0100c180aaa022225189032158c0cc0b1d8ad900aae01205abb5d408c481120ff4a5c6ef590fe1f200b1c83903235c9af2844f210d01a7542e9d50f21f3d57263dd44f567abb03687c795f0cd86a0d13bd73aaad214825403691e860a0a0a28ef82c21be291447507c19f148a04521c19f09f0cf831c18148f827c04503e188a4457a61b7004e3ddca90aacf99395d34fe1478f21081fb28334cd8b2fa3e887f09a3464d8891e65ed59fd02439424848784c23d67c64e57469de0a1e1e603e6ab246965da45f547e825454526c22a3d60e4d6967da02784483bf20f9eb966f4849fcc93662c790659122d1fd02066a442c23c41f41b41d985540201541542600482a8918688554412012930d18b846a93847845359a0518741812813d7105739d2a12a4b) (bKE 0x4c41534152410c44a414901a189116020cfb9150e6fefcbfc7acac2cd45d18dc88a828d8d54dc7bc5515398fc08ba9293d3cd87ccb8e6fefcbfc7acac2cd45d0cdc889c28d8c2cd4dc7bc551538cfc08ba9293d3cd880c79337f7e5cae7acac2cd45d0cdcaca828d8d54dc7bc551538cfcda9293d3cd87ac38c40a2aa101a28912095024bfb91564cb9cad8d85888c0bca10bc90c042b9c88bd9849dba13812c141191a08c84100cd88647e4d73e57b362c88c17ae85e91510bb9b3245ef3127dbee9c12f0a11a34c4687abb914e72a28230698a2009f0e6846abec104928084cb7d0ac9286c371391d4cdc4701c2d830494784447a512860861c8a85ff67db0bfbef7f1f5cc2f1cc7341cfbc1117a70d6159bb6ac90e7bf78b272def34c2feff08e2f597d2986f5bd3be430e467c6523d491f7d9910289c880be370a47215c838b3c1412fb0f283777cd27cc1b81e65cd23de712e641a08376721eadc07a3df3ce8e41a88f41716e4dd61809eafb9152f3c5be0edaf3f73e0ead8162d8b67e816f4821874b188222e9cf12345bde6c091bb07b5e881e59788a22368da6256859c8cf8ca478baecfbfaecb0cf1ce5c84cbb23ef3c9f2ef3e1ec226d357c86283fee72942b13ca4017e36fe7882bc838aba54229))))) (bKE 0xa6a42411b7efa752a155a12472a31546c7b8a3488f89f1ea8dd39b0c1bf97d167102a130f210198f09ab114f2321b089b72411e5fb49c8902105531321f0a0b262a3c0316248d840a1e48c101b0d9af17cbe959d1410a6ac4d0f231170471a3c0c7148f02e153d23081b0d5a71209)) (d 57 (bKE 0x3d514d3148b6b2ba8151b21e7cc2a52a1459b421ea272a4889d9109b32310eae214338bc214193f10c9365c90a04146a514a198d1c2019a6caf05c42d89dc194712ed2e4c5830e3d38b52d4789154db757922242b87c382055656fe4b52846741ca5e1e20e3c011584bdd0a9442a85c55967e6440262721791cc5ee2aa40c24a502323c21adcddf23d1410a69b44e82693a68f229a4a7a23df0c8a242f83ceb8ebd1410a69b44e86693c693c7149e8af7545664c2b81d0fdf710805488778d1f87c41426c341e23c48c074d31a04cb430c06a8841a25123240945008620048ffce0c9d5f82fed4c20c26951645f844be582592aab00bbf90a90b2054886efbb57b390505054997f7c5cfce3280f741ee6117c7a43d3528f4f29587a15bde10617f75035305400c167d1f480e245180f91ee69086d3cd14114314b144015347457d4f8a57c42479c39397fdf9b3ba8000f978b9fbab97ab807efc080dc1d4c4248684c3423e767efa7122051932624811b560cb9a3b564cc89cb364887e8d2f643677d2a16a10c6a2916d3565733af14e7f8658e180790fda608ec1e4572e74854850eb8e1a8e575ecb0c73cb5cb172987d3c91a9a58db0d4ca2285ce7870faf4d4d2524244d4c9a6925d9469a80f93173be3f3320830094986a478beb9d3b8b83874f4c974b8ba6d21e8af47a822a8ab8fc975eece3e8a29a987ae3891a3d) (d 12 (d 75 JAf (d 77 (d 81 (bKE 0x55520f453a7f19becc97209b2390796833259b28009e909437a672fe3f963dd19f727a8dd39d0e48b9321e28f478b4e4093a90c5bf121c110505054c483df439eadb988826078aa2e8020f2b13439ed4267d195639f444562a9f4ec0c1243c2111f84cb1a096002ea3080462580c00820ecee39f4a95db52a14082b2d6194a4d07e22b4c7be85678a3c3467b813e4b12aaea6c20cde260239aa35010905081099d2a12aa8a4bd7f828e4b970ebc9f914623c4f9a424cd3881462053f10ba5fa65fc7fc937e44b970e02f7c9f912f6847a9f2895dc8146a14dda0850da57123d49fce3aeb87b2c35d03c82822fe8e101749158ba1349ee468f53520bcfc3e1f8fd878f4783e3e88faa8bf4303e009ca2b2e85b238cbf1f8852b29ce3191ea87a21291e1c98bd1e1712036a168603b89a42f9fdfe49d1f47c1f8fde8fd6a97a3d1e4a4bf8fa093a9049f90cd07a6397f1fdfe59e78e391f6a1f4a29aa3d1e5a4be8f25ca411b684d0d23f1301731a808e0546e2f) (bKE 0xf55605304717e57b6aecfb0002c9871e7ccbc67fc79f8207e5c9707c85f6fd24595417c0fbe7048720e04052d71344aafaba0a0a0b02905bdfe641ef1c31403c841e418254d10f682be18b1449281e431b3e6d1a8a4bd7fcf65cb87223c9f914623c0f930266ac4b99308013f90be5f9a11487f1c397662c18b0e38b8814097af3e8df185449f8f01f20e303321a91e97e52c5642709944ca6420c125180e11f498036eff7b2c334729720a08bb1e4f26492cfa1e0ba495d2168af25ca5434c1c11e7cfd77f27e376dc3870e09df2ff39120014a835fc79ddfe1fcf12e0807a98a747ab64ba2458f0505046fbfbf9d8edee371b8dc45cbc37e1cee4d2301922e147c5d6fde98bd6df474697193145bde8f55ae73a29d7f503fa47cff0e3b1d86c17cb7a70b7932dcce4ae5be2b948a5be2e2323a1843d728722156f383f8dfbf66c585e2b17b097a44812b563e5abef32d5366fc40f22f168a7f8f5695a0c4243c2491f693f46537b5706ce0a0e0e5e265222259059aabece8e20662cfd460f5b65e21f55e950df9bff2c7c57a7c98c98498678a4f29361209d01d0e796782976fa293e3e9c9b2f824d2ee248a745700fa48fc23faf3c8520d0f0ce47893f4e33eb2a4974b85ce57a6bd470c7ae10fe57a7ca1e7e745f2c9df8dd0eaa79ca482828270ec61f21bdec761b1580de7243793151562539788dede0f5fc9d01a982c13c9e83f91169f10ed9fb160c7871a5c4125622e58f466cfe9a0298b2bf10b90f4a8699cbfc7fa7e9c7d9b163c8be31e488faf260ca9f26a3cd1987245c94054e2f43da5c48be7e97867c78723e48a3e4925eadba7916802b9711d885b47d45315522ebfcecb2c35c85c8464783cd40993607846004fc85343840bf1fe737c7b2c301779cb905eae3d1e3e84bf26023411ba82e86627afc7fbec7b2c3017794b905ea63c9e7223c9f43c23209ba82a86423d20f2ff9ecb970ebc8af2284b897207cea05e23c4b8a0009fc8602f84336fe3f89ed91ecb0c73c97dc841345eb2cf1e4e31e0f979e0b8564e8f84e87b3f9fc7ffd3d9618e796b9082699649e6a2787d9e170882db426838c8cd87047891a53)) (bKE 0x1d05050555583d491699830e70ce83cb3e3db871e711a4080158418408442823c4d5802bc48ae5314b49a0212994ae8a810ebae17709b071e2aa41fdff362c1890e28b8814095991e848a3a30a892bf10aeffa6bf1fe995e72e4c983165cf130276ac79774374fd1f1f20cc6e0ddf0d85f134974fdfe63c8f03ce07c9147ca528f78e9968e45c02452be217adf4cc5f87f32c479c70c311f82072db2d1e2841e1ae2145ee26ac59126a422142820231002977a54315d6ed15b04e065ce1f))) (bKE 0xa8a696982a0ea4ba2fcfb5c4b993062cba21e04ed591425cd05223cd190f20cd4297a21b35f6149742252fe3de44dcd45c5c1c05e7d851c1c5c04dc7c605c1cdd5c5e05be49c84243dabefc7dd2ac5830173c51710b49991e22a89b1fa3087a42a42ec5cacd074124a4e984860e134098802ba3c575bb456c13819738f520e31361b162c197125c410522c40f40be4c2b140d5f885887840fe3fa5715ef38c07a1ee83d10b59c843de4e053bfa2305c43e4e8f85683888cf08247d559cbf1ffd3f38c647ba1e884acf4e64988fe78b887d4250b33fa4e605703d96586b92b90817259079e82f23c170df90a71f087f1fd2b8aee3d9618e796b9082699661e3cdc8bda43017a2286cdd2f08d0ef37aab265f8ed74a3f38c647ba1e884ac7a72264787f1e1715a84a17e5e542e7eff58b065c517104766478f223068b2309fe21464e3c73efe7b2cb0d72572102e4b20f350307391e0b8415f2160afcfbf9ecb2c35c95c840b92c83cf40c0ce4782e1bf21563f0448f60074c5f06f9ff62e3e0fb523e2e834b803be3f1fa3e80f838490986047951f9f7fac5832e28b8814095991e8463cb1fa30a8a8a2b85b8b8fcfbfdc70c83ce41e41425c71443e231e71fe62c41662b85f87bd8b895220322131222a41052ef1a35))))) JAs) JAr))) h (by decide +kernel)
private def bKF:=tree85 d (fun i=>[JA4,JBH,JAZ,JAa,JA3,JBD,JBI,JAy,JAb,JAh,JA6,JAr,JAX,JA7,JAi,JAz,JAk,JAj,JBJ,JAf,JAc,JBK,JAe,JBL,JBM,JBN,JBO,JBP,JBQ,JAm,JA2,JBF,JBR,JAs,JAg].getD i JA4) (fun i=>[(uVL),(uZF),(uGr),(uM),(uIm),(uTC),(uJn),((fun t=>jU (t%268435456) (t >>> 28))),(uBr),(uBQ),(uKg),(uBw),(uCn),(uBh),(uK4),(uEW),(uFX),(uHW),(uYs),(uZV),(uBb),(uLg),(uDt),(uAw),(uBx),(uCx),(uL7),(uAG),(uYa),(uKv),(uEh),(uGj),(uY7),(uEJ),(uP5),(uBc),(uJo),(uFv),(uDC),(uEb),(uSj),(uDs),(uFw),(uMQ),(uGu),(uD3),(uRo),(uPo),(uN5),(uRO),(uPj),(s 4 7 21),(uLP),(uQy),(uIt),(uDg),(uA4),(uFe),(uB4),(uCq),(uH4),(uTf),(uMF),(uPV),(uDd),(uPt),(uXe),(uJw),(uBW),(uHg),(uTQ),(uMH),(uC5),(uS),(uEX),(uFb),(uE1),(uJG),(uE9),(uOC),(uFl),(uAD),(uAL),(uDz),(uCI),(uIe),(uSl)].getD i (uVL)) (uVL) 7 6 7
private theorem uCqf {c:Context} (h:known c (follow (follow u75.get 56 true) 22 true)) : False :=
 Gap74.udp (d 88 JA4 (d 68 (d 72 JBH (d 74 JAZ (d 84 (d 15 JAa (d 90 JA3 (d 12 (d 96 JBD (d 91 (bKF 0x1048531c5d55484b4c29fb7be1dd890701f730a060c115180f07e435d483cafeafde674ce19e3f9338404534674ee19e38b9d97193583a333c444471e7134f22208f4d41991b9e9df9c60437f393096c82e680f01342e10ae23d183c012c08a12224302007e43301c34befe3fd7f2ce7e4e4642faff1f9000049364cd994ce30b9bf57f1ff1f9404027129024db20e5243c2907f2549e3c9dfafebd59b162cbf93f6c1025689d4709e2f1c99f1f6afc7da2444fd5af22006f4c261be2fb429120403740b129c88d024c1983cae0cb7f2621785e423a543f7bfb0f38e1b278209282ec3c438a2e79d3c924fd20d21804e9391cae0383e341f3efc61861b627ce0005a1f63c278e67cc78c4207f90b21882f48483e4fa9b2c32b61043fc3fae3eccda490ff1cb21301e6eefdf8f98ab8022916507a5cee887c29321180e3223) (bKF 0x645c5b354c1c493c2902242e27030e2421103b02411a202e1017e60c93f7bf84f731984d76f2610080fc661f1db827adf827a23c1a9cf6e0af2650281bc1ea5f210503382787e6cefdbf83de386adce58411e4dc0f4fc0f5bbb7b9452b8f21816e7299135448932fc8814204e0a95ec94910eafa4e31308101028e08be3b000a104201187f14703e0fe056c57d22fce0a104180e07e42a1c8b20a18428d48c18c00b94e42615548abe4fe6fea803219e6a28ea384124a621013e108a82e4547a7bbdb0e0d2083ec785040b1e3c20d92f150f0c828092de868a0911e725d1d64c978494d4811faf7c5faefc6386ba600059e03d8f7a6390f9a64107f90f21810e3f5f7fef88fc5be4b32c4b572c360d92f0acab225e2b425f2b2e0ccb4dd3cb4d9363ebd0afa16724322907e42683dca3bf51a465860333b3ed35c12cf85f30bbddf2168fe4349c966f7bd8bc6018d5698c9fb6233807f860e314201487e114ca121bc5fdf0400036828899030048261cae18df922150ee42326b4c48d9bf8c7cfcce31a7c421f9ce343ecf8fcc7b894ac7a158df48ddb737bf7fd38b362d5d82043ecd9239685f5ab34f68912bf2190ce11787cfdf9d04272120c115120b87e2f0f9fbf3a4672120c115100b87e42102062c8a3018984422190888d13119d88100be484d397a64e1e20079c0e1e5d31546b4cc8f1df5a6140af484f46fef85c1e250ab40042c859ad18ed420f8b21389e32625a49))) JBJ))) (bKF 0x15548b3694c10aaa24222e455e66f9c63697811ea1f4a92740ae0d9fe303c1cc660582c06420064376110d044e1a8c8821240a0c82159ee113569312d4d3a769f5f07c2364fa7c3e25cdb2cd6847d461f91e037d9b32fa329e8261d1de429afb0fc3e1fd8f9c70d912f010b88b8c83e230f9d01424421f7e1904e223df9f1c9c1f04e04589c4fc367014429ce2119ce2fcf2bab8bb717c945d357135f312f3845e51fc652151bff99d3a70ed8bc2179393e26602e7e0e9ae3c118148baf0f5fd7e71938817c8b9a0f13a382e20ad20e225241607f4df9bf8ff7e7180f8c42d645cd0799cbebc2e20feb21489e4242a190140a0111001109d3025110a902100be2f67caeae2e8f8490bf2b9c5fa3a17490ff1cb21381f7e6fabab8bb69bc945f2b99f5da22f80815e1219f190282809100f20718e2b)))) (d 74 JAZ (d 72 JBH (d 89 (d 84 (bKF 0x1683c3093801c104843e6deb739c60f4f3d1f84445c26e6cf9297d1a3f48c8a6ba789cda1ba2e736ff77bcb2c31cf3ec6193e9f1fd5b67c339626faf8fcba1821e48bd05e1bc2002ccc60585a7a10a836929b0c4b4b7ef808134341907e2740f86f0800733180e0e96820150693130c47477eb808134361987e481187cd1f38c1e9e3f0fc2222e1370a51e16a70f4dc8f0fd23224f49c7a1c20e9cbe1f347ce307a78fc3f0888b84dc2947814e1e9b91e1fa46449e93a20a2253e2087e118bf0fcb658639e1fcf2c6193f33c35c54c70fe591f0fe19cb0fbf520a3253c1f07e3e80f0de100233182123a0c05419491c700ca7e7808134361807e2a1a2217) (bKF 0x17d686554ca5c5ae41d6d30108309a28654c44f425862c2c10240420f37e54c23c31f171f7f1fcbb3ace338b39ebeaa661ac57514ceb9cc129a11e52efb29970a277573f15022436fbaf99b7f1f6efebfe3fe1fe0d62ffca5f2fe0d349f93795797fa9fa3fa902a5f4fe0de05e93e25e13efce52e2148033a3007f5c9d43104c7c3ff19ff2e943a943894387ccca1eaccaf431156a94143f4c0d250eb9872b31dd0cb8d82eb32dd0c43f07b89c3f56d6d30921ab24383b07e54ba303c4e1f1effed0ea1c4387987be1d44e504f9ad562d2e39482a75368f1c863fc5a87c1c4df4f8f542a5d2229b5e9c3e3dffda1d438870f30f7c3a89ca09f35aac5a5c72a5153a93478e431fe2d43e0e26f9b542a5d2228b4e641779f95ef972c0042d4560d60e245161087e488db50a0450c8425b06821224982826a90a3a212b3e5545bcc539e1f1f5372a48900f807d5cbaa11b2e54108f9354edeb358ac08f457b012966623f850b8dfab1715e3d1f852d2976a230389c08a58521a3f4afc28b1f30c2ba3c30102c38751fb4ea7138667a9d4a2b2c2282e04b8f2e63c4257c78974f25201938504dd0a320c424422707eb83cd47ed3a9c4e667aad423b302622e33846be7485367a5d5c842264c8c453d685a0c224422587eb93d195eedad8d85bba4abb3834433d383ae9a6ba39e281a64ae8b8400a644c079f3ae9a0c024402787e10b83cd47ed3a9c4e667aad423b302622e33846be108e42893d2eae421132645fd6b20c224422507e2e70d47ed3a9c4e333d56a11d8c4445619611aecab90b0792eae421119322fb4d5221b0e103937b7100991381b02e582f22d0e9e00b91e3b53c14aff3149ea3e9a6341f49d53c53c13c02c67c53c49c23c53d45493d67c7a889d04593c89d1e4a554224aef4c381ad7c77d7dc5c1c05e7c5c5c385d749d7c47a9cd4415c9d1fa42d21c2de423a15cff7f7c7c3c0c47e7c5c0767d54bd47e4ca9c79e84057c9d1ea44521dade5d1d4ce45411c3f565c7e32c30cf48125c02e43c89f0fa0921fc7d02021d2c521a2ce3c7ebdf99c6323c7a81756a43d23250f1e8d021a88a15abe3c103027e9a870faf2fe2b2ac2b14cd71e55594e0a429794acab0ad571e94c2aa96b928ae8caa828b8a428fa534afc2c2ae7d37f99f338c0f479e7dde0845ece343cf6e1f4fd81f19f02e20fb74fc1d29e30cbe1fd787e6718c8f3e421293850f46d171f1c02e20fa88a1828ff0f264793fd7714f82ba2b82b82fa579ff4a4a5f5f22b9f457a5bdf2e57c7f0a2ea4a3ff467a2627e10250393e453f590655e566b158b495e7ca7505229348a3582915e932b4252e57c72828b94ada457a27a6e960793e629fd65c55f2b9ae2b8b64af9f2d154553552cd712d15f4ead2cb95f8e582a5caab6a8caa2825e10e0c4c8c9f565653946850b2563dcf8a177232b4ad70e2e568dd1dd15a1ca4ee0c4c8c9f56a29ca3428592b1eea85dd3a7456a1ce2e568dd1dd19a1ba4e42625a2305424450c672549882a14d300420da3e51)) (d 85 (d 75 JAf (d 25 (bKF 0x1691d4c48303c50f2ebfc712278ff9333130f2279e21f302025e27a1422e3bc621f342425627a203ce20f2ebfc742218ff9333130f2279e21f302022e242427a7422e3bc621f3426e27a213be3c1c387acff1c5f23789fc08e44702380fc91edcc4714143e5ec47a717525e3b988ea8a8dc1d497212434382987ef1e3c9cff189e89e4fe08e88e08e07e91e7f8f11ca147d7874e88f0cb9f2e4bc7e3c47a9513f2e47a124243e2c07ef2ebfbe2172218ff9333130f2279e21f302022e242427a4422e3bc621f342425627a223ae110047f15fac8cc330e0c084ccf832709c2346a80a4105cbe381fc059c2a21db9f1031fd2bfade30e64e4642499cf88fc938a8a8aa9b28972fc711fd036715e21f38e42622213) (d 91 (bKF 0x15c30483ce2d30eebdcb1fb34fdaebabae2ebd75e924799caeb9f075070492f0306e1120dd3685e77d2d398f2493734e79cfc2c7c2c7a93a31c2e483cc8601c7ad1f8e193d209e10438a18a8f4b28a196c8a794526b32173eeda5c5a72fa79c69e3d0fb1083d1f781ca50ac8d0fd4a2b8a1441f1f08828085070101028060770904a49106846515021540ecbb6f6523eba4e71b13475a8eb11d7475d3a1d2965da8eb3f46b460e85f423eea34a6dc8c6e167e429848f4e8b4a3dd26169d31b2baaba9332ea3a3fe483c30e21c3f5f8fd9ee473d9ec762f2ef3fb19aec402037abcdbbe57bd9ec469f26f8fec7f6a0500f5c2bd783a28b4ec860da5cf5a3f1c327a413c2087143151e1159453c7e82794526af217bee7221f5bc1fb3b710e2a3951c28e178d1ef7840e9471b8370af1660bda8f11457f3bc779a1f0f9ef351d6e2dc9bd68322ebded2f70f5bb5ab175d4c232cfa2eb1398ca1252a0f5c35a08225301907e23) (bKF 0x1250b68483d5d0504605c5b3031514d482cc5b2a28258a200b49faba083241a48a0abe21355e2ab1f4f2ef1da3260c5974e4cc7dab2e3c03970408dc59334c5832bd21cd4e4303814905fdf0f3f38ca03dca05ec422f970f4d4a3d23f529587a1653e6df0755c70c42c079c501758412ea1f13cff24f28a570b21784f4cd631538386d9fb8292800282848da3129a92b5afd50ee210435281a87e42fa315bbfa4f2cb0d71e80bcc2097f2522ff9a1ed2495f21552f04fe3d9cf2cb0ca09c79e82f30825fc99ec7b79e9ed25035f21852fdbbf8c9b2c33c72cf02f30822ecbf27cbbced71ed2595f217d1e5c5a72f2ea1c10b0a643fcd59ee143870bdf38568ce71e22888c2fea8ad50c7e312d3dd3d85752a20c4243e2487e313508ff3e7d882ebdb7676360be9bd6253db0808574c2e6fa1e9d0ffc30ded21687c3c87d72624d0e3c397f3f9bb022c584eaf4cbb25d64d51975eb072edd47e0d3b3ed3b874a96a1fcfff4ff7bc5cb7bb3b1b0beb79ede53db08085746df7cb7a747f1ede7ed21607fc7d5d33a2336f48d091d074af8f6420c02020a267200426a4ac69266d27262afa7e1a4ef4c9605c2f8113c8e345c72a4c402831062194719df1be2c4e694d6c62a8af893472677cd8abdf5b4227cde43315148b3068a8a09628802d23f571c841920d43e211ccf4c1046d7c7f7c1e94202dca6016252724be00904bd50f5bcb2174becdafc7fdecb0c05de59602f327532fc85663c9f698f6dea0aa194ae421b6efed1ecb0d72ca02f30822ecbf3d23033b487b49bf21649f78114839b4651f7d81060cb9b0c4d1a2366c1a3e5678133b26216c8f4d272f8fdf31123b303d2752f0055f51f6f5211c7e433148e3ef5e35d1278f8c022311a47b19447aa3268a8cbae5048a30d46911f782d9a2a0221c6f4d272f8fdf31123b303d2752f22d5f51f6f42a1245e42c9978dfafcf1d1f79a0bdc9d5cbb39530e7ea8f2e36756217c4e23f2bd187dcad7e3d61016161eedcbfd28a258fbfcdb4146c9495146dff143ee168e2243e224f)))) (bKF 0x3d68312d514d48b210aa698bf0fffeaa3a99e212eeb22827e909210d6e43029b2d484b4c1022f87f027f50d893980ee4f1f8a20a134221187f12429a236950ca1a221d))))))) h (by decide +kernel)
theorem uClw {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34:ℤ}
 (r0:bZBg x19 x8)
 (r1:bZAz x19 x8)
 (r2:bZAt x20 x8)
 (r3:bZF8 x20 x31 x19)
 (r4:bZCW x20 x8 x31 x19)
 (r5:0≤x21)
 (r6:bZGJ x21 x31 x8 x6)
 (r7:bZx x21 x31 x8 x6)
 (r8:bZBg x21 x14)
 (r9:bZAz x21 x14)
 (r10:bZJ0 x22 x19)
 (r11:bZGG x22 x19 x6 x17)
 (r12:bZBt x22 x19 x6 x17)
 (r13:bZBf x23 x6)
 (r14:bZBf x23 x22)
 (r15:bZCX x23 x6 x22)
 (r16:0≤x24+x34+x4)
 (r17:0≤x24+x16+x5)
 (r18:bZAV x24 x34 x4 x16 x5)
 (r19:bZMF x25 x29 x34)
 (r20:0≤x25+x0+4*x5)
 (r21:bZBz x25 x29 x34 x0 x5)
 (r22:bZDW x15 x26)
 (r23:bZDS x16 x27)
 (r24:bZQV x16 x27)
 (r25:bZDW x16 x27)
 (r26:bZDj x28 x9)
 (r27:bZAf x28 x9)
 (r28:bZFC x4 x5 x10)
 (r29:bZKP x4 x5 x11)
 (r30:bZLR x4 x5 x11)
 (r31:bZGw x16 x12)
 (r32:bZDj x6 x13)
 (r33:bZAf x6 x13)
 (r34:0≤x6)
 (r35:0≤x17)
 (r36:bZE2 x6 x17 x28 x32)
 (r37:bZCB x6 x17 x28 x32)
 (r38:bZAy x31 x28 x15)
 (r39:bZBM x31 x28 x15)
 (r40:0≤x19)
 (r41:bZAz x19 x31)
 (r42:bZE8 x8 x18)
 (r43:0≤x32)
 (r44:bZDk x32)
 (r45:0≤1+(-1)*x0)
 (r46:0≤x34)
 (r47:bZCa x28 x7 x0)
 (r48:bZEv x28 x7 x0)
 (r49:bZBM x3 x7 x16)
 (r50:bZBO x31 x19 x8 x6 x4)
 (r51:bZBM x20 x6 x4)
 (r52:bZCr x28 x15 x6 x4 x14 x3)
 (r53:bZBf x29 x23)
 (r54:bZAt x29 x23)
 (r55:bZHR x29 x5)
 (r56:bZBI x30 x24)
 (r57:bZEY x30 x25)
 (r58:0≤x15)
 (r59:0≤x16)
 (r60:bZAt x32 x26)
 (r61:bZBf x0 x27)
 (r62:bZAt x0 x27)
 (r63:bZGb x15 x19 x6 x3)
 (r64:0≤x33)
 (r65:bZG3 x28 x9 x19 x6 x17)
 (r66:bZHW x4 x5 x10)
 (r67:bZIY x11 x2)
 (r68:bZCV x1 x7 x15 x34 x16 x33)
 (r69:bZGf x16 x12)
 (r70:bZI9 x18 x30 x7 x13 x1 x5 x2)
 (r71:bZa x12)
 (r72:bZV x7)
 (r73:bZHy x28 x9 x7)
 (r74:bZV x13)
 (r75:(0≤-1+(-1)*x22+3*x19+(-1)*x17+x28∨0≤x22+(-3)*x19+x17+(-1)*x28))
 (r76:bZDZ x17 x11)
 (r77:bZN1 x8 x14 x15 x7)
 (r78:(0≤3*x19+(-1)*x23+(-1)*x17+x28+x11∨0≤-1+(-3)*x19+x23+x17+(-1)*x28+(-1)*x11))
 (r79:(0≤-1+x10+(-1)*x28+(-1)*x32+2*x7∨0≤(-1)*x10+x28+x32+(-2)*x7))
 (r80:bZKh x8 x14 x28 x7)
 (r81:(0≤1+(-1)*x28+x7+x8+(-1)*x15∨0≤-2+x28+(-1)*x7+(-1)*x8+x15))
 (r82:bZV x11)
 (r83:bZEW x10 x11)
 (r84:bZCu x13 x5)
 (r85:(0≤8*x11+x18+x13+x5+x34∨0≤-1+(-8)*x11+(-1)*x18+(-1)*x13+(-1)*x5+(-1)*x34))
 (r86:(0≤-1+2*x8+2*x14+(-1)*x28+(-2)*x15+(-1)*x4+(-5)*x10+5*x11∨0≤(-2)*x8+(-2)*x14+x28+2*x15+x4+5*x10+(-5)*x11))
 (r87:(0≤x8+(-2)*x28+x9+x6+(-6)*x10+7*x11+x14+(-1)*x15∨0≤-1+(-1)*x8+2*x28+(-1)*x9+(-1)*x6+6*x10+(-7)*x11+(-1)*x14+x15))
 (r88:bZBP x21 x14)
 (r89:(0≤-1+(-2)*x19+x12+(-1)*x13+(-1)*x4+(-2)*x5+(-4)*x10+4*x11∨0≤2*x19+(-1)*x12+x13+x4+2*x5+4*x10+(-4)*x11))
 (r90:bZGS x13 x17 x28)
 (r91:(0≤(-1)*x28+2*x12+x13+(-1)*x15+8*x11+x7∨0≤-1+x28+(-2)*x12+(-1)*x13+x15+(-8)*x11+(-1)*x7))
 (r92:(0≤(-1)*x21+(-1)*x6+2*x12+8*x11+x13+x4∨0≤-1+x21+x6+(-2)*x12+(-8)*x11+(-1)*x13+(-1)*x4))
 (r93:(0≤(-1)*x21+(-1)*x31+x28+x15+(-1)*x7+(-1)*x5+x4+(-7)*x10+x12+5*x11∨0≤-1+x21+x31+(-1)*x28+(-1)*x15+x7+x5+(-1)*x4+7*x10+(-1)*x12+(-5)*x11))
 (r94:(0≤(-1)*x5+x12+(-1)*x15+(-1)*x7+x4+(-7)*x10+5*x11∨0≤-1+x5+(-1)*x12+x15+x7+(-1)*x4+7*x10+(-5)*x11))
 (r95:(0≤x20+(-1)*x8+(-1)*x16+2*x12+(-1)*x13+(-2)*x10+6*x11∨0≤-1+(-1)*x20+x8+x16+(-2)*x12+x13+2*x10+(-6)*x11))
 (r96:bZa x8)
 : False := by
 have r:present (jYa x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34) u75:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨r9,⟨r10,r11⟩⟩⟩⟩,⟨⟨⟨r12,⟨r13,r14⟩⟩,⟨r15,⟨r16,r17⟩⟩⟩,⟨⟨r18,⟨r19,r20⟩⟩,⟨r21,⟨r22,r23⟩⟩⟩⟩⟩,⟨⟨⟨⟨r24,⟨r25,r26⟩⟩,⟨r27,⟨r28,r29⟩⟩⟩,⟨⟨r30,⟨r31,r32⟩⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩,⟨⟨⟨r36,⟨r37,r38⟩⟩,⟨r39,⟨r40,r41⟩⟩⟩,⟨⟨r42,⟨r43,r44⟩⟩,⟨r45,⟨r46,r47⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r48,⟨r49,r50⟩⟩,⟨r51,⟨r52,r53⟩⟩⟩,⟨⟨r54,⟨r55,r56⟩⟩,⟨r57,⟨r58,r59⟩⟩⟩⟩,⟨⟨⟨r60,⟨r61,r62⟩⟩,⟨r63,⟨r64,r65⟩⟩⟩,⟨⟨r66,⟨r67,r68⟩⟩,⟨r69,⟨r70,r71⟩⟩⟩⟩⟩,⟨⟨⟨⟨r72,⟨r73,r74⟩⟩,⟨r75,⟨r76,r77⟩⟩⟩,⟨⟨r78,⟨r79,r80⟩⟩,⟨r81,⟨r82,r83⟩⟩⟩⟩,⟨⟨⟨r84,⟨r85,r86⟩⟩,⟨r87,⟨r88,r89⟩⟩⟩,⟨⟨r90,⟨r91,r92⟩⟩,⟨⟨r93,r94⟩,⟨r95,r96⟩⟩⟩⟩⟩⟩⟩
 exact (bk 56 uCqa (bk 22 (bk 74 uCqb (bk 72 uCqc (bk 68 uCqd uCqe))) uCqf)) (load r)
private def bKG:=tree85 d (fun i=>[JBS,JBT,JBU,JBV,JBW,JBX,JBY,JBZ,JBa,JBb].getD i JBS) (fun i=>[(uBJ),(uSi),(uHg),((fun t=>jU (t%268435456) (t >>> 28))),(uAj),(uMG),(uFV),(uCU),(uAa),(uEM),(uDN),(uA3),(uJc),(uMQ),(uGG),(uS),(uK5),(uJt),(s 3 8 12),(uB6),(uK6),(uIn),(uSz),(uO),(uWD),(uJ),(uas),(uOY),(uWC),(uMe),(uHG),(uAL),(uCV),(uDR),(uEX),(uFi),(uN0),(uJZ),(uAD),(uAv),(uQE),(uKu),(uJi),(uCn),(uK7),(uAP),(uAJ)].getD i (uBJ)) (uBJ) 6 4 6
theorem uClx {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ}
 (r0:bZBg x18 x8)
 (r1:bZAz x18 x8)
 (r2:bZAt x19 x8)
 (r3:bZF8 x19 x29 x18)
 (r4:bZCW x19 x8 x29 x18)
 (r5:bZx x20 x29 x8 x6)
 (r6:bZBg x20 x13)
 (r7:bZH7 x21 x18)
 (r8:bZGF x21 x18 x6 x16)
 (r9:bZBa x21 x18 x6 x16)
 (r10:bZJk x22 x6)
 (r11:bZBf x22 x21)
 (r12:bZDH x22 x6 x21)
 (r13:0≤x23+x32+x4)
 (r14:bZAV x23 x32 x4 x15 x5)
 (r15:bZDW x14 x24)
 (r16:bZDW x15 x25)
 (r17:bZFC x4 x5 x9)
 (r18:bZKP x4 x5 x10)
 (r19:bZLR x4 x5 x10)
 (r20:bZGw x15 x11)
 (r21:bZAf x6 x12)
 (r22:0≤x6)
 (r23:0≤1+x16)
 (r24:bZCB x6 x16 x26 x30)
 (r25:bZAy x29 x26 x14)
 (r26:bZBM x29 x26 x14)
 (r27:0≤x18)
 (r28:bZAz x18 x29)
 (r29:bZIQ x8 x17)
 (r30:bZDk x30)
 (r31:0≤1+(-1)*x0)
 (r32:0≤x32)
 (r33:bZEv x26 x7 x0)
 (r34:bZBM x3 x7 x15)
 (r35:bZCJ x29 x18 x8 x6 x4)
 (r36:bZC3 x19 x6 x4)
 (r37:bZCr x26 x14 x6 x4 x13 x3)
 (r38:bZAt x27 x22)
 (r39:bZHR x27 x5)
 (r40:bZBI x28 x23)
 (r41:0≤x14)
 (r42:0≤x15)
 (r43:bZAt x30 x24)
 (r44:bZAt x0 x25)
 (r45:bZEn x14 x18 x6 x3)
 (r46:0≤x31)
 (r47:bZHW x4 x5 x9)
 (r48:bZIY x10 x2)
 (r49:bZCV x1 x7 x14 x32 x15 x31)
 (r50:bZGf x15 x11)
 (r51:0≤-10+(-2)*x17+x28+(-1)*x7+(-2)*x12+(-1)*x1+(-2)*x5+(-1)*x2)
 (r52:bZV x7)
 (r53:bZa x11)
 (r54:bZV x12)
 (r55:bZFM x10)
 (r56:bZEW x9 x10)
 : False := by
 exact Gap74.uci (jYi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32)
  (b 28 (b 14 (b 7 (b 3 jVw1 (b 5 (b 4 jVW9 (l jVll)) (b 6 (l jVlm) jVSd))) (b 10 (b 8 (l jVln) (b 9 jVey (l jVez))) (b 12 (b 11 jVe0 jVMV) (b 13 (l jVe1) (l jVw3))))) (b 21 (b 17 (b 15 (l jVlo) (b 16 (l (o jVLl jVCW)) (l jVXA))) (b 19 (b 18 (l jVlK) (l jVlL)) (b 20 (l (q jVlM)) (l jVlN)))) (b 24 (b 22 jVeZ (b 23 jVE3 jVe2)) (b 26 (b 25 (l (q jVlp)) jVSm) (b 27 jVSn jVBo))))) (b 42 (b 35 (b 31 (b 29 jVXB (b 30 jVe3 jVLQ)) (b 33 (b 32 jVBh jVDO) (b 34 jVSo jVSe))) (b 38 (b 36 (l (o (q (a (a jVd jVn) jVA)) (q (a (a (a jVM5 jVn) jVQ) jVAl)))) (b 37 jVe4 (l jVlq))) (b 40 (b 39 jVSp jVXC) (b 41 (l jVSq) jVCJ)))) (b 49 (b 45 (b 43 jVCY (b 44 (l (q jVet)) jVMS)) (b 47 (b 46 (l jVSf) jVCl) (b 48 (l jVlS) (l jVlT)))) (b 53 (b 51 (b 50 (l jVlr) (l jVlV)) (b 52 (l (q (a (a (a (a (a (a (a jVDK jVAo) jVu) jVF) jVAP) jVe) jVAv) jVH))) jVJs)) (b 55 (b 54 jVES jVDM) (b 56 (l jVcS) (l jVwv)))))))
  (d 40 (bKG 0x18b66ee023f1f8a4a118c3f287a92806012004435642137bf1f8a4a118c3f287a9280644c00886a128446714c127e69284e3f28004d280654055883f9078befcd2509c7e50009a500c980027107f20f97cfcd2509c7e50009a500ce802b15e41d0383a366ee020fc3f5822821ae09a796004aa1d2c41d2bfe1fac11410d704d3cb113543a42483a4f14c121f89c2509bc20017d651e111883f90748e7e67094237840017d686207f20c8fdf89c2509bc20017d672e2315e41a1b8278931b377010f8f94201361e4100122003e3d6520e0bff1f99c2508cda3d58c611913213fab509422138a49f9a4a17d001346100ca80bfa10fe41844650240f8fd951a2f40129881a4006e50a3f183084ca0481f0766ee021f1f284026c3c8200245408c78083ca41f0b9f8fc52508db4f523080646c217d0041ea128480f14fcd2509f400268c2019d003fa15e41d038233) (d 54 JBS (d 49 (d 12 (bKG 0x1a0e6ee0fe7f10f8c3633922ee31091e1f2d1a2ee25786132dc57f09e19619763861045fae79746d94af90855fbb8083f8ff70cb0c75c7c67d3c5d23803160a6db24144fab90b14ffc7f7b2c31d7e19f5302e304723b14db648289f50aa15a1c51fe13c32c337c30822e17b9e5d263d94af908192120a83e8047548892222551902460144f9e27570dc209100847a08a0a88029050480184b9c5f8ff43eb2c3017db3ea638608e43b14c34f8648289f50550c11ffc7f7b2c31db67d4c0b8c11c8ec535f8648289f50aa15a1ce0fe503eb2c33ec2089b1c30473d10480c9f0ca57c8527f1fe54cb0cfb08226c05c608e7a20909ae194af909cee29a1f) (d 15 (bKG 0xe16906825b8e3f8fe13c32c31c98bac2091f247a28bf02e70923fc854ff10fe3f84f0cb0c736c7d1e2ea1c934208a2e4e34f572153fdfc7f3d9618e98f63ea605d2391588259363869ea1542b7f9c3f84f0cb0d7658412fd724f452fc32927f907191940a83e3fc2786586fb0825c2f724f4526b86524ff21239f56e10723f5fe482fae2c358b0476ac788f70d45c7a8a1419859243969d431950c24a2860410fdfcbf89370b2b0b1736b1f11e47542e3ea14144c5d0e2d3d48c5486af73827f9ffc505fdf1e378f027f5e7bb7ef600bf3f017df14350a4dca0ae6165132c2007e13821fc7f3c2fb66c587567d860c4d582f8bc736998b3ecd964c99a2f43577ff2fe7c27d9998983a99f30c0c235304f89e24cd31899f3332c4c4c68a684148cd0841f107e4c4c4f1f002402e0e0932611244c83a0c123301407cff913f0f2f0f7de0e0e4e78bf7df32ff0f2820084ce847424a4650360f9cdc3f9fcc7cd8c6338da58847e9ef6be0bb88a9fc60e3132a1707ffabeb02e30d34d8411fcf5df6bf0ca49fe41c6464c2a0fee103f9fcc7c63633b59e9c5cd1cf441195939a400f4bc60e3132e1907e17fa7f580f8c34d361047f217bbed35c32927f9099ceeea25b841c17e3fdf264c18b6ccf5461c18c0e78acc02f4c1a6670d3a34856fa0d9be7f3fb98cc31da675299619839cad81799ad9c69a1d14acfca0e4132e1c07ce4fc7fd17d3260c04ed98f5464c0873484093164dc58746aa8862d71fc7f3d9618e6d8fa98171823915882597e1a7a8550a99e71fd41f363637b1092ce309c64a483034f18d153f8c1c62660300fff9532c37d84126c05c608e4a22109ae19493fc84ec7dc20e09f9ff705f36363027d67a5636439e906505e42702ee7003d2f1848c4cc8761f7f3fb958d8ced67a560b990e7a41bc9cd2007a5e307189970c03e709fe7ff7417f378de3c09fd79ee578de1cfa4e5000bf3f017df0c330e0e7b9415cc2ca2668490f9ff3fee95e378f3ed79ee5782f9e1cfa4e502fe3c661987073dca2b984944cc07e1f3821955137dbc035f8a45) (bKG 0x6ed1c041c5f8ff09e196180b9e8302718fa3fae49a10451741a7ab90ba3e3f8fe13c32c31c7a24e31f478bdc934208a2e834f572161fce17e3fcf658602e790c70c7d4c70cf21588259721a7a82a85d177f1fcf658638f27863ea605c6791588259721a7a8550adfe293a0e123f84f0cb0d76386104bf5c93d14db2927f907191940a83fa84706455630a7f03c1f718c67f1086518407890f02177e652423c450ae1e3fb07cf3337e44634c40f230f230b95b8e2c544e1e60e213341907ff81f67197ce2124e03cc8781d7e651f114228392ff09e1961b7c30825c2f724f45267b2927f9091ce8921f))) (bKG 0x71068ddc040bf1fe7b2c301739642eb1f534470844412c9b2d3d5c8591717e3fcf658602e72c85d63ea688e42b104b26cb4f50550b4ee298243f84f0cb0cf1e2eb08247c91e8a36ca48ff2125df846d42057f44c7f05ce78e381fbf0c30c12cf007c049001407efcb4d1041442838c8cf07c1ffed0fe0b9cf1c703f7e18618259e00f849200300fdf969a208287d071919e0f43e7f8feb9df13d31cc98f09f73142867693fce1dee6351549394ae6105132c1e07c55a1fc8f960c1831e0d182047d3bb662893f107181920a43e2fe0bd7166c59179e8cd88103cb8f262fbd7d98509c38f1ba18dbdfc607d618619ebb0821cb1cf23a64824b6ca4930cfe42cb3da103e3fe28d24c73260c13ce4cc68d18409d489ff06cc6d2b52128a26125132e1e87df0ff8529133313030278e4e61a1a427a989ff83732d4d4c2851424a46583b0f97f05eb8b362c8bcf0e48ed88109cb8f17ce9dcd98507c6e8615f147f09e19619e3c5d61048f9e5d1b652be421abbbab8083049fb8bee718c0fbe109567081e0248ca0bdf2a5350f42a938a1fd1f1fde78e381fbf0c30c12c534303e024b0d0fdf969a2082885071919e0f43ffa2c7ee718c0fbe108405118207810a1201f7ca9400087a0c2233e1b07cfdc5f738c607df084ab3840f003642505ef95f50f42aa798247ee2fb9c6303ef842559c207a2646505ef9529a88a1553c7e8f2fb9c6303ef842559c207a2428bdf2a53511429a38fdc5f738c607df084ab3840f48c84a0bdf2bea228534714d308341eddc040fe3f9532c31c72c41c0b8c7d4c35c934410826c40d3d5c85f3f7f1fcf658638e5823963ea61ae45620964d821a7a8550b26e2929455fe7cdc4ccc4c89f0c1ccc28283d3ccd09f1c8c0c8d0d0c4ca9291c1d8ae849408e0861fbfc79b899989913e18399850507a799a13c193918195a1a18995252383b13d092811d1143fc37087f1fc278658638e3f963e8f650e49a104517171a7ab90b26e3f8fe7b2c31c72cf2c7d4c324722b104b26cb4f50aa159fc94a2aff3e6e26662644fce6614141e9e664604f8e46064686e654948e0ec57424a046c410fbf2626243de002a6403cc04bc49100f0e83048cc8501f15dd5c0908fd43f738c607df000eb18c20788d22301f7c884f43d0ae5efd43f738c607df000eb18c207a3e44603ef9109e89a15c9c43f458fdce3181f7c003ac63081e27a0201f7c8901fa1e85b2f3f478fdce3181f7c003ac63081f34087df290403f44d0b24e29bbb8081fc7f3d9618e38fe58fa9861823842220966da7ab90a8fefe3f9ecb0c71c7f2c7d4c30c11c8ac412cdb4f50aa153fc53fca99619e3f961044d8618239e8824263d94af90a22e5f))))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨r21,⟨r22,r23⟩⟩,⟨⟨r24,r25⟩,⟨r26,r27⟩⟩⟩⟩⟩,⟨⟨⟨⟨r28,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,r34⟩⟩⟩,⟨⟨r35,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩⟩,⟨⟨⟨r42,⟨r43,r44⟩⟩,⟨⟨r45,r46⟩,⟨r47,r48⟩⟩⟩,⟨⟨⟨r49,r50⟩,⟨r51,r52⟩⟩,⟨⟨r53,r54⟩,⟨r55,r56⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKH:=tree85 d (fun i=>[JBc,JBd,JBf,JBg,JBe,JBh,JBi,JBj,JBk,JBl,JBm,JBn,JBo,JBp,JBq,JBr].getD i JBc) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uVP),(uBJ),(uCn),(uK3),(uWD),(uWe),(uE4),(uBL),(uHv),(uCV),(uAP),(uZ0),(uZs),(uAL),(uJ),(uBQ),(uZ7),(uas),(uCW),(uA),(uIq),(uTQ),(uCJ),(uN1),(uVS),(uAA),(uS),(uK7),(uaz),(uWg),(uEX),(uAj),(uAD),(uWf),(uWJ),(uSu),(uQs),(uK6),(uHG),(uQu),(uDW),(uKE),(uUx)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 4 6
theorem uCly {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ}
 (r0:bZAz x18 x8)
 (r1:bZAt x19 x8)
 (r2:bZF8 x19 x29 x18)
 (r3:bZCW x19 x8 x29 x18)
 (r4:0≤x20)
 (r5:bZx x20 x29 x8 x6)
 (r6:bZBg x20 x13)
 (r7:bZGF x21 x18 x6 x16)
 (r8:bZBa x21 x18 x6 x16)
 (r9:bZJk x22 x6)
 (r10:bZBf x22 x21)
 (r11:bZDH x22 x6 x21)
 (r12:0≤x23+x32+x4)
 (r13:0≤x23+x15+x5)
 (r14:bZAV x23 x32 x4 x15 x5)
 (r15:bZMF x24 x27 x32)
 (r16:0≤x24+x0+4*x5)
 (r17:bZBz x24 x27 x32 x0 x5)
 (r18:bZDW x15 x25)
 (r19:bZFC x4 x5 x9)
 (r20:bZKP x4 x5 x10)
 (r21:bZLR x4 x5 x10)
 (r22:bZGw x15 x11)
 (r23:bZAf x6 x12)
 (r24:0≤x6)
 (r25:0≤1+x16)
 (r26:bZCB x6 x16 x26 x30)
 (r27:bZAy x29 x26 x14)
 (r28:bZBM x29 x26 x14)
 (r29:0≤x18)
 (r30:bZAz x18 x29)
 (r31:bZIQ x8 x17)
 (r32:bZDk x30)
 (r33:0≤1+(-1)*x0)
 (r34:0≤x32)
 (r35:bZEv x26 x7 x0)
 (r36:bZBM x3 x7 x15)
 (r37:bZC3 x19 x6 x4)
 (r38:bZCr x26 x14 x6 x4 x13 x3)
 (r39:bZBf x27 x22)
 (r40:bZAt x27 x22)
 (r41:bZHR x27 x5)
 (r42:bZBI x28 x23)
 (r43:bZEY x28 x24)
 (r44:0≤x14)
 (r45:0≤x15)
 (r46:bZAt x0 x25)
 (r47:bZKO x18 x17)
 (r48:bZEn x14 x18 x6 x3)
 (r49:0≤x31)
 (r50:bZHW x4 x5 x9)
 (r51:bZIY x10 x2)
 (r52:bZCV x1 x7 x14 x32 x15 x31)
 (r53:bZGf x15 x11)
 (r54:bZMw x17 x28 x7 x12 x1 x5 x2)
 (r55:bZV x12)
 (r56:bZJV x8 x19 x14 x7)
 (r57:(0≤-1+x4+(-1)*x5+(-1)*x10+(-8)*x9∨0≤(-1)*x4+x5+x10+8*x9))
 (r58:bZB4 x13)
 (r59:(0≤-2+x4+(-1)*x5+(-2)*x10+(-7)*x9∨0≤1+(-1)*x4+x5+2*x10+7*x9))
 (r60:bZa x11)
 (r61:(0≤1+(-1)*x4+(-1)*x5+x9+(-1)*x12+(-1)*x29+x26+x14+(-2)*x18+x32+(-1)*x7+(-2)*x15+11*x10+x17∨0≤-2+x4+x5+(-1)*x9+x12+x29+(-1)*x26+(-1)*x14+2*x18+(-1)*x32+x7+2*x15+(-11)*x10+(-1)*x17))
 (r62:bZa x9)
 (r63:(0≤-2+x6+(-1)*x12+(-1)*x26+(-1)*x7∨0≤1+(-1)*x6+x12+x26+x7))
 (r64:(0≤-1+4*x9+(-1)*x29∨0≤(-4)*x9+x29))
 (r65:(0≤2+(-1)*x18+(-1)*x29+x15+7*x10+x17+x7+x12+x31∨0≤-3+x18+x29+(-1)*x15+(-7)*x10+(-1)*x17+(-1)*x7+(-1)*x12+(-1)*x31))
 : False := by
 exact Gap74.uci (jYi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32)
  (efAE jVWz jVeX jVW9 (l jVll) jVB1 (l jVlm) jVSd jVey (l jVez) jVe0 jVMV (l jVe1) (l jVw3) jVW0 (l jVlo) (l jVw4) (l jVlJ) (l jVw5) (l jVXA) (l jVlK) (l jVlL) (l (q jVlM)) (l jVlN) jVeZ jVE3 jVe2 (l (q jVlp)) jVSm jVSn jVBo jVXB jVe3 jVLQ jVBh jVDO jVSo jVSe jVe4 (l jVlq) (l jVls) jVSp jVXC (l jVSq) (l jVe5) jVCJ jVCY jVMS (l (o jVCh (q (a jVFu jVT)))) (l jVSf) jVCl (l jVlS) (l jVlT) (l jVlr) (l jVlV) (l (q (a jVw6 jVH))) jVDM (l (o (q (a (a (a jVCp jVh) jVq) jVF)) (q (a (a (a (v 8) jVi) jVK) (v 7))))) (l (o (q (a (a jVLD jVD) jVNf)) (q (a (a jVDQ jVB) jVIO)))) jVKX (l (o (q (a (a jVSF jVAA) (m (-7) (v 9)))) (q (a (a jVSG jVAG) (m 7 (v 9)))))) jVES (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a jVJa jVE) (v 9)) jVN) jVw) jVV) jVK) jVAq) jV3) jVF) jVAe) jVFN) jVT)) (q (a (a (a (a (a (a (a (a (a (a (a (a jVaR (v 5)) jVC) jVI) jVd) jVs) jVq) jVA0) jV5) (v 7)) jVAX) (m (-11) jVB)) jVg)))) jVGX (l (o (q (a (a (a jVQu jVN) jVs) jVF)) (q (a (a (a jVGJ jVI) jVV) (v 7))))) (l (o (q (a (a jV2 jVB0) jVw)) (q (a jVB9 jVd)))) (l (o (q (a (a (a (a (a (a (a jVTp jVw) jVM) (m 7 jVB)) jVT) (v 7)) jVI) jVt)) (q (a (a (a (a (a (a (a (a jVAa jVZ) jVd) jVo) jVMR) jVg) jVF) jVN) jV1)))))
  (d 52 (d 42 (bKH 0x37380b03390813f2c48932251c84084cc09c32271c9a4283e7efa24276b40601f9f8c13a439251910425c139c3139437467ef41509314460820a140d40e6b9081f984250a34002faca3c20f7ef8827ac040177ecc43451400bc5d77ef0509c5c06c1e483393f6221a28a005e2e2683bf787e2a03085088460735c9fb110d145002f170f2c1dfbc3f170184284424039228217) (d 55 JBc (d 56 JBd (d 11 (bKH 0xe4ac48443f8d30f326140e22703ca1e41364c3bfa02e543c0e2142a1781c7f1a61e64e281a44e0b943c826c9877f605ca8781c428542f038e0fe34c3cd1c889c0f6187904d930efec7c5950f038850a85c07064fc11b2644a39081121003b0089cb204e47cfd39487c5b500c08e3f81ee71a3c214a1783d115f1efe9e93e27088130fcfc721c9f0c0981d0c3809490efde5438182284c2703bb032b1113fd7ff0e5e5e1e0e7ee0fe0cf3904f569e3e1aa61e185ebac9d3102111e0bf6c05948cd090079fd9fc11d99989813ef30444532103b8104027974704535c8ba41110f1bea80f86ecab110bf5ff32c3057bf017a58e102390ec535c2e4144fa82a05a2ffebf99ce301f7c085940b88007a2f0b5c5d020f0f84c0b04eaa219) (bKH 0x1c2472107f34c79a732e449c0f50f2665871dfd9f2c59e1e07109980bc0ebc14ecf4c9ddb3a373cf8f1e472c7f88104c98b0473d489e3e7963fd428220c08f101e2fff2f2f2b358ac7ae2f1daac64323b9dc5e171eb99d18e2f1f5ac9645b1b86c7b60415ba2e8f00cec2f8febfbe2cd8b3cbcb3ec306466c17bdcda662d77967da64c999e1b2bd1fabf987b1e670f67c89381ee0f5e57f67cb164a23007109980c40ef4ec39e1bc74f1f9619658e3f38f62084b83f3987e8ebce3d8a82a22104142e1d81d17f37938ad562b3cb8bc772b190c96eb71785cf66a74db9e1c5e7ab994ca3070121810c0f66808a0329dfd0f338c7a31ac422780f83c4e8dfcc7ea51f0f02843bb0309faffccb0c1ce7b00b9cb274b4470844412c9b1e0bbd1d5c048c90c070074fd7fe3260c1ce798b0e4c9a93421cd21024c998fb2e8d5500c52e8883c393f3fa8ce3478844f01e643c46351869fd3d4a3e1e0529f06be7f894a10ff5f29388400c28000a01604db05ba304d008112190d00e5f9ff8c9830ffaee4c9a93260439a420498b013b765d1aaa018a5dd5e720678765f1fd7f7c59b16797cec306466c17969cda662d77ced3264ccf0cd1e8ba7f43cce31e1e9e2113c079a0e8dfcc7ea51342401421dd8297fbbfbf13331306fc27ce618184e4e1e5e926e98d315de3ba278c4c23034c203f1baff77f6e2666260df84f9cc30309c9c3cbd2cdd33a62bbc7744f18984606b84948cc8880745c87f7865863c9361044d8e19e0968dfc63da491fe0283fbb3fafef0cb0c7449b08226cb3c12d38b9e2ef0923fc054774419c8417bfd9c6787cf0852702e6a0126939eff3d294d3c2637bf9cb2c33e26c105142f7113259eff368a2989cc0506713f0448932251c840890c01d9044e3982683e7e9ca4484d90940ccbeecac44c7ecff8194ca613090f709f043c93894484131383d2a130994d73892b92beaa5016623322401c40febf99ce301f7c085940b8800799e04eb8b884c3e0b02c13a7f67f1e66662604fd91114cac0ee2c89e5cad39ae45c888988f7c04948cb07a0765172107f03dce347842942f07a127a71efe9e9493138440a0ae7f03cc671a3c214a1783d0ba3dfd3d2926270881395dd95888bf5ff32c30575f805e9638408e42b104b2e1bd41502a27887f5fcce7180fbe042ca05c4003d0f809d71710987c2605827febf9cb2c31db082685ee6aed70b84131784c07191930b00eaa257))))) (d 42 (bKH 0x1b9d1c89058435b691610c6585d818fc43f9284631b43d0040400c03010054f16024678fe61fece301e079bc3f08c25080f00262509d3d422038894c064074429d9c84058935c492984905ada45a58419f887ee1284631b43d0040400ce02012d09109026638fd7ec4c407039b87c04080074482024301212030494c85a0746cd01140653822b) (d 55 JBc (d 56 (uAA 0x94414220205a81) (bKH 0x7224061c7e7c1610f579d981e04afcfdf31e631e01e4f88951148d01eadc9f2a5529c18426683203bf19f3f4e66618f60f4e4438fce3bf4e2c2c8830850985807800a996fd3f7dc4ccc4c93c2784f1636a614145e5e16ded339f1f167cd29289c1d318082919c1200eaaf3f39891c1c1c0a80198362ce7b60fa2102e0a123341681e0a01a8ba3c5c90498688e8940c22a381d03fdac9e7197d62127d5e4f52918335f4475dfcfcb1d963179d8e11d6c8212e717eba6fe73d960b0f17820826583903baefe7a58ecb18bd5c23ad90425ce2f5b40f7f39ecb0f1798bd604104cb87607b8bfd37fd38797879fa1817c13d793b918ff83299f67c18f7ab10d48d00ea9fc8ff32c33d31ec9d2c0ba470844412c7bf8c78b9d3d5c058df161c7e10f58179e04eacfc5fd13e767b1d91de8ef271fd880409733ab3c9672f25fc9c7f6a050135d16044ab8fcff6318c87980f4f108787e78f7f4f52918483f3979fdf899989913c385838da987070f7838f13ef9fc38f9a7271f13c0e69efe8799c643c0f702f62113c78781d1bf98fd4a268488816a7f97f99619e98f64e9605d2391588258f7f18f173a7a8540b0eeacfc443adfcb4162b058dc8817110a010873b8dd4077f04012a15ee01951dcbdfd68595859ba68b9124133823d7372e01f7f1a100a4d0aee0349ff3fb84a13a4652009a819d002efc4d8af01041de05870417e7f6865867b6c2093658239288840179fe6d249fe02b9baf3b056f8ff4fe93c99989927a4f9cc2828bcbc2cac24f39484809daafce694944e0e98c0852f37c7fa7f7626662649e93e730a0a2f2f0b2b0923272909251b55f9cd29289c1d71065e897e7f43cce321ee9e21279c203e684245e7f9ea53e1e0592710fe7fb432c33db61049b0c30472511081cb0ff9b4927f8081919a0d00e0c9fafe89cb362c8bf7610227363c58502f0cf50a4409ebfcfc194489ba1781e47d3faff44f26662644fdcc28291ccc4c4c2409f348480913d18bfe734a4a4ce8570418bab117f3fb432c33cb828226ca0473d10481d3fa0ba57c052df3f9fda19619e5c12113618608e7a20903a7f4174af80ae1efcfdc2509cba40134a019d005a7ef8af010c1dd7606562217ebfc6596182b9c7f20bd2480470d10412cb86e13a80b1fe482c2027f67f1e1226662604f04f9604f4888a656265204f1a8e121c5c9ac1172222623df0223dc4fecfe1c4c4ccc4c09e09f3c09e91114cbc4ca409e2d0c2424a537822e4444f68470447b89fd9fcb84899989813c13e3813d22229938994813c7a5848497267045c8f8af6c084ef16104fe73f9e2498e64c13c27d90a42cc6b262c48279a53891c37244f1164291223afc092899c1240e9fce7f1c9931cc982784fb2148598de4c78904f2ca3122469489e22c852276511c12513382481dfd7f38219618e3ae104d32470d30524f80ba0513c5e602d73cfd9f96244991204e09c789d9179264c20138e94204289e2bb4041094b874071c5faff996182b9c785e64e96582390ac412d1b5750540ac9e483faff32c31c74c74c9d2c324722b104b26c7b5750a815b7dfd7f99618e39b64e9618608e45620964f8f6aea1502a3ba25f)))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r33,r34⟩,⟨r35,r36⟩⟩,⟨⟨r37,r38⟩,⟨r39,r40⟩⟩⟩,⟨⟨⟨r41,r42⟩,⟨r43,r44⟩⟩,⟨⟨r45,r46⟩,⟨r47,r48⟩⟩⟩⟩,⟨⟨⟨⟨r49,r50⟩,⟨r51,r52⟩⟩,⟨⟨r53,r54⟩,⟨r55,r56⟩⟩⟩,⟨⟨⟨r57,r58⟩,⟨r59,r60⟩⟩,⟨⟨r61,r62⟩,⟨r63,⟨r64,r65⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcY {zF zH zP zPay zQ zR zT za zb zd ze zg zg1 zh zi zk zm zo zpi zs zth zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za≥0))
 (r6:(zh≥(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r9:(zm≥0))
 (r10:bZP0 zm zth)
 (r11:bZGL zm zi zk)
 (r13:(zy≥0))
 (r14:(zy≤1))
 (r16:(zF≤1))
 (r17:(zzd≥0))
 (r18:bZPj zo zd zF)
 (r19:bZLj zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))→((((zth-zm)-zi)-za)=(2*zR))))
 (r21:bZF4 zm zth zi za zR)
 (r22:bZDU zo zg za zR zth zm zQ)
 (r23:bZCT zpi za zi zm ze zh)
 (r24:bZD0 zpi zT)
 (r25:((zs>0)→((zs≤(max ((-zzd)-zR) ((-zg1)-zT)))∧((4*zs)≤(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg≥0))
 (r29:(zg1≥0))
 (r30:((ze=1)→((zy=(if (zg>0) then 1 else 0))∧(zF=(if (zg1>0) then 1 else 0)))))
 (r33:(((zb=1)∧((za=0)∨(zm>0)))→((zm+1)≤(zk+(2*zi)))))
 (r41:((zg>0)→(((zm+zi)-ze)≤(za+(2*zQ)))))
 (r42:(zyy≥0))
 (r51:(((ze=1)∧(zi=0)∧((zo%2)=0))→((zm≤za)∨((2*zm)≤zh))))
 (r62:(((zR-zT)%8)=0))
 (r63:(((zR-zT)-((zR-zT)%16))≤zPay))
 (r83:bZBU zP zd zg zzd zg1 zyy)
 (r85:((zg1%4)=0))
 :0≤((((((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(9*zi))+((-2)*zb))+(1*zP))+(2*zT))+(1*zPay)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx5:ℤ:=(max (za+3*0) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zR-zT)/16)
  let zdq13:ℤ:=((zg1)/4)
  let zdq14:ℤ:=((za)/2)
  exact uClu (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq11) (x10:=zdq12) (x11:=zdq13) (x12:=zdq14) (x13:=zdq3) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=zmx1) (x20:=zmx2) (x21:=zmx4) (x22:=zmx5) (x23:=zmx6) (x24:=zmx7) (x25:=zo) (x26:=zpi) (x27:=zs) (x28:=zth) (x29:=zy) (x30:=zyy) (x31:=zzd)
   om30
   om5
   om54
   om51
   om44
   om33
   om28
   om15
   om16
   om81
   om137
   om160
   om138
   om205
   om170
   om139
   om67
   om35
   om115
   om116
   om73
   om39
   om147
   om156
   om31
   om2
   om0
   r5
   (om27 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om3 r14)
   (om14 r16)
   r17
   (om9 r18)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om58 r20)
   (om91 r21)
   (om17 r22)
   (om206 r23)
   (om141 r23)
   (om12 r24)
   (om36 r25)
   (om83 r25)
   r28
   r29
   (om190 r41)
   r42
   (om48 r62)
   (om157 r63)
   (om106 r83)
   (om37 r85)
   (by clear * - no;omega)
   om154
   (by clear * -;omega)
   om6
   om267
   om359
   om268
   (by clear * -;omega)
   om8
   om135
   om360
   om758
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
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om117
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om154
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx5:ℤ:=(max (za+3*0) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx9:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq10:ℤ:=((zo)/2)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zR-zT)/16)
  let zdq13:ℤ:=((zg1)/4)
  let zdq14:ℤ:=((za)/2)
  exact uClv (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq10) (x10:=zdq11) (x11:=zdq12) (x12:=zdq13) (x13:=zdq14) (x14:=zdq3) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zm) (x20:=zmx1) (x21:=zmx2) (x22:=zmx4) (x23:=zmx5) (x24:=zmx6) (x25:=zmx7) (x26:=zmx9) (x27:=zo) (x28:=zpi) (x29:=zs) (x30:=zth) (x31:=zy) (x32:=zyy) (x33:=zzd)
   om5
   om54
   om51
   om44
   om33
   om28
   om15
   om16
   om81
   om85
   om88
   om75
   om103
   om100
   om76
   om107
   om67
   om35
   om116
   om73
   om45
   om325
   om42
   om2
   om0
   om39
   om147
   om156
   om31
   om2
   om0
   r5
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   r13
   (om3 r14)
   (om14 r16)
   r17
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om58 r20)
   (om91 r21)
   (om17 r22)
   (om78 r23)
   (om12 r24)
   (om36 r25)
   (om83 r25)
   r28
   r29
   (om77 r30)
   (om102 r30)
   r42
   (om346 r51)
   (om48 r62)
   (om157 r63)
   (om106 r83)
   (om178 r83)
   (om37 r85)
   (by clear * - no;omega)
   om6
   om108
   om699
   om8
   om359
   (by clear * -;omega)
   om268
   (by clear * -;omega)
   (by clear * -;omega)
   om93
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx5:ℤ:=(max (za+3*0) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx8:ℤ:=(if 0<zg then 1 else 0)
  let zmx9:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq10:ℤ:=((zo)/2)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zR-zT)/16)
  let zdq13:ℤ:=((zg1)/4)
  let zdq14:ℤ:=((za)/2)
  exact uClw (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq10) (x10:=zdq11) (x11:=zdq12) (x12:=zdq13) (x13:=zdq14) (x14:=zdq3) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zm) (x20:=zmx1) (x21:=zmx2) (x22:=zmx4) (x23:=zmx5) (x24:=zmx6) (x25:=zmx7) (x26:=zmx8) (x27:=zmx9) (x28:=zo) (x29:=zpi) (x30:=zs) (x31:=zth) (x32:=zy) (x33:=zyy) (x34:=zzd)
   om30
   om5
   om54
   om51
   om44
   om33
   om28
   om15
   om16
   om81
   om85
   om88
   om75
   om103
   om100
   om76
   om107
   om67
   om35
   om115
   om116
   om73
   om42
   om45
   om325
   om42
   om2
   om0
   om39
   om147
   om156
   om31
   om2
   om0
   r5
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   r13
   (om3 r14)
   (om14 r16)
   r17
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om58 r20)
   (om91 r21)
   (om17 r22)
   (om232 r23)
   (om78 r23)
   (om12 r24)
   (om36 r25)
   (om83 r25)
   r28
   r29
   (om104 r30)
   (om77 r30)
   (om102 r30)
   (om145 r41)
   r42
   (om346 r51)
   (om48 r62)
   (om157 r63)
   (om106 r83)
   (om37 r85)
   (by clear * - no;omega)
   om108
   om8
   (by clear * -;omega)
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om241
   om268
   om360
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om135
   (by clear * -;omega)
   om697
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om117
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx5:ℤ:=(max (za+3*1) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx8:ℤ:=(if 0<zg then 1 else 0)
  let zmx9:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zR-zT)/16)
  let zdq13:ℤ:=((zg1)/4)
  let zdq14:ℤ:=((za)/2)
  exact uClx (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq11) (x10:=zdq12) (x11:=zdq13) (x12:=zdq14) (x13:=zdq3) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=zmx1) (x20:=zmx2) (x21:=zmx4) (x22:=zmx5) (x23:=zmx6) (x24:=zmx8) (x25:=zmx9) (x26:=zo) (x27:=zpi) (x28:=zs) (x29:=zth) (x30:=zy) (x31:=zyy) (x32:=zzd)
   om30
   om5
   om54
   om51
   om44
   om15
   om16
   om70
   om80
   om62
   om97
   om89
   om63
   om107
   om35
   om42
   om42
   om39
   om147
   om156
   om31
   om0
   r5
   (om50 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om59 r11)
   (om3 r14)
   (om14 r16)
   r17
   (om20 r18)
   (om1 r19)
   (om101 r20)
   (om121 r21)
   (om17 r22)
   (om65 r23)
   (om12 r24)
   (om36 r25)
   r28
   r29
   (om104 r30)
   (om102 r30)
   (om129 r41)
   r42
   (om48 r62)
   (om157 r63)
   (om106 r83)
   (om37 r85)
   (by clear * - no;omega)
   om8
   om108
   om6
   om359
   om268
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(min (zdq0) (zth-zm))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx5:ℤ:=(max (za+3*1) (zmx4))
  let zmx6:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx7:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx9:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zR-zT)/16)
  let zdq13:ℤ:=((zg1)/4)
  let zdq14:ℤ:=((za)/2)
  exact uCly (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=zdq0) (x9:=zdq11) (x10:=zdq12) (x11:=zdq13) (x12:=zdq14) (x13:=zdq3) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=zmx1) (x20:=zmx2) (x21:=zmx4) (x22:=zmx5) (x23:=zmx6) (x24:=zmx7) (x25:=zmx9) (x26:=zo) (x27:=zpi) (x28:=zs) (x29:=zth) (x30:=zy) (x31:=zyy) (x32:=zzd)
   om5
   om54
   om51
   om44
   om33
   om15
   om16
   om80
   om62
   om97
   om89
   om63
   om107
   om67
   om35
   om115
   om116
   om73
   om42
   om39
   om147
   om156
   om31
   om0
   r5
   (om50 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om59 r11)
   (om3 r14)
   (om14 r16)
   r17
   (om20 r18)
   (om1 r19)
   (om121 r21)
   (om17 r22)
   (om361 r23)
   (om65 r23)
   (om12 r24)
   (om36 r25)
   (om83 r25)
   r28
   r29
   (om102 r30)
   (om254 r33)
   (om129 r41)
   r42
   (om48 r62)
   (om157 r63)
   (om106 r83)
   (om37 r85)
   (by clear * - no;omega)
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   om93
   (by clear * -;omega)
   om108
   (by clear * -;omega)
   om109
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)

end ProximityPrize.SubmissionBinaryLower.uhf

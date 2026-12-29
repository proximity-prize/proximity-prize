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
private abbrev JA:=(uM 0x41cf450)
private abbrev JB:=(uB 0x5210087)
private abbrev JC:=(uA 0xbd4b4b)
private abbrev JD:=(uHj 0x3ebcb19a3827a439259048468f9a78e8794b0472cb6)
private abbrev JE:=(d 98 JD (uBp 0x5f0ebe1704db12e8ba2ee0f2a25da3864b74408297024fa77))
private abbrev JF:=(jU 7471510 0x2337f5011d999382fe6107e5e4e64f1d350ca06149f12e7231)
private abbrev JG:=(uEU 0x3d9e685e4a53897ab6b1d17072b2338f66463a4fd060602f6e6e77)
private abbrev JH:=(uB 0x5813a80)
private abbrev JI:=(d 135 (uB 0x40988bf) (uB 0x4d18a8c))
private abbrev JJ:=(jU 9603609 0xee1848841901dcc363f4b214e21ac6405718886383215a42fd86c5e861049290b3)
private abbrev JK:=(uAz 0x81aec884d)
private abbrev JL:=(uA 0xba4b4c)
private abbrev JM:=(uAz 0x80258d24e)
private abbrev JN:=(uWp 0xe310fb9c0af00915e48775a8266bdfc352540fb1fa7822431405195f6b14c1067)
private abbrev JO:=(d 97 (uEK 0xfc7e7c1af221c4a33434aa9045c53344a55fadc5a557) (s 4 11 26 0x244503a00a15910a1640501211205063c5412411c6900c8944602f91448801069059430a))
private abbrev JP:=(s 4 12 22 0x700c04ba10802619a03064414113028c04628c22367814643014474804859a878a)
private abbrev JQ:=(uDQ 0x5fbd7ce179ebd35ec9f563d7ca5ccff95e2d881052c1810befdbf)
private abbrev JR:=(uSf 0x1b8de3fc9fe47d22159b68df0800b3071de3caf6087f)
private abbrev JS:=(jU 5348116 0xdc6f2765c890fc8fa442b36d1be0933071de3caf6047f)
private abbrev JT:=(jU 4201234 0x2d8ea97306562ea84291d41474798106d4b445bb4)
private abbrev JU:=(uAR 0x801303758d)
private abbrev JV:=(uAR 0x8052c3758d)
private abbrev JW:=(uAc 0x200e435115ae62)
private abbrev JX:=(uAc 0x2009f35275284d)
private abbrev JY:=(uBl 0x28d4110d)
private abbrev JZ:=(jU 3187724 0x78cf8a0a21100563a12f06d)
private abbrev Ja:=(d 218 (jU 5350291 0xd9bd02949ef9303e68910e0f1d071a24d28287951bf0ff) JZ)
private abbrev Jb:=(uB 0x5a90087)
private abbrev Jc:=(uAF 0x4d52e82631008058)
private abbrev Jd:=(uBa 0x21d)
private abbrev Je:=(jU 12915221 0x413d02c51ea09f1afa77b4d3774d4d37b4d4d324b3bfbda4bda8514292825412f04f7c236e851)
private abbrev Jf:=(uEP 0x5f1489522f0b802d6897495954625c7662c57babf)
private abbrev Jg:=(uAA 0x9b58426621203c)
private abbrev Jh:=(jU 5282332 0x8c5efcf32ad2314e2e684934a60b23fb41720992912c928e4)
private abbrev Ji:=(uJA 0xc3108530882c332300c82210b00822f65b188272)
private abbrev Jj:=(uGo 0x3738bfd1f488d344da46f842059838ef1e7fa47497)
private abbrev Jk:=(uEl 0x804a429844161a11806430889042f65c20c250)
private abbrev Jl:=(uAR 0x8055c21490)
private abbrev Jm:=(uQX 0xe1ff3b6766cfd9446bf93f3e5c9a4f55178e94ba6424d4d9b4a13d80467c13f46e4d51c13)
private abbrev Jn:=(uY6 0x787cbaabba6e94f4689a5209c579b051125175d75365c8bd23061ebb7)
private abbrev Jo:=(jU 15045276 0x14b1c4466397594c9815722c68e67919467405857a4a33a604d19178383c5a28ce51913a3294611ca2fe2c916359cbde2ccca33a3a320e587f8b37)
private abbrev Jp:=(uLx 0x3861c3e7fd123a69cfad1952921bdf78808bde3d117b8b841c3cfdee8f723d91c01327195a80086edb49ef23bdcdf404)
private abbrev Jq:=(uVV 0xf83f979d5eef7327d1f4c7150599ebb85120759e5d8161da9e05990ccc8e80f73d1e4)
private abbrev Jr:=(uPo 0x5854f739a8bc4dec9c9ae23b4786e2b002a2ef4676e13)
private abbrev Js:=(jU 5315346 0x270584ffc8f2d223a6a144f6a069dc7149450f)
private abbrev Jt:=(jU 11834011 0x70c70fafe891a69cf5a354a90dcbfbc8097bcf44bdcb854aa977ba3297ba5723819caab0d086e3e1a27ef237b970f5f0d13)
private abbrev Ju:=(jU 5280411 0x3e1ead763aee9b653d1c4e63436bdd842a532c8f5d75765d9c8c071ebb7)
private abbrev Jv:=(uSf 0x6e379ff1ff8d22359b48df0840b3071de3cbf60897)
private abbrev Jw:=(uYg 0x5c5e5ee7799569189e5ccc413a0fed0b904c8f470ad48e4)
private abbrev Jx:=(uNv 0x8879a3aeaae69ba53d1a26946d5579b051464a2eba6a6cb8ad3061ebb7)
private abbrev Jy:=(uIJ 0x8030a068a40a861092)
private abbrev Jz:=(jU 11737751 0x89c44fdfde471d3b4b3ecb46af13e4802837789139113678aff2657444e848d0448761af8be7f44fdf)
private abbrev J0:=(uSe 0xe17dbb1aaf675a791ea51a29112bacc21c48c8555cb2594b8457e91d02ed76f)
private abbrev J1:=(uPf 0x277c4effcfc92392ff45e97a5989de4ecf2210b689d9e7926277b11260ece7b233b37614ec24576f52852cd4a679d80ecedea54)
private abbrev J2:=(uSS 0x220f03ebae6af7f524f47a46d15d36042c8d572f9352e2a700ed76f)
private abbrev J3:=(jU 15045276 0x2963888cc72edf94c9815722c68e67919467405857a4a33a604d19178383c5ace5e51913a3294611ca2fe2c916359cbde2ccca33a3a320e587f8b37)
private abbrev J4:=(jU 3152660 0x61c1cafce64208731265f1112102930c25d563f)
private abbrev J5:=(jU 5348125 0x1c2f87b1a57b3ad3c47a9468a444aeb3087123215572c9652e113c4fa23a05dae6f)
private abbrev J6:=(uPk 0x1c23e5f88c6304c482719a1ac37)
private abbrev J7:=(jU 10492699 0x3863879bba2479a53f6892954375ef20127bcba24f7270a48a70e0f743293dd15c87033a4450d10db4363de473dcde86c)
private abbrev J8:=(jU 5315356 0x1e0fafae52bddd493c8ea228890ae9b0142122aae5d26a5c42fa23819ae6f)
private abbrev J9:=(jU 11836187 0x70c387f0fd111d34d3eb4654a486f7de2022f78f445ee2e12955af72328bdc95c47019e554c3410ddc353de23bdc5c3cbf0d4)
private abbrev JAA:=(jU 7346976 0xb85f9f4e4746675f9992a96d4f1394e5591691912af82686806c820b04b5e848464b05acb44e47270491cb4)
private abbrev JAB:=(jU 3185437 0x585dbcaf5d2655a462f14cac082207f355052099248e488e4)
private abbrev JAC:=(jU 3187593 0x1c2d7f5592c4fe60c8)
private abbrev JAD:=(jU 3187593 0x1c2d1f5592c4fe60c8)
private abbrev JAE:=(jU 3187593 0x1c2c9f5592c4fe60c8)
private abbrev JAF:=(jU 3152659 0x103172bf3990c749845444744860a58a7d11cc)
private abbrev JAG:=(jU 12722973 0x1dcc27bf0f9ebe150f8e81899135d53be203724ef89ebc49df3e130a849de04f7101c8dd5c2e53128135c829aa9df627b893becee626254)
private abbrev JAH:=(uFL 0x80143438826a492)
private abbrev JAI:=(uE 0x83745d5650)
private abbrev JAJ:=(jU 5345949 0x137abae8d2e2fc4f9e589af1378d32d3275d5d257306387b10c3c8d9bb13)
private abbrev JAK:=(jU 4266766 0xb85c1f6c575a4475a8ded40d771d5f)
private abbrev JAL:=(uG 0x1005b14d3856)
private abbrev JAM:=(uDU 0x703f87b5537cbc158f45e63da3930f12708e6491ce923aa212bc8938900013048f47476f04)
private abbrev JAN:=(jU 5249820 0x1fb75afcda84e470c890944515a68412242090d59313258517e28e42d006d66f)
private abbrev JAO:=(jU 6396824 0x1fc1ebe931bfa557e89b27c881d28ef464c2ba324118414d31f4447a4)
private abbrev JAP:=(uB 0x565008a)
private abbrev JAQ:=(uBT 0x4060c874492c8241211908450)
private abbrev JAR:=(uOE 0x4f3eee7a394a3a46e0da4aa1554800f527b560499513308cfa8837113)
private abbrev JAS:=(jU 10490650 0x1bfa78de17c06c8dd22d46c4da709d55991b48d91b8463756569c6fc0b91752311951958dc4c8b0f46cdc2e13)
private abbrev JAT:=(uEl 0x8580225844161a11806430889042f65c20c250)
private abbrev JAU:=(uJA 0x181078530882c362300c82210b00822f65b188272)
private abbrev JAV:=(jU 5249948 0x3e0f58ce6d415c322425114569a1048908243564c4c96142fc51c85a00c9cac6f)
private abbrev JAW:=(jU 5348113 0x5f375edf1952bae9aa5a69ae4889a58307fa94b7)
private abbrev JAX:=(jU 10720027 0x6709be9fb8cd806cee9591342a226cd064440da27b08bc4b2884c8460f9b21e89d6058244e6644c8e2226ea2737)
private abbrev JAY:=(jU 9642907 0xcd5bc9fcc4c8dd16e2188b71cc36996f231c2d25a2587d19ade3880106225bc8018052de2d119e2b7c004)
private abbrev JAZ:=(jU 4270992 0x400c7fccc67e9627c161c040c259d41056804)
private abbrev JAa:=(s 8 10 8 0xaf91540d014111143900)
private abbrev JAb:=(jU 3185676 0x1e93ca15f5b1ab32025e08e4)
private abbrev JAc:=(d 257 JAa JAb)
private abbrev JAd:=(jU 3154834 0xa3454af0daa91a408c99144270835a9513f)
private abbrev JAe:=(jU 5319568 0x7ecbccfac163c2c1c12c19698908b9601660308)
private abbrev JAf:=(uRD 0x3259abff4cc410047316459508273647e61bfee769ccf9a326ca4e6f)
private abbrev JAg:=(jU 8561560 0x655bc9f9832368b621116c721b196e4630b0801b0963e89adc701c096f85b8b08ce2b7d)
private abbrev JAh:=(jU 6396949 0x1bcf7e07f4c27d2234d12948cf96345061068ef1e0ff5b0a097)
private abbrev JAi:=(jU 5348371 0x6f53f83ff1a446b365308972840b3009fc79a627d82097)
private abbrev JAj:=(jU 4269073 0x6b0f7d2c90acf2208782082c403fd5be20a10f)
private abbrev JAk:=(jU 4267025 0x2f53f6c15d6915e59588b1845013f1cd629e097)
private abbrev JAl:=(jU 4201491 0xf7fd50a507ea08ba52694090cf9ca87f94245b877)
private abbrev JAm:=(uI 0x8c50674b)
private abbrev JAn:=(uA 0xb54e4d)
private abbrev JAo:=(uC2 0x2fc5e9c57bb5b0b1f3b37a8f8d82926222a28280c0bd2fa733)
private abbrev JAp:=(uB 0x401849b)
private abbrev JAq:=(jU 4266771 0x78d17d5548703f7bd74c71bd3c0544105e47c97)
private abbrev JAr:=(jU 4268943 0x7c6f4a3f2e443851a153823c1802f10f)
private abbrev JAs:=(d 183 JAr (jU 5315355 0x5cce91f9e7c13d1d1490c2896e35096528611c18631308fb90b6cd447))
private abbrev JAt:=(jU 4266896 0x3f7fd76d56530893421800bf84f511)
private abbrev JAu:=(uVM 0x1fc4e7e4fc1d55e6bd31eab686943306cf7e53caf7c6a2d)
private abbrev JAv:=(uQW 0x2feb2bf6a5f15f5052a1a5f3b5d1de5f21aa8029f00488f4d532fda3ccbe80e08d)
private abbrev JAw:=(uA 0xbd4d51)
private abbrev JAx:=(uL 0x34cf)
private abbrev JAy:=(uAz 0x9217c924f)
private abbrev JAz:=(d 57 JAx (d 94 JAy (d 67 (jU 9638548 0xff96831d2c4f31f9396310f7c9e9f47a1c16edf14d0bac5617cc8f447) (uHF 0x45cc834a527c0459ca2a3c9ecc0493e52007b7aa3a9a97e23d98bf))))
private abbrev JA0:=(d 94 (uAG 0x1f4b3d45d69d655a503d1a3c98008539669f5e0f) (uMl 0x39e0b61464e8630739e708999ce48ceb24c4227c4ec362b0d94c71caa48bf63))
private abbrev JA1:=(uK 0x8d686641405f)
private abbrev JA2:=(uGo 0x1bf7f37f3bd32359b49944b942059833f1e69d3b04a7)
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) → False) (r:known c (follow g i true) → False) (h:known c g):False :=
 (choose h i).elim l r
private def bKA:=tree85 d (fun i=>[JA,JB,JC,JD,JE,JF,JG,JH,JI].getD i JA) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(ubA),(uH0),(uHF),(uG),(uAz),(uDF),(uDG),(uFe),(uC8),(uSc),(s 4 13 24),(uBW),(uJ0),(uAf),(uB),(uAu),(uWY),(uAR),(uGc),(uJK),(uKo),(uE3),(uJe),(uBX),(s 4 13 22),(s 4 11 20),(uAI),(uDQ),(uWU),(uGy),(uXx),(uXe),(uBz),(uLv),(uMg),(uGz),(uJ1),(uJs),(uGK),(uHB),(uDM),(uIc),(uDP),(uQK),(uZo),(uTN),(uGM),(uB3),(uAO),(uHo),(uXF),(uMu),(uMP),(uJq),(uOS),(uDO),(uFu),(uOb),(uLQ),(ua8),(uJX),(uTe),(uKl),(uMp),(uQh),(uYb),(uEA),(uIq),(uT9),(uEy),(uMO),(uOA),(uMy),(s 3 14 23),(uFm),(s 4 12 24),(uDq),(uAT),(s 3 8 27)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 8 4 7
theorem uCnc {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36:ℤ}
 (r0:bZBg x27 x10)
 (r1:bZAz x27 x10)
 (r2:bZAt x28 x10)
 (r3:bZF8 x28 x32 x27)
 (r4:bZCW x28 x10 x32 x27)
 (r5:0≤x29)
 (r6:bZGJ x29 x32 x10 x8)
 (r7:bZx x29 x32 x10 x8)
 (r8:bZBg x29 x20)
 (r9:bZAz x29 x20)
 (r10:bZDj x8 x11)
 (r11:bZAf x8 x11)
 (r12:bZAy x22 x35 x12)
 (r13:bZDj x5 x13)
 (r14:bZDj x4 x14)
 (r15:bZDj x7 x15)
 (r16:bZOE x22 x35 x16)
 (r17:bZDj x14 x17)
 (r18:bZAf x14 x17)
 (r19:bZDj x13 x18)
 (r20:bZAf x13 x18)
 (r21:bZDj x15 x19)
 (r22:bZAf x15 x19)
 (r23:0≤x8)
 (r24:0≤x24)
 (r25:bZE2 x8 x24 x30 x34)
 (r26:bZCB x8 x24 x30 x34)
 (r27:bZAy x32 x30 x22)
 (r28:bZBM x32 x30 x22)
 (r29:0≤x27)
 (r30:bZAz x27 x32)
 (r31:bZE8 x10 x25)
 (r32:bZDk x34)
 (r33:0≤x36)
 (r34:bZCa x30 x9 x0)
 (r35:bZEv x30 x9 x0)
 (r36:bZAy x1 x9 x23)
 (r37:bZBM x1 x9 x23)
 (r38:bZBO x32 x27 x10 x8 x2)
 (r39:bZBM x28 x8 x2)
 (r40:bZCr x30 x22 x8 x2 x20 x1)
 (r41:0≤x22)
 (r42:0≤x31)
 (r43:0≤x3+x25)
 (r44:bZA2 x22 x35)
 (r45:bZES x5 x25 x8 x2)
 (r46:bZDu x5 x25 x8 x2)
 (r47:bZCR x6 x30 x22 x26 x8 x2)
 (r48:bZBb x6 x30 x22 x26 x8 x2)
 (r49:bZBn x4 x30 x22 x3 x8 x2)
 (r50:bZB3 x4 x30 x22 x3 x8 x2)
 (r51:bZB9 x7 x30 x22 x35 x8 x2)
 (r52:bZFU x7 x30 x22 x35 x8 x2)
 (r53:bZA2 x5 x6)
 (r54:bZAE x6 x4 x7)
 (r55:bZBf x22 x23)
 (r56:bZAt x22 x23)
 (r57:bZBf x34 x0)
 (r58:bZAt x34 x0)
 (r59:bZHQ x26 x31 x30)
 (r60:bZBf x35 x36)
 (r61:bZAt x35 x36)
 (r62:bZIS x25 x31 x8 x9 x30 x11)
 (r63:bZBM x22 x35 x12)
 (r64:bZAz x5 x13)
 (r65:bZAz x4 x14)
 (r66:bZAz x7 x15)
 (r67:bZPh x16 x33)
 (r68:bZIh x14 x17 x21)
 (r69:bZOX x18 x21 x14 x19)
 (r70:0≤10*x25+(-7)*x26+(-1)*x31+2*x8+9*x9+(-7)*x30+4*x11+10*x35+5*x33)
 (r71:0≤3*x25+(-1)*x26+(-3)*x31+(-1)*x8+2*x9+6*x11+6*x35+3*x33)
 (r72:0≤9*x25+(-6)*x26+(-2)*x31+5*x8+25*x9+(-14)*x30+4*x11+27*x35+3*x33+4*x21)
 (r73:0≤23*x25+(-17)*x26+14*x8+90*x9+(-51)*x30+14*x11+161*x35+10*x33)
 (r74:bZK7 x8 x24 x30 x35 x22)
 (r75:(0≤x22+(-1)*x35∨0≤4*x22+(-1)*x8+(-1)*x24+2*x30))
 (r76:0≤-1+(-1)*x25+x26+(-2)*x9+x30+(-2)*x11+(-2)*x35+(-1)*x33+(-1)*x21)
 (r77:bZa x0)
 (r78:bZBC x14 x17)
 (r79:bZBC x13 x18)
 (r80:bZV x18)
 (r81:bZa x20)
 (r82:bZLI x22 x35 x16)
 (r83:bZV x16)
 (r84:(0≤-1+(-1)*x22+x35+4*x16∨0≤x22+(-1)*x35+(-4)*x16))
 (r85:bZV x11)
 (r86:bZV x12)
 (r87:bZa x19)
 (r88:bZBC x15 x19)
 (r89:bZDy x17)
 (r90:bZV x15)
 (r91:bZFc x18)
 (r92:bZV x19)
 (r93:bZHX x17)
 (r94:bZFc x15)
 (r95:bZJO x18)
 (r96:bZLJ x22 x35 x16)
 (r97:bZHX x15)
 (r98:(0≤-1+(-1)*x2+(-1)*x7+(-1)*x8+x12+x15+(-1)*x18+(-1)*x20+x22+x30+x35∨0≤x2+x7+x8+(-1)*x12+(-1)*x15+x18+x20+(-1)*x22+(-1)*x30+(-1)*x35))
 (r99:bZAN x12)
 (r100:bZAN x19)
 (r101:bZa x16)
 (r102:bZDg x18)
 (r103:bZBK x12)
 (r104:bZBK x19)
 (r105:bZAN x16)
 (r106:bZC2 x27 x10)
 (r107:bZV x17)
 (r108:bZG7 x10)
 (r109:bZG7 x13)
 (r110:bZFp x15)
 (r111:bZO9 x5)
 (r112:(0≤-41+(-1)*x3∨0≤40+x3))
 (r113:(0≤61+(-1)*x26∨0≤-62+x26))
 (r114:bZQB x25)
 (r115:bZFp x21)
 (r116:bZGj x10)
 (r117:bZGj x1)
 (r118:bZFQ x22)
 (r119:bZG8 x13)
 (r120:bZO5 x27)
 (r121:bZHO x23)
 (r122:bZGd x18)
 (r123:bZKN x31)
 (r124:(0≤56+(-1)*x5∨0≤-57+x5))
 (r125:(0≤-29+(-1)*x28∨0≤28+x28))
 (r126:bZPE x2)
 (r127:bZDZ x10 x32)
 (r128:bZQD x25)
 (r129:bZGs x10)
 (r130:bZCi x19)
 (r131:(0≤4+2*x11+(-1)*x12+(-1)*x14+x15+x25+(-1)*x26+x33+2*x35∨0≤-5+(-2)*x11+x12+x14+(-1)*x15+(-1)*x25+x26+(-1)*x33+(-2)*x35))
 (r132:(0≤(-1)*x22+x35+4*x16∨0≤-1+x22+(-1)*x35+(-4)*x16))
 (r133:bZBK x16)
 (r134:(0≤-1+(-1)*x2+(-1)*x6+(-1)*x8+(-1)*x9+x14+2*x16+(-1)*x19+x22+(-1)*x25+x26+x30+(-1)*x31+(-1)*x33+(-1)*x35∨0≤x2+x6+x8+x9+(-1)*x14+(-2)*x16+x19+(-1)*x22+x25+(-1)*x26+(-1)*x30+x31+x33+x35))
 (r135:bZBC x12 x16)
 (r136:bZGD x13)
 (r137:bZCi x12)
 (r138:bZDg x19)
 (r139:bZDA x12)
 (r140:(0≤-1+2*x2+x8+2*x11+x12+x15+x17+(-1)*x19+(-1)*x22+x25+(-1)*x31+x33+2*x35∨0≤(-2)*x2+(-1)*x8+(-2)*x11+(-1)*x12+(-1)*x15+(-1)*x17+x19+x22+(-1)*x25+x31+(-1)*x33+(-2)*x35))
 : False := by
 exact Gap74.uci (jYh x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36)
  (efBR (l (q (a jVEw jVAA))) (l (q (a jVm jVAG))) (l (q jVav)) (l (q (a (a jVz jV3) jVm))) (l (o (q jVfS) (q (a (a jVu jV5) jVX)))) jVCz (l (q (a (a (a jVd jV5) jVB) (v 8)))) (l (o jVDX (q (a (a (a jVw jV3) jVD) jVA)))) (l (q (a jVHt jVA7))) (l jVij) jVJG jVF2 (l (q (a (a jVO jVAW) jVAP))) jVXL jVYQ jVg3 (l (q (a (a jVM3 jVAO) jVCM))) (l (q (a jVK jVAo))) (l (q jVgv)) (l (q (a jVL jVAq))) (l (q (a jVDk jVA0))) (l (q jVYR)) jVYO jVBJ jVB5 (l (q (a (a (a (v 8) jVf) jVCE) jVAR))) (l (q (a (a (a jVA jVp) jVBf) jVAC))) (l (q (a (a jV3 jVy) jVA4))) (l (q (a (a jV5 jVa) jVBI))) jVCR (l (q (a jVm jVDg))) jVZ9 jVWw jVFA jVfM jVfN (l (q (a jVHJ jVA2))) (l (q (a jVGT jVBD))) (l (o (q (a (a jV3 jVm) jVD)) (q (a (a (a jV3 jVm) jVA) jV8)))) (l (q (a (a jVz (v 8)) jV7))) (l (q (a (a (a (a (a jVy jVb) (v 8)) (v 2)) jVS) (v 1)))) jVCH jVCl (l (q (a (v 3) jVv))) (l (o jVDJ jVFD)) (l (q (a (a (a jVA8 jV9) jVAE) jVBB))) (l (q (a (a (a jVAv jVv) jVAJ) jVBi))) (l (q (a (a (a (a (a jVAx jVy) jVA4) jVV) jVAE) jVBB))) (l (q (a (a (a (a (a jVAy jVa) jVBI) jVs) jVAJ) jVBi))) (l (q (a (a (a (a (a (v 4) jVy) jVA4) jVP) (v 8)) jV7))) (l (q (a (a (a (a (a jVY jVa) jVBI) (v 3)) jVA) jV8))) (l (q (a (a (a (a (a (v 7) jVy) jVb) jVAW) (v 8)) (v 2)))) (l (q (a (a (a (a (a jVF jVa) jVO) jVAO) jVA) jVH))) jVDl jVCu (l (q (a jVO jVR))) (l (q (a jVb jVU))) (l (q (a jVAC jVj))) (l (q (a jVAR (v 0)))) (l (q (a (a jVs jVCL) jVy))) (l (q (a jVAO jVAU))) (l (q (a jVAW jVAK))) (l (q (a (a (a (a (a (m 15 jVv) (m (-20) jVt)) jVAE) jVDt) jVBf) jVAH))) (l (q (a (a jVb jVAO) jVAL))) jVg4 jVg5 jVg6 (l (q (a jVCs jV0))) (l (q (a (a jVK jVAo) jVW))) (l (o (q (a (a jVAq jVW) jVK)) (q (a (a jVAs jVW) jVK)))) (l (q (a (a (a (a (a (a (a (a (m 10 jVv) (m (-7) jVV)) jV1) jVAE) jVOC) (m (-7) jVa)) jVDT) (m 10 jVAO)) (m 5 jV0)))) (l (q (a (a (a (a (a (a (a jVNU jVs) jVYB) jVA) jV6) jVGP) (m 6 jVAO)) jVNQ))) (l (q (a (a (a (a (a (a (a (a (a (m 9 jVv) jVPF) jVCe) (m 5 (v 8))) (m 25 (v 9))) (m (-14) jVa)) jVDT) (m 27 jVAO)) jVNQ) jVFs))) (l (q (a (a (a (a (a (a (a (m 23 jVv) (m (-17) jVV)) (m 14 (v 8))) (m 90 (v 9))) (m (-51) jVa)) jVPi) (m 161 jVAO)) (m 10 jV0)))) (l (o (q (a (a (a jVA jVp) jVBf) (m 4 jVAO))) (q (a jVb jVAO)))) (l (o (q (a jVO jVAW)) (q (a (a (a jVEn jVA) jVp) jVBf)))) (l (q (a (a (a (a (a (a (a jVG6 jVV) jVAF) jVa) jVAD) jVEo) jV4) jVx))) jVEs (l (o (q (a jVq jVAz)) (q (a jVG1 jVAo)))) (l (o (q (a jVk jVA0)) (q (a jVEt jVAq)))) jVHp jVJg (l (o (q (a (a jVH6 jVAO) jVCM)) (q (a (a jVJ6 jVAW) jVCs)))) jVFa (l (o (q (a (a jVDx jVAO) jVCM)) (q (a (a jVO jVAW) jVCs)))) jVCb jVDM jVIZ (l (o (q (a jVo jVAt)) (q (a jVIb jVAs)))) (l jVeV) jVEY (l (o (q jVWN) (q jVfh))) jVIY (l (o (q (a jVBE jVg)) (q (a (k 3) jVT)))) (l jVjs) (l jV5A) (l (o (q (a (a jVMv jVAO) jVCM)) (q (a (a jVKn jVAW) jVCs)))) (l jVrB) (l (o (q (a (a (a (a (a (a (a (a (a jVE9 jVF) jVA) jVI) jVM) jVn) jVl) jVO) jVa) jVAO)) (q (a (a (a (a (a (a (a (a (a (v 2) (v 7)) (v 8)) jVN) jVo) jVZ) jVS) jVb) jVy) jVAW)))) jVIa (l jVRp) jVEI (l (o (q (a (k 4) jVn)) (q (a jVBU jVZ)))) jVKx (l jVUj) jVH4 (l (o (q (a jVGC jVAG)) (q (a jVX jVAA)))) jVHz (l (o (q (a jVEF jVD)) (q (a jVE8 jVB)))) (l jVsc) jVk5 (l (o (q (a (k 40) jVE)) (q (a jVOc (v 5))))) (l (o (q (a jVOc jVP)) (q (a (k 40) (v 3))))) (l jVwT) (l (o (q (a (k 42) jV9)) (q (a jVOd jVv)))) (l (o (q (a (k 9) jVx)) (q (a jVDK jVW)))) (l (o (q (a jVEV jVD)) (q (a jVFS jVB)))) (l (o (q (a jVEV jVe)) (q (a jVFS (v 1))))) jVhN jVpN (l (o (q (a (k 49) jVm)) (q (a jVM2 jVX)))) (l jVpu) (l jVpv) (l (o (q (a (k 41) jV1)) (q (a jVJY jVt)))) (l (o (q (a (k 56) jVE)) (q (a (k (-57)) (v 5))))) (l (o (q (a jVLg jVz)) (q (a (k 28) jVu)))) (l jVqz) (l (o (q (a jVD jV3)) (q (a jVDV jV5)))) (l (o (q (a (k 36) jV9)) (q (a (k (-37)) jVv)))) (l (o (q (a (k 17) jVD)) (q (a jVF7 jVB)))) (l jVeR) (l (o (q (a (a (a (a (a (a (a (a (k 4) jVAH) jVN) jVq) jVM) jVv) jVs) jV0) jVDs)) (q (a (a (a (a (a (a (a (a jVBU jVAD) jVI) jVK) jVo) jV9) jVV) jV4) jVEo)))) (l (o (q (a (a jVb jVAO) jVCM)) (q (a (a jVGV jVAW) jVCs)))) jVJX (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a jVE9 jVQ) jVA) jVC) jVK) jVAj) jVi) jVO) jV9) jVV) jVa) jV1) jV4) jVAW)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (v 2) (v 6)) (v 8)) (v 9)) jVq) jVAn) jVh) jVb) jVv) jVs) jVy) jVt) jV0) jVAO)))) (l (o (q (a jVN jVAj)) (q (a jVEE jVAn)))) jVht (l jVao) (l jVq3) (l jVTY) (l (o (q (a (a (a (a (a (a (a (a (a (a (a jVL1 (v 8)) jVAH) jVI) jVM) jVT) jVi) jVb) jVv) jV1) jV0) jVDs)) (q (a (a (a (a (a (a (a (a (a (a (a jV8 jVA) jVAD) jVN) jVo) jVg) jVh) jVO) jV9) jVt) jV4) jVEo)))))
  (d 69 (d 44 (d 75 (bKA 0xd8a051038d53ca84a9fbe993e38be99ae6b317c32809c6953d309d82168ae23a70a58a03250b1908933992cf65307cabad890920453c2b6251112e821d89e2a794cfea187e7a373c40a273cdb841ea1c2388e82650cf4390ef0e6fcf97274dc91de2008e0aa1549a5358e659e7025a21690800cc868b07e0c1c912f12ca5925398ae594b2286fdc8b9521bb5af851cd0b89e0382a6a663ca2b5917ec1416aa704783c2503551611522a2268ad152292321f8d49ada7970801a98128070493094980a1080450063941054051288a723512890e81401120ceb0d03f6b6fba4394011010a86430a4e25eb6d20fa3bd226b6f4d6deb5b64d6d25caddbd224d7faaec15761b5b799389c24b5f0f69a15198074d0394d175c8509724f4101808f6624ea774b9c8e145a81f2177ecbbaac5e12624261e80e0a70d4a215408186c842d2624300602827468482444220205a7c1406ea6f3eb99986de639a1207d137be6a6d3cd974d49a388d3f3e66678700e03a4c15137af36898ef0b4121614807053ca080264ce4d0242f510aa4530801549e4a308181383c9d068425011198303a493093497222086a43f46f3261e94a5e1983ea74b5119201d0a9c18ca73232229da15025a78d22901cde8e6329a11bc1ec1e82e9bb03919a04cf39c26e7b327dcd94ccb994646071d95648c0301926e5672ecd055e2181e8a2b429a086857c78ee88f2eab2584196322df912f9f1dc82be0e534281d00e33) (bKA 0x2a9406c35279c99f9ea4179e2a419b4f08ba470cd479099838dca7bee3cbc934edc3731d4cde57f36b99dd070952662f1b862015e91722945e441f99a35e618faf11c5d3396127252a2400f7f50e64a91c0b22e289748cd96cc9ec1ad12f0e1397e2c8dcd39a0a232674f910ccd448f91ca3f4748c73ef81ba8488fd40785d9d96127252a2300e0839971cd8f066528f26a4804784f98009c593166d3c9010b4b77b2c668e0a3c392a1c713d43c544d4f481088af51038d8e3fcc5f8f3173650187f45ee7978f0b1867652fa5f45e85c45bc7b242c79e0795b26d52f92f79de43c973c22b94e5cd5a18f1e4dd80309e1dcd3a5b1f249d4991308ef1fca8a02a5e46494f1ee69d4a81551422513e2a98d9b21ac2cf17278f4e8908a1e1b50ea290364c2c4b9241457f219995726ae4d2e4a2e41143e8e6649e6643d487dc9940d9961ec252e3480f309b235db59c210a786e87264b939d901235ae490e68ac3baa55c92eb912e4138ce3d529f5483523cb93bd907dc9761cb242e3280e6c12bfa4afdd84084267300028d8434ae204489a8b66295e52bc92b912b05ebcc6866cc4f6cc02e8e578d84195e870d59a97188075620521106460144bab85f9ace30bcf5094c918c1105c9d104a21949115cc82382171e5320d1194ef0ec5115c170451124585023d608acaf1797c5f397099ed174bc5cf87aa8bc87c349be4d042ae0a7aec341dd68c431efe709cff3c7c63859b4c0306394c13e98edf1f4a7177b4cfef1fd4300c064bd06d5314c67771386f356c5e17b5f3cb826d89745d177079522e91c325ba20414b814faee1990eb8405889501c7f5d5e5f3d7abe72e133da2e978b9f0f551790f86937c9a0855c14f5d86a3baf18863dce139ffe78f8c70b3698060c729827d31dbe3e94e2ef699fde3fa860180c97a0daa6298ceee270de6af978bdf5f397099ec978bc5cf87aa8bc87c349be4d042ae0a7aec3319d808b08bc170bd3eb38d35094c918c1105c9d104a21949115cc82382171e5320d11953b1449704511245820c68785501d899813c53005e03984660370c3800c06608f01984cc31489e88cc2cc3199f1841cc7a93d018a4cdc270be69239)) (bKA 0x14caa36280d49a4a02048dfd80473e2664e0bf9821f97939a3c74d37171414527c5b9d01c8065c3b01d522302c9239028df6f37f5dc5cb0704aa6417e4308011dc584531688b22d2f28791ca3d99970801a9510807443f1a198600c4ac0fb8f01c650050942144141648e71c23955b14b0dcd735059039c98680564d1035119101c03736413208c84320430a65c6ee3711b9b205a2c84b120cf4a6cc7cd4d120c4b8c04554e04eaa240ee793f224cb9c749af86043a9b2edaabe4429371812da4e8da374f46a610e69fb4f60c79bac3f5d87063932621160a00485e13)) (d 85 JC (d 54 (d 92 (uDQ 0x5ffd7a6e57cbd75e49f5697ca5ccdf95e2d481052c5810befdbb) (d 53 (d 83 (uWU 0x2ced9659edc6d3ac02237326e62b19667259290b138521b9b58cb18da199764a37b) (jU 15047191 0x158fe3ff6675fe3a1ec77809f12b1e49d7c0324b8c4f09158f158ceb185632562358cfcf09376532826513eb192ae5f)) (d 81 (d 4 (uGy 0x2fd75f17c715f3e4706c2d554c5420547090c803134fb4828184) (d 44 (uDF 0xca4464216931218030141363424122351110183e) (d 38 (uXx 0x282f8afec8e8a0b4151818a82cc74fedc68f02828242470ebfe45a24702158b1811d0a68b1029894cfe3a25059e42b4b11) (d 83 (uAz 0x93108b050) (d 74 (d 98 (d 87 (uXe 0x17ead8e40e8d55d46d4061be54de8f91793a99ccaa68469efa2fa0b8f5f8f329f321381b017fd2f97a692fa2f8f2f97) (d 99 (uBz 0xbdf5ee8598912e96e144f10081c6f2c54f40011e77) (d 100 (jU 6427290 0x2b95e3f89a357ca51c9cdc1b5008a7883f5973563e66c599e7e0ab9d38b98) (d 101 (uAR 0x8055220c8c) (d 102 (uLv 0x19f967fee166ce867e7a000460c4cfe33a628e0967833a1991984bdc7c13193331c102605a2cf5cf4332336) (d 82 (bKA 0x13d0e4d18a8c01c7f86360db0fb9c6875929d3a275acc8d37877123c58070e64e1c36e328c7713f706c4cf1fd83b892f3a3703dff4ed3a46e3f1001620581be11b893ee30b246cc8c384fbac2cd6128ffe8d22b8d25f1061806178fc9f786991a6a34806a8d8d0d803b39a0d26a369b8de85421acf486166183626aefb9c6875929d3a275acd9e1dc48f1601c3993870db8ca31dc4fdc1b133c7f60ee12636302700e9fdf258f3b506394e09b562194e499a651fa49063f24430900e09c7f399e09926c213be47eb8c4dbc966c4e64a8a66423e80f3789172109398fdad9994cc7d2825e1e3af088510fc0cfa78519638d78f8da8f8be0791df2fc8f1bc1f2406f4649f23c0036c4f0745f1f9e4f8ea5ab0a2e78df6e6f7cd8e9508d27a33e1000660d1be5cef59823b858e3c293fd74d9d0b464fa569327d27c9c3c55d9f54ea749a2424e8fd27f43049f3f3a18bc24c4a584a01c6f06ebcdf3f4a84693d19f080033068df2e77acc11dc2c71df0f5f3a18989a7a9b2ca7a308e6e26253c9a47924679c7cd4cc49e2280813cfcc1cdc456fe00425cc3de9e7234f51e594f4626522713b535349441ce8f64fb070909e7e6761f36f02831faedbd89f3973d2e9135c9ae32bcd01ccc0795861c7d77a288d868d79bd6ad998e2264fa45c724fcb5b0f591f511c58195a187c9e3e24c2247d36643e8624f9f59d896d3c1178aaf93650b922989727d1c2c2814271d90424707e870113e9c544843859d9fe3cff3d8b8f671367eb17000a0967ee784de3c31721d539e33d26f99c3fe48f674ce7549f545a99be7f3cec5967dacd86d371bce05e138f63a7520de78d908f8c8fc8f787e24d78a19196db8316f8c4cec7c7ee4f341099771391cce8753b1dcf0793d1ecf87d0be2e878f0153ec9abf1d9147e2d07b20724869e50158d1c63793098472011fa23a434f0a092a3bf0401ac8e492100c63dfcedd3f1e32a7d9357e3b228fc5a0f640e490d3ca074732793698472011fa23a434fca086c38bc3f3febc32a70c8154f9d49914f904276187525da9cae25c2b7193d4d93647511413f1ae9769eca0a2bfff17f9397d5c0bf2e249971b82dbe6bf0b0d8acce1716fb2f80897f0442649060b92fe2c0be470a09ebb8f0f37df12a7f2727271a47170313671f0f23272107f24dce4e45c08001d17af27ca088b78dc326e8e2f3a4e2bd5b58b0b85818d919d768cb0232ccc4c0c2bc7f63b8310d8c88403ec1bd7e3ebf64d5f8ec8a3f1683d90392434f280b468e35bca648239008fd11d218d91dae092a3f0f2bdf12a7f27571a47170313672f23272107f24dce4e45c08001d17af27ca07e93b6058d0fc85a42394b00a6f84510f11e750ef7028518985a03be0d8687a385c9b4c7936a385832644f3b467011cd8b061e1fb1bf006eb3a8173f3e131ca1724532fd1c2c1a938ec8212387e870108bc993d206caf9c173688627cf44be91c6d1678e09e907d63da6593b0cbe7f9d866ab902af898eadc2c3547e8429051c008c7ac9f204aa7ae08f27c354fb26afc76451f8b41ec81c9b45e08e8c5471a79369b472011fa27a474f6a08ea3bc0fe9c354f64aa5f2435a25f2a3f14921a19973c27089cd321bd3d12191182fc317019a7ea0969f8df3733abb68d1d89a7d53ca94fa685f9b80b65de6297f304d3c31fdaecb64ed8dca7c9a6b10d9b841894e8ac038be17c4780a9f64d5f8ec8a3f1683c6e881c921a79409614702793c98472011fa23a434f0a0949b9a13f11037e7f7375271a48319c5b04d851507b0ec93274d6edd0885d150db388540506744faec9f120a497b300a28629180512e6f1be3cc843d1396e94539105fa074a497a43e744b4c4d474346f9fc8b74e4ea202124e638f0707fee668f0fcd9489f913637c2631e3c0518446eda3a47269e60e8e9e06de21a3e57) (bKA 0x359a0d27f3b148b42a31ecf27df9eb98858e5966a20b39a5a24745309ea450a8163ff5a0ef99e7a7a287428fa49b3c3b962499307cba196e1f863b8162a7929622a90e43a86010636342700e82ce8419180512f70bf1f42cc48974b70a2788040e3796289e80008f0ee0a2362c1980e3419eb685cb4b925d86e3a807403e323c4f8420f1f8760a2262a1a00f10ddcc39dfe79b0ff627fcd3494ff2343f1b704d97bc829fa40469b8c7fb5ec9b27361b9fe260c7d3041b37155f78923f2c106460144b9783aeb7d0b31225d2dc289e201038de58a27a00023c3b8288d8b06a03b47cb45cb4b925d8dc7500e80f8d1e4f8420f3f1d852f7b215))))))) (uMp 0x3f2f79b3cbe5ce9a7d44cb94fa38ed3e3e32e9679390c7a6473cf3f3599753ba26030dd3e4e707b7)) (uQh 0x3df3c6fced26cd9918345ecdcff06de3c00471fdbd83c76cf17b7f8a6cf4)))))) (bKA 0x716010941d9f5f9dba1d993b300a2de2766534fe9ccb7c7601a22d9cd9bb705b1b7475b47764d1ec5b70b725b25b11562f1d32f4a6725f5b767d583368cf8f989fed8af082817fed730685090da274a67b09110b498a1180a099211a1210a941c910884d0f8efe5c934c4ba6d4795022c89c784fa83e041873fa9e48085e43dffae4573ca62f05041cd9d1cca40a51cb615084d0b8a0b)))) (bKA 0x5c359fce821440e5309becd61f257fe1ddf402c09d993ff0561df93b0532657fd15ff55fd1ebfa29913a80afd2370c6e527ff932157f0afe55fcabf8872cd0c8dc038fd269d2655568b1d74cbd24224a487a2689d3cfd1524885c3b8aa056299349c62350b0949e3de61d044b641c0a7e0d30c4193bdc0230a9912c9a850f3140519a1a0e80722302c9239028dfa5a2c12b304b0b28370b50210b13c328112a331116522a2a503e140da7f12e9f23fb99c8679e6e8a3673318398592cce11333a27ac889b2911201896361b22c0c70a261d9413e77137e747e633a5739620049608c23736629a490ba69ea1486d66cda45988af09b39b04514536f19629b29b29b39b09b29b10a41a1f1a40743edac3ed7f44ffd3bbf00b04ec793ff0ac3be4ec559457fc2bff15ffabf9fafe15f9afeaac93a815f8f57e3971e5ccff21b57e95f90e5921b1c8074ccc6f53f0e2b0a0b49951199371281a9a2e9175151e29e914dca20446d45aab2bbe292210939a181400740a4220c8c0289721ce846122211a1a84f8368dacb4118e0878a22211a0a354894899121061819c100077efdecb8916cb79647acb288bd8e1846a9e1725ad5d14110be6f5331bf35e22b8c40db81f9008890080d509508aa0a90804388548b84b95b85f8df81418a885444899d5c72fbee5f26a7349fc617627326b8293be5806ca7e2c32db884cdb68fc1361930c9c07e72f44d75cb37ab7049c0218934323100ea04d46257c1e2e4fc5c4dfe747f7721df327927c4d1e25652b00b9a55a562389cb82849f8e024a8a5553edbf6e0938043126c646001d510c2ea37eb8df5e639f7f37ede4f047c17e8e332bd12e88f471ae0c6e5a2d8ed4cf4b2581d786b5a113a5f2c2a8fe8c0971efd6c08f639ce17b8e8f8866799bf2146d10723d4e519cad09202126032e2280e5e213b3e186191c8813b202c48708b24d2134846934ec26918b249bd0d246f49bdb223233c6910d2228caf2979ffbeb8763d5b653c31f965b63fea0012561c61d35c9d2e4eae4a3dc93ffeab90b0e8e1d5cb6f7dc925c821ab342c3000e5e74f9ef3d3f3cf00a2fc34ef4bd23cf78f7bd4f294fd2a8342a4d23cf74bf6cc39e822349e2fb764cd5a312ead5a52ee2ca8f752890912f66d7aa2216c8ebddf3f5c9b2bcc5f8a7a6ba267cf0aa0004a2821c3d7961747f7bfd42546aae00b2a4ba4ac2ab15c7562c57752e1446e33))))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩⟩,⟨⟨⟨r26,r27⟩,⟨r28,r29⟩⟩,⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r35,r36⟩,⟨r37,r38⟩⟩,⟨⟨r39,r40⟩,⟨r41,r42⟩⟩⟩,⟨⟨⟨r43,r44⟩,⟨r45,r46⟩⟩,⟨⟨r47,r48⟩,⟨r49,⟨r50,r51⟩⟩⟩⟩⟩,⟨⟨⟨⟨r52,r53⟩,⟨r54,r55⟩⟩,⟨⟨r56,r57⟩,⟨r58,⟨r59,r60⟩⟩⟩⟩,⟨⟨⟨r61,r62⟩,⟨r63,r64⟩⟩,⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r70,r71⟩,⟨r72,r73⟩⟩,⟨⟨r74,r75⟩,⟨r76,r77⟩⟩⟩,⟨⟨⟨r78,r79⟩,⟨r80,r81⟩⟩,⟨⟨r82,r83⟩,⟨r84,⟨r85,r86⟩⟩⟩⟩⟩,⟨⟨⟨⟨r87,r88⟩,⟨r89,r90⟩⟩,⟨⟨r91,r92⟩,⟨r93,⟨r94,r95⟩⟩⟩⟩,⟨⟨⟨r96,r97⟩,⟨r98,r99⟩⟩,⟨⟨r100,r101⟩,⟨r102,⟨r103,r104⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r105,r106⟩,⟨r107,r108⟩⟩,⟨⟨r109,r110⟩,⟨r111,⟨r112,r113⟩⟩⟩⟩,⟨⟨⟨r114,r115⟩,⟨r116,r117⟩⟩,⟨⟨r118,r119⟩,⟨r120,⟨r121,r122⟩⟩⟩⟩⟩,⟨⟨⟨⟨r123,r124⟩,⟨r125,r126⟩⟩,⟨⟨r127,r128⟩,⟨r129,⟨r130,r131⟩⟩⟩⟩,⟨⟨⟨r132,r133⟩,⟨r134,r135⟩⟩,⟨⟨r136,r137⟩,⟨r138,⟨r139,r140⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKB:=tree85 d (fun i=>[JJ,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT,JU,JV,JW,JX,JY,Ja,Jb,Jc,JZ].getD i JJ) (fun i=>[(uBa),(uL),(uI),((fun t=>jU (t%268435456) (t >>> 28))),(uaH),(uFc),(uM4),(uEK),(uGw),(uEO),(uZm),(uIk),(uM5),(uEx),(uSY),(uEi),(uVG),(uGx),(uDq),(uAz),(uMi),(uYa),(s 4 7 21),(uIf),(uSP),(s 3 8 24),(uER),(uRG),(uK0),(ubA),(uCP),(uDe),(uRW),(uPK),(uFG),(uGc),(uEt),(uP8),(uC6),(uX8),(uFE),(uAR),(uIS),(uEe),(uBR),(uVv),(uAO),(uE),(uBB),(uGo),(uB2),(uII),(s 6 8 14),(uGz),(uSe),(uVq),(uCK),(uGs),(uKV),(s 6 9 16),(uB1),(uYR),(uBn),(uHz),(uVb),(uB),(uY7),(uSp),(uL0),(uMP),(uRu),(uCE),(uVN),(uSf),(uQD),(uVc),(uBl),(uFL),(s 8 10 5),(uA1),(uFO),(uUD),(uAB),(uEy),(uUQ),(uC7),(uMy),(uFT),(uFD)].getD i (uBa)) (uBa) 8 5 7
theorem uCnd {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38:ℤ}
 (r0:bZBg x28 x10)
 (r1:bZAz x28 x10)
 (r2:0≤x29)
 (r3:bZIh x29 x28 x34)
 (r4:bZAg x29 x28 x34)
 (r5:0≤x30)
 (r6:bZGJ x30 x34 x10 x8)
 (r7:bZx x30 x34 x10 x8)
 (r8:bZBg x30 x21)
 (r9:bZDS x23 x31)
 (r10:bZDW x23 x31)
 (r11:bZDj x8 x11)
 (r12:bZAf x8 x11)
 (r13:bZAy x23 x37 x12)
 (r14:bZDj x5 x13)
 (r15:bZDj x4 x14)
 (r16:bZDj x7 x15)
 (r17:bZGk x2 x3 x16)
 (r18:bZOE x23 x37 x17)
 (r19:bZAf x14 x18)
 (r20:bZDj x13 x19)
 (r21:bZAf x13 x19)
 (r22:bZDj x15 x20)
 (r23:bZAf x15 x20)
 (r24:0≤x8)
 (r25:0≤x25)
 (r26:bZCB x8 x25 x32 x36)
 (r27:bZAy x34 x32 x23)
 (r28:bZBM x34 x32 x23)
 (r29:0≤x28)
 (r30:bZAz x28 x34)
 (r31:bZE8 x10 x26)
 (r32:bZAt x27 x29)
 (r33:bZDk x36)
 (r34:0≤x38)
 (r35:bZCa x32 x9 x0)
 (r36:bZEv x32 x9 x0)
 (r37:bZAy x1 x9 x24)
 (r38:bZBM x1 x9 x24)
 (r39:bZBO x34 x28 x10 x8 x2)
 (r40:bZCr x32 x23 x8 x2 x21 x1)
 (r41:0≤x23)
 (r42:bZBf x36 x31)
 (r43:bZAt x36 x31)
 (r44:0≤x33)
 (r45:0≤x3+x26)
 (r46:bZA2 x23 x37)
 (r47:bZES x5 x26 x8 x2)
 (r48:bZDu x5 x26 x8 x2)
 (r49:bZCR x6 x32 x23 x27 x8 x2)
 (r50:bZBb x6 x32 x23 x27 x8 x2)
 (r51:bZBn x4 x32 x23 x3 x8 x2)
 (r52:bZB3 x4 x32 x23 x3 x8 x2)
 (r53:bZB9 x7 x32 x23 x37 x8 x2)
 (r54:bZFU x7 x32 x23 x37 x8 x2)
 (r55:bZBs x6 x5)
 (r56:bZA2 x5 x6)
 (r57:bZAE x6 x4 x7)
 (r58:bZBf x23 x24)
 (r59:bZAt x23 x24)
 (r60:bZBf x36 x0)
 (r61:bZAt x36 x0)
 (r62:bZHQ x27 x33 x32)
 (r63:bZHI x33 x27 x32)
 (r64:bZBf x37 x38)
 (r65:bZAt x37 x38)
 (r66:bZBM x23 x37 x12)
 (r67:bZAz x5 x13)
 (r68:bZAz x4 x14)
 (r69:bZAz x7 x15)
 (r70:bZJz x2 x3 x16)
 (r71:bZPh x17 x35)
 (r72:bZIh x14 x18 x22)
 (r73:bZOX x19 x22 x14 x20)
 (r74:0≤3*x26+(-1)*x27+(-3)*x33+(-1)*x8+2*x9+6*x11+6*x37+3*x35)
 (r75:0≤9*x26+(-6)*x27+(-2)*x33+5*x8+25*x9+(-14)*x32+4*x11+27*x37+3*x35+4*x22)
 (r76:0≤23*x26+(-17)*x27+14*x8+90*x9+(-51)*x32+14*x11+161*x37+10*x35)
 (r77:0≤-1+(-1)*x26+x27+(-2)*x9+x32+(-2)*x11+(-2)*x37+(-1)*x35+(-1)*x22)
 (r78:bZa x12)
 (r79:bZBC x13 x19)
 (r80:bZV x19)
 (r81:bZV x18)
 (r82:bZV x17)
 (r83:bZV x11)
 (r84:bZV x12)
 (r85:bZa x15)
 (r86:bZa x16)
 (r87:bZFc x18)
 (r88:bZDy x17)
 (r89:bZV x20)
 (r90:bZDy x15)
 (r91:bZHX x19)
 (r92:bZAN x16)
 (r93:bZJO x18)
 (r94:bZDy x20)
 (r95:bZBC x15 x20)
 (r96:bZKU x19)
 (r97:(0≤(-2)*x2+(-1)*x5+(-1)*x8+2*x16+x19∨0≤-1+2*x2+x5+x8+(-2)*x16+(-1)*x19))
 (r98:bZC2 x14 x18)
 (r99:bZBK x10)
 (r100:bZDy x21)
 (r101:bZCi x1)
 (r102:bZC2 x28 x10)
 (r103:bZa x20)
 (r104:bZBC x8 x11)
 (r105:bZAN x12)
 (r106:bZa x17)
 (r107:bZLI x23 x37 x17)
 (r108:bZDA x15)
 (r109:bZDg x16)
 (r110:bZFr x19)
 (r111:bZGd x10)
 (r112:(0≤-6+(-1)*x14+2*x18∨0≤5+x14+(-2)*x18))
 (r113:bZV x32)
 (r114:bZV x9)
 (r115:bZa x21)
 (r116:bZa x11)
 (r117:bZGD x13)
 (r118:bZCi x18)
 (r119:bZGD x1)
 (r120:bZAN x11)
 (r121:bZDg x35)
 (r122:bZMk x2)
 (r123:bZCi x20)
 (r124:bZDg x12)
 (r125:bZEq x16)
 (r126:bZNt x28)
 (r127:bZG6 x7)
 (r128:bZFQ x19)
 (r129:(0≤-48+(-1)*x3∨0≤47+x3))
 (r130:bZG8 x34)
 (r131:bZG8 x13)
 (r132:bZFQ x22)
 (r133:bZBK x17)
 (r134:bZLJ x23 x37 x17)
 (r135:bZLH x13)
 (r136:bZQA x27)
 (r137:bZQK x5)
 (r138:bZGD x23)
 (r139:(0≤-8+(-1)*x12+x23∨0≤7+x12+(-1)*x23))
 (r140:(0≤-5+(-1)*x12+(-1)*x17+x23∨0≤4+x12+x17+(-1)*x23))
 (r141:bZFf x20)
 (r142:bZP3 x13)
 (r143:(0≤116+(-1)*x29∨0≤-117+x29))
 (r144:bZJn x24)
 (r145:(0≤-16+(-1)*x17+x23∨0≤15+x17+(-1)*x23))
 (r146:bZP4 x26)
 (r147:bZQE x33)
 (r148:bZQB x13)
 (r149:bZNt x10)
 (r150:bZG6 x15)
 (r151:(0≤-11+x20∨0≤10+(-1)*x20))
 (r152:bZFQ x12)
 (r153:bZa x25)
 (r154:(0≤-7+(-1)*x12+(-1)*x17+x23+(-1)*x37∨0≤6+x12+x17+(-1)*x23+x37))
 (r155:bZHO x20)
 (r156:bZGd x12)
 (r157:(0≤-8+(-1)*x12+(-1)*x17+x23+(-1)*x37∨0≤7+x12+x17+(-1)*x23+x37))
 (r158:bZGD x20)
 (r159:(0≤2+(-2)*x17+(-1)*x18+x20+x23+(-1)*x28+x33+(-1)*x37∨0≤-3+2*x17+x18+(-1)*x20+(-1)*x23+x28+(-1)*x33+x37))
 (r160:bZOH x12 x17)
 (r161:bZG4 x12)
 (r162:bZO6 x13)
 (r163:bZO6 x1)
 (r164:bZKQ x35)
 (r165:bZG8 x16)
 (r166:(0≤-135+(-1)*x3∨0≤134+x3))
 (r167:(0≤-35+(-1)*x2∨0≤34+x2))
 (r168:bZHt x20)
 (r169:bZFf x17)
 (r170:bZP3 x19)
 (r171:(0≤77+(-1)*x7∨0≤-78+x7))
 (r172:bZJn x12)
 (r173:(0≤-11+(-1)*x12+(-1)*x17+x23+(-1)*x37∨0≤10+x12+x17+(-1)*x23+x37))
 (r174:bZH6 x20)
 (r175:bZG6 x12)
 (r176:(0≤-12+(-1)*x12+(-1)*x17+x23+(-1)*x37∨0≤11+x12+x17+(-1)*x23+x37))
 (r177:bZGj x20)
 (r178:(0≤94+(-1)*x13∨0≤-95+x13))
 (r179:(0≤95+(-1)*x34∨0≤-96+x34))
 (r180:(0≤143+(-1)*x33∨0≤-144+x33))
 (r181:bZO4 x22)
 (r182:(0≤-24+(-1)*x20+x22∨0≤23+x20+(-1)*x22))
 (r183:bZG8 x12)
 (r184:bZG8 x20)
 (r185:bZIT x12)
 (r186:(0≤-14+(-1)*x12+(-1)*x17+x23+(-1)*x37∨0≤13+x12+x17+(-1)*x23+x37))
 (r187:(0≤108+(-1)*x13∨0≤-109+x13))
 (r188:(0≤326+(-1)*x27∨0≤-327+x27))
 (r189:(0≤218+(-1)*x5∨0≤-219+x5))
 (r190:(0≤54+(-1)*x24∨0≤-55+x24))
 (r191:(0≤-28+(-1)*x12+x23∨0≤27+x12+(-1)*x23))
 (r192:(0≤-15+(-1)*x12+(-1)*x17+x23∨0≤14+x12+x17+(-1)*x23))
 (r193:bZLH x20)
 (r194:bZJo x12)
 (r195:(0≤-16+(-1)*x12+(-1)*x17+x23+(-1)*x37∨0≤15+x12+x17+(-1)*x23+x37))
 (r196:bZKQ x20)
 (r197:bZL4 x12)
 (r198:bZG4 x17)
 (r199:(0≤132+(-1)*x13∨0≤-133+x13))
 (r200:(0≤398+(-1)*x29∨0≤-399+x29))
 (r201:(0≤66+(-1)*x23∨0≤-67+x23))
 (r202:(0≤-34+(-1)*x12+x23∨0≤33+x12+(-1)*x23))
 (r203:(0≤-18+(-1)*x12+(-1)*x17+x23∨0≤17+x12+x17+(-1)*x23))
 (r204:bZLO x20)
 (r205:bZL0 x12)
 (r206:(0≤-19+(-1)*x12+(-1)*x17+x23+(-1)*x37∨0≤18+x12+x17+(-1)*x23+x37))
 (r207:bZQD x20)
 (r208:bZMr x12)
 (r209:(0≤-20+(-1)*x12+(-1)*x17+x23+(-1)*x37∨0≤19+x12+x17+(-1)*x23+x37))
 (r210:bZP3 x20)
 (r211:bZNq x12)
 (r212:(0≤-21+(-1)*x12+(-1)*x17+x23+(-1)*x37∨0≤20+x12+x17+(-1)*x23+x37))
 (r213:(0≤164+(-1)*x13∨0≤-165+x13))
 (r214:(0≤165+(-1)*x10∨0≤-166+x10))
 (r215:(0≤82+(-1)*x15∨0≤-83+x15))
 (r216:bZKN x12)
 (r217:(0≤-22+(-1)*x12+(-1)*x17+x23+(-1)*x37∨0≤21+x12+x17+(-1)*x23+x37))
 (r218:(0≤-1+x2+2*x11+(-1)*x12+(-1)*x20+x26+(-1)*x33+x35+2*x37∨0≤(-1)*x2+(-2)*x11+x12+x20+(-1)*x26+x33+(-1)*x35+(-2)*x37))
 : False := by
 exact Gap74.uci (jYk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38)
  (b 109 (b 54 (b 27 (b 13 (b 6 (b 3 jV5B (b 4 (l (q (a jVgX jVAC))) (b 5 (l (o jVDX (q (a jVgY jVAR)))) jVC2))) (b 9 (b 7 (l (q (a (a (a jVa jVAR) jVB) (v 8)))) (b 8 (l (o jVEz (q (a (a (a jVy jVAC) jVD) jVA)))) (l (q (a jVGS jVA6))))) (b 11 (b 10 (l (o jVCj (q jVJ9))) (l (o jVKq jVDA))) (b 12 jVJG jVF2)))) (b 20 (b 16 (b 14 (l (q (a (a jVU jVAS) jVAP))) (b 15 jVXL jVYQ)) (b 18 (b 17 jVg3 (l jVpP)) (b 19 (l (q (a (a jVJy jVAB) jVCm))) (l jVpQ)))) (b 23 (b 21 jVYZ (b 22 jVTE (l jVpR))) (b 25 (b 24 (l jVpS) jVBJ) (b 26 jVBv (l (q (a (a jVgc jVDg) jVAK)))))))) (b 40 (b 33 (b 30 (b 28 (l (q (a (a jVAC jV5) jVA2))) (b 29 (l (q (a (a jVAR jV3) jVBD))) jVC4)) (b 31 (l (q (a jVz jVDZ))) (b 32 (l jVpT) jVgh))) (b 36 (b 34 jVXG (b 35 jVGZ (l (q jVop)))) (b 38 (b 37 (l jV3W) (l (q (a jVHJ jVBN)))) (b 39 jVOE (l (o (q (a (a jVAC jVz) jVD)) (q (a (a (a jVAC jVz) jVA) jV8)))))))) (b 47 (b 43 (b 41 (l (q (a (a (a (a (a jV5 jVR) (v 8)) (v 2)) jVW) (v 1)))) (b 42 jVBy (l (q (a jVAK jV1))))) (b 45 (b 44 (l (q (a jVAU jVt))) jVCZ) (b 46 jVYI (l (o jVCj jVFW))))) (b 50 (b 48 jVQG (b 49 jVQH (l (q (a (a (a (a (a jVAx jV5) jVA2) jVX) jVAE) jVBB))))) (b 52 (b 51 (l (q (a (a (a (a (a jVAy jV3) jVBD) jVm) jVAJ) jVBi))) (l (q (a (a (a (a (a (v 4) jV5) jVA2) jVP) (v 8)) jV7)))) (b 53 (l (q (a (a (a (a (a jVY jV3) jVBD) (v 3)) jVA) jV8))) (l (q (a (a (a (a (a (v 7) jV5) jVR) jVAS) (v 8)) (v 2)))))))))) (b 81 (b 67 (b 60 (b 57 (b 55 (l (q (a (a (a (a (a jVF jV3) jVU) jVAB) jVA) jVH))) (b 56 jVDI jVDl)) (b 58 jVCu (b 59 jVLi jVOM))) (b 63 (b 61 (l (q (a jVAK jVj))) (b 62 (l (q (a jVAU (v 0)))) (l (q (a (a jVm jVC0) jV5))))) (b 65 (b 64 (l (o jVDd (q (a (a jVX jVDR) jV3)))) (l (q (a jVAB jVAd)))) (b 66 (l (q (a jVAS jVAM))) (l (q (a (a jVR jVAB) jVAL))))))) (b 74 (b 70 (b 68 jVg4 (b 69 jVg5 jVg6)) (b 72 (b 71 (l jVpU) (l (q (a jVCa jVAO)))) (b 73 (l jVpV) (l jVpW)))) (b 77 (b 75 (l (q (a (a (a (a (a (a (a jVLK jVm) jVPK) jVA) jV6) jVGP) (m 6 jVAB)) jVVN))) (b 76 (l (q (a (a (a (a (a (a (a (a (a (m 9 jVV) (m (-6) jVX)) jVDR) (m 5 (v 8))) (m 25 (v 9))) (m (-14) jV3)) jVDT) (m 27 jVAB)) jVVN) jVEn))) (l (q (a (a (a (a jV5C (m (-51) jV3)) jVPi) (m 161 jVAB)) (m 10 jVAO)))))) (b 79 (b 78 (l (q (a (a (a (a (a (a jVY5 jVAF) jV3) jVAD) jVFM) jVAW) jVb))) jVCd) (b 80 jVhY jVIY))))) (b 95 (b 88 (b 84 (b 82 jVHp (b 83 jVHz jVCb)) (b 86 (b 85 jVDM jVEf) (b 87 jVEI (l (o (q jVWN) (q jVfh)))))) (b 91 (b 89 (l jVeV) (b 90 jVHr (l jViK))) (b 93 (b 92 (l jV5D) jVH4) (b 94 (l jV5A) (l jV5E))))) (b 102 (b 98 (b 96 jVpX (b 97 (l (o (q (a jVBm jVi)) (q (a (k 5) jVh)))) (l (o (q (a (a (a (a jV8 jVE) jVA) jVAj) jVh)) (q (a (a (a (a jVL1 (v 5)) (v 8)) jVAn) jVi)))))) (b 100 (b 99 (l jV5F) jVND) (b 101 (l jV5G) (l jVak)))) (b 105 (b 103 jVpY (b 104 jVJg jVMu)) (b 107 (b 106 jVIa jVJ5) (b 108 (l (o (q (a (a jVGW jVAB) jVCm)) (q (a (a jVLf jVAS) jVCa)))) jVpZ))))))) (b 164 (b 136 (b 122 (b 115 (b 112 (b 110 jVlG (b 111 (l (o (q (a (k 6) jVi)) (q (a jVCN jVh)))) (l (o (q (a (k 13) jVD)) (q (a jVFm jVB)))))) (b 113 (l (o (q (a (a jVBm jVq) jVA0)) (q (a (a (k 5) jVK) jVAq)))) (b 114 (l (o (q jVJ0) (q jV3))) jVDy))) (b 118 (b 116 jVIc (b 117 jVES jVht)) (b 120 (b 119 (l jVr5) (l jVr8)) (b 121 jVKj (l (o (q (a (k 4) jVAW)) (q (a jVBU jVAO)))))))) (b 129 (b 125 (b 123 (l (o (q (a jVCS jVH)) (q (a (k 8) (v 2))))) (b 124 (l jVkN) (l jVkQ))) (b 127 (b 126 (l (o (q (a (k 7) jVr)) (q (a jVBc jVc)))) (l (o (q (a (k 43) jVz)) (q (a jVOb jVu))))) (b 128 (l jV5H) (l jVZw)))) (b 132 (b 130 (l (o (q (a (k (-48)) jVP)) (q (a (k 47) (v 3))))) (b 131 (l (o (q (a jVEW jVAR)) (q (a jVF8 jVAC)))) jVpN)) (b 134 (b 133 jVhN (l jVSC)) (b 135 (l (o (q (a (a jVIi jVAB) jVCm)) (q (a (a jVKB jVAS) jVCa)))) (l (o (q (a (k 28) jVk)) (q (a jVLg jVL))))))))) (b 150 (b 143 (b 139 (b 137 (l (o (q (a (k 86) jVm)) (q (a (k (-87)) jVX)))) (b 138 (l (o (q (a (k 58) jVE)) (q (a (k (-59)) (v 5))))) (l (o (q (a jVC3 jVR)) (q (a jVD2 jVU)))))) (b 141 (b 140 (l jV5I) (l (o (q (a (a (a jVBU jVN) jVg) jVU)) (q (a (a (a (k 4) jVI) jVT) jVR))))) (b 142 (l (o (q (a (k 8) jVl)) (q (a jVCS jVS)))) (l (o (q (a (k 38) jVk)) (q (a (k (-39)) jVL))))))) (b 146 (b 144 (l (o (q (a (k 116) jVw)) (q (a (k (-117)) jVd)))) (b 145 (l (o (q (a (k 19) jVp)) (q (a jVJz jVf)))) (l (o (q (a (a jVFR jVg) jVU)) (q (a (a jVDv jVT) jVR)))))) (b 148 (b 147 (l (o (q (a (k 84) jVs)) (q (a (k (-85)) jVV)))) (l (o (q (a (k 63) jV4)) (q (a jVPQ jV0))))) (b 149 (l (o (q (a (k 42) jVk)) (q (a jVOd jVL)))) (l (o (q (a (k 43) jVD)) (q (a jVOb jVB)))))))) (b 157 (b 153 (b 151 jVhQ (b 152 (l (o jVpa jVpb)) (l jVZm))) (b 155 (b 154 jVOP (l (o (q (a (a (a (a jVCN jVN) jVg) jVU) jVAS)) (q (a (a (a (a (k 6) jVI) jVT) jVR) jVAB))))) (b 156 (l (o jVpc jVpd)) (l jVZr)))) (b 160 (b 158 (l (o (q (a (a (a (a jVBc jVN) jVg) jVU) jVAS)) (q (a (a (a (a (k 7) jVI) jVT) jVR) jVAB)))) (b 159 (l (o (q (a jVC3 jVl)) (q (a jVD2 jVS)))) (l (o (q (a (a (a (a (a (a (a (k 2) jVAo) jVn) jVS) jVU) jVz) jV0) jVAS)) (q (a (a (a (a (a (a (a jVAa jVAz) jVZ) jVl) jVR) jVu) jV4) jVAB)))))) (b 162 (b 161 (l (o (q (a jVGz jVAz)) (q (a jVLc jVAo)))) (l jVYt)) (b 163 (l (o (q (a (k 64) jVk)) (q (a (k (-65)) jVL)))) (l (o (q (a (k 64) jVe)) (q (a (k (-65)) (v 1))))))))))) (b 191 (b 177 (b 170 (b 167 (b 165 (l (o (q (a (k 30) jVAW)) (q (a jVJ7 jVAO)))) (b 166 (l (o (q (a jVEW jVr)) (q (a jVF8 jVc)))) (l (o (q (a (k (-135)) jVP)) (q (a (k 134) (v 3))))))) (b 168 (l (o (q (a jVJW jVH)) (q (a (k 34) (v 2))))) (b 169 (l (o (q (a (k 16) jVl)) (q (a jVFn jVS)))) (l (o (q (a (k 8) jVg)) (q (a jVCS jVT))))))) (b 173 (b 171 (l (o (q (a (k 38) jVi)) (q (a (k (-39)) jVh)))) (b 172 (l (o (q (a (k 77) jVF)) (q (a (k (-78)) (v 7))))) jVhp)) (b 175 (b 174 (l (o (q (a (a (a (a jVD4 jVN) jVg) jVU) jVAS)) (q (a (a (a (a jVD3 jVI) jVT) jVR) jVAB)))) (l (o (q (a (k 20) jVl)) (q (a jVG2 jVS))))) (b 176 (l jVZp) (l (o (q (a (a (a (a jVET jVN) jVg) jVU) jVAS)) (q (a (a (a (a jVEN jVI) jVT) jVR) jVAB)))))))) (b 184 (b 180 (b 178 (l (o (q (a jVEV jVl)) (q (a jVFS jVS)))) (b 179 (l (o (q (a (k 94) jVk)) (q (a (k (-95)) jVL)))) (l (o (q (a (k 95) jVAR)) (q (a (k (-96)) jVAC)))))) (b 182 (b 181 (l (o (q (a (k 143) jV4)) (q (a (k (-144)) jV0)))) (l jVql)) (b 183 (l (o (q (a (a jVGY jVl) jVO)) (q (a (a (k 23) jVS) jVb)))) (l (o (q (a jVEW jVN)) (q (a jVF8 jVI))))))) (b 187 (b 185 (l jV5J) (b 186 (l (o (q (a (k 25) jVN)) (q (a jVHu jVI)))) (l (o (q (a (a (a (a jVFm jVN) jVg) jVU) jVAS)) (q (a (a (a (a (k 13) jVI) jVT) jVR) jVAB)))))) (b 189 (b 188 (l (o (q (a (k 108) jVk)) (q (a (k (-109)) jVL)))) (l (o (q (a (k 326) jVm)) (q (a (k (-327)) jVX))))) (b 190 (l (o (q (a (k 218) jVE)) (q (a (k (-219)) (v 5))))) (l (o (q (a (k 54) jVp)) (q (a (k (-55)) jVf))))))))) (b 205 (b 198 (b 194 (b 192 (l (o (q (a (a jVMw jVN) jVU)) (q (a (a (k 27) jVI) jVR)))) (b 193 (l (o (q (a (a (a jVD2 jVN) jVg) jVU)) (q (a (a (a jVC3 jVI) jVT) jVR)))) (l jV5K))) (b 196 (b 195 (l (o (q (a (k 29) jVN)) (q (a jVIe jVI)))) (l (o (q (a (a (a (a jVFR jVN) jVg) jVU) jVAS)) (q (a (a (a (a jVDv jVI) jVT) jVR) jVAB))))) (b 197 (l jV5L) (l (o (q (a (k 31) jVN)) (q (a jVLz jVI))))))) (b 201 (b 199 (l (o (q (a jVDv jVg)) (q (a jVFR jVT)))) (b 200 (l (o (q (a (k 132) jVk)) (q (a (k (-133)) jVL)))) (l (o (q (a (k 398) jVw)) (q (a (k (-399)) jVd)))))) (b 203 (b 202 (l (o (q (a (k 66) jVR)) (q (a (k (-67)) jVU)))) (l (o (q (a (a jVOg jVN) jVU)) (q (a (a (k 33) jVI) jVR))))) (b 204 (l (o (q (a (a (a jVF7 jVN) jVg) jVU)) (q (a (a (a (k 17) jVI) jVT) jVR)))) (l (o (q (a (k 34) jVl)) (q (a jVJW jVS)))))))) (b 212 (b 208 (b 206 (l (o (q (a (k 35) jVN)) (q (a jVKy jVI)))) (b 207 (l (o (q (a (a (a (a jVE8 jVN) jVg) jVU) jVAS)) (q (a (a (a (a jVEF jVI) jVT) jVR) jVAB)))) (l (o (q (a (k 36) jVl)) (q (a (k (-37)) jVS)))))) (b 210 (b 209 (l (o (q (a (k 37) jVN)) (q (a jVL0 jVI)))) (l (o (q (a (a (a (a jVJz jVN) jVg) jVU) jVAS)) (q (a (a (a (a (k 19) jVI) jVT) jVR) jVAB))))) (b 211 (l (o (q (a (k 38) jVl)) (q (a (k (-39)) jVS)))) (l (o (q (a (k 39) jVN)) (q (a (k (-40)) jVI))))))) (b 215 (b 213 (l (o (q (a (a (a (a jVG2 jVN) jVg) jVU) jVAS)) (q (a (a (a (a (k 20) jVI) jVT) jVR) jVAB)))) (b 214 (l (o (q (a (k 164) jVk)) (q (a (k (-165)) jVL)))) (l (o (q (a (k 165) jVD)) (q (a (k (-166)) jVB)))))) (b 217 (b 216 (l (o (q (a (k 82) jVo)) (q (a (k (-83)) jVM)))) (l (o (q (a (k 41) jVN)) (q (a jVJY jVI))))) (b 218 (l (o (q (a (a (a (a jVJM jVN) jVg) jVU) jVAS)) (q (a (a (a (a (k 21) jVI) jVT) jVR) jVAB)))) (l (o (q (a (a (a (a (a (a (a jVHN jVAH) jVN) jVl) jVV) jV4) jVAO) jVCc)) (q (a (a (a (a (a (a (a jVH jVAD) jVI) jVS) jVs) jV0) jVAW) jVFM))))))))))))
  (d 73 (d 10 (bKB 0x122e270e072f807000211617001a6401074c40622c423153494004864804857001a47c020c0fc374f2914c444850272502915e1480652056797be0cb93221bac9717c78100214e1b44b3c310bc2b3d54800e06a665202e2676ceb24c0b12a2fdc5a6582cd9cd4e13386c139f94ca038eafb5f15e0295ea1e7047b5cac9fe354a87d9fa704906ca051b43d59578833083121711c1f52110a253ca01aa24ef93be93b89de0595b29de758793b933a134532fda08a69d14467689d4fc349df75a27767410fb30b4129715c1f5229a2bbf79d0394980c0b1519bf4fe11f09812e04401ec4815dccd731ccb466b816c29028504707c4850316a6c6940402e63940201e4320180e29) (bKB 0x244320180ea6501c13c083974fcf3284c83373d22ea38ce8f21326bd769b99eff8f2f20c7b8f5f58706bc13110328a18a118128505a3218404048591129a20120504860678e9f079a42d398fa148d2311c8014784c7751e04c639c948645f4ea26a705a2e545e45d8e51a6d3b0cbd05dfeac292fd020e2419523184c0a92271a21128a1a404e44252dce58bce20c08e39ee242682aa5200905204904484f20e8caa224e3e03eb9f0e941f06fe96a0714f293a854433e3c09293a1c4fc21115e6e7a5a457148745020f6d01112c571f04fc10411a140a41f521c87936d1fae905095a20d8f074cf94983d5343e318b4f496d25340501f0f68a34914df40420048644e07c5b29d3714212584a2381aa39d8f388a6939a9ba9371727618ea267dc43929d50819f9109a0493eaa39303dbe8b489730cc1c8b79449618a9a229f9e4b4ae8e885a4bac27ce1f89e7523e4c8f61e5e525401ad128ce9929d395e2b49984272ac3823d7c5ed3a34d3525483e1488f1c2fca9e00002a4ba4995c2d0fce4bdde974c57941764792ed75491704caf3a2144409ae578e9c7421a10eac5720211e250fa5e34210a10a44120d1a96c4d090449405485a3fac165c4e34f89af09c1103cbc54b05611138c29a71782d644bc56180eeb4199c69f135e1382207978a960ac222718534e2f04f225e2b0c06f5b180c2e19844061b0986514118d84351034648892814070646d06433ae1743879cf73c27b26a06126409ec970a1c84918e8c8a792be24a662892ae1c8bebc3c1d27b7e13d93919340f59242480cb4248c746453c95f1170913230249570f4575f15602f0bc5f9ebf174c0bb2e8bb83ca997494813353aa04144814fa84eb86e2795be17ae7db911e040baa0d6917a5c52454389f9520c2204cb9ec47a3c10e4475f17b528557a5c59f0a4478e17e54f00002505dfe570519a150c81f1785c2fa911a34295302ca9d1a0958718e34f60d6a3f570b83f123b)) (d 79 (d 83 JL (d 56 (bKB 0x3929184141fb3674f49488aa6b93623495da93f27a4fe9e938f60dbda4d4150a98a65eb98d838d4111cef55170437ba6146a286aa3d8f1a393a45272c8a82bd751d34b55693e41c828503a07cc7280403e39785fc47232985c62c2069c4d1d21428ed11b4422b3698c55c3309c6ff750c8dd3c844a7823230c0b8f8610a8690ac87780a8cb9066cd8364f787877a6eec4637c5f2768cd9389756155a5449d589ba9244908117b1686442e39d64ac2a07c867eb3f2ea81c0092a121503ab028de38f1baf8110ce4d3fc3e0243332668f8dd71ba36972eb0210ccd40bf0e6121618c1f99efe81977ad0227876e3e149b6e51998738a52660c29c1581077d199198d00a67fb3f118df3a11) (d 57 (d 89 JQ (d 4 (jU 5345936 0x5ebd7985d5d3d5153fa4422e00108e95913) (d 85 (jU 12882458 0xbff9ebff57e5d7fe014f442ffd2692ffb65754c7f17fcbfa2ffcbf6e63f914a130a64b98cc84c84c0b93517feb2613) (d 86 (uCP 0x179f8cb905d9f4e8d094f0174feb014cce5613) (d 46 (uDe 0x14891182469448a45844011240a2137cb0520c010904c640929453424) (d 82 (uAz 0x91910ac52) (d 9 (uRW 0x4be9f826f8a7c051820a7ccd129fb125b05a453c4b12c704f7ad1b6244e29fb2c4a7a7e498e2d4) (d 95 (uPK 0x23bef37f5e3bc0d2446477b6a51ddb3357bd23b847723bd1c3e61e7ef46fe2699b3d273c679bb548ef5a693) (d 92 (bKB 0x3118c9c3f321943cb9b9facd97a6a3d4a8275ed0a3f0b4c264e22ff422c0800a3c01834e494f82122126e6f44bf96d96fcce3c9f2d008ab43322f2e08e2c37e38c2e25782d9de0b0e08fcd66334cb0693f614714342a83f86cfad8f89a286ba9e090260a7e39e08a8829e12ce1525f93f5c1f13456c30452004fa3842a0000470fe12a4e25f4fc137b98e14f80a30414f99a253d2637892d82d229e258963cefbd68db122714fd96253d3f3f5a829a3e33f399e0cf3f819f33004410cc59470827464591648c27fdced39328c9e6ac8320cace8c96622622e884be7e8ef84dc9c420230cc422619c7f298ab3866279c190fac53c557c192cccd2641953322612725322a03e0d) (d 102 (d 103 (uX8 0x71beb373e325fc3dbd3547c094cc2151f5ed28d5b7c915fd71a3d1ab1b92e30f41de75fd12fe09a49b2749cfc67e63575db92547d62693) (d 104 (d 105 (uFE 0x638f80bf4e67c1fc044a03f9c8cc863680f9fc2a53221c0efedf248cc7a8279ffd7e894) (d 106 (uAR 0x801562108d) (d 63 (jU 8555035 0x31e337a2e7a67fea2c11516331bcded931f46873976b1d398a71e39c9930ded78645a9c9) (d 107 (uIS 0x24cac44458fee0125ee3262f63fc937b03d27b21e38e3762d9245c0220962d022e02e3ee3f7b5b142e4) (d 108 (uEe 0x5b89c2df3c29cd52dc0645b9cc4b73f2bdda65ba58e8f75315e80104421b02c12dcfed5a9004) (d 109 (jU 3183370 0x7201e3c3301222c43) (d 110 (uBR 0xbe3e173cb1ee24f012279989c56a636b3381c4a450fdb2ee31a3880400027c981c66a5d4f) (d 111 (uVv 0xa63f9e8fd72538dc3dcb9313271ee1fe8c1a70e5ee49c81e68a9000203a3f8c98f27f13) (d 112 (d 113 (uAO 0x14f432010098) (d 114 (uE 0x8074574261) (d 7 (d 115 (d 116 (uBB 0x4f1904da799f5cce02210339c8e5840b7467193c930f96d6e723925baf99e64b2ab74f) (d 117 (jU 8590103 0x198e4c0d67c5e7c00a0c678cfb32c84d8abeb307e6994605893be9f13b3c7f307b22f) (d 118 (d 119 (d 120 (jU 6427293 0x2c41728caa7dcbb5a7942744c89e981691921f29088bd946c2b1a569cfc8313b27) (jU 5348122 0x1b0cf9745ef5c1f1cba715cb67873e4c4fe2c5b3c29d830be3fe785f)) (d 121 (jU 5315348 0x6c9ac4bcb48165b3346f8802883568279dcb8da87f) (bKB 0x7a08804ce1717c9f32284cd28d14094926922086ca2d02ccdd20324d828118b87a0fbc1b072fba38bb5c59596938581a5a193c6465a56298c0c6e3f5b317c1406c603d07decf87d3f09cfe8040b0f9fc4cd194fb5a1e9482723e6c241070945cf4d4d8f22b51ea81899e9c3b85e09068442a191820a80a2476288d0399fa03d46586c201e0f8744225148b0803253a9446818bbc61cc6a391e90489ac924d28954b25c803f92e03c1f30994d18cda713a5b3e11e945e39627f174c698f4e8d12f9182681aa2ecb93ddb2749d924bc7e87f0f60752948f11f06972fc7b88fd3dc6d8f6763622f48f28f466a62f4457533047980b320322f9fa95e104b7fe68c66d389d2d9e4faf47bb7e3a8cc79c627cb130451d9f4a6e729c78fcb13c1026c603407d4af17edcfcf9f4fc763e78e23d2f2bd6698f40ff24f05e60cc33e7eae92074fba55e2fcf9f9f3e9f8ec7cf1c47a5e57acd31e81fe49e0bcc19867cfd5d240e9f742e139f2d245f2443d410604a25e4000ebde787b7cde78d194f393e3ce312153d6c0044abcb4b53c14d271f80f1f28081353e2083e3b3e13bf676b4dedf9ff2f1a8d8ec5780d46d9062bcb5a262b93b3d950a62bb315d62a5d98578f88a3dbd054646b2315e7e62babef481aa35343983f18b9cadb8eb94769eb5ae3d757689bea254b943ea43f4d3550fab5cfd17a4e0a325362283e283f573f1e5ca74f226f1f9f1e2d19136049901f9620c701b78f8fda94c81e3cf802b4120089553091ec18020204c62931088123bee0bdeb59190b67b5f47434288892e5982061219052ae2c8b24b8223d14e80ba2f20a3453a2483e8be22ffbb51e45f05e67c36147c798bc068c4818bcf6988be671af80c5c568d19b714583b5e97897ab08619b095e8c062eaec2833baebc5fa7e7cfa7e3b1f3c711e97ccd31e835ef24f28330cf9faba481ab9efc0f59bd7c7619a79fd7cf1c541697aee13481d57976058769781663931faabe480c2353c2483e41c2bc90e3ee5fc0ab71cae00457243351f80ea7525120c2a5809e2c04cf0ad5042b9fd5408cf82738fc2f14ded1916a7f6bd3a345222975984189190aab964b29708abd1fa05e2e9e1fb6fc31e1fc3934c968f6d494a2437c7f78008bde3d117b8b8492ab9ee6f723d91c07e6544aa9a0010ddb68fde3f7b95e80818935343383e5e05a1f8349e592b867d96b810650624bd080a246201583fe0eaeb86144f3eb85c484a2292d342011210486ac98992c295e3029007169e0a035382283e71cdc5d775e58e3e2f23c7a3ad23a8e91c8e0dc8f0ac4ac8d4708c00ac271e7d1c7d1b02624b7e28223d4c12a7a6bd2214d221408a6e2044f44e021891084243a3f4a8c081db6f7c2f578e4cbf2b75e67ab09e4c539b44659a4e244cd094aecd3308126873e19277ac882335f008b0b12cf048f148486810aa4920e34e2161ec04fa010c0733f60fe8e5e4bd7c58e7ea40fc88fa119e196f0f3fc8918906013633f821e3e72cc820b2f711a79e9f1b1e7180a08ba98e2411407f682e4131d24145d080a1353a1c83fb8dcffa7fa3e910acdb46f840059838ef1eaf608fe1531ee10ba00b345e2051485420850156d206146241283e5f))) (d 160 (d 124 (jU 4266769 0x2f6eb0d275a45756e3788050d771cb787f) (d 125 (jU 5282587 0x3c5df13d1d9e4f8cc7a4203d5d4c902c1c03fb41720985f09ee84) (d 127 (jU 4201237 0x45c9e03a4f68c5b590558837004893c08382bdd12a7f) (d 133 (uSp 0x376befb85fe97d2214d11b68cf840059834778f1de87e87f) (d 135 (uL0 0x13b19dfc3e744c57a9e4611a7b1c9de00426502779938cec53a466929849d9cec93a44e3399a4a9c29e6a732779fcecaea74) (d 136 (jU 4264603 0x20f5f1e0d4eb5a1e948269a4b01203c08bc6328255a3e0c4e27) (d 120 (d 138 (uMP 0xa41fb13a1f4e5ad7985c7d13a68497287d487d1a6a4295ae7e8ba27) (d 139 (d 140 (d 141 (jU 6331035 0x13cb9f0ff3cfa7c6c71ea03cc47a66c2898763d4cdbb481319f3f0f684) (d 142 (uRu 0x76f1e45f117fc722f82f33e1b0a3e3cc5e0346240c5e7b4c45e3b4f38d7c062e2b468cdb8a2c1daf4bc4bd58430cd84af46031757614) (d 143 (jU 5345950 0x5e1f17d7626c96a7ed743e9a52a5197b310c9079145d759599711791d1f41726ba7) (d 144 (jU 6427294 0x67fe5d5ec4d190d3bb5a7942744ca136605a4e487ca4222f651a8eb16569cfc8313b27) (d 145 (d 146 (uCE 0x3f6fa0ff9cb94e9e44de3f3e3c591f2c89b024c80fcb106380dbc7c7ed4a64) (d 147 (jU 5247644 0x6d9c4587e6b0a753975ac7ad5a59abd405961479611f2a54b147ab59f2972a7) (d 148 (jU 11672216 0x677089fae2675ded3c3ccdb1f3bc709f58cef6cee4cee1dcc6776cee8ced0ce8a0d6f70b036cef3f6775774) (d 149 (jU 4233888 0x1d5de1fbe78d194f393e3ce31144a9eb6002255e5a5a9e0a6938fc078f94) (d 150 (jU 9441945 0xb69ec62c79954be95396f5d8c002632c68b5b1c2d608a549ac47d8e2c3f8242006e9bc9d8cfac5d8dc) (d 151 (d 152 JR (d 154 (d 155 (uVN 0x9e1f0fe7e7c9f198e3d407988f4cca32144c3b1ea1fda08c82633e3f0f684) (d 156 (uSf 0x1b8de7fc9fe47d22159b68df0800b3071de3caf6087f) (d 157 (d 158 (uVN 0x9c9f0feae7c9f198e3d407988f4cca32144c3b1ea1fda08c82633e3f0f684) (d 161 (jU 5282588 0x7c0e5fab9e0f27c6639ea079a26c5127c0fa65b89e4f5204c2f8f684) (d 162 (jU 11836188 0x9d84ef849fafe7458ac9e611a798e9de00426504ef32719d8a7499a4a6127673b24e9138676692a70a79a9cd3bc7f3b1a788ea74) (d 163 (jU 6427422 0x20383069fb09a32a93b9ad3ca13a26427a605a46483e52110bd946c2b1a2b4e3f20c27627) (d 164 (jU 6363934 0x5e0bacf67c574531c7a4079667266e049f8cf24d1b4713e920130c78ff5504) (d 165 (jU 12917535 0x133e39b57d674f942ec64f4859ac4c7563804445b0563a4cc2b1622417b69f2e3e53ac453307c83f5ed9f947e525eda5602b13560d58e3fac557b71584) (d 166 (d 167 (d 168 (jU 3187474 0x1c2bbdd0059a2f1028a42a104280ab69) (d 169 (jU 5315346 0x2f0b8fd7b3e1a4e5a40bc5b8cf100a19771cb787f) (d 170 (jU 12884764 0x9de277fa7ce898af53c8c234f2de7624ef002132813bcc9c67629d233494c24ece7649d2270ce6692a70a79a9cc9de3f9d8aea74) (d 171 (jU 6427423 0x38f139a7ec2722993b9ad3ca13a265094ec0b49c907a390885ecc99561395a79c2720c27627) (d 172 (uSf 0x6e337fd2fa4429a26da37c2002cc1c778f1de87e87f) (bKB 0x2655a801403758d0294f835a801403758d0294fae57ac1002866eb1a0529f62b259ad16ab6400b5a1e401504781f37dbae172ba400a69bac6814a7ddaf17abe5f8803f50a974a2340e67f01002a65523a8a11a07cdf82c261a00558dd6340a53f118ac663b2192ca1003108ea288681b3be5a00578aa475142340f9bf319ace400b09bac6814a7e7b41a2801643758d0294fd269b51002ce6eb1a0529faad66bb61b28016c3758d0294f82dc378ff25f488566da37c2002cc1c778f0ef59820fe15cae2c62c75cb73e5517d29396daec60013196345ad8e16b0452a26b10fb1c583f8242006e9bc4ec63eb13b1b812026322e83ef0fd39e7e78d19279c9d8f38c4512a7ad80089579696a7829a4e1f80f1f2808136402203e27613bfcfb9febf9d131593cc234f31c9de00426502779938cec53a111f266929849d9cec93a44e19ccd254e14f353993bc7f3b15d4e818936383a03e6e37bdf89fe23e910acdb46f840059838ef1e2bd820fe16cae3e1fe1d3dbcf93e331c7a80f311e9994642898763d43fb411904c67c7e1ed081fc8e6e37b7f89fe23e910acdb46f840059838ef1e2bd820fe16cae3e1fdbd3dbcf93e331c7a80f311e9994642898763d43fb411904c67c7e1ed081fc8e6e37b1f89fe23e910acdb46f840059838ef1e2bd820fe16cae3e1fd5d3dbcf93e331c7a80f311e99b0a261d8f5336ed204c67c7e1ed080c136362103e8cb83a6fb4462189ee35d3a504e446534602ca3893924115b14651ab0d0ae9c3f9034b09e0c4373a2803fc5f36bcfb09b25a4fcd741f4d29528cbd9886481e450baeb2b32e22f11d0fa0b89ae4e0a3263c2683e9d84efe8fce898af53c8c234f18e4ef002132813bcc9c67629d233494c24ece7649d227067334953853cd4e64ef0fe7615d4e818937363683e40092340044ce3e1f8f8f673c1e4f8cc73d40f344d8a24f81f4cb713c9ea40985f1ed080a136382083e3e1fc5d3dbcf93e331c7a80f311e9994642898763d43fb411904c67c7e1ed081fc8e6e379bf89fe23e910acdb46f840059838ef1e2bd820fe16cae3e1fbfd3dbcf93e331c7a80f311e99b0a261d8f5336ed204c67c7e1ed080c136362103efc739fa7e5e23044f26d766c5892634a93026480b5a28ca35428a1a24630fcad44821cbe26c3343f84b1dcb235f3780412ec26f34dd9190ec69b9a6e44d94c0854fb376b9bdd375ed2126472c2883e385ed75e7ed191693f9af4e8d1454514bacc20c48c8555cb2594b844af43f40bc5c9e0a3363a2603e27613bf67b9febf9d131593cc234f31c9de00426502779938cec53a111f266929849d9cec93a44e19ccd254e14f353993bc7f3b15d4e818936383a03e6e3789f89fe23e910acdb46f840059838ef1e2bd820fe16caef87d6e3dbdf27c6639ea07989f2322898ecf50fed08c82637c7e392dd080a136382103e30685f03293ee581e692430566b0c69253061ca9be1fe08247281a03ef0403afcaa53def3c980083c08b1070c032847be512082462c1903f72c11634bd4ff5f49fc38504c2c9f964523363af2e00e92f2e553f3794953f6b94f8585e5025e579492d09ee145c2ac8c048cd42445e5c7f7945791881ab36384003ee0e479a7f688c6327b9ae9d2827223242363009d4712724822a9ca328d2716ce69c7f20689c9e0c4363e2a03e4ec277d0e93f5fce84ec3b22798469e63a77801099413bcc9cd3a12734c1a7789db27489c07e59d8ced54e14f3538bf3b15d4e816936383703e3e1f9fd3dbcf93e331c7a80f311e9994642898763d43fb411904c67c7e1ed081fc8e371bf5f93fc8fa442b36d1be1001660e3bc795ec10fe1649e3e1f99d3dbcf93e331c7a80f311e9994642898763d43fb411904c67c7e1ed081fc8e5f)))))) (jU 11672346 0x13bc09dd23fafaeb97672fe98f3be244a9c4ef911f29de847d9fdc3b369de04ec8ecb4f337b069b1cef8fd3bd8c7e64)) (jU 12720923 0x1d989dfc11fd7cbae4ece5fd31d3be24454e13be423e49de823ec7f70766c9de027643b2c9e66f60d3634efd2779277b0c7e64)))))))) JU))) JV)) (uB 0x401fc97))))))) JW))))) JX) (uAO 0x10064a75288d))) (jU 5346078 0x1f9f4c4d8ad1e63e0fe796b95c3e9e183da227659a5730a38649001e1f62ba13)))))))) JY)))) Jb) (d 115 (uA1 0x88084a7df126c7226029113334620fcd7a8a1100814423275d59af2885111af424cea113934a229af29c538094) (uFO 0x18f14c9ffc58b1cb780e45bce71b63f366ed82d2b6458fa3b3678d9a30728e2816f99cada9b318c319184))))) (bKB 0x1407ae4074df6f21327df89398e44e02c889ccd8c494da1afa8b0890212892333aeb66be5145148d7d0999da1138fe254d7c11027896009a0cf47b9a2c19209)))))))))) (bKB 0xda4d69390dcfe7f9e48a7b2be6f9ae5c2c3c345c342b966d0b0500090a25efd4080a347301f03e8567e89c47991a519ff600a5f62722eac841366fa24e2ea4a4426149dcdb4d85feb43927d10904b29b09e14837322e03f1268acae84cc40720852e6f0fd051d27d7668226caaad26292ca88de27c5440894a22c3f48ae280a037302003e09))) (bKB 0x280f5c9b49a4e9dfcf675bd9fdeefeab4e00c969c998a07a2df64ee5fc8b4da07ab43267daa4fe4fe13c2ce241b207c7e5a6579e40b41b1918c1f229c3f24ea1ea99e2469c100497046ba29c28a0474b9a7009024b367b0db587b32cc869395920b8088e0fd9648710b49b9a18c1f9209))))))))))) (bKB 0x501eac9481432f0bf88e46530ba3881a68e2248e90a147688da21159b4c62ae0e534281c83ede6fcf3207010dd88b8168ba9624f221a410b0d7602b820c2372e1a83f7afd2234aa2e40b2a6ba4acaa315c7660c57753e1453e09)))) (bKB 0x1407aa4512c9cc0e531c8e0adfe831e78b5249641e11c8084d5e2b257a554123c2600960a8c210ae4d29aa0aa96222d8e12500d6435e5de9364e45b06b7d5a99dd9dd749c4f10354e8342a050cee4b78c280f41082819911c1f5dffb3660e4d81468225113011a813c618ac698a307e94d41748d11361d2ee5d1745ea109392971381f041c1c8cada4d17ff9e9b59cd9e1d2ef75fabbfc0146a20eff24d147fae699bd4de48efed1febbe37de4af206c3a31fc423fe3f3bfed986cc8d84d910c49b1c1c81f9e71578ce42b1f0d2398e7a9800201240d2c68393982d079611215968306829a0d0d03390ac13c676cc7d06839fb41e4f309e684f113c90c01a9c1d41f92677f73f3efc89f1eb9eaf07ca2787de8ef9de93ac2272658613ac226961a3de859c181e98c310c9c89eae1ecc33431192167253a3403e237fa7e29f86b91c897053a38e23946b18229191c7244212201112409525f1668822509102252be2629c14c08721c82865ff7617ca942b5e89ae292e91dc85e50534040ad662bd454430afe0c9500e5bfcbb61a6e6b1e158e7c40053f106989e1023979e5b3942b03fe58f2c8202e60262d7b83dd7c485632411f93160624d4c8c80f9c8bc34f2f7a4fc9e00897e0d37ead267bb3dd7a4f14a8f49d0341521499ee4bfc61d7a0424c68604d07dafd80c7de75f5079160841af3f4f5a3119e4d7dd61ac9a8eb0327f3cb03100206d7dd64219c24e68645207c49c9403547b57ccfa7864a3e1467956ba23d573d578abaa46dc6895cb85c548a47aaea3ed9875b8448adfef35f3e0f458425af3ea36267a6bcd64f58d69a9d60c9f9eb01b200804063d6913cc443bce522ff491f9bbe001602d6505e1246322e7ec02722e6917d245a96b90cdab00881290ef00ef01de8b1383138a45f705ed566ce1cc34303583e55ffb695be2aff9e6c3e0098163087e4abfc95b255fedbe191e9557e3cabfe55f6e3d2a94915782af0abe61a043404d80abfefd5faafb661ec24343b03ee2721ca6ff9787f68e40200fca8fa169c043f33f4ea45ea805a7e80827ecff319c3babc102783deef5c2f6bc5cae69535d21be8ae2801228c85ed77457080a3362e1d03e207fff370767b7678028924c3b3c9344ecf20226dd9d933b3a7611fb2d0112d8fcf60ecf67677d922f8fcb682c54f00e8ae84c2052fe29e864020130062ee72385f37df9488d52ec0b22e29174959238cbb306b44f830cdc98600f8be6fbf2c8c6d6cc45cac14ac94889cad1ca4484884056c47908310dcb8740f9c010be6fbf17a705eecacec7cac14ac8837f923002804102202060bc3fb0ae080c437322183f7e6fbf8be9e0beee573b8fcae0b2b91437fc91c0450080888c060705f0fee15c280e537322483e2f9bdf09af9c2f07dab03e4fab0aad2a2460ffa429020a14800041787ec37220c427362303e47)))
  ⟨⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨⟨r16,r17⟩,⟨r18,r19⟩⟩⟩,⟨⟨r20,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,r26⟩⟩⟩⟩⟩,⟨⟨⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩,⟨⟨r33,⟨r34,r35⟩⟩,⟨⟨r36,r37⟩,⟨r38,r39⟩⟩⟩⟩,⟨⟨⟨r40,⟨r41,r42⟩⟩,⟨⟨r43,r44⟩,⟨r45,r46⟩⟩⟩,⟨⟨r47,⟨r48,r49⟩⟩,⟨⟨r50,r51⟩,⟨r52,r53⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r54,⟨r55,r56⟩⟩,⟨r57,⟨r58,r59⟩⟩⟩,⟨⟨r60,⟨r61,r62⟩⟩,⟨⟨r63,r64⟩,⟨r65,r66⟩⟩⟩⟩,⟨⟨⟨r67,⟨r68,r69⟩⟩,⟨⟨r70,r71⟩,⟨r72,r73⟩⟩⟩,⟨⟨r74,⟨r75,r76⟩⟩,⟨⟨r77,r78⟩,⟨r79,r80⟩⟩⟩⟩⟩,⟨⟨⟨⟨r81,⟨r82,r83⟩⟩,⟨⟨r84,r85⟩,⟨r86,r87⟩⟩⟩,⟨⟨r88,⟨r89,r90⟩⟩,⟨⟨r91,r92⟩,⟨r93,r94⟩⟩⟩⟩,⟨⟨⟨r95,⟨r96,r97⟩⟩,⟨⟨r98,r99⟩,⟨r100,r101⟩⟩⟩,⟨⟨r102,⟨r103,r104⟩⟩,⟨⟨r105,r106⟩,⟨r107,r108⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r109,⟨r110,r111⟩⟩,⟨r112,⟨r113,r114⟩⟩⟩,⟨⟨r115,⟨r116,r117⟩⟩,⟨⟨r118,r119⟩,⟨r120,r121⟩⟩⟩⟩,⟨⟨⟨r122,⟨r123,r124⟩⟩,⟨⟨r125,r126⟩,⟨r127,r128⟩⟩⟩,⟨⟨r129,⟨r130,r131⟩⟩,⟨⟨r132,r133⟩,⟨r134,r135⟩⟩⟩⟩⟩,⟨⟨⟨⟨r136,⟨r137,r138⟩⟩,⟨⟨r139,r140⟩,⟨r141,r142⟩⟩⟩,⟨⟨r143,⟨r144,r145⟩⟩,⟨⟨r146,r147⟩,⟨r148,r149⟩⟩⟩⟩,⟨⟨⟨r150,⟨r151,r152⟩⟩,⟨⟨r153,r154⟩,⟨r155,r156⟩⟩⟩,⟨⟨r157,⟨r158,r159⟩⟩,⟨⟨r160,r161⟩,⟨r162,r163⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r164,⟨r165,r166⟩⟩,⟨r167,⟨r168,r169⟩⟩⟩,⟨⟨r170,⟨r171,r172⟩⟩,⟨⟨r173,r174⟩,⟨r175,r176⟩⟩⟩⟩,⟨⟨⟨r177,⟨r178,r179⟩⟩,⟨⟨r180,r181⟩,⟨r182,r183⟩⟩⟩,⟨⟨r184,⟨r185,r186⟩⟩,⟨⟨r187,r188⟩,⟨r189,r190⟩⟩⟩⟩⟩,⟨⟨⟨⟨r191,⟨r192,r193⟩⟩,⟨⟨r194,r195⟩,⟨r196,r197⟩⟩⟩,⟨⟨r198,⟨r199,r200⟩⟩,⟨⟨r201,r202⟩,⟨r203,r204⟩⟩⟩⟩,⟨⟨⟨r205,⟨r206,r207⟩⟩,⟨⟨r208,r209⟩,⟨r210,r211⟩⟩⟩,⟨⟨r212,⟨r213,r214⟩⟩,⟨⟨r215,r216⟩,⟨r217,r218⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def utA : RArray Formula := (b 138 (b 69 (b 34 (b 17 (efR jVpO jVYS jVCz (l (q (a jVgX jVAO))) (l jV5M) jVg7 (l jV5N) (l (o (q jVWG) jV5O)) jVCl (l (q jV5P)) (l (o jVDA (q jV5Q))) (l (q (a jVHc jVA6))) (l (q (a jV1 jVBX))) (l (o jVCj (q jVJT))) (l (o jVKq jVEZ)) jVF2 (l jV5R)) (b 25 (b 21 (b 19 (b 18 jVXL jVYQ) (b 20 jVg3 (l jVpP))) (b 23 (b 22 (l (q (a (a jVU jVAd) jVCa))) (l jV5S)) (b 24 (l jVpQ) jVYZ))) (b 29 (b 27 (b 26 jVTE (l jVpR)) (b 28 (l jVpS) jVBJ)) (b 31 (b 30 jVBv (l jV5T)) jV5U)))) (b 51 (b 42 (b 38 (b 36 (b 35 jVC4 (l (q (a jVz jVDs)))) (b 37 (l jVpT) jVgh)) (b 40 (b 39 jVVT jVIA) (b 41 (l (q jVpe)) (l (q jVpf))))) (b 46 (b 44 (b 43 (l (q (a jVHJ jVBN))) jVOE) (b 45 (l (o jViq (q (a (a (a jVAO jVz) jVA) jV8)))) (l jV5V))) (b 48 (b 47 jVBy (l (q (a jVAB jV5)))) (b 49 (l (q (a jVAS jV3))) (b 50 jVEx jVYI))))) (b 60 (b 55 (b 53 (b 52 (l (o jVCj jVKo)) (l (q (a (a (a jVMz jVs) jVAE) jVBB)))) (b 54 (l (q (a (a (a jVTI jVV) jVAJ) jVBi))) (l (q (a jV5W jVBB))))) (b 57 jV5X jV5Y)) (b 64 (b 62 (b 61 jVDI jVDl) (b 63 jVDe jVCu)) (b 66 (b 65 jVLi jVOM) (b 67 (l (q (a jVAB jVj))) (b 68 (l (q (a jVAS (v 0)))) (l jV5Z)))))))) (b 103 (b 86 (b 77 (b 73 (b 71 (b 70 (l (q (a jVAM jVAm))) (l (q (a jVAd jVAQ)))) (b 72 (l jV5a) jVg4)) (b 75 (b 74 jVg5 jVg6) (b 76 (l jVpU) (l (q (a jVCa jVAK)))))) (b 81 (b 79 (b 78 (l jVpV) (l jVpW)) (b 80 (l (q (a (a (a (a (a (a (a (a (m 10 jVV) (m (-7) jVX)) jVAR) jVAE) jVOC) jVgU) jVDT) (m 10 jVAM)) (m 5 jVAK)))) (l (q (a (a (a (a (a (a (a jVLK jVm) jVPe) jVA) jV6) jVGP) (m 6 jVAM)) jVUT))))) (b 83 (b 82 (l (q (a (a (a (a jV5C (m (-51) jV0)) jVPi) (m 161 jVAM)) (m 10 jVAK)))) (l (o (q (a jVIG jVAm)) (q (a (a jVFY jV4) jV6))))) (b 84 (l (q (a (a (a (a (a (a jVY5 jVAF) jV0) jVAD) jVF3) jVAU) jVb))) (b 85 jVHr jVpX))))) (b 94 (b 90 (b 88 (b 87 jVHz (l jVQe)) (b 89 jVCb jVpY)) (b 92 (b 91 (l (o (q (a jVbk jVA0)) (q (a jVL8 jVAq)))) (l jVUj)) (b 93 jVMu jVIa))) (b 98 (b 96 (b 95 jVDy (l jVpL)) (b 97 jVMC (l (o (q (a (k 25) jVm)) (q (a jVHu jVX)))))) (b 100 (b 99 (l jVTH) (l (o (q (a (k 19) jVE)) (q (a jVJz (v 5)))))) (b 101 (l jVae) (b 102 jVIc (l jVaK))))))) (b 120 (b 111 (b 107 (b 105 (b 104 jVpZ (l (o (q (a (k 25) jVE)) (q (a jVHu (v 5)))))) (b 106 jVHj (l (o (q (a (k 25) jVs)) (q (a jVHu jVV)))))) (b 109 (b 108 (l (o (q (a jVEU jVD)) (q (a jVE7 jVB)))) (l (o (q (a jVCp jVAH)) (q (a (v 8) jVAD))))) (b 110 (l (o (q (a jVET jVy)) (q (a jVEN jVa)))) (l jVhl)))) (b 115 (b 113 (b 112 jVlG (l (o (q (a (k 39) jVw)) (q (a (k (-40)) jVd))))) (b 114 (l (o (q (a (k 13) jVF)) (q (a jVFm (v 7))))) jVES)) (b 117 (b 116 (l jVao) (l jVkN)) (b 118 jVKw (b 119 (l (o (q (a (k 21) jVk)) (q (a jVJM jVL)))) (l (o (q (a (k 31) jVAR)) (q (a jVLz jVAC))))))))) (b 129 (b 124 (b 122 (b 121 jVhs (l jV5b)) (b 123 (l jVsB) (l (o jV5c jV5d)))) (b 126 (b 125 jVhY jVKj) (b 127 (l (o (q (a (a jVBm jVN) jVU)) (q (a (a (k 5) jVI) jVR)))) (b 128 (l jVSC) (l (o (q (a (k 29) jVk)) (q (a jVIe jVL)))))))) (b 133 (b 131 (b 130 (l (o (q (a (k 28) jVe)) (q (a jVLg (v 1))))) (l (o (q (a jVC3 jVp)) (q (a jVD2 jVf))))) (b 132 (l jV5I) (l jV5e))) (b 135 (b 134 (l jVwU) (l jVwV)) (b 136 (l jVQf) (b 137 (l (o (q (a (k 37) jVk)) (q (a jVL0 jVL)))) (l (o (q (a (k 16) jVAU)) (q (a jVFn jVAK)))))))))))) (b 207 (b 172 (b 155 (b 146 (b 142 (b 140 (b 139 (l (o (q (a (a jVE7 jVg) jVAK)) (q (a (a jVEU jVT) jVAU)))) (l (o (q (a (k (-79)) jVP)) (q (a (k 78) (v 3)))))) (b 141 jVhP (l (o (q (a jVDK jVS)) (q (a (k 9) jVl)))))) (b 144 (b 143 (l jVYs) (l (o jVpb jVpa))) (b 145 (l (o (q (a (k 47) jVk)) (q (a (k (-48)) jVL)))) (l (o (q (a (k 46) jVF)) (q (a (k (-47)) (v 7)))))))) (b 150 (b 148 (b 147 jVhR (l (o (q (a (a (a jVET (v 6)) jVl) jVO)) (q (a (a (a jVEN jVQ) jVS) jVb))))) (b 149 (l (o (q (a (k 51) jVk)) (q (a (k (-52)) jVL)))) (l (o (q (a (k 152) jVm)) (q (a (k (-153)) jVX)))))) (b 152 (b 151 (l (o (q (a (k 102) jVz)) (q (a (k (-103)) jVu)))) (l (o (q (a jVHP jVH)) (q (a (k 26) (v 2)))))) (b 153 (l (o jVpc jVpd)) (b 154 (l (o (q (a (k 55) jVk)) (q (a (k (-56)) jVL)))) (l (o (q (a (k 54) jVe)) (q (a (k (-55)) (v 1)))))))))) (b 163 (b 159 (b 157 (b 156 (l (o (q (a (k 27) jVR)) (q (a jVMw jVU)))) (l jVQJ)) (b 158 (l (o (q (a jVEV jVr)) (q (a jVFS jVc)))) (l (o (q (a (k (-62)) jVy)) (q (a (k 61) jVa)))))) (b 161 (b 160 (l (o (q (a (k 63) jVk)) (q (a jVPQ jVL)))) (l (o (q (a (k 188) jVw)) (q (a (k (-189)) jVd))))) (b 162 (l (o (q (a (k (-127)) jVP)) (q (a (k 126) (v 3))))) (l (o (q (a (k 31) jVp)) (q (a jVLz jVf))))))) (b 167 (b 165 (b 164 (l (o (q (a (k 65) jVk)) (q (a (k (-66)) jVL)))) (l (o (q (a (k 65) jVAW)) (q (a (k (-66)) jVAO))))) (b 166 (l (o (q (a (k 98) jVAR)) (q (a (k (-99)) jVAC)))) (l (o (q (a (k 132) jVs)) (q (a (k (-133)) jVV)))))) (b 169 (b 168 (l (o (q (a (k 30) jVAU)) (q (a jVJ7 jVAK)))) (l (o (q (a (a jVGY jVg) jVAK)) (q (a (a (k 23) jVT) jVAU))))) (b 170 (l (o (q (a (k 69) jVk)) (q (a (k (-70)) jVL)))) (b 171 (l (o (q (a (k 68) jVe)) (q (a (k (-69)) (v 1))))) (l (o (q (a (a (a (a (a (a (a (a jVJW (v 1)) (v 2)) (v 7)) (v 8)) jVo) jVW) jVR) jV4)) (q (a (a (a (a (a (a (a (a (k 34) jVe) jVH) jVF) jVA) jVM) jVx) jVU) jV0)))))))))) (b 189 (b 180 (b 176 (b 174 (b 173 (l jVqq) (l (o (q (a (k 73) jVk)) (q (a (k (-74)) jVL))))) (b 175 (l (o (q (a (k 72) jVe)) (q (a (k (-73)) (v 1))))) (l (o (q (a (a (a (a (a (a (a (a (k (-37)) (v 1)) (v 2)) (v 7)) (v 8)) jVo) jVW) jVR) jV4)) (q (a (a (a (a (a (a (a (a (k 36) jVe) jVH) jVF) jVA) jVM) jVx) jVU) jV0)))))) (b 178 (b 177 (l (o (q (a (k 75) jVk)) (q (a (k (-76)) jVL)))) (l (o (q (a (k 74) jVe)) (q (a (k (-75)) (v 1)))))) (b 179 (l (o (q (a (a (a (a (a (a (a (a jVL0 (v 1)) (v 2)) (v 7)) (v 8)) jVo) jVW) jVR) jV4)) (q (a (a (a (a (a (a (a (a (k 37) jVe) jVH) jVF) jVA) jVM) jVx) jVU) jV0)))) (l (o (q (a jVEF jVl)) (q (a jVE8 jVS))))))) (b 184 (b 182 (b 181 (l (o (q (a jVL7 jVb)) (q (a jVIv jVO)))) (l (o (q (a (k 32) jVD)) (q (a jVH3 jVB))))) (b 183 (l jVwc) (l (o (q (a jVEF jVo)) (q (a jVE8 jVM)))))) (b 186 (b 185 (l jVQL) (l (o (q (a (k 17) jVr)) (q (a jVF7 jVc))))) (b 187 (l jVZf) (b 188 (l jVZr) (l (o (q (a (k 124) jVE)) (q (a (k (-125)) (v 5)))))))))) (b 198 (b 193 (b 191 (b 190 (l (o (q (a (k 92) jVAR)) (q (a (k (-93)) jVAC)))) (l (o (q (a (k 62) jVD)) (q (a (k (-63)) jVB))))) (b 192 (l (o (q (a jVDv jVl)) (q (a jVFR jVS)))) (l (o (q (a (k 133) jVz)) (q (a (k (-134)) jVu)))))) (b 195 (b 194 (l (o (q (a jVOg jVH)) (q (a (k 33) (v 2))))) (l (o (q (a (k 25) jVr)) (q (a jVHu jVc))))) (b 196 (l (o (q (a (k 145) jVs)) (q (a (k (-146)) jVV)))) (b 197 (l jVq0) (l (o (q (a (k 74) jVD)) (q (a (k (-75)) jVB)))))))) (b 202 (b 200 (b 199 (l (o (q (a (k 78) jVD)) (q (a (k (-79)) jVB)))) (l (o (q (a (k 78) jVe)) (q (a (k (-79)) (v 1)))))) (b 201 (l (o (q (a (k 39) jVR)) (q (a (k (-40)) jVU)))) (l (o jV5f jV5g)))) (b 204 (b 203 (l (o (q (a (a jVDK jVT) jVAM)) (q (a (a (k 9) jVg) jVAd)))) (l (o (q (a (k 84) jVD)) (q (a (k (-85)) jVB))))) (b 205 (l (o (q (a (k (-84)) jVy)) (q (a (k 83) jVa)))) (b 206 (l (o (q (a (k 41) jVb)) (q (a jVJY jVO)))) (l (o (q (a (k 86) jVD)) (q (a (k (-87)) jVB))))))))))) (b 241 (b 224 (b 215 (b 211 (b 209 (b 208 (l (o (q (a (k 258) jVm)) (q (a (k (-259)) jVX)))) (l (o (q (a (k (-174)) jVP)) (q (a (k 173) (v 3)))))) (b 210 (l (o (q (a (k 43) jVp)) (q (a jVOb jVf)))) (l (o (q (a (a jVD4 jVT) jVAM)) (q (a (a jVD3 jVg) jVAd)))))) (b 213 (b 212 (l (o (q (a (k 92) jVD)) (q (a (k (-93)) jVB)))) (l (o (q (a (k 92) jVF)) (q (a (k (-93)) (v 7)))))) (b 214 (l (o (q (a (k 44) jVAU)) (q (a (k (-45)) jVAK)))) (l (o (q (a (k 278) jVw)) (q (a (k (-279)) jVd))))))) (b 219 (b 217 (b 216 (l (o (q (a (k 94) jVAW)) (q (a (k (-95)) jVAO)))) (l (o (q (a (k 94) jVD)) (q (a (k (-95)) jVB))))) (b 218 (l (o (q (a (k 95) jVk)) (q (a (k (-96)) jVL)))) (l (o (q (a (k 47) jVo)) (q (a (k (-48)) jVM)))))) (b 221 (b 220 (l (o (q (a jVGY jVS)) (q (a (k 23) jVl)))) (l (o (q (a (k 98) jVD)) (q (a (k (-99)) jVB))))) (b 222 (l (o (q (a (k 49) jVi)) (q (a jVM2 jVh)))) (b 223 (l jV5J) (l (o (q (a (k 102) jVD)) (q (a (k (-103)) jVB))))))))) (b 232 (b 228 (b 226 (b 225 (l (o (q (a (k 102) jVe)) (q (a (k (-103)) (v 1))))) (l (o (q (a (k 51) jVR)) (q (a (k (-52)) jVU))))) (b 227 (l (o (q (a (a jVE7 jVT) jVAM)) (q (a (a jVEU jVg) jVAd)))) (l (o (q (a (k 26) jVl)) (q (a jVHP jVS)))))) (b 230 (b 229 (l (o (q (a (k 110) jVD)) (q (a (k (-111)) jVB)))) (l (o (q (a (k 110) jVF)) (q (a (k (-111)) (v 7)))))) (b 231 (l (o (q (a (k 54) jVb)) (q (a (k (-55)) jVO)))) (l (o (q (a (k 225) jVs)) (q (a (k (-226)) jVV))))))) (b 236 (b 234 (b 233 (l (o (q (a (a (a jVMw (v 6)) jVl) jVO)) (q (a (a (a (k 27) jVQ) jVS) jVb)))) (l (o (q (a (k 114) jVD)) (q (a (k (-115)) jVB))))) (b 235 (l (o (q (a (k (-114)) jVy)) (q (a (k 113) jVa)))) (l (o (q (a (k (-58)) jVH)) (q (a (k 57) (v 2))))))) (b 238 (b 237 (l jV5K) (l (o (q (a (k 118) jVD)) (q (a (k (-119)) jVB))))) (b 239 (l (o (q (a (k 354) jVm)) (q (a (k (-355)) jVX)))) (b 240 (l (o (q (a (k 59) jVp)) (q (a (k (-60)) jVf)))) (l (o (q (a (a jVD2 jVT) jVAM)) (q (a (a jVC3 jVg) jVAd)))))))))) (b 258 (b 249 (b 245 (b 243 (b 242 (l jV5L) (l (o (q (a (k 126) jVD)) (q (a (k (-127)) jVB))))) (b 244 (l (o (q (a (k 378) jVw)) (q (a (k (-379)) jVd)))) (l (o (q (a (k (-254)) jVP)) (q (a (k 253) (v 3))))))) (b 247 (b 246 (l (o (q (a (k 190) jVAR)) (q (a (k (-191)) jVAC)))) (l (o (q (a (k 254) jVz)) (q (a (k (-255)) jVu))))) (b 248 (l (o (q (a (k 128) jVAW)) (q (a (k (-129)) jVAO)))) (l (o (q (a (k 257) jVE)) (q (a (k (-258)) (v 5)))))))) (b 253 (b 251 (b 250 (l (o (q (a (k 128) jVD)) (q (a (k (-129)) jVB)))) (l (o (q (a (k 62) jVAU)) (q (a (k (-63)) jVAK))))) (b 252 (l (o (q (a (k 64) jVo)) (q (a (k (-65)) jVM)))) (l (o (q (a (k 130) jVD)) (q (a (k (-131)) jVB)))))) (b 255 (b 254 (l (o (q (a (k 130) jVe)) (q (a (k (-131)) (v 1))))) (l (o (q (a (a (a (a (a (a (a (a (k (-66)) (v 1)) (v 2)) (v 7)) (v 8)) jVo) jVW) jVR) jV4)) (q (a (a (a (a (a (a (a (a (k 65) jVe) jVH) jVF) jVA) jVM) jVx) jVU) jV0))))) (b 256 (l (o (q (a (k 32) jVl)) (q (a jVH3 jVS)))) (b 257 (l (o (q (a (k 134) jVD)) (q (a (k (-135)) jVB)))) (l (o (q (a (a (a (a (a (a (a jVXy (v 2)) (v 8)) (v 9)) jVB) jVJ) jVR) jV4)) (q (a (a (a (a (a (a (a jVOl jVH) jVA) jVC) jVD) jVG) jVU) jV0))))))))) (b 267 (b 262 (b 260 (b 259 jVHp jVCd) (b 261 jVH4 jVj1)) (b 264 (b 263 (l jVYt) (l (o (q (a (k 27) jVr)) (q (a jVMw jVc))))) (b 265 jVhp (b 266 (l (o (q (a (k 32) jVr)) (q (a jVH3 jVc)))) (l jVp0))))) (b 271 (b 269 (b 268 (l jVrC) (l (o (q (a (k 31) jVr)) (q (a jVLz jVc))))) (b 270 (l (o (q (a jVEV jVn)) (q (a jVFS jVZ)))) (l (o (q (a (k 34) jVr)) (q (a jVJW jVc)))))) (b 273 (b 272 (l (o (q (a (a (a (a jVEE jVl) jVR) jVf) jVAM)) (q (a (a (a (a jVN jVS) jVU) jVp) jVAd)))) jVFa) (b 274 jVJJ (b 275 (l jVcc) (l (o (q (a (a (a (a (v 9) jVq) jVr) jVZ) jV4)) (q (a (a (a (a jVDq jVK) jVc) jVn) jV0)))))))))))))
private theorem uCq2 {c:Context} (h:known c (follow utA.get 60 false)) : False :=
 Gap74.udp (d 63 (d 14 (d 7 (d 51 (uL 0x324e) (d 13 Jd (jU 9638549 0x624101ac4223e00ac3c14987820a44883c04126b1bad0f1088dae6b37))) (jU 9443862 0x7510000da750464f50dbdc5ea5ea29bf50a5099eb69b4ec7504664785c669969b699)) (uDr 0x27aa9c26c8c5baae3e8c99a186db6d2af939c26c86fb)) (d 61 Je (jU 12915222 0x827a058a3d413e35f4ef69a6ee9a34d2d37b4d4d324b3bfbda4bda8514292825412f04f7c236e851))) h (by decide +kernel)
private theorem uCq9 {c:Context} (h:known c (follow (follow (follow utA.get 60 true) 63 false) 84 false)) : False :=
 Gap74.udp Jf h (by decide +kernel)
private theorem uCrA {c:Context} (h:known c (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 false)) : False :=
 Gap74.udp (d 78 (d 61 (jU 3183254 0x2c30132aa720a428414fcc4ce4264b) (jU 12587544 0xac7402c36f6b1d75633c49d53bb85469b0d3669b48545638ac52151ffdf53b9789b0a64298044ab1db563808ff)) (d 61 (jU 10752536 0x25f8ded0110e52f91a044f801db512c41e237907b0a112d1a61432b7f6d6dbb8d0223e5d0bbf) (uKq 0xbc5e65747c53d36709dd137e78560002514113d4b))) h (by decide +kernel)
private theorem uCrB {c:Context} (h:known c (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 false)) : False :=
 Gap74.udp (d 14 (d 13 Jd (d 51 (uL 0x324e) (uMy 0x62410199c12111e98f00563d53608291220f01049acdd6ee7248447a69735b7))) (uEx 0x27a97c608fe88c5b9b6e8c99a186db6d2afa7d608fe886fb)) h (by decide +kernel)
private theorem uCrC {c:Context} (h:known c (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 false)) : False :=
 Gap74.udp (jU 15077912 0x3ad792e9d00d168265d3a70250ccbd4a1606f3c3b50cfc8666ccc78728673666326cfb037981bcf81e219c99c08f4ba71d5bf) h (by decide +kernel)
private theorem uCrD {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 false)) : False :=
 Gap74.udp (d 4 (uQB 0x2f17995e7a7aa6a769fae0900024da7adc93) (d 10 (uEK 0x1785d315e7d1a3c28b506bd62c69500245214fac40a84) (uEJ 0xbc5e6579e9a78a59703d75d966aa01051369e9b2097081))) h (by decide +kernel)
private theorem uCrE {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 false)) : False :=
 Gap74.udp (uBO 0xc06221692142313b27424028293d24) h (by decide +kernel)
private theorem uCrF {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 false)) : False :=
 Gap74.udp (d 10 (uF2 0x2f17995e7a69e2965c27659aa804944ca7a4d74825c13) (uEJ 0xbc5e6579e9a78a59709d966aa01051369e935d2097081)) h (by decide +kernel)
private theorem uCrG {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 false) 85 false)) : False :=
 Gap74.udp (jU 5247511 0x176f1db9eb4d62d7cb4b2e16ef565002144912069d7b813) h (by decide +kernel)
private theorem uCq3 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 false) 85 true) 86 false)) : False :=
 Gap74.udp (uAz 0x911708e4e) h (by decide +kernel)
private theorem uCq4 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 false) 85 true) 86 true) 87 false)) : False :=
 Gap74.udp (uA4 0x7857b3053428a6d4bc9c997cfa1227a3a18dd9e4b6cbf1a4a4047d1d16c92f7) h (by decide +kernel)
private theorem uCq5 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 false) 85 true) 86 true) 87 true) 88 false)) : False :=
 Gap74.udp (uA 0xbb4c4f) h (by decide +kernel)
private def bKC:=tree85 d (fun i=>[Jg,Jh,Ji,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jq,Jr,Js,Jt,Ju,Jv,Jw,Jx,Jy,Jz,J0,J1,J2,J3,J4,J5,J6,J7,J8,J9,JAA,JAB,JAC,JAD,JAE,JAF,JAG,JAH,JAI,JAJ,JAK,JAL,JAM,JAN,JAO,JAP,JAQ,JAR,JAS,JAT,JAU,JAV,JAW,JAX,JAY,JAZ,JAc,JAd,JAe,JAa,JAb,JAf,JAg,JAh,JAi,JAj,JAk].getD i Jg) (fun i=>[(uRh),(uLX),(uFC),(uOf),(uEL),(uB),(uDq),(uO5),((fun t=>jU (t%268435456) (t >>> 28))),(uVt),(uKF),(uDg),(uI7),(s 7 8 3),(uFS),(uC6),(uQX),(s 4 8 28),(uH2),(uG),(uEj),(uEF),(uJA),(uMM),(uAR),(uBe),(uK),(uZJ),(uKc),(uDM),(uLb),(uAc),(uE),(uPY),(uBy),(uAl),(uEy),(uBj),(uYg),(uD8),(uKM),(uD7),(uId),(uKO),(uAB),(uEx),(uER),(uVi),(s 6 9 16),(uEm),(uQD),(uLh),(s 8 11 4),(uZB),(s 8 9 3),(uPk),(uaC),(uQw),(s 8 10 8),(uFL),(s 8 10 6),(s 8 11 6),(uBl),(uZK),(uNt),(uDe),(uOg),(uXG),(uCo),(uCO),(uGz),(s 8 11 5),(s 8 10 4),(uPB),(uIS),(uFz),(uBD),(uMW),(uSf),(uYx)].getD i (uRh)) (uRh) 9 7 7
private theorem uCq6 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 false) 85 true) 86 true) 87 true) 88 true)) : False :=
 Gap74.udp (d 89 (d 90 (d 91 (uRh 0x67e0cfc190197867e43855233f134f3988083ad9d19933083360d8e90c0326300c899319f5351c1a38c4) (d 92 (d 93 (uLX 0x31c7c6e667a1fc840a2278b86466431a407ce62929910e077f6f924663d513e3cd3e8e94) (d 94 Jg (d 95 (uFC 0x9e2be27e3e535879087461e72287a5908f6872434875036bb47e47a4a2521f3268729f48f8e94) (d 44 (uOf 0x4f83c6947dc412dc6316da936c4d26c863d9ba4a73a48e024985dd2336d294738c90) (d 96 (d 97 (bKC 0x1888ec6679a0ff85ac860e896b399fd80d98b523a4e68614336db36ce5ae665980b52c936de2407e6360588930f851d4451d1b318316602b340ddf51304f53785a1b99080a31aa0385e23a63dd38b922cf2e99b23a888bc2bd64d83d3ce72be38aff01904e07) (d 100 (jU 7379484 0x9740ecdc4ab48c49e23a9084493a09df14702601300790f29f2611bbe4) (d 10 (d 101 (d 102 (uVt 0x6f1c53bb47550955a3641fe085e2476800f232ee5d7c8c24b) (d 103 Jh (d 104 (uKF 0xdc1bfac43c64bd141a497b89f501073c4bb698c79c9b19fcf20f0e3c83be39325e9e2a3025d320f1e0f4638) (d 105 (uDg 0x63469a629061402042673262404820) (d 106 (uI7 0x708a0b74337b915196e821725bcf18cd0e2d389b04046333f32190d66ccb78ed279b7) (d 107 (jU 5347869 0x1b8e146f2bee3c9bbd38f4725786247983f22b95d12c993a72e0d0a3e4) (d 108 (jU 10557980 0x5ff8f9ec375deb9c42787ae4fb93d741385fe9f383d70f5a1eac41b5fe4f9840f9a5fe8315ebc3eecf5c5ff1c4) (d 109 (d 7 (s 7 8 3 0x81e387) (d 110 (d 111 (uFS 0x17bcd39f2d225a2f439224d29160349f9648ea59fa123d0) (d 112 (uC6 0x587f0bff2f450973fa49fa27c9919c649daf1e959c923246011e04cfd313e7db813) (d 113 Ji (d 114 (uB 0x42118dc) (d 115 Jj (d 116 Jk (d 117 Jl (d 118 (uQX 0xe1feb6766cfd9446bf93f3e5c9a4f55178e94ba6424d4d9b4a13d80467c13f46e4d51c13) (d 119 (s 4 8 28 0x60808f36d12824212114503062601132131025613132605b2810436d) (d 120 (uB 0x405b899) (d 121 (jU 7346844 0x2f2fe0fa165ccd9e8c99e4094f1480c5aa4e8d94e90a2eaed4a90d40c0658c93e0169dbc64) (d 122 (uH2 0xfb1b1fbbf73c66a34fca94fa699c9a1c807f3c9c9ce93269f73848739e8729020f10d26929f8e76e213) (d 123 (d 124 (d 125 (d 126 (d 127 (uG 0x100411cca6b3) (d 128 Jm (d 129 Jn (d 130 Jo (d 131 (d 132 Jp (d 133 Jq (bKC 0x10c43910449142006f0cc020cf45a0f7734756747a79c2f5f4f3748e70a38a241712073fc14651ac08e5c3cdd3d1dd311dd0188687c4e11d18469007826c070bd1c47920489244992a942549625c9ee09eeb9eb47cb748be25f26b53b9c49dc9eb24ed3d813b475c93b4625c8da4181626a9aa77472772e14335322d08e982649a26c9c2749e2453e5014246a88a3290a5298a72a0400ed1980419ea92a8ab225585695c5790ab02c4b2205665a1dfefcef8ca239df33ab628f29abbf214349e53ee64f5d732372313b0b9f558ab55214cd49bea5028e6c605511c7edd642af36a1391c322425114569a1048908243564c4c96145f8a3d401b59bc1406c704711cfa3c1f975ca57bba92791d44511215d36028424555cba4d4b885f4470335cde0a236382208e79741e37bbae657bbb72791e9189212bb10a451aae5d8b884bf11c0386d2e6f0509b1c110473a97c70ebb92bf88e48af223c48f25e90127e187e4d5b267d12004c2711da111c2030cd8e88e239c45c3f59cf11e319fb6879b49177f4fcdf12ca3e6127787c9917c9c215211ec7b28423e62045b893f11df4844789020c6c806211d98c499b9e7b57b6473c8fa63d95a2dc24594b39dc2d96d4c4dc47521bc1446c684111d640cbc193374257ea0432cc5848d2328a86e9a4020879d35b4c4fa042e71a645c93d402a05540542c869a691d7337aa102806c6c6811dc3152d1e9b23cde9f58cb1a9e5b93903564e69b2c9d3863264c94c9a191f0a6f3c83ca9b2b9391d93379e502806c605e11fc1f2f5ca57bbb92791d44511219d76028424559cba5d53898f888e06739bc1446c744411cda6932985c2fdbe684d2ab528d02091d349b1080a12083fa38715074a0a69288e9288e901466c7c4611e0027cc72cc0a31cba592a9f0c031e7fbf0e8fe4c2a3526418c0a53f568485f8c04ba5d0d012c30a064413b05028261190e4c8320525b9449a4922cee277e7f948e5d6cf3a47392f3327724ee41002c49dcf29ce988993b89d39d34e24e04f1b3a33aaf21e66f2679d09d37bca0c8579047b005abc8262888248424280524c40b25a1014e391a8c45a5f))) (uK 0x807c44585650)))))) JAI) JAJ) (d 125 (d 126 (d 127 (uAR 0x80c80318b3) (d 128 Jm (d 129 Jn (bKC 0x41106807c44585650030d74210a4310e44112450801bc3300833d18469007826c070bd1c47920489244992a9425497083cab67c323cdf68a5d4ad710255c618ab6026acb68ab2986a9b02c048a02932895c8ead0091ca20a07ba60992689b2709d278914f9405091aa228ca429ca81003b46601067aa4aa2ac895615a5715e42ac0b12c8815996877fc7ca239df33ab628f29abbf214349e53ee64f5d732372313b0b9f558ab55214cd4b1df53a940a39b18154477edd60e02af36a1391c322425114569a1048908243564c4c96145f891d006d66f0501b1c120473ea20f163d732bdfd493c8f48c6915d36042c8d572d9352e22fc4700ed7378284d8e084239e4783efeb94af77524f23a88a2242ba6c050848aab9749a9710be88e066b9bc1446c704411cea29e0470f03abfb0895f23c3a04e4a11388846e4a72805899e12371a0442b33b199cad82789018eda104463a2b88e71161f59ce23c467eb439b122dfa7cde2528f302770f4791c84901e8303a5008f370456a4f88ef4808f740729b20168479ea4f4dc26776af5a91d148e150e40090e7764864fb5821c21a10b8455a81c05ad2a03824154391c866f2a40901b1a178473e0fcbd79caf77b993e47d31c541667aee14481d6797605876a78166433311d01ee791e40611b1f13c47369a4ca613c2fedf5a19b2b5b4b1b03054766c9b894513040fec740434ac1d960b344b11d52c47640621b1f138478009f31cb3028c72e964aaf83f3d7f7c4b8fd31552cc6590c414653dbd2388141de51269248ac7f18ffcf92568e937b3fae5f305d9bde4b0f20080922587924ade3e6370dee27af8b0c8890decda6263dbd71f5c6f72bdc3050305de0a67dec2c337e0a83e1ce41dc6f3fe8d4a71a446b3691be09b3071de3cbf604970519b140c44728f3b957a3ad3cbaf4e79293ca30c98e263fe2894570a4b0e6d391da723b40f4df1c8d5422d14894425f)))) JAI) JAJ)) (bKC 0xfc4c9fc83083819d53a962801c7fa10b42c4fad8663638f78edc7ac9ac5ad4e2d1cb869c68d6ab286cc99ba35cb05012980f04756aa54a0d)))))))))))))) (uE 0x80437c6447))) (uFC 0x9e49f9d7e7e8f0f210e8c3ce450f4b23e687243487503bbbfb7c927d587cc9a1e7d89e52730))))))))) JAP) (bKC 0xcc338de388e6328c74b715313915b03108b4b71072b716715b6d932d45b2163e8ef65b64860d296dd19ccb536458c18d461029006705c11e24862424df14204d48990a444ccd188c6bd450669108c9d7566bca214446bd0933aa44e4d36686bd2714e625028e06786011c7879e5153f975f25b54c720a13a298e534498d3c3aec35bf11289614e28879df4b7c96fd2d3894d704c789a34e24c7adc2dd4b506847c6ee64fe1da7cbd917aa4f90508d149f2d2249f7503cdb74571c12796e1ff9b7990b80d907aa4fc69124f249f3cc89c49cc5d06545f1befe54f5d7c96d498e414274498e5340c6fbb0cb7e11364f0e4dde8c6e110d9df45be45bf4b4e2535c098f1348dde04c7adc2dd4b5031068787311c44cc5bbdfa33ce149dabd910597646c22a73c4eb9f012d0953982dd9379f93ad134c9d693a0c547eca5844b765d884eb44f1279a7506b43d720d)))) (bKC 0xcc338de370c6129fd489c38a96c4195b1662b5b61942342b40c0973e8dec6d8cf6d1989815a9b1bc24e68604d11ce2398e83a8f03e9826c1f865028787fd5a7f4effffd501e3c49c9f22b62f105b958bc5dfe2b176a2492887858b89ae4962e422e12d3ad124688634432a2491f20eeb4968d0b1795a7d562e0b4f0787f54491f9187c8d4f9081ed34444e88eb58e174cfc3ff3ad9947c7273226b52f3b082a532e5d3a9d8b8b6fa1eb80711c5f7060921e120473f90639168277e1f86361f892d455b3a43b2cef1080498d8473a3dd1fe9c0f3ad3a66c01d88c0e9de1856d840a42316154477f871ecf926f7364891f48e71471d98d194691cd620e076711a4ad8e8fd46078ca11f40611b1e1344719e6cfd9ced3ea633a47b71072b716715b6d935b12d25b2163b4ef65b648604c45296dc8eb62ce5b2471841595f4210c3281431d94c4e48c422d2dc41cadc59c56db64d6c4b496c858fa3bd96d921834a5b746735b4d916306351840a4019b164475aa1cb41c8b1ccc68178629061402042673260424820080a756a85d2c1bb5eed964708f903cb091a7c69720216b5025f7e03e04e9bc3555ce454a604fc3ba9f24cf247fc422fc6117c4909ccd76f88a4f918420632cd7c6bb3fe909be86bb7894a7a97b43ce9bd4caf6e20e56e2ce2b6db26b625a4b642c7d1decb6c90c0988a52dba339ada6c91c6104d51c4728fedf38d3238bbc4196f18e2dc48a7736e2249b91621016bbeeddc8a01c018211778a366e9dc8e510544fc2a2e2f4ef32ad2313cb99882741fda1720991f2615a91c816a6e0a1f98554e56911a688fa467c214247e8ef1ea0d2d23a660d4206297ee73be911a689b48df0840b3071de3cff48e99832b854938bcbfc3af9954fd0993f311f8a6074584ca781f2127f29c14cc2473f911f23f247a0384d4e89423af40bfab9e0ba7d22545ad0498623007faa74350e0a335221588e37)))))) (d 94 (uAB 0x812355584266213d) (d 93 (uEx 0x9c6537938ea784e69391579929a03ea75e5c259a5fa36dc93) (d 100 JAT (d 102 JAQ (d 103 JAU (d 111 (uER 0x13df77598f7268e528e93706d2550aaa400f54f6ac0932a5d1bea21b893) (d 10 (d 101 (d 110 (d 113 Ji (d 115 Jj (d 116 Jk (d 117 Jl (d 126 (d 44 (uVi 0x5f1dcd067847fcd1565246450ad1c906184e551a7270b4f94719142945054b4) (d 127 JAL (d 131 (d 114 (d 181 (jU 5315354 0x1b1efc9f72921a5e8f37b5d1e705ca4b92d2ea1bd1c10104bc8eb9bc4) (d 133 (s 6 9 16 0x57a4918868d30a20c14010104c7281059840) (d 134 (jU 4266772 0x10137595d6917bd30842c52c81bc1c0415e47c97) (d 135 Js (d 180 JAV (d 124 (jU 5315356 0xfefcf77ae4b482f2f4793de3960b94d648e5122ba6704c00988791f1bc4) (d 137 (d 138 (uEm 0x2008057021490) (d 182 (jU 4264723 0x6bb5d1bcad72570209ac827954400fd65eb238c43) (jU 7508763 0x395fab2aae1db83d1c4f5e4b5dc3fa56a21c547b642ba02588a2b476211cadddb84c27a4b))) (d 182 (jU 10724122 0x33acf9a5bfbb1818eed11310a2226464110c89cb082f04b0a204c8118e6c9a27160160244f844e22089b8a27d) (d 183 (jU 5317527 0x2e0fc3f2f33164fcb42c6261c25869840e016c2f2418089400) (d 184 (uQD 0x370dd1fc47d22359b48df0840b3071de3c3fd07ec1097) (d 141 (d 142 Jv (d 143 (uLh 0x8046da6d322304d04a3108cc0c6122290061311009020) (d 185 (jU 4266769 0x1f4fbd3d6595d6915a5a3c12644013d14c7897) (d 147 (d 186 JAW (d 187 (d 152 (jU 7512855 0x6787d852c83e6c2994eac1011818996c96250a2228f04d6c4a12896f11ef215bd) (jU 10720031 0x41f33a1ddbcbef1994f3f2fead2052d2642683c3ffa53e16258df0fc9b0ffe4a788c14fbfa1647be0b2ae7fa2e0b84c583c58)) (d 156 (s 8 11 4 0x43d21482910) (d 157 JAX (d 123 (d 188 (jU 10722073 0x9a7bb3ffbe4b334cadce9e41025b3d3dba78b01c49be4b5ce7274e33890349857be2b02f8afd3f67174e97) (d 189 (uZB 0x1e0b1f9fc74afd9fba1e934d240d191e96015c71cb046fc5fc6f) (d 190 (jU 11803551 0x413856f11d37e77213d9a8827579c828738c19a08cda888a138412ff1412a024d0617a426484c889088104c20990624df9048442b904c) (d 158 (d 7 (s 8 9 3 0x47f2d07) (d 162 (uPk 0x26f7bf8ce8713c60281b11c4330) (d 191 (jU 4236050 0xf73e32bf93f3a7f24314b5441c159ec1947) (d 168 (d 192 (jU 12886812 0x9a5ff3eb3cce8f1b1e6646fd16fc43e22df9dbccae32f382de11e8ade24c0f55e6ae317985e625719098826216fe2de22f18ab8e04c4) (d 193 (d 194 (jU 6431641 0x2783bcbf07d7e79afa296f979245635e6fc24d204129bc3e52028c8cbe6d444) (d 171 (d 172 (jU 3154834 0x30317cb5aa4469b2248d8210448591ff6112f) (d 195 (jU 8561559 0x305bd9f37fa6a5267c400418e7cd9e8e031426367899c99e593ccd303979f867899ca6d) (d 196 (jU 7480089 0xdf08739d3f0f74593f4fa73384dc444de366f09b93880966b037db789a09c3436d) (d 197 (uaC 0x1b86fdef3468b406e47e25e4e12f9b0e85c161231f210bca6130e8b40c466782dac4) (d 176 (uQw 0x675399fde527e8657b79001ccdbdadce4d5b16e4be96eaa4c030ed8af75b791d6e8a830188fb0) (d 178 (d 179 (jU 3154835 0x10133c36aa4469b4408c821048858357a112f) (d 198 (jU 6398872 0x2e4befcdf663e345405d17970af92e343c05c49a84b0b0d150222697d44) (d 199 (jU 2108302 0x81a7f5899d1302801862204600) (d 200 (jU 7445405 0x1dc1381323fa0f619c5c8f2f5c47df125c05dbf8e9c9906170c0fdf204d47cb6e443bb0) (d 201 JAY (d 202 (d 203 (jU 6364057 0x307e07eaedca4868bd0f2bd97a5ca45c8b45d465c4f4901045e23971bc4) (d 204 (d 205 (jU 8528791 0x5d8104345bd9f07c564fed521040cd0a2ba660e0232651227994598e679d0945482cc0) (d 206 (jU 5348245 0x2e2fcfdb3e69505e5eb85f5cd1e65004f62c69504886fa4) (d 207 (jU 4201367 0x2177f920c65a336d62852494aa51bc9115050ad88ea4790) (d 208 (d 209 (jU 3183502 0x385de19c870262409c668318837) (bKC 0xd24006a96ac2130d381eefb4cd4354d635cd8364da36c400df236043eedc374de37ce0384e21001ca5ab3ad381ac7b8ce4394e639ce810054ba0e204ca489022f7ba4ea61a2bce53d2f479bdaf170b92d2e4b4ba81bcb2b82c072de11d70bf88680288e0d08423bad0031a81c569220e07bceec3b4ee3bcf04007996ac2130d381eefbc4f23ccf440603ce16635e8982148a109060493111f02a0a018120985c23bd4f63dcf83e4fa3ecfc3f4fe3856ff5592c27f3064018520483223bfd00386e17e67d98f8d1501745e5c2be4b8d0f017126a12c2c34540889a5f51018690604011d0131e1b552234da204641082442c1abd084bc0c0904c2c11c40c4fd626744c0a006188811800080b0382211f70df2be68d1681ba2f270af9b0e85c161463e421794c261d168188c45efe0b6b10188906c4911c70d0dfa74e2411128103011488118000c2b0402611cbe0be27f9c7db8b62723fe251db331c0e798900420c6a9c2c09e6cee9375801888e5c4511c51a98f3c2b7ae37b5e2e1734973497481be8ae28034b78475c1f90281014670644111f20cd31db99326e5207900054cc0f681e7603fa69920739c903a9a43015e98f60a68cd60784740e25c28e70605811c4020ff3233e944f050c001094e400ab40c2b03c2711c8f8bfc0f3783c2233a7324057ce90103f932b1912687f3903248223245a426173a9c29ca8f88f86529bc3241115d1f02406e706611f81607ef37cc088a006a28d081c7210614090000c2b04c2d11c42c9f920c65a336d62852494aa50de488a8202cad847511e4010070603911cdc37e2fcd1a2d01b91f8979384be6c3a1705848c7c842f2984c3a2d031199e0b6b101c8906c4b11f07a6eb5778aeb48adeb2421641a2fde23c25c1046e402c11ca03dfbc6c4d7a226503a162c918f22b40c08e3c2711c858ef2418cb466dac50a492954a1bc9115050ad847511e40100705c3711cc0fc378682890624259212e60a141060870a040a240106009a10144906c3b11f4dc1a6db7cdd07ef6f2e46a1da9b840402e974c1268d1805db25cb319874c20c884c45db1b906e425dbc69b14da57fc576f42d28e686b11ec2fc1776ae54942d2faf5b4b05e547ca5ab2404f717151b05024245e2dc9018870684411d8019e1ff914a219c2001a5d0099f191cc69b533420ab0342f11e0065a0342901486084481475d03c7ecdc2110a810300948811800080ae3c2311c6e1bff7cd1a2d01b91f8979384be6c3a1705848c7c842f2984c3a2d031199e0b6b104471c603f0b57dea5890563c5848102c203577a248104ae402c11cd81bebc11f2c90967120437c2082842409e72cb884bc1448e4c3311e0767d626744c0a006188811800080ae382111c6e1bfe3cd1a2d01b91f8979384be6c3a1705848c7c842f2984c3a2d031199e0b6b104471d705a8f5cef0cda592589021a34308481072d66fc1048e482f11c67833e9e513f4315ede4007336f6b739356c5b92fa5baa9300c3b615eeb6f267cb7454180c23ec020a6e685611c6e1bfd7cd1a2d01b91f8979384be6c3a1705848c7c842f2984c3a2d031199e0b6b104471d4124fb3bc36aa455220464c8a212041ad467c0c08e482c11f3819f2f944fe8756f1000e636f35b8e46ad45b897c96e551300616daae5b7c2dc8a418068d8020a8e645311f06f1e7248834bd71bdaf170b9a4b9a4ba41be8ae28034b788eb8de101466e643f11dbab032059d7d728e4b4208ad1ac6dc6b0564f2cf736e22d36a161361dda10647282008ed8cb1db2bf88fa4468b652a37c2102cc1c778f0ff423a12e0a337281b88e81c1f66e108854081804a4408c00040571e1188e607f03f57b71448322f21e2bccba971445c459172865e512008117c17d080c247322188e5f)) (jU 3154833 0x406e79c2ccd7a260881a02e84892463c0ad))))) (jU 5315482 0xc36cf394f4bd1e6f6bc5c2e4b4b92d2ea0de595c160396f11d717f10d0))) (uEm 0x201330b5675a7))))))) JAd)))))) JAe)) (jU 11838231 0xd610b517fadacf2b1cf66851637f34d0840c2d08da0a680b081680a543541ad47800d2c4d0a1a0740304039))) (jU 7510804 0x29d6edf675357dc7fb8c48a3116f1fa0d7c20442b311b5db8dcbf582097))))) (jU 10722076 0x19cffce8b9939d9fd7e903c810276607932281e0303b25f9207240d2075006f7e20c1f81939ab03c8e81cbf9c4c9b30))))) JAc))))) (uZK 0x3f2fbe0f49fa3fdeea5147c9f34189e881a0ac117cc5748511022380))))) (jU 4268820 0x7d5ef6bd69fad3f48b190aa10380b609ab0418481400)))))))))))) JAc) JAc))) (d 257 (d 44 (jU 5317661 0x1b17ef87fc63d0044c9870a44c909608b0a29300042241304003468445d04) JAa) JAb)))))) (uNt 0x3e2ffe71eba67c93d4e4cb23972dc666f92cca3f267a69ce7f1a7)) JAP) (uDe 0x14131081898240e0d88c0609898262610f4c2c03004c6b88639048614)))))))))) (bKC 0x1785d1906619c6f1c46e3d4ca0519fc67e3302ff13790a0e453799a24ded60ee64dccd226e931cc77ddbb91939aa9be4d326f3b8e70cea65028e06705c11d6a731d075404761e07d37f7eea3c6f2f03446ec528d9369c9c7e95dc46d2e91b9d13dd374fd2d38df9bc27098dc9c50f46e5849c94d0b0239f9f82f1c17c3c0f0fe771983ea88a222d29d3b008941a0aa72749d582d3a688238182349c23e80c238422908e6c1c8b414799d6f83faaa2637af72dad1e40069147dc715a69ec8e31ca3a9608813d476b4049ad447cdb68e1bd6a049cdcd0b823be677b6eb2fcda90f4322425114669a105890c203664c4c86144707228e42d006e6238e0280dd009c23d8ef433dce115f53470d49268884bd051820180e090542393e1ccfb0c8d572d90916ce46ccb746316200d8967d16b7381c12dd9cb7327645bb788913a02dc4c80e17d8e2ba709fc3fa6654622f768822da33c5b09346cd4d06c3309b18a1120cfb6cca614c49ca283238a9b411db236611e2a049ce0f8d0238b0ed78bc5f98f8567a2f8ba7c325c6b959c81c8ace498e13d446b0265f21383013f6a8cf64f32a2316a32fc867e98d64990615ed479100c49c1a1c0470a8441a095eb2572c5360d28081423fcbf5630aea2e10ddad9a86f51fe6811198ff243651fd10da33514d1fca3fa47f0af551cd96c817f421b63fc23a3fca47ce4f9d96cc0b19c1d1d0472d8fa37fedc7eadf3f94bf74fad2ec82cef2ebd19bb35d8dcc1a2cd11225fa3f37c13062129d11c473296bf83e5c5f9dc644727c8f43d288a212369d3b008941a089969c9d27565a6890fa0669c23e80c238422808e53e8be728e3c0a3f5bc4196f18e2dc48a32edb8dd26e6484405aed97c8c9f01c018491378a366e8cb8477c8127383a2f08e2c3b5b45e581e1e94451112b2042110474b812304e5411c0c70413d30010470703c11e755d4c33d3fc59fab71072b716715b2673d935b12d25b2163e8ef65b648604c45296dd1d6d3651c6105287e96f3c11ec928fadc412dc6316ca33a4db1349b218f66e96a48e0241316177476d29473904885c023d)) (d 94 Jg (d 93 (bKC 0x1940a33f8cf826f0bf94de93790a0e453799a24dd4d2ac1dcc9b99a44dd26398efbb77232735537c726f3b8e70cea649988bb27ad4fa37ef974fa2cdc5e8dc2f01a46d22a8d88ab4c2727d5762350bc8d8749cba9753ead31be6cc29858da346cb090129c174472e192162087ee75cd5bc3f7972570204d6409e551001fac5eb11c2582089c986423b63fb6c78bce0a22b1f4127208472e1e712e062924a6488288dcc06a239c8b423229e19f83d8e727e198d1908f0cf900214d4c8c9c333fa02925d866886490c857492d24960c603193318c86794e63098c886acdcb8d623c0903410fd605d27be96485640222c22614504000ff5dae20c10f04124130c847aed134910e02a474b82144049221703a3f7c96c2d7fcd811c387a390a08888123764ec0110810888e1d8f0f1599c49d400cecde2046f957e398ea92d633a33f460c882306738e01328a7d1d0c0238b01282181e1da9f23847129f6730659b60453ede2cc5e1b) (d 100 JAT (d 102 JAQ (d 103 JAU (d 111 JAR (d 44 (uIS 0x168f1e12899f0e0c8491c192bb3c057532431e008c14b367b1b6a43fb2cd0d4e0e15d92d13c020808e57cb2871) (d 125 (d 113 Ji (d 110 (d 101 (d 115 Jj (d 116 Jk (d 117 (uFz 0xbc2eefb6572d225a7c6788450cbb8ea72dc97) (d 108 (uBD 0x4fc399fb1646d5cb721916e731b596f4638b52d258fa36b79c4010c496f40180a5bccced45bd1c04) (d 126 (d 127 JAL (d 131 (bKC 0x3920a87a0305681fc49efa592159e24282241058807fab7c412f04124110bc475a20a4396c5c11a3eaf7b5ebcccb41c91632154207016c1356083011290ae7f4711e5c9265df137c1e33c1d0799d23e469214e882246766a7a35c4ed55d2282981a6bf4520fd07f2189bcba24651193e8091a2464f0a39b1d1a0475d1764e20c5f950b15ef97ddafb19e7e8f1d75a4e5444ecdd9b1f022443250b5707071b2b5765f897cbc4f0621b1e1384760a0b15be5bd9d0be2cc8a42204c92dc20e2b75690d6c40642f1f633d21110f48e449191ad88c83a4045122a42908e645d11d84559d2ac311072c0b2395668419411ec8483b04082910045ef84992690ddb7a7d9f88fa4469a48308c7cb1a2830809fc79c18bf50a4e1425c1c66e583e11daa6b1ae87a02f9cf5e665a0e4d09ea991c2071c26ac1060225208248281708edd3009ac5e86c1635d2a2420a2891a21bb045a04408b091042c39b27d811608b0bb04189894220a043d8d0a423991684786859bf520f7e0fb0cf3f478ebad274a966ecd8f8112219285ab83838d95abb2fc4be5e13c1886e744e11e1c39c7520f7e0fb0cf2f3b8eb7d230fecda9b1b11172112250b5507051b2b5765f041ff9784f0621b9d14447f77f7c175bcbccc5a0d4f0d0a44919c2071c10f830112905123950d4476cb347bbebcfecb15d6a962b38b4013e32be081371c1308f0a478bfa1a409544901eefc2cc9430bbdf78ccc7ce83d6b19d3fda513a891004bbbba2652ba8d2ba1748308c05c75c939d707e9d1772cd2e8dd2ba35c2794f09e127373e3508e785d6eb9decb15d6a962b38b4013e32be081371e1408ef933a0667f5fca198e06c75456306884306e73809904ca7e3a3011cb0250860ac70794fa388e453e3318359837810b5a53e370b3939c1a84737a9f79bf87fe3488d66d237c2102cc1c778f17ec10970b597b0d80192bc33696497240868d0c2160e5b4619f04123930b84767fadd37bdf16c6796f9952594ec4148ecc7466d104cb115d11d0cf22914d0cbed04a9634121fcb21db6788e9251282425b496c4f0a41b9e1c0476f85e9ef770fe8e548454b588fc084f091ad00323ae2e2fc8c10970721b940f4473d7f7f3ebcccb41c91632154207016c1356083011290ae7ff0dc7af1ec90722c709e89d67080628e10f83011290aa7f60a77dc2cc978744c00841084892463d0ad03023910a847f8def99ebcccb41c91632154207016c13560830112904123950c8474e853d1dbb7fc47d2234d12948cf96345061068ef1e1feb61425c329bdaa87a4290522005b4ec9260378bef97e3ff1a446b3691be1081660e3bc797ec112e164ee373f0f9f2f97998b41c90b190aa103805b04d706022520a2462a1a08ed9689be9f4f4f71fd1ca908a96b11f8109e1235a006475c5cbf23044b8390d8a07823bc1fbf5e665a0e48b190aa10380b609ab04180894820914a860238f4a65bd0fc47d2234d12948cf96345061068ef1e1feb61425c309bc7ddf753d799968352ac61a148a210380b607fac20c044a41048c583611cdfefdd0fe1ff8d22359b48df0840b3071de3c5fb0425c2d65cfe87af61efc87db13b3f412af272b8541e2b3b85c462203984e4372786d2a2914a41888e684a11d9a5f) (d 271 (jU 5350426 0x1f8bf63e20f7eb8887848792810089f0a4e12044222620ab7e18530212d) JAk))) (d 271 JAj JAk)))))) (d 10 JAP (d 271 JAj (jU 10755098 0xecf53edc19efd1d990506f17665351d9aa7290e7b06414b4d25db71b752d38947754d3ec6b70b752d25b1)))) JAf)) JAS))))))))) h (by decide +kernel)
private theorem uCq7 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow utA.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 true)) : False :=
 Gap74.udp Jd h (by decide +kernel)
private theorem uCq8 {c:Context} (h:known c (follow (follow utA.get 60 true) 63 true)) : False :=
 Gap74.udp (d 84 Jf (d 78 (d 61 Je (d 86 (uJe 0x5f548952381645cd22e92b247197662d6817b7) (d 271 (jU 11801625 0x5d3dc6beedd389ce8387649ce5f02794374e5d3aba75d3c5d20b96483f289505562ac905d41705d39c1b5d33581bab1) (d 272 (d 273 (jU 3183628 0x71ee775c2310372077a9104f) (d 88 (uA 0xbb4c4f) (d 14 (jU 3187722 0x7c7f863710415fb2612e) (d 274 (d 96 (jU 6398996 0x17ec7efe5111509712e802cb465c11583851a34b0b2bb8ee) (d 275 (jU 12917786 0x27df75c3f119c93ee401066493ee01909f467d49981f333948cb139467d036192f03f7cd10b042c2171c8c7230bbc1bd2f077) JAl)) (jU 15047709 0x131bc4c6f2e4d6dcaff942fe931b907e0f4c0178a63710bd0e495d5165e0e4c59fa948da9915826365f0b15ffccbc13fe78fcf2392a4c6c0e402636caff877))))) (jU 11834397 0x93f27fee369f927d04846949f48203e4e13fe2929ff595dd0af5893962249a818332992981f4ff127c0f4889389f893a2f837299))))) (d 275 (jU 6427671 0x5fbfd7ce97b66c0798b0e03cd193360c1db830c902093c787073) (d 94 Jg (d 61 (s 4 14 20 0xa12bfa10101462fea15612f8a341468a34246888d2499cbe22f84591166bfa70334591) (d 272 (d 14 (uDc 0x8a62226740344122421f4f682e) JAl) (jU 4232210 0xfb1de13bc5d27207d614135a796481fac3fa984b))))))) h (by decide +kernel)
theorem uCne {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39:ℤ}
 (r0:bZBg x28 x10)
 (r1:bZAz x28 x10)
 (r2:0≤x29)
 (r3:bZIh x29 x28 x35)
 (r4:bZAg x29 x28 x35)
 (r5:bZAt x30 x10)
 (r6:bZF8 x30 x35 x28)
 (r7:bZCW x30 x10 x35 x28)
 (r8:0≤x31)
 (r9:bZGJ x31 x35 x10 x8)
 (r10:bZx x31 x35 x10 x8)
 (r11:bZBg x31 x21)
 (r12:bZAz x31 x21)
 (r13:bZDS x23 x32)
 (r14:bZDW x23 x32)
 (r15:bZAf x8 x11)
 (r16:bZAy x23 x38 x12)
 (r17:bZDj x5 x13)
 (r18:bZDj x4 x14)
 (r19:bZDj x7 x15)
 (r20:bZGk x2 x3 x16)
 (r21:bZGk x23 x38 x17)
 (r22:bZOE x23 x38 x17)
 (r23:bZAf x14 x18)
 (r24:bZDj x13 x19)
 (r25:bZAf x13 x19)
 (r26:bZDj x15 x20)
 (r27:bZAf x15 x20)
 (r28:0≤x8)
 (r29:0≤x25)
 (r30:bZE2 x8 x25 x33 x37)
 (r31:bZCB x8 x25 x33 x37)
 (r32:bZAy x35 x33 x23)
 (r33:bZBM x35 x33 x23)
 (r34:0≤x28)
 (r35:bZAz x28 x35)
 (r36:bZE8 x10 x26)
 (r37:bZAt x27 x29)
 (r38:bZDk x37)
 (r39:0≤x39)
 (r40:bZCa x33 x9 x0)
 (r41:bZEv x33 x9 x0)
 (r42:bZAy x1 x9 x24)
 (r43:bZBM x1 x9 x24)
 (r44:bZBO x35 x28 x10 x8 x2)
 (r45:bZCr x33 x23 x8 x2 x21 x1)
 (r46:0≤x23)
 (r47:bZBf x37 x32)
 (r48:bZAt x37 x32)
 (r49:0≤x34)
 (r50:0≤x3+x26)
 (r51:bZA2 x23 x38)
 (r52:bZJv x5 x26 x8 x2)
 (r53:bZKA x5 x26 x8 x2)
 (r54:bZCR x6 x33 x23 x27 x8 x2)
 (r55:bZBb x6 x33 x23 x27 x8 x2)
 (r56:bZBn x4 x33 x23 x3 x8 x2)
 (r57:bZB3 x4 x33 x23 x3 x8 x2)
 (r58:bZB9 x7 x33 x23 x38 x8 x2)
 (r59:bZFU x7 x33 x23 x38 x8 x2)
 (r60:bZBs x6 x5)
 (r61:bZA2 x5 x6)
 (r62:bZAE x4 x7 x6)
 (r63:bZAE x6 x4 x7)
 (r64:bZBf x23 x24)
 (r65:bZAt x23 x24)
 (r66:bZBf x37 x0)
 (r67:bZAt x37 x0)
 (r68:bZHQ x27 x34 x33)
 (r69:bZBf x38 x39)
 (r70:bZAt x38 x39)
 (r71:bZBM x23 x38 x12)
 (r72:bZAz x5 x13)
 (r73:bZAz x4 x14)
 (r74:bZAz x7 x15)
 (r75:bZJz x2 x3 x16)
 (r76:bZPh x17 x36)
 (r77:bZIh x14 x18 x22)
 (r78:bZOX x19 x22 x14 x20)
 (r79:0≤10*x26+(-7)*x27+(-1)*x34+2*x8+9*x9+(-7)*x33+4*x11+10*x38+5*x36)
 (r80:0≤3*x26+(-1)*x27+(-3)*x34+(-1)*x8+2*x9+6*x11+6*x38+3*x36)
 (r81:0≤23*x26+(-17)*x27+14*x8+90*x9+(-51)*x33+14*x11+161*x38+10*x36)
 (r82:(0≤-1+x24+(-1)*x39∨0≤4*x24+(-1)*x33+2*x9))
 (r83:0≤-1+(-1)*x26+x27+(-2)*x9+x33+(-2)*x11+(-2)*x38+(-1)*x36+(-1)*x22)
 (r84:bZV x20)
 (r85:bZBC x15 x20)
 (r86:bZV x17)
 (r87:bZBK x13)
 (r88:bZV x11)
 (r89:bZC2 x28 x10)
 (r90:(0≤-2+(-1)*x14+2*x18∨0≤1+x14+(-2)*x18))
 (r91:bZBK x19)
 (r92:bZBC x8 x11)
 (r93:bZAN x12)
 (r94:bZV x9)
 (r95:bZFf x10)
 (r96:bZAN x18)
 (r97:bZIT x27)
 (r98:bZDg x15)
 (r99:bZJn x5)
 (r100:bZAN x20)
 (r101:bZa x21)
 (r102:bZCi x16)
 (r103:bZDA x15)
 (r104:bZIT x5)
 (r105:bZa x8)
 (r106:bZIT x26)
 (r107:bZHO x10)
 (r108:bZC2 x8 x11)
 (r109:bZMs x30)
 (r110:bZLM x2)
 (r111:bZDg x16)
 (r112:bZNq x29)
 (r113:bZGd x7)
 (r114:bZa x11)
 (r115:bZCi x12)
 (r116:bZCi x20)
 (r117:bZAN x17)
 (r118:bZG6 x13)
 (r119:bZL4 x34)
 (r120:bZFb x19)
 (r121:bZQO x5)
 (r122:bZFb x23)
 (r123:bZLJ x23 x38 x17)
 (r124:bZBC x13 x19)
 (r125:bZAN x11)
 (r126:(0≤-6+(-1)*x12+x23∨0≤5+x12+(-1)*x23))
 (r127:bZBK x17)
 (r128:bZJo x13)
 (r129:bZLH x1)
 (r130:bZGD x24)
 (r131:(0≤-8+(-1)*x12+x23∨0≤7+x12+(-1)*x23))
 (r132:bZMt x13)
 (r133:bZMt x35)
 (r134:bZG4 x22)
 (r135:bZFf x12)
 (r136:bZMr x13)
 (r137:bZHt x36)
 (r138:(0≤-13+(-1)*x17+x36∨0≤12+x17+(-1)*x36))
 (r139:(0≤-79+(-1)*x3∨0≤78+x3))
 (r140:bZJn x15)
 (r141:(0≤-10+x20∨0≤9+(-1)*x20))
 (r142:bZFb x12)
 (r143:bZFb x20)
 (r144:(0≤47+(-1)*x13∨0≤-48+x13))
 (r145:bZO4 x7)
 (r146:bZGj x22)
 (r147:(0≤-12+x6+(-1)*x20+x22∨0≤11+(-1)*x6+x20+(-1)*x22))
 (r148:bZP8 x13)
 (r149:(0≤152+(-1)*x27∨0≤-153+x27))
 (r150:bZPk x28)
 (r151:bZP9 x2)
 (r152:bZHO x20)
 (r153:(0≤55+(-1)*x13∨0≤-56+x13))
 (r154:(0≤54+(-1)*x1∨0≤-55+x1))
 (r155:bZOx x23)
 (r156:bZFr x17)
 (r157:bZGj x16)
 (r158:(0≤-62+(-1)*x30∨0≤61+x30))
 (r159:bZQE x13)
 (r160:(0≤188+(-1)*x29∨0≤-189+x29))
 (r161:(0≤-127+(-1)*x3∨0≤126+x3))
 (r162:bZL4 x24)
 (r163:bZP5 x13)
 (r164:bZP5 x35)
 (r165:(0≤98+(-1)*x34∨0≤-99+x34))
 (r166:(0≤132+(-1)*x26∨0≤-133+x26))
 (r167:bZKQ x36)
 (r168:(0≤-24+(-1)*x17+x36∨0≤23+x17+(-1)*x36))
 (r169:bZOy x13)
 (r170:(0≤68+(-1)*x1∨0≤-69+x1))
 (r171:(0≤-35+x1+x2+x7+x8+(-1)*x15+x21+(-1)*x23+(-1)*x33∨0≤34+(-1)*x1+(-1)*x2+(-1)*x7+(-1)*x8+x15+(-1)*x21+x23+x33))
 (r172:bZGs x12)
 (r173:(0≤73+(-1)*x13∨0≤-74+x13))
 (r174:(0≤72+(-1)*x1∨0≤-73+x1))
 (r175:(0≤-37+x1+x2+x7+x8+(-1)*x15+x21+(-1)*x23+(-1)*x33∨0≤36+(-1)*x1+(-1)*x2+(-1)*x7+(-1)*x8+x15+(-1)*x21+x23+x33))
 (r176:(0≤75+(-1)*x13∨0≤-76+x13))
 (r177:(0≤74+(-1)*x1∨0≤-75+x1))
 (r178:(0≤-38+x1+x2+x7+x8+(-1)*x15+x21+(-1)*x23+(-1)*x33∨0≤37+(-1)*x1+(-1)*x2+(-1)*x7+(-1)*x8+x15+(-1)*x21+x23+x33))
 (r179:bZG7 x20)
 (r180:bZNV x19 x22)
 (r181:bZKW x10)
 (r182:bZGd x16)
 (r183:bZG7 x15)
 (r184:bZFp x12)
 (r185:bZGs x16)
 (r186:bZDA x17)
 (r187:bZGd x12)
 (r188:(0≤124+(-1)*x5∨0≤-125+x5))
 (r189:bZQM x34)
 (r190:bZP6 x10)
 (r191:bZG4 x20)
 (r192:(0≤133+(-1)*x28∨0≤-134+x28))
 (r193:(0≤-34+(-1)*x2∨0≤33+x2))
 (r194:bZIT x16)
 (r195:(0≤145+(-1)*x26∨0≤-146+x26))
 (r196:bZGs x20)
 (r197:(0≤74+(-1)*x10∨0≤-75+x10))
 (r198:(0≤78+(-1)*x10∨0≤-79+x10))
 (r199:(0≤78+(-1)*x1∨0≤-79+x1))
 (r200:bZNq x23)
 (r201:bZLI x23 x38 x17)
 (r202:(0≤-10+x17+x38∨0≤9+(-1)*x17+(-1)*x38))
 (r203:bZP4 x10)
 (r204:(0≤-84+(-1)*x30∨0≤83+x30))
 (r205:bZKN x22)
 (r206:bZQA x10)
 (r207:(0≤258+(-1)*x27∨0≤-259+x27))
 (r208:(0≤-174+(-1)*x3∨0≤173+x3))
 (r209:bZNt x24)
 (r210:(0≤-11+x17+x38∨0≤10+(-1)*x17+(-1)*x38))
 (r211:bZQM x10)
 (r212:bZQM x7)
 (r213:bZQO x36)
 (r214:(0≤278+(-1)*x29∨0≤-279+x29))
 (r215:(0≤94+(-1)*x35∨0≤-95+x35))
 (r216:(0≤94+(-1)*x10∨0≤-95+x10))
 (r217:(0≤95+(-1)*x13∨0≤-96+x13))
 (r218:(0≤47+(-1)*x15∨0≤-48+x15))
 (r219:(0≤-24+x20∨0≤23+(-1)*x20))
 (r220:(0≤98+(-1)*x10∨0≤-99+x10))
 (r221:bZO5 x19)
 (r222:bZG8 x20)
 (r223:bZPk x10)
 (r224:bZPk x1)
 (r225:bZP8 x23)
 (r226:(0≤-13+x17+x38∨0≤12+(-1)*x17+(-1)*x38))
 (r227:bZKT x20)
 (r228:(0≤110+(-1)*x10∨0≤-111+x10))
 (r229:(0≤110+(-1)*x7∨0≤-111+x7))
 (r230:(0≤54+(-1)*x22∨0≤-55+x22))
 (r231:(0≤225+(-1)*x26∨0≤-226+x26))
 (r232:(0≤-28+x6+(-1)*x20+x22∨0≤27+(-1)*x6+x20+(-1)*x22))
 (r233:(0≤114+(-1)*x10∨0≤-115+x10))
 (r234:(0≤-114+(-1)*x30∨0≤113+x30))
 (r235:(0≤-58+(-1)*x2∨0≤57+x2))
 (r236:bZLH x20)
 (r237:(0≤118+(-1)*x10∨0≤-119+x10))
 (r238:(0≤354+(-1)*x27∨0≤-355+x27))
 (r239:(0≤59+(-1)*x24∨0≤-60+x24))
 (r240:(0≤-15+x17+x38∨0≤14+(-1)*x17+(-1)*x38))
 (r241:bZKQ x20)
 (r242:(0≤126+(-1)*x10∨0≤-127+x10))
 (r243:(0≤378+(-1)*x29∨0≤-379+x29))
 (r244:(0≤-254+(-1)*x3∨0≤253+x3))
 (r245:(0≤190+(-1)*x34∨0≤-191+x34))
 (r246:(0≤254+(-1)*x28∨0≤-255+x28))
 (r247:(0≤128+(-1)*x35∨0≤-129+x35))
 (r248:(0≤257+(-1)*x5∨0≤-258+x5))
 (r249:(0≤128+(-1)*x10∨0≤-129+x10))
 (r250:bZP6 x36)
 (r251:bZO6 x15)
 (r252:(0≤130+(-1)*x10∨0≤-131+x10))
 (r253:(0≤130+(-1)*x1∨0≤-131+x1))
 (r254:(0≤-66+x1+x2+x7+x8+(-1)*x15+x21+(-1)*x23+(-1)*x33∨0≤65+(-1)*x1+(-1)*x2+(-1)*x7+(-1)*x8+x15+(-1)*x21+x23+x33))
 (r255:bZKW x20)
 (r256:(0≤134+(-1)*x10∨0≤-135+x10))
 (r257:(0≤-2+x0+x2+x8+x9+x10+(-1)*x11+(-1)*x23+(-1)*x33∨0≤1+(-1)*x0+(-1)*x2+(-1)*x8+(-1)*x9+(-1)*x10+x11+x23+x33))
 (r258:bZV x18)
 (r259:bZa x12)
 (r260:bZAN x16)
 (r261:bZEq x20)
 (r262:bZG4 x12)
 (r263:bZOx x16)
 (r264:bZJn x12)
 (r265:bZKW x16)
 (r266:bZH6 x18)
 (r267:bZKN x19)
 (r268:bZL4 x16)
 (r269:bZGj x18)
 (r270:bZLO x16)
 (r271:bZMh x12 x20 x23 x24 x38)
 (r272:bZV x16)
 (r273:bZa x18)
 (r274:bZDy x16)
 (r275:(0≤x9+(-1)*x14+(-1)*x16+x18+(-1)*x33∨0≤-1+(-1)*x9+x14+x16+(-1)*x18+x33))
 : False := by
 have r:present (jYZ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39) utA:=⟨⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r34,r35⟩,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩,⟨⟨⟨r42,r43⟩,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩⟩⟩,⟨⟨⟨⟨r51,r52⟩,⟨r53,r54⟩⟩,⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩⟩,⟨⟨⟨r60,r61⟩,⟨r62,r63⟩⟩,⟨⟨r64,r65⟩,⟨r66,⟨r67,r68⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r69,r70⟩,⟨r71,r72⟩⟩,⟨⟨r73,r74⟩,⟨r75,r76⟩⟩⟩,⟨⟨⟨r77,r78⟩,⟨r79,r80⟩⟩,⟨⟨r81,r82⟩,⟨r83,⟨r84,r85⟩⟩⟩⟩⟩,⟨⟨⟨⟨r86,r87⟩,⟨r88,r89⟩⟩,⟨⟨r90,r91⟩,⟨r92,r93⟩⟩⟩,⟨⟨⟨r94,r95⟩,⟨r96,r97⟩⟩,⟨⟨r98,r99⟩,⟨r100,⟨r101,r102⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r103,r104⟩,⟨r105,r106⟩⟩,⟨⟨r107,r108⟩,⟨r109,r110⟩⟩⟩,⟨⟨⟨r111,r112⟩,⟨r113,r114⟩⟩,⟨⟨r115,r116⟩,⟨r117,⟨r118,r119⟩⟩⟩⟩⟩,⟨⟨⟨⟨r120,r121⟩,⟨r122,r123⟩⟩,⟨⟨r124,r125⟩,⟨r126,⟨r127,r128⟩⟩⟩⟩,⟨⟨⟨r129,r130⟩,⟨r131,r132⟩⟩,⟨⟨r133,r134⟩,⟨r135,⟨r136,r137⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨r138,r139⟩,⟨r140,r141⟩⟩,⟨⟨r142,r143⟩,⟨r144,r145⟩⟩⟩,⟨⟨⟨r146,r147⟩,⟨r148,r149⟩⟩,⟨⟨r150,r151⟩,⟨r152,⟨r153,r154⟩⟩⟩⟩⟩,⟨⟨⟨⟨r155,r156⟩,⟨r157,r158⟩⟩,⟨⟨r159,r160⟩,⟨r161,r162⟩⟩⟩,⟨⟨⟨r163,r164⟩,⟨r165,r166⟩⟩,⟨⟨r167,r168⟩,⟨r169,⟨r170,r171⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r172,r173⟩,⟨r174,r175⟩⟩,⟨⟨r176,r177⟩,⟨r178,r179⟩⟩⟩,⟨⟨⟨r180,r181⟩,⟨r182,r183⟩⟩,⟨⟨r184,r185⟩,⟨r186,⟨r187,r188⟩⟩⟩⟩⟩,⟨⟨⟨⟨r189,r190⟩,⟨r191,r192⟩⟩,⟨⟨r193,r194⟩,⟨r195,⟨r196,r197⟩⟩⟩⟩,⟨⟨⟨r198,r199⟩,⟨r200,r201⟩⟩,⟨⟨r202,r203⟩,⟨r204,⟨r205,r206⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r207,r208⟩,⟨r209,r210⟩⟩,⟨⟨r211,r212⟩,⟨r213,r214⟩⟩⟩,⟨⟨⟨r215,r216⟩,⟨r217,r218⟩⟩,⟨⟨r219,r220⟩,⟨r221,⟨r222,r223⟩⟩⟩⟩⟩,⟨⟨⟨⟨r224,r225⟩,⟨r226,r227⟩⟩,⟨⟨r228,r229⟩,⟨r230,r231⟩⟩⟩,⟨⟨⟨r232,r233⟩,⟨r234,r235⟩⟩,⟨⟨r236,r237⟩,⟨r238,⟨r239,r240⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r241,r242⟩,⟨r243,r244⟩⟩,⟨⟨r245,r246⟩,⟨r247,r248⟩⟩⟩,⟨⟨⟨r249,r250⟩,⟨r251,r252⟩⟩,⟨⟨r253,r254⟩,⟨r255,⟨r256,r257⟩⟩⟩⟩⟩,⟨⟨⟨⟨r258,r259⟩,⟨r260,r261⟩⟩,⟨⟨r262,r263⟩,⟨r264,⟨r265,r266⟩⟩⟩⟩,⟨⟨⟨r267,r268⟩,⟨r269,r270⟩⟩,⟨⟨r271,r272⟩,⟨r273,⟨r274,r275⟩⟩⟩⟩⟩⟩⟩⟩⟩
 exact (bk 60 uCq2 (bk 63 (bk 84 uCq9 (bk 62 uCrA (bk 78 uCrB (bk 61 uCrC (bk 51 uCrD (bk 4 uCrE (bk 13 uCrF (bk 14 (bk 85 uCrG (bk 86 uCq3 (bk 87 uCq4 (bk 88 uCq5 uCq6)))) uCq7)))))))) uCq8)) (load r)
private def bKD:=tree85 d (fun i=>[JAm,JAn,JAo,JAp,JAq,JAr,JAs,JAt,JAu,JAv].getD i JAm) (fun i=>[(uL),(uXG),(s 3 13 30),(uOu),(uZm),(uC0),(uC6),(s 3 9 30),((fun t=>jU (t%268435456) (t >>> 28))),(uRl),(uCk),(uIi),(uPB),(uCZ),(uNw),(uCz),(uAR),(s 4 11 27),(uHM),(uBq),(uAt),(uVF),(uEk),(uGn),(uVD),(uPs),(uKD),(uBc),(uMM),(uSq),(uDg),(uJA),(uTe),(uLh),(uAY),(uM6),(uak),(uGP),(uZh),(uZC),(uQK),(uB),(uAO),(uK),(uAZ),(uRH),(uIc),(uLB),(uJn),(uE7),(uC1),(uS9),(uaa),(uBl),(uBT),(uUw),(uSS),(uTN),(uCl),(uG6),(uV8),(uGF),(uA7),(uJm),(s 5 10 15),(uGZ),(uEm),(uQa),(uBx),(uJT),(uMq),(uGE),(uGN),(uAz),(uVc),(uVC),(uGz),(uMP),(uDe),(uJ2),(uPj),(uAk),(uFl),(uGy),(s 3 9 33),(uDd),(uOC),(s 3 9 28),(uBi)].getD i (uL)) (uL) 8 4 7
theorem uCnf {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39:ℤ}
 (r0:bZBg x28 x10)
 (r1:bZAz x28 x10)
 (r2:0≤x29)
 (r3:bZAg x29 x28 x35)
 (r4:bZAt x30 x10)
 (r5:bZF8 x30 x35 x28)
 (r6:bZCW x30 x10 x35 x28)
 (r7:0≤x31)
 (r8:bZGJ x31 x35 x10 x8)
 (r9:bZx x31 x35 x10 x8)
 (r10:bZBg x31 x21)
 (r11:bZDW x23 x32)
 (r12:bZDj x8 x11)
 (r13:bZAf x8 x11)
 (r14:bZAy x23 x38 x12)
 (r15:bZC3 x23 x38 x12)
 (r16:bZDj x5 x13)
 (r17:bZAf x5 x13)
 (r18:bZDj x4 x14)
 (r19:bZAf x4 x14)
 (r20:bZDj x7 x15)
 (r21:bZAf x7 x15)
 (r22:bZGk x2 x3 x16)
 (r23:bZOE x23 x38 x17)
 (r24:bZAf x14 x18)
 (r25:bZAf x13 x19)
 (r26:bZDj x15 x20)
 (r27:bZAf x15 x20)
 (r28:0≤x8)
 (r29:0≤1+x25)
 (r30:bZE2 x8 x25 x33 x37)
 (r31:bZCB x8 x25 x33 x37)
 (r32:bZAy x35 x33 x23)
 (r33:bZBM x35 x33 x23)
 (r34:0≤x28)
 (r35:bZAz x28 x35)
 (r36:bZIQ x10 x26)
 (r37:bZIx x27 x29)
 (r38:0≤x37)
 (r39:bZDk x37)
 (r40:0≤x39)
 (r41:bZCa x33 x9 x0)
 (r42:bZEv x33 x9 x0)
 (r43:bZBM x1 x9 x24)
 (r44:bZCJ x35 x28 x10 x8 x2)
 (r45:bZC3 x30 x8 x2)
 (r46:bZCr x33 x23 x8 x2 x21 x1)
 (r47:0≤x23)
 (r48:bZBf x37 x32)
 (r49:bZAt x37 x32)
 (r50:0≤3+x3+x26)
 (r51:bZA2 x23 x38)
 (r52:bZES x5 x26 x8 x2)
 (r53:bZDu x5 x26 x8 x2)
 (r54:bZCR x6 x33 x23 x27 x8 x2)
 (r55:bZBb x6 x33 x23 x27 x8 x2)
 (r56:bZBn x4 x33 x23 x3 x8 x2)
 (r57:bZB3 x4 x33 x23 x3 x8 x2)
 (r58:bZB9 x7 x33 x23 x38 x8 x2)
 (r59:bZFU x7 x33 x23 x38 x8 x2)
 (r60:bZAE x6 x4 x7)
 (r61:bZBf x23 x24)
 (r62:bZBf x37 x0)
 (r63:bZAt x37 x0)
 (r64:bZHQ x27 x34 x33)
 (r65:bZBf x38 x39)
 (r66:bZAt x38 x39)
 (r67:bZO2 x26 x34 x8 x9 x33 x11)
 (r68:bZBM x23 x38 x12)
 (r69:bZAz x5 x13)
 (r70:bZAz x4 x14)
 (r71:bZAz x7 x15)
 (r72:bZJz x2 x3 x16)
 (r73:bZPh x17 x36)
 (r74:bZIh x14 x18 x22)
 (r75:bZOX x19 x22 x14 x20)
 (r76:0≤39+10*x26+(-7)*x27+(-1)*x34+2*x8+9*x9+(-7)*x33+4*x11+10*x38+5*x36)
 (r77:0≤13+3*x26+(-1)*x27+(-3)*x34+(-1)*x8+2*x9+6*x11+6*x38+3*x36)
 (r78:0≤52+13*x26+(-20)*x34+2*x8+12*x9+8*x11+16*x38+8*x36)
 (r79:0≤36+9*x26+(-6)*x27+(-2)*x34+5*x8+25*x9+(-14)*x33+4*x11+27*x38+3*x36+4*x22)
 (r80:0≤-6+(-1)*x26+x27+(-2)*x9+x33+(-2)*x11+(-2)*x38+(-1)*x36+(-1)*x22)
 (r81:bZa x12)
 (r82:bZV x11)
 (r83:bZBC x8 x11)
 (r84:bZBC x14 x18)
 (r85:bZV x18)
 (r86:bZa x0)
 (r87:bZBC x15 x20)
 (r88:bZa x19)
 (r89:bZBC x31 x21)
 (r90:bZV x14)
 (r91:bZa x21)
 (r92:bZBK x10)
 (r93:bZBK x13)
 (r94:bZAN x15)
 (r95:bZa x20)
 (r96:bZAN x12)
 (r97:bZBK x16)
 (r98:bZa x17)
 (r99:bZLI x23 x38 x17)
 (r100:bZC2 x28 x10)
 (r101:bZa x4)
 (r102:bZMj x2)
 (r103:bZFr x22)
 (r104:bZL4 x5)
 (r105:bZFf x23)
 (r106:bZa x11)
 (r107:(0≤52+(-1)*x27∨0≤-53+x27))
 (r108:bZKW x26)
 (r109:bZGs x1)
 (r110:bZFp x24)
 (r111:(0≤56+(-1)*x29∨0≤-57+x29))
 (r112:bZa x6)
 (r113:bZFp x15)
 (r114:bZKQ x34)
 (r115:(0≤-42+(-1)*x3∨0≤41+x3))
 (r116:bZP7 x30)
 (r117:bZDA x12)
 (r118:bZFf x16)
 (r119:bZIt x35)
 (r120:bZFQ x36)
 (r121:bZFQ x19)
 (r122:bZDA x20)
 (r123:bZCi x17)
 (r124:bZFf x12)
 (r125:bZGs x15)
 (r126:bZQL x2)
 (r127:bZFp x12)
 (r128:bZJn x15)
 (r129:bZH6 x24)
 (r130:(0≤-11+(-1)*x12+x23∨0≤10+x12+(-1)*x23))
 (r131:bZG6 x15)
 (r132:bZGj x23)
 (r133:(0≤-12+(-1)*x12+x23∨0≤11+x12+(-1)*x23))
 (r134:bZIt x15)
 (r135:(0≤72+(-1)*x34∨0≤-73+x34))
 (r136:bZQJ x7)
 (r137:(0≤-25+x7+(-1)*x15∨0≤24+(-1)*x7+x15))
 (r138:bZG8 x36)
 (r139:bZIT x15)
 (r140:(0≤-26+(-1)*x2∨0≤25+x2))
 (r141:(0≤-13+x20∨0≤12+(-1)*x20))
 (r142:(0≤-28+(-1)*x2∨0≤27+x2))
 (r143:(0≤-5+x2+x8+(-1)*x16+x26+(-1)*x28+(-1)*x30+x31∨0≤4+(-1)*x2+(-1)*x8+x16+(-1)*x26+x28+x30+(-1)*x31))
 (r144:(0≤57+(-1)*x13∨0≤-58+x13))
 (r145:(0≤115+(-1)*x28∨0≤-116+x28))
 (r146:(0≤114+(-1)*x26∨0≤-115+x26))
 (r147:bZQK x10)
 (r148:bZLH x22)
 (r149:(0≤59+(-1)*x1∨0≤-60+x1))
 (r150:(0≤120+(-1)*x5∨0≤-121+x5))
 (r151:(0≤60+(-1)*x7∨0≤-61+x7))
 (r152:bZD2 x12 x20)
 (r153:bZC2 x13 x19)
 (r154:bZC2 x14 x18)
 (r155:bZAN x13)
 (r156:bZFb x10)
 (r157:bZDA x15)
 (r158:bZBK x20)
 (r159:bZDA x16)
 (r160:bZAN x17)
 (r161:bZGs x13)
 (r162:bZG8 x13)
 (r163:bZAN x21)
 (r164:(0≤-53+(-1)*x3∨0≤52+x3))
 (r165:bZP8 x5)
 (r166:bZEq x12)
 (r167:bZIT x13)
 (r168:bZMt x13)
 (r169:bZGD x16)
 (r170:bZAN x31)
 (r171:bZH6 x22)
 (r172:bZKN x13)
 (r173:(0≤45+(-1)*x13∨0≤-46+x13))
 (r174:(0≤99+(-1)*x5∨0≤-100+x5))
 (r175:(0≤106+(-1)*x26∨0≤-107+x26))
 (r176:bZFr x17)
 (r177:(0≤-120+(-1)*x3∨0≤119+x3))
 (r178:bZQK x1)
 (r179:(0≤59+(-1)*x7∨0≤-60+x7))
 (r180:bZG4 x12)
 (r181:bZKQ x19)
 (r182:bZLJ x23 x38 x17)
 (r183:(0≤-2+(-2)*x2+(-1)*x5+(-1)*x8+x13+(-1)*x15+x23∨0≤1+2*x2+x5+x8+(-1)*x13+x15+(-1)*x23))
 : False := by
 exact Gap74.uci (jYZ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39)
  (b 92 (b 46 (b 23 (efX jVpO jVYS jVCz (l jV5M) jVg7 (l jV5N) (l (o (q jVWG) jV5O)) jVCl (l (q jV5P)) (l (o jVDA (q jV5Q))) (l (q (a jVHc jVA6))) (l (o jVKq jVEZ)) jVJG jVF2 (l jV5R) (l (q (a (a jVGW jVAM) jVAL))) jVXL jVWv jVYQ (l (q (a jVJa jVAg))) jVg3 (l (q (a jVD5 jVAX))) (l jVpP)) (b 34 (b 28 (b 25 (b 24 (l jV5S) (l jVpQ)) (b 26 jVTE (b 27 (l jVpR) (l jVpS)))) (b 31 (b 29 jVBJ (b 30 (l (q jVGe)) (l jV5T))) jV5U)) (b 40 (b 37 (b 35 jVC4 (b 36 (l (q (a jVz jVDs))) (l jVpg))) (b 38 (l jVph) (b 39 jVEK jVVT))) (b 43 (b 41 jVIA (b 42 (l (q jVpe)) (l (q jVpf)))) (b 44 jVOE (b 45 (l (o jViq (q (a (a (a jVIx jVz) jVA) jV8)))) (l (q jVpi)))))))) (b 69 (b 57 (b 51 (b 48 (b 47 (l jV5V) jVBy) (b 49 (l (q (a jVAB jV5))) (b 50 (l (q (a jVAS jV3))) (l jVpj)))) (b 54 (b 52 (l (o jVCj jVKo)) (b 53 jVQG jVQH)) (b 55 (l (q (a jV5W jVBB))) jV5X))) (b 63 (b 60 jV5Y (b 61 jVCu (b 62 jVLi (l (q (a jVAB jVj)))))) (b 66 (b 64 (l (q (a jVAS (v 0)))) (b 65 (l jV5Z) (l (q (a jVAM jVAm))))) (b 67 (l (q (a jVAd jVAQ))) (b 68 (l (q (a (a (a (a (a (a (k 50) jVON) (m (-20) jVAC)) jVAE) jVDt) jVC0) jVAH))) (l jV5a)))))) (b 80 (b 74 (b 71 (b 70 jVg4 jVg5) (b 72 jVg6 (b 73 (l jVpU) (l (q (a jVCa jVAK)))))) (b 77 (b 75 (l jVpV) (b 76 (l jVpW) (l (q (a (a (a (a (a (a (a (a (a (k 39) (m 10 jVV)) (m (-7) jVX)) jVAR) jVAE) jVOC) jVgU) jVDT) (m 10 jVAM)) (m 5 jVAK)))))) (b 78 (l (q (a (a (a (a (a (a (a (a (k 13) jVLK) jVm) jVPe) jVA) jV6) jVGP) (m 6 jVAM)) jVUT))) (b 79 (l (q (a (a (a (a (a (a (a (k 52) (m 13 jVV)) (m (-20) jVAC)) jVAE) jVR7) jVI9) (m 16 jVAM)) (m 8 jVAK)))) (l (q (a (a (a (a (a (a (a (a (a (a (k 36) (m 9 jVV)) (m (-6) jVX)) jVDY) (m 5 (v 8))) (m 25 (v 9))) (m (-14) jV0)) jVDT) (m 27 jVAM)) jVUT) jVEn))))))) (b 86 (b 83 (b 81 (l (q (a (a (a (a (a (a (a (a jVBm jVs) jVX) jVAF) jV0) jVAD) jVF3) jVAU) jVb))) (b 82 jVCd jVCb)) (b 84 jVMu (b 85 (l (o (q (a jVq jVA0)) (q (a jVG1 jVAq)))) jVHp))) (b 89 (b 87 jVEs (b 88 jVpX jVIZ)) (b 90 (l (o (q (a jV1 jVBX)) (q (a jVJ9 jVA6)))) (b 91 jVCw jVIc))))))) (b 138 (b 115 (b 103 (b 97 (b 94 (b 93 jVND (l jVQe)) (b 95 jVGi (b 96 jVJg jVIa))) (b 100 (b 98 jVJX (b 99 jVJ5 (l (o jV5f jV5g)))) (b 101 jVpY (b 102 (l jVi9) (l (o (q (a jVBc jVH)) (q (a (k 7) (v 2))))))))) (b 109 (b 106 (b 104 jVhI (b 105 (l (o (q (a (k 31) jVE)) (q (a jVLz (v 5))))) (l jVYr))) (b 107 jVES (b 108 (l (o (q (a (k 52) jVm)) (q (a (k (-53)) jVX)))) (l (o (q (a (k 32) jVs)) (q (a jVH3 jVV))))))) (b 112 (b 110 (l (o (q (a (k 17) jVe)) (q (a jVF7 (v 1))))) (b 111 (l (o (q (a (k 9) jVp)) (q (a jVDK jVf)))) (l (o (q (a (k 56) jVw)) (q (a (k (-57)) jVd)))))) (b 113 (l jVQ8) (b 114 jVk5 (l (o (q (a (k 30) jVAR)) (q (a jVJ7 jVAC))))))))) (b 126 (b 120 (b 117 (b 116 (l (o (q (a jVJY jVP)) (q (a (k 41) (v 3))))) (l (o (q (a jVG2 jVy)) (q (a (k 20) jVa))))) (b 118 (l jVTY) (b 119 (l jVwa) (l (o (q (a (k 23) jVAW)) (q (a jVGY jVAO))))))) (b 123 (b 121 (l (o (q (a jVEN jVAU)) (q (a jVET jVAK)))) (b 122 (l jVZw) (l jVbE))) (b 124 (l jVsr) (b 125 (l jVQf) (l (o (q (a (k 17) jVo)) (q (a jVF7 jVM)))))))) (b 132 (b 129 (b 127 (l (o (q (a jVE8 jVH)) (q (a jVEF (v 2))))) (b 128 (l jVQL) jVhP)) (b 130 (l (o (q (a (k 20) jVp)) (q (a jVG2 jVf)))) (b 131 (l (o (q (a (a jVD4 jVN) jVU)) (q (a (a jVD3 jVI) jVR)))) jVhQ))) (b 135 (b 133 (l (o (q (a jVEV jVR)) (q (a jVFS jVU)))) (b 134 (l (o (q (a (a jVET jVN) jVU)) (q (a (a jVEN jVI) jVR)))) (l jVp4))) (b 136 (l (o (q (a (k 72) jVAR)) (q (a (k (-73)) jVAC)))) (b 137 (l jVqo) (l (o (q (a (a jVF8 (v 7)) jVo)) (q (a (a jVEW jVF) jVM)))))))))) (b 161 (b 149 (b 143 (b 140 (b 139 (l (o (q (a jVEW jVAU)) (q (a jVF8 jVAK)))) (l jVp6)) (b 141 (l (o (q (a jVHu jVH)) (q (a (k 25) (v 2))))) (b 142 (l (o jVpd jVpc)) (l (o (q (a jVMw jVH)) (q (a (k 27) (v 2)))))))) (b 146 (b 144 (l (o (q (a (a (a (a (a (a jVTb (v 8)) jVr) jVV) jVz) jVy) jVt)) (q (a (a (a (a (a (a jVTa jVA) jVc) jVs) jVu) jVa) jV1)))) (b 145 (l (o (q (a (k 57) jVk)) (q (a (k (-58)) jVL)))) (l (o (q (a (k 115) jVz)) (q (a (k (-116)) jVu)))))) (b 147 (l (o (q (a (k 114) jVs)) (q (a (k (-115)) jVV)))) (b 148 (l (o (q (a (k 58) jVD)) (q (a (k (-59)) jVB)))) (l (o (q (a (k 28) jVb)) (q (a jVLg jVO)))))))) (b 155 (b 152 (b 150 (l (o (q (a (k 59) jVe)) (q (a (k (-60)) (v 1))))) (b 151 (l (o (q (a (k 120) jVE)) (q (a (k (-121)) (v 5))))) (l (o (q (a (k 60) jVF)) (q (a (k (-61)) (v 7))))))) (b 153 (l (o (q (a jVEE jVl)) (q (a jVN jVS)))) (b 154 (l (o (q (a jVFo jVAt)) (q (a jVL jVAs)))) (l jV5F)))) (b 158 (b 156 jVG5 (b 157 (l (o (q (a jVD3 jVD)) (q (a jVD4 jVB)))) jVpZ)) (b 159 (l jVbM) (b 160 (l jVeS) jVKw))))) (b 172 (b 166 (b 163 (b 162 (l jVq7) jVpN) (b 164 (l jVYl) (b 165 (l (o (q (a (k (-53)) jVP)) (q (a (k 52) (v 3))))) (l (o (q (a (k 51) jVE)) (q (a (k (-52)) (v 5)))))))) (b 169 (b 167 (l jVhm) (b 168 (l jVwd) (l jV5e))) (b 170 jVhH (b 171 (l (o (q jVLw) (q jVYE))) (l jVp2))))) (b 178 (b 175 (b 173 (l (o (q (a (k 41) jVk)) (q (a jVJY jVL)))) (b 174 (l (o (q (a (k 45) jVk)) (q (a (k (-46)) jVL)))) (l (o (q (a (k 99) jVE)) (q (a (k (-100)) (v 5))))))) (b 176 (l (o (q (a (k 106) jVs)) (q (a (k (-107)) jVV)))) (b 177 (l jVQJ) (l (o (q (a (k (-120)) jVP)) (q (a (k 119) (v 3)))))))) (b 181 (b 179 (l (o (q (a (k 58) jVe)) (q (a (k (-59)) (v 1))))) (b 180 (l (o (q (a (k 59) jVF)) (q (a (k (-60)) (v 7))))) (l jVYt))) (b 182 (l (o (q (a (k 30) jVi)) (q (a jVJ7 jVh)))) (b 183 (l (o jV5c jV5d)) (l (o (q (a (a (a (a (a jVOA jVE) jVA) jVL) jVo) jVU)) (q (a (a (a (a (a jVMj (v 5)) (v 8)) jVk) jVM) jVR))))))))))))
  (d 11 (d 51 (uL 0x33cb) (d 60 (d 75 (bKD 0xa25201818a62c2a154701c0207040104114094c86d00c9c5685a131c8e2d0411cce01109a04a8b3439d0e22207f5e98370fcf427ccad0e3ccc23a5f4799d2e56e9333cd0fa22447f857251faba1e2086e7c2e375fc4d3e1f08fe3c83aab79369a75690bd428f40923cfa49f768d21d85e20dc4f1696366a6fd58a77a12443aa2362fc6888020889d8da29a7ae22221e04e6a05081b005e0020083c2f80bac67c20da027139466901ca43e0374069409d227089c6f80bac87c1b61c2a03e3f02d808600219d84f463b36e00104a82b233b816483b27772a0b700d0211004605042867613d20ecd6ce11008884442223102eabc3ff16e00a73e34a69e693c028b60fc9d483e1138d49fb60a4f114220a3a23a73e34a89e7feae2062901e28211) (d 81 JAm (d 82 JAn (d 6 (d 3 (jU 8555031 0x15e8f8be0924f14de8f043b07d1fa389e9f60d1e208e45a434924f14e28fac87) (jU 10752415 0x7be70710380a7f59f12eabd57014dc150eba9cd1429e6a674ae0d57111a6e9800582b07acff14dd4f707f7106c4dc9c1)) (d 3 (uRl 0x237922e1338163c81d21f604badb816674c09814809d014e95b708d59e18e3e683e17c240e790fa7023d22df9a2b2278cd1) (d 83 (d 86 (uCk 0x114fe67c5d9eb29d75e23324ea789ce4e6eaf3d8a49c70224f3d934f7934d9) (d 44 (jU 9634205 0x48466840c4be1af0b99de51f3db2e171763d93a693d742b229da28185c3709ded1f9d9a5fdd244551) (d 87 (uIi 0x4f4dccfaccf4ca75d788d6ea753d29e5375791630a44b16104cc9a7be4999) (d 88 (uPB 0x57e4fda41a0e1891e1ef87667fca773fc6ba3b3fe3fc9f92b082f8b91fb3904598b1c83904ff92be53bcfe691eb8b3) (d 89 (d 85 JAo (d 90 (jU 5247637 0x2e9ef1db8f59758b5e3d6dcabd59446852a44818bdf18f) (d 9 (d 91 (d 92 (uCZ 0x32c7d8e1c11c0ce63714a97c0c1a49149113c86d02f858890923239199dd126c39c0e090842a1) (d 84 (d 93 (uNw 0xf874ed8e1a638a27b3d638a4967e49c4f18a07c7cf4cd4824480) (d 94 (uCz 0x1d83e16da5b8934a4faefe4e4fc955a5f845f1a8d008f49e726fb) (d 95 JAp (d 96 (jU 7379484 0xcf19ecfd9f89489d0592734676229fc0981f612e0e1f889f9a4e8f21f2277e91) (d 97 (jU 5280284 0x5c8f71d939814175e91d114a7a95c1e8f8998f930f45f939) (d 98 (uAR 0x805482208e) (d 99 (d 100 (jU 4198941 0x1c77c5f22574dd74d7b9830d3863101119b1951c449778cef094f) (d 101 (d 102 (d 103 (s 4 11 27 0x680813cc46518ad00a3982f05330a34c298899f053668c4388113a2784388719909acd9013) (d 104 (uHM 0x1f033d9fefc6043b32d1e60772c78ba9ff1ee47010e409e177c190c4cb6e1e88b3dc43eee3) (d 105 (uBq 0x40c98319fd3e87363c28a718cf1ae9fe80a878d26629368790e847530e4937b6bb60f) (bKD 0x1a933693e93e5a63c24d4a92f3009498953111a64856634f9d3b3469960a025321f08ed66c369b8de703ead778fae7d04de27cf2c5d788be678e27c3d797095cc3f0c3c8da5870bbb89c8e61df27fcc499e7e99ffa11967d1e99f679ce5d6fa2853ca6dce5df14d8e9aa62295bc8a541a27d1767e3ceed40f1696f7420144294a32c95961694202112834b3ba9d8ee783c9e8f67c3e9f8f07cbd2c8480857f0e7c886021112f52c17008245241588efe8040a0900fe86a8b29c062bf068442840184984ca380c55e190e884490079a500753e29168d202ef4d80ea7c706e37d1d830ff9af9c5a3162f9f040bb07d38931d5033225f2e488e7c1f88c3d51e3c702df8942e9b0431c206147140c88f20914924d28954b25d3087f4ef0fcaf65f8a96c84f22213cbd10f7d257c4c05f69353e15e8af35401845f17ccc470804470929b1a15447fdbe5aa43e5e55db6a35c23208304fc3d30680953f3f07ebf5b87edc2f748aae9c78b5aef783e63ae3d9ba6e68570a47ea4a93c473e9710d373f83defdee759ce94ede3da4e55ce577bc1cce7f1f94e0f723d9f31ce3c3e4fb1e14f3f61212f987d3e9385be1fa9c7e415f6f81dbe6ff073380c475393583faf870762120870784ffcbe5b312d2744bc5eed71f4c1c6c81d57135d5d2c5e38d270f4b87234e4c358c513d1c3c64657233cecf5741804c785111e007861e216965288b20c8b520a125e028182347cfc0ffff14be483e3f41cfdf27d1f17c4f5bc61183c1e279082fb20e9073085e0d8b49707a3e8be473c7f64c13468c5d45fe1fe9384b7b87e80e3ffc2f74f71f703f07b10f32e7212301e2ec5ec4fc17481d501c933840721205ce3606651943887887dc477b11ffcbfca64c2d06c8c7c11e30278b04793fa39d89918d3c9f0203e607c9c26c395018cc9b034142f05e8860c346342208ef0f83cd6e92febb633a98068a2085bac082361e1388f008f314410762188d30144e050f846088182681b1009016a1e3be27fcf28da71fde3fe96721d6729cb317a5c7b7e33323c648f794acdea972f19a429a66f1bc7391b33b9a1e2ca0ef0bebe7aa590901097e2c2ba625d10c042225af4581701698fe1fd72ea878bf91e9fb6ca4c84327f0c8e1117e40230c514310c475c0a1d08c110304d02b4510090149ffe1fbf2ea878bf91e9fb6ca4c84327f0c8e1117e4022ac514310c47540a1d08c110304d02b4510090149fe3c1fa796aa1f2f2aedb51ae1190419c7a60d0129cf8040a49c88445ccd024f08848268680f1ee3c1f8f96aa1f2f2aedb51ae1190419c7a60d0129ce7c7ffd8fa04de27cf2d745ea382eb3c513e1ed3149731259a410791b3b21e0c3253e2208e3f03effa500e7a3e0424af971672e94201429016d44050171dff2d89aa879379736d47802a10204f8fe0d0119cf0146614a0cd2809c8e2a47b01900d9bf00998a410e8844d31713088240824e6e8090121af60faab127c1f8821e06149c7a1024060a2461e1308ef0781d73e63c5619c0704e3b8c0d19fe14dd20471d8f27484084504d7cc08145201188e785e07aa590901097e2c2ba625d10c042225af4581701618e7ca19ab70be7d3de47b7e6789518667a61097e38be7d26c11df95b93e7965cbdc5f9b72792e2578e3d18552af46d1a713c61e85e802098a2822188ea8e2088182681b100901116e3e747cfbefe04f27cf2cbaf72cb451bed3cae2ad34aea28f46ddd1e1b95e9c2c1a0329b10cb85e0329a0d93f28628740a3be0e445201788e7145f3d823bf2b727cf2cb97b8f6dc9e4b896e3d18552af46d1a713c61c94e5f)))) (uLB 0xe0a57f3c2553263c38f4f57d99b3812699a30fc79f63d06274444453e39bb40f)) (jU 5345821 0x5de7d77d04de4f9e5975e22f1f5ae8d7395c25732e3f8861e8dafe4f9))) (d 152 (jU 7478173 0x3be2772274624e5c53eeb851f1914f4815e47c75c2794073a02f25e67dba49bbcf0f443) (jU 7379739 0x67f9cfd9f89489d0592734676229fc0981f612e0e1f889f9a4e23c87c8997e91))))))))) (uJn 0x1faf7e2f9ebc9f9f2e5cbcf7f0fd75e8cfcb27f179abc022734e9f1fe4cfe39126c9d1))) (uB 0x5410089)) (d 152 (d 84 (d 101 (d 96 (bKD 0xb81fbfdccaa7c54da54a747c1180040a30c084475b3510dbd786c956b0d41124941d478c7a3c11d0a354ea3b5640af13e43565dc0573ea423c84dd16c3100e210951c1a3954f574321acc80c4354a8eb484244114ae2b20e035322608f321fe77dbed14c6e15410fdf488e87f922f824a8588655b16ccb922790511b1b0f847644d26c7fddf1fa298dc2a821fbe911d0ff245f04950b10cab62d997244f20a236341e88e7e27464f8420d85e1f8d0f84ec7cc2fe19f0f48cc39e30ca9c472e2be60c237302088f3fbe7eba2a02184f82381909c0be0d84f3a180b91c1018297c27d387c20e4462c2088e79e7ebd0c9d421a7c8e3249c5f13649e7a1c06e4b901c165f14fab8e0e4142c1f88f044348663234eb846089c8b1f2f056d817984c4ca4c382f646d65c84999721eb1e11) (d 97 (uS9 0x3cebc7bcf69482228e06731b85412ab019bc523503b7b416103f80c06677449bdf7) (d 98 (uAR 0x805482208e) (d 112 (d 156 (uak 0x1b33fe5c257f2fecbc06328f0732792f923e39c448e906313f63a13218343a14791e67f15cc2d1) (d 157 (jU 6361884 0xee37e73e77ac279cbf179f652fe0566dccf0bb0d1d47a3dc4688f383e43c) (d 91 (uaa 0x21fe71f9f5b2b4b1b127d77ab191279304435d1b17782396073801791794fbb45343df463) (d 158 (uBl 0x2006051b) (d 106 (d 159 (uBT 0x4030aa72c23896402118c8a4e) (d 103 (jU 4234008 0x17bb8478a9e24990a6ad04a5222407e15887e10cd80ad297) (d 102 (d 160 (uUw 0x1eefb7e392f2e53b48f9c0704139d07e) (d 117 (d 161 (jU 7476127 0x387f899788cfdf04fcf972607a7de4cd72466212461ff29e11a407c1122247846e0fd8b05c8a9) (jU 7480095 0x2f02f7878bf5d054496f8b0a9142a1272272b128c9cc00aa50d8142c32942304f820d94dc0dd583a1)) (d 118 (jU 5282461 0xb88dfe971cd23014157518845033c5703904c118ce83455c31) (d 122 (uSS 0x11b5f7c53f8902126968648b16212c446108536015cee3) (d 120 (bKD 0x3ca88c8a34f83f4fb7ff7f97647c94a48c9937a4ea4cdc893908fe449c48c99dc470dee4e20f8adb4f09f6449c8a2efd206d0f4e6fde7e98ab72f1ea44d28fe9381786c4a569c2561e4d42e87236ec1c44a684311e943812fefff9e7e54f3cfd934635c9fbc999f048032bb1e0c619d87c3f75e136ed384f6093224bae2c04bb7fffd9ef2527bfd2e622d288d8623f6228fc096481506a45a7f361a12ccffc104452e2588ed3f02fa6477c8eb9a9468b55d5142c80cf45714605249439d4464f875860a336382108ef89e5f77bfe2ef4239b9046e3137990c086a2b039948e27d44862a2c0c9b0ca91238acee2bb072227b9edeef7f83fc3de84f33498ccde64f531258396c24471da846624f1310181065f1991c527b15c0626b9e0d) (bKD 0xa31f2bb65c12eb9a9468b55d51e2c6834a1fd15c512752873a88c9f0ea458828cd8e88423d31ed507d3faa500824ac0bf4c46264701d13c0a110a10061261328e03157aa7d6d33e0af529c2f104b53a786271cd62353098813b8f07a426711be1c66282809ce08823b22b50c8f5b8bf84f1fc38b4137ebebe95317e979afa8048768f1afb991850820121b0a9f95944187d5ae45a3480bbd3603a9f5e8e5807e0a0e7fbe7cf4e3c5aa75c4996342255a3c5382251a102030711d8ee8c3b4dc85d0a5d4882380d85ec120934a2c4539dfc7c577dc66bafb41f4219bf46807a2490da3b0c2e0920a3262a1c08f64b35a2d53266d8cdb8b84b48fe79f8945a1448305096719412c514190060c611823f059b2aa01448c6c4111d5381f9afff9490f6d23ec0723e022036021236ae5a8051a3130c44720026a502ad1b0361770d1bf3dcc45cce0a0e00e04552030ab8d08847100432fd1f062ca2a0c47209290e8a07a0f47fe71e7ffda9df3fd713e7962e9ee59627c7cddca708bc3c90407a72364f975e2f8ddcbb41864a804f11dfdfdda65e3febc27e7cb9307a7de4cd72466212463fe53c23481f04488333c46e1fb161722a41c84c7c5311d75fcf25cbce9f986162c6588e0884041f6fe109152081f70385382b080a20dc8b294a72182581df8b7fbf6f231f784f9e51c5d5ee594789e1f2b957075a0f2771c084e0fe1361f370de2a91b41c64c7c5211c5abcf6475fe7e8e0d23fb995cc5c95c81783ddb9a5c96093d91783020293d726e61724b0c9515a1eed73122c7ad462c697e8b056242406c847111c7f377f57929dbc7fcba71e28f55d71628e80f15f8ab81d38ca4e1c06239f4623f4dc1bdc23641c66c7c5311f08b93efe8f2a866a01ef003cc8884078082a85a0144ac442f11c767d391df8fecad2c6c5d57ab15172213c4ac578b180b2445e3ced14ccfc3c84a0c1886c744a11ea9e3ce7c49c7877d958a549d94a609950714fd4c8522d62876b091de8932080353a2088ec8ab08d2efa7e3a3be189f1aaad570895c91640675cae1724ea2e388e4f9f0ea458828cd8d88c23d605f3f0f3ebfee89ede8e2e6a51a24f5dd5327947e4a8bb8a34c9e1184f75108b94366e0dd12a23644f7ff04b9fefdcf2a866a01ef003cc8884078082a85a0144ac442f11dd3ccbbba746fcfdab13b365c5d3d654ba2271565396605a4135e787d89a8ff8f42a03c1884a784d11fe0f787c6b3a18e98e8b8fcb784678ccf281ed10c1451cf44770c1446c6c3b11d7a3c65ed1fc4810a6ad062911203f0ac43f084602b3a5c1026c603511e7efa3fae54bfc17dd5495145409f3ba5193270833a8bb823200a7016362a6a846d75d004441c86c7c5111e310170a6c097dcfd5c74fbfaf23e584d96538bb799253c0b15b2dc22a0791618306232785cb85c5d1a41864c784c11c6b37efe5c7fae13e796483d3dcb2d1404fca708b4111304032711b0fd142f49741864c744811d2a98c882380a21e9c2f1aedf0ffea97227b7a3d8aa2993a27564a64f147e24a360a2a64f08c27a390da9b837424a3a2273dff1dde77d799a0ef44f3349abcd3d4c52c1cb612238ed423314f1310181061f9c526715c0624bce53)))))) (uJT 0x3c3e7ce5ea71fc0a56670254e5660b33a2e53f3)))) (jU 6429470 0x75bef9ddf95ed2c6c5d57ab1465c6c212d04ac578b123a5f3b45331b1f0f2122171)))))) (jU 4236055 0x5e7f3d152f38c90c275b946718249e1b81de185e7206be))))) (jU 4234010 0x5f2e54b9cd2313dba89c9d44f946e0ea708c5ee8358fe91)) (jU 3185563 0x2e17b0a624086b6831902788362430042ec9350fc81)) (jU 9640862 0x83e077d13131d3a263925107760ca07f8c40f360d139f8323f84a5291242a4a8491e3883f7c1f265191))))) (bKD 0x2e978be5504adcc0541aef4ef0b93ce98e69e481e0f988d8638238251a99e8788e96988288dce87623cc083feef8be89898e9d131c92883bb06503fc62079b0689cfc191fc2529489215254248f1c4477c99464424c6c785a11df9efbe2ff14e8c5397171f3ae147c645c905c23c8f8d71e2868b7dba49b715d0c1886e6c4811d07883ebe2f992463a744c724a20eec1940ff1881e6c1a273f0647f094a5224854bd0923c71477c994644549fdd6517de42bfaf27e7cb972f40c387ebaf4686514340179abc7949c78f8ff26e8cd49344e888cc3b0988d4e4258a30481c1b1580c17020102c22410880e16055ce271c4314e4290e2779e4f9a540753b1dcb47a5b87f33b31fd78c242529d1c5cfc1fe71e166e2e268ccb0332811d91cdcac7c23b51a0fd801886e704e11cf99d643ab05fd7145eb5572c50c224f04948cfb2c611c1046e583411df2007defccaf2e6c0b01e00e0409e88d4204e0014408542e11cbc2477dcde3d72eb8bad9d2ebd9e186d5ca561ece38617c722ec3c369bc462ff3b91d7a715eed6c2c5c1fab0b2bf8b87838d829269a1838180be59d91dd4cc4399fe17d169a3f2b32f1ad1ae1190419cba60ce802597c7f573e575718be6ea55d38f165c8b9a3bd317db93e1b9a05c61e1cf819264f11d88eec1f9cc4b95e6c752d95c0993efaf89fd11d6915b9608507a8215f14304608430410005c8e11d50c1046c743d11cfc2fe7f49d682bc1092ba8b8972e42e942014290165ea009c001868c583a11dd9f4c7ef91eaa29a3162d57246f0459011d73417241710503381870f11c88ed8e88c1466c7c4b11cd7c17e48fb95180c44749111c951dc467b8a9960a6339980cf542116279c62e7147caa8c4891ce36f34f4c51f2908a968fc8bc0408d680191c7275b919223993c348fc9347707e7461bcc9e727ebbfd949fc1d185b97f08d87c46d1b71f93487a6f5c3c1c448744511edd345c69c64e3fa0a70b83bc0e6af2bf358b4e0e298d63592a5a01eca72992634832552aaf6bf95996af498a11b96fb5c91d044d00b588ae0ab81a7cc481bb673c069b904267056847204082792c4369ccc81a422e4d158aeb0640851cdce8c4239773d5f3b7278f0fc231d4072455509da788a0bc1c79c87106409e9d0ba44ae418380d8b89023ba35)))))) (bKD 0xb72f17cc0986f13921f3da44f64527a6db4692e93d1cc5aaaa5528507926bec58e8beac148300dcd08a23f1eebe2740d14e9453911b133662074646c90442be8b30943f41417ec524ec3b8310dcd08e23b71bdf243e7b489ec8a4f4db68d25d27a398b5554aa50a0f24d7d8b1dbeac148300d0d88c239bec7ae880d0b84c8a33108ac4679040b4522b220869a3909390483330a24d7c0a047362288efc7e01565cd95324c1091a083334a44208247221388e0b))))))) (bKD 0x1440cb05c07ee19a2721b283c0403c08d41b13108a87b711f2f9b1a00a4828713c804423913930500fc6411c80502a839050a2a9a2cc34088394dcd89223a91587f83c1c8b706961e3ec6189eae19eb9abc65838961ede5cce8620c437301d88effc1ce369f991c1e3d938e3f1fd8d3051aec4f74e93e093df49f07ef11464a38e38fdbf09fea3c212637342b08e2820b))) (bKD 0x195458522d8f012062f18ecf174e06fae22b6a6a712bc479336ae787028c8c287ce077c4161712992830090e08e23b577e3f5f8cb8bd7e974bd4bcd3ea7e97897c704a7dfce68415512c86f63aa0804480ea78312c41a1186822152b0122e150a88ab1b2938586201884472382450c48a68e150421fd7e508834230a8140232988122e15214854f32938446480510022103928448a67a150922207f29e0182d1b99f5a9e19f5e23558bc4ea7a4bc5ac19b0ad5e798f3187040f9e1af8a99933221d6f84859080c30282844b4645028a24424087994848221555e0c4b168ee33d58cf2629eaf08cab0bc2729d4ac55606360acaf666618381013d9a27d161a188310d0f89c238ad08834230a8140232988122d810290a42a7904092106c88c96480c860e4a112299e84c2489553ca2c2584b17e2f4e2bddad858f9da3a98a3e3646222a28280c0bd2fcea5f9986b4f94f4cbf3497d2a88b8f28a121af11eb310474ca690d2a60fa10908aa2f8a70a9ca48efd01d0954bc3848592c3192d084a2220a7992e460e51e21))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,⟨r12,r13⟩⟩,⟨r14,⟨r15,r16⟩⟩⟩,⟨⟨r17,⟨r18,r19⟩⟩,⟨r20,⟨r21,r22⟩⟩⟩⟩⟩,⟨⟨⟨⟨r23,r24⟩,⟨r25,⟨r26,r27⟩⟩⟩,⟨⟨r28,⟨r29,r30⟩⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩,⟨⟨⟨r34,⟨r35,r36⟩⟩,⟨r37,⟨r38,r39⟩⟩⟩,⟨⟨r40,⟨r41,r42⟩⟩,⟨r43,⟨r44,r45⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩,⟨⟨r51,⟨r52,r53⟩⟩,⟨r54,⟨r55,r56⟩⟩⟩⟩,⟨⟨⟨r57,⟨r58,r59⟩⟩,⟨r60,⟨r61,r62⟩⟩⟩,⟨⟨r63,⟨r64,r65⟩⟩,⟨r66,⟨r67,r68⟩⟩⟩⟩⟩,⟨⟨⟨⟨r69,r70⟩,⟨r71,⟨r72,r73⟩⟩⟩,⟨⟨r74,⟨r75,r76⟩⟩,⟨r77,⟨r78,r79⟩⟩⟩⟩,⟨⟨⟨r80,⟨r81,r82⟩⟩,⟨r83,⟨r84,r85⟩⟩⟩,⟨⟨r86,⟨r87,r88⟩⟩,⟨r89,⟨r90,r91⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r92,r93⟩,⟨r94,⟨r95,r96⟩⟩⟩,⟨⟨r97,⟨r98,r99⟩⟩,⟨r100,⟨r101,r102⟩⟩⟩⟩,⟨⟨⟨r103,⟨r104,r105⟩⟩,⟨r106,⟨r107,r108⟩⟩⟩,⟨⟨r109,⟨r110,r111⟩⟩,⟨r112,⟨r113,r114⟩⟩⟩⟩⟩,⟨⟨⟨⟨r115,r116⟩,⟨r117,⟨r118,r119⟩⟩⟩,⟨⟨r120,⟨r121,r122⟩⟩,⟨r123,⟨r124,r125⟩⟩⟩⟩,⟨⟨⟨r126,⟨r127,r128⟩⟩,⟨r129,⟨r130,r131⟩⟩⟩,⟨⟨r132,⟨r133,r134⟩⟩,⟨r135,⟨r136,r137⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r138,r139⟩,⟨r140,⟨r141,r142⟩⟩⟩,⟨⟨r143,⟨r144,r145⟩⟩,⟨r146,⟨r147,r148⟩⟩⟩⟩,⟨⟨⟨r149,⟨r150,r151⟩⟩,⟨r152,⟨r153,r154⟩⟩⟩,⟨⟨r155,⟨r156,r157⟩⟩,⟨r158,⟨r159,r160⟩⟩⟩⟩⟩,⟨⟨⟨⟨r161,r162⟩,⟨r163,⟨r164,r165⟩⟩⟩,⟨⟨r166,⟨r167,r168⟩⟩,⟨r169,⟨r170,r171⟩⟩⟩⟩,⟨⟨⟨r172,⟨r173,r174⟩⟩,⟨r175,⟨r176,r177⟩⟩⟩,⟨⟨r178,⟨r179,r180⟩⟩,⟨r181,⟨r182,r183⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKE:=tree85 d (fun i=>[JAw,JAx,JAy,JAz,JA0,JA1,JA2].getD i JAw) (fun i=>[(uTp),(uDW),(uQc),(uCQ),(uQd),((fun t=>jU (t%268435456) (t >>> 28))),(uIf),(uNt),(uHi),(uFo),(uC6),(uM0),(s 4 13 27),(uFg),(uIt),(uLC),(uFG),(uAR),(uAz),(uXB),(ubA),(uCD),(uUC),(uMy),(uan),(uA5),(uDL),(uM4),(uFb),(uDD),(uOk),(uFl),(uBr),(uJd),(uER),(uSW),(uOF),(uJ2),(uA4),(uDd),(uLe),(uI),(uHI),(uET),(uV1),(uEe),(uRi),(uAC),(uXX),(uPU),(uNP),(uHr),(uDw),(s 4 10 27),(uFt),(uXx),(uB5),(uG6),(uOQ),(uA7),(uA0),(uLj),(uCN),(uBB),(uAT),(uYZ),(uYw),(uG3),(uao),(uV4),(uF0),(uEQ),(uMs),(uIb),(uU9),(uJs),(uEt),(uVK),(uDU),(uOz),(uB),(uLh),(uHz),(uBn),(uHe),(uB1),(uDC),(uBC),(uAg),(uGh),(uAh),(uBE),(uXv),(uUw),(uEI),(uKc),(uRE),(uDZ),(uX8)].getD i (uTp)) (uTp) 8 3 7
theorem uCng {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41:ℤ}
 (r0:bZAy x8 x29 x10)
 (r1:bZC3 x8 x29 x10)
 (r2:bZBg x29 x11)
 (r3:bZAz x29 x11)
 (r4:0≤x30)
 (r5:bZGJ x30 x37 x11 x8)
 (r6:bZx x30 x37 x11 x8)
 (r7:bZBg x30 x22)
 (r8:bZAz x30 x22)
 (r9:bZH7 x31 x29)
 (r10:bZGF x31 x29 x8 x26)
 (r11:bZBa x31 x29 x8 x26)
 (r12:bZJk x32 x8)
 (r13:bZBf x32 x31)
 (r14:bZDH x32 x8 x31)
 (r15:bZDW x24 x33)
 (r16:bZDj x8 x12)
 (r17:bZAf x8 x12)
 (r18:bZAy x24 x40 x13)
 (r19:bZDj x5 x14)
 (r20:bZDj x4 x15)
 (r21:bZDj x7 x16)
 (r22:bZAf x7 x16)
 (r23:bZGk x2 x3 x17)
 (r24:bZGk x24 x40 x18)
 (r25:bZOE x24 x40 x18)
 (r26:bZAf x15 x19)
 (r27:bZDj x14 x20)
 (r28:bZAf x14 x20)
 (r29:bZDj x16 x21)
 (r30:bZAf x16 x21)
 (r31:0≤x8)
 (r32:0≤1+x26)
 (r33:bZE2 x8 x26 x34 x39)
 (r34:bZCB x8 x26 x34 x39)
 (r35:bZAy x37 x34 x24)
 (r36:bZBM x37 x34 x24)
 (r37:0≤x29)
 (r38:bZAz x29 x37)
 (r39:bZIQ x11 x27)
 (r40:0≤x39)
 (r41:bZDk x39)
 (r42:0≤x41)
 (r43:bZCa x34 x9 x0)
 (r44:bZEv x34 x9 x0)
 (r45:bZAy x1 x9 x25)
 (r46:bZBM x1 x9 x25)
 (r47:bZCJ x37 x29 x11 x8 x2)
 (r48:bZCr x34 x24 x8 x2 x22 x1)
 (r49:bZAt x35 x32)
 (r50:bZHR x35 x3)
 (r51:0≤x24)
 (r52:bZBf x39 x33)
 (r53:bZAt x39 x33)
 (r54:0≤x36)
 (r55:bZKO x29 x27)
 (r56:0≤3+x3+x27)
 (r57:bZA2 x24 x40)
 (r58:bZES x5 x27 x8 x2)
 (r59:bZDu x5 x27 x8 x2)
 (r60:bZCR x6 x34 x24 x28 x8 x2)
 (r61:bZBb x6 x34 x24 x28 x8 x2)
 (r62:bZBn x4 x34 x24 x3 x8 x2)
 (r63:bZB3 x4 x34 x24 x3 x8 x2)
 (r64:bZB9 x7 x34 x24 x40 x8 x2)
 (r65:bZFU x7 x34 x24 x40 x8 x2)
 (r66:bZBs x6 x5)
 (r67:bZA2 x5 x6)
 (r68:bZAE x4 x7 x6)
 (r69:bZAE x6 x4 x7)
 (r70:bZBf x24 x25)
 (r71:bZAt x24 x25)
 (r72:bZBf x39 x0)
 (r73:bZAt x39 x0)
 (r74:bZHQ x28 x36 x34)
 (r75:bZHI x36 x28 x34)
 (r76:bZBf x40 x41)
 (r77:bZAt x40 x41)
 (r78:bZO3 x27 x36 x8 x9 x34 x12)
 (r79:bZBM x24 x40 x13)
 (r80:bZAz x5 x14)
 (r81:bZAz x4 x15)
 (r82:bZAz x7 x16)
 (r83:bZJz x2 x3 x17)
 (r84:bZPh x18 x38)
 (r85:bZIh x15 x19 x23)
 (r86:bZOX x20 x23 x15 x21)
 (r87:0≤33+10*x27+(-7)*x28+(-1)*x36+2*x8+9*x9+(-7)*x34+4*x12+10*x40+5*x38)
 (r88:0≤12+3*x27+(-1)*x28+(-3)*x36+(-1)*x8+2*x9+6*x12+6*x40+3*x38)
 (r89:0≤44+13*x27+(-20)*x36+2*x8+12*x9+8*x12+16*x40+8*x38)
 (r90:0≤27+9*x27+(-6)*x28+(-2)*x36+5*x8+25*x9+(-14)*x34+4*x12+27*x40+3*x38+4*x23)
 (r91:0≤66+23*x27+(-17)*x28+14*x8+90*x9+(-51)*x34+14*x12+161*x40+10*x38)
 (r92:0≤-5+(-1)*x27+x28+(-2)*x9+x34+(-2)*x12+(-2)*x40+(-1)*x38+(-1)*x23)
 (r93:bZV x12)
 (r94:bZV x18)
 (r95:bZV x13)
 (r96:bZDy x18)
 (r97:bZa x10)
 (r98:bZa x16)
 (r99:bZa x17)
 (r100:bZFc x19)
 (r101:bZV x21)
 (r102:bZDy x16)
 (r103:bZHX x20)
 (r104:bZAN x17)
 (r105:bZJO x19)
 (r106:bZDy x21)
 (r107:bZBC x16 x21)
 (r108:bZKU x20)
 (r109:(0≤10+(-1)*x2+x3+2*x9+x12+(-1)*x15+2*x17+2*x18+x19+2*x24+3*x27+x34+(-4)*x36+(-1)*x37+x40∨0≤-11+x2+(-1)*x3+(-2)*x9+(-1)*x12+x15+(-2)*x17+(-2)*x18+(-1)*x19+(-2)*x24+(-3)*x27+(-1)*x34+4*x36+x37+(-1)*x40))
 (r110:bZV x19)
 (r111:bZBK x14)
 (r112:bZC2 x15 x19)
 (r113:bZLI x24 x40 x18)
 (r114:bZa x0)
 (r115:bZBK x16)
 (r116:bZBK x17)
 (r117:bZAN x21)
 (r118:bZDg x20)
 (r119:bZa x18)
 (r120:bZBK x13)
 (r121:bZa x22)
 (r122:bZFQ x11)
 (r123:bZMs x10)
 (r124:bZa x12)
 (r125:bZFQ x37)
 (r126:bZFQ x14)
 (r127:bZLJ x24 x40 x18)
 (r128:bZV x34)
 (r129:bZLM x2)
 (r130:bZCi x13)
 (r131:bZG8 x5)
 (r132:bZHO x11)
 (r133:bZDg x17)
 (r134:(0≤-16+(-1)*x10∨0≤15+x10))
 (r135:bZAN x18)
 (r136:bZQD x5)
 (r137:(0≤-38+(-1)*x3∨0≤37+x3))
 (r138:bZG7 x1)
 (r139:bZFf x23)
 (r140:bZEq x17)
 (r141:bZG6 x7)
 (r142:bZFb x20)
 (r143:bZQO x5)
 (r144:bZNt x27)
 (r145:bZOy x28)
 (r146:bZFQ x24)
 (r147:bZDA x21)
 (r148:bZC2 x29 x11)
 (r149:bZKT x11)
 (r150:bZGd x25)
 (r151:bZMh x13 x21 x24 x25 x40)
 : False := by
 exact Gap74.uci (jYb x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41)
  (efBc (l (q (a (a (v 8) jVw) jVAA))) (l (q (a (a jVEe jVd) jVAG))) (l (q (a jVHt jVAD))) (l (q (a jVw jVAH))) jVC2 (l (q (a (a (a jVa jVAS) jVG) (v 8)))) (l (o jVEz (q (a (a (a jVy jVAB) jVJ) jVA)))) (l (q (a jVGS jVA4))) (l (q (a jVy jVBI))) (l (q (a jVgu jVJe))) (l (q (a (a (a jVYE jVCI) jVA) jVV))) (l (o (q (a jVRo jVIF)) (q (a (a (a (a (k 2) jV1) jVBu) (v 8)) jVs)))) (l (q (a jVXg jVA))) (l (q (a jV3 jV1))) (l (o (q (a (a (k 3) jV5) (v 8))) (q (a jV5 jVt)))) (l (o jVO7 jVDd)) jVLr jVKu (l (q (a (a jVf jVA1) jVAf))) (l (q (a (v 5) jVAi))) (l (q (a (v 4) jVAe))) (l (q (a (v 7) jVAn))) (l (q (a jVD5 jVAj))) (l jVhe) (l (q (a (a jVf jVA1) jVEv))) (l (q (a (a jVWu jVAZ) jVEH))) jVYO (l (q jVYa)) jVYb (l (q (a jVc jVA6))) (l jVpk) jVBJ (l (q jVFr)) (l (q (a (a (a (v 8) jVV) jVDY) jVAm))) (l (q (a (a (a jVA jVs) jVDZ) jVAQ))) (l (q (a (a jVAB jVAR) jVBN))) (l (q (a jVQM jVBS))) jVCz (l (q (a jVw jVCc))) (l (q (a jVMM jVX))) jVIA (l (q jVRh)) jVLJ (l (q (a (a jVAC jVAF) jVj))) (l (q (a (a jVAR jV6) (v 0)))) (l (q (a jVHJ jVB8))) (l (q (a jVGT jVCG))) (l (o (q (a (a jVAB jVw) jVJ)) (q (a (a (a (a jV2 jVAB) jVw) jVA) jV8)))) (l (q (a (a (a (a (a jVAR jVp) (v 8)) (v 2)) jVO) (v 1)))) (l (q jVRk)) (l (q (a jVJP jVBA))) jVB5 (l (q (a jVAQ jV4))) (l (q (a jVAm jV0))) jVFA (l (o jVDX jVi2)) (l (q (a jVJC jVX))) (l (o jVCW jVJv)) (l (q (a (a (a jVA8 jVm) jVAE) jVBB))) (l (q (a (a (a jVAv jVX) jVAJ) jVBi))) (l (q (a (a (a (a (a jVAx jVAR) jVBN) jVu) jVAE) jVBB))) (l (q (a (a (a (a (a jVAy jVAC) jVBS) jVz) jVAJ) jVBi))) (l (q (a (a (a (a (a (v 4) jVAR) jVBN) jVP) (v 8)) jV7))) (l (q (a (a (a (a (a jVY jVAC) jVBS) (v 3)) jVA) jV8))) (l (q (a (a (a (a (a (v 7) jVAR) jVp) jVA1) (v 8)) (v 2)))) (l (q (a (a (a (a (a jVF jVAC) jVf) jVAZ) jVA) jVH))) jVDI jVDl jVDe jVCu (l (q (a jVf jV9))) (l (q (a jVp jVv))) (l (q (a jVAQ jVj))) (l (q (a jVAm (v 0)))) (l (q (a (a jVz jVDw) jVAR))) (l (o jVHx (q (a (a jVu jVGB) jVAC)))) (l (q (a jVAZ jVBH))) (l (q (a jVA1 jVAb))) (l (q (a (a (a (a (a (a (k 48) (m 15 jVX)) jVY3) jVAE) jVDt) jVDZ) jVAL))) (l (q (a (a jVp jVAZ) jVAT))) (l (q (a jVE jVAg))) (l (q (a jVY jVAX))) (l (q (a jVF jVAj))) (l jVhk) (l (q (a jVEv jVAM))) (l (q (a jVYR jVU))) (l (o (q (a (a jVA7 jVU) jVM)) (q (a (a jVA6 jVU) jVM)))) (l (q (a (a (a (a (a (a (a (a (a (k 33) (m 10 jVX)) (m (-7) jVu)) jVAU) jVAE) jVOC) (m (-7) jVAC)) jVDu) (m 10 jVAZ)) (m 5 jVAM)))) (l (q (a (a (a (a (a (a (a (a jVEU jVNt) jVz) (m (-3) jVAK)) jVA) jV6) jVN0) (m 6 jVAZ)) jVRw))) (l (q (a (a (a (a (a (a (a (k 44) (m 13 jVX)) jVY3) jVAE) jVR7) jVFZ) (m 16 jVAZ)) (m 8 jVAM)))) (l (q (a (a (a (a (a (a (a (a (a (a (k 27) (m 9 jVX)) jVdv) jVGB) (m 5 (v 8))) (m 25 (v 9))) (m (-14) jVAC)) jVDu) (m 27 jVAZ)) jVRw) jVGI))) (l (q (a (a (a (a (a (a (a (a (k 66) (m 23 jVX)) (m (-17) jVu)) (m 14 (v 8))) (m 90 (v 9))) (m (-51) jVAC)) (m 14 jVI)) (m 161 jVAZ)) (m 10 jVAM)))) (l (q (a (a (a (a (a (a (a (a jVBU jVm) jVu) jVAF) jVAC) jVAP) jVIX) jVAd) jVR))) jVDM jVHp jVCf (l (o (q (a jVAc jVn)) (q jVGr))) jVE6 jVEI jVJ5 (l jVYv) jVKk (l jVcc) (l (o (q (a jVBE jVl)) (q (a (k 3) jVS)))) jVKw (l jV3y) (l jV5G) (l (o (q (a jVr jVBX)) (q (a jVGg jVA6)))) (l (o (q (a jVBm jVl)) (q (a (k 5) jVS)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVD3 jVH) (v 3)) jV6) jVI) jVo) jVAz) jVA0) jVh) jVBS) jVNt) jVAC) jVOx) jVAS) jVAZ)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVD4 (v 2)) jVP) jVAF) jVN) jVM) jVAo) jVAq) jVi) jVBN) jVKE) jVAR) (m 4 jVAK)) jVAB) jVA1)))) jVIY jVM7 (l (o (q (a jVFp jVAt)) (q jVYR))) (l (o (q (a (a jVHY jVAZ) jVEH)) (q (a (a jVRA jVA1) jVEv)))) jVEs jVJX (l jVSC) (l jVYl) (l jVrs) jVJJ (l jVQe) jVLe (l (o (q (a jVEN jVJ)) (q (a jVET jVG)))) (l jVTh) jVCd (l (o (q (a jVEN jVAS)) (q (a jVET jVAB)))) jVhv (l (o (q (a (a jVZI jVAZ) jVEH)) (q (a (a (a jVAa jVf) jVA1) jVEv)))) (l (o (q jVNI) (q jVAC))) (l jVhl) (l jVZl) (l jVqk) (l jV4b) (l jVho) (l (o (q (a jVFR jVD)) (q (a jVDv jVB)))) jVMC (l (o (q (a (k 36) jVE)) (q (a (k (-37)) (v 5))))) (l (o (q (a jVL0 jVP)) (q (a (k 37) (v 3))))) (l (o (q (a jVEF jVe)) (q (a jVE8 (v 1))))) (l jVYr) (l jVad) (l jV5H) (l (o jVpb jVpa)) (l jV5b) (l (o (q (a (k 43) jVm)) (q (a jVOb jVX)))) (l (o (q (a (k 69) jVz)) (q (a (k (-70)) jVu)))) (l (o (q (a jVEN jVp)) (q (a jVET jVf)))) jVhM (l (o (q (a jVNN jVAH)) (q (a jVd jVAD)))) (l (o (q (a (k 26) jVJ)) (q (a jVHP jVG)))) (l (o (q (a (k 13) jV9)) (q (a jVFm jVv)))) (l (o (q (a (a (a (a jVEt jVx) jVp) jVv) jVAZ)) (q (a (a (a (a jVk jVW) jVf) jV9) jVA1)))))
  (d 66 (bKE 0x221748a0f31858f5fb46690f271a275387905562124a99b10925751496743c8c1538c1182f1a274d8973623cfc2904864550bd0cc21f34f174327fd7bc65961d6ce2fdbc5e4bfaf4b938b636cd2c99f3787c2f7bc6198b7b3e4124bf5e08af112046647d2642e49e3e0ea79e2ce01639e47240a777520257217259915b6944788a5b9d5f68f2aab05a2ed45e46d8649b65d9e9e82f3b6ec85657b09f34f17419feaf78c5961d6cebe57abe97a2e4e2d8db34593f89e1785ef78c198b7bf804629e2d5e58f076c19b23d08d82769e3c429672a679c2e9291ce5f0a4798c098523649b36478844f878e52422964b20492ebe40244218920288f602b10cb93e8d90f0084ac3a0aa1c9e9a62ab21a4203a870a406149eab1aaae4812092bc3ce869aafe10024362905e7c47af09f001ca7a73348e9d4e54ca54d25109e51e499c204044ba7cf343395e71e218dec26a371bab506ed06c6e4e55a5c150b1a27e573484225b63ba5aeed00601a170f42f6236bbb377c77d61c63e303d8f5d8fee068f4adfe8ea8a4d8a445dafe499bfe7fba781d73a979fefc4c17df6783c41e4e7051d3c083051b1c1079f8e2479266782246a62243ec54e0384163c7123d471c5fc4e21d8cc81f0ff4f93ecb8ef103ddc989a793637a1e13549294a255d23ea3abcf47413d3f1007f653f9f1f3e2fb2e3bc44f0ae4c79c5c9b1bd454d0f45094a255d47d77f0f2ee9bc784f5f88c3bb31394eeb85e6d89a832261c82ac482f2294747826c3a1805b471d1ff2666c26c1947fc1c068684b0bd9c4f93e9ec7c6fb709f001ca7a729f37a753953269f24fe51e4988481c25ff32795e22d2230ded0691393dfae576d9360d131c854f122b4e2a8d71f1343c30167a38d1fe4d4b1389c0d47f838090d89817b5140050473025838809d90648a00eb03998a012c00338c0a7148c05031190dd13909ce5001406768503080a73c5819dacda4ecef72f7507251b94250263d7b060f6265a1293933089926a5945db967d3a7bc5c4a1e65bf12c5f1f5f3c20f107941c1474f020c146c7041e7e3891e4999e0891a98890fb1538061058f1c48f3fc5bc711484f6c4f13c9f8dc385f4c139ea49d124f17a70754932790788fd47a4c4406047fc93d5e24c88a2bb6847ce3c8f5cc878422318d2384447024f7d52d71388d09848133d2e34b7d1df2361d72388d4bfc200486c540bcfaf9e107883ca0e0a3bb832051b6c1079f8e251b1e0891a98890fb153806105b71248f24d316f1c45013c7c1f8f07a5904324364b6c12111d94800c13fc547455f8c2f11c7c3cc1e3f26d08c68f6d593ce13e9cda4d108173a8d2af4a4310ff1e92e316c43150ce719553424894947b69544010094fc418efc7195fc20c6854400bce4928514ba0f2197831dcc9066a969015c408553980a50f25765408925794d041dd291d29a517e230637a68e168252a2705e2fb47955582d176a2f236c728db69d965e82f3f7e1486f16843cba5e163c3b619b479323613b9c790ab3aa63f38ba949ce8f230a9cc1305c8da4cdb6279f851c90b09617a18bf7a3d2baada66ae2e16ae8a6c22a8e65d0102242425fa2e9eafc3509cfa59ea2eb4eb1856940f468f2600214e59a7d783c2907c2865e17ea3a3273174e20d1e8e239148f20d855b48cdc4c41c9cd1ecc5f86c0bd1ec5007c4257ad11e11e08f11f44dcd3ad08e90915cdcbc416efb49ff790787c07ae8e4bc6670d589353a4cae866673a278f2a6730e5732d454470670d59cf473ccf2e5763fe5abf11c0749425d) (d 93 JAw (d 94 (bKE 0x17c80488431240511e728f5545730214f433083c8a4182632265443142412242176166462221256a6e200a93f0e05a930d0b29860919009e8500405218c884d72a804869402c51f130d0b29860919009e85004052188884972a804869802c51e930d0b29860919009e85004052194884972a8075402a4fca1e6d300189d9c9f04f94bc2be95357ca673a22e4b18fd91e8918ceaf0491688f947c96d201c73d87a493e259f91e0932084862e25e1c370593f797c9f93fbc9e7a7c797fa39a7693820213f97395fd1364f5e6ae5a08a2587ee4434de4fe793f127ebbe43b3ef8c9cd27c16ce9e29318ff71f2498a3cd83c97c526424012023f947f2935198ab7cf60fa932dd8a4c04842438f847d82d26884790bf6f7f30dbc6de89f44993e4db6db890dd17071f663ad87135ec6c0c8b88c7963cb87edbcf5eeec470970fcc7063c6445e4bf6fe7dbf1b7e5821df21d9f7c76e6dbe13678f1b98a7fb4f936c49e6273b990d806c13f19f8dccfdb7e7b97d6d96a86e603664f827d82d2687c720bc18774bc73707281c888cf728869d8a2729c8b204a7f03b7e2227f2124861ca4e367bded860a06882fbc814cb0108793c8a0005cf2c2f022487f86c1b23e8a2779d23c948026e5b64ddd4de637018b9b626020a39e401f02cbc0c90e1174430038ac0b17ce17d9f37daf4be2f2fd3725d2f380f69dbd4008fe9d0643b415f9ebda0f4042f88687de4717b3cded74bc5cbe9b25a5c860767b7d00008fd34121bb7cf5d861f00202f8300d0e09017fd9e0f107939c147770640a36d820f3f1c4a363c1123531121f62a701c20b6e2491e4990e38bf89a438f673f27e9cc2fb65f0bf0ca7d3f9faf9b238f3ff25f0c0c4fe5e222269c9f1cba8fc19d890838702c7afa89fc830bed97c2fc337f3f5f36471e7f0660c0c4fe5f048718d93c4fa72e63806464ea2259fe0cfb39fe4fc2fdb2fc2fe1cdfe6b24f95a4c7e61f3f593c10081399cd65d533a727c4fd3cfd608440f4c3647068f168f77d9cff19e17ed97e17f0e6ff35927cad263f30f9fac9e080409cce6b2f199d393e27e9e5db35821103d3099b160efef2a5ba6f4e9611e61dc599b3127dc34f1021372d2249a7d1dde80ee11d0728a181082f18ee1ecf279ec49b1a676a9cbe2f85f2fc2efadc6a69a0942912dce5dec53adde8f10ce72879852c9906780083914b82f485005082842805070b0f4c96416216b9101830bc9601f9bec06d491f3923c923d817c8b5e36cc3662d749233d2470dc2e952a654f854fd241a9d54e0bd12424a9634a95f491e7afed79211582a54bf86a890d0e217a28787d2c8287e4b14b248447652003053d47455f8c2835fecf07883c9ce0a3c51828d0e283cfc7121c5b06ccf0448d4c4487d8a9c070828e41a3d471c5fc4d33cc7a4b8c5b10c54339c6544c13424894947b69544010094fc418efc7195fc3c31ca3d) (d 75 (jU 7475858 0x29c570d5113250a51999c45bc551830a0c0b92a303780f) (d 101 (uHI 0x1ff9be16047234985c7e3f18359e3f23a3da82010145a2d13fb988daa8f) (d 98 (uET 0x1fdef8b0472684e0bc9f9f986b789fa747ea101028e8ea939362b8f) (d 69 (d 14 (jU 10721814 0x6df04cc14723d318734f1e08cf3b6706684d4a014546225968ad5c639d9b11477) (d 67 (uV1 0x987e78b67c844ee324e12656310c09561148362f3231ddc4d21e447) (d 86 (uEe 0x67a785ac27e490088ef269bed671408f1200825e0764e8f85f40a26445133bf021d9488f) (d 11 (d 55 (uRi 0x66b759e14fc18592664d64a4e8d313f3848fb491a91ff456e36a928cac1593096126439549ae8f21ff026b6b1565f) (d 57 (uA4 0x68f879b07b46028b690d79fb932aae4f330d1e676c808ae649eb96e7b2fa2222f) (d 99 (uAC 0x804e2d21212224253d35) (d 110 (jU 12882586 0xe9fc3af827780d40124ef7ca67609ae6c043e61367649ae6103d24ecbc4d34134573b24ef2e4ef1ee9f3ca3f5f49a49a2f) (d 47 (uXX 0x7074fc778faef133c38302499c1a577db44a452bba4c708bcf67b76c9ce09c243f590fe61e5dc70247538a70fc38f) (d 111 (jU 13996574 0x37faf50fd3ccfc4b3c45fc0764d17f73398be5bf9b3963f79a52662f9526261a37e1fb768d9328c0a3173968ce59396517f6d43a8be933a28c8a32f) (d 104 (bKE 0xd6703885056bc6d62e9ec8e1985900226b25140b142c172219b18fa23f8b08b1437256864432c46ec4d8959272c0ae4c51c3104a68630bdc908f9cce8c47d7981f816e035c794bfbcce011c52f9f0d704663c8a9d55354be5bcc2ff8fbc8f6c6a80d51725874daaceab923324664a5fe7a5f4459f0d521aa5e1ec243c4405e3ec29953edeffbd1f9e8651faa637c4797e32ca07c7c9755fd1e5bb8ea54d19b03627b678c7ed96de8f91f28fe78f14e54d1b2365e14824423885fb2beb7f39d397c1b28214b46ca7402df1f10b47913b6c991396c7c0ab658162eb49db22dead2b5ddf459165e2c32ed978b5f3c43cdf86cb8295012d9748862d41b2dfc10cb8f507a41b8d96e845f07fbbdb1d01d17cb93759eb9cb9cbaf365dbf43a43a5e3631e09) (d 114 (d 115 (uHr 0x4781f9f7f5c7c75e3c53eafaec3e53c31ebd2041175c57e8b9e3c7a712f4d6145f) (d 116 (uDw 0x13c3b05e9f8237451a268e462d284d23611d60010bd63d51a3d022d88205f) (d 6 (bKE 0x1acea763b9e0f25c5008601e877a3d88c365fb6d7decf37b5ece5706b6c96972181d5c00047cce7e6934de9eb93d80804734a201806a744f0bdf1a87a95f767376bab2b06470b234b436719196959f9898dd3d6cd0e0a035301e85efa7e3fa090097649646a55864161a148263401844482182049709309482b9fea8110f1399e0511f0081679f06786daa73f1ebe3e2ea5f5c1c8bcb978e15cc4c744bd11a9a78f27b819b3a82a88b3bc1219dbe5b6f7ebef679bdaf672bc6c96972181d5c00047ccebf7a7ae4f602015c301fcdf0e8838a312ecafb67999eaf8be727afbc2e49ee317c4c009e6efa74ae684178652be97d9bf094eb68ad012acc98a508021f15afad3e5385533c48f87c7fb3397c7ef53bd5e2f13add5fc339991c55c3c5e4710083e3f3b9ac6eaf279ca6422117c4d97e29168c46a391e9048a4926944bb2bed9edf1a9e2f9c9ebef0b927b8c5f1300279bbe9d2b9a105e194af2a964bb37da79edf1a9e2f9c9ebef0b927b8cac009e2791be9d2b9a105e19c9e8b845e3d65b8fc353ce658ce218a6ab8a24d8a689912a1b6e0886e6b99835ace4f4c993bc4425c8fc183f970d580352edfc1ab166f2e099234b83322d0810a3442de815244be1e47e2f0bff9e34f9e35c713eaeb32d2279c35d001315cff1c5f4f5420be1bc6e2e129cb47dff27de88ce793d652820ef11e0a2361e1505fc2dfcd938c173e70bab2b25b1b305412543674949318afad3ca8f1e0a035301f05ef0f573eff4f99c27ac1f84c003d3ec479c8e205e0a226261785e365be7a39bd8539f4e2f8f095f54db8ba4883e3c9f8a3e9bc559a9bc9b43423a8eeca4bd7d3dc5da9a5e2a45ea7853cfd6d485e9f5f847b1c51e6f18c6952cd5e18e830bcbf0cc942fd0f03c2b1ac69410c94479539fc6a791e84812a3044e238bf5f1f6fe1d4fd78f16abe9e3e53c31ebd2041175c57e8bdec5e9972850be2043e3c175193457d6691443c09900c428659e10c2e5af8b5f7e7a3ee9e8ae21f80313f9f7ee5f3cbbabd3d56be5abbf34f9ef0c76c5f8626700704b5e3dd5cfcf4cf4fcfa77cf9da8e08e05e169253c3a85e787333cf1ba8e5b007872b3b31dd105e1041e383ff7daed353dc3ebf1f8bd53f4be0ce962f1238f90c88f10080b8dc6629f5ff93de5324120be2740f02204761240511f0684299a7dd97dcf7338dcd64a78b33f8588c9643347a3fc1a1f1f9876b727ac9a77a1084ffc28f81e5a7780067f4020f8c1448e241c0bc8190c80a826904885929144177dd0181100500822948f204147bea2052a4a9290e604020d020abcf02a9a8d0404bbe8e77c3fc3fa73f1ebe3e2eb7ebcd1c99389b8f5f46064f1bfd61e3e3e4f716f6c4c9616366253ae5f83f05e0ff1fc80bc5d17e49a78f1347051213fc20204e49cfdc7c8f6ce0a3642427212c24b9e23f22f81fefee671b97d663fb392c46647e00003e030f93c65723cbc96a0201bc1ec2238e8ef11df4a56207ef118137c01497624dfb1d58ca4dc59e303319923811473c664a54201ad588efa061376f7483a486643037f97c43f223ebeeb71b89afa77d05fc17c9af0b1badd3c1e11ceae277e8a7217c85f2d7e5c487a595cbc5e4f87c9e42e36e54d86b8181a0381b0ac0b0051b8261302201140802900b062090250956c19c2090362235e57) (bKE 0x401d4ee7913e3f9fd7df67cdf6beaf2be3725d2f2c395c0047e57de85c5f4f5f4103e1c9988157cb97b75b655eb68af2d2cc58c22867c714575f29c26a9cfedcfb797af3ef13e713f7116df82f0f9c05dd0010b9cbefe683c9f190417c3ea7d4f2771e36af1db911daff18fc70a2a194f000078f8d8fdd2d4a64cb94080dc1c8cc43a5d158080a55864161b158264110858041182059786211d02da3ea0b)))) (bKE 0xe6743a9dd0487031f1bfa78357abe01a2be50f35ccf0395655c5571acea734d1502a506cafd57e21f2b9cb1544a915f2af8ae62a61f18973a793f729cbf83a60291f13a666a1d38bc90392a26023306670af0c01819c739776ce2bcd4e8a30861b30ce2cc199851cd8f0c817c018f6f79ce4fad5f6802968b23797cc70b10037916701b7d6672fe328b0e219a3c40c1cc75bee8bfe16802968b23788f5918e162006f22ce0337d623b6639897f194587125c24c6c5c4b0bf3f44dfe9f0553e16044f80bd089f337819e11391d193eec57b289c593047ce6cfc180060a41fe61c5191464489f4f89c97920c0830461c587030cc76bfdc518970ecfcf7e0ecc052de2ecccd47670a7a90e54892432d85b34978b01602de4b78fed896f2bcd43b29f91622c76c2db051cd8e0c617bc9714021807a1df0bf5cfffd71c4f4fc6f05a44f386ba002647ec717e688aec20be19def003d6f29ae9fadeb3525887b3816a088207eef7adf2df56f54ca42c501060ebd6811020821718e4e57a758c13c7168044ed2c8602c67795d2c580587a76deb2b8dae573693ac9b4709312981302f64c49d4fde02627ef3272f733d993da7b95d84d87c71d11898b80b85f2645e92e65e45e45e7de4ef756342e42e2f172e781168218920288f80428bc8f75733e3eaffc012147f1645f2f50849c4927c47038e07c2008afa2633afec593e4f9084217c4fb7e5c7be3f39bd37cbeaf2fe0291112fe668190425ed0d11ef25acdb242354161c27c38072df4763dd6193ef95f21c438be2f5ae32bc745e4d1fa3d1fad0d8289a1b4d1822c546bf2b8a85012a34c9853c7bdb4839380403fd8df67b351d390d595871e81405e146253a3605ecf8a23a3b3fc11a9ffe16f007a5bc59e2b7267acece3625b25b898c0be7d1f8300185afa18c58e33b19d8dbc9eb750c1060be32d9ecfcb3f7ff833e012d459f2c8e63f284fe49b926d663984c733e300c4fcbf2cc4cfa67c40e19f4c230be29d8e488f860bf269d4f6bc363802f4d8e339c4ac3dff978958786c62e5d53ba22c045838eccd38cb74c7632dc65b8ab0fc9ce2305e9b1929f245848b0be1eb353a3f05ec783dc7d3e6791fc048a23f9c80c68e8432c91e7a445871c0f88045fa4c44fa3fa3f43e5f22110be2857e77eb9feb6c6e0127b98ca4f1c26eb2938d9547986924cc061a47c26e930984ee4e324fcda6d188c5e28d6e29))))))))) (uX8 0x99b9f12f9a98c2c84e3e6b3499706c7a7e4c344b9b809e5d7060db5670038099868c346e099acbb6eb9709aa3d51c09c127027))))) (d 67 (jU 8589846 0x39e5a1468e4f11ca71c223f32cacd328c768910ac564b158be28ea6eb0f) (uI 0x9c416d55)))))))))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,⟨r12,r13⟩⟩⟩,⟨⟨r14,r15⟩,⟨r16,⟨r17,r18⟩⟩⟩⟩⟩,⟨⟨⟨⟨r19,r20⟩,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,⟨r26,r27⟩⟩⟩⟩,⟨⟨⟨r28,r29⟩,⟨r30,⟨r31,r32⟩⟩⟩,⟨⟨r33,r34⟩,⟨r35,⟨r36,r37⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r38,r39⟩,⟨r40,r41⟩⟩,⟨⟨r42,r43⟩,⟨r44,⟨r45,r46⟩⟩⟩⟩,⟨⟨⟨r47,r48⟩,⟨r49,⟨r50,r51⟩⟩⟩,⟨⟨r52,r53⟩,⟨r54,⟨r55,r56⟩⟩⟩⟩⟩,⟨⟨⟨⟨r57,r58⟩,⟨r59,r60⟩⟩,⟨⟨r61,r62⟩,⟨r63,⟨r64,r65⟩⟩⟩⟩,⟨⟨⟨r66,r67⟩,⟨r68,⟨r69,r70⟩⟩⟩,⟨⟨r71,r72⟩,⟨r73,⟨r74,r75⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r76,r77⟩,⟨r78,r79⟩⟩,⟨⟨r80,r81⟩,⟨r82,⟨r83,r84⟩⟩⟩⟩,⟨⟨⟨r85,r86⟩,⟨r87,⟨r88,r89⟩⟩⟩,⟨⟨r90,r91⟩,⟨r92,⟨r93,r94⟩⟩⟩⟩⟩,⟨⟨⟨⟨r95,r96⟩,⟨r97,r98⟩⟩,⟨⟨r99,r100⟩,⟨r101,⟨r102,r103⟩⟩⟩⟩,⟨⟨⟨r104,r105⟩,⟨r106,⟨r107,r108⟩⟩⟩,⟨⟨r109,r110⟩,⟨r111,⟨r112,r113⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r114,r115⟩,⟨r116,r117⟩⟩,⟨⟨r118,r119⟩,⟨r120,⟨r121,r122⟩⟩⟩⟩,⟨⟨⟨r123,r124⟩,⟨r125,⟨r126,r127⟩⟩⟩,⟨⟨r128,r129⟩,⟨r130,⟨r131,r132⟩⟩⟩⟩⟩,⟨⟨⟨⟨r133,r134⟩,⟨r135,r136⟩⟩,⟨⟨r137,r138⟩,⟨r139,⟨r140,r141⟩⟩⟩⟩,⟨⟨⟨r142,r143⟩,⟨r144,⟨r145,r146⟩⟩⟩,⟨⟨r147,r148⟩,⟨r149,⟨r150,r151⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem om275 {a0 a1:ℤ} :bZAN (((a0-a1)/4)):=by omega
private theorem om352 {a0 a1:ℤ} :bZBK (((a0-a1)/4)):=by omega
private theorem om380 {a0 a1:ℤ} :bZDg (((a0-a1)/4)):=by omega
private theorem om539 {a0 a1 a2:ℤ} (h:(((a0-a1)-((a0-a1)%4))≤a2)):bZPh (((a0-a1)/4)) a2:=by omega
private theorem om540 {a0 a1:ℤ} (h:((-((a0/2)%2))≤a1)):bZIh (((a0)/2)) ((((((a0)/2)))/2)) a1:=by omega
private theorem om541 {a0 a1 a2 a3:ℤ} (h:((((a0/2)-((a0/2)%2))≤(a1+(a2/2)))∨(((a3/2)-((a3/2)%2))≤(a1+(a2/2))))):bZOX ((((((a0)/2)))/2)) a1 (((a2)/2)) ((((((a3)/2)))/2)):=by omega
private theorem om542 {a0 a1:ℤ} :bZLI a0 a1 (((a0-a1)/4)):=by omega
private theorem om543 {a0 a1:ℤ} :bZLJ a0 a1 (((a0-a1)/4)):=by omega
private theorem om547 {a0 a1:ℤ} :bZDy (((a0-a1)/4)):=by omega
private theorem om552 {a0 a1:ℤ} :bZDA (((a0-a1)/4)):=by omega
private theorem om572 {a0:ℤ} :bZG8 (((a0)/2)):=by omega
private theorem om640 {a0:ℤ} :bZAN ((((((a0)/2)))/2)):=by omega
private theorem om641 {a0:ℤ} :bZCi ((((((a0)/2)))/2)):=by omega
private theorem om642 {a0:ℤ} :bZC2 (((a0)/2)) ((((((a0)/2)))/2)):=by omega
private theorem om658 {a0:ℤ} :bZO4 a0:=by omega
private theorem om660 {a0:ℤ} :bZG7 (((1+a0)/2)):=by omega
private theorem om662 {a0:ℤ} :bZP8 a0:=by omega
private theorem om663 {a0:ℤ} :bZO5 a0:=by omega
private theorem om664 {a0:ℤ} :bZQA a0:=by omega
private theorem om667 {a0 a1:ℤ} :bZGs (((a0-a1)/4)):=by omega
private theorem om668 {a0:ℤ} :bZQJ a0:=by omega
private theorem om669 {a0:ℤ} :(0≤72+(-1)*a0∨0≤-73+a0):=by omega
private theorem om670 {a0:ℤ} :bZPk a0:=by omega
private theorem om675 {a0:ℤ} :bZQK a0:=by omega
private theorem om676 {a0 a1:ℤ} :bZGd (((a0-a1)/4)):=by omega
private theorem om679 {a0:ℤ} :bZQM a0:=by omega
private theorem om680 {a0:ℤ} :(0≤99+(-1)*a0∨0≤-100+a0):=by omega
private theorem om724 {a0 a1 a2 a3:ℤ} (h:bZCb 1 a0 a1 a2 a3):(0≤-1+a3+(-1)*a2∨0≤4*a3+(-1)*a0+2*a1):=by omega
private theorem om844 {a0:ℤ} :bZFf (((1+a0)/2)):=by omega
private theorem om845 {a0 a1 a2 a3 a4 a5 a6:ℤ} (h:(((((((((((3*a0)-a1)-(3*a2))+(2*a3))+(2*a4))-(3*(a3%2)))+(13*0))-0)+(6*a5))+(3*a6))≥0)):0≤3*a0+(-1)*a1+(-3)*a2+(-1)*a3+2*a4+6*(((a3)/2))+6*a5+3*a6:=by omega
private theorem om846 {a0 a1 a2 a3 a4 a5 a6:ℤ} (h:(((((((((((23*a0)-(17*a1))+(21*a2))+(90*a3))-(51*a4))-(7*(a2%2)))+(138*0))-(72*0))+(161*a5))+(10*a6))≥0)):0≤23*a0+(-17)*a1+14*a2+90*a3+(-51)*a4+14*(((a2)/2))+161*a5+10*a6:=by omega
private theorem om847 {a0:ℤ} :bZDy ((((((a0)/2)))/2)):=by omega
private theorem om848 {a0:ℤ} :bZFc ((((((a0)/2)))/2)):=by omega
private theorem om849 {a0:ℤ} :bZHX ((((((a0)/2)))/2)):=by omega
private theorem om850 {a0:ℤ} :bZJO ((((((a0)/2)))/2)):=by omega
private theorem om851 {a0:ℤ} :bZDg ((((((a0)/2)))/2)):=by omega
private theorem om852 {a0:ℤ} :bZBK ((((((a0)/2)))/2)):=by omega
private theorem om854 {a0:ℤ} :bZG6 (((a0)/2)):=by omega
private theorem om855 {a0:ℤ} :(0≤54+(-1)*a0∨0≤-55+a0):=by omega
private theorem om856 {a0:ℤ} :bZKQ ((((((a0)/2)))/2)):=by omega
private theorem om857 {a0:ℤ} :bZFb ((((((a0)/2)))/2)):=by omega
private theorem om858 {a0:ℤ} :(0≤59+(-1)*a0∨0≤-60+a0):=by omega
theorem uBcj {zF zH zQ zR zT zU zX zY zZz za zb zd ze zfee zg zg1 zh zi zk zl zm zo zpi zs zth zv zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za≥0))
 (r6:(zh≥(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r9:(zm≥0))
 (r10:bZP0 zm zth)
 (r11:bZGL zm zi zk)
 (r12:bZGV zl zm zth zi)
 (r13:(zy≥0))
 (r14:(zy≤1))
 (r17:(zzd≥0))
 (r18:bZPj zo zd zF)
 (r19:bZLj zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))→((((zth-zm)-zi)-za)=(2*zR))))
 (r21:bZF4 zm zth zi za zR)
 (r22:bZDU zo zg za zR zth zm zQ)
 (r23:bZCT zpi za zi zm ze zh)
 (r24:bZD0 zpi zT)
 (r28:(zg≥0))
 (r30:((ze=1)→((zy=(if (zg>0) then 1 else 0))∧(zF=(if (zg1>0) then 1 else 0)))))
 (r32:(zs≥0))
 (r33:(((zb=1)∧((za=0)∨(zm>0)))→((zm+1)≤(zk+(2*zi)))))
 (r37:bZMG zT zk zi)
 (r43:bZE9 zg zyy)
 (r44:bZGH zX zk zH za zR)
 (r45:bZGE zY zo zg zl za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r47:bZNm zZz zo zg zyy za zR)
 (r48:bZBu zX zY)
 (r49:bZBh zU zZz zY)
 (r55:(zg=zg1))
 (r56:(zy=zF))
 (r57:(zl≤((2*zs)-zo)))
 (r59:((zs>0)→(zl=((2*zs)-zo))))
 (r60:(zyy=zzd))
 (r61:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))≥0))
 (r62:(((zg-zyy)%2)=0))
 (r64:((zX%2)=0))
 (r66:((zU%2)=0))
 (r67:((zZz%2)=0))
 (r68:(((zR-zT)%4)=0))
 (r69:(((zg-zyy)-((zg-zyy)%4))≤zv))
 (r76:((-((zU/2)%2))≤zfee))
 (r77:((((zX/2)-((zX/2)%2))≤(zfee+(zU/2)))∨(((zZz/2)-((zZz/2)%2))≤(zfee+(zU/2)))))
 (r79:((((((((((((10*zk)-(7*zl))-zs)+(4*za))+(9*zd))-(7*zo))-(2*(za%2)))+(39*zi))-(6*zb))+(10*zyy))+(5*zv))≥0))
 (r82:(((((((((((3*zk)-zl)-(3*zs))+(2*za))+(2*zd))-(3*(za%2)))+(13*zi))-zb)+(6*zyy))+(3*zv))≥0))
 (r83:((((((((((13*zk)-(20*zs))+(6*za))+(12*zd))-(4*(za%2)))+(52*zi))-(8*zb))+(16*zyy))+(8*zv))≥0))
 (r98:((((((((((((((9*zk)-(6*zl))-(2*zs))+(7*za))+(25*zd))-(14*zo))-(2*(za%2)))+(36*zi))-(9*zb))+(27*zyy))+(16*zH))+(3*zv))+(4*zfee))≥0))
 (r99:(((((((((((23*zk)-(17*zl))+(21*za))+(90*zd))-(51*zo))-(7*(za%2)))+(138*zi))-(72*zb))+(161*zyy))+(10*zv))≥0))
 (r100:bZBe ze za zh zo zyy zg)
 (r101:bZCb ze zo zd zzd zg1)
 :0≤(((((((((((0+(1*zk))+((-1)*zl))+(1*za))+(2*zd))+((-1)*zo))+((-1)*(za%2)))+(5*zi))+((-1)*zb))+(2*zyy))+(1*zv))+(1*zfee)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zdq10:ℤ:=((za)/2)
  let zdq11:ℤ:=((zg-zyy)/2)
  let zdq12:ℤ:=((zX)/2)
  let zdq13:ℤ:=((zU)/2)
  let zdq14:ℤ:=((zZz)/2)
  let zdq16:ℤ:=((zg-zyy)/4)
  let zdq17:ℤ:=((zdq13)/2)
  let zdq18:ℤ:=((zdq12)/2)
  let zdq19:ℤ:=((zdq14)/2)
  exact uCnc (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq1) (x11:=zdq10) (x12:=zdq11) (x13:=zdq12) (x14:=zdq13) (x15:=zdq14) (x16:=zdq16) (x17:=zdq17) (x18:=zdq18) (x19:=zdq19) (x20:=zdq5) (x21:=zfee) (x22:=zg) (x23:=zg1) (x24:=zh) (x25:=zk) (x26:=zl) (x27:=zm) (x28:=zmx3) (x29:=zmx4) (x30:=zo) (x31:=zs) (x32:=zth) (x33:=zv) (x34:=zy) (x35:=zyy) (x36:=zzd)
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
   om2
   om0
   om60
   om2
   om2
   om2
   om185
   om198
   om143
   om198
   om143
   om198
   om143
   r5
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om3 r14)
   r17
   (om9 r18)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om58 r20)
   (om91 r21)
   (om17 r22)
   r28
   r32
   (om61 r37)
   (om38 r43)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om47 r48)
   (om29 r49)
   (om11 r55)
   (om13 r55)
   (om11 r56)
   (om13 r56)
   (om92 r57)
   (om11 r60)
   (om13 r60)
   (om150 r61)
   (om82 r62)
   (om57 r64)
   (om57 r66)
   (om57 r67)
   (om539 r69)
   (om540 r76)
   (om541 r77)
   (by clear * - r79;omega)
   (om845 r82)
   (by clear * - r98;omega)
   (om846 r99)
   (om344 r100)
   (om720 r100)
   (by clear * - no;omega)
   om18
   om246
   om246
   om219
   om130
   om542
   om231
   (by clear * -;omega)
   om6
   om193
   om448
   om246
   om847
   om6
   om848
   om219
   om849
   om688
   om850
   om543
   om753
   (by clear * -;omega)
   om186
   om640
   om207
   om851
   om341
   om852
   om275
   om128
   om219
   om660
   (by clear * -;omega)
   (by clear * -;omega)
   om556
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om235
   (by clear * -;omega)
   om337
   om280
   om572
   om663
   om343
   (by clear * -;omega)
   om491
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om559
   (by clear * -;omega)
   (by clear * -;omega)
   om641
   (by clear * -;omega)
   (by clear * -;omega)
   om352
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om258
   om851
   om257
   (by clear * -;omega)
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx8:ℤ:=(if 0<zg then 1 else 0)
  let zdq10:ℤ:=((za)/2)
  let zdq11:ℤ:=((zg-zyy)/2)
  let zdq12:ℤ:=((zX)/2)
  let zdq13:ℤ:=((zU)/2)
  let zdq14:ℤ:=((zZz)/2)
  let zdq15:ℤ:=((zR-zT)/4)
  let zdq16:ℤ:=((zg-zyy)/4)
  let zdq17:ℤ:=((zdq13)/2)
  let zdq18:ℤ:=((zdq12)/2)
  let zdq19:ℤ:=((zdq14)/2)
  exact uCnd (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq1) (x11:=zdq10) (x12:=zdq11) (x13:=zdq12) (x14:=zdq13) (x15:=zdq14) (x16:=zdq15) (x17:=zdq16) (x18:=zdq17) (x19:=zdq18) (x20:=zdq19) (x21:=zdq5) (x22:=zfee) (x23:=zg) (x24:=zg1) (x25:=zh) (x26:=zk) (x27:=zl) (x28:=zm) (x29:=zmx2) (x30:=zmx4) (x31:=zmx8) (x32:=zo) (x33:=zs) (x34:=zth) (x35:=zv) (x36:=zy) (x37:=zyy) (x38:=zzd)
   om30
   om5
   om41
   om43
   om22
   om33
   om28
   om15
   om16
   om45
   om42
   om2
   om0
   om60
   om2
   om2
   om2
   om66
   om185
   om143
   om198
   om143
   om198
   om143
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
   r17
   (om9 r18)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om58 r20)
   (om17 r22)
   r28
   (om118 r30)
   (om104 r30)
   r32
   (om61 r37)
   (om38 r43)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om55 r48)
   (om47 r48)
   (om29 r49)
   (om11 r55)
   (om13 r55)
   (om11 r56)
   (om13 r56)
   (om92 r57)
   (om149 r59)
   (om11 r60)
   (om13 r60)
   (om82 r62)
   (om57 r64)
   (om57 r66)
   (om57 r67)
   (om84 r68)
   (om539 r69)
   (om540 r76)
   (om541 r77)
   (om845 r82)
   (by clear * - r98;omega)
   (om846 r99)
   (by clear * - no;omega)
   om181
   om246
   om219
   om219
   om231
   om6
   om193
   om74
   om207
   om848
   om547
   om219
   om853
   om849
   om275
   om850
   om847
   om246
   (by clear * -;omega)
   (by clear * -;omega)
   om642
   om237
   (by clear * -;omega)
   om134
   om128
   om448
   om69
   om186
   om207
   om542
   om342
   om380
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om8
   om8
   om130
   om74
   (by clear * -;omega)
   om641
   om390
   om148
   om174
   om747
   om641
   om588
   (by clear * -;omega)
   om492
   om462
   (by clear * -;omega)
   (by clear * -;omega)
   om306
   om572
   om280
   om352
   om543
   (by clear * -;omega)
   om664
   om675
   om390
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om750
   (by clear * -;omega)
   (by clear * -;omega)
   om751
   (by clear * -;omega)
   (by clear * -;omega)
   om854
   (by clear * -;omega)
   om754
   om18
   (by clear * -;omega)
   (by clear * -;omega)
   om609
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om493
   (by clear * -;omega)
   (by clear * -;omega)
   om603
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
   (by clear * -;omega)
   (by clear * -;omega)
   om658
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om855
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om856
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
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx8:ℤ:=(if 0<zg then 1 else 0)
  let zdq10:ℤ:=((za)/2)
  let zdq11:ℤ:=((zg-zyy)/2)
  let zdq12:ℤ:=((zX)/2)
  let zdq13:ℤ:=((zU)/2)
  let zdq14:ℤ:=((zZz)/2)
  let zdq15:ℤ:=((zR-zT)/4)
  let zdq16:ℤ:=((zg-zyy)/4)
  let zdq17:ℤ:=((zdq13)/2)
  let zdq18:ℤ:=((zdq12)/2)
  let zdq19:ℤ:=((zdq14)/2)
  exact uCne (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq1) (x11:=zdq10) (x12:=zdq11) (x13:=zdq12) (x14:=zdq13) (x15:=zdq14) (x16:=zdq15) (x17:=zdq16) (x18:=zdq17) (x19:=zdq18) (x20:=zdq19) (x21:=zdq5) (x22:=zfee) (x23:=zg) (x24:=zg1) (x25:=zh) (x26:=zk) (x27:=zl) (x28:=zm) (x29:=zmx2) (x30:=zmx3) (x31:=zmx4) (x32:=zmx8) (x33:=zo) (x34:=zs) (x35:=zth) (x36:=zv) (x37:=zy) (x38:=zyy) (x39:=zzd)
   om30
   om5
   om41
   om43
   om22
   om54
   om51
   om44
   om33
   om28
   om15
   om16
   om81
   om45
   om42
   om0
   om60
   om2
   om2
   om2
   om66
   om66
   om185
   om143
   om198
   om143
   om198
   om143
   r5
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   (om3 r14)
   r17
   (om9 r18)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om58 r20)
   (om17 r22)
   r28
   (om118 r30)
   (om104 r30)
   r32
   (om61 r37)
   (om38 r43)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om11 r55)
   (om13 r55)
   (om11 r56)
   (om13 r56)
   (om92 r57)
   (om11 r60)
   (om13 r60)
   (om82 r62)
   (om57 r64)
   (om57 r66)
   (om57 r67)
   (om84 r68)
   (om539 r69)
   (om540 r76)
   (om541 r77)
   (by clear * - r79;omega)
   (om845 r82)
   (om846 r99)
   (om724 r101)
   (by clear * - no;omega)
   om219
   om246
   om231
   om252
   om6
   om128
   (by clear * -;omega)
   om852
   om69
   om186
   om8
   om844
   om640
   om454
   (by clear * -;omega)
   om750
   om640
   om130
   (by clear * -;omega)
   om342
   om454
   om18
   om454
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om379
   om380
   (by clear * -;omega)
   om463
   om74
   om258
   om641
   om275
   om854
   om456
   om857
   om602
   om281
   om543
   om246
   om148
   (by clear * -;omega)
   om352
   (by clear * -;omega)
   om757
   om390
   (by clear * -;omega)
   (by clear * -;omega)
   om558
   om464
   om608
   (by clear * -;omega)
   om386
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om605
   om857
   (by clear * -;omega)
   om658
   om337
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om670
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om855
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om456
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om603
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om698
   (by clear * -;omega)
   om669
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om676
   (by clear * -;omega)
   om755
   om667
   om552
   om609
   (by clear * -;omega)
   om679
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
   om542
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om491
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om492
   (by clear * -;omega)
   (by clear * -;omega)
   om679
   om602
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
   om670
   om662
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om855
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om858
   (by clear * -;omega)
   om856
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
   (by clear * -;omega)
   (by clear * -;omega)
   om219
   om181
   om275
   (by clear * -;omega)
   om493
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om231
   om448
   om547
   (by clear * -;omega)
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx8:ℤ:=(if 0<zg then 1 else 0)
  let zdq10:ℤ:=((za)/2)
  let zdq11:ℤ:=((zg-zyy)/2)
  let zdq12:ℤ:=((zX)/2)
  let zdq13:ℤ:=((zU)/2)
  let zdq14:ℤ:=((zZz)/2)
  let zdq15:ℤ:=((zR-zT)/4)
  let zdq16:ℤ:=((zg-zyy)/4)
  let zdq17:ℤ:=((zdq13)/2)
  let zdq18:ℤ:=((zdq12)/2)
  let zdq19:ℤ:=((zdq14)/2)
  exact uCnf (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq1) (x11:=zdq10) (x12:=zdq11) (x13:=zdq12) (x14:=zdq13) (x15:=zdq14) (x16:=zdq15) (x17:=zdq16) (x18:=zdq17) (x19:=zdq18) (x20:=zdq19) (x21:=zdq5) (x22:=zfee) (x23:=zg) (x24:=zg1) (x25:=zh) (x26:=zk) (x27:=zl) (x28:=zm) (x29:=zmx2) (x30:=zmx3) (x31:=zmx4) (x32:=zmx8) (x33:=zo) (x34:=zs) (x35:=zth) (x36:=zv) (x37:=zy) (x38:=zyy) (x39:=zzd)
   om30
   om5
   om41
   om22
   om54
   om51
   om44
   om33
   om28
   om15
   om16
   om42
   om2
   om0
   om60
   om24
   om2
   om0
   om2
   om0
   om2
   om0
   om66
   om185
   om143
   om143
   om198
   om143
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
   r17
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om101 r20)
   (om121 r21)
   (om17 r22)
   r28
   (om118 r30)
   (om104 r30)
   (om112 r37)
   (om38 r43)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om29 r49)
   (om11 r55)
   (om11 r56)
   (om13 r56)
   (om92 r57)
   (om11 r60)
   (om13 r60)
   (om376 r61)
   (om82 r62)
   (om57 r64)
   (om57 r66)
   (om57 r67)
   (om84 r68)
   (om539 r69)
   (om540 r76)
   (om541 r77)
   (by clear * - r79;omega)
   (by clear * - r82;omega)
   (by clear * - r83;omega)
   (by clear * - r98;omega)
   (by clear * - no;omega)
   om181
   om6
   om69
   om246
   om219
   om18
   om246
   om448
   om385
   om6
   om130
   om237
   om252
   om148
   om448
   om186
   om352
   om207
   om542
   om128
   om18
   om749
   om236
   om456
   om387
   om74
   (by clear * -;omega)
   om453
   om452
   om235
   (by clear * -;omega)
   om18
   (by clear * -;omega)
   om603
   om693
   (by clear * -;omega)
   om257
   (by clear * -;omega)
   om756
   om280
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om608
   (by clear * -;omega)
   (by clear * -;omega)
   om755
   (by clear * -;omega)
   om481
   (by clear * -;omega)
   om854
   om337
   (by clear * -;omega)
   (by clear * -;omega)
   om669
   om668
   (by clear * -;omega)
   om306
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om757
   om858
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om642
   om642
   om148
   om557
   om342
   om852
   om552
   om275
   (by clear * -;omega)
   om572
   om398
   (by clear * -;omega)
   om662
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om481
   (by clear * -;omega)
   (by clear * -;omega)
   om680
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om675
   om858
   om493
   om856
   om543
   (by clear * -;omega)
 ·let zdq0:ℤ:=((za+1-1-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx7:ℤ:=(max (za+3*1) (zmx6))
  let zmx8:ℤ:=(if 0<zg then 1 else 0)
  let zdq10:ℤ:=((za)/2)
  let zdq11:ℤ:=((zg-zyy)/2)
  let zdq12:ℤ:=((zX)/2)
  let zdq13:ℤ:=((zU)/2)
  let zdq14:ℤ:=((zZz)/2)
  let zdq15:ℤ:=((zR-zT)/4)
  let zdq16:ℤ:=((zg-zyy)/4)
  let zdq17:ℤ:=((zdq13)/2)
  let zdq18:ℤ:=((zdq12)/2)
  let zdq19:ℤ:=((zdq14)/2)
  exact uCng (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq1) (x12:=zdq10) (x13:=zdq11) (x14:=zdq12) (x15:=zdq13) (x16:=zdq14) (x17:=zdq15) (x18:=zdq16) (x19:=zdq17) (x20:=zdq18) (x21:=zdq19) (x22:=zdq5) (x23:=zfee) (x24:=zg) (x25:=zg1) (x26:=zh) (x27:=zk) (x28:=zl) (x29:=zm) (x30:=zmx4) (x31:=zmx6) (x32:=zmx7) (x33:=zmx8) (x34:=zo) (x35:=zpi) (x36:=zs) (x37:=zth) (x38:=zv) (x39:=zy) (x40:=zyy) (x41:=zzd)
   om250
   om276
   om30
   om5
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
   om42
   om2
   om0
   om60
   om2
   om2
   om2
   om0
   om66
   om66
   om185
   om143
   om198
   om143
   om198
   om143
   r5
   (om50 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om59 r11)
   r13
   (om3 r14)
   r17
   (om9 r18)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om101 r20)
   (om17 r22)
   (om65 r23)
   (om12 r24)
   r28
   (om118 r30)
   (om104 r30)
   r32
   (om254 r33)
   (om112 r37)
   (om38 r43)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om11 r55)
   (om13 r55)
   (om11 r56)
   (om13 r56)
   (om92 r57)
   (om149 r59)
   (om11 r60)
   (om13 r60)
   (om377 r61)
   (om82 r62)
   (om57 r64)
   (om57 r66)
   (om57 r67)
   (om84 r68)
   (om539 r69)
   (om540 r76)
   (om541 r77)
   (by clear * - r79;omega)
   (by clear * - r82;omega)
   (by clear * - r83;omega)
   (by clear * - r98;omega)
   (by clear * - r99;omega)
   (by clear * - no;omega)
   om6
   om231
   om193
   om547
   (by clear * -;omega)
   om74
   om207
   om848
   om219
   om853
   om849
   om275
   om850
   om847
   om246
   (by clear * -;omega)
   (by clear * -;omega)
   om219
   om252
   om642
   om542
   om18
   om252
   om352
   om640
   om851
   om207
   om341
   om130
   om752
   (by clear * -;omega)
   om74
   om280
   om748
   om543
   om8
   om379
   om258
   om306
   (by clear * -;omega)
   om380
   (by clear * -;omega)
   om275
   (by clear * -;omega)
   (by clear * -;omega)
   om279
   om387
   (by clear * -;omega)
   om462
   om857
   om602
   om492
   (by clear * -;omega)
   om280
   (by clear * -;omega)
   om128
   (by clear * -;omega)
   om463
   (by clear * -;omega)

end ProximityPrize.SubmissionBinaryLower.uhf
